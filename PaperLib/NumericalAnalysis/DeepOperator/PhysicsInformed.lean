module

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.DeepOperator.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Physics-Informed Deep Operator Networks and Relative $\ell^2$ Error Bridges

This module develops $(1 + 1)$-dimensional spatiotemporal scalar evaluation, physics-informed
collocation-data loss functionals, and discrete relative $\ell^2$ error bridges for
`DeepOperator.DeepONet` (`PaperLib.NumericalAnalysis.DeepOperator.Defs`), building on
`PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed` and
`PaperLib.NumericalAnalysis.Approximation.RelativeL2Error`:

1. **Spatiotemporal scalar readout (`DeepONet.evalScalarSpaceTime`)**: specialization of
   `DeepONet.evalScalar` at `trunkInDim = 2` to `(x, t) : ℝ × ℝ` via `WithLp.toLp 2 ![x, t]`,
   with decoupled query-space `ContDiff ℝ k` and `C^∞` (`Real.tanh`) smoothness for arbitrary
   encoded branch vectors `g_enc : Fin branchInDim → ℝ` and joint continuity in `(g_enc, (x, t))`.
2. **Physics-informed operator-learning loss functionals (`piDeepONetPhysicalLoss`,
   `piDeepONetTotalLoss`, `DeepONet.physicalLoss`, `DeepONet.totalLoss`)**: unweighted physical
   collocation loss `L_phy = L_res + L_ic + L_bc` and observational data-augmented total loss
   `L = L_phy + L_data`, nonnegativity, guarded exact-zero characterizations on nonempty grids,
   empty-grid totalization laws, and global `IsMinOn` optimality.
3. **Relative $\ell^2$ error bridges**: exact algebraic identities linking `dataLoss`,
   `NumericalAnalysis.rootMeanSquareError`, `NumericalAnalysis.l2GridNorm`, and
   `NumericalAnalysis.relativeL2Error`, yielding the upper bound
   `relativeL2Error ≤ √(piDeepONetTotalLoss * |ι_d|) / l2GridNorm`.
4. **Non-vacuity and sharpness witnesses**: joint exact/perturbed spatiotemporal `DeepONet`
   minimizer witness and a `C^∞` nonconstant spatiotemporal witness driven by sensor encoding of a
   discontinuous step function.

## Main declarations

- **Spatiotemporal scalar evaluation**: `DeepOperator.DeepONet.evalScalarSpaceTime`,
  `DeepOperator.DeepONet.contDiff_evalScalarSpaceTime`,
  `DeepOperator.DeepONet.contDiff_evalScalarSpaceTime_left`,
  `DeepOperator.DeepONet.contDiff_evalScalarSpaceTime_right`,
  `DeepOperator.DeepONet.contDiff_evalScalarSpaceTime_tanh`,
  `DeepOperator.DeepONet.continuous_evalScalarSpaceTime`,
  `DeepOperator.DeepONet.continuous_evalScalarSpaceTime_uncurry`.
- **Physics-informed loss functionals**: `DeepOperator.piDeepONetPhysicalLoss`,
  `DeepOperator.piDeepONetTotalLoss`, `DeepOperator.piDeepONetPhysicalLoss_eq_pinnLoss_add_bc`,
  `DeepOperator.piDeepONetPhysicalLoss_nonneg`, `DeepOperator.piDeepONetTotalLoss_nonneg`,
  `DeepOperator.dataLoss_le_piDeepONetTotalLoss`, `DeepOperator.piDeepONetPhysicalLoss_of_isEmpty`,
  `DeepOperator.piDeepONetTotalLoss_of_isEmpty_data`,
  `DeepOperator.piDeepONetPhysicalLoss_eq_zero_of_exact`,
  `DeepOperator.piDeepONetTotalLoss_eq_zero_of_exact`,
  `DeepOperator.isMinOn_piDeepONetPhysicalLoss_of_exact`,
  `DeepOperator.isMinOn_piDeepONetTotalLoss_of_exact`,
  `DeepOperator.piDeepONetPhysicalLoss_eq_zero_iff`,
  `DeepOperator.piDeepONetTotalLoss_eq_zero_iff`,
  `DeepOperator.DeepONet.physicalLoss`, `DeepOperator.DeepONet.totalLoss`,
  `DeepOperator.DeepONet.isMinOn_totalLoss_of_exact`.
- **Relative $\ell^2$ error bridges and witnesses**:
  `DeepOperator.dataLoss_eq_rootMeanSquareError_sq`,
  `DeepOperator.dataLoss_mul_card_eq_l2GridNorm_sq`,
  `DeepOperator.dataLoss_mul_card_eq_relativeL2Error_sq_mul`,
  `DeepOperator.dataLoss_comp_mul_card_eq_relativeL2Error_sq_mul`,
  `DeepOperator.relativeL2Error_eq_sqrt_dataLoss_mul_card_div`,
  `DeepOperator.relativeL2Error_le_sqrt_piDeepONetTotalLoss_mul_card_div`,
  `DeepOperator.exists_exact_and_perturbed_piDeepONetTotalLoss`,
  `DeepOperator.exists_smooth_evalScalarSpaceTime_of_discontinuous_step`.

## References

* Binghang Lu, Zhaopeng Hao, Christian Moya, Guang Lin, *fPINN-DeepONet: A Physics-Informed
  Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations*,
  arXiv:2605.16594 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DeepOperator

/-! ### Spatiotemporal Scalar Evaluation and Smoothness for `DeepONet` -/

section SpaceTimeScalar

variable {branchInDim latentPerCoord : ℕ}

private lemma contDiff_toLpPair {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 (![p.1, p.2] : Fin 2 → ℝ) :
      EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun j ↦
    Fin.cases contDiff_fst (fun i ↦ Fin.cases contDiff_snd (fun l ↦ Fin.elim0 l) i) j)

/-- `(1 + 1)`-dimensional spatiotemporal scalar realization of a `DeepONet branchInDim 2 1
latentPerCoord`, evaluating `D.evalScalar` at `WithLp.toLp 2 ![p.1, p.2]`. -/
def DeepONet.evalScalarSpaceTime (D : DeepONet branchInDim 2 1 latentPerCoord)
    (a : ℝ → ℝ) (g_enc : Fin branchInDim → ℝ) (p : ℝ × ℝ) : ℝ :=
  D.evalScalar a g_enc (WithLp.toLp 2 ![p.1, p.2])

/-- Definitional expansion of `DeepONet.evalScalarSpaceTime`. -/
theorem DeepONet.evalScalarSpaceTime_def (D : DeepONet branchInDim 2 1 latentPerCoord)
    (a : ℝ → ℝ) (g_enc : Fin branchInDim → ℝ) (p : ℝ × ℝ) :
    D.evalScalarSpaceTime a g_enc p = D.evalScalar a g_enc (WithLp.toLp 2 ![p.1, p.2]) := rfl

@[simp, grind =]
lemma DeepONet.evalScalarSpaceTime_apply (D : DeepONet branchInDim 2 1 latentPerCoord)
    (a : ℝ → ℝ) (g_enc : Fin branchInDim → ℝ) (x t : ℝ) :
    D.evalScalarSpaceTime a g_enc (x, t) =
      D.evalScalar a g_enc (WithLp.toLp 2 ![x, t]) := rfl

/-- Spatiotemporal `ContDiff ℝ k` smoothness of `D.evalScalarSpaceTime a g_enc` whenever
`ContDiff ℝ k a`, for every encoded branch vector `g_enc : Fin branchInDim → ℝ`. -/
theorem DeepONet.contDiff_evalScalarSpaceTime (D : DeepONet branchInDim 2 1 latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (g_enc : Fin branchInDim → ℝ) :
    ContDiff ℝ k (D.evalScalarSpaceTime a g_enc) :=
  (D.contDiff_evalScalar ha g_enc).comp contDiff_toLpPair

/-- Fixed-time spatial `ContDiff ℝ k` smoothness `x ↦ D.evalScalarSpaceTime a g_enc (x, t)`. -/
theorem DeepONet.contDiff_evalScalarSpaceTime_left (D : DeepONet branchInDim 2 1 latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (g_enc : Fin branchInDim → ℝ) (t : ℝ) :
    ContDiff ℝ k (fun x : ℝ ↦ D.evalScalarSpaceTime a g_enc (x, t)) :=
  (D.contDiff_evalScalarSpaceTime ha g_enc).comp (contDiff_id.prodMk contDiff_const)

/-- Fixed-space temporal `ContDiff ℝ k` smoothness `t ↦ D.evalScalarSpaceTime a g_enc (x, t)`. -/
theorem DeepONet.contDiff_evalScalarSpaceTime_right (D : DeepONet branchInDim 2 1 latentPerCoord)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (g_enc : Fin branchInDim → ℝ) (x : ℝ) :
    ContDiff ℝ k (fun t : ℝ ↦ D.evalScalarSpaceTime a g_enc (x, t)) :=
  (D.contDiff_evalScalarSpaceTime ha g_enc).comp (contDiff_const.prodMk contDiff_id)

/-- Every `Real.tanh`-activated spatiotemporal scalar `DeepONet` output field is `C^∞`
(`ContDiff ℝ k` for all `k : WithTop ℕ∞`) on `ℝ × ℝ`, regardless of how `g_enc` was generated. -/
theorem DeepONet.contDiff_evalScalarSpaceTime_tanh (D : DeepONet branchInDim 2 1 latentPerCoord)
    {k : WithTop ℕ∞} (g_enc : Fin branchInDim → ℝ) :
    ContDiff ℝ k (D.evalScalarSpaceTime Real.tanh g_enc) :=
  D.contDiff_evalScalarSpaceTime NeuralNetwork.contDiff_tanh g_enc

/-- Spatiotemporal continuity of `D.evalScalarSpaceTime a g_enc` whenever `Continuous a`. -/
theorem DeepONet.continuous_evalScalarSpaceTime (D : DeepONet branchInDim 2 1 latentPerCoord)
    {a : ℝ → ℝ} (ha : Continuous a) (g_enc : Fin branchInDim → ℝ) :
    Continuous (D.evalScalarSpaceTime a g_enc) :=
  (D.continuous_evalScalar ha g_enc).comp (contDiff_toLpPair (k := 0)).continuous

/-- Joint continuity of `(g_enc, p) ↦ D.evalScalarSpaceTime a g_enc p` whenever `Continuous a`. -/
theorem DeepONet.continuous_evalScalarSpaceTime_uncurry
    (D : DeepONet branchInDim 2 1 latentPerCoord) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (fun q : (Fin branchInDim → ℝ) × (ℝ × ℝ) ↦
      D.evalScalarSpaceTime a q.1 q.2) := by
  have hfun : (fun q : (Fin branchInDim → ℝ) × (ℝ × ℝ) ↦ D.evalScalarSpaceTime a q.1 q.2) =
      fun q ↦ (D.eval a q.1 (WithLp.toLp 2 ![q.2.1, q.2.2])).ofLp 0 :=
    funext fun q ↦ D.evalScalar_eq_eval_zero a q.1 _
  rw [hfun]
  exact (continuous_apply (0 : Fin 1)).comp
    ((PiLp.continuous_ofLp 2 _).comp ((D.continuous_eval_uncurry ha).comp
      (continuous_fst.prodMk ((contDiff_toLpPair (k := 0)).continuous.comp continuous_snd))))

end SpaceTimeScalar

/-! ### Physics-Informed Operator-Learning Loss Functionals -/

section Losses

variable {Ω Y W : Type*} [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W]
variable {ι_res ι_ic ι_bc ι_d : Type*} [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_d]

/-- Unweighted physics-informed operator-learning physical loss
`L_phy(v) = L_res(v) + L_ic(v) + L_bc(v)`, summing governing-equation residual MSE `physicsLoss`,
initial-condition MSE `dirichletBoundaryLoss`, and boundary-condition MSE `dirichletBoundaryLoss`.
On empty index sets, real division totalizes the corresponding summand to `0`. -/
noncomputable def piDeepONetPhysicalLoss (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω) (v : Ω → Y) : ℝ :=
  NeuralNetwork.physicsLoss D f pts_res v + NeuralNetwork.dirichletBoundaryLoss φ_ic pts_ic v +
    NeuralNetwork.dirichletBoundaryLoss φ_bc pts_bc v

/-- Definitional expansion of `DeepOperator.piDeepONetPhysicalLoss`. -/
theorem piDeepONetPhysicalLoss_def (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω) (v : Ω → Y) :
    piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v =
      NeuralNetwork.physicsLoss D f pts_res v +
        NeuralNetwork.dirichletBoundaryLoss φ_ic pts_ic v +
        NeuralNetwork.dirichletBoundaryLoss φ_bc pts_bc v := rfl

/-- Unweighted physics-informed operator-learning total loss `L(v) = L_phy(v) + L_data(v)`,
combining `piDeepONetPhysicalLoss` with observational MSE `NeuralNetwork.dataLoss`. -/
noncomputable def piDeepONetTotalLoss (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y) (v : Ω → Y) : ℝ :=
  piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v +
    NeuralNetwork.dataLoss obs_pts obs_u v

/-- Definitional expansion of `DeepOperator.piDeepONetTotalLoss`. -/
theorem piDeepONetTotalLoss_def (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y) (v : Ω → Y) :
    piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u v =
      piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v +
        NeuralNetwork.dataLoss obs_pts obs_u v := rfl

/-- Decomposition of `piDeepONetPhysicalLoss` into unit-weight `NeuralNetwork.pinnLoss` (residual +
initial condition) plus Dirichlet boundary loss. -/
theorem piDeepONetPhysicalLoss_eq_pinnLoss_add_bc (D : (Ω → Y) → Ω → W) (f : Ω → W)
    (φ_ic φ_bc : Ω → Y) (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (v : Ω → Y) :
    piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v =
      NeuralNetwork.pinnLoss 1 1 D f id φ_ic pts_res pts_ic v +
        NeuralNetwork.dirichletBoundaryLoss φ_bc pts_bc v := by
  rw [piDeepONetPhysicalLoss_def, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.dirichletBoundaryLoss_def, one_mul, one_mul]

/-- `piDeepONetPhysicalLoss` is always nonnegative. -/
theorem piDeepONetPhysicalLoss_nonneg (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω) (v : Ω → Y) :
    0 ≤ piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v :=
  add_nonneg
    (add_nonneg (NeuralNetwork.physicsLoss_nonneg D f pts_res v)
      (NeuralNetwork.dirichletBoundaryLoss_nonneg φ_ic pts_ic v))
    (NeuralNetwork.dirichletBoundaryLoss_nonneg φ_bc pts_bc v)

/-- `piDeepONetTotalLoss` is always nonnegative. -/
theorem piDeepONetTotalLoss_nonneg (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y) (v : Ω → Y) :
    0 ≤ piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u v :=
  add_nonneg (piDeepONetPhysicalLoss_nonneg D f φ_ic φ_bc pts_res pts_ic pts_bc v)
    (NeuralNetwork.dataLoss_nonneg obs_pts obs_u v)

/-- Observational `NeuralNetwork.dataLoss` is bounded above by `piDeepONetTotalLoss`. -/
theorem dataLoss_le_piDeepONetTotalLoss (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y) (v : Ω → Y) :
    NeuralNetwork.dataLoss obs_pts obs_u v ≤
      piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u v :=
  le_add_of_nonneg_left (piDeepONetPhysicalLoss_nonneg D f φ_ic φ_bc pts_res pts_ic pts_bc v)

/-- Degenerate totalized-division behavior: when all three physical collocation grids are empty,
`piDeepONetPhysicalLoss` vanishes identically. -/
@[simp, grind =]
theorem piDeepONetPhysicalLoss_of_isEmpty [IsEmpty ι_res] [IsEmpty ι_ic] [IsEmpty ι_bc]
    (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω) (v : Ω → Y) :
    piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v = 0 := by
  rw [piDeepONetPhysicalLoss_def, NeuralNetwork.physicsLoss_eq_zero_of_isEmpty,
    NeuralNetwork.dirichletBoundaryLoss_def, NeuralNetwork.boundaryLoss_eq_zero_of_isEmpty,
    NeuralNetwork.dirichletBoundaryLoss_def, NeuralNetwork.boundaryLoss_eq_zero_of_isEmpty,
    add_zero, add_zero]

/-- On an empty observation index set (`IsEmpty ι_d`), `piDeepONetTotalLoss` reduces to
`piDeepONetPhysicalLoss`. -/
@[simp, grind =]
theorem piDeepONetTotalLoss_of_isEmpty_data [IsEmpty ι_d]
    (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y) (v : Ω → Y) :
    piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u v =
      piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v := by
  rw [piDeepONetTotalLoss_def, NeuralNetwork.dataLoss_eq_zero_of_isEmpty, add_zero]

/-- Any field `v` satisfying the governing equation, initial condition, and boundary condition at
all sampled points achieves `piDeepONetPhysicalLoss = 0` (without requiring `Nonempty` grids). -/
theorem piDeepONetPhysicalLoss_eq_zero_of_exact (D : (Ω → Y) → Ω → W) (f : Ω → W)
    (φ_ic φ_bc : Ω → Y) (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω) {v : Ω → Y}
    (hres : ∀ i, D v (pts_res i) = f (pts_res i)) (hic : ∀ j, v (pts_ic j) = φ_ic (pts_ic j))
    (hbc : ∀ k, v (pts_bc k) = φ_bc (pts_bc k)) :
    piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v = 0 := by
  rw [piDeepONetPhysicalLoss_def, NeuralNetwork.physicsLoss_eq_zero_of_exact D f pts_res hres,
    NeuralNetwork.dirichletBoundaryLoss_def, NeuralNetwork.boundaryLoss_eq_zero_of_exact id φ_ic
      pts_ic hic,
    NeuralNetwork.dirichletBoundaryLoss_def, NeuralNetwork.boundaryLoss_eq_zero_of_exact id φ_bc
      pts_bc hbc,
    add_zero, add_zero]

/-- Any field `v` matching the governing equation, initial condition, boundary condition, and
observational data at all sampled points achieves `piDeepONetTotalLoss = 0`. -/
theorem piDeepONetTotalLoss_eq_zero_of_exact (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y) {v : Ω → Y}
    (hres : ∀ i, D v (pts_res i) = f (pts_res i)) (hic : ∀ j, v (pts_ic j) = φ_ic (pts_ic j))
    (hbc : ∀ k, v (pts_bc k) = φ_bc (pts_bc k)) (hdata : ∀ l, v (obs_pts l) = obs_u l) :
    piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u v = 0 := by
  rw [piDeepONetTotalLoss_def,
    piDeepONetPhysicalLoss_eq_zero_of_exact D f φ_ic φ_bc pts_res pts_ic pts_bc hres hic hbc,
    NeuralNetwork.dataLoss_eq_zero_of_exact obs_pts obs_u hdata, add_zero]

/-- Global optimality of exact solutions for `piDeepONetPhysicalLoss` over all fields `Ω → Y`. -/
theorem isMinOn_piDeepONetPhysicalLoss_of_exact (D : (Ω → Y) → Ω → W) (f : Ω → W)
    (φ_ic φ_bc : Ω → Y) (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω) {v : Ω → Y}
    (hres : ∀ i, D v (pts_res i) = f (pts_res i)) (hic : ∀ j, v (pts_ic j) = φ_ic (pts_ic j))
    (hbc : ∀ k, v (pts_bc k) = φ_bc (pts_bc k)) :
    IsMinOn (piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc) Set.univ v := by
  intro w _
  rw [piDeepONetPhysicalLoss_eq_zero_of_exact D f φ_ic φ_bc pts_res pts_ic pts_bc hres hic hbc]
  exact piDeepONetPhysicalLoss_nonneg D f φ_ic φ_bc pts_res pts_ic pts_bc w

/-- Global optimality of exact solutions for `piDeepONetTotalLoss` over all fields `Ω → Y`. -/
theorem isMinOn_piDeepONetTotalLoss_of_exact (D : (Ω → Y) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → Y)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y) {v : Ω → Y}
    (hres : ∀ i, D v (pts_res i) = f (pts_res i)) (hic : ∀ j, v (pts_ic j) = φ_ic (pts_ic j))
    (hbc : ∀ k, v (pts_bc k) = φ_bc (pts_bc k)) (hdata : ∀ l, v (obs_pts l) = obs_u l) :
    IsMinOn (piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u) Set.univ v := by
  intro w _
  rw [piDeepONetTotalLoss_eq_zero_of_exact D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u
    hres hic hbc hdata]
  exact piDeepONetTotalLoss_nonneg D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u w

end Losses

section NormedZeroIff

variable {Ω Y' W' : Type*} [NormedAddCommGroup Y'] [NormedAddCommGroup W']
variable {ι_res ι_ic ι_bc ι_d : Type*} [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_d]

/-- On nonempty residual, initial, and boundary collocation grids in normed spaces,
`piDeepONetPhysicalLoss` vanishes if and only if the residual, initial condition, and boundary
condition vanish at every sampled collocation point. -/
theorem piDeepONetPhysicalLoss_eq_zero_iff [Nonempty ι_res] [Nonempty ι_ic] [Nonempty ι_bc]
    (D : (Ω → Y') → Ω → W') (f : Ω → W') (φ_ic φ_bc : Ω → Y')
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω) (v : Ω → Y') :
    piDeepONetPhysicalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc v = 0 ↔
      (∀ i, D v (pts_res i) = f (pts_res i)) ∧
      (∀ j, v (pts_ic j) = φ_ic (pts_ic j)) ∧
      (∀ k, v (pts_bc k) = φ_bc (pts_bc k)) := by
  rw [piDeepONetPhysicalLoss_def,
    add_eq_zero_iff_of_nonneg
      (add_nonneg (NeuralNetwork.physicsLoss_nonneg D f pts_res v)
        (NeuralNetwork.dirichletBoundaryLoss_nonneg φ_ic pts_ic v))
      (NeuralNetwork.dirichletBoundaryLoss_nonneg φ_bc pts_bc v),
    add_eq_zero_iff_of_nonneg (NeuralNetwork.physicsLoss_nonneg D f pts_res v)
      (NeuralNetwork.dirichletBoundaryLoss_nonneg φ_ic pts_ic v),
    NeuralNetwork.physicsLoss_eq_zero_iff, NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff,
    NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff, and_assoc]

/-- On nonempty residual, initial, boundary, and observation grids in normed spaces,
`piDeepONetTotalLoss` vanishes if and only if all governing-equation residuals, initial conditions,
boundary conditions, and data errors vanish at every sampled point. -/
theorem piDeepONetTotalLoss_eq_zero_iff
    [Nonempty ι_res] [Nonempty ι_ic] [Nonempty ι_bc] [Nonempty ι_d]
    (D : (Ω → Y') → Ω → W') (f : Ω → W') (φ_ic φ_bc : Ω → Y')
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (obs_u : ι_d → Y') (v : Ω → Y') :
    piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u v = 0 ↔
      (∀ i, D v (pts_res i) = f (pts_res i)) ∧
      (∀ j, v (pts_ic j) = φ_ic (pts_ic j)) ∧
      (∀ k, v (pts_bc k) = φ_bc (pts_bc k)) ∧
      (∀ l, v (obs_pts l) = obs_u l) := by
  rw [piDeepONetTotalLoss_def,
    add_eq_zero_iff_of_nonneg
      (piDeepONetPhysicalLoss_nonneg D f φ_ic φ_bc pts_res pts_ic pts_bc v)
      (NeuralNetwork.dataLoss_nonneg obs_pts obs_u v),
    piDeepONetPhysicalLoss_eq_zero_iff, NeuralNetwork.dataLoss_eq_zero_iff, and_assoc, and_assoc]

end NormedZeroIff

section DeepONetObjectives

variable {W : Type*} [SeminormedAddCommGroup W] {branchInDim trunkInDim outDim latentPerCoord : ℕ}
variable {ι_res ι_ic ι_bc ι_d : Type*} [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_d]

/-- Physics-informed physical loss `L_phy(D.eval a g_enc)` of a `DeepONet` evaluated on encoded
branch vector `g_enc : Fin branchInDim → ℝ`. -/
noncomputable def DeepONet.physicalLoss (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    (a : ℝ → ℝ) (op : (EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim)) →
      EuclideanSpace ℝ (Fin trunkInDim) → W)
    (f : EuclideanSpace ℝ (Fin trunkInDim) → W)
    (φ_ic φ_bc : EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim))
    (pts_res : ι_res → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_ic : ι_ic → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_bc : ι_bc → EuclideanSpace ℝ (Fin trunkInDim))
    (g_enc : Fin branchInDim → ℝ) : ℝ :=
  piDeepONetPhysicalLoss op f φ_ic φ_bc pts_res pts_ic pts_bc (D.eval a g_enc)

/-- Definitional expansion of `DeepONet.physicalLoss`. -/
theorem DeepONet.physicalLoss_def (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    (a : ℝ → ℝ) (op : (EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim)) →
      EuclideanSpace ℝ (Fin trunkInDim) → W)
    (f : EuclideanSpace ℝ (Fin trunkInDim) → W)
    (φ_ic φ_bc : EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim))
    (pts_res : ι_res → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_ic : ι_ic → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_bc : ι_bc → EuclideanSpace ℝ (Fin trunkInDim))
    (g_enc : Fin branchInDim → ℝ) :
    D.physicalLoss a op f φ_ic φ_bc pts_res pts_ic pts_bc g_enc =
      piDeepONetPhysicalLoss op f φ_ic φ_bc pts_res pts_ic pts_bc (D.eval a g_enc) := rfl

@[simp, grind =]
lemma DeepONet.physicalLoss_apply (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    (a : ℝ → ℝ) (op : (EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim)) →
      EuclideanSpace ℝ (Fin trunkInDim) → W)
    (f : EuclideanSpace ℝ (Fin trunkInDim) → W)
    (φ_ic φ_bc : EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim))
    (pts_res : ι_res → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_ic : ι_ic → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_bc : ι_bc → EuclideanSpace ℝ (Fin trunkInDim))
    (g_enc : Fin branchInDim → ℝ) :
    D.physicalLoss a op f φ_ic φ_bc pts_res pts_ic pts_bc g_enc =
      piDeepONetPhysicalLoss op f φ_ic φ_bc pts_res pts_ic pts_bc (D.eval a g_enc) := rfl

/-- Total physics-informed and observational loss `L(D.eval a g_enc)` of a `DeepONet` evaluated on
encoded branch vector `g_enc : Fin branchInDim → ℝ`. -/
noncomputable def DeepONet.totalLoss (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    (a : ℝ → ℝ) (op : (EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim)) →
      EuclideanSpace ℝ (Fin trunkInDim) → W)
    (f : EuclideanSpace ℝ (Fin trunkInDim) → W)
    (φ_ic φ_bc : EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim))
    (pts_res : ι_res → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_ic : ι_ic → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_bc : ι_bc → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_pts : ι_d → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_u : ι_d → EuclideanSpace ℝ (Fin outDim))
    (g_enc : Fin branchInDim → ℝ) : ℝ :=
  piDeepONetTotalLoss op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u (D.eval a g_enc)

/-- Definitional expansion of `DeepONet.totalLoss`. -/
theorem DeepONet.totalLoss_def (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    (a : ℝ → ℝ) (op : (EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim)) →
      EuclideanSpace ℝ (Fin trunkInDim) → W)
    (f : EuclideanSpace ℝ (Fin trunkInDim) → W)
    (φ_ic φ_bc : EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim))
    (pts_res : ι_res → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_ic : ι_ic → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_bc : ι_bc → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_pts : ι_d → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_u : ι_d → EuclideanSpace ℝ (Fin outDim))
    (g_enc : Fin branchInDim → ℝ) :
    D.totalLoss a op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u g_enc =
      piDeepONetTotalLoss op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u
        (D.eval a g_enc) := rfl

@[simp, grind =]
lemma DeepONet.totalLoss_apply (D : DeepONet branchInDim trunkInDim outDim latentPerCoord)
    (a : ℝ → ℝ) (op : (EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim)) →
      EuclideanSpace ℝ (Fin trunkInDim) → W)
    (f : EuclideanSpace ℝ (Fin trunkInDim) → W)
    (φ_ic φ_bc : EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim))
    (pts_res : ι_res → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_ic : ι_ic → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_bc : ι_bc → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_pts : ι_d → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_u : ι_d → EuclideanSpace ℝ (Fin outDim))
    (g_enc : Fin branchInDim → ℝ) :
    D.totalLoss a op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u g_enc =
      piDeepONetTotalLoss op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u
        (D.eval a g_enc) := rfl

/-- Parameter-space global optimality: any `D₀ : DeepONet branchInDim trunkInDim outDim
latentPerCoord` whose realization on `g_enc` satisfies the sampled governing, initial, boundary,
and data equations globally minimizes `D ↦ D.totalLoss ... g_enc` over `Set.univ`. -/
theorem DeepONet.isMinOn_totalLoss_of_exact (a : ℝ → ℝ)
    (op : (EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim)) →
      EuclideanSpace ℝ (Fin trunkInDim) → W)
    (f : EuclideanSpace ℝ (Fin trunkInDim) → W)
    (φ_ic φ_bc : EuclideanSpace ℝ (Fin trunkInDim) → EuclideanSpace ℝ (Fin outDim))
    (pts_res : ι_res → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_ic : ι_ic → EuclideanSpace ℝ (Fin trunkInDim))
    (pts_bc : ι_bc → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_pts : ι_d → EuclideanSpace ℝ (Fin trunkInDim))
    (obs_u : ι_d → EuclideanSpace ℝ (Fin outDim))
    (g_enc : Fin branchInDim → ℝ)
    {D₀ : DeepONet branchInDim trunkInDim outDim latentPerCoord}
    (hres : ∀ i, op (D₀.eval a g_enc) (pts_res i) = f (pts_res i))
    (hic : ∀ j, D₀.eval a g_enc (pts_ic j) = φ_ic (pts_ic j))
    (hbc : ∀ k, D₀.eval a g_enc (pts_bc k) = φ_bc (pts_bc k))
    (hdata : ∀ l, D₀.eval a g_enc (obs_pts l) = obs_u l) :
    IsMinOn (fun D : DeepONet branchInDim trunkInDim outDim latentPerCoord ↦
      D.totalLoss a op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u g_enc)
      Set.univ D₀ := by
  intro D _
  change D₀.totalLoss a op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u g_enc ≤
    D.totalLoss a op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u g_enc
  rw [DeepONet.totalLoss_def, DeepONet.totalLoss_def,
    piDeepONetTotalLoss_eq_zero_of_exact op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u
      hres hic hbc hdata]
  exact piDeepONetTotalLoss_nonneg op f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u
    (D.eval a g_enc)

end DeepONetObjectives

/-! ### Bridges Between `dataLoss`, `l2GridNorm`, `rootMeanSquareError`, and `relativeL2Error` -/

section RelativeL2Bridges

variable {Ω : Type*} {ι_d : Type*} [Fintype ι_d]

/-- Exact bridge between scalar `NeuralNetwork.dataLoss` and squared
`NumericalAnalysis.rootMeanSquareError`. -/
theorem dataLoss_eq_rootMeanSquareError_sq (obs_pts : ι_d → Ω) (obs_u : ι_d → ℝ)
    (u_approx : Ω → ℝ) :
    NeuralNetwork.dataLoss obs_pts obs_u u_approx =
      NumericalAnalysis.rootMeanSquareError (u_approx ∘ obs_pts) obs_u ^ 2 := by
  rw [NeuralNetwork.dataLoss_def, NumericalAnalysis.rootMeanSquareError_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]

/-- Exact unconditional bridge between `dataLoss * |ι_d|` and the squared discrete $\ell^2$ error
`(l2GridNorm (obs_u - u_approx ∘ obs_pts)) ^ 2`. -/
theorem dataLoss_mul_card_eq_l2GridNorm_sq (obs_pts : ι_d → Ω) (obs_u : ι_d → ℝ)
    (u_approx : Ω → ℝ) :
    NeuralNetwork.dataLoss obs_pts obs_u u_approx * (Fintype.card ι_d : ℝ) =
      NumericalAnalysis.l2GridNorm (obs_u - u_approx ∘ obs_pts) ^ 2 := by
  rw [NeuralNetwork.dataLoss_def, NumericalAnalysis.l2GridNorm_sq]
  by_cases hne : Nonempty ι_d
  · have hcard : (Fintype.card ι_d : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [div_mul_cancel₀ _ hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs, sq_abs]
    ring
  · have : IsEmpty ι_d := not_nonempty_iff.mp hne
    simp

/-- Exact bridge between `NeuralNetwork.dataLoss` and `NumericalAnalysis.relativeL2Error` for
`obs_u ≠ 0`. -/
theorem dataLoss_mul_card_eq_relativeL2Error_sq_mul (obs_pts : ι_d → Ω) {obs_u : ι_d → ℝ}
    (hu : obs_u ≠ 0) (u_approx : Ω → ℝ) :
    NeuralNetwork.dataLoss obs_pts obs_u u_approx * (Fintype.card ι_d : ℝ) =
      NumericalAnalysis.relativeL2Error obs_u (u_approx ∘ obs_pts) ^ 2 *
        NumericalAnalysis.l2GridNorm obs_u ^ 2 := by
  rw [dataLoss_mul_card_eq_l2GridNorm_sq,
    NumericalAnalysis.l2GridNorm_sub_eq_relativeL2Error_mul hu, mul_pow]

/-- Exact bridge between `NeuralNetwork.dataLoss` against a reference solution `u_true : Ω → ℝ` and
`NumericalAnalysis.relativeL2Error` whenever `u_true ∘ obs_pts ≠ 0`:
`dataLoss * |ι_d| = relativeL2Error ^ 2 * l2GridNorm ^ 2`. -/
theorem dataLoss_comp_mul_card_eq_relativeL2Error_sq_mul (obs_pts : ι_d → Ω) {u_true : Ω → ℝ}
    (hu : u_true ∘ obs_pts ≠ 0) (u_approx : Ω → ℝ) :
    NeuralNetwork.dataLoss obs_pts (u_true ∘ obs_pts) u_approx * (Fintype.card ι_d : ℝ) =
      NumericalAnalysis.relativeL2Error (u_true ∘ obs_pts) (u_approx ∘ obs_pts) ^ 2 *
        NumericalAnalysis.l2GridNorm (u_true ∘ obs_pts) ^ 2 :=
  dataLoss_mul_card_eq_relativeL2Error_sq_mul obs_pts hu u_approx

/-- Unconditional recovery of `NumericalAnalysis.relativeL2Error` from `NeuralNetwork.dataLoss`:
`relativeL2Error (u_true ∘ obs_pts) (u_approx ∘ obs_pts) = √(dataLoss * |ι_d|) / l2GridNorm`. -/
theorem relativeL2Error_eq_sqrt_dataLoss_mul_card_div (obs_pts : ι_d → Ω)
    (u_true u_approx : Ω → ℝ) :
    NumericalAnalysis.relativeL2Error (u_true ∘ obs_pts) (u_approx ∘ obs_pts) =
      Real.sqrt (NeuralNetwork.dataLoss obs_pts (u_true ∘ obs_pts) u_approx *
        (Fintype.card ι_d : ℝ)) /
        NumericalAnalysis.l2GridNorm (u_true ∘ obs_pts) := by
  rw [dataLoss_mul_card_eq_l2GridNorm_sq, Real.sqrt_sq (NumericalAnalysis.l2GridNorm_nonneg _),
    NumericalAnalysis.relativeL2Error_def]

/-- Testing relative $\ell^2$ error bound controlled by `piDeepONetTotalLoss`: for any governing
operator `D`, initial/boundary targets `φ_ic`, `φ_bc`, and collocation sets, the relative $\ell^2$
error on `obs_pts` is bounded above by `√(piDeepONetTotalLoss * |ι_d|) / l2GridNorm`. -/
theorem relativeL2Error_le_sqrt_piDeepONetTotalLoss_mul_card_div
    {W : Type*} [SeminormedAddCommGroup W]
    {ι_res ι_ic ι_bc : Type*} [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc]
    (D : (Ω → ℝ) → Ω → W) (f : Ω → W) (φ_ic φ_bc : Ω → ℝ)
    (pts_res : ι_res → Ω) (pts_ic : ι_ic → Ω) (pts_bc : ι_bc → Ω)
    (obs_pts : ι_d → Ω) (u_true u_approx : Ω → ℝ) :
    NumericalAnalysis.relativeL2Error (u_true ∘ obs_pts) (u_approx ∘ obs_pts) ≤
      Real.sqrt (piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts
        (u_true ∘ obs_pts) u_approx * (Fintype.card ι_d : ℝ)) /
        NumericalAnalysis.l2GridNorm (u_true ∘ obs_pts) := by
  rw [relativeL2Error_eq_sqrt_dataLoss_mul_card_div]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (NumericalAnalysis.l2GridNorm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (dataLoss_le_piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts
      (u_true ∘ obs_pts) u_approx)
    (Nat.cast_nonneg _)

end RelativeL2Bridges

/-! ### Non-Vacuity and Sharpness Witnesses -/

section LossWitness

private def witnessBranchNet (bias : ℝ) : NeuralNetwork.ANN :=
  ⟨1, 1, NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ bias⟩⟩

private def witnessTrunkNet : NeuralNetwork.ANN :=
  ⟨2, 1, NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, fun _ ↦ 0⟩⟩

private def witnessScalarSpaceTimeNet (bias : ℝ) : DeepONet 1 2 1 1 :=
  ⟨witnessBranchNet bias, witnessTrunkNet, rfl, rfl, rfl, rfl⟩

private lemma witnessScalarSpaceTimeNet_eval (bias : ℝ) (g_enc : Fin 1 → ℝ) (x t : ℝ) :
    (witnessScalarSpaceTimeNet bias).evalScalarSpaceTime Real.tanh g_enc (x, t) =
      (g_enc 0 + bias) * x := by
  simp [DeepONet.evalScalarSpaceTime_apply, DeepONet.evalScalar_def,
    DeepONet.branchEval_def, DeepONet.trunkEval_def, witnessScalarSpaceTimeNet,
    witnessBranchNet, witnessTrunkNet, Matrix.mulVec, dotProduct]

/-- Joint non-vacuity and sharpness witness on spatiotemporal `ℝ × ℝ`: there exist nonempty
collocation, initial, boundary, and observation grids, a nonzero reference field `u_true`, an
encoded sensor vector `g_enc : Fin 1 → ℝ`, an exact rank-`1` `DeepONet 1 2 1 1` achieving
`piDeepONetTotalLoss = 0` and `relativeL2Error = 0` (hence globally optimal), and a perturbed
rank-`1` `DeepONet 1 2 1 1` with strictly positive `piDeepONetTotalLoss` and strictly positive
`relativeL2Error`. -/
theorem exists_exact_and_perturbed_piDeepONetTotalLoss :
    ∃ (D : ((ℝ × ℝ) → ℝ) → (ℝ × ℝ) → ℝ) (f φ_ic φ_bc u_true : (ℝ × ℝ) → ℝ)
      (pts_res pts_ic pts_bc obs_pts : Fin 1 → (ℝ × ℝ))
      (g_enc : Fin 1 → ℝ) (net_exact net_pert : DeepONet 1 2 1 1),
      u_true ∘ obs_pts ≠ 0 ∧
      piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts (u_true ∘ obs_pts)
        (net_exact.evalScalarSpaceTime Real.tanh g_enc) = 0 ∧
      NumericalAnalysis.relativeL2Error (u_true ∘ obs_pts)
        (net_exact.evalScalarSpaceTime Real.tanh g_enc ∘ obs_pts) = 0 ∧
      0 < piDeepONetTotalLoss D f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts (u_true ∘ obs_pts)
        (net_pert.evalScalarSpaceTime Real.tanh g_enc) ∧
      0 < NumericalAnalysis.relativeL2Error (u_true ∘ obs_pts)
        (net_pert.evalScalarSpaceTime Real.tanh g_enc ∘ obs_pts) := by
  let g_enc : Fin 1 → ℝ := fun _ ↦ 1
  let u_true : (ℝ × ℝ) → ℝ := fun p ↦ p.1
  let pts : Fin 1 → (ℝ × ℝ) := fun _ ↦ (2, 0)
  have hexact_eq : (witnessScalarSpaceTimeNet 0).evalScalarSpaceTime Real.tanh g_enc = u_true := by
    ext ⟨x, t⟩
    rw [witnessScalarSpaceTimeNet_eval]
    simp [g_enc, u_true]
  have hpert_at :
      (witnessScalarSpaceTimeNet 1).evalScalarSpaceTime Real.tanh g_enc (2, 0) = 4 := by
    rw [witnessScalarSpaceTimeNet_eval]
    simp [g_enc]
    norm_num
  have hu_nz : u_true ∘ pts ≠ 0 := fun h ↦ by simpa [u_true, pts] using congrFun h 0
  have hpert_ne :
      (witnessScalarSpaceTimeNet 1).evalScalarSpaceTime Real.tanh g_enc ∘ pts ≠ u_true ∘ pts := by
    intro h
    have h0 := congrFun h 0
    simp only [Function.comp_apply, pts, u_true] at h0
    linarith [hpert_at]
  refine ⟨id, u_true, u_true, u_true, u_true, pts, pts, pts, pts, g_enc,
    witnessScalarSpaceTimeNet 0, witnessScalarSpaceTimeNet 1, hu_nz, ?_, ?_, ?_, ?_⟩
  · rw [hexact_eq]
    exact piDeepONetTotalLoss_eq_zero_of_exact id u_true u_true u_true pts pts pts pts
      (u_true ∘ pts) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [hexact_eq, NumericalAnalysis.relativeL2Error_self]
  · have hdata_pos : 0 < NeuralNetwork.dataLoss pts (u_true ∘ pts)
        ((witnessScalarSpaceTimeNet 1).evalScalarSpaceTime Real.tanh g_enc) := by
      refine lt_of_le_of_ne (NeuralNetwork.dataLoss_nonneg _ _ _) (Ne.symm ?_)
      intro hzero
      rw [NeuralNetwork.dataLoss_eq_zero_iff] at hzero
      exact hpert_ne (funext hzero)
    exact lt_of_lt_of_le hdata_pos
      (dataLoss_le_piDeepONetTotalLoss id u_true u_true u_true pts pts pts pts (u_true ∘ pts) _)
  · exact (NumericalAnalysis.relativeL2Error_pos_iff hu_nz).mpr hpert_ne

/-- Decoupled smoothness witness with a discontinuous Heaviside step input: the indicator function
`u_step(x) = 1_{[0, ∞)}(x_0)` on `EuclideanSpace ℝ (Fin 1)` is discontinuous at `0`, yet encoding
`u_step` via `scalarSensorEncode` at `x = 0` and evaluating a `Real.tanh`-activated `DeepONet
1 2 1 1` produces a `C^∞`-smooth, spatially nonconstant field on `ℝ × ℝ`. -/
theorem exists_smooth_evalScalarSpaceTime_of_discontinuous_step :
    ∃ (D : DeepONet 1 2 1 1) (sensors : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (u_step : EuclideanSpace ℝ (Fin 1) → ℝ),
      ¬ Continuous u_step ∧
      ContDiff ℝ ⊤ (D.evalScalarSpaceTime Real.tanh (scalarSensorEncode sensors u_step)) ∧
      D.evalScalarSpaceTime Real.tanh (scalarSensorEncode sensors u_step) (0, 0) ≠
        D.evalScalarSpaceTime Real.tanh (scalarSensorEncode sensors u_step) (1, 0) ∧
      D.evalScalarSpaceTime Real.tanh (scalarSensorEncode sensors u_step) (1, 0) ≠
        D.evalScalarSpaceTime Real.tanh (scalarSensorEncode sensors 0) (1, 0) := by
  let sensors : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let u_step : EuclideanSpace ℝ (Fin 1) → ℝ :=
    Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) ∘ fun x ↦ x 0
  have hdis : ¬ Continuous u_step := by
    intro hcont
    have hcomp : Continuous (fun t : ℝ ↦ u_step (WithLp.toLp 2 ![t])) :=
      hcont.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j ↦ Fin.cases continuous_id (fun i ↦ Fin.elim0 i) j))
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (Metric.continuousAt_iff.mp (hcomp.continuousAt (x := 0))) (1 / 2) (by norm_num)
    have hdist : dist (-(δ / 2)) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith
    have hclose := hδ hdist
    have hneg : u_step (WithLp.toLp 2 ![-(δ / 2)]) = 0 := by
      simp [u_step, Set.indicator_of_notMem, show ¬ ((0 : ℝ) ≤ -(δ / 2)) by linarith]
    have hzero : u_step (WithLp.toLp 2 ![(0 : ℝ)]) = 1 := by
      simp [u_step]
    rw [hneg, hzero, Real.dist_eq, zero_sub, abs_neg, abs_of_pos zero_lt_one] at hclose
    linarith
  have henc_step : scalarSensorEncode sensors u_step 0 = 1 := by
    simp [sensors, u_step]
  have henc_zero : scalarSensorEncode sensors 0 0 = 0 := rfl
  refine ⟨witnessScalarSpaceTimeNet 0, sensors, u_step, hdis,
    (witnessScalarSpaceTimeNet 0).contDiff_evalScalarSpaceTime_tanh _, ?_, ?_⟩
  · rw [witnessScalarSpaceTimeNet_eval, witnessScalarSpaceTimeNet_eval, henc_step]
    norm_num
  · rw [witnessScalarSpaceTimeNet_eval, witnessScalarSpaceTimeNet_eval, henc_step, henc_zero]
    norm_num

end LossWitness

end DeepOperator
