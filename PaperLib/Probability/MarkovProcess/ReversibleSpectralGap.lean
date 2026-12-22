module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.FiniteDiscrepancy

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reversible CTMC Generators, Variational Spectral Gap, and Lie–Trotter Splitting

Develops reversible finite-state continuous-time Markov chain generators (`IsReversibleGenerator`),
continuous-time Dirichlet forms (`ctmcDirichletForm`) unified with discrete-time Markov Dirichlet
forms (`Matrix.dirichletForm` on `uniformizedChain`) and resistor-network Dirichlet forms
(`ElectricalNetwork.ResistorNetwork.dirichletForm`), the variational spectral gap
(`ctmcSpectralGap`) with its symmetrized matrix eigenvalue identity, `EuclideanSpace` inner-product
equivalence (`toPiEuclideanEquiv`), and real eigenfunction attainment, $\ell^2(\pi)$ semigroup
contraction, ultracontractive $2t$ composition bounds, Lie–Trotter generator splitting (`Q₁ + Q₂`),
and reversibility / spectral-gap witnesses.

## Main declarations

* `Matrix.IsReversibleGenerator`, `Matrix.ctmcDirichletForm`,
  `Matrix.ctmcDirichletForm_eq_dirichletForm_uniformizedChain`,
  `Matrix.ctmcDirichletForm_self_eq_dirichletEnergy_uniformizedChain`,
  `Matrix.IsReversibleGenerator.toResistorNetwork`,
  `Matrix.IsReversibleGenerator.ctmcDirichletForm_eq_resistorNetwork_dirichletForm`,
  `Matrix.ctmcDirichletForm_eq_half_sum`, `Matrix.ctmcDirichletForm_self_nonneg`.
* `Matrix.ctmcSpectralGap`, `Matrix.ctmcSpectralGap_mul_ctmcVar_le`,
  `Matrix.toPiEuclideanEquiv`, `Matrix.ctmcDirichletForm_eq_euclidean_inner`,
  `Matrix.ctmcSpectralGap_eq_eigenvaluesInc`, `Matrix.exists_eigenfunction_ctmcSpectralGap`,
  `Matrix.half_mul_exp_neg_ctmcSpectralGap_le_ctmcMaxTvDist`.
* `Matrix.ctmcVar_exp_smul_mulVec_le`, `Matrix.l2DivVec_exp_add_smul_le`,
  `Matrix.l2DivVec_exp_smul_le`, `Matrix.le_ctmcSpectralGap_of_l2DivVec_le_mul_exp`.
* `Matrix.exp_two_mul_smul_div_sub_one`, `Matrix.linfDivVec_exp_two_mul_le_sup_sq`,
  `Matrix.linfDivVec_exp_two_mul_le_div_mul_exp`, `Matrix.sepDistVec_exp_two_mul_le_div_mul_exp`.
* `Matrix.isStochasticMatrix_lieTrotter_pow`, `Matrix.vecMul_exp_smul_add_eq_self`,
  `Matrix.vecMul_lieTrotter_pow_eq_self`, `Matrix.linfty_opNorm_lieTrotter_pow_sub_le`,
  `Matrix.tvDistVec_lieTrotter_pow_le`, `Matrix.ctmcSpectralGap_flipGeneratorFinTwo`.

## References

* Justin Salez, *Universality of cutoff for exclusion with reservoirs*, arXiv:2201.03463 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology RealInnerProductSpace
open Filter Finset MeasureTheory

namespace Matrix
open ProbabilityTheory

/-! ### 1. Reversible CTMC generators and Dirichlet forms -/

section ReversibleAndDirichlet
variable {S : Type*} [Fintype S] {Q : Matrix S S ℝ} {π : S → ℝ}
/-- A matrix $Q$ is a *reversible Markov generator* with respect to $\pi$ if $Q$ is a Markov
generator, $\pi$ is a probability distribution, and $\pi(x)\,Q(x, y) = \pi(y)\,Q(y, x)$. -/
def IsReversibleGenerator (Q : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  Q.IsMarkovGenerator ∧ IsProbDist π ∧ ∀ x y : S, π x * Q x y = π y * Q y x

theorem isReversibleGenerator_def (Q : Matrix S S ℝ) (π : S → ℝ) :
    Q.IsReversibleGenerator π =
      (Q.IsMarkovGenerator ∧ IsProbDist π ∧ ∀ x y, π x * Q x y = π y * Q y x) := rfl

@[simp, grind =] theorem isReversibleGenerator_iff :
    Q.IsReversibleGenerator π ↔
      Q.IsMarkovGenerator ∧ IsProbDist π ∧ ∀ x y, π x * Q x y = π y * Q y x := Iff.rfl

theorem IsReversibleGenerator.isMarkovGenerator (h : Q.IsReversibleGenerator π) :
    Q.IsMarkovGenerator := h.1

theorem IsReversibleGenerator.isProbDist (h : Q.IsReversibleGenerator π) : IsProbDist π := h.2.1

theorem IsReversibleGenerator.detailed_balance (h : Q.IsReversibleGenerator π) (x y : S) :
    π x * Q x y = π y * Q y x := h.2.2 x y

theorem IsReversibleGenerator.isReversibleMeasure (h : Q.IsReversibleGenerator π) :
    IsReversibleMeasure Q π := h.2.2

/-- Every reversible Markov generator has $\pi$ as a stationary distribution (`π ᵥ* Q = 0`). -/
theorem IsReversibleGenerator.vecMul_eq_zero (h : Q.IsReversibleGenerator π) : π ᵥ* Q = 0 := by
  ext y; simp only [vecMul, dotProduct, Pi.zero_apply]
  calc ∑ x : S, π x * Q x y = ∑ x : S, π y * Q y x := sum_congr rfl fun x _ ↦ h.detailed_balance x y
    _ = π y * ∑ x : S, Q y x := (mul_sum ..).symm
    _ = 0 := by rw [h.isMarkovGenerator.row_sum y, mul_zero]

/-- $\ell^2(\pi)$ self-adjointness: $\langle Q f, g \rangle_\pi = \langle f, Q g \rangle_\pi$. -/
theorem IsReversibleGenerator.l2Inner_mulVec_eq (h : Q.IsReversibleGenerator π) (f g : S → ℝ) :
    l2Inner π (Q *ᵥ f) g = l2Inner π f (Q *ᵥ g) :=
  ProbabilityTheory.l2Inner_mulVec_eq h.isReversibleMeasure f g

/-- **Semigroup detailed balance**: $\pi(x)\,(e^{t Q})_{x, y} = \pi(y)\,(e^{t Q})_{y, x}$. -/
theorem IsReversibleGenerator.mul_exp_smul_comm [DecidableEq S] (h : Q.IsReversibleGenerator π)
    (t : ℝ) (x y : S) :
    π x * NormedSpace.exp (t • Q) x y = π y * NormedSpace.exp (t • Q) y x := by
  have hP : IsReversibleMeasure (uniformizedChain Q 1) π :=
    (detailedBalance_uniformizedChain_iff Q one_ne_zero π).mpr h.detailed_balance
  refine ((hasSum_exp_smul_uniformizedChain_apply Q one_ne_zero t x y).mul_left (π x)).unique
    (((hasSum_exp_smul_uniformizedChain_apply Q one_ne_zero t y x).mul_left (π y)).congr_fun
      fun n ↦ ?_)
  linear_combination (Real.exp (-(1 * t)) * ((1 * t) ^ n / (n.factorial : ℝ))) * (hP.pow n x y)

/-- Under `IsReversibleGenerator Q π`, `NormedSpace.exp (t • Q)` is $\pi$-reversible. -/
theorem IsReversibleGenerator.isReversibleMeasure_exp_smul [DecidableEq S]
    (h : Q.IsReversibleGenerator π) (t : ℝ) : IsReversibleMeasure (NormedSpace.exp (t • Q)) π :=
  h.mul_exp_smul_comm t

/-- Under `IsReversibleGenerator Q π` and $\pi > 0$, `symmetrizedMarkov (-Q) π` is Hermitian. -/
theorem IsReversibleGenerator.isHermitian_symmetrizedMarkov_neg (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ x, 0 < π x) : (symmetrizedMarkov (-Q) π).IsHermitian :=
  isHermitian_iff_isSymm.mpr <|
    isSymm_symmetrizedMarkov (fun x y ↦ by simp [h.detailed_balance x y]) hπ_pos

/-- Continuous-time Dirichlet form $\mathcal{E}_{Q,\pi}(f, g) = -\langle f, Q g \rangle_\pi$,
defined directly via the rate-$1$ uniformized discrete-time Dirichlet form. -/
noncomputable def ctmcDirichletForm (Q : Matrix S S ℝ) (π f g : S → ℝ) : ℝ :=
  (@Matrix.uniformizedChain S (Classical.decEq S) Q 1).dirichletForm π f g

theorem ctmcDirichletForm_def (Q : Matrix S S ℝ) (π f g : S → ℝ) :
    Q.ctmcDirichletForm π f g = -l2Inner π f (Q *ᵥ g) := by
  classical
  rw [ctmcDirichletForm, Matrix.dirichletForm_def, Matrix.uniformizedChain_def,
    inv_one, one_smul, add_mulVec, one_mulVec, sub_add_cancel_left]
  simp only [l2Inner_def, Pi.neg_apply, mul_neg, sum_neg_distrib]

/-- Scaling bridge between `ctmcDirichletForm` and the discrete-time `Matrix.dirichletForm` of any
nonzero-rate uniformized chain `Q.uniformizedChain c`. -/
theorem ctmcDirichletForm_eq_dirichletForm_uniformizedChain [DecidableEq S] {c : ℝ} (hc : c ≠ 0)
    (Q : Matrix S S ℝ) (π f g : S → ℝ) :
    Q.ctmcDirichletForm π f g = c * (Q.uniformizedChain c).dirichletForm π f g := by
  rw [ctmcDirichletForm_def, Matrix.dirichletForm_def, Matrix.uniformizedChain_def,
    add_mulVec, one_mulVec, smul_mulVec, sub_add_cancel_left, ← neg_smul,
    l2Inner_comm π f (-c⁻¹ • (Q *ᵥ g)), l2Inner_smul_left, l2Inner_comm π (Q *ᵥ g) f,
    ← mul_assoc, mul_neg, mul_inv_cancel₀ hc, neg_one_mul]

/-- Diagonal energy bridge between `ctmcDirichletForm` and `Matrix.dirichletEnergy` of any
nonzero-rate uniformized chain `Q.uniformizedChain c`. -/
theorem ctmcDirichletForm_self_eq_dirichletEnergy_uniformizedChain [DecidableEq S] {c : ℝ}
    (hc : c ≠ 0) (Q : Matrix S S ℝ) (π f : S → ℝ) :
    Q.ctmcDirichletForm π f f = c * (Q.uniformizedChain c).dirichletEnergy π f := by
  rw [Matrix.dirichletEnergy_def, ctmcDirichletForm_eq_dirichletForm_uniformizedChain hc]

/-- Symmetry of `ctmcDirichletForm` for a reversible Markov generator, routed via
`Matrix.dirichletForm_symm` on `Q.uniformizedChain 1`. -/
theorem ctmcDirichletForm_comm (h : Q.IsReversibleGenerator π) (f g : S → ℝ) :
    Q.ctmcDirichletForm π f g = Q.ctmcDirichletForm π g f := by
  classical
  have hrev : IsReversibleMeasure (Q.uniformizedChain 1) π :=
    (detailedBalance_uniformizedChain_iff Q one_ne_zero π).mpr h.detailed_balance
  rw [ctmcDirichletForm_eq_dirichletForm_uniformizedChain one_ne_zero Q π f g,
    ctmcDirichletForm_eq_dirichletForm_uniformizedChain one_ne_zero Q π g f,
    Matrix.dirichletForm_symm hrev f g]

/-- **Symmetric difference identity for the Dirichlet form**. -/
theorem ctmcDirichletForm_eq_half_sum (h : Q.IsReversibleGenerator π) (f g : S → ℝ) :
    Q.ctmcDirichletForm π f g =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * Q x y * (f x - f y) * (g x - g y) := by
  have h1 : ∑ x : S, ∑ y : S, π x * Q x y * f x * (g x - g y) = Q.ctmcDirichletForm π f g := by
    have hrow (x : S) : ∑ y : S, π x * Q x y * f x * (g x - g y) =
        -(π x * (f x * ∑ y : S, Q x y * g y)) := by
      have hs : ∑ y : S, π x * Q x y * f x * (g x - g y) =
          (π x * f x * g x) * (∑ y : S, Q x y) - π x * (f x * ∑ y : S, Q x y * g y) := by
        simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hs, h.isMarkovGenerator.row_sum x, mul_zero, zero_sub]
    simp only [hrow, sum_neg_distrib, ctmcDirichletForm_def, l2Inner_def, mulVec, dotProduct]
  have h2 : ∑ x : S, ∑ y : S, π x * Q x y * f y * (g y - g x) = Q.ctmcDirichletForm π f g := by
    rw [sum_comm]
    exact (sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [h.detailed_balance x y]).trans h1
  have hsplit : ∑ x : S, ∑ y : S, π x * Q x y * (f x - f y) * (g x - g y) =
      (∑ x : S, ∑ y : S, π x * Q x y * f x * (g x - g y)) +
        ∑ x : S, ∑ y : S, π x * Q x y * f y * (g y - g x) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, h1, h2]; ring

/-- Diagonal quadratic-difference formula for $\mathcal{E}_{Q,\pi}(f, f)$. -/
theorem ctmcDirichletForm_self_eq_half_sum_sq (h : Q.IsReversibleGenerator π) (f : S → ℝ) :
    Q.ctmcDirichletForm π f f = (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * Q x y * (f x - f y) ^ 2 := by
  rw [ctmcDirichletForm_eq_half_sum h f f]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

/-- Canonical finite resistor network associated with a reversible Markov generator $(Q, \pi)$,
with off-diagonal conductance $c(x, y) = \pi(x)\,Q(x, y)$ ($x \neq y$). -/
noncomputable def IsReversibleGenerator.toResistorNetwork (h : Q.IsReversibleGenerator π) :
    ElectricalNetwork.ResistorNetwork S where
  conductance x y := @ite ℝ (x = y) (Classical.propDecidable _) 0 (π x * Q x y)
  conductance_nonneg x y := by
    split_ifs with hxy
    · exact le_rfl
    · exact mul_nonneg (h.isProbDist.nonneg x) (h.isMarkovGenerator.offDiag hxy)
  conductance_symm x y := by
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : y ≠ x := Ne.symm hxy
      split_ifs
      exact h.detailed_balance x y
  conductance_self x := by
    split_ifs with hxx
    · rfl
    · exact absurd rfl hxx

/-- Entrywise conductance of `h.toResistorNetwork`. -/
theorem IsReversibleGenerator.toResistorNetwork_conductance (h : Q.IsReversibleGenerator π)
    (x y : S) :
    h.toResistorNetwork.conductance x y =
      @ite ℝ (x = y) (Classical.propDecidable _) 0 (π x * Q x y) := rfl

/-- Identification of `Q.ctmcDirichletForm π` with the bilinear Dirichlet form of
`h.toResistorNetwork`. -/
theorem IsReversibleGenerator.ctmcDirichletForm_eq_resistorNetwork_dirichletForm
    (h : Q.IsReversibleGenerator π) (f g : S → ℝ) :
    Q.ctmcDirichletForm π f g = h.toResistorNetwork.dirichletForm f g := by
  rw [ctmcDirichletForm_eq_half_sum h f g,
    ElectricalNetwork.ResistorNetwork.dirichletForm_def]
  refine congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_)
  rw [h.toResistorNetwork_conductance x y]
  split_ifs with hxy
  · subst hxy; simp
  · rfl

/-- Identification of the diagonal Dirichlet form `Q.ctmcDirichletForm π f f` with the resistor
network Dirichlet energy `h.toResistorNetwork.dirichletEnergy f`. -/
theorem IsReversibleGenerator.ctmcDirichletForm_self_eq_resistorNetwork_dirichletEnergy
    (h : Q.IsReversibleGenerator π) (f : S → ℝ) :
    Q.ctmcDirichletForm π f f = h.toResistorNetwork.dirichletEnergy f :=
  h.ctmcDirichletForm_eq_resistorNetwork_dirichletForm f f

/-- Nonnegativity $\mathcal{E}_{Q,\pi}(f, f) \ge 0$ for every reversible Markov generator, routed
via `IsReversibleGenerator.toResistorNetwork`. -/
theorem ctmcDirichletForm_self_nonneg (h : Q.IsReversibleGenerator π) (f : S → ℝ) :
    0 ≤ Q.ctmcDirichletForm π f f :=
  h.ctmcDirichletForm_self_eq_resistorNetwork_dirichletEnergy f ▸
    h.toResistorNetwork.dirichletEnergy_nonneg f

/-- Adding constants to both arguments of `ctmcDirichletForm` leaves it unchanged. -/
theorem ctmcDirichletForm_add_const (h : Q.IsReversibleGenerator π) (f g : S → ℝ) (c₁ c₂ : ℝ) :
    Q.ctmcDirichletForm π (fun x ↦ f x + c₁) (fun x ↦ g x + c₂) = Q.ctmcDirichletForm π f g := by
  simp only [ctmcDirichletForm_eq_half_sum h, add_sub_add_right_eq_sub]
end ReversibleAndDirichlet

/-! ### 2. Variational spectral gap, eigenfunction attainment, and contraction -/

section SpectralGap
variable {S : Type*} [Fintype S] {Q : Matrix S S ℝ} {π : S → ℝ}
/-- Variational continuous-time spectral gap $\gamma(Q, \pi)$. -/
noncomputable def ctmcSpectralGap (Q : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : S → ℝ, 0 < ctmcVar π f ∧ r = Q.ctmcDirichletForm π f f / ctmcVar π f}

theorem ctmcSpectralGap_def (Q : Matrix S S ℝ) (π : S → ℝ) : Q.ctmcSpectralGap π =
    sInf {r | ∃ f, 0 < ctmcVar π f ∧ r = Q.ctmcDirichletForm π f f / ctmcVar π f} := rfl

/-- Nonnegativity of `Q.ctmcSpectralGap π` for every reversible Markov generator. -/
theorem ctmcSpectralGap_nonneg (h : Q.IsReversibleGenerator π) : 0 ≤ Q.ctmcSpectralGap π :=
  Real.sInf_nonneg fun _ ⟨f, hf, hr⟩ ↦ hr ▸ div_nonneg (ctmcDirichletForm_self_nonneg h f) hf.le

/-- **Poincaré inequality**: $\gamma(Q, \pi)\,\mathrm{Var}_\pi(f) \le \mathcal{E}_{Q,\pi}(f, f)$. -/
theorem ctmcSpectralGap_mul_ctmcVar_le (h : Q.IsReversibleGenerator π) (f : S → ℝ) :
    Q.ctmcSpectralGap π * ctmcVar π f ≤ Q.ctmcDirichletForm π f f := by
  rcases (ctmcVar_nonneg h.isProbDist.nonneg f).eq_or_lt with hf0 | hf_pos
  · rw [← hf0, mul_zero]; exact ctmcDirichletForm_self_nonneg h f
  · exact (le_div_iff₀ hf_pos).mp (csInf_le ⟨0, fun _ ⟨g, hg, hr⟩ ↦
      hr ▸ div_nonneg (ctmcDirichletForm_self_nonneg h g) hg.le⟩ ⟨f, hf_pos, rfl⟩)

/-- **Variational spectral-gap lower-bound criterion** on nontrivial $S$ with $\pi > 0$. -/
theorem le_ctmcSpectralGap_of_forall [Nontrivial S] (hπ_pos : ∀ x, 0 < π x) {c : ℝ}
    (hc : ∀ f : S → ℝ, 0 < ctmcVar π f → c ≤ Q.ctmcDirichletForm π f f / ctmcVar π f) :
    c ≤ Q.ctmcSpectralGap π := by
  obtain ⟨f₀, hf₀⟩ := exists_ctmcVar_pos hπ_pos
  exact le_csInf ⟨Q.ctmcDirichletForm π f₀ f₀ / ctmcVar π f₀, f₀, hf₀, rfl⟩
    fun _ ⟨f, hf, hr⟩ ↦ hr ▸ hc f hf

/-- Canonical linear isomorphism $(S \to \mathbb{R}) \simeq \ell^2(S)$ weighted by $\sqrt{\pi}$,
carrying $\langle \cdot, \cdot \rangle_\pi$ to the Euclidean inner product when $\pi > 0$. -/
noncomputable def toPiEuclideanEquiv (hπ_pos : ∀ x, 0 < π x) :
    (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S where
  toFun f := WithLp.toLp 2 (fun x ↦ √(π x) * f x)
  invFun u x := u.ofLp x / √(π x)
  map_add' f g := by apply PiLp.ext; intro x; simp [mul_add]
  map_smul' c f := by apply PiLp.ext; intro x; simp; ring
  left_inv f := by
    ext x; simp [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne']
  right_inv u := by
    apply PiLp.ext; intro x; simp [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne']

omit [Fintype S] in
@[simp]
theorem toPiEuclideanEquiv_apply (hπ_pos : ∀ x, 0 < π x) (f : S → ℝ) (x : S) :
    (toPiEuclideanEquiv hπ_pos f).ofLp x = √(π x) * f x := rfl

omit [Fintype S] in
@[simp]
theorem toPiEuclideanEquiv_symm_apply (hπ_pos : ∀ x, 0 < π x) (u : EuclideanSpace ℝ S) (x : S) :
    (toPiEuclideanEquiv hπ_pos).symm u x = u.ofLp x / √(π x) := rfl

private noncomputable def toPiEuclidean (π f : S → ℝ) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (fun x ↦ √(π x) * f x)

private noncomputable def ofPiEuclidean (π : S → ℝ) (u : EuclideanSpace ℝ S) : S → ℝ :=
  fun x ↦ u.ofLp x / √(π x)

omit [Fintype S] in
private lemma ofPiEuclidean_toPiEuclidean (hπ_pos : ∀ x, 0 < π x) (f : S → ℝ) :
    ofPiEuclidean π (toPiEuclidean π f) = f := by
  ext x
  simp [ofPiEuclidean, toPiEuclidean, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne']

omit [Fintype S] in
private lemma toPiEuclidean_ofPiEuclidean (hπ_pos : ∀ x, 0 < π x) (u : EuclideanSpace ℝ S) :
    toPiEuclidean π (ofPiEuclidean π u) = u := by
  ext x; simp [ofPiEuclidean, toPiEuclidean, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne']

private lemma inner_toPiEuclidean (hπ : ∀ x, 0 ≤ π x) (f g : S → ℝ) :
    ⟪toPiEuclidean π f, toPiEuclidean π g⟫ = l2Inner π f g := by
  rw [toPiEuclidean, toPiEuclidean, EuclideanSpace.inner_toLp_toLp, l2Inner_def]
  refine sum_congr rfl fun x _ ↦ ?_; simp only [Pi.star_apply, star_trivial]
  rw [show (√(π x) * g x) * (√(π x) * f x) = (√(π x) * √(π x)) * (f x * g x) by ring,
    Real.mul_self_sqrt (hπ x)]

private lemma norm_sq_toPiEuclidean (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    ‖toPiEuclidean π f‖ ^ 2 = l2Inner π f f :=
  (real_inner_self_eq_norm_sq _).symm.trans (inner_toPiEuclidean hπ f f)

private lemma symmetrizedMarkov_neg_toEuclideanLin [DecidableEq S] (hπ_pos : ∀ x, 0 < π x)
    (g : S → ℝ) : (symmetrizedMarkov (-Q) π).toEuclideanLin (toPiEuclidean π g) =
      toPiEuclidean π (-(Q *ᵥ g)) := by
  apply PiLp.ext; intro x
  simp only [toLpLin_apply, toPiEuclidean, Pi.neg_apply, mulVec, dotProduct,
    symmetrizedMarkov_apply, Matrix.neg_apply, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos y)).ne'; field_simp [hsy]

private lemma inner_symmetrizedMarkov_neg_eq_dirichlet [DecidableEq S] (hπ_pos : ∀ x, 0 < π x)
    (f g : S → ℝ) :
    ⟪toPiEuclidean π f, (symmetrizedMarkov (-Q) π).toEuclideanLin (toPiEuclidean π g)⟫ =
      Q.ctmcDirichletForm π f g := by
  rw [symmetrizedMarkov_neg_toEuclideanLin hπ_pos, inner_toPiEuclidean (fun x ↦ (hπ_pos x).le),
    ctmcDirichletForm_def, l2Inner_def, l2Inner_def, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; ring

/-- **Euclidean inner-product identity for `ctmcDirichletForm`** via `toPiEuclideanEquiv` and
`symmetrizedMarkov (-Q) π`. -/
theorem ctmcDirichletForm_eq_euclidean_inner [DecidableEq S] (hπ_pos : ∀ x, 0 < π x)
    (f g : S → ℝ) :
    Q.ctmcDirichletForm π f g =
      ⟪toPiEuclideanEquiv hπ_pos f,
        (symmetrizedMarkov (-Q) π).toEuclideanLin (toPiEuclideanEquiv hπ_pos g)⟫ :=
  (inner_symmetrizedMarkov_neg_eq_dirichlet hπ_pos f g).symm

private lemma eigenvaluesInc_symmetrizedMarkov_neg_nonneg [DecidableEq S]
    (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ x, 0 < π x)
    (hM : (symmetrizedMarkov (-Q) π).IsHermitian) (k : Fin (Fintype.card S)) :
    0 ≤ hM.eigenvaluesInc k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  set w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hwk : (symmetrizedMarkov (-Q) π).toEuclideanLin (w k) = (hM.eigenvaluesInc k) • w k := by
    simp [w, OrthonormalBasis.reindex_apply, IsHermitian.eigenvaluesInc_def,
      IsHermitian.eigenvalues₀, hT.apply_eigenvectorBasis finrank_euclideanSpace k.rev]
  have hnorm : ⟪w k, w k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, w.orthonormal.1 k, one_pow]
  have hquad : hM.eigenvaluesInc k =
      Q.ctmcDirichletForm π (ofPiEuclidean π (w k)) (ofPiEuclidean π (w k)) := by
    rw [← inner_symmetrizedMarkov_neg_eq_dirichlet hπ_pos, toPiEuclidean_ofPiEuclidean hπ_pos,
      hwk, inner_smul_right, hnorm, mul_one]
  exact hquad ▸ ctmcDirichletForm_self_nonneg h _

private lemma spectral_gap_and_eigenfunction_aux [DecidableEq S] [Nontrivial S]
    (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ x, 0 < π x)
    (hM : (symmetrizedMarkov (-Q) π).IsHermitian) :
    Q.ctmcSpectralGap π = hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ ∧
      ∃ g : S → ℝ, ctmcExpect π g = 0 ∧ ctmcVar π g = 1 ∧
        Q *ᵥ g = (-hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩) • g := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  set w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  let i₀ : Fin (Fintype.card S) := ⟨0, Nat.zero_lt_of_lt Fintype.one_lt_card⟩
  let i₁ : Fin (Fintype.card S) := ⟨1, Fintype.one_lt_card⟩
  have hi₀₁ : i₀ ≠ i₁ := fun heq ↦ by have hv := congrArg Fin.val heq; norm_num [i₀, i₁] at hv
  have hwk (k) : (symmetrizedMarkov (-Q) π).toEuclideanLin (w k) = hM.eigenvaluesInc k • w k := by
    simp [w, OrthonormalBasis.reindex_apply, IsHermitian.eigenvaluesInc_def,
      IsHermitian.eigenvalues₀, hT.apply_eigenvectorBasis finrank_euclideanSpace k.rev]
  let ψ₀ : EuclideanSpace ℝ S := toPiEuclidean π 1
  have hψ₀_ker : (symmetrizedMarkov (-Q) π).toEuclideanLin ψ₀ = 0 := by
    have h1 : Q *ᵥ (1 : S → ℝ) = 0 := h.isMarkovGenerator.mulVec_const 1
    rw [symmetrizedMarkov_neg_toEuclideanLin hπ_pos, h1]
    apply PiLp.ext; intro x; simp [toPiEuclidean]
  have hψ₀_norm : ‖ψ₀‖ ^ 2 = 1 := by
    rw [norm_sq_toPiEuclidean h.isProbDist.nonneg, l2Inner_def]; simpa using h.isProbDist.sum_eq_one
  have hexpect_of (u : EuclideanSpace ℝ S) : ctmcExpect π (ofPiEuclidean π u) = ⟪u, ψ₀⟫ := by
    rw [ctmcExpect_eq_l2Inner_one, ← inner_toPiEuclidean h.isProbDist.nonneg,
      toPiEuclidean_ofPiEuclidean hπ_pos]
  have hvar_of {u : EuclideanSpace ℝ S} (hmean : ⟪u, ψ₀⟫ = 0) :
      ctmcVar π (ofPiEuclidean π u) = ‖u‖ ^ 2 := by
    rw [ctmcVar_eq_l2Inner_sub_sq h.isProbDist, hexpect_of u, hmean,
      ← norm_sq_toPiEuclidean h.isProbDist.nonneg, toPiEuclidean_ofPiEuclidean hπ_pos]; ring
  have hmulVec_of {u : EuclideanSpace ℝ S} {r : ℝ}
      (hu : (symmetrizedMarkov (-Q) π).toEuclideanLin u = r • u) :
      Q *ᵥ ofPiEuclidean π u = (-r) • ofPiEuclidean π u := by
    have h1 := symmetrizedMarkov_neg_toEuclideanLin (Q := Q) hπ_pos (ofPiEuclidean π u)
    rw [toPiEuclidean_ofPiEuclidean hπ_pos, hu] at h1
    have h2 := congrArg (ofPiEuclidean π) h1; rw [ofPiEuclidean_toPiEuclidean hπ_pos] at h2
    ext x; have hx := congrFun h2 x
    simp only [ofPiEuclidean, PiLp.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.smul_apply] at hx ⊢
    rw [mul_div_assoc] at hx; linarith
  have hlam_ortho (k : Fin (Fintype.card S)) : hM.eigenvaluesInc k * ⟪w k, ψ₀⟫ = 0 := by
    calc hM.eigenvaluesInc k * ⟪w k, ψ₀⟫ = ⟪(hM.eigenvaluesInc k) • w k, ψ₀⟫ :=
          (inner_smul_left _ _ _).symm
      _ = ⟪w k, (symmetrizedMarkov (-Q) π).toEuclideanLin ψ₀⟫ := by rw [← hwk k, hT]
      _ = 0 := by rw [hψ₀_ker, inner_zero_right]
  have hlam₀_eq : hM.eigenvaluesInc i₀ = 0 := by
    refine le_antisymm ?_ (eigenvaluesInc_symmetrizedMarkov_neg_nonneg h hπ_pos hM i₀)
    by_contra hpos; push Not at hpos
    have hall : ∀ k, ⟪w k, ψ₀⟫ = 0 := fun k ↦ (mul_eq_zero.mp (hlam_ortho k)).resolve_left
      (hpos.trans_le (hM.eigenvaluesInc_mono (Fin.zero_le k))).ne'
    have h0 : ∑ k, ⟪w k, ψ₀⟫ ^ 2 = 0 := sum_eq_zero fun k _ ↦ by simp [hall k]
    linarith [w.sum_sq_inner_right ψ₀]
  rcases (eigenvaluesInc_symmetrizedMarkov_neg_nonneg h hπ_pos hM i₁).eq_or_lt with h₁0 | hlam₁_pos
  · have hlam₁_eq : hM.eigenvaluesInc i₁ = 0 := h₁0.symm
    have hexists_u : ∃ u : EuclideanSpace ℝ S, ‖u‖ = 1 ∧ ⟪u, ψ₀⟫ = 0 ∧
        (symmetrizedMarkov (-Q) π).toEuclideanLin u = 0 := by
      by_cases ha : ⟪w i₀, ψ₀⟫ = 0
      · exact ⟨w i₀, w.orthonormal.1 i₀, ha, by rw [hwk i₀, hlam₀_eq, zero_smul]⟩
      · set a := ⟪w i₀, ψ₀⟫; set b := ⟪w i₁, ψ₀⟫; set v := b • w i₀ - a • w i₁
        have hv_ψ₀ : ⟪v, ψ₀⟫ = 0 := by
          simp only [v, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
        have hv_ker : (symmetrizedMarkov (-Q) π).toEuclideanLin v = 0 := by
          simp [v, map_sub, map_smul, hwk i₀, hwk i₁, hlam₀_eq, hlam₁_eq]
        have hv_norm_sq : ‖v‖ ^ 2 = b ^ 2 + a ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, w.orthonormal.2 hi₀₁, w.orthonormal.2 hi₀₁.symm,
            real_inner_self_eq_norm_sq, w.orthonormal.1 i₀, w.orthonormal.1 i₁]; ring
        have hv_pos : 0 < ‖v‖ := by
          by_contra hle; have h0 : ‖v‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg v)
          nlinarith [hv_norm_sq, sq_pos_of_ne_zero ha]
        refine ⟨(‖v‖⁻¹) • v, ?_, by rw [inner_smul_left, hv_ψ₀, mul_zero], by simp [hv_ker]⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨u, hu_norm, hu_ortho, hu_ker⟩ := hexists_u
    let g := ofPiEuclidean π u
    have hg_eig : Q *ᵥ g = (-hM.eigenvaluesInc i₁) • g :=
      hmulVec_of (by rw [hu_ker, hlam₁_eq, zero_smul])
    have hgap_le : Q.ctmcSpectralGap π ≤ 0 := by
      have hpoinc := ctmcSpectralGap_mul_ctmcVar_le h g
      rw [hvar_of hu_ortho, hu_norm, one_pow, mul_one, ctmcDirichletForm_def, hg_eig, hlam₁_eq,
        neg_zero, zero_smul, l2Inner_def] at hpoinc
      simpa using hpoinc
    exact ⟨(le_antisymm hgap_le (ctmcSpectralGap_nonneg h)).trans hlam₁_eq.symm, g,
      by rw [hexpect_of, hu_ortho], by rw [hvar_of hu_ortho, hu_norm, one_pow], hg_eig⟩
  · have hk_ortho {k : Fin (Fintype.card S)} (hk : k ≠ i₀) : ⟪w k, ψ₀⟫ = 0 :=
      (mul_eq_zero.mp (hlam_ortho k)).resolve_left (hlam₁_pos.trans_le
        (hM.eigenvaluesInc_mono (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk)))).ne'
    let g := ofPiEuclidean π (w i₁)
    have hg_var : ctmcVar π g = 1 := by
      rw [hvar_of (hk_ortho hi₀₁.symm), w.orthonormal.1 i₁, one_pow]
    have hgap_le : Q.ctmcSpectralGap π ≤ hM.eigenvaluesInc i₁ := by
      have hpoinc := ctmcSpectralGap_mul_ctmcVar_le h g
      have hg_dir : Q.ctmcDirichletForm π g g = hM.eigenvaluesInc i₁ := by
        rw [← inner_symmetrizedMarkov_neg_eq_dirichlet hπ_pos, toPiEuclidean_ofPiEuclidean hπ_pos,
          hwk i₁, inner_smul_right, real_inner_self_eq_norm_sq, w.orthonormal.1 i₁]; ring
      rwa [hg_var, mul_one, hg_dir] at hpoinc
    have hle_gap : hM.eigenvaluesInc i₁ ≤ Q.ctmcSpectralGap π := by
      refine le_ctmcSpectralGap_of_forall hπ_pos fun f hf ↦ (le_div_iff₀ hf).mpr ?_
      let f₀ : S → ℝ := fun x ↦ f x - ctmcExpect π f
      let u : EuclideanSpace ℝ S := toPiEuclidean π f₀
      have hu_ψ₀ : ⟪u, ψ₀⟫ = 0 := by
        rw [inner_toPiEuclidean h.isProbDist.nonneg, ← ctmcExpect_eq_l2Inner_one]
        change ctmcExpect π (f - fun _ ↦ ctmcExpect π f) = 0
        rw [ctmcExpect_sub, ctmcExpect_const h.isProbDist, sub_self]
      have hw₀_ψ₀_ne : ⟪w i₀, ψ₀⟫ ≠ 0 := fun h0 ↦ by
        have hall : ∀ k, ⟪w k, ψ₀⟫ = 0 := fun k ↦ if hk : k = i₀ then hk ▸ h0 else hk_ortho hk
        have hsum0 : ∑ k, ⟪w k, ψ₀⟫ ^ 2 = 0 := sum_eq_zero fun k _ ↦ by simp [hall k]
        linarith [w.sum_sq_inner_right ψ₀]
      have hu_w₀ : ⟪w i₀, u⟫ = 0 := by
        have hexp := w.sum_inner_mul_inner u ψ₀
        rw [hu_ψ₀, ← add_sum_erase _ _ (mem_univ i₀),
          sum_eq_zero fun k hk ↦ by rw [hk_ortho (ne_of_mem_erase hk), mul_zero],
          add_zero, real_inner_comm (w i₀) u] at hexp
        exact (mul_eq_zero.mp hexp).resolve_right hw₀_ψ₀_ne
      have hquad : Q.ctmcDirichletForm π f f = ∑ k, hM.eigenvaluesInc k * ⟪w k, u⟫ ^ 2 := by
        have hshift : Q.ctmcDirichletForm π f f = Q.ctmcDirichletForm π f₀ f₀ :=
          (ctmcDirichletForm_add_const h f f (-ctmcExpect π f) (-ctmcExpect π f)).symm
        rw [hshift, ← inner_symmetrizedMarkov_neg_eq_dirichlet hπ_pos,
          ← w.sum_inner_mul_inner u ((symmetrizedMarkov (-Q) π).toEuclideanLin u)]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← hT (w k) u, hwk k, inner_smul_left, RCLike.conj_to_real, real_inner_comm (w k)]
        ring
      have hnorm_u : ‖u‖ ^ 2 = ctmcVar π f := by
        rw [norm_sq_toPiEuclidean h.isProbDist.nonneg, l2Inner_def, ctmcVar_def]
        exact sum_congr rfl fun _ _ ↦ by simp only [f₀, sq]
      rw [hquad, ← hnorm_u, ← w.sum_sq_inner_right u, mul_sum]
      refine sum_le_sum fun k _ ↦ ?_
      by_cases hk : k = i₀; · subst hk; simp [hu_w₀]
      · exact mul_le_mul_of_nonneg_right
          (hM.eigenvaluesInc_mono (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk))) (sq_nonneg _)
    exact ⟨le_antisymm hgap_le hle_gap, g, by rw [hexpect_of, hk_ortho hi₀₁.symm], hg_var,
      hmulVec_of (hwk i₁)⟩

/-- **Symmetrized spectral-gap identity** on nontrivial $S$ with $\pi > 0$. -/
theorem ctmcSpectralGap_eq_eigenvaluesInc [DecidableEq S] [Nontrivial S]
    (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ x, 0 < π x)
    (hM : (symmetrizedMarkov (-Q) π).IsHermitian) :
    Q.ctmcSpectralGap π = hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ :=
  (spectral_gap_and_eigenfunction_aux h hπ_pos hM).1

/-- **Real eigenfunction attainment of the spectral gap** on nontrivial $S$ with $\pi > 0$. -/
theorem exists_eigenfunction_ctmcSpectralGap [Nontrivial S] (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ x, 0 < π x) :
    ∃ g : S → ℝ, ctmcExpect π g = 0 ∧ ctmcVar π g = 1 ∧
      Q *ᵥ g = (-Q.ctmcSpectralGap π) • g ∧
      Q.ctmcDirichletForm π g g = Q.ctmcSpectralGap π := by
  classical
  obtain ⟨hgap, g, hg_mean, hg_var, hg_eig⟩ :=
    spectral_gap_and_eigenfunction_aux h hπ_pos (h.isHermitian_symmetrizedMarkov_neg hπ_pos)
  rw [← hgap] at hg_eig; refine ⟨g, hg_mean, hg_var, hg_eig, ?_⟩
  have hnorm : l2Inner π g g = 1 := by
    have hv := ctmcVar_eq_l2Inner_sub_sq h.isProbDist g; rw [hg_var, hg_mean] at hv; linarith
  rw [ctmcDirichletForm_def, hg_eig, l2Inner_comm, l2Inner_smul_left, hnorm]; ring

private theorem exp_smul_mulVec_of_mulVec_eq_smul [DecidableEq S] {g : S → ℝ} {r : ℝ}
    (hg : Q *ᵥ g = r • g) (t : ℝ) : NormedSpace.exp (t • Q) *ᵥ g = Real.exp (r * t) • g := by
  have hpow (n : ℕ) : ((t • Q) ^ n) *ᵥ g = (r * t) ^ n • g := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, smul_mulVec, mulVec_smul, hg, smul_smul, smul_smul]
      congr 1; ring
  let mulG : Matrix S S ℝ →+ (S → ℝ) :=
    ⟨⟨fun A ↦ A *ᵥ g, zero_mulVec g⟩, fun A B ↦ add_mulVec A B g⟩
  have hcont : Continuous mulG := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const
  have hlhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (r * t) ^ n) • g)
      (NormedSpace.exp (t • Q) *ᵥ g) := by
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map mulG hcont).congr_fun
      fun n ↦ ?_
    change _ = (((n.factorial : ℝ)⁻¹) • ((t • Q) ^ n)) *ᵥ g; rw [smul_mulVec, hpow n, smul_smul]
  have hrhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (r * t) ^ n) • g)
      (Real.exp (r * t) • g) := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r * t)).smul_const g).congr_fun
      fun _ ↦ by simp only [smul_eq_mul]
  exact hlhs.unique hrhs

private lemma exp_neg_le_two_mul_tvDistVec_of_mulVec_eq_neg_smul [DecidableEq S] {g : S → ℝ}
    {μ : ℝ} (hg : Q *ᵥ g = (-μ) • g) (hmean : ctmcExpect π g = 0) (hne : g ≠ 0) :
    ∃ x₀ : S, ∀ t : ℝ, Real.exp (-μ * t) ≤ 2 * tvDistVec (NormedSpace.exp (t • Q) x₀) π := by
  obtain ⟨x_ne, hx_ne⟩ := Function.ne_iff.mp hne; have : Nonempty S := ⟨x_ne⟩
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' univ_nonempty (fun x : S ↦ |g x|)
  set M := |g x₀|
  have hM_pos : 0 < M :=
    (abs_pos.mpr hx_ne).trans_le ((le_sup' (fun x : S ↦ |g x|) (mem_univ x_ne)).trans_eq hx₀)
  have hle_M (y : S) : |g y| ≤ M := (le_sup' (fun x : S ↦ |g x|) (mem_univ y)).trans_eq hx₀
  refine ⟨x₀, fun t ↦ ?_⟩; set P := NormedSpace.exp (t • Q)
  have hact : |(P *ᵥ g) x₀| = Real.exp (-μ * t) * M := by
    rw [exp_smul_mulVec_of_mulVec_eq_smul hg t, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
  have hdiff : (P *ᵥ g) x₀ = ∑ y : S, (P x₀ y - π y) * g y := by
    simp only [sub_mul, sum_sub_distrib, mulVec, dotProduct]
    have h0 : ∑ y : S, π y * g y = 0 := hmean; rw [h0, sub_zero]
  have hub : |(P *ᵥ g) x₀| ≤ (2 * tvDistVec (P x₀) π) * M := by
    rw [hdiff]; refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun y ↦ |P x₀ y - π y| * M) fun y _ ↦ ?_).trans_eq ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hle_M y) (abs_nonneg _)
    · rw [← sum_mul, tvDistVec_apply]; ring
  exact le_of_mul_le_mul_right (hact ▸ hub) hM_pos

/-- **Eigenfunction upper bound on the spectral gap and total-variation lower bound**. -/
theorem ctmcSpectralGap_le_of_mulVec_eq_neg_smul [DecidableEq S] {g : S → ℝ} {μ : ℝ}
    (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ x, 0 < π x) (hg : Q *ᵥ g = (-μ) • g)
    (hmean : ctmcExpect π g = 0) (hne : g ≠ 0) :
    Q.ctmcSpectralGap π ≤ μ ∧
      ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * Real.exp (-μ * t) ≤ Q.ctmcMaxTvDist π t := by
  obtain ⟨x_ne, hx_ne⟩ := Function.ne_iff.mp hne
  have hvar_pos : 0 < ctmcVar π g := by
    rw [ctmcVar_def, hmean]; simp only [sub_zero]
    exact lt_of_lt_of_le (mul_pos (hπ_pos x_ne) (sq_pos_of_ne_zero hx_ne))
      (single_le_sum (fun x _ ↦ mul_nonneg (h.isProbDist.nonneg x) (sq_nonneg _)) (mem_univ x_ne))
  have hvar_eq : ctmcVar π g = l2Inner π g g := by
    rw [ctmcVar_eq_l2Inner_sub_sq h.isProbDist, hmean]; ring
  have hdir : Q.ctmcDirichletForm π g g = μ * ctmcVar π g := by
    rw [ctmcDirichletForm_def, hg, l2Inner_comm, l2Inner_smul_left, hvar_eq]; ring
  have hgap_le : Q.ctmcSpectralGap π ≤ μ :=
    le_of_mul_le_mul_right ((ctmcSpectralGap_mul_ctmcVar_le h g).trans_eq hdir) hvar_pos
  obtain ⟨x₀, hx₀⟩ := exp_neg_le_two_mul_tvDistVec_of_mulVec_eq_neg_smul hg hmean hne
  refine ⟨hgap_le, fun t _ ↦ ?_⟩
  have hrow : Pi.single x₀ (1 : ℝ) ᵥ* NormedSpace.exp (t • Q) = NormedSpace.exp (t • Q) x₀ := by
    ext y; simp [vecMul, dotProduct, Pi.single_apply]
  exact (show (1 / 2 : ℝ) * Real.exp (-μ * t) ≤ _ by linarith [hx₀ t]).trans
    (hrow ▸ tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t (isProbDist_pi_single x₀))

/-- **Reversible spectral-gap TV lower bound**: $\frac{1}{2} e^{-\gamma t} \le d(t)$ ($t \ge 0$). -/
theorem half_mul_exp_neg_ctmcSpectralGap_le_ctmcMaxTvDist [DecidableEq S] [Nontrivial S]
    (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ x, 0 < π x) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-Q.ctmcSpectralGap π * t) ≤ Q.ctmcMaxTvDist π t := by
  obtain ⟨g, hmean, hvar, heig, _⟩ := exists_eigenfunction_ctmcSpectralGap h hπ_pos
  have hne : g ≠ 0 := fun h0 ↦ by rw [h0, ctmcVar_zero] at hvar; norm_num at hvar
  exact (ctmcSpectralGap_le_of_mulVec_eq_neg_smul h hπ_pos heig hmean hne).2 t ht

/-- **Semigroup variance contraction** under `IsReversibleGenerator Q π` for $t \ge 0$. -/
theorem ctmcVar_exp_smul_mulVec_le [DecidableEq S] (h : Q.IsReversibleGenerator π) {t : ℝ}
    (ht : 0 ≤ t) (f : S → ℝ) :
    ctmcVar π (NormedSpace.exp (t • Q) *ᵥ f) ≤
      Real.exp (-2 * Q.ctmcSpectralGap π * t) * ctmcVar π f := by
  set γ := Q.ctmcSpectralGap π; let f₀ : S → ℝ := fun x ↦ f x - ctmcExpect π f
  let v : ℝ → S → ℝ := fun s ↦ NormedSpace.exp (s • Q) *ᵥ f₀
  have hmul1 (s : ℝ) : NormedSpace.exp (s • Q) *ᵥ (1 : S → ℝ) = 1 := by
    ext x; simpa [mulVec, dotProduct] using sum_exp_smul_row_eq_one h.isMarkovGenerator.row_sum s x
  have hexpect_preserve (s : ℝ) (g : S → ℝ) :
      ctmcExpect π (NormedSpace.exp (s • Q) *ᵥ g) = ctmcExpect π g := by
    rw [ctmcExpect_eq_l2Inner_one, ProbabilityTheory.l2Inner_mulVec_eq
      (h.isReversibleMeasure_exp_smul s), hmul1 s, ← ctmcExpect_eq_l2Inner_one]
  have hv_expect (s : ℝ) : ctmcExpect π (v s) = 0 := by
    rw [hexpect_preserve]; change ctmcExpect π (f - fun _ ↦ ctmcExpect π f) = 0
    rw [ctmcExpect_sub, ctmcExpect_const h.isProbDist, sub_self]
  have hv_shift (s : ℝ) : v s = fun x ↦ (NormedSpace.exp (s • Q) *ᵥ f) x - ctmcExpect π f := by
    ext x
    have hc : (NormedSpace.exp (s • Q) *ᵥ fun _ : S ↦ ctmcExpect π f) x = ctmcExpect π f := by
      simp [mulVec, dotProduct, ← sum_mul, sum_exp_smul_row_eq_one h.isMarkovGenerator.row_sum s x]
    change (NormedSpace.exp (s • Q) *ᵥ (f - fun _ ↦ ctmcExpect π f)) x = _
    rw [mulVec_sub, Pi.sub_apply, hc]
  have hvar_v (s : ℝ) : ctmcVar π (v s) = l2Inner π (v s) (v s) := by
    rw [ctmcVar_eq_l2Inner_sub_sq h.isProbDist, hv_expect s]; ring
  have hvar_exp (s : ℝ) : ctmcVar π (NormedSpace.exp (s • Q) *ᵥ f) = l2Inner π (v s) (v s) := by
    rw [ctmcVar_def, hexpect_preserve s, l2Inner_def]
    exact sum_congr rfl fun x _ ↦ by rw [congrFun (hv_shift s) x, sq]
  have hv_deriv (s : ℝ) (x : S) : HasDerivAt (fun u ↦ v u x) ((Q *ᵥ v s) x) s := by
    have hd (y : S) : HasDerivAt (fun u ↦ NormedSpace.exp (u • Q) x y)
        ((Q * NormedSpace.exp (s • Q)) x y) s :=
      HasFDerivAtFilter.of_isLittleOTVS
        (((hasDerivAt_exp_smul_left Q s).isLittleOTVS.proj x).proj y)
    exact (HasDerivAt.fun_sum fun y _ ↦ (hd y).mul_const (f₀ y)).congr_deriv
      (congrFun (mulVec_mulVec f₀ Q (NormedSpace.exp (s • Q))).symm x)
  have hinner_deriv (s : ℝ) : HasDerivAt (fun u ↦ l2Inner π (v u) (v u))
      (-2 * Q.ctmcDirichletForm π (v s) (v s)) s := by
    refine (HasDerivAt.fun_sum fun x _ ↦
      ((hv_deriv s x).fun_mul (hv_deriv s x)).const_mul (π x)).congr_deriv ?_
    rw [ctmcDirichletForm_def, l2Inner_def, mul_neg, neg_mul, neg_neg, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * l2Inner π (v s) (v s)
  have hΦ_deriv (s : ℝ) : HasDerivAt Φ
      (2 * Real.exp (2 * γ * s) * (γ * ctmcVar π (v s) - Q.ctmcDirichletForm π (v s) (v s))) s := by
    refine (((hasDerivAt_id' s).const_mul (2 * γ)).exp.fun_mul (hinner_deriv s)).congr_deriv ?_
    rw [hvar_v s]; ring
  have hanti : Antitone Φ := antitone_of_deriv_nonpos (fun s ↦ (hΦ_deriv s).differentiableAt)
    fun s ↦ by
      rw [(hΦ_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (ctmcSpectralGap_mul_ctmcVar_le h (v s)))
  have hle := hanti ht; dsimp only [Φ] at hle
  rw [mul_zero, Real.exp_zero, one_mul, ← hvar_exp t, ← hvar_exp 0, zero_smul, NormedSpace.exp_zero,
    one_mulVec] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * γ * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -2 * γ * t + 2 * γ * t = 0 by ring, Real.exp_zero,
    one_mul] at hmul

/-- **Row density-ratio semigroup identity** under `IsReversibleGenerator Q π` and $\pi > 0$. -/
theorem exp_smul_mulVec_div_sub_one [DecidableEq S] (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ z, 0 < π z) (t s : ℝ) (x y : S) :
    (NormedSpace.exp (s • Q) *ᵥ (fun z ↦ NormedSpace.exp (t • Q) x z / π z - 1)) y =
      NormedSpace.exp ((t + s) • Q) x y / π y - 1 := by
  simp only [mulVec, dotProduct, mul_sub, mul_one, sum_sub_distrib,
    sum_exp_smul_row_eq_one h.isMarkovGenerator.row_sum s y]
  congr 1; rw [exp_add_smul Q t s, Matrix.mul_apply, sum_div]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [mul_div_assoc', div_eq_div_iff (hπ_pos z).ne' (hπ_pos y).ne']
  linear_combination NormedSpace.exp (t • Q) x z * h.mul_exp_smul_comm s y z

/-- **$\ell^2(\pi)$ row density-ratio contraction** along `NormedSpace.exp ((t + s) • Q)`. -/
theorem l2DivVec_exp_add_smul_le [DecidableEq S] (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ z, 0 < π z) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : S) :
    l2DivVec (NormedSpace.exp ((t + s) • Q) x) π ≤
      Real.exp (-Q.ctmcSpectralGap π * s) * l2DivVec (NormedSpace.exp (t • Q) x) π := by
  have hvar (u : ℝ) : l2DivVec (NormedSpace.exp (u • Q) x) π ^ 2 =
      ctmcVar π (fun z ↦ NormedSpace.exp (u • Q) x z / π z - 1) := by
    have hshift := ctmcVar_add_const h.isProbDist (fun z ↦ NormedSpace.exp (u • Q) x z / π z) (-1)
    simp only [sub_eq_add_neg]; rw [hshift]
    exact l2DivVec_sq_eq_ctmcVar_div (sum_exp_smul_row_eq_one h.isMarkovGenerator.row_sum u x)
      h.isProbDist hπ_pos
  have hsq : l2DivVec (NormedSpace.exp ((t + s) • Q) x) π ^ 2 ≤
      (Real.exp (-Q.ctmcSpectralGap π * s) * l2DivVec (NormedSpace.exp (t • Q) x) π) ^ 2 := by
    rw [hvar (t + s), show (fun y ↦ NormedSpace.exp ((t + s) • Q) x y / π y - 1) =
      NormedSpace.exp (s • Q) *ᵥ (fun z ↦ NormedSpace.exp (t • Q) x z / π z - 1) from
        funext fun y ↦ (exp_smul_mulVec_div_sub_one h hπ_pos t s x y).symm]
    refine (ctmcVar_exp_smul_mulVec_le h hs _).trans_eq ?_
    rw [← hvar t, mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_nonneg _) (l2DivVec_nonneg _ _))

/-- Point-source $\ell^2(\pi)$ decay bound from state $x$ for $t \ge 0$. -/
theorem l2DivVec_exp_smul_le [DecidableEq S] (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ z, 0 < π z) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    l2DivVec (NormedSpace.exp (t • Q) x) π ≤
      Real.exp (-Q.ctmcSpectralGap π * t) * √(1 / π x - 1) := by
  have h0 := l2DivVec_exp_add_smul_le h hπ_pos 0 ht x
  rw [zero_add, zero_smul, NormedSpace.exp_zero] at h0; refine h0.trans_eq (congrArg _ ?_)
  have h1 : IsProbDist ((1 : Matrix S S ℝ) x) :=
    ⟨(isStochasticMatrix_one (S := S) (R := ℝ)).nonneg x,
      (isStochasticMatrix_one (S := S) (R := ℝ)).row_sum x⟩
  have hsq := l2DivVec_sq_eq_sum_sq_div_sub_one h1 h.isProbDist hπ_pos
  have hsum : ∑ z : S, ((1 : Matrix S S ℝ) x z) ^ 2 / π z = 1 / π x := by
    rw [sum_eq_single x (fun z _ hz ↦ by simp [Ne.symm hz]) (fun hx ↦ (hx (mem_univ x)).elim)]; simp
  rw [hsum] at hsq; rw [← Real.sqrt_sq (l2DivVec_nonneg _ _), hsq]

/-- **Asymptotic spectral-gap lower bound from exponential $\ell^2(\pi)$ decay**. -/
theorem le_ctmcSpectralGap_of_l2DivVec_le_mul_exp [DecidableEq S] [Nontrivial S]
    (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ x, 0 < π x) {C t₀ γ : ℝ}
    (hdecay : ∀ t : ℝ, t₀ ≤ t → ∀ x : S,
      l2DivVec (NormedSpace.exp (t • Q) x) π ≤ C * Real.exp (-γ * t)) :
    γ ≤ Q.ctmcSpectralGap π := by
  set γ₀ := Q.ctmcSpectralGap π
  obtain ⟨g, hmean, hvar, heig, _⟩ := exists_eigenfunction_ctmcSpectralGap h hπ_pos
  have hne : g ≠ 0 := fun h0 ↦ by rw [h0, ctmcVar_zero] at hvar; norm_num at hvar
  obtain ⟨x₀, hx₀⟩ := exp_neg_le_two_mul_tvDistVec_of_mulVec_eq_neg_smul heig hmean hne
  have hlb (t : ℝ) (ht : 0 ≤ t) :
      Real.exp (-γ₀ * t) ≤ l2DivVec (NormedSpace.exp (t • Q) x₀) π := by
    have hprob : IsProbDist (NormedSpace.exp (t • Q) x₀) :=
      ⟨(isStochasticMatrix_exp_smul h.isMarkovGenerator ht).nonneg x₀,
        (isStochasticMatrix_exp_smul h.isMarkovGenerator ht).row_sum x₀⟩
    linarith [hx₀ t, tvDistVec_le_half_l2DivVec hprob h.isProbDist hπ_pos]
  by_cases hC : C ≤ 0
  · set t₁ := max t₀ 0
    have h1 := (hlb t₁ (le_max_right t₀ 0)).trans (hdecay t₁ (le_max_left t₀ 0) x₀)
    exact absurd (h1.trans (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_nonneg _)))
      (not_le_of_gt (Real.exp_pos _))
  · push Not at hC; by_contra hgt; push Not at hgt
    have hdiff_pos : 0 < γ - γ₀ := sub_pos.mpr hgt
    set T := max (max t₀ 0) ((Real.log C + 1) / (γ - γ₀))
    have h1 := (hlb T ((le_max_right t₀ 0).trans (le_max_left _ _))).trans
      (hdecay T ((le_max_left t₀ 0).trans (le_max_left _ _)) x₀)
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (γ * T)).le
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add,
      show -γ * T + γ * T = 0 by ring, Real.exp_zero, mul_one,
      show -γ₀ * T + γ * T = (γ - γ₀) * T by ring] at hmul
    have hm := (div_le_iff₀ hdiff_pos).mp (le_max_right (max t₀ 0) ((Real.log C + 1) / (γ - γ₀)))
    exact (not_lt_of_ge hmul) (by rw [← Real.exp_log hC]; exact Real.exp_lt_exp.mpr (by linarith))
end SpectralGap

/-! ### 3. Ultracontractive semigroup composition (`2 * t`) -/

section Ultracontractive
variable {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ} {π : S → ℝ}
/-- **Reversibility Chapman–Kolmogorov $2t$ density-ratio identity**. -/
theorem exp_two_mul_smul_div_sub_one (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ z, 0 < π z)
    (t : ℝ) (x y : S) :
    NormedSpace.exp ((2 * t) • Q) x y / π y - 1 =
      ∑ z : S, π z * (NormedSpace.exp (t • Q) x z / π z - 1) *
        (NormedSpace.exp (t • Q) y z / π z - 1) := by
  have h1 := exp_smul_mulVec_div_sub_one h hπ_pos t t x y
  rw [show t + t = 2 * t by ring] at h1; rw [← h1, mulVec, dotProduct]
  have hmean0 : ∑ z : S, π z * (NormedSpace.exp (t • Q) x z / π z - 1) = 0 := by
    have ht : ∀ z : S, π z * (NormedSpace.exp (t • Q) x z / π z - 1) =
        NormedSpace.exp (t • Q) x z - π z := fun z ↦ by
      rw [mul_sub, mul_div_cancel₀ _ (hπ_pos z).ne', mul_one]
    simp_rw [ht, sum_sub_distrib, sum_exp_smul_row_eq_one h.isMarkovGenerator.row_sum t x,
      h.isProbDist.sum_eq_one, sub_self]
  have hsplit : ∑ z : S, π z * (NormedSpace.exp (t • Q) x z / π z - 1) *
      (NormedSpace.exp (t • Q) y z / π z - 1) =
      (∑ z : S, NormedSpace.exp (t • Q) y z * (NormedSpace.exp (t • Q) x z / π z - 1)) -
        ∑ z : S, π z * (NormedSpace.exp (t • Q) x z / π z - 1) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun z _ ↦ ?_
    have hne : π z ≠ 0 := (hπ_pos z).ne'; field_simp [hne]
  rw [hsplit, hmean0, sub_zero]

/-- **Diagonal $2t$ return-probability identity** for reversible semigroups. -/
theorem exp_two_mul_smul_diag_div_sub_one (h : Q.IsReversibleGenerator π) (hπ_pos : ∀ z, 0 < π z)
    (t : ℝ) (x : S) :
    NormedSpace.exp ((2 * t) • Q) x x / π x - 1 = l2DivVec (NormedSpace.exp (t • Q) x) π ^ 2 := by
  rw [exp_two_mul_smul_div_sub_one h hπ_pos t x x, l2DivVec_sq h.isProbDist.nonneg]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Cauchy–Schwarz $2t$ density-ratio bound** for reversible semigroups. -/
theorem abs_exp_two_mul_smul_div_sub_one_le (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ z, 0 < π z) (t : ℝ) (x y : S) :
    |NormedSpace.exp ((2 * t) • Q) x y / π y - 1| ≤
      l2DivVec (NormedSpace.exp (t • Q) x) π * l2DivVec (NormedSpace.exp (t • Q) y) π := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun z : S ↦ √(π z) * (NormedSpace.exp (t • Q) x z / π z - 1))
    (fun z : S ↦ √(π z) * (NormedSpace.exp (t • Q) y z / π z - 1))
  have hlhs : ∑ z : S, (√(π z) * (NormedSpace.exp (t • Q) x z / π z - 1)) *
      (√(π z) * (NormedSpace.exp (t • Q) y z / π z - 1)) =
      NormedSpace.exp ((2 * t) • Q) x y / π y - 1 := by
    rw [exp_two_mul_smul_div_sub_one h hπ_pos t x y]; refine sum_congr rfl fun z _ ↦ ?_
    rw [show (√(π z) * (NormedSpace.exp (t • Q) x z / π z - 1)) *
      (√(π z) * (NormedSpace.exp (t • Q) y z / π z - 1)) =
      (√(π z) * √(π z)) * (NormedSpace.exp (t • Q) x z / π z - 1) *
        (NormedSpace.exp (t • Q) y z / π z - 1) by ring, Real.mul_self_sqrt (h.isProbDist.nonneg z)]
  have hrhs (w : S) : ∑ z : S, (√(π z) * (NormedSpace.exp (t • Q) w z / π z - 1)) ^ 2 =
      l2DivVec (NormedSpace.exp (t • Q) w) π ^ 2 := by
    rw [l2DivVec_sq h.isProbDist.nonneg]
    exact sum_congr rfl fun z _ ↦ by rw [mul_pow, Real.sq_sqrt (h.isProbDist.nonneg z)]
  rw [hlhs, hrhs x, hrhs y, ← mul_pow] at hcs
  exact le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg (l2DivVec_nonneg _ _) (l2DivVec_nonneg _ _))

/-- **Ultracontractive $\ell^\infty(\pi)$ bound at time $2t$**. -/
theorem linfDivVec_exp_two_mul_le_sup_sq [Nonempty S] (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ z, 0 < π z) (t : ℝ) (x : S) :
    linfDivVec (NormedSpace.exp ((2 * t) • Q) x) π ≤
      univ.sup' univ_nonempty (fun z ↦ l2DivVec (NormedSpace.exp (t • Q) z) π ^ 2) := by
  set M := univ.sup' univ_nonempty (fun z ↦ l2DivVec (NormedSpace.exp (t • Q) z) π ^ 2)
  have hM_nn : 0 ≤ M :=
    (sq_nonneg _).trans (le_sup' (fun z ↦ l2DivVec (NormedSpace.exp (t • Q) z) π ^ 2) (mem_univ x))
  have hle_sqrt (w : S) : l2DivVec (NormedSpace.exp (t • Q) w) π ≤ √M :=
    Real.le_sqrt_of_sq_le
      (le_sup' (fun z ↦ l2DivVec (NormedSpace.exp (t • Q) z) π ^ 2) (mem_univ w))
  refine (linfDivVec_le_iff _ _ _).mpr fun y ↦ ?_
  exact (abs_exp_two_mul_smul_div_sub_one_le h hπ_pos t x y).trans
    ((mul_le_mul (hle_sqrt x) (hle_sqrt y) (l2DivVec_nonneg _ _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hM_nn))

/-- **Ultracontractive separation bound at time $2t$**. -/
theorem sepDistVec_exp_two_mul_le_sup_sq [Nonempty S] (h : Q.IsReversibleGenerator π)
    (hπ_pos : ∀ z, 0 < π z) (t : ℝ) (x : S) :
    sepDistVec (NormedSpace.exp ((2 * t) • Q) x) π ≤
      univ.sup' univ_nonempty (fun z ↦ l2DivVec (NormedSpace.exp (t • Q) z) π ^ 2) :=
  (sepDistVec_le_linfDivVec _ _).trans (linfDivVec_exp_two_mul_le_sup_sq h hπ_pos t x)

/-- **Spectral-gap $\ell^\infty(\pi)$ decay bound at time $2t$** for $t \ge 0$. -/
theorem linfDivVec_exp_two_mul_le_div_mul_exp [Nonempty S] (h : Q.IsReversibleGenerator π)
    {π_min : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ z, π_min ≤ π z) {t : ℝ} (ht : 0 ≤ t)
    (x : S) : linfDivVec (NormedSpace.exp ((2 * t) • Q) x) π ≤
      (1 / π_min) * Real.exp (-2 * Q.ctmcSpectralGap π * t) := by
  have hπ_pos : ∀ z, 0 < π z := fun z ↦ hπ_min_pos.trans_le (hπ_min z)
  refine (linfDivVec_exp_two_mul_le_sup_sq h hπ_pos t x).trans (sup'_le _ _ fun z _ ↦ ?_)
  have hle := l2DivVec_exp_smul_le h hπ_pos ht z
  have h1 : 0 ≤ 1 / π z - 1 := sub_nonneg.mpr ((one_le_div (hπ_pos z)).mpr (h.isProbDist.le_one z))
  have hsq : l2DivVec (NormedSpace.exp (t • Q) z) π ^ 2 ≤
      Real.exp (-2 * Q.ctmcSpectralGap π * t) * (1 / π z - 1) := by
    refine (pow_le_pow_left₀ (l2DivVec_nonneg _ _) hle 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt h1, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have hdiv : 1 / π z - 1 ≤ 1 / π_min :=
    (sub_le_self _ zero_le_one).trans (one_div_le_one_div_of_le hπ_min_pos (hπ_min z))
  exact hsq.trans ((mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)).trans_eq (mul_comm _ _))

/-- **Spectral-gap separation decay bound at time $2t$** for $t \ge 0$. -/
theorem sepDistVec_exp_two_mul_le_div_mul_exp [Nonempty S] (h : Q.IsReversibleGenerator π)
    {π_min : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ z, π_min ≤ π z) {t : ℝ} (ht : 0 ≤ t)
    (x : S) : sepDistVec (NormedSpace.exp ((2 * t) • Q) x) π ≤
      (1 / π_min) * Real.exp (-2 * Q.ctmcSpectralGap π * t) :=
  (sepDistVec_le_linfDivVec _ _).trans
    (linfDivVec_exp_two_mul_le_div_mul_exp h hπ_min_pos hπ_min ht x)
end Ultracontractive

/-! ### 4. Lie–Trotter CTMC generator splitting (`Q₁ + Q₂`) -/

section LieTrotterSplitting
variable {S : Type*} [Fintype S]
/-- Sum of two reversible Markov generators with common $\pi$ is reversible for $\pi$. -/
theorem IsReversibleGenerator.add {Q₁ Q₂ : Matrix S S ℝ} {π : S → ℝ}
    (h₁ : Q₁.IsReversibleGenerator π) (h₂ : Q₂.IsReversibleGenerator π) :
    (Q₁ + Q₂).IsReversibleGenerator π :=
  ⟨h₁.isMarkovGenerator.add h₂.isMarkovGenerator, h₁.isProbDist, fun x y ↦ by
    simp only [Matrix.add_apply, mul_add, h₁.detailed_balance x y, h₂.detailed_balance x y]⟩

/-- Nonnegative scalar multiple of a reversible Markov generator is reversible for $\pi$. -/
theorem IsReversibleGenerator.smul {Q : Matrix S S ℝ} {π : S → ℝ}
    (h : Q.IsReversibleGenerator π) {c : ℝ} (hc : 0 ≤ c) : (c • Q).IsReversibleGenerator π :=
  ⟨h.isMarkovGenerator.smul hc, h.isProbDist, fun x y ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * h.detailed_balance x y⟩

section Decidable
variable [DecidableEq S] {Q₁ Q₂ : Matrix S S ℝ}
/-- Lie–Trotter powers $(e^{\delta Q_1} e^{\delta Q_2})^k$ are stochastic for $\delta \ge 0$. -/
theorem isStochasticMatrix_lieTrotter_pow (hQ₁ : Q₁.IsMarkovGenerator)
    (hQ₂ : Q₂.IsMarkovGenerator) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    IsStochasticMatrix ((NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)) ^ k) :=
  ((isStochasticMatrix_exp_smul hQ₁ hδ).mul (isStochasticMatrix_exp_smul hQ₂ hδ)).pow k

/-- Common stationary distributions are invariant under the sum semigroup `exp (t • (Q₁ + Q₂))`. -/
theorem vecMul_exp_smul_add_eq_self {π : S → ℝ} (h₁ : π ᵥ* Q₁ = 0) (h₂ : π ᵥ* Q₂ = 0) (t : ℝ) :
    π ᵥ* NormedSpace.exp (t • (Q₁ + Q₂)) = π :=
  vecMul_exp_smul_eq_self_of_vecMul_eq_zero (by rw [vecMul_add, h₁, h₂, add_zero]) t

/-- Common stationary distributions are invariant under every Lie–Trotter power. -/
theorem vecMul_lieTrotter_pow_eq_self {π : S → ℝ} (h₁ : π ᵥ* Q₁ = 0) (h₂ : π ᵥ* Q₂ = 0)
    (δ : ℝ) (k : ℕ) : π ᵥ* ((NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)) ^ k) = π := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, ← vecMul_vecMul,
      vecMul_exp_smul_eq_self_of_vecMul_eq_zero h₁, vecMul_exp_smul_eq_self_of_vecMul_eq_zero h₂]

section OperatorNorm
open scoped Matrix.Norms.Operator
private lemma hasDerivAt_exp_sub_smul_left (Q : Matrix S S ℝ) (r u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ NormedSpace.exp ((r - v) • Q))
      (-(Q * NormedSpace.exp ((r - u) • Q))) u := by
  have hrew : ∀ v : ℝ, NormedSpace.exp ((r - v) • Q) =
      NormedSpace.exp (v • (-Q)) * NormedSpace.exp (r • Q) := fun v ↦ by
    rw [show r - v = -v + r by ring, exp_add_smul, smul_neg, neg_smul]
  rw [show (fun v : ℝ ↦ NormedSpace.exp ((r - v) • Q)) =
      fun v ↦ NormedSpace.exp (v • (-Q)) * NormedSpace.exp (r • Q) from funext hrew]
  refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Q) u).fun_mul
    (hasDerivAt_const u (NormedSpace.exp (r • Q)))).congr_deriv ?_
  rw [mul_zero, add_zero, neg_mul, neg_mul, Matrix.mul_assoc]; congr 2; exact (hrew u).symm

private lemma exp_smul_commutator_eq_matrixIntervalIntegral (Q₁ Q₂ : Matrix S S ℝ) (u : ℝ) :
    Q₁ * NormedSpace.exp (u • Q₂) - NormedSpace.exp (u • Q₂) * Q₁ =
      matrixIntervalIntegral (fun v ↦ NormedSpace.exp (v • Q₂) *
        (Q₁ * Q₂ - Q₂ * Q₁) * NormedSpace.exp ((u - v) • Q₂)) 0 u := by
  let F : ℝ → Matrix S S ℝ := fun v ↦ NormedSpace.exp (v • Q₂) * Q₁ * NormedSpace.exp ((u - v) • Q₂)
  let F' : ℝ → Matrix S S ℝ :=
    fun v ↦ -(NormedSpace.exp (v • Q₂) * (Q₁ * Q₂ - Q₂ * Q₁) * NormedSpace.exp ((u - v) • Q₂))
  have hderiv : ∀ v ∈ Set.uIcc 0 u, HasDerivAt F (F' v) v := fun v _ ↦
    (((hasDerivAt_exp_smul_const (𝕂 := ℝ) Q₂ v).fun_mul
      (hasDerivAt_const v Q₁)).fun_mul (hasDerivAt_exp_sub_smul_left Q₂ u v)).congr_deriv
      (by dsimp only [F']; noncomm_ring; exact add_comm _ _)
  have hcont : Continuous F' :=
    (((continuous_exp_smul Q₂).matrix_mul continuous_const).matrix_mul
      ((continuous_exp_smul Q₂).comp (continuous_const.sub continuous_id))).neg
  have hftc := matrixIntervalIntegral_deriv_eq_sub_of_continuousOn hderiv hcont.continuousOn
  dsimp only [F, F'] at hftc
  simp only [sub_self, sub_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
    matrixIntervalIntegral_neg, neg_eq_iff_eq_neg, neg_sub] at hftc
  exact hftc.symm

private lemma lieTrotter_sub_eq_matrixIntervalIntegral (Q₁ Q₂ : Matrix S S ℝ) (δ : ℝ) :
    NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂) - NormedSpace.exp (δ • (Q₁ + Q₂)) =
      matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q₁) *
        (Q₁ * NormedSpace.exp (u • Q₂) - NormedSpace.exp (u • Q₂) * Q₁) *
          NormedSpace.exp ((δ - u) • (Q₁ + Q₂))) 0 δ := by
  let G : ℝ → Matrix S S ℝ := fun u ↦ NormedSpace.exp (u • Q₁) * NormedSpace.exp (u • Q₂) *
    NormedSpace.exp ((δ - u) • (Q₁ + Q₂))
  let G' : ℝ → Matrix S S ℝ := fun u ↦ NormedSpace.exp (u • Q₁) *
    (Q₁ * NormedSpace.exp (u • Q₂) - NormedSpace.exp (u • Q₂) * Q₁) *
      NormedSpace.exp ((δ - u) • (Q₁ + Q₂))
  have hderiv : ∀ u ∈ Set.uIcc 0 δ, HasDerivAt G (G' u) u := fun u _ ↦
    (((hasDerivAt_exp_smul_const (𝕂 := ℝ) Q₁ u).fun_mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q₂ u)).fun_mul
      (hasDerivAt_exp_sub_smul_left (Q₁ + Q₂) δ u)).congr_deriv (by dsimp only [G']; noncomm_ring)
  have hcont : Continuous G' :=
    ((continuous_exp_smul Q₁).matrix_mul
      ((continuous_const.matrix_mul (continuous_exp_smul Q₂)).sub
        ((continuous_exp_smul Q₂).matrix_mul continuous_const))).matrix_mul
      ((continuous_exp_smul (Q₁ + Q₂)).comp (continuous_const.sub continuous_id))
  have hftc := matrixIntervalIntegral_deriv_eq_sub_of_continuousOn hderiv hcont.continuousOn
  dsimp only [G, G'] at hftc
  simp only [sub_self, sub_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul]
    at hftc; exact hftc.symm

/-- **Single-step Lie–Trotter `L∞` operator-norm error bound**. -/
theorem linfty_opNorm_lieTrotter_sub_le (hQ₁ : Q₁.IsMarkovGenerator) (hQ₂ : Q₂.IsMarkovGenerator)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂) - NormedSpace.exp (δ • (Q₁ + Q₂))‖ ≤
      (1 / 2 : ℝ) * ‖Q₁ * Q₂ - Q₂ * Q₁‖ * δ ^ 2 := by
  set K := Q₁ * Q₂ - Q₂ * Q₁
  have hcomm_le : ∀ u ∈ Set.Icc 0 δ,
      ‖Q₁ * NormedSpace.exp (u • Q₂) - NormedSpace.exp (u • Q₂) * Q₁‖ ≤ ‖K‖ * u := by
    rintro u ⟨hu0, _⟩; rw [exp_smul_commutator_eq_matrixIntervalIntegral Q₁ Q₂ u]
    have hcontF : Continuous fun v ↦ NormedSpace.exp (v • Q₂) * K *
        NormedSpace.exp ((u - v) • Q₂) :=
      ((continuous_exp_smul Q₂).matrix_mul continuous_const).matrix_mul
        ((continuous_exp_smul Q₂).comp (continuous_const.sub continuous_id))
    refine (linfty_opNorm_matrixIntervalIntegral_le_of_continuousOn hu0 hcontF.continuousOn).trans
      ((intervalIntegral.integral_mono_on hu0 (hcontF.norm.intervalIntegrable 0 u)
        (intervalIntegrable_const (c := ‖K‖)) fun v hv ↦ ?_).trans_eq (by simp [mul_comm]))
    have h1 := linfty_opNorm_exp_smul_le hQ₂ hv.1
    have h2 := linfty_opNorm_exp_smul_le hQ₂ (sub_nonneg.mpr hv.2)
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg K)) h2
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [lieTrotter_sub_eq_matrixIntervalIntegral Q₁ Q₂ δ]
  have hcontG : Continuous fun u ↦ NormedSpace.exp (u • Q₁) *
      (Q₁ * NormedSpace.exp (u • Q₂) - NormedSpace.exp (u • Q₂) * Q₁) *
        NormedSpace.exp ((δ - u) • (Q₁ + Q₂)) :=
    ((continuous_exp_smul Q₁).matrix_mul
      ((continuous_const.matrix_mul (continuous_exp_smul Q₂)).sub
        ((continuous_exp_smul Q₂).matrix_mul continuous_const))).matrix_mul
      ((continuous_exp_smul (Q₁ + Q₂)).comp (continuous_const.sub continuous_id))
  refine (linfty_opNorm_matrixIntervalIntegral_le_of_continuousOn hδ hcontG.continuousOn).trans ?_
  have hrhs_cont : Continuous (fun u : ℝ ↦ ‖K‖ * u) := continuous_const.mul continuous_id
  refine (intervalIntegral.integral_mono_on hδ (hcontG.norm.intervalIntegrable 0 δ)
    (hrhs_cont.intervalIntegrable 0 δ) fun u hu ↦ ?_).trans_eq ?_
  · have h1 := linfty_opNorm_exp_smul_le hQ₁ hu.1
    have h2 := linfty_opNorm_exp_smul_le (hQ₁.add hQ₂) (sub_nonneg.mpr hu.2)
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul h1 (hcomm_le u hu) (norm_nonneg _)
      zero_le_one) h2 (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg (norm_nonneg K)
      hu.1))).trans_eq (by ring))
  · have hid : ∫ u in (0 : ℝ)..δ, u = δ ^ 2 / 2 - 0 ^ 2 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ u ^ 2 / 2)
        (fun u _ ↦ by simpa using ((hasDerivAt_pow 2 u).div_const 2))
        (continuous_id.intervalIntegrable 0 δ)
    rw [intervalIntegral.integral_const_mul, hid]; ring

/-- **Global $k$-step Lie–Trotter `L∞` operator-norm error bound**. -/
theorem linfty_opNorm_lieTrotter_pow_sub_le (hQ₁ : Q₁.IsMarkovGenerator)
    (hQ₂ : Q₂.IsMarkovGenerator) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    ‖(NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)) ^ k -
      NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂))‖ ≤
      (1 / 2 : ℝ) * ‖Q₁ * Q₂ - Q₂ * Q₁‖ * ((k : ℝ) * δ) * δ := by
  set A := NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)
  have hA_le : ‖A‖ ≤ 1 := linfty_opNorm_le_one_of_isStochasticMatrix
    ((isStochasticMatrix_exp_smul hQ₁ hδ).mul (isStochasticMatrix_exp_smul hQ₂ hδ))
  have htelescope : ‖A ^ k - NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂))‖ ≤
      (k : ℝ) * ‖A - NormedSpace.exp (δ • (Q₁ + Q₂))‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hexp_succ : NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * δ) • (Q₁ + Q₂)) =
          NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂)) * NormedSpace.exp (δ • (Q₁ + Q₂)) := by
        rw [← exp_add_smul]; congr 2; push_cast; ring
      have hsplit : A ^ (k + 1) - NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * δ) • (Q₁ + Q₂)) =
          (A ^ k - NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂))) * A +
            NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂)) *
              (A - NormedSpace.exp (δ • (Q₁ + Q₂))) := by
        rw [pow_succ, hexp_succ]; noncomm_ring
      have hBk_le : ‖NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂))‖ ≤ 1 :=
        linfty_opNorm_exp_smul_le (hQ₁.add hQ₂) (mul_nonneg (Nat.cast_nonneg k) hδ)
      rw [hsplit]
      exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans
        ((add_le_add (mul_le_mul ih hA_le (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hBk_le (norm_nonneg _))).trans_eq (by push_cast; ring))
  exact (htelescope.trans (mul_le_mul_of_nonneg_left
    (linfty_opNorm_lieTrotter_sub_le hQ₁ hQ₂ hδ) (Nat.cast_nonneg k))).trans_eq (by ring)

private lemma tvDistVec_vecMul_le_half_linfty_opNorm (M₁ M₂ : Matrix S S ℝ) {μ : S → ℝ}
    (hμ : IsProbDist μ) : tvDistVec (μ ᵥ* M₁) (μ ᵥ* M₂) ≤ (1 / 2 : ℝ) * ‖M₁ - M₂‖ := by
  rw [tvDistVec_apply]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hrow (i : S) : ∑ j : S, |(M₁ - M₂) i j| ≤ ‖M₁ - M₂‖ := by
    rw [Matrix.linfty_opNorm_def]
    have hle : (∑ j : S, ‖(M₁ - M₂) i j‖₊ : ℝ) ≤
        ((univ.sup fun k : S ↦ ∑ j : S, ‖(M₁ - M₂) k j‖₊ : ℝ≥0) : ℝ) := by
      exact_mod_cast le_sup (f := fun k : S ↦ ∑ j : S, ‖(M₁ - M₂) k j‖₊) (mem_univ i)
    simpa [Real.norm_eq_abs] using hle
  calc ∑ j : S, |(μ ᵥ* M₁) j - (μ ᵥ* M₂) j|
      = ∑ j : S, |∑ i : S, μ i * (M₁ - M₂) i j| := sum_congr rfl fun _ _ ↦ congrArg abs (by
          simp only [vecMul, dotProduct, ← sum_sub_distrib, Matrix.sub_apply, mul_sub])
    _ ≤ ∑ j : S, ∑ i : S, μ i * |(M₁ - M₂) i j| := sum_le_sum fun _ _ ↦
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hμ.nonneg i)])
    _ = ∑ i : S, μ i * ∑ j : S, |(M₁ - M₂) i j| := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
    _ ≤ ∑ i : S, μ i * ‖M₁ - M₂‖ :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hμ.nonneg i)
    _ = ‖M₁ - M₂‖ := by rw [← sum_mul, hμ.sum_eq_one, one_mul]

/-- **Total-variation Lie–Trotter CTMC splitting bound** after $k$ steps of size $\delta \ge 0$. -/
theorem tvDistVec_lieTrotter_pow_le (hQ₁ : Q₁.IsMarkovGenerator) (hQ₂ : Q₂.IsMarkovGenerator)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) {μ : S → ℝ} (hμ : IsProbDist μ) :
    tvDistVec (μ ᵥ* ((NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)) ^ k))
      (μ ᵥ* NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂))) ≤
      (1 / 4 : ℝ) * ‖Q₁ * Q₂ - Q₂ * Q₁‖ * ((k : ℝ) * δ) * δ :=
  ((tvDistVec_vecMul_le_half_linfty_opNorm _ _ hμ).trans
    (mul_le_mul_of_nonneg_left (linfty_opNorm_lieTrotter_pow_sub_le hQ₁ hQ₂ hδ k)
      (by norm_num))).trans_eq (by ring)

/-- Horizon form of `tvDistVec_lieTrotter_pow_le` under $(k : \mathbb{R}) \cdot \delta \le T$. -/
theorem tvDistVec_lieTrotter_pow_le_of_mul_le (hQ₁ : Q₁.IsMarkovGenerator)
    (hQ₂ : Q₂.IsMarkovGenerator) {δ T : ℝ} (hδ : 0 ≤ δ) {k : ℕ} (hkT : (k : ℝ) * δ ≤ T)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    tvDistVec (μ ᵥ* ((NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)) ^ k))
      (μ ᵥ* NormedSpace.exp (((k : ℝ) * δ) • (Q₁ + Q₂))) ≤
      (1 / 4 : ℝ) * ‖Q₁ * Q₂ - Q₂ * Q₁‖ * T * δ :=
  (tvDistVec_lieTrotter_pow_le hQ₁ hQ₂ hδ k hμ).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkT (mul_nonneg (by norm_num) (norm_nonneg _))) hδ)
end OperatorNorm
end Decidable
end LieTrotterSplitting

/-! ### 5. Non-vacuity, sharpness, and two-state spectral-gap witnesses -/

section Witnesses
/-- Nontrivial positive witness: nonzero `Q` and `π > 0` satisfying `IsReversibleGenerator Q π`. -/
theorem exists_isReversibleGenerator_ne_zero {S : Type*} [Fintype S] [Nontrivial S] :
    ∃ (Q : Matrix S S ℝ) (π : S → ℝ), Q ≠ 0 ∧ (∀ x, 0 < π x) ∧ Q.IsReversibleGenerator π := by
  classical
  have hcard : 2 ≤ Fintype.card S := Fintype.one_lt_card
  set c : ℝ := (Fintype.card S : ℝ)⁻¹; have hc_pos : 0 < c := by positivity
  let π : S → ℝ := fun _ ↦ c; let Q : Matrix S S ℝ := of fun x y ↦ if x = y then -(1 - c) else c
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne S
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 x₀) x₁
    simp only [Q, Matrix.of_apply, hne, ↓reduceIte, Matrix.zero_apply] at h01
    exact hc_pos.ne' h01
  have hπ_prob : IsProbDist π := ⟨fun _ ↦ hc_pos.le, by
    simp only [π, sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity)⟩
  have hQ_gen : Q.IsMarkovGenerator := by
    rw [isMarkovGenerator_iff, isMetzler_iff]
    refine ⟨fun i j hij ↦ by simp [Q, hij, hc_pos.le], fun i ↦ ?_⟩
    have hsplit : ∑ j : S, Q i j = Q i i + ∑ j ∈ univ.erase i, Q i j :=
      (add_sum_erase univ (fun j ↦ Q i j) (mem_univ i)).symm
    have hdiag : Q i i = -(1 - c) := by simp [Q]
    rw [hsplit, hdiag, sum_congr rfl fun j hj ↦ show Q i j = c by
        simp [Q, (ne_of_mem_erase hj).symm],
      sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card S), Nat.cast_one]
    linarith [mul_inv_cancel₀ (show (Fintype.card S : ℝ) ≠ 0 by positivity)]
  exact ⟨Q, π, hQ_ne, fun _ ↦ hc_pos, hQ_gen, hπ_prob, fun x y ↦ by
    by_cases hxy : x = y; · subst hxy; rfl
    · simp [π, Q, hxy, Ne.symm hxy]⟩

/-- Negative witness: Markov generator `Q` and `π > 0` failing `IsReversibleGenerator Q π`. -/
theorem exists_isMarkovGenerator_not_isReversibleGenerator {S : Type*} [Fintype S] [Nontrivial S] :
    ∃ (Q : Matrix S S ℝ) (π : S → ℝ), Q.IsMarkovGenerator ∧ IsProbDist π ∧ (∀ x, 0 < π x) ∧
      ¬ Q.IsReversibleGenerator π := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne S
  set c : ℝ := (Fintype.card S : ℝ)⁻¹; have hc_pos : 0 < c := by positivity
  let π : S → ℝ := fun _ ↦ c
  let Q : Matrix S S ℝ := of fun x y ↦
    if x = x₀ then (if y = x₀ then -1 else if y = x₁ then 1 else 0) else 0
  have hπ_prob : IsProbDist π := ⟨fun _ ↦ hc_pos.le, by
    simp only [π, sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity)⟩
  have hQ_gen : Q.IsMarkovGenerator := by
    rw [isMarkovGenerator_iff, isMetzler_iff]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i = x₀
      · subst hi; simp only [Q, Matrix.of_apply, ↓reduceIte, hij.symm]; split_ifs <;> norm_num
      · simp [Q, hi]
    · by_cases hi : i = x₀
      · subst hi
        have hs : ∑ j : S, Q i j = Q i i + (Q i x₁ + ∑ j ∈ (univ.erase i).erase x₁, Q i j) := by
          rw [← add_sum_erase univ (fun j ↦ Q i j) (mem_univ i),
            ← add_sum_erase (univ.erase i) (fun j ↦ Q i j) (mem_erase.mpr ⟨hne.symm, mem_univ x₁⟩)]
        rw [hs, sum_eq_zero fun j hj ↦ by
          simp [Q, (mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1]]
        simp [Q, hne.symm]
      · simp [Q, hi]
  refine ⟨Q, π, hQ_gen, hπ_prob, fun _ ↦ hc_pos, fun hrev ↦ ?_⟩
  have hdb := hrev.detailed_balance x₀ x₁
  simp only [π, Q, Matrix.of_apply, ↓reduceIte, hne.symm, mul_one, mul_zero] at hdb
  exact hc_pos.ne' hdb

/-- `Matrix.flipGeneratorFinTwo` is reversible with respect to `(1/2, 1/2)` on `Fin 2`. -/
theorem isReversibleGenerator_flipGeneratorFinTwo :
    flipGeneratorFinTwo.IsReversibleGenerator (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  refine ⟨isMarkovGenerator_flipGeneratorFinTwo, ⟨fun _ ↦ by norm_num, ?_⟩, fun i j ↦ ?_⟩
  · norm_num [Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> norm_num [flipGeneratorFinTwo_apply]

/-- Exact spectral-gap evaluation on `Fin 2`: `flipGeneratorFinTwo` has spectral gap `2`. -/
theorem ctmcSpectralGap_flipGeneratorFinTwo :
    flipGeneratorFinTwo.ctmcSpectralGap (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 2 := by
  have hrev := isReversibleGenerator_flipGeneratorFinTwo
  have hπ_pos : ∀ x : Fin 2, 0 < (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x := fun _ ↦ by norm_num
  let g : Fin 2 → ℝ := ![1, -1]
  have hg_eig : flipGeneratorFinTwo *ᵥ g = (-2 : ℝ) • g := by
    ext i; fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, flipGeneratorFinTwo_apply, g]
  have hg_mean : ctmcExpect (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) g = 0 := by
    norm_num [ctmcExpect_def, Fin.sum_univ_two, g]
  have hg_ne : g ≠ 0 := fun h0 ↦ by have h00 := congr_fun h0 0; norm_num [g] at h00
  refine le_antisymm
    (ctmcSpectralGap_le_of_mulVec_eq_neg_smul hrev hπ_pos hg_eig hg_mean hg_ne).1 ?_
  refine le_ctmcSpectralGap_of_forall hπ_pos fun f hf ↦ (le_div_iff₀ hf).mpr ?_
  have hdir : flipGeneratorFinTwo.ctmcDirichletForm (fun _ ↦ (1 / 2 : ℝ)) f f =
      (f 0 - f 1) ^ 2 / 2 := by
    rw [ctmcDirichletForm_self_eq_half_sum_sq hrev f]
    simp only [Fin.sum_univ_two, flipGeneratorFinTwo_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte]; ring
  have hvar : ctmcVar (fun _ ↦ (1 / 2 : ℝ)) f = (f 0 - f 1) ^ 2 / 4 := by
    simp only [ctmcVar_def, ctmcExpect_def, Fin.sum_univ_two]; ring
  rw [hdir, hvar]; linarith
end Witnesses
end Matrix
