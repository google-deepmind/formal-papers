module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.InverseGaussian.Basic
import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# Foundations of the Hyperbolic Sigma Model (`H^{2|2}`) in Horospherical Coordinates

Foundational API for the `H^{2|2}` hyperbolic sigma model on a finite weighted graph `(G, β)` with
pinning field `ε`: horospherical actions, component pinning, precision matrix, Schrödinger
congruence, M-matrix inverse positivity, Gaussian `s`-integration (`TauCeti`), and 1D
inverse-Gaussian bridges (`TauCeti`).

## Main declarations

- `horosphericalPairAction`, `horosphericalPinningAction`, `IsComponentPinned`,
  `isComponentPinned_of_connected`, `half_sum_adj_eq_sum_edgeFinset`
- `adjWeightMatrix`, `unpinnedHorosphericalMatrix`, `pinningDiagMatrix`, `horosphericalMatrix`,
  `isSymm_horosphericalMatrix`, `dotProduct_horosphericalMatrix_mulVec`,
  `posSemidef_horosphericalMatrix`, `posDef_horosphericalMatrix`, `det_pos_horosphericalMatrix`,
  `isUnit_det_horosphericalMatrix`, `half_dotProduct_exp_neg_sub_one_horosphericalMatrix`
- `schrodingerMatrix`, `sabotTarresPotential`, `horosphericalMatrix_eq_diag_mul_schrodinger`,
  `schrodingerMatrix_mulVec_exp`, `inv_mulVec_nonneg_of_posDef_schrodinger`,
  `inv_mulVec_pos_of_posDef_schrodinger`
- `horosphericalJointDensity`, `horosphericalMarginalDensity`, `continuous_horosphericalMatrix`,
  `continuous_horosphericalJointDensity`, `continuous_horosphericalMarginalDensity`,
  `horosphericalJointDensity_eq_marginal_mul_gaussian`, `integral_exp_neg_half_quadForm_posDef`,
  `lintegral_exp_neg_half_quadForm_posDef`, `integral_horosphericalJointDensity_eq_marginal`,
  `lintegral_horosphericalJointDensity_eq_marginal`
- `integral_Ioi_inv_mul_sqrt_exp`, `lintegral_Ioi_inv_mul_sqrt_exp`,
  `integral_Ioi_inv_sqrt_exp`, `lintegral_Ioi_inv_sqrt_exp`
- `isComponentPinned_top_fin_two`, `not_isComponentPinned_bot_fin_two`,
  `posDef_horosphericalMatrix_top_fin_two`, `not_posDef_horosphericalMatrix_bot_fin_two`
-/

public section

open MeasureTheory Real Set
open scoped ENNReal Finset Matrix RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Horospherical actions, pinning predicate, and edge sums -/

section Actions

variable {W : Type*}

/-- Pairwise horospherical action between `a` and `b` for `(t, s)`. -/
noncomputable def horosphericalPairAction (t s : W → ℝ) (a b : W) : ℝ :=
  Real.cosh (t a - t b) + (1 / 2 : ℝ) * (s a - s b) ^ 2 * Real.exp (t a + t b)

theorem horosphericalPairAction_def (t s : W → ℝ) : horosphericalPairAction t s = fun a b ↦
    Real.cosh (t a - t b) + (1 / 2 : ℝ) * (s a - s b) ^ 2 * Real.exp (t a + t b) := by rfl

@[simp, grind =]
theorem horosphericalPairAction_apply (t s : W → ℝ) (a b : W) : horosphericalPairAction t s a b =
    Real.cosh (t a - t b) + (1 / 2 : ℝ) * (s a - s b) ^ 2 * Real.exp (t a + t b) := by rfl

/-- Symmetry of the pairwise horospherical action. -/
theorem horosphericalPairAction_comm (t s : W → ℝ) (a b : W) :
    horosphericalPairAction t s a b = horosphericalPairAction t s b a := by
  simp only [horosphericalPairAction_apply]
  rw [show Real.cosh (t a - t b) = Real.cosh (t b - t a) by rw [← Real.cosh_neg, neg_sub],
    show (s a - s b) ^ 2 = (s b - s a) ^ 2 by ring, add_comm (t a) (t b)]

/-- The pairwise horospherical action equals `1` on the diagonal. -/
theorem horosphericalPairAction_self (t s : W → ℝ) (a : W) :
    horosphericalPairAction t s a a = 1 := by simp

/-- The pairwise horospherical action is at least `1`. -/
theorem horosphericalPairAction_sub_one_nonneg (t s : W → ℝ) (a b : W) :
    0 ≤ horosphericalPairAction t s a b - 1 := by
  simp only [horosphericalPairAction_apply]
  linarith [Real.one_le_cosh (t a - t b),
    show (0 : ℝ) ≤ (1 / 2 : ℝ) * (s a - s b) ^ 2 * Real.exp (t a + t b) by positivity]

/-- Pinning horospherical action at a single site `(t, s)`. -/
noncomputable def horosphericalPinningAction (t s : ℝ) : ℝ :=
  Real.cosh t + (1 / 2 : ℝ) * s ^ 2 * Real.exp t

theorem horosphericalPinningAction_def : horosphericalPinningAction = fun t s ↦
    Real.cosh t + (1 / 2 : ℝ) * s ^ 2 * Real.exp t := by rfl

@[simp, grind =]
theorem horosphericalPinningAction_apply (t s : ℝ) :
    horosphericalPinningAction t s = Real.cosh t + (1 / 2 : ℝ) * s ^ 2 * Real.exp t := by rfl

/-- The pinning action at `(0, 0)` equals `1`. -/
theorem horosphericalPinningAction_zero : horosphericalPinningAction 0 0 = 1 := by simp

/-- The pinning horospherical action is at least `1`. -/
theorem horosphericalPinningAction_sub_one_nonneg (t s : ℝ) :
    0 ≤ horosphericalPinningAction t s - 1 := by
  simp only [horosphericalPinningAction_apply]
  linarith [Real.one_le_cosh t, show (0 : ℝ) ≤ (1 / 2 : ℝ) * s ^ 2 * Real.exp t by positivity]

/-- A nonnegative field `ε` on `G` is **component-pinned** if every vertex reaches some `r` with
`0 < ε r`. -/
@[expose]
def IsComponentPinned {V : Type*} (G : SimpleGraph V) (ε : V → ℝ) : Prop :=
  (∀ i, 0 ≤ ε i) ∧ ∀ v, ∃ r, G.Reachable v r ∧ 0 < ε r

@[grind =]
theorem isComponentPinned_iff {V : Type*} (G : SimpleGraph V) (ε : V → ℝ) :
    IsComponentPinned G ε ↔ (∀ i, 0 ≤ ε i) ∧ ∀ v, ∃ r, G.Reachable v r ∧ 0 < ε r := Iff.rfl

/-- Any nonnegative pinning field on a connected graph positive at one vertex is component-pinned.
-/
theorem isComponentPinned_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {ε : V → ℝ} (hε : ∀ i, 0 ≤ ε i) (hpos : ∃ r, 0 < ε r) : IsComponentPinned G ε :=
  ⟨hε, fun v ↦ let ⟨r, hr⟩ := hpos; ⟨r, hG v r, hr⟩⟩

/-- Half of the double adjacency sum of a symmetric `f` equals the `Sym2.lift` sum over
`G.edgeFinset`. -/
theorem half_sum_adj_eq_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (f : V → V → ℝ) (hf : ∀ i j, f i j = f j i) :
    (1 / 2 : ℝ) * ∑ i, ∑ j, (if G.Adj i j then f i j else 0) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  classical
  suffices ∑ i, ∑ j, (if G.Adj i j then f i j else 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e by linarith
  rw [show ∑ i, ∑ j, (if G.Adj i j then f i j else 0) =
    ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2), f p.1 p.2 by
      rw [Finset.sum_filter, ← Fintype.sum_prod_type']]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
      s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    have hfib : ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)).filter
        (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨(·.2), (·.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hab, Or.inl ⟨h1, h2⟩⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hab.symm, Or.inr ⟨h1, h2⟩⟩))⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hab.ne (Prod.mk.inj h).1), Sym2.lift_mk, hf b a, two_mul]

end Actions

/-! ### 2. Horospherical precision matrix and Schrödinger congruence -/

section Matrices

variable {V : Type*}

private lemma adj_ite_symm (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} {a b : ℝ}
    (hab : G.Adj i j → a = b) : (if G.Adj j i then a else 0) = if G.Adj i j then b else 0 := by
  by_cases h : G.Adj i j
  · rw [ite_eq_left h.symm, ite_eq_left h, hab h]
  · rw [ite_eq_right (fun h' ↦ h h'.symm), ite_eq_right h]

/-- Weighted adjacency matrix of `G` with edge weights `β` (zero on the diagonal). -/
noncomputable def adjWeightMatrix (G : SimpleGraph V) (β : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ @ite _ (G.Adj i j) (Classical.propDecidable _) (β i j) 0

@[simp]
theorem adjWeightMatrix_apply_diag (G : SimpleGraph V) (β : V → V → ℝ) (i : V) :
    adjWeightMatrix G β i i = 0 := by simp [adjWeightMatrix]

theorem adjWeightMatrix_apply_of_adj (G : SimpleGraph V) (β : V → V → ℝ) {i j : V}
    (h : G.Adj i j) : adjWeightMatrix G β i j = β i j := by simp [adjWeightMatrix, h]

theorem adjWeightMatrix_apply_of_not_adj (G : SimpleGraph V) (β : V → V → ℝ) {i j : V}
    (h : ¬ G.Adj i j) : adjWeightMatrix G β i j = 0 := by simp [adjWeightMatrix, h]

theorem adjWeightMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (β : V → V → ℝ) (i j : V) :
    adjWeightMatrix G β i j = if G.Adj i j then β i j else 0 := by
  by_cases h : G.Adj i j <;> simp [adjWeightMatrix, h]

/-- Diagonal pinning matrix with `(i, i)` entry `ε i * exp (t i)`. -/
noncomputable def pinningDiagMatrix [DecidableEq V] (ε t : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ε i * Real.exp (t i)

theorem pinningDiagMatrix_def [DecidableEq V] (ε t : V → ℝ) :
    pinningDiagMatrix ε t = Matrix.diagonal fun i ↦ ε i * Real.exp (t i) := by rfl

@[simp, grind =]
theorem pinningDiagMatrix_apply_diag [DecidableEq V] (ε t : V → ℝ) (i : V) :
    pinningDiagMatrix ε t i i = ε i * Real.exp (t i) := by simp [pinningDiagMatrix]

@[simp]
theorem pinningDiagMatrix_apply_of_ne [DecidableEq V] (ε t : V → ℝ) {i j : V} (h : i ≠ j) :
    pinningDiagMatrix ε t i j = 0 := by simp [pinningDiagMatrix, h]

/-- Discrete Schrödinger matrix `2 * diag γ - adjWeightMatrix G β`. -/
@[expose]
noncomputable def schrodingerMatrix [DecidableEq V] (G : SimpleGraph V) (β : V → V → ℝ)
    (γ : V → ℝ) : Matrix V V ℝ := Matrix.diagonal (fun i ↦ 2 * γ i) - adjWeightMatrix G β

theorem schrodingerMatrix_def [DecidableEq V] (G : SimpleGraph V) (β : V → V → ℝ) (γ : V → ℝ) :
    schrodingerMatrix G β γ = Matrix.diagonal (fun i ↦ 2 * γ i) - adjWeightMatrix G β := rfl

@[simp, grind =]
theorem schrodingerMatrix_apply_diag [DecidableEq V] (G : SimpleGraph V) (β : V → V → ℝ)
    (γ : V → ℝ) (i : V) : schrodingerMatrix G β γ i i = 2 * γ i := by simp [schrodingerMatrix]

theorem schrodingerMatrix_apply_of_adj [DecidableEq V] (G : SimpleGraph V) (β : V → V → ℝ)
    (γ : V → ℝ) {i j : V} (h : G.Adj i j) : schrodingerMatrix G β γ i j = -β i j := by
  simp [schrodingerMatrix, h.ne, adjWeightMatrix_apply_of_adj G β h]

theorem schrodingerMatrix_apply_of_not_adj [DecidableEq V] (G : SimpleGraph V) (β : V → V → ℝ)
    (γ : V → ℝ) {i j : V} (hne : i ≠ j) (h : ¬ G.Adj i j) : schrodingerMatrix G β γ i j = 0 := by
  simp [schrodingerMatrix, hne, adjWeightMatrix_apply_of_not_adj G β h]

/-- Sabot–Tarrès potential `γ_i(t) = (1 / 2) * exp (-t i) * (∑_{j ~ i} β_{ij} exp (t j) + ε i)`. -/
noncomputable def sabotTarresPotential [Fintype V] (G : SimpleGraph V) (β : V → V → ℝ)
    (ε t : V → ℝ) (i : V) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-t i) *
    ((∑ j, @ite _ (G.Adj i j) (Classical.propDecidable _) (β i j * Real.exp (t j)) 0) + ε i)

theorem sabotTarresPotential_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : V → V → ℝ) (ε t : V → ℝ) (i : V) : sabotTarresPotential G β ε t i = (1 / 2 : ℝ) *
      Real.exp (-t i) * ((∑ j, if G.Adj i j then β i j * Real.exp (t j) else 0) + ε i) := by
  unfold sabotTarresPotential; congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : G.Adj i j <;> simp [h]

section FiniteMatrices

variable [Fintype V] [DecidableEq V]

/-- Unpinned horospherical Laplacian matrix: diagonal
`∑ k, if G.Adj k i then β k i * exp (t k + t i) else 0`, off-diagonal
`if G.Adj i j then -(β i j * exp (t i + t j)) else 0`. -/
noncomputable def unpinnedHorosphericalMatrix (G : SimpleGraph V) (β : V → V → ℝ) (t : V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then
    ∑ k, @ite _ (G.Adj k i) (Classical.propDecidable _) (β k i * Real.exp (t k + t i)) 0
  else @ite _ (G.Adj i j) (Classical.propDecidable _) (-(β i j * Real.exp (t i + t j))) 0

theorem unpinnedHorosphericalMatrix_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : V → V → ℝ) (t : V → ℝ) (i : V) : unpinnedHorosphericalMatrix G β t i i =
      ∑ k, if G.Adj k i then β k i * Real.exp (t k + t i) else 0 := by
  unfold unpinnedHorosphericalMatrix; simp only [Matrix.of_apply, ↓reduceIte]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : G.Adj k i <;> simp [h]

theorem unpinnedHorosphericalMatrix_apply_of_adj (G : SimpleGraph V) (β : V → V → ℝ) (t : V → ℝ)
    {i j : V} (h : G.Adj i j) :
    unpinnedHorosphericalMatrix G β t i j = -(β i j * Real.exp (t i + t j)) := by
  unfold unpinnedHorosphericalMatrix; simp [h.ne, h]

theorem unpinnedHorosphericalMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : V → V → ℝ) (t : V → ℝ) {i j : V} (hne : i ≠ j) : unpinnedHorosphericalMatrix G β t i j =
      if G.Adj i j then -(β i j * Real.exp (t i + t j)) else 0 := by
  unfold unpinnedHorosphericalMatrix; simp only [Matrix.of_apply, hne, ↓reduceIte]
  by_cases h : G.Adj i j <;> simp [h]

/-- Horospherical precision matrix `unpinnedHorosphericalMatrix G β t + pinningDiagMatrix ε t`. -/
@[expose]
noncomputable def horosphericalMatrix (G : SimpleGraph V) (β : V → V → ℝ) (ε t : V → ℝ) :
    Matrix V V ℝ := unpinnedHorosphericalMatrix G β t + pinningDiagMatrix ε t

theorem horosphericalMatrix_def (G : SimpleGraph V) (β : V → V → ℝ) (ε t : V → ℝ) :
    horosphericalMatrix G β ε t = unpinnedHorosphericalMatrix G β t + pinningDiagMatrix ε t := rfl

/-- The horospherical precision matrix is symmetric whenever `β` is symmetric. -/
theorem isSymm_horosphericalMatrix (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (ε t : V → ℝ) : (horosphericalMatrix G β ε t).IsSymm := by
  classical
  ext i j; simp only [Matrix.transpose_apply, horosphericalMatrix, Matrix.add_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [unpinnedHorosphericalMatrix_apply_of_ne G β t (Ne.symm hij),
      unpinnedHorosphericalMatrix_apply_of_ne G β t hij,
      pinningDiagMatrix_apply_of_ne ε t (Ne.symm hij), pinningDiagMatrix_apply_of_ne ε t hij]
    exact congr_arg (· + 0) (adj_ite_symm G fun _ ↦ by rw [hβsymm j i, add_comm (t j) (t i)])

private lemma isHermitian_horosphericalMatrix (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (ε t : V → ℝ) : (horosphericalMatrix G β ε t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_horosphericalMatrix G hβsymm ε t

/-- Quadratic-form identity for `horosphericalMatrix`: weighted Dirichlet energy plus pinning. -/
theorem dotProduct_horosphericalMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (ε t v : V → ℝ) :
    dotProduct v (horosphericalMatrix G β ε t *ᵥ v) = (1 / 2 : ℝ) * (∑ i, ∑ j,
      if G.Adj i j then β i j * Real.exp (t i + t j) * (v i - v j) ^ 2 else 0) +
      ∑ i, ε i * Real.exp (t i) * (v i) ^ 2 := by
  rw [horosphericalMatrix_def, Matrix.add_mulVec, dotProduct_add]; congr 1
  · have hrow : ∀ i : V, (unpinnedHorosphericalMatrix G β t *ᵥ v) i =
        (∑ j, if G.Adj j i then β j i * Real.exp (t j + t i) else 0) * v i -
          ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * v j else 0 := fun i ↦ by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        unpinnedHorosphericalMatrix_apply_diag, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        show -(if G.Adj i i then β i i * Real.exp (t i + t i) * v i else 0) = 0 by simp, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [unpinnedHorosphericalMatrix_apply_of_ne G β t (Finset.ne_of_mem_erase hj).symm]
        split_ifs <;> ring
    simp only [dotProduct, hrow, mul_sub, Finset.sum_sub_distrib]
    have hdiag : ∑ i, v i * ((∑ j, if G.Adj j i then β j i * Real.exp (t j + t i) else 0) * v i) =
        ∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (v i) ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [ite_mul, zero_mul, mul_ite, mul_zero]
          exact adj_ite_symm G fun _ ↦ by rw [hβsymm j i, add_comm (t j) (t i)]; ring
    have hswap : ∑ i, ∑ j, (if G.Adj i j then β i j * Real.exp (t i + t j) * (v i) ^ 2 else 0) =
        ∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (v j) ^ 2 else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        adj_ite_symm G fun _ ↦ by rw [hβsymm j i, add_comm (t j) (t i)]
    have hcross : ∑ i, v i * (∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * v j else 0) =
        ∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (v i * v j) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hexp : ∑ i, ∑ j, (if G.Adj i j then β i j * Real.exp (t i + t j) * (v i - v j) ^ 2 else 0)
        = (∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (v i) ^ 2 else 0) +
          (∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (v j) ^ 2 else 0) -
          2 * ∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (v i * v j) else 0 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hdiag, hcross, hexp, ← hswap]; ring
  · simp only [dotProduct, pinningDiagMatrix_def, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `horosphericalMatrix` is positive semidefinite when `β` is symmetric and `≥ 0` on edges and
`ε ≥ 0`. -/
theorem posSemidef_horosphericalMatrix (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβnn : ∀ i j, G.Adj i j → 0 ≤ β i j)
    {ε : V → ℝ} (hε : ∀ i, 0 ≤ ε i) (t : V → ℝ) : (horosphericalMatrix G β ε t).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_horosphericalMatrix G hβsymm ε t) fun v ↦ ?_
  rw [star_trivial, dotProduct_horosphericalMatrix_mulVec G hβsymm ε t v]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg
    fun j _ ↦ by
      split_ifs with h
      · exact mul_nonneg (mul_nonneg (hβnn i j h) (Real.exp_nonneg _)) (sq_nonneg _)
      · rfl)) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (hε i) (Real.exp_nonneg _)) (sq_nonneg _))

/-- `horosphericalMatrix` is positive definite when `β` is symmetric and positive on edges of `G`
and `ε` is component-pinned on `G`. -/
theorem posDef_horosphericalMatrix (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    (horosphericalMatrix G β ε t).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_horosphericalMatrix G hβsymm ε t) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_horosphericalMatrix_mulVec G hβsymm ε t v]
  have ht : ∀ i j, 0 ≤ if G.Adj i j then β i j * Real.exp (t i + t j) * (v i - v j) ^ 2 else 0 :=
    fun i j ↦ by split_ifs with h
                 · exact mul_nonneg (mul_nonneg (hβpos i j h).le (Real.exp_nonneg _)) (sq_nonneg _)
                 · rfl
  have hp : ∀ i, 0 ≤ ε i * Real.exp (t i) * (v i) ^ 2 := fun i ↦
    mul_nonneg (mul_nonneg (hε.1 i) (Real.exp_nonneg _)) (sq_nonneg _)
  have h1 : 0 ≤ ∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (v i - v j) ^ 2 else 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ht i j
  have h2 : 0 ≤ ∑ i, ε i * Real.exp (t i) * (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ hp i
  refine lt_of_le_of_ne (by linarith) fun hzero ↦ ?_
  have he0 : ∑ i, ∑ j, (if G.Adj i j then β i j * Real.exp (t i + t j) * (v i - v j) ^ 2 else 0) =
      0 := by linarith
  have hp0 : ∑ i, ε i * Real.exp (t i) * (v i) ^ 2 = 0 := by linarith
  have hconst : ∀ i j, G.Adj i j → v i = v j := fun i j hij ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ ht a b).mp he0 i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ ht i b).mp hi0 j (Finset.mem_univ j)
    rw [ite_eq_left hij] at hij0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left
      (mul_pos (hβpos i j hij) (Real.exp_pos _)).ne'))
  have hwalk : ∀ {a b : V}, G.Reachable a b → v a = v b := by
    intro a b ⟨p⟩
    induction p with | nil => rfl | cons hadj _ ih => exact (hconst _ _ hadj).trans ih
  obtain ⟨v0, hv0⟩ : ∃ v0, v v0 ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨r, hreach, hεr⟩ := hε.2 v0
  exact hv0 ((hwalk hreach).trans (sq_eq_zero_iff.mp ((mul_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hp a).mp hp0 r (Finset.mem_univ r))).resolve_left
      (mul_pos hεr (Real.exp_pos _)).ne')))

/-- Strict positivity of `(horosphericalMatrix G β ε t).det`. -/
theorem det_pos_horosphericalMatrix (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    0 < (horosphericalMatrix G β ε t).det :=
  (posDef_horosphericalMatrix G hβsymm hβpos hε t).det_pos

/-- Invertibility of `(horosphericalMatrix G β ε t).det`. -/
theorem isUnit_det_horosphericalMatrix (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβpos : ∀ i j, G.Adj i j → 0 < β i j)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    IsUnit (horosphericalMatrix G β ε t).det :=
  (det_pos_horosphericalMatrix G hβsymm hβpos hε t).ne'.isUnit

private lemma half_exp_mul_sub_sq (x y : ℝ) :
    (1 / 2 : ℝ) * (Real.exp (x + y) * ((Real.exp (-x) - 1) - (Real.exp (-y) - 1)) ^ 2) =
      Real.cosh (x - y) - 1 := by
  have h1 : Real.exp (x + y) * (Real.exp (-x) * Real.exp (-x)) = Real.exp (y - x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (x + y) * (Real.exp (-x) * Real.exp (-y)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp [show x + y + (-x + -y) = 0 by ring]
  have h3 : Real.exp (x + y) * (Real.exp (-y) * Real.exp (-y)) = Real.exp (x - y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, show -(x - y) = y - x by ring]
  linear_combination (1 / 2 : ℝ) * h1 - h2 + (1 / 2 : ℝ) * h3

/-- Hyperbolic identity evaluating `(1 / 2) * v ⬝ᵥ (horosphericalMatrix G β ε t *ᵥ v)` at
`v i = exp (-t i) - 1`. -/
theorem half_dotProduct_exp_neg_sub_one_horosphericalMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (ε t : V → ℝ) :
    (1 / 2 : ℝ) * dotProduct (fun i ↦ Real.exp (-t i) - 1)
        (horosphericalMatrix G β ε t *ᵥ fun i ↦ Real.exp (-t i) - 1) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then
          β i j * (Real.cosh (t i - t j) - 1) else 0) + ∑ i, ε i * (Real.cosh (t i) - 1) := by
  rw [dotProduct_horosphericalMatrix_mulVec G hβsymm ε t, mul_add]; congr 1
  · rw [← mul_assoc, mul_assoc (1 / 2 : ℝ), Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs; · rw [← half_exp_mul_sub_sq (t i) (t j)]; ring
      · ring)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have h0 := half_exp_mul_sub_sq (t i) 0
      simp only [add_zero, neg_zero, Real.exp_zero, sub_self, sub_zero] at h0; rw [← h0]; ring

/-- Diagonal congruence relating `horosphericalMatrix` to `schrodingerMatrix` at the Sabot–Tarrès
potential. -/
theorem horosphericalMatrix_eq_diag_mul_schrodinger (G : SimpleGraph V)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (ε t : V → ℝ) :
    horosphericalMatrix G β ε t = Matrix.diagonal (fun i ↦ Real.exp (t i)) *
      schrodingerMatrix G β (sabotTarresPotential G β ε t) *
      Matrix.diagonal (fun i ↦ Real.exp (t i)) := by
  classical
  ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, horosphericalMatrix_def,
    Matrix.add_apply]
  by_cases hij : i = j
  · subst hij; rw [unpinnedHorosphericalMatrix_apply_diag, pinningDiagMatrix_apply_diag,
      schrodingerMatrix_apply_diag, sabotTarresPotential_apply]
    have hmul : ∀ s : ℝ, Real.exp (t i) * (2 * ((1 / 2 : ℝ) * Real.exp (-t i) * s)) *
        Real.exp (t i) = s * Real.exp (t i) := fun s ↦ by
      rw [show Real.exp (t i) * (2 * ((1 / 2 : ℝ) * Real.exp (-t i) * s)) * Real.exp (t i) =
        (Real.exp (t i) * Real.exp (-t i)) * s * Real.exp (t i) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hmul, add_mul, Finset.sum_mul]
    exact congr_arg (· + _) (Finset.sum_congr rfl fun k _ ↦ by
      rw [ite_mul, zero_mul]; exact adj_ite_symm G fun _ ↦ by rw [hβsymm k i, Real.exp_add]; ring)
  · rw [unpinnedHorosphericalMatrix_apply_of_ne G β t hij,
      pinningDiagMatrix_apply_of_ne ε t hij, add_zero]
    by_cases h : G.Adj i j
    · rw [ite_eq_left h, schrodingerMatrix_apply_of_adj G β _ h, Real.exp_add]; ring
    · rw [ite_eq_right h, schrodingerMatrix_apply_of_not_adj G β _ hij h]; ring

/-- The Schrödinger operator at the Sabot–Tarrès potential maps `i ↦ exp (t i)` to `ε`. -/
theorem schrodingerMatrix_mulVec_exp (G : SimpleGraph V) (β : V → V → ℝ) (ε t : V → ℝ) :
    schrodingerMatrix G β (sabotTarresPotential G β ε t) *ᵥ (fun i ↦ Real.exp (t i)) = ε := by
  classical
  ext i; rw [schrodingerMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    sabotTarresPotential_apply]
  have h1 : ∀ s : ℝ, 2 * ((1 / 2 : ℝ) * Real.exp (-t i) * s) * Real.exp (t i) = s := fun s ↦ by
    rw [show 2 * ((1 / 2 : ℝ) * Real.exp (-t i) * s) * Real.exp (t i) =
      (Real.exp (-t i) * Real.exp (t i)) * s by ring, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  have h2 : (adjWeightMatrix G β *ᵥ fun j ↦ Real.exp (t j)) i =
      ∑ j, if G.Adj i j then β i j * Real.exp (t j) else 0 := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [adjWeightMatrix_apply]; split_ifs <;> ring
  rw [h1, h2, add_sub_cancel_left]

private lemma mulVec_inv_mulVec_of_posDef {H : Matrix V V ℝ} (hH : H.PosDef) (y : V → ℝ) :
    H *ᵥ (H⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- **M-matrix inverse nonnegativity.** If `H = schrodingerMatrix G β γ` is positive definite with
nonnegative edge weights `β`, then `H⁻¹` preserves the nonnegative orthant. -/
theorem inv_mulVec_nonneg_of_posDef_schrodinger (G : SimpleGraph V) {β : V → V → ℝ}
    (hβ : ∀ i j, G.Adj i j → 0 ≤ β i j) {γ : V → ℝ} (hH : (schrodingerMatrix G β γ).PosDef)
    {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) : ∀ i, 0 ≤ ((schrodingerMatrix G β γ)⁻¹ *ᵥ y) i := by
  classical
  set H := schrodingerMatrix G β γ; set x := H⁻¹ *ᵥ y
  let xp : V → ℝ := fun i ↦ max (x i) 0; let xm : V → ℝ := fun i ↦ max (-x i) 0
  have hx_eq : x = xp - xm := funext fun i ↦ by
    rcases le_total (x i) 0 with h | h <;> simp only [Pi.sub_apply, xp, xm]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have horth : ∀ i, xm i * xp i = 0 := fun i ↦ by
    rcases le_total (x i) 0 with h | h
    · simp [xp, xm, max_eq_right h]
    · simp [xp, xm, max_eq_right (neg_nonpos.mpr h)]
  have hcross : dotProduct xm (H *ᵥ xp) ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [show xm i * (H i i * xp i) = H i i * (xm i * xp i) by ring, horth i, mul_zero]
    · have hHij : H i j ≤ 0 := by
        by_cases hadj : G.Adj i j
        · rw [show H i j = -β i j from schrodingerMatrix_apply_of_adj G β γ hadj]
          exact neg_nonpos.mpr (hβ i j hadj)
        · rw [show H i j = 0 from schrodingerMatrix_apply_of_not_adj G β γ hij hadj]
      rw [show xm i * (H i j * xp j) = H i j * (xm i * xp j) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hHij (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have hxmy : 0 ≤ dotProduct xm y :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hy i)
  have hquad : dotProduct xm (H *ᵥ xm) ≤ 0 := by
    linarith [show dotProduct xm y = dotProduct xm (H *ᵥ xp) - dotProduct xm (H *ᵥ xm) by
      rw [← mulVec_inv_mulVec_of_posDef hH y, ← show H *ᵥ x = H *ᵥ (H⁻¹ *ᵥ y) from rfl,
        hx_eq, Matrix.mulVec_sub, dotProduct_sub]]
  have hxm0 : xm = 0 := by
    by_contra hne; linarith [show 0 < dotProduct xm (H *ᵥ xm) by
      simpa only [star_trivial] using hH.dotProduct_mulVec_pos hne]
  intro i; have hi : max (-x i) 0 = 0 := congr_fun hxm0 i; linarith [le_max_left (-x i) 0]

/-- **M-matrix inverse strict positivity.** If `H = schrodingerMatrix G β γ` is positive definite
with positive edge weights `β` and component-pinned `ε`, then every entry of `H⁻¹ *ᵥ ε` is strictly
positive. -/
theorem inv_mulVec_pos_of_posDef_schrodinger (G : SimpleGraph V) {β : V → V → ℝ}
    (hβ : ∀ i j, G.Adj i j → 0 < β i j) {γ : V → ℝ} (hH : (schrodingerMatrix G β γ).PosDef)
    {ε : V → ℝ} (hε : IsComponentPinned G ε) : ∀ i, 0 < ((schrodingerMatrix G β γ)⁻¹ *ᵥ ε) i := by
  classical
  set H := schrodingerMatrix G β γ; set x := H⁻¹ *ᵥ ε
  have hx_nn := inv_mulVec_nonneg_of_posDef_schrodinger G (fun i j h ↦ (hβ i j h).le) hH hε.1
  have hrow : ∀ i, 2 * γ i * x i = ε i + ∑ j, if G.Adj i j then β i j * x j else 0 := fun i ↦ by
    have hi : (H *ᵥ x) i = ε i := congr_fun (mulVec_inv_mulVec_of_posDef hH ε) i
    have hsub : (H *ᵥ x) i = 2 * γ i * x i - ∑ j, if G.Adj i j then β i j * x j else 0 := by
      change (schrodingerMatrix G β γ *ᵥ x) i = _
      rw [schrodingerMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]; congr 1
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [adjWeightMatrix_apply]; split_ifs <;> ring
    linarith
  have ht : ∀ a j, 0 ≤ if G.Adj a j then β a j * x j else 0 := fun a j ↦ by
    split_ifs with h
    · exact mul_nonneg (hβ a j h).le (hx_nn j)
    · rfl
  have hzero : ∀ {a : V}, x a = 0 → ε a = 0 ∧ ∀ b, G.Adj a b → x b = 0 := fun {a} ha ↦ by
    have hsn : 0 ≤ ∑ j, if G.Adj a j then β a j * x j else 0 := Finset.sum_nonneg fun j _ ↦ ht a j
    have heq := hrow a; rw [ha, mul_zero] at heq
    have hs0 : ∑ j, (if G.Adj a j then β a j * x j else 0) = 0 := by linarith [hε.1 a]
    refine ⟨by linarith [hε.1 a], fun b hab ↦ ?_⟩
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ht a j).mp hs0 b (Finset.mem_univ b)
    rw [ite_eq_left hab] at hb0; exact (mul_eq_zero.mp hb0).resolve_left (hβ a b hab).ne'
  have hwalk : ∀ {a b : V}, G.Reachable a b → x a = 0 → x b = 0 := by
    intro a b ⟨p⟩
    induction p with | nil => exact id | cons hadj _ ih => exact fun ha ↦ ih ((hzero ha).2 _ hadj)
  intro i; refine lt_of_le_of_ne (hx_nn i) fun h0 ↦ ?_
  obtain ⟨r, hreach, hεr⟩ := hε.2 i; exact hεr.ne' (hzero (hwalk hreach h0.symm)).1

end FiniteMatrices

end Matrices

/-! ### 3. Horospherical joint and marginal densities, and Gaussian `s`-integration -/

section Densities

variable {V : Type*} [Fintype V]

/-- `lintegral` of the Gaussian kernel `s ↦ exp (-(1 / 2) * s ⬝ᵥ (M *ᵥ s))` for any
positive-definite `M`, via `TauCeti.Probability.multivariateGaussian_eq_withDensity`. -/
theorem lintegral_exp_neg_half_quadForm_posDef [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosDef) :
    ∫⁻ s : V → ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ Fintype.card V / Real.sqrt M.det) := by
  set S : Matrix V V ℝ := M⁻¹; have hdetM : 0 < M.det := hM.det_pos
  have hprob : (_root_.ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ V) S)
      Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hM.inv 0,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have htrans : ∫⁻ s : V → ℝ, TauCeti.Probability.multivariateGaussianPDF
      (0 : EuclideanSpace ℝ V) S (WithLp.toLp 2 s) = 1 :=
    ((PiLp.volume_preserving_toLp V).lintegral_comp
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)).trans hprob
  set c : ℝ := (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ * Real.sqrt M.det
  have hc_pos : 0 < c := by positivity
  have hpi : (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ := by
    have h2pi : 0 ≤ 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pi, ← Real.rpow_neg h2pi]
    congr 1; ring
  have hdet : S.det ^ (-(1 : ℝ) / 2) = Real.sqrt M.det := by
    rw [show S.det = M.det⁻¹ by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'],
      Real.inv_rpow hdetM.le, ← Real.rpow_neg hdetM.le, Real.sqrt_eq_rpow]; congr 1; ring
  have hpdf : ∀ s : V → ℝ,
      TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ V) S (WithLp.toLp 2 s) =
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) :=
    fun s ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDFReal_def]; simp only [sub_zero]
      rw [Matrix.nonsing_inv_nonsing_inv M hdetM.ne'.isUnit, hpi, hdet,
        ← ENNReal.ofReal_mul hc_pos.le]; congr 1
      have hlin : (M.toEuclideanLin (WithLp.toLp 2 s)).ofLp = M *ᵥ s := by
        simpa only [Matrix.mulVecLin_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) M (WithLp.toLp 2 s)
      have hinner : ⟪WithLp.toLp 2 s, M.toEuclideanLin (WithLp.toLp 2 s)⟫ =
          dotProduct s (M *ᵥ s) := by
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show (M.toEuclideanLin (WithLp.toLp 2 s)) i = (M *ᵥ s) i from congr_fun hlin i,
            mul_comm]
      rw [hinner]; change c * Real.exp (-dotProduct s (M *ᵥ s) / 2) = _; congr 2; ring
  simp_rw [hpdf] at htrans; rw [lintegral_const_mul _ (by fun_prop)] at htrans
  have hce : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hdiv : ∫⁻ s : V → ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) =
      (ENNReal.ofReal c)⁻¹ := by
    rw [← ENNReal.mul_right_inj hce ENNReal.ofReal_ne_top,
      ENNReal.mul_inv_cancel hce ENNReal.ofReal_ne_top]; exact htrans
  rw [hdiv, ← ENNReal.ofReal_inv_of_pos hc_pos]; congr 1
  simp only [c, mul_inv, inv_inv, div_eq_mul_inv]

/-- Integrability of the Gaussian kernel `s ↦ exp (-(1 / 2) * s ⬝ᵥ (M *ᵥ s))`. -/
theorem integrable_exp_neg_half_quadForm_posDef {M : Matrix V V ℝ} (hM : M.PosDef) :
    Integrable (fun s : V → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) := by
  classical
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_apply j))))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; simp_rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
  rw [lintegral_exp_neg_half_quadForm_posDef hM]; exact ENNReal.ofReal_lt_top

/-- Bochner integral of the Gaussian kernel `s ↦ exp (-(1 / 2) * s ⬝ᵥ (M *ᵥ s))`. -/
theorem integral_exp_neg_half_quadForm_posDef [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosDef) :
    ∫ s : V → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s)) =
      Real.sqrt (2 * Real.pi) ^ Fintype.card V / Real.sqrt M.det := by
  have hlin := lintegral_exp_neg_half_quadForm_posDef hM
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_half_quadForm_posDef hM)
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hlin
  have := hM.det_pos
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (by positivity)).mp hlin

variable [DecidableEq V]

/-- Joint density of the `H^{2|2}` model in horospherical coordinates `(t, s)`. -/
noncomputable def horosphericalJointDensity (G : SimpleGraph V) (β : V → V → ℝ)
    (ε t s : V → ℝ) : ℝ :=
  ((2 * Real.pi) ^ Fintype.card V)⁻¹ * (∏ j, Real.exp (-t j)) * (horosphericalMatrix G β ε t).det *
    Real.exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, @ite _ (G.Adj i j) (Classical.propDecidable _)
        (β i j * (horosphericalPairAction t s i j - 1)) 0) -
      ∑ i, ε i * (horosphericalPinningAction (t i) (s i) - 1))

theorem horosphericalJointDensity_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : V → V → ℝ) (ε t s : V → ℝ) :
    horosphericalJointDensity G β ε t s = ((2 * Real.pi) ^ Fintype.card V)⁻¹ *
      (∏ j, Real.exp (-t j)) * (horosphericalMatrix G β ε t).det *
      Real.exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then
          β i j * (horosphericalPairAction t s i j - 1) else 0) -
        ∑ i, ε i * (horosphericalPinningAction (t i) (s i) - 1)) := by
  unfold horosphericalJointDensity; congr 4
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : G.Adj i j <;> simp [h]

/-- Marginal `t`-density of the `H^{2|2}` model obtained by integrating out `s`. -/
noncomputable def horosphericalMarginalDensity (G : SimpleGraph V) (β : V → V → ℝ)
    (ε t : V → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ * (∏ j, Real.exp (-t j)) *
    Real.sqrt (horosphericalMatrix G β ε t).det *
    Real.exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, @ite _ (G.Adj i j) (Classical.propDecidable _)
        (β i j * (Real.cosh (t i - t j) - 1)) 0) - ∑ i, ε i * (Real.cosh (t i) - 1))

theorem horosphericalMarginalDensity_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : V → V → ℝ) (ε t : V → ℝ) :
    horosphericalMarginalDensity G β ε t = (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ *
      (∏ j, Real.exp (-t j)) * Real.sqrt (horosphericalMatrix G β ε t).det *
      Real.exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then
          β i j * (Real.cosh (t i - t j) - 1) else 0) - ∑ i, ε i * (Real.cosh (t i) - 1)) := by
  unfold horosphericalMarginalDensity; congr 4
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : G.Adj i j <;> simp [h]

/-- Nonnegativity of `horosphericalJointDensity` when `β` is symmetric and `≥ 0` on edges and
`ε ≥ 0`. -/
theorem horosphericalJointDensity_nonneg (G : SimpleGraph V) {β : V → V → ℝ}
    (hβsymm : ∀ i j, β i j = β j i) (hβnn : ∀ i j, G.Adj i j → 0 ≤ β i j)
    {ε : V → ℝ} (hε : ∀ i, 0 ≤ ε i) (t s : V → ℝ) : 0 ≤ horosphericalJointDensity G β ε t s := by
  classical
  rw [horosphericalJointDensity_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _))
    (posSemidef_horosphericalMatrix G hβsymm hβnn hε t).det_nonneg) (Real.exp_nonneg _)

/-- Unconditional nonnegativity of `horosphericalMarginalDensity`. -/
theorem horosphericalMarginalDensity_nonneg (G : SimpleGraph V) (β : V → V → ℝ) (ε t : V → ℝ) :
    0 ≤ horosphericalMarginalDensity G β ε t := by
  classical
  rw [horosphericalMarginalDensity_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

/-- Continuity of `t ↦ horosphericalMatrix G β ε t`. -/
theorem continuous_horosphericalMatrix (G : SimpleGraph V) (β : V → V → ℝ) (ε : V → ℝ) :
    Continuous (fun t : V → ℝ ↦ horosphericalMatrix G β ε t) := by
  classical
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.add ?_ ?_
  · by_cases hij : i = j
    · subst hij; simp_rw [unpinnedHorosphericalMatrix_apply_diag]
      exact continuous_finsetSum _ fun k _ ↦ by
        by_cases h : G.Adj k i <;> simp only [h, ↓reduceIte] <;> fun_prop
    · simp_rw [unpinnedHorosphericalMatrix_apply_of_ne G β _ hij]
      by_cases h : G.Adj i j <;> simp only [h, ↓reduceIte] <;> fun_prop
  · by_cases hij : i = j
    · subst hij; simp_rw [pinningDiagMatrix_apply_diag]; fun_prop
    · simp_rw [pinningDiagMatrix_apply_of_ne ε _ hij]; fun_prop

/-- Joint continuity of `horosphericalJointDensity` in `(t, s)`. -/
theorem continuous_horosphericalJointDensity (G : SimpleGraph V) (β : V → V → ℝ) (ε : V → ℝ) :
    Continuous (fun p : (V → ℝ) × (V → ℝ) ↦ horosphericalJointDensity G β ε p.1 p.2) := by
  classical
  simp_rw [horosphericalJointDensity_apply]
  have hdet : Continuous fun p : (V → ℝ) × (V → ℝ) ↦ (horosphericalMatrix G β ε p.1).det :=
    continuous_id.matrix_det.comp ((continuous_horosphericalMatrix G β ε).comp continuous_fst)
  exact ((continuous_const.mul (continuous_finsetProd _ fun _ _ ↦ by fun_prop)).mul hdet).mul
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ by
        by_cases h : G.Adj i j
        · simp only [h, ↓reduceIte, horosphericalPairAction_apply]; fun_prop
        · simp only [h, ↓reduceIte]; exact continuous_const)).sub
      (continuous_finsetSum _ fun i _ ↦ by simp only [horosphericalPinningAction_apply]; fun_prop)))

/-- Continuity of `horosphericalMarginalDensity` in `t`. -/
theorem continuous_horosphericalMarginalDensity (G : SimpleGraph V) (β : V → V → ℝ) (ε : V → ℝ) :
    Continuous (fun t : V → ℝ ↦ horosphericalMarginalDensity G β ε t) := by
  classical
  simp_rw [horosphericalMarginalDensity_apply]
  have hdet : Continuous fun t : V → ℝ ↦ Real.sqrt (horosphericalMatrix G β ε t).det :=
    Real.continuous_sqrt.comp (continuous_id.matrix_det.comp (continuous_horosphericalMatrix G β ε))
  exact ((continuous_const.mul (continuous_finsetProd _ fun _ _ ↦ by fun_prop)).mul hdet).mul
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ by
        by_cases h : G.Adj i j <;> simp only [h, ↓reduceIte] <;> fun_prop)).sub
      (continuous_finsetSum _ fun _ _ ↦ by fun_prop)))

/-- Joint measurability of `horosphericalJointDensity`. -/
@[fun_prop]
theorem measurable_horosphericalJointDensity (G : SimpleGraph V) (β : V → V → ℝ) (ε : V → ℝ) :
    Measurable (fun p : (V → ℝ) × (V → ℝ) ↦ horosphericalJointDensity G β ε p.1 p.2) :=
  (continuous_horosphericalJointDensity G β ε).measurable

/-- Measurability of `horosphericalMarginalDensity`. -/
@[fun_prop]
theorem measurable_horosphericalMarginalDensity (G : SimpleGraph V) (β : V → V → ℝ) (ε : V → ℝ) :
    Measurable (fun t : V → ℝ ↦ horosphericalMarginalDensity G β ε t) :=
  (continuous_horosphericalMarginalDensity G β ε).measurable

/-- Conditional Gaussian factorization of `horosphericalJointDensity` in terms of
`horosphericalMarginalDensity` whenever `0 ≤ (horosphericalMatrix G β ε t).det`. -/
theorem horosphericalJointDensity_eq_marginal_mul_gaussian (G : SimpleGraph V)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i) (ε t s : V → ℝ)
    (hdet : 0 ≤ (horosphericalMatrix G β ε t).det) :
    horosphericalJointDensity G β ε t s = horosphericalMarginalDensity G β ε t *
      (Real.sqrt (horosphericalMatrix G β ε t).det / Real.sqrt (2 * Real.pi) ^ Fintype.card V) *
      Real.exp (-(1 / 2 : ℝ) * dotProduct s (horosphericalMatrix G β ε t *ᵥ s)) := by
  classical
  rw [horosphericalJointDensity_apply, horosphericalMarginalDensity_apply]
  have hpi : (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ *
      (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ = ((2 * Real.pi) ^ Fintype.card V)⁻¹ := by
    rw [← mul_inv, ← sq, ← pow_mul, mul_comm (Fintype.card V) 2, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hpair : ∑ i, ∑ j, (if G.Adj i j then β i j * (horosphericalPairAction t s i j - 1) else 0) =
      (∑ i, ∑ j, if G.Adj i j then β i j * (Real.cosh (t i - t j) - 1) else 0) + (1 / 2 : ℝ) *
        ∑ i, ∑ j, if G.Adj i j then β i j * Real.exp (t i + t j) * (s i - s j) ^ 2 else 0 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : G.Adj i j
    · simp only [h, ↓reduceIte, horosphericalPairAction_apply]; ring
    · simp [h]
  have hpin : ∑ i, ε i * (horosphericalPinningAction (t i) (s i) - 1) =
      (∑ i, ε i * (Real.cosh (t i) - 1)) + (1 / 2 : ℝ) * ∑ i, ε i * Real.exp (t i) * (s i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [horosphericalPinningAction_apply]; ring
  have hexp : Real.exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then
          β i j * (horosphericalPairAction t s i j - 1) else 0) -
        ∑ i, ε i * (horosphericalPinningAction (t i) (s i) - 1)) =
      Real.exp (-(1 / 2 : ℝ) * (∑ i, ∑ j, if G.Adj i j then
          β i j * (Real.cosh (t i - t j) - 1) else 0) - ∑ i, ε i * (Real.cosh (t i) - 1)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct s (horosphericalMatrix G β ε t *ᵥ s)) := by
    rw [← Real.exp_add, dotProduct_horosphericalMatrix_mulVec G hβsymm ε t s, hpair, hpin]
    congr 1; ring
  rw [hexp, ← hpi, div_eq_mul_inv]; conv_lhs => rw [← Real.mul_self_sqrt hdet]
  ring

/-- Integrating `horosphericalJointDensity` over `s : V → ℝ` yields `horosphericalMarginalDensity`
(`lintegral` form). -/
theorem lintegral_horosphericalJointDensity_eq_marginal (G : SimpleGraph V)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    ∫⁻ s : V → ℝ, ENNReal.ofReal (horosphericalJointDensity G β ε t s) =
      ENNReal.ofReal (horosphericalMarginalDensity G β ε t) := by
  have hM := posDef_horosphericalMatrix G hβsymm hβpos hε t; have hdet := hM.det_pos
  set a : ℝ := horosphericalMarginalDensity G β ε t *
    (Real.sqrt (horosphericalMatrix G β ε t).det / Real.sqrt (2 * Real.pi) ^ Fintype.card V)
  have ha_nn : 0 ≤ a := mul_nonneg (horosphericalMarginalDensity_nonneg G β ε t) (by positivity)
  simp_rw [show ∀ s : V → ℝ, ENNReal.ofReal (horosphericalJointDensity G β ε t s) =
    ENNReal.ofReal a * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
      dotProduct s (horosphericalMatrix G β ε t *ᵥ s))) from fun s ↦ by
    rw [horosphericalJointDensity_eq_marginal_mul_gaussian G hβsymm ε t s hdet.le,
      ENNReal.ofReal_mul ha_nn]]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_half_quadForm_posDef hM,
    ← ENNReal.ofReal_mul ha_nn]; congr 1
  have : Real.sqrt (2 * Real.pi) ^ Fintype.card V ≠ 0 := by positivity
  have : Real.sqrt (horosphericalMatrix G β ε t).det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  simp only [a]; field_simp

/-- Integrating `horosphericalJointDensity` over `s : V → ℝ` yields
`horosphericalMarginalDensity`. -/
theorem integral_horosphericalJointDensity_eq_marginal (G : SimpleGraph V)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) {ε : V → ℝ} (hε : IsComponentPinned G ε) (t : V → ℝ) :
    ∫ s : V → ℝ, horosphericalJointDensity G β ε t s = horosphericalMarginalDensity G β ε t := by
  have hM := posDef_horosphericalMatrix G hβsymm hβpos hε t
  have hint : Integrable (fun s : V → ℝ ↦ horosphericalJointDensity G β ε t s) := by
    rw [show (fun s : V → ℝ ↦ horosphericalJointDensity G β ε t s) = fun s ↦ _ *
        Real.exp (-(1 / 2 : ℝ) * dotProduct s (horosphericalMatrix G β ε t *ᵥ s)) from
      funext fun s ↦ horosphericalJointDensity_eq_marginal_mul_gaussian G hβsymm ε t s
        hM.det_pos.le]
    exact (integrable_exp_neg_half_quadForm_posDef hM).const_mul _
  have hnn : ∀ s, 0 ≤ horosphericalJointDensity G β ε t s :=
    fun s ↦ horosphericalJointDensity_nonneg G hβsymm (fun i j h ↦ (hβpos i j h).le) hε.1 t s
  have hlin := lintegral_horosphericalJointDensity_eq_marginal G hβsymm hβpos hε t
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (horosphericalMarginalDensity_nonneg G β ε t)).mp hlin

end Densities

/-! ### 4. One-dimensional inverse-Gaussian bridge lemmas -/

section InverseGaussianBridges

private theorem eqOn_inv_mul_sqrt_exp {c : ℝ} (hc : 0 < c) : Set.EqOn
    (fun u : ℝ ↦ c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u)))
    (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi) * Real.exp (-c)) *
      TauCeti.Probability.inverseGaussianPDFReal c (c ^ 2) u) (Set.Ioi 0) := fun u hu ↦ by
  have hu0 : 0 < u := hu; dsimp only
  rw [TauCeti.Probability.inverseGaussianPDFReal_of_pos hc (sq_pos_of_pos hc) hu0]
  have h1 : (Real.sqrt (2 * Real.pi) * (u * Real.sqrt u)) ^ 2 = 2 * Real.pi * u ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hu0.le]; ring
  rw [← h1, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_sq (by positivity),
    show -(c ^ 2 * (u - c) ^ 2) / (2 * c ^ 2 * u) = c + (-u / 2 - c ^ 2 / (2 * u)) by
      field_simp; ring, Real.exp_add]
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  calc c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u))
      = (Real.exp (-c) * Real.exp c) * (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
          (c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u))) := by
        rw [hexp, div_self hsqrt_ne, one_mul, one_mul]
    _ = _ := by ring

private theorem eqOn_inv_sqrt_exp {c : ℝ} (hc : 0 < c) : Set.EqOn
    (fun u : ℝ ↦ (Real.sqrt u)⁻¹ * Real.exp (-u / 2 - c ^ 2 / (2 * u)))
    (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi) * Real.exp (-c) / c) *
      (TauCeti.Probability.inverseGaussianPDFReal c (c ^ 2) u * u)) (Set.Ioi 0) := fun u hu ↦ by
  have hu0 : 0 < u := hu; have h := eqOn_inv_mul_sqrt_exp hc hu; dsimp only at h ⊢
  calc (Real.sqrt u)⁻¹ * Real.exp (-u / 2 - c ^ 2 / (2 * u))
      = (u / c) * (c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u))) := by
        have := hc.ne'; have := hu0.ne'; field_simp
    _ = _ := by rw [h]; ring

/-- One-dimensional inverse-Gaussian bridge:
`∫ u in Ioi 0, c / (u * √u) * exp (-u / 2 - c ^ 2 / (2 * u)) = √(2π) * exp (-c)`. -/
theorem integral_Ioi_inv_mul_sqrt_exp {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u)) =
      Real.sqrt (2 * Real.pi) * Real.exp (-c) := by
  have hIG :
      ∫ u in Set.Ioi (0 : ℝ), TauCeti.Probability.inverseGaussianPDFReal c (c ^ 2) u = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ TauCeti.Probability.inverseGaussianPDFReal_of_nonpos (not_lt.mp hx) c (c ^ 2))]
    exact TauCeti.Probability.integral_inverseGaussianPDFReal hc (sq_pos_of_pos hc)
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_inv_mul_sqrt_exp hc), integral_const_mul, hIG,
    mul_one]

/-- `lintegral` companion of `integral_Ioi_inv_mul_sqrt_exp`. -/
theorem lintegral_Ioi_inv_mul_sqrt_exp {c : ℝ} (hc : 0 < c) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u))) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * Real.exp (-c)) := by
  have hint : IntegrableOn
      (fun u : ℝ ↦ c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u))) (Set.Ioi 0) :=
    ((TauCeti.Probability.integrable_inverseGaussianPDFReal c (c ^ 2)).const_mul
      (Real.sqrt (2 * Real.pi) * Real.exp (-c))).integrableOn.congr_fun
      (fun u hu ↦ (eqOn_inv_mul_sqrt_exp hc hu).symm) measurableSet_Ioi
  have hnn : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ c / (u * Real.sqrt u) * Real.exp (-u / 2 - c ^ 2 / (2 * u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; have : 0 < u := hu; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_inv_mul_sqrt_exp hc]

/-- One-dimensional inverse-Gaussian first-moment bridge:
`∫ u in Ioi 0, (√u)⁻¹ * exp (-u / 2 - c ^ 2 / (2 * u)) = √(2π) * exp (-c)`. -/
theorem integral_Ioi_inv_sqrt_exp {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), (Real.sqrt u)⁻¹ * Real.exp (-u / 2 - c ^ 2 / (2 * u)) =
      Real.sqrt (2 * Real.pi) * Real.exp (-c) := by
  have hmean : ∫ u in Set.Ioi (0 : ℝ),
      TauCeti.Probability.inverseGaussianPDFReal c (c ^ 2) u * u = c := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have h := TauCeti.Probability.integral_id_inverseGaussianMeasure hc (sq_pos_of_pos hc)
      rw [TauCeti.Probability.integral_inverseGaussianMeasure_eq] at h
      simpa only [smul_eq_mul] using h
    · intro x hx
      rw [TauCeti.Probability.inverseGaussianPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_inv_sqrt_exp hc), integral_const_mul, hmean,
    div_mul_cancel₀ _ hc.ne']

/-- `lintegral` companion of `integral_Ioi_inv_sqrt_exp`. -/
theorem lintegral_Ioi_inv_sqrt_exp {c : ℝ} (hc : 0 < c) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.sqrt u)⁻¹ * Real.exp (-u / 2 - c ^ 2 / (2 * u))) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * Real.exp (-c)) := by
  have hint_id : Integrable (fun u : ℝ ↦
      TauCeti.Probability.inverseGaussianPDFReal c (c ^ 2) u * u) := by
    have hi : Integrable (id : ℝ → ℝ) (TauCeti.Probability.inverseGaussianMeasure c (c ^ 2)) :=
      memLp_one_iff_integrable.mp
        (by simpa using TauCeti.Probability.memLp_id_inverseGaussianMeasure c (c ^ 2) 1)
    simpa only [smul_eq_mul, id_eq] using
      (TauCeti.Probability.integrable_inverseGaussianMeasure_iff c (c ^ 2)).mp hi
  have hint : IntegrableOn
      (fun u : ℝ ↦ (Real.sqrt u)⁻¹ * Real.exp (-u / 2 - c ^ 2 / (2 * u))) (Set.Ioi 0) :=
    (hint_id.const_mul (Real.sqrt (2 * Real.pi) * Real.exp (-c) / c)).integrableOn.congr_fun
      (fun u hu ↦ (eqOn_inv_sqrt_exp hc hu).symm) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    integral_Ioi_inv_sqrt_exp hc]

end InverseGaussianBridges

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness: pinning vertex `0` makes `⊤ : SimpleGraph (Fin 2)` component-pinned. -/
theorem isComponentPinned_top_fin_two :
    IsComponentPinned (⊤ : SimpleGraph (Fin 2)) (fun i ↦ if i = 0 then (1 : ℝ) else 0) := by
  refine ⟨fun i ↦ by dsimp only; split_ifs <;> norm_num, fun v ↦ ⟨0, ?_, by norm_num⟩⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by decide)

/-- Negative witness: pinning only vertex `0` fails to pin `⊥ : SimpleGraph (Fin 2)`. -/
theorem not_isComponentPinned_bot_fin_two :
    ¬ IsComponentPinned (⊥ : SimpleGraph (Fin 2)) (fun i ↦ if i = 0 then (1 : ℝ) else 0) := by
  intro h; obtain ⟨r, ⟨p⟩, hrpos⟩ := h.2 1
  cases p with | nil => simp at hrpos | cons hadj _ => cases hadj

/-- Active witness: on `⊤ : SimpleGraph (Fin 2)` with constant edge weights `1` and single-vertex
pinning at `0`, `horosphericalMatrix` is positive definite at every field `t`. -/
theorem posDef_horosphericalMatrix_top_fin_two (t : Fin 2 → ℝ) :
    (horosphericalMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ))
      (fun i ↦ if i = 0 then (1 : ℝ) else 0) t).PosDef :=
  posDef_horosphericalMatrix ⊤ (fun _ _ ↦ rfl) (fun _ _ _ ↦ one_pos)
    isComponentPinned_top_fin_two t

/-- Sharpness witness: on `⊥ : SimpleGraph (Fin 2)` with single-vertex pinning at `0`,
`horosphericalMatrix` is not positive definite (the quadratic form vanishes on `e_1`). -/
theorem not_posDef_horosphericalMatrix_bot_fin_two (t : Fin 2 → ℝ) :
    ¬ (horosphericalMatrix (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ))
      (fun i ↦ if i = 0 then (1 : ℝ) else 0) t).PosDef := by
  intro hpd
  let v : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hv : v ≠ 0 := fun h ↦ by have := congr_fun h 1; simp [v] at this
  have hpos : 0 < dotProduct v (horosphericalMatrix (⊥ : SimpleGraph (Fin 2))
      (fun _ _ ↦ (1 : ℝ)) (fun i ↦ if i = 0 then (1 : ℝ) else 0) t *ᵥ v) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hv
  rw [dotProduct_horosphericalMatrix_mulVec ⊥ (fun _ _ ↦ rfl)] at hpos
  simp [v] at hpos

end Witnesses

end PaperLib.ProbabilityTheory
