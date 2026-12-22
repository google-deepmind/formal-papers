module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLargeDev
public import PaperLib.Probability.RandomMatrixUniversality.EdgeSmallCompl
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Edge Ensemble Interface and Deterministic Stability Tools

This module sets up the unified truncated block-sparse Wigner ensemble interface `EdgeEnsembleHyp`
(covering `A₀ + B + M₂`, every Lindeberg interpolation matrix, and the truncated Gaussian endpoint)
together with the deterministic analytic and algebraic tools needed for the edge local semicircle
law, fluctuation averaging, and upper-edge rigidity:
1. `blockVerts`, `edgePsi`, `edgeControl`, `zeroPair`, `EdgeEnsembleHyp`, and
   `edgeEnsembleHyp_smallComplCentered`.
2. Sharp semicircle imaginary-part and stability bounds across `[3/2, 3 N]`, operator-norm and
   real-part bounds on `blockResolvent B z`, and the weighted block-resolvent average estimate.
3. Dobrushin `ℓ^∞` contraction for generalized Wigner variance profiles `s_{ij}`.
4. Block Schur complement, complementary block minor identity, Ward identities, Lipschitz resolvent
   continuity, and Minkowski + Ward bounds for the conditional-mean matrix `M₂`.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ComplexConjugate ENNReal Matrix NNReal BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Block vertices, control parameters, entry deletion, and `EdgeEnsembleHyp` -/

/-- Vertices incident to any coordinate in `blockCoords T`. -/
def blockVerts {N : ℕ} (T : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  (blockCoords T).image Prod.fst ∪ (blockCoords T).image Prod.snd

/-- Definitional expansion of `blockVerts`. -/
theorem blockVerts_def {N : ℕ} (T : Finset (Fin N × Fin N)) :
    blockVerts T = (blockCoords T).image Prod.fst ∪ (blockCoords T).image Prod.snd := by rfl

/-- Vertices outside `blockVerts T` have no incident coordinates in `blockCoords T` (left). -/
theorem notMem_blockCoords_of_notMem_blockVerts {N : ℕ} {T : Finset (Fin N × Fin N)}
    {i j : Fin N} (hi : i ∉ blockVerts T) : (i, j) ∉ blockCoords T := fun hmem ↦
  hi (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩))

/-- Vertices outside `blockVerts T` have no incident coordinates in `blockCoords T` (right). -/
theorem notMem_blockCoords_of_notMem_blockVerts_right {N : ℕ} {T : Finset (Fin N × Fin N)}
    {i j : Fin N} (hj : j ∉ blockVerts T) : (i, j) ∉ blockCoords T := fun hmem ↦
  hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩))

/-- Vertices outside `blockVerts T` are isolated in `offAdj T` (`comp T i = {i}`). -/
theorem comp_eq_singleton_of_notMem_blockVerts {N : ℕ} {T : Finset (Fin N × Fin N)}
    {i : Fin N} (hi : i ∉ blockVerts T) : comp T i = {i} := by
  have hno_adj (j : Fin N) : ¬ offAdj T i j := by
    rw [offAdj_def]; rintro ⟨_, h1 | h2⟩
    · exact notMem_blockCoords_of_notMem_blockVerts hi (subset_blockCoords T h1)
    · exact notMem_blockCoords_of_notMem_blockVerts_right hi (subset_blockCoords T h2)
  ext j
  simp only [comp_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    twoStepAdj_def]
  refine ⟨fun hj ↦ ?_, fun h ↦ by subst h; exact Or.inl rfl⟩
  rcases hj with rfl | h1 | ⟨k, hik, _⟩
  · rfl
  · exact absurd h1 (hno_adj j)
  · exact absurd hik (hno_adj k)

/-- On a `GoodGraph`, `(blockVerts T).card ≤ 14 * N ^ (2/3 - min ε 1 / 8)`. -/
theorem card_blockVerts_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T) :
    ((blockVerts T).card : ℝ) ≤ 14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) := by
  have hG' := (goodGraph_def N ε T).mp hG
  have hcard : (blockVerts T).card ≤
      2 * (6 * (T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card +
        (T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card) := by
    have h1 := Finset.card_union_le ((blockCoords T).image Prod.fst)
      ((blockCoords T).image Prod.snd)
    have h2 : ((blockCoords T).image Prod.fst).card ≤ (blockCoords T).card := Finset.card_image_le
    have h3 : ((blockCoords T).image Prod.snd).card ≤ (blockCoords T).card := Finset.card_image_le
    have h4 := card_blockCoords_le_of_goodGraph hG
    rw [blockVerts_def]; omega
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hε0 : 0 < min ε 1 := lt_min hε zero_lt_one
  have hε1 : min ε 1 ≤ 1 := min_le_right ε 1
  have hdiag : (((T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ)) ≤
      (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) :=
    hG'.2.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hoff : (((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ)) ≤
      (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) := hG'.2.2.2.1
  have hcast : ((blockVerts T).card : ℝ) ≤
      2 * (6 * ((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) +
        ((T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ)) := by exact_mod_cast hcard
  linarith

/-- Standard local semicircle control parameter
`Ψ(N, z) = √(Im m_sc(z) / (N Im z)) + 1/(N Im z)`. -/
def edgePsi (N : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
    1 / ((N : ℝ) * z.im)

/-- Definitional expansion of `edgePsi`. -/
theorem edgePsi_def (N : ℕ) (z : ℂ) :
    edgePsi N z = Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
      1 / ((N : ℝ) * z.im) := by rfl

/-- `edgePsi N z` is nonnegative whenever `0 ≤ z.im`. -/
theorem edgePsi_nonneg (N : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ edgePsi N z := by
  rw [edgePsi_def]; positivity

/-- `edgePsi N z` is strictly positive for `0 < N` and `0 < z.im`. -/
theorem edgePsi_pos {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : 0 < edgePsi N z := by
  rw [edgePsi_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)

/-- Entrywise edge control parameter `Ψ(N, z) + N^{-1/3 - stage2Delta ε}`. -/
def edgeControl (N : ℕ) (ε : ℝ) (z : ℂ) : ℝ :=
  edgePsi N z + (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)

/-- Definitional expansion of `edgeControl`. -/
theorem edgeControl_def (N : ℕ) (ε : ℝ) (z : ℂ) :
    edgeControl N ε z = edgePsi N z + (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by rfl

/-- `edgeControl N ε z` is strictly positive for `0 < N` and `0 < z.im`. -/
theorem edgeControl_pos {N : ℕ} (hN : 0 < N) (ε : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < edgeControl N ε z := by
  rw [edgeControl_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact add_pos (edgePsi_pos hN hz) (Real.rpow_pos_of_pos hNpos _)

/-- Zero out both real coordinates `(i, j)` and `(j, i)` of a coordinate vector `g`. -/
def zeroPair {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) : Fin N × Fin N → ℝ :=
  Function.update (Function.update g (i, j) 0) (j, i) 0

/-- Definitional expansion of `zeroPair`. -/
theorem zeroPair_def {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    zeroPair g i j = Function.update (Function.update g (i, j) 0) (j, i) 0 := by rfl

/-- `zeroPair g i j` vanishes at `(i, j)`. -/
@[simp] theorem zeroPair_self {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    zeroPair g i j (i, j) = 0 := by
  rw [zeroPair_def]
  by_cases h : (i, j) = (j, i)
  · rw [h, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_self]

/-- `zeroPair g i j` vanishes at `(j, i)`. -/
@[simp] theorem zeroPair_swap {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    zeroPair g i j (j, i) = 0 := by
  rw [zeroPair_def, Function.update_self]

/-- `zeroPair g i j` agrees with `g` outside `{(i, j), (j, i)}`. -/
theorem zeroPair_apply_of_ne {N : ℕ} (g : Fin N × Fin N → ℝ) {i j : Fin N} {p : Fin N × Fin N}
    (h1 : p ≠ (i, j)) (h2 : p ≠ (j, i)) : zeroPair g i j p = g p := by
  rw [zeroPair_def, Function.update_of_ne h2, Function.update_of_ne h1]

/-- Entry evaluation of `hermOfCoord (zeroPair g i j)`. -/
theorem hermOfCoord_zeroPair_apply {N : ℕ} (g : Fin N × Fin N → ℝ) (i j a b : Fin N) :
    hermOfCoord (zeroPair g i j) a b =
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 0 else hermOfCoord g a b := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hermOfCoord_def]; split_ifs with h1 h2
      · simp [Complex.ext_iff]
      · subst h2; simp [Complex.ext_iff]
      · simp [Complex.ext_iff]
    · rw [hermOfCoord_def]; split_ifs with h1 h2
      · simp [Complex.ext_iff]
      · subst h2; simp [Complex.ext_iff]
      · simp [Complex.ext_iff]
  · push Not at h
    have h1 : (a, b) ≠ (i, j) := fun heq ↦ h.1 (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
    have h2 : (a, b) ≠ (j, i) := fun heq ↦ h.2 (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
    have h3 : (b, a) ≠ (i, j) := fun heq ↦ h.2 (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    have h4 : (b, a) ≠ (j, i) := fun heq ↦ h.1 (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    rw [hermOfCoord_def, hermOfCoord_def]
    split_ifs with hlt heq
    · simp [zeroPair_apply_of_ne g h1 h2, zeroPair_apply_of_ne g h3 h4]
    · subst heq; simp [zeroPair_apply_of_ne g h1 h2]
    · simp [zeroPair_apply_of_ne g h1 h2, zeroPair_apply_of_ne g h3 h4]

/-- Unified truncated block-sparse generalized Wigner ensemble hypothesis covering `A₀ + B + M₂`,
every Lindeberg interpolation matrix, and the truncated Gaussian endpoint. -/
structure EdgeEnsembleHyp (N : ℕ) (c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ) where
  /-- Matrix size is positive. -/
  hN : 0 < N
  /-- Lower variance flatness constant is positive. -/
  hc₁ : 0 < c₁
  /-- Lower flatness bound does not exceed upper flatness bound. -/
  hc₁₂ : c₁ ≤ c₂
  /-- Row-sum variance defect constant is nonnegative. -/
  hc₃ : 0 ≤ c₃
  /-- Excess moment exponent `ε > 0`. -/
  hε : 0 < ε
  /-- Positive constant for deterministic block-matrix bounds. -/
  hC_B : 0 < C_B
  /-- Positive constant for conditional mean-matrix bounds. -/
  hC_M : 0 < C_M
  /-- Positive constant for coordinate variance bounds. -/
  hC_v : 0 < C_v
  /-- Positive constant for coordinate fourth-moment bounds. -/
  hC_4 : 0 < C_4
  /-- Large-coordinate support graph `T`. -/
  T : Finset (Fin N × Fin N)
  /-- `T` satisfies the Stage 2 sparse-graph event `GoodGraph N ε T`. -/
  hT : GoodGraph N ε T
  /-- Target symmetric variance profile `s i j`. -/
  s : Fin N → Fin N → ℝ
  /-- Symmetry of `s`. -/
  hs_symm : ∀ i j, s i j = s j i
  /-- Nonnegativity of `s`. -/
  hs_nonneg : ∀ i j, 0 ≤ s i j
  /-- Upper bound `s i j ≤ c₂ / N`. -/
  hs_le : ∀ i j, s i j ≤ c₂ / N
  /-- Off-diagonal lower bound `c₁ / N ≤ s i j`. -/
  hs_ge : ∀ i j, i ≠ j → c₁ / N ≤ s i j
  /-- Row-sum defect `|∑ j, s i j - 1| ≤ c₃ / N`. -/
  hs_row : ∀ i, |∑ j, s i j - 1| ≤ c₃ / N
  /-- Deterministic block-diagonal large-entry matrix `B`. -/
  B : Matrix (Fin N) (Fin N) ℂ
  /-- `B` is Hermitian. -/
  hB_herm : B.IsHermitian
  /-- `B` is supported inside `blockCoords T`. -/
  hB_supp : ∀ i j, (i, j) ∉ blockCoords T → B i j = 0
  /-- Operator norm bound `‖B‖ ≤ C_B * N^{-stage1OffExp ε}`. -/
  hB_op : ‖B‖ ≤ C_B * (N : ℝ) ^ (-stage1OffExp ε)
  /-- Normalized Frobenius squared bound on `B`. -/
  hB_frob : (∑ i, ∑ j, ‖B i j‖ ^ 2) / (N : ℝ) ≤
    C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)
  /-- Normalized diagonal `ℓ¹` bound on `B`. -/
  hB_diag : (∑ i, ‖B i i‖) / (N : ℝ) ≤ C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)
  /-- Deterministic conditional-mean shift matrix `M₂`. -/
  M₂ : Matrix (Fin N) (Fin N) ℂ
  /-- `M₂` is Hermitian. -/
  hM₂_herm : M₂.IsHermitian
  /-- `M₂` vanishes on `blockCoords T`. -/
  hM₂_supp : ∀ i j, (i, j) ∈ blockCoords T → M₂ i j = 0
  /-- Diagonal entry bound on `M₂`. -/
  hM₂_diag : ∀ i, ‖M₂ i i‖ ≤ C_M / N
  /-- Off-diagonal row-`ℓ²` bound on `M₂`. -/
  hM₂_row : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖M₂ i j‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2
  /-- Operator norm bound on `M₂`. -/
  hM₂_op : ‖M₂‖ ≤ C_M / Real.sqrt N
  /-- Independent real-coordinate probability measures `ν p`. -/
  ν : Fin N × Fin N → Measure ℝ
  /-- Each `ν p` is a probability measure. -/
  hν_prob : ∀ p, IsProbabilityMeasure (ν p)
  /-- Exact centering `∫ x, x ∂(ν p) = 0`. -/
  hν_zero : ∀ p, ∫ x, x ∂(ν p) = 0
  /-- Coordinates in `blockCoords T` vanish almost surely. -/
  hν_block : ∀ p ∈ blockCoords T, ∀ᵐ x ∂(ν p), x = 0
  /-- Coordinates outside `blockCoords T` satisfy the Stage 2 support cutoff. -/
  hν_bdd : ∀ p ∉ blockCoords T, ∀ᵐ x ∂(ν p), |x| ≤ 2 * stage2Cutoff N ε p
  /-- Second-moment upper bound `∫ x^2 ∂(ν p) ≤ C_v / N`. -/
  hν_var : ∀ p, ∫ x, x ^ 2 ∂(ν p) ≤ C_v / N
  /-- Fourth-moment upper bound `∫ x^4 ∂(ν p) ≤ C_4 / N^2`. -/
  hν_fourth : ∀ p, ∫ x, x ^ 4 ∂(ν p) ≤ C_4 / (N : ℝ) ^ 2
  /-- Off-diagonal variance matching against `s p.1 p.2 / 2`. -/
  hν_match : ∀ p ∉ blockCoords T, p.1 ≠ p.2 →
    |∫ x, x ^ 2 ∂(ν p) - s p.1 p.2 / 2| ≤ C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)

namespace EdgeEnsembleHyp

variable {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}

/-- Random Hermitian matrix `H(g) = hermOfCoord g + (B + M₂)`. -/
def mat (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  hermOfCoord g + (E.B + E.M₂)

/-- Definitional expansion of `EdgeEnsembleHyp.mat`. -/
@[simp] theorem mat_def (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) :
    E.mat g = hermOfCoord g + (E.B + E.M₂) := by rfl

/-- `E.mat g` is Hermitian for every coordinate configuration `g`. -/
theorem isHermitian_mat (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (g : Fin N × Fin N → ℝ) : (E.mat g).IsHermitian :=
  (isHermitian_hermOfCoord g).add (E.hB_herm.add E.hM₂_herm)

/-- Resolvent `G(g, z) = (E.mat g - z • 1)⁻¹`. -/
def res (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (E.mat g - z • 1)⁻¹

/-- Definitional expansion of `EdgeEnsembleHyp.res`. -/
@[simp] theorem res_def (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (z : ℂ) : E.res g z = (E.mat g - z • 1)⁻¹ := by rfl

/-- Entry-deleted Hermitian matrix `H^{(ij)}(g) = hermOfCoord (zeroPair g i j) + (B + M₂)`. -/
def entryDelMat (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  E.mat (zeroPair g i j)

/-- Definitional expansion of `EdgeEnsembleHyp.entryDelMat`. -/
@[simp] theorem entryDelMat_def (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (g : Fin N × Fin N → ℝ) (i j : Fin N) : E.entryDelMat g i j = E.mat (zeroPair g i j) := by rfl

/-- `E.entryDelMat g i j` is Hermitian. -/
theorem isHermitian_entryDelMat (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (g : Fin N × Fin N → ℝ) (i j : Fin N) : (E.entryDelMat g i j).IsHermitian :=
  E.isHermitian_mat (zeroPair g i j)

/-- Entry-deleted resolvent `G^{(ij)}(g, z) = (E.entryDelMat g i j - z • 1)⁻¹`. -/
def entryDelRes (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (i j : Fin N) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  E.res (zeroPair g i j) z

/-- Definitional expansion of `EdgeEnsembleHyp.entryDelRes`. -/
@[simp] theorem entryDelRes_def (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (g : Fin N × Fin N → ℝ) (i j : Fin N) (z : ℂ) :
    E.entryDelRes g i j z = E.res (zeroPair g i j) z := by rfl

/-- Product probability measure `Measure.pi E.ν` on real coordinate configurations. -/
def piMeas (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi E.ν

/-- Definitional expansion of `EdgeEnsembleHyp.piMeas`. -/
@[simp] theorem piMeas_def (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) :
    E.piMeas = Measure.pi E.ν := by rfl

/-- `E.piMeas` is a probability measure. -/
theorem isProbabilityMeasure_piMeas (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) :
    IsProbabilityMeasure E.piMeas := by
  have hsf : ∀ p, SigmaFinite (E.ν p) := fun p ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(E.hν_prob p).measure_univ]; exact ENNReal.one_lt_top⟩
  constructor
  rw [piMeas_def, show (Set.univ : Set (Fin N × Fin N → ℝ)) = Set.univ.pi fun _ ↦ Set.univ by
    ext; simp, @Measure.pi_pi _ _ _ _ _ hsf]
  simp [fun p ↦ (E.hν_prob p).measure_univ]

/-- `E.B` vanishes outside `twoStepAdj E.T`. -/
theorem b_eq_zero_of_not_twoStepAdj (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {i j : Fin N} (hnot : ¬ twoStepAdj E.T i j) : E.B i j = 0 :=
  E.hB_supp i j fun hmem ↦ hnot (twoStepAdj_of_mem_blockCoords hmem)

/-- `E.B` vanishes on row `i` whenever `i ∉ blockVerts E.T`. -/
theorem b_eq_zero_of_notMem_blockVerts (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {i j : Fin N} (hi : i ∉ blockVerts E.T) : E.B i j = 0 :=
  E.hB_supp i j (notMem_blockCoords_of_notMem_blockVerts hi)

/-- `E.B` vanishes on column `i` whenever `i ∉ blockVerts E.T`. -/
theorem b_eq_zero_of_notMem_blockVerts_right (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {i j : Fin N} (hj : j ∉ blockVerts E.T) : E.B i j = 0 :=
  E.hB_supp i j (notMem_blockCoords_of_notMem_blockVerts_right hj)

/-- Block-diagonal perturbation `B_tot(g)` absorbing any `g` entries inside `blockVerts E.T`
blocks `comp E.T i`. -/
def blockTotal (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  E.B + Matrix.of fun i j ↦
    if i ∈ blockVerts E.T ∧ j ∈ blockVerts E.T ∧ twoStepAdj E.T i j then hermOfCoord g i j else 0

/-- Definitional expansion of `EdgeEnsembleHyp.blockTotal`. -/
theorem blockTotal_def (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (i j : Fin N) :
    E.blockTotal g i j = E.B i j +
      if i ∈ blockVerts E.T ∧ j ∈ blockVerts E.T ∧ twoStepAdj E.T i j then hermOfCoord g i j
      else 0 := by rfl

/-- `E.blockTotal g` is Hermitian. -/
theorem isHermitian_blockTotal (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (g : Fin N × Fin N → ℝ) : (E.blockTotal g).IsHermitian := by
  have heq := equivalence_twoStepAdj_of_goodGraph E.hT
  refine E.hB_herm.add ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h1 : j ∈ blockVerts E.T ∧ i ∈ blockVerts E.T ∧ twoStepAdj E.T j i
  · have h2 : i ∈ blockVerts E.T ∧ j ∈ blockVerts E.T ∧ twoStepAdj E.T i j :=
      ⟨h1.2.1, h1.1, heq.symm h1.2.2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
    have hh := congrFun (congrFun (isHermitian_hermOfCoord g) i) j
    simpa [Matrix.conjTranspose_apply] using hh
  · have h2 : ¬ (i ∈ blockVerts E.T ∧ j ∈ blockVerts E.T ∧ twoStepAdj E.T i j) :=
      fun h ↦ h1 ⟨h.2.1, h.1, heq.symm h.2.2⟩
    rw [ite_eq_right h1, ite_eq_right h2, star_zero]

/-- `E.blockTotal g` vanishes outside `twoStepAdj E.T`. -/
theorem blockTotal_eq_zero_of_not_twoStepAdj (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (g : Fin N × Fin N → ℝ) {i j : Fin N} (hnot : ¬ twoStepAdj E.T i j) :
    E.blockTotal g i j = 0 := by
  rw [blockTotal_def, E.b_eq_zero_of_not_twoStepAdj hnot,
    ite_eq_right (fun h ↦ hnot h.2.2), add_zero]

/-- `E.blockTotal g` vanishes on row `i` whenever `i ∉ blockVerts E.T`. -/
theorem blockTotal_eq_zero_of_notMem_blockVerts (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (g : Fin N × Fin N → ℝ) {i j : Fin N} (hi : i ∉ blockVerts E.T) :
    E.blockTotal g i j = 0 := by
  rw [blockTotal_def, E.b_eq_zero_of_notMem_blockVerts hi,
    ite_eq_right (fun h ↦ hi h.1), add_zero]

end EdgeEnsembleHyp

/-- Instantiate `EdgeEnsembleHyp` for the centered Stage 2 small-complement ensemble
`smallComplCenteredCoord` together with `B = hermOfCoord gB` and `M₂ = smallComplMeanMatrix` on
any good `(T, gB)` pair. -/
def edgeEnsembleHypSmallComplCentered {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hsym : IsComplexHermitianEnsemble H P)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T)
    {gB : Fin N × Fin N → ℝ} (hBN : GoodBlockNorms N ε T gB)
    (hB0 : ∀ p ∉ blockCoords T, gB p = 0) :
    EdgeEnsembleHyp N c₁ c₂ c₃ ε 20 (16384 * (M + 1) ^ 2)
      (7000 * (M + 1) ^ 2) (1024 * (M + 1)) := by
  have hW' := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hsym' := (isComplexHermitianEnsemble_def H P).mp hsym
  have hprob : ∀ p, IsProbabilityMeasure (coordLawStage1 ε P H p) :=
    isProbabilityMeasure_coordLawStage1 ε hW
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ : ∀ p, 0 ≤ stage2Cutoff N ε p := fun p ↦ by
    rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  have hbr_eq : blockRestrict T gB = gB := by
    funext p; rw [blockRestrict_def]; split_ifs with hp
    · rfl
    · exact (hB0 p hp).symm
  have hbm_eq : blockMatrix T gB = hermOfCoord gB := by rw [blockMatrix_def, hbr_eq]
  have hBN' := (goodBlockNorms_def N ε T gB).mp hBN
  have hM1 : 1 ≤ M + 1 := by linarith
  have hMsq : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
  refine
    { hN := hN, hc₁ := hW'.1, hc₁₂ := hW'.2.1, hc₃ := hW'.2.2.1, hε := hε,
      hC_B := by norm_num, hC_M := by positivity, hC_v := by positivity, hC_4 := by positivity,
      T := T, hT := hG,
      s := fun i j ↦ ∫ ω, ‖H ω i j‖ ^ 2 ∂P,
      hs_symm := fun i j ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only
        have h := congrFun (congrFun (hW'.2.2.2.1 ω) i) j
        simp only [Matrix.conjTranspose_apply] at h; rw [← h, norm_star]),
      hs_nonneg := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
      hs_le := hW'.2.2.2.2.2.2.2.2.2.2,
      hs_ge := hW'.2.2.2.2.2.2.2.2.2.1,
      hs_row := hW'.2.2.2.2.2.2.2.2.1,
      B := hermOfCoord gB,
      hB_herm := isHermitian_hermOfCoord gB,
      hB_supp := fun i j hij ↦ by
        have hji : (j, i) ∉ blockCoords T := fun h ↦ hij (blockCoords_symm hG h)
        rw [hermOfCoord_def]; split_ifs with h1 h2
        · simp [hB0 _ hij, hB0 _ hji, Complex.ext_iff]
        · subst h2; simp [hB0 _ hij, Complex.ext_iff]
        · simp [hB0 _ hij, hB0 _ hji, Complex.ext_iff],
      hB_op := by
        rw [← hbm_eq]
        exact (l2_opNorm_blockMatrix_le hN hε hG fun p ↦ by simpa [hbr_eq] using hBN'.1 p).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hNpos.le _)),
      hB_frob := by rw [← hbm_eq]; exact hBN'.2.1,
      hB_diag := by
        rw [← hbm_eq]
        exact hBN'.2.2.trans
          (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hNpos.le _)),
      M₂ := smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T,
      hM₂_herm := isHermitian_smallComplMeanMatrix _ _ T,
      hM₂_supp := fun i j hij ↦ by
        have hji : (j, i) ∈ blockCoords T := blockCoords_symm hG hij
        rw [smallComplMeanMatrix_def, hermOfCoord_def]; split_ifs with h1 h2
        · simp [smallComplMeanCoord_def, hij, hji, Complex.ext_iff]
        · subst h2; simp [smallComplMeanCoord_def, hij, Complex.ext_iff]
        · simp [smallComplMeanCoord_def, hij, hji, Complex.ext_iff],
      hM₂_diag := fun i ↦ by
        have h1 := norm_smallComplMeanMatrix_apply_le hN hε hM hW hmem hmom hNlarge T i i
        simp only [↓reduceIte, Real.rpow_neg_one] at h1
        rw [div_eq_mul_inv]
        exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hNpos.le)),
      hM₂_row := fun i ↦ by
        have h1 := sum_offDiag_norm_sq_smallComplMeanMatrix_le hN hε hM hW hmem hmom hNlarge T i
        rwa [show (N : ℝ) ^ (-(2 : ℝ)) = ((N : ℝ) ^ 2)⁻¹ by
          rw [Real.rpow_neg hNpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          ← div_eq_mul_inv] at h1,
      hM₂_op := by
        have h1 := l2_opNorm_smallComplMeanMatrix_le hN hε hM hW hmem hmom hNlarge T
        rw [show (N : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt N)⁻¹ by
          rw [neg_div, Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow], ← div_eq_mul_inv] at h1
        exact h1.trans (div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)),
      ν := smallComplCenteredCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T,
      hν_prob := fun p ↦ @isProbabilityMeasure_smallComplCenteredCoord N _ hprob _ T p,
      hν_zero := fun p ↦ @integral_smallComplCenteredCoord_eq_zero N _ hprob _ hτ T p,
      hν_block := fun p hp ↦
        (@ae_smallComplCenteredCoord_props N _ hprob _ hτ T p).mono fun _ h ↦ h.1 hp,
      hν_bdd := fun p hp ↦
        (@ae_smallComplCenteredCoord_props N _ hprob _ hτ T p).mono fun _ h ↦ h.2 hp,
      hν_var := fun p ↦ by
        have h1 := integral_sq_smallComplCenteredCoord_le hN hε hM hW hmem hmom hNlarge T p
        rw [Real.rpow_neg_one, ← div_eq_mul_inv] at h1
        exact h1.trans (div_le_div_of_nonneg_right (by nlinarith) hNpos.le),
      hν_fourth := fun p ↦ by
        have h1 := (integral_fourth_smallComplCenteredCoord_le hN hε hM hW hmem hmom hNlarge T p).2
        rwa [show (N : ℝ) ^ (-(2 : ℝ)) = ((N : ℝ) ^ 2)⁻¹ by
          rw [Real.rpow_neg hNpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          ← div_eq_mul_inv] at h1,
      hν_match := fun p hpB hpne ↦ by
        have h1 := abs_integral_sq_smallComplCenteredCoord_sub_orig_le hN hε hM hW hmem hmom
          hNlarge T hpB hpne
        have hvar_eq : ∫ ω, gueHCoord (H ω) p ^ 2 ∂P = (∫ ω, ‖H ω p.1 p.2‖ ^ 2 ∂P) / 2 := by
          rcases p with ⟨i, j⟩
          dsimp only at hpne ⊢
          have hint_sq (a b : Fin N) : Integrable (fun ω ↦ (H ω a b).re ^ 2) P ∧
              Integrable (fun ω ↦ (H ω a b).im ^ 2) P :=
            ⟨(Complex.reCLM.comp_memLp' (hW'.2.2.2.2.2.2.1 a b)).integrable_sq,
             (Complex.imCLM.comp_memLp' (hW'.2.2.2.2.2.2.1 a b)).integrable_sq⟩
          have hnorm_split (a b : Fin N) :
              ∫ ω, ‖H ω a b‖ ^ 2 ∂P = (∫ ω, (H ω a b).re ^ 2 ∂P) + ∫ ω, (H ω a b).im ^ 2 ∂P := by
            rw [← integral_add (hint_sq a b).1 (hint_sq a b).2]
            exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
              dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq])
          rcases lt_or_gt_of_ne hpne with hlt | hgt
          · have hre : (fun ω ↦ gueHCoord (H ω) (i, j) ^ 2) = fun ω ↦ (H ω i j).re ^ 2 :=
              funext fun ω ↦ by simp [gueHCoord_def, hlt.le]
            rw [hre, hnorm_split i j, (hsym' i j hlt).2]; ring
          · have him : (fun ω ↦ gueHCoord (H ω) (i, j) ^ 2) = fun ω ↦ (H ω j i).im ^ 2 :=
              funext fun ω ↦ by simp [gueHCoord_def, not_le.mpr hgt]
            have hsym_n : ∫ ω, ‖H ω i j‖ ^ 2 ∂P = ∫ ω, ‖H ω j i‖ ^ 2 ∂P :=
              integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
                dsimp only
                have h := congrFun (congrFun (hW'.2.2.2.1 ω) i) j
                simp only [Matrix.conjTranspose_apply] at h; rw [← h, norm_star])
            rw [him, hsym_n, hnorm_split j i, (hsym' j i hgt).2]; ring
        rwa [← hvar_eq] }

section SmallComplAccessors
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
  {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
  (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hsym : IsComplexHermitianEnsemble H P)
  (hmem : ∀ i j : Fin N,
    MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
  (hmom : ∀ i j : Fin N, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
  (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
  {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T)
  {gB : Fin N × Fin N → ℝ} (hBN : GoodBlockNorms N ε T gB)
  (hB0 : ∀ p ∉ blockCoords T, gB p = 0)
/-- Variance profile field of `edgeEnsembleHypSmallComplCentered`. -/
theorem edgeEnsembleHypSmallComplCentered_s :
    (edgeEnsembleHypSmallComplCentered hN hε hM hW hsym hmem hmom hNlarge hG hBN hB0).s =
      fun i j ↦ ∫ ω, ‖H ω i j‖ ^ 2 ∂P := (rfl)

/-- Block matrix field of `edgeEnsembleHypSmallComplCentered`. -/
theorem edgeEnsembleHypSmallComplCentered_B :
    (edgeEnsembleHypSmallComplCentered hN hε hM hW hsym hmem hmom hNlarge hG hBN hB0).B =
      hermOfCoord gB := (rfl)

/-- Mean shift field of `edgeEnsembleHypSmallComplCentered`. -/
theorem edgeEnsembleHypSmallComplCentered_M₂ :
    (edgeEnsembleHypSmallComplCentered hN hε hM hW hsym hmem hmom hNlarge hG hBN hB0).M₂ =
      smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T := (rfl)

/-- Coordinate measure field of `edgeEnsembleHypSmallComplCentered`. -/
theorem edgeEnsembleHypSmallComplCentered_ν :
    (edgeEnsembleHypSmallComplCentered hN hε hM hW hsym hmem hmom hNlarge hG hBN hB0).ν =
      smallComplCenteredCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T := (rfl)
end SmallComplAccessors

/-! ### Section 2: Semicircle estimates, weighted `M_B` average, Dobrushin, and block Schur -/

/-- Exact semicircle imaginary-part bound outside `[−2, 2]`: for `2 < z.re` and `0 < z.im`,
`(m_sc(z)).im ≤ z.im / √(z.re ^ 2 - 4)`. -/
theorem im_resolventTransform_semicircleReal_le_div_sqrt_sq_sub {z : ℂ} (hre : 2 < z.re)
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / Real.sqrt (z.re ^ 2 - 4) := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq : m * m + z * m + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h; simpa [m, sq] using h
  have hnorm : ‖m‖ < 1 := edge_norm_resolventTransform_semicircleReal_lt_one hz
  have him_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hre_q : m.re ^ 2 - m.im ^ 2 + z.re * m.re - z.im * m.im + 1 = 0 := by
    have h := congrArg Complex.re hq
    simp only [add_re, mul_re, one_re, zero_re] at h; linarith
  have him_q : m.im * (z.re + 2 * m.re) = z.im * (-m.re) := by
    have h := congrArg Complex.im hq
    simp only [add_im, mul_im, one_im, zero_im] at h; linarith
  have hden_pos : 0 < z.re + 2 * m.re := by
    have h1 : |m.re| ≤ ‖m‖ := Complex.abs_re_le_norm m
    linarith [(abs_le.mp (h1.trans hnorm.le)).1]
  have hsq : z.re ^ 2 - 4 ≤ (z.re + 2 * m.re) ^ 2 := by
    have h1 : (z.re + 2 * m.re) ^ 2 = (z.re ^ 2 - 4) + 4 * (m.im ^ 2 + z.im * m.im) := by
      nlinarith
    nlinarith [sq_nonneg m.im, mul_pos hz him_pos]
  have hsqrt_le : Real.sqrt (z.re ^ 2 - 4) ≤ z.re + 2 * m.re := by
    rw [← Real.sqrt_sq hden_pos.le]; exact Real.sqrt_le_sqrt hsq
  have hsqrt_pos : 0 < Real.sqrt (z.re ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
  have hmre_le : -m.re ≤ 1 := by
    have h1 : |m.re| ≤ ‖m‖ := Complex.abs_re_le_norm m
    linarith [(abs_le.mp (h1.trans hnorm.le)).1]
  rw [le_div_iff₀ hsqrt_pos]
  calc m.im * Real.sqrt (z.re ^ 2 - 4) ≤ m.im * (z.re + 2 * m.re) :=
        mul_le_mul_of_nonneg_left hsqrt_le him_pos.le
    _ = z.im * (-m.re) := him_q
    _ ≤ z.im * 1 := mul_le_mul_of_nonneg_left hmre_le hz.le
    _ = z.im := mul_one _

/-- Edge imaginary-part bound outside `[−2, 2]`: for `2 < z.re` and `0 < z.im`,
`(m_sc(z)).im ≤ z.im / (2 * √(z.re - 2))`. -/
theorem im_resTrans_scReal_le_div_sqrt {z : ℂ} (hre : 2 < z.re)
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / (2 * Real.sqrt (z.re - 2)) := by
  refine (im_resolventTransform_semicircleReal_le_div_sqrt_sq_sub hre hz).trans ?_
  refine div_le_div_of_nonneg_left hz.le (by positivity) ?_
  rw [show 2 * Real.sqrt (z.re - 2) = Real.sqrt (4 * (z.re - 2)) by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Square-root upper bound `(m_sc(z)).im ≤ √‖z - 2‖` for `0 < z.im`. -/
theorem im_resolventTransform_semicircleReal_le_sqrt {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ Real.sqrt ‖z - 2‖ := by
  have h1 := norm_resolventTransform_add_one_le_sqrt hz
  have h2 : (resolventTransform (semicircleReal 0 1) z).im =
      (resolventTransform (semicircleReal 0 1) z + 1).im := by simp
  rw [h2]
  exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h1

/-- Lower bound `1 / (‖z‖ + 1) ≤ ‖m_sc(z)‖` for `0 < z.im`. -/
theorem norm_resTrans_scReal_ge {z : ℂ} (hz : 0 < z.im) :
    1 / (‖z‖ + 1) ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq : m * (z + m) = -1 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, one_mul] at h
    linear_combination h
  have h1 : (1 : ℝ) = ‖m‖ * ‖z + m‖ := by rw [← norm_mul, hq, norm_neg, norm_one]
  have h2 : ‖z + m‖ ≤ ‖z‖ + 1 :=
    (norm_add_le z m).trans (add_le_add_right
      (edge_norm_resolventTransform_semicircleReal_lt_one hz).le _)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg m]

/-- Upper bound `‖m_sc(z)‖ ≤ 1 / (z.re - 1)` for `1 < z.re` and `0 < z.im`. -/
theorem norm_resolventTransform_semicircleReal_le_inv_re_sub {z : ℂ} (hre : 1 < z.re)
    (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / (z.re - 1) := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq : m * (z + m) = -1 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, one_mul] at h
    linear_combination h
  have h1 : (1 : ℝ) = ‖m‖ * ‖z + m‖ := by rw [← norm_mul, hq, norm_neg, norm_one]
  have h2 : z.re - 1 ≤ ‖z + m‖ := by
    have hm1 : |m.re| ≤ 1 := (Complex.abs_re_le_norm m).trans
      (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
    have hre_ge : z.re - 1 ≤ (z + m).re := by simp; linarith [(abs_le.mp hm1).1]
    exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg m]

/-- Stability denominator lower bound `√‖z - 2‖ ≤ ‖semicircleStabilityDenom 0 1 z‖` for
`1 ≤ z.re` and `0 < z.im`. -/
theorem norm_semicircleStabilityDenom_ge_sqrt {z : ℂ} (hre : 1 ≤ z.re) (hz : 0 < z.im) :
    Real.sqrt ‖z - 2‖ ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  rw [norm_semicircleStabilityDenom (a := 0) (v := 1) hz]
  simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, mul_one]
  have hfac : z ^ 2 - 4 = (z - 2) * (z + 2) := by ring
  rw [hfac, norm_mul]
  refine Real.sqrt_le_sqrt ?_
  have hz2 : (1 : ℝ) ≤ ‖z + 2‖ := by
    have : (1 : ℝ) ≤ (z + 2).re := by simp; linarith
    exact this.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  nlinarith [norm_nonneg (z - 2)]

private lemma abs_eig_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (k : n) : |hB.eigenvalues k| ≤ ‖B‖ := by
  have hv := hB.mulVec_eigenvectorBasis k
  have h1 := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B).le_opNorm (hB.eigenvectorBasis k)
  rw [Matrix.l2_opNorm_toEuclideanCLM, hB.eigenvectorBasis.orthonormal.1 k, mul_one] at h1
  have h2 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B (hB.eigenvectorBasis k)‖ =
      |hB.eigenvalues k| := by
    have heq : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B (hB.eigenvectorBasis k) =
        (hB.eigenvalues k : ℂ) • hB.eigenvectorBasis k := by
      ext i; simp
    rw [heq, norm_smul, hB.eigenvectorBasis.orthonormal.1 k, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rwa [h2] at h1

/-- Large-`Re z` operator norm bound on `blockResolvent B z`: for Hermitian `B` with `‖B‖ ≤ 1 / 8`,
`3 / 2 ≤ z.re`, and `0 < z.im`, `‖blockResolvent B z‖ ≤ 3 / z.re`. -/
theorem l2_opNorm_blockResolvent_le_div_re {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 8) {z : ℂ} (hre : 3 / 2 ≤ z.re)
    (hz : 0 < z.im) : ‖blockResolvent B z‖ ≤ 3 / z.re := by
  set w : ℂ := z + resolventTransform (semicircleReal 0 1) z
  have hw_re : z.re / 2 ≤ w.re := (re_add_resolventTransform_bounds (by linarith) hz).1
  have hw_im : 0 < w.im := by
    have hm_im : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
      im_resolventTransform_pos (μ := semicircleReal 0 1) (IsProbabilityMeasure.ne_zero _) hz
    rw [Complex.add_im]; linarith
  have hdist (k : n) : z.re / 3 ≤ ‖(hB.eigenvalues k : ℂ) - w‖ := by
    have hlam : |hB.eigenvalues k| ≤ 1 / 8 := (abs_eig_le_opNorm hB k).trans hB_norm
    have hdiff : z.re / 3 ≤ (w - (hB.eigenvalues k : ℂ)).re := by
      simp only [sub_re, ofReal_re]; linarith [(abs_le.mp hlam).2]
    rw [norm_sub_rev]
    exact hdiff.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  have hM_s : blockResolvent B z =
      U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    simpa only [U, blockResolvent_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hB.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hB.notMem_spectrum_of_im_ne_zero hw_im.ne')
  have hnorm_of_unitary (V : Matrix n n ℂ) (hVV : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) V).opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hdot : star (V *ᵥ x.ofLp) ⬝ᵥ (V *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hVV,
        Matrix.vecMul_one]
    have hsq (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ k : n, ‖v k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hre_dot := congrArg Complex.re hdot
    rw [hsq, hsq] at hre_dot
    simpa [Matrix.ofLp_toEuclideanCLM] using hre_dot.le
  have hU_op : ‖U‖ ≤ 1 := hnorm_of_unitary U <| by
    simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hUh_op : ‖Uᴴ‖ ≤ 1 := hnorm_of_unitary Uᴴ <| by
    rw [Matrix.conjTranspose_conjTranspose]
    simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hD_op : ‖Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹)‖ ≤ 3 / z.re := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) _).opNorm_le_bound (by positivity) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, norm_mul, norm_inv, mul_pow]
    have hinv : ‖(hB.eigenvalues k : ℂ) - w‖⁻¹ ≤ 3 / z.re :=
      (inv_anti₀ (by linarith) (hdist k)).trans_eq (by rw [inv_div])
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2)
      (sq_nonneg _)
  rw [hM_s]
  calc ‖U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ‖
      ≤ ‖U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹)‖ * ‖Uᴴ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹)‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * (3 / z.re)) * 1 := mul_le_mul (mul_le_mul hU_op hD_op (norm_nonneg _) zero_le_one)
        hUh_op (norm_nonneg _) (by positivity)
    _ = 3 / z.re := by ring

/-- Uniform real-part upper bound `(M_B(z) i i).re ≤ -1 / (24 * z.re)` for `‖B‖ ≤ 1 / 8`,
`3 / 2 ≤ z.re`, and `0 < z.im ≤ 2`. -/
theorem re_blockResolvent_diag_le_neg_div_re {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 8) {z : ℂ} (hre : 3 / 2 ≤ z.re)
    (hz : 0 < z.im) (hz2 : z.im ≤ 2) (i : n) :
    (blockResolvent B z i i).re ≤ -(1 / (24 * z.re)) := by
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  set w : ℂ := z + resolventTransform (semicircleReal 0 1) z
  obtain ⟨hw_lo, hw_hi⟩ := re_add_resolventTransform_bounds (by linarith) hz
  have hw_im_pos : 0 < w.im := by
    have hm_im : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
      im_resolventTransform_pos (μ := semicircleReal 0 1) (IsProbabilityMeasure.ne_zero _) hz
    rw [Complex.add_im]; linarith
  have hw_im_le : w.im ≤ 3 := by
    have hm_le : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 := (le_abs_self _).trans <|
      (Complex.abs_im_le_norm _).trans
        (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
    rw [Complex.add_im]; linarith
  have hM_s : blockResolvent B z =
      U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    simpa only [U, blockResolvent_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hB.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (hB.notMem_spectrum_of_im_ne_zero hw_im_pos.ne')
  have hdiag : blockResolvent B z i i =
      ∑ k : n, ((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹ := by
    rw [hM_s, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm,
      Complex.mul_conj', Complex.ofReal_pow]
  have hsum1 : ∑ k : n, ‖U i k‖ ^ 2 = 1 := by
    have hUU : U * Uᴴ = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
        Unitary.coe_mul_star_self hB.eigenvectorUnitary
    have h1 := congrArg Complex.re (congrFun (congrFun hUU i) i)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hdiag, Complex.re_sum]
  calc ∑ k : n, (((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹).re
      = ∑ k : n, ‖U i k‖ ^ 2 * ((hB.eigenvalues k - w.re) /
          ((hB.eigenvalues k - w.re) ^ 2 + w.im ^ 2)) := Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_mul_neg, ← sq, ← sq]
    _ ≤ ∑ k : n, ‖U i k‖ ^ 2 * (-(1 / (24 * z.re))) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (by
          have hlam := abs_le.mp ((abs_eig_le_opNorm hB k).trans hB_norm)
          set x := w.re - hB.eigenvalues k
          have hlo : z.re / 3 ≤ x := by dsimp only [x]; linarith
          have hhi : x ≤ 2 * z.re := by dsimp only [x]; linarith
          have hden_pos : 0 < (hB.eigenvalues k - w.re) ^ 2 + w.im ^ 2 := by
            have : hB.eigenvalues k - w.re = -x := by dsimp only [x]; ring
            rw [this]; nlinarith
          have hden_le : (hB.eigenvalues k - w.re) ^ 2 + w.im ^ 2 ≤ 8 * z.re ^ 2 := by
            have : hB.eigenvalues k - w.re = -x := by dsimp only [x]; ring
            rw [this]; nlinarith [hw_im_le, hw_im_pos]
          rw [div_le_iff₀ hden_pos, show hB.eigenvalues k - w.re = -x by dsimp only [x]; ring]
          have hcancel : (1 / (24 * z.re)) * (8 * z.re ^ 2) = z.re / 3 := by
            field_simp [show z.re ≠ 0 by linarith]; ring
          nlinarith [hcancel]) (sq_nonneg _)
    _ = -(1 / (24 * z.re)) := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Away from `blockVerts E.T`, any Hermitian matrix `B'` vanishing on row `i` and outside
`twoStepAdj E.T` has `blockResolvent B' z i i = m_sc(z)` and `blockResolvent B' z i j = 0` for
`j ≠ i`. -/
theorem blockResolvent_apply_eq_semicircle_of_notMem_blockVerts
    {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {B' : Matrix (Fin N) (Fin N) ℂ}
    (hB' : B'.IsHermitian) (hB'_rel : ∀ a b, ¬ twoStepAdj E.T a b → B' a b = 0)
    {i : Fin N} (hB'_row : ∀ j, B' i j = 0) {z : ℂ} (hz : 0 < z.im) (hi : i ∉ blockVerts E.T) :
    blockResolvent B' z i i = resolventTransform (semicircleReal 0 1) z ∧
      ∀ j : Fin N, j ≠ i → blockResolvent B' z i j = 0 := by
  have heq := equivalence_twoStepAdj_of_goodGraph E.hT
  have hcomp : comp E.T i = {i} := comp_eq_singleton_of_notMem_blockVerts hi
  have hsub := blockResolvent_submatrix_eq hB' (comp E.T i)
    (fun a ha b hb ↦ hB'_rel a b fun hab ↦ hb (by
      rw [comp_def, Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, heq.trans ha.2 hab⟩)) hz
  have hi_mem : i ∈ comp E.T i := by rw [hcomp]; exact Finset.mem_singleton_self i
  have hzero_sub : B'.submatrix (Subtype.val : {k // k ∈ comp E.T i} → Fin N)
      (Subtype.val : {k // k ∈ comp E.T i} → Fin N) = 0 := by
    ext a b
    have ha : a.val = i := by simpa [hcomp] using a.property
    simp only [Matrix.submatrix_apply, Matrix.zero_apply, ha]; exact hB'_row b.val
  constructor
  · have h1 := congrFun (congrFun hsub ⟨i, hi_mem⟩) ⟨i, hi_mem⟩
    rw [hzero_sub, blockResolvent_zero hz] at h1
    simpa [Matrix.submatrix_apply] using h1
  · intro j hji
    refine blockResolvent_apply_eq_zero_of_not_rel heq hB' hB'_rel hz fun hij ↦ hji ?_
    have hj : j ∈ comp E.T i := by
      rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    simpa [hcomp] using hj

/-- Weighted block-resolvent average error for any Hermitian `B'` with `‖B'‖ ≤ 1 / 4`, normalized
Frobenius squared `≤ F_bd`, and normalized diagonal `ℓ¹` norm `≤ D_bd`:
`‖∑ k, s i k * M_{B'}(z) k k - m_sc(z)‖ ≤ c₃ / N + c₂ * (D_bd + (4/3) * F_bd)`. -/
theorem norm_sum_s_mul_blockResolvent_sub_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {B' : Matrix (Fin N) (Fin N) ℂ}
    (hB' : B'.IsHermitian) (hB'_op : ‖B'‖ ≤ 1 / 4) {D_bd F_bd : ℝ}
    (hD : (∑ k, ‖B' k k‖) / (N : ℝ) ≤ D_bd)
    (hF : (∑ k, ∑ l, ‖B' k l‖ ^ 2) / (N : ℝ) ≤ F_bd)
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    ‖∑ k : Fin N, (E.s i k : ℂ) * blockResolvent B' z k k -
        resolventTransform (semicircleReal 0 1) z‖ ≤
      c₃ / N + c₂ * (D_bd + (4 / 3) * F_bd) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set M := blockResolvent B' z
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
  have hMop : ‖M‖ ≤ 4 / 3 := l2_opNorm_blockResolvent_le hB' hB'_op hz
  have h1st : M - m • 1 = -(m • (M * B')) := blockResolvent_sub_smul_one_eq hB' hz
  have h2nd : M - m • 1 = -(m ^ 2 • B') + m ^ 2 • (M * (B' * B')) := by
    have hmul : (M - m • 1) * B' = -(m • (M * B')) * B' := congrArg (· * B') h1st
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_assoc] at hmul
    have hMB : M * B' = m • B' - m • (M * (B' * B')) := by
      ext a b; have hab := congrFun (congrFun hmul a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hab ⊢
      linear_combination hab
    rw [h1st, hMB]; ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hMBB_sum : ∑ k : Fin N, ‖(M * (B' * B')) k k‖ ≤
      (4 / 3) * ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2 := by
    have hpt (k : Fin N) : ‖(M * (B' * B')) k k‖ ≤
        ∑ l : Fin N, ‖(M * B') k l‖ * ‖B' l k‖ := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul])
    have hcol (l : Fin N) : ∑ k : Fin N, ‖(M * B') k l‖ ^ 2 ≤
        (4 / 3) ^ 2 * ∑ k : Fin N, ‖B' k l‖ ^ 2 := by
      let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun k ↦ B' k l)
      have hMv : ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) M v‖ ^ 2 ≤
          (4 / 3) ^ 2 * ‖v‖ ^ 2 := by
        have h1 := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) M).le_opNorm v
        rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
        exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_right hMop
          (norm_nonneg v))) 2).trans_eq (mul_pow _ _ 2)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hMv
      simpa [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hMv
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun p ↦ ‖(M * B') p.1 p.2‖) (fun p ↦ ‖B' p.2 p.1‖)
    have hS1 : ∑ p : Fin N × Fin N, ‖(M * B') p.1 p.2‖ ^ 2 ≤
        (4 / 3) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ l : Fin N, ∑ k : Fin N, ‖(M * B') k l‖ ^ 2
          ≤ ∑ l : Fin N, (4 / 3) ^ 2 * ∑ k : Fin N, ‖B' k l‖ ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ hcol l
        _ = (4 / 3) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    have hS2 : ∑ p : Fin N × Fin N, ‖B' p.2 p.1‖ ^ 2 =
        ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2 := by rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsum_le : ∑ k : Fin N, ‖(M * (B' * B')) k k‖ ≤
        ∑ p : Fin N × Fin N, ‖(M * B') p.1 p.2‖ * ‖B' p.2 p.1‖ := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_le_sum fun k _ ↦ hpt k
    have hF_nn : 0 ≤ ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_le : (∑ k : Fin N, ‖(M * (B' * B')) k k‖) ^ 2 ≤
        ((4 / 3) * ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2) ^ 2 := by
      calc _ ≤ (∑ p : Fin N × Fin N, ‖(M * B') p.1 p.2‖ * ‖B' p.2 p.1‖) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_le 2
        _ ≤ (∑ p : Fin N × Fin N, ‖(M * B') p.1 p.2‖ ^ 2) *
            (∑ p : Fin N × Fin N, ‖B' p.2 p.1‖ ^ 2) := hcs
        _ ≤ ((4 / 3) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2) *
            (∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2) := by
            rw [hS2]; exact mul_le_mul_of_nonneg_right hS1 hF_nn
        _ = _ := by ring
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp hsq_le
  have hsplit : ∑ k : Fin N, (E.s i k : ℂ) * M k k - m =
      (((∑ k : Fin N, E.s i k - 1 : ℝ) : ℂ) * m) +
        ∑ k : Fin N, (E.s i k : ℂ) * (M k k - m) := by
    have h1 : ∑ k : Fin N, (E.s i k : ℂ) * M k k =
        ∑ k : Fin N, ((E.s i k : ℂ) * m + (E.s i k : ℂ) * (M k k - m)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sub_eq_add_neg, add_right_comm]
    congr 1; push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hc3_nn : 0 ≤ c₃ / N := div_nonneg E.hc₃ hNpos.le
    exact (mul_le_mul (E.hs_row i) hm1 (norm_nonneg _) hc3_nn).trans_eq (mul_one _)
  · have hc2 : 0 ≤ c₂ := le_trans E.hc₁.le E.hc₁₂
    have hpt (k : Fin N) : ‖(E.s i k : ℂ) * (M k k - m)‖ ≤
        (c₂ / N) * (‖B' k k‖ + ‖(M * (B' * B')) k k‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg i k)]
      refine mul_le_mul (E.hs_le i k) ?_ (norm_nonneg _) (div_nonneg hc2 hNpos.le)
      have hk := congrFun (congrFun h2nd k) k
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.add_apply,
        Matrix.neg_apply, smul_eq_mul, mul_one] at hk
      rw [hk]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg, norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hm1)
          (norm_nonneg _)).trans_eq (one_mul _)
      · rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hm1)
          (norm_nonneg _)).trans_eq (one_mul _)
    calc ‖∑ k : Fin N, (E.s i k : ℂ) * (M k k - m)‖
        ≤ ∑ k : Fin N, ‖(E.s i k : ℂ) * (M k k - m)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin N, (c₂ / N) * (‖B' k k‖ + ‖(M * (B' * B')) k k‖) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = c₂ * ((∑ k : Fin N, ‖B' k k‖) / N + (∑ k : Fin N, ‖(M * (B' * B')) k k‖) / N) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ c₂ * (D_bd + (4 / 3) * F_bd) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hD ?_) hc2
          calc (∑ k : Fin N, ‖(M * (B' * B')) k k‖) / N
              ≤ ((4 / 3) * ∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2) / N :=
                div_le_div_of_nonneg_right hMBB_sum hNpos.le
            _ = (4 / 3) * ((∑ k : Fin N, ∑ l : Fin N, ‖B' k l‖ ^ 2) / N) := by ring
            _ ≤ (4 / 3) * F_bd := mul_le_mul_of_nonneg_left hF (by norm_num)

/-- Dobrushin `ℓ^∞` stability for generalized Wigner variance profiles `s_{ij}`:
if `‖v k - m^2 ∑_j s_{kj} v_j‖ ≤ R` (`‖m‖ ≤ 1`), then
`‖v i - v̄‖ ≤ (8 / c₀) * R + (8 c₃ / (c₀ N)) * ‖v̄‖` where `c₀ = min c₁ (1 / 2)`. -/
theorem dobrushin_inf_sub_avg_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hNlarge : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N)
    {m : ℂ} (hm : ‖m‖ ≤ 1) {v : Fin N → ℂ} {R : ℝ}
    (hr : ∀ k : Fin N, ‖v k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * v j‖ ≤ R) (i : Fin N) :
    ‖v i - (N : ℂ)⁻¹ * ∑ j : Fin N, v j‖ ≤
      (8 / min c₁ (1 / 2)) * R + (8 * c₃ / (min c₁ (1 / 2) * N)) *
        ‖(N : ℂ)⁻¹ * ∑ j : Fin N, v j‖ := by
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀ : 0 < c₀ := lt_min E.hc₁ (by norm_num)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.hN.ne'
  set vbar : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, v j
  set u : Fin N → ℂ := fun k ↦ v k - vbar
  set r : Fin N → ℂ := fun k ↦ v k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * v j
  set rbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, r k
  set d : Fin N → ℝ := fun k ↦ ∑ j : Fin N, E.s k j - 1
  set dbar : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, d k
  set Rm : Fin N → Fin N → ℝ := fun k j ↦ if k = j then E.s k k else E.s k j - c₀ / N
  have hsum_u : ∑ j : Fin N, u j = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, vbar, mul_inv_cancel_left₀ hNne, sub_self]
  have hRm_nn (k j : Fin N) : 0 ≤ Rm k j := by
    dsimp only [Rm]; split_ifs with h
    · exact E.hs_nonneg k k
    · have h1 := E.hs_ge k j h
      have h2 : c₀ / N ≤ c₁ / N := div_le_div_of_nonneg_right (min_le_left _ _) hNpos.le
      linarith
  have hRm_row (k : Fin N) : ∑ j : Fin N, Rm k j ≤ 1 - c₀ / 2 := by
    have hsplit : ∑ j : Fin N, Rm k j = (∑ j : Fin N, E.s k j) -
        ∑ j ∈ Finset.univ.erase k, (c₀ / N) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ E.s k j) (Finset.mem_univ k)]
      have heq : ∑ j ∈ Finset.univ.erase k, Rm k j =
          ∑ j ∈ Finset.univ.erase k, (E.s k j - c₀ / N) :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [Rm]; split_ifs with h
          · exact absurd h (Finset.ne_of_mem_erase hj).symm
          · rfl
      rw [heq, Finset.sum_sub_distrib]; simp [Rm]; ring
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hd_le : ∑ j : Fin N, E.s k j ≤ 1 + c₃ / N := by linarith [(abs_le.mp (E.hs_row k)).2]
    have hcard : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub E.hN
    rw [hcard]
    have hdiv : ((N : ℝ) - 1) * (c₀ / N) = c₀ - c₀ / N := by field_simp [hNpos.ne']
    rw [hdiv]
    have hsmall : (c₃ + c₀) / N ≤ c₀ / 2 :=
      (div_le_iff₀ hNpos).mpr (by
        have hhalf : c₀ / 2 * (N : ℝ) = (c₀ * N) / 2 := by ring
        linarith [E.hc₃, hNlarge])
    have : c₃ / N + c₀ / N = (c₃ + c₀) / N := (add_div _ _ _).symm
    linarith
  have hstep_eq (k : Fin N) :
      u k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * u j =
        r k - (1 - m ^ 2) * vbar + m ^ 2 * (d k : ℂ) * vbar := by
    have hsum_v : ∑ j : Fin N, (E.s k j : ℂ) * v j =
        ∑ j : Fin N, (E.s k j : ℂ) * u j + ((∑ j : Fin N, E.s k j : ℝ) : ℂ) * vbar := by
      push_cast [Finset.sum_mul]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [u]; ring
    have hd_c : (d k : ℂ) = ((∑ j : Fin N, E.s k j : ℝ) : ℂ) - 1 := by simp [d]
    simp only [u, r, hsum_v, hd_c]; ring
  have havg_eq : -m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * u j) =
      rbar - (1 - m ^ 2) * vbar + m ^ 2 * (dbar : ℂ) * vbar := by
    have hsum_l : ∑ k : Fin N, (u k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * u j) =
        -m ^ 2 * ∑ j : Fin N, (d j : ℂ) * u j := by
      rw [Finset.sum_sub_distrib, hsum_u, zero_sub, ← Finset.mul_sum, Finset.sum_comm, neg_mul]
      congr 1
      have hswap : ∑ x : Fin N, ∑ y : Fin N, (E.s y x : ℂ) * u x =
          ∑ x : Fin N, ((∑ y : Fin N, E.s x y : ℝ) : ℂ) * u x :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [← Finset.sum_mul]; push_cast
          congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [E.hs_symm y x]
      rw [hswap]
      have hd1 : ∑ x : Fin N, ((∑ y : Fin N, E.s x y : ℝ) : ℂ) * u x =
          ∑ x : Fin N, ((d x : ℂ) + 1) * u x :=
        Finset.sum_congr rfl fun x _ ↦ by simp [d]
      rw [hd1]
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib, hsum_u, add_zero]
    have hsum_r := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hstep_eq k
    rw [hsum_l] at hsum_r
    have hmul := congrArg ((N : ℂ)⁻¹ * ·) hsum_r
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at hmul
    have hdbar_c : (dbar : ℂ) = (N : ℂ)⁻¹ * ∑ k : Fin N, (d k : ℂ) := by simp [dbar]
    calc -m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * u j)
        = (N : ℂ)⁻¹ * (-m ^ 2 * ∑ j : Fin N, (d j : ℂ) * u j) := by ring
      _ = (N : ℂ)⁻¹ * ((∑ k : Fin N, r k - (N : ℂ) * ((1 - m ^ 2) * vbar)) +
            m ^ 2 * (∑ k : Fin N, (d k : ℂ)) * vbar) := hmul
      _ = rbar - (1 - m ^ 2) * vbar + m ^ 2 * (dbar : ℂ) * vbar := by
          rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul, hdbar_c]
          simp only [rbar]; ring
  have hSu (k : Fin N) : ∑ j : Fin N, (E.s k j : ℂ) * u j =
      ∑ j : Fin N, (Rm k j : ℂ) * u j - ((c₀ / N : ℝ) : ℂ) * u k := by
    have hdiff : ∑ j : Fin N, ((E.s k j : ℂ) - (Rm k j : ℂ)) * u j =
        ((c₀ / N : ℝ) : ℂ) * ∑ j ∈ Finset.univ.erase k, u j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.mul_sum]
      have h0 : ((E.s k k : ℂ) - (Rm k k : ℂ)) * u k = 0 := by simp [Rm]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [Rm, hne]
    have herase : ∑ j ∈ Finset.univ.erase k, u j = -u k := by
      have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ k)
      rw [hsum_u] at this; linear_combination this
    rw [herase] at hdiff
    have h1 : ∑ j : Fin N, ((E.s k j : ℂ) - (Rm k j : ℂ)) * u j =
        ∑ j : Fin N, (E.s k j : ℂ) * u j - ∑ j : Fin N, (Rm k j : ℂ) * u j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [h1] at hdiff; linear_combination hdiff
  have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, E.hN⟩, Finset.mem_univ _⟩
  set M : ℝ := Finset.univ.sup' hnonempty fun k ↦ ‖u k‖
  have hM_ge (k : Fin N) : ‖u k‖ ≤ M := Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_univ k)
  have hM_nn : 0 ≤ M := (norm_nonneg (u ⟨0, E.hN⟩)).trans (hM_ge ⟨0, E.hN⟩)
  have hm2 : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hm
  have hrbar : ‖rbar‖ ≤ R := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, r k‖ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖r k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, R :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hr k) (inv_nonneg.mpr hNpos.le)
      _ = R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hdbar : |dbar| ≤ c₃ / N := by
    rw [abs_mul, abs_inv, abs_of_nonneg hNpos.le]
    calc (N : ℝ)⁻¹ * |∑ k : Fin N, d k| ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, |d k| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (c₃ / N) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ E.hs_row k)
            (inv_nonneg.mpr hNpos.le)
      _ = c₃ / N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hbound (k : Fin N) : ‖u k‖ ≤ (1 - c₀ / 4) * M + 2 * R + (2 * c₃ / N) * ‖vbar‖ := by
    set A1 := m ^ 2 * ∑ j : Fin N, (Rm k j : ℂ) * u j
    set A2 := m ^ 2 * (((c₀ / N : ℝ) : ℂ) * u k)
    set A3 := r k - rbar
    set A4 := m ^ 2 * ((d k - dbar : ℝ) : ℂ) * vbar
    set A5 := m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * u j)
    have heq : u k = A1 - A2 + A3 + A4 - A5 := by
      have h1 := hstep_eq k; rw [hSu k] at h1
      dsimp only [A1, A2, A3, A4, A5]
      rw [Complex.ofReal_sub]; linear_combination h1 - havg_eq
    have h1 : ‖A1‖ ≤ (1 - c₀ / 2) * M := by
      dsimp only [A1]; rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)).trans ?_; rw [one_mul]
      calc ‖∑ j : Fin N, (Rm k j : ℂ) * u j‖ ≤ ∑ j : Fin N, ‖(Rm k j : ℂ) * u j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, Rm k j * M := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hRm_nn k j)]
            exact mul_le_mul_of_nonneg_left (hM_ge j) (hRm_nn k j)
        _ = (∑ j : Fin N, Rm k j) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - c₀ / 2) * M := mul_le_mul_of_nonneg_right (hRm_row k) hM_nn
    have h2 : ‖A2‖ ≤ (c₀ / N) * M := by
      dsimp only [A2]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc₀.le hNpos.le)]
      calc ‖m ^ 2‖ * (c₀ / N * ‖u k‖) ≤ 1 * (c₀ / N * M) :=
            mul_le_mul hm2 (mul_le_mul_of_nonneg_left (hM_ge k) (by positivity))
              (by positivity) zero_le_one
        _ = (c₀ / N) * M := one_mul _
    have h3 : ‖A3‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hr k, hrbar])
    have h4 : ‖A4‖ ≤ (2 * c₃ / N) * ‖vbar‖ := by
      dsimp only [A4]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hdd : |d k - dbar| ≤ 2 * c₃ / N := by
        have h1 : |d k - dbar| ≤ |d k| + |dbar| := abs_sub _ _
        have h2 : |d k| ≤ c₃ / N := E.hs_row k
        have h3 : c₃ / N + c₃ / N = 2 * c₃ / N := by ring
        linarith
      calc ‖m ^ 2‖ * |d k - dbar| * ‖vbar‖ ≤ 1 * (2 * c₃ / N) * ‖vbar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hm2 hdd (abs_nonneg _) zero_le_one) (norm_nonneg _)
        _ = (2 * c₃ / N) * ‖vbar‖ := by ring
    have h5 : ‖A5‖ ≤ (c₃ / N) * M := by
      dsimp only [A5]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_right hm2 (by positivity)).trans ?_; rw [one_mul]
      calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, (d j : ℂ) * u j‖
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖(d j : ℂ) * u j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, ((c₃ / N) * M) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (E.hs_row j) (hM_ge j) (norm_nonneg _) (div_nonneg E.hc₃ hNpos.le))
              (inv_nonneg.mpr hNpos.le)
        _ = (c₃ / N) * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have htri : ‖u k‖ ≤ ‖A1‖ + ‖A2‖ + ‖A3‖ + ‖A4‖ + ‖A5‖ := by
      rw [heq]
      have t1 := norm_sub_le (A1 - A2 + A3 + A4) A5
      have t2 := norm_add_le (A1 - A2 + A3) A4
      have t3 := norm_add_le (A1 - A2) A3
      have t4 := norm_sub_le A1 A2
      linarith
    have hsmall : c₀ / N + c₃ / N ≤ c₀ / 4 := by
      rw [← add_div, div_le_iff₀ hNpos]; linarith
    nlinarith
  have hM_le : M ≤ (1 - c₀ / 4) * M + 2 * R + (2 * c₃ / N) * ‖vbar‖ :=
    Finset.sup'_le _ _ fun k _ ↦ hbound k
  have hfinal : M ≤ (8 / c₀) * R + (8 * c₃ / (c₀ * N)) * ‖vbar‖ := by
    have hq : M * (c₀ / 4) ≤ 2 * R + (2 * c₃ / N) * ‖vbar‖ := by linarith
    have hdiv : M ≤ (2 * R + (2 * c₃ / N) * ‖vbar‖) / (c₀ / 4) :=
      (le_div_iff₀ (show 0 < c₀ / 4 by linarith)).mpr hq
    refine hdiv.trans_eq ?_; field_simp [hc₀.ne', hNpos.ne']; ring
  exact (hM_ge i).trans hfinal

/-- Every principal submatrix of `(A - z • 1)⁻¹` (`A` Hermitian, `z.im ≠ 0`) is invertible. -/
theorem isUnit_submatrix_inv_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (C : Finset n) :
    IsUnit ((A - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ C} → n)
      (Subtype.val : {a // a ∈ C} → n)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : n → ℂ := fun k ↦ if hk : k ∈ C then v ⟨k, hk⟩ else 0
  have hw_dot : star w ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ w) = 0 := by
    change ∑ k : n, star (w k) * ∑ l : n, (A - z • 1)⁻¹ k l * w l = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ C
    · have hinner : ∑ l : n, (A - z • 1)⁻¹ k l * w l =
          (((A - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ C} → n)
            (Subtype.val : {a // a ∈ C} → n)) *ᵥ v) ⟨k, hk⟩ := by
        rw [Matrix.mulVec, dotProduct]
        have hsub : ∑ l : n, (A - z • 1)⁻¹ k l * w l = ∑ l ∈ C, (A - z • 1)⁻¹ k l * w l :=
          (Finset.sum_subset (Finset.subset_univ C) fun l _ hl ↦ by simp [w, hl]).symm
        rw [hsub, ← Finset.sum_coe_sort C]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [w, l.property]
      rw [hinner, congrFun hv0 ⟨k, hk⟩, Pi.zero_apply, mul_zero]
    · simp [w, hk]
  have him := hA.im_star_dotProduct_inv_sub_smul_one_mulVec hz w
  rw [hw_dot, Complex.zero_im] at him
  have hsum0 : ∑ j : n, ‖((A - z • 1)⁻¹ *ᵥ w) j‖ ^ 2 = 0 :=
    (mul_eq_zero.mp him.symm).resolve_left hz
  have hRw0 : (A - z • 1)⁻¹ *ᵥ w = 0 := by
    ext j
    have hj : ‖((A - z • 1)⁻¹ *ᵥ w) j‖ ^ 2 = 0 := le_antisymm
      ((Finset.single_le_sum (f := fun k ↦ ‖((A - z • 1)⁻¹ *ᵥ w) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq hsum0)
      (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hw0 : w = 0 := by
    calc w = ((A - z • 1) * (A - z • 1)⁻¹) *ᵥ w := by
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
      _ = (A - z • 1) *ᵥ ((A - z • 1)⁻¹ *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hRw0, Matrix.mulVec_zero]
  apply hv_ne; ext ⟨k, hk⟩
  have := congrFun hw0 k; simpa [w, hk] using this

/-- Exact block Schur complement identity for any subset `C : Finset n`:
`((A - z • 1)⁻¹_C)⁻¹ = A_C - z • 1 - A_{C, Cᶜ} * (A_{Cᶜ, Cᶜ} - z • 1)⁻¹ * A_{Cᶜ, C}`. -/
theorem block_schur_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (C : Finset n) :
    ((A - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ C} → n) Subtype.val)⁻¹ =
      A.submatrix (Subtype.val : {a // a ∈ C} → n) Subtype.val - z • 1 -
        A.submatrix (Subtype.val : {a // a ∈ C} → n) (Subtype.val : {b // b ∉ C} → n) *
          (A.submatrix (Subtype.val : {b // b ∉ C} → n) Subtype.val - z • 1)⁻¹ *
          A.submatrix (Subtype.val : {b // b ∉ C} → n) (Subtype.val : {a // a ∈ C} → n) := by
  let R := (A - z • 1)⁻¹
  let RC : Matrix {a // a ∈ C} {a // a ∈ C} ℂ := R.submatrix Subtype.val Subtype.val
  let R21 : Matrix {b // b ∉ C} {a // a ∈ C} ℂ := R.submatrix Subtype.val Subtype.val
  let A11 : Matrix {a // a ∈ C} {a // a ∈ C} ℂ := A.submatrix Subtype.val Subtype.val - z • 1
  let A12 : Matrix {a // a ∈ C} {b // b ∉ C} ℂ := A.submatrix Subtype.val Subtype.val
  let A21 : Matrix {b // b ∉ C} {a // a ∈ C} ℂ := A.submatrix Subtype.val Subtype.val
  let A22 : Matrix {b // b ∉ C} {b // b ∉ C} ℂ := A.submatrix Subtype.val Subtype.val - z • 1
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu22 := (Matrix.isUnit_iff_isUnit_det _).mp
    ((hA.submatrix (Subtype.val : {b // b ∉ C} → n)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have huRC := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_submatrix_inv_sub_smul_one hA hz C)
  have hmul := Matrix.mul_nonsing_inv (A - z • 1) hu
  have hblk1 : A11 * RC + A12 * R21 = 1 := by
    ext a b
    have h := congrFun (congrFun hmul a.val) b.val
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort C,
      ← Finset.sum_coe_sort Cᶜ] at h
    have h1 : ∑ x : {x // x ∈ C}, (A - z • 1) a.val x.val * R x.val b.val = (A11 * RC) a b := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [A11, RC, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    have h2 : ∑ x : {x // x ∈ Cᶜ}, (A - z • 1) a.val x.val * R x.val b.val = (A12 * R21) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
        (fun y _ ↦ ⟨⟨y.val, Finset.mem_compl.mpr y.property⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ ?_
      have hne : a.val ≠ x.val := fun heq ↦ Finset.mem_compl.mp x.property (heq ▸ a.property)
      simp [A12, R21, hne]
    rw [h1, h2] at h
    simp only [Matrix.add_apply, Matrix.one_apply, Subtype.ext_iff] at h ⊢; exact h
  have hblk2 : A21 * RC + A22 * R21 = 0 := by
    ext a b
    have h := congrFun (congrFun hmul a.val) b.val
    have hne_ab : a.val ≠ b.val := fun heq ↦ a.property (heq ▸ b.property)
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne_ab, ← Finset.sum_add_sum_compl C,
      ← Finset.sum_coe_sort C, ← Finset.sum_coe_sort Cᶜ] at h
    have h1 : ∑ x : {x // x ∈ C}, (A - z • 1) a.val x.val * R x.val b.val = (A21 * RC) a b := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
        simp [A21, RC, show a.val ≠ x.val from fun heq ↦ a.property (heq ▸ x.property)]
    have h2 : ∑ x : {x // x ∈ Cᶜ}, (A - z • 1) a.val x.val * R x.val b.val = (A22 * R21) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
        (fun y _ ↦ ⟨⟨y.val, Finset.mem_compl.mpr y.property⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ by
        simp only [A22, R21, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    rw [h1, h2] at h; exact h
  have hR21 : R21 = -(A22⁻¹ * (A21 * RC)) := by
    have h1 := congrArg (A22⁻¹ * ·) hblk2
    rw [Matrix.mul_add, ← Matrix.mul_assoc A22⁻¹ A22, Matrix.nonsing_inv_mul _ hu22,
      Matrix.one_mul, Matrix.mul_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hschur : (A11 - A12 * A22⁻¹ * A21) * RC = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hR21, Matrix.mul_neg] at hblk1
    simpa [sub_eq_add_neg] using hblk1
  calc RC⁻¹ = 1 * RC⁻¹ := (Matrix.one_mul _).symm
    _ = ((A11 - A12 * A22⁻¹ * A21) * RC) * RC⁻¹ := by rw [hschur]
    _ = A11 - A12 * A22⁻¹ * A21 := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huRC, Matrix.mul_one]

/-- Block complementary minor identity for `C : Finset n`:
`G_{Cᶜ, Cᶜ} - G^{(C)} = G_{Cᶜ, C} * (G_C)⁻¹ * G_{C, Cᶜ}`. -/
theorem submatrix_inv_sub_smul_one_sub_minor {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (C : Finset n) :
    (A - z • 1)⁻¹.submatrix (Subtype.val : {b // b ∉ C} → n) Subtype.val -
        (A.submatrix (Subtype.val : {b // b ∉ C} → n) Subtype.val - z • 1)⁻¹ =
      (A - z • 1)⁻¹.submatrix (Subtype.val : {b // b ∉ C} → n) (Subtype.val : {a // a ∈ C} → n) *
        ((A - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ C} → n) Subtype.val)⁻¹ *
        (A - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ C} → n) (Subtype.val : {b // b ∉ C} → n) :=
  by
  let R := (A - z • 1)⁻¹
  let RC : Matrix {a // a ∈ C} {a // a ∈ C} ℂ := R.submatrix Subtype.val Subtype.val
  let R12 : Matrix {a // a ∈ C} {b // b ∉ C} ℂ := R.submatrix Subtype.val Subtype.val
  let R21 : Matrix {b // b ∉ C} {a // a ∈ C} ℂ := R.submatrix Subtype.val Subtype.val
  let R22 : Matrix {b // b ∉ C} {b // b ∉ C} ℂ := R.submatrix Subtype.val Subtype.val
  let A21 : Matrix {b // b ∉ C} {a // a ∈ C} ℂ := A.submatrix Subtype.val Subtype.val
  let A22 : Matrix {b // b ∉ C} {b // b ∉ C} ℂ := A.submatrix Subtype.val Subtype.val - z • 1
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu22 := (Matrix.isUnit_iff_isUnit_det _).mp
    ((hA.submatrix (Subtype.val : {b // b ∉ C} → n)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have huRC := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_submatrix_inv_sub_smul_one hA hz C)
  have hmul := Matrix.mul_nonsing_inv (A - z • 1) hu
  have hblk21 : A21 * RC + A22 * R21 = 0 := by
    ext a b
    have h := congrFun (congrFun hmul a.val) b.val
    have hne_ab : a.val ≠ b.val := fun heq ↦ a.property (heq ▸ b.property)
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne_ab, ← Finset.sum_add_sum_compl C,
      ← Finset.sum_coe_sort C, ← Finset.sum_coe_sort Cᶜ] at h
    have h1 : ∑ x : {x // x ∈ C}, (A - z • 1) a.val x.val * R x.val b.val = (A21 * RC) a b := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
        simp [A21, RC, show a.val ≠ x.val from fun heq ↦ a.property (heq ▸ x.property)]
    have h2 : ∑ x : {x // x ∈ Cᶜ}, (A - z • 1) a.val x.val * R x.val b.val = (A22 * R21) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
        (fun y _ ↦ ⟨⟨y.val, Finset.mem_compl.mpr y.property⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ by
        simp only [A22, R21, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    rw [h1, h2] at h; exact h
  have hblk22 : A21 * R12 + A22 * R22 = 1 := by
    ext a b
    have h := congrFun (congrFun hmul a.val) b.val
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort C,
      ← Finset.sum_coe_sort Cᶜ] at h
    have h1 : ∑ x : {x // x ∈ C}, (A - z • 1) a.val x.val * R x.val b.val = (A21 * R12) a b := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
        simp [A21, R12, show a.val ≠ x.val from fun heq ↦ a.property (heq ▸ x.property)]
    have h2 : ∑ x : {x // x ∈ Cᶜ}, (A - z • 1) a.val x.val * R x.val b.val = (A22 * R22) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
        (fun y _ ↦ ⟨⟨y.val, Finset.mem_compl.mpr y.property⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ by
        simp only [A22, R22, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    rw [h1, h2] at h
    simp only [Matrix.add_apply, Matrix.one_apply, Subtype.ext_iff] at h ⊢; exact h
  have hA21 : A22⁻¹ * A21 = -(R21 * RC⁻¹) := by
    have h1 := congrArg (fun M ↦ (A22⁻¹ * M) * RC⁻¹) hblk21
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [← Matrix.mul_assoc A22⁻¹ A22, Matrix.nonsing_inv_mul _ hu22, Matrix.one_mul,
      ← Matrix.mul_assoc A22⁻¹ A21, Matrix.mul_assoc (A22⁻¹ * A21),
      Matrix.mul_nonsing_inv _ huRC, Matrix.mul_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have h2 := congrArg (A22⁻¹ * ·) hblk22
  rw [Matrix.mul_add, ← Matrix.mul_assoc A22⁻¹ A21, ← Matrix.mul_assoc A22⁻¹ A22,
    Matrix.nonsing_inv_mul _ hu22, Matrix.one_mul, Matrix.mul_one, hA21, Matrix.neg_mul] at h2
  change R22 - A22⁻¹ = R21 * RC⁻¹ * R12
  exact sub_eq_of_eq_add (eq_add_of_neg_add_eq h2) |>.symm |>.trans (by abel) |>.symm

/-- Column Ward identity `∑ k, ‖(A - z • 1)⁻¹ k i‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im`. -/
theorem sum_norm_inv_sub_smul_one_col_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    ∑ k : n, ‖(A - z • 1)⁻¹ k i‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im := by
  let e : n → ℂ := Pi.single i 1
  have h := hA.im_star_dotProduct_inv_sub_smul_one_mulVec hz e
  have hlhs : star e ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ e) = (A - z • 1)⁻¹ i i := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hrhs : ∀ k : n, ((A - z • 1)⁻¹ *ᵥ e) k = (A - z • 1)⁻¹ k i := fun k ↦ by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hlhs, hrhs] at h
  exact eq_div_of_mul_eq hz (by linarith)

/-- Row Ward identity `∑ k, ‖(A - z • 1)⁻¹ i k‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im`. -/
theorem sum_norm_inv_sub_smul_one_row_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    ∑ k : n, ‖(A - z • 1)⁻¹ i k‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im := by
  have h := hA.sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq hz (Pi.single i 1)
  have hrhs : ∑ j : n, ‖((A - z • 1)⁻¹ *ᵥ Pi.single i 1) j‖ ^ 2 =
      ((A - z • 1)⁻¹ i i).im / z.im := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      sum_norm_inv_sub_smul_one_col_sq hA hz i
  rw [hrhs] at h; rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]

/-- Deterministic Lipschitz bound
`‖(A - z₁ • 1)⁻¹ - (A - z₂ • 1)⁻¹‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im)`. -/
theorem l2_opNorm_inv_sub_smul_one_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z₁ z₂ : ℂ} (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) :
    ‖(A - z₁ • 1)⁻¹ - (A - z₂ • 1)⁻¹‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
  rw [hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq (by simpa using h₁.ne') (by simpa using h₂.ne'),
    norm_smul]
  have hn1 : ‖(A - z₁ • 1)⁻¹‖ ≤ (z₁.im)⁻¹ := by
    have h := hA.l2_opNorm_inv_sub_smul_one_le (z := z₁) (by simpa using h₁.ne')
    simpa [abs_of_pos h₁] using h
  have hn2 : ‖(A - z₂ • 1)⁻¹‖ ≤ (z₂.im)⁻¹ := by
    have h := hA.l2_opNorm_inv_sub_smul_one_le (z := z₂) (by simpa using h₂.ne')
    simpa [abs_of_pos h₂] using h
  calc ‖z₁ - z₂‖ * ‖(A - z₁ • 1)⁻¹ * (A - z₂ • 1)⁻¹‖
      ≤ ‖z₁ - z₂‖ * (‖(A - z₁ • 1)⁻¹‖ * ‖(A - z₂ • 1)⁻¹‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖z₁ - z₂‖ * ((z₁.im)⁻¹ * (z₂.im)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hn1 hn2 (norm_nonneg _) (inv_nonneg.mpr h₁.le))
          (norm_nonneg _)
    _ = ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by rw [div_eq_mul_inv, mul_inv]

/-- Minkowski + Ward bound for `‖R *ᵥ m‖₂` when `∑_l ‖m l‖^2 ≤ M_sq` and every diagonal imaginary
part satisfies `(R l l).im ≤ Imax`. -/
theorem sum_norm_res_mulVec_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {m : n → ℂ}
    {M_sq Imax : ℝ} (hM : ∑ l : n, ‖m l‖ ^ 2 ≤ M_sq) (hI_nn : 0 ≤ Imax)
    (hI : ∀ l : n, ((A - z • 1)⁻¹ l l).im ≤ Imax) :
    ∑ k : n, ‖((A - z • 1)⁻¹ *ᵥ m) k‖ ^ 2 ≤
      (Fintype.card n : ℝ) * M_sq * (Imax / z.im) := by
  set R := (A - z • 1)⁻¹
  have htri : Real.sqrt (∑ k : n, ‖(R *ᵥ m) k‖ ^ 2) ≤
      ∑ l : n, ‖m l‖ * Real.sqrt (∑ k : n, ‖R k l‖ ^ 2) := by
    let v : n → EuclideanSpace ℂ n := fun l ↦ WithLp.toLp 2 (fun k ↦ R k l * m l)
    have hsum : WithLp.toLp 2 (R *ᵥ m) = ∑ l : n, v l := by
      ext k; simp [v, Matrix.mulVec, dotProduct]
    have h1 := norm_sum_le (Finset.univ : Finset n) v
    rw [← hsum] at h1
    have hL : ‖WithLp.toLp 2 (R *ᵥ m)‖ = Real.sqrt (∑ k : n, ‖(R *ᵥ m) k‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    rw [hL] at h1
    refine h1.trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hR : ‖v l‖ = ‖m l‖ * Real.sqrt (∑ k : n, ‖R k l‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (v l)), EuclideanSpace.norm_sq_eq]
      simp only [v, norm_mul, mul_pow, ← Finset.sum_mul]
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _), mul_comm]
    exact hR.le
  have hward (l : n) : Real.sqrt (∑ k : n, ‖R k l‖ ^ 2) ≤ Real.sqrt (Imax / z.im) := by
    rw [sum_norm_inv_sub_smul_one_col_sq hA hz.ne' l]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hI l) hz.le)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun _ ↦ (1 : ℝ))
    (fun l ↦ ‖m l‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hcomb : Real.sqrt (∑ k : n, ‖(R *ᵥ m) k‖ ^ 2) ≤
      (∑ l : n, ‖m l‖) * Real.sqrt (Imax / z.im) := by
    refine htri.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hward l) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg hI_nn hz.le)] at hsq
  calc ∑ k : n, ‖(R *ᵥ m) k‖ ^ 2 ≤ (∑ l : n, ‖m l‖) ^ 2 * (Imax / z.im) := hsq
    _ ≤ ((Fintype.card n : ℝ) * ∑ l : n, ‖m l‖ ^ 2) * (Imax / z.im) :=
        mul_le_mul_of_nonneg_right hcs (div_nonneg hI_nn hz.le)
    _ ≤ ((Fintype.card n : ℝ) * M_sq) * (Imax / z.im) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))
          (div_nonneg hI_nn hz.le)

/-- Entrywise Cauchy–Schwarz + Ward bound `‖(R *ᵥ m) k‖ ≤ √(M_sq * Imax / z.im)`. -/
theorem norm_res_mulVec_apply_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {m : n → ℂ}
    {M_sq Imax : ℝ} (hM : ∑ l : n, ‖m l‖ ^ 2 ≤ M_sq) (hI_nn : 0 ≤ Imax)
    (hI : ∀ l : n, ((A - z • 1)⁻¹ l l).im ≤ Imax) (k : n) :
    ‖((A - z • 1)⁻¹ *ᵥ m) k‖ ≤ Real.sqrt (M_sq * (Imax / z.im)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun l ↦ ‖(A - z • 1)⁻¹ k l‖) (fun l ↦ ‖m l‖)
  rw [sum_norm_inv_sub_smul_one_row_sq hA hz.ne' k] at hcs
  have h1 : ‖((A - z • 1)⁻¹ *ᵥ m) k‖ ^ 2 ≤ M_sq * (Imax / z.im) := by
    have htri : ‖((A - z • 1)⁻¹ *ᵥ m) k‖ ≤ ∑ l : n, ‖(A - z • 1)⁻¹ k l‖ * ‖m l‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul])
    calc ‖((A - z • 1)⁻¹ *ᵥ m) k‖ ^ 2 ≤ (∑ l : n, ‖(A - z • 1)⁻¹ k l‖ * ‖m l‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (((A - z • 1)⁻¹ k k).im / z.im) * ∑ l : n, ‖m l‖ ^ 2 := hcs
      _ ≤ (Imax / z.im) * M_sq := mul_le_mul (div_le_div_of_nonneg_right (hI k) hz.le) hM
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (div_nonneg hI_nn hz.le)
      _ = M_sq * (Imax / z.im) := mul_comm _ _
  exact Real.le_sqrt_of_sq_le h1

/-- Quadratic `M₂` bound `‖star m₁ ⬝ᵥ (R *ᵥ m₂)‖ ≤ M_sq * √(card n * Imax / z.im)`. -/
theorem norm_star_dotProduct_res_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {m₁ m₂ : n → ℂ}
    {M_sq Imax : ℝ} (hM_nn : 0 ≤ M_sq) (hM₁ : ∑ l : n, ‖m₁ l‖ ^ 2 ≤ M_sq)
    (hM₂ : ∑ l : n, ‖m₂ l‖ ^ 2 ≤ M_sq) (hI_nn : 0 ≤ Imax)
    (hI : ∀ l : n, ((A - z • 1)⁻¹ l l).im ≤ Imax) :
    ‖star m₁ ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ m₂)‖ ≤
      M_sq * Real.sqrt ((Fintype.card n : ℝ) * (Imax / z.im)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun k ↦ ‖m₁ k‖) (fun k ↦ ‖((A - z • 1)⁻¹ *ᵥ m₂) k‖)
  have h2 := sum_norm_res_mulVec_sq_le hA hz hM₂ hI_nn hI
  have htri : ‖star m₁ ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ m₂)‖ ≤
      ∑ k : n, ‖m₁ k‖ * ‖((A - z • 1)⁻¹ *ᵥ m₂) k‖ := by
    rw [dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, Pi.star_apply, norm_star])
  have hsq : ‖star m₁ ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ m₂)‖ ^ 2 ≤
      (M_sq * Real.sqrt ((Fintype.card n : ℝ) * (Imax / z.im))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ‖star m₁ ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ m₂)‖ ^ 2
        ≤ (∑ k : n, ‖m₁ k‖ * ‖((A - z • 1)⁻¹ *ᵥ m₂) k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ k : n, ‖m₁ k‖ ^ 2) * (∑ k : n, ‖((A - z • 1)⁻¹ *ᵥ m₂) k‖ ^ 2) := hcs
      _ ≤ M_sq * ((Fintype.card n : ℝ) * M_sq * (Imax / z.im)) :=
          mul_le_mul hM₁ h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM_nn
      _ = M_sq ^ 2 * ((Fintype.card n : ℝ) * (Imax / z.im)) := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end

end ProbabilityTheory
