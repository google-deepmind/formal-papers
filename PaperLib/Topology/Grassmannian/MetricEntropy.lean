module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Pajor's Metric Entropy Packing Bounds for the Real Grassmannian

This module formalizes Pajor's (1998) global and local Frobenius-norm packing theorems for the
real Grassmannian of rank-$r$ orthogonal projections in $M_p(\mathbb{R})$, together with a
sharp volumetric impossibility counterexample showing that bounded-diameter packings cannot have
unboundedly growing cardinality as the radius shrinks.

## Main declarations

* `Matrix.IsRankROrthProj`, `Matrix.isRankROrthProj_def`, `Matrix.isRankROrthProj_iff`:
  symmetric idempotent $p \times p$ real matrices of trace $r$.
* `Matrix.grassmannGraphFrame`, `Matrix.grassmannGraphFrame_def`, `Matrix.graphProj`,
  `Matrix.graphProj_def`, `Matrix.isRankROrthProj_graphProj`, `Matrix.graphProj_zero`: the smooth
  graph-chart embedding $B \mapsto E (I_r + B^{\mathsf{T}} B)^{-1} E^{\mathsf{T}}$ from
  $M_{(p-r) \times r}(\mathbb{R})$ into rank-$r$ orthogonal projections in $M_p(\mathbb{R})$.
* `Matrix.frobenius_graphProj_sub_le`, `Matrix.inv_sqrt_two_mul_frobenius_le_graphProj_sub`:
  exact bi-Lipschitz equivalence between Frobenius distance on the operator-norm unit ball
  $\{B : \lVert B \rVert_{\mathrm{op}} \le 1\}$ and Frobenius distance between graph projections.
* `Matrix.exists_finset_l2OpNorm_ball_packing`: Gaussian volume lower bound and greedy
  maximal packing in the $\ell^2$-operator-norm ball of $M_{m \times r}(\mathbb{R})$.
* `Matrix.exists_grassmannian_global_packing`: Pajor's global Grassmannian packing theorem
  at scale $\varepsilon \in (0, 1]$ with cardinality at least
  $\frac{1}{2} (c_0 / \varepsilon)^{r(p-r)}$.
* `Matrix.exists_grassmannian_local_packing`: Pajor's local Grassmannian packing theorem
  at scale $\varepsilon \in (0, 1]$ with cardinality at least $2^{r(p-r)}$ and two-sided
  Frobenius separation $c_1 \varepsilon \sqrt{r} \le \lVert P - Q \rVert_{\mathrm{F}} \le
  c_2 \varepsilon \sqrt{r}$.
* `Matrix.not_exists_grassmannian_bounded_diam_unbounded_card`: sharp volumetric impossibility
  counterexample on $r = 1, p = 2$ showing that no bounded-diameter family of rank-$1$
  projections can have cardinality growing as $\lfloor \bar{c} / \varepsilon \rfloor$ for all
  $\varepsilon > 0$.

## References

* Karim Lounici, Grégoire Pacreau, *Robust covariance estimation with missing values and
  cell-wise contamination*, arXiv:2306.00752 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Pointwise

namespace Matrix

noncomputable section

/-! ### 1. Rank-`r` Orthogonal Projections and the Graph Chart -/

section GraphChart

/-- A real $p \times p$ matrix $P$ is a rank-$r$ orthogonal projection if it is symmetric,
idempotent ($P^2 = P$), and has trace $r$. -/
@[expose]
def IsRankROrthProj {p : ℕ} (r : ℕ) (P : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  P.IsSymm ∧ P * P = P ∧ P.trace = r

/-- Definitional equality for `IsRankROrthProj`. -/
theorem isRankROrthProj_def {p : ℕ} (r : ℕ) (P : Matrix (Fin p) (Fin p) ℝ) :
    IsRankROrthProj r P = (P.IsSymm ∧ P * P = P ∧ P.trace = r) := rfl

/-- Characterization of `IsRankROrthProj`. -/
@[simp, grind =]
theorem isRankROrthProj_iff {p : ℕ} (r : ℕ) (P : Matrix (Fin p) (Fin p) ℝ) :
    IsRankROrthProj r P ↔ P.IsSymm ∧ P * P = P ∧ P.trace = r := Iff.rfl

/-- Canonical vertical block frame $\begin{pmatrix} I_r \\ B \end{pmatrix}$ in
$M_{p \times r}(\mathbb{R})$ obtained by reindexing `Fin r ⊕ Fin (p - r) ≃ Fin p`. -/
@[expose]
def grassmannGraphFrame {r p : ℕ} (hrp : r ≤ p) (B : Matrix (Fin (p - r)) (Fin r) ℝ) :
    Matrix (Fin p) (Fin r) ℝ :=
  Matrix.submatrix (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) B)
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrp))).symm) id

/-- Definitional equality for `grassmannGraphFrame`. -/
theorem grassmannGraphFrame_def {r p : ℕ} (hrp : r ≤ p) (B : Matrix (Fin (p - r)) (Fin r) ℝ) :
    grassmannGraphFrame hrp B =
      Matrix.submatrix (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) B)
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrp))).symm) id := rfl

/-- The smooth graph-chart embedding of $M_{(p-r) \times r}(\mathbb{R})$ into rank-$r$ orthogonal
projections in $M_p(\mathbb{R})$, sending $B$ to the orthogonal projection onto the column space
of $\begin{pmatrix} I_r \\ B \end{pmatrix}$:
$\mathrm{graphProj}(B) = E (I_r + B^{\mathsf{T}} B)^{-1} E^{\mathsf{T}}$. -/
@[expose]
def graphProj {r p : ℕ} (hrp : r ≤ p) (B : Matrix (Fin (p - r)) (Fin r) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  grassmannGraphFrame hrp B * (1 + Bᵀ * B)⁻¹ * (grassmannGraphFrame hrp B)ᵀ

/-- Definitional equality for `graphProj`. -/
theorem graphProj_def {r p : ℕ} (hrp : r ≤ p) (B : Matrix (Fin (p - r)) (Fin r) ℝ) :
    graphProj hrp B =
      grassmannGraphFrame hrp B * (1 + Bᵀ * B)⁻¹ * (grassmannGraphFrame hrp B)ᵀ := rfl

private def finSumSubEquiv {r p : ℕ} (hrp : r ≤ p) : Fin r ⊕ Fin (p - r) ≃ Fin p :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrp))

private def graphFrameBlock {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin m) (Fin r) ℝ :=
  Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) B

private def graphCompFrameBlock {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin m) (Fin m) ℝ :=
  Matrix.fromRows (-Bᵀ) (1 : Matrix (Fin m) (Fin m) ℝ)

private def graphProjBlock {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℝ :=
  graphFrameBlock B * (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ

private lemma graphProj_eq_submatrix_block {r p : ℕ} (hrp : r ≤ p)
    (B : Matrix (Fin (p - r)) (Fin r) ℝ) :
    graphProj hrp B =
      (graphProjBlock B).submatrix (finSumSubEquiv hrp).symm (finSumSubEquiv hrp).symm := by
  ext i j
  simp only [graphProj_def, grassmannGraphFrame, graphProjBlock, graphFrameBlock, finSumSubEquiv,
    submatrix_apply, Matrix.mul_apply, transpose_apply, id_eq]

private lemma posDef_one_add_transpose_mul_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (1 + Bᵀ * B).PosDef :=
  Matrix.PosDef.one.add_posSemidef <| by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B

private lemma posDef_one_add_mul_transpose_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (1 + B * Bᵀ).PosDef :=
  Matrix.PosDef.one.add_posSemidef <| by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B

private lemma graphFrameBlock_transpose_mul_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (graphFrameBlock B)ᵀ * graphFrameBlock B = 1 + Bᵀ * B := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : ∑ a₁ : Fin r, (graphFrameBlock B)ᵀ i (Sum.inl a₁) *
      graphFrameBlock B (Sum.inl a₁) j = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
    have hmul : ((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ * (1 : Matrix (Fin r) (Fin r) ℝ)) i j =
        (1 : Matrix (Fin r) (Fin r) ℝ) i j := by rw [transpose_one, Matrix.one_mul]
    rw [Matrix.mul_apply] at hmul; simpa [graphFrameBlock] using hmul
  have h2 : ∑ a₂ : Fin m, (graphFrameBlock B)ᵀ i (Sum.inr a₂) *
      graphFrameBlock B (Sum.inr a₂) j = (Bᵀ * B) i j := by simp [graphFrameBlock, Matrix.mul_apply]
  rw [h1, h2]; rfl

private lemma graphCompFrameBlock_transpose_mul_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (graphCompFrameBlock B)ᵀ * graphCompFrameBlock B = 1 + B * Bᵀ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : ∑ a₁ : Fin r, (graphCompFrameBlock B)ᵀ i (Sum.inl a₁) *
      graphCompFrameBlock B (Sum.inl a₁) j = (B * Bᵀ) i j := by
    simp [graphCompFrameBlock, Matrix.mul_apply]
  have h2 : ∑ a₂ : Fin m, (graphCompFrameBlock B)ᵀ i (Sum.inr a₂) *
      graphCompFrameBlock B (Sum.inr a₂) j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    have hmul : ((1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * (1 : Matrix (Fin m) (Fin m) ℝ)) i j =
        (1 : Matrix (Fin m) (Fin m) ℝ) i j := by rw [transpose_one, Matrix.one_mul]
    rw [Matrix.mul_apply] at hmul; simpa [graphCompFrameBlock] using hmul
  rw [h1, h2, add_comm]; rfl

private lemma graphCompFrameBlock_transpose_mul_graphFrameBlock {m r : ℕ}
    (B B' : Matrix (Fin m) (Fin r) ℝ) :
    (graphCompFrameBlock B')ᵀ * graphFrameBlock B = B - B' := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : ∑ a₁ : Fin r, (graphCompFrameBlock B')ᵀ i (Sum.inl a₁) *
      graphFrameBlock B (Sum.inl a₁) j = -(B' i j) := by
    have hmul : ((-B'ᵀ)ᵀ * (1 : Matrix (Fin r) (Fin r) ℝ)) i j = -(B' i j) := by
      rw [transpose_neg, transpose_transpose, Matrix.mul_one]; rfl
    rw [Matrix.mul_apply] at hmul; simpa [graphCompFrameBlock, graphFrameBlock] using hmul
  have h2 : ∑ a₂ : Fin m, (graphCompFrameBlock B')ᵀ i (Sum.inr a₂) *
      graphFrameBlock B (Sum.inr a₂) j = B i j := by
    have hmul : ((1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * B) i j = B i j := by
      rw [transpose_one, Matrix.one_mul]
    rw [Matrix.mul_apply] at hmul; simpa [graphCompFrameBlock, graphFrameBlock] using hmul
  rw [h1, h2]; change -B' i j + B i j = B i j - B' i j; ring

private lemma posDef_inv_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹.IsSymm := by
  simpa [IsSymm, conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq

private lemma posDef_mul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma posDef_inv_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma graphProjBlock_isSymm {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (graphProjBlock B).IsSymm := by
  rw [IsSymm, graphProjBlock, transpose_mul, transpose_mul, transpose_transpose,
    (posDef_inv_isSymm (posDef_one_add_transpose_mul_self B)).eq, Matrix.mul_assoc]

private lemma graphProjBlock_mul_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    graphProjBlock B * graphProjBlock B = graphProjBlock B := by
  unfold graphProjBlock
  calc
    graphFrameBlock B * (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ *
        (graphFrameBlock B * (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ)
      = graphFrameBlock B * ((1 + Bᵀ * B)⁻¹ * ((graphFrameBlock B)ᵀ * graphFrameBlock B)) *
          (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ := by simp only [Matrix.mul_assoc]
    _ = graphFrameBlock B * (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ := by
        rw [graphFrameBlock_transpose_mul_self,
          posDef_inv_mul (posDef_one_add_transpose_mul_self B), Matrix.mul_one]

private lemma trace_graphProjBlock {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (graphProjBlock B).trace = r := by
  rw [graphProjBlock, trace_mul_comm, ← Matrix.mul_assoc, graphFrameBlock_transpose_mul_self,
    posDef_mul_inv (posDef_one_add_transpose_mul_self B), trace_one, Fintype.card_fin]

private lemma one_sub_graphProjBlock {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    1 - graphProjBlock B =
      graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ := by
  set P := graphProjBlock B
  set Q := graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ
  have hQ_mul : Q * Q = Q := by
    dsimp only [Q]
    calc
      graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ *
          (graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ)
        = graphCompFrameBlock B * ((1 + B * Bᵀ)⁻¹ *
            ((graphCompFrameBlock B)ᵀ * graphCompFrameBlock B)) *
            (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ := by simp only [Matrix.mul_assoc]
      _ = graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ := by
          rw [graphCompFrameBlock_transpose_mul_self,
            posDef_inv_mul (posDef_one_add_mul_transpose_self B), Matrix.mul_one]
  have hEF : (graphCompFrameBlock B)ᵀ * graphFrameBlock B = 0 := by
    simpa using graphCompFrameBlock_transpose_mul_graphFrameBlock B B
  have hFE : (graphFrameBlock B)ᵀ * graphCompFrameBlock B = 0 := by
    simpa [transpose_mul] using congrArg Matrix.transpose hEF
  have hPQ : P * Q = 0 := by
    dsimp only [P, Q, graphProjBlock]
    calc
      graphFrameBlock B * (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ *
          (graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ)
        = graphFrameBlock B * (1 + Bᵀ * B)⁻¹ *
            ((graphFrameBlock B)ᵀ * graphCompFrameBlock B) *
            (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hFE, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hQP : Q * P = 0 := by
    dsimp only [P, Q, graphProjBlock]
    calc
      graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ * (graphCompFrameBlock B)ᵀ *
          (graphFrameBlock B * (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ)
        = graphCompFrameBlock B * (1 + B * Bᵀ)⁻¹ *
            ((graphCompFrameBlock B)ᵀ * graphFrameBlock B) *
            (1 + Bᵀ * B)⁻¹ * (graphFrameBlock B)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hEF, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hS_symm : (1 - (P + Q)).IsSymm := by
    have hQs : Q.IsSymm := by
      rw [IsSymm]; dsimp only [Q]
      rw [transpose_mul, transpose_mul, transpose_transpose,
        (posDef_inv_isSymm (posDef_one_add_mul_transpose_self B)).eq, Matrix.mul_assoc]
    rw [IsSymm, transpose_sub, transpose_one, transpose_add, (graphProjBlock_isSymm B).eq, hQs.eq]
  have hS_idem : (1 - (P + Q)) * (1 - (P + Q)) = 1 - (P + Q) := by
    have hPQ2 : (P + Q) * (P + Q) = P + Q := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, graphProjBlock_mul_self, hQ_mul,
        hPQ, hQP, add_zero, zero_add]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hPQ2]
    abel
  have hQ_tr : Q.trace = m := by
    dsimp only [Q]
    rw [trace_mul_comm, ← Matrix.mul_assoc, graphCompFrameBlock_transpose_mul_self,
      posDef_mul_inv (posDef_one_add_mul_transpose_self B), trace_one, Fintype.card_fin]
  have hS_tr : (1 - (P + Q)).trace = 0 := by
    rw [trace_sub, trace_one, trace_add, trace_graphProjBlock, hQ_tr, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_add]; ring
  have hS_zero : 1 - (P + Q) = 0 := by
    have htr2 : ((1 - (P + Q))ᵀ * (1 - (P + Q))).trace = 0 := by rw [hS_symm.eq, hS_idem, hS_tr]
    exact (trace_conjTranspose_mul_self_eq_zero_iff (A := 1 - (P + Q))).mp <| by
      simpa [conjTranspose_eq_transpose_of_trivial] using htr2
  rw [← (sub_eq_zero.mp hS_zero).symm, add_sub_cancel_left]

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M : Matrix α α ℝ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Fintype.sum_equiv e (fun x ↦ M (e x) (e x)) (fun y ↦ M y y) (fun _ ↦ rfl)

/-- Every matrix `graphProj hrp B` in the graph chart is a rank-$r$ orthogonal projection. -/
theorem isRankROrthProj_graphProj {r p : ℕ} (hrp : r ≤ p)
    (B : Matrix (Fin (p - r)) (Fin r) ℝ) :
    IsRankROrthProj r (graphProj hrp B) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSymm, graphProj_eq_submatrix_block, transpose_submatrix, (graphProjBlock_isSymm B).eq]
  · rw [graphProj_eq_submatrix_block,
      submatrix_mul_equiv (graphProjBlock B) (graphProjBlock B)
        (finSumSubEquiv hrp).symm (finSumSubEquiv hrp).symm (finSumSubEquiv hrp).symm,
      graphProjBlock_mul_self]
  · rw [graphProj_eq_submatrix_block, trace_submatrix_equiv, trace_graphProjBlock]

/-- At $B = 0$, `graphProj hrp 0` is the standard top-left rank-$r$ diagonal projection. -/
theorem graphProj_zero {r p : ℕ} (hrp : r ≤ p) :
    graphProj hrp 0 = Matrix.diagonal (fun i : Fin p ↦ if i.val < r then (1 : ℝ) else 0) := by
  have hblk : graphProjBlock (0 : Matrix (Fin (p - r)) (Fin r) ℝ) =
      Matrix.diagonal (fun x : Fin r ⊕ Fin (p - r) ↦ match x with
        | Sum.inl _ => (1 : ℝ)
        | Sum.inr _ => 0) := by
    ext (i | i) (j | j)
    · have h11 : ((1 : Matrix (Fin r) (Fin r) ℝ) * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ) i j =
          if i = j then (1 : ℝ) else 0 := by
        rw [transpose_one, Matrix.mul_one]
        exact Matrix.one_apply
      rw [Matrix.mul_apply] at h11
      simpa [graphProjBlock, graphFrameBlock, Matrix.mul_apply, diagonal] using h11
    · simp [graphProjBlock, graphFrameBlock, Matrix.mul_apply, diagonal]
    · simp [graphProjBlock, graphFrameBlock, Matrix.mul_apply, diagonal]
    · simp [graphProjBlock, graphFrameBlock, Matrix.mul_apply, diagonal]
  ext i j
  rw [graphProj_eq_submatrix_block, submatrix_apply, hblk]
  set e := finSumSubEquiv hrp
  have hi : e (e.symm i) = i := e.apply_symm_apply i
  have hj : e (e.symm j) = j := e.apply_symm_apply j
  cases hsi : e.symm i with
  | inl a =>
    have hival : i.val = a.val := by
      have := congrArg Fin.val hi; rw [hsi] at this; simpa [e, finSumSubEquiv] using this.symm
    have hilt : i.val < r := hival ▸ a.isLt
    cases hsj : e.symm j with
    | inl b =>
      have hij : i = j ↔ a = b := ⟨fun h ↦ by subst h; rw [hsi] at hsj; exact Sum.inl.inj hsj,
        fun h ↦ by subst h; rw [← hi, ← hj, hsi, hsj]⟩
      simp [Matrix.diagonal, hilt, hij]
    | inr b =>
      have hne : i ≠ j := fun h ↦ by subst h; rw [hsi] at hsj; cases hsj
      simp [Matrix.diagonal, hne]
  | inr a =>
    have hival : i.val = r + a.val := by
      have := congrArg Fin.val hi; rw [hsi] at this; simpa [e, finSumSubEquiv] using this.symm
    have hige : ¬ i.val < r := by omega
    cases hsj : e.symm j with
    | inl b =>
      have hne : i ≠ j := fun h ↦ by subst h; rw [hsi] at hsj; cases hsj
      simp [Matrix.diagonal, hne]
    | inr b => simp [Matrix.diagonal, hige]

/-! ### 2. Exact Bi-Lipschitz Equivalence on the Operator-Norm Unit Ball -/

section BiLipschitz

open scoped MatrixOrder

private lemma trace_mul_posSemidef_le_of_le {m n : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin m) ℝ} (hM : M₁ ≤ M₂) (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * M₁ * A).trace ≤ (Aᵀ * M₂ * A).trace := by
  have hdiff : (M₂ - M₁).PosSemidef := Matrix.le_iff.mp hM
  have hnn : 0 ≤ (Aᵀ * (M₂ - M₁) * A).trace := by
    have h : (Aᵀ * (M₂ - M₁) * A).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hdiff.conjTranspose_mul_mul_same A
    exact h.trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub] at hnn
  linarith

private lemma transpose_mul_self_le_one_of_l2OpNorm_le_one {m r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ) (hB : open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ 1) :
    Bᵀ * B ≤ (1 : Matrix (Fin r) (Fin r) ℝ) := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul], fun x ↦ ?_⟩
  open scoped Matrix.Norms.L2Operator in
  have h1 : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (B *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ :=
    (B.l2_opNorm_mulVec (WithLp.toLp 2 x)).trans
      (by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg (WithLp.toLp 2 x)))
  have hBx : ∑ i : Fin m, ((B *ᵥ x) i) ^ 2 ≤ ∑ j : Fin r, (x j) ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hquad : star x ⬝ᵥ (1 - Bᵀ * B) *ᵥ x =
      (∑ j : Fin r, (x j) ^ 2) - ∑ i : Fin m, ((B *ᵥ x) i) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, star_trivial]
    simp only [dotProduct, sq]
  linarith

private lemma mul_transpose_self_le_one_of_l2OpNorm_le_one {m r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ) (hB : open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ 1) :
    B * Bᵀ ≤ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hBt : open scoped Matrix.Norms.L2Operator in ‖Bᵀ‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    simpa [conjTranspose_eq_transpose_of_trivial] using (l2_opNorm_conjTranspose B).le.trans hB
  simpa using transpose_mul_self_le_one_of_l2OpNorm_le_one Bᵀ hBt

private lemma posDef_inv_eq_spectral {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ = (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) *
      star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  set hU := hM.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d : Fin n → ℝ := hU.eigenvalues
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hU.eigenvectorUnitary
  have hus : U * star U = 1 := Unitary.coe_mul_star_self hU.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hU.spectral_theorem
  refine Matrix.inv_eq_right_inv ?_
  calc
    M * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * star U)
      = U * Matrix.diagonal d * star U *
          (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * star U) := congrArg (· * _) hspec
    _ = U * (Matrix.diagonal d * ((star U * U) *
          Matrix.diagonal (fun i ↦ (d i)⁻¹))) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * star U := by
        rw [hsu, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * star U := by rw [Matrix.diagonal_mul_diagonal]
    _ = U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U := by
        have hd : Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) = 1 := by
          rw [← Matrix.diagonal_one]; congr 1; ext i
          exact mul_inv_cancel₀ (hM.eigenvalues_pos i).ne'
        rw [hd]
    _ = 1 := by rw [Matrix.mul_one, hus]

private lemma eigenvectorBasis_dotProduct_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : M.IsHermitian) (i : Fin n) :
    (hU.eigenvectorBasis i : Fin n → ℝ) ⬝ᵥ (hU.eigenvectorBasis i : Fin n → ℝ) = 1 := by
  have hsq : ‖hU.eigenvectorBasis i‖ ^ 2 = 1 := by
    rw [hU.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  calc
    (hU.eigenvectorBasis i : Fin n → ℝ) ⬝ᵥ (hU.eigenvectorBasis i : Fin n → ℝ)
      = ∑ x : Fin n, ((hU.eigenvectorBasis i).ofLp x) ^ 2 := by simp only [dotProduct, sq]
    _ = ∑ x : Fin n, ‖(hU.eigenvectorBasis i).ofLp x‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    _ = 1 := hsq

private lemma smul_one_eq_spectral {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : M.IsHermitian) (a : ℝ) :
    a • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun _ : Fin n ↦ a) *
        star (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  have hd : Matrix.diagonal (fun _ : Fin n ↦ a) = a • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]; congr 1; ext _; simp
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  congr 1
  exact (Unitary.coe_mul_star_self hU.eigenvectorUnitary).symm

private lemma inv_le_smul_one_of_smul_one_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) (hlo : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) :
    M⁻¹ ≤ c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  set hU := hM.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d : Fin n → ℝ := hU.eigenvalues
  have heig : ∀ i, c ≤ d i := fun i ↦ by
    have hv := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (hU.eigenvectorBasis i)
    rw [Matrix.sub_mulVec, dotProduct_sub, hU.mulVec_eigenvectorBasis i, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, star_trivial,
      eigenvectorBasis_dotProduct_self hU i, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hv
    linarith
  have hdiff_eq : c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - M⁻¹ =
      U * Matrix.diagonal (fun i : Fin n ↦ c⁻¹ - (d i)⁻¹) * star U := by
    rw [posDef_inv_eq_spectral hM, smul_one_eq_spectral hU c⁻¹, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; exact Matrix.diagonal_sub (fun _ : Fin n ↦ c⁻¹) (fun i : Fin n ↦ (d i)⁻¹)
  rw [Matrix.le_iff, hdiff_eq]
  have hd : (Matrix.diagonal (fun i : Fin n ↦ c⁻¹ - (d i)⁻¹)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (inv_anti₀ hc (heig i))
  simpa [star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same U

private lemma smul_one_le_inv_of_le_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (hhi : M ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M⁻¹ := by
  set hU := hM.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d : Fin n → ℝ := hU.eigenvalues
  have heig : ∀ i, d i ≤ c := fun i ↦ by
    have hv := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg (hU.eigenvectorBasis i)
    rw [Matrix.sub_mulVec, dotProduct_sub, hU.mulVec_eigenvectorBasis i, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, star_trivial,
      eigenvectorBasis_dotProduct_self hU i, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hv
    linarith
  have hdiff_eq : M⁻¹ - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun i : Fin n ↦ (d i)⁻¹ - c⁻¹) * star U := by
    rw [posDef_inv_eq_spectral hM, smul_one_eq_spectral hU c⁻¹, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; exact Matrix.diagonal_sub (fun i : Fin n ↦ (d i)⁻¹) (fun _ : Fin n ↦ c⁻¹)
  rw [Matrix.le_iff, hdiff_eq]
  have hd : (Matrix.diagonal (fun i : Fin n ↦ (d i)⁻¹ - c⁻¹)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (inv_anti₀ (hM.eigenvalues_pos i) (heig i))
  simpa [star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same U

private lemma sq_frobenius_real_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) = (Aᵀ * A).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- Column-sum bound: $\lVert A \rVert_{\mathrm{F}} \le \sqrt{r} \lVert A \rVert_{\mathrm{op}}$
for every real $m \times r$ matrix $A$. -/
private lemma frobenius_le_sqrt_mul_l2OpNorm {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
      (open scoped Matrix.Norms.L2Operator in ‖A‖) * √(r : ℝ) := by
  have hcol : (Aᵀ * A).trace ≤ (r : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖A‖) ^ 2 := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
    calc
      ∑ j : Fin r, ∑ i : Fin m, A i j * A i j
        ≤ ∑ _j : Fin r, (open scoped Matrix.Norms.L2Operator in ‖A‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          open scoped Matrix.Norms.L2Operator in
          set e : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j 1
          have hmv := A.l2_opNorm_mulVec e
          rw [show ‖e‖ = 1 by simp [e], mul_one] at hmv
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
          rw [EuclideanSpace.norm_sq_eq] at hsq
          refine (le_of_eq ?_).trans hsq
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmv_i : (A *ᵥ e.ofLp) i = A i j := by
            simp [e, Matrix.mulVec, dotProduct, PiLp.single_apply]
          change A i j * A i j = ‖(A *ᵥ e.ofLp) i‖ ^ 2
          rw [hmv_i, Real.norm_eq_abs, sq_abs, sq]
      _ = (r : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖A‖) ^ 2 := by simp
  have hnn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) * √(r : ℝ) :=
    mul_nonneg (open scoped Matrix.Norms.L2Operator in norm_nonneg A) (Real.sqrt_nonneg _)
  refine le_of_sq_le_sq ?_ hnn
  rw [sq_frobenius_real_eq_trace, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), mul_comm]
  exact hcol

private lemma sq_frobenius_graphProj_sub_eq_two_mul_trace {r p : ℕ} (hrp : r ≤ p)
    (B B' : Matrix (Fin (p - r)) (Fin r) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖graphProj hrp B - graphProj hrp B'‖ ^ 2) =
      2 * ((1 + B' * B'ᵀ)⁻¹ * (B - B') * (1 + Bᵀ * B)⁻¹ * (B - B')ᵀ).trace := by
  have hP := isRankROrthProj_graphProj hrp B
  have hP' := isRankROrthProj_graphProj hrp B'
  set P := graphProj hrp B
  set P' := graphProj hrp B'
  have hfrob : (open scoped Matrix.Norms.Frobenius in ‖P - P'‖ ^ 2) =
      2 * ((1 - P') * P).trace := by
    have htr_comm : (P' * P).trace = (P * P').trace := trace_mul_comm P' P
    rw [sq_frobenius_real_eq_trace, transpose_sub, hP.1.eq, hP'.1.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.2.1, hP'.2.1,
      trace_sub, trace_sub, trace_sub, hP.2.2, hP'.2.2, htr_comm,
      Matrix.sub_mul, Matrix.one_mul, trace_sub, hP.2.2, htr_comm]
    ring
  rw [hfrob]; congr 1
  have h1 : (1 - P') * P =
      ((1 - graphProjBlock B') * graphProjBlock B).submatrix
        (finSumSubEquiv hrp).symm (finSumSubEquiv hrp).symm := by
    have h1sub : (1 : Matrix (Fin p) (Fin p) ℝ) - P' =
        (1 - graphProjBlock B').submatrix (finSumSubEquiv hrp).symm (finSumSubEquiv hrp).symm := by
      ext i j
      change (1 : Matrix (Fin p) (Fin p) ℝ) i j - P' i j =
        (1 : Matrix (Fin r ⊕ Fin (p - r)) (Fin r ⊕ Fin (p - r)) ℝ)
          ((finSumSubEquiv hrp).symm i) ((finSumSubEquiv hrp).symm j) -
        graphProjBlock B' ((finSumSubEquiv hrp).symm i) ((finSumSubEquiv hrp).symm j)
      rw [show P' i j = graphProjBlock B' ((finSumSubEquiv hrp).symm i)
        ((finSumSubEquiv hrp).symm j) by simp [P', graphProj_eq_submatrix_block]]
      congr 1; simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]
    rw [h1sub, show P = (graphProjBlock B).submatrix (finSumSubEquiv hrp).symm
      (finSumSubEquiv hrp).symm from graphProj_eq_submatrix_block hrp B]
    exact submatrix_mul_equiv (1 - graphProjBlock B') (graphProjBlock B)
      (finSumSubEquiv hrp).symm (finSumSubEquiv hrp).symm (finSumSubEquiv hrp).symm
  rw [h1, trace_submatrix_equiv, one_sub_graphProjBlock B', graphProjBlock]
  set E := graphFrameBlock B
  set F' := graphCompFrameBlock B'
  have hFE : F'ᵀ * E = B - B' := graphCompFrameBlock_transpose_mul_graphFrameBlock B B'
  have hEF : Eᵀ * F' = (B - B')ᵀ := by simpa [transpose_mul] using congrArg Matrix.transpose hFE
  calc
    (F' * (1 + B' * B'ᵀ)⁻¹ * F'ᵀ * (E * (1 + Bᵀ * B)⁻¹ * Eᵀ)).trace
      = (F' * ((1 + B' * B'ᵀ)⁻¹ * (F'ᵀ * E) * (1 + Bᵀ * B)⁻¹ * Eᵀ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((1 + B' * B'ᵀ)⁻¹ * (F'ᵀ * E) * (1 + Bᵀ * B)⁻¹ * Eᵀ * F').trace := by rw [trace_mul_comm]
    _ = ((1 + B' * B'ᵀ)⁻¹ * (B - B') * (1 + Bᵀ * B)⁻¹ * (B - B')ᵀ).trace := by
        rw [Matrix.mul_assoc ((1 + B' * B'ᵀ)⁻¹ * (F'ᵀ * E) * (1 + Bᵀ * B)⁻¹), hFE, hEF]

private lemma trace_sandwich_bounds {m r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hA_psd : A.PosSemidef) (Δ : Matrix (Fin m) (Fin r) ℝ) :
    (∀ a c : ℝ, A ≤ a • 1 → C ≤ c • 1 → 0 ≤ a → 0 ≤ c →
      (C * Δ * A * Δᵀ).trace ≤ c * a * (Δᵀ * Δ).trace) ∧
    (∀ a c : ℝ, a • 1 ≤ A → c • 1 ≤ C → 0 ≤ a → 0 ≤ c →
      c * a * (Δᵀ * Δ).trace ≤ (C * Δ * A * Δᵀ).trace) := by
  set R : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt A
  have hR_symm : Rᵀ = R := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hR_sq : R * R = A := CFC.sqrt_mul_sqrt_self A hA_psd.nonneg
  have hrewC : (C * Δ * A * Δᵀ).trace = ((Δ * R)ᵀ * C * (Δ * R)).trace := by
    calc
      (C * Δ * A * Δᵀ).trace = (C * Δ * (R * R) * Δᵀ).trace := by rw [hR_sq]
      _ = ((C * (Δ * R)) * (R * Δᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * Δᵀ) * (C * (Δ * R))).trace := by rw [trace_mul_comm]
      _ = ((Δ * R)ᵀ * C * (Δ * R)).trace := by
        rw [transpose_mul, hR_symm]; simp only [Matrix.mul_assoc]
  have hrewA : ∀ s : ℝ, s * (Δ * A * Δᵀ).trace =
      ((Δ * R)ᵀ * (s • (1 : Matrix (Fin m) (Fin m) ℝ)) * (Δ * R)).trace := fun s ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]
    congr 1
    calc
      (Δ * A * Δᵀ).trace = ((Δ * R) * (R * Δᵀ)).trace := by
        rw [← hR_sq]; simp only [Matrix.mul_assoc]
      _ = ((R * Δᵀ) * (Δ * R)).trace := by rw [trace_mul_comm]
      _ = ((Δ * R)ᵀ * (Δ * R)).trace := by rw [transpose_mul, hR_symm]
  have hrewΔ : ∀ s : ℝ, s * (Δᵀ * Δ).trace =
      (Δᵀᵀ * (s • (1 : Matrix (Fin r) (Fin r) ℝ)) * Δᵀ).trace := fun s ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul,
      transpose_transpose, trace_mul_comm]
  refine ⟨fun a c hA hC _ hc ↦ ?_, fun a c hA hC _ hc ↦ ?_⟩
  · have h1 : (C * Δ * A * Δᵀ).trace ≤ c * (Δ * A * Δᵀ).trace := by
      rw [hrewC, hrewA c]; exact trace_mul_posSemidef_le_of_le hC (Δ * R)
    have h2 : (Δ * A * Δᵀ).trace ≤ a * (Δᵀ * Δ).trace := by
      rw [show (Δ * A * Δᵀ).trace = (Δᵀᵀ * A * Δᵀ).trace by rw [transpose_transpose], hrewΔ a]
      exact trace_mul_posSemidef_le_of_le hA Δᵀ
    calc (C * Δ * A * Δᵀ).trace ≤ c * (Δ * A * Δᵀ).trace := h1
      _ ≤ c * (a * (Δᵀ * Δ).trace) := mul_le_mul_of_nonneg_left h2 hc
      _ = c * a * (Δᵀ * Δ).trace := by ring
  · have h1 : c * (Δ * A * Δᵀ).trace ≤ (C * Δ * A * Δᵀ).trace := by
      rw [hrewC, hrewA c]; exact trace_mul_posSemidef_le_of_le hC (Δ * R)
    have h2 : a * (Δᵀ * Δ).trace ≤ (Δ * A * Δᵀ).trace := by
      rw [show (Δ * A * Δᵀ).trace = (Δᵀᵀ * A * Δᵀ).trace by rw [transpose_transpose], hrewΔ a]
      exact trace_mul_posSemidef_le_of_le hA Δᵀ
    calc c * a * (Δᵀ * Δ).trace = c * (a * (Δᵀ * Δ).trace) := by ring
      _ ≤ c * (Δ * A * Δᵀ).trace := mul_le_mul_of_nonneg_left h2 hc
      _ ≤ (C * Δ * A * Δᵀ).trace := h1

/-- Upper bi-Lipschitz bound for the graph chart (valid for all $B, B'$, without norm restriction):
$\lVert \mathrm{graphProj}(B) - \mathrm{graphProj}(B') \rVert_{\mathrm{F}} \le
\sqrt{2}\, \lVert B - B' \rVert_{\mathrm{F}}$. -/
theorem frobenius_graphProj_sub_le {r p : ℕ} (hrp : r ≤ p)
    (B B' : Matrix (Fin (p - r)) (Fin r) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖graphProj hrp B - graphProj hrp B'‖ ≤ √2 * ‖B - B'‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_frobenius_graphProj_sub_eq_two_mul_trace, sq_frobenius_real_eq_trace]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hA_le : (1 + Bᵀ * B)⁻¹ ≤ (1 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have h1le : (1 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 + Bᵀ * B := by
      rw [one_smul, Matrix.le_iff, add_sub_cancel_left]
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
    simpa using inv_le_smul_one_of_smul_one_le
      (posDef_one_add_transpose_mul_self B) zero_lt_one h1le
  have hC_le : (1 + B' * B'ᵀ)⁻¹ ≤ (1 : ℝ) • (1 : Matrix (Fin (p - r)) (Fin (p - r)) ℝ) := by
    have h1le : (1 : ℝ) • (1 : Matrix (Fin (p - r)) (Fin (p - r)) ℝ) ≤ 1 + B' * B'ᵀ := by
      rw [one_smul, Matrix.le_iff, add_sub_cancel_left]
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B'
    simpa using inv_le_smul_one_of_smul_one_le
      (posDef_one_add_mul_transpose_self B') zero_lt_one h1le
  have h := (trace_sandwich_bounds (posDef_one_add_transpose_mul_self B).inv.posSemidef (B - B')).1
    1 1 hA_le hC_le zero_le_one zero_le_one
  linarith

/-- Lower bi-Lipschitz bound for the graph chart on the operator-norm unit ball
$\{B : \lVert B \rVert_{\mathrm{op}} \le 1\}$:
$\frac{1}{\sqrt{2}} \lVert B - B' \rVert_{\mathrm{F}} \le
\lVert \mathrm{graphProj}(B) - \mathrm{graphProj}(B') \rVert_{\mathrm{F}}$. -/
theorem inv_sqrt_two_mul_frobenius_le_graphProj_sub {r p : ℕ} (hrp : r ≤ p)
    {B B' : Matrix (Fin (p - r)) (Fin r) ℝ}
    (hB : open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ 1)
    (hB' : open scoped Matrix.Norms.L2Operator in ‖B'‖ ≤ 1) :
    open scoped Matrix.Norms.Frobenius in
    (1 / √2) * ‖B - B'‖ ≤ ‖graphProj hrp B - graphProj hrp B'‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_frobenius_graphProj_sub_eq_two_mul_trace, sq_frobenius_real_eq_trace]
  have hA_ge : (2 : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (1 + Bᵀ * B)⁻¹ :=
    smul_one_le_inv_of_le_smul_one (posDef_one_add_transpose_mul_self B) <| by
      rw [two_smul]; exact add_le_add_right (transpose_mul_self_le_one_of_l2OpNorm_le_one B hB) 1
  have hC_ge : (2 : ℝ)⁻¹ • (1 : Matrix (Fin (p - r)) (Fin (p - r)) ℝ) ≤ (1 + B' * B'ᵀ)⁻¹ :=
    smul_one_le_inv_of_le_smul_one (posDef_one_add_mul_transpose_self B') <| by
      rw [two_smul]; exact add_le_add_right (mul_transpose_self_le_one_of_l2OpNorm_le_one B' hB') 1
  have h := (trace_sandwich_bounds (posDef_one_add_transpose_mul_self B).inv.posSemidef (B - B')).2
    (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ hA_ge hC_ge (by positivity) (by positivity)
  linarith

end BiLipschitz

end GraphChart

/-! ### 3. Gaussian Volume Lower Bound and Greedy Packing in the Operator-Norm Ball -/

section GaussianVolumePacking

/-- Bilinear form $u^{\mathsf{T}} A v$ for a rectangular real matrix $A$ and Euclidean vectors. -/
private def matBilin {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin r, u i * A i j * v j

private lemma matBilin_eq_inner {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin r)) :
    matBilin A u v = inner ℝ u ((EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ v.ofLp)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ j : Fin r, u.ofLp i * A i j * v.ofLp j = (A *ᵥ v.ofLp) i * u.ofLp i
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_matBilin_le {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin r)) :
    |matBilin A u v| ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) * ‖u‖ * ‖v‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [matBilin_eq_inner]
  calc
    |inner ℝ u ((EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ v.ofLp))|
      ≤ ‖u‖ * ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ v.ofLp)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec v) (norm_nonneg _)
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by ring

private lemma l2OpNorm_le_two_mul_sup_net {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {Nm : Finset (EuclideanSpace ℝ (Fin m))} {Nr : Finset (EuclideanSpace ℝ (Fin r))}
    (hNm_sub : (Nm : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall 0 1)
    (hNm_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.closedBall 0 1)
      (Nm : Set (EuclideanSpace ℝ (Fin m))))
    (hNr_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.closedBall 0 1)
      (Nr : Set (EuclideanSpace ℝ (Fin r))))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Nm, ∀ v ∈ Nr, |matBilin A u v| ≤ M) :
    (open scoped Matrix.Norms.L2Operator in ‖A‖) ≤ 2 * M := by
  open scoped Matrix.Norms.L2Operator in
  have hstep : ∀ x : EuclideanSpace ℝ (Fin r), ‖x‖ ≤ 1 →
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ x.ofLp)‖ ≤ M + (1 / 2 : ℝ) * ‖A‖ := by
    intro x hx
    set y : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ x.ofLp)
    by_cases hy : y = 0
    · rw [hy, norm_zero]; positivity
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u : EuclideanSpace ℝ (Fin m) := ‖y‖⁻¹ • y
      have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
          Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
      obtain ⟨u₀, hu₀_set, hu_dist⟩ := hNm_cov.exists_norm_sub_le hu_mem
      obtain ⟨v₀, hv₀_set, hv_dist⟩ := hNr_cov.exists_norm_sub_le
        (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))
      have hu₀_le : ‖u₀‖ ≤ 1 := by
        have := hNm_sub hu₀_set; rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hmain : matBilin A u x = ‖y‖ := by
        rw [matBilin_eq_inner]; change inner ℝ (‖y‖⁻¹ • y) y = ‖y‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hy_pos.ne', one_mul]
      have hdecomp : matBilin A u x =
          matBilin A u₀ v₀ + matBilin A (u - u₀) x + matBilin A u₀ (x - v₀) := by
        have hl : matBilin A (u - u₀) x = matBilin A u x - matBilin A u₀ x := by
          simp only [matBilin_eq_inner, inner_sub_left]
        have hr : matBilin A u₀ (x - v₀) = matBilin A u₀ x - matBilin A u₀ v₀ := by
          simp only [matBilin, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
      have h1 : |matBilin A u₀ v₀| ≤ M :=
        hbound u₀ (Finset.mem_coe.mp hu₀_set) v₀ (Finset.mem_coe.mp hv₀_set)
      have h2 : |matBilin A (u - u₀) x| ≤ ‖A‖ * (1 / 4 : ℝ) * 1 :=
        (abs_matBilin_le A (u - u₀) x).trans (by
          have hdu : ‖u - u₀‖ ≤ (1 / 4 : ℝ) := by exact_mod_cast hu_dist
          gcongr)
      have h3 : |matBilin A u₀ (x - v₀)| ≤ ‖A‖ * 1 * (1 / 4 : ℝ) :=
        (abs_matBilin_le A u₀ (x - v₀)).trans (by
          have hdv : ‖x - v₀‖ ≤ (1 / 4 : ℝ) := by exact_mod_cast hv_dist
          gcongr)
      have htri : |matBilin A u x| ≤
          |matBilin A u₀ v₀| + |matBilin A (u - u₀) x| + |matBilin A u₀ (x - v₀)| := by
        rw [hdecomp]
        have h12 := abs_add_le (matBilin A u₀ v₀ + matBilin A (u - u₀) x) (matBilin A u₀ (x - v₀))
        have h34 := abs_add_le (matBilin A u₀ v₀) (matBilin A (u - u₀) x)
        linarith
      rw [hmain, abs_of_nonneg (norm_nonneg y)] at htri; linarith
  have hop : ‖A‖ ≤ M + (1 / 2 : ℝ) * ‖A‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set v : EuclideanSpace ℝ (Fin r) := ‖x‖⁻¹ • x
      have hv : ‖v‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hx_pos.le, inv_mul_cancel₀ hx_pos.ne']
      have hscale : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x =
          ‖x‖ • ((EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ v.ofLp)) := by
        ext i
        change (A *ᵥ x.ofLp) i = ‖x‖ * (A *ᵥ (‖x‖⁻¹ • x.ofLp)) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hx_pos.ne', one_mul]
      rw [hscale, norm_smul, Real.norm_of_nonneg hx_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hstep v hv) hx_pos.le
  linarith

private def matOfFun {m r : ℕ} (x : Fin m × Fin r → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦ x (i, j)

private def stdGaussProd (m r : ℕ) : Measure (Fin m × Fin r → ℝ) :=
  Measure.pi fun _ : Fin m × Fin r ↦ gaussianReal 0 1

private instance instIsProbStdGaussProd (m r : ℕ) : IsProbabilityMeasure (stdGaussProd m r) := by
  unfold stdGaussProd; infer_instance

private lemma hasSubgaussianMGF_coord_stdGaussProd (m r : ℕ) (idx : Fin m × Fin r) :
    HasSubgaussianMGF (fun x : Fin m × Fin r → ℝ ↦ x idx) 1 (stdGaussProd m r) := by
  have hlaw : HasLaw (fun x : Fin m × Fin r → ℝ ↦ x idx) (gaussianReal 0 1) (stdGaussProd m r) := {
    aemeasurable := (measurable_pi_apply idx).aemeasurable
    map_eq := (measurePreserving_eval (fun _ : Fin m × Fin r ↦ gaussianReal 0 1) idx).map_eq
  }
  refine ⟨fun t ↦ ?_, fun t ↦ by rw [mgf_gaussianReal hlaw t]; simp⟩
  have hint : Integrable (fun y : ℝ ↦ Real.exp (t * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal t
  rw [← hlaw.map_eq] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable hlaw.aemeasurable).mp hint

private lemma hasSubgaussianMGF_matBilin_stdGaussProd {m r : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin r))
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    HasSubgaussianMGF (fun x : Fin m × Fin r → ℝ ↦ matBilin (matOfFun x) u v) 1
      (stdGaussProd m r) := by
  have hindep : iIndepFun (fun (p : Fin m × Fin r) (x : Fin m × Fin r → ℝ) ↦
      (u p.1 * v p.2) * x p) (stdGaussProd m r) := by
    have hbase : iIndepFun (fun (p : Fin m × Fin r) (x : Fin m × Fin r → ℝ) ↦ x p)
        (stdGaussProd m r) := by
      unfold stdGaussProd; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact hbase.comp (fun p y ↦ (u p.1 * v p.2) * y) fun _ ↦ measurable_const.mul measurable_id
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep
    (c := fun p : Fin m × Fin r ↦ NNReal.mk ((u p.1 * v p.2) ^ 2) (sq_nonneg _) * 1)
    (s := Finset.univ) fun p _ ↦
      (hasSubgaussianMGF_coord_stdGaussProd m r p).const_mul (u p.1 * v p.2)
  have hle1 : (∑ p : Fin m × Fin r, NNReal.mk ((u p.1 * v p.2) ^ 2) (sq_nonneg _) * 1) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    calc
      ∑ p : Fin m × Fin r, (u p.1 * v p.2) ^ 2 * 1
        = ∑ i : Fin m, ∑ j : Fin r, (u i) ^ 2 * (v j) ^ 2 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin m, (u i) ^ 2) * (∑ j : Fin r, (v j) ^ 2) := by rw [Finset.sum_mul_sum]
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ ≤ 1 ^ 2 * 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  refine (hsum.mono hle1).congr (ae_of_all _ fun x ↦ ?_)
  simp only [matBilin, matOfFun, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma prob_stdGaussProd_l2OpNorm_le {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (1 / 2 : ℝ) ≤ (stdGaussProd m r).real
      {x : Fin m × Fin r → ℝ |
        (open scoped Matrix.Norms.L2Operator in ‖matOfFun x‖) ≤ 12 * √(m : ℝ)} := by
  have hm : 1 ≤ m := hr.trans hrm
  obtain ⟨Nm, hNm_ne, hNm_sub, hNm_cov, hNm_card⟩ :=
    exists_finset_isCover_closedBall_card_le m (ε := (1 / 4 : ℝ≥0)) (by norm_num)
  obtain ⟨Nr, hNr_ne, hNr_sub, hNr_cov, hNr_card⟩ :=
    exists_finset_isCover_closedBall_card_le r (ε := (1 / 4 : ℝ≥0)) (by norm_num)
  have hNm9 : (Nm.card : ℝ) ≤ 9 ^ m := by
    rwa [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hNm_card
  have hNr9 : (Nr.card : ℝ) ≤ 9 ^ r := by
    rwa [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hNr_card
  set P := Nm ×ˢ Nr
  have hP_ne : P.Nonempty := hNm_ne.product hNr_ne
  have hP_card : (P.card : ℝ) ≤ 9 ^ (m + r) := by
    rw [Finset.card_product, Nat.cast_mul, pow_add]
    exact mul_le_mul hNm9 hNr9 (Nat.cast_nonneg _) (by positivity)
  have hP_subG : ∀ q ∈ P, HasSubgaussianMGF
      (fun x : Fin m × Fin r → ℝ ↦ matBilin (matOfFun x) q.1 q.2) 1 (stdGaussProd m r) := by
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have hu : ‖q.1‖ ≤ 1 := by
      have := hNm_sub (Finset.mem_coe.mpr hq1); rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hv : ‖q.2‖ ≤ 1 := by
      have := hNr_sub (Finset.mem_coe.mpr hq2); rwa [Metric.mem_closedBall, dist_zero_right] at this
    exact hasSubgaussianMGF_matBilin_stdGaussProd q.1 q.2 hu hv
  have htail := measure_sup'_abs_ge_le_of_hasSubgaussianMGF hP_ne hP_subG zero_lt_one
    (ε := 6 * √(m : ℝ)) (by positivity)
  have hcompl_le : (stdGaussProd m r).real
      {x : Fin m × Fin r → ℝ |
        6 * √(m : ℝ) ≤ P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|)} ≤ 1 / 2 := by
    refine htail.trans ?_
    have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hexp_sq : -((6 * √(m : ℝ)) ^ 2) / (2 * ((1 : ℝ≥0) : ℝ)) = -(18 * (m : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m)]; norm_num; ring
    rw [hexp_sq]
    have hcard_le : 2 * (P.card : ℝ) ≤ 2 * (9 : ℝ) ^ (2 * m) := by
      have h9pow : (9 : ℝ) ^ (m + r) ≤ (9 : ℝ) ^ (2 * m) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) (by omega)
      linarith
    have h9_le_exp : (9 : ℝ) ≤ Real.exp 3 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
      norm_num at this; linarith
    have h2_le_exp : (4 : ℝ) ≤ Real.exp (6 * (m : ℝ)) := by
      linarith [Real.add_one_le_exp (6 * (m : ℝ))]
    have hpow : (9 : ℝ) ^ (2 * m) ≤ Real.exp (6 * (m : ℝ)) :=
      (pow_le_pow_left₀ (by norm_num) h9_le_exp (2 * m)).trans_eq <| by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring
    calc
      2 * (P.card : ℝ) * Real.exp (-(18 * (m : ℝ)))
        ≤ 2 * (9 : ℝ) ^ (2 * m) * Real.exp (-(18 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (6 * (m : ℝ)) * Real.exp (-(18 * (m : ℝ))) := by gcongr
      _ = 2 * Real.exp (-(12 * (m : ℝ))) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-(6 * (m : ℝ))) := by gcongr; linarith
      _ ≤ 2 * (4 : ℝ)⁻¹ := by rw [Real.exp_neg]; gcongr
      _ = 1 / 2 := by norm_num
  have hsub : {x : Fin m × Fin r → ℝ |
        P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|) ≤ 6 * √(m : ℝ)} ⊆
      {x : Fin m × Fin r → ℝ |
        (open scoped Matrix.Norms.L2Operator in ‖matOfFun x‖) ≤ 12 * √(m : ℝ)} := fun x hx ↦ by
    change (open scoped Matrix.Norms.L2Operator in ‖matOfFun x‖) ≤ 12 * √(m : ℝ)
    have hbound : ∀ u ∈ Nm, ∀ v ∈ Nr, |matBilin (matOfFun x) u v| ≤ 6 * √(m : ℝ) := by
      intro u hu v hv
      have hmem : (u, v) ∈ P := Finset.mem_product.mpr ⟨hu, hv⟩
      have hle_sup := Finset.le_sup'
        (f := fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin r) ↦
          |matBilin (matOfFun x) q.1 q.2|) hmem
      exact hle_sup.trans hx
    have hle := l2OpNorm_le_two_mul_sup_net (matOfFun x) hNm_sub hNm_cov hNr_cov
      (by positivity : (0 : ℝ) ≤ 6 * √(m : ℝ)) hbound
    linarith
  have hmeas_sup : NullMeasurableSet
      {x : Fin m × Fin r → ℝ |
        6 * √(m : ℝ) < P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|)}
      (stdGaussProd m r) := by
    have hcont : Continuous fun x : Fin m × Fin r → ℝ ↦
        P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|) :=
      Continuous.finset_sup'_apply hP_ne fun q _ ↦
        Continuous.abs <| continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          (continuous_const.mul (continuous_apply (i, j))).mul continuous_const
    exact (isOpen_lt continuous_const hcont).measurableSet.nullMeasurableSet
  have hprob_good : (1 / 2 : ℝ) ≤ (stdGaussProd m r).real
      {x : Fin m × Fin r → ℝ |
        P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|) ≤ 6 * √(m : ℝ)} := by
    have hcompl_eq : {x : Fin m × Fin r → ℝ |
          P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|) ≤ 6 * √(m : ℝ)} =
        {x : Fin m × Fin r → ℝ |
          6 * √(m : ℝ) < P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|)}ᶜ := by
      ext x; simp [not_lt]
    rw [hcompl_eq, probReal_compl_eq_one_sub₀ hmeas_sup]
    have hlt_le : (stdGaussProd m r).real
        {x : Fin m × Fin r → ℝ |
          6 * √(m : ℝ) < P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|)} ≤
        (stdGaussProd m r).real
        {x : Fin m × Fin r → ℝ |
          6 * √(m : ℝ) ≤ P.sup' hP_ne (fun q ↦ |matBilin (matOfFun x) q.1 q.2|)} :=
      measureReal_mono (fun _ (hx : _ < _) ↦ le_of_lt hx) (measure_ne_top _ _)
    linarith
  exact hprob_good.trans (measureReal_mono hsub (measure_ne_top _ _))

private lemma norm_toLp_eq_frobenius {m r : ℕ} (x : Fin m × Fin r → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m × Fin r))‖ =
      (open scoped Matrix.Norms.Frobenius in ‖matOfFun x‖) := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, sq_frobenius_real_eq_trace, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diag_apply, Matrix.mul_apply, transpose_apply, matOfFun, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma norm_euclideanSpace_eq_frobenius {m r : ℕ}
    (y : EuclideanSpace ℝ (Fin m × Fin r)) :
    ‖y‖ = (open scoped Matrix.Norms.Frobenius in ‖matOfFun y.ofLp‖) := by
  simpa using norm_toLp_eq_frobenius y.ofLp

private lemma continuous_matOfFun {m r : ℕ} :
    Continuous (matOfFun (m := m) (r := r)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)

private lemma volume_opBall_div_frobBall_ge {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    (1 / 2 : ℝ) * (R * √(r : ℝ) / (12 * √(Real.exp 1) * s)) ^ (m * r) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m × Fin r)) s) ≤
      volume.real {y : EuclideanSpace ℝ (Fin m × Fin r) |
        (open scoped Matrix.Norms.L2Operator in ‖matOfFun y.ofLp‖) ≤ R} := by
  have hm : 1 ≤ m := hr.trans hrm
  set d : ℕ := m * r
  have hcard : Fintype.card (Fin m × Fin r) = d := by simp [d]
  set E := EuclideanSpace ℝ (Fin m × Fin r)
  set S_op : Set (Fin m × Fin r → ℝ) :=
    {x | (open scoped Matrix.Norms.L2Operator in ‖matOfFun x‖) ≤ 12 * √(m : ℝ)}
  set S_opE : Set E :=
    {y | (open scoped Matrix.Norms.L2Operator in ‖matOfFun y.ofLp‖) ≤ 12 * √(m : ℝ)}
  set B_opR : Set E := {y | (open scoped Matrix.Norms.L2Operator in ‖matOfFun y.ofLp‖) ≤ R}
  set B_Fd : Set E := Metric.closedBall 0 (√(d : ℝ))
  have hmeas_Sop : MeasurableSet S_op := by
    open scoped Matrix.Norms.L2Operator in
    exact (isClosed_le (continuous_norm.comp continuous_matOfFun) continuous_const).measurableSet
  have hgauss_le : (1 / 2 : ℝ) ≤ (2 * π) ^ (-(d : ℝ) / 2) * volume.real S_opE := by
    have hmp := PiLp.volume_preserving_toLp (Fin m × Fin r)
    have hvol_eq : volume S_op = volume S_opE := by
      have hmeas_E : MeasurableSet S_opE := by
        open scoped Matrix.Norms.L2Operator in
        exact (isClosed_le (continuous_norm.comp
          (continuous_matOfFun.comp (PiLp.continuous_ofLp 2 _))) continuous_const).measurableSet
      exact hmp.measure_preimage hmeas_E.nullMeasurableSet
    have hSop_lt_top : volume S_opE < ⊤ := by
      have hsub : S_opE ⊆ Metric.closedBall (0 : E) (12 * √(m : ℝ) * √(r : ℝ)) := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, norm_euclideanSpace_eq_frobenius]
        exact (frobenius_le_sqrt_mul_l2OpNorm (matOfFun y.ofLp)).trans
          (mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg _))
      exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
    have hwd : (stdGaussProd m r) S_op ≤
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2)) * volume S_op := by
      unfold stdGaussProd
      rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity, withDensity_apply _ hmeas_Sop]
      have hdens_le : ∀ x : Fin m × Fin r → ℝ,
          ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) ≤
            ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2)) := fun x ↦ by
        rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one, hcard]
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ ∑ i : Fin m × Fin r, x i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      calc
        ∫⁻ x in S_op, ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) ∂(Measure.pi fun _ ↦ volume)
          ≤ ∫⁻ _x in S_op, ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2))
              ∂(Measure.pi fun _ ↦ volume) := setLIntegral_mono' hmeas_Sop fun x _ ↦ hdens_le x
        _ = ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2)) * volume S_op := by
            rw [setLIntegral_const]; rfl
    have hfin_rhs : ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2)) * volume S_op ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol_eq ▸ hSop_lt_top.ne)
    have htoReal := ENNReal.toReal_mono hfin_rhs hwd
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hvol_eq] at htoReal
    exact (prob_stdGaussProd_l2OpNorm_le hr hrm).trans htoReal
  have hball_le : (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2) * volume.real B_Fd ≤ 1 := by
    have hmp := PiLp.volume_preserving_toLp (Fin m × Fin r)
    set B_Fd_pi : Set (Fin m × Fin r → ℝ) := (WithLp.toLp 2) ⁻¹' B_Fd
    have hmeas_Bpi : MeasurableSet B_Fd_pi :=
      measurableSet_closedBall.preimage (PiLp.continuous_toLp 2 _).measurable
    have hvol_eq : volume B_Fd_pi = volume B_Fd :=
      hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet
    have hdens_ge : ∀ x ∈ B_Fd_pi,
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2)) ≤
          ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := fun x hx ↦ by
      rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one, hcard]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm : ‖WithLp.toLp 2 x‖ ≤ √(d : ℝ) := by
        simpa [B_Fd_pi, B_Fd, Metric.mem_closedBall, dist_zero_right] using hx
      have hsum_le : ∑ i : Fin m × Fin r, x i ^ 2 ≤ d := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rw [Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.norm_sq_eq] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      gcongr
    have hle1 : ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2)) *
        volume B_Fd_pi ≤ 1 := by
      calc
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2)) * volume B_Fd_pi
          = ∫⁻ _x in B_Fd_pi, ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2))
              ∂(Measure.pi fun _ ↦ volume) := by rw [setLIntegral_const]; rfl
        _ ≤ ∫⁻ x in B_Fd_pi, ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))
              ∂(Measure.pi fun _ ↦ volume) := setLIntegral_mono' hmeas_Bpi hdens_ge
        _ = (stdGaussProd m r) B_Fd_pi := by
            unfold stdGaussProd
            rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity, withDensity_apply _ hmeas_Bpi]
        _ ≤ (stdGaussProd m r) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one,
      hvol_eq] at htoReal
  have hfinrank : Module.finrank ℝ E = d := by simp [E, finrank_euclideanSpace, hcard]
  have hscale_op : volume.real B_opR = (R / (12 * √(m : ℝ))) ^ d * volume.real S_opE := by
    set α : ℝ := R / (12 * √(m : ℝ))
    have hα_pos : 0 < α := by positivity
    have hset_eq : B_opR = α • S_opE := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
      have hsm_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      ext y; simp only [B_opR, S_opE, Set.mem_ofPred_eq, Set.mem_smul_set]
      constructor
      · intro hy
        refine ⟨α⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]⟩
        open scoped Matrix.Norms.L2Operator in
        have hsmul : matOfFun (α⁻¹ • y).ofLp = α⁻¹ • matOfFun y.ofLp := by ext i j; rfl
        rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
        calc
          α⁻¹ * ‖matOfFun y.ofLp‖ ≤ α⁻¹ * R :=
            mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hα_pos.le)
          _ = 12 * √(m : ℝ) := by dsimp only [α]; field_simp [hR.ne', hsm_ne]
      · rintro ⟨z, hz, rfl⟩
        open scoped Matrix.Norms.L2Operator in
        have hsmul : matOfFun (α • z).ofLp = α • matOfFun z.ofLp := by ext i j; rfl
        rw [hsmul, norm_smul, Real.norm_of_nonneg hα_pos.le]
        calc
          α * ‖matOfFun z.ofLp‖ ≤ α * (12 * √(m : ℝ)) := mul_le_mul_of_nonneg_left hz hα_pos.le
          _ = R := by dsimp only [α]; field_simp [hsm_ne]
    rw [hset_eq, measureReal_def, Measure.addHaar_smul_of_nonneg volume hα_pos.le S_opE,
      hfinrank, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hscale_ball : volume.real (Metric.closedBall (0 : E) s) =
      (s / √(d : ℝ)) ^ d * volume.real B_Fd := by
    have h1 := Measure.addHaar_closedBall (volume : Measure E) (0 : E) hs.le
    have h2 := Measure.addHaar_closedBall (volume : Measure E) (0 : E) (Real.sqrt_nonneg (d : ℝ))
    have h1r : volume.real (Metric.closedBall (0 : E) s) =
        s ^ d * volume.real (Metric.ball (0 : E) 1) := by
      rw [measureReal_def, h1, hfinrank, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        measureReal_def]
    have h2r : volume.real B_Fd = (√(d : ℝ)) ^ d * volume.real (Metric.ball (0 : E) 1) := by
      rw [measureReal_def, h2, hfinrank, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        measureReal_def]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.mul_pos hm hr
    have hsqd : (√(d : ℝ)) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_pos.mpr hd_pos).ne'
    rw [h1r, h2r, div_pow]
    field_simp [hsqd]
  have hcomb : (1 / 2 : ℝ) * Real.exp (-(d : ℝ) / 2) * volume.real B_Fd ≤ volume.real S_opE := by
    have hpi_pos : (0 : ℝ) < (2 * π) ^ (-(d : ℝ) / 2) := by positivity
    have hstep1 : (1 / 2 : ℝ) * ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2) *
        volume.real B_Fd) ≤ (2 * π) ^ (-(d : ℝ) / 2) * volume.real S_opE :=
      ((mul_le_mul_of_nonneg_left hball_le (by norm_num)).trans_eq (mul_one _)).trans hgauss_le
    nlinarith
  have hexp_eq : Real.exp (-(d : ℝ) / 2) = (√(Real.exp 1))⁻¹ ^ d := by
    have hsq : √(Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    rw [hsq, inv_pow, ← exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
  have hratio : (R * √(r : ℝ) / (12 * √(Real.exp 1) * s)) ^ d * (s / √(d : ℝ)) ^ d =
      (R / (12 * √(m : ℝ))) ^ d * Real.exp (-(d : ℝ) / 2) := by
    rw [hexp_eq, ← mul_pow, ← mul_pow]; congr 1
    have hd_sqrt : √(d : ℝ) = √(m : ℝ) * √(r : ℝ) := by
      simp only [d, Nat.cast_mul]; exact Real.sqrt_mul (Nat.cast_nonneg m) (r : ℝ)
    rw [hd_sqrt]
    have hm_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
    have hr_ne : √(r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hr)).ne'
    have he_ne : √(Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
    field_simp [hm_ne, hr_ne, he_ne, hs.ne']
  rw [hscale_ball, hscale_op]
  calc
    (1 / 2 : ℝ) * (R * √(r : ℝ) / (12 * √(Real.exp 1) * s)) ^ d *
        ((s / √(d : ℝ)) ^ d * volume.real B_Fd)
      = (1 / 2 : ℝ) * ((R * √(r : ℝ) / (12 * √(Real.exp 1) * s)) ^ d * (s / √(d : ℝ)) ^ d) *
          volume.real B_Fd := by ring
    _ = (R / (12 * √(m : ℝ))) ^ d * ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) / 2) * volume.real B_Fd) := by
        rw [hratio]; ring
    _ ≤ (R / (12 * √(m : ℝ))) ^ d * volume.real S_opE :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)

private lemma exists_maximal_packing_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (h0 : (0 : E) ∈ K) {s : ℝ} (hs : 0 < s) :
    ∃ S : Finset E, (0 : E) ∈ S ∧ (S : Set E) ⊆ K ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → s < ‖x - y‖) ∧
      K ⊆ ⋃ x ∈ S, Metric.closedBall x s := by
  classical
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  set Rnn : ℝ≥0 := Real.toNNReal (max R 0)
  have hK_sub : K ⊆ Metric.closedBall (0 : E) Rnn :=
    hR.trans (Metric.closedBall_subset_closedBall (by simp [Rnn]))
  set snn : ℝ≥0 := ⟨s, hs.le⟩
  have hsnn : snn ≠ 0 := fun h0 ↦ hs.ne' (congrArg NNReal.toReal h0)
  have hcard_ub : ∀ T : Finset E, (T : Set E) ⊆ K →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → s < ‖x - y‖) →
      T.card ≤ ⌊(1 + 2 * (Rnn : ℝ) / (snn : ℝ)) ^ Module.finrank ℝ E⌋₊ := fun T hTK hTsep ↦ by
    have hsep : Metric.IsSeparated (snn : ℝ≥0∞) (T : Set E) := fun x hx y hy hxy ↦ by
      dsimp only
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).mpr
        (hTsep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy)
    exact Nat.le_floor
      (TauCeti.card_le_of_isSeparated_of_subset_closedBall hsnn hsep (hTK.trans hK_sub))
  set Nmax : ℕ := ⌊(1 + 2 * (Rnn : ℝ) / (snn : ℝ)) ^ Module.finrank ℝ E⌋₊
  let Valid (k : ℕ) : Prop :=
    ∃ S : Finset E, S.card = k ∧ (0 : E) ∈ S ∧ (S : Set E) ⊆ K ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → s < ‖x - y‖)
  have hV1 : Valid 1 :=
    ⟨{0}, Finset.card_singleton 0, Finset.mem_singleton_self 0,
      by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr h0, fun x hx y hy hne ↦ by
        simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hne⟩
  have hV_ub : ∀ k, Valid k → k ≤ Nmax := by
    rintro k ⟨S, rfl, _, hSK, hSsep⟩; exact hcard_ub S hSK hSsep
  let ks : Finset ℕ := (Finset.range (Nmax + 1)).filter Valid
  have hks_ne : ks.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hV_ub 1 hV1)), hV1⟩⟩
  set kmax := ks.max' hks_ne
  obtain ⟨S, hScard, h0S, hSK, hSsep⟩ := (Finset.mem_filter.mp (Finset.max'_mem ks hks_ne)).2
  refine ⟨S, h0S, hSK, hSsep, fun z hz ↦ ?_⟩
  by_contra hnot
  simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm, exists_prop, not_exists,
    not_and, not_le] at hnot
  have hz_notS : z ∉ S := fun hzS ↦ by have := hnot z hzS; simp at this; linarith
  let S' : Finset E := insert z S
  have hV_next : Valid (kmax + 1) :=
    ⟨S', by rw [Finset.card_insert_of_notMem hz_notS, hScard], Finset.mem_insert_of_mem h0S,
      by rw [Finset.coe_insert]; exact Set.insert_subset hz hSK, fun x hx y hy hne ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact absurd rfl hne
        · exact hnot y hyS
        · rw [norm_sub_rev]; exact hnot x hxS
        · exact hSsep x hxS y hyS hne⟩
  have hle_max : kmax + 1 ≤ kmax :=
    Finset.le_max' ks (kmax + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hV_ub (kmax + 1) hV_next)), hV_next⟩)
  omega

/-- **Gaussian Volume Packing Lemma for the Operator-Norm Ball**:
For all $1 \le r \le m$ and all radii $R > 0$ and separation scales $s > 0$, the closed
$\ell^2$-operator-norm ball $\{B \in M_{m \times r}(\mathbb{R}) :
\lVert B \rVert_{\mathrm{op}} \le R\}$
contains a finite Frobenius $s$-packing $S$ containing $0$ with
$\frac{1}{2} \left(\frac{R \sqrt{r}}{12 \sqrt{e} \, s}\right)^{m r} \le |S|$. -/
theorem exists_finset_l2OpNorm_ball_packing {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    ∃ S : Finset (Matrix (Fin m) (Fin r) ℝ),
      (0 : Matrix (Fin m) (Fin r) ℝ) ∈ S ∧
      (∀ B ∈ S, open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ R) ∧
      (∀ B ∈ S, ∀ B' ∈ S, B ≠ B' → open scoped Matrix.Norms.Frobenius in s < ‖B - B'‖) ∧
      (1 / 2 : ℝ) * (R * √(r : ℝ) / (12 * √(Real.exp 1) * s)) ^ (m * r) ≤ (S.card : ℝ) := by
  classical
  set E := EuclideanSpace ℝ (Fin m × Fin r)
  set K : Set E := {y | (open scoped Matrix.Norms.L2Operator in ‖matOfFun y.ofLp‖) ≤ R}
  have h0K : (0 : E) ∈ K := by
    change (open scoped Matrix.Norms.L2Operator in ‖matOfFun (0 : E).ofLp‖) ≤ R
    have h0 : matOfFun (0 : E).ofLp = (0 : Matrix (Fin m) (Fin r) ℝ) := by ext i j; rfl
    rw [h0]; open scoped Matrix.Norms.L2Operator in exact (norm_zero.le).trans hR.le
  have hK_bdd : Bornology.IsBounded K :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := R * √(r : ℝ))).subset fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_euclideanSpace_eq_frobenius]
      exact (frobenius_le_sqrt_mul_l2OpNorm (matOfFun y.ofLp)).trans
        (mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg _))
  obtain ⟨S_E, h0SE, hSE_sub, hSE_sep, hSE_cov⟩ := exists_maximal_packing_zero hK_bdd h0K hs
  have hvol_cov : volume.real K ≤ (S_E.card : ℝ) * volume.real (Metric.closedBall (0 : E) s) := by
    have hle_enn : volume K ≤ ∑ x ∈ S_E, volume (Metric.closedBall x s) :=
      (measure_mono hSE_cov).trans (measure_biUnion_finset_le S_E fun x ↦ Metric.closedBall x s)
    have hsum_eq : ∑ x ∈ S_E, volume (Metric.closedBall x s) =
        (S_E.card : ℝ≥0∞) * volume (Metric.closedBall (0 : E) s) := by
      have hconst : ∀ x ∈ S_E,
          volume (Metric.closedBall x s) = volume (Metric.closedBall (0 : E) s) :=
        fun x _ ↦ by simpa using Measure.addHaar_closedBall_center volume x s
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq] at hle_enn
    have hfin : (S_E.card : ℝ≥0∞) * volume (Metric.closedBall (0 : E) s) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_closedBall_lt_top.ne
    simpa [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hle_enn
  have hvol_ball_pos : 0 < volume.real (Metric.closedBall (0 : E) s) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      ((Metric.measure_ball_pos volume (0 : E) hs).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  have hcard_SE : (1 / 2 : ℝ) * (R * √(r : ℝ) / (12 * √(Real.exp 1) * s)) ^ (m * r) ≤
      (S_E.card : ℝ) :=
    le_of_mul_le_mul_right ((volume_opBall_div_frobBall_ge hr hrm hR hs).trans hvol_cov)
      hvol_ball_pos
  let f : E → Matrix (Fin m) (Fin r) ℝ := fun y ↦ matOfFun y.ofLp
  have hf_inj : Function.Injective f := fun y₁ y₂ h ↦ by
    ext p; simpa [f, matOfFun] using congrFun (congrFun h p.1) p.2
  refine ⟨S_E.image f, Finset.mem_image.mpr ⟨0, h0SE, by ext i j; rfl⟩, ?_, ?_, ?_⟩
  · intro B hB; rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
    exact hSE_sub (Finset.mem_coe.mpr hy)
  · intro B hB B' hB' hne
    rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨y', hy', rfl⟩
    have hy_ne : y ≠ y' := fun heq ↦ hne (congrArg f heq)
    have hnorm_eq : (open scoped Matrix.Norms.Frobenius in ‖f y - f y'‖) = ‖y - y'‖ := by
      have hsub : f y - f y' = matOfFun (y - y').ofLp := by ext i j; rfl
      rw [hsub]; exact (norm_euclideanSpace_eq_frobenius (y - y')).symm
    open scoped Matrix.Norms.Frobenius in rw [hnorm_eq]; exact hSE_sep y hy y' hy' hy_ne
  · rw [Finset.card_image_of_injective S_E hf_inj]; exact hcard_SE

end GaussianVolumePacking

/-! ### 4. Pajor's Global and Local Grassmannian Packing Theorems -/

section PajorTheorems

/-- **Pajor's Global Grassmannian Packing Theorem**:
There exist absolute constants $c_0 > 0$ and $c_1 > 0$ such that for all $1 \le r$ with
$2 r \le p$ and all $\varepsilon \in (0, 1]$, there is a finite set $U$ of rank-$r$ orthogonal
projections in $M_p(\mathbb{R})$ containing the standard projection $\mathrm{graphProj}(0)$,
with cardinality $|U| \ge \frac{1}{2} (c_0 / \varepsilon)^{r (p - r)}$ and pairwise Frobenius
separation $\lVert P - Q \rVert_{\mathrm{F}} \ge c_1 \varepsilon \sqrt{r}$ for all distinct
$P, Q \in U$. -/
theorem exists_grassmannian_global_packing :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (r p : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ p) (ε : ℝ),
        ε ∈ Set.Ioc (0 : ℝ) 1 →
        ∃ U : Finset (Matrix (Fin p) (Fin p) ℝ),
          graphProj (by omega : r ≤ p) 0 ∈ U ∧
          (∀ P ∈ U, IsRankROrthProj r P) ∧
          (1 / 2 : ℝ) * (c₀ / ε) ^ (r * (p - r)) ≤ (U.card : ℝ) ∧
          (∀ P ∈ U, ∀ Q ∈ U, P ≠ Q →
            open scoped Matrix.Norms.Frobenius in c₁ * ε * √(r : ℝ) ≤ ‖P - Q‖) := by
  classical
  refine ⟨1 / (12 * √(Real.exp 1)), 1 / √2, by positivity, by positivity, ?_⟩
  intro r p hr h2r ε hε
  have hrp : r ≤ p := by omega
  have hrm : r ≤ p - r := by omega
  have hε_pos : 0 < ε := hε.1
  have hr_pos : (0 : ℝ) < √(r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  obtain ⟨S, h0S, hS_op, hS_sep, hS_card⟩ :=
    exists_finset_l2OpNorm_ball_packing (m := p - r) (r := r) hr hrm
      (R := 1) (s := ε * √(r : ℝ)) zero_lt_one (mul_pos hε_pos hr_pos)
  let g : Matrix (Fin (p - r)) (Fin r) ℝ → Matrix (Fin p) (Fin p) ℝ := graphProj hrp
  have hg_inj : Set.InjOn g (S : Set _) := fun B hB B' hB' hEq ↦ by
    by_contra hne
    have hlow := inv_sqrt_two_mul_frobenius_le_graphProj_sub hrp
      (hS_op B (Finset.mem_coe.mp hB)) (hS_op B' (Finset.mem_coe.mp hB'))
    have hsep := hS_sep B (Finset.mem_coe.mp hB) B' (Finset.mem_coe.mp hB') hne
    open scoped Matrix.Norms.Frobenius in
    rw [show g B = graphProj hrp B from rfl, show g B' = graphProj hrp B' from rfl] at hEq
    open scoped Matrix.Norms.Frobenius in rw [hEq, sub_self, norm_zero] at hlow
    have hpos : 0 < (1 / √2) * (open scoped Matrix.Norms.Frobenius in ‖B - B'‖) :=
      mul_pos (by positivity) ((mul_pos hε_pos hr_pos).trans hsep)
    linarith
  refine ⟨S.image g, Finset.mem_image.mpr ⟨0, h0S, rfl⟩, ?_, ?_, ?_⟩
  · intro P hP; rcases Finset.mem_image.mp hP with ⟨B, _, rfl⟩
    exact isRankROrthProj_graphProj hrp B
  · rw [Finset.card_image_of_injOn hg_inj, mul_comm r (p - r)]
    have hbase : 1 * √(r : ℝ) / (12 * √(Real.exp 1) * (ε * √(r : ℝ))) =
        (1 / (12 * √(Real.exp 1))) / ε := by
      have he_ne : √(Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
      field_simp [hr_pos.ne', he_ne, hε_pos.ne']
    rwa [hbase] at hS_card
  · intro P hP Q hQ hPQ
    rcases Finset.mem_image.mp hP with ⟨B, hBS, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨B', hB'S, rfl⟩
    have hBB' : B ≠ B' := fun heq ↦ hPQ (congrArg g heq)
    have hlow := inv_sqrt_two_mul_frobenius_le_graphProj_sub hrp (hS_op B hBS) (hS_op B' hB'S)
    have hsep := hS_sep B hBS B' hB'S hBB'
    open scoped Matrix.Norms.Frobenius in
    calc
      1 / √2 * ε * √(r : ℝ) = (1 / √2) * (ε * √(r : ℝ)) := by ring
      _ ≤ (1 / √2) * ‖B - B'‖ := mul_le_mul_of_nonneg_left hsep.le (by positivity)
      _ ≤ ‖graphProj hrp B - graphProj hrp B'‖ := hlow

/-- **Pajor's Local Grassmannian Packing Theorem**:
There exist absolute constants $c_1 > 0$ and $c_2 > 0$ such that for all $1 \le r$ with
$2 r \le p$ and all $\varepsilon \in (0, 1]$, there is a finite set $U$ of rank-$r$ orthogonal
projections in $M_p(\mathbb{R})$ containing $\mathrm{graphProj}(0)$ with $|U| \ge 2^{r (p - r)}$
and two-sided Frobenius bounds
$c_1 \varepsilon \sqrt{r} \le \lVert P - Q \rVert_{\mathrm{F}} \le c_2 \varepsilon \sqrt{r}$
for all distinct $P, Q \in U$. -/
theorem exists_grassmannian_local_packing :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (r p : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ p) (ε : ℝ),
        ε ∈ Set.Ioc (0 : ℝ) 1 →
        ∃ U : Finset (Matrix (Fin p) (Fin p) ℝ),
          graphProj (by omega : r ≤ p) 0 ∈ U ∧
          (∀ P ∈ U, IsRankROrthProj r P) ∧
          2 ^ (r * (p - r)) ≤ U.card ∧
          (∀ P ∈ U, ∀ Q ∈ U, P ≠ Q →
            open scoped Matrix.Norms.Frobenius in
            c₁ * ε * √(r : ℝ) ≤ ‖P - Q‖ ∧ ‖P - Q‖ ≤ c₂ * ε * √(r : ℝ)) := by
  classical
  set c₁ : ℝ := 1 / (48 * √(Real.exp 1) * √2)
  set c₂ : ℝ := 2 * √2
  refine ⟨c₁, c₂, by positivity, by positivity, ?_⟩
  intro r p hr h2r ε hε
  have hrp : r ≤ p := by omega
  have hrm : r ≤ p - r := by omega
  have hε_pos : 0 < ε := hε.1
  have hr_pos : (0 : ℝ) < √(r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  set s : ℝ := ε * √(r : ℝ) / (48 * √(Real.exp 1))
  have hs_pos : 0 < s := by positivity
  obtain ⟨S, h0S, hS_op, hS_sep, hS_card⟩ :=
    exists_finset_l2OpNorm_ball_packing (m := p - r) (r := r) hr hrm
      (R := ε) (s := s) hε_pos hs_pos
  have hS_op1 : ∀ B ∈ S, open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ 1 :=
    fun B hB ↦ (hS_op B hB).trans hε.2
  let g : Matrix (Fin (p - r)) (Fin r) ℝ → Matrix (Fin p) (Fin p) ℝ := graphProj hrp
  have hg_inj : Set.InjOn g (S : Set _) := fun B hB B' hB' hEq ↦ by
    by_contra hne
    have hlow := inv_sqrt_two_mul_frobenius_le_graphProj_sub hrp
      (hS_op1 B (Finset.mem_coe.mp hB)) (hS_op1 B' (Finset.mem_coe.mp hB'))
    have hsep := hS_sep B (Finset.mem_coe.mp hB) B' (Finset.mem_coe.mp hB') hne
    open scoped Matrix.Norms.Frobenius in
    rw [show g B = graphProj hrp B from rfl, show g B' = graphProj hrp B' from rfl] at hEq
    open scoped Matrix.Norms.Frobenius in rw [hEq, sub_self, norm_zero] at hlow
    have hpos : 0 < (1 / √2) * (open scoped Matrix.Norms.Frobenius in ‖B - B'‖) :=
      mul_pos (by positivity) (hs_pos.trans hsep)
    linarith
  have hcard_ge : 2 ^ (r * (p - r)) ≤ S.card := by
    have hbase : ε * √(r : ℝ) / (12 * √(Real.exp 1) * s) = 4 := by
      dsimp only [s]
      have he_ne : √(Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
      field_simp [hε_pos.ne', hr_pos.ne', he_ne]; ring
    rw [hbase, mul_comm (p - r) r] at hS_card
    set d : ℕ := r * (p - r)
    have hd1 : 1 ≤ d := Nat.mul_pos hr (by omega)
    have h2_le_4 : (2 : ℝ) ^ d ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ d := by
      have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d :=
        (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1)
      have h4eq : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      rw [h4eq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
    have hreal : ((2 ^ d : ℕ) : ℝ) ≤ (S.card : ℝ) := by push_cast; exact h2_le_4.trans hS_card
    exact_mod_cast hreal
  have hS_frob : ∀ B ∈ S, open scoped Matrix.Norms.Frobenius in ‖B‖ ≤ ε * √(r : ℝ) := fun B hB ↦
    (frobenius_le_sqrt_mul_l2OpNorm B).trans
      (mul_le_mul_of_nonneg_right (hS_op B hB) (Real.sqrt_nonneg _))
  refine ⟨S.image g, Finset.mem_image.mpr ⟨0, h0S, rfl⟩, ?_, ?_, ?_⟩
  · intro P hP; rcases Finset.mem_image.mp hP with ⟨B, _, rfl⟩
    exact isRankROrthProj_graphProj hrp B
  · rw [Finset.card_image_of_injOn hg_inj]; exact hcard_ge
  · intro P hP Q hQ hPQ
    rcases Finset.mem_image.mp hP with ⟨B, hBS, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨B', hB'S, rfl⟩
    have hBB' : B ≠ B' := fun heq ↦ hPQ (congrArg g heq)
    open scoped Matrix.Norms.Frobenius in
    refine ⟨?_, ?_⟩
    · have hlow := inv_sqrt_two_mul_frobenius_le_graphProj_sub hrp (hS_op1 B hBS) (hS_op1 B' hB'S)
      have hsep := hS_sep B hBS B' hB'S hBB'
      calc
        c₁ * ε * √(r : ℝ) = (1 / √2) * s := by dsimp only [c₁, s]; ring
        _ ≤ (1 / √2) * ‖B - B'‖ := mul_le_mul_of_nonneg_left hsep.le (by positivity)
        _ ≤ ‖graphProj hrp B - graphProj hrp B'‖ := hlow
    · have hhi := frobenius_graphProj_sub_le hrp B B'
      have hsum : ‖B‖ + ‖B'‖ ≤ 2 * (ε * √(r : ℝ)) := by linarith [hS_frob B hBS, hS_frob B' hB'S]
      calc
        ‖graphProj hrp B - graphProj hrp B'‖ ≤ √2 * ‖B - B'‖ := hhi
        _ ≤ √2 * (2 * (ε * √(r : ℝ))) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le B B').trans hsum) (by positivity)
        _ = c₂ * ε * √(r : ℝ) := by dsimp only [c₂]; ring

end PajorTheorems

/-! ### 5. Sharp Volumetric Packing Impossibility Counterexample -/

section SharpnessCounterexample

/-- **Volumetric Packing Impossibility on $M_2(\mathbb{R})$**:
For every $\bar{c} > 0$, it is impossible that for all $\varepsilon > 0$ there exists a finite
set $U \subseteq M_2(\mathbb{R})$ of cardinality at least $\lfloor \bar{c} / \varepsilon \rfloor$
whose distinct elements all satisfy
$\bar{c} \varepsilon \le \lVert P - Q \rVert_{\mathrm{F}} \le \varepsilon / \bar{c}$. -/
theorem not_exists_grassmannian_bounded_diam_unbounded_card (c_bar : ℝ) (hc : 0 < c_bar) :
    ¬ (∀ ε : ℝ, 0 < ε →
      ∃ U : Finset (Matrix (Fin 2) (Fin 2) ℝ),
        ⌊c_bar / ε⌋₊ ≤ U.card ∧
        (∀ P ∈ U, ∀ Q ∈ U, P ≠ Q →
          open scoped Matrix.Norms.Frobenius in
          c_bar * ε ≤ ‖P - Q‖ ∧ ‖P - Q‖ ≤ ε / c_bar)) := by
  classical
  intro h
  set M : ℝ := (1 + 4 / c_bar ^ 2) ^ 4
  set ε : ℝ := c_bar / (M + 2)
  have hM_nn : 0 ≤ M := by positivity
  have hε_pos : 0 < ε := by positivity
  obtain ⟨U, hUcard, hUdist⟩ := h ε hε_pos
  have hcard_ge : M + 1 < (U.card : ℝ) := by
    have hdiv : c_bar / ε = M + 2 := by dsimp only [ε]; field_simp [hc.ne']
    have hfl : M + 1 < (⌊c_bar / ε⌋₊ : ℝ) := by rw [hdiv]; linarith [Nat.lt_floor_add_one (M + 2)]
    exact hfl.trans_le (by exact_mod_cast hUcard)
  have hUne : U.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (by linarith : (0 : ℝ) < (U.card : ℝ)))
  obtain ⟨P₀, hP₀⟩ := hUne
  let emb : Matrix (Fin 2) (Fin 2) ℝ → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    fun A ↦ WithLp.toLp 2 (fun idx : Fin 2 × Fin 2 ↦ A idx.1 idx.2)
  have hemb_norm : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      ‖emb A - emb B‖ = (open scoped Matrix.Norms.Frobenius in ‖A - B‖) := fun A B ↦ by
    have hmat : matOfFun (emb A - emb B).ofLp = A - B := by ext i j; rfl
    rw [← hmat]; exact norm_euclideanSpace_eq_frobenius (emb A - emb B)
  have hemb_inj : Function.Injective emb := fun A B hEq ↦ by
    ext i j; simpa [emb] using congrFun (congrArg WithLp.ofLp hEq) (i, j)
  let V : Finset (EuclideanSpace ℝ (Fin 2 × Fin 2)) := U.image emb
  set δ : ℝ≥0 := ⟨c_bar * ε / 2, by positivity⟩
  set R : ℝ≥0 := ⟨ε / c_bar, by positivity⟩
  have hδ_ne : δ ≠ 0 := fun h0 ↦
    (by positivity : (0 : ℝ) < c_bar * ε / 2).ne' (congrArg NNReal.toReal h0)
  have hV_sep : Metric.IsSeparated (δ : ℝ≥0∞) (V : Set (EuclideanSpace ℝ (Fin 2 × Fin 2))) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨P, hPU, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨Q, hQU, rfl⟩
    have hlow := (hUdist P hPU Q hQU (fun heq ↦ hxy (congrArg emb heq))).1
    rw [edist_dist, dist_eq_norm, hemb_norm, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff ((mul_pos hc hε_pos).trans_le hlow)).mpr ?_
    change c_bar * ε / 2 < (open scoped Matrix.Norms.Frobenius in ‖P - Q‖)
    linarith [mul_pos hc hε_pos]
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin 2 × Fin 2))) ⊆
      Metric.closedBall (emb P₀) (R : ℝ) := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨P, hPU, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hemb_norm]
    by_cases hPP₀ : P = P₀
    · subst hPP₀; open scoped Matrix.Norms.Frobenius in rw [sub_self, norm_zero]; exact R.coe_nonneg
    · exact (hUdist P hPU P₀ hP₀ hPP₀).2
  have hvol := TauCeti.card_le_of_isSeparated_of_subset_closedBall (x := emb P₀) (r := R)
    hδ_ne hV_sep hV_sub
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2 × Fin 2)) = 4 := by
    simp [finrank_euclideanSpace]
  have hratio : 1 + 2 * (R : ℝ) / (δ : ℝ) = 1 + 4 / c_bar ^ 2 := by
    change 1 + 2 * (ε / c_bar) / (c_bar * ε / 2) = 1 + 4 / c_bar ^ 2
    field_simp [hc.ne', hε_pos.ne']; ring
  rw [hdim, hratio, Finset.card_image_of_injective U hemb_inj] at hvol
  linarith

end SharpnessCounterexample

end

end Matrix
