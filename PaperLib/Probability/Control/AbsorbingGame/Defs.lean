module

public import PaperLib.Probability.MarkovGame.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Player Zero-Sum Absorbing Games, Markov Realizations, and Discounted Values

This module develops the foundational model, canonical finite-state Markov game realization, and
Attia--Oliu-Barton auxiliary-matrix theory for finite two-player zero-sum absorbing games:
(1) `PaperLib.ProbabilityTheory.AbsorbingGame` triples $(g, q, w)$ with $q \in [0, 1]^{I \times J}$,
constructors (`ofStarred`, `ofRat`), predicates (`IsDeterministic`, `IsStarred`, `IsRational`,
`IsSymmetric`), `affineScale`, and `transposeNeg`; (2) row-maximizing / column-minimizing matrix
game interface (`matrixRowMaxVal`, `IsMatrixGameSaddle`); (3) canonical Markov game realization on
`Unit ⊕ (I × J)` and Bellman bridge to `discountedPayoff`; and (4) auxiliary matrix $W_\lambda(z)$,
`discountedValue`, `IsOptimalStationary`, pure-action extrema, transformation laws, uniform bounds,
continuity on $(0, 1]$, and non-vacuity witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.AbsorbingGame`, `AbsorbingGame.ofStarred`, `AbsorbingGame.ofRat`,
  `AbsorbingGame.IsDeterministic`, `AbsorbingGame.IsStarred`, `AbsorbingGame.IsRational`,
  `AbsorbingGame.IsSymmetric`, `AbsorbingGame.affineScale`, `AbsorbingGame.transposeNeg`.
* `PaperLib.ProbabilityTheory.matrixRowMaxVal`, `PaperLib.ProbabilityTheory.IsMatrixGameSaddle`,
  `PaperLib.ProbabilityTheory.exists_isMatrixGameSaddle_and_val`,
  `PaperLib.ProbabilityTheory.matrixRowMaxVal_eq_minimaxValue`,
  `PaperLib.ProbabilityTheory.abs_matrixRowMaxVal_sub_le`.
* `AbsorbingGame.markovKernel`, `AbsorbingGame.markovPayoff`,
  `AbsorbingGame.isMarkovGameKernel_markovKernel`, `AbsorbingGame.discountedPayoff`,
  `AbsorbingGame.mul_mgRegPolicyValue_markovKernel_inl`.
* `AbsorbingGame.auxMatrix`, `AbsorbingGame.matrixBilinearPayoff_auxMatrix_transpose`,
  `AbsorbingGame.discountedValue`, `AbsorbingGame.IsOptimalStationary`,
  `AbsorbingGame.existsUnique_matrixRowMaxVal_auxMatrix_eq_zero`,
  `AbsorbingGame.exists_isOptimalStationary`, `AbsorbingGame.discountedValue_eq_minimaxValue`,
  `AbsorbingGame.matrixRowMaxVal_auxMatrix_eq_zero_iff`,
  `AbsorbingGame.isOptimalStationary_iff_isMatrixGameSaddle_auxMatrix`,
  `AbsorbingGame.sInf_discountedPayoff_eq_inf'`, `AbsorbingGame.sSup_discountedPayoff_eq_sup'`,
  `AbsorbingGame.discountedValue_eq_sSup_inf'`, `AbsorbingGame.discountedValue_eq_sInf_sup'`,
  `AbsorbingGame.discountedValue_affineScale_of_nonneg`,
  `AbsorbingGame.discountedValue_transposeNeg`,
  `AbsorbingGame.IsSymmetric.discountedValue_affineScale`,
  `AbsorbingGame.abs_discountedValue_le`, `AbsorbingGame.continuousOn_discountedValue`.

## References

* L. S. Shapley, *Stochastic Games*, Proceedings of the National Academy of Sciences (1953),
  doi:10.1073/pnas.39.10.1953.
* E. Kohlberg, *Repeated Games with Absorbing States*, The Annals of Statistics (1974),
  doi:10.1214/aos/1176342760.
* T. Bewley and E. Kohlberg, *The Asymptotic Theory of Stochastic Games*, Mathematics of
  Operations Research (1976), doi:10.1287/moor.1.3.197.
* J. Filar and K. Vrieze, *Competitive Markov Decision Processes*, Springer (1996),
  doi:10.1007/978-1-4612-4054-9.
* J. R. Norris, *Markov Chains*, Cambridge University Press (1997),
  doi:10.1017/cbo9780511810633.
* L. Attia and M. Oliu-Barton, *A formula for the value of a stochastic game*, Proceedings of the
  National Academy of Sciences (2019), doi:10.1073/pnas.1908643116.
* Miquel Oliu-Barton, *Absorbing games with irrational values*, arXiv:2307.03570 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Absorbing game carrier, constructors, predicates, and transformations -/

/-- A two-player zero-sum absorbing game on $I \times J$ (row player $1$ maximizing, column player
$2$ minimizing): in the unique active state, pure profile $(i, j)$ yields immediate payoff $g_{ij}$
and absorbs with probability $q_{ij} \in [0, 1]$ into a state paying $w_{ij}$ forever. -/
@[ext]
structure AbsorbingGame (I J : Type*) where
  /-- Stage payoff matrix in the initial active (non-absorbing) state. -/
  g : Matrix I J ℝ
  /-- Entrywise absorption probability matrix in $[0, 1]^{I \times J}$. -/
  q : Matrix I J ℝ
  /-- Absorbing stage payoff matrix received forever after absorption. -/
  w : Matrix I J ℝ
  /-- Every absorption probability entry is nonnegative. -/
  q_nonneg : ∀ i j, 0 ≤ q i j
  /-- Every absorption probability entry is at most $1$. -/
  q_le_one : ∀ i j, q i j ≤ 1

namespace AbsorbingGame

section Basic

variable {I J : Type*}

/-- Every continuation probability $1 - q_{ij}$ in an absorbing game is nonnegative. -/
lemma one_sub_q_nonneg (G : AbsorbingGame I J) (i : I) (j : J) : 0 ≤ 1 - G.q i j :=
  sub_nonneg.mpr (G.q_le_one i j)

/-- Every absorption probability $q_{ij}$ lies in $[0, 1]$. -/
lemma q_mem_Icc (G : AbsorbingGame I J) (i : I) (j : J) : G.q i j ∈ Set.Icc 0 1 :=
  ⟨G.q_nonneg i j, G.q_le_one i j⟩

/-- Starred matrix game $(A, \mathrm{star})$ with $g = w = A$ and $q_{ij} \in \{0, 1\}$. -/
def ofStarred (A : Matrix I J ℝ) (star : Matrix I J Bool) : AbsorbingGame I J :=
  ⟨A, Matrix.of fun i j ↦ if star i j then 1 else 0, A,
    fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
    fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num⟩

lemma ofStarred_def (A : Matrix I J ℝ) (star : Matrix I J Bool) :
    ofStarred A star = ⟨A, Matrix.of (fun i j ↦ if star i j then 1 else 0), A,
      fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
      fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num⟩ := by rfl

@[simp, grind =] lemma ofStarred_g (A : Matrix I J ℝ) (star : Matrix I J Bool) :
    (ofStarred A star).g = A := by rfl

@[simp, grind =] lemma ofStarred_q (A : Matrix I J ℝ) (star : Matrix I J Bool) :
    (ofStarred A star).q = Matrix.of fun i j ↦ if star i j then 1 else 0 := by rfl

@[simp, grind =] lemma ofStarred_w (A : Matrix I J ℝ) (star : Matrix I J Bool) :
    (ofStarred A star).w = A := by rfl

/-- Absorbing game constructed from rational matrices $(g, q, w)$ with $0 \le q_{ij} \le 1$. -/
def ofRat (g q w : Matrix I J ℚ) (hq₀ : ∀ i j, 0 ≤ q i j) (hq₁ : ∀ i j, q i j ≤ 1) :
    AbsorbingGame I J :=
  ⟨Matrix.of fun i j ↦ (g i j : ℝ), Matrix.of fun i j ↦ (q i j : ℝ),
    Matrix.of fun i j ↦ (w i j : ℝ),
    fun i j ↦ by simp only [Matrix.of_apply]; exact_mod_cast hq₀ i j,
    fun i j ↦ by simp only [Matrix.of_apply]; exact_mod_cast hq₁ i j⟩

lemma ofRat_def (g q w : Matrix I J ℚ) (hq₀ : ∀ i j, 0 ≤ q i j) (hq₁ : ∀ i j, q i j ≤ 1) :
    ofRat g q w hq₀ hq₁ = ⟨Matrix.of fun i j ↦ (g i j : ℝ), Matrix.of fun i j ↦ (q i j : ℝ),
      Matrix.of fun i j ↦ (w i j : ℝ),
      fun i j ↦ by simp only [Matrix.of_apply]; exact_mod_cast hq₀ i j,
      fun i j ↦ by simp only [Matrix.of_apply]; exact_mod_cast hq₁ i j⟩ := by rfl

@[simp, grind =] lemma ofRat_g (g q w : Matrix I J ℚ) (hq₀ : ∀ i j, 0 ≤ q i j)
    (hq₁ : ∀ i j, q i j ≤ 1) :
    (ofRat g q w hq₀ hq₁).g = Matrix.of fun i j ↦ (g i j : ℝ) := by rfl

@[simp, grind =] lemma ofRat_q (g q w : Matrix I J ℚ) (hq₀ : ∀ i j, 0 ≤ q i j)
    (hq₁ : ∀ i j, q i j ≤ 1) :
    (ofRat g q w hq₀ hq₁).q = Matrix.of fun i j ↦ (q i j : ℝ) := by rfl

@[simp, grind =] lemma ofRat_w (g q w : Matrix I J ℚ) (hq₀ : ∀ i j, 0 ≤ q i j)
    (hq₁ : ∀ i j, q i j ≤ 1) :
    (ofRat g q w hq₀ hq₁).w = Matrix.of fun i j ↦ (w i j : ℝ) := by rfl

/-- Deterministic transition predicate $q_{ij} \in \{0, 1\}$ everywhere. -/
def IsDeterministic (G : AbsorbingGame I J) : Prop := ∀ i j, G.q i j = 0 ∨ G.q i j = 1

lemma isDeterministic_def (G : AbsorbingGame I J) :
    G.IsDeterministic = ∀ i j, G.q i j = 0 ∨ G.q i j = 1 := by rfl

@[grind =] lemma isDeterministic_iff {G : AbsorbingGame I J} :
    G.IsDeterministic ↔ ∀ i j, G.q i j = 0 ∨ G.q i j = 1 := Iff.rfl

/-- Starred matrix-game predicate: deterministic transitions and $w = g$. -/
def IsStarred (G : AbsorbingGame I J) : Prop := G.IsDeterministic ∧ G.w = G.g

lemma isStarred_def (G : AbsorbingGame I J) :
    G.IsStarred = (G.IsDeterministic ∧ G.w = G.g) := by rfl

@[grind =] lemma isStarred_iff {G : AbsorbingGame I J} :
    G.IsStarred ↔ (∀ i j, G.q i j = 0 ∨ G.q i j = 1) ∧ G.w = G.g := Iff.rfl

/-- Rationality predicate: all entries of $g$, $q$, $w$ lie in
$\mathrm{range}(\mathbb{Q} \to \mathbb{R})$. -/
def IsRational (G : AbsorbingGame I J) : Prop :=
  ∀ i j, G.g i j ∈ Set.range ((↑) : ℚ → ℝ) ∧ G.q i j ∈ Set.range ((↑) : ℚ → ℝ) ∧
    G.w i j ∈ Set.range ((↑) : ℚ → ℝ)

lemma isRational_def (G : AbsorbingGame I J) :
    G.IsRational = ∀ i j, G.g i j ∈ Set.range ((↑) : ℚ → ℝ) ∧
      G.q i j ∈ Set.range ((↑) : ℚ → ℝ) ∧ G.w i j ∈ Set.range ((↑) : ℚ → ℝ) := by rfl

@[grind =] lemma isRational_iff {G : AbsorbingGame I J} :
    G.IsRational ↔ ∀ i j, G.g i j ∈ Set.range ((↑) : ℚ → ℝ) ∧
      G.q i j ∈ Set.range ((↑) : ℚ → ℝ) ∧ G.w i j ∈ Set.range ((↑) : ℚ → ℝ) := Iff.rfl

/-- Every absorbing game constructed via `ofRat` is rational. -/
theorem isRational_ofRat (g q w : Matrix I J ℚ) (hq₀ : ∀ i j, 0 ≤ q i j)
    (hq₁ : ∀ i j, q i j ≤ 1) : (ofRat g q w hq₀ hq₁).IsRational :=
  fun i j ↦ ⟨⟨g i j, rfl⟩, ⟨q i j, rfl⟩, ⟨w i j, rfl⟩⟩

/-- Every absorbing game constructed via `ofStarred` has deterministic transitions. -/
theorem isDeterministic_ofStarred (A : Matrix I J ℝ) (star : Matrix I J Bool) :
    (ofStarred A star).IsDeterministic := fun i j ↦ by
  simp only [ofStarred_q, Matrix.of_apply]; cases star i j <;> simp

/-- Every absorbing game constructed via `ofStarred` is a starred matrix game. -/
theorem isStarred_ofStarred (A : Matrix I J ℝ) (star : Matrix I J Bool) :
    (ofStarred A star).IsStarred := ⟨isDeterministic_ofStarred A star, rfl⟩

/-- A starred matrix game `ofStarred A star` is rational when every entry of $A$ is rational. -/
theorem isRational_ofStarred {A : Matrix I J ℝ} (star : Matrix I J Bool)
    (hA : ∀ i j, A i j ∈ Set.range ((↑) : ℚ → ℝ)) : (ofStarred A star).IsRational := fun i j ↦ by
  refine ⟨hA i j, ?_, hA i j⟩; simp only [ofStarred_q, Matrix.of_apply]
  cases star i j <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- Symmetry predicate $g^\top = g$, $q^\top = q$, $w^\top = w$ on a square absorbing game. -/
def IsSymmetric (G : AbsorbingGame I I) : Prop := G.g.IsSymm ∧ G.q.IsSymm ∧ G.w.IsSymm

lemma isSymmetric_def (G : AbsorbingGame I I) :
    G.IsSymmetric = (G.g.IsSymm ∧ G.q.IsSymm ∧ G.w.IsSymm) := by rfl

@[grind =] lemma isSymmetric_iff {G : AbsorbingGame I I} :
    G.IsSymmetric ↔ G.g.IsSymm ∧ G.q.IsSymm ∧ G.w.IsSymm := Iff.rfl

/-- Affine payoff scaling $G_{a, b} = (a g + b \mathbf{1}, q, a w + b \mathbf{1})$. -/
def affineScale (G : AbsorbingGame I J) (a b : ℝ) : AbsorbingGame I J :=
  ⟨a • G.g + Matrix.of (fun _ _ ↦ b), G.q, a • G.w + Matrix.of (fun _ _ ↦ b),
    G.q_nonneg, G.q_le_one⟩

lemma affineScale_def (G : AbsorbingGame I J) (a b : ℝ) :
    G.affineScale a b = ⟨a • G.g + Matrix.of (fun _ _ ↦ b), G.q,
      a • G.w + Matrix.of (fun _ _ ↦ b), G.q_nonneg, G.q_le_one⟩ := by rfl

@[simp, grind =] lemma affineScale_g (G : AbsorbingGame I J) (a b : ℝ) :
    (G.affineScale a b).g = a • G.g + Matrix.of (fun _ _ ↦ b) := by rfl

@[simp, grind =] lemma affineScale_q (G : AbsorbingGame I J) (a b : ℝ) :
    (G.affineScale a b).q = G.q := by rfl

@[simp, grind =] lemma affineScale_w (G : AbsorbingGame I J) (a b : ℝ) :
    (G.affineScale a b).w = a • G.w + Matrix.of (fun _ _ ↦ b) := by rfl

/-- Role-swapping transpose-negation $G^\sharp = (-g^\top, q^\top, -w^\top)$ on $J \times I$. -/
def transposeNeg (G : AbsorbingGame I J) : AbsorbingGame J I :=
  ⟨-G.g.transpose, G.q.transpose, -G.w.transpose, fun j i ↦ G.q_nonneg i j,
    fun j i ↦ G.q_le_one i j⟩

lemma transposeNeg_def (G : AbsorbingGame I J) :
    G.transposeNeg = ⟨-G.g.transpose, G.q.transpose, -G.w.transpose,
      fun j i ↦ G.q_nonneg i j, fun j i ↦ G.q_le_one i j⟩ := by rfl

@[simp, grind =] lemma transposeNeg_g (G : AbsorbingGame I J) :
    G.transposeNeg.g = -G.g.transpose := by rfl

@[simp, grind =] lemma transposeNeg_q (G : AbsorbingGame I J) :
    G.transposeNeg.q = G.q.transpose := by rfl

@[simp, grind =] lemma transposeNeg_w (G : AbsorbingGame I J) :
    G.transposeNeg.w = -G.w.transpose := by rfl

@[simp, grind =] lemma transposeNeg_transposeNeg (G : AbsorbingGame I J) :
    G.transposeNeg.transposeNeg = G := by ext <;> simp

/-- For a symmetric square absorbing game, scaling by $(-1, 0)$ coincides with `transposeNeg`. -/
lemma IsSymmetric.affineScale_neg_one_zero {G : AbsorbingGame I I} (hG : G.IsSymmetric) :
    G.affineScale (-1) 0 = G.transposeNeg := by
  ext i j <;> simp [hG.1.apply i j, hG.2.1.apply i j, hG.2.2.apply i j]

end Basic
end AbsorbingGame

/-! ### 2. Row-maximizing / column-minimizing matrix game interface -/

section MatrixGameRowMax

open Convexity Finset Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Row-maximizing, column-minimizing value $\mathrm{val}(M)$ of a finite matrix game $M$. -/
noncomputable def matrixRowMaxVal (M : Matrix I J ℝ) : ℝ :=
  GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff M.transpose)

lemma matrixRowMaxVal_def (M : Matrix I J ℝ) :
    matrixRowMaxVal M =
      GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff M.transpose) := by
  rfl

/-- Mixed saddle-point predicate for $M$ (row player $x$ maximizing, column player $y$
minimizing). -/
def IsMatrixGameSaddle (M : Matrix I J ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) : Prop :=
  IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff M.transpose) y x

lemma isMatrixGameSaddle_def (M : Matrix I J ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    IsMatrixGameSaddle M x y =
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff M.transpose) y x := by
  rfl

@[simp, grind =]
lemma matrixBilinearPayoff_transpose_apply (M : Matrix I J ℝ) (y : StdSimplex ℝ J)
    (x : StdSimplex ℝ I) :
    GameTheory.matrixBilinearPayoff M.transpose y x =
      ∑ i, ∑ j, x.weights i * M i j * y.weights j := by
  have h := GameTheory.matrixBilinearPayoff_apply M.transpose y x
  rw [h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.transpose_apply]; ring

@[grind =]
lemma isMatrixGameSaddle_iff {M : Matrix I J ℝ} {x : StdSimplex ℝ I} {y : StdSimplex ℝ J} :
    IsMatrixGameSaddle M x y ↔ ∀ (x' : StdSimplex ℝ I) (y' : StdSimplex ℝ J),
      (∑ i, ∑ j, x'.weights i * M i j * y.weights j) ≤
        ∑ i, ∑ j, x.weights i * M i j * y'.weights j := by
  rw [isMatrixGameSaddle_def, IsSaddlePointOn]
  refine ⟨fun h x' y' ↦ ?_, fun h y' _ x' _ ↦ ?_⟩
  · simpa only [matrixBilinearPayoff_transpose_apply] using
      h y' (Set.mem_univ y') x' (Set.mem_univ x')
  · simpa only [matrixBilinearPayoff_transpose_apply] using h x' y'

/-- At any mixed saddle point $(x, y)$ of $M$, both `matrixRowMaxVal M` and the dual minimax value
equal $\sum_{i, j} x_i M_{ij} y_j$. -/
theorem matrixRowMaxVal_eq_of_isMatrixGameSaddle {M : Matrix I J ℝ} {x : StdSimplex ℝ I}
    {y : StdSimplex ℝ J} (h : IsMatrixGameSaddle M x y) :
    matrixRowMaxVal M = ∑ i, ∑ j, x.weights i * M i j * y.weights j ∧
      (∑ i, ∑ j, x.weights i * M i j * y.weights j) =
        GameTheory.minimaxValue Set.univ Set.univ
          (GameTheory.matrixBilinearPayoff M.transpose) := by
  have hv := GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn h
  rwa [← matrixRowMaxVal_def, matrixBilinearPayoff_transpose_apply] at hv

/-- Pure-column reduction for Player $2$'s best-response infimum against $x \in \Delta_I$. -/
theorem sInf_matrixBilinearPayoff_transpose_eq_inf' [Nonempty J] (M : Matrix I J ℝ)
    (x : StdSimplex ℝ I) :
    sInf ((fun y ↦ GameTheory.matrixBilinearPayoff M.transpose y x) '' Set.univ) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i, x.weights i * M i j) := by
  have h := GameTheory.sInf_matrixBilinearPayoff_eq_inf' M.transpose x; rw [h]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.transpose_apply, mul_comm]

/-- Pure-row reduction for Player $1$'s best-response supremum against $y \in \Delta_J$. -/
theorem sSup_matrixBilinearPayoff_transpose_eq_sup' [Nonempty I] (M : Matrix I J ℝ)
    (y : StdSimplex ℝ J) :
    sSup ((fun x ↦ GameTheory.matrixBilinearPayoff M.transpose y x) '' Set.univ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, M i j * y.weights j) := by
  have h := GameTheory.sSup_matrixBilinearPayoff_eq_sup' M.transpose y; rw [h]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.transpose_apply, mul_comm]

/-- **von Neumann's minimax theorem (row-max / col-min form)** on nonempty finite action spaces. -/
theorem exists_isMatrixGameSaddle_and_val [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) :
    ∃ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J), IsMatrixGameSaddle M x y ∧
      matrixRowMaxVal M = ∑ i, ∑ j, x.weights i * M i j * y.weights j ∧
      (∑ i, ∑ j, x.weights i * M i j * y.weights j) =
        GameTheory.minimaxValue Set.univ Set.univ
          (GameTheory.matrixBilinearPayoff M.transpose) := by
  obtain ⟨y, x, hs, h₁, h₂⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff M.transpose
  rw [matrixBilinearPayoff_transpose_apply] at h₁ h₂; exact ⟨x, y, hs, h₁, h₂⟩

/-- Existence of a mixed saddle point $(x^*, y^*)$ for any finite nonempty matrix game $M$. -/
theorem exists_isMatrixGameSaddle [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) :
    ∃ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J), IsMatrixGameSaddle M x y := by
  obtain ⟨x, y, hs, -, -⟩ := exists_isMatrixGameSaddle_and_val M; exact ⟨x, y, hs⟩

/-- Strong minimax duality for `matrixRowMaxVal M` on nonempty finite action spaces. -/
theorem matrixRowMaxVal_eq_minimaxValue [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) :
    matrixRowMaxVal M =
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff M.transpose) :=
  GameTheory.vonNeumann_minimax M.transpose

private lemma bilinear_single_right (M : I → J → ℝ) (x : StdSimplex ℝ I) (j : J) :
    (∑ i, ∑ l, x.weights i * M i l * (StdSimplex.single j).weights l) =
      ∑ i, x.weights i * M i j := by
  have h := GameTheory.matrixBilinearPayoff_single_left (Matrix.of M).transpose j x
  rw [matrixBilinearPayoff_transpose_apply] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.transpose_apply,
    Matrix.of_apply, mul_comm])

private lemma bilinear_single_left (M : I → J → ℝ) (i : I) (y : StdSimplex ℝ J) :
    (∑ k, ∑ j, (StdSimplex.single i).weights k * M k j * y.weights j) =
      ∑ j, M i j * y.weights j := by
  have h := GameTheory.matrixBilinearPayoff_single_right (Matrix.of M).transpose y i
  rw [matrixBilinearPayoff_transpose_apply] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.transpose_apply,
    Matrix.of_apply, mul_comm])

private lemma bilinear_le_of_forall_row_le {M : Matrix I J ℝ} {y : StdSimplex ℝ J} {v : ℝ}
    (hy : ∀ i : I, ∑ j, M i j * y.weights j ≤ v) (x : StdSimplex ℝ I) :
    (∑ i, ∑ j, x.weights i * M i j * y.weights j) ≤ v := by
  calc (∑ i, ∑ j, x.weights i * M i j * y.weights j)
    _ = ∑ i, x.weights i * ∑ j, M i j * y.weights j := Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ ≤ ∑ i, x.weights i * v :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy i) (x.weights_nonneg i)
    _ = v := by rw [← Finset.sum_mul, x.total_of_fintype, one_mul]

private lemma le_bilinear_of_forall_col_ge {M : Matrix I J ℝ} {x : StdSimplex ℝ I} {v : ℝ}
    (hx : ∀ j : J, v ≤ ∑ i, x.weights i * M i j) (y : StdSimplex ℝ J) :
    v ≤ ∑ i, ∑ j, x.weights i * M i j * y.weights j := by
  calc v = ∑ j, v * y.weights j := by rw [← Finset.mul_sum, y.total_of_fintype, mul_one]
    _ ≤ ∑ j, (∑ i, x.weights i * M i j) * y.weights j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hx j) (y.weights_nonneg j)
    _ = ∑ j, ∑ i, x.weights i * M i j * y.weights j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ i, ∑ j, x.weights i * M i j * y.weights j := Finset.sum_comm

/-- Pure-action security characterization of mixed saddle points and `matrixRowMaxVal M`. -/
theorem isMatrixGameSaddle_and_val_eq_iff_pure {M : Matrix I J ℝ}
    {x : StdSimplex ℝ I} {y : StdSimplex ℝ J} {v : ℝ} :
    (IsMatrixGameSaddle M x y ∧ matrixRowMaxVal M = v) ↔
      (∀ j : J, v ≤ ∑ i, x.weights i * M i j) ∧ (∀ i : I, ∑ j, M i j * y.weights j ≤ v) := by
  constructor
  · rintro ⟨hs, rfl⟩
    have hv := (matrixRowMaxVal_eq_of_isMatrixGameSaddle hs).1; rw [isMatrixGameSaddle_iff] at hs
    exact ⟨fun j ↦ hv ▸ (hs x (StdSimplex.single j)).trans_eq (bilinear_single_right M x j),
      fun i ↦ hv ▸ (bilinear_single_left M i y).symm.trans_le (hs (StdSimplex.single i) y)⟩
  · rintro ⟨hx, hy⟩
    have hs : IsMatrixGameSaddle M x y := isMatrixGameSaddle_iff.mpr fun x' y' ↦
      (bilinear_le_of_forall_row_le hy x').trans (le_bilinear_of_forall_col_ge hx y')
    exact ⟨hs, (matrixRowMaxVal_eq_of_isMatrixGameSaddle hs).1.trans
      (le_antisymm (bilinear_le_of_forall_row_le hy x) (le_bilinear_of_forall_col_ge hx y))⟩

private lemma sum_simplex_weights_mul_eq_one (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    ∑ i, ∑ j, x.weights i * y.weights j = 1 := by
  have h : (∑ i, ∑ j, x.weights i * y.weights j) = (∑ i, x.weights i) * ∑ j, y.weights j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h, x.total_of_fintype, y.total_of_fintype, one_mul]

/-- Entrywise Lipschitz bound $|\mathrm{val}(M_1) - \mathrm{val}(M_2)| \le C$ whenever
$|M_1(i, j) - M_2(i, j)| \le C$ everywhere. -/
theorem abs_matrixRowMaxVal_sub_le [Nonempty I] [Nonempty J] (M₁ M₂ : Matrix I J ℝ) {C : ℝ}
    (h : ∀ i j, |M₁ i j - M₂ i j| ≤ C) : |matrixRowMaxVal M₁ - matrixRowMaxVal M₂| ≤ C := by
  obtain ⟨x₁, y₁, hs₁, hv₁, -⟩ := exists_isMatrixGameSaddle_and_val M₁
  obtain ⟨x₂, y₂, hs₂, hv₂, -⟩ := exists_isMatrixGameSaddle_and_val M₂
  rw [isMatrixGameSaddle_iff] at hs₁ hs₂
  have hdiff : ∀ (A B : Matrix I J ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J),
      (∀ i j, A i j - B i j ≤ C) → (∑ i, ∑ j, x.weights i * A i j * y.weights j) -
        (∑ i, ∑ j, x.weights i * B i j * y.weights j) ≤ C := fun A B x y hAB ↦ by
    calc (∑ i, ∑ j, x.weights i * A i j * y.weights j) - ∑ i, ∑ j, x.weights i * B i j * y.weights j
      _ = ∑ i, ∑ j, (x.weights i * y.weights j) * (A i j - B i j) := by
          simp only [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i, ∑ j, (x.weights i * y.weights j) * C := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hAB i j)
            (mul_nonneg (x.weights_nonneg i) (y.weights_nonneg j))
      _ = C := by simp_rw [← Finset.sum_mul]; rw [sum_simplex_weights_mul_eq_one x y, one_mul]
  exact abs_le.mpr
    ⟨by linarith [hdiff M₂ M₁ x₂ y₁ fun i j ↦ by linarith [(abs_le.mp (h i j)).1],
        hs₁ x₂ y₁, hs₂ x₂ y₁],
      by linarith [hdiff M₁ M₂ x₁ y₂ fun i j ↦ (abs_le.mp (h i j)).2, hs₁ x₁ y₂, hs₂ x₁ y₂]⟩

end MatrixGameRowMax

/-! ### 3. Canonical finite-state Markov game realization and $\gamma_\lambda(x, y)$ -/

namespace AbsorbingGame

section MarkovRealization

open Convexity Finset Matrix

variable {I J : Type*}

/-- Canonical transition kernel of $G$ on `Unit ⊕ (I × J)` (`Sum.inl ()` active, `Sum.inr p`
absorbing). -/
def markovKernel [DecidableEq I] [DecidableEq J] (G : AbsorbingGame I J) :
    (Unit ⊕ (I × J)) → I → J → (Unit ⊕ (I × J)) → ℝ
  | Sum.inl (), i, j, Sum.inl () => 1 - G.q i j
  | Sum.inl (), i, j, Sum.inr p => if p = (i, j) then G.q i j else 0
  | Sum.inr _, _, _, Sum.inl () => 0
  | Sum.inr p, _, _, Sum.inr p' => if p' = p then 1 else 0

lemma markovKernel_def [DecidableEq I] [DecidableEq J] (G : AbsorbingGame I J) :
    G.markovKernel = fun s i j s' ↦ match s, s' with
      | Sum.inl (), Sum.inl () => 1 - G.q i j
      | Sum.inl (), Sum.inr p => if p = (i, j) then G.q i j else 0
      | Sum.inr _, Sum.inl () => 0
      | Sum.inr p, Sum.inr p' => if p' = p then 1 else 0 := by
  ext s i j s'; rcases s with ⟨⟩ | p <;> rcases s' with ⟨⟩ | p' <;> rfl

@[simp, grind =] lemma markovKernel_inl_inl [DecidableEq I] [DecidableEq J]
    (G : AbsorbingGame I J) (i : I) (j : J) :
    G.markovKernel (Sum.inl ()) i j (Sum.inl ()) = 1 - G.q i j := by rfl

@[simp, grind =] lemma markovKernel_inl_inr [DecidableEq I] [DecidableEq J]
    (G : AbsorbingGame I J) (i : I) (j : J) (p : I × J) :
    G.markovKernel (Sum.inl ()) i j (Sum.inr p) = if p = (i, j) then G.q i j else 0 := by rfl

@[simp, grind =] lemma markovKernel_inr_inl [DecidableEq I] [DecidableEq J]
    (G : AbsorbingGame I J) (p : I × J) (i : I) (j : J) :
    G.markovKernel (Sum.inr p) i j (Sum.inl ()) = 0 := by rfl

@[simp, grind =] lemma markovKernel_inr_inr [DecidableEq I] [DecidableEq J]
    (G : AbsorbingGame I J) (p : I × J) (i : I) (j : J) (p' : I × J) :
    G.markovKernel (Sum.inr p) i j (Sum.inr p') = if p' = p then 1 else 0 := by rfl

/-- Canonical one-step stage payoff of $G$ on `Unit ⊕ (I × J)`. -/
def markovPayoff (G : AbsorbingGame I J) : (Unit ⊕ (I × J)) → I → J → ℝ
  | Sum.inl (), i, j => G.g i j
  | Sum.inr p, _, _ => G.w p.1 p.2

lemma markovPayoff_def (G : AbsorbingGame I J) :
    G.markovPayoff = fun s i j ↦ match s with | Sum.inl () => G.g i j | Sum.inr p => G.w p.1 p.2 :=
  by ext s i j; rcases s with ⟨⟩ | p <;> rfl

@[simp, grind =] lemma markovPayoff_inl (G : AbsorbingGame I J) (i : I) (j : J) :
    G.markovPayoff (Sum.inl ()) i j = G.g i j := by rfl

@[simp, grind =] lemma markovPayoff_inr (G : AbsorbingGame I J) (p : I × J) (i : I) (j : J) :
    G.markovPayoff (Sum.inr p) i j = G.w p.1 p.2 := by rfl

/-- `G.markovKernel` is a row-stochastic Markov game transition kernel on `Unit ⊕ (I × J)`. -/
theorem isMarkovGameKernel_markovKernel [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (G : AbsorbingGame I J) : IsMarkovGameKernel G.markovKernel := by
  rw [isMarkovGameKernel_iff]; intro i j; refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rcases s with ⟨⟨⟩⟩ | p <;> rcases s' with ⟨⟨⟩⟩ | p'
    · exact G.one_sub_q_nonneg i j
    · simp only [markovKernel_inl_inr]; split_ifs <;> [exact G.q_nonneg i j; norm_num]
    · norm_num
    · simp only [markovKernel_inr_inr]; split_ifs <;> norm_num
  · rcases s with ⟨⟨⟩⟩ | p <;> simp [Fintype.sum_sum_type]

/-- Expected $\lambda$-discounted payoff $\gamma_\lambda(x, y)$ from the initial active state. -/
noncomputable def discountedPayoff [Fintype I] [Fintype J] (G : AbsorbingGame I J) (lam : ℝ)
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) : ℝ :=
  (lam * ∑ i, ∑ j, x.weights i * G.g i j * y.weights j +
      (1 - lam) * ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) /
    (lam + (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j)

lemma discountedPayoff_def [Fintype I] [Fintype J] (G : AbsorbingGame I J) (lam : ℝ)
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    G.discountedPayoff lam x y = (lam * ∑ i, ∑ j, x.weights i * G.g i j * y.weights j +
        (1 - lam) * ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) /
      (lam + (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j) := by rfl

@[grind =] lemma discountedPayoff_single_right [Fintype I] [Fintype J] (G : AbsorbingGame I J)
    (lam : ℝ) (x : StdSimplex ℝ I) (j : J) :
    G.discountedPayoff lam x (StdSimplex.single j) =
      (lam * ∑ i, x.weights i * G.g i j + (1 - lam) * ∑ i, x.weights i * (G.q i j * G.w i j)) /
        (lam + (1 - lam) * ∑ i, x.weights i * G.q i j) := by
  rw [discountedPayoff_def, bilinear_single_right G.g x j,
    bilinear_single_right (fun i j ↦ G.q i j * G.w i j) x j,
    bilinear_single_right G.q x j]

@[grind =] lemma discountedPayoff_single_left [Fintype I] [Fintype J] (G : AbsorbingGame I J)
    (lam : ℝ) (i : I) (y : StdSimplex ℝ J) :
    G.discountedPayoff lam (StdSimplex.single i) y =
      (lam * ∑ j, G.g i j * y.weights j + (1 - lam) * ∑ j, (G.q i j * G.w i j) * y.weights j) /
        (lam + (1 - lam) * ∑ j, G.q i j * y.weights j) := by
  rw [discountedPayoff_def, bilinear_single_left G.g i y,
    bilinear_single_left (fun i j ↦ G.q i j * G.w i j) i y,
    bilinear_single_left G.q i y]

/-- Expected one-step absorption probability $\sum_{i, j} x_i q_{ij} y_j$ is nonnegative. -/
lemma sum_q_nonneg [Fintype I] [Fintype J] (G : AbsorbingGame I J) (x : StdSimplex ℝ I)
    (y : StdSimplex ℝ J) : 0 ≤ ∑ i, ∑ j, x.weights i * G.q i j * y.weights j :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (x.weights_nonneg i) (G.q_nonneg i j)) (y.weights_nonneg j)

/-- Expected one-step absorption probability $\sum_{i, j} x_i q_{ij} y_j$ is at most $1$. -/
lemma sum_q_le_one [Fintype I] [Fintype J] (G : AbsorbingGame I J) (x : StdSimplex ℝ I)
    (y : StdSimplex ℝ J) : (∑ i, ∑ j, x.weights i * G.q i j * y.weights j) ≤ 1 :=
  (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.q_le_one i j) (x.weights_nonneg i)) (y.weights_nonneg j)).trans_eq
    (by simp only [mul_one, sum_simplex_weights_mul_eq_one x y])

/-- For $\lambda \in (0, 1]$, the denominator of `discountedPayoff` is at least $\lambda$. -/
theorem le_discountedPayoff_denom [Fintype I] [Fintype J] (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    lam ≤ lam + (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hlam.2) (G.sum_q_nonneg x y))

/-- For $\lambda \in (0, 1]$, the denominator of `discountedPayoff` is at most $1$. -/
theorem discountedPayoff_denom_le_one [Fintype I] [Fintype J] (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    lam + (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j ≤ 1 := by
  have hle := mul_le_mul_of_nonneg_left (G.sum_q_le_one x y) (sub_nonneg.mpr hlam.2); linarith

/-- For $\lambda \in (0, 1]$, the denominator of `discountedPayoff` is strictly positive. -/
theorem discountedPayoff_denom_pos [Fintype I] [Fintype J] (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    0 < lam + (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j :=
  hlam.1.trans_le (G.le_discountedPayoff_denom hlam x y)

private lemma isStochasticMatrix_constRow {S A : Type*} [Fintype A] (x : StdSimplex ℝ A) :
    IsStochasticMatrix (Matrix.of fun _ : S ↦ fun a ↦ x.weights a) :=
  isStochasticMatrix_iff_forall_isProbDist.mpr fun _ ↦ isProbDist_weights x

/-- At each absorbing state `Sum.inr p`, $\lambda$ times the $(1 - \lambda)$-discounted Markov
policy value equals $w_{p_1, p_2}$. -/
theorem mul_mgRegPolicyValue_markovKernel_inr [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1)
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) (p : I × J) :
    lam * mgRegPolicyValue G.markovKernel G.markovPayoff 0 0 (1 - lam) 0
        (Matrix.of fun _ i ↦ x.weights i) (Matrix.of fun _ j ↦ y.weights j) (Sum.inr p) =
      G.w p.1 p.2 := by
  let xM : Matrix (Unit ⊕ (I × J)) I ℝ := Matrix.of fun _ i ↦ x.weights i
  let yM : Matrix (Unit ⊕ (I × J)) J ℝ := Matrix.of fun _ j ↦ y.weights j
  have hbell := mgRegPolicyValue_bellman_eq G.isMarkovGameKernel_markovKernel G.markovPayoff
    0 0 (sub_nonneg.mpr hlam.2) (sub_lt_self 1 hlam.1) 0 (x := xM) (y := yM)
    (isStochasticMatrix_constRow x) (isStochasticMatrix_constRow y) (Sum.inr p)
  have hcost : mgPolicyCost G.markovPayoff xM yM (Sum.inr p) = G.w p.1 p.2 := by
    simp only [mgPolicyCost_apply, xM, yM, Matrix.of_apply, markovPayoff_inr, ← Finset.sum_mul,
      sum_simplex_weights_mul_eq_one x y, one_mul]
  have htrans : ∀ s', mgPolicyTransitionMatrix G.markovKernel xM yM (Sum.inr p) s' =
      if s' = Sum.inr p then 1 else 0 := fun s' ↦ by
    rcases s' with ⟨⟨⟩⟩ | p'
    · simp [mgPolicyTransitionMatrix_apply, xM, yM]
    · simp only [mgPolicyTransitionMatrix_apply, xM, yM, Matrix.of_apply, markovKernel_inr_inr,
        Sum.inr.injEq, ← Finset.sum_mul, sum_simplex_weights_mul_eq_one x y, one_mul]
  simp only [hcost, zero_mul, add_zero, htrans, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hbell; linarith

/-- **Markov game realization bridge**: for $\lambda \in (0, 1]$, $\lambda$ times the
$(1 - \lambda)$-discounted Markov policy value at `Sum.inl ()` equals
`G.discountedPayoff lam x y`. -/
theorem mul_mgRegPolicyValue_markovKernel_inl [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1)
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    lam * mgRegPolicyValue G.markovKernel G.markovPayoff 0 0 (1 - lam) 0
        (Matrix.of fun _ i ↦ x.weights i) (Matrix.of fun _ j ↦ y.weights j) (Sum.inl ()) =
      G.discountedPayoff lam x y := by
  let xM : Matrix (Unit ⊕ (I × J)) I ℝ := Matrix.of fun _ i ↦ x.weights i
  let yM : Matrix (Unit ⊕ (I × J)) J ℝ := Matrix.of fun _ j ↦ y.weights j
  let V := mgRegPolicyValue G.markovKernel G.markovPayoff 0 0 (1 - lam) 0 xM yM
  have hbell := mgRegPolicyValue_bellman_eq G.isMarkovGameKernel_markovKernel G.markovPayoff
    0 0 (sub_nonneg.mpr hlam.2) (sub_lt_self 1 hlam.1) 0 (x := xM) (y := yM)
    (isStochasticMatrix_constRow x) (isStochasticMatrix_constRow y) (Sum.inl ())
  change V (Sum.inl ()) = _ at hbell
  have hcost : mgPolicyCost G.markovPayoff xM yM (Sum.inl ()) =
      ∑ i, ∑ j, x.weights i * G.g i j * y.weights j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [xM, yM, Matrix.of_apply, markovPayoff_inl]; ring
  have htrans₀ : mgPolicyTransitionMatrix G.markovKernel xM yM (Sum.inl ()) (Sum.inl ()) =
      1 - ∑ i, ∑ j, x.weights i * G.q i j * y.weights j := by
    simp only [mgPolicyTransitionMatrix_apply, xM, yM, Matrix.of_apply, markovKernel_inl_inl]
    have hsub : (∑ i, ∑ j, x.weights i * y.weights j * (1 - G.q i j)) =
        (∑ i, ∑ j, x.weights i * y.weights j) - ∑ i, ∑ j, x.weights i * G.q i j * y.weights j := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub, sum_simplex_weights_mul_eq_one x y]
  have htrans_inr : ∀ p : I × J,
      mgPolicyTransitionMatrix G.markovKernel xM yM (Sum.inl ()) (Sum.inr p) =
        x.weights p.1 * G.q p.1 p.2 * y.weights p.2 := by
    rintro ⟨i₀, j₀⟩
    simp only [mgPolicyTransitionMatrix_apply, xM, yM, Matrix.of_apply, markovKernel_inl_inr,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp; ring
      · intro j _ hj; simp [hj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
    · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  rw [mgPolicyCost_apply] at hcost
  rw [Fintype.sum_sum_type, Fintype.sum_unique, mgPolicyCost_apply, hcost, zero_mul, add_zero,
    htrans₀] at hbell; simp only [htrans_inr] at hbell
  have hsum_lam : lam * ((1 - lam) * ∑ p : I × J,
      x.weights p.1 * G.q p.1 p.2 * y.weights p.2 * V (Sum.inr p)) =
      (1 - lam) * ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j := by
    have h1 : (∑ p : I × J, x.weights p.1 * G.q p.1 p.2 * y.weights p.2 * (lam * V (Sum.inr p))) =
        ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j := by
      have hmulp : ∀ p : I × J, lam * V (Sum.inr p) = G.w p.1 p.2 :=
        G.mul_mgRegPolicyValue_markovKernel_inr hlam x y
      simp_rw [hmulp]; rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [discountedPayoff_def, eq_div_iff (G.discountedPayoff_denom_pos hlam x y).ne', mul_comm]
  linarith [congr_arg (lam * ·) hbell]

end MarkovRealization

/-! ### 4. Auxiliary matrix $W_\lambda(z)$, discounted value $v_\lambda$, and continuity -/

section AuxMatrixRaw

variable {I J : Type*}

/-- Attia--Oliu-Barton auxiliary matrix $W_\lambda(z)_{ij} = \lambda g_{ij} +
(1 - \lambda) q_{ij} w_{ij} - z(\lambda + (1 - \lambda) q_{ij})$. -/
def auxMatrix (G : AbsorbingGame I J) (lam z : ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦
    lam * G.g i j + (1 - lam) * G.q i j * G.w i j - z * (lam + (1 - lam) * G.q i j)

lemma auxMatrix_def (G : AbsorbingGame I J) (lam z : ℝ) :
    G.auxMatrix lam z = Matrix.of fun i j ↦
      lam * G.g i j + (1 - lam) * G.q i j * G.w i j - z * (lam + (1 - lam) * G.q i j) := by rfl

@[simp, grind =] lemma auxMatrix_apply (G : AbsorbingGame I J) (lam z : ℝ) (i : I) (j : J) :
    G.auxMatrix lam z i j =
      lam * G.g i j + (1 - lam) * G.q i j * G.w i j - z * (lam + (1 - lam) * G.q i j) := by rfl

end AuxMatrixRaw

section AuxMatrixFintype

open Convexity Finset Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Fundamental bilinear factorization of `G.auxMatrix lam z` for $\lambda \in (0, 1]$. -/
theorem matrixBilinearPayoff_auxMatrix_transpose (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (z : ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    GameTheory.matrixBilinearPayoff (G.auxMatrix lam z).transpose y x =
      (lam + (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j) *
        (G.discountedPayoff lam x y - z) := by
  have hden := (G.discountedPayoff_denom_pos hlam x y).ne'
  rw [matrixBilinearPayoff_transpose_apply, discountedPayoff_def, mul_sub, mul_div_cancel₀ _ hden]
  have hsum : (∑ i, ∑ j, x.weights i * G.auxMatrix lam z i j * y.weights j) =
      (lam * ∑ i, ∑ j, x.weights i * G.g i j * y.weights j +
        (1 - lam) * ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) -
      z * (lam * ∑ i, ∑ j, x.weights i * y.weights j +
        (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j) := by
    simp only [auxMatrix_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sum_simplex_weights_mul_eq_one x y]; ring

private lemma auxMatrix_bilinear_nonpos_iff (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (z : ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    (∑ i, ∑ j, x.weights i * G.auxMatrix lam z i j * y.weights j) ≤ 0 ↔
      G.discountedPayoff lam x y ≤ z := by
  have hfac := G.matrixBilinearPayoff_auxMatrix_transpose hlam z x y
  rw [matrixBilinearPayoff_transpose_apply] at hfac
  have hpos := G.discountedPayoff_denom_pos hlam x y
  rw [hfac, mul_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ sub_nonpos.mp h2) (fun ⟨h1, _⟩ ↦ by linarith),
    fun h ↦ Or.inl ⟨hpos.le, sub_nonpos.mpr h⟩⟩

private lemma auxMatrix_bilinear_nonneg_iff (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (z : ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    0 ≤ (∑ i, ∑ j, x.weights i * G.auxMatrix lam z i j * y.weights j) ↔
      z ≤ G.discountedPayoff lam x y := by
  have hfac := G.matrixBilinearPayoff_auxMatrix_transpose hlam z x y
  rw [matrixBilinearPayoff_transpose_apply] at hfac
  have hpos := G.discountedPayoff_denom_pos hlam x y
  rw [hfac, mul_nonneg_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ sub_nonneg.mp h2) (fun ⟨h1, _⟩ ↦ by linarith),
    fun h ↦ Or.inl ⟨hpos.le, sub_nonneg.mpr h⟩⟩

/-- Discounted value $v_\lambda(G) = \sup_{x \in \Delta_I} \inf_{y \in \Delta_J}
\gamma_\lambda(x, y)$ of a finite absorbing game. -/
noncomputable def discountedValue (G : AbsorbingGame I J) (lam : ℝ) : ℝ :=
  GameTheory.maximinValue Set.univ Set.univ (fun y x ↦ G.discountedPayoff lam x y)

lemma discountedValue_def (G : AbsorbingGame I J) (lam : ℝ) :
    G.discountedValue lam =
      GameTheory.maximinValue Set.univ Set.univ (fun y x ↦ G.discountedPayoff lam x y) := by rfl

/-- Stationary saddle-point optimality predicate for $\gamma_\lambda$ on $\Delta_I \times
\Delta_J$. -/
def IsOptimalStationary (G : AbsorbingGame I J) (lam : ℝ) (x : StdSimplex ℝ I)
    (y : StdSimplex ℝ J) : Prop :=
  IsSaddlePointOn Set.univ Set.univ (fun y x ↦ G.discountedPayoff lam x y) y x

lemma isOptimalStationary_def (G : AbsorbingGame I J) (lam : ℝ) (x : StdSimplex ℝ I)
    (y : StdSimplex ℝ J) :
    G.IsOptimalStationary lam x y =
      IsSaddlePointOn Set.univ Set.univ (fun y x ↦ G.discountedPayoff lam x y) y x := by rfl

@[grind =]
lemma isOptimalStationary_iff {G : AbsorbingGame I J} {lam : ℝ} {x : StdSimplex ℝ I}
    {y : StdSimplex ℝ J} :
    G.IsOptimalStationary lam x y ↔ ∀ (x' : StdSimplex ℝ I) (y' : StdSimplex ℝ J),
      G.discountedPayoff lam x' y ≤ G.discountedPayoff lam x y' := by
  rw [isOptimalStationary_def, IsSaddlePointOn]
  exact ⟨fun h x' y' ↦ h y' (Set.mem_univ y') x' (Set.mem_univ x'), fun h y' _ x' _ ↦ h x' y'⟩

/-- At any optimal stationary pair $(x, y)$, `G.discountedPayoff lam x y` equals both
`G.discountedValue lam` and the dual minimax value. -/
theorem discountedPayoff_eq_discountedValue_of_isOptimalStationary (G : AbsorbingGame I J)
    {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) {x : StdSimplex ℝ I} {y : StdSimplex ℝ J}
    (hs : G.IsOptimalStationary lam x y) :
    G.discountedPayoff lam x y = G.discountedValue lam ∧ G.discountedValue lam =
      GameTheory.minimaxValue Set.univ Set.univ (fun y x ↦ G.discountedPayoff lam x y) := by
  have hcont : Continuous (Function.uncurry (fun y x ↦ G.discountedPayoff lam x y)) := by
    change Continuous (fun yx : StdSimplex ℝ J × StdSimplex ℝ I ↦
      (lam * ∑ i, ∑ j, yx.2.weights i * G.g i j * yx.1.weights j +
        (1 - lam) * ∑ i, ∑ j, yx.2.weights i * (G.q i j * G.w i j) * yx.1.weights j) /
      (lam + (1 - lam) * ∑ i, ∑ j, yx.2.weights i * G.q i j * yx.1.weights j))
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun yx ↦ (G.discountedPayoff_denom_pos hlam yx.2 yx.1).ne'
  have hv := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    isCompact_univ isCompact_univ hcont.continuousOn (Set.mem_univ y) (Set.mem_univ x) hs
  rw [← discountedValue_def] at hv; exact ⟨hv.1.symm, hv.1.trans hv.2⟩

/-- Pure-column reduction for Player $2$'s best-response infimum of $\gamma_\lambda(x, \cdot)$. -/
theorem sInf_discountedPayoff_eq_inf' [Nonempty J] (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (x : StdSimplex ℝ I) :
    sInf ((fun y ↦ G.discountedPayoff lam x y) '' Set.univ) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ G.discountedPayoff lam x (StdSimplex.single j)) := by
  let m := Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ G.discountedPayoff lam x (StdSimplex.single j))
  have hm_col : ∀ j : J, 0 ≤ ∑ i, x.weights i * G.auxMatrix lam m i j := fun j ↦ by
    rw [← bilinear_single_right (G.auxMatrix lam m) x j, G.auxMatrix_bilinear_nonneg_iff hlam m]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have hm_le : ∀ y : StdSimplex ℝ J, m ≤ G.discountedPayoff lam x y := fun y ↦
    (G.auxMatrix_bilinear_nonneg_iff hlam m x y).mp (le_bilinear_of_forall_col_ge hm_col y)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ G.discountedPayoff lam x (StdSimplex.single j))
  refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ Set.univ_nonempty) ?_)
  · exact (csInf_le ⟨m, by rintro _ ⟨y, -, rfl⟩; exact hm_le y⟩
      (Set.mem_image_of_mem _ (Set.mem_univ (StdSimplex.single j₀)))).trans_eq hj₀.symm
  · rintro _ ⟨y, -, rfl⟩; exact hm_le y

/-- Pure-row reduction for Player $1$'s best-response supremum of $\gamma_\lambda(\cdot, y)$. -/
theorem sSup_discountedPayoff_eq_sup' [Nonempty I] (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (y : StdSimplex ℝ J) :
    sSup ((fun x ↦ G.discountedPayoff lam x y) '' Set.univ) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ G.discountedPayoff lam (StdSimplex.single i) y) := by
  let M := Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ G.discountedPayoff lam (StdSimplex.single i) y)
  have hM_row : ∀ i : I, ∑ j, G.auxMatrix lam M i j * y.weights j ≤ 0 := fun i ↦ by
    rw [← bilinear_single_left (G.auxMatrix lam M) i y, G.auxMatrix_bilinear_nonpos_iff hlam M]
    exact Finset.le_sup' (fun i' ↦ G.discountedPayoff lam (StdSimplex.single i') y)
      (Finset.mem_univ i)
  have hle_M : ∀ x : StdSimplex ℝ I, G.discountedPayoff lam x y ≤ M := fun x ↦
    (G.auxMatrix_bilinear_nonpos_iff hlam M x y).mp (bilinear_le_of_forall_row_le hM_row x)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ G.discountedPayoff lam (StdSimplex.single i) y)
  refine le_antisymm (csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_) ?_
  · rintro _ ⟨x, -, rfl⟩; exact hle_M x
  · exact hi₀.trans_le (le_csSup ⟨M, by rintro _ ⟨x, -, rfl⟩; exact hle_M x⟩
      (Set.mem_image_of_mem _ (Set.mem_univ (StdSimplex.single i₀))))

/-- Row-player pure-column security formula $v_\lambda(G) = \sup_{x \in \Delta_I}
\min_{j \in J} \gamma_\lambda(x, e_j)$. -/
theorem discountedValue_eq_sSup_inf' [Nonempty J] (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) :
    G.discountedValue lam = sSup ((fun x : StdSimplex ℝ I ↦
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ G.discountedPayoff lam x (StdSimplex.single j))) '' Set.univ) := by
  rw [discountedValue_def, GameTheory.maximinValue_def]; congr 1; ext v; simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, hv⟩ ↦ ⟨x, hx, (G.sInf_discountedPayoff_eq_inf' hlam x).symm.trans hv⟩,
    fun ⟨x, hx, hv⟩ ↦ ⟨x, hx, (G.sInf_discountedPayoff_eq_inf' hlam x).trans hv⟩⟩

/-- Affine payoff scaling of $\gamma_\lambda(x, y)$ for $\lambda \in (0, 1]$ and
$a, b \in \mathbb{R}$. -/
theorem discountedPayoff_affineScale (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1)
    (a b : ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    (G.affineScale a b).discountedPayoff lam x y = a * G.discountedPayoff lam x y + b := by
  let z := G.discountedPayoff lam x y
  have haux : (G.affineScale a b).auxMatrix lam (a * z + b) = a • G.auxMatrix lam z := by
    ext i j; simp only [auxMatrix_apply, affineScale_g, affineScale_q, affineScale_w,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]; ring
  have h₁ := (G.affineScale a b).matrixBilinearPayoff_auxMatrix_transpose hlam (a * z + b) x y
  have h₂ := G.matrixBilinearPayoff_auxMatrix_transpose hlam z x y
  rw [haux, matrixBilinearPayoff_transpose_apply] at h₁
  rw [matrixBilinearPayoff_transpose_apply, sub_self, mul_zero] at h₂
  have hzero : (∑ i, ∑ j, x.weights i * (a • G.auxMatrix lam z) i j * y.weights j) = 0 := by
    have : (∑ i, ∑ j, x.weights i * (a • G.auxMatrix lam z) i j * y.weights j) =
        a * ∑ i, ∑ j, x.weights i * G.auxMatrix lam z i j * y.weights j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [this, h₂, mul_zero]
  rw [hzero, affineScale_q] at h₁
  have hden := (G.discountedPayoff_denom_pos hlam x y).ne'
  rcases mul_eq_zero.mp h₁.symm with hbad | hsub
  · exact False.elim (hden hbad)
  · exact sub_eq_zero.mp hsub

/-- Transpose-negation payoff identity $\gamma_\lambda^{G^\sharp}(y, x) =
-\gamma_\lambda^G(x, y)$. -/
@[simp, grind =]
theorem discountedPayoff_transposeNeg (G : AbsorbingGame I J) (lam : ℝ) (x : StdSimplex ℝ I)
    (y : StdSimplex ℝ J) :
    G.transposeNeg.discountedPayoff lam y x = -G.discountedPayoff lam x y := by
  rw [discountedPayoff_def, discountedPayoff_def]
  have hswap : ∀ M : Matrix I J ℝ, (∑ j, ∑ i, y.weights j * M i j * x.weights i) =
      ∑ i, ∑ j, x.weights i * M i j * y.weights j := fun M ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg : (∑ j, ∑ i, y.weights j * G.transposeNeg.g j i * x.weights i) =
      -(∑ i, ∑ j, x.weights i * G.g i j * y.weights j) := by
    simp only [transposeNeg_g, Matrix.neg_apply, Matrix.transpose_apply, mul_neg, neg_mul,
      Finset.sum_neg_distrib, hswap G.g]
  have hqw : (∑ j, ∑ i, y.weights j * (G.transposeNeg.q j i * G.transposeNeg.w j i) *
      x.weights i) = -(∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) := by
    simp only [transposeNeg_q, transposeNeg_w, Matrix.neg_apply, Matrix.transpose_apply,
      mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact congr_arg Neg.neg (hswap (Matrix.of fun i j ↦ G.q i j * G.w i j))
  rw [hg, hqw, show (∑ j, ∑ i, y.weights j * G.transposeNeg.q j i * x.weights i) =
    ∑ i, ∑ j, x.weights i * G.q i j * y.weights j from hswap G.q, ← neg_div]; congr 1; ring

/-- Equivalence between stationary saddle points of $\gamma_\lambda$ with value $z$ and mixed
saddle points of $W_\lambda(z)$ with zero matrix value. -/
theorem isOptimalStationary_and_discountedPayoff_eq_iff (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (z : ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    (G.IsOptimalStationary lam x y ∧ G.discountedPayoff lam x y = z) ↔
      (IsMatrixGameSaddle (G.auxMatrix lam z) x y ∧ matrixRowMaxVal (G.auxMatrix lam z) = 0) := by
  constructor
  · rintro ⟨hs, rfl⟩; rw [isOptimalStationary_iff] at hs
    have hxy0 := le_antisymm ((G.auxMatrix_bilinear_nonpos_iff hlam _ x y).mpr le_rfl)
      ((G.auxMatrix_bilinear_nonneg_iff hlam _ x y).mpr le_rfl)
    have hms : IsMatrixGameSaddle (G.auxMatrix lam (G.discountedPayoff lam x y)) x y :=
      isMatrixGameSaddle_iff.mpr fun x' y' ↦
        ((G.auxMatrix_bilinear_nonpos_iff hlam _ x' y).mpr (hs x' y)).trans
          ((G.auxMatrix_bilinear_nonneg_iff hlam _ x y').mpr (hs x y'))
    exact ⟨hms, (matrixRowMaxVal_eq_of_isMatrixGameSaddle hms).1.trans hxy0⟩
  · rintro ⟨hms, hval⟩
    have hxy0 := (matrixRowMaxVal_eq_of_isMatrixGameSaddle hms).1.symm.trans hval
    rw [isMatrixGameSaddle_iff] at hms
    exact ⟨isOptimalStationary_iff.mpr fun x' y' ↦
        ((G.auxMatrix_bilinear_nonpos_iff hlam z x' y).mp ((hms x' y).trans_eq hxy0)).trans
          ((G.auxMatrix_bilinear_nonneg_iff hlam z x y').mp (hxy0.symm.trans_le (hms x y'))),
      le_antisymm ((G.auxMatrix_bilinear_nonpos_iff hlam z x y).mp hxy0.le)
        ((G.auxMatrix_bilinear_nonneg_iff hlam z x y).mp hxy0.ge)⟩

end AuxMatrixFintype

section AuxMatrixNonempty

open Convexity Finset Matrix

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Two-sided slope bounds on $z \mapsto \mathrm{val}(W_\lambda(z))$ for $z_1 \le z_2$ and
$\lambda \in (0, 1]$. -/
theorem matrixRowMaxVal_auxMatrix_sub_bounds (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    -(z₂ - z₁) ≤ matrixRowMaxVal (G.auxMatrix lam z₂) - matrixRowMaxVal (G.auxMatrix lam z₁) ∧
      matrixRowMaxVal (G.auxMatrix lam z₂) - matrixRowMaxVal (G.auxMatrix lam z₁) ≤
        -lam * (z₂ - z₁) := by
  obtain ⟨x₁, y₁, hs₁, hv₁, -⟩ := exists_isMatrixGameSaddle_and_val (G.auxMatrix lam z₁)
  obtain ⟨x₂, y₂, hs₂, hv₂, -⟩ := exists_isMatrixGameSaddle_and_val (G.auxMatrix lam z₂)
  rw [isMatrixGameSaddle_iff] at hs₁ hs₂
  have hsub : ∀ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J),
      (∑ i, ∑ j, x.weights i * G.auxMatrix lam z₂ i j * y.weights j) -
        (∑ i, ∑ j, x.weights i * G.auxMatrix lam z₁ i j * y.weights j) =
      -(z₂ - z₁) * (lam + (1 - lam) * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j) := fun x y ↦ by
    have h₁ := G.matrixBilinearPayoff_auxMatrix_transpose hlam z₁ x y
    have h₂ := G.matrixBilinearPayoff_auxMatrix_transpose hlam z₂ x y
    rw [matrixBilinearPayoff_transpose_apply] at h₁ h₂; linarith
  refine ⟨?_, ?_⟩
  · have := hsub x₁ y₂; have := G.discountedPayoff_denom_le_one hlam x₁ y₂
    have := hs₁ x₁ y₂; have := hs₂ x₁ y₂; nlinarith [hv₁, hv₂]
  · have := hsub x₂ y₁; have := G.le_discountedPayoff_denom hlam x₂ y₁
    have := hs₁ x₂ y₁; have := hs₂ x₂ y₁; nlinarith [hv₁, hv₂]

/-- Strict antitonicity of $z \mapsto \mathrm{val}(W_\lambda(z))$ for $\lambda \in (0, 1]$. -/
theorem strictAnti_matrixRowMaxVal_auxMatrix (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) : StrictAnti (fun z ↦ matrixRowMaxVal (G.auxMatrix lam z)) :=
  fun _ _ hz ↦ by nlinarith [(G.matrixRowMaxVal_auxMatrix_sub_bounds hlam hz.le).2, hlam.1]

private lemma continuous_matrixRowMaxVal_auxMatrix (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) : Continuous (fun z ↦ matrixRowMaxVal (G.auxMatrix lam z)) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq] at hz ⊢
  refine (abs_matrixRowMaxVal_sub_le (G.auxMatrix lam z) (G.auxMatrix lam z₀) fun i j ↦ ?_).trans_lt
    hz
  have hd0 := add_nonneg hlam.1.le (mul_nonneg (sub_nonneg.mpr hlam.2) (G.q_nonneg i j))
  have hd1 : lam + (1 - lam) * G.q i j ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (G.q_le_one i j) (sub_nonneg.mpr hlam.2); linarith
  have heq : G.auxMatrix lam z i j - G.auxMatrix lam z₀ i j =
      -(z - z₀) * (lam + (1 - lam) * G.q i j) := by simp only [auxMatrix_apply]; ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hd0]; exact mul_le_of_le_one_right (abs_nonneg _) hd1

/-- Existence and uniqueness of $z^*$ satisfying $\mathrm{val}(W_\lambda(z^*)) = 0$ on $(0, 1]$. -/
theorem existsUnique_matrixRowMaxVal_auxMatrix_eq_zero (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) : ∃! z : ℝ, matrixRowMaxVal (G.auxMatrix lam z) = 0 := by
  let f : ℝ → ℝ := fun z ↦ matrixRowMaxVal (G.auxMatrix lam z)
  let b : ℝ := |f 0| / lam + 1
  have h0b : 0 ≤ b := add_nonneg (div_nonneg (abs_nonneg _) hlam.1.le) zero_le_one
  have ha0 : -b ≤ 0 := neg_nonpos.mpr h0b
  have hmul : lam * b = |f 0| + lam := by rw [mul_add, mul_div_cancel₀ _ hlam.1.ne', mul_one]
  have hfa : 0 ≤ f (-b) := by
    linarith [(G.matrixRowMaxVal_auxMatrix_sub_bounds hlam ha0).2, le_abs_self (-f 0),
      abs_neg (f 0), hlam.1]
  have hfb : f b ≤ 0 := by
    linarith [(G.matrixRowMaxVal_auxMatrix_sub_bounds hlam h0b).2, le_abs_self (f 0), hlam.1]
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc' (ha0.trans h0b)
    (G.continuous_matrixRowMaxVal_auxMatrix hlam).continuousOn ⟨hfb, hfa⟩
  exact ⟨z, hz, fun _ hz' ↦ (G.strictAnti_matrixRowMaxVal_auxMatrix hlam).injective
    (hz'.trans hz.symm)⟩

/-- Existence of an optimal stationary strategy pair $(x^*, y^*) \in \Delta_I \times \Delta_J$
for $\lambda \in (0, 1]$. -/
theorem exists_isOptimalStationary (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) :
    ∃ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J), G.IsOptimalStationary lam x y := by
  obtain ⟨z, hz, -⟩ := G.existsUnique_matrixRowMaxVal_auxMatrix_eq_zero hlam
  obtain ⟨x, y, hms⟩ := exists_isMatrixGameSaddle (G.auxMatrix lam z)
  exact ⟨x, y, ((G.isOptimalStationary_and_discountedPayoff_eq_iff hlam z x y).mpr ⟨hms, hz⟩).1⟩

/-- Strong minimax duality for `G.discountedValue lam` on $\Delta_I \times \Delta_J$. -/
theorem discountedValue_eq_minimaxValue (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) :
    G.discountedValue lam =
      GameTheory.minimaxValue Set.univ Set.univ (fun y x ↦ G.discountedPayoff lam x y) := by
  obtain ⟨x, y, hs⟩ := G.exists_isOptimalStationary hlam
  exact (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs).2

/-- Unique root characterization $\mathrm{val}(W_\lambda(z)) = 0 \iff z = v_\lambda(G)$ on
$(0, 1]$. -/
theorem matrixRowMaxVal_auxMatrix_eq_zero_iff (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) {z : ℝ} :
    matrixRowMaxVal (G.auxMatrix lam z) = 0 ↔ z = G.discountedValue lam := by
  obtain ⟨x, y, hs⟩ := G.exists_isOptimalStationary hlam
  have hzero := ((G.isOptimalStationary_and_discountedPayoff_eq_iff hlam (G.discountedValue lam)
    x y).mp ⟨hs, (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs).1⟩).2
  exact ⟨fun hz ↦ (G.strictAnti_matrixRowMaxVal_auxMatrix hlam).injective (hz.trans hzero.symm),
    fun h ↦ h ▸ hzero⟩

/-- Equivalence between optimal stationary pairs of $\gamma_\lambda$ and mixed saddle points of
$W_\lambda(v_\lambda(G))$. -/
theorem isOptimalStationary_iff_isMatrixGameSaddle_auxMatrix (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) {x : StdSimplex ℝ I} {y : StdSimplex ℝ J} :
    G.IsOptimalStationary lam x y ↔
      IsMatrixGameSaddle (G.auxMatrix lam (G.discountedValue lam)) x y := by
  have hzero := (G.matrixRowMaxVal_auxMatrix_eq_zero_iff hlam).mpr rfl
  exact ⟨fun hs ↦ ((G.isOptimalStationary_and_discountedPayoff_eq_iff hlam
      (G.discountedValue lam) x y).mp
      ⟨hs, (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs).1⟩).1,
    fun hms ↦ ((G.isOptimalStationary_and_discountedPayoff_eq_iff hlam
      (G.discountedValue lam) x y).mpr ⟨hms, hzero⟩).1⟩

/-- Column-player pure-row security formula $v_\lambda(G) = \inf_{y \in \Delta_J}
\max_{i \in I} \gamma_\lambda(e_i, y)$. -/
theorem discountedValue_eq_sInf_sup' (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) :
    G.discountedValue lam = sInf ((fun y : StdSimplex ℝ J ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ G.discountedPayoff lam (StdSimplex.single i) y)) '' Set.univ) := by
  rw [G.discountedValue_eq_minimaxValue hlam, GameTheory.minimaxValue_def]
  congr 1; ext v; simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, hv⟩ ↦ ⟨y, hy, (G.sSup_discountedPayoff_eq_sup' hlam y).symm.trans hv⟩,
    fun ⟨y, hy, hv⟩ ↦ ⟨y, hy, (G.sSup_discountedPayoff_eq_sup' hlam y).trans hv⟩⟩

/-- Any optimal stationary pair $(x^*, y^*)$ attains both pure-action security values. -/
theorem inf'_and_sup'_discountedPayoff_of_isOptimalStationary (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) {x : StdSimplex ℝ I} {y : StdSimplex ℝ J}
    (hs : G.IsOptimalStationary lam x y) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ G.discountedPayoff lam x (StdSimplex.single j)) = G.discountedValue lam ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ G.discountedPayoff lam (StdSimplex.single i) y) = G.discountedValue lam := by
  have hv := (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs).1
  rw [← G.sInf_discountedPayoff_eq_inf' hlam x, ← G.sSup_discountedPayoff_eq_sup' hlam y]
  rw [isOptimalStationary_iff] at hs
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (csInf_le ⟨G.discountedPayoff lam x y, by rintro _ ⟨y', -, rfl⟩; exact hs x y'⟩
      (Set.mem_image_of_mem _ (Set.mem_univ y))).trans_eq hv
  · refine le_csInf (Set.Nonempty.image _ Set.univ_nonempty) ?_
    rintro _ ⟨y', -, rfl⟩; exact hv.symm.trans_le (hs x y')
  · refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
    rintro _ ⟨x', -, rfl⟩; exact (hs x' y).trans_eq hv
  · exact hv.symm.trans_le
      (le_csSup ⟨G.discountedPayoff lam x y, by rintro _ ⟨x', -, rfl⟩; exact hs x' y⟩
        (Set.mem_image_of_mem _ (Set.mem_univ x)))

/-- Affine scaling law for `discountedValue` when $a \ge 0$ and $\lambda \in (0, 1]$. -/
theorem discountedValue_affineScale_of_nonneg (G : AbsorbingGame I J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (G.affineScale a b).discountedValue lam = a * G.discountedValue lam + b := by
  obtain ⟨x, y, hs⟩ := G.exists_isOptimalStationary hlam
  have hs' : (G.affineScale a b).IsOptimalStationary lam x y := isOptimalStationary_iff.mpr
    fun x' y' ↦ by
      rw [G.discountedPayoff_affineScale hlam a b x' y,
        G.discountedPayoff_affineScale hlam a b x y']
      exact add_le_add_left (mul_le_mul_of_nonneg_left (isOptimalStationary_iff.mp hs x' y') ha) b
  rw [← ((G.affineScale a b).discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs').1,
    G.discountedPayoff_affineScale hlam a b x y,
    (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs).1]

/-- Transpose-negation value law $v_\lambda(G^\sharp) = -v_\lambda(G)$ for $\lambda \in (0, 1]$. -/
theorem discountedValue_transposeNeg (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) :
    G.transposeNeg.discountedValue lam = -G.discountedValue lam := by
  obtain ⟨x, y, hs⟩ := G.exists_isOptimalStationary hlam
  have hs' : G.transposeNeg.IsOptimalStationary lam y x := isOptimalStationary_iff.mpr
    fun y' x' ↦ by
      rw [G.discountedPayoff_transposeNeg, G.discountedPayoff_transposeNeg]
      exact neg_le_neg (isOptimalStationary_iff.mp hs x' y')
  rw [← (G.transposeNeg.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs').1,
    G.discountedPayoff_transposeNeg,
    (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs).1]

/-- Uniform bound $|v_\lambda(G)| \le C$ on $(0, 1]$ whenever $|g_{ij}| \le C$ and
$|w_{ij}| \le C$. -/
theorem abs_discountedValue_le (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1)
    {C : ℝ} (hbound : ∀ i j, |G.g i j| ≤ C ∧ |G.w i j| ≤ C) : |G.discountedValue lam| ≤ C := by
  obtain ⟨x, y, hs⟩ := G.exists_isOptimalStationary hlam
  rw [← (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hs).1,
    discountedPayoff_def, abs_div, abs_of_pos (G.discountedPayoff_denom_pos hlam x y),
    div_le_iff₀ (G.discountedPayoff_denom_pos hlam x y)]
  have hg : |∑ i, ∑ j, x.weights i * G.g i j * y.weights j| ≤ C := by
    calc |∑ i, ∑ j, x.weights i * G.g i j * y.weights j|
      _ ≤ ∑ i, ∑ j, |x.weights i * G.g i j * y.weights j| :=
          (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, x.weights i * y.weights j * C := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (x.weights_nonneg i),
              abs_of_nonneg (y.weights_nonneg j), mul_right_comm]
            exact mul_le_mul_of_nonneg_left (hbound i j).1
              (mul_nonneg (x.weights_nonneg i) (y.weights_nonneg j))
      _ = C := by simp_rw [← Finset.sum_mul]; rw [sum_simplex_weights_mul_eq_one x y, one_mul]
  have hqw : |∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j| ≤
      C * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j := by
    calc |∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j|
      _ ≤ ∑ i, ∑ j, |x.weights i * (G.q i j * G.w i j) * y.weights j| :=
          (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, (x.weights i * G.q i j * y.weights j) * C := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (x.weights_nonneg i),
              abs_of_nonneg (G.q_nonneg i j), abs_of_nonneg (y.weights_nonneg j)]
            calc x.weights i * (G.q i j * |G.w i j|) * y.weights j
              _ = (x.weights i * G.q i j * y.weights j) * |G.w i j| := by ring
              _ ≤ (x.weights i * G.q i j * y.weights j) * C := mul_le_mul_of_nonneg_left
                  (hbound i j).2 (mul_nonneg (mul_nonneg (x.weights_nonneg i) (G.q_nonneg i j))
                    (y.weights_nonneg j))
      _ = C * ∑ i, ∑ j, x.weights i * G.q i j * y.weights j := by
          simp_rw [← Finset.sum_mul, mul_comm _ C]
  have htri := abs_add_le (lam * ∑ i, ∑ j, x.weights i * G.g i j * y.weights j)
    ((1 - lam) * ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j)
  rw [abs_mul, abs_mul, abs_of_pos hlam.1, abs_of_nonneg (sub_nonneg.mpr hlam.2)] at htri
  nlinarith [hlam.1, sub_nonneg.mpr hlam.2]

/-- Continuity of the discounted value $\lambda \mapsto v_\lambda(G)$ on $(0, 1]$. -/
theorem continuousOn_discountedValue (G : AbsorbingGame I J) :
    ContinuousOn G.discountedValue (Set.Ioc 0 1) := by
  intro lam₀ hlam₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let K : ℝ := ∑ i : I, ∑ j : J, (|G.g i j| + |G.w i j|)
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hK_bnd : ∀ i j, |G.g i j| ≤ K ∧ |G.w i j| ≤ K := fun i j ↦ by
    have hij : |G.g i j| + |G.w i j| ≤ K :=
      (Finset.single_le_sum (f := fun j' ↦ |G.g i j'| + |G.w i j'|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j', (|G.g i' j'| + |G.w i' j'|))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i))
    exact ⟨by linarith [abs_nonneg (G.w i j)], by linarith [abs_nonneg (G.g i j)]⟩
  have hz₀ : |G.discountedValue lam₀| ≤ K := G.abs_discountedValue_le hlam₀ hK_bnd
  have hden_pos : 0 < 8 * K + 1 := by linarith
  refine ⟨min (lam₀ / 2) (lam₀ * ε / (8 * K + 1)),
    lt_min (half_pos hlam₀.1) (div_pos (mul_pos hlam₀.1 hε) hden_pos), fun {lam} hlam hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlam_half : lam₀ / 2 < lam := by linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).1]
  have hval_diff : |matrixRowMaxVal (G.auxMatrix lam (G.discountedValue lam₀))| ≤
      |lam - lam₀| * (4 * K) := by
    have hzero₀ := (G.matrixRowMaxVal_auxMatrix_eq_zero_iff hlam₀).mpr rfl
    have hlip := abs_matrixRowMaxVal_sub_le (G.auxMatrix lam (G.discountedValue lam₀))
      (G.auxMatrix lam₀ (G.discountedValue lam₀)) (C := |lam - lam₀| * (4 * K)) fun i j ↦ by
      have heq : G.auxMatrix lam (G.discountedValue lam₀) i j -
          G.auxMatrix lam₀ (G.discountedValue lam₀) i j = (lam - lam₀) *
          ((G.g i j - G.discountedValue lam₀) - G.q i j * (G.w i j - G.discountedValue lam₀)) := by
        simp only [auxMatrix_apply]; ring
      rw [heq, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : |G.g i j - G.discountedValue lam₀| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith [(hK_bnd i j).1, hz₀])
      have h2 : |G.q i j * (G.w i j - G.discountedValue lam₀)| ≤ 2 * K := by
        rw [abs_mul, abs_of_nonneg (G.q_nonneg i j)]
        have hw0 : |G.w i j - G.discountedValue lam₀| ≤ 2 * K :=
          (abs_sub _ _).trans (by linarith [(hK_bnd i j).2, hz₀])
        nlinarith [G.q_le_one i j, G.q_nonneg i j]
      exact (abs_sub _ _).trans (by linarith)
    simpa only [hzero₀, sub_zero] using hlip
  have hslope : lam * |G.discountedValue lam - G.discountedValue lam₀| ≤
      |matrixRowMaxVal (G.auxMatrix lam (G.discountedValue lam₀))| := by
    have hzero := (G.matrixRowMaxVal_auxMatrix_eq_zero_iff hlam).mpr rfl
    rcases le_total (G.discountedValue lam) (G.discountedValue lam₀) with hle | hle
    · have hb := (G.matrixRowMaxVal_auxMatrix_sub_bounds hlam hle).2
      rw [hzero] at hb; rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [le_abs_self (-matrixRowMaxVal (G.auxMatrix lam (G.discountedValue lam₀))),
        abs_neg (matrixRowMaxVal (G.auxMatrix lam (G.discountedValue lam₀)))]
    · have hb := (G.matrixRowMaxVal_auxMatrix_sub_bounds hlam hle).2
      rw [hzero] at hb; rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [le_abs_self (matrixRowMaxVal (G.auxMatrix lam (G.discountedValue lam₀)))]
  have hstep1 : (lam₀ / 2) * |G.discountedValue lam - G.discountedValue lam₀| ≤
      |lam - lam₀| * (4 * K) := by
    nlinarith [abs_nonneg (G.discountedValue lam - G.discountedValue lam₀), hlam_half]
  have hmul : |lam - lam₀| * (8 * K + 1) < lam₀ * ε :=
    (lt_div_iff₀ hden_pos).mp (hdist.trans_le (min_le_right _ _))
  exact lt_of_mul_lt_mul_left
    (hstep1.trans_lt (by nlinarith [abs_nonneg (lam - lam₀), hlam₀.1, hε])) (half_pos hlam₀.1).le

end AuxMatrixNonempty

section SymmetricScale

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Full affine scaling law $v_\lambda(G_{a, b}) = a\,v_\lambda(G) + b$ for all $a, b \in
\mathbb{R}$ when $G$ is symmetric and $\lambda \in (0, 1]$. -/
theorem IsSymmetric.discountedValue_affineScale {G : AbsorbingGame I I} (hG : G.IsSymmetric)
    {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) (a b : ℝ) :
    (G.affineScale a b).discountedValue lam = a * G.discountedValue lam + b := by
  rcases le_or_gt 0 a with ha | ha
  · exact G.discountedValue_affineScale_of_nonneg hlam ha b
  · have hdecomp : G.affineScale a b = G.transposeNeg.affineScale (-a) b := by
      rw [← hG.affineScale_neg_one_zero]; ext i j <;> simp
    rw [hdecomp, G.transposeNeg.discountedValue_affineScale_of_nonneg hlam (by linarith) b,
      G.discountedValue_transposeNeg hlam]; ring

end SymmetricScale

end AbsorbingGame

/-! ### 5. Non-vacuity witnesses on `Fin 2 × Fin 2` -/

section Witnesses

open Convexity

private def witnessAbsorbingGame : AbsorbingGame (Fin 2) (Fin 2) :=
  AbsorbingGame.ofStarred (Matrix.of fun i j ↦ if i = j then 1 else 0) (Matrix.of fun i _ ↦ i == 0)

private noncomputable def witnessRowOpt : StdSimplex ℝ (Fin 2) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3),
    fun _ ↦ by simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; split_ifs <;> norm_num,
    by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
       simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
       norm_num⟩

private lemma witnessRowOpt_weights (i : Fin 2) :
    witnessRowOpt.weights i = if i = 0 then 1 / 3 else 2 / 3 := rfl

/-- Non-vacuity witness on `Fin 2 × Fin 2`: a rational starred absorbing game with asymmetric
absorption whose discounted value at $\lambda = 1/2$ equals $1/2$, with an explicit optimal
stationary pair and an explicit non-optimal pure pair. -/
theorem exists_nontrivial_absorbingGame_discountedValue :
    ∃ (G : AbsorbingGame (Fin 2) (Fin 2)) (x y x' y' : StdSimplex ℝ (Fin 2)),
      Nontrivial (Fin 2) ∧ G.IsStarred ∧ G.IsRational ∧ G.discountedValue (1 / 2) = 1 / 2 ∧
      G.IsOptimalStationary (1 / 2) x y ∧ ¬ G.IsOptimalStationary (1 / 2) x' y' := by
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hrat : witnessAbsorbingGame.IsRational := AbsorbingGame.isRational_ofStarred _ fun _ _ ↦ by
    simp only [Matrix.of_apply]; split_ifs <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]
  have hpure : IsMatrixGameSaddle (witnessAbsorbingGame.auxMatrix (1 / 2) (1 / 2))
      witnessRowOpt StdSimplex.barycenter ∧
      matrixRowMaxVal (witnessAbsorbingGame.auxMatrix (1 / 2) (1 / 2)) = 0 := by
    rw [isMatrixGameSaddle_and_val_eq_iff_pure]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> (rw [Fin.sum_univ_two]; simp only [witnessRowOpt_weights, Fin.isValue,
        ↓reduceIte, one_ne_zero, witnessAbsorbingGame, AbsorbingGame.auxMatrix_apply,
        AbsorbingGame.ofStarred_g, AbsorbingGame.ofStarred_q, AbsorbingGame.ofStarred_w,
        Matrix.of_apply, beq_iff_eq]; norm_num)
    · fin_cases i <;> (rw [Fin.sum_univ_two]; simp only [witnessAbsorbingGame,
        AbsorbingGame.auxMatrix_apply, AbsorbingGame.ofStarred_g, AbsorbingGame.ofStarred_q,
        AbsorbingGame.ofStarred_w, Matrix.of_apply, Fin.isValue, beq_iff_eq,
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat]; norm_num)
  have hval : witnessAbsorbingGame.discountedValue (1 / 2) = 1 / 2 :=
    ((witnessAbsorbingGame.matrixRowMaxVal_auxMatrix_eq_zero_iff hlam).mp hpure.2).symm
  have hopt : witnessAbsorbingGame.IsOptimalStationary (1 / 2) witnessRowOpt
      StdSimplex.barycenter := by
    rw [witnessAbsorbingGame.isOptimalStationary_iff_isMatrixGameSaddle_auxMatrix hlam, hval]
    exact hpure.1
  have hnot : ¬ witnessAbsorbingGame.IsOptimalStationary (1 / 2)
      (StdSimplex.single 0) (StdSimplex.single 1) := by
    intro hbad
    have hv := (witnessAbsorbingGame.discountedPayoff_eq_discountedValue_of_isOptimalStationary
      hlam hbad).1
    rw [hval, AbsorbingGame.discountedPayoff_def] at hv
    simp only [Fin.sum_univ_two, StdSimplex.weights_single, Finsupp.single_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, witnessAbsorbingGame, AbsorbingGame.ofStarred_g,
      AbsorbingGame.ofStarred_q, AbsorbingGame.ofStarred_w, Matrix.of_apply, beq_self_eq_true] at hv
    norm_num at hv
  exact ⟨witnessAbsorbingGame, witnessRowOpt, StdSimplex.barycenter, StdSimplex.single 0,
    StdSimplex.single 1, inferInstance, AbsorbingGame.isStarred_ofStarred _ _, hrat, hval, hopt,
    hnot⟩

end Witnesses

end PaperLib.ProbabilityTheory

end
