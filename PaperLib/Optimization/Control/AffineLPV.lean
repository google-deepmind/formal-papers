module

public import PaperLib.Optimization.Control.Controllability.Basic

/-!
# Affine Linear Parameter-Varying Systems: Carriers, Matrix Words, and Trajectories

This module develops the core algebraic representation, matrix words, Markov parameters, and
input-output trajectory semantics of discrete-time affine linear parameter-varying (AF-LPV)
state-space systems
$$x(t + 1) = A(p(t)) x(t) + B(p(t)) u(t), \qquad y(t) = C(p(t)) x(t) + D(p(t)) u(t),$$
where $A(p) = A_0 + \sum_{i \in \iota} \psi_i(p) A_i$ (and similarly for $B(p), C(p), D(p)$)
depends affinely on scheduling basis functions $\psi_i : P \to R$:

1. **System carrier, matrix words, and Markov parameters**: `Dynamics.AffineLPV`, augmented
   scheduling basis `Dynamics.AffineLPV.augBasis`, evaluated matrices `matA`–`matD`, matrix words
   `Dynamics.wordMat` ($W_A([j_1, \dots, j_k]) = A_{j_k} \cdots A_{j_1}$), Markov parameters
   `Dynamics.AffineLPV.markovParam`, and state-space reindexing `Dynamics.AffineLPV.reindex`.
2. **Trajectories and input-output map**: recursive state and output trajectories
   (`stateTraj`, `outputTraj`), trajectory characterization `isTrajectory_iff` and uniqueness from
   zero initial state, input-output map `ioMap` with exact Markov-parameter expansion
   `ioMap_eq_sum_markov`, and input-output equivalence `IsIOEquivalent`.

## Main declarations

- `Dynamics.AffineLPV`, `Dynamics.AffineLPV.augBasis`, `Dynamics.AffineLPV.matA`,
  `Dynamics.AffineLPV.matB`, `Dynamics.AffineLPV.matC`, `Dynamics.AffineLPV.matD`,
  `Dynamics.AffineLPV.dim`, `Dynamics.AffineLPV.reindex`, `Dynamics.wordMat`,
  `Dynamics.AffineLPV.markovParam`.
- `Dynamics.AffineLPV.stateTraj`, `Dynamics.AffineLPV.outputTraj`,
  `Dynamics.AffineLPV.IsTrajectory`, `Dynamics.AffineLPV.isTrajectory_iff`,
  `Dynamics.AffineLPV.isTrajectory_zero_init_iff`, `Dynamics.AffineLPV.ioMap`,
  `Dynamics.AffineLPV.ioMap_zero`, `Dynamics.AffineLPV.ioMap_succ`,
  `Dynamics.AffineLPV.ioMap_eq_sum_markov`, `Dynamics.AffineLPV.IsIOEquivalent`.

## References

* Mihály Petreczky, Ziad Alkhoury, Guillaume Mercère, *On the equivalence between functionally
  affine LPV state-space representations and LFT models*, arXiv:2505.14993 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Dynamics

universe u₁ u₂ u₃ u₄ u₅ u₆

/-! ### 1. Affine LPV system carrier, words, and Markov parameters -/

/-- Discrete-time affine linear parameter-varying (AF-LPV) state-space representation with
scheduling parameter space `P`, scheduling index `ι`, state index `X`, input index `U`, output
index `Y`, and scalar ring `R`. Index `none` corresponds to the constant offset term and
`some i` to the `i`-th scheduling basis function `basis i`. -/
@[ext]
structure AffineLPV (P : Type u₁) (ι : Type u₂) (X : Type u₃) (U : Type u₄)
    (Y : Type u₅) (R : Type u₆) where
  /-- Scheduling basis functions `ψ_i : P → R` indexed by `ι`. -/
  basis : ι → P → R
  /-- State transition matrices `A_0 = A none` and `A_i = A (some i)`. -/
  A : Option ι → Matrix X X R
  /-- Input matrices `B_0 = B none` and `B_i = B (some i)`. -/
  B : Option ι → Matrix X U R
  /-- Output matrices `C_0 = C none` and `C_i = C (some i)`. -/
  C : Option ι → Matrix Y X R
  /-- Feedthrough matrices `D_0 = D none` and `D_i = D (some i)`. -/
  D : Option ι → Matrix Y U R

section CoreDefs

variable {P ι X U Y R : Type*}

/-- Augmented scheduling basis over `Option ι`, taking constant value `1` on `none` and
`sys.basis i` on `some i`. -/
def AffineLPV.augBasis [One R] (sys : AffineLPV P ι X U Y R) : Option ι → P → R
  | none => fun _ ↦ 1
  | some i => sys.basis i

/-- Definitional unfolding of `Dynamics.AffineLPV.augBasis`. -/
theorem AffineLPV.augBasis_def [One R] (sys : AffineLPV P ι X U Y R) :
    sys.augBasis = Option.elim' (fun _ ↦ (1 : R)) sys.basis := by
  funext i p; cases i <;> rfl

/-- Evaluation of `Dynamics.AffineLPV.augBasis` at `none`. -/
@[simp, grind =]
lemma AffineLPV.augBasis_none [One R] (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.augBasis none p = 1 := by
  rfl

/-- Evaluation of `Dynamics.AffineLPV.augBasis` at `some i`. -/
@[simp, grind =]
lemma AffineLPV.augBasis_some [One R] (sys : AffineLPV P ι X U Y R) (i : ι) (p : P) :
    sys.augBasis (some i) p = sys.basis i p := by
  rfl

/-- State-space dimension `Fintype.card X` of an AF-LPV system. -/
def AffineLPV.dim [Fintype X] (_sys : AffineLPV P ι X U Y R) : ℕ :=
  Fintype.card X

/-- Definitional unfolding of `Dynamics.AffineLPV.dim`. -/
theorem AffineLPV.dim_def [Fintype X] (sys : AffineLPV P ι X U Y R) :
    sys.dim = Fintype.card X := by
  rfl

/-- State-space reindexing of an AF-LPV realization along an equivalence `e : X ≃ X'`. -/
def AffineLPV.reindex {X' : Type*} (sys : AffineLPV P ι X U Y R) (e : X ≃ X') :
    AffineLPV P ι X' U Y R where
  basis := sys.basis
  A i := (sys.A i).submatrix e.symm e.symm
  B i := (sys.B i).submatrix e.symm id
  C i := (sys.C i).submatrix id e.symm
  D := sys.D

/-- Definitional unfolding of `Dynamics.AffineLPV.reindex`. -/
theorem AffineLPV.reindex_def {X' : Type*} (sys : AffineLPV P ι X U Y R) (e : X ≃ X') :
    sys.reindex e =
      { basis := sys.basis
        A := fun i ↦ (sys.A i).submatrix e.symm e.symm
        B := fun i ↦ (sys.B i).submatrix e.symm id
        C := fun i ↦ (sys.C i).submatrix id e.symm
        D := sys.D } := by
  rfl

section MatrixEval
variable [Semiring R] [Fintype ι]

/-- Parameter-dependent state matrix `A(p) = A_0 + ∑ i, ψ_i(p) • A_i`. -/
def AffineLPV.matA (sys : AffineLPV P ι X U Y R) (p : P) : Matrix X X R :=
  sys.A none + ∑ i : ι, sys.basis i p • sys.A (some i)

/-- Definitional unfolding of `Dynamics.AffineLPV.matA`. -/
theorem AffineLPV.matA_def (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matA p = sys.A none + ∑ i : ι, sys.basis i p • sys.A (some i) := by
  rfl

/-- Expansion of `Dynamics.AffineLPV.matA` in terms of `augBasis`. -/
theorem AffineLPV.matA_eq_sum_augBasis (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matA p = ∑ i : Option ι, sys.augBasis i p • sys.A i := by
  rw [matA_def, Fintype.sum_option, augBasis_none, one_smul]
  simp only [augBasis_some]

/-- Parameter-dependent input matrix `B(p) = B_0 + ∑ i, ψ_i(p) • B_i`. -/
def AffineLPV.matB (sys : AffineLPV P ι X U Y R) (p : P) : Matrix X U R :=
  sys.B none + ∑ i : ι, sys.basis i p • sys.B (some i)

/-- Definitional unfolding of `Dynamics.AffineLPV.matB`. -/
theorem AffineLPV.matB_def (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matB p = sys.B none + ∑ i : ι, sys.basis i p • sys.B (some i) := by
  rfl

/-- Expansion of `Dynamics.AffineLPV.matB` in terms of `augBasis`. -/
theorem AffineLPV.matB_eq_sum_augBasis (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matB p = ∑ i : Option ι, sys.augBasis i p • sys.B i := by
  rw [matB_def, Fintype.sum_option, augBasis_none, one_smul]
  simp only [augBasis_some]

/-- Parameter-dependent output matrix `C(p) = C_0 + ∑ i, ψ_i(p) • C_i`. -/
def AffineLPV.matC (sys : AffineLPV P ι X U Y R) (p : P) : Matrix Y X R :=
  sys.C none + ∑ i : ι, sys.basis i p • sys.C (some i)

/-- Definitional unfolding of `Dynamics.AffineLPV.matC`. -/
theorem AffineLPV.matC_def (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matC p = sys.C none + ∑ i : ι, sys.basis i p • sys.C (some i) := by
  rfl

/-- Expansion of `Dynamics.AffineLPV.matC` in terms of `augBasis`. -/
theorem AffineLPV.matC_eq_sum_augBasis (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matC p = ∑ i : Option ι, sys.augBasis i p • sys.C i := by
  rw [matC_def, Fintype.sum_option, augBasis_none, one_smul]
  simp only [augBasis_some]

/-- Parameter-dependent feedthrough matrix `D(p) = D_0 + ∑ i, ψ_i(p) • D_i`. -/
def AffineLPV.matD (sys : AffineLPV P ι X U Y R) (p : P) : Matrix Y U R :=
  sys.D none + ∑ i : ι, sys.basis i p • sys.D (some i)

/-- Definitional unfolding of `Dynamics.AffineLPV.matD`. -/
theorem AffineLPV.matD_def (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matD p = sys.D none + ∑ i : ι, sys.basis i p • sys.D (some i) := by
  rfl

/-- Expansion of `Dynamics.AffineLPV.matD` in terms of `augBasis`. -/
theorem AffineLPV.matD_eq_sum_augBasis (sys : AffineLPV P ι X U Y R) (p : P) :
    sys.matD p = ∑ i : Option ι, sys.augBasis i p • sys.D i := by
  rw [matD_def, Fintype.sum_option, augBasis_none, one_smul]
  simp only [augBasis_some]

end MatrixEval

section WordMat

variable [Semiring R] [Fintype X] [DecidableEq X]

/-- Left-reversed matrix word product along `Option ι`:
`wordMat A [] = 1` and `wordMat A [j₁, ..., j_k] = A j_k * ... * A j_1`, so appending `i` at
the right satisfies `wordMat A (w ++ [i]) = A i * wordMat A w`. -/
def wordMat (A : Option ι → Matrix X X R) : List (Option ι) → Matrix X X R
  | [] => 1
  | i :: w => wordMat A w * A i

/-- Definitional recursion characterization of `Dynamics.wordMat`. -/
theorem wordMat_def (A : Option ι → Matrix X X R) :
    wordMat A = List.rec 1 (fun i _ ih ↦ ih * A i) := by
  funext w
  induction w with
  | nil => rfl
  | cons i w ih => simp only [wordMat, ih]

/-- Empty word evaluates to the identity matrix. -/
@[simp, grind =]
lemma wordMat_nil (A : Option ι → Matrix X X R) : wordMat A [] = 1 := by
  rfl

/-- Cons word identity `wordMat A (i :: w) = wordMat A w * A i`. -/
@[simp, grind =]
lemma wordMat_cons (A : Option ι → Matrix X X R) (i : Option ι) (w : List (Option ι)) :
    wordMat A (i :: w) = wordMat A w * A i := by
  rfl

/-- Singleton word evaluates to `A i`. -/
theorem wordMat_singleton (A : Option ι → Matrix X X R) (i : Option ι) :
    wordMat A [i] = A i := by
  simp

/-- Right-concatenation identity `wordMat A (w ++ [i]) = A i * wordMat A w`. -/
theorem wordMat_concat (A : Option ι → Matrix X X R) (w : List (Option ι)) (i : Option ι) :
    wordMat A (w ++ [i]) = A i * wordMat A w := by
  induction w with
  | nil => simp
  | cons j w ih => simp [ih, Matrix.mul_assoc]

/-- Word-concatenation antihomomorphism `wordMat A (v ++ w) = wordMat A w * wordMat A v`. -/
theorem wordMat_append (A : Option ι → Matrix X X R) (v w : List (Option ι)) :
    wordMat A (v ++ w) = wordMat A w * wordMat A v := by
  induction v with
  | nil => simp
  | cons j v ih => simp [ih, Matrix.mul_assoc]

/-- Markov parameter `C i * wordMat A v * B j` of an AF-LPV system along word `v`. -/
def AffineLPV.markovParam (sys : AffineLPV P ι X U Y R) (v : List (Option ι))
    (i j : Option ι) : Matrix Y U R :=
  sys.C i * wordMat sys.A v * sys.B j

/-- Definitional unfolding of `Dynamics.AffineLPV.markovParam`. -/
theorem AffineLPV.markovParam_def (sys : AffineLPV P ι X U Y R) (v : List (Option ι))
    (i j : Option ι) :
    sys.markovParam v i j = sys.C i * wordMat sys.A v * sys.B j := by
  rfl

end WordMat

end CoreDefs

/-! ### 2. Trajectories and input-output map -/

section Trajectories

variable {P ι X U Y R : Type*}

section SemiringTraj
variable [Semiring R] [Fintype ι] [Fintype X] [Fintype U]

/-- Recursive AF-LPV state trajectory starting from `x₀` under input `u` and scheduling `p`. -/
def AffineLPV.stateTraj (sys : AffineLPV P ι X U Y R) (x₀ : X → R) (u : ℕ → U → R)
    (p : ℕ → P) : ℕ → X → R
  | 0 => x₀
  | t + 1 => sys.matA (p t) *ᵥ sys.stateTraj x₀ u p t + sys.matB (p t) *ᵥ u t

/-- Definitional recursion characterization of `Dynamics.AffineLPV.stateTraj`. -/
theorem AffineLPV.stateTraj_def (sys : AffineLPV P ι X U Y R) (x₀ : X → R) (u : ℕ → U → R)
    (p : ℕ → P) :
    sys.stateTraj x₀ u p =
      Nat.rec x₀ (fun t xt ↦ sys.matA (p t) *ᵥ xt + sys.matB (p t) *ᵥ u t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stateTraj, ih]

/-- Initial state value `sys.stateTraj x₀ u p 0 = x₀`. -/
@[simp, grind =]
lemma AffineLPV.stateTraj_zero (sys : AffineLPV P ι X U Y R) (x₀ : X → R) (u : ℕ → U → R)
    (p : ℕ → P) :
    sys.stateTraj x₀ u p 0 = x₀ := by
  rfl

/-- One-step state recursion for `Dynamics.AffineLPV.stateTraj`. -/
@[simp, grind =]
lemma AffineLPV.stateTraj_succ (sys : AffineLPV P ι X U Y R) (x₀ : X → R) (u : ℕ → U → R)
    (p : ℕ → P) (t : ℕ) :
    sys.stateTraj x₀ u p (t + 1) =
      sys.matA (p t) *ᵥ sys.stateTraj x₀ u p t + sys.matB (p t) *ᵥ u t := by
  rfl

/-- Strict causality of `Dynamics.AffineLPV.stateTraj` in `(u, p)`. -/
theorem AffineLPV.stateTraj_congr (sys : AffineLPV P ι X U Y R) {x₀ : X → R}
    {u₁ u₂ : ℕ → U → R} {p₁ p₂ : ℕ → P} {t : ℕ}
    (hu : ∀ s < t, u₁ s = u₂ s) (hp : ∀ s < t, p₁ s = p₂ s) :
    sys.stateTraj x₀ u₁ p₁ t = sys.stateTraj x₀ u₂ p₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateTraj_succ, stateTraj_succ,
      ih (fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hp s (Nat.lt_succ_of_lt hs)),
      hu t (Nat.lt_succ_self t), hp t (Nat.lt_succ_self t)]

/-- Joint additivity of `Dynamics.AffineLPV.stateTraj` in initial state and control. -/
theorem AffineLPV.stateTraj_add (sys : AffineLPV P ι X U Y R) (x₀ y₀ : X → R)
    (u v : ℕ → U → R) (p : ℕ → P) (t : ℕ) :
    sys.stateTraj (x₀ + y₀) (u + v) p t =
      sys.stateTraj x₀ u p t + sys.stateTraj y₀ v p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateTraj_succ, ih, Pi.add_apply, Matrix.mulVec_add]
    abel_nf

/-- Constant scheduling reduces `Dynamics.AffineLPV.stateTraj` to `Matrix.controlTrajectory`. -/
theorem AffineLPV.stateTraj_const_p {R' : Type*} [CommRing R'] (sys : AffineLPV P ι X U Y R')
    (x₀ : X → R') (u : ℕ → U → R') (p₀ : P) :
    sys.stateTraj x₀ u (fun _ ↦ p₀) =
      Matrix.controlTrajectory (sys.matA p₀) (sys.matB p₀) x₀ u := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- AF-LPV output trajectory `y(t) = C(p(t)) x(t) + D(p(t)) u(t)`. -/
def AffineLPV.outputTraj (sys : AffineLPV P ι X U Y R) (x₀ : X → R) (u : ℕ → U → R)
    (p : ℕ → P) (t : ℕ) : Y → R :=
  sys.matC (p t) *ᵥ sys.stateTraj x₀ u p t + sys.matD (p t) *ᵥ u t

/-- Definitional unfolding of `Dynamics.AffineLPV.outputTraj`. -/
theorem AffineLPV.outputTraj_def (sys : AffineLPV P ι X U Y R) (x₀ : X → R) (u : ℕ → U → R)
    (p : ℕ → P) :
    sys.outputTraj x₀ u p =
      fun t ↦ sys.matC (p t) *ᵥ sys.stateTraj x₀ u p t + sys.matD (p t) *ᵥ u t := by
  rfl

/-- Pointwise evaluation of `Dynamics.AffineLPV.outputTraj`. -/
@[simp, grind =]
lemma AffineLPV.outputTraj_apply (sys : AffineLPV P ι X U Y R) (x₀ : X → R) (u : ℕ → U → R)
    (p : ℕ → P) (t : ℕ) :
    sys.outputTraj x₀ u p t =
      sys.matC (p t) *ᵥ sys.stateTraj x₀ u p t + sys.matD (p t) *ᵥ u t := by
  rfl

/-- Causal congruence of `Dynamics.AffineLPV.outputTraj` up to time `t`. -/
theorem AffineLPV.outputTraj_congr (sys : AffineLPV P ι X U Y R) {x₀ : X → R}
    {u₁ u₂ : ℕ → U → R} {p₁ p₂ : ℕ → P} {t : ℕ}
    (hu : ∀ s ≤ t, u₁ s = u₂ s) (hp : ∀ s ≤ t, p₁ s = p₂ s) :
    sys.outputTraj x₀ u₁ p₁ t = sys.outputTraj x₀ u₂ p₂ t := by
  rw [outputTraj_apply, outputTraj_apply,
    sys.stateTraj_congr (fun s hs ↦ hu s hs.le) (fun s hs ↦ hp s hs.le),
    hu t le_rfl, hp t le_rfl]

/-- Predicate that `(x, y, u, p)` satisfies the AF-LPV state and output equations for all `t`. -/
def AffineLPV.IsTrajectory (sys : AffineLPV P ι X U Y R) (x : ℕ → X → R) (y : ℕ → Y → R)
    (u : ℕ → U → R) (p : ℕ → P) : Prop :=
  (∀ t, x (t + 1) = sys.matA (p t) *ᵥ x t + sys.matB (p t) *ᵥ u t) ∧
    (∀ t, y t = sys.matC (p t) *ᵥ x t + sys.matD (p t) *ᵥ u t)

/-- Definitional unfolding of `Dynamics.AffineLPV.IsTrajectory`. -/
theorem AffineLPV.isTrajectory_def (sys : AffineLPV P ι X U Y R) (x : ℕ → X → R)
    (y : ℕ → Y → R) (u : ℕ → U → R) (p : ℕ → P) :
    sys.IsTrajectory x y u p =
      ((∀ t, x (t + 1) = sys.matA (p t) *ᵥ x t + sys.matB (p t) *ᵥ u t) ∧
        (∀ t, y t = sys.matC (p t) *ᵥ x t + sys.matD (p t) *ᵥ u t)) := by
  rfl

/-- Characterization of AF-LPV trajectories in terms of `stateTraj` and `outputTraj`. -/
theorem AffineLPV.isTrajectory_iff (sys : AffineLPV P ι X U Y R) (x : ℕ → X → R)
    (y : ℕ → Y → R) (u : ℕ → U → R) (p : ℕ → P) :
    sys.IsTrajectory x y u p ↔
      x = sys.stateTraj (x 0) u p ∧ y = sys.outputTraj (x 0) u p := by
  rw [isTrajectory_def]
  constructor
  · rintro ⟨hx, hy⟩
    have hx_eq : x = sys.stateTraj (x 0) u p := by
      funext t
      induction t with
      | zero => rfl
      | succ t ih => rw [hx t, ih, stateTraj_succ]
    refine ⟨hx_eq, funext fun t ↦ ?_⟩
    rw [outputTraj_apply, ← hx_eq, hy t]
  · rintro ⟨hx, hy⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hx, stateTraj_succ]
    · rw [hy, outputTraj_apply, ← hx]

/-- Zero-initial-state input-output map `sys.ioMap u p = sys.outputTraj 0 u p`. -/
def AffineLPV.ioMap (sys : AffineLPV P ι X U Y R) (u : ℕ → U → R) (p : ℕ → P) :
    ℕ → Y → R :=
  sys.outputTraj 0 u p

/-- Definitional unfolding of `Dynamics.AffineLPV.ioMap`. -/
theorem AffineLPV.ioMap_def (sys : AffineLPV P ι X U Y R) (u : ℕ → U → R) (p : ℕ → P) :
    sys.ioMap u p = sys.outputTraj 0 u p := by
  rfl

/-- Pointwise evaluation of `Dynamics.AffineLPV.ioMap`. -/
@[simp, grind =]
lemma AffineLPV.ioMap_apply (sys : AffineLPV P ι X U Y R) (u : ℕ → U → R) (p : ℕ → P)
    (t : ℕ) :
    sys.ioMap u p t = sys.outputTraj 0 u p t := by
  rfl

/-- Uniqueness of zero-initial-state AF-LPV trajectories. -/
theorem AffineLPV.isTrajectory_zero_init_iff (sys : AffineLPV P ι X U Y R) (x : ℕ → X → R)
    (y : ℕ → Y → R) (u : ℕ → U → R) (p : ℕ → P) :
    (sys.IsTrajectory x y u p ∧ x 0 = 0) ↔
      x = sys.stateTraj 0 u p ∧ y = sys.ioMap u p := by
  rw [sys.isTrajectory_iff, ioMap_def]
  constructor
  · rintro ⟨⟨hx, hy⟩, hx0⟩
    rw [hx0] at hx hy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    have hx0 : x 0 = 0 := by rw [hx, stateTraj_zero]
    exact ⟨⟨by rw [hx0]; exact hx, by rw [hx0]; exact hy⟩, hx0⟩

/-- Causal congruence of `Dynamics.AffineLPV.ioMap` up to time `t`. -/
theorem AffineLPV.ioMap_congr (sys : AffineLPV P ι X U Y R) {u₁ u₂ : ℕ → U → R}
    {p₁ p₂ : ℕ → P} {t : ℕ} (hu : ∀ s ≤ t, u₁ s = u₂ s) (hp : ∀ s ≤ t, p₁ s = p₂ s) :
    sys.ioMap u₁ p₁ t = sys.ioMap u₂ p₂ t :=
  sys.outputTraj_congr hu hp

/-- Evaluation of `Dynamics.AffineLPV.ioMap` at time `t = 0`. -/
theorem AffineLPV.ioMap_zero (sys : AffineLPV P ι X U Y R) (u : ℕ → U → R) (p : ℕ → P) :
    sys.ioMap u p 0 = ∑ i : Option ι, sys.augBasis i (p 0) • (sys.D i *ᵥ u 0) := by
  rw [ioMap_apply, outputTraj_apply, stateTraj_zero, Matrix.mulVec_zero, zero_add,
    sys.matD_eq_sum_augBasis]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]

/-- One-step evaluation of `Dynamics.AffineLPV.ioMap` at time `t = k + 1`. -/
theorem AffineLPV.ioMap_succ (sys : AffineLPV P ι X U Y R) (u : ℕ → U → R) (p : ℕ → P)
    (k : ℕ) :
    sys.ioMap u p (k + 1) =
      sys.matC (p (k + 1)) *ᵥ sys.stateTraj 0 u p (k + 1) +
        sys.matD (p (k + 1)) *ᵥ u (k + 1) := by
  rfl

/-- Two AF-LPV systems are input-output equivalent if their zero-initial I/O maps coincide. -/
def AffineLPV.IsIOEquivalent {ι₁ ι₂ X₁ X₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype X₁] [Fintype X₂] (sys₁ : AffineLPV P ι₁ X₁ U Y R)
    (sys₂ : AffineLPV P ι₂ X₂ U Y R) : Prop :=
  sys₁.ioMap = sys₂.ioMap

/-- Definitional unfolding of `Dynamics.AffineLPV.IsIOEquivalent`. -/
theorem AffineLPV.isIOEquivalent_def {ι₁ ι₂ X₁ X₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype X₁] [Fintype X₂] (sys₁ : AffineLPV P ι₁ X₁ U Y R)
    (sys₂ : AffineLPV P ι₂ X₂ U Y R) :
    sys₁.IsIOEquivalent sys₂ = (sys₁.ioMap = sys₂.ioMap) := by
  rfl

/-- Characterization of `Dynamics.AffineLPV.IsIOEquivalent`. -/
@[simp, grind =]
lemma AffineLPV.isIOEquivalent_iff {ι₁ ι₂ X₁ X₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype X₁] [Fintype X₂] (sys₁ : AffineLPV P ι₁ X₁ U Y R)
    (sys₂ : AffineLPV P ι₂ X₂ U Y R) :
    sys₁.IsIOEquivalent sys₂ ↔ sys₁.ioMap = sys₂.ioMap := by
  rfl

/-- Pointwise characterization of `Dynamics.AffineLPV.IsIOEquivalent`. -/
theorem AffineLPV.isIOEquivalent_iff_forall {ι₁ ι₂ X₁ X₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype X₁] [Fintype X₂] (sys₁ : AffineLPV P ι₁ X₁ U Y R)
    (sys₂ : AffineLPV P ι₂ X₂ U Y R) :
    sys₁.IsIOEquivalent sys₂ ↔ ∀ u p t, sys₁.ioMap u p t = sys₂.ioMap u p t := by
  rw [isIOEquivalent_iff]
  exact ⟨fun h u p t ↦ congrFun (congrFun (congrFun h u) p) t,
    fun h ↦ funext fun u ↦ funext fun p ↦ funext (h u p)⟩

/-- Reflexivity of `Dynamics.AffineLPV.IsIOEquivalent`. -/
theorem AffineLPV.IsIOEquivalent.refl (sys : AffineLPV P ι X U Y R) :
    sys.IsIOEquivalent sys := by
  rfl

/-- Symmetry of `Dynamics.AffineLPV.IsIOEquivalent`. -/
theorem AffineLPV.IsIOEquivalent.symm {ι₁ ι₂ X₁ X₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype X₁] [Fintype X₂] {sys₁ : AffineLPV P ι₁ X₁ U Y R}
    {sys₂ : AffineLPV P ι₂ X₂ U Y R} (h : sys₁.IsIOEquivalent sys₂) :
    sys₂.IsIOEquivalent sys₁ :=
  Eq.symm h

/-- Transitivity of `Dynamics.AffineLPV.IsIOEquivalent`. -/
theorem AffineLPV.IsIOEquivalent.trans {ι₁ ι₂ ι₃ X₁ X₂ X₃ : Type*} [Fintype ι₁]
    [Fintype ι₂] [Fintype ι₃] [Fintype X₁] [Fintype X₂] [Fintype X₃]
    {sys₁ : AffineLPV P ι₁ X₁ U Y R} {sys₂ : AffineLPV P ι₂ X₂ U Y R}
    {sys₃ : AffineLPV P ι₃ X₃ U Y R} (h₁₂ : sys₁.IsIOEquivalent sys₂)
    (h₂₃ : sys₂.IsIOEquivalent sys₃) :
    sys₁.IsIOEquivalent sys₃ :=
  Eq.trans h₁₂ h₂₃

end SemiringTraj

section CommSemiringExpansion
variable [CommSemiring R] [Fintype ι] [Fintype X] [DecidableEq X] [Fintype U]

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (v : Fin n → α) (a : α) :
    List.ofFn (@Fin.snoc n (fun _ ↦ α) v a) = List.ofFn v ++ [a] := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi])]
      simp [Fin.snoc, hi]
    · have hieq : i = n := by
        simp only [List.length_ofFn] at hi₁
        omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp [Fin.snoc]

private lemma fin_snoc_prod {n : ℕ} {α M : Type*} [CommMonoid M]
    (v : Fin n → α) (a : α) (g : ℕ → α → M) :
    (∏ r : Fin (n + 1), g r.val (@Fin.snoc n (fun _ ↦ α) v a r)) =
      (∏ r : Fin n, g r.val (v r)) * g n a := by
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc]

private lemma sum_fin_pi_eq_of_eq {α M : Type*} [AddCommMonoid M] [Fintype α] {a b : ℕ}
    (h : a = b) (f : ∀ k, (Fin k → α) → M) :
    (∑ v : Fin a → α, f a v) = ∑ v : Fin b → α, f b v := by
  subst h
  rfl

private lemma stateTraj_zero_eq_sum (sys : AffineLPV P ι X U Y R) (u : ℕ → U → R)
    (p : ℕ → P) (t : ℕ) :
    sys.stateTraj 0 u p t =
      ∑ s ∈ Finset.range t,
        ∑ j : Option ι, ∑ v : Fin (t - 1 - s) → Option ι,
          ((∏ r : Fin (t - 1 - s), sys.augBasis (v r) (p (s + 1 + r))) *
            sys.augBasis j (p s)) •
            ((wordMat sys.A (List.ofFn v) * sys.B j) *ᵥ u s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [AffineLPV.stateTraj_succ, ih, sys.matA_eq_sum_augBasis, sys.matB_eq_sum_augBasis]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s < t := Finset.mem_range.mp hs
      have hsub : (t - 1 - s) + 1 = t + 1 - 1 - s := by omega
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      have hsum_eq :
          (∑ i : Option ι, ∑ v : Fin (t - 1 - s) → Option ι,
            ((∏ r : Fin (t - 1 - s), sys.augBasis (v r) (p (s + 1 + r))) *
              sys.augBasis j (p s)) •
              (sys.augBasis i (p t) •
                (sys.A i *ᵥ ((wordMat sys.A (List.ofFn v) * sys.B j) *ᵥ u s)))) =
          ∑ x : Option ι × (Fin (t - 1 - s) → Option ι),
            ((∏ r : Fin ((t - 1 - s) + 1),
              sys.augBasis (@Fin.snoc _ (fun _ ↦ Option ι) x.2 x.1 r) (p (s + 1 + r))) *
              sys.augBasis j (p s)) •
              ((wordMat sys.A (List.ofFn (@Fin.snoc _ (fun _ ↦ Option ι) x.2 x.1)) *
                sys.B j) *ᵥ u s) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [smul_smul, list_ofFn_snoc, wordMat_concat, Matrix.mul_assoc,
          Matrix.mulVec_mulVec]
        congr 1
        rw [fin_snoc_prod (g := fun m a ↦ sys.augBasis a (p (s + 1 + m)))]
        have hidx : s + 1 + (t - 1 - s) = t := by omega
        rw [hidx]
        ring
      rw [hsum_eq]
      let e := Fin.snocEquiv (fun _ : Fin ((t - 1 - s) + 1) ↦ Option ι)
      have heqv := Fintype.sum_equiv e
        (fun x ↦ ((∏ r : Fin ((t - 1 - s) + 1),
          sys.augBasis (e x r) (p (s + 1 + r))) * sys.augBasis j (p s)) •
          ((wordMat sys.A (List.ofFn (e x)) * sys.B j) *ᵥ u s))
        (fun v' ↦ ((∏ r : Fin ((t - 1 - s) + 1),
          sys.augBasis (v' r) (p (s + 1 + r))) * sys.augBasis j (p s)) •
          ((wordMat sys.A (List.ofFn v') * sys.B j) *ᵥ u s)) (fun _ ↦ rfl)
      change (∑ x : Option ι × (Fin (t - 1 - s) → Option ι),
        ((∏ r : Fin ((t - 1 - s) + 1), sys.augBasis (e x r) (p (s + 1 + r))) *
          sys.augBasis j (p s)) •
          ((wordMat sys.A (List.ofFn (e x)) * sys.B j) *ᵥ u s)) = _
      rw [heqv]
      exact sum_fin_pi_eq_of_eq hsub fun k v' ↦
        ((∏ r : Fin k, sys.augBasis (v' r) (p (s + 1 + r))) * sys.augBasis j (p s)) •
          ((wordMat sys.A (List.ofFn v') * sys.B j) *ᵥ u s)
    · have hzero : 0 = t + 1 - 1 - t := by omega
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sum_fin_pi_eq_of_eq hzero fun k v' ↦
        ((∏ r : Fin k, sys.augBasis (v' r) (p (t + 1 + r))) * sys.augBasis j (p t)) •
          ((wordMat sys.A (List.ofFn v') * sys.B j) *ᵥ u t)]
      simp

/-- Explicit Markov-parameter expansion of `Dynamics.AffineLPV.ioMap` at time `t = k + 1`. -/
theorem AffineLPV.ioMap_eq_sum_markov (sys : AffineLPV P ι X U Y R) (u : ℕ → U → R)
    (p : ℕ → P) (k : ℕ) :
    sys.ioMap u p (k + 1) =
      (∑ i : Option ι, sys.augBasis i (p (k + 1)) • (sys.D i *ᵥ u (k + 1))) +
      ∑ s ∈ Finset.range (k + 1),
        ∑ i : Option ι, ∑ j : Option ι, ∑ v : Fin (k - s) → Option ι,
          (sys.augBasis i (p (k + 1)) *
            (∏ r : Fin (k - s), sys.augBasis (v r) (p (s + 1 + r))) *
            sys.augBasis j (p s)) •
            (sys.markovParam (List.ofFn v) i j *ᵥ u s) := by
  rw [ioMap_succ, stateTraj_zero_eq_sum, sys.matC_eq_sum_augBasis, sys.matD_eq_sum_augBasis]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.smul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hswap : ∀ (F : Option ι → (Fin (k + 1 - 1 - s) → Option ι) → Option ι → Y → R),
      (∑ j : Option ι, ∑ v : Fin (k + 1 - 1 - s) → Option ι, ∑ i : Option ι, F j v i) =
      ∑ i : Option ι, ∑ j : Option ι, ∑ v : Fin (k + 1 - 1 - s) → Option ι, F j v i := by
    intro F
    calc (∑ j, ∑ v, ∑ i, F j v i)
        = ∑ j, ∑ i, ∑ v, F j v i := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ v, F j v i := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : k + 1 - 1 - s = k - s := by omega
  rw [sum_fin_pi_eq_of_eq hsub fun m v ↦
    ((∏ r : Fin m, sys.augBasis (v r) (p (s + 1 + r))) * sys.augBasis j (p s)) •
      (sys.augBasis i (p (k + 1)) •
        (sys.C i *ᵥ ((wordMat sys.A (List.ofFn v) * sys.B j) *ᵥ u s)))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [smul_smul, AffineLPV.markovParam_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  congr 1
  ring

end CommSemiringExpansion

end Trajectories

end Dynamics
