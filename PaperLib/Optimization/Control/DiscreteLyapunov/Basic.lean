module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Star.Real

/-!
# Loewner Monotone Convergence, Schur Stability, Stein Operator, and Stabilizability

This module develops the foundational objects and algebraic/order lemmas for discrete-time linear
stability and Lyapunov theory on canonical real `Matrix` carriers:

1. **Loewner monotone matrix convergence**: entrywise limit `Matrix.loewnerLim`, existence and
   uniqueness of the limit, symmetry, Loewner sandwich bounds, and preservation of positive
   (semi)definiteness for monotonically increasing bounded-above sequences of real symmetric
   matrices (`existsUnique_tendsto_of_posSemidef_monotone_bddAbove`, `tendsto_loewnerLim`,
   `isSymm_loewnerLim`, `posSemidef_loewnerLim_sub`, `posSemidef_sub_loewnerLim`,
   `posSemidef_loewnerLim`, `posDef_loewnerLim`, `posDef_of_posDef_of_posSemidef_sub`).
2. **Schur stability, Stein's operator, stabilizability, and detectability**:
   `Matrix.IsSchurStable` (with empty, zero, scalar contraction, and nilpotent criteria),
   `Matrix.steinLinearMap`, `Matrix.IsStabilizable`, and `Matrix.IsDetectable`.
3. **Telescoping Stein identities and transpose duality**: finite-horizon matrix and trajectory
   quadratic telescoping identities (`sum_conj_steinLinearMap`, `dotProduct_steinLinearMap_mulVec`,
   `sum_dotProduct_steinLinearMap_pow_mulVec`) and transpose dualities
   (`isSchurStable_transpose_iff`, `isDetectable_iff_isStabilizable_transpose`,
   `isStabilizable_iff_isDetectable_transpose`).

## Main declarations

- `Matrix.loewnerLim`, `Matrix.existsUnique_tendsto_of_posSemidef_monotone_bddAbove`,
  `Matrix.tendsto_loewnerLim`, `Matrix.isSymm_loewnerLim`, `Matrix.posSemidef_loewnerLim_sub`,
  `Matrix.posSemidef_sub_loewnerLim`, `Matrix.posSemidef_loewnerLim`, `Matrix.posDef_loewnerLim`,
  `Matrix.posDef_of_posDef_of_posSemidef_sub`.
- `Matrix.IsSchurStable`, `Matrix.isSchurStable_smul_one`, `IsNilpotent.isSchurStable`,
  `Matrix.steinLinearMap`, `Matrix.isSymm_steinLinearMap`, `Matrix.IsStabilizable`,
  `Matrix.IsDetectable`.
- `Matrix.sum_conj_steinLinearMap`, `Matrix.dotProduct_steinLinearMap_mulVec`,
  `Matrix.sum_dotProduct_steinLinearMap_pow_mulVec`, `Matrix.isSchurStable_transpose_iff`,
  `Matrix.isDetectable_iff_isStabilizable_transpose`,
  `Matrix.isStabilizable_iff_isDetectable_transpose`.

## References

* Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith, *Dual adaptive MPC using an exact
  set-membership reformulation*, arXiv:2211.16300 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-! ### Loewner monotone matrix convergence -/

section LoewnerConvergence

variable {n : Type*}

private lemma posSemidef_quad_two_nonneg {S : Matrix n n ℝ} (hS : S.PosSemidef) (i j : n) :
    0 ≤ S i i + 2 * S i j + S j j := by
  have hsymm : S j i = S i j := by simpa using (hS.1.apply j i).symm
  have hv := hS.2 (.single i 1 + .single j 1)
  have hin : ∀ (a : n) (xa : ℝ),
      (Finsupp.single i (1 : ℝ) + Finsupp.single j 1).sum (fun b xb ↦ star xa * S a b * xb) =
        xa * (S a i + S a j) := fun a xa ↦ by
    simp_rw [star_trivial, mul_assoc, ← Finsupp.mul_sum]
    rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]; simp
  have hsum : (Finsupp.single i (1 : ℝ) + Finsupp.single j 1).sum
      (fun a xa ↦ (Finsupp.single i (1 : ℝ) + Finsupp.single j 1).sum
        (fun b xb ↦ star xa * S a b * xb)) = (S i i + S i j) + (S j i + S j j) := by
    simp_rw [hin]; rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    simp
  rw [hsum, hsymm] at hv
  linarith

/-- If `P₀` is positive definite and `P - P₀` is positive semidefinite, then `P` is positive
definite. -/
theorem posDef_of_posDef_of_posSemidef_sub {P₀ P : Matrix n n ℝ}
    (hP₀ : P₀.PosDef) (hsub : (P - P₀).PosSemidef) : P.PosDef :=
  add_sub_cancel P₀ P ▸ hP₀.add_posSemidef hsub

/-- Entrywise limit candidate for a Loewner-monotone sequence `P : ℕ → Matrix n n ℝ`, defined
as `limUnder Filter.atTop P`. Convergence and order bounds hold whenever `P` is Loewner-increasing
and bounded above (`tendsto_loewnerLim`, `posSemidef_loewnerLim_sub`,
`posSemidef_sub_loewnerLim`). -/
noncomputable def loewnerLim (P : ℕ → Matrix n n ℝ) : Matrix n n ℝ :=
  limUnder atTop P

/-- Definitional unfolding of `Matrix.loewnerLim` as `limUnder Filter.atTop P`. -/
theorem loewnerLim_def (P : ℕ → Matrix n n ℝ) :
    loewnerLim P = limUnder atTop P := rfl

/-- If `P : ℕ → Matrix n n ℝ` converges entrywise to `L`, then `loewnerLim P = L`. -/
theorem loewnerLim_eq_of_tendsto {P : ℕ → Matrix n n ℝ} {L : Matrix n n ℝ}
    (h : Tendsto P atTop (𝓝 L)) : loewnerLim P = L :=
  h.limUnder_eq

private lemma exists_tendsto_of_posSemidef_monotone_bddAbove {P : ℕ → Matrix n n ℝ}
    {M : Matrix n n ℝ} (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    ∃ P_inf : Matrix n n ℝ, Tendsto P atTop (𝓝 P_inf) := by
  have hdiag : ∀ i : n, ∃ l : ℝ, Tendsto (fun k ↦ P k i i) atTop (𝓝 l) := fun i ↦
    ⟨_, tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ sub_nonneg.mp (hmono k).diag_nonneg)
      ⟨M i i, by rintro _ ⟨k, rfl⟩; exact sub_nonneg.mp (hbdd k).diag_nonneg⟩⟩
  have hquad : ∀ i j : n, ∃ q : ℝ,
      Tendsto (fun k ↦ P k i i + 2 * P k i j + P k j j) atTop (𝓝 q) := fun i j ↦
    ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ by
        have hq := posSemidef_quad_two_nonneg (hmono k) i j; simp only [Matrix.sub_apply] at hq
        linarith)
      ⟨M i i + 2 * M i j + M j j, by
        rintro _ ⟨k, rfl⟩; have hq := posSemidef_quad_two_nonneg (hbdd k) i j
        simp only [Matrix.sub_apply] at hq; linarith⟩⟩
  choose d hd using hdiag
  choose q hq using hquad
  refine ⟨of fun i j ↦ (q i j - d i - d j) / 2, tendsto_matrix_iff.mpr fun i j ↦ ?_⟩
  exact ((((hq i j).sub (hd i)).sub (hd j)).div_const 2).congr fun k ↦ by ring

/-- **Monotone convergence in the Loewner positive semidefinite order**: every Loewner-monotone
sequence `P : ℕ → Matrix n n ℝ` of symmetric matrices bounded above by a symmetric matrix `M`
converges entrywise to `loewnerLim P`. -/
theorem tendsto_loewnerLim {P : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ}
    (hmono : ∀ k, (P (k + 1) - P k).PosSemidef) (hbdd : ∀ k, (M - P k).PosSemidef) :
    Tendsto P atTop (𝓝 (loewnerLim P)) := by
  obtain ⟨P_inf, hP⟩ := exists_tendsto_of_posSemidef_monotone_bddAbove hmono hbdd
  rwa [loewnerLim_eq_of_tendsto hP]

/-- Symmetry of the Loewner monotone limit `loewnerLim P` when `M` is symmetric (since `M - P k`
positive semidefinite implies each `P k` is symmetric). -/
theorem isSymm_loewnerLim {P : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    (loewnerLim P).IsSymm := by
  have hlim := tendsto_loewnerLim hmono hbdd
  have hPk_symm : ∀ k, (P k).IsSymm := fun k ↦ by
    have hsub_symm : (M - P k).IsSymm := isHermitian_iff_isSymm.mp (hbdd k).isHermitian
    have heq : P k = M - (M - P k) := (sub_sub_cancel M (P k)).symm
    rw [heq]
    exact hM.sub hsub_symm
  ext i j
  have hij := tendsto_matrix_iff.mp hlim j i
  have hji := tendsto_matrix_iff.mp hlim i j
  exact tendsto_nhds_unique hij (hji.congr fun k ↦ ((hPk_symm k).apply i j).symm)

/-- Lower Loewner bound `P k ≤ loewnerLim P`, i.e., `(loewnerLim P - P k).PosSemidef`. -/
theorem posSemidef_loewnerLim_sub {P : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ}
    (hmono : ∀ k, (P (k + 1) - P k).PosSemidef) (hbdd : ∀ k, (M - P k).PosSemidef) (k : ℕ) :
    (loewnerLim P - P k).PosSemidef := by
  have hlim : Tendsto (fun m ↦ P m - P k) atTop (𝓝 (loewnerLim P - P k)) :=
    (tendsto_loewnerLim hmono hbdd).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using PosSemidef.zero
  | succ m _ ih =>
    have hadd : P (m + 1) - P k = (P (m + 1) - P m) + (P m - P k) := by abel
    rw [hadd]
    exact (hmono m).add ih

/-- Upper Loewner bound `loewnerLim P ≤ M`, i.e., `(M - loewnerLim P).PosSemidef`. -/
theorem posSemidef_sub_loewnerLim {P : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ}
    (hmono : ∀ k, (P (k + 1) - P k).PosSemidef) (hbdd : ∀ k, (M - P k).PosSemidef) :
    (M - loewnerLim P).PosSemidef := by
  have hlim : Tendsto (fun m ↦ M - P m) atTop (𝓝 (M - loewnerLim P)) :=
    tendsto_const_nhds.sub (tendsto_loewnerLim hmono hbdd)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall hbdd)

/-- Preservation of positive semidefiniteness from `P 0` to `loewnerLim P`. -/
theorem posSemidef_loewnerLim {P : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ}
    (hP0 : (P 0).PosSemidef) (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    (loewnerLim P).PosSemidef :=
  add_sub_cancel (P 0) (loewnerLim P) ▸ hP0.add (posSemidef_loewnerLim_sub hmono hbdd 0)

/-- Preservation of positive definiteness from `P 0` to `loewnerLim P`. -/
theorem posDef_loewnerLim {P : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ}
    (hP0 : (P 0).PosDef) (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    (loewnerLim P).PosDef :=
  posDef_of_posDef_of_posSemidef_sub hP0 (posSemidef_loewnerLim_sub hmono hbdd 0)

/-- **Monotone convergence in the Loewner positive semidefinite order**: given a sequence
`P : ℕ → Matrix n n ℝ` and symmetric `M` with `P k ≤ P (k + 1)` and `P k ≤ M`, there
exists a unique entrywise limit `P_inf : Matrix n n ℝ`, which is symmetric and satisfies
`P k ≤ P_inf ≤ M` for all `k` (preserving `PosSemidef` and `PosDef` from `P 0`). -/
theorem existsUnique_tendsto_of_posSemidef_monotone_bddAbove {P : ℕ → Matrix n n ℝ}
    {M : Matrix n n ℝ} (hM : M.IsSymm) (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    (∃! P_inf : Matrix n n ℝ, Tendsto P atTop (𝓝 P_inf)) ∧
      (loewnerLim P).IsSymm ∧
      (∀ k, (loewnerLim P - P k).PosSemidef) ∧
      (M - loewnerLim P).PosSemidef ∧
      ((P 0).PosSemidef → (loewnerLim P).PosSemidef) ∧
      ((P 0).PosDef → (loewnerLim P).PosDef) :=
  ⟨⟨loewnerLim P, tendsto_loewnerLim hmono hbdd,
    fun _ hL ↦ tendsto_nhds_unique hL (tendsto_loewnerLim hmono hbdd)⟩,
    isSymm_loewnerLim hM hmono hbdd, posSemidef_loewnerLim_sub hmono hbdd,
    posSemidef_sub_loewnerLim hmono hbdd, fun h0 ↦ posSemidef_loewnerLim h0 hmono hbdd,
    fun h0 ↦ posDef_loewnerLim h0 hmono hbdd⟩

end LoewnerConvergence

/-! ### Schur stability, Stein's operator, stabilizability, and detectability -/

section Definitions

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `A : Matrix n n ℝ` is discrete-time asymptotically stable (**Schur
stable**) if `A ^ k → 0` entrywise as `k → ∞`. -/
def IsSchurStable (A : Matrix n n ℝ) : Prop :=
  Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)

/-- Definitional equality `A.IsSchurStable = Tendsto (fun k ↦ A ^ k) atTop (𝓝 0)`. -/
theorem isSchurStable_def (A : Matrix n n ℝ) :
    A.IsSchurStable = Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := rfl

/-- `A` is Schur stable if and only if `A ^ k → 0` as `k → ∞`. -/
@[simp, grind =]
theorem isSchurStable_iff {A : Matrix n n ℝ} :
    A.IsSchurStable ↔ Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := Iff.rfl

/-- On an empty index set, every matrix is Schur stable. -/
theorem isSchurStable_of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) : A.IsSchurStable :=
  isSchurStable_iff.mpr (tendsto_const_nhds.congr fun k ↦ Subsingleton.elim 0 (A ^ k))

/-- The zero matrix is Schur stable. -/
theorem isSchurStable_zero : (0 : Matrix n n ℝ).IsSchurStable := by
  rw [isSchurStable_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  exact (zero_pow hk).symm

/-- A scalar matrix `r • 1` is Schur-stable whenever `|r| < 1`. -/
theorem isSchurStable_smul_one {r : ℝ} (hr : |r| < 1) :
    (r • (1 : Matrix n n ℝ)).IsSchurStable := by
  rw [isSchurStable_iff]
  have habs : Tendsto (fun k : ℕ ↦ |r| ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr
  have hr' : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using habs.neg) habs
      (fun k ↦ by simpa [abs_pow] using neg_abs_le (r ^ k))
      (fun k ↦ by simpa [abs_pow] using le_abs_self (r ^ k))
  simpa [smul_pow] using hr'.smul_const (1 : Matrix n n ℝ)

/-- Every nilpotent real square matrix is Schur stable. -/
theorem _root_.IsNilpotent.isSchurStable {A : Matrix n n ℝ} (hA : IsNilpotent A) :
    A.IsSchurStable := by
  obtain ⟨N, hN⟩ := hA
  rw [isSchurStable_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (pow_eq_zero_of_le hk hN).symm

end Definitions

section SteinOperator

variable {n : Type*} [Fintype n]

/-- The **Stein discrete Lyapunov operator** $\mathcal{L}_A : M_n(\mathbb{R}) \to M_n(\mathbb{R})$
defined by $\mathcal{L}_A(P) = P - A^\top P A$. -/
def steinLinearMap (A : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun P := P - Aᵀ * P * A
  map_add' _ _ := by simp only [mul_add, add_mul]; abel
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

/-- Underlying function of `Matrix.steinLinearMap A`. -/
theorem steinLinearMap_def (A : Matrix n n ℝ) :
    ⇑(steinLinearMap A) = fun P ↦ P - Aᵀ * P * A := rfl

/-- Evaluation formula `steinLinearMap A P = P - Aᵀ * P * A`. -/
@[simp, grind =]
theorem steinLinearMap_apply (A P : Matrix n n ℝ) :
    steinLinearMap A P = P - Aᵀ * P * A := rfl

/-- `steinLinearMap A` preserves matrix symmetry. -/
theorem isSymm_steinLinearMap (A : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (steinLinearMap A P).IsSymm := by
  rw [steinLinearMap_apply]
  refine hP.sub ?_
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]

end SteinOperator

section StabilizableDetectable

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- The pair `(A, B)` is **stabilizable** if there exists a state-feedback gain matrix
`K : Matrix m n ℝ` such that the closed-loop matrix `A - B * K` is Schur stable. -/
def IsStabilizable [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, (A - B * K).IsSchurStable

/-- Definitional unfolding of `Matrix.IsStabilizable`. -/
theorem isStabilizable_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsStabilizable A B = ∃ K : Matrix m n ℝ, (A - B * K).IsSchurStable := rfl

/-- `(A, B)` is stabilizable iff `(A - B * K).IsSchurStable` for some `K`. -/
@[simp, grind =]
theorem isStabilizable_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsStabilizable A B ↔ ∃ K : Matrix m n ℝ, (A - B * K).IsSchurStable := Iff.rfl

/-- Every Schur-stable matrix `A` forms a stabilizable pair `(A, B)` via zero feedback `K = 0`. -/
theorem IsSchurStable.isStabilizable [Fintype m] {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) : IsStabilizable A B :=
  ⟨0, by simpa using hA⟩

/-- The pair `(A, C)` is **detectable** if there exists an output-injection gain matrix
`L : Matrix n p ℝ` such that the observer error matrix `A - L * C` is Schur stable. -/
def IsDetectable [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  ∃ L : Matrix n p ℝ, (A - L * C).IsSchurStable

/-- Definitional unfolding of `Matrix.IsDetectable`. -/
theorem isDetectable_def [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsDetectable A C = ∃ L : Matrix n p ℝ, (A - L * C).IsSchurStable := rfl

/-- `(A, C)` is detectable iff `(A - L * C).IsSchurStable` for some `L`. -/
@[simp, grind =]
theorem isDetectable_iff [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsDetectable A C ↔ ∃ L : Matrix n p ℝ, (A - L * C).IsSchurStable := Iff.rfl

/-- Every Schur-stable matrix `A` forms a detectable pair `(A, C)` via zero output injection
`L = 0`. -/
theorem IsSchurStable.isDetectable [Fintype p] {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (C : Matrix p n ℝ) : IsDetectable A C :=
  ⟨0, by simpa using hA⟩

end StabilizableDetectable

/-! ### Telescoping Stein identity and stabilizability–detectability duality -/

section TelescopingAndDuality

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Telescoping Stein identity**: summing `(Aᵀ ^ k) * steinLinearMap A P * (A ^ k)` over
`0 ≤ k < N` yields `P - (Aᵀ ^ N) * P * (A ^ N)`. -/
theorem sum_conj_steinLinearMap (A P : Matrix n n ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (Aᵀ ^ k) * steinLinearMap A P * (A ^ k)) =
      P - (Aᵀ ^ N) * P * (A ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, steinLinearMap_apply]
    have hterm : (Aᵀ ^ N) * (P - Aᵀ * P * A) * (A ^ N) =
        (Aᵀ ^ N) * P * (A ^ N) - (Aᵀ ^ (N + 1)) * P * (A ^ (N + 1)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      rw [pow_succ (Aᵀ) N, pow_succ' A N]
      simp only [Matrix.mul_assoc]
    rw [hterm]
    abel

/-- Single-step quadratic difference identity along `x ↦ A *ᵥ x` for
`steinLinearMap A P`. -/
theorem dotProduct_steinLinearMap_mulVec {ι : Type*} [Fintype ι]
    (A P : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (P *ᵥ x) - (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) =
      x ⬝ᵥ (steinLinearMap A P *ᵥ x) := by
  have hconj : (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * P * A) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Aᵀ (P *ᵥ (A *ᵥ x)), vecMul_transpose]
  rw [steinLinearMap_apply, sub_mulVec, dotProduct_sub, hconj]

/-- Finite-horizon quadratic telescoping identity along the unforced trajectory
`x_k = A ^ k *ᵥ x₀` for `steinLinearMap A P`. -/
theorem sum_dotProduct_steinLinearMap_pow_mulVec (A P : Matrix n n ℝ) (x₀ : n → ℝ)
    (N : ℕ) :
    (∑ k ∈ Finset.range N,
        ((A ^ k) *ᵥ x₀) ⬝ᵥ (steinLinearMap A P *ᵥ ((A ^ k) *ᵥ x₀))) =
      x₀ ⬝ᵥ (P *ᵥ x₀) - ((A ^ N) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((A ^ N) *ᵥ x₀)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← dotProduct_steinLinearMap_mulVec A P ((A ^ N) *ᵥ x₀)]
    have hstep : A *ᵥ ((A ^ N) *ᵥ x₀) = (A ^ (N + 1)) *ᵥ x₀ := by
      rw [mulVec_mulVec, ← pow_succ']
    rw [hstep]
    ring

/-- Transposition preserves Schur stability. -/
theorem IsSchurStable.transpose {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    Aᵀ.IsSchurStable := by
  rw [isSchurStable_iff] at hA ⊢
  have hlim : Tendsto (fun k : ℕ ↦ (A ^ k)ᵀ) atTop (𝓝 (0 : Matrix n n ℝ)ᵀ) :=
    (continuous_id.matrix_transpose.tendsto 0).comp hA
  simpa only [transpose_pow, transpose_zero] using hlim

/-- `Aᵀ` is Schur stable if and only if `A` is Schur stable. -/
theorem isSchurStable_transpose_iff {A : Matrix n n ℝ} :
    Aᵀ.IsSchurStable ↔ A.IsSchurStable :=
  ⟨fun h ↦ by simpa using h.transpose, IsSchurStable.transpose⟩

/-- **Detectability–stabilizability transpose duality**: `(A, C)` is detectable if and only if
`(Aᵀ, Cᵀ)` is stabilizable. -/
theorem isDetectable_iff_isStabilizable_transpose [Fintype p] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} :
    IsDetectable A C ↔ IsStabilizable Aᵀ Cᵀ := by
  rw [isDetectable_iff, isStabilizable_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨Lᵀ, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨Kᵀ, ?_⟩⟩
  · have htr := hL.transpose
    rwa [transpose_sub, transpose_mul] at htr
  · have htr := hK.transpose
    simpa [transpose_sub, transpose_mul] using htr

/-- **Stabilizability–detectability transpose duality**: `(A, B)` is stabilizable if and only if
`(Aᵀ, Bᵀ)` is detectable. -/
theorem isStabilizable_iff_isDetectable_transpose [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} :
    IsStabilizable A B ↔ IsDetectable Aᵀ Bᵀ := by
  rw [isDetectable_iff_isStabilizable_transpose, transpose_transpose, transpose_transpose]

end TelescopingAndDuality

end Matrix
