module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Abs-Linear Forms, Signature Matrices, and Polyhedral Signature Domains

Reusable algebraic and polyhedral theory of abs-linear forms and their signature domains on
finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)`. An abs-linear form isolates all
nonsmoothness inside a finite vector of switching variables `z ∈ EuclideanSpace ℝ (Fin s)` governed
by strictly lower-triangular linear and absolute-value feedback matrices `M` and `L`. Fixing a
three-valued sign vector `σ : Fin s → SignValue` yields an invertible unit-lower-triangular matrix
`1 - M - L * signatureDiagMatrix σ`, continuous affine branch maps `branchSwitchAffine` and
`branchEvalAffine`, convex relatively open signature domains `signatureDomain`, convex polyhedral
closures `closure (A.signatureDomain σ)` (`TauCeti.IsConvexPolyhedron`), compact minimum attainment,
and boundary-closure monotonicity across adjacent signature domains.

## Main declarations

- `PaperLib.Optimization.SignValue`, `PaperLib.Optimization.card_signValue`,
  `PaperLib.Optimization.card_signValue_vec`, `PaperLib.Optimization.SignValue.toReal`,
  `PaperLib.Optimization.SignValue.ofReal`, `PaperLib.Optimization.SignValue.toReal_ofReal_mul`,
  `PaperLib.Optimization.SignValue.convex_ofReal_preimage`:
  three-valued sign type `{-1, 0, 1}`, cardinality `3 ^ s` of signature vectors, real embedding,
  sign extraction, and convexity of sign preimages.
- `PaperLib.Optimization.euclidAbs`, `PaperLib.Optimization.lipschitzWith_euclidAbs`,
  `PaperLib.Optimization.euclidMulVec`, `PaperLib.Optimization.exists_lipschitzWith_euclidMulVec`,
  `PaperLib.Optimization.signatureDiagMatrix`: coordinatewise Euclidean absolute value,
  matrix-vector action on `EuclideanSpace`, and diagonal signature matrices.
- `PaperLib.Optimization.AbsLinearForm`, `PaperLib.Optimization.AbsLinearForm.switchVec`,
  `PaperLib.Optimization.AbsLinearForm.existsUnique_switchVec_fixedPoint`,
  `PaperLib.Optimization.AbsLinearForm.eval`,
  `PaperLib.Optimization.AbsLinearForm.exists_lipschitzWith_switchVec`,
  `PaperLib.Optimization.AbsLinearForm.exists_lipschitzWith_eval`,
  `PaperLib.Optimization.AbsLinearForm.switchVec_smul_of_nonneg`,
  `PaperLib.Optimization.AbsLinearForm.eval_smul_of_nonneg`,
  `PaperLib.Optimization.AbsLinearForm.recenter`:
  abs-linear forms, unique recursive triangular switching evaluation, global Lipschitz regularity,
  positive homogeneity of homogeneous forms, and affine re-centering.
- `PaperLib.Optimization.AbsLinearForm.signature`,
  `PaperLib.Optimization.AbsLinearForm.signatureDomain`,
  `PaperLib.Optimization.AbsLinearForm.pairwise_disjoint_signatureDomain`,
  `PaperLib.Optimization.AbsLinearForm.iUnion_signatureDomain`,
  `PaperLib.Optimization.AbsLinearForm.isUnit_one_sub_branchMat`,
  `PaperLib.Optimization.AbsLinearForm.branchSwitchAffine`,
  `PaperLib.Optimization.AbsLinearForm.branchEvalAffine`,
  `PaperLib.Optimization.AbsLinearForm.mem_signatureDomain_iff_branchSwitch`,
  `PaperLib.Optimization.AbsLinearForm.convex_signatureDomain`,
  `PaperLib.Optimization.AbsLinearForm.exists_isOpen_signatureDomain_eq_inter`,
  `PaperLib.Optimization.AbsLinearForm.switchVec_eq_branchSwitch_of_mem_closure`,
  `PaperLib.Optimization.AbsLinearForm.eval_eq_branchEval_of_mem_closure`,
  `PaperLib.Optimization.AbsLinearForm.isConvexPolyhedron_closure_signatureDomain`,
  `PaperLib.Optimization.AbsLinearForm.exists_isMinOn_closure_signatureDomain_inter`,
  `PaperLib.Optimization.AbsLinearForm.signatureDomain_subset_closure_of_mem_closure`,
  `PaperLib.Optimization.AbsLinearForm.closure_signatureDomain_subset_of_mem_closure`:
  finite signature partition, unit-lower-triangular affine branches, polyhedral closures, compact
  minimization, and boundary-closure monotonicity.
- `PaperLib.Optimization.fin2AbsLinearWitness`,
  `PaperLib.Optimization.fin2AbsLinearWitness_distinct_nonempty`,
  `PaperLib.Optimization.fin2AbsLinearWitness_boundary_mono`,
  `PaperLib.Optimization.fin2AbsLinearWitness_not_convexOn_and_piecewise_affine`:
  two-variable two-switching-variable coupled abs-linear benchmark witness.

## References

* Timo Kreimeier, Sebastian Pokutta, Andrea Walther, Zev Woodstock, *On a Frank-Wolfe Approach
  for Abs-smooth Functions*, arXiv:2303.09881 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix NNReal

namespace PaperLib.Optimization

/-! ### Three-valued sign type and signature vectors -/

/-- Three-valued scalar sign representing strict negativity, zero, and strict positivity. -/
inductive SignValue : Type
  /-- Strict negative sign (`-1`). -/
  | neg
  /-- Zero sign (`0`). -/
  | zero
  /-- Strict positive sign (`1`). -/
  | pos
  deriving DecidableEq, Repr

/-- Finite enumeration of the three-valued sign type `SignValue`. -/
instance instFintypeSignValue : Fintype SignValue where
  elems := {.neg, .zero, .pos}
  complete σ := by cases σ <;> decide

/-- The three-valued sign type `SignValue` has cardinality `3`. -/
@[simp]
theorem card_signValue : Fintype.card SignValue = 3 := by rfl

/-- The type of signature vectors `Fin s → SignValue` in dimension `s` has cardinality `3 ^ s`. -/
theorem card_signValue_vec (s : ℕ) : Fintype.card (Fin s → SignValue) = 3 ^ s := by simp

namespace SignValue

/-- Numerical embedding of `SignValue` into `ℝ` taking values `-1`, `0`, and `1`. -/
def toReal : SignValue → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Numerical evaluation of `SignValue.neg` is `-1`. -/
@[simp, grind =] theorem toReal_neg : neg.toReal = -1 := by rfl

/-- Numerical evaluation of `SignValue.zero` is `0`. -/
@[simp, grind =] theorem toReal_zero : zero.toReal = 0 := by rfl

/-- Numerical evaluation of `SignValue.pos` is `1`. -/
@[simp, grind =] theorem toReal_pos : pos.toReal = 1 := by rfl

/-- The real embedding `SignValue.toReal` is injective. -/
theorem toReal_injective : Function.Injective toReal := fun a b h ↦ by
  cases a <;> cases b <;> first | rfl | norm_num [toReal] at h

/-- Every sign value has real magnitude at most `1`. -/
theorem abs_toReal_le_one (σ : SignValue) : |σ.toReal| ≤ 1 := by cases σ <;> norm_num

/-- Every sign value embeds into the three-element real set `{-1, 0, 1}`. -/
theorem toReal_mem_set (σ : SignValue) : σ.toReal ∈ ({-1, 0, 1} : Set ℝ) := by cases σ <;> simp

/-- Three-valued sign `sgn(t)` of a real scalar `t`. -/
noncomputable def ofReal (t : ℝ) : SignValue :=
  if 0 < t then .pos else if t < 0 then .neg else .zero

/-- Definitional unfolding lemma for `SignValue.ofReal`. -/
theorem ofReal_def (t : ℝ) :
    ofReal t = if 0 < t then .pos else if t < 0 then .neg else .zero := by rfl

/-- `SignValue.ofReal t` equals `.pos` if and only if `0 < t`. -/
@[simp, grind =]
theorem ofReal_eq_pos_iff {t : ℝ} : ofReal t = .pos ↔ 0 < t := by
  rw [ofReal_def]; split_ifs with h1 h2 <;> simp [h1]

/-- `SignValue.ofReal t` equals `.neg` if and only if `t < 0`. -/
@[simp, grind =]
theorem ofReal_eq_neg_iff {t : ℝ} : ofReal t = .neg ↔ t < 0 := by
  rw [ofReal_def]
  split_ifs with h1 h2
  · exact ⟨nofun, fun h ↦ absurd (h1.trans h) (lt_irrefl 0)⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨nofun, fun h ↦ absurd h h2⟩

/-- `SignValue.ofReal t` equals `.zero` if and only if `t = 0`. -/
@[simp, grind =]
theorem ofReal_eq_zero_iff {t : ℝ} : ofReal t = .zero ↔ t = 0 := by
  rw [ofReal_def]
  split_ifs with h1 h2
  · exact ⟨nofun, fun h ↦ absurd (h ▸ h1) (lt_irrefl 0)⟩
  · exact ⟨nofun, fun h ↦ absurd (h ▸ h2) (lt_irrefl 0)⟩
  · exact ⟨fun _ ↦ le_antisymm (not_lt.mp h1) (not_lt.mp h2), fun _ ↦ rfl⟩

/-- The three-valued sign of `0` is `.zero`. -/
@[simp] theorem ofReal_zero : ofReal 0 = .zero := by simp

/-- Multiplying a real scalar on the left by its three-valued sign yields its absolute value. -/
theorem toReal_ofReal_mul (t : ℝ) : (ofReal t).toReal * t = |t| := by
  rw [ofReal_def]
  split_ifs with h1 h2
  · simp [abs_of_pos h1]
  · simp [abs_of_neg h2]
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

/-- Multiplying a real scalar on the right by its three-valued sign yields its absolute value. -/
theorem mul_toReal_ofReal (t : ℝ) : t * (ofReal t).toReal = |t| := by
  rw [mul_comm, toReal_ofReal_mul]

/-- For each fixed sign `σ : SignValue`, the preimage `{t : ℝ | SignValue.ofReal t = σ}` is a
convex subset of `ℝ`. -/
theorem convex_ofReal_preimage (σ : SignValue) : Convex ℝ {t : ℝ | ofReal t = σ} := by
  cases σ
  · simp only [ofReal_eq_neg_iff]; exact convex_Iio 0
  · simp only [ofReal_eq_zero_iff]; exact convex_singleton 0
  · simp only [ofReal_eq_pos_iff]; exact convex_Ioi 0

end SignValue

/-! ### Coordinatewise Euclidean absolute value, matrix action, and signature matrices -/

/-- Coordinatewise absolute value `|z| = (|z_0|, ..., |z_{s-1}|)` on `EuclideanSpace ℝ (Fin s)`. -/
@[expose] def euclidAbs {s : ℕ} (z : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun i ↦ |z i|)

/-- Definitional unfolding lemma for `euclidAbs`. -/
theorem euclidAbs_def {s : ℕ} (z : EuclideanSpace ℝ (Fin s)) :
    euclidAbs z = WithLp.toLp 2 (fun i ↦ |z i|) := by rfl

/-- Coordinatewise evaluation of `euclidAbs`. -/
@[simp, grind =]
theorem euclidAbs_apply {s : ℕ} (z : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    euclidAbs z i = |z i| := by rfl

/-- The coordinatewise Euclidean absolute value maps `0` to `0`. -/
@[simp]
theorem euclidAbs_zero {s : ℕ} : euclidAbs (0 : EuclideanSpace ℝ (Fin s)) = 0 := by ext i; simp

/-- Nonnegative scalar homogeneity of the coordinatewise Euclidean absolute value. -/
theorem euclidAbs_smul_of_nonneg {s : ℕ} {α : ℝ} (hα : 0 ≤ α) (z : EuclideanSpace ℝ (Fin s)) :
    euclidAbs (α • z) = α • euclidAbs z := by
  ext i; simp [abs_mul, abs_of_nonneg hα]

/-- The coordinatewise absolute value preserves the Euclidean `L²` norm. -/
@[simp]
theorem norm_euclidAbs {s : ℕ} (z : EuclideanSpace ℝ (Fin s)) : ‖euclidAbs z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp

/-- The coordinatewise Euclidean absolute value is nonexpansive in Euclidean norm. -/
theorem norm_euclidAbs_sub_le {s : ℕ} (u v : EuclideanSpace ℝ (Fin s)) :
    ‖euclidAbs u - euclidAbs v‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, euclidAbs_apply]
  exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (u i) (v i))

/-- The coordinatewise Euclidean absolute value is `1`-Lipschitz. -/
theorem lipschitzWith_euclidAbs {s : ℕ} : LipschitzWith 1 (euclidAbs (s := s)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [dist_eq_norm] using norm_euclidAbs_sub_le u v

/-- Continuity of the coordinatewise Euclidean absolute value. -/
theorem continuous_euclidAbs {s : ℕ} : Continuous (euclidAbs (s := s)) :=
  lipschitzWith_euclidAbs.continuous

/-- Matrix-vector multiplication on finite-dimensional real `EuclideanSpace`. -/
@[expose] def euclidMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Definitional unfolding lemma for `euclidMulVec`. -/
theorem euclidMulVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl

/-- Coordinatewise evaluation of `euclidMulVec`. -/
@[simp, grind =]
theorem euclidMulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    euclidMulVec A x i = ∑ j : Fin n, A i j * x j := by rfl

private lemma euclidMulVec_eq_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec A x = A.toEuclideanLin x := by rfl

/-- `euclidMulVec A` maps the zero vector to `0`. -/
@[simp]
theorem euclidMulVec_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    euclidMulVec A 0 = 0 := map_zero A.toEuclideanLin

/-- Additivity of `euclidMulVec` in the vector argument. -/
theorem euclidMulVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec A (x + y) = euclidMulVec A x + euclidMulVec A y := map_add A.toEuclideanLin x y

/-- Subtraction compatibility of `euclidMulVec` in the vector argument. -/
theorem euclidMulVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec A (x - y) = euclidMulVec A x - euclidMulVec A y := map_sub A.toEuclideanLin x y

/-- Scalar homogeneity of `euclidMulVec` in the vector argument. -/
theorem euclidMulVec_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec A (c • x) = c • euclidMulVec A x := map_smul A.toEuclideanLin c x

private lemma euclidMulVec_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec 1 x = x := by simp [euclidMulVec_eq_toEuclideanLin]

private lemma euclidMulVec_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec (A * B) x = euclidMulVec A (euclidMulVec B x) := by
  simp [euclidMulVec_def, Matrix.mulVec_mulVec]

private lemma euclidMulVec_sub_mat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidMulVec (A - B) x = euclidMulVec A x - euclidMulVec B x := by
  simp [euclidMulVec_eq_toEuclideanLin]

/-- Every matrix-vector operator `euclidMulVec A` is globally Lipschitz continuous. -/
theorem exists_lipschitzWith_euclidMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (euclidMulVec A) :=
  ⟨‖A.toEuclideanLin.toContinuousLinearMap‖₊,
    A.toEuclideanLin.toContinuousLinearMap.lipschitzWith⟩

/-- Continuity of `euclidMulVec A` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_euclidMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (euclidMulVec A) :=
  A.toEuclideanLin.toContinuousLinearMap.continuous

/-- Diagonal signature matrix `Σ = diag(σ)` in `Matrix (Fin s) (Fin s) ℝ` associated with a
signature vector `σ : Fin s → SignValue`. -/
def signatureDiagMatrix {s : ℕ} (σ : Fin s → SignValue) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.diagonal (fun i ↦ (σ i).toReal)

/-- Definitional unfolding lemma for `signatureDiagMatrix`. -/
theorem signatureDiagMatrix_def {s : ℕ} (σ : Fin s → SignValue) :
    signatureDiagMatrix σ = Matrix.diagonal (fun i ↦ (σ i).toReal) := by rfl

/-- Entrywise evaluation of `signatureDiagMatrix`. -/
@[simp, grind =]
theorem signatureDiagMatrix_apply {s : ℕ} (σ : Fin s → SignValue) (i j : Fin s) :
    signatureDiagMatrix σ i j = if i = j then (σ i).toReal else 0 :=
  Matrix.diagonal_apply _ i j

private lemma euclidMulVec_signatureDiagMatrix_apply {s : ℕ} (σ : Fin s → SignValue)
    (z : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    euclidMulVec (signatureDiagMatrix σ) z i = (σ i).toReal * z i := by
  simp [signatureDiagMatrix_apply]

/-! ### Abs-linear forms, unique triangular solvability, regularity, and re-centering -/

/-- An abs-linear form `𝒜 = (c, Z, M, L, d₀, a, b)` on `EuclideanSpace ℝ (Fin n)` with `s`
switching variables, where the switching feedback matrices `M = linSwitch` and `L = absSwitch`
are strictly lower triangular. -/
@[ext]
structure AbsLinearForm (n s : ℕ) where
  /-- Constant switching offset vector `c ∈ ℝ^s`. -/
  constSwitch : EuclideanSpace ℝ (Fin s)
  /-- Input-to-switching matrix `Z ∈ ℝ^{s × n}`. -/
  inputMat : Matrix (Fin s) (Fin n) ℝ
  /-- Strictly lower-triangular linear switching feedback matrix `M ∈ ℝ^{s × s}`. -/
  linSwitch : Matrix (Fin s) (Fin s) ℝ
  /-- Strictly lower-triangular absolute-value switching feedback matrix `L ∈ ℝ^{s × s}`. -/
  absSwitch : Matrix (Fin s) (Fin s) ℝ
  /-- Constant scalar output offset `d₀ ∈ ℝ`. -/
  constVal : ℝ
  /-- Linear input weight vector `a ∈ ℝ^n` in the scalar evaluation. -/
  linInput : EuclideanSpace ℝ (Fin n)
  /-- Linear switching weight vector `b ∈ ℝ^s` in the scalar evaluation. -/
  linOut : EuclideanSpace ℝ (Fin s)
  /-- Strict lower-triangularity of `linSwitch`: entries with `i ≤ j` vanish. -/
  linSwitch_strictLower : ∀ i j : Fin s, i ≤ j → linSwitch i j = 0
  /-- Strict lower-triangularity of `absSwitch`: entries with `i ≤ j` vanish. -/
  absSwitch_strictLower : ∀ i j : Fin s, i ≤ j → absSwitch i j = 0

namespace AbsLinearForm

section Basic

variable {n s : ℕ}

/-- Switching vector `z_𝒜(dx) ∈ EuclideanSpace ℝ (Fin s)` of an abs-linear form `A` at `dx`,
defined recursively along `Fin s` from its strictly lower-triangular dependencies. -/
noncomputable def switchVec (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 <|
    WellFounded.fix (wellFounded_lt (α := Fin s)) fun i rec ↦
      A.constSwitch i + euclidMulVec A.inputMat dx i +
        ∑ j ∈ (Finset.univ.filter (· < i)).attach,
          A.linSwitch i j.val * rec j.val (Finset.mem_filter.mp j.property).2 +
        ∑ j ∈ (Finset.univ.filter (· < i)).attach,
          A.absSwitch i j.val * |rec j.val (Finset.mem_filter.mp j.property).2|

/-- Definitional unfolding lemma for `AbsLinearForm.switchVec`. -/
theorem switchVec_def (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) :
    A.switchVec dx = WithLp.toLp 2 (WellFounded.fix (wellFounded_lt (α := Fin s)) fun i rec ↦
      A.constSwitch i + euclidMulVec A.inputMat dx i +
        ∑ j ∈ (Finset.univ.filter (· < i)).attach,
          A.linSwitch i j.val * rec j.val (Finset.mem_filter.mp j.property).2 +
        ∑ j ∈ (Finset.univ.filter (· < i)).attach,
          A.absSwitch i j.val * |rec j.val (Finset.mem_filter.mp j.property).2|) := by rfl

/-- Explicit strictly lower-triangular coordinate recursion for `AbsLinearForm.switchVec`. -/
theorem switchVec_apply_lt (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    A.switchVec dx i =
      A.constSwitch i + euclidMulVec A.inputMat dx i +
        ∑ j ∈ Finset.univ.filter (· < i), A.linSwitch i j * A.switchVec dx j +
        ∑ j ∈ Finset.univ.filter (· < i), A.absSwitch i j * |A.switchVec dx j| := by
  nth_rw 1 [switchVec_def]
  dsimp only [PiLp.toLp_apply]
  rw [WellFounded.fix_eq]
  congr 1
  · congr 1
    exact Finset.sum_attach (Finset.univ.filter (· < i))
      (fun j ↦ A.linSwitch i j * A.switchVec dx j)
  · exact Finset.sum_attach (Finset.univ.filter (· < i))
      (fun j ↦ A.absSwitch i j * |A.switchVec dx j|)

private lemma sum_strictLower_eq_filter_lt (M : Matrix (Fin s) (Fin s) ℝ)
    (hM : ∀ i j : Fin s, i ≤ j → M i j = 0) (v : Fin s → ℝ) (i : Fin s) :
    ∑ j : Fin s, M i j * v j = ∑ j ∈ Finset.univ.filter (· < i), M i j * v j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
  rw [hM i j hj, zero_mul]

/-- `AbsLinearForm.switchVec` solves the triangular switching equation
`z = c + Z dx + M z + L |z|`. -/
theorem switchVec_eq (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) :
    A.switchVec dx =
      A.constSwitch + euclidMulVec A.inputMat dx +
        euclidMulVec A.linSwitch (A.switchVec dx) +
        euclidMulVec A.absSwitch (euclidAbs (A.switchVec dx)) := by
  ext i
  simp only [PiLp.add_apply, euclidMulVec_apply, euclidAbs_apply]
  rw [A.switchVec_apply_lt dx i, euclidMulVec_apply,
    sum_strictLower_eq_filter_lt A.linSwitch A.linSwitch_strictLower _ i,
    sum_strictLower_eq_filter_lt A.absSwitch A.absSwitch_strictLower _ i]

/-- Any solution `z` of the switching equation `z = c + Z dx + M z + L |z|` equals
`A.switchVec dx`. -/
theorem eq_switchVec_of_fixedPoint (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin s)}
    (hz : z = A.constSwitch + euclidMulVec A.inputMat dx +
      euclidMulVec A.linSwitch z + euclidMulVec A.absSwitch (euclidAbs z)) :
    z = A.switchVec dx := by
  ext i
  refine WellFounded.induction (C := fun i ↦ z i = A.switchVec dx i) wellFounded_lt i
    fun i ih ↦ ?_
  have hzi := congrArg (fun w : EuclideanSpace ℝ (Fin s) ↦ w i) hz
  simp only [PiLp.add_apply, euclidMulVec_apply, euclidAbs_apply] at hzi
  rw [sum_strictLower_eq_filter_lt A.linSwitch A.linSwitch_strictLower _ i,
    sum_strictLower_eq_filter_lt A.absSwitch A.absSwitch_strictLower _ i] at hzi
  rw [hzi, A.switchVec_apply_lt dx i, euclidMulVec_apply]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_filter.mp hj).2]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_filter.mp hj).2]

/-- Unique solvability of the triangular switching system `z = c + Z dx + M z + L |z|` for every
input `dx ∈ EuclideanSpace ℝ (Fin n)`. -/
theorem existsUnique_switchVec_fixedPoint (A : AbsLinearForm n s)
    (dx : EuclideanSpace ℝ (Fin n)) :
    ∃! z : EuclideanSpace ℝ (Fin s),
      z = A.constSwitch + euclidMulVec A.inputMat dx +
        euclidMulVec A.linSwitch z + euclidMulVec A.absSwitch (euclidAbs z) :=
  ⟨A.switchVec dx, A.switchVec_eq dx, fun _ hz ↦ A.eq_switchVec_of_fixedPoint dx hz⟩

/-- Scalar evaluation `ψ_𝒜(dx) = d₀ + ⟪a, dx⟫ + ⟪b, z_𝒜(dx)⟫` of an abs-linear form `A`. -/
noncomputable def eval (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A.constVal + inner ℝ A.linInput dx + inner ℝ A.linOut (A.switchVec dx)

/-- Definitional unfolding lemma for `AbsLinearForm.eval`. -/
theorem eval_def (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) :
    A.eval dx = A.constVal + inner ℝ A.linInput dx + inner ℝ A.linOut (A.switchVec dx) := by rfl

private lemma abs_apply_le_norm (w : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    |w i| ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)

private lemma lipschitzWith_switchVec_coord (A : AbsLinearForm n s) (i : Fin s) :
    ∃ K : ℝ≥0, LipschitzWith K (fun dx ↦ A.switchVec dx i) := by
  refine WellFounded.induction
    (C := fun i ↦ ∃ K : ℝ≥0, LipschitzWith K (fun dx ↦ A.switchVec dx i)) wellFounded_lt i
    fun i ih ↦ ?_
  obtain ⟨Kin, hKin⟩ := exists_lipschitzWith_euclidMulVec A.inputMat
  let S := Finset.univ.filter (· < i)
  choose Kcoord hKcoord using fun j : S ↦ ih j.val (Finset.mem_filter.mp j.property).2
  refine ⟨Kin + ∑ j ∈ S.attach, (‖A.linSwitch i j.val‖₊ + ‖A.absSwitch i j.val‖₊) * Kcoord j,
    LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, A.switchVec_apply_lt u i, A.switchVec_apply_lt v i]
  have hsplit : (A.constSwitch i + euclidMulVec A.inputMat u i +
        ∑ j ∈ S, A.linSwitch i j * A.switchVec u j +
        ∑ j ∈ S, A.absSwitch i j * |A.switchVec u j|) -
      (A.constSwitch i + euclidMulVec A.inputMat v i +
        ∑ j ∈ S, A.linSwitch i j * A.switchVec v j +
        ∑ j ∈ S, A.absSwitch i j * |A.switchVec v j|) =
      (euclidMulVec A.inputMat u - euclidMulVec A.inputMat v) i +
        ∑ j ∈ S, (A.linSwitch i j * (A.switchVec u j - A.switchVec v j) +
          A.absSwitch i j * (|A.switchVec u j| - |A.switchVec v j|)) := by
    rw [PiLp.sub_apply]
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hin : |(euclidMulVec A.inputMat u - euclidMulVec A.inputMat v) i| ≤ Kin * ‖u - v‖ :=
    (abs_apply_le_norm _ i).trans (by simpa [dist_eq_norm] using hKin.dist_le_mul u v)
  have hsum : |∑ j ∈ S, (A.linSwitch i j * (A.switchVec u j - A.switchVec v j) +
        A.absSwitch i j * (|A.switchVec u j| - |A.switchVec v j|))| ≤
      (∑ j ∈ S.attach, ((‖A.linSwitch i j.val‖ + ‖A.absSwitch i j.val‖) * (Kcoord j : ℝ))) *
        ‖u - v‖ := by
    rw [← Finset.sum_attach, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hj : |A.switchVec u j.val - A.switchVec v j.val| ≤ Kcoord j * ‖u - v‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using (hKcoord j).dist_le_mul u v
    have hjabs : |(|A.switchVec u j.val| - |A.switchVec v j.val|)| ≤ Kcoord j * ‖u - v‖ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans hj
    calc
      |A.linSwitch i j.val * (A.switchVec u j.val - A.switchVec v j.val) +
          A.absSwitch i j.val * (|A.switchVec u j.val| - |A.switchVec v j.val|)|
        ≤ |A.linSwitch i j.val| * |A.switchVec u j.val - A.switchVec v j.val| +
            |A.absSwitch i j.val| * |(|A.switchVec u j.val| - |A.switchVec v j.val|)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ |A.linSwitch i j.val| * (Kcoord j * ‖u - v‖) +
            |A.absSwitch i j.val| * (Kcoord j * ‖u - v‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hjabs (abs_nonneg _))
      _ = (‖A.linSwitch i j.val‖ + ‖A.absSwitch i j.val‖) * (Kcoord j : ℝ) * ‖u - v‖ := by
          simp only [Real.norm_eq_abs]; ring
  refine (abs_add_le _ _).trans ((add_le_add hin hsum).trans_eq ?_)
  push_cast [NNReal.coe_sum, coe_nnNorm]
  ring

/-- The switching map `AbsLinearForm.switchVec` is globally Lipschitz continuous on
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_lipschitzWith_switchVec (A : AbsLinearForm n s) :
    ∃ K : ℝ≥0, LipschitzWith K A.switchVec := by
  choose Ki hKi using A.lipschitzWith_switchVec_coord
  refine ⟨∑ i : Fin s, Ki i, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖A.switchVec u - A.switchVec v‖ ^ 2 ≤
      (∑ i : Fin s, |A.switchVec u i - A.switchVec v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [PiLp.sub_apply, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : Fin s ↦ |A.switchVec u i - A.switchVec v i|) (fun _ _ ↦ abs_nonneg _)
  have h1 : ‖A.switchVec u - A.switchVec v‖ ≤ ∑ i : Fin s, |A.switchVec u i - A.switchVec v i| :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
  have h2 : ∑ i : Fin s, |A.switchVec u i - A.switchVec v i| ≤
      (∑ i : Fin s, (Ki i : ℝ)) * ‖u - v‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [Real.dist_eq, dist_eq_norm] using (hKi i).dist_le_mul u v
  exact h1.trans (by simpa [NNReal.coe_sum] using h2)

/-- Continuity of the switching map `AbsLinearForm.switchVec`. -/
theorem continuous_switchVec (A : AbsLinearForm n s) : Continuous A.switchVec :=
  let ⟨_, hK⟩ := A.exists_lipschitzWith_switchVec; hK.continuous

/-- The scalar evaluation `AbsLinearForm.eval` is globally Lipschitz continuous on
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_lipschitzWith_eval (A : AbsLinearForm n s) :
    ∃ K : ℝ≥0, LipschitzWith K A.eval := by
  obtain ⟨Kz, hKz⟩ := A.exists_lipschitzWith_switchVec
  refine ⟨‖A.linInput‖₊ + ‖A.linOut‖₊ * Kz, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have hdiff : A.eval u - A.eval v =
      inner ℝ A.linInput (u - v) + inner ℝ A.linOut (A.switchVec u - A.switchVec v) := by
    simp only [eval_def, inner_sub_right]; ring
  rw [hdiff]
  have hcs1 := abs_real_inner_le_norm A.linInput (u - v)
  have hcs2 : |inner ℝ A.linOut (A.switchVec u - A.switchVec v)| ≤
      ‖A.linOut‖ * (Kz * ‖u - v‖) := by
    refine (abs_real_inner_le_norm A.linOut _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [dist_eq_norm] using hKz.dist_le_mul u v
  calc
    |inner ℝ A.linInput (u - v) + inner ℝ A.linOut (A.switchVec u - A.switchVec v)|
      ≤ |inner ℝ A.linInput (u - v)| + |inner ℝ A.linOut (A.switchVec u - A.switchVec v)| :=
        abs_add_le _ _
    _ ≤ ‖A.linInput‖ * ‖u - v‖ + ‖A.linOut‖ * (Kz * ‖u - v‖) := add_le_add hcs1 hcs2
    _ = ↑(‖A.linInput‖₊ + ‖A.linOut‖₊ * Kz) * ‖u - v‖ := by push_cast [coe_nnNorm]; ring

/-- Continuity of the scalar evaluation `AbsLinearForm.eval`. -/
theorem continuous_eval (A : AbsLinearForm n s) : Continuous A.eval :=
  let ⟨_, hK⟩ := A.exists_lipschitzWith_eval; hK.continuous

/-- Nonnegative homogeneity of `AbsLinearForm.switchVec` when the constant switching offset
vanishes (`A.constSwitch = 0`). -/
theorem switchVec_smul_of_nonneg (A : AbsLinearForm n s) (hc : A.constSwitch = 0) {α : ℝ}
    (hα : 0 ≤ α) (dx : EuclideanSpace ℝ (Fin n)) :
    A.switchVec (α • dx) = α • A.switchVec dx := by
  symm
  refine A.eq_switchVec_of_fixedPoint (α • dx) ?_
  calc
    α • A.switchVec dx
      = α • (A.constSwitch + euclidMulVec A.inputMat dx +
          euclidMulVec A.linSwitch (A.switchVec dx) +
          euclidMulVec A.absSwitch (euclidAbs (A.switchVec dx))) := by rw [← A.switchVec_eq dx]
    _ = A.constSwitch + euclidMulVec A.inputMat (α • dx) +
          euclidMulVec A.linSwitch (α • A.switchVec dx) +
          euclidMulVec A.absSwitch (euclidAbs (α • A.switchVec dx)) := by
        simp [hc, euclidMulVec_smul, euclidAbs_smul_of_nonneg hα]

/-- Nonnegative homogeneity of `AbsLinearForm.eval` when both constant offsets vanish
(`A.constSwitch = 0` and `A.constVal = 0`). -/
theorem eval_smul_of_nonneg (A : AbsLinearForm n s) (hc : A.constSwitch = 0)
    (hd : A.constVal = 0) {α : ℝ} (hα : 0 ≤ α) (dx : EuclideanSpace ℝ (Fin n)) :
    A.eval (α • dx) = α * A.eval dx := by
  simp only [eval_def, hd, A.switchVec_smul_of_nonneg hc hα dx, inner_smul_right]; ring

/-- Re-centered and scaled abs-linear form `𝒜_{x̄, α}` satisfying
`z_{𝒜_{x̄, α}}(v) = z_𝒜(α • (v - x̄))` and `ψ_{𝒜_{x̄, α}}(v) = ψ_𝒜(α • (v - x̄))`. -/
noncomputable def recenter (A : AbsLinearForm n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    AbsLinearForm n s where
  constSwitch := A.constSwitch - α • euclidMulVec A.inputMat xBar
  inputMat := α • A.inputMat
  linSwitch := A.linSwitch
  absSwitch := A.absSwitch
  constVal := A.constVal - α * inner ℝ A.linInput xBar
  linInput := α • A.linInput
  linOut := A.linOut
  linSwitch_strictLower := A.linSwitch_strictLower
  absSwitch_strictLower := A.absSwitch_strictLower

/-- Definitional unfolding lemma for `AbsLinearForm.recenter`. -/
theorem recenter_def (A : AbsLinearForm n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    A.recenter xBar α =
      { constSwitch := A.constSwitch - α • euclidMulVec A.inputMat xBar
        inputMat := α • A.inputMat
        linSwitch := A.linSwitch
        absSwitch := A.absSwitch
        constVal := A.constVal - α * inner ℝ A.linInput xBar
        linInput := α • A.linInput
        linOut := A.linOut
        linSwitch_strictLower := A.linSwitch_strictLower
        absSwitch_strictLower := A.absSwitch_strictLower } := by rfl

/-- Switching vector of the re-centered abs-linear form `A.recenter xBar α`. -/
@[simp]
theorem switchVec_recenter (A : AbsLinearForm n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A.recenter xBar α).switchVec v = A.switchVec (α • (v - xBar)) := by
  symm
  refine (A.recenter xBar α).eq_switchVec_of_fixedPoint v ?_
  have hshift :
      A.constSwitch - α • euclidMulVec A.inputMat xBar + euclidMulVec (α • A.inputMat) v =
        A.constSwitch + euclidMulVec A.inputMat (α • (v - xBar)) := by
    have hsmul : euclidMulVec (α • A.inputMat) v = α • euclidMulVec A.inputMat v := by
      simp [euclidMulVec_eq_toEuclideanLin]
    rw [hsmul, euclidMulVec_smul, euclidMulVec_sub, smul_sub]
    abel
  simpa [recenter_def, hshift] using A.switchVec_eq (α • (v - xBar))

/-- Scalar evaluation of the re-centered abs-linear form `A.recenter xBar α`. -/
@[simp]
theorem eval_recenter (A : AbsLinearForm n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A.recenter xBar α).eval v = A.eval (α • (v - xBar)) := by
  simp only [eval_def, switchVec_recenter]
  simp only [recenter_def, inner_smul_left, inner_smul_right, inner_sub_right, conj_trivial]
  ring

end Basic

/-! ### Signature domains, affine branches, polyhedral closures, and boundary monotonicity -/

section SignatureDomains

variable {n s : ℕ}

/-- Signature map `σ_𝒜(dx)_i = sgn(z_𝒜(dx)_i)` assigning a sign vector in `Fin s → SignValue`
to each input `dx ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def signature (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) :
    Fin s → SignValue :=
  fun i ↦ SignValue.ofReal (A.switchVec dx i)

/-- Definitional unfolding lemma for `AbsLinearForm.signature`. -/
theorem signature_def (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) :
    A.signature dx = fun i ↦ SignValue.ofReal (A.switchVec dx i) := by rfl

/-- Coordinatewise evaluation of `AbsLinearForm.signature`. -/
@[simp, grind =]
theorem signature_apply (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    A.signature dx i = SignValue.ofReal (A.switchVec dx i) := by rfl

/-- Signature domain `P_σ(𝒜) = {dx | σ_𝒜(dx) = σ}` consisting of all inputs realizing the
signature vector `σ : Fin s → SignValue`. -/
def signatureDomain (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {dx | A.signature dx = σ}

/-- Definitional unfolding lemma for `AbsLinearForm.signatureDomain`. -/
theorem signatureDomain_def (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    A.signatureDomain σ = {dx | A.signature dx = σ} := by rfl

/-- Membership in `A.signatureDomain σ` is equality of `A.signature dx` with `σ`. -/
@[simp, grind =]
theorem mem_signatureDomain_iff (A : AbsLinearForm n s) (σ : Fin s → SignValue)
    {dx : EuclideanSpace ℝ (Fin n)} :
    dx ∈ A.signatureDomain σ ↔ A.signature dx = σ := by rfl

/-- Every vector belongs to the signature domain of its own signature. -/
theorem mem_signatureDomain_self (A : AbsLinearForm n s) (dx : EuclideanSpace ℝ (Fin n)) :
    dx ∈ A.signatureDomain (A.signature dx) := by rfl

/-- Distinct signature vectors define disjoint signature domains. -/
theorem pairwise_disjoint_signatureDomain (A : AbsLinearForm n s) :
    Pairwise fun σ τ ↦ Disjoint (A.signatureDomain σ) (A.signatureDomain τ) :=
  fun _ _ hστ ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hστ (h1.symm.trans h2)

/-- The finite family of `3 ^ s` signature domains covers `EuclideanSpace ℝ (Fin n)`. -/
theorem iUnion_signatureDomain (A : AbsLinearForm n s) :
    (⋃ σ : Fin s → SignValue, A.signatureDomain σ) = Set.univ :=
  Set.eq_univ_of_forall fun dx ↦ Set.mem_iUnion.mpr ⟨A.signature dx, A.mem_signatureDomain_self dx⟩

private lemma pow_apply_eq_zero_of_strictLower (N : Matrix (Fin s) (Fin s) ℝ)
    (hN : ∀ i j : Fin s, i ≤ j → N i j = 0) :
    ∀ (k : ℕ) (i j : Fin s), i.val < j.val + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [hne]
  | k + 1, i, j, hij => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmj : m ≤ j
      · rw [hN m j hmj, mul_zero]
      · have : j.val + 1 ≤ m.val := Nat.succ_le_of_lt (lt_of_not_ge hmj)
        rw [pow_apply_eq_zero_of_strictLower N hN k i m (by omega), zero_mul]

/-- For every signature vector `σ : Fin s → SignValue`, the unit-lower-triangular matrix
`1 - M - L * signatureDiagMatrix σ` is invertible. -/
theorem isUnit_one_sub_branchMat (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    IsUnit (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ) := by
  let N : Matrix (Fin s) (Fin s) ℝ := A.linSwitch + A.absSwitch * signatureDiagMatrix σ
  rw [sub_sub]
  have hN : ∀ i j : Fin s, i ≤ j → N i j = 0 := fun i j hij ↦ by
    simp only [N, Matrix.add_apply, signatureDiagMatrix_def, Matrix.mul_diagonal]
    rw [A.linSwitch_strictLower i j hij, A.absSwitch_strictLower i j hij, zero_mul, add_zero]
  have hNs : N ^ s = 0 := Matrix.ext fun i j ↦
    pow_apply_eq_zero_of_strictLower N hN s i j (by omega)
  let S : Matrix (Fin s) (Fin s) ℝ := ∑ k ∈ Finset.range s, N ^ k
  have hmul1 : (1 - N) * S = 1 := by
    calc
      (1 - N) * S = ∑ k ∈ Finset.range s, (N ^ k - N ^ (k + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_mul, one_mul, pow_succ']
      _ = N ^ 0 - N ^ s := Finset.sum_range_sub' (fun k ↦ N ^ k) s
      _ = 1 := by rw [pow_zero, hNs, sub_zero]
  have hmul2 : S * (1 - N) = 1 := by
    calc
      S * (1 - N) = ∑ k ∈ Finset.range s, (N ^ k - N ^ (k + 1)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_sub, mul_one, pow_succ]
      _ = N ^ 0 - N ^ s := Finset.sum_range_sub' (fun k ↦ N ^ k) s
      _ = 1 := by rw [pow_zero, hNs, sub_zero]
  exact ⟨⟨1 - N, S, hmul1, hmul2⟩, rfl⟩

/-- Continuous affine branch switching map
`z^{[σ]}(dx) = (1 - M - L * signatureDiagMatrix σ)⁻¹ (c + Z dx)`. -/
noncomputable def branchSwitchAffine (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] EuclideanSpace ℝ (Fin s) :=
  let invMap := (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ)⁻¹.toEuclideanLin
  invMap.toContinuousLinearMap.toContinuousAffineMap.comp
    (ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) A.constSwitch +
      A.inputMat.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap)

/-- Definitional unfolding lemma for `AbsLinearForm.branchSwitchAffine`. -/
theorem branchSwitchAffine_def (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    A.branchSwitchAffine σ =
      ((1 - A.linSwitch - A.absSwitch *
        signatureDiagMatrix σ)⁻¹.toEuclideanLin.toContinuousLinearMap).toContinuousAffineMap.comp
        (ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) A.constSwitch +
          A.inputMat.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap) := by rfl

/-- Evaluation formula for `AbsLinearForm.branchSwitchAffine`. -/
@[simp, grind =]
theorem branchSwitchAffine_apply (A : AbsLinearForm n s) (σ : Fin s → SignValue)
    (dx : EuclideanSpace ℝ (Fin n)) :
    A.branchSwitchAffine σ dx =
      euclidMulVec (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ)⁻¹
        (A.constSwitch + euclidMulVec A.inputMat dx) := by rfl

/-- Continuous affine branch evaluation map
`ψ^{[σ]}(dx) = d₀ + ⟪a, dx⟫ + ⟪b, z^{[σ]}(dx)⟫`. -/
noncomputable def branchEvalAffine (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) A.constVal +
    (innerSL ℝ A.linInput).toContinuousAffineMap +
    (innerSL ℝ A.linOut).toContinuousAffineMap.comp (A.branchSwitchAffine σ)

/-- Definitional unfolding lemma for `AbsLinearForm.branchEvalAffine`. -/
theorem branchEvalAffine_def (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    A.branchEvalAffine σ =
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) A.constVal +
        (innerSL ℝ A.linInput).toContinuousAffineMap +
        (innerSL ℝ A.linOut).toContinuousAffineMap.comp (A.branchSwitchAffine σ) := by rfl

/-- Evaluation formula for `AbsLinearForm.branchEvalAffine`. -/
@[simp, grind =]
theorem branchEvalAffine_apply (A : AbsLinearForm n s) (σ : Fin s → SignValue)
    (dx : EuclideanSpace ℝ (Fin n)) :
    A.branchEvalAffine σ dx =
      A.constVal + inner ℝ A.linInput dx + inner ℝ A.linOut (A.branchSwitchAffine σ dx) := by rfl

private lemma branchMat_mul_inv (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ) *
      (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (A.isUnit_one_sub_branchMat σ))

private lemma inv_mul_branchMat (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ)⁻¹ *
      (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (A.isUnit_one_sub_branchMat σ))

private lemma euclidMulVec_branchMat_eq_iff (A : AbsLinearForm n s) (σ : Fin s → SignValue)
    (dx : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin s)) :
    euclidMulVec (1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ) z =
      A.constSwitch + euclidMulVec A.inputMat dx ↔
      z = A.branchSwitchAffine σ dx := by
  let B := 1 - A.linSwitch - A.absSwitch * signatureDiagMatrix σ
  constructor
  · intro hz
    calc
      z = euclidMulVec (B⁻¹ * B) z := by rw [A.inv_mul_branchMat σ, euclidMulVec_one]
      _ = euclidMulVec B⁻¹ (euclidMulVec B z) := euclidMulVec_mul B⁻¹ B z
      _ = A.branchSwitchAffine σ dx := by rw [hz, branchSwitchAffine_apply]
  · rintro rfl
    rw [branchSwitchAffine_apply, ← euclidMulVec_mul, A.branchMat_mul_inv σ, euclidMulVec_one]

private lemma switchVec_eq_branchSwitch_of_euclidAbs_eq (A : AbsLinearForm n s)
    (σ : Fin s → SignValue) {dx : EuclideanSpace ℝ (Fin n)}
    (habs : euclidAbs (A.switchVec dx) = euclidMulVec (signatureDiagMatrix σ) (A.switchVec dx)) :
    A.switchVec dx = A.branchSwitchAffine σ dx := by
  rw [← A.euclidMulVec_branchMat_eq_iff σ dx]
  have hsw := A.switchVec_eq dx
  rw [habs, ← euclidMulVec_mul] at hsw
  rw [euclidMulVec_sub_mat, euclidMulVec_sub_mat, euclidMulVec_one]
  calc
    A.switchVec dx - euclidMulVec A.linSwitch (A.switchVec dx) -
        euclidMulVec (A.absSwitch * signatureDiagMatrix σ) (A.switchVec dx)
      = (A.constSwitch + euclidMulVec A.inputMat dx +
          euclidMulVec A.linSwitch (A.switchVec dx) +
          euclidMulVec (A.absSwitch * signatureDiagMatrix σ) (A.switchVec dx)) -
          euclidMulVec A.linSwitch (A.switchVec dx) -
          euclidMulVec (A.absSwitch * signatureDiagMatrix σ) (A.switchVec dx) := by
        nth_rw 1 [hsw]
    _ = A.constSwitch + euclidMulVec A.inputMat dx := by abel

/-- On the signature domain `P_σ(𝒜)`, the switching vector coincides with the continuous affine
branch map `A.branchSwitchAffine σ`. -/
theorem switchVec_eq_branchSwitch_of_mem (A : AbsLinearForm n s) {σ : Fin s → SignValue}
    {dx : EuclideanSpace ℝ (Fin n)} (hdx : dx ∈ A.signatureDomain σ) :
    A.switchVec dx = A.branchSwitchAffine σ dx := by
  refine A.switchVec_eq_branchSwitch_of_euclidAbs_eq σ ?_
  ext i
  have hσi : SignValue.ofReal (A.switchVec dx i) = σ i := congrFun hdx i
  rw [euclidAbs_apply, euclidMulVec_signatureDiagMatrix_apply, ← hσi, SignValue.toReal_ofReal_mul]

/-- On the signature domain `P_σ(𝒜)`, the scalar evaluation coincides with the continuous affine
branch map `A.branchEvalAffine σ`. -/
theorem eval_eq_branchEval_of_mem (A : AbsLinearForm n s) {σ : Fin s → SignValue}
    {dx : EuclideanSpace ℝ (Fin n)} (hdx : dx ∈ A.signatureDomain σ) :
    A.eval dx = A.branchEvalAffine σ dx := by
  rw [eval_def, branchEvalAffine_apply, A.switchVec_eq_branchSwitch_of_mem hdx]

/-- Polyhedral branch characterization of `P_σ(𝒜)` in terms of coordinatewise signs of the affine
branch map `A.branchSwitchAffine σ`. -/
theorem mem_signatureDomain_iff_branchSwitch (A : AbsLinearForm n s) (σ : Fin s → SignValue)
    {dx : EuclideanSpace ℝ (Fin n)} :
    dx ∈ A.signatureDomain σ ↔
      ∀ i : Fin s, SignValue.ofReal (A.branchSwitchAffine σ dx i) = σ i := by
  constructor
  · exact fun hdx i ↦ by rw [← A.switchVec_eq_branchSwitch_of_mem hdx]; exact congrFun hdx i
  · intro hsign
    let z := A.branchSwitchAffine σ dx
    have habs : euclidAbs z = euclidMulVec (signatureDiagMatrix σ) z := by
      ext i
      rw [euclidAbs_apply, euclidMulVec_signatureDiagMatrix_apply, ← hsign i,
        SignValue.toReal_ofReal_mul]
    have hsys := (A.euclidMulVec_branchMat_eq_iff σ dx z).mpr rfl
    rw [euclidMulVec_sub_mat, euclidMulVec_sub_mat, euclidMulVec_one, euclidMulVec_mul,
      ← habs] at hsys
    have hfp : z = A.constSwitch + euclidMulVec A.inputMat dx +
        euclidMulVec A.linSwitch z + euclidMulVec A.absSwitch (euclidAbs z) := by
      rw [← hsys]; abel
    have hzeq : z = A.switchVec dx := A.eq_switchVec_of_fixedPoint dx hfp
    rw [mem_signatureDomain_iff]
    funext i
    rw [signature_apply, ← hzeq, hsign i]

private noncomputable def branchCoordAffine (A : AbsLinearForm n s) (σ : Fin s → SignValue)
    (i : Fin s) : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin s ↦ ℝ) i).toContinuousAffineMap.comp
    (A.branchSwitchAffine σ)

private lemma branchCoordAffine_apply (A : AbsLinearForm n s) (σ : Fin s → SignValue)
    (i : Fin s) (dx : EuclideanSpace ℝ (Fin n)) :
    A.branchCoordAffine σ i dx = A.branchSwitchAffine σ dx i := rfl

/-- Every signature domain `P_σ(𝒜)` is convex. -/
theorem convex_signatureDomain (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    Convex ℝ (A.signatureDomain σ) := by
  have heq : A.signatureDomain σ = ⋂ i : Fin s,
      (A.branchCoordAffine σ i).toAffineMap ⁻¹' {t : ℝ | SignValue.ofReal t = σ i} := by
    ext dx; simp [A.mem_signatureDomain_iff_branchSwitch σ, branchCoordAffine_apply]
  rw [heq]
  exact convex_iInter fun i ↦
    (SignValue.convex_ofReal_preimage (σ i)).affine_preimage (A.branchCoordAffine σ i).toAffineMap

/-- Every signature domain `P_σ(𝒜)` is relatively open inside the affine subspace cut out by its
active zero-sign equations `{dx | ∀ i, σ i = .zero → A.branchSwitchAffine σ dx i = 0}`. -/
theorem exists_isOpen_signatureDomain_eq_inter (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧
      A.signatureDomain σ =
        U ∩ {dx | ∀ i : Fin s, σ i = .zero → A.branchSwitchAffine σ dx i = 0} := by
  let Ui : Fin s → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    match σ i with
    | .pos => {dx | 0 < A.branchSwitchAffine σ dx i}
    | .neg => {dx | A.branchSwitchAffine σ dx i < 0}
    | .zero => Set.univ
  refine ⟨⋂ i : Fin s, Ui i, isOpen_iInter_of_finite fun i ↦ ?_, ?_⟩
  · dsimp only [Ui]
    cases σ i
    · exact isOpen_lt (A.branchCoordAffine σ i).continuous continuous_const
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (A.branchCoordAffine σ i).continuous
  · ext dx
    rw [A.mem_signatureDomain_iff_branchSwitch σ, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i h0 ↦ SignValue.ofReal_eq_zero_iff.mp ((h i).trans h0)⟩
      dsimp only [Ui]
      have hi := h i
      cases hσ : σ i
      · exact SignValue.ofReal_eq_neg_iff.mp (hi.trans hσ)
      · trivial
      · exact SignValue.ofReal_eq_pos_iff.mp (hi.trans hσ)
    · rintro ⟨hU, hZ⟩ i
      have hUi := hU i
      dsimp only [Ui] at hUi
      cases hσ : σ i
      · rw [hσ] at hUi; exact SignValue.ofReal_eq_neg_iff.mpr hUi
      · exact SignValue.ofReal_eq_zero_iff.mpr (hZ i hσ)
      · rw [hσ] at hUi; exact SignValue.ofReal_eq_pos_iff.mpr hUi

/-- On the closure `closure (A.signatureDomain σ)`, the switching map `A.switchVec` coincides with
the continuous affine branch map `A.branchSwitchAffine σ`. -/
theorem switchVec_eq_branchSwitch_of_mem_closure (A : AbsLinearForm n s) {σ : Fin s → SignValue}
    {dx : EuclideanSpace ℝ (Fin n)} (hdx : dx ∈ closure (A.signatureDomain σ)) :
    A.switchVec dx = A.branchSwitchAffine σ dx :=
  closure_minimal (fun _ hx ↦ A.switchVec_eq_branchSwitch_of_mem hx)
    (isClosed_eq A.continuous_switchVec (A.branchSwitchAffine σ).continuous) hdx

/-- On the closure `closure (A.signatureDomain σ)`, the scalar evaluation `A.eval` coincides with
the continuous affine branch map `A.branchEvalAffine σ`. -/
theorem eval_eq_branchEval_of_mem_closure (A : AbsLinearForm n s) {σ : Fin s → SignValue}
    {dx : EuclideanSpace ℝ (Fin n)} (hdx : dx ∈ closure (A.signatureDomain σ)) :
    A.eval dx = A.branchEvalAffine σ dx := by
  rw [eval_def, branchEvalAffine_apply, A.switchVec_eq_branchSwitch_of_mem_closure hdx]

private lemma mem_closure_signatureDomain_of_relaxed_branch (A : AbsLinearForm n s)
    {σ : Fin s → SignValue} {u₀ y : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ A.signatureDomain σ)
    (hpos : ∀ i : Fin s, σ i = .pos → 0 ≤ A.branchSwitchAffine σ y i)
    (hneg : ∀ i : Fin s, σ i = .neg → A.branchSwitchAffine σ y i ≤ 0)
    (hzero : ∀ i : Fin s, σ i = .zero → A.branchSwitchAffine σ y i = 0) :
    y ∈ closure (A.signatureDomain σ) := by
  have hu₀' := (A.mem_signatureDomain_iff_branchSwitch σ).mp hu₀
  let L : ℝ →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousAffineMap.lineMap y u₀
  have hL_Ioo : L '' Set.Ioo (0 : ℝ) 1 ⊆ A.signatureDomain σ := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [A.mem_signatureDomain_iff_branchSwitch σ]
    intro i
    have hline : A.branchSwitchAffine σ (L t) i =
        (1 - t) * A.branchSwitchAffine σ y i + t * A.branchSwitchAffine σ u₀ i := by
      change A.branchCoordAffine σ i (AffineMap.lineMap y u₀ t) = _
      rw [(A.branchCoordAffine σ i).apply_lineMap, AffineMap.lineMap_apply_ring]
      rfl
    rw [hline]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hi0 := hu₀' i
    cases hσ : σ i
    · rw [hσ, SignValue.ofReal_eq_neg_iff] at hi0
      rw [SignValue.ofReal_eq_neg_iff]
      exact add_lt_of_le_of_neg (mul_nonpos_of_nonneg_of_nonpos h1t.le (hneg i hσ))
        (mul_neg_of_pos_of_neg ht0 hi0)
    · rw [hσ, SignValue.ofReal_eq_zero_iff] at hi0
      rw [SignValue.ofReal_eq_zero_iff, hzero i hσ, hi0, mul_zero, mul_zero, add_zero]
    · rw [hσ, SignValue.ofReal_eq_pos_iff] at hi0
      rw [SignValue.ofReal_eq_pos_iff]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hpos i hσ)) (mul_pos ht0 hi0)
  have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one (α := ℝ))]; exact ⟨le_rfl, zero_le_one⟩
  have hy_L0 : L 0 = y := by simp [L, ContinuousAffineMap.coe_lineMap_eq]
  exact closure_mono hL_Ioo (image_closure_subset_closure_image L.continuous ⟨0, h0_mem, hy_L0⟩)

/-- For every signature vector `σ : Fin s → SignValue`, the closure `closure (A.signatureDomain σ)`
is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_closure_signatureDomain (A : AbsLinearForm n s)
    (σ : Fin s → SignValue) :
    TauCeti.IsConvexPolyhedron (closure (A.signatureDomain σ)) := by
  by_cases hne : (A.signatureDomain σ).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    let g₁ : Fin s → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
      match σ i with
      | .pos => -A.branchCoordAffine σ i
      | .neg => A.branchCoordAffine σ i
      | .zero => A.branchCoordAffine σ i
    let g₂ : Fin s → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
      match σ i with
      | .zero => -A.branchCoordAffine σ i
      | _ => 0
    let Q : Set (EuclideanSpace ℝ (Fin n)) := {dx | ∀ k : Fin s ⊕ Fin s, Sum.elim g₁ g₂ k dx ≤ 0}
    have hQpoly : TauCeti.IsConvexPolyhedron Q :=
      TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim g₁ g₂)
    suffices hQeq : closure (A.signatureDomain σ) = Q from hQeq ▸ hQpoly
    refine Set.Subset.antisymm (closure_minimal ?_ hQpoly.isClosed) ?_
    · intro dx hdx k
      have hdx' := (A.mem_signatureDomain_iff_branchSwitch σ).mp hdx
      cases k with
      | inl i =>
          have hi := hdx' i
          dsimp only [Sum.elim_inl, g₁]
          cases hσ : σ i
          · exact (SignValue.ofReal_eq_neg_iff.mp (hi.trans hσ)).le
          · exact (SignValue.ofReal_eq_zero_iff.mp (hi.trans hσ)).le
          · rw [ContinuousAffineMap.neg_apply, branchCoordAffine_apply]
            exact neg_nonpos.mpr (SignValue.ofReal_eq_pos_iff.mp (hi.trans hσ)).le
      | inr i =>
          have hi := hdx' i
          dsimp only [Sum.elim_inr, g₂]
          cases hσ : σ i
          · exact le_rfl
          · rw [ContinuousAffineMap.neg_apply, branchCoordAffine_apply]
            exact neg_nonpos.mpr (SignValue.ofReal_eq_zero_iff.mp (hi.trans hσ)).ge
          · exact le_rfl
    · intro y hy
      refine A.mem_closure_signatureDomain_of_relaxed_branch hu₀ ?_ ?_ ?_
      · intro i hσ
        have h1 := hy (Sum.inl i)
        dsimp only [Sum.elim_inl, g₁] at h1
        rw [hσ, ContinuousAffineMap.neg_apply, branchCoordAffine_apply, neg_nonpos] at h1
        exact h1
      · intro i hσ
        have h1 := hy (Sum.inl i)
        dsimp only [Sum.elim_inl, g₁] at h1
        rw [hσ, branchCoordAffine_apply] at h1
        exact h1
      · intro i hσ
        have h1 := hy (Sum.inl i)
        have h2 := hy (Sum.inr i)
        dsimp only [Sum.elim_inl, Sum.elim_inr, g₁, g₂] at h1 h2
        rw [hσ, branchCoordAffine_apply] at h1
        rw [hσ, ContinuousAffineMap.neg_apply, branchCoordAffine_apply, neg_nonpos] at h2
        exact le_antisymm h1 h2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, closure_empty]
    have hemp : (∅ : Set (EuclideanSpace ℝ (Fin n))) =
        {dx | ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (1 : ℝ) dx ≤ 0} := by
      ext dx; simp
    rw [hemp]
    exact TauCeti.isConvexPolyhedron_setOf_le _

/-- The closure of every signature domain is convex. -/
theorem convex_closure_signatureDomain (A : AbsLinearForm n s) (σ : Fin s → SignValue) :
    Convex ℝ (closure (A.signatureDomain σ)) :=
  (A.convex_signatureDomain σ).closure

/-- For every compact set `C` whose intersection with `closure (A.signatureDomain σ)` is nonempty,
`A.eval` attains its minimum on `closure (A.signatureDomain σ) ∩ C`. -/
theorem exists_isMinOn_closure_signatureDomain_inter (A : AbsLinearForm n s)
    (σ : Fin s → SignValue) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hne : (closure (A.signatureDomain σ) ∩ C).Nonempty) :
    ∃ v ∈ closure (A.signatureDomain σ) ∩ C,
      IsMinOn A.eval (closure (A.signatureDomain σ) ∩ C) v :=
  (hC.inter_left isClosed_closure).exists_isMinOn hne A.continuous_eval.continuousOn

private lemma switchVec_relaxed_of_mem_closure (A : AbsLinearForm n s) {σ : Fin s → SignValue}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ closure (A.signatureDomain σ)) :
    (∀ i : Fin s, σ i = .pos → 0 ≤ A.switchVec u i) ∧
      (∀ i : Fin s, σ i = .neg → A.switchVec u i ≤ 0) ∧
      (∀ i : Fin s, σ i = .zero → A.switchVec u i = 0) := by
  have hcont : ∀ i : Fin s, Continuous (fun x ↦ A.switchVec x i) := fun i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin s ↦ ℝ) i).continuous.comp A.continuous_switchVec
  refine ⟨fun i hpos ↦ ?_, fun i hneg ↦ ?_, fun i hzero ↦ ?_⟩
  · refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const (hcont i)) hu
    exact (SignValue.ofReal_eq_pos_iff.mp ((congrFun hx i).trans hpos)).le
  · refine closure_minimal (fun x hx ↦ ?_) (isClosed_le (hcont i) continuous_const) hu
    exact (SignValue.ofReal_eq_neg_iff.mp ((congrFun hx i).trans hneg)).le
  · refine closure_minimal (fun x hx ↦ ?_) (isClosed_eq (hcont i) continuous_const) hu
    exact SignValue.ofReal_eq_zero_iff.mp ((congrFun hx i).trans hzero)

/-- Boundary-closure monotonicity: if `u ∈ closure (A.signatureDomain (A.signature u₀))`, then the
entire signature domain of `u` lies inside `closure (A.signatureDomain (A.signature u₀))`. -/
theorem signatureDomain_subset_closure_of_mem_closure (A : AbsLinearForm n s)
    {u₀ u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ closure (A.signatureDomain (A.signature u₀))) :
    A.signatureDomain (A.signature u) ⊆ closure (A.signatureDomain (A.signature u₀)) := by
  let σ₀ := A.signature u₀
  obtain ⟨hu_pos, hu_neg, hu_zero⟩ := A.switchVec_relaxed_of_mem_closure hu
  intro y hy
  have hy_sig : ∀ i : Fin s,
      SignValue.ofReal (A.switchVec y i) = SignValue.ofReal (A.switchVec u i) :=
    fun i ↦ congrFun hy i
  have hy_pos : ∀ i : Fin s, σ₀ i = .pos → 0 ≤ A.switchVec y i := fun i hi ↦ by
    rcases lt_or_eq_of_le (hu_pos i hi) with hlt | heq
    · exact (SignValue.ofReal_eq_pos_iff.mp
        ((hy_sig i).trans (SignValue.ofReal_eq_pos_iff.mpr hlt))).le
    · exact (SignValue.ofReal_eq_zero_iff.mp
        ((hy_sig i).trans (SignValue.ofReal_eq_zero_iff.mpr heq.symm))).ge
  have hy_neg : ∀ i : Fin s, σ₀ i = .neg → A.switchVec y i ≤ 0 := fun i hi ↦ by
    rcases lt_or_eq_of_le (hu_neg i hi) with hlt | heq
    · exact (SignValue.ofReal_eq_neg_iff.mp
        ((hy_sig i).trans (SignValue.ofReal_eq_neg_iff.mpr hlt))).le
    · exact (SignValue.ofReal_eq_zero_iff.mp
        ((hy_sig i).trans (SignValue.ofReal_eq_zero_iff.mpr heq))).le
  have hy_zero : ∀ i : Fin s, σ₀ i = .zero → A.switchVec y i = 0 := fun i hi ↦
    SignValue.ofReal_eq_zero_iff.mp
      ((hy_sig i).trans (SignValue.ofReal_eq_zero_iff.mpr (hu_zero i hi)))
  have habs : euclidAbs (A.switchVec y) =
      euclidMulVec (signatureDiagMatrix σ₀) (A.switchVec y) := by
    ext i
    rw [euclidAbs_apply, euclidMulVec_signatureDiagMatrix_apply]
    cases hσ : σ₀ i
    · simp [abs_of_nonpos (hy_neg i hσ)]
    · simp [hy_zero i hσ]
    · simp [abs_of_nonneg (hy_pos i hσ)]
  have hbranch := A.switchVec_eq_branchSwitch_of_euclidAbs_eq σ₀ habs
  exact A.mem_closure_signatureDomain_of_relaxed_branch (A.mem_signatureDomain_self u₀)
    (fun i hi ↦ hbranch ▸ hy_pos i hi)
    (fun i hi ↦ hbranch ▸ hy_neg i hi)
    (fun i hi ↦ hbranch ▸ hy_zero i hi)

/-- Boundary-closure monotonicity on closures: whenever
`u ∈ closure (A.signatureDomain (A.signature u₀))`, the closure of
`A.signatureDomain (A.signature u)` lies in `closure (A.signatureDomain (A.signature u₀))`. -/
theorem closure_signatureDomain_subset_of_mem_closure (A : AbsLinearForm n s)
    {u₀ u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ closure (A.signatureDomain (A.signature u₀))) :
    closure (A.signatureDomain (A.signature u)) ⊆
      closure (A.signatureDomain (A.signature u₀)) :=
  closure_minimal (A.signatureDomain_subset_closure_of_mem_closure hu) isClosed_closure

/-- Signature of the re-centered abs-linear form `A.recenter xBar α`. -/
@[simp]
theorem signature_recenter (A : AbsLinearForm n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A.recenter xBar α).signature v = A.signature (α • (v - xBar)) := by
  funext i; simp [signature_apply]

/-- Membership in the `σ`-signature domain of the re-centered form `A.recenter xBar α` is
equivalent to membership of `α • (w - xBar)` in `A.signatureDomain σ`. -/
theorem mem_signatureDomain_recenter_iff (A : AbsLinearForm n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) (σ : Fin s → SignValue)
    (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ (A.recenter xBar α).signatureDomain σ ↔ α • (w - xBar) ∈ A.signatureDomain σ := by
  simp [mem_signatureDomain_iff]

/-- For nonzero scale `α ≠ 0`, membership in `closure ((A.recenter xBar α).signatureDomain σ)` is
equivalent to `α • (w - xBar) ∈ closure (A.signatureDomain σ)`. -/
theorem mem_closure_signatureDomain_recenter_iff (A : AbsLinearForm n s)
    (xBar : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≠ 0) (σ : Fin s → SignValue)
    (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ closure ((A.recenter xBar α).signatureDomain σ) ↔
      α • (w - xBar) ∈ closure (A.signatureDomain σ) := by
  let φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ α • (v - xBar)
      invFun := fun u ↦ xBar + α⁻¹ • u
      left_inv := fun v ↦ by
        dsimp only; rw [smul_smul, inv_mul_cancel₀ hα, one_smul, add_sub_cancel]
      right_inv := fun u ↦ by
        dsimp only; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hα, one_smul]
      continuous_toFun := (continuous_id.sub continuous_const).const_smul α
      continuous_invFun := continuous_const.add (continuous_id.const_smul α⁻¹) }
  have hpre : φ ⁻¹' A.signatureDomain σ = (A.recenter xBar α).signatureDomain σ :=
    Set.ext fun v ↦ (A.mem_signatureDomain_recenter_iff xBar α σ v).symm
  rw [← hpre, ← φ.preimage_closure]
  rfl

/-- For `0 < α`, membership in the closure of the `xBar`-signature domain of `A.recenter xBar α`
is equivalent to `α • (v - xBar) ∈ closure (A.signatureDomain (A.signature 0))`. -/
theorem mem_closure_signatureDomain_recenter_self_iff (A : AbsLinearForm n s)
    (xBar : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ closure ((A.recenter xBar α).signatureDomain ((A.recenter xBar α).signature xBar)) ↔
      α • (v - xBar) ∈ closure (A.signatureDomain (A.signature 0)) := by
  have hsig : (A.recenter xBar α).signature xBar = A.signature 0 := by simp
  rw [hsig]
  exact A.mem_closure_signatureDomain_recenter_iff xBar hα.ne' (A.signature 0) v

/-- For `0 < α`, membership in the closure of the `xBar`-signature domain of `A.recenter xBar α`
is equivalent to `xBar + α • (v - xBar)` lying in the closure of the `xBar`-signature domain of
the unscaled re-centered form `A.recenter xBar 1`. -/
theorem mem_closure_signatureDomain_recenter_one_iff (A : AbsLinearForm n s)
    (xBar : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ closure ((A.recenter xBar α).signatureDomain ((A.recenter xBar α).signature xBar)) ↔
      xBar + α • (v - xBar) ∈
        closure ((A.recenter xBar 1).signatureDomain ((A.recenter xBar 1).signature xBar)) := by
  rw [A.mem_closure_signatureDomain_recenter_self_iff xBar hα v,
    A.mem_closure_signatureDomain_recenter_self_iff xBar zero_lt_one (xBar + α • (v - xBar))]
  simp

end SignatureDomains

end AbsLinearForm

/-! ### Coupled two-variable, two-switching-variable `Fin 2` benchmark witness -/

section BenchmarkWitness

/-- Coupled `Fin 2` abs-linear form with `z₀(x) = x₀`, `z₁(x) = x₁ + |z₀(x)|`, and
`ψ(x) = -z₁(x) = -x₁ - |x₀|`. -/
noncomputable def fin2AbsLinearWitness : AbsLinearForm 2 2 where
  constSwitch := 0
  inputMat := 1
  linSwitch := 0
  absSwitch := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0
  constVal := 0
  linInput := 0
  linOut := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else -1)
  linSwitch_strictLower _ _ _ := rfl
  absSwitch_strictLower i j hij := by
    simp only [Matrix.of_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd hij (by decide)

private lemma fin2AbsLinearWitness_switchVec (x : EuclideanSpace ℝ (Fin 2)) :
    fin2AbsLinearWitness.switchVec x 0 = x 0 ∧
      fin2AbsLinearWitness.switchVec x 1 = x 1 + |x 0| := by
  have hcs : fin2AbsLinearWitness.constSwitch = 0 := rfl
  have hin : fin2AbsLinearWitness.inputMat = 1 := rfl
  have hls : fin2AbsLinearWitness.linSwitch = 0 := rfl
  have has10 : fin2AbsLinearWitness.absSwitch 1 0 = 1 := rfl
  have h0 : fin2AbsLinearWitness.switchVec x 0 = x 0 := by
    have h := fin2AbsLinearWitness.switchVec_apply_lt x 0
    have hemp : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
    rw [hemp, hcs, hin, euclidMulVec_one] at h
    simpa using h
  have h1 : fin2AbsLinearWitness.switchVec x 1 = x 1 + |x 0| := by
    have h := fin2AbsLinearWitness.switchVec_apply_lt x 1
    have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [hfilt, hcs, hin, hls, euclidMulVec_one] at h
    simpa [has10, h0] using h
  exact ⟨h0, h1⟩

private lemma fin2AbsLinearWitness_eval (x : EuclideanSpace ℝ (Fin 2)) :
    fin2AbsLinearWitness.eval x = -(x 1 + |x 0|) := by
  obtain ⟨_, h1⟩ := fin2AbsLinearWitness_switchVec x
  have hcv : fin2AbsLinearWitness.constVal = 0 := rfl
  have hli : fin2AbsLinearWitness.linInput = 0 := rfl
  have hlo0 : fin2AbsLinearWitness.linOut 0 = 0 := rfl
  have hlo1 : fin2AbsLinearWitness.linOut 1 = -1 := rfl
  rw [AbsLinearForm.eval_def, hcv, hli, inner_zero_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp [hlo0, hlo1, h1]

private lemma fin2AbsLinearWitness_sig0 (x : EuclideanSpace ℝ (Fin 2)) :
    fin2AbsLinearWitness.signature x 0 = SignValue.ofReal (x 0) := by
  rw [AbsLinearForm.signature_apply, (fin2AbsLinearWitness_switchVec x).1]

/-- `fin2AbsLinearWitness` admits pairwise distinct signature vectors `(+, +)`, `(-, +)`, and
`(0, +)` with nonempty, pairwise disjoint signature domains. -/
theorem fin2AbsLinearWitness_distinct_nonempty :
    ∃ σ₁ σ₂ σ₃ : Fin 2 → SignValue,
      σ₁ ≠ σ₂ ∧ σ₁ ≠ σ₃ ∧ σ₂ ≠ σ₃ ∧
        (fin2AbsLinearWitness.signatureDomain σ₁).Nonempty ∧
        (fin2AbsLinearWitness.signatureDomain σ₂).Nonempty ∧
        (fin2AbsLinearWitness.signatureDomain σ₃).Nonempty := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let u₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hs1 : fin2AbsLinearWitness.signature u₁ 0 = .pos := by
    rw [fin2AbsLinearWitness_sig0]; exact SignValue.ofReal_eq_pos_iff.mpr (by norm_num [u₁])
  have hs2 : fin2AbsLinearWitness.signature u₂ 0 = .neg := by
    rw [fin2AbsLinearWitness_sig0]; exact SignValue.ofReal_eq_neg_iff.mpr (by norm_num [u₂])
  have hs3 : fin2AbsLinearWitness.signature u₃ 0 = .zero := by
    rw [fin2AbsLinearWitness_sig0]; exact SignValue.ofReal_eq_zero_iff.mpr (by norm_num [u₃])
  refine ⟨fin2AbsLinearWitness.signature u₁, fin2AbsLinearWitness.signature u₂,
    fin2AbsLinearWitness.signature u₃,
    fun h ↦ by have h0 := congrFun h 0; rw [hs1, hs2] at h0; contradiction,
    fun h ↦ by have h0 := congrFun h 0; rw [hs1, hs3] at h0; contradiction,
    fun h ↦ by have h0 := congrFun h 0; rw [hs2, hs3] at h0; contradiction,
    ⟨u₁, fin2AbsLinearWitness.mem_signatureDomain_self u₁⟩,
    ⟨u₂, fin2AbsLinearWitness.mem_signatureDomain_self u₂⟩,
    ⟨u₃, fin2AbsLinearWitness.mem_signatureDomain_self u₃⟩⟩

/-- Concrete boundary-closure monotonicity witness on `fin2AbsLinearWitness`: the lower-dimensional
kink ray `P_{(0, +)}` is disjoint from `P_{(+, +)}` yet strictly inside `closure P_{(+, +)}`. -/
theorem fin2AbsLinearWitness_boundary_mono :
    ∃ u₀ u : EuclideanSpace ℝ (Fin 2),
      u ∈ closure (fin2AbsLinearWitness.signatureDomain (fin2AbsLinearWitness.signature u₀)) ∧
        u ∉ fin2AbsLinearWitness.signatureDomain (fin2AbsLinearWitness.signature u₀) ∧
        fin2AbsLinearWitness.signatureDomain (fin2AbsLinearWitness.signature u) ⊆
          closure (fin2AbsLinearWitness.signatureDomain (fin2AbsLinearWitness.signature u₀)) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu0_sig0 : fin2AbsLinearWitness.signature u₀ 0 = .pos := by
    rw [fin2AbsLinearWitness_sig0]; exact SignValue.ofReal_eq_pos_iff.mpr (by norm_num [u₀])
  have hu0_sig1 : fin2AbsLinearWitness.signature u₀ 1 = .pos := by
    rw [AbsLinearForm.signature_apply, (fin2AbsLinearWitness_switchVec u₀).2]
    exact SignValue.ofReal_eq_pos_iff.mpr (by norm_num [u₀])
  have hu_sig0 : fin2AbsLinearWitness.signature u 0 = .zero := by
    rw [fin2AbsLinearWitness_sig0]; exact SignValue.ofReal_eq_zero_iff.mpr (by norm_num [u])
  have hmem : u ∈ closure
      (fin2AbsLinearWitness.signatureDomain (fin2AbsLinearWitness.signature u₀)) := by
    let L : ℝ →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousAffineMap.lineMap u u₀
    have hIoo : L '' Set.Ioo (0 : ℝ) 1 ⊆
        fin2AbsLinearWitness.signatureDomain (fin2AbsLinearWitness.signature u₀) := by
      rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩
      rw [AbsLinearForm.mem_signatureDomain_iff]
      funext i
      have hLt0 : L t 0 = t := by
        simp [L, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module, u, u₀]
      have hLt1 : L t 1 = 1 := by
        simp [L, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module, u, u₀]
      obtain ⟨hz0, hz1⟩ := fin2AbsLinearWitness_switchVec (L t)
      fin_cases i
      · change fin2AbsLinearWitness.signature (L t) 0 = fin2AbsLinearWitness.signature u₀ 0
        rw [AbsLinearForm.signature_apply, hz0, hLt0, hu0_sig0]
        exact SignValue.ofReal_eq_pos_iff.mpr ht0
      · change fin2AbsLinearWitness.signature (L t) 1 = fin2AbsLinearWitness.signature u₀ 1
        rw [AbsLinearForm.signature_apply, hz1, hLt0, hLt1, hu0_sig1]
        exact SignValue.ofReal_eq_pos_iff.mpr (by positivity)
    have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one (α := ℝ))]; exact ⟨le_rfl, zero_le_one⟩
    have hL0 : L 0 = u := by simp [L, ContinuousAffineMap.coe_lineMap_eq]
    exact closure_mono hIoo (image_closure_subset_closure_image L.continuous ⟨0, h0, hL0⟩)
  have hnot : u ∉
      fin2AbsLinearWitness.signatureDomain (fin2AbsLinearWitness.signature u₀) := fun h ↦ by
    have h0 := congrFun h 0
    rw [hu_sig0, hu0_sig0] at h0
    contradiction
  exact ⟨u₀, u, hmem, hnot,
    fin2AbsLinearWitness.signatureDomain_subset_closure_of_mem_closure hmem⟩

/-- `fin2AbsLinearWitness.eval` is globally non-convex on `EuclideanSpace ℝ (Fin 2)` while
agreeing with the continuous affine branch `branchEvalAffine σ` on every polyhedral closure
`closure (fin2AbsLinearWitness.signatureDomain σ)`. -/
theorem fin2AbsLinearWitness_not_convexOn_and_piecewise_affine :
    ¬ ConvexOn ℝ Set.univ fin2AbsLinearWitness.eval ∧
      ∀ σ : Fin 2 → SignValue,
        TauCeti.IsConvexPolyhedron (closure (fin2AbsLinearWitness.signatureDomain σ)) ∧
        Set.EqOn fin2AbsLinearWitness.eval (fin2AbsLinearWitness.branchEvalAffine σ)
          (closure (fin2AbsLinearWitness.signatureDomain σ)) := by
  refine ⟨?_, fun σ ↦ ⟨fin2AbsLinearWitness.isConvexPolyhedron_closure_signatureDomain σ,
    fun _ hx ↦ fin2AbsLinearWitness.eval_eq_branchEval_of_mem_closure hx⟩⟩
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
    ext i; fin_cases i <;> norm_num [x, y]
  have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, fin2AbsLinearWitness_eval 0, fin2AbsLinearWitness_eval x,
    fin2AbsLinearWitness_eval y] at hineq
  norm_num [x, y] at hineq

end BenchmarkWitness

end PaperLib.Optimization
