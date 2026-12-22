module

public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Basic
public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Matrix–Laurent Decomposition of the No-Exit Cycle Ideal

This module formalizes Abrams–Ara–Siles Molina, *Leavitt Path Algebras*, Theorem 2.7.3 for an
arbitrary unweighted Leavitt path algebra `Quiver.RowFiniteLeavittPathAlgebra k V` over a
commutative ring `k`:

1. **Integer cycle powers and Laurent evaluation**:
   `cyclePow γ : ℤ → RowFiniteLeavittPathAlgebra k V` and
   `evalLaurent γ : LaurentPolynomial k → RowFiniteLeavittPathAlgebra k V` evaluate Laurent
   polynomials along the canonical base cycle `γ.baseCycle` of each no-exit cycle class `γ`.
2. **Matrix–Laurent homomorphism**:
   `noExitCycleMatrixHom k V` maps
   `Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath (fun _ ↦ LaurentPolynomial k)`
   into `RowFiniteLeavittPathAlgebra k V`.
3. **Explicit cycle-class representation and injectivity**:
   `noExitCycleRep k γ` constructs an explicit `k`-algebra representation on
   `NoExitTargetPath γ →₀ LaurentPolynomial k` whose action on `noExitCycleMatrixHom k V x`
   recovers the matrix entries `(x.component γ).entry p q`, proving
   `noExitCycleMatrixHom_injective` directly without Bergman normal forms.
4. **Exact range and non-unital algebra isomorphism**:
   `range_noExitCycleMatrixHom` identifies the image of `noExitCycleMatrixHom k V` with
   `noExitCycleIdeal k V`, bundled as `noExitCycleMatrixEquiv` onto `noExitCycleSubalgebra k V`.

## Main declarations

* `Quiver.RowFiniteLeavittPathAlgebra.cyclePow`,
  `Quiver.RowFiniteLeavittPathAlgebra.evalLaurent`,
  `Quiver.RowFiniteLeavittPathAlgebra.evalMatrixComponent`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleMatrixHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleRep`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleRep_matrixHom_apply`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleMatrixHom_injective`,
  `Quiver.RowFiniteLeavittPathAlgebra.range_noExitCycleMatrixHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleSubalgebra`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleMatrixEquiv`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Quiver

universe u v w

namespace RowFiniteLeavittPathAlgebra

section MatrixLaurentDecomposition

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

/-! ### 1. Integer cycle powers and Laurent polynomial evaluation -/

/-- Integer powers of the canonical base cycle `γ.baseCycle` in `RowFiniteLeavittPathAlgebra k V`:
nonnegative powers are real paths and negative powers are ghost paths. -/
noncomputable def cyclePow (γ : NoExitCycleClass V) : ℤ → RowFiniteLeavittPathAlgebra k V
  | Int.ofNat n => realPath (γ.baseCycle.cyclePowNat n)
  | Int.negSucc n => ghostPath (γ.baseCycle.cyclePowNat (n + 1))

@[simp, grind =] theorem cyclePow_zero (γ : NoExitCycleClass V) :
    cyclePow (k := k) γ 0 = vertex γ.baseVertex := rfl

/-- Nonnegative integer cast evaluation of `cyclePow`. -/
theorem cyclePow_natCast (γ : NoExitCycleClass V) (n : ℕ) :
    cyclePow (k := k) γ (n : ℤ) = realPath (γ.baseCycle.cyclePowNat n) := rfl

/-- Negated natural number evaluation of `cyclePow`. -/
theorem cyclePow_neg_natCast (γ : NoExitCycleClass V) (n : ℕ) :
    cyclePow (k := k) γ (-(n : ℤ)) = ghostPath (γ.baseCycle.cyclePowNat n) := by
  cases n with
  | zero => simp [cyclePow_zero]
  | succ m => rfl

@[simp, grind =] theorem vertex_mul_cyclePow (γ : NoExitCycleClass V) (m : ℤ) :
    vertex (k := k) γ.baseVertex * cyclePow γ m = cyclePow γ m := by
  cases m with
  | ofNat n => exact vertex_mul_realPath _
  | negSucc n => exact vertex_mul_ghostPath _

@[simp, grind =] theorem cyclePow_mul_vertex (γ : NoExitCycleClass V) (m : ℤ) :
    cyclePow (k := k) γ m * vertex γ.baseVertex = cyclePow γ m := by
  cases m with
  | ofNat n => exact realPath_mul_vertex _
  | negSucc n => exact ghostPath_mul_vertex _

/-- The canonical involution inverts `cyclePow γ m` to `cyclePow γ (-m)`. -/
theorem invol_cyclePow (γ : NoExitCycleClass V) (m : ℤ) :
    invol k V (cyclePow γ m) = cyclePow γ (-m) := by
  cases m with
  | ofNat n =>
    rw [show Int.ofNat n = (n : ℤ) from rfl, cyclePow_natCast, invol_realPath,
      ← cyclePow_neg_natCast]
  | negSucc n =>
    change invol k V (ghostPath (γ.baseCycle.cyclePowNat (n + 1))) =
      realPath (γ.baseCycle.cyclePowNat (n + 1))
    exact invol_ghostPath _

/-- Every natural power of a no-exit cycle has no exit. -/
private theorem not_hasExit_cyclePowNat {v : V} {c : Path v v} (hc : ¬ c.HasExit) (n : ℕ) :
    ¬ (c.cyclePowNat n).HasExit := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Path.cyclePowNat_succ, Path.hasExit_comp]
    push Not; exact ⟨ih, hc⟩

/-- Real and ghost paths along natural powers of `γ.baseCycle` satisfy
`c^a * (c^b)^* = c^{a - b}`. -/
private theorem realPath_cyclePowNat_mul_ghostPath_cyclePowNat
    (γ : NoExitCycleClass V) (a b : ℕ) :
    realPath (k := k) (γ.baseCycle.cyclePowNat a) * ghostPath (γ.baseCycle.cyclePowNat b) =
      cyclePow γ ((a : ℤ) - (b : ℤ)) := by
  have hno : ∀ n, ¬ (γ.baseCycle.cyclePowNat n).HasExit :=
    not_hasExit_cyclePowNat γ.isNoExitCycle_baseCycle.not_hasExit
  rcases le_total b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Nat.add_comm b d, Path.cyclePowNat_add, realPath_comp, mul_assoc,
      realPath_mul_ghostPath_of_not_hasExit (hno b), realPath_mul_vertex,
      show ((d + b : ℕ) : ℤ) - (b : ℤ) = (d : ℤ) by omega, cyclePow_natCast]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm a d, Path.cyclePowNat_add, ghostPath_comp, ← mul_assoc,
      realPath_mul_ghostPath_of_not_hasExit (hno a), vertex_mul_ghostPath,
      show (a : ℤ) - ((d + a : ℕ) : ℤ) = -(d : ℤ) by omega, cyclePow_neg_natCast]

/-- Ghost and real paths along natural powers of `γ.baseCycle` satisfy
`(c^a)^* * c^b = c^{b - a}`. -/
private theorem ghostPath_cyclePowNat_mul_realPath_cyclePowNat
    (γ : NoExitCycleClass V) (a b : ℕ) :
    ghostPath (k := k) (γ.baseCycle.cyclePowNat a) * realPath (γ.baseCycle.cyclePowNat b) =
      cyclePow γ ((b : ℤ) - (a : ℤ)) := by
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Path.cyclePowNat_add, ghostPath_mul_realPath_comp,
      show ((a + d : ℕ) : ℤ) - (a : ℤ) = (d : ℤ) by omega, cyclePow_natCast]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Path.cyclePowNat_add, ghostPath_comp_mul_realPath,
      show (b : ℤ) - ((b + d : ℕ) : ℤ) = -(d : ℤ) by omega, cyclePow_neg_natCast]

/-- `cyclePow γ` is multiplicative on `ℤ`: `cyclePow γ (m + n) = cyclePow γ m * cyclePow γ n`. -/
theorem cyclePow_add (γ : NoExitCycleClass V) (m n : ℤ) :
    cyclePow (k := k) γ (m + n) = cyclePow γ m * cyclePow γ n := by
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      change realPath (γ.baseCycle.cyclePowNat (a + b)) =
        realPath (γ.baseCycle.cyclePowNat a) * realPath (γ.baseCycle.cyclePowNat b)
      rw [Path.cyclePowNat_add, realPath_comp]
    | negSucc b =>
      have h : (Int.ofNat a + Int.negSucc b : ℤ) = (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]
      exact (realPath_cyclePowNat_mul_ghostPath_cyclePowNat γ a (b + 1)).symm
  | negSucc a =>
    cases n with
    | ofNat b =>
      have h : (Int.negSucc a + Int.ofNat b : ℤ) = (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]
      exact (ghostPath_cyclePowNat_mul_realPath_cyclePowNat γ (a + 1) b).symm
    | negSucc b =>
      have h : (Int.negSucc a + Int.negSucc b : ℤ) = -(((a + 1) + (b + 1) : ℕ) : ℤ) := by
        simp only [Int.negSucc_eq]; omega
      rw [h, cyclePow_neg_natCast]
      change ghostPath (γ.baseCycle.cyclePowNat ((a + 1) + (b + 1))) =
        ghostPath (γ.baseCycle.cyclePowNat (a + 1)) * ghostPath (γ.baseCycle.cyclePowNat (b + 1))
      rw [Nat.add_comm (a + 1) (b + 1), Path.cyclePowNat_add, ghostPath_comp]

/-- Evaluate a Laurent polynomial `f : LaurentPolynomial k` at the canonical base cycle of `γ`. -/
noncomputable def evalLaurent (γ : NoExitCycleClass V) (f : LaurentPolynomial k) :
    RowFiniteLeavittPathAlgebra k V :=
  f.coeff.sum fun m r ↦ r • cyclePow γ m

/-- Definitional unfolding of `evalLaurent`. -/
theorem evalLaurent_def (γ : NoExitCycleClass V) (f : LaurentPolynomial k) :
    evalLaurent (k := k) γ f = f.coeff.sum fun m r ↦ r • cyclePow γ m := rfl

@[simp, grind =] theorem evalLaurent_zero (γ : NoExitCycleClass V) :
    evalLaurent (k := k) γ 0 = 0 := by
  rw [evalLaurent_def, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

@[grind =] theorem evalLaurent_single (γ : NoExitCycleClass V) (m : ℤ) (r : k) :
    evalLaurent (k := k) γ (AddMonoidAlgebra.single m r) = r • cyclePow γ m := by
  rw [evalLaurent_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_smul k (cyclePow γ m))]

@[simp, grind =] theorem evalLaurent_T (γ : NoExitCycleClass V) (m : ℤ) :
    evalLaurent (k := k) γ (LaurentPolynomial.T m) = cyclePow γ m := by
  rw [LaurentPolynomial.T, evalLaurent_single, one_smul]

@[simp, grind =] theorem evalLaurent_one (γ : NoExitCycleClass V) :
    evalLaurent (k := k) γ 1 = vertex γ.baseVertex := by
  rw [← LaurentPolynomial.T_zero, evalLaurent_T, cyclePow_zero]

@[simp, grind =] theorem evalLaurent_C (γ : NoExitCycleClass V) (r : k) :
    evalLaurent (k := k) γ (LaurentPolynomial.C r) = r • vertex γ.baseVertex := by
  change evalLaurent γ (AddMonoidAlgebra.single 0 r) = _
  rw [evalLaurent_single, cyclePow_zero]

@[simp, grind =] theorem evalLaurent_add (γ : NoExitCycleClass V) (f g : LaurentPolynomial k) :
    evalLaurent (k := k) γ (f + g) = evalLaurent γ f + evalLaurent γ g := by
  rw [evalLaurent_def, evalLaurent_def, evalLaurent_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul k _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp, grind =] theorem evalLaurent_smul (γ : NoExitCycleClass V) (r : k)
    (f : LaurentPolynomial k) :
    evalLaurent (k := k) γ (r • f) = r • evalLaurent γ f := by
  rw [evalLaurent_def, evalLaurent_def, AddMonoidAlgebra.coeff_smul]
  have hsub : (r • f.coeff).support ⊆ f.coeff.support := Finsupp.support_smul
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ by rw [smul_apply, smul_eq_mul, mul_smul]
  · intro m _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]

@[simp, grind =] theorem evalLaurent_neg (γ : NoExitCycleClass V) (f : LaurentPolynomial k) :
    evalLaurent (k := k) γ (-f) = -evalLaurent γ f := by
  rw [← neg_one_smul k f, evalLaurent_smul, neg_one_smul]

theorem evalLaurent_sum {ι : Type*} (γ : NoExitCycleClass V) (s : Finset ι)
    (F : ι → LaurentPolynomial k) :
    evalLaurent (k := k) γ (∑ i ∈ s, F i) = ∑ i ∈ s, evalLaurent γ (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalLaurent_add, ih]

@[simp, grind =] theorem vertex_mul_evalLaurent (γ : NoExitCycleClass V) (f : LaurentPolynomial k) :
    vertex (k := k) γ.baseVertex * evalLaurent γ f = evalLaurent γ f := by
  simp only [evalLaurent_def, Finsupp.sum, Finset.mul_sum, mul_smul_comm, vertex_mul_cyclePow]

@[simp, grind =] theorem evalLaurent_mul_vertex (γ : NoExitCycleClass V) (f : LaurentPolynomial k) :
    evalLaurent (k := k) γ f * vertex γ.baseVertex = evalLaurent γ f := by
  simp only [evalLaurent_def, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, cyclePow_mul_vertex]

@[simp, grind =] theorem evalLaurent_mul (γ : NoExitCycleClass V) (f g : LaurentPolynomial k) :
    evalLaurent (k := k) γ (f * g) = evalLaurent γ f * evalLaurent γ g := by
  rw [AddMonoidAlgebra.mul_def, Finsupp.sum, evalLaurent_sum]
  conv_rhs => rw [evalLaurent_def, evalLaurent_def, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finsupp.sum, evalLaurent_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [evalLaurent_single, smul_mul_assoc, mul_smul_comm, smul_smul, ← cyclePow_add]

/-- Negating Laurent exponents corresponds to the canonical involution `invol`. -/
private noncomputable def involLaurent (f : LaurentPolynomial k) : LaurentPolynomial k :=
  f.coeff.sum fun m r ↦ AddMonoidAlgebra.single (-m) r

private theorem invol_evalLaurent (γ : NoExitCycleClass V) (f : LaurentPolynomial k) :
    invol k V (evalLaurent γ f) = evalLaurent γ (involLaurent f) := by
  rw [evalLaurent_def, involLaurent, Finsupp.sum, Finsupp.sum, map_sum, evalLaurent_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, invol_cyclePow, evalLaurent_single]

/-! ### 2. Matrix–Laurent homomorphism -/

/-- Additive evaluation of a single finitely supported matrix component in
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def evalMatrixComponent (γ : NoExitCycleClass V)
    (A : Matrix.FinSuppMatrix (NoExitTargetPath γ) (LaurentPolynomial k)) :
    RowFiniteLeavittPathAlgebra k V :=
  A.toFinsupp.sum fun pq f ↦ realPath pq.1.path * evalLaurent γ f * ghostPath pq.2.path

@[simp] theorem evalMatrixComponent_zero (γ : NoExitCycleClass V) :
    evalMatrixComponent (k := k) γ 0 = 0 := by
  simp [evalMatrixComponent]

theorem evalMatrixComponent_add (γ : NoExitCycleClass V)
    (A B : Matrix.FinSuppMatrix (NoExitTargetPath γ) (LaurentPolynomial k)) :
    evalMatrixComponent (k := k) γ (A + B) =
      evalMatrixComponent γ A + evalMatrixComponent γ B := by
  simp only [evalMatrixComponent, Matrix.FinSuppMatrix.toFinsupp_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add, add_mul])

theorem evalMatrixComponent_smul (γ : NoExitCycleClass V) (r : k)
    (A : Matrix.FinSuppMatrix (NoExitTargetPath γ) (LaurentPolynomial k)) :
    evalMatrixComponent (k := k) γ (r • A) = r • evalMatrixComponent γ A := by
  simp only [evalMatrixComponent, Matrix.FinSuppMatrix.toFinsupp_smul, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := A.toFinsupp))]
  · refine Finset.sum_congr rfl fun pq _ ↦ by
      rw [smul_apply, evalLaurent_smul, mul_smul_comm, smul_mul_assoc]
  · intro pq _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, evalLaurent_zero, mul_zero, zero_mul]

@[simp] theorem evalMatrixComponent_single (γ : NoExitCycleClass V)
    (p q : NoExitTargetPath γ) (f : LaurentPolynomial k) :
    evalMatrixComponent (k := k) γ (Matrix.FinSuppMatrix.single p q f) =
      realPath p.path * evalLaurent γ f * ghostPath q.path := by
  simp [evalMatrixComponent, Matrix.FinSuppMatrix.toFinsupp_single]

theorem evalMatrixComponent_sum {ι : Type*} (γ : NoExitCycleClass V) (s : Finset ι)
    (F : ι → Matrix.FinSuppMatrix (NoExitTargetPath γ) (LaurentPolynomial k)) :
    evalMatrixComponent (k := k) γ (∑ i ∈ s, F i) =
      ∑ i ∈ s, evalMatrixComponent γ (F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact evalMatrixComponent_zero γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalMatrixComponent_add, ih]

theorem evalMatrixComponent_mul (γ : NoExitCycleClass V)
    (A B : Matrix.FinSuppMatrix (NoExitTargetPath γ) (LaurentPolynomial k)) :
    evalMatrixComponent (k := k) γ (A * B) =
      evalMatrixComponent γ A * evalMatrixComponent γ B := by
  classical
  conv_lhs => rw [← Matrix.FinSuppMatrix.sum_single_eq A, ← Matrix.FinSuppMatrix.sum_single_eq B]
  conv_rhs => rw [← Matrix.FinSuppMatrix.sum_single_eq A, ← Matrix.FinSuppMatrix.sum_single_eq B]
  rw [Finset.sum_mul, evalMatrixComponent_sum, evalMatrixComponent_sum, evalMatrixComponent_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun pq₁ _ ↦ ?_
  rw [Finset.mul_sum, evalMatrixComponent_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq₂ _ ↦ ?_
  rw [evalMatrixComponent_single, evalMatrixComponent_single]
  by_cases h : pq₁.2 = pq₂.1
  · rw [← h, Matrix.FinSuppMatrix.single_mul_single_same, evalMatrixComponent_single]
    have hassoc : (realPath (k := k) pq₁.1.path * evalLaurent γ (A.entry pq₁.1 pq₁.2) *
          ghostPath pq₁.2.path) *
        (realPath pq₁.2.path * evalLaurent γ (B.entry pq₁.2 pq₂.2) * ghostPath pq₂.2.path) =
      realPath pq₁.1.path * evalLaurent γ (A.entry pq₁.1 pq₁.2) *
        (ghostPath pq₁.2.path * realPath pq₁.2.path) *
        evalLaurent γ (B.entry pq₁.2 pq₂.2) * ghostPath pq₂.2.path := by simp only [mul_assoc]
    rw [hassoc, ghostPath_mul_realPath_self]
    simp only [mul_assoc, vertex_mul_evalLaurent, evalLaurent_mul]
  · rw [Matrix.FinSuppMatrix.single_mul_single_of_ne h, evalMatrixComponent_zero]
    have hne : (⟨γ, pq₁.2⟩ : Σ γ, NoExitTargetPath γ) ≠ ⟨γ, pq₂.1⟩ := fun heq ↦
      h (eq_of_heq (Sigma.mk.inj heq).2)
    have hassoc : (realPath (k := k) pq₁.1.path * evalLaurent γ (A.entry pq₁.1 pq₁.2) *
          ghostPath pq₁.2.path) *
        (realPath pq₂.1.path * evalLaurent γ (B.entry pq₂.1 pq₂.2) * ghostPath pq₂.2.path) =
      realPath pq₁.1.path * evalLaurent γ (A.entry pq₁.1 pq₁.2) *
        (ghostPath pq₁.2.path * realPath pq₂.1.path) *
        evalLaurent γ (B.entry pq₂.1 pq₂.2) * ghostPath pq₂.2.path := by simp only [mul_assoc]
    rw [hassoc, ghostPath_mul_realPath_targetPath_of_ne pq₁.2 pq₂.1 hne, mul_zero, zero_mul,
      zero_mul]

private theorem evalMatrixComponent_mul_of_ne {γ₁ γ₂ : NoExitCycleClass V} (h : γ₁ ≠ γ₂)
    (A : Matrix.FinSuppMatrix (NoExitTargetPath γ₁) (LaurentPolynomial k))
    (B : Matrix.FinSuppMatrix (NoExitTargetPath γ₂) (LaurentPolynomial k)) :
    evalMatrixComponent (k := k) γ₁ A * evalMatrixComponent γ₂ B = 0 := by
  rw [← Matrix.FinSuppMatrix.sum_single_eq A, ← Matrix.FinSuppMatrix.sum_single_eq B,
    evalMatrixComponent_sum, evalMatrixComponent_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun pq₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun pq₂ _ ↦ ?_
  rw [evalMatrixComponent_single, evalMatrixComponent_single]
  have hne : (⟨γ₁, pq₁.2⟩ : Σ γ, NoExitTargetPath γ) ≠ ⟨γ₂, pq₂.1⟩ := fun heq ↦
    h (Sigma.mk.inj heq).1
  have hassoc : (realPath (k := k) pq₁.1.path * evalLaurent γ₁ (A.entry pq₁.1 pq₁.2) *
        ghostPath pq₁.2.path) *
      (realPath pq₂.1.path * evalLaurent γ₂ (B.entry pq₂.1 pq₂.2) * ghostPath pq₂.2.path) =
    realPath pq₁.1.path * evalLaurent γ₁ (A.entry pq₁.1 pq₁.2) *
      (ghostPath pq₁.2.path * realPath pq₂.1.path) *
      evalLaurent γ₂ (B.entry pq₂.1 pq₂.2) * ghostPath pq₂.2.path := by simp only [mul_assoc]
  rw [hassoc, ghostPath_mul_realPath_targetPath_of_ne pq₁.2 pq₂.1 hne, mul_zero, zero_mul, zero_mul]

variable (k V) in
/-- Canonical `k`-algebra homomorphism from the direct sum of finitely supported matrix algebras
over `LaurentPolynomial k` indexed by `NoExitCycleClass V` into
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def noExitCycleMatrixHom :
    Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath (fun _ ↦ LaurentPolynomial k)
      →ₙₐ[k] RowFiniteLeavittPathAlgebra k V where
  toFun x := ∑ γ ∈ x.support, evalMatrixComponent γ (x.component γ)
  map_zero' := by simp
  map_add' x y := by
    classical
    let G := x.support ∪ y.support
    have hsum : ∀ z : Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
        (fun _ ↦ LaurentPolynomial k), z.support ⊆ G →
        (∑ γ ∈ z.support, evalMatrixComponent (k := k) γ (z.component γ)) =
          ∑ γ ∈ G, evalMatrixComponent γ (z.component γ) := fun z hz ↦
      Finset.sum_subset hz fun γ _ hnot ↦ by
        rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
          evalMatrixComponent_zero]
    have hxy : (x + y).support ⊆ G := fun γ hγ ↦ by
      rw [Finset.mem_union, Matrix.DirectSumFinSupp.mem_support_iff,
        Matrix.DirectSumFinSupp.mem_support_iff]
      by_contra h; push Not at h
      exact (Matrix.DirectSumFinSupp.mem_support_iff.mp hγ)
        (by rw [Matrix.DirectSumFinSupp.component_add, h.1, h.2, add_zero])
    rw [hsum (x + y) hxy, hsum x Finset.subset_union_left, hsum y Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Matrix.DirectSumFinSupp.component_add, evalMatrixComponent_add]
  map_smul' r x := by
    classical
    have hr : (r • x).support ⊆ x.support := fun γ hγ ↦ by
      rw [Matrix.DirectSumFinSupp.mem_support_iff] at hγ ⊢
      intro h0; exact hγ (by rw [Matrix.DirectSumFinSupp.component_smul, h0, smul_zero])
    rw [Finset.sum_subset hr (fun γ _ hnot ↦ by
      rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
        evalMatrixComponent_zero])]
    change (∑ γ ∈ x.support, evalMatrixComponent γ ((r • x).component γ)) =
      r • ∑ γ ∈ x.support, evalMatrixComponent γ (x.component γ)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Matrix.DirectSumFinSupp.component_smul, evalMatrixComponent_smul]
  map_mul' x y := by
    classical
    let G := x.support ∪ y.support
    have hsum : ∀ z : Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
        (fun _ ↦ LaurentPolynomial k), z.support ⊆ G →
        (∑ γ ∈ z.support, evalMatrixComponent (k := k) γ (z.component γ)) =
          ∑ γ ∈ G, evalMatrixComponent γ (z.component γ) := fun z hz ↦
      Finset.sum_subset hz fun γ _ hnot ↦ by
        rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
          evalMatrixComponent_zero]
    rw [hsum (x * y) ((Matrix.DirectSumFinSupp.support_mul_subset_left x y).trans
        Finset.subset_union_left),
      hsum x Finset.subset_union_left, hsum y Finset.subset_union_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ₁ hγ₁ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single γ₁]
    · rw [Matrix.DirectSumFinSupp.component_mul, evalMatrixComponent_mul]
    · intro γ₂ _ hne; exact evalMatrixComponent_mul_of_ne hne.symm _ _
    · intro hnot; exact False.elim (hnot hγ₁)

/-- Definitional expansion of `noExitCycleMatrixHom k V x`. -/
theorem noExitCycleMatrixHom_apply
    (x : Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
      (fun _ ↦ LaurentPolynomial k)) :
    noExitCycleMatrixHom k V x = ∑ γ ∈ x.support, evalMatrixComponent γ (x.component γ) := rfl

/-- Evaluating `noExitCycleMatrixHom` on a single summand `of γ A`. -/
theorem noExitCycleMatrixHom_of (γ : NoExitCycleClass V)
    (A : Matrix.FinSuppMatrix (NoExitTargetPath γ) (LaurentPolynomial k)) :
    noExitCycleMatrixHom k V
        (Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ A) =
      evalMatrixComponent γ A := by
  classical
  rw [noExitCycleMatrixHom_apply]
  rw [Finset.sum_subset (Matrix.DirectSumFinSupp.support_of_subset
      (S := fun _ ↦ LaurentPolynomial k) γ A) (fun γ' _ hnot ↦ by
    rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
      evalMatrixComponent_zero])]
  rw [Finset.sum_singleton, Matrix.DirectSumFinSupp.component_of_same]

/-- Evaluating `noExitCycleMatrixHom` on a matrix unit `of γ (single p q f)`. -/
@[simp, grind =] theorem noExitCycleMatrixHom_of_single (γ : NoExitCycleClass V)
    (p q : NoExitTargetPath γ) (f : LaurentPolynomial k) :
    noExitCycleMatrixHom k V
        (Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
          (Matrix.FinSuppMatrix.single p q f)) =
      realPath p.path * evalLaurent γ f * ghostPath q.path := by
  rw [noExitCycleMatrixHom_of, evalMatrixComponent_single]

/-- Evaluating `noExitCycleMatrixHom` on a Laurent monomial matrix unit
`of γ (single p q (T m))`. -/
@[grind =] theorem noExitCycleMatrixHom_of_single_T (γ : NoExitCycleClass V)
    (p q : NoExitTargetPath γ) (m : ℤ) :
    noExitCycleMatrixHom k V
        (Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
          (Matrix.FinSuppMatrix.single p q (LaurentPolynomial.T m))) =
      realPath p.path * cyclePow γ m * ghostPath q.path := by
  rw [noExitCycleMatrixHom_of_single, evalLaurent_T]

/-! ### 3. Explicit cycle-class representation and injectivity -/

section CycleRepresentation

variable (k)

/-- Vertex projection operator on `NoExitTargetPath γ →₀ LaurentPolynomial k`. -/
noncomputable def noExitCycleRepP (γ : NoExitCycleClass V) (u : V) :
    Module.End (LaurentPolynomial k) (NoExitTargetPath γ →₀ LaurentPolynomial k) :=
  Finsupp.linearCombination (LaurentPolynomial k) fun p ↦ by
    classical exact if p.source = u then Finsupp.single p 1 else 0

/-- Arrow shift operator on `NoExitTargetPath γ →₀ LaurentPolynomial k`. -/
noncomputable def noExitCycleRepS (γ : NoExitCycleClass V) ⦃a b : V⦄ (e : a ⟶ b) :
    Module.End (LaurentPolynomial k) (NoExitTargetPath γ →₀ LaurentPolynomial k) :=
  Finsupp.linearCombination (LaurentPolynomial k) fun p ↦ by
    classical
    exact if hpb : p.source = b then
      if ha : a = γ.baseVertex then Finsupp.single (NoExitTargetPath.nil γ) (LaurentPolynomial.T 1)
      else Finsupp.single (NoExitTargetPath.prepend ha (hpb.symm ▸ e)) 1
    else 0

/-- Ghost shift operator on `NoExitTargetPath γ →₀ LaurentPolynomial k`. -/
noncomputable def noExitCycleRepT (γ : NoExitCycleClass V) ⦃a b : V⦄ (e : a ⟶ b) :
    Module.End (LaurentPolynomial k) (NoExitTargetPath γ →₀ LaurentPolynomial k) :=
  Finsupp.linearCombination (LaurentPolynomial k) fun p ↦ by
    classical
    exact if hpa : p.source = a then
      if hlen : 0 < p.path.length then
        let h := NoExitTargetPath.exists_prepend_of_length_pos hlen
        let q := h.choose_spec.choose
        let e' := h.choose_spec.choose_spec.choose
        if (⟨b, e⟩ : Star a) = ⟨q.source, hpa ▸ e'⟩ then Finsupp.single q 1 else 0
      else Finsupp.single (NoExitTargetPath.baseCycleTail γ) (LaurentPolynomial.T (-1))
    else 0

private theorem repEnd_ext {γ : NoExitCycleClass V}
    {f g : Module.End (LaurentPolynomial k) (NoExitTargetPath γ →₀ LaurentPolynomial k)}
    (h : ∀ p : NoExitTargetPath γ, f (Finsupp.single p 1) = g (Finsupp.single p 1)) : f = g :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (by simpa using h p)

private theorem single_eq_smul_single_one {α : Type*} (a : α) (f : LaurentPolynomial k) :
    Finsupp.single a f = f • Finsupp.single a (1 : LaurentPolynomial k) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem path_cons_eq_iff {u v₁ v₂ w : V} {p₁ : Path u v₁} {e₁ : v₁ ⟶ w}
    {p₂ : Path u v₂} {e₂ : v₂ ⟶ w} (h : p₁.cons e₁ = p₂.cons e₂) :
    v₁ = v₂ ∧ p₁ ≍ p₂ ∧ e₁ ≍ e₂ := by
  cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private theorem toPath_comp_eq_iff {x y₁ y₂ z : V} (f₁ : x ⟶ y₁) (r₁ : Path y₁ z)
    (f₂ : x ⟶ y₂) (r₂ : Path y₂ z) (h : f₁.toPath.comp r₁ = f₂.toPath.comp r₂) :
    (⟨y₁, f₁⟩ : Star x) = ⟨y₂, f₂⟩ ∧ r₁ ≍ r₂ := by
  induction r₁ with
  | nil =>
    cases r₂ with
    | nil =>
      simp only [Path.comp_nil] at h
      cases h; exact ⟨rfl, HEq.rfl⟩
    | cons r₂' g =>
      have hlen := congrArg Path.length h
      simp only [Path.comp_nil, Path.comp_cons, Path.length_toPath, Path.length_cons,
        Path.length_comp] at hlen
      omega
  | @cons w₁ z₁ r₁' g₁ ih =>
    cases r₂ with
    | nil =>
      have hlen := congrArg Path.length h
      simp only [Path.comp_nil, Path.comp_cons, Path.length_toPath, Path.length_cons,
        Path.length_comp] at hlen
      omega
    | @cons w₂ _ r₂' g₂ =>
      rw [Path.comp_cons, Path.comp_cons] at h
      obtain ⟨rfl, hp, hg⟩ := path_cons_eq_iff h
      obtain rfl := eq_of_heq hg
      obtain ⟨hs, hr⟩ := ih r₂' (eq_of_heq hp)
      obtain ⟨rfl, hf⟩ := Sigma.mk.inj hs
      obtain rfl := eq_of_heq hf
      obtain rfl := eq_of_heq hr
      exact ⟨rfl, HEq.rfl⟩

private theorem repP_single (γ : NoExitCycleClass V) (u : V) (p : NoExitTargetPath γ) :
    noExitCycleRepP k γ u (Finsupp.single p 1) =
      @ite _ (p.source = u) (Classical.propDecidable _) (Finsupp.single p 1) 0 := by
  simp only [noExitCycleRepP, Finsupp.linearCombination_single, one_smul]

private theorem repS_single_eq (γ : NoExitCycleClass V) {a b : V} (e : a ⟶ b)
    {p : NoExitTargetPath γ} (hpb : p.source = b) (ha : a = γ.baseVertex) :
    noExitCycleRepS k γ e (Finsupp.single p 1) =
      Finsupp.single (NoExitTargetPath.nil γ) (LaurentPolynomial.T 1) := by
  classical
  simp only [noExitCycleRepS, Finsupp.linearCombination_single, one_smul, dite_eq_left hpb,
    dite_eq_left ha]

private theorem repS_single_ne (γ : NoExitCycleClass V) {a b : V} (e : a ⟶ b)
    {p : NoExitTargetPath γ} (hpb : p.source = b) (ha : a ≠ γ.baseVertex) :
    noExitCycleRepS k γ e (Finsupp.single p 1) =
      Finsupp.single (NoExitTargetPath.prepend ha (hpb.symm ▸ e)) 1 := by
  classical
  simp only [noExitCycleRepS, Finsupp.linearCombination_single, one_smul, dite_eq_left hpb,
    dite_eq_right ha]

private theorem repS_single_of_source_ne (γ : NoExitCycleClass V) {a b : V} (e : a ⟶ b)
    {p : NoExitTargetPath γ} (hpb : p.source ≠ b) :
    noExitCycleRepS k γ e (Finsupp.single p 1) = 0 := by
  classical
  simp only [noExitCycleRepS, Finsupp.linearCombination_single, one_smul, dite_eq_right hpb]

private theorem repT_single_of_source_ne (γ : NoExitCycleClass V) {a b : V} (e : a ⟶ b)
    {p : NoExitTargetPath γ} (hpa : p.source ≠ a) :
    noExitCycleRepT k γ e (Finsupp.single p 1) = 0 := by
  classical
  simp only [noExitCycleRepT, Finsupp.linearCombination_single, one_smul, dite_eq_right hpa]

private theorem repT_single_nil (γ : NoExitCycleClass V) {b : V} (e : γ.baseVertex ⟶ b) :
    noExitCycleRepT k γ e (Finsupp.single (NoExitTargetPath.nil γ) 1) =
      Finsupp.single (NoExitTargetPath.baseCycleTail γ) (LaurentPolynomial.T (-1)) := by
  classical
  have h1 : (NoExitTargetPath.nil γ).source = γ.baseVertex := rfl
  have h2 : ¬ 0 < (NoExitTargetPath.nil γ).path.length := by simp
  rw [noExitCycleRepT, Finsupp.linearCombination_single, one_smul, dite_eq_left h1,
    dite_eq_right h2]

private theorem repT_single_prepend (γ : NoExitCycleClass V) {a b : V} (e : a ⟶ b)
    {ha : a ≠ γ.baseVertex} {q : NoExitTargetPath γ} (e' : a ⟶ q.source) :
    noExitCycleRepT k γ e (Finsupp.single (NoExitTargetPath.prepend ha e') 1) =
      @ite _ ((⟨b, e⟩ : Star a) = ⟨q.source, e'⟩) (Classical.propDecidable _)
        (Finsupp.single q 1) 0 := by
  classical
  set p := NoExitTargetPath.prepend ha e'
  have hsrc : p.source = a := rfl
  have hlen : 0 < p.path.length := by simp [p, NoExitTargetPath.prepend_path]
  rw [noExitCycleRepT, Finsupp.linearCombination_single, one_smul, dite_eq_left hsrc,
    dite_eq_left hlen]
  dsimp only
  set h := NoExitTargetPath.exists_prepend_of_length_pos hlen
  set q₀ := h.choose_spec.choose
  set e₀ : a ⟶ q₀.source := hsrc ▸ h.choose_spec.choose_spec.choose
  have hpeq : NoExitTargetPath.prepend ha e' =
      NoExitTargetPath.prepend (hsrc ▸ h.choose) e₀ := h.choose_spec.choose_spec.choose_spec
  have hpath : e'.toPath.comp q.path = e₀.toPath.comp q₀.path := by
    have hp := congrArg (fun r : NoExitTargetPath γ ↦ (⟨r.source, r.path⟩ : Σ s, Path s _)) hpeq
    exact eq_of_heq (Sigma.mk.inj hp).2
  have hsplit := toPath_comp_eq_iff e' q.path e₀ q₀.path hpath
  have hstar : (⟨q.source, e'⟩ : Star a) = ⟨q₀.source, e₀⟩ := hsplit.1
  have hqeq : q = q₀ := NoExitTargetPath.ext (congrArg Sigma.fst hstar) hsplit.2
  change (if (⟨b, e⟩ : Star a) = ⟨q₀.source, e₀⟩ then Finsupp.single q₀ 1 else 0) = _
  rw [← hstar]
  by_cases hcond : (⟨b, e⟩ : Star a) = ⟨q.source, e'⟩
  · rw [ite_eq_left hcond, ite_eq_left hcond, hqeq]
  · rw [ite_eq_right hcond, ite_eq_right hcond]

/-- Verification of the nine Leavitt path algebra relations for `(noExitCycleRepP, noExitCycleRepS,
noExitCycleRepT)`. -/
theorem noExitCycleRep_relations (γ : NoExitCycleClass V) :
    (∀ u, noExitCycleRepP k γ u * noExitCycleRepP k γ u = noExitCycleRepP k γ u) ∧
    (∀ u v, u ≠ v → noExitCycleRepP k γ u * noExitCycleRepP k γ v = 0) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b),
      noExitCycleRepP k γ a * noExitCycleRepS k γ e = noExitCycleRepS k γ e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b),
      noExitCycleRepS k γ e * noExitCycleRepP k γ b = noExitCycleRepS k γ e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b),
      noExitCycleRepP k γ b * noExitCycleRepT k γ e = noExitCycleRepT k γ e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b),
      noExitCycleRepT k γ e * noExitCycleRepP k γ a = noExitCycleRepT k γ e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b),
      noExitCycleRepT k γ e * noExitCycleRepS k γ e = noExitCycleRepP k γ b) ∧
    (∀ ⦃a : V⦄ (x y : Star a), x ≠ y → noExitCycleRepT k γ x.2 * noExitCycleRepS k γ y.2 = 0) ∧
    (∀ (u : V) (hu : IsRegularVertex u),
      ∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
        noExitCycleRepS k γ x.2 * noExitCycleRepT k γ x.2 = noExitCycleRepP k γ u) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepP k γ u (noExitCycleRepP k γ u (Finsupp.single p 1)) =
      noExitCycleRepP k γ u (Finsupp.single p 1)
    rw [repP_single]; split_ifs with hp
    · rw [repP_single, ite_eq_left hp]
    · exact map_zero _
  · intro u v hne; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepP k γ u (noExitCycleRepP k γ v (Finsupp.single p 1)) = 0
    rw [repP_single]; split_ifs with hp
    · rw [repP_single, ite_eq_right (hp ▸ hne.symm)]
    · exact map_zero _
  · intro a b e; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepP k γ a (noExitCycleRepS k γ e (Finsupp.single p 1)) =
      noExitCycleRepS k γ e (Finsupp.single p 1)
    by_cases hpb : p.source = b
    · by_cases ha : a = γ.baseVertex
      · rw [repS_single_eq k γ e hpb ha, single_eq_smul_single_one, map_smul, repP_single,
          NoExitTargetPath.nil_source, ite_eq_left ha.symm]
      · rw [repS_single_ne k γ e hpb ha, repP_single, NoExitTargetPath.prepend_source,
          ite_eq_left rfl]
    · rw [repS_single_of_source_ne k γ e hpb, map_zero]
  · intro a b e; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepS k γ e (noExitCycleRepP k γ b (Finsupp.single p 1)) =
      noExitCycleRepS k γ e (Finsupp.single p 1)
    rw [repP_single]; split_ifs with hpb
    · rfl
    · rw [map_zero, repS_single_of_source_ne k γ e hpb]
  · intro a b e; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepP k γ b (noExitCycleRepT k γ e (Finsupp.single p 1)) =
      noExitCycleRepT k γ e (Finsupp.single p 1)
    by_cases hpa : p.source = a
    · by_cases hlen : 0 < p.path.length
      · obtain ⟨ha, q, e', hp⟩ := NoExitTargetPath.exists_prepend_of_length_pos hlen
        have ha' : a ≠ γ.baseVertex := hpa ▸ ha
        let e'' : a ⟶ q.source := hpa ▸ e'
        have hp' : p = NoExitTargetPath.prepend ha' e'' := by
          rw [hp]; cases hpa; rfl
        rw [hp', repT_single_prepend]
        split_ifs with hstar
        · have hqb : q.source = b := (congrArg Sigma.fst hstar).symm
          rw [repP_single, ite_eq_left hqb]
        · exact map_zero _
      · have hp0 : p = NoExitTargetPath.nil γ :=
          NoExitTargetPath.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hlen)
        subst hp0; dsimp only [NoExitTargetPath.nil_source] at hpa; subst hpa
        rw [repT_single_nil, single_eq_smul_single_one, map_smul, repP_single]
        have hstar : (⟨b, e⟩ : Star γ.baseVertex) = NoExitTargetPath.baseCycleHead γ :=
          (subsingleton_star_of_mem_noExitCycleVertices γ.baseVertex_mem).elim _ _
        have hb : (NoExitTargetPath.baseCycleTail γ).source = b :=
          (congrArg Sigma.fst hstar).symm
        rw [ite_eq_left hb]
    · rw [repT_single_of_source_ne k γ e hpa, map_zero]
  · intro a b e; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepT k γ e (noExitCycleRepP k γ a (Finsupp.single p 1)) =
      noExitCycleRepT k γ e (Finsupp.single p 1)
    rw [repP_single]; split_ifs with hpa
    · rfl
    · rw [map_zero, repT_single_of_source_ne k γ e hpa]
  · intro a b e; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepT k γ e (noExitCycleRepS k γ e (Finsupp.single p 1)) =
      noExitCycleRepP k γ b (Finsupp.single p 1)
    rw [repP_single]
    by_cases hpb : p.source = b
    · rw [ite_eq_left hpb]
      by_cases ha : a = γ.baseVertex
      · rw [repS_single_eq k γ e hpb ha]
        subst ha
        rw [single_eq_smul_single_one, map_smul, repT_single_nil, Finsupp.smul_single,
          smul_eq_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
        have hpeq : p = NoExitTargetPath.baseCycleTail γ :=
          NoExitTargetPath.eq_baseCycleTail_of_hom (hpb.symm ▸ e)
        rw [hpeq]
      · rw [repS_single_ne k γ e hpb ha, repT_single_prepend]
        have hst : (⟨b, e⟩ : Star a) = ⟨p.source, hpb.symm ▸ e⟩ := by cases hpb; rfl
        rw [ite_eq_left hst]
    · rw [ite_eq_right hpb, repS_single_of_source_ne k γ e hpb, map_zero]
  · intro a x y hxy; refine repEnd_ext k fun p ↦ ?_
    change noExitCycleRepT k γ x.2 (noExitCycleRepS k γ y.2 (Finsupp.single p 1)) = 0
    by_cases hpb : p.source = y.1
    · by_cases ha : a = γ.baseVertex
      · subst ha
        exact False.elim (hxy ((subsingleton_star_of_mem_noExitCycleVertices γ.baseVertex_mem).elim
          x y))
      · rw [repS_single_ne k γ y.2 hpb ha, repT_single_prepend]
        have hne : (⟨x.1, x.2⟩ : Star a) ≠ ⟨p.source, hpb.symm ▸ y.2⟩ := by
          intro h; apply hxy
          have h1 : x.1 = y.1 := (congrArg Sigma.fst h).trans hpb
          have h2 : x.2 ≍ y.2 := by
            rcases y with ⟨y1, y2⟩; dsimp only at hpb h h1 ⊢; subst hpb
            exact (Sigma.mk.inj h).2
          exact Sigma.ext h1 h2
        rw [ite_eq_right hne]
    · rw [repS_single_of_source_ne k γ y.2 hpb, map_zero]
  · intro u hu; refine repEnd_ext k fun p ↦ ?_
    rw [LinearMap.sum_apply, repP_single]
    by_cases hpu : p.source = u
    · rw [ite_eq_left hpu]
      by_cases hlen : 0 < p.path.length
      · obtain ⟨ha, q, e', hp⟩ := NoExitTargetPath.exists_prepend_of_length_pos hlen
        have ha' : u ≠ γ.baseVertex := hpu ▸ ha
        let e'' : u ⟶ q.source := hpu ▸ e'
        have hp' : p = NoExitTargetPath.prepend ha' e'' := by
          rw [hp]; cases hpu; rfl
        rw [hp']
        let x₀ : Star u := ⟨q.source, e''⟩
        rw [Finset.sum_eq_single x₀]
        · change noExitCycleRepS k γ e''
            (noExitCycleRepT k γ e'' (Finsupp.single (NoExitTargetPath.prepend ha' e'') 1)) = _
          rw [repT_single_prepend, ite_eq_left rfl, repS_single_ne k γ e'' rfl ha']
        · intro x _ hne
          change noExitCycleRepS k γ x.2
            (noExitCycleRepT k γ x.2 (Finsupp.single (NoExitTargetPath.prepend ha' e'') 1)) = 0
          rw [repT_single_prepend, ite_eq_right hne, map_zero]
        · intro hnot; exact False.elim (hnot (by simp))
      · have hp0 : p = NoExitTargetPath.nil γ :=
          NoExitTargetPath.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hlen)
        subst hp0; dsimp only [NoExitTargetPath.nil_source] at hpu; subst hpu
        rw [Finset.sum_eq_single (NoExitTargetPath.baseCycleHead γ)]
        · change noExitCycleRepS k γ (NoExitTargetPath.baseCycleHead γ).2
            (noExitCycleRepT k γ (NoExitTargetPath.baseCycleHead γ).2
              (Finsupp.single (NoExitTargetPath.nil γ) 1)) = _
          rw [repT_single_nil, single_eq_smul_single_one, map_smul,
            repS_single_eq k γ (NoExitTargetPath.baseCycleHead γ).2
              (p := NoExitTargetPath.baseCycleTail γ) rfl rfl,
            Finsupp.smul_single, smul_eq_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
            LaurentPolynomial.T_zero]
        · intro x _ hne
          exact False.elim (hne ((subsingleton_star_of_mem_noExitCycleVertices
            γ.baseVertex_mem).elim x _))
        · intro hnot; exact False.elim (hnot (by simp))
    · rw [ite_eq_right hpu]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      change noExitCycleRepS k γ x.2 (noExitCycleRepT k γ x.2 (Finsupp.single p 1)) = 0
      rw [repT_single_of_source_ne k γ x.2 hpu, map_zero]

/-- Explicit `k`-algebra representation of `RowFiniteLeavittPathAlgebra k V` on the free
`LaurentPolynomial k`-module `NoExitTargetPath γ →₀ LaurentPolynomial k` associated to a cycle
class `γ : NoExitCycleClass V`. -/
noncomputable def noExitCycleRep (γ : NoExitCycleClass V) :
    RowFiniteLeavittPathAlgebra k V →ₙₐ[k]
      Module.End k (NoExitTargetPath γ →₀ LaurentPolynomial k) :=
  let h := noExitCycleRep_relations k γ
  lift (vp := fun u ↦ (noExitCycleRepP k γ u).restrictScalars k)
    (ep := fun _ _ e ↦ (noExitCycleRepS k γ e).restrictScalars k)
    (gp := fun _ _ e ↦ (noExitCycleRepT k γ e).restrictScalars k)
    (h_idem := fun u ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (h.1 u) x)
    (h_orth := fun u v hne ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (h.2.1 u v hne) x)
    (h_ve := fun _ _ e ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (h.2.2.1 e) x)
    (h_ev := fun _ _ e ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (h.2.2.2.1 e) x)
    (h_vg := fun _ _ e ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (h.2.2.2.2.1 e) x)
    (h_gv := fun _ _ e ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (h.2.2.2.2.2.1 e) x)
    (h_ck1_diag := fun _ _ e ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (h.2.2.2.2.2.2.1 e) x)
    (h_ck1_off := fun _ x y hxy ↦
      LinearMap.ext fun z ↦ LinearMap.congr_fun (h.2.2.2.2.2.2.2.1 x y hxy) z)
    (h_ck2 := fun u hu ↦ LinearMap.ext fun z ↦ by
      rw [LinearMap.sum_apply]
      have hz := LinearMap.congr_fun (h.2.2.2.2.2.2.2.2 u hu) z
      rw [LinearMap.sum_apply] at hz
      exact hz)

private theorem noExitCycleRep_realPath_nil (γ : NoExitCycleClass V)
    (p : NoExitTargetPath γ) (f : LaurentPolynomial k) :
    noExitCycleRep k γ (realPath p.path) (Finsupp.single (NoExitTargetPath.nil γ) f) =
      Finsupp.single p f := by
  have hmain : ∀ n (p : NoExitTargetPath γ), p.path.length = n →
      noExitCycleRep k γ (realPath p.path) (Finsupp.single (NoExitTargetPath.nil γ) f) =
        Finsupp.single p f := by
    intro n
    induction n with
    | zero =>
      intro p hp
      obtain rfl := NoExitTargetPath.eq_nil_of_length_eq_zero hp
      change noExitCycleRep k γ (vertex γ.baseVertex)
        (Finsupp.single (NoExitTargetPath.nil γ) f) = _
      rw [noExitCycleRep, lift_vertex]
      change noExitCycleRepP k γ γ.baseVertex (Finsupp.single (NoExitTargetPath.nil γ) f) = _
      rw [single_eq_smul_single_one, map_smul, repP_single, NoExitTargetPath.nil_source,
        ite_eq_left rfl, Finsupp.smul_single, smul_eq_mul, mul_one]
    | succ n ih =>
      intro p hp
      rcases p with ⟨s, qp, hdl⟩
      dsimp only at hp
      obtain ⟨ha, q, e, hpeq⟩ :=
        NoExitTargetPath.exists_prepend_of_length_pos (p := ⟨s, qp, hdl⟩) (by omega : 0 < qp.length)
      have hqp : qp = e.toPath.comp q.path :=
        eq_of_heq (Sigma.mk.inj (congrArg
          (fun r : NoExitTargetPath γ ↦ (⟨r.source, r.path⟩ : Σ x, Path x _)) hpeq)).2
      dsimp only at ha e hpeq
      have hq : q.path.length = n := by
        rw [hqp, Path.length_comp, Path.length_toPath] at hp; omega
      change noExitCycleRep k γ (realPath qp)
        (Finsupp.single (NoExitTargetPath.nil γ) f) = _
      rw [hpeq, hqp, realPath_comp, realPath_toPath, map_mul]
      change noExitCycleRep k γ (arrow e)
        (noExitCycleRep k γ (realPath q.path) (Finsupp.single (NoExitTargetPath.nil γ) f)) = _
      rw [ih q hq, noExitCycleRep, lift_arrow]
      change noExitCycleRepS k γ e (Finsupp.single q f) = _
      rw [single_eq_smul_single_one, map_smul, repS_single_ne k γ e rfl ha,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  exact hmain p.path.length p rfl

private theorem noExitCycleRep_ghostPath_single (γ : NoExitCycleClass V)
    (q r : NoExitTargetPath γ) (f : LaurentPolynomial k) :
    noExitCycleRep k γ (ghostPath q.path) (Finsupp.single r f) =
      @ite _ (r = q) (Classical.propDecidable _)
        (Finsupp.single (NoExitTargetPath.nil γ) f) 0 := by
  rw [← noExitCycleRep_realPath_nil k γ r f]
  change (noExitCycleRep k γ (ghostPath q.path) * noExitCycleRep k γ (realPath r.path))
    (Finsupp.single (NoExitTargetPath.nil γ) f) = _
  rw [← map_mul]
  by_cases h : r = q
  · subst h
    rw [ite_eq_left rfl, ghostPath_mul_realPath_self]
    exact noExitCycleRep_realPath_nil k γ (NoExitTargetPath.nil γ) f
  · rw [ite_eq_right h,
      ghostPath_mul_realPath_targetPath_of_ne q r
        (fun heq ↦ h (eq_of_heq (Sigma.mk.inj heq).2).symm),
      map_zero, LinearMap.zero_apply]

private theorem noExitCycleRep_cyclePow_nil (γ : NoExitCycleClass V)
    (m : ℤ) (f : LaurentPolynomial k) :
    noExitCycleRep k γ (cyclePow γ m) (Finsupp.single (NoExitTargetPath.nil γ) f) =
      Finsupp.single (NoExitTargetPath.nil γ) (f * LaurentPolynomial.T m) := by
  have h1 : ∀ g : LaurentPolynomial k,
      noExitCycleRep k γ (cyclePow γ 1) (Finsupp.single (NoExitTargetPath.nil γ) g) =
        Finsupp.single (NoExitTargetPath.nil γ) (g * LaurentPolynomial.T 1) := fun g ↦ by
    have hbc : realPath (k := k) γ.baseCycle =
        arrow (NoExitTargetPath.baseCycleHead γ).2 *
          realPath (NoExitTargetPath.baseCycleTail γ).path := by
      have hfac := NoExitTargetPath.baseCycle_eq_head_comp_tail γ
      change realPath γ.baseCycle = _
      rw [hfac, ← realPath_toPath]
      exact realPath_comp (NoExitTargetPath.baseCycleHead γ).2.toPath
        (NoExitTargetPath.baseCycleTail γ).path
    have hpow1 : cyclePow (k := k) γ 1 = realPath γ.baseCycle := by
      change realPath (Path.nil.comp γ.baseCycle) = _; rw [Path.nil_comp]
    rw [hpow1, hbc, map_mul]
    change noExitCycleRep k γ (arrow (NoExitTargetPath.baseCycleHead γ).2)
      (noExitCycleRep k γ (realPath (NoExitTargetPath.baseCycleTail γ).path)
        (Finsupp.single (NoExitTargetPath.nil γ) g)) = _
    rw [noExitCycleRep_realPath_nil, noExitCycleRep, lift_arrow]
    change noExitCycleRepS k γ (NoExitTargetPath.baseCycleHead γ).2
      (Finsupp.single (NoExitTargetPath.baseCycleTail γ) g) = _
    rw [single_eq_smul_single_one, map_smul,
      repS_single_eq k γ (NoExitTargetPath.baseCycleHead γ).2
        (p := NoExitTargetPath.baseCycleTail γ) rfl rfl,
      Finsupp.smul_single, smul_eq_mul]
  have hm1 : ∀ g : LaurentPolynomial k,
      noExitCycleRep k γ (cyclePow γ (-1)) (Finsupp.single (NoExitTargetPath.nil γ) g) =
        Finsupp.single (NoExitTargetPath.nil γ) (g * LaurentPolynomial.T (-1)) := fun g ↦ by
    have hbc : ghostPath (k := k) γ.baseCycle =
        ghostPath (NoExitTargetPath.baseCycleTail γ).path *
          ghost (NoExitTargetPath.baseCycleHead γ).2 := by
      have hfac := NoExitTargetPath.baseCycle_eq_head_comp_tail γ
      rw [hfac, ← ghostPath_toPath]
      exact ghostPath_comp (NoExitTargetPath.baseCycleHead γ).2.toPath
        (NoExitTargetPath.baseCycleTail γ).path
    have hpowm1 : cyclePow (k := k) γ (-1) = ghostPath γ.baseCycle := by
      change ghostPath (Path.nil.comp γ.baseCycle) = _; rw [Path.nil_comp]
    rw [hpowm1, hbc, map_mul]
    change noExitCycleRep k γ (ghostPath (NoExitTargetPath.baseCycleTail γ).path)
      (noExitCycleRep k γ (ghost (NoExitTargetPath.baseCycleHead γ).2)
        (Finsupp.single (NoExitTargetPath.nil γ) g)) = _
    have ht : noExitCycleRep k γ (ghost (NoExitTargetPath.baseCycleHead γ).2)
        (Finsupp.single (NoExitTargetPath.nil γ) g) =
        Finsupp.single (NoExitTargetPath.baseCycleTail γ) (g * LaurentPolynomial.T (-1)) := by
      rw [noExitCycleRep, lift_ghost]
      change noExitCycleRepT k γ (NoExitTargetPath.baseCycleHead γ).2
        (Finsupp.single (NoExitTargetPath.nil γ) g) = _
      rw [single_eq_smul_single_one, map_smul, repT_single_nil, Finsupp.smul_single, smul_eq_mul]
    rw [ht, noExitCycleRep_ghostPath_single, ite_eq_left rfl]
  cases m with
  | ofNat n =>
    induction n generalizing f with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, LaurentPolynomial.T_zero, mul_one]
      exact noExitCycleRep_realPath_nil k γ (NoExitTargetPath.nil γ) f
    | succ n ih =>
      rw [Int.ofNat_eq_natCast, Nat.cast_succ, cyclePow_add, map_mul]
      change noExitCycleRep k γ (cyclePow γ (Int.ofNat n))
        (noExitCycleRep k γ (cyclePow γ 1) (Finsupp.single (NoExitTargetPath.nil γ) f)) = _
      rw [h1, ih, mul_assoc, ← LaurentPolynomial.T_add, Int.ofNat_eq_natCast, add_comm (1 : ℤ)]
  | negSucc n =>
    induction n generalizing f with
    | zero => exact hm1 f
    | succ n ih =>
      have hsucc : Int.negSucc (n + 1) = Int.negSucc n + (-1 : ℤ) := by omega
      rw [hsucc, cyclePow_add, map_mul]
      change noExitCycleRep k γ (cyclePow γ (Int.negSucc n))
        (noExitCycleRep k γ (cyclePow γ (-1)) (Finsupp.single (NoExitTargetPath.nil γ) f)) = _
      rw [hm1, ih, mul_assoc, ← LaurentPolynomial.T_add, add_comm (-1 : ℤ)]

private theorem noExitCycleRep_evalLaurent_nil (γ : NoExitCycleClass V)
    (g f : LaurentPolynomial k) :
    noExitCycleRep k γ (evalLaurent γ g) (Finsupp.single (NoExitTargetPath.nil γ) f) =
      Finsupp.single (NoExitTargetPath.nil γ) (f * g) := by
  rw [evalLaurent_def, Finsupp.sum, map_sum, LinearMap.sum_apply]
  have hrhs : f * g = ∑ m ∈ g.coeff.support, g.coeff m • (f * LaurentPolynomial.T m) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single g, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsm : AddMonoidAlgebra.single m (g.coeff m) = g.coeff m • LaurentPolynomial.T m := by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsm, mul_smul_comm]
  rw [hrhs]
  change _ = (Finsupp.singleAddHom (NoExitTargetPath.nil γ)) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, noExitCycleRep_cyclePow_nil, Finsupp.singleAddHom_apply,
    Finsupp.smul_single]

/-- Action of `noExitCycleMatrixHom k V x` under `noExitCycleRep k γ` recovers the `(p, q)` entry
of `x.component γ`. -/
theorem noExitCycleRep_matrixHom_apply (γ : NoExitCycleClass V)
    (x : Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
      (fun _ ↦ LaurentPolynomial k))
    (p q : NoExitTargetPath γ) :
    noExitCycleRep k γ (noExitCycleMatrixHom k V x) (Finsupp.single q 1) p =
      (x.component γ).entry p q := by
  classical
  have hsingle : ∀ (γ' : NoExitCycleClass V) (p' q' : NoExitTargetPath γ')
      (g : LaurentPolynomial k),
      noExitCycleRep k γ (realPath p'.path * evalLaurent γ' g * ghostPath q'.path)
        (Finsupp.single q 1) p =
      if hγ : γ' = γ then
        if hγ ▸ p' = p ∧ hγ ▸ q' = q then g else 0
      else 0 := fun γ' p' q' g ↦ by
    by_cases hγ : γ' = γ
    · subst hγ
      rw [dite_eq_left rfl, map_mul, map_mul]
      change noExitCycleRep k γ' (realPath p'.path)
        (noExitCycleRep k γ' (evalLaurent γ' g)
          (noExitCycleRep k γ' (ghostPath q'.path) (Finsupp.single q 1))) p = _
      rw [noExitCycleRep_ghostPath_single]
      by_cases hq : q = q'
      · subst hq
        rw [ite_eq_left rfl, noExitCycleRep_evalLaurent_nil, one_mul,
          noExitCycleRep_realPath_nil, Finsupp.single_apply]
        by_cases hp : p' = p
        · subst hp; simp
        · simp [hp, Ne.symm hp]
      · rw [ite_eq_right hq, map_zero, map_zero, zero_apply,
          ite_eq_right (fun hc ↦ hq hc.2.symm)]
    · rw [dite_eq_right hγ, ← noExitCycleRep_realPath_nil k γ q 1]
      change (noExitCycleRep k γ (realPath p'.path * evalLaurent γ' g * ghostPath q'.path) *
          noExitCycleRep k γ (realPath q.path))
        (Finsupp.single (NoExitTargetPath.nil γ) 1) p = 0
      rw [← map_mul, mul_assoc,
        ghostPath_mul_realPath_targetPath_of_ne q' q (fun heq ↦ hγ (Sigma.mk.inj heq).1),
        mul_zero, map_zero, LinearMap.zero_apply, zero_apply]
  have hcomp : ∀ (γ' : NoExitCycleClass V)
      (A : Matrix.FinSuppMatrix (NoExitTargetPath γ') (LaurentPolynomial k)),
      noExitCycleRep k γ (evalMatrixComponent γ' A) (Finsupp.single q 1) p =
      if hγ : γ' = γ then (hγ ▸ A).entry p q else 0 := fun γ' A ↦ by
    conv_lhs => rw [← Matrix.FinSuppMatrix.sum_single_eq A]
    rw [evalMatrixComponent_sum, map_sum, LinearMap.sum_apply]
    change (FunLike.evalAddMonoidHom (NoExitTargetPath γ →₀ LaurentPolynomial k) p)
      (∑ _ ∈ _, _) = _
    rw [map_sum]
    simp_rw [FunLike.evalAddMonoidHom_apply, evalMatrixComponent_single, hsingle]
    by_cases hγ : γ' = γ
    · subst hγ
      simp only [↓reduceDIte]
      by_cases hmem : (p, q) ∈ A.toFinsupp.support
      · rw [Finset.sum_eq_single (p, q)]
        · simp
        · intro pq _ hne
          rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2))]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [show A.entry p q = 0 from Finsupp.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun pq hmem' ↦ ?_
        rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hmem (by rwa [← h1, ← h2]))]
    · simp [hγ]
  rw [noExitCycleMatrixHom_apply, map_sum, LinearMap.sum_apply]
  change (FunLike.evalAddMonoidHom (NoExitTargetPath γ →₀ LaurentPolynomial k) p)
    (∑ _ ∈ _, _) = _
  rw [map_sum]
  simp_rw [FunLike.evalAddMonoidHom_apply, hcomp]
  by_cases hγ : γ ∈ x.support
  · rw [Finset.sum_eq_single γ]
    · simp
    · intro γ' _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hγ)
  · rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hγ,
      Matrix.FinSuppMatrix.entry_zero]
    refine Finset.sum_eq_zero fun γ' hγ' ↦ ?_
    have hne : γ' ≠ γ := fun heq ↦ hγ (heq ▸ hγ')
    simp [hne]

end CycleRepresentation

/-- `noExitCycleMatrixHom k V` is injective. -/
theorem noExitCycleMatrixHom_injective :
    Function.Injective (noExitCycleMatrixHom k V) := by
  intro x y hxy
  ext γ p q
  rw [← noExitCycleRep_matrixHom_apply k γ x p q, ← noExitCycleRep_matrixHom_apply k γ y p q, hxy]

/-! ### 4. Range identification with `noExitCycleIdeal k V` and `NonUnitalAlgEquiv` -/

private theorem twoSidedIdeal_sum_mem {ι : Type*}
    (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V))
    (s : Finset ι) (F : ι → RowFiniteLeavittPathAlgebra k V)
    (hF : ∀ i ∈ s, F i ∈ I) : (∑ i ∈ s, F i) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem ghost_baseCycleHead_eq (γ : NoExitCycleClass V) :
    ghost (k := k) (NoExitTargetPath.baseCycleHead γ).2 =
      realPath (NoExitTargetPath.baseCycleTail γ).path * cyclePow γ (-1) := by
  have hfac := NoExitTargetPath.baseCycle_eq_head_comp_tail γ
  have hno : ¬ (NoExitTargetPath.baseCycleTail γ).path.HasExit := by
    have h := γ.isNoExitCycle_baseCycle.not_hasExit
    rw [hfac] at h
    exact fun hc ↦ h ((Path.hasExit_comp (NoExitTargetPath.baseCycleHead γ).2.toPath
      (NoExitTargetPath.baseCycleTail γ).path).mpr (Or.inr hc))
  have hpowm1 : cyclePow (k := k) γ (-1) = ghostPath γ.baseCycle := by
    change ghostPath (Path.nil.comp γ.baseCycle) = _; rw [Path.nil_comp]
  have hreal : realPath (k := k) (NoExitTargetPath.baseCycleTail γ).path *
      ghostPath (NoExitTargetPath.baseCycleTail γ).path =
      vertex (NoExitTargetPath.baseCycleHead γ).1 :=
    realPath_mul_ghostPath_of_not_hasExit hno
  rw [hpowm1, hfac, ghostPath_comp (NoExitTargetPath.baseCycleHead γ).2.toPath
      (NoExitTargetPath.baseCycleTail γ).path,
    ghostPath_toPath, ← mul_assoc]
  change _ = (realPath (NoExitTargetPath.baseCycleTail γ).path *
      ghostPath (NoExitTargetPath.baseCycleTail γ).path) *
      ghost (NoExitTargetPath.baseCycleHead γ).2
  rw [hreal, vertex_mul_ghost]

private theorem start_mem_dropLast_of_length_pos {u w : V} {p : Path u w} (hp : 0 < p.length) :
    u ∈ p.vertices.dropLast := by
  obtain ⟨z, e, r, rfl⟩ := Path.exists_toPath_comp_of_length_pos hp
  have hcons : (e.toPath.comp r).vertices = u :: r.vertices := by
    rw [Path.vertices_comp, Path.vertices_toPath]; rfl
  rw [hcons, List.dropLast_cons_of_ne_nil r.vertices_ne_nil]
  exact List.mem_cons_self ..

private theorem exists_targetPath_not_hasExit_of_mem {u : V} (hu : u ∈ noExitCycleVertices V) :
    ∃ p : NoExitTargetPath (NoExitCycleClass.mk hu), p.source = u ∧ ¬ p.path.HasExit := by
  let γ := NoExitCycleClass.mk hu
  by_cases huv : u = γ.baseVertex
  · exact ⟨NoExitTargetPath.nil γ, huv.symm, by simp⟩
  · have hmem : u ∈ γ.baseCycle.vertices := NoExitCycleClass.mem_baseCycle_vertices hu
    obtain ⟨p₁, p₂, hp⟩ := γ.baseCycle.exists_eq_comp_of_mem_vertices hmem
    have hno : ¬ p₂.HasExit := by
      have h := γ.isNoExitCycle_baseCycle.not_hasExit
      rw [hp, Path.hasExit_comp] at h
      exact fun hc ↦ h (Or.inr hc)
    have hdl : γ.baseVertex ∉ p₂.vertices.dropLast := by
      have hnodup : γ.baseCycle.vertices.dropLast.Nodup := γ.isNoExitCycle_baseCycle.isCycle.2
      have hp1_pos : 0 < p₁.length := by
        by_contra h0
        exact huv (Path.eq_of_length_zero p₁ (Nat.eq_zero_of_not_pos h0)).symm
      have hsplit : γ.baseCycle.vertices.dropLast =
          p₁.vertices.dropLast ++ p₂.vertices.dropLast := by
        rw [hp, Path.vertices_comp]
        exact List.dropLast_append_of_ne_nil p₂.vertices_ne_nil
      rw [hsplit, List.nodup_append] at hnodup
      exact fun hmem2 ↦ hnodup.2.2 γ.baseVertex (start_mem_dropLast_of_length_pos hp1_pos)
        γ.baseVertex hmem2 rfl
    exact ⟨⟨u, p₂, hdl⟩, rfl, hno⟩

/-- The image of `noExitCycleMatrixHom k V` coincides with `noExitCycleIdeal k V`. -/
theorem range_noExitCycleMatrixHom :
    Set.range (noExitCycleMatrixHom k V) = (noExitCycleIdeal k V : Set _) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, noExitCycleMatrixHom_apply]
    refine twoSidedIdeal_sum_mem _ _ _ fun γ _ ↦ ?_
    rw [← Matrix.FinSuppMatrix.sum_single_eq (x.component γ), evalMatrixComponent_sum]
    refine twoSidedIdeal_sum_mem _ _ _ fun pq _ ↦ ?_
    rw [evalMatrixComponent_single, ← evalLaurent_mul_vertex]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (vertex_mem_noExitCycleIdeal k V γ.baseVertex_mem)))
  · let R : Set (RowFiniteLeavittPathAlgebra k V) := Set.range (noExitCycleMatrixHom k V)
    have hzero : (0 : RowFiniteLeavittPathAlgebra k V) ∈ R := ⟨0, map_zero _⟩
    have hadd : ∀ {x y}, x ∈ R → y ∈ R → x + y ∈ R := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
    have hneg : ∀ {x}, x ∈ R → -x ∈ R := by
      rintro _ ⟨x, rfl⟩; exact ⟨-x, map_neg _ x⟩
    have hsmul : ∀ (r : k) {x}, x ∈ R → r • x ∈ R := by
      rintro r _ ⟨x, rfl⟩; exact ⟨r • x, map_smul _ r x⟩
    have hgen_unit : ∀ (γ : NoExitCycleClass V) (p q : NoExitTargetPath γ)
        (f : LaurentPolynomial k),
        realPath (k := k) p.path * evalLaurent γ f * ghostPath q.path ∈ R :=
      fun γ p q f ↦
        ⟨Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
          (Matrix.FinSuppMatrix.single p q f),
          noExitCycleMatrixHom_of_single γ p q f⟩
    have hsum : ∀ {ι : Type (max u v)} (s : Finset ι) (F : ι → RowFiniteLeavittPathAlgebra k V),
        (∀ i ∈ s, F i ∈ R) → (∑ i ∈ s, F i) ∈ R := fun s F hF ↦ by
      classical
      induction s using Finset.induction with
      | empty => simpa using hzero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd (hF a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    have hsumU : ∀ (s : Finset (NoExitCycleClass V))
        (F : NoExitCycleClass V → RowFiniteLeavittPathAlgebra k V),
        (∀ i ∈ s, F i ∈ R) → (∑ i ∈ s, F i) ∈ R := fun s F hF ↦ by
      classical
      induction s using Finset.induction with
      | empty => simpa using hzero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd (hF a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    have hmul_left_unit : ∀ (a : RowFiniteLeavittPathAlgebra k V),
        (∀ (γ : NoExitCycleClass V) (p q : NoExitTargetPath γ) (f : LaurentPolynomial k),
          a * (realPath p.path * evalLaurent γ f * ghostPath q.path) ∈ R) →
        ∀ y ∈ R, a * y ∈ R := by
      rintro a ha _ ⟨x, rfl⟩
      rw [noExitCycleMatrixHom_apply, Finset.mul_sum]
      refine hsumU _ _ fun γ _ ↦ ?_
      rw [← Matrix.FinSuppMatrix.sum_single_eq (x.component γ), evalMatrixComponent_sum,
        Finset.mul_sum]
      refine hsum _ _ fun pq _ ↦ ?_
      rw [evalMatrixComponent_single]
      exact ha γ pq.1 pq.2 _
    have hinvol : ∀ {y}, y ∈ R → invol k V y ∈ R := by
      rintro _ ⟨x, rfl⟩
      rw [noExitCycleMatrixHom_apply, map_sum]
      refine hsumU _ _ fun γ _ ↦ ?_
      rw [← Matrix.FinSuppMatrix.sum_single_eq (x.component γ), evalMatrixComponent_sum, map_sum]
      refine hsum _ _ fun pq _ ↦ ?_
      rw [evalMatrixComponent_single, invol_mul, invol_mul, invol_ghostPath, invol_evalLaurent,
        invol_realPath, ← mul_assoc]
      exact hgen_unit γ pq.2 pq.1 (involLaurent _)
    have hleft : ∀ {a y : RowFiniteLeavittPathAlgebra k V}, y ∈ R → a * y ∈ R := by
      let S : NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) :=
        { carrier := {a | ∀ y ∈ R, a * y ∈ R}
          zero_mem' := fun _ _ ↦ by rw [zero_mul]; exact hzero
          add_mem' := fun hx hy y hR ↦ by rw [add_mul]; exact hadd (hx y hR) (hy y hR)
          mul_mem' := fun hx hy y hR ↦ by rw [mul_assoc]; exact hx _ (hy y hR)
          smul_mem' := fun r _ hx y hR ↦ by rw [smul_mul_assoc]; exact hsmul r (hx y hR) }
      let incl : S →ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
          map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hv_real_ne : ∀ {u a b : V} (h : u ≠ a) (r : Path a b),
          vertex (k := k) u * realPath r = 0 := fun h r ↦ by
        rw [← vertex_mul_realPath r, ← mul_assoc, vertex_mul_vertex_of_ne h, zero_mul]
      have hv_mem : ∀ u : V, vertex (k := k) u ∈ S := fun u ↦
        hmul_left_unit (vertex u) fun γ p q f ↦ by
          by_cases h : u = p.source
          · subst h; rw [← mul_assoc, ← mul_assoc, vertex_mul_realPath]; exact hgen_unit γ p q f
          · rw [← mul_assoc, ← mul_assoc, hv_real_ne h p.path, zero_mul, zero_mul]
            exact hzero
      have he_mem : ∀ {a b : V} (e : a ⟶ b), arrow (k := k) e ∈ S := fun {a b} e ↦
        hmul_left_unit (arrow e) fun γ p q f ↦ by
          by_cases hpb : b = p.source
          · subst hpb
            by_cases ha : a = γ.baseVertex
            · subst ha
              rw [← mul_assoc, ← mul_assoc, ← realPath_toPath, ← realPath_comp,
                NoExitTargetPath.toPath_comp_eq_baseCycle e,
                show realPath (k := k) γ.baseCycle = evalLaurent γ (LaurentPolynomial.T 1) by
                  rw [evalLaurent_T]; change _ = realPath (Path.nil.comp γ.baseCycle)
                  rw [Path.nil_comp],
                ← evalLaurent_mul, ← vertex_mul_evalLaurent]
              exact hgen_unit γ (NoExitTargetPath.nil γ) q (LaurentPolynomial.T 1 * f)
            · rw [← mul_assoc, ← mul_assoc, ← realPath_toPath, ← realPath_comp]
              exact hgen_unit γ (NoExitTargetPath.prepend ha e) q f
          · rw [← mul_assoc, ← mul_assoc, ← arrow_mul_vertex e, mul_assoc (arrow e),
              hv_real_ne hpb p.path, mul_zero, zero_mul, zero_mul]
            exact hzero
      have hg_mem : ∀ {a b : V} (e : a ⟶ b), ghost (k := k) e ∈ S := fun {a b} e ↦
        hmul_left_unit (ghost e) fun γ p q f ↦ by
          by_cases hpa : a = p.source
          · rcases p with ⟨s, qp, hdl⟩
            dsimp only at hpa; subst hpa
            by_cases hlen : 0 < qp.length
            · obtain ⟨ha, p', e', hpeq⟩ :=
                NoExitTargetPath.exists_prepend_of_length_pos (p := ⟨a, qp, hdl⟩) hlen
              have hqp : qp = e'.toPath.comp p'.path :=
                eq_of_heq (Sigma.mk.inj (congrArg
                  (fun r : NoExitTargetPath γ ↦ (⟨r.source, r.path⟩ : Σ x, Path x _)) hpeq)).2
              dsimp only at ha e'
              change ghost e * (realPath qp * evalLaurent γ f * ghostPath q.path) ∈ R
              rw [hqp, realPath_comp, realPath_toPath, ← mul_assoc, ← mul_assoc, ← mul_assoc]
              by_cases hstar : (⟨b, e⟩ : Star a) = ⟨p'.source, e'⟩
              · obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq he
                rw [ghost_mul_arrow_self, vertex_mul_realPath]
                exact hgen_unit γ p' q f
              · rw [ghost_mul_arrow_of_ne (x := ⟨b, e⟩) (y := ⟨p'.source, e'⟩) hstar,
                  zero_mul, zero_mul, zero_mul]
                exact hzero
            · have hnil_eq : (⟨a, qp, hdl⟩ : NoExitTargetPath γ) = NoExitTargetPath.nil γ :=
                NoExitTargetPath.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hlen)
              have hs : a = γ.baseVertex := congrArg NoExitTargetPath.source hnil_eq
              subst hs
              have hqp : qp = Path.nil :=
                Path.eq_nil_of_length_zero qp (Nat.eq_zero_of_not_pos hlen)
              subst hqp
              have hstar : (⟨b, e⟩ : Star γ.baseVertex) = NoExitTargetPath.baseCycleHead γ :=
                (subsingleton_star_of_mem_noExitCycleVertices γ.baseVertex_mem).elim _ _
              have hb : b = (NoExitTargetPath.baseCycleHead γ).1 := congrArg Sigma.fst hstar
              subst hb
              have he : e = (NoExitTargetPath.baseCycleHead γ).2 := eq_of_heq (Sigma.mk.inj hstar).2
              subst he
              change ghost (k := k) (NoExitTargetPath.baseCycleHead γ).2 *
                (vertex γ.baseVertex * evalLaurent γ f * ghostPath q.path) ∈ R
              rw [← mul_assoc, ← mul_assoc, ghost_mul_vertex, ghost_baseCycleHead_eq,
                show cyclePow (k := k) γ (-1) = evalLaurent γ (LaurentPolynomial.T (-1)) from
                  (evalLaurent_T γ (-1)).symm,
                mul_assoc (realPath _), ← evalLaurent_mul]
              exact hgen_unit γ (NoExitTargetPath.baseCycleTail γ) q (LaurentPolynomial.T (-1) * f)
          · rw [← mul_assoc, ← mul_assoc, ← ghost_mul_vertex e, mul_assoc (ghost e),
              hv_real_ne hpa p.path, mul_zero, zero_mul, zero_mul]
            exact hzero
      let sec : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] S :=
        lift (vp := fun u ↦ (⟨vertex u, hv_mem u⟩ : S))
          (ep := fun _ _ e ↦ ⟨arrow e, he_mem e⟩)
          (gp := fun _ _ e ↦ ⟨ghost e, hg_mem e⟩)
          (h_idem := fun u ↦ Subtype.ext (vertex_mul_self u))
          (h_orth := fun _ _ h ↦ Subtype.ext (vertex_mul_vertex_of_ne h))
          (h_ve := fun _ _ e ↦ Subtype.ext (vertex_mul_arrow e))
          (h_ev := fun _ _ e ↦ Subtype.ext (arrow_mul_vertex e))
          (h_vg := fun _ _ e ↦ Subtype.ext (vertex_mul_ghost e))
          (h_gv := fun _ _ e ↦ Subtype.ext (ghost_mul_vertex e))
          (h_ck1_diag := fun _ _ e ↦ Subtype.ext (ghost_mul_arrow_self e))
          (h_ck1_off := fun _ _ _ h ↦ Subtype.ext (ghost_mul_arrow_of_ne h))
          (h_ck2 := fun u hu ↦ Subtype.ext (by
            change incl (∑ x ∈ _, _) = vertex u
            rw [map_sum]; exact sum_arrow_mul_ghost hu))
      have hcomp : incl.comp sec = NonUnitalAlgHom.id k _ := by
        apply hom_ext
        · intro u; simp [incl, sec]
        · intro _ _ e; simp [incl, sec]
        · intro _ _ e; simp [incl, sec]
      intro a y hy
      have ha : (sec a).val = a := DFunLike.congr_fun hcomp a
      rw [← ha]
      exact (sec a).property y hy
    have hright : ∀ {y a : RowFiniteLeavittPathAlgebra k V}, y ∈ R → y * a ∈ R := by
      intro y a hy
      have hinv : y * a = invol k V (invol k V a * invol k V y) := by
        rw [invol_mul, invol_invol, invol_invol]
      rw [hinv]
      exact hinvol (hleft (hinvol hy))
    let I_R : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V) :=
      TwoSidedIdeal.mk' R hzero hadd hneg hleft hright
    have hle : noExitCycleIdeal k V ≤ I_R := by
      rw [noExitCycleIdeal_def, TwoSidedIdeal.span_le]
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      obtain ⟨p, hsrc, hno⟩ := exists_targetPath_not_hasExit_of_mem hu
      refine ⟨Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k)
        (NoExitCycleClass.mk hu) (Matrix.FinSuppMatrix.single p p 1), ?_⟩
      rw [noExitCycleMatrixHom_of_single, evalLaurent_one, realPath_mul_vertex,
        realPath_mul_ghostPath_of_not_hasExit hno, hsrc]
    intro x hx
    exact (TwoSidedIdeal.mem_mk' ..).mp (hle hx)

variable (k V) in
/-- The no-exit cycle ideal `noExitCycleIdeal k V` bundled as a `NonUnitalSubalgebra k` of
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def noExitCycleSubalgebra :
    NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) where
  carrier := (noExitCycleIdeal k V : Set (RowFiniteLeavittPathAlgebra k V))
  zero_mem' := (noExitCycleIdeal k V).zero_mem
  add_mem' hx hy := (noExitCycleIdeal k V).add_mem hx hy
  mul_mem' hx _ := (noExitCycleIdeal k V).mul_mem_right _ _ hx
  smul_mem' r _ hx := smul_mem_twoSidedIdeal (noExitCycleIdeal k V) r hx

@[simp, grind =] theorem mem_noExitCycleSubalgebra_iff {x : RowFiniteLeavittPathAlgebra k V} :
    x ∈ noExitCycleSubalgebra k V ↔ x ∈ noExitCycleIdeal k V := Iff.rfl

variable (k V) in
/-- Matrix–Laurent decomposition isomorphism: `noExitCycleIdeal k V` is isomorphic as a non-unital
`k`-algebra to `⨁_{γ ∈ Γ} M_{Λ_γ}(k[x, x⁻¹])`. -/
noncomputable def noExitCycleMatrixEquiv :
    Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath (fun _ ↦ LaurentPolynomial k)
      ≃ₙₐ[k] noExitCycleSubalgebra k V :=
  let toSub :
      Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath (fun _ ↦ LaurentPolynomial k) →
        noExitCycleSubalgebra k V :=
    fun x ↦ ⟨noExitCycleMatrixHom k V x,
      (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) _).mp ⟨x, rfl⟩⟩
  let hbij : Function.Bijective toSub :=
    ⟨fun x y h ↦ noExitCycleMatrixHom_injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨x, hx⟩ := (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) y).mpr hy
       exact ⟨x, Subtype.ext hx⟩⟩
  { Equiv.ofBijective toSub hbij with
    map_add' := fun x y ↦ Subtype.ext (map_add (noExitCycleMatrixHom k V) x y)
    map_mul' := fun x y ↦ Subtype.ext (map_mul (noExitCycleMatrixHom k V) x y)
    map_smul' := fun r x ↦ Subtype.ext (map_smul (noExitCycleMatrixHom k V) r x) }

@[simp, grind =] theorem noExitCycleMatrixEquiv_apply_val
    (x : Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
      (fun _ ↦ LaurentPolynomial k)) :
    (noExitCycleMatrixEquiv k V x : RowFiniteLeavittPathAlgebra k V) =
      noExitCycleMatrixHom k V x := rfl

end MatrixLaurentDecomposition

end RowFiniteLeavittPathAlgebra

end Quiver
