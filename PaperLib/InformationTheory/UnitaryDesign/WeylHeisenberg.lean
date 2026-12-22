module

public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
public import Mathlib.FieldTheory.Finite.Trace

/-!
# Finite-Field Trace Duality and Prime-Dimension Weyl–Heisenberg Operators

Frobenius power-sum representations and trace-dual basis duality over finite extensions
`F / ZMod p`, together with cyclic shift, clock phase, and discrete Weyl–Heisenberg operator
bases on `Matrix (ZMod p) (ZMod p) ℂ`.

## Main declarations

- `FiniteField.algebraMap_trace_zmod_eq_sum_range_pow`,
  `FiniteField.algebraMap_trace_zmod_eq_sum_Icc_pow`, `FiniteField.IsTraceDualBasis`,
  `FiniteField.traceDualBasis`, `FiniteField.IsTraceDualBasis.sum_repr_mul_eq_trace`.
- `WeylHeisenberg.rootOfUnity_pow`.
- `Matrix.quditShift`, `Matrix.quditPhase`, `Matrix.weylHeisenberg`,
  `Matrix.weylHeisenbergBasis`, `Matrix.weylHeisenberg_conjTranspose`,
  `Matrix.weylHeisenberg_conjTranspose_ne_neg_phase_three`,
  `Matrix.weylHeisenberg_mul`, `Matrix.weylHeisenberg_mul_comm`,
  `Matrix.trace_conjTranspose_weylHeisenberg_mul`.

## References

* Keiya Ichikawa, Kenji Yasunaga, *Lower Bounds on Pauli Manipulation Detection Codes*,
  arXiv:2504.00357 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Finite-field Frobenius trace sums and trace-dual bases -/

namespace FiniteField

section FrobeniusTraceSum
variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- Unshifted Frobenius power-sum representation of the algebraic field trace from a finite
`ZMod p`-algebra field `F` to `ZMod p`. -/
theorem algebraMap_trace_zmod_eq_sum_range_pow (a : F) :
    algebraMap (ZMod p) F (Algebra.trace (ZMod p) F a) =
      ∑ r ∈ Finset.range (Module.finrank (ZMod p) F), a ^ (p ^ r) := by
  simpa [Nat.card_zmod] using FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F a

/-- Shifted Frobenius power-sum representation of the algebraic field trace from a finite
`ZMod p`-algebra field `F` to `ZMod p` over `1 ≤ r ≤ finrank (ZMod p) F`. -/
theorem algebraMap_trace_zmod_eq_sum_Icc_pow (a : F) :
    algebraMap (ZMod p) F (Algebra.trace (ZMod p) F a) =
      ∑ r ∈ Finset.Icc 1 (Module.finrank (ZMod p) F), a ^ (p ^ r) := by
  have := Fintype.ofFinite F
  rw [algebraMap_trace_zmod_eq_sum_range_pow]
  have hpos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  set k := Module.finrank (ZMod p) F - 1
  have hk : Module.finrank (ZMod p) F = k + 1 := (Nat.sub_add_cancel hpos).symm
  have hcard : Fintype.card F = p ^ (k + 1) := by
    rw [← hk, Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card p]
  have hpow : a ^ (p ^ (k + 1)) = a := by rw [← hcard, FiniteField.pow_card]
  have hIcc : Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 1 + 1) := by ext x; simp
  rw [hk, Finset.sum_range_succ', hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Finset.sum_range_succ]
  simp only [Nat.add_comm 1, pow_zero, pow_one, hpow]

end FrobeniusTraceSum

section TraceDualBasis
variable (p : ℕ) [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F] [DecidableEq I]

/-- Two `ZMod p`-bases `α` and `β` of `F` indexed by `I` form a trace-dual pair if
`trace (α i * β j) = δ_{i, j}` for all `i, j : I`. -/
def IsTraceDualBasis (α β : Module.Basis I (ZMod p) F) : Prop :=
  ∀ i j : I, Algebra.trace (ZMod p) F (α i * β j) = if i = j then 1 else 0

/-- Definitional expansion of `FiniteField.IsTraceDualBasis`. -/
theorem isTraceDualBasis_def (α β : Module.Basis I (ZMod p) F) :
    IsTraceDualBasis p α β ↔
      ∀ i j : I, Algebra.trace (ZMod p) F (α i * β j) = if i = j then 1 else 0 := by
  rfl

/-- The unique `ZMod p`-basis of a finite field `F` trace-dual to `α` under
`Algebra.traceForm (ZMod p) F`. -/
noncomputable def traceDualBasis [Finite F] [Finite I]
    (α : Module.Basis I (ZMod p) F) : Module.Basis I (ZMod p) F :=
  (Algebra.traceForm (ZMod p) F).dualBasis (traceForm_nondegenerate (ZMod p) F) α

/-- Definitional expansion of `FiniteField.traceDualBasis`. -/
theorem traceDualBasis_def [Finite F] [Finite I] (α : Module.Basis I (ZMod p) F) :
    traceDualBasis p α =
      (Algebra.traceForm (ZMod p) F).dualBasis (traceForm_nondegenerate (ZMod p) F) α := by
  rfl

/-- Coordinate functional of `traceDualBasis p α` evaluated at `a` and index `i`. -/
@[simp, grind =]
theorem traceDualBasis_repr_apply [Finite F] [Finite I]
    (α : Module.Basis I (ZMod p) F) (a : F) (i : I) :
    (traceDualBasis p α).repr a i = Algebra.trace (ZMod p) F (a * α i) :=
  (Algebra.traceForm (ZMod p) F).dualBasis_repr_apply (traceForm_nondegenerate (ZMod p) F) α a i

/-- Taking `traceDualBasis` twice recovers the original `ZMod p`-basis. -/
@[simp]
theorem traceDualBasis_traceDualBasis [Finite F] [Finite I]
    (α : Module.Basis I (ZMod p) F) :
    traceDualBasis p (traceDualBasis p α) = α :=
  α.traceDual_traceDual

/-- Any `ZMod p`-basis `α` of a finite field `F` and its `traceDualBasis` form a trace-dual pair. -/
@[simp]
theorem isTraceDualBasis_traceDualBasis [Finite F] [Finite I]
    (α : Module.Basis I (ZMod p) F) :
    IsTraceDualBasis p α (traceDualBasis p α) := fun i j ↦
  α.trace_mul_traceDual i j

/-- Characterization of trace-dual basis pairs via equality with `traceDualBasis`. -/
theorem isTraceDualBasis_iff_eq_traceDualBasis [Finite F] [Finite I]
    (α β : Module.Basis I (ZMod p) F) :
    IsTraceDualBasis p α β ↔ β = traceDualBasis p α := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isTraceDualBasis_traceDualBasis p α⟩
  apply DFunLike.coe_injective; symm
  exact α.traceDual_eq_iff.mpr fun i j ↦ by simpa [Algebra.traceForm_apply, mul_comm] using h j i

end TraceDualBasis

section IsTraceDualBasisAPI
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F] [DecidableEq I]
  {α β : Module.Basis I (ZMod p) F}

/-- Symmetry of the trace-dual basis relation. -/
theorem IsTraceDualBasis.symm (h : IsTraceDualBasis p α β) : IsTraceDualBasis p β α := fun i j ↦ by
  rw [mul_comm, h j i]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · rfl

/-- Diagonal pairing `trace (α i * β i) = 1` of a trace-dual basis pair. -/
@[simp]
theorem IsTraceDualBasis.trace_mul_self (h : IsTraceDualBasis p α β) (i : I) :
    Algebra.trace (ZMod p) F (α i * β i) = 1 := by
  simpa using h i i

/-- Off-diagonal orthogonality of a trace-dual basis pair. -/
theorem IsTraceDualBasis.trace_mul_of_ne (h : IsTraceDualBasis p α β) {i j : I} (hij : i ≠ j) :
    Algebra.trace (ZMod p) F (α i * β j) = 0 := by
  simpa [hij] using h i j

/-- Uniqueness of the trace-dual basis: `IsTraceDualBasis p α β` forces `β = traceDualBasis p α`. -/
theorem IsTraceDualBasis.eq_traceDualBasis [Finite F] [Finite I] (h : IsTraceDualBasis p α β) :
    β = traceDualBasis p α :=
  (isTraceDualBasis_iff_eq_traceDualBasis p α β).mp h

/-- Coordinate dot product in a trace-dual basis pair `(α, β)` recovers `Algebra.trace (a * b)`. -/
theorem IsTraceDualBasis.sum_repr_mul_eq_trace [Finite F] [Fintype I]
    (h : IsTraceDualBasis p α β) (a b : F) :
    ∑ i : I, α.repr a i * β.repr b i = Algebra.trace (ZMod p) F (a * b) := by
  rw [h.eq_traceDualBasis]
  have hterm : ∀ i : I, α.repr a i * (traceDualBasis p α).repr b i =
      Algebra.trace (ZMod p) F (b * (α.repr a i • α i)) := fun i ↦ by
    rw [traceDualBasis_repr_apply, ← smul_eq_mul, ← LinearMap.map_smul, mul_smul_comm]
  simp_rw [hterm, ← map_sum, ← Finset.mul_sum, α.sum_repr, mul_comm]

end IsTraceDualBasisAPI

end FiniteField

/-! ### 2. Prime-dimension shift, phase, and Weyl–Heisenberg operators -/

namespace WeylHeisenberg

/-- Raising `WeylHeisenberg.rootOfUnity x` to a natural-number power `k` multiplies its `ZMod N`
argument by `(k : ZMod N)` for any nonzero modulus `N`. -/
theorem rootOfUnity_pow {N : ℕ} [NeZero N] (x : ZMod N) (k : ℕ) :
    WeylHeisenberg.rootOfUnity x ^ k = WeylHeisenberg.rootOfUnity ((k : ZMod N) * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← WeylHeisenberg.rootOfUnity_add]; congr 1; push_cast; ring

end WeylHeisenberg

namespace Matrix

section QuditShiftPhase

/-- Cyclic shift matrix `T` on `ZMod p` with entries `T y x = δ_{y, x + 1}`. -/
def quditShift (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun y x ↦ if y = x + 1 then 1 else 0

/-- Definitional expansion of `Matrix.quditShift`. -/
theorem quditShift_def (p : ℕ) :
    quditShift p = Matrix.of fun y x ↦ if y = x + 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.quditShift`. -/
@[simp, grind =]
theorem quditShift_apply (p : ℕ) (y x : ZMod p) :
    quditShift p y x = if y = x + 1 then 1 else 0 := by rfl

/-- Diagonal clock phase matrix `R` on `ZMod p` with diagonal entries `rootOfUnity x`. -/
noncomputable def quditPhase (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun x ↦ WeylHeisenberg.rootOfUnity x

/-- Definitional expansion of `Matrix.quditPhase`. -/
theorem quditPhase_def (p : ℕ) :
    quditPhase p = Matrix.diagonal fun x ↦ WeylHeisenberg.rootOfUnity x := by rfl

/-- Entrywise evaluation of `Matrix.quditPhase`. -/
@[simp, grind =]
theorem quditPhase_apply (p : ℕ) (y x : ZMod p) :
    quditPhase p y x = if y = x then WeylHeisenberg.rootOfUnity x else 0 := by
  rw [quditPhase_def]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Diagonal entry of `Matrix.quditPhase`. -/
theorem quditPhase_apply_self (p : ℕ) (x : ZMod p) :
    quditPhase p x x = WeylHeisenberg.rootOfUnity x := by simp

/-- Off-diagonal entry of `Matrix.quditPhase`. -/
theorem quditPhase_apply_of_ne (p : ℕ) {y x : ZMod p} (h : y ≠ x) :
    quditPhase p y x = 0 := by simp [h]

end QuditShiftPhase

section WeylHeisenbergAlgebra
variable {p : ℕ} [NeZero p]

/-- Discrete Weyl–Heisenberg operator `W_{u, v} = T^{u.val} * R^{v.val}` on `ZMod p`. -/
noncomputable def weylHeisenberg (u v : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  quditShift p ^ u.val * quditPhase p ^ v.val

/-- Definitional expansion of `Matrix.weylHeisenberg`. -/
theorem weylHeisenberg_def (u v : ZMod p) :
    weylHeisenberg u v = quditShift p ^ u.val * quditPhase p ^ v.val := by rfl

/-- Matrix entries of powers of `Matrix.quditShift` on `ZMod p` for nonzero `p`. -/
theorem quditShift_pow_apply (k : ℕ) (y x : ZMod p) :
    (quditShift p ^ k) y x = if y = x + (k : ZMod p) then 1 else 0 := by
  induction k generalizing y x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (x + 1)]
    · simp only [ih, quditShift_apply, ↓reduceIte, mul_one]
      have hring : x + 1 + (k : ZMod p) = x + ((k + 1 : ℕ) : ZMod p) := by push_cast; ring
      rw [hring]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Matrix entries of powers of `Matrix.quditPhase` on `ZMod p` for nonzero `p`. -/
theorem quditPhase_pow_apply (k : ℕ) (y x : ZMod p) :
    (quditPhase p ^ k) y x =
      if y = x then WeylHeisenberg.rootOfUnity ((k : ZMod p) * x) else 0 := by
  rw [quditPhase_def, Matrix.diagonal_pow]
  by_cases h : y = x
  · subst h; simp [WeylHeisenberg.rootOfUnity_pow]
  · simp [h]

/-- The `p`-th power of `Matrix.quditShift p` is the identity matrix for nonzero `p`. -/
@[simp]
theorem quditShift_pow_self : quditShift p ^ p = 1 := by
  ext y x; simp [quditShift_pow_apply, Matrix.one_apply]

/-- The `p`-th power of `Matrix.quditPhase p` is the identity matrix for nonzero `p`. -/
@[simp]
theorem quditPhase_pow_self : quditPhase p ^ p = 1 := by
  ext y x; simp [quditPhase_pow_apply, Matrix.one_apply]

/-- Entrywise evaluation of `Matrix.weylHeisenberg` on `ZMod p` for nonzero `p`. -/
@[simp, grind =]
theorem weylHeisenberg_apply (u v y x : ZMod p) :
    weylHeisenberg u v y x =
      if y = x + u then WeylHeisenberg.rootOfUnity (v * x) else 0 := by
  rw [weylHeisenberg_def, Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [quditShift_pow_apply, quditPhase_pow_apply]
  · intro z _ hz; simp [quditPhase_pow_apply, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- At `(0, 0)`, `Matrix.weylHeisenberg` equals the identity matrix on `ZMod p`. -/
@[simp, grind =]
theorem weylHeisenberg_zero_zero : weylHeisenberg (0 : ZMod p) 0 = 1 := by
  ext y x; simp [Matrix.one_apply]

/-- Specializing `weylHeisenberg` to `(1, 0)` recovers `quditShift`. -/
theorem weylHeisenberg_one_zero : weylHeisenberg (1 : ZMod p) 0 = quditShift p := by
  ext y x; simp

/-- Specializing `weylHeisenberg` to `(0, 1)` recovers `quditPhase`. -/
theorem weylHeisenberg_zero_one : weylHeisenberg (0 : ZMod p) 1 = quditPhase p := by
  ext y x; simp

/-- Conjugate transpose of a Weyl–Heisenberg matrix on `ZMod p` for nonzero `p`:
`(weylHeisenberg u v)ᴴ = rootOfUnity (u * v) • weylHeisenberg (-u) (-v)`. -/
theorem weylHeisenberg_conjTranspose (u v : ZMod p) :
    (weylHeisenberg u v)ᴴ =
      WeylHeisenberg.rootOfUnity (u * v) • weylHeisenberg (-u) (-v) := by
  ext y x
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, weylHeisenberg_apply, weylHeisenberg_apply,
    smul_eq_mul]
  split_ifs with h1 h2 h2
  · rw [WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add]
    congr 1; subst h2; ring
  · exact (h2 (by linear_combination -h1)).elim
  · exact (h1 (by linear_combination -h2)).elim
  · simp

/-- Product law for Weyl–Heisenberg operators on `ZMod p` for nonzero `p`. -/
theorem weylHeisenberg_mul (u v u' v' : ZMod p) :
    weylHeisenberg u v * weylHeisenberg u' v' =
      WeylHeisenberg.rootOfUnity (u' * v) • weylHeisenberg (u + u') (v + v') := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, weylHeisenberg_apply, smul_eq_mul,
    Finset.sum_eq_single (x + u')]
  · simp only [weylHeisenberg_apply, ↓reduceIte]
    split_ifs with h1 h2 h2
    · rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
      congr 1; ring
    · exact (h2 (by linear_combination h1)).elim
    · exact (h1 (by linear_combination h2)).elim
    · simp
  · intro z _ hz; simp [weylHeisenberg_apply, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Symplectic commutation law for Weyl–Heisenberg operators on `ZMod p` for nonzero `p`. -/
theorem weylHeisenberg_mul_comm (u v u' v' : ZMod p) :
    weylHeisenberg u v * weylHeisenberg u' v' =
      WeylHeisenberg.rootOfUnity (u' * v - u * v') •
        (weylHeisenberg u' v' * weylHeisenberg u v) := by
  rw [weylHeisenberg_mul, weylHeisenberg_mul, smul_smul, ← WeylHeisenberg.rootOfUnity_add,
    sub_add_cancel, add_comm u' u, add_comm v' v]

/-- Left unitary cancellation `(weylHeisenberg u v)ᴴ * weylHeisenberg u v = 1` on `ZMod p`. -/
@[simp]
theorem weylHeisenberg_conjTranspose_mul_self (u v : ZMod p) :
    (weylHeisenberg u v)ᴴ * weylHeisenberg u v = 1 := by
  rw [weylHeisenberg_conjTranspose, smul_mul_assoc, weylHeisenberg_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]; simp

/-- Right unitary cancellation `weylHeisenberg u v * (weylHeisenberg u v)ᴴ = 1` on `ZMod p`. -/
@[simp]
theorem weylHeisenberg_mul_conjTranspose_self (u v : ZMod p) :
    weylHeisenberg u v * (weylHeisenberg u v)ᴴ = 1 := by
  rw [weylHeisenberg_conjTranspose, mul_smul_comm, weylHeisenberg_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]; simp [mul_comm]

/-- Every Weyl–Heisenberg matrix on `ZMod p` is unitary for nonzero `p`. -/
theorem weylHeisenberg_mem_unitaryGroup (u v : ZMod p) :
    weylHeisenberg u v ∈ Matrix.unitaryGroup (ZMod p) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (weylHeisenberg_mul_conjTranspose_self u v)

/-- Matrix trace of `weylHeisenberg u v` on `ZMod p` for nonzero `p`. -/
theorem trace_weylHeisenberg (u v : ZMod p) :
    (weylHeisenberg u v).trace = if u = 0 ∧ v = 0 then (p : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; simp [Matrix.trace, ZMod.card p]
    · simp only [true_and, hv, ↓reduceIte, Matrix.trace, Matrix.diag_apply, weylHeisenberg_apply,
        add_zero]
      have hshift : WeylHeisenberg.rootOfUnity v *
          ∑ x : ZMod p, WeylHeisenberg.rootOfUnity (v * x) =
          ∑ x : ZMod p, WeylHeisenberg.rootOfUnity (v * x) := by
        calc WeylHeisenberg.rootOfUnity v * ∑ x : ZMod p, WeylHeisenberg.rootOfUnity (v * x)
            = ∑ x : ZMod p, WeylHeisenberg.rootOfUnity (v * (x + 1)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
          _ = ∑ y : ZMod p, WeylHeisenberg.rootOfUnity (v * y) :=
              Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
      have hsub : (WeylHeisenberg.rootOfUnity v - 1) *
          ∑ x : ZMod p, WeylHeisenberg.rootOfUnity (v * x) = 0 := by linear_combination hshift
      have hne : WeylHeisenberg.rootOfUnity v - 1 ≠ 0 :=
        sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff v).mp hv)
      exact (mul_eq_zero.mp hsub).resolve_left hne
  · simp [hu, Matrix.trace]

/-- Hilbert–Schmidt trace orthogonality of Weyl–Heisenberg operators on `ZMod p` for nonzero `p`. -/
theorem trace_conjTranspose_weylHeisenberg_mul (u v u' v' : ZMod p) :
    ((weylHeisenberg u v)ᴴ * weylHeisenberg u' v').trace =
      if u = u' ∧ v = v' then (p : ℂ) else 0 := by
  rw [weylHeisenberg_conjTranspose, smul_mul_assoc, weylHeisenberg_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, trace_smul, trace_weylHeisenberg]
  have hiff : (-u + u' = 0 ∧ -v + v' = 0) ↔ (u = u' ∧ v = v') :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1, by linear_combination -h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by subst h1; simp, by subst h2; simp⟩⟩
  by_cases h : u = u' ∧ v = v'
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [mt hiff.mp h, h]

private lemma linearIndependent_weylHeisenberg :
    LinearIndependent ℂ (fun uv : ZMod p × ZMod p ↦ weylHeisenberg uv.1 uv.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc uv
  have htr : ((weylHeisenberg uv.1 uv.2)ᴴ *
      ∑ xy : ZMod p × ZMod p, c xy • weylHeisenberg xy.1 xy.2).trace = 0 := by
    rw [hc, mul_zero, trace_zero]
  rw [Finset.mul_sum, trace_sum] at htr
  simp only [mul_smul_comm, trace_smul, trace_conjTranspose_weylHeisenberg_mul, smul_eq_mul] at htr
  rw [Finset.sum_eq_single uv] at htr
  · simp only [and_self, ↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne p))
  · intro xy _ hne
    have hnot : ¬(uv.1 = xy.1 ∧ uv.2 = xy.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

end WeylHeisenbergAlgebra

/-- On `ZMod 3`, `(weylHeisenberg 1 1)ᴴ` differs from the negated-exponent formula
`rootOfUnity (-(1 * 1)) • weylHeisenberg (-1) (-1)`. -/
theorem weylHeisenberg_conjTranspose_ne_neg_phase_three :
    (weylHeisenberg (1 : ZMod 3) 1)ᴴ ≠
      WeylHeisenberg.rootOfUnity (-((1 : ZMod 3) * 1)) • weylHeisenberg (-1) (-1) := by
  rw [weylHeisenberg_conjTranspose]
  intro h
  have h01 := congr_fun₂ h 0 1
  simp only [Matrix.smul_apply, weylHeisenberg_apply, show (0 : ZMod 3) = 1 + -1 by decide,
    ↓reduceIte, smul_eq_mul] at h01
  have hne : WeylHeisenberg.rootOfUnity (-1 * (1 : ZMod 3)) ≠ 0 := by
    rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _
  have heq : (1 : ZMod 3) * 1 = -((1 : ZMod 3) * 1) :=
    WeylHeisenberg.rootOfUnity_injective (mul_right_cancel₀ hne h01)
  revert heq; decide

/-- The Weyl–Heisenberg operator family `{W_{u, v}}` as a `ℂ`-basis of
`Matrix (ZMod p) (ZMod p) ℂ` for nonzero `p`. -/
noncomputable def weylHeisenbergBasis (p : ℕ) [NeZero p] :
    Module.Basis (ZMod p × ZMod p) ℂ (Matrix (ZMod p) (ZMod p) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_weylHeisenberg <| by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]

/-- Evaluation of `Matrix.weylHeisenbergBasis` at a phase-space pair `uv : ZMod p × ZMod p`. -/
@[simp, grind =]
theorem weylHeisenbergBasis_apply (p : ℕ) [NeZero p] (uv : ZMod p × ZMod p) :
    weylHeisenbergBasis p uv = weylHeisenberg uv.1 uv.2 := by
  simp [weylHeisenbergBasis]

end Matrix
