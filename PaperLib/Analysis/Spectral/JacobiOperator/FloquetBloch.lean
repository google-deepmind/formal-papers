module

public import PaperLib.Analysis.Spectral.JacobiOperator.SymplecticTransfer
public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Periodic Difference Equations and Discrete Floquet–Bloch Dispersion

This module develops the transfer-matrix monodromy and Floquet–Bloch spectral dispersion theory for
second-order unit-hopping nearest-neighbor difference equations
$$g(i + 1) + g(i - 1) + q(i) g(i) = 0 \qquad (i \in \mathbb{Z})$$
with real potential $q \colon \mathbb{Z} \to \mathbb{R}$ acting on real- or complex-valued lattice
sequences, bridged directly to the canonical formal Jacobi difference expression
`JacobiOperator.formalDiff` and one-step transfer matrix `JacobiOperator.transferStep`.

Passing to two-component state vectors $u(i) = (g(i - 1), g(i))^\top$ converts the scalar equation
into the first-order symplectic recurrence $u(i + 1) = -T(q(i)) u(i)$, conjugate via coordinate
reversal `Fin.rev` to `JacobiOperator.transferStep (fun _ ↦ 1) q 0 i`, whose $n$-step propagation
across $[m, m + n)$ is governed by $(-1)^n M_n(q, m) \in \mathrm{SL}(2, \mathbb{R})$. Using the
parity-reversal trace symmetry from `SymplecticTransfer`, the reverse-ordered monodromy matrix
$M_n(q, 1) = T(q(n)) \cdots T(q(1))$ has the same trace as the forward unit-cell transfer product
$\Pi_n(q) = T(q(1)) \cdots T(q(n))$. When $q$ is $n$-periodic, this yields:
1. the **Floquet–Bloch dispersion relation**
   $2 \cos(n k) = (-1)^n \mathrm{tr}(T(q(1)) \cdots T(q(n)))$ characterizing the existence of
   nonzero $k$-quasiperiodic Bloch modes $g(i + n) = e^{\mathrm{i} n k} g(i)$, together with the
   Brillouin-zone pass-band criterion $|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| \le 2$ on
   $[-\pi / n, \pi / n)$;
2. **absence of nonzero bounded solutions in hyperbolic stop bands**: whenever
   $|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| > 2$, every bounded real- or complex-valued solution on
   $\mathbb{Z}$ vanishes identically, whereas at the band edge $q \equiv -2$ bounded nonzero Bloch
   modes exist.

## Main declarations

- `IsUnitDiffSolution`, `IsComplexUnitDiffSolution`, `IsUnitDiffSolution.toComplex`,
  `IsComplexUnitDiffSolution.re`, `IsComplexUnitDiffSolution.im`,
  `isComplexUnitDiffSolution_iff_formalDiff_eq_zero`,
  `isComplexUnitDiffSolution_sub_iff_formalDiff_eq`: real and complex unit-hopping difference
  equations and canonical bridges to `JacobiOperator.formalDiff`.
- `unitStateVec`, `unitStateVec_comp_rev`, `isUnitDiffSolution_iff_symplecticTransfer`,
  `isComplexUnitDiffSolution_iff_symplecticTransfer`,
  `transferStep_one_zero_eq_submatrix_neg_symplecticTransfer`,
  `transferStep_one_eq_submatrix_neg_symplecticTransfer`, `unitStateVec_step_iff_transferStep`:
  two-component state vectors, symplectic transfer recurrence, and coordinate-swap bridge to
  `JacobiOperator.transferStep`.
- `unitMonodromy`, `det_unitMonodromy`, `unitMonodromySL`, `signedMonodromySL`,
  `unitStateVec_add_nat_of_isUnitDiffSolution`, `unitStateVec_add_nat_of_isComplexUnitDiffSolution`:
  $n$-step monodromy matrices in $\mathrm{SL}(2, \mathbb{R})$ and multi-step state propagation.
- `existsUnique_isUnitDiffSolution_unitStateVec_eq`,
  `existsUnique_isComplexUnitDiffSolution_unitStateVec_eq`, `eq_zero_iff_unitStateVec_eq_zero`,
  `IsComplexUnitDiffSolution.eq_zero_iff_unitStateVec_eq_zero`: bidirectional Cauchy existence and
  uniqueness on $\mathbb{Z}$.
- `unitForwardProd`, `unitMonodromy_one_eq_reverse_prod`,
  `trace_unitMonodromy_one_eq_unitForwardProd`, `unitMonodromy_add_period`,
  `trace_unitMonodromy_eq_unitForwardProd`, `unitStateVec_add_int_mul_of_isUnitDiffSolution`,
  `unitStateVec_add_int_mul_of_isComplexUnitDiffSolution`: forward unit-cell transfer product,
  reversal trace identity, and integer-period iteration.
- `IsBlochMode`, `exists_isBlochMode_iff_det_eq_zero`, `exists_isBlochMode_iff_dispersion`,
  `exists_brillouin_isBlochMode_iff_abs_trace_le_two`,
  `exists_real_isBlochMode_iff_abs_trace_le_two`: discrete Floquet–Bloch dispersion and
  Brillouin-zone spectral pass-band characterization.
- `eq_zero_of_isUnitDiffSolution_of_bdd_of_abs_trace_gt_two`,
  `eq_zero_of_isComplexUnitDiffSolution_of_bdd_of_abs_trace_gt_two`,
  `isBlochMode_const_neg_two_zero`: vanishing of bounded solutions in hyperbolic stop bands and
  band-edge sharpness witness.

## References

* Lucas Dunckley, Bryn Davies, *Hierarchical Band Gaps in Complex Periodic Systems*,
  arXiv:2401.06689 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace JacobiOperator

/-! ### 1. Difference Equations, Canonical Jacobi Bridges, and Unit-Cell Monodromy -/

/-- A real sequence $g \colon \mathbb{Z} \to \mathbb{R}$ solves the homogeneous unit-hopping
nearest-neighbor difference equation with potential $q \colon \mathbb{Z} \to \mathbb{R}$ if
$g(i + 1) + g(i - 1) + q(i) g(i) = 0$ for every $i \in \mathbb{Z}$. -/
def IsUnitDiffSolution (q : ℤ → ℝ) (g : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, g (i + 1) + g (i - 1) + q i * g i = 0

lemma isUnitDiffSolution_def (q g : ℤ → ℝ) :
    IsUnitDiffSolution q g = ∀ i : ℤ, g (i + 1) + g (i - 1) + q i * g i = 0 := by rfl

@[simp, grind =] lemma isUnitDiffSolution_iff (q g : ℤ → ℝ) :
    IsUnitDiffSolution q g ↔ ∀ i : ℤ, g (i + 1) + g (i - 1) + q i * g i = 0 := by rfl

/-- A complex sequence $g \colon \mathbb{Z} \to \mathbb{C}$ solves the homogeneous unit-hopping
nearest-neighbor difference equation with real potential $q \colon \mathbb{Z} \to \mathbb{R}$ if
$g(i + 1) + g(i - 1) + q(i) g(i) = 0$ for every $i \in \mathbb{Z}$. -/
def IsComplexUnitDiffSolution (q : ℤ → ℝ) (g : ℤ → ℂ) : Prop :=
  ∀ i : ℤ, g (i + 1) + g (i - 1) + (q i : ℂ) * g i = 0

lemma isComplexUnitDiffSolution_def (q : ℤ → ℝ) (g : ℤ → ℂ) :
    IsComplexUnitDiffSolution q g = ∀ i : ℤ, g (i + 1) + g (i - 1) + (q i : ℂ) * g i = 0 := by rfl

@[simp, grind =] lemma isComplexUnitDiffSolution_iff (q : ℤ → ℝ) (g : ℤ → ℂ) :
    IsComplexUnitDiffSolution q g ↔ ∀ i : ℤ, g (i + 1) + g (i - 1) + (q i : ℂ) * g i = 0 := by rfl

/-- Every real solution of `IsUnitDiffSolution q` lifts via $\mathbb{R} \hookrightarrow \mathbb{C}$
to a complex solution of `IsComplexUnitDiffSolution q`. -/
theorem IsUnitDiffSolution.toComplex {q g : ℤ → ℝ} (hg : IsUnitDiffSolution q g) :
    IsComplexUnitDiffSolution q (fun i ↦ (g i : ℂ)) := by
  rw [isComplexUnitDiffSolution_iff]; intro i; exact_mod_cast hg i

/-- Taking real parts of a complex solution `IsComplexUnitDiffSolution q g` yields a real solution
`IsUnitDiffSolution q (fun i ↦ (g i).re)`. -/
theorem IsComplexUnitDiffSolution.re {q : ℤ → ℝ} {g : ℤ → ℂ}
    (hg : IsComplexUnitDiffSolution q g) :
    IsUnitDiffSolution q (fun i ↦ (g i).re) := by
  rw [isUnitDiffSolution_iff]; intro i; simpa using congrArg Complex.re (hg i)

/-- Taking imaginary parts of a complex solution `IsComplexUnitDiffSolution q g` yields a real
solution `IsUnitDiffSolution q (fun i ↦ (g i).im)`. -/
theorem IsComplexUnitDiffSolution.im {q : ℤ → ℝ} {g : ℤ → ℂ}
    (hg : IsComplexUnitDiffSolution q g) :
    IsUnitDiffSolution q (fun i ↦ (g i).im) := by
  rw [isUnitDiffSolution_iff]; intro i; simpa using congrArg Complex.im (hg i)

/-- Canonical bridge to `formalDiff`: `IsComplexUnitDiffSolution q g` holds if and only if $g$ lies
in the kernel of the unit-hopping formal Jacobi operator `formalDiff (fun _ ↦ 1) q`. -/
theorem isComplexUnitDiffSolution_iff_formalDiff_eq_zero (q : ℤ → ℝ) (g : ℤ → ℂ) :
    IsComplexUnitDiffSolution q g ↔ formalDiff (fun _ ↦ 1) q g = 0 := by
  rw [isComplexUnitDiffSolution_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [formalDiff_apply, Complex.ofReal_one, one_mul, Pi.zero_apply]
  constructor <;> intro h <;> linear_combination h

/-- Shifted spectral eigenvalue bridge to `formalDiff`: `IsComplexUnitDiffSolution` for the shifted
potential $q(i) = V(i) - E$ is equivalent to the discrete Schrödinger eigenvalue equation
$(\tau_{\mathbf{1}, V} g)_i = E g_i$ for all $i \in \mathbb{Z}$. -/
theorem isComplexUnitDiffSolution_sub_iff_formalDiff_eq (V : ℤ → ℝ) (E : ℝ) (g : ℤ → ℂ) :
    IsComplexUnitDiffSolution (fun i ↦ V i - E) g ↔
      ∀ i : ℤ, formalDiff (fun _ ↦ 1) V g i = (E : ℂ) * g i := by
  rw [isComplexUnitDiffSolution_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [formalDiff_apply, Complex.ofReal_one, one_mul, Complex.ofReal_sub]
  constructor <;> intro h <;> linear_combination h

/-- Two-component adjacent-site state vector $u_g(i) = (g(i - 1), g(i))^\top$ associated to a
sequence $g \colon \mathbb{Z} \to R$ at lattice site $i \in \mathbb{Z}$. -/
def unitStateVec {R : Type*} (g : ℤ → R) (i : ℤ) : Fin 2 → R := ![g (i - 1), g i]

lemma unitStateVec_def {R : Type*} (g : ℤ → R) (i : ℤ) :
    unitStateVec g i = ![g (i - 1), g i] := by rfl

@[simp, grind =] lemma unitStateVec_apply_zero {R : Type*} (g : ℤ → R) (i : ℤ) :
    unitStateVec g i 0 = g (i - 1) := by rfl

@[simp, grind =] lemma unitStateVec_apply_one {R : Type*} (g : ℤ → R) (i : ℤ) :
    unitStateVec g i 1 = g i := by rfl

/-- Reversing coordinates via `Fin.rev` maps `unitStateVec g i = (g(i - 1), g(i))^\top` to the
descending Jacobi state vector $(g(i), g(i - 1))^\top$. -/
theorem unitStateVec_comp_rev {R : Type*} (g : ℤ → R) (i : ℤ) :
    unitStateVec g i ∘ Fin.rev = ![g i, g (i - 1)] := by
  ext j; fin_cases j <;> rfl

/-- Coordinate-reversal bridge between the unit-hopping Jacobi transfer matrix
`transferStep (fun _ ↦ 1) q 0 i` and `-Matrix.symplecticTransfer (q i)` (so
`transferStep (fun _ ↦ 1) (-q) 0 i` corresponds to `-Matrix.symplecticTransfer (-q i)`). -/
theorem transferStep_one_zero_eq_submatrix_neg_symplecticTransfer (q : ℤ → ℝ) (i : ℤ) :
    transferStep (fun _ ↦ 1) q 0 i =
      (-Matrix.symplecticTransfer (q i : ℂ)).submatrix Fin.rev Fin.rev := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

/-- Shifted spectral energy form of the coordinate-reversal transfer bridge:
`transferStep (fun _ ↦ 1) V E i` equals the `Fin.rev` conjugation of
`-Matrix.symplecticTransfer (V i - E)`. -/
theorem transferStep_one_eq_submatrix_neg_symplecticTransfer (V : ℤ → ℝ) (E : ℝ) (i : ℤ) :
    transferStep (fun _ ↦ 1) V (E : ℂ) i =
      (-Matrix.symplecticTransfer ((V i - E : ℝ) : ℂ)).submatrix Fin.rev Fin.rev := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [sub_eq_add_neg]

/-- Equivalence between the one-step recurrence for `unitStateVec` under
`-Matrix.symplecticTransfer (q i)` and the one-step recurrence under
`transferStep (fun _ ↦ 1) q 0 i` on swapped state vectors. -/
theorem unitStateVec_step_iff_transferStep (q : ℤ → ℝ) (g : ℤ → ℂ) (i : ℤ) :
    unitStateVec g (i + 1) = (-Matrix.symplecticTransfer (q i : ℂ)).mulVec (unitStateVec g i) ↔
      ![g (i + 1), g i] = (transferStep (fun _ ↦ 1) q 0 i).mulVec ![g i, g (i - 1)] := by
  rw [funext_iff, Fin.forall_fin_two, funext_iff, Fin.forall_fin_two]
  simp only [unitStateVec_apply_zero, add_sub_cancel_right, unitStateVec_apply_one, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.neg_apply, Matrix.symplecticTransfer_apply_zero_zero,
    Matrix.symplecticTransfer_apply_zero_one, Matrix.symplecticTransfer_apply_one_zero,
    Matrix.symplecticTransfer_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    transferStep_apply_zero_zero, transferStep_apply_zero_one, transferStep_apply_one_zero,
    transferStep_apply_one_one, Complex.ofReal_one, div_one, zero_sub, neg_zero, zero_mul, neg_neg,
    one_mul, zero_add, add_zero, true_and, and_true]
  constructor <;> intro h <;> linear_combination h

private lemma unitDiff_iff_symplecticTransfer_commRing {R : Type*} [CommRing R] (q g : ℤ → R) :
    (∀ i : ℤ, g (i + 1) + g (i - 1) + q i * g i = 0) ↔
      ∀ i : ℤ,
        unitStateVec g (i + 1) = (-Matrix.symplecticTransfer (q i)).mulVec (unitStateVec g i) := by
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff, Fin.forall_fin_two]
  simp only [unitStateVec_apply_zero, add_sub_cancel_right, unitStateVec_apply_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply,
    Matrix.symplecticTransfer_apply_zero_zero, Matrix.symplecticTransfer_apply_zero_one,
    Matrix.symplecticTransfer_apply_one_zero, Matrix.symplecticTransfer_apply_one_one,
    neg_zero, zero_mul, neg_neg, one_mul, zero_add, true_and]
  constructor <;> intro h <;> linear_combination h

/-- A real sequence $g$ solves $g(i + 1) + g(i - 1) + q(i) g(i) = 0$ on $\mathbb{Z}$ if and only if
its state vector satisfies the first-order recurrence $u_g(i + 1) = -T(q(i)) u_g(i)$ for all
$i \in \mathbb{Z}$. -/
theorem isUnitDiffSolution_iff_symplecticTransfer (q g : ℤ → ℝ) :
    IsUnitDiffSolution q g ↔
      ∀ i : ℤ,
        unitStateVec g (i + 1) = (-Matrix.symplecticTransfer (q i)).mulVec (unitStateVec g i) :=
  unitDiff_iff_symplecticTransfer_commRing q g

/-- A complex sequence $g$ solves $g(i + 1) + g(i - 1) + q(i) g(i) = 0$ on $\mathbb{Z}$ if and only
if its state vector satisfies $u_g(i + 1) = -T(q(i)) u_g(i)$ for all $i \in \mathbb{Z}$. -/
theorem isComplexUnitDiffSolution_iff_symplecticTransfer (q : ℤ → ℝ) (g : ℤ → ℂ) :
    IsComplexUnitDiffSolution q g ↔
      ∀ i : ℤ,
        unitStateVec g (i + 1) =
          (-Matrix.symplecticTransfer (q i : ℂ)).mulVec (unitStateVec g i) :=
  unitDiff_iff_symplecticTransfer_commRing (fun i ↦ (q i : ℂ)) g

/-- Reverse-ordered $n$-step monodromy matrix $M_n(q, m) = T(q(m + n - 1)) \cdots T(q(m))$ starting
at base site $m \in \mathbb{Z}$, with $M_0(q, m) = I_2$. -/
def unitMonodromy (q : ℤ → ℝ) (m : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => Matrix.symplecticTransfer (q (m + n)) * unitMonodromy q m n

lemma unitMonodromy_def (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    unitMonodromy q m n =
      Nat.rec 1 (fun k acc ↦ Matrix.symplecticTransfer (q (m + k)) * acc) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [unitMonodromy, ih]

@[simp, grind =] lemma unitMonodromy_zero (q : ℤ → ℝ) (m : ℤ) :
    unitMonodromy q m 0 = 1 := by rfl

@[simp, grind =] lemma unitMonodromy_succ (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    unitMonodromy q m (n + 1) = Matrix.symplecticTransfer (q (m + n)) * unitMonodromy q m n := by
  rfl

/-- Single-step monodromy identity $M_1(q, m) = T(q(m))$. -/
@[grind =] theorem unitMonodromy_one (q : ℤ → ℝ) (m : ℤ) :
    unitMonodromy q m 1 = Matrix.symplecticTransfer (q m) := by simp

/-- Every $n$-step monodromy matrix $M_n(q, m)$ has determinant $1$. -/
@[simp, grind =] theorem det_unitMonodromy (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    (unitMonodromy q m n).det = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [unitMonodromy_succ, Matrix.det_mul, Matrix.det_symplecticTransfer, one_mul, ih]

/-- Bundled $n$-step monodromy matrix $M_n(q, m) \in \mathrm{SL}(2, \mathbb{R})$. -/
def unitMonodromySL (q : ℤ → ℝ) (m : ℤ) (n : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨unitMonodromy q m n, det_unitMonodromy q m n⟩

lemma unitMonodromySL_def (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    unitMonodromySL q m n = ⟨unitMonodromy q m n, det_unitMonodromy q m n⟩ := by rfl

@[simp, grind =] lemma coe_unitMonodromySL (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    ((unitMonodromySL q m n : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      unitMonodromy q m n := by rfl

/-- The signed $n$-step monodromy matrix $(-1)^n M_n(q, m)$ has determinant $1$. -/
theorem det_neg_one_pow_smul_unitMonodromy (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    ((-1 : ℝ) ^ n • unitMonodromy q m n).det = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin, det_unitMonodromy, mul_one, ← pow_mul, mul_comm, pow_mul]
  simp

/-- Bundled signed $n$-step monodromy matrix $(-1)^n M_n(q, m) \in \mathrm{SL}(2, \mathbb{R})$
governing $n$-step state propagation $u(m + n) = (-1)^n M_n(q, m) u(m)$. -/
def signedMonodromySL (q : ℤ → ℝ) (m : ℤ) (n : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨(-1 : ℝ) ^ n • unitMonodromy q m n, det_neg_one_pow_smul_unitMonodromy q m n⟩

lemma signedMonodromySL_def (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    signedMonodromySL q m n =
      ⟨(-1 : ℝ) ^ n • unitMonodromy q m n, det_neg_one_pow_smul_unitMonodromy q m n⟩ := by rfl

@[simp, grind =] lemma coe_signedMonodromySL (q : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    ((signedMonodromySL q m n : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 : ℝ) ^ n • unitMonodromy q m n := by rfl

/-- Multi-step state propagation for real solutions: for every $m \in \mathbb{Z}$ and
$n \in \mathbb{N}$, $u_g(m + n) = (-1)^n M_n(q, m) u_g(m)$. -/
theorem unitStateVec_add_nat_of_isUnitDiffSolution {q g : ℤ → ℝ} (hg : IsUnitDiffSolution q g)
    (m : ℤ) (n : ℕ) :
    unitStateVec g (m + n) = ((-1 : ℝ) ^ n • unitMonodromy q m n).mulVec (unitStateVec g m) := by
  have hstep := (isUnitDiffSolution_iff_symplecticTransfer q g).mp hg
  induction n with
  | zero => simp
  | succ k ih =>
    have hidx : m + ((k + 1 : ℕ) : ℤ) = (m + (k : ℤ)) + 1 := by push_cast; ring
    rw [hidx, hstep (m + k), ih, Matrix.mulVec_mulVec, unitMonodromy_succ, Matrix.neg_mul,
      Matrix.mul_smul, pow_succ, mul_neg_one, neg_smul]

/-- Multi-step state propagation for complex solutions: for every $m \in \mathbb{Z}$ and
$n \in \mathbb{N}$, $u_g(m + n) = (-1)^n M_n(q, m) u_g(m)$. -/
theorem unitStateVec_add_nat_of_isComplexUnitDiffSolution {q : ℤ → ℝ} {g : ℤ → ℂ}
    (hg : IsComplexUnitDiffSolution q g) (m : ℤ) (n : ℕ) :
    unitStateVec g (m + n) =
      ((-1 : ℂ) ^ n • (unitMonodromy q m n).map Complex.ofRealHom).mulVec (unitStateVec g m) := by
  have hre := unitStateVec_add_nat_of_isUnitDiffSolution hg.re m n
  have him := unitStateVec_add_nat_of_isUnitDiffSolution hg.im m n
  have hmat : (-1 : ℂ) ^ n • (unitMonodromy q m n).map Complex.ofRealHom =
      ((-1 : ℝ) ^ n • unitMonodromy q m n).map Complex.ofRealHom := by ext i j; simp
  rw [hmat]
  generalize (-1 : ℝ) ^ n • unitMonodromy q m n = S at hre him ⊢
  ext j; fin_cases j <;> apply Complex.ext
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hre 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun him 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hre 1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun him 1

/-! ### 2. Bidirectional Cauchy Existence and Uniqueness on $\mathbb{Z}$ -/

private lemma int_induction_from (m : ℤ) {P : ℤ → Prop} (hm : P m)
    (hsucc : ∀ i : ℤ, P i → P (i + 1)) (hpred : ∀ i : ℤ, P (i + 1) → P i) :
    ∀ i : ℤ, P i := by
  intro i
  have hshift : ∀ d : ℤ, P (m + d) := fun d ↦ by
    induction d using Int.induction_on with
    | zero => simpa using hm
    | succ k ih => rw [(by ring : m + ((k : ℤ) + 1) = (m + (k : ℤ)) + 1)]; exact hsucc _ ih
    | pred k ih => apply hpred; rwa [(by ring : (m + (-(k : ℤ) - 1)) + 1 = m + -(k : ℤ))]
  simpa using hshift (i - m)

section CauchyRing

variable {R : Type*} [CommRing R]

private def invNegSymplecticTransfer (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-t, -1], ![1, 0]]

private lemma neg_symplecticTransfer_mul_inv (t : R) :
    (-Matrix.symplecticTransfer t) * invNegSymplecticTransfer t = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [invNegSymplecticTransfer, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_mul_neg_symplecticTransfer (t : R) :
    invNegSymplecticTransfer t * (-Matrix.symplecticTransfer t) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [invNegSymplecticTransfer, Matrix.mul_apply, Fin.sum_univ_two]

private def forwardState (q : ℤ → R) (m : ℤ) (v : Fin 2 → R) : ℕ → Fin 2 → R
  | 0 => v
  | k + 1 => (-Matrix.symplecticTransfer (q (m + k))).mulVec (forwardState q m v k)

private def backwardState (q : ℤ → R) (m : ℤ) (v : Fin 2 → R) : ℕ → Fin 2 → R
  | 0 => v
  | k + 1 => (invNegSymplecticTransfer (q (m - 1 - k))).mulVec (backwardState q m v k)

private def globalState (q : ℤ → R) (m : ℤ) (v : Fin 2 → R) (i : ℤ) : Fin 2 → R :=
  if 0 ≤ i - m then forwardState q m v (i - m).toNat else backwardState q m v (m - i).toNat

private lemma globalState_at_add_nat (q : ℤ → R) (m : ℤ) (v : Fin 2 → R) (k : ℕ) :
    globalState q m v (m + k) = forwardState q m v k := by
  simp [globalState, (by ring : m + (k : ℤ) - m = (k : ℤ))]

private lemma globalState_at_sub_nat (q : ℤ → R) (m : ℤ) (v : Fin 2 → R) (k : ℕ) :
    globalState q m v (m - k) = backwardState q m v k := by
  cases k with
  | zero => simpa [forwardState, backwardState] using globalState_at_add_nat q m v 0
  | succ n =>
    dsimp only [globalState]
    split_ifs with hpos
    · omega
    · rw [(by ring : m - (m - ((n + 1 : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ)), Int.toNat_natCast]

private lemma globalState_step (q : ℤ → R) (m : ℤ) (v : Fin 2 → R) (i : ℤ) :
    globalState q m v (i + 1) =
      (-Matrix.symplecticTransfer (q i)).mulVec (globalState q m v i) := by
  by_cases hmi : m ≤ i
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmi)
    have hi : i = m + (k : ℤ) := by omega
    have hi1 : i + 1 = m + ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hi1, hi, globalState_at_add_nat, globalState_at_add_nat, forwardState]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1 - i)
    have hi : i = m - ((k + 1 : ℕ) : ℤ) := by omega
    have hi1 : i + 1 = m - (k : ℤ) := by omega
    rw [hi1, globalState_at_sub_nat, hi, globalState_at_sub_nat, backwardState,
      (by omega : m - 1 - (k : ℤ) = i), ← hi, Matrix.mulVec_mulVec,
      neg_symplecticTransfer_mul_inv, Matrix.one_mulVec]

private lemma existsUnique_unitDiff_ring (q : ℤ → R) (m : ℤ) (v : Fin 2 → R) :
    ∃! g : ℤ → R,
      (∀ i : ℤ, g (i + 1) + g (i - 1) + q i * g i = 0) ∧ unitStateVec g m = v := by
  let g : ℤ → R := fun i ↦ globalState q m v i 1
  have hu_eq : ∀ i : ℤ, unitStateVec g i = globalState q m v i := fun i ↦ by
    ext j; fin_cases j
    · simpa [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (congrFun (globalState_step q m v (i - 1)) 0).symm
    · rfl
  have hm_eq : globalState q m v m = v := by
    simpa [forwardState] using globalState_at_add_nat q m v 0
  refine ⟨g, ⟨?_, by rw [hu_eq m, hm_eq]⟩, ?_⟩
  · rw [unitDiff_iff_symplecticTransfer_commRing]
    intro i; rw [hu_eq (i + 1), hu_eq i]; exact globalState_step q m v i
  · rintro g' ⟨hg', hgm'⟩
    have hstep_g := fun i ↦ (hu_eq (i + 1)).trans ((globalState_step q m v i).trans
      (congrArg _ (hu_eq i).symm))
    have hstep_g' := (unitDiff_iff_symplecticTransfer_commRing q g').mp hg'
    have hall : ∀ i : ℤ, unitStateVec g' i = unitStateVec g i := by
      refine int_induction_from m (by rw [hgm', hu_eq m, hm_eq])
        (fun i ih ↦ by rw [hstep_g' i, hstep_g i, ih]) fun i ih ↦ ?_
      have hmul : (-Matrix.symplecticTransfer (q i)).mulVec (unitStateVec g' i) =
          (-Matrix.symplecticTransfer (q i)).mulVec (unitStateVec g i) := by
        rwa [← hstep_g' i, ← hstep_g i]
      have hinv := congrArg (invNegSymplecticTransfer (q i)).mulVec hmul
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, inv_mul_neg_symplecticTransfer,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    ext i; exact congrFun (hall i) 1

private lemma eq_zero_iff_unitStateVec_eq_zero_ring {q g : ℤ → R}
    (hg : ∀ i : ℤ, g (i + 1) + g (i - 1) + q i * g i = 0) (m : ℤ) :
    (∀ i : ℤ, g i = 0) ↔ unitStateVec g m = 0 := by
  constructor
  · intro h0; ext j; fin_cases j <;> simp [h0]
  · intro hm i
    have hm0 : unitStateVec (0 : ℤ → R) m = 0 := by ext j; fin_cases j <;> rfl
    exact congrFun ((existsUnique_unitDiff_ring q m 0).unique ⟨hg, hm⟩ ⟨by simp, hm0⟩) i

end CauchyRing

/-- Global Cauchy existence and uniqueness on $\mathbb{Z}$ for real solutions: every prescribed
initial state $v \in \mathbb{R}^2$ at site $m \in \mathbb{Z}$ extends to a unique solution
$g \colon \mathbb{Z} \to \mathbb{R}$ of `IsUnitDiffSolution q g` with `unitStateVec g m = v`. -/
theorem existsUnique_isUnitDiffSolution_unitStateVec_eq (q : ℤ → ℝ) (m : ℤ) (v : Fin 2 → ℝ) :
    ∃! g : ℤ → ℝ, IsUnitDiffSolution q g ∧ unitStateVec g m = v :=
  existsUnique_unitDiff_ring q m v

/-- Global Cauchy existence on $\mathbb{Z}$ for real solutions with initial state $v$ at site
$m \in \mathbb{Z}$. -/
theorem exists_isUnitDiffSolution_unitStateVec_eq (q : ℤ → ℝ) (m : ℤ) (v : Fin 2 → ℝ) :
    ∃ g : ℤ → ℝ, IsUnitDiffSolution q g ∧ unitStateVec g m = v :=
  (existsUnique_isUnitDiffSolution_unitStateVec_eq q m v).exists

/-- Cauchy uniqueness for real solutions: two solutions of `IsUnitDiffSolution q` with equal state
vectors at a single site $m \in \mathbb{Z}$ are equal everywhere on $\mathbb{Z}$. -/
theorem eq_of_isUnitDiffSolution_of_unitStateVec_eq {q g₁ g₂ : ℤ → ℝ}
    (hg₁ : IsUnitDiffSolution q g₁) (hg₂ : IsUnitDiffSolution q g₂) {m : ℤ}
    (hm : unitStateVec g₁ m = unitStateVec g₂ m) :
    g₁ = g₂ :=
  (existsUnique_isUnitDiffSolution_unitStateVec_eq q m (unitStateVec g₂ m)).unique
    ⟨hg₁, hm⟩ ⟨hg₂, rfl⟩

/-- A real solution $g$ of `IsUnitDiffSolution q` vanishes identically on $\mathbb{Z}$ if and only
if its state vector at site $m \in \mathbb{Z}$ vanishes. -/
theorem eq_zero_iff_unitStateVec_eq_zero {q g : ℤ → ℝ} (hg : IsUnitDiffSolution q g) (m : ℤ) :
    (∀ i : ℤ, g i = 0) ↔ unitStateVec g m = 0 :=
  eq_zero_iff_unitStateVec_eq_zero_ring hg m

/-- A real solution $g$ of `IsUnitDiffSolution q` is nonzero somewhere on $\mathbb{Z}$ if and only
if its state vector at site $m \in \mathbb{Z}$ is nonzero. -/
theorem exists_ne_zero_iff_unitStateVec_ne_zero {q g : ℤ → ℝ} (hg : IsUnitDiffSolution q g)
    (m : ℤ) :
    (∃ i : ℤ, g i ≠ 0) ↔ unitStateVec g m ≠ 0 := by
  simpa [not_forall] using (eq_zero_iff_unitStateVec_eq_zero hg m).not

/-- Global Cauchy existence and uniqueness on $\mathbb{Z}$ for complex solutions: every prescribed
initial state $v \in \mathbb{C}^2$ at site $m \in \mathbb{Z}$ extends to a unique solution
$g \colon \mathbb{Z} \to \mathbb{C}$ of `IsComplexUnitDiffSolution q g` with
`unitStateVec g m = v`. -/
theorem existsUnique_isComplexUnitDiffSolution_unitStateVec_eq (q : ℤ → ℝ) (m : ℤ)
    (v : Fin 2 → ℂ) :
    ∃! g : ℤ → ℂ, IsComplexUnitDiffSolution q g ∧ unitStateVec g m = v :=
  existsUnique_unitDiff_ring (fun i ↦ (q i : ℂ)) m v

/-- Global Cauchy existence on $\mathbb{Z}$ for complex solutions with initial state $v$ at site
$m \in \mathbb{Z}$. -/
theorem exists_isComplexUnitDiffSolution_unitStateVec_eq (q : ℤ → ℝ) (m : ℤ) (v : Fin 2 → ℂ) :
    ∃ g : ℤ → ℂ, IsComplexUnitDiffSolution q g ∧ unitStateVec g m = v :=
  (existsUnique_isComplexUnitDiffSolution_unitStateVec_eq q m v).exists

/-- Cauchy uniqueness for complex solutions: two solutions of `IsComplexUnitDiffSolution q` with
equal state vectors at a single site $m \in \mathbb{Z}$ are equal everywhere on $\mathbb{Z}$. -/
theorem eq_of_isComplexUnitDiffSolution_of_unitStateVec_eq {q : ℤ → ℝ} {g₁ g₂ : ℤ → ℂ}
    (hg₁ : IsComplexUnitDiffSolution q g₁) (hg₂ : IsComplexUnitDiffSolution q g₂) {m : ℤ}
    (hm : unitStateVec g₁ m = unitStateVec g₂ m) :
    g₁ = g₂ :=
  (existsUnique_isComplexUnitDiffSolution_unitStateVec_eq q m (unitStateVec g₂ m)).unique
    ⟨hg₁, hm⟩ ⟨hg₂, rfl⟩

/-- A complex solution $g$ of `IsComplexUnitDiffSolution q` vanishes identically on $\mathbb{Z}$ if
and only if its state vector at site $m \in \mathbb{Z}$ vanishes. -/
theorem IsComplexUnitDiffSolution.eq_zero_iff_unitStateVec_eq_zero {q : ℤ → ℝ} {g : ℤ → ℂ}
    (hg : IsComplexUnitDiffSolution q g) (m : ℤ) :
    (∀ i : ℤ, g i = 0) ↔ unitStateVec g m = 0 :=
  eq_zero_iff_unitStateVec_eq_zero_ring hg m

/-- A complex solution $g$ of `IsComplexUnitDiffSolution q` is nonzero somewhere on $\mathbb{Z}$ if
and only if its state vector at site $m \in \mathbb{Z}$ is nonzero. -/
theorem IsComplexUnitDiffSolution.exists_ne_zero_iff_unitStateVec_ne_zero {q : ℤ → ℝ} {g : ℤ → ℂ}
    (hg : IsComplexUnitDiffSolution q g) (m : ℤ) :
    (∃ i : ℤ, g i ≠ 0) ↔ unitStateVec g m ≠ 0 := by
  simpa [not_forall] using (hg.eq_zero_iff_unitStateVec_eq_zero m).not

/-! ### 3. Forward Unit-Cell Product, Trace Identity, and Periodic Iteration -/

/-- Forward-ordered $n$-site unit-cell transfer product $\Pi_n(q) = T(q(1)) \cdots T(q(n))$ over the
fundamental cell $\{1, \dots, n\}$. -/
def unitForwardProd (q : ℤ → ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.symplecticTransferProd (fun j : Fin n ↦ q ((j : ℕ) + 1))

lemma unitForwardProd_def (q : ℤ → ℝ) (n : ℕ) :
    unitForwardProd q n = Matrix.symplecticTransferProd (fun j : Fin n ↦ q ((j : ℕ) + 1)) := by rfl

@[simp, grind =] lemma unitForwardProd_zero (q : ℤ → ℝ) :
    unitForwardProd q 0 = 1 := by
  rw [unitForwardProd_def, Matrix.symplecticTransferProd_zero]

/-- Every forward unit-cell transfer product `unitForwardProd q n` has determinant $1$. -/
@[simp, grind =] theorem det_unitForwardProd (q : ℤ → ℝ) (n : ℕ) :
    (unitForwardProd q n).det = 1 := by
  rw [unitForwardProd_def, Matrix.det_symplecticTransferProd]

/-- The $n$-step monodromy matrix $M_n(q, 1) = T(q(n)) \cdots T(q(1))$ equals the product of
`Matrix.symplecticTransfer` along the reversed unit-cell parameter list $[q(1), \dots, q(n)]$. -/
theorem unitMonodromy_one_eq_reverse_prod (q : ℤ → ℝ) (n : ℕ) :
    unitMonodromy q 1 n =
      (((List.ofFn (fun j : Fin n ↦ q ((j : ℕ) + 1))).reverse).map
        Matrix.symplecticTransfer).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [unitMonodromy_succ, ih, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons, Fin.val_last,
      add_comm (1 : ℤ) (k : ℤ)]
    rfl

/-- **Unit-cell monodromy trace identity**: the reverse-ordered monodromy matrix $M_n(q, 1)$ and the
forward-ordered transfer product $T(q(1)) \cdots T(q(n))$ have identical traces. -/
theorem trace_unitMonodromy_one_eq_unitForwardProd (q : ℤ → ℝ) (n : ℕ) :
    (unitMonodromy q 1 n).trace = (unitForwardProd q n).trace := by
  rw [unitMonodromy_one_eq_reverse_prod, Matrix.trace_list_reverse_symplecticTransfer,
    unitForwardProd_def, Matrix.symplecticTransferProd_def, List.map_ofFn]
  rfl

private lemma unitMonodromy_add_period_aux {q : ℤ → ℝ} {n : ℕ} (hq : Function.Periodic q (n : ℤ))
    (m : ℤ) (k : ℕ) :
    unitMonodromy q (m + n) k = unitMonodromy q m k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hqj : q (m + (n : ℤ) + (j : ℤ)) = q (m + (j : ℤ)) := by
      simpa [add_right_comm m (n : ℤ) (j : ℤ)] using hq (m + j)
    rw [unitMonodromy_succ, unitMonodromy_succ, hqj, ih]

/-- Periodicity of the monodromy matrix: if $q$ is $n$-periodic, then
$M_n(q, m + n) = M_n(q, m)$ for every $m \in \mathbb{Z}$. -/
theorem unitMonodromy_add_period {q : ℤ → ℝ} {n : ℕ} (hq : Function.Periodic q (n : ℤ)) (m : ℤ) :
    unitMonodromy q (m + n) n = unitMonodromy q m n :=
  unitMonodromy_add_period_aux hq m n

private lemma unitMonodromy_add_int_mul_period {q : ℤ → ℝ} {n : ℕ}
    (hq : Function.Periodic q (n : ℤ)) (m : ℤ) :
    ∀ r : ℤ, unitMonodromy q (m + r * (n : ℤ)) n = unitMonodromy q m n := by
  refine int_induction_from 0 (by simp) ?_ ?_
  · intro r ih
    rw [(by ring : m + (r + 1) * (n : ℤ) = (m + r * (n : ℤ)) + (n : ℤ)),
      unitMonodromy_add_period hq, ih]
  · intro r ih
    rw [← unitMonodromy_add_period hq (m + r * n),
      (by ring : (m + r * (n : ℤ)) + (n : ℤ) = m + (r + 1) * (n : ℤ)), ih]

private lemma unitMonodromy_succ_right (q : ℤ → ℝ) (m : ℤ) (k : ℕ) :
    unitMonodromy q m (k + 1) =
      unitMonodromy q (m + 1) k * Matrix.symplecticTransfer (q m) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [unitMonodromy_succ, (by push_cast; ring : m + ((j + 1 : ℕ) : ℤ) = (m + 1) + (j : ℤ)), ih,
      ← Matrix.mul_assoc, ← unitMonodromy_succ]

/-- Base-site shift invariance of the monodromy trace: if $q$ is $n$-periodic, then
$\mathrm{tr}(M_n(q, m)) = \mathrm{tr}(T(q(1)) \cdots T(q(n)))$ for every base site
$m \in \mathbb{Z}$. -/
theorem trace_unitMonodromy_eq_unitForwardProd {q : ℤ → ℝ} {n : ℕ}
    (hq : Function.Periodic q (n : ℤ)) (m : ℤ) :
    (unitMonodromy q m n).trace = (unitForwardProd q n).trace := by
  have hstep : ∀ i : ℤ, (unitMonodromy q (i + 1) n).trace = (unitMonodromy q i n).trace := by
    intro i; cases n with
    | zero => rfl
    | succ k =>
      have hqi : q ((i + 1) + (k : ℤ)) = q i := by
        rw [(by push_cast; ring : (i + 1) + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ))]; exact hq i
      rw [unitMonodromy_succ, hqi, Matrix.trace_mul_comm, ← unitMonodromy_succ_right]
  exact int_induction_from 1
    (P := fun k ↦ (unitMonodromy q k n).trace = (unitForwardProd q n).trace)
    (trace_unitMonodromy_one_eq_unitForwardProd q n) (fun i ih ↦ (hstep i).trans ih)
    (fun i ih ↦ (hstep i).symm.trans ih) m

/-- Integer-period state iteration for real solutions: when $q$ is $n$-periodic and $g$ solves
`IsUnitDiffSolution q g`, $u_g(m + r n) = ((-1)^n M_n(q, m))^r u_g(m)$ for all
$m, r \in \mathbb{Z}$. -/
theorem unitStateVec_add_int_mul_of_isUnitDiffSolution {q : ℤ → ℝ} {n : ℕ}
    (hq : Function.Periodic q (n : ℤ)) {g : ℤ → ℝ} (hg : IsUnitDiffSolution q g) (m r : ℤ) :
    unitStateVec g (m + r * (n : ℤ)) =
      ((signedMonodromySL q m n ^ r : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).mulVec (unitStateVec g m) := by
  let F := signedMonodromySL q m n
  have hstep_cell : ∀ s : ℤ,
      unitStateVec g (m + (s + 1) * (n : ℤ)) =
        (F : Matrix (Fin 2) (Fin 2) ℝ).mulVec (unitStateVec g (m + s * (n : ℤ))) := fun s ↦ by
    rw [(by ring : m + (s + 1) * (n : ℤ) = (m + s * (n : ℤ)) + (n : ℤ)),
      unitStateVec_add_nat_of_isUnitDiffSolution hg (m + s * n) n,
      unitMonodromy_add_int_mul_period hq m s]
    rfl
  refine int_induction_from 0
    (P := fun s ↦ unitStateVec g (m + s * (n : ℤ)) =
      ((F ^ s : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).mulVec (unitStateVec g m))
    (by simp) ?_ ?_ r
  · intro s ih
    rw [hstep_cell s, ih, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      ← (by rw [add_comm s 1, zpow_one_add] : F ^ (s + 1) = F * F ^ s)]
  · intro s ih
    have hinv := congrArg (((F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).mulVec) ((hstep_cell s).symm.trans ih)
    have hzpow : F⁻¹ * F ^ (s + 1) = F ^ s := by
      rw [add_comm s 1, zpow_one_add, inv_mul_cancel_left]
    simpa only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, hzpow] using hinv

/-- Integer-period state iteration for complex solutions: when $q$ is $n$-periodic and $g$ solves
`IsComplexUnitDiffSolution q g`, $u_g(m + r n) = ((-1)^n M_n(q, m))^r u_g(m)$ for all
$m, r \in \mathbb{Z}$. -/
theorem unitStateVec_add_int_mul_of_isComplexUnitDiffSolution {q : ℤ → ℝ} {n : ℕ}
    (hq : Function.Periodic q (n : ℤ)) {g : ℤ → ℂ} (hg : IsComplexUnitDiffSolution q g)
    (m r : ℤ) :
    unitStateVec g (m + r * (n : ℤ)) =
      (((signedMonodromySL q m n ^ r : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom).mulVec (unitStateVec g m) := by
  have hre := unitStateVec_add_int_mul_of_isUnitDiffSolution hq hg.re m r
  have him := unitStateVec_add_int_mul_of_isUnitDiffSolution hq hg.im m r
  ext j; fin_cases j <;> apply Complex.ext
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hre 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun him 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hre 1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun him 1

/-! ### 4. Discrete Floquet–Bloch Dispersion Theorem -/

/-- A sequence $g \colon \mathbb{Z} \to \mathbb{C}$ is a *Floquet–Bloch mode* for potential $q$,
period $n$, and real quasimomentum $k \in \mathbb{R}$ if $g$ is a nonzero complex solution of
$g(i + 1) + g(i - 1) + q(i) g(i) = 0$ satisfying the $k$-quasiperiodicity condition
$g(i + n) = e^{\mathrm{i} n k} g(i)$ for every $i \in \mathbb{Z}$. -/
def IsBlochMode (q : ℤ → ℝ) (n : ℕ) (k : ℝ) (g : ℤ → ℂ) : Prop :=
  IsComplexUnitDiffSolution q g ∧ (∃ i : ℤ, g i ≠ 0) ∧
    ∀ i : ℤ, g (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * g i

lemma isBlochMode_def (q : ℤ → ℝ) (n : ℕ) (k : ℝ) (g : ℤ → ℂ) :
    IsBlochMode q n k g =
      (IsComplexUnitDiffSolution q g ∧ (∃ i : ℤ, g i ≠ 0) ∧
        ∀ i : ℤ, g (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * g i) := by rfl

@[simp, grind =] lemma isBlochMode_iff (q : ℤ → ℝ) (n : ℕ) (k : ℝ) (g : ℤ → ℂ) :
    IsBlochMode q n k g ↔
      IsComplexUnitDiffSolution q g ∧ (∃ i : ℤ, g i ≠ 0) ∧
        ∀ i : ℤ, g (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * g i := by rfl

private lemma det_eq_zero_iff_exists_ne_zero_mulVec {F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) F) :
    A.det = 0 ↔ ∃ v : Fin 2 → F, v ≠ 0 ∧ A.mulVec v = 0 := by
  constructor
  · intro hdet
    rw [Matrix.det_fin_two] at hdet
    by_cases h0 : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0
    · refine ⟨![-A 0 1, A 0 0], fun hv ↦ h0.elim (· (congrFun hv 1))
        (· (neg_eq_zero.mp (congrFun hv 0))), ?_⟩
      rw [funext_iff, Fin.forall_fin_two]
      refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring, ?_⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      by_cases h00 : A 0 0 = 0
      · have h01 : A 0 1 ≠ 0 := h0.resolve_left (not_not.mpr h00)
        have h10 : A 1 0 = 0 := (mul_eq_zero.mp (by linear_combination -hdet + A 1 1 * h00 :
          A 0 1 * A 1 0 = 0)).resolve_left h01
        simp [h00, h10]
      · apply mul_left_cancel₀ h00; rw [mul_zero]; linear_combination A 0 0 * hdet
    · push Not at h0; rcases h0 with ⟨h00, h01⟩
      by_cases h1 : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0
      · refine ⟨![-A 1 1, A 1 0], fun hv ↦ h1.elim (· (congrFun hv 1))
          (· (neg_eq_zero.mp (congrFun hv 0))), ?_⟩
        rw [funext_iff, Fin.forall_fin_two]
        exact ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01],
          by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
      · push Not at h1; rcases h1 with ⟨h10, h11⟩
        refine ⟨![1, 0], fun hv ↦ one_ne_zero (congrFun hv 0), ?_⟩
        rw [funext_iff, Fin.forall_fin_two]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]
  · rintro ⟨v, hv, hAv⟩
    have hadj : A.det • v = 0 := by
      calc A.det • v = (A.det • (1 : Matrix (Fin 2) (Fin 2) F)).mulVec v := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (A.adjugate * A).mulVec v := by rw [Matrix.adjugate_mul]
        _ = A.adjugate.mulVec (A.mulVec v) := (Matrix.mulVec_mulVec v A.adjugate A).symm
        _ = 0 := by rw [hAv, Matrix.mulVec_zero]
    exact (smul_eq_zero.mp hadj).resolve_right hv

/-- **Characteristic determinant criterion for Floquet–Bloch modes**: for an $n$-periodic real
potential $q \colon \mathbb{Z} \to \mathbb{R}$, a Bloch mode at quasimomentum $k \in \mathbb{R}$
exists if and only if $\det((-1)^n M_n(q, 1) - e^{\mathrm{i} n k} I_2) = 0$. -/
theorem exists_isBlochMode_iff_det_eq_zero {n : ℕ} {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (k : ℝ) :
    (∃ g : ℤ → ℂ, IsBlochMode q n k g) ↔
      (((-1 : ℂ) ^ n • (unitMonodromy q 1 n).map Complex.ofRealHom) -
        Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) • 1).det = 0 := by
  let lam : ℂ := Complex.exp (Complex.I * (n : ℂ) * (k : ℂ))
  let Fc : Matrix (Fin 2) (Fin 2) ℂ := (-1 : ℂ) ^ n • (unitMonodromy q 1 n).map Complex.ofRealHom
  rw [det_eq_zero_iff_exists_ne_zero_mulVec]
  constructor
  · rintro ⟨g, hg, hne, hqp⟩
    refine ⟨unitStateVec g 1, (hg.exists_ne_zero_iff_unitStateVec_ne_zero 1).mp hne, ?_⟩
    have hlam : unitStateVec g (1 + n) = lam • unitStateVec g 1 := by
      ext j; fin_cases j <;> [simpa [lam] using hqp 0; simpa [lam] using hqp 1]
    rw [Matrix.sub_mulVec, ← unitStateVec_add_nat_of_isComplexUnitDiffSolution hg 1 n, hlam,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  · rintro ⟨v, hv, hker⟩
    obtain ⟨g, hg, hgv⟩ := exists_isComplexUnitDiffSolution_unitStateVec_eq q 1 v
    refine ⟨g, hg, (hg.exists_ne_zero_iff_unitStateVec_ne_zero 1).mpr (hgv.symm ▸ hv), ?_⟩
    have hFv : Fc.mulVec v = lam • v := by
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec lam, Matrix.one_mulVec, sub_eq_zero] at hker
    let gShift : ℤ → ℂ := fun i ↦ g (i + n)
    let gScale : ℤ → ℂ := fun i ↦ lam * g i
    have hgShift : IsComplexUnitDiffSolution q gShift := by
      rw [isComplexUnitDiffSolution_iff]; intro i
      have hqi : (q (i + n) : ℂ) = (q i : ℂ) := congrArg Complex.ofReal (hq i)
      dsimp only [gShift]
      rw [(by ring : i + 1 + (n : ℤ) = i + (n : ℤ) + 1),
        (by ring : i - 1 + (n : ℤ) = i + (n : ℤ) - 1), ← hqi]
      exact hg (i + n)
    have hgScale : IsComplexUnitDiffSolution q gScale := by
      rw [isComplexUnitDiffSolution_iff]; intro i; dsimp only [gScale]
      linear_combination lam * hg i
    have hinit : unitStateVec gShift 1 = unitStateVec gScale 1 := by
      have hL : unitStateVec gShift 1 = unitStateVec g (1 + n) := by
        ext j; fin_cases j <;> simp [gShift]
      have hR : unitStateVec gScale 1 = lam • v := by
        rw [← hgv]; ext j; fin_cases j <;> simp [gScale]
      rw [hL, unitStateVec_add_nat_of_isComplexUnitDiffSolution hg 1 n, hgv, hFv, hR]
    exact fun i ↦
      congrFun (eq_of_isComplexUnitDiffSolution_of_unitStateVec_eq hgShift hgScale hinit) i

/-- **Discrete Floquet–Bloch dispersion relation**: for an $n$-periodic potential
$q \colon \mathbb{Z} \to \mathbb{R}$ and quasimomentum $k \in \mathbb{R}$, a nonzero
$k$-quasiperiodic Bloch mode exists if and only if
$2 \cos(n k) = (-1)^n \mathrm{tr}(T(q(1)) \cdots T(q(n)))$. -/
theorem exists_isBlochMode_iff_dispersion {n : ℕ} {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (k : ℝ) :
    (∃ g : ℤ → ℂ, IsBlochMode q n k g) ↔
      2 * Real.cos ((n : ℝ) * k) = (-1 : ℝ) ^ n * (unitForwardProd q n).trace := by
  rw [exists_isBlochMode_iff_det_eq_zero hq k]
  let M : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    Matrix.SpecialLinearGroup.map Complex.ofRealHom (signedMonodromySL q 1 n)
  have hM_coe : (M : Matrix (Fin 2) (Fin 2) ℂ) =
      (-1 : ℂ) ^ n • (unitMonodromy q 1 n).map Complex.ofRealHom := by ext i j; simp [M]
  have hM_tr : (M : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (((-1 : ℝ) ^ n * (unitForwardProd q n).trace : ℝ) : ℂ) := by
    rw [hM_coe, Matrix.trace_smul, smul_eq_mul, ← trace_unitMonodromy_one_eq_unitForwardProd]
    simp [Matrix.trace_fin_two]
  set θ : ℝ := (n : ℝ) * k
  let lam : ℂ := Complex.exp (Complex.I * (n : ℂ) * (k : ℂ))
  have hlam_eq : lam = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp only [lam, θ]; congr 1; push_cast; ring
  rw [← hM_coe, Matrix.SpecialLinearGroup.det_sub_smul_one_fin_two M lam]
  have hquad : lam ^ 2 - (M : Matrix (Fin 2) (Fin 2) ℂ).trace * lam + 1 =
      lam * (2 * Complex.cos (θ : ℂ) - (M : Matrix (Fin 2) (Fin 2) ℂ).trace) := by
    have hinv : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, (by ring : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0),
        Complex.exp_zero]
    rw [hlam_eq, Complex.two_cos]; linear_combination -hinv
  rw [hquad, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero, hM_tr,
    ← Complex.ofReal_cos θ]
  exact_mod_cast Iff.rfl

private lemma abs_trace_unitForwardProd_le_two_of_isBlochMode {n : ℕ} {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) {k : ℝ} (hg : ∃ g : ℤ → ℂ, IsBlochMode q n k g) :
    |(unitForwardProd q n).trace| ≤ 2 := by
  have hdisp := (exists_isBlochMode_iff_dispersion hq k).mp hg
  have habs : |(-1 : ℝ) ^ n * (unitForwardProd q n).trace| = |(unitForwardProd q n).trace| := by
    rw [abs_mul, abs_neg_one_pow, one_mul]
  rw [← habs, ← hdisp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.abs_cos_le_one ((n : ℝ) * k)]

/-- **Brillouin-zone pass-band characterization**: for $0 < n$ and an $n$-periodic potential
$q \colon \mathbb{Z} \to \mathbb{R}$, a Floquet–Bloch mode exists for some quasimomentum $k$ in the
first Brillouin zone $[-\pi / n, \pi / n)$ if and only if
$|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| \le 2$. -/
theorem exists_brillouin_isBlochMode_iff_abs_trace_le_two {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) :
    (∃ k ∈ Set.Ico (-Real.pi / (n : ℝ)) (Real.pi / (n : ℝ)), ∃ g : ℤ → ℂ, IsBlochMode q n k g) ↔
      |(unitForwardProd q n).trace| ≤ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun ⟨k, _, hg⟩ ↦ abs_trace_unitForwardProd_le_two_of_isBlochMode hq hg, fun hle ↦ ?_⟩
  set y : ℝ := (-1 : ℝ) ^ n * (unitForwardProd q n).trace
  have hy : |y| ≤ 2 := by rwa [abs_mul, abs_neg_one_pow, one_mul]
  rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
  let k : ℝ := -Real.arccos (y / 2) / (n : ℝ)
  refine ⟨k, ⟨?_, ?_⟩, (exists_isBlochMode_iff_dispersion hq k).mpr ?_⟩
  · rw [div_le_div_iff_of_pos_right hnR]; linarith [Real.arccos_le_pi (y / 2)]
  · rw [div_lt_div_iff_of_pos_right hnR]; linarith [Real.arccos_nonneg (y / 2), Real.pi_pos]
  · rw [mul_div_cancel₀ _ hnR.ne', Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]; ring

/-- **Real-quasimomentum pass-band characterization**: for $0 < n$ and an $n$-periodic potential
$q \colon \mathbb{Z} \to \mathbb{R}$, a Floquet–Bloch mode exists for some real quasimomentum
$k \in \mathbb{R}$ if and only if $|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| \le 2$. -/
theorem exists_real_isBlochMode_iff_abs_trace_le_two {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) :
    (∃ k : ℝ, ∃ g : ℤ → ℂ, IsBlochMode q n k g) ↔ |(unitForwardProd q n).trace| ≤ 2 :=
  ⟨fun ⟨k, hg⟩ ↦ abs_trace_unitForwardProd_le_two_of_isBlochMode hq hg, fun hle ↦ by
    obtain ⟨k, -, hg⟩ := (exists_brillouin_isBlochMode_iff_abs_trace_le_two hn hq).mpr hle
    exact ⟨k, hg⟩⟩

/-! ### 5. Absence of Nonzero Bounded Solutions in Hyperbolic Stop Bands -/

private lemma mulVec_conj_pow_eq_diagonal {P : Matrix.GeneralLinearGroup (Fin 2) ℝ}
    {F : Matrix.SpecialLinearGroup (Fin 2) ℝ} {a b : ℝ}
    (hconj : (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (F : Matrix (Fin 2) (Fin 2) ℝ) *
        (P : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, b])
    (v : Fin 2 → ℝ) (k : ℕ) :
    (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        (((F ^ k : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) =
      (Matrix.diagonal ![a ^ k, b ^ k]).mulVec ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
  let Pm : Matrix (Fin 2) (Fin 2) ℝ := P
  let Pi : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹
  have hPPi : Pm * Pi = 1 := by simp [Pm, Pi, ← Matrix.coe_units_inv]
  have hPiP : Pi * Pm = 1 := by simp [Pm, Pi, ← Matrix.coe_units_inv]
  have hpow : Pi * ((F ^ k : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      Pm = Matrix.diagonal ![a ^ k, b ^ k] := by
    induction k with
    | zero =>
      rw [pow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, hPiP]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      calc Pi * ((F ^ (m + 1) : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ) * Pm
          = (Pi * ((F ^ m : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ) * Pm) * (Pi * (F : Matrix (Fin 2) (Fin 2) ℝ) * Pm) := by
            rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul]
            calc Pi * (((F ^ m : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                    (F : Matrix (Fin 2) (Fin 2) ℝ)) * Pm
                = Pi * ((F ^ m : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                    (Pm * Pi) * (F : Matrix (Fin 2) (Fin 2) ℝ) * Pm := by
                  rw [hPPi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ![a ^ (m + 1), b ^ (m + 1)] := by
            rw [ih, hconj]; ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc Pi * ((F ^ k : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      = (Pi * ((F ^ k : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) * Pm) * Pi := by
        rw [Matrix.mul_assoc _ Pm Pi, hPPi, Matrix.mul_one]
    _ = Matrix.diagonal ![a ^ k, b ^ k] * Pi := by rw [hpow]

private lemma eq_zero_of_abs_pow_mul_le {α x M : ℝ} (hα : 1 < |α|)
    (h : ∀ k : ℕ, |α| ^ k * |x| ≤ M) :
    x = 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (|x| * (|α| - 1)))
  have hbern : 1 + (k : ℝ) * (|α| - 1) ≤ |α| ^ k := by
    simpa only [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ |α| - 1) k
  have hgt : M < (k : ℝ) * (|x| * (|α| - 1)) :=
    (div_lt_iff₀ (mul_pos (abs_pos.mpr hx) (sub_pos.mpr hα))).mp hk
  nlinarith [h k, abs_pos.mpr hx, sub_pos.mpr hα]

/-- **Absence of nonzero bounded real solutions in hyperbolic stop bands**: if $q$ is $n$-periodic
and $|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| > 2$, then every bounded real solution
$g \colon \mathbb{Z} \to \mathbb{R}$ of $g(i + 1) + g(i - 1) + q(i) g(i) = 0$ vanishes identically
on $\mathbb{Z}$. -/
theorem eq_zero_of_isUnitDiffSolution_of_bdd_of_abs_trace_gt_two {n : ℕ} {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (htr : 2 < |(unitForwardProd q n).trace|) {g : ℤ → ℝ}
    (hg : IsUnitDiffSolution q g) (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 := by
  let F := signedMonodromySL q 1 n
  have hF_hyp : F.IsHyperbolic := by
    rw [Matrix.SpecialLinearGroup.isHyperbolic_iff, coe_signedMonodromySL, Matrix.trace_smul,
      smul_eq_mul, abs_mul, abs_neg_one_pow, one_mul, trace_unitMonodromy_one_eq_unitForwardProd]
    exact htr
  obtain ⟨α, P, hα, hconj⟩ := hF_hyp.exists_gl2_conj_diagonal
  have hα0 : α ≠ 0 := by intro h0; rw [h0, abs_zero] at hα; linarith
  let Pm : Matrix (Fin 2) (Fin 2) ℝ := P
  let Pi : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹
  change Pi * (F : Matrix (Fin 2) (Fin 2) ℝ) * Pm = Matrix.diagonal ![α, α⁻¹] at hconj
  have hPPi : Pm * Pi = 1 := by simp [Pm, Pi, ← Matrix.coe_units_inv]
  have hPiP : Pi * Pm = 1 := by simp [Pm, Pi, ← Matrix.coe_units_inv]
  have hconj_inv : Pi * ((F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      Pm = Matrix.diagonal ![α⁻¹, α] := by
    have hmul : Matrix.diagonal ![α, α⁻¹] *
        (Pi * ((F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * Pm) = 1 :=
      calc Matrix.diagonal ![α, α⁻¹] *
              (Pi * ((F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * Pm)
          = Pi * (F : Matrix (Fin 2) (Fin 2) ℝ) * (Pm * Pi) *
              ((F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * Pm := by
            rw [← hconj]; simp only [Matrix.mul_assoc]
        _ = Pi * ((F * F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ) * Pm := by
            rw [hPPi, Matrix.mul_one, Matrix.SpecialLinearGroup.coe_mul]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, hPiP]
    have hdiag_inv : Matrix.diagonal ![α⁻¹, α] * Matrix.diagonal ![α, α⁻¹] = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [inv_mul_cancel₀ hα0, mul_inv_cancel₀ hα0]
    calc Pi * ((F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * Pm
        = (Matrix.diagonal ![α⁻¹, α] * Matrix.diagonal ![α, α⁻¹]) *
            (Pi * ((F⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * Pm) :=
          by rw [hdiag_inv, Matrix.one_mul]
      _ = Matrix.diagonal ![α⁻¹, α] := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let B : ℝ := max C 0
  have hg_le : ∀ m : ℤ, |g m| ≤ B := fun m ↦
    (Real.norm_eq_abs (g m) ▸ hC (g m) ⟨m, rfl⟩).trans (le_max_left C 0)
  let w : Fin 2 → ℝ := Pi.mulVec (unitStateVec g 1)
  have hPi_bound : ∀ (m : ℤ) (j : Fin 2),
      |(Pi.mulVec (unitStateVec g m)) j| ≤ (|Pi j 0| + |Pi j 1|) * B := fun m j ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, unitStateVec_apply_zero,
      unitStateVec_apply_one]
    calc |Pi j 0 * g (m - 1) + Pi j 1 * g m|
        ≤ |Pi j 0| * |g (m - 1)| + |Pi j 1| * |g m| := by
          simpa only [abs_mul] using abs_add_le (Pi j 0 * g (m - 1)) (Pi j 1 * g m)
      _ ≤ |Pi j 0| * B + |Pi j 1| * B := by gcongr <;> [exact hg_le (m - 1); exact hg_le m]
      _ = (|Pi j 0| + |Pi j 1|) * B := by ring
  have hw0 : w 0 = 0 := by
    refine eq_zero_of_abs_pow_mul_le (M := (|Pi 0 0| + |Pi 0 1|) * B) hα fun k ↦ ?_
    have hb := hPi_bound (1 + (k : ℤ) * (n : ℤ)) 0
    rw [unitStateVec_add_int_mul_of_isUnitDiffSolution hq hg 1 (k : ℤ), zpow_natCast,
      mulVec_conj_pow_eq_diagonal hconj] at hb
    simpa [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, abs_mul, abs_pow] using hb
  have hw1 : w 1 = 0 := by
    refine eq_zero_of_abs_pow_mul_le (M := (|Pi 1 0| + |Pi 1 1|) * B) hα fun k ↦ ?_
    have hb := hPi_bound (1 + -(k : ℤ) * (n : ℤ)) 1
    rw [unitStateVec_add_int_mul_of_isUnitDiffSolution hq hg 1 (-(k : ℤ)), zpow_neg, zpow_natCast,
      ← inv_pow, mulVec_conj_pow_eq_diagonal hconj_inv] at hb
    simpa [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, abs_mul, abs_pow] using hb
  have hw_zero : w = 0 := by ext j; fin_cases j <;> simp [hw0, hw1]
  have hu1 : unitStateVec g 1 = 0 := by
    calc unitStateVec g 1 = (Pm * Pi).mulVec (unitStateVec g 1) := by rw [hPPi, Matrix.one_mulVec]
      _ = Pm.mulVec w := (Matrix.mulVec_mulVec _ Pm Pi).symm
      _ = 0 := by rw [hw_zero, Matrix.mulVec_zero]
  exact (eq_zero_iff_unitStateVec_eq_zero hg 1).mpr hu1 i

/-- **Absence of nonzero bounded complex solutions in hyperbolic stop bands**: if $q$ is
$n$-periodic and $|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| > 2$, then every bounded complex solution
$g \colon \mathbb{Z} \to \mathbb{C}$ of $g(i + 1) + g(i - 1) + q(i) g(i) = 0$ vanishes identically
on $\mathbb{Z}$. -/
theorem eq_zero_of_isComplexUnitDiffSolution_of_bdd_of_abs_trace_gt_two {n : ℕ} {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (htr : 2 < |(unitForwardProd q n).trace|) {g : ℤ → ℂ}
    (hg : IsComplexUnitDiffSolution q g) (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hre_bdd : Bornology.IsBounded (Set.range fun j : ℤ ↦ (g j).re) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, fun _ ⟨j, hj⟩ ↦
      hj ▸ (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm (g j)).trans (hC (g j) ⟨j, rfl⟩)⟩
  have him_bdd : Bornology.IsBounded (Set.range fun j : ℤ ↦ (g j).im) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, fun _ ⟨j, hj⟩ ↦
      hj ▸ (Real.norm_eq_abs _ ▸ Complex.abs_im_le_norm (g j)).trans (hC (g j) ⟨j, rfl⟩)⟩
  exact Complex.ext
    (eq_zero_of_isUnitDiffSolution_of_bdd_of_abs_trace_gt_two hq htr hg.re hre_bdd i)
    (eq_zero_of_isUnitDiffSolution_of_bdd_of_abs_trace_gt_two hq htr hg.im him_bdd i)

/-- Band-edge sharpness at the uniform parabolic threshold $q \equiv -2$: although $|q(i)| = 2$ for
every $i \in \mathbb{Z}$, the constant sequence $g \equiv 1$ is a bounded nonzero $0$-quasiperiodic
Floquet–Bloch mode for every period $n \in \mathbb{N}$. -/
theorem isBlochMode_const_neg_two_zero (n : ℕ) :
    IsBlochMode (fun _ : ℤ ↦ (-2 : ℝ)) n 0 (fun _ : ℤ ↦ (1 : ℂ)) ∧
      Bornology.IsBounded (Set.range fun _ : ℤ ↦ (1 : ℂ)) := by
  refine ⟨⟨?_, ⟨0, one_ne_zero⟩, fun _ ↦ by simp⟩,
    isBounded_iff_forall_norm_le.mpr ⟨1, fun _ ⟨_, hi⟩ ↦ by simp [← hi]⟩⟩
  rw [isComplexUnitDiffSolution_iff]; intro i; norm_num

end JacobiOperator
