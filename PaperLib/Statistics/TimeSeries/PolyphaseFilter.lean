module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Polyphase Filter Decomposition, Block-Matrix Convolution, and Alias-Component Theory

Time-domain and frequency-domain theory of $T$-fold polyphase decompositions for bi-infinite
complex discrete-time linear time-invariant (LTI) filters under standard Lean axioms. A scalar
impulse response $h : \mathbb{Z} \to \mathbb{C}$ and signal $x : \mathbb{Z} \to \mathbb{C}$ lift
to a $T$-channel sequence `polyphaseSeq T x` and a $T \times T$ matrix filter sequence
`polyphaseFilterMatrix T h` turning scalar LTI convolution `intFilterConv` into block-matrix
convolution `intMatrixConv`, while in the frequency domain the blocked transfer matrix
`matrixDtftResponse (polyphaseFilterMatrix T h)` decomposes as the $T$-branch alias-component
average of scalar discrete-time Fourier transforms `dtftResponse h` weighted by Hermitian
positive-semidefinite rank-one phase matrices `polyphasePhaseMatrix`.

## Main declarations

- `ProbabilityTheory.intFilterConv`, `ProbabilityTheory.intMatrixConv`: bi-infinite scalar and
  $T \times T$ block-matrix discrete-time convolutions.
- `ProbabilityTheory.polyphaseSeq`, `ProbabilityTheory.polyphaseFilterMatrix`: $T$-fold blocked
  signal sequence and blocked filter matrix $H_a(p, q) = h(a T + p - q)$.
- `ProbabilityTheory.polyphaseFilterMatrix_ite_zero`,
  `ProbabilityTheory.exists_polyphaseFilterMatrix_ne_zero_iff`,
  `ProbabilityTheory.forall_polyphaseFilterMatrix_eq_zero_iff`: unit-impulse identity and exact
  support preservation of the polyphase map for $T > 0$.
- `ProbabilityTheory.summable_norm_polyphaseFilterMatrix_apply`,
  `ProbabilityTheory.polyphaseSeq_intFilterConv`: $\ell^1$ entrywise summability and the
  time-domain polyphase convolution theorem.
- `ProbabilityTheory.dtftResponse`, `ProbabilityTheory.matrixDtftResponse`,
  `ProbabilityTheory.polyphasePhaseMatrix`: scalar and matrix discrete-time Fourier transforms
  and the $T \times T$ alias phase matrix $B(\theta)_{p, q} = e^{i \theta (p - q)}$.
- `ProbabilityTheory.conjTranspose_polyphasePhaseMatrix`,
  `ProbabilityTheory.polyphasePhaseMatrix_eq_vecMulVec`,
  `ProbabilityTheory.posSemidef_polyphasePhaseMatrix`: Hermitian symmetry, rank-one outer-product
  factorization, and positive semidefiniteness of `polyphasePhaseMatrix`.
- `ProbabilityTheory.matrixDtftResponse_polyphaseFilterMatrix`: alias-component polyphase
  frequency-response theorem.
- `ProbabilityTheory.matrixDtftResponse_polyphaseFilterMatrix_one`,
  `ProbabilityTheory.matrixDtftResponse_polyphaseFilterMatrix_two_ite_zero`,
  `ProbabilityTheory.matrixDtftResponse_polyphaseFilterMatrix_two_ne_single_branch`: $T = 1$
  specialization and $T = 2$ unit-impulse sharpness witness showing non-cancellation of off-diagonal
  aliasing when $r \neq 0$ branches are omitted.

## References

* Harish Doddi, Deepjyoti Deka, Murti V. Salapaka, *Topology Learning of unknown Networked
  Linear Dynamical System excited by Cyclostationary inputs*, arXiv:2009.12667 (2020) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder Matrix

namespace ProbabilityTheory

/-! ### 1. Bi-infinite scalar and block-matrix LTI convolutions -/

/-- Bi-infinite scalar discrete-time convolution $(h * x)_n = \sum_{m \in \mathbb{Z}} h_m x_{n-m}$
of complex sequences on $\mathbb{Z}$. -/
@[expose] noncomputable def intFilterConv (h x : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' m : ℤ, h m * x (n - m)

theorem intFilterConv_def (h x : ℤ → ℂ) :
    intFilterConv h x = fun n ↦ ∑' m : ℤ, h m * x (n - m) := rfl

@[simp, grind =] theorem intFilterConv_apply (h x : ℤ → ℂ) (n : ℤ) :
    intFilterConv h x n = ∑' m : ℤ, h m * x (n - m) := rfl

/-- An absolutely summable filter convolved with a uniformly bounded sequence has absolutely
summable convolution terms at every time index. -/
theorem summable_norm_intFilterConv_term {h x : ℤ → ℂ}
    (hh : Summable fun m : ℤ ↦ ‖h m‖) (hx : ∃ B : ℝ, ∀ k : ℤ, ‖x k‖ ≤ B) (n : ℤ) :
    Summable fun m : ℤ ↦ ‖h m * x (n - m)‖ := by
  rcases hx with ⟨B, hB⟩
  have hB' : ∀ m : ℤ, ‖h m * x (n - m)‖ ≤ ‖h m‖ * max B 0 := fun m ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hB (n - m)).trans (le_max_left B 0)) (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hB' (hh.mul_right (max B 0))

/-- An absolutely summable filter convolved with a uniformly bounded sequence defines a summable
series at every time index. -/
theorem summable_intFilterConv_term {h x : ℤ → ℂ}
    (hh : Summable fun m : ℤ ↦ ‖h m‖) (hx : ∃ B : ℝ, ∀ k : ℤ, ‖x k‖ ≤ B) (n : ℤ) :
    Summable fun m : ℤ ↦ h m * x (n - m) :=
  (summable_norm_intFilterConv_term hh hx n).of_norm

/-- Pointwise $\ell^1$--$\ell^\infty$ bound for `intFilterConv`. -/
theorem norm_intFilterConv_le {h x : ℤ → ℂ} (hh : Summable fun m : ℤ ↦ ‖h m‖)
    {B : ℝ} (hx : ∀ k : ℤ, ‖x k‖ ≤ B) (n : ℤ) :
    ‖intFilterConv h x n‖ ≤ (∑' m : ℤ, ‖h m‖) * B := by
  have hsum : Summable fun m : ℤ ↦ ‖h m * x (n - m)‖ :=
    summable_norm_intFilterConv_term hh ⟨B, hx⟩ n
  calc
    ‖intFilterConv h x n‖ ≤ ∑' m : ℤ, ‖h m * x (n - m)‖ :=
      norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' m : ℤ, ‖h m‖ * B :=
      hsum.tsum_le_tsum (fun m ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hx (n - m)) (norm_nonneg _)) (hh.mul_right B)
    _ = (∑' m : ℤ, ‖h m‖) * B := tsum_mul_right

@[simp] theorem intFilterConv_zero_left (x : ℤ → ℂ) :
    intFilterConv 0 x = 0 := by
  ext n; simp

@[simp] theorem intFilterConv_zero_right (h : ℤ → ℂ) :
    intFilterConv h 0 = 0 := by
  ext n; simp

/-- Homogeneity of `intFilterConv` in the filter argument. -/
theorem intFilterConv_smul_left (c : ℂ) (h x : ℤ → ℂ) :
    intFilterConv (c • h) x = c • intFilterConv h x := by
  ext n
  simp only [intFilterConv_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Homogeneity of `intFilterConv` in the signal argument. -/
theorem intFilterConv_smul_right (c : ℂ) (h x : ℤ → ℂ) :
    intFilterConv h (c • x) = c • intFilterConv h x := by
  ext n
  simp only [intFilterConv_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑' m : ℤ, h m * (c * x (n - m))) = ∑' m : ℤ, c * (h m * x (n - m)) := by
      congr 1; ext m; ring
    _ = c * ∑' m : ℤ, h m * x (n - m) := tsum_mul_left

/-- Additivity of `intFilterConv` in the filter argument at a point where both convolution series
are summable. -/
theorem intFilterConv_add_left_apply {h₁ h₂ x : ℤ → ℂ} {n : ℤ}
    (hs₁ : Summable fun m : ℤ ↦ h₁ m * x (n - m))
    (hs₂ : Summable fun m : ℤ ↦ h₂ m * x (n - m)) :
    intFilterConv (h₁ + h₂) x n = intFilterConv h₁ x n + intFilterConv h₂ x n := by
  simp only [intFilterConv_apply, Pi.add_apply, add_mul]
  exact hs₁.tsum_add hs₂

/-- Additivity of `intFilterConv` for $\ell^1$ filters acting on a bounded sequence. -/
theorem intFilterConv_add_left {h₁ h₂ x : ℤ → ℂ}
    (hh₁ : Summable fun m : ℤ ↦ ‖h₁ m‖) (hh₂ : Summable fun m : ℤ ↦ ‖h₂ m‖)
    (hx : ∃ B : ℝ, ∀ k : ℤ, ‖x k‖ ≤ B) :
    intFilterConv (h₁ + h₂) x = intFilterConv h₁ x + intFilterConv h₂ x := by
  ext n
  exact intFilterConv_add_left_apply
    (summable_intFilterConv_term hh₁ hx n) (summable_intFilterConv_term hh₂ hx n)

/-- Convolving on the left with a delayed Kronecker impulse shifts the signal by $d$. -/
theorem intFilterConv_ite_eq_left (d : ℤ) (x : ℤ → ℂ) (n : ℤ) :
    intFilterConv (fun m ↦ if m = d then 1 else 0) x n = x (n - d) := by
  rw [intFilterConv_apply]
  have hterm : (fun m : ℤ ↦ (if m = d then (1 : ℂ) else 0) * x (n - m)) =
      fun m : ℤ ↦ if m = d then x (n - d) else 0 := by
    ext m; split_ifs with hm <;> simp [hm]
  rw [hterm, tsum_ite_eq]

/-- Convolving on the left with the unit impulse at the origin is the identity on sequences. -/
theorem intFilterConv_ite_zero_left (x : ℤ → ℂ) :
    intFilterConv (fun m ↦ if m = 0 then 1 else 0) x = x := by
  ext n
  rw [intFilterConv_ite_eq_left, sub_zero]

/-- Bi-infinite $T \times T$ block-matrix discrete-time convolution
$(H * X)_k(p) = \sum_{a \in \mathbb{Z}} (H_a X_{k - a})_p$. -/
@[expose] noncomputable def intMatrixConv {T : ℕ} (H : ℤ → Matrix (Fin T) (Fin T) ℂ)
    (X : ℤ → Fin T → ℂ) (k : ℤ) : Fin T → ℂ :=
  fun p ↦ ∑' a : ℤ, (H a *ᵥ X (k - a)) p

theorem intMatrixConv_def {T : ℕ} (H : ℤ → Matrix (Fin T) (Fin T) ℂ)
    (X : ℤ → Fin T → ℂ) :
    intMatrixConv H X = fun k p ↦ ∑' a : ℤ, (H a *ᵥ X (k - a)) p := rfl

@[simp, grind =] theorem intMatrixConv_apply {T : ℕ}
    (H : ℤ → Matrix (Fin T) (Fin T) ℂ) (X : ℤ → Fin T → ℂ) (k : ℤ) (p : Fin T) :
    intMatrixConv H X k p = ∑' a : ℤ, (H a *ᵥ X (k - a)) p := rfl

@[simp] theorem intMatrixConv_zero_left {T : ℕ} (X : ℤ → Fin T → ℂ) :
    intMatrixConv (0 : ℤ → Matrix (Fin T) (Fin T) ℂ) X = 0 := by
  ext k p; simp

@[simp] theorem intMatrixConv_zero_right {T : ℕ} (H : ℤ → Matrix (Fin T) (Fin T) ℂ) :
    intMatrixConv H 0 = 0 := by
  ext k p; simp

/-- Convolving a block sequence with the matrix unit impulse at lag $0$ reproduces the sequence. -/
theorem intMatrixConv_ite_zero_left {T : ℕ} (X : ℤ → Fin T → ℂ) :
    intMatrixConv (fun a : ℤ ↦ if a = 0 then (1 : Matrix (Fin T) (Fin T) ℂ) else 0) X = X := by
  ext k p
  rw [intMatrixConv_apply]
  have hterm : (fun a : ℤ ↦
      ((if a = 0 then (1 : Matrix (Fin T) (Fin T) ℂ) else 0) *ᵥ X (k - a)) p) =
      fun a : ℤ ↦ if a = 0 then X k p else 0 := by
    ext a; split_ifs with ha <;> simp [ha]
  rw [hterm, tsum_ite_eq]

/-! ### 2. Polyphase sequence, polyphase filter matrix, and convolution theorem -/

/-- $T$-fold polyphase blocked representation $X_k(p) = x(k T + p)$ of a complex sequence. -/
@[expose] def polyphaseSeq (T : ℕ) (x : ℤ → ℂ) (k : ℤ) (p : Fin T) : ℂ :=
  x (k * (T : ℤ) + (p : ℤ))

theorem polyphaseSeq_def (T : ℕ) (x : ℤ → ℂ) :
    polyphaseSeq T x = fun (k : ℤ) (p : Fin T) ↦ x (k * (T : ℤ) + (p : ℤ)) := rfl

@[simp, grind =] theorem polyphaseSeq_apply (T : ℕ) (x : ℤ → ℂ) (k : ℤ) (p : Fin T) :
    polyphaseSeq T x k p = x (k * (T : ℤ) + (p : ℤ)) := rfl

@[simp] theorem polyphaseSeq_zero (T : ℕ) :
    polyphaseSeq T 0 = 0 := rfl

theorem polyphaseSeq_add (T : ℕ) (x y : ℤ → ℂ) :
    polyphaseSeq T (x + y) = polyphaseSeq T x + polyphaseSeq T y := rfl

theorem polyphaseSeq_smul (T : ℕ) (c : ℂ) (x : ℤ → ℂ) :
    polyphaseSeq T (c • x) = c • polyphaseSeq T x := rfl

/-- $T \times T$ polyphase filter matrix $H_a(p, q) = h(a T + p - q)$ of a scalar filter $h$. -/
@[expose] def polyphaseFilterMatrix (T : ℕ) (h : ℤ → ℂ) (a : ℤ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun p q ↦ h (a * (T : ℤ) + (p : ℤ) - (q : ℤ))

theorem polyphaseFilterMatrix_def (T : ℕ) (h : ℤ → ℂ) :
    polyphaseFilterMatrix T h =
      fun (a : ℤ) ↦ Matrix.of fun (p q : Fin T) ↦ h (a * (T : ℤ) + (p : ℤ) - (q : ℤ)) := rfl

@[simp, grind =] theorem polyphaseFilterMatrix_apply (T : ℕ) (h : ℤ → ℂ)
    (a : ℤ) (p q : Fin T) :
    polyphaseFilterMatrix T h a p q = h (a * (T : ℤ) + (p : ℤ) - (q : ℤ)) := rfl

@[simp] theorem polyphaseFilterMatrix_zero (T : ℕ) (a : ℤ) :
    polyphaseFilterMatrix T 0 a = 0 := by
  ext p q; simp

/-- Additivity of `polyphaseFilterMatrix` in the scalar impulse response. -/
theorem polyphaseFilterMatrix_add (T : ℕ) (h₁ h₂ : ℤ → ℂ) (a : ℤ) :
    polyphaseFilterMatrix T (h₁ + h₂) a =
      polyphaseFilterMatrix T h₁ a + polyphaseFilterMatrix T h₂ a := by
  ext p q; simp

/-- Scalar homogeneity of `polyphaseFilterMatrix` in the scalar impulse response. -/
theorem polyphaseFilterMatrix_smul (T : ℕ) (c : ℂ) (h : ℤ → ℂ) (a : ℤ) :
    polyphaseFilterMatrix T (c • h) a = c • polyphaseFilterMatrix T h a := by
  ext p q; simp

/-- Negation invariance of `polyphaseFilterMatrix`. -/
theorem polyphaseFilterMatrix_neg (T : ℕ) (h : ℤ → ℂ) (a : ℤ) :
    polyphaseFilterMatrix T (-h) a = -polyphaseFilterMatrix T h a := by
  ext p q; simp

/-- Subtraction linearity of `polyphaseFilterMatrix`. -/
theorem polyphaseFilterMatrix_sub (T : ℕ) (h₁ h₂ : ℤ → ℂ) (a : ℤ) :
    polyphaseFilterMatrix T (h₁ - h₂) a =
      polyphaseFilterMatrix T h₁ a - polyphaseFilterMatrix T h₂ a := by
  ext p q; simp

/-- The polyphase filter matrix of the scalar unit impulse is the matrix unit impulse at lag $0$
for every block size $T \in \mathbb{N}$. -/
theorem polyphaseFilterMatrix_ite_zero (T : ℕ) (a : ℤ) :
    polyphaseFilterMatrix T (fun n ↦ if n = 0 then 1 else 0) a =
      if a = 0 then 1 else 0 := by
  ext p q
  rw [polyphaseFilterMatrix_apply]
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg _
  have hpT : (p : ℤ) < (T : ℤ) := Nat.cast_lt.mpr p.isLt
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg _
  have hqT : (q : ℤ) < (T : ℤ) := Nat.cast_lt.mpr q.isLt
  have hT0 : (0 : ℤ) ≤ (T : ℤ) := Nat.cast_nonneg T
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, zero_add, ↓reduceIte, Matrix.one_apply]
    have hpq : ((p : ℤ) - (q : ℤ) = 0) ↔ p = q := by
      rw [sub_eq_zero, Nat.cast_inj, Fin.ext_iff]
    by_cases h : p = q <;> simp [hpq, h]
  · simp only [ha, ↓reduceIte, Matrix.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro hzero
    rcases lt_or_gt_of_ne ha with haneg | hapos
    · have hm := Int.mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hT0
      linarith
    · have hm := Int.mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) hT0
      linarith

/-- For $T > 0$, `polyphaseFilterMatrix T h` has a nonzero matrix tap if and only if $h$ has a
nonzero scalar sample. -/
theorem exists_polyphaseFilterMatrix_ne_zero_iff {T : ℕ} (hT : 0 < T) (h : ℤ → ℂ) :
    (∃ a : ℤ, polyphaseFilterMatrix T h a ≠ 0) ↔ ∃ n : ℤ, h n ≠ 0 := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra! hh
    exact ha (Matrix.ext fun p q ↦ by simp [hh])
  · rintro ⟨n, hn⟩
    have hTz : (0 : ℤ) < (T : ℤ) := Nat.cast_pos.mpr hT
    have hmod0 : 0 ≤ n % (T : ℤ) := Int.emod_nonneg n (ne_of_gt hTz)
    have hmodT : n % (T : ℤ) < (T : ℤ) := Int.emod_lt_of_pos n hTz
    let p : Fin T := ⟨(n % (T : ℤ)).toNat, by omega⟩
    let q : Fin T := ⟨0, hT⟩
    refine ⟨n / (T : ℤ), fun hzero ↦ hn ?_⟩
    have hentry := congr_fun (congr_fun hzero p) q
    simp only [polyphaseFilterMatrix_apply, Matrix.zero_apply, p, q,
      Nat.cast_zero, sub_zero] at hentry
    have hdiv : n / (T : ℤ) * (T : ℤ) + ((n % (T : ℤ)).toNat : ℤ) = n := by
      rw [Int.toNat_of_nonneg hmod0]
      linarith [Int.mul_ediv_add_emod n (T : ℤ)]
    rwa [hdiv] at hentry

/-- For $T > 0$, all matrix taps of `polyphaseFilterMatrix T h` vanish if and only if $h = 0$. -/
theorem forall_polyphaseFilterMatrix_eq_zero_iff {T : ℕ} (hT : 0 < T) (h : ℤ → ℂ) :
    (∀ a : ℤ, polyphaseFilterMatrix T h a = 0) ↔ h = 0 := by
  rw [funext_iff]
  have hiff := (exists_polyphaseFilterMatrix_ne_zero_iff hT h).not
  push Not at hiff
  exact hiff

private lemma polyphaseShift_injective {T : ℕ} (hT : 0 < T) (p q : Fin T) :
    Function.Injective (fun k : ℤ ↦ k * (T : ℤ) + (p : ℤ) - (q : ℤ)) := by
  intro k₁ k₂ hk
  have hTz : (T : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rcases mul_eq_zero.mp (show (k₁ - k₂) * (T : ℤ) = 0 by linarith) with hsub | hT0
  · linarith
  · exact absurd hT0 hTz

private lemma polyphasePair_injective {T : ℕ} (p : Fin T) :
    Function.Injective (fun aq : ℤ × Fin T ↦ aq.1 * (T : ℤ) + (p : ℤ) - (aq.2 : ℤ)) := by
  rintro ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ heq
  dsimp only at heq
  have hq10 : (0 : ℤ) ≤ (q₁ : ℤ) := Nat.cast_nonneg _
  have hq1T : (q₁ : ℤ) < (T : ℤ) := Nat.cast_lt.mpr q₁.isLt
  have hq20 : (0 : ℤ) ≤ (q₂ : ℤ) := Nat.cast_nonneg _
  have hq2T : (q₂ : ℤ) < (T : ℤ) := Nat.cast_lt.mpr q₂.isLt
  have hT0 : (0 : ℤ) ≤ (T : ℤ) := Nat.cast_nonneg T
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := Int.mul_le_mul_of_nonneg_right (show a₂ - a₁ ≥ 1 by omega) hT0
      have hsub : (a₂ - a₁) * (T : ℤ) = (q₂ : ℤ) - (q₁ : ℤ) := by ring_nf; linarith
      linarith
    · have hm := Int.mul_le_mul_of_nonneg_right (show a₁ - a₂ ≥ 1 by omega) hT0
      have hsub : (a₁ - a₂) * (T : ℤ) = (q₁ : ℤ) - (q₂ : ℤ) := by ring_nf; linarith
      linarith
  subst ha
  ext
  · rfl
  · exact Nat.cast_injective (R := ℤ) (by linarith)

/-- Every arithmetic progression $k \mapsto h(k T + p - q)$ of an $\ell^1(\mathbb{Z})$ filter is
absolutely summable when $T > 0$. -/
theorem summable_norm_polyphase_subseq {T : ℕ} (hT : 0 < T) {h : ℤ → ℂ}
    (hh : Summable fun n : ℤ ↦ ‖h n‖) (p q : Fin T) :
    Summable fun k : ℤ ↦ ‖h (k * (T : ℤ) + (p : ℤ) - (q : ℤ))‖ :=
  hh.comp_injective (polyphaseShift_injective hT p q)

/-- Every $(p, q)$ entry sequence of `polyphaseFilterMatrix T h` is absolutely summable when
$T > 0$ and $h \in \ell^1(\mathbb{Z})$. -/
theorem summable_norm_polyphaseFilterMatrix_apply {T : ℕ} (hT : 0 < T) {h : ℤ → ℂ}
    (hh : Summable fun n : ℤ ↦ ‖h n‖) (p q : Fin T) :
    Summable fun a : ℤ ↦ ‖polyphaseFilterMatrix T h a p q‖ := by
  simpa only [polyphaseFilterMatrix_apply] using summable_norm_polyphase_subseq hT hh p q

private lemma polyphaseIndexInv_right {T : ℕ} (hT : 0 < T) (p : Fin T) (m : ℤ) :
    -(((p : ℤ) - m) / (T : ℤ)) * (T : ℤ) + (p : ℤ) -
        (((p : ℤ) - m) % (T : ℤ)).toNat = m := by
  have hTz : (0 : ℤ) < (T : ℤ) := Nat.cast_pos.mpr hT
  rw [Int.toNat_of_nonneg (Int.emod_nonneg ((p : ℤ) - m) (ne_of_gt hTz))]
  linarith [Int.mul_ediv_add_emod ((p : ℤ) - m) (T : ℤ)]

private def polyphaseIndexEquiv {T : ℕ} (hT : 0 < T) (p : Fin T) :
    ℤ × Fin T ≃ ℤ where
  toFun aq := aq.1 * (T : ℤ) + (p : ℤ) - (aq.2 : ℤ)
  invFun m :=
    (-(((p : ℤ) - m) / (T : ℤ)),
      ⟨(((p : ℤ) - m) % (T : ℤ)).toNat, by
        have hTz : (0 : ℤ) < (T : ℤ) := Nat.cast_pos.mpr hT
        have hr0 := Int.emod_nonneg ((p : ℤ) - m) (ne_of_gt hTz)
        have hrT := Int.emod_lt_of_pos ((p : ℤ) - m) hTz
        omega⟩)
  left_inv aq := polyphasePair_injective p
    (polyphaseIndexInv_right hT p (aq.1 * (T : ℤ) + (p : ℤ) - (aq.2 : ℤ)))
  right_inv m := polyphaseIndexInv_right hT p m

/-- Time-domain polyphase convolution theorem: for $T > 0$, an $\ell^1(\mathbb{Z})$ scalar filter
$h$, and a uniformly bounded input $x$, the $T$-fold polyphase sequence of `intFilterConv h x`
equals the block-matrix convolution of `polyphaseFilterMatrix T h` with `polyphaseSeq T x`. -/
theorem polyphaseSeq_intFilterConv {T : ℕ} (hT : 0 < T) {h x : ℤ → ℂ}
    (hh : Summable fun n : ℤ ↦ ‖h n‖) (hx : ∃ B : ℝ, ∀ n : ℤ, ‖x n‖ ≤ B) (k : ℤ) :
    polyphaseSeq T (intFilterConv h x) k =
      intMatrixConv (polyphaseFilterMatrix T h) (polyphaseSeq T x) k := by
  ext p
  rw [polyphaseSeq_apply, intFilterConv_apply, intMatrixConv_apply]
  set g : ℤ → ℂ := fun m ↦ h m * x (k * (T : ℤ) + (p : ℤ) - m)
  have hg_sum : Summable g := summable_intFilterConv_term hh hx (k * (T : ℤ) + (p : ℤ))
  let e := polyphaseIndexEquiv hT p
  have hge_sum : Summable (fun aq : ℤ × Fin T ↦ g (e aq)) :=
    (Equiv.summable_iff e).mpr hg_sum
  calc
    (∑' m : ℤ, g m) = ∑' aq : ℤ × Fin T, g (e aq) := (Equiv.tsum_eq e g).symm
    _ = ∑' a : ℤ, ∑' q : Fin T, g (e (a, q)) := hge_sum.tsum_prod
    _ = ∑' a : ℤ, ∑ q : Fin T, g (e (a, q)) := by
      congr 1; ext a; exact tsum_fintype _
    _ = ∑' a : ℤ, (polyphaseFilterMatrix T h a *ᵥ polyphaseSeq T x (k - a)) p := by
      congr 1; ext a
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [g, e, polyphaseIndexEquiv, Equiv.coe_fn_mk, polyphaseFilterMatrix_apply,
        polyphaseSeq_apply]
      congr 2
      ring

/-! ### 3. Frequency response, phase matrix, and alias-component polyphase representation -/

/-- Scalar discrete-time Fourier transform (frequency response)
$H(e^{i \omega}) = \sum_{n \in \mathbb{Z}} h_n e^{-i \omega n}$. -/
@[expose] noncomputable def dtftResponse (h : ℤ → ℂ) (ω : ℝ) : ℂ :=
  ∑' n : ℤ, h n * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ))

theorem dtftResponse_def (h : ℤ → ℂ) :
    dtftResponse h =
      fun (ω : ℝ) ↦ ∑' n : ℤ, h n * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ)) := rfl

@[simp, grind =] theorem dtftResponse_apply (h : ℤ → ℂ) (ω : ℝ) :
    dtftResponse h ω = ∑' n : ℤ, h n * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ)) := rfl

private lemma norm_exp_neg_I_mul_real_int (ω : ℝ) (n : ℤ) :
    ‖Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ))‖ = 1 := by
  have harg : -Complex.I * (ω : ℂ) * (n : ℂ) = ↑(-(ω * (n : ℝ))) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every $\ell^1(\mathbb{Z})$ impulse response has an absolutely summable DTFT series at all real
frequencies $\omega$. -/
theorem summable_dtftResponse_term {h : ℤ → ℂ} (hh : Summable fun n : ℤ ↦ ‖h n‖) (ω : ℝ) :
    Summable fun n : ℤ ↦ h n * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ)) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_exp_neg_I_mul_real_int, mul_one] using hh

/-- Uniform $\ell^1$ bound $|H(e^{i \omega})| \le \sum_{n \in \mathbb{Z}} \|h_n\|$ on the scalar
frequency response. -/
theorem norm_dtftResponse_le {h : ℤ → ℂ} (hh : Summable fun n : ℤ ↦ ‖h n‖) (ω : ℝ) :
    ‖dtftResponse h ω‖ ≤ ∑' n : ℤ, ‖h n‖ := by
  have hnorm : Summable fun n : ℤ ↦ ‖h n * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_neg_I_mul_real_int, mul_one] using hh
  calc
    ‖dtftResponse h ω‖ ≤
        ∑' n : ℤ, ‖h n * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ))‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℤ, ‖h n‖ := by
      congr 1; ext n; rw [norm_mul, norm_exp_neg_I_mul_real_int, mul_one]

/-- Frequency response of the zero filter vanishes identically. -/
theorem dtftResponse_zero (ω : ℝ) :
    dtftResponse 0 ω = 0 := by
  simp

/-- Scalar homogeneity of `dtftResponse`. -/
theorem dtftResponse_smul (c : ℂ) (h : ℤ → ℂ) (ω : ℝ) :
    dtftResponse (c • h) ω = c * dtftResponse h ω := by
  simp only [dtftResponse_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Additivity of `dtftResponse` for $\ell^1(\mathbb{Z})$ filters. -/
theorem dtftResponse_add {h₁ h₂ : ℤ → ℂ}
    (hh₁ : Summable fun n : ℤ ↦ ‖h₁ n‖) (hh₂ : Summable fun n : ℤ ↦ ‖h₂ n‖) (ω : ℝ) :
    dtftResponse (h₁ + h₂) ω = dtftResponse h₁ ω + dtftResponse h₂ ω := by
  simp only [dtftResponse_apply, Pi.add_apply, add_mul]
  exact (summable_dtftResponse_term hh₁ ω).tsum_add (summable_dtftResponse_term hh₂ ω)

/-- $2\pi$-periodicity of the scalar discrete-time Fourier transform. -/
theorem dtftResponse_periodic (h : ℤ → ℂ) (ω : ℝ) :
    dtftResponse h (ω + 2 * Real.pi) = dtftResponse h ω := by
  simp only [dtftResponse_apply]
  congr 1; ext n
  have hexp : -Complex.I * ↑(ω + 2 * Real.pi) * (n : ℂ) =
      -Complex.I * (ω : ℂ) * (n : ℂ) + (-n : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The frequency response of the unit impulse at the origin is identically $1$. -/
theorem dtftResponse_ite_zero (ω : ℝ) :
    dtftResponse (fun n ↦ if n = 0 then 1 else 0) ω = 1 := by
  rw [dtftResponse_apply]
  have hterm : (fun n : ℤ ↦
      (if n = 0 then (1 : ℂ) else 0) * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ))) =
      fun n : ℤ ↦ if n = 0 then 1 else 0 := by
    ext n; split_ifs with hn <;> simp [hn]
  rw [hterm, tsum_ite_eq]

/-- Entrywise discrete-time Fourier transform
$\mathbf{H}(e^{i \omega})_{p, q} = \sum_{a \in \mathbb{Z}} H_a(p, q) e^{-i \omega a}$ of a
$T \times T$ matrix filter sequence. -/
@[expose] noncomputable def matrixDtftResponse {T : ℕ} (H : ℤ → Matrix (Fin T) (Fin T) ℂ)
    (ω : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun p q ↦ ∑' a : ℤ, H a p q * Complex.exp (-Complex.I * (ω : ℂ) * (a : ℂ))

theorem matrixDtftResponse_def {T : ℕ} (H : ℤ → Matrix (Fin T) (Fin T) ℂ) :
    matrixDtftResponse H = fun (ω : ℝ) ↦
      Matrix.of fun (p q : Fin T) ↦
        ∑' a : ℤ, H a p q * Complex.exp (-Complex.I * (ω : ℂ) * (a : ℂ)) := rfl

@[simp, grind =] theorem matrixDtftResponse_apply {T : ℕ}
    (H : ℤ → Matrix (Fin T) (Fin T) ℂ) (ω : ℝ) (p q : Fin T) :
    matrixDtftResponse H ω p q =
      ∑' a : ℤ, H a p q * Complex.exp (-Complex.I * (ω : ℂ) * (a : ℂ)) := rfl

/-- Each $(p, q)$ entry of `matrixDtftResponse H ω` equals the scalar DTFT of `a ↦ H a p q`. -/
theorem matrixDtftResponse_apply_eq_dtftResponse {T : ℕ}
    (H : ℤ → Matrix (Fin T) (Fin T) ℂ) (ω : ℝ) (p q : Fin T) :
    matrixDtftResponse H ω p q = dtftResponse (fun a ↦ H a p q) ω := rfl

@[simp] theorem matrixDtftResponse_zero {T : ℕ} (ω : ℝ) :
    matrixDtftResponse (0 : ℤ → Matrix (Fin T) (Fin T) ℂ) ω = 0 := by
  ext p q; simp

/-- The matrix frequency response of the matrix unit impulse at lag $0$ is the identity matrix. -/
theorem matrixDtftResponse_ite_zero {T : ℕ} (ω : ℝ) :
    matrixDtftResponse (fun a : ℤ ↦ if a = 0 then (1 : Matrix (Fin T) (Fin T) ℂ) else 0) ω = 1 := by
  ext p q
  rw [matrixDtftResponse_apply]
  have hterm : (fun a : ℤ ↦
      (if a = 0 then (1 : Matrix (Fin T) (Fin T) ℂ) else 0) p q *
        Complex.exp (-Complex.I * (ω : ℂ) * (a : ℂ))) =
      fun a : ℤ ↦ if a = 0 then (1 : Matrix (Fin T) (Fin T) ℂ) p q else 0 := by
    ext a; split_ifs with ha <;> simp [ha]
  rw [hterm, tsum_ite_eq]

/-- $T \times T$ polyphase alias phase matrix
$B(\theta)_{p, q} = \exp(i \theta (p - q))$ for $p, q \in \mathrm{Fin}\,T$. -/
@[expose] noncomputable def polyphasePhaseMatrix (T : ℕ) (θ : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun p q ↦ Complex.exp (Complex.I * (θ : ℂ) * ((p : ℤ) - (q : ℤ)))

theorem polyphasePhaseMatrix_def (T : ℕ) (θ : ℝ) :
    polyphasePhaseMatrix T θ =
      Matrix.of fun (p q : Fin T) ↦
        Complex.exp (Complex.I * (θ : ℂ) * ((p : ℤ) - (q : ℤ))) := rfl

@[simp, grind =] theorem polyphasePhaseMatrix_apply (T : ℕ) (θ : ℝ) (p q : Fin T) :
    polyphasePhaseMatrix T θ p q =
      Complex.exp (Complex.I * (θ : ℂ) * ((p : ℤ) - (q : ℤ))) := rfl

/-- Diagonal entries of `polyphasePhaseMatrix T θ` equal `1`. -/
theorem polyphasePhaseMatrix_apply_self (T : ℕ) (θ : ℝ) (p : Fin T) :
    polyphasePhaseMatrix T θ p p = 1 := by
  simp

/-- At angle $\theta = 0$, every entry of `polyphasePhaseMatrix T 0` equals $1$. -/
theorem polyphasePhaseMatrix_zero_right (T : ℕ) :
    polyphasePhaseMatrix T 0 = Matrix.of fun _ _ ↦ 1 := by
  ext p q; simp

/-- `polyphasePhaseMatrix T θ` is equal to its conjugate transpose. -/
@[simp] theorem conjTranspose_polyphasePhaseMatrix (T : ℕ) (θ : ℝ) :
    (polyphasePhaseMatrix T θ)ᴴ = polyphasePhaseMatrix T θ := by
  ext p q
  rw [Matrix.conjTranspose_apply, polyphasePhaseMatrix_apply, polyphasePhaseMatrix_apply,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  ring

/-- `polyphasePhaseMatrix T θ` is a Hermitian matrix. -/
theorem isHermitian_polyphasePhaseMatrix (T : ℕ) (θ : ℝ) :
    (polyphasePhaseMatrix T θ).IsHermitian :=
  conjTranspose_polyphasePhaseMatrix T θ

/-- Rank-one outer-product factorization $B(\theta) = v(\theta) v(\theta)^*$ of
`polyphasePhaseMatrix T θ`, where $v_p(\theta) = \exp(i \theta p)$. -/
theorem polyphasePhaseMatrix_eq_vecMulVec (T : ℕ) (θ : ℝ) :
    polyphasePhaseMatrix T θ =
      Matrix.vecMulVec (fun p : Fin T ↦ Complex.exp (Complex.I * (θ : ℂ) * (p : ℤ)))
        (star fun q : Fin T ↦ Complex.exp (Complex.I * (θ : ℂ) * (q : ℤ))) := by
  ext p q
  rw [polyphasePhaseMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  ring

/-- Scaled idempotence $B(\theta)^2 = T \cdot B(\theta)$ of `polyphasePhaseMatrix T θ`. -/
theorem polyphasePhaseMatrix_mul_self (T : ℕ) (θ : ℝ) :
    polyphasePhaseMatrix T θ * polyphasePhaseMatrix T θ = (T : ℂ) • polyphasePhaseMatrix T θ := by
  ext p q
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, polyphasePhaseMatrix_apply]
  have hconst : ∀ r : Fin T,
      polyphasePhaseMatrix T θ p r * polyphasePhaseMatrix T θ r q =
        Complex.exp (Complex.I * (θ : ℂ) * ((p : ℤ) - (q : ℤ))) := fun r ↦ by
    rw [polyphasePhaseMatrix_apply, polyphasePhaseMatrix_apply, ← Complex.exp_add]
    congr 1; ring
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `polyphasePhaseMatrix T θ` is positive semidefinite for every $T \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem posSemidef_polyphasePhaseMatrix (T : ℕ) (θ : ℝ) :
    (polyphasePhaseMatrix T θ).PosSemidef := by
  rw [polyphasePhaseMatrix_eq_vecMulVec]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Discrete Fourier roots-of-unity orthogonality over $\mathrm{Fin}\,T$:
$\sum_{r=0}^{T-1} \exp(2 \pi i r m / T)$ equals $T$ when $T \mid m$ and $0$ otherwise. -/
private lemma sum_exp_two_pi_mul_I_div_eq_ite {T : ℕ} (hT : 0 < T) (m : ℤ) :
    (∑ r : Fin T, Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℤ) * (m : ℂ) / (T : ℂ))) =
      if (T : ℤ) ∣ m then (T : ℂ) else 0 := by
  have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (T : ℂ))
  have hpow : ∀ r : ℕ,
      Complex.exp (2 * ↑Real.pi * Complex.I * ((r : ℤ) : ℂ) * (m : ℂ) / (T : ℂ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hsum : (∑ r : Fin T,
      Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℤ) * (m : ℂ) / (T : ℂ))) =
      ∑ r ∈ Finset.range T, ζ ^ r := by
    calc (∑ r : Fin T,
            Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℤ) * (m : ℂ) / (T : ℂ)))
        = ∑ r : Fin T, ζ ^ (r : ℕ) := Finset.sum_congr rfl fun r _ ↦ hpow r.val
      _ = ∑ r ∈ Finset.range T, ζ ^ r := Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r) T
  rw [hsum]
  split_ifs with hdiv
  · rcases hdiv with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      have hexp : 2 * ↑Real.pi * Complex.I * ↑((T : ℤ) * k) / (T : ℂ) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp [hTc]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζT : ζ ^ T = 1 := by
      rw [← hpow T]
      have hexp : 2 * ↑Real.pi * Complex.I * ((T : ℤ) : ℂ) * (m : ℂ) / (T : ℂ) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp [hTc]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmc : (m : ℂ) = ↑((T : ℤ) * k) := by
        have hk' : 2 * ↑Real.pi * Complex.I * (m : ℂ) =
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) * (T : ℂ) :=
          (div_eq_iff hTc).mp hk
        have hmul : (2 * ↑Real.pi * Complex.I) * (m : ℂ) =
            (2 * ↑Real.pi * Complex.I) * ((T : ℂ) * (k : ℂ)) := by
          linear_combination hk'
        have hm' : (m : ℂ) = (T : ℂ) * (k : ℂ) := mul_left_cancel₀ h2pi hmul
        simpa [Int.cast_mul, Int.cast_natCast] using hm'
      exact hdiv ⟨k, Int.cast_injective hmc⟩
    rw [geom_sum_eq hζ_ne, hζT, sub_self, zero_div]

/-- Alias-component polyphase representation theorem: for $T > 0$ and $h \in \ell^1(\mathbb{Z})$,
the $T \times T$ polyphase transfer matrix equals the $1 / T$-weighted average of the $T$
modulated scalar frequency responses $H(e^{i (\omega - 2 \pi r) / T})$ multiplied by the
Hermitian phase matrices `polyphasePhaseMatrix T ((ω - 2 * Real.pi * r) / T)`. -/
theorem matrixDtftResponse_polyphaseFilterMatrix {T : ℕ} (hT : 0 < T) {h : ℤ → ℂ}
    (hh : Summable fun n : ℤ ↦ ‖h n‖) (ω : ℝ) :
    matrixDtftResponse (polyphaseFilterMatrix T h) ω =
      ((T : ℂ)⁻¹) • ∑ r : Fin T,
        dtftResponse h ((ω - 2 * Real.pi * (r : ℝ)) / (T : ℝ)) •
          polyphasePhaseMatrix T ((ω - 2 * Real.pi * (r : ℝ)) / (T : ℝ)) := by
  have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  ext p q
  rw [matrixDtftResponse_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  set θ : Fin T → ℝ := fun r ↦ (ω - 2 * Real.pi * (r : ℝ)) / (T : ℝ)
  have hbranch : ∀ r : Fin T,
      (dtftResponse h (θ r) • polyphasePhaseMatrix T (θ r)) p q =
        ∑' n : ℤ, h n *
          Complex.exp (-Complex.I * (θ r : ℂ) * ((n : ℂ) - ((p : ℤ) - (q : ℤ)))) := by
    intro r
    rw [Matrix.smul_apply, smul_eq_mul, dtftResponse_apply, polyphasePhaseMatrix_apply,
      ← tsum_mul_right]
    congr 1; ext n
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hbranch_sum : ∀ r : Fin T,
      Summable fun n : ℤ ↦
        h n * Complex.exp (-Complex.I * (θ r : ℂ) * ((n : ℂ) - ((p : ℤ) - (q : ℤ)))) := by
    intro r
    refine Summable.of_norm ?_
    have hnorm1 : ∀ n : ℤ,
        ‖Complex.exp (-Complex.I * (θ r : ℂ) * ((n : ℂ) - ((p : ℤ) - (q : ℤ))))‖ = 1 := by
      intro n
      have harg : -Complex.I * (θ r : ℂ) * ((n : ℂ) - ((p : ℤ) - (q : ℤ))) =
          ↑(-(θ r * ((n : ℝ) - ((p : ℝ) - (q : ℝ))))) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simpa only [norm_mul, hnorm1, mul_one] using hh
  have hsum_eq : (∑ r : Fin T, (dtftResponse h (θ r) • polyphasePhaseMatrix T (θ r)) p q) =
      ∑ r : Fin T, ∑' n : ℤ, h n *
        Complex.exp (-Complex.I * (θ r : ℂ) * ((n : ℂ) - ((p : ℤ) - (q : ℤ)))) :=
    Finset.sum_congr rfl fun r _ ↦ hbranch r
  rw [hsum_eq, ← Summable.tsum_finsetSum (fun r _ ↦ hbranch_sum r)]
  have dinner : ∀ n : ℤ,
      (∑ r : Fin T,
        h n * Complex.exp (-Complex.I * (θ r : ℂ) * ((n : ℂ) - ((p : ℤ) - (q : ℤ))))) =
        if (T : ℤ) ∣ (n - (p : ℤ) + (q : ℤ)) then
          (T : ℂ) * (h n *
            Complex.exp (-Complex.I * (ω : ℂ) * ((n - (p : ℤ) + (q : ℤ) : ℤ) : ℂ) / (T : ℂ)))
        else 0 := by
    intro n
    set m : ℤ := n - (p : ℤ) + (q : ℤ)
    have hsplit : ∀ r : Fin T,
        h n * Complex.exp (-Complex.I * (θ r : ℂ) * ((n : ℂ) - ((p : ℤ) - (q : ℤ)))) =
          (h n * Complex.exp (-Complex.I * (ω : ℂ) * (m : ℂ) / (T : ℂ))) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℤ) * (m : ℂ) / (T : ℂ)) := by
      intro r
      rw [mul_assoc (h n), ← Complex.exp_add]
      congr 2
      simp only [θ, m]
      push_cast
      field_simp [hTc]
      ring
    simp only [hsplit, ← Finset.mul_sum, sum_exp_two_pi_mul_I_div_eq_ite hT m]
    split_ifs <;> ring
  simp only [dinner, ← tsum_mul_left]
  set g : ℤ → ℂ := fun n ↦
    if (T : ℤ) ∣ (n - (p : ℤ) + (q : ℤ)) then
      (T : ℂ)⁻¹ * ((T : ℂ) * (h n *
        Complex.exp (-Complex.I * (ω : ℂ) * ((n - (p : ℤ) + (q : ℤ) : ℤ) : ℂ) / (T : ℂ))))
    else 0
  have hmul_in : (fun n : ℤ ↦ (T : ℂ)⁻¹ *
      if (T : ℤ) ∣ (n - (p : ℤ) + (q : ℤ)) then
        (T : ℂ) * (h n *
          Complex.exp (-Complex.I * (ω : ℂ) * ((n - (p : ℤ) + (q : ℤ) : ℤ) : ℂ) / (T : ℂ)))
      else 0) = g := by
    ext n
    simp only [g]
    split_ifs <;> simp
  simp only [hmul_in]
  let ι : ℤ → ℤ := fun a ↦ a * (T : ℤ) + (p : ℤ) - (q : ℤ)
  have hι_inj : Function.Injective ι := polyphaseShift_injective hT p q
  have hsupp : Function.support g ⊆ Set.range ι := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [g] at hn
    split_ifs at hn with hdiv
    · rcases hdiv with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      simp only [ι]
      linarith
    · exact absurd rfl hn
  rw [← hι_inj.tsum_eq hsupp]
  congr 1; ext a
  have hsub : ι a - (p : ℤ) + (q : ℤ) = a * (T : ℤ) := by simp only [ι]; ring
  have hdiva : (T : ℤ) ∣ a * (T : ℤ) := dvd_mul_left _ _
  simp only [g, hsub, hdiva, ↓reduceIte, polyphaseFilterMatrix_apply, ι]
  rw [inv_mul_cancel_left₀ hTc]
  congr 2
  push_cast
  field_simp [hTc]

/-! ### 4. $T = 1$ specialization and $T = 2$ single-branch sharpness witness -/

/-- For $T = 1$, the single entry of `matrixDtftResponse (polyphaseFilterMatrix 1 h) ω` coincides
with `dtftResponse h ω`. -/
theorem matrixDtftResponse_polyphaseFilterMatrix_one_apply (h : ℤ → ℂ) (ω : ℝ) :
    matrixDtftResponse (polyphaseFilterMatrix 1 h) ω 0 0 = dtftResponse h ω := by
  simp [matrixDtftResponse_apply, dtftResponse_apply]

/-- For $T = 1$, `matrixDtftResponse (polyphaseFilterMatrix 1 h) ω` equals `dtftResponse h ω • 1`.
-/
theorem matrixDtftResponse_polyphaseFilterMatrix_one (h : ℤ → ℂ) (ω : ℝ) :
    matrixDtftResponse (polyphaseFilterMatrix 1 h) ω = dtftResponse h ω • 1 := by
  ext p q
  fin_cases p
  fin_cases q
  simp

/-- The blocked polyphase transfer matrix of the scalar unit impulse is the $T \times T$ identity
matrix at every frequency $\omega \in \mathbb{R}$. -/
theorem matrixDtftResponse_polyphaseFilterMatrix_ite_zero (T : ℕ) (ω : ℝ) :
    matrixDtftResponse (polyphaseFilterMatrix T (fun n ↦ if n = 0 then 1 else 0)) ω = 1 := by
  have heq : polyphaseFilterMatrix T (fun n ↦ if n = 0 then (1 : ℂ) else 0) =
      fun a ↦ if a = 0 then (1 : Matrix (Fin T) (Fin T) ℂ) else 0 := by
    ext a p q
    rw [polyphaseFilterMatrix_ite_zero]
  rw [heq, matrixDtftResponse_ite_zero]

/-- At $T = 2$ and $\omega = 0$, the polyphase transfer matrix of the scalar unit impulse equals
the $2 \times 2$ identity matrix. -/
theorem matrixDtftResponse_polyphaseFilterMatrix_two_ite_zero :
    matrixDtftResponse (polyphaseFilterMatrix 2 (fun n ↦ if n = 0 then 1 else 0)) 0 = 1 :=
  matrixDtftResponse_polyphaseFilterMatrix_ite_zero 2 0

/-- Sharpness of the multi-branch average in `matrixDtftResponse_polyphaseFilterMatrix`: at $T = 2$
and $\omega = 0$ for the unit-impulse filter, omitting the $r = 1$ alias branch leaves a nonzero
$(0, 1)$ off-diagonal entry $1 \neq 0$. -/
theorem matrixDtftResponse_polyphaseFilterMatrix_two_ne_single_branch :
    matrixDtftResponse (polyphaseFilterMatrix 2 (fun n ↦ if n = 0 then 1 else 0)) 0 ≠
      dtftResponse (fun n ↦ if n = 0 then 1 else 0) 0 • polyphasePhaseMatrix 2 0 := by
  rw [matrixDtftResponse_polyphaseFilterMatrix_two_ite_zero, dtftResponse_ite_zero, one_smul]
  intro hmat
  have hentry := congr_fun (congr_fun hmat 0) 1
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  simp [Matrix.one_apply_ne h01] at hentry

end ProbabilityTheory
