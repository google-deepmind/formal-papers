module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Linear Feedback Shift Registers and the Berlekamp–Massey Algorithm

This module develops linear feedback shift register (LFSR) generators and the iterative
Berlekamp–Massey synthesis algorithm over arbitrary fields, together with Massey's validity,
minimality, and uniqueness theorems:

1. **LFSR generators**: defines `InformationTheory.IsLFSRGenerator` for connection polynomials
   $\Lambda(X) \in F[X]$ and register lengths $L \in \mathbb{N}$ generating prefixes
   $(S_0, \dots, S_{N-1})$, together with prefix monotonicity and base cases.
2. **Berlekamp–Massey iteration**: defines `InformationTheory.BMState`,
   `InformationTheory.BMState.init`, `InformationTheory.BMState.discrepancy`,
   `InformationTheory.BMState.step`, `InformationTheory.berlekampMasseyRun`, and
   `InformationTheory.berlekampMasseyDisc`.
3. **Massey's fundamental theorems**: proves `InformationTheory.berlekampMasseyRun_lfsrLen_le`
   ($L_N \le N$), `InformationTheory.berlekampMasseyRun_isLFSRGenerator` ($(\Lambda^{(N)}, L_N)$
   generates $(S_0, \dots, S_{N-1})$), `InformationTheory.berlekampMasseyRun_minimal`
   ($L_N \le \tilde{L}$ for every generator $(\tilde{\Lambda}, \tilde{L})$),
   `InformationTheory.eq_connPoly_of_isLFSRGenerator_of_two_mul_le` (uniqueness of a minimal LFSR
   generator when $2 L \le N$),
   `InformationTheory.berlekampMasseyDisc_eq_zero_of_isLFSRGenerator` (vanishing discrepancies
   $d_k = 0$ for $2 L \le k < M$), and the inductive invariant accessors
   `InformationTheory.berlekampMasseyRun_prevDisc_ne`,
   `InformationTheory.berlekampMasseyRun_shift_pos`, and
   `InformationTheory.berlekampMasseyRun_prev_spec`.
4. **Concrete witnesses over `ZMod 2`**: certifies recovery of the period-$3$ Fibonacci LFSR
   connection polynomial $1 + X + X^2$ of minimal length $2$ at prefix length $N = 4$, vanishing
   of subsequent discrepancies, non-recovery at $N = 1$, and a counterexample showing sharpness of
   the minimality condition in Massey's uniqueness theorem (since non-minimal generators such
   as $\Lambda(X) = 1 + X^2$, $L = 2$ for the constant sequence $S_k = 1$ at $N = 4$ satisfy
   $2 L \le N$ yet do not equal the minimal Berlekamp–Massey output).

## Main declarations

* `InformationTheory.IsLFSRGenerator`, `InformationTheory.isLFSRGenerator_def`,
  `InformationTheory.isLFSRGenerator_iff`, `InformationTheory.IsLFSRGenerator.mono`,
  `InformationTheory.IsLFSRGenerator.zero`: LFSR prefix generators and basic properties.
* `InformationTheory.BMState`, `InformationTheory.BMState.init`,
  `InformationTheory.BMState.discrepancy`, `InformationTheory.BMState.step`,
  `InformationTheory.berlekampMasseyRun`, `InformationTheory.berlekampMasseyDisc`:
  Berlekamp–Massey state, discrepancy, transition step, and iterative run.
* `InformationTheory.berlekampMasseyRun_lfsrLen_le`,
  `InformationTheory.berlekampMasseyRun_isLFSRGenerator`,
  `InformationTheory.berlekampMasseyRun_minimal`,
  `InformationTheory.eq_connPoly_of_isLFSRGenerator_of_two_mul_le`,
  `InformationTheory.berlekampMasseyDisc_eq_zero_of_isLFSRGenerator`,
  `InformationTheory.berlekampMasseyRun_prevDisc_ne`,
  `InformationTheory.berlekampMasseyRun_shift_pos`,
  `InformationTheory.berlekampMasseyRun_prev_spec`: Massey's validity, minimality, uniqueness,
  discrepancy-vanishing, and state-invariant theorems.

## References

* Hong-fu Chou, *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault
  Probability*, arXiv:2306.08533 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace InformationTheory

open Polynomial
/-! ### 1. LFSR Generators -/

section LFSRGenerator

/-- A pair `(Λ, L)` of a connection polynomial `Λ : F[X]` and register length `L : ℕ` is an
*LFSR generator* for the length-`N` prefix `(S 0, …, S (N - 1))` of `S : ℕ → F` if `Λ.coeff 0 = 1`,
`Λ.natDegree ≤ L`, and $\sum_{i=0}^{L} \Lambda_i S_{k - i} = 0$ for every `L ≤ k < N`. -/
def IsLFSRGenerator {F : Type*} [Semiring F] (S : ℕ → F) (N : ℕ) (Λ : F[X]) (L : ℕ) :
    Prop :=
  Λ.coeff 0 = 1 ∧ Λ.natDegree ≤ L ∧
    ∀ k, L ≤ k → k < N → ∑ i ∈ Finset.range (L + 1), Λ.coeff i * S (k - i) = 0

/-- Definitional equality unfolding `IsLFSRGenerator`. -/
theorem isLFSRGenerator_def {F : Type*} [Semiring F] (S : ℕ → F) (N : ℕ) (Λ : F[X]) (L : ℕ) :
    IsLFSRGenerator S N Λ L =
      (Λ.coeff 0 = 1 ∧ Λ.natDegree ≤ L ∧
        ∀ k, L ≤ k → k < N → ∑ i ∈ Finset.range (L + 1), Λ.coeff i * S (k - i) = 0) :=
  rfl

/-- Logical equivalence unfolding `IsLFSRGenerator`. -/
@[simp, grind =]
theorem isLFSRGenerator_iff {F : Type*} [Semiring F] {S : ℕ → F} {N : ℕ} {Λ : F[X]} {L : ℕ} :
    IsLFSRGenerator S N Λ L ↔
      Λ.coeff 0 = 1 ∧ Λ.natDegree ≤ L ∧
        ∀ k, L ≤ k → k < N → ∑ i ∈ Finset.range (L + 1), Λ.coeff i * S (k - i) = 0 :=
  Iff.rfl

/-- An LFSR generator for a prefix of length `N` also generates every shorter prefix `M ≤ N`. -/
theorem IsLFSRGenerator.mono {F : Type*} [Semiring F] {S : ℕ → F} {M N : ℕ} {Λ : F[X]} {L : ℕ}
    (hMN : M ≤ N) (h : IsLFSRGenerator S N Λ L) : IsLFSRGenerator S M Λ L :=
  ⟨h.1, h.2.1, fun k hkL hkM ↦ h.2.2 k hkL (lt_of_lt_of_le hkM hMN)⟩

/-- The trivial pair `(1, 0)` is an LFSR generator for the empty prefix of length `0`. -/
theorem IsLFSRGenerator.zero {F : Type*} [Semiring F] (S : ℕ → F) :
    IsLFSRGenerator S 0 1 0 :=
  ⟨by simp, by simp, fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩

/-- The trivial pair `(1, 0)` generates the identically zero sequence of any prefix length `N`. -/
theorem isLFSRGenerator_zero_seq {F : Type*} [Semiring F] (N : ℕ) :
    IsLFSRGenerator (0 : ℕ → F) N 1 0 :=
  ⟨by simp, by simp, fun k _ _ ↦ by simp⟩

/-- The trivial polynomial `1` with register length `N` vacuously generates any length-`N`
prefix. -/
theorem isLFSRGenerator_self {F : Type*} [Semiring F] (S : ℕ → F) (N : ℕ) :
    IsLFSRGenerator S N 1 N :=
  ⟨by simp, by simp, fun k hkN hk ↦ absurd hk (not_lt_of_ge hkN)⟩

/-- Coefficients of an LFSR generator `(Λ, L)` vanish above index `L`. -/
theorem IsLFSRGenerator.coeff_eq_zero {F : Type*} [Semiring F] {S : ℕ → F} {N : ℕ} {Λ : F[X]}
    {L i : ℕ} (h : IsLFSRGenerator S N Λ L) (hi : L < i) : Λ.coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.2.1 hi)

end LFSRGenerator

/-! ### 2. Berlekamp–Massey State and Iteration -/

section BerlekampMasseyState

/-- State of the iterative Berlekamp–Massey shift-register synthesis algorithm over a semiring
`F`. -/
@[ext]
structure BMState (F : Type*) [Semiring F] where
  /-- Current connection polynomial $\Lambda^{(k)}(X)$. -/
  connPoly : F[X]
  /-- Previous connection polynomial $B^{(k)}(X)$ at the last register-length update. -/
  prevPoly : F[X]
  /-- Current LFSR register length $L_k$. -/
  lfsrLen : ℕ
  /-- Number of steps $m_k$ elapsed since the last register-length update. -/
  shift : ℕ
  /-- Nonzero discrepancy $b_k$ at the last register-length update. -/
  prevDisc : F

/-- Initial state `(1, 1, 0, 1, 1)` of the Berlekamp–Massey iteration. -/
def BMState.init (F : Type*) [Semiring F] : BMState F :=
  ⟨1, 1, 0, 1, 1⟩

/-- Definitional equality unfolding `BMState.init`. -/
theorem BMState.init_def (F : Type*) [Semiring F] :
    BMState.init F = ⟨1, 1, 0, 1, 1⟩ :=
  rfl

/-- The initial connection polynomial is `1`. -/
@[simp, grind =]
theorem BMState.init_connPoly (F : Type*) [Semiring F] :
    (BMState.init F).connPoly = 1 :=
  rfl

/-- The initial previous polynomial is `1`. -/
@[simp, grind =]
theorem BMState.init_prevPoly (F : Type*) [Semiring F] :
    (BMState.init F).prevPoly = 1 :=
  rfl

/-- The initial LFSR length is `0`. -/
@[simp, grind =]
theorem BMState.init_lfsrLen (F : Type*) [Semiring F] :
    (BMState.init F).lfsrLen = 0 :=
  rfl

/-- The initial shift counter is `1`. -/
@[simp, grind =]
theorem BMState.init_shift (F : Type*) [Semiring F] :
    (BMState.init F).shift = 1 :=
  rfl

/-- The initial previous discrepancy is `1`. -/
@[simp, grind =]
theorem BMState.init_prevDisc (F : Type*) [Semiring F] :
    (BMState.init F).prevDisc = 1 :=
  rfl

/-- Discrepancy $\sum_{i=0}^{L} \Lambda_i S_{k - i}$ of a Berlekamp–Massey state at index `k`. -/
def BMState.discrepancy {F : Type*} [Semiring F] (S : ℕ → F) (k : ℕ) (st : BMState F) : F :=
  ∑ i ∈ Finset.range (st.lfsrLen + 1), st.connPoly.coeff i * S (k - i)

/-- Definitional equality unfolding `BMState.discrepancy`. -/
theorem BMState.discrepancy_def {F : Type*} [Semiring F] (S : ℕ → F) (k : ℕ) (st : BMState F) :
    st.discrepancy S k =
      ∑ i ∈ Finset.range (st.lfsrLen + 1), st.connPoly.coeff i * S (k - i) :=
  rfl

/-- At the initial state `BMState.init F`, the discrepancy at index `k` equals `S k`. -/
@[simp, grind =]
theorem BMState.discrepancy_init {F : Type*} [Semiring F] (S : ℕ → F) (k : ℕ) :
    (BMState.init F).discrepancy S k = S k := by
  simp [BMState.discrepancy_def]

/-- Single transition step of the Berlekamp–Massey iteration at index `k` over a field `F`. -/
def BMState.step {F : Type*} [Field F] (S : ℕ → F) (k : ℕ) (st : BMState F) : BMState F :=
  let _ := Classical.propDecidable
  let d := st.discrepancy S k
  if d = 0 then
    { st with shift := st.shift + 1 }
  else
    let nextPoly :=
      st.connPoly - Polynomial.C (d / st.prevDisc) * (Polynomial.X ^ st.shift * st.prevPoly)
    if 2 * st.lfsrLen ≤ k then
      ⟨nextPoly, st.connPoly, k + 1 - st.lfsrLen, 1, d⟩
    else
      { st with connPoly := nextPoly, shift := st.shift + 1 }

/-- Definitional equality unfolding `BMState.step`. -/
theorem BMState.step_def {F : Type*} [Field F] (S : ℕ → F) (k : ℕ) (st : BMState F) :
    st.step S k =
      let _ := Classical.propDecidable
      let d := st.discrepancy S k
      if d = 0 then
        { st with shift := st.shift + 1 }
      else
        let nextPoly :=
          st.connPoly - Polynomial.C (d / st.prevDisc) * (Polynomial.X ^ st.shift * st.prevPoly)
        if 2 * st.lfsrLen ≤ k then
          ⟨nextPoly, st.connPoly, k + 1 - st.lfsrLen, 1, d⟩
        else
          { st with connPoly := nextPoly, shift := st.shift + 1 } :=
  rfl

/-- Transition of `BMState.step` when the current discrepancy vanishes. -/
@[simp, grind =]
theorem BMState.step_of_discrepancy_eq_zero {F : Type*} [Field F] {S : ℕ → F} {k : ℕ}
    {st : BMState F} (hd : st.discrepancy S k = 0) :
    st.step S k = { st with shift := st.shift + 1 } := by
  classical
  simp [BMState.step_def, hd]

/-- Transition of `BMState.step` when the current discrepancy is nonzero and
`2 * st.lfsrLen ≤ k`. -/
@[simp, grind =]
theorem BMState.step_of_discrepancy_ne_zero_of_le {F : Type*} [Field F] {S : ℕ → F} {k : ℕ}
    {st : BMState F} (hd : st.discrepancy S k ≠ 0) (hk : 2 * st.lfsrLen ≤ k) :
    st.step S k =
      ⟨st.connPoly -
          Polynomial.C (st.discrepancy S k / st.prevDisc) *
            (Polynomial.X ^ st.shift * st.prevPoly),
        st.connPoly, k + 1 - st.lfsrLen, 1, st.discrepancy S k⟩ := by
  classical
  simp [BMState.step_def, hd, hk]

/-- Transition of `BMState.step` when the current discrepancy is nonzero and
`k < 2 * st.lfsrLen`. -/
@[simp, grind =]
theorem BMState.step_of_discrepancy_ne_zero_of_lt {F : Type*} [Field F] {S : ℕ → F} {k : ℕ}
    {st : BMState F} (hd : st.discrepancy S k ≠ 0) (hk : k < 2 * st.lfsrLen) :
    st.step S k =
      { st with
        connPoly :=
          st.connPoly -
            Polynomial.C (st.discrepancy S k / st.prevDisc) *
              (Polynomial.X ^ st.shift * st.prevPoly)
        shift := st.shift + 1 } := by
  classical
  have hnot : ¬ 2 * st.lfsrLen ≤ k := Nat.not_le_of_gt hk
  simp [BMState.step_def, hd, hnot]

/-- State of the Berlekamp–Massey iteration after processing `N` symbols `(S 0, …, S (N - 1))`.
-/
def berlekampMasseyRun {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) : BMState F :=
  Nat.rec (BMState.init F) (fun k st ↦ st.step S k) N

/-- Definitional equality unfolding `berlekampMasseyRun`. -/
theorem berlekampMasseyRun_def {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) :
    berlekampMasseyRun S N = Nat.rec (BMState.init F) (fun k st ↦ st.step S k) N :=
  rfl

/-- At step `0`, `berlekampMasseyRun` returns `BMState.init F`. -/
@[simp, grind =]
theorem berlekampMasseyRun_zero {F : Type*} [Field F] (S : ℕ → F) :
    berlekampMasseyRun S 0 = BMState.init F :=
  rfl

/-- At step `k + 1`, `berlekampMasseyRun` applies `BMState.step` to the state at step `k`. -/
@[simp, grind =]
theorem berlekampMasseyRun_succ {F : Type*} [Field F] (S : ℕ → F) (k : ℕ) :
    berlekampMasseyRun S (k + 1) = (berlekampMasseyRun S k).step S k :=
  rfl

/-- Discrepancy $d_k$ at step `k` of the Berlekamp–Massey iteration on `S`. -/
def berlekampMasseyDisc {F : Type*} [Field F] (S : ℕ → F) (k : ℕ) : F :=
  (berlekampMasseyRun S k).discrepancy S k

/-- Definitional equality unfolding `berlekampMasseyDisc`. -/
theorem berlekampMasseyDisc_def {F : Type*} [Field F] (S : ℕ → F) (k : ℕ) :
    berlekampMasseyDisc S k = (berlekampMasseyRun S k).discrepancy S k :=
  rfl

/-- At step `0`, the Berlekamp–Massey discrepancy equals `S 0`. -/
@[simp, grind =]
theorem berlekampMasseyDisc_zero {F : Type*} [Field F] (S : ℕ → F) :
    berlekampMasseyDisc S 0 = S 0 := by
  simp [berlekampMasseyDisc_def]

end BerlekampMasseyState

/-! ### 3. Massey's Validity, Minimality, and Uniqueness Theorems -/

section MasseyFundamental

private lemma sum_range_eq_of_natDegree_le {F : Type*} [Semiring F] {P : F[X]} {L M : ℕ}
    (hdeg : P.natDegree ≤ L) (hLM : L ≤ M) (f : ℕ → F) :
    ∑ i ∈ Finset.range (M + 1), P.coeff i * f i =
      ∑ i ∈ Finset.range (L + 1), P.coeff i * f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLM
  rw [show L + d + 1 = (L + 1) + d by omega, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range d, P.coeff (L + 1 + x) * f (L + 1 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hzero, add_zero]

private lemma sum_shifted_poly_mul {F : Type*} [Semiring F] (S : ℕ → F) (B : F[X])
    {m L_B M : ℕ} (k : ℕ) (hdeg : B.natDegree ≤ L_B) (hM : m + L_B ≤ M) :
    ∑ i ∈ Finset.range (M + 1), (Polynomial.X ^ m * B).coeff i * S (k - i) =
      ∑ j ∈ Finset.range (L_B + 1), B.coeff j * S (k - m - j) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ M + 1)
  rw [hr, Finset.sum_range_add]
  have hhead :
      ∑ i ∈ Finset.range m, (Polynomial.X ^ m * B).coeff i * S (k - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hmi
      · exfalso; have := Finset.mem_range.mp hi; omega
      · exact zero_mul _
  rw [hhead, zero_add]
  have hcongr :
      ∑ j ∈ Finset.range r, (Polynomial.X ^ m * B).coeff (m + j) * S (k - (m + j)) =
        ∑ j ∈ Finset.range r, B.coeff j * S (k - m - j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hmj
      · rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
      · exfalso; omega
  rw [hcongr, show r = (L_B + 1) + (r - (L_B + 1)) by omega, Finset.sum_range_add]
  have htail :
      ∑ x ∈ Finset.range (r - (L_B + 1)),
          B.coeff (L_B + 1 + x) * S (k - m - (L_B + 1 + x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [htail, add_zero]

private structure BMInvariant {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) (st : BMState F) :
    Prop where
  len_le : st.lfsrLen ≤ N
  gen : IsLFSRGenerator S N st.connPoly st.lfsrLen
  prevDisc_ne : st.prevDisc ≠ 0
  shift_pos : 1 ≤ st.shift
  prev_spec :
    (st.lfsrLen = 0 ∧ st.prevPoly = 1 ∧ st.shift = N + 1 ∧ st.prevDisc = 1 ∧
      ∀ j < N, S j = 0) ∨
    (0 < st.lfsrLen ∧ st.shift ≤ N ∧
      st.shift + st.lfsrLen ≤ N + 1 ∧
      st.prevPoly = (berlekampMasseyRun S (N - st.shift)).connPoly ∧
      N + 1 - st.shift - st.lfsrLen = (berlekampMasseyRun S (N - st.shift)).lfsrLen ∧
      2 * (N + 1 - st.shift - st.lfsrLen) ≤ N - st.shift ∧
      IsLFSRGenerator S (N - st.shift) st.prevPoly (N + 1 - st.shift - st.lfsrLen) ∧
      st.prevDisc = berlekampMasseyDisc S (N - st.shift))

private lemma nextPoly_isLFSRGenerator {F : Type*} [Field F] {S : ℕ → F} {N L' : ℕ}
    {st : BMState F} (ih : BMInvariant S N st) (hL_le : st.lfsrLen ≤ L')
    (hNL_le : N + 1 - st.lfsrLen ≤ L') :
    IsLFSRGenerator S (N + 1)
      (st.connPoly -
        Polynomial.C (st.discrepancy S N / st.prevDisc) *
          (Polynomial.X ^ st.shift * st.prevPoly))
      L' := by
  set d := st.discrepancy S N
  set c := d / st.prevDisc
  set nextPoly := st.connPoly - Polynomial.C c * (Polynomial.X ^ st.shift * st.prevPoly)
  have hcoeff0 : nextPoly.coeff 0 = 1 := by
    have hpos : 1 ≤ st.shift := ih.shift_pos
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h0
    · exfalso; omega
    · rw [mul_zero, sub_zero, ih.gen.1]
  have hdeg : nextPoly.natDegree ≤ L' := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_trans ih.gen.2.1 hL_le) ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    rcases ih.prev_spec with ⟨hL0, hB1, hsh, _, _⟩ | ⟨_, _, _, _, _, _, hBgen, _⟩
    · rw [hB1, Polynomial.natDegree_one, add_zero, hsh]; omega
    · have hBdeg : st.prevPoly.natDegree ≤ N + 1 - st.shift - st.lfsrLen := hBgen.2.1
      omega
  refine ⟨hcoeff0, hdeg, fun k hkL hkN ↦ ?_⟩
  rcases ih.prev_spec with ⟨hL0, _, _, _, _⟩ |
      ⟨_, hshN, hsum, hB, hLprev, _, hBgen, hb⟩
  · have : L' = N + 1 := by omega
    omega
  · set Lprev := N + 1 - st.shift - st.lfsrLen
    have hM : st.shift + Lprev ≤ L' := by omega
    have hsub :
        ∑ i ∈ Finset.range (L' + 1), nextPoly.coeff i * S (k - i) =
          (∑ i ∈ Finset.range (L' + 1), st.connPoly.coeff i * S (k - i)) -
            c * ∑ i ∈ Finset.range (L' + 1),
              (Polynomial.X ^ st.shift * st.prevPoly).coeff i * S (k - i) := by
      simp only [nextPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_mul,
        Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
    rw [hsub, sum_range_eq_of_natDegree_le ih.gen.2.1 hL_le,
      sum_shifted_poly_mul S st.prevPoly k hBgen.2.1 hM]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkN with hkN' | hk_eq
    · have h1 : ∑ i ∈ Finset.range (st.lfsrLen + 1), st.connPoly.coeff i * S (k - i) = 0 :=
        ih.gen.2.2 k (by omega) hkN'
      have h2 : ∑ j ∈ Finset.range (Lprev + 1), st.prevPoly.coeff j * S (k - st.shift - j) = 0 :=
        hBgen.2.2 (k - st.shift) (by omega) (by omega)
      rw [h1, h2, mul_zero, sub_zero]
    · subst hk_eq
      have h1 : ∑ i ∈ Finset.range (st.lfsrLen + 1), st.connPoly.coeff i * S (k - i) = d := rfl
      have h2 : ∑ j ∈ Finset.range (Lprev + 1), st.prevPoly.coeff j * S (k - st.shift - j) =
          st.prevDisc := by
        rw [hb, berlekampMasseyDisc_def, BMState.discrepancy_def, ← hB, ← hLprev]
      rw [h1, h2, div_mul_cancel₀ d ih.prevDisc_ne, sub_self]

private lemma bmInvariant_run {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) :
    BMInvariant S N (berlekampMasseyRun S N) := by
  induction N with
  | zero =>
    refine ⟨le_rfl, IsLFSRGenerator.zero S, one_ne_zero, le_rfl, Or.inl ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ N ih =>
    rw [berlekampMasseyRun_succ]
    set st := berlekampMasseyRun S N
    let d := st.discrepancy S N
    by_cases hd : d = 0
    · rw [BMState.step_of_discrepancy_eq_zero hd]
      have hgen : IsLFSRGenerator S (N + 1) st.connPoly st.lfsrLen := by
        refine ⟨ih.gen.1, ih.gen.2.1, fun k hkL hkN ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkN with hkN' | rfl
        · exact ih.gen.2.2 k hkL hkN'
        · simpa [d, BMState.discrepancy_def] using hd
      refine ⟨Nat.le_succ_of_le ih.len_le, hgen, ih.prevDisc_ne, by dsimp only; omega, ?_⟩
      rcases ih.prev_spec with ⟨hL0, hB1, hsh, hb1, hS0⟩ |
          ⟨hLpos, hshN, hsum, hB, hLprev, h2L, hBgen, hb⟩
      · refine Or.inl ⟨hL0, hB1, by dsimp only; omega, hb1, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hS0 j hj'
        · simpa [d, BMState.discrepancy_def, hL0, ih.gen.1] using hd
      · refine Or.inr ⟨hLpos, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [show N + 1 - (st.shift + 1) = N - st.shift by omega,
            show N + 1 + 1 - (st.shift + 1) - st.lfsrLen =
              N + 1 - st.shift - st.lfsrLen by omega]
        · exact hB
        · exact hLprev
        · exact h2L
        · exact hBgen
        · exact hb
    · by_cases h2L : 2 * st.lfsrLen ≤ N
      · rw [BMState.step_of_discrepancy_ne_zero_of_le hd h2L]
        have hgen := nextPoly_isLFSRGenerator ih (by omega) le_rfl
        have hlen_le := ih.len_le
        refine ⟨by dsimp only; omega, hgen, hd, le_rfl, Or.inr ⟨by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
          dsimp only
        · simp [st]
        · rw [show N + 1 - 1 = N by omega, show N + 1 + 1 - 1 - (N + 1 - st.lfsrLen) = st.lfsrLen
            by omega]
        · omega
        · rw [show N + 1 - 1 = N by omega, show N + 1 + 1 - 1 - (N + 1 - st.lfsrLen) = st.lfsrLen
            by omega]
          exact ih.gen
        · simp [berlekampMasseyDisc_def, st]
      · have hlt : N < 2 * st.lfsrLen := Nat.lt_of_not_le h2L
        rw [BMState.step_of_discrepancy_ne_zero_of_lt hd hlt]
        have hgen := nextPoly_isLFSRGenerator ih le_rfl (by omega)
        rcases ih.prev_spec with ⟨hL0, _, _, _, _⟩ |
            ⟨hLpos, hshN, hsum, hB, hLprev, h2Lprev, hBgen, hb⟩
        · exfalso; omega
        · refine ⟨Nat.le_succ_of_le ih.len_le, hgen, ih.prevDisc_ne, by dsimp only; omega,
            Or.inr ⟨hLpos, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
            simp only [show N + 1 - (st.shift + 1) = N - st.shift by omega,
              show N + 1 + 1 - (st.shift + 1) - st.lfsrLen =
                N + 1 - st.shift - st.lfsrLen by omega]
          · exact hB
          · exact hLprev
          · exact h2Lprev
          · exact hBgen
          · exact hb

/-- At every step `N`, the Berlekamp–Massey LFSR length satisfies `L_N ≤ N`. -/
theorem berlekampMasseyRun_lfsrLen_le {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) :
    (berlekampMasseyRun S N).lfsrLen ≤ N :=
  (bmInvariant_run S N).len_le

/-- At every step `N`, `(berlekampMasseyRun S N).connPoly` and `(berlekampMasseyRun S N).lfsrLen`
form an LFSR generator for `(S 0, …, S (N - 1))`. -/
theorem berlekampMasseyRun_isLFSRGenerator {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) :
    IsLFSRGenerator S N (berlekampMasseyRun S N).connPoly (berlekampMasseyRun S N).lfsrLen :=
  (bmInvariant_run S N).gen

/-- Minimality of the Berlekamp–Massey LFSR length: for every LFSR generator `(Λ, L)` of
`(S 0, …, S (N - 1))`, `(berlekampMasseyRun S N).lfsrLen ≤ L`. -/
theorem berlekampMasseyRun_minimal {F : Type*} [Field F] {S : ℕ → F} {N : ℕ} {Λ : F[X]}
    {L : ℕ} (h : IsLFSRGenerator S N Λ L) :
    (berlekampMasseyRun S N).lfsrLen ≤ L := by
  induction N generalizing Λ L with
  | zero => simp
  | succ N ih =>
    have ihN : (berlekampMasseyRun S N).lfsrLen ≤ L := ih (h.mono (Nat.le_succ N))
    rw [berlekampMasseyRun_succ]
    set st := berlekampMasseyRun S N
    set d := st.discrepancy S N
    by_cases hd : d = 0
    · rw [BMState.step_of_discrepancy_eq_zero hd]
      exact ihN
    · by_cases h2L : 2 * st.lfsrLen ≤ N
      · rw [BMState.step_of_discrepancy_ne_zero_of_le hd h2L]
        dsimp only
        by_contra! hlt
        have hsum_le : st.lfsrLen + L ≤ N := by omega
        have hgenN := berlekampMasseyRun_isLFSRGenerator S N
        have hway1 :
            ∑ p ∈ Finset.range (L + 1),
              ∑ i ∈ Finset.range (st.lfsrLen + 1),
                Λ.coeff p * st.connPoly.coeff i * S (N - p - i) = d := by
          rw [Finset.sum_range_succ']
          have hrest :
              ∑ x ∈ Finset.range L,
                ∑ i ∈ Finset.range (st.lfsrLen + 1),
                  Λ.coeff (x + 1) * st.connPoly.coeff i * S (N - (x + 1) - i) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hxL : x < L := Finset.mem_range.mp hx
            have hle_sub : (berlekampMasseyRun S N).lfsrLen ≤ N - (x + 1) := by
              change st.lfsrLen ≤ N - (x + 1); omega
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum, hgenN.2.2 (N - (x + 1)) hle_sub (by omega), mul_zero]
          have hp0 :
              ∑ i ∈ Finset.range (st.lfsrLen + 1),
                Λ.coeff 0 * st.connPoly.coeff i * S (N - 0 - i) = d := by
            simp only [h.1, one_mul, Nat.sub_zero]; rfl
          rw [hrest, zero_add, hp0]
        have hway2 :
            ∑ p ∈ Finset.range (L + 1),
              ∑ i ∈ Finset.range (st.lfsrLen + 1),
                Λ.coeff p * st.connPoly.coeff i * S (N - p - i) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hiL : i < st.lfsrLen + 1 := Finset.mem_range.mp hi
          have hcongr :
              ∑ p ∈ Finset.range (L + 1),
                Λ.coeff p * st.connPoly.coeff i * S (N - p - i) =
                st.connPoly.coeff i * ∑ p ∈ Finset.range (L + 1), Λ.coeff p * S (N - i - p) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hpL : p < L + 1 := Finset.mem_range.mp hp
            rw [show N - p - i = N - i - p by omega]
            ring
          rw [hcongr, h.2.2 (N - i) (by omega) (by omega), mul_zero]
        exact hd (hway1.symm.trans hway2)
      · rw [BMState.step_of_discrepancy_ne_zero_of_lt hd (Nat.lt_of_not_le h2L)]
        exact ihN

private lemma berlekampMasseyRun_lfsrLen_mono {F : Type*} [Field F] (S : ℕ → F) {a b : ℕ}
    (hab : a ≤ b) :
    (berlekampMasseyRun S a).lfsrLen ≤ (berlekampMasseyRun S b).lfsrLen := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact le_rfl
  | succ b ih =>
    rcases Nat.le_succ_iff.mp hab with hab' | rfl
    · refine le_trans (ih hab') ?_
      rw [berlekampMasseyRun_succ]
      set st := berlekampMasseyRun S b
      by_cases hd : st.discrepancy S b = 0
      · simp [hd]
      · by_cases h2L : 2 * st.lfsrLen ≤ b
        · simp [hd, h2L]; omega
        · simp [hd, Nat.lt_of_not_le h2L]
    · exact le_rfl

private lemma lfsrLen_jump_lower_bound {F : Type*} [Field F] (S : ℕ → F) {a b : ℕ}
    (hab : a ≤ b) (hlt : (berlekampMasseyRun S a).lfsrLen < (berlekampMasseyRun S b).lfsrLen) :
    a + 1 - (berlekampMasseyRun S a).lfsrLen ≤ (berlekampMasseyRun S b).lfsrLen := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact absurd hlt (lt_irrefl _)
  | succ b ih =>
    rcases Nat.le_succ_iff.mp hab with hab' | rfl
    · by_cases hlt' : (berlekampMasseyRun S a).lfsrLen < (berlekampMasseyRun S b).lfsrLen
      · exact le_trans (ih hab' hlt') (berlekampMasseyRun_lfsrLen_mono S (Nat.le_succ b))
      · have heq : (berlekampMasseyRun S b).lfsrLen = (berlekampMasseyRun S a).lfsrLen :=
          le_antisymm (Nat.le_of_not_lt hlt') (berlekampMasseyRun_lfsrLen_mono S hab')
        rw [berlekampMasseyRun_succ] at hlt ⊢
        set st := berlekampMasseyRun S b
        by_cases hd : st.discrepancy S b = 0
        · rw [BMState.step_of_discrepancy_eq_zero hd, heq] at hlt
          exact absurd hlt (lt_irrefl _)
        · by_cases h2L : 2 * st.lfsrLen ≤ b
          · simp [hd, h2L]; omega
          · rw [BMState.step_of_discrepancy_ne_zero_of_lt hd (Nat.lt_of_not_le h2L), heq] at hlt
            exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (lt_irrefl _)

/-- Uniqueness of the Berlekamp–Massey connection polynomial when
`L ≤ (berlekampMasseyRun S N).lfsrLen` and `2 * L ≤ N`. -/
theorem eq_connPoly_of_isLFSRGenerator_of_le_lfsrLen {F : Type*} [Field F] {S : ℕ → F} {N : ℕ}
    {Λ : F[X]} {L : ℕ} (h : IsLFSRGenerator S N Λ L)
    (hL : L ≤ (berlekampMasseyRun S N).lfsrLen) (h2L : 2 * L ≤ N) :
    (berlekampMasseyRun S N).connPoly = Λ ∧ (berlekampMasseyRun S N).lfsrLen = L := by
  have hlen : (berlekampMasseyRun S N).lfsrLen = L :=
    le_antisymm (berlekampMasseyRun_minimal h) hL
  refine ⟨?_, hlen⟩
  by_contra hdiff
  set Λ_N := (berlekampMasseyRun S N).connPoly
  set Δ := Λ_N - Λ
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hdiff
  set r := Δ.natTrailingDegree
  have hΔ0 : Δ.coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, (berlekampMasseyRun_isLFSRGenerator S N).1, h.1, sub_self]
  have hc_ne : Δ.coeff r ≠ 0 := mt Polynomial.coeff_natTrailingDegree_eq_zero.mp hΔ
  have hr_pos : 1 ≤ r := by
    by_contra! hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, hΔ0] at hc_ne
    exact hc_ne rfl
  have hΔ_deg : Δ.natDegree ≤ L := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ h.2.1)
    rw [← hlen]
    exact (berlekampMasseyRun_isLFSRGenerator S N).2.1
  have hr_le : r ≤ L := le_trans (Polynomial.natTrailingDegree_le_natDegree Δ) hΔ_deg
  set c := (Δ.coeff r)⁻¹
  set Λtilde : F[X] :=
    ∑ j ∈ Finset.range (L - r + 1), Polynomial.C (c * Δ.coeff (j + r)) * Polynomial.X ^ j
  have htilde_coeff : ∀ j ≤ L - r, Λtilde.coeff j = c * Δ.coeff (j + r) := by
    intro j hj
    dsimp only [Λtilde]
    rw [← Polynomial.lcoeff_apply j, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hjr
    · rfl
    · exfalso; exact hjr (Finset.mem_range.mpr (by omega))
  have htilde_gen : IsLFSRGenerator S (N - r) Λtilde (L - r) := by
    refine ⟨?_, ?_, fun k hkL hkN ↦ ?_⟩
    · rw [htilde_coeff 0 (Nat.zero_le _), zero_add]
      exact inv_mul_cancel₀ hc_ne
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      have hj' : j < L - r + 1 := Finset.mem_range.mp hj
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
      omega
    · have hsum_eq :
          ∑ j ∈ Finset.range (L - r + 1), Λtilde.coeff j * S (k - j) =
            c * ∑ j ∈ Finset.range (L - r + 1), Δ.coeff (j + r) * S (k - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [htilde_coeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        ring
      rw [hsum_eq]
      have hΔ_sum : ∑ i ∈ Finset.range (L + 1), Δ.coeff i * S (k + r - i) = 0 := by
        simp only [Δ, Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]
        have h1 : ∑ i ∈ Finset.range (L + 1), Λ_N.coeff i * S (k + r - i) = 0 := by
          rw [← hlen]
          exact (berlekampMasseyRun_isLFSRGenerator S N).2.2 (k + r) (by omega) (by omega)
        have h2 : ∑ i ∈ Finset.range (L + 1), Λ.coeff i * S (k + r - i) = 0 :=
          h.2.2 (k + r) (by omega) (by omega)
        rw [h1, h2, sub_self]
      rw [show L + 1 = r + (L - r + 1) by omega, Finset.sum_range_add] at hΔ_sum
      have hhead : ∑ i ∈ Finset.range r, Δ.coeff i * S (k + r - i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hi), zero_mul]
      rw [hhead, zero_add] at hΔ_sum
      have htail : ∑ j ∈ Finset.range (L - r + 1), Δ.coeff (j + r) * S (k - j) = 0 := by
        convert hΔ_sum using 2 with j
        rw [add_comm r j, show k + r - (j + r) = k - j by omega]
      rw [htail, mul_zero]
  have hmin_sub : (berlekampMasseyRun S (N - r)).lfsrLen ≤ L - r :=
    berlekampMasseyRun_minimal htilde_gen
  have hjmp := lfsrLen_jump_lower_bound S (Nat.sub_le N r) (by omega)
  omega

/-- Uniqueness of a minimal LFSR generator: if `(Λ, L)` is a minimal LFSR generator for
`(S 0, …, S (N - 1))` satisfying `2 * L ≤ N`, then `(berlekampMasseyRun S N).connPoly = Λ` and
`(berlekampMasseyRun S N).lfsrLen = L`. -/
theorem eq_connPoly_of_isLFSRGenerator_of_two_mul_le {F : Type*} [Field F] {S : ℕ → F} {N : ℕ}
    {Λ : F[X]} {L : ℕ} (h : IsLFSRGenerator S N Λ L)
    (hmin : ∀ Λ' L', IsLFSRGenerator S N Λ' L' → L ≤ L') (h2L : 2 * L ≤ N) :
    (berlekampMasseyRun S N).connPoly = Λ ∧ (berlekampMasseyRun S N).lfsrLen = L :=
  eq_connPoly_of_isLFSRGenerator_of_le_lfsrLen h
    (hmin _ _ (berlekampMasseyRun_isLFSRGenerator S N)) h2L

/-- Vanishing of discrepancies beyond `2 * L`: if `(Λ, L)` is an LFSR generator for
`(S 0, …, S (M - 1))`, then `berlekampMasseyDisc S k = 0` for every `2 * L ≤ k < M`. -/
theorem berlekampMasseyDisc_eq_zero_of_isLFSRGenerator {F : Type*} [Field F] {S : ℕ → F} {M : ℕ}
    {Λ : F[X]} {L : ℕ} (h : IsLFSRGenerator S M Λ L) {k : ℕ} (hk1 : 2 * L ≤ k)
    (hk2 : k < M) :
    berlekampMasseyDisc S k = 0 := by
  by_contra hd
  have hLk : (berlekampMasseyRun S k).lfsrLen ≤ L :=
    berlekampMasseyRun_minimal (h.mono (Nat.le_of_lt hk2))
  have h2Lk : 2 * (berlekampMasseyRun S k).lfsrLen ≤ k := by omega
  have hLk1 : (berlekampMasseyRun S (k + 1)).lfsrLen =
      k + 1 - (berlekampMasseyRun S k).lfsrLen := by
    rw [berlekampMasseyRun_succ, BMState.step_of_discrepancy_ne_zero_of_le hd h2Lk]
  have hLk1_le : (berlekampMasseyRun S (k + 1)).lfsrLen ≤ L :=
    berlekampMasseyRun_minimal (h.mono hk2)
  omega


/-- Nonvanishing of the previous-update discrepancy `(berlekampMasseyRun S N).prevDisc` at every
step `N`. -/
theorem berlekampMasseyRun_prevDisc_ne {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) :
    (berlekampMasseyRun S N).prevDisc ≠ 0 :=
  (bmInvariant_run S N).prevDisc_ne

/-- Positivity `1 ≤ (berlekampMasseyRun S N).shift` of the step shift counter at every step `N`.
-/
theorem berlekampMasseyRun_shift_pos {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) :
    1 ≤ (berlekampMasseyRun S N).shift :=
  (bmInvariant_run S N).shift_pos

/-- Full inductive specification of `(berlekampMasseyRun S N).prevPoly` and
`(berlekampMasseyRun S N).prevDisc`: either the register length is `0` with `prevPoly = 1`,
`shift = N + 1`, `prevDisc = 1`, and vanishing prefix `S 0 = … = S (N - 1) = 0`, or `0 < lfsrLen`
and `prevPoly`, `prevDisc` record the state at step `N - shift`. -/
theorem berlekampMasseyRun_prev_spec {F : Type*} [Field F] (S : ℕ → F) (N : ℕ) :
    let st := berlekampMasseyRun S N
    (st.lfsrLen = 0 ∧ st.prevPoly = 1 ∧ st.shift = N + 1 ∧ st.prevDisc = 1 ∧
        ∀ j < N, S j = 0) ∨
      (0 < st.lfsrLen ∧ st.shift ≤ N ∧
        st.shift + st.lfsrLen ≤ N + 1 ∧
        st.prevPoly = (berlekampMasseyRun S (N - st.shift)).connPoly ∧
        N + 1 - st.shift - st.lfsrLen = (berlekampMasseyRun S (N - st.shift)).lfsrLen ∧
        2 * (N + 1 - st.shift - st.lfsrLen) ≤ N - st.shift ∧
        IsLFSRGenerator S (N - st.shift) st.prevPoly (N + 1 - st.shift - st.lfsrLen) ∧
        st.prevDisc = berlekampMasseyDisc S (N - st.shift)) :=
  (bmInvariant_run S N).prev_spec

end MasseyFundamental

/-! ### 5. Concrete Witnesses over `ZMod 2` -/

section Witnesses

private lemma charTwo_add_self {F : Type*} [CommRing F] [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl
  calc
    x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

/-- Period-$3$ Fibonacci sequence `(1, 1, 0, 1, 1, 0, …)` over `ZMod 2`. -/
def fibZMod2 (k : ℕ) : ZMod 2 :=
  if k % 3 = 2 then 0 else 1

/-- Definitional equality unfolding `fibZMod2`. -/
theorem fibZMod2_def (k : ℕ) : fibZMod2 k = if k % 3 = 2 then 0 else 1 :=
  rfl

/-- Evaluation lemma for `fibZMod2`. -/
@[simp, grind =]
theorem fibZMod2_apply (k : ℕ) : fibZMod2 k = if k % 3 = 2 then 0 else 1 :=
  rfl

/-- The polynomial `1 + X + X ^ 2` with register length `2` is an LFSR generator for `fibZMod2`
of any prefix length `N`. -/
theorem isLFSRGenerator_fibZMod2 (N : ℕ) :
    IsLFSRGenerator fibZMod2 N (1 + Polynomial.X + Polynomial.X ^ 2) 2 := by
  have hdeg : (1 + Polynomial.X + Polynomial.X ^ 2 : (ZMod 2)[X]).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_) <;> simp
    · simp
  refine ⟨by simp, hdeg, fun k hk2 _ ↦ ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, one_mul,
    Nat.one_ne_zero, OfNat.zero_ne_ofNat, Nat.sub_zero]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have h11 : (1 : ZMod 2) + 1 = 0 := charTwo_add_self (1 : ZMod 2)
  rcases hmod with hk0 | hk0 | hk0
  · simpa [fibZMod2_apply, hk0, show (k - 1) % 3 = 2 by omega,
      show (k - 2) % 3 = 1 by omega] using h11
  · simpa [fibZMod2_apply, hk0, show (k - 1) % 3 = 0 by omega,
      show (k - 2) % 3 = 2 by omega] using h11
  · simpa [fibZMod2_apply, hk0, show (k - 1) % 3 = 1 by omega,
      show (k - 2) % 3 = 0 by omega] using h11

private lemma fibZMod2_run_one :
    berlekampMasseyRun fibZMod2 1 = ⟨1 + Polynomial.X, 1, 1, 1, 1⟩ := by
  have hd0 : (BMState.init (ZMod 2)).discrepancy fibZMod2 0 = 1 := by simp [fibZMod2]
  rw [berlekampMasseyRun_succ, berlekampMasseyRun_zero,
    BMState.step_of_discrepancy_ne_zero_of_le (by rw [hd0]; exact one_ne_zero) (by simp), hd0]
  ext <;> simp [sub_eq_add_neg]

private lemma fibZMod2_run_three :
    berlekampMasseyRun fibZMod2 3 =
      ⟨1 + Polynomial.X + Polynomial.X ^ 2, 1 + Polynomial.X, 2, 1, 1⟩ := by
  have hd1 : (berlekampMasseyRun fibZMod2 1).discrepancy fibZMod2 1 = 0 := by
    rw [fibZMod2_run_one, BMState.discrepancy_def, Finset.sum_range_succ, Finset.sum_range_one]
    have h11 : (1 : ZMod 2) + 1 = 0 := charTwo_add_self (1 : ZMod 2)
    simpa [fibZMod2, Polynomial.coeff_one] using h11
  have hst2 : berlekampMasseyRun fibZMod2 2 = ⟨1 + Polynomial.X, 1, 1, 2, 1⟩ := by
    rw [berlekampMasseyRun_succ, BMState.step_of_discrepancy_eq_zero hd1, fibZMod2_run_one]
  have hd2 : (berlekampMasseyRun fibZMod2 2).discrepancy fibZMod2 2 = 1 := by
    rw [hst2, BMState.discrepancy_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [fibZMod2, Polynomial.coeff_one]
  rw [berlekampMasseyRun_succ,
    BMState.step_of_discrepancy_ne_zero_of_le (by rw [hd2]; exact one_ne_zero) (by rw [hst2]; simp),
    hd2, hst2]
  ext <;> simp [sub_eq_add_neg, add_assoc]

/-- Positive witness over `ZMod 2`: at `N = 4`, Berlekamp–Massey recovers the minimal connection
polynomial `1 + X + X ^ 2` of length `2` for `fibZMod2`, and all subsequent discrepancies
`berlekampMasseyDisc fibZMod2 k` vanish for `k ≥ 4` (as well as `d_3 = 0`). -/
theorem fibZMod2_recovery_and_vanishing :
    ((berlekampMasseyRun fibZMod2 4).connPoly = 1 + Polynomial.X + Polynomial.X ^ 2 ∧
      (berlekampMasseyRun fibZMod2 4).lfsrLen = 2) ∧
      berlekampMasseyDisc fibZMod2 3 = 0 ∧
      berlekampMasseyDisc fibZMod2 4 = 0 ∧
      berlekampMasseyDisc fibZMod2 5 = 0 := by
  have hd3 : berlekampMasseyDisc fibZMod2 3 = 0 := by
    rw [berlekampMasseyDisc_def, fibZMod2_run_three, BMState.discrepancy_def,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, one_mul,
      Nat.one_ne_zero, OfNat.zero_ne_ofNat, Nat.sub_zero, fibZMod2_apply]
    exact charTwo_add_self (1 : ZMod 2)
  have hst4 : berlekampMasseyRun fibZMod2 4 =
      ⟨1 + Polynomial.X + Polynomial.X ^ 2, 1 + Polynomial.X, 2, 2, 1⟩ := by
    rw [berlekampMasseyRun_succ, BMState.step_of_discrepancy_eq_zero hd3, fibZMod2_run_three]
  have hgen6 := isLFSRGenerator_fibZMod2 6
  refine ⟨⟨by rw [hst4], by rw [hst4]⟩, hd3,
    berlekampMasseyDisc_eq_zero_of_isLFSRGenerator hgen6 (by omega) (by omega),
    berlekampMasseyDisc_eq_zero_of_isLFSRGenerator hgen6 (by omega) (by omega)⟩

/-- Negative witness over `ZMod 2`: at prefix length `N = 1 < 2 * 2`, Berlekamp–Massey has
register length `1 ≠ 2` and connection polynomial `1 + X ≠ 1 + X + X ^ 2`. -/
theorem fibZMod2_non_recovery_at_one :
    (berlekampMasseyRun fibZMod2 1).lfsrLen = 1 ∧
      (berlekampMasseyRun fibZMod2 1).lfsrLen ≠ 2 ∧
      (berlekampMasseyRun fibZMod2 1).connPoly ≠ 1 + Polynomial.X + Polynomial.X ^ 2 := by
  refine ⟨by rw [fibZMod2_run_one], by rw [fibZMod2_run_one]; decide, ?_⟩
  rw [fibZMod2_run_one]
  intro heq
  have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) heq
  simp [Polynomial.coeff_X] at hcoeff

/-- Counterexample witness over `ZMod 2` demonstrating the necessity of the minimality
condition `L ≤ L_N` in Massey's LFSR uniqueness theorem: for the constant sequence `S k = 1`,
`Λ = 1 + X ^ 2` with `L = 2` is an LFSR generator for `N = 4` with `2 * L ≤ N`, yet
`(berlekampMasseyRun S 4).connPoly = 1 + X ≠ 1 + X ^ 2` and
`(berlekampMasseyRun S 4).lfsrLen = 1 ≠ 2`. -/
theorem not_eq_connPoly_of_isLFSRGenerator_of_two_mul_le_unrestricted :
    ∃ (S : ℕ → ZMod 2) (N : ℕ) (Λ : (ZMod 2)[X]) (L : ℕ),
      IsLFSRGenerator S N Λ L ∧ 2 * L ≤ N ∧
        (berlekampMasseyRun S N).connPoly ≠ Λ ∧ (berlekampMasseyRun S N).lfsrLen ≠ L := by
  let S1 : ℕ → ZMod 2 := fun _ ↦ 1
  have h11 : (1 : ZMod 2) + 1 = 0 := charTwo_add_self (1 : ZMod 2)
  have hrun : ∀ m ≥ 1, berlekampMasseyRun S1 m = ⟨1 + Polynomial.X, 1, 1, m, 1⟩ := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hm'
      · have hd0 : (BMState.init (ZMod 2)).discrepancy S1 0 = 1 := by simp [S1]
        rw [berlekampMasseyRun_succ, berlekampMasseyRun_zero,
          BMState.step_of_discrepancy_ne_zero_of_le (by rw [hd0]; exact one_ne_zero) (by simp),
          hd0]
        ext <;> simp [sub_eq_add_neg]
      · have hd : (berlekampMasseyRun S1 m).discrepancy S1 m = 0 := by
          rw [ih hm', BMState.discrepancy_def, Finset.sum_range_succ, Finset.sum_range_one]
          simpa [S1, Polynomial.coeff_one] using h11
        rw [berlekampMasseyRun_succ, BMState.step_of_discrepancy_eq_zero hd, ih hm']
  have hst4 := hrun 4 (by omega)
  refine ⟨S1, 4, 1 + Polynomial.X ^ 2, 2, ?_, le_rfl, ?_, by rw [hst4]; decide⟩
  · have hdeg : (1 + Polynomial.X ^ 2 : (ZMod 2)[X]).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    refine ⟨by simp, hdeg, fun k hk2 _ ↦ ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simpa [S1, Polynomial.coeff_one] using h11
  · rw [hst4]
    intro heq
    have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) heq
    simp [Polynomial.coeff_X] at hcoeff

end Witnesses

end InformationTheory
