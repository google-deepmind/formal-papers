module

public import PaperLib.LinearAlgebra.Jordan.RealJordan.NormalForm
public import PaperLib.Optimization.Control.MimoInvertibility
public import PaperLib.Optimization.Control.MimoRelativeDegree

import PaperLib.Optimization.Control.StronglyControllable
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection

/-!
# Morse Normal Form and Regularizability via Output Injection

Canonical prime integrator chains, the Morse canonical normal form predicate
`Matrix.IsMorseNormalForm`, constructive existence of Morse normal form for invertible square
MIMO systems over `ℝ` (`Matrix.exists_morseNormalForm`), and equivalence of invertibility with
regularizability by output injection (`Matrix.exists_outputInjection_hasRegularRelativeDegree_iff`).

## Main declarations

- `Matrix.primeIntegratorChainA`, `Matrix.primeIntegratorChainB`,
  `Matrix.primeIntegratorChainC` (`_def`, `_apply`, `_pow_apply`, Markov parameters, and
  regular relative degree `hasRegularRelativeDegreeWith_primeIntegratorChain`,
  `hasRegularRelativeDegree_primeIntegratorChain`).
- `Matrix.IsMorseNormalForm` (`_def`, `_iff`, `hasRegularRelativeDegree_of_isMorseNormalForm`).
- `Matrix.exists_morseNormalForm`, `Matrix.exists_outputInjection_hasRegularRelativeDegree_iff`.

## References

* Shida Cao, Bin Zhou, Guang-Ren Duan, *Determination of the output injection of invertible
  linear systems for guaranteeing a regular relative degree*, arXiv:2609.20018 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix (RealJordanBlockSpec realBlockDiag exists_realJordanForm)

/-! ### Part 1: Prime Integrator Chains and Morse Normal Form -/

section PrimeIntegratorChains

/-- Block-diagonal nilpotent shift matrix with superdiagonal `1`s in each block of size `q i`,
reindexed along `finSigmaFinEquiv`. -/
def primeIntegratorChainA {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ) :
    Matrix (Fin (∑ i, q i)) (Fin (∑ i, q i)) K :=
  (Matrix.of fun (x y : (i : Fin m) × Fin (q i)) ↦
    if x.1 = y.1 ∧ x.2.val + 1 = y.2.val then (1 : K) else 0).reindex
    finSigmaFinEquiv finSigmaFinEquiv

/-- Definitional unfolding of `Matrix.primeIntegratorChainA`. -/
theorem primeIntegratorChainA_def {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ) :
    primeIntegratorChainA (K := K) q =
      (Matrix.of fun (x y : (i : Fin m) × Fin (q i)) ↦
        if x.1 = y.1 ∧ x.2.val + 1 = y.2.val then (1 : K) else 0).reindex
        finSigmaFinEquiv finSigmaFinEquiv := by unfold primeIntegratorChainA; rfl

/-- Entrywise evaluation of `Matrix.primeIntegratorChainA` at `finSigmaFinEquiv` indices. -/
@[simp] theorem primeIntegratorChainA_apply {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ)
    (i j : Fin m) (r : Fin (q i)) (c : Fin (q j)) :
    primeIntegratorChainA (K := K) q (finSigmaFinEquiv ⟨i, r⟩) (finSigmaFinEquiv ⟨j, c⟩) =
      if i = j ∧ r.val + 1 = c.val then 1 else 0 := by rw [primeIntegratorChainA_def]; simp

/-- Block-diagonal input matrix selecting the last state coordinate in each integrator chain of
length `q i`, reindexed along `finSigmaFinEquiv`. -/
def primeIntegratorChainB {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ) :
    Matrix (Fin (∑ i, q i)) (Fin m) K :=
  (Matrix.of fun (x : (i : Fin m) × Fin (q i)) (j : Fin m) ↦
    if x.1 = j ∧ x.2.val + 1 = q x.1 then (1 : K) else 0).reindex
    finSigmaFinEquiv (Equiv.refl (Fin m))

/-- Definitional unfolding of `Matrix.primeIntegratorChainB`. -/
theorem primeIntegratorChainB_def {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ) :
    primeIntegratorChainB (K := K) q =
      (Matrix.of fun (x : (i : Fin m) × Fin (q i)) (j : Fin m) ↦
        if x.1 = j ∧ x.2.val + 1 = q x.1 then (1 : K) else 0).reindex
        finSigmaFinEquiv (Equiv.refl (Fin m)) := by unfold primeIntegratorChainB; rfl

/-- Entrywise evaluation of `Matrix.primeIntegratorChainB` at a `finSigmaFinEquiv` row index. -/
@[simp] theorem primeIntegratorChainB_apply {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ)
    (i j : Fin m) (r : Fin (q i)) :
    primeIntegratorChainB (K := K) q (finSigmaFinEquiv ⟨i, r⟩) j =
      if i = j ∧ r.val + 1 = q i then 1 else 0 := by rw [primeIntegratorChainB_def]; simp

/-- Block-diagonal output matrix selecting the first state coordinate in each integrator chain of
length `q i`, reindexed along `finSigmaFinEquiv`. -/
def primeIntegratorChainC {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ) :
    Matrix (Fin m) (Fin (∑ i, q i)) K :=
  (Matrix.of fun (i : Fin m) (y : (j : Fin m) × Fin (q j)) ↦
    if i = y.1 ∧ y.2.val = 0 then (1 : K) else 0).reindex
    (Equiv.refl (Fin m)) finSigmaFinEquiv

/-- Definitional unfolding of `Matrix.primeIntegratorChainC`. -/
theorem primeIntegratorChainC_def {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ) :
    primeIntegratorChainC (K := K) q =
      (Matrix.of fun (i : Fin m) (y : (j : Fin m) × Fin (q j)) ↦
        if i = y.1 ∧ y.2.val = 0 then (1 : K) else 0).reindex
        (Equiv.refl (Fin m)) finSigmaFinEquiv := by unfold primeIntegratorChainC; rfl

/-- Entrywise evaluation of `Matrix.primeIntegratorChainC` at a `finSigmaFinEquiv` column
index. -/
@[simp] theorem primeIntegratorChainC_apply {m : ℕ} {K : Type*} [Zero K] [One K] (q : Fin m → ℕ)
    (i j : Fin m) (c : Fin (q j)) :
    primeIntegratorChainC (K := K) q i (finSigmaFinEquiv ⟨j, c⟩) =
      if i = j ∧ c.val = 0 then 1 else 0 := by rw [primeIntegratorChainC_def]; simp

/-- Entrywise formula for powers `(primeIntegratorChainA q) ^ k`. -/
theorem primeIntegratorChainA_pow_apply {m : ℕ} {K : Type*} [Semiring K] (q : Fin m → ℕ)
    (k : ℕ) (i j : Fin m) (r : Fin (q i)) (c : Fin (q j)) :
    ((primeIntegratorChainA (K := K) q) ^ k)
        (finSigmaFinEquiv ⟨i, r⟩) (finSigmaFinEquiv ⟨j, c⟩) =
      if i = j ∧ r.val + k = c.val then 1 else 0 := by
  induction k generalizing j c with
  | zero =>
    rw [pow_zero]
    by_cases h : i = j ∧ r.val + 0 = c.val
    · rcases h with ⟨rfl, hr⟩
      have hrc : r = c := Fin.ext (by omega)
      subst hrc; simp
    · have hne : (finSigmaFinEquiv (n := q) ⟨i, r⟩) ≠ finSigmaFinEquiv ⟨j, c⟩ := by
        intro heq; cases finSigmaFinEquiv.injective heq; exact h ⟨rfl, rfl⟩
      rw [Matrix.one_apply_ne hne, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    by_cases h : i = j ∧ r.val + (k + 1) = c.val
    · rcases h with ⟨rfl, hrc⟩
      let d : Fin (q i) := ⟨r.val + k, by have := c.isLt; omega⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, hrc⟩ hn,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
        · rw [ih i d, primeIntegratorChainA_apply]
          simp [d, show r.val + k + 1 = c.val by omega]
        · intro d' _ hd'
          rw [ih i d']
          simp [show r.val + k ≠ d'.val from fun heq ↦ hd' (Fin.ext heq.symm)]
      · intro l _ hl
        exact Finset.sum_eq_zero fun d' _ ↦ by rw [primeIntegratorChainA_apply]; simp [hl]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
      rw [ih l d, primeIntegratorChainA_apply]
      split_ifs with h1 h2
      · exact absurd ⟨h1.1.trans h2.1, by omega⟩ h
      all_goals simp

/-- Markov parameters of a prime integrator chain `(A, B, C)` vanish except when `i = j` and
`k + 1 = q i`, where they equal `1`. -/
theorem primeIntegratorChainC_mul_pow_mul_primeIntegratorChainB {m : ℕ} {K : Type*} [Semiring K]
    (q : Fin m → ℕ) (k : ℕ) :
    primeIntegratorChainC (K := K) q * (primeIntegratorChainA (K := K) q) ^ k *
        primeIntegratorChainB (K := K) q =
      Matrix.of fun i j ↦ if i = j ∧ k + 1 = q i then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Matrix.of_apply]
  have hCA : ∀ (l : Fin m) (d : Fin (q l)),
      (primeIntegratorChainC (K := K) q * (primeIntegratorChainA (K := K) q) ^ k) i
          (finSigmaFinEquiv ⟨l, d⟩) =
        if i = l ∧ d.val = k then 1 else 0 := by
    intro l d
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    by_cases h : i = l ∧ d.val = k
    · rcases h with ⟨rfl, rfl⟩
      let r0 : Fin (q i) := ⟨0, by have := d.isLt; omega⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, rfl⟩ hn,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Finset.sum_eq_single_of_mem r0 (Finset.mem_univ r0)]
        · rw [primeIntegratorChainC_apply, primeIntegratorChainA_pow_apply]; simp [r0]
        · intro r' _ hr'
          rw [primeIntegratorChainC_apply]
          simp [show r'.val ≠ 0 from fun h0 ↦ hr' (Fin.ext h0)]
      · intro l' _ hl'
        exact Finset.sum_eq_zero fun r' _ ↦ by
          rw [primeIntegratorChainC_apply]; simp [Ne.symm hl']
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      refine Finset.sum_eq_zero fun l' _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
      rw [primeIntegratorChainC_apply, primeIntegratorChainA_pow_apply]
      split_ifs with h1 h2
      · exact absurd ⟨h1.1.trans h2.1, by omega⟩ h
      all_goals simp
  by_cases h : i = j ∧ k + 1 = q i
  · rcases h with ⟨rfl, hkq⟩
    let dk : Fin (q i) := ⟨k, by omega⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, hkq⟩ hn,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem dk (Finset.mem_univ dk)]
      · rw [hCA i dk, primeIntegratorChainB_apply]; simp [dk, hkq]
      · intro d' _ hd'
        rw [hCA i d']; simp [show d'.val ≠ k from fun heq ↦ hd' (Fin.ext heq)]
    · intro l _ hl
      exact Finset.sum_eq_zero fun d' _ ↦ by rw [hCA l d']; simp [Ne.symm hl]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
    rw [hCA l d, primeIntegratorChainB_apply]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1.trans h2.1, by rw [← h1.2, h1.1]; exact h2.2⟩ h
    all_goals simp

/-- When every block length satisfies `1 ≤ q i`, the coupling matrix of a prime integrator chain
with relative-degree vector `q` is the identity matrix `1`. -/
theorem mimoCouplingMatrix_primeIntegratorChain {m : ℕ} {K : Type*} [CommRing K]
    (q : Fin m → ℕ) (hq : ∀ i, 1 ≤ q i) :
    mimoCouplingMatrix (primeIntegratorChainA (K := K) q) (primeIntegratorChainB (K := K) q)
        (primeIntegratorChainC (K := K) q) q = 1 := by
  ext i j
  rw [mimoCouplingMatrix_apply, primeIntegratorChainC_mul_pow_mul_primeIntegratorChainB,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [Nat.sub_add_cancel (hq i)]
  · simp [hij]

/-- Every prime integrator chain with `∀ i, 1 ≤ q i` has regular relative degree with vector
`q`. -/
theorem hasRegularRelativeDegreeWith_primeIntegratorChain {m : ℕ} {K : Type*} [CommRing K]
    [Nontrivial K] (q : Fin m → ℕ) (hq : ∀ i, 1 ≤ q i) :
    HasRegularRelativeDegreeWith (primeIntegratorChainA (K := K) q)
      (primeIntegratorChainB (K := K) q) (primeIntegratorChainC (K := K) q) q := by
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hasMimoRowRelativeDegree_iff]
    refine ⟨hq i, Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i), ?_, ?_⟩
    · intro j hj
      ext c
      rw [primeIntegratorChainC_mul_pow_mul_primeIntegratorChainB, Matrix.of_apply, Pi.zero_apply]
      simp [show j + 1 ≠ q i by omega]
    · intro hrow0
      have hi := congr_fun hrow0 i
      rw [primeIntegratorChainC_mul_pow_mul_primeIntegratorChainB, Matrix.of_apply, Pi.zero_apply,
        ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, Nat.sub_add_cancel (hq i)⟩ hn] at hi
      exact one_ne_zero hi
  · rw [mimoCouplingMatrix_primeIntegratorChain q hq, Matrix.det_one]
    exact isUnit_one

/-- Every prime integrator chain with `∀ i, 1 ≤ q i` has regular relative degree. -/
theorem hasRegularRelativeDegree_primeIntegratorChain {m : ℕ} {K : Type*} [CommRing K]
    [Nontrivial K] (q : Fin m → ℕ) (hq : ∀ i, 1 ≤ q i) :
    HasRegularRelativeDegree (primeIntegratorChainA (K := K) q)
      (primeIntegratorChainB (K := K) q) (primeIntegratorChainC (K := K) q) :=
  (hasRegularRelativeDegree_iff _ _ _).mpr
    ⟨q, hasRegularRelativeDegreeWith_primeIntegratorChain q hq⟩

/-- A square MIMO system `(Atilde, Btilde, Ctilde)` over `ℝ` is in Morse normal form if, up to
block reindexing `Fin n₀ ⊕ Fin (∑ i, q i) ≃ Fin n`, `Atilde` is block-diagonal with a real
Jordan matrix `A₀ = (realBlockDiag blocks).reindex (finCongr hblocks) (finCongr hblocks)` from
well-formed `RealJordanBlockSpec` blocks and a prime integrator chain `primeIntegratorChainA q`
(`q` antitone, `1 ≤ q i`), `Btilde` is `[0; primeIntegratorChainB q]`, and `Ctilde` is
`[0, primeIntegratorChainC q]`. -/
def IsMorseNormalForm {n m : ℕ} (Atilde : Matrix (Fin n) (Fin n) ℝ)
    (Btilde : Matrix (Fin n) (Fin m) ℝ) (Ctilde : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (n₀ : ℕ) (q : Fin m → ℕ) (hdim : n₀ + ∑ i, q i = n)
    (s : ℕ) (blocks : Fin s → RealJordanBlockSpec)
    (hblocks : ∑ k : Fin s, (blocks k).dim = n₀),
    (∀ k, (blocks k).IsWellFormed) ∧ Antitone q ∧ (∀ i, 1 ≤ q i) ∧
    let A₀ : Matrix (Fin n₀) (Fin n₀) ℝ :=
      (realBlockDiag blocks).reindex (finCongr hblocks) (finCongr hblocks)
    let e : Fin n₀ ⊕ Fin (∑ i, q i) ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
    Atilde = (Matrix.fromBlocks A₀ 0 0 (primeIntegratorChainA q)).reindex e e ∧
    Btilde = (Matrix.of (Sum.elim (fun _ _ ↦ 0) (primeIntegratorChainB q))).reindex
      e (Equiv.refl (Fin m)) ∧
    Ctilde = (Matrix.of fun i ↦ Sum.elim (fun _ ↦ 0) (primeIntegratorChainC q i)).reindex
      (Equiv.refl (Fin m)) e

/-- Definitional unfolding of `Matrix.IsMorseNormalForm`. -/
theorem isMorseNormalForm_def {n m : ℕ} (Atilde : Matrix (Fin n) (Fin n) ℝ)
    (Btilde : Matrix (Fin n) (Fin m) ℝ) (Ctilde : Matrix (Fin m) (Fin n) ℝ) :
    IsMorseNormalForm Atilde Btilde Ctilde =
      ∃ (n₀ : ℕ) (q : Fin m → ℕ) (hdim : n₀ + ∑ i, q i = n)
        (s : ℕ) (blocks : Fin s → RealJordanBlockSpec)
        (hblocks : ∑ k : Fin s, (blocks k).dim = n₀),
        (∀ k, (blocks k).IsWellFormed) ∧ Antitone q ∧ (∀ i, 1 ≤ q i) ∧
        let A₀ : Matrix (Fin n₀) (Fin n₀) ℝ :=
          (realBlockDiag blocks).reindex (finCongr hblocks) (finCongr hblocks)
        let e : Fin n₀ ⊕ Fin (∑ i, q i) ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
        Atilde = (Matrix.fromBlocks A₀ 0 0 (primeIntegratorChainA q)).reindex e e ∧
        Btilde = (Matrix.of (Sum.elim (fun _ _ ↦ 0) (primeIntegratorChainB q))).reindex
          e (Equiv.refl (Fin m)) ∧
        Ctilde = (Matrix.of fun i ↦ Sum.elim (fun _ ↦ 0) (primeIntegratorChainC q i)).reindex
          (Equiv.refl (Fin m)) e := by
  unfold IsMorseNormalForm; rfl

/-- Characterization of `Matrix.IsMorseNormalForm`. -/
theorem isMorseNormalForm_iff {n m : ℕ} (Atilde : Matrix (Fin n) (Fin n) ℝ)
    (Btilde : Matrix (Fin n) (Fin m) ℝ) (Ctilde : Matrix (Fin m) (Fin n) ℝ) :
    IsMorseNormalForm Atilde Btilde Ctilde ↔
      ∃ (n₀ : ℕ) (q : Fin m → ℕ) (hdim : n₀ + ∑ i, q i = n)
        (s : ℕ) (blocks : Fin s → RealJordanBlockSpec)
        (hblocks : ∑ k : Fin s, (blocks k).dim = n₀),
        (∀ k, (blocks k).IsWellFormed) ∧ Antitone q ∧ (∀ i, 1 ≤ q i) ∧
        let A₀ : Matrix (Fin n₀) (Fin n₀) ℝ :=
          (realBlockDiag blocks).reindex (finCongr hblocks) (finCongr hblocks)
        let e : Fin n₀ ⊕ Fin (∑ i, q i) ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
        Atilde = (Matrix.fromBlocks A₀ 0 0 (primeIntegratorChainA q)).reindex e e ∧
        Btilde = (Matrix.of (Sum.elim (fun _ _ ↦ 0) (primeIntegratorChainB q))).reindex
          e (Equiv.refl (Fin m)) ∧
        Ctilde = (Matrix.of fun i ↦ Sum.elim (fun _ ↦ 0) (primeIntegratorChainC q i)).reindex
          (Equiv.refl (Fin m)) e := by
  rw [isMorseNormalForm_def]

private lemma fromBlocks_diag_pow {n₀ n₁ : ℕ} {K : Type*} [Semiring K]
    (A₀ : Matrix (Fin n₀) (Fin n₀) K) (A₁ : Matrix (Fin n₁) (Fin n₁) K) (k : ℕ) :
    (Matrix.fromBlocks A₀ (0 : Matrix (Fin n₀) (Fin n₁) K) 0 A₁) ^ k =
      Matrix.fromBlocks (A₀ ^ k) 0 0 (A₁ ^ k) := by
  induction k with
  | zero => ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

private lemma reindex_mul_reindex {α β γ a b c K : Type*}
    [Fintype β] [Fintype b] [Semiring K]
    (M : Matrix α β K) (N : Matrix β γ K) (e₁ : α ≃ a) (e₂ : β ≃ b) (e₃ : γ ≃ c) :
    M.reindex e₁ e₂ * N.reindex e₂ e₃ = (M * N).reindex e₁ e₃ := by
  simp only [Matrix.reindex_apply]
  exact Matrix.submatrix_mul_equiv M N e₁.symm e₂.symm e₃.symm

private lemma reindex_pow {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Semiring K] (M : Matrix α α K) (e : α ≃ β) (k : ℕ) :
    (M.reindex e e) ^ k = (M ^ k).reindex e e := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih => rw [pow_succ, ih, pow_succ, reindex_mul_reindex]

/-- Any system in Morse normal form has regular relative degree. -/
theorem hasRegularRelativeDegree_of_isMorseNormalForm {n m : ℕ}
    {Atilde : Matrix (Fin n) (Fin n) ℝ} {Btilde : Matrix (Fin n) (Fin m) ℝ}
    {Ctilde : Matrix (Fin m) (Fin n) ℝ} (hMNF : IsMorseNormalForm Atilde Btilde Ctilde) :
    HasRegularRelativeDegree Atilde Btilde Ctilde := by
  rw [isMorseNormalForm_iff] at hMNF
  rcases hMNF with ⟨n₀, q, hdim, s, blocks, hblocks, -, -, hq, hA, hB, hC⟩
  let A₀ : Matrix (Fin n₀) (Fin n₀) ℝ :=
    (realBlockDiag blocks).reindex (finCongr hblocks) (finCongr hblocks)
  let e : Fin n₀ ⊕ Fin (∑ i, q i) ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
  have hmark : ∀ k : ℕ,
      Ctilde * Atilde ^ k * Btilde =
        primeIntegratorChainC (K := ℝ) q * (primeIntegratorChainA (K := ℝ) q) ^ k *
          primeIntegratorChainB (K := ℝ) q := by
    intro k
    change Ctilde = (Matrix.of fun i ↦ Sum.elim (fun _ ↦ 0) (primeIntegratorChainC q i)).reindex
      (Equiv.refl (Fin m)) e at hC
    change Btilde = (Matrix.of (Sum.elim (fun _ _ ↦ 0) (primeIntegratorChainB q))).reindex
      e (Equiv.refl (Fin m)) at hB
    change Atilde = (Matrix.fromBlocks A₀ 0 0 (primeIntegratorChainA q)).reindex e e at hA
    rw [hA, hB, hC, reindex_pow, fromBlocks_diag_pow, reindex_mul_reindex, reindex_mul_reindex]
    ext i j
    simp [Matrix.mul_apply]
    rfl
  have hreg := hasRegularRelativeDegreeWith_primeIntegratorChain (K := ℝ) q hq
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff] at hreg
  rw [hasRegularRelativeDegree_iff]
  refine ⟨q, ?_⟩
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hreg.1 i)
    rw [hasMimoRowRelativeDegree_iff]
    refine ⟨hi.1, le_trans hi.2.1 (by omega), fun j hj ↦ ?_, ?_⟩
    · rw [hmark j]; exact hi.2.2.1 j hj
    · rw [hmark (q i - 1)]; exact hi.2.2.2
  · have hcoupl : mimoCouplingMatrix Atilde Btilde Ctilde q =
        mimoCouplingMatrix (primeIntegratorChainA (K := ℝ) q) (primeIntegratorChainB (K := ℝ) q)
          (primeIntegratorChainC (K := ℝ) q) q := by
      ext i j; rw [mimoCouplingMatrix_apply, mimoCouplingMatrix_apply, hmark]
    rw [hcoupl]
    exact hreg.2

end PrimeIntegratorChains

/-! ### Part 2: Geometric Subspace Decomposition for Invertible MIMO Systems -/

section SubspaceDecomposition

private lemma comap_weaklyUnobservableSubspace_eq_bot_of_isInvertible {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hinv : IsInvertibleMimoSystem A B C) :
    Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0) = ⊥ := by
  have hidx := (isInvertibleMimoSystem_iff_invertibilityIndex_eq A B C).mp hinv
  rcases n with _ | n'
  · rw [invertibilityIndex_zero] at hidx
    subst hidx
    rw [eq_bot_iff]; intro u _; ext i; exact i.elim0
  · rw [finrank_comap_weaklyUnobservableStep] at hidx
    have hcard :
        weaklyUnobservableStep A B C 0 (n' + 1) = weaklyUnobservableSubspace A B C 0 := by
      simpa [Fintype.card_fin] using weaklyUnobservableStep_card A B C 0
    rw [hcard] at hidx
    have hle : Module.finrank ℝ
        (Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0)) ≤ m :=
      (Submodule.finrank_le _).trans_eq
        ((Module.finrank_fintype_fun_eq_card ℝ).trans (Fintype.card_fin m))
    rw [← Submodule.finrank_eq_zero (R := ℝ)]
    omega

private lemma weaklyUnobservableSubspace_inf_stronglyReachableStep_eq_bot {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    (hbot : Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0) = ⊥) (k : ℕ) :
    weaklyUnobservableSubspace A B C 0 ⊓ stronglyReachableStep A B C 0 k = ⊥ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eq_bot_iff]
    rintro y ⟨hyV, hyT⟩
    change y ∈ stronglyReachableStepOp A B C 0 (stronglyReachableStep A B C 0 k) at hyT
    rw [mem_stronglyReachableStepOp_iff] at hyT
    rcases hyT with ⟨x, hxT, u, hCx, rfl⟩
    have hxV : x ∈ weaklyUnobservableSubspace A B C 0 := by
      rw [← outputNullingPreimage_weaklyUnobservableSubspace A B C 0,
        mem_outputNullingPreimage_iff]
      exact ⟨u, hyV, hCx⟩
    have hx0 : x = 0 := by rw [← Submodule.mem_bot (R := ℝ), ← ih]; exact ⟨hxV, hxT⟩
    subst hx0
    rw [Matrix.mulVec_zero, zero_add] at hyV ⊢
    have hu0 : u = 0 := by rw [← Submodule.mem_bot (R := ℝ), ← hbot]; exact hyV
    rw [hu0, Matrix.mulVec_zero]; exact Submodule.zero_mem _

private lemma isCompl_weaklyUnobservable_stronglyControllable {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hinv : IsInvertibleMimoSystem A B C) :
    IsCompl (weaklyUnobservableSubspace A B C 0) (stronglyControllableSubspace A B C 0) := by
  let V := weaklyUnobservableSubspace A B C 0
  let S := stronglyControllableSubspace A B C 0
  let V_T := weaklyUnobservableSubspace Aᵀ Cᵀ Bᵀ 0
  let S_T := stronglyControllableSubspace Aᵀ Cᵀ Bᵀ 0
  have hinvT : IsInvertibleMimoSystem Aᵀ Cᵀ Bᵀ :=
    (isInvertibleMimoSystem_transpose_iff A B C).mpr hinv
  have hVS : V ⊓ S = ⊥ := by
    rw [show S = stronglyReachableStep A B C 0 (Fintype.card (Fin n)) from
      (stronglyReachableStep_card A B C 0).symm]
    exact weaklyUnobservableSubspace_inf_stronglyReachableStep_eq_bot
      (comap_weaklyUnobservableSubspace_eq_bot_of_isInvertible hinv) _
  have hVTST : V_T ⊓ S_T = ⊥ := by
    rw [show S_T = stronglyReachableStep Aᵀ Cᵀ Bᵀ 0 (Fintype.card (Fin n)) from
      (stronglyReachableStep_card Aᵀ Cᵀ Bᵀ 0).symm]
    exact weaklyUnobservableSubspace_inf_stronglyReachableStep_eq_bot
      (comap_weaklyUnobservableSubspace_eq_bot_of_isInvertible hinvT) _
  have hS_ann : S = dotAnnihilator V_T := by
    simpa [S, V_T] using stronglyControllableSubspace_eq_dotAnnihilator_weaklyUnobservableSubspace
      A B C (0 : Matrix (Fin m) (Fin m) ℝ)
  have hV_ann : V = dotAnnihilator S_T := by
    simpa [V, S_T] using weaklyUnobservableSubspace_eq_dotAnnihilator_stronglyControllableSubspace
      A B C (0 : Matrix (Fin m) (Fin m) ℝ)
  have hdimS : Module.finrank ℝ S = n - Module.finrank ℝ V_T := by
    rw [hS_ann, finrank_dotAnnihilator, Fintype.card_fin]
  have hdimV : Module.finrank ℝ V = n - Module.finrank ℝ S_T := by
    rw [hV_ann, finrank_dotAnnihilator, Fintype.card_fin]
  have hVS_rank := Submodule.finrank_sup_add_finrank_inf_eq V S
  have hVTST_rank := Submodule.finrank_sup_add_finrank_inf_eq V_T S_T
  rw [hVS, finrank_bot, add_zero] at hVS_rank
  rw [hVTST, finrank_bot, add_zero] at hVTST_rank
  have hcard : Module.finrank ℝ (Fin n → ℝ) = n :=
    (Module.finrank_fintype_fun_eq_card ℝ).trans (Fintype.card_fin n)
  have hle1 : Module.finrank ℝ ↥(V ⊔ S) ≤ n := (Submodule.finrank_le (V ⊔ S)).trans_eq hcard
  have hle2 : Module.finrank ℝ ↥(V_T ⊔ S_T) ≤ n :=
    (Submodule.finrank_le (V_T ⊔ S_T)).trans_eq hcard
  have hsup_eq : Module.finrank ℝ ↥(V ⊔ S) = n := by omega
  have hsup : V ⊔ S = ⊤ := Submodule.eq_top_of_finrank_eq (hsup_eq.trans hcard.symm)
  exact ⟨disjoint_iff.mpr hVS, codisjoint_iff.mpr hsup⟩

private lemma range_mulVecLin_eq_top_of_isInvertible {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hinv : IsInvertibleMimoSystem A B C) :
    LinearMap.range C.mulVecLin = ⊤ := by
  have hinvT := (isInvertibleMimoSystem_transpose_iff A B C).mpr hinv
  have hbotT := comap_weaklyUnobservableSubspace_eq_bot_of_isInvertible hinvT
  have hkerCT : LinearMap.ker Cᵀ.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have hy' : y ∈ Submodule.comap Cᵀ.mulVecLin (weaklyUnobservableSubspace Aᵀ Cᵀ Bᵀ 0) := by
      rw [Submodule.mem_comap, hy]; exact Submodule.zero_mem _
    rwa [hbotT] at hy'
  have hann : dotAnnihilator (LinearMap.range C.mulVecLin) = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    rw [mem_dotAnnihilator_iff] at hy
    have hCTy : Cᵀ *ᵥ y = 0 := dotProduct_eq_zero _ fun x ↦ by
      rw [mulVec_transpose, ← dotProduct_mulVec]; exact hy (C *ᵥ x) ⟨x, rfl⟩
    have hy_ker : y ∈ LinearMap.ker Cᵀ.mulVecLin := hCTy
    rwa [hkerCT] at hy_ker
  rw [← dotAnnihilator_dotAnnihilator (LinearMap.range C.mulVecLin), hann, dotAnnihilator_bot]

private lemma stronglyReachableStepOp_add_mul_left_add_mul_right {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ) (T : Submodule ℝ (Fin n → ℝ)) :
    stronglyReachableStepOp (A + B * Kf + L * C) B C 0 T =
      stronglyReachableStepOp A B C 0 T := by
  ext y
  simp only [mem_stronglyReachableStepOp_iff, Matrix.zero_mulVec, add_zero]
  constructor
  · rintro ⟨x, hx, u, hCx, rfl⟩
    refine ⟨x, hx, u + Kf *ᵥ x, hCx, ?_⟩
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, hCx,
      Matrix.mulVec_zero, add_zero]; abel
  · rintro ⟨x, hx, u, hCx, rfl⟩
    refine ⟨x, hx, u - Kf *ᵥ x, hCx, ?_⟩
    simp only [Matrix.add_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, hCx,
      Matrix.mulVec_zero, add_zero]; abel

private lemma stronglyControllableSubspace_add_mul_left_add_mul_right {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ) :
    stronglyControllableSubspace (A + B * Kf + L * C) B C 0 =
      stronglyControllableSubspace A B C 0 := by
  have hstep : ∀ k : ℕ,
      stronglyReachableStep (A + B * Kf + L * C) B C 0 k = stronglyReachableStep A B C 0 k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [stronglyReachableStep_succ, ih, stronglyReachableStepOp_add_mul_left_add_mul_right,
        ← stronglyReachableStep_succ]
  simp only [stronglyControllableSubspace_def, hstep]

end SubspaceDecomposition

/-! ### Part 3: Prime Integrator Form on the Strongly Controllable Subsystem -/

section StronglyControllableNormalForm

private lemma finSigmaFinEquiv_fst_mono {k : ℕ} {f : Fin k → ℕ}
    {x y : (i : Fin k) × Fin (f i)}
    (h : (finSigmaFinEquiv x : ℕ) ≤ (finSigmaFinEquiv y : ℕ)) :
    x.1 ≤ y.1 := by
  by_contra hlt
  have hyx : y.1 < x.1 := lt_of_not_ge hlt
  have hsum_eq : ∀ (a : Fin k) (ha : a.val ≤ k),
      (∑ i : Fin a.val, f (Fin.castLE ha i)) =
        ∑ t ∈ Finset.range a.val, if ht : t < k then f ⟨t, ht⟩ else 0 := by
    intro a ha
    refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun i₁ _ i₂ _ hi ↦ Fin.ext hi)
      (fun t ht ↦ ⟨⟨t, Finset.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [lt_of_lt_of_le i.isLt ha, Fin.castLE])
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply] at h
  rw [hsum_eq x.1 x.1.isLt.le, hsum_eq y.1 y.1.isLt.le] at h
  have hsub : ∑ t ∈ Finset.range (y.1.val + 1), (if ht : t < k then f ⟨t, ht⟩ else 0) ≤
      ∑ t ∈ Finset.range x.1.val, (if ht : t < k then f ⟨t, ht⟩ else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hyx) fun _ _ _ ↦ Nat.zero_le _
  simp only [Finset.sum_range_succ, y.1.isLt, ↓reduceDIte] at hsub
  have hy1 : (⟨y.1.val, y.1.isLt⟩ : Fin k) = y.1 := Fin.eta y.1 y.1.isLt
  rw [hy1] at hsub
  have hy2 : y.2.val < f y.1 := y.2.isLt
  omega

private lemma sum_fin_diff_eq (N : ℕ) (a : ℕ → ℕ) (ha0 : a 0 = 0) (ha : Monotone a) :
    (∑ s : Fin N, (a (s.val + 1) - a s.val)) = a N := by
  induction N with
  | zero => simp [ha0]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc (f := fun s : Fin (N + 1) ↦ a (s.val + 1) - a s.val)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hle : a N ≤ a (N + 1) := ha (Nat.le_succ N)
    omega

private lemma sum_fin_weighted_diff_eq (N : ℕ) (a : ℕ → ℕ) (ha : Monotone a) :
    (∑ s : Fin N, (s.val + 1) * (a (s.val + 1) - a s.val)) = ∑ j : Fin N, (a N - a j.val) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc (f := fun s : Fin (N + 1) ↦ (s.val + 1) * (a (s.val + 1) - a s.val))]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    conv_rhs => rw [Fin.sum_univ_castSucc (f := fun j : Fin (N + 1) ↦ a (N + 1) - a j.val)]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep : (∑ j : Fin N, (a (N + 1) - a j.val)) =
        (∑ j : Fin N, (a N - a j.val)) + N * (a (N + 1) - a N) := by
      have hconst : N * (a (N + 1) - a N) = ∑ _ : Fin N, (a (N + 1) - a N) := by
        simp [Finset.sum_const]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : a j.val ≤ a N := ha (Nat.le_of_lt j.isLt)
      have h2 : a N ≤ a (N + 1) := ha (Nat.le_succ N)
      omega
    rw [hstep]; ring

private lemma peelChain_hex {N m : ℕ} (A_S : Matrix (Fin N) (Fin N) ℝ)
    (B_S : Matrix (Fin N) (Fin m) ℝ) (C_S : Matrix (Fin m) (Fin N) ℝ)
    {t : ℕ} {v : Fin N → ℝ} (hv : v ∈ stronglyReachableStep A_S B_S C_S 0 (t + 1)) :
    ∃ p : (Fin N → ℝ) × (Fin m → ℝ),
      p.1 ∈ stronglyReachableStep A_S B_S C_S 0 t ∧
      C_S *ᵥ p.1 = 0 ∧ A_S *ᵥ p.1 + B_S *ᵥ p.2 = v := by
  rw [stronglyReachableStep_succ, mem_stronglyReachableStepOp_iff] at hv
  rcases hv with ⟨x, hx, u, hCx, hxy⟩
  exact ⟨(x, u), hx, by simpa using hCx, hxy⟩

private noncomputable def peelChain {N m : ℕ} (A_S : Matrix (Fin N) (Fin N) ℝ)
    (B_S : Matrix (Fin N) (Fin m) ℝ) (C_S : Matrix (Fin m) (Fin N) ℝ)
    (q : Fin m → ℕ) (b₀ : Fin m → (Fin N → ℝ))
    (hb₀ : ∀ i, b₀ i ∈ stronglyReachableStep A_S B_S C_S 0 (q i)) (i : Fin m) :
    (k : ℕ) →
      { x : Fin N → ℝ // k < q i → x ∈ stronglyReachableStep A_S B_S C_S 0 (q i - k) } ×
        (Fin m → ℝ)
  | 0 => (⟨b₀ i, fun _ ↦ hb₀ i⟩, 0)
  | k + 1 =>
    if hk : k + 1 < q i then
      let prev := (peelChain A_S B_S C_S q b₀ hb₀ i k).1
      let hmem : prev.val ∈ stronglyReachableStep A_S B_S C_S 0 ((q i - (k + 1)) + 1) := by
        rw [show (q i - (k + 1)) + 1 = q i - k by omega]
        exact prev.property (by omega)
      let p := Classical.choose (peelChain_hex A_S B_S C_S hmem)
      (⟨p.1, fun _ ↦ (Classical.choose_spec (peelChain_hex A_S B_S C_S hmem)).1⟩, p.2)
    else
      (⟨0, fun h ↦ absurd h hk⟩, 0)

private lemma peelChain_C_zero {N m : ℕ} (A_S : Matrix (Fin N) (Fin N) ℝ)
    (B_S : Matrix (Fin N) (Fin m) ℝ) (C_S : Matrix (Fin m) (Fin N) ℝ)
    (q : Fin m → ℕ) (b₀ : Fin m → (Fin N → ℝ))
    (hb₀ : ∀ i, b₀ i ∈ stronglyReachableStep A_S B_S C_S 0 (q i))
    {i : Fin m} {k : ℕ} (hk_pos : 0 < k) (hk_lt : k < q i) :
    C_S *ᵥ (peelChain A_S B_S C_S q b₀ hb₀ i k).1.val = 0 := by
  rcases k with _ | k'
  · exact absurd hk_pos (lt_irrefl 0)
  · simp only [peelChain, hk_lt, ↓reduceDIte]
    let prev := (peelChain A_S B_S C_S q b₀ hb₀ i k').1
    have hmem : prev.val ∈ stronglyReachableStep A_S B_S C_S 0 ((q i - (k' + 1)) + 1) := by
      rw [show (q i - (k' + 1)) + 1 = q i - k' by omega]; exact prev.property (by omega)
    exact (Classical.choose_spec (peelChain_hex A_S B_S C_S hmem)).2.1

private lemma peelChain_step_eq {N m : ℕ} (A_S : Matrix (Fin N) (Fin N) ℝ)
    (B_S : Matrix (Fin N) (Fin m) ℝ) (C_S : Matrix (Fin m) (Fin N) ℝ)
    (q : Fin m → ℕ) (b₀ : Fin m → (Fin N → ℝ))
    (hb₀ : ∀ i, b₀ i ∈ stronglyReachableStep A_S B_S C_S 0 (q i))
    {i : Fin m} {k : ℕ} (hk : k + 1 < q i) :
    A_S *ᵥ (peelChain A_S B_S C_S q b₀ hb₀ i (k + 1)).1.val +
        B_S *ᵥ (peelChain A_S B_S C_S q b₀ hb₀ i (k + 1)).2 =
      (peelChain A_S B_S C_S q b₀ hb₀ i k).1.val := by
  simp only [peelChain, hk, ↓reduceDIte]
  let prev := (peelChain A_S B_S C_S q b₀ hb₀ i k).1
  have hmem : prev.val ∈ stronglyReachableStep A_S B_S C_S 0 ((q i - (k + 1)) + 1) := by
    rw [show (q i - (k + 1)) + 1 = q i - k by omega]; exact prev.property (by omega)
  exact (Classical.choose_spec (peelChain_hex A_S B_S C_S hmem)).2.2

private lemma exists_morse_on_stronglyControllable {N m : ℕ}
    (A_S : Matrix (Fin N) (Fin N) ℝ) (B_S : Matrix (Fin N) (Fin m) ℝ)
    (C_S : Matrix (Fin m) (Fin N) ℝ)
    (hB : LinearMap.ker B_S.mulVecLin = ⊥)
    (hC : LinearMap.range C_S.mulVecLin = ⊤)
    (hker : ∀ x ∈ LinearMap.ker C_S.mulVecLin, A_S *ᵥ x ∈ LinearMap.range B_S.mulVecLin → x = 0)
    (hreach : stronglyReachableStep A_S B_S C_S 0 N = ⊤) :
    ∃ (q : Fin m → ℕ)
      (bS : Module.Basis (Fin (∑ i, q i)) ℝ (Fin N → ℝ))
      (bu : Module.Basis (Fin m) ℝ (Fin m → ℝ))
      (by_ : Module.Basis (Fin m) ℝ (Fin m → ℝ))
      (K_S : Matrix (Fin m) (Fin N) ℝ) (L_S : Matrix (Fin N) (Fin m) ℝ),
      (∑ i, q i) = N ∧ Antitone q ∧ (∀ i, 1 ≤ q i) ∧
      LinearMap.toMatrix bS bS (A_S + B_S * K_S + L_S * C_S).mulVecLin =
        primeIntegratorChainA q ∧
      LinearMap.toMatrix bu bS B_S.mulVecLin = primeIntegratorChainB q ∧
      LinearMap.toMatrix bS by_ C_S.mulVecLin = primeIntegratorChainC q := by
  classical
  let T : ℕ → Submodule ℝ (Fin N → ℝ) := stronglyReachableStep A_S B_S C_S 0
  let W : ℕ → Submodule ℝ (Fin m → ℝ) := fun k ↦ Submodule.map C_S.mulVecLin (T k)
  have hT0 : T 0 = ⊥ := stronglyReachableStep_zero A_S B_S C_S 0
  have hTmono : Monotone T := stronglyReachableStep_mono A_S B_S C_S 0
  have hW0 : W 0 = ⊥ := by simp [W, hT0]
  have hWN : W N = ⊤ := by
    dsimp only [W, T]; rw [hreach, Submodule.map_top C_S.mulVecLin, hC]
  have hWmono : Monotone W := fun _ _ h ↦ Submodule.map_mono (hTmono h)
  have hT1 : T 1 = LinearMap.range B_S.mulVecLin := by
    ext y
    simp only [T, stronglyReachableStep_succ, stronglyReachableStep_zero,
      mem_stronglyReachableStepOp_iff, Submodule.mem_bot, Matrix.zero_mulVec, add_zero,
      LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl, u, _, rfl⟩; exact ⟨u, by simp⟩
    · rintro ⟨u, rfl⟩; exact ⟨0, rfl, u, by simp, by simp⟩
  have hT_diff : ∀ j : ℕ,
      Module.finrank ℝ (T (j + 1)) - Module.finrank ℝ (T j) = m - Module.finrank ℝ (W j) := by
    intro j
    let K_j : Submodule ℝ (Fin N → ℝ) := T j ⊓ LinearMap.ker C_S.mulVecLin
    let Φ : (K_j × (Fin m → ℝ)) →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun p ↦ A_S *ᵥ p.1.val + B_S *ᵥ p.2
        map_add' := fun p₁ p₂ ↦ by simp [Matrix.mulVec_add]; abel
        map_smul' := fun r p ↦ by simp [Matrix.mulVec_smul] }
    have hkerΦ : LinearMap.ker Φ = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨⟨x, _, hxC⟩, u⟩ hp
      rw [LinearMap.mem_ker] at hp
      have hx0 : x = 0 := hker x hxC ⟨-u, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]
        exact (eq_neg_of_add_eq_zero_left hp).symm⟩
      have hBu0 : B_S *ᵥ u = 0 := by simpa [Φ, hx0] using hp
      have hu0 : u = 0 := by
        rwa [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, hB, Submodule.mem_bot] at hBu0
      ext i <;> simp [hx0, hu0]
    have hrangeΦ : LinearMap.range Φ = T (j + 1) := by
      ext y
      simp only [LinearMap.mem_range, T, stronglyReachableStep_succ,
        mem_stronglyReachableStepOp_iff, Matrix.zero_mulVec, add_zero]
      constructor
      · rintro ⟨⟨⟨x, hxT, hxC⟩, u⟩, rfl⟩; exact ⟨x, hxT, u, hxC, rfl⟩
      · rintro ⟨x, hxT, u, hxC, rfl⟩; exact ⟨(⟨x, hxT, hxC⟩, u), rfl⟩
    let eqv1 : (K_j × (Fin m → ℝ)) ≃ₗ[ℝ] T (j + 1) :=
      (LinearEquiv.ofInjective Φ (LinearMap.ker_eq_bot.mp hkerΦ)).trans
        (LinearEquiv.ofEq _ _ hrangeΦ)
    have hfin1 : Module.finrank ℝ (T (j + 1)) = Module.finrank ℝ K_j + m := by
      rw [← LinearEquiv.finrank_eq eqv1, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    let g := C_S.mulVecLin.domRestrict (T j)
    have hrange_g : LinearMap.range g = W j := by
      ext y
      simp only [g, LinearMap.mem_range, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply,
        W, Submodule.mem_map]
      exact ⟨fun ⟨⟨x, hx⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
    have hmap_ker : Submodule.map (T j).subtype (LinearMap.ker g) = K_j := by
      ext x
      simp only [g, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Matrix.mulVecLin_apply, Submodule.coe_subtype, Submodule.mem_inf, K_j]
      exact ⟨fun ⟨⟨y, hy⟩, hyC, hyx⟩ ↦ hyx ▸ ⟨hy, hyC⟩, fun ⟨hx, hxC⟩ ↦ ⟨⟨x, hx⟩, hxC, rfl⟩⟩
    let eqv2 : LinearMap.ker g ≃ₗ[ℝ] K_j :=
      (Submodule.equivMapOfInjective (T j).subtype (Submodule.injective_subtype _)
        (LinearMap.ker g)).trans (LinearEquiv.ofEq _ _ hmap_ker)
    have hfin2 : Module.finrank ℝ (W j) + Module.finrank ℝ K_j = Module.finrank ℝ (T j) := by
      have hfn := LinearMap.finrank_range_add_finrank_ker g
      rwa [hrange_g, LinearEquiv.finrank_eq eqv2] at hfn
    have hT_le : Module.finrank ℝ (T j) ≤ Module.finrank ℝ (T (j + 1)) :=
      Submodule.finrank_mono (hTmono (Nat.le_succ j))
    have hW_le : Module.finrank ℝ (W j) ≤ m :=
      (Submodule.finrank_le (W j)).trans_eq
        ((Module.finrank_fintype_fun_eq_card ℝ).trans (Fintype.card_fin m))
    omega
  have hex_U : ∀ s : Fin N, ∃ U_s : Submodule ℝ (Fin m → ℝ),
      U_s ≤ W (s.val + 1) ∧ Disjoint (W s.val) U_s ∧ W s.val ⊔ U_s = W (s.val + 1) := by
    intro s
    let Ws := Submodule.comap (W (s.val + 1)).subtype (W s.val)
    obtain ⟨Cs, hCs⟩ := Submodule.exists_isCompl Ws
    refine ⟨Submodule.map (W (s.val + 1)).subtype Cs, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property, ?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxW, y, hyCs, rfl⟩
      have hy0 : y ∈ Ws ⊓ Cs := ⟨hxW, hyCs⟩
      rw [hCs.inf_eq_bot, Submodule.mem_bot] at hy0; simp [hy0]
    · refine le_antisymm (sup_le (hWmono (Nat.le_succ _)) fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property) ?_
      intro x hx
      have htop : (⟨x, hx⟩ : W (s.val + 1)) ∈ Ws ⊔ Cs := by rw [hCs.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨w, hw, c, hc, hwc⟩
      rw [show x = (⟨x, hx⟩ : W (s.val + 1)).val from rfl, ← hwc]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hw) (Submodule.mem_sup_right ⟨c, hc, rfl⟩)
  choose U hU_le hU_disj hU_sup using hex_U
  have hW_iSup : ∀ j ≤ N, W j = ⨆ s : Fin N, if s.val < j then U s else ⊥ := by
    intro j hj
    induction j with
    | zero => simp [hW0]
    | succ j ih =>
      rw [← hU_sup ⟨j, hj⟩, ih (Nat.le_of_lt hj)]
      refine le_antisymm
        (sup_le (iSup_le fun s ↦ by
          split_ifs with hs
          · exact le_iSup_of_le s (by simp [show s.val < j + 1 by omega])
          · exact bot_le) (le_iSup_of_le ⟨j, hj⟩ (by simp)))
        (iSup_le fun s ↦ by
          split_ifs with hs
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
            · exact le_trans (le_iSup_of_le s (by simp [hlt])) le_sup_left
            · cases (Fin.ext heq : s = ⟨j, hj⟩); exact le_sup_right
          · exact bot_le)
  have hfin_U : ∀ s : Fin N,
      Module.finrank ℝ (U s) = Module.finrank ℝ (W (s.val + 1)) - Module.finrank ℝ (W s.val) := by
    intro s
    have hsr := Submodule.finrank_sup_add_finrank_inf_eq (W s.val) (U s)
    rw [hU_sup s, (hU_disj s).eq_bot, finrank_bot, add_zero] at hsr
    omega
  let d : Fin N → ℕ := fun r ↦ Module.finrank ℝ (U (Fin.rev r))
  let bU : ∀ r : Fin N, Module.Basis (Fin (d r)) ℝ (U (Fin.rev r)) :=
    fun r ↦ Module.finBasis ℝ (U (Fin.rev r))
  have hm_sum : (∑ r : Fin N, d r) = m := by
    have h1 : (∑ r : Fin N, d r) = ∑ s : Fin N, Module.finrank ℝ (U s) :=
      Fintype.sum_equiv Fin.revPerm d (fun s ↦ Module.finrank ℝ (U s)) fun r ↦ rfl
    rw [h1]
    simp_rw [hfin_U]
    rw [sum_fin_diff_eq N (fun k ↦ Module.finrank ℝ (W k))
      (by simp [hW0]) (fun _ _ h ↦ Submodule.finrank_mono (hWmono h)), hWN, finrank_top,
      Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin]
  let e_m : (r : Fin N) × Fin (d r) ≃ Fin m := finSigmaFinEquiv.trans (finCongr hm_sum)
  let y : Fin m → (Fin m → ℝ) := fun i ↦ (bU (e_m.symm i).1 (e_m.symm i).2 : Fin m → ℝ)
  let q : Fin m → ℕ := fun i ↦ N - (e_m.symm i).1.val
  have hy_apply : ∀ p : (r : Fin N) × Fin (d r), y (e_m p) = (bU p.1 p.2 : Fin m → ℝ) := fun p ↦
    congrArg (fun x : (r : Fin N) × Fin (d r) ↦ (bU x.1 x.2 : Fin m → ℝ))
      (e_m.symm_apply_apply p)
  have hq_apply : ∀ p : (r : Fin N) × Fin (d r), q (e_m p) = N - p.1.val := fun p ↦ by
    dsimp only [q]; rw [congrArg Sigma.fst (e_m.symm_apply_apply p)]
  have hq1 : ∀ i : Fin m, 1 ≤ q i := fun i ↦ by have := (e_m.symm i).1.isLt; dsimp [q]; omega
  have hq_le : ∀ i : Fin m, q i ≤ N := fun i ↦ Nat.sub_le _ _
  have hanti : Antitone q := by
    intro i₁ i₂ hle
    have hle_val : (finSigmaFinEquiv (e_m.symm i₁) : ℕ) ≤
        (finSigmaFinEquiv (e_m.symm i₂) : ℕ) := by
      have h_eq : ∀ i : Fin m, (finSigmaFinEquiv (e_m.symm i) : ℕ) = i.val := fun i ↦ by
        change ((finCongr hm_sum).symm (e_m (e_m.symm i)) : ℕ) = i.val
        rw [Equiv.apply_symm_apply]; rfl
      rw [h_eq i₁, h_eq i₂]; exact hle
    have hfst : (e_m.symm i₁).1 ≤ (e_m.symm i₂).1 := finSigmaFinEquiv_fst_mono hle_val
    dsimp [q]; omega
  have hsum_q : (∑ i : Fin m, q i) = N := by
    have h1 : (∑ i : Fin m, q i) = ∑ p : (r : Fin N) × Fin (d r), (N - p.1.val) :=
      Fintype.sum_equiv e_m.symm q (fun p ↦ N - p.1.val) fun _ ↦ rfl
    rw [h1, Fintype.sum_sigma]
    have h2 : (∑ r : Fin N, ∑ _ : Fin (d r), (N - r.val)) = ∑ r : Fin N, d r * (N - r.val) :=
      Finset.sum_congr rfl fun r _ ↦ by simp [Finset.sum_const]
    rw [h2]
    have h3 : (∑ r : Fin N, d r * (N - r.val)) =
        ∑ s : Fin N, (s.val + 1) * (Module.finrank ℝ (W (s.val +
            1)) - Module.finrank ℝ (W s.val)) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
      dsimp only [d]; rw [Fin.revPerm_apply, hfin_U r.rev, mul_comm]
      congr 1; have := r.isLt; have := Fin.val_rev r; omega
    rw [h3, sum_fin_weighted_diff_eq N (fun k ↦ Module.finrank ℝ (W k))
      (fun _ _ h ↦ Submodule.finrank_mono (hWmono h)), hWN, finrank_top,
      Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin]
    have h4 : (∑ j : Fin N, (m - Module.finrank ℝ (W j.val))) =
        ∑ j : Fin N, (Module.finrank ℝ (T (j.val + 1)) - Module.finrank ℝ (T j.val)) :=
      Finset.sum_congr rfl fun j _ ↦ (hT_diff j.val).symm
    rw [h4, sum_fin_diff_eq N (fun k ↦ Module.finrank ℝ (T k)) (by simp [hT0])
      (fun _ _ h ↦ Submodule.finrank_mono (hTmono h))]
    dsimp only [T]
    rw [(LinearEquiv.ofEq _ _ hreach).finrank_eq, finrank_top,
      Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin]
  have hy_li : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    let u : Fin N → (Fin m → ℝ) := fun r ↦
      ∑ a : Fin (d r), α (e_m ⟨r, a⟩) • (bU r a : Fin m → ℝ)
    have hu_mem : ∀ r : Fin N, u r ∈ U (Fin.rev r) := fun r ↦
      Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (bU r a).property
    have hu_sum : ∑ r : Fin N, u r = 0 := by
      have hre : (∑ i : Fin m, α i • y i) =
          ∑ p : (r : Fin N) × Fin (d r), α (e_m p) • y (e_m p) :=
        (Equiv.sum_comp e_m (fun i ↦ α i • y i)).symm
      rw [hre, Fintype.sum_sigma] at hα; simp_rw [hy_apply] at hα; exact hα
    have hu_zero : ∀ k ≤ N, ∀ r : Fin N, r.val < k → u r = 0 := by
      intro k
      induction k with
      | zero => intro _ r hr; omega
      | succ k ih =>
        intro hkN r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact ih (Nat.le_of_lt hkN) r hlt
        · have htot := hu_sum
          rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ r)] at htot
          have hur : u r = - ∑ r' ∈ Finset.univ.erase r, u r' :=
            eq_neg_of_add_eq_zero_left htot
          have hur_W : u r ∈ W (Fin.rev r).val := by
            rw [hur]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r' hr' ↦ ?_)
            rcases lt_trichotomy r'.val r.val with h1 | h2 | h3
            · rw [ih (Nat.le_of_lt hkN) r' (by omega)]; exact Submodule.zero_mem _
            · exact absurd (Fin.ext h2) (Finset.mem_erase.mp hr').1
            · have hrev : (Fin.rev r').val + 1 ≤ (Fin.rev r).val := by
                have := Fin.val_rev r'; have := Fin.val_rev r; have := r'.isLt; omega
              exact hWmono hrev (hU_le (Fin.rev r') (hu_mem r'))
          have hur_inf : u r ∈ W (Fin.rev r).val ⊓ U (Fin.rev r) := ⟨hur_W, hu_mem r⟩
          rw [(hU_disj (Fin.rev r)).eq_bot, Submodule.mem_bot] at hur_inf
          exact hur_inf
    intro i
    have hr0 : u (e_m.symm i).1 = 0 := hu_zero N le_rfl (e_m.symm i).1 (e_m.symm i).1.isLt
    have hli_r := (bU (e_m.symm i).1).linearIndependent
    rw [Fintype.linearIndependent_iff] at hli_r
    have hsub0 : ∑ a : Fin (d (e_m.symm i).1),
        α (e_m ⟨(e_m.symm i).1, a⟩) • bU (e_m.symm i).1 a = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hr0]
      simp only [SetLike.val_smul]; rfl
    simpa [Equiv.apply_symm_apply] using hli_r _ hsub0 (e_m.symm i).2
  let by_ : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' y hy_li
      ((Fintype.card_fin m).trans
        ((Module.finrank_fintype_fun_eq_card ℝ).trans (Fintype.card_fin m)).symm)
  have hby_apply : ∀ i : Fin m, by_ i = y i := fun i ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  have hy_mem_W : ∀ i : Fin m, y i ∈ W (q i) := fun i ↦ by
    have hs_eq : (Fin.rev (e_m.symm i).1).val + 1 = q i := by
      have := (e_m.symm i).1.isLt; have := Fin.val_rev (e_m.symm i).1; dsimp [q]; omega
    rw [← hs_eq]
    exact hU_le (Fin.rev (e_m.symm i).1) (bU (e_m.symm i).1 (e_m.symm i).2).property
  have hW_repr : ∀ (j : ℕ), j ≤ N → ∀ w ∈ W j, ∀ i : Fin m, j < q i → by_.repr w i = 0 := by
    intro j hj w hw i hi
    rw [hW_iSup j hj] at hw
    let ker_i : Submodule ℝ (Fin m → ℝ) :=
      LinearMap.ker ((FunLike.evalLinearMap ℝ (Fin m →₀ ℝ) i).comp by_.repr.toLinearMap)
    have hle_ker : (⨆ s : Fin N, if s.val < j then U s else ⊥) ≤ ker_i := by
      refine iSup_le fun s ↦ ?_
      split_ifs with hs
      · let r := Fin.rev s
        have hU_eq : U s = U (Fin.rev r) := by simp [r]
        have hspan : U s = Submodule.span ℝ (Set.range fun a ↦ (bU r a : Fin m → ℝ)) := by
          have hmap := congrArg (Submodule.map (U (Fin.rev r)).subtype) (bU r).span_eq
          simp only [Submodule.map_span, Submodule.coe_subtype,
            Submodule.map_top, Submodule.range_subtype] at hmap
          rw [← Set.range_comp] at hmap
          exact hU_eq.trans hmap.symm
        rw [hspan, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply]
        let i' := e_m ⟨r, a⟩
        have hyi' : by_ i' = (bU r a : Fin m → ℝ) := by
          rw [hby_apply, show i' = e_m ⟨r, a⟩ from rfl, hy_apply]
        have hqi' : q i' = s.val + 1 := by
          rw [show i' = e_m ⟨r, a⟩ from rfl, hq_apply]
          have := s.isLt; have := Fin.val_rev s; dsimp [r]; omega
        have hne : i' ≠ i := fun heq ↦ by rw [heq] at hqi'; omega
        dsimp only
        rw [← hyi', Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
      · exact bot_le
    exact hle_ker hw
  have hb0_ex : ∀ i : Fin m, ∃ x ∈ T (q i), C_S *ᵥ x = y i := fun i ↦ by
    simpa [W, Submodule.mem_map] using hy_mem_W i
  choose b₀ hb₀_mem hb₀_C using hb0_ex
  let b_seq : Fin m → ℕ → (Fin N → ℝ) :=
    fun i k ↦ (peelChain A_S B_S C_S q b₀ hb₀_mem i k).1.val
  let u_seq : Fin m → ℕ → (Fin m → ℝ) :=
    fun i k ↦ (peelChain A_S B_S C_S q b₀ hb₀_mem i k).2
  have hb_mem : ∀ (i : Fin m) (k : ℕ), k < q i → b_seq i k ∈ T (q i - k) :=
    fun i k hk ↦ (peelChain A_S B_S C_S q b₀ hb₀_mem i k).1.property hk
  have hb_C_zero : ∀ (i : Fin m) (k : ℕ), 0 < k → k < q i → C_S *ᵥ b_seq i k = 0 :=
    fun i k hk1 hk2 ↦ peelChain_C_zero A_S B_S C_S q b₀ hb₀_mem hk1 hk2
  have hb_peel_eq : ∀ (i : Fin m) (k : ℕ), k + 1 < q i →
      A_S *ᵥ b_seq i (k + 1) + B_S *ᵥ u_seq i (k + 1) = b_seq i k :=
    fun i k hk ↦ peelChain_step_eq A_S B_S C_S q b₀ hb₀_mem hk
  let b_vec : (i : Fin m) × Fin (q i) → (Fin N → ℝ) := fun p ↦ b_seq p.1 p.2.val
  have hb_li : LinearIndependent ℝ b_vec := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    let z : ℕ → (Fin N → ℝ) := fun j ↦
      ∑ p : (i : Fin m) × Fin (q i),
        if h : j ≤ p.2.val then α p • b_seq p.1 (p.2.val - j) else 0
    have hinv_j : ∀ j ≤ N, z j ∈ T j ∧ ∀ p : (i : Fin m) × Fin (q i), p.2.val < j → α p = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨?_, fun p hp ↦ absurd hp (Nat.not_lt_zero _)⟩
        have hz0 : z 0 = ∑ p : (i : Fin m) × Fin (q i), α p • b_vec p :=
          Finset.sum_congr rfl fun p _ ↦ by simp [b_vec]
        rw [hz0, hα, hT0]; exact Submodule.zero_mem _
      | succ j ih =>
        intro hjN
        obtain ⟨hzj, hαj⟩ := ih (Nat.le_of_lt hjN)
        have hCz : C_S *ᵥ z j =
            ∑ i : Fin m, (if hj : j < q i then α ⟨i, ⟨j, hj⟩⟩ else 0) • by_ i := by
          rw [show C_S *ᵥ z j = C_S.mulVecLin (z j) from rfl, map_sum, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hj : j < q i
          · let k0 : Fin (q i) := ⟨j, hj⟩
            simp only [hj, ↓reduceDIte]
            rw [Finset.sum_eq_single_of_mem k0 (Finset.mem_univ k0)]
            · simp only [k0, le_rfl, ↓reduceDIte, Nat.sub_self, map_smul, Matrix.mulVecLin_apply,
                b_seq, peelChain, hb₀_C i, hby_apply]
            · intro k _ hk; split_ifs with hjk
              · have hlt : 0 < k.val - j := by
                  have hne : k.val ≠ j := fun h ↦ hk (Fin.ext h); omega
                rw [map_smul, Matrix.mulVecLin_apply,
                  hb_C_zero i (k.val - j) hlt (by have := k.isLt; omega), smul_zero]
              · simp
          · simp only [hj, ↓reduceDIte, zero_smul]
            exact Finset.sum_eq_zero fun k _ ↦ by
              have hnot : ¬ j ≤ k.val := by have := k.isLt; omega
              simp [hnot]
        have hCz_W : C_S *ᵥ z j ∈ W j := ⟨z j, hzj, rfl⟩
        have hα_eq_j : ∀ i : Fin m, ∀ hj : j < q i, α ⟨i, ⟨j, hj⟩⟩ = 0 := fun i hj ↦ by
          have h0 := hW_repr j (Nat.le_of_lt hjN) (C_S *ᵥ z j) hCz_W i hj
          rw [hCz, map_sum] at h0
          change FunLike.evalLinearMap ℝ (Fin m →₀ ℝ) i _ = 0 at h0
          rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h0
          · simpa [FunLike.evalLinearMap_apply, hj, map_smul, Module.Basis.repr_self] using h0
          · intro c _ hci; rw [FunLike.evalLinearMap_apply]; split_ifs
            · rw [map_smul, Module.Basis.repr_self, smul_apply,
                Finsupp.single_eq_of_ne hci.symm, smul_zero]
            · simp
        have hαj1 : ∀ p : (i : Fin m) × Fin (q i), p.2.val < j + 1 → α p = 0 := fun p hp ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
          · exact hαj p hlt
          · have hp_eq : p = ⟨p.1, ⟨j, by rw [← heq]; exact p.2.isLt⟩⟩ := by
              cases p; simp only [Sigma.mk.inj_iff, true_and]; exact heq_of_eq (Fin.ext heq)
            rw [hp_eq]; exact hα_eq_j p.1 _
        have hCz0 : C_S *ᵥ z j = 0 := by
          rw [hCz]; exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hj <;> simp [hα_eq_j]
        have hAz_mem : A_S *ᵥ z j ∈ T (j + 1) := by
          rw [show T (j + 1) = stronglyReachableStepOp A_S B_S C_S 0 (T j) from rfl,
            mem_stronglyReachableStepOp_iff]
          exact ⟨z j, hzj, 0, by simp [hCz0], by simp⟩
        let u_sum : Fin m → ℝ := ∑ p : (i : Fin m) × Fin (q i),
          if h : j + 1 ≤ p.2.val then α p • u_seq p.1 (p.2.val - j) else 0
        have hz_succ : z (j + 1) = A_S *ᵥ z j + B_S *ᵥ u_sum := by
          have hz_trim : z j = ∑ p : (i : Fin m) × Fin (q i),
              if h : j + 1 ≤ p.2.val then α p • b_seq p.1 (p.2.val - j) else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs <;> first | rfl | omega | rw [hαj1 p (by omega), zero_smul]
          rw [hz_trim, show A_S *ᵥ _ = A_S.mulVecLin _ from rfl, map_sum,
            show B_S *ᵥ u_sum = B_S.mulVecLin u_sum from rfl, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with hp
          · rw [map_smul, map_smul, ← smul_add]; congr 1
            have hsub_eq : p.2.val - j = (p.2.val - (j + 1)) + 1 := by omega
            rw [hsub_eq, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
              hb_peel_eq p.1 (p.2.val - (j + 1)) (by have := p.2.isLt; omega)]
          · simp
        have hBu_mem : B_S *ᵥ u_sum ∈ T (j + 1) :=
          hTmono (by omega : 1 ≤ j + 1) (by rw [hT1]; exact ⟨u_sum, rfl⟩)
        refine ⟨?_, hαj1⟩
        rw [hz_succ]; exact Submodule.add_mem _ hAz_mem hBu_mem
    intro p
    exact (hinv_j N le_rfl).2 p (lt_of_lt_of_le p.2.isLt (hq_le p.1))
  let bS_sigma : Module.Basis ((i : Fin m) × Fin (q i)) ℝ (Fin N → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' b_vec hb_li
      (by simp only [Fintype.card_sigma, Fintype.card_fin, hsum_q,
        Module.finrank_fintype_fun_eq_card])
  let bS : Module.Basis (Fin (∑ i, q i)) ℝ (Fin N → ℝ) := bS_sigma.reindex finSigmaFinEquiv
  have hbS_apply : ∀ (i : Fin m) (k : Fin (q i)),
      bS (finSigmaFinEquiv ⟨i, k⟩) = b_seq i k.val := fun i k ↦ by
    dsimp [bS, bS_sigma]
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      coe_basisOfLinearIndependentOfCardEqFinrank']
  have hex_utop : ∀ i : Fin m, ∃ u : Fin m → ℝ, B_S *ᵥ u = b_seq i (q i - 1) := fun i ↦ by
    have hmem : b_seq i (q i - 1) ∈ T 1 := by
      have h := hb_mem i (q i - 1) (by have := hq1 i; omega)
      rwa [show q i - (q i - 1) = 1 by have := hq1 i; omega] at h
    rw [hT1] at hmem; exact hmem
  choose u_top hu_top using hex_utop
  have hu_li : LinearIndependent ℝ u_top := by
    rw [Fintype.linearIndependent_iff]; intro α hα
    let idxTop : Fin m → Fin (∑ i, q i) :=
      fun i ↦ finSigmaFinEquiv ⟨i, ⟨q i - 1, by have := hq1 i; omega⟩⟩
    have hB_sum : ∑ i : Fin m, α i • bS (idxTop i) = 0 := by
      calc
        ∑ i : Fin m, α i • bS (idxTop i)
            = ∑ i : Fin m, α i • (B_S *ᵥ u_top i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hbS_apply, hu_top i]
        _ = B_S *ᵥ (∑ i : Fin m, α i • u_top i) := by
              rw [show (B_S *ᵥ _) = B_S.mulVecLin _ from rfl, map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
        _ = 0 := by rw [hα, Matrix.mulVec_zero]
    have hidx_inj : Function.Injective idxTop := fun i₁ i₂ heq ↦
      (Sigma.ext_iff.mp (finSigmaFinEquiv.injective heq)).1
    exact (Fintype.linearIndependent_iff.mp (bS.linearIndependent.comp idxTop hidx_inj)) α hB_sum
  let bu : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' u_top hu_li
      ((Fintype.card_fin m).trans ((Module.finrank_fintype_fun_eq_card ℝ).trans
        (Fintype.card_fin m)).symm)
  have hbu_apply : ∀ i : Fin m, bu i = u_top i := fun i ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  let k_fun : Fin (∑ i, q i) → (Fin m → ℝ) := fun idx ↦
    let p := finSigmaFinEquiv.symm idx
    if 0 < p.2.val then u_seq p.1 p.2.val else 0
  let K_S : Matrix (Fin m) (Fin N) ℝ := LinearMap.toMatrix' (bS.constr ℝ k_fun)
  have hK_mul : ∀ (i : Fin m) (k : Fin (q i)),
      K_S *ᵥ bS (finSigmaFinEquiv ⟨i, k⟩) = if 0 < k.val then u_seq i k.val else 0 := fun i k ↦ by
    rw [LinearMap.toMatrix'_mulVec, Module.Basis.constr_basis]; dsimp only [k_fun]
    rw [Equiv.symm_apply_apply]
  let l_fun : Fin m → (Fin N → ℝ) := fun i ↦
    -((A_S + B_S * K_S) *ᵥ bS (finSigmaFinEquiv ⟨i, ⟨0, hq1 i⟩⟩))
  let L_S : Matrix (Fin N) (Fin m) ℝ := LinearMap.toMatrix' (by_.constr ℝ l_fun)
  have hL_mul : ∀ i : Fin m,
      L_S *ᵥ by_ i = -((A_S + B_S * K_S) *ᵥ bS (finSigmaFinEquiv ⟨i, ⟨0, hq1 i⟩⟩)) :=
    fun i ↦ by rw [LinearMap.toMatrix'_mulVec, Module.Basis.constr_basis]
  have hfin_eq : ∀ {a b : Fin m} {ra : Fin (q a)} {rb : Fin (q b)},
      finSigmaFinEquiv ⟨a, ra⟩ = finSigmaFinEquiv ⟨b, rb⟩ ↔ a = b ∧ ra.val = rb.val := by
    intro a b ra rb
    refine ⟨fun h ↦ ?_, fun ⟨hab, hrb⟩ ↦ ?_⟩
    · rcases Sigma.ext_iff.mp (finSigmaFinEquiv.injective h) with ⟨rfl, h'⟩
      exact ⟨rfl, congrArg Fin.val (eq_of_heq h')⟩
    · subst hab; exact congrArg finSigmaFinEquiv (Sigma.ext rfl (heq_of_eq (Fin.ext hrb)))
  refine ⟨q, bS, bu, by_, K_S, L_S, hsum_q, hanti, hq1, ?_, ?_, ?_⟩
  · ext r_idx c_idx
    obtain ⟨⟨i, r⟩, rfl⟩ := finSigmaFinEquiv.surjective r_idx
    obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c_idx
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, primeIntegratorChainA_apply]
    by_cases hc0 : c.val = 0
    · have hc_eq : c = ⟨0, hq1 j⟩ := Fin.ext hc0
      have hact0 : (A_S + B_S * K_S + L_S * C_S) *ᵥ bS (finSigmaFinEquiv ⟨j, c⟩) = 0 := by
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec (M := L_S), hbS_apply]
        have hC0 : C_S *ᵥ b_seq j c.val = by_ j := by
          rw [hc0, hby_apply]; dsimp only [b_seq, peelChain]; exact hb₀_C j
        rw [hC0, hL_mul j, ← hc_eq, hbS_apply, add_neg_cancel]
      rw [hact0, map_zero, zero_apply]
      have hcond : ¬ (i = j ∧ r.val + 1 = c.val) := by omega
      rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hcond]
    · have hc_pos : 0 < c.val := Nat.pos_of_ne_zero hc0
      let c' : Fin (q j) := ⟨c.val - 1, by have := c.isLt; omega⟩
      have hact_succ :
          (A_S + B_S * K_S + L_S * C_S) *ᵥ bS (finSigmaFinEquiv ⟨j, c⟩) =
            bS (finSigmaFinEquiv ⟨j, c'⟩) := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec (M := B_S),
          ← Matrix.mulVec_mulVec (M := L_S), hK_mul j c,
          ite_eq_left_iff.mpr fun hn ↦ absurd hc_pos hn, hbS_apply, hbS_apply,
          hb_C_zero j c.val hc_pos c.isLt, Matrix.mulVec_zero, add_zero]
        simpa [c', show c.val - 1 + 1 = c.val by omega] using
          hb_peel_eq j (c.val - 1) (by have := c.isLt; omega)
      rw [hact_succ, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hcond : i = j ∧ r.val + 1 = c.val
      · have heq : finSigmaFinEquiv ⟨j, c'⟩ = finSigmaFinEquiv ⟨i, r⟩ :=
          hfin_eq.mpr ⟨hcond.1.symm, by dsimp [c']; omega⟩
        simp [hcond, heq]
      · have hne : finSigmaFinEquiv ⟨i, r⟩ ≠ finSigmaFinEquiv ⟨j, c'⟩ := fun heq ↦ by
          obtain ⟨hi, hc'⟩ := hfin_eq.mp heq; dsimp [c'] at hc'; exact hcond ⟨hi, by omega⟩
        simp [hcond, hne]
  · ext r_idx j
    obtain ⟨⟨i, r⟩, rfl⟩ := finSigmaFinEquiv.surjective r_idx
    let cTop : Fin (q j) := ⟨q j - 1, by have := hq1 j; omega⟩
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, primeIntegratorChainB_apply,
      hbu_apply j, hu_top j, ← hbS_apply j cTop, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hcond : i = j ∧ r.val + 1 = q i
    · have heq : finSigmaFinEquiv ⟨j, cTop⟩ = finSigmaFinEquiv ⟨i, r⟩ :=
        hfin_eq.mpr ⟨hcond.1.symm, by
          have hqij : q j = q i := congrArg q hcond.1.symm
          have := hcond.2; have := hq1 j; dsimp [cTop]; omega⟩
      simp [hcond, heq]
    · have hne : finSigmaFinEquiv ⟨i, r⟩ ≠ finSigmaFinEquiv ⟨j, cTop⟩ := fun heq ↦ by
        obtain ⟨hi, hq'⟩ := hfin_eq.mp heq; have hqij : q i = q j := congrArg q hi
        dsimp [cTop] at hq'; have := hq1 j; exact hcond ⟨hi, by omega⟩
      simp [hcond, hne]
  · ext i c_idx
    obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c_idx
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, primeIntegratorChainC_apply,
      hbS_apply j c]
    by_cases hc0 : c.val = 0
    · have hC0 : C_S *ᵥ b_seq j c.val = by_ j := by
        rw [hc0, hby_apply]; dsimp only [b_seq, peelChain]; exact hb₀_C j
      rw [hC0, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j <;> simp [hij, hc0]
    · have hc_pos : 0 < c.val := Nat.pos_of_ne_zero hc0
      rw [hb_C_zero j c.val hc_pos c.isLt, map_zero, zero_apply]; simp [hc0]

end StronglyControllableNormalForm

/-! ### Part 4: Existence of Morse Normal Form and Regularizability Equivalence -/

section MainTheorems

private lemma linearMap_toMatrix_piBasisFun {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m)) M.mulVecLin = M := by
  ext i j; simp [Matrix.mulVec_single]

private lemma basis_toMatrix_isUnit_and_inv {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    let eStd := Pi.basisFun ℝ (Fin n)
    let T := b.toMatrix eStd
    IsUnit T.det ∧ T⁻¹ = eStd.toMatrix b := by
  intro eStd T
  have h1 : T * eStd.toMatrix b = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have h2 : eStd.toMatrix b * T = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  exact ⟨isUnit_det_of_left_inverse h2, inv_eq_right_inv h1⟩

/-- **Existence of Morse normal form**: every invertible square MIMO system `(A, B, C)` over
`ℝ` is equivalent under state feedback `Kf`, output injection `L`, and invertible coordinate
transformations `(Tx, Tu, Ty)` to a system in Morse normal form. -/
theorem exists_morseNormalForm {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hinv : IsInvertibleMimoSystem A B C) :
    ∃ (Tx : Matrix (Fin n) (Fin n) ℝ) (Tu Ty : Matrix (Fin m) (Fin m) ℝ)
      (Kf : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ),
      IsUnit Tx.det ∧ IsUnit Tu.det ∧ IsUnit Ty.det ∧
      IsMorseNormalForm (Tx * (A + B * Kf + L * C) * Tx⁻¹) (Tx * B * Tu⁻¹) (Ty * C * Tx⁻¹) := by
  classical
  let V := weaklyUnobservableSubspace A B C 0
  let S := stronglyControllableSubspace A B C 0
  have hcompl : IsCompl V S := isCompl_weaklyUnobservable_stronglyControllable hinv
  have hrangeC : LinearMap.range C.mulVecLin = ⊤ := range_mulVecLin_eq_top_of_isInvertible hinv
  have hbotB : Submodule.comap B.mulVecLin V = ⊥ :=
    comap_weaklyUnobservableSubspace_eq_bot_of_isInvertible hinv
  obtain ⟨Kf₀, hKf₀⟩ := isOutputNullingControlledInvariant_iff_exists_friend.mp
    (outputNullingPreimage_weaklyUnobservableSubspace A B C 0).symm.le
  have hKf₀' : ∀ x ∈ V, (A + B * Kf₀) *ᵥ x ∈ V ∧ C *ᵥ x = 0 := fun x hx ↦ by
    simpa only [Matrix.zero_mul, add_zero] using hKf₀ x hx
  obtain ⟨L₀, hL₀S, hL₀B⟩ := isConditionedInvariant_iff_exists_outputInjection.mp
    (stronglyReachableStepOp_stronglyControllableSubspace A B C 0).le
  have hBS : ∀ u : Fin m → ℝ, B *ᵥ u ∈ S := fun u ↦ by
    simpa only [Matrix.mul_zero, add_zero] using hL₀B u
  let A₁ := A + B * Kf₀ + L₀ * C
  have hA₁V : ∀ x ∈ V, A₁ *ᵥ x ∈ V := fun x hx ↦ by
    rw [show A₁ *ᵥ x = (A + B * Kf₀) *ᵥ x + L₀ *ᵥ (C *ᵥ x) by
      simp [A₁, Matrix.add_mulVec, Matrix.mulVec_mulVec], (hKf₀' x hx).2,
      Matrix.mulVec_zero, add_zero]
    exact (hKf₀' x hx).1
  have hA₁S : ∀ x ∈ S, A₁ *ᵥ x ∈ S := fun x hx ↦ by
    rw [show A₁ *ᵥ x = (A + L₀ * C) *ᵥ x + B *ᵥ (Kf₀ *ᵥ x) by
      simp [A₁, Matrix.add_mulVec, Matrix.mulVec_mulVec]; abel]
    exact Submodule.add_mem _ (hL₀S x hx) (hBS (Kf₀ *ᵥ x))
  let n₀ := Module.finrank ℝ V
  let N := Module.finrank ℝ S
  have hdim₀ : n₀ + N = n := by
    have hsr := Submodule.finrank_sup_add_finrank_inf_eq V S
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin] at hsr
    exact hsr.symm
  let bV₀ : Module.Basis (Fin n₀) ℝ V := Module.finBasis ℝ V
  let fV : V →ₗ[ℝ] V :=
    { toFun := fun x ↦ ⟨A₁ *ᵥ x.val, hA₁V x.val x.property⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun r x ↦ Subtype.ext (by simp [Matrix.mulVec_smul]) }
  obtain ⟨s, blocks, hblocks, P₀, hwf₀, hP₀_det, hconj₀⟩ :=
    exists_realJordanForm (LinearMap.toMatrix bV₀ bV₀ fV)
  have hP₀ : IsUnit P₀.det := isUnit_iff_ne_zero.mpr hP₀_det
  let A₀ : Matrix (Fin n₀) (Fin n₀) ℝ :=
    (realBlockDiag blocks).reindex (finCongr hblocks) (finCongr hblocks)
  let φV : V →ₗ[ℝ] V :=
    bV₀.equivFun.symm.toLinearMap ∘ₗ P₀⁻¹.mulVecLin ∘ₗ bV₀.equivFun.toLinearMap
  let ψV : V →ₗ[ℝ] V :=
    bV₀.equivFun.symm.toLinearMap ∘ₗ P₀.mulVecLin ∘ₗ bV₀.equivFun.toLinearMap
  let eP₀ : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap φV ψV
    (LinearMap.ext fun x ↦ by
      simp only [φV, ψV, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P₀ hP₀, Matrix.one_mulVec, LinearEquiv.symm_apply_apply,
        LinearMap.id_apply])
    (LinearMap.ext fun x ↦ by
      simp only [φV, ψV, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv P₀ hP₀, Matrix.one_mulVec, LinearEquiv.symm_apply_apply,
        LinearMap.id_apply])
  let bV : Module.Basis (Fin n₀) ℝ V := bV₀.map eP₀
  have hbV_to : bV₀.toMatrix bV = P₀⁻¹ := by
    ext i j; rw [Module.Basis.toMatrix_apply]
    simp only [bV, Module.Basis.map_apply, eP₀, LinearEquiv.coe_ofLinearMap, φV,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_apply]
    have hsingle : ⇑(bV₀.repr (bV₀ j)) = Pi.single j (1 : ℝ) := by
      rw [Module.Basis.repr_self]; ext k; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [hsingle, Module.Basis.equivFun_symm_apply]
    simp [Matrix.mulVec_single, Finsupp.single_apply]
  have htoV : bV.toMatrix bV₀ = P₀ := by
    have hmul : bV.toMatrix bV₀ * bV₀.toMatrix bV = 1 := by
      rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
    rw [hbV_to] at hmul
    calc
      bV.toMatrix bV₀ = (bV.toMatrix bV₀ * P₀⁻¹) * P₀ := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P₀ hP₀, Matrix.mul_one]
      _ = P₀ := by rw [hmul, Matrix.one_mul]
  have hfV_mat : LinearMap.toMatrix bV bV fV = A₀ := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bV bV₀ bV bV₀ fV, htoV, hbV_to]
    exact hconj₀
  have hA₁_bV :
      ∀ j : Fin n₀, A₁ *ᵥ (bV j : Fin n → ℝ) = ∑ i : Fin n₀, A₀ i j • (bV i : Fin n → ℝ) :=
    fun j ↦ by
      have h1 : fV (bV j) = ∑ i : Fin n₀, A₀ i j • bV i := by
        rw [← hfV_mat]; conv_lhs => rw [← bV.sum_repr (fV (bV j))]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.toMatrix_apply]
      simpa [fV, Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h1
  let bS₀ : Module.Basis (Fin N) ℝ S := Module.finBasis ℝ S
  let eS : (Fin N → ℝ) ≃ₗ[ℝ] S := bS₀.equivFun.symm
  let fS_sub : S →ₗ[ℝ] S :=
    { toFun := fun x ↦ ⟨A₁ *ᵥ x.val, hA₁S x.val x.property⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun r x ↦ Subtype.ext (by simp [Matrix.mulVec_smul]) }
  let gS_sub : (Fin m → ℝ) →ₗ[ℝ] S := B.mulVecLin.codRestrict S hBS
  let A_S : Matrix (Fin N) (Fin N) ℝ :=
    LinearMap.toMatrix' (eS.symm.toLinearMap ∘ₗ fS_sub ∘ₗ eS.toLinearMap)
  let B_S : Matrix (Fin N) (Fin m) ℝ := LinearMap.toMatrix' (eS.symm.toLinearMap ∘ₗ gS_sub)
  let C_S : Matrix (Fin m) (Fin N) ℝ :=
    LinearMap.toMatrix' (C.mulVecLin ∘ₗ S.subtype ∘ₗ eS.toLinearMap)
  have hAS_mul : ∀ x : Fin N → ℝ, (eS (A_S *ᵥ x) : Fin n → ℝ) = A₁ *ᵥ (eS x : Fin n → ℝ) :=
    fun x ↦ by rw [LinearMap.toMatrix'_mulVec]; simp [fS_sub]
  have hBS_mul : ∀ u : Fin m → ℝ, (eS (B_S *ᵥ u) : Fin n → ℝ) = B *ᵥ u := fun u ↦ by
    rw [LinearMap.toMatrix'_mulVec]; simp [gS_sub]; rfl
  have hCS_mul : ∀ x : Fin N → ℝ, C_S *ᵥ x = C *ᵥ (eS x : Fin n → ℝ) := fun x ↦ by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hB_ker : LinearMap.ker B_S.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    have hBu : B *ᵥ u = 0 := by rw [← hBS_mul u, hu, map_zero, ZeroMemClass.coe_zero]
    rw [← hbotB, Submodule.mem_comap, Matrix.mulVecLin_apply, hBu]
    exact V.zero_mem
  have hC_range : LinearMap.range C_S.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro w _
    rcases hrangeC.ge (trivial : w ∈ ⊤) with ⟨x, hx⟩
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.ge (trivial : x ∈ ⊤)) with ⟨v, hv, s, hs, rfl⟩
    refine ⟨eS.symm ⟨s, hs⟩, ?_⟩
    rw [Matrix.mulVecLin_apply, hCS_mul, eS.apply_symm_apply]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add] at hx
    rwa [(hKf₀' v hv).2, zero_add] at hx
  have hker_SC : ∀ x ∈ LinearMap.ker C_S.mulVecLin,
      A_S *ᵥ x ∈ LinearMap.range B_S.mulVecLin → x = 0 := by
    rintro x hxC ⟨u, huB⟩
    have hxC' : C *ᵥ (eS x : Fin n → ℝ) = 0 := by rw [← hCS_mul x]; exact hxC
    have hA₁x : A₁ *ᵥ (eS x : Fin n → ℝ) = B *ᵥ u := by
      rw [← hAS_mul x, ← hBS_mul u]; exact congrArg (fun v ↦ (eS v : Fin n → ℝ)) huB.symm
    have hx_pre : (eS x : Fin n → ℝ) ∈ outputNullingPreimage A B C 0 V := by
      rw [mem_outputNullingPreimage_iff]
      refine ⟨Kf₀ *ᵥ (eS x : Fin n → ℝ) - u, ?_, by simp [hxC']⟩
      have heq : A *ᵥ (eS x : Fin n → ℝ) + B *ᵥ (Kf₀ *ᵥ (eS x : Fin n → ℝ) - u) =
          A₁ *ᵥ (eS x : Fin n → ℝ) - B *ᵥ u - L₀ *ᵥ (C *ᵥ (eS x : Fin n → ℝ)) := by
        simp only [A₁, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
      rw [heq, hA₁x, hxC', Matrix.mulVec_zero, sub_self, sub_zero]; exact V.zero_mem
    have hxV : (eS x : Fin n → ℝ) ∈ V := by
      rwa [outputNullingPreimage_weaklyUnobservableSubspace] at hx_pre
    have hx0 : (eS x : Fin n → ℝ) = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← hcompl.inf_eq_bot]; exact ⟨hxV, (eS x).property⟩
    exact eS.injective (Subtype.ext (by simpa using hx0))
  have hreach_S : stronglyReachableStep A_S B_S C_S 0 N = ⊤ := by
    let ιS : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ) := S.subtype ∘ₗ eS.toLinearMap
    have hmap_step : ∀ k : ℕ,
        Submodule.map ιS (stronglyReachableStep A_S B_S C_S 0 k) =
          stronglyReachableStep A₁ B C 0 k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [stronglyReachableStep_succ, stronglyReachableStep_succ, ← ih]; ext y
        simp only [Submodule.mem_map, mem_stronglyReachableStepOp_iff, Matrix.zero_mulVec,
          add_zero]
        constructor
        · rintro ⟨z, ⟨x, hx, u, hCx, rfl⟩, rfl⟩
          refine ⟨ιS x, ⟨x, hx, rfl⟩, u, by simpa [ιS, hCS_mul] using hCx, ?_⟩
          simp [ιS, hAS_mul, hBS_mul]
        · rintro ⟨_, ⟨x, hx, rfl⟩, u, hCx, rfl⟩
          refine ⟨A_S *ᵥ x + B_S *ᵥ u, ⟨x, hx, u, by simpa [ιS, hCS_mul] using hCx, rfl⟩, ?_⟩
          simp [ιS, hAS_mul, hBS_mul]
    have hsup_S : Submodule.map ιS (stronglyControllableSubspace A_S B_S C_S 0) = S := by
      rw [stronglyControllableSubspace_def, Submodule.map_iSup]; simp_rw [hmap_step]
      rw [← stronglyControllableSubspace_def,
        stronglyControllableSubspace_add_mul_left_add_mul_right]
    have hcard_S :
        stronglyReachableStep A_S B_S C_S 0 N = stronglyControllableSubspace A_S B_S C_S 0 := by
      simpa [Fintype.card_fin] using stronglyReachableStep_card A_S B_S C_S 0
    rw [hcard_S, eq_top_iff]; intro x _
    have hxS : ιS x ∈ S := (eS x).property
    rw [← hsup_S, Submodule.mem_map] at hxS
    rcases hxS with ⟨y, hy, hyx⟩
    rwa [← (Subtype.coe_injective.comp eS.injective) hyx]
  obtain ⟨q, bS, bu, by_, K_S, L_S, hsum_q, hanti, hq1, hA_mat, hB_mat, hC_mat⟩ :=
    exists_morse_on_stronglyControllable A_S B_S C_S hB_ker hC_range hker_SC hreach_S
  have hdim : n₀ + ∑ i, q i = n := by rw [hsum_q, hdim₀]
  let e : Fin n₀ ⊕ Fin (∑ i, q i) ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
  let bS_sub : Module.Basis (Fin (∑ i, q i)) ℝ S := bS.map eS
  let eVS := Submodule.prodEquivOfIsCompl V S hcompl
  let b_sum : Module.Basis (Fin n₀ ⊕ Fin (∑ i, q i)) ℝ (Fin n → ℝ) := (bV.prod bS_sub).map eVS
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := b_sum.reindex e
  let e_n := Pi.basisFun ℝ (Fin n)
  let e_m := Pi.basisFun ℝ (Fin m)
  let K₁ : Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.toMatrix' ((LinearMap.coprod 0 (K_S.mulVecLin ∘ₗ eS.symm.toLinearMap)) ∘ₗ
      eVS.symm.toLinearMap)
  let L₁ : Matrix (Fin n) (Fin m) ℝ :=
    LinearMap.toMatrix' (S.subtype ∘ₗ eS.toLinearMap ∘ₗ L_S.mulVecLin)
  have hK₁_V : ∀ v : V, K₁ *ᵥ v.val = 0 := fun v ↦ by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.prodEquivOfIsCompl_symm_apply_left]; simp
  have hK₁_S : ∀ s : S, K₁ *ᵥ s.val = K_S *ᵥ (eS.symm s) := fun s ↦ by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.prodEquivOfIsCompl_symm_apply_right]; simp
  have hL₁_mul : ∀ u : Fin m → ℝ, L₁ *ᵥ u = (eS (L_S *ᵥ u) : Fin n → ℝ) := fun u ↦ by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  let Kf := Kf₀ + K₁
  let L := L₀ + L₁
  let Tx := b.toMatrix e_n
  let Tu := bu.toMatrix e_m
  let Ty := by_.toMatrix e_m
  obtain ⟨hTx_unit, hTx_inv⟩ := basis_toMatrix_isUnit_and_inv b
  obtain ⟨hTu_unit, hTu_inv⟩ := basis_toMatrix_isUnit_and_inv bu
  obtain ⟨hTy_unit, _⟩ := basis_toMatrix_isUnit_and_inv by_
  have hb_inl : ∀ i : Fin n₀, b_sum (Sum.inl i) = (bV i : Fin n → ℝ) := fun i ↦ by
    simp [b_sum, eVS, Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hb_inr : ∀ r : Fin (∑ i, q i), b_sum (Sum.inr r) = (eS (bS r) : Fin n → ℝ) := fun r ↦ by
    simp [b_sum, eVS, bS_sub, Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hrepr_inr : ∀ (s : Fin n → ℝ) (hs : s ∈ S) (i : Fin n₀),
      b_sum.repr s (Sum.inl i) = 0 := fun s hs i ↦ by
    simp [b_sum, eVS, Module.Basis.prod_repr_inl,
      (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr hs]
  have hrepr_V_inl : ∀ (v : Fin n → ℝ) (hv : v ∈ V) (i : Fin n₀),
      b_sum.repr v (Sum.inl i) = bV.repr ⟨v, hv⟩ i := fun v hv i ↦ by
    simp [b_sum, eVS, Module.Basis.prod_repr_inl,
      show V.projectionOnto S hcompl v = ⟨v, hv⟩ from
        Submodule.projectionOnto_apply_left hcompl ⟨v, hv⟩]
  have hrepr_V_inr : ∀ (v : Fin n → ℝ) (hv : v ∈ V) (r : Fin (∑ i, q i)),
      b_sum.repr v (Sum.inr r) = 0 := fun v hv r ↦ by
    simp [b_sum, eVS, Module.Basis.prod_repr_inr,
      (Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm).mpr hv]
  have hrepr_S_inr : ∀ (x : Fin N → ℝ) (r : Fin (∑ i, q i)),
      b_sum.repr (eS x : Fin n → ℝ) (Sum.inr r) = bS.repr x r := fun x r ↦ by
    simp [b_sum, eVS, bS_sub, Module.Basis.prod_repr_inr]
  let A_cl := A + B * Kf + L * C
  have hA_cl_eq : A_cl = A₁ + B * K₁ + L₁ * C := by
    simp only [A_cl, A₁, Kf, L, Matrix.mul_add, Matrix.add_mul]; abel
  have hA_conj : Tx * A_cl * Tx⁻¹ =
      (Matrix.fromBlocks A₀ 0 0 (primeIntegratorChainA q)).reindex e e := by
    rw [hTx_inv, ← linearMap_toMatrix_piBasisFun A_cl,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b e_n b e_n A_cl.mulVecLin]
    ext r_idx c_idx
    obtain ⟨r, rfl⟩ := e.surjective r_idx
    obtain ⟨c, rfl⟩ := e.surjective c_idx
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [b, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply, Matrix.mulVecLin_apply]
    rcases c with j | c
    · rw [hb_inl j]
      have hact : A_cl *ᵥ (bV j : Fin n → ℝ) = ∑ i : Fin n₀, A₀ i j • (bV i : Fin n → ℝ) := by
        rw [hA_cl_eq, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec (M := B),
          ← Matrix.mulVec_mulVec (M := L₁), hK₁_V (bV j), (hKf₀' (bV j).val (bV j).property).2,
          Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero]
        exact hA₁_bV j
      have hact_mem : A_cl *ᵥ (bV j : Fin n → ℝ) ∈ V := by
        rw [hact]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bV i).property
      rcases r with i | r
      · rw [hrepr_V_inl _ hact_mem i]
        have hsum_V : (⟨A_cl *ᵥ (bV j : Fin n → ℝ), hact_mem⟩ : V) =
            ∑ i' : Fin n₀, A₀ i' j • bV i' := by
          apply Subtype.ext; simpa [Submodule.coe_sum, SetLike.val_smul] using hact
        rw [hsum_V, map_sum]
        simp [map_smul, Module.Basis.repr_self, Finsupp.single_apply]
      · rw [hrepr_V_inr _ hact_mem r]; simp
    · rw [hb_inr c]
      have hact : A_cl *ᵥ (eS (bS c) : Fin n → ℝ) =
          (eS ((A_S + B_S * K_S + L_S * C_S) *ᵥ bS c) : Fin n → ℝ) := by
        rw [hA_cl_eq, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec (M := B),
          ← Matrix.mulVec_mulVec (M := L₁), hK₁_S (eS (bS c)), eS.symm_apply_apply,
          ← hAS_mul (bS c), ← hBS_mul (K_S *ᵥ bS c), ← hCS_mul (bS c), hL₁_mul (C_S *ᵥ bS c)]
        simp [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rw [hact]
      rcases r with i | r
      · rw [hrepr_inr _ (eS _).property i]; simp
      · rw [hrepr_S_inr _ r, ← Matrix.mulVecLin_apply, ← LinearMap.toMatrix_apply bS bS, hA_mat]
        simp
  have hB_conj : Tx * B * Tu⁻¹ =
      (Matrix.of (Sum.elim (fun _ _ ↦ 0) (primeIntegratorChainB q))).reindex
        e (Equiv.refl (Fin m)) := by
    rw [hTu_inv, ← linearMap_toMatrix_piBasisFun B,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bu e_m b e_n B.mulVecLin]
    ext r_idx j
    obtain ⟨r, rfl⟩ := e.surjective r_idx
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply]
    simp only [b, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Matrix.mulVecLin_apply]
    rw [(hBS_mul (bu j)).symm]
    rcases r with i | r
    · rw [hrepr_inr _ (eS _).property i]; rfl
    · rw [hrepr_S_inr _ r, ← Matrix.mulVecLin_apply, ← LinearMap.toMatrix_apply bu bS, hB_mat]
      rfl
  have hC_conj : Ty * C * Tx⁻¹ =
      (Matrix.of fun i ↦ Sum.elim (fun _ ↦ 0) (primeIntegratorChainC q i)).reindex
        (Equiv.refl (Fin m)) e := by
    rw [hTx_inv, ← linearMap_toMatrix_piBasisFun C,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b e_n by_ e_m C.mulVecLin]
    ext i c_idx
    obtain ⟨c, rfl⟩ := e.surjective c_idx
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply]
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Matrix.mulVecLin_apply]
    rcases c with j | c
    · rw [hb_inl j, (hKf₀' (bV j).val (bV j).property).2, map_zero, zero_apply]; rfl
    · rw [hb_inr c, ← hCS_mul (bS c), ← Matrix.mulVecLin_apply,
        ← LinearMap.toMatrix_apply bS by_, hC_mat]
      rfl
  refine ⟨Tx, Tu, Ty, Kf, L, hTx_unit, hTu_unit, hTy_unit, ?_⟩
  rw [isMorseNormalForm_iff]
  exact ⟨n₀, q, hdim, s, blocks, hblocks, hwf₀, hanti, hq1, hA_conj, hB_conj, hC_conj⟩

/-- **Invertibility and regularizability by output injection**: a square MIMO system `(A, B, C)`
over `ℝ` is invertible if and only if there exist an output injection `L` and an invertible
output transformation `Ty` such that `(A + L * C, B, Ty * C)` has regular relative degree. -/
theorem exists_outputInjection_hasRegularRelativeDegree_iff {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (L : Matrix (Fin n) (Fin m) ℝ) (Ty : Matrix (Fin m) (Fin m) ℝ),
      IsUnit Ty.det ∧ HasRegularRelativeDegree (A + L * C) B (Ty * C)) ↔
      IsInvertibleMimoSystem A B C := by
  constructor
  · rintro ⟨L, Ty, hTy, hreg⟩
    have hidx := invertibilityIndex_eq_of_hasRegularRelativeDegree hreg
    have hrank_eq : ∀ i : ℕ,
        (invertibilityMatrix (A + L * C) B (Ty * C) i).rank =
          (invertibilityMatrix A B C i).rank := fun i ↦ by
      have hAC : A + L * C = A + (L * Ty⁻¹) * (Ty * C) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ty⁻¹ Ty C, Matrix.nonsing_inv_mul Ty hTy,
          Matrix.one_mul]
      rw [hAC, rank_invertibilityMatrix_add_mul_right,
        ← rank_invertibilityMatrix_equiv A B C 1 1 Ty (by simp) (by simp) hTy i]
      simp
    have hidx_eq : invertibilityIndex (A + L * C) B (Ty * C) n = invertibilityIndex A B C n := by
      rcases n with _ | n' <;> simp [invertibilityIndex_succ, hrank_eq]
    rw [hidx_eq] at hidx
    exact (isInvertibleMimoSystem_iff_invertibilityIndex_eq A B C).mpr hidx
  · intro hinv
    obtain ⟨Tx, Tu, Ty, Kf, L, hTx, hTu, hTy, hMNF⟩ := exists_morseNormalForm hinv
    have hreg := hasRegularRelativeDegree_of_isMorseNormalForm hMNF
    rw [show Ty * C * Tx⁻¹ = (Ty * C) * Tx⁻¹ from rfl,
      hasRegularRelativeDegree_conj_iff _ _ _ Tx Tu hTx hTu,
      show A + B * Kf + L * C = (A + L * C) + B * Kf by abel,
      hasRegularRelativeDegree_add_mul_left_iff] at hreg
    exact ⟨L, Ty, hTy, hreg⟩

end MainTheorems

end Matrix
end
