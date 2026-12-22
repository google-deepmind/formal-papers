module

public import PaperLib.AlgebraicGeometry.Singularity.InvertiblePolynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Kreuzer--Skarke Atomic Chain and Loop Exponent Matrices

Combinatorial and algebraic singularity theory of the Kreuzer--Skarke atomic Fermat, chain, and
loop exponent blocks $C(a), L(a) \in M_n(\mathbb{N})$ and their block-diagonal Thom--Sebastiani
sums. By the Kreuzer--Skarke classification, every canonical invertible polynomial with an isolated
singularity at the origin decomposes up to variable and monomial permutation into such atomic
blocks. This module establishes sharp determinant lower bounds, strict $(0, 1)$ rational variable
weight estimates, exact isolated-critical-locus characterizations over algebraically closed fields,
index-reversal transpose conjugations, and Berglund--Hübsch transpose invariance for arbitrary
block-diagonal sums of canonical atomic blocks.

## Main definitions

- `Matrix.IsCanonicalExponentTuple`: canonical exponent condition $a_i \ge 2$ for all $i$.
- `Matrix.chainExponentMatrix`: the $n \times n$ atomic chain matrix
  $C(a)_{i, j} = a_i \delta_{i, j} + \delta_{i + 1, j}$.
- `Matrix.loopExponentMatrix`: the $n \times n$ atomic loop matrix
  $L(a)_{i, j} = a_i \delta_{i, j} + \delta_{(i + 1) \bmod n, j}$.
- `Matrix.AtomicExponentBlock`: inductive family of $1$-variable Fermat blocks, $(m + 2)$-variable
  chain blocks, and $(m + 2)$-variable loop blocks, together with `AtomicExponentBlock.size`,
  `AtomicExponentBlock.toMatrix`, `AtomicExponentBlock.IsCanonical`, `AtomicExponentBlock.dual`,
  and `AtomicExponentBlock.dualEquiv`.
- `Matrix.atomicBlockListSize`, `Matrix.atomicBlockListMatrix`: total variable count and iterated
  block-diagonal sum matrix of a list of atomic blocks.
- `Matrix.d4ExponentMatrix`, `Matrix.loop22ExponentMatrix`: concrete $2 \times 2$ chain and loop
  witness matrices.

## Main results

- `Matrix.invertiblePoly_chainExponentMatrix`, `Matrix.invertiblePoly_loopExponentMatrix`: explicit
  monomial expansions of $W_{C(a)}$ and $W_{L(a)}$.
- `Matrix.det_chainExponentMatrix`, `Matrix.det_chainExponentMatrix_ge_two_pow`,
  `Matrix.det_loopExponentMatrix`, `Matrix.det_loopExponentMatrix_ge_two_pow_sub_one`: exact integer
  determinants and sharp lower bounds $\ge 2^n$ and $\ge 2^n - 1 > 0$.
- `Matrix.rationalWeight_chainExponentMatrix_mem_Ioo`,
  `Matrix.rationalWeight_loopExponentMatrix_mem_Ioo`,
  `Matrix.hasPositiveRationalWeights_chainExponentMatrix`,
  `Matrix.hasPositiveRationalWeights_loopExponentMatrix`: strict $(0, 1)$ rational weights and
  positivity for canonical chain and loop matrices.
- `Matrix.reindex_revPerm_chainExponentMatrix_transpose`,
  `Matrix.reindex_revPerm_loopExponentMatrix_transpose`,
  `Matrix.AtomicExponentBlock.reindex_dualEquiv_toMatrix_transpose`: index-reversal conjugation of
  transposes back to reversed-exponent atomic blocks.
- `Matrix.isolated_crit_chainExponentMatrix_iff`, `Matrix.isolated_crit_loopExponentMatrix_iff`:
  over an algebraically closed field $K$, a canonical chain or loop block has an isolated critical
  point at $0 \in K^n$ iff $(\det M_{\mathbb{Z}})_K \neq 0$.
- `Matrix.hasPositiveRationalWeights_atomicBlockListMatrix`,
  `Matrix.hasPositiveRationalWeights_atomicBlockListMatrix_transpose`,
  `Matrix.isolated_crit_atomicBlockListMatrix_iff`,
  `Matrix.isolated_crit_atomicBlockListMatrix_transpose_iff`: positive rational weights and
  Berglund--Hübsch transpose preservation of isolated critical loci for block-diagonal sums of
  canonical atomic blocks.

## Notation

For $a : \mathrm{Fin}\,n \to \mathbb{N}$, $C(a)$ denotes `Matrix.chainExponentMatrix a`, $L(a)$
denotes `Matrix.loopExponentMatrix a`, and $\mathrm{rev}$ denotes `Fin.rev` / `Fin.revPerm`.

## Implementation notes

- All results are proved under standard Lean axioms.
- `AtomicExponentBlock.size` and `atomicBlockListSize` are marked `@[expose, reducible]` so
  dependent `Fin` matrix dimensions unfold definitionally across module boundaries.
- The loop isolated-critical-locus criterion uses torus-coordinate extraction via adjugate powers
  of $D$-th roots over `[IsAlgClosed K]` when $(\det L(a)_{\mathbb{Z}})_K = 0$.

## References

- M. Kreuzer and H. Skarke, *On the classification of quasihomogeneous functions*, Communications
  in Mathematical Physics **150** (1992), 137–147.
- P. Berglund and T. Hübsch, *A generalized construction of mirror manifolds*, Nuclear Physics B
  **393** (1993), 377–391.
- M. Krawitz, *FJRW rings and Landau–Ginzburg mirror symmetry*, PhD thesis, University of Michigan,
  2010.
* Alexander Belavin, Vladimir Belavin, Gleb Koshevoy, *Periods of the multiple
  Berglund–Hübsch–Krawitz mirrors*, arXiv:2012.03320 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section AtomicChainAndLoopBlocks

/-- An exponent tuple $a : \mathrm{Fin}\,n \to \mathbb{N}$ is canonical if $a_i \ge 2$ for all $i$.
-/
def IsCanonicalExponentTuple {n : ℕ} (a : Fin n → ℕ) : Prop := ∀ i : Fin n, 2 ≤ a i

/-- Unfolding characterization of `Matrix.IsCanonicalExponentTuple`. -/
@[grind =] theorem isCanonicalExponentTuple_iff {n : ℕ} (a : Fin n → ℕ) :
    IsCanonicalExponentTuple a ↔ ∀ i : Fin n, 2 ≤ a i := by rfl

/-- Reversing indices preserves `Matrix.IsCanonicalExponentTuple`. -/
theorem isCanonicalExponentTuple_comp_rev_iff {n : ℕ} (a : Fin n → ℕ) :
    IsCanonicalExponentTuple (a ∘ Fin.rev) ↔ IsCanonicalExponentTuple a :=
  ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h i.rev⟩

/-- The $n \times n$ **atomic chain exponent matrix** $C(a)$ with entries
$C(a)_{i, j} = a_i \delta_{i, j} + \delta_{i + 1, j}$. -/
def chainExponentMatrix {n : ℕ} (a : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  of fun i j ↦ (if i = j then a i else 0) + (if i.val + 1 = j.val then 1 else 0)

/-- Definitional matrix formula for `Matrix.chainExponentMatrix`. -/
theorem chainExponentMatrix_def {n : ℕ} (a : Fin n → ℕ) : chainExponentMatrix a =
    of fun i j ↦ (if i = j then a i else 0) + (if i.val + 1 = j.val then 1 else 0) := by rfl

/-- Entry formula for `Matrix.chainExponentMatrix`. -/
@[simp, grind =] theorem chainExponentMatrix_apply {n : ℕ} (a : Fin n → ℕ) (i j : Fin n) :
    chainExponentMatrix a i j =
      (if i = j then a i else 0) + (if i.val + 1 = j.val then 1 else 0) := by rfl

private lemma prod_erase_pair_eq {ι M : Type*} [Fintype ι] [CommMonoid M] {i j : ι} (hij : j ≠ i)
    (f : ι → M) (h0 : ∀ k : ι, k ≠ i → k ≠ j → f k = 1) : (∏ k : ι, f k) = f i * f j := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun k hk ↦ h0 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1, mul_one]

private lemma sum_erase_pair_eq {ι M : Type*} [Fintype ι] [AddCommMonoid M] {i j : ι}
    (hij : j ≠ i) (f : ι → M) (h0 : ∀ k : ι, k ≠ i → k ≠ j → f k = 0) :
    (∑ k : ι, f k) = f i + f j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
    Finset.sum_eq_zero fun k hk ↦ h0 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1, add_zero]

private lemma chainExponentMatrix_eq_zero_of_ne {n : ℕ} (a : Fin n → ℕ) {i j : Fin n}
    (hij : i ≠ j) (hsup : i.val + 1 ≠ j.val) : chainExponentMatrix a i j = 0 := by simp [hij, hsup]

/-- Explicit monomial expansion of $W_{C(a)}$:
$W_{C(a)} = \sum_{i = 0}^{n - 2} X_i^{a_i} X_{i + 1} + X_{n - 1}^{a_{n - 1}}$ (for $n = m + 1$). -/
theorem invertiblePoly_chainExponentMatrix {R : Type*} [CommSemiring R] {m : ℕ}
    (a : Fin (m + 1) → ℕ) :
    MvPolynomial.invertiblePoly R (chainExponentMatrix a) =
      (∑ i : Fin m, (MvPolynomial.X i.castSucc : MvPolynomial (Fin (m + 1)) R) ^ a i.castSucc *
        MvPolynomial.X i.succ) +
        (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) ^ a (Fin.last m) := by
  rw [MvPolynomial.invertiblePoly_def, Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : i.succ ≠ i.castSucc := fun h ↦ by
      have hv := congrArg Fin.val h; rw [Fin.val_succ, Fin.val_castSucc] at hv; omega
    rw [prod_erase_pair_eq hne _ fun j hjc hjs ↦ by
      rw [chainExponentMatrix_eq_zero_of_ne a hjc.symm
        (fun h ↦ hjs (Fin.ext (by rw [Fin.val_succ, ← h, Fin.val_castSucc]))), pow_zero],
      show chainExponentMatrix a i.castSucc i.castSucc = a i.castSucc by simp,
      show chainExponentMatrix a i.castSucc i.succ = 1 by
        rw [chainExponentMatrix_apply, ite_eq_right hne.symm,
          ite_eq_left (by rw [Fin.val_castSucc, Fin.val_succ]), zero_add], pow_one]
  · rw [Finset.prod_eq_single (Fin.last m) (fun j _ hjl ↦ by
      rw [chainExponentMatrix_eq_zero_of_ne a hjl.symm
        (by rw [Fin.val_last]; have := j.isLt; omega), pow_zero])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      show chainExponentMatrix a (Fin.last m) (Fin.last m) = a (Fin.last m) by simp]

/-- Integer determinant of `Matrix.chainExponentMatrix`: $\det C(a)_{\mathbb{Z}} = \prod_i a_i$. -/
@[simp, grind =] theorem det_chainExponentMatrix {n : ℕ} (a : Fin n → ℕ) :
    ((chainExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det = ∏ i : Fin n, (a i : ℤ) := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp
  · intro i j hij
    have hlt : j.val < i.val := hij
    simp [chainExponentMatrix, show i ≠ j from ne_of_gt hij, show i.val + 1 ≠ j.val by omega]

/-- Exponential lower bound $\det C(a)_{\mathbb{Z}} \ge 2^n$ for canonical $a_i \ge 2$. -/
theorem det_chainExponentMatrix_ge_two_pow {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) :
    (2 : ℤ) ^ n ≤ ((chainExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det := by
  rw [det_chainExponentMatrix]
  have hnat : 2 ^ n ≤ ∏ i : Fin n, a i := by
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ ha i
  exact_mod_cast hnat

/-- `chainExponentMatrix a` is non-singular iff every diagonal entry $a_i \neq 0$. -/
theorem isNonsingularExponent_chainExponentMatrix_iff {n : ℕ} (a : Fin n → ℕ) :
    IsNonsingularExponent (chainExponentMatrix a) ↔ ∀ i : Fin n, a i ≠ 0 := by
  rw [isNonsingularExponent_iff, det_chainExponentMatrix, Finset.prod_ne_zero_iff]; simp

/-- The $n \times n$ **atomic loop exponent matrix** $L(a)$ with entries
$L(a)_{i, j} = a_i \delta_{i, j} + \delta_{(i + 1) \bmod n, j}$. -/
def loopExponentMatrix {n : ℕ} (a : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  of fun i j ↦ (if i = j then a i else 0) + (if (i.val + 1) % n = j.val then 1 else 0)

/-- Definitional matrix formula for `Matrix.loopExponentMatrix`. -/
theorem loopExponentMatrix_def {n : ℕ} (a : Fin n → ℕ) : loopExponentMatrix a =
    of fun i j ↦ (if i = j then a i else 0) + (if (i.val + 1) % n = j.val then 1 else 0) := by rfl

/-- Entry formula for `Matrix.loopExponentMatrix`. -/
@[simp, grind =] theorem loopExponentMatrix_apply {n : ℕ} (a : Fin n → ℕ) (i j : Fin n) :
    loopExponentMatrix a i j =
      (if i = j then a i else 0) + (if (i.val + 1) % n = j.val then 1 else 0) := by rfl

private lemma coe_finRotate_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate]
    by_cases hlast : i = Fin.last m
    · subst hlast; simp
    · simp [hlast, Nat.mod_eq_of_lt
        (show i.val + 1 < m + 1 by have := Fin.val_lt_last hlast; omega)]

private lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i :=
  Equiv.Perm.mem_supportFinset_iff.mp
    (by rw [supportFinset_finRotate_of_le hn]; exact Finset.mem_univ i)

private lemma loopExponentMatrix_diag {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) (i : Fin n) :
    loopExponentMatrix a i i = a i := by
  have hmod : (i.val + 1) % n ≠ i.val := by
    rw [← coe_finRotate_mod (by omega) i]; exact fun h ↦ finRotate_ne_self hn i (Fin.ext h)
  simp [hmod]

private lemma loopExponentMatrix_finRotate {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) (i : Fin n) :
    loopExponentMatrix a i (finRotate n i) = 1 := by
  rw [loopExponentMatrix_apply, ite_eq_right (finRotate_ne_self hn i).symm,
    ite_eq_left (coe_finRotate_mod (by omega) i).symm, zero_add]

private lemma loopExponentMatrix_eq_zero_of_ne {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) {i j : Fin n}
    (hij : j ≠ i) (hrot : j ≠ finRotate n i) : loopExponentMatrix a i j = 0 := by
  have hmod : (i.val + 1) % n ≠ j.val := by
    rw [← coe_finRotate_mod (by omega) i]; exact fun h ↦ hrot (Fin.ext h.symm)
  simp [hij.symm, hmod]

/-- Explicit monomial expansion of $W_{L(a)}$ ($n \ge 2$):
$W_{L(a)} = \sum_{i = 0}^{n - 1} X_i^{a_i} X_{(i + 1) \bmod n}$. -/
theorem invertiblePoly_loopExponentMatrix {R : Type*} [CommSemiring R] {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℕ) :
    MvPolynomial.invertiblePoly R (loopExponentMatrix a) =
      ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ a i *
        MvPolynomial.X (finRotate n i) := by
  rw [MvPolynomial.invertiblePoly_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_erase_pair_eq (finRotate_ne_self hn i) _ fun j hji hjr ↦ by
    rw [loopExponentMatrix_eq_zero_of_ne hn a hji hjr, pow_zero],
    loopExponentMatrix_diag hn, loopExponentMatrix_finRotate hn, pow_one]

private lemma perm_apply_pow_eq_of_sameCycle {n : ℕ} {τ : Equiv.Perm (Fin n)} {x y : Fin n}
    (hsc : τ.SameCycle x y) : ∃ k : ℕ, (τ ^ k) x = y := by
  obtain ⟨m, hm⟩ := hsc
  have hord : 0 < orderOf τ := (isOfFinOrder_of_finite τ).orderOf_pos
  refine ⟨(m % (orderOf τ : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity)), zpow_mod_orderOf]
  exact hm

/-- For $n \ge 2$, $\det L(a)_{\mathbb{Z}} = \prod_i a_i + (-1)^{n - 1}$. -/
theorem det_loopExponentMatrix {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) :
    ((loopExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det =
      (∏ i : Fin n, (a i : ℤ)) + (-1 : ℤ) ^ (n - 1) := by
  let M : Matrix (Fin n) (Fin n) ℤ := (loopExponentMatrix a).map (Nat.cast : ℕ → ℤ)
  change M.det = _; rw [← det_transpose, det_apply]
  have hne : (1 : Equiv.Perm (Fin n)) ≠ finRotate n := fun heq ↦
    finRotate_ne_self hn ⟨0, by omega⟩ (DFunLike.congr_fun heq.symm ⟨0, by omega⟩)
  have hperm : ∀ σ : Equiv.Perm (Fin n), (∀ i, σ i = i ∨ σ i = finRotate n i) →
      σ = 1 ∨ σ = finRotate n := fun σ hσ ↦ by
    by_cases hex : ∃ i, σ i = i
    · left; obtain ⟨i₀, hi₀⟩ := hex
      have hstep : ∀ x : Fin n, σ (finRotate n x) = finRotate n x → σ x = x := fun x hx ↦
        (hσ x).resolve_right fun h2 ↦ finRotate_ne_self hn x (σ.injective (hx.trans h2.symm))
      have hpow : ∀ (k : ℕ) (x : Fin n), σ ((finRotate n ^ k) x) = (finRotate n ^ k) x → σ x = x :=
        fun k ↦ Nat.rec (fun _ hx ↦ by simpa using hx)
          (fun _ ih x hx ↦ hstep x (ih _ (by rwa [pow_succ, Equiv.Perm.mul_apply] at hx))) k
      ext x
      obtain ⟨k, hk⟩ := perm_apply_pow_eq_of_sameCycle ((isCycle_finRotate_of_le hn).sameCycle
        (finRotate_ne_self hn x) (finRotate_ne_self hn i₀))
      exact congrArg Fin.val (hpow k x (hk.symm ▸ hi₀))
    · right; ext i; exact congrArg Fin.val ((hσ i).resolve_left fun h ↦ hex ⟨i, h⟩)
  have hsub : ∀ σ : Equiv.Perm (Fin n), σ ∉ ({1, finRotate n} : Finset (Equiv.Perm (Fin n))) →
      Equiv.Perm.sign σ • (∏ i : Fin n, Mᵀ (σ i) i) = 0 := fun σ hnot ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hex : ∃ i : Fin n, σ i ≠ i ∧ σ i ≠ finRotate n i := by
      by_contra hall; push Not at hall
      exact (hperm σ fun i ↦ or_iff_not_imp_left.mpr (hall i)).elim hnot.1 hnot.2
    obtain ⟨i, hi1, hi2⟩ := hex
    have hzero : Mᵀ (σ i) i = 0 := by
      change ((loopExponentMatrix a i (σ i) : ℕ) : ℤ) = 0
      rw [loopExponentMatrix_eq_zero_of_ne hn a hi1 hi2, Nat.cast_zero]
    rw [Finset.prod_eq_zero (f := fun j ↦ Mᵀ (σ j) j) (Finset.mem_univ i) hzero, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ {1, finRotate n}) fun σ _ ↦ hsub σ,
    Finset.sum_pair hne]
  have h1 : (∏ i : Fin n, Mᵀ ((1 : Equiv.Perm (Fin n)) i) i) = ∏ i : Fin n, (a i : ℤ) :=
    Finset.prod_congr rfl fun i _ ↦ congrArg (Nat.cast : ℕ → ℤ) (loopExponentMatrix_diag hn a i)
  have hrot : (∏ i : Fin n, Mᵀ (finRotate n i) i) = 1 := Finset.prod_eq_one fun i _ ↦
    congrArg (Nat.cast : ℕ → ℤ) (loopExponentMatrix_finRotate hn a i)
  rw [Equiv.Perm.sign_one, one_smul, h1, hrot, sign_finRotate, Units.smul_def, zsmul_one]
  push_cast; rfl

private lemma four_le_two_pow {n : ℕ} (hn : 2 ≤ n) : (4 : ℤ) ≤ (2 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [pow_add]
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by norm_num))

/-- Sharp exponential lower bound $\det L(a)_{\mathbb{Z}} \ge 2^n - 1 > 0$ ($n \ge 2$,
$a_i \ge 2$). -/
theorem det_loopExponentMatrix_ge_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 2 ≤ a i) :
    0 < (2 : ℤ) ^ n - 1 ∧ (2 : ℤ) ^ n - 1 ≤ ((loopExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det :=
  by
  rw [det_loopExponentMatrix hn a]
  have hnat : 2 ^ n ≤ ∏ i : Fin n, a i := by
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ ha i
  have hprod : (2 : ℤ) ^ n ≤ ∏ i : Fin n, (a i : ℤ) := by exact_mod_cast hnat
  have hpow4 := four_le_two_pow hn
  refine ⟨by linarith, ?_⟩; rcases neg_one_pow_eq_or ℤ (n - 1) with h1 | hm1 <;> linarith

private lemma det_loopExponentMatrix_ge_three {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 2 ≤ a i) : 3 ≤ ((loopExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det := by
  linarith [four_le_two_pow hn, (det_loopExponentMatrix_ge_two_pow_sub_one hn ha).2]

/-- Canonical loop exponent matrices ($n \ge 2$, $a_i \ge 2$) are non-singular. -/
theorem isNonsingularExponent_loopExponentMatrix {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 2 ≤ a i) : IsNonsingularExponent (loopExponentMatrix a) := by
  rw [isNonsingularExponent_iff]; have := det_loopExponentMatrix_ge_three hn ha; omega

/-- Rational weight bounds $0 < (q_{C(a)})_j < 1$ for canonical chain matrices ($a_i \ge 2$). -/
theorem rationalWeight_chainExponentMatrix_mem_Ioo {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 2 ≤ a i) (j : Fin n) :
    0 < rationalWeight (chainExponentMatrix a) j ∧
      rationalWeight (chainExponentMatrix a) j < 1 := by
  have hns : IsNonsingularExponent (chainExponentMatrix a) :=
    (isNonsingularExponent_chainExponentMatrix_iff a).mpr fun i ↦ by have := ha i; omega
  have hstep : ∀ d : ℕ, ∀ k : Fin n, n - 1 - k.val = d →
      0 < rationalWeight (chainExponentMatrix a) k ∧
        rationalWeight (chainExponentMatrix a) k < 1 := fun d ↦ by
    induction d with
    | zero =>
      intro k hk
      have hrow := hns.sum_mul_rationalWeight k
      rw [Finset.sum_eq_single k
        (fun m _ hmk ↦ by simp [hmk.symm, show k.val + 1 ≠ m.val by omega])
        (fun h ↦ False.elim (h (Finset.mem_univ k)))] at hrow
      simp only [chainExponentMatrix_apply, ↓reduceIte, Nat.add_eq_left, one_ne_zero, add_zero]
        at hrow
      have hak2 : (2 : ℚ) ≤ (a k : ℚ) := by exact_mod_cast ha k
      exact ⟨by nlinarith, by nlinarith⟩
    | succ d ih =>
      intro k hk
      let k1 : Fin n := ⟨k.val + 1, by omega⟩
      have hk1_ne : k1 ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [k1] at this; omega
      rcases ih k1 (by dsimp [k1]; omega) with ⟨hq1_pos, hq1_lt⟩
      have hrow := hns.sum_mul_rationalWeight k
      rw [sum_erase_pair_eq hk1_ne _ fun m hmk hmk1 ↦ by
        simp [hmk.symm, show k.val + 1 ≠ m.val from fun h ↦ hmk1 (Fin.ext h.symm)]] at hrow
      rw [show chainExponentMatrix a k k = a k by simp,
        show chainExponentMatrix a k k1 = 1 by
          rw [chainExponentMatrix_apply, ite_eq_right hk1_ne.symm, ite_eq_left rfl, zero_add],
        Nat.cast_one, one_mul] at hrow
      have hak2 : (2 : ℚ) ≤ (a k : ℚ) := by exact_mod_cast ha k
      exact ⟨by nlinarith, by nlinarith⟩
  exact hstep (n - 1 - j.val) j rfl

/-- Canonical chain matrices ($a_i \ge 2$) satisfy `Matrix.HasPositiveRationalWeights`. -/
theorem hasPositiveRationalWeights_chainExponentMatrix {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 2 ≤ a i) : HasPositiveRationalWeights (chainExponentMatrix a) :=
  (hasPositiveRationalWeights_iff _).mpr
    ⟨(isNonsingularExponent_chainExponentMatrix_iff a).mpr fun i ↦ by have := ha i; omega,
      fun j ↦ (rationalWeight_chainExponentMatrix_mem_Ioo ha j).1⟩

/-- Rational weight bounds $0 < (q_{L(a)})_j < 1$ for canonical loop matrices ($n \ge 2$,
$a_i \ge 2$). -/
theorem rationalWeight_loopExponentMatrix_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 2 ≤ a i) (j : Fin n) :
    0 < rationalWeight (loopExponentMatrix a) j ∧
      rationalWeight (loopExponentMatrix a) j < 1 := by
  have hns := isNonsingularExponent_loopExponentMatrix hn ha
  have hrow_eq : ∀ i : Fin n, (a i : ℚ) * rationalWeight (loopExponentMatrix a) i +
      rationalWeight (loopExponentMatrix a) (finRotate n i) = 1 := fun i ↦ by
    have hrow := hns.sum_mul_rationalWeight i
    rw [sum_erase_pair_eq (finRotate_ne_self hn i) _ fun m hmi hmr ↦ by
      rw [loopExponentMatrix_eq_zero_of_ne hn a hmi hmr, Nat.cast_zero, zero_mul],
      loopExponentMatrix_diag hn, loopExponentMatrix_finRotate hn, Nat.cast_one, one_mul] at hrow
    exact hrow
  let r : Fin n → ℚ := fun i ↦ 2 * rationalWeight (loopExponentMatrix a) i - 1
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |r i|)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hrel : ∀ i : Fin n, (a i : ℚ) * r i = -((a i : ℚ) - 1) - r (finRotate n i) := fun i ↦ by
    dsimp [r]; linarith [hrow_eq i]
  have habs : ∀ i : Fin n, (a i : ℚ) * |r i| ≤ ((a i : ℚ) - 1) + |r (finRotate n i)| := fun i ↦ by
    have hai2 : (2 : ℚ) ≤ (a i : ℚ) := by exact_mod_cast ha i
    calc (a i : ℚ) * |r i| = |(a i : ℚ) * r i| := by rw [abs_mul, Nat.abs_cast]
      _ = |((a i : ℚ) - 1) + r (finRotate n i)| := by
          rw [show (a i : ℚ) * r i = -(((a i : ℚ) - 1) + r (finRotate n i)) by linarith [hrel i],
            abs_neg]
      _ ≤ ((a i : ℚ) - 1) + |r (finRotate n i)| := by
          simpa [abs_of_nonneg (show (0 : ℚ) ≤ (a i : ℚ) - 1 by linarith)] using abs_add_le
            ((a i : ℚ) - 1) (r (finRotate n i))
  have hle1 : |r i₀| ≤ 1 := by
    have hai0 : (2 : ℚ) ≤ (a i₀ : ℚ) := by exact_mod_cast ha i₀
    nlinarith [habs i₀, hi₀_max (finRotate n i₀) (Finset.mem_univ _)]
  have hlt1 : |r i₀| < 1 := lt_of_le_of_ne hle1 fun heq1 ↦ by
    have hb0 := habs i₀; rw [heq1, mul_one] at hb0
    have hmax1 := (hi₀_max (finRotate n i₀) (Finset.mem_univ _)).trans heq1.le
    have hrot_abs : |r (finRotate n i₀)| = 1 := by linarith
    have hai0 : (2 : ℚ) ≤ (a i₀ : ℚ) := by exact_mod_cast ha i₀
    have hr1 : r (finRotate n i₀) = 1 :=
      (eq_or_eq_neg_of_abs_eq hrot_abs).resolve_right fun hneg ↦ by
        have habs0 : |(a i₀ : ℚ) * r i₀| = (a i₀ : ℚ) := by
          rw [abs_mul, Nat.abs_cast, heq1, mul_one]
        rw [show (a i₀ : ℚ) * r i₀ = 2 - (a i₀ : ℚ) by linarith [hrel i₀, hneg],
          abs_of_nonpos (by linarith)] at habs0
        linarith
    let i₁ := finRotate n i₀
    have hrel1 := hrel i₁; rw [show r i₁ = 1 from hr1, mul_one] at hrel1
    have hai1 : (2 : ℚ) ≤ (a i₁ : ℚ) := by exact_mod_cast ha i₁
    have hmax2 := (hi₀_max (finRotate n i₁) (Finset.mem_univ _)).trans heq1.le
    rw [show r (finRotate n i₁) = 1 - 2 * (a i₁ : ℚ) by linarith, abs_le] at hmax2; linarith
  have hj_lt1 := abs_lt.mp (lt_of_le_of_lt (hi₀_max j (Finset.mem_univ j)) hlt1)
  dsimp [r] at hj_lt1; exact ⟨by linarith, by linarith⟩

/-- Canonical loop matrices ($n \ge 2$, $a_i \ge 2$) satisfy `Matrix.HasPositiveRationalWeights`. -/
theorem hasPositiveRationalWeights_loopExponentMatrix {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 2 ≤ a i) : HasPositiveRationalWeights (loopExponentMatrix a) :=
  (hasPositiveRationalWeights_iff _).mpr
    ⟨isNonsingularExponent_loopExponentMatrix hn ha,
      fun j ↦ (rationalWeight_loopExponentMatrix_mem_Ioo hn ha j).1⟩

/-- Reversing the order of indices conjugates $L(a)^{\mathsf{T}}$ to $L(a \circ \mathrm{rev})$. -/
theorem reindex_revPerm_loopExponentMatrix_transpose {n : ℕ} (a : Fin n → ℕ) :
    reindex Fin.revPerm Fin.revPerm (loopExponentMatrix a)ᵀ = loopExponentMatrix (a ∘ Fin.rev) := by
  ext i j; simp only [reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    transpose_apply, loopExponentMatrix_apply, Function.comp_apply]
  have heq_diag : (j.rev = i.rev) ↔ (i = j) := ⟨fun h ↦ Fin.rev_injective h.symm, fun h ↦ h ▸ rfl⟩
  have heq_sup : (((j.rev).val + 1) % n = (i.rev).val) ↔ ((i.val + 1) % n = j.val) := by
    simp only [Fin.val_rev]
    have hmj : (n - (j.val + 1) + 1) % n = if j.val = 0 then 0 else n - j.val := by
      split_ifs with hj0
      · rw [show n - (j.val + 1) + 1 = n by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hmi : (i.val + 1) % n = if i.val + 1 = n then 0 else i.val + 1 := by
      split_ifs with hi_last
      · rw [hi_last, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmj, hmi]; split_ifs <;> omega
  rw [if_congr heq_diag rfl rfl, if_congr heq_sup rfl rfl]; by_cases hij : i = j <;> simp [hij]

/-- Reversing the order of indices conjugates $C(a)^{\mathsf{T}}$ to $C(a \circ \mathrm{rev})$. -/
theorem reindex_revPerm_chainExponentMatrix_transpose {n : ℕ} (a : Fin n → ℕ) :
    reindex Fin.revPerm Fin.revPerm (chainExponentMatrix a)ᵀ =
      chainExponentMatrix (a ∘ Fin.rev) := by
  ext i j; simp only [reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    transpose_apply, chainExponentMatrix_apply, Function.comp_apply]
  have heq_diag : (j.rev = i.rev) ↔ (i = j) := ⟨fun h ↦ Fin.rev_injective h.symm, fun h ↦ h ▸ rfl⟩
  have heq_sup : ((j.rev).val + 1 = (i.rev).val) ↔ (i.val + 1 = j.val) := by
    simp only [Fin.val_rev]; omega
  rw [if_congr heq_diag rfl rfl, if_congr heq_sup rfl rfl]; by_cases hij : i = j <;> simp [hij]

private lemma eval_pderiv_zero_of_diag_ge_two {ι R : Type*} [Fintype ι] [CommSemiring R]
    {A : Matrix ι ι ℕ} (hcan : ∀ i, 2 ≤ A i i) (j : ι) :
    (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly R A)).eval 0 = 0 := by
  classical
  rw [MvPolynomial.pderiv_invertiblePoly, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, map_prod, Pi.zero_apply]
  by_cases hij : i = j
  · subst hij; rw [zero_pow (by have := hcan i; omega), zero_mul, mul_zero]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      (by rw [map_pow, MvPolynomial.eval_X, Pi.zero_apply, zero_pow (by have := hcan i; omega)]),
      mul_zero, mul_zero]

private lemma isolated_crit_reindex_iff {ι ι' K : Type*} [Fintype ι] [Fintype ι'] [CommSemiring K]
    (e : ι ≃ ι') (A : Matrix ι ι ℕ) :
    (∀ x : ι' → K,
      (∀ j', (MvPolynomial.pderiv j' (MvPolynomial.invertiblePoly K (reindex e e A))).eval x = 0) →
        x = 0) ↔
    (∀ x : ι → K,
      (∀ j, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K A)).eval x = 0) → x = 0) := by
  rw [MvPolynomial.invertiblePoly_reindex e A]; refine ⟨fun h x hx ↦ ?_, fun h x' hx' ↦ ?_⟩
  · have h0 := h (x ∘ e.symm) fun j' ↦ by
      obtain ⟨j, rfl⟩ := e.surjective j'
      rw [MvPolynomial.pderiv_rename e.injective, MvPolynomial.eval_rename]
      simpa [Function.comp_def] using hx j
    ext i; simpa using congrFun h0 (e i)
  · have h0 := h (x' ∘ e) fun j ↦ by
      have hj := hx' (e j)
      rwa [MvPolynomial.pderiv_rename e.injective, MvPolynomial.eval_rename] at hj
    ext i'; obtain ⟨i, rfl⟩ := e.surjective i'; exact congrFun h0 i

private lemma isolated_crit_fromBlocks_iff {ι₁ ι₂ K : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommSemiring K] {A₁ : Matrix ι₁ ι₁ ℕ} {A₂ : Matrix ι₂ ι₂ ℕ}
    (hc₁ : ∀ i, 2 ≤ A₁ i i) (hc₂ : ∀ i, 2 ≤ A₂ i i) :
    (∀ x : ι₁ ⊕ ι₂ → K,
      (∀ j, (MvPolynomial.pderiv j
        (MvPolynomial.invertiblePoly K (fromBlocks A₁ 0 0 A₂))).eval x = 0) → x = 0) ↔
    (∀ x₁ : ι₁ → K,
      (∀ j₁, (MvPolynomial.pderiv j₁ (MvPolynomial.invertiblePoly K A₁)).eval x₁ = 0) → x₁ = 0) ∧
    (∀ x₂ : ι₂ → K,
      (∀ j₂, (MvPolynomial.pderiv j₂ (MvPolynomial.invertiblePoly K A₂)).eval x₂ = 0) → x₂ = 0) :=
  by
  simp only [MvPolynomial.invertiblePoly_fromBlocks]
  refine ⟨fun h ↦ ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ x hx ↦ ?_⟩
  · refine funext fun i₁ ↦ congrFun (h (Sum.elim x₁ 0) fun j ↦ ?_) (Sum.inl i₁)
    rcases j with j₁ | j₂
    · rw [MvPolynomial.pderiv_inl_sebastianiThomJoin, MvPolynomial.eval_rename]
      simpa [Function.comp_def] using hx₁ j₁
    · simpa [MvPolynomial.pderiv_inr_sebastianiThomJoin, MvPolynomial.eval_rename]
        using eval_pderiv_zero_of_diag_ge_two hc₂ j₂
  · refine funext fun i₂ ↦ congrFun (h (Sum.elim 0 x₂) fun j ↦ ?_) (Sum.inr i₂)
    rcases j with j₁ | j₂
    · simpa [MvPolynomial.pderiv_inl_sebastianiThomJoin, MvPolynomial.eval_rename]
        using eval_pderiv_zero_of_diag_ge_two hc₁ j₁
    · rw [MvPolynomial.pderiv_inr_sebastianiThomJoin, MvPolynomial.eval_rename]
      simpa [Function.comp_def] using hx₂ j₂
  · have hx₁ : (x ∘ Sum.inl) = 0 := h₁ (x ∘ Sum.inl) fun j₁ ↦ by
      simpa [MvPolynomial.pderiv_inl_sebastianiThomJoin, MvPolynomial.eval_rename]
        using hx (Sum.inl j₁)
    have hx₂ : (x ∘ Sum.inr) = 0 := h₂ (x ∘ Sum.inr) fun j₂ ↦ by
      simpa [MvPolynomial.pderiv_inr_sebastianiThomJoin, MvPolynomial.eval_rename]
        using hx (Sum.inr j₂)
    refine funext fun | Sum.inl i₁ => congrFun hx₁ i₁ | Sum.inr i₂ => congrFun hx₂ i₂

private lemma eval_pderiv_chainExponentMatrix {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → ℕ) (x : Fin n → K) (j : Fin n) :
    (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K (chainExponentMatrix a))).eval x =
      (a j : K) * x j ^ (a j - 1) * (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 1) +
        (if hj : 0 < j.val then x ⟨j.val - 1, by omega⟩ ^ a ⟨j.val - 1, by omega⟩ else 0) := by
  rw [MvPolynomial.pderiv_invertiblePoly, map_sum]
  have row_j :
      (MvPolynomial.C (chainExponentMatrix a j j : K) *
        ((MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (chainExponentMatrix a j j - 1) *
          ∏ k ∈ Finset.univ.erase j,
            (MvPolynomial.X k : MvPolynomial (Fin n) K) ^ chainExponentMatrix a j k)).eval x =
      (a j : K) * x j ^ (a j - 1) * (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 1) := by
    have hdiag : chainExponentMatrix a j j = a j := by simp
    rw [hdiag, map_mul, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, map_prod,
      mul_assoc]; congr 2
    by_cases hlt : j.val + 1 < n
    · rw [dite_eq_left hlt]
      let j1 : Fin n := ⟨j.val + 1, hlt⟩
      have hj1_ne : j1 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
      rw [Finset.prod_eq_single j1
        (fun k hk hkj1 ↦ by simp [(Finset.mem_erase.mp hk).1.symm,
          show j.val + 1 ≠ k.val from fun h ↦ hkj1 (Fin.ext h.symm)])
        (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩)))]
      rw [show chainExponentMatrix a j j1 = 1 by
        rw [chainExponentMatrix_apply, ite_eq_right hj1_ne.symm, ite_eq_left rfl, zero_add],
        pow_one, MvPolynomial.eval_X]
    · rw [dite_eq_right hlt]; exact Finset.prod_eq_one fun k hk ↦ by
        simp [(Finset.mem_erase.mp hk).1.symm, show j.val + 1 ≠ k.val by omega]
  by_cases hj0 : 0 < j.val
  · rw [dite_eq_left hj0]
    let jp : Fin n := ⟨j.val - 1, by omega⟩
    have hjp_ne : jp ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [jp] at this; omega
    rw [sum_erase_pair_eq hjp_ne _ fun i hij hijp ↦ by
      have h0 : chainExponentMatrix a i j = 0 := by
        simp [hij, show i.val + 1 ≠ j.val from fun h ↦ hijp (Fin.ext (by dsimp [jp]; omega))]
      rw [h0, Nat.cast_zero, map_zero, zero_mul, map_zero], row_j]; congr 1
    have hsup : chainExponentMatrix a jp j = 1 := by
      rw [chainExponentMatrix_apply, ite_eq_right hjp_ne, ite_eq_left (by dsimp [jp]; omega),
        zero_add]
    rw [hsup, Nat.cast_one, map_one, one_mul, Nat.sub_self, pow_zero, one_mul, map_prod,
      Finset.prod_eq_single jp
        (fun k hk hkjp ↦ by simp [hkjp.symm, show jp.val + 1 ≠ k.val from
          fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (by dsimp [jp] at h; omega))])
        (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hjp_ne, Finset.mem_univ jp⟩)))]
    rw [show chainExponentMatrix a jp jp = a jp by simp, map_pow, MvPolynomial.eval_X]
  · rw [dite_eq_right hj0, add_zero, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [show chainExponentMatrix a i j = 0 by simp [hij, show i.val + 1 ≠ j.val by omega],
        Nat.cast_zero, map_zero, zero_mul, map_zero])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j)))]; exact row_j

/-- Over an algebraically closed field $K$, a canonical chain block $C(a)$ ($a_i \ge 2$) has an
isolated critical point at $0 \in K^n$ if and only if $(\det C(a)_{\mathbb{Z}})_K \neq 0$. -/
theorem isolated_crit_chainExponentMatrix_iff {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) :
    (∀ x : Fin n → K,
      (∀ j : Fin n,
        (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K (chainExponentMatrix a))).eval x =
          0) → x = 0) ↔
      (((chainExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det : K) ≠ 0 := by
  classical
  rw [det_chainExponentMatrix, Int.cast_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, Int.cast_natCast, forall_true_left]
  refine ⟨fun hiso i hai0 ↦ ?_, fun hane x hx ↦ ?_⟩
  · obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image
      (Finset.univ.filter fun k : Fin n ↦ (a k : K) = 0) Fin.val
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai0⟩⟩
    have har0 : (a r : K) = 0 := (Finset.mem_filter.mp hr_mem).2
    have hgt_ne : ∀ k : Fin n, r.val < k.val → (a k : K) ≠ 0 := fun k hrk hk0 ↦ by
      have hle := hr_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩); omega
    have hex : ∀ m : ℕ, m ≤ n - r.val →
        ∃ y : Fin n → K,
          (∀ k : Fin n, k.val < n - m → y k = 0) ∧
          (∀ k : Fin n, n - m ≤ k.val → y k ≠ 0) ∧
          (∀ j : Fin n, n - m < j.val →
            (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K (chainExponentMatrix a))).eval y
              = 0) := fun m hm ↦ by
      induction m with
      | zero => exact ⟨0, fun _ _ ↦ rfl, fun _ hk ↦ by omega, fun _ hj ↦ by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨y, hy0, hynz, hypd⟩
        let idx : Fin n := ⟨n - (m + 1), by omega⟩
        by_cases hm0 : m = 0
        · subst hm0
          refine ⟨fun k ↦ if k = idx then 1 else 0, fun k hk ↦ ?_, fun k hk ↦ ?_,
            fun _ hj ↦ by dsimp [idx] at hj; omega⟩
          · simp [show k ≠ idx from fun h ↦ by subst h; dsimp [idx] at hk; omega]
          · simp [show k = idx from Fin.ext (by dsimp [idx]; omega)]
        · let idx1 : Fin n := ⟨n - m, by omega⟩
          let rhs : K := -(a idx1 : K) * y idx1 ^ (a idx1 - 1) *
            (if h : idx1.val + 1 < n then y ⟨idx1.val + 1, h⟩ else 1)
          have hrhs_ne : rhs ≠ 0 := by
            refine mul_ne_zero
              (mul_ne_zero (neg_ne_zero.mpr (hgt_ne idx1 (by dsimp [idx1]; omega)))
                (pow_ne_zero _ (hynz idx1 (le_refl _)))) ?_
            split_ifs with h
            · exact hynz ⟨idx1.val + 1, h⟩ (by dsimp [idx1]; omega)
            · exact one_ne_zero
          obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq rhs
            (show 0 < a idx by have := ha idx; omega)
          have hz_ne : z ≠ 0 :=
            fun h0 ↦ hrhs_ne (by rw [← hz, h0, zero_pow (by have := ha idx; omega)])
          let y' : Fin n → K := fun k ↦ if k = idx then z else y k
          have hy'_abv : ∀ k : Fin n, n - m ≤ k.val → y' k = y k := fun k hk ↦ by
            simp [y', show k ≠ idx from fun h ↦ by subst h; dsimp [idx] at hk; omega]
          refine ⟨y', fun k hk ↦ ?_, fun k hk ↦ ?_, fun j hj ↦ ?_⟩
          · simp only [y',
              ite_eq_right (show k ≠ idx from fun h ↦ by subst h; dsimp [idx] at hk; omega)]
            exact hy0 k (by omega)
          · by_cases hk_eq : k = idx
            · simp [y', hk_eq, hz_ne]
            · have hk_ge : n - m ≤ k.val := by
                have hne : k.val ≠ idx.val := fun h ↦ hk_eq (Fin.ext h); dsimp [idx] at hne; omega
              rw [hy'_abv k hk_ge]; exact hynz k hk_ge
          · by_cases hj_eq : j = idx1
            · subst hj_eq
              rw [eval_pderiv_chainExponentMatrix,
                dite_eq_left (show 0 < idx1.val by dsimp [idx1]; omega)]
              have hprev : (⟨idx1.val - 1, by omega⟩ : Fin n) = idx :=
                Fin.ext (by dsimp [idx, idx1]; omega)
              rw [hprev, show y' idx = z by simp [y'], hy'_abv idx1 (le_refl _)]
              have hy'_next : (if h : idx1.val + 1 < n then y' ⟨idx1.val + 1, h⟩ else 1) =
                  (if h : idx1.val + 1 < n then y ⟨idx1.val + 1, h⟩ else 1) := by
                split_ifs with h
                · exact hy'_abv ⟨idx1.val + 1, h⟩ (by dsimp [idx1]; omega)
                · rfl
              rw [hy'_next, hz]; dsimp [rhs]; ring
            · have hj_gt : n - m < j.val := by
                have hne : j.val ≠ idx1.val := fun h ↦ hj_eq (Fin.ext h)
                dsimp [idx, idx1] at hj hne; omega
              rw [← hypd j hj_gt, eval_pderiv_chainExponentMatrix, eval_pderiv_chainExponentMatrix,
                dite_eq_left (by omega : 0 < j.val), dite_eq_left (by omega : 0 < j.val),
                hy'_abv j (by omega), hy'_abv ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
              congr 2; split_ifs with h
              · exact hy'_abv ⟨j.val + 1, h⟩ (by dsimp; omega)
              · rfl
    obtain ⟨y, hy0, hynz, hypd⟩ := hex (n - r.val) (le_refl _)
    rw [show n - (n - r.val) = r.val by omega] at hy0 hynz hypd
    refine hynz r (le_refl _) (congrFun (hiso y fun j ↦ ?_) r)
    by_cases hjle : j.val ≤ r.val
    · rw [eval_pderiv_chainExponentMatrix]
      have hfirst : (a j : K) * y j ^ (a j - 1) *
          (if h : j.val + 1 < n then y ⟨j.val + 1, h⟩ else 1) = 0 := by
        by_cases hjlt : j.val < r.val
        · rw [hy0 j hjlt, zero_pow (by have := ha j; omega), mul_zero, zero_mul]
        · rw [show j = r from Fin.ext (by omega), har0, zero_mul, zero_mul]
      rw [hfirst, zero_add]; split_ifs with hj0
      · rw [hy0 ⟨j.val - 1, by omega⟩ (by dsimp; omega),
          zero_pow (by have := ha ⟨j.val - 1, by omega⟩; omega)]
      · rfl
    · exact hypd j (by omega)
  · have hzero : ∀ m : ℕ, ∀ k : Fin n, k.val = m → x k = 0 := fun m ↦
      Nat.strongRecOn m fun m ih k hkm ↦ by
        subst hkm; by_contra hxk
        have hxk_prev : (if hj : 0 < k.val then x ⟨k.val - 1, by omega⟩ ^ a ⟨k.val - 1, by omega⟩
            else 0) = 0 := by
          split_ifs with hk0
          · rw [ih (k.val - 1) (by omega) ⟨k.val - 1, by omega⟩ rfl,
              zero_pow (by have := ha ⟨k.val - 1, by omega⟩; omega)]
          · rfl
        have hpd_k := hx k; rw [eval_pderiv_chainExponentMatrix, hxk_prev, add_zero] at hpd_k
        have hfac : (a k : K) * x k ^ (a k - 1) ≠ 0 := mul_ne_zero (hane k) (pow_ne_zero _ hxk)
        by_cases hlt : k.val + 1 < n
        · rw [dite_eq_left hlt] at hpd_k
          let k1 : Fin n := ⟨k.val + 1, hlt⟩
          have hxk1 : x k1 = 0 := (mul_eq_zero.mp hpd_k).resolve_left hfac
          have hpd_k1 := hx k1
          rw [eval_pderiv_chainExponentMatrix, hxk1, zero_pow (by have := ha k1; omega), mul_zero,
            zero_mul, zero_add, dite_eq_left (show 0 < k1.val by dsimp [k1]; omega)] at hpd_k1
          rw [show (⟨k1.val - 1, by omega⟩ : Fin n) = k from Fin.ext (by dsimp [k1])] at hpd_k1
          exact hxk (eq_zero_of_pow_eq_zero hpd_k1)
        · rw [dite_eq_right hlt, mul_one] at hpd_k; exact hfac hpd_k
    ext i; exact hzero i.val i rfl

private lemma eval_pderiv_loopExponentMatrix {K : Type*} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (a : Fin n → ℕ) (x : Fin n → K) (j : Fin n) :
    (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K (loopExponentMatrix a))).eval x =
      (a j : K) * x j ^ (a j - 1) * x (finRotate n j) +
        x ((finRotate n).symm j) ^ a ((finRotate n).symm j) := by
  rw [MvPolynomial.pderiv_invertiblePoly, map_sum]
  let jp := (finRotate n).symm j
  let jn := finRotate n j
  have hjn_ne : jn ≠ j := finRotate_ne_self hn j
  have hjp_ne : jp ≠ j := fun heq ↦ hjn_ne (by
    have h1 := congrArg (finRotate n) heq; rw [Equiv.apply_symm_apply] at h1; exact h1.symm)
  rw [sum_erase_pair_eq hjp_ne _ fun i hij hijp ↦ by
    have hrot_ne : j ≠ finRotate n i := fun hrot ↦ hijp (by
      have hsymm := congrArg (finRotate n).symm hrot.symm
      rwa [Equiv.symm_apply_apply] at hsymm)
    rw [loopExponentMatrix_eq_zero_of_ne hn a hij.symm hrot_ne, Nat.cast_zero, map_zero, zero_mul,
      map_zero]]; congr 1
  · rw [loopExponentMatrix_diag hn, map_mul, map_mul, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_X, map_prod, mul_assoc]; congr 2
    rw [Finset.prod_eq_single jn
      (fun k hk hkjn ↦ by
        rw [loopExponentMatrix_eq_zero_of_ne hn a (Finset.mem_erase.mp hk).1 hkjn, pow_zero,
          map_one])
      (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hjn_ne, Finset.mem_univ jn⟩)))]
    rw [loopExponentMatrix_finRotate hn, pow_one, MvPolynomial.eval_X]
  · have hrot_jp : finRotate n jp = j := Equiv.apply_symm_apply _ _
    have hv_jp : loopExponentMatrix a jp j = 1 := hrot_jp ▸ loopExponentMatrix_finRotate hn a jp
    rw [hv_jp, Nat.cast_one, map_one, one_mul, Nat.sub_self, pow_zero, one_mul, map_prod,
      Finset.prod_eq_single jp
        (fun k hk hkjp ↦ by
          rw [loopExponentMatrix_eq_zero_of_ne hn a hkjp
            (hrot_jp.symm ▸ (Finset.mem_erase.mp hk).1), pow_zero, map_one])
        (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hjp_ne, Finset.mem_univ jp⟩)))]
    rw [loopExponentMatrix_diag hn, map_pow, MvPolynomial.eval_X]

private lemma zpow_finset_sum_units {G α : Type*} [CommGroup G] (g : G) (s : Finset α)
    (f : α → ℤ) : (∏ x ∈ s, g ^ f x) = g ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add, ih]

private lemma loop_det_zero_iff_prod_eq {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℕ) :
    (((loopExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det : K) = 0 ↔
      (∏ i : Fin n, (a i : K)) = (-1 : K) ^ n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : (-1 : K) ^ n + (-1 : K) ^ (n - 1) = 0 := by rw [hk, Nat.succ_sub_one, pow_succ]; ring
  rw [det_loopExponentMatrix hn a, Int.cast_add, Int.cast_prod]
  have hc : (((-1 : ℤ) ^ (n - 1) : ℤ) : K) = (-1 : K) ^ (n - 1) := by push_cast; rfl
  rw [hc]; simp only [Int.cast_natCast]
  exact ⟨fun h ↦ by linear_combination h - h1, fun h ↦ by linear_combination h + h1⟩

private lemma exists_loop_torus_weights {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (hprod : (∏ i : Fin n, (a i : K)) = (-1 : K) ^ n) :
    ∃ mval : Fin n → K, (∀ k, mval k ≠ 0) ∧
      ∀ j, (a j : K) * mval j + mval ((finRotate n).symm j) = 0 := by
  have hprod_neg : (∏ i : Fin n, -(a i : K)) = 1 := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hprod, ← mul_pow, neg_one_mul,
      neg_neg, one_pow]
  have ha_ne : ∀ i : Fin n, -(a i : K) ≠ 0 := fun i hi0 ↦ one_ne_zero
    (hprod_neg ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi0)
  let s : Fin n → Finset (Fin n) := fun k ↦ Finset.univ.filter fun r : Fin n ↦ r.val ≤ k.val
  let mval : Fin n → K := fun k ↦ ∏ r ∈ s k, (-(a r : K))⁻¹
  refine ⟨mval, fun k ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦ inv_ne_zero (ha_ne r), fun j ↦ ?_⟩
  have hne_aj : (a j : K) ≠ 0 := neg_ne_zero.mp (ha_ne j)
  by_cases hj0 : j.val = 0
  · have hrot : finRotate n ⟨n - 1, by omega⟩ = j := Fin.ext (by
      rw [coe_finRotate_mod (by omega)]; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self, hj0])
    have hjp_last : ((finRotate n).symm j).val = n - 1 := by rw [← hrot, Equiv.symm_apply_apply]
    have hs0 : s j = {j} := by
      ext r; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; exact le_refl _⟩
    have hsl : s ((finRotate n).symm j) = Finset.univ := by
      ext r; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, hjp_last, iff_true]
      have := r.isLt; omega
    rw [show mval j = (-(a j : K))⁻¹ by dsimp [mval]; rw [hs0, Finset.prod_singleton],
      show mval ((finRotate n).symm j) = 1 by
        dsimp [mval]; rw [hsl, Finset.prod_inv_distrib, hprod_neg, inv_one]]
    field_simp [hne_aj]; ring
  · have hrot : finRotate n ⟨j.val - 1, by omega⟩ = j := Fin.ext (by
      rw [coe_finRotate_mod (by omega)]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hjp_val : ((finRotate n).symm j).val = j.val - 1 := by
      have hsymm := congrArg (finRotate n).symm hrot
      rw [Equiv.symm_apply_apply] at hsymm; rw [← hsymm]
    have hsj : s j = insert j (s ((finRotate n).symm j)) := by
      ext r; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        hjp_val, Fin.ext_iff]; omega
    have hnot : j ∉ s ((finRotate n).symm j) := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, hjp_val]; omega
    rw [show mval j = (-(a j : K))⁻¹ * mval ((finRotate n).symm j) by
      dsimp [mval]; rw [hsj, Finset.prod_insert hnot]]
    field_simp [hne_aj]; ring

private lemma mul_pow_pred_mul_eq {K : Type*} [CommRing K] {a : ℕ} (ha : 2 ≤ a) (c x y : K) :
    x * (c * x ^ (a - 1) * y) = c * (x ^ a * y) := by
  rw [show x * (c * x ^ (a - 1) * y) = c * (x ^ (a - 1 + 1) * y) by rw [pow_succ]; ring,
    show a - 1 + 1 = a by omega]

/-- Over an algebraically closed field $K$, a canonical loop block $L(a)$ ($n \ge 2$, $a_i \ge 2$)
has an isolated critical point at $0 \in K^n$ if and only if $(\det L(a)_{\mathbb{Z}})_K \neq 0$. -/
theorem isolated_crit_loopExponentMatrix_iff {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) :
    (∀ x : Fin n → K,
      (∀ j : Fin n,
        (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K (loopExponentMatrix a))).eval x =
          0) → x = 0) ↔
      (((loopExponentMatrix a).map (Nat.cast : ℕ → ℤ)).det : K) ≠ 0 := by
  refine ⟨fun hiso hdet0 ↦ ?_, fun hdet_ne x hx ↦ ?_⟩
  · obtain ⟨mval, hmval_ne, hmval_rel⟩ :=
      exists_loop_torus_weights hn ((loop_det_zero_iff_prod_eq hn a).mp hdet0)
    let M : Matrix (Fin n) (Fin n) ℤ := (loopExponentMatrix a).map (Nat.cast : ℕ → ℤ)
    have hD_ge3 : 3 ≤ M.det := det_loopExponentMatrix_ge_three hn ha
    let D : ℕ := M.det.toNat
    have hD_pos : 0 < D := by dsimp [D]; omega
    have hD_cast : (D : ℤ) = M.det := Int.toNat_of_nonneg (by omega)
    have hy_ex : ∀ l : Fin n, ∃ y : Kˣ, (y : K) ^ D = mval l := fun l ↦ by
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (mval l) hD_pos
      exact ⟨Units.mk0 y fun h0 ↦ hmval_ne l (by rw [← hy, h0, zero_pow hD_pos.ne']), hy⟩
    choose yu hyu using hy_ex
    let xu : Fin n → Kˣ := fun k ↦ ∏ l : Fin n, yu l ^ M.adjugate k l
    let x : Fin n → K := fun k ↦ (xu k : K)
    have hx_mon : ∀ i : Fin n, x i ^ a i * x (finRotate n i) = mval i := fun i ↦ by
      have hmon : (∏ k : Fin n, xu k ^ loopExponentMatrix a i k) =
          Units.mk0 (mval i) (hmval_ne i) := by
        have h1 : (∏ k : Fin n, xu k ^ loopExponentMatrix a i k) =
            ∏ k : Fin n, ∏ l : Fin n, yu l ^ (M.adjugate k l * M i k) :=
          Finset.prod_congr rfl fun k _ ↦ by
            dsimp [xu]; rw [← zpow_natCast, ← Finset.prod_zpow]
            exact Finset.prod_congr rfl fun l _ ↦ (zpow_mul _ _ _).symm
        rw [h1, Finset.prod_comm]
        have h2 : (∏ l : Fin n, ∏ k : Fin n, yu l ^ (M.adjugate k l * M i k)) =
            ∏ l : Fin n, yu l ^ ((M * M.adjugate) i l) :=
          Finset.prod_congr rfl fun l _ ↦ by
            rw [zpow_finset_sum_units]; congr 1
            simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [h2, Matrix.mul_adjugate, Finset.prod_eq_single i
          (fun l _ hli ↦ by
            rw [Matrix.smul_apply, Matrix.one_apply_ne hli.symm, smul_zero, zpow_zero])
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))]
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← hD_cast, zpow_natCast]
        ext; exact hyu i
      have hval : (∏ k : Fin n, x k ^ loopExponentMatrix a i k) = mval i := by
        simpa [x] using congrArg (Units.coeHom K) hmon
      rw [← hval, prod_erase_pair_eq (finRotate_ne_self hn i) _ fun k hki hkr ↦ by
        rw [loopExponentMatrix_eq_zero_of_ne hn a hki hkr, pow_zero],
        loopExponentMatrix_diag hn, loopExponentMatrix_finRotate hn, pow_one]
    have hx0 := hiso x fun j ↦ by
      rw [eval_pderiv_loopExponentMatrix hn]
      apply mul_left_cancel₀ (xu j).ne_zero
      have hpow_j := mul_pow_pred_mul_eq (ha j) (a j : K) (x j) (x (finRotate n j))
      have hpow_jp : x ((finRotate n).symm j) ^ a ((finRotate n).symm j) * x j =
          mval ((finRotate n).symm j) := by
        have h := hx_mon ((finRotate n).symm j); rwa [Equiv.apply_symm_apply] at h
      rw [mul_add, hpow_j, hx_mon j, mul_comm (x j), hpow_jp, hmval_rel j, mul_zero]
    exact (xu ⟨0, by omega⟩).ne_zero (congrFun hx0 ⟨0, by omega⟩)
  · by_cases hex0 : ∃ j : Fin n, x j = 0
    · obtain ⟨j₀, hj₀⟩ := hex0
      have hstep : ∀ k : ℕ, x (((finRotate n)⁻¹ ^ k) j₀) = 0 := fun k ↦ by
        induction k with
        | zero => simpa using hj₀
        | succ k ih =>
          let cur := ((finRotate n)⁻¹ ^ k) j₀
          have hpd := hx cur
          rw [eval_pderiv_loopExponentMatrix hn, show x cur = 0 from ih,
            zero_pow (by have := ha cur; omega), mul_zero, zero_mul, zero_add] at hpd
          rw [pow_succ', Equiv.Perm.mul_apply]; exact eq_zero_of_pow_eq_zero hpd
      ext i
      obtain ⟨m, hm⟩ := (isCycle_finRotate_of_le hn).sameCycle
        (finRotate_ne_self hn i) (finRotate_ne_self hn j₀)
      have hsc_inv : ((finRotate n)⁻¹).SameCycle j₀ i := ⟨m, by
        have h1 := congrArg (finRotate n ^ (-m)) hm
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Equiv.Perm.one_apply, zpow_neg, ← inv_zpow] at h1
        exact h1.symm⟩
      obtain ⟨k, hk⟩ := perm_apply_pow_eq_of_sameCycle hsc_inv
      rw [← hk]; exact hstep k
    · exfalso; push Not at hex0
      let m : Fin n → K := fun i ↦ x i ^ a i * x (finRotate n i)
      have hm_ne : ∀ i : Fin n, m i ≠ 0 :=
        fun i ↦ mul_ne_zero (pow_ne_zero _ (hex0 i)) (hex0 (finRotate n i))
      have hm_rel : ∀ j : Fin n, m ((finRotate n).symm j) = -(a j : K) * m j := fun j ↦ by
        have hpd := congrArg (x j * ·) (hx j)
        rw [eval_pderiv_loopExponentMatrix hn, mul_zero, mul_add] at hpd
        have hpow_j : x j * ((a j : K) * x j ^ (a j - 1) * x (finRotate n j)) = (a j : K) * m j :=
          mul_pow_pred_mul_eq (ha j) (a j : K) (x j) (x (finRotate n j))
        have hpow_jp : x j * (x ((finRotate n).symm j) ^ a ((finRotate n).symm j)) =
            m ((finRotate n).symm j) := by dsimp [m]; rw [Equiv.apply_symm_apply, mul_comm]
        rw [hpow_j, hpow_jp] at hpd; linear_combination hpd
      have hprod_m : (∏ j : Fin n, m j) =
          (-1 : K) ^ n * (∏ j : Fin n, (a j : K)) * (∏ j : Fin n, m j) := by
        conv_lhs => rw [← Equiv.prod_comp (finRotate n).symm m]
        simp_rw [hm_rel, Finset.prod_mul_distrib, Finset.prod_neg, Finset.card_univ,
          Fintype.card_fin]
      have h1 : (-1 : K) ^ n * (∏ j : Fin n, (a j : K)) = 1 :=
        mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hm_ne j)
          (by linear_combination -hprod_m)
      have h2 : (∏ j : Fin n, (a j : K)) = (-1 : K) ^ n := by
        have hsq : (-1 : K) ^ n * ((-1 : K) ^ n * ∏ j : Fin n, (a j : K)) = (-1 : K) ^ n := by
          rw [h1, mul_one]
        rwa [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨n, two_mul n⟩, one_mul] at hsq
      exact hdet_ne ((loop_det_zero_iff_prod_eq hn a).mpr h2)

/-- Atomic Kreuzer--Skarke exponent block: a $1 \times 1$ Fermat block, an $(m + 2)$-variable
chain block, or an $(m + 2)$-variable loop block. -/
inductive AtomicExponentBlock : Type
  /-- A $1$-variable Fermat block $X_0^a$. -/
  | fermat (a : ℕ) : AtomicExponentBlock
  /-- An $(m + 2)$-variable chain block $C(a)$. -/
  | chain (m : ℕ) (a : Fin (m + 2) → ℕ) : AtomicExponentBlock
  /-- An $(m + 2)$-variable loop block $L(a)$. -/
  | loop (m : ℕ) (a : Fin (m + 2) → ℕ) : AtomicExponentBlock

namespace AtomicExponentBlock

/-- Number of variables of an `AtomicExponentBlock`. -/
@[expose, reducible] def size : AtomicExponentBlock → ℕ
  | fermat _ => 1 | chain m _ => m + 2 | loop m _ => m + 2

/-- Square exponent matrix realized by an `AtomicExponentBlock`. -/
def toMatrix : (B : AtomicExponentBlock) → Matrix (Fin B.size) (Fin B.size) ℕ
  | fermat a => of fun _ _ ↦ a | chain _ a => chainExponentMatrix a
  | loop _ a => loopExponentMatrix a

/-- Entry evaluation of `AtomicExponentBlock.toMatrix` on a Fermat block. -/
@[simp, grind =] theorem toMatrix_fermat (a : ℕ) (i j : Fin 1) : (fermat a).toMatrix i j = a := by
  rfl

/-- Matrix realization of a chain `AtomicExponentBlock` equals `Matrix.chainExponentMatrix`. -/
@[simp, grind =] theorem toMatrix_chain (m : ℕ) (a : Fin (m + 2) → ℕ) :
    (chain m a).toMatrix = chainExponentMatrix a := by rfl

/-- Matrix realization of a loop `AtomicExponentBlock` equals `Matrix.loopExponentMatrix`. -/
@[simp, grind =] theorem toMatrix_loop (m : ℕ) (a : Fin (m + 2) → ℕ) :
    (loop m a).toMatrix = loopExponentMatrix a := by rfl

/-- Canonical condition ($a_i \ge 2$) on an `AtomicExponentBlock`. -/
def IsCanonical : AtomicExponentBlock → Prop
  | fermat a => 2 ≤ a | chain _ a => IsCanonicalExponentTuple a
  | loop _ a => IsCanonicalExponentTuple a

/-- Canonicity characterization for a Fermat `AtomicExponentBlock`. -/
@[simp, grind =] theorem isCanonical_fermat (a : ℕ) : (fermat a).IsCanonical ↔ 2 ≤ a := by rfl

/-- Canonicity characterization for a chain `AtomicExponentBlock`. -/
@[simp, grind =] theorem isCanonical_chain (m : ℕ) (a : Fin (m + 2) → ℕ) :
    (chain m a).IsCanonical ↔ IsCanonicalExponentTuple a := by rfl

/-- Canonicity characterization for a loop `AtomicExponentBlock`. -/
@[simp, grind =] theorem isCanonical_loop (m : ℕ) (a : Fin (m + 2) → ℕ) :
    (loop m a).IsCanonical ↔ IsCanonicalExponentTuple a := by rfl

/-- Reversed-exponent Berglund--Hübsch dual block $B^\vee$. -/
def dual : AtomicExponentBlock → AtomicExponentBlock
  | fermat a => fermat a | chain m a => chain m (a ∘ Fin.rev) | loop m a => loop m (a ∘ Fin.rev)

/-- The Berglund--Hübsch dual of a Fermat block is itself. -/
@[simp, grind =] theorem dual_fermat (a : ℕ) : (fermat a).dual = fermat a := by rfl

/-- The Berglund--Hübsch dual of a chain block reverses its exponent tuple. -/
@[simp, grind =] theorem dual_chain (m : ℕ) (a : Fin (m + 2) → ℕ) :
    (chain m a).dual = chain m (a ∘ Fin.rev) := by rfl

/-- The Berglund--Hübsch dual of a loop block reverses its exponent tuple. -/
@[simp, grind =] theorem dual_loop (m : ℕ) (a : Fin (m + 2) → ℕ) :
    (loop m a).dual = loop m (a ∘ Fin.rev) := by rfl

/-- Berglund--Hübsch duality on `AtomicExponentBlock` is an involution: $(B^\vee)^\vee = B$. -/
@[simp, grind =] theorem dual_dual : (B : AtomicExponentBlock) → B.dual.dual = B
  | fermat _ => rfl
  | chain _ _ => congrArg (chain _) (funext fun _ ↦ by simp)
  | loop _ _ => congrArg (loop _) (funext fun _ ↦ by simp)

/-- Berglund--Hübsch duality preserves the variable count of an `AtomicExponentBlock`. -/
@[simp, grind =] theorem size_dual : (B : AtomicExponentBlock) → B.dual.size = B.size
  | fermat _ => rfl
  | chain _ _ => rfl
  | loop _ _ => rfl

/-- Coordinate equivalence conjugating $B^{\mathsf{T}}$ to $B^\vee$. -/
def dualEquiv : (B : AtomicExponentBlock) → Fin B.size ≃ Fin B.dual.size
  | fermat _ => Equiv.refl (Fin 1) | chain _ _ => Fin.revPerm | loop _ _ => Fin.revPerm

/-- Reindexing $B^{\mathsf{T}}$ by `AtomicExponentBlock.dualEquiv` yields $B^\vee$. -/
theorem reindex_dualEquiv_toMatrix_transpose : (B : AtomicExponentBlock) →
    reindex B.dualEquiv B.dualEquiv B.toMatrixᵀ = B.dual.toMatrix
  | fermat _ => by ext i j; rfl
  | chain _ a => reindex_revPerm_chainExponentMatrix_transpose a
  | loop _ a => reindex_revPerm_loopExponentMatrix_transpose a

/-- Duality preserves `AtomicExponentBlock.IsCanonical`. -/
theorem isCanonical_dual_iff : (B : AtomicExponentBlock) → B.dual.IsCanonical ↔ B.IsCanonical
  | fermat _ => Iff.rfl
  | chain _ a | loop _ a => isCanonicalExponentTuple_comp_rev_iff a

/-- Every diagonal entry of a canonical `AtomicExponentBlock` is at least $2$. -/
theorem IsCanonical.diag_ge_two : {B : AtomicExponentBlock} → B.IsCanonical →
    ∀ i : Fin B.size, 2 ≤ B.toMatrix i i
  | fermat _, hB, _ => hB
  | chain _ _, hB, i => by simpa using hB i
  | loop _ _, hB, i => by rw [toMatrix_loop, loopExponentMatrix_diag (by omega)]; exact hB i

/-- Every canonical `AtomicExponentBlock` has positive rational variable weights. -/
theorem IsCanonical.hasPositiveRationalWeights {B : AtomicExponentBlock} (hB : B.IsCanonical) :
    HasPositiveRationalWeights B.toMatrix := by
  cases B with
  | fermat a =>
    have hd : (fermat a).toMatrix = diagonal fun _ : Fin 1 ↦ a := by
      ext i k; fin_cases i; fin_cases k; rfl
    have ha2 : 2 ≤ a := hB
    have hne : ∀ _ : Fin 1, a ≠ 0 := fun _ ↦ by omega
    rw [hd, hasPositiveRationalWeights_iff]
    refine ⟨(isNonsingularExponent_diagonal_iff _).mpr hne, fun j ↦ ?_⟩
    rw [rationalWeight_diagonal hne]; exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  | chain _ _ => exact hasPositiveRationalWeights_chainExponentMatrix hB
  | loop m a =>
    rw [toMatrix_loop]; exact hasPositiveRationalWeights_loopExponentMatrix (by omega) hB

/-- Over `[IsAlgClosed K]`, a canonical `AtomicExponentBlock` has an isolated critical point at $0$
iff $(\det B_{\mathbb{Z}})_K \neq 0$. -/
theorem IsCanonical.isolated_crit_toMatrix_iff {K : Type*} [Field K] [IsAlgClosed K]
    {B : AtomicExponentBlock} (hB : B.IsCanonical) :
    (∀ x : Fin B.size → K,
      (∀ j, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K B.toMatrix)).eval x = 0) →
        x = 0) ↔
      ((B.toMatrix.map (Nat.cast : ℕ → ℤ)).det : K) ≠ 0 := by
  cases B with
  | fermat a =>
    have ha2 : 2 ≤ a := hB
    have hdet : ((fermat a).toMatrix.map (Nat.cast : ℕ → ℤ)).det = (a : ℤ) := by
      rw [det_unique]; rfl
    rw [hdet, Int.cast_natCast]
    have hpd : ∀ x : Fin 1 → K,
        (MvPolynomial.pderiv (0 : Fin 1)
          (MvPolynomial.invertiblePoly K (fermat a).toMatrix)).eval x =
          (a : K) * x 0 ^ (a - 1) := fun x ↦ by
      rw [MvPolynomial.pderiv_invertiblePoly, Fin.sum_univ_one]
      have he : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
      rw [he]; simp [toMatrix]
    refine ⟨fun hiso ha0 ↦ ?_, fun hane x hx ↦ ?_⟩
    · exact one_ne_zero (congrFun (hiso (fun _ ↦ 1) fun j ↦ by
        rw [Subsingleton.elim j 0, hpd, ha0, zero_mul]) 0)
    · ext i; rw [Subsingleton.elim i 0]
      have h0 := hx 0; rw [hpd] at h0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hane)
  | chain _ _ => exact isolated_crit_chainExponentMatrix_iff hB
  | loop m a =>
    dsimp only [size, toMatrix]; exact isolated_crit_loopExponentMatrix_iff (by omega) hB

/-- `AtomicExponentBlock` has distinct Fermat blocks and is therefore nontrivial. -/
instance instNontrivial : Nontrivial AtomicExponentBlock :=
  ⟨⟨fermat 2, fermat 3, fun h ↦ by injection h; omega⟩⟩

end AtomicExponentBlock

/-- Total variable count of a list of atomic blocks. -/
@[expose, reducible] def atomicBlockListSize : List AtomicExponentBlock → ℕ
  | [] => 0 | B :: Bs => B.size + atomicBlockListSize Bs

/-- Iterated block-diagonal sum of a list of `Matrix.AtomicExponentBlock`s. -/
def atomicBlockListMatrix : (Bs : List AtomicExponentBlock) →
    Matrix (Fin (atomicBlockListSize Bs)) (Fin (atomicBlockListSize Bs)) ℕ
  | [] => of fun i ↦ Fin.elim0 i
  | B :: Bs => reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks B.toMatrix 0 0 (atomicBlockListMatrix Bs))

/-- The empty block list realizes the $0 \times 0$ matrix on `Fin 0`. -/
@[simp, grind =] theorem atomicBlockListMatrix_nil :
    atomicBlockListMatrix [] = of (fun i : Fin 0 ↦ Fin.elim0 i) := by rfl

/-- Prepending a block takes the reindexed block-diagonal sum with the tail matrix. -/
@[simp, grind =] theorem atomicBlockListMatrix_cons (B : AtomicExponentBlock)
    (Bs : List AtomicExponentBlock) : atomicBlockListMatrix (B :: Bs) =
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks B.toMatrix 0 0 (atomicBlockListMatrix Bs)) :=
  by rfl

private lemma diag_ge_two_atomicBlockListMatrix : {Bs : List AtomicExponentBlock} →
    (∀ B ∈ Bs, B.IsCanonical) → ∀ i : Fin (atomicBlockListSize Bs), 2 ≤ atomicBlockListMatrix Bs i i
  | [], _, i => Fin.elim0 i
  | B :: _, hBs, i => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    simp only [atomicBlockListMatrix_cons, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases s with i₁ | i₂
    · exact (hBs B List.mem_cons_self).diag_ge_two i₁
    · exact diag_ge_two_atomicBlockListMatrix (fun B' hB' ↦ hBs B' (List.mem_cons_of_mem _ hB')) i₂

private lemma exists_equiv_atomicBlockListMatrix_transpose (Bs : List AtomicExponentBlock) :
    ∃ e : Fin (atomicBlockListSize (Bs.map AtomicExponentBlock.dual)) ≃
        Fin (atomicBlockListSize Bs), (atomicBlockListMatrix Bs)ᵀ =
          reindex e e (atomicBlockListMatrix (Bs.map AtomicExponentBlock.dual)) := by
  induction Bs with
  | nil => exact ⟨Equiv.refl (Fin 0), by ext i; exact Fin.elim0 i⟩
  | cons B Bs ih =>
    obtain ⟨e_tail, htail⟩ := ih; dsimp only [List.map]
    let e_sum := Equiv.sumCongr B.dualEquiv.symm e_tail
    let e_tot := finSumFinEquiv.symm.trans (e_sum.trans finSumFinEquiv)
    refine ⟨e_tot, ?_⟩; ext i j
    obtain ⟨si, rfl⟩ := (e_sum.trans finSumFinEquiv).surjective i
    obtain ⟨sj, rfl⟩ := (e_sum.trans finSumFinEquiv).surjective j
    have hs (s) : finSumFinEquiv.symm (e_tot.symm (finSumFinEquiv (e_sum s))) = s := by simp [e_tot]
    simp only [atomicBlockListMatrix_cons, transpose_apply, reindex_apply, submatrix_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, hs]
    rcases si with i₁ | k₁ <;> rcases sj with j₁ | k₂
    · simpa [e_sum, reindex_apply, submatrix_apply] using
        congrArg (fun M ↦ M i₁ j₁) B.reindex_dualEquiv_toMatrix_transpose
    · rfl
    · rfl
    · simpa [e_sum, reindex_apply, submatrix_apply] using
        congrArg (fun M ↦ M (e_tail k₁) (e_tail k₂)) htail

/-- Every block-diagonal sum $M$ of canonical Fermat, chain, and loop blocks is non-singular with
positive rational weights. -/
theorem hasPositiveRationalWeights_atomicBlockListMatrix {Bs : List AtomicExponentBlock}
    (hBs : ∀ B ∈ Bs, B.IsCanonical) :
    HasPositiveRationalWeights (atomicBlockListMatrix Bs) := by
  induction Bs with
  | nil =>
    rw [hasPositiveRationalWeights_iff, isNonsingularExponent_iff]
    exact ⟨by simp [det_isEmpty], fun j ↦ Fin.elim0 j⟩
  | cons B Bs ih =>
    rw [atomicBlockListMatrix_cons, hasPositiveRationalWeights_reindex_iff,
      hasPositiveRationalWeights_fromBlocks_iff]
    exact ⟨(hBs B List.mem_cons_self).hasPositiveRationalWeights,
      ih fun B' hB' ↦ hBs B' (List.mem_cons_of_mem _ hB')⟩

/-- Transpose preservation of positive rational weights for block-diagonal sums of canonical
atomic blocks. -/
theorem hasPositiveRationalWeights_atomicBlockListMatrix_transpose {Bs : List AtomicExponentBlock}
    (hBs : ∀ B ∈ Bs, B.IsCanonical) :
    HasPositiveRationalWeights (atomicBlockListMatrix Bs)ᵀ := by
  obtain ⟨e, he⟩ := exists_equiv_atomicBlockListMatrix_transpose Bs
  rw [he, hasPositiveRationalWeights_reindex_iff]
  refine hasPositiveRationalWeights_atomicBlockListMatrix fun B' hB' ↦ ?_
  rcases List.mem_map.mp hB' with ⟨B, hB, rfl⟩; exact B.isCanonical_dual_iff.mpr (hBs B hB)

/-- Over an algebraically closed field $K$, a block-diagonal sum $M$ of canonical atomic blocks
has an isolated critical point at $0$ if and only if $(\det M_{\mathbb{Z}})_K \neq 0$. -/
theorem isolated_crit_atomicBlockListMatrix_iff {K : Type*} [Field K] [IsAlgClosed K]
    {Bs : List AtomicExponentBlock} (hBs : ∀ B ∈ Bs, B.IsCanonical) :
    (∀ x : Fin (atomicBlockListSize Bs) → K,
      (∀ j, (MvPolynomial.pderiv j
        (MvPolynomial.invertiblePoly K (atomicBlockListMatrix Bs))).eval x = 0) → x = 0) ↔
      (((atomicBlockListMatrix Bs).map (Nat.cast : ℕ → ℤ)).det : K) ≠ 0 := by
  induction Bs with
  | nil =>
    rw [show ((atomicBlockListMatrix []).map (Nat.cast : ℕ → ℤ)).det = 1 from det_isEmpty]
    exact ⟨fun _ ↦ by norm_num, fun _ x _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | cons B Bs ih =>
    have hB := hBs B List.mem_cons_self
    have hBs' : ∀ B' ∈ Bs, B'.IsCanonical := fun B' hB' ↦ hBs B' (List.mem_cons_of_mem _ hB')
    have hm : (reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks B.toMatrix 0 0 (atomicBlockListMatrix Bs))).map (Nat.cast : ℕ → ℤ) =
        reindex finSumFinEquiv finSumFinEquiv
          ((fromBlocks B.toMatrix 0 0 (atomicBlockListMatrix Bs)).map (Nat.cast : ℕ → ℤ)) := rfl
    rw [atomicBlockListMatrix_cons, isolated_crit_reindex_iff,
      isolated_crit_fromBlocks_iff hB.diag_ge_two (diag_ge_two_atomicBlockListMatrix hBs'),
      hm, det_reindex_self, det_intCast_fromBlocks, Int.cast_mul, mul_ne_zero_iff]
    exact and_congr hB.isolated_crit_toMatrix_iff (ih hBs')

/-- **Berglund--Hübsch transpose preservation of isolated critical loci** for block-diagonal sums
of canonical Fermat, chain, and loop blocks over an algebraically closed field $K$. -/
theorem isolated_crit_atomicBlockListMatrix_transpose_iff {K : Type*} [Field K] [IsAlgClosed K]
    {Bs : List AtomicExponentBlock} (hBs : ∀ B ∈ Bs, B.IsCanonical) :
    (∀ x : Fin (atomicBlockListSize Bs) → K,
      (∀ j, (MvPolynomial.pderiv j
        (MvPolynomial.invertiblePoly K (atomicBlockListMatrix Bs)ᵀ)).eval x = 0) → x = 0) ↔
    (∀ x : Fin (atomicBlockListSize Bs) → K,
      (∀ j, (MvPolynomial.pderiv j
        (MvPolynomial.invertiblePoly K (atomicBlockListMatrix Bs))).eval x = 0) → x = 0) := by
  obtain ⟨e, he⟩ := exists_equiv_atomicBlockListMatrix_transpose Bs
  have hBs_dual : ∀ B' ∈ Bs.map AtomicExponentBlock.dual, B'.IsCanonical := fun B' hB' ↦ by
    rcases List.mem_map.mp hB' with ⟨B, hB, rfl⟩; exact B.isCanonical_dual_iff.mpr (hBs B hB)
  rw [he, isolated_crit_reindex_iff, isolated_crit_atomicBlockListMatrix_iff hBs_dual,
    isolated_crit_atomicBlockListMatrix_iff hBs]
  have hcon := congrArg (fun M ↦ (M.map (Nat.cast : ℕ → ℤ)).det) he
  change ((atomicBlockListMatrix Bs).map (Nat.cast : ℕ → ℤ))ᵀ.det =
    (reindex e e ((atomicBlockListMatrix (Bs.map AtomicExponentBlock.dual)).map
      (Nat.cast : ℕ → ℤ))).det at hcon
  rw [det_transpose, det_reindex_self, eq_comm] at hcon; rw [hcon]

end AtomicChainAndLoopBlocks

section AtomicWitnesses

/-- The $2 \times 2$ $D_4$ chain exponent matrix $\begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix}$
($W = X_0^2 X_1 + X_1^3$). -/
def d4ExponentMatrix : Matrix (Fin 2) (Fin 2) ℕ :=
  chainExponentMatrix fun i ↦ if i = 0 then 2 else 3

/-- Definitional formula for `Matrix.d4ExponentMatrix`. -/
theorem d4ExponentMatrix_def :
    d4ExponentMatrix = chainExponentMatrix fun i : Fin 2 ↦ if i = 0 then 2 else 3 := by rfl

/-- The $2 \times 2$ canonical loop exponent matrix $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$
($W = X_0^2 X_1 + X_1^2 X_0$). -/
def loop22ExponentMatrix : Matrix (Fin 2) (Fin 2) ℕ := loopExponentMatrix fun _ ↦ 2

/-- Definitional formula for `Matrix.loop22ExponentMatrix`. -/
theorem loop22ExponentMatrix_def :
    loop22ExponentMatrix = loopExponentMatrix fun _ : Fin 2 ↦ 2 := by rfl

/-- Non-vacuity and non-tautology witnesses on `[Nontrivial]` carriers for `d4ExponentMatrix`,
`loop22ExponentMatrix`, `IsCanonicalExponentTuple`, and `AtomicExponentBlock.IsCanonical`. -/
theorem atomic_chain_loop_and_canonical_witnesses :
    HasPositiveRationalWeights d4ExponentMatrix ∧ ¬ IsIntegralCalabiYauExponent d4ExponentMatrix ∧
      ¬ IsStrictCalabiYauExponent d4ExponentMatrix ∧
      Nat.card (expSymmetryGroup d4ExponentMatrix) = 6 ∧
      gorensteinAge d4ExponentMatrixᵀ
        (expSymmetryMk d4ExponentMatrixᵀ fun i ↦ if i = 0 then 1 else 2) = 1 ∧
      ((loop22ExponentMatrix.map (Nat.cast : ℕ → ℤ)).det = 3) ∧
      (∀ j : Fin 2,
        0 < rationalWeight loop22ExponentMatrix j ∧ rationalWeight loop22ExponentMatrix j < 1) ∧
      IsCanonicalExponentTuple (fun _ : Fin 2 ↦ 2) ∧ ¬ IsCanonicalExponentTuple (fun _ : Fin 2 ↦ 0)
      ∧ (AtomicExponentBlock.fermat 2).IsCanonical ∧ ¬ (AtomicExponentBlock.fermat 1).IsCanonical :=
  by
  have hcan_d4 : IsCanonicalExponentTuple (fun i : Fin 2 ↦ if i = 0 then 2 else 3) := by
    intro i; fin_cases i <;> decide
  have hpos_d4 := hasPositiveRationalWeights_chainExponentMatrix hcan_d4
  have hns_d4 : IsNonsingularExponent d4ExponentMatrix := hpos_d4.isNonsingularExponent
  have hq_d4 : rationalWeight d4ExponentMatrix = fun _ ↦ (3 : ℚ)⁻¹ :=
    (hns_d4.eq_rationalWeight_of_sum_mul_eq_one (q := fun _ ↦ (3 : ℚ)⁻¹) fun i ↦ by
      fin_cases i <;> norm_num [d4ExponentMatrix, Fin.sum_univ_two]).symm
  have hnot_int : ¬ IsIntegralCalabiYauExponent d4ExponentMatrix := fun hint ↦ by
    rcases (isIntegralCalabiYauExponent_iff _).mp hint with ⟨_, k, hk⟩
    rw [hq_d4, Fin.sum_univ_two] at hk
    have : (2 : ℤ) = 3 * k := by exact_mod_cast (by linarith : (2 : ℚ) = 3 * (k : ℚ))
    omega
  have hns_tr : IsNonsingularExponent d4ExponentMatrixᵀ :=
    (isNonsingularExponent_transpose_iff _).mpr hns_d4
  have hinv_tr : (d4ExponentMatrixᵀ.map (Nat.cast : ℕ → ℚ))⁻¹ =
      of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (2 : ℚ)⁻¹ else 0)
        else (if j = 0 then -(6 : ℚ)⁻¹ else (3 : ℚ)⁻¹) := inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [d4ExponentMatrix, chainExponentMatrix, Matrix.mul_apply, Fin.sum_univ_two])
  have hcan_l22 : ∀ _ : Fin 2, 2 ≤ 2 := fun _ ↦ le_rfl
  refine ⟨hpos_d4, hnot_int, fun h ↦ hnot_int h.isIntegralCalabiYauExponent,
    by rw [hns_d4.card_expSymmetryGroup]; decide, ?_,
    by rw [loop22ExponentMatrix, det_loopExponentMatrix (by omega)]; norm_num [Fin.prod_univ_two],
    fun j ↦ rationalWeight_loopExponentMatrix_mem_Ioo (by omega) hcan_l22 j,
    hcan_l22, fun h ↦ by have h0 : 2 ≤ 0 := h 0; omega, le_rfl, by simp⟩
  rw [hns_tr.gorensteinAge_mk, Fin.sum_univ_two]
  simp only [rationalPhase_apply, hinv_tr, Fin.sum_univ_two]; norm_num

end AtomicWitnesses

end Matrix
