module

public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Palindromic and Lefschetz Polynomials

This module develops centered-mode properties of reversal-symmetric unimodal finite sequences,
degree-indexed palindromic and Lefschetz univariate polynomials, symmetric interval decompositions,
and the Andrews–Stanley product theorem:

- Centered-mode characterization (`PaperLib.isUnimodalFin_iff_isModeOfFin_half_of_rev`) showing
  that a reversal-symmetric sequence `Fin (d + 1) → α` over any preordered type `α` is unimodal if
  and only if `⌊d / 2⌋` is a mode, together with common-mode closure under pointwise addition
  (`PaperLib.IsModeOfFin.add`), finite sums (`PaperLib.IsModeOfFin.sum`), and nonnegative left
  scalar multiplication (`PaperLib.IsModeOfFin.const_mul_of_nonneg`).
- Degree-`d` palindromic polynomials (`PaperLib.Polynomial.IsPalindromicAt`) and degree-`d`
  Lefschetz polynomials (`PaperLib.Polynomial.IsLefschetzAt`), their coefficient-reflection
  characterizations, centered-mode equivalence
  (`PaperLib.Polynomial.isLefschetzAt_iff_isModeOfFin_half`), and closure under linear operations
  and products.
- Symmetric interval polynomials (`PaperLib.Polynomial.symmInterval`), decomposition of degree-`d`
  palindromic polynomials in the symmetric interval basis
  (`PaperLib.Polynomial.eq_add_sum_symmInterval_of_isPalindromicAt`), product expansion of
  symmetric intervals (`PaperLib.Polynomial.mul_symmInterval_eq_sum`), and the Andrews–Stanley
  product theorem (`PaperLib.Polynomial.IsLefschetzAt.mul`).
- Concrete separation witnesses over `ℤ[X]` at degree `2` distinguishing palindromicity,
  coefficient nonnegativity, and unimodality.

## Main declarations

- `PaperLib.isUnimodalFin_iff_isModeOfFin_half_of_rev`: centered-mode characterization of
  reversal-symmetric unimodal finite sequences.
- `PaperLib.IsModeOfFin.add`, `PaperLib.IsModeOfFin.sum`,
  `PaperLib.IsModeOfFin.const_mul_of_nonneg`: closure of a fixed mode under ordered linear
  operations.
- `PaperLib.Polynomial.IsPalindromicAt`, `PaperLib.Polynomial.IsLefschetzAt`: degree-`d`
  palindromic and Lefschetz univariate polynomials.
- `PaperLib.Polynomial.isLefschetzAt_iff_isModeOfFin_half`: equivalence between `IsLefschetzAt`
  and having centered mode `⌊d / 2⌋`.
- `PaperLib.Polynomial.symmInterval`,
  `PaperLib.Polynomial.eq_add_sum_symmInterval_of_isPalindromicAt`,
  `PaperLib.Polynomial.mul_symmInterval_eq_sum`: symmetric interval polynomials, basis
  decomposition, and multiplicative expansion.
- `PaperLib.Polynomial.IsLefschetzAt.mul`: the Andrews–Stanley theorem asserting that the product
  of a degree-`m` Lefschetz polynomial and a degree-`n` Lefschetz polynomial is Lefschetz at degree
  `m + n`.

## References

* Yonah Cherniavsky, Yuval Khachatryan-Raziel, *The distribution of the intertwining number on
  perfect matchings*, arXiv:2202.05024 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section CenteredModePreorder

variable {α : Type*} [Preorder α]

private lemma IsModeOfFin.of_between {n : ℕ} {a : Fin n → α} {k₁ k₂ m : Fin n}
    (h₁ : IsModeOfFin a k₁) (h₂ : IsModeOfFin a k₂) (h₁m : k₁ ≤ m) (hm₂ : m ≤ k₂) :
    IsModeOfFin a m :=
  isModeOfFin_iff.mpr
    ⟨fun _ _ hij hjm ↦ h₂.mono_left hij (le_trans hjm hm₂),
      fun _ _ hmi hij ↦ h₁.anti_right (le_trans h₁m hmi) hij⟩

/-- A reversal-symmetric finite sequence $a : \mathrm{Fin}\, (d + 1) \to \alpha$ valued in a
preordered type $\alpha$ is unimodal if and only if the central index $\lfloor d / 2 \rfloor$ is a
mode of $a$. -/
theorem isUnimodalFin_iff_isModeOfFin_half_of_rev {d : ℕ} {a : Fin (d + 1) → α}
    (hrev : ∀ i : Fin (d + 1), a i.rev = a i) :
    IsUnimodalFin a ↔
      IsModeOfFin a ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ := by
  let m : Fin (d + 1) := ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩
  refine ⟨fun hu ↦ ?_, fun hm ↦ isUnimodalFin_iff.mpr ⟨m, hm⟩⟩
  obtain ⟨k, hk⟩ := isUnimodalFin_iff.mp hu
  have hcomp : a ∘ Fin.rev = a := funext hrev
  have hk_rev : IsModeOfFin a k.rev := by
    apply isModeOfFin_comp_rev_iff.mp
    rwa [hcomp]
  have hord : (k ≤ m ∧ m ≤ k.rev) ∨ (k.rev ≤ m ∧ m ≤ k) := by
    simp only [Fin.le_iff_val_le_val, Fin.val_rev, m]
    omega
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact IsModeOfFin.of_between hk hk_rev h1 h2
  · exact IsModeOfFin.of_between hk_rev hk h1 h2

end CenteredModePreorder

section ModeClosureAdd

variable {α : Type*} [Add α] [Preorder α] [AddLeftMono α] [AddRightMono α] {n : ℕ}

/-- Pointwise addition of finite sequences preserves a common mode $k$. -/
theorem IsModeOfFin.add {a b : Fin n → α} {k : Fin n}
    (ha : IsModeOfFin a k) (hb : IsModeOfFin b k) :
    IsModeOfFin (fun i ↦ a i + b i) k :=
  isModeOfFin_iff.mpr
    ⟨fun _ _ hij hjk ↦ add_le_add (ha.mono_left hij hjk) (hb.mono_left hij hjk),
      fun _ _ hki hij ↦ add_le_add (ha.anti_right hki hij) (hb.anti_right hki hij)⟩

end ModeClosureAdd

section ModeClosureSum

variable {ι α : Type*} [AddCommMonoid α] [Preorder α] [AddLeftMono α] {n : ℕ}

/-- Pointwise finite sums of finite sequences sharing a common mode $k$ retain $k$ as a mode. -/
theorem IsModeOfFin.sum {s : Finset ι} {f : ι → Fin n → α} {k : Fin n}
    (hf : ∀ x ∈ s, IsModeOfFin (f x) k) :
    IsModeOfFin (fun i ↦ ∑ x ∈ s, f x i) k :=
  isModeOfFin_iff.mpr
    ⟨fun _ _ hij hjk ↦ Finset.sum_le_sum fun x hx ↦ (hf x hx).mono_left hij hjk,
      fun _ _ hki hij ↦ Finset.sum_le_sum fun x hx ↦ (hf x hx).anti_right hki hij⟩

end ModeClosureSum

section ModeClosureMul

variable {α : Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {n : ℕ}

/-- Left scalar multiplication by a nonnegative element preserves a mode $k$. -/
theorem IsModeOfFin.const_mul_of_nonneg {a : Fin n → α} {k : Fin n}
    (ha : IsModeOfFin a k) {c : α} (hc : 0 ≤ c) :
    IsModeOfFin (fun i ↦ c * a i) k :=
  isModeOfFin_iff.mpr
    ⟨fun _ _ hij hjk ↦ mul_le_mul_of_nonneg_left (ha.mono_left hij hjk) hc,
      fun _ _ hki hij ↦ mul_le_mul_of_nonneg_left (ha.anti_right hki hij) hc⟩

end ModeClosureMul

end PaperLib

namespace PaperLib.Polynomial

open _root_.Polynomial

section IsPalindromicAtSemiring

variable {R : Type*} [Semiring R]

/-- A univariate polynomial $p \in R[X]$ is palindromic at formal degree $d \in \mathbb{N}$ if
$\mathrm{natDegree}(p) \le d$ and reflecting $p$ at degree $d$ leaves $p$ invariant. -/
def IsPalindromicAt (d : ℕ) (p : R[X]) : Prop :=
  p.natDegree ≤ d ∧ p.reflect d = p

/-- Definitional equality for `PaperLib.Polynomial.IsPalindromicAt`. -/
lemma isPalindromicAt_def (d : ℕ) (p : R[X]) :
    IsPalindromicAt d p = (p.natDegree ≤ d ∧ p.reflect d = p) := by
  rw [IsPalindromicAt]

/-- Unfolding equivalence characterizing `PaperLib.Polynomial.IsPalindromicAt`. -/
@[simp, grind =]
lemma isPalindromicAt_iff {d : ℕ} {p : R[X]} :
    IsPalindromicAt d p ↔ p.natDegree ≤ d ∧ p.reflect d = p :=
  Iff.rfl

/-- A polynomial palindromic at degree $d$ has `natDegree` at most $d$. -/
lemma IsPalindromicAt.natDegree_le {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p) :
    p.natDegree ≤ d :=
  hp.1

/-- A polynomial palindromic at degree $d$ is fixed by `Polynomial.reflect d`. -/
lemma IsPalindromicAt.reflect_eq {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p) :
    p.reflect d = p :=
  hp.2

/-- Coefficient symmetry $p_{d - i} = p_i$ for $i \le d$ of a polynomial palindromic at degree
$d$. -/
theorem IsPalindromicAt.coeff_sub {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p)
    {i : ℕ} (hi : i ≤ d) :
    p.coeff (d - i) = p.coeff i := by
  conv_rhs => rw [← hp.reflect_eq]
  rw [coeff_reflect, revAt_le hi]

/-- Characterization of `PaperLib.Polynomial.IsPalindromicAt` by degree bound and coefficient
symmetry $p_{d - i} = p_i$ for all $i \le d$. -/
theorem isPalindromicAt_iff_coeff {d : ℕ} {p : R[X]} :
    IsPalindromicAt d p ↔ p.natDegree ≤ d ∧ ∀ i ≤ d, p.coeff (d - i) = p.coeff i := by
  refine ⟨fun hp ↦ ⟨hp.natDegree_le, fun _ hi ↦ hp.coeff_sub hi⟩, fun ⟨hd, hc⟩ ↦ ⟨hd, ?_⟩⟩
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ d
  · rw [revAt_le hi, hc i hi]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

/-- Reversal symmetry on `Fin (d + 1)` of the coefficients of a polynomial palindromic at degree
$d$. -/
theorem IsPalindromicAt.coeff_fin_rev {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p)
    (i : Fin (d + 1)) :
    p.coeff i.rev = p.coeff i := by
  have hval : (i.rev : ℕ) = d - i := by
    rw [Fin.val_rev]
    omega
  rw [hval]
  exact hp.coeff_sub (Nat.lt_succ_iff.mp i.isLt)

variable (d : ℕ) in
/-- The zero polynomial is palindromic at every formal degree $d$. -/
theorem IsPalindromicAt.zero : IsPalindromicAt d (0 : R[X]) :=
  ⟨by simp, reflect_zero⟩

/-- The unit polynomial $1$ is palindromic at degree $0$. -/
theorem IsPalindromicAt.one_zero : IsPalindromicAt 0 (1 : R[X]) :=
  ⟨by simp, by simp⟩

/-- Every constant polynomial $C(r)$ is palindromic at degree $0$. -/
theorem IsPalindromicAt.C_zero (r : R) : IsPalindromicAt 0 (C r) :=
  ⟨natDegree_C r ▸ le_rfl, by simp⟩

/-- Palindromicity at degree $d$ is closed under polynomial addition. -/
theorem IsPalindromicAt.add {d : ℕ} {p q : R[X]}
    (hp : IsPalindromicAt d p) (hq : IsPalindromicAt d q) :
    IsPalindromicAt d (p + q) :=
  ⟨natDegree_add_le_of_degree_le hp.natDegree_le hq.natDegree_le,
    by rw [reflect_add, hp.reflect_eq, hq.reflect_eq]⟩

/-- Palindromicity at degree $d$ is closed under left multiplication by constants $C(r)$. -/
theorem IsPalindromicAt.C_mul {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p) (r : R) :
    IsPalindromicAt d (C r * p) :=
  ⟨le_trans (natDegree_C_mul_le r p) hp.natDegree_le, by rw [reflect_C_mul, hp.reflect_eq]⟩

/-- Palindromicity at degree $d$ is closed under finite sums. -/
theorem IsPalindromicAt.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ a ∈ s, IsPalindromicAt d (f a)) :
    IsPalindromicAt d (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The product of a polynomial palindromic at degree $m$ and a polynomial palindromic at degree
$n$ is palindromic at degree $m + n$. -/
theorem IsPalindromicAt.mul {m n : ℕ} {p q : R[X]}
    (hp : IsPalindromicAt m p) (hq : IsPalindromicAt n q) :
    IsPalindromicAt (m + n) (p * q) :=
  ⟨le_trans natDegree_mul_le (add_le_add hp.natDegree_le hq.natDegree_le),
    by rw [reflect_mul p q hp.natDegree_le hq.natDegree_le, hp.reflect_eq, hq.reflect_eq]⟩

/-- Ring homomorphisms preserve palindromicity at degree $d$ under `Polynomial.map`. -/
theorem IsPalindromicAt.map {S : Type*} [Semiring S] {d : ℕ} {p : R[X]}
    (hp : IsPalindromicAt d p) (f : R →+* S) :
    IsPalindromicAt d (p.map f) :=
  ⟨le_trans natDegree_map_le hp.natDegree_le, by rw [reflect_map, hp.reflect_eq]⟩

end IsPalindromicAtSemiring

section IsPalindromicAtRing

variable {R : Type*} [Ring R]

/-- Palindromicity at degree $d$ is closed under negation. -/
theorem IsPalindromicAt.neg {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p) :
    IsPalindromicAt d (-p) :=
  ⟨(natDegree_neg p).le.trans hp.natDegree_le, by rw [reflect_neg, hp.reflect_eq]⟩

/-- Palindromicity at degree $d$ is closed under subtraction. -/
theorem IsPalindromicAt.sub {d : ℕ} {p q : R[X]}
    (hp : IsPalindromicAt d p) (hq : IsPalindromicAt d q) :
    IsPalindromicAt d (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

end IsPalindromicAtRing

section IsLefschetzAtPreorder

variable {R : Type*} [Semiring R] [Preorder R]

/-- A polynomial $p \in R[X]$ is Lefschetz at formal degree $d \in \mathbb{N}$ if $p$ is
palindromic at degree $d$, all coefficients of $p$ are nonnegative, and its coefficient tuple on
$\mathrm{Fin}\, (d + 1)$ is unimodal. -/
def IsLefschetzAt (d : ℕ) (p : R[X]) : Prop :=
  IsPalindromicAt d p ∧ (∀ k : ℕ, 0 ≤ p.coeff k) ∧
    IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i)

/-- Definitional equality for `PaperLib.Polynomial.IsLefschetzAt`. -/
lemma isLefschetzAt_def (d : ℕ) (p : R[X]) :
    IsLefschetzAt d p =
      (IsPalindromicAt d p ∧ (∀ k : ℕ, 0 ≤ p.coeff k) ∧
        IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i)) := by
  rw [IsLefschetzAt]

/-- Unfolding equivalence characterizing `PaperLib.Polynomial.IsLefschetzAt`. -/
@[grind =]
lemma isLefschetzAt_iff {d : ℕ} {p : R[X]} :
    IsLefschetzAt d p ↔
      IsPalindromicAt d p ∧ (∀ k : ℕ, 0 ≤ p.coeff k) ∧
        IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i) :=
  Iff.rfl

/-- Every polynomial Lefschetz at degree $d$ is palindromic at degree $d$. -/
lemma IsLefschetzAt.isPalindromicAt {d : ℕ} {p : R[X]} (hp : IsLefschetzAt d p) :
    IsPalindromicAt d p :=
  hp.1

/-- Every coefficient of a polynomial Lefschetz at degree $d$ is nonnegative. -/
lemma IsLefschetzAt.coeff_nonneg {d : ℕ} {p : R[X]} (hp : IsLefschetzAt d p) (k : ℕ) :
    0 ≤ p.coeff k :=
  hp.2.1 k

/-- The coefficient sequence on $\mathrm{Fin}\, (d + 1)$ of a degree-$d$ Lefschetz polynomial is
unimodal. -/
lemma IsLefschetzAt.isUnimodalFin {d : ℕ} {p : R[X]} (hp : IsLefschetzAt d p) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i) :=
  hp.2.2

/-- The central index $\lfloor d / 2 \rfloor$ is a mode of the coefficient sequence on
$\mathrm{Fin}\, (d + 1)$ of any degree-$d$ Lefschetz polynomial. -/
theorem IsLefschetzAt.isModeOfFin_half {d : ℕ} {p : R[X]} (hp : IsLefschetzAt d p) :
    IsModeOfFin (fun i : Fin (d + 1) ↦ p.coeff i)
      ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ :=
  (isUnimodalFin_iff_isModeOfFin_half_of_rev hp.isPalindromicAt.coeff_fin_rev).mp
    hp.isUnimodalFin

/-- Characterization of `PaperLib.Polynomial.IsLefschetzAt` replacing existential unimodality by
the centered mode $\lfloor d / 2 \rfloor$. -/
theorem isLefschetzAt_iff_isModeOfFin_half {d : ℕ} {p : R[X]} :
    IsLefschetzAt d p ↔
      IsPalindromicAt d p ∧ (∀ k : ℕ, 0 ≤ p.coeff k) ∧
        IsModeOfFin (fun i : Fin (d + 1) ↦ p.coeff i)
          ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ :=
  ⟨fun hp ↦ ⟨hp.isPalindromicAt, hp.coeff_nonneg, hp.isModeOfFin_half⟩,
    fun ⟨hpal, hnn, hmode⟩ ↦ ⟨hpal, hnn, isUnimodalFin_iff.mpr ⟨_, hmode⟩⟩⟩

variable (d : ℕ) in
/-- The zero polynomial is Lefschetz at every formal degree $d$. -/
theorem IsLefschetzAt.zero : IsLefschetzAt d (0 : R[X]) :=
  ⟨IsPalindromicAt.zero d, fun _ ↦ by simp, by simp⟩

/-- A constant polynomial $C(r)$ with $0 \le r$ is Lefschetz at degree $0$. -/
theorem IsLefschetzAt.C_zero_of_nonneg {r : R} (hr : 0 ≤ r) : IsLefschetzAt 0 (C r) := by
  refine ⟨IsPalindromicAt.C_zero r, fun k ↦ ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · simpa using hr
    · simp [coeff_C_of_ne_zero hk]
  · have hfn : (fun i : Fin 1 ↦ (C r).coeff i) = fun _ : Fin 1 ↦ r := by
      ext i
      have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
      rw [hi, coeff_C_zero]
    rw [hfn]
    exact IsUnimodalFin.const 0 r

end IsLefschetzAtPreorder

section IsLefschetzAtOrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- The unit polynomial $1$ is Lefschetz at degree $0$. -/
theorem IsLefschetzAt.one_zero : IsLefschetzAt 0 (1 : R[X]) := by
  simpa using IsLefschetzAt.C_zero_of_nonneg (zero_le_one' R)

/-- Degree-$d$ Lefschetz polynomials are closed under addition. -/
theorem IsLefschetzAt.add {d : ℕ} {p q : R[X]}
    (hp : IsLefschetzAt d p) (hq : IsLefschetzAt d q) :
    IsLefschetzAt d (p + q) := by
  rw [isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨hp.isPalindromicAt.add hq.isPalindromicAt, fun k ↦ ?_, ?_⟩
  · rw [coeff_add]
    exact add_nonneg (hp.coeff_nonneg k) (hq.coeff_nonneg k)
  · simpa only [coeff_add] using IsModeOfFin.add hp.isModeOfFin_half hq.isModeOfFin_half

/-- Degree-$d$ Lefschetz polynomials are closed under finite sums. -/
theorem IsLefschetzAt.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ a ∈ s, IsLefschetzAt d (f a)) :
    IsLefschetzAt d (∑ a ∈ s, f a) := by
  rw [isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨IsPalindromicAt.sum fun a ha ↦ (hf a ha).isPalindromicAt, fun k ↦ ?_, ?_⟩
  · rw [finsetSum_coeff]
    exact Finset.sum_nonneg fun a ha ↦ (hf a ha).coeff_nonneg k
  · simpa only [finsetSum_coeff] using IsModeOfFin.sum fun a ha ↦ (hf a ha).isModeOfFin_half

/-- Degree-$d$ Lefschetz polynomials are closed under left multiplication by nonnegative constants
$C(r)$. -/
theorem IsLefschetzAt.C_mul_of_nonneg {d : ℕ} {p : R[X]}
    (hp : IsLefschetzAt d p) {r : R} (hr : 0 ≤ r) :
    IsLefschetzAt d (C r * p) := by
  rw [isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨hp.isPalindromicAt.C_mul r, fun k ↦ ?_, ?_⟩
  · rw [coeff_C_mul]
    exact mul_nonneg hr (hp.coeff_nonneg k)
  · simpa only [coeff_C_mul] using IsModeOfFin.const_mul_of_nonneg hp.isModeOfFin_half hr

end IsLefschetzAtOrderedSemiring

section SymmIntervalSemiring

/-- The symmetric interval polynomial $\sum_{j = k}^{d - k} X^j \in R[X]$ of formal degree $d$
and lower cutoff $k$. -/
noncomputable def symmInterval (R : Type*) [Semiring R] (d k : ℕ) : R[X] :=
  ∑ j ∈ Finset.Icc k (d - k), X ^ j

/-- Definitional equality for `PaperLib.Polynomial.symmInterval`. -/
lemma symmInterval_def (R : Type*) [Semiring R] (d k : ℕ) :
    symmInterval R d k = ∑ j ∈ Finset.Icc k (d - k), X ^ j := by
  rw [symmInterval]

/-- Coefficient formula for `PaperLib.Polynomial.symmInterval`. -/
@[simp, grind =]
theorem coeff_symmInterval (R : Type*) [Semiring R] (d k i : ℕ) :
    (symmInterval R d k).coeff i = if k ≤ i ∧ i ≤ d - k then 1 else 0 := by
  simp only [symmInterval, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_Icc]

/-- Ring homomorphisms map `PaperLib.Polynomial.symmInterval` to
`PaperLib.Polynomial.symmInterval`. -/
@[simp]
theorem map_symmInterval {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (d k : ℕ) :
    (symmInterval R d k).map f = symmInterval S d k := by
  simp only [symmInterval, _root_.Polynomial.map_sum, _root_.Polynomial.map_pow, map_X]

/-- Every symmetric interval polynomial `symmInterval R d k` is palindromic at degree $d$. -/
theorem isPalindromicAt_symmInterval (R : Type*) [Semiring R] (d k : ℕ) :
    IsPalindromicAt d (symmInterval R d k) := by
  rw [isPalindromicAt_iff_coeff]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_symmInterval, ite_eq_right]
    omega
  · simp only [coeff_symmInterval]
    congr 1
    exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma symmInterval_mul_C {R : Type*} [Semiring R] (d k : ℕ) (r : R) :
    symmInterval R d k * C r = C r * symmInterval R d k := by
  simp only [symmInterval, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (commute_X_pow (C r) j).eq

private lemma mul_symmInterval_nat {m n k₁ k₂ : ℕ} (hk₁ : 2 * k₁ ≤ m) (hk₂ : 2 * k₂ ≤ n) :
    symmInterval ℕ m k₁ * symmInterval ℕ n k₂ =
      ∑ r ∈ Finset.Icc 0 (min (m - 2 * k₁) (n - 2 * k₂)),
        symmInterval ℕ (m + n) (k₁ + k₂ + r) := by
  ext i
  rw [coeff_mul, finsetSum_coeff]
  simp only [coeff_symmInterval, mul_ite, ite_mul, one_mul, mul_zero, zero_mul, ← ite_and]
  rw [Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
  let L := max k₁ (i - (n - k₂))
  refine Finset.card_bij (fun x _ ↦ x.1 - L) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_Icc] at hx ⊢
    omega
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
    ext <;> omega
  · intro r hr
    refine ⟨(L + r, i - (L + r)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_Icc] at hr ⊢
      omega
    · dsimp only
      omega

/-- Product expansion of two symmetric interval polynomials with $2 k_1 \le m$ and $2 k_2 \le n$
into a sum of symmetric interval polynomials at degree $m + n$. -/
theorem mul_symmInterval_eq_sum (R : Type*) [Semiring R] {m n k₁ k₂ : ℕ}
    (hk₁ : 2 * k₁ ≤ m) (hk₂ : 2 * k₂ ≤ n) :
    symmInterval R m k₁ * symmInterval R n k₂ =
      ∑ r ∈ Finset.Icc 0 (min (m - 2 * k₁) (n - 2 * k₂)),
        symmInterval R (m + n) (k₁ + k₂ + r) := by
  simpa only [_root_.Polynomial.map_mul, _root_.Polynomial.map_sum, map_symmInterval] using
    congr_arg (_root_.Polynomial.map (Nat.castRingHom R)) (mul_symmInterval_nat hk₁ hk₂)

end SymmIntervalSemiring

section SymmIntervalOrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- For $2 k \le d$, the symmetric interval polynomial `symmInterval R d k` is Lefschetz at
degree $d$. -/
theorem isLefschetzAt_symmInterval {d k : ℕ} (hk : 2 * k ≤ d) :
    IsLefschetzAt d (symmInterval R d k) := by
  rw [isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨isPalindromicAt_symmInterval R d k, fun i ↦ ?_, ?_⟩
  · rw [coeff_symmInterval]
    split_ifs
    · exact zero_le_one' R
    · exact le_rfl
  · rw [isModeOfFin_iff]
    have hlo : k ≤ d / 2 := by omega
    have hhi : d / 2 ≤ d - k := by omega
    refine ⟨fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
    · simp only [Fin.le_iff_val_le_val] at hij hjm
      have hi_ub : (i : ℕ) ≤ d - k := le_trans (le_trans hij hjm) hhi
      have hj_ub : (j : ℕ) ≤ d - k := le_trans hjm hhi
      simp only [coeff_symmInterval, hi_ub, hj_ub, and_true]
      split_ifs with hki hkj
      · exact le_rfl
      · exact absurd (le_trans hki hij) hkj
      · exact zero_le_one' R
      · exact le_rfl
    · simp only [Fin.le_iff_val_le_val] at hmi hij
      have hi_lb : k ≤ (i : ℕ) := le_trans hlo hmi
      have hj_lb : k ≤ (j : ℕ) := le_trans hi_lb hij
      simp only [coeff_symmInterval, hi_lb, hj_lb, true_and]
      split_ifs with hju hiu
      · exact le_rfl
      · exact absurd (le_trans hij hju) hiu
      · exact zero_le_one' R
      · exact le_rfl

end SymmIntervalOrderedSemiring

section SymmIntervalRing

variable {R : Type*} [Ring R]

private lemma add_sum_range_sub_coeff (p : R[X]) :
    ∀ i : ℕ, p.coeff 0 + ∑ m ∈ Finset.range i, (p.coeff (m + 1) - p.coeff m) = p.coeff i
  | 0 => by simp
  | i + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, add_sum_range_sub_coeff p i, add_sub_cancel]

/-- Every polynomial $p \in R[X]$ palindromic at degree $d$ decomposes as a linear combination of
the symmetric interval polynomials $\mathrm{symmInterval}(R, d, k)$ for
$0 \le k \le \lfloor d / 2 \rfloor$. -/
theorem eq_add_sum_symmInterval_of_isPalindromicAt {d : ℕ} {p : R[X]}
    (hp : IsPalindromicAt d p) :
    p = C (p.coeff 0) * symmInterval R d 0 +
      ∑ k ∈ Finset.Icc 1 (d / 2), C (p.coeff k - p.coeff (k - 1)) * symmInterval R d k := by
  let q : R[X] :=
    C (p.coeff 0) * symmInterval R d 0 +
      ∑ k ∈ Finset.Icc 1 (d / 2), C (p.coeff k - p.coeff (k - 1)) * symmInterval R d k
  have hq_pal : IsPalindromicAt d q :=
    ((isPalindromicAt_symmInterval R d 0).C_mul (p.coeff 0)).add
      (IsPalindromicAt.sum fun k _ ↦
        (isPalindromicAt_symmInterval R d k).C_mul (p.coeff k - p.coeff (k - 1)))
  have hle : ∀ i ≤ d / 2, p.coeff i = q.coeff i := by
    intro i hi
    dsimp only [q]
    rw [coeff_add, coeff_C_mul, coeff_symmInterval, finsetSum_coeff]
    have hi0 : 0 ≤ i ∧ i ≤ d - 0 := by omega
    rw [ite_eq_left hi0, mul_one]
    have hsub :
        (∑ k ∈ Finset.Icc 1 (d / 2),
            (C (p.coeff k - p.coeff (k - 1)) * symmInterval R d k).coeff i) =
          ∑ k ∈ Finset.Icc 1 i, (p.coeff k - p.coeff (k - 1)) := by
      simp only [coeff_C_mul, coeff_symmInterval, mul_ite, mul_one, mul_zero]
      have h1 :
          (∑ k ∈ Finset.Icc 1 i,
              if k ≤ i ∧ i ≤ d - k then p.coeff k - p.coeff (k - 1) else 0) =
            ∑ k ∈ Finset.Icc 1 (d / 2),
              if k ≤ i ∧ i ≤ d - k then p.coeff k - p.coeff (k - 1) else 0 := by
        refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
        · rw [Finset.mem_Icc] at hk ⊢
          omega
        · rw [Finset.mem_Icc] at hk hnot
          rw [ite_eq_right]
          omega
      rw [← h1]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [ite_eq_left (by omega)]
    have hshift :
        (∑ k ∈ Finset.Icc 1 i, (p.coeff k - p.coeff (k - 1))) =
          ∑ m ∈ Finset.range i, (p.coeff (m + 1) - p.coeff m) := by
      symm
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Icc]
        omega
      · intro m₁ _ m₂ _ hEq
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _
        simp
    rw [hsub, hshift, add_sum_range_sub_coeff]
  ext i
  by_cases hi_half : i ≤ d / 2
  · exact hle i hi_half
  · by_cases hid : i ≤ d
    · calc
        p.coeff i = p.coeff (d - i) := (hp.coeff_sub hid).symm
        _ = q.coeff (d - i) := hle (d - i) (by omega)
        _ = q.coeff i := hq_pal.coeff_sub hid
    · have hlt : d < i := Nat.lt_of_not_ge hid
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.natDegree_le hlt),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_pal.natDegree_le hlt)]

private lemma eq_sum_Icc_symmInterval_of_isPalindromicAt {d : ℕ} {p : R[X]}
    (hp : IsPalindromicAt d p) :
    p = ∑ k ∈ Finset.Icc 0 (d / 2),
      C (if k = 0 then p.coeff 0 else p.coeff k - p.coeff (k - 1)) * symmInterval R d k := by
  have hIcc : Finset.Icc 0 (d / 2) = insert 0 (Finset.Icc 1 (d / 2)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 (d / 2) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot, ite_eq_left rfl]
  conv_lhs => rw [eq_add_sum_symmInterval_of_isPalindromicAt hp]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [ite_eq_right (by omega)]

end SymmIntervalRing

section AndrewsStanley

variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]

/-- For a degree-$d$ Lefschetz polynomial $p \in R[X]$, the successive coefficient differences
$p_k - p_{k - 1}$ are nonnegative for $1 \le k \le \lfloor d / 2 \rfloor$. -/
theorem IsLefschetzAt.sub_coeff_nonneg {d : ℕ} {p : R[X]} (hp : IsLefschetzAt d p)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (d / 2)) :
    0 ≤ p.coeff k - p.coeff (k - 1) := by
  rw [Finset.mem_Icc] at hk
  have hk_lt : k < d + 1 := by omega
  have hkm_lt : k - 1 < d + 1 := by omega
  have hle : p.coeff (k - 1) ≤ p.coeff k :=
    hp.isModeOfFin_half.mono_left (i := ⟨k - 1, hkm_lt⟩) (j := ⟨k, hk_lt⟩)
      (by simp only [Fin.mk_le_mk]; omega)
      (by simp only [Fin.mk_le_mk]; omega)
  exact sub_nonneg.mpr hle

/-- **Andrews–Stanley Theorem**: the product of a degree-$m$ Lefschetz polynomial and a degree-$n$
Lefschetz polynomial over an ordered ring is Lefschetz at degree $m + n$. -/
theorem IsLefschetzAt.mul {m n : ℕ} {p q : R[X]}
    (hp : IsLefschetzAt m p) (hq : IsLefschetzAt n q) :
    IsLefschetzAt (m + n) (p * q) := by
  rw [eq_sum_Icc_symmInterval_of_isPalindromicAt hp.isPalindromicAt,
    eq_sum_Icc_symmInterval_of_isPalindromicAt hq.isPalindromicAt, Finset.sum_mul]
  refine IsLefschetzAt.sum fun k₁ hk₁ ↦ ?_
  rw [Finset.mul_sum]
  refine IsLefschetzAt.sum fun k₂ hk₂ ↦ ?_
  let c₁ : R := if k₁ = 0 then p.coeff 0 else p.coeff k₁ - p.coeff (k₁ - 1)
  let c₂ : R := if k₂ = 0 then q.coeff 0 else q.coeff k₂ - q.coeff (k₂ - 1)
  have hc₁ : 0 ≤ c₁ := by
    dsimp only [c₁]
    split_ifs with h0
    · exact hp.coeff_nonneg 0
    · rw [Finset.mem_Icc] at hk₁
      exact hp.sub_coeff_nonneg (Finset.mem_Icc.mpr ⟨by omega, hk₁.2⟩)
  have hc₂ : 0 ≤ c₂ := by
    dsimp only [c₂]
    split_ifs with h0
    · exact hq.coeff_nonneg 0
    · rw [Finset.mem_Icc] at hk₂
      exact hq.sub_coeff_nonneg (Finset.mem_Icc.mpr ⟨by omega, hk₂.2⟩)
  have hprod :
      (C c₁ * symmInterval R m k₁) * (C c₂ * symmInterval R n k₂) =
        C (c₁ * c₂) * (symmInterval R m k₁ * symmInterval R n k₂) := by
    calc
      (C c₁ * symmInterval R m k₁) * (C c₂ * symmInterval R n k₂)
          = C c₁ * (symmInterval R m k₁ * C c₂) * symmInterval R n k₂ := by
            simp only [mul_assoc]
      _ = (C c₁ * C c₂) * (symmInterval R m k₁ * symmInterval R n k₂) := by
            rw [symmInterval_mul_C]
            simp only [mul_assoc]
      _ = C (c₁ * c₂) * (symmInterval R m k₁ * symmInterval R n k₂) := by
            rw [C_mul]
  rw [hprod]
  refine IsLefschetzAt.C_mul_of_nonneg ?_ (mul_nonneg hc₁ hc₂)
  rw [Finset.mem_Icc] at hk₁ hk₂
  rw [mul_symmInterval_eq_sum R (by omega) (by omega)]
  refine IsLefschetzAt.sum fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  exact isLefschetzAt_symmInterval (by omega)

end AndrewsStanley

section SeparationWitnesses

/-- Concrete positive witness: $1 + 2 X + X^2 \in \mathbb{Z}[X]$ is Lefschetz at degree $2$. -/
theorem isLefschetzAt_two_one_add_two_X_add_X_sq :
    IsLefschetzAt 2 (1 + 2 * X + X ^ 2 : ℤ[X]) := by
  have h1 : IsLefschetzAt 1 (symmInterval ℤ 1 0) :=
    isLefschetzAt_symmInterval (by decide)
  have h1_eq : symmInterval ℤ 1 0 = 1 + X := by
    have hIcc : Finset.Icc 0 (1 - 0) = ({0, 1} : Finset ℕ) := by decide
    rw [symmInterval_def, hIcc]
    simp
  rw [h1_eq] at h1
  have h2 := h1.mul h1
  have hring : ((1 + X) * (1 + X) : ℤ[X]) = 1 + 2 * X + X ^ 2 := by ring
  rwa [hring] at h2

/-- The valley polynomial $1 + X^2 \in \mathbb{Z}[X]$ is palindromic at degree $2$. -/
theorem isPalindromicAt_two_one_add_X_sq :
    IsPalindromicAt 2 (1 + X ^ 2 : ℤ[X]) := by
  have h0 := isPalindromicAt_symmInterval ℤ 2 0
  have h1 := isPalindromicAt_symmInterval ℤ 2 1
  have hsub := h0.sub h1
  have heq : symmInterval ℤ 2 0 - symmInterval ℤ 2 1 = (1 + X ^ 2 : ℤ[X]) := by
    have hI0 : Finset.Icc 0 (2 - 0) = ({0, 1, 2} : Finset ℕ) := by decide
    have hI1 : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
    rw [symmInterval_def, symmInterval_def, hI0, hI1]
    simp [Finset.sum_insert]
    ring
  rwa [heq] at hsub

/-- Every coefficient of $1 + X^2 \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_nonneg_one_add_X_sq (k : ℕ) :
    0 ≤ (1 + X ^ 2 : ℤ[X]).coeff k := by
  simp only [coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> omega

/-- Negative witness separating `IsLefschetzAt` from palindromicity with nonnegative coefficients:
$1 + X^2 \in \mathbb{Z}[X]$ is not Lefschetz at degree $2$. -/
theorem not_isLefschetzAt_two_one_add_X_sq :
    ¬ IsLefschetzAt 2 (1 + X ^ 2 : ℤ[X]) := by
  intro h
  have hle := h.isModeOfFin_half.mono_left (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩)
    (by decide) le_rfl
  dsimp only at hle
  rw [coeff_add, coeff_add, coeff_one, coeff_one, coeff_X_pow, coeff_X_pow] at hle
  omega

private lemma coeff_one_add_two_X (n : ℕ) :
    (1 + 2 * X : ℤ[X]).coeff n =
      (if n = 0 then 1 else 0) + 2 * if n = 1 then 1 else 0 := by
  rw [coeff_add, show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul, coeff_one, coeff_X]

/-- The polynomial $1 + 2 X \in \mathbb{Z}[X]$ has `natDegree` at most $2$. -/
theorem natDegree_one_add_two_X_le_two :
    (1 + 2 * X : ℤ[X]).natDegree ≤ 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_one_add_two_X]
  split_ifs <;> omega

/-- Every coefficient of $1 + 2 X \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_nonneg_one_add_two_X (k : ℕ) :
    0 ≤ (1 + 2 * X : ℤ[X]).coeff k := by
  rw [coeff_one_add_two_X]
  split_ifs <;> omega

/-- The coefficient sequence of $1 + 2 X \in \mathbb{Z}[X]$ on `Fin 3` is unimodal. -/
theorem isUnimodalFin_two_one_add_two_X :
    IsUnimodalFin (fun i : Fin 3 ↦ (1 + 2 * X : ℤ[X]).coeff i) := by
  have hfn : (fun i : Fin 3 ↦ (1 + 2 * X : ℤ[X]).coeff i) = ![1, 2, 0] := by
    ext ⟨n, hn⟩
    rcases n with _ | _ | _ | n
    · change (1 + 2 * X : ℤ[X]).coeff 0 = 1
      rw [coeff_one_add_two_X]
      decide
    · change (1 + 2 * X : ℤ[X]).coeff 1 = 2
      rw [coeff_one_add_two_X]
      decide
    · change (1 + 2 * X : ℤ[X]).coeff 2 = 0
      rw [coeff_one_add_two_X]
      decide
    · omega
  rw [hfn]
  refine isUnimodalFin_iff.mpr ⟨1, ?_⟩
  rw [isModeOfFin_iff]
  decide

/-- Negative witness separating `IsPalindromicAt` from degree-bounded nonnegative unimodality:
$1 + 2 X \in \mathbb{Z}[X]$ is not palindromic at degree $2$. -/
theorem not_isPalindromicAt_two_one_add_two_X :
    ¬ IsPalindromicAt 2 (1 + 2 * X : ℤ[X]) := by
  intro h
  have hsym := h.coeff_sub (i := 0) (by decide)
  rw [coeff_one_add_two_X, coeff_one_add_two_X] at hsym
  omega

/-- Negative witness: $1 + 2 X \in \mathbb{Z}[X]$ is not Lefschetz at degree $2$. -/
theorem not_isLefschetzAt_two_one_add_two_X :
    ¬ IsLefschetzAt 2 (1 + 2 * X : ℤ[X]) :=
  fun h ↦ not_isPalindromicAt_two_one_add_two_X h.isPalindromicAt

end SeparationWitnesses

end PaperLib.Polynomial
