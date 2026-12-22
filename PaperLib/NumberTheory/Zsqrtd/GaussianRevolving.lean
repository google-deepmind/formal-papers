module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Davis–Knuth Revolving Representations of Gaussian Integers

This module formalizes Davis–Knuth revolving base-$(1 + i)$ representations of Gaussian integers
(C. Davis and D. E. Knuth, *Number Representations and Dragon Curves—I, II*, J. Recreational Math.
**3** (1970), 66–81 and 133–149).

Every Gaussian integer $z = x + y i \in \mathbb{Z}[i]$ admits a finite radix-$(1 + i)$ expansion
$z = \sum_{k=0}^n \delta_{n-k} (1 + i)^k$ whose digit sequence $\delta : \mathrm{Fin}\,(n + 1) \to
\mathbb{C}$ takes values in $\{0, 1, -1, i, -i\}$ and satisfies the *revolving* transition rule:
reading from left to right, consecutive nonzero digits advance through the cyclic order
$\cdots \to 1 \to (-i) \to (-1) \to i \to 1 \to \cdots$, i.e., $\delta_j = (-i)\,\delta_i$.

All proofs are constructive modulo standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and use zero custom axioms.

## Main declarations

- `GaussianInt.revolvingDigits`: the five-element digit alphabet $\{0, 1, -1, i, -i\} \subset
  \mathbb{C}$ together with definitional and membership API lemmas.
- `GaussianInt.IsRevolvingSeq`: predicate asserting that a finite sequence $\delta : \mathrm{Fin}\,m
  \to \mathbb{C}$ lies in `GaussianInt.revolvingDigits` and satisfies the cyclic transition
  $\delta_j = (-i)\,\delta_i$ across consecutive nonzero entries.
- `GaussianInt.exists_revolvingSeq_repr`, `GaussianInt.exists_revolving_repr`: the Davis–Knuth
  (1970) base-$(1 + i)$ revolving representation theorem for integer pairs $(x, y)$ and Gaussian
  integers $z : \text{GaussianInt}$.
- `GaussianInt.isRevolvingSeq_one_neg_I`, `GaussianInt.not_isRevolvingSeq_one_one`,
  `GaussianInt.two_not_mem_revolvingDigits`: concrete positive and negative witnesses.

## References

* Tobey Mathis, Kiko Kawamura, *Revolving sequences and Terdragon*, arXiv:2106.10549 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussianInt

/-- The five-digit alphabet $\{0, 1, -1, i, -i\} \subset \mathbb{C}$ of Davis–Knuth revolving
representations of Gaussian integers. -/
def revolvingDigits : Set ℂ :=
  {0, 1, -1, Complex.I, -Complex.I}

/-- Definitional equality for `GaussianInt.revolvingDigits`. -/
lemma revolvingDigits_def :
    revolvingDigits = ({0, 1, -1, Complex.I, -Complex.I} : Set ℂ) :=
  rfl

/-- Membership characterization for `GaussianInt.revolvingDigits`. -/
@[simp, grind =]
lemma mem_revolvingDigits_iff {z : ℂ} :
    z ∈ revolvingDigits ↔
      z = 0 ∨ z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  simp [revolvingDigits]

/-- Zero belongs to `GaussianInt.revolvingDigits`. -/
lemma zero_mem_revolvingDigits : (0 : ℂ) ∈ revolvingDigits := by simp

/-- One belongs to `GaussianInt.revolvingDigits`. -/
lemma one_mem_revolvingDigits : (1 : ℂ) ∈ revolvingDigits := by simp

/-- Negative one belongs to `GaussianInt.revolvingDigits`. -/
lemma neg_one_mem_revolvingDigits : (-1 : ℂ) ∈ revolvingDigits := by simp

/-- The imaginary unit `Complex.I` belongs to `GaussianInt.revolvingDigits`. -/
lemma I_mem_revolvingDigits : Complex.I ∈ revolvingDigits := by simp

/-- The negated imaginary unit `-Complex.I` belongs to `GaussianInt.revolvingDigits`. -/
lemma neg_I_mem_revolvingDigits : -Complex.I ∈ revolvingDigits := by simp

/-- Negative membership witness: `2` is not in `GaussianInt.revolvingDigits`. -/
lemma two_not_mem_revolvingDigits : (2 : ℂ) ∉ revolvingDigits := by
  rw [mem_revolvingDigits_iff]
  rintro (h | h | h | h | h)
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · have hre := congr_arg Complex.re h
    norm_num at hre
  · have hre := congr_arg Complex.re h
    norm_num at hre

/-- A finite sequence $\delta : \mathrm{Fin}\,m \to \mathbb{C}$ is a *Gaussian revolving sequence*
(Davis–Knuth, 1970) if every entry lies in $\{0, 1, -1, i, -i\}$ and any two consecutive nonzero
entries (from left to right, i.e., $i < j$ with $\delta_k = 0$ for $i < k < j$) satisfy
$\delta_j = (-i)\,\delta_i$, following the cyclic order
$\cdots \to 1 \to (-i) \to (-1) \to i \to 1 \to \cdots$. -/
def IsRevolvingSeq {m : ℕ} (δ : Fin m → ℂ) : Prop :=
  (∀ k : Fin m, δ k ∈ revolvingDigits) ∧
    ∀ i j : Fin m, i < j → δ i ≠ 0 → δ j ≠ 0 →
      (∀ k : Fin m, i < k → k < j → δ k = 0) → δ j = (-Complex.I) * δ i

/-- Definitional equality for `GaussianInt.IsRevolvingSeq`. -/
lemma isRevolvingSeq_def {m : ℕ} (δ : Fin m → ℂ) :
    IsRevolvingSeq δ =
      ((∀ k : Fin m, δ k ∈ revolvingDigits) ∧
        ∀ i j : Fin m, i < j → δ i ≠ 0 → δ j ≠ 0 →
          (∀ k : Fin m, i < k → k < j → δ k = 0) → δ j = (-Complex.I) * δ i) :=
  rfl

/-- Logical equivalence unfolding `GaussianInt.IsRevolvingSeq`. -/
@[simp, grind =]
lemma isRevolvingSeq_iff {m : ℕ} {δ : Fin m → ℂ} :
    IsRevolvingSeq δ ↔
      (∀ k : Fin m, δ k ∈ revolvingDigits) ∧
        ∀ i j : Fin m, i < j → δ i ≠ 0 → δ j ≠ 0 →
          (∀ k : Fin m, i < k → k < j → δ k = 0) → δ j = (-Complex.I) * δ i :=
  Iff.rfl

private def dkUnitCoord : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)

private lemma dkUnitCoord_toComplex (r : Fin 4) :
    ((dkUnitCoord r).1 : ℂ) + ((dkUnitCoord r).2 : ℂ) * Complex.I = Complex.I ^ (r : ℕ) := by
  fin_cases r <;> simp [dkUnitCoord, pow_succ]

private lemma IPow_mem_revolvingDigits (r : Fin 4) :
    Complex.I ^ (r : ℕ) ∈ revolvingDigits := by
  fin_cases r <;> simp [pow_succ]

private lemma IPow_ne_zero (r : Fin 4) : Complex.I ^ (r : ℕ) ≠ 0 :=
  pow_ne_zero (r : ℕ) Complex.I_ne_zero

private lemma neg_I_mul_IPow_succ (r : Fin 4) :
    (-Complex.I) * Complex.I ^ (((r + 1 : Fin 4) : ℕ)) = Complex.I ^ (r : ℕ) := by
  fin_cases r <;> simp [pow_succ]

private lemma dkUnitCoord_sum_odd (r : Fin 4) :
    (dkUnitCoord r).1 + (dkUnitCoord r).2 = 1 ∨
      (dkUnitCoord r).1 + (dkUnitCoord r).2 = -1 := by
  fin_cases r <;> simp [dkUnitCoord]

private lemma dkUnitCoord_sq_sum (r : Fin 4) :
    (dkUnitCoord r).1 ^ 2 + (dkUnitCoord r).2 ^ 2 = 1 := by
  fin_cases r <;> simp [dkUnitCoord]

private def dkStep (x y : ℤ) (r : Fin 4) : ℤ × ℤ × Fin 4 :=
  if (x + y) % 2 = 0 then
    ((x + y) / 2, (y - x) / 2, r)
  else
    let u := dkUnitCoord r
    (((x - u.1) + (y - u.2)) / 2, ((y - u.2) - (x - u.1)) / 2, r + 1)

private noncomputable def dkDigit (x y : ℤ) (r : Fin 4) : ℂ :=
  if (x + y) % 2 = 0 then 0 else Complex.I ^ (r : ℕ)

private lemma dkStep_even_parity {a b : ℤ} (h : (a + b) % 2 = 0) :
    2 * ((a + b) / 2) = a + b ∧ 2 * ((b - a) / 2) = b - a := by
  omega

private lemma dkStep_odd_parity {x y : ℤ} (h : (x + y) % 2 ≠ 0) (r : Fin 4) :
    ((x - (dkUnitCoord r).1) + (y - (dkUnitCoord r).2)) % 2 = 0 := by
  rcases dkUnitCoord_sum_odd r with hu | hu <;> omega

private lemma dkStep_decomp (x y : ℤ) (r : Fin 4) :
    let s := dkStep x y r
    (x : ℂ) + (y : ℂ) * Complex.I =
      dkDigit x y r + (1 + Complex.I) * ((s.1 : ℂ) + (s.2.1 : ℂ) * Complex.I) := by
  dsimp only [dkStep, dkDigit]
  split_ifs with hpar
  · obtain ⟨h1, h2⟩ := dkStep_even_parity hpar
    have h1c : (2 : ℂ) * (((x + y) / 2 : ℤ) : ℂ) = (x : ℂ) + (y : ℂ) := by exact_mod_cast h1
    have h2c : (2 : ℂ) * (((y - x) / 2 : ℤ) : ℂ) = (y : ℂ) - (x : ℂ) := by exact_mod_cast h2
    calc (x : ℂ) + (y : ℂ) * Complex.I
        = (1 / 2 : ℂ) * ((2 * (((x + y) / 2 : ℤ) : ℂ) - 2 * (((y - x) / 2 : ℤ) : ℂ)) +
            (2 * (((x + y) / 2 : ℤ) : ℂ) + 2 * (((y - x) / 2 : ℤ) : ℂ)) * Complex.I) := by
          rw [h1c, h2c]
          ring
      _ = 0 + (1 + Complex.I) *
            ((((x + y) / 2 : ℤ) : ℂ) + (((y - x) / 2 : ℤ) : ℂ) * Complex.I) := by
          ring_nf
          rw [Complex.I_sq]
          ring
  · have hpar' := dkStep_odd_parity hpar r
    obtain ⟨h1, h2⟩ := dkStep_even_parity hpar'
    set ux := (dkUnitCoord r).1
    set uy := (dkUnitCoord r).2
    set x' := ((x - ux) + (y - uy)) / 2
    set y' := ((y - uy) - (x - ux)) / 2
    have h1c : (2 : ℂ) * (x' : ℂ) = ((x : ℂ) - (ux : ℂ)) + ((y : ℂ) - (uy : ℂ)) := by
      exact_mod_cast h1
    have h2c : (2 : ℂ) * (y' : ℂ) = ((y : ℂ) - (uy : ℂ)) - ((x : ℂ) - (ux : ℂ)) := by
      exact_mod_cast h2
    rw [← dkUnitCoord_toComplex r]
    calc (x : ℂ) + (y : ℂ) * Complex.I
        = ((ux : ℂ) + (uy : ℂ) * Complex.I) +
            (1 / 2 : ℂ) * ((2 * (x' : ℂ) - 2 * (y' : ℂ)) +
              (2 * (x' : ℂ) + 2 * (y' : ℂ)) * Complex.I) := by
          rw [h1c, h2c]
          ring
      _ = ((ux : ℂ) + (uy : ℂ) * Complex.I) +
            (1 + Complex.I) * ((x' : ℂ) + (y' : ℂ) * Complex.I) := by
          ring_nf
          rw [Complex.I_sq]
          ring

private lemma two_mul_sq_add_sq_div_two {a b : ℤ} (h : (a + b) % 2 = 0) :
    2 * (((a + b) / 2) ^ 2 + ((b - a) / 2) ^ 2) = a ^ 2 + b ^ 2 := by
  obtain ⟨h1, h2⟩ := dkStep_even_parity h
  have hsum : (2 * ((a + b) / 2)) ^ 2 + (2 * ((b - a) / 2)) ^ 2 =
      (a + b) ^ 2 + (b - a) ^ 2 := by rw [h1, h2]
  linarith [show (2 * ((a + b) / 2)) ^ 2 + (2 * ((b - a) / 2)) ^ 2 =
      4 * (((a + b) / 2) ^ 2 + ((b - a) / 2) ^ 2) by ring,
    show (a + b) ^ 2 + (b - a) ^ 2 = 2 * (a ^ 2 + b ^ 2) by ring]

private lemma dkStep_norm_lt_of_ge_six {x y : ℤ} (hN : 6 ≤ x ^ 2 + y ^ 2) (r : Fin 4) :
    (dkStep x y r).1 ^ 2 + (dkStep x y r).2.1 ^ 2 < x ^ 2 + y ^ 2 := by
  dsimp only [dkStep]
  split_ifs with hpar
  · have heq := two_mul_sq_add_sq_div_two hpar
    linarith
  · have heq := two_mul_sq_add_sq_div_two (dkStep_odd_parity hpar r)
    have hu := dkUnitCoord_sq_sum r
    set ux := (dkUnitCoord r).1
    set uy := (dkUnitCoord r).2
    have hbound : (x - ux) ^ 2 + (y - uy) ^ 2 < 2 * (x ^ 2 + y ^ 2) := by
      have hid : 2 * ((x - ux) ^ 2 + (y - uy) ^ 2) + ((x + 2 * ux) ^ 2 + (y + 2 * uy) ^ 2) =
          3 * (x ^ 2 + y ^ 2) + 6 := by
        calc 2 * ((x - ux) ^ 2 + (y - uy) ^ 2) + ((x + 2 * ux) ^ 2 + (y + 2 * uy) ^ 2)
            = 3 * (x ^ 2 + y ^ 2) + 6 * (ux ^ 2 + uy ^ 2) := by ring
          _ = 3 * (x ^ 2 + y ^ 2) + 6 := by rw [hu]; ring
      have hsq : 0 ≤ (x + 2 * ux) ^ 2 + (y + 2 * uy) ^ 2 := by positivity
      have hne0 : (x + 2 * ux) ^ 2 + (y + 2 * uy) ^ 2 ≠ 0 := by
        intro hz
        have hx0 : x + 2 * ux = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (y + 2 * uy)]) (sq_nonneg _))
        have hy0 : y + 2 * uy = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x + 2 * ux)]) (sq_nonneg _))
        have hxy4 : x ^ 2 + y ^ 2 = 4 := by
          calc x ^ 2 + y ^ 2 = (-2 * ux) ^ 2 + (-2 * uy) ^ 2 := by
                rw [show x = -2 * ux by linarith, show y = -2 * uy by linarith]
            _ = 4 * (ux ^ 2 + uy ^ 2) := by ring
            _ = 4 := by rw [hu]; ring
        linarith
      have hpos : 1 ≤ (x + 2 * ux) ^ 2 + (y + 2 * uy) ^ 2 :=
        Int.add_one_le_of_lt (lt_of_le_of_ne hsq hne0.symm)
      linarith
    linarith

private def dkIter : ℕ → ℤ → ℤ → Fin 4 → ℤ × ℤ × Fin 4
  | 0, x, y, r => (x, y, r)
  | k + 1, x, y, r =>
    let s := dkStep x y r
    dkIter k s.1 s.2.1 s.2.2

private lemma abs_le_two_of_sq_le_five {a : ℤ} (ha : a ^ 2 ≤ 5) : -2 ≤ a ∧ a ≤ 2 := by
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 : 3 ≤ -a := by omega
    have h2 : 9 ≤ (-a) * (-a) := mul_le_mul h1 h1 (by omega) (by omega)
    linarith [show (-a) * (-a) = a ^ 2 by ring]
  · by_contra hgt
    push Not at hgt
    have h1 : 3 ≤ a := by omega
    have h2 : 9 ≤ a * a := mul_le_mul h1 h1 (by omega) (by omega)
    linarith [show a * a = a ^ 2 by ring]

private lemma dkIter_six_fin (i j : Fin 5) (r : Fin 4) :
    ((i : ℤ) - 2) ^ 2 + ((j : ℤ) - 2) ^ 2 ≤ 5 →
      (dkIter 6 ((i : ℤ) - 2) ((j : ℤ) - 2) r).1 = 0 ∧
        (dkIter 6 ((i : ℤ) - 2) ((j : ℤ) - 2) r).2.1 = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

private lemma dkIter_six_small {x y : ℤ} (hN : x ^ 2 + y ^ 2 ≤ 5) (r : Fin 4) :
    (dkIter 6 x y r).1 = 0 ∧ (dkIter 6 x y r).2.1 = 0 := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le_two_of_sq_le_five (by linarith [sq_nonneg y] : x ^ 2 ≤ 5)
  obtain ⟨hy_lo, hy_hi⟩ := abs_le_two_of_sq_le_five (by linarith [sq_nonneg x] : y ^ 2 ≤ 5)
  let i : Fin 5 := ⟨(x + 2).toNat, by omega⟩
  let j : Fin 5 := ⟨(y + 2).toNat, by omega⟩
  have hxi : (i : ℤ) - 2 = x := by
    change ((x + 2).toNat : ℤ) - 2 = x
    omega
  have hyj : (j : ℤ) - 2 = y := by
    change ((y + 2).toNat : ℤ) - 2 = y
    omega
  simpa only [hxi, hyj] using dkIter_six_fin i j r (by simpa only [hxi, hyj] using hN)

private lemma dkIter_exists_zero_aux :
    ∀ M : ℕ, ∀ (x y : ℤ) (r : Fin 4), (x ^ 2 + y ^ 2).toNat ≤ M →
      ∃ m : ℕ, (dkIter m x y r).1 = 0 ∧ (dkIter m x y r).2.1 = 0
  | M, x, y, r, hM => by
    by_cases hsmall : x ^ 2 + y ^ 2 ≤ 5
    · exact ⟨6, dkIter_six_small hsmall r⟩
    · push Not at hsmall
      have hlt : (dkStep x y r).1 ^ 2 + (dkStep x y r).2.1 ^ 2 < x ^ 2 + y ^ 2 :=
        dkStep_norm_lt_of_ge_six hsmall r
      have hM_pos : 0 < M := by
        have hpos : 0 < (x ^ 2 + y ^ 2).toNat := by omega
        omega
      obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
      have hle' : ((dkStep x y r).1 ^ 2 + (dkStep x y r).2.1 ^ 2).toNat ≤ M' := by
        have hnn : 0 ≤ (dkStep x y r).1 ^ 2 + (dkStep x y r).2.1 ^ 2 := by positivity
        omega
      obtain ⟨m, hm⟩ :=
        dkIter_exists_zero_aux M' (dkStep x y r).1 (dkStep x y r).2.1 (dkStep x y r).2.2 hle'
      exact ⟨m + 1, hm⟩

private lemma exists_revolvingSeq_repr_with_phase :
    ∀ (m : ℕ) (x y : ℤ) (r : Fin 4),
      (dkIter m x y r).1 = 0 → (dkIter m x y r).2.1 = 0 →
        ∃ (n : ℕ) (δ : Fin (n + 1) → ℂ),
          IsRevolvingSeq δ ∧
            (∀ j : Fin (n + 1), δ j ≠ 0 →
              (∀ k : Fin (n + 1), j < k → δ k = 0) → δ j = Complex.I ^ (r : ℕ)) ∧
            (x : ℂ) + (y : ℂ) * Complex.I =
              ∑ k : Fin (n + 1), δ (Fin.rev k) * (1 + Complex.I) ^ (k : ℕ)
  | 0, x, y, r, hx0, hy0 => by
    dsimp only [dkIter] at hx0 hy0
    subst hx0 hy0
    refine ⟨0, fun _ ↦ 0, ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ zero_mem_revolvingDigits, fun i _ _ hi _ _ ↦ (hi rfl).elim⟩
    · intro _ hj _
      exact (hj rfl).elim
    · simp
  | m + 1, x, y, r, hx0, hy0 => by
    dsimp only [dkIter] at hx0 hy0
    set s := dkStep x y r
    obtain ⟨n, δ', hrev', hlast', hsum'⟩ :=
      exists_revolvingSeq_repr_with_phase m s.1 s.2.1 s.2.2 hx0 hy0
    let d₀ : ℂ := dkDigit x y r
    let δ : Fin (n + 2) → ℂ := Fin.snoc δ' d₀
    refine ⟨n + 1, δ, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro k
        rcases Fin.eq_castSucc_or_eq_last k with ⟨k₀, rfl⟩ | rfl
        · simp only [δ, Fin.snoc_castSucc]
          exact hrev'.1 k₀
        · simp only [δ, Fin.snoc_last, d₀, dkDigit]
          split_ifs
          · exact zero_mem_revolvingDigits
          · exact IPow_mem_revolvingDigits r
      · intro i j hij hdi hdj hmid
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
        · obtain ⟨i₀, rfl⟩ :=
            Fin.eq_castSucc_of_ne_last (hij.trans (Fin.castSucc_lt_last j₀)).ne
          have hij₀ : i₀ < j₀ := Fin.castSucc_lt_castSucc_iff.mp hij
          have hdi' : δ' i₀ ≠ 0 := by simpa only [δ, Fin.snoc_castSucc] using hdi
          have hdj' : δ' j₀ ≠ 0 := by simpa only [δ, Fin.snoc_castSucc] using hdj
          simp only [δ, Fin.snoc_castSucc]
          refine hrev'.2 i₀ j₀ hij₀ hdi' hdj' fun k₀ hik₀ hkj₀ ↦ ?_
          simpa only [δ, Fin.snoc_castSucc] using
            hmid k₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hik₀)
              (Fin.castSucc_lt_castSucc_iff.mpr hkj₀)
        · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hij.ne
          have hdi' : δ' i₀ ≠ 0 := by simpa only [δ, Fin.snoc_castSucc] using hdi
          have hd₀_ne : d₀ ≠ 0 := by simpa only [δ, Fin.snoc_last] using hdj
          have hpar_odd : (x + y) % 2 ≠ 0 := by
            intro hev
            apply hd₀_ne
            simp [d₀, dkDigit, hev]
          have hd₀_eq : d₀ = Complex.I ^ (r : ℕ) := by
            simp [d₀, dkDigit, hpar_odd]
          have hs_r : s.2.2 = r + 1 := by
            simp [s, dkStep, hpar_odd]
          have hi₀_last : ∀ k₀ : Fin (n + 1), i₀ < k₀ → δ' k₀ = 0 := by
            intro k₀ hk₀
            simpa only [δ, Fin.snoc_castSucc] using
              hmid k₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk₀)
                (Fin.castSucc_lt_last k₀)
          have hδ'i₀ : δ' i₀ = Complex.I ^ ((r + 1 : Fin 4) : ℕ) := by
            rw [← hs_r]
            exact hlast' i₀ hdi' hi₀_last
          simp only [δ, Fin.snoc_last, Fin.snoc_castSucc, hd₀_eq, hδ'i₀]
          exact (neg_I_mul_IPow_succ r).symm
    · intro j hdj hafter
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · have hdj' : δ' j₀ ≠ 0 := by simpa only [δ, Fin.snoc_castSucc] using hdj
        have hlast_zero : d₀ = 0 := by
          simpa only [δ, Fin.snoc_last] using
            hafter (Fin.last (n + 1)) (Fin.castSucc_lt_last j₀)
        have hpar_even : (x + y) % 2 = 0 := by
          by_contra hodd
          have hd₀_eq : d₀ = Complex.I ^ (r : ℕ) := by simp [d₀, dkDigit, hodd]
          exact IPow_ne_zero r (hd₀_eq.symm.trans hlast_zero)
        have hs_r : s.2.2 = r := by
          simp [s, dkStep, hpar_even]
        simp only [δ, Fin.snoc_castSucc]
        rw [← hs_r]
        refine hlast' j₀ hdj' fun k₀ hjk₀ ↦ ?_
        simpa only [δ, Fin.snoc_castSucc] using
          hafter k₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjk₀)
      · have hd₀_ne : d₀ ≠ 0 := by simpa only [δ, Fin.snoc_last] using hdj
        have hpar_odd : (x + y) % 2 ≠ 0 := by
          intro hev
          apply hd₀_ne
          simp [d₀, dkDigit, hev]
        simp only [δ, Fin.snoc_last]
        simp [d₀, dkDigit, hpar_odd]
    · rw [dkStep_decomp x y r, hsum', Fin.sum_univ_succ (f := fun k : Fin (n + 2) ↦
        δ (Fin.rev k) * (1 + Complex.I) ^ (k : ℕ))]
      have h0 : δ (Fin.rev (0 : Fin (n + 2))) * (1 + Complex.I) ^ ((0 : Fin (n + 2)) : ℕ) =
          dkDigit x y r := by
        simp [δ, d₀]
      rw [h0]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.rev_succ, Fin.val_succ, pow_succ]
      simp only [δ, Fin.snoc_castSucc]
      ring

/-- **Davis–Knuth Revolving Representation Theorem (1970)**: for every pair of integers
$x, y \in \mathbb{Z}$, there exists a finite Gaussian revolving sequence
$\delta : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$ such that
$x + y i = \sum_{k=0}^n \delta_{n - k} (1 + i)^k$. -/
theorem exists_revolvingSeq_repr (x y : ℤ) :
    ∃ (n : ℕ) (δ : Fin (n + 1) → ℂ),
      IsRevolvingSeq δ ∧
        (x : ℂ) + (y : ℂ) * Complex.I =
          ∑ k : Fin (n + 1), δ (Fin.rev k) * (1 + Complex.I) ^ (k : ℕ) := by
  obtain ⟨m, hx0, hy0⟩ := dkIter_exists_zero_aux (x ^ 2 + y ^ 2).toNat x y 0 le_rfl
  obtain ⟨n, δ, hrev, _, hsum⟩ := exists_revolvingSeq_repr_with_phase m x y 0 hx0 hy0
  exact ⟨n, δ, hrev, hsum⟩

/-- Gaussian integer formulation of the **Davis–Knuth Revolving Representation Theorem (1970)**:
every $z \in \mathbb{Z}[i]$ has a base-$(1 + i)$ expansion
$(z : \mathbb{C}) = \sum_{k=0}^n \delta_{n - k} (1 + i)^k$ with $\delta$ satisfying
`GaussianInt.IsRevolvingSeq`. -/
theorem exists_revolving_repr (z : GaussianInt) :
    ∃ (n : ℕ) (δ : Fin (n + 1) → ℂ),
      IsRevolvingSeq δ ∧
        (z : ℂ) = ∑ k : Fin (n + 1), δ (Fin.rev k) * (1 + Complex.I) ^ (k : ℕ) := by
  rw [GaussianInt.toComplex_def]
  exact exists_revolvingSeq_repr z.re z.im

/-- Positive witness: the length-2 sequence `![1, -Complex.I]` is a Gaussian revolving sequence. -/
theorem isRevolvingSeq_one_neg_I : IsRevolvingSeq (![1, -Complex.I] : Fin 2 → ℂ) := by
  refine ⟨fun k ↦ ?_, fun i j hij _ _ _ ↦ ?_⟩
  · fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witness: the length-2 sequence `![1, 1]` fails the revolving transition rule. -/
theorem not_isRevolvingSeq_one_one : ¬ IsRevolvingSeq (![1, 1] : Fin 2 → ℂ) := by
  intro h
  have hstep :=
    h.2 0 1 (by decide) (by simp) (by simp) (fun k hk1 hk2 ↦ by omega)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hstep
  have him := congr_arg Complex.im hstep
  norm_num at him

end GaussianInt
