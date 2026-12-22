module

public import PaperLib.Algebra.Polynomial.GammaPositivity

/-!
# Central Mode, Unimodality, and Separation Witnesses for Gamma-Positive Polynomials

This module establishes the order-theoretic consequences of $\gamma$-positivity
(`Polynomial.IsGammaPositiveAt`): every polynomial $\gamma$-positive at formal degree $n$ is
palindromic at $n$ (and self-reciprocal whenever its degree-$n$ coefficient is nonzero), has
nonnegative coefficients over any ordered semiring, attains a central mode at
$\lfloor n / 2 \rfloor$ on `Fin (n + 1)`, and therefore has a unimodal coefficient sequence (so it
is Lefschetz at degree $n$). It concludes with three quadratic benchmark witnesses in `ℤ[X]` at
formal degree $2$ ($1 + 4X + X^2$, $1 + X + X^2$, and $1 + X^2$) establishing non-vacuity and
strictly separating $\gamma$-positivity, palindromic unimodality, and palindromic nonnegativity.

## Main declarations

* `Polynomial.IsGammaPositiveAt.isPalindromicAt`,
  `Polynomial.IsGammaPositiveAt.isSelfReciprocal_of_coeff_ne_zero`: palindromicity and
  self-reciprocity of $\gamma$-positive polynomials.
* `Polynomial.isModeOfFin_coeff_gammaBasis_nat`: the central index $\lfloor n / 2 \rfloor$ is a
  mode of the coefficient tuple of `gammaBasis ℕ n j` on `Fin (n + 1)` whenever $2 j \le n$.
* `Polynomial.IsGammaPositiveAt.coeff_nonneg`, `Polynomial.IsGammaPositiveAt.isModeOfFin_coeff`,
  `Polynomial.IsGammaPositiveAt.isUnimodalFin_coeff`,
  `Polynomial.IsGammaPositiveAt.isLefschetzAt`: coefficient nonnegativity, central mode
  $\lfloor n / 2 \rfloor$, unimodality, and Lefschetz property of $\gamma$-positive polynomials over
  ordered semirings.
* `Polynomial.isGammaPositiveAt_two_eulerian_witness`,
  `Polynomial.isPalindromicAt_and_unimodal_not_isGammaPositiveAt`,
  `Polynomial.isPalindromicAt_nonneg_not_isUnimodalFin`: degree-$2$ positive and negative
  separation witnesses in `ℤ[X]`.

## References

* Krishna Menon, *Gamma-positivity for octopuses: a bijective proof*, arXiv:2608.13247 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open PaperLib.Polynomial

section PalindromicConsequences

variable {R : Type*} [Semiring R] [PartialOrder R]

/-- Every polynomial $\gamma$-positive at formal degree $n$ is palindromic at formal
degree $n$. -/
theorem IsGammaPositiveAt.isPalindromicAt {n : ℕ} {p : R[X]} (hp : p.IsGammaPositiveAt n) :
    IsPalindromicAt n p := by
  obtain ⟨γ, _, rfl⟩ := isGammaPositiveAt_iff.mp hp
  exact isPalindromicAt_gammaExpand n γ

/-- Every polynomial $\gamma$-positive at formal degree $n$ with $p_n \neq 0$ is
self-reciprocal. -/
theorem IsGammaPositiveAt.isSelfReciprocal_of_coeff_ne_zero {n : ℕ} {p : R[X]}
    (hp : p.IsGammaPositiveAt n) (hc : p.coeff n ≠ 0) :
    p.IsSelfReciprocal :=
  IsPalindromicAt.isSelfReciprocal_of_coeff_ne_zero hp.isPalindromicAt hc

end PalindromicConsequences

section CentralModeAndUnimodality

private lemma coeff_gammaBasis_nat_le_succ {n j i : ℕ} (hj : 2 * j ≤ n) (hi : i < n / 2) :
    (gammaBasis ℕ n j).coeff i ≤ (gammaBasis ℕ n j).coeff (i + 1) := by
  rcases lt_or_ge i j with hij | hji
  · rw [coeff_gammaBasis_of_lt hij]
    exact Nat.zero_le _
  · have hji1 : j ≤ i + 1 := Nat.le_succ_of_le hji
    have hsub : i + 1 - j = i - j + 1 := by omega
    rw [coeff_gammaBasis, coeff_gammaBasis, ite_eq_left hji, ite_eq_left hji1, Nat.cast_id,
      Nat.cast_id, hsub]
    exact Nat.choose_le_succ_of_lt_half_left (by omega)

/-- For $2 j \le n$, the central index $\lfloor n / 2 \rfloor$ in `Fin (n + 1)` is a mode
of the coefficient sequence of `gammaBasis ℕ n j`. -/
theorem isModeOfFin_coeff_gammaBasis_nat {n j : ℕ} (hj : 2 * j ≤ n) :
    IsModeOfFin (fun i : Fin (n + 1) ↦ (gammaBasis ℕ n j).coeff i.val)
      ⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩ := by
  have hpal := isPalindromicAt_gammaBasis (R := ℕ) hj
  refine IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_) (fun k hk hmk ↦ ?_)
  · exact coeff_gammaBasis_nat_le_succ hj (Fin.lt_def.mp hik)
  · have hk_le : k.val ≤ n := by omega
    have hk1_le : k.val + 1 ≤ n := by omega
    have hmk' : n / 2 ≤ k.val := Fin.le_iff_val_le_val.mp hmk
    rcases eq_or_ne n (2 * k.val + 1) with hodd | hne
    · have hidx : k.val + 1 = n - k.val := by omega
      change (gammaBasis ℕ n j).coeff (k.val + 1) ≤ (gammaBasis ℕ n j).coeff k.val
      rw [hidx, hpal.coeff_sub hk_le]
    · have hsub : n - k.val = n - (k.val + 1) + 1 := by omega
      change (gammaBasis ℕ n j).coeff (k.val + 1) ≤ (gammaBasis ℕ n j).coeff k.val
      rw [← hpal.coeff_sub hk1_le, ← hpal.coeff_sub hk_le, hsub]
      exact coeff_gammaBasis_nat_le_succ hj (by omega)

section OrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

private lemma isModeOfFin_coeff_gammaBasis {n j : ℕ} (hj : 2 * j ≤ n) :
    IsModeOfFin (fun i : Fin (n + 1) ↦ (gammaBasis R n j).coeff i.val)
      ⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩ := by
  have hnat := isModeOfFin_coeff_gammaBasis_nat hj
  have hcast :
      ∀ k : ℕ, (gammaBasis R n j).coeff k = ((gammaBasis ℕ n j).coeff k : R) := fun k ↦ by
    rw [← gammaBasis_map (Nat.castRingHom R) n j, coeff_map, eq_natCast]
  refine isModeOfFin_iff.mpr ⟨fun a b hab hbm ↦ ?_, fun a b hma hab ↦ ?_⟩
  · rw [hcast a.val, hcast b.val]
    exact Nat.mono_cast (hnat.mono_left hab hbm)
  · rw [hcast b.val, hcast a.val]
    exact Nat.mono_cast (hnat.anti_right hma hab)

/-- Over any ordered semiring $R$, every coefficient of a polynomial $\gamma$-positive at formal
degree $n$ is nonnegative. -/
theorem IsGammaPositiveAt.coeff_nonneg {n : ℕ} {p : R[X]} (hp : p.IsGammaPositiveAt n) (i : ℕ) :
    0 ≤ p.coeff i := by
  obtain ⟨γ, hγ, rfl⟩ := isGammaPositiveAt_iff.mp hp
  rw [gammaExpand_def, finsetSum_coeff]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [coeff_C_mul, ← gammaBasis_map (Nat.castRingHom R) n j, coeff_map, eq_natCast]
  exact mul_nonneg (hγ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)

/-- Over any ordered semiring $R$, if $p \in R[X]$ is $\gamma$-positive at formal degree $n$, then
the central index $\lfloor n / 2 \rfloor \in \mathrm{Fin}\, (n + 1)$ is a mode of its coefficient
sequence on `Fin (n + 1)`. -/
theorem IsGammaPositiveAt.isModeOfFin_coeff {n : ℕ} {p : R[X]} (hp : p.IsGammaPositiveAt n) :
    IsModeOfFin (fun i : Fin (n + 1) ↦ p.coeff i.val)
      ⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩ := by
  obtain ⟨γ, hγ, rfl⟩ := isGammaPositiveAt_iff.mp hp
  have hsum :
      (fun i : Fin (n + 1) ↦ (gammaExpand n γ).coeff i.val) =
        fun i : Fin (n + 1) ↦
          ∑ j ∈ Finset.range (n / 2 + 1), γ j * (gammaBasis R n j).coeff i.val := by
    ext i
    simp only [gammaExpand_def, finsetSum_coeff, coeff_C_mul]
  rw [hsum]
  refine PaperLib.IsModeOfFin.sum fun j hj ↦ ?_
  have hj_half : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj_le : 2 * j ≤ n := by omega
  exact PaperLib.IsModeOfFin.const_mul_of_nonneg
    (isModeOfFin_coeff_gammaBasis (R := R) hj_le) (hγ j hj_half)

/-- Over any ordered semiring $R$, the coefficient sequence on `Fin (n + 1)` of any polynomial
$p \in R[X]$ that is $\gamma$-positive at formal degree $n$ is unimodal. -/
theorem IsGammaPositiveAt.isUnimodalFin_coeff {n : ℕ} {p : R[X]} (hp : p.IsGammaPositiveAt n) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ p.coeff i.val) :=
  isUnimodalFin_iff.mpr ⟨_, hp.isModeOfFin_coeff⟩

/-- Over any ordered semiring $R$, every polynomial $\gamma$-positive at formal degree $n$ is
Lefschetz at formal degree $n$. -/
theorem IsGammaPositiveAt.isLefschetzAt {n : ℕ} {p : R[X]} (hp : p.IsGammaPositiveAt n) :
    IsLefschetzAt n p :=
  isLefschetzAt_iff.mpr ⟨hp.isPalindromicAt, hp.coeff_nonneg, hp.isUnimodalFin_coeff⟩

end OrderedSemiring

end CentralModeAndUnimodality

section SeparationWitnesses

private lemma gammaExpand_two_int (a b : ℤ) :
    gammaExpand 2 (fun j ↦ if j = 0 then a else if j = 1 then b else 0) =
      C a + C (2 * a + b) * X + C a * X ^ 2 := by
  have hdiv : 2 / 2 + 1 = 2 := rfl
  rw [gammaExpand_def, hdiv, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [↓reduceIte, Nat.one_ne_zero, gammaBasis_def, pow_one, Nat.sub_self, pow_zero,
    mul_one, map_add, map_mul, map_ofNat]
  ring

/-- Positive benchmark witness: the Eulerian quadratic `1 + 4 * X + X ^ 2 : ℤ[X]` is
$\gamma$-positive at formal degree $2$ (with $\gamma_0 = 1$, $\gamma_1 = 2$), self-reciprocal, and
unimodal on `Fin 3`. -/
theorem isGammaPositiveAt_two_eulerian_witness :
    IsGammaPositiveAt 2 (1 + 4 * X + X ^ 2 : ℤ[X]) ∧
      (1 + 4 * X + X ^ 2 : ℤ[X]).IsSelfReciprocal ∧
      IsUnimodalFin (fun i : Fin 3 ↦ (1 + 4 * X + X ^ 2 : ℤ[X]).coeff i.val) := by
  let γ : ℕ → ℤ := fun j ↦ if j = 0 then 1 else if j = 1 then 2 else 0
  have heq : (1 + 4 * X + X ^ 2 : ℤ[X]) = gammaExpand 2 γ := by
    dsimp only [γ]
    rw [gammaExpand_two_int 1 2]
    norm_num
  have hgp : IsGammaPositiveAt 2 (1 + 4 * X + X ^ 2 : ℤ[X]) := by
    rw [heq]
    refine isGammaPositiveAt_gammaExpand_of_nonneg fun j hj ↦ ?_
    dsimp only [γ]
    split_ifs <;> omega
  have hc2 : (1 + 4 * X + X ^ 2 : ℤ[X]).coeff 2 ≠ 0 := by
    rw [heq, coeff_self_gammaExpand]
    decide
  exact ⟨hgp, hgp.isSelfReciprocal_of_coeff_ne_zero hc2, hgp.isUnimodalFin_coeff⟩

/-- Separation witness between palindromic unimodality and $\gamma$-positivity: the cyclotomic
quadratic `1 + X + X ^ 2 : ℤ[X]` is palindromic at formal degree $2$, self-reciprocal, and
unimodal on `Fin 3`, yet is not $\gamma$-positive at formal degree $2$. -/
theorem isPalindromicAt_and_unimodal_not_isGammaPositiveAt :
    IsPalindromicAt 2 (1 + X + X ^ 2 : ℤ[X]) ∧
      (1 + X + X ^ 2 : ℤ[X]).IsSelfReciprocal ∧
      IsUnimodalFin (fun i : Fin 3 ↦ (1 + X + X ^ 2 : ℤ[X]).coeff i.val) ∧
      ¬ IsGammaPositiveAt 2 (1 + X + X ^ 2 : ℤ[X]) := by
  let η : ℕ → ℤ := fun j ↦ if j = 0 then 1 else if j = 1 then -1 else 0
  have heq : (1 + X + X ^ 2 : ℤ[X]) = gammaExpand 2 η := by
    dsimp only [η]
    rw [gammaExpand_two_int 1 (-1)]
    norm_num
  have hpal : IsPalindromicAt 2 (1 + X + X ^ 2 : ℤ[X]) :=
    heq ▸ isPalindromicAt_gammaExpand 2 η
  have hc2 : (1 + X + X ^ 2 : ℤ[X]).coeff 2 ≠ 0 := by
    rw [heq, coeff_self_gammaExpand]
    decide
  have huni : IsUnimodalFin (fun i : Fin 3 ↦ (1 + X + X ^ 2 : ℤ[X]).coeff i.val) := by
    have hconst : (fun i : Fin 3 ↦ (1 + X + X ^ 2 : ℤ[X]).coeff i.val) = fun _ ↦ (1 : ℤ) := by
      ext ⟨k, hk⟩
      rcases k with _ | _ | _ | k
      · rw [heq, coeff_zero_gammaExpand]; rfl
      · rw [heq, coeff_gammaExpand_of_le_half (by decide : 1 ≤ 2 / 2)]
        decide
      · rw [heq, coeff_self_gammaExpand]; rfl
      · omega
    rw [hconst]
    exact IsUnimodalFin.const 2 (1 : ℤ)
  have hnot_gp : ¬ IsGammaPositiveAt 2 (1 + X + X ^ 2 : ℤ[X]) := by
    intro hgp
    obtain ⟨γ, hγ, hp_eq⟩ := isGammaPositiveAt_iff.mp hgp
    have h1 : γ 1 = η 1 :=
      eq_of_gammaExpand_eq (hp_eq.symm.trans heq) 1 (by decide)
    have hnn : 0 ≤ γ 1 := hγ 1 (by decide)
    dsimp only [η] at h1
    omega
  exact ⟨hpal, IsPalindromicAt.isSelfReciprocal_of_coeff_ne_zero hpal hc2, huni, hnot_gp⟩

/-- Separation witness between palindromic nonnegativity and unimodality: the valley quadratic
`1 + X ^ 2 : ℤ[X]` is palindromic at formal degree $2$ with all nonnegative coefficients, yet its
coefficient tuple on `Fin 3` is not unimodal and it is not $\gamma$-positive at degree $2$. -/
theorem isPalindromicAt_nonneg_not_isUnimodalFin :
    IsPalindromicAt 2 (1 + X ^ 2 : ℤ[X]) ∧
      (∀ i : ℕ, 0 ≤ (1 + X ^ 2 : ℤ[X]).coeff i) ∧
      ¬ IsUnimodalFin (fun i : Fin 3 ↦ (1 + X ^ 2 : ℤ[X]).coeff i.val) ∧
      ¬ IsGammaPositiveAt 2 (1 + X ^ 2 : ℤ[X]) := by
  have hnot_uni : ¬ IsUnimodalFin (fun i : Fin 3 ↦ (1 + X ^ 2 : ℤ[X]).coeff i.val) := fun hu ↦
    not_isLefschetzAt_two_one_add_X_sq
      (isLefschetzAt_iff.mpr ⟨isPalindromicAt_two_one_add_X_sq, coeff_nonneg_one_add_X_sq, hu⟩)
  exact ⟨isPalindromicAt_two_one_add_X_sq, coeff_nonneg_one_add_X_sq, hnot_uni,
    fun hgp ↦ hnot_uni hgp.isUnimodalFin_coeff⟩

end SeparationWitnesses

end Polynomial
