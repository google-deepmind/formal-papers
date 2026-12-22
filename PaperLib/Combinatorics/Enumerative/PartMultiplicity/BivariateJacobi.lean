module

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Bivariate Laurent–Jacobi and Chebyshev Identities for Part-Multiplicity Series

This module proves the bivariate Laurent--Jacobi generating identities and Chebyshev polynomial
expansions for MacMahon's formal part-multiplicity series `PaperLib.Nat.Partition.partMultSeries`
($A_k(X)$) and `PaperLib.Nat.Partition.oddPartMultSeries` ($C_k(X)$).

## Main declarations

- `PaperLib.Nat.Partition.macMahonChebyshev`, `PaperLib.Nat.Partition.macMahonChebyshev_def`,
  `PaperLib.Nat.Partition.macMahonChebyshev_zero`,
  `PaperLib.Nat.Partition.macMahonChebyshev_one`,
  `PaperLib.Nat.Partition.macMahonChebyshev_add_two`,
  `PaperLib.Nat.Partition.macMahonChebyshev_two`,
  `PaperLib.Nat.Partition.macMahonChebyshev_two_ne_zero`: Chebyshev-type polynomial sequence
  $P_n(W) \in \mathbb{Z}[W]$ satisfying $P_0 = 1$, $P_1 = W - 3$, and
  $P_{n + 2} = (W - 2) P_{n + 1} - P_n$.
- `PaperLib.Nat.Partition.mul_aeval_macMahonChebyshev`,
  `PaperLib.Nat.Partition.aeval_T_add_T_neg_sq_injective`:
  Laurent evaluation identity $(z + z^{-1}) P_n((z + z^{-1})^2) = z^{2n + 1} + z^{-(2n + 1)}$ and
  injectivity of $W \mapsto (z + z^{-1})^2$ from `Polynomial ℤ` into `LaurentPolynomial ℤ`.
- `PaperLib.Nat.Partition.coeff_triangular_bivariate_jacobi`,
  `PaperLib.Nat.Partition.triangular_bivariate_jacobi`,
  `PaperLib.Nat.Partition.coeff_macMahonChebyshev_series`,
  `PaperLib.Nat.Partition.coeff_macMahonChebyshev_series_jacobiCubeSeries`,
  `PaperLib.Nat.Partition.macMahonChebyshev_tsum_eq`,
  `PaperLib.Nat.Partition.macMahonChebyshev_tsum_eq_jacobiCubeSeries`:
  triangular bivariate Laurent--Jacobi identity and MacMahon--Chebyshev generating identity
  $\sum_{n \ge 0} P_n(W) X^{n(n + 1)/2} = (X; X)_{\infty}^3 \sum_{k \ge 0} W^k A_k(X)$.
- `PaperLib.Nat.Partition.overpartitionSeries_mul_expand_two_pentagonal_mul_odd`,
  `PaperLib.Nat.Partition.coeff_square_bivariate_jacobi`,
  `PaperLib.Nat.Partition.square_bivariate_jacobi`,
  `PaperLib.Nat.Partition.coeff_overpartitionSeries_mul_square_theta`,
  `PaperLib.Nat.Partition.overpartitionSeries_mul_square_theta_eq_tsum_oddPartMultSeries`,
  `PaperLib.Nat.Partition.coeff_one_overpartitionSeries_mul_square_theta`:
  square bivariate Laurent--Jacobi identity, overpartition bivariate identity
  $\overline{P}(X) \sum_{r \in \mathbb{Z}} z^{2 r} X^{r^2} =
  \sum_{k \ge 0} C_k(X) (z + z^{-1})^{2 k}$, and concrete non-vacuity witness.

## References

* Ken Ono, Ajit Singh, *Remarks on MacMahon's q-series*, arXiv:2402.08783 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Nat (Partition)
open Nat.Partition
open PowerSeries (X C coeff constantCoeff expand rescale pentagonalSeries jacobiCubeSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace PaperLib.Nat.Partition

/-! ### Section 1: Chebyshev Polynomials and Laurent Injectivity -/

section ChebyshevAndLaurent

/-- Chebyshev-type polynomial sequence $P_n(W) \in \mathbb{Z}[W]$ appearing in the bivariate
Jacobi expansion of `PaperLib.Nat.Partition.partMultSeries`: $P_0(W) = 1$, $P_1(W) = W - 3$, and
$P_{n + 2}(W) = (W - 2) P_{n + 1}(W) - P_n(W)$. -/
noncomputable def macMahonChebyshev : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X - 3
  | n + 2 => (Polynomial.X - 2) * macMahonChebyshev (n + 1) - macMahonChebyshev n

/-- Definitional unfolding of `PaperLib.Nat.Partition.macMahonChebyshev`. -/
theorem macMahonChebyshev_def (n : ℕ) :
    macMahonChebyshev n =
      match n with
      | 0 => 1
      | 1 => Polynomial.X - 3
      | m + 2 => (Polynomial.X - 2) * macMahonChebyshev (m + 1) - macMahonChebyshev m := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem macMahonChebyshev_zero : macMahonChebyshev 0 = 1 := by rfl

@[simp, grind =]
theorem macMahonChebyshev_one : macMahonChebyshev 1 = Polynomial.X - 3 := by rfl

@[simp, grind =]
theorem macMahonChebyshev_add_two (n : ℕ) :
    macMahonChebyshev (n + 2) =
      (Polynomial.X - 2) * macMahonChebyshev (n + 1) - macMahonChebyshev n := by
  rfl

/-- Explicit expansion $P_2(W) = W^2 - 5 W + 5$ in `Polynomial ℤ`. -/
theorem macMahonChebyshev_two :
    macMahonChebyshev 2 = Polynomial.X ^ 2 - 5 * Polynomial.X + 5 := by
  rw [macMahonChebyshev_add_two, macMahonChebyshev_one, macMahonChebyshev_zero]
  ring

/-- Non-vanishing witness for `macMahonChebyshev` at `n = 2`. -/
theorem macMahonChebyshev_two_ne_zero : macMahonChebyshev 2 ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  rw [macMahonChebyshev_two] at hev
  simp at hev

private lemma laurent_T_add_T_neg_sq :
    ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2) =
      LaurentPolynomial.T 2 + 2 + LaurentPolynomial.T (-2) := by
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; rfl
  have h2 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h3 : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) =
      LaurentPolynomial.T (-2) := by rw [← LaurentPolynomial.T_add]; rfl
  calc (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2
      = LaurentPolynomial.T 1 * LaurentPolynomial.T 1 +
          2 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) +
          LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) := by ring
    _ = LaurentPolynomial.T 2 + 2 + LaurentPolynomial.T (-2) := by rw [h1, h2, h3]; ring

/-- Laurent-polynomial Chebyshev evaluation identity:
$(z + z^{-1})\, P_n\bigl((z + z^{-1})^2\bigr) = z^{2n + 1} + z^{-(2n + 1)}$ in
`LaurentPolynomial ℤ`. -/
theorem mul_aeval_macMahonChebyshev (n : ℕ) :
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) *
        Polynomial.aeval ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
          LaurentPolynomial ℤ) ^ 2) (macMahonChebyshev n) =
      LaurentPolynomial.T (2 * (n : ℤ) + 1) + LaurentPolynomial.T (-(2 * (n : ℤ) + 1)) := by
  let z1 : LaurentPolynomial ℤ := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
  let ev : Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ := Polynomial.aeval (z1 ^ 2)
  suffices h :
      (z1 * ev (macMahonChebyshev n) =
          LaurentPolynomial.T (2 * (n : ℤ) + 1) + LaurentPolynomial.T (-(2 * (n : ℤ) + 1))) ∧
        (z1 * ev (macMahonChebyshev (n + 1)) =
          LaurentPolynomial.T (2 * ((n + 1 : ℕ) : ℤ) + 1) +
            LaurentPolynomial.T (-(2 * ((n + 1 : ℕ) : ℤ) + 1))) from h.1
  induction n with
  | zero =>
    refine ⟨by simp [z1, ev], ?_⟩
    change z1 * ev (macMahonChebyshev 1) =
      LaurentPolynomial.T (2 * ((0 + 1 : ℕ) : ℤ) + 1) +
        LaurentPolynomial.T (-(2 * ((0 + 1 : ℕ) : ℤ) + 1))
    simp only [macMahonChebyshev_one, map_sub, Polynomial.aeval_X, map_ofNat, ev]
    have hw : z1 ^ 2 - 3 = LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2) := by
      dsimp only [z1]; rw [laurent_T_add_T_neg_sq]; ring
    rw [hw]
    dsimp only [z1]
    calc (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) *
          (LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2))
        = LaurentPolynomial.T 1 * LaurentPolynomial.T 2 - LaurentPolynomial.T 1 +
            LaurentPolynomial.T 1 * LaurentPolynomial.T (-2) +
            LaurentPolynomial.T (-1) * LaurentPolynomial.T 2 - LaurentPolynomial.T (-1) +
            LaurentPolynomial.T (-1) * LaurentPolynomial.T (-2) := by ring
      _ = LaurentPolynomial.T (2 * ((0 + 1 : ℕ) : ℤ) + 1) +
            LaurentPolynomial.T (-(2 * ((0 + 1 : ℕ) : ℤ) + 1)) := by
            simp only [← LaurentPolynomial.T_add]
            norm_num
            ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [macMahonChebyshev_add_two, map_sub, map_mul, map_sub, Polynomial.aeval_X, map_ofNat]
    have hw : z1 ^ 2 - 2 = LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) := by
      dsimp only [z1]; rw [laurent_T_add_T_neg_sq]; ring
    calc z1 * ((z1 ^ 2 - 2) * ev (macMahonChebyshev (n + 1)) - ev (macMahonChebyshev n))
        = (z1 ^ 2 - 2) * (z1 * ev (macMahonChebyshev (n + 1))) - z1 * ev (macMahonChebyshev n) :=
          by ring
      _ = (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) *
            (LaurentPolynomial.T (2 * ((n + 1 : ℕ) : ℤ) + 1) +
              LaurentPolynomial.T (-(2 * ((n + 1 : ℕ) : ℤ) + 1))) -
            (LaurentPolynomial.T (2 * (n : ℤ) + 1) + LaurentPolynomial.T (-(2 * (n : ℤ) + 1))) := by
            rw [hw, ih.1, ih.2]
      _ = _ := by
            rw [add_mul, mul_add, mul_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
              ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
            have e1 : (2 : ℤ) + (2 * ((n + 1 : ℕ) : ℤ) + 1) = 2 * ((n + 2 : ℕ) : ℤ) + 1 := by
              push_cast; ring
            have e2 : (2 : ℤ) + -(2 * ((n + 1 : ℕ) : ℤ) + 1) = -(2 * (n : ℤ) + 1) := by
              push_cast; ring
            have e3 : (-2 : ℤ) + (2 * ((n + 1 : ℕ) : ℤ) + 1) = 2 * (n : ℤ) + 1 := by
              push_cast; ring
            have e4 : (-2 : ℤ) + -(2 * ((n + 1 : ℕ) : ℤ) + 1) = -(2 * ((n + 2 : ℕ) : ℤ) + 1) :=
              by push_cast; ring
            rw [e1, e2, e3, e4]
            ring

private lemma coeff_laurent_add (p q : LaurentPolynomial ℤ) (r : ℤ) :
    (p + q).coeff r = p.coeff r + q.coeff r := by
  simp

private lemma coeff_T_mul (f : LaurentPolynomial ℤ) (s r : ℤ) :
    (LaurentPolynomial.T s * f).coeff r = f.coeff (r - s) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, coeff_laurent_add, coeff_laurent_add, hp, hq]
  | C_mul_T m a =>
    have hmul : LaurentPolynomial.T s * (LaurentPolynomial.C a * LaurentPolynomial.T m) =
        LaurentPolynomial.C a * LaurentPolynomial.T (s + m) := by
      rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, add_comm m s]
    rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (s + m) a : ℤ →₀ ℤ) r = (Finsupp.single m a : ℤ →₀ ℤ) (r - s)
    simp only [Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

private lemma mul_T_add_T_neg_eq_zero {f : LaurentPolynomial ℤ}
    (h : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * f = 0) : f = 0 := by
  by_contra hf
  have hf_coeff : f.coeff ≠ 0 := fun hc ↦ hf (LaurentPolynomial.ext fun n ↦ by simp [hc])
  have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_coeff
  let M : ℤ := f.coeff.support.max' hne
  have hstep := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff (M + 1)) h
  rw [add_mul, coeff_laurent_add, coeff_T_mul, coeff_T_mul,
    show M + 1 - 1 = M by omega, show M + 1 - (-1) = M + 2 by omega] at hstep
  change f.coeff M + f.coeff (M + 2) = 0 at hstep
  have hM2 : f.coeff (M + 2) = 0 := by
    by_contra h2
    have hle := Finset.le_max' f.coeff.support (M + 2) (Finsupp.mem_support_iff.mpr h2)
    omega
  rw [hM2, add_zero] at hstep
  exact (Finsupp.mem_support_iff.mp (Finset.max'_mem f.coeff.support hne)) hstep

private lemma T_add_T_neg_mul_cancel {f g : LaurentPolynomial ℤ}
    (h : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * f =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * g) : f = g :=
  sub_eq_zero.mp <| mul_T_add_T_neg_eq_zero <| by rw [mul_sub, h, sub_self]

private lemma coeff_T_add_T_neg_pow (m : ℕ) :
    ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ m).coeff (m : ℤ) =
        1 ∧
      ∀ r : ℤ, (m : ℤ) < r →
        ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
          LaurentPolynomial ℤ) ^ m).coeff r = 0 := by
  set z1 : LaurentPolynomial ℤ := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
      ↓reduceIte, true_and]
    intro r hr
    simp [hr.ne']
  | succ m ih =>
    have hexp : ∀ r : ℤ, (z1 ^ (m + 1)).coeff r =
        (z1 ^ m).coeff (r - 1) + (z1 ^ m).coeff (r + 1) := fun r ↦ by
      rw [_root_.pow_succ']
      dsimp only [z1]
      rw [add_mul, coeff_laurent_add, coeff_T_mul, coeff_T_mul]
      congr 2
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hexp, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, ih.1,
        ih.2 _ (by omega : (m : ℤ) < ((m + 1 : ℕ) : ℤ) + 1), add_zero]
    · rw [hexp, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]

/-- The evaluation homomorphism $W \mapsto (z + z^{-1})^2$ from `Polynomial ℤ` into
`LaurentPolynomial ℤ` is injective. -/
theorem aeval_T_add_T_neg_sq_injective :
    Function.Injective
      (Polynomial.aeval ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
        LaurentPolynomial ℤ) ^ 2) : Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ) := by
  let z1 : LaurentPolynomial ℤ := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
  let ψ : Polynomial ℤ →+* LaurentPolynomial ℤ :=
    (Polynomial.aeval (z1 ^ 2) : Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ).toRingHom
  change Function.Injective ψ
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_contra hp0
  let d := p.natDegree
  have hsum : ψ p = ∑ k ∈ Finset.range (d + 1),
      LaurentPolynomial.C (p.coeff k) * z1 ^ (2 * k) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, LaurentPolynomial.algebraMap_apply,
      map_pow, Polynomial.aeval_X, ← pow_mul]
  have hc := congrArg (fun f : LaurentPolynomial ℤ ↦ f.coeff (2 * (d : ℤ))) (hsum.symm.trans hp)
  have hC_mul : ∀ (c : ℤ) (f : LaurentPolynomial ℤ) (r : ℤ),
      (LaurentPolynomial.C c * f).coeff r = c * f.coeff r := fun c f r ↦ by
    rw [← LaurentPolynomial.smul_eq_C_mul]; rfl
  have hcsum : (∑ k ∈ Finset.range (d + 1), LaurentPolynomial.C (p.coeff k) * z1 ^ (2 * k)).coeff
      (2 * (d : ℤ)) = p.coeff d := by
    have hlin : ∀ s : Finset ℕ,
        (∑ k ∈ s, LaurentPolynomial.C (p.coeff k) * z1 ^ (2 * k)).coeff (2 * (d : ℤ)) =
          ∑ k ∈ s, p.coeff k * (z1 ^ (2 * k)).coeff (2 * (d : ℤ)) := fun s ↦
      Finset.induction_on s (by simp) fun a s ha ih ↦ by
        rw [Finset.sum_insert ha, coeff_laurent_add, hC_mul, ih, Finset.sum_insert ha]
    rw [hlin, Finset.sum_eq_single d]
    · have hd := (coeff_T_add_T_neg_pow (2 * d)).1
      push_cast at hd
      rw [hd, mul_one]
    · intro k hk hkd
      rw [Finset.mem_range] at hk
      have hlt : ((2 * k : ℕ) : ℤ) < 2 * (d : ℤ) := by push_cast; omega
      rw [(coeff_T_add_T_neg_pow (2 * k)).2 _ hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  rw [hcsum] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc

end ChebyshevAndLaurent

/-! ### Section 2: Bivariate Laurent–Jacobi and Overpartition Identities -/

section BivariateJacobi

private lemma eq_ringInverse_of_mul_eq_one' {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private lemma map_ringInverse_one_sub_X_pow {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.map f (Ring.inverse (1 - (X : A⟦X⟧) ^ s)) = Ring.inverse (1 - (X : B⟦X⟧) ^ s) := by
  refine (eq_ringInverse_of_mul_eq_one' ?_).symm
  have h1 : PowerSeries.map f (Ring.inverse (1 - (X : A⟦X⟧) ^ s) * (1 - X ^ s)) = 1 := by
    rw [Ring.inverse_mul_cancel _ (isUnit_one_sub_X_pow A hs), map_one]
  simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X] using h1

private lemma laurent_factor_X_pow {s : ℕ} (hs : 1 ≤ s) :
    (1 + C (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) * X ^ s) *
        (1 + C (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) * X ^ s) =
      (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ s) ^ 2 *
        (1 + C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
          LaurentPolynomial ℤ) ^ 2) *
          (X ^ s * Ring.inverse (1 - X ^ s) ^ 2)) := by
  have hu : (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ s) * Ring.inverse (1 - X ^ s) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_X_pow _ hs)
  have hTmul : (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-2) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hLHS :
      (1 + C (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) * X ^ s) *
          (1 + C (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) * X ^ s) =
        (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ s) ^ 2 +
          C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2) *
            X ^ s := by
    rw [laurent_T_add_T_neg_sq]
    calc (1 + C (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) * X ^ s) *
          (1 + C (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) * X ^ s)
        = 1 + (C (LaurentPolynomial.T 2) + C (LaurentPolynomial.T (-2))) * X ^ s +
            (C (LaurentPolynomial.T 2) * C (LaurentPolynomial.T (-2))) * (X ^ s) ^ 2 := by ring
      _ = (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ s) ^ 2 +
            C (LaurentPolynomial.T 2 + 2 + LaurentPolynomial.T (-2)) * X ^ s := by
            rw [← map_mul, hTmul, map_one, map_add, map_add, map_ofNat]; ring
  have hRHS :
      (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ s) ^ 2 *
          (1 + C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2) *
            (X ^ s * Ring.inverse (1 - X ^ s) ^ 2)) =
        (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ s) ^ 2 +
          C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2) *
            X ^ s := by
    calc (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ s) ^ 2 *
          (1 + C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2) *
            (X ^ s * Ring.inverse (1 - X ^ s) ^ 2))
        = (1 - X ^ s) ^ 2 +
            C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2) *
              X ^ s * ((1 - X ^ s) * Ring.inverse (1 - X ^ s)) ^ 2 := by ring
      _ = _ := by rw [hu, one_pow, mul_one]
  exact hLHS.trans hRHS.symm

private lemma two_mul_nat_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma succ_nat_tri (m : ℕ) :
    (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
  refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_
  rw [Nat.mul_add 2, two_mul_nat_tri (m + 1), two_mul_nat_tri m]
  ring

private lemma tri_add_succ_tri_eq_sq (m : ℕ) :
    m * (m + 1) / 2 + (m + 1) * (m + 1 + 1) / 2 = (m + 1) ^ 2 := by
  refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_
  rw [Nat.mul_add 2, two_mul_nat_tri m, two_mul_nat_tri (m + 1)]
  ring

private lemma self_le_nat_tri (m : ℕ) : m ≤ m * (m + 1) / 2 := by
  rcases m with _ | k
  · simp
  · rw [succ_nat_tri]
    omega

private lemma lt_nat_tri_of_lt {n k : ℕ} (h : n < k) : n < k * (k + 1) / 2 :=
  lt_of_lt_of_le h (self_le_nat_tri k)

private lemma natAbs_int_tri_ofNat (m : ℕ) :
    Int.natAbs ((m : ℤ) * ((m : ℤ) + 1) / 2) = m * (m + 1) / 2 := by
  have h : (m : ℤ) * ((m : ℤ) + 1) = 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast (two_mul_nat_tri m).symm
  rw [h, Int.mul_ediv_cancel_left _ (by omega), Int.natAbs_natCast]

private lemma natAbs_int_tri_negSucc (m : ℕ) :
    Int.natAbs (Int.negSucc m * (Int.negSucc m + 1) / 2) = m * (m + 1) / 2 := by
  have h : Int.negSucc m * (Int.negSucc m + 1) = 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) := by
    have h2 : (m * (m + 1) : ℤ) = 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast (two_mul_nat_tri m).symm
    rw [Int.negSucc_eq]
    linarith
  rw [h, Int.mul_ediv_cancel_left _ (by omega), Int.natAbs_natCast]

private lemma jacobiTerm_laurent_tri (r : ℤ) :
    QAnalogue.jacobiTerm
        (C (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) * X)
        (C (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ)) r =
      C (LaurentPolynomial.T (2 * r)) *
        (X : (LaurentPolynomial ℤ)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2) := by
  cases r with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, natAbs_int_tri_ofNat, mul_pow,
      mul_right_comm, ← map_pow, ← map_pow, ← map_mul, LaurentPolynomial.T_pow,
      LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    congr 3
    rcases m with _ | k
    · simp
    · have hsub_nat : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      simp only [Nat.cast_add, Nat.cast_one, hsub_nat]
      have hz : (k + 1) * (k + 1 + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
        rw [Nat.mul_comm (k + 1) k]
        exact succ_nat_tri k
      rw [hz]
      push_cast
      ring
  | negSucc m =>
    rw [QAnalogue.jacobiTerm_negSucc, natAbs_int_tri_negSucc, mul_pow, mul_right_comm, ← map_pow,
      ← map_pow, ← map_mul, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
      ← LaurentPolynomial.T_add]
    congr 3
    rw [Int.negSucc_eq, succ_nat_tri m]
    push_cast
    ring

private lemma dvd_unit_mul_qPochhammer_mul_qBinom_sub_one {R : Type*} [CommRing R] (q : R)
    {M N j : ℕ} (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j)) *
      (QAnalogue.qPochhammer q q N * QAnalogue.qBinom q (2 * N) j - 1) := by
  have dvd_sub_one : ∀ (a : R) (d : ℕ), a ∣ QAnalogue.qPochhammer a q d - 1 := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [QAnalogue.qPochhammer_succ_right,
        show QAnalogue.qPochhammer a q d * (1 - a * q ^ d) - 1 =
          (QAnalogue.qPochhammer a q d - 1) - a * (QAnalogue.qPochhammer a q d * q ^ d) by ring]
      exact _root_.dvd_sub ih (dvd_mul_right a _)
  have dvd_self : ∀ {m : ℕ}, M ≤ m →
      q ^ (M + 1) ∣ QAnalogue.qPochhammer q q m - QAnalogue.qPochhammer q q M := fun {m} hMm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
    rw [QAnalogue.qPochhammer_add, ← _root_.mul_sub_one, ← _root_.pow_succ']
    exact dvd_mul_of_dvd_right (dvd_sub_one (q ^ (M + 1)) d) _
  have hmul : (QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j)) *
        (QAnalogue.qPochhammer q q N * QAnalogue.qBinom q (2 * N) j - 1) =
      QAnalogue.qPochhammer q q N * QAnalogue.qPochhammer q q (2 * N) -
        QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1
    rw [← QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := QAnalogue.qPochhammer q q M
  rw [show QAnalogue.qPochhammer q q N * QAnalogue.qPochhammer q q (2 * N) -
      QAnalogue.qPochhammer q q j * QAnalogue.qPochhammer q q (2 * N - j) =
      (QAnalogue.qPochhammer q q N - P) * QAnalogue.qPochhammer q q (2 * N) +
        P * (QAnalogue.qPochhammer q q (2 * N) - P) -
      (QAnalogue.qPochhammer q q j - P) * QAnalogue.qPochhammer q q (2 * N - j) -
      P * (QAnalogue.qPochhammer q q (2 * N - j) - P) by ring]
  exact _root_.dvd_sub (_root_.dvd_sub (dvd_add
    (dvd_mul_of_dvd_left (dvd_self hMN) _)
    (dvd_mul_of_dvd_right (dvd_self (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_self hMj) _))
    (dvd_mul_of_dvd_right (dvd_self hMj') _)

private lemma X_pow_succ_dvd_pentagonalSeries_sub_prod {R : Type*} [CommRing R] (n m : ℕ)
    (hnm : n ≤ m) :
    (X : R⟦X⟧) ^ (n + 1) ∣ pentagonalSeries R - ∏ i ∈ Finset.range m, (1 - X ^ (i + 1)) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, sub_eq_zero, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R,
    (PowerSeries.hasProd_one_sub_pow_succ (R := R) (PowerSeries.constantCoeff_X (R := R))).tprod_eq,
    PowerSeries.coeff_mk]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k ≤ m)) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))

private lemma map_pentagonalSeries {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) :
    PowerSeries.map g (pentagonalSeries A) = pentagonalSeries B := by
  refine PowerSeries.ext fun n ↦ ?_
  have hA := PowerSeries.X_pow_dvd_iff.mp
    (X_pow_succ_dvd_pentagonalSeries_sub_prod (R := A) n n le_rfl) n (Nat.lt_succ_self n)
  have hB := PowerSeries.X_pow_dvd_iff.mp
    (X_pow_succ_dvd_pentagonalSeries_sub_prod (R := B) n n le_rfl) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hA hB
  rw [PowerSeries.coeff_map, hA, hB, ← PowerSeries.coeff_map, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma map_rescale_neg_one {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (f : A⟦X⟧) :
    PowerSeries.map g (rescale (-1) f) = rescale (-1) (PowerSeries.map g f) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [PowerSeries.coeff_rescale]

private lemma mapRingHom_laurent_T {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (r : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ g (LaurentPolynomial.T r) = LaurentPolynomial.T r := by
  rw [← one_mul (LaurentPolynomial.T r : LaurentPolynomial A),
    ← map_one LaurentPolynomial.C, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.mapRingHom_single, map_one, LaurentPolynomial.single_eq_C_mul_T,
    map_one, one_mul]

private lemma X_pow_succ_dvd_triangular_jacobi_prod_sub_sum (n : ℕ) :
    let L := LaurentPolynomial ℤ
    (X : L⟦X⟧) ^ (n + 1) ∣
      C (1 + LaurentPolynomial.T (-2) : L) *
          ((∏ i ∈ Finset.range (2 * n + 3), (1 - (X : L⟦X⟧) ^ (i + 1))) *
            (∏ m ∈ Finset.range (2 * n + 3), (1 + C (LaurentPolynomial.T 2 : L) * X ^ (m + 1))) *
            (∏ m ∈ Finset.range (2 * n + 2),
              (1 + C (LaurentPolynomial.T (-2) : L) * X ^ (m + 1)))) -
        ∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) n,
          QAnalogue.jacobiTerm
            (C (LaurentPolynomial.T 2 : L) * X) (C (LaurentPolynomial.T (-2) : L)) r := by
  intro L
  set a : L⟦X⟧ := C (LaurentPolynomial.T 2 : L) * X
  set b : L⟦X⟧ := C (LaurentPolynomial.T (-2) : L)
  set N : ℕ := 2 * n + 3
  have hab : a * b = (X : L⟦X⟧) := by
    have hT : (LaurentPolynomial.T 2 : L) * LaurentPolynomial.T (-2) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    dsimp only [a, b]
    rw [mul_right_comm, ← map_mul, hT, map_one, one_mul]
  have hprod_eq :
      QAnalogue.qPochhammer (X : L⟦X⟧) X N *
          (∏ i ∈ Finset.range N, (1 + a * X ^ i) * (1 + b * X ^ i)) =
        ∑ r ∈ Finset.Icc (-(N : ℤ)) N,
          (QAnalogue.qPochhammer (X : L⟦X⟧) X N * QAnalogue.qBinom X (2 * N) (N + r).toNat) *
            QAnalogue.jacobiTerm a b r := by
    have h := QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc a b N
    rw [hab] at h
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hdvd_jac : ∀ r : ℤ, r ∉ Finset.Icc (-(n + 1 : ℤ)) n →
      (X : L⟦X⟧) ^ (n + 1) ∣ QAnalogue.jacobiTerm a b r := fun r hr ↦ by
    rw [jacobiTerm_laurent_tri]
    refine dvd_mul_of_dvd_right (pow_dvd_pow (X : L⟦X⟧) ?_) _
    cases r with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, Finset.mem_Icc] at hr
      rw [Int.ofNat_eq_natCast, natAbs_int_tri_ofNat]
      exact (by omega : n + 1 ≤ m).trans (self_le_nat_tri m)
    | negSucc m =>
      rw [Finset.mem_Icc] at hr
      rw [natAbs_int_tri_negSucc]
      exact (by omega : n + 1 ≤ m).trans (self_le_nat_tri m)
  have hd1 : (X : L⟦X⟧) ^ (n + 1) ∣
      (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
          (QAnalogue.qPochhammer (X : L⟦X⟧) X N * QAnalogue.qBinom X (2 * N) (N + r).toNat) *
            QAnalogue.jacobiTerm a b r) -
        ∑ r ∈ Finset.Icc (-(N : ℤ)) N, QAnalogue.jacobiTerm a b r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun r _ ↦ ?_
    rw [← sub_one_mul]
    by_cases hrn : r ∈ Finset.Icc (-(n + 1 : ℤ)) n
    · set j : ℕ := (N + r).toNat
      have hr' := Finset.mem_Icc.mp hrn
      have hdX := dvd_unit_mul_qPochhammer_mul_qBinom_sub_one (X : L⟦X⟧)
        (by dsimp [N]; omega : n ≤ N) (by dsimp [j, N]; omega : n ≤ j)
        (by dsimp [j, N]; omega : n ≤ 2 * N - j) (by dsimp [j, N]; omega : j ≤ 2 * N)
      have hcc : ∀ m : ℕ, constantCoeff (QAnalogue.qPochhammer (X : L⟦X⟧) X m) = 1 := fun m ↦ by
        rw [QAnalogue.qPochhammer_def, map_prod]
        exact Finset.prod_eq_one fun i _ ↦ by simp
      obtain ⟨u, hu⟩ : IsUnit
          (QAnalogue.qPochhammer (X : L⟦X⟧) X j *
            QAnalogue.qPochhammer (X : L⟦X⟧) X (2 * N - j)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hu] at hdX
      have hdiff : (X : L⟦X⟧) ^ (n + 1) ∣
          QAnalogue.qPochhammer (X : L⟦X⟧) X N * QAnalogue.qBinom X (2 * N) j - 1 := by
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          dvd_mul_of_dvd_right hdX (u⁻¹ : (L⟦X⟧)ˣ).val
      exact dvd_mul_of_dvd_left hdiff _
    · exact dvd_mul_of_dvd_right (hdvd_jac r hrn) _
  have hsub : Finset.Icc (-(n + 1 : ℤ)) n ⊆ Finset.Icc (-(N : ℤ)) N :=
    Finset.Icc_subset_Icc (by dsimp [N]; omega) (by dsimp [N]; omega)
  have hd2 : (X : L⟦X⟧) ^ (n + 1) ∣
      (∑ r ∈ Finset.Icc (-(N : ℤ)) N, QAnalogue.jacobiTerm a b r) -
        ∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) n, QAnalogue.jacobiTerm a b r := by
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    exact Finset.dvd_sum fun r hr ↦ hdvd_jac r (Finset.mem_sdiff.mp hr).2
  have hLHS_rew :
      QAnalogue.qPochhammer (X : L⟦X⟧) X N *
          (∏ i ∈ Finset.range N, (1 + a * X ^ i) * (1 + b * X ^ i)) =
        C (1 + LaurentPolynomial.T (-2) : L) *
          ((∏ i ∈ Finset.range N, (1 - (X : L⟦X⟧) ^ (i + 1))) *
            (∏ m ∈ Finset.range N, (1 + C (LaurentPolynomial.T 2 : L) * X ^ (m + 1))) *
            (∏ m ∈ Finset.range (2 * n + 2),
              (1 + C (LaurentPolynomial.T (-2) : L) * X ^ (m + 1)))) := by
    rw [Finset.prod_mul_distrib, QAnalogue.qPochhammer_def]
    have hp0 : (∏ k ∈ Finset.range N, (1 - (X : L⟦X⟧) * X ^ k)) =
        ∏ i ∈ Finset.range N, (1 - (X : L⟦X⟧) ^ (i + 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ, mul_comm]
    have hp1 : (∏ i ∈ Finset.range N, (1 + a * X ^ i)) =
        ∏ m ∈ Finset.range N, (1 + C (LaurentPolynomial.T 2 : L) * X ^ (m + 1)) :=
      Finset.prod_congr rfl fun m _ ↦ by dsimp [a]; rw [mul_assoc, pow_succ, mul_comm (X ^ m)]
    have hp2 : (∏ i ∈ Finset.range N, (1 + b * X ^ i)) =
        C (1 + LaurentPolynomial.T (-2) : L) *
          ∏ m ∈ Finset.range (2 * n + 2), (1 + C (LaurentPolynomial.T (-2) : L) * X ^ (m + 1)) := by
      rw [← Finset.mul_prod_erase (Finset.range N) _
        (Finset.mem_range.mpr (by dsimp [N]; omega : 0 < N)), pow_zero, mul_one,
        show 1 + b = C (1 + LaurentPolynomial.T (-2) : L) by dsimp [b]; rw [map_add, map_one],
        Finset.erase_eq, show Finset.range N \ {0} = Finset.Ico 1 N by ext x; simp; omega]
      congr 1
      refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; dsimp [N] at hi; omega
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; dsimp [N]; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; omega
      · intro m _; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; dsimp [b]; rw [Nat.sub_add_cancel hi.1]
    rw [hp0, hp1, hp2]; ring
  rw [← hLHS_rew, hprod_eq]
  simpa only [sub_add_sub_cancel] using dvd_add hd1 hd2

/-- Topology-free coefficient form of the **triangular bivariate Laurent--Jacobi identity**:
in every degree `n`, $(1 + z^{-2}) (X; X)_{\infty}^3 \sum_{k = 0}^n A_k(X) (z + z^{-1})^{2 k}$
agrees with $\sum_{r = -(n + 1)}^n z^{2 r} X^{r(r + 1) / 2}$ in `(LaurentPolynomial ℤ)⟦X⟧`. -/
theorem coeff_triangular_bivariate_jacobi (n : ℕ) :
    coeff n
        (C (1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) *
          pentagonalSeries (LaurentPolynomial ℤ) ^ 3 *
          ∑ k ∈ Finset.range (n + 1),
            C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
              LaurentPolynomial ℤ) ^ (2 * k)) *
              partMultSeries (LaurentPolynomial ℤ) k) =
      coeff n
        (∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) n,
          C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
            (X : (LaurentPolynomial ℤ)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2)) := by
  set L := LaurentPolynomial ℤ
  have hdvd_rhs := X_pow_succ_dvd_triangular_jacobi_prod_sub_sum n
  have hdvd_cut : ∀ (c : L) (M : ℕ), n + 1 ≤ M →
      (X : L⟦X⟧) ^ (n + 1) ∣
        (∏ m ∈ Finset.range M, (1 + C c * X ^ (m + 1))) -
          ∏ m ∈ Finset.range (n + 1), (1 + C c * X ^ (m + 1)) := fun c M hM ↦ by
    rw [PowerSeries.X_pow_dvd_iff]; intro j hj; rw [map_sub, sub_eq_zero]
    refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono hM) fun m hm ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm; rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (X : L⟦X⟧) (by omega : j + 1 ≤ m + 1)) _
  have hdvd_p : ∀ M : ℕ, n + 1 ≤ M →
      (X : L⟦X⟧) ^ (n + 1) ∣
        (∏ m ∈ Finset.range M, (1 - (X : L⟦X⟧) ^ (m + 1))) - pentagonalSeries L := fun M hM ↦ by
    have hp := X_pow_succ_dvd_pentagonalSeries_sub_prod (R := L) n M (Nat.le_of_succ_le hM)
    exact dvd_neg.mp (by simpa only [neg_sub] using hp)
  set P := pentagonalSeries L
  set Q0 := ∏ i ∈ Finset.range (2 * n + 3), (1 - (X : L⟦X⟧) ^ (i + 1))
  set Q1 := ∏ m ∈ Finset.range (2 * n + 3), (1 + C (LaurentPolynomial.T 2 : L) * X ^ (m + 1))
  set Q2 := ∏ m ∈ Finset.range (2 * n + 2), (1 + C (LaurentPolynomial.T (-2) : L) * X ^ (m + 1))
  set R0 := ∏ m ∈ Finset.range (n + 1), (1 - (X : L⟦X⟧) ^ (m + 1))
  set R1 := ∏ m ∈ Finset.range (n + 1), (1 + C (LaurentPolynomial.T 2 : L) * X ^ (m + 1))
  set R2 := ∏ m ∈ Finset.range (n + 1), (1 + C (LaurentPolynomial.T (-2) : L) * X ^ (m + 1))
  let u : ℕ → ℤ⟦X⟧ := fun m ↦ (X : ℤ⟦X⟧) ^ (m + 1) * Ring.inverse (1 - X ^ (m + 1)) ^ 2
  set w : L := (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ 2
  set U := ∏ m ∈ Finset.range (n + 1), (1 + C w * PowerSeries.map (Int.castRingHom L) (u m))
  have hR1R2 : R1 * R2 = R0 ^ 2 * U := by
    dsimp only [R1, R2, R0, U]
    rw [← Finset.prod_mul_distrib, sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [laurent_factor_X_pow (Nat.succ_pos m), sq]
    congr 2
    have hmap_u : PowerSeries.map (Int.castRingHom L) (u m) =
        (X : L⟦X⟧) ^ (m + 1) * Ring.inverse (1 - X ^ (m + 1)) ^ 2 := by
      dsimp only [u]
      rw [map_mul, map_pow, PowerSeries.map_X, map_pow,
        map_ringInverse_one_sub_X_pow (Int.castRingHom L) (Nat.succ_pos m)]
    change C w * ((X : L⟦X⟧) ^ (m + 1) * Ring.inverse (1 - X ^ (m + 1)) ^ 2) =
      C w * PowerSeries.map (Int.castRingHom L) (u m)
    rw [hmap_u]
  have hdvd_lhs : (X : L⟦X⟧) ^ (n + 1) ∣ Q0 * Q1 * Q2 - P ^ 3 * U := by
    have hQ0 : (X : L⟦X⟧) ^ (n + 1) ∣ Q0 - R0 := by
      have h1 : (X : L⟦X⟧) ^ (n + 1) ∣ Q0 - P := hdvd_p (2 * n + 3) (by omega)
      have h2 : (X : L⟦X⟧) ^ (n + 1) ∣ R0 - P := hdvd_p (n + 1) le_rfl
      simpa only [sub_sub_sub_cancel_right] using _root_.dvd_sub h1 h2
    have hQ1 : (X : L⟦X⟧) ^ (n + 1) ∣ Q1 - R1 := hdvd_cut _ (2 * n + 3) (by omega)
    have hQ2 : (X : L⟦X⟧) ^ (n + 1) ∣ Q2 - R2 := hdvd_cut _ (2 * n + 2) (by omega)
    have hR0P : (X : L⟦X⟧) ^ (n + 1) ∣ R0 ^ 3 - P ^ 3 := by
      have h2 : (X : L⟦X⟧) ^ (n + 1) ∣ R0 - P := hdvd_p (n + 1) le_rfl
      rw [show R0 ^ 3 - P ^ 3 = (R0 - P) * (R0 ^ 2 + R0 * P + P ^ 2) by ring]
      exact dvd_mul_of_dvd_left h2 _
    have h1 : (X : L⟦X⟧) ^ (n + 1) ∣ Q0 * Q1 * Q2 - R0 * (R1 * R2) := by
      rw [show Q0 * Q1 * Q2 - R0 * (R1 * R2) =
        (Q0 - R0) * (Q1 * Q2) + R0 * ((Q1 - R1) * Q2 + R1 * (Q2 - R2)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hQ0 _)
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hQ1 _) (dvd_mul_of_dvd_right hQ2 _)) _)
    rw [hR1R2, show R0 * (R0 ^ 2 * U) = R0 ^ 3 * U by ring] at h1
    have h2 : (X : L⟦X⟧) ^ (n + 1) ∣ R0 ^ 3 * U - P ^ 3 * U := by
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hR0P U
    simpa only [sub_add_sub_cancel] using dvd_add h1 h2
  have hU_sum : (X : L⟦X⟧) ^ (n + 1) ∣
      U - ∑ k ∈ Finset.range (n + 1), C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^
        (2 * k)) * partMultSeries L k := by
    rw [PowerSeries.X_pow_dvd_iff]; intro j hj; rw [map_sub, sub_eq_zero]
    have hN : ∀ m ≥ n + 1, (X : ℤ⟦X⟧) ^ (j + 1) ∣ u m := fun m hm ↦
      (pow_dvd_pow (X : ℤ⟦X⟧) (by omega : j + 1 ≤ m + 1)).trans (dvd_mul_right _ _)
    rw [PaperLib.PowerSeries.coeff_prod_one_add_C_mul_map_eq_sum (Int.castRingHom L) w hN,
      Finset.sum_range_succ, map_sum]
    have hlast : w ^ (n + 1) *
        (Int.castRingHom L) (coeff j (PaperLib.PowerSeries.elemSymmSeries u (n + 1))) = 0 := by
      rw [elemSymmSeries_partMultSeries ℤ (n + 1),
        coeff_partMultSeries_eq_zero_of_lt_tri ℤ (lt_nat_tri_of_lt hj), map_zero, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [elemSymmSeries_partMultSeries ℤ k, PowerSeries.coeff_C_mul, ← pow_mul,
      ← PowerSeries.coeff_map, map_partMultSeries]
  have hdvd_tot : (X : L⟦X⟧) ^ (n + 1) ∣
      C (1 + LaurentPolynomial.T (-2) : L) * P ^ 3 *
          (∑ k ∈ Finset.range (n + 1),
            C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * k)) *
              partMultSeries L k) -
        ∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) n,
          QAnalogue.jacobiTerm
            (C (LaurentPolynomial.T 2 : L) * X) (C (LaurentPolynomial.T (-2) : L)) r := by
    have hmul1 : (X : L⟦X⟧) ^ (n + 1) ∣
        C (1 + LaurentPolynomial.T (-2) : L) * (P ^ 3 * U - Q0 * Q1 * Q2) :=
      dvd_mul_of_dvd_right (by simpa only [neg_sub] using hdvd_lhs.neg_right) _
    have hmul2 : (X : L⟦X⟧) ^ (n + 1) ∣
        C (1 + LaurentPolynomial.T (-2) : L) * P ^ 3 *
          (∑ k ∈ Finset.range (n + 1),
            C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * k)) *
              partMultSeries L k - U) :=
      dvd_mul_of_dvd_right (by simpa only [neg_sub] using hU_sum.neg_right) _
    have hsum := dvd_add hmul2 (dvd_add hmul1 hdvd_rhs)
    convert hsum using 1
    ring
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd_tot n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ jacobiTerm_laurent_tri r

private lemma coeff_mul_mk_sum_range {S : Type*} [Semiring S] (F : S⟦X⟧) (g : ℕ → S⟦X⟧)
    (hg : ∀ m k : ℕ, m < k → coeff m (g k) = 0) (d : ℕ) :
    coeff d (F * PowerSeries.mk fun m ↦ coeff m (∑ k ∈ Finset.range (m + 1), g k)) =
      coeff d (F * ∑ k ∈ Finset.range (d + 1), g k) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [PowerSeries.coeff_mk, map_sum, map_sum]
  congr 1
  exact Finset.sum_subset (Finset.range_mono (by omega : p.2 + 1 ≤ d + 1)) fun k _ hk ↦
    hg p.2 k (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hk)))

private lemma hasSum_partMultSeries_weighted {S : Type*} [CommRing S] [TopologicalSpace S]
    (c : ℕ → S) :
    HasSum (fun k : ℕ ↦ C (c k) * partMultSeries S k)
      (PowerSeries.mk fun n ↦
        coeff n (∑ k ∈ Finset.range (n + 1), C (c k) * partMultSeries S k)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [PowerSeries.coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [PowerSeries.coeff_C_mul, coeff_partMultSeries_eq_zero_of_lt_tri S (lt_nat_tri_of_lt hk),
    mul_zero]

private lemma hasSum_oddPartMultSeries_weighted {S : Type*} [CommRing S] [TopologicalSpace S]
    (c : ℕ → S) :
    HasSum (fun k : ℕ ↦ C (c k) * oddPartMultSeries S k)
      (PowerSeries.mk fun n ↦
        coeff n (∑ k ∈ Finset.range (n + 1), C (c k) * oddPartMultSeries S k)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [PowerSeries.coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hlt : n < k ^ 2 := by nlinarith
  rw [PowerSeries.coeff_C_mul, coeff_oddPartMultSeries_eq_zero_of_lt_sq S hlt, mul_zero]

private lemma hasSum_laurent_tri {R : Type*} [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] :
    HasSum
      (fun r : ℤ ↦ C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
        (X : (LaurentPolynomial R)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2))
      (PowerSeries.mk fun n ↦ coeff n
        (∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) n,
          C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
            (X : (LaurentPolynomial R)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2))) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [PowerSeries.coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  have hgt : n < Int.natAbs (r * (r + 1) / 2) := by
    cases r with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, Finset.mem_Icc] at hr
      rw [Int.ofNat_eq_natCast, natAbs_int_tri_ofNat]
      exact lt_nat_tri_of_lt (by omega)
    | negSucc m =>
      rw [Finset.mem_Icc] at hr
      rw [natAbs_int_tri_negSucc]
      exact lt_nat_tri_of_lt (by omega)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega,
    mul_zero]

/-- **Triangular bivariate Laurent--Jacobi identity** in `(LaurentPolynomial R)⟦X⟧` over any
commutative ring `R` whose Laurent polynomial ring carries a Hausdorff topology:
$(1 + z^{-2}) (X; X)_{\infty}^3 \sum_{k = 0}^{\infty} A_k(X) (z + z^{-1})^{2 k} =
\sum_{r \in \mathbb{Z}} z^{2 r} X^{r(r + 1) / 2}$. -/
theorem triangular_bivariate_jacobi (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    C (1 + LaurentPolynomial.T (-2) : LaurentPolynomial R) *
        pentagonalSeries (LaurentPolynomial R) ^ 3 *
        (∑' k : ℕ,
          C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
            LaurentPolynomial R) ^ (2 * k)) *
            partMultSeries (LaurentPolynomial R) k) =
      ∑' r : ℤ, C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
        (X : (LaurentPolynomial R)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2) := by
  let ψ : LaurentPolynomial ℤ →+* LaurentPolynomial R :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R)
  rw [(hasSum_partMultSeries_weighted (S := LaurentPolynomial R)
      (fun k ↦ (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
        LaurentPolynomial R) ^ (2 * k))).tsum_eq,
    (hasSum_laurent_tri (R := R)).tsum_eq]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_mul_mk_sum_range _ _ fun m k hmk ↦ by
    rw [PowerSeries.coeff_C_mul,
      coeff_partMultSeries_eq_zero_of_lt_tri (LaurentPolynomial R) (lt_nat_tri_of_lt hmk),
      mul_zero]]
  have hZ := congrArg ψ (coeff_triangular_bivariate_jacobi n)
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map] at hZ
  convert hZ using 2
  · simp [ψ, map_pentagonalSeries, mapRingHom_laurent_T]
  · simp [ψ, mapRingHom_laurent_T]

/-- Topology-free coefficient form of the **Chebyshev generating identity** in `(Polynomial ℤ)⟦X⟧`:
in every degree `d`, $\sum_{n = 0}^d P_n(W) X^{n(n + 1) / 2}$ agrees with
$(X; X)_{\infty}^3 \sum_{k = 0}^d W^k A_k(X)$. -/
theorem coeff_macMahonChebyshev_series (d : ℕ) :
    coeff d
        (∑ n ∈ Finset.range (d + 1),
          C (macMahonChebyshev n) * (X : (Polynomial ℤ)⟦X⟧) ^ (n * (n + 1) / 2)) =
      coeff d
        (pentagonalSeries (Polynomial ℤ) ^ 3 *
          ∑ k ∈ Finset.range (d + 1),
            C ((Polynomial.X : Polynomial ℤ) ^ k) * partMultSeries (Polynomial ℤ) k) := by
  let z1 : LaurentPolynomial ℤ := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
  let ψ : Polynomial ℤ →+* LaurentPolynomial ℤ :=
    (Polynomial.aeval (z1 ^ 2) : Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ).toRingHom
  apply aeval_T_add_T_neg_sq_injective
  apply T_add_T_neg_mul_cancel
  change z1 * ψ (coeff d _) = z1 * ψ (coeff d _)
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, ← PowerSeries.coeff_C_mul,
    ← PowerSeries.coeff_C_mul]
  have hL :
      C z1 * PowerSeries.map ψ
          (∑ m ∈ Finset.range (d + 1),
            C (macMahonChebyshev m) * (X : (Polynomial ℤ)⟦X⟧) ^ (m * (m + 1) / 2)) =
        C (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) *
          ∑ r ∈ Finset.Icc (-(d + 1 : ℤ)) d,
            C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
              (X : (LaurentPolynomial ℤ)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2) := by
    have hdisj : Disjoint (Finset.Icc (0 : ℤ) d) (Finset.Icc (-(d + 1 : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_Icc] at hr1 hr2; omega
    have hunion : Finset.Icc (-(d + 1 : ℤ)) d =
        Finset.Icc (0 : ℤ) d ∪ Finset.Icc (-(d + 1 : ℤ)) (-1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj, mul_add]
    have hs1 : C (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) *
        (∑ r ∈ Finset.Icc (0 : ℤ) d,
          C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
            (X : (LaurentPolynomial ℤ)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2)) =
        ∑ m ∈ Finset.range (d + 1),
          C (LaurentPolynomial.T (2 * (m : ℤ) + 1) : LaurentPolynomial ℤ) *
            (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (m * (m + 1) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' Int.toNat (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro m _; exact Int.toNat_natCast m
      · intro r hr
        rw [Finset.mem_Icc] at hr
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
        rw [Int.toNat_natCast, natAbs_int_tri_ofNat, ← mul_assoc, ← map_mul,
          ← LaurentPolynomial.T_add, add_comm (1 : ℤ)]
    have hs2 : C (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) *
        (∑ r ∈ Finset.Icc (-(d + 1 : ℤ)) (-1),
          C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
            (X : (LaurentPolynomial ℤ)⟦X⟧) ^ Int.natAbs (r * (r + 1) / 2)) =
        ∑ m ∈ Finset.range (d + 1),
          C (LaurentPolynomial.T (-(2 * (m : ℤ) + 1)) : LaurentPolynomial ℤ) *
            (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (m * (m + 1) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun r : ℤ ↦ (-r - 1).toNat) Int.negSucc ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro m _; rw [Int.negSucc_eq]; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        set m := (-r - 1).toNat
        have hr_eq : r = Int.negSucc m := by dsimp [m]; omega
        rw [hr_eq, natAbs_int_tri_negSucc, ← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
        congr 2
    rw [hs1, hs2, ← Finset.sum_add_distrib, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X, ← mul_assoc, ← map_mul,
      ← add_mul, ← map_add]
    congr 2
    exact mul_aeval_macMahonChebyshev m
  have hR :
      C z1 * PowerSeries.map ψ
          (pentagonalSeries (Polynomial ℤ) ^ 3 *
            ∑ k ∈ Finset.range (d + 1),
              C ((Polynomial.X : Polynomial ℤ) ^ k) * partMultSeries (Polynomial ℤ) k) =
        C (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) *
          (C (1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) *
            pentagonalSeries (LaurentPolynomial ℤ) ^ 3 *
            ∑ k ∈ Finset.range (d + 1),
              C (z1 ^ (2 * k)) * partMultSeries (LaurentPolynomial ℤ) k) := by
    have hz1 : z1 = LaurentPolynomial.T 1 * (1 + LaurentPolynomial.T (-2)) := by
      dsimp only [z1]
      rw [mul_add, mul_one, ← LaurentPolynomial.T_add]
      norm_num
    rw [map_mul, map_pow, map_pentagonalSeries, map_sum]
    have hmapS :
        (∑ k ∈ Finset.range (d + 1),
            PowerSeries.map ψ
              (C ((Polynomial.X : Polynomial ℤ) ^ k) * partMultSeries (Polynomial ℤ) k)) =
          ∑ k ∈ Finset.range (d + 1),
            C (z1 ^ (2 * k)) * partMultSeries (LaurentPolynomial ℤ) k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, PowerSeries.map_C, map_partMultSeries]
      congr 2
      simp [ψ, ← pow_mul]
    rw [hmapS, hz1, map_mul]
    ring
  rw [hL, hR, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_triangular_bivariate_jacobi d]

/-- Topology-free coefficient form of the **Chebyshev generating identity** written with
`PowerSeries.jacobiCubeSeries`: in every degree `d`,
$\sum_{n = 0}^d P_n(W) X^{n(n + 1) / 2}$ agrees with
`jacobiCubeSeries (Polynomial ℤ)` multiplied by $\sum_{k = 0}^d W^k A_k(X)$. -/
theorem coeff_macMahonChebyshev_series_jacobiCubeSeries (d : ℕ) :
    coeff d
        (∑ n ∈ Finset.range (d + 1),
          C (macMahonChebyshev n) * (X : (Polynomial ℤ)⟦X⟧) ^ (n * (n + 1) / 2)) =
      coeff d
        (jacobiCubeSeries (Polynomial ℤ) *
          ∑ k ∈ Finset.range (d + 1),
            C ((Polynomial.X : Polynomial ℤ) ^ k) * partMultSeries (Polynomial ℤ) k) := by
  rw [coeff_macMahonChebyshev_series, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- **Chebyshev generating identity** in `(Polynomial R)⟦X⟧` over any commutative ring `R` whose
polynomial ring carries a Hausdorff topology:
$\sum_{n = 0}^{\infty} P_n(W) X^{n(n + 1) / 2} =
(X; X)_{\infty}^3 \sum_{k = 0}^{\infty} W^k A_k(X)$. -/
theorem macMahonChebyshev_tsum_eq {R : Type*} [CommRing R]
    [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)] :
    (∑' n : ℕ,
        C (Polynomial.map (Int.castRingHom R) (macMahonChebyshev n)) *
          (X : (Polynomial R)⟦X⟧) ^ (n * (n + 1) / 2)) =
      pentagonalSeries (Polynomial R) ^ 3 *
        ∑' k : ℕ, C ((Polynomial.X : Polynomial R) ^ k) * partMultSeries (Polynomial R) k := by
  let ψ : Polynomial ℤ →+* Polynomial R := Polynomial.mapRingHom (Int.castRingHom R)
  have hLHS : HasSum
      (fun n : ℕ ↦
        C (Polynomial.map (Int.castRingHom R) (macMahonChebyshev n)) *
          (X : (Polynomial R)⟦X⟧) ^ (n * (n + 1) / 2))
      (PowerSeries.mk fun d ↦ coeff d
        (∑ n ∈ Finset.range (d + 1),
          C (Polynomial.map (Int.castRingHom R) (macMahonChebyshev n)) *
            (X : (Polynomial R)⟦X⟧) ^ (n * (n + 1) / 2))) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    rw [PowerSeries.coeff_mk, map_sum]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hlt := lt_nat_tri_of_lt hn
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega,
      mul_zero]
  rw [hLHS.tsum_eq, (hasSum_partMultSeries_weighted (S := Polynomial R)
      (fun k ↦ (Polynomial.X : Polynomial R) ^ k)).tsum_eq]
  refine PowerSeries.ext fun d ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_mul_mk_sum_range _ _ fun m k hmk ↦ by
    rw [PowerSeries.coeff_C_mul,
      coeff_partMultSeries_eq_zero_of_lt_tri (Polynomial R) (lt_nat_tri_of_lt hmk), mul_zero]]
  have hZ := congrArg ψ (coeff_macMahonChebyshev_series d)
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map] at hZ
  convert hZ using 2
  · simp [ψ]
  · simp [ψ, map_pentagonalSeries]

/-- **Chebyshev generating identity** written with `PowerSeries.jacobiCubeSeries` in
`(Polynomial R)⟦X⟧` over any commutative ring `R` whose polynomial ring carries a Hausdorff
topology. -/
theorem macMahonChebyshev_tsum_eq_jacobiCubeSeries {R : Type*} [CommRing R]
    [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)] :
    (∑' n : ℕ,
        C (Polynomial.map (Int.castRingHom R) (macMahonChebyshev n)) *
          (X : (Polynomial R)⟦X⟧) ^ (n * (n + 1) / 2)) =
      jacobiCubeSeries (Polynomial R) *
        ∑' k : ℕ, C ((Polynomial.X : Polynomial R) ^ k) * partMultSeries (Polynomial R) k := by
  rw [macMahonChebyshev_tsum_eq, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- Denominator-free reciprocity
`overpartitionSeries R * (expand 2 (pentagonalSeries R) * rescale (-1) (oddDistinctsSeries R) ^ 2)`
equals `1` over any commutative ring `R`. -/
theorem overpartitionSeries_mul_expand_two_pentagonal_mul_odd (R : Type*) [CommRing R] :
    overpartitionSeries R *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale (-1) (oddDistinctsSeries R) ^ 2) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hpent : rescale (-1 : R) (oddDistinctsSeries R) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) = pentagonalSeries R := by
    have h := congrArg (rescale (-1 : R)) (oddDistinctsSeries_mul_expand_two_pentagonalSeries R)
    rwa [map_mul, PowerSeries.rescale_expand, neg_one_sq, PowerSeries.rescale_one,
      RingHom.id_apply, PowerSeries.rescale_rescale, neg_one_mul, neg_neg, PowerSeries.rescale_one,
      RingHom.id_apply] at h
  have hodds : oddsSeries R * rescale (-1) (oddDistinctsSeries R) = 1 := by
    rw [← (hasProd_one_sub_X_pow_odd R).tprod_eq]
    exact oddsSeries_mul_tprod_one_sub_odd R
  calc overpartitionSeries R *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) * rescale (-1) (oddDistinctsSeries R) ^ 2)
      = (overpartitionSeries R *
          (rescale (-1) (oddDistinctsSeries R) * expand 2 (NeZero.ne 2) (pentagonalSeries R))) *
          rescale (-1) (oddDistinctsSeries R) := by ring
    _ = (overpartitionSeries R * pentagonalSeries R) * rescale (-1) (oddDistinctsSeries R) := by
          rw [hpent]
    _ = distinctsSeries R * rescale (-1) (oddDistinctsSeries R) := by
          rw [overpartitionSeries_mul_pentagonalSeries]
    _ = oddsSeries R * rescale (-1) (oddDistinctsSeries R) := by
          rw [oddsSeries_eq_distinctsSeries]
    _ = 1 := hodds

private lemma jacobiTerm_laurent_sq (r : ℤ) :
    QAnalogue.jacobiTerm
        (C (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) * X)
        (C (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) * X) r =
      C (LaurentPolynomial.T (2 * r)) *
        (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (r.natAbs ^ 2) := by
  cases r with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, mul_pow, mul_pow,
      mul_mul_mul_comm, ← map_pow, ← map_pow, ← map_mul, LaurentPolynomial.T_pow,
      LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add, ← pow_add]
    congr 1
    · congr 2
      rcases m with _ | k
      · simp
      · have hsub_nat : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        simp only [Nat.cast_add, Nat.cast_one, hsub_nat]
        have hz : (k + 1) * (k + 1 + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
          rw [Nat.mul_comm (k + 1) k]; exact succ_nat_tri k
        rw [hz]; push_cast; ring
    · congr 1
      rcases m with _ | k
      · simp
      · rw [Nat.add_sub_cancel k 1, add_comm, Nat.mul_comm (k + 1) k]
        exact tri_add_succ_tri_eq_sq k
  | negSucc m =>
    rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, mul_pow, mul_pow,
      mul_mul_mul_comm, ← map_pow, ← map_pow, ← map_mul, LaurentPolynomial.T_pow,
      LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add, ← pow_add]
    congr 1
    · congr 2
      rw [Int.negSucc_eq, succ_nat_tri m]; push_cast; ring
    · congr 1
      exact tri_add_succ_tri_eq_sq m

/-- Topology-free coefficient form of the **square bivariate Laurent--Jacobi identity** in
`(LaurentPolynomial ℤ)⟦X⟧`: in every degree `d`,
$(X^2; X^2)_{\infty} (X; X^2)_{\infty}^2 \sum_{k = 0}^d C_k(X) (z + z^{-1})^{2 k}$ agrees with
$\sum_{|r| \le d} z^{2 r} X^{r^2}$. -/
theorem coeff_square_bivariate_jacobi (d : ℕ) :
    coeff d
        (expand 2 (NeZero.ne 2) (pentagonalSeries (LaurentPolynomial ℤ)) *
          rescale (-1) (oddDistinctsSeries (LaurentPolynomial ℤ)) ^ 2 *
          ∑ k ∈ Finset.range (d + 1),
            C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
              LaurentPolynomial ℤ) ^ (2 * k)) *
              oddPartMultSeries (LaurentPolynomial ℤ) k) =
      coeff d
        (∑ r ∈ Finset.Icc (-d : ℤ) d,
          C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
            (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (r.natAbs ^ 2)) := by
  set L := LaurentPolynomial ℤ
  let _ : TopologicalSpace L := ⊥
  have _ : DiscreteTopology L := ⟨rfl⟩
  set a : L⟦X⟧ := C (LaurentPolynomial.T 2 : L) * X
  set b : L⟦X⟧ := C (LaurentPolynomial.T (-2) : L) * X
  have ha : constantCoeff a = 0 := by simp [a]
  have hb : constantCoeff b = 0 := by simp [b]
  have hab : a * b = (X : L⟦X⟧) ^ 2 := by
    have hT : (LaurentPolynomial.T 2 : L) * LaurentPolynomial.T (-2) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    dsimp only [a, b]
    rw [mul_mul_mul_comm, ← map_mul, hT, map_one, one_mul, sq]
  have hjtp := PowerSeries.jacobi_triple_product ha hb
  rw [hab] at hjtp
  have hexp : (∏' m : ℕ, (1 - ((X : L⟦X⟧) ^ 2) ^ (m + 1))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries L) := by
    have hp := (PowerSeries.hasProd_expand_comp
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow L) 2 (NeZero.ne 2)).tprod_eq
    simpa only [map_sub, map_one, map_pow, PowerSeries.expand_X] using hp
  let u : ℕ → ℤ⟦X⟧ := fun m ↦ (X : ℤ⟦X⟧) ^ (2 * m + 1) * Ring.inverse (1 - X ^ (2 * m + 1)) ^ 2
  have hu : ∀ j : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : ℤ⟦X⟧) ^ (j + 1) ∣ u m := fun j ↦
    ⟨j, fun m hm ↦ (pow_dvd_pow (X : ℤ⟦X⟧) (by omega : j + 1 ≤ 2 * m + 1)).trans
      (dvd_mul_right _ _)⟩
  set w : L := (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ 2
  have hp12 :
      (∏' m : ℕ, (1 + a * ((X : L⟦X⟧) ^ 2) ^ m)) *
          (∏' m : ℕ, (1 + b * ((X : L⟦X⟧) ^ 2) ^ m)) =
        rescale (-1) (oddDistinctsSeries L) ^ 2 *
          ∑' k : ℕ, C (w ^ k) * PowerSeries.map (Int.castRingHom L)
            (PaperLib.PowerSeries.elemSymmSeries u k) := by
    have hm1 := PowerSeries.hasProd_one_add_mul_pow a (by simp : constantCoeff ((X : L⟦X⟧) ^ 2) = 0)
    have hm2 := PowerSeries.hasProd_one_add_mul_pow b (by simp : constantCoeff ((X : L⟦X⟧) ^ 2) = 0)
    have hodd_sq := (hasProd_one_sub_X_pow_odd L).mul (hasProd_one_sub_X_pow_odd L)
    rw [← sq] at hodd_sq
    have helem := PaperLib.PowerSeries.hasProd_one_add_C_mul_map (Int.castRingHom L) w hu
    rw [hm1.tprod_eq, hm2.tprod_eq, ← (hm1.mul hm2).tprod_eq]
    refine ((hodd_sq.mul helem).congr_fun fun m ↦ ?_).tprod_eq
    have hexp_m : (X : L⟦X⟧) * (X ^ 2) ^ m = X ^ (2 * m + 1) := by
      rw [← pow_mul, pow_succ, mul_comm]
    have hmap_u : PowerSeries.map (Int.castRingHom L) (u m) =
        (X : L⟦X⟧) ^ (2 * m + 1) * Ring.inverse (1 - X ^ (2 * m + 1)) ^ 2 := by
      dsimp only [u]
      rw [map_mul, map_pow, PowerSeries.map_X, map_pow,
        map_ringInverse_one_sub_X_pow (Int.castRingHom L) (by omega)]
    change (1 + a * (X ^ 2) ^ m) * (1 + b * (X ^ 2) ^ m) =
      (1 - (X : L⟦X⟧) ^ (2 * m + 1)) * (1 - X ^ (2 * m + 1)) *
        (1 + C w * PowerSeries.map (Int.castRingHom L) (u m))
    rw [hmap_u, ← sq, ← laurent_factor_X_pow (by omega : 1 ≤ 2 * m + 1)]
    dsimp only [a, b]
    rw [mul_assoc, mul_assoc, hexp_m]
  rw [mul_assoc, hp12, hexp, ← mul_assoc] at hjtp
  have htsum_eq :
      (∑' k : ℕ, C (w ^ k) * PowerSeries.map (Int.castRingHom L)
        (PaperLib.PowerSeries.elemSymmSeries u k)) =
      ∑' k : ℕ, C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * k)) *
        oddPartMultSeries L k := by
    refine tsum_congr fun k ↦ ?_
    rw [elemSymmSeries_oddPartMultSeries ℤ k, map_oddPartMultSeries, ← pow_mul]
  rw [htsum_eq, (hasSum_oddPartMultSeries_weighted _).tsum_eq] at hjtp
  have hc := congrArg (coeff d) hjtp
  rw [PowerSeries.coeff_tsum_jacobiTerm ha hb d] at hc
  have hrhs : coeff d (∑ r ∈ Finset.Icc (-d : ℤ) d, QAnalogue.jacobiTerm a b r) =
      coeff d (∑ r ∈ Finset.Icc (-d : ℤ) d,
        C (LaurentPolynomial.T (2 * r) : L) * (X : L⟦X⟧) ^ (r.natAbs ^ 2)) := by
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ jacobiTerm_laurent_sq r
  rw [hrhs] at hc
  rw [← hc]
  exact (coeff_mul_mk_sum_range _ _ (fun m k hmk ↦ by
    have hlt : m < k ^ 2 := by nlinarith
    rw [PowerSeries.coeff_C_mul, coeff_oddPartMultSeries_eq_zero_of_lt_sq L hlt, mul_zero]) d).symm

private lemma hasSum_laurent_sq {R : Type*} [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] :
    HasSum
      (fun r : ℤ ↦ C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
        (X : (LaurentPolynomial R)⟦X⟧) ^ (r.natAbs ^ 2))
      (PowerSeries.mk fun n ↦ coeff n
        (∑ r ∈ Finset.Icc (-n : ℤ) n,
          C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
            (X : (LaurentPolynomial R)⟦X⟧) ^ (r.natAbs ^ 2))) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [PowerSeries.coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  have hgt : n < r.natAbs := by rw [Finset.mem_Icc] at hr; omega
  have hgt_sq : n < r.natAbs ^ 2 := by nlinarith
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega,
    mul_zero]

/-- **Square bivariate Laurent--Jacobi identity** in `(LaurentPolynomial R)⟦X⟧` over any
commutative ring `R` whose Laurent polynomial ring carries a Hausdorff topology:
$(X^2; X^2)_{\infty} (X; X^2)_{\infty}^2 \sum_{k = 0}^{\infty} C_k(X) (z + z^{-1})^{2 k} =
\sum_{r \in \mathbb{Z}} z^{2 r} X^{r^2}$. -/
theorem square_bivariate_jacobi (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    expand 2 (NeZero.ne 2) (pentagonalSeries (LaurentPolynomial R)) *
        (∏' m : ℕ, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (2 * m + 1))) ^ 2 *
        (∑' k : ℕ,
          C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
            LaurentPolynomial R) ^ (2 * k)) *
            oddPartMultSeries (LaurentPolynomial R) k) =
      ∑' r : ℤ, C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
        (X : (LaurentPolynomial R)⟦X⟧) ^ (r.natAbs ^ 2) := by
  let ψ : LaurentPolynomial ℤ →+* LaurentPolynomial R :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R)
  rw [(hasProd_one_sub_X_pow_odd (LaurentPolynomial R)).tprod_eq,
    (hasSum_oddPartMultSeries_weighted (S := LaurentPolynomial R)
      (fun k ↦ (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
        LaurentPolynomial R) ^ (2 * k))).tsum_eq,
    (hasSum_laurent_sq (R := R)).tsum_eq]
  refine PowerSeries.ext fun d ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_mul_mk_sum_range _ _ fun m k hmk ↦ by
    have hlt : m < k ^ 2 := by nlinarith
    rw [PowerSeries.coeff_C_mul,
      coeff_oddPartMultSeries_eq_zero_of_lt_sq (LaurentPolynomial R) hlt, mul_zero]]
  have hZ := congrArg ψ (coeff_square_bivariate_jacobi d)
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map] at hZ
  convert hZ using 2
  · simp [ψ, map_pentagonalSeries, map_rescale_neg_one, mapRingHom_laurent_T]
  · simp [ψ, mapRingHom_laurent_T]

/-- **Overpartition bivariate generating identity** in `(LaurentPolynomial R)⟦X⟧` over any
commutative ring `R` whose Laurent polynomial ring carries a Hausdorff topology:
$\overline{P}(X) \sum_{r \in \mathbb{Z}} z^{2 r} X^{r^2} =
\sum_{k = 0}^{\infty} C_k(X) (z + z^{-1})^{2 k}$. -/
theorem overpartitionSeries_mul_square_theta_eq_tsum_oddPartMultSeries (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    overpartitionSeries (LaurentPolynomial R) *
        (∑' r : ℤ, C (LaurentPolynomial.T (2 * r) : LaurentPolynomial R) *
          (X : (LaurentPolynomial R)⟦X⟧) ^ (r.natAbs ^ 2)) =
      ∑' k : ℕ,
        C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
          LaurentPolynomial R) ^ (2 * k)) *
          oddPartMultSeries (LaurentPolynomial R) k := by
  rw [← square_bivariate_jacobi R, (hasProd_one_sub_X_pow_odd (LaurentPolynomial R)).tprod_eq,
    ← mul_assoc, overpartitionSeries_mul_expand_two_pentagonal_mul_odd, one_mul]

/-- Topology-free coefficient form of the **overpartition bivariate generating identity** in
`(LaurentPolynomial ℤ)⟦X⟧`: in every degree `d`,
$\overline{P}(X) \sum_{|r| \le d} z^{2 r} X^{r^2}$ agrees with
$\sum_{k = 0}^d C_k(X) (z + z^{-1})^{2 k}$. -/
theorem coeff_overpartitionSeries_mul_square_theta (d : ℕ) :
    coeff d
        (overpartitionSeries (LaurentPolynomial ℤ) *
          ∑ r ∈ Finset.Icc (-d : ℤ) d,
            C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
              (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (r.natAbs ^ 2)) =
      coeff d
        (∑ k ∈ Finset.range (d + 1),
          C ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
            LaurentPolynomial ℤ) ^ (2 * k)) *
            oddPartMultSeries (LaurentPolynomial ℤ) k) := by
  set L := LaurentPolynomial ℤ
  let _ : TopologicalSpace L := ⊥
  have _ : DiscreteTopology L := ⟨rfl⟩
  have h := congrArg (coeff d) (overpartitionSeries_mul_square_theta_eq_tsum_oddPartMultSeries ℤ)
  rw [(hasSum_laurent_sq (R := ℤ)).tsum_eq,
    (hasSum_oddPartMultSeries_weighted (S := L)
      (fun k ↦ (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : L) ^ (2 * k))).tsum_eq,
    PowerSeries.coeff_mk] at h
  rw [← h, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [PowerSeries.coeff_mk, map_sum, map_sum]
  congr 1
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun r _ hr ↦ ?_).symm
  have hgt : p.2 < r.natAbs := by rw [Finset.mem_Icc] at hr; omega
  have hgt_sq : p.2 < r.natAbs ^ 2 := by nlinarith
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun heq ↦ by omega,
    mul_zero]

/-- Concrete degree-`1` witness for the overpartition bivariate identity: the $X^1$-coefficient of
$\overline{P}(X) \sum_{|r| \le 1} z^{2 r} X^{r^2}$ in `LaurentPolynomial ℤ` equals
$(z + z^{-1})^2 = z^2 + 2 + z^{-2} \ne 0$. -/
theorem coeff_one_overpartitionSeries_mul_square_theta :
    coeff 1
        (overpartitionSeries (LaurentPolynomial ℤ) *
          ∑ r ∈ Finset.Icc (-1 : ℤ) 1,
            C (LaurentPolynomial.T (2 * r) : LaurentPolynomial ℤ) *
              (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (r.natAbs ^ 2)) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ 2 ∧
      ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have h1 := coeff_overpartitionSeries_mul_square_theta 1
    push_cast at h1
    have hc1 : coeff 1 (oddPartMultSeries (LaurentPolynomial ℤ) 1) = 1 :=
      coeff_oddPartMultSeries_sq (LaurentPolynomial ℤ) 1
    rw [h1, Finset.sum_range_succ, Finset.sum_range_one,
      map_add, oddPartMultSeries_zero, mul_one, pow_zero, map_one,
      show coeff 1 (1 : (LaurentPolynomial ℤ)⟦X⟧) = 0 from by simp, zero_add, mul_one,
      PowerSeries.coeff_C_mul, hc1, mul_one]
  · intro h0
    have hc := (coeff_T_add_T_neg_pow 2).1
    rw [h0] at hc
    simp at hc

end BivariateJacobi

end PaperLib.Nat.Partition
