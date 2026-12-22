module

public import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Polynomial Weil Bounds, Generalized Progression Fourier Bounds, and Prime-Power Sums

This module develops three foundational bounds for polynomial exponential sums:

1. **Deligne--Weil univariate polynomial exponential sum bound over finite fields**: specializing
   `ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le` to $K = F(X)$ over a finite field $F$
   of characteristic $p$ gives $\bigl\|\sum_{x \in F} \psi(P(x))\bigr\| \le (\deg P - 1)\sqrt{|F|}$
   for nontrivial $\psi : F \to \mathbb{C}^\times$ and $1 \le \deg P$ with $p \nmid \deg P$.
2. **Generalized arithmetic-progression Fourier $L^1$ bound on $\mathbb{Z}/M\mathbb{Z}$**: for
   $M \ge 2$ and any unit-step progression $I \subseteq \mathbb{Z}/M\mathbb{Z}$ (including modular
   and circle-arc intervals), $\sum_{\xi} \|\widehat{\mathbf{1}_I}(\xi)\| \le 4 M \log M$.
3. **Vaughan--Hua prime-power polynomial exponential sum bound on $\mathbb{Z}/p^m\mathbb{Z}$**:
   for prime $p$, $m \ge 1$, and $1 \le k < p$, polynomials modulo $p^m$ of degree $\le k$ with at
   least one nonzero non-constant coefficient satisfy
   $\bigl\|\sum_{x \in \mathbb{Z}/p^m\mathbb{Z}} e_{p^m}(P(x))\bigr\| \le k! \, p^{m - 1/k}$.
4. **Non-vacuity and sharpness witnesses**: concrete realizations over $\mathbb{Z}/5\mathbb{Z}$,
   $\mathbb{F}_9$, $\mathbb{Z}/2\mathbb{Z}$ ($p \mid \deg P$ counterexample),
   $\mathbb{Z}/6\mathbb{Z}$, and $\mathbb{Z}/25\mathbb{Z}$.

## References

* Sam Chow, Zi Li Lim, Akshat Mudgal, *Generalised Fermat equations in dense variables over
  finite fields and rings*, arXiv:2601.00135 (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators

/-! ### 1. Deligne--Weil univariate polynomial exponential sum bound over finite fields -/

namespace ExponentialSum

section FiniteFieldPolynomialBound

private lemma algebraMap_poly_mem_integers_adicOfIrreducible_X_sub_C {F : Type*} [Field F]
    (a : F) (P : F[X]) :
    algebraMap F[X] (RatFunc F) P ∈
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).integers := by
  rw [Place.mem_integers_iff_ord_nonneg,
    Place.ord_adicOfIrreducible_algebraMap (Polynomial.irreducible_X_sub_C a)]
  exact Nat.cast_nonneg _

private lemma residue_algebraMap_poly_adicOfIrreducible_X_sub_C {F : Type*} [Field F]
    (a : F) (P : F[X])
    (hP : algebraMap F[X] (RatFunc F) P ∈
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).integers) :
    IsLocalRing.residue (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).integers
        ⟨algebraMap F[X] (RatFunc F) P, hP⟩ =
      algebraMap F (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ResidueField
        (P.eval a) := by
  set Q := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hmem : ∀ R : F[X], algebraMap F[X] (RatFunc F) R ∈ Q.integers :=
    algebraMap_poly_mem_integers_adicOfIrreducible_X_sub_C a
  suffices hforall : ∀ R : F[X],
      IsLocalRing.residue Q.integers ⟨algebraMap F[X] (RatFunc F) R, hmem R⟩ =
        algebraMap F Q.ResidueField (R.eval a) from hforall P
  intro R
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum : (⟨algebraMap F[X] (RatFunc F) (p + q), hmem (p + q)⟩ : Q.integers) =
        ⟨algebraMap F[X] (RatFunc F) p, hmem p⟩ + ⟨algebraMap F[X] (RatFunc F) q, hmem q⟩ :=
      Subtype.ext (map_add _ p q)
    rw [hsum, map_add, hp, hq, ← map_add, Polynomial.eval_add]
  | monomial n c =>
    have hX_mem : (RatFunc.X : RatFunc F) ∈ Q.integers :=
      Place.X_mem_integers_adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
    have hmon : (⟨algebraMap F[X] (RatFunc F) (monomial n c), hmem (monomial n c)⟩ :
        Q.integers) =
        algebraMap F Q.integers c * (⟨RatFunc.X, hX_mem⟩ : Q.integers) ^ n := by
      ext
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      push_cast; rfl
    rw [hmon, map_mul, map_pow, Place.residue_X_adicOfIrreducible_X_sub_C a,
      ← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F Q.integers Q.ResidueField, ← map_pow, ← map_mul,
      Polynomial.eval_monomial]

/-- At the finite rational place $P_{X - a}$ of $F(X)$, the place-trace evaluation of a
polynomial $P \in F[X]$ equals $P(a)$. -/
theorem placeFieldTraceEval_adicOfIrreducible_X_sub_C_algebraMap
    {F : Type*} [Field F] (a : F) (P : F[X]) :
    placeFieldTraceEval
        (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
        (algebraMap F[X] (RatFunc F) P) = P.eval a :=
  placeFieldTraceEval_eq_of_degree_eq_one
    (Place.degree_adicOfIrreducible_X_sub_C a)
    (algebraMap_poly_mem_integers_adicOfIrreducible_X_sub_C a P) (P.eval a)
    (residue_algebraMap_poly_adicOfIrreducible_X_sub_C a P _)

/-- **Deligne--Weil univariate polynomial exponential sum bound over finite fields**: for a prime
$p$, a finite field $F$ of characteristic $p$, a nontrivial additive character
$\psi : F \to \mathbb{C}^\times$, and a polynomial $P \in F[X]$ with $1 \le \deg P$ and
$p \nmid \deg P$,
$$
  \left\| \sum_{x \in F} \psi(P(x)) \right\| \le (\deg P - 1) \sqrt{|F|}.
$$ -/
private theorem norm_sum_addChar_poly_le (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {P : F[X]}
    (hdeg_pos : 1 ≤ P.natDegree) (hdeg_ndvd : ¬ p ∣ P.natDegree) :
    ‖∑ x : F, (ψ (P.eval x) : ℂ)‖ ≤
      ((P.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  have hK : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  set S : Finset (Place F (RatFunc F)) := {Place.infty F}
  have hord : ∀ Q ∈ S, Q.ord (algebraMap F[X] (RatFunc F) P) = -(P.natDegree : ℤ) :=
    fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ, Place.ord_infty, RatFunc.intDegree_polynomial]
  have hreg : ∀ Q : Place F (RatFunc F), Q ∉ S →
      algebraMap F[X] (RatFunc F) P ∈ Q.integers := fun Q hQ ↦ by
    by_contra hnot
    exact hQ (Finset.mem_singleton.mpr
      (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨P, hnot⟩))
  have hbound := norm_sum_addChar_placeFieldTraceEval_le p hK isIntegrallyClosedIn_ratFunc
    S (fun _ ↦ P.natDegree) ⟨Place.infty F, Finset.mem_singleton_self _⟩ hord
    (fun _ _ ↦ hdeg_ndvd) hreg hψ
  rw [genus_ratFunc, Finset.sum_singleton, Place.degree_infty, Nat.card_eq_fintype_card] at hbound
  have hsum : ∑ x : F, (ψ (P.eval x) : ℂ) =
      ∑ Q ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ψ (placeFieldTraceEval Q (algebraMap F[X] (RatFunc F) P)) : ℂ) := by
    refine Finset.sum_nbij
      (fun a : F ↦ Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
      (fun a _ ↦ ?_) (fun _ _ _ _ h ↦ Place.adicOfIrreducible_X_sub_C_injective h)
      (fun Q hQ ↦ ?_) (fun a _ ↦ ?_)
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨Place.degree_adicOfIrreducible_X_sub_C a, fun hmem ↦
        Place.adicOfIrreducible_ne_infty _ (Finset.mem_singleton.mp hmem)⟩
    · rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hQ.1 with rfl | ⟨a, rfl⟩
      · exact (hQ.2 (Finset.mem_singleton_self _)).elim
      · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
    · rw [placeFieldTraceEval_adicOfIrreducible_X_sub_C_algebraMap]
  rw [hsum]; refine hbound.trans_eq ?_; congr 1
  have hnat :
      (2 * (0 : ℤ) - 2 + ((P.natDegree : ℤ) + 1) * (1 : ℤ)) = ((P.natDegree - 1 : ℕ) : ℤ) := by
    omega
  rw [Nat.cast_zero, Nat.cast_one, hnat, Int.cast_natCast, Nat.cast_sub hdeg_pos, Nat.cast_one]

/-- Variant of `ExponentialSum.norm_sum_addChar_poly_le` under the stronger condition
$1 \le \deg P < p$, which automatically ensures $p \nmid \deg P$. -/
theorem norm_sum_addChar_poly_le_of_lt (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {P : F[X]}
    (hdeg_pos : 1 ≤ P.natDegree) (hdeg_lt : P.natDegree < p) :
    ‖∑ x : F, (ψ (P.eval x) : ℂ)‖ ≤
      ((P.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) :=
  norm_sum_addChar_poly_le p hψ hdeg_pos (Nat.not_dvd_of_pos_of_lt hdeg_pos hdeg_lt)

/-- For any finite field $F$, nontrivial additive character $\psi : F \to \mathbb{C}^\times$, and
degree-$1$ polynomial $P \in F[X]$, the character sum $\sum_{x \in F} \psi(P(x))$ vanishes. -/
theorem sum_addChar_poly_eq_zero_of_natDegree_eq_one
    {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {P : F[X]} (hdeg1 : P.natDegree = 1) :
    ∑ x : F, (ψ (P.eval x) : ℂ) = 0 := by
  have hc1 : P.coeff 1 ≠ 0 := by
    rw [← hdeg1]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdeg1
  have heval : ∀ x : F, (ψ (P.eval x) : ℂ) =
      (ψ (P.coeff 0) : ℂ) * (ψ (P.coeff 1 * x) : ℂ) := fun x ↦ by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      add_comm (P.coeff 1 * x), AddChar.map_add_eq_mul]
  simp_rw [heval, ← Finset.mul_sum]
  rw [Fintype.sum_bijective (fun x ↦ P.coeff 1 * x) (Equiv.mulLeft₀ _ hc1).bijective _ _
    fun _ ↦ rfl, AddChar.sum_eq_zero_of_ne_one hψ, mul_zero]

end FiniteFieldPolynomialBound

end ExponentialSum

/-! ### 2. Generalized arithmetic-progression Fourier $L^1$ bound on $\mathbb{Z}/M\mathbb{Z}$ -/

namespace ZMod

section GeneralizedProgressionFourier

/-- A subset $I \subseteq \mathbb{Z}/M\mathbb{Z}$ is a *unit-step progression* if it is empty or
of the form $\{a + k d : 0 \le k < L\}$ for some $a \in \mathbb{Z}/M\mathbb{Z}$, unit step
$d \in (\mathbb{Z}/M\mathbb{Z})^\times$, and length $L \in \mathbb{N}$. -/
@[expose] def IsUnitStepProgression {M : ℕ} (I : Finset (ZMod M)) : Prop :=
  I = ∅ ∨ ∃ (a d : ZMod M) (L : ℕ),
    IsUnit d ∧ I = (Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod M) * d)

/-- Definitional unfolding of `ZMod.IsUnitStepProgression`. -/
lemma isUnitStepProgression_def {M : ℕ} (I : Finset (ZMod M)) :
    IsUnitStepProgression I =
      (I = ∅ ∨ ∃ (a d : ZMod M) (L : ℕ),
        IsUnit d ∧ I = (Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod M) * d)) := rfl

/-- Logical characterization of `ZMod.IsUnitStepProgression`. -/
@[grind =]
theorem isUnitStepProgression_iff {M : ℕ} {I : Finset (ZMod M)} :
    IsUnitStepProgression I ↔
      I = ∅ ∨ ∃ (a d : ZMod M) (L : ℕ),
        IsUnit d ∧ I = (Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod M) * d) :=
  Iff.rfl

/-- The empty finset in $\mathbb{Z}/M\mathbb{Z}$ is a unit-step progression. -/
@[simp]
theorem isUnitStepProgression_empty {M : ℕ} :
    IsUnitStepProgression (∅ : Finset (ZMod M)) := Or.inl rfl

/-- The full group $\mathbb{Z}/M\mathbb{Z}$ ($M \neq 0$) is a unit-step progression. -/
@[simp]
theorem isUnitStepProgression_univ (M : ℕ) [NeZero M] :
    IsUnitStepProgression (Finset.univ : Finset (ZMod M)) := by
  refine Or.inr ⟨0, 1, M, isUnit_one, Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, zero_add, mul_one, true_iff]
  exact ⟨x.val, x.val_lt, ZMod.natCast_zmod_val x⟩

/-- Any image of `Finset.range L` under $k \mapsto a + k d$ with `IsUnit d` is a unit-step
progression. -/
theorem isUnitStepProgression_image_range {M : ℕ} (a : ZMod M) {d : ZMod M} (hd : IsUnit d)
    (L : ℕ) :
    IsUnitStepProgression ((Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod M) * d)) :=
  Or.inr ⟨a, d, L, hd, rfl⟩

private lemma one_le_two_mul_log {M : ℕ} (hM : 2 ≤ M) : (1 : ℝ) ≤ 2 * Real.log M := by
  have h1 : (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [Real.log_pow, Nat.cast_ofNat] at h1
  linarith [Real.log_le_log two_pos (by exact_mod_cast hM : (2 : ℝ) ≤ M)]

private lemma inv_le_log_add_half_sub_log_sub_half {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ)⁻¹ ≤ Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ⟨ht0, ht1⟩ ↦ by
    have h1p : 1 + t ≠ 0 := by linarith
    have h1m : 1 - t ≠ 0 := by linarith
    have hprod : 1 - t ^ 2 ≠ 0 := by nlinarith
    refine ((((hasDerivAt_id t).const_add 1).log h1p |>.sub
      (by simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m)).sub
      ((hasDerivAt_id t).const_mul (2 : ℝ))).congr_deriv ?_
    simp only [id_eq, one_mul, div_eq_mul_inv]; field_simp [h1p, h1m, hprod]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (Set.Ioo_subset_Icc_self
        (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rcases Set.Ioo_subset_Icc_self (by rwa [interior_Icc] at ht) with ⟨ht0, ht1⟩
        rw [(hg_deriv t ⟨ht0, ht1⟩).deriv]; exact div_nonneg (by positivity) (by nlinarith)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set t : ℝ := (2 * (a : ℝ))⁻¹
  have hg0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by norm_num⟩
    ⟨by positivity, by dsimp [t]; rw [inv_eq_one_div]; gcongr; linarith⟩ (by positivity)
  have hgt_eq : g t = Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) - (a : ℝ)⁻¹ := by
    dsimp [g, t]; have h2a_pos : (0 : ℝ) < 2 * a := by positivity
    rw [show 1 + (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) + 1) / (2 * (a : ℝ)) by field_simp,
      show 1 - (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) - 1) / (2 * (a : ℝ)) by field_simp,
      Real.log_div (by linarith) h2a_pos.ne', Real.log_div (by linarith) h2a_pos.ne']
    field_simp [ha_pos.ne']; ring
  linarith [show g 0 = 0 by simp [g]]

private lemma sum_Icc_inv_sin_le_two_mul_log {M : ℕ} (hM : 2 ≤ M) :
    ∑ a ∈ Finset.Icc 1 (M - 1), (Real.sin (Real.pi * a / M))⁻¹ ≤ 2 * (M : ℝ) * Real.log M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have htele : ∀ K : ℕ, ∑ a ∈ Finset.Icc 1 K,
      (Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1)) = Real.log (2 * (K : ℝ) + 1) :=
    fun K ↦ by
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.cast_add, Nat.cast_one]; ring_nf
  have hlog_sum : ∑ a ∈ Finset.Icc 1 (M / 2), (a : ℝ)⁻¹ ≤ 2 * Real.log M := by
    have h1 := (Finset.sum_le_sum fun a ha ↦
      inv_le_log_add_half_sub_log_sub_half (Finset.mem_Icc.mp ha).1).trans_eq (htele (M / 2))
    have hle_sq : 2 * (M / 2 : ℕ) + 1 ≤ M ^ 2 := by have := Nat.mul_div_le M 2; rw [sq]; nlinarith
    have hlog_le := Real.log_le_log (by positivity)
      (by exact_mod_cast hle_sq : 2 * ((M / 2 : ℕ) : ℝ) + 1 ≤ (M : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_le; exact h1.trans hlog_le
  have hsp : Finset.Icc 1 (M - 1) = Finset.Icc 1 (M / 2) ∪ Finset.Icc (M / 2 + 1) (M - 1) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (M / 2)) (Finset.Icc (M / 2 + 1) (M - 1)) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hup : ∑ a ∈ Finset.Icc (M / 2 + 1) (M - 1), (Real.sin (Real.pi * a / M))⁻¹ ≤
      ∑ b ∈ Finset.Icc 1 (M / 2), (Real.sin (Real.pi * b / M))⁻¹ := by
    rw [show ∑ a ∈ Finset.Icc (M / 2 + 1) (M - 1), (Real.sin (Real.pi * a / M))⁻¹ =
        ∑ b ∈ Finset.Icc 1 (M - 1 - M / 2), (Real.sin (Real.pi * b / M))⁻¹ from
      Finset.sum_nbij (M - ·) (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢; omega)
        (fun _ h₁ _ h₂ h ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
        (fun b hb ↦ ⟨M - b, by simp only [Finset.mem_coe, Finset.mem_Icc] at hb ⊢; omega, by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hb; dsimp; omega⟩)
        fun a ha ↦ by
          simp only [Finset.mem_Icc] at ha
          rw [show Real.pi * ((M - a : ℕ) : ℝ) / M = Real.pi - Real.pi * a / M by
            rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub]]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [Finset.mem_Icc] at hb ⊢; omega) fun b hb _ ↦ ?_
    simp only [Finset.mem_Icc] at hb; have hbM : (b : ℝ) ≤ M := Nat.cast_le.mpr (by omega)
    exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hM_pos).mpr (by nlinarith [Real.pi_pos])))
  have hjord : ∑ a ∈ Finset.Icc 1 (M / 2), (Real.sin (Real.pi * a / M))⁻¹ ≤
      ∑ a ∈ Finset.Icc 1 (M / 2), (M : ℝ) / (2 * a) := Finset.sum_le_sum fun a ha ↦ by
    simp only [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
    have h2aM : 2 * (a : ℝ) ≤ M := by exact_mod_cast (by omega : 2 * a ≤ M)
    have hx2 : Real.pi * a / M ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hM_pos two_pos).mpr (by nlinarith [Real.pi_pos])
    have hs : 2 * (a : ℝ) / M ≤ Real.sin (Real.pi * a / M) := by
      linarith [Real.mul_le_sin (by positivity) hx2,
        show 2 / Real.pi * (Real.pi * a / M) = 2 * (a : ℝ) / M by field_simp [Real.pi_ne_zero]]
    simpa only [inv_div] using inv_anti₀ (by positivity) hs
  have hsum_inv : 2 * ∑ a ∈ Finset.Icc 1 (M / 2), (M : ℝ) / (2 * a) =
      (M : ℝ) * ∑ a ∈ Finset.Icc 1 (M / 2), (a : ℝ)⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsp, Finset.sum_union hdisj]
  linarith [mul_le_mul_of_nonneg_left hlog_sum hM_pos.le]

private lemma norm_sum_range_stdAddChar_le_inv_sin_zmod {M a : ℕ} [NeZero M] (ha1 : 1 ≤ a)
    (ha2 : a ≤ M - 1) (L : ℕ) :
    ‖∑ k ∈ Finset.range L, ZMod.stdAddChar ((k : ZMod M) * (a : ZMod M))‖ ≤
      (Real.sin (Real.pi * a / M))⁻¹ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have haM : (a : ℝ) < M := by exact_mod_cast (by omega : a < M)
  have hsin_pos : 0 < Real.sin (Real.pi * a / M) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hM_pos).mpr (by nlinarith [Real.pi_pos]))
  have hpow : ∑ k ∈ Finset.range L, ZMod.stdAddChar ((k : ZMod M) * (a : ZMod M)) =
      ∑ k ∈ Finset.range L, (ZMod.stdAddChar (a : ZMod M)) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hea_ne : ZMod.stdAddChar (a : ZMod M) ≠ 1 := fun h1 ↦ by
    rw [← (ZMod.stdAddChar (N := M)).map_zero_eq_one] at h1
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a M).mp (ZMod.injective_stdAddChar h1))
    omega
  have hdenom : ‖ZMod.stdAddChar (a : ZMod M) - 1‖ = 2 * Real.sin (Real.pi * a / M) := by
    have hexp : ZMod.stdAddChar (a : ZMod M) =
        Complex.exp (Complex.I * ((2 * (Real.pi * a / M) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑a / ↑M) / 2 = Real.pi * ↑a / ↑M by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ‖ZMod.stdAddChar (a : ZMod M)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [hpow, geom_sum_eq hea_ne, norm_div, hdenom]
  have hnum : ‖(ZMod.stdAddChar (a : ZMod M)) ^ L - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

private lemma injOn_arithProgression_zmod_of_isUnit {M L : ℕ} (a : ZMod M)
    {d : ZMod M} (hd : IsUnit d) (hLM : L ≤ M) :
    Set.InjOn (fun k : ℕ ↦ a + (k : ZMod M) * d) (Finset.range L) := by
  intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have hk_eq : (k₁ : ZMod M) = (k₂ : ZMod M) :=
    sub_eq_zero.mp (hd.mul_left_eq_zero.mp (by linear_combination heq))
  rw [← ZMod.val_natCast_of_lt (lt_of_lt_of_le hk₁ hLM),
    ← ZMod.val_natCast_of_lt (lt_of_lt_of_le hk₂ hLM), hk_eq]

/-- **Generalized Discrete Fourier $L^1$ Bound for Unit-Step Arithmetic Progressions on
$\mathbb{Z}/M\mathbb{Z}$**: for any integer $M \ge 2$, $a \in \mathbb{Z}/M\mathbb{Z}$, unit
$d \in (\mathbb{Z}/M\mathbb{Z})^\times$, and $L \in \mathbb{N}$,
$$
  \sum_{\xi \in \mathbb{Z}/M\mathbb{Z}}
    \bigl\|\widehat{\mathbf{1}_I}(\xi)\bigr\| \le 4 M \log M,
$$
where $I = \{a + k d : 0 \le k < L\}$. -/
theorem sum_norm_indicatorFourierSum_image_range_le
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) (a : ZMod M) {d : ZMod M} (hd : IsUnit d) (L : ℕ) :
    ∑ ξ : ZMod M,
      ‖indicatorFourierSum
        ((Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod M) * d)) ξ‖ ≤
      4 * (M : ℝ) * Real.log M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log M := one_le_two_mul_log hM
  set I : Finset (ZMod M) := (Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod M) * d)
  let u := hd.unit
  have hud : (↑u⁻¹ : ZMod M) * d = 1 := by
    rw [← Units.val_one, ← inv_mul_cancel u, Units.val_mul, hd.unit_spec]
  rcases eq_or_ne L 0 with rfl | hL0
  · simp only [I, Finset.range_zero, Finset.image_empty, indicatorFourierSum_empty, norm_zero,
      Finset.sum_const_zero]; nlinarith
  rcases le_or_gt M L with hML | hLM
  · have hI_univ : I = Finset.univ := by
      ext x; simp only [I, Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
      refine ⟨((x - a) * (↑u⁻¹ : ZMod M)).val,
        lt_of_lt_of_le ((x - a) * (↑u⁻¹ : ZMod M)).val_lt hML, ?_⟩
      rw [ZMod.natCast_zmod_val, mul_assoc, hud, mul_one, add_sub_cancel]
    rw [hI_univ]; simp only [indicatorFourierSum_univ]
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceIte, Complex.norm_natCast]; nlinarith
  · have hinj := injOn_arithProgression_zmod_of_isUnit a hd hLM.le
    have h0_term : ‖indicatorFourierSum I 0‖ ≤ 2 * (M : ℝ) * Real.log M := by
      rw [indicatorFourierSum_zero, Complex.norm_natCast, Finset.card_image_of_injOn hinj,
        Finset.card_range]
      nlinarith [(Nat.cast_le.mpr hLM.le : (L : ℝ) ≤ M)]
    have hne0_pt : ∀ ξ : ZMod M, ξ ≠ 0 →
        ‖indicatorFourierSum I ξ‖ ≤ (Real.sin (Real.pi * (ξ * d).val / M))⁻¹ := fun ξ hξ ↦ by
      rw [indicatorFourierSum_def, Finset.sum_image hinj]
      have hfact : ∑ k ∈ Finset.range L, ZMod.stdAddChar (ξ * (a + (k : ZMod M) * d)) =
          ZMod.stdAddChar (ξ * a) *
            ∑ k ∈ Finset.range L, ZMod.stdAddChar ((k : ZMod M) * ((ξ * d).val : ZMod M)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ZMod.natCast_zmod_val, ← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hfact, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
      exact norm_sum_range_stdAddChar_le_inv_sin_zmod
        (Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (ξ * d)).mpr
          fun h0 ↦ hξ (hd.mul_left_eq_zero.mp h0))) (by have := (ξ * d).val_lt; omega) L
    have hne0_sum : ∑ ξ ∈ Finset.univ.erase (0 : ZMod M), ‖indicatorFourierSum I ξ‖ ≤
        2 * (M : ℝ) * Real.log M := by
      calc ∑ ξ ∈ Finset.univ.erase (0 : ZMod M), ‖indicatorFourierSum I ξ‖
          ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod M), (Real.sin (Real.pi * (ξ * d).val / M))⁻¹ :=
            Finset.sum_le_sum fun ξ hξ ↦ hne0_pt ξ (Finset.ne_of_mem_erase hξ)
        _ = ∑ m ∈ Finset.Icc 1 (M - 1), (Real.sin (Real.pi * m / M))⁻¹ :=
            Finset.sum_nbij (fun ξ ↦ (ξ * d).val)
              (fun ξ hξ ↦ Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr fun h0 ↦
                (Finset.ne_of_mem_erase hξ) (hd.mul_left_eq_zero.mp h0),
                by have := (ξ * d).val_lt; omega⟩)
              (fun _ _ _ _ heq ↦ hd.mul_right_cancel (ZMod.val_injective M heq))
              (fun m hm ↦ by
                simp only [Finset.mem_coe, Finset.mem_Icc] at hm
                refine ⟨(m : ZMod M) * (↑u⁻¹ : ZMod M),
                  Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩), ?_⟩
                · have hm0 : (m : ZMod M) = 0 := by
                    have hmul := congrArg (· * d) h0
                    rwa [mul_assoc, hud, mul_one, zero_mul] at hmul
                  have := ZMod.val_natCast_of_lt (by omega : m < M)
                  rw [hm0, ZMod.val_zero] at this; omega
                · dsimp; rw [mul_assoc, hud, mul_one]; exact ZMod.val_natCast_of_lt (by omega))
              (fun _ _ ↦ rfl)
        _ ≤ 2 * (M : ℝ) * Real.log M := sum_Icc_inv_sin_le_two_mul_log hM
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M))]; linarith

/-- **Generalized Discrete Fourier $L^1$ Bound for any `IsUnitStepProgression` on
$\mathbb{Z}/M\mathbb{Z}$ ($M \ge 2$)**: $\sum_{\xi} \|\widehat{\mathbf{1}_I}(\xi)\| \le
4 M \log M$. -/
theorem sum_norm_indicatorFourierSum_le_of_isUnit
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) {I : Finset (ZMod M)} (hI : IsUnitStepProgression I) :
    ∑ ξ : ZMod M, ‖indicatorFourierSum I ξ‖ ≤ 4 * (M : ℝ) * Real.log M := by
  rcases hI with rfl | ⟨a, d, L, hd, rfl⟩
  · simp only [indicatorFourierSum_empty, norm_zero, Finset.sum_const_zero]
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    nlinarith [one_le_two_mul_log hM]
  · exact sum_norm_indicatorFourierSum_image_range_le hM a hd L

/-- Converts a cyclic modular interval $\{x \in \mathbb{Z}/M\mathbb{Z} :
(b x - c).\mathrm{val} < L\}$ with `IsUnit b` into `(Finset.range (min L M)).image
(fun k ↦ a + k * d)` where `d = b⁻¹` is a unit (`d * b = 1`). -/
theorem filter_mod_val_lt_eq_image_range
    {M : ℕ} [NeZero M] (c : ZMod M) {b : ZMod M} (hb : IsUnit b) (L : ℕ) :
    Finset.univ.filter (fun x : ZMod M ↦ (b * x - c).val < L) =
      (Finset.range (min L M)).image
        (fun k : ℕ ↦ c * (↑hb.unit⁻¹ : ZMod M) + (k : ZMod M) * (↑hb.unit⁻¹ : ZMod M)) := by
  set d : ZMod M := (↑hb.unit⁻¹ : ZMod M)
  have hbd : b * d = 1 := by
    dsimp [d]; rw [← Units.val_one, ← mul_inv_cancel hb.unit, Units.val_mul, hb.unit_spec]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hx; refine ⟨(b * x - c).val, lt_min hx (b * x - c).val_lt, ?_⟩
    rw [ZMod.natCast_zmod_val, ← add_mul, add_sub_cancel, mul_comm b x, mul_assoc, hbd, mul_one]
  · rintro ⟨k, hk, rfl⟩
    have hval : b * (c * d + (k : ZMod M) * d) - c = (k : ZMod M) := by
      calc b * (c * d + (k : ZMod M) * d) - c = (c + (k : ZMod M)) * (b * d) - c := by ring
        _ = (k : ZMod M) := by rw [hbd, mul_one, add_sub_cancel_left]
    rw [hval, ZMod.val_natCast_of_lt (lt_of_lt_of_le hk (min_le_right L M))]
    exact lt_of_lt_of_le hk (min_le_left L M)

/-- Converts a cyclic modular interval $\{x \in \mathbb{Z}/M\mathbb{Z} :
(b x - c).\mathrm{val} < L\}$ with explicit modular inverse `d * b = 1` into
`(Finset.range (min L M)).image (fun k ↦ c * d + k * d)`. -/
theorem filter_mod_val_lt_eq_image_range_of_mul_eq_one
    {M : ℕ} [NeZero M] (c : ZMod M) {b d : ZMod M} (hdb : d * b = 1) (L : ℕ) :
    Finset.univ.filter (fun x : ZMod M ↦ (b * x - c).val < L) =
      (Finset.range (min L M)).image (fun k : ℕ ↦ c * d + (k : ZMod M) * d) := by
  have hb : IsUnit b := (⟨b, d, mul_comm b d ▸ hdb, hdb⟩ : (ZMod M)ˣ).isUnit
  have hu : (↑hb.unit⁻¹ : ZMod M) * b = 1 := by
    rw [← Units.val_one, ← inv_mul_cancel hb.unit, Units.val_mul, hb.unit_spec]
  have hd_eq : (↑hb.unit⁻¹ : ZMod M) = d := by
    linear_combination d * hu - (↑hb.unit⁻¹ : ZMod M) * hdb
  simpa only [hd_eq] using filter_mod_val_lt_eq_image_range c hb L

/-- A cyclic modular interval $\{x \in \mathbb{Z}/M\mathbb{Z} : (b x - c).\mathrm{val} < L\}$
with `IsUnit b` is a unit-step progression. -/
theorem isUnitStepProgression_filter_mod_val_lt
    {M : ℕ} [NeZero M] (c : ZMod M) {b : ZMod M} (hb : IsUnit b) (L : ℕ) :
    IsUnitStepProgression (Finset.univ.filter (fun x : ZMod M ↦ (b * x - c).val < L)) := by
  rw [filter_mod_val_lt_eq_image_range c hb L]
  exact isUnitStepProgression_image_range _ hb.unit⁻¹.isUnit _

/-- Converts an integer-lifted modular interval
$\{x \in \mathbb{Z}/M\mathbb{Z} : \exists j \in [u, v] \cap \mathbb{Z},\; \overline{j} = b x\}$
with `IsUnit b` into `∅` (when $v < u$) or an image of `Finset.range (min (v + 1 - u).toNat M)`
with unit step `hb.unit⁻¹`. -/
theorem filter_exists_intCast_mem_Icc_eq_image_range
    {M : ℕ} [NeZero M] (u v : ℤ) {b : ZMod M} (hb : IsUnit b) :
    Finset.univ.filter (fun x : ZMod M ↦ ∃ j ∈ Finset.Icc u v, (j : ZMod M) = b * x) =
      if v < u then ∅
      else (Finset.range (min (v + 1 - u).toNat M)).image
        (fun k : ℕ ↦ (u : ZMod M) * (↑hb.unit⁻¹ : ZMod M) +
          (k : ZMod M) * (↑hb.unit⁻¹ : ZMod M)) := by
  split_ifs with hvu
  · ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
    rintro ⟨-, j, ⟨huj, hjv⟩, -⟩; omega
  · rw [← filter_mod_val_lt_eq_image_range (u : ZMod M) hb (v + 1 - u).toNat]
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨huj, hjv⟩, hjx⟩
      have hsub : b * x - (u : ZMod M) = ((j - u).toNat : ZMod M) := by
        rw [← hjx, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
      rw [hsub, ZMod.val_natCast]
      exact lt_of_le_of_lt (Nat.mod_le _ _) ((Int.toNat_lt_toNat (by omega)).mpr (by omega))
    · intro hx
      have hval_lt : ((b * x - (u : ZMod M)).val : ℤ) < v + 1 - u := by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ v + 1 - u)]; exact Int.ofNat_lt.mpr hx
      exact ⟨u + ((b * x - (u : ZMod M)).val : ℤ), ⟨by omega, by omega⟩,
        by rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]⟩

/-- An integer-lifted modular interval
$\{x \in \mathbb{Z}/M\mathbb{Z} : \exists j \in [u, v] \cap \mathbb{Z},\; \overline{j} = b x\}$
with `IsUnit b` is a unit-step progression. -/
theorem isUnitStepProgression_filter_exists_intCast_mem_Icc
    {M : ℕ} [NeZero M] (u v : ℤ) {b : ZMod M} (hb : IsUnit b) :
    IsUnitStepProgression (Finset.univ.filter
      (fun x : ZMod M ↦ ∃ j ∈ Finset.Icc u v, (j : ZMod M) = b * x)) := by
  rw [filter_exists_intCast_mem_Icc_eq_image_range u v hb]
  split_ifs
  · exact isUnitStepProgression_empty
  · exact isUnitStepProgression_image_range _ hb.unit⁻¹.isUnit _

/-- Any residue-value interval $\{x \in \mathbb{Z}/M\mathbb{Z} :
l \le (b x).\mathrm{val} < r\}$ with `IsUnit b` is a unit-step progression. -/
theorem isUnitStepProgression_filter_val_mem_Ico
    {M : ℕ} [NeZero M] (l r : ℕ) {b : ZMod M} (hb : IsUnit b) :
    IsUnitStepProgression (Finset.univ.filter
      (fun x : ZMod M ↦ l ≤ (b * x).val ∧ (b * x).val < r)) := by
  refine Eq.subst (motive := IsUnitStepProgression) (Finset.ext fun x ↦ ?_)
    (isUnitStepProgression_filter_exists_intCast_mem_Icc (l : ℤ) (min (r : ℤ) M - 1) hb)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hjx⟩
    have hj0 : 0 ≤ j := le_trans (Int.natCast_nonneg l) hj1
    have hval : (b * x).val = j.toNat := by
      rw [← hjx, ← Int.toNat_of_nonneg hj0, Int.cast_natCast]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]; omega
  · rintro ⟨hl, hr⟩
    have hM : ((b * x).val : ℤ) < M := Int.ofNat_lt.mpr (b * x).val_lt
    exact ⟨((b * x).val : ℤ), ⟨Int.ofNat_le.mpr hl, by omega⟩,
      by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private lemma intCast_val_sub_mul_eq {M : ℕ} [NeZero M] (y : ZMod M) (k : ℤ) :
    (((y.val : ℤ) - k * M : ℤ) : ZMod M) = y := by
  push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, sub_zero]

private lemma exists_k_real_eq_val_sub_mul {M : ℕ} [NeZero M] {j : ℤ} {y : ZMod M}
    (hj : (j : ZMod M) = y) : ∃ k : ℤ, (j : ℝ) = (y.val : ℝ) - (k : ℝ) * M := by
  obtain ⟨k', hk'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub j y.val M).mp
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, hj])
  exact ⟨k', by exact_mod_cast (show (j : ℤ) = (y.val : ℤ) - k' * M by linarith)⟩

private lemma mul_le_sub_mul_iff {M : ℝ} (hM : 0 < M) (a v k : ℝ) :
    M * a ≤ v - k * M ↔ a ≤ v / M - k := by
  rw [show v / M - k = (v - k * M) / M by field_simp [hM.ne'], le_div_iff₀ hM, mul_comm]

private lemma sub_mul_le_mul_iff {M : ℝ} (hM : 0 < M) (v k b : ℝ) :
    v - k * M ≤ M * b ↔ v / M - k ≤ b := by
  rw [show v / M - k = (v - k * M) / M by field_simp [hM.ne'], div_le_iff₀ hM, mul_comm M b]

private lemma exists_lift_of_fract {M : ℕ} [NeZero M] (y : ZMod M) (α : ℝ) :
    ∃ j : ℤ, ⌈(M : ℝ) * α⌉ ≤ j ∧ (j : ZMod M) = y ∧
      Int.fract ((y.val : ℝ) / (M : ℝ) - α) = (j : ℝ) / (M : ℝ) - α := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set k : ℤ := ⌊(y.val : ℝ) / (M : ℝ) - α⌋; set j : ℤ := (y.val : ℤ) - k * M
  have hj_real : (j : ℝ) = (y.val : ℝ) - (k : ℝ) * M := by dsimp [j]; push_cast; ring
  refine ⟨j, Int.ceil_le.mpr ?_, intCast_val_sub_mul_eq y k, ?_⟩
  · rw [hj_real, mul_le_sub_mul_iff hM_pos]; linarith [Int.floor_le ((y.val : ℝ) / (M : ℝ) - α)]
  · rw [Int.fract, hj_real]
    change (y.val : ℝ) / (M : ℝ) - α - (k : ℝ) = ((y.val : ℝ) - (k : ℝ) * M) / (M : ℝ) - α
    field_simp [hM_pos.ne']; ring

private lemma fract_eq_sub_of_bounds {M : ℕ} [NeZero M] {j : ℤ} {y : ZMod M} {α β : ℝ}
    (hβ1 : β < 1) (hjx : (j : ZMod M) = y) (hj1 : ⌈(M : ℝ) * α⌉ ≤ j)
    (hj2 : (j : ℝ) ≤ (M : ℝ) * (α + β)) :
    Int.fract ((y.val : ℝ) / (M : ℝ) - α) = (j : ℝ) / (M : ℝ) - α := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨k, hjk⟩ := exists_k_real_eq_val_sub_mul hjx
  have hk_lo : (k : ℝ) ≤ (y.val : ℝ) / (M : ℝ) - α := by
    linarith [(mul_le_sub_mul_iff hM_pos α (y.val : ℝ) k).mp (hjk ▸ Int.ceil_le.mp hj1)]
  have hk_hi : (y.val : ℝ) / (M : ℝ) - α ≤ (k : ℝ) + β := by
    linarith [(sub_mul_le_mul_iff hM_pos (y.val : ℝ) k (α + β)).mp (hjk ▸ hj2)]
  rw [Int.fract, Int.floor_eq_iff.mpr ⟨hk_lo, by linarith⟩, hjk]; field_simp [hM_pos.ne']; ring

/-- Any closed circle-arc subset
$\{x \in \mathbb{Z}/M\mathbb{Z} : \|(b x).\mathrm{val}/M - \theta\|_{\mathbb{R}/\mathbb{Z}} \le
\delta\}$ with `IsUnit b` is a unit-step progression. -/
theorem isUnitStepProgression_filter_norm_unitAddCircle_le
    {M : ℕ} [NeZero M] {b : ZMod M} (hb : IsUnit b) (θ δ : ℝ) :
    IsUnitStepProgression (Finset.univ.filter (fun x : ZMod M ↦
      ‖((((b * x).val : ℝ) / (M : ℝ) - θ : ℝ) : UnitAddCircle)‖ ≤ δ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  refine Eq.subst (motive := IsUnitStepProgression) (Finset.ext fun x ↦ ?_)
    (isUnitStepProgression_filter_exists_intCast_mem_Icc ⌈(θ - δ) * M⌉ ⌊(θ + δ) * M⌋ hb)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hjx⟩
    obtain ⟨k, hjk⟩ := exists_k_real_eq_val_sub_mul hjx
    rw [UnitAddCircle.norm_eq]
    refine (round_le (((b * x).val : ℝ) / (M : ℝ) - θ) k).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [(mul_le_sub_mul_iff hM_pos (θ - δ) ((b * x).val : ℝ) k).mp
        (by rw [← hjk]; linarith [Int.ceil_le.mp hj1])]
    · linarith [(sub_mul_le_mul_iff hM_pos ((b * x).val : ℝ) k (θ + δ)).mp
        (by rw [← hjk]; linarith [Int.le_floor.mp hj2])]
  · intro hnorm; rw [UnitAddCircle.norm_eq] at hnorm
    set k : ℤ := round (((b * x).val : ℝ) / (M : ℝ) - θ); set j : ℤ := ((b * x).val : ℤ) - k * M
    have hj_real : (j : ℝ) = ((b * x).val : ℝ) - (k : ℝ) * M := by dsimp [j]; push_cast; ring
    have habs := abs_le.mp hnorm
    exact ⟨j, ⟨Int.ceil_le.mpr (by
        rw [hj_real, mul_comm (θ - δ), mul_le_sub_mul_iff hM_pos]; linarith [habs.1]),
      Int.le_floor.mpr (by
        rw [hj_real, mul_comm (θ + δ), sub_mul_le_mul_iff hM_pos]; linarith [habs.2])⟩,
      intCast_val_sub_mul_eq (b * x) k⟩

/-- Any half-open fractional-part interval $\{x \in \mathbb{Z}/M\mathbb{Z} :
\mathrm{fract}((b x).\mathrm{val}/M - \alpha) < \beta\}$ with `IsUnit b` is a unit-step
progression. -/
theorem isUnitStepProgression_filter_fract_lt
    {M : ℕ} [NeZero M] {b : ZMod M} (hb : IsUnit b) (α β : ℝ) :
    IsUnitStepProgression (Finset.univ.filter (fun x : ZMod M ↦
      Int.fract (((b * x).val : ℝ) / (M : ℝ) - α) < β)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rcases le_or_gt β 0 with hβ0 | hβ0
  · rw [Finset.filter_false_of_mem fun x _ ↦ not_lt.mpr (hβ0.trans (Int.fract_nonneg _))]
    exact isUnitStepProgression_empty
  rcases le_or_gt 1 β with hβ1 | hβ1
  · rw [Finset.filter_true_of_mem fun x _ ↦ (Int.fract_lt_one _).trans_le hβ1]
    exact isUnitStepProgression_univ M
  refine Eq.subst (motive := IsUnitStepProgression) (Finset.ext fun x ↦ ?_)
    (isUnitStepProgression_filter_exists_intCast_mem_Icc
      ⌈(M : ℝ) * α⌉ (⌈(M : ℝ) * (α + β)⌉ - 1) hb)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hjx⟩
    have hj_hi : (j : ℝ) < (M : ℝ) * (α + β) := by
      by_contra hnot; have := Int.ceil_le.mpr (not_lt.mp hnot); omega
    rw [fract_eq_sub_of_bounds hβ1 hjx hj1 hj_hi.le, sub_lt_iff_lt_add, div_lt_iff₀ hM_pos]
    linarith
  · intro hfr; obtain ⟨j, hj1, hjx, hfr_eq⟩ := exists_lift_of_fract (b * x) α
    have hj_hi : (j : ℝ) < (M : ℝ) * (α + β) := by
      linarith [(div_lt_iff₀ hM_pos).mp (by linarith [hfr_eq ▸ hfr] : (j : ℝ) / M < α + β)]
    have hj_ceil : j < ⌈(M : ℝ) * (α + β)⌉ := by
      by_contra hnot; exact absurd (Int.ceil_le.mp (not_lt.mp hnot)) (not_le.mpr hj_hi)
    exact ⟨j, ⟨hj1, by omega⟩, hjx⟩

/-- Any closed fractional-part interval $\{x \in \mathbb{Z}/M\mathbb{Z} :
\mathrm{fract}((b x).\mathrm{val}/M - \alpha) \le \beta\}$ with `IsUnit b` is a unit-step
progression. -/
theorem isUnitStepProgression_filter_fract_le
    {M : ℕ} [NeZero M] {b : ZMod M} (hb : IsUnit b) (α β : ℝ) :
    IsUnitStepProgression (Finset.univ.filter (fun x : ZMod M ↦
      Int.fract (((b * x).val : ℝ) / (M : ℝ) - α) ≤ β)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rcases lt_or_ge β 0 with hβ0 | hβ0
  · rw [Finset.filter_false_of_mem fun x _ ↦ not_le.mpr (hβ0.trans_le (Int.fract_nonneg _))]
    exact isUnitStepProgression_empty
  rcases le_or_gt 1 β with hβ1 | hβ1
  · rw [Finset.filter_true_of_mem fun x _ ↦ (Int.fract_lt_one _).le.trans hβ1]
    exact isUnitStepProgression_univ M
  refine Eq.subst (motive := IsUnitStepProgression) (Finset.ext fun x ↦ ?_)
    (isUnitStepProgression_filter_exists_intCast_mem_Icc ⌈(M : ℝ) * α⌉ ⌊(M : ℝ) * (α + β)⌋ hb)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hjx⟩
    rw [fract_eq_sub_of_bounds hβ1 hjx hj1 (Int.le_floor.mp hj2), sub_le_iff_le_add,
      div_le_iff₀ hM_pos]
    linarith [Int.le_floor.mp hj2]
  · intro hfr; obtain ⟨j, hj1, hjx, hfr_eq⟩ := exists_lift_of_fract (b * x) α
    have hj_hi : (j : ℝ) ≤ (M : ℝ) * (α + β) := by
      linarith [(div_le_iff₀ hM_pos).mp (by linarith [hfr_eq ▸ hfr] : (j : ℝ) / M ≤ α + β)]
    exact ⟨j, ⟨hj1, Int.le_floor.mpr hj_hi⟩, hjx⟩

end GeneralizedProgressionFourier

/-! ### 3. Vaughan--Hua prime-power polynomial bound on $\mathbb{Z}/p^m\mathbb{Z}$ -/

section HuaVaughanPrimePower

private lemma zmod_stdAddChar_ne_one (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar (N := p)) ≠ 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simpa [AddChar.mulShift_one] using ZMod.isPrimitive_stdAddChar p one_ne_zero

private lemma stdAddChar_mul_left_eq {N A B : ℕ} [NeZero N] [NeZero A] [NeZero B]
    (hN : N = A * B) (j : ℤ) :
    (ZMod.stdAddChar (N := N) (((A : ℤ) * j : ℤ) : ZMod N) : ℂ) =
      (ZMod.stdAddChar (N := B) (j : ZMod B) : ℂ) := by
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hB : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hNC : (N : ℂ) = (A : ℂ) * (B : ℂ) := by exact_mod_cast hN
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, hNC]; congr 1; push_cast; field_simp [hA, hB]

private lemma zmod_mul_val_eq {A B : ℕ} [NeZero A] [NeZero B] (u : ZMod A) (v : ZMod B) :
    (((u.val : ℤ) + (A : ℤ) * (v.val : ℤ) : ℤ) : ZMod (A * B)).val = u.val + A * v.val := by
  have hlt : u.val + A * v.val < A * B := by
    calc u.val + A * v.val < A + A * v.val := Nat.add_lt_add_right u.val_lt _
      _ = A * (v.val + 1) := by ring
      _ ≤ A * B := Nat.mul_le_mul_left A v.val_lt
  rw [show ((u.val : ℤ) + (A : ℤ) * (v.val : ℤ) : ℤ) = ((u.val + A * v.val : ℕ) : ℤ) by
    push_cast; ring, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]

private lemma zmod_mul_val_eq_of_eq {N A B : ℕ} [NeZero A] [NeZero B]
    (hN : N = A * B) (u : ZMod A) (v : ZMod B) :
    (((u.val : ℤ) + (A : ℤ) * (v.val : ℤ) : ℤ) : ZMod N).val = u.val + A * v.val := by
  subst hN; exact zmod_mul_val_eq u v

private lemma sum_zmod_eq_of_mul {α : Type*} [AddCommMonoid α] {N A B : ℕ}
    [NeZero N] [NeZero A] [NeZero B] (hN : N = A * B) (f : ZMod N → α) :
    ∑ x : ZMod N, f x = ∑ u : ZMod A, ∑ v : ZMod B,
      f (((u.val : ℤ) + (A : ℤ) * (v.val : ℤ) : ℤ) : ZMod N) := by
  subst hN; rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective
    (fun uv : ZMod A × ZMod B ↦
      (((uv.1.val : ℤ) + (A : ℤ) * (uv.2.val : ℤ) : ℤ) : ZMod (A * B)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card]⟩) _ _
    fun _ ↦ rfl).symm
  intro uv₁ uv₂ heq; have hA_pos : 0 < A := NeZero.pos A
  have hnat : uv₁.1.val + A * uv₁.2.val = uv₂.1.val + A * uv₂.2.val := by
    have h := congrArg ZMod.val heq; rwa [zmod_mul_val_eq, zmod_mul_val_eq] at h
  have hv1 : uv₁.1.val = uv₂.1.val := by
    have hm := congrArg (· % A) hnat
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt uv₁.1.val_lt, Nat.mod_eq_of_lt uv₂.1.val_lt] at hm
  have hv2 : uv₁.2.val = uv₂.2.val := by
    have hd := congrArg (· / A) hnat
    rwa [Nat.add_mul_div_left _ _ hA_pos, Nat.add_mul_div_left _ _ hA_pos,
      Nat.div_eq_of_lt uv₁.1.val_lt, Nat.div_eq_of_lt uv₂.1.val_lt, zero_add, zero_add] at hd
  exact Prod.ext (ZMod.val_injective A hv1) (ZMod.val_injective B hv2)

private lemma aeval_intCast_eq {N : ℕ} (P : Polynomial ℤ) (a : ℤ) :
    Polynomial.aeval (a : ZMod N) P = ((P.eval a : ℤ) : ZMod N) := by
  rw [Polynomial.aeval_def]
  exact (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod N)) a).symm

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (f : R[X]) (c : R) (i : ℕ) :
    (f.comp (Polynomial.C c * Polynomial.X)).coeff i = f.coeff i * c ^ i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial_apply]
    conv_rhs => rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; ring
    · rw [zero_mul]

private lemma coeff_sum_monomial {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R) (i : ℕ) :
    (∑ j ∈ s, Polynomial.monomial j (f j)).coeff i = if i ∈ s then f i else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq]

private lemma multiset_count_add_count_le_card {α : Type*} [DecidableEq α]
    (s : Multiset α) {a b : α} (hab : a ≠ b) :
    s.count a + s.count b ≤ Multiset.card s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons c s ih =>
    rw [Multiset.count_cons, Multiset.count_cons, Multiset.card_cons]
    split_ifs <;> first | omega | exact absurd (by simp_all) hab

private lemma derivative_map_zmod_ne_zero {p : ℕ} [Fact p.Prime] {P : Polynomial ℤ}
    (hD2 : 2 ≤ (P.map (Int.castRingHom (ZMod p))).natDegree)
    (hDp : (P.map (Int.castRingHom (ZMod p))).natDegree < p) :
    Polynomial.derivative (P.map (Int.castRingHom (ZMod p))) ≠ 0 := by
  set P_p := P.map (Int.castRingHom (ZMod p)); set D : ℕ := P_p.natDegree
  have hPp_ne : P_p ≠ 0 := fun h0 ↦ by simp [D, h0] at hD2
  have hD_ne : (D : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega : 0 < D) ((ZMod.natCast_eq_zero_iff D p).mp h0); omega
  intro h0; have hc := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (D - 1)) h0
  have hD_sub : D - 1 + 1 = D := Nat.sub_add_cancel (by omega)
  rw [Polynomial.coeff_derivative, hD_sub, Polynomial.coeff_zero, mul_eq_zero] at hc
  rcases hc with hlc | hD0
  · exact Polynomial.leadingCoeff_ne_zero.mpr hPp_ne hlc
  · exact hD_ne (by rw [← hD_sub, Nat.cast_add, Nat.cast_one]; exact hD0)

private lemma stdAddChar_aeval_add_pow_sub_one {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (P : Polynomial ℤ) (a₀ : ℤ) (v : ZMod p) :
    (ZMod.stdAddChar (N := p ^ m) (Polynomial.aeval
        ((a₀ + ((p ^ (m - 1) : ℕ) : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ) =
      (ZMod.stdAddChar (N := p ^ m) (Polynomial.aeval (a₀ : ZMod (p ^ m)) P) : ℂ) *
        (ZMod.stdAddChar (N := p) ((Polynomial.derivative
          (P.map (Int.castRingHom (ZMod p)))).eval (a₀ : ZMod p) * v) : ℂ) := by
  have hmul : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  set y : ZMod (p ^ m) := ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) * (v.val : ZMod (p ^ m))
  have hy2 : y ^ 2 = 0 := by
    rw [mul_pow, ← Nat.cast_pow, (ZMod.natCast_eq_zero_iff ((p ^ (m - 1)) ^ 2) (p ^ m)).mpr
      (by rw [← pow_mul]; exact pow_dvd_pow p (by omega)), zero_mul]
  rw [show ((a₀ + ((p ^ (m - 1) : ℕ) : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p ^ m)) =
      (a₀ : ZMod (p ^ m)) + y by dsimp [y]; push_cast; rfl,
    Polynomial.aeval_add_of_sq_eq_zero P _ y hy2, AddChar.map_add_eq_mul]; congr 1
  have hd_eq : Polynomial.aeval (a₀ : ZMod (p ^ m)) (Polynomial.derivative P) * y =
      ((((p ^ (m - 1) : ℕ) : ℤ) * ((Polynomial.derivative P).eval a₀ * (v.val : ℤ)) : ℤ) :
        ZMod (p ^ m)) := by rw [aeval_intCast_eq]; dsimp [y]; push_cast; ring
  rw [hd_eq, stdAddChar_mul_left_eq hmul]; congr 1
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; congr 1
  rw [Polynomial.derivative_map, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (Int.castRingHom (ZMod p)) a₀).symm

private lemma sum_zmod_pow_split_top {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (P : Polynomial ℤ) :
    ∑ x : ZMod (p ^ m), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ) =
      (p : ℂ) * ∑ u ∈ Finset.univ.filter (fun u : ZMod (p ^ (m - 1)) ↦
        (Polynomial.derivative (P.map (Int.castRingHom (ZMod p)))).eval (u.val : ZMod p) = 0),
        (ZMod.stdAddChar (Polynomial.aeval (u.val : ZMod (p ^ m)) P) : ℂ) := by
  rw [sum_zmod_eq_of_mul (show p ^ m = p ^ (m - 1) * p by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)])]
  have hterm : ∀ u : ZMod (p ^ (m - 1)), ∑ v : ZMod p,
      (ZMod.stdAddChar (Polynomial.aeval
        (((u.val : ℤ) + ((p ^ (m - 1) : ℕ) : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ) =
      if (Polynomial.derivative (P.map (Int.castRingHom (ZMod p)))).eval (u.val : ZMod p) = 0
      then (p : ℂ) * (ZMod.stdAddChar (Polynomial.aeval (u.val : ZMod (p ^ m)) P) : ℂ)
      else 0 := fun u ↦ by
    have h1 : ∀ v : ZMod p, (ZMod.stdAddChar (Polynomial.aeval
        (((u.val : ℤ) + ((p ^ (m - 1) : ℕ) : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ) =
        (ZMod.stdAddChar (Polynomial.aeval (u.val : ZMod (p ^ m)) P) : ℂ) *
          (ZMod.stdAddChar (N := p) ((Polynomial.derivative
            (P.map (Int.castRingHom (ZMod p)))).eval (u.val : ZMod p) * v) : ℂ) := fun v ↦ by
      simpa only [Int.cast_natCast] using stdAddChar_aeval_add_pow_sub_one hm P (u.val : ℤ) v
    simp_rw [h1, ← Finset.mul_sum, ZMod.sum_stdAddChar_mul, mul_ite, mul_zero]
    split_ifs <;> [rw [mul_comm]; rfl]
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]

private lemma sum_zmod_pow_one_stdAddChar {p : ℕ} [Fact p.Prime] (P : Polynomial ℤ) :
    ∑ x : ZMod (p ^ 1), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ) =
      ∑ y : ZMod p, (ZMod.stdAddChar ((P.map (Int.castRingHom (ZMod p))).eval y) : ℂ) := by
  rw [sum_zmod_eq_of_mul (N := p ^ 1) (A := 1) (B := p) (by rw [pow_one, one_mul]),
    Fintype.sum_subsingleton _ (0 : ZMod 1)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hL : Polynomial.aeval
      ((((0 : ZMod 1).val : ℤ) + ((1 : ℕ) : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p ^ 1)) P =
      ((P.eval (v.val : ℤ) : ℤ) : ZMod (p ^ 1)) := by
    simp only [ZMod.val_zero, Nat.cast_zero, zero_add, Nat.cast_one, one_mul, aeval_intCast_eq]
  have hR : (P.map (Int.castRingHom (ZMod p))).eval v = ((P.eval (v.val : ℤ) : ℤ) : ZMod p) := by
    rw [Polynomial.eval_map]; conv_lhs => rw [← ZMod.natCast_zmod_val v, ← Int.cast_natCast]
    exact (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod p)) _).symm
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Nat.cast_pow, pow_one]

private lemma sum_stdAddChar_intPoly_pow_eq_zero_of_natDegree_eq_one
    {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (P : Polynomial ℤ)
    (hdeg1 : (P.map (Int.castRingHom (ZMod p))).natDegree = 1) :
    ∑ x : ZMod (p ^ m), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ) = 0 := by
  set P_p := P.map (Int.castRingHom (ZMod p))
  have hc1 : P_p.coeff 1 ≠ 0 := by
    rw [← hdeg1]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdeg1
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [sum_zmod_pow_one_stdAddChar]
    exact ExponentialSum.sum_addChar_poly_eq_zero_of_natDegree_eq_one
      (zmod_stdAddChar_ne_one p) hdeg1
  · rw [sum_zmod_pow_split_top hm2 P]
    have hderiv : Polynomial.derivative P_p = Polynomial.C (P_p.coeff 1) := by
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le]; simp
    rw [Finset.filter_false_of_mem fun u _ ↦ by rw [hderiv, Polynomial.eval_C]; exact hc1,
      Finset.sum_empty, mul_zero]

private lemma sum_zmod_pow_split_top_bound {p k m : ℕ} [Fact p.Prime] (hm2 : 2 ≤ m)
    (hmk : m ≤ k) (hkp : k < p) (P : Polynomial ℤ)
    (hdeg2 : 2 ≤ (P.map (Int.castRingHom (ZMod p))).natDegree)
    (hdegk : (P.map (Int.castRingHom (ZMod p))).natDegree ≤ k) :
    ‖∑ x : ZMod (p ^ m), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ)‖ ≤
      (((P.map (Int.castRingHom (ZMod p))).natDegree).factorial : ℝ) *
        (p : ℝ) ^ ((m : ℝ) * (1 - (k : ℝ)⁻¹)) := by
  set P_p := P.map (Int.castRingHom (ZMod p)); set D : ℕ := P_p.natDegree
  have hPp'_ne := derivative_map_zmod_ne_zero hdeg2 (lt_of_le_of_lt hdegk hkp)
  set S_u : Finset (ZMod (p ^ (m - 1))) := Finset.univ.filter
    fun u : ZMod (p ^ (m - 1)) ↦ (Polynomial.derivative P_p).eval (u.val : ZMod p) = 0
  have hcard_Su : S_u.card ≤ (D - 1) * p ^ (m - 2) := by
    have hmul : p ^ (m - 1) = p * p ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hcard_eq : S_u.card = ∑ x₀ : ZMod p, ∑ _z : ZMod (p ^ (m - 2)),
        if (Polynomial.derivative P_p).eval x₀ = 0 then 1 else 0 := by
      rw [Finset.card_filter, sum_zmod_eq_of_mul hmul]
      exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun z _ ↦ by
        rw [zmod_mul_val_eq_of_eq hmul]; simp
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← Finset.sum_mul,
      ← Finset.card_filter, mul_comm (p ^ (m - 2))] at hcard_eq
    rw [hcard_eq]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_card fun x₀ hx₀ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPp'_ne]; exact (Finset.mem_filter.mp hx₀).2
      ).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (Polynomial.natDegree_derivative_le P_p))))
  have hnorm_le : ‖∑ x : ZMod (p ^ m), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ)‖ ≤
      ((D - 1 : ℕ) : ℝ) * (p : ℝ) ^ (m - 1 : ℕ) := by
    rw [sum_zmod_pow_split_top hm2 P, norm_mul, Complex.norm_natCast]
    have hS : ‖∑ u ∈ S_u, (ZMod.stdAddChar (Polynomial.aeval (u.val : ZMod (p ^ m)) P) : ℂ)‖ ≤
        S_u.card := (norm_sum_le _ _).trans_eq (by simp [ZMod.stdAddChar_apply, Circle.norm_coe])
    refine (mul_le_mul_of_nonneg_left (hS.trans (Nat.cast_le.mpr hcard_Su))
      (Nat.cast_nonneg _)).trans_eq ?_
    push_cast; rw [mul_left_comm, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hexp_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) * (1 - (k : ℝ)⁻¹) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hm_div : (m : ℝ) * (k : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hk_pos]; exact Nat.cast_le.mpr hmk
    rw [Nat.cast_sub (by omega), Nat.cast_one]; nlinarith
  exact hnorm_le.trans (mul_le_mul
    (by exact_mod_cast (Nat.sub_le D 1).trans (Nat.self_le_factorial D))
    (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hp1 hexp_le)
    (by positivity) (by positivity))

private lemma factor_max_pow_poly {p lo hi N j₀ : ℕ} [Fact p.Prime] (hlohi : lo ≤ hi)
    (F : Polynomial ℤ) (hFN : F.natDegree ≤ N)
    (hlo : ∀ i ∈ Finset.Icc 1 N, (p : ℤ) ^ lo ∣ F.coeff i)
    (hj₀ : j₀ ∈ Finset.Icc 1 N) (hhi : ¬ (p : ℤ) ^ (hi + 1) ∣ F.coeff j₀) :
    ∃ (t : ℕ) (H : Polynomial ℤ), lo ≤ t ∧ t ≤ hi ∧
      (∀ i : ℕ, H.coeff i = if i ∈ Finset.Icc 1 N then F.coeff i / (p : ℤ) ^ t else 0) ∧
      F = Polynomial.C (F.coeff 0) + Polynomial.C ((p : ℤ) ^ t) * H ∧
      1 ≤ (H.map (Int.castRingHom (ZMod p))).natDegree ∧
      (H.map (Int.castRingHom (ZMod p))).natDegree ≤ N := by
  let S_pow : Finset ℕ := (Finset.range (hi + 2)).filter
    fun s ↦ ∀ i ∈ Finset.Icc 1 N, (p : ℤ) ^ s ∣ F.coeff i
  have hlo_mem : lo ∈ S_pow := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo⟩
  set t : ℕ := S_pow.sup id
  have ht_mem : t ∈ S_pow := by
    obtain ⟨s, hs_mem, hts⟩ := Finset.exists_mem_eq_sup S_pow ⟨lo, hlo_mem⟩ id
    change t = s at hts; rwa [hts]
  have ht_dvd : ∀ i ∈ Finset.Icc 1 N, (p : ℤ) ^ t ∣ F.coeff i := (Finset.mem_filter.mp ht_mem).2
  have ht_le : t ≤ hi := by_contra fun hgt ↦
    hhi ((pow_dvd_pow (p : ℤ) (by omega : hi + 1 ≤ t)).trans (ht_dvd j₀ hj₀))
  have hnot_t1 : ¬ ∀ i ∈ Finset.Icc 1 N, (p : ℤ) ^ (t + 1) ∣ F.coeff i := fun h ↦ by
    have := Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩ : t + 1 ∈ S_pow)
    change t + 1 ≤ t at this; omega
  push Not at hnot_t1; obtain ⟨j, hj_mem, hj_ndvd⟩ := hnot_t1
  set H : Polynomial ℤ := ∑ i ∈ Finset.Icc 1 N, Polynomial.monomial i (F.coeff i / (p : ℤ) ^ t)
  have hH_coeff : ∀ i : ℕ, H.coeff i = if i ∈ Finset.Icc 1 N then F.coeff i / (p : ℤ) ^ t else 0 :=
    coeff_sum_monomial (Finset.Icc 1 N) (fun i ↦ F.coeff i / (p : ℤ) ^ t)
  have hF_eq : F = Polynomial.C (F.coeff 0) + Polynomial.C ((p : ℤ) ^ t) * H := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, hH_coeff]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · simp only [hi0, ↓reduceIte, zero_add]; split_ifs with hmem
      · exact (Int.mul_ediv_cancel' (ht_dvd i hmem)).symm
      · rw [mul_zero]; refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hmem
        exact lt_of_le_of_lt hFN (hmem (by omega))
  have hH_coeff_j : (H.map (Int.castRingHom (ZMod p))).coeff j ≠ 0 := by
    simp only [Polynomial.coeff_map, hH_coeff, hj_mem, ↓reduceIte]; intro h0
    have hmul := mul_dvd_mul_left ((p : ℤ) ^ t) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
    rw [Int.mul_ediv_cancel' (ht_dvd j hj_mem), ← pow_succ] at hmul; exact hj_ndvd hmul
  exact ⟨t, H, Finset.le_sup (f := id) hlo_mem, ht_le, hH_coeff, hF_eq,
    (Finset.mem_Icc.mp hj_mem).1.trans (Polynomial.le_natDegree_of_ne_zero hH_coeff_j),
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      have hni : i ∉ Finset.Icc 1 N := fun hm ↦ by have := (Finset.mem_Icc.mp hm).2; omega
      simp only [Polynomial.coeff_map, hH_coeff, hni, ↓reduceIte, map_zero]⟩

private lemma exists_shifted_rescaled_poly {p : ℕ} [Fact p.Prime] (P : Polynomial ℤ)
    (x₀ : ZMod p) (hPp'_ne : Polynomial.derivative (P.map (Int.castRingHom (ZMod p))) ≠ 0)
    (hx₀ : (Polynomial.derivative (P.map (Int.castRingHom (ZMod p)))).eval x₀ = 0) :
    let r := (Polynomial.derivative (P.map (Int.castRingHom (ZMod p)))).rootMultiplicity x₀
    ∃ (t : ℕ) (c₀ : ℤ) (H : Polynomial ℤ), 2 ≤ t ∧ t ≤ r + 1 ∧
      1 ≤ (H.map (Int.castRingHom (ZMod p))).natDegree ∧
      (H.map (Int.castRingHom (ZMod p))).natDegree ≤ t ∧
      (∀ y : ℤ, P.eval ((x₀.val : ℤ) + (p : ℤ) * y) = c₀ + (p : ℤ) ^ t * H.eval y) := by
  intro r; set P_p := P.map (Int.castRingHom (ZMod p)); set P_p' := Polynomial.derivative P_p
  set Q₀ : Polynomial ℤ := P.taylor (x₀.val : ℤ)
  set Q₁ : Polynomial ℤ := Q₀.comp (Polynomial.C (p : ℤ) * Polynomial.X)
  have hQ₀_map : Q₀.map (Int.castRingHom (ZMod p)) = P_p.taylor x₀ := by
    rw [Polynomial.map_taylor]; congr 1; simp
  have hQ₀_c1 : (p : ℤ) ∣ Q₀.coeff 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; change (Int.castRingHom (ZMod p)) (Q₀.coeff 1) = 0
    rw [← Polynomial.coeff_map, hQ₀_map, Polynomial.taylor_coeff_one]; exact hx₀
  have hr_pos : 1 ≤ r := (Polynomial.rootMultiplicity_pos hPp'_ne).mpr hx₀
  have hQ₀_cr1 : ¬ (p : ℤ) ∣ Q₀.coeff (r + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod p)) (Q₀.coeff (r + 1)) ≠ 0
    rw [← Polynomial.coeff_map, hQ₀_map]; intro hc0
    have hderiv_taylor : Polynomial.derivative (P_p.taylor x₀) = P_p'.taylor x₀ := by
      rw [Polynomial.taylor_apply, Polynomial.derivative_comp, Polynomial.derivative_X_add_C,
        one_mul]; rfl
    have hcoeff_r : (P_p'.taylor x₀).coeff r =
        (P_p.taylor x₀).coeff (r + 1) * ((r + 1 : ℕ) : ZMod p) := by
      rw [← hderiv_taylor, Polynomial.coeff_derivative]; push_cast; rfl
    have hne : (P_p'.taylor x₀).coeff r ≠ 0 := by
      have ht_ne : P_p'.taylor x₀ ≠ 0 := mt (Polynomial.taylor_eq_zero x₀ P_p').mp hPp'_ne
      have hnt := Polynomial.natTrailingDegree_taylor P_p' x₀
      change (P_p'.taylor x₀).natTrailingDegree = r at hnt
      rw [← hnt]; exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr ht_ne
    rw [hc0, zero_mul] at hcoeff_r; exact hne hcoeff_r
  have hQ₁_coeff : ∀ i : ℕ, Q₁.coeff i = Q₀.coeff i * (p : ℤ) ^ i := coeff_comp_C_mul_X Q₀ (p : ℤ)
  have hQ₁_dvd2 : ∀ i ∈ Finset.Icc 1 Q₁.natDegree, (p : ℤ) ^ 2 ∣ Q₁.coeff i := fun i hi ↦ by
    rw [hQ₁_coeff i]; rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hi2
    · rw [pow_one, sq]; exact mul_dvd_mul_right hQ₀_c1 _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hi2) _
  have hpZ_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hQ₁_ndvd : ¬ (p : ℤ) ^ (r + 2) ∣ Q₁.coeff (r + 1) := by
    rw [hQ₁_coeff (r + 1), show (p : ℤ) ^ (r + 2) = (p : ℤ) * (p : ℤ) ^ (r + 1) by rw [← pow_succ']]
    intro hdiv; rw [mul_comm (Q₀.coeff (r + 1)), mul_comm (p : ℤ),
      mul_dvd_mul_iff_left (pow_ne_zero (r + 1) hpZ_ne)] at hdiv
    exact hQ₀_cr1 hdiv
  obtain ⟨t, H, ht2, ht_le, hH_coeff, hQ₁_eq, hH_deg_ge, _⟩ :=
    factor_max_pow_poly (show 2 ≤ r + 1 by omega) Q₁ le_rfl hQ₁_dvd2
      (Finset.mem_Icc.mpr ⟨by omega,
        Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hQ₁_ndvd (h0 ▸ dvd_zero _)⟩) hQ₁_ndvd
  have hH_deg_le : (H.map (Int.castRingHom (ZMod p))).natDegree ≤ t :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [Polynomial.coeff_map, hH_coeff]; split_ifs with hmem
      · rw [hQ₁_coeff i, show (p : ℤ) ^ i = (p : ℤ) ^ (i - t) * (p : ℤ) ^ t by
            rw [← pow_add, Nat.sub_add_cancel (by omega)],
          ← mul_assoc, Int.mul_ediv_cancel _ (pow_ne_zero t hpZ_ne)]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
          (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _)
      · simp
  refine ⟨t, Q₁.coeff 0, H, ht2, ht_le, hH_deg_ge, hH_deg_le, fun y ↦ ?_⟩
  rw [show P.eval ((x₀.val : ℤ) + (p : ℤ) * y) = Q₁.eval y by
    simp only [Q₁, Q₀, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.taylor_eval, add_comm ((p : ℤ) * y)]]
  conv_lhs => rw [hQ₁_eq]; simp

private lemma norm_sum_zmod_pow_rescale {M₁ M₂ A B C : ℕ} [NeZero M₁] [NeZero M₂]
    [NeZero A] [NeZero B] (hM₁ : M₁ = A * B) (hM₂ : M₂ = C * A)
    (H : Polynomial ℤ) (c₀ : ℤ) :
    ‖∑ y : ZMod M₁, (ZMod.stdAddChar (N := M₂)
      ((c₀ : ZMod M₂) + (((C : ℤ) * H.eval (y.val : ℤ) : ℤ) : ZMod M₂)) : ℂ)‖ =
      (B : ℝ) * ‖∑ z : ZMod A, (ZMod.stdAddChar (Polynomial.aeval z H) : ℂ)‖ := by
  have : NeZero C := ⟨fun h0 ↦ NeZero.ne M₂ (by simp [hM₂, h0])⟩
  have hsum : ∑ y : ZMod M₁, (ZMod.stdAddChar (N := M₂)
        ((c₀ : ZMod M₂) + (((C : ℤ) * H.eval (y.val : ℤ) : ℤ) : ZMod M₂)) : ℂ) =
      (ZMod.stdAddChar (c₀ : ZMod M₂) : ℂ) * ((B : ℂ) *
        ∑ z : ZMod A, (ZMod.stdAddChar (Polynomial.aeval z H) : ℂ)) := by
    simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]; congr 1
    rw [sum_zmod_eq_of_mul hM₁]
    have hterm : ∀ (z : ZMod A) (w : ZMod B),
        (ZMod.stdAddChar (N := M₂) (((C : ℤ) * H.eval
          ((((z.val : ℤ) + (A : ℤ) * (w.val : ℤ) : ℤ) : ZMod M₁).val : ℤ) : ℤ) : ZMod M₂) : ℂ) =
        (ZMod.stdAddChar (Polynomial.aeval z H) : ℂ) := fun z w ↦ by
      set y₀ : ZMod M₁ := (((z.val : ℤ) + (A : ℤ) * (w.val : ℤ) : ℤ) : ZMod M₁)
      have hy₀_mod : ((y₀.val : ℤ) : ZMod A) = z := by
        rw [show (y₀.val : ℤ) = (z.val : ℤ) + (A : ℤ) * (w.val : ℤ) from
          by dsimp [y₀]; exact_mod_cast zmod_mul_val_eq_of_eq hM₁ z w]; push_cast; simp
      have hH_mod : ((H.eval (y₀.val : ℤ) : ℤ) : ZMod A) = ((H.eval (z.val : ℤ) : ℤ) : ZMod A) := by
        have hev : ∀ t : ℤ, ((H.eval t : ℤ) : ZMod A) =
            (H.map (Int.castRingHom (ZMod A))).eval (t : ZMod A) := fun t ↦ by
          rw [Polynomial.eval_map]
          exact Polynomial.hom_eval₂ H (RingHom.id ℤ) (Int.castRingHom (ZMod A)) t
        rw [hev, hev, hy₀_mod, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hpow_mod : (((C : ℤ) * H.eval (y₀.val : ℤ) : ℤ) : ZMod M₂) =
          (((C : ℤ) * H.eval (z.val : ℤ) : ℤ) : ZMod M₂) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by
          rw [hM₂, Nat.cast_mul, ← mul_sub]
          exact mul_dvd_mul_left (C : ℤ) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hH_mod))
      rw [hpow_mod, stdAddChar_mul_left_eq hM₂, ← Int.cast_natCast z.val, ← aeval_intCast_eq]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, norm_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    Complex.norm_natCast]

private lemma sum_fiber_nonroot_eq_zero {p m : ℕ} [Fact p.Prime] (hm : 3 ≤ m)
    (P : Polynomial ℤ) {x₀ : ZMod p}
    (hx₀ : (Polynomial.derivative (P.map (Int.castRingHom (ZMod p)))).eval x₀ ≠ 0) :
    ∑ y : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (Polynomial.aeval
      (((x₀.val : ℤ) + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ) = 0 := by
  have hmul_sub : p ^ (m - 1) = p ^ (m - 2) * p := by
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  rw [sum_zmod_eq_of_mul hmul_sub]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  set a₀ : ℤ := (x₀.val : ℤ) + (p : ℤ) * (u.val : ℤ)
  have ha₀_mod : (a₀ : ZMod p) = x₀ := by dsimp [a₀]; push_cast; simp
  have hev : ∀ v : ZMod p,
      (ZMod.stdAddChar (Polynomial.aeval (((x₀.val : ℤ) + (p : ℤ) *
        ((((u.val : ℤ) + ((p ^ (m - 2) : ℕ) : ℤ) * (v.val : ℤ) : ℤ) :
          ZMod (p ^ (m - 1))).val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ) =
      (ZMod.stdAddChar (Polynomial.aeval (a₀ : ZMod (p ^ m)) P) : ℂ) *
        (ZMod.stdAddChar (N := p) ((Polynomial.derivative
          (P.map (Int.castRingHom (ZMod p)))).eval x₀ * v) : ℂ) := fun v ↦ by
    have hy_val : ((((u.val : ℤ) + ((p ^ (m - 2) : ℕ) : ℤ) * (v.val : ℤ) : ℤ) :
        ZMod (p ^ (m - 1))).val : ℤ) = (u.val : ℤ) + ((p ^ (m - 2) : ℕ) : ℤ) * (v.val : ℤ) := by
      exact_mod_cast zmod_mul_val_eq_of_eq hmul_sub u v
    rw [hy_val, show (x₀.val : ℤ) + (p : ℤ) *
        ((u.val : ℤ) + ((p ^ (m - 2) : ℕ) : ℤ) * (v.val : ℤ)) =
        a₀ + ((p ^ (m - 1) : ℕ) : ℤ) * (v.val : ℤ) by
      dsimp [a₀]; rw [mul_add, ← add_assoc, ← mul_assoc, ← pow_succ',
        show m - 2 + 1 = m - 1 by omega]]
    simpa only [ha₀_mod] using stdAddChar_aeval_add_pow_sub_one (by omega) P a₀ v
  simp_rw [hev, ← Finset.mul_sum, ZMod.sum_stdAddChar_mul, ite_eq_right hx₀, mul_zero]

private lemma norm_sum_stdAddChar_intPoly_pow_le_sharp
    {p k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hkp : k < p) (P : Polynomial ℤ)
    (hdeg1 : 1 ≤ (P.map (Int.castRingHom (ZMod p))).natDegree)
    (hdeg2 : (P.map (Int.castRingHom (ZMod p))).natDegree ≤ k) :
    ‖∑ x : ZMod (p ^ m), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ)‖ ≤
      (((P.map (Int.castRingHom (ZMod p))).natDegree).factorial : ℝ) *
        (p : ℝ) ^ ((m : ℝ) * (1 - (k : ℝ)⁻¹)) := by
  induction m using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    set P_p := P.map (Int.castRingHom (ZMod p)); set D : ℕ := P_p.natDegree
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    rcases eq_or_lt_of_le hdeg1 with hD1 | hD2
    · rw [sum_stdAddChar_intPoly_pow_eq_zero_of_natDegree_eq_one hm P hD1.symm, norm_zero]
      positivity
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hweil : ‖∑ x : ZMod (p ^ 1), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ)‖ ≤
          ((D : ℝ) - 1) * Real.sqrt p := by
        rw [sum_zmod_pow_one_stdAddChar]
        have hbw := ExponentialSum.norm_sum_addChar_poly_le_of_lt p (zmod_stdAddChar_ne_one p)
          hdeg1 (lt_of_le_of_lt hdeg2 hkp)
        rwa [ZMod.card] at hbw
      have hsqrt_le : Real.sqrt p ≤ (p : ℝ) ^ (((1 : ℕ) : ℝ) * (1 - (k : ℝ)⁻¹)) := by
        rw [Real.sqrt_eq_rpow, Nat.cast_one, one_mul]
        refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        have : (k : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk2
        linarith
      exact hweil.trans (mul_le_mul (by
        have : (D : ℝ) ≤ (D.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial D
        linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity))
    rcases le_or_gt m k with hmk | hkm
    · exact sum_zmod_pow_split_top_bound hm2 hmk hkp P hD2 hdeg2
    · have hPp'_ne := derivative_map_zmod_ne_zero hD2 (lt_of_le_of_lt hdeg2 hkp)
      have hPp'_deg := Polynomial.natDegree_derivative_le P_p
      rw [sum_zmod_eq_of_mul (show p ^ m = p * p ^ (m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)])]
      set R : Finset (ZMod p) :=
        Finset.univ.filter fun x₀ : ZMod p ↦ (Polynomial.derivative P_p).eval x₀ = 0
      have hsplit_R : (∑ x₀ : ZMod p, ∑ y : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (Polynomial.aeval
            (((x₀.val : ℤ) + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ)) =
          ∑ x₀ ∈ R, ∑ y : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (Polynomial.aeval
            (((x₀.val : ℤ) + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
        have hzero : ∑ x₀ ∈ Finset.univ.filter (· ∉ R), ∑ y : ZMod (p ^ (m - 1)),
            (ZMod.stdAddChar (Polynomial.aeval
              (((x₀.val : ℤ) + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ) = 0 :=
          Finset.sum_eq_zero fun x₀ hx₀ ↦ sum_fiber_nonroot_eq_zero (by omega) P (by
            have h := (Finset.mem_filter.mp hx₀).2
            dsimp [R] at h; rwa [Finset.mem_filter, and_iff_right (Finset.mem_univ _)] at h)
        rw [hzero, add_zero]; congr 1; ext x₀; simp
      rw [hsplit_R]
      have hR_sub : R ⊆ (Polynomial.derivative P_p).roots.toFinset := fun x₀ hx₀ ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPp'_ne]; exact (Finset.mem_filter.mp hx₀).2
      have hR_card_le : R.card ≤ D - 1 := (Finset.card_le_card hR_sub).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hPp'_deg))
      have hroot_bound : ∀ x₀ ∈ R, ‖∑ y : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (Polynomial.aeval
          (((x₀.val : ℤ) + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ)‖ ≤
          ((((Polynomial.derivative P_p).rootMultiplicity x₀ + 1 : ℕ).factorial : ℝ)) *
            (p : ℝ) ^ ((m : ℝ) * (1 - (k : ℝ)⁻¹)) := by
        intro x₀ hx₀
        obtain ⟨t, c₀, H, ht2, ht_le, hH1, hHt, hrel⟩ :=
          exists_shifted_rescaled_poly P x₀ hPp'_ne (Finset.mem_filter.mp hx₀).2
        set r := (Polynomial.derivative P_p).rootMultiplicity x₀
        have hr_le : r ≤ D - 1 := by
          dsimp [r]; rw [← Polynomial.count_roots]
          exact (Multiset.count_le_card x₀ _).trans ((Polynomial.card_roots' _).trans hPp'_deg)
        have htm : t < m := by omega
        have hih := ih (m - t) (by omega) (by omega) H hH1 (hHt.trans (ht_le.trans (by omega)))
        have hpow_le : (p : ℝ) ^ (t - 1 : ℕ) * (p : ℝ) ^ (((m - t : ℕ) : ℝ) * (1 - (k : ℝ)⁻¹)) ≤
            (p : ℝ) ^ ((m : ℝ) * (1 - (k : ℝ)⁻¹)) := by
          rw [← Real.rpow_natCast (p : ℝ) (t - 1), ← Real.rpow_add (by positivity)]
          refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have htk_le : (t : ℝ) * (k : ℝ)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hk_pos]; exact Nat.cast_le.mpr (by omega)
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub htm.le, Nat.cast_one]; nlinarith
        have hsum_rel : ∀ y : ZMod (p ^ (m - 1)),
            Polynomial.aeval (((x₀.val : ℤ) + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ m)) P =
              (c₀ : ZMod (p ^ m)) +
                ((((p ^ t : ℕ) : ℤ) * H.eval (y.val : ℤ) : ℤ) : ZMod (p ^ m)) := fun y ↦ by
          rw [aeval_intCast_eq, hrel (y.val : ℤ)]; push_cast; rfl
        simp_rw [hsum_rel]
        rw [norm_sum_zmod_pow_rescale (A := p ^ (m - t)) (B := p ^ (t - 1)) (C := p ^ t)
          (by rw [← pow_add, show m - t + (t - 1) = m - 1 by omega])
          (by rw [← pow_add, Nat.add_sub_cancel' htm.le]) H c₀, Nat.cast_pow]
        refine (mul_le_mul_of_nonneg_left hih (by positivity)).trans ?_
        rw [← mul_assoc, mul_comm ((p : ℝ) ^ (t - 1 : ℕ)), mul_assoc]
        exact mul_le_mul (by exact_mod_cast Nat.factorial_le (hHt.trans ht_le))
          hpow_le (by positivity) (by positivity)
      rcases Nat.lt_trichotomy R.card 1 with hR0 | hR1 | hR2
      · rw [Finset.card_eq_zero.mp (by omega : R.card = 0), Finset.sum_empty, norm_zero]; positivity
      · obtain ⟨x₀, hRx⟩ := Finset.card_eq_one.mp hR1; rw [hRx, Finset.sum_singleton]
        have hr_le : (Polynomial.derivative P_p).rootMultiplicity x₀ + 1 ≤ D := by
          have : (Polynomial.derivative P_p).rootMultiplicity x₀ ≤ D - 1 := by
            rw [← Polynomial.count_roots]
            exact (Multiset.count_le_card x₀ _).trans ((Polynomial.card_roots' _).trans hPp'_deg)
          omega
        exact (hroot_bound x₀ (hRx ▸ Finset.mem_singleton_self x₀)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hr_le) (by positivity))
      · have hterm_le : ∀ x₀ ∈ R, ‖∑ y : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (Polynomial.aeval
            (((x₀.val : ℤ) + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ m)) P) : ℂ)‖ ≤
            ((D - 1).factorial : ℝ) * (p : ℝ) ^ ((m : ℝ) * (1 - (k : ℝ)⁻¹)) := fun x₀ hx₀ ↦ by
          obtain ⟨x₁, hx₁, hne⟩ : ∃ x₁ ∈ R, x₁ ≠ x₀ := by
            by_contra hno; push Not at hno
            have := Finset.card_le_card (fun z hz ↦ Finset.mem_singleton.mpr (hno z hz) : R ⊆ {x₀})
            simp at this; omega
          have hcnt1 : 1 ≤ (Polynomial.derivative P_p).roots.count x₁ :=
            Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hR_sub hx₁))
          have hsum_cnt : (Polynomial.derivative P_p).rootMultiplicity x₀ + 1 ≤ D - 1 := by
            rw [← Polynomial.count_roots]
            have h1 := multiset_count_add_count_le_card (Polynomial.derivative P_p).roots hne.symm
            have h2 := (Polynomial.card_roots' (Polynomial.derivative P_p)).trans hPp'_deg; omega
          exact (hroot_bound x₀ hx₀).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.factorial_le hsum_cnt) (by positivity))
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hR_card_le.trans (Nat.sub_le D 1) : (R.card : ℝ) ≤ D)
          (by positivity)) (by positivity)).trans_eq ?_
        congr 1; exact_mod_cast Nat.mul_factorial_pred (show D ≠ 0 by dsimp [D]; omega)

/-- **Vaughan--Hua Prime-Power Exponential Sum Bound for Integer Polynomials**: for a prime $p$,
integers $m \ge 1$ and $k < p$, and an integer polynomial $P \in \mathbb{Z}[X]$ whose reduction
modulo $p$ has degree $1 \le \deg(P \bmod p) \le k$,
$$
  \left\| \sum_{x \in \mathbb{Z}/p^m\mathbb{Z}} e_{p^m}\bigl(P(x)\bigr) \right\|
    \le k! \, p^{m (1 - 1 / k)}.
$$ -/
theorem norm_sum_stdAddChar_intPoly_pow_le
    {p k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hkp : k < p) (P : Polynomial ℤ)
    (hdeg1 : 1 ≤ (P.map (Int.castRingHom (ZMod p))).natDegree)
    (hdeg2 : (P.map (Int.castRingHom (ZMod p))).natDegree ≤ k) :
    ‖∑ x : ZMod (p ^ m), (ZMod.stdAddChar (Polynomial.aeval x P) : ℂ)‖ ≤
      (k.factorial : ℝ) * (p : ℝ) ^ ((m : ℝ) * (1 - (k : ℝ)⁻¹)) :=
  (norm_sum_stdAddChar_intPoly_pow_le_sharp hm hkp P hdeg1 hdeg2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hdeg2) (by positivity))

/-- **Vaughan--Hua Prime-Power Polynomial Exponential Sum Bound**: for a prime $p$, integers
$m \ge 1$ and $k < p$, and any polynomial $P \in (\mathbb{Z}/p^m\mathbb{Z})[X]$ of degree at most
$k$ having at least one nonzero non-constant coefficient $P_j \neq 0$ ($1 \le j \le k$),
$$
  \left\| \sum_{x \in \mathbb{Z}/p^m\mathbb{Z}} e_{p^m}\bigl(P(x)\bigr) \right\|
    \le k! \, p^{m - 1 / k}.
$$ -/
theorem norm_sum_stdAddChar_poly_le
    {p k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hkp : k < p)
    (P : Polynomial (ZMod (p ^ m))) (hdeg : P.natDegree ≤ k)
    (hne : ∃ j ∈ Finset.Icc 1 k, P.coeff j ≠ 0) :
    ‖∑ x : ZMod (p ^ m), (ZMod.stdAddChar (P.eval x) : ℂ)‖ ≤
      (k.factorial : ℝ) * (p : ℝ) ^ ((m : ℝ) - (k : ℝ)⁻¹) := by
  obtain ⟨j₀, hj₀, hcj₀⟩ := hne
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hj₀).1.trans (Finset.mem_Icc.mp hj₀).2
  set P_Z : Polynomial ℤ := ∑ i ∈ Finset.range (k + 1),
    Polynomial.monomial i ((P.coeff i).val : ℤ)
  have hPZ_coeff : ∀ i : ℕ, P_Z.coeff i = if i ≤ k then ((P.coeff i).val : ℤ) else 0 := fun i ↦ by
    simp only [P_Z, coeff_sum_monomial, Finset.mem_range, Nat.lt_succ_iff]
  have hPZ_deg : P_Z.natDegree ≤ k := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    simp only [hPZ_coeff, show ¬ i ≤ k by omega, ↓reduceIte]
  have hPZ_map : P_Z.map (Int.castRingHom (ZMod (p ^ m))) = P := by
    ext i; rw [Polynomial.coeff_map, hPZ_coeff]; split_ifs with h
    · simp
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]
  have hndvd_m : ¬ (p : ℤ) ^ (m - 1 + 1) ∣ P_Z.coeff j₀ := by
    have hj₀_le : j₀ ≤ k := (Finset.mem_Icc.mp hj₀).2
    rw [Nat.sub_add_cancel hm]; simp only [hPZ_coeff, hj₀_le, ↓reduceIte]; intro hdvd
    have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd ((P.coeff j₀).val : ℤ) (p ^ m)).mpr
      (by exact_mod_cast hdvd)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hmod; exact hcj₀ hmod
  obtain ⟨ℓ, H, -, hℓ_le, -, hPZ_eq, hH_deg_ge, hH_deg_le⟩ :=
    factor_max_pow_poly (Nat.zero_le (m - 1)) P_Z hPZ_deg (fun j _ ↦ by simp) hj₀ hndvd_m
  have hℓ_lt : ℓ < m := by omega
  have hPeval : ∀ x : ZMod (p ^ m), P.eval x = (P_Z.coeff 0 : ZMod (p ^ m)) +
      ((((p ^ ℓ : ℕ) : ℤ) * H.eval (x.val : ℤ) : ℤ) : ZMod (p ^ m)) := fun x ↦ by
    have h1 : (P_Z.map (Int.castRingHom (ZMod (p ^ m)))).eval x =
        ((P_Z.eval (x.val : ℤ) : ℤ) : ZMod (p ^ m)) := by
      rw [Polynomial.eval_map]; conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast]
      exact (Polynomial.hom_eval₂ P_Z (RingHom.id ℤ)
        (Int.castRingHom (ZMod (p ^ m))) (x.val : ℤ)).symm
    rw [← hPZ_map, h1, ← Int.cast_add]; congr 1
    conv_lhs => rw [hPZ_eq, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C]
    simp only [Nat.cast_pow]
  simp_rw [hPeval]
  rw [norm_sum_zmod_pow_rescale (A := p ^ (m - ℓ)) (B := p ^ ℓ) (C := p ^ ℓ)
    (by rw [← pow_add, Nat.sub_add_cancel hℓ_lt.le])
    (by rw [mul_comm, ← pow_add, Nat.sub_add_cancel hℓ_lt.le]) H (P_Z.coeff 0), Nat.cast_pow]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hmℓ : 1 ≤ m - ℓ := by omega
  have hpow_le : (p : ℝ) ^ ℓ * (p : ℝ) ^ (((m - ℓ : ℕ) : ℝ) * (1 - (k : ℝ)⁻¹)) ≤
      (p : ℝ) ^ ((m : ℝ) - (k : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast (p : ℝ) ℓ, ← Real.rpow_add (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hmℓ_real : (1 : ℝ) ≤ ((m - ℓ : ℕ) : ℝ) := Nat.one_le_cast.mpr hmℓ
    have hinv_nonneg : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
    rw [Nat.cast_sub hℓ_lt.le] at hmℓ_real ⊢; nlinarith
  refine (mul_le_mul_of_nonneg_left
    (norm_sum_stdAddChar_intPoly_pow_le hmℓ hkp H hH_deg_ge hH_deg_le) (by positivity)).trans ?_
  rw [← mul_assoc, mul_comm ((p : ℝ) ^ ℓ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- **Vaughan--Hua Prime-Power Bound for Exact-Degree Polynomials**: for a prime $p$, integers
$m \ge 1$ and $1 \le k < p$, and any polynomial $P \in (\mathbb{Z}/p^m\mathbb{Z})[X]$ of exact
degree $\deg P = k$,
$$
  \left\| \sum_{x \in \mathbb{Z}/p^m\mathbb{Z}} e_{p^m}\bigl(P(x)\bigr) \right\|
    \le k! \, p^{m - 1 / k}.
$$ -/
theorem norm_sum_stdAddChar_poly_eq_deg_le
    {p k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkp : k < p)
    (P : Polynomial (ZMod (p ^ m))) (hdeg : P.natDegree = k) :
    ‖∑ x : ZMod (p ^ m), (ZMod.stdAddChar (P.eval x) : ℂ)‖ ≤
      (k.factorial : ℝ) * (p : ℝ) ^ ((m : ℝ) - (k : ℝ)⁻¹) :=
  norm_sum_stdAddChar_poly_le hm hkp P hdeg.le ⟨k, Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩,
    by rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdeg; omega⟩

end HuaVaughanPrimePower

end ZMod

/-! ### 4. Non-vacuity and sharpness witnesses -/

namespace ExponentialSum

section Witnesses

/-- Non-vacuity witness for `ExponentialSum.norm_sum_addChar_poly_le` over $\mathbb{Z}/5\mathbb{Z}$
with $P(X) = X^3 + X$. -/
theorem nonvacuity_weil_poly_mod_five :
    let P : (ZMod 5)[X] := Polynomial.X ^ 3 + Polynomial.X
    1 ≤ P.natDegree ∧ ¬ 5 ∣ P.natDegree ∧
      ‖∑ x : ZMod 5, (ZMod.stdAddChar (P.eval x) : ℂ)‖ ≤ 2 * Real.sqrt 5 := by
  dsimp only; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set P : (ZMod 5)[X] := Polynomial.X ^ 3 + Polynomial.X
  have hdeg : P.natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hbound := norm_sum_addChar_poly_le 5 (ZMod.zmod_stdAddChar_ne_one 5) (P := P)
    (by omega) (by rw [hdeg]; decide)
  rw [hdeg, ZMod.card] at hbound; norm_num at hbound
  exact ⟨by omega, by rw [hdeg]; decide, hbound⟩

/-- Non-vacuity witness for `ExponentialSum.norm_sum_addChar_poly_le` over $\mathbb{F}_9$
(`GaloisField 3 2`) with $P(X) = X^2 + X$ and $\psi = \mathrm{traceAddChar}\ 3\ \mathbb{F}_9$. -/
theorem nonvacuity_weil_poly_galoisField_nine :
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    let P : (GaloisField 3 2)[X] := Polynomial.X ^ 2 + Polynomial.X
    (FiniteField.traceAddChar 3 (GaloisField 3 2)) ≠ 1 ∧
      ‖∑ x : GaloisField 3 2, (FiniteField.traceAddChar 3 (GaloisField 3 2) (P.eval x) : ℂ)‖ ≤
        3 := by
  dsimp only; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  set P : (GaloisField 3 2)[X] := Polynomial.X ^ 2 + Polynomial.X
  have hψ : FiniteField.traceAddChar 3 (GaloisField 3 2) ≠ 1 := by
    simpa [AddChar.mulShift_one] using
      FiniteField.isPrimitive_traceAddChar 3 (GaloisField 3 2) one_ne_zero
  have hdeg : P.natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    have h := GaloisField.card 3 2 (by norm_num); rwa [← Nat.card_eq_fintype_card]
  have hbound := norm_sum_addChar_poly_le_of_lt 3 hψ (P := P) (by omega) (by omega)
  rw [hdeg, hcard, show Real.sqrt (9 : ℕ) = 3 by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hbound
  exact ⟨hψ, hbound.trans_eq (by norm_num)⟩

/-- Hypothesis-sharpness counterexample for `ExponentialSum.norm_sum_addChar_poly_le` when
$p \mid \deg P$: over $\mathbb{Z}/2\mathbb{Z}$, $P(X) = X^2 - X$ vanishes identically, so
the sum equals $2 > (2 - 1)\sqrt{2}$. -/
theorem counterexample_weil_poly_p_dvd_deg :
    let P : (ZMod 2)[X] := Polynomial.X ^ 2 - Polynomial.X
    P.natDegree = 2 ∧ 2 ∣ P.natDegree ∧ (ZMod.stdAddChar (N := 2)) ≠ 1 ∧
      ((P.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card (ZMod 2)) <
        ‖∑ x : ZMod 2, (ZMod.stdAddChar (P.eval x) : ℂ)‖ := by
  dsimp only; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set P : (ZMod 2)[X] := Polynomial.X ^ 2 - Polynomial.X
  have hdeg : P.natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have heval : ∀ x : ZMod 2, P.eval x = 0 := fun x ↦ by
    rcases (by fin_cases x <;> [left; right] <;> rfl : x = 0 ∨ x = 1) with rfl | rfl <;>
      (dsimp [P]; simp)
  have hsum : ‖∑ x : ZMod 2, (ZMod.stdAddChar (P.eval x) : ℂ)‖ = 2 := by
    simp [heval, Finset.card_univ, ZMod.card]
  refine ⟨hdeg, by rw [hdeg], ZMod.zmod_stdAddChar_ne_one 2, ?_⟩
  rw [hdeg, hsum]; norm_num

end Witnesses

end ExponentialSum

namespace ZMod

section Witnesses

/-- Non-vacuity witness for `ZMod.sum_norm_indicatorFourierSum_image_range_le` at composite
modulus $M = 6$ with $a = 1$, $d = 5$ (`5 * 5 = 1`), and $L = 3$. -/
theorem nonvacuity_indicatorFourierSum_mod_six :
    IsUnit (5 : ZMod 6) ∧
      ∑ ξ : ZMod 6, ‖indicatorFourierSum
        ((Finset.range 3).image (fun k : ℕ ↦ (1 : ZMod 6) + (k : ZMod 6) * 5)) ξ‖ ≤
        4 * (6 : ℝ) * Real.log 6 := by
  have hu : IsUnit (5 : ZMod 6) := (⟨5, 5, by decide, by decide⟩ : (ZMod 6)ˣ).isUnit
  exact ⟨hu, sum_norm_indicatorFourierSum_image_range_le (by omega) 1 hu 3⟩

/-- Non-vacuity witness for `ZMod.norm_sum_stdAddChar_poly_le` and
`ZMod.norm_sum_stdAddChar_poly_eq_deg_le` over $\mathbb{Z}/5^2\mathbb{Z}$ with
$P(X) = X^3 + 5 X^2 + X$. -/
theorem nonvacuity_hua_vaughan_mod_twentyfive :
    let P : (ZMod (5 ^ 2))[X] :=
      Polynomial.X ^ 3 + Polynomial.C (5 : ZMod (5 ^ 2)) * Polynomial.X ^ 2 + Polynomial.X
    P.natDegree = 3 ∧
      ‖∑ x : ZMod (5 ^ 2), (ZMod.stdAddChar (P.eval x) : ℂ)‖ ≤
        ((3 : ℕ).factorial : ℝ) * (5 : ℝ) ^ ((2 : ℝ) - (3 : ℝ)⁻¹) := by
  dsimp only; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Nontrivial (ZMod (5 ^ 2)) := ⟨⟨0, 1, by decide⟩⟩
  set P : (ZMod (5 ^ 2))[X] :=
    Polynomial.X ^ 3 + Polynomial.C (5 : ZMod (5 ^ 2)) * Polynomial.X ^ 2 + Polynomial.X
  have hdeg12 : (Polynomial.X ^ 3 +
      Polynomial.C (5 : ZMod (5 ^ 2)) * Polynomial.X ^ 2).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)), Polynomial.natDegree_X_pow]
  have hdeg : P.natDegree = 3 :=
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg12]; simp)).trans hdeg12
  exact ⟨hdeg, norm_sum_stdAddChar_poly_eq_deg_le (p := 5) (k := 3) (m := 2)
    (by omega) (by omega) (by omega) P hdeg⟩

end Witnesses

end ZMod
