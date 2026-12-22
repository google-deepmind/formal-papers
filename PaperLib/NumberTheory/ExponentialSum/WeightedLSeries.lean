module

public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.LSeries.MonicPolynomial

/-!
# Weighted Mixed Character $L$-Series and Lagrange-Interpolation Polynomiality

This module defines the completely multiplicative polynomial weight attached to a multiplicative
character $\chi$, a finite root locus $A \subseteq \mathbb{Z}/p\mathbb{Z}$ with prime-power
exponents $e : \mathbb{Z}/p\mathbb{Z} \to \mathbb{N}$, and an additive frequency $b \in
\mathbb{Z}/p\mathbb{Z}$, and establishes Lagrange-interpolation vanishing of its formal $L$-series
coefficients above degree $|A|$ (and at degree $|A|$ when $b = 0$).

## Main declarations

- `ZMod.weightedMixedWeight`, `ZMod.weightedMixedWeight_def`, `ZMod.weightedMixedWeight_one`,
  `ZMod.weightedMixedWeight_mul`: completely multiplicative weight on monic polynomials over
  $\mathbb{Z}/p\mathbb{Z}$ attached to $(\chi, A, e, b)$.
- `ZMod.weightedMixedLSeries`, `ZMod.weightedMixedLSeries_def`,
  `ZMod.coeff_zero_weightedMixedLSeries`, `ZMod.coeff_one_weightedMixedLSeries`,
  `ZMod.weightedMixedLSeries_eq_seqZeta`,
  `ZMod.coeff_weightedMixedLSeries_eq_zero_of_exists_not_dvd`,
  `ZMod.coeff_weightedMixedLSeries_eq_zero`: formal generating $L$-series, Euler-product
  (`PowerSeries.seqZeta`) representation, and Lagrange-interpolation vanishing.
- `ZMod.weightedMixedLPoly`, `ZMod.weightedMixedLPoly_def`, `ZMod.coeff_weightedMixedLPoly`,
  `ZMod.natDegree_weightedMixedLPoly_le`, `ZMod.coe_weightedMixedLPoly_eq_of_exists_not_dvd`,
  `ZMod.coe_weightedMixedLPoly_zero_eq_of_exists_not_dvd`, `ZMod.coe_weightedMixedLPoly_eq`,
  `ZMod.coe_weightedMixedLPoly_zero_eq`: polynomial truncation and exact coercion to
  `ZMod.weightedMixedLSeries`.

## References

* Zhixiong Chen, Ana I. Gómez, Domingo Gómez-Pérez, Andrew Tirkel, *Correlation, Linear
  Complexity, Maximum order Complexity on Families of binary Sequences*, arXiv:2107.11840 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset
open scoped BigOperators PowerSeries

namespace ZMod

/-! ### 1. Weighted mixed character $L$-series and Lagrange-interpolation polynomiality -/

section WeightedMixedLSeries

variable {p : ℕ} [Fact p.Prime]

/-- Weighted mixed multiplicative-additive polynomial weight
$\chi\bigl((-1)^{(\sum_{a \in A} e(a)) \deg g} \prod_{a \in A} g(a)^{e(a)}\bigr) \,
e_p(-b \cdot \mathrm{nextCoeff}(g))$ on $(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def weightedMixedWeight (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) (g : (ZMod p)[X]) : ℂ :=
  χ ((-1 : ZMod p) ^ ((∑ a ∈ A, e a) * g.natDegree) * ∏ a ∈ A, (g.eval a) ^ (e a)) *
    (stdAddChar (b * (-g.nextCoeff)) : ℂ)

lemma weightedMixedWeight_def (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) (g : (ZMod p)[X]) :
    weightedMixedWeight χ A e b g =
      χ ((-1 : ZMod p) ^ ((∑ a ∈ A, e a) * g.natDegree) * ∏ a ∈ A, (g.eval a) ^ (e a)) *
        (stdAddChar (b * (-g.nextCoeff)) : ℂ) := by
  unfold weightedMixedWeight; rfl

@[simp, grind =]
theorem weightedMixedWeight_one (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) :
    weightedMixedWeight χ A e b 1 = 1 := by
  simp [weightedMixedWeight_def, nextCoeff]

/-- Multiplicativity of `ZMod.weightedMixedWeight` on monic polynomials. -/
theorem weightedMixedWeight_mul (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) {g₁ g₂ : (ZMod p)[X]} (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    weightedMixedWeight χ A e b (g₁ * g₂) =
      weightedMixedWeight χ A e b g₁ * weightedMixedWeight χ A e b g₂ := by
  simp only [weightedMixedWeight_def, h₁.natDegree_mul h₂, mul_add, pow_add, eval_mul,
    mul_pow, prod_mul_distrib, h₁.nextCoeff_mul h₂, neg_add]
  set E := ∑ a ∈ A, e a
  have h1 : (-1 : ZMod p) ^ (E * g₁.natDegree) * (-1 : ZMod p) ^ (E * g₂.natDegree) *
      ((∏ x ∈ A, g₁.eval x ^ e x) * ∏ x ∈ A, g₂.eval x ^ e x) =
      ((-1 : ZMod p) ^ (E * g₁.natDegree) * ∏ x ∈ A, g₁.eval x ^ e x) *
      ((-1 : ZMod p) ^ (E * g₂.natDegree) * ∏ x ∈ A, g₂.eval x ^ e x) := by ring
  rw [h1, map_mul, AddChar.map_add_eq_mul]; ring

/-- Weighted mixed character formal $L$-series
$\sum_{n \ge 0} \bigl(\sum_{g \in \mathcal{M}_n} w_{\chi, A, e, b}(g)\bigr) X^n
\in \mathbb{C}\llbracket X\rrbracket$. -/
noncomputable def weightedMixedLSeries (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) : PowerSeries ℂ :=
  TauCeti.Polynomial.lSeries (weightedMixedWeight χ A e b)

lemma weightedMixedLSeries_def (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) :
    weightedMixedLSeries χ A e b =
      TauCeti.Polynomial.lSeries (weightedMixedWeight χ A e b) := by
  unfold weightedMixedLSeries; rfl

@[simp, grind =]
theorem coeff_zero_weightedMixedLSeries (χ : MulChar (ZMod p) ℂ)
    (A : Finset (ZMod p)) (e : ZMod p → ℕ) (b : ZMod p) :
    PowerSeries.coeff 0 (weightedMixedLSeries χ A e b) = 1 := by
  rw [weightedMixedLSeries_def, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.Polynomial.constantCoeff_lSeries, weightedMixedWeight_one]

/-- Linear coefficient of `ZMod.weightedMixedLSeries`:
`[X^1] weightedMixedLSeries χ A e b = ∑ x, χ (∏ a ∈ A, (x - a) ^ (e a)) * stdAddChar (b * x)`. -/
theorem coeff_one_weightedMixedLSeries (χ : MulChar (ZMod p) ℂ)
    (A : Finset (ZMod p)) (e : ZMod p → ℕ) (b : ZMod p) :
    PowerSeries.coeff 1 (weightedMixedLSeries χ A e b) =
      ∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ (e a)) * (stdAddChar (b * x) : ℂ) := by
  rw [weightedMixedLSeries_def, TauCeti.Polynomial.coeff_one_lSeries]
  refine sum_congr rfl fun x _ ↦ ?_
  have hnext : (X - C x : (ZMod p)[X]).nextCoeff = -x := by
    rw [nextCoeff_of_natDegree_pos (by simp), natDegree_X_sub_C]; simp
  have hprod : (-1 : ZMod p) ^ ((∑ a ∈ A, e a) * 1) * ∏ a ∈ A, (a - x) ^ (e a) =
      ∏ a ∈ A, (x - a) ^ (e a) := by
    rw [mul_one, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun a _ ↦ by rw [← mul_pow]; congr 1; ring
  simp only [weightedMixedWeight_def, natDegree_X_sub_C, eval_sub, eval_X, eval_C, hprod, hnext,
    neg_neg]

private lemma lSeries_eq_seqZeta {w : (ZMod p)[X] → ℂ}
    (hw : TauCeti.Polynomial.IsMonicMultiplicative w) :
    TauCeti.Polynomial.lSeries w = PowerSeries.seqZeta (TauCeti.Polynomial.lSeriesPowerSum w) := by
  set L := TauCeti.Polynomial.lSeries w
  set c := TauCeti.Polynomial.lSeriesPowerSum w
  set Z := PowerSeries.seqZeta c
  have hL0 : PowerSeries.constantCoeff L = 1 :=
    TauCeti.Polynomial.constantCoeff_lSeries_of_isMonicMultiplicative hw
  have hZ0 : PowerSeries.constantCoeff Z = 1 := PowerSeries.constantCoeff_seqZeta c
  have hL_ode : PowerSeries.X * PowerSeries.derivative L = PowerSeries.mk c * L := by
    have hinv := TauCeti.Polynomial.X_mul_derivative_lSeries_mul_inv hw
    have hu : PowerSeries.constantCoeff L ≠ 0 := by rw [hL0]; exact one_ne_zero
    calc PowerSeries.X * PowerSeries.derivative L
        = PowerSeries.X * PowerSeries.derivative L * (L⁻¹ * L) := by
          rw [PowerSeries.inv_mul_cancel L hu, mul_one]
      _ = PowerSeries.X * PowerSeries.derivative L * L⁻¹ * L := by ring
      _ = PowerSeries.mk c * L := by rw [hinv]
  have hZ_ode : PowerSeries.X * PowerSeries.derivative Z = PowerSeries.mk c * Z := by
    have hZ := PowerSeries.mk_succ_mul_seqZeta c
    have hXmk : PowerSeries.X * PowerSeries.mk (fun n ↦ c (n + 1)) = PowerSeries.mk c := by
      ext n; cases n with
      | zero => simp [c, TauCeti.Polynomial.lSeriesPowerSum_zero]
      | succ k => simp [PowerSeries.coeff_succ_X_mul]
    calc PowerSeries.X * PowerSeries.derivative Z
        = PowerSeries.X * (PowerSeries.mk (fun n ↦ c (n + 1)) * Z) := by rw [hZ]
      _ = PowerSeries.X * PowerSeries.mk (fun n ↦ c (n + 1)) * Z := by ring
      _ = PowerSeries.mk c * Z := by rw [hXmk]
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hL0.trans hZ0.symm
    | succ k =>
      have hLHS : PowerSeries.coeff (k + 1) (PowerSeries.X * PowerSeries.derivative L) =
          ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) L := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
      have hRHS : PowerSeries.coeff (k + 1) (PowerSeries.X * PowerSeries.derivative Z) =
          ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) Z := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
      have hmul : PowerSeries.coeff (k + 1) (PowerSeries.mk c * L) =
          PowerSeries.coeff (k + 1) (PowerSeries.mk c * Z) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun pq hpq ↦ ?_
        rw [mem_antidiagonal] at hpq
        rcases eq_or_ne pq.1 0 with h0 | hne
        · simp [h0, c, TauCeti.Polynomial.lSeriesPowerSum_zero]
        · rw [ih pq.2 (by omega)]
      have heq : ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) L =
          ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) Z := by
        rw [← hLHS, hL_ode, hmul, ← hZ_ode, hRHS]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) heq

/-- `PowerSeries.seqZeta` representation of `ZMod.weightedMixedLSeries`. -/
theorem weightedMixedLSeries_eq_seqZeta (χ : MulChar (ZMod p) ℂ)
    (A : Finset (ZMod p)) (e : ZMod p → ℕ) (b : ZMod p) :
    weightedMixedLSeries χ A e b =
      PowerSeries.seqZeta (TauCeti.Polynomial.lSeriesPowerSum (weightedMixedWeight χ A e b)) := by
  rw [weightedMixedLSeries_def]
  exact lSeries_eq_seqZeta (TauCeti.Polynomial.isMonicMultiplicative_iff.mpr
    ⟨weightedMixedWeight_one χ A e b, fun _ _ h₁ h₂ ↦ weightedMixedWeight_mul χ A e b h₁ h₂⟩)

/-- Power compatibility of `χ : MulChar (ZMod p) ℂ` for nonzero exponents `m ≠ 0`. -/
theorem mulChar_map_pow_of_ne_zero (χ : MulChar (ZMod p) ℂ) (u : ZMod p)
    {m : ℕ} (hm : m ≠ 0) : χ (u ^ m) = (χ ^ m) u := by
  by_cases hu : IsUnit u
  · obtain ⟨v, rfl⟩ := hu; rw [MulChar.pow_apply_coe, map_pow]
  · have hu0 : u = 0 := not_ne_iff.mp fun hne ↦ hu (isUnit_iff_ne_zero.mpr hne)
    rw [hu0, zero_pow hm, MulChar.map_nonunit _ not_isUnit_zero,
      MulChar.map_nonunit _ not_isUnit_zero]

private noncomputable def evalLowEquiv (A : Finset (ZMod p)) :
    (Fin A.card → ZMod p) ≃ (A → ZMod p) := by
  let f : (Fin A.card → ZMod p) → (A → ZMod p) :=
    fun c a ↦ (∑ i : Fin A.card, C (c i) * X ^ (i : ℕ)).eval a.val
  have hinj : Function.Injective f := fun c₁ c₂ h ↦ by
    set P : (ZMod p)[X] := ∑ i : Fin A.card, C (c₁ i - c₂ i) * X ^ (i : ℕ)
    have hPsub : P = (∑ i : Fin A.card, C (c₁ i) * X ^ (i : ℕ)) -
        (∑ i : Fin A.card, C (c₂ i) * X ^ (i : ℕ)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by rw [map_sub, sub_mul]
    have hP0 : P = 0 := by
      by_contra hne
      have hle : A.card ≤ P.natDegree := (card_le_card fun a ha ↦ by
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hPsub, eval_sub, sub_eq_zero]
        exact congrFun h ⟨a, ha⟩).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
      refine leadingCoeff_ne_zero.mpr hne ?_
      have hhi : P.coeff P.natDegree = 0 := by
        simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
        exact sum_eq_zero fun j _ ↦ by
          rw [ite_eq_right]; intro h; change P.natDegree = j.val at h; have := j.isLt; omega
      exact hhi
    ext i; have hi := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i.val) hP0
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hi
    rw [sum_eq_single i (fun j _ hj ↦ by simp [show i.val ≠ j.val from fun e ↦ hj (Fin.ext e.symm)])
      (fun hm ↦ absurd (mem_univ _) hm)] at hi; simpa [sub_eq_zero] using hi
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)

/-- Lagrange-interpolation vanishing of `ZMod.weightedMixedLSeries` whenever some exponent `e a`
(`a ∈ A`) is not divisible by `orderOf χ`. -/
theorem coeff_weightedMixedLSeries_eq_zero_of_exists_not_dvd
    {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)} (e : ZMod p → ℕ)
    (he_pos : ∀ a ∈ A, 1 ≤ e a) (he_ndvd : ∃ a ∈ A, ¬ orderOf χ ∣ e a)
    (b : ZMod p) {n : ℕ} (hn : A.card < n ∨ (A.card = n ∧ b = 0)) :
    PowerSeries.coeff n (weightedMixedLSeries χ A e b) = 0 := by
  obtain ⟨a₀, ha₀, ha₀_ndvd⟩ := he_ndvd
  have hA : A.Nonempty := ⟨a₀, ha₀⟩
  have hrle : A.card ≤ n := by rcases hn with h | ⟨h, _⟩ <;> omega
  have hnpos : 0 < n := by have := hA.card_pos; omega
  rw [weightedMixedLSeries_def, TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff]
  set r := A.card
  let splitEquiv : (Fin r → ZMod p) × (Fin (n - r) → ZMod p) ≃ (Fin n → ZMod p) :=
    { toFun := fun ⟨c₁, c₂⟩ i ↦ if hi : i.val < r then c₁ ⟨i.val, hi⟩ else c₂ ⟨i.val - r, by omega⟩
      invFun := fun c ↦ (fun i ↦ c ⟨i.val, by omega⟩, fun j ↦ c ⟨r + j.val, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun j ↦ by simp [show ¬ r + j.val < r by omega])
      right_inv := fun c ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact congrArg c (Fin.ext (by change r + (i.val - r) = i.val; omega)) }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type_right]; refine sum_eq_zero fun c₂ _ ↦ ?_
  set polyHi : (ZMod p)[X] := X ^ n + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val)
  have hdecomp : ∀ c₁, TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂)) =
      polyHi + ∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ) := fun c₁ ↦ by
    have hsplit : ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) =
        (∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ)) + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val) := by
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hrle)), Fin.sum_univ_add]; congr 1
      · exact sum_congr rfl fun i _ ↦ by simp [splitEquiv, Fin.castAdd, i.isLt]
      · exact sum_congr rfl fun j _ ↦ by simp [splitEquiv, Fin.natAdd, show ¬ r +
          j.val < r by omega]
    have hmon : TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂)) =
        X ^ n + ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) := by
      rw [TauCeti.Polynomial.monicOfCoeff_eq_X_pow_add]; congr 1
      change (∑ i : Fin n, monomial (i : ℕ) (splitEquiv (c₁, c₂) i)) = _
      exact sum_congr rfl fun i _ ↦ C_mul_X_pow_eq_monomial.symm
    rw [hmon, hsplit]; simp only [polyHi]; ring
  have hadd_const : ∃ t : ℂ, ∀ c₁ : Fin r → ZMod p,
      (stdAddChar (b * (-(TauCeti.Polynomial.monicOfCoeff
        (splitEquiv (c₁, c₂))).nextCoeff)) : ℂ) = t := by
    rcases hn with hlt | ⟨_, rfl⟩
    · refine ⟨(stdAddChar (b * (-c₂ ⟨n - 1 - r, by omega⟩)) : ℂ), fun c₁ ↦ ?_⟩
      rw [nextCoeff_of_natDegree_pos
        (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; exact hnpos),
        TauCeti.Polynomial.natDegree_monicOfCoeff]
      have hcoeff : (TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂))).coeff (n - 1) =
          splitEquiv (c₁, c₂) ⟨n - 1, by omega⟩ :=
        TauCeti.Polynomial.coeff_monicOfCoeff (splitEquiv (c₁, c₂)) ⟨n - 1, by omega⟩
      rw [hcoeff]
      simp [splitEquiv, show ¬ n - 1 < r by omega]
    · exact ⟨1, fun _ ↦ by simp⟩
  obtain ⟨t, ht⟩ := hadd_const
  have hfac : ∑ c₁, weightedMixedWeight χ A e b
        (TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂))) =
      χ ((-1 : ZMod p) ^ ((∑ a ∈ A, e a) * n)) * t *
        ∑ c₁, χ (∏ a : A, (polyHi.eval a.val + evalLowEquiv A c₁ a) ^ (e a.val)) := by
    rw [mul_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
    rw [weightedMixedWeight_def, TauCeti.Polynomial.natDegree_monicOfCoeff, ht c₁, map_mul,
      show ∏ a ∈ A, ((TauCeti.Polynomial.monicOfCoeff (splitEquiv (c₁, c₂))).eval a) ^ (e a) =
        ∏ a : A, (polyHi.eval a.val + evalLowEquiv A c₁ a) ^ (e a.val) by
        rw [← prod_coe_sort A]; exact prod_congr rfl fun a _ ↦ by rw [hdecomp c₁, eval_add]; rfl]
    ring
  have hshift : ∑ v : A → ZMod p, χ (∏ a : A, (polyHi.eval a.val + v a) ^ (e a.val)) =
      ∑ v : A → ZMod p, χ (∏ a : A, (v a) ^ (e a.val)) :=
    Equiv.sum_comp (Equiv.addLeft fun a : A ↦ polyHi.eval a.val)
      (fun v : A → ZMod p ↦ χ (∏ a : A, (v a) ^ (e a.val)))
  rw [hfac, Equiv.sum_comp (evalLowEquiv A)
    (fun v : A → ZMod p ↦ χ (∏ a : A, (polyHi.eval a.val + v a) ^ (e a.val))), hshift,
    show (∑ v : A → ZMod p, χ (∏ a : A, (v a) ^ (e a.val))) =
      ∑ v : A → ZMod p, ∏ a : A, (χ ^ (e a.val)) (v a) by
      refine sum_congr rfl fun v _ ↦ ?_
      rw [map_prod]
      exact prod_congr rfl fun a _ ↦
        mulChar_map_pow_of_ne_zero χ (v a) (by have := he_pos a.val a.property; omega),
    ← Fintype.prod_sum, prod_eq_zero (mem_univ (⟨a₀, ha₀⟩ : A))
      (MulChar.sum_eq_zero_of_ne_one fun h1 ↦
        ha₀_ndvd (orderOf_dvd_of_pow_eq_one h1)), mul_zero]

/-- **Lagrange-interpolation polynomiality**: for nonempty $A \subseteq \mathbb{Z}/p\mathbb{Z}$
and exponents $1 \le e(a) < \mathrm{ord}(\chi)$ (which entails $\chi \ne 1$), the $n$-th
coefficient of `weightedMixedLSeries χ A e b` vanishes whenever $n > |A|$, and also at $n = |A|$
when $b = 0$. -/
theorem coeff_weightedMixedLSeries_eq_zero {χ : MulChar (ZMod p) ℂ}
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf χ) (b : ZMod p) {n : ℕ}
    (hn : A.card < n ∨ (A.card = n ∧ b = 0)) :
    PowerSeries.coeff n (weightedMixedLSeries χ A e b) = 0 := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact coeff_weightedMixedLSeries_eq_zero_of_exists_not_dvd e (fun a ha ↦ (he a ha).1)
    ⟨a₀, ha₀, Nat.not_dvd_of_pos_of_lt (he a₀ ha₀).1 (he a₀ ha₀).2⟩ b hn

/-- Truncated weighted mixed character $L$-polynomial in $\mathbb{C}[X]$ up to degree
`degBound`. -/
noncomputable def weightedMixedLPoly (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (weightedMixedLSeries χ A e b))

lemma weightedMixedLPoly_def (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) (degBound : ℕ) :
    weightedMixedLPoly χ A e b degBound =
      ∑ i ∈ range (degBound + 1),
        monomial i (PowerSeries.coeff i (weightedMixedLSeries χ A e b)) := by
  unfold weightedMixedLPoly; rfl

@[simp, grind =]
theorem coeff_weightedMixedLPoly (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) (degBound k : ℕ) :
    (weightedMixedLPoly χ A e b degBound).coeff k =
      if k ≤ degBound then PowerSeries.coeff k (weightedMixedLSeries χ A e b) else 0 := by
  simp only [weightedMixedLPoly_def, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range,
    Nat.lt_succ_iff]

/-- Degree bound `(weightedMixedLPoly χ A e b degBound).natDegree ≤ degBound`. -/
theorem natDegree_weightedMixedLPoly_le (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (b : ZMod p) (degBound : ℕ) :
    (weightedMixedLPoly χ A e b degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_weightedMixedLPoly]; simp [not_le.mpr hk]

/-- Exact coercion of `ZMod.weightedMixedLPoly` at degree `A.card` when some `e a` (`a ∈ A`) is not
divisible by `orderOf χ`. -/
theorem coe_weightedMixedLPoly_eq_of_exists_not_dvd
    {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)} (e : ZMod p → ℕ)
    (he_pos : ∀ a ∈ A, 1 ≤ e a) (he_ndvd : ∃ a ∈ A, ¬ orderOf χ ∣ e a) (b : ZMod p) :
    ((weightedMixedLPoly χ A e b A.card : ℂ[X]) : PowerSeries ℂ) =
      weightedMixedLSeries χ A e b := by
  ext n; rw [coeff_coe, coeff_weightedMixedLPoly]; split_ifs with hle
  · rfl
  · exact (coeff_weightedMixedLSeries_eq_zero_of_exists_not_dvd e he_pos he_ndvd b
      (Or.inl (not_le.mp hle))).symm

/-- Exact coercion of `ZMod.weightedMixedLPoly` at degree `A.card - 1` when `b = 0` and some `e a`
(`a ∈ A`) is not divisible by `orderOf χ`. -/
theorem coe_weightedMixedLPoly_zero_eq_of_exists_not_dvd
    {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he_pos : ∀ a ∈ A, 1 ≤ e a) (he_ndvd : ∃ a ∈ A, ¬ orderOf χ ∣ e a) :
    ((weightedMixedLPoly χ A e 0 (A.card - 1) : ℂ[X]) : PowerSeries ℂ) =
      weightedMixedLSeries χ A e 0 := by
  ext n; rw [coeff_coe, coeff_weightedMixedLPoly]; split_ifs with hle
  · rfl
  · have hge : A.card ≤ n := by have := hA.card_pos; omega
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact (coeff_weightedMixedLSeries_eq_zero_of_exists_not_dvd e he_pos he_ndvd 0
        (Or.inr ⟨rfl, rfl⟩)).symm
    · exact (coeff_weightedMixedLSeries_eq_zero_of_exists_not_dvd e he_pos he_ndvd 0
        (Or.inl hlt)).symm

/-- For nonempty $A$ and $1 \le e(a) < \mathrm{ord}(\chi)$,
`weightedMixedLPoly χ A e b A.card` coerces in $\mathbb{C}\llbracket X\rrbracket$ to the full
`weightedMixedLSeries χ A e b`. -/
theorem coe_weightedMixedLPoly_eq {χ : MulChar (ZMod p) ℂ}
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf χ) (b : ZMod p) :
    ((weightedMixedLPoly χ A e b A.card : ℂ[X]) : PowerSeries ℂ) =
      weightedMixedLSeries χ A e b := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact coe_weightedMixedLPoly_eq_of_exists_not_dvd e (fun a ha ↦ (he a ha).1)
    ⟨a₀, ha₀, Nat.not_dvd_of_pos_of_lt (he a₀ ha₀).1 (he a₀ ha₀).2⟩ b

/-- For nonempty $A$, $1 \le e(a) < \mathrm{ord}(\chi)$, and $b = 0$,
`weightedMixedLPoly χ A e 0 (A.card - 1)` coerces in $\mathbb{C}\llbracket X\rrbracket$ to
`weightedMixedLSeries χ A e 0`. -/
theorem coe_weightedMixedLPoly_zero_eq {χ : MulChar (ZMod p) ℂ}
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf χ) :
    ((weightedMixedLPoly χ A e 0 (A.card - 1) : ℂ[X]) : PowerSeries ℂ) =
      weightedMixedLSeries χ A e 0 := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact coe_weightedMixedLPoly_zero_eq_of_exists_not_dvd ⟨a₀, ha₀⟩ e (fun a ha ↦ (he a ha).1)
    ⟨a₀, ha₀, Nat.not_dvd_of_pos_of_lt (he a₀ ha₀).1 (he a₀ ha₀).2⟩

end WeightedMixedLSeries

end ZMod
