module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Formal Derivative and Logarithmic Derivative Obstruction in `RatFunc`

This module defines the formal derivative `RatFunc.deriv` on the univariate rational function
field $K(X)$ over an arbitrary field $K$, establishes its full calculus API (quotient rule,
linearity, product rule, power rule, and scalar compatibility), characterizes its constant kernel in
characteristic zero, and proves the logarithmic derivative obstruction: over a field $K$ of
characteristic zero, no rational function $w \in K(X)^\times$ satisfies $w' / w = u'$ for a
non-constant $u \in K(X)$.

## Main declarations

- `RatFunc.deriv`, `RatFunc.deriv_def`, `RatFunc.deriv_div`: formal derivative on $K(X)$ and its
  unreduced fraction formula for $p / q$.
- `RatFunc.deriv_zero`, `RatFunc.deriv_one`, `RatFunc.deriv_C`, `RatFunc.deriv_X`,
  `RatFunc.deriv_algebraMap`: derivatives of constants, $X$, and polynomials.
- `RatFunc.deriv_add`, `RatFunc.deriv_neg`, `RatFunc.deriv_sub`, `RatFunc.deriv_smul`,
  `RatFunc.deriv_mul`, `RatFunc.deriv_div'`, `RatFunc.deriv_inv`, `RatFunc.deriv_nsmul`,
  `RatFunc.deriv_zsmul`, `RatFunc.deriv_pow`: derivation rules, quotient rule, and power rule on
  $K(X)$.
- `RatFunc.deriv_eq_zero_iff`, `RatFunc.eq_C_of_deriv_eq_zero`: kernel of `RatFunc.deriv` in
  characteristic zero.
- `RatFunc.exists_C_of_deriv_div_eq_deriv`, `RatFunc.deriv_div_ne_deriv_of_not_C`: logarithmic
  derivative obstruction $w' / w \ne u'$ for non-constant $u \in K(X)$ in characteristic zero.
- `RatFunc.deriv_X_div_X_add_one_rat`, `RatFunc.deriv_X_add_one_div_X_div_ne_deriv_X_rat`,
  `RatFunc.deriv_X_sq_zmod2`, `RatFunc.not_exists_C_X_sq_zmod2`: concrete witnesses over
  $\mathbb{Q}$ and characteristic-$2$ sharpness witness over $\mathbb{F}_2$.

## References

* María Ángeles García-Ferrero, David Gómez-Ullate, Robert Milson, James Munday, *Exceptional
  Gegenbauer polynomials via isospectral deformation*, arXiv:2110.04059 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace RatFunc

section Calculus

variable {K : Type*} [Field K]

/-- The formal derivative of a rational function $f \in K(X)$, defined on its reduced fraction
representation $f = f_{\mathrm{num}} / f_{\mathrm{denom}}$ by the quotient rule
$(f_{\mathrm{num}}' f_{\mathrm{denom}} - f_{\mathrm{num}} f_{\mathrm{denom}}') /
f_{\mathrm{denom}}^2$. -/
noncomputable def deriv (f : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (f.num.derivative * f.denom - f.num * f.denom.derivative) /
    algebraMap K[X] (RatFunc K) (f.denom ^ 2)

/-- Definitional unfolding of `RatFunc.deriv`. -/
theorem deriv_def (f : RatFunc K) :
    deriv f =
      algebraMap K[X] (RatFunc K) (f.num.derivative * f.denom - f.num * f.denom.derivative) /
        algebraMap K[X] (RatFunc K) (f.denom ^ 2) :=
  rfl

/-- The formal derivative of an unreduced fraction $p / q \in K(X)$ satisfies the quotient-rule
formula $(p' q - p q') / q^2$ (including at $q = 0$, where both sides are $0$). -/
theorem deriv_div (p q : K[X]) :
    deriv (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (p.derivative * q - p * q.derivative) /
        algebraMap K[X] (RatFunc K) (q ^ 2) := by
  by_cases hq : q = 0
  · subst hq
    simp [deriv_def]
  set f : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hcross : f.num * q = p * f.denom := (num_mul_eq_mul_denom_iff hq).2 rfl
  have hdiff := congrArg Polynomial.derivative hcross
  simp only [Polynomial.derivative_mul] at hdiff
  have hpoly :
      (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
        (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
    linear_combination
      f.denom * q * hdiff - (f.denom.derivative * q + q.derivative * f.denom) * hcross
  rw [deriv_def, div_eq_div_iff (algebraMap_ne_zero (pow_ne_zero 2 hb))
    (algebraMap_ne_zero (pow_ne_zero 2 hq)), ← map_mul, ← map_mul, hpoly]

/-- The formal derivative of `0 : RatFunc K` is `0`. -/
@[simp]
theorem deriv_zero : deriv (0 : RatFunc K) = 0 := by
  simp [deriv_def]

/-- The formal derivative of `1 : RatFunc K` is `0`. -/
@[simp]
theorem deriv_one : deriv (1 : RatFunc K) = 0 := by
  simp [deriv_def]

/-- The formal derivative of a constant rational function `C c` is `0`. -/
@[simp]
theorem deriv_C (c : K) : deriv (C c) = 0 := by
  simp [deriv_def]

/-- The formal derivative of the indeterminate `X : RatFunc K` is `1`. -/
@[simp]
theorem deriv_X : deriv (X : RatFunc K) = 1 := by
  simp [deriv_def]

/-- The formal derivative of a polynomial embedded in `RatFunc K` equals the embedding of its
polynomial derivative. -/
theorem deriv_algebraMap (p : K[X]) :
    deriv (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) p.derivative := by
  simpa using deriv_div p 1

/-- Additivity of `RatFunc.deriv`. -/
theorem deriv_add (f g : RatFunc K) : deriv (f + g) = deriv f + deriv g := by
  have hfg : f + g =
      algebraMap K[X] (RatFunc K) (f.num * g.denom + f.denom * g.num) /
        algebraMap K[X] (RatFunc K) (f.denom * g.denom) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_add_div _ _ (algebraMap_ne_zero f.denom_ne_zero)
      (algebraMap_ne_zero g.denom_ne_zero), map_add, map_mul, map_mul, map_mul]
  rw [hfg, deriv_div, deriv_def f, deriv_def g,
    div_add_div _ _ (algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero))
      (algebraMap_ne_zero (pow_ne_zero 2 g.denom_ne_zero)),
    div_eq_div_iff
      (algebraMap_ne_zero (pow_ne_zero 2 (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)))
      (mul_ne_zero (algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero))
        (algebraMap_ne_zero (pow_ne_zero 2 g.denom_ne_zero)))]
  simp only [← map_add, ← map_mul, Polynomial.derivative_add, Polynomial.derivative_mul]
  congr 1
  ring

/-- Negation commutes with `RatFunc.deriv`. -/
theorem deriv_neg (f : RatFunc K) : deriv (-f) = -deriv f := by
  have hneg : -f =
      algebraMap K[X] (RatFunc K) (-f.num) / algebraMap K[X] (RatFunc K) f.denom := by
    conv_lhs => rw [← f.num_div_denom]
    rw [map_neg, neg_div]
  rw [hneg, deriv_div, deriv_def f, ← neg_div, ← map_neg]
  congr 2
  rw [Polynomial.derivative_neg]
  ring

/-- Subtraction commutes with `RatFunc.deriv`. -/
theorem deriv_sub (f g : RatFunc K) : deriv (f - g) = deriv f - deriv g := by
  rw [sub_eq_add_neg, deriv_add, deriv_neg, ← sub_eq_add_neg]

/-- Product rule for `RatFunc.deriv`. -/
theorem deriv_mul (f g : RatFunc K) : deriv (f * g) = deriv f * g + f * deriv g := by
  have hmul : f * g =
      algebraMap K[X] (RatFunc K) (f.num * g.num) /
        algebraMap K[X] (RatFunc K) (f.denom * g.denom) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  rw [hmul, deriv_div, deriv_def f, deriv_def g]
  conv_rhs =>
    arg 1; arg 2
    rw [← g.num_div_denom]
  conv_rhs =>
    arg 2; arg 1
    rw [← f.num_div_denom]
  have hf2 : algebraMap K[X] (RatFunc K) (f.denom ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero)
  have hg2 : algebraMap K[X] (RatFunc K) (g.denom ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 g.denom_ne_zero)
  have hf1 : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := algebraMap_ne_zero f.denom_ne_zero
  have hg1 : algebraMap K[X] (RatFunc K) g.denom ≠ 0 := algebraMap_ne_zero g.denom_ne_zero
  have hfg2 : algebraMap K[X] (RatFunc K) ((f.denom * g.denom) ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 (mul_ne_zero f.denom_ne_zero g.denom_ne_zero))
  rw [div_mul_div_comm, div_mul_div_comm,
    div_add_div _ _ (mul_ne_zero hf2 hg1) (mul_ne_zero hf1 hg2),
    div_eq_div_iff hfg2 (mul_ne_zero (mul_ne_zero hf2 hg1) (mul_ne_zero hf1 hg2))]
  simp only [← map_add, ← map_mul, Polynomial.derivative_mul]
  congr 1
  ring

/-- Scalar multiplication by `c : K` commutes with `RatFunc.deriv`. -/
theorem deriv_smul (c : K) (f : RatFunc K) : deriv (c • f) = c • deriv f := by
  rw [smul_eq_C_mul, deriv_mul, deriv_C, zero_mul, zero_add, ← smul_eq_C_mul]

/-- Quotient rule for `RatFunc.deriv` on `RatFunc K` (holding unconditionally at `g = 0`, where
both sides are `0`). -/
theorem deriv_div' (f g : RatFunc K) :
    deriv (f / g) = (deriv f * g - f * deriv g) / g ^ 2 := by
  by_cases hg : g = 0
  · subst hg
    simp
  have hdiv : f / g =
      algebraMap K[X] (RatFunc K) (f.num * g.denom) /
        algebraMap K[X] (RatFunc K) (f.denom * g.num) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_div_div_eq, ← map_mul, ← map_mul]
  have hgn : g.num ≠ 0 := num_ne_zero hg
  have hden : f.denom * g.num ≠ 0 := mul_ne_zero f.denom_ne_zero hgn
  rw [hdiv, deriv_div, deriv_def f, deriv_def g]
  conv_rhs =>
    arg 1; arg 1; arg 2
    rw [← g.num_div_denom]
  conv_rhs =>
    arg 1; arg 2; arg 1
    rw [← f.num_div_denom]
  conv_rhs =>
    arg 2; arg 1
    rw [← g.num_div_denom]
  have hf1 : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := algebraMap_ne_zero f.denom_ne_zero
  have hg1 : algebraMap K[X] (RatFunc K) g.denom ≠ 0 := algebraMap_ne_zero g.denom_ne_zero
  have hgn' : algebraMap K[X] (RatFunc K) g.num ≠ 0 := algebraMap_ne_zero hgn
  have hf2 : algebraMap K[X] (RatFunc K) (f.denom ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero)
  have hg2 : algebraMap K[X] (RatFunc K) (g.denom ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 g.denom_ne_zero)
  have hden' : algebraMap K[X] (RatFunc K) ((f.denom * g.num) ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 hden)
  field_simp
  simp only [← map_pow, ← map_sub, ← map_mul, Polynomial.derivative_mul]
  congr 1
  ring

/-- Inverse rule for `RatFunc.deriv` (holding unconditionally at `f = 0`, where both sides are
`0`). -/
theorem deriv_inv (f : RatFunc K) : deriv f⁻¹ = -deriv f / f ^ 2 := by
  rw [← one_div, deriv_div', deriv_one, zero_mul, zero_sub, one_mul]

/-- Natural-number scalar multiplication commutes with `RatFunc.deriv`. -/
theorem deriv_nsmul (n : ℕ) (f : RatFunc K) : deriv (n • f) = n • deriv f := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, deriv_add, ih, succ_nsmul]

/-- Integer scalar multiplication commutes with `RatFunc.deriv`. -/
theorem deriv_zsmul (n : ℤ) (f : RatFunc K) : deriv (n • f) = n • deriv f := by
  cases n with
  | ofNat n => simpa using deriv_nsmul n f
  | negSucc n => rw [negSucc_zsmul, deriv_neg, deriv_nsmul, negSucc_zsmul]

/-- Power rule for `RatFunc.deriv`. -/
theorem deriv_pow (f : RatFunc K) (n : ℕ) :
    deriv (f ^ n) = (n : RatFunc K) * f ^ (n - 1) * deriv f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, deriv_mul, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      push_cast
      rw [pow_succ]
      ring

end Calculus

section CharZero

variable {K : Type*} [Field K] [CharZero K]

private theorem natDegree_eq_zero_of_dvd_derivative {p : K[X]}
    (hdvd : p ∣ p.derivative) : p.natDegree = 0 := by
  by_contra hdeg
  have hdp_ne : p.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hdeg
  have hle : p.natDegree ≤ p.derivative.natDegree := Polynomial.natDegree_le_of_dvd hdvd hdp_ne
  have hlt : p.derivative.natDegree < p.natDegree := Polynomial.natDegree_derivative_lt hdeg
  omega

/-- Over a field $K$ of characteristic zero, the kernel of `RatFunc.deriv` consists precisely of
the constant rational functions $C(c)$ ($c \in K$). -/
theorem deriv_eq_zero_iff (f : RatFunc K) : deriv f = 0 ↔ ∃ c : K, f = C c := by
  refine ⟨?_, by rintro ⟨c, rfl⟩; exact deriv_C c⟩
  intro hderiv
  rw [deriv_def, div_eq_zero_iff] at hderiv
  have hden_ne : algebraMap K[X] (RatFunc K) (f.denom ^ 2) ≠ 0 :=
    algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero)
  have hnum_zero : f.num.derivative * f.denom - f.num * f.denom.derivative = 0 :=
    (algebraMap_injective K) <| by simpa using hderiv.resolve_right hden_ne
  have hmul : f.num.derivative * f.denom = f.num * f.denom.derivative := sub_eq_zero.mp hnum_zero
  have hdvd_den : f.denom ∣ f.denom.derivative :=
    (f.isCoprime_num_denom.symm).dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left f.denom f.num.derivative)
  have hden_deg : f.denom.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative hdvd_den
  have hden_deriv : f.denom.derivative = 0 := Polynomial.derivative_eq_zero.mpr hden_deg
  rw [hden_deriv, mul_zero] at hmul
  have hnum_deriv : f.num.derivative = 0 := (mul_eq_zero.mp hmul).resolve_right f.denom_ne_zero
  have hnum_deg : f.num.natDegree = 0 := Polynomial.derivative_eq_zero.mp hnum_deriv
  exact (eq_C_iff f).mpr ⟨hnum_deg, hden_deg⟩

/-- Over a field $K$ of characteristic zero, a rational function with vanishing formal derivative is
constant. -/
theorem eq_C_of_deriv_eq_zero {f : RatFunc K} (h : deriv f = 0) : ∃ c : K, f = C c :=
  (deriv_eq_zero_iff f).mp h

omit [CharZero K] in
private theorem finiteMultiplicity_of_irreducible {g p : K[X]} (hg : Irreducible g)
    (hp : p ≠ 0) : FiniteMultiplicity g p := by
  refine ⟨p.natDegree, ?_⟩
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hp
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have h0' : g.natDegree = 0 := by omega
    have hgu : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero, h0', Nat.cast_zero]
    exact hg.not_isUnit hgu
  have hpow_deg : (g ^ (p.natDegree + 1)).natDegree = (p.natDegree + 1) * g.natDegree :=
    Polynomial.natDegree_pow g (p.natDegree + 1)
  nlinarith

private theorem emultiplicity_deriv_cross_eq_sub_one {g p q : K[X]} (hg : Irreducible g)
    (hq_ne : q ≠ 0) (hdvd : g ∣ q) (hcop : IsCoprime p q) :
    emultiplicity g (p.derivative * q - p * q.derivative) = (multiplicity g q - 1 : ℕ) := by
  have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  have hfin : FiniteMultiplicity g q := finiteMultiplicity_of_irreducible hg hq_ne
  have hk_pos : 0 < multiplicity g q := multiplicity_pos_of_dvd hdvd hfin
  set k : ℕ := multiplicity g q
  obtain ⟨r, hq_eq, hgr⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  change q = g ^ k * r at hq_eq
  have hgp : ¬ g ∣ p := fun hgp ↦ hg.not_isUnit (hcop.isUnit_of_dvd' hgp hdvd)
  have hg_deg : g.natDegree ≠ 0 := by
    intro h0
    exact hg.not_isUnit <| Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero, h0, Nat.cast_zero]
  have hgg' : ¬ g ∣ g.derivative :=
    Polynomial.not_dvd_of_natDegree_lt (Polynomial.derivative_ne_zero.mpr hg_deg)
      (Polynomial.natDegree_derivative_lt hg_deg)
  have hgk : ¬ g ∣ (k : K[X]) := by
    have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
    have hunit : IsUnit (k : K[X]) := by
      rw [← Polynomial.C_eq_natCast]
      exact (hk_ne.isUnit).map Polynomial.C
    exact fun h ↦ hg.not_isUnit (isUnit_of_dvd_unit h hunit)
  have hfactor :
      p.derivative * q - p * q.derivative =
        g ^ (k - 1) * (g * (p.derivative * r - p * r.derivative) -
          p * (k : K[X]) * g.derivative * r) := by
    have hq_deriv :
        q.derivative =
          (k : K[X]) * g ^ (k - 1) * g.derivative * r + g ^ k * r.derivative := by
      rw [hq_eq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_eq_natCast]
    have hgk_pow : g ^ k = g ^ (k - 1) * g := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    rw [hq_deriv, hq_eq, hgk_pow]
    ring
  set M : K[X] := g * (p.derivative * r - p * r.derivative) - p * (k : K[X]) * g.derivative * r
  have hgM : ¬ g ∣ M := by
    intro hM
    have hterm : g ∣ p * (k : K[X]) * g.derivative * r := by
      have hsub : p * (k : K[X]) * g.derivative * r =
          g * (p.derivative * r - p * r.derivative) - M := by
        dsimp [M]
        ring
      rw [hsub]
      exact dvd_sub (dvd_mul_right _ _) hM
    rcases hg_prime.dvd_or_dvd hterm with h123 | hr_dvd
    · rcases hg_prime.dvd_or_dvd h123 with h12 | hg'
      · rcases hg_prime.dvd_or_dvd h12 with hp_dvd | hk_dvd
        · exact hgp hp_dvd
        · exact hgk hk_dvd
      · exact hgg' hg'
    · exact hgr hr_dvd
  have hpow1 : g ^ (k - 1) ∣ p.derivative * q - p * q.derivative := ⟨M, hfactor⟩
  have hpow2 : ¬ g ^ ((k - 1) + 1) ∣ p.derivative * q - p * q.derivative := by
    rintro ⟨t, ht⟩
    rw [hfactor, pow_succ, mul_assoc] at ht
    have hgt : g * t = M := mul_left_cancel₀ (pow_ne_zero (k - 1) hg.ne_zero) ht.symm
    exact hgM ⟨t, hgt.symm⟩
  exact emultiplicity_eq_of_dvd_of_not_dvd hpow1 hpow2

/-- Logarithmic derivative obstruction over a field $K$ of characteristic zero: if
$w \in K(X) \setminus \{0\}$ and $u \in K(X)$ satisfy $w' / w = u'$, then $u$ is constant. -/
theorem exists_C_of_deriv_div_eq_deriv {w u : RatFunc K} (hw : w ≠ 0)
    (h : deriv w / w = deriv u) : ∃ c : K, u = C c := by
  by_contra hnotC
  set a : K[X] := w.num
  set b : K[X] := w.denom
  set p : K[X] := u.num
  set q : K[X] := u.denom
  have ha : a ≠ 0 := num_ne_zero hw
  have hb : b ≠ 0 := w.denom_ne_zero
  have hq : q ≠ 0 := u.denom_ne_zero
  have hab_cop : IsCoprime a b := w.isCoprime_num_denom
  have hpq_cop : IsCoprime p q := u.isCoprime_num_denom
  have hdw : deriv w =
      algebraMap K[X] (RatFunc K) (a.derivative * b - a * b.derivative) /
        algebraMap K[X] (RatFunc K) (b ^ 2) := deriv_def w
  have hdu : deriv u =
      algebraMap K[X] (RatFunc K) (p.derivative * q - p * q.derivative) /
        algebraMap K[X] (RatFunc K) (q ^ 2) := deriv_def u
  have hdiv_w : deriv w / w =
      algebraMap K[X] (RatFunc K) (a.derivative * b - a * b.derivative) /
        algebraMap K[X] (RatFunc K) (a * b) := by
    rw [hdw]
    conv_lhs =>
      rhs
      rw [← w.num_div_denom]
    change (algebraMap K[X] (RatFunc K) (a.derivative * b - a * b.derivative) /
        algebraMap K[X] (RatFunc K) (b ^ 2)) /
        (algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) =
      algebraMap K[X] (RatFunc K) (a.derivative * b - a * b.derivative) /
        algebraMap K[X] (RatFunc K) (a * b)
    have ha' : algebraMap K[X] (RatFunc K) a ≠ 0 := algebraMap_ne_zero ha
    have hb' : algebraMap K[X] (RatFunc K) b ≠ 0 := algebraMap_ne_zero hb
    have hb2' : algebraMap K[X] (RatFunc K) (b ^ 2) ≠ 0 := algebraMap_ne_zero (pow_ne_zero 2 hb)
    have hab' : algebraMap K[X] (RatFunc K) (a * b) ≠ 0 := algebraMap_ne_zero (mul_ne_zero ha hb)
    rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero hb2' ha') hab']
    simp only [← map_mul]
    congr 1
    ring
  have hcross : (a.derivative * b - a * b.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * (a * b) := by
    rw [hdiv_w, hdu, div_eq_div_iff (algebraMap_ne_zero (mul_ne_zero ha hb))
      (algebraMap_ne_zero (pow_ne_zero 2 hq)), ← map_mul, ← map_mul] at h
    exact (algebraMap_injective K) h
  by_cases hq_deg : q.natDegree = 0
  · have hp_deg : p.natDegree ≠ 0 := fun hp0 ↦ hnotC ((eq_C_iff u).mpr ⟨hp0, hq_deg⟩)
    have hp'_ne : p.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hp_deg
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero u.monic_denom hq_deg
    have hcross' : a.derivative * b - a * b.derivative = p.derivative * (a * b) := by
      simpa [hq_one] using hcross
    have ha_dvd : a ∣ a.derivative := by
      have ha_mul : a ∣ a.derivative * b := by
        have h1 : a ∣ a.derivative * b - a * b.derivative := by
          rw [hcross']
          exact ⟨p.derivative * b, by ring⟩
        have h2 := dvd_add h1 (dvd_mul_right a b.derivative)
        rwa [sub_add_cancel] at h2
      exact hab_cop.dvd_of_dvd_mul_right ha_mul
    have hb_dvd : b ∣ b.derivative := by
      have hb_mul : b ∣ a * b.derivative := by
        have h1 : b ∣ a.derivative * b - a * b.derivative := by
          rw [hcross']
          exact ⟨p.derivative * a, by ring⟩
        have h2 := dvd_sub (dvd_mul_left b a.derivative) h1
        rwa [sub_sub_cancel] at h2
      exact hab_cop.symm.dvd_of_dvd_mul_left hb_mul
    have ha_deg : a.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative ha_dvd
    have hb_deg : b.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative hb_dvd
    have ha' : a.derivative = 0 := Polynomial.derivative_eq_zero.mpr ha_deg
    have hb' : b.derivative = 0 := Polynomial.derivative_eq_zero.mpr hb_deg
    rw [ha', hb', zero_mul, mul_zero, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at hcross'
    rcases hcross' with hp0 | ha0 | hb0
    · exact hp'_ne hp0
    · exact ha ha0
    · exact hb hb0
  · have hq_not_unit : ¬ IsUnit q := fun hu ↦ hq_deg (Polynomial.natDegree_eq_zero_of_isUnit hu)
    obtain ⟨g, hg_irr, hgq⟩ := WfDvdMonoid.exists_irreducible_factor hq_not_unit hq
    have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
    have hfin_q : FiniteMultiplicity g q := finiteMultiplicity_of_irreducible hg_irr hq
    set k : ℕ := multiplicity g q
    have hk_pos : 1 ≤ k := multiplicity_pos_of_dvd hgq hfin_q
    have hq_emult : emultiplicity g q = k := hfin_q.emultiplicity_eq_multiplicity
    have hcross_rhs :=
      emultiplicity_deriv_cross_eq_sub_one hg_irr hq hgq hpq_cop
    have heq_mult := congrArg (emultiplicity g) hcross
    rw [emultiplicity_mul hg_prime, emultiplicity_pow hg_prime, hq_emult,
      emultiplicity_mul hg_prime, emultiplicity_mul hg_prime, hcross_rhs] at heq_mult
    by_cases hga : g ∣ a
    · have hgb : ¬ g ∣ b := fun hgb ↦ hg_irr.not_isUnit (hab_cop.isUnit_of_dvd' hga hgb)
      have hgb_mult : emultiplicity g b = 0 := emultiplicity_eq_zero.mpr hgb
      have hfin_a : FiniteMultiplicity g a := finiteMultiplicity_of_irreducible hg_irr ha
      set m : ℕ := multiplicity g a
      have hm_pos : 1 ≤ m := multiplicity_pos_of_dvd hga hfin_a
      have ha_emult : emultiplicity g a = m := hfin_a.emultiplicity_eq_multiplicity
      have hba_neg :
          a.derivative * b - a * b.derivative = -(b.derivative * a - b * a.derivative) := by
        ring
      have hcross_lhs :
          emultiplicity g (a.derivative * b - a * b.derivative) = (m - 1 : ℕ) := by
        rw [hba_neg, emultiplicity_neg]
        exact emultiplicity_deriv_cross_eq_sub_one hg_irr ha hga hab_cop.symm
      rw [hcross_lhs, ha_emult, hgb_mult, add_zero] at heq_mult
      norm_cast at heq_mult
      omega
    · by_cases hgb : g ∣ b
      · have hga_mult : emultiplicity g a = 0 := emultiplicity_eq_zero.mpr hga
        have hfin_b : FiniteMultiplicity g b := finiteMultiplicity_of_irreducible hg_irr hb
        set m : ℕ := multiplicity g b
        have hm_pos : 1 ≤ m := multiplicity_pos_of_dvd hgb hfin_b
        have hb_emult : emultiplicity g b = m := hfin_b.emultiplicity_eq_multiplicity
        have hcross_lhs :
            emultiplicity g (a.derivative * b - a * b.derivative) = (m - 1 : ℕ) :=
          emultiplicity_deriv_cross_eq_sub_one hg_irr hb hgb hab_cop
        rw [hcross_lhs, hga_mult, hb_emult, zero_add] at heq_mult
        norm_cast at heq_mult
        omega
      · have hga_mult : emultiplicity g a = 0 := emultiplicity_eq_zero.mpr hga
        have hgb_mult : emultiplicity g b = 0 := emultiplicity_eq_zero.mpr hgb
        rw [hga_mult, hgb_mult, add_zero] at heq_mult
        have hle : ((2 * k : ℕ) : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := by
          calc
            ((2 * k : ℕ) : ℕ∞) = (2 : ℕ∞) * (k : ℕ∞) := by norm_cast
            _ ≤ emultiplicity g (a.derivative * b - a * b.derivative) +
                (2 : ℕ∞) * (k : ℕ∞) := le_add_self
            _ = ((k - 1 : ℕ) : ℕ∞) := heq_mult
        norm_cast at hle
        omega

/-- Negated form of the logarithmic derivative obstruction over a field $K$ of characteristic
zero: for $w \in K(X) \setminus \{0\}$ and non-constant $u \in K(X)$, we have $w' / w \ne u'$. -/
theorem deriv_div_ne_deriv_of_not_C {w u : RatFunc K} (hw : w ≠ 0)
    (hu : ¬ ∃ c : K, u = C c) : deriv w / w ≠ deriv u :=
  fun h ↦ hu (exists_C_of_deriv_div_eq_deriv hw h)

end CharZero

section Witnesses

/-- Positive calculus witness over $\mathbb{Q}$: $\frac{d}{dX}\bigl(\frac{X}{X + 1}\bigr) =
\frac{1}{(X + 1)^2}$. -/
theorem deriv_X_div_X_add_one_rat :
    deriv ((X : RatFunc ℚ) / (X + 1)) = 1 / (X + 1) ^ 2 := by
  rw [deriv_div', deriv_X, deriv_add, deriv_X, deriv_one, add_zero, one_mul, mul_one]
  ring

/-- Positive logarithmic derivative obstruction witness over $\mathbb{Q}$:
$\frac{((X + 1)/X)'}{(X + 1)/X} \ne X'$. -/
theorem deriv_X_add_one_div_X_div_ne_deriv_X_rat :
    deriv (((X : RatFunc ℚ) + 1) / X) / ((X + 1) / X) ≠ deriv (X : RatFunc ℚ) := by
  refine deriv_div_ne_deriv_of_not_C ?_ ?_
  · have hX : (X : RatFunc ℚ) ≠ 0 := X_ne_zero
    have hnum : (X : RatFunc ℚ) + 1 ≠ 0 := by
      intro h
      have hdeg := congrArg (fun z : RatFunc ℚ ↦ z.num.natDegree) h
      have hpoly : (X : RatFunc ℚ) + 1 = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1) := by
        simp
      rw [hpoly, num_algebraMap, num_zero, Polynomial.natDegree_zero] at hdeg
      simp at hdeg
    exact div_ne_zero hnum hX
  · rintro ⟨c, hc⟩
    have hdeg := congrArg (fun z : RatFunc ℚ ↦ z.num.natDegree) hc
    rw [num_X, num_C, Polynomial.natDegree_X, Polynomial.natDegree_C] at hdeg
    exact one_ne_zero hdeg

/-- Characteristic-$p$ sharpness witness over $\mathbb{F}_2 = \mathrm{ZMod}\,2$: the non-constant
rational function $X^2 \in \mathbb{F}_2(X)$ has vanishing formal derivative. -/
theorem deriv_X_sq_zmod2 : deriv (X ^ 2 : RatFunc (ZMod 2)) = 0 := by
  rw [deriv_pow, deriv_X, mul_one]
  have h2 : ((2 : ℕ) : RatFunc (ZMod 2)) = 0 := by
    rw [← map_natCast (C (K := ZMod 2))]
    have hz : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hz, map_zero]
  change ((2 : ℕ) : RatFunc (ZMod 2)) * X ^ (2 - 1) = 0
  rw [h2, zero_mul]

/-- Over $\mathbb{F}_2$, $X^2 \in \mathbb{F}_2(X)$ is not a constant rational function, showing
that the `[CharZero K]` hypothesis in `RatFunc.deriv_eq_zero_iff` is sharp. -/
theorem not_exists_C_X_sq_zmod2 :
    ¬ ∃ c : ZMod 2, (X ^ 2 : RatFunc (ZMod 2)) = C c := by
  rintro ⟨c, hc⟩
  have hdeg := congrArg (fun z : RatFunc (ZMod 2) ↦ z.num.natDegree) hc
  have hpow : (X ^ 2 : RatFunc (ZMod 2)) =
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (Polynomial.X ^ 2) := by
    simp
  rw [hpow, num_algebraMap, num_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hdeg
  norm_num at hdeg

end Witnesses

end RatFunc
