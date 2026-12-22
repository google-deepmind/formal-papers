module

public import PaperLib.NumberTheory.Diophantine.BachetCurve

import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Euler–Mordell Curve $y^2 = x^3 - 432$ and the Delone–Nagell Equation $u^3 - 2 v^3 = 1$

This module formalizes two classical cubic Diophantine classifications in Lean 4 under standard
Lean axioms:

1. **Euler–Mordell curve $y^2 = x^3 - 432$ and quadratic-cubic equations $u^2 \pm u + 1 = 3 v^3$**:
   Using Fermat's Last Theorem for exponent $3$ (`fermatLastTheoremThree`), we first show that any
   integer solution to $a^3 + b^3 = c^3$ satisfies $a = 0 \vee b = 0 \vee c = 0$. The Euler
   identity $(36 + y)^3 + (36 - y)^3 = 216 (432 + y^2)$ then forces $(12, \pm 36)$ to be the sole
   integer points on $y^2 = x^3 - 432$, and substituting $x = 12 v$, $y = 12(2 u \pm 1)$ classifies
   all integer solutions to $u^2 \pm u + 1 = 3 v^3$.
2. **Delone–Nagell equation $u^3 - 2 v^3 = 1$ (and $u^3 + 2 v^3 = 1$)**:
   Working directly in the pure cubic order $\mathbb{Z}[\sqrt[3]{2}]$ (`CbrtTwoInt`) via its
   norm, real embedding $a_0 + a_1 \sqrt[3]{2} + a_2 \sqrt[3]{4}$, and fundamental unit
   $\varepsilon = -1 + \sqrt[3]{2}$ (with inverse $\eta = 1 + \sqrt[3]{2} + \sqrt[3]{4}$), we
   show that every norm-$1$ element is an integer power $\varepsilon^n$, and then use
   $3$-adic binomial congruences on $\varepsilon^3 = 1 + 3 \beta$ to prove that the coefficient of
   $\sqrt[3]{4}$ vanishes only for $n \in \{0, 1\}$, yielding $(1, 0)$ and $(-1, -1)$ as the sole
   integer solutions to $u^3 - 2 v^3 = 1$.

## Main declarations

- `Int.eq_zero_or_eq_zero_of_cube_add_cube_eq_cube`: every integer solution to $a^3 + b^3 = c^3$
  is trivial.
- `Int.isBachetMordellPoint_neg_432_iff`, `Int.bachetMordellSet_neg_432`: classification of all
  integer points on $y^2 = x^3 - 432$.
- `Int.sq_add_self_add_one_eq_three_mul_cube_iff`,
  `Int.sq_sub_self_add_one_eq_three_mul_cube_iff`: classification of all integer solutions to
  $u^2 \pm u + 1 = 3 v^3$.
- `Int.cube_sub_two_mul_cube_eq_one_iff`, `Int.cube_add_two_mul_cube_eq_one_iff`: Delone–Nagell
  classification of all integer solutions to $u^3 \mp 2 v^3 = 1$.

## References

* Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square
  Factors*, arXiv:2507.16828 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Int

/-! ### Euler–Mordell curve $y^2 = x^3 - 432$ and $u^2 \pm u + 1 = 3 v^3$ -/

private lemma cube_eq_natCast_natAbs_of_nonneg {a : ℤ} (ha : 0 ≤ a) :
    a ^ 3 = (a.natAbs : ℤ) ^ 3 := by
  rw [Int.natAbs_of_nonneg ha]

private lemma cube_eq_neg_natCast_natAbs_of_lt {a : ℤ} (ha : a < 0) :
    a ^ 3 = -((a.natAbs : ℤ) ^ 3) := by
  have habs : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha.le
  rw [habs]
  ring

private lemma flt3_nat_add_eq {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (a.natAbs : ℤ) ^ 3 + (b.natAbs : ℤ) ^ 3 = (c.natAbs : ℤ) ^ 3) : False := by
  have hN : a.natAbs ^ 3 + b.natAbs ^ 3 = c.natAbs ^ 3 := by exact_mod_cast h
  exact fermatLastTheoremThree a.natAbs b.natAbs c.natAbs
    (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb) (Int.natAbs_ne_zero.mpr hc) hN

/-- Every integer solution $(a, b, c) \in \mathbb{Z}^3$ to $a^3 + b^3 = c^3$ is trivial:
$a = 0 \vee b = 0 \vee c = 0$. -/
theorem eq_zero_or_eq_zero_of_cube_add_cube_eq_cube {a b c : ℤ} (h : a ^ 3 + b ^ 3 = c ^ 3) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra hnz
  push Not at hnz
  rcases hnz with ⟨ha, hb, hc⟩
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [cube_eq_neg_natCast_natAbs_of_lt ha_neg, cube_eq_neg_natCast_natAbs_of_lt hb_neg,
      cube_eq_neg_natCast_natAbs_of_lt hc_neg] at h
    exact flt3_nat_add_eq ha hb hc (by linear_combination -h)
  · have ha3 : a ^ 3 < 0 := by nlinarith [sq_nonneg a]
    have hb3 : b ^ 3 < 0 := by nlinarith [sq_nonneg b]
    have hc3 : 0 < c ^ 3 := by nlinarith [sq_nonneg c]
    linarith
  · rw [cube_eq_neg_natCast_natAbs_of_lt ha_neg, cube_eq_natCast_natAbs_of_nonneg hb_pos.le,
      cube_eq_neg_natCast_natAbs_of_lt hc_neg] at h
    exact flt3_nat_add_eq hc hb ha (by linear_combination h)
  · rw [cube_eq_neg_natCast_natAbs_of_lt ha_neg, cube_eq_natCast_natAbs_of_nonneg hb_pos.le,
      cube_eq_natCast_natAbs_of_nonneg hc_pos.le] at h
    exact flt3_nat_add_eq ha hc hb (by linear_combination -h)
  · rw [cube_eq_natCast_natAbs_of_nonneg ha_pos.le, cube_eq_neg_natCast_natAbs_of_lt hb_neg,
      cube_eq_neg_natCast_natAbs_of_lt hc_neg] at h
    exact flt3_nat_add_eq ha hc hb (by linear_combination h)
  · rw [cube_eq_natCast_natAbs_of_nonneg ha_pos.le, cube_eq_neg_natCast_natAbs_of_lt hb_neg,
      cube_eq_natCast_natAbs_of_nonneg hc_pos.le] at h
    exact flt3_nat_add_eq hb hc ha (by linear_combination -h)
  · have ha3 : 0 < a ^ 3 := by nlinarith [sq_nonneg a]
    have hb3 : 0 < b ^ 3 := by nlinarith [sq_nonneg b]
    have hc3 : c ^ 3 < 0 := by nlinarith [sq_nonneg c]
    linarith
  · rw [cube_eq_natCast_natAbs_of_nonneg ha_pos.le, cube_eq_natCast_natAbs_of_nonneg hb_pos.le,
      cube_eq_natCast_natAbs_of_nonneg hc_pos.le] at h
    exact flt3_nat_add_eq ha hb hc h

/-- **Euler–Mordell classification of $y^2 = x^3 - 432$** in predicate form:
`Int.IsBachetMordellPoint (-432) x y` holds if and only if $x = 12$ and $y \in \{36, -36\}$. -/
theorem isBachetMordellPoint_neg_432_iff {x y : ℤ} :
    IsBachetMordellPoint (-432) x y ↔ x = 12 ∧ (y = 36 ∨ y = -36) := by
  rw [isBachetMordellPoint_iff]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl | rfl⟩ <;> norm_num⟩
  have hsum : (36 + y) ^ 3 + (36 - y) ^ 3 = (6 * x) ^ 3 := by
    have hid : (36 + y) ^ 3 + (36 - y) ^ 3 = 216 * (432 + y ^ 2) := by ring
    have hx3 : 432 + y ^ 2 = x ^ 3 := by omega
    rw [hid, hx3]
    ring
  have hy_cases : y = 36 ∨ y = -36 := by
    rcases eq_zero_or_eq_zero_of_cube_add_cube_eq_cube hsum with hy | hy | hx
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exfalso
      have hx0 : x = 0 := by omega
      subst hx0
      nlinarith [sq_nonneg y]
  have hx3 : x ^ 3 = 1728 := by
    rcases hy_cases with rfl | rfl <;> omega
  have hfac : (x - 12) * (x ^ 2 + 12 * x + 144) = 0 := by
    linear_combination hx3
  have hq_pos : 0 < x ^ 2 + 12 * x + 144 := by
    nlinarith [sq_nonneg (x + 6)]
  exact ⟨by nlinarith, hy_cases⟩

/-- **Euler–Mordell classification of $\mathcal{B}(-432)$**: the integral locus of
$y^2 = x^3 - 432$ is $\{(12, 36), (12, -36)\}$. -/
@[simp]
theorem bachetMordellSet_neg_432 :
    bachetMordellSet (-432) = {(12, 36), (12, -36)} := by
  ext ⟨x, y⟩
  simp only [mem_bachetMordellSet_iff_isBachetMordellPoint, isBachetMordellPoint_neg_432_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- Complete classification of integer solutions to $u^2 + u + 1 = 3 v^3$:
$(u, v) \in \{(-2, 1), (1, 1)\}$. -/
theorem sq_add_self_add_one_eq_three_mul_cube_iff {u v : ℤ} :
    u ^ 2 + u + 1 = 3 * v ^ 3 ↔ (u = -2 ∧ v = 1) ∨ (u = 1 ∧ v = 1) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩
  have hpt : IsBachetMordellPoint (-432) (12 * v) (12 * (2 * u + 1)) := by
    rw [isBachetMordellPoint_iff]
    linear_combination 576 * h
  obtain ⟨hv, hy⟩ := isBachetMordellPoint_neg_432_iff.mp hpt
  have hv1 : v = 1 := by omega
  rcases hy with hy | hy
  · exact Or.inr ⟨by omega, hv1⟩
  · exact Or.inl ⟨by omega, hv1⟩

/-- Complete classification of integer solutions to $u^2 - u + 1 = 3 v^3$:
$(u, v) \in \{(2, 1), (-1, 1)\}$. -/
theorem sq_sub_self_add_one_eq_three_mul_cube_iff {u v : ℤ} :
    u ^ 2 - u + 1 = 3 * v ^ 3 ↔ (u = 2 ∧ v = 1) ∨ (u = -1 ∧ v = 1) := by
  have hsub : u ^ 2 - u + 1 = (-u) ^ 2 + (-u) + 1 := by ring
  rw [hsub, sq_add_self_add_one_eq_three_mul_cube_iff]
  constructor
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl ⟨by omega, hv⟩
    · exact Or.inr ⟨by omega, hv⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl ⟨by omega, hv⟩
    · exact Or.inr ⟨by omega, hv⟩

/-! ### Delone–Nagell equation $u^3 \mp 2 v^3 = 1$ -/

section DeloneNagell

/-- Elements $a_0 + a_1 \theta + a_2 \theta^2 \in \mathbb{Z}[\sqrt[3]{2}]$ ($\theta^3 = 2$). -/
@[ext]
private structure CbrtTwoInt where
  a₀ : ℤ
  a₁ : ℤ
  a₂ : ℤ
  deriving DecidableEq

private instance : Zero CbrtTwoInt := ⟨⟨0, 0, 0⟩⟩

private instance : One CbrtTwoInt := ⟨⟨1, 0, 0⟩⟩

private instance : Add CbrtTwoInt := ⟨fun x y ↦ ⟨x.a₀ + y.a₀, x.a₁ + y.a₁, x.a₂ + y.a₂⟩⟩

private instance : Neg CbrtTwoInt := ⟨fun x ↦ ⟨-x.a₀, -x.a₁, -x.a₂⟩⟩

private instance : Sub CbrtTwoInt := ⟨fun x y ↦ ⟨x.a₀ - y.a₀, x.a₁ - y.a₁, x.a₂ - y.a₂⟩⟩

private instance : Mul CbrtTwoInt :=
  ⟨fun x y ↦
    ⟨x.a₀ * y.a₀ + 2 * (x.a₁ * y.a₂ + x.a₂ * y.a₁),
      x.a₀ * y.a₁ + x.a₁ * y.a₀ + 2 * x.a₂ * y.a₂,
      x.a₀ * y.a₂ + x.a₁ * y.a₁ + x.a₂ * y.a₀⟩⟩

private instance : NatCast CbrtTwoInt := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

private instance : IntCast CbrtTwoInt := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

@[simp] private lemma cbrtTwo_a₀_zero : (0 : CbrtTwoInt).a₀ = 0 := rfl

@[simp] private lemma cbrtTwo_a₁_zero : (0 : CbrtTwoInt).a₁ = 0 := rfl

@[simp] private lemma cbrtTwo_a₂_zero : (0 : CbrtTwoInt).a₂ = 0 := rfl

@[simp] private lemma cbrtTwo_a₀_one : (1 : CbrtTwoInt).a₀ = 1 := rfl

@[simp] private lemma cbrtTwo_a₁_one : (1 : CbrtTwoInt).a₁ = 0 := rfl

@[simp] private lemma cbrtTwo_a₂_one : (1 : CbrtTwoInt).a₂ = 0 := rfl

@[simp] private lemma cbrtTwo_a₀_add (x y : CbrtTwoInt) : (x + y).a₀ = x.a₀ + y.a₀ := rfl

@[simp] private lemma cbrtTwo_a₁_add (x y : CbrtTwoInt) : (x + y).a₁ = x.a₁ + y.a₁ := rfl

@[simp] private lemma cbrtTwo_a₂_add (x y : CbrtTwoInt) : (x + y).a₂ = x.a₂ + y.a₂ := rfl

@[simp] private lemma cbrtTwo_a₀_neg (x : CbrtTwoInt) : (-x).a₀ = -x.a₀ := rfl

@[simp] private lemma cbrtTwo_a₁_neg (x : CbrtTwoInt) : (-x).a₁ = -x.a₁ := rfl

@[simp] private lemma cbrtTwo_a₂_neg (x : CbrtTwoInt) : (-x).a₂ = -x.a₂ := rfl

@[simp] private lemma cbrtTwo_a₀_sub (x y : CbrtTwoInt) : (x - y).a₀ = x.a₀ - y.a₀ := rfl

@[simp] private lemma cbrtTwo_a₁_sub (x y : CbrtTwoInt) : (x - y).a₁ = x.a₁ - y.a₁ := rfl

@[simp] private lemma cbrtTwo_a₂_sub (x y : CbrtTwoInt) : (x - y).a₂ = x.a₂ - y.a₂ := rfl

@[simp] private lemma cbrtTwo_a₀_mul (x y : CbrtTwoInt) :
    (x * y).a₀ = x.a₀ * y.a₀ + 2 * (x.a₁ * y.a₂ + x.a₂ * y.a₁) := rfl

@[simp] private lemma cbrtTwo_a₁_mul (x y : CbrtTwoInt) :
    (x * y).a₁ = x.a₀ * y.a₁ + x.a₁ * y.a₀ + 2 * x.a₂ * y.a₂ := rfl

@[simp] private lemma cbrtTwo_a₂_mul (x y : CbrtTwoInt) :
    (x * y).a₂ = x.a₀ * y.a₂ + x.a₁ * y.a₁ + x.a₂ * y.a₀ := rfl

@[simp] private lemma cbrtTwo_a₀_natCast (n : ℕ) : (n : CbrtTwoInt).a₀ = n := rfl

@[simp] private lemma cbrtTwo_a₁_natCast (n : ℕ) : (n : CbrtTwoInt).a₁ = 0 := rfl

@[simp] private lemma cbrtTwo_a₂_natCast (n : ℕ) : (n : CbrtTwoInt).a₂ = 0 := rfl

@[simp] private lemma cbrtTwo_a₀_intCast (n : ℤ) : (n : CbrtTwoInt).a₀ = n := rfl

@[simp] private lemma cbrtTwo_a₁_intCast (n : ℤ) : (n : CbrtTwoInt).a₁ = 0 := rfl

@[simp] private lemma cbrtTwo_a₂_intCast (n : ℤ) : (n : CbrtTwoInt).a₂ = 0 := rfl

private instance : CommRing CbrtTwoInt where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := fun n x ↦ ⟨(n : ℤ) * x.a₀, (n : ℤ) * x.a₁, (n : ℤ) * x.a₂⟩
  nsmul_zero x := by ext <;> change ((0 : ℕ) : ℤ) * _ = 0 <;> simp
  nsmul_succ n x := by
    ext <;> change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _ <;> push_cast <;> ring
  zsmul := fun n x ↦ ⟨n * x.a₀, n * x.a₁, n * x.a₂⟩
  zsmul_zero' x := by ext <;> change (0 : ℤ) * _ = 0 <;> simp
  zsmul_succ' n x := by
    ext <;> change ((n.succ : ℕ) : ℤ) * _ = (n : ℤ) * _ + _ <;> push_cast <;> ring
  zsmul_neg' n x := by
    ext <;> change Int.negSucc n * _ = -(((n.succ : ℕ) : ℤ) * _)
    · rw [Int.negSucc_eq]; push_cast; ring
    · rw [Int.negSucc_eq]; push_cast; ring
    · rw [Int.negSucc_eq]; push_cast; ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]
  mul_comm a b := by ext <;> simp <;> ring

@[simp] private lemma cbrtTwo_a₀_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : CbrtTwoInt).a₀ = n := rfl

@[simp] private lemma cbrtTwo_a₁_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : CbrtTwoInt).a₁ = 0 := rfl

@[simp] private lemma cbrtTwo_a₂_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : CbrtTwoInt).a₂ = 0 := rfl

@[simp] private lemma cbrtTwo_a₀_zsmul (n : ℤ) (x : CbrtTwoInt) :
    (n • x).a₀ = n * x.a₀ := rfl

@[simp] private lemma cbrtTwo_a₁_zsmul (n : ℤ) (x : CbrtTwoInt) :
    (n • x).a₁ = n * x.a₁ := rfl

@[simp] private lemma cbrtTwo_a₂_zsmul (n : ℤ) (x : CbrtTwoInt) :
    (n • x).a₂ = n * x.a₂ := rfl

private def cbrtTwoNorm (x : CbrtTwoInt) : ℤ :=
  x.a₀ ^ 3 + 2 * x.a₁ ^ 3 + 4 * x.a₂ ^ 3 - 6 * x.a₀ * x.a₁ * x.a₂

private lemma cbrtTwoNorm_mul (x y : CbrtTwoInt) :
    cbrtTwoNorm (x * y) = cbrtTwoNorm x * cbrtTwoNorm y := by
  simp only [cbrtTwoNorm, cbrtTwo_a₀_mul, cbrtTwo_a₁_mul, cbrtTwo_a₂_mul]
  ring

private lemma cbrtTwoNorm_mk_zero (u v : ℤ) :
    cbrtTwoNorm ⟨u, -v, 0⟩ = u ^ 3 - 2 * v ^ 3 := by
  simp only [cbrtTwoNorm]
  ring

private lemma exists_cbrtTwo_real :
    ∃ r : ℝ, (5 : ℝ) / 4 ≤ r ∧ r ≤ 63 / 50 ∧ r ^ 3 = 2 := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ 3) (Set.Icc ((5 : ℝ) / 4) (63 / 50)) :=
    (continuous_pow 3).continuousOn
  have h2 : (2 : ℝ) ∈ Set.Icc (((5 : ℝ) / 4) ^ 3) ((63 / 50 : ℝ) ^ 3) := by
    constructor <;> norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (5 : ℝ) / 4 ≤ 63 / 50)
    hcont h2
  exact ⟨r, hr_mem.1, hr_mem.2, hr_eq⟩

private noncomputable def cbrtTwoReal : ℝ :=
  Classical.choose exists_cbrtTwo_real

private lemma cbrtTwoReal_lo : (5 : ℝ) / 4 ≤ cbrtTwoReal :=
  (Classical.choose_spec exists_cbrtTwo_real).1

private lemma cbrtTwoReal_hi : cbrtTwoReal ≤ 63 / 50 :=
  (Classical.choose_spec exists_cbrtTwo_real).2.1

private lemma cbrtTwoReal_cube : cbrtTwoReal ^ 3 = 2 :=
  (Classical.choose_spec exists_cbrtTwo_real).2.2

private noncomputable def evalReal (x : CbrtTwoInt) : ℝ :=
  (x.a₀ : ℝ) + (x.a₁ : ℝ) * cbrtTwoReal + (x.a₂ : ℝ) * cbrtTwoReal ^ 2

private lemma evalReal_one : evalReal 1 = 1 := by
  simp [evalReal]

private lemma evalReal_mul (x y : CbrtTwoInt) :
    evalReal (x * y) = evalReal x * evalReal y := by
  simp only [evalReal, cbrtTwo_a₀_mul, cbrtTwo_a₁_mul, cbrtTwo_a₂_mul, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  linear_combination
    -(((x.a₁ : ℝ) * (y.a₂ : ℝ) + (x.a₂ : ℝ) * (y.a₁ : ℝ) +
      (x.a₂ : ℝ) * (y.a₂ : ℝ) * cbrtTwoReal) * cbrtTwoReal_cube)

private lemma evalReal_mul_quad_eq_four_norm (x : CbrtTwoInt) :
    evalReal x *
        ((2 * (x.a₀ : ℝ) - (x.a₁ : ℝ) * cbrtTwoReal - (x.a₂ : ℝ) * cbrtTwoReal ^ 2) ^ 2 +
          3 * ((x.a₁ : ℝ) * cbrtTwoReal - (x.a₂ : ℝ) * cbrtTwoReal ^ 2) ^ 2) =
      4 * (cbrtTwoNorm x : ℝ) := by
  simp only [evalReal, cbrtTwoNorm, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  linear_combination
    (4 * (x.a₁ : ℝ) ^ 3 + 4 * (x.a₂ : ℝ) ^ 3 * cbrtTwoReal ^ 3 -
      12 * (x.a₀ : ℝ) * (x.a₁ : ℝ) * (x.a₂ : ℝ) +
      8 * (x.a₂ : ℝ) ^ 3) * cbrtTwoReal_cube

private lemma evalReal_pos_of_norm_eq_one {x : CbrtTwoInt} (hx : cbrtTwoNorm x = 1) :
    0 < evalReal x := by
  have hid := evalReal_mul_quad_eq_four_norm x
  rw [hx, Int.cast_one, mul_one] at hid
  have hq : 0 ≤
      (2 * (x.a₀ : ℝ) - (x.a₁ : ℝ) * cbrtTwoReal - (x.a₂ : ℝ) * cbrtTwoReal ^ 2) ^ 2 +
        3 * ((x.a₁ : ℝ) * cbrtTwoReal - (x.a₂ : ℝ) * cbrtTwoReal ^ 2) ^ 2 := by
    positivity
  rcases eq_or_lt_of_le hq with h0 | hpos
  · exfalso
    rw [← h0, mul_zero] at hid
    norm_num at hid
  · nlinarith

private def eps : CbrtTwoInt := ⟨-1, 1, 0⟩

private def eta : CbrtTwoInt := ⟨1, 1, 1⟩

private lemma eps_mul_eta : eps * eta = 1 := by
  ext <;> simp [eps, eta]

private lemma eta_mul_eps : eta * eps = 1 := by
  rw [mul_comm, eps_mul_eta]

private lemma norm_eps : cbrtTwoNorm eps = 1 := by
  simp [cbrtTwoNorm, eps]

private lemma norm_eta : cbrtTwoNorm eta = 1 := by
  simp [cbrtTwoNorm, eta]

private lemma evalReal_eta_bounds : 3 < evalReal eta ∧ evalReal eta < 4 := by
  have hlo := cbrtTwoReal_lo
  have hhi := cbrtTwoReal_hi
  have heta : evalReal eta = 1 + cbrtTwoReal + cbrtTwoReal ^ 2 := by
    simp [evalReal, eta]
  constructor <;> nlinarith

private lemma evalReal_eps_mul_eta : evalReal eps * evalReal eta = 1 := by
  rw [← evalReal_mul, eps_mul_eta, evalReal_one]

private lemma eq_one_of_norm_eq_one_of_one_le_lt_eta {x : CbrtTwoInt}
    (hx : cbrtTwoNorm x = 1) (hge : 1 ≤ evalReal x) (hlt : evalReal x < evalReal eta) :
    x = 1 := by
  have hid := evalReal_mul_quad_eq_four_norm x
  rw [hx, Int.cast_one, mul_one] at hid
  set B : ℝ := (x.a₁ : ℝ) * cbrtTwoReal
  set C : ℝ := (x.a₂ : ℝ) * cbrtTwoReal ^ 2
  have hq_le : (2 * (x.a₀ : ℝ) - B - C) ^ 2 + 3 * (B - C) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * (x.a₀ : ℝ) - B - C), sq_nonneg (B - C)]
  have h_sum1 : |2 * (x.a₀ : ℝ) - B - C| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B - C)]
  have h_sum2 : (x.a₀ : ℝ) + B + C < 4 := by
    have := evalReal_eta_bounds.2
    have he : evalReal x = (x.a₀ : ℝ) + B + C := rfl
    linarith
  have ha0_hi : x.a₀ ≤ 1 := by
    have : 3 * (x.a₀ : ℝ) < 6 := by
      have := (abs_le.mp h_sum1).2
      linarith
    have : (x.a₀ : ℝ) < 2 := by linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
  have ha0_lo : 0 ≤ x.a₀ := by
    have h1 : -1 ≤ 3 * (x.a₀ : ℝ) := by
      have hmin := (abs_le.mp h_sum1).1
      have he : 1 ≤ (x.a₀ : ℝ) + B + C := hge
      linarith
    have h2 : (-1 : ℝ) < 3 * (x.a₀ : ℝ) := by
      have hmin := (abs_le.mp h_sum1).1
      have he : 1 ≤ (x.a₀ : ℝ) + B + C := hge
      by_contra hle3
      have hle_eq : 3 * (x.a₀ : ℝ) = -1 := by linarith
      have h3 : (3 * x.a₀ : ℤ) = -1 := by exact_mod_cast hle_eq
      omega
    have h4 : (-1 : ℝ) < x.a₀ := by linarith
    have h5 : (-1 : ℤ) < x.a₀ := by exact_mod_cast h4
    omega
  have hBC_diff : (B - C) ^ 2 ≤ 4 / 3 := by
    nlinarith [sq_nonneg (2 * (x.a₀ : ℝ) - B - C)]
  have hBC_abs : -(6 / 5 : ℝ) < B - C ∧ B - C < 6 / 5 := by
    constructor <;> nlinarith
  have hBC_sum : 0 ≤ B + C ∧ B + C < 4 := by
    have ha0_le1 : (x.a₀ : ℝ) ≤ 1 := by exact_mod_cast ha0_hi
    have ha0_ge0 : (0 : ℝ) ≤ x.a₀ := by exact_mod_cast ha0_lo
    have he : evalReal x = (x.a₀ : ℝ) + B + C := rfl
    constructor <;> linarith
  have hB_bounds : -(3 / 5 : ℝ) < B ∧ B < 13 / 5 := by
    constructor <;> linarith
  have hC_bounds : -(3 / 5 : ℝ) < C ∧ C < 13 / 5 := by
    constructor <;> linarith
  have hlo := cbrtTwoReal_lo
  have hhi := cbrtTwoReal_hi
  have ha1_lo : 0 ≤ x.a₁ := by
    by_contra hlt1
    have hle1 : (x.a₁ : ℝ) ≤ -1 := by exact_mod_cast (show x.a₁ ≤ -1 by omega)
    have hB_le : B ≤ -5 / 4 := by dsimp [B]; nlinarith
    linarith
  have ha1_hi : x.a₁ ≤ 2 := by
    by_contra hgt1
    have hge3 : (3 : ℝ) ≤ x.a₁ := by exact_mod_cast (show 3 ≤ x.a₁ by omega)
    have hB_ge : 15 / 4 ≤ B := by dsimp [B]; nlinarith
    linarith
  have ha2_lo : 0 ≤ x.a₂ := by
    by_contra hlt2
    have hle2 : (x.a₂ : ℝ) ≤ -1 := by exact_mod_cast (show x.a₂ ≤ -1 by omega)
    have hC_le : C ≤ -25 / 16 := by dsimp [C]; nlinarith
    linarith
  have ha2_hi : x.a₂ ≤ 1 := by
    by_contra hgt2
    have hge2 : (2 : ℝ) ≤ x.a₂ := by exact_mod_cast (show 2 ≤ x.a₂ by omega)
    have hC_ge : 25 / 8 ≤ C := by dsimp [C]; nlinarith
    linarith
  obtain ⟨a₀, a₁, a₂⟩ := x
  dsimp only at ha0_lo ha0_hi ha1_lo ha1_hi ha2_lo ha2_hi hlt
  rw [cbrtTwoNorm] at hx
  dsimp only at hx
  interval_cases a₀ <;> interval_cases a₁ <;> interval_cases a₂ <;> norm_num at hx
  · rfl
  · exfalso
    have he : evalReal ⟨1, 1, 1⟩ = evalReal eta := rfl
    linarith

private noncomputable def epsUnit : CbrtTwoIntˣ :=
  ⟨eps, eta, eps_mul_eta, eta_mul_eps⟩

private lemma epsUnit_val : (epsUnit : CbrtTwoInt) = eps := rfl

private lemma epsUnit_inv_val : ((epsUnit⁻¹ : CbrtTwoIntˣ) : CbrtTwoInt) = eta := rfl

private lemma evalReal_ge_one_case :
    ∀ k : ℕ, ∀ x : CbrtTwoInt, cbrtTwoNorm x = 1 → 1 ≤ evalReal x → ⌊evalReal x⌋₊ = k →
      ∃ n : ℤ, x = (epsUnit ^ n : CbrtTwoIntˣ).val := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx hge hk
    by_cases hlt : evalReal x < evalReal eta
    · refine ⟨0, ?_⟩
      simpa using eq_one_of_norm_eq_one_of_one_le_lt_eta hx hge hlt
    · push Not at hlt
      let y : CbrtTwoInt := x * eps
      have hy_norm : cbrtTwoNorm y = 1 := by
        dsimp [y]; rw [cbrtTwoNorm_mul, hx, norm_eps, mul_one]
      have hy_eval : evalReal y = evalReal x / evalReal eta := by
        dsimp [y]
        rw [evalReal_mul]
        have heta_pos : 0 < evalReal eta := evalReal_pos_of_norm_eq_one norm_eta
        have hmul : evalReal x * evalReal eps * evalReal eta = evalReal x := by
          rw [mul_assoc, evalReal_eps_mul_eta, mul_one]
        rw [eq_div_iff heta_pos.ne']
        exact hmul
      have heta_gt3 : 3 < evalReal eta := evalReal_eta_bounds.1
      have hy_ge1 : 1 ≤ evalReal y := by
        rw [hy_eval, one_le_div (by linarith)]
        exact hlt
      have hx_lt_k1 : evalReal x < (k : ℝ) + 1 := by
        rw [← hk]
        exact Nat.lt_floor_add_one (evalReal x)
      have hk_ge3 : 3 ≤ k := by
        have : (3 : ℝ) < (k : ℝ) + 1 := by linarith
        exact_mod_cast (by linarith : (2 : ℝ) < k)
      have hy_lt_k : evalReal y < (k : ℝ) := by
        rw [hy_eval, div_lt_iff₀ (by linarith)]
        have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk_ge3
        nlinarith
      have hm_lt : ⌊evalReal y⌋₊ < k :=
        (Nat.floor_lt (by linarith : 0 ≤ evalReal y)).mpr hy_lt_k
      obtain ⟨m, hm⟩ := ih ⌊evalReal y⌋₊ hm_lt y hy_norm hy_ge1 rfl
      refine ⟨m - 1, ?_⟩
      have hx_eq : x = y * eta := by
        dsimp [y]
        rw [mul_assoc, eps_mul_eta, mul_one]
      rw [hx_eq, hm, sub_eq_add_neg, zpow_add, zpow_neg, zpow_one, Units.val_mul,
        epsUnit_inv_val]

private lemma exists_epsUnit_zpow_of_norm_eq_one {x : CbrtTwoInt} (hx : cbrtTwoNorm x = 1) :
    ∃ n : ℤ, x = (epsUnit ^ n : CbrtTwoIntˣ).val := by
  have hx_pos : 0 < evalReal x := evalReal_pos_of_norm_eq_one hx
  by_cases hge : 1 ≤ evalReal x
  · exact evalReal_ge_one_case ⌊evalReal x⌋₊ x hx hge rfl
  · push Not at hge
    suffices ∀ m : ℕ, ∀ z : CbrtTwoInt, cbrtTwoNorm z = 1 → 0 < evalReal z → evalReal z < 1 →
        ⌊1 / evalReal z⌋₊ = m → ∃ n : ℤ, z = (epsUnit ^ n : CbrtTwoIntˣ).val from
      this ⌊1 / evalReal x⌋₊ x hx hx_pos hge rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro z hz hz_pos hz_lt1 hm
      let w : CbrtTwoInt := z * eta
      have hw_norm : cbrtTwoNorm w = 1 := by
        dsimp [w]; rw [cbrtTwoNorm_mul, hz, norm_eta, mul_one]
      have hw_eval : evalReal w = evalReal z * evalReal eta := evalReal_mul z eta
      by_cases hw_ge1 : 1 ≤ evalReal w
      · obtain ⟨n, hn⟩ := evalReal_ge_one_case ⌊evalReal w⌋₊ w hw_norm hw_ge1 rfl
        refine ⟨n + 1, ?_⟩
        have hz_eq : z = w * eps := by
          dsimp [w]; rw [mul_assoc, eta_mul_eps, mul_one]
        rw [hz_eq, hn, zpow_add, zpow_one, Units.val_mul, epsUnit_val]
      · push Not at hw_ge1
        have hw_pos : 0 < evalReal w := evalReal_pos_of_norm_eq_one hw_norm
        have hinv_w : 1 / evalReal w = (1 / evalReal z) / evalReal eta := by
          rw [hw_eval]
          ring
        have hinv_z_gt1 : 1 < 1 / evalReal z := (one_lt_div hz_pos).mpr hz_lt1
        have heta_gt3 : 3 < evalReal eta := evalReal_eta_bounds.1
        have hm_ge1 : 1 ≤ m := by
          have : 1 ≤ ⌊1 / evalReal z⌋₊ := Nat.floor_pos.mpr hinv_z_gt1.le
          omega
        have hinv_z_lt : 1 / evalReal z < (m : ℝ) + 1 := by
          rw [← hm]
          exact Nat.lt_floor_add_one (1 / evalReal z)
        have hinv_w_lt_m : 1 / evalReal w < (m : ℝ) := by
          rw [hinv_w, div_lt_iff₀ (by linarith)]
          have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge1
          nlinarith
        have hinv_w_nonneg : 0 ≤ 1 / evalReal w := by positivity
        have hfl_lt : ⌊1 / evalReal w⌋₊ < m := (Nat.floor_lt hinv_w_nonneg).mpr hinv_w_lt_m
        obtain ⟨n, hn⟩ := ih ⌊1 / evalReal w⌋₊ hfl_lt w hw_norm hw_pos hw_ge1 rfl
        refine ⟨n + 1, ?_⟩
        have hz_eq : z = w * eps := by
          dsimp [w]; rw [mul_assoc, eta_mul_eps, mul_one]
        rw [hz_eq, hn, zpow_add, zpow_one, Units.val_mul, epsUnit_val]

private lemma eta_pow_a₂_pos (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ (eta ^ m).a₀ ∧ 1 ≤ (eta ^ m).a₁ ∧ 1 ≤ (eta ^ m).a₂ := by
  induction m, hm using Nat.le_induction with
  | base => simp [eta]
  | succ k _ ih =>
    rcases ih with ⟨h0, h1, h2⟩
    rw [pow_succ, cbrtTwo_a₀_mul, cbrtTwo_a₁_mul, cbrtTwo_a₂_mul]
    have ha0 : eta.a₀ = 1 := rfl
    have ha1 : eta.a₁ = 1 := rfl
    have ha2 : eta.a₂ = 1 := rfl
    rw [ha0, ha1, ha2]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma eps_pow_three :
    eps ^ 3 = 1 + (3 : ℤ) • (⟨0, 1, -1⟩ : CbrtTwoInt) := by
  ext <;> simp [eps, pow_three]

private lemma three_dvd_one_add_three_smul_pow_sub_one (β : CbrtTwoInt) (m : ℕ) :
    ∃ r : CbrtTwoInt, (1 + (3 : ℤ) • β) ^ m = 1 + (3 : ℤ) • r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨r, hr⟩
    rw [pow_succ, hr]
    refine ⟨r + β + (3 : ℤ) • (r * β), ?_⟩
    ext <;> simp <;> ring

private lemma eps_pow_three_mul_add_two_a₂_ne_zero (m : ℕ) :
    (eps ^ (3 * m + 2)).a₂ ≠ 0 := by
  let β : CbrtTwoInt := ⟨0, 1, -1⟩
  have hpow : eps ^ (3 * m + 2) = eps ^ 2 * (1 + (3 : ℤ) • β) ^ m := by
    rw [pow_add, pow_mul, eps_pow_three, mul_comm]
  obtain ⟨r, hr⟩ := three_dvd_one_add_three_smul_pow_sub_one β m
  rw [hpow, hr]
  have ha2 : (eps ^ 2 * (1 + (3 : ℤ) • r)).a₂ =
      1 + 3 * (r.a₂ - 2 * r.a₁ + r.a₀) := by
    have he2 : eps ^ 2 = ⟨1, -2, 1⟩ := by ext <;> simp [eps, sq]
    rw [he2]
    simp only [cbrtTwo_a₂_mul, cbrtTwo_a₀_add, cbrtTwo_a₁_add, cbrtTwo_a₂_add,
      cbrtTwo_a₀_one, cbrtTwo_a₁_one, cbrtTwo_a₂_one, cbrtTwo_a₀_zsmul,
      cbrtTwo_a₁_zsmul, cbrtTwo_a₂_zsmul]
    ring
  rw [ha2]
  omega

private lemma padicValNat_three_add_two_le (k : ℕ) (hk : 2 ≤ k) :
    padicValNat 3 k + 2 ≤ k := by
  have hk_pos : 0 < k := by omega
  have hpow : 3 ^ padicValNat 3 k ≤ k := by
    rw [Nat.padicValNat_def]
    exact Nat.le_of_dvd hk_pos (pow_multiplicity_dvd 3 k)
  have hv_le : ∀ w : ℕ, 1 ≤ w → w + 2 ≤ 3 ^ w := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => norm_num
    | succ u _ ih =>
      have : 1 ≤ 3 ^ u := Nat.one_le_pow u 3 (by decide)
      rw [pow_succ]
      omega
  by_cases hv0 : padicValNat 3 k = 0
  · omega
  · have := hv_le (padicValNat 3 k) (Nat.one_le_iff_ne_zero.mpr hv0)
    omega

private lemma three_pow_dvd_choose_mul_three_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (3 : ℤ) ^ (padicValNat 3 m + 2) ∣ (m.choose k : ℤ) * 3 ^ k := by
  norm_cast
  have hchoose : k * m.choose k = m * (m - 1).choose (k - 1) := by
    cases m with
    | zero => omega
    | succ m' =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        rw [mul_comm (k' + 1) _, ← Nat.add_one_mul_choose_eq]
  have hmul : k * (m.choose k * 3 ^ k) = 3 * m * ((m - 1).choose (k - 1) * 3 ^ (k - 1)) := by
    have h3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [h3]
    calc k * (m.choose k * (3 * 3 ^ (k - 1)))
        = 3 * (k * m.choose k) * 3 ^ (k - 1) := by ring
      _ = 3 * (m * (m - 1).choose (k - 1)) * 3 ^ (k - 1) := by rw [hchoose]
      _ = 3 * m * ((m - 1).choose (k - 1) * 3 ^ (k - 1)) := by ring
  have h3p : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Nat.padicValNat_def]
  by_cases hzero : m.choose k * 3 ^ k = 0
  · rw [hzero]
    exact dvd_zero _
  · have hcho_pos : 0 < (m - 1).choose (k - 1) * 3 ^ (k - 1) := by
      by_contra h0
      have h0' : (m - 1).choose (k - 1) * 3 ^ (k - 1) = 0 := by omega
      rw [h0', mul_zero] at hmul
      have hk0 : k ≠ 0 := by omega
      rcases Nat.mul_eq_zero.mp hmul with rfl | hmc
      · exact hk0 rfl
      · exact hzero hmc
    have hm_ne : m ≠ 0 := by omega
    have hk_ne : k ≠ 0 := by omega
    have h3_ne : (3 : ℕ) ≠ 0 := by decide
    have hchm_ne : (m - 1).choose (k - 1) ≠ 0 := fun h ↦ by simp [h] at hcho_pos
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hzero]
    have hval_eq :
        multiplicity 3 (k * (m.choose k * 3 ^ k)) =
          multiplicity 3 (3 * m * ((m - 1).choose (k - 1) * 3 ^ (k - 1))) :=
      congrArg (multiplicity 3) hmul
    rw [Nat.multiplicity_mul hk_ne hzero,
      Nat.multiplicity_mul (by positivity) hcho_pos.ne',
      Nat.multiplicity_mul h3_ne hm_ne,
      Nat.multiplicity_self (by decide),
      Nat.multiplicity_mul hchm_ne (by positivity),
      Nat.multiplicity_prime_pow (p := 3)] at hval_eq
    have hv_k : multiplicity 3 k + 2 ≤ k := by
      rw [← Nat.padicValNat_def]
      exact padicValNat_three_add_two_le k hk
    omega

private lemma one_add_three_smul_pow_sub_linear (β : CbrtTwoInt) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r : CbrtTwoInt,
      (1 + (3 : ℤ) • β) ^ m =
        1 + (3 * m : ℤ) • β + (3 : ℤ) ^ (padicValNat 3 m + 2) • r := by
  have hbin : (1 + (3 : ℤ) • β) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : CbrtTwoInt) * ((3 : ℤ) • β) ^ k := by
    rw [add_comm 1 ((3 : ℤ) • β), add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  have hsplit : ∑ k ∈ Finset.range (m + 1), (m.choose k : CbrtTwoInt) * ((3 : ℤ) • β) ^ k =
      1 + (3 * m : ℤ) • β +
        ∑ k ∈ Finset.Ico 2 (m + 1), (m.choose k : CbrtTwoInt) * ((3 : ℤ) • β) ^ k := by
    have h0 : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h1 : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [h0, Finset.sum_insert (by simp), h1, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
      pow_one]
    have hsm : (m : CbrtTwoInt) * ((3 : ℤ) • β) = (3 * (m : ℤ)) • β := by
      ext <;> simp <;> ring
    rw [hsm, add_assoc]
  have hdvd_sum : ∀ k ∈ Finset.Ico 2 (m + 1),
      ∃ rk : CbrtTwoInt,
        (m.choose k : CbrtTwoInt) * ((3 : ℤ) • β) ^ k =
          (3 : ℤ) ^ (padicValNat 3 m + 2) • rk := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    obtain ⟨q, hq⟩ := three_pow_dvd_choose_mul_three_pow hm hk2
    refine ⟨q • β ^ k, ?_⟩
    have h3sm : (3 : ℤ) • β = (3 : CbrtTwoInt) * β := by ext <;> simp
    rw [h3sm, mul_pow, ← mul_assoc]
    have hnatcast : (m.choose k : CbrtTwoInt) * (3 : CbrtTwoInt) ^ k =
        (((m.choose k : ℤ) * 3 ^ k : ℤ) : CbrtTwoInt) := by
      ext <;> simp
    rw [hnatcast, hq]
    ext <;> simp <;> ring
  choose rk hrk using hdvd_sum
  refine ⟨∑ k ∈ Finset.Ico 2 (m + 1),
      if hk : k ∈ Finset.Ico 2 (m + 1) then rk k hk else 0, ?_⟩
  rw [hbin, hsplit]
  congr 1
  calc ∑ k ∈ Finset.Ico 2 (m + 1), (m.choose k : CbrtTwoInt) * ((3 : ℤ) • β) ^ k
      = ∑ k ∈ Finset.Ico 2 (m + 1),
          (3 : ℤ) ^ (padicValNat 3 m + 2) •
            (if hk : k ∈ Finset.Ico 2 (m + 1) then rk k hk else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [dite_eq_left hk, hrk k hk]
    _ = (3 : ℤ) ^ (padicValNat 3 m + 2) •
          ∑ k ∈ Finset.Ico 2 (m + 1),
            (if hk : k ∈ Finset.Ico 2 (m + 1) then rk k hk else 0) := by
        rw [← Finset.smul_sum]

private lemma not_three_pow_add_two_dvd_three_mul (m : ℕ) (hm : 1 ≤ m) :
    ¬ (3 : ℤ) ^ (padicValNat 3 m + 2) ∣ (3 * m : ℤ) := by
  intro hdvd
  have hnat : 3 ^ (padicValNat 3 m + 2) ∣ 3 * m := Int.natCast_dvd_natCast.mp hdvd
  have h3p : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm0 : m ≠ 0 := by omega
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (by decide) (by positivity),
    Nat.multiplicity_mul (by decide) hm0, Nat.multiplicity_self (by decide)] at hnat
  omega

private lemma not_three_pow_add_two_dvd_six_mul (m : ℕ) (hm : 1 ≤ m) :
    ¬ (3 : ℤ) ^ (padicValNat 3 m + 2) ∣ (6 * m : ℤ) := by
  intro hdvd
  have hnat : 3 ^ (padicValNat 3 m + 2) ∣ 6 * m := Int.natCast_dvd_natCast.mp hdvd
  have h3p : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm0 : m ≠ 0 := by omega
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (by decide) (by positivity),
    show 6 * m = 2 * (3 * m) by ring,
    Nat.multiplicity_mul (by decide) (by positivity),
    multiplicity_primes (p := 3) (q := 2) (by decide),
    zero_add, Nat.multiplicity_mul (by decide) hm0, Nat.multiplicity_self (by decide)] at hnat
  omega

private lemma eps_pow_a₂_eq_zero_iff (n : ℤ) :
    ((epsUnit ^ n : CbrtTwoIntˣ).val).a₂ = 0 ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro ha2
    rcases lt_or_ge n 0 with hn_neg | hn_nonneg
    · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
      have hm1 : 1 ≤ m := by omega
      have hval : (epsUnit ^ n : CbrtTwoIntˣ).val = eta ^ m := by
        have hn' : n = -(m : ℤ) := by omega
        rw [hn', zpow_neg, zpow_natCast, Units.inv_pow_eq_pow_inv, epsUnit_inv_val]
      rw [hval] at ha2
      have hge1 := (eta_pow_a₂_pos m hm1).2.2
      omega
    · obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le hn_nonneg
      have hval : (epsUnit ^ n : CbrtTwoIntˣ).val = eps ^ k := by
        rw [hk_eq, zpow_natCast, Units.val_pow_eq_pow_val, epsUnit_val]
      rw [hval] at ha2
      have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
      set m := k / 3
      set q := k % 3
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hq with hq0 | hq1 | hq2
      · rw [hdiv, hq0, add_zero] at ha2
        by_cases hm0 : m = 0
        · left; omega
        · exfalso
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          let β : CbrtTwoInt := ⟨0, 1, -1⟩
          obtain ⟨r, hr⟩ := one_add_three_smul_pow_sub_linear β hm1
          have hpow : eps ^ (3 * m) = (1 + (3 : ℤ) • β) ^ m := by
            rw [pow_mul, eps_pow_three]
          rw [hpow, hr] at ha2
          simp only [cbrtTwo_a₂_add, cbrtTwo_a₂_one, cbrtTwo_a₂_zsmul, β] at ha2
          have hdvd : (3 : ℤ) ^ (padicValNat 3 m + 2) ∣ (3 * m : ℤ) :=
            ⟨r.a₂, by linarith⟩
          exact not_three_pow_add_two_dvd_three_mul m hm1 hdvd
      · rw [hdiv, hq1] at ha2
        by_cases hm0 : m = 0
        · right; omega
        · exfalso
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          let β : CbrtTwoInt := ⟨0, 1, -1⟩
          obtain ⟨r, hr⟩ := one_add_three_smul_pow_sub_linear β hm1
          have hpow : eps ^ (3 * m + 1) = eps * (1 + (3 : ℤ) • β) ^ m := by
            rw [pow_add, pow_one, pow_mul, eps_pow_three, mul_comm]
          rw [hpow, hr] at ha2
          have ha2_eq : (eps * (1 + (3 * (m : ℤ)) • β +
              (3 : ℤ) ^ (padicValNat 3 m + 2) • r)).a₂ =
              6 * (m : ℤ) + (3 : ℤ) ^ (padicValNat 3 m + 2) * (-r.a₂ + r.a₁) := by
            simp only [cbrtTwo_a₂_mul, cbrtTwo_a₀_add, cbrtTwo_a₁_add, cbrtTwo_a₂_add,
              cbrtTwo_a₀_one, cbrtTwo_a₁_one, cbrtTwo_a₂_one, cbrtTwo_a₀_zsmul,
              cbrtTwo_a₁_zsmul, cbrtTwo_a₂_zsmul, eps, β]
            ring
          rw [ha2_eq] at ha2
          have hdvd : (3 : ℤ) ^ (padicValNat 3 m + 2) ∣ (6 * m : ℤ) :=
            ⟨r.a₂ - r.a₁, by linarith⟩
          exact not_three_pow_add_two_dvd_six_mul m hm1 hdvd
      · rw [hdiv, hq2] at ha2
        exact absurd ha2 (eps_pow_three_mul_add_two_a₂_ne_zero m)
  · rintro (rfl | rfl)
    · simp
    · simp [epsUnit_val, eps]

end DeloneNagell

/-- **Delone–Nagell theorem for $u^3 - 2 v^3 = 1$**: the only integer solutions to
$u^3 - 2 v^3 = 1$ are $(u, v) \in \{(1, 0), (-1, -1)\}$. -/
theorem cube_sub_two_mul_cube_eq_one_iff {u v : ℤ} :
    u ^ 3 - 2 * v ^ 3 = 1 ↔ (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = -1) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩
  let x : CbrtTwoInt := ⟨u, -v, 0⟩
  have hx_norm : cbrtTwoNorm x = 1 := by
    rw [cbrtTwoNorm_mk_zero]
    exact h
  obtain ⟨n, hn⟩ := exists_epsUnit_zpow_of_norm_eq_one hx_norm
  have ha2 : ((epsUnit ^ n : CbrtTwoIntˣ).val).a₂ = 0 := by
    rw [← hn]
  rcases (eps_pow_a₂_eq_zero_iff n).mp ha2 with rfl | rfl
  · rw [zpow_zero, Units.val_one] at hn
    have h0 := congrArg CbrtTwoInt.a₀ hn
    have h1 := congrArg CbrtTwoInt.a₁ hn
    simp only [x, cbrtTwo_a₀_one, cbrtTwo_a₁_one] at h0 h1
    exact Or.inl ⟨h0, by omega⟩
  · rw [zpow_one, epsUnit_val] at hn
    have h0 := congrArg CbrtTwoInt.a₀ hn
    have h1 := congrArg CbrtTwoInt.a₁ hn
    simp only [x, eps] at h0 h1
    exact Or.inr ⟨h0, by omega⟩

/-- **Delone–Nagell theorem for $u^3 + 2 v^3 = 1$**: the only integer solutions to
$u^3 + 2 v^3 = 1$ are $(u, v) \in \{(1, 0), (-1, 1)\}$. -/
theorem cube_add_two_mul_cube_eq_one_iff {u v : ℤ} :
    u ^ 3 + 2 * v ^ 3 = 1 ↔ (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 1) := by
  have hsub : u ^ 3 + 2 * v ^ 3 = u ^ 3 - 2 * (-v) ^ 3 := by ring
  rw [hsub, cube_sub_two_mul_cube_eq_one_iff]
  constructor
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl ⟨hu, by omega⟩
    · exact Or.inr ⟨hu, by omega⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl ⟨hu, by omega⟩
    · exact Or.inr ⟨hu, by omega⟩

end Int
