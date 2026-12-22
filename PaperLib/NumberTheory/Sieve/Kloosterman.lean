module
public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import PaperLib.NumberTheory.Sieve.Basic

/-!
# Kloosterman's Circle Method, Additive Orthogonality, and Modular Kloosterman and Ramanujan Sums
Circle-method, harmonic-analytic, and arithmetic theory of Kloosterman and Ramanujan sums:
`CircleMethod.stdExp` bridged to `Circle.exp`, Kluyver's Ramanujan sum `PaperLib.Nat.ramanujanSum`,
finite-ring Kloosterman sums (`AddChar.twistedKloostermanSum`, `AddChar.untwistedKloostermanSum`),
`Int.kroneckerDelta0` and `ZMod.stdExpChar` orthogonality, Kloosterman's circle method
(`CircleMethod.kloosterman_circle_method`) via `Int.AreFareyNeighbors`, and integer-modulus
Kloosterman sums `Int.kloostermanSum` with CRT multiplicativity and Kluyver's identity.

## Main declarations
- `PaperLib.Nat.ramanujanSum`, `Nat.ramanujanSum_prime_pow_eq`.
- `AddChar.twistedKloostermanSum`, `AddChar.untwistedKloostermanSum`, `AddChar.prodPhase`.
- `Int.kroneckerDelta0`, `ZMod.stdExpChar`, `CircleMethod.integral_stdExp_intCast_mul`,
  `ZMod.sum_stdExpChar_mul`.
- `Nat.modInvNat`, `CircleMethod.kloostermanCircleIntegrand`, `CircleMethod.kloostermanCircleTerm`,
  `CircleMethod.kloostermanCirclePairs`, `CircleMethod.kloosterman_circle_method`,
  `CircleMethod.kloosterman_circle_method_forall_iff`,
  `CircleMethod.sum_kloostermanCirclePairs_one_div_eq_half`.
- `Int.kloostermanSum`, `Int.kloostermanSum_mul_of_coprime`,
  `Int.kloostermanSum_zero_right_eq_ramanujanSum`.

## References

* Alex Iosevich, Gail Jardine, Brian McDonald, *Cycles of arbitrary length in distance graphs on
  $\mathbb{F}_q^d$*, arXiv:2101.00748 (2021) (source licensed under CC BY 4.0).
-/
public section
namespace CircleMethod
/-- Coercion bridge identifying `CircleMethod.stdExp` with `Circle.exp (2 * Real.pi * x)`. -/
theorem stdExp_eq_circleExp (x : ℝ) : stdExp x = Circle.exp (2 * Real.pi * x) := by
  rw [stdExp_def, Circle.coe_exp]; congr 1; push_cast; ring

/-- Left integer-shift periodicity $e(m + x) = e(x)$ for $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem stdExp_intCast_add (m : ℤ) (x : ℝ) : stdExp ((m : ℝ) + x) = stdExp x := by
  rw [add_comm, stdExp_add_intCast]
end CircleMethod
namespace Nat
open Finset ArithmeticFunction
open scoped Moebius

private lemma divisors_gcd_eq_filter {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (q.gcd n).divisors = q.divisors.filter (fun d ↦ d ∣ n) := by
  ext d; simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff, hq,
    false_and, not_false_eq_true, and_true]

/-- Divisor-filter formula $c_q(n) = \sum_{d \mid q,\, d \mid n} d\,\mu(q / d)$ for all
$q, n \in \mathbb{N}$. -/
theorem ramanujanSum_eq_sum_divisors_filter (q n : ℕ) :
    PaperLib.Nat.ramanujanSum q n =
      ∑ d ∈ q.divisors.filter (fun d ↦ d ∣ n), (d : ℤ) * μ (q / d) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [PaperLib.Nat.ramanujanSum_def, divisors_gcd_eq_filter hq]

/-- Prime-power evaluation of `PaperLib.Nat.ramanujanSum` for prime $p$ and $k \ge 1$. -/
theorem ramanujanSum_prime_pow_eq {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    PaperLib.Nat.ramanujanSum (p ^ k) n =
      if p ^ k ∣ n then (p ^ k : ℤ) - (p ^ (k - 1) : ℤ)
      else if p ^ (k - 1) ∣ n then -(p ^ (k - 1) : ℤ)
      else 0 := by
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [ramanujanSum_eq_sum_divisors_filter, sum_filter, Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hk_split : range (k + 1) = insert k (insert (k - 1) (range (k - 1))) := by
    ext j; simp only [mem_range, mem_insert]; omega
  rw [hk_split, sum_insert (by simp; omega), sum_insert (by simp)]
  have hrest : ∑ x ∈ range (k - 1),
      (if p ^ x ∣ n then ((p ^ x : ℕ) : ℤ) * μ (p ^ k / p ^ x) else 0) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    have hmu : μ (p ^ (k - j)) = 0 := by
      rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    rw [Nat.pow_div (by omega) hp.pos, hmu, mul_zero, ite_self]
  have hk_sub : k - (k - 1) = 1 := by omega
  rw [hrest, add_zero, Nat.div_self (Nat.pos_of_ne_zero hpk0), moebius_apply_one, mul_one,
    Nat.pow_div (by omega) hp.pos, hk_sub, pow_one, moebius_apply_prime hp]
  by_cases h1 : p ^ k ∣ n
  · have h2 : p ^ (k - 1) ∣ n := dvd_trans (pow_dvd_pow p (by omega)) h1
    simp [h1, h2]; ring
  · by_cases h2 : p ^ (k - 1) ∣ n <;> simp [h1, h2]

end Nat

namespace AddChar
section FiniteRingKloosterman
variable {R : Type*} [CommRing R] [Fintype Rˣ]
/-- Twisted Kloosterman sum $K(R, \psi, \chi; a, b) = \sum_{u \in R^\times} \chi(u)\,\psi(a u +
b u^{-1})$ over the finite unit group of a commutative ring $R$. -/
noncomputable def twistedKloostermanSum (ψ : R → ℂ) (χ : Rˣ → ℂ) (a b : R) : ℂ :=
  ∑ u : Rˣ, χ u * ψ (a * (u : R) + b * ↑u⁻¹)

/-- Definitional unfolding of `AddChar.twistedKloostermanSum`. -/
theorem twistedKloostermanSum_def (ψ : R → ℂ) (χ : Rˣ → ℂ) (a b : R) :
    twistedKloostermanSum ψ χ a b = ∑ u : Rˣ, χ u * ψ (a * (u : R) + b * ↑u⁻¹) := by rfl

/-- Untwisted Kloosterman sum $S(R, \psi; a, b) = \sum_{u \in R^\times} \psi(a u + b u^{-1})$. -/
noncomputable def untwistedKloostermanSum (ψ : R → ℂ) (a b : R) : ℂ :=
  twistedKloostermanSum ψ 1 a b

/-- Definitional unfolding of `AddChar.untwistedKloostermanSum`. -/
theorem untwistedKloostermanSum_def (ψ : R → ℂ) (a b : R) :
    untwistedKloostermanSum ψ a b = twistedKloostermanSum ψ 1 a b := by rfl

/-- Explicit sum formula for `AddChar.untwistedKloostermanSum`. -/
theorem untwistedKloostermanSum_eq_sum (ψ : R → ℂ) (a b : R) :
    untwistedKloostermanSum ψ a b = ∑ u : Rˣ, ψ (a * (u : R) + b * ↑u⁻¹) := by
  simp [untwistedKloostermanSum_def, twistedKloostermanSum_def]

/-- Pointwise congruence for `AddChar.twistedKloostermanSum`. -/
theorem twistedKloostermanSum_congr {ψ₁ ψ₂ : R → ℂ} {χ₁ χ₂ : Rˣ → ℂ}
    (hψ : ∀ x, ψ₁ x = ψ₂ x) (hχ : ∀ u, χ₁ u = χ₂ u) (a b : R) :
    twistedKloostermanSum ψ₁ χ₁ a b = twistedKloostermanSum ψ₂ χ₂ a b := by
  simp only [twistedKloostermanSum_def]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hχ u, hψ]

/-- Parameter-swap symmetry $K(R, \psi, \chi; a, b) = K(R, \psi, \chi \circ (\cdot)^{-1}; b, a)$. -/
theorem twistedKloostermanSum_comm (ψ : R → ℂ) (χ : Rˣ → ℂ) (a b : R) :
    twistedKloostermanSum ψ χ a b = twistedKloostermanSum ψ (fun u ↦ χ u⁻¹) b a := by
  simp only [twistedKloostermanSum_def]
  refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ fun u ↦ ?_
  simp only [Equiv.inv_apply, inv_inv]; rw [add_comm (a * (u : R))]

/-- Symmetry $S(R, \psi; a, b) = S(R, \psi; b, a)$ of `AddChar.untwistedKloostermanSum`. -/
theorem untwistedKloostermanSum_comm (ψ : R → ℂ) (a b : R) :
    untwistedKloostermanSum ψ a b = untwistedKloostermanSum ψ b a :=
  twistedKloostermanSum_comm ψ 1 a b

/-- Unit scaling $K(R, \psi, \chi(v\,\cdot); a v, b v^{-1}) = K(R, \psi, \chi; a, b)$. -/
theorem twistedKloostermanSum_mul_unit (ψ : R → ℂ) (χ : Rˣ → ℂ) (v : Rˣ) (a b : R) :
    twistedKloostermanSum ψ (fun u ↦ χ (v * u)) (a * (v : R)) (b * ↑v⁻¹) =
      twistedKloostermanSum ψ χ a b := by
  simp only [twistedKloostermanSum_def]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
  change _ = χ (v * u) * ψ (a * ↑(v * u) + b * ↑(v * u)⁻¹)
  simp only [mul_inv, Units.val_mul, mul_assoc]

/-- Opposite unit scaling $S(R, \psi; a v, b v^{-1}) = S(R, \psi; a, b)$. -/
theorem untwistedKloostermanSum_mul_unit (ψ : R → ℂ) (v : Rˣ) (a b : R) :
    untwistedKloostermanSum ψ (a * (v : R)) (b * ↑v⁻¹) = untwistedKloostermanSum ψ a b :=
  twistedKloostermanSum_mul_unit ψ 1 v a b

/-- Unit transfer $S(R, \psi; a v, b) = S(R, \psi; a, b v)$ for $v \in R^\times$. -/
theorem untwistedKloostermanSum_mul_unit_swap (ψ : R → ℂ) (v : Rˣ) (a b : R) :
    untwistedKloostermanSum ψ (a * (v : R)) b = untwistedKloostermanSum ψ a (b * (v : R)) := by
  have h := untwistedKloostermanSum_mul_unit ψ v a (b * (v : R))
  rwa [mul_assoc, Units.mul_inv, mul_one] at h

/-- Triangle inequality bound $\|S(R, \psi; a, b)\| \le |R^\times|$ when $\|\psi(x)\| \le 1$. -/
theorem norm_untwistedKloostermanSum_le_card_units {ψ : R → ℂ} (hψ : ∀ x : R, ‖ψ x‖ ≤ 1) (a b : R) :
    ‖untwistedKloostermanSum ψ a b‖ ≤ Fintype.card Rˣ := by
  rw [untwistedKloostermanSum_eq_sum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hψ _).trans (by simp))

end FiniteRingKloosterman
section ProductRingKloosterman
variable {R₁ R₂ : Type*}
/-- External product phase $(\psi_1 \boxtimes \psi_2)(x_1, x_2) = \psi_1(x_1)\,\psi_2(x_2)$. -/
def prodPhase (ψ₁ : R₁ → ℂ) (ψ₂ : R₂ → ℂ) (x : R₁ × R₂) : ℂ := ψ₁ x.1 * ψ₂ x.2

/-- Evaluation of `AddChar.prodPhase` at a pair $x \in R_1 \times R_2$. -/
@[simp, grind =] theorem prodPhase_apply (ψ₁ : R₁ → ℂ) (ψ₂ : R₂ → ℂ) (x : R₁ × R₂) :
    prodPhase ψ₁ ψ₂ x = ψ₁ x.1 * ψ₂ x.2 := by rfl

/-- Product-ring multiplicativity of `AddChar.twistedKloostermanSum`. -/
theorem twistedKloostermanSum_prod [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] [Fintype (R₁ × R₂)ˣ]
    (ψ₁ : R₁ → ℂ) (ψ₂ : R₂ → ℂ) (χ₁ : R₁ˣ → ℂ) (χ₂ : R₂ˣ → ℂ) (a b : R₁ × R₂) :
    twistedKloostermanSum (prodPhase ψ₁ ψ₂)
        (fun u ↦ χ₁ (MulEquiv.prodUnits u).1 * χ₂ (MulEquiv.prodUnits u).2) a b =
      twistedKloostermanSum ψ₁ χ₁ a.1 b.1 * twistedKloostermanSum ψ₂ χ₂ a.2 b.2 := by
  simp only [twistedKloostermanSum_def]
  rw [Finset.sum_mul_sum]
  refine (Fintype.sum_equiv MulEquiv.prodUnits.toEquiv _
    (fun u : R₁ˣ × R₂ˣ ↦
      (χ₁ u.1 * ψ₁ (a.1 * (u.1 : R₁) + b.1 * ↑u.1⁻¹)) *
        (χ₂ u.2 * ψ₂ (a.2 * (u.2 : R₂) + b.2 * ↑u.2⁻¹))) fun u ↦ ?_).trans
    (Fintype.sum_prod_type _)
  change (χ₁ (MulEquiv.prodUnits.toEquiv u).1 * χ₂ (MulEquiv.prodUnits.toEquiv u).2) *
      (ψ₁ (a.1 * ((MulEquiv.prodUnits.toEquiv u).1 : R₁) +
          b.1 * ↑(MulEquiv.prodUnits.toEquiv u).1⁻¹) *
        ψ₂ (a.2 * ((MulEquiv.prodUnits.toEquiv u).2 : R₂) +
          b.2 * ↑(MulEquiv.prodUnits.toEquiv u).2⁻¹)) = _
  ring

/-- Product-ring multiplicativity of `AddChar.untwistedKloostermanSum`. -/
theorem untwistedKloostermanSum_prod [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] [Fintype (R₁ × R₂)ˣ]
    (ψ₁ : R₁ → ℂ) (ψ₂ : R₂ → ℂ) (a b : R₁ × R₂) :
    untwistedKloostermanSum (prodPhase ψ₁ ψ₂) a b =
      untwistedKloostermanSum ψ₁ a.1 b.1 * untwistedKloostermanSum ψ₂ a.2 b.2 := by
  rw [untwistedKloostermanSum_def, untwistedKloostermanSum_def, untwistedKloostermanSum_def,
    ← twistedKloostermanSum_prod ψ₁ ψ₂ 1 1 a b]
  exact twistedKloostermanSum_congr (fun _ ↦ rfl) (fun _ ↦ by simp) a b

end ProductRingKloosterman

end AddChar

namespace Int
/-- Polymorphic discrete Kronecker delta $\delta(n) \in \alpha$, equal to $1$ at $n = 0$ and $0$
otherwise. -/
def kroneckerDelta0 {α : Type*} [Zero α] [One α] (n : ℤ) : α := if n = 0 then 1 else 0

/-- Definitional unfolding of `Int.kroneckerDelta0`. -/
theorem kroneckerDelta0_def {α : Type*} [Zero α] [One α] (n : ℤ) :
    (kroneckerDelta0 n : α) = if n = 0 then 1 else 0 := by rfl

/-- Evaluation of `Int.kroneckerDelta0` at $0$. -/
@[simp, grind =] theorem kroneckerDelta0_zero {α : Type*} [Zero α] [One α] :
    (kroneckerDelta0 0 : α) = 1 := by rfl

/-- Vanishing of `Int.kroneckerDelta0` at nonzero integers. -/
@[simp, grind =] theorem kroneckerDelta0_of_ne_zero {α : Type*} [Zero α] [One α] {n : ℤ}
    (hn : n ≠ 0) : (kroneckerDelta0 n : α) = 0 := ite_eq_right hn

/-- Evenness $\delta(-n) = \delta(n)$ of `Int.kroneckerDelta0`. -/
@[simp, grind =] theorem kroneckerDelta0_neg {α : Type*} [Zero α] [One α] (n : ℤ) :
    (kroneckerDelta0 (-n) : α) = kroneckerDelta0 n := by simp [kroneckerDelta0_def, neg_eq_zero]

/-- Coercion of `Int.kroneckerDelta0` from $\mathbb{R}$ to $\mathbb{C}$. -/
@[simp, norm_cast] theorem cast_kroneckerDelta0 (n : ℤ) :
    ((kroneckerDelta0 n : ℝ) : ℂ) = kroneckerDelta0 n := by by_cases hn : n = 0 <;> simp [hn]

end Int

namespace CircleMethod
open MeasureTheory

/-- Derivative of the affine standard additive exponential $t \mapsto e(b - a t)$. -/
theorem hasDerivAt_stdExp_sub_mul (a b x : ℝ) : HasDerivAt (fun t : ℝ ↦ stdExp (b - a * t))
      ((-2 * Real.pi * Complex.I * a) * stdExp (b - a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ b - a * t) (-a) x :=
    ((hasDerivAt_const x b).sub ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)
  exact ((hasDerivAt_stdExp (b - a * x)).scomp x hlin).congr_deriv (by
    rw [Complex.real_smul]; push_cast; ring)

/-- Exact evaluation $\int_0^1 e(b - a x)\,dx = (e(b) - e(b - a)) / (2\pi i a)$ for $a \ne 0$. -/
theorem integral_stdExp_sub_mul {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..1, stdExp (b - a * x)) =
      (stdExp b - stdExp (b - a)) / (2 * Real.pi * Complex.I * a) := by
  have hc : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, ha]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ stdExp (b - a * t) / (-2 * Real.pi * Complex.I * a))
        (stdExp (b - a * x)) x := fun x _ ↦
    ((hasDerivAt_stdExp_sub_mul a b x).div_const _).congr_deriv (mul_div_cancel_left₀ _ hc)
  have hint : IntervalIntegrable (fun x : ℝ ↦ stdExp (b - a * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ stdExp (b - a * x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, sub_zero]; ring

/-- Continuous orthogonality $\int_0^1 e(n x)\,dx = \delta(n)$ for $n \in \mathbb{Z}$. -/
theorem integral_stdExp_intCast_mul (n : ℤ) :
    (∫ x in (0 : ℝ)..1, stdExp ((n : ℝ) * x)) = (Int.kroneckerDelta0 n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnR : (-(n : ℝ)) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
    have hrew : (fun x : ℝ ↦ stdExp ((n : ℝ) * x)) =
        fun x : ℝ ↦ stdExp (0 - (-(n : ℝ)) * x) := by ext x; ring_nf
    rw [hrew, integral_stdExp_sub_mul hnR 0, sub_neg_eq_add, zero_add, stdExp_zero,
      stdExp_intCast, sub_self, zero_div, Int.kroneckerDelta0_of_ne_zero hn]

/-- Difference-frequency orthogonality $\int_0^1 e((m - n) x)\,dx = \delta(m - n)$. -/
theorem integral_stdExp_intCast_sub_mul (m n : ℤ) :
    (∫ x in (0 : ℝ)..1, stdExp (((m : ℝ) - (n : ℝ)) * x)) = (Int.kroneckerDelta0 (m - n) : ℂ) := by
  simpa only [Int.cast_sub] using integral_stdExp_intCast_mul (m - n)

/-- Continuous orthogonality $\int_a^{a+1} e(n x)\,dx = \delta(n)$ on any unit interval. -/
theorem integral_stdExp_unit (n : ℤ) (a : ℝ) :
    (∫ x in a..(a + 1), stdExp ((n : ℝ) * x)) = (Int.kroneckerDelta0 n : ℂ) := by
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x : ℝ ↦ stdExp ((n : ℝ) * x)) a (a := 0) (b := 1)
  rw [zero_add, add_comm 1 a] at hshift; rw [← hshift]
  have hfactor : (fun x : ℝ ↦ stdExp ((n : ℝ) * (x + a))) =
      fun x : ℝ ↦ stdExp ((n : ℝ) * a) * stdExp ((n : ℝ) * x) := by
    ext x; rw [mul_add, add_comm, stdExp_add]
  rw [hfactor, intervalIntegral.integral_const_mul, integral_stdExp_intCast_mul]
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

/-- Real-part identity $2\,\mathrm{Re}\,e(x) = e(x) + e(-x)$ in $\mathbb{C}$. -/
theorem two_mul_re_stdExp (x : ℝ) : ((2 * (stdExp x).re : ℝ) : ℂ) = stdExp x + stdExp (-x) := by
  rw [← star_stdExp, RCLike.star_def, Complex.add_conj]

/-- Reflection identity $2\,\mathrm{Re}\int_0^1 e(\varphi(x))\,dx =
\int_0^1 (e(\varphi(x)) + e(-\varphi(1 - x)))\,dx$ for continuous $\varphi : \mathbb{R} \to
\mathbb{R}$. -/
theorem two_mul_re_integral_stdExp_eq_integral_add_sub {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ((2 * (∫ x in (0 : ℝ)..1, stdExp (φ x)).re : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..1, (stdExp (φ x) + stdExp (-φ (1 - x))) := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ stdExp (φ x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ stdExp (φ x)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ stdExp (-φ x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ stdExp (-φ x)).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun x : ℝ ↦ stdExp (-φ (1 - x))) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ stdExp (-φ (1 - x))).intervalIntegrable 0 1
  have hrefl : (∫ x in (0 : ℝ)..1, stdExp (-φ (1 - x))) = ∫ x in (0 : ℝ)..1, stdExp (-φ x) := by
    simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ stdExp (-φ x)) (1 : ℝ)
      (a := 0) (b := 1)
  rw [intervalIntegral.integral_add hint1 hint3, hrefl, ← intervalIntegral.integral_add hint1 hint2]
  simp_rw [← two_mul_re_stdExp]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  exact congr_arg Complex.ofReal
    (congr_arg (2 * ·) (Complex.reCLM.intervalIntegral_comp_comm hint1).symm)

end CircleMethod

namespace ZMod
/-- Modular standard additive character $\psi_c(x) = e(\mathrm{val}(x)/c)$ on $\mathrm{ZMod}\,c$
(totalized to $1$ at $c = 0$). -/
noncomputable def stdExpChar (c : ℕ) (x : ZMod c) : ℂ :=
  CircleMethod.stdExp ((x.val : ℝ) / (c : ℝ))

/-- Definitional unfolding of `ZMod.stdExpChar`. -/
theorem stdExpChar_def (c : ℕ) (x : ZMod c) :
    stdExpChar c x = CircleMethod.stdExp ((x.val : ℝ) / (c : ℝ)) := by rfl

/-- At modulus $c = 0$, `ZMod.stdExpChar` is identically $1$. -/
@[simp, grind =] theorem stdExpChar_zero_mod (x : ZMod 0) : stdExpChar 0 x = 1 := by
  simp [stdExpChar_def]

/-- Bridge identifying `ZMod.stdExpChar c` with `ZMod.stdAddChar` for $c \ge 1$ (`[NeZero c]`). -/
theorem stdExpChar_eq_stdAddChar (c : ℕ) [NeZero c] (x : ZMod c) :
    stdExpChar c x = ZMod.stdAddChar x := by
  rw [stdExpChar_def, ← Int.cast_natCast x.val, CircleMethod.stdExp_div_eq_stdAddChar]
  simp

/-- Evaluation of `ZMod.stdExpChar` at $0$. -/
@[simp, grind =] theorem stdExpChar_zero (c : ℕ) : stdExpChar c 0 = 1 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have : NeZero c := ⟨hc0⟩; rw [stdExpChar_eq_stdAddChar, AddChar.map_zero_eq_one]

/-- At modulus $c = 1$, `ZMod.stdExpChar` is identically $1$. -/
@[simp, grind =] theorem stdExpChar_one_mod (x : ZMod 1) : stdExpChar 1 x = 1 := by
  rw [Subsingleton.elim x 0, stdExpChar_zero]

/-- Unit-modulus norm $\|\psi_c(x)\| = 1$ of `ZMod.stdExpChar`. -/
@[simp, grind =] theorem norm_stdExpChar (c : ℕ) (x : ZMod c) : ‖stdExpChar c x‖ = 1 :=
  CircleMethod.norm_stdExp _

/-- Evaluation of `ZMod.stdExpChar` on an integer cast $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem stdExpChar_intCast (c : ℕ) (n : ℤ) :
    stdExpChar c (n : ZMod c) = CircleMethod.stdExp ((n : ℝ) / (c : ℝ)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have : NeZero c := ⟨hc0⟩
    rw [stdExpChar_eq_stdAddChar, ← CircleMethod.stdExp_div_eq_stdAddChar]

/-- Evaluation of `ZMod.stdExpChar` on a natural-number cast $n \in \mathbb{N}$. -/
@[simp, grind =] theorem stdExpChar_natCast (c : ℕ) (n : ℕ) :
    stdExpChar c (n : ZMod c) = CircleMethod.stdExp ((n : ℝ) / (c : ℝ)) := by
  simpa using stdExpChar_intCast c (n : ℤ)

/-- Additivity $\psi_c(x + y) = \psi_c(x)\,\psi_c(y)$ for all $c \in \mathbb{N}$. -/
theorem stdExpChar_add (c : ℕ) (x y : ZMod c) :
    stdExpChar c (x + y) = stdExpChar c x * stdExpChar c y := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have : NeZero c := ⟨hc0⟩; simp only [stdExpChar_eq_stdAddChar, AddChar.map_add_eq_mul]

/-- Negation law $\psi_c(-x) = \psi_c(x)^{-1}$ of `ZMod.stdExpChar`. -/
@[simp, grind =] theorem stdExpChar_neg (c : ℕ) (x : ZMod c) :
    stdExpChar c (-x) = (stdExpChar c x)⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have : NeZero c := ⟨hc0⟩; simp only [stdExpChar_eq_stdAddChar, AddChar.map_neg_eq_inv]

/-- Complex conjugation $\overline{\psi_c(x)} = \psi_c(-x)$ of `ZMod.stdExpChar`. -/
@[simp, grind =] theorem star_stdExpChar (c : ℕ) (x : ZMod c) :
    star (stdExpChar c x) = stdExpChar c (-x) := by
  rw [stdExpChar_neg, stdExpChar_def, CircleMethod.star_stdExp, CircleMethod.stdExp_neg]

/-- Finite orthogonality $\sum_{x \in \mathrm{ZMod}\,c} \psi_c(r x) = c\,\mathbf{1}_{r = 0}$ for
$c \ge 1$. -/
theorem sum_stdExpChar_mul (c : ℕ) [NeZero c] (r : ZMod c) :
    (∑ x : ZMod c, stdExpChar c (r * x)) = if r = 0 then (c : ℂ) else 0 := by
  simp_rw [stdExpChar_eq_stdAddChar, mul_comm r]
  rw [AddChar.sum_mulShift r (ZMod.isPrimitive_stdAddChar c)]
  split_ifs <;> simp [ZMod.card]

/-- Divisibility form $\sum_{x \in \mathrm{ZMod}\,c} \psi_c(n x) = c\,\mathbf{1}_{c \mid n}$ for
$c \ge 1$. -/
theorem sum_stdExpChar_intCast_mul (c : ℕ) [NeZero c] (n : ℤ) :
    (∑ x : ZMod c, stdExpChar c ((n : ZMod c) * x)) = if (c : ℤ) ∣ n then (c : ℂ) else 0 := by
  simp only [sum_stdExpChar_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Evaluation $\psi_{q_1 q_2}(q_2 y) = \psi_{q_1}(y \bmod q_1)$ for $q_1, q_2 \ge 1$. -/
theorem stdExpChar_mul_left (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (y : ZMod (q₁ * q₂)) :
    stdExpChar (q₁ * q₂) ((q₂ : ZMod (q₁ * q₂)) * y) =
      stdExpChar q₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) y) := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  rw [← ZMod.natCast_zmod_val y, map_natCast, ← Nat.cast_mul, stdExpChar_natCast,
    stdExpChar_natCast]
  congr 1; have hq₂R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₂); push_cast
  rw [mul_comm (q₁ : ℝ) (q₂ : ℝ), mul_div_mul_left (y.val : ℝ) (q₁ : ℝ) hq₂R]

/-- Evaluation $\psi_{q_1 q_2}(q_1 y) = \psi_{q_2}(y \bmod q_2)$ for $q_1, q_2 \ge 1$. -/
theorem stdExpChar_mul_right (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (y : ZMod (q₁ * q₂)) :
    stdExpChar (q₁ * q₂) ((q₁ : ZMod (q₁ * q₂)) * y) =
      stdExpChar q₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) y) := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  rw [← ZMod.natCast_zmod_val y, map_natCast, ← Nat.cast_mul, stdExpChar_natCast,
    stdExpChar_natCast]
  congr 1; have hq₁R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₁); push_cast
  rw [mul_div_mul_left (y.val : ℝ) (q₂ : ℝ) hq₁R]

/-- Chinese-remainder splitting of `ZMod.stdExpChar` for coprime $q_1, q_2 \ge 1$. -/
theorem stdExpChar_crt_split {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {qbar₂ qbar₁ : ℤ} (hcop : q₁.Coprime q₂)
    (h₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)]) (h₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)])
    (r : ℤ) (x : ZMod (q₁ * q₂)) :
    stdExpChar (q₁ * q₂) ((r : ZMod (q₁ * q₂)) * x) =
      stdExpChar q₁ (((r * qbar₂ : ℤ) : ZMod q₁) * ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x) *
        stdExpChar q₂ (((r * qbar₁ : ℤ) : ZMod q₂) *
          ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x) := by
  have hcop' : (Int.natAbs (q₁ : ℤ)).Coprime (Int.natAbs (q₂ : ℤ)) := by simpa using hcop
  have hbez : (q₂ : ℤ) * qbar₂ + (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul hcop']
    exact ⟨(Int.ModEq.add_left _ ((Int.modEq_zero_iff_dvd.mpr dvd_rfl).mul_right _)).trans
        (by simpa using h₁),
      (Int.ModEq.add_right _ ((Int.modEq_zero_iff_dvd.mpr dvd_rfl).mul_right _)).trans
        (by simpa using h₂)⟩
  have hcast1 : ((q₂ * qbar₂ + q₁ * qbar₁ : ℤ) : ZMod (q₁ * q₂)) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ (q₁ * q₂)).mpr hbez
  have hsplit : (r : ZMod (q₁ * q₂)) * x =
      (q₂ : ZMod (q₁ * q₂)) * (((r * qbar₂ : ℤ) : ZMod (q₁ * q₂)) * x) +
        (q₁ : ZMod (q₁ * q₂)) * (((r * qbar₁ : ℤ) : ZMod (q₁ * q₂)) * x) := by
    calc (r : ZMod (q₁ * q₂)) * x
        = ((q₂ * qbar₂ + q₁ * qbar₁ : ℤ) : ZMod (q₁ * q₂)) * ((r : ZMod (q₁ * q₂)) * x) := by
          rw [hcast1, one_mul]
      _ = _ := by push_cast; ring
  rw [hsplit, stdExpChar_add, stdExpChar_mul_left q₁ q₂, stdExpChar_mul_right q₁ q₂]
  simp only [map_mul, map_intCast]

end ZMod

namespace Nat
/-- Canonical modular inverse representative $\bar{a} = \mathrm{val}((a \bmod q)^{-1}) \in
\mathbb{N}$. -/
def modInvNat (a q : ℕ) : ℕ := ((a : ZMod q)⁻¹).val

/-- Definitional unfolding of `Nat.modInvNat`. -/
theorem modInvNat_def (a q : ℕ) : modInvNat a q = ((a : ZMod q)⁻¹).val := by rfl

/-- At $a = 0$, `Nat.modInvNat` vanishes. -/
@[simp, grind =] theorem modInvNat_zero_left (q : ℕ) : modInvNat 0 q = 0 := by
  rw [modInvNat_def, Nat.cast_zero, ZMod.inv_zero, ZMod.val_zero]

/-- Reduction of the first argument of `Nat.modInvNat` modulo $q$. -/
@[simp, grind =] theorem modInvNat_mod (a q : ℕ) : modInvNat (a % q) q = modInvNat a q := by
  simp [modInvNat_def]

/-- Right shift periodicity $\mathrm{modInvNat}(a + q, q) = \mathrm{modInvNat}(a, q)$. -/
@[simp, grind =] theorem modInvNat_add_self (a q : ℕ) : modInvNat (a + q) q = modInvNat a q := by
  simp [modInvNat_def]

/-- Left shift periodicity $\mathrm{modInvNat}(q + a, q) = \mathrm{modInvNat}(a, q)$. -/
@[simp, grind =] theorem modInvNat_self_add (q a : ℕ) : modInvNat (q + a) q = modInvNat a q := by
  simp [modInvNat_def]

/-- At modulus $q = 1$, `Nat.modInvNat` vanishes. -/
@[simp, grind =] theorem modInvNat_one_right (a : ℕ) : modInvNat a 1 = 0 :=
  Nat.lt_one_iff.mp (ZMod.val_lt _)

/-- Cast of `Nat.modInvNat` into $\mathrm{ZMod}\,q$ equals $(a : \mathrm{ZMod}\,q)^{-1}$ for
`[NeZero q]`. -/
@[simp, grind =] theorem natCast_modInvNat (a q : ℕ) [NeZero q] :
    (modInvNat a q : ZMod q) = (a : ZMod q)⁻¹ := ZMod.natCast_zmod_val _

/-- Bound $\mathrm{modInvNat}(a, q) < q$ for $q \ge 1$ (`[NeZero q]`). -/
theorem modInvNat_lt (a : ℕ) {q : ℕ} [NeZero q] : modInvNat a q < q := ZMod.val_lt _

/-- Congruence $a \cdot \mathrm{modInvNat}(a, q) \equiv 1 \pmod q$ when $\gcd(a, q) = 1$. -/
theorem mul_modInvNat_modEq_one {a q : ℕ} (hcop : Nat.Coprime a q) :
    a * modInvNat a q ≡ 1 [MOD q] := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [Nat.coprime_zero_right] at hcop; subst hcop; simp [modInvNat_def, Nat.ModEq]
  · have : NeZero q := ⟨hq0⟩
    rw [← ZMod.natCast_eq_natCast_iff]; simp [ZMod.coe_mul_inv_eq_one a hcop]

/-- Bézout reciprocity $r \bar{r}_q + q \bar{q}_r \equiv 1 \pmod{q r}$ for coprime $q, r$. -/
theorem bezout_modInvNat_modEq_one {q r : ℕ} (hcop : Nat.Coprime q r) :
    r * modInvNat r q + q * modInvNat q r ≡ 1 [MOD q * r] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  exact ⟨(Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd.mpr dvd_rfl).mul_right _)).trans
      (by simpa using mul_modInvNat_modEq_one hcop.symm),
    (Nat.ModEq.add_right _ ((Nat.modEq_zero_iff_dvd.mpr dvd_rfl).mul_right _)).trans
      (by simpa using mul_modInvNat_modEq_one hcop)⟩

/-- Farey-neighbor realization of Bézout reciprocity via `Int.AreFareyNeighbors`. -/
theorem exists_areFareyNeighbors_modInvNat {q r : ℕ} (hcop : Nat.Coprime q r) :
    ∃ k : ℤ, Int.AreFareyNeighbors (-(modInvNat q r : ℤ) - k * (r : ℤ), (r : ℤ))
      ((modInvNat r q : ℤ), (q : ℤ)) := by
  have hmod :
      ((r * modInvNat r q + q * modInvNat q r : ℕ) : ℤ) ≡ (1 : ℕ) [ZMOD ((q * r : ℕ) : ℤ)] :=
    Int.natCast_modEq_iff.mpr (bezout_modInvNat_modEq_one hcop)
  rcases Int.modEq_iff_dvd.mp hmod with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [Int.areFareyNeighbors_iff]; dsimp only; push_cast at hk; linarith

/-- Real-valued Bézout reciprocity $\bar{r}_q / q - 1 / (q r) = -\bar{q}_r / r + k$ via
`Int.AreFareyNeighbors.div_sub_div_eq`. -/
theorem exists_int_modInvNat_div_sub_inv {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop : Nat.Coprime q r) :
    ∃ k : ℤ, (modInvNat r q : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (r : ℝ)) =
      -(modInvNat q r : ℝ) / (r : ℝ) + (k : ℝ) := by
  rcases exists_areFareyNeighbors_modInvNat hcop with ⟨k, hfarey⟩
  refine ⟨-k, ?_⟩
  have hdiv := hfarey.div_sub_div_eq (K := ℝ) (by dsimp; omega) (by dsimp; omega)
  dsimp only at hdiv
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  push_cast at hdiv ⊢
  have hsplit : (-(modInvNat q r : ℝ) - (k : ℝ) * (r : ℝ)) / (r : ℝ) =
      -(modInvNat q r : ℝ) / (r : ℝ) - (k : ℝ) := by field_simp
  rw [hsplit, mul_comm (r : ℝ) (q : ℝ)] at hdiv; linarith

end Nat

namespace CircleMethod
open Complex MeasureTheory Finset

/-- Oscillatory integrand $(a q)^{-1} e(n \bar{a}_q / q - n x / (a q))$ in Kloosterman's version
of the circle method. -/
noncomputable def kloostermanCircleIntegrand (q a : ℕ) (n : ℤ) (x : ℝ) : ℂ :=
  (1 / ((a : ℝ) * (q : ℝ)) : ℂ) *
    stdExp ((n : ℝ) * (Nat.modInvNat a q : ℝ) / (q : ℝ) - (n : ℝ) * x / ((a : ℝ) * (q : ℝ)))

/-- Definitional unfolding of `CircleMethod.kloostermanCircleIntegrand`. -/
theorem kloostermanCircleIntegrand_def (q a : ℕ) (n : ℤ) (x : ℝ) :
    kloostermanCircleIntegrand q a n x =
      (1 / ((a : ℝ) * (q : ℝ)) : ℂ) *
        stdExp ((n : ℝ) * (Nat.modInvNat a q : ℝ) / (q : ℝ) -
          (n : ℝ) * x / ((a : ℝ) * (q : ℝ))) := by rfl

/-- Evaluation of `CircleMethod.kloostermanCircleIntegrand` at $n = 0$. -/
@[simp, grind =] theorem kloostermanCircleIntegrand_zero_right (q a : ℕ) (x : ℝ) :
    kloostermanCircleIntegrand q a 0 x = (1 / ((a : ℝ) * (q : ℝ)) : ℂ) := by
  simp [kloostermanCircleIntegrand_def]

/-- Continuity of `CircleMethod.kloostermanCircleIntegrand`. -/
@[fun_prop]
theorem continuous_kloostermanCircleIntegrand (q a : ℕ) (n : ℤ) :
    Continuous (kloostermanCircleIntegrand q a n) := by
  rw [funext (kloostermanCircleIntegrand_def q a n)]
  exact Continuous.mul continuous_const (continuous_stdExp.comp (by fun_prop))

/-- Interval integrability of `CircleMethod.kloostermanCircleIntegrand` on $[0, 1]$. -/
theorem intervalIntegrable_kloostermanCircleIntegrand (q a : ℕ) (n : ℤ) :
    IntervalIntegrable (kloostermanCircleIntegrand q a n) volume 0 1 :=
  (continuous_kloostermanCircleIntegrand q a n).intervalIntegrable 0 1

/-- Oscillatory integral term $\Phi_{q,a}(n) = \int_0^1 \mathrm{kloostermanCircleIntegrand}\,dx$. -/
noncomputable def kloostermanCircleTerm (q a : ℕ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, kloostermanCircleIntegrand q a n x

/-- Definitional unfolding of `CircleMethod.kloostermanCircleTerm`. -/
theorem kloostermanCircleTerm_def (q a : ℕ) (n : ℤ) :
    kloostermanCircleTerm q a n = ∫ x in (0 : ℝ)..1, kloostermanCircleIntegrand q a n x := by rfl

/-- Evaluation of `CircleMethod.kloostermanCircleTerm` at $n = 0$. -/
@[simp, grind =] theorem kloostermanCircleTerm_zero_right (q a : ℕ) :
    kloostermanCircleTerm q a 0 = (1 / ((a : ℝ) * (q : ℝ)) : ℂ) := by
  simp [kloostermanCircleTerm_def]

/-- Closed-form evaluation of `CircleMethod.kloostermanCircleTerm` for $q, a \ge 1$ and $n \ne 0$.
-/
theorem kloostermanCircleTerm_of_ne_zero {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) {n : ℤ} (hn : n ≠ 0) :
    kloostermanCircleTerm q a n =
      (stdExp ((n : ℝ) * (Nat.modInvNat a q : ℝ) / (q : ℝ)) -
        stdExp ((n : ℝ) * (Nat.modInvNat a q : ℝ) / (q : ℝ) - (n : ℝ) / ((a : ℝ) * (q : ℝ)))) /
        (2 * Real.pi * Complex.I * (n : ℂ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hslope : (n : ℝ) / ((a : ℝ) * (q : ℝ)) ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hn) (mul_ne_zero ha0 hq0)
  have hrew (x : ℝ) : kloostermanCircleIntegrand q a n x =
      (1 / ((a : ℝ) * (q : ℝ)) : ℂ) *
        stdExp ((n : ℝ) * (Nat.modInvNat a q : ℝ) / (q : ℝ) -
          ((n : ℝ) / ((a : ℝ) * (q : ℝ))) * x) := by
    simp only [kloostermanCircleIntegrand_def, div_mul_eq_mul_div]
  simp_rw [kloostermanCircleTerm_def, hrew, intervalIntegral.integral_const_mul,
    integral_stdExp_sub_mul hslope]
  have haqC : ((a : ℂ) * (q : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero ha0 hq0
  push_cast; rw [one_div_mul_eq_div, div_div]
  exact congr_arg _ (by rw [mul_assoc, div_mul_cancel₀ _ haqC])

private lemma star_sub_div_two_pi_I_intCast (a b : ℂ) (n : ℤ) :
    star ((a - b) / (2 * Real.pi * Complex.I * (n : ℂ))) =
      (star b - star a) / (2 * Real.pi * Complex.I * (n : ℂ)) := by
  have h : star (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) := by simp [RCLike.star_def]
  rw [star_div₀, star_sub, h, div_neg, ← neg_div, neg_sub]

/-- Farey-mediant two-term splitting $\Phi_{q,r}(n) = \Phi_{q,q+r}(n) + \overline{\Phi_{r,q+r}(n)}$
for coprime $q, r \ge 1$ via `Int.AreFareyNeighbors.fareyMediant_width_add_eq`. -/
theorem kloostermanCircleTerm_step {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop : Nat.Coprime r q) (n : ℤ) :
    kloostermanCircleTerm q r n =
      kloostermanCircleTerm q (q + r) n + star (kloostermanCircleTerm r (q + r) n) := by
  have hqr : 1 ≤ q + r := by omega
  rcases Nat.exists_areFareyNeighbors_modInvNat hcop.symm with ⟨k₀, hfarey⟩
  have hwidth := hfarey.fareyMediant_width_add_eq (K := ℝ) (by dsimp; omega) (by dsimp; omega)
  simp only [Int.fareyMediant_snd, add_comm (r : ℤ) (q : ℤ)] at hwidth
  have hwidth' : 1 / (((q + r : ℕ) : ℝ) * (r : ℝ)) + 1 / (((q + r : ℕ) : ℝ) * (q : ℝ)) =
      1 / ((r : ℝ) * (q : ℝ)) := by
    push_cast at hwidth ⊢; linear_combination hwidth
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [kloostermanCircleTerm_zero_right, RCLike.star_def, map_div₀, map_one, map_mul,
      conj_ofReal]
    exact_mod_cast (add_comm (1 / (((q + r : ℕ) : ℝ) * (r : ℝ))) _ ▸ hwidth').symm
  · rw [kloostermanCircleTerm_of_ne_zero hq hr hn, kloostermanCircleTerm_of_ne_zero hq hqr hn,
      kloostermanCircleTerm_of_ne_zero hr hqr hn, star_sub_div_two_pi_I_intCast, star_stdExp,
      star_stdExp]
    simp only [Nat.modInvNat_self_add, Nat.modInvNat_add_self]
    rcases Nat.exists_int_modInvNat_div_sub_inv hq hr hcop.symm with ⟨k, hk⟩
    have h_end : stdExp (-((n : ℝ) * (Nat.modInvNat q r : ℝ) / (r : ℝ))) =
        stdExp ((n : ℝ) * (Nat.modInvNat r q : ℝ) / (q : ℝ) - (n : ℝ) / ((r : ℝ) * (q : ℝ))) := by
      rw [← stdExp_add_intCast _ (n * k)]; congr 1; push_cast; linear_combination -(n : ℝ) * hk
    have h_mid : stdExp (-((n : ℝ) * (Nat.modInvNat q r : ℝ) / (r : ℝ) -
          (n : ℝ) / (((q + r : ℕ) : ℝ) * (r : ℝ)))) =
        stdExp ((n : ℝ) * (Nat.modInvNat r q : ℝ) / (q : ℝ) -
          (n : ℝ) / (((q + r : ℕ) : ℝ) * (q : ℝ))) := by
      rw [← stdExp_add_intCast _ (n * k)]; congr 1
      push_cast at hwidth' ⊢; linear_combination -(n : ℝ) * hk + (n : ℝ) * hwidth'
    rw [h_end, h_mid]; ring

/-- Real-part Farey-mediant induction step $2\,\mathrm{Re}\,\Phi_{q,r}(n) =
2\,\mathrm{Re}\,\Phi_{q,q+r}(n) + 2\,\mathrm{Re}\,\Phi_{r,q+r}(n)$. -/
theorem two_mul_re_kloostermanCircleTerm_step {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop : Nat.Coprime r q) (n : ℤ) :
    2 * (kloostermanCircleTerm q r n).re =
      2 * (kloostermanCircleTerm q (q + r) n).re + 2 * (kloostermanCircleTerm r (q + r) n).re := by
  rw [kloostermanCircleTerm_step hq hr hcop n, add_re, RCLike.star_def, conj_re]; ring

/-- Base case $2\,\mathrm{Re}\,\Phi_{1,2}(n) = \delta(n)$ at $(q, a) = (1, 2)$. -/
theorem two_mul_re_kloostermanCircleTerm_one_two (n : ℤ) :
    2 * (kloostermanCircleTerm 1 2 n).re = Int.kroneckerDelta0 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kloostermanCircleTerm_zero_right]
  · have hterm := kloostermanCircleTerm_of_ne_zero le_rfl (by omega : 1 ≤ 2) hn
    simp only [Nat.modInvNat_one_right, Nat.cast_zero, mul_zero, zero_div, Nat.cast_one,
      Nat.cast_ofNat, mul_one, zero_sub, stdExp_zero] at hterm
    have hconj : ((2 * (kloostermanCircleTerm 1 2 n).re : ℝ) : ℂ) =
        kloostermanCircleTerm 1 2 n + star (kloostermanCircleTerm 1 2 n) := by
      rw [RCLike.star_def, add_conj]
    have hsum : kloostermanCircleTerm 1 2 n + star (kloostermanCircleTerm 1 2 n) = 0 := by
      rw [hterm, star_sub_div_two_pi_I_intCast, star_one, star_stdExp, neg_neg]
      have hper : stdExp (-((n : ℝ) / 2)) = stdExp ((n : ℝ) / 2) := by
        rw [← stdExp_add_intCast (-((n : ℝ) / 2)) n]; congr 1; ring
      rw [hper]; ring
    have hre0 : 2 * (kloostermanCircleTerm 1 2 n).re = 0 := by exact_mod_cast hconj.trans hsum
    rw [hre0, Int.kroneckerDelta0_of_ne_zero hn]

/-- Coprime pairs $(q, a) \in \mathbb{N}^2$ satisfying $1 \le q \le N < a \le q + N$. -/
def kloostermanCirclePairsNat (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Ioc N (N + N)).filter fun p ↦ p.2 ≤ p.1 + N ∧ Nat.Coprime p.2 p.1

/-- Definitional unfolding of `CircleMethod.kloostermanCirclePairsNat`. -/
theorem kloostermanCirclePairsNat_def (N : ℕ) : kloostermanCirclePairsNat N =
      (Icc 1 N ×ˢ Ioc N (N + N)).filter fun p ↦ p.2 ≤ p.1 + N ∧ Nat.Coprime p.2 p.1 := by rfl

/-- Membership characterization for `CircleMethod.kloostermanCirclePairsNat`. -/
@[simp, grind =] theorem mem_kloostermanCirclePairsNat {N q a : ℕ} :
    (q, a) ∈ kloostermanCirclePairsNat N ↔
      1 ≤ q ∧ q ≤ N ∧ N < a ∧ a ≤ q + N ∧ Nat.Coprime a q := by
  simp only [kloostermanCirclePairsNat_def, mem_filter, mem_product, mem_Icc, mem_Ioc]; omega

/-- At level $N = 0$, `CircleMethod.kloostermanCirclePairsNat` is empty. -/
@[simp, grind =] theorem kloostermanCirclePairsNat_zero : kloostermanCirclePairsNat 0 = ∅ := by
  rw [kloostermanCirclePairsNat_def]; decide

/-- At level $N = 1$, `CircleMethod.kloostermanCirclePairsNat` is the singleton $\{(1, 2)\}$. -/
@[simp, grind =] theorem kloostermanCirclePairsNat_one :
    kloostermanCirclePairsNat 1 = {(1, 2)} := by rw [kloostermanCirclePairsNat_def]; decide

/-- Coprime pairs $(q, a) \in \mathbb{N}^2$ satisfying $1 \le q \le Q < a \le q + Q$ for real $Q$.
-/
noncomputable def kloostermanCirclePairs (Q : ℝ) : Finset (ℕ × ℕ) :=
  kloostermanCirclePairsNat ⌊Q⌋₊

/-- Definitional unfolding of `CircleMethod.kloostermanCirclePairs`. -/
theorem kloostermanCirclePairs_def (Q : ℝ) :
    kloostermanCirclePairs Q = kloostermanCirclePairsNat ⌊Q⌋₊ := by rfl

/-- Membership characterization for `CircleMethod.kloostermanCirclePairs`. -/
@[simp, grind =] theorem mem_kloostermanCirclePairs {Q : ℝ} {q a : ℕ} :
    (q, a) ∈ kloostermanCirclePairs Q ↔
      1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ Q < (a : ℝ) ∧ (a : ℝ) ≤ (q : ℝ) + Q ∧ Nat.Coprime a q := by
  rw [kloostermanCirclePairs_def, mem_kloostermanCirclePairsNat]
  by_cases hQ : 1 ≤ Q
  · have hQ0 : 0 ≤ Q := by linarith
    have hfloor_add : ⌊(q : ℝ) + Q⌋₊ = q + ⌊Q⌋₊ := by
      rw [add_comm (q : ℝ) Q, Nat.floor_add_natCast hQ0, add_comm]
    rw [← Nat.cast_one (R := ℝ), Nat.cast_le, Nat.le_floor_iff hQ0, Nat.floor_lt hQ0,
      ← hfloor_add, Nat.le_floor_iff (by positivity)]
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    exact ⟨fun ⟨_, hq0, _⟩ ↦ by omega, fun ⟨_, _, _⟩ ↦ by linarith⟩

/-- For $Q < 1$, `CircleMethod.kloostermanCirclePairs Q` is empty. -/
theorem kloostermanCirclePairs_eq_empty_of_lt_one {Q : ℝ} (hQ : Q < 1) :
    kloostermanCirclePairs Q = ∅ := by
  rw [kloostermanCirclePairs_def, Nat.floor_eq_zero.mpr hQ, kloostermanCirclePairsNat_zero]

/-- Reindexing invariance of sums over `CircleMethod.kloostermanCirclePairsNat` when $N \mapsto
N + 1$. -/
theorem sum_kloostermanCirclePairsNat_succ {M : Type*} [AddCommMonoid M]
    (f : ℕ × ℕ → M) {N : ℕ} (hN : 1 ≤ N)
    (hf : ∀ q ∈ (Icc 1 N).filter (fun q ↦ Nat.Coprime (N + 1) q),
      f (q, N + 1) = f (q, q + (N + 1)) + f (N + 1, q + (N + 1))) :
    ∑ p ∈ kloostermanCirclePairsNat (N + 1), f p = ∑ p ∈ kloostermanCirclePairsNat N, f p := by
  let K := (Icc 1 N).filter (fun q ↦ Nat.Coprime (N + 1) q)
  let R := (kloostermanCirclePairsNat N).filter (fun p ↦ N + 1 < p.2)
  let e₀ : ℕ ↪ ℕ × ℕ := ⟨fun q ↦ (q, N + 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let e₁ : ℕ ↪ ℕ × ℕ := ⟨fun q ↦ (q, q + (N + 1)), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let e₂ : ℕ ↪ ℕ × ℕ := ⟨fun q ↦ (N + 1, q + (N + 1)),
    fun _ _ h ↦ by have := (Prod.mk.inj h).2; omega⟩
  have hdisj0 : Disjoint R (K.map e₀) := by
    rw [disjoint_left]; rintro ⟨q, a⟩ hR hK0
    simp only [R, K, e₀, mem_filter, mem_map] at hR hK0
    rcases hK0 with ⟨q', _, hq'⟩; have := (Prod.mk.inj hq').2; omega
  have hSN : kloostermanCirclePairsNat N = R ∪ K.map e₀ := by
    ext ⟨q, a⟩
    simp only [R, K, e₀, mem_union, mem_filter, mem_kloostermanCirclePairsNat, mem_Icc, mem_map]
    refine ⟨fun ⟨hq1, hqN, haN, haqN, hcop⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt haN) with rfl | hlt
      · exact Or.inr ⟨q, ⟨⟨hq1, hqN⟩, hcop⟩, rfl⟩
      · exact Or.inl ⟨⟨hq1, hqN, haN, haqN, hcop⟩, hlt⟩
    · rintro (⟨h, _⟩ | ⟨q', ⟨⟨hq1, hqN⟩, hcop⟩, hq'⟩)
      · exact h
      · injection hq' with h1 h2; subst h1 h2; exact ⟨hq1, hqN, Nat.lt_succ_self N, by omega, hcop⟩
  have hdisj1 : Disjoint R (K.map e₁) := by
    rw [disjoint_left]; rintro ⟨q, a⟩ hR hK1
    simp only [R, K, e₁, mem_filter, mem_kloostermanCirclePairsNat, mem_map] at hR hK1
    rcases hK1 with ⟨q', _, hq'⟩; injection hq' with h1 h2; omega
  have hdisj2 : Disjoint (R ∪ K.map e₁) (K.map e₂) := by
    rw [disjoint_left]; rintro ⟨q, a⟩ hRK1 hK2
    simp only [R, K, e₁, e₂, mem_union, mem_filter, mem_kloostermanCirclePairsNat, mem_Icc,
      mem_map] at hRK1 hK2
    rcases hK2 with ⟨q', _, hq'⟩; injection hq' with h1 h2
    rcases hRK1 with ⟨⟨_, hqN, _⟩, _⟩ | ⟨q'', ⟨⟨_, hqN⟩, _⟩, hq''⟩
    · omega
    · injection hq'' with h3 h4; omega
  have hSN1 : kloostermanCirclePairsNat (N + 1) = (R ∪ K.map e₁) ∪ K.map e₂ := by
    ext ⟨q, a⟩
    simp only [R, K, e₁, e₂, mem_union, mem_filter, mem_kloostermanCirclePairsNat, mem_Icc, mem_map]
    refine ⟨fun ⟨hq1, hqN1, haN1, haqN1, hcop⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hqN1 with rfl | hqlt
      · refine Or.inr ⟨a - (N + 1), ⟨⟨by omega, ?_⟩, ?_⟩,
          Prod.ext rfl (Nat.sub_add_cancel haN1.le)⟩
        · by_contra hgt
          have ha_eq : a = (N + 1) + (N + 1) := by omega
          rw [ha_eq, Nat.coprime_self_add_left, Nat.coprime_self] at hcop; omega
        · have ha_eq : (N + 1) + (a - (N + 1)) = a := by omega
          rw [← ha_eq, Nat.coprime_self_add_left] at hcop; exact hcop.symm
      · have hqN : q ≤ N := Nat.le_of_lt_succ hqlt
        rcases eq_or_lt_of_le haqN1 with rfl | halt
        · rw [Nat.coprime_self_add_left] at hcop
          exact Or.inl (Or.inr ⟨q, ⟨⟨hq1, hqN⟩, hcop⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨⟨hq1, hqN, by omega, by omega, hcop⟩, haN1⟩)
    · rintro ((⟨⟨hq1, hqN, _, haqN, hcop⟩, haN1⟩ | ⟨q', ⟨⟨hq1, hqN⟩, hcop⟩, hq'⟩) |
        ⟨q', ⟨⟨hq1, hqN⟩, hcop⟩, hq'⟩)
      · exact ⟨hq1, by omega, haN1, by omega, hcop⟩
      · injection hq' with h1 h2; subst h1 h2
        exact ⟨hq1, by omega, by omega, le_rfl, Nat.coprime_self_add_left.mpr hcop⟩
      · injection hq' with h1 h2; subst h1 h2
        refine ⟨by omega, le_rfl, by omega, by omega, ?_⟩
        rw [add_comm q' (N + 1), Nat.coprime_self_add_left]; exact hcop.symm
  rw [hSN1, sum_union hdisj2, sum_union hdisj1, sum_map, sum_map,
    hSN, sum_union hdisj0, sum_map, add_assoc, ← sum_add_distrib]
  exact congr_arg _ (sum_congr rfl fun q hq ↦ (hf q hq).symm)

/-- Integer-order Kloosterman circle method identity for $N \ge 1$. -/
theorem kloosterman_circle_method_sum_nat {N : ℕ} (hN : 1 ≤ N) (n : ℤ) :
    (∑ p ∈ kloostermanCirclePairsNat N, 2 * (kloostermanCircleTerm p.1 p.2 n).re) =
      Int.kroneckerDelta0 n := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [kloostermanCirclePairsNat_one, sum_singleton, two_mul_re_kloostermanCircleTerm_one_two]
  | succ k hk ih =>
    rw [sum_kloostermanCirclePairsNat_succ (fun p ↦ 2 * (kloostermanCircleTerm p.1 p.2 n).re) hk,
      ih]
    intro q hq; simp only [mem_filter, mem_Icc] at hq
    exact two_mul_re_kloostermanCircleTerm_step hq.1.1 (by omega) hq.2 n

/-- Sum-outside-integral Kloosterman circle method identity for real $Q \ge 1$. -/
theorem kloosterman_circle_method_sum {Q : ℝ} (hQ : 1 ≤ Q) (n : ℤ) :
    (∑ p ∈ kloostermanCirclePairs Q, 2 * (kloostermanCircleTerm p.1 p.2 n).re) =
      Int.kroneckerDelta0 n :=
  kloosterman_circle_method_sum_nat ((Nat.le_floor_iff (by linarith)).mpr (by simpa using hQ)) n

/-- **Kloosterman's version of the circle method**: for every real $Q \ge 1$ and $n \in \mathbb{Z}$,
$\delta(n) = 2\,\mathrm{Re}\int_0^1 \sum_{(q, a) \in \mathcal{P}(Q)} (a q)^{-1}
e(n \bar{a}_q / q - n x / (a q))\,dx$. -/
theorem kloosterman_circle_method {Q : ℝ} (hQ : 1 ≤ Q) (n : ℤ) : (Int.kroneckerDelta0 n : ℝ) =
      2 * (∫ x in (0 : ℝ)..1,
        ∑ p ∈ kloostermanCirclePairs Q, kloostermanCircleIntegrand p.1 p.2 n x).re := by
  have hint : ∀ p ∈ kloostermanCirclePairs Q,
      IntervalIntegrable (kloostermanCircleIntegrand p.1 p.2 n) volume 0 1 :=
    fun p _ ↦ intervalIntegrable_kloostermanCircleIntegrand p.1 p.2 n
  rw [intervalIntegral.integral_finsetSum hint, ← Complex.reCLM_apply, map_sum, mul_sum]
  exact (kloosterman_circle_method_sum hQ n).symm

/-- Unconditional Kloosterman circle method identity for $n \ne 0$ and arbitrary $Q \in \mathbb{R}$.
-/
theorem kloosterman_circle_method_of_ne_zero (Q : ℝ) {n : ℤ} (hn : n ≠ 0) :
    (Int.kroneckerDelta0 n : ℝ) =
      2 * (∫ x in (0 : ℝ)..1,
        ∑ p ∈ kloostermanCirclePairs Q, kloostermanCircleIntegrand p.1 p.2 n x).re := by
  by_cases hQ : 1 ≤ Q
  · exact kloosterman_circle_method hQ n
  · rw [kloostermanCirclePairs_eq_empty_of_lt_one (not_le.mp hQ),
      Int.kroneckerDelta0_of_ne_zero hn]
    simp

/-- Sharp validity threshold: Kloosterman's circle method holds for all $n \in \mathbb{Z}$ if and
only if $1 \le Q$. -/
theorem kloosterman_circle_method_forall_iff (Q : ℝ) : (∀ n : ℤ, (Int.kroneckerDelta0 n : ℝ) =
      2 * (∫ x in (0 : ℝ)..1,
        ∑ p ∈ kloostermanCirclePairs Q, kloostermanCircleIntegrand p.1 p.2 n x).re) ↔
      1 ≤ Q := by
  refine ⟨fun h ↦ ?_, fun hQ n ↦ kloosterman_circle_method hQ n⟩
  by_contra hlt
  have h0 := h 0
  rw [kloostermanCirclePairs_eq_empty_of_lt_one (not_le.mp hlt), Int.kroneckerDelta0_zero] at h0
  simp at h0

/-- Concrete counterexample at $Q = 1/2$ and $n = 0$ where Kloosterman's circle method fails. -/
theorem kloosterman_circle_method_counterexample : (Int.kroneckerDelta0 0 : ℝ) ≠
      2 * (∫ x in (0 : ℝ)..1,
        ∑ p ∈ kloostermanCirclePairs (1 / 2), kloostermanCircleIntegrand p.1 p.2 0 x).re := by
  rw [kloostermanCirclePairs_eq_empty_of_lt_one (by norm_num : (1 / 2 : ℝ) < 1),
    Int.kroneckerDelta0_zero]
  simp

/-- Exact reciprocal sum $\sum_{(q, a) \in \mathcal{P}(Q)} (a q)^{-1} = 1/2$ for $Q \ge 1$. -/
theorem sum_kloostermanCirclePairs_one_div_eq_half {Q : ℝ} (hQ : 1 ≤ Q) :
    (∑ p ∈ kloostermanCirclePairs Q, (1 / ((p.2 : ℝ) * (p.1 : ℝ)))) = 1 / 2 := by
  have h := kloosterman_circle_method_sum hQ 0
  have hre : ∀ p : ℕ × ℕ, (kloostermanCircleTerm p.1 p.2 0).re = 1 / ((p.2 : ℝ) * (p.1 : ℝ)) :=
    fun p ↦ by rw [kloostermanCircleTerm_zero_right]; norm_cast
  simp only [hre, Int.kroneckerDelta0_zero, ← mul_sum] at h
  linarith

/-- Unconditional upper bound $\sum_{(q, a) \in \mathcal{P}(Q)} (a q)^{-1} \le 1$ for all $Q \in
\mathbb{R}$. -/
theorem sum_kloostermanCirclePairs_one_div_le_one (Q : ℝ) :
    (∑ qa ∈ kloostermanCirclePairs Q, (1 / ((qa.2 : ℝ) * (qa.1 : ℝ)))) ≤ 1 := by
  by_cases hQ : 1 ≤ Q
  · linarith [sum_kloostermanCirclePairs_one_div_eq_half hQ]
  · rw [kloostermanCirclePairs_eq_empty_of_lt_one (not_le.mp hQ), sum_empty]; norm_num
end CircleMethod
namespace Int
open Finset ArithmeticFunction
open scoped Moebius

@[instance_reducible]
private def instFintypeZModUnits : (c : ℕ) → Fintype (ZMod c)ˣ
  | 0 => UnitsInt.fintype
  | _ + 1 => inferInstance
attribute [local instance] instFintypeZModUnits
/-- Integer-modulus Kloosterman sum $S(a, b; c) = \sum_{\alpha \in (\mathrm{ZMod}\,c)^\times}
\psi_c(a \alpha + b \alpha^{-1})$. -/
noncomputable def kloostermanSum (a b : ℤ) (c : ℕ) : ℂ :=
  AddChar.untwistedKloostermanSum (ZMod.stdExpChar c) (a : ZMod c) (b : ZMod c)

private lemma kloostermanSum_def_priv (a b : ℤ) (c : ℕ) :
    kloostermanSum a b c =
      @AddChar.untwistedKloostermanSum (ZMod c) _ (instFintypeZModUnits c)
        (ZMod.stdExpChar c) (a : ZMod c) (b : ZMod c) := rfl

/-- Definitional bridge to `AddChar.untwistedKloostermanSum` on `ZMod c`. -/
theorem kloostermanSum_def (a b : ℤ) (c : ℕ) [inst : Fintype (ZMod c)ˣ] :
    kloostermanSum a b c =
      AddChar.untwistedKloostermanSum (ZMod.stdExpChar c) (a : ZMod c) (b : ZMod c) :=
  congrArg (fun h ↦ @AddChar.untwistedKloostermanSum (ZMod c) _ h
    (ZMod.stdExpChar c) (a : ZMod c) (b : ZMod c)) (Subsingleton.elim (instFintypeZModUnits c) inst)

/-- Explicit sum formula for `Int.kloostermanSum` over $(\mathrm{ZMod}\,c)^\times$. -/
theorem kloostermanSum_eq_sum (a b : ℤ) (c : ℕ) [inst : Fintype (ZMod c)ˣ] : kloostermanSum a b c =
      ∑ α : (ZMod c)ˣ, ZMod.stdExpChar c ((a : ZMod c) * (α : ZMod c) + (b : ZMod c) * ↑α⁻¹) := by
  rw [kloostermanSum_def_priv,
    @AddChar.untwistedKloostermanSum_eq_sum (ZMod c) _ (instFintypeZModUnits c)]
  exact Finset.sum_congr
    (congr_arg (@Finset.univ (ZMod c)ˣ) (Subsingleton.elim (instFintypeZModUnits c) inst))
    fun _ _ ↦ rfl

/-- Modular congruence invariance of `Int.kloostermanSum`. -/
theorem kloostermanSum_congr {a a' b b' : ℤ} {c : ℕ}
    (ha : a ≡ a' [ZMOD (c : ℤ)]) (hb : b ≡ b' [ZMOD (c : ℤ)]) :
    kloostermanSum a b c = kloostermanSum a' b' c := by
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum,
    (ZMod.intCast_eq_intCast_iff a a' c).mpr ha, (ZMod.intCast_eq_intCast_iff b b' c).mpr hb]

/-- Symmetry $S(a, b; c) = S(b, a; c)$ of `Int.kloostermanSum`. -/
theorem kloostermanSum_comm (a b : ℤ) (c : ℕ) : kloostermanSum a b c = kloostermanSum b a c :=
  AddChar.untwistedKloostermanSum_comm (ZMod.stdExpChar c) (a : ZMod c) (b : ZMod c)

/-- Negation invariance $S(-a, -b; c) = S(a, b; c)$ of `Int.kloostermanSum`. -/
theorem kloostermanSum_neg (a b : ℤ) (c : ℕ) :
    kloostermanSum (-a) (-b) c = kloostermanSum a b c := by
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod c)ˣ) _ _ fun α ↦ ?_).symm
  simp only [Equiv.neg_apply, inv_neg, Units.val_neg, Int.cast_neg]; congr 1; ring

/-- Reality $\overline{S(a, b; c)} = S(a, b; c)$ of `Int.kloostermanSum`. -/
@[simp, grind =] theorem star_kloostermanSum (a b : ℤ) (c : ℕ) :
    star (kloostermanSum a b c) = kloostermanSum a b c := by
  conv_rhs => rw [← kloostermanSum_neg a b c]
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum, star_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [ZMod.star_stdExpChar, Int.cast_neg, Int.cast_neg]; congr 1; ring

/-- Totient bound $\|S(a, b; c)\| \le \varphi(c)$ for $c \ge 1$ (`[NeZero c]`). -/
theorem norm_kloostermanSum_le_totient (a b : ℤ) (c : ℕ) [NeZero c] :
    ‖kloostermanSum a b c‖ ≤ (c.totient : ℝ) := by
  have h := AddChar.norm_untwistedKloostermanSum_le_card_units
    (fun x ↦ (ZMod.norm_stdExpChar c x).le) (a : ZMod c) (b : ZMod c)
  rwa [@ZMod.card_units_eq_totient c _ (instFintypeZModUnits c)] at h

/-- Trivial modulus bound $\|S(a, b; c)\| \le c$ for $c \ge 1$ (`[NeZero c]`). -/
theorem norm_kloostermanSum_le (a b : ℤ) (c : ℕ) [NeZero c] : ‖kloostermanSum a b c‖ ≤ (c : ℝ) :=
  (norm_kloostermanSum_le_totient a b c).trans (by exact_mod_cast Nat.totient_le c)

/-- Opposite unit scaling $S(a u, b \bar{u}; c) = S(a, b; c)$ when $u \bar{u} \equiv 1 \pmod c$. -/
theorem kloostermanSum_mul_unit {u ubar : ℤ} {c : ℕ} (hu : u * ubar ≡ 1 [ZMOD (c : ℤ)]) (a b : ℤ) :
    kloostermanSum (a * u) (b * ubar) c = kloostermanSum a b c := by
  have hu' : (u : ZMod c) * (ubar : ZMod c) = 1 := by
    rw [← Int.cast_mul, (ZMod.intCast_eq_intCast_iff (u * ubar) 1 c).mpr hu, Int.cast_one]
  let v : (ZMod c)ˣ :=
    ⟨(u : ZMod c), (ubar : ZMod c), hu', mul_comm (ubar : ZMod c) (u : ZMod c) ▸ hu'⟩
  simpa [kloostermanSum_def_priv, v, Int.cast_mul] using
    AddChar.untwistedKloostermanSum_mul_unit (ZMod.stdExpChar c) v (a : ZMod c) (b : ZMod c)

private lemma isUnit_intCast_zmod_of_coprime {a : ℤ} {q : ℕ} (h : a.natAbs.Coprime q) :
    IsUnit (a : ZMod q) := by
  rcases Int.natAbs_eq a with ha | ha
  · rw [ha, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a.natAbs q).mpr h
  · rw [ha, Int.cast_neg, Int.cast_natCast]; exact ((ZMod.isUnit_iff_coprime a.natAbs q).mpr h).neg

/-- Unit transfer $S(a u, b; c) = S(a, b u; c)$ when $\gcd(|u|, c) = 1$. -/
theorem kloostermanSum_mul_unit_swap {u : ℤ} {c : ℕ} (hu : Nat.Coprime u.natAbs c) (a b : ℤ) :
    kloostermanSum (a * u) b c = kloostermanSum a (b * u) c := by
  rcases isUnit_intCast_zmod_of_coprime hu with ⟨v, hv⟩
  simpa [kloostermanSum_def_priv, ← hv, Int.cast_mul] using
    AddChar.untwistedKloostermanSum_mul_unit_swap (ZMod.stdExpChar c) v (a : ZMod c) (b : ZMod c)

/-- **Chinese-remainder twisted multiplicativity of `Int.kloostermanSum`**:
$S(a, b; q_1 q_2) = S(a \bar{q}_2, b \bar{q}_2; q_1)\,S(a \bar{q}_1, b \bar{q}_1; q_2)$ for
coprime $q_1, q_2 \in \mathbb{N}$ with $q_2 \bar{q}_2 \equiv 1 \pmod{q_1}$ and
$q_1 \bar{q}_1 \equiv 1 \pmod{q_2}$. -/
theorem kloostermanSum_mul_of_coprime {q₁ q₂ : ℕ} {qbar₂ qbar₁ : ℤ} (hcop : Nat.Coprime q₁ q₂)
    (h₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)]) (h₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)])
    (a b : ℤ) :
    kloostermanSum a b (q₁ * q₂) =
      kloostermanSum (a * qbar₂) (b * qbar₂) q₁ * kloostermanSum (a * qbar₁) (b * qbar₁) q₂ := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁
  · rw [Nat.coprime_zero_left] at hcop; subst hcop
    simp [kloostermanSum_def_priv, AddChar.untwistedKloostermanSum_def,
      AddChar.twistedKloostermanSum_def]
  rcases eq_or_ne q₂ 0 with rfl | hq₂
  · rw [Nat.coprime_zero_right] at hcop; subst hcop
    simp [kloostermanSum_def_priv, AddChar.untwistedKloostermanSum_def,
      AddChar.twistedKloostermanSum_def]
  have : NeZero q₁ := ⟨hq₁⟩
  have : NeZero q₂ := ⟨hq₂⟩
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let eu : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁ × ZMod q₂)ˣ := Units.mapEquiv e.toMulEquiv
  have hchar (x : ZMod (q₁ * q₂)) :
      ZMod.stdExpChar (q₁ * q₂) x =
        ZMod.stdExpChar q₁ ((qbar₂ : ZMod q₁) * (e x).1) *
          ZMod.stdExpChar q₂ ((qbar₁ : ZMod q₂) * (e x).2) := by
    simpa [e, ZMod.chineseRemainder] using ZMod.stdExpChar_crt_split hcop h₁ h₂ 1 x
  have hprod := AddChar.untwistedKloostermanSum_prod (ZMod.stdExpChar q₁) (ZMod.stdExpChar q₂)
    (((a * qbar₂ : ℤ) : ZMod q₁), ((a * qbar₁ : ℤ) : ZMod q₂))
    (((b * qbar₂ : ℤ) : ZMod q₁), ((b * qbar₁ : ℤ) : ZMod q₂))
  rw [kloostermanSum_def_priv, kloostermanSum_def_priv, kloostermanSum_def_priv, ← hprod]
  simp only [AddChar.untwistedKloostermanSum_eq_sum]
  refine Fintype.sum_equiv eu.toEquiv _ _ fun u ↦ ?_
  rw [hchar]
  simp only [AddChar.prodPhase_apply, map_add, map_mul, map_intCast, Prod.fst_add, Prod.fst_mul,
    Prod.snd_add, Prod.snd_mul, Prod.fst_intCast, Prod.snd_intCast, Int.cast_mul]
  congr 2
  · have hu1 : ((eu.toEquiv u : ZMod q₁ × ZMod q₂).1) = (e (u : ZMod (q₁ * q₂))).1 := rfl
    have hu2 : ((↑(eu.toEquiv u)⁻¹ : ZMod q₁ × ZMod q₂).1) = (e (↑u⁻¹ : ZMod (q₁ * q₂))).1 := rfl
    rw [hu1, hu2]; ring
  · have hu1 : ((eu.toEquiv u : ZMod q₁ × ZMod q₂).2) = (e (u : ZMod (q₁ * q₂))).2 := rfl
    have hu2 : ((↑(eu.toEquiv u)⁻¹ : ZMod q₁ × ZMod q₂).2) = (e (↑u⁻¹ : ZMod (q₁ * q₂))).2 := rfl
    rw [hu1, hu2]; ring

/-- Exponential Ramanujan sum specialization $S(u, 0; \ell)$. -/
theorem kloostermanSum_zero_right_eq_sum (u : ℤ) (ℓ : ℕ) [Fintype (ZMod ℓ)ˣ] :
    kloostermanSum u 0 ℓ =
      ∑ α : (ZMod ℓ)ˣ, ZMod.stdExpChar ℓ ((u : ZMod ℓ) * (α : ZMod ℓ)) := by
  simp [kloostermanSum_eq_sum]

/-- Multiplicativity $S(u, 0; q_1 q_2) = S(u, 0; q_1)\,S(u, 0; q_2)$ for coprime $q_1, q_2$. -/
theorem kloostermanSum_zero_right_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (u : ℤ) :
    kloostermanSum u 0 (q₁ * q₂) = kloostermanSum u 0 q₁ * kloostermanSum u 0 q₂ := by
  have h₁ : (q₂ : ℤ) * Nat.gcdA q₂ q₁ ≡ 1 [ZMOD (q₁ : ℤ)] := by
    simpa [hcop.symm.gcd_eq_one] using Int.gcd_a_modEq q₂ q₁
  have h₂ : (q₁ : ℤ) * Nat.gcdA q₁ q₂ ≡ 1 [ZMOD (q₂ : ℤ)] := by
    simpa [hcop.gcd_eq_one] using Int.gcd_a_modEq q₁ q₂
  rw [kloostermanSum_mul_of_coprime hcop h₁ h₂ u 0]
  have hu₁ := kloostermanSum_mul_unit (mul_comm _ (q₂ : ℤ) ▸ h₁) u 0
  have hu₂ := kloostermanSum_mul_unit (mul_comm _ (q₁ : ℤ) ▸ h₂) u 0
  simpa only [zero_mul] using congrArg₂ (· * ·) hu₁ hu₂

/-- **Kluyver's identity**: $S(u, 0; \ell) = c_\ell(|u|)$ for $\ell \ge 1$ (`[NeZero ℓ]`) and
$u \in \mathbb{Z}$. -/
theorem kloostermanSum_zero_right_eq_ramanujanSum (ℓ : ℕ) [NeZero ℓ] (u : ℤ) :
    kloostermanSum u 0 ℓ = (PaperLib.Nat.ramanujanSum ℓ u.natAbs : ℂ) := by
  classical
  rw [kloostermanSum_zero_right_eq_sum]
  have h_units : (∑ α : (ZMod ℓ)ˣ, ZMod.stdExpChar ℓ ((u : ZMod ℓ) * (α : ZMod ℓ))) =
      ∑ x : ZMod ℓ, if IsUnit x then ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) else 0 := by
    rw [← sum_filter]
    exact Finset.sum_nbij (fun α : (ZMod ℓ)ˣ ↦ (α : ZMod ℓ)) (fun α _ ↦ by simp [α.isUnit])
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun x hx ↦ by
        rw [mem_coe, mem_filter] at hx; exact ⟨hx.2.unit, mem_univ _, IsUnit.unit_spec hx.2⟩)
      fun _ _ ↦ rfl
  have h_moebius (n : ℕ) : (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
    have hm : (μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n =
        (1 : ArithmeticFunction ℤ) n := by rw [moebius_mul_coe_zeta]
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  have h1 (x : ZMod ℓ) :
      (if IsUnit x then ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) else 0) =
        ∑ d ∈ ℓ.divisors,
          (if (ℓ / d) ∣ x.val then ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) else 0) *
            (μ (ℓ / d) : ℂ) := by
    have h_isUnit : IsUnit x ↔ ℓ.gcd x.val = 1 := by
      have hc := ZMod.isUnit_iff_coprime x.val ℓ
      rwa [ZMod.natCast_zmod_val, Nat.coprime_comm, Nat.Coprime] at hc
    have h_unit : (if IsUnit x then (1 : ℂ) else 0) =
        ∑ e ∈ (ℓ.gcd x.val).divisors, (μ e : ℂ) := by
      simp only [h_isUnit]; exact_mod_cast (h_moebius (ℓ.gcd x.val)).symm
    have h_it : (if IsUnit x then ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) else 0) =
        ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) * (if IsUnit x then 1 else 0) := by split_ifs <;> ring
    rw [h_it, h_unit, Nat.divisors_gcd_eq_filter (NeZero.ne ℓ) x.val, sum_filter, mul_sum,
      ← Nat.sum_divisorsAntidiagonal' (fun _ e ↦
        ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) * (if e ∣ x.val then (μ e : ℂ) else 0)),
      Nat.sum_divisorsAntidiagonal (fun _ e ↦
        ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) * (if e ∣ x.val then (μ e : ℂ) else 0))]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [h_units]; simp_rw [h1]
  rw [sum_comm, Nat.ramanujanSum_eq_sum_divisors_filter, sum_filter]; push_cast
  refine sum_congr rfl fun d hd ↦ ?_
  rw [← sum_mul]
  let e := ℓ / d
  have hd0 : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  have hde : d * e = ℓ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have he0 : NeZero e := ⟨fun h ↦ NeZero.ne ℓ (by rw [← hde, h, mul_zero])⟩
  have hlt_mul (y : ZMod d) : e * y.val < ℓ := by
    rw [← hde, mul_comm d e]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) (NeZero.pos e)
  have h_inner : (∑ x : ZMod ℓ, if e ∣ x.val then ZMod.stdExpChar ℓ ((u : ZMod ℓ) * x) else 0) =
      if (d : ℤ) ∣ u then (d : ℂ) else 0 := by
    rw [← sum_filter, ← ZMod.sum_stdExpChar_intCast_mul d u]
    refine (Finset.sum_nbij (fun y : ZMod d ↦ ((e * y.val : ℕ) : ZMod ℓ)) ?_ ?_ ?_ ?_).symm
    · intro y _
      simp only [mem_filter, mem_univ, true_and, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_mul y)]
      exact dvd_mul_right e y.val
    · intro y₁ _ y₂ _ h
      have hval := congr_arg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_mul y₁),
        ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_mul y₂)] at hval
      exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left (NeZero.pos e) hval)
    · intro x hx
      rw [mem_coe, mem_filter] at hx; rcases hx.2 with ⟨k, hk⟩
      have hkd : k < d := by nlinarith [ZMod.val_lt x, NeZero.pos e]
      exact ⟨(k : ZMod d), mem_univ _, by
        dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkd, ← hk, ZMod.natCast_zmod_val]⟩
    · intro y _
      have hy1 : (u : ZMod d) * y = ((u * (y.val : ℤ) : ℤ) : ZMod d) := by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hy2 : (u : ZMod ℓ) * ((e * y.val : ℕ) : ZMod ℓ) =
          ((u * ((e * y.val : ℕ) : ℤ) : ℤ) : ZMod ℓ) := by rw [Int.cast_mul, Int.cast_natCast]
      rw [hy1, hy2, ZMod.stdExpChar_intCast, ZMod.stdExpChar_intCast, ← hde]
      push_cast; congr 1
      have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
      rw [mul_comm (d : ℝ), ← mul_left_comm (e : ℝ), mul_div_mul_left _ _ heR]
  rw [h_inner]
  by_cases hdu : d ∣ u.natAbs
  · rw [ite_eq_left (Int.natCast_dvd.mpr hdu), ite_eq_left hdu]
  · rw [ite_eq_right (fun h ↦ hdu (Int.natCast_dvd.mp h)), ite_eq_right hdu, zero_mul]

/-- Natural-number specialization $S(n, 0; \ell) = c_\ell(n)$ for $\ell \ge 1$ (`[NeZero ℓ]`). -/
theorem kloostermanSum_natCast_zero_right_eq_ramanujanSum (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    kloostermanSum (n : ℤ) 0 ℓ = (PaperLib.Nat.ramanujanSum ℓ n : ℂ) := by
  simpa using kloostermanSum_zero_right_eq_ramanujanSum ℓ (n : ℤ)

/-- Prime-power evaluation of the exponential Ramanujan sum $S(u, 0; p^k)$ for prime $p$ and
$k \ge 1$. -/
theorem kloostermanSum_zero_right_prime_pow_eq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (u : ℤ) :
    kloostermanSum u 0 (p ^ k) =
      if p ^ k ∣ u.natAbs then (p ^ k : ℂ) - (p ^ (k - 1) : ℂ)
      else if p ^ (k - 1) ∣ u.natAbs then -(p ^ (k - 1) : ℂ)
      else 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [kloostermanSum_zero_right_eq_ramanujanSum, Nat.ramanujanSum_prime_pow_eq hp hk]
  split_ifs <;> push_cast <;> rfl

end Int
