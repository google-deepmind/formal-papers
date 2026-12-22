module

public import Mathlib.Analysis.Fourier.ZMod

import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Ramanujan Sums, Kluyver–Ramanujan Expansion, and Hölder's Formula

This module develops Ramanujan's trigonometric sum
$c_N(a) = g(1, e_{N, a}) = \sum_{u \in (\mathbb{Z}/N\mathbb{Z})^\times} e^{2\pi i a u / N}$
on `ZMod N` alongside its combinatorial integer divisor-sum counterpart
$c_N^{\mathbb{Z}}(a) = \sum_{d \mid \gcd(a, N)} d\,\mu(N / d) \in \mathbb{Z},$
establishing basic symmetries, divisor-sum orthogonality, the Kluyver–Ramanujan identity
$c_N(a) = c_N^{\mathbb{Z}}(a)$ (hence integrality and coprime Möbius evaluation), modulus
multiplicativity across coprime levels, Hölder's closed-form formula
$c_N(a) = \mu\!\left(\frac{N}{\gcd(a, N)}\right)
  \frac{\varphi(N)}{\varphi(N / \gcd(a, N))},$
and the convolution idempotence and Carmichael–Parseval $\ell^2$ identities over `ZMod N`.

## Main declarations

* `ZMod.ramanujanSum`, `ZMod.ramanujanSum_def`, `ZMod.ramanujanSum_eq_sum_units`,
  `ZMod.ramanujanSum_eq_sum_coprime`: Ramanujan's trigonometric sum $c_N(a)$ defined as the shifted
  principal Dirichlet Gauss sum `gaussSum 1 (ZMod.stdAddChar.mulShift a)`, together with its unit
  and coprime-representative expansions.
* `ZMod.intRamanujanSum`, `ZMod.intRamanujanSum_def`, `ZMod.intRamanujanSum_zero_left`,
  `ZMod.intRamanujanSum_one_left`: integer divisor-sum expansion $c_N^{\mathbb{Z}}(a)$.
* `ZMod.ramanujanSum_zero`, `ZMod.ramanujanSum_modOne`, `ZMod.ramanujanSum_unit_mul`,
  `ZMod.ramanujanSum_mul_unit`, `ZMod.ramanujanSum_neg`, `ZMod.star_ramanujanSum`,
  `ZMod.conj_ramanujanSum`, `ZMod.ramanujanSum_im`, `ZMod.dft_one_dirichletCharacter`: basic
  symmetries, reality, and discrete Fourier transform identification on `ZMod N`.
* `ZMod.sum_divisors_ramanujanSum`, `ZMod.sum_divisors_attach_ramanujanSum`,
  `ZMod.sum_divisors_intRamanujanSum`: divisor-sum orthogonality $\sum_{d \mid N} c_d(a) = N
  \mathbf{1}_{N \mid a}$.
* `ZMod.ramanujanSum_intCast_eq_intRamanujanSum`, `ZMod.ramanujanSum_natCast_eq_intRamanujanSum`,
  `ZMod.ramanujanSum_eq_intRamanujanSum_val`, `ZMod.ramanujanSum_of_isUnit`,
  `ZMod.ramanujanSum_one`: Kluyver–Ramanujan identity, integrality, and
  evaluation at units.
* `ZMod.intRamanujanSum_mul_of_coprime`, `ZMod.ramanujanSum_mul_of_coprime`: multiplicativity in
  coprime moduli.
* `ZMod.intRamanujanSum_eq_holder`, `ZMod.ramanujanSum_intCast_eq_holder`,
  `ZMod.ramanujanSum_natCast_eq_holder`, `ZMod.ramanujanSum_eq_holder`, `ZMod.ramanujanSum_prime`:
  Hölder's closed-form formula (using `Nat.totient_dvd_of_dvd`) and prime-modulus specialization.
* `ZMod.sum_ramanujanSum_mul_sub`, `ZMod.sum_ramanujanSum_sq`, `ZMod.sum_norm_ramanujanSum_sq`,
  `ZMod.sum_ramanujanSum`: convolution idempotence, Carmichael–Parseval identity, and complete
  residue-system sum, accompanied by composite-modulus witnesses at $N = 12$.
-/

public section

namespace Nat

/-- Every element of `N.divisors` is nonzero, providing `[NeZero (d : ℕ)]` in divisor sums. -/
instance instNeZeroMemDivisors {N : ℕ} (d : N.divisors) : NeZero (d : ℕ) :=
  ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩

end Nat

namespace ZMod

open AddChar Finset
open scoped ArithmeticFunction.Moebius

/-! ### Definitions and immediate characterizations -/

section Defs

/-- Ramanujan's trigonometric sum
$c_N(a) = g(1, e_{N, a}) = \sum_{u \in (\mathbb{Z}/N\mathbb{Z})^\times} e^{2\pi i a u / N}$,
defined for $N \ge 1$ (`[NeZero N]`) and $a \in \mathbb{Z}/N\mathbb{Z}$ as the Gauss sum of the
principal Dirichlet character modulo $N$ against `ZMod.stdAddChar.mulShift a`. -/
noncomputable def ramanujanSum (N : ℕ) [NeZero N] (a : ZMod N) : ℂ :=
  gaussSum (1 : DirichletCharacter ℂ N) (ZMod.stdAddChar.mulShift a)

/-- Expresses `ZMod.ramanujanSum` as the shifted Gauss sum of the principal Dirichlet character. -/
theorem ramanujanSum_def (N : ℕ) [NeZero N] (a : ZMod N) :
    ramanujanSum N a = gaussSum (1 : DirichletCharacter ℂ N) (ZMod.stdAddChar.mulShift a) := by
  rfl

/-- Expands `ZMod.ramanujanSum N a` over `ZMod N` using the unit indicator `IsUnit`. -/
theorem ramanujanSum_eq_sum_ite_isUnit {N : ℕ} [NeZero N] (a : ZMod N) :
    ramanujanSum N a = ∑ x : ZMod N, if IsUnit x then ZMod.stdAddChar (a * x) else 0 := by
  classical
  rw [ramanujanSum_def, gaussSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx, MulChar.one_apply hx, one_mul, mulShift_apply]
  · rw [ite_eq_right hx, MulChar.map_nonunit _ hx, zero_mul]

/-- Expands `ZMod.ramanujanSum N a` as the sum of `e_N(a * u)` over `u : (ZMod N)ˣ`. -/
theorem ramanujanSum_eq_sum_units {N : ℕ} [NeZero N] (a : ZMod N) :
    ramanujanSum N a = ∑ u : (ZMod N)ˣ, ZMod.stdAddChar (a * (u : ZMod N)) := by
  classical
  rw [ramanujanSum_eq_sum_ite_isUnit, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (u : (ZMod N)ˣ) _ ↦ (u : ZMod N)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
  · exact fun _ _ _ _ h ↦ Units.ext h
  · intro x hx
    obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨u, Finset.mem_univ _, rfl⟩

/-- Expands `ZMod.ramanujanSum N a` over integers `0 ≤ x < N` coprime to `N`. -/
theorem ramanujanSum_eq_sum_coprime {N : ℕ} [NeZero N] (a : ZMod N) :
    ramanujanSum N a =
      ∑ x ∈ (Finset.range N).filter (Nat.Coprime · N), ZMod.stdAddChar (a * (x : ZMod N)) := by
  rw [ramanujanSum_eq_sum_ite_isUnit, Finset.sum_filter,
    ← ZMod.sum_val_eq_sum_range
      (fun i ↦ if i.Coprime N then ZMod.stdAddChar (a * (i : ZMod N)) else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hu : IsUnit x ↔ x.val.Coprime N := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  by_cases h : x.val.Coprime N
  · rw [ite_eq_left (hu.mpr h), ite_eq_left h, ZMod.natCast_zmod_val]
  · rw [ite_eq_right (mt hu.mp h), ite_eq_right h]

/-- Combinatorial integer divisor-sum form of Ramanujan's sum,
$c_N^{\mathbb{Z}}(a) = \sum_{d \mid \gcd(a, N)} d\,\mu(N / d) \in \mathbb{Z}$. -/
def intRamanujanSum (N : ℕ) (a : ℤ) : ℤ :=
  ∑ d ∈ (Int.gcd a N).divisors, (d : ℤ) * μ (N / d)

/-- Unfolds `ZMod.intRamanujanSum` into its defining divisor sum. -/
theorem intRamanujanSum_def (N : ℕ) (a : ℤ) :
    intRamanujanSum N a = ∑ d ∈ (Int.gcd a N).divisors, (d : ℤ) * μ (N / d) := by
  rfl

/-- At modulus `0`, `ZMod.intRamanujanSum 0 a` vanishes for every `a : ℤ` since `μ(0) = 0`. -/
@[simp, grind =]
theorem intRamanujanSum_zero_left (a : ℤ) : intRamanujanSum 0 a = 0 := by
  simp [intRamanujanSum]

/-- At modulus `1`, `ZMod.intRamanujanSum 1 a` evaluates to `1` for every `a : ℤ`. -/
@[simp, grind =]
theorem intRamanujanSum_one_left (a : ℤ) : intRamanujanSum 1 a = 1 := by
  simp [intRamanujanSum]

/-- `ZMod.intRamanujanSum N` is even in its integer argument. -/
@[simp, grind =]
theorem intRamanujanSum_neg_right (N : ℕ) (a : ℤ) :
    intRamanujanSum N (-a) = intRamanujanSum N a := by
  simp [intRamanujanSum]

/-- `ZMod.intRamanujanSum N a` depends only on the residue of `a` modulo `N`. -/
theorem intRamanujanSum_emod (N : ℕ) (a : ℤ) :
    intRamanujanSum N (a % N) = intRamanujanSum N a := by
  simp [intRamanujanSum, Int.gcd_emod]

/-- `ZMod.intRamanujanSum N` is periodic with period `N` in its integer argument. -/
theorem intRamanujanSum_add_mul_right (N : ℕ) (a k : ℤ) :
    intRamanujanSum N (a + k * N) = intRamanujanSum N a := by
  rw [← intRamanujanSum_emod N (a + k * N), Int.add_mul_emod_self_right, intRamanujanSum_emod]

end Defs

/-! ### Basic symmetries and divisor orthogonality -/

section BasicSymmetries

variable {N : ℕ} [NeZero N]

/-- At shift `0`, Ramanujan's sum counts the units of `ZMod N`, giving Euler's totient `φ(N)`. -/
@[simp, grind =]
theorem ramanujanSum_zero : ramanujanSum N 0 = N.totient := by
  rw [ramanujanSum_eq_sum_units]
  simp [ZMod.card_units_eq_totient]

/-- Modulo `1`, Ramanujan's sum evaluates identically to `1`. -/
@[simp, grind =]
theorem ramanujanSum_modOne (a : ZMod 1) : ramanujanSum 1 a = 1 := by
  rw [Subsingleton.elim a 0, ramanujanSum_zero, Nat.totient_one, Nat.cast_one]

/-- Left multiplication of the argument by a unit `(ZMod N)ˣ` leaves `ZMod.ramanujanSum`
invariant. -/
theorem ramanujanSum_unit_mul (u : (ZMod N)ˣ) (a : ZMod N) :
    ramanujanSum N ((u : ZMod N) * a) = ramanujanSum N a := by
  rw [ramanujanSum_def, mul_comm (u : ZMod N) a, ← mulShift_mulShift,
    gaussSum_mulShift_eq, inv_one, MulChar.one_apply u.isUnit, one_mul, ← ramanujanSum_def]

/-- Right multiplication of the argument by a unit `(ZMod N)ˣ` leaves `ZMod.ramanujanSum`
invariant. -/
theorem ramanujanSum_mul_unit (a : ZMod N) (u : (ZMod N)ˣ) :
    ramanujanSum N (a * (u : ZMod N)) = ramanujanSum N a := by
  rw [mul_comm, ramanujanSum_unit_mul]

/-- Multiplication by any unit element of `ZMod N` leaves `ZMod.ramanujanSum` invariant. -/
theorem ramanujanSum_mul_of_isUnit_left {u : ZMod N} (hu : IsUnit u) (a : ZMod N) :
    ramanujanSum N (u * a) = ramanujanSum N a := by
  obtain ⟨u, rfl⟩ := hu
  exact ramanujanSum_unit_mul u a

/-- Ramanujan's sum is an even function on `ZMod N`. -/
@[simp, grind =]
theorem ramanujanSum_neg (a : ZMod N) : ramanujanSum N (-a) = ramanujanSum N a := by
  simpa using ramanujanSum_unit_mul (-1 : (ZMod N)ˣ) a

/-- Function-level evenness of `ZMod.ramanujanSum N`. -/
theorem even_ramanujanSum : Function.Even (ramanujanSum N) :=
  ramanujanSum_neg

/-- The discrete Fourier transform on `ZMod N` of the principal Dirichlet character `1` is
`ZMod.ramanujanSum N`. -/
@[simp]
theorem dft_one_dirichletCharacter (k : ZMod N) :
    𝓕 (1 : DirichletCharacter ℂ N) k = ramanujanSum N k := by
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, ← ramanujanSum_def,
    ramanujanSum_neg]

/-- Ramanujan's sum is fixed under `star` (complex conjugation). -/
@[simp]
theorem star_ramanujanSum (a : ZMod N) : star (ramanujanSum N a) = ramanujanSum N a := by
  have hinv : (ZMod.stdAddChar.mulShift a)⁻¹ = ZMod.stdAddChar.mulShift (-a) := by
    rw [AddChar.inv_mulShift, mulShift_mulShift, mul_neg_one]
  calc
    star (ramanujanSum N a)
        = gaussSum (1 : DirichletCharacter ℂ N)⁻¹ (ZMod.stdAddChar.mulShift a)⁻¹ := by
      rw [ramanujanSum_def, star_gaussSum_eq]
    _ = ramanujanSum N (-a) := by rw [inv_one, hinv, ← ramanujanSum_def]
    _ = ramanujanSum N a := ramanujanSum_neg a

/-- Ramanujan's sum is fixed under `starRingEnd ℂ`. -/
theorem conj_ramanujanSum (a : ZMod N) :
    starRingEnd ℂ (ramanujanSum N a) = ramanujanSum N a := by
  rw [starRingEnd_apply, star_ramanujanSum]

/-- Ramanujan's sum has vanishing imaginary part (`Im(c_N(a)) = 0`). -/
@[simp]
theorem ramanujanSum_im (a : ZMod N) : (ramanujanSum N a).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_ramanujanSum a)

/-- Ramanujan's sum equals the coercion of its real part to `ℂ`. -/
theorem ofReal_ramanujanSum_re (a : ZMod N) : ((ramanujanSum N a).re : ℂ) = ramanujanSum N a :=
  Complex.conj_eq_iff_re.mp (conj_ramanujanSum a)

end BasicSymmetries

section DivisorOrthogonality

private lemma sum_stdAddChar_intCast_mul (N : ℕ) [NeZero N] (a : ℤ) :
    ∑ x ∈ Finset.range N, ZMod.stdAddChar ((a : ZMod N) * (x : ZMod N)) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  classical
  rw [← ZMod.sum_val_eq_sum_range (fun x ↦ ZMod.stdAddChar ((a : ZMod N) * (x : ZMod N)))]
  have hval : ∑ x : ZMod N, ZMod.stdAddChar ((a : ZMod N) * (x.val : ZMod N)) =
      ∑ x : ZMod N, ZMod.stdAddChar (x * (a : ZMod N)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ZMod.natCast_zmod_val, mul_comm]
  rw [hval, AddChar.sum_mulShift (a : ZMod N) (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  by_cases h : (N : ℤ) ∣ a
  · have ha0 : (a : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a N).mpr h
    rw [ite_eq_left ha0, ite_eq_left h]
  · have ha0 : (a : ZMod N) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a N).mp h
    rw [ite_eq_right ha0, ite_eq_right h, Nat.cast_zero]

private lemma stdAddChar_intCast_div_mul {d N : ℕ} [NeZero d] [NeZero N] (hd : d ∣ N)
    (a : ℤ) (y : ℕ) :
    ZMod.stdAddChar ((a : ZMod d) * (y : ZMod d)) =
      ZMod.stdAddChar ((a : ZMod N) * (((N / d) * y : ℕ) : ZMod N)) := by
  obtain ⟨L, rfl⟩ := hd
  have : NeZero L := ⟨right_ne_zero_of_mul (NeZero.ne (d * L))⟩
  rw [Nat.mul_div_cancel_left L (NeZero.pos d)]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (ZMod.stdAddChar_intCast_natCast_mul (m := d) (n := L) rfl (a * (y : ℤ))).symm

/-- **Divisor-sum orthogonality of Ramanujan sums** (`attach` form): for `N ≥ 1` and `a : ℤ`,
summing `c_d(a)` over all positive divisors `d ∣ N` yields `N` if `N ∣ a` and `0` otherwise. -/
theorem sum_divisors_attach_ramanujanSum (N : ℕ) [NeZero N] (a : ℤ) :
    ∑ d ∈ N.divisors.attach, ramanujanSum d.val (a : ZMod d.val) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hsigma :
      ∑ d ∈ N.divisors.attach, ramanujanSum d.val (a : ZMod d.val) =
        ∑ p ∈ N.divisors.attach.sigma (fun d ↦ (Finset.range d.val).filter (Nat.Coprime · d.val)),
          ZMod.stdAddChar ((a : ZMod p.1.val) * (p.2 : ZMod p.1.val)) := by
    conv_rhs => rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun d _ ↦ ramanujanSum_eq_sum_coprime (a : ZMod d.val)
  rw [hsigma, ← sum_stdAddChar_intCast_mul N a]
  refine Finset.sum_nbij'
    (fun p ↦ (N / p.1.val) * p.2)
    (fun x ↦ ⟨⟨N / x.gcd N, Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x N), NeZero.ne N⟩⟩, x / x.gcd N⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨d, hd⟩, y⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter, Finset.mem_range,
      true_and] at hp
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hL_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd)
      (Nat.pos_of_mem_divisors hd)
    rw [Finset.mem_range]
    calc (N / d) * y < (N / d) * d := Nat.mul_lt_mul_of_pos_left hp.1 hL_pos
      _ = N := Nat.div_mul_cancel hdvd
  · intro x hx
    rw [Finset.mem_range] at hx
    have hg_pos : 0 < x.gcd N := Nat.gcd_pos_of_pos_right x (NeZero.pos N)
    have hg_dvd_x : x.gcd N ∣ x := Nat.gcd_dvd_left x N
    have hg_dvd_N : x.gcd N ∣ N := Nat.gcd_dvd_right x N
    simp only [Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter, Finset.mem_range, true_and]
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hg_pos]
      simpa [Nat.div_mul_cancel hg_dvd_N] using hx
    · rw [Nat.Coprime, Nat.gcd_div hg_dvd_x hg_dvd_N, Nat.div_self hg_pos]
  · rintro ⟨⟨d, hd⟩, y⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_attach, Finset.mem_filter, Finset.mem_range,
      true_and] at hp
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hL_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd)
      (Nat.pos_of_mem_divisors hd)
    have hgcd : ((N / d) * y).gcd N = N / d := by
      calc ((N / d) * y).gcd N
          = ((N / d) * y).gcd ((N / d) * d) := by rw [Nat.div_mul_cancel hdvd]
        _ = N / d := by rw [Nat.gcd_mul_left, hp.2.gcd_eq_one, mul_one]
    ext
    · simp only [hgcd, Nat.div_div_self hdvd (NeZero.ne N)]
    · simp only [hgcd, Nat.mul_div_cancel_left y hL_pos, heq_eq_eq]
  · intro x _
    have hg_dvd_x : x.gcd N ∣ x := Nat.gcd_dvd_left x N
    have hg_dvd_N : x.gcd N ∣ N := Nat.gcd_dvd_right x N
    rw [Nat.div_div_self hg_dvd_N (NeZero.ne N), Nat.mul_div_cancel' hg_dvd_x]
  · rintro ⟨⟨d, hd⟩, y⟩ _
    have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    exact stdAddChar_intCast_div_mul (Nat.dvd_of_mem_divisors hd) a y

/-- **Divisor-sum orthogonality of Ramanujan sums** (`Finset` subtype form): for `N ≥ 1` and
`a : ℤ`, summing `c_d(a)` over `d : N.divisors` yields `N` if `N ∣ a` and `0` otherwise. -/
theorem sum_divisors_ramanujanSum (N : ℕ) [NeZero N] (a : ℤ) :
    ∑ d : N.divisors, ramanujanSum d.val (a : ZMod d.val) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  simpa only [Finset.univ_eq_attach] using sum_divisors_attach_ramanujanSum N a

end DivisorOrthogonality

/-! ### Kluyver–Ramanujan formula, integrality, multiplicativity, and Hölder's identity -/

section KluyverRamanujanAndHolder

private lemma filter_divisors_int_dvd (N : ℕ) (hN : N ≠ 0) (a : ℤ) :
    N.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ a) = (Int.gcd a N).divisors := by
  have hgcd_ne : a.natAbs.gcd N ≠ 0 := Nat.gcd_ne_zero_right hN
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_def, Int.natAbs_natCast,
    Nat.dvd_gcd_iff, Int.ofNat_dvd_left, hN, hgcd_ne, ne_eq, not_false_eq_true, and_true]
  tauto

/-- **Kluyver–Ramanujan expansion and integrality** (`ℤ`-cast form): for every `N ≥ 1` and
`a : ℤ`, `ramanujanSum N (a : ZMod N)` equals the integer divisor sum `intRamanujanSum N a`. -/
theorem ramanujanSum_intCast_eq_intRamanujanSum (N : ℕ) [NeZero N] (a : ℤ) :
    ramanujanSum N (a : ZMod N) = (intRamanujanSum N a : ℂ) := by
  classical
  let f : ℕ → ℂ := fun n ↦ if hn : n = 0 then 0 else @ramanujanSum n ⟨hn⟩ (a : ZMod n)
  let g : ℕ → ℂ := fun n ↦ if (n : ℤ) ∣ a then (n : ℂ) else 0
  have hfg : ∀ n > 0, ∑ d ∈ n.divisors, f d = g n := by
    intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    rw [← Finset.sum_attach]
    have hcongr : ∑ d ∈ n.divisors.attach, f d.val =
        ∑ d ∈ n.divisors.attach, ramanujanSum d.val (a : ZMod d.val) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      exact dite_eq_right (Nat.pos_of_mem_divisors d.property).ne'
    rw [hcongr, sum_divisors_attach_ramanujanSum]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) N (NeZero.pos N)
  have hfN : f N = ramanujanSum N (a : ZMod N) := dite_eq_right (NeZero.ne N)
  rw [hfN, Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * g y)] at hinv
  rw [← hinv, intRamanujanSum_def, ← filter_divisors_int_dvd N (NeZero.ne N) a, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : (d : ℤ) ∣ a
  · simp [g, hd, mul_comm]
  · simp [g, hd]

/-- **Kluyver–Ramanujan expansion** (`ℕ`-cast form). -/
theorem ramanujanSum_natCast_eq_intRamanujanSum (N : ℕ) [NeZero N] (a : ℕ) :
    ramanujanSum N (a : ZMod N) = (intRamanujanSum N a : ℂ) := by
  simpa using ramanujanSum_intCast_eq_intRamanujanSum N (a : ℤ)

/-- **Kluyver–Ramanujan expansion** (`ZMod.val` form): every value of `ramanujanSum N` is an
integer given by `intRamanujanSum N a.val`. -/
theorem ramanujanSum_eq_intRamanujanSum_val (N : ℕ) [NeZero N] (a : ZMod N) :
    ramanujanSum N a = (intRamanujanSum N a.val : ℂ) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact ramanujanSum_natCast_eq_intRamanujanSum N a.val

/-- **Divisor-sum orthogonality of integer Ramanujan sums**: for `N ≥ 1` and `a : ℤ`,
`∑ d ∈ N.divisors, intRamanujanSum d a` equals `N` if `N ∣ a` and `0` otherwise. -/
theorem sum_divisors_intRamanujanSum (N : ℕ) [NeZero N] (a : ℤ) :
    ∑ d ∈ N.divisors, intRamanujanSum d a = if (N : ℤ) ∣ a then (N : ℤ) else 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum, ← Finset.sum_attach (s := N.divisors)]
  have hcongr : ∑ d ∈ N.divisors.attach, (intRamanujanSum d.val a : ℂ) =
      ∑ d ∈ N.divisors.attach, ramanujanSum d.val (a : ZMod d.val) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact (ramanujanSum_intCast_eq_intRamanujanSum d.val a).symm
  rw [hcongr, sum_divisors_attach_ramanujanSum]
  split_ifs <;> simp

/-- At shift `0`, `ZMod.intRamanujanSum N 0` equals Euler's totient `φ(N)` for all `N : ℕ`. -/
@[simp, grind =]
theorem intRamanujanSum_zero_right (N : ℕ) : intRamanujanSum N 0 = N.totient := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have : NeZero N := ⟨hN⟩
    apply Int.cast_injective (α := ℂ)
    rw [← ramanujanSum_intCast_eq_intRamanujanSum, Int.cast_zero, ramanujanSum_zero,
      Int.cast_natCast]

/-- When `gcd(a, N) = 1`, the integer Ramanujan sum evaluates to the Möbius function `μ(N)`. -/
theorem intRamanujanSum_of_coprime {N : ℕ} {a : ℤ} (h : Int.gcd a N = 1) :
    intRamanujanSum N a = μ N := by
  rw [intRamanujanSum_def, h, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_mul,
    Nat.div_one]

/-- At shift `1`, `ZMod.intRamanujanSum N 1` equals `μ(N)` for all `N : ℕ`. -/
@[simp, grind =]
theorem intRamanujanSum_one_right (N : ℕ) : intRamanujanSum N 1 = μ N :=
  intRamanujanSum_of_coprime (by simp)

/-- At any unit `a` of `ZMod N`, Ramanujan's sum equals `μ(N)`. -/
theorem ramanujanSum_of_isUnit {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    ramanujanSum N a = μ N := by
  have hcop : a.val.Coprime N := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have hgcd : Int.gcd (a.val : ℤ) N = 1 := by
    rwa [Int.gcd_natCast_natCast]
  rw [ramanujanSum_eq_intRamanujanSum_val, intRamanujanSum_of_coprime hgcd]

/-- At `1 : ZMod N`, Ramanujan's sum equals `μ(N)`. -/
@[simp, grind =]
theorem ramanujanSum_one (N : ℕ) [NeZero N] : ramanujanSum N 1 = μ N :=
  ramanujanSum_of_isUnit isUnit_one

/-! #### Multiplicativity in the modulus and Hölder's closed form -/

private def dvdIdArithFun (a : ℤ) : ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else if (d : ℤ) ∣ a then (d : ℤ) else 0
  map_zero' := rfl

private lemma isMultiplicative_dvdIdArithFun (a : ℤ) :
    (dvdIdArithFun a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [dvdIdArithFun], fun {m n} hm hn hmn ↦ ?_⟩
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  have hdvd : ((m * n : ℕ) : ℤ) ∣ a ↔ (m : ℤ) ∣ a ∧ (n : ℤ) ∣ a := by
    simp only [Int.ofNat_dvd_left]
    exact ⟨fun h ↦ ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩,
      fun ⟨hm', hn'⟩ ↦ hmn.mul_dvd_of_dvd_of_dvd hm' hn'⟩
  simp only [dvdIdArithFun, ArithmeticFunction.coe_mk, ite_eq_right hm, ite_eq_right hn,
    ite_eq_right hmn0, hdvd]
  by_cases hma : (m : ℤ) ∣ a <;> by_cases hna : (n : ℤ) ∣ a <;> simp [hma, hna]

private def intRamanujanArithFun (a : ℤ) : ArithmeticFunction ℤ where
  toFun N := intRamanujanSum N a
  map_zero' := intRamanujanSum_zero_left a

private lemma intRamanujanArithFun_eq_mul_moebius (a : ℤ) :
    intRamanujanArithFun a = dvdIdArithFun a * μ := by
  ext N
  rcases eq_or_ne N 0 with rfl | hN
  · simp [intRamanujanArithFun]
  · simp only [intRamanujanArithFun, ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y ↦ dvdIdArithFun a x * μ y), intRamanujanSum_def,
      ← filter_divisors_int_dvd N hN a]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    by_cases hda : (d : ℤ) ∣ a <;> simp [dvdIdArithFun, hd0, hda]

private lemma isMultiplicative_intRamanujanArithFun (a : ℤ) :
    (intRamanujanArithFun a).IsMultiplicative := by
  rw [intRamanujanArithFun_eq_mul_moebius]
  exact (isMultiplicative_dvdIdArithFun a).mul ArithmeticFunction.isMultiplicative_moebius

/-- **Modulus multiplicativity of integer Ramanujan sums**: for coprime `m, n : ℕ` and any `a : ℤ`,
`c_{mn}^ℤ(a) = c_m^ℤ(a) * c_n^ℤ(a)`. -/
theorem intRamanujanSum_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (a : ℤ) :
    intRamanujanSum (m * n) a = intRamanujanSum m a * intRamanujanSum n a :=
  (isMultiplicative_intRamanujanArithFun a).map_mul_of_coprime h

/-- **Modulus multiplicativity of Ramanujan sums**: for coprime `m, n ≥ 1` and any `a : ℤ`,
`c_{mn}(a) = c_m(a) * c_n(a)`. -/
theorem ramanujanSum_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (a : ℤ) :
    ramanujanSum (m * n) (a : ZMod (m * n)) =
      ramanujanSum m (a : ZMod m) * ramanujanSum n (a : ZMod n) := by
  simp only [ramanujanSum_intCast_eq_intRamanujanSum, intRamanujanSum_mul_of_coprime h,
    Int.cast_mul]

private def holderArithFun (a : ℤ) : ArithmeticFunction ℤ where
  toFun N :=
    if N = 0 then 0
    else μ (N / Int.gcd a N) * ((N.totient / (N / Int.gcd a N).totient : ℕ) : ℤ)
  map_zero' := rfl

private lemma isMultiplicative_holderArithFun (a : ℤ) :
    (holderArithFun a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [holderArithFun], fun {m n} hm hn hmn ↦ ?_⟩
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  have hgcd_mul : Int.gcd a ((m * n : ℕ) : ℤ) = Int.gcd a m * Int.gcd a n := by
    rw [Int.gcd_def, Int.gcd_def, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast,
      Int.natAbs_natCast]
    exact hmn.gcd_mul a.natAbs
  have hgm : Int.gcd a m ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a m)
  have hgn : Int.gcd a n ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a n)
  set m' := m / Int.gcd a m
  set n' := n / Int.gcd a n
  have hm'_dvd : m' ∣ m := Nat.div_dvd_of_dvd hgm
  have hn'_dvd : n' ∣ n := Nat.div_dvd_of_dvd hgn
  have hdiv_mul : (m * n) / Int.gcd a ((m * n : ℕ) : ℤ) = m' * n' := by
    rw [hgcd_mul, Nat.div_mul_div_comm hgm hgn]
  have hcop' : m'.Coprime n' := hmn.of_dvd hm'_dvd hn'_dvd
  have hmu : μ (m' * n') = μ m' * μ n' :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop'
  have hphi : (m * n).totient / (m' * n').totient =
      (m.totient / m'.totient) * (n.totient / n'.totient) := by
    rw [Nat.totient_mul hmn, Nat.totient_mul hcop',
      Nat.div_mul_div_comm (Nat.totient_dvd_of_dvd hm'_dvd) (Nat.totient_dvd_of_dvd hn'_dvd)]
  dsimp only [holderArithFun, ArithmeticFunction.coe_mk]
  rw [ite_eq_right hm, ite_eq_right hn, ite_eq_right hmn0, hdiv_mul, hmu, hphi]
  push_cast
  ring

private lemma intRamanujanArithFun_prime_pow (a : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    intRamanujanArithFun a (p ^ k) = holderArithFun a (p ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [(isMultiplicative_intRamanujanArithFun a).map_one,
      (isMultiplicative_holderArithFun a).map_one]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hgcd_dvd : Int.gcd a ((p ^ k : ℕ) : ℤ) ∣ p ^ k :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a ((p ^ k : ℕ) : ℤ))
  obtain ⟨r, hr_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  have hlhs : intRamanujanArithFun a (p ^ k) =
      ∑ j ∈ Finset.range (r + 1), (p ^ j : ℤ) * μ (p ^ (k - j)) := by
    simp only [intRamanujanArithFun, ArithmeticFunction.coe_mk, intRamanujanSum_def, hgcd_eq,
      Nat.sum_divisors_prime_pow hp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr_le
    rw [Nat.pow_div hj_le hp.pos, Nat.cast_pow]
  have hrhs : holderArithFun a (p ^ k) =
      μ (p ^ (k - r)) * (((p ^ k).totient / (p ^ (k - r)).totient : ℕ) : ℤ) := by
    simp only [holderArithFun, ArithmeticFunction.coe_mk, ite_eq_right hpk_ne, hgcd_eq,
      Nat.pow_div hr_le hp.pos]
  rw [hlhs, hrhs]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rcases Nat.lt_or_eq_of_le hr_le with hr_lt | rfl
  · have hr1_le : r + 1 ≤ k := hr_lt
    rcases Nat.lt_or_eq_of_le hr1_le with hr_lt2 | hk_eq
    · -- Case `r + 2 ≤ k`: every term has `k - j ≥ 2`, so `μ` vanishes on both sides.
      have hsub_ne : k - r ≠ 0 := by omega
      have hsub_ne1 : k - r ≠ 1 := by omega
      rw [ArithmeticFunction.moebius_apply_prime_pow hp hsub_ne, ite_eq_right hsub_ne1, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkj0 : k - j ≠ 0 := by omega
      have hkj1 : k - j ≠ 1 := by omega
      rw [ArithmeticFunction.moebius_apply_prime_pow hp hkj0, ite_eq_right hkj1, mul_zero]
    · -- Case `r + 1 = k`: only `j = r` survives, giving `-p ^ r` on both sides.
      subst hk_eq
      rw [Finset.sum_range_succ, Finset.sum_eq_zero]
      · rw [Nat.add_sub_cancel_left, pow_one, ArithmeticFunction.moebius_apply_prime hp,
          Nat.totient_prime_pow_succ hp r, Nat.totient_prime hp, Nat.mul_div_left _ hp1_pos,
          zero_add]
        push_cast
        ring
      · intro j hj
        have hj_lt : j < r := Finset.mem_range.mp hj
        have hkj0 : r + 1 - j ≠ 0 := by omega
        have hkj1 : r + 1 - j ≠ 1 := by omega
        rw [ArithmeticFunction.moebius_apply_prime_pow hp hkj0, ite_eq_right hkj1, mul_zero]
  · -- Case `r = k`: only `j = k - 1` and `j = k` survive, giving `φ(p ^ k)`.
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hk_pos).symm⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [Nat.sub_self, Nat.add_sub_cancel_left, pow_zero, pow_one,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        Nat.totient_one, Nat.div_one, Nat.totient_prime_pow_succ hp m, zero_add]
      have hle : 1 ≤ p := hp.pos
      zify [hle]
      ring
    · intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hmj0 : m + 1 - j ≠ 0 := by omega
      have hmj1 : m + 1 - j ≠ 1 := by omega
      rw [ArithmeticFunction.moebius_apply_prime_pow hp hmj0, ite_eq_right hmj1, mul_zero]

private lemma intRamanujanArithFun_eq_holderArithFun (a : ℤ) :
    intRamanujanArithFun a = holderArithFun a :=
  (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (intRamanujanArithFun a) (isMultiplicative_intRamanujanArithFun a)
    (holderArithFun a) (isMultiplicative_holderArithFun a)).mpr
    fun p k hp ↦ intRamanujanArithFun_prime_pow a (p := p) hp k

/-- **Hölder's formula for integer Ramanujan sums**: for `N ≥ 1` and `a : ℤ`, with
`m = N / gcd(a, N)`, `c_N^ℤ(a) = μ(m) * (φ(N) / φ(m))`, where `φ(m) ∣ φ(N)` in `ℕ`. -/
theorem intRamanujanSum_eq_holder {N : ℕ} [NeZero N] (a : ℤ) :
    intRamanujanSum N a =
      μ (N / Int.gcd a N) * ((N.totient / (N / Int.gcd a N).totient : ℕ) : ℤ) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f N)
    (intRamanujanArithFun_eq_holderArithFun a)
  simpa only [intRamanujanArithFun, holderArithFun, ArithmeticFunction.coe_mk,
    ite_eq_right (NeZero.ne N)] using h

/-- **Hölder's formula for Ramanujan sums** (`ℤ`-cast form). -/
theorem ramanujanSum_intCast_eq_holder {N : ℕ} [NeZero N] (a : ℤ) :
    ramanujanSum N (a : ZMod N) =
      μ (N / Int.gcd a N) * ((N.totient / (N / Int.gcd a N).totient : ℕ) : ℂ) := by
  rw [ramanujanSum_intCast_eq_intRamanujanSum, intRamanujanSum_eq_holder]
  push_cast
  rfl

/-- **Hölder's formula for Ramanujan sums** (`ℕ`-cast form). -/
theorem ramanujanSum_natCast_eq_holder {N : ℕ} [NeZero N] (a : ℕ) :
    ramanujanSum N (a : ZMod N) =
      μ (N / Nat.gcd a N) * ((N.totient / (N / Nat.gcd a N).totient : ℕ) : ℂ) := by
  simpa only [Int.cast_natCast, Int.gcd_natCast_natCast] using
    ramanujanSum_intCast_eq_holder (N := N) (a : ℤ)

/-- **Hölder's formula for Ramanujan sums** (`ZMod N` form): for `N ≥ 1` and `a : ZMod N`,
`c_N(a) = μ(N / gcd(a.val, N)) * (φ(N) / φ(N / gcd(a.val, N)))`. -/
theorem ramanujanSum_eq_holder {N : ℕ} [NeZero N] (a : ZMod N) :
    ramanujanSum N a =
      μ (N / Nat.gcd a.val N) * ((N.totient / (N / Nat.gcd a.val N).totient : ℕ) : ℂ) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact ramanujanSum_natCast_eq_holder a.val

/-- **Prime-modulus evaluation of Ramanujan's sum**: for prime `p`, `c_p(a)` equals `p - 1` at
`a = 0` and `-1` at all nonzero residues `a ≠ 0`. -/
theorem ramanujanSum_prime {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ramanujanSum p a = if a = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
  have hp : p.Prime := Fact.out
  by_cases ha : a = 0
  · rw [ha, ite_eq_left rfl, ramanujanSum_zero, Nat.totient_prime hp]
  · rw [ite_eq_right ha, ramanujanSum_of_isUnit (IsUnit.mk0 a ha),
      ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one]

end KluyverRamanujanAndHolder

/-! ### Convolution idempotence, Carmichael–Parseval identity, and composite witnesses -/

section Orthogonality

/-- **Additive convolution idempotence of Ramanujan sums**: for `N ≥ 1` and `k : ZMod N`,
`∑ a : ZMod N, c_N(a) * c_N(k - a) = N * c_N(k)`. -/
theorem sum_ramanujanSum_mul_sub (N : ℕ) [NeZero N] (k : ZMod N) :
    ∑ a : ZMod N, ramanujanSum N a * ramanujanSum N (k - a) = (N : ℂ) * ramanujanSum N k := by
  classical
  calc
    ∑ a : ZMod N, ramanujanSum N a * ramanujanSum N (k - a)
        = ∑ a : ZMod N, ∑ u : (ZMod N)ˣ, ∑ v : (ZMod N)ˣ,
            ZMod.stdAddChar (k * (v : ZMod N)) *
              ZMod.stdAddChar (a * ((u : ZMod N) - (v : ZMod N))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ramanujanSum_eq_sum_units, ramanujanSum_eq_sum_units, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ u : (ZMod N)ˣ, ∑ v : (ZMod N)ˣ, ZMod.stdAddChar (k * (v : ZMod N)) *
          ∑ a : ZMod N, ZMod.stdAddChar (a * ((u : ZMod N) - (v : ZMod N))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u : (ZMod N)ˣ, ZMod.stdAddChar (k * (u : ZMod N)) * (N : ℂ) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu
        have hsub : (u : ZMod N) - (v : ZMod N) ≠ 0 :=
          sub_ne_zero.mpr (mt Units.ext hvu.symm)
        rw [ite_eq_right hsub, Nat.cast_zero, mul_zero]
      · exact fun hu ↦ absurd (Finset.mem_univ u) hu
    _ = (N : ℂ) * ramanujanSum N k := by
      rw [← Finset.sum_mul, mul_comm, ramanujanSum_eq_sum_units]

/-- Integer-valued convolution idempotence of `ZMod.intRamanujanSum` over `Finset.range N`. -/
theorem sum_intRamanujanSum_mul_sub (N : ℕ) [NeZero N] (k : ℤ) :
    ∑ a ∈ Finset.range N, intRamanujanSum N a * intRamanujanSum N (k - a) =
      (N : ℤ) * intRamanujanSum N k := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [← ZMod.sum_val_eq_sum_range
    (fun a ↦ (intRamanujanSum N a : ℂ) * (intRamanujanSum N (k - a) : ℂ)),
    ← ramanujanSum_intCast_eq_intRamanujanSum N k, ← sum_ramanujanSum_mul_sub N (k : ZMod N)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← ramanujanSum_eq_intRamanujanSum_val N a, ← ramanujanSum_intCast_eq_intRamanujanSum N]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- **Carmichael–Parseval identity** (algebraic square form):
`∑ a : ZMod N, c_N(a) ^ 2 = N * φ(N)`. -/
theorem sum_ramanujanSum_sq (N : ℕ) [NeZero N] :
    ∑ a : ZMod N, ramanujanSum N a ^ 2 = (N : ℂ) * (N.totient : ℂ) := by
  have h := sum_ramanujanSum_mul_sub N 0
  simp only [zero_sub, ramanujanSum_neg, ← sq, ramanujanSum_zero] at h
  exact h

/-- Integer-valued Carmichael–Parseval identity over `Finset.range N`. -/
theorem sum_intRamanujanSum_sq (N : ℕ) [NeZero N] :
    ∑ a ∈ Finset.range N, intRamanujanSum N a ^ 2 = (N : ℤ) * (N.totient : ℤ) := by
  have h := sum_intRamanujanSum_mul_sub N 0
  simp only [zero_sub, intRamanujanSum_neg_right, ← sq, intRamanujanSum_zero_right] at h
  exact h

/-- **Carmichael–Parseval identity** ($\ell^2$ norm-square form):
`∑ a : ZMod N, ‖c_N(a)‖ ^ 2 = N * φ(N)`. -/
theorem sum_norm_ramanujanSum_sq (N : ℕ) [NeZero N] :
    ∑ a : ZMod N, ‖ramanujanSum N a‖ ^ 2 = (N : ℝ) * (N.totient : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← sum_ramanujanSum_sq N]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.mul_conj', conj_ramanujanSum, sq]

/-- Sum of `ZMod.ramanujanSum N a` over a complete residue system modulo `N`: `1` if `N = 1` and
`0` if `N > 1`. -/
theorem sum_ramanujanSum (N : ℕ) [NeZero N] :
    ∑ a : ZMod N, ramanujanSum N a = if N = 1 then 1 else 0 := by
  classical
  by_cases hN : N = 1
  · subst hN
    simp
  · rw [ite_eq_right hN]
    simp_rw [ramanujanSum_eq_sum_units]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [AddChar.sum_mulShift (u : ZMod N) (ZMod.isPrimitive_stdAddChar N)]
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN
    rw [ite_eq_right u.ne_zero, Nat.cast_zero]

/-! #### Explicit composite-modulus evaluations and non-vacuity witnesses (`N = 12`) -/

/-- At composite non-squarefree modulus `12`, `c_{12}(1) = μ(12) = 0`. -/
theorem ramanujanSum_twelve_one : ramanujanSum 12 1 = 0 := by
  have hnsq : ¬Squarefree (12 : ℕ) := by decide
  rw [ramanujanSum_one, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero]

/-- At modulus `12` and shift `2`, Hölder's formula gives `c_{12}(2) = μ(6) * (φ(12)/φ(6)) = 2`. -/
theorem ramanujanSum_twelve_two : ramanujanSum 12 2 = 2 := by
  rw [show (2 : ZMod 12) = ((2 : ℕ) : ZMod 12) from rfl, ramanujanSum_natCast_eq_holder]
  have hgcd : Nat.gcd 2 12 = 2 := by decide
  have hphi12 : (12 : ℕ).totient = 4 := by decide
  have hphi6 : (6 : ℕ).totient = 2 := by decide
  have hmu6 : μ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  rw [hgcd, show 12 / 2 = 6 from rfl, hmu6, hphi12, hphi6]
  norm_num

/-- At modulus `12` and shift `4`, Hölder's formula gives `c_{12}(4) = μ(3) * (φ(12)/φ(3)) = -2`. -/
theorem ramanujanSum_twelve_four : ramanujanSum 12 4 = -2 := by
  rw [show (4 : ZMod 12) = ((4 : ℕ) : ZMod 12) from rfl, ramanujanSum_natCast_eq_holder]
  have hgcd : Nat.gcd 4 12 = 4 := by decide
  have hphi12 : (12 : ℕ).totient = 4 := by decide
  have hphi3 : (3 : ℕ).totient = 2 := by decide
  rw [hgcd, show 12 / 4 = 3 from rfl, ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    hphi12, hphi3]
  norm_num

/-- At modulus `12` and shift `6`, Hölder's formula gives `c_{12}(6) = μ(2) * (φ(12)/φ(2)) = -4`. -/
theorem ramanujanSum_twelve_six : ramanujanSum 12 6 = -4 := by
  rw [show (6 : ZMod 12) = ((6 : ℕ) : ZMod 12) from rfl, ramanujanSum_natCast_eq_holder]
  have hgcd : Nat.gcd 6 12 = 6 := by decide
  have hphi12 : (12 : ℕ).totient = 4 := by decide
  rw [hgcd, show 12 / 6 = 2 from rfl, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    hphi12, Nat.totient_two]
  norm_num

/-- Non-vacuity witness: on the nontrivial composite ring `ZMod 12`, `ZMod.ramanujanSum 12` attains
both zero and nonzero (positive and negative) values. -/
theorem exists_ramanujanSum_twelve_zero_and_ne_zero :
    (∃ a : ZMod 12, ramanujanSum 12 a = 0) ∧ (∃ a : ZMod 12, ramanujanSum 12 a ≠ 0) :=
  ⟨⟨1, ramanujanSum_twelve_one⟩, ⟨4, by rw [ramanujanSum_twelve_four]; norm_num⟩⟩

end Orthogonality

end ZMod

namespace DirichletCharacter

open scoped ArithmeticFunction.Moebius

/-- The Gauss sum of the principal Dirichlet character modulo `N ≥ 1` against the shifted standard
additive character `ZMod.stdAddChar.mulShift a` is `ZMod.ramanujanSum N a`. -/
theorem gaussSum_one_mulShift_stdAddChar (N : ℕ) [NeZero N] (a : ZMod N) :
    gaussSum (1 : DirichletCharacter ℂ N) (ZMod.stdAddChar.mulShift a) = ZMod.ramanujanSum N a :=
  (ZMod.ramanujanSum_def N a).symm

end DirichletCharacter
