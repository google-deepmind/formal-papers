module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Algebra.Quaternion.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.CentralSimple.Real
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Real and Complex Division $\star$-Algebras and Rigidity of Positive Involutions

Building on `TauCeti`'s classification of finite-dimensional division algebras over algebraically
closed fields (`TauCeti.nonempty_algEquiv_self_of_finiteDimensional_divisionRing`) and over
$\mathbb{R}$ (`TauCeti.nonempty_algEquiv_real_or_complex_or_quaternion`, Frobenius's theorem),
this module constructs the pure imaginary subspace of a finite-dimensional real division algebra,
establishes rigidity of two-term positive involutions on $\mathbb{R}$, $\mathbb{C}$, and the
Hamilton quaternions $\mathbb{H} = \mathbb{H}[\mathbb{R}]$, and proves the $\star$-algebra
classification of finite-dimensional real and complex division $\star$-algebras.

## Main declarations

- `DivisionRing.exists_algEquiv_of_isAlgClosed`: finite-dimensional division algebra over an
  algebraically closed field $K$ is isomorphic to $K$ (deferred compatibility wrapper over
  `TauCeti.nonempty_algEquiv_self_of_finiteDimensional_divisionRing` for external callers).
- `DivisionRing.pureImagSubmodule`: the $\mathbb{R}$-subspace
  $V = \{x \in D \mid \exists r \le 0,\, x^2 = r \cdot 1\}$ of pure imaginary elements of a
  finite-dimensional real division algebra $D$.
- `DivisionRing.real_involution_eq_id`, `DivisionRing.complex_involution_eq_id_or_conj`,
  `DivisionRing.complex_involution_eq_conj_of_two_sum_eq_zero`,
  `DivisionRing.quaternion_involution_eq_star_of_two_sum_eq_zero`: rigidity of $\mathbb{R}$-linear
  involutions on $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}[\mathbb{R}]$ under the two-term
  positivity condition $s(a) a + s(b) b = 0 \implies a = b = 0$.
- `DivisionRing.exists_starAlgEquiv_real_complex_or_quaternion`,
  `DivisionRing.exists_starAlgEquiv_complex`: $\star$-algebra classification over $\mathbb{R}$
  (under two-term positivity) and over $\mathbb{C}$.
- `DivisionRing.real_two_sum_eq_zero`, `DivisionRing.complex_two_sum_eq_zero`,
  `DivisionRing.quaternion_two_sum_eq_zero`,
  `DivisionRing.exists_not_two_sum_eq_zero_complex_id`: positive witnesses on $\mathbb{R}$,
  $\mathbb{C}$, $\mathbb{H}[\mathbb{R}]$ and a negative witness showing that the trivial
  involution on $\mathbb{C}$ fails two-term positivity.

## References

* Joel A. Shelton, *Near-Trinions: Complete Classification of Unital Three-Dimensional Real
  Associative Algebras*, arXiv:2606.12773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion

namespace DivisionRing

/-! ### Division algebras over algebraically closed fields -/

section AlgClosed

/-- Every finite-dimensional associative division algebra over an algebraically closed field $K$
is isomorphic to $K$ as a $K$-algebra. -/
theorem exists_algEquiv_of_isAlgClosed (K D : Type*) [Field K] [IsAlgClosed K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] :
    Nonempty (D ≃ₐ[K] K) :=
  TauCeti.nonempty_algEquiv_self_of_finiteDimensional_divisionRing

/-- Every finite-dimensional associative division $\star$-algebra over $\mathbb{C}$ (with
conjugate-linear $\star$) is $\star$-isomorphic to $\mathbb{C}$ as a $\mathbb{C}$-$\star$-algebra.
-/
theorem exists_starAlgEquiv_complex (D : Type*) [DivisionRing D] [Algebra ℂ D]
    [FiniteDimensional ℂ D] [StarRing D] [StarModule ℂ D] :
    Nonempty (D ≃⋆ₐ[ℂ] ℂ) := by
  obtain ⟨e⟩ := TauCeti.nonempty_algEquiv_self_of_finiteDimensional_divisionRing (k := ℂ) (D := D)
  refine ⟨{ e with
    map_smul' := fun c x ↦ map_smul e c x
    map_star' := fun x ↦ ?_ }⟩
  have hx : x = (e x) • (1 : D) := by
    apply e.injective
    simp
  change e (star x) = star (e x)
  conv_lhs => rw [hx]
  rw [star_smul, star_one, map_smul, map_one, smul_eq_mul, mul_one]

end AlgClosed

/-! ### Pure imaginary subspace over $\mathbb{R}$ -/

section PureImag

private lemma pure_smul {D : Type*} [DivisionRing D] [Algebra ℝ D]
    {x : D} (hx : ∃ s : ℝ, s ≤ 0 ∧ x ^ 2 = algebraMap ℝ D s) (c : ℝ) :
    ∃ s : ℝ, s ≤ 0 ∧ (c • x) ^ 2 = algebraMap ℝ D s := by
  obtain ⟨s, hs, hxs⟩ := hx
  refine ⟨c ^ 2 * s, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hs, ?_⟩
  rw [sq, smul_mul_smul_comm, ← sq, ← sq, hxs, Algebra.smul_def, ← map_mul]

private lemma complex_re_eq_zero_of_sq_eq_real_nonpos {z : ℂ} {s : ℝ} (hs : s ≤ 0)
    (hz : z ^ 2 = algebraMap ℝ ℂ s) : z.re = 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.coe_algebraMap,
    Complex.ofReal_re, Complex.ofReal_im] at hre him
  by_contra h
  have hzim : z.im = 0 := (mul_eq_zero.mp (show z.re * z.im = 0 by linarith)).resolve_left h
  rw [hzim] at hre
  have hpos : 0 < z.re * z.re := mul_self_pos.mpr h
  linarith

private lemma quaternion_re_eq_zero_of_sq_eq_real_nonpos {q : ℍ[ℝ]} {s : ℝ} (hs : s ≤ 0)
    (hq : q ^ 2 = algebraMap ℝ ℍ[ℝ] s) : q.re = 0 := by
  have hre := congrArg QuaternionAlgebra.re hq
  have hi := congrArg QuaternionAlgebra.imI hq
  have hj := congrArg QuaternionAlgebra.imJ hq
  have hk := congrArg QuaternionAlgebra.imK hq
  simp only [sq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.coe_algebraMap, QuaternionAlgebra.re_coe,
    QuaternionAlgebra.imI_coe, QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe] at hre hi hj hk
  by_contra h
  have h1 : q.imI = 0 := (mul_eq_zero.mp (show q.re * q.imI = 0 by linarith)).resolve_left h
  have h2 : q.imJ = 0 := (mul_eq_zero.mp (show q.re * q.imJ = 0 by linarith)).resolve_left h
  have h3 : q.imK = 0 := (mul_eq_zero.mp (show q.re * q.imK = 0 by linarith)).resolve_left h
  rw [h1, h2, h3] at hre
  have hpos : 0 < q.re * q.re := mul_self_pos.mpr h
  linarith

private lemma pure_add {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]
    {x y : D} (hx : ∃ s : ℝ, s ≤ 0 ∧ x ^ 2 = algebraMap ℝ D s)
    (hy : ∃ t : ℝ, t ≤ 0 ∧ y ^ 2 = algebraMap ℝ D t) :
    ∃ u : ℝ, u ≤ 0 ∧ (x + y) ^ 2 = algebraMap ℝ D u := by
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  rcases TauCeti.nonempty_algEquiv_real_or_complex_or_quaternion D with hR | hC | hH
  · obtain ⟨e⟩ := hR
    have hex : e x = 0 := by
      have h : (e x) ^ 2 = s := by simpa using congrArg e hxs
      nlinarith [sq_nonneg (e x)]
    have hey : e y = 0 := by
      have h : (e y) ^ 2 = t := by simpa using congrArg e hyt
      nlinarith [sq_nonneg (e y)]
    refine ⟨0, le_rfl, e.injective ?_⟩
    simp [hex, hey]
  · obtain ⟨e⟩ := hC
    have hex : (e x).re = 0 :=
      complex_re_eq_zero_of_sq_eq_real_nonpos hs (by simpa using congrArg e hxs)
    have hey : (e y).re = 0 :=
      complex_re_eq_zero_of_sq_eq_real_nonpos ht (by simpa using congrArg e hyt)
    refine ⟨-((e (x + y)).im ^ 2), neg_nonpos.mpr (sq_nonneg _), e.injective ?_⟩
    rw [map_pow, AlgEquiv.commutes]
    apply Complex.ext <;> simp [sq, hex, hey]
  · obtain ⟨e⟩ := hH
    have hex : (e x).re = 0 :=
      quaternion_re_eq_zero_of_sq_eq_real_nonpos hs (by simpa using congrArg e hxs)
    have hey : (e y).re = 0 :=
      quaternion_re_eq_zero_of_sq_eq_real_nonpos ht (by simpa using congrArg e hyt)
    refine ⟨-((e (x + y)).imI ^ 2 + (e (x + y)).imJ ^ 2 + (e (x + y)).imK ^ 2),
      neg_nonpos.mpr (by positivity), e.injective ?_⟩
    rw [map_pow, AlgEquiv.commutes]
    ext <;> simp [sq, hex, hey] <;> ring

/-- The $\mathbb{R}$-subspace of pure imaginary elements of a finite-dimensional real division
algebra $D$:
$$V = \{x \in D \mid \exists r \le 0,\, x^2 = r \cdot 1\}.$$ -/
def pureImagSubmodule (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Submodule ℝ D where
  carrier := {x : D | ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = algebraMap ℝ D r}
  add_mem' := by intro _ _ hx hy; exact pure_add hx hy
  zero_mem' := ⟨0, le_rfl, by simp⟩
  smul_mem' := by intro c _ hx; exact pure_smul hx c

/-- Definitional unfolding of `DivisionRing.pureImagSubmodule`. -/
lemma pureImagSubmodule_def {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    (pureImagSubmodule D : Set D) = {x : D | ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = algebraMap ℝ D r} :=
  rfl

/-- Membership criterion for `DivisionRing.pureImagSubmodule`. -/
@[simp, grind =]
lemma mem_pureImagSubmodule {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]
    {x : D} :
    x ∈ pureImagSubmodule D ↔ ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = algebraMap ℝ D r :=
  Iff.rfl

end PureImag

/-! ### Rigidity of positive involutions on $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}[\mathbb{R}]$
-/

section InvolutionRigidity

/-- Any $\mathbb{R}$-linear ring involution on $\mathbb{R}$ is the identity. -/
theorem real_involution_eq_id (s : ℝ → ℝ) (h1 : s 1 = 1)
    (hsmul : ∀ r x : ℝ, s (r • x) = r • s x) (x : ℝ) : s x = x := by
  have h := hsmul x 1
  simpa [h1] using h

/-- Any $\mathbb{R}$-linear ring involution on $\mathbb{C}$ is either the identity or complex
conjugation. -/
theorem complex_involution_eq_id_or_conj (s : ℂ → ℂ) (h1 : s 1 = 1)
    (hmul : ∀ a b : ℂ, s (a * b) = s b * s a) (hadd : ∀ a b : ℂ, s (a + b) = s a + s b)
    (hsmul : ∀ (r : ℝ) (z : ℂ), s (r • z) = r • s z) :
    (∀ z : ℂ, s z = z) ∨ (∀ z : ℂ, s z = star z) := by
  have h0 : s 0 = 0 := by
    have h := hsmul 0 0
    simpa using h
  let f : ℂ →ₐ[ℝ] ℂ :=
    { toFun := s
      map_one' := h1
      map_mul' := fun x y ↦ by rw [hmul, mul_comm]
      map_zero' := h0
      map_add' := hadd
      commutes' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one, hsmul, h1] }
  rcases Complex.real_algHom_eq_id_or_conj f with hid | hconj
  · exact Or.inl fun z ↦ congrArg (fun g : ℂ →ₐ[ℝ] ℂ ↦ g z) hid
  · exact Or.inr fun z ↦ congrArg (fun g : ℂ →ₐ[ℝ] ℂ ↦ g z) hconj

/-- An $\mathbb{R}$-linear ring involution on $\mathbb{C}$ satisfying two-term positivity
($s(a) a + s(b) b = 0 \implies a = b = 0$) is necessarily complex conjugation. -/
theorem complex_involution_eq_conj_of_two_sum_eq_zero (s : ℂ → ℂ) (h1 : s 1 = 1)
    (hmul : ∀ a b : ℂ, s (a * b) = s b * s a) (hadd : ∀ a b : ℂ, s (a + b) = s a + s b)
    (hsmul : ∀ (r : ℝ) (z : ℂ), s (r • z) = r • s z)
    (hpos : ∀ a b : ℂ, s a * a + s b * b = 0 → a = 0 ∧ b = 0) (z : ℂ) : s z = star z := by
  rcases complex_involution_eq_id_or_conj s h1 hmul hadd hsmul with hid | hconj
  · exfalso
    have h := hpos 1 Complex.I (by rw [hid 1, hid Complex.I, mul_one, Complex.I_mul_I,
      add_neg_cancel])
    exact one_ne_zero h.1
  · exact hconj z

/-- Helper: given a pure quaternion `u`, there exists a unit pure quaternion `v`
anticommuting with `u`. -/
private lemma exists_pure_anticomm_unit_quaternion {u : ℍ[ℝ]} (hure : u.re = 0) :
    ∃ v : ℍ[ℝ], star v = -v ∧ v * v = -1 ∧ u * v = -(v * u) := by
  by_cases hI : u.imI = 0
  · refine ⟨⟨0, 1, 0, 0⟩, by ext <;> simp, by ext <;> simp, ?_⟩
    ext <;> simp [hure, hI]
  · set w : ℍ[ℝ] := ⟨0, u.imJ, -u.imI, 0⟩
    have hw_norm : u.imJ ^ 2 + u.imI ^ 2 > 0 := by positivity
    set n : ℝ := Real.sqrt (u.imJ ^ 2 + u.imI ^ 2)
    have hn_pos : 0 < n := Real.sqrt_pos.mpr hw_norm
    refine ⟨n⁻¹ • w, ?_, ?_, ?_⟩
    · ext <;> simp [w]
    · ext
      · simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_neg,
          QuaternionAlgebra.re_one, w, smul_eq_mul, mul_zero, zero_mul, sub_zero, mul_neg,
          neg_mul, neg_neg]
        have hn2 : n ^ 2 = u.imJ ^ 2 + u.imI ^ 2 := Real.sq_sqrt hw_norm.le
        field_simp [hn_pos.ne']
        nlinarith [hn2]
      · simp [w]
      · simp [w]
      · simp [w]; ring
    · ext <;> simp [w, hure] <;> ring

/-- An $\mathbb{R}$-linear ring involution on $\mathbb{H}[\mathbb{R}]$ satisfying two-term
positivity ($s(a) a + s(b) b = 0 \implies a = b = 0$) is necessarily standard quaternion
conjugation. -/
theorem quaternion_involution_eq_star_of_two_sum_eq_zero (s : ℍ[ℝ] → ℍ[ℝ])
    (hinv : Function.Involutive s) (h1 : s 1 = 1)
    (hmul : ∀ a b : ℍ[ℝ], s (a * b) = s b * s a) (hadd : ∀ a b : ℍ[ℝ], s (a + b) = s a + s b)
    (hsmul : ∀ (r : ℝ) (q : ℍ[ℝ]), s (r • q) = r • s q)
    (hpos : ∀ a b : ℍ[ℝ], s a * a + s b * b = 0 → a = 0 ∧ b = 0) (x : ℍ[ℝ]) :
    s x = star x := by
  let φ : ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ] :=
    { toFun := fun q ↦ s (star q)
      invFun := fun q ↦ star (s q)
      left_inv := fun q ↦ by simp only [hinv _, star_star]
      right_inv := fun q ↦ by simp only [star_star, hinv _]
      map_mul' := fun a b ↦ by simp only [star_mul, hmul]
      map_add' := fun a b ↦ by simp only [star_add, hadd]
      map_smul' := fun r q ↦ by simp only [star_smul, star_trivial, hsmul] }
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv ℝ φ
  have hs_eq : ∀ q : ℍ[ℝ], s q = (u : ℍ[ℝ]) * star q * (↑u⁻¹ : ℍ[ℝ]) := fun q ↦ by
    have hq := hu (star q)
    simpa [φ] using hq
  have hcent : (star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ])) ∈ Subalgebra.center ℝ ℍ[ℝ] := by
    rw [Subalgebra.mem_center_iff]
    intro y
    have hss : s (s y) = y := hinv y
    rw [hs_eq, hs_eq, star_mul, star_mul, star_star] at hss
    have hinv_u : star (↑u⁻¹ : ℍ[ℝ]) = (star (u : ℍ[ℝ]))⁻¹ := by
      have hm : star (u : ℍ[ℝ]) * star (↑u⁻¹ : ℍ[ℝ]) = 1 := by
        rw [← star_mul, Units.inv_mul, star_one]
      exact eq_inv_of_mul_eq_one_right hm
    have hsu_ne : star (u : ℍ[ℝ]) ≠ 0 := fun h0 ↦ by
      have hu0 : (u : ℍ[ℝ]) = 0 := by
        calc (u : ℍ[ℝ]) = star (star (u : ℍ[ℝ])) := (star_star _).symm
          _ = star (0 : ℍ[ℝ]) := by rw [h0]
          _ = 0 := star_zero _
      exact u.ne_zero hu0
    have h1' : (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * y * star (u : ℍ[ℝ])) = y * (u : ℍ[ℝ]) := by
      calc (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * y * star (u : ℍ[ℝ]))
          = (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * (y * star (u : ℍ[ℝ]))) *
              ((↑u⁻¹ : ℍ[ℝ]) * (u : ℍ[ℝ])) := by rw [Units.inv_mul, mul_one, mul_assoc]
        _ = y * (u : ℍ[ℝ]) := by rw [← mul_assoc, hss]
    have h2 : (star (u : ℍ[ℝ]))⁻¹ * y * star (u : ℍ[ℝ]) =
        (↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ])) := by
      calc (star (u : ℍ[ℝ]))⁻¹ * y * star (u : ℍ[ℝ])
          = (↑u⁻¹ : ℍ[ℝ]) * (u : ℍ[ℝ]) * (star (↑u⁻¹ : ℍ[ℝ]) * y * star (u : ℍ[ℝ])) := by
              rw [Units.inv_mul, one_mul, hinv_u]
        _ = (↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ])) := by rw [mul_assoc, h1']
    have h3 : y * star (u : ℍ[ℝ]) = star (u : ℍ[ℝ]) * ((↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ]))) := by
      calc y * star (u : ℍ[ℝ])
          = star (u : ℍ[ℝ]) * ((star (u : ℍ[ℝ]))⁻¹ * y * star (u : ℍ[ℝ])) := by
              simp only [← mul_assoc, mul_inv_cancel₀ hsu_ne, one_mul]
        _ = star (u : ℍ[ℝ]) * ((↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ]))) := by rw [h2]
    calc y * (star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]))
        = y * star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]) := by rw [mul_assoc]
      _ = star (u : ℍ[ℝ]) * ((↑u⁻¹ : ℍ[ℝ]) * (y * (u : ℍ[ℝ]))) * (↑u⁻¹ : ℍ[ℝ]) := by rw [h3]
      _ = star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]) * y * ((u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ])) := by
            simp only [mul_assoc]
      _ = star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ]) * y := by rw [Units.mul_inv, mul_one]
  rw [TauCeti.Quaternion.center_eq_bot (by intro a b (h : 2 * a = 2 * b); linarith),
    Algebra.mem_bot] at hcent
  obtain ⟨c, hc⟩ := hcent
  have hstar_u : star (u : ℍ[ℝ]) = c • (u : ℍ[ℝ]) := by
    calc star (u : ℍ[ℝ])
        = (star (u : ℍ[ℝ]) * (↑u⁻¹ : ℍ[ℝ])) * (u : ℍ[ℝ]) := by
            rw [mul_assoc, Units.inv_mul, mul_one]
      _ = algebraMap ℝ ℍ[ℝ] c * (u : ℍ[ℝ]) := by rw [hc]
      _ = c • (u : ℍ[ℝ]) := by rw [Algebra.smul_def]
  have hc2 : c ^ 2 = 1 := by
    have hu_eq : (u : ℍ[ℝ]) = (c ^ 2) • (u : ℍ[ℝ]) := by
      calc (u : ℍ[ℝ]) = star (star (u : ℍ[ℝ])) := (star_star (u : ℍ[ℝ])).symm
        _ = star (c • (u : ℍ[ℝ])) := by rw [hstar_u]
        _ = c • star (u : ℍ[ℝ]) := by rw [star_smul, star_trivial]
        _ = c • (c • (u : ℍ[ℝ])) := by rw [hstar_u]
        _ = (c ^ 2) • (u : ℍ[ℝ]) := by rw [smul_smul, sq]
    have hdiff : (c ^ 2 - 1) • (u : ℍ[ℝ]) = 0 := by
      rw [sub_smul, one_smul, ← hu_eq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right u.ne_zero)
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · rw [one_smul] at hstar_u
    have him0 : (u : ℍ[ℝ]).im = 0 := by
      have hre : (star (u : ℍ[ℝ])).im = (u : ℍ[ℝ]).im := congrArg QuaternionAlgebra.im hstar_u
      rw [Quaternion.im_star] at hre
      have h2 : (2 : ℝ) • (u : ℍ[ℝ]).im = 0 := by
        rw [two_smul]
        calc (u : ℍ[ℝ]).im + (u : ℍ[ℝ]).im = -(u : ℍ[ℝ]).im + (u : ℍ[ℝ]).im := by rw [hre]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hcomm : (u : ℍ[ℝ]) * star x = star x * (u : ℍ[ℝ]) :=
      (TauCeti.Quaternion.forall_mul_comm_iff_im_eq_zero
        (by intro a b (h : 2 * a = 2 * b); linarith)).mpr him0 (star x)
    rw [hs_eq, hcomm, mul_assoc, Units.mul_inv, mul_one]
  · exfalso
    rw [neg_one_smul] at hstar_u
    have hure : (u : ℍ[ℝ]).re = 0 := by
      have hre : (star (u : ℍ[ℝ])).re = (-(u : ℍ[ℝ])).re := congrArg QuaternionAlgebra.re hstar_u
      simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at hre
      linarith
    obtain ⟨v, hv_star, hv_sq, huv⟩ := exists_pure_anticomm_unit_quaternion hure
    have hsv : s v = v := by
      rw [hs_eq, hv_star, mul_neg, huv, neg_neg, mul_assoc, Units.mul_inv, mul_one]
    have hbad := hpos 1 v (by rw [h1, hsv, mul_one, hv_sq, add_neg_cancel])
    exact one_ne_zero hbad.1

/-- Transport two-term positivity of `star` across an `ℝ`-algebra equivalence. -/
private lemma transport_two_sum_eq_zero {D E : Type*} [Ring D] [Algebra ℝ D] [StarRing D]
    [Ring E] [Algebra ℝ E] (e : D ≃ₐ[ℝ] E)
    (hpos : ∀ a b : D, star a * a + star b * b = 0 → a = 0 ∧ b = 0) :
    ∀ a b : E, e (star (e.symm a)) * a + e (star (e.symm b)) * b = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hab' : star (e.symm a) * e.symm a + star (e.symm b) * e.symm b = 0 := by
    apply e.injective
    simpa using hab
  obtain ⟨ha, hb⟩ := hpos (e.symm a) (e.symm b) hab'
  exact ⟨e.symm.injective (by simpa using ha), e.symm.injective (by simpa using hb)⟩

/-- **Classification of finite-dimensional real division $\star$-algebras with two-term positive
involution**: every finite-dimensional associative division algebra $D$ over $\mathbb{R}$ equipped
with an $\mathbb{R}$-linear ring involution $\star$ satisfying
$a^* a + b^* b = 0 \implies a = b = 0$ is $\star$-isomorphic as an $\mathbb{R}$-$\star$-algebra
to $\mathbb{R}$, $\mathbb{C}$, or $\mathbb{H}[\mathbb{R}]$ with their standard involutions. -/
theorem exists_starAlgEquiv_real_complex_or_quaternion (D : Type*) [DivisionRing D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] [StarRing D] [StarModule ℝ D]
    (hpos : ∀ a b : D, star a * a + star b * b = 0 → a = 0 ∧ b = 0) :
    Nonempty (D ≃⋆ₐ[ℝ] ℝ) ∨ Nonempty (D ≃⋆ₐ[ℝ] ℂ) ∨ Nonempty (D ≃⋆ₐ[ℝ] ℍ[ℝ]) := by
  rcases TauCeti.nonempty_algEquiv_real_or_complex_or_quaternion D with hR | hC | hH
  · obtain ⟨e⟩ := hR
    refine Or.inl ⟨{ e with
      map_smul' := fun r x ↦ map_smul e r x
      map_star' := fun x ↦ ?_ }⟩
    have hsm : ∀ (r a : ℝ), e (star (e.symm (r • a))) = r • e (star (e.symm a)) := fun r a ↦ by
      rw [map_smul, star_smul, star_trivial, map_smul]
    have h := real_involution_eq_id (fun r ↦ e (star (e.symm r))) (by simp) hsm (e x)
    simpa [star_trivial] using h
  · obtain ⟨e⟩ := hC
    refine Or.inr (Or.inl ⟨{ e with
      map_smul' := fun r x ↦ map_smul e r x
      map_star' := fun x ↦ ?_ }⟩)
    have hsm : ∀ (r : ℝ) (z : ℂ), e (star (e.symm (r • z))) = r • e (star (e.symm z)) :=
      fun r z ↦ by rw [map_smul, star_smul, star_trivial, map_smul]
    have h := complex_involution_eq_conj_of_two_sum_eq_zero (fun z ↦ e (star (e.symm z)))
      (by simp) (fun a b ↦ by simp [star_mul]) (fun a b ↦ by simp [star_add])
      hsm (transport_two_sum_eq_zero e hpos) (e x)
    simpa using h
  · obtain ⟨e⟩ := hH
    refine Or.inr (Or.inr ⟨{ e with
      map_smul' := fun r x ↦ map_smul e r x
      map_star' := fun x ↦ ?_ }⟩)
    have hsm : ∀ (r : ℝ) (q : ℍ[ℝ]), e (star (e.symm (r • q))) = r • e (star (e.symm q)) :=
      fun r q ↦ by rw [map_smul, star_smul, star_trivial, map_smul]
    have h := quaternion_involution_eq_star_of_two_sum_eq_zero (fun q ↦ e (star (e.symm q)))
      (fun q ↦ by simp) (by simp) (fun a b ↦ by simp [star_mul]) (fun a b ↦ by simp [star_add])
      hsm (transport_two_sum_eq_zero e hpos) (e x)
    simpa using h

end InvolutionRigidity

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: $\mathbb{R}$ with its trivial involution satisfies two-term positivity. -/
theorem real_two_sum_eq_zero (a b : ℝ) (h : star a * a + star b * b = 0) : a = 0 ∧ b = 0 := by
  simp only [star_trivial] at h
  exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- Positive witness: $\mathbb{C}$ with complex conjugation satisfies two-term positivity. -/
theorem complex_two_sum_eq_zero (a b : ℂ) (h : star a * a + star b * b = 0) : a = 0 ∧ b = 0 := by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.zero_re] at hre
  have h0 : 0 ≤ a.re ^ 2 ∧ 0 ≤ a.im ^ 2 ∧ 0 ≤ b.re ^ 2 ∧ 0 ≤ b.im ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp only [Complex.zero_re, Complex.zero_im] <;> nlinarith

/-- Positive witness: $\mathbb{H}[\mathbb{R}]$ with quaternion conjugation satisfies two-term
positivity. -/
theorem quaternion_two_sum_eq_zero (a b : ℍ[ℝ]) (h : star a * a + star b * b = 0) :
    a = 0 ∧ b = 0 := by
  have hre := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
    QuaternionAlgebra.re_zero, neg_mul, sub_neg_eq_add] at hre
  have hsum : (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) +
      (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2) = 0 := by linarith
  have ha : a = 0 := by
    ext <;> simp <;>
      nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK,
        sq_nonneg b.re, sq_nonneg b.imI, sq_nonneg b.imJ, sq_nonneg b.imK]
  have hb : b = 0 := by
    ext <;> simp <;>
      nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK,
        sq_nonneg b.re, sq_nonneg b.imI, sq_nonneg b.imJ, sq_nonneg b.imK]
  exact ⟨ha, hb⟩

/-- Negative witness: $\mathbb{C}$ equipped with the trivial ($\mathrm{id}$) $\mathbb{R}$-linear
involution fails two-term positivity, since $\mathrm{id}(1)\cdot 1 + \mathrm{id}(i)\cdot i = 0$.
-/
theorem exists_not_two_sum_eq_zero_complex_id :
    ∃ s : ℂ → ℂ, Function.Involutive s ∧ s 1 = 1 ∧
      (∀ a b : ℂ, s (a * b) = s b * s a) ∧ (∀ a b : ℂ, s (a + b) = s a + s b) ∧
      (∀ (r : ℝ) (z : ℂ), s (r • z) = r • s z) ∧
      ¬ (∀ a b : ℂ, s a * a + s b * b = 0 → a = 0 ∧ b = 0) := by
  refine ⟨id, fun _ ↦ rfl, rfl, fun a b ↦ mul_comm a b, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  intro hpos
  have h := hpos 1 Complex.I (by simp)
  exact one_ne_zero h.1

end Witnesses

end DivisionRing
