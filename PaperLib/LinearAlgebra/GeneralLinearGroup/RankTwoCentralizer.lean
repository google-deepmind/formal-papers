module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.IntegralRankTwo
public import Mathlib.GroupTheory.Subgroup.Centralizer

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centralizers of Finite- and Infinite-Order Elements in $\mathrm{GL}_2(\mathbb{Z})$

This module explicitly determines the centralizer $C_{\mathrm{GL}_2(\mathbb{Z})}(g)$ of every
element $g \in \mathrm{GL}_2(\mathbb{Z}) = \mathrm{GL}(\mathrm{Fin}\;2, \mathbb{Z})$:

- For torsion elements $g$ of order $2$ ($g \neq -I_2$) or order $4$,
  $C_{\mathrm{GL}_2(\mathbb{Z})}(g) = \{\pm I_2, \pm g\}$.
- For torsion elements $g$ of order $3$ or order $6$,
  $C_{\mathrm{GL}_2(\mathbb{Z})}(g) = \{\pm I_2, \pm g, \pm g^{-1}\}$.
- For infinite-order elements $g$ (both parabolic with $\mathrm{tr}(g)^2 - 4\det(g) = 0$
  and hyperbolic with $\mathrm{tr}(g)^2 - 4\det(g) > 0$), there exists an infinite-order
  element $b \in \mathrm{GL}_2(\mathbb{Z})$ such that
  $C_{\mathrm{GL}_2(\mathbb{Z})}(g) = \{\pm b^m \mid m \in \mathbb{Z}\}$.

## Main declarations

- `Matrix.GeneralLinearGroup.centralizer_eq_of_orderOf_eq_two`: centralizer of an order-$2$
  involution $g \neq -1$ is `{1, -1, g, -g}`.
- `Matrix.GeneralLinearGroup.centralizer_eq_of_orderOf_eq_four`: centralizer of an order-$4$
  element $g$ is `{1, -1, g, -g}`.
- `Matrix.GeneralLinearGroup.centralizer_eq_of_orderOf_eq_three`: centralizer of an order-$3$
  element $g$ is `{1, -1, g, -g, g⁻¹, -g⁻¹}`.
- `Matrix.GeneralLinearGroup.centralizer_eq_of_orderOf_eq_six`: centralizer of an order-$6$
  element $g$ is `{1, -1, g, -g, g⁻¹, -g⁻¹}`.
- `Matrix.GeneralLinearGroup.exists_orderOf_eq_zero_centralizer_eq`: centralizer of an
  infinite-order element $g$ has the form `{h | ∃ m : ℤ, h = b ^ m ∨ h = -(b ^ m)}` for some
  infinite-order element `b : GL (Fin 2) ℤ`.

## References

* T. Nasybullov, I. Novikov, *Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$*,
  arXiv:2408.06589 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

section Centralizers

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma of2_00 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a := rfl

private lemma of2_01 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = b := rfl

private lemma of2_10 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := rfl

private lemma of2_11 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d := rfl

private lemma gl2_eq_one_of_two_smul {h : GL (Fin 2) ℤ}
    (h00 : 2 * h 0 0 = 2) (h01 : 2 * h 0 1 = 0) (h10 : 2 * h 1 0 = 0) (h11 : 2 * h 1 1 = 2) :
    h = 1 := by apply Units.ext; apply mat2_ext <;> simp <;> omega

private lemma gl2_eq_neg_one_of_two_smul {h : GL (Fin 2) ℤ}
    (h00 : 2 * h 0 0 = -2) (h01 : 2 * h 0 1 = 0) (h10 : 2 * h 1 0 = 0) (h11 : 2 * h 1 1 = -2) :
    h = -1 := by apply Units.ext; apply mat2_ext <;> simp <;> omega

private lemma commute_fin_two_iff (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    A * B = B * A ↔ A 0 1 * B 1 0 = B 0 1 * A 1 0 ∧
      (A 0 0 - A 1 1) * B 0 1 = A 0 1 * (B 0 0 - B 1 1) ∧
      (A 0 0 - A 1 1) * B 1 0 = A 1 0 * (B 0 0 - B 1 1) := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0; have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    apply mat2_ext <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma not_scalar_of_trace_eq_zero {g : GL (Fin 2) ℤ} (htr : g 0 0 + g 1 1 = 0) :
    g 0 0 ≠ g 1 1 ∨ g 0 1 ≠ 0 ∨ g 1 0 ≠ 0 := by
  by_contra hall; push Not at hall; rcases hall with ⟨h1, h2, _⟩
  have h00 : g 0 0 = 0 := by linarith
  have hmul := congrFun (congrFun (Units.mul_inv g) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, h00, h2,
    zero_mul, add_zero] at hmul
  omega

private lemma not_scalar_of_trace_eq_neg_one {g : GL (Fin 2) ℤ} (htr : g 0 0 + g 1 1 = -1) :
    g 0 0 ≠ g 1 1 ∨ g 0 1 ≠ 0 ∨ g 1 0 ≠ 0 := by
  by_contra hall; push Not at hall; rcases hall with ⟨h1, _, _⟩
  have h2 : 2 * (g 0 0) = -1 := by linear_combination htr + h1
  omega

private lemma even_of_two_dvd_sq {x : ℤ} (h : (2 : ℤ) ∣ x ^ 2) : Even x := by
  rw [even_iff_two_dvd]; obtain ⟨k, hk⟩ := h
  have hsq : x * x = 2 * k := by linear_combination hk
  by_contra hndvd
  have hodd : x = 2 * (x / 2) + 1 := by omega
  have h1 : (2 * (x / 2) + 1) * (2 * (x / 2) + 1) = 2 * k := by rwa [← hodd]
  have h2 : 2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) - k) + 1 = 0 := by linear_combination h1
  omega

private lemma exists_primitive_linear_combo_of_commute {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hcomm : A * B = B * A) (hne : A 0 0 ≠ A 1 1 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0) :
    ∃ (d : ℕ) (u v w : ℤ),
      d = Int.gcd (Int.gcd (A 0 0 - A 1 1) (A 0 1) : ℤ) (A 1 0) ∧ 0 < d ∧
      A 0 0 - A 1 1 = (d : ℤ) * u ∧ A 0 1 = (d : ℤ) * v ∧ A 1 0 = (d : ℤ) * w ∧
      Int.gcd (Int.gcd u v : ℤ) w = 1 ∧
      ∃ x y : ℤ, 2 • B = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
        y • !![u, 2 * v; 2 * w, -u] := by
  rcases (commute_fin_two_iff A B).mp hcomm with ⟨hc1, hc2, hc3⟩
  let u₀ : ℤ := A 0 0 - A 1 1; let v₀ : ℤ := A 0 1; let w₀ : ℤ := A 1 0
  let d₁ : ℕ := Int.gcd u₀ v₀; let d : ℕ := Int.gcd (d₁ : ℤ) w₀
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd1_0 := Int.gcd_eq_zero_iff.mp (by omega : d = 0)
    have hu_v0 := Int.gcd_eq_zero_iff.mp (Nat.cast_eq_zero.mp hd1_0.1)
    rcases hne with h | h | h <;>
      [exact h (sub_eq_zero.mp hu_v0.1); exact h hu_v0.2; exact h hd1_0.2]
  obtain ⟨u, hu⟩ : (d : ℤ) ∣ u₀ :=
    dvd_trans (Int.gcd_dvd_left (d₁ : ℤ) w₀) (Int.gcd_dvd_left u₀ v₀)
  obtain ⟨v, hv⟩ : (d : ℤ) ∣ v₀ :=
    dvd_trans (Int.gcd_dvd_left (d₁ : ℤ) w₀) (Int.gcd_dvd_right u₀ v₀)
  obtain ⟨w, hw⟩ : (d : ℤ) ∣ w₀ := Int.gcd_dvd_right (d₁ : ℤ) w₀
  have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hd1_eq : (d₁ : ℤ) = (d : ℤ) * (Int.gcd u v : ℤ) := by
    have hg : Int.gcd ((d : ℤ) * u) ((d : ℤ) * v) = d * Int.gcd u v := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    have : d₁ = d * Int.gcd u v := by
      change Int.gcd u₀ v₀ = d * Int.gcd u v
      rw [hu, hv, hg]
    exact_mod_cast this
  have hgcd_uvw : Int.gcd (Int.gcd u v : ℤ) w = 1 := by
    have hmul : d * Int.gcd (Int.gcd u v : ℤ) w = d * 1 := by
      calc d * Int.gcd (Int.gcd u v : ℤ) w
          = Int.gcd ((d : ℤ) * (Int.gcd u v : ℤ)) ((d : ℤ) * w) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = Int.gcd (d₁ : ℤ) w₀ := by rw [← hd1_eq, ← hw]
        _ = d := rfl
        _ = d * 1 := (Nat.mul_one d).symm
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  dsimp [u₀, v₀, w₀] at hu hv hw
  let α : ℤ := Int.gcdA (Int.gcd u v : ℤ) w
  let β : ℤ := Int.gcdB (Int.gcd u v : ℤ) w
  let γ : ℤ := Int.gcdA u v
  let δ : ℤ := Int.gcdB u v
  have hbez : (α * γ) * u + (α * δ) * v + β * w = 1 := by
    have h1 : (Int.gcd u v : ℤ) * α + w * β = (Int.gcd (Int.gcd u v : ℤ) w : ℤ) :=
      (Int.gcd_eq_gcd_ab (Int.gcd u v : ℤ) w).symm
    have h2 : u * γ + v * δ = (Int.gcd u v : ℤ) := (Int.gcd_eq_gcd_ab u v).symm
    rw [hgcd_uvw] at h1
    linear_combination h1 + α * h2
  have hrel1 : v * B 1 0 = w * B 0 1 := by
    rw [hv, hw] at hc1
    apply mul_left_cancel₀ hd_ne; linear_combination hc1
  have hrel2 : v * (B 0 0 - B 1 1) = u * B 0 1 := by
    rw [hu, hv] at hc2
    apply mul_left_cancel₀ hd_ne; linear_combination -hc2
  have hrel3 : w * (B 0 0 - B 1 1) = u * B 1 0 := by
    rw [hu, hw] at hc3
    apply mul_left_cancel₀ hd_ne; linear_combination -hc3
  let y₀ : ℤ := (α * γ) * (B 0 0 - B 1 1) + (α * δ) * B 0 1 + β * B 1 0
  have hy_u : y₀ * u = B 0 0 - B 1 1 := by
    dsimp [y₀]; linear_combination (B 0 0 - B 1 1) * hbez - (α * δ) * hrel2 - β * hrel3
  have hy_v : y₀ * v = B 0 1 := by
    dsimp [y₀]; linear_combination B 0 1 * hbez + (α * γ) * hrel2 + β * hrel1
  have hy_w : y₀ * w = B 1 0 := by
    dsimp [y₀]; linear_combination B 1 0 * hbez + (α * γ) * hrel3 - (α * δ) * hrel1
  refine ⟨d, u, v, w, rfl, hd_pos, hu, hv, hw, hgcd_uvw, B 0 0 + B 1 1, y₀, ?_⟩
  dsimp [y₀] at hy_u hy_v hy_w ⊢
  apply mat2_ext <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  · change 2 * B 0 0 = (B 0 0 + B 1 1) * 1 + y₀ * u; linear_combination -hy_u
  · change 2 * B 0 1 = (B 0 0 + B 1 1) * 0 + y₀ * (2 * v); linear_combination -(2 : ℤ) * hy_v
  · change 2 * B 1 0 = (B 0 0 + B 1 1) * 0 + y₀ * (2 * w); linear_combination -(2 : ℤ) * hy_w
  · change 2 * B 1 1 = (B 0 0 + B 1 1) * 1 + y₀ * (-u); linear_combination hy_u

private lemma mem_centralizer_singleton_iff (g h : GL (Fin 2) ℤ) :
    h ∈ (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) ↔
      g * h = h * g := by
  simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]

private lemma entries_and_det4_of_commute_gl {g h : GL (Fin 2) ℤ} {t d_det : ℤ}
    (htr : g 0 0 + g 1 1 = t) (hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = d_det)
    (hdiscr : t ^ 2 - 4 * d_det = -4 ∨ t ^ 2 - 4 * d_det = -3)
    (hne : g 0 0 ≠ g 1 1 ∨ g 0 1 ≠ 0 ∨ g 1 0 ≠ 0) (hcomm : g * h = h * g) :
    ∃ x y : ℤ,
      2 * h 0 0 = x + y * (2 * g 0 0 - t) ∧
      2 * h 0 1 = y * (2 * g 0 1) ∧
      2 * h 1 0 = y * (2 * g 1 0) ∧
      2 * h 1 1 = x - y * (2 * g 0 0 - t) ∧
      x ^ 2 - (t ^ 2 - 4 * d_det) * y ^ 2 = 4 * h.val.det := by
  have hval : g.val * h.val = h.val * g.val := by
    rw [← Units.val_mul, ← Units.val_mul, hcomm]
  obtain ⟨d, u, v, w, _, hd_pos, hu, hv, hw, _, x, y, hxy⟩ :=
    exists_primitive_linear_combo_of_commute hval hne
  have hsq_id : (d : ℤ) ^ 2 * (u ^ 2 + 4 * v * w) = t ^ 2 - 4 * d_det := by
    linear_combination (-(g 0 0 - g 1 1 + (d : ℤ) * u)) * hu -
      (4 * g 1 0) * hv - (4 * (d : ℤ) * v) * hw +
      (g 0 0 + g 1 1 + t) * htr - 4 * hdet
  have hd_eq1 : d = 1 := by
    have hd_ge1 : (1 : ℤ) ≤ (d : ℤ) := by omega
    have hq_neg : u ^ 2 + 4 * v * w ≤ -1 := by
      have hprod_neg : (d : ℤ) ^ 2 * (u ^ 2 + 4 * v * w) < 0 := by
        rw [hsq_id]; rcases hdiscr with h | h <;> omega
      have hd2_pos : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_ne_zero (by omega)
      nlinarith only [hprod_neg, hd2_pos]
    have hd_le2 : (d : ℤ) ≤ 2 := by
      by_contra hgt
      have hd3 : (3 : ℤ) ≤ (d : ℤ) := by omega
      have hd2_ge9 : (9 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith only [hd3]
      have hprod_le : (d : ℤ) ^ 2 * (u ^ 2 + 4 * v * w) ≤ -9 := by
        nlinarith only [hd2_ge9, hq_neg]
      rw [hsq_id] at hprod_le; rcases hdiscr with h | h <;> omega
    have hd_cases : (d : ℤ) = 1 ∨ (d : ℤ) = 2 := by omega
    rcases hd_cases with hd1 | hd2
    · omega
    · exfalso
      rw [hd2] at hsq_id
      have hq_m1 : u ^ 2 + 4 * v * w = -1 := by
        rcases hdiscr with h | h <;> omega
      by_cases hu_even : (2 : ℤ) ∣ u
      · obtain ⟨k, rfl⟩ := hu_even
        have : 4 * (k ^ 2 + v * w) = -1 := by linear_combination hq_m1
        omega
      · have hodd : u = 2 * (u / 2) + 1 := by omega
        have h1 : (2 * (u / 2) + 1) ^ 2 + 4 * v * w = -1 := by rwa [← hodd]
        have h2 : 4 * ((u / 2) ^ 2 + (u / 2) + v * w) + 1 = -1 := by linear_combination h1
        omega
  subst hd_eq1
  simp only [Nat.cast_one, one_mul] at hu hv hw
  have h00 : 2 * h 0 0 = x + y * (2 * g 0 0 - t) := by
    have e := congrFun (congrFun hxy 0) 0
    simp only [Matrix.smul_apply, Matrix.add_apply, of2_00, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, Matrix.one_apply_eq, mul_one] at e
    linear_combination e - y * hu - y * htr
  have h01 : 2 * h 0 1 = y * (2 * g 0 1) := by
    have e := congrFun (congrFun hxy 0) 1
    simp only [Matrix.smul_apply, Matrix.add_apply, of2_01, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_add] at e
    linear_combination e - (2 * y) * hv
  have h10 : 2 * h 1 0 = y * (2 * g 1 0) := by
    have e := congrFun (congrFun hxy 1) 0
    simp only [Matrix.smul_apply, Matrix.add_apply, of2_10, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_add] at e
    linear_combination e - (2 * y) * hw
  have h11 : 2 * h 1 1 = x - y * (2 * g 0 0 - t) := by
    have e := congrFun (congrFun hxy 1) 1
    simp only [Matrix.smul_apply, Matrix.add_apply, of2_11, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, Matrix.one_apply_eq, mul_one] at e
    linear_combination e + y * hu + y * htr
  have hdiag4 : 4 * (h 0 0 * h 1 1) = x ^ 2 - y ^ 2 * (2 * g 0 0 - t) ^ 2 := by
    linear_combination (2 * h 0 0) * h11 + (x - y * (2 * g 0 0 - t)) * h00
  have hoff4 : 4 * (h 0 1 * h 1 0) = 4 * y ^ 2 * (g 0 1 * g 1 0) := by
    linear_combination (2 * h 0 1) * h10 + (y * (2 * g 1 0)) * h01
  have hdiscr_id : (2 * g 0 0 - t) ^ 2 + 4 * (g 0 1 * g 1 0) = t ^ 2 - 4 * d_det := by
    linear_combination -4 * hdet + 4 * g 0 0 * htr
  have hdet4 : x ^ 2 - (t ^ 2 - 4 * d_det) * y ^ 2 = 4 * h.val.det := by
    have hd : h 0 0 * h 1 1 - h 0 1 * h 1 0 = h.val.det := (Matrix.det_fin_two h.val).symm
    linear_combination -hdiag4 + hoff4 + y ^ 2 * hdiscr_id + 4 * hd
  exact ⟨x, y, h00, h01, h10, h11, hdet4⟩

/-- Centralizer of an element `g : GL (Fin 2) ℤ` of order `2` with `g ≠ -1` equals
`{1, -1, g, -g}`. -/
theorem centralizer_eq_of_orderOf_eq_two {g : GL (Fin 2) ℤ} (hg2 : orderOf g = 2)
    (hg_neg : g ≠ -1) :
    (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) = {1, -1, g, -g} := by
  have hdt : g.val.det = -1 ∧ g.val.trace = 0 :=
    ((orderOf_eq_two_iff g).mp hg2).resolve_left hg_neg
  have htr : g 0 0 + g 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hdt.2
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = -1 := by simpa [Matrix.det_fin_two] using hdt.1
  have hne := not_scalar_of_trace_eq_zero htr
  ext h; rw [mem_centralizer_singleton_iff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hcomm
    have hval : g.val * h.val = h.val * g.val := by rw [← Units.val_mul, ← Units.val_mul, hcomm]
    obtain ⟨d, u, v, w, _, hd_pos, hu, hv, hw, _, x, y₀, hxy⟩ :=
      exists_primitive_linear_combo_of_commute hval hne
    have e00 := congrFun (congrFun hxy 0) 0; have e01 := congrFun (congrFun hxy 0) 1
    have e10 := congrFun (congrFun hxy 1) 0; have e11 := congrFun (congrFun hxy 1) 1
    simp only [Matrix.smul_apply, Matrix.add_apply, of2_00, of2_01, of2_10, of2_11,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
      zero_add] at e00 e01 e10 e11
    have hsq_id : (d : ℤ) ^ 2 * (u ^ 2 + 4 * v * w) = 4 := by
      linear_combination (-(g 0 0 - g 1 1 + (d : ℤ) * u)) * hu -
        (4 * g 1 0) * hv - (4 * (d : ℤ) * v) * hw + (g 0 0 + g 1 1) * htr - 4 * hdet
    have hd_cases : d = 1 ∨ d = 2 := by
      have hd_ge1 : (1 : ℤ) ≤ (d : ℤ) := by omega
      have hd2_pos : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_ne_zero (by omega)
      have hq_ge1 : (1 : ℤ) ≤ u ^ 2 + 4 * v * w := by
        have : 0 < (d : ℤ) ^ 2 * (u ^ 2 + 4 * v * w) := by omega
        nlinarith only [this, hd2_pos]
      have hd_le2 : (d : ℤ) ≤ 2 := by
        by_contra hgt; have hd3 : (3 : ℤ) ≤ (d : ℤ) := by omega
        have hd2_ge9 : (9 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith only [hd3]
        nlinarith only [hd2_ge9, hq_ge1, hsq_id]
      omega
    obtain ⟨y, h00, h01, h10, h11⟩ : ∃ y : ℤ,
        2 * h 0 0 = x + y * g 0 0 ∧ 2 * h 0 1 = y * g 0 1 ∧
        2 * h 1 0 = y * g 1 0 ∧ 2 * h 1 1 = x - y * g 0 0 := by
      rcases hd_cases with rfl | rfl
      · simp only [Nat.cast_one, one_mul] at hu hv hw
        exact ⟨2 * y₀, by linear_combination e00 - y₀ * hu - y₀ * htr,
          by linear_combination e01 - (2 * y₀) * hv, by linear_combination e10 - (2 * y₀) * hw,
          by linear_combination e11 + y₀ * hu + y₀ * htr⟩
      · simp only [Nat.cast_ofNat] at hu hv hw
        refine ⟨y₀, ?_, by linear_combination e01 - y₀ * hv,
          by linear_combination e10 - y₀ * hw, ?_⟩ <;>
          apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        · linear_combination 2 * e00 - y₀ * hu - y₀ * htr
        · linear_combination 2 * e11 + y₀ * hu + y₀ * htr
    have hdet4 : x ^ 2 - y ^ 2 = 4 * h.val.det := by
      have hd : h 0 0 * h 1 1 - h 0 1 * h 1 0 = h.val.det := (Matrix.det_fin_two h.val).symm
      have hg_sq : g 0 0 ^ 2 + g 0 1 * g 1 0 = 1 := by linear_combination -hdet + g 0 0 * htr
      linear_combination -(2 * h 0 0) * h11 - (x - y * g 0 0) * h00 +
        (2 * h 0 1) * h10 + (y * g 1 0) * h01 + y ^ 2 * hg_sq + 4 * hd
    rcases det_val_eq_one_or_neg_one h with hd1 | hdm1
    · rw [hd1] at hdet4
      obtain ⟨a, ha⟩ := even_iff_two_dvd.mp
        (even_of_two_dvd_sq (x := x - y) ⟨2 - y * (x - y), by linear_combination hdet4⟩)
      have hab : a * (a + y) = 1 := by
        apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
        linear_combination hdet4 - (x - y + 2 * a) * ha - (2 * y) * ha
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with ⟨ha1, hay1⟩ | ⟨ham1, haym1⟩
      · have hy0 : y = 0 := by omega
        have hx2 : x = 2 := by omega
        subst hy0 hx2; simp only [zero_mul, add_zero] at h00 h01 h10 h11
        exact Or.inl (gl2_eq_one_of_two_smul h00 h01 h10 h11)
      · have hy0 : y = 0 := by omega
        have hxm2 : x = -2 := by omega
        subst hy0 hxm2; simp only [zero_mul, add_zero] at h00 h01 h10 h11
        exact Or.inr (Or.inl (gl2_eq_neg_one_of_two_smul h00 h01 h10 h11))
    · rw [hdm1] at hdet4
      obtain ⟨a, ha⟩ := even_iff_two_dvd.mp
        (even_of_two_dvd_sq (x := y - x) ⟨2 - x * (y - x), by linear_combination -hdet4⟩)
      have hab : a * (a + x) = 1 := by
        apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
        linear_combination -hdet4 - (y - x + 2 * a) * ha - (2 * x) * ha
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with ⟨ha1, hax1⟩ | ⟨ham1, haxm1⟩
      · have hx0 : x = 0 := by omega
        have hy2 : y = 2 := by omega
        subst hx0 hy2; simp only [zero_add, zero_sub] at h00 h01 h10 h11
        right; right; left; apply Units.ext; apply mat2_ext <;> omega
      · have hx0 : x = 0 := by omega
        have hym2 : y = -2 := by omega
        subst hx0 hym2; simp only [zero_add, zero_sub] at h00 h01 h10 h11
        right; right; right; apply Units.ext; apply mat2_ext <;>
          simp only [Units.val_neg, Matrix.neg_apply] <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;> simp [mul_neg, neg_mul]

/-- Centralizer of an element `g : GL (Fin 2) ℤ` of order `4` equals `{1, -1, g, -g}`. -/
theorem centralizer_eq_of_orderOf_eq_four {g : GL (Fin 2) ℤ} (hg4 : orderOf g = 4) :
    (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) = {1, -1, g, -g} := by
  have hdt : g.val.det = 1 ∧ g.val.trace = 0 := (orderOf_eq_four_iff g).mp hg4
  have htr : g 0 0 + g 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hdt.2
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdt.1
  have hne := not_scalar_of_trace_eq_zero htr
  ext h; rw [mem_centralizer_singleton_iff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hcomm
    obtain ⟨x, y, h00, h01, h10, h11, hdet4⟩ :=
      entries_and_det4_of_commute_gl htr hdet (Or.inl (by norm_num)) hne hcomm
    simp only [sub_zero, mul_one] at h00 h11 hdet4
    rcases det_val_eq_one_or_neg_one h with hd1 | hdm1
    · rw [hd1] at hdet4
      obtain ⟨x₀, rfl⟩ :=
        even_iff_two_dvd.mp (even_of_two_dvd_sq (x := x) ⟨2 - 2 * y ^ 2, by linarith⟩)
      have hsq : x₀ ^ 2 + y ^ 2 = 1 := by linarith
      have hx_le : x₀ ∈ ({-1, 0, 1} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have h1 : x₀ ≤ 1 := by nlinarith [sq_nonneg (x₀ - 1), sq_nonneg y]
        have h2 : -1 ≤ x₀ := by nlinarith [sq_nonneg (x₀ + 1), sq_nonneg y]
        omega
      rcases hx_le with rfl | rfl | rfl
      · have hy0 : y = 0 := by nlinarith
        subst hy0; simp only [zero_mul, add_zero, sub_zero] at h00 h01 h10 h11
        exact Or.inr (Or.inl (gl2_eq_neg_one_of_two_smul h00 h01 h10 h11))
      · rcases sq_eq_one_iff.mp (by linarith : y ^ 2 = 1) with rfl | rfl
        · right; right; left; apply Units.ext; apply mat2_ext <;> omega
        · right; right; right; apply Units.ext; apply mat2_ext <;>
            simp only [Units.val_neg, Matrix.neg_apply] <;> omega
      · have hy0 : y = 0 := by nlinarith
        subst hy0; simp only [zero_mul, add_zero, sub_zero] at h00 h01 h10 h11
        exact Or.inl (gl2_eq_one_of_two_smul h00 h01 h10 h11)
    · exfalso; rw [hdm1] at hdet4; nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro (rfl | rfl | rfl | rfl) <;> simp [mul_neg, neg_mul]

/-- Centralizer of an element `g : GL (Fin 2) ℤ` of order `3` equals
`{1, -1, g, -g, g⁻¹, -g⁻¹}`. -/
theorem centralizer_eq_of_orderOf_eq_three {g : GL (Fin 2) ℤ} (hg3 : orderOf g = 3) :
    (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) =
      {1, -1, g, -g, g⁻¹, -g⁻¹} := by
  have hdt : g.val.det = 1 ∧ g.val.trace = -1 := (orderOf_eq_three_iff g).mp hg3
  have htr : g 0 0 + g 1 1 = -1 := by simpa [Matrix.trace_fin_two] using hdt.2
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdt.1
  have hinv_val : g⁻¹.val = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := val_inv_of_det_eq_one hdt.1
  have hne := not_scalar_of_trace_eq_neg_one htr
  ext h; rw [mem_centralizer_singleton_iff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hcomm
    obtain ⟨x, y, h00, h01, h10, h11, hdet4⟩ :=
      entries_and_det4_of_commute_gl htr hdet (Or.inr (by norm_num)) hne hcomm
    simp only [sub_neg_eq_add, mul_one] at h00 h01 h10 h11 hdet4
    rcases det_val_eq_one_or_neg_one h with hd1 | hdm1
    · rw [hd1] at hdet4
      have hy_le : y ∈ ({-1, 0, 1} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have h1 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
        have h2 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
        omega
      rcases hy_le with rfl | rfl | rfl
      · rcases sq_eq_one_iff.mp (by linarith : x ^ 2 = 1) with rfl | rfl
        · right; right; right; left; apply Units.ext; apply mat2_ext <;>
            simp only [Units.val_neg, Matrix.neg_apply] <;> linarith [h00, h01, h10, h11, htr]
        · right; right; right; right; left; apply Units.ext
          rw [hinv_val]; apply mat2_ext <;>
            simp only [of2_00, of2_01, of2_10, of2_11] <;> linarith [h00, h01, h10, h11, htr]
      · have hfac : (x - 2) * (x + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hx2 | hxm2
        · have hx2' : x = 2 := by omega
          subst hx2'; simp only [zero_mul, add_zero, sub_zero] at h00 h01 h10 h11
          exact Or.inl (gl2_eq_one_of_two_smul h00 h01 h10 h11)
        · have hxm2' : x = -2 := by omega
          subst hxm2'; simp only [zero_mul, add_zero, sub_zero] at h00 h01 h10 h11
          exact Or.inr (Or.inl (gl2_eq_neg_one_of_two_smul h00 h01 h10 h11))
      · rcases sq_eq_one_iff.mp (by linarith : x ^ 2 = 1) with rfl | rfl
        · right; right; right; right; right; apply Units.ext
          rw [Units.val_neg, hinv_val]; apply mat2_ext <;>
            simp only [Matrix.neg_apply, of2_00, of2_01, of2_10, of2_11] <;>
            linarith [h00, h01, h10, h11, htr]
        · right; right; left; apply Units.ext; apply mat2_ext <;> linarith [h00, h01, h10, h11, htr]
    · exfalso; rw [hdm1] at hdet4; nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [mul_neg, neg_mul, mul_inv_cancel, inv_mul_cancel]

/-- Centralizer of an element `g : GL (Fin 2) ℤ` of order `6` equals
`{1, -1, g, -g, g⁻¹, -g⁻¹}`. -/
theorem centralizer_eq_of_orderOf_eq_six {g : GL (Fin 2) ℤ} (hg6 : orderOf g = 6) :
    (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) =
      {1, -1, g, -g, g⁻¹, -g⁻¹} := by
  have hdt : g.val.det = 1 ∧ g.val.trace = 1 := (orderOf_eq_six_iff g).mp hg6
  have hneg3 : orderOf (-g) = 3 := (orderOf_eq_three_iff (-g)).mpr
    ⟨by simp [Matrix.det_fin_two] at hdt ⊢; linarith [hdt.1],
     by simp [Matrix.trace_fin_two] at hdt ⊢; omega⟩
  have hcent_neg : Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) =
      Subgroup.centralizer ({-g} : Set (GL (Fin 2) ℤ)) := by
    ext h; simp [Subgroup.mem_centralizer_iff, mul_neg, neg_mul]
  rw [hcent_neg, centralizer_eq_of_orderOf_eq_three hneg3]
  ext h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inv_neg, neg_neg]; tauto

private def matDiscr (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := M.trace ^ 2 - 4 * M.det

private lemma orderOf_eq_zero_iff_infinite {g : GL (Fin 2) ℤ} :
    orderOf g = 0 ↔ ∀ n : ℕ, 0 < n → g ^ n ≠ 1 := orderOf_eq_zero_iff'

private lemma parabolic_centralizer_generator {g : GL (Fin 2) ℤ} (hg0 : orderOf g = 0)
    (hdiscr : matDiscr g.val = 0) :
    ∃ b : GL (Fin 2) ℤ, orderOf b = 0 ∧
      (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) =
        {h | ∃ m : ℤ, h = b ^ m ∨ h = -(b ^ m)} := by
  have hdet1 : g.val.det = 1 := by
    rcases det_val_eq_one_or_neg_one g with h | h
    · exact h
    · exfalso; dsimp [matDiscr] at hdiscr; rw [h] at hdiscr; nlinarith [sq_nonneg g.val.trace]
  have htr_sq : g.val.trace ^ 2 = 4 := by
    dsimp [matDiscr] at hdiscr; rw [hdet1] at hdiscr; linarith
  have htr_cases : g.val.trace = 2 ∨ g.val.trace = -2 := by
    rcases mul_eq_zero.mp (by linarith : (g.val.trace - 2) * (g.val.trace + 2) = 0) with h | h <;>
      [left; right] <;> omega
  suffices hpos : ∀ g₀ : GL (Fin 2) ℤ, orderOf g₀ = 0 → g₀.val.det = 1 → g₀.val.trace = 2 →
      ∃ b : GL (Fin 2) ℤ, orderOf b = 0 ∧
        (Subgroup.centralizer ({g₀} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) =
          {h | ∃ m : ℤ, h = b ^ m ∨ h = -(b ^ m)} by
    rcases htr_cases with htr2 | htrm2
    · exact hpos g hg0 hdet1 htr2
    · have hneg_ord : orderOf (-g) = 0 := by
        rw [orderOf_eq_zero_iff_infinite] at hg0 ⊢; intro n hn hpow
        apply hg0 (2 * n) (by omega)
        calc g ^ (2 * n) = ((-g) ^ 2) ^ n := by rw [pow_mul, neg_sq]
          _ = ((-g) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
          _ = 1 := by rw [hpow, one_pow]
      have hneg_det : (-g).val.det = 1 := by simp [Matrix.det_fin_two] at hdet1 ⊢; linarith
      have hneg_tr : (-g).val.trace = 2 := by simp [Matrix.trace_fin_two] at htrm2 ⊢; omega
      have hcent_neg : Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) =
          Subgroup.centralizer ({-g} : Set (GL (Fin 2) ℤ)) := by
        ext h; simp [Subgroup.mem_centralizer_iff, mul_neg, neg_mul]
      rw [hcent_neg]; exact hpos (-g) hneg_ord hneg_det hneg_tr
  intro g₀ hg₀0 hdet₀ htr₀
  have hne1 : g₀ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hg₀0; omega
  have htr_e : g₀ 0 0 + g₀ 1 1 = 2 := by simpa [Matrix.trace_fin_two] using htr₀
  have hdet_e : g₀ 0 0 * g₀ 1 1 - g₀ 0 1 * g₀ 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet₀
  have hne : g₀ 0 0 ≠ g₀ 1 1 ∨ g₀ 0 1 ≠ 0 ∨ g₀ 1 0 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    apply hne1; apply Units.ext; apply mat2_ext <;>
      simp only [Units.val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> linarith
  let a₀ : ℤ := g₀ 0 0 - 1
  let b₀ : ℤ := g₀ 0 1
  let c₀ : ℤ := g₀ 1 0
  have ha_bc : a₀ ^ 2 + b₀ * c₀ = 0 := by
    dsimp [a₀, b₀, c₀]; linear_combination -hdet_e + (g₀ 0 0) * htr_e
  let d₁ : ℕ := Int.gcd a₀ b₀
  let d : ℕ := Int.gcd (d₁ : ℤ) c₀
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    have h1 := Int.gcd_eq_zero_iff.mp hd0'
    have h2 := Int.gcd_eq_zero_iff.mp (Nat.cast_eq_zero.mp h1.1)
    apply hne1; apply Units.ext; apply mat2_ext <;>
      simp only [Units.val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), a₀, b₀, c₀] at h1 h2 ⊢ <;> linarith
  have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  obtain ⟨u, hu⟩ : (d : ℤ) ∣ a₀ :=
    dvd_trans (Int.gcd_dvd_left (d₁ : ℤ) c₀) (Int.gcd_dvd_left a₀ b₀)
  obtain ⟨v, hv⟩ : (d : ℤ) ∣ b₀ :=
    dvd_trans (Int.gcd_dvd_left (d₁ : ℤ) c₀) (Int.gcd_dvd_right a₀ b₀)
  obtain ⟨w, hw⟩ : (d : ℤ) ∣ c₀ := Int.gcd_dvd_right (d₁ : ℤ) c₀
  have hu_vw : u ^ 2 + v * w = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hd_ne hd_ne)
    linear_combination ha_bc - (a₀ + (d : ℤ) * u) * hu - b₀ * hw - (d : ℤ) * w * hv
  let N₀ : Matrix (Fin 2) (Fin 2) ℤ := !![u, v; w, -u]
  have hN₀_sq : N₀ ^ 2 = 0 := by
    dsimp [N₀]
    apply mat2_ext <;>
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, of2_00, of2_01, of2_10, of2_11,
        Matrix.zero_apply]
    · linear_combination hu_vw
    · ring
    · ring
    · linear_combination hu_vw
  let b : GL (Fin 2) ℤ := mkOfDetEqOne (1 + N₀) (by
    simp only [N₀, Matrix.det_fin_two, Matrix.add_apply, of2_00, of2_01, of2_10, of2_11,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; linear_combination -hu_vw)
  have hb_sub : b.val - 1 = N₀ := add_sub_cancel_left 1 N₀
  have hb_sq : (b.val - 1) ^ 2 = 0 := by rw [hb_sub]; exact hN₀_sq
  have hb_ne1 : b ≠ 1 := by
    intro hb1
    have hN₀_0 : N₀ = 0 := by rw [← hb_sub, hb1, Units.val_one, sub_self]
    have hu0 : u = 0 := congrFun (congrFun hN₀_0 0) 0
    have hv0 : v = 0 := congrFun (congrFun hN₀_0 0) 1
    have hw0 : w = 0 := congrFun (congrFun hN₀_0 1) 0
    apply hne1; apply Units.ext; apply mat2_ext <;>
      simp only [Units.val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        a₀, b₀, c₀, hu0, hv0, hw0] at hu hv hw ⊢ <;> linarith
  have hb_ord : orderOf b = 0 := by
    rw [orderOf_eq_zero_iff_infinite]
    intro n hn hpow
    have hval : (b ^ n).val = 1 := by rw [hpow, Units.val_one]
    rw [pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero hb_sq n] at hval
    have h00 := congrFun (congrFun hval 0) 0
    have h01 := congrFun (congrFun hval 0) 1
    have h10 := congrFun (congrFun hval 1) 0
    have h11 := congrFun (congrFun hval 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul] at h00 h01 h10 h11
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    apply hb_ne1; apply Units.ext; apply mat2_ext <;>
      (simp only [Units.val_one]
       exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hn_ne))
  have hg₀_eq : g₀ = b ^ (d : ℤ) := by
    apply Units.ext
    rw [zpow_eq_one_add_zsmul_of_sub_one_sq_eq_zero hb_sq (d : ℤ), hb_sub]
    apply mat2_ext <;>
      simp only [N₀, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01, of2_10, of2_11,
        smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), a₀, b₀, c₀] at hu hv hw ⊢ <;> linarith
  have hd1_eq : (d₁ : ℤ) = (d : ℤ) * (Int.gcd u v : ℤ) := by
    have hg : Int.gcd ((d : ℤ) * u) ((d : ℤ) * v) = d * Int.gcd u v := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    have : d₁ = d * Int.gcd u v := by
      change Int.gcd a₀ b₀ = d * Int.gcd u v
      rw [hu, hv, hg]
    exact_mod_cast this
  have hgcd_uvw : Int.gcd (Int.gcd u v : ℤ) w = 1 := by
    have hmul : d * Int.gcd (Int.gcd u v : ℤ) w = d * 1 := by
      calc d * Int.gcd (Int.gcd u v : ℤ) w
          = Int.gcd ((d : ℤ) * (Int.gcd u v : ℤ)) ((d : ℤ) * w) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = Int.gcd (d₁ : ℤ) c₀ := by rw [← hd1_eq, ← hw]
        _ = d := rfl
        _ = d * 1 := (Nat.mul_one d).symm
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  refine ⟨b, hb_ord, ?_⟩
  ext h
  simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
    Set.mem_ofPred_eq]
  constructor
  · intro hcomm
    have hval : g₀.val * h.val = h.val * g₀.val := by
      rw [← Units.val_mul, ← Units.val_mul, hcomm]
    obtain ⟨d', u', v', w', hd'_def, hd'_pos, hu', hv', hw', _, x, y, hxy⟩ :=
      exists_primitive_linear_combo_of_commute hval hne
    dsimp [a₀, b₀, c₀] at hu hv hw
    have hd_dvd_d' : (d : ℤ) ∣ (d' : ℤ) := by
      have h2a : (d : ℤ) ∣ g₀ 0 0 - g₀ 1 1 := ⟨2 * u, by linear_combination 2 * hu - htr_e⟩
      have hb' : (d : ℤ) ∣ g₀ 0 1 := ⟨v, hv⟩
      have hc' : (d : ℤ) ∣ g₀ 1 0 := ⟨w, hw⟩
      have h1 : (d : ℤ) ∣ (Int.gcd (g₀ 0 0 - g₀ 1 1) (g₀ 0 1) : ℤ) :=
        Int.ofNat_dvd_right.mpr (Int.dvd_gcd h2a hb')
      rw [hd'_def]
      exact Int.ofNat_dvd_right.mpr (Int.dvd_gcd h1 hc')
    obtain ⟨gp, hgp⟩ := hd_dvd_d'
    have hgp_pos : 0 < gp := by
      have hd'_pos' : (0 : ℤ) < (d' : ℤ) := by omega
      have hd_pos' : (0 : ℤ) < (d : ℤ) := by omega
      nlinarith only [hgp, hd'_pos', hd_pos']
    have hgp_2u : gp ∣ 2 * u := by
      refine ⟨u', mul_left_cancel₀ hd_ne ?_⟩
      linear_combination -(2 * hu) + htr_e + hu' + u' * hgp
    have hgp_v : gp ∣ v := by
      refine ⟨v', mul_left_cancel₀ hd_ne ?_⟩
      linear_combination -hv + hv' + v' * hgp
    have hgp_w : gp ∣ w := by
      refine ⟨w', mul_left_cancel₀ hd_ne ?_⟩
      linear_combination -hw + hw' + w' * hgp
    have hgp_not_even : ¬ ((2 : ℤ) ∣ gp) := by
      intro h2gp
      have h2v : (2 : ℤ) ∣ v := dvd_trans h2gp hgp_v
      have h2w : (2 : ℤ) ∣ w := dvd_trans h2gp hgp_w
      obtain ⟨kv, hkv⟩ := h2v
      obtain ⟨kw, hkw⟩ := h2w
      have h2u : (2 : ℤ) ∣ u := by
        apply even_iff_two_dvd.mp
        apply even_of_two_dvd_sq
        exact ⟨-2 * kv * kw, by linear_combination hu_vw - v * hkw - 2 * kw * hkv⟩
      have h2_uv : (2 : ℤ) ∣ (Int.gcd u v : ℤ) :=
        Int.ofNat_dvd_right.mpr (Int.dvd_gcd h2u ⟨kv, hkv⟩)
      have h2_1 : (2 : ℤ) ∣ (Int.gcd (Int.gcd u v : ℤ) w : ℤ) :=
        Int.ofNat_dvd_right.mpr (Int.dvd_gcd h2_uv ⟨kw, hkw⟩)
      rw [hgcd_uvw] at h2_1
      omega
    have hgp_u : gp ∣ u := by
      have hodd : gp = 2 * (gp / 2) + 1 := by omega
      obtain ⟨ku, hku⟩ := hgp_2u
      exact ⟨u - (gp / 2) * ku, by linear_combination -u * hodd - (gp / 2) * hku⟩
    have hgp_abs : (gp.natAbs : ℤ) = gp := Int.natAbs_of_nonneg (by omega)
    have hgp_uv : gp ∣ (Int.gcd u v : ℤ) := Int.ofNat_dvd_right.mpr
      (Int.dvd_gcd (hgp_abs ▸ hgp_u) (hgp_abs ▸ hgp_v))
    have hgp_1 : gp ∣ (Int.gcd (Int.gcd u v : ℤ) w : ℤ) := Int.ofNat_dvd_right.mpr
      (Int.dvd_gcd (hgp_abs ▸ hgp_uv) (hgp_abs ▸ hgp_w))
    rw [hgcd_uvw] at hgp_1
    have hgp_eq1 : gp = 1 := Int.eq_one_of_dvd_one (by omega) hgp_1
    have hd'_eq : (d' : ℤ) = (d : ℤ) := by rw [hgp, hgp_eq1, mul_one]
    have hu'_eq : u' = 2 * u := by
      apply mul_left_cancel₀ hd_ne
      linear_combination 2 * hu - htr_e - hu' - u' * hd'_eq
    have hv'_eq : v' = v := by
      apply mul_left_cancel₀ hd_ne
      linear_combination hv - hv' - v' * hd'_eq
    have hw'_eq : w' = w := by
      apply mul_left_cancel₀ hd_ne
      linear_combination hw - hw' - w' * hd'_eq
    rw [hu'_eq, hv'_eq, hw'_eq] at hxy
    have e00 := congrFun (congrFun hxy 0) 0; have e01 := congrFun (congrFun hxy 0) 1
    have e10 := congrFun (congrFun hxy 1) 0; have e11 := congrFun (congrFun hxy 1) 1
    simp only [Matrix.smul_apply, Matrix.add_apply, of2_00, of2_01, of2_10, of2_11,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
      zero_add] at e00 e01 e10 e11
    have h00 : 2 * h 0 0 = x + y * (2 * u) := e00
    have h01 : 2 * h 0 1 = y * (2 * v) := e01
    have h10 : 2 * h 1 0 = y * (2 * w) := e10
    have h11 : 2 * h 1 1 = x - y * (2 * u) := by linear_combination e11
    have hdiag4 : 4 * (h 0 0 * h 1 1) = x ^ 2 - 4 * y ^ 2 * u ^ 2 := by
      linear_combination (2 * h 0 0) * h11 + (x - y * (2 * u)) * h00
    have hoff4 : 4 * (h 0 1 * h 1 0) = 4 * y ^ 2 * (v * w) := by
      linear_combination (2 * h 0 1) * h10 + (y * (2 * w)) * h01
    have hdet4 : x ^ 2 = 4 * h.val.det := by
      have hd : h 0 0 * h 1 1 - h 0 1 * h 1 0 = h.val.det := (Matrix.det_fin_two h.val).symm
      linear_combination -hdiag4 + hoff4 + (4 * y ^ 2) * hu_vw + 4 * hd
    have hdet_h := det_val_eq_one_or_neg_one h
    rcases hdet_h with hd1 | hdm1
    · rw [hd1] at hdet4
      have hx_cases : x = 2 ∨ x = -2 := by
        have hfac : (x - 2) * (x + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hx2 | hxm2 <;> [left; right] <;> omega
      rcases hx_cases with rfl | rfl
      · refine ⟨y, Or.inl ?_⟩; apply Units.ext
        rw [zpow_eq_one_add_zsmul_of_sub_one_sq_eq_zero hb_sq y, hb_sub]
        apply mat2_ext <;>
          simp only [N₀, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01, of2_10, of2_11,
            smul_eq_mul, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;>
          apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        · linear_combination h00
        · linear_combination h01
        · linear_combination h10
        · linear_combination h11
      · refine ⟨-y, Or.inr ?_⟩; apply Units.ext
        rw [Units.val_neg, zpow_eq_one_add_zsmul_of_sub_one_sq_eq_zero hb_sq (-y), hb_sub]
        apply mat2_ext <;>
          simp only [N₀, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01,
            of2_10, of2_11, smul_eq_mul, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;>
          apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        · linear_combination h00
        · linear_combination h01
        · linear_combination h10
        · linear_combination h11
    · exfalso; rw [hdm1] at hdet4; nlinarith only [hdet4, sq_nonneg x]
  · rintro ⟨m, rfl | rfl⟩
    · rw [hg₀_eq]; exact (Commute.zpow_zpow_self b (d : ℤ) m).eq
    · rw [hg₀_eq, mul_neg, neg_mul, (Commute.zpow_zpow_self b (d : ℤ) m).eq]

private def hypMat (u v w : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![u, 2 * v; 2 * w, -u]

private lemma hypMat_mul_combo (u v w x₁ y₁ x₂ y₂ : ℤ) :
    (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₁ • hypMat u v w) *
      (x₂ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₂ • hypMat u v w) =
    (x₁ * x₂ + (u ^ 2 + 4 * v * w) * y₁ * y₂) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      (x₁ * y₂ + x₂ * y₁) • hypMat u v w := by
  apply mat2_ext <;>
    simp only [hypMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      of2_00, of2_01, of2_10, of2_11, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring

private lemma hyperbolic_peel_step {u v w : ℤ}
    {b h₁ : GL (Fin 2) ℤ} {xb x₁ y₁ : ℤ} {k₀ : ℕ}
    (hk₀_pos : 0 < k₀) (hxb_pos : 0 < xb) (hx₁_pos : 0 < x₁) (hy₁_pos : 0 < y₁)
    (hk_lt : (k₀ : ℤ) < y₁)
    (hb_det4 : xb ^ 2 - (u ^ 2 + 4 * v * w) * (k₀ : ℤ) ^ 2 = 4 * b.val.det)
    (hh₁_xy : 2 • h₁.val = x₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₁ • hypMat u v w)
    (hh₁_det4 : x₁ ^ 2 - (u ^ 2 + 4 * v * w) * y₁ ^ 2 = 4 * h₁.val.det)
    (hbinv_xy : 2 • b⁻¹.val = (b.val.det * xb) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      (-b.val.det * (k₀ : ℤ)) • hypMat u v w)
    (hdiv_x : (2 : ℤ) ∣ b.val.det * (x₁ * xb - (u ^ 2 + 4 * v * w) * y₁ * (k₀ : ℤ)))
    (hdiv_y : (2 : ℤ) ∣ b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ))) :
    ∃ xq yq : ℤ,
      2 • (h₁ * b⁻¹).val = xq • (1 : Matrix (Fin 2) (Fin 2) ℤ) + yq • hypMat u v w ∧
      yq.natAbs < y₁.natAbs := by
  set Δ : ℤ := u ^ 2 + 4 * v * w
  refine ⟨b.val.det * ((x₁ * xb - Δ * y₁ * (k₀ : ℤ)) / 2),
    b.val.det * ((xb * y₁ - x₁ * (k₀ : ℤ)) / 2), ?_, ?_⟩
  · have hmul4 : 4 • (h₁ * b⁻¹).val =
        (b.val.det * (x₁ * xb - Δ * y₁ * (k₀ : ℤ))) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
        (b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ))) • hypMat u v w := by
      calc 4 • (h₁ * b⁻¹).val = (2 • h₁.val) * (2 • b⁻¹.val) := by
            rw [Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
        _ = (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₁ • hypMat u v w) *
              ((b.val.det * xb) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
                (-b.val.det * (k₀ : ℤ)) • hypMat u v w) := by rw [hh₁_xy, hbinv_xy]
        _ = _ := by rw [hypMat_mul_combo]; dsimp [Δ]; congr 2 <;> ring
    have e00 := congrFun (congrFun hmul4 0) 0; have e01 := congrFun (congrFun hmul4 0) 1
    have e10 := congrFun (congrFun hmul4 1) 0; have e11 := congrFun (congrFun hmul4 1) 1
    simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01, of2_10, of2_11,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at e00 e01 e10 e11
    rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
    · rw [hd1, one_mul] at hdiv_x hdiv_y
      obtain ⟨qx, hqx⟩ := hdiv_x; obtain ⟨qy, hqy⟩ := hdiv_y
      rw [hd1, one_mul, hqx, hqy, Int.mul_ediv_cancel_left qx (by decide),
        Int.mul_ediv_cancel_left qy (by decide)]
      rw [hd1, one_mul, hqx, hqy] at e00 e01 e10 e11
      apply mat2_ext <;> simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01,
        of2_10, of2_11, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> linarith
    · rw [hdm1] at hdiv_x hdiv_y
      obtain ⟨qx', hqx'⟩ := hdiv_x; obtain ⟨qy', hqy'⟩ := hdiv_y
      have hqx : x₁ * xb - Δ * y₁ * (k₀ : ℤ) = 2 * -qx' := by linarith
      have hqy : xb * y₁ - x₁ * (k₀ : ℤ) = 2 * -qy' := by linarith
      rw [hdm1, hqx, hqy, Int.mul_ediv_cancel_left (-qx') (by decide),
        Int.mul_ediv_cancel_left (-qy') (by decide)]
      rw [hdm1, hqx, hqy] at e00 e01 e10 e11
      apply mat2_ext <;> simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01,
        of2_10, of2_11, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> linarith
  · have hbound_upper : x₁ * (k₀ : ℤ) < (xb + 2) * y₁ := by
      have hmul_xk : (x₁ * (k₀ : ℤ)) ^ 2 = x₁ ^ 2 * (k₀ : ℤ) ^ 2 := by ring
      have hsq1 : (x₁ * (k₀ : ℤ)) ^ 2 ≤ (Δ * y₁ ^ 2 + 4) * (k₀ : ℤ) ^ 2 := by
        rw [hmul_xk]
        rcases det_val_eq_one_or_neg_one h₁ with hd1 | hdm1
        · rw [hd1] at hh₁_det4
          have hx1_eq : x₁ ^ 2 = Δ * y₁ ^ 2 + 4 := by linarith
          rw [hx1_eq]
        · rw [hdm1] at hh₁_det4
          have hx1_le : x₁ ^ 2 ≤ Δ * y₁ ^ 2 + 4 := by linarith
          exact mul_le_mul_of_nonneg_right hx1_le (sq_nonneg _)
      have hsq3 : (Δ * (k₀ : ℤ) ^ 2 + 4) * y₁ ^ 2 ≤ ((xb + 2) * y₁) ^ 2 := by
        rw [mul_pow]
        rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
        · rw [hd1] at hb_det4
          have hxb_eq : Δ * (k₀ : ℤ) ^ 2 + 4 = xb ^ 2 := by linarith
          have hxb4 : xb ^ 2 ≤ (xb + 2) ^ 2 := by nlinarith only [hxb_pos]
          rw [hxb_eq]; exact mul_le_mul_of_nonneg_right hxb4 (sq_nonneg y₁)
        · rw [hdm1] at hb_det4
          have hxb_eq : Δ * (k₀ : ℤ) ^ 2 + 4 = xb ^ 2 + 8 := by linarith
          have hxb4 : xb ^ 2 + 8 ≤ (xb + 2) ^ 2 := by nlinarith only [hxb_pos]
          rw [hxb_eq]; exact mul_le_mul_of_nonneg_right hxb4 (sq_nonneg y₁)
      have hk_pos : (0 : ℤ) < (k₀ : ℤ) := by omega
      have hswap : (Δ * y₁ ^ 2 + 4) * (k₀ : ℤ) ^ 2 < (Δ * (k₀ : ℤ) ^ 2 + 4) * y₁ ^ 2 := by
        have hdiff : (Δ * (k₀ : ℤ) ^ 2 + 4) * y₁ ^ 2 - (Δ * y₁ ^ 2 + 4) * (k₀ : ℤ) ^ 2 =
            4 * (y₁ - (k₀ : ℤ)) * (y₁ + (k₀ : ℤ)) := by ring
        have hpos_prod : 0 < 4 * (y₁ - (k₀ : ℤ)) * (y₁ + (k₀ : ℤ)) := by
          nlinarith only [hk_lt, hk_pos, hy₁_pos]
        linarith
      have hstrict : (x₁ * (k₀ : ℤ)) ^ 2 < ((xb + 2) * y₁) ^ 2 := by linarith
      have hposA : 0 < x₁ * (k₀ : ℤ) := mul_pos hx₁_pos hk_pos
      have hposB : 0 < (xb + 2) * y₁ := mul_pos (by omega) hy₁_pos
      nlinarith only [hposA, hposB, hstrict]
    have hbound_lower : (xb - 2) * y₁ < x₁ * (k₀ : ℤ) := by
      by_cases hxb_le2 : xb ≤ 2
      · have hle0 : (xb - 2) * y₁ ≤ 0 := by nlinarith only [hxb_le2, hy₁_pos]
        have hpos_xk : 0 < x₁ * (k₀ : ℤ) := mul_pos hx₁_pos (by omega)
        linarith
      · have hxb3 : 3 ≤ xb := by omega
        have hsq1 : ((xb - 2) * y₁) ^ 2 ≤ (Δ * (k₀ : ℤ) ^ 2 - 4) * y₁ ^ 2 := by
          rw [mul_pow]
          rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
          · rw [hd1] at hb_det4
            have hxb_eq : Δ * (k₀ : ℤ) ^ 2 - 4 = xb ^ 2 - 8 := by linarith
            have hxb4 : (xb - 2) ^ 2 ≤ xb ^ 2 - 8 := by nlinarith only [hxb3]
            rw [hxb_eq]; exact mul_le_mul_of_nonneg_right hxb4 (sq_nonneg y₁)
          · rw [hdm1] at hb_det4
            have hxb_eq : Δ * (k₀ : ℤ) ^ 2 - 4 = xb ^ 2 := by linarith
            have hxb4 : (xb - 2) ^ 2 ≤ xb ^ 2 := by nlinarith only [hxb3]
            rw [hxb_eq]; exact mul_le_mul_of_nonneg_right hxb4 (sq_nonneg y₁)
        have hk_pos : (0 : ℤ) < (k₀ : ℤ) := by omega
        have hsq2' : (Δ * (k₀ : ℤ) ^ 2 - 4) * y₁ ^ 2 < (Δ * y₁ ^ 2 - 4) * (k₀ : ℤ) ^ 2 := by
          have hdiff : (Δ * y₁ ^ 2 - 4) * (k₀ : ℤ) ^ 2 - (Δ * (k₀ : ℤ) ^ 2 - 4) * y₁ ^ 2 =
              4 * (y₁ - (k₀ : ℤ)) * (y₁ + (k₀ : ℤ)) := by ring
          have hpos_prod : 0 < 4 * (y₁ - (k₀ : ℤ)) * (y₁ + (k₀ : ℤ)) := by
            nlinarith only [hk_lt, hk_pos, hy₁_pos]
          linarith
        have hmul_xk : (x₁ * (k₀ : ℤ)) ^ 2 = x₁ ^ 2 * (k₀ : ℤ) ^ 2 := by ring
        have hsq3 : (Δ * y₁ ^ 2 - 4) * (k₀ : ℤ) ^ 2 ≤ (x₁ * (k₀ : ℤ)) ^ 2 := by
          rw [hmul_xk]
          rcases det_val_eq_one_or_neg_one h₁ with hd1 | hdm1
          · rw [hd1] at hh₁_det4
            have hx1_eq : Δ * y₁ ^ 2 - 4 = x₁ ^ 2 - 8 := by linarith
            have hx1_le : x₁ ^ 2 - 8 ≤ x₁ ^ 2 := by linarith
            rw [hx1_eq]; exact mul_le_mul_of_nonneg_right hx1_le (sq_nonneg _)
          · rw [hdm1] at hh₁_det4
            have hx1_eq : Δ * y₁ ^ 2 - 4 = x₁ ^ 2 := by linarith
            rw [hx1_eq]
        have hposA : 0 < (xb - 2) * y₁ := mul_pos (by omega) hy₁_pos
        have hposB : 0 < x₁ * (k₀ : ℤ) := mul_pos hx₁_pos hk_pos
        have hsq_lt : ((xb - 2) * y₁) ^ 2 < (x₁ * (k₀ : ℤ)) ^ 2 := by linarith
        nlinarith only [hposA, hposB, hsq_lt]
    have hdiv_y0 : (2 : ℤ) ∣ xb * y₁ - x₁ * (k₀ : ℤ) := by
      rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
      · rwa [hd1, one_mul] at hdiv_y
      · rw [hdm1] at hdiv_y
        obtain ⟨r, hr⟩ := hdiv_y
        exact ⟨-r, by linarith⟩
    obtain ⟨qy₀, hqy₀⟩ := hdiv_y0
    have hqy_bound : -y₁ < qy₀ ∧ qy₀ < y₁ := by
      ring_nf at hbound_upper hbound_lower
      exact ⟨by linarith, by linarith⟩
    rw [hqy₀, Int.mul_ediv_cancel_left qy₀ (by decide)]
    rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
    · rw [hd1]; omega
    · rw [hdm1]; omega

private lemma hypMat_combo_inj {u v w : ℤ} (hΔ_pos : 0 < u ^ 2 + 4 * v * w)
    {x₁ y₁ x₂ y₂ : ℤ}
    (h1 : x₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₁ • hypMat u v w =
      x₂ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₂ • hypMat u v w) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have e0 := congrFun (congrFun h1 0) 0
  have e1 := congrFun (congrFun h1 1) 1
  have e2 := congrFun (congrFun h1 0) 1
  have e3 := congrFun (congrFun h1 1) 0
  simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01, of2_10, of2_11,
    smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_add] at e0 e1 e2 e3
  refine ⟨by linarith, ?_⟩
  by_contra hne
  have hy_ne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
  have hu0 : u = 0 := (mul_eq_zero.mp (by linarith : (y₁ - y₂) * u = 0)).resolve_left hy_ne
  have hv0 : v = 0 := (mul_eq_zero.mp (by linarith : (y₁ - y₂) * v = 0)).resolve_left hy_ne
  have hw0 : w = 0 := (mul_eq_zero.mp (by linarith : (y₁ - y₂) * w = 0)).resolve_left hy_ne
  rw [hu0, hv0, hw0] at hΔ_pos; simp at hΔ_pos

private lemma hypMat_inv_combo {u v w : ℤ} {z : GL (Fin 2) ℤ} {xz yz : ℤ}
    (hz_xy : 2 • z.val = xz • (1 : Matrix (Fin 2) (Fin 2) ℤ) + yz • hypMat u v w)
    (hz_det4 : xz ^ 2 - (u ^ 2 + 4 * v * w) * yz ^ 2 = 4 * z.val.det) :
    2 • z⁻¹.val = (z.val.det * xz) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      (-z.val.det * yz) • hypMat u v w := by
  have hmul : (2 • z.val) * (2 • z⁻¹.val) = 4 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [smul_mul_assoc, mul_smul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      smul_smul]; norm_num
  have hcalc : (xz • (1 : Matrix (Fin 2) (Fin 2) ℤ) + yz • hypMat u v w) *
      ((z.val.det * xz) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
        (-z.val.det * yz) • hypMat u v w) = 4 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [hypMat_mul_combo]
    have hc1 : xz * (z.val.det * xz) + (u ^ 2 + 4 * v * w) * yz * (-z.val.det * yz) = 4 := by
      rcases det_val_eq_one_or_neg_one z with hd1 | hdm1
      · rw [hd1] at hz_det4 ⊢; linear_combination hz_det4
      · rw [hdm1] at hz_det4 ⊢; linear_combination -hz_det4
    have hc2 : xz * (-z.val.det * yz) + (z.val.det * xz) * yz = 0 := by ring
    rw [hc1, hc2, zero_smul, add_zero]; norm_num
  rw [hz_xy] at hmul
  set M : Matrix (Fin 2) (Fin 2) ℤ := 2 • z⁻¹.val -
    ((z.val.det * xz) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (-z.val.det * yz) • hypMat u v w)
  have hdiff2 : 2 • (z.val * M) = 0 := by
    rw [← smul_mul_assoc, hz_xy, mul_sub, hmul, hcalc, sub_self]
  have e00 : 2 * (z.val * M) 0 0 = 0 := by simpa [nsmul_eq_mul] using congrFun (congrFun hdiff2 0) 0
  have e01 : 2 * (z.val * M) 0 1 = 0 := by simpa [nsmul_eq_mul] using congrFun (congrFun hdiff2 0) 1
  have e10 : 2 * (z.val * M) 1 0 = 0 := by simpa [nsmul_eq_mul] using congrFun (congrFun hdiff2 1) 0
  have e11 : 2 * (z.val * M) 1 1 = 0 := by simpa [nsmul_eq_mul] using congrFun (congrFun hdiff2 1) 1
  have hdiff1 : z.val * M = 0 := by apply mat2_ext <;> simp only [Matrix.zero_apply] <;> omega
  have hM0 : M = 0 := by
    calc M = (z⁻¹ * z).val * M := by simp
      _ = z⁻¹.val * (z.val * M) := by rw [Units.val_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hdiff1, Matrix.mul_zero]
  exact sub_eq_zero.mp hM0

private lemma orderOf_eq_zero_of_pow_mem_pm_zpow {g b : GL (Fin 2) ℤ} (hg0 : orderOf g = 0)
    (hg_pow : ∃ m : ℤ, g = b ^ m ∨ g = -(b ^ m)) : orderOf b = 0 := by
  have hg0_inf := orderOf_eq_zero_iff_infinite.mp hg0
  rw [orderOf_eq_zero_iff_infinite]; intro n hn hpow
  rcases hg_pow with ⟨m, rfl | rfl⟩
  · apply hg0_inf n hn
    calc (b ^ m) ^ n = (b ^ n) ^ m := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = 1 := by rw [hpow, one_zpow]
  · apply hg0_inf (2 * n) (by omega)
    calc (-(b ^ m)) ^ (2 * n) = ((-(b ^ m)) ^ 2) ^ n := pow_mul _ 2 n
      _ = (b ^ n) ^ (2 * m) := by
        rw [neg_sq, ← pow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
        congr 1; push_cast; ring
      _ = 1 := by rw [hpow, one_zpow]

private lemma hypMat_y_eq_zero_iff {u v w : ℤ} (hΔ_pos : 0 < u ^ 2 + 4 * v * w)
    (h : GL (Fin 2) ℤ) (x y : ℤ)
    (hxy : 2 • h.val = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w)
    (hdet4 : x ^ 2 - (u ^ 2 + 4 * v * w) * y ^ 2 = 4 * h.val.det) :
    y = 0 ↔ h = 1 ∨ h = -1 := by
  constructor
  · rintro rfl
    have e00 := congrFun (congrFun hxy 0) 0; have e01 := congrFun (congrFun hxy 0) 1
    have e10 := congrFun (congrFun hxy 1) 0; have e11 := congrFun (congrFun hxy 1) 1
    simp only [hypMat, Matrix.smul_apply, Matrix.add_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_mul,
      add_zero] at e00 e01 e10 e11
    rcases det_val_eq_one_or_neg_one h with hd1 | hdm1
    · rw [hd1] at hdet4
      rcases mul_eq_zero.mp (by linarith : (x - 2) * (x + 2) = 0) with hx | hx
      · exact Or.inl (gl2_eq_one_of_two_smul (by linarith) e01 e10 (by linarith))
      · exact Or.inr (gl2_eq_neg_one_of_two_smul (by linarith) e01 e10 (by linarith))
    · exfalso; rw [hdm1] at hdet4; nlinarith only [hdet4, sq_nonneg x]
  · rintro (rfl | rfl)
    · have h0 : x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w =
          (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (0 : ℤ) • hypMat u v w := by
        rw [← hxy]; apply mat2_ext <;> simp only [hypMat, Matrix.smul_apply, Matrix.add_apply,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Units.val_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_mul, add_zero]
      exact (hypMat_combo_inj hΔ_pos h0).2
    · have h0 : x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w =
          (-2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (0 : ℤ) • hypMat u v w := by
        rw [← hxy]; apply mat2_ext <;> simp only [hypMat, Matrix.smul_apply, Matrix.add_apply,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Units.val_neg, Units.val_one, Matrix.neg_apply,
          Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_mul,
          add_zero] <;> norm_num
      exact (hypMat_combo_inj hΔ_pos h0).2

private lemma hypMat_det4_of_combo {u v w x y : ℤ} {h : GL (Fin 2) ℤ}
    (hxy : 2 • h.val = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w) :
    x ^ 2 - (u ^ 2 + 4 * v * w) * y ^ 2 = 4 * h.val.det := by
  have h00 := congrFun (congrFun hxy 0) 0; have h01 := congrFun (congrFun hxy 0) 1
  have h10 := congrFun (congrFun hxy 1) 0; have h11 := congrFun (congrFun hxy 1) 1
  simp only [hypMat, Matrix.smul_apply, Matrix.add_apply, of2_00, of2_01, of2_10, of2_11,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_add]
    at h00 h01 h10 h11
  have hd : h 0 0 * h 1 1 - h 0 1 * h 1 0 = h.val.det := (Matrix.det_fin_two h.val).symm
  linear_combination -(2 * h 0 0) * h11 - (x - y * u) * h00 +
    (2 * h 0 1) * h10 + (y * (2 * w)) * h01 + 4 * hd

private lemma hyperbolic_centralizer_generator {g : GL (Fin 2) ℤ} (hg0 : orderOf g = 0)
    (hdiscr : matDiscr g.val ≠ 0) :
    ∃ b : GL (Fin 2) ℤ, orderOf b = 0 ∧
      (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) =
        {h | ∃ m : ℤ, h = b ^ m ∨ h = -(b ^ m)} := by
  classical
  have hdet_cases := det_val_eq_one_or_neg_one g
  have hdiscr_pos : 0 < matDiscr g.val := by
    by_contra hle; push Not at hle
    have hlt : matDiscr g.val < 0 := lt_of_le_of_ne hle hdiscr
    dsimp [matDiscr] at hlt
    rcases hdet_cases with hdet1 | hdetm1
    · rw [hdet1] at hlt
      have htr_vals : g.val.trace ∈ ({-1, 0, 1} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have htr_sq : g.val.trace ^ 2 ≤ 3 := by linarith
        have h1 : g.val.trace ≤ 1 := by nlinarith only [htr_sq]
        have h2 : -1 ≤ g.val.trace := by nlinarith only [htr_sq]
        omega
      rcases htr_vals with htr | htr | htr
      · have h3 : orderOf g = 3 := (orderOf_eq_three_iff g).mpr ⟨hdet1, htr⟩; omega
      · have h4 : orderOf g = 4 := (orderOf_eq_four_iff g).mpr ⟨hdet1, htr⟩; omega
      · have h6 : orderOf g = 6 := (orderOf_eq_six_iff g).mpr ⟨hdet1, htr⟩; omega
    · rw [hdetm1] at hlt; nlinarith only [hlt, sq_nonneg g.val.trace]
  have hne : g 0 0 ≠ g 1 1 ∨ g 0 1 ≠ 0 ∨ g 1 0 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    dsimp [matDiscr] at hdiscr
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h1, h2, h3] at hdiscr
    exact hdiscr (by ring)
  obtain ⟨d, u, v, w, hd_gcd, hd_pos, hu, hv, hw, _, _, _, _⟩ :=
    exists_primitive_linear_combo_of_commute (rfl : g.val * g.val = g.val * g.val) hne
  have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  let Δ : ℤ := u ^ 2 + 4 * v * w
  have hdiscr_eq : matDiscr g.val = (d : ℤ) ^ 2 * Δ := by
    dsimp [matDiscr, Δ]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    linear_combination (g 0 0 - g 1 1 + (d : ℤ) * u) * hu +
      4 * g 0 1 * hw + 4 * (d : ℤ) * w * hv
  have hΔ_pos : 0 < Δ := by
    have hd2 : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_ne_zero hd_ne
    nlinarith only [hdiscr_pos, hdiscr_eq, hd2]
  have hΔ_not_sq : ∀ k : ℤ, k ^ 2 ≠ Δ := by
    intro k hk
    have hsq : g.val.trace ^ 2 - 4 * g.val.det = ((d : ℤ) * k) ^ 2 := by
      change matDiscr g.val = _
      rw [hdiscr_eq, ← hk]; ring
    have hfac : (g.val.trace - (d : ℤ) * k) * (g.val.trace + (d : ℤ) * k) = 4 * g.val.det := by
      linarith
    have hpar_of : ∀ m : ℤ,
        (g.val.trace - (d : ℤ) * k) * (g.val.trace + (d : ℤ) * k) = 2 * m →
        Even (g.val.trace - (d : ℤ) * k) := by
      intro m hm
      rw [even_iff_two_dvd]
      by_cases hdiv : (2 : ℤ) ∣ g.val.trace - (d : ℤ) * k
      · exact hdiv
      · have hodd : g.val.trace - (d : ℤ) * k = 2 * ((g.val.trace - (d : ℤ) * k) / 2) + 1 := by
          omega
        have hB : (2 : ℤ) ∣ g.val.trace + (d : ℤ) * k :=
          ⟨m - ((g.val.trace - (d : ℤ) * k) / 2) * (g.val.trace + (d : ℤ) * k), by
            linear_combination hm - (g.val.trace + (d : ℤ) * k) * hodd⟩
        obtain ⟨r, hr⟩ := hB
        exact ⟨r - (d : ℤ) * k, by linarith⟩
    rcases hdet_cases with hdet1 | hdetm1
    · rw [hdet1] at hfac
      obtain ⟨p, hp⟩ := hpar_of 2 (by linarith)
      obtain ⟨q, hq⟩ : (2 : ℤ) ∣ g.val.trace + (d : ℤ) * k := ⟨p + (d : ℤ) * k, by linarith⟩
      rw [hp, hq] at hfac
      have hpq : p * q = 1 := mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (by linarith)
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hpq with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩
      · have hdk0 : (d : ℤ) * k = 0 := by linarith
        rcases mul_eq_zero.mp hdk0 with hd0 | hk0
        · exact absurd hd0 hd_ne
        · rw [hk0] at hk; rw [← hk] at hΔ_pos; simp at hΔ_pos
      · have hdk0 : (d : ℤ) * k = 0 := by linarith
        rcases mul_eq_zero.mp hdk0 with hd0 | hk0
        · exact absurd hd0 hd_ne
        · rw [hk0] at hk; rw [← hk] at hΔ_pos; simp at hΔ_pos
    · rw [hdetm1] at hfac
      obtain ⟨p, hp⟩ := hpar_of (-2) (by linarith)
      obtain ⟨q, hq⟩ : (2 : ℤ) ∣ g.val.trace + (d : ℤ) * k := ⟨p + (d : ℤ) * k, by linarith⟩
      rw [hp, hq] at hfac
      have hpq : p * q = -1 := mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (by linarith)
      have htr0 : g.val.trace = 0 := by
        have hpq' : p * (-q) = 1 := by linarith
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have h2 : orderOf g = 2 := (orderOf_eq_two_iff g).mpr (Or.inr ⟨hdetm1, htr0⟩)
      omega
  have hcoords : ∀ h : GL (Fin 2) ℤ, h ∈ Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) →
      ∃ x y : ℤ, 2 • h.val = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w ∧
        x ^ 2 - Δ * y ^ 2 = 4 * h.val.det := by
    intro h hcomm
    rw [Subgroup.mem_centralizer_iff] at hcomm
    have hval : g.val * h.val = h.val * g.val := by
      rw [← Units.val_mul, ← Units.val_mul, hcomm g rfl]
    obtain ⟨d', u', v', w', hd'_gcd, _, hu', hv', hw', _, x, y, hxy⟩ :=
      exists_primitive_linear_combo_of_commute hval hne
    have hd_eq : d' = d := hd'_gcd.trans hd_gcd.symm
    have hu_eq : u' = u := mul_left_cancel₀ hd_ne (by rw [← hu, hu', hd_eq])
    have hv_eq : v' = v := mul_left_cancel₀ hd_ne (by rw [← hv, hv', hd_eq])
    have hw_eq : w' = w := mul_left_cancel₀ hd_ne (by rw [← hw, hw', hd_eq])
    subst hu_eq hv_eq hw_eq
    exact ⟨x, y, hxy, hypMat_det4_of_combo hxy⟩
  have hx_ne_zero : ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 = 4 ∨ x ^ 2 - Δ * y ^ 2 = -4 → x ≠ 0 := by
    rintro x y (h1 | h2) rfl
    · nlinarith only [h1, hΔ_pos, sq_nonneg y]
    · have hΔy : Δ * y ^ 2 = 4 := by linarith
      have hy_le : y ∈ ({-2, -1, 0, 1, 2} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have hΔ_ge1 : (1 : ℤ) ≤ Δ := by omega
        have hy_sq : y ^ 2 ≤ 4 := by nlinarith only [hΔy, hΔ_ge1, sq_nonneg y]
        have h1 : y ≤ 2 := by nlinarith only [hy_sq]
        have h2 : -2 ≤ y := by nlinarith only [hy_sq]
        omega
      rcases hy_le with rfl | rfl | rfl | rfl | rfl
      · exact hΔ_not_sq 1 (by linarith)
      · exact hΔ_not_sq 2 (by linarith)
      · linarith
      · exact hΔ_not_sq 2 (by linarith)
      · exact hΔ_not_sq 1 (by linarith)
  let C : Subgroup (GL (Fin 2) ℤ) := Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ))
  have hneg_mem_C : ∀ z ∈ C, -z ∈ C := by
    intro z hz
    rw [Subgroup.mem_centralizer_iff] at hz ⊢
    intro u hu; simp [mul_neg, neg_mul, hz u hu]
  have hgC : g ∈ C :=
    Subgroup.mem_centralizer_iff.mpr (fun _ hz ↦ by rw [Set.mem_singleton_iff.mp hz])
  have hg_ne_pm1 : g ≠ 1 ∧ g ≠ -1 := by
    refine ⟨fun h1 ↦ by rw [h1, orderOf_one] at hg0; omega, fun hm1 ↦ ?_⟩
    have h2 : orderOf g = 2 := (orderOf_eq_two_iff g).mpr (Or.inl hm1); omega
  let S : Set ℕ := {k : ℕ | 0 < k ∧ ∃ h ∈ C, ∃ x y : ℤ,
    2 • h.val = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w ∧ y = (k : ℤ)}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, y, hxy, hdet4⟩ := hcoords g hgC
    have hy0 : y ≠ 0 := fun hy ↦ by
      rcases (hypMat_y_eq_zero_iff hΔ_pos g x y hxy hdet4).mp hy with h1 | h2
      · exact hg_ne_pm1.1 h1
      · exact hg_ne_pm1.2 h2
    by_cases hy_pos : 0 < y
    · refine ⟨y.toNat, ⟨by omega, g, hgC, x, y, hxy, (Int.toNat_of_nonneg (by omega)).symm⟩⟩
    · refine ⟨(-y).toNat, ⟨by omega, -g, hneg_mem_C g hgC, -x, -y, ?_,
        (Int.toNat_of_nonneg (by omega)).symm⟩⟩
      rw [Units.val_neg, smul_neg, hxy, neg_add, neg_smul, neg_smul]
  let k₀ : ℕ := Nat.find hS_ne
  obtain ⟨hk₀_pos, b₀, hb₀C, xb₀, yb₀, hb₀_xy, hyb₀_eq⟩ := Nat.find_spec hS_ne
  have hb₀_det4 : xb₀ ^ 2 - Δ * yb₀ ^ 2 = 4 * b₀.val.det := hypMat_det4_of_combo hb₀_xy
  have hxb₀_ne : xb₀ ≠ 0 := by
    apply hx_ne_zero xb₀ yb₀
    rcases det_val_eq_one_or_neg_one b₀ with hd1 | hdm1 <;> [left; right] <;> linarith
  let Sx : Set ℕ := {nx : ℕ | 0 < nx ∧ ∃ h ∈ C,
    2 • h.val = (nx : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (k₀ : ℤ) • hypMat u v w}
  have hSx_ne : Sx.Nonempty := by
    by_cases hpos : 0 < xb₀
    · refine ⟨xb₀.toNat, by omega, b₀, hb₀C, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), ← hyb₀_eq]; exact hb₀_xy
    · have hbinv₀ : 2 • b₀⁻¹.val = (b₀.val.det * xb₀) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
          (-b₀.val.det * yb₀) • hypMat u v w :=
        hypMat_inv_combo hb₀_xy hb₀_det4
      rcases det_val_eq_one_or_neg_one b₀ with hd1 | hdm1
      · refine ⟨(-xb₀).toNat, by omega, -b₀⁻¹, hneg_mem_C _ (C.inv_mem hb₀C), ?_⟩
        rw [Int.toNat_of_nonneg (by omega), Units.val_neg, smul_neg, hbinv₀, hd1, one_mul,
          neg_mul, one_mul, neg_add, neg_smul, neg_smul, neg_neg, ← hyb₀_eq]
      · refine ⟨(-xb₀).toNat, by omega, b₀⁻¹, C.inv_mem hb₀C, ?_⟩
        rw [Int.toNat_of_nonneg (by omega), hbinv₀, hdm1, neg_mul, one_mul, neg_neg,
          one_mul, ← hyb₀_eq]
  let nx₀ : ℕ := Nat.find hSx_ne
  obtain ⟨hnx₀_pos, b, hbC, hb_xy⟩ := Nat.find_spec hSx_ne
  let xb : ℤ := (nx₀ : ℤ)
  have hxb_pos : 0 < xb := by dsimp [xb]; omega
  have hmin_xb : ∀ h ∈ C, ∀ x y : ℤ,
      2 • h.val = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w →
      0 < x → y = (k₀ : ℤ) → xb ≤ x := by
    intro h hhC x y hxy hx_pos hy_eq
    have hm : x.toNat ∈ Sx := ⟨by omega, h, hhC, by
      rw [Int.toNat_of_nonneg (by omega), ← hy_eq]; exact hxy⟩
    have hle := Nat.find_min' hSx_ne hm
    dsimp [xb, nx₀]; omega
  have hb_det4 : xb ^ 2 - Δ * (k₀ : ℤ) ^ 2 = 4 * b.val.det := hypMat_det4_of_combo hb_xy
  have hmin_y : ∀ h ∈ C, ∀ x y : ℤ,
      2 • h.val = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w →
      y ≠ 0 → k₀ ≤ y.natAbs := by
    intro h hhC x y hxy hy0
    by_cases hy_pos : 0 < y
    · have hm : y.toNat ∈ S :=
        ⟨by omega, h, hhC, x, y, hxy, (Int.toNat_of_nonneg (by omega)).symm⟩
      have hle := Nat.find_min' hS_ne hm
      omega
    · have hm : (-y).toNat ∈ S :=
        ⟨by omega, -h, hneg_mem_C h hhC, -x, -y, by
          rw [Units.val_neg, smul_neg, hxy, neg_add, neg_smul, neg_smul],
          (Int.toNat_of_nonneg (by omega)).symm⟩
      have hle := Nat.find_min' hS_ne hm
      omega
  have hbinv_xy : 2 • b⁻¹.val = (b.val.det * xb) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      (-b.val.det * (k₀ : ℤ)) • hypMat u v w :=
    hypMat_inv_combo hb_xy hb_det4
  have hgen : ∀ n : ℕ, ∀ h ∈ C, ∀ x y : ℤ,
      2 • h.val = x • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • hypMat u v w →
      y.natAbs ≤ n → ∃ m : ℤ, h = b ^ m ∨ h = -(b ^ m) := by
    intro n
    induction n with
    | zero =>
      intro h hhC x y hxy hle
      have hy0 : y = 0 := by omega
      rcases (hypMat_y_eq_zero_iff hΔ_pos h x y hxy (hypMat_det4_of_combo hxy)).mp hy0 with
        rfl | rfl
      · exact ⟨0, Or.inl (zpow_zero b).symm⟩
      · exact ⟨0, Or.inr (by simp)⟩
    | succ n ih =>
      intro h hhC x y hxy hle
      by_cases hy0 : y = 0
      · exact ih h hhC x y hxy (by omega)
      · suffices hpos_case : ∀ h₁ ∈ C, ∀ x₁ y₁ : ℤ,
            2 • h₁.val = x₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₁ • hypMat u v w →
            0 < x₁ → 0 < y₁ → y₁.natAbs ≤ n + 1 →
            ∃ m : ℤ, h₁ = b ^ m ∨ h₁ = -(b ^ m) by
          have hdet4 := hypMat_det4_of_combo hxy
          have hx0 : x ≠ 0 := by
            apply hx_ne_zero x y
            rcases det_val_eq_one_or_neg_one h with hd1 | hdm1 <;> [left; right] <;> linarith
          let h' : GL (Fin 2) ℤ := if 0 < x then h else -h
          let x' : ℤ := if 0 < x then x else -x
          let y' : ℤ := if 0 < x then y else -y
          have hh'C : h' ∈ C := by
            dsimp [h']; split_ifs
            · exact hhC
            · exact hneg_mem_C h hhC
          have hx'_pos : 0 < x' := by dsimp [x']; split_ifs <;> omega
          have hh'_xy : 2 • h'.val = x' • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y' • hypMat u v w := by
            dsimp [h', x', y']; split_ifs
            · exact hxy
            · rw [Units.val_neg, smul_neg, hxy, neg_add, neg_smul, neg_smul]
          have hrel_h' : h = h' ∨ h = -h' := by
            dsimp [h']; split_ifs
            · exact Or.inl rfl
            · exact Or.inr (neg_neg h).symm
          by_cases hy'_pos : 0 < y'
          · obtain ⟨m, hm⟩ := hpos_case h' hh'C x' y' hh'_xy hx'_pos hy'_pos (by
              dsimp [y'] at *; split_ifs <;> omega)
            rcases hrel_h' with hp | hp
            · rw [hp]; exact ⟨m, hm⟩
            · rcases hm with hm | hm
              · exact ⟨m, Or.inr (by rw [hp, hm])⟩
              · exact ⟨m, Or.inl (by rw [hp, hm, neg_neg])⟩
          · have hdet4' : x' ^ 2 - Δ * y' ^ 2 = 4 * h'.val.det := hypMat_det4_of_combo hh'_xy
            have hinv_xy : 2 • h'⁻¹.val = (h'.val.det * x') • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
                (-h'.val.det * y') • hypMat u v w :=
              hypMat_inv_combo hh'_xy hdet4'
            let s : ℤ := h'.val.det
            have hs_cases : s = 1 ∨ s = -1 := det_val_eq_one_or_neg_one h'
            let h'' : GL (Fin 2) ℤ := if s = 1 then h'⁻¹ else -h'⁻¹
            let x'' : ℤ := s * (s * x')
            let y'' : ℤ := s * (-s * y')
            have hh''C : h'' ∈ C := by
              dsimp [h'']; split_ifs
              · exact C.inv_mem hh'C
              · exact hneg_mem_C _ (C.inv_mem hh'C)
            have hx''_pos : 0 < x'' := by
              dsimp [x'']; rcases hs_cases with hs1 | hs1 <;> rw [hs1] <;> omega
            have hy''_pos : 0 < y'' := by
              dsimp [y'', y'] at hy'_pos ⊢
              rcases hs_cases with hs1 | hs1 <;> rw [hs1] <;> split_ifs at hy'_pos ⊢ <;> omega
            have hh''_xy : 2 • h''.val = x'' • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
                y'' • hypMat u v w := by
              dsimp [h'', x'', y'']
              split_ifs with h_eq
              · rw [h_eq, one_mul, one_mul]; simpa [s, h_eq] using hinv_xy
              · have hsm1 : s = -1 := hs_cases.resolve_left h_eq
                rw [hsm1, Units.val_neg, smul_neg, hinv_xy]
                simp only [s, hsm1, neg_mul, one_mul, neg_neg, neg_smul, neg_add_rev]
                exact add_comm _ _
            have hy''_le : y''.natAbs ≤ n + 1 := by
              dsimp [y'', y'] at hy'_pos ⊢
              rcases hs_cases with hs1 | hs1 <;> rw [hs1] <;> split_ifs at hy'_pos ⊢ <;> omega
            obtain ⟨m, hm⟩ := hpos_case h'' hh''C x'' y'' hh''_xy hx''_pos hy''_pos hy''_le
            have hrel_h'' : h' = h''⁻¹ ∨ h' = -(h''⁻¹) := by
              dsimp [h'']; split_ifs
              · exact Or.inl (inv_inv h').symm
              · rw [inv_neg, inv_inv, neg_neg]; exact Or.inr rfl
            have hh'_pow : h' = b ^ (-m) ∨ h' = -(b ^ (-m)) := by
              rcases hrel_h'' with hq | hq <;> rcases hm with hm | hm
              · left; rw [hq, hm, zpow_neg]
              · right; rw [hq, hm, inv_neg, zpow_neg]
              · right; rw [hq, hm, zpow_neg]
              · left; rw [hq, hm, inv_neg, neg_neg, zpow_neg]
            refine ⟨-m, ?_⟩
            rcases hrel_h' with hp | hp <;> rcases hh'_pow with hp' | hp'
            · exact Or.inl (hp.trans hp')
            · exact Or.inr (hp.trans hp')
            · exact Or.inr (by rw [hp, hp'])
            · exact Or.inl (by rw [hp, hp', neg_neg])
        intro h₁ hh₁C x₁ y₁ hh₁_xy hx₁_pos hy₁_pos hy₁_le
        have hy₁_eq : (y₁.natAbs : ℤ) = y₁ := Int.natAbs_of_nonneg (le_of_lt hy₁_pos)
        have hge₁ : k₀ ≤ y₁.natAbs := hmin_y h₁ hh₁C x₁ y₁ hh₁_xy (by omega)
        have hdet4₁ := hypMat_det4_of_combo hh₁_xy
        let q : GL (Fin 2) ℤ := h₁ * b⁻¹
        have hqC : q ∈ C := C.mul_mem hh₁C (C.inv_mem hbC)
        have hmul4 : 4 • q.val =
            (b.val.det * (x₁ * xb - Δ * y₁ * (k₀ : ℤ))) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
            (b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ))) • hypMat u v w := by
          calc 4 • q.val = (2 • h₁.val) * (2 • b⁻¹.val) := by
                rw [Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
            _ = (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y₁ • hypMat u v w) *
                  ((b.val.det * xb) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
                    (-b.val.det * (k₀ : ℤ)) • hypMat u v w) := by rw [hh₁_xy, hbinv_xy]
            _ = _ := by rw [hypMat_mul_combo]; dsimp [Δ]; congr 2 <;> ring
        have f0 := congrFun (congrFun hmul4 0) 0
        have f1 := congrFun (congrFun hmul4 1) 1
        have f2 := congrFun (congrFun hmul4 0) 1
        have f3 := congrFun (congrFun hmul4 1) 0
        simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01, of2_10, of2_11,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
          zero_add] at f0 f1 f2 f3
        obtain ⟨xq₀, yq₀, hq_raw, _⟩ := hcoords q hqC
        have h2 : 2 • (2 • q.val) = 4 • q.val := by rw [smul_smul]; norm_num
        rw [hq_raw, smul_add, ← Nat.cast_smul_eq_nsmul ℤ 2 (xq₀ • 1),
          ← Nat.cast_smul_eq_nsmul ℤ 2 (yq₀ • hypMat u v w), smul_smul, smul_smul] at h2
        have e0 := congrFun (congrFun h2 0) 0
        have e1 := congrFun (congrFun h2 1) 1
        have e2 := congrFun (congrFun h2 0) 1
        have e3 := congrFun (congrFun h2 1) 0
        simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01, of2_10, of2_11,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
          zero_add] at e0 e1 e2 e3
        have hdiv_x : (2 : ℤ) ∣ b.val.det * (x₁ * xb - Δ * y₁ * (k₀ : ℤ)) :=
          ⟨xq₀, by linarith [e0, e1, f0, f1]⟩
        have hdiv_y : (2 : ℤ) ∣ b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ)) := by
          have hyu : (2 * yq₀ - b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ))) * u = 0 := by
            linarith [e0, f0, hdiv_x.choose_spec]
          have hyv : (2 * yq₀ - b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ))) * v = 0 := by
            linarith [e2, f2]
          have hyw : (2 * yq₀ - b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ))) * w = 0 := by
            linarith [e3, f3]
          by_cases hdiff0 : 2 * yq₀ - b.val.det * (xb * y₁ - x₁ * (k₀ : ℤ)) = 0
          · exact ⟨yq₀, by linarith⟩
          · exfalso
            have hu0 : u = 0 := (mul_eq_zero.mp hyu).resolve_left hdiff0
            have hv0 : v = 0 := (mul_eq_zero.mp hyv).resolve_left hdiff0
            have hw0 : w = 0 := (mul_eq_zero.mp hyw).resolve_left hdiff0
            dsimp [Δ] at hΔ_pos; rw [hu0, hv0, hw0] at hΔ_pos; simp at hΔ_pos
        by_cases hy₁_eq_k₀ : y₁ = (k₀ : ℤ)
        · subst hy₁_eq_k₀
          have hxb_le : xb ≤ x₁ := hmin_xb h₁ hh₁C x₁ (k₀ : ℤ) hh₁_xy hx₁_pos rfl
          by_cases hx_eq : x₁ = xb
          · subst hx_eq
            have hsame : 2 • h₁.val = 2 • b.val := hh₁_xy.trans hb_xy.symm
            have hh₁_b : h₁ = b := by
              have e00 := congrFun (congrFun hsame 0) 0; have e01 := congrFun (congrFun hsame 0) 1
              have e10 := congrFun (congrFun hsame 1) 0; have e11 := congrFun (congrFun hsame 1) 1
              simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at e00 e01 e10 e11
              apply Units.ext; exact mat2_ext (by omega) (by omega) (by omega) (by omega)
            exact ⟨1, Or.inl (hh₁_b.trans (zpow_one b).symm)⟩
          · have hx_lt : xb < x₁ := lt_of_le_of_ne hxb_le (Ne.symm hx_eq)
            have hdiff_sq : (x₁ - xb) * (x₁ + xb) = 4 * (h₁.val.det - b.val.det) := by
              linear_combination hdet4₁ - hb_det4
            have hdet_diff_le : 4 * (h₁.val.det - b.val.det) ≤ 8 := by
              rcases det_val_eq_one_or_neg_one h₁ with h1 | h1 <;>
                rcases det_val_eq_one_or_neg_one b with h2 | h2 <;> omega
            have hsum_ge3 : 3 ≤ x₁ + xb := by omega
            have hdiff_le2 : x₁ - xb ≤ 2 := by
              nlinarith only [hdiff_sq, hdet_diff_le, hsum_ge3, hx_lt]
            by_cases hdiff1 : x₁ - xb = 1
            · have hstep1 : ∃ xq yq : ℤ,
                  2 • q.val = xq • (1 : Matrix (Fin 2) (Fin 2) ℤ) + yq • hypMat u v w ∧
                  yq.natAbs < (k₀ : ℤ).natAbs := by
                have hyq_eq : (xb * (k₀ : ℤ) - x₁ * (k₀ : ℤ)) = -(k₀ : ℤ) := by
                  linear_combination -(k₀ : ℤ) * hdiff1
                have h2_dvd_k : (2 : ℤ) ∣ (k₀ : ℤ) := by
                  rw [hyq_eq] at hdiv_y
                  rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
                  · rw [hd1, one_mul] at hdiv_y; exact dvd_neg.mp hdiv_y
                  · rw [hdm1] at hdiv_y
                    obtain ⟨r, hr⟩ := hdiv_y
                    simp only [neg_mul, one_mul, neg_neg] at hr
                    exact ⟨r, hr⟩
                obtain ⟨k₁, hk₁⟩ := h2_dvd_k
                have hk₁_pos : 0 < k₁ := by omega
                refine ⟨b.val.det * ((x₁ * xb - Δ * (k₀ : ℤ) * (k₀ : ℤ)) / 2),
                  b.val.det * (-k₁), ?_, ?_⟩
                · obtain ⟨qx, hqx⟩ := hdiv_x
                  rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
                  · rw [hd1, one_mul] at hqx
                    have hdiv_qx : (x₁ * xb - Δ * (k₀ : ℤ) * (k₀ : ℤ)) / 2 = qx := by
                      rw [hqx]; exact Int.mul_ediv_cancel_left qx (by decide)
                    rw [hd1, one_mul, hdiv_qx]
                    rw [hd1, one_mul, hqx, hyq_eq, hk₁] at f0 f1
                    rw [hd1, one_mul, hyq_eq, hk₁] at f2 f3
                    apply mat2_ext <;>
                      simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01,
                        of2_10, of2_11, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
                        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
                        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> linarith
                  · have hdiv_x' : (2 : ℤ) ∣ x₁ * xb - Δ * (k₀ : ℤ) * (k₀ : ℤ) := by
                      rw [hdm1] at hqx; exact ⟨-qx, by linarith⟩
                    obtain ⟨qx', hqx'⟩ := hdiv_x'
                    have hdiv_qx : (x₁ * xb - Δ * (k₀ : ℤ) * (k₀ : ℤ)) / 2 = qx' := by
                      rw [hqx']; exact Int.mul_ediv_cancel_left qx' (by decide)
                    rw [hdm1, hdiv_qx]
                    rw [hdm1, hqx', hyq_eq, hk₁] at f0 f1
                    rw [hdm1, hyq_eq, hk₁] at f2 f3
                    apply mat2_ext <;>
                      simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01,
                        of2_10, of2_11, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
                        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
                        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> linarith
                · have hk₁_neg : (-k₁).natAbs = k₁.natAbs := Int.natAbs_neg k₁
                  rcases det_val_eq_one_or_neg_one b with hd1 | hdm1
                  · rw [hd1, one_mul, hk₁_neg]; omega
                  · rw [hdm1, neg_mul, one_mul, neg_neg]; omega
              obtain ⟨xq, yq, hq_xy, hyq_lt⟩ := hstep1
              obtain ⟨m, hm⟩ := ih q hqC xq yq hq_xy (by omega)
              refine ⟨m + 1, ?_⟩; have hq_eq : h₁ = q * b := by dsimp [q]; group
              rcases hm with hqm | hqm
              · left; rw [hq_eq, hqm, zpow_add_one]
              · right; rw [hq_eq, hqm, neg_mul, zpow_add_one]
            · have hdiff2 : x₁ - xb = 2 := by omega
              have hsum_le4 : x₁ + xb ≤ 4 := by nlinarith only [hdiff_sq, hdet_diff_le, hdiff2]
              have hxb1 : xb = 1 := by omega
              have hx₁3 : x₁ = 3 := by omega
              have hdet_b_m1 : b.val.det = -1 := by
                rcases det_val_eq_one_or_neg_one b with h2 | h2
                · exfalso; rw [h2] at hdiff_sq; nlinarith only [hdiff_sq, hdiff2, hsum_ge3,
                    show h₁.val.det ≤ 1 by rcases det_val_eq_one_or_neg_one h₁ with h | h <;> omega]
                · exact h2
              have hΔk : Δ * (k₀ : ℤ) ^ 2 = 5 := by rw [hxb1, hdet_b_m1] at hb_det4; linarith
              have hk1 : (k₀ : ℤ) = 1 := by
                have hk_pos : (1 : ℤ) ≤ (k₀ : ℤ) := by omega
                have hΔ_ge1 : (1 : ℤ) ≤ Δ := by omega
                have hk_le5 : (k₀ : ℤ) ^ 2 ≤ 5 := by
                  nlinarith only [hΔk, hΔ_ge1, sq_nonneg (k₀ : ℤ)]
                have hk_le2 : (k₀ : ℤ) ≤ 2 := by nlinarith only [hk_le5]
                rcases (by omega : (k₀ : ℤ) = 1 ∨ (k₀ : ℤ) = 2) with hk1 | hk2
                · exact hk1
                · rw [hk2] at hΔk; omega
              have hΔ5 : Δ = 5 := by rw [hk1, one_pow, mul_one] at hΔk; exact hΔk
              have hq_eq_b : q = b := by
                rw [hdet_b_m1, hxb1, hx₁3, hk1, hΔ5] at f0 f1
                rw [hdet_b_m1, hxb1, hx₁3, hk1] at f2 f3
                have hb0 := congrFun (congrFun hb_xy 0) 0
                have hb1 := congrFun (congrFun hb_xy 1) 1
                have hb2 := congrFun (congrFun hb_xy 0) 1
                have hb3 := congrFun (congrFun hb_xy 1) 0
                simp only [hypMat, Matrix.add_apply, Matrix.smul_apply, of2_00, of2_01, of2_10,
                  of2_11, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Matrix.one_apply_eq,
                  Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
                  Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), hk1] at hb0 hb1 hb2 hb3
                apply Units.ext; apply mat2_ext <;> omega
              refine ⟨2, Or.inl ?_⟩
              calc h₁ = q * b := by dsimp [q]; group
                _ = b * b := by rw [hq_eq_b]
                _ = b ^ (2 : ℤ) := (zpow_two b).symm
        · have hk_lt : (k₀ : ℤ) < y₁ := by omega
          obtain ⟨xq, yq, hq_xy, hyq_lt⟩ := hyperbolic_peel_step hk₀_pos hxb_pos
            hx₁_pos hy₁_pos hk_lt hb_det4 hh₁_xy hdet4₁ hbinv_xy hdiv_x hdiv_y
          obtain ⟨m, hm⟩ := ih q hqC xq yq hq_xy (by omega)
          refine ⟨m + 1, ?_⟩; have hq_eq : h₁ = q * b := by dsimp [q]; group
          rcases hm with hqm | hqm
          · left; rw [hq_eq, hqm, zpow_add_one]
          · right; rw [hq_eq, hqm, neg_mul, zpow_add_one]
  refine ⟨b, orderOf_eq_zero_of_pow_mem_pm_zpow hg0 (by
      obtain ⟨xg, yg, hxyg, _⟩ := hcoords g hgC; exact hgen yg.natAbs g hgC xg yg hxyg le_rfl), ?_⟩
  ext h; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]; constructor
  · intro hhC; obtain ⟨xh, yh, hxyh, _⟩ := hcoords h hhC
    exact hgen yh.natAbs h hhC xh yh hxyh le_rfl
  · rintro ⟨m, rfl | rfl⟩
    exacts [Subgroup.zpow_mem C hbC m, hneg_mem_C _ (Subgroup.zpow_mem C hbC m)]

/-- Centralizer of an infinite-order element `g : GL (Fin 2) ℤ` has the form
`{± b ^ m | m : ℤ}` for some infinite-order element `b : GL (Fin 2) ℤ`. -/
theorem exists_orderOf_eq_zero_centralizer_eq {g : GL (Fin 2) ℤ} (hg0 : orderOf g = 0) :
    ∃ b : GL (Fin 2) ℤ, orderOf b = 0 ∧
      (Subgroup.centralizer ({g} : Set (GL (Fin 2) ℤ)) : Set (GL (Fin 2) ℤ)) =
        {h | ∃ m : ℤ, h = b ^ m ∨ h = -(b ^ m)} := by
  by_cases hdiscr : matDiscr g.val = 0
  · exact parabolic_centralizer_generator hg0 hdiscr
  · exact hyperbolic_centralizer_generator hg0 hdiscr

end Centralizers
end Matrix.GeneralLinearGroup
