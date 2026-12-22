module

public import PaperLib.NumberTheory.GaussSum.Basic
public import TauCeti.NumberTheory.DedekindSum

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity

/-!
# Shifted Index-2 Gauss Sums, Dedekind Phases, and Jacobi-Kloosterman Sums

This module defines the normalized index-$2$ shifted Gauss sum `GaussSum.shiftedGaussSum`, its
antisymmetrized difference `GaussSum.shiftedGaussDiff`, the Dedekind-Kronecker phase
`GaussSum.dedekindPhaseTerm`, the Jacobi-Kloosterman sums `GaussSum.jacobiKloostermanSum` and
`GaussSum.indexTwoJacobiKloostermanSum`, and `GaussSum.etaInvCubeKloostermanSum`, and proves parity
vanishing, cusp periodicity, modular-inverse invariance, Dedekind reciprocity of $g_0$, shifted
Gauss decomposition of $K_c^{(2)}$, and uniform $O(c^{3/2})$ Weyl squaring norm bounds.

## Main declarations

- `GaussSum.shiftedGaussSum`, `GaussSum.shiftedGaussDiff`, `GaussSum.dedekindPhaseTerm`,
  `GaussSum.jacobiKloostermanSum`, `GaussSum.indexTwoJacobiKloostermanSum`,
  `GaussSum.etaInvCubeKloostermanSum`: index-$2$ shifted Gauss sums, Dedekind phase, and
  Jacobi-Kloosterman / $\eta^{-3}$-Kloosterman sums.
- `GaussSum.shiftedGaussDiff_eq_zero_of_even`, `GaussSum.shiftedGaussDiff_one_left`,
  `GaussSum.dedekindPhaseTerm_congr_inv`, `GaussSum.dedekindPhaseTerm_reciprocity`: invariance and
  Dedekind reciprocity of $F$ and $g_0$.
- `GaussSum.indexTwoJacobiKloostermanSum_zero_one_eq_of_inv`,
  `GaussSum.indexTwoJacobiKloostermanSum_sub_neg_eq_of_inv`, `GaussSum.norm_sq_genQuadGaussSum_le`,
  `GaussSum.norm_jacobiKloostermanSum_le`: shifted Gauss decomposition and Weyl norm bounds.
-/

@[expose] public section

namespace GaussSum

open Complex Finset
open scoped Real

section Definitions
/-- Normalized index-$2$ shifted Gauss sum $f(c, a, r) = e_{4c}(-r) G(2a, a - r, c) / \sqrt{c}$. -/
noncomputable def shiftedGaussSum (c : ℕ) (a r : ℤ) : ℂ :=
  modAddExp (4 * (c : ℤ)) (-r) / (Real.sqrt c : ℂ) * genQuadGaussSum (2 * a) (a - r) (c : ℤ)

/-- Defining formula for `GaussSum.shiftedGaussSum`. -/
theorem shiftedGaussSum_def (c : ℕ) (a r : ℤ) : shiftedGaussSum c a r = modAddExp (4 * (c : ℤ))
    (-r) / (Real.sqrt c : ℂ) * genQuadGaussSum (2 * a) (a - r) (c : ℤ) := rfl

/-- At modulus $c = 0$, $f(0, a, r) = 0$. -/
@[simp, grind =] theorem shiftedGaussSum_zero_left (a r : ℤ) : shiftedGaussSum 0 a r = 0 := by
  simp [shiftedGaussSum]

/-- Antisymmetrized shifted Gauss sum difference $F(c, a, r) := f(c, a, r) - f(c, a, -r)$. -/
noncomputable def shiftedGaussDiff (c : ℕ) (a r : ℤ) : ℂ :=
  shiftedGaussSum c a r - shiftedGaussSum c a (-r)

/-- Defining formula for `GaussSum.shiftedGaussDiff`. -/
theorem shiftedGaussDiff_def (c : ℕ) (a r : ℤ) :
    shiftedGaussDiff c a r = shiftedGaussSum c a r - shiftedGaussSum c a (-r) := rfl

/-- At modulus $c = 0$, $F(0, a, r) = 0$. -/
@[simp, grind =] theorem shiftedGaussDiff_zero_left (a r : ℤ) : shiftedGaussDiff 0 a r = 0 := by
  simp [shiftedGaussDiff]

/-- Index-$2$ Dedekind-Kronecker phase $g_0(c, a, d, r)$. -/
noncomputable def dedekindPhaseTerm (c : ℕ) (a d r : ℤ) : ℂ :=
  I * (TauCeti.kroneckerSym (-4) r : ℂ) * modAddExp (8 * (c : ℤ)) (d * (1 - r ^ 2)) *
    exp (-3 * π * I * (TauCeti.dedekindSum a (c : ℤ) : ℂ))

/-- Defining formula for `GaussSum.dedekindPhaseTerm`. -/
theorem dedekindPhaseTerm_def (c : ℕ) (a d r : ℤ) : dedekindPhaseTerm c a d r =
    I * (TauCeti.kroneckerSym (-4) r : ℂ) * modAddExp (8 * (c : ℤ)) (d * (1 - r ^ 2)) *
      exp (-3 * π * I * (TauCeti.dedekindSum a (c : ℤ) : ℂ)) := rfl

/-- Modulo-$4$ evaluation of $\left(\frac{-4}{r}\right)$ ($0$ for even $r$, $\pm 1$ for odd $r$). -/
theorem kroneckerSym_neg_four_left (r : ℤ) :
    TauCeti.kroneckerSym (-4) r = if 2 ∣ r then 0 else if r % 4 = 1 then 1 else -1 := by
  by_cases hr2 : 2 ∣ r
  · rw [ite_eq_left hr2]; exact TauCeti.kroneckerSym_eq_zero_iff.mpr fun h ↦ by
      have hdvd := h ▸ Int.dvd_gcd (show (2 : ℤ) ∣ -4 from ⟨-2, by ring⟩) hr2; norm_num at hdvd
  · have hodd : Odd r := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hr2)
    rw [ite_eq_right hr2, show (-4 : ℤ) = -1 * 2 ^ 2 by ring,
      TauCeti.kroneckerSym_mul_sq two_ne_zero (by
        rw [Int.gcd_eq_natAbs_gcd_natAbs, show (2 : ℤ).natAbs = 2 from rfl,
          ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_left]; exact Int.natAbs_odd.mpr hodd),
      TauCeti.kroneckerSym_neg_one_left_of_odd hodd, ZMod.χ₄_int_eq_if_mod_four,
      ite_eq_right (Int.dvd_iff_emod_eq_zero.not.mp hr2)]

/-- For every odd integer $r \in \mathbb{Z}$, $8$ divides $1 - r^2$. -/
theorem eight_dvd_one_sub_sq_of_odd {r : ℤ} (hr : Odd r) : 8 ∣ 1 - r ^ 2 := by
  obtain ⟨k, rfl⟩ := hr; rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨-2 * m ^ 2 - m, by ring⟩
  · exact ⟨-2 * m ^ 2 - 3 * m - 1, by ring⟩

/-- When $r$ is odd and $c > 0$, $e_{8 c}(d(1 - r^2)) = e_c(d((1 - r^2) / 8))$. -/
theorem modAddExp_eight_mul_one_sub_sq {c : ℕ} (hc : 0 < c) (d : ℤ) {r : ℤ} (hr : Odd r) :
    modAddExp (8 * (c : ℤ)) (d * (1 - r ^ 2)) = modAddExp (c : ℤ) (d * ((1 - r ^ 2) / 8)) := by
  obtain ⟨k, hk⟩ := eight_dvd_one_sub_sq_of_odd hr
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [hk, Int.mul_ediv_cancel_left k (by decide : (8 : ℤ) ≠ 0), modAddExp_def, modAddExp_def]
  congr 1; push_cast; field_simp

/-- Index-$m$ Jacobi-Kloosterman sum $K_c^{(m)}(n, r, n', r'; \psi)$ via Bézout inverse `gcdA`. -/
noncomputable def jacobiKloostermanSum (m : ℤ) (c : ℕ) (n r n' r' : ℤ) (ψ : ℤ → ℂ) : ℂ :=
  modAddExp (2 * m * (c : ℤ)) (-r * r') * ∑ d ∈ (range c).filter (·.Coprime c), ψ (d : ℤ) *
    ∑ l ∈ range c, modAddExp (c : ℤ) (m * d.gcdA c * (l : ℤ) ^ 2 + n' * (d : ℤ) - r' * (l : ℤ) +
      d.gcdA c * n + d.gcdA c * r * (l : ℤ))

/-- Defining formula for `GaussSum.jacobiKloostermanSum`. -/
theorem jacobiKloostermanSum_def (m : ℤ) (c : ℕ) (n r n' r' : ℤ) (ψ : ℤ → ℂ) :
    jacobiKloostermanSum m c n r n' r' ψ = modAddExp (2 * m * (c : ℤ)) (-r * r') *
      ∑ d ∈ (range c).filter (·.Coprime c), ψ (d : ℤ) * ∑ l ∈ range c, modAddExp (c : ℤ)
        (m * d.gcdA c * (l : ℤ) ^ 2 + n' * (d : ℤ) - r' * (l : ℤ) + d.gcdA c * n +
          d.gcdA c * r * (l : ℤ)) := rfl

/-- At modulus $c = 0$, $K_0^{(m)}(n, r, n', r'; \psi) = 0$. -/
@[simp, grind =] theorem jacobiKloostermanSum_zero_modulus (m n r n' r' : ℤ) (ψ : ℤ → ℂ) :
    jacobiKloostermanSum m 0 n r n' r' ψ = 0 := by simp [jacobiKloostermanSum]

/-- Independence of `GaussSum.jacobiKloostermanSum` from the choice of modular inverse `dbar`. -/
theorem jacobiKloostermanSum_eq_of_forall_inv (m : ℤ) (c : ℕ) (n r n' r' : ℤ) (ψ : ℤ → ℂ)
    (dbar : ℕ → ℤ)
    (hdbar : ∀ d ∈ (range c).filter (·.Coprime c), (d : ℤ) * dbar d ≡ 1 [ZMOD (c : ℤ)]) :
    modAddExp (2 * m * (c : ℤ)) (-r * r') * ∑ d ∈ (range c).filter (·.Coprime c), ψ (d : ℤ) *
      ∑ l ∈ range c, modAddExp (c : ℤ) (m * dbar d * (l : ℤ) ^ 2 + n' * (d : ℤ) - r' * (l : ℤ) +
        dbar d * n + dbar d * r * (l : ℤ)) = jacobiKloostermanSum m c n r n' r' ψ := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [jacobiKloostermanSum]
  have hcZ : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  rw [jacobiKloostermanSum]
  refine congrArg (modAddExp (2 * m * (c : ℤ)) (-r * r') * ·) (sum_congr rfl fun d hd ↦ ?_)
  have hcop : d.Coprime c := (mem_filter.mp hd).2
  have hmul : (d : ℤ) * dbar d ≡ (d : ℤ) * d.gcdA c [ZMOD (c : ℤ)] :=
    (hdbar d hd).trans (by simpa [hcop.gcd_eq_one] using (Int.gcd_a_modEq d c).symm)
  obtain ⟨k, hk⟩ : (c : ℤ) ∣ dbar d - d.gcdA c :=
    (Nat.Coprime.isCoprime hcop.symm).dvd_of_dvd_mul_left (by simpa [mul_sub] using hmul.symm.dvd)
  exact congrArg (ψ (d : ℤ) * ·) (sum_congr rfl fun l _ ↦ modAddExp_congr hcZ (Int.modEq_iff_dvd.mpr
    ⟨-k * (m * (l : ℤ) ^ 2 + n + r * (l : ℤ)),
      by linear_combination -(m * (l : ℤ) ^ 2 + n + r * (l : ℤ)) * hk⟩))

/-- Index-$2$ Jacobi-Kloosterman sum $K_c^{(2)}(n, r, n', r'; \psi)$ modulo $c \in \mathbb{N}$. -/
noncomputable def indexTwoJacobiKloostermanSum (c : ℕ) (n r n' r' : ℤ) (ψ : ℤ → ℂ) : ℂ :=
  jacobiKloostermanSum 2 c n r n' r' ψ

/-- Defining formula for `GaussSum.indexTwoJacobiKloostermanSum`. -/
theorem indexTwoJacobiKloostermanSum_def (c : ℕ) (n r n' r' : ℤ) (ψ : ℤ → ℂ) :
    indexTwoJacobiKloostermanSum c n r n' r' ψ = jacobiKloostermanSum 2 c n r n' r' ψ := rfl

/-- At modulus $c = 0$, $K_0^{(2)}(n, r, n', r'; \psi) = 0$. -/
@[simp, grind =] theorem indexTwoJacobiKloostermanSum_zero_left (n r n' r' : ℤ) (ψ : ℤ → ℂ) :
    indexTwoJacobiKloostermanSum 0 n r n' r' ψ = 0 := by simp [indexTwoJacobiKloostermanSum]

/-- Dedekind-$\eta^{-3}$ twisted Kloosterman sum $S_{\eta^{-3}}(k, c; \psi)$. -/
noncomputable def etaInvCubeKloostermanSum (k : ℤ) (c : ℕ) (ψ : ℤ → ℂ) : ℂ :=
  ∑ d ∈ (range c).filter (·.Coprime c),
    exp (-3 * π * I * (TauCeti.dedekindSum (d : ℤ) (c : ℤ) : ℂ)) *
      ψ (d : ℤ) * modAddExp (c : ℤ) (k * (d : ℤ))

/-- Defining formula for `GaussSum.etaInvCubeKloostermanSum`. -/
theorem etaInvCubeKloostermanSum_def (k : ℤ) (c : ℕ) (ψ : ℤ → ℂ) :
    etaInvCubeKloostermanSum k c ψ = ∑ d ∈ (range c).filter (·.Coprime c),
      exp (-3 * π * I * (TauCeti.dedekindSum (d : ℤ) (c : ℤ) : ℂ)) * ψ (d : ℤ) *
        modAddExp (c : ℤ) (k * (d : ℤ)) := rfl

/-- At modulus $c = 0$, $S_{\eta^{-3}}(k, 0; \psi) = 0$. -/
@[simp, grind =] theorem etaInvCubeKloostermanSum_zero_modulus (k : ℤ) (ψ : ℤ → ℂ) :
    etaInvCubeKloostermanSum k 0 ψ = 0 := by simp [etaInvCubeKloostermanSum]
end Definitions

section InvarianceAndReciprocity
private lemma kroneckerSym_neg_four_neg_right (r : ℤ) :
    TauCeti.kroneckerSym (-4) (-r) = -TauCeti.kroneckerSym (-4) r := by
  rw [kroneckerSym_neg_four_left, kroneckerSym_neg_four_left]
  by_cases hr2 : 2 ∣ r
  · rw [ite_eq_left (dvd_neg.mpr hr2), ite_eq_left hr2, neg_zero]
  · rw [ite_eq_right (mt dvd_neg.mp hr2), ite_eq_right hr2]; split_ifs with h1 h2 h2 <;> omega

/-- Antisymmetry of `GaussSum.shiftedGaussDiff`: $F(c, a, -r) = -F(c, a, r)$. -/
theorem shiftedGaussDiff_neg_right (c : ℕ) (a r : ℤ) :
    shiftedGaussDiff c a (-r) = -shiftedGaussDiff c a r := by
  simp only [shiftedGaussDiff, neg_neg, neg_sub]

/-- Antisymmetry of `GaussSum.dedekindPhaseTerm` in $r$: $g_0(c, a, d, -r) = -g_0(c, a, d, r)$. -/
theorem dedekindPhaseTerm_neg_right (c : ℕ) (a d r : ℤ) :
    dedekindPhaseTerm c a d (-r) = -dedekindPhaseTerm c a d r := by
  simp only [dedekindPhaseTerm, kroneckerSym_neg_four_neg_right, neg_sq, Int.cast_neg]; ring

/-- Vanishing of `GaussSum.dedekindPhaseTerm` at even $r$: if $2 \mid r$, $g_0(c, a, d, r) = 0$. -/
theorem dedekindPhaseTerm_of_even (c : ℕ) (a d : ℤ) {r : ℤ} (hr : 2 ∣ r) :
    dedekindPhaseTerm c a d r = 0 := by simp [dedekindPhaseTerm, kroneckerSym_neg_four_left, hr]

/-- Vanishing of `GaussSum.shiftedGaussDiff` at even $r$ for coprime $(|a|, c)$ with $c > 0$. -/
theorem shiftedGaussDiff_eq_zero_of_even {c : ℕ} (hc : 0 < c) {a : ℤ}
    (ha : Nat.Coprime a.natAbs c) {r : ℤ} (hr : 2 ∣ r) : shiftedGaussDiff c a r = 0 := by
  have hcZ : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  obtain ⟨r₀, rfl⟩ := hr
  by_cases hc2 : 2 ∣ c
  · have ha_odd : Odd a := Int.natAbs_odd.mp (Nat.coprime_two_right.mp (ha.coprime_dvd_right hc2))
    have hvan (b : ℤ) (hb : Odd b) : genQuadGaussSum (2 * a) b (c : ℤ) = 0 := by
      by_cases hc4 : 4 ∣ (c : ℤ)
      · exact genQuadGaussSum_eq_zero_of_four_dvd_of_odd hcZ hc4 hb
      · exact genQuadGaussSum_eq_zero_of_not_dvd hcZ fun hdvd ↦ Int.not_even_iff_odd.mpr hb
          (even_iff_two_dvd.mpr ((Int.natCast_dvd_natCast.mpr
            (Nat.dvd_gcd ⟨a.natAbs, by rw [Int.natAbs_mul]; rfl⟩ hc2)).trans hdvd))
    rw [shiftedGaussDiff, shiftedGaussSum, shiftedGaussSum,
      hvan _ (ha_odd.sub_even (even_two_mul r₀)),
      hvan _ (by rw [sub_neg_eq_add]; exact ha_odd.add_even (even_two_mul r₀)),
      mul_zero, mul_zero, sub_zero]
  · have : NeZero c := ⟨hc.ne'⟩
    set abar : ℤ := a * (a.natAbs.gcdA c : ℤ) ^ 2
    have hbez := Nat.gcd_eq_gcd_ab a.natAbs c; rw [ha.gcd_eq_one, Nat.cast_one] at hbez
    have hsq : a ^ 2 = (a.natAbs : ℤ) ^ 2 := (Int.natAbs_sq a).symm
    have habar_mod : a * abar ≡ 1 [ZMOD (c : ℤ)] := Int.modEq_iff_dvd.mpr
      ⟨a.natAbs.gcdB c * (2 - (c : ℤ) * a.natAbs.gcdB c), by
        dsimp only [abar]; linear_combination -(a.natAbs.gcdA c : ℤ) ^ 2 * hsq +
          ((a.natAbs : ℤ) * a.natAbs.gcdA c + 1 - (c : ℤ) * a.natAbs.gcdB c) * hbez⟩
    have ha_inv : (a : ZMod c) * (abar : ZMod c) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ c).mpr habar_mod
    set s : ZMod c := (r₀ : ZMod c) * (abar : ZMod c)
    have hgauss : genQuadGaussSum (2 * a) (a - 2 * r₀) (c : ℤ) =
        modAddExp (c : ℤ) r₀ * genQuadGaussSum (2 * a) (a + 2 * r₀) (c : ℤ) := by
      rw [genQuadGaussSum_natCast_eq_sum_zmod, genQuadGaussSum_natCast_eq_sum_zmod,
        modAddExp_natCast_eq_stdAddChar, mul_sum, ← Equiv.sum_comp (Equiv.addRight s)]
      refine Fintype.sum_congr _ _ fun x ↦ ?_
      have hpoly : ((2 * a : ℤ) : ZMod c) * (x + s) ^ 2 + ((a - 2 * r₀ : ℤ) : ZMod c) * (x + s) =
          (r₀ : ZMod c) +
            (((2 * a : ℤ) : ZMod c) * x ^ 2 + ((a + 2 * r₀ : ℤ) : ZMod c) * x) := by
        dsimp only [s]; push_cast; linear_combination
          (4 * (r₀ : ZMod c) * x + 2 * (r₀ : ZMod c) ^ 2 * (abar : ZMod c) + (r₀ : ZMod c)) * ha_inv
      simp only [Equiv.coe_addRight, hpoly, AddChar.map_add_eq_mul]
    have hexp : modAddExp (4 * (c : ℤ)) (-(2 * r₀)) * modAddExp (c : ℤ) r₀ =
        modAddExp (4 * (c : ℤ)) (2 * r₀) := by
      have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      rw [modAddExp_def, modAddExp_def, modAddExp_def, ← exp_add]; congr 1; push_cast
      field_simp; ring
    rw [shiftedGaussDiff, shiftedGaussSum, shiftedGaussSum, neg_neg, sub_neg_eq_add, hgauss]
    linear_combination (genQuadGaussSum (2 * a) (a + 2 * r₀) (c : ℤ) / (Real.sqrt c : ℂ)) * hexp

/-- At modulus $c = 1$, $F(1, a, r) = e_4(-r) - e_4(r)$. -/
theorem shiftedGaussDiff_one_left_eq_sub (a r : ℤ) :
    shiftedGaussDiff 1 a r = modAddExp 4 (-r) - modAddExp 4 r := by
  simp [shiftedGaussDiff, shiftedGaussSum]

/-- At modulus $c = 1$, $F(1, a, r) = -2 i \left(\frac{-4}{r}\right)$. -/
theorem shiftedGaussDiff_one_left_eq_kroneckerSym (a r : ℤ) :
    shiftedGaussDiff 1 a r = -2 * I * (TauCeti.kroneckerSym (-4) r : ℂ) := by
  rw [shiftedGaussDiff_one_left_eq_sub, kroneckerSym_neg_four_left]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, r = r % 4 + q * 4 := ⟨r / 4, by omega⟩
  have h4 : (4 : ℤ) ≠ 0 := by decide
  rw [modAddExp_congr h4 (show -r ≡ -(r % 4) [ZMOD 4] from Int.modEq_iff_dvd.mpr ⟨q, by omega⟩),
    modAddExp_congr h4 (show r ≡ r % 4 [ZMOD 4] from Int.modEq_iff_dvd.mpr ⟨-q, by omega⟩)]
  have := Int.emod_nonneg r h4; have := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 4)
  have hpos1 : modAddExp 4 1 = I := by
    rw [modAddExp_def, show 2 * π * I * ((1 : ℤ) : ℂ) / ((4 : ℤ) : ℂ) = π / 2 * I by
      push_cast; ring, exp_pi_div_two_mul_I]
  have hneg1 : modAddExp 4 (-1) = -I := by rw [modAddExp_neg_right 4 1, hpos1, inv_I]
  rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with h0 | h1 | h2 | h3
  · rw [h0, ite_eq_left (by omega : 2 ∣ r)]; simp
  · rw [h1, ite_eq_right (by omega : ¬ 2 ∣ r), ite_eq_left rfl, hneg1, hpos1]; push_cast; ring
  · rw [h2, ite_eq_left (by omega : 2 ∣ r), modAddExp_def, modAddExp_def,
      show 2 * π * I * ((-2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ) = -(π * I) by push_cast; ring,
      show 2 * π * I * ((2 : ℤ) : ℂ) / ((4 : ℤ) : ℂ) = π * I by push_cast; ring,
      exp_neg, exp_pi_mul_I]; norm_num
  · rw [h3, ite_eq_right (by omega : ¬ 2 ∣ r), ite_eq_right (by decide : (3 : ℤ) ≠ 1),
      show modAddExp 4 (-3) = modAddExp 4 1 by simpa using modAddExp_add_mul h4 1 (-1),
      show modAddExp 4 3 = modAddExp 4 (-1) by simpa using modAddExp_add_mul h4 (-1) 1,
      hpos1, hneg1]; push_cast; ring

/-- Base evaluation at modulus $c = 1$: $F(1, a, r) = -2\,g_0(1, a, d, r)$. -/
theorem shiftedGaussDiff_one_left (a d r : ℤ) :
    shiftedGaussDiff 1 a r = -2 * dedekindPhaseTerm 1 a d r := by
  rw [shiftedGaussDiff_one_left_eq_kroneckerSym, dedekindPhaseTerm]
  simp only [Nat.cast_one, TauCeti.dedekindSum_one_right, Rat.cast_zero,
    mul_zero, exp_zero, mul_one]
  by_cases hr2 : 2 ∣ r
  · rw [kroneckerSym_neg_four_left, ite_eq_left hr2]; simp
  · have hodd : Odd r := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hr2)
    have h8 := modAddExp_eight_mul_one_sub_sq zero_lt_one d hodd
    simp only [Nat.cast_one, mul_one] at h8
    rw [h8, show modAddExp 1 (d * ((1 - r ^ 2) / 8)) = 1 by
      simpa using modAddExp_add_mul one_ne_zero 0 (d * ((1 - r ^ 2) / 8))]; ring

/-- Cusp translation invariance of `GaussSum.shiftedGaussSum`: $f(c, a + q c, r) = f(c, a, r)$. -/
@[simp, grind =] theorem shiftedGaussSum_add_mul (c : ℕ) (a q r : ℤ) :
    shiftedGaussSum c (a + q * (c : ℤ)) r = shiftedGaussSum c a r := by
  rw [shiftedGaussSum, shiftedGaussSum, genQuadGaussSum_congr_coeffs (a₂ := 2 * a) (b₂ := a - r)
    (Int.modEq_iff_dvd.mpr ⟨-2 * q, by ring⟩) (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)]

/-- Cusp translation invariance of `GaussSum.shiftedGaussDiff`: $F(c, a + q c, r) = F(c, a, r)$. -/
@[simp, grind =] theorem shiftedGaussDiff_add_mul (c : ℕ) (a q r : ℤ) :
    shiftedGaussDiff c (a + q * (c : ℤ)) r = shiftedGaussDiff c a r := by
  rw [shiftedGaussDiff, shiftedGaussDiff, shiftedGaussSum_add_mul, shiftedGaussSum_add_mul]

/-- Shifting $a$ by $q c$ preserves the modular-inverse congruence $a d \equiv 1 \pmod{c}$. -/
theorem mul_modEq_one_add_mul {c : ℕ} {a d : ℤ} (q : ℤ) (had : a * d ≡ 1 [ZMOD (c : ℤ)]) :
    (a + q * (c : ℤ)) * d ≡ 1 [ZMOD (c : ℤ)] :=
  (Int.modEq_iff_dvd.mpr ⟨-q * d, by ring⟩).trans had

/-- Cusp translation invariance of `GaussSum.dedekindPhaseTerm` for $c > 0$. -/
theorem dedekindPhaseTerm_add_mul {c : ℕ} (_hc : 0 < c) (a d q r : ℤ) :
    dedekindPhaseTerm c (a + q * (c : ℤ)) d r = dedekindPhaseTerm c a d r := by
  rw [dedekindPhaseTerm, dedekindPhaseTerm, TauCeti.dedekindSum_add_mul_self]

/-- Modular-inverse congruence invariance of `GaussSum.dedekindPhaseTerm` for $c > 0$. -/
theorem dedekindPhaseTerm_congr_inv {c : ℕ} (hc : 0 < c) (a : ℤ) {d₁ d₂ : ℤ}
    (hd : d₁ ≡ d₂ [ZMOD (c : ℤ)]) (r : ℤ) :
    dedekindPhaseTerm c a d₁ r = dedekindPhaseTerm c a d₂ r := by
  by_cases hr2 : 2 ∣ r
  · rw [dedekindPhaseTerm_of_even c a d₁ hr2, dedekindPhaseTerm_of_even c a d₂ hr2]
  · have hodd : Odd r := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hr2)
    rw [dedekindPhaseTerm, dedekindPhaseTerm, modAddExp_eight_mul_one_sub_sq hc d₁ hodd,
      modAddExp_eight_mul_one_sub_sq hc d₂ hodd,
      modAddExp_congr (Nat.cast_ne_zero.mpr hc.ne') (hd.mul_right _)]

/-- Dedekind reciprocity transformation of `GaussSum.dedekindPhaseTerm` for coprime $a, c > 0$. -/
theorem dedekindPhaseTerm_reciprocity {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) {d₁ d₂ : ℤ} (hd₁ : (a : ℤ) * d₁ ≡ 1 [ZMOD (c : ℤ)])
    (hd₂ : -(c : ℤ) * d₂ ≡ 1 [ZMOD (a : ℤ)]) (r : ℤ) :
    dedekindPhaseTerm c (a : ℤ) d₁ r =
      modAddExp 8 3 * modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - (c : ℤ) ^ 2 - r ^ 2) *
        dedekindPhaseTerm a (-(c : ℤ)) d₂ r := by
  by_cases hr2 : 2 ∣ r
  · rw [dedekindPhaseTerm_of_even c (a : ℤ) d₁ hr2,
      dedekindPhaseTerm_of_even a (-(c : ℤ)) d₂ hr2, mul_zero]
  · have hodd : Odd r := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hr2)
    obtain ⟨m, hm⟩ := eight_dvd_one_sub_sq_of_odd hodd; obtain ⟨k, hk⟩ := hd₁.symm.dvd
    have hck : -(c : ℤ) * k ≡ 1 [ZMOD (a : ℤ)] := Int.modEq_iff_dvd.mpr ⟨d₁, by linarith⟩
    obtain ⟨t, ht⟩ : (a : ℤ) ∣ d₂ - k := (Nat.Coprime.isCoprime hcop).dvd_of_dvd_mul_left (by
      obtain ⟨u, hu⟩ : (a : ℤ) ∣ (-(c : ℤ)) * (d₂ - k) := by
        simpa [mul_sub] using (hck.trans hd₂.symm).dvd
      exact ⟨-u, by linarith⟩)
    have hadc : (a : ℤ) * d₁ - (c : ℤ) * d₂ = 1 - t * (a : ℤ) * (c : ℤ) := by
      linear_combination hk - (c : ℤ) * ht
    have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have hexp_d : modAddExp (8 * (c : ℤ)) (d₁ * (1 - r ^ 2)) =
        modAddExp (8 * (a : ℤ) * (c : ℤ)) (1 - r ^ 2) *
          modAddExp (8 * (a : ℤ)) (d₂ * (1 - r ^ 2)) := by
      rw [show modAddExp (8 * (c : ℤ)) (d₁ * (1 - r ^ 2)) =
            modAddExp (8 * (a : ℤ) * (c : ℤ)) ((a : ℤ) * d₁ * (1 - r ^ 2)) by
            rw [modAddExp_def, modAddExp_def]; congr 1; push_cast; field_simp,
          show modAddExp (8 * (a : ℤ)) (d₂ * (1 - r ^ 2)) =
            modAddExp (8 * (a : ℤ) * (c : ℤ)) ((c : ℤ) * d₂ * (1 - r ^ 2)) by
            rw [modAddExp_def, modAddExp_def]; congr 1; push_cast; field_simp, ← modAddExp_add]
      exact modAddExp_congr (by positivity) (Int.modEq_iff_dvd.mpr ⟨t * m, by
        linear_combination -(1 - r ^ 2) * hadc + t * (a : ℤ) * (c : ℤ) * hm⟩)
    have hrec := TauCeti.dedekindSum_add_dedekindSum (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hc)
      (Nat.Coprime.isCoprime hcop)
    have hrecC : (TauCeti.dedekindSum (a : ℤ) (c : ℤ) : ℂ) =
        (TauCeti.dedekindSum (-(c : ℤ)) (a : ℤ) : ℂ) - 1 / 4 +
          ((a : ℂ) ^ 2 + (c : ℂ) ^ 2 + 1) / (12 * (a : ℂ) * (c : ℂ)) := by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (show TauCeti.dedekindSum (a : ℤ) (c : ℤ) =
        TauCeti.dedekindSum (-(c : ℤ)) (a : ℤ) - 1 / 4 +
          ((a : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1) / (12 * (a : ℚ) * (c : ℚ)) by
        rw [TauCeti.dedekindSum_neg]; push_cast at hrec; linarith)
    have hexp_s : modAddExp (8 * (a : ℤ) * (c : ℤ)) (1 - r ^ 2) *
        exp (-3 * π * I * (TauCeti.dedekindSum (a : ℤ) (c : ℤ) : ℂ)) =
        modAddExp 8 3 * modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - (c : ℤ) ^ 2 - r ^ 2) *
          exp (-3 * π * I * (TauCeti.dedekindSum (-(c : ℤ)) (a : ℤ) : ℂ)) := by
      rw [hrecC, modAddExp_def, modAddExp_def, modAddExp_def, ← exp_add, ← exp_add, ← exp_add]
      congr 1; push_cast; field_simp; ring
    rw [dedekindPhaseTerm, dedekindPhaseTerm, hexp_d]
    linear_combination I * (TauCeti.kroneckerSym (-4) r : ℂ) *
      modAddExp (8 * (a : ℤ)) (d₂ * (1 - r ^ 2)) * hexp_s
end InvarianceAndReciprocity

section DecompositionAndNormBounds
/-- Shifted Gauss sum decomposition of $K_c^{(2)}(0, 1, n', r'; \psi)$ for any inverse `dbar`. -/
theorem indexTwoJacobiKloostermanSum_zero_one_eq_of_inv {c : ℕ} (hc : 0 < c) (n' r' : ℤ)
    (ψ : ℤ → ℂ) (dbar : ℕ → ℤ)
    (hdbar : ∀ d ∈ (range c).filter (·.Coprime c), (d : ℤ) * dbar d ≡ 1 [ZMOD (c : ℤ)]) :
    indexTwoJacobiKloostermanSum c 0 1 n' r' ψ = (Real.sqrt c : ℂ) *
      ∑ d ∈ (range c).filter (·.Coprime c),
        ψ (d : ℤ) * modAddExp (c : ℤ) (n' * (d : ℤ)) * shiftedGaussSum c (dbar d) r' := by
  have hsqrt_ne : (Real.sqrt c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [indexTwoJacobiKloostermanSum,
    ← jacobiKloostermanSum_eq_of_forall_inv 2 c 0 1 n' r' ψ dbar hdbar, mul_sum, mul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  have hinner : ∑ l ∈ range c, modAddExp (c : ℤ) (2 * dbar d * (l : ℤ) ^ 2 + n' * (d : ℤ) -
        r' * (l : ℤ) + dbar d * 0 + dbar d * 1 * (l : ℤ)) =
      modAddExp (c : ℤ) (n' * (d : ℤ)) * genQuadGaussSum (2 * dbar d) (dbar d - r') (c : ℤ) := by
    rw [genQuadGaussSum_def, Int.natAbs_natCast, mul_sum]
    exact sum_congr rfl fun l _ ↦ by rw [← modAddExp_def, ← modAddExp_add]; congr 1; ring
  rw [hinner, shiftedGaussSum, show (2 : ℤ) * 2 * (c : ℤ) = 4 * (c : ℤ) by ring,
    show -(1 : ℤ) * r' = -r' by ring]; field_simp

/-- Shifted Gauss sum decomposition of $K_c^{(2)}(0, 1, n', r'; \psi)$ for $c > 0$. -/
theorem indexTwoJacobiKloostermanSum_zero_one_eq {c : ℕ} (hc : 0 < c) (n' r' : ℤ) (ψ : ℤ → ℂ) :
    indexTwoJacobiKloostermanSum c 0 1 n' r' ψ = (Real.sqrt c : ℂ) *
      ∑ d ∈ (range c).filter (·.Coprime c),
        ψ (d : ℤ) * modAddExp (c : ℤ) (n' * (d : ℤ)) * shiftedGaussSum c (d.gcdA c) r' :=
  indexTwoJacobiKloostermanSum_zero_one_eq_of_inv hc n' r' ψ (·.gcdA c) fun d hd ↦ by
    simpa [(mem_filter.mp hd).2.gcd_eq_one] using Int.gcd_a_modEq d c

/-- Antisymmetric shifted Gauss difference decomposition of $K_c^{(2)}$ for any inverse `dbar`. -/
theorem indexTwoJacobiKloostermanSum_sub_neg_eq_of_inv {c : ℕ} (hc : 0 < c) (n' r' : ℤ)
    (ψ : ℤ → ℂ) (dbar : ℕ → ℤ)
    (hdbar : ∀ d ∈ (range c).filter (·.Coprime c), (d : ℤ) * dbar d ≡ 1 [ZMOD (c : ℤ)]) :
    (1 / (Real.sqrt c : ℂ)) * (indexTwoJacobiKloostermanSum c 0 1 n' r' ψ -
        indexTwoJacobiKloostermanSum c 0 1 n' (-r') ψ) =
      ∑ d ∈ (range c).filter (·.Coprime c),
        ψ (d : ℤ) * modAddExp (c : ℤ) (n' * (d : ℤ)) * shiftedGaussDiff c (dbar d) r' := by
  have hsqrt_ne : (Real.sqrt c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [indexTwoJacobiKloostermanSum_zero_one_eq_of_inv hc n' r' ψ dbar hdbar,
    indexTwoJacobiKloostermanSum_zero_one_eq_of_inv hc n' (-r') ψ dbar hdbar,
    ← mul_sub, ← mul_assoc, one_div_mul_cancel hsqrt_ne, one_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun d _ ↦ by rw [shiftedGaussDiff]; ring

/-- Antisymmetric shifted Gauss difference decomposition of $K_c^{(2)}$ using `Nat.gcdA d c`. -/
theorem indexTwoJacobiKloostermanSum_sub_neg_eq {c : ℕ} (hc : 0 < c) (n' r' : ℤ) (ψ : ℤ → ℂ) :
    (1 / (Real.sqrt c : ℂ)) * (indexTwoJacobiKloostermanSum c 0 1 n' r' ψ -
        indexTwoJacobiKloostermanSum c 0 1 n' (-r') ψ) =
      ∑ d ∈ (range c).filter (·.Coprime c),
        ψ (d : ℤ) * modAddExp (c : ℤ) (n' * (d : ℤ)) * shiftedGaussDiff c (d.gcdA c) r' :=
  indexTwoJacobiKloostermanSum_sub_neg_eq_of_inv hc n' r' ψ (·.gcdA c) fun d hd ↦ by
    simpa [(mem_filter.mp hd).2.gcd_eq_one] using Int.gcd_a_modEq d c

/-- Weyl squaring norm bound modulo $c \in \mathbb{N}$: $\|G(u, v, c)\|^2 \le c\,\gcd(|2 u|, c)$. -/
theorem norm_sq_genQuadGaussSum_le (u v : ℤ) (c : ℕ) :
    ‖genQuadGaussSum u v (c : ℤ)‖ ^ 2 ≤ (c : ℝ) * (Nat.gcd (2 * u).natAbs c : ℝ) := by
  rcases eq_zero_or_neZero c with rfl | hc
  · simp
  have hc_pos : 0 < c := NeZero.pos c
  have hcsq : ((‖genQuadGaussSum u v (c : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      (∑ y : ZMod c, ZMod.stdAddChar (((-u : ℤ) : ZMod c) * y ^ 2 + ((-v : ℤ) : ZMod c) * y)) *
        (∑ x : ZMod c, ZMod.stdAddChar ((u : ZMod c) * x ^ 2 + (v : ZMod c) * x)) := by
    rw [← normSq_eq_norm_sq, ← mul_conj, mul_comm, conj_genQuadGaussSum,
      genQuadGaussSum_natCast_eq_sum_zmod, genQuadGaussSum_natCast_eq_sum_zmod]
  set g : ℕ := Nat.gcd (2 * u).natAbs c; have hg_dvd : g ∣ c := Nat.gcd_dvd_right _ _
  set q : ℕ := c / g; have hgq : g * q = c := Nat.mul_div_cancel' hg_dvd
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hc_pos
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hc_pos hg_dvd) hg_pos
  have hexpand :
      (∑ y : ZMod c, ZMod.stdAddChar (((-u : ℤ) : ZMod c) * y ^ 2 + ((-v : ℤ) : ZMod c) * y)) *
        (∑ x : ZMod c, ZMod.stdAddChar ((u : ZMod c) * x ^ 2 + (v : ZMod c) * x)) =
      ∑ h : ZMod c, ZMod.stdAddChar ((u : ZMod c) * h ^ 2 + (v : ZMod c) * h) *
        if ((2 * u : ℤ) : ZMod c) * h = 0 then (c : ℂ) else 0 := by
    rw [sum_mul]
    have hswap : ∀ y : ZMod c,
        ZMod.stdAddChar (((-u : ℤ) : ZMod c) * y ^ 2 + ((-v : ℤ) : ZMod c) * y) *
          (∑ x : ZMod c, ZMod.stdAddChar ((u : ZMod c) * x ^ 2 + (v : ZMod c) * x)) =
        ∑ h : ZMod c, ZMod.stdAddChar ((u : ZMod c) * h ^ 2 + (v : ZMod c) * h) *
          ZMod.stdAddChar (y * (((2 * u : ℤ) : ZMod c) * h)) := fun y ↦ by
      rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft y)]
      exact Fintype.sum_congr _ _ fun h ↦ by
        rw [Equiv.coe_addLeft, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1; push_cast; ring
    rw [Fintype.sum_congr _ _ hswap, sum_comm]; refine Fintype.sum_congr _ _ fun h ↦ ?_
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar c), ZMod.card]
    split_ifs <;> simp
  have hsol_iff : ∀ h : ZMod c, ((2 * u : ℤ) : ZMod c) * h = 0 ↔ q ∣ h.val := fun h ↦ by
    rw [show ((2 * u : ℤ) : ZMod c) * h = (((2 * u) * (h.val : ℤ) : ℤ) : ZMod c) by
      conv_lhs => rw [← ZMod.natCast_zmod_val h, ← Int.cast_natCast, ← Int.cast_mul],
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun hdvd ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hdvd_nat : c ∣ (2 * u).natAbs * h.val := by
        have h1 := Int.natCast_dvd.mp hdvd; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      obtain ⟨t, ht⟩ : g ∣ (2 * u).natAbs := Nat.gcd_dvd_left _ _
      exact (Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg_pos
        (by rw [mul_one, ← Nat.gcd_mul_left, ← ht, hgq]))).symm.dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_left hg_pos (by rwa [hgq, ← mul_assoc, ← ht]))
    · obtain ⟨t, ht⟩ : (g : ℤ) ∣ 2 * u :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
      exact ⟨t * (k : ℤ), by rw [ht, hk, ← hgq]; push_cast; ring⟩
  have hcard : (univ.filter fun h : ZMod c ↦ ((2 * u : ℤ) : ZMod c) * h = 0).card = g := by
    have hbij : Finset.image (fun k : ℕ ↦ ((k * q : ℕ) : ZMod c)) (range g) =
        univ.filter fun h : ZMod c ↦ ((2 * u : ℤ) : ZMod c) * h = 0 := by
      ext h; simp only [mem_image, mem_range, mem_filter, mem_univ, true_and, hsol_iff]
      refine ⟨fun ⟨k, hk, hEq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦
        ⟨k, by have := h.val_lt; nlinarith, by rw [mul_comm k q, ← hk, ZMod.natCast_zmod_val]⟩⟩
      subst hEq; rw [ZMod.val_natCast_of_lt (by nlinarith)]; exact ⟨k, by ring⟩
    rw [← hbij, card_image_of_injOn]
    · exact card_range g
    · intro k₁ hk₁ k₂ hk₂ hEq; have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt (by have := mem_range.mp hk₁; nlinarith),
        ZMod.val_natCast_of_lt (by have := mem_range.mp hk₂; nlinarith)] at hv
      exact Nat.eq_of_mul_eq_mul_right hq_pos hv
  rw [show ‖genQuadGaussSum u v (c : ℤ)‖ ^ 2 = ‖((‖genQuadGaussSum u v (c : ℤ)‖ ^ 2 : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)], hcsq, hexpand]
  calc ‖∑ h : ZMod c, ZMod.stdAddChar ((u : ZMod c) * h ^ 2 + (v : ZMod c) * h) *
        if ((2 * u : ℤ) : ZMod c) * h = 0 then (c : ℂ) else 0‖
    _ ≤ ∑ h : ZMod c, ‖ZMod.stdAddChar ((u : ZMod c) * h ^ 2 + (v : ZMod c) * h) *
          if ((2 * u : ℤ) : ZMod c) * h = 0 then (c : ℂ) else 0‖ := norm_sum_le _ _
    _ = ∑ h : ZMod c, if ((2 * u : ℤ) : ZMod c) * h = 0 then (c : ℝ) else 0 :=
        Fintype.sum_congr _ _ fun h ↦ by
          set z := (u : ZMod c) * h ^ 2 + (v : ZMod c) * h
          rw [norm_mul, ← ZMod.natCast_zmod_val z, ← Int.cast_natCast,
            ← modAddExp_natCast_eq_stdAddChar, norm_modAddExp, one_mul]; split_ifs <;> simp
    _ = (c : ℝ) * (g : ℝ) := by rw [← sum_filter, sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- Totient-weighted Weyl norm bound for general index-$m$ Jacobi-Kloosterman sums. -/
theorem norm_jacobiKloostermanSum_le_totient (m : ℤ) (c : ℕ) (n r n' r' : ℤ) {ψ : ℤ → ℂ}
    (hψ : ∀ d ∈ (range c).filter (·.Coprime c), ‖ψ (d : ℤ)‖ ≤ 1) :
    ‖jacobiKloostermanSum m c n r n' r' ψ‖ ≤
      (Nat.totient c : ℝ) * Real.sqrt ((c : ℝ) * (Nat.gcd (2 * m).natAbs c : ℝ)) := by
  rw [jacobiKloostermanSum, norm_mul, norm_modAddExp, one_mul]
  have hterm : ∀ d ∈ (range c).filter (·.Coprime c),
      ‖ψ (d : ℤ) * ∑ l ∈ range c, modAddExp (c : ℤ) (m * d.gcdA c * (l : ℤ) ^ 2 + n' * (d : ℤ) -
          r' * (l : ℤ) + d.gcdA c * n + d.gcdA c * r * (l : ℤ))‖ ≤
        Real.sqrt ((c : ℝ) * (Nat.gcd (2 * m).natAbs c : ℝ)) := fun d hd ↦ by
    have hcop : d.Coprime c := (mem_filter.mp hd).2
    have hinner : ∑ l ∈ range c, modAddExp (c : ℤ) (m * d.gcdA c * (l : ℤ) ^ 2 + n' * (d : ℤ) -
          r' * (l : ℤ) + d.gcdA c * n + d.gcdA c * r * (l : ℤ)) =
        modAddExp (c : ℤ) (n' * (d : ℤ) + d.gcdA c * n) *
          genQuadGaussSum (m * d.gcdA c) (d.gcdA c * r - r') (c : ℤ) := by
      rw [genQuadGaussSum_def, Int.natAbs_natCast, mul_sum]
      exact sum_congr rfl fun l _ ↦ by rw [← modAddExp_def, ← modAddExp_add]; congr 1; ring
    have hbez := Nat.gcd_eq_gcd_ab d c; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hcop_gcdA : Nat.Coprime (d.gcdA c).natAbs c :=
      (Int.isCoprime_iff_nat_coprime.mp ⟨d, d.gcdB c, by linarith⟩ :
        Nat.Coprime (d.gcdA c).natAbs (c : ℤ).natAbs)
    have hgcd_eq : Nat.gcd (2 * (m * d.gcdA c)).natAbs c = Nat.gcd (2 * m).natAbs c := by
      rw [show 2 * (m * d.gcdA c) = (2 * m) * d.gcdA c by ring, Int.natAbs_mul,
        Nat.gcd_comm, hcop_gcdA.gcd_mul_right_cancel_right, Nat.gcd_comm]
    rw [hinner, norm_mul, norm_mul, norm_modAddExp, one_mul]
    refine (mul_le_mul (hψ d hd) ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← hgcd_eq]
    exact Real.sqrt_le_sqrt (norm_sq_genQuadGaussSum_le _ _ c)
  have htot : ((range c).filter (·.Coprime c)).card = Nat.totient c := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext d; simp [Nat.coprime_comm]
  exact (norm_sum_le _ _).trans ((sum_le_sum hterm).trans (by rw [sum_const, htot, nsmul_eq_mul]))

/-- Uniform $O(c^{3/2})$ norm bound for nonzero-index Jacobi-Kloosterman sums. -/
theorem norm_jacobiKloostermanSum_le {m : ℤ} (hm : m ≠ 0) (c : ℕ) (n r n' r' : ℤ) {ψ : ℤ → ℂ}
    (hψ : ∀ d ∈ (range c).filter (·.Coprime c), ‖ψ (d : ℤ)‖ ≤ 1) :
    ‖jacobiKloostermanSum m c n r n' r' ψ‖ ≤
      Real.sqrt (2 * |(m : ℝ)|) * (c : ℝ) ^ ((3 : ℝ) / 2) := by
  have hgcd_le : (Nat.gcd (2 * m).natAbs c : ℝ) ≤ 2 * |(m : ℝ)| := by
    have hdvd : Nat.gcd (2 * m).natAbs c ≤ (2 * m).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero two_ne_zero hm)) (Nat.gcd_dvd_left _ _)
    have hZ : (((2 * m).natAbs : ℤ) : ℝ) = |(2 : ℝ) * (m : ℝ)| := by simp [Int.cast_abs]
    rw [Int.cast_natCast, abs_mul, abs_of_pos zero_lt_two] at hZ; exact hZ ▸ Nat.cast_le.mpr hdvd
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hrpow : (c : ℝ) * Real.sqrt (c : ℝ) = (c : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hc_nn (by norm_num)]; congr 1; norm_num
  refine (norm_jacobiKloostermanSum_le_totient m c n r n' r' hψ).trans ?_
  refine (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le c)) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hgcd_le hc_nn)) (Real.sqrt_nonneg _) hc_nn).trans_eq ?_
  rw [Real.sqrt_mul hc_nn, ← mul_assoc, hrpow, mul_comm]
end DecompositionAndNormBounds
end GaussSum
