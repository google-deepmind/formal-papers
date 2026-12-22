module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.NumberField.Discriminant.Basic

import PaperLib.NumberTheory.ClassFieldHecke.SiegelQuadratic
import PaperLib.NumberTheory.LFunctions.DirichletBlaschke
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Conductor

/-!
# Classical Zero-Free Region, Quadratic Realization, and Siegel–Walfisz Zero Bounds

This module proves in Lean with standard axioms:
1. Deleted Euler-factor bounds comparing `-Re(logDeriv (χ ^ 2).LFunction s)` to
   `-Re(logDeriv riemannZeta s)` when `χ ^ 2 = 1`, and comparing `logDeriv ψ.LFunction s` to
   `logDeriv ψ.primitiveCharacter.LFunction s` when `ψ ≠ 1`, on `1 < s.re`.
2. The classical de la Vallée Poussin zero-free region
   `Re(s) < 1 - c₀ / log (q * (|Im(s)| + 4))` for arbitrary primitive nonprincipal Dirichlet
   characters `χ` modulo `q`, up to a possible real zero of a real (`χ ^ 2 = 1`) character.
3. The Galois Gauss-sum realization identifying every primitive nonprincipal real Dirichlet
   character (`χ ^ 2 = 1`) modulo `q` with the Kronecker character of a quadratic number field `F`
   satisfying `|d_F| = q`, and deducing Siegel's real-zero lower bound
   `C_η * q ^ (-η) ≤ 1 - β` from `NumberField.BrauerSiegel.siegel_quadratic_zero_lower_bound`.
4. The combined unconditional polylogarithmic zero-free strip
   `c₁ / √(log X) ≤ Re(s) ≤ 1 - c₁ / √(log X)` for zeros in `0 < Re(s) < 1`,
   `|Im(s)| ≤ exp(√(log X))` at moduli `q ≤ (log X) ^ A`, together with concrete trivial-zero
   witnesses demonstrating sharpness of `0 < Re(s)`.

## Main declarations

* `DirichletCharacter.neg_re_logDeriv_sq_eq_one_le_log`: Euler-factor bound
  `-(logDeriv (χ ^ 2).LFunction s).re ≤ -(logDeriv riemannZeta s).re + 2 * Real.log q`.
* `DirichletCharacter.norm_logDeriv_LFunction_sub_primitiveCharacter_le`,
  `DirichletCharacter.neg_re_logDeriv_LFunction_le_primitiveCharacter`: comparison between
  `logDeriv ψ.LFunction s` and `logDeriv ψ.primitiveCharacter.LFunction s` up to `2 * Real.log q`.
* `DirichletCharacter.exists_classical_zero_free_region`: classical de la Vallée Poussin zero-free
  region for primitive nonprincipal Dirichlet characters.
* `DirichletCharacter.exists_quadratic_numberField_of_isPrimitive_sq_eq_one`: Galois Gauss-sum
  realization of primitive real Dirichlet characters via quadratic number fields.
* `DirichletCharacter.siegel_zero_lower_bound`: Siegel's ineffective lower bound
  `C_η * (q : ℝ) ^ (-η) ≤ 1 - β` for real zeros of primitive quadratic Dirichlet $L$-functions.
* `DirichletCharacter.exists_polylog_zero_free_region`,
  `DirichletCharacter.LFunction_ne_zero_of_gt_one_sub_div_sqrt_log`: combined symmetric
  polylogarithmic zero-free strip and right-half-plane nonvanishing for `q ≤ (log X) ^ A`.
* `DirichletCharacter.LFunction_zero_eq_zero_of_even`,
  `DirichletCharacter.exists_even_primitive_LFunction_zero_eq_zero`,
  `DirichletCharacter.exists_odd_primitive_LFunction_neg_one_eq_zero`: trivial-zero witnesses at
  `s = 0` (`q = 5`) and `s = -1` (`q = 4`) showing `0 < s.re` cannot be omitted.

## References

* Jin Li, *Large Even Number Represent The Sum Of Odd Primes*, arXiv:1404.3296 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Complex Real Filter Finset Metric IntermediateField NumberField
open scoped Topology ComplexConjugate ArithmeticFunction.vonMangoldt

namespace DirichletCharacter

/-! ### Section 1: Deleted Euler Factors and Logarithmic-Derivative Comparisons -/

/-- For any modulus `q ≥ 2`, character `χ : DirichletCharacter ℂ q` with `χ ^ 2 = 1`, and
`s : ℂ` with `1 < s.re`, `-Re(logDeriv (χ ^ 2).LFunction s)` exceeds
`-Re(logDeriv riemannZeta s)` by at most `2 * Real.log q`. -/
theorem neg_re_logDeriv_sq_eq_one_le_log {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2 = 1) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (χ ^ 2).LFunction s).re ≤ -(logDeriv riemannZeta s).re + 2 * Real.log q := by
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hbd : ‖logDeriv (χ ^ 2).LFunction s - logDeriv riemannZeta s‖ ≤ Real.log q := by
    rw [hsq]
    exact TauCeti.norm_logDeriv_LFunctionTrivChar_sub_logDeriv_riemannZeta_le hs.le
  have hre : -(logDeriv (χ ^ 2).LFunction s - logDeriv riemannZeta s).re ≤ Real.log q :=
    (neg_re _ ▸ Complex.re_le_norm _).trans ((norm_neg _).le.trans hbd)
  rw [sub_re] at hre
  linarith

/-- For any nonprincipal Dirichlet character `ψ` modulo `q` and `s : ℂ` with `1 < s.re`, the
logarithmic derivatives of `ψ.LFunction` and `ψ.primitiveCharacter.LFunction` differ in norm by
at most `2 * Real.log q`. -/
theorem norm_logDeriv_LFunction_sub_primitiveCharacter_le {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv ψ.LFunction s -
      logDeriv (@DirichletCharacter.LFunction ψ.conductor
        ⟨ψ.conductor_ne_zero⟩ ψ.primitiveCharacter) s‖ ≤ 2 * Real.log q := by
  have _ := hψ
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le (n := q))
  have hbd :=
    norm_logDeriv_LFunction_changeLevel_sub_le ψ.primitiveCharacter ψ.conductor_dvd_level hs.le
  rw [changeLevel_primitiveCharacter] at hbd
  linarith

/-- For any nonprincipal Dirichlet character `ψ` modulo `q` and `s : ℂ` with `1 < s.re`,
`-Re(logDeriv ψ.LFunction s)` exceeds `-Re(logDeriv ψ.primitiveCharacter.LFunction s)` by at
most `2 * Real.log q`. -/
theorem neg_re_logDeriv_LFunction_le_primitiveCharacter {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv ψ.LFunction s).re ≤
      -(logDeriv (@DirichletCharacter.LFunction ψ.conductor
        ⟨ψ.conductor_ne_zero⟩ ψ.primitiveCharacter) s).re + 2 * Real.log q := by
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hbd := norm_logDeriv_LFunction_sub_primitiveCharacter_le hψ hs
  have hre : -(logDeriv ψ.LFunction s - logDeriv ψ.primitiveCharacter.LFunction s).re ≤
      2 * Real.log q :=
    (neg_re _ ▸ Complex.re_le_norm _).trans ((norm_neg _).le.trans hbd)
  rw [sub_re] at hre
  linarith

/-! ### Section 2: Classical de la Vallée Poussin Zero-Free Region -/

private lemma exists_neg_re_logDeriv_zeta_pole_bound :
    ∃ C_ζ : ℝ, 1 ≤ C_ζ ∧ ∀ {η y : ℝ}, 0 < η → η ≤ 1 →
      -(logDeriv riemannZeta (((1 + η : ℝ) : ℂ) + (y : ℂ) * I)).re ≤
        η / (η ^ 2 + y ^ 2) + C_ζ * Real.log (|y| + 2) := by
  obtain ⟨C, _, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  refine ⟨max 1 C, le_max_left _ _, fun {η y} hη_pos hη_le1 ↦ ?_⟩
  set s : ℂ := ((1 + η : ℝ) : ℂ) + (y : ℂ) * I
  have hmem : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : s - ((2 : ℂ) + (y : ℂ) * I) = ((η - 1 : ℝ) : ℂ) := by
      dsimp only [s]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hs_re : s.re = 1 + η := by simp [s]
  have hne1 : s ≠ 1 := fun h ↦ by
    have hre := hs_re
    rw [h, one_re] at hre
    linarith
  have hbd := hpf y s hmem hne1 (riemannZeta_ne_zero_of_one_le_re (by linarith))
  set S := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (y : ℂ) * I) 4
  have hsum_nn : 0 ≤ (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re := by
    rw [Complex.re_sum]
    refine sum_nonneg fun ρ hρ ↦ ?_
    have hρ0 : riemannZeta₁ ρ = 0 := (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
    have hρ_re : ρ.re < 1 := by
      rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hρ0 with h | h
      · linarith
      · linarith [h.2]
    have hsub_re : 0 < (s - ρ).re := by rw [sub_re, hs_re]; linarith
    have hre : ((RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re =
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ).re / ‖s - ρ‖ ^ 2) := by
      rw [div_eq_mul_inv, Complex.inv_def, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
    rw [hre]; positivity
  have hre_le : -(logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re ≤ C * Real.log (|y| + 2) :=
    (neg_re _ ▸ Complex.re_le_norm _).trans (by rw [norm_neg]; exact hbd)
  have hinv_re : ((s - 1)⁻¹).re = η / (η ^ 2 + y ^ 2) := by
    have hsub : s - 1 = (η : ℂ) + (y : ℂ) * I := by dsimp only [s]; push_cast; ring
    rw [hsub, Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_re, ofReal_re,
      mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
      Complex.normSq_apply]
    have hre_z : ((η : ℂ) + (y : ℂ) * I).re = η := by simp
    have him_z : ((η : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre_z, him_z]; ring
  simp only [sub_re, add_re, hinv_re] at hre_le
  have hC_le : C * Real.log (|y| + 2) ≤ max 1 C * Real.log (|y| + 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg (by linarith [abs_nonneg y]))
  linarith

private lemma half_ball_blaschke_term_nonneg {d : ℕ} [NeZero d]
    {ψ : DirichletCharacter ℂ d} (hψ : ψ ≠ 1) {η t₀ : ℝ} (hη_pos : 0 < η) {ρ : ℂ}
    (hρ : ρ ∈ dirichletZerosInClosedBall ψ (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) (1 / 4)) :
    0 ≤ (dirichletZeroOrder ψ ρ : ℝ) *
      ((1 + η - ρ.re) / ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - ρ‖ ^ 2 - 4 * (1 + η - ρ.re)) := by
  have hρ' : ρ ∈ dirichletZerosInClosedBall ψ (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I)
      ((1 / 2 : ℝ) / 2) := by
    convert hρ using 2; norm_num
  have hnn := dirichlet_blaschke_term_nonneg hψ (R := 1 / 2) (t₀ := t₀) hη_pos (by norm_num) hρ'
  simpa only [show (1 + η - ρ.re) / (1 / 2 : ℝ) ^ 2 = 4 * (1 + η - ρ.re) by ring] using hnn

private lemma blaschke_logDeriv_LFunction_half_ball {d q : ℕ} [NeZero d]
    (hd : d ≤ q) (hq3 : 3 ≤ q) {ψ : DirichletCharacter ℂ d} (hψ : ψ ≠ 1)
    {η t t₀ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (ht₀ : |t₀| ≤ 2 * |t|) :
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
    let M : ℝ := 8 * ((q : ℝ) * (|t| + 4)) / η
    2 ≤ M ∧
      -(logDeriv ψ.LFunction s₀).re +
        ∑ ρ ∈ dirichletZerosInClosedBall ψ s₀ (1 / 4),
          (dirichletZeroOrder ψ ρ : ℝ) *
            ((1 + η - ρ.re) / ‖s₀ - ρ‖ ^ 2 - 4 * (1 + η - ρ.re)) ≤
        16 * Real.log M := by
  intro s₀ M
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hd_le_q : (d : ℝ) ≤ q := by exact_mod_cast hd
  have hQ_ge : 12 ≤ (q : ℝ) * (|t| + 4) := by
    have ht4 : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
    calc (12 : ℝ) = 3 * 4 := by norm_num
      _ ≤ (q : ℝ) * (|t| + 4) := mul_le_mul hq_real ht4 (by norm_num) (by linarith)
  have hM_ge2 : 2 ≤ M := by
    dsimp only [M]
    rw [le_div_iff₀ hη_pos]
    linarith
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hball : ∀ z ∈ closedBall s₀ (1 / 2), ‖ψ.LFunction z / ψ.LFunction s₀‖ ≤ M := by
    intro z hz
    have hdist : ‖z - s₀‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hre_d : |z.re - (1 + η)| ≤ 1 / 2 := by
      have := Complex.abs_re_le_norm (z - s₀)
      simpa only [s₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] using this.trans hdist
    have him_d : |z.im - t₀| ≤ 1 / 2 := by
      have := Complex.abs_im_le_norm (z - s₀)
      simpa only [s₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero] using this.trans hdist
    have hz_lo : 1 / 2 ≤ z.re := by linarith [(abs_le.mp hre_d).1]
    have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
    have hz_im : |z.im| ≤ 2 * |t| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub z.im t₀
      linarith [(abs_le.mp him_d).2]
    have hz_norm : ‖z‖ ≤ 2 * (|t| + 4) := by
      have htri := Complex.norm_le_abs_re_add_abs_im z
      have hre_abs : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz_hi⟩
      linarith [abs_nonneg t]
    have hFz : ‖ψ.LFunction z‖ ≤ 4 * ((q : ℝ) * (|t| + 4)) := by
      have h1 := ψ.norm_LFunction_le_level_mul_norm_div_re hψ (by linarith)
      have h2 : (d : ℝ) * ‖z‖ / z.re ≤ (q : ℝ) * (2 * (|t| + 4)) / (1 / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul hd_le_q hz_norm (norm_nonneg _) (by linarith)) (by norm_num) hz_lo
      linarith
    have hFs₀ : ‖(ψ.LFunction s₀)⁻¹‖ ≤ 2 / η := by
      have hinv := inv_norm_LFunction_le ψ (s := s₀) (by linarith)
      rw [hs₀_re, add_sub_cancel_left] at hinv
      have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).mpr (by linarith)
      have h2 : 1 / η + 1 / η = 2 / η := by ring
      linarith
    rw [div_eq_mul_inv, norm_mul]
    calc ‖ψ.LFunction z‖ * ‖(ψ.LFunction s₀)⁻¹‖
        ≤ (4 * ((q : ℝ) * (|t| + 4))) * (2 / η) :=
          mul_le_mul hFz hFs₀ (norm_nonneg _) (by positivity)
      _ = M := by dsimp only [M]; ring
  have hbl := neg_re_logDeriv_LFunction_le_of_ball_bound hψ (s₀ := s₀) (R := 1 / 2) (M := M)
    (by linarith) (by norm_num) hM_ge2 hball
  rw [hs₀_re, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
    show 8 * Real.log M / (1 / 2 : ℝ) = 16 * Real.log M by ring] at hbl
  refine ⟨hM_ge2, ?_⟩
  have hsum_eq :
      (∑ ρ ∈ dirichletZerosInClosedBall ψ s₀ (1 / 4),
        (dirichletZeroOrder ψ ρ : ℝ) *
          ((1 + η - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (1 + η - ρ.re) / (1 / 2 : ℝ) ^ 2)) =
      ∑ ρ ∈ dirichletZerosInClosedBall ψ s₀ (1 / 4),
        (dirichletZeroOrder ψ ρ : ℝ) *
          ((1 + η - ρ.re) / ‖s₀ - ρ‖ ^ 2 - 4 * (1 + η - ρ.re)) :=
    sum_congr rfl fun ρ _ ↦ by congr 1; ring
  linarith

private lemma single_zero_logDeriv_LFunction_le {q : ℕ} [NeZero q] (hq3 : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {s : ℂ} (hL0 : χ.LFunction s = 0)
    (hs_lt1 : s.re < 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 32)
    (h1mβ : 1 - s.re ≤ η / 10) :
    -(logDeriv χ.LFunction (((1 + η : ℝ) : ℂ) + (s.im : ℂ) * I)).re ≤
      16 * Real.log (8 * ((q : ℝ) * (|s.im| + 4)) / η) + 1 - 10 / (11 * η) := by
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (s.im : ℂ) * I
  obtain ⟨_, hbl⟩ := blaschke_logDeriv_LFunction_half_ball le_rfl hq3 hne hη_pos
    (by linarith) (t := s.im) (t₀ := s.im) (by linarith [abs_nonneg s.im])
  have hsub : s₁ - s = ((1 + η - s.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁]
  have hx_pos : 0 < 1 + η - s.re := by linarith
  have hdist : ‖s₁ - s‖ = 1 + η - s.re := by
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
  have hs_mem : s ∈ dirichletZerosInClosedBall χ s₁ (1 / 4) := by
    refine (mem_dirichletZerosInClosedBall hne).mpr ⟨?_, hL0⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdist]; linarith
  have hord : (1 : ℝ) ≤ dirichletZeroOrder χ s := by
    exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hne hL0
  have hinv_ge : 10 / (11 * η) ≤ 1 / (1 + η - s.re) := by
    rw [div_le_div_iff₀ (by positivity) hx_pos]; linarith
  have hsimp : (1 + η - s.re) / ‖s₁ - s‖ ^ 2 = 1 / (1 + η - s.re) := by
    rw [hdist, sq]; field_simp [hx_pos.ne']
  have hbase : 10 / (11 * η) - 1 ≤ (1 + η - s.re) / ‖s₁ - s‖ ^ 2 - 4 * (1 + η - s.re) := by
    rw [hsimp]; linarith
  have h10_ge1 : 1 ≤ 10 / (11 * η) := (one_le_div (by positivity)).mpr (by linarith)
  have hterm : 10 / (11 * η) - 1 ≤
      (dirichletZeroOrder χ s : ℝ) * ((1 + η - s.re) / ‖s₁ - s‖ ^ 2 - 4 * (1 + η - s.re)) :=
    hbase.trans (le_mul_of_one_le_left (by linarith) hord)
  have hsum := hterm.trans
    (single_le_sum (fun ρ hρ ↦ half_ball_blaschke_term_nonneg hne hη_pos hρ) hs_mem)
  linarith

private lemma pair_zero_logDeriv_LFunction_le {q : ℕ} [NeZero q] (hq3 : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (hsq : χ ^ 2 = 1)
    {s : ℂ} (hL0 : χ.LFunction s = 0) (hs_lt1 : s.re < 1) (ht_ne : s.im ≠ 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 32)
    (h1mβ : 1 - s.re ≤ η / 10) (ht_small : |s.im| < η / 2) :
    -(logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re ≤
      16 * Real.log (8 * ((q : ℝ) * (|s.im| + 4)) / η) + 2 - 4 / (3 * η) ∧
      2 ≤ 8 * ((q : ℝ) * (|s.im| + 4)) / η := by
  have hquad : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
  have hconj_zero : χ.LFunction (conj s) = 0 :=
    (LFunction_conj_eq_zero_iff_of_isQuadratic hquad s).mpr hL0
  have hs_ne_conj : s ≠ conj s := fun heq ↦ by
    have him := congrArg Complex.im heq
    simp only [Complex.conj_im] at him
    exact ht_ne (by linarith)
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I
  have hs₀_eq : s₀ = ((1 + η : ℝ) : ℂ) := by simp [s₀]
  obtain ⟨hM2, hbl0⟩ := blaschke_logDeriv_LFunction_half_ball le_rfl hq3 hne hη_pos
    (by linarith) (t := s.im) (t₀ := 0) (by simp)
  have hnorm_sq_s : ‖s₀ - s‖ ^ 2 = (1 + η - s.re) ^ 2 + s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hs₀_eq, Complex.normSq_apply]
    have hre_d : (((1 + η : ℝ) : ℂ) - s).re = 1 + η - s.re := by simp
    have him_d : (((1 + η : ℝ) : ℂ) - s).im = -s.im := by simp
    rw [hre_d, him_d]; ring
  have hnorm_conj : ‖s₀ - conj s‖ = ‖s₀ - s‖ := by
    rw [show s₀ - conj s = conj (s₀ - s) by rw [hs₀_eq, map_sub, Complex.conj_ofReal],
      Complex.norm_conj]
  have hx_lo : η ≤ 1 + η - s.re := by linarith
  have hx_hi : 1 + η - s.re ≤ (11 / 10) * η := by linarith
  have ht2 : s.im ^ 2 ≤ (η / 2) ^ 2 := by
    have : |s.im| ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_small.le 2
    rwa [sq_abs] at this
  have hden_le : (1 + η - s.re) ^ 2 + s.im ^ 2 ≤ (3 / 2) * η ^ 2 := by
    have hsq_x : (1 + η - s.re) ^ 2 ≤ ((11 / 10) * η) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hx_hi 2
    have hid : ((11 / 10) * η) ^ 2 + (η / 2) ^ 2 = (73 / 50) * η ^ 2 := by ring
    have hη2_nn : 0 ≤ η ^ 2 := sq_nonneg η
    linarith
  have hdist_le : ‖s₀ - s‖ ≤ 1 / 4 := by
    have hsq_le : ‖s₀ - s‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [hnorm_sq_s]
      have hη2 : η ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_le 2
      have : (3 / 2 : ℝ) * (1 / 32) ^ 2 ≤ (1 / 4) ^ 2 := by norm_num
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by linarith)
  have hs_mem0 : s ∈ dirichletZerosInClosedBall χ s₀ (1 / 4) :=
    (mem_dirichletZerosInClosedBall hne).mpr
      ⟨by rwa [mem_closedBall, dist_eq_norm, norm_sub_rev], hL0⟩
  have hconj_mem0 : conj s ∈ dirichletZerosInClosedBall χ s₀ (1 / 4) :=
    (mem_dirichletZerosInClosedBall hne).mpr
      ⟨by rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hnorm_conj]; exact hdist_le, hconj_zero⟩
  have hquot : 2 / (3 * η) ≤ (1 + η - s.re) / ((1 + η - s.re) ^ 2 + s.im ^ 2) := by
    have hden_pos : 0 < (1 + η - s.re) ^ 2 + s.im ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h1 : 2 * ((1 + η - s.re) ^ 2 + s.im ^ 2) ≤ 3 * η ^ 2 := by linarith
    have h2 : 3 * η ^ 2 ≤ (1 + η - s.re) * (3 * η) := by
      have hmul := mul_le_mul_of_nonneg_right hx_lo (by positivity : 0 ≤ 3 * η)
      have h3 : η * (3 * η) = 3 * η ^ 2 := by ring
      linarith
    linarith
  have h23_ge1 : 1 ≤ 2 / (3 * η) := (one_le_div (by positivity)).mpr (by linarith)
  have hterm_lb : ∀ ρ : ℂ, χ.LFunction ρ = 0 → ρ.re = s.re → ‖s₀ - ρ‖ = ‖s₀ - s‖ →
      2 / (3 * η) - 1 ≤
        (dirichletZeroOrder χ ρ : ℝ) * ((1 + η - ρ.re) / ‖s₀ - ρ‖ ^ 2 - 4 * (1 + η - ρ.re)) := by
    intro ρ hρ0 hρ_re hρ_norm
    have hord : (1 : ℝ) ≤ dirichletZeroOrder χ ρ := by
      exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hne hρ0
    rw [hρ_re, hρ_norm, hnorm_sq_s]
    have hbase : 2 / (3 * η) - 1 ≤
        (1 + η - s.re) / ((1 + η - s.re) ^ 2 + s.im ^ 2) - 4 * (1 + η - s.re) := by linarith
    exact hbase.trans (le_mul_of_one_le_left (by linarith) hord)
  have hpair_sub : ({s, conj s} : Finset ℂ) ⊆ dirichletZerosInClosedBall χ s₀ (1 / 4) :=
    insert_subset hs_mem0 (singleton_subset_iff.mpr hconj_mem0)
  have hsub_sum := sum_le_sum_of_subset_of_nonneg hpair_sub
    fun ρ hρ _ ↦ half_ball_blaschke_term_nonneg hne hη_pos hρ
  rw [Finset.sum_pair hs_ne_conj] at hsub_sum
  have hp1 : 2 / (3 * η) - 1 ≤
      (dirichletZeroOrder χ s : ℝ) *
        ((1 + η - s.re) / ‖(((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) - s‖ ^ 2 -
          4 * (1 + η - s.re)) := hterm_lb s hL0 rfl rfl
  have hp2 : 2 / (3 * η) - 1 ≤
      (dirichletZeroOrder χ (conj s) : ℝ) *
        ((1 + η - (conj s).re) / ‖(((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) - conj s‖ ^ 2 -
          4 * (1 + η - (conj s).re)) :=
    hterm_lb (conj s) hconj_zero (Complex.conj_re s) hnorm_conj
  have hs₀_bd : -(logDeriv χ.LFunction s₀).re ≤
      16 * Real.log (8 * ((q : ℝ) * (|s.im| + 4)) / η) + 2 - 4 / (3 * η) := by
    have h43 : 2 / (3 * η) + 2 / (3 * η) = 4 / (3 * η) := by ring
    dsimp only [s₀] at hsub_sum ⊢
    linarith
  rw [hs₀_eq] at hs₀_bd
  exact ⟨hs₀_bd, hM2⟩

private lemma classical_contradiction_bound {C₀ C_ζ Q : ℝ} (hC₀ : 1 ≤ C₀) (hC_ζ : 1 ≤ C_ζ)
    (hQ : 12 ≤ Q) :
    let K : ℝ := 3 * C₀ + 4 + C_ζ + 162
    let u : ℝ := 8 * K + 4000
    let c₁ : ℝ := 1 / u ^ 2
    let L : ℝ := Real.log Q
    let η : ℝ := c₁ / L
    let M : ℝ := 8 * Q / η
    ¬ (1 / (8 * η) ≤ 3 * C₀ + 4 + 80 * Real.log M + (C_ζ + 2) * L) := by
  intro K u c₁ L η M hbad
  have hu_ge : 4000 ≤ u := by dsimp only [u, K]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hL_gt2 : 2 < L := by
    have hexp2 : Real.exp 2 < 12 := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : Real.exp 1 * Real.exp 1 < 3 * 3 :=
        mul_lt_mul'' he3 he3 (Real.exp_pos 1).le (Real.exp_pos 1).le
      linarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log 12 := Real.log_lt_log (Real.exp_pos 2) hexp2
      _ ≤ L := Real.log_le_log (by norm_num) hQ
  have hL_pos : 0 < L := by linarith
  have hLQ : L ≤ Q := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Q)]
  have hM_le : M ≤ (8 / c₁) * Q ^ 2 := by
    have hrew : M = (8 / c₁) * (Q * L) := by dsimp only [M, η]; field_simp [hc₁_pos.ne', hL_pos.ne']
    rw [hrew, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hLQ (by linarith)) (by positivity)
  have hlogM : Real.log M ≤ Real.log (8 / c₁) + 2 * L := by
    have hM_pos : 0 < M := by dsimp only [M, η]; positivity
    have h1 := Real.log_le_log hM_pos hM_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    simpa only [Nat.cast_ofNat, L] using h1
  have hlog8c : Real.log (8 / c₁) ≤ 6 * u := by
    have h1 : Real.log (8 / c₁) = 2 * Real.log (Real.sqrt (8 / c₁)) := by
      calc Real.log (8 / c₁) = Real.log (Real.sqrt (8 / c₁) ^ 2) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = 2 * Real.log (Real.sqrt (8 / c₁)) := by rw [Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt (8 / c₁)) ≤ Real.sqrt (8 / c₁) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 8 / c₁))]
    have h3 : Real.sqrt (8 / c₁) ≤ 3 * u := by
      have hrew : 8 / c₁ = 8 * u ^ 2 := by dsimp only [c₁]; field_simp
      rw [hrew, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
      have hsqrt8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      exact mul_le_mul_of_nonneg_right hsqrt8 (by linarith)
    linarith
  have hrhs : 3 * C₀ + 4 + 80 * Real.log M + (C_ζ + 2) * L ≤ (K + 480 * u) * L := by
    have h1 : 3 * C₀ + 4 + 80 * Real.log M + (C_ζ + 2) * L ≤
        (3 * C₀ + 4 + 480 * u) + (160 + C_ζ + 2) * L := by linarith
    have h2 : (3 * C₀ + 4 + 480 * u) * 1 ≤ (3 * C₀ + 4 + 480 * u) * L :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hK_eq : (3 * C₀ + 4 + 480 * u) * L + (160 + C_ζ + 2) * L = (K + 480 * u) * L := by
      dsimp only [K]; ring
    linarith
  have hlhs : 1 / (8 * η) = (u ^ 2 / 8) * L := by dsimp only [η, c₁]; field_simp [hL_pos.ne']
  have hu_le : u ^ 2 / 8 ≤ K + 480 * u := le_of_mul_le_mul_right (by linarith) hL_pos
  have hu_id : u ^ 2 / 8 = (K + 500) * u := by dsimp only [u]; ring
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hKu : K ≤ K * u := le_mul_of_one_le_right hK_pos.le (by linarith)
  linarith

/-- **Classical de la Vallée Poussin zero-free region**: there exists an absolute constant
`c₀ > 0` such that for every modulus `q`, every primitive nonprincipal character
`χ : DirichletCharacter ℂ q`, and every zero `s` of `χ.LFunction` satisfying
`1 - c₀ / Real.log ((q : ℝ) * (|s.im| + 4)) ≤ s.re`, the character `χ` is quadratic (`χ ^ 2 = 1`)
and the zero `s` is real (`s.im = 0`). -/
theorem exists_classical_zero_free_region :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 →
        ∀ {s : ℂ}, 1 - c₀ / Real.log ((q : ℝ) * (|s.im| + 4)) ≤ s.re →
          χ.LFunction s = 0 → χ ^ 2 = 1 ∧ s.im = 0 := by
  obtain ⟨C₀, hC₀_ge1, hpole_real⟩ := exists_neg_re_logDeriv_zeta_real_le
  obtain ⟨C_ζ, hCζ_ge1, hpole_im⟩ := exists_neg_re_logDeriv_zeta_pole_bound
  set K : ℝ := 3 * C₀ + 4 + C_ζ + 162
  set u : ℝ := 8 * K + 4000
  have hu_ge : 4000 ≤ u := by dsimp only [u, K]; linarith
  set c₁ : ℝ := 1 / u ^ 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le : c₁ ≤ 1 / 16 := by
    dsimp only [c₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    have h16 : (16 : ℝ) ≤ 4000 ^ 2 := by norm_num
    exact h16.trans (pow_le_pow_left₀ (by norm_num) hu_ge 2)
  set c₀ : ℝ := c₁ / 10
  refine ⟨c₀, by positivity, fun {q} _ χ hχ hne {s} hre hL0 ↦ ?_⟩
  have hq2 : 2 ≤ q := by
    have hq_ne1 : q ≠ 1 := mt hχ.eq_one_iff.mpr hne
    have hq_pos : 0 < q := NeZero.pos q
    omega
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  set t : ℝ := s.im
  set Q : ℝ := (q : ℝ) * (|t| + 4)
  have hQ_ge12 : 12 ≤ Q := by
    have ht4 : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
    calc (12 : ℝ) = 3 * 4 := by norm_num
      _ ≤ Q := mul_le_mul hq_real ht4 (by norm_num) (by linarith)
  have hL_gt2 : 2 < Real.log Q := by
    have hexp2 : Real.exp 2 < 12 := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : Real.exp 1 * Real.exp 1 < 3 * 3 :=
        mul_lt_mul'' he3 he3 (Real.exp_pos 1).le (Real.exp_pos 1).le
      linarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log 12 := Real.log_lt_log (Real.exp_pos 2) hexp2
      _ ≤ Real.log Q := Real.log_le_log (by norm_num) hQ_ge12
  set L : ℝ := Real.log Q
  have hL_pos : 0 < L := by linarith
  set η : ℝ := c₁ / L
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 32 := by
    dsimp only [η]; rw [div_le_iff₀ hL_pos]
    linarith
  have hs_lt1 : s.re < 1 := by
    by_contra hge1; push Not at hge1
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) hge1 hL0
  have h1mβ_le : 1 - s.re ≤ η / 10 := by
    have : c₀ / L = η / 10 := by dsimp only [c₀, η]; ring
    linarith
  set M : ℝ := 8 * Q / η
  have hno_bound : ¬ (1 / (8 * η) ≤ 3 * C₀ + 4 + 80 * Real.log M + (C_ζ + 2) * L) :=
    classical_contradiction_bound hC₀_ge1 hCζ_ge1 hQ_ge12
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
  have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₀ := by
    simpa only [add_sub_cancel_left] using hpole_real (1 + η) (by linarith) (by linarith)
  have h1_bd : -(logDeriv χ.LFunction s₁).re ≤ 16 * Real.log M + 1 - 10 / (11 * η) :=
    single_zero_logDeriv_LFunction_le hq3 hne hL0 hs_lt1 hη_pos hη_le h1mβ_le
  have hlogq_le_L : Real.log q ≤ L := Real.log_le_log (by linarith)
    (le_mul_of_one_le_right (by linarith) (by linarith [abs_nonneg t]))
  have hsq : χ ^ 2 = 1 := by
    by_contra hsq_ne
    let _ : NeZero (χ ^ 2).conductor := ⟨(χ ^ 2).conductor_ne_zero⟩
    set ψ₂ := (χ ^ 2).primitiveCharacter
    have hψ₂_ne1 : ψ₂ ≠ 1 := fun h1 ↦ hsq_ne <| by
      rw [← changeLevel_primitiveCharacter (χ := χ ^ 2)]
      change changeLevel (χ ^ 2).conductor_dvd_level ψ₂ = 1
      rw [h1, map_one]
    have hd_le : (χ ^ 2).conductor ≤ q := Nat.le_of_dvd (by omega) (χ ^ 2).conductor_dvd_level
    obtain ⟨_, hbl2⟩ := blaschke_logDeriv_LFunction_half_ball hd_le hq3 hψ₂_ne1 hη_pos
      (by linarith) (t := t) (t₀ := 2 * t) (by rw [abs_mul, abs_of_pos zero_lt_two])
    have hnn2 := sum_nonneg fun ρ (hρ : ρ ∈ dirichletZerosInClosedBall ψ₂ s₂ (1 / 4)) ↦
      half_ball_blaschke_term_nonneg hψ₂_ne1 hη_pos hρ
    have hs₂_gt1 : 1 < s₂.re := by
      have hs₂_re : s₂.re = 1 + η := by simp [s₂]
      linarith
    have hprim_cmp := neg_re_logDeriv_LFunction_le_primitiveCharacter hsq_ne (s := s₂) hs₂_gt1
    have h341 := three_four_one_logDeriv_LFunction_nonneg χ (σ := 1 + η) (by linarith) t
    have hgap : 1 / (8 * η) ≤ 4 * (10 / (11 * η)) - 3 * (1 / η) := by
      have : 4 * (10 / (11 * η)) - 3 * (1 / η) - 1 / (8 * η) = 45 / (88 * η) := by
        field_simp [hη_pos.ne']; ring
      linarith [show 0 ≤ 45 / (88 * η) by positivity]
    have hCζL_nn : 0 ≤ C_ζ * L := by positivity
    dsimp only [s₁, s₂, ψ₂, M, Q] at h1_bd hnn2 hprim_cmp hno_bound ⊢
    exact hno_bound (by linarith)
  refine ⟨hsq, ?_⟩
  by_contra ht_ne
  rcases le_or_gt (η / 2) |t| with ht_large | ht_small
  · have hζ_s₂ := hpole_im (η := η) (y := 2 * t) hη_pos (by linarith)
    have hpole_half : η / (η ^ 2 + (2 * t) ^ 2) ≤ 1 / (2 * η) := by
      have h4t : η ^ 2 ≤ (2 * t) ^ 2 := by
        have h1 : η ^ 2 ≤ (2 * |t|) ^ 2 := pow_le_pow_left₀ hη_pos.le (by linarith) 2
        rwa [mul_pow, sq_abs, ← mul_pow] at h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
      have : η * (2 * η) = 2 * η ^ 2 := by ring
      have : 1 * (η ^ 2 + (2 * t) ^ 2) = η ^ 2 + (2 * t) ^ 2 := one_mul _
      linarith
    have hlog2t : Real.log (|2 * t| + 2) ≤ L := by
      have h2t_le : |2 * t| + 2 ≤ Q := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        calc 2 * |t| + 2 ≤ 3 * (|t| + 4) := by linarith [abs_nonneg t]
          _ ≤ (q : ℝ) * (|t| + 4) := mul_le_mul_of_nonneg_right hq_real (by positivity)
      exact Real.log_le_log (by positivity) h2t_le
    have hs₂_gt1 : 1 < s₂.re := by
      have hs₂_re : s₂.re = 1 + η := by simp [s₂]
      linarith
    have htriv := neg_re_logDeriv_sq_eq_one_le_log hq2 hsq (s := s₂) hs₂_gt1
    have hmul : C_ζ * Real.log (|2 * t| + 2) ≤ C_ζ * L :=
      mul_le_mul_of_nonneg_left hlog2t (by positivity)
    have h341 := three_four_one_logDeriv_LFunction_nonneg χ (σ := 1 + η) (by linarith) t
    have hgap : 1 / (8 * η) ≤ 4 * (10 / (11 * η)) - 3 * (1 / η) - 1 / (2 * η) := by
      have : 4 * (10 / (11 * η)) - 3 * (1 / η) - 1 / (2 * η) - 1 / (8 * η) = 1 / (88 * η) := by
        field_simp [hη_pos.ne']; ring
      linarith [show 0 ≤ 1 / (88 * η) by positivity]
    have hlogM_nn : 0 ≤ Real.log M := by
      have hM2 : 2 ≤ M := by dsimp only [M]; rw [le_div_iff₀ hη_pos]; linarith
      exact Real.log_nonneg (by linarith)
    exact hno_bound (by linarith)
  · obtain ⟨h1_pair_bd, hM2⟩ := pair_zero_logDeriv_LFunction_le hq3 hne hsq hL0 hs_lt1 ht_ne
      hη_pos hη_le h1mβ_le ht_small
    have h11_nn :
        0 ≤ -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re +
          -(logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re := by
      have h := re_logDeriv_riemannZeta_add_re_logDeriv_LFunction_nonpos χ
        (s := ((1 + η : ℝ) : ℂ)) (by simpa using hη_pos)
      simp only [Complex.ofReal_re] at h
      linarith
    have hgap : 1 / (8 * η) ≤ 4 / (3 * η) - 1 / η := by
      have : 4 / (3 * η) - 1 / η - 1 / (8 * η) = 5 / (24 * η) := by
        field_simp [hη_pos.ne']; ring
      linarith [show 0 ≤ 5 / (24 * η) by positivity]
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hCL_nn : 0 ≤ (C_ζ + 2) * L := by positivity
    exact hno_bound (by linarith)

/-! ### Section 3: Galois Gauss-Sum Realization and Siegel's Real-Zero Lower Bound -/

private lemma exists_int_char_of_isQuadratic {q : ℕ}
    {χ : DirichletCharacter ℂ q} (hquad : χ.IsQuadratic) :
    ∃ ψ : DirichletCharacter ℤ q,
      ψ.IsQuadratic ∧ ψ.ringHomComp (Int.castRingHom ℂ) = χ := by
  classical
  let f : ZMod q → ℤ := fun a ↦ if χ a = 1 then 1 else if χ a = -1 then -1 else 0
  have hf_cast : ∀ a : ZMod q, ((f a : ℤ) : ℂ) = χ a := fun a ↦ by
    rcases hquad a with h0 | h1 | hm1
    · simp [f, h0, show (0 : ℂ) ≠ -1 by norm_num]
    · simp [f, h1]
    · simp [f, hm1, show (-1 : ℂ) ≠ 1 by norm_num]
  have hf_quad : ∀ a : ZMod q, f a = 0 ∨ f a = 1 ∨ f a = -1 := fun a ↦ by
    dsimp only [f]; split_ifs <;> simp
  let ψ : DirichletCharacter ℤ q :=
    { toFun := f
      map_one' := Int.cast_injective (α := ℂ) (by rw [hf_cast, map_one, Int.cast_one])
      map_mul' := fun a b ↦ Int.cast_injective (α := ℂ)
        (by rw [hf_cast, map_mul, Int.cast_mul, hf_cast, hf_cast])
      map_nonunit' := fun a ha ↦ Int.cast_injective (α := ℂ)
        (by rw [hf_cast, MulChar.map_nonunit χ ha, Int.cast_zero]) }
  exact ⟨ψ, hf_quad, MulChar.ext fun u ↦ hf_cast u⟩

private lemma exists_unit_ne_one_of_ne_one {q : ℕ} {ψ : DirichletCharacter ℤ q} (hψ : ψ ≠ 1) :
    ∃ u : (ZMod q)ˣ, ψ u ≠ 1 := by
  by_contra hall
  push Not at hall
  exact hψ (MulChar.ext fun u ↦ by simpa using hall u)

private lemma eq_of_isQuadratic_unit_eq_one_iff {q : ℕ}
    {ψ₁ ψ₂ : DirichletCharacter ℤ q} (h₁ : ψ₁.IsQuadratic) (h₂ : ψ₂.IsQuadratic)
    (hker : ∀ u : (ZMod q)ˣ, ψ₁ u = 1 ↔ ψ₂ u = 1) :
    ψ₁ = ψ₂ := by
  ext u
  have hu1 : ψ₁ (u : ZMod q) ≠ 0 := fun h0 ↦ not_isUnit_zero (h0 ▸ u.isUnit.map ψ₁)
  have hu2 : ψ₂ (u : ZMod q) ≠ 0 := fun h0 ↦ not_isUnit_zero (h0 ▸ u.isUnit.map ψ₂)
  rcases h₁ (u : ZMod q) with h0 | h_one | h_neg
  · exact absurd h0 hu1
  · rw [h_one, (hker u).mp h_one]
  · have hn1 : ψ₁ (u : ZMod q) ≠ 1 := by rw [h_neg]; decide
    have hn2 : ψ₂ (u : ZMod q) ≠ 1 := fun h ↦ hn1 ((hker u).mpr h)
    rcases h₂ (u : ZMod q) with h20 | h21 | h2m
    · exact absurd h20 hu2
    · exact absurd h21 hn2
    · rw [h_neg, h2m]

private lemma finrank_adjoin_gaussSum_eq_two {q : ℕ} [NeZero q]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K]
    {ψ : DirichletCharacter ℤ q} (hψ_prim : ψ.IsPrimitive) (hψ_quad : ψ.IsQuadratic)
    (hψ_ne1 : ψ ≠ 1) :
    let hζ := IsCyclotomicExtension.zeta_spec q ℚ K
    Module.finrank ℚ ℚ⟮gaussSumOfPrimitiveRoot ψ hζ⟯ = 2 := by
  intro hζ
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q} ℚ K
  set g : K := gaussSumOfPrimitiveRoot ψ hζ
  have hg_sq : g ^ 2 = ((ψ (-1) * (q : ℤ) : ℤ) : K) := by
    rw [gaussSumOfPrimitiveRoot_sq ψ hψ_prim hψ_quad hζ, ZMod.card]
    simp [MulChar.ringHomComp_apply]
  obtain ⟨u₀, hu₀⟩ := exists_unit_ne_one_of_ne_one hψ_ne1
  let σ₀ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod q K).symm u₀
  have hσ₀_not_stab : σ₀ ∉ MulAction.stabilizer Gal(K/ℚ) g := by
    rw [mem_stabilizer_gaussSumOfPrimitiveRoot_iff_changeLevel ψ hψ_prim dvd_rfl hζ σ₀]
    simpa [σ₀, changeLevel_self] using hu₀
  have hg_int : IsIntegral ℚ g := Algebra.IsIntegral.isIntegral g
  rw [IntermediateField.adjoin.finrank hg_int]
  set m : ℚ := ((ψ (-1) * (q : ℤ) : ℤ) : ℚ)
  have hdvd_min : minpoly ℚ g ∣ Polynomial.X ^ 2 - Polynomial.C m := by
    refine minpoly.dvd ℚ g ?_
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, m,
      Rat.cast_intCast, hg_sq, sub_self]
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C m).Monic :=
    Polynomial.monic_X_pow_sub_C m (by norm_num)
  have hdeg_le : (minpoly ℚ g).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd_min hmonic.ne_zero).trans
      (Polynomial.natDegree_X_pow_sub_C (n := 2) (a := m)).le
  have hdeg_pos : 0 < (minpoly ℚ g).natDegree := minpoly.natDegree_pos hg_int
  have hdeg_ne1 : (minpoly ℚ g).natDegree ≠ 1 := fun h1 ↦ by
    have hfin1 : Module.finrank ℚ ℚ⟮g⟯ = 1 := by rw [IntermediateField.adjoin.finrank hg_int, h1]
    have hbot : (⊥ : IntermediateField ℚ K) = ℚ⟮g⟯ :=
      IntermediateField.eq_of_le_of_finrank_eq bot_le (by rw [IntermediateField.finrank_bot, hfin1])
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (hbot ▸ mem_adjoin_simple_self ℚ g)
    apply hσ₀_not_stab
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, ← hr, AlgEquiv.commutes]
  omega

private lemma exists_quadratic_numberField_of_isCyclotomicExtension {q : ℕ} [NeZero q]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (hF : Module.finrank ℚ F = 2),
      (NumberField.discr F).natAbs = q ∧
      ∀ s : ℂ, χ.LFunction s =
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (NumberField.discr F)
          (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩)).LFunction s := by
  obtain ⟨ψ, hψ_quad, hψ_comp⟩ :=
    exists_int_char_of_isQuadratic (MulChar.isQuadratic_iff_sq_eq_one.mpr hsq)
  have hψ_prim : ψ.IsPrimitive :=
    (isPrimitive_ringHomComp_iff ψ (Int.castRingHom ℂ) Int.cast_injective).mp (hψ_comp ▸ hχ)
  have hψ_ne1 : ψ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mp (hψ_comp ▸ hne)
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q} ℚ K
  let hζ := IsCyclotomicExtension.zeta_spec q ℚ K
  set g : K := gaussSumOfPrimitiveRoot ψ hζ
  set F : IntermediateField ℚ K := ℚ⟮g⟯
  have hF2 : Module.finrank ℚ F = 2 :=
    finrank_adjoin_gaussSum_eq_two (K := K) hψ_prim hψ_quad hψ_ne1
  let _ : Algebra.IsQuadraticExtension ℚ F := ⟨hF2⟩
  set D : ℤ := NumberField.discr F
  have hD : Int.IsFundamentalDiscr D := NumberField.QuadraticField.isFundamentalDiscr_discr F
  let _ : NeZero D.natAbs := hD.neZero_natAbs
  obtain ⟨xF, hxF_sq⟩ := NumberField.QuadraticField.exists_sq_eq_discr F
  set x : K := (xF : K)
  have hx_mem_F : x ∈ F := xF.property
  have hx_sq : x ^ 2 = (D : K) := by
    dsimp only [x, D]
    exact_mod_cast hxF_sq
  have hx_mem_cyc : x ∈ ℚ⟮IsCyclotomicExtension.zeta q ℚ K⟯ := by
    have htop : ℚ⟮IsCyclotomicExtension.zeta q ℚ K⟯ = ⊤ := by
      simpa using IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    rw [htop]; trivial
  have hdvd : D.natAbs ∣ q :=
    (TauCeti.Multiquadratic.mem_adjoin_simple_iff_natAbs_dvd (NeZero.pos q) hζ hD hx_sq).mp
      hx_mem_cyc
  have hζ_D : IsPrimitiveRoot (IsCyclotomicExtension.zeta q ℚ K ^ (q / D.natAbs)) D.natAbs := by
    simpa only [Nat.div_div_self hdvd (NeZero.ne q)] using
      hζ.pow_of_dvd (Nat.div_ne_zero_iff_of_dvd hdvd |>.mpr ⟨NeZero.ne q, NeZero.ne _⟩)
        (Nat.div_dvd_of_dvd hdvd)
  set χ_D := TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD
  set g_D : K := gaussSumOfPrimitiveRoot χ_D hζ_D
  have hg_D_sq : g_D ^ 2 = (D : K) :=
    TauCeti.Multiquadratic.gaussSumOfPrimitiveRoot_fundamentalDiscriminantChar_sq hD hζ_D
  have hχ_D_prim : χ_D.IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantChar hD
  have hD_ne1 : D ≠ 1 := fun h1 ↦
    NumberField.QuadraticField.not_isSquare_discr F
      (by change IsSquare D; rw [h1]; exact IsSquare.one)
  have hχ_D_ne1 : χ_D ≠ 1 := by
    dsimp only [χ_D]
    rw [← TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_int hD, ne_eq,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]
    exact hD_ne1
  have hadj_gD_le : ℚ⟮g_D⟯ ≤ F := by
    have hadj_eq : ℚ⟮g_D⟯ = ℚ⟮x⟯ := by
      apply TauCeti.IntermediateField.adjoin_eq_adjoin_of_forall_sq_eq
      · rintro _ rfl; exact ⟨x, Set.mem_singleton x, hg_D_sq.trans hx_sq.symm⟩
      · rintro _ rfl; exact ⟨g_D, Set.mem_singleton g_D, hx_sq.trans hg_D_sq.symm⟩
    rw [hadj_eq, adjoin_simple_le_iff]; exact hx_mem_F
  have hadj_gD_ne_bot : ℚ⟮g_D⟯ ≠ ⊥ := fun hbot ↦ by
    obtain ⟨v₀, hv₀⟩ := exists_unit_ne_one_of_ne_one hχ_D_ne1
    obtain ⟨w₀, hw₀⟩ := ZMod.unitsMap_surjective hdvd v₀
    let τ₀ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod q K).symm w₀
    have hτ₀_fix : τ₀ ∈ ℚ⟮g_D⟯.fixingSubgroup := by
      rw [hbot, IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact τ₀.commutes r
    rw [fixingSubgroup_adjoin_simple,
      mem_stabilizer_gaussSumOfPrimitiveRoot_iff_changeLevel χ_D hχ_D_prim hdvd hζ_D τ₀] at hτ₀_fix
    have h1 : IsCyclotomicExtension.Rat.galEquivZMod q K τ₀ = w₀ := MulEquiv.apply_symm_apply _ w₀
    rw [h1, ← MulChar.coe_toUnitHom, changeLevel_toUnitHom, MonoidHom.comp_apply,
      hw₀, MulChar.coe_toUnitHom] at hτ₀_fix
    exact hv₀ hτ₀_fix
  have hadj_gD_eq_F : ℚ⟮g_D⟯ = F := by
    have hpos : 0 < Module.finrank ℚ ℚ⟮g_D⟯ := Module.finrank_pos
    have hle2 : Module.finrank ℚ ℚ⟮g_D⟯ ≤ 2 :=
      (LinearMap.finrank_le_finrank_of_injective
        (f := (Subalgebra.inclusion hadj_gD_le).toLinearMap)
        (Subalgebra.inclusion_injective hadj_gD_le)).trans_eq hF2
    have hne1 : Module.finrank ℚ ℚ⟮g_D⟯ ≠ 1 := fun h1 ↦
      hadj_gD_ne_bot (IntermediateField.eq_of_le_of_finrank_eq bot_le
        (by rw [IntermediateField.finrank_bot, h1])).symm
    exact IntermediateField.eq_of_le_of_finrank_eq hadj_gD_le (by omega)
  have hstab_eq : MulAction.stabilizer Gal(K/ℚ) g = MulAction.stabilizer Gal(K/ℚ) g_D := by
    rw [← fixingSubgroup_adjoin_simple g, ← fixingSubgroup_adjoin_simple g_D, hadj_gD_eq_F]
  have hψ_eq : ψ = changeLevel hdvd χ_D := by
    refine eq_of_isQuadratic_unit_eq_one_iff hψ_quad ?_ fun u ↦ ?_
    · intro a
      by_cases ha : IsUnit a
      · obtain ⟨u, rfl⟩ := ha
        rw [← MulChar.coe_toUnitHom, changeLevel_toUnitHom, MonoidHom.comp_apply,
          MulChar.coe_toUnitHom]
        exact TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hD _
      · exact Or.inl (MulChar.map_nonunit _ ha)
    · let σ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod q K).symm u
      have h1 := mem_stabilizer_gaussSumOfPrimitiveRoot_iff_changeLevel ψ hψ_prim dvd_rfl hζ σ
      have h2 := mem_stabilizer_gaussSumOfPrimitiveRoot_iff_changeLevel χ_D hχ_D_prim hdvd hζ_D σ
      rw [hstab_eq] at h1
      simpa [σ, changeLevel_self] using h1.symm.trans h2
  have hq_eq : D.natAbs = q := by
    have hc := congrArg DirichletCharacter.conductor hψ_eq
    rw [(isPrimitive_def _).mp hψ_prim, conductor_changeLevel,
      (isPrimitive_def _).mp hχ_D_prim] at hc
    exact hc.symm
  refine ⟨F, inferInstance, inferInstance, hF2, hq_eq, fun s ↦ ?_⟩
  set χ_F := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  have hχ_eq_change : χ = changeLevel hdvd χ_F := by
    rw [← hψ_comp, hψ_eq]; ext u
    simp only [MulChar.ringHomComp_apply, eq_intCast]
    rw [← MulChar.coe_toUnitHom (changeLevel hdvd χ_D) u, changeLevel_toUnitHom,
      ← MulChar.coe_toUnitHom (changeLevel hdvd χ_F) u, changeLevel_toUnitHom,
      MonoidHom.comp_apply, MonoidHom.comp_apply, MulChar.coe_toUnitHom, MulChar.coe_toUnitHom]
    simp [χ_F, χ_D]
  have hχ_F_ne1 : χ_F ≠ 1 := fun h1 ↦ by
    rw [h1, map_one] at hχ_eq_change
    exact hne hχ_eq_change
  rw [hχ_eq_change, LFunction_changeLevel hdvd χ_F (Or.inl hχ_F_ne1)]
  have hprod1 : ∏ p ∈ q.primeFactors, (1 - χ_F p * (p : ℂ) ^ (-s)) = 1 :=
    prod_eq_one fun p hp ↦ by
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ D.natAbs := hq_eq ▸ Nat.dvd_of_mem_primeFactors hp
      have hzero : χ_F p = 0 :=
        MulChar.map_nonunit _ fun hu ↦ (ZMod.isUnit_prime_iff_not_dvd hp_prime).mp hu hp_dvd
      simp [hzero]
  rw [hprod1, mul_one]

/-- **Galois Gauss-sum realization of primitive real Dirichlet characters**: every primitive
nonprincipal complex Dirichlet character `χ` modulo `q` satisfying `χ ^ 2 = 1` arises from a
quadratic number field `F` of discriminant `d_F` with `|d_F| = q` and
`χ.LFunction = (fundamentalDiscriminantCharCast ℂ (NumberField.discr F) _).LFunction`. -/
theorem exists_quadratic_numberField_of_isPrimitive_sq_eq_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (hF : Module.finrank ℚ F = 2),
      (NumberField.discr F).natAbs = q ∧
      ∀ s : ℂ, χ.LFunction s =
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (NumberField.discr F)
          (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF⟩)).LFunction s := by
  let _ : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  exact exists_quadratic_numberField_of_isCyclotomicExtension (CyclotomicField q ℚ) hχ hne hsq

/-- **Siegel's real-zero lower bound for primitive quadratic Dirichlet $L$-functions**: for every
`η > 0`, there exists `C_η > 0` such that for every modulus `q`, every primitive nonprincipal
real character `χ : DirichletCharacter ℂ q` (`χ ^ 2 = 1`), and every real zero `β ∈ (0, 1)` of
`χ.LFunction`, we have `C_η * (q : ℝ) ^ (-η) ≤ 1 - β`. -/
theorem siegel_zero_lower_bound {η : ℝ} (hη : 0 < η) :
    ∃ C_η : ℝ, 0 < C_η ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
        ∀ {β : ℝ}, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          C_η * (q : ℝ) ^ (-η) ≤ 1 - β := by
  obtain ⟨C, hC_pos, hsiegel⟩ := NumberField.BrauerSiegel.siegel_quadratic_zero_lower_bound hη
  refine ⟨C, hC_pos, fun {q} _ χ hχ hne hsq {β} hβ0 hβ1 hLβ ↦ ?_⟩
  obtain ⟨F, _, _, hF2, hdiscr_eq, hL_eq⟩ :=
    exists_quadratic_numberField_of_isPrimitive_sq_eq_one hχ hne hsq
  have hLF_zero :
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (NumberField.discr F)
        (@NumberField.QuadraticField.isFundamentalDiscr_discr F _ _ ⟨hF2⟩)).LFunction
        (β : ℂ) = 0 := by
    rwa [← hL_eq (β : ℂ)]
  have hβ_ne0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hβ_ne1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ1.ne
  have hfac := NumberField.BrauerSiegel.dedekindZetaMulSubOne_eq_mul_LFunction_of_finrank_eq_two
    hF2 (s := (β : ℂ)) (by simpa using hβ0)
  rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hβ_ne0 hβ_ne1, hLF_zero, mul_zero] at hfac
  have hζF_zero : NumberField.Hecke.dedekindZetaCont F (β : ℂ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ_ne1)
  have hbd := hsiegel F hF2 hβ0 hβ1 hζF_zero
  rwa [hdiscr_eq] at hbd

/-! ### Section 4: Combined Unconditional Polylogarithmic Zero-Free Region -/

private lemma re_le_one_sub_polylog_of_zero {A c₀ C_η c₁ : ℝ} (hA : 0 < A) (hc₀ : 0 < c₀)
    (hCη : 0 < C_η) (hc₁_le1 : c₁ ≤ c₀ / (2 * A + Real.log 5 + 1)) (hc₁_le2 : c₁ ≤ C_η)
    (hclass : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 →
      ∀ {s : ℂ}, 1 - c₀ / Real.log ((q : ℝ) * (|s.im| + 4)) ≤ s.re →
        χ.LFunction s = 0 → χ ^ 2 = 1 ∧ s.im = 0)
    (hsiegel : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
      ∀ {β : ℝ}, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        C_η * (q : ℝ) ^ (-(1 / (2 * A))) ≤ 1 - β)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {X : ℝ} (hX : 2 ≤ X) (hqX : (q : ℝ) ≤ (Real.log X) ^ A)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hsim : |s.im| ≤ Real.exp (Real.sqrt (Real.log X))) (hLs : χ.LFunction s = 0) :
    s.re ≤ 1 - c₁ / Real.sqrt (Real.log X) := by
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  set LX : ℝ := Real.log X
  have hLX_pos : 0 < LX := Real.log_pos (by linarith)
  have hLX_gt1 : 1 < LX := by
    by_contra hle1; push Not at hle1
    have hpow_le1 : LX ^ A ≤ 1 := Real.rpow_le_one hLX_pos.le hle1 hA.le
    linarith
  set S : ℝ := Real.sqrt LX
  have hS_gt1 : 1 < S := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hLX_gt1
  have hS_pos : 0 < S := by linarith
  by_cases hex : χ ^ 2 = 1 ∧ s.im = 0
  · obtain ⟨hsq, him0⟩ := hex
    have hs_real : ((s.re : ℝ) : ℂ) = s := Complex.ext rfl (by simp [him0])
    have hLre : χ.LFunction (s.re : ℂ) = 0 := by rwa [hs_real]
    have hbd := hsiegel χ hχ hne hsq hs0 hs1 hLre
    have hrpow_ge : (LX ^ A) ^ (-(1 / (2 * A))) ≤ (q : ℝ) ^ (-(1 / (2 * A))) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hqX (neg_nonpos.mpr (by positivity))
    have hrpow_eq : (LX ^ A) ^ (-(1 / (2 * A))) = 1 / S := by
      rw [← Real.rpow_mul hLX_pos.le,
        show A * -(1 / (2 * A)) = -(1 / 2 : ℝ) by field_simp [hA.ne'],
        Real.rpow_neg hLX_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have h1 : c₁ / S ≤ C_η * (q : ℝ) ^ (-(1 / (2 * A))) := by
      rw [div_eq_mul_inv, ← one_div, ← hrpow_eq]
      exact mul_le_mul hc₁_le2 hrpow_ge (by positivity) hCη.le
    linarith
  · have hlt : s.re < 1 - c₀ / Real.log ((q : ℝ) * (|s.im| + 4)) := by
      by_contra hge; push Not at hge
      exact hex (hclass χ hχ hne hge hLs)
    have hlog_q : Real.log (q : ℝ) ≤ 2 * A * S := by
      have h1 : Real.log (q : ℝ) ≤ Real.log (LX ^ A) := Real.log_le_log (by linarith) hqX
      rw [Real.log_rpow hLX_pos] at h1
      have hsq : LX = S ^ 2 := by dsimp only [S]; exact (Real.sq_sqrt hLX_pos.le).symm
      have h2 : Real.log LX = 2 * Real.log S := by rw [hsq, Real.log_pow]; simp
      rw [h2] at h1
      have h3 : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS_pos]
      have h4 : A * (2 * Real.log S) ≤ 2 * A * S := by
        calc A * (2 * Real.log S) ≤ A * (2 * S) :=
              mul_le_mul_of_nonneg_left (by linarith) hA.le
          _ = 2 * A * S := by ring
      linarith
    have hlog_t : Real.log (|s.im| + 4) ≤ (Real.log 5 + 1) * S := by
      have hexp_ge1 : 1 ≤ Real.exp S := Real.one_le_exp hS_pos.le
      have h1 : Real.log (|s.im| + 4) ≤ Real.log (5 * Real.exp S) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (Real.exp_pos S).ne', Real.log_exp] at h1
      have hlog5_le : Real.log 5 * 1 ≤ Real.log 5 * S :=
        mul_le_mul_of_nonneg_left hS_gt1.le (Real.log_nonneg (by norm_num))
      linarith
    have hQ_gt1 : 1 < (q : ℝ) * (|s.im| + 4) := by
      have ht4 : (4 : ℝ) ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
      have h12 : (12 : ℝ) ≤ (q : ℝ) * (|s.im| + 4) := by
        calc (12 : ℝ) = 3 * 4 := by norm_num
          _ ≤ (q : ℝ) * (|s.im| + 4) := mul_le_mul hq_real ht4 (by norm_num) (by linarith)
      linarith
    have hlog_Q_pos : 0 < Real.log ((q : ℝ) * (|s.im| + 4)) := Real.log_pos hQ_gt1
    have hlog_Q_le : Real.log ((q : ℝ) * (|s.im| + 4)) ≤ (2 * A + Real.log 5 + 1) * S := by
      rw [Real.log_mul (by linarith) (by positivity)]
      linarith
    have hdiv_ge : c₁ / S ≤ c₀ / Real.log ((q : ℝ) * (|s.im| + 4)) := by
      calc c₁ / S ≤ (c₀ / (2 * A + Real.log 5 + 1)) / S :=
            div_le_div_of_nonneg_right hc₁_le1 hS_pos.le
        _ = c₀ / ((2 * A + Real.log 5 + 1) * S) := div_div _ _ _
        _ ≤ c₀ / Real.log ((q : ℝ) * (|s.im| + 4)) :=
            div_le_div_of_nonneg_left hc₀.le hlog_Q_pos hlog_Q_le
    linarith

/-- **Unconditional symmetric polylogarithmic zero-free strip**: for every `A > 0`, there exists
`c₁ > 0` such that for every primitive nonprincipal Dirichlet character `χ` modulo `q`, every
`X ≥ 2` with `q ≤ (log X) ^ A`, and every nontrivial zero `s` of `χ.LFunction` (`0 < s.re < 1`)
with `|s.im| ≤ exp(√(log X))`, we have
`c₁ / √(log X) ≤ s.re ∧ s.re ≤ 1 - c₁ / √(log X)`. -/
theorem exists_polylog_zero_free_region {A : ℝ} (hA : 0 < A) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 →
        ∀ {X : ℝ}, 2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ A →
          ∀ {s : ℂ}, 0 < s.re → s.re < 1 →
            |s.im| ≤ Real.exp (Real.sqrt (Real.log X)) →
            χ.LFunction s = 0 →
            c₁ / Real.sqrt (Real.log X) ≤ s.re ∧ s.re ≤ 1 - c₁ / Real.sqrt (Real.log X) := by
  obtain ⟨c₀, hc₀_pos, hclass⟩ := exists_classical_zero_free_region
  obtain ⟨C_η, hCη_pos, hsiegel⟩ := siegel_zero_lower_bound (η := 1 / (2 * A)) (by positivity)
  have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  set c₁ : ℝ := min (1 / 2) (min (c₀ / (2 * A + Real.log 5 + 1)) C_η)
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (lt_min (by positivity) hCη_pos)
  have hc₁_le1 : c₁ ≤ c₀ / (2 * A + Real.log 5 + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc₁_le2 : c₁ ≤ C_η := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₁, hc₁_pos, fun {q} _ χ hχ hne {X} hX hqX {s} hs0 hs1 hsim hLs ↦ ?_⟩
  have hub := re_le_one_sub_polylog_of_zero hA hc₀_pos hCη_pos hc₁_le1 hc₁_le2 hclass hsiegel
    hχ hne hX hqX hs0 hs1 hsim hLs
  set s' : ℂ := 1 - conj s
  have hs'_zero : χ.LFunction s' = 0 := LFunction_one_sub_conj_eq_zero hχ hne hLs hs0 hs1
  have hs'_re : s'.re = 1 - s.re := by simp [s']
  have hs'_im : |s'.im| = |s.im| := by simp [s']
  have hub' := re_le_one_sub_polylog_of_zero hA hc₀_pos hCη_pos hc₁_le1 hc₁_le2 hclass hsiegel
    hχ hne hX hqX (s := s') (by rw [hs'_re]; linarith) (by rw [hs'_re]; linarith)
    (by rwa [hs'_im]) hs'_zero
  rw [hs'_re] at hub'
  exact ⟨by linarith, hub⟩

/-- **Unconditional right-half-plane polylogarithmic nonvanishing**: for every `A > 0`, there
exists `c₁ > 0` such that for every primitive nonprincipal Dirichlet character `χ` modulo `q`,
every `X ≥ 2` with `q ≤ (log X) ^ A`, and every `s : ℂ` satisfying
`1 - c₁ / √(log X) < s.re` and `|s.im| ≤ exp(√(log X))`, we have `χ.LFunction s ≠ 0`. -/
theorem LFunction_ne_zero_of_gt_one_sub_div_sqrt_log {A : ℝ} (hA : 0 < A) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 →
        ∀ {X : ℝ}, 2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ A →
          ∀ {s : ℂ}, 1 - c₁ / Real.sqrt (Real.log X) < s.re →
            |s.im| ≤ Real.exp (Real.sqrt (Real.log X)) →
            χ.LFunction s ≠ 0 := by
  obtain ⟨c₁', hc₁'_pos, hstrip⟩ := exists_polylog_zero_free_region hA
  set c₁ : ℝ := min (1 / 2) c₁'
  refine ⟨c₁, lt_min (by norm_num) hc₁'_pos, fun {q} _ χ hχ hne {X} hX hqX {s} hre hsim hLs ↦ ?_⟩
  by_cases hs1 : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) hs1 hLs
  push Not at hs1
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hLX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hLX_gt1 : 1 < Real.log X := by
    by_contra hle1; push Not at hle1
    have hpow_le1 : (Real.log X) ^ A ≤ 1 := Real.rpow_le_one hLX_pos.le hle1 hA.le
    linarith
  have hS_gt1 : 1 < Real.sqrt (Real.log X) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hLX_gt1
  have hdiv_lt : c₁ / Real.sqrt (Real.log X) < 1 / 2 := by
    calc c₁ / Real.sqrt (Real.log X) ≤ (1 / 2) / Real.sqrt (Real.log X) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ < (1 / 2) / 1 := div_lt_div_of_pos_left (by norm_num) zero_lt_one hS_gt1
      _ = 1 / 2 := div_one _
  have hbd := (hstrip χ hχ hne hX hqX (by linarith) hs1 hsim hLs).2
  have hc₁_le : c₁ / Real.sqrt (Real.log X) ≤ c₁' / Real.sqrt (Real.log X) :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  linarith

/-! ### Section 5: Trivial-Zero Sharpness Witnesses -/

/-- Every even primitive nonprincipal Dirichlet character `χ` has a trivial zero at `s = 0`. -/
theorem LFunction_zero_eq_zero_of_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    χ.LFunction 0 = 0 := by
  by_contra hnz
  have h0 := (dirichletZeroOrder_eq_zero_iff hne).mpr hnz
  rw [dirichletZeroOrder_zero_of_even hχ hne he] at h0
  exact one_ne_zero h0

/-- **Sharpness of `0 < s.re` at `s = 0`**: there exists an explicit even primitive quadratic
nonprincipal character modulo `5` whose $L$-function vanishes at `s = 0`, showing that the
hypothesis `0 < s.re` cannot be omitted from the lower bound `c₁ / √(log X) ≤ s.re` in
`exists_polylog_zero_free_region`. -/
theorem exists_even_primitive_LFunction_zero_eq_zero :
    ∃ χ : DirichletCharacter ℂ 5,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧ χ.Even ∧ χ.LFunction 0 = 0 := by
  have hD5 : Int.IsFundamentalDiscr 5 := Int.isFundamentalDiscr_iff_squarefree.mpr <|
    Or.inl ⟨by decide, (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).squarefree⟩
  let χ : DirichletCharacter ℂ 5 := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ 5 hD5
  have hprim : χ.IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD5
  have hne1 : χ ≠ 1 := by
    rw [ne_eq, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]; decide
  have hsq : χ ^ 2 = 1 :=
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD5).sq_eq_one
  have heven : χ.Even := by
    change χ (-1) = 1
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one]
    norm_num
  exact ⟨χ, hprim, hne1, hsq, heven, LFunction_zero_eq_zero_of_even hprim hne1 heven⟩

/-- **Sharpness of `0 < s.re` at `s = -1`**: there exists an explicit odd primitive quadratic
nonprincipal character modulo `4` whose $L$-function vanishes at `s = -1`, witnessing an odd
trivial zero on the negative real axis. -/
theorem exists_odd_primitive_LFunction_neg_one_eq_zero :
    ∃ χ : DirichletCharacter ℂ 4,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧ χ.Odd ∧ χ.LFunction (-1) = 0 := by
  have hDm4 : Int.IsFundamentalDiscr (-4) := Int.isFundamentalDiscr_iff_squarefree.mpr <|
    Or.inr ⟨by decide, by simp, by decide⟩
  let χ : DirichletCharacter ℂ 4 :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-4) hDm4
  have hprim : χ.IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hDm4
  have hne1 : χ ≠ 1 := by
    rw [ne_eq, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]; decide
  have hsq : χ ^ 2 = 1 :=
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hDm4).sq_eq_one
  have hodd : χ.Odd := by
    change χ (-1) = -1
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one]
    norm_num
  have hzero : χ.LFunction (-1) = 0 := by
    simpa using hodd.LFunction_neg_two_mul_nat_sub_one 0
  exact ⟨χ, hprim, hne1, hsq, hodd, hzero⟩

end DirichletCharacter

end
