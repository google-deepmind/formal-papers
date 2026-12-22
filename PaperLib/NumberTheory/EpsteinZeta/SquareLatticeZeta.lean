module

public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import PaperLib.NumberTheory.Analytic.GaussCircle.JacobiTwoSquares
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.LSeries.Convolution

/-!
# Lorenz--Hardy Square-Lattice Epstein Zeta Factorization

Arithmetic-analytic factorization of the two-dimensional square-lattice Epstein zeta series at the
origin into four times the product of the Riemann zeta function $\zeta(s)$ and the Dirichlet beta
function $\beta(s) = L(s, \chi_4)$, combining
`PaperLib.GaussianInt.twoSquaresCount_eq_four_mul_sum_divisors` with Dirichlet $L$-series
convolution.

## Main declarations

* `SquareLattice.summable_epsteinZeta_origin`: absolute convergence of
  $\sum_{(m, n) \neq (0, 0)} (m^2 + n^2)^{-s}$ on the half-plane $\mathrm{Re}(s) > 1$.
* `SquareLattice.epsteinZeta_origin_eq_four_mul_riemannZeta_mul_dirichletBeta`: **Lorenz--Hardy
  Factorization** $\sum_{(m, n) \neq (0, 0)} (m^2 + n^2)^{-s} = 4\,\zeta(s)\,\beta(s)$ for
  $\mathrm{Re}(s) > 1$.
* `SquareLattice.summable_real_epsteinZeta_origin`: summability of the real square-lattice Epstein
  zeta series $\sum_{(m, n) \neq (0, 0)} (m^2 + n^2)^{-\sigma}$ for real $\sigma > 1$.
* `SquareLattice.real_epsteinZeta_origin_eq`: real-valued Lorenz--Hardy factorization
  $\sum_{(m, n) \neq (0, 0)} (m^2 + n^2)^{-\sigma} = 4\,\mathrm{Re}\,\zeta(\sigma)\,
  \mathrm{Re}\,\beta(\sigma)$ for real $\sigma > 1$.
* `SquareLattice.epsteinZeta_origin_three_eq`, `SquareLattice.real_epsteinZeta_origin_three_eq`:
  complex and real specializations at $s = 3 / 2$ ($\nu = 3$).

## References

* Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, Filipp N. Rybakov, *Zeta expansion for
  long-range interactions under periodic boundary conditions with applications to
  micromagnetics*, arXiv:2509.26274 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SquareLattice

open scoped LSeries.notation

section EpsteinHelpers

private def latticeNormNat (p : {p : ℤ × ℤ // p ≠ 0}) : ℕ :=
  (p.val.1 ^ 2 + p.val.2 ^ 2).natAbs

private lemma latticeNormNat_pos (p : {p : ℤ × ℤ // p ≠ 0}) : 0 < latticeNormNat p := by
  have hne : p.val.1 ≠ 0 ∨ p.val.2 ≠ 0 := by
    by_contra h; push Not at h; exact p.property (Prod.ext h.1 h.2)
  have hpos : 0 < p.val.1 ^ 2 + p.val.2 ^ 2 := by
    rcases hne with h1 | h2
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg p.val.2]
    · linarith [sq_nonneg p.val.1, sq_pos_of_ne_zero h2]
  exact Int.natAbs_pos.mpr hpos.ne'

private lemma latticeNormNat_ne_zero (p : {p : ℤ × ℤ // p ≠ 0}) : latticeNormNat p ≠ 0 :=
  (latticeNormNat_pos p).ne'

private lemma natCast_latticeNormNat (p : {p : ℤ × ℤ // p ≠ 0}) :
    ((latticeNormNat p : ℕ) : ℂ) = (p.val.1 : ℂ) ^ 2 + (p.val.2 : ℂ) ^ 2 := by
  have hnonneg : 0 ≤ p.val.1 ^ 2 + p.val.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcast : ((latticeNormNat p : ℕ) : ℤ) = p.val.1 ^ 2 + p.val.2 ^ 2 :=
    Int.natAbs_of_nonneg hnonneg
  exact_mod_cast hcast

private def fiberEquivNormShell {k : ℕ} (hk : k ≠ 0) :
    {p : {p : ℤ × ℤ // p ≠ 0} // latticeNormNat p = k} ≃ GaussianInt.normShellFinset k where
  toFun p := ⟨⟨p.val.val.1, p.val.val.2⟩, GaussianInt.mem_normShellFinset.mpr (by
    have hnonneg : 0 ≤ p.val.val.1 ^ 2 + p.val.val.2 ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp : latticeNormNat p.val = k := p.property
    rw [Zsqrtd.norm_def]
    have hcast : (p.val.val.1 ^ 2 + p.val.val.2 ^ 2 : ℤ) = k := by
      rw [← Int.natAbs_of_nonneg hnonneg]; exact congrArg Int.ofNat hp
    linarith [sq p.val.val.1, sq p.val.val.2])⟩
  invFun z := ⟨⟨(z.val.re, z.val.im), fun h0 ↦ by
    have hz := GaussianInt.mem_normShellFinset.mp z.property
    have hre : z.val.re = 0 := congrArg Prod.fst h0
    have him : z.val.im = 0 := congrArg Prod.snd h0
    simp [Zsqrtd.norm_def, hre, him] at hz
    exact hk (by exact_mod_cast hz.symm)⟩, by
    have hz := GaussianInt.mem_normShellFinset.mp z.property
    rw [Zsqrtd.norm_def] at hz
    change ((z.val.re ^ 2 + z.val.im ^ 2).natAbs : ℕ) = k
    have hsq : z.val.re ^ 2 + z.val.im ^ 2 = (k : ℤ) := by
      linarith [sq z.val.re, sq z.val.im]
    rw [hsq, Int.natAbs_natCast]⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
  right_inv z := Subtype.ext (by ext <;> rfl)

private lemma fiber_tsum_eq_term (s : ℂ) (k : ℕ) :
    ∑' p : latticeNormNat ⁻¹' {k},
      (1 : ℂ) / ((p.val.val.1 : ℂ) ^ 2 + (p.val.val.2 : ℂ) ^ 2) ^ s =
    LSeries.term (fun n ↦ (PaperLib.GaussianInt.twoSquaresCount n : ℂ)) s k := by
  rcases eq_or_ne k 0 with rfl | hk
  · have : IsEmpty (latticeNormNat ⁻¹' {0}) :=
      ⟨fun p ↦ latticeNormNat_ne_zero p.val p.property⟩
    rw [tsum_empty, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hk]
    have hterm : ∀ p : latticeNormNat ⁻¹' {k},
        (1 : ℂ) / ((p.val.val.1 : ℂ) ^ 2 + (p.val.val.2 : ℂ) ^ 2) ^ s = (1 : ℂ) / (k : ℂ) ^ s := by
      intro p
      have hp : ((latticeNormNat p.val : ℕ) : ℂ) = (k : ℂ) := congrArg Nat.cast p.property
      rw [← natCast_latticeNormNat p.val, hp]
    simp_rw [hterm]
    let _ : Fintype (latticeNormNat ⁻¹' {k}) :=
      Fintype.ofEquiv _ (fiberEquivNormShell hk).symm
    have hcard : Nat.card (latticeNormNat ⁻¹' {k}) = PaperLib.GaussianInt.twoSquaresCount k :=
      (Nat.card_congr (fiberEquivNormShell hk)).trans
        (by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe,
            ← PaperLib.GaussianInt.twoSquaresCount_def])
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard,
      nsmul_eq_mul, mul_one_div]

private lemma twoSquaresCount_cplx_eq_four_mul_conv {k : ℕ} (hk : k ≠ 0) :
    (PaperLib.GaussianInt.twoSquaresCount k : ℂ) =
      4 * ((1 : ℕ → ℂ) ⍟ (PaperLib.DirichletBeta.dirichletBetaChar ·)) k := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hjac := congrArg (Int.cast : ℤ → ℂ)
    (PaperLib.GaussianInt.twoSquaresCount_eq_four_mul_sum_divisors hk1)
  push_cast at hjac
  rw [hjac, LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal'
    (f := fun x y ↦ (1 : ℕ → ℂ) x * PaperLib.DirichletBeta.dirichletBetaChar y)]
  simp [PaperLib.DirichletBeta.dirichletBetaChar_apply]

private lemma LSeriesSummable_twoSquaresCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (PaperLib.GaussianInt.twoSquaresCount n : ℂ)) s := by
  have hbase : LSeriesSummable ((1 : ℕ → ℂ) ⍟ (PaperLib.DirichletBeta.dirichletBetaChar ·)) s :=
    LSeriesSummable.convolution (LSeriesSummable_one_iff.mpr hs)
      (PaperLib.DirichletBeta.dirichletBetaChar.LSeriesSummable_of_one_lt_re hs)
  have hconv : LSeriesSummable
      (fun n ↦ 4 * ((1 : ℕ → ℂ) ⍟ (PaperLib.DirichletBeta.dirichletBetaChar ·)) n) s := by
    refine (hbase.mul_left 4).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, mul_div_assoc]
  exact (LSeriesSummable_congr s (fun hn ↦ twoSquaresCount_cplx_eq_four_mul_conv hn)).mpr hconv

end EpsteinHelpers

/-- For $\mathrm{Re}(s) > 1$, the two-dimensional square-lattice Epstein zeta series
$\sum_{(m, n) \neq (0, 0)} (m^2 + n^2)^{-s}$ converges absolutely. -/
theorem summable_epsteinZeta_origin {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      (1 : ℂ) / ((p.val.1 : ℂ) ^ 2 + (p.val.2 : ℂ) ^ 2) ^ s) := by
  refine Summable.of_norm ?_
  rw [← (Equiv.sigmaFiberEquiv latticeNormNat).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun k ↦ ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · have : IsEmpty {x : {p : ℤ × ℤ // p ≠ 0} // latticeNormNat x = 0} :=
        ⟨fun p ↦ latticeNormNat_ne_zero p.val p.property⟩
      exact summable_empty
    · let fint : Fintype {x : {p : ℤ × ℤ // p ≠ 0} // latticeNormNat x = k} :=
        Fintype.ofEquiv _ (fiberEquivNormShell hk).symm
      exact (@hasSum_fintype _ _ _ _ fint _).summable
  · refine (LSeriesSummable_twoSquaresCount hs).norm.congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have : IsEmpty {x : {p : ℤ × ℤ // p ≠ 0} // latticeNormNat x = 0} :=
        ⟨fun p ↦ latticeNormNat_ne_zero p.val p.property⟩
      rw [tsum_empty, LSeries.term_zero, norm_zero]
    · simp only [Equiv.sigmaFiberEquiv_apply]
      have hnorm : ∀ p : {x : {p : ℤ × ℤ // p ≠ 0} // latticeNormNat x = k},
          ‖(1 : ℂ) / ((p.val.val.1 : ℂ) ^ 2 + (p.val.val.2 : ℂ) ^ 2) ^ s‖ =
            ‖(1 : ℂ) / (k : ℂ) ^ s‖ := by
        intro p
        have hp : ((latticeNormNat p.val : ℕ) : ℂ) = (k : ℂ) := congrArg Nat.cast p.property
        rw [← natCast_latticeNormNat p.val, hp]
      simp_rw [hnorm]
      let _ : Fintype {x : {p : ℤ × ℤ // p ≠ 0} // latticeNormNat x = k} :=
        Fintype.ofEquiv _ (fiberEquivNormShell hk).symm
      have hcard : Nat.card {x : {p : ℤ × ℤ // p ≠ 0} // latticeNormNat x = k} =
          PaperLib.GaussianInt.twoSquaresCount k :=
        (Nat.card_congr (fiberEquivNormShell hk)).trans
          (by
            rw [Nat.card_eq_fintype_card, Fintype.card_coe,
              ← PaperLib.GaussianInt.twoSquaresCount_def])
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard,
        nsmul_eq_mul, LSeries.term_of_ne_zero hk, norm_div, norm_div, norm_one,
        Complex.norm_natCast]
      ring

/-- **Lorenz--Hardy square-lattice Epstein zeta factorization**: for $\mathrm{Re}(s) > 1$,
\[
  \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}} \frac{1}{(m^2 + n^2)^s}
  = 4\,\zeta(s)\,\beta(s).
\] -/
theorem epsteinZeta_origin_eq_four_mul_riemannZeta_mul_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    ∑' p : {p : ℤ × ℤ // p ≠ 0},
      (1 : ℂ) / ((p.val.1 : ℂ) ^ 2 + (p.val.2 : ℂ) ^ 2) ^ s =
    4 * riemannZeta s * PaperLib.DirichletBeta.dirichletBeta s := by
  have hfib := ((summable_epsteinZeta_origin hs).hasSum.tsum_fiberwise latticeNormNat).tsum_eq
  calc ∑' p : {p : ℤ × ℤ // p ≠ 0},
        (1 : ℂ) / ((p.val.1 : ℂ) ^ 2 + (p.val.2 : ℂ) ^ 2) ^ s
      = ∑' k : ℕ, ∑' p : latticeNormNat ⁻¹' {k},
          (1 : ℂ) / ((p.val.val.1 : ℂ) ^ 2 + (p.val.val.2 : ℂ) ^ 2) ^ s := hfib.symm
    _ = LSeries (fun n ↦ (PaperLib.GaussianInt.twoSquaresCount n : ℂ)) s := by
          simp_rw [fiber_tsum_eq_term]; rfl
    _ = LSeries (fun n ↦ 4 * ((1 : ℕ → ℂ) ⍟
          (PaperLib.DirichletBeta.dirichletBetaChar ·)) n) s :=
          LSeries_congr (fun hn ↦ twoSquaresCount_cplx_eq_four_mul_conv hn) s
    _ = 4 * LSeries ((1 : ℕ → ℂ) ⍟ (PaperLib.DirichletBeta.dirichletBetaChar ·)) s := by
          simp only [LSeries, ← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · simp [LSeries.term_of_ne_zero hn, mul_div_assoc]
    _ = 4 * (LSeries 1 s * LSeries (PaperLib.DirichletBeta.dirichletBetaChar ·) s) := by
          rw [LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
            (PaperLib.DirichletBeta.dirichletBetaChar.LSeriesSummable_of_one_lt_re hs)]
    _ = 4 * riemannZeta s * PaperLib.DirichletBeta.dirichletBeta s := by
          rw [LSeries_one_eq_riemannZeta hs,
            PaperLib.DirichletBeta.LSeries_dirichletBetaChar_eq_dirichletBeta hs, mul_assoc]

/-- Summability of the real two-dimensional square-lattice Epstein zeta series for $\sigma > 1$. -/
theorem summable_real_epsteinZeta_origin {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      (1 : ℝ) / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ σ) := by
  rw [← Complex.summable_ofReal]
  refine (summable_epsteinZeta_origin (s := (σ : ℂ)) (by simpa using hσ)).congr fun p ↦ ?_
  have hnonneg : (0 : ℝ) ≤ (p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2 := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hnonneg]
  push_cast
  rfl

/-- Real-valued Lorenz--Hardy square-lattice Epstein zeta factorization for $\sigma > 1$:
\[
  \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}} \frac{1}{(m^2 + n^2)^\sigma}
  = 4\,\mathrm{Re}\,\zeta(\sigma)\,\mathrm{Re}\,\beta(\sigma).
\] -/
theorem real_epsteinZeta_origin_eq {σ : ℝ} (hσ : 1 < σ) :
    ∑' p : {p : ℤ × ℤ // p ≠ 0},
      (1 : ℝ) / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ σ =
    4 * (riemannZeta (σ : ℂ)).re * (PaperLib.DirichletBeta.dirichletBeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hbeta_im : (PaperLib.DirichletBeta.dirichletBeta (σ : ℂ)).im = 0 :=
    PaperLib.DirichletBeta.dirichletBeta_ofReal_im σ
  have hzeta_im : (riemannZeta (σ : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hσ
  have hre_rhs : (4 * riemannZeta (σ : ℂ) * PaperLib.DirichletBeta.dirichletBeta (σ : ℂ)).re =
      4 * (riemannZeta (σ : ℂ)).re * (PaperLib.DirichletBeta.dirichletBeta (σ : ℂ)).re := by
    simp [Complex.mul_re, hzeta_im, hbeta_im]
  have hsum_cplx := summable_epsteinZeta_origin hs
  have hre_lhs := congrArg Complex.re
    (epsteinZeta_origin_eq_four_mul_riemannZeta_mul_dirichletBeta hs)
  rw [hre_rhs, Complex.re_tsum hsum_cplx] at hre_lhs
  refine Eq.trans ?_ hre_lhs
  refine tsum_congr fun p ↦ ?_
  have hnonneg : (0 : ℝ) ≤ (p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2 := by positivity
  have hcast : (((1 : ℝ) / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ σ : ℝ) : ℂ) =
      (1 : ℂ) / ((p.val.1 : ℂ) ^ 2 + (p.val.2 : ℂ) ^ 2) ^ (σ : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hnonneg]
    push_cast; rfl
  rw [← hcast, Complex.ofReal_re]

/-- Specialization of the Lorenz--Hardy square-lattice Epstein zeta factorization at $s = 3/2$
($\nu = 3$):
\[
  \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}} \frac{1}{(m^2 + n^2)^{3/2}}
  = 4\,\zeta(3/2)\,\beta(3/2).
\] -/
theorem epsteinZeta_origin_three_eq :
    ∑' p : {p : ℤ × ℤ // p ≠ 0},
      (1 : ℂ) / ((p.val.1 : ℂ) ^ 2 + (p.val.2 : ℂ) ^ 2) ^ (3 / 2 : ℂ) =
    4 * riemannZeta (3 / 2) * PaperLib.DirichletBeta.dirichletBeta (3 / 2) :=
  epsteinZeta_origin_eq_four_mul_riemannZeta_mul_dirichletBeta (by norm_num)

/-- Real-valued specialization of the Lorenz--Hardy square-lattice Epstein zeta factorization at
exponent $3/2$ ($\nu = 3$):
\[
  \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}} \frac{1}{(m^2 + n^2)^{3/2}}
  = 4\,\mathrm{Re}\,\zeta(3/2)\,\mathrm{Re}\,\beta(3/2).
\] -/
theorem real_epsteinZeta_origin_three_eq :
    ∑' p : {p : ℤ × ℤ // p ≠ 0},
      (1 : ℝ) / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) =
    4 * (riemannZeta (3 / 2)).re * (PaperLib.DirichletBeta.dirichletBeta (3 / 2)).re := by
  have h := real_epsteinZeta_origin_eq (σ := 3 / 2) (by norm_num)
  have h32 : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; rfl
  rwa [h32] at h

end SquareLattice
