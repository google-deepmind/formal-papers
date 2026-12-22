module

public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Dubiner Distance Comparison, Chebyshev Meshes, and Ehlich--Zeller Inequalities

This module develops Chebyshev zero and extrema meshes on $[-1, 1]$ and $[a, b]$, the affine and
subperiodic trigonometric Chebyshev maps, angle-covering estimates on $[0, \pi]$, Dubiner's
$\arccos$-MVT comparison lemma for functions satisfying $\lvert f' \rvert \le L \sqrt{M^2 - f^2}$,
real algebraic Ehlich--Zeller inequalities on $[-1, 1]$ and $[a, b]$, and full-period real
trigonometric Szegő--Bernstein and Ehlich--Zeller inequalities, with sharpness witnesses.

## Main declarations

* `Polynomial.Chebyshev.chebyshevZeroPoints`, `_def`, `mem_chebyshevZeroPoints_iff`,
  `chebyshevZeroPoints_subset_Icc`, `chebyshevZeroPoints_eq_image_chebyshevZeroNode`,
  `card_chebyshevZeroPoints_le`, `eval_T_eq_zero_of_mem_chebyshevZeroPoints`:
  $N$ first-kind Chebyshev zero nodes in $[-1, 1]$.
* `Polynomial.Chebyshev.chebyshevExtremaPoints`, `_def`, `mem_chebyshevExtremaPoints_iff`,
  `chebyshevExtremaPoints_subset_Icc`, `chebyshevExtremaPoints_eq_image_clenshawCurtisNode`,
  `card_chebyshevExtremaPoints_le`: $N + 1$ Chebyshev--Lobatto extrema nodes in $[-1, 1]$.
* `Polynomial.Chebyshev.chebyshevMeshConst`, `_def`, `chebyshevMeshConst_pos`,
  `one_lt_chebyshevMeshConst`, `chebyshevMeshConst_two`, `tendsto_chebyshevMeshConst_one`:
  $c_m = (\cos(\pi/(2m)))^{-1}$.
* `Polynomial.Chebyshev.affineChebyshevMap`, `_def`, `affineChebyshevMap_mem_Icc`,
  `surjOn_affineChebyshevMap`, `trigChebyshevMap`, `_def`, `trigChebyshevMap_mem_Icc`,
  `trigChebyshevMap_zero_length`, `surjOn_trigChebyshevMap`,
  `trigChebyshevMap_of_sub_eq_two_pi`: interval transport maps.
* `Polynomial.Chebyshev.exists_mem_Icc_abs_sub_chebyshevZeroAngle_le`,
  `exists_mem_range_abs_sub_chebyshevExtremaAngle_le`: angle covering on $[0, \pi]$.
* `Polynomial.Chebyshev.mul_cos_le_abs_of_abs_deriv_le_sqrt`: Dubiner's $\arccos$-MVT lemma.
* `Polynomial.Chebyshev.sSup_abs_eval_Icc_le_chebyshevZeroPoints`,
  `sSup_abs_eval_Icc_le_chebyshevExtremaPoints`,
  `sSup_abs_eval_Icc_le_image_affine_chebyshevZeroPoints`,
  `sSup_abs_eval_Icc_le_image_affine_chebyshevExtremaPoints` (and `_nat`): real algebraic
  Ehlich--Zeller inequalities.
* `Polynomial.Chebyshev.szego_bernstein_trig`,
  `sSup_abs_Icc_le_image_trig_chebyshevZeroPoints`,
  `sSup_abs_Icc_le_image_trig_chebyshevExtremaPoints` (and `_nat`): full-period trigonometric
  Szegő--Bernstein and Ehlich--Zeller inequalities.
* `Polynomial.Chebyshev.chebyshevZeroPoints_two_sharp_T_one`,
  `chebyshevZeroPoints_four_sharp_T_two`, `not_exists_const_chebyshevZeroPoints_self`,
  `chebyshevExtremaPoints_one_insufficient_witness`,
  `trig_chebyshevExtremaPoints_two_sharp_failure_sin`: sharpness and failure witnesses.

## References

* Leokadia Bialas-Ciez, Dimitri Jordan Kenne, Alvise Sommariva, Marco Vianello, *Chebyshev
  admissible meshes and Lebesgue constants of complex polynomial projections*, arXiv:2311.06511
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped Polynomial Topology

namespace Polynomial.Chebyshev

/-! ### Chebyshev zero points, Chebyshev extrema points, and mesh constant -/

/-- The finite set of $N$ first-kind Chebyshev zero points
$\cos((2j - 1)\pi / (2N))$ ($1 \le j \le N$) in $[-1, 1]$. -/
def chebyshevZeroPoints (N : ℕ) : Finset ℝ :=
  (Finset.Icc 1 N).image fun j : ℕ ↦ Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (N : ℝ)))

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevZeroPoints`. -/
theorem chebyshevZeroPoints_def (N : ℕ) :
    chebyshevZeroPoints N =
      (Finset.Icc 1 N).image fun j : ℕ ↦
        Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (N : ℝ))) := by rfl

/-- Characterization of membership in `Polynomial.Chebyshev.chebyshevZeroPoints`. -/
theorem mem_chebyshevZeroPoints_iff (N : ℕ) (x : ℝ) :
    x ∈ chebyshevZeroPoints N ↔
      ∃ j ∈ Finset.Icc 1 N, Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (N : ℝ))) = x := by
  rw [chebyshevZeroPoints_def, Finset.mem_image]

/-- When $N = 0$, `Polynomial.Chebyshev.chebyshevZeroPoints 0` is empty. -/
@[simp, grind =] theorem chebyshevZeroPoints_zero : chebyshevZeroPoints 0 = ∅ := by
  rw [chebyshevZeroPoints_def]; simp

/-- Every point of `Polynomial.Chebyshev.chebyshevZeroPoints N` lies in $[-1, 1]$. -/
theorem chebyshevZeroPoints_subset_Icc (N : ℕ) :
    (chebyshevZeroPoints N : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro x hx; rcases (mem_chebyshevZeroPoints_iff N x).mp hx with ⟨j, _, rfl⟩
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- For $N \ge 1$, `Polynomial.Chebyshev.chebyshevZeroPoints N` equals the image of
`Polynomial.Chebyshev.chebyshevZeroNode (N - 1)`. -/
theorem chebyshevZeroPoints_eq_image_chebyshevZeroNode {N : ℕ} (hN : 1 ≤ N) :
    chebyshevZeroPoints N = Finset.univ.image (chebyshevZeroNode (N - 1)) := by
  have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  ext x; rw [mem_chebyshevZeroPoints_iff, Finset.mem_image]; constructor
  · rintro ⟨j, hj, rfl⟩; obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [chebyshevZeroNode_def]; refine congrArg Real.cos ?_
    rw [show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by rw [Nat.cast_sub hj1, Nat.cast_one], hNcast]; ring
  · rintro ⟨k, -, rfl⟩
    refine ⟨(k : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [chebyshevZeroNode_def]; refine congrArg Real.cos ?_; push_cast; rw [hNcast]; ring

/-- For $N \ge 1$, `Polynomial.Chebyshev.chebyshevZeroPoints N` is nonempty. -/
theorem chebyshevZeroPoints_nonempty {N : ℕ} (hN : 1 ≤ N) : (chebyshevZeroPoints N).Nonempty := by
  rw [chebyshevZeroPoints_eq_image_chebyshevZeroNode hN]
  exact Finset.Nonempty.image Finset.univ_nonempty _

/-- Cardinality upper bound $\lvert \mathcal{T}_N^{\mathrm{zero}} \rvert \le N$. -/
theorem card_chebyshevZeroPoints_le (N : ℕ) : (chebyshevZeroPoints N).card ≤ N := by
  rw [chebyshevZeroPoints_def]; exact Finset.card_image_le.trans (by simp)

/-- The finite set of $N + 1$ Chebyshev--Lobatto extrema points
$\cos(j\pi / N)$ ($0 \le j \le N$) in $[-1, 1]$. -/
def chebyshevExtremaPoints (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image fun j : ℕ ↦ Real.cos ((j : ℝ) * Real.pi / (N : ℝ))

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevExtremaPoints`. -/
theorem chebyshevExtremaPoints_def (N : ℕ) :
    chebyshevExtremaPoints N =
      (Finset.range (N + 1)).image fun j : ℕ ↦ Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) := by rfl

/-- Characterization of membership in `Polynomial.Chebyshev.chebyshevExtremaPoints`. -/
theorem mem_chebyshevExtremaPoints_iff (N : ℕ) (x : ℝ) :
    x ∈ chebyshevExtremaPoints N ↔
      ∃ j ∈ Finset.range (N + 1), Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) = x := by
  rw [chebyshevExtremaPoints_def, Finset.mem_image]

/-- When $N = 0$, `Polynomial.Chebyshev.chebyshevExtremaPoints 0` is the singleton $\{1\}$. -/
@[simp, grind =] theorem chebyshevExtremaPoints_zero : chebyshevExtremaPoints 0 = {1} := by
  rw [chebyshevExtremaPoints_def]; simp

/-- Every point of `Polynomial.Chebyshev.chebyshevExtremaPoints N` lies in $[-1, 1]$. -/
theorem chebyshevExtremaPoints_subset_Icc (N : ℕ) :
    (chebyshevExtremaPoints N : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro x hx; rcases (mem_chebyshevExtremaPoints_iff N x).mp hx with ⟨j, _, rfl⟩
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- `Polynomial.Chebyshev.chebyshevExtremaPoints N` equals the image of
`Polynomial.Chebyshev.clenshawCurtisNode N`. -/
theorem chebyshevExtremaPoints_eq_image_clenshawCurtisNode (N : ℕ) :
    chebyshevExtremaPoints N = Finset.univ.image (clenshawCurtisNode N) := by
  ext x; rw [mem_chebyshevExtremaPoints_iff, Finset.mem_image]; constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, clenshawCurtisNode_eq_cos N _⟩
  · rintro ⟨k, -, rfl⟩
    exact ⟨(k : ℕ), Finset.mem_range.mpr k.isLt, (clenshawCurtisNode_eq_cos N k).symm⟩

/-- `Polynomial.Chebyshev.chebyshevExtremaPoints N` is always nonempty. -/
theorem chebyshevExtremaPoints_nonempty (N : ℕ) : (chebyshevExtremaPoints N).Nonempty := by
  rw [chebyshevExtremaPoints_eq_image_clenshawCurtisNode N]
  exact Finset.Nonempty.image Finset.univ_nonempty _

/-- The endpoint $1$ always belongs to `Polynomial.Chebyshev.chebyshevExtremaPoints N`. -/
@[simp] theorem one_mem_chebyshevExtremaPoints (N : ℕ) : (1 : ℝ) ∈ chebyshevExtremaPoints N :=
  (mem_chebyshevExtremaPoints_iff N 1).mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), by simp⟩

/-- Cardinality upper bound $\lvert \mathcal{T}_N^{\mathrm{ext}} \rvert \le N + 1$. -/
theorem card_chebyshevExtremaPoints_le (N : ℕ) : (chebyshevExtremaPoints N).card ≤ N + 1 := by
  rw [chebyshevExtremaPoints_def]; exact Finset.card_image_le.trans (by simp)

/-- The Ehlich--Zeller mesh constant $c_m = (\cos(\pi / (2m)))^{-1}$. -/
def chebyshevMeshConst (m : ℝ) : ℝ := (Real.cos (Real.pi / (2 * m)))⁻¹

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevMeshConst`. -/
theorem chebyshevMeshConst_def (m : ℝ) :
    chebyshevMeshConst m = (Real.cos (Real.pi / (2 * m)))⁻¹ := by rfl

private lemma cos_pi_div_two_mul_pos_and_lt_one {m : ℝ} (hm : 1 < m) :
    0 < Real.cos (Real.pi / (2 * m)) ∧ Real.cos (Real.pi / (2 * m)) < 1 := by
  have hpos : 0 < Real.pi / (2 * m) := div_pos Real.pi_pos (by positivity)
  have hlt : Real.pi / (2 * m) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩, ?_⟩
  rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (hlt.le.trans (div_le_self Real.pi_pos.le one_le_two)) hpos

/-- Positivity of the mesh constant $c_m > 0$ for $m > 1$. -/
theorem chebyshevMeshConst_pos {m : ℝ} (hm : 1 < m) : 0 < chebyshevMeshConst m := by
  rw [chebyshevMeshConst_def]; exact inv_pos.mpr (cos_pi_div_two_mul_pos_and_lt_one hm).1

/-- Strict bound $1 < c_m$ for $m > 1$. -/
theorem one_lt_chebyshevMeshConst {m : ℝ} (hm : 1 < m) : 1 < chebyshevMeshConst m := by
  rw [chebyshevMeshConst_def]
  have h := cos_pi_div_two_mul_pos_and_lt_one hm; exact (one_lt_inv₀ h.1).mpr h.2

/-- Exact value of the mesh constant at $m = 2$: $c_2 = \sqrt{2}$. -/
@[simp, grind =] theorem chebyshevMeshConst_two : chebyshevMeshConst 2 = Real.sqrt 2 := by
  rw [chebyshevMeshConst_def, show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring,
    Real.cos_pi_div_four, inv_div]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hs]; linarith [Real.mul_self_sqrt zero_le_two]

/-- Asymptotic convergence $c_m \to 1$ as $m \to \infty$. -/
theorem tendsto_chebyshevMeshConst_one : Filter.Tendsto chebyshevMeshConst Filter.atTop (𝓝 1) := by
  have harg : Filter.Tendsto (fun m : ℝ ↦ Real.pi / (2 * m)) Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.const_mul_atTop zero_lt_two Filter.tendsto_id)).const_mul Real.pi
  have hcos : Filter.Tendsto (fun m : ℝ ↦ Real.cos (Real.pi / (2 * m))) Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp harg
  have heq : (fun m : ℝ ↦ (Real.cos (Real.pi / (2 * m)))⁻¹) = chebyshevMeshConst :=
    _root_.funext fun m ↦ (chebyshevMeshConst_def m).symm
  have hinv := hcos.inv₀ one_ne_zero; rwa [heq, inv_one] at hinv

/-! ### Affine and subperiodic trigonometric Chebyshev maps -/

/-- The affine map $\sigma_{\mathrm{alg}}(u) = \frac{b - a}{2} u + \frac{a + b}{2}$ sending
$[-1, 1]$ onto $[a, b]$. -/
def affineChebyshevMap (a b u : ℝ) : ℝ := (b - a) / 2 * u + (a + b) / 2

/-- Definitional formula for `Polynomial.Chebyshev.affineChebyshevMap`. -/
theorem affineChebyshevMap_def (a b u : ℝ) :
    affineChebyshevMap a b u = (b - a) / 2 * u + (a + b) / 2 := by rfl

/-- Evaluation of `affineChebyshevMap a b` at $-1$. -/
@[simp, grind =] theorem affineChebyshevMap_neg_one (a b : ℝ) :
    affineChebyshevMap a b (-1) = a := by rw [affineChebyshevMap_def]; ring

/-- Evaluation of `affineChebyshevMap a b` at $1$. -/
@[simp, grind =] theorem affineChebyshevMap_one (a b : ℝ) :
    affineChebyshevMap a b 1 = b := by rw [affineChebyshevMap_def]; ring

/-- Evaluation of `affineChebyshevMap a b` at $0$. -/
@[simp, grind =] theorem affineChebyshevMap_zero (a b : ℝ) :
    affineChebyshevMap a b 0 = (a + b) / 2 := by rw [affineChebyshevMap_def]; ring

/-- On $[-1, 1]$, `affineChebyshevMap (-1) 1` is the identity. -/
@[simp, grind =] theorem affineChebyshevMap_neg_one_one (u : ℝ) :
    affineChebyshevMap (-1) 1 u = u := by rw [affineChebyshevMap_def]; ring

/-- On a degenerate interval $[a, a]$, `affineChebyshevMap a a` is constant $a$. -/
@[simp, grind =] theorem affineChebyshevMap_self (a u : ℝ) :
    affineChebyshevMap a a u = a := by rw [affineChebyshevMap_def]; ring

/-- For $a \le b$, `affineChebyshevMap a b` maps $[-1, 1]$ into $[a, b]$. -/
theorem affineChebyshevMap_mem_Icc {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    affineChebyshevMap a b u ∈ Set.Icc a b := by
  rw [affineChebyshevMap_def]; have hba : 0 ≤ (b - a) / 2 := by linarith
  exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

/-- For $a \le b$, `affineChebyshevMap a b` surjects $[-1, 1]$ onto $[a, b]$. -/
theorem surjOn_affineChebyshevMap {a b : ℝ} (hab : a ≤ b) :
    Set.SurjOn (affineChebyshevMap a b) (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) := by
  intro t ht
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨0, ⟨by norm_num, by norm_num⟩,
      by rw [affineChebyshevMap_zero, le_antisymm ht.2 ht.1]; ring⟩
  · have hba : 0 < b - a := sub_pos.mpr hlt
    refine ⟨(2 * t - (a + b)) / (b - a), ?_, ?_⟩
    · rw [Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [affineChebyshevMap_def]; field_simp [hba.ne']; ring

/-- The subperiodic trigonometric Chebyshev map
$\sigma_{\mathrm{trig}}(u) = 2 \arcsin(u \sin((b - a) / 4)) + \frac{a + b}{2}$. -/
def trigChebyshevMap (a b u : ℝ) : ℝ :=
  2 * Real.arcsin (u * Real.sin ((b - a) / 4)) + (a + b) / 2

/-- Definitional formula for `Polynomial.Chebyshev.trigChebyshevMap`. -/
theorem trigChebyshevMap_def (a b u : ℝ) :
    trigChebyshevMap a b u = 2 * Real.arcsin (u * Real.sin ((b - a) / 4)) + (a + b) / 2 := by rfl

/-- On a zero-length interval $[a, a]$, `trigChebyshevMap a a` is constant $a$. -/
@[simp, grind =] theorem trigChebyshevMap_self (a u : ℝ) : trigChebyshevMap a a u = a := by
  rw [trigChebyshevMap_def]; simp only [sub_self, zero_div, Real.sin_zero, mul_zero,
    Real.arcsin_zero]; ring

/-- When $a = b$, `trigChebyshevMap a b u` collapses to $a$. -/
theorem trigChebyshevMap_zero_length {a b : ℝ} (hab : a = b) (u : ℝ) :
    trigChebyshevMap a b u = a := by subst hab; exact trigChebyshevMap_self a u

/-- For $a \le b$ with $b - a \le 2\pi$, `trigChebyshevMap a b` maps $[-1, 1]$ into $[a, b]$. -/
theorem trigChebyshevMap_mem_Icc {a b u : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) : trigChebyshevMap a b u ∈ Set.Icc a b := by
  let ω : ℝ := (b - a) / 4
  have hω0 : 0 ≤ ω := by dsimp [ω]; linarith
  have hω_le : ω ≤ Real.pi / 2 := by dsimp [ω]; linarith
  have hsin_nn : 0 ≤ Real.sin ω := Real.sin_nonneg_of_mem_Icc
    ⟨hω0, hω_le.trans (div_le_self Real.pi_pos.le one_le_two)⟩
  have harc_ω : Real.arcsin (Real.sin ω) = ω :=
    Real.arcsin_sin (by linarith [Real.pi_pos, hω0]) hω_le
  have hlo : -ω ≤ Real.arcsin (u * Real.sin ω) := by
    nth_rw 1 [← harc_ω]; rw [← Real.arcsin_neg]; exact Real.arcsin_le_arcsin (by nlinarith [hu.1])
  have hhi : Real.arcsin (u * Real.sin ω) ≤ ω := by
    nth_rw 2 [← harc_ω]; exact Real.arcsin_le_arcsin (by nlinarith [hu.2])
  rw [trigChebyshevMap_def]; exact ⟨by dsimp [ω] at hlo; linarith, by dsimp [ω] at hhi; linarith⟩

/-- For $a \le b$ with $b - a \le 2\pi$, `trigChebyshevMap a b` surjects $[-1, 1]$ onto $[a, b]$. -/
theorem surjOn_trigChebyshevMap {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi) :
    Set.SurjOn (trigChebyshevMap a b) (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) := by
  intro t ht
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, by rw [trigChebyshevMap_self, le_antisymm ht.2 ht.1]⟩
  · let ω : ℝ := (b - a) / 4; have hω_le : ω ≤ Real.pi / 2 := by dsimp [ω]; linarith
    have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi (by dsimp [ω]; linarith)
      (hω_le.trans_lt (by linarith [Real.pi_pos]))
    let φ : ℝ := (t - (a + b) / 2) / 2
    have hφ_mem : φ ∈ Set.Icc (-ω) ω :=
      ⟨by dsimp [ω, φ]; linarith [ht.1], by dsimp [ω, φ]; linarith [ht.2]⟩
    have hφ_half : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hφ_mem.1, hω_le], by linarith [hφ_mem.2, hω_le]⟩
    refine ⟨Real.sin φ / Real.sin ω, ?_, ?_⟩
    · rw [Set.mem_Icc, le_div_iff₀ hsin_pos, div_le_iff₀ hsin_pos]
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hω_le]) hφ_half.2 hφ_mem.1
      have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two hφ_half.1 hω_le hφ_mem.2
      rw [Real.sin_neg] at h1; exact ⟨by linarith, by linarith⟩
    · rw [trigChebyshevMap_def, div_mul_cancel₀ _ hsin_pos.ne',
        Real.arcsin_sin hφ_half.1 hφ_half.2]; dsimp [φ]; ring

/-- Full-period simplification: when $b - a = 2\pi$ and $\theta \in [0, \pi]$,
`trigChebyshevMap a b (Real.cos θ) = b - 2 θ`. -/
theorem trigChebyshevMap_of_sub_eq_two_pi {a b : ℝ} (hba : b - a = 2 * Real.pi)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) : trigChebyshevMap a b (Real.cos θ) = b - 2 * θ := by
  rw [trigChebyshevMap_def, show (b - a) / 4 = Real.pi / 2 by linarith,
    Real.sin_pi_div_two, mul_one, ← Real.sin_pi_div_two_sub,
    Real.arcsin_sin (by linarith [hθ.2]) (by linarith [hθ.1])]; linarith

/-! ### Angle covering lemmas on `[0, π]` -/

/-- Angle covering by $N$ first-kind Chebyshev zero angles on $[0, \pi]$: for $N \ge 1$ and
$\theta \in [0, \pi]$, there is $j \in \{1, \dots, N\}$ with
$\lvert \theta - (2j - 1)\pi / (2N) \rvert \le \pi / (2N)$. -/
theorem exists_mem_Icc_abs_sub_chebyshevZeroAngle_le {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    ∃ j ∈ Finset.Icc 1 N,
      |θ - (2 * (j : ℝ) - 1) * Real.pi / (2 * (N : ℝ))| ≤ Real.pi / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  let x : ℝ := (N : ℝ) * θ / Real.pi
  have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg hN_pos.le hθ.1) hpi.le
  have hx_le : x ≤ N := (div_le_iff₀ hpi).mpr (mul_le_mul_of_nonneg_left hθ.2 hN_pos.le)
  rcases eq_or_lt_of_le hx_le with hx_eq | hx_lt
  · refine ⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩, ?_⟩
    have hθ_eq : θ = Real.pi := mul_left_cancel₀ hN_pos.ne' (by
      dsimp [x] at hx_eq; rwa [div_eq_iff hpi.ne'] at hx_eq)
    rw [hθ_eq, show Real.pi - (2 * (N : ℝ) - 1) * Real.pi / (2 * (N : ℝ)) =
      Real.pi / (2 * (N : ℝ)) by field_simp [hN_pos.ne']; ring, abs_of_nonneg (by positivity)]
  · let k : ℕ := Nat.floor x
    refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, (Nat.floor_lt hx_nn).mpr hx_lt⟩, ?_⟩
    have hkx_lo : (k : ℝ) ≤ x := Nat.floor_le hx_nn
    have hkx_hi : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hθ_lo : (k : ℝ) * Real.pi / (N : ℝ) ≤ θ := by
      dsimp [x] at hkx_lo; rw [le_div_iff₀ hpi] at hkx_lo; rw [div_le_iff₀ hN_pos]; linarith
    have hθ_hi : θ ≤ ((k : ℝ) + 1) * Real.pi / (N : ℝ) := by
      dsimp [x] at hkx_hi; rw [div_lt_iff₀ hpi] at hkx_hi; rw [le_div_iff₀ hN_pos]; linarith
    have hmid : (2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (N : ℝ)) =
        ((k : ℝ) + 1 / 2) * Real.pi / (N : ℝ) := by push_cast; field_simp [hN_pos.ne']; ring
    rw [hmid, abs_le]
    constructor <;> field_simp [hN_pos.ne'] <;> rw [le_div_iff₀ (by positivity)] at * <;>
      nlinarith [hθ_lo, hθ_hi]

/-- Angle covering by $N + 1$ Chebyshev extrema angles on $[0, \pi]$: for $N \ge 1$ and
$\theta \in [0, \pi]$, there is $j \in \{0, \dots, N\}$ with
$\lvert \theta - j\pi / N \rvert \le \pi / (2N)$. -/
theorem exists_mem_range_abs_sub_chebyshevExtremaAngle_le {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    ∃ j ∈ Finset.range (N + 1),
      |θ - (j : ℝ) * Real.pi / (N : ℝ)| ≤ Real.pi / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  let x : ℝ := (N : ℝ) * θ / Real.pi
  have hx_le : x ≤ N := (div_le_iff₀ hpi).mpr (mul_le_mul_of_nonneg_left hθ.2 hN_pos.le)
  have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg hN_pos.le hθ.1) hpi.le
  let j : ℕ := Nat.floor (x + 1 / 2)
  refine ⟨j, Finset.mem_range.mpr ((Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)), ?_⟩
  have hlo : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hhi : x + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
  have hx_abs : |x - j| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show θ - (j : ℝ) * Real.pi / (N : ℝ) = (x - j) * (Real.pi / (N : ℝ)) by
    dsimp [x]; field_simp [hN_pos.ne'], abs_mul, abs_of_nonneg (div_nonneg hpi.le hN_pos.le)]
  calc |x - j| * (Real.pi / (N : ℝ)) ≤ (1 / 2) * (Real.pi / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hx_abs (div_nonneg hpi.le hN_pos.le)
    _ = Real.pi / (2 * (N : ℝ)) := by ring

/-! ### Dubiner's arccos-MVT comparison lemma -/

private lemma arccos_div_sub_le_of_abs_lt {s u M L : ℝ} {f : ℝ → ℝ}
    (hsu : s < u) (hf_cont : ContinuousOn f (Set.Icc s u))
    (hf_diff : ∀ t ∈ Set.Ioo s u, DifferentiableAt ℝ f t)
    (hM_pos : 0 < M) (hf_lt : ∀ t ∈ Set.Ioo s u, |f t| < M)
    (hderiv : ∀ t ∈ Set.Ioo s u, |deriv f t| ≤ L * Real.sqrt (M ^ 2 - f t ^ 2))
    (hfs : f s = M) : Real.arccos (f u / M) ≤ L * (u - s) := by
  let φ : ℝ → ℝ := fun t ↦ Real.arccos (f t / M)
  have hφ_diff : ∀ t ∈ Set.Ioo s u, HasDerivAt φ
      (-(1 / Real.sqrt (1 - (f t / M) ^ 2)) * (deriv f t / M)) t := fun t ht ↦ by
    have hdiv_abs : |f t / M| < 1 := by
      rw [abs_div, abs_of_pos hM_pos]; exact (div_lt_one hM_pos).mpr (hf_lt t ht)
    have hne_neg : f t / M ≠ -1 := fun h ↦ by
      rw [h, abs_neg, abs_one] at hdiv_abs; exact lt_irrefl _ hdiv_abs
    have hne_pos : f t / M ≠ 1 := fun h ↦ by
      rw [h, abs_one] at hdiv_abs; exact lt_irrefl _ hdiv_abs
    have h1 : HasDerivAt (fun x ↦ f x / M) (deriv f t / M) t :=
      (hf_diff t ht).hasDerivAt.div_const M
    exact show HasDerivAt (Real.arccos ∘ fun x ↦ f x / M) _ t from
      (Real.hasDerivAt_arccos hne_neg hne_pos).comp t h1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hsu (hf_cont.div_const M).arccos hφ_diff
  have hsq_pos : 0 < M ^ 2 - f c ^ 2 := by nlinarith [abs_lt.mp (hf_lt c hc)]
  have hsqrt_pos : 0 < Real.sqrt (M ^ 2 - f c ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hsqrt_div : Real.sqrt (1 - (f c / M) ^ 2) = Real.sqrt (M ^ 2 - f c ^ 2) / M := by
    rw [show 1 - (f c / M) ^ 2 = (M ^ 2 - f c ^ 2) / M ^ 2 by field_simp [hM_pos.ne'],
      Real.sqrt_div hsq_pos.le, Real.sqrt_sq hM_pos.le]
  have habs : |-(1 / Real.sqrt (1 - (f c / M) ^ 2)) * (deriv f c / M)| =
      |deriv f c| / Real.sqrt (M ^ 2 - f c ^ 2) := by
    rw [hsqrt_div, abs_mul, abs_neg, abs_div, abs_div, abs_div, abs_one, abs_of_pos hsqrt_pos,
      abs_of_pos hM_pos]
    field_simp [hM_pos.ne', hsqrt_pos.ne']
  have hsub_pos : 0 < u - s := sub_pos.mpr hsu
  have hφu : φ u = -(1 / Real.sqrt (1 - (f c / M) ^ 2)) * (deriv f c / M) * (u - s) := by
    rw [hslope, show φ s = 0 by simp [φ, hfs, div_self hM_pos.ne'], sub_zero,
      div_mul_cancel₀ _ hsub_pos.ne']
  calc Real.arccos (f u / M) = φ u := rfl
    _ ≤ |φ u| := le_abs_self _
    _ = |deriv f c| / Real.sqrt (M ^ 2 - f c ^ 2) * (u - s) := by
        rw [hφu, abs_mul, habs, abs_of_pos hsub_pos]
    _ ≤ L * (u - s) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hsqrt_pos).mpr (hderiv c hc))
        hsub_pos.le

private lemma mul_cos_le_abs_of_lt {α β M L t₁ t₂ : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc α β))
    (hf_diff : ∀ t ∈ Set.Ioo α β, DifferentiableAt ℝ f t)
    (hM_pos : 0 < M) (hf_bdd : ∀ t ∈ Set.Icc α β, |f t| ≤ M) (hL_nn : 0 ≤ L)
    (hderiv : ∀ t ∈ Set.Ioo α β, |deriv f t| ≤ L * Real.sqrt (M ^ 2 - f t ^ 2))
    (ht₁ : t₁ ∈ Set.Icc α β) (ht₂ : t₂ ∈ Set.Icc α β)
    (hft₁ : |f t₁| = M) (hangle : L * |t₁ - t₂| ≤ Real.pi / 2) (ht_lt : t₁ < t₂) :
    M * Real.cos (L * |t₁ - t₂|) ≤ |f t₂| := by
  wlog hft₁_pos : f t₁ = M generalizing f
  · rcases (abs_eq hM_pos.le).mp hft₁ with hpos | hneg
    · exact (hft₁_pos hpos).elim
    · simpa using this (f := fun t ↦ -f t) hf_cont.neg (fun t ht ↦ (hf_diff t ht).neg)
        (fun t ht ↦ by simpa using hf_bdd t ht)
        (fun t ht ↦ by simpa [deriv.neg] using hderiv t ht)
        (by simpa [hneg] using hft₁) (by simp [hneg])
  have hsub_t : Set.Icc t₁ t₂ ⊆ Set.Icc α β := Set.Icc_subset_Icc ht₁.1 ht₂.2
  have hsub_oo : Set.Ioo t₁ t₂ ⊆ Set.Ioo α β := Set.Ioo_subset_Ioo ht₁.1 ht₂.2
  let S₁ : Set ℝ := Set.Icc t₁ t₂ ∩ f ⁻¹' {M}
  have hS₁_bdd : BddAbove S₁ := ⟨t₂, fun _ hx ↦ hx.1.2⟩
  let s₁ : ℝ := sSup S₁
  have hs₁_mem : s₁ ∈ S₁ :=
    ((hf_cont.mono hsub_t).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
      ⟨t₁, ⟨le_rfl, ht_lt.le⟩, hft₁_pos⟩ hS₁_bdd
  have hs₁_eq : f s₁ = M := hs₁_mem.2
  rcases eq_or_lt_of_le hs₁_mem.1.2 with hs₁_eq_t₂ | hs₁_lt_t₂
  · have hft₂_eq : f t₂ = M := hs₁_eq_t₂ ▸ hs₁_eq
    rw [hft₂_eq, abs_of_pos hM_pos]; exact mul_le_of_le_one_right hM_pos.le (Real.cos_le_one _)
  have hlt_M : ∀ t ∈ Set.Ioc s₁ t₂, f t < M := fun t ht ↦ by
    have ht_mem : t ∈ Set.Icc t₁ t₂ := ⟨hs₁_mem.1.1.trans ht.1.le, ht.2⟩
    refine lt_of_le_of_ne ((abs_le.mp (hf_bdd t (hsub_t ht_mem))).2) fun hfeq ↦ ?_
    linarith [le_csSup hS₁_bdd ⟨ht_mem, hfeq⟩, ht.1]
  let S₂ : Set ℝ := Set.Icc s₁ t₂ ∩ f ⁻¹' {-M}
  have hS₂_closed : IsClosed S₂ := (hf_cont.mono (hsub_t.trans'
    (Set.Icc_subset_Icc_left hs₁_mem.1.1))).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton
  have habs_eq : |t₁ - t₂| = t₂ - t₁ := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)]
  by_cases hS₂_ne : S₂.Nonempty
  · have hS₂_bdd : BddBelow S₂ := ⟨s₁, fun _ hx ↦ hx.1.1⟩
    let s₂ : ℝ := sInf S₂
    have hs₂_mem : s₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
    have hs₂_eq : f s₂ = -M := hs₂_mem.2
    have hs₁_lt_s₂ : s₁ < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun heq ↦ by
      have h1 : f s₁ = f s₂ := congrArg f heq; rw [hs₁_eq, hs₂_eq] at h1; linarith
    have hsub_s := (Set.Icc_subset_Icc hs₁_mem.1.1 hs₂_mem.1.2).trans hsub_t
    have hsub_soo := (Set.Ioo_subset_Ioo hs₁_mem.1.1 hs₂_mem.1.2).trans hsub_oo
    have hf_lt : ∀ t ∈ Set.Ioo s₁ s₂, |f t| < M := fun t ht ↦ abs_lt.mpr
      ⟨lt_of_le_of_ne ((abs_le.mp (hf_bdd t (hsub_s ⟨ht.1.le, ht.2.le⟩))).1) fun hfeq ↦ by
        have hinf : s₂ ≤ t := csInf_le hS₂_bdd ⟨⟨ht.1.le, ht.2.le.trans hs₂_mem.1.2⟩, hfeq.symm⟩
        linarith [ht.2], hlt_M t ⟨ht.1, ht.2.le.trans hs₂_mem.1.2⟩⟩
    have harc := arccos_div_sub_le_of_abs_lt hs₁_lt_s₂ (hf_cont.mono hsub_s)
      (fun t ht ↦ hf_diff t (hsub_soo ht)) hM_pos hf_lt (fun t ht ↦ hderiv t (hsub_soo ht))
      hs₁_eq
    have hpi_le : Real.pi ≤ L * (s₂ - s₁) := by
      simpa [hs₂_eq, neg_div, div_self hM_pos.ne'] using harc
    have hle_half : L * (s₂ - s₁) ≤ Real.pi / 2 := calc
      L * (s₂ - s₁) ≤ L * (t₂ - t₁) :=
        mul_le_mul_of_nonneg_left (by linarith [hs₁_mem.1.1, hs₂_mem.1.2]) hL_nn
      _ = L * |t₁ - t₂| := by rw [habs_eq]
      _ ≤ Real.pi / 2 := hangle
    linarith [Real.pi_pos]
  · have hsub_s := (Set.Icc_subset_Icc_left hs₁_mem.1.1).trans hsub_t
    have hsub_soo := (Set.Ioo_subset_Ioo_left hs₁_mem.1.1).trans hsub_oo
    have harc := arccos_div_sub_le_of_abs_lt hs₁_lt_t₂ (hf_cont.mono hsub_s)
      (fun t ht ↦ hf_diff t (hsub_soo ht)) hM_pos (fun t ht ↦ abs_lt.mpr ⟨lt_of_le_of_ne
        ((abs_le.mp (hf_bdd t (hsub_s ⟨ht.1.le, ht.2.le⟩))).1) fun hfeq ↦
          hS₂_ne ⟨t, ⟨ht.1.le, ht.2.le⟩, hfeq.symm⟩, hlt_M t ⟨ht.1, ht.2.le⟩⟩)
      (fun t ht ↦ hderiv t (hsub_soo ht)) hs₁_eq
    have harc_le : Real.arccos (f t₂ / M) ≤ L * |t₁ - t₂| := calc
      Real.arccos (f t₂ / M) ≤ L * (t₂ - s₁) := harc
      _ ≤ L * (t₂ - t₁) := mul_le_mul_of_nonneg_left (by linarith [hs₁_mem.1.1]) hL_nn
      _ = L * |t₁ - t₂| := by rw [habs_eq]
    have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (hangle.trans (div_le_self Real.pi_pos.le one_le_two)) harc_le
    have h2 := abs_le.mp (hf_bdd t₂ ht₂)
    rw [Real.cos_arccos ((le_div_iff₀ hM_pos).mpr (by linarith [h2.1]))
      ((div_le_iff₀ hM_pos).mpr (by linarith [h2.2])), le_div_iff₀ hM_pos] at hcos_le
    linarith [le_abs_self (f t₂)]

/-- **Dubiner's $\arccos$-MVT comparison lemma**: if $f$ is continuous on $[\alpha, \beta]$,
differentiable on $(\alpha, \beta)$, bounded by $\lvert f(t) \rvert \le M$ ($M > 0$) on
$[\alpha, \beta]$ with $\lvert f'(t) \rvert \le L \sqrt{M^2 - f(t)^2}$ ($L \ge 0$) on
$(\alpha, \beta)$, $\lvert f(t_1) \rvert = M$ at $t_1 \in [\alpha, \beta]$, and
$L \lvert t_1 - t_2 \rvert \le \pi / 2$ with $t_2 \in [\alpha, \beta]$, then
$M \cos(L \lvert t_1 - t_2 \rvert) \le \lvert f(t_2) \rvert$. -/
theorem mul_cos_le_abs_of_abs_deriv_le_sqrt {α β M L t₁ t₂ : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc α β))
    (hf_diff : ∀ t ∈ Set.Ioo α β, DifferentiableAt ℝ f t)
    (hM_pos : 0 < M) (hf_bdd : ∀ t ∈ Set.Icc α β, |f t| ≤ M) (hL_nn : 0 ≤ L)
    (hderiv : ∀ t ∈ Set.Ioo α β, |deriv f t| ≤ L * Real.sqrt (M ^ 2 - f t ^ 2))
    (ht₁ : t₁ ∈ Set.Icc α β) (ht₂ : t₂ ∈ Set.Icc α β)
    (hft₁ : |f t₁| = M) (hangle : L * |t₁ - t₂| ≤ Real.pi / 2) :
    M * Real.cos (L * |t₁ - t₂|) ≤ |f t₂| := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact mul_cos_le_abs_of_lt hf_cont hf_diff hM_pos hf_bdd hL_nn hderiv ht₁ ht₂ hft₁ hangle hlt
  · simp [hft₁]
  · have hangle' : L * |-t₁ - -t₂| ≤ Real.pi / 2 := by
      rwa [show -t₁ - -t₂ = -(t₁ - t₂) by ring, abs_neg]
    have hg := mul_cos_le_abs_of_lt (α := -β) (β := -α) (t₁ := -t₁) (t₂ := -t₂)
      (f := fun s ↦ f (-s))
      (hf_cont.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (fun s hs ↦ (hf_diff (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        differentiableAt_id.neg)
      hM_pos (fun s hs ↦ hf_bdd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) hL_nn
      (fun s hs ↦ by
        have hd := (hf_diff (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasDerivAt.comp s
          (hasDerivAt_id s).neg
        rw [show deriv (fun x ↦ f (-x)) s = -deriv f (-s) by
          simpa [Function.comp_def] using hd.deriv, abs_neg]
        exact hderiv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
      (by simpa using hft₁) hangle' (by linarith)
    rw [show -t₁ - -t₂ = -(t₁ - t₂) by ring, abs_neg, neg_neg] at hg; exact hg

/-! ### Real algebraic Ehlich--Zeller inequalities -/

private lemma abs_le_chebyshevMeshConst_mul_of_deriv {α β M t₁ t₂ : ℝ} {ν : ℕ} {m : ℝ}
    {g : ℝ → ℝ} (hm : 1 < m) (hM_pos : 0 < M)
    (hg_cont : ContinuousOn g (Set.Icc α β))
    (hg_diff : ∀ t ∈ Set.Ioo α β, DifferentiableAt ℝ g t)
    (hg_bdd : ∀ t ∈ Set.Icc α β, |g t| ≤ M)
    (hg_deriv : ∀ t ∈ Set.Ioo α β, |deriv g t| ≤ (ν : ℝ) * Real.sqrt (M ^ 2 - g t ^ 2))
    (ht₁ : t₁ ∈ Set.Icc α β) (ht₂ : t₂ ∈ Set.Icc α β) (hgt₁ : |g t₁| = M)
    (hdist : (ν : ℝ) * |t₁ - t₂| ≤ Real.pi / (2 * m)) :
    M ≤ chebyshevMeshConst m * |g t₂| := by
  have hdub := mul_cos_le_abs_of_abs_deriv_le_sqrt hg_cont hg_diff hM_pos hg_bdd
    (Nat.cast_nonneg ν) hg_deriv ht₁ ht₂ hgt₁
    (hdist.trans (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)))
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)).trans
      (div_le_self Real.pi_pos.le one_le_two)) hdist
  rw [chebyshevMeshConst_def, inv_mul_eq_div, le_div_iff₀ (cos_pi_div_two_mul_pos_and_lt_one hm).1]
  exact (mul_le_mul_of_nonneg_left hcos_le hM_pos.le).trans hdub

private lemma exists_mem_abs_eval_le_of_angle_cover {ν N : ℕ} {m : ℝ} {S : Finset ℝ}
    (hν : 1 ≤ ν) (hm : 1 < m) (hN : m * (ν : ℝ) ≤ N) (hS_ne : S.Nonempty)
    (hcover : ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ S ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)))
    {p : ℝ[X]} (hp : p.natDegree ≤ ν) :
    ∃ y ∈ S, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ chebyshevMeshConst m * |p.eval y| := by
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty) p.continuous.abs.continuousOn
  let M : ℝ := |p.eval x₁|
  have hx_le_M : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M := fun x hx ↦ hx₁_max hx
  rcases eq_or_lt_of_le (abs_nonneg (p.eval x₁)) with hM0 | hM_pos
  · obtain ⟨y₀, hy₀⟩ := hS_ne
    exact ⟨y₀, hy₀, fun x hx ↦ by
      rw [le_antisymm ((hx_le_M x hx).trans hM0.symm.le) (abs_nonneg _)]
      exact mul_nonneg (chebyshevMeshConst_pos hm).le (abs_nonneg _)⟩
  let g : ℝ → ℝ := fun θ ↦ p.eval (Real.cos θ)
  have hg_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      |deriv g θ| ≤ (ν : ℝ) * Real.sqrt (M ^ 2 - g θ ^ 2) := fun θ _ ↦ by
    have hd : HasDerivAt g (p.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
      (p.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have hsb := Polynomial.szego_bernstein_Icc (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp)
      hx_le_M ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hM_ge : g θ ^ 2 ≤ M ^ 2 := by
      nlinarith [abs_le.mp (hx_le_M (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)]
    have hsq_le : deriv g θ ^ 2 ≤ ((ν : ℝ) * Real.sqrt (M ^ 2 - g θ ^ 2)) ^ 2 := by
      rw [hd.deriv, mul_pow, neg_sq, Real.sin_sq, mul_comm (p.derivative.eval (Real.cos θ) ^ 2),
        mul_pow, Real.sq_sqrt (sub_nonneg.mpr hM_ge)]; dsimp [g]; linarith
    rw [← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_sq (by positivity : 0 ≤ (ν : ℝ) * Real.sqrt (M ^ 2 - g θ ^ 2))]
    exact Real.sqrt_le_sqrt hsq_le
  let θ₁ : ℝ := Real.arccos x₁
  have hθ₁_mem : θ₁ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x₁, Real.arccos_le_pi x₁⟩
  obtain ⟨θ₂, hθ₂_mem, hy_mem, hdist⟩ := hcover θ₁ hθ₁_mem
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (mul_pos hm_pos hν_pos) hN
  have hangle_le : (ν : ℝ) * |θ₁ - θ₂| ≤ Real.pi / (2 * m) := calc
    (ν : ℝ) * |θ₁ - θ₂| ≤ (ν : ℝ) * (Real.pi / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdist hν_pos.le
    _ = Real.pi * ((ν : ℝ) / (2 * (N : ℝ))) := by ring
    _ ≤ Real.pi * ((ν : ℝ) / (2 * (m * (ν : ℝ)))) := by gcongr
    _ = Real.pi / (2 * m) := by field_simp [hν_pos.ne', hm_pos.ne']
  have hM_le := abs_le_chebyshevMeshConst_mul_of_deriv hm hM_pos
    (p.continuous.comp Real.continuous_cos).continuousOn
    (fun θ _ ↦ p.differentiableAt.comp θ Real.differentiableAt_cos)
    (fun θ _ ↦ hx_le_M (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
    hg_deriv hθ₁_mem hθ₂_mem (by dsimp [g, θ₁]; rw [Real.cos_arccos hx₁_mem.1 hx₁_mem.2])
    hangle_le
  exact ⟨Real.cos θ₂, hy_mem, fun x hx ↦ (hx_le_M x hx).trans hM_le⟩

private lemma chebyshevZeroPoints_angle_cover {N : ℕ} (hN : 1 ≤ N) :
    ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ chebyshevZeroPoints N ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)) := by
  intro θ hθ; obtain ⟨j, hj, hdist⟩ := exists_mem_Icc_abs_sub_chebyshevZeroAngle_le hN hθ
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hj_ge : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj_le : (j : ℝ) ≤ N := by exact_mod_cast hjN
  refine ⟨(2 * (j : ℝ) - 1) * Real.pi / (2 * (N : ℝ)),
    ⟨div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩,
    (mem_chebyshevZeroPoints_iff N _).mpr ⟨j, hj, rfl⟩, hdist⟩

private lemma chebyshevExtremaPoints_angle_cover {N : ℕ} (hN : 1 ≤ N) :
    ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ chebyshevExtremaPoints N ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)) := by
  intro θ hθ; obtain ⟨j, hj, hdist⟩ := exists_mem_range_abs_sub_chebyshevExtremaAngle_le hN hθ
  have hj_le : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨(j : ℝ) * Real.pi / (N : ℝ), ⟨by positivity, (div_le_iff₀ hN_pos).mpr
    (by linarith [mul_le_mul_of_nonneg_right hj_le Real.pi_pos.le])⟩,
    (mem_chebyshevExtremaPoints_iff N _).mpr ⟨j, hj, rfl⟩, hdist⟩

private lemma sSup_le_const_mul_sSup_of_exists_mem {α : Type*} {S : Finset α}
    (K : Set α) (hK : K.Nonempty) {c : ℝ} (hc : 0 ≤ c) {φ : α → ℝ}
    (hex : ∃ y ∈ S, ∀ x ∈ K, φ x ≤ c * φ y) :
    sSup (φ '' K) ≤ c * sSup (φ '' (S : Set α)) := by
  obtain ⟨y, hyS, hy_bound⟩ := hex
  refine csSup_le (hK.image φ) fun _ ⟨x, hx, he⟩ ↦ ?_
  exact he ▸ (hy_bound x hx).trans (mul_le_mul_of_nonneg_left
    (le_csSup (S.finite_toSet.image φ).bddAbove ⟨y, hyS, rfl⟩) hc)

private lemma exists_mem_affine_real_of_unit {a b : ℝ} (hab : a ≤ b) {S : Finset ℝ}
    (hS : S.Nonempty) {c : ℝ} (hc : 1 ≤ c) {p : ℝ[X]}
    (hunit : ∀ q : ℝ[X], q.natDegree ≤ p.natDegree →
      ∃ u ∈ S, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ c * |q.eval u|) :
    ∃ y ∈ S.image (affineChebyshevMap a b), ∀ x ∈ Set.Icc a b,
      |p.eval x| ≤ c * |p.eval y| := by
  rcases hab.eq_or_lt with rfl | hlt
  · obtain ⟨u₀, hu₀⟩ := hS
    refine ⟨affineChebyshevMap a a u₀, Finset.mem_image_of_mem _ hu₀, fun x hx ↦ ?_⟩
    rw [le_antisymm hx.2 hx.1, affineChebyshevMap_self]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  · let lin : ℝ[X] := Polynomial.C ((a + b) / 2) + Polynomial.C ((b - a) / 2) * Polynomial.X
    let q : ℝ[X] := p.comp lin
    have hlin_deg : lin.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
    obtain ⟨u₀, hu₀, hq_bound⟩ := hunit q (Polynomial.natDegree_comp_le.trans
      (by simpa using Nat.mul_le_mul_left p.natDegree hlin_deg))
    have hq_eval (t : ℝ) : q.eval t = p.eval (affineChebyshevMap a b t) := by
      simp [q, lin, Polynomial.eval_comp, affineChebyshevMap_def]; ring_nf
    refine ⟨affineChebyshevMap a b u₀, Finset.mem_image_of_mem _ hu₀, fun x hx ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := surjOn_affineChebyshevMap hab hx
    rw [← hq_eval t, ← hq_eval u₀]; exact hq_bound t ht

private lemma nat_le_of_mul_le {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) (hN : m * (ν : ℝ) ≤ N) :
    1 ≤ N := by
  have h1ν : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have h1 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by nlinarith) hN
  exact_mod_cast h1.le

/-- **Real algebraic Ehlich--Zeller inequality on $[-1, 1]$ (Chebyshev zeros)**. -/
theorem sSup_abs_eval_Icc_le_chebyshevZeroPoints {ν N : ℕ} {m : ℝ}
    (hν : 1 ≤ ν) (hm : 1 < m) (hN : m * (ν : ℝ) ≤ N) {p : ℝ[X]} (hp : p.natDegree ≤ ν) :
    sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) ≤
      chebyshevMeshConst m *
        sSup ((fun y : ℝ ↦ |p.eval y|) '' (chebyshevZeroPoints N : Set ℝ)) :=
  have hN1 := nat_le_of_mul_le hν hm hN
  sSup_le_const_mul_sSup_of_exists_mem (Set.Icc (-1 : ℝ) 1) ⟨0, by norm_num⟩
    (chebyshevMeshConst_pos hm).le (exists_mem_abs_eval_le_of_angle_cover hν hm hN
      (chebyshevZeroPoints_nonempty hN1) (chebyshevZeroPoints_angle_cover hN1) hp)

/-- **Real algebraic Ehlich--Zeller inequality on $[-1, 1]$ (Chebyshev extrema)**. -/
theorem sSup_abs_eval_Icc_le_chebyshevExtremaPoints {ν N : ℕ} {m : ℝ}
    (hν : 1 ≤ ν) (hm : 1 < m) (hN : m * (ν : ℝ) ≤ N) {p : ℝ[X]} (hp : p.natDegree ≤ ν) :
    sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |p.eval y|) '' (chebyshevExtremaPoints N : Set ℝ)) :=
  sSup_le_const_mul_sSup_of_exists_mem (Set.Icc (-1 : ℝ) 1) ⟨0, by norm_num⟩
    (chebyshevMeshConst_pos hm).le (exists_mem_abs_eval_le_of_angle_cover hν hm hN
      (chebyshevExtremaPoints_nonempty N)
      (chebyshevExtremaPoints_angle_cover (nat_le_of_mul_le hν hm hN)) hp)

/-- **Real algebraic Ehlich--Zeller inequality on $[a, b]$ (Chebyshev zeros)** for $a \le b$. -/
theorem sSup_abs_eval_Icc_le_image_affine_chebyshevZeroPoints {a b : ℝ} (hab : a ≤ b)
    {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) (hN : m * (ν : ℝ) ≤ N)
    {p : ℝ[X]} (hp : p.natDegree ≤ ν) :
    sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |p.eval y|) ''
        (((chebyshevZeroPoints N).image (affineChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  have hN1 := nat_le_of_mul_le hν hm hN
  sSup_le_const_mul_sSup_of_exists_mem (Set.Icc a b) ⟨a, le_rfl, hab⟩
    (chebyshevMeshConst_pos hm).le (exists_mem_affine_real_of_unit hab
      (chebyshevZeroPoints_nonempty hN1) (one_lt_chebyshevMeshConst hm).le fun _ hq ↦
        exists_mem_abs_eval_le_of_angle_cover hν hm hN (chebyshevZeroPoints_nonempty hN1)
          (chebyshevZeroPoints_angle_cover hN1) (hq.trans hp))

/-- **Real algebraic Ehlich--Zeller inequality on $[a, b]$ (Chebyshev extrema)** for $a \le b$. -/
theorem sSup_abs_eval_Icc_le_image_affine_chebyshevExtremaPoints {a b : ℝ} (hab : a ≤ b)
    {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) (hN : m * (ν : ℝ) ≤ N)
    {p : ℝ[X]} (hp : p.natDegree ≤ ν) :
    sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |p.eval y|) ''
        (((chebyshevExtremaPoints N).image (affineChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  have hN1 := nat_le_of_mul_le hν hm hN
  sSup_le_const_mul_sSup_of_exists_mem (Set.Icc a b) ⟨a, le_rfl, hab⟩
    (chebyshevMeshConst_pos hm).le (exists_mem_affine_real_of_unit hab
      (chebyshevExtremaPoints_nonempty N) (one_lt_chebyshevMeshConst hm).le fun _ hq ↦
        exists_mem_abs_eval_le_of_angle_cover hν hm hN (chebyshevExtremaPoints_nonempty N)
          (chebyshevExtremaPoints_angle_cover hN1) (hq.trans hp))

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = m\nu$) on $[-1, 1]$ (real, zeros). -/
theorem sSup_abs_eval_Icc_le_chebyshevZeroPoints_nat {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m)
    {p : ℝ[X]} (hp : p.natDegree ≤ ν) : sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) ≤
      chebyshevMeshConst (m : ℝ) *
        sSup ((fun y : ℝ ↦ |p.eval y|) '' (chebyshevZeroPoints (m * ν) : Set ℝ)) :=
  sSup_abs_eval_Icc_le_chebyshevZeroPoints hν (Nat.one_lt_cast.mpr hm) (by push_cast; rfl) hp

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = m\nu$) on $[-1, 1]$
(real, extrema). -/
theorem sSup_abs_eval_Icc_le_chebyshevExtremaPoints_nat {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m)
    {p : ℝ[X]} (hp : p.natDegree ≤ ν) : sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) ≤
      chebyshevMeshConst (m : ℝ) *
        sSup ((fun y : ℝ ↦ |p.eval y|) '' (chebyshevExtremaPoints (m * ν) : Set ℝ)) :=
  sSup_abs_eval_Icc_le_chebyshevExtremaPoints hν (Nat.one_lt_cast.mpr hm) (by push_cast; rfl) hp

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = m\nu$) on $[a, b]$ (real, zeros). -/
theorem sSup_abs_eval_Icc_le_image_affine_chebyshevZeroPoints_nat {a b : ℝ} (hab : a ≤ b)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m) {p : ℝ[X]} (hp : p.natDegree ≤ ν) :
    sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun y : ℝ ↦ |p.eval y|) ''
        (((chebyshevZeroPoints (m * ν)).image (affineChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  sSup_abs_eval_Icc_le_image_affine_chebyshevZeroPoints hab hν (Nat.one_lt_cast.mpr hm)
    (by push_cast; rfl) hp

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = m\nu$) on $[a, b]$
(real, extrema). -/
theorem sSup_abs_eval_Icc_le_image_affine_chebyshevExtremaPoints_nat {a b : ℝ} (hab : a ≤ b)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m) {p : ℝ[X]} (hp : p.natDegree ≤ ν) :
    sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun y : ℝ ↦ |p.eval y|) ''
        (((chebyshevExtremaPoints (m * ν)).image (affineChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  sSup_abs_eval_Icc_le_image_affine_chebyshevExtremaPoints hab hν (Nat.one_lt_cast.mpr hm)
    (by push_cast; rfl) hp

/-! ### Full-period trigonometric Szegő--Bernstein and Ehlich--Zeller inequalities -/

private lemma trig_eval_div_derivative_prod_X_sub_C (s : Multiset ℂ) {z : ℂ} (hz : ∀ α ∈ s, z ≠ α) :
    ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).derivative.eval z /
        ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval z =
      (s.map fun α ↦ (z - α)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    have hzα : z - α ≠ 0 := sub_ne_zero.mpr (hz α (Multiset.mem_cons_self α s))
    have hzs : ∀ β ∈ s, z ≠ β := fun β hβ ↦ hz β (Multiset.mem_cons_of_mem hβ)
    have hPz : ((s.map fun β ↦ Polynomial.X - Polynomial.C β).prod).eval z ≠ 0 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      refine Multiset.prod_ne_zero fun hq ↦ ?_
      simp only [Multiset.mem_map, Function.comp_apply, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hq
      rcases hq with ⟨β, hβ, h0⟩; exact hzs β hβ (sub_eq_zero.mp h0)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← ih hzs]
    field_simp [hzα, hPz]

private lemma trig_re_div_sub_le_half {z α : ℂ} (hz : ‖z‖ = 1) (hα : 1 < ‖α‖) :
    (z / (z - α)).re ≤ 1 / 2 := by
  have hns : 0 < Complex.normSq (z - α) :=
    Complex.normSq_pos.mpr fun h ↦ by rw [sub_eq_zero.mp h] at hz; linarith
  have hid : (2 * (z / (z - α)).re - 1) * Complex.normSq (z - α) = ‖z‖ ^ 2 - ‖α‖ ^ 2 := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hne := hns.ne'; field_simp [hne]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [hz] at hid; nlinarith [norm_nonneg α]

private lemma trig_unitCircle_log_deriv_bound {Q : ℂ[X]} {d : ℕ} (hd : Q.natDegree ≤ 2 * d)
    {M : ℝ} (hM : 0 < M) (hQ : ∀ w : ℂ, ‖w‖ = 1 → ‖Q.eval w‖ ≤ M)
    {z β : ℂ} (hz : ‖z‖ = 1) (hβ : 1 < ‖β‖) :
    ‖z * Q.derivative.eval z‖ ≤
      ‖((2 * d : ℂ) * Q.eval z - z * Q.derivative.eval z) - (2 * d * M : ℝ) * β‖ := by
  let G : ℂ[X] := Q - Polynomial.C (β * (M : ℂ))
  have hG_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, G.eval w ≠ 0 := fun w hw h0 ↦ by
    have h1 : Q.eval w = β * (M : ℂ) := sub_eq_zero.mp (by simpa [G] using h0)
    have h2 : ‖Q.eval w‖ = ‖β‖ * M := by
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hw
    have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      Q.differentiable.diffContOnCl (fun ζ hζ ↦ hQ ζ (by
        rwa [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ)) hw
    nlinarith
  have hGz : G.eval z ≠ 0 := hG_ne z (by simp [hz]); have hG0 : G ≠ 0 := fun h ↦ hGz (by simp [h])
  have hG_deg : G.natDegree ≤ 2 * d := (Polynomial.natDegree_sub_le _ _).trans
    (max_le hd ((Polynomial.natDegree_C _).trans_le (Nat.zero_le _)))
  have hroots_gt : ∀ α ∈ G.roots, 1 < ‖α‖ := fun α hα ↦ by
    by_contra! hle; exact hG_ne α (by simpa using hle) ((Polynomial.mem_roots hG0).mp hα)
  have hlog : z * G.derivative.eval z / G.eval z = (G.roots.map fun α ↦ z / (z - α)).sum := by
    let P : ℂ[X] := (G.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod
    have hGP : G = Polynomial.C G.leadingCoeff * P := (IsAlgClosed.splits G).eq_prod_roots
    have hG_div : G.derivative.eval z / G.eval z = P.derivative.eval z / P.eval z := by
      rw [hGP, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C]; exact mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.mpr hG0)
    have hmul_sum : ∀ s : Multiset ℂ, z * s.sum = (s.map (z * ·)).sum := fun s ↦
      Multiset.induction_on s (by simp) fun _ _ ih ↦ by simp [mul_add, ih]
    rw [mul_div_assoc, hG_div, trig_eval_div_derivative_prod_X_sub_C G.roots
      (fun α hα heq ↦ lt_irrefl _ (heq ▸ hz ▸ hroots_gt α hα)), hmul_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ by dsimp; ring)
  have hre : (z * G.derivative.eval z / G.eval z).re ≤ (d : ℝ) := by
    have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s ↦
      Multiset.induction_on s (by simp) fun _ _ ih ↦ by simp [ih]
    rw [hlog, hre_sum, Multiset.map_map]
    refine (Multiset.sum_map_le_sum_map _ (fun _ ↦ (1 / 2 : ℝ)) fun α hα ↦
      trig_re_div_sub_le_half hz (hroots_gt α hα)).trans ?_
    have hcard : (G.roots.card : ℝ) ≤ (2 * d : ℕ) := by exact_mod_cast G.card_roots'.trans hG_deg
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]; push_cast at hcard
    linarith
  have hnorm_le : ∀ w : ℂ, w.re ≤ (d : ℝ) → ‖w‖ ≤ ‖(2 * (d : ℝ) : ℂ) - w‖ := fun w hw ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have hdiff : Complex.normSq ((2 * (d : ℝ) : ℂ) - w) - Complex.normSq w =
        4 * (d : ℝ) * ((d : ℝ) - w.re) := by simp [Complex.normSq_apply]; ring
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hmul := mul_le_mul_of_nonneg_right (hnorm_le _ hre) (norm_nonneg (G.eval z))
  have hrhs : ‖(2 * (d : ℝ) : ℂ) - z * G.derivative.eval z / G.eval z‖ * ‖G.eval z‖ =
      ‖((2 * d : ℂ) * Q.eval z - z * Q.derivative.eval z) - (2 * d * M : ℝ) * β‖ := by
    rw [← norm_mul]; congr 1; rw [sub_mul, div_mul_cancel₀ _ hGz, show G.derivative = Q.derivative
      by simp [G]]; simp only [G, Polynomial.eval_sub, Polynomial.eval_C]; push_cast; ring
  rwa [← norm_mul, div_mul_cancel₀ _ hGz, hrhs, show G.derivative = Q.derivative by simp [G]] at
    hmul

private lemma differentiable_of_isTrigPolyDegLE {ν : ℕ} {f : ℝ → ℂ}
    (hf : Complex.IsTrigPolyDegLE ν f) : Differentiable ℝ f := by
  rcases Complex.isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  have hsum : Differentiable ℝ (fun θ : ℝ ↦ ∑ k ∈ Finset.range (ν + 1),
      (a k * Complex.cos ((k : ℂ) * θ) + b k * Complex.sin ((k : ℂ) * θ))) := by
    refine Differentiable.fun_sum fun k _ ↦ ?_
    have harg : Differentiable ℝ (fun θ : ℝ ↦ (k : ℂ) * (θ : ℂ)) :=
      Complex.ofRealCLM.differentiable.const_mul (k : ℂ)
    exact (((Complex.differentiable_cos.restrictScalars ℝ).comp harg).const_mul (a k)).add
      (((Complex.differentiable_sin.restrictScalars ℝ).comp harg).const_mul (b k))
  exact fun θ ↦ (hsum θ).congr_of_eventuallyEq (Filter.Eventually.of_forall hfab)

/-- **Quadratic Szegő--Bernstein inequality for trigonometric polynomials**: if $f \colon \mathbb{R}
\to \mathbb{R}$ is a real trigonometric polynomial of degree at most $\nu$ with
$\lvert f(\theta) \rvert \le M$ for all $\theta \in \mathbb{R}$, then
$\nu^2 f(t)^2 + (f'(t))^2 \le \nu^2 M^2$ for all $t \in \mathbb{R}$. -/
theorem szego_bernstein_trig {ν : ℕ} {M : ℝ} {f : ℝ → ℝ}
    (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ)))
    (hM : ∀ θ : ℝ, |f θ| ≤ M) (t : ℝ) :
    (ν : ℝ) ^ 2 * f t ^ 2 + deriv f t ^ 2 ≤ (ν : ℝ) ^ 2 * M ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · obtain ⟨c, hc⟩ := Complex.isTrigPolyDegLE_zero_iff.mp hf
    rw [(_root_.funext fun θ ↦ (Complex.ofReal_re (f θ)).symm.trans (congrArg Complex.re (hc θ)) :
      f = fun _ ↦ c.re), deriv_const]; simp
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · rw [(_root_.funext fun θ ↦ abs_nonpos_iff.mp (hM θ) : f = fun _ ↦ 0), deriv_const]; simp
  rcases Complex.isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  let Q : ℂ[X] := ∑ k ∈ Finset.range (ν + 1),
    (Polynomial.C ((a k - Complex.I * b k) / 2) * Polynomial.X ^ (ν + k) +
      Polynomial.C ((a k + Complex.I * b k) / 2) * Polynomial.X ^ (ν - k))
  have hQ_deg : Q.natDegree ≤ 2 * ν := (Polynomial.natDegree_sum_le _ _).trans <| by
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  have heq (θ : ℝ) : Complex.exp (Complex.I * (ν : ℂ) * θ) * (f θ : ℂ) =
      Q.eval (Complex.exp (Complex.I * θ)) := by
    rw [hfab θ, Finset.mul_sum]; simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, Complex.cos, Complex.sin,
      show ↑(ν + k) * (Complex.I * ↑θ) = Complex.I * ↑ν * ↑θ + ↑k * ↑θ * Complex.I by
        push_cast; ring,
      show ↑(ν - k) * (Complex.I * ↑θ) = Complex.I * ↑ν * ↑θ + -↑k * ↑θ * Complex.I by
        rw [Nat.cast_sub hkν]; ring,
      Complex.exp_add, Complex.exp_add, show -((k : ℂ) * ↑θ) * Complex.I = -↑k * ↑θ * Complex.I by
        ring]; ring
  have hQ_circle : ∀ w : ℂ, ‖w‖ = 1 → ‖Q.eval w‖ ≤ M := fun w hw ↦ by
    have hw_exp : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
      rw [mul_comm]; simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
    rw [← hw_exp, ← heq w.arg, norm_mul, show Complex.I * (ν : ℂ) * (w.arg : ℂ) =
        ((ν * w.arg : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hM w.arg
  have hf_diff : Differentiable ℝ f := fun θ ↦
    ((Complex.reCLM.differentiable.comp (differentiable_of_isTrigPolyDegLE hf))
      θ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)
  let z : ℂ := Complex.exp (Complex.I * t)
  have hz : ‖z‖ = 1 := by simp [z]
  have hderiv_eq : z * Q.derivative.eval z = Complex.exp (Complex.I * (ν : ℂ) * t) *
      (((ν : ℝ) * f t : ℝ) - ((deriv f t : ℝ) : ℂ) * Complex.I) := by
    have h_exp := (Complex.hasDerivAt_exp _).comp t (by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I)
    have hd1 : HasDerivAt (fun θ : ℝ ↦ Q.eval (Complex.exp (Complex.I * (θ : ℂ))))
        ((Complex.exp (Complex.I * t) * Complex.I) • Q.derivative.eval z) t :=
      show HasDerivAt ((fun w : ℂ ↦ Q.eval w) ∘ fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
        _ t from HasDerivAt.scomp t (Q.hasDerivAt z) h_exp
    have h_exp_ν : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (ν : ℂ) * θ))
        (Complex.exp (Complex.I * (ν : ℂ) * t) * (Complex.I * ν)) t :=
      (Complex.hasDerivAt_exp _).comp t (by
        simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * ν))
    have huniq := (hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).unique
      (h_exp_ν.mul (hf_diff t).hasDerivAt.ofReal_comp)
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    calc Complex.I * (z * Q.derivative.eval z)
        = (Complex.exp (Complex.I * ↑t) * Complex.I) • Q.derivative.eval z := by
          simp [z, smul_eq_mul]; ring
      _ = Complex.exp (Complex.I * (ν : ℂ) * t) * (Complex.I * ν) * (f t : ℂ) +
            Complex.exp (Complex.I * (ν : ℂ) * t) * ((deriv f t : ℝ) : ℂ) := huniq
      _ = Complex.I * (Complex.exp (Complex.I * (ν : ℂ) * t) *
            (((ν : ℝ) * f t : ℝ) - ((deriv f t : ℝ) : ℂ) * Complex.I)) := by
          rw [show Complex.I * (Complex.exp (Complex.I * (ν : ℂ) * t) *
              (((ν : ℝ) * f t : ℝ) - ((deriv f t : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (Complex.I * (ν : ℂ) * t) * (Complex.I * ν) * (f t : ℂ) -
              (Complex.I * Complex.I) * (Complex.exp (Complex.I * (ν : ℂ) * t) *
                ((deriv f t : ℝ) : ℂ)) by push_cast; ring, Complex.I_mul_I]; ring
  let A : ℝ := ‖z * Q.derivative.eval z‖
  let V : ℂ := (2 * ν : ℂ) * Q.eval z - z * Q.derivative.eval z
  have hexp_norm : ‖Complex.exp (Complex.I * (ν : ℂ) * t)‖ = 1 := by
    rw [show Complex.I * (ν : ℂ) * t = ((ν * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hA_sq : A ^ 2 = (ν : ℝ) ^ 2 * f t ^ 2 + deriv f t ^ 2 := by
    dsimp [A]; rw [hderiv_eq, norm_mul, hexp_norm, one_mul, ← Complex.normSq_eq_norm_sq,
      show (((ν : ℝ) * f t : ℝ) : ℂ) - ((deriv f t : ℝ) : ℂ) * Complex.I =
        (((ν : ℝ) * f t : ℝ) : ℂ) + ((-(deriv f t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]; ring
  have hV_norm : ‖V‖ = A := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hV_eq : V = Complex.exp (Complex.I * (ν : ℂ) * t) *
        (((ν : ℝ) * f t : ℝ) + ((deriv f t : ℝ) : ℂ) * Complex.I) := by
      dsimp [V]; rw [show Q.eval z = Complex.exp (Complex.I * (ν : ℂ) * t) * (f t : ℂ) from
        (heq t).symm, hderiv_eq]; push_cast; ring
    rw [hV_eq, norm_mul, hexp_norm, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I, hA_sq]; ring
  have hA_le : A ≤ (ν : ℝ) * M := by
    by_contra! hgt
    have hA_pos : 0 < A := (by positivity : 0 < (ν : ℝ) * M).trans hgt
    let ω : ℂ := V / (A : ℂ)
    have hω : ‖ω‖ = 1 := by simp [ω, hV_norm, Real.norm_of_nonneg hA_pos.le, div_self hA_pos.ne']
    let r : ℝ := (A + (ν : ℝ) * M) / (2 * (ν : ℝ) * M)
    have hβ : 1 < ‖(r : ℂ) * ω‖ := by
      rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (one_lt_div (by positivity)).mpr (by linarith)
    have hb := trig_unitCircle_log_deriv_bound hQ_deg hM_pos hQ_circle hz hβ
    have hV_sub : V - (2 * ν * M : ℝ) * ((r : ℂ) * ω) = ((-(ν : ℝ) * M : ℝ) : ℂ) * ω := by
      have h2r : 2 * (ν : ℝ) * M * r = A + (ν : ℝ) * M := by dsimp [r]; field_simp
      rw [show V = (A : ℂ) * ω by
        simp only [ω]; rw [mul_comm, div_mul_cancel₀ V (Complex.ofReal_ne_zero.mpr hA_pos.ne')]]
      calc (A : ℂ) * ω - (2 * ν * M : ℝ) * ((r : ℂ) * ω)
          = ((A - 2 * (ν : ℝ) * M * r : ℝ) : ℂ) * ω := by push_cast; ring
        _ = ((-(ν : ℝ) * M : ℝ) : ℂ) * ω := by rw [h2r]; push_cast; ring
    have hνR : (0 : ℝ) < ν := by exact_mod_cast hν
    have hnorm_rhs : ‖((-(ν : ℝ) * M : ℝ) : ℂ) * ω‖ = (ν : ℝ) * M := by
      rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith)]
      ring
    rw [hV_sub, hnorm_rhs] at hb; exact absurd hb (not_le.mpr hgt)
  rw [← hA_sq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hA_le 2

private lemma isTrigPolyDegLE_periodic {ν : ℕ} {f : ℝ → ℂ} (hf : Complex.IsTrigPolyDegLE ν f)
    (θ : ℝ) (k : ℤ) : f (θ + k * (2 * Real.pi)) = f θ := by
  rcases Complex.isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  rw [hfab (θ + k * (2 * Real.pi)), hfab θ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (j : ℂ) * ↑(θ + k * (2 * Real.pi)) =
      (((j : ℝ) * θ + ((j : ℤ) * k : ℤ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  have hcos_eq : Complex.cos ((j : ℂ) * ↑(θ + k * (2 * Real.pi))) = Complex.cos ((j : ℂ) * θ) := by
    rw [harg, ← Complex.ofReal_cos, Real.cos_add_int_mul_two_pi, Complex.ofReal_cos]; push_cast; rfl
  have hsin_eq : Complex.sin ((j : ℂ) * ↑(θ + k * (2 * Real.pi))) = Complex.sin ((j : ℂ) * θ) := by
    rw [harg, ← Complex.ofReal_sin, Real.sin_add_int_mul_two_pi, Complex.ofReal_sin]; push_cast; rfl
  rw [hcos_eq, hsin_eq]

private lemma real_trig_exists_mem_of_angle_cover {a b : ℝ} (hba : b - a = 2 * Real.pi)
    {ν N : ℕ} {m : ℝ} {S : Finset ℝ}
    (hν : 1 ≤ ν) (hm : 1 < m) (hN : 2 * m * (ν : ℝ) ≤ N) (hS_ne : S.Nonempty)
    (hcover : ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ S ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)))
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    ∃ y ∈ S.image (trigChebyshevMap a b), ∀ t ∈ Set.Icc a b,
      |f t| ≤ chebyshevMeshConst m * |f y| := by
  have hab : a ≤ b := by linarith [Real.pi_pos]
  have hf_diff : Differentiable ℝ f := fun θ ↦
    ((Complex.reCLM.differentiable.comp (differentiable_of_isTrigPolyDegLE hf))
      θ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨a, le_rfl, hab⟩ : (Set.Icc a b).Nonempty) hf_diff.continuous.abs.continuousOn
  let M : ℝ := |f t₁|
  have ht_le_M : ∀ t ∈ Set.Icc a b, |f t| ≤ M := fun t ht ↦ ht₁_max ht
  rcases eq_or_lt_of_le (abs_nonneg (f t₁)) with hM0 | hM_pos
  · obtain ⟨u₀, hu₀⟩ := hS_ne
    exact ⟨trigChebyshevMap a b u₀, Finset.mem_image_of_mem _ hu₀, fun t ht ↦ by
      rw [le_antisymm ((ht_le_M t ht).trans hM0.symm.le) (abs_nonneg _)]
      exact mul_nonneg (chebyshevMeshConst_pos hm).le (abs_nonneg _)⟩
  have hf_all : ∀ θ : ℝ, |f θ| ≤ M := fun θ ↦ by
    let k : ℤ := Int.floor ((θ - a) / (2 * Real.pi))
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Set.Icc a b := ⟨by
      have := Int.floor_le ((θ - a) / (2 * Real.pi))
      rw [le_div_iff₀ h2pi_pos] at this; dsimp [θ']; linarith, by
      have := Int.lt_floor_add_one ((θ - a) / (2 * Real.pi))
      rw [div_lt_iff₀ h2pi_pos] at this; dsimp [θ']; linarith⟩
    have hper : f θ = f θ' := by
      simpa [θ', add_sub_cancel] using congrArg Complex.re (isTrigPolyDegLE_periodic hf θ' k)
    rw [hper]; exact ht_le_M θ' hθ'_mem
  have hf_deriv : ∀ t ∈ Set.Ioo a b, |deriv f t| ≤ (ν : ℝ) * Real.sqrt (M ^ 2 - f t ^ 2) :=
    fun t _ ↦ by
      have hsb := szego_bernstein_trig hf hf_all t
      have hM_ge : f t ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp (hf_all t)]
      have hsq_le : deriv f t ^ 2 ≤ ((ν : ℝ) * Real.sqrt (M ^ 2 - f t ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hM_ge)]; linarith
      rw [← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_sq (by positivity : 0 ≤ (ν : ℝ) * Real.sqrt (M ^ 2 - f t ^ 2))]
      exact Real.sqrt_le_sqrt hsq_le
  let θ₁ : ℝ := (b - t₁) / 2
  have hθ₁_mem : θ₁ ∈ Set.Icc 0 Real.pi :=
    ⟨by dsimp [θ₁]; linarith [ht₁_mem.2], by dsimp [θ₁]; linarith [ht₁_mem.1]⟩
  obtain ⟨θ₂, hθ₂_mem, hu₂_mem, hdist⟩ := hcover θ₁ hθ₁_mem
  let t₂ : ℝ := trigChebyshevMap a b (Real.cos θ₂)
  have ht₂_mem : t₂ ∈ Set.Icc a b := trigChebyshevMap_mem_Icc hab hba.le
    ⟨Real.neg_one_le_cos θ₂, Real.cos_le_one θ₂⟩
  have ht_dist : |t₁ - t₂| ≤ Real.pi / (N : ℝ) := calc
    |t₁ - t₂| = 2 * |θ₁ - θ₂| := by
      dsimp only [t₂]
      rw [show t₁ = b - 2 * θ₁ by dsimp [θ₁]; ring, trigChebyshevMap_of_sub_eq_two_pi hba hθ₂_mem,
        show (b - 2 * θ₁) - (b - 2 * θ₂) = 2 * (θ₂ - θ₁) by ring, abs_mul,
        abs_of_pos zero_lt_two, abs_sub_comm]
    _ ≤ 2 * (Real.pi / (2 * (N : ℝ))) := by gcongr
    _ = Real.pi / (N : ℝ) := by ring
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hangle_le : (ν : ℝ) * |t₁ - t₂| ≤ Real.pi / (2 * m) := calc
    (ν : ℝ) * |t₁ - t₂| ≤ (ν : ℝ) * (Real.pi / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left ht_dist hν_pos.le
    _ = Real.pi * ((ν : ℝ) / (N : ℝ)) := by ring
    _ ≤ Real.pi * ((ν : ℝ) / (2 * m * (ν : ℝ))) := by gcongr
    _ = Real.pi / (2 * m) := by field_simp [hν_pos.ne', hm_pos.ne']
  have hM_le := abs_le_chebyshevMeshConst_mul_of_deriv hm hM_pos
    hf_diff.continuous.continuousOn (fun t _ ↦ hf_diff t) ht_le_M hf_deriv ht₁_mem ht₂_mem rfl
    hangle_le
  exact ⟨t₂, Finset.mem_image_of_mem _ hu₂_mem, fun t ht ↦ (ht_le_M t ht).trans hM_le⟩

private lemma nat_le_of_two_mul_le {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m)
    (hN : 2 * m * (ν : ℝ) ≤ N) : 1 ≤ N :=
  nat_le_of_mul_le hν hm (by nlinarith [zero_lt_one.trans hm])

/-- **Full-period real trigonometric Ehlich--Zeller inequality (Chebyshev zeros)** on $[a, b]$
with $b - a = 2\pi$ and $2m\nu \le N$. -/
theorem sSup_abs_Icc_le_image_trig_chebyshevZeroPoints {a b : ℝ} (hba : b - a = 2 * Real.pi)
    {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) (hN : 2 * m * (ν : ℝ) ≤ N)
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevZeroPoints N).image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  have hN1 := nat_le_of_two_mul_le hν hm hN
  sSup_le_const_mul_sSup_of_exists_mem (Set.Icc a b) ⟨a, le_rfl, by linarith [Real.pi_pos]⟩
    (chebyshevMeshConst_pos hm).le (real_trig_exists_mem_of_angle_cover hba hν hm hN
      (chebyshevZeroPoints_nonempty hN1) (chebyshevZeroPoints_angle_cover hN1) hf)

/-- **Full-period real trigonometric Ehlich--Zeller inequality (Chebyshev extrema)** on $[a, b]$
with $b - a = 2\pi$ and $2m\nu \le N$. -/
theorem sSup_abs_Icc_le_image_trig_chebyshevExtremaPoints {a b : ℝ} (hba : b - a = 2 * Real.pi)
    {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) (hN : 2 * m * (ν : ℝ) ≤ N)
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevExtremaPoints N).image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  have hN1 := nat_le_of_two_mul_le hν hm hN
  sSup_le_const_mul_sSup_of_exists_mem (Set.Icc a b) ⟨a, le_rfl, by linarith [Real.pi_pos]⟩
    (chebyshevMeshConst_pos hm).le (real_trig_exists_mem_of_angle_cover hba hν hm hN
      (chebyshevExtremaPoints_nonempty N) (chebyshevExtremaPoints_angle_cover hN1) hf)

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = 2m\nu$) on $b - a = 2\pi$ (real,
zeros). -/
theorem sSup_abs_Icc_le_image_trig_chebyshevZeroPoints_nat {a b : ℝ} (hba : b - a = 2 * Real.pi)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m) {f : ℝ → ℝ}
    (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevZeroPoints (2 * m * ν)).image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  sSup_abs_Icc_le_image_trig_chebyshevZeroPoints hba hν (Nat.one_lt_cast.mpr hm) (by push_cast; rfl)
    hf

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = 2m\nu$) on $b - a = 2\pi$ (real,
extrema). -/
theorem sSup_abs_Icc_le_image_trig_chebyshevExtremaPoints_nat {a b : ℝ} (hba : b - a = 2 * Real.pi)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m) {f : ℝ → ℝ}
    (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevExtremaPoints (2 * m * ν)).image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  sSup_abs_Icc_le_image_trig_chebyshevExtremaPoints hba hν (Nat.one_lt_cast.mpr hm)
    (by push_cast; rfl) hf

/-! ### Sharpness and insufficient-mesh witnesses -/

private lemma sSup_image_finset_eq_const {S : Finset ℝ} (hS : S.Nonempty) (φ : ℝ → ℝ)
    (c : ℝ) (hφ : ∀ y ∈ S, φ y = c) : sSup (φ '' (S : Set ℝ)) = c := by
  obtain ⟨y₀, hy₀⟩ := hS
  exact le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨y₀, hy₀⟩) fun _ ⟨y, hy, he⟩ ↦ he ▸ (hφ y hy).le)
    (le_csSup (S.finite_toSet.image φ).bddAbove ⟨y₀, hy₀, hφ y₀ hy₀⟩)

private lemma sSup_abs_eval_T_Icc (n : ℤ) :
    sSup ((fun x : ℝ ↦ |(T ℝ n).eval x|) '' Set.Icc (-1 : ℝ) 1) = 1 :=
  le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) fun _ ⟨x, hx, he⟩ ↦
      he ▸ abs_eval_T_real_le_one n (abs_le.mpr hx))
    (le_csSup (isCompact_Icc.image (T ℝ n).continuous.abs).bddAbove ⟨1, by norm_num, by simp⟩)

/-- Sharpness witness for $T_1$ with $m = 2$, $\nu = 1$, $N = 2$ on `chebyshevZeroPoints 2`:
both sides of the Ehlich--Zeller inequality equal $1$. -/
theorem chebyshevZeroPoints_two_sharp_T_one :
    sSup ((fun x : ℝ ↦ |(T ℝ 1).eval x|) '' Set.Icc (-1 : ℝ) 1) = chebyshevMeshConst 2 *
      sSup ((fun y : ℝ ↦ |(T ℝ 1).eval y|) '' (chebyshevZeroPoints 2 : Set ℝ)) := by
  have hnode : ∀ y ∈ chebyshevZeroPoints 2, |(T ℝ 1).eval y| = Real.sqrt 2 / 2 := by
    intro y hy; rcases (mem_chebyshevZeroPoints_iff 2 y).mp hy with ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; rw [T_one, Polynomial.eval_X]
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · rw [show (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by norm_num,
        Real.cos_pi_div_four, abs_of_nonneg (by positivity)]
    · rw [show (2 * ((2 : ℕ) : ℝ) - 1) * Real.pi / (2 * ((2 : ℕ) : ℝ)) =
        Real.pi - Real.pi / 4 by norm_num; ring,
        Real.cos_pi_sub, Real.cos_pi_div_four, abs_neg, abs_of_nonneg (by positivity)]
  rw [sSup_abs_eval_T_Icc 1, sSup_image_finset_eq_const
    (chebyshevZeroPoints_nonempty (N := 2) (by norm_num)) _ (Real.sqrt 2 / 2) hnode,
    chebyshevMeshConst_two]
  linarith [Real.mul_self_sqrt zero_le_two]

/-- Sharpness witness for $T_2$ with $m = 2$, $\nu = 2$, $N = 4$ on `chebyshevZeroPoints 4`:
both sides of the Ehlich--Zeller inequality equal $1$. -/
theorem chebyshevZeroPoints_four_sharp_T_two :
    sSup ((fun x : ℝ ↦ |(T ℝ 2).eval x|) '' Set.Icc (-1 : ℝ) 1) = chebyshevMeshConst 2 *
      sSup ((fun y : ℝ ↦ |(T ℝ 2).eval y|) '' (chebyshevZeroPoints 4 : Set ℝ)) := by
  have hnode : ∀ y ∈ chebyshevZeroPoints 4, |(T ℝ 2).eval y| = Real.sqrt 2 / 2 := by
    intro y hy; rcases (mem_chebyshevZeroPoints_iff 4 y).mp hy with ⟨j, hj, rfl⟩
    rw [T_real_cos, show ((2 : ℤ) : ℝ) * ((2 * (j : ℝ) - 1) * Real.pi / (2 * (4 : ℕ))) =
      (2 * (j : ℝ) - 1) * Real.pi / 4 by push_cast; ring]
    rcases (by have := Finset.mem_Icc.mp hj; omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl
    · rw [show (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / 4 = Real.pi / 4 by norm_num,
        Real.cos_pi_div_four, abs_of_nonneg (by positivity)]
    · rw [show (2 * ((2 : ℕ) : ℝ) - 1) * Real.pi / 4 = Real.pi - Real.pi / 4 by norm_num; ring,
        Real.cos_pi_sub, Real.cos_pi_div_four, abs_neg, abs_of_nonneg (by positivity)]
    · rw [show (2 * ((3 : ℕ) : ℝ) - 1) * Real.pi / 4 = Real.pi / 4 + Real.pi by norm_num; ring,
        Real.cos_add_pi, Real.cos_pi_div_four, abs_neg, abs_of_nonneg (by positivity)]
    · rw [show (2 * ((4 : ℕ) : ℝ) - 1) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by norm_num; ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_four, abs_of_nonneg (by positivity)]
  rw [sSup_abs_eval_T_Icc 2, sSup_image_finset_eq_const
    (chebyshevZeroPoints_nonempty (N := 4) (by norm_num)) _ (Real.sqrt 2 / 2) hnode,
    chebyshevMeshConst_two]; linarith [Real.mul_self_sqrt zero_le_two]

/-- Every point of `chebyshevZeroPoints N` ($N \ge 1$) is a root of $T_N$. -/
theorem eval_T_eq_zero_of_mem_chebyshevZeroPoints {N : ℕ} (hN : 1 ≤ N)
    {y : ℝ} (hy : y ∈ chebyshevZeroPoints N) : (T ℝ N).eval y = 0 := by
  rw [chebyshevZeroPoints_eq_image_chebyshevZeroNode hN, Finset.mem_image] at hy
  rcases hy with ⟨j, -, rfl⟩
  have hcast : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := by omega
  rw [← hcast]; exact eval_T_chebyshevZeroNode (N - 1) j

/-- Failure witness at $m = 1$ ($N = \nu \ge 1$) for Chebyshev zero points: since $T_N$ vanishes on
`chebyshevZeroPoints N` while $T_N(1) = 1$, no constant $C \in \mathbb{R}$ can bound $T_N$ on
$[-1, 1]$ by $C$ times its maximum on `chebyshevZeroPoints N`. -/
theorem not_exists_const_chebyshevZeroPoints_self {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(T ℝ N).eval x| ≤
      C * sSup ((fun y : ℝ ↦ |(T ℝ N).eval y|) '' (chebyshevZeroPoints N : Set ℝ)) := by
  rintro ⟨C, hC⟩
  have hzero := sSup_image_finset_eq_const (chebyshevZeroPoints_nonempty hN)
    (fun y ↦ |(T ℝ N).eval y|) 0 fun y hy ↦ by
      rw [eval_T_eq_zero_of_mem_chebyshevZeroPoints hN hy, abs_zero]
  have h1 := hC 1 (by norm_num); rw [hzero, mul_zero] at h1; simp at h1; norm_num at h1

/-- Insufficient-node failure witness for Chebyshev extrema points: at degree $\nu = 2$ and
$N = 1 < \nu$, the polynomial $p(x) = 1 - x^2$ vanishes identically on
`chebyshevExtremaPoints 1 = {1, -1}` while $\lvert p(0) \rvert = 1$. -/
theorem chebyshevExtremaPoints_one_insufficient_witness :
    ¬ ∃ C : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(1 - Polynomial.X ^ 2 : ℝ[X]).eval x| ≤
      C * sSup ((fun y : ℝ ↦ |(1 - Polynomial.X ^ 2 : ℝ[X]).eval y|) ''
        (chebyshevExtremaPoints 1 : Set ℝ)) := by
  rintro ⟨C, hC⟩
  have hzero := sSup_image_finset_eq_const (chebyshevExtremaPoints_nonempty 1)
    (fun y ↦ |(1 - Polynomial.X ^ 2 : ℝ[X]).eval y|) 0 fun y hy ↦ by
      rcases (mem_chebyshevExtremaPoints_iff 1 y).mp hy with ⟨j, hj, rfl⟩
      rcases (by have := Finset.mem_range.mp hj; omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  have h0 := hC 0 (by norm_num); rw [hzero, mul_zero] at h0; simp at h0; norm_num at h0

/-- Trigonometric $m = 1$ failure witness on $[0, 2\pi]$: at $\nu = 1$, $m = 1$, $N = 2m\nu = 2$,
the degree-$1$ trigonometric polynomial $f(t) = \sin t$ vanishes on
`trigChebyshevMap 0 (2 * Real.pi) '' chebyshevExtremaPoints 2` while
$\lvert \sin(\pi/2) \rvert = 1$. -/
theorem trig_chebyshevExtremaPoints_two_sharp_failure_sin :
    Complex.IsTrigPolyDegLE 1 (fun θ ↦ (Real.sin θ : ℂ)) ∧
    ¬ ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |Real.sin t| ≤ C *
      sSup ((fun y : ℝ ↦ |Real.sin y|) ''
        (((chebyshevExtremaPoints 2).image (trigChebyshevMap 0 (2 * Real.pi)) : Finset ℝ) :
          Set ℝ)) := by
  refine ⟨by simpa [Complex.ofReal_sin] using
      Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl 0 1, ?_⟩
  rintro ⟨C, hC⟩
  let S : Finset ℝ := (chebyshevExtremaPoints 2).image (trigChebyshevMap 0 (2 * Real.pi))
  have hzero := sSup_image_finset_eq_const
    ((chebyshevExtremaPoints_nonempty 2).image (trigChebyshevMap 0 (2 * Real.pi)))
    (fun y ↦ |Real.sin y|) 0 fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      rcases (mem_chebyshevExtremaPoints_iff 2 u).mp hu with ⟨j, hj, rfl⟩
      have hθ : (j : ℝ) * Real.pi / (2 : ℕ) ∈ Set.Icc 0 Real.pi := ⟨by positivity,
        (div_le_iff₀ (by norm_num)).mpr (by
          have : (j : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          push_cast; nlinarith [Real.pi_pos])⟩
      rw [trigChebyshevMap_of_sub_eq_two_pi (by ring : 2 * Real.pi - 0 = 2 * Real.pi) hθ]
      rcases (by have := Finset.mem_range.mp hj; omega : j = 0 ∨ j = 1 ∨ j = 2) with
        rfl | rfl | rfl
      · simp
      · rw [show 2 * Real.pi - 2 * (((1 : ℕ) : ℝ) * Real.pi / (2 : ℕ)) = Real.pi by norm_num; ring,
          Real.sin_pi, abs_zero]
      · rw [show 2 * Real.pi - 2 * (((2 : ℕ) : ℝ) * Real.pi / (2 : ℕ)) = 0 by norm_num,
          Real.sin_zero, abs_zero]
  have hhalf := hC (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  change |Real.sin (Real.pi / 2)| ≤ C * sSup ((fun y : ℝ ↦ |Real.sin y|) '' (S : Set ℝ)) at hhalf
  rw [hzero, mul_zero, Real.sin_pi_div_two, abs_one] at hhalf; norm_num at hhalf

end Polynomial.Chebyshev
end
end
