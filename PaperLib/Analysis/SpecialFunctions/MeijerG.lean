module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Mellin–Barnes Meijer $G$-Function and Mellin Convolutions

This module develops the vertical-contour Mellin–Barnes theory of the Meijer $G$-function
$G^{m,n}_{p,q}(z \mid a_1, \dots, a_p ; b_1, \dots, b_q)$ (Prudnikov, Brychkov, and Marichev,
*Integrals and Series, Vol. 3*, §8.2.1; DLMF §16.17) for real parameter vectors and positive real
arguments on top of `mellin`, `mellinInv`, and `Real.upperIncompleteGamma`.

## Main declarations

* `Complex.meijerGKernel`, `Complex.meijerGKernel_def`, `Complex.meijerGKernel_conj_ofReal`:
  Mellin–Barnes Gamma-quotient kernel in $u = -s$ and Schwarz conjugation symmetry.
* `Real.MeijerGValidAbscissa`, `Real.meijerGValidAbscissa_iff`, `Real.MeijerGSeparated`,
  `Real.meijerGSeparated_iff`, `Real.instDecidableMeijerGSeparated`,
  `Real.MeijerGValidAbscissa.meijerGSeparated`, `Real.meijerGAbscissa`, `Real.meijerGAbscissa_def`,
  `Real.meijerGValidAbscissa_meijerGAbscissa`, `Real.exists_meijerGValidAbscissa_iff`:
  pole-separation strip, deterministic canonical abscissa, and existence characterization.
* `Real.meijerG`, `Real.meijerG_def`, `Real.meijerG_of_nonpos`, `Real.meijerG_of_not_separated`,
  `Real.meijerG_of_pos`, `Real.ofReal_meijerG_eq_mellinInv`, `Real.meijerG_eq_vertical_integral`,
  `Real.meijerG_eq_of_mellin`: canonical Meijer $G$-function, real-valuedness, $z^s$ vertical
  contour form, and general Mellin-inversion reduction criterion.
* `Real.meijerG_exp_neg`, `Real.meijerG_one_add_rpow_neg`, `Real.meijerG_one_add_rpow_neg_eq`,
  `Real.meijerG_one_add_inv`, `Real.hasMellin_upperIncompleteGamma`,
  `Real.mellin_upperIncompleteGamma`, `Real.meijerG_upperIncompleteGamma`: exact reductions to
  $e^{-z}$, $\Gamma(\xi)(1 + z)^{-\xi}$, $(1 + z)^{-1}$ (Prudnikov 8.4.2.5), and
  $\Gamma(\alpha, w)$ (Prudnikov 8.4.16.2).
* `Real.integrableOn_one_add_inv_mul_upperIncompleteGamma_sqrt`,
  `Real.integral_one_add_inv_mul_upperIncompleteGamma_sqrt`: rational–incomplete-Gamma Mellin
  convolution in terms of $G^{5,1}_{3,5}(\omega^2 / 4)$ (Prudnikov 2.24.1.1).
* `Real.meijerG_exp_neg_one`, `Real.meijerG_one_add_inv_one`, `Real.meijerG_five_one_pos`,
  `Real.not_meijerGSeparated_one_one_zero`: concrete evaluations, positivity, and sharpness.

## References

* Tri Nhu Do, Georges Kaddoum, Thanh Luan Nguyen, Daniel Benevides da Costa, Zygmunt J. Haas,
  *Multi-RIS-aided Wireless Systems: Statistical Characterization and Performance Analysis*,
  arXiv:2104.01912 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval ComplexConjugate

namespace Complex

/-- The Mellin–Barnes Gamma-quotient kernel of the Meijer $G$-function $G^{m,n}_{p,q}$ in the
Mellin-inversion variable $u = -s$:
$(\prod_{k < m} \Gamma(b_k + u) \prod_{j < n} \Gamma(1 - a_j - u)) /
 (\prod_{k \ge m} \Gamma(1 - b_k - u) \prod_{j \ge n} \Gamma(a_j + u))$. -/
def meijerGKernel (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (u : ℂ) : ℂ :=
  (∏ j : Fin q, if j.val < m then Gamma (b j + u) else (Gamma (1 - b j - u))⁻¹) *
    (∏ j : Fin p, if j.val < n then Gamma (1 - a j - u) else (Gamma (a j + u))⁻¹)

/-- Unfolding lemma for `Complex.meijerGKernel`. -/
theorem meijerGKernel_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (u : ℂ) :
    meijerGKernel m n a b u =
      (∏ j : Fin q, if j.val < m then Gamma (b j + u) else (Gamma (1 - b j - u))⁻¹) *
        (∏ j : Fin p, if j.val < n then Gamma (1 - a j - u) else (Gamma (a j + u))⁻¹) := by rfl

/-- Schwarz conjugation symmetry of `Complex.meijerGKernel` for real parameter vectors:
$K^{m,n}_{p,q}(a, b; \overline{u}) = \overline{K^{m,n}_{p,q}(a, b; u)}$. -/
theorem meijerGKernel_conj_ofReal (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (u : ℂ) :
    meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) (conj u) =
      conj (meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) u) := by
  rw [meijerGKernel_def, meijerGKernel_def, map_mul, map_prod, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_ <;> split_ifs
  · rw [← Gamma_conj, map_add, conj_ofReal]
  · rw [map_inv₀, ← Gamma_conj, map_sub, map_sub, map_one, conj_ofReal]
  · rw [← Gamma_conj, map_sub, map_sub, map_one, conj_ofReal]
  · rw [map_inv₀, ← Gamma_conj, map_add, conj_ofReal]

end Complex

namespace Real

/-! ### Pole-separation strip, canonical abscissa, and definition -/

/-- A vertical Mellin-inversion contour $\mathrm{Re}(u) = \sigma$ separates the left-half-plane
poles of $\prod_{k < m} \Gamma(b_k + u)$ from the right-half-plane poles of
$\prod_{j < n} \Gamma(1 - a_j - u)$ when $m \le q$, $n \le p$, $-b_k < \sigma$ ($k < m$), and
$\sigma < 1 - a_j$ ($j < n$). -/
def MeijerGValidAbscissa (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (σ : ℝ) : Prop :=
  m ≤ q ∧ n ≤ p ∧ (∀ k : Fin q, k.val < m → -b k < σ) ∧ (∀ j : Fin p, j.val < n → σ < 1 - a j)

@[simp, grind =]
theorem meijerGValidAbscissa_iff {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {σ : ℝ} :
    MeijerGValidAbscissa m n a b σ ↔
      m ≤ q ∧ n ≤ p ∧ (∀ k : Fin q, k.val < m → -b k < σ) ∧
        (∀ j : Fin p, j.val < n → σ < 1 - a j) := by rfl

/-- Pole-separation condition for the real-parameter Meijer $G$-function $G^{m,n}_{p,q}$:
$m \le q$, $n \le p$, and $-b_k < 1 - a_j$ for all $j < n$ and $k < m$. -/
def MeijerGSeparated (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) : Prop :=
  m ≤ q ∧ n ≤ p ∧ ∀ (j : Fin p) (k : Fin q), j.val < n → k.val < m → -b k < 1 - a j

@[simp, grind =]
theorem meijerGSeparated_iff {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} :
    MeijerGSeparated m n a b ↔
      m ≤ q ∧ n ≤ p ∧ ∀ (j : Fin p) (k : Fin q), j.val < n → k.val < m → -b k < 1 - a j := by rfl

/-- Classical decidability of `Real.MeijerGSeparated` over finite index tuples. -/
instance instDecidableMeijerGSeparated (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ)
    (b : Fin q → ℝ) : Decidable (MeijerGSeparated m n a b) := by
  rw [meijerGSeparated_iff]; infer_instance

/-- Any valid Mellin–Barnes abscissa witnesses pole separation. -/
theorem MeijerGValidAbscissa.meijerGSeparated {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {σ : ℝ} (h : MeijerGValidAbscissa m n a b σ) : MeijerGSeparated m n a b :=
  ⟨h.1, h.2.1, fun j k hj hk ↦ (h.2.2.1 k hk).trans (h.2.2.2 j hj)⟩

/-- Deterministic canonical vertical-contour abscissa $\sigma_{m,n}(a, b)$ in the pole-free strip
$(\max_{k < m} (-b_k), \min_{j < n} (1 - a_j))$: midpoint when both active index sets are
nonempty, $\max_{k < m} (-b_k) + 1$ when $n = 0 < m$, $\min_{j < n} (1 - a_j) - 1$ when
$m = 0 < n$, and $0$ when both active index sets are empty. -/
def meijerGAbscissa (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) : ℝ :=
  let sm : Finset (Fin q) := Finset.univ.filter (fun k : Fin q ↦ k.val < m)
  let sn : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < n)
  if hsm : sm.Nonempty then
    if hsn : sn.Nonempty then (sm.sup' hsm (fun k ↦ -b k) + sn.inf' hsn (fun j ↦ 1 - a j)) / 2
    else sm.sup' hsm (fun k ↦ -b k) + 1
  else if hsn : sn.Nonempty then sn.inf' hsn (fun j ↦ 1 - a j) - 1 else 0

/-- Unfolding lemma for `Real.meijerGAbscissa`. -/
theorem meijerGAbscissa_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) :
    meijerGAbscissa m n a b =
      let sm : Finset (Fin q) := Finset.univ.filter (fun k : Fin q ↦ k.val < m)
      let sn : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < n)
      if hsm : sm.Nonempty then
        if hsn : sn.Nonempty then (sm.sup' hsm (fun k ↦ -b k) + sn.inf' hsn (fun j ↦ 1 - a j)) / 2
        else sm.sup' hsm (fun k ↦ -b k) + 1
      else if hsn : sn.Nonempty then sn.inf' hsn (fun j ↦ 1 - a j) - 1 else 0 := by rfl

/-- Whenever $(m, n, a, b)$ is pole-separated, `Real.meijerGAbscissa m n a b` lies strictly inside
the pole-separation strip. -/
theorem meijerGValidAbscissa_meijerGAbscissa {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (h : MeijerGSeparated m n a b) : MeijerGValidAbscissa m n a b (meijerGAbscissa m n a b) := by
  rcases h with ⟨hmq, hnp, hsep⟩
  have hlt : ∀ (hsm : (Finset.univ.filter (fun i : Fin q ↦ i.val < m)).Nonempty)
      (hsn : (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).Nonempty),
      (Finset.univ.filter (fun i : Fin q ↦ i.val < m)).sup' hsm (fun i ↦ -b i) <
        (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).inf' hsn (fun j ↦ 1 - a j) :=
    fun hsm hsn ↦ (Finset.sup'_lt_iff hsm).mpr fun i hi ↦ (Finset.lt_inf'_iff hsn).mpr fun j hj ↦
      hsep j i (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  refine ⟨hmq, hnp, fun k hk ↦ ?_, fun j hj ↦ ?_⟩
  · have hk_m : k ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [meijerGAbscissa_def]; dsimp only; split_ifs with hsm hsn
    · linarith [Finset.le_sup' (fun i : Fin q ↦ -b i) hk_m, hlt hsm hsn]
    · linarith [Finset.le_sup' (fun i : Fin q ↦ -b i) hk_m]
    all_goals exact absurd ⟨k, hk_m⟩ hsm
  · have hj_m : j ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [meijerGAbscissa_def]; dsimp only; split_ifs with hsm hsn hsn'
    · linarith [Finset.inf'_le (fun i : Fin p ↦ 1 - a i) hj_m, hlt hsm hsn]
    · exact absurd ⟨j, hj_m⟩ hsn
    · linarith [Finset.inf'_le (fun i : Fin p ↦ 1 - a i) hj_m]
    · exact absurd ⟨j, hj_m⟩ hsn'

/-- Characterization of pole separation by existence of a valid Mellin–Barnes contour abscissa. -/
theorem exists_meijerGValidAbscissa_iff {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} :
    (∃ σ : ℝ, MeijerGValidAbscissa m n a b σ) ↔ MeijerGSeparated m n a b :=
  ⟨fun ⟨_, hσ⟩ ↦ hσ.meijerGSeparated, fun h ↦ ⟨_, meijerGValidAbscissa_meijerGAbscissa h⟩⟩

/-- The real Mellin–Barnes Meijer $G$-function $G^{m,n}_{p,q}(z \mid a ; b)$ for real parameter
vectors $a \in \mathbb{R}^p$, $b \in \mathbb{R}^q$, and $z \in \mathbb{R}$: defined on $z > 0$ for
pole-separated parameters via `mellinInv` along `meijerGAbscissa m n a b`, and $0$ otherwise. -/
def meijerG (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) : ℝ :=
  if 0 < z ∧ MeijerGSeparated m n a b then
    (mellinInv (meijerGAbscissa m n a b)
      (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z).re
  else 0

/-- Unfolding lemma for `Real.meijerG`. -/
theorem meijerG_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) :
    meijerG m n a b z =
      if 0 < z ∧ MeijerGSeparated m n a b then
        (mellinInv (meijerGAbscissa m n a b)
          (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z).re
      else 0 := by rfl

/-- Outside the positive half-line ($z \le 0$), `Real.meijerG` vanishes. -/
@[simp, grind =]
theorem meijerG_of_nonpos (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) {z : ℝ}
    (hz : z ≤ 0) : meijerG m n a b z = 0 := by
  rw [meijerG_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hz)]

/-- When pole separation fails, `Real.meijerG` takes the default value `0`. -/
theorem meijerG_of_not_separated {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (h : ¬ MeijerGSeparated m n a b) (z : ℝ) : meijerG m n a b z = 0 := by
  rw [meijerG_def, ite_eq_right_iff.mpr fun hz ↦ absurd hz.2 h]

/-- On $z > 0$ under pole separation, `Real.meijerG` unfolds to the real part of `mellinInv`. -/
theorem meijerG_of_pos {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {z : ℝ}
    (hz : 0 < z) (hsep : MeijerGSeparated m n a b) :
    meijerG m n a b z = (mellinInv (meijerGAbscissa m n a b)
      (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z).re := by
  rw [meijerG_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hsep⟩ h]

/-- For $z > 0$ and pole-separated real parameters $(m, n, a, b)$, the complex Mellin-inversion
integral defining `Real.meijerG` is purely real: its complex cast equals `mellinInv` directly. -/
theorem ofReal_meijerG_eq_mellinInv {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {z : ℝ}
    (hz : 0 < z) (hsep : MeijerGSeparated m n a b) :
    (meijerG m n a b z : ℂ) = mellinInv (meijerGAbscissa m n a b)
      (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z := by
  rw [meijerG_of_pos hz hsep]
  set σ : ℝ := meijerGAbscissa m n a b
  set K : ℂ → ℂ := Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
  refine Complex.conj_eq_iff_re.mp ?_
  let G : ℝ → ℂ := fun t ↦
    (z : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) • K ((σ : ℂ) + (t : ℂ) * Complex.I)
  rw [mellinInv, Complex.real_smul, map_mul, Complex.conj_ofReal]; congr 1; rw [← integral_conj]
  have hflip : (fun t : ℝ ↦ conj (G t)) = fun t : ℝ ↦ G (-t) := by
    ext t; dsimp only [G, K]
    have hu : conj ((σ : ℂ) + (t : ℂ) * Complex.I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← TauCeti.ofReal_cpow_conj hz.le,
      ← Complex.meijerGKernel_conj_ofReal, map_neg, hu]
  exact (congrArg (fun f : ℝ → ℂ ↦ ∫ t : ℝ, f t) hflip).trans
    (MeasureTheory.integral_neg_eq_self G volume)

/-- Equivalence between `Real.meijerG` and the classical $z^s$ ($s = -\sigma + i t$) vertical
Mellin–Barnes contour integral via $t \mapsto -t$. -/
theorem meijerG_eq_vertical_integral {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {z : ℝ}
    (hz : 0 < z) (hsep : MeijerGSeparated m n a b) :
    meijerG m n a b z = (2 * Real.pi)⁻¹ * (∫ t : ℝ,
      (z : ℂ) ^ ((-meijerGAbscissa m n a b : ℂ) + (t : ℂ) * Complex.I) *
        Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
          ((meijerGAbscissa m n a b : ℂ) - (t : ℂ) * Complex.I)).re := by
  rw [meijerG_of_pos hz hsep, mellinInv, one_div, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; congr 2
  let G : ℝ → ℂ := fun t ↦
    (z : ℂ) ^ (-((meijerGAbscissa m n a b : ℂ) + (t : ℂ) * Complex.I)) •
      Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
        ((meijerGAbscissa m n a b : ℂ) + (t : ℂ) * Complex.I)
  rw [← MeasureTheory.integral_neg_eq_self G volume]
  refine congrArg (fun f : ℝ → ℂ ↦ ∫ t : ℝ, f t) (funext fun t ↦ ?_)
  dsimp only [G]; rw [smul_eq_mul, Complex.ofReal_neg]; congr 2 <;> ring

/-- General Mellin-inversion reduction for `Real.meijerG`: if $f \colon \mathbb{R} \to \mathbb{R}$
is continuous at $z > 0$ and its Mellin transform converges on the separated contour
$\sigma = \mathrm{meijerGAbscissa}(m, n, a, b)$ to the vertically integrable `meijerGKernel`, then
`meijerG m n a b z = f z`. -/
theorem meijerG_eq_of_mellin {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {f : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hsep : MeijerGSeparated m n a b) (hcont : ContinuousAt f z)
    (hconv : MellinConvergent (fun x ↦ (f x : ℂ)) (meijerGAbscissa m n a b))
    (hmellin : ∀ t : ℝ, mellin (fun x ↦ (f x : ℂ))
        ((meijerGAbscissa m n a b : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
        ((meijerGAbscissa m n a b : ℂ) + (t : ℂ) * Complex.I))
    (hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)))
      (meijerGAbscissa m n a b)) : meijerG m n a b z = f z := by
  have hFf : Complex.VerticalIntegrable (mellin fun x ↦ (f x : ℂ)) (meijerGAbscissa m n a b) :=
    hvert.congr (Eventually.of_forall fun t ↦ (hmellin t).symm)
  have hinv := mellinInv_mellin_eq (meijerGAbscissa m n a b) (fun x ↦ (f x : ℂ)) hz hconv hFf
    (Complex.continuous_ofReal.continuousAt.comp hcont)
  have heq : mellinInv (meijerGAbscissa m n a b)
      (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z =
      mellinInv (meijerGAbscissa m n a b) (mellin fun x ↦ (f x : ℂ)) z := by
    simp only [mellinInv, hmellin]
  rw [meijerG_of_pos hz hsep, heq, hinv, Complex.ofReal_re]

/-! ### Elementary and incomplete-Gamma reductions -/

private lemma measurable_cpow_pair {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ f a ^ g a := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0))
    (Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const)
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul hg))

private lemma measurable_cpow_const_ofReal (c : ℂ) : Measurable fun x : ℝ ↦ (x : ℂ) ^ c :=
  measurable_cpow_pair Complex.continuous_ofReal.measurable measurable_const

private lemma continuous_one_add_max_rpow (ξ : ℝ) : Continuous fun x : ℝ ↦ (1 + max x 0) ^ ξ :=
  (by fun_prop : Continuous fun x : ℝ ↦ 1 + max x 0).rpow_const
    fun x ↦ Or.inl (by linarith [le_max_right x (0 : ℝ)])

private lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma continuous_gamma_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Exponential reduction $G^{1,0}_{0,1}(z \mid - ; 0) = e^{-z}$ for $z > 0$ via Cahen–Mellin
inversion of the Gamma function. -/
theorem meijerG_exp_neg {z : ℝ} (hz : 0 < z) : meijerG 1 0 ![] ![0] z = Real.exp (-z) := by
  have hsep : MeijerGSeparated 1 0 ![] ![0] :=
    ⟨le_rfl, le_rfl, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hσ : 0 < meijerGAbscissa 1 0 ![] ![0] := by
    simpa using (meijerGValidAbscissa_meijerGAbscissa hsep).2.2.1 0 (by decide)
  have hK : Complex.meijerGKernel 1 0 (fun j : Fin 0 ↦ ((![ ] j : ℝ) : ℂ))
      (fun k : Fin 1 ↦ ((![0] k : ℝ) : ℂ)) = Complex.Gamma := by
    ext u; simp [Complex.meijerGKernel]
  rw [meijerG_of_pos hz hsep, hK, Complex.mellinInv_Gamma hσ hz, Complex.ofReal_re]

private lemma abs_deriv_smul_beta_pullback (u : ℂ) (ξ : ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    |((1 - v) ^ 2)⁻¹| •
      (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1) * (((1 + v / (1 - v)) ^ (-ξ) : ℝ) : ℂ)) =
        (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((ξ : ℂ) - u - 1) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have h1v_eq : (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) := by push_cast; rfl
  have h1v_ne : (1 - (v : ℂ)) ≠ 0 := h1v_eq ▸ Complex.ofReal_ne_zero.mpr h1v.ne'
  have hpow_re : (1 + v / (1 - v)) ^ (-ξ) = (1 - v) ^ ξ := by
    rw [show 1 + v / (1 - v) = (1 - v)⁻¹ by field_simp; ring,
      inv_rpow h1v.le, ← rpow_neg h1v.le, neg_neg]
  have hdiv_c : (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1)) =
      (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ (-(u - 1)) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow hv.1.le, Complex.ofReal_inv,
      ← h1v_eq, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦ absurd
        (by rw [h1v_eq, Complex.arg_ofReal_of_nonneg h1v.le] at harg; exact harg)
        Real.pi_ne_zero.symm, ← Complex.cpow_neg]
  rw [Complex.real_smul, abs_of_nonneg (by positivity), hpow_re, Complex.ofReal_cpow h1v.le,
    ← h1v_eq, Complex.ofReal_inv, Complex.ofReal_pow, h1v_eq, ← h1v_eq,
    show ((1 - (v : ℂ)) ^ 2)⁻¹ = (1 - (v : ℂ)) ^ (-2 : ℂ) by
      rw [← Complex.cpow_ofNat, ← Complex.cpow_neg],
    hdiv_c, mul_left_comm ((1 - (v : ℂ)) ^ (-2 : ℂ)), mul_assoc,
    ← Complex.cpow_add _ _ h1v_ne, ← Complex.cpow_add _ _ h1v_ne]
  congr 2; ring

private lemma hasMellin_one_add_max_rpow_neg {u : ℂ} {ξ : ℝ} (hu : 0 < u.re) (huξ : u.re < ξ) :
    HasMellin (fun x : ℝ ↦ (((1 + max x 0) ^ (-ξ) : ℝ) : ℂ)) u
      (Complex.Gamma u * Complex.Gamma ((ξ : ℂ) - u) / Complex.Gamma (ξ : ℂ)) := by
  have hξu : 0 < ((ξ : ℂ) - u).re := by simp [Complex.sub_re]; linarith
  refine ⟨?_, ?_⟩
  · refine (TauCeti.integrableOn_rpow_mul_one_add_rpow hu (show 0 < ξ - u.re by linarith)).mono'
      ((measurable_cpow_const_ofReal (u - 1)).mul
        (Complex.continuous_ofReal.measurable.comp
          (continuous_one_add_max_rpow (-ξ)).measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re,
      Complex.one_re, max_eq_left hx.le, Complex.norm_real,
      Real.norm_of_nonneg (rpow_nonneg (by linarith) _)]
    exact le_of_eq (by ring_nf)
  · rw [mellin]
    have hcongr : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) • (((1 + max x 0) ^ (-ξ) : ℝ) : ℂ) =
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * (((1 + x) ^ (-ξ) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [smul_eq_mul, max_eq_left hx.le]
    have hchart : (fun v : ℝ ↦ v / (1 - v)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
      rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
    have hbeta : ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((ξ : ℂ) - u - 1) =
        Complex.betaIntegral u ((ξ : ℂ) - u) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hcongr, ← hchart,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun v hv ↦ (TauCeti.hasDerivAt_div_one_sub hv.2.ne).hasDerivWithinAt)
        (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
      setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ abs_deriv_smul_beta_pullback u ξ hv),
      hbeta]
    have hmul := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hξu
    rw [add_sub_cancel] at hmul
    rw [hmul, mul_div_cancel_left₀ _
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using hu.trans huξ))]

private lemma verticalIntegrable_gamma_mul_gamma_sub {σ ξ : ℝ} (hσ : 0 < σ) (hσξ : σ < ξ) :
    Complex.VerticalIntegrable (fun u : ℂ ↦ Complex.Gamma u * Complex.Gamma ((ξ : ℂ) - u)) σ := by
  have h1 : Integrable (fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont2 : Continuous (fun t : ℝ ↦
      Complex.Gamma ((ξ : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    ((continuous_gamma_vertical (show 0 < ξ - σ by linarith)).comp continuous_neg).congr
      fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  refine (h1.norm.const_mul (Real.Gamma (ξ - σ))).mono'
    (h1.aestronglyMeasurable.mul hcont2.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]
  have hre : 0 < (((ξ : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))).re := by
    simp [Complex.sub_re]; linarith
  exact mul_le_mul_of_nonneg_right
    (by simpa [Complex.sub_re] using Complex.norm_Gamma_le_Gamma_re hre) (norm_nonneg _)

/-- Binomial-power reduction $G^{1,1}_{1,1}(z \mid 1 - \xi ; 0) = \Gamma(\xi)\,(1 + z)^{-\xi}$
for $\xi > 0$ and $z > 0$ (Prudnikov 8.4.2.5, unnormalized form). -/
theorem meijerG_one_add_rpow_neg_eq {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 < z) :
    meijerG 1 1 ![1 - ξ] ![0] z = Real.Gamma ξ * (1 + z) ^ (-ξ) := by
  have hsep : MeijerGSeparated 1 1 ![1 - ξ] ![0] := by
    refine ⟨le_rfl, le_rfl, fun j k _ _ ↦ ?_⟩; fin_cases j; fin_cases k; simp [hξ]
  have hvalid := meijerGValidAbscissa_meijerGAbscissa hsep
  set σ : ℝ := meijerGAbscissa 1 1 ![1 - ξ] ![0]
  have hσ0 : 0 < σ := by simpa using hvalid.2.2.1 0 (by decide)
  have hσξ : σ < ξ := by simpa using hvalid.2.2.2 0 (by decide)
  let f : ℝ → ℝ := fun x ↦ Real.Gamma ξ * (1 + max x 0) ^ (-ξ)
  have hΓne : Complex.Gamma (ξ : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hξ)
  have hf_eq : (fun x : ℝ ↦ (f x : ℂ)) =
      fun x : ℝ ↦ (Complex.Gamma (ξ : ℂ)) • (((1 + max x 0) ^ (-ξ) : ℝ) : ℂ) := by
    ext x; simp [f, Complex.Gamma_ofReal]
  have hconv : MellinConvergent (fun x ↦ (f x : ℂ)) σ := by
    rw [hf_eq]
    exact (hasMellin_one_add_max_rpow_neg (u := (σ : ℂ))
      (by simpa using hσ0) (by simpa using hσξ)).1.const_smul (Complex.Gamma (ξ : ℂ))
  have hK : ∀ u : ℂ, Complex.meijerGKernel 1 1 (fun j ↦ ((![1 - ξ] j : ℝ) : ℂ))
      (fun k ↦ ((![0] k : ℝ) : ℂ)) u = Complex.Gamma u * Complex.Gamma ((ξ : ℂ) - u) :=
    fun u ↦ by simp [Complex.meijerGKernel, sub_sub_cancel]
  have hmellin : ∀ t : ℝ, mellin (fun x ↦ (f x : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 1 1 (fun j ↦ ((![1 - ξ] j : ℝ) : ℂ))
        (fun k ↦ ((![0] k : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    rw [hf_eq, mellin_const_smul, (hasMellin_one_add_max_rpow_neg
      (u := (σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ0]) (by simp [hσξ])).2,
      smul_eq_mul, mul_div_cancel₀ _ hΓne, hK]
  simpa [f, max_eq_left hz.le] using meijerG_eq_of_mellin hz hsep
    (continuous_const.mul (continuous_one_add_max_rpow (-ξ))).continuousAt hconv hmellin
    ((verticalIntegrable_gamma_mul_gamma_sub hσ0 hσξ).congr
      (Eventually.of_forall fun _ ↦ (hK _).symm))

/-- Binomial-power reduction $\Gamma(\xi)^{-1} G^{1,1}_{1,1}(z \mid 1 - \xi ; 0) = (1 + z)^{-\xi}$
for $\xi > 0$ and $z > 0$ (Prudnikov 8.4.2.5). -/
theorem meijerG_one_add_rpow_neg {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 < z) :
    (Real.Gamma ξ)⁻¹ * meijerG 1 1 ![1 - ξ] ![0] z = (1 + z) ^ (-ξ) := by
  rw [meijerG_one_add_rpow_neg_eq hξ hz, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hξ).ne']

/-- Cauchy kernel reduction $G^{1,1}_{1,1}(z \mid 0 ; 0) = (1 + z)^{-1}$ for $z > 0$. -/
theorem meijerG_one_add_inv {z : ℝ} (hz : 0 < z) : meijerG 1 1 ![0] ![0] z = (1 + z)⁻¹ := by
  simpa [Real.Gamma_one, rpow_neg_one] using meijerG_one_add_rpow_neg zero_lt_one hz

private lemma coneIndicator_slice_y {g : ℝ × ℝ → ℂ} (y : ℝ) :
    (fun x : ℝ ↦ ({q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}).indicator g (x, y)) =
      (Ioo (0 : ℝ) y).indicator (fun x : ℝ ↦ g (x, y)) := by
  ext x; by_cases hx : x ∈ Ioo (0 : ℝ) y
  · rw [indicator_of_mem (show (x, y) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from hx),
      indicator_of_mem hx]
  · rw [indicator_of_notMem (show (x, y) ∉ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from hx),
      indicator_of_notMem hx]

private lemma integrable_cone_upperIncompleteGamma {α : ℝ} {u : ℂ} (hα : 0 < α) (hu : 0 < u.re) :
    Integrable (({q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}).indicator fun q ↦
      (q.1 : ℂ) ^ (u - 1) * ((q.2 ^ (α - 1) * Real.exp (-q.2) : ℝ) : ℂ))
      (volume.prod volume) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_snd)).measurableSet
  let F : ℝ × ℝ → ℂ := S.indicator fun q ↦
    (q.1 : ℂ) ^ (u - 1) * ((q.2 ^ (α - 1) * Real.exp (-q.2) : ℝ) : ℂ)
  have hmeas : Measurable F := Measurable.indicator
    (((measurable_cpow_const_ofReal (u - 1)).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_snd.pow_const (α - 1)).mul (Real.measurable_exp.comp measurable_snd.neg)))) hS
  rw [MeasureTheory.integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hslice : ∀ y : ℝ, Integrable (fun x : ℝ ↦ F (x, y)) volume ∧
      (∫ x : ℝ, ‖F (x, y)‖) = (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (u.re)⁻¹ * (t ^ (α + u.re - 1) * Real.exp (-t))) y := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · have hzero : ∀ x : ℝ, F (x, y) = 0 := fun x ↦
        indicator_of_notMem (fun h : 0 < x ∧ x < y ↦ not_lt.mpr hy (h.1.trans h.2)) _
      exact ⟨by simp [hzero], by
        simp only [hzero, norm_zero, integral_zero]
        exact (indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy) _).symm⟩
    · have hF_eq : (fun x : ℝ ↦ F (x, y)) = (Ioo (0 : ℝ) y).indicator (fun x : ℝ ↦
          (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) := coneIndicator_slice_y y
      have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (u.re - 1)) (Ioo 0 y) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).congr_set_ae Ioo_ae_eq_Ioc
      have hnonneg_y : 0 ≤ y ^ (α - 1) * Real.exp (-y) :=
        mul_nonneg (rpow_nonneg hy.le _) (exp_nonneg _)
      have hint_x : IntegrableOn (fun x : ℝ ↦
          (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) (Ioo 0 y) volume := by
        refine (hint_rpow.mul_const (y ^ (α - 1) * Real.exp (-y))).mono'
          ((measurable_cpow_const_ofReal (u - 1)).mul measurable_const).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_of_nonneg hnonneg_y]
      refine ⟨by rw [hF_eq, integrable_indicator_iff measurableSet_Ioo]; exact hint_x, ?_⟩
      have hnorm_eq : (fun x : ℝ ↦ ‖F (x, y)‖) = (Ioo (0 : ℝ) y).indicator (fun x : ℝ ↦
          x ^ (u.re - 1) * (y ^ (α - 1) * Real.exp (-y))) := by
        ext x; rw [congrFun hF_eq x]; by_cases hx : x ∈ Ioo (0 : ℝ) y
        · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re,
            Complex.norm_real, Real.norm_of_nonneg hnonneg_y]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
      rw [hnorm_eq, integral_indicator measurableSet_Ioo, indicator_of_mem hy, integral_mul_const,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy.le,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hu.ne', sub_zero,
        div_eq_mul_inv, mul_comm (y ^ u.re) (u.re)⁻¹, mul_assoc, ← mul_assoc (y ^ u.re),
        ← rpow_add hy]
      congr 3; ring
  refine ⟨Eventually.of_forall fun y ↦ (hslice y).1, ?_⟩
  simp_rw [fun y ↦ (hslice y).2]; rw [integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_rpow_mul_exp_neg_Ioi_of_pos (by linarith) le_rfl).const_mul (u.re)⁻¹

/-- Mellin transform of the upper incomplete Gamma function (`HasMellin` form, DLMF 8.14.4):
for $\alpha > 0$ and $\mathrm{Re}(u) > 0$, $x \mapsto \Gamma(\alpha, x)$ has Mellin transform
$\Gamma(\alpha + u) / u$. -/
theorem hasMellin_upperIncompleteGamma {α : ℝ} {u : ℂ} (hα : 0 < α) (hu : 0 < u.re) :
    HasMellin (fun x : ℝ ↦ (upperIncompleteGamma α x : ℂ)) u
      (Complex.Gamma ((α : ℂ) + u) / u) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  let f : ℝ → ℝ → ℂ := fun x y ↦
    S.indicator (fun q ↦ (q.1 : ℂ) ^ (u - 1) * ((q.2 ^ (α - 1) * Real.exp (-q.2) : ℝ) : ℂ)) (x, y)
  have hint : Integrable (Function.uncurry f) (volume.prod volume) :=
    integrable_cone_upperIncompleteGamma hα hu
  have hslice_x : ∀ x : ℝ, ∫ y : ℝ, f x y = (Ioi (0 : ℝ)).indicator
      (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) • (upperIncompleteGamma α t : ℂ)) x := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · have h0 : ∀ y : ℝ, f x y = 0 := fun y ↦
        indicator_of_notMem (fun h : 0 < x ∧ x < y ↦ not_lt.mpr hx h.1) _
      simp only [h0, integral_zero]
      exact (indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx) _).symm
    · have h1 : (fun y : ℝ ↦ f x y) = (Ioi x).indicator (fun y : ℝ ↦
          (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) := by
        ext y; dsimp only [f]; by_cases hy : x < y
        · rw [indicator_of_mem (show (x, y) ∈ S from ⟨hx, hy⟩), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ S from fun h ↦ hy h.2), indicator_of_notMem hy]
      rw [h1, integral_indicator measurableSet_Ioi, indicator_of_mem hx, smul_eq_mul,
        integral_const_mul, upperIncompleteGamma_eq_integral hx.le, integral_ofReal_complex]
  refine ⟨?_, ?_⟩
  · have hint_left := hint.integral_prod_left
    change Integrable (fun x : ℝ ↦ ∫ y : ℝ, f x y) volume at hint_left
    rwa [funext hslice_x, integrable_indicator_iff measurableSet_Ioi] at hint_left
  · rw [mellin, ← integral_indicator measurableSet_Ioi, ← funext hslice_x,
      MeasureTheory.integral_integral_swap hint]
    have hslice_y : ∀ y : ℝ, ∫ x : ℝ, f x y = (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ u⁻¹ * ((t : ℂ) ^ (((α : ℂ) + u) - 1) * Complex.exp (-t))) y := fun y ↦ by
      rcases le_or_gt y 0 with hy | hy
      · have h0 : ∀ x : ℝ, f x y = 0 := fun x ↦
          indicator_of_notMem (fun h : 0 < x ∧ x < y ↦ not_lt.mpr hy (h.1.trans h.2)) _
        simp only [h0, integral_zero]
        exact (indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy) _).symm
      · have h1 : (fun x : ℝ ↦ f x y) = (Ioo (0 : ℝ) y).indicator (fun x : ℝ ↦
            (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) := coneIndicator_slice_y y
        have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
        rw [h1, integral_indicator measurableSet_Ioo, indicator_of_mem hy, integral_mul_const,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy.le,
          integral_cpow (Or.inl (by simp [Complex.sub_re]; linarith)), sub_add_cancel,
          Complex.ofReal_zero, Complex.zero_cpow hu_ne, sub_zero, div_eq_mul_inv,
          mul_comm ((y : ℂ) ^ u) u⁻¹, mul_assoc, Complex.ofReal_mul, Complex.ofReal_cpow hy.le,
          Complex.ofReal_exp, Complex.ofReal_neg, ← mul_assoc ((y : ℂ) ^ u),
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
        congr 3; push_cast; ring
    rw [funext hslice_y, integral_indicator measurableSet_Ioi, integral_const_mul, div_eq_inv_mul]
    congr 1; rw [Complex.Gamma_eq_integral (by simp; linarith), Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- Value of the Mellin transform of `Real.upperIncompleteGamma α` on $\mathrm{Re}(u) > 0$. -/
theorem mellin_upperIncompleteGamma {α : ℝ} {u : ℂ} (hα : 0 < α) (hu : 0 < u.re) :
    mellin (fun x : ℝ ↦ (upperIncompleteGamma α x : ℂ)) u = Complex.Gamma ((α : ℂ) + u) / u :=
  (hasMellin_upperIncompleteGamma hα hu).2

/-- Upper incomplete Gamma reduction $G^{2,0}_{1,2}(w \mid 1 ; \alpha, 0) = \Gamma(\alpha, w)$
for $\alpha > 0$ and $w > 0$ (Prudnikov 8.4.16.2). -/
theorem meijerG_upperIncompleteGamma {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    meijerG 2 0 ![1] ![α, 0] w = upperIncompleteGamma α w := by
  have hsep : MeijerGSeparated 2 0 ![1] ![α, 0] :=
    ⟨le_rfl, Nat.zero_le _, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  set σ : ℝ := meijerGAbscissa 2 0 ![1] ![α, 0]
  have hσ : 0 < σ := by simpa using (meijerGValidAbscissa_meijerGAbscissa hsep).2.2.1 1 (by decide)
  have hK : ∀ u : ℂ, 0 < u.re →
      Complex.meijerGKernel 2 0 (fun j ↦ ((![1] j : ℝ) : ℂ))
        (fun k ↦ ((![α, 0] k : ℝ) : ℂ)) u = Complex.Gamma ((α : ℂ) + u) / u := fun u hu ↦ by
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hΓu : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hu
    rw [Complex.meijerGKernel_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.ofNat_pos, Nat.one_lt_ofNat,
      ↓reduceIte, Nat.lt_irrefl, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      zero_add, Complex.ofReal_one]
    rw [add_comm (1 : ℂ) u, Complex.Gamma_add_one u hu_ne]; field_simp [hu_ne, hΓu]
  have hmellin : ∀ t : ℝ, mellin (fun x ↦ (upperIncompleteGamma α x : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 2 0 (fun j ↦ ((![1] j : ℝ) : ℂ))
        (fun k ↦ ((![α, 0] k : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have hu : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ]
    rw [mellin_upperIncompleteGamma hα hu, hK _ hu]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 2 0 (fun j ↦ ((![1] j : ℝ) : ℂ))
        (fun k ↦ ((![α, 0] k : ℝ) : ℂ))) σ := by
    have hΓ_int : Integrable (fun t : ℝ ↦
        Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
      Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdenom : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ : ℂ) + (t : ℂ) * Complex.I)) volume := by
      simp_rw [div_eq_mul_inv]
      refine AEStronglyMeasurable.mul ?_ hdenom.measurable.inv.aestronglyMeasurable
      simpa [Complex.ofReal_add, add_assoc] using hΓ_int.aestronglyMeasurable
    have hdiv_int : Complex.VerticalIntegrable (fun u : ℂ ↦ Complex.Gamma ((α : ℂ) + u) / u) σ := by
      refine (hΓ_int.norm.const_mul σ⁻¹).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
      have hnorm_u : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ :=
        calc σ ≤ |(σ : ℂ).re + ((t : ℂ) * Complex.I).re| := by simp [abs_of_pos hσ]
          _ = |((σ : ℂ) + (t : ℂ) * Complex.I).re| := by rw [Complex.add_re]
          _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      rw [norm_div, show ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          ((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hσ hnorm_u) (norm_nonneg _)
    exact hdiv_int.congr (Eventually.of_forall fun _ ↦ (hK _ (by simp [hσ])).symm)
  exact meijerG_eq_of_mellin hw hsep (continuous_upperIncompleteGamma hα).continuousAt
    (hasMellin_upperIncompleteGamma hα (u := (σ : ℂ)) (by simpa using hσ)).1 hmellin hvert

/-! ### Rational–incomplete-Gamma Mellin convolution (Prudnikov 2.24.1.1) -/

private lemma hasMellin_upperIncompleteGamma_sqrt {α ω : ℝ} {u : ℂ} (hα : 0 < α) (hω : 0 < ω)
    (hu : 0 < u.re) :
    HasMellin (fun z : ℝ ↦ (upperIncompleteGamma α (ω * Real.sqrt z) : ℂ)) u
      ((ω : ℂ) ^ (-2 * u) * (Complex.Gamma ((α : ℂ) + 2 * u) / u)) := by
  let h : ℝ → ℂ := fun x ↦ (upperIncompleteGamma α (ω * x) : ℂ)
  have h2u : 0 < (2 * u).re := by simp [hu]
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hconv_rpow : MellinConvergent (fun z : ℝ ↦ h (z ^ (1 / 2 : ℝ))) u := by
    rw [MellinConvergent.comp_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show u / ((1 / 2 : ℝ) : ℂ) = 2 * u by push_cast; ring]
    exact (MellinConvergent.comp_mul_left hω).mpr (hasMellin_upperIncompleteGamma hα h2u).1
  have hcongr_eq : ∀ z ∈ Ioi (0 : ℝ),
      h (z ^ (1 / 2 : ℝ)) = (upperIncompleteGamma α (ω * Real.sqrt z) : ℂ) :=
    fun z _ ↦ by simp [h, Real.sqrt_eq_rpow]
  refine ⟨hconv_rpow.congr_fun (fun z hz ↦ by dsimp only; rw [hcongr_eq z hz])
    measurableSet_Ioi, ?_⟩
  have hm_eq : mellin (fun z : ℝ ↦ (upperIncompleteGamma α (ω * Real.sqrt z) : ℂ)) u =
      mellin (fun z : ℝ ↦ h (z ^ (1 / 2 : ℝ))) u :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by dsimp only; rw [hcongr_eq z hz]
  rw [hm_eq, mellin_comp_rpow, show |(1 / 2 : ℝ)|⁻¹ = (2 : ℝ) by norm_num,
    show u / ((1 / 2 : ℝ) : ℂ) = 2 * u by push_cast; ring,
    mellin_comp_mul_left (fun x ↦ (upperIncompleteGamma α x : ℂ)) (2 * u) hω,
    mellin_upperIncompleteGamma hα h2u, Complex.real_smul, smul_eq_mul]
  push_cast; field_simp [hu_ne]

/-- Integrability of $z \mapsto (z + 1)^{-1}\,\Gamma(\alpha, \omega\sqrt{z})$ on $(0, \infty)$ for
$\alpha > 0$ and $\omega > 0$. -/
theorem integrableOn_one_add_inv_mul_upperIncompleteGamma_sqrt {α ω : ℝ} (hα : 0 < α)
    (hω : 0 < ω) :
    IntegrableOn (fun z : ℝ ↦ (z + 1)⁻¹ * upperIncompleteGamma α (ω * Real.sqrt z)) (Ioi 0) := by
  refine (hasMellin_upperIncompleteGamma_sqrt hα hω (u := (1 / 2 : ℂ)) (by norm_num)).1.norm.mono'
    (((measurable_id.add measurable_const).inv).mul
      ((continuous_upperIncompleteGamma hα).measurable.comp
        (measurable_const.mul Real.continuous_sqrt.measurable))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hnonneg : 0 ≤ upperIncompleteGamma α (ω * Real.sqrt z) := upperIncompleteGamma_nonneg α _
  have hle_inv : (z + 1)⁻¹ ≤ z ^ ((1 / 2 : ℝ) - 1) := by
    have hinv : (z + 1)⁻¹ ≤ (Real.sqrt z)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hz)
      (by nlinarith [sq_nonneg (Real.sqrt z - 1), Real.sq_sqrt hz.le, Real.sqrt_pos.mpr hz])
    rwa [Real.sqrt_eq_rpow, ← rpow_neg hz.le, show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by ring] at hinv
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnonneg), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos hz, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  simpa using mul_le_mul_of_nonneg_right hle_inv hnonneg

private lemma one_add_inv_eq_vertical_integral {σ z : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) :
    ((z + 1)⁻¹ : ℂ) = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, (z : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        (Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
  let f : ℝ → ℂ := fun x ↦ (((1 + max x 0) ^ (-1 : ℝ) : ℝ) : ℂ)
  let σ' : ℝ := 1 - σ
  have h1σ_pos : 0 < σ' := by dsimp [σ']; linarith
  have h1σ_lt : σ' < 1 := by dsimp [σ']; linarith
  have hmellin : ∀ t : ℝ, mellin f ((σ' : ℂ) + (t : ℂ) * Complex.I) =
      Complex.Gamma ((σ' : ℂ) + (t : ℂ) * Complex.I) *
        Complex.Gamma (1 - ((σ' : ℂ) + (t : ℂ) * Complex.I)) := fun t ↦ by
    simpa [f, Complex.Gamma_one] using (hasMellin_one_add_max_rpow_neg
      (u := (σ' : ℂ) + (t : ℂ) * Complex.I) (ξ := 1) (by simp [h1σ_pos]) (by simp [h1σ_lt])).2
  have hinv := mellinInv_mellin_eq σ' f hz
    (hasMellin_one_add_max_rpow_neg (u := (σ' : ℂ)) (ξ := 1)
      (by simpa using h1σ_pos) (by simpa using h1σ_lt)).1
    ((verticalIntegrable_gamma_mul_gamma_sub h1σ_pos h1σ_lt).congr
      (Eventually.of_forall fun t ↦ by simpa using (hmellin t).symm))
    (Complex.continuous_ofReal.continuousAt.comp (continuous_one_add_max_rpow (-1)).continuousAt)
  have hf_z : f z = ((z + 1)⁻¹ : ℂ) := by simp [f, max_eq_left hz.le, rpow_neg_one, add_comm]
  rw [← hf_z, ← hinv, mellinInv]; congr 1; simp_rw [hmellin, smul_eq_mul]
  let G : ℝ → ℂ := fun t ↦ (z : ℂ) ^ (-((σ' : ℂ) + (t : ℂ) * Complex.I)) *
    (Complex.Gamma ((σ' : ℂ) + (t : ℂ) * Complex.I) *
      Complex.Gamma (1 - ((σ' : ℂ) + (t : ℂ) * Complex.I)))
  rw [← MeasureTheory.integral_neg_eq_self G volume]
  refine congrArg (fun g : ℝ → ℂ ↦ ∫ t : ℝ, g t) (funext fun t ↦ ?_)
  dsimp only [G, σ']
  rw [show -(((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 by push_cast; ring,
      show (((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        1 - ((σ : ℂ) + (t : ℂ) * Complex.I) by push_cast; ring,
      show 1 - (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) = (σ : ℂ) + (t : ℂ) * Complex.I by ring,
      mul_comm (Complex.Gamma (1 - _))]

private lemma meijerGKernel_five_one_mul_prefactor {α ω : ℝ} {u : ℂ} (hω : 0 < ω) (hu : 0 < u.re) :
    ((2 ^ (α - 1) / Real.sqrt Real.pi : ℝ) : ℂ) * (((ω ^ 2 / 4 : ℝ) : ℂ) ^ (-u) *
      Complex.meijerGKernel 5 1 (fun j ↦ ((![0, 1 / 2, 1] j : ℝ) : ℂ))
        (fun k ↦ ((![α / 2, (α + 1) / 2, 0, 1 / 2, 0] k : ℝ) : ℂ)) u) =
      ((ω : ℂ) ^ (-2 * u) * (Complex.Gamma ((α : ℂ) + 2 * u) / u)) *
        (Complex.Gamma u * Complex.Gamma (1 - u)) := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hΓu : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hu
  set w : ℂ := (1 / 2 : ℂ) + u
  have hΓhalf : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [w]; linarith)
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Complex.meijerGKernel_def]
  have hprod5 : (∏ k : Fin 5, if k.val < 5 then
        Complex.Gamma (((![α / 2, (α + 1) / 2, 0, 1 / 2, 0] k : ℝ) : ℂ) + u)
      else (Complex.Gamma (1 - ((![α / 2, (α + 1) / 2, 0, 1 / 2, 0] k : ℝ) : ℂ) - u))⁻¹) =
      (Complex.Gamma ((α : ℂ) / 2 + u) * Complex.Gamma ((α : ℂ) / 2 + u + 1 / 2)) *
        Complex.Gamma u * Complex.Gamma w * Complex.Gamma u := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
      Nat.lt_succ_self, show (0 : ℕ) < 5 by decide, show 0 + 1 < 5 by decide,
      show 0 + 1 + 1 < 5 by decide, show 0 + 1 + 1 + 1 < 5 by decide, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_add, mul_one]
    rw [show ((α : ℂ) + 1) / 2 + u = ((α : ℂ) / 2 + u) + 1 / 2 by ring]; dsimp only [w]; ring
  have hprod3 : (∏ j : Fin 3, if j.val < 1 then
        Complex.Gamma (1 - ((![0, 1 / 2, 1] j : ℝ) : ℂ) - u)
      else (Complex.Gamma (((![0, 1 / 2, 1] j : ℝ) : ℂ) + u))⁻¹) =
      Complex.Gamma (1 - u) * (Complex.Gamma w)⁻¹ * (u * Complex.Gamma u)⁻¹ := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
      zero_lt_one, show ¬ (0 + 1 < 1) by decide, show ¬ (0 + 1 + 1 < 1) by decide, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Complex.ofReal_zero, sub_zero,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one]
    rw [add_comm (1 : ℂ) u, Complex.Gamma_add_one u hu_ne]; dsimp only [w]; ring
  rw [hprod5, hprod3, Complex.Gamma_mul_Gamma_add_half ((α : ℂ) / 2 + u),
    show 2 * ((α : ℂ) / 2 + u) = (α : ℂ) + 2 * u by ring]
  have hpow_ω : ((ω ^ 2 / 4 : ℝ) : ℂ) ^ (-u) *
      ((2 ^ (α - 1) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - ((α : ℂ) + 2 * u)) = (ω : ℂ) ^ (-2 * u) := by
    have hω2_pos : 0 < ω / 2 := by positivity
    have hsq_cpow : (((ω / 2) ^ 2 : ℝ) : ℂ) ^ (-u) = ((ω / 2 : ℝ) : ℂ) ^ (-2 * u) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hω2_pos 2).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hω2_pos.ne'),
        ← Complex.ofReal_log (pow_pos hω2_pos 2).le, ← Complex.ofReal_log hω2_pos.le, Real.log_pow]
      congr 1; push_cast; ring
    have htwo_pow : ((2 ^ (α - 1) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - ((α : ℂ) + 2 * u)) =
        (2 : ℂ) ^ (-2 * u) := by
      rw [Complex.ofReal_cpow zero_le_two, Complex.ofReal_ofNat, Complex.ofReal_sub,
        Complex.ofReal_one, ← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    rw [show (ω ^ 2 / 4 : ℝ) = (ω / 2) ^ 2 by ring, hsq_cpow, mul_assoc, htwo_pow,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul_cpow hω2_pos.le,
      ← Complex.ofReal_mul, div_mul_cancel₀ ω two_ne_zero]
  rw [Complex.ofReal_div]
  calc ((2 ^ (α - 1) : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ) * (((ω ^ 2 / 4 : ℝ) : ℂ) ^ (-u) *
          (Complex.Gamma ((α : ℂ) + 2 * u) * (2 : ℂ) ^ (1 - ((α : ℂ) + 2 * u)) *
            (Real.sqrt Real.pi : ℂ) * Complex.Gamma u * Complex.Gamma w * Complex.Gamma u *
            (Complex.Gamma (1 - u) * (Complex.Gamma w)⁻¹ * (u * Complex.Gamma u)⁻¹)))
      = (((ω ^ 2 / 4 : ℝ) : ℂ) ^ (-u) * ((2 ^ (α - 1) : ℝ) : ℂ) *
          (2 : ℂ) ^ (1 - ((α : ℂ) + 2 * u))) *
        ((Complex.Gamma ((α : ℂ) + 2 * u) / u) * (Complex.Gamma u * Complex.Gamma (1 - u))) := by
        field_simp [hu_ne, hΓu, hΓhalf, hsqrt_ne]
    _ = ((ω : ℂ) ^ (-2 * u) * (Complex.Gamma ((α : ℂ) + 2 * u) / u)) *
          (Complex.Gamma u * Complex.Gamma (1 - u)) := by rw [hpow_ω, mul_assoc]

/-- **Rational–incomplete-Gamma Mellin convolution** (Prudnikov, Brychkov, and Marichev, Vol. 3,
2.24.1.1): for all $\alpha > 0$ and $\omega > 0$,
$\int_0^\infty (z + 1)^{-1}\,\Gamma(\alpha, \omega\sqrt{z})\,\mathrm{d}z =
 (2^{\alpha - 1} / \sqrt{\pi})\,
 G^{5,1}_{3,5}(\omega^2 / 4 \mid 0, 1/2, 1 ; \alpha/2, (\alpha + 1)/2, 0, 1/2, 0)$. -/
theorem integral_one_add_inv_mul_upperIncompleteGamma_sqrt {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    ∫ z in Ioi (0 : ℝ), (z + 1)⁻¹ * upperIncompleteGamma α (ω * Real.sqrt z) =
      2 ^ (α - 1) / Real.sqrt Real.pi *
        meijerG 5 1 ![0, 1 / 2, 1] ![α / 2, (α + 1) / 2, 0, 1 / 2, 0] (ω ^ 2 / 4) := by
  let a₅ : Fin 3 → ℝ := ![0, 1 / 2, 1]
  let b₅ : Fin 5 → ℝ := ![α / 2, (α + 1) / 2, 0, 1 / 2, 0]
  have hsep : MeijerGSeparated 5 1 a₅ b₅ := by
    refine ⟨le_rfl, by decide, fun j k hj _ ↦ ?_⟩
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
    fin_cases k <;> simp [a₅, b₅] <;> linarith
  have hvalid := meijerGValidAbscissa_meijerGAbscissa hsep
  set σ : ℝ := meijerGAbscissa 5 1 a₅ b₅
  have hσ0 : 0 < σ := by simpa [b₅] using hvalid.2.2.1 2 (by decide)
  have hσ1 : σ < 1 := by simpa [a₅] using hvalid.2.2.2 0 (by decide)
  let g : ℝ → ℂ := fun z ↦ (upperIncompleteGamma α (ω * Real.sqrt z) : ℂ)
  let u : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ → ℝ → ℂ := fun z t ↦
    ((z : ℂ) ^ (u t - 1) * g z) * (Complex.Gamma (u t) * Complex.Gamma (1 - u t))
  have hA : Integrable (fun z : ℝ ↦ ‖(z : ℂ) ^ ((σ : ℂ) - 1) • g z‖) μ :=
    (hasMellin_upperIncompleteGamma_sqrt hα hω (u := (σ : ℂ)) (by simpa using hσ0)).1.norm
  have hB : Integrable (fun t : ℝ ↦ ‖Complex.Gamma (u t) * Complex.Gamma (1 - u t)‖) volume :=
    (verticalIntegrable_gamma_mul_gamma_sub hσ0 hσ1).norm
  have hmeas_Φ : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod volume) := by
    have hm1 : Measurable g := Complex.continuous_ofReal.measurable.comp
      ((continuous_upperIncompleteGamma hα).measurable.comp
        (measurable_const.mul Real.continuous_sqrt.measurable))
    have hm_u : Measurable u :=
      measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const)
    have hcont_G2 : Continuous (fun t : ℝ ↦ Complex.Gamma (1 - u t)) :=
      ((continuous_gamma_vertical (show 0 < 1 - σ by linarith)).comp continuous_neg).congr
        fun _ ↦ congrArg Complex.Gamma (by dsimp [u]; push_cast; ring)
    exact (((measurable_cpow_pair (Complex.continuous_ofReal.measurable.comp measurable_fst)
        ((hm_u.comp measurable_snd).sub measurable_const)).mul (hm1.comp measurable_fst)).mul
      (((continuous_gamma_vertical hσ0).measurable.mul hcont_G2.measurable).comp
        measurable_snd)).aestronglyMeasurable
  have hint_Φ : Integrable (Function.uncurry Φ) (μ.prod volume) := by
    refine (hA.mul_prod hB).mono' hmeas_Φ ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioi)] with p (hp : 0 < p.1)
    simp only [Function.uncurry, Φ, smul_eq_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, u, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, Complex.one_re, add_zero]
    exact le_rfl
  have hleft : (1 / (2 * Real.pi) : ℝ) • (∫ z, ∫ t : ℝ, Φ z t ∂volume ∂μ) =
      ((∫ z in Ioi (0 : ℝ), (z + 1)⁻¹ * upperIncompleteGamma α (ω * Real.sqrt z) : ℝ) : ℂ) := by
    have hcongr : ∫ z, (∫ t : ℝ, Φ z t) ∂μ = ∫ z in Ioi (0 : ℝ), ((2 * Real.pi : ℝ) : ℂ) *
        (((z + 1)⁻¹ * upperIncompleteGamma α (ω * Real.sqrt z) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have hpull : ∫ t : ℝ, Φ z t = g z * ∫ t : ℝ, (z : ℂ) ^ (u t - 1) *
          (Complex.Gamma (u t) * Complex.Gamma (1 - u t)) := by
        rw [show (fun t : ℝ ↦ Φ z t) = fun t ↦
          g z * ((z : ℂ) ^ (u t - 1) * (Complex.Gamma (u t) * Complex.Gamma (1 - u t))) from
          funext fun _ ↦ by dsimp only [Φ]; ring, integral_const_mul]
      have hvert_z := one_add_inv_eq_vertical_integral hσ0 hσ1 hz
      rw [Complex.real_smul, one_div, Complex.ofReal_inv] at hvert_z
      have hint_z : ∫ t : ℝ, (z : ℂ) ^ (u t - 1) *
          (Complex.Gamma (u t) * Complex.Gamma (1 - u t)) =
          ((2 * Real.pi : ℝ) : ℂ) * ((z + 1)⁻¹ : ℂ) := by
        rw [hvert_z, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)),
          one_mul]
      rw [hpull, hint_z]; dsimp only [g]; push_cast; ring
    rw [hcongr, integral_const_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      one_div_mul_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one, one_mul,
      integral_ofReal_complex]
  have hright : (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, ∫ z, Φ z t ∂μ) =
      ((2 ^ (α - 1) / Real.sqrt Real.pi : ℝ) : ℂ) * mellinInv σ
        (Complex.meijerGKernel 5 1 (fun j ↦ (a₅ j : ℂ)) (fun k ↦ (b₅ k : ℂ))) (ω ^ 2 / 4) := by
    have hinner : ∀ t : ℝ, ∫ z, Φ z t ∂μ = ((2 ^ (α - 1) / Real.sqrt Real.pi : ℝ) : ℂ) *
        (((ω ^ 2 / 4 : ℝ) : ℂ) ^ (-u t) *
          Complex.meijerGKernel 5 1 (fun j ↦ (a₅ j : ℂ)) (fun k ↦ (b₅ k : ℂ)) (u t)) := fun t ↦ by
      have hu_re : 0 < (u t).re := by simp [u, hσ0]
      change ∫ z in Ioi (0 : ℝ),
          ((z : ℂ) ^ (u t - 1) • g z) * (Complex.Gamma (u t) * Complex.Gamma (1 - u t)) = _
      rw [integral_mul_const]
      exact ((congrArg (· * _) (hasMellin_upperIncompleteGamma_sqrt hα hω hu_re).2).trans
        (meijerGKernel_five_one_mul_prefactor hω hu_re).symm)
    simp_rw [hinner]; rw [integral_const_mul, mellinInv, Complex.real_smul, Complex.real_smul]
    simp only [smul_eq_mul, u]; ring
  have hre := congrArg Complex.re
    (hleft.symm.trans ((congrArg _ (MeasureTheory.integral_integral_swap hint_Φ)).trans hright))
  rwa [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← meijerG_of_pos (by positivity) hsep] at hre

/-! ### Concrete evaluations, strict positivity, and pole-separation sharpness -/

/-- Concrete evaluation $G^{1,0}_{0,1}(1 \mid - ; 0) = e^{-1}$. -/
theorem meijerG_exp_neg_one : meijerG 1 0 ![] ![0] 1 = Real.exp (-1) := meijerG_exp_neg zero_lt_one

/-- Concrete evaluation $G^{1,1}_{1,1}(1 \mid 0 ; 0) = 1 / 2$. -/
theorem meijerG_one_add_inv_one : meijerG 1 1 ![0] ![0] 1 = 1 / 2 := by
  rw [meijerG_one_add_inv zero_lt_one]; norm_num

/-- Strict positivity of $G^{5,1}_{3,5}(\omega^2 / 4 \mid 0, 1/2, 1 ; \alpha/2, (\alpha+1)/2, 0,
1/2, 0)$ for all $\alpha > 0$ and $\omega > 0$. -/
theorem meijerG_five_one_pos {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    0 < meijerG 5 1 ![0, 1 / 2, 1] ![α / 2, (α + 1) / 2, 0, 1 / 2, 0] (ω ^ 2 / 4) := by
  have hf_pos : ∀ z ∈ Ioi (0 : ℝ), 0 < (z + 1)⁻¹ * upperIncompleteGamma α (ω * Real.sqrt z) :=
    fun z (hz : 0 < z) ↦ mul_pos (inv_pos.mpr (by linarith))
      (upperIncompleteGamma_pos_of_pos_right (mul_pos hω (Real.sqrt_pos.mpr hz)))
  have hint_pos : 0 < ∫ z in Ioi (0 : ℝ),
      (z + 1)⁻¹ * upperIncompleteGamma α (ω * Real.sqrt z) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (integrableOn_one_add_inv_mul_upperIncompleteGamma_sqrt hα hω)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using (hf_pos z hz).le
    · rw [show Function.support
          (fun z : ℝ ↦ (z + 1)⁻¹ * upperIncompleteGamma α (ω * Real.sqrt z)) ∩ Ioi 0 = Ioi 0 from
          Set.ext fun z ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos z h).ne', h⟩⟩, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  rw [integral_one_add_inv_mul_upperIncompleteGamma_sqrt hα hω] at hint_pos
  exact pos_of_mul_pos_right hint_pos
    (div_pos (rpow_pos_of_pos zero_lt_two _) (Real.sqrt_pos.mpr Real.pi_pos)).le

/-- Pole-separation sharpness witness: $(m, n) = (1, 1)$ with $a = (1)$ and $b = (0)$ fails
`Real.MeijerGSeparated` due to the colliding poles of $\Gamma(u)$ and $\Gamma(-u)$ at $u = 0$. -/
theorem not_meijerGSeparated_one_one_zero : ¬ MeijerGSeparated 1 1 ![1] ![0] := fun h ↦ by
  have hlt := h.2.2 0 0 (by decide) (by decide); norm_num at hlt

end Real
