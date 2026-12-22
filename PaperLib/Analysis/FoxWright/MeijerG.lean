module

public import PaperLib.Analysis.FoxWright.GeneralFoxH

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# General Univariate Meijer $G$-Function $G_{p,q}^{m,n}$

Develops the general univariate Meijer $G$-function
$$G_{p,q}^{m,n}\!\left(z \,\middle|\,
  \begin{smallmatrix}a_1,\dots,a_p\\ b_1,\dots,b_q\end{smallmatrix}\right)
  = H_{p,q}^{m,n}\!\left(z \,\middle|\,
  \begin{smallmatrix}(a_1,1),\dots,(a_p,1)\\ (b_1,1),\dots,(b_q,1)\end{smallmatrix}\right)
  = \frac{1}{2\pi i} \int_{c - i\infty}^{c + i\infty}
    \frac{\prod_{j=1}^m \Gamma(b_j + s)\prod_{i=1}^n \Gamma(1 - a_i - s)}
         {\prod_{j=m+1}^q \Gamma(1 - b_j - s)\prod_{i=n+1}^p \Gamma(a_i + s)}
    \, z^{-s}\,\mathrm{d}s$$
by specialization of `PaperLib.Analysis.FoxWright.GeneralFoxH` to unit scaling parameters
$\alpha_i = \beta_j = 1$, together with complex analyticity of general Mellin transforms across
open vertical convergence strips and an analytic Mellin-strip uniqueness principle for
`Real.sectorialMeijerG`:

1. **Meijer-$G$ kernel, strip predicates, and contour definitions**: `Complex.meijerGKernelReal`,
   `Complex.meijerGDeltaStar`, `Complex.InMeijerGStrip`, `Complex.SeparatesMeijerGPoles`,
   `Complex.meijerGAbscissa`, `Complex.MeijerGValid`, `Complex.sectorialMeijerG`, and
     `Real.sectorialMeijerG`,
   together with unit-scaling reductions to `Complex.sectorialFoxH` and `Real.sectorialFoxH`.
2. **Analyticity, vertical integrability, abscissa invariance, and Mellin transform**:
   Schwarz reflection symmetry, holomorphy of `Complex.meijerGKernelReal` on
   `{s : ℂ | InMeijerGStrip ... s.re}`, vertical integrability, Cauchy contour invariance,
   power-law bounds, sectorial holomorphy on `Complex.slitPlane ∩ {|arg z| < π Δ* / 2}`,
   real analyticity and continuity on `(0, ∞)`, Borel measurability, and forward Mellin
   inversion `Real.hasMellin_sectorialMeijerG`.
3. **Strip analyticity and Mellin-moment uniqueness on `(0, ∞)`**:
   `MeasureTheory.analyticOnNhd_mellin_of_mellinConvergent` proves complex analyticity of
   `mellin f` on `{s : ℂ | a < s.re ∧ s.re < b}` purely from `MellinConvergent f a` and
   `MellinConvergent f b`, yielding `Real.sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo`: any
     continuous
   function on `(0, ∞)` matching `Complex.meijerGKernelReal` on a nontrivial real interval inside
   the convergence strip agrees pointwise with `Real.sectorialMeijerG` on all of `(0, ∞)`.

## Main declarations

* `Complex.meijerGKernelReal`, `Complex.meijerGDeltaStar`, `Complex.InMeijerGStrip`,
  `Complex.SeparatesMeijerGPoles`, `Complex.meijerGAbscissa`, `Complex.MeijerGValid`,
  `Complex.sectorialMeijerG`, `Real.sectorialMeijerG`, `Complex.sectorialMeijerG_eq_sectorialFoxH`,
    `Real.sectorialMeijerG_eq_sectorialFoxH`,
  `Complex.meijerGKernelReal_conj`, `Complex.ofReal_sectorialMeijerG`.
* `Complex.differentiableOn_meijerGKernelReal`, `Complex.analyticOnNhd_meijerGKernelReal`,
  `Complex.verticalIntegrable_meijerGKernelReal`, `Real.sectorialMeijerG_eq_mellinInv`,
  `Real.norm_sectorialMeijerG_le_rpow`, `Complex.analyticOnNhd_sectorialMeijerG_sector`,
  `Complex.analyticOnNhd_sectorialMeijerG_slitPlane`, `Complex.analyticOnNhd_sectorialMeijerG`,
  `Real.analyticOnNhd_sectorialMeijerG`, `Real.continuousOn_sectorialMeijerG`,
    `Real.measurable_sectorialMeijerG`,
  `Real.hasMellin_sectorialMeijerG`, `Real.mellin_sectorialMeijerG`.
* `MeasureTheory.analyticOnNhd_mellin_of_mellinConvergent`,
  `Real.sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo`.

## References

* Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, Melike Erol-Kantarci,
  *Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty*,
  arXiv:2112.08985 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Complex

/-! ### 1. General Meijer-$G$ Symbol, Strip Predicates, and Definitions -/

/-- General Mellin–Barnes Gamma-ratio symbol $\mathcal{K}_{p,q}^{m,n}(s \mid a; b)$ of Meijer's
$G$-function $G_{p,q}^{m,n}$:
$$\mathcal{K}_{p,q}^{m,n}(s) =
  \frac{\left(\prod_{j < m} \Gamma(b_j + s)\right)
        \left(\prod_{i < n} \Gamma(1 - a_i - s)\right)}
       {\left(\prod_{j \ge m} \Gamma(1 - b_j - s)\right)
        \left(\prod_{i \ge n} \Gamma(a_i + s)\right)}.$$ -/
def meijerGKernelReal (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (s : ℂ) : ℂ :=
  foxHKernelGen m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) s

/-- Function-level unfolding of `Complex.meijerGKernelReal`. -/
lemma meijerGKernelReal_def (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    meijerGKernelReal m n p q a b = fun s ↦
      ((∏ j : Fin q, if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + s) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then Complex.Gamma (1 - (a i : ℂ) - s) else 1)) /
      ((∏ j : Fin q, if m ≤ (j : ℕ) then Complex.Gamma (1 - (b j : ℂ) - s) else 1) *
        (∏ i : Fin p, if n ≤ (i : ℕ) then Complex.Gamma ((a i : ℂ) + s) else 1)) := by
  funext s
  simp [meijerGKernelReal, foxHKernelGen_apply]

/-- Pointwise evaluation of `Complex.meijerGKernelReal`. -/
@[simp, grind =]
lemma meijerGKernelReal_apply (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (s : ℂ) :
    meijerGKernelReal m n p q a b s =
      ((∏ j : Fin q, if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + s) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then Complex.Gamma (1 - (a i : ℂ) - s) else 1)) /
      ((∏ j : Fin q, if m ≤ (j : ℕ) then Complex.Gamma (1 - (b j : ℂ) - s) else 1) *
        (∏ i : Fin p, if n ≤ (i : ℕ) then Complex.Gamma ((a i : ℂ) + s) else 1)) :=
  congrFun (meijerGKernelReal_def m n p q a b) s

/-- Identification of `Complex.meijerGKernelReal` with the unit-weight Fox $H$ symbol. -/
lemma meijerGKernelReal_eq_foxHKernelGen (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (s : ℂ) :
    meijerGKernelReal m n p q a b s = foxHKernelGen m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) s := rfl

/-- Sectorial convergence exponent $\Delta^* = 2(m + n) - p - q$ for Meijer's $G_{p,q}^{m,n}$
when $m \le q$ and $n \le p$ (equal in general to `foxHDeltaStar m n p q (fun _ ↦ 1) (fun _ ↦ 1)`).
-/
def meijerGDeltaStar (m n p q : ℕ) : ℝ :=
  foxHDeltaStar m n p q (fun _ ↦ 1) (fun _ ↦ 1)

private lemma sum_ite_lt_one_neg_one (k N : ℕ) (hk : k ≤ N) :
    (∑ i : Fin N, if (i : ℕ) < k then (1 : ℝ) else -1) = 2 * (k : ℝ) - (N : ℝ) := by
  have h1 : ∀ i : Fin N, (if (i : ℕ) < k then (1 : ℝ) else -1) =
      (if (i : ℕ) < k then (2 : ℝ) else 0) + (-1 : ℝ) := by
    intro i; split_ifs <;> norm_num
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k).card = k := by
    conv_rhs => rw [← Finset.card_range k]
    refine Finset.card_bij (fun (i : Fin N) _ ↦ (i : ℕ))
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
  have hsum : (∑ i : Fin N, if (i : ℕ) < k then (2 : ℝ) else 0) = 2 * (k : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
  rw [hsum, nsmul_eq_mul]; ring

/-- Sectorial convergence exponent evaluation `meijerGDeltaStar m n p q = 2*(m+n) - p - q`
when `m ≤ q` and `n ≤ p`. -/
lemma meijerGDeltaStar_eq_of_le {m n p q : ℕ} (hm : m ≤ q) (hn : n ≤ p) :
    meijerGDeltaStar m n p q = 2 * ((m : ℝ) + (n : ℝ)) - (p : ℝ) - (q : ℝ) := by
  change (∑ j : Fin q, if (j : ℕ) < m then (1 : ℝ) else -1) +
      (∑ i : Fin p, if (i : ℕ) < n then (1 : ℝ) else -1) =
    2 * ((m : ℝ) + (n : ℝ)) - (p : ℝ) - (q : ℝ)
  rw [sum_ite_lt_one_neg_one m q hm, sum_ite_lt_one_neg_one n p hn]
  ring

/-- Open vertical convergence strip predicate `InMeijerGStrip m n p q a b σ`:
`-b j < σ` for every `j < m` and `σ < 1 - a i` for every `i < n`. -/
def InMeijerGStrip (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (σ : ℝ) : Prop :=
  (∀ j : Fin q, (j : ℕ) < m → -b j < σ) ∧ (∀ i : Fin p, (i : ℕ) < n → σ < 1 - a i)

/-- Membership characterization for `Complex.InMeijerGStrip`. -/
lemma inMeijerGStrip_iff (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (σ : ℝ) :
    InMeijerGStrip m n p q a b σ ↔
      (∀ j : Fin q, (j : ℕ) < m → -b j < σ) ∧ (∀ i : Fin p, (i : ℕ) < n → σ < 1 - a i) :=
  Iff.rfl

private lemma inMeijerGStrip_iff_inFoxHStrip (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (σ : ℝ) :
    InMeijerGStrip m n p q a b σ ↔ InFoxHStrip m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) σ := by
  change ((∀ j : Fin q, (j : ℕ) < m → -b j < σ) ∧ (∀ i : Fin p, (i : ℕ) < n → σ < 1 - a i)) ↔
    ((∀ j : Fin q, (j : ℕ) < m → -b j / 1 < σ) ∧
      (∀ i : Fin p, (i : ℕ) < n → σ < (1 - a i) / 1))
  simp only [div_one]

/-- Straight-line pole separation predicate `SeparatesMeijerGPoles`: `-b j < 1 - a i` for all
`j < m` and `i < n`. -/
def SeparatesMeijerGPoles (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) : Prop :=
  ∀ (j : Fin q), (j : ℕ) < m → ∀ (i : Fin p), (i : ℕ) < n → -b j < 1 - a i

/-- Membership characterization for `Complex.SeparatesMeijerGPoles`. -/
lemma separatesMeijerGPoles_iff (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    SeparatesMeijerGPoles m n p q a b ↔
      ∀ (j : Fin q), (j : ℕ) < m → ∀ (i : Fin p), (i : ℕ) < n → -b j < 1 - a i :=
  Iff.rfl

private lemma separatesMeijerGPoles_iff_separatesFoxHPoles (m n p q : ℕ) (a : Fin p → ℝ)
    (b : Fin q → ℝ) :
    SeparatesMeijerGPoles m n p q a b ↔
      SeparatesFoxHPoles m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) := by
  change (∀ (j : Fin q), (j : ℕ) < m → ∀ (i : Fin p), (i : ℕ) < n → -b j < 1 - a i) ↔
    (∀ (j : Fin q), (j : ℕ) < m → ∀ (i : Fin p), (i : ℕ) < n → -b j / 1 < (1 - a i) / 1)
  simp only [div_one]

/-- Canonical vertical contour abscissa `meijerGAbscissa` lying strictly inside `InMeijerGStrip`
whenever `SeparatesMeijerGPoles` holds. -/
def meijerGAbscissa (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) : ℝ :=
  foxHAbscissa m n p q a (fun _ ↦ 1) b (fun _ ↦ 1)

/-- Admissibility predicate `MeijerGValid` for the sectorially convergent Mellin–Barnes integral of
$G_{p,q}^{m,n}$: index bounds `m ≤ q` and `n ≤ p`, positive sector exponent `p + q < 2 * (m + n)`,
and straight-line pole separation `SeparatesMeijerGPoles`. -/
def MeijerGValid (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) : Prop :=
  m ≤ q ∧ n ≤ p ∧ p + q < 2 * (m + n) ∧ SeparatesMeijerGPoles m n p q a b

/-- Characterization of `Complex.MeijerGValid`. -/
lemma meijerGValid_iff (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    MeijerGValid m n p q a b ↔
      m ≤ q ∧ n ≤ p ∧ p + q < 2 * (m + n) ∧ SeparatesMeijerGPoles m n p q a b :=
  Iff.rfl

private lemma meijerGValid_iff_foxHValid (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    MeijerGValid m n p q a b ↔ FoxHValid m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) := by
  constructor
  · rintro ⟨hm, hn, hΔ, hsep⟩
    refine ⟨hm, hn, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_,
      (separatesMeijerGPoles_iff_separatesFoxHPoles m n p q a b).mp hsep⟩
    change 0 < meijerGDeltaStar m n p q
    rw [meijerGDeltaStar_eq_of_le hm hn]
    have hcast : (p : ℝ) + (q : ℝ) < 2 * ((m : ℝ) + (n : ℝ)) := by exact_mod_cast hΔ
    linarith
  · rintro ⟨hm, hn, _, _, hΔ, hsep⟩
    refine ⟨hm, hn, ?_, (separatesMeijerGPoles_iff_separatesFoxHPoles m n p q a b).mpr hsep⟩
    have hΔ' : 0 < meijerGDeltaStar m n p q := hΔ
    rw [meijerGDeltaStar_eq_of_le hm hn] at hΔ'
    have hcast : (p : ℝ) + (q : ℝ) < 2 * ((m : ℝ) + (n : ℝ)) := by linarith
    exact_mod_cast hcast

/-- The canonical abscissa `meijerGAbscissa` belongs to `InMeijerGStrip` whenever
`SeparatesMeijerGPoles` holds. -/
lemma meijerGAbscissa_mem_inMeijerGStrip {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hsep : SeparatesMeijerGPoles m n p q a b) :
    InMeijerGStrip m n p q a b (meijerGAbscissa m n p q a b) :=
  (inMeijerGStrip_iff_inFoxHStrip m n p q a b _).mpr
    (foxHAbscissa_mem_inFoxHStrip
      ((separatesMeijerGPoles_iff_separatesFoxHPoles m n p q a b).mp hsep))

/-- Complex general univariate Meijer $G$-function $G_{p,q}^{m,n}(z \mid a; b)$, defined when
`MeijerGValid m n p q a b` holds as the principal-branch vertical Mellin–Barnes contour integral
`MeasureTheory.holomorphicMellinInv (meijerGAbscissa m n p q a b)`
`(meijerGKernelReal m n p q a b) z`,
and `0` outside the admissible regime. -/
def sectorialMeijerG (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℂ) : ℂ :=
  sectorialFoxH m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) z

/-- Exact reduction of `Complex.sectorialMeijerG` to `Complex.sectorialFoxH` with unit scaling
weights. -/
theorem sectorialMeijerG_eq_sectorialFoxH (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℂ) :
    sectorialMeijerG m n p q a b z = sectorialFoxH m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) z := rfl

/-- Evaluation of `Complex.sectorialMeijerG` in the admissible regime `MeijerGValid`. -/
@[simp, grind =]
theorem sectorialMeijerG_of_valid {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (h : MeijerGValid m n p q a b) (z : ℂ) :
    sectorialMeijerG m n p q a b z =
      MeasureTheory.holomorphicMellinInv (meijerGAbscissa m n p q a b)
        (meijerGKernelReal m n p q a b) z :=
  sectorialFoxH_of_valid ((meijerGValid_iff_foxHValid m n p q a b).mp h) z

/-- Outside `MeijerGValid`, `Complex.sectorialMeijerG` vanishes identically. -/
@[simp, grind =]
theorem sectorialMeijerG_of_not_valid {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (h : ¬ MeijerGValid m n p q a b) (z : ℂ) :
    sectorialMeijerG m n p q a b z = 0 :=
  sectorialFoxH_of_not_valid (mt (meijerGValid_iff_foxHValid m n p q a b).mpr h) z

end Complex

namespace Real

/-- Real general univariate Meijer $G$-function $G_{p,q}^{m,n}(x \mid a; b)$, defined when
`Complex.MeijerGValid m n p q a b` and `0 < x` as the real part of the Mellin–Barnes vertical line
integral `mellinInv (Complex.meijerGAbscissa ...) (Complex.meijerGKernelReal ...) x`, and `0`
otherwise. -/
def sectorialMeijerG (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) : ℝ :=
  sectorialFoxH m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) x

/-- Exact reduction of `Real.sectorialMeijerG` to `Real.sectorialFoxH` with unit scaling weights. -/
theorem sectorialMeijerG_eq_sectorialFoxH (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) :
    sectorialMeijerG m n p q a b x = sectorialFoxH m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) x := rfl

/-- Evaluation of `Real.sectorialMeijerG` for admissible parameters and `0 < x`. -/
@[simp, grind =]
theorem sectorialMeijerG_of_valid {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {x : ℝ}
    (h : Complex.MeijerGValid m n p q a b) (hx : 0 < x) :
    sectorialMeijerG m n p q a b x =
      (mellinInv (Complex.meijerGAbscissa m n p q a b)
        (Complex.meijerGKernelReal m n p q a b) x).re :=
  sectorialFoxH_of_valid ((Complex.meijerGValid_iff_foxHValid m n p q a b).mp h) hx

/-- Support vanishing of `Real.sectorialMeijerG` on `(-∞, 0]`. -/
@[simp, grind =]
theorem sectorialMeijerG_of_nonpos (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    {x : ℝ} (hx : x ≤ 0) :
    sectorialMeijerG m n p q a b x = 0 :=
  sectorialFoxH_of_nonpos m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) hx

/-- Outside `Complex.MeijerGValid`, `Real.sectorialMeijerG` vanishes identically. -/
@[simp, grind =]
theorem sectorialMeijerG_of_not_valid {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (h : ¬ Complex.MeijerGValid m n p q a b) (x : ℝ) :
    sectorialMeijerG m n p q a b x = 0 :=
  sectorialFoxH_of_not_valid (mt (Complex.meijerGValid_iff_foxHValid m n p q a b).mpr h) x

end Real

namespace Complex

/-! ### 2. Schwarz Reflection, Analyticity, Abscissa Invariance, and Forward Mellin -/

/-- Schwarz reflection symmetry $\mathcal{K}_{p,q}^{m,n}(\overline{s}) =
\overline{\mathcal{K}_{p,q}^{m,n}(s)}$ for real parameters. -/
theorem meijerGKernelReal_conj (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (s : ℂ) :
    meijerGKernelReal m n p q a b (starRingEnd ℂ s) =
      starRingEnd ℂ (meijerGKernelReal m n p q a b s) :=
  foxHKernelGen_conj m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) s

/-- Coercion compatibility `(Real.sectorialMeijerG ... x : ℂ) = Complex.sectorialMeijerG ... x` on
`(0, ∞)` when
`MeijerGValid` holds. -/
theorem ofReal_sectorialMeijerG {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (h : MeijerGValid m n p q a b) {x : ℝ} (hx : 0 < x) :
    (Real.sectorialMeijerG m n p q a b x : ℂ) = sectorialMeijerG m n p q a b (x : ℂ) :=
  ofReal_sectorialFoxH ((meijerGValid_iff_foxHValid m n p q a b).mp h) hx

/-- Complex differentiability of `Complex.meijerGKernelReal` on `{s : ℂ | InMeijerGStrip ... s.re}`.
-/
theorem differentiableOn_meijerGKernelReal (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    DifferentiableOn ℂ (meijerGKernelReal m n p q a b)
      {s : ℂ | InMeijerGStrip m n p q a b s.re} := by
  have heq : {s : ℂ | InMeijerGStrip m n p q a b s.re} =
      {s : ℂ | InFoxHStrip m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) s.re} := by
    ext s; exact inMeijerGStrip_iff_inFoxHStrip m n p q a b s.re
  rw [heq]
  exact differentiableOn_foxHKernelGen (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)

/-- Complex analyticity of `Complex.meijerGKernelReal` on `{s : ℂ | InMeijerGStrip ... s.re}`. -/
theorem analyticOnNhd_meijerGKernelReal (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    AnalyticOnNhd ℂ (meijerGKernelReal m n p q a b)
      {s : ℂ | InMeijerGStrip m n p q a b s.re} := by
  have heq : {s : ℂ | InMeijerGStrip m n p q a b s.re} =
      {s : ℂ | InFoxHStrip m n p q a (fun _ ↦ 1) b (fun _ ↦ 1) s.re} := by
    ext s; exact inMeijerGStrip_iff_inFoxHStrip m n p q a b s.re
  rw [heq]
  exact analyticOnNhd_foxHKernelGen (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)

/-- Vertical integrability of `Complex.meijerGKernelReal` along every abscissa `c` inside
`InMeijerGStrip` when `MeijerGValid` holds. -/
theorem verticalIntegrable_meijerGKernelReal {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : MeijerGValid m n p q a b) {c : ℝ} (hc : InMeijerGStrip m n p q a b c) :
    Complex.VerticalIntegrable (meijerGKernelReal m n p q a b) c :=
  verticalIntegrable_foxHKernelGen ((meijerGValid_iff_foxHValid m n p q a b).mp hvalid)
    ((inMeijerGStrip_iff_inFoxHStrip m n p q a b c).mp hc)

/-- Sectorial complex analyticity of `Complex.sectorialMeijerG` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}` for every `θ₀ < π * meijerGDeltaStar / 2`. -/
theorem analyticOnNhd_sectorialMeijerG_sector {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : MeijerGValid m n p q a b) {θ₀ : ℝ}
    (hθ : θ₀ < Real.pi * meijerGDeltaStar m n p q / 2) :
    AnalyticOnNhd ℂ (sectorialMeijerG m n p q a b)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} :=
  analyticOnNhd_sectorialFoxH_sector ((meijerGValid_iff_foxHValid m n p q a b).mp hvalid) hθ

/-- Maximal principal-branch sectorial analyticity of `Complex.sectorialMeijerG` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < π * meijerGDeltaStar / 2}`. -/
theorem analyticOnNhd_sectorialMeijerG_slitPlane {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : MeijerGValid m n p q a b) :
    AnalyticOnNhd ℂ (sectorialMeijerG m n p q a b)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * meijerGDeltaStar m n p q / 2} :=
  analyticOnNhd_sectorialFoxH_slitPlane ((meijerGValid_iff_foxHValid m n p q a b).mp hvalid)

/-- Sectorial complex analyticity of `Complex.sectorialMeijerG` on the punctured sector
`{z : ℂ | z ≠ 0 ∧ |z.arg| < min (π * meijerGDeltaStar / 2) π}`. -/
theorem analyticOnNhd_sectorialMeijerG {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : MeijerGValid m n p q a b) :
    AnalyticOnNhd ℂ (sectorialMeijerG m n p q a b)
      {z : ℂ | z ≠ 0 ∧ |z.arg| < min (Real.pi * meijerGDeltaStar m n p q / 2) Real.pi} :=
  analyticOnNhd_sectorialFoxH ((meijerGValid_iff_foxHValid m n p q a b).mp hvalid)

end Complex

namespace Real

/-- Abscissa invariance of `Real.sectorialMeijerG`: for admissible parameters, every abscissa `c`
inside
`InMeijerGStrip`, and `x > 0`,
`(Real.sectorialMeijerG ... x : ℂ) = mellinInv c (Complex.meijerGKernelReal ...) x`. -/
theorem sectorialMeijerG_eq_mellinInv {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) {c x : ℝ}
    (hc : Complex.InMeijerGStrip m n p q a b c) (hx : 0 < x) :
    (sectorialMeijerG m n p q a b x : ℂ) = mellinInv c (Complex.meijerGKernelReal m n p q a b) x :=
  sectorialFoxH_eq_mellinInv ((Complex.meijerGValid_iff_foxHValid m n p q a b).mp hvalid)
    ((Complex.inMeijerGStrip_iff_inFoxHStrip m n p q a b c).mp hc) hx

/-- Power-law upper bound for `Real.sectorialMeijerG` across `(0, ∞)` at any abscissa `c` inside
`InMeijerGStrip`. -/
theorem norm_sectorialMeijerG_le_rpow {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) {c : ℝ}
    (hc : Complex.InMeijerGStrip m n p q a b c) :
    ∃ M > 0, ∀ x : ℝ, 0 < x → |sectorialMeijerG m n p q a b x| ≤ M * x ^ (-c) :=
  norm_sectorialFoxH_le_rpow ((Complex.meijerGValid_iff_foxHValid m n p q a b).mp hvalid)
    ((Complex.inMeijerGStrip_iff_inFoxHStrip m n p q a b c).mp hc)

/-- Real analyticity of `Real.sectorialMeijerG` on `(0, ∞)` whenever `MeijerGValid` holds. -/
theorem analyticOnNhd_sectorialMeijerG {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) :
    AnalyticOnNhd ℝ (sectorialMeijerG m n p q a b) (Ioi 0) :=
  analyticOnNhd_sectorialFoxH ((Complex.meijerGValid_iff_foxHValid m n p q a b).mp hvalid)

/-- Continuity of `Real.sectorialMeijerG` on `(0, ∞)` whenever `MeijerGValid` holds. -/
theorem continuousOn_sectorialMeijerG {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) :
    ContinuousOn (sectorialMeijerG m n p q a b) (Ioi 0) :=
  continuousOn_sectorialFoxH ((Complex.meijerGValid_iff_foxHValid m n p q a b).mp hvalid)

/-- Borel measurability of `Real.sectorialMeijerG` on `ℝ`. -/
@[fun_prop]
theorem measurable_sectorialMeijerG (m n p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Measurable (sectorialMeijerG m n p q a b) :=
  measurable_sectorialFoxH m n p q a (fun _ ↦ 1) b (fun _ ↦ 1)

/-- Forward Mellin transform of `Real.sectorialMeijerG` on `InMeijerGStrip m n p q a b z.re`: when
`MeijerGValid` holds,
`HasMellin (fun x ↦ (Real.sectorialMeijerG ... x : ℂ)) z (Complex.meijerGKernelReal ... z)`. -/
theorem hasMellin_sectorialMeijerG {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) {z : ℂ}
    (hz : Complex.InMeijerGStrip m n p q a b z.re) :
    HasMellin (fun x : ℝ ↦ (sectorialMeijerG m n p q a b x : ℂ)) z
      (Complex.meijerGKernelReal m n p q a b z) :=
  hasMellin_sectorialFoxH ((Complex.meijerGValid_iff_foxHValid m n p q a b).mp hvalid)
    ((Complex.inMeijerGStrip_iff_inFoxHStrip m n p q a b z.re).mp hz)

/-- Mellin transform identity $\mathcal{M}[G_{p,q}^{m,n}](z) = \mathcal{K}_{p,q}^{m,n}(z)$ on
the open convergence strip `InMeijerGStrip m n p q a b z.re`. -/
theorem mellin_sectorialMeijerG {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) {z : ℂ}
    (hz : Complex.InMeijerGStrip m n p q a b z.re) :
    mellin (fun x : ℝ ↦ (sectorialMeijerG m n p q a b x : ℂ)) z =
      Complex.meijerGKernelReal m n p q a b z :=
  mellin_sectorialFoxH ((Complex.meijerGValid_iff_foxHValid m n p q a b).mp hvalid)
    ((Complex.inMeijerGStrip_iff_inFoxHStrip m n p q a b z.re).mp hz)

end Real

/-! ### 3. Mellin-Strip Analyticity and Uniqueness Principle on `(0, ∞)` -/

namespace MeasureTheory

private lemma aestronglyMeasurable_of_mellinConvergent_strip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {s : ℂ} (hf : MellinConvergent f s) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (1 - s)) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  refine (hpow.aestronglyMeasurable measurableSet_Ioi |>.smul hf.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (t : ℂ) ^ (1 - s) • ((t : ℂ) ^ (s - 1) • f t) = f t
  rw [smul_smul, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)),
    sub_add_sub_cancel', sub_self, Complex.cpow_zero, one_smul]

private lemma integrableOn_rpow_mul_norm_of_mellinConvergent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {σ : ℝ} (hf : MellinConvergent f (σ : ℂ)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * ‖f t‖) (Ioi 0) := by
  have hfm := aestronglyMeasurable_of_mellinConvergent_strip hf
  simpa [Complex.ofReal_re] using (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hfm).1 hf

private lemma abs_log_le_inv_mul_rpow_of_one_le {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) :
    |Real.log t| ≤ ε⁻¹ * t ^ ε := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [abs_of_nonneg (Real.log_nonneg ht)]
  have h1 : ε * Real.log t ≤ t ^ ε - 1 := by
    simpa [Real.log_rpow ht_pos] using Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ε)
  have h2 : ε * Real.log t ≤ t ^ ε := by linarith
  calc Real.log t = ε⁻¹ * (ε * Real.log t) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * t ^ ε := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hε).le

private lemma abs_log_le_inv_mul_rpow_neg_of_lt_one {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 < t)
    (ht1 : t < 1) :
    |Real.log t| ≤ ε⁻¹ * t ^ (-ε) := by
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1.le), ← Real.log_inv]
  have h1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1.le
  have hbd := abs_log_le_inv_mul_rpow_of_one_le hε h1
  rw [abs_of_nonneg (Real.log_nonneg h1), Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at hbd
  exact hbd

/-- **Complex analyticity of the Mellin transform from endpoint convergence**: if `f : ℝ → E` into
a complete complex normed space is Mellin convergent at real abscissae `a` and `b`, then `mellin f`
is complex-analytic on the open vertical strip `{s : ℂ | a < s.re ∧ s.re < b}`. -/
theorem analyticOnNhd_mellin_of_mellinConvergent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {a b : ℝ} {f : ℝ → E}
    (ha : MellinConvergent f (a : ℂ)) (hb : MellinConvergent f (b : ℂ)) :
    AnalyticOnNhd ℂ (mellin f) {s : ℂ | a < s.re ∧ s.re < b} := by
  have hopen : IsOpen {s : ℂ | a < s.re ∧ s.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  rintro s₀ ⟨hs₀_lo, hs₀_hi⟩
  let ε : ℝ := min (s₀.re - a) (b - s₀.re) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [lt_min (sub_pos.mpr hs₀_lo) (sub_pos.mpr hs₀_hi)]
  let F : ℂ → ℝ → E := fun s t ↦ (t : ℂ) ^ (s - 1) • f t
  let F' : ℂ → ℝ → E := fun s t ↦ (t : ℂ) ^ (s - 1) • (Real.log t • f t)
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_mellinConvergent_strip ha
  have hF_meas : ∀ s ∈ Metric.ball s₀ ε,
      AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    intro s _
    have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    exact (hpow.aestronglyMeasurable measurableSet_Ioi).smul hfm
  have hF_int0 : Integrable (F s₀) (volume.restrict (Ioi 0)) :=
    (ha.mono_strip hb (by simpa using hs₀_lo.le) (by simpa using hs₀_hi.le))
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 0)) := by
    have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s₀ - 1)) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    have hlog : AEStronglyMeasurable (fun t : ℝ ↦ Real.log t • f t)
        (volume.restrict (Ioi 0)) :=
      ((Real.continuousOn_log.mono
        (subset_compl_singleton_iff.mpr self_notMem_Ioi)).aestronglyMeasurable
          measurableSet_Ioi).smul hfm
    exact (hpow.aestronglyMeasurable measurableSet_Ioi).smul hlog
  let bound : ℝ → ℝ := fun t ↦ ε⁻¹ * (t ^ (a - 1) * ‖f t‖ + t ^ (b - 1) * ‖f t‖)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    ((integrableOn_rpow_mul_norm_of_mellinConvergent ha).add
      (integrableOn_rpow_mul_norm_of_mellinConvergent hb)).const_mul ε⁻¹
  have hF'_le : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ ε, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
    have hs_dist : |s.re - s₀.re| < ε := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      rw [Complex.sub_re] at h1
      rw [Metric.mem_ball, dist_eq_norm] at hs
      exact h1.trans_lt hs
    have hlo : a + ε ≤ s.re := by
      have hle : ε ≤ (s₀.re - a) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      linarith [(abs_lt.mp hs_dist).1]
    have hhi : s.re + ε ≤ b := by
      have hle : ε ≤ (b - s₀.re) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith [(abs_lt.mp hs_dist).2]
    dsimp only [F', bound]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.sub_re, Complex.one_re]
    rcases le_or_gt 1 t with ht1 | ht1
    · calc t ^ (s.re - 1) * (|Real.log t| * ‖f t‖)
          ≤ t ^ (s.re - 1) * ((ε⁻¹ * t ^ ε) * ‖f t‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (abs_log_le_inv_mul_rpow_of_one_le hε ht1) (norm_nonneg _))
              (Real.rpow_nonneg ht.le _)
        _ = ε⁻¹ * ((t ^ (s.re - 1) * t ^ ε) * ‖f t‖) := by ring
        _ = ε⁻¹ * (t ^ (s.re + ε - 1) * ‖f t‖) := by
            rw [← Real.rpow_add ht]; congr 3; ring
        _ ≤ ε⁻¹ * (t ^ (b - 1) * ‖f t‖) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (norm_nonneg _))
              (inv_pos.mpr hε).le
        _ ≤ ε⁻¹ * (t ^ (a - 1) * ‖f t‖ + t ^ (b - 1) * ‖f t‖) := by
            refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (inv_pos.mpr hε).le
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
    · calc t ^ (s.re - 1) * (|Real.log t| * ‖f t‖)
          ≤ t ^ (s.re - 1) * ((ε⁻¹ * t ^ (-ε)) * ‖f t‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (abs_log_le_inv_mul_rpow_neg_of_lt_one hε ht ht1) (norm_nonneg _))
              (Real.rpow_nonneg ht.le _)
        _ = ε⁻¹ * ((t ^ (s.re - 1) * t ^ (-ε)) * ‖f t‖) := by ring
        _ = ε⁻¹ * (t ^ (s.re - ε - 1) * ‖f t‖) := by
            rw [← Real.rpow_add ht]; congr 3; ring
        _ ≤ ε⁻¹ * (t ^ (a - 1) * ‖f t‖) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)) (norm_nonneg _))
              (inv_pos.mpr hε).le
        _ ≤ ε⁻¹ * (t ^ (a - 1) * ‖f t‖ + t ^ (b - 1) * ‖f t‖) := by
            refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (inv_pos.mpr hε).le
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (fun z ↦ F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s _
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpow := (((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl ht0)).smul_const (f t)
    have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht.le).symm
    refine hpow.congr_deriv ?_
    dsimp only [F']
    rw [id_eq, hlog, mul_one, mul_comm ((t : ℂ) ^ (s - 1)), ← smul_smul, Complex.coe_smul,
      smul_comm]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    (eventually_of_mem (Metric.ball_mem_nhds s₀ hε) hF_meas) hF_int0 hF'_meas hF'_le hbound_int
    hderiv).2
  exact hd.differentiableAt.differentiableWithinAt

end MeasureTheory

namespace Real

private lemma ofReal_rpow_mul_eq_mellin_integrand (f : ℝ → ℝ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ((x ^ (s - 1) * f x : ℝ) : ℂ) = (x : ℂ) ^ ((s : ℂ) - 1) • (f x : ℂ) := by
  have hp : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
    rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hx.le]
  rw [smul_eq_mul, hp, ← Complex.ofReal_mul]

/-- Helper lemma lifting real weighted-$L^1$ integrability on `(0, ∞)` to `MellinConvergent`. -/
theorem mellinConvergent_ofReal_of_integrableOn {f : ℝ → ℝ} {s : ℝ}
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * f x) (Ioi 0)) :
    MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) (s : ℂ) := by
  have hC : IntegrableOn (fun x : ℝ ↦ ((x ^ (s - 1) * f x : ℝ) : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.integrable_comp hint
  refine hC.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  exact ofReal_rpow_mul_eq_mellin_integrand f s hx

/-- **Analytic Mellin-moment uniqueness principle for `Real.sectorialMeijerG`**: if `f : ℝ → ℝ` is
continuous on `(0, ∞)` and Mellin convergent at two abscissae `σ₁, σ₂` inside
`InMeijerGStrip m n p q a b`, and its real Mellin transform agrees with
`(Complex.meijerGKernelReal m n p q a b s).re` on some nonempty open interval `(c, d) ⊆ [σ₁, σ₂]`,
then `f` coincides pointwise with `Real.sectorialMeijerG m n p q a b` on `(0, ∞)`. -/
theorem sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hvalid : Complex.MeijerGValid m n p q a b) {f : ℝ → ℝ} (hfc : ContinuousOn f (Ioi 0))
    {σ₁ σ₂ c d : ℝ} (hσ₁ : Complex.InMeijerGStrip m n p q a b σ₁)
    (hσ₂ : Complex.InMeijerGStrip m n p q a b σ₂)
    (ha_conv : MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) (σ₁ : ℂ))
    (hb_conv : MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) (σ₂ : ℂ))
    (hcd : c < d) (hc : σ₁ ≤ c) (hd : d ≤ σ₂)
    (hmellin : ∀ s : ℝ, s ∈ Ioo c d →
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * f x = (Complex.meijerGKernelReal m n p q a b (s : ℂ)).re) :
    EqOn f (sectorialMeijerG m n p q a b) (Ioi 0) := by
  let U : Set ℂ := {z : ℂ | σ₁ < z.re ∧ z.re < σ₂}
  let σ₀ : ℝ := (c + d) / 2
  have hσ₀_Ioo : σ₀ ∈ Ioo c d := ⟨by dsimp [σ₀]; linarith, by dsimp [σ₀]; linarith⟩
  have hσ₀_U : (σ₀ : ℂ) ∈ U := ⟨hc.trans_lt hσ₀_Ioo.1, hσ₀_Ioo.2.trans_le hd⟩
  have hU_conv : Convex ℝ U := by
    have h1 : U = Complex.reCLM ⁻¹' Ioo σ₁ σ₂ := by ext z; rfl
    rw [h1]; exact (convex_Ioo σ₁ σ₂).linear_preimage Complex.reCLM.toLinearMap
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hU_strip : U ⊆ {z : ℂ | Complex.InMeijerGStrip m n p q a b z.re} := by
    intro z hz
    exact (Complex.inMeijerGStrip_iff_inFoxHStrip m n p q a b z.re).mpr
      (Complex.inFoxHStrip_of_mem_Icc
        ((Complex.inMeijerGStrip_iff_inFoxHStrip m n p q a b σ₁).mp hσ₁)
        ((Complex.inMeijerGStrip_iff_inFoxHStrip m n p q a b σ₂).mp hσ₂)
        ⟨hz.1.le, hz.2.le⟩)
  have hF₁ : AnalyticOnNhd ℂ (mellin (fun x : ℝ ↦ (f x : ℂ))) U :=
    MeasureTheory.analyticOnNhd_mellin_of_mellinConvergent ha_conv hb_conv
  have hF₂ : AnalyticOnNhd ℂ (Complex.meijerGKernelReal m n p q a b) U :=
    (Complex.analyticOnNhd_meijerGKernelReal m n p q a b).mono hU_strip
  have hreal_eq : ∀ s : ℝ, s ∈ Ioo c d →
      mellin (fun x : ℝ ↦ (f x : ℂ)) (s : ℂ) = Complex.meijerGKernelReal m n p q a b (s : ℂ) := by
    intro s hs
    have hint_eq : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s : ℂ) - 1) • (f x : ℂ)) =
        ((∫ x in Ioi (0 : ℝ), x ^ (s - 1) * f x : ℝ) : ℂ) := by
      have hcon : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s : ℂ) - 1) • (f x : ℂ)) =
          ∫ x in Ioi (0 : ℝ), ((x ^ (s - 1) * f x : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
          (ofReal_rpow_mul_eq_mellin_integrand f s hx).symm
      rw [hcon]
      exact integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x ^ (s - 1) * f x)
        (μ := volume.restrict (Ioi 0))
    have hconj : starRingEnd ℂ (Complex.meijerGKernelReal m n p q a b (s : ℂ)) =
        Complex.meijerGKernelReal m n p q a b (s : ℂ) := by
      rw [← Complex.meijerGKernelReal_conj]; simp
    have hre : ((Complex.meijerGKernelReal m n p q a b (s : ℂ)).re : ℂ) =
        Complex.meijerGKernelReal m n p q a b (s : ℂ) :=
      Complex.ext (by simp) (by simpa using (Complex.conj_eq_iff_im.mp hconj).symm)
    rw [mellin, hint_eq, hmellin s hs, hre]
  have hclosure : (σ₀ : ℂ) ∈ closure
      ({z : ℂ | mellin (fun x : ℝ ↦ (f x : ℂ)) z = Complex.meijerGKernelReal m n p q a b z} \
        {(σ₀ : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    let δ : ℝ := min (r / 2) ((d - c) / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (by linarith)
    refine ⟨((σ₀ + δ : ℝ) : ℂ), ⟨hreal_eq (σ₀ + δ) ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp [σ₀]; linarith
    · have hle : δ ≤ (d - c) / 4 := min_le_right _ _
      dsimp [σ₀]; linarith
    · rw [Set.mem_singleton_iff, Complex.ofReal_inj]
      linarith
    · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hU_eq : EqOn (mellin (fun x : ℝ ↦ (f x : ℂ))) (Complex.meijerGKernelReal m n p q a b) U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure hF₁ hF₂ hU_pre hσ₀_U hclosure
  have hσ₀_conv₁ : MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) σ₀ :=
    ha_conv.mono_strip hb_conv (by simpa using (hc.trans_lt hσ₀_Ioo.1).le)
      (by simpa using (hσ₀_Ioo.2.trans_le hd).le)
  have hσ₀_strip : Complex.InMeijerGStrip m n p q a b σ₀ := hU_strip hσ₀_U
  have hσ₀_conv₂ : MellinConvergent (fun x : ℝ ↦ (sectorialMeijerG m n p q a b x : ℂ)) σ₀ := by
    simpa using hasMellin_sectorialMeijerG hvalid (z := (σ₀ : ℂ)) (by simpa using hσ₀_strip) |>.1
  have hvert : ∀ y : ℝ, mellin (fun x : ℝ ↦ (f x : ℂ)) (σ₀ + y * Complex.I) =
      mellin (fun x : ℝ ↦ (sectorialMeijerG m n p q a b x : ℂ)) (σ₀ + y * Complex.I) := by
    intro y
    have hyU : (σ₀ : ℂ) + (y : ℂ) * Complex.I ∈ U := by
      dsimp [U]; simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact ⟨hc.trans_lt hσ₀_Ioo.1, hσ₀_Ioo.2.trans_le hd⟩
    rw [hU_eq hyU, mellin_sectorialMeijerG hvalid (hU_strip hyU)]
  have heqC : EqOn (fun x : ℝ ↦ (f x : ℂ)) (fun x : ℝ ↦ (sectorialMeijerG m n p q a b x : ℂ)) (Ioi
    0) :=
    MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hσ₀_conv₁ hσ₀_conv₂
      (Complex.continuous_ofReal.comp_continuousOn hfc)
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_sectorialMeijerG hvalid)) hvert
  intro x hx
  exact Complex.ofReal_inj.mp (heqC hx)

end Real

end
