module

public import PaperLib.NumberTheory.LSeries.Beurling.Defs
public import PaperLib.NumberTheory.LSeries.Beurling.Primes
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Beurling Zeta Function, Euler Product, and Möbius Expansion

This module develops the Beurling zeta function $\zeta_P(s)$, its convergence abscissa,
its Euler product, the reciprocal Beurling Möbius Dirichlet series, finite-prime deletion
identities, log-ratio prime-sequence comparisons, and the classical Riemann zeta realization.

## Main declarations

- `PaperLib.Beurling.zetaFreqSeq`, `PaperLib.Beurling.isAdmissibleFreqSeq_zetaFreqSeq`: logarithmic
  frequency
  sequence $\lambda_n = \log \nu_n$ attached to a nonempty Beurling prime set $P$.
- `PaperLib.Beurling.zeta`, `PaperLib.Beurling.zeta_eq_genDirichletSum`,
  `PaperLib.Beurling.zeta_empty`,
  `PaperLib.Beurling.zeta_eq_tsum`, `PaperLib.Beurling.differentiableOn_zeta`: the Beurling zeta
  function
  $\zeta_P(s)$ defined directly on `P : Set ℝ`.
- `PaperLib.Beurling.zetaAbscissa`, `PaperLib.Beurling.zetaAbscissa_eq_genAbscissaConv`,
  `PaperLib.Beurling.zetaAbscissa_eq_genAbscissaAbs`,
  `PaperLib.Beurling.zetaAbscissa_eq_genAbscissaUniform`,
  `PaperLib.Beurling.zetaAbscissa_nonneg`, `PaperLib.Beurling.zetaAbscissa_empty`,
  `PaperLib.Beurling.zetaAbscissa_mono`:
  the convergence abscissa $\sigma_c(\zeta_P) = \sigma_u(\zeta_P) = \sigma_a(\zeta_P)$.
- `PaperLib.Beurling.moebius`, `PaperLib.Beurling.moebius_eq_of_isPrimeSet`,
  `PaperLib.Beurling.moebius_one`,
  `PaperLib.Beurling.moebius_prime`, `PaperLib.Beurling.norm_moebius_le_one`: the Beurling Möbius
  function
  $\mu_P : \mathbb{N}_P \to \mathbb{C}$.
- `PaperLib.Beurling.zetaAbscissa_le_of_hasPolyGap`,
  `PaperLib.Beurling.zetaAbscissa_lt_top_of_hasPolyGap`:
  finiteness and bound $\sigma_c(\zeta_P) \le \max(C, 0) + 1$ under polynomial gap lower bounds.
- `PaperLib.Beurling.summable_prime_cpow_neg`, `PaperLib.Beurling.one_sub_prime_cpow_neg_ne_zero`,
  `PaperLib.Beurling.hasProd_eulerProduct`, `PaperLib.Beurling.multipliable_eulerProduct`,
  `PaperLib.Beurling.zeta_eq_tprod`,
  `PaperLib.Beurling.hasProd_eulerProduct_range`, `PaperLib.Beurling.zeta_range_eq_tprod`,
  `PaperLib.Beurling.zeta_ne_zero`,
  `PaperLib.Beurling.summable_norm_moebius_mul_cpow_neg`,
  `PaperLib.Beurling.hasSum_moebius_mul_cpow_neg`,
  `PaperLib.Beurling.tsum_moebius_mul_cpow_neg`,
  `PaperLib.Beurling.genDirichletAbsConverges_moebius`,
  `PaperLib.Beurling.genDirichletSum_moebius`: Euler product, nonvanishing, and reciprocal Möbius
  series.
- `PaperLib.Beurling.zeta_sdiff_finset`, `PaperLib.Beurling.zeta_sdiff_singleton`: finite-prime
  deletion identities
  $\zeta_{P \setminus S}(s) = \zeta_P(s) \prod_{p \in S} (1 - p^{-s})$.
- `PaperLib.Beurling.summable_integers_rpow_of_log_le`,
  `PaperLib.Beurling.tsum_integers_rpow_le_of_log_le`,
  `PaperLib.Beurling.re_zeta_le_of_log_le`, `PaperLib.Beurling.zetaAbscissa_le_mul_of_log_le`:
  comparison of Beurling zeta values and abscissae under $\log q_n \le C \log q'_n$.
- `PaperLib.Beurling.zeta_ordinaryPrimeSet_eq_riemannZeta`,
  `PaperLib.Beurling.zetaAbscissa_ordinaryPrimeSet`,
  `PaperLib.Beurling.zetaAbscissa_singleton`: classical Riemann zeta realization and single-prime
  witness.

## References

* Frederik Broucke, Athanasios Kouroupis, Karl-Mikael Perfekt, *A note on Bohr's theorem for
  Beurling integer systems*, arXiv:2301.11782 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset Set
open scoped Topology

namespace PaperLib.Beurling

/-! ### 1. Logarithmic Frequencies, Beurling Zeta Function, Abscissa, and Möbius Function -/

private lemma ofReal_pos_cpow_eq_cexp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

private lemma ofReal_mul_cpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  rw [ofReal_pos_cpow_eq_cexp (mul_pos hx hy), ofReal_pos_cpow_eq_cexp hx,
    ofReal_pos_cpow_eq_cexp hy, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, add_mul,
    Complex.exp_add]

private lemma ofReal_pow_cpow_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) (z : ℂ) :
    ((x ^ k : ℝ) : ℂ) ^ z = ((x : ℂ) ^ z) ^ k := by
  rw [ofReal_pos_cpow_eq_cexp (pow_pos hx k), ofReal_pos_cpow_eq_cexp hx, Real.log_pow,
    ← exp_natCast_mul]
  congr 1; push_cast; ring

private lemma ofReal_finset_prod_cpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (z : ℂ) :
    ((∏ i ∈ s, f i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (f i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a t)
    have ht_pos : ∀ i ∈ t, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ofReal_mul_cpow_of_pos ha_pos (Finset.prod_pos ht_pos) z, ih ht_pos]

private lemma unique_integers_empty_eq_one (ν : integers (∅ : Set ℝ)) : ν = 1 := by
  ext; exact Submonoid.mem_bot.mp (integers_empty ▸ ν.property)

private lemma factorizationMulEquiv_ofAdd {P : Set ℝ} (hP : IsPrimeSet P) (e : P →₀ ℕ) :
    factorizationMulEquiv hP (Multiplicative.ofAdd e) = factorizationMap P e := by
  ext; rw [coe_factorizationMulEquiv_apply, coe_factorizationMap]; rfl

private lemma toAdd_factorizationMulEquiv_symm_factorizationMap {P : Set ℝ}
    (hP : IsPrimeSet P) (e : P →₀ ℕ) :
    Multiplicative.toAdd ((factorizationMulEquiv hP).symm (factorizationMap P e)) = e := by
  rw [← factorizationMulEquiv_ofAdd hP e, MulEquiv.symm_apply_apply]; rfl

/-- The logarithmic Beurling integer frequency sequence $\lambda_n = \log \nu_n$ attached to a
nonempty Beurling prime set $P$. -/
noncomputable def zetaFreqSeq {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) : ℝ :=
  Real.log (integerSeq hP hne n)

/-- Definitional unfolding of `PaperLib.Beurling.zetaFreqSeq`. -/
theorem zetaFreqSeq_def {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) :
    zetaFreqSeq hP hne n = Real.log (integerSeq hP hne n) := by rfl

@[simp, grind =]
theorem zetaFreqSeq_zero {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    zetaFreqSeq hP hne 0 = 0 := by
  rw [zetaFreqSeq_def, integerSeq_zero, Real.log_one]

/-- The logarithmic Beurling integer frequencies $\lambda_n = \log \nu_n$ form an admissible
frequency sequence (`PaperLib.Beurling.IsAdmissibleFreqSeq`). -/
theorem isAdmissibleFreqSeq_zetaFreqSeq {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    IsAdmissibleFreqSeq (zetaFreqSeq hP hne) where
  nonneg n := Real.log_nonneg (one_le_integerSeq hP hne n)
  strictMono m _ hmn :=
    Real.log_lt_log (integerSeq_pos hP hne m) (integerSeq_strictMono hP hne hmn)
  tendsto_atTop := Real.tendsto_log_atTop.comp (tendsto_integerSeq_atTop hP hne)

private lemma genDirichletTerm_zetaFreqSeq {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    genDirichletTerm (zetaFreqSeq hP hne) a s n =
      a n * ((integerSeq hP hne n : ℂ) ^ (-s)) := by
  rw [genDirichletTerm_def, zetaFreqSeq_def,
    ofReal_pos_cpow_eq_cexp (integerSeq_pos hP hne n) (-s)]
  congr 2; ring

private lemma exp_neg_zetaFreqSeq_mul {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (σ : ℝ) (n : ℕ) :
    Real.exp (-zetaFreqSeq hP hne n * σ) = (integerSeq hP hne n) ^ (-σ) := by
  rw [zetaFreqSeq_def, Real.rpow_def_of_pos (integerSeq_pos hP hne n)]; congr 1; ring

/-- The Beurling zeta function $\zeta_P(s)$ of $P \subseteq \mathbb{R}$: for a nonempty Beurling
prime set $P$, the ordered generalized Dirichlet sum $\sum_{n=0}^\infty \nu_n^{-s}$ over
`PaperLib.Beurling.zetaFreqSeq`, and otherwise $\sum_{\nu \in \mathbb{N}_P} \nu^{-s}$. -/
noncomputable def zeta (P : Set ℝ) (s : ℂ) : ℂ :=
  have := Classical.propDecidable (IsPrimeSet P ∧ P.Nonempty)
  if h : IsPrimeSet P ∧ P.Nonempty then genDirichletSum (zetaFreqSeq h.1 h.2) 1 s
  else ∑' ν : integers P, ((ν : ℝ) : ℂ) ^ (-s)

/-- Definitional unfolding of `PaperLib.Beurling.zeta`. -/
theorem zeta_def (P : Set ℝ) (s : ℂ) :
    zeta P s =
      have := Classical.propDecidable (IsPrimeSet P ∧ P.Nonempty)
      if h : IsPrimeSet P ∧ P.Nonempty then genDirichletSum (zetaFreqSeq h.1 h.2) 1 s
      else ∑' ν : integers P, ((ν : ℝ) : ℂ) ^ (-s) := by rfl

/-- For any nonempty Beurling prime set $P$ and every $s \in \mathbb{C}$, `PaperLib.Beurling.zeta P
s`
coincides with the ordered generalized Dirichlet sum over `PaperLib.Beurling.zetaFreqSeq`. -/
theorem zeta_eq_genDirichletSum {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (s : ℂ) :
    zeta P s = genDirichletSum (zetaFreqSeq hP hne) 1 s := by
  rw [zeta_def, dite_eq_left (⟨hP, hne⟩ : IsPrimeSet P ∧ P.Nonempty)]

@[simp, grind =]
theorem zeta_empty (s : ℂ) : zeta ∅ s = 1 := by
  have hnot : ¬ (IsPrimeSet (∅ : Set ℝ) ∧ (∅ : Set ℝ).Nonempty) :=
    fun ⟨_, hne⟩ ↦ Set.not_nonempty_empty hne
  rw [zeta_def, dite_eq_right hnot, tsum_eq_single (1 : integers (∅ : Set ℝ))
    (fun ν hν ↦ False.elim (hν (unique_integers_empty_eq_one ν)))]; simp

/-- The convergence abscissa $\sigma_c(\zeta_P) \in [-\infty, +\infty]$ of the Beurling zeta
series, defined as the infimum of real $\sigma$ for which
$\sum_{\nu \in \mathbb{N}_P} \nu^{-\sigma}$ is summable. -/
noncomputable def zetaAbscissa (P : Set ℝ) : EReal :=
  sInf (Real.toEReal '' {σ : ℝ | Summable fun ν : integers P ↦ (ν : ℝ) ^ (-σ)})

/-- Definitional unfolding of `PaperLib.Beurling.zetaAbscissa`. -/
theorem zetaAbscissa_def (P : Set ℝ) :
    zetaAbscissa P =
      sInf (Real.toEReal '' {σ : ℝ | Summable fun ν : integers P ↦ (ν : ℝ) ^ (-σ)}) := by rfl

private lemma summable_integers_rpow_iff_absConverges {P : Set ℝ} (hP : IsPrimeSet P)
    (hne : P.Nonempty) (σ : ℝ) :
    Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-σ)) ↔
      GenDirichletAbsConverges (zetaFreqSeq hP hne) 1 σ := by
  rw [genDirichletAbsConverges_iff,
    ← (integerOrderIsoNat hP hne).toEquiv.summable_iff (f := fun ν : integers P ↦ (ν : ℝ) ^ (-σ))]
  refine summable_congr fun n ↦ ?_
  simp only [Function.comp_apply, RelIso.coe_fn_toEquiv, coe_integerOrderIsoNat_apply,
    Pi.one_apply, norm_one, one_mul, Complex.ofReal_re]
  exact (exp_neg_zetaFreqSeq_mul hP hne σ n).symm

/-- For a nonempty Beurling prime set $P$, `PaperLib.Beurling.zetaAbscissa P` equals the abscissa of
absolute convergence `PaperLib.Beurling.genAbscissaAbs (zetaFreqSeq hP hne) 1`. -/
theorem zetaAbscissa_eq_genAbscissaAbs {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    zetaAbscissa P = genAbscissaAbs (zetaFreqSeq hP hne) 1 := by
  rw [zetaAbscissa_def, genAbscissaAbs_def]
  congr 2; ext σ; exact summable_integers_rpow_iff_absConverges hP hne σ

/-- For a nonempty Beurling prime set $P$, `PaperLib.Beurling.zetaAbscissa P` equals the abscissa of
pointwise convergence `PaperLib.Beurling.genAbscissaConv (zetaFreqSeq hP hne) 1`. -/
theorem zetaAbscissa_eq_genAbscissaConv {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    zetaAbscissa P = genAbscissaConv (zetaFreqSeq hP hne) 1 := by
  have hone : (1 : ℕ → ℂ) = fun _ : ℕ ↦ ((1 : ℝ) : ℂ) := by ext; simp
  rw [zetaAbscissa_eq_genAbscissaAbs hP hne, hone,
    ← genAbscissaConv_eq_genAbscissaAbs_of_nonneg (zetaFreqSeq hP hne) (c := fun _ ↦ 1)
      (fun _ ↦ zero_le_one)]

/-- For a nonempty Beurling prime set $P$, `PaperLib.Beurling.zetaAbscissa P` equals the abscissa of
uniform convergence `PaperLib.Beurling.genAbscissaUniform (zetaFreqSeq hP hne) 1`. -/
theorem zetaAbscissa_eq_genAbscissaUniform {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    zetaAbscissa P = genAbscissaUniform (zetaFreqSeq hP hne) 1 := by
  apply le_antisymm
  · rw [zetaAbscissa_eq_genAbscissaConv hP hne]
    exact genAbscissaConv_le_genAbscissaUniform (zetaFreqSeq hP hne) 1
  · rw [zetaAbscissa_eq_genAbscissaAbs hP hne]
    exact genAbscissaUniform_le_genAbscissaAbs
      (isAdmissibleFreqSeq_zetaFreqSeq hP hne).tendsto_atTop 1

/-- Every nonempty Beurling prime set $P$ has nonnegative abscissa $0 \le \sigma_c(\zeta_P)$. -/
theorem zetaAbscissa_nonneg {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    (0 : EReal) ≤ zetaAbscissa P := by
  rw [zetaAbscissa_def]; refine le_sInf ?_; rintro _ ⟨σ, hσ, rfl⟩
  rw [EReal.coe_nonneg]; by_contra! hneg
  obtain ⟨p, hp⟩ := hne
  have hp1 : 1 < p := hP.one_lt hp
  let powEmb : ℕ → integers P := fun k ↦ ⟨p ^ k, Submonoid.pow_mem _ (subset_integers P hp) k⟩
  have hinj : Function.Injective powEmb := fun m n hmn ↦ by
    have hlog := congrArg (fun ν : integers P ↦ Real.log (ν : ℝ)) hmn
    simp only [powEmb, Real.log_pow] at hlog
    exact Nat.cast_injective (mul_right_cancel₀ (Real.log_pos hp1).ne' hlog)
  have hsum_pow : Summable (fun k : ℕ ↦ (p ^ k) ^ (-σ)) :=
    (hσ.comp_injective hinj).congr fun _ ↦ rfl
  have hge1 : ∀ k : ℕ, 1 ≤ (p ^ k) ^ (-σ) := fun k ↦
    Real.one_le_rpow (one_le_pow₀ hp1.le) (by linarith)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_pow.tendsto_atTop_zero) (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [dist_zero_right, Real.norm_of_nonneg (zero_le_one.trans (hge1 N))] at hlt
  linarith [hge1 N]

@[simp, grind =]
theorem zetaAbscissa_empty : zetaAbscissa ∅ = ⊥ := by
  have : Subsingleton (integers (∅ : Set ℝ)) :=
    ⟨fun a b ↦ (unique_integers_empty_eq_one a).trans (unique_integers_empty_eq_one b).symm⟩
  rw [zetaAbscissa_def, eq_bot_iff]; refine le_of_forall_gt fun x hx ↦ ?_
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (y : EReal) < x := by
    induction x using EReal.rec with
    | bot => exact absurd le_rfl hx.not_ge
    | coe r => exact ⟨r - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.coe_lt_top 0⟩
  exact (sInf_le (Set.mem_image_of_mem _ Summable.of_finite)).trans_lt hy

/-- Monotonicity of the Beurling zeta abscissa with respect to prime-set inclusion:
$P_1 \subseteq P_2 \implies \sigma_c(\zeta_{P_1}) \le \sigma_c(\zeta_{P_2})$. -/
theorem zetaAbscissa_mono {P₁ P₂ : Set ℝ} (h : P₁ ⊆ P₂) :
    zetaAbscissa P₁ ≤ zetaAbscissa P₂ := by
  rw [zetaAbscissa_def, zetaAbscissa_def]
  refine sInf_le_sInf (Set.image_mono fun σ hσ ↦ ?_)
  exact (hσ.comp_injective (Submonoid.inclusion_injective (integers_mono h))).congr fun _ ↦ rfl

/-- For a Beurling prime set $P$ and $\mathrm{Re}(s) > \sigma_c(\zeta_P)$, the norm series
$\sum_{\nu \in \mathbb{N}_P} \lVert \nu^{-s} \rVert$ is summable. -/
theorem summable_norm_integers_cpow_neg {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    Summable (fun ν : integers P ↦ ‖((ν : ℝ) : ℂ) ^ (-s)‖) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton (integers (∅ : Set ℝ)) :=
      ⟨fun a b ↦ (unique_integers_empty_eq_one a).trans (unique_integers_empty_eq_one b).symm⟩
    exact Summable.of_finite
  · rw [zetaAbscissa_eq_genAbscissaAbs hP hne] at hs
    have habs : GenDirichletAbsConverges (zetaFreqSeq hP hne) 1 s :=
      genDirichletAbsConverges_of_genAbscissaAbs_lt_re
        (.of_forall (isAdmissibleFreqSeq_zetaFreqSeq hP hne).nonneg) hs
    rw [genDirichletAbsConverges_def] at habs
    rw [← (integerOrderIsoNat hP hne).toEquiv.summable_iff
      (f := fun ν : integers P ↦ ‖((ν : ℝ) : ℂ) ^ (-s)‖)]
    exact habs.congr fun n ↦ by simp [genDirichletTerm_zetaFreqSeq hP hne 1 s n]

/-- For a Beurling prime set $P$ and $\mathrm{Re}(s) > \sigma_c(\zeta_P)$, the series
$\sum_{\nu \in \mathbb{N}_P} \nu^{-s}$ is summable in $\mathbb{C}$. -/
theorem summable_integers_cpow_neg {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    Summable (fun ν : integers P ↦ ((ν : ℝ) : ℂ) ^ (-s)) :=
  (summable_norm_integers_cpow_neg hP hs).of_norm

/-- On the half-plane $\{\mathrm{Re}(s) > \sigma_c(\zeta_P)\}$, `PaperLib.Beurling.zeta P s` equals
the
unordered absolutely convergent series $\sum_{\nu \in \mathbb{N}_P} \nu^{-s}$. -/
theorem zeta_eq_tsum {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ} (hs : zetaAbscissa P < s.re) :
    zeta P s = ∑' ν : integers P, ((ν : ℝ) : ℂ) ^ (-s) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [zeta_empty, tsum_eq_single (1 : integers (∅ : Set ℝ))
      (fun ν hν ↦ False.elim (hν (unique_integers_empty_eq_one ν)))]
    simp
  · rw [zeta_eq_genDirichletSum hP hne s]
    have hs_abs : genAbscissaAbs (zetaFreqSeq hP hne) 1 < s.re := by
      rwa [← zetaAbscissa_eq_genAbscissaAbs hP hne]
    have habs : GenDirichletAbsConverges (zetaFreqSeq hP hne) 1 s :=
      genDirichletAbsConverges_of_genAbscissaAbs_lt_re
        (.of_forall (isAdmissibleFreqSeq_zetaFreqSeq hP hne).nonneg) hs_abs
    rw [habs.genDirichletSum_eq_tsum, ← (integerOrderIsoNat hP hne).toEquiv.tsum_eq]
    exact tsum_congr fun n ↦ by simp [genDirichletTerm_zetaFreqSeq hP hne 1 s n]

/-- Holomorphy of `PaperLib.Beurling.zeta P` on the open half-plane
$\{s \in \mathbb{C} : \sigma_c(\zeta_P) < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_zeta {P : Set ℝ} (hP : IsPrimeSet P) :
    DifferentiableOn ℂ (zeta P) {s : ℂ | zetaAbscissa P < s.re} := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [funext zeta_empty]; exact differentiableOn_const 1
  · rw [funext (zeta_eq_genDirichletSum hP hne), zetaAbscissa_eq_genAbscissaConv hP hne]
    exact differentiableOn_genDirichletSum (isAdmissibleFreqSeq_zetaFreqSeq hP hne).monotone 1

/-- The Beurling Möbius function $\mu_P : \mathbb{N}_P \to \mathbb{C}$: when $P$ is a Beurling
prime set and $\nu = \prod_{p \in P} p^{e(p)}$, it returns $(-1)^{\# \mathrm{supp}(e)}$ if
$e(p) \le 1$ for all $p \in \mathrm{supp}(e)$ and $0$ otherwise (and $0$ if $P$ is not a Beurling
prime set). -/
noncomputable def moebius (P : Set ℝ) (ν : integers P) : ℂ :=
  have := Classical.propDecidable (IsPrimeSet P)
  if hP : IsPrimeSet P then
    let e : P →₀ ℕ := Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)
    have := Classical.propDecidable (∀ p ∈ e.support, e p ≤ 1)
    if ∀ p ∈ e.support, e p ≤ 1 then (-1 : ℂ) ^ e.support.card else 0
  else 0

/-- Definitional unfolding of `PaperLib.Beurling.moebius`. -/
theorem moebius_def (P : Set ℝ) (ν : integers P) :
    moebius P ν =
      have := Classical.propDecidable (IsPrimeSet P)
      if hP : IsPrimeSet P then
        let e : P →₀ ℕ := Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)
        have := Classical.propDecidable (∀ p ∈ e.support, e p ≤ 1)
        if ∀ p ∈ e.support, e p ≤ 1 then (-1 : ℂ) ^ e.support.card else 0
      else 0 := by rfl

/-- Evaluation of `PaperLib.Beurling.moebius P ν` via prime factorization exponents when `IsPrimeSet
P`. -/
theorem moebius_eq_of_isPrimeSet {P : Set ℝ} (hP : IsPrimeSet P) (ν : integers P) :
    moebius P ν =
      let e : P →₀ ℕ := Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)
      have := Classical.propDecidable (∀ p ∈ e.support, e p ≤ 1)
      if ∀ p ∈ e.support, e p ≤ 1 then (-1 : ℂ) ^ e.support.card else 0 := by
  rw [moebius_def, dite_eq_left hP]

/-- At $1 \in \mathbb{N}_P$, the Beurling Möbius function evaluates to $1$. -/
@[grind =]
theorem moebius_one {P : Set ℝ} (hP : IsPrimeSet P) : moebius P 1 = 1 := by
  rw [moebius_eq_of_isPrimeSet hP]; simp

/-- At every Beurling prime $p \in P$, the Beurling Möbius function evaluates to $-1$. -/
theorem moebius_prime {P : Set ℝ} (hP : IsPrimeSet P) {p : ℝ} (hp : p ∈ P) :
    moebius P ⟨p, subset_integers P hp⟩ = -1 := by
  classical
  let q : P := ⟨p, hp⟩
  have he : Multiplicative.toAdd ((factorizationMulEquiv hP).symm ⟨p, subset_integers P hp⟩) =
      Finsupp.single q 1 := by
    convert factorizationMulEquiv_symm_single hP q 1; exact (pow_one p).symm
  rw [moebius_eq_of_isPrimeSet hP]; simp [he]

/-- At any prime power $p^k$ with $k \ge 2$, the Beurling Möbius function evaluates to $0$. -/
theorem moebius_pow_of_two_le {P : Set ℝ} (hP : IsPrimeSet P) {p : ℝ} (hp : p ∈ P) {k : ℕ}
    (hk : 2 ≤ k) :
    moebius P ⟨p ^ k, Submonoid.pow_mem _ (subset_integers P hp) k⟩ = 0 := by
  let q : P := ⟨p, hp⟩
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬ (∀ r ∈ (Finsupp.single q k).support, Finsupp.single q k r ≤ 1) := fun hall ↦ by
    have hle := hall q (Finsupp.mem_support_iff.mpr (by simp [hk0]))
    simp only [Finsupp.single_eq_same] at hle; omega
  have he : Multiplicative.toAdd ((factorizationMulEquiv hP).symm
      ⟨p ^ k, Submonoid.pow_mem _ (subset_integers P hp) k⟩) = Finsupp.single q k :=
    factorizationMulEquiv_symm_single hP q k
  rw [moebius_eq_of_isPrimeSet hP]; simp only [he, hnot, ↓reduceIte]

/-- Pointwise bound $\lVert \mu_P(\nu) \rVert \le 1$ for all $P \subseteq \mathbb{R}$ and
$\nu \in \mathbb{N}_P$. -/
theorem norm_moebius_le_one (P : Set ℝ) (ν : integers P) : ‖moebius P ν‖ ≤ 1 := by
  by_cases hP : IsPrimeSet P
  · rw [moebius_eq_of_isPrimeSet hP]; dsimp only; split_ifs <;> simp
  · rw [moebius_def, dite_eq_right hP, norm_zero]; exact zero_le_one

/-! ### 2. Polynomial-Gap Abscissa Bound ( (i)) -/

/-- If a nonempty Beurling prime set $P$ has Beurling integer sequence satisfying `HasPolyGap` with
constants $c > 0$ and $C \in \mathbb{R}$, then $\sigma_c(\zeta_P) \le \max(C, 0) + 1$. -/
theorem zetaAbscissa_le_of_hasPolyGap {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {c C : ℝ} (hgap : HasPolyGap (integerSeq hP hne) c C) :
    zetaAbscissa P ≤ ((max C 0 + 1 : ℝ) : EReal) := by
  rw [zetaAbscissa_def]
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  obtain ⟨σ, hlt, hσx⟩ := EReal.exists_between_coe_real hx
  have hsum_seq : Summable (fun n : ℕ ↦ (integerSeq hP hne n) ^ (-σ)) :=
    summable_rpow_neg_of_rpow_gap hgap.strictMono hgap.one_le_zero hgap.c_pos hgap.gap_le
      (EReal.coe_lt_coe_iff.mp hlt)
  have hsum : Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-σ)) :=
    (integerOrderIsoNat hP hne).toEquiv.summable_iff
      (f := fun ν : integers P ↦ (ν : ℝ) ^ (-σ)) |>.mp
      (hsum_seq.congr fun n ↦ by simp)
  exact (sInf_le (Set.mem_image_of_mem _ hsum)).trans hσx.le

/-- Under `HasPolyGap`, the Beurling zeta convergence abscissa is strictly less than $+\infty$. -/
theorem zetaAbscissa_lt_top_of_hasPolyGap {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {c C : ℝ} (hgap : HasPolyGap (integerSeq hP hne) c C) :
    zetaAbscissa P < ⊤ :=
  (zetaAbscissa_le_of_hasPolyGap hP hne hgap).trans_lt (EReal.coe_lt_top _)

/-! ### 3. Euler Product and Möbius Reciprocal Series ( (ii)) -/

/-- For a Beurling prime set $P$ and $\mathrm{Re}(s) > \sigma_c(\zeta_P)$, the prime series
$\sum_{p \in P} \lVert p^{-s} \rVert$ is summable. -/
theorem summable_prime_cpow_neg {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    Summable (fun p : P ↦ ‖(p.val : ℂ) ^ (-s)‖) := by
  let emb : P → integers P := fun p ↦ ⟨p.val, subset_integers P p.property⟩
  have hinj : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : integers P → ℝ) h)
  exact ((summable_norm_integers_cpow_neg hP hs).comp_injective hinj).congr fun _ ↦ rfl

private lemma norm_prime_cpow_neg_lt_one {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) (p : P) :
    ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
  have hs_pos : 0 < s.re :=
    EReal.coe_lt_coe_iff.mp ((zetaAbscissa_nonneg hP ⟨p.val, p.property⟩).trans_lt hs)
  have hp1 : 1 < p.val := hP.one_lt p.property
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp1), neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs_pos)

/-- Every local Euler factor $1 - p^{-s}$ is nonzero on $\{\mathrm{Re}(s) > \sigma_c(\zeta_P)\}$. -/
theorem one_sub_prime_cpow_neg_ne_zero {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) (p : P) :
    1 - (p.val : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
  have hlt := norm_prime_cpow_neg_lt_one hP hs p
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private noncomputable def eulerTerm (P : Set ℝ) (s : ℂ) (e : P →₀ ℕ) : ℂ :=
  ((factorizationMap P e : ℝ) : ℂ) ^ (-s)

private lemma eulerTerm_zero (P : Set ℝ) (s : ℂ) : eulerTerm P s 0 = 1 := by simp [eulerTerm]

private lemma eulerTerm_add {P : Set ℝ} (hP : IsPrimeSet P) (s : ℂ) (e₁ e₂ : P →₀ ℕ) :
    eulerTerm P s (e₁ + e₂) = eulerTerm P s e₁ * eulerTerm P s e₂ := by
  simp only [eulerTerm, factorizationMap_add, Submonoid.coe_mul]
  exact ofReal_mul_cpow_of_pos
    (hP.pos_of_mem_integers (factorizationMap P e₁).property)
    (hP.pos_of_mem_integers (factorizationMap P e₂).property) (-s)

private lemma eulerTerm_single {P : Set ℝ} (hP : IsPrimeSet P) (s : ℂ) (p : P) (k : ℕ) :
    eulerTerm P s (Finsupp.single p k) = ((p.val : ℂ) ^ (-s)) ^ k := by
  rw [eulerTerm, factorizationMap_single,
    ofReal_pow_cpow_of_pos (zero_lt_one.trans (hP.one_lt p.property)) k (-s)]

private noncomputable def splitInsertEquiv {P : Set ℝ} [DecidableEq P] (p : P) (F : Finset P)
    (hp : p ∉ F) :
    ℕ × {e : P →₀ ℕ // e.support ⊆ F} ≃ {e : P →₀ ℕ // e.support ⊆ insert p F} where
  toFun x :=
    ⟨Finsupp.single p x.1 + x.2.val, Finsupp.support_add.trans fun q hq ↦ by
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq1)]
        exact Finset.mem_insert_self p F
      · exact Finset.mem_insert_of_mem (x.2.property hq2)⟩
  invFun y :=
    ⟨y.val p, ⟨Finsupp.erase p y.val, fun q hq ↦ by
      rw [Finsupp.support_erase] at hq
      exact (Finset.mem_insert.mp (y.property (Finset.mem_of_mem_erase hq))).resolve_left
        (Finset.ne_of_mem_erase hq)⟩⟩
  left_inv x := by
    rcases x with ⟨k, ⟨e, he⟩⟩
    have hep : e p = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hp (he hmem)
    ext
    · simp [hep]
    · rename_i q
      rcases eq_or_ne q p with rfl | hqp
      · simp [hep]
      · simp [hqp]
  right_inv y := by
    ext q
    change (Finsupp.single p (y.val p) + Finsupp.erase p y.val) q = y.val q
    rw [Finsupp.single_add_erase]

private lemma summable_norm_eulerTerm {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    Summable (fun e : P →₀ ℕ ↦ ‖eulerTerm P s e‖) := by
  let expEquiv : (P →₀ ℕ) ≃ integers P :=
    Multiplicative.ofAdd.trans (factorizationMulEquiv hP).toEquiv
  refine (expEquiv.summable_iff.mpr (summable_norm_integers_cpow_neg hP hs)).congr fun e ↦ ?_
  simp [expEquiv, factorizationMulEquiv_ofAdd hP e, eulerTerm]

private lemma hasSum_eulerTerm_suppSub {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) (F : Finset P) :
    HasSum (fun e : {e : P →₀ ℕ // e.support ⊆ F} ↦ eulerTerm P s e.val)
      (∏ p ∈ F, (1 - (p.val : ℂ) ^ (-s))⁻¹) := by
  classical
  have hsum_norm := summable_norm_eulerTerm hP hs
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let uEquiv : Unit ≃ {e : P →₀ ℕ // e.support ⊆ (∅ : Finset P)} :=
      { toFun := fun _ ↦ ⟨0, by simp⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| Finsupp.ext fun p ↦
          (Finsupp.notMem_support_iff.mp fun hp ↦ Finset.notMem_empty p (he hp)).symm }
    rw [← uEquiv.hasSum_iff]
    have hfun : ((fun e : {e : P →₀ ℕ // e.support ⊆ (∅ : Finset P)} ↦ eulerTerm P s e.val) ∘
        uEquiv) = fun _ : Unit ↦ (1 : ℂ) := funext fun _ ↦ eulerTerm_zero P s
    rw [hfun]; simp
  | @insert p F hp ih =>
    rw [Finset.prod_insert hp, ← (splitInsertEquiv p F hp).hasSum_iff]
    have hlt1 : ‖(p.val : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hP hs p
    have hgeom_norm : Summable (fun k : ℕ ↦ ‖((p.val : ℂ) ^ (-s)) ^ k‖) := by
      simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hlt1
    have hgeom : HasSum (fun k : ℕ ↦ ((p.val : ℂ) ^ (-s)) ^ k) (1 - (p.val : ℂ) ^ (-s))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt1
    refine (hgeom.mul ih (summable_mul_of_summable_norm hgeom_norm (hsum_norm.subtype _))).congr_fun
      fun ⟨k, ⟨e, _⟩⟩ ↦ ?_
    change eulerTerm P s (Finsupp.single p k + e) = ((p.val : ℂ) ^ (-s)) ^ k * eulerTerm P s e
    rw [eulerTerm_add hP, eulerTerm_single hP]

/-- **Euler product for `PaperLib.Beurling.zeta` (`HasProd` form).**
For any Beurling prime set $P$ and $\mathrm{Re}(s) > \sigma_c(\zeta_P)$, the product
$\prod_{p \in P} (1 - p^{-s})^{-1}$ converges unconditionally to $\zeta_P(s)$. -/
theorem hasProd_eulerProduct {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    HasProd (fun p : P ↦ (1 - (p.val : ℂ) ^ (-s))⁻¹) (zeta P s) := by
  classical
  let expEquiv : (P →₀ ℕ) ≃ integers P :=
    Multiplicative.ofAdd.trans (factorizationMulEquiv hP).toEquiv
  have hsum_norm := summable_norm_eulerTerm hP hs
  have hzeta_eq : zeta P s = ∑' e : P →₀ ℕ, eulerTerm P s e := by
    rw [zeta_eq_tsum hP hs, ← expEquiv.tsum_eq]
    exact tsum_congr fun e ↦ by simp [expEquiv, factorizationMulEquiv_ofAdd hP e, eulerTerm]
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨E₀, hE₀⟩ := Metric.tendsto_atTop.mp hsum_norm.hasSum ε hε
  refine ⟨E₀.biUnion Finsupp.support, fun F hF ↦ ?_⟩
  let S_F : Set (P →₀ ℕ) := {e : P →₀ ℕ | e.support ⊆ F}
  have hprod_eq : ∏ p ∈ F, (1 - (p.val : ℂ) ^ (-s))⁻¹ = ∑' e : S_F, eulerTerm P s e.val :=
    (hasSum_eulerTerm_suppSub hP hs F).tsum_eq.symm
  have hE₀_sub : ∀ e ∈ E₀, e ∈ S_F := fun e he ↦
    (Finset.subset_biUnion_of_mem Finsupp.support he).trans hF
  have hsum_le : ∑ e ∈ E₀, ‖eulerTerm P s e‖ ≤ ∑' e : S_F, ‖eulerTerm P s e.val‖ := by
    rw [← Finset.sum_subtype_of_mem (fun e : P →₀ ℕ ↦ ‖eulerTerm P s e‖) hE₀_sub]
    exact (hsum_norm.subtype _).sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  have htail_norm : (∑' e : ↑S_Fᶜ, ‖eulerTerm P s e.val‖) =
      (∑' e : P →₀ ℕ, ‖eulerTerm P s e‖) - ∑' e : S_F, ‖eulerTerm P s e.val‖ := by
    linarith [hsum_norm.tsum_subtype_add_tsum_subtype_compl S_F]
  have hE₀_close : (∑' e : P →₀ ℕ, ‖eulerTerm P s e‖) - ∑ e ∈ E₀, ‖eulerTerm P s e‖ < ε := by
    have hd := hE₀ E₀ Finset.Subset.rfl
    have hle_tot := hsum_norm.sum_le_tsum E₀ (fun _ _ ↦ norm_nonneg _)
    rwa [dist_eq_norm, norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr hle_tot)] at hd
  rw [dist_eq_norm, hprod_eq, hzeta_eq, norm_sub_rev,
    ← hsum_norm.of_norm.tsum_subtype_add_tsum_subtype_compl S_F, add_sub_cancel_left]
  calc ‖∑' e : ↑S_Fᶜ, eulerTerm P s e.val‖
      ≤ ∑' e : ↑S_Fᶜ, ‖eulerTerm P s e.val‖ := norm_tsum_le_tsum_norm (hsum_norm.subtype _)
    _ = (∑' e : P →₀ ℕ, ‖eulerTerm P s e‖) - ∑' e : S_F, ‖eulerTerm P s e.val‖ := htail_norm
    _ ≤ (∑' e : P →₀ ℕ, ‖eulerTerm P s e‖) - ∑ e ∈ E₀, ‖eulerTerm P s e‖ := by linarith
    _ < ε := hE₀_close

/-- Unconditional multipliability of the Beurling Euler product on
$\{\mathrm{Re}(s) > \sigma_c(\zeta_P)\}$. -/
theorem multipliable_eulerProduct {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    Multipliable (fun p : P ↦ (1 - (p.val : ℂ) ^ (-s))⁻¹) :=
  (hasProd_eulerProduct hP hs).multipliable

/-- Euler product for `PaperLib.Beurling.zeta` (`tprod` form). -/
theorem zeta_eq_tprod {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ} (hs : zetaAbscissa P < s.re) :
    zeta P s = ∏' p : P, (1 - (p.val : ℂ) ^ (-s))⁻¹ :=
  (hasProd_eulerProduct hP hs).tprod_eq.symm

/-- Sequence `HasProd` form of the Beurling Euler product. -/
theorem hasProd_eulerProduct_range {q : ℕ → ℝ} (hq : IsPrimeSeq q) {s : ℂ}
    (hs : zetaAbscissa (Set.range q) < s.re) :
    HasProd (fun n : ℕ ↦ (1 - (q n : ℂ) ^ (-s))⁻¹) (zeta (Set.range q) s) :=
  (Equiv.ofInjective q hq.strictMono.injective).hasProd_iff.mpr
    (hasProd_eulerProduct hq.isPrimeSet_range hs)

/-- Sequence form of the Beurling Euler product. -/
theorem zeta_range_eq_tprod {q : ℕ → ℝ} (hq : IsPrimeSeq q) {s : ℂ}
    (hs : zetaAbscissa (Set.range q) < s.re) :
    zeta (Set.range q) s = ∏' n : ℕ, (1 - (q n : ℂ) ^ (-s))⁻¹ :=
  (hasProd_eulerProduct_range hq hs).tprod_eq.symm

/-- For a Beurling prime set $P$ and $\mathrm{Re}(s) > \sigma_c(\zeta_P)$, the Beurling Möbius
series $\sum_{\nu \in \mathbb{N}_P} \mu_P(\nu) \nu^{-s}$ converges absolutely. -/
theorem summable_norm_moebius_mul_cpow_neg {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    Summable (fun ν : integers P ↦ ‖moebius P ν * ((ν : ℝ) : ℂ) ^ (-s)‖) := by
  refine (summable_norm_integers_cpow_neg hP hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun ν ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one P ν)

private lemma mul_zeta_tsum_moebius_eq_one {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    (∑' ν : integers P, moebius P ν * ((ν : ℝ) : ℂ) ^ (-s)) * zeta P s = 1 := by
  classical
  let sqfreeExp : Finset P → (P →₀ ℕ) := fun F ↦ ∑ p ∈ F, Finsupp.single p 1
  have hsq_apply : ∀ (F : Finset P) (q : P), sqfreeExp F q = if q ∈ F then 1 else 0 :=
    fun F q ↦ by
      induction F using Finset.induction_on with
      | empty => simp [sqfreeExp]
      | @insert a t ha ih =>
        simp only [sqfreeExp, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply,
          Finset.mem_insert] at ih ⊢
        rw [ih]; rcases eq_or_ne q a with rfl | hqa <;> simp [*]
  have hsq_supp : ∀ F : Finset P, (sqfreeExp F).support = F := fun F ↦ by ext q; simp [hsq_apply]
  let sqfreeMap : Finset P → integers P := fun F ↦ factorizationMap P (sqfreeExp F)
  have hsq_symm : ∀ F : Finset P,
      Multiplicative.toAdd ((factorizationMulEquiv hP).symm (sqfreeMap F)) = sqfreeExp F :=
    fun F ↦ toAdd_factorizationMulEquiv_symm_factorizationMap hP (sqfreeExp F)
  have hsq_inj : Function.Injective sqfreeMap := fun F₁ F₂ h ↦ by
    rw [← hsq_supp F₁, ← hsq_supp F₂, ← hsq_symm F₁, ← hsq_symm F₂, h]
  let f : integers P → ℂ := fun ν ↦ moebius P ν * ((ν : ℝ) : ℂ) ^ (-s)
  have hf_outside : ∀ ν ∉ Set.range sqfreeMap, f ν = 0 := fun ν hnot ↦ by
    let e : P →₀ ℕ := Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)
    have hnot_le : ¬ (∀ p ∈ e.support, e p ≤ 1) := fun hall ↦ hnot ⟨e.support, by
      have he_eq : sqfreeExp e.support = e := Finsupp.ext fun q ↦ by
        rw [hsq_apply]; by_cases hq : q ∈ e.support
        · have := Finsupp.mem_support_iff.mp hq; have := hall q hq
          simp only [hq, ↓reduceIte]; omega
        · simp [hq, Finsupp.notMem_support_iff.mp hq]
      dsimp only [sqfreeMap]; rw [he_eq, ← factorizationMulEquiv_ofAdd hP e]
      exact (factorizationMulEquiv hP).apply_symm_apply ν⟩
    have hmoeb : moebius P ν = 0 := by
      rw [moebius_eq_of_isPrimeSet hP]; simp only [e, hnot_le, ↓reduceIte]
    simp [f, hmoeb]
  have hf_comp : ∀ F : Finset P, f (sqfreeMap F) = ∏ p ∈ F, (-(p.val : ℂ) ^ (-s)) := fun F ↦ by
    have hmoeb : moebius P (sqfreeMap F) = (-1 : ℂ) ^ F.card := by
      rw [moebius_eq_of_isPrimeSet hP]; simp only [hsq_symm, hsq_supp]
      exact ite_eq_left fun p hp ↦ by simp [hsq_apply, hp]
    have hcoe : (sqfreeMap F : ℝ) = ∏ p ∈ F, p.val := by
      simp only [sqfreeMap, coe_factorizationMap, Finsupp.prod, hsq_supp]
      exact Finset.prod_congr rfl fun p hp ↦ by rw [hsq_apply, ite_eq_left hp, pow_one]
    simp only [f, hmoeb, hcoe, ofReal_finset_prod_cpow_of_pos F (fun p : P ↦ p.val)
      (fun p _ ↦ zero_lt_one.trans (hP.one_lt p.property)) (-s), Finset.prod_neg]
  have hsum_f : HasSum f (∑' ν : integers P, f ν) :=
    (summable_norm_moebius_mul_cpow_neg hP hs).of_norm.hasSum
  have hsum_finset :
      HasSum (fun F : Finset P ↦ ∏ p ∈ F, (-(p.val : ℂ) ^ (-s))) (∑' ν : integers P, f ν) :=
    (hsq_inj.hasSum_iff hf_outside).mpr hsum_f |>.congr_fun fun F ↦ (hf_comp F).symm
  have hprod_inv : HasProd (fun p : P ↦ 1 - (p.val : ℂ) ^ (-s)) (∑' ν : integers P, f ν) := by
    simpa only [sub_eq_add_neg] using hasProd_one_add_of_hasSum_prod hsum_finset
  have hfun_one :
      (fun p : P ↦ (1 - (p.val : ℂ) ^ (-s)) * (1 - (p.val : ℂ) ^ (-s))⁻¹) = fun _ : P ↦ 1 :=
    funext fun p ↦ mul_inv_cancel₀ (one_sub_prime_cpow_neg_ne_zero hP hs p)
  exact (hprod_inv.mul (hasProd_eulerProduct hP hs)).unique (hfun_one.symm ▸ hasProd_one)

/-- **Nonvanishing of `PaperLib.Beurling.zeta`.**
On the half-plane $\{\mathrm{Re}(s) > \sigma_c(\zeta_P)\}$, $\zeta_P(s) \ne 0$. -/
theorem zeta_ne_zero {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ} (hs : zetaAbscissa P < s.re) :
    zeta P s ≠ 0 :=
  right_ne_zero_of_mul_eq_one (mul_zeta_tsum_moebius_eq_one hP hs)

/-- Reciprocal Möbius expansion of `PaperLib.Beurling.zeta` (`tsum` form). -/
theorem tsum_moebius_mul_cpow_neg {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    (∑' ν : integers P, moebius P ν * ((ν : ℝ) : ℂ) ^ (-s)) = (zeta P s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (mul_zeta_tsum_moebius_eq_one hP hs)

/-- Reciprocal Möbius expansion of `PaperLib.Beurling.zeta` (`HasSum` form). -/
theorem hasSum_moebius_mul_cpow_neg {P : Set ℝ} (hP : IsPrimeSet P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    HasSum (fun ν : integers P ↦ moebius P ν * ((ν : ℝ) : ℂ) ^ (-s)) (zeta P s)⁻¹ := by
  rw [← tsum_moebius_mul_cpow_neg hP hs]
  exact (summable_norm_moebius_mul_cpow_neg hP hs).of_norm.hasSum

/-- For a nonempty Beurling prime set $P$ and $\mathrm{Re}(s) > \sigma_c(\zeta_P)$, the ordered
generalized Dirichlet series with Beurling Möbius coefficients converges absolutely. -/
theorem genDirichletAbsConverges_moebius {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {s : ℂ} (hs : zetaAbscissa P < s.re) :
    GenDirichletAbsConverges (zetaFreqSeq hP hne)
      (fun n ↦ moebius P (integerOrderIsoNat hP hne n)) s := by
  rw [genDirichletAbsConverges_def]
  refine ((integerOrderIsoNat hP hne).toEquiv.summable_iff
    (f := fun ν : integers P ↦ ‖moebius P ν * ((ν : ℝ) : ℂ) ^ (-s)‖) |>.mpr
    (summable_norm_moebius_mul_cpow_neg hP hs)).congr fun n ↦ ?_
  simp only [Function.comp_apply, RelIso.coe_fn_toEquiv, genDirichletTerm_zetaFreqSeq hP hne _ s n,
    coe_integerOrderIsoNat_apply]

/-- For a nonempty Beurling prime set $P$ and $\mathrm{Re}(s) > \sigma_c(\zeta_P)$, the ordered
generalized Dirichlet sum with Beurling Möbius coefficients equals $\zeta_P(s)^{-1}$. -/
theorem genDirichletSum_moebius {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {s : ℂ} (hs : zetaAbscissa P < s.re) :
    genDirichletSum (zetaFreqSeq hP hne)
      (fun n ↦ moebius P (integerOrderIsoNat hP hne n)) s = (zeta P s)⁻¹ := by
  have habs := genDirichletAbsConverges_moebius hP hne hs
  rw [habs.genDirichletSum_eq_tsum, ← tsum_moebius_mul_cpow_neg hP hs,
    ← (integerOrderIsoNat hP hne).toEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, genDirichletTerm_zetaFreqSeq hP hne _ s n,
    coe_integerOrderIsoNat_apply]

/-! ### 4. Finite Prime Deletion ( (iii)) -/

/-- **Finite prime deletion identity.**
Removing a finite subset $S \subseteq P$ of Beurling primes multiplies $\zeta_P(s)$ by the finite
Euler product $\prod_{p \in S} (1 - p^{-s})$ on $\{\mathrm{Re}(s) > \sigma_c(\zeta_P)\}$. -/
theorem zeta_sdiff_finset {P : Set ℝ} (hP : IsPrimeSet P) {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ P) {s : ℂ} (hs : zetaAbscissa P < s.re) :
    zeta (P \ (S : Set ℝ)) s = zeta P s * ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)) := by
  classical
  have hP' : IsPrimeSet (P \ (S : Set ℝ)) := hP.mono Set.sdiff_subset
  have hs' : zetaAbscissa (P \ (S : Set ℝ)) < s.re :=
    (zetaAbscissa_mono Set.sdiff_subset).trans_lt hs
  let f : P → ℂ := fun p ↦ (1 - (p.val : ℂ) ^ (-s))⁻¹
  let S_P : Finset P := S.subtype (· ∈ P)
  let complEquiv : ↑(S_P : Set P)ᶜ ≃ ↑(P \ (S : Set ℝ)) :=
    { toFun := fun q ↦
        ⟨q.val.val, ⟨q.val.property, fun hxS ↦ q.property (Finset.mem_coe.mpr
            (Finset.mem_subtype.mpr hxS))⟩⟩
      invFun := fun q ↦ ⟨⟨q.val, q.property.1⟩, fun hxS ↦
        q.property.2 ((Finset.mem_subtype (p := (· ∈ P))).mp (Finset.mem_coe.mp hxS))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hp_compl : HasProd (f ∘ (↑) : ↑(S_P : Set P)ᶜ → ℂ) (zeta (P \ (S : Set ℝ)) s) :=
    complEquiv.hasProd_iff.mpr (hasProd_eulerProduct hP' hs')
  have hmul_eq : (∏ q ∈ S_P, f q) * zeta (P \ (S : Set ℝ)) s = zeta P s :=
    ((S_P.hasProd f).mul_compl hp_compl).unique (hasProd_eulerProduct hP hs)
  have hfin_prod : ∏ q ∈ S_P, f q = (∏ p ∈ S, (1 - (p : ℂ) ^ (-s)))⁻¹ := by
    change (∏ q ∈ S.subtype (· ∈ P), (1 - (q.val : ℂ) ^ (-s))⁻¹) = _
    rw [Finset.prod_subtype_of_mem (fun p : ℝ ↦ (1 - (p : ℂ) ^ (-s))⁻¹) (fun x hx ↦ hS hx),
      Finset.prod_inv_distrib]
  have hprod_ne : ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ one_sub_prime_cpow_neg_ne_zero hP hs ⟨p, hS hp⟩
  rw [hfin_prod] at hmul_eq
  calc zeta (P \ (S : Set ℝ)) s
      = (∏ p ∈ S, (1 - (p : ℂ) ^ (-s))) *
          ((∏ p ∈ S, (1 - (p : ℂ) ^ (-s)))⁻¹ * zeta (P \ (S : Set ℝ)) s) := by
        rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
    _ = zeta P s * ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)) := by rw [hmul_eq, mul_comm]

/-- Single-prime deletion identity: $\zeta_{P \setminus \{p\}}(s) = \zeta_P(s) (1 - p^{-s})$. -/
theorem zeta_sdiff_singleton {P : Set ℝ} (hP : IsPrimeSet P) {p : ℝ} (hp : p ∈ P) {s : ℂ}
    (hs : zetaAbscissa P < s.re) :
    zeta (P \ {p}) s = zeta P s * (1 - (p : ℂ) ^ (-s)) := by
  simpa using zeta_sdiff_finset hP (S := {p}) (by simpa using hp) hs

/-! ### 5. Log-Ratio Prime Sequence Comparison ( (iv)) -/

private noncomputable def seqExpEquiv {q : ℕ → ℝ} (hq : IsPrimeSeq q) :
    (ℕ →₀ ℕ) ≃ integers (Set.range q) :=
  (Finsupp.domCongr (Equiv.ofInjective q hq.strictMono.injective)).toEquiv.trans
    (Multiplicative.ofAdd.trans (factorizationMulEquiv hq.isPrimeSet_range).toEquiv)

private lemma log_coe_seqExpEquiv {q : ℕ → ℝ} (hq : IsPrimeSeq q) (e : ℕ →₀ ℕ) :
    Real.log (seqExpEquiv hq e : ℝ) = ∑ n ∈ e.support, (e n : ℝ) * Real.log (q n) := by
  rw [seqExpEquiv]
  change Real.log
    ((factorizationMulEquiv hq.isPrimeSet_range
      (Multiplicative.ofAdd
        (Finsupp.domCongr (Equiv.ofInjective q hq.strictMono.injective) e)) :
      integers (Set.range q)) : ℝ) = _
  rw [factorizationMulEquiv_ofAdd hq.isPrimeSet_range,
    log_coe_factorizationMap hq.isPrimeSet_range, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
      (fun _ _ _ ↦ by push_cast; exact add_smul _ _ _)]
  simp only [Finsupp.sum, Rat.smul_def, Rat.cast_natCast]
  rfl

private lemma rpow_seqExpEquiv_le_of_log_le {q q' : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hq' : IsPrimeSeq q') {C : ℝ} (hC : 0 < C)
    (hlog : ∀ n : ℕ, Real.log (q n) ≤ C * Real.log (q' n)) {σ : ℝ} (hσ : 0 < σ) (e : ℕ →₀ ℕ) :
    (seqExpEquiv hq' e : ℝ) ^ (-σ) ≤ (seqExpEquiv hq e : ℝ) ^ (-(σ / C)) := by
  have hpos := hq.isPrimeSet_range.pos_of_mem_integers (seqExpEquiv hq e).property
  have hpos' := hq'.isPrimeSet_range.pos_of_mem_integers (seqExpEquiv hq' e).property
  have hsum_log : Real.log (seqExpEquiv hq e : ℝ) ≤ C * Real.log (seqExpEquiv hq' e : ℝ) := by
    rw [log_coe_seqExpEquiv hq e, log_coe_seqExpEquiv hq' e, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    linarith [mul_le_mul_of_nonneg_left (hlog n) (Nat.cast_nonneg (α := ℝ) (e n))]
  rw [Real.rpow_def_of_pos hpos', Real.rpow_def_of_pos hpos]; refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonpos_right hsum_log (neg_nonpos.mpr (div_pos hσ hC).le)
  have hcancel : (C * Real.log (seqExpEquiv hq' e : ℝ)) * -(σ / C) =
      Real.log (seqExpEquiv hq' e : ℝ) * (-σ) := by field_simp [hC.ne']
  linarith

private lemma summable_integers_rpow_of_lt {P : Set ℝ} (hP : IsPrimeSet P) {τ : ℝ}
    (habsc : zetaAbscissa P < (τ : EReal)) :
    Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-τ)) := by
  have hs_re : zetaAbscissa P < (((τ : ℝ) : ℂ).re : EReal) := by simpa using habsc
  refine (summable_norm_integers_cpow_neg hP hs_re).congr fun ν ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos
      (hP.pos_of_mem_integers ν.property), neg_re, Complex.ofReal_re]

/-- If $\log q_n \le C \log q'_n$ with $C > 0$, then for every $\sigma > 0$ with
$\sigma_c(\zeta_q) < \sigma / C$, the real Beurling zeta series for $q'$ is summable at $\sigma$. -/
theorem summable_integers_rpow_of_log_le {q q' : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hq' : IsPrimeSeq q') {C : ℝ} (hC : 0 < C)
    (hlog : ∀ n : ℕ, Real.log (q n) ≤ C * Real.log (q' n)) {σ : ℝ} (hσ : 0 < σ)
    (habsc : zetaAbscissa (Set.range q) < ((σ / C : ℝ) : EReal)) :
    Summable (fun ν : integers (Set.range q') ↦ (ν : ℝ) ^ (-σ)) := by
  have hsum_exp := ((seqExpEquiv hq).summable_iff
    (f := fun ν : integers (Set.range q) ↦ (ν : ℝ) ^ (-(σ / C)))).mpr
    (summable_integers_rpow_of_lt hq.isPrimeSet_range habsc)
  have hsum_exp' := hsum_exp.of_nonneg_of_le (fun e ↦ Real.rpow_nonneg
    (hq'.isPrimeSet_range.pos_of_mem_integers (seqExpEquiv hq' e).property).le _)
    (rpow_seqExpEquiv_le_of_log_le hq hq' hC hlog hσ)
  exact ((seqExpEquiv hq').summable_iff
    (f := fun ν : integers (Set.range q') ↦ (ν : ℝ) ^ (-σ))).mp hsum_exp'

/-- Zeta value comparison under $\log q_n \le C \log q'_n$. -/
theorem tsum_integers_rpow_le_of_log_le {q q' : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hq' : IsPrimeSeq q') {C : ℝ} (hC : 0 < C)
    (hlog : ∀ n : ℕ, Real.log (q n) ≤ C * Real.log (q' n)) {σ : ℝ} (hσ : 0 < σ)
    (habsc : zetaAbscissa (Set.range q) < ((σ / C : ℝ) : EReal)) :
    (∑' ν : integers (Set.range q'), (ν : ℝ) ^ (-σ)) ≤
      ∑' ν : integers (Set.range q), (ν : ℝ) ^ (-(σ / C)) := by
  rw [← (seqExpEquiv hq').tsum_eq, ← (seqExpEquiv hq).tsum_eq]
  exact (((seqExpEquiv hq').summable_iff
      (f := fun ν : integers (Set.range q') ↦ (ν : ℝ) ^ (-σ))).mpr
      (summable_integers_rpow_of_log_le hq hq' hC hlog hσ habsc)).tsum_le_tsum
    (rpow_seqExpEquiv_le_of_log_le hq hq' hC hlog hσ)
    (((seqExpEquiv hq).summable_iff
      (f := fun ν : integers (Set.range q) ↦ (ν : ℝ) ^ (-(σ / C)))).mpr
      (summable_integers_rpow_of_lt hq.isPrimeSet_range habsc))

/-- Abscissa comparison under $\log q_n \le C \log q'_n$. -/
theorem zetaAbscissa_le_mul_of_log_le {q q' : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hq' : IsPrimeSeq q') {C : ℝ} (hC : 0 < C)
    (hlog : ∀ n : ℕ, Real.log (q n) ≤ C * Real.log (q' n)) :
    zetaAbscissa (Set.range q') ≤ (C : EReal) * zetaAbscissa (Set.range q) := by
  have hnonneg := zetaAbscissa_nonneg hq.isPrimeSet_range ⟨q 0, 0, rfl⟩
  rcases eq_top_or_lt_top (zetaAbscissa (Set.range q)) with htop | hlt_top
  · rw [htop, EReal.coe_mul_top_of_pos hC]; exact le_top
  · have hne_bot : zetaAbscissa (Set.range q) ≠ ⊥ :=
      fun hbot ↦ EReal.coe_ne_bot (0 : ℝ) (le_antisymm (hbot ▸ hnonneg) bot_le)
    lift zetaAbscissa (Set.range q) to ℝ using ⟨hlt_top.ne, hne_bot⟩ with a ha
    rw [← EReal.coe_mul, zetaAbscissa_def]; refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
    obtain ⟨σ, hlt, hσx⟩ := EReal.exists_between_coe_real hx
    have hCa_lt : C * a < σ := EReal.coe_lt_coe_iff.mp hlt
    have hσ_pos : 0 < σ := (mul_nonneg hC.le (EReal.coe_nonneg.mp hnonneg)).trans_lt hCa_lt
    have habsc : (a : EReal) < ((σ / C : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ hC).mpr (by linarith))
    exact (sInf_le (Set.mem_image_of_mem _
      (summable_integers_rpow_of_log_le hq hq' hC hlog hσ_pos (ha.symm ▸ habsc)))).trans hσx.le

private lemma re_zeta_ofReal_eq_tsum {P : Set ℝ} (hP : IsPrimeSet P) {σ : ℝ}
    (hs : zetaAbscissa P < (σ : EReal)) :
    (zeta P σ).re = ∑' ν : integers P, (ν : ℝ) ^ (-σ) := by
  have hs_re : zetaAbscissa P < ((σ : ℂ).re : EReal) := by simpa using hs
  rw [zeta_eq_tsum hP hs_re]
  have hterm : (fun ν : integers P ↦ ((ν : ℝ) : ℂ) ^ (-(σ : ℂ))) =
      fun ν : integers P ↦ (((ν : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    ext ν; rw [Complex.ofReal_cpow (hP.pos_of_mem_integers ν.property).le, Complex.ofReal_neg]
  rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Real-part inequality `(zeta (Set.range q') σ).re ≤ (zeta (Set.range q) (σ / C)).re` under
$\log q_n \le C \log q'_n$. -/
theorem re_zeta_le_of_log_le {q q' : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hq' : IsPrimeSeq q') {C : ℝ} (hC : 0 < C)
    (hlog : ∀ n : ℕ, Real.log (q n) ≤ C * Real.log (q' n)) {σ : ℝ} (hσ : 0 < σ)
    (habsc : zetaAbscissa (Set.range q) < ((σ / C : ℝ) : EReal)) :
    (zeta (Set.range q') σ).re ≤ (zeta (Set.range q) ((σ / C : ℝ) : ℂ)).re := by
  have hnonneg : (0 : EReal) ≤ zetaAbscissa (Set.range q) :=
    zetaAbscissa_nonneg hq.isPrimeSet_range ⟨q 0, 0, rfl⟩
  have habsc' : zetaAbscissa (Set.range q') < (σ : EReal) := by
    refine (zetaAbscissa_le_mul_of_log_le hq hq' hC hlog).trans_lt ?_
    have hne_bot : zetaAbscissa (Set.range q) ≠ ⊥ :=
      fun hbot ↦ EReal.coe_ne_bot (0 : ℝ) (le_antisymm (hbot ▸ hnonneg) bot_le)
    lift zetaAbscissa (Set.range q) to ℝ using
      ⟨(habsc.trans (EReal.coe_lt_top _)).ne, hne_bot⟩ with a
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
    have := (lt_div_iff₀ hC).mp (EReal.coe_lt_coe_iff.mp habsc)
    linarith
  rw [re_zeta_ofReal_eq_tsum hq'.isPrimeSet_range habsc',
    re_zeta_ofReal_eq_tsum hq.isPrimeSet_range habsc]
  exact tsum_integers_rpow_le_of_log_le hq hq' hC hlog hσ habsc

/-! ### 6. Classical Ordinary-Prime Realization and Single-Prime Witness -/

@[simp]
theorem zetaFreqSeq_ordinaryPrimeSet (n : ℕ) :
    zetaFreqSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty n =
      Real.log ((n : ℝ) + 1) := by
  rw [zetaFreqSeq_def, integerSeq_ordinaryPrimeSet]

/-- **Abscissa of the ordinary-prime Beurling zeta function:**
$\sigma_c(\zeta_{P_{\mathrm{ord}}}) = 1$. -/
@[simp]
theorem zetaAbscissa_ordinaryPrimeSet : zetaAbscissa ordinaryPrimeSet = 1 := by
  apply le_antisymm
  · simpa using zetaAbscissa_le_of_hasPolyGap
      isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty hasPolyGap_ordinaryPrimeSet
  · rw [zetaAbscissa_def]; refine le_sInf ?_; rintro _ ⟨σ, hσ, rfl⟩
    change ((1 : ℝ) : EReal) ≤ (σ : EReal); rw [EReal.coe_le_coe_iff]
    have hseq : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-σ)) :=
      (((integerOrderIsoNat isPrimeSet_ordinaryPrimeSet
        ordinaryPrimeSet_nonempty).toEquiv.summable_iff
        (f := fun ν : integers ordinaryPrimeSet ↦ (ν : ℝ) ^ (-σ))).mpr hσ).congr fun n ↦ by
        simp [RelIso.coe_fn_toEquiv, coe_integerOrderIsoNat_apply]
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) :=
      (summable_nat_add_iff 1).mp (hseq.congr fun n ↦ by push_cast; rfl)
    linarith [Real.summable_nat_rpow.mp hnat]

/-- **Classical realization of the Riemann zeta function:** for $\mathrm{Re}(s) > 1$,
$\zeta_{P_{\mathrm{ord}}}(s) = \zeta(s)$. -/
theorem zeta_ordinaryPrimeSet_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    zeta ordinaryPrimeSet s = riemannZeta s := by
  have habsc : zetaAbscissa ordinaryPrimeSet < (s.re : EReal) := by
    rw [zetaAbscissa_ordinaryPrimeSet]; exact EReal.coe_lt_coe_iff.mpr hs
  rw [zeta_eq_tsum isPrimeSet_ordinaryPrimeSet habsc, zeta_eq_tsum_one_div_nat_add_one_cpow hs,
    ← (integerOrderIsoNat isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty).toEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcoe : (((integerOrderIsoNat isPrimeSet_ordinaryPrimeSet
      ordinaryPrimeSet_nonempty).toEquiv n : ℝ) : ℂ) = (n : ℂ) + 1 := by
    simp [RelIso.coe_fn_toEquiv, coe_integerOrderIsoNat_apply]
  rw [hcoe, Complex.cpow_neg, one_div]

/-- Sharpness witness for `PaperLib.Beurling.zetaAbscissa_nonneg`: a singleton Beurling prime set
$\{p\}$
($p > 1$) has convergence abscissa $\sigma_c(\zeta_{\{p\}}) = 0$. -/
theorem zetaAbscissa_singleton {p : ℝ} (hp : 1 < p) :
    zetaAbscissa ({p} : Set ℝ) = 0 := by
  have hP : IsPrimeSet ({p} : Set ℝ) :=
    ⟨fun q hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hp,
      fun _ ↦ (Set.finite_singleton p).subset Set.inter_subset_left,
      linearIndependent_iff'.mpr fun s g hsum q₀ hq₀ ↦ by
        have hsub : ∀ q : ({p} : Set ℝ), q = q₀ := fun q ↦
          Subtype.ext ((Set.mem_singleton_iff.mp q.property).trans
              (Set.mem_singleton_iff.mp q₀.property).symm)
        have hs_eq : s = {q₀} := Finset.ext fun q ↦
          ⟨fun _ ↦ Finset.mem_singleton.mpr (hsub q),
            fun hq ↦ (Finset.mem_singleton.mp hq) ▸ hq₀⟩
        rw [hs_eq, Finset.sum_singleton, Rat.smul_def, Set.mem_singleton_iff.mp q₀.property] at hsum
        exact Rat.cast_eq_zero.mp (mul_eq_zero.mp hsum |>.resolve_right (Real.log_pos hp).ne')⟩
  have hpow_mem : ∀ x ∈ integers ({p} : Set ℝ), ∃ k : ℕ, p ^ k = x := fun x hx ↦ by
    rw [mem_integers_iff] at hx
    induction hx using Submonoid.closure_induction with
    | mem q hq => exact ⟨1, (pow_one p).trans (Set.mem_singleton_iff.mp hq).symm⟩
    | one => exact ⟨0, pow_zero p⟩
    | mul _ _ _ _ ha hb => obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; exact ⟨m + n, pow_add ..⟩
  let powMap : ℕ → integers ({p} : Set ℝ) :=
    fun k ↦ ⟨p ^ k, Submonoid.pow_mem _ (subset_integers _ (Set.mem_singleton p)) k⟩
  have hpow_inj : Function.Injective powMap := fun m n hmn ↦ by
    have hlog := congrArg (fun ν : integers ({p} : Set ℝ) ↦ Real.log (ν : ℝ)) hmn
    simp only [powMap, Real.log_pow] at hlog
    exact Nat.cast_injective (mul_right_cancel₀ (Real.log_pos hp).ne' hlog)
  let powEquiv : ℕ ≃ integers ({p} : Set ℝ) := Equiv.ofBijective powMap
    ⟨hpow_inj, fun ⟨x, hx⟩ ↦ let ⟨k, hk⟩ := hpow_mem x hx; ⟨k, Subtype.ext hk⟩⟩
  refine le_antisymm ?_ (zetaAbscissa_nonneg hP (Set.singleton_nonempty p))
  rw [zetaAbscissa_def]; refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  obtain ⟨σ, hlt, hσx⟩ := EReal.exists_between_coe_real hx
  have hgeom : Summable (fun k : ℕ ↦ (p ^ (-σ)) ^ k) :=
    summable_geometric_of_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans hp) _).le
      (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_lt_zero.mpr (EReal.coe_lt_coe_iff.mp hlt)))
  have hsum_seq : Summable (fun k : ℕ ↦ (powEquiv k : ℝ) ^ (-σ)) := hgeom.congr fun k ↦ by
    change (p ^ (-σ)) ^ k = (p ^ k) ^ (-σ)
    rw [← Real.rpow_natCast p k, ← Real.rpow_mul (zero_lt_one.trans hp).le, mul_comm,
      Real.rpow_mul (zero_lt_one.trans hp).le, Real.rpow_natCast]
  have hsum := (powEquiv.summable_iff
    (f := fun ν : integers ({p} : Set ℝ) ↦ (ν : ℝ) ^ (-σ))).mp hsum_seq
  exact (sInf_le (Set.mem_image_of_mem _ hsum)).trans hσx.le

end PaperLib.Beurling
