module

public import PaperLib.NumberTheory.Analytic.CenteredRadix.Int
public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import PaperLib.NumberTheory.LSeries.Cahen
public import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi

import PaperLib.Dynamics.Torus.KroneckerContinuous
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Mertens Growth Bounds, Zeta-Zero Simplicity, Gaussian Sums, and Ordinate Independence

Analytic and Diophantine bridge (proved under standard Lean axioms) connecting power-law bounds on
the Mertens function $M(x) = \sum_{1 \le n \le x} \mu(n)$ to the zeros of the Riemann zeta function
$\zeta(s)$, Gaussian-damped oscillatory zero sums (Pintz and Saouter–te Riele), centered modulo-$m$
Diophantine approximants, and the ordinate linear independence conjecture:

1. **Mertens power-law bounds and zero-free half-planes**: any bound $M(x) = O(x^\theta)$ forces
   $\theta \ge 0$, bounds the ordinary and Cahen convergence abscissas of $L(\mu, s)$ by $\theta$,
   analytically continues $\zeta(s) L_{\mathrm{ord}}(\mu, s) = 1$ to
   $\{\mathrm{Re}(s) > \theta, s \ne 1\}$, yields $\mathrm{QRH}(\theta)$, and implies
   `RiemannHypothesis` when $M(x) = O_\varepsilon(x^{1/2 + \varepsilon})$ for all $\varepsilon > 0$.
2. **Square-root bounds, simplicity of nontrivial zeros, and quantitative derivative lower bounds**:
   if $|M(x)| \le C x^{1/2}$ for all $x \ge 1$ ($C \ge 0$), then `RiemannHypothesis` holds and every
   nontrivial zero $\rho$ satisfies $1 \le C \|\rho \zeta'(\rho)\|$ (hence $\zeta'(\rho) \ne 0$);
   in particular, `MertensConjecture` implies `RiemannHypothesis`, simplicity of all nontrivial
   zeros, and $1 \le \|\rho \zeta'(\rho)\|$.
3. **Upper-half-plane zeta zeros, parameters $(\gamma, \alpha, \psi)$, and Gaussian-damped sums**:
   finite height cutoffs `riemannZetaUpperZerosFinset T`, residue parameters `zetaZeroOrdinate`,
   `zetaZeroAlpha`, `zetaZeroPsi`, `zetaZeroDampedAlpha`, the general Gaussian-damped sum
   `mertensGaussianSum` alongside `mertensTrigSum`, `pintzSum`, and `saouterTeRieleSum`, and
   identification with `riemannZetaCriticalLineZero` under `RiemannHypothesis`.
4. **Centered modulo-$m$ representatives and quadratic cosine Diophantine bounds**:
   `Real.centeredMod`, `Real.centeredModTwoPi`, `Int.centeredModZ` (with exact bridge to
   `Int.centeredMod`), uniqueness and distance minimality on $(-m/2, m/2]$, and rigorous quadratic
   lower and upper bounds on `mertensGaussianSum` and `mertensTrigSum`.
5. **Canonical open ordinate linear independence conjecture and Kronecker oscillation**:
   `RiemannZetaOrdinateLinearIndependence`, `HasNoBoundedOrdinateRelation`, equivalence with integer
   relations, concrete $N = 1$ witness, and arbitrarily large $y > Y$ attaining near-extremal
   positive and negative peaks via Kronecker's theorem on the torus.

## Main declarations

- `ArithmeticFunction.nonneg_of_mertens_isBigO_rpow`,
  `ArithmeticFunction.abscissaOfConv_moebius_le_of_mertens_isBigO`,
  `ArithmeticFunction.cahenAbscissa_moebius_le_of_mertens_isBigO`,
  `ArithmeticFunction.riemannZeta_mul_orderedSum_moebius_eq_one_of_mertens_isBigO`,
  `ArithmeticFunction.riemannZeta_ne_zero_of_mertens_isBigO`,
  `ArithmeticFunction.quasiRiemannHypothesis_of_mertens_isBigO`,
  `ArithmeticFunction.riemannHypothesis_of_forall_pos_mertens_isBigO`
- `ArithmeticFunction.riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le`,
  `ArithmeticFunction.riemannHypothesis_and_deriv_ne_zero_of_mertens_isBigO_half`,
  `ArithmeticFunction.MertensConjecture.riemannHypothesis`,
  `ArithmeticFunction.MertensConjecture.one_le_norm_mul_deriv_riemannZeta`,
  `ArithmeticFunction.MertensConjecture.deriv_riemannZeta_ne_zero`
- `ArithmeticFunction.riemannZetaUpperZeros`, `ArithmeticFunction.riemannZetaUpperZerosBelow`,
  `ArithmeticFunction.finite_riemannZetaUpperZerosBelow`,
  `ArithmeticFunction.riemannZetaUpperZerosFinset`,
  `ArithmeticFunction.zetaZeroOrdinate`, `ArithmeticFunction.zetaZeroAlpha`,
  `ArithmeticFunction.zetaZeroPsi`, `ArithmeticFunction.zetaZeroDampedAlpha`,
  `ArithmeticFunction.zetaZeroAlpha_mul_cos_eq_re`,
  `ArithmeticFunction.mertensGaussianSum`, `ArithmeticFunction.mertensTrigSum`,
  `ArithmeticFunction.pintzSum`, `ArithmeticFunction.saouterTeRieleSum`,
  `ArithmeticFunction.riemannZetaUpperZerosBelow_eq_image_of_riemannHypothesis`
- `Real.centeredMod`, `Real.centeredModTwoPi`, `Int.centeredModZ`, `Int.centeredModZ_natCast`,
  `Real.one_sub_centeredModTwoPi_sq_div_two_le_cos`,
  `Real.cos_le_neg_one_sub_centeredModTwoPi_sub_pi_sq_div_two`,
  `ArithmeticFunction.le_mertensGaussianSum`, `ArithmeticFunction.mertensGaussianSum_le`,
  `ArithmeticFunction.le_mertensTrigSum`, `ArithmeticFunction.mertensTrigSum_le`
- `ArithmeticFunction.RiemannZetaOrdinateLinearIndependence`,
  `ArithmeticFunction.HasNoBoundedOrdinateRelation`,
  `ArithmeticFunction.riemannZetaOrdinateLinearIndependence_iff_forall_int`,
  `ArithmeticFunction.RiemannZetaOrdinateLinearIndependence.hasNoBoundedOrdinateRelation`,
  `ArithmeticFunction.hasNoBoundedOrdinateRelation_one`,
  `ArithmeticFunction.exists_gt_two_mul_sum_cos_gt_and_lt`,
  `ArithmeticFunction.exists_gt_mertensGaussianSum_gt_and_lt`

## References

* Seungki Kim, Phong Q. Nguyen, *On counterexamples to the Mertens conjecture*, arXiv:2502.21021
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Set
open scoped Topology Asymptotics
open PaperLib.ArithmeticFunction

/-! ### 1. Growth of `mertens`, Ordinary Convergence of `L(μ, s)`, and Zero-Free Half-Planes -/

namespace ArithmeticFunction

/-- Any power-law upper bound $M(x) = O(x^\theta)$ as $x \to \infty$ forces $\theta \ge 0$, since
$M(p) - M(p - 1) = \mu(p) = -1$ at every prime $p$. -/
theorem nonneg_of_mertens_isBigO_rpow {θ : ℝ}
    (h : mertens =O[atTop] fun x : ℝ ↦ x ^ θ) : 0 ≤ θ := by
  by_contra! hθ
  have h0 : Tendsto (fun x : ℝ ↦ x ^ θ) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hθ)
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp (h.trans_tendsto h0) (1 / 2) (by positivity)
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max 2 (⌈max X 0⌉₊ + 2))
  have hp2 : 2 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hpX : X ≤ ((p - 1 : ℕ) : ℝ) := by
    have hceil : ⌈max X 0⌉₊ + 1 ≤ p - 1 := by omega
    calc X ≤ max X 0 := le_max_left _ _
      _ ≤ (⌈max X 0⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((⌈max X 0⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      _ ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hceil
  have h1 : |mertens (p : ℝ)| < 1 / 2 := by
    simpa [Real.dist_eq] using hX (p : ℝ) (hpX.trans (by exact_mod_cast Nat.sub_le p 1))
  have h2 : |mertens ((p - 1 : ℕ) : ℝ)| < 1 / 2 := by
    simpa [Real.dist_eq] using hX ((p - 1 : ℕ) : ℝ) hpX
  have hdiff : mertens (p : ℝ) - mertens ((p - 1 : ℕ) : ℝ) = -1 := by
    have hpsucc : (p - 1) + 1 = p := Nat.sub_add_cancel (by omega)
    rw [mertens_natCast, mertens_natCast, ← hpsucc, mertensNat_succ, hpsucc,
      moebius_apply_prime hp]
    push_cast; ring
  have habs : |mertens (p : ℝ) - mertens ((p - 1 : ℕ) : ℝ)| < 1 :=
    (abs_sub _ _).trans_lt (by linarith)
  rw [hdiff] at habs; norm_num at habs

private lemma sum_Icc_moebius_complex (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (moebius k : ℂ)) = (mertens (N : ℝ) : ℂ) := by
  rw [mertens_natCast, mertensNat_def]; push_cast; rfl

private lemma isPreconnected_re_gt_ne_one (θ : ℝ) :
    IsPreconnected {z : ℂ | θ < z.re ∧ z ≠ 1} := by
  rcases le_or_gt 1 θ with hθ | hθ
  · have heq : {z : ℂ | θ < z.re ∧ z ≠ 1} = {z : ℂ | θ < z.re} := by
      ext z; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      rintro hz rfl; simp only [one_re] at hz; linarith
    rw [heq]; exact (convex_halfSpace_re_gt θ).isPreconnected
  · let A : Set ℂ := {z : ℂ | θ < z.re} ∩ {z : ℂ | 0 < z.im}
    let B : Set ℂ := {z : ℂ | 1 < z.re}
    let C : Set ℂ := {z : ℂ | θ < z.re} ∩ {z : ℂ | z.im < 0}
    let D : Set ℂ := {z : ℂ | θ < z.re} ∩ {z : ℂ | z.re < 1}
    have hA : IsPreconnected A :=
      ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hB : IsPreconnected B := (convex_halfSpace_re_gt 1).isPreconnected
    have hC : IsPreconnected C :=
      ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hD : IsPreconnected D :=
      ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_re_lt 1)).isPreconnected
    have hAB : IsPreconnected (A ∪ B) :=
      hA.union' ⟨2 + I, ⟨by simp; linarith, by simp⟩, by simp [B]⟩ hB
    have hABC : IsPreconnected (A ∪ B ∪ C) :=
      hAB.union' ⟨2 - I, Or.inr (by simp [B]), ⟨by simp; linarith, by simp⟩⟩ hC
    have hABCD : IsPreconnected (A ∪ B ∪ C ∪ D) :=
      hABC.union' ⟨(((θ + 1) / 2 : ℝ) : ℂ) + I,
        Or.inl (Or.inl ⟨by simp; linarith, by simp⟩),
        ⟨by simp; linarith, by simp; linarith⟩⟩ hD
    have heq : A ∪ B ∪ C ∪ D = {z : ℂ | θ < z.re ∧ z ≠ 1} := by
      ext z; simp only [A, B, C, D, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro (((⟨h1, h2⟩ | h1) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact ⟨h1, fun h ↦ by simp [h] at h2⟩
        · exact ⟨hθ.trans h1, fun h ↦ by simp [h] at h1⟩
        · exact ⟨h1, fun h ↦ by simp [h] at h2⟩
        · exact ⟨h1, fun h ↦ by simp [h] at h2⟩
      · rintro ⟨hzθ, hzne⟩
        rcases lt_trichotomy z.im 0 with him | him | him
        · exact Or.inl (Or.inr ⟨hzθ, him⟩)
        · rcases lt_trichotomy z.re 1 with hre | hre | hre
          · exact Or.inr ⟨hzθ, hre⟩
          · exact absurd (Complex.ext (by simpa using hre) (by simpa using him)) hzne
          · exact Or.inl (Or.inl (Or.inr hre))
        · exact Or.inl (Or.inl (Or.inl ⟨hzθ, him⟩))
    rwa [← heq]

/-- If $M(x) = O(x^\theta)$ as $x \to \infty$, then the Cahen abscissa of the Möbius Dirichlet
series $L(\mu, s) = \sum_{n \ge 1} \mu(n) n^{-s}$ is at most $\theta$. -/
theorem cahenAbscissa_moebius_le_of_mertens_isBigO {θ : ℝ}
    (h : mertens =O[atTop] fun x : ℝ ↦ x ^ θ) :
    LSeries.cahenAbscissa (fun n ↦ (moebius n : ℂ)) ≤ (θ : EReal) := by
  have hθ : 0 ≤ θ := nonneg_of_mertens_isBigO_rpow h
  obtain ⟨C, hC⟩ := (h.comp_tendsto tendsto_natCast_atTop_atTop).bound
  have hO : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (moebius k : ℂ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ θ :=
    Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun N hN ↦ by
      rwa [sum_Icc_moebius_complex, Complex.norm_real]⟩
  calc LSeries.cahenAbscissa (fun n ↦ (moebius n : ℂ))
      ≤ max 0 (LSeries.cahenAbscissa (fun n ↦ (moebius n : ℂ))) := le_max_right _ _
    _ = max 0 (TauCeti.LSeries.abscissaOfConv (fun n ↦ (moebius n : ℂ))) :=
        (TauCeti.LSeries.max_zero_abscissaOfConv_eq_max_zero_cahenAbscissa _).symm
    _ ≤ (θ : EReal) :=
        max_le (by exact_mod_cast hθ) (TauCeti.LSeries.abscissaOfConv_le_of_sum_isBigO hO)

/-- If $M(x) = O(x^\theta)$ as $x \to \infty$, then the abscissa of ordinary convergence of the
Möbius Dirichlet series $L(\mu, s) = \sum_{n \ge 1} \mu(n) n^{-s}$ is at most $\theta$. -/
theorem abscissaOfConv_moebius_le_of_mertens_isBigO {θ : ℝ}
    (h : mertens =O[atTop] fun x : ℝ ↦ x ^ θ) :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ (moebius n : ℂ)) ≤ (θ : EReal) :=
  (TauCeti.LSeries.abscissaOfConv_le_cahenAbscissa _).trans
    (cahenAbscissa_moebius_le_of_mertens_isBigO h)

open scoped LSeries.notation in
/-- **Analytic Dirichlet-series inversion for $\zeta(s)$ under $M(x) = O(x^\theta)$**: on the
punctured open half-plane $\{\mathrm{Re}(s) > \theta, s \ne 1\}$, the ordered Dirichlet series
$L_{\mathrm{ord}}(\mu, s)$ is the multiplicative inverse of $\zeta(s)$. -/
theorem riemannZeta_mul_orderedSum_moebius_eq_one_of_mertens_isBigO {θ : ℝ}
    (h : mertens =O[atTop] fun x : ℝ ↦ x ^ θ) {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * LSeries.orderedSum (fun n ↦ (moebius n : ℂ)) s = 1 := by
  set f : ℕ → ℂ := fun n ↦ (moebius n : ℂ)
  have habs : TauCeti.LSeries.abscissaOfConv f ≤ (θ : EReal) :=
    abscissaOfConv_moebius_le_of_mertens_isBigO h
  let U : Set ℂ := {z : ℂ | θ < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_riemannZeta hz.2).differentiableWithinAt) hU_open
  have hf_an : AnalyticOnNhd ℂ (LSeries.orderedSum f) U :=
    (LSeries.analyticOnNhd_orderedSum f).mono fun z hz ↦
      lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hz.1)
  let z₀ : ℂ := ((max θ 1 + 1 : ℝ) : ℂ)
  have hz₀U : z₀ ∈ U := by
    refine ⟨by simp [z₀]; linarith [le_max_left θ 1], fun h1 ↦ ?_⟩
    have hre := congrArg Complex.re h1; simp [z₀] at hre; linarith [le_max_right θ 1]
  have hev : (fun z ↦ riemannZeta z * LSeries.orderedSum f z) =ᶠ[𝓝 z₀] fun _ ↦ (1 : ℂ) := by
    have hopen : IsOpen {z : ℂ | max θ 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hz₀_gt : max θ 1 < z₀.re := by simp [z₀]
    filter_upwards [hopen.mem_nhds hz₀_gt] with z hz
    have hz1 : 1 < z.re := lt_of_le_of_lt (le_max_right θ 1) hz
    have hf_eq : f = ↗moebius := rfl
    have hsum : LSeriesSummable f z := by
      rw [hf_eq]; exact LSeriesSummable_moebius_iff.mpr hz1
    rw [hsum.orderedSum_eq_LSeries, ← LSeries_one_eq_riemannZeta hz1, hf_eq]
    exact LSeries_one_mul_Lseries_moebius hz1
  exact (hζ_an.mul hf_an).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (isPreconnected_re_gt_ne_one θ) hz₀U hev ⟨hs, hs1⟩

/-- **Zero-free half-plane from $M(x) = O(x^\theta)$**: if $M(x) = O(x^\theta)$ as $x \to \infty$,
then $\zeta(s) \ne 0$ for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \theta$ and $s \ne 1$. -/
theorem riemannZeta_ne_zero_of_mertens_isBigO {θ : ℝ}
    (h : mertens =O[atTop] fun x : ℝ ↦ x ^ θ) {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := fun h0 ↦ by
  have h1 := riemannZeta_mul_orderedSum_moebius_eq_one_of_mertens_isBigO h hs hs1
  simp [h0] at h1

/-- If $M(x) = O(x^\theta)$ as $x \to \infty$, then the quasi-Riemann hypothesis
`QuasiRiemannHypothesis θ` holds. -/
theorem quasiRiemannHypothesis_of_mertens_isBigO {θ : ℝ}
    (h : mertens =O[atTop] fun x : ℝ ↦ x ^ θ) : QuasiRiemannHypothesis θ := by
  rw [quasiRiemannHypothesis_iff]
  intro s _ hs1 hζ
  by_contra! hgt
  exact riemannZeta_ne_zero_of_mertens_isBigO h hgt (fun heq ↦ by simp [heq] at hs1) hζ

/-- **Classical equivalence (Mertens direction)**: if $M(x) = O_\varepsilon(x^{1/2 + \varepsilon})$
as $x \to \infty$ for every $\varepsilon > 0$, then `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_forall_pos_mertens_isBigO
    (h : ∀ ε : ℝ, 0 < ε → mertens =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  rw [← quasiRiemannHypothesis_half_iff, quasiRiemannHypothesis_iff]
  intro s hs0 hs1 hζ
  by_contra! hgt
  have hε : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hle := (quasiRiemannHypothesis_of_mertens_isBigO (h ((s.re - 1 / 2) / 2) hε)).re_le
    hs0 hs1 hζ
  linarith

/-! ### 2. Square-Root Bounds, Simplicity of Zeta Zeros, and Quantitative Derivative Lower Bound -/

private lemma sum_Icc_moebius_term_abel (s : ℂ) :
    ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, LSeries.term (fun k ↦ (moebius k : ℂ)) s n) =
        (mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s) +
          ∑ n ∈ Finset.Ico 1 N,
            (mertens (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  intro N hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    rw [show Finset.Icc 1 1 = {1} from rfl, show Finset.Ico 1 1 = ∅ from rfl,
      Finset.sum_singleton, Finset.sum_empty, add_zero, LSeries.term_of_ne_zero one_ne_zero,
      Nat.zero_add]
    simp [mertens_one, cpow_neg]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hIcc : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih hm1, Finset.sum_Ico_succ_top hm1,
      LSeries.term_of_ne_zero (by omega)]
    have hmert : (mertens ((m + 1 + 1 : ℕ) : ℝ) : ℂ) =
        (mertens ((m + 1 : ℕ) : ℝ) : ℂ) + (moebius (m + 1 + 1) : ℂ) := by
      rw [mertens_natCast, mertens_natCast, mertensNat_succ]; push_cast; ring
    rw [hmert, div_eq_mul_inv, ← cpow_neg]; ring

private lemma norm_cpow_neg_sub_succ_integral_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-s.re - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hs_ne : -s ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hmem_pos : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), 0 < t := fun t ht ↦ by
    rw [uIcc_of_le hle] at ht; exact lt_of_lt_of_le hn_pos ht.1
  have hderiv : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t :=
    fun t ht ↦ hasDerivAt_ofReal_cpow_const (hmem_pos t ht).ne' hs_ne
  have hcont : ContinuousOn (fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1))
      (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun t ht ↦
    (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
      (Or.inr (hmem_pos t ht).ne'))).continuousWithinAt
  have hcont_r : ContinuousOn (fun t : ℝ ↦ ‖s‖ * t ^ (-s.re - 1))
      (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun t ht ↦
    (continuousAt_const.mul (Real.continuousAt_rpow_const t (-s.re - 1)
      (Or.inl (hmem_pos t ht).ne'))).continuousWithinAt
  have hftc : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), -s * (t : ℂ) ^ (-s - 1)) =
      ((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) ^ (-s) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [show (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s) =
      -(((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) ^ (-s)) by ring,
    ← hftc, norm_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ hcont_r.intervalIntegrable
  filter_upwards with t ht
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hn_pos ht.1.le)]
  simp

private lemma norm_orderedSum_moebius_le_of_abs_mertens_le {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ (1 / 2 : ℝ))
    {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : s.re = 1 / 2 + δ) :
    ‖LSeries.orderedSum (fun n ↦ (moebius n : ℂ)) s‖ ≤ C * ‖s‖ / δ := by
  set f : ℕ → ℂ := fun n ↦ (moebius n : ℂ)
  have hs_pos : 0 < s.re := by linarith
  have hO_mert : mertens =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
    exact hM x hx
  have hconv : TauCeti.LSeriesConverges f s :=
    TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
      (lt_of_le_of_lt (abscissaOfConv_moebius_le_of_mertens_isBigO hO_mert)
        (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have htend_lhs : Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N, LSeries.term f s n‖)
      atTop (𝓝 ‖LSeries.orderedSum f s‖) :=
    (hconv.tendsto_sum_term_orderedSum.norm.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
      simp [LSeries.sum_Icc_one_term_eq_sum_range_succ]
  have htend_rhs : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-δ) + C * ‖s‖ / δ)
      atTop (𝓝 (C * ‖s‖ / δ)) := by
    have h0 := (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa using (h0.const_mul C).add_const (C * ‖s‖ / δ)
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  dsimp only [f]
  rw [sum_Icc_moebius_term_abel s N hN]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm1 : ‖(mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s)‖ ≤ C * (N : ℝ) ^ (-δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hN, neg_re, hs]
    calc |mertens (N : ℝ)| * (N : ℝ) ^ (-(1 / 2 + δ))
        ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 + δ)) :=
          mul_le_mul_of_nonneg_right (hM (N : ℝ) (by exact_mod_cast hN))
            (Real.rpow_nonneg hN_pos.le _)
      _ = C * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 + δ))) := by ring
      _ = C * (N : ℝ) ^ (-δ) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hstep : ∀ n ∈ Finset.Ico 1 N,
      ‖(mertens (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        C * ‖s‖ / δ * ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hmem_pos : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), 0 < t := fun t ht ↦ by
      rw [uIcc_of_le hle] at ht; exact lt_of_lt_of_le hn_pos ht.1
    have hint_le : (n : ℝ) ^ (1 / 2 : ℝ) *
        (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-s.re - 1)) ≤
        ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ := by
      rw [← intervalIntegral.integral_const_mul]
      have hcont1 : ContinuousOn (fun t : ℝ ↦ (n : ℝ) ^ (1 / 2 : ℝ) * t ^ (-s.re - 1))
          (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun t ht ↦
        (continuousAt_const.mul (Real.continuousAt_rpow_const t (-s.re - 1)
          (Or.inl (hmem_pos t ht).ne'))).continuousWithinAt
      have hcont2 : ContinuousOn (fun t : ℝ ↦ t ^ (-δ - 1))
          (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun t ht ↦
        (Real.continuousAt_rpow_const t (-δ - 1) (Or.inl (hmem_pos t ht).ne')).continuousWithinAt
      have hmono : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (n : ℝ) ^ (1 / 2 : ℝ) * t ^ (-s.re - 1)) ≤
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-δ - 1) := by
        refine intervalIntegral.integral_mono_on hle hcont1.intervalIntegrable
          hcont2.intervalIntegrable fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
        calc (n : ℝ) ^ (1 / 2 : ℝ) * t ^ (-s.re - 1)
            ≤ t ^ (1 / 2 : ℝ) * t ^ (-s.re - 1) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn_pos.le ht.1 (by positivity))
                (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ (1 / 2 + (-s.re - 1)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (-δ - 1) := by rw [hs]; congr 1; ring
      have hd : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ ↦ -(x ^ (-δ) / δ)) (t ^ (-δ - 1)) t := fun t ht ↦ by
        have h1 :=
          ((Real.hasDerivAt_rpow_const (p := -δ) (Or.inl (hmem_pos t ht).ne')).div_const δ).neg
        exact h1.congr_deriv (by field_simp [hδ.ne'])
      have hftc_r : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-δ - 1)) =
          ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont2.intervalIntegrable]; ring
      exact hmono.trans_eq hftc_r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |mertens (n : ℝ)| * ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (C * (n : ℝ) ^ (1 / 2 : ℝ)) *
            (‖s‖ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-s.re - 1)) :=
          mul_le_mul (hM (n : ℝ) (by exact_mod_cast hn1))
            (norm_cpow_neg_sub_succ_integral_le hs_pos n hn1)
            (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hn_pos.le _))
      _ = C * ‖s‖ * ((n : ℝ) ^ (1 / 2 : ℝ) *
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-s.re - 1)) := by ring
      _ ≤ C * ‖s‖ * (((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ) :=
          mul_le_mul_of_nonneg_left hint_le (mul_nonneg hC (norm_nonneg _))
      _ = C * ‖s‖ / δ * ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) := by ring
  have hterm2 : ‖∑ n ∈ Finset.Ico 1 N,
      (mertens (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤ C * ‖s‖ / δ := by
    calc ‖∑ n ∈ Finset.Ico 1 N,
            (mertens (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ n ∈ Finset.Ico 1 N,
            C * ‖s‖ / δ * ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hstep)
      _ = C * ‖s‖ / δ * (1 - (N : ℝ) ^ (-δ)) := by
          rw [← Finset.mul_sum]
          have htele := Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ (-δ)) hN
          have hneg : (∑ n ∈ Finset.Ico 1 N, ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ))) =
              -(∑ n ∈ Finset.Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ (-δ) - (n : ℝ) ^ (-δ))) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hneg, htele, Nat.cast_one, Real.one_rpow]; ring
      _ ≤ C * ‖s‖ / δ := by
          have hnn : 0 ≤ C * ‖s‖ / δ := div_nonneg (mul_nonneg hC (norm_nonneg _)) hδ.le
          nlinarith [Real.rpow_nonneg hN_pos.le (-δ)]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Quantitative simplicity and derivative bound from $|M(x)| \le C x^{1/2}$**: if $0 \le C$ and
$|M(x)| \le C x^{1/2}$ for all $x \ge 1$, then `RiemannHypothesis` holds, and every nontrivial zero
$\rho$ of $\zeta(s)$ ($0 < \mathrm{Re}(\rho) < 1$) satisfies $1 \le C \|\rho \zeta'(\rho)\|$ and
$\zeta'(\rho) \ne 0$. -/
theorem riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ (1 / 2 : ℝ)) :
    RiemannHypothesis ∧
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 →
        1 ≤ C * ‖ρ * deriv riemannZeta ρ‖ ∧ deriv riemannZeta ρ ≠ 0 := by
  have hO_half : mertens =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
    exact hM x hx
  have hRH : RiemannHypothesis := by
    refine riemannHypothesis_of_forall_pos_mertens_isBigO fun ε hε ↦ hO_half.trans ?_
    refine Asymptotics.isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  refine ⟨hRH, fun ρ h0 h1 hζ ↦ ?_⟩
  have hρ_re : ρ.re = 1 / 2 := (riemannHypothesis_iff_strip.mp hRH) ρ h0 h1 hζ
  have hρ_ne1 : ρ ≠ 1 := fun heq ↦ by simp [heq] at h1
  have hderiv_ζ0 : HasDerivAt riemannZeta (deriv riemannZeta ρ) (ρ + ((0 : ℝ) : ℂ)) := by
    simpa using (differentiableAt_riemannZeta hρ_ne1).hasDerivAt
  have hslope : Tendsto (fun δ : ℝ ↦ (riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv riemannZeta ρ)) := by
    have hline : HasDerivAt (fun z : ℂ ↦ ρ + z) 1 ((0 : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).const_add ρ
    have hd_comp : HasDerivAt (fun δ : ℝ ↦ riemannZeta (ρ + (δ : ℂ))) (deriv riemannZeta ρ) 0 := by
      simpa using (hderiv_ζ0.comp ((0 : ℝ) : ℂ) hline).comp_ofReal
    refine ((hasDerivAt_iff_tendsto_slope.mp hd_comp).mono_left
      (nhdsWithin_mono _ fun _ hδ ↦ ne_of_gt hδ)).congr fun δ ↦ ?_
    simp [slope_def_module, div_eq_inv_mul]
  have htend_prod : Tendsto
      (fun δ : ℝ ↦ C * ‖ρ + (δ : ℂ)‖ * ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (C * ‖ρ * deriv riemannZeta ρ‖)) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ C * ‖ρ + (δ : ℂ)‖) 0 := by fun_prop
    simpa [norm_mul, mul_assoc] using
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hslope.norm
  have hle_one : 1 ≤ C * ‖ρ * deriv riemannZeta ρ‖ := by
    refine ge_of_tendsto htend_prod (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with δ hδ_lt hδ_pos
    have hδ0 : 0 < δ := hδ_pos
    have hs_re : (ρ + (δ : ℂ)).re = 1 / 2 + δ := by simp [hρ_re]
    have hs_ne1 : ρ + (δ : ℂ) ≠ 1 := fun heq ↦ by
      have hre := congrArg Complex.re heq; rw [hs_re, one_re] at hre; linarith
    have hinv := riemannZeta_mul_orderedSum_moebius_eq_one_of_mertens_isBigO hO_half
      (by rw [hs_re]; linarith) hs_ne1
    have hord_le := norm_orderedSum_moebius_le_of_abs_mertens_le hC hM hδ0 hs_re
    calc (1 : ℝ) = ‖riemannZeta (ρ + (δ : ℂ)) *
            LSeries.orderedSum (fun n ↦ (moebius n : ℂ)) (ρ + (δ : ℂ))‖ := by rw [hinv, norm_one]
      _ = ‖riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ‖ *
            ‖LSeries.orderedSum (fun n ↦ (moebius n : ℂ)) (ρ + (δ : ℂ))‖ := by
          rw [hζ, sub_zero, norm_mul]
      _ ≤ ‖riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ‖ * (C * ‖ρ + (δ : ℂ)‖ / δ) :=
          mul_le_mul_of_nonneg_left hord_le (norm_nonneg _)
      _ = C * ‖ρ + (δ : ℂ)‖ * ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]; ring
  refine ⟨hle_one, fun hd0 ↦ ?_⟩
  rw [hd0, mul_zero, norm_zero, mul_zero] at hle_one; linarith

/-- **Asymptotic $O(x^{1/2})$ form**: if $M(x) = O(x^{1/2})$ as $x \to \infty$, then
`RiemannHypothesis` holds and all nontrivial zeros of $\zeta(s)$ are simple ($\zeta'(\rho) \ne 0$).
-/
theorem riemannHypothesis_and_deriv_ne_zero_of_mertens_isBigO_half
    (h : mertens =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :
    RiemannHypothesis ∧
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := h.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC₀
  obtain ⟨X₀, hX₀⟩ := hC₀
  set B : ℝ := max 1 X₀
  set C : ℝ := max C₀ B
  have hC : 0 ≤ C := le_trans hC₀_pos.le (le_max_left _ _)
  have hM : ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ (1 / 2 : ℝ) := fun x hx ↦ by
    rcases le_or_gt B x with hBx | hBx
    · have h1 := hX₀ x (le_trans (le_max_right _ _) hBx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (zero_le_one.trans hx) _))
    · calc |mertens x| ≤ x := abs_mertens_le (zero_le_one.trans hx)
        _ ≤ B * 1 := by linarith
        _ ≤ C * x ^ (1 / 2 : ℝ) := mul_le_mul (le_max_right _ _)
            (Real.one_le_rpow hx (by positivity)) zero_le_one hC
  have hmain := riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le hC hM
  exact ⟨hmain.1, fun ρ h0 h1 hζ ↦ (hmain.2 ρ h0 h1 hζ).2⟩

private lemma MertensConjecture.abs_mertens_le_sqrt (hM : MertensConjecture) {x : ℝ}
    (hx : 1 ≤ x) : |mertens x| ≤ 1 * x ^ (1 / 2 : ℝ) := by
  rw [one_mul]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [mertens_one]
  · exact (mertensConjecture_iff.mp hM x hlt).le

/-- **Mertens implies `RiemannHypothesis`**: if `MertensConjecture` holds, then `RiemannHypothesis`
holds. -/
theorem MertensConjecture.riemannHypothesis (hM : MertensConjecture) : RiemannHypothesis :=
  (riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le zero_le_one
    fun _ hx ↦ MertensConjecture.abs_mertens_le_sqrt hM hx).1

/-- **Quantitative residue bound under `MertensConjecture`**: every nontrivial zero $\rho$ of
$\zeta(s)$ satisfies $1 \le \|\rho \zeta'(\rho)\|$. -/
theorem MertensConjecture.one_le_norm_mul_deriv_riemannZeta (hM : MertensConjecture) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hζ : riemannZeta ρ = 0) :
    1 ≤ ‖ρ * deriv riemannZeta ρ‖ := by
  have h := (riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le zero_le_one
    fun _ hx ↦ MertensConjecture.abs_mertens_le_sqrt hM hx).2 ρ h0 h1 hζ
  simpa using h.1

/-- **Simplicity of nontrivial zeta zeros under `MertensConjecture`**: every nontrivial zero $\rho$
of $\zeta(s)$ satisfies $\zeta'(\rho) \ne 0$. -/
theorem MertensConjecture.deriv_riemannZeta_ne_zero (hM : MertensConjecture) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hζ : riemannZeta ρ = 0) :
    deriv riemannZeta ρ ≠ 0 :=
  ((riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le zero_le_one
    fun _ hx ↦ MertensConjecture.abs_mertens_le_sqrt hM hx).2 ρ h0 h1 hζ).2

/-! ### 3. Upper-Half-Plane Zeta Zeros, Parameters `(γ, α, ψ)`, and Gaussian-Damped Sums -/

/-- The set of nontrivial zeros $\rho$ of $\zeta(s)$ in the open critical strip
$0 < \mathrm{Re}(\rho) < 1$ with strictly positive imaginary part $\mathrm{Im}(\rho) > 0$. -/
@[expose] def riemannZetaUpperZeros : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ riemannZeta ρ = 0}

/-- Definitional equality for `ArithmeticFunction.riemannZetaUpperZeros`. -/
theorem riemannZetaUpperZeros_def :
    riemannZetaUpperZeros = {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ riemannZeta ρ = 0} := rfl

@[simp, grind =]
theorem mem_riemannZetaUpperZeros {ρ : ℂ} :
    ρ ∈ riemannZetaUpperZeros ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ riemannZeta ρ = 0 := Iff.rfl

/-- The set of upper-half-plane nontrivial zeros of $\zeta(s)$ of height $\mathrm{Im}(\rho) < T$. -/
@[expose] def riemannZetaUpperZerosBelow (T : ℝ) : Set ℂ :=
  {ρ ∈ riemannZetaUpperZeros | ρ.im < T}

/-- Definitional equality for `ArithmeticFunction.riemannZetaUpperZerosBelow`. -/
theorem riemannZetaUpperZerosBelow_def (T : ℝ) :
    riemannZetaUpperZerosBelow T = {ρ ∈ riemannZetaUpperZeros | ρ.im < T} := rfl

@[simp, grind =]
theorem mem_riemannZetaUpperZerosBelow {T : ℝ} {ρ : ℂ} :
    ρ ∈ riemannZetaUpperZerosBelow T ↔
      (0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ riemannZeta ρ = 0) ∧ ρ.im < T := Iff.rfl

/-- For every real height cutoff $T$, there are only finitely many nontrivial zeros of $\zeta(s)$
in the critical strip with $0 < \mathrm{Im}(\rho) < T$. -/
theorem finite_riemannZetaUpperZerosBelow (T : ℝ) :
    (riemannZetaUpperZerosBelow T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + max 0 T)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨⟨hre0, hre1, him0, hζ⟩, himT⟩
  refine ⟨?_, hζ⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have habs_re : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, hre1.le⟩
  have habs_im : |ρ.im| ≤ max 0 T :=
    abs_le.mpr ⟨by linarith [le_max_left 0 T], himT.le.trans (le_max_right 0 T)⟩
  exact (Complex.norm_le_abs_re_add_abs_im ρ).trans (add_le_add habs_re habs_im)

/-- Finite set of upper-half-plane nontrivial zeros of $\zeta(s)$ of height $< T$. -/
@[expose] noncomputable def riemannZetaUpperZerosFinset (T : ℝ) : Finset ℂ :=
  (finite_riemannZetaUpperZerosBelow T).toFinset

/-- Definitional equality for `ArithmeticFunction.riemannZetaUpperZerosFinset`. -/
theorem riemannZetaUpperZerosFinset_def (T : ℝ) :
    riemannZetaUpperZerosFinset T = (finite_riemannZetaUpperZerosBelow T).toFinset := rfl

@[simp, grind =]
theorem mem_riemannZetaUpperZerosFinset {T : ℝ} {ρ : ℂ} :
    ρ ∈ riemannZetaUpperZerosFinset T ↔ ρ ∈ riemannZetaUpperZerosBelow T :=
  (finite_riemannZetaUpperZerosBelow T).mem_toFinset

/-- When $T \le 0$, `riemannZetaUpperZerosFinset T` is empty. -/
theorem riemannZetaUpperZerosFinset_eq_empty_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    riemannZetaUpperZerosFinset T = ∅ := by
  ext ρ
  simp only [mem_riemannZetaUpperZerosFinset, mem_riemannZetaUpperZerosBelow,
    Finset.notMem_empty, iff_false, not_and]
  intro hρ himT; linarith [hρ.2.2.1]

/-- The ordinate $\gamma = \mathrm{Im}(\rho)$ of a complex point $\rho$. -/
@[expose] def zetaZeroOrdinate (ρ : ℂ) : ℝ := ρ.im

/-- Definitional equality for `ArithmeticFunction.zetaZeroOrdinate`. -/
theorem zetaZeroOrdinate_def (ρ : ℂ) : zetaZeroOrdinate ρ = ρ.im := rfl

/-- The reciprocal residue modulus $\alpha = \|\rho \zeta'(\rho)\|^{-1}$ associated to a zero $\rho$
of $\zeta(s)$ (equal to $0$ if $\rho \zeta'(\rho) = 0$). -/
@[expose] noncomputable def zetaZeroAlpha (ρ : ℂ) : ℝ := ‖ρ * deriv riemannZeta ρ‖⁻¹

/-- Definitional equality for `ArithmeticFunction.zetaZeroAlpha`. -/
theorem zetaZeroAlpha_def (ρ : ℂ) : zetaZeroAlpha ρ = ‖ρ * deriv riemannZeta ρ‖⁻¹ := rfl

/-- `zetaZeroAlpha ρ` is always nonnegative. -/
theorem zetaZeroAlpha_nonneg (ρ : ℂ) : 0 ≤ zetaZeroAlpha ρ := inv_nonneg.mpr (norm_nonneg _)

/-- The phase $\psi = \mathrm{arg}(\rho \zeta'(\rho)) \in (-\pi, \pi]$ associated to $\rho$. -/
@[expose] noncomputable def zetaZeroPsi (ρ : ℂ) : ℝ := Complex.arg (ρ * deriv riemannZeta ρ)

/-- Definitional equality for `ArithmeticFunction.zetaZeroPsi`. -/
theorem zetaZeroPsi_def (ρ : ℂ) : zetaZeroPsi ρ = Complex.arg (ρ * deriv riemannZeta ρ) := rfl

/-- Gaussian-damped weight $\alpha^* = \alpha \exp(-k \gamma^2)$ at damping parameter
$k \in \mathbb{R}$. -/
@[expose] noncomputable def zetaZeroDampedAlpha (k : ℝ) (ρ : ℂ) : ℝ :=
  zetaZeroAlpha ρ * Real.exp (-k * ρ.im ^ 2)

/-- Definitional equality for `ArithmeticFunction.zetaZeroDampedAlpha`. -/
theorem zetaZeroDampedAlpha_def (k : ℝ) (ρ : ℂ) :
    zetaZeroDampedAlpha k ρ = zetaZeroAlpha ρ * Real.exp (-k * ρ.im ^ 2) := rfl

@[simp, grind =]
theorem zetaZeroDampedAlpha_zero (ρ : ℂ) : zetaZeroDampedAlpha 0 ρ = zetaZeroAlpha ρ := by
  simp [zetaZeroDampedAlpha_def]

/-- `zetaZeroDampedAlpha k ρ` is always nonnegative. -/
theorem zetaZeroDampedAlpha_nonneg (k : ℝ) (ρ : ℂ) : 0 ≤ zetaZeroDampedAlpha k ρ :=
  mul_nonneg (zetaZeroAlpha_nonneg ρ) (Real.exp_pos _).le

/-- Exact polar-form identity
$\alpha \cos(\gamma y - \psi) = \mathrm{Re}(e^{i \gamma y} / (\rho \zeta'(\rho)))$, valid
unconditionally for all $\rho \in \mathbb{C}$ and $y \in \mathbb{R}$ (including when
$\rho \zeta'(\rho) = 0$, where both sides vanish). -/
theorem zetaZeroAlpha_mul_cos_eq_re (ρ : ℂ) (y : ℝ) :
    zetaZeroAlpha ρ * Real.cos (ρ.im * y - zetaZeroPsi ρ) =
      (Complex.exp (ρ.im * y * Complex.I) / (ρ * deriv riemannZeta ρ)).re := by
  set z : ℂ := ρ * deriv riemannZeta ρ
  rcases eq_or_ne z 0 with hz | hz
  · simp [zetaZeroAlpha_def, z, hz]
  · have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have hdiv : Complex.exp (ρ.im * y * Complex.I) / z =
        ((‖z‖⁻¹ : ℝ) : ℂ) * Complex.exp (((ρ.im * y - Complex.arg z : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hpolar]
      rw [mul_comm (‖z‖ : ℂ), ← div_div, ← Complex.exp_sub, div_eq_inv_mul]
      push_cast; congr 2; ring
    rw [hdiv, zetaZeroAlpha_def, zetaZeroPsi_def, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- General Gaussian-damped oscillatory zeta-zero sum
$2 \sum_{0 < \gamma < T} \alpha \exp(-k \gamma^2) \cos(\gamma y - \psi)$. -/
@[expose] noncomputable def mertensGaussianSum (T k y : ℝ) : ℝ :=
  2 * ∑ ρ ∈ riemannZetaUpperZerosFinset T,
    zetaZeroDampedAlpha k ρ * Real.cos (ρ.im * y - zetaZeroPsi ρ)

/-- Definitional equality for `ArithmeticFunction.mertensGaussianSum`. -/
theorem mertensGaussianSum_def (T k y : ℝ) :
    mertensGaussianSum T k y =
      2 * ∑ ρ ∈ riemannZetaUpperZerosFinset T,
        zetaZeroDampedAlpha k ρ * Real.cos (ρ.im * y - zetaZeroPsi ρ) := rfl

/-- Undamped finite Odlyzko–te Riele trigonometric zeta-zero sum
$q_N(e^y) = 2 \sum_{0 < \gamma < N} \alpha \cos(\gamma y - \psi)$. -/
@[expose] noncomputable def mertensTrigSum (N y : ℝ) : ℝ := mertensGaussianSum N 0 y

/-- Definitional equality for `ArithmeticFunction.mertensTrigSum`. -/
theorem mertensTrigSum_def (N y : ℝ) : mertensTrigSum N y = mertensGaussianSum N 0 y := rfl

/-- Pintz's Gaussian-damped sum
$h_P(y) = 2 \sum_{0 < \gamma < 14000} \alpha e^{-1.5 \cdot 10^{-6} \gamma^2} \cos(\gamma y - \psi)$.
-/
@[expose] noncomputable def pintzSum (y : ℝ) : ℝ := mertensGaussianSum 14000 (3 / (2 * 10 ^ 6)) y

/-- Definitional equality for `ArithmeticFunction.pintzSum`. -/
theorem pintzSum_def (y : ℝ) : pintzSum y = mertensGaussianSum 14000 (3 / (2 * 10 ^ 6)) y := rfl

/-- Saouter–te Riele's Gaussian-damped sum
$h_{\mathrm{StR}}(y) = 2 \sum_{0 < \gamma < 74000} \alpha e^{-3 \cdot 10^{-9} \gamma^2}
\cos(\gamma y - \psi)$. -/
@[expose] noncomputable def saouterTeRieleSum (y : ℝ) : ℝ :=
  mertensGaussianSum 74000 (3 / 10 ^ 9) y

/-- Definitional equality for `ArithmeticFunction.saouterTeRieleSum`. -/
theorem saouterTeRieleSum_def (y : ℝ) :
    saouterTeRieleSum y = mertensGaussianSum 74000 (3 / 10 ^ 9) y := rfl

/-- When $T \le 0$, `mertensGaussianSum T k y = 0`. -/
theorem mertensGaussianSum_of_nonpos {T : ℝ} (hT : T ≤ 0) (k y : ℝ) :
    mertensGaussianSum T k y = 0 := by
  rw [mertensGaussianSum_def, riemannZetaUpperZerosFinset_eq_empty_of_nonpos hT,
    Finset.sum_empty, mul_zero]

/-- For fixed $T$ and $k$, `mertensGaussianSum T k` is continuous on $\mathbb{R}$. -/
theorem continuous_mertensGaussianSum (T k : ℝ) : Continuous (mertensGaussianSum T k) := by
  rw [show mertensGaussianSum T k = fun y ↦ 2 * ∑ ρ ∈ riemannZetaUpperZerosFinset T,
      zetaZeroDampedAlpha k ρ * Real.cos (ρ.im * y - zetaZeroPsi ρ) from rfl]
  fun_prop

/-- Triangle-inequality amplitude bound $|h_{T,k}(y)| \le 2 \sum_{0 < \gamma < T} \alpha^*$. -/
theorem abs_mertensGaussianSum_le (T k y : ℝ) :
    |mertensGaussianSum T k y| ≤
      2 * ∑ ρ ∈ riemannZetaUpperZerosFinset T, zetaZeroDampedAlpha k ρ := by
  rw [mertensGaussianSum_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (zetaZeroDampedAlpha_nonneg k ρ)]
  exact mul_le_of_le_one_right (zetaZeroDampedAlpha_nonneg k ρ) (Real.abs_cos_le_one _)

/-- Every enumerated critical-line zero `riemannZetaCriticalLineZero n` lies in
`riemannZetaUpperZeros`. -/
theorem riemannZetaCriticalLineZero_mem_riemannZetaUpperZeros (n : ℕ) :
    riemannZetaCriticalLineZero n ∈ riemannZetaUpperZeros := by
  refine ⟨?_, ?_, ?_, riemannZeta_criticalLineZero_eq_zero n⟩
  · rw [riemannZetaCriticalLineZero_re]; norm_num
  · rw [riemannZetaCriticalLineZero_re]; norm_num
  · rw [riemannZetaCriticalLineZero_im]; exact riemannZetaCriticalLineOrdinate_pos n

/-- Every enumerated critical-line zero with $\tau_n < T$ lies in
`riemannZetaUpperZerosFinset T`. -/
theorem riemannZetaCriticalLineZero_mem_riemannZetaUpperZerosFinset {n : ℕ} {T : ℝ}
    (hT : riemannZetaCriticalLineOrdinate n < T) :
    riemannZetaCriticalLineZero n ∈ riemannZetaUpperZerosFinset T := by
  rw [mem_riemannZetaUpperZerosFinset, mem_riemannZetaUpperZerosBelow]
  exact ⟨riemannZetaCriticalLineZero_mem_riemannZetaUpperZeros n,
    by rwa [riemannZetaCriticalLineZero_im]⟩

/-- The canonical map `riemannZetaCriticalLineZero : ℕ → ℂ` is injective. -/
theorem injective_riemannZetaCriticalLineZero :
    Function.Injective riemannZetaCriticalLineZero := fun _ _ hmn ↦ by
  have him := congrArg Complex.im hmn
  rw [riemannZetaCriticalLineZero_im, riemannZetaCriticalLineZero_im] at him
  exact strictMono_riemannZetaCriticalLineOrdinate.injective him

/-- Under `RiemannHypothesis`, `riemannZetaUpperZeros` coincides with the range of
`riemannZetaCriticalLineZero`. -/
theorem riemannZetaUpperZeros_eq_range_of_riemannHypothesis (hRH : RiemannHypothesis) :
    riemannZetaUpperZeros = Set.range riemannZetaCriticalLineZero := by
  ext ρ; constructor
  · rintro ⟨hre0, hre1, him0, hζ⟩
    have hre : ρ.re = 1 / 2 := (riemannHypothesis_iff_strip.mp hRH) ρ hre0 hre1 hζ
    have hρ_eq : ρ = 1 / 2 + (ρ.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
    obtain ⟨n, hn⟩ := mem_range_riemannZetaCriticalLineOrdinate_iff.mpr ⟨him0, hρ_eq ▸ hζ⟩
    exact ⟨n, by rw [riemannZetaCriticalLineZero_def, hn, ← hρ_eq]⟩
  · rintro ⟨n, rfl⟩
    exact riemannZetaCriticalLineZero_mem_riemannZetaUpperZeros n

/-- Under `RiemannHypothesis`, the set `riemannZetaUpperZerosBelow T` of upper-half-plane zeros of
height $< T$ equals
`riemannZetaCriticalLineZero '' {n : ℕ | riemannZetaCriticalLineOrdinate n < T}`. -/
theorem riemannZetaUpperZerosBelow_eq_image_of_riemannHypothesis (hRH : RiemannHypothesis)
    (T : ℝ) :
    riemannZetaUpperZerosBelow T =
      riemannZetaCriticalLineZero '' {n : ℕ | riemannZetaCriticalLineOrdinate n < T} := by
  ext ρ
  rw [mem_riemannZetaUpperZerosBelow, ← mem_riemannZetaUpperZeros,
    riemannZetaUpperZeros_eq_range_of_riemannHypothesis hRH]
  constructor
  · rintro ⟨⟨n, rfl⟩, him⟩
    rw [riemannZetaCriticalLineZero_im] at him
    exact ⟨n, him, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, rfl⟩, by simpa [riemannZetaCriticalLineZero_im] using hn⟩

end ArithmeticFunction

/-! ### 4. Centered Modulo-`m` Representatives and Cosine Diophantine Bounds -/

namespace Real

/-- Centered modulo-$m$ representative of $a \in \mathbb{R}$, lying in $(-m/2, m/2]$ when $m > 0$
(and returning $a$ when $m \le 0$). -/
@[expose] noncomputable def centeredMod (m a : ℝ) : ℝ :=
  if 0 < m then a - m * (⌈a / m - 1 / 2⌉ : ℝ) else a

/-- Definitional equality for `Real.centeredMod`. -/
theorem centeredMod_def (m a : ℝ) :
    centeredMod m a = if 0 < m then a - m * (⌈a / m - 1 / 2⌉ : ℝ) else a := rfl

/-- Formula for `Real.centeredMod m a` when $m > 0$. -/
theorem centeredMod_of_pos {m : ℝ} (hm : 0 < m) (a : ℝ) :
    centeredMod m a = a - m * (⌈a / m - 1 / 2⌉ : ℝ) := by
  simp only [centeredMod_def, hm, ↓reduceIte]

/-- Formula for `Real.centeredMod m a` when $m \le 0$. -/
theorem centeredMod_of_nonpos {m : ℝ} (hm : m ≤ 0) (a : ℝ) : centeredMod m a = a := by
  simp only [centeredMod_def, not_lt.mpr hm, ↓reduceIte]

@[simp, grind =]
theorem centeredMod_zero_right (m : ℝ) : centeredMod m 0 = 0 := by
  rw [centeredMod_def]
  split_ifs with hm
  · have hceil : ⌈(0 : ℝ) / m - 1 / 2⌉ = 0 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hceil]; simp
  · rfl

/-- For $m > 0$, `Real.centeredMod m a` lies in $(-m / 2, m / 2]$. -/
theorem centeredMod_mem_Ioc {m : ℝ} (hm : 0 < m) (a : ℝ) :
    centeredMod m a ∈ Ioc (-(m / 2)) (m / 2) := by
  rw [centeredMod_of_pos hm, mem_Ioc]
  set q : ℤ := ⌈a / m - 1 / 2⌉
  have hm1 : m * (a / m - 1 / 2) ≤ m * (q : ℝ) := mul_le_mul_of_nonneg_left (Int.le_ceil _) hm.le
  have hm2 : m * (q : ℝ) < m * (a / m - 1 / 2 + 1) :=
    mul_lt_mul_of_pos_left (Int.ceil_lt_add_one _) hm
  have hring1 : m * (a / m - 1 / 2) = a - m / 2 := by field_simp [hm.ne']
  have hring2 : m * (a / m - 1 / 2 + 1) = a + m / 2 := by field_simp [hm.ne']; ring
  rw [hring1] at hm1; rw [hring2] at hm2
  exact ⟨by linarith, by linarith⟩

/-- For $m > 0$, $|a|_m \le m / 2$. -/
theorem abs_centeredMod_le_half {m : ℝ} (hm : 0 < m) (a : ℝ) :
    |centeredMod m a| ≤ m / 2 := by
  obtain ⟨hlo, hhi⟩ := centeredMod_mem_Ioc hm a
  exact abs_le.mpr ⟨by linarith, hhi⟩

/-- Congruence modulo $m$: `Real.centeredMod m a` differs from $a$ by an integer multiple of $m$. -/
theorem exists_int_centeredMod_eq_sub (m a : ℝ) :
    ∃ k : ℤ, centeredMod m a = a - (k : ℝ) * m := by
  by_cases hm : 0 < m
  · exact ⟨⌈a / m - 1 / 2⌉, by rw [centeredMod_of_pos hm]; ring⟩
  · exact ⟨0, by rw [centeredMod_of_nonpos (not_lt.mp hm)]; simp⟩

/-- Periodicity of `Real.centeredMod m` under integer multiples of $m > 0$. -/
@[simp]
theorem centeredMod_add_intCast_mul {m : ℝ} (hm : 0 < m) (a : ℝ) (k : ℤ) :
    centeredMod m (a + (k : ℝ) * m) = centeredMod m a := by
  rw [centeredMod_of_pos hm, centeredMod_of_pos hm]
  have hdiv : (a + (k : ℝ) * m) / m - 1 / 2 = (a / m - 1 / 2) + (k : ℝ) := by
    field_simp [hm.ne']; ring
  rw [hdiv, Int.ceil_add_intCast]; push_cast; ring

@[simp]
theorem centeredMod_sub_intCast_mul {m : ℝ} (hm : 0 < m) (a : ℝ) (k : ℤ) :
    centeredMod m (a - (k : ℝ) * m) = centeredMod m a := by
  simpa [sub_eq_add_neg] using centeredMod_add_intCast_mul hm a (-k)

/-- Any point $r \in (-m / 2, m / 2]$ is fixed by `Real.centeredMod m` ($m > 0$). -/
theorem centeredMod_eq_self_of_mem_Ioc {m r : ℝ} (hm : 0 < m)
    (hr : r ∈ Ioc (-(m / 2)) (m / 2)) : centeredMod m r = r := by
  rw [centeredMod_of_pos hm]
  have hceil : ⌈r / m - 1 / 2⌉ = 0 := by
    refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
    · have h2 := (div_lt_div_iff_of_pos_right hm).mpr hr.1
      linarith [show -(m / 2) / m = -(1 / 2) by field_simp [hm.ne']]
    · have h2 := (div_le_div_iff_of_pos_right hm).mpr hr.2
      linarith [show (m / 2) / m = 1 / 2 by field_simp [hm.ne']]
  rw [hceil]; simp

/-- Uniqueness of the centered modulo-$m$ representative in $(-m / 2, m / 2]$. -/
theorem centeredMod_eq_of_mem_Ioc {m a r : ℝ} (hm : 0 < m)
    (hr : r ∈ Ioc (-(m / 2)) (m / 2)) (hk : ∃ k : ℤ, a - r = (k : ℝ) * m) :
    centeredMod m a = r := by
  obtain ⟨k, hk⟩ := hk
  rw [show a = r + (k : ℝ) * m by linarith, centeredMod_add_intCast_mul hm,
    centeredMod_eq_self_of_mem_Ioc hm hr]

/-- Distance minimality: for $m > 0$, $|a|_m$ minimizes $|a + k m|$ over all $k \in \mathbb{Z}$. -/
theorem abs_centeredMod_le_abs_add_intCast_mul {m : ℝ} (hm : 0 < m) (a : ℝ) (k : ℤ) :
    |centeredMod m a| ≤ |a + (k : ℝ) * m| := by
  set r : ℝ := centeredMod m a
  have hr : |r| ≤ m / 2 := abs_centeredMod_le_half hm a
  set n : ℤ := ⌈a / m - 1 / 2⌉ + k
  have hdecomp : a + (k : ℝ) * m = r + (n : ℝ) * m := by
    simp only [r, n, centeredMod_of_pos hm]; push_cast; ring
  rw [hdecomp]
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hnm : m ≤ |(n : ℝ) * m| := by rw [abs_mul, abs_of_pos hm]; nlinarith
    have htri : |(n : ℝ) * m| - |r| ≤ |r + (n : ℝ) * m| := by
      simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub ((n : ℝ) * m) (-r)
    linarith

/-- Centered modulo-$2\pi$ representative $|a|_{2\pi} \in (-\pi, \pi]$. -/
@[expose] noncomputable def centeredModTwoPi (a : ℝ) : ℝ := centeredMod (2 * Real.pi) a

/-- Definitional equality for `Real.centeredModTwoPi`. -/
theorem centeredModTwoPi_def (a : ℝ) : centeredModTwoPi a = centeredMod (2 * Real.pi) a := rfl

/-- `Real.centeredModTwoPi a` lies in $(-\pi, \pi]$. -/
theorem centeredModTwoPi_mem_Ioc (a : ℝ) : centeredModTwoPi a ∈ Ioc (-Real.pi) Real.pi := by
  simpa [centeredModTwoPi_def] using centeredMod_mem_Ioc Real.two_pi_pos a

/-- Absolute-value bound $|a|_{2\pi} \le \pi$. -/
theorem abs_centeredModTwoPi_le_pi (a : ℝ) : |centeredModTwoPi a| ≤ Real.pi := by
  simpa [centeredModTwoPi_def] using abs_centeredMod_le_half Real.two_pi_pos a

/-- Distance minimality of $|a|_{2\pi}$ over shifts by integer multiples of $2\pi$. -/
theorem abs_centeredModTwoPi_le_abs_add_intCast_mul_two_pi (a : ℝ) (k : ℤ) :
    |centeredModTwoPi a| ≤ |a + (k : ℝ) * (2 * Real.pi)| :=
  abs_centeredMod_le_abs_add_intCast_mul Real.two_pi_pos a k

@[simp]
theorem cos_centeredModTwoPi (a : ℝ) : Real.cos (centeredModTwoPi a) = Real.cos a := by
  rw [centeredModTwoPi_def, centeredMod_of_pos Real.two_pi_pos,
    show a - 2 * Real.pi * (⌈a / (2 * Real.pi) - 1 / 2⌉ : ℝ) =
      a - (⌈a / (2 * Real.pi) - 1 / 2⌉ : ℝ) * (2 * Real.pi) by ring]
  exact Real.cos_sub_int_mul_two_pi a _

@[simp]
theorem centeredModTwoPi_add_pi_eq_sub_pi (a : ℝ) :
    centeredModTwoPi (a + Real.pi) = centeredModTwoPi (a - Real.pi) := by
  rw [centeredModTwoPi_def, centeredModTwoPi_def,
    show a + Real.pi = (a - Real.pi) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    centeredMod_add_intCast_mul Real.two_pi_pos]

/-- Global quadratic cosine lower bound $1 - |a|_{2\pi}^2 / 2 \le \cos a$. -/
theorem one_sub_centeredModTwoPi_sq_div_two_le_cos (a : ℝ) :
    1 - (centeredModTwoPi a) ^ 2 / 2 ≤ Real.cos a := by
  rw [← cos_centeredModTwoPi a]; exact Real.one_sub_sq_div_two_le_cos

/-- Global quadratic cosine upper bound $\cos a \le -(1 - |a - \pi|_{2\pi}^2 / 2)$ around odd
multiples of $\pi$. -/
theorem cos_le_neg_one_sub_centeredModTwoPi_sub_pi_sq_div_two (a : ℝ) :
    Real.cos a ≤ -(1 - (centeredModTwoPi (a - Real.pi)) ^ 2 / 2) := by
  have h := one_sub_centeredModTwoPi_sq_div_two_le_cos (a - Real.pi)
  rw [Real.cos_sub_pi] at h; linarith

end Real

namespace Int

/-- Centered modulo-$M$ representative of $a \in \mathbb{Z}$ for an integer modulus
$M \in \mathbb{Z}$, lying in $(-M/2, M/2]$ when $M > 0$ (and returning $a$ when $M \le 0$). -/
@[expose] noncomputable def centeredModZ (M a : ℤ) : ℤ :=
  if 0 < M then a - M * ⌈(a : ℝ) / (M : ℝ) - 1 / 2⌉ else a

/-- Definitional equality for `Int.centeredModZ`. -/
theorem centeredModZ_def (M a : ℤ) :
    centeredModZ M a = if 0 < M then a - M * ⌈(a : ℝ) / (M : ℝ) - 1 / 2⌉ else a := rfl

/-- Formula for `Int.centeredModZ M a` when $M > 0$. -/
theorem centeredModZ_of_pos {M : ℤ} (hM : 0 < M) (a : ℤ) :
    centeredModZ M a = a - M * ⌈(a : ℝ) / (M : ℝ) - 1 / 2⌉ := by
  simp only [centeredModZ_def, hM, ↓reduceIte]

/-- Real-cast compatibility `(Int.centeredModZ M a : ℝ) = Real.centeredMod (M : ℝ) (a : ℝ)`. -/
@[simp]
theorem cast_centeredModZ (M a : ℤ) :
    (centeredModZ M a : ℝ) = Real.centeredMod (M : ℝ) (a : ℝ) := by
  rw [centeredModZ_def, Real.centeredMod_def]
  by_cases hM : 0 < M
  · have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    simp only [hM, hMR, ↓reduceIte]; push_cast; rfl
  · have hMR : ¬ (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    simp only [hM, hMR, ↓reduceIte]

/-- For $M > 0$, $-M < 2 \cdot \mathrm{centeredModZ}(M, a) \le M$. -/
theorem centeredModZ_bounds {M : ℤ} (hM : 0 < M) (a : ℤ) :
    -M < 2 * centeredModZ M a ∧ 2 * centeredModZ M a ≤ M := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hlo, hhi⟩ := Real.centeredMod_mem_Ioc hMR (a : ℝ)
  rw [← cast_centeredModZ] at hlo hhi
  exact ⟨by exact_mod_cast (by linarith : -(M : ℝ) < 2 * (centeredModZ M a : ℝ)),
    by exact_mod_cast (by linarith : 2 * (centeredModZ M a : ℝ) ≤ (M : ℝ))⟩

/-- Congruence `Int.centeredModZ M a ≡ a [ZMOD M]`. -/
theorem centeredModZ_modEq (M a : ℤ) : centeredModZ M a ≡ a [ZMOD M] := by
  rw [Int.modEq_iff_dvd, centeredModZ_def]
  split_ifs with hM
  · exact ⟨⌈(a : ℝ) / (M : ℝ) - 1 / 2⌉, by ring⟩
  · simp

/-- Quadratic minimality of `Int.centeredModZ M a` over all integer shifts $a + p M$ ($M > 0$). -/
theorem centeredModZ_sq_le_add_mul_sq {M : ℤ} (hM : 0 < M) (a p : ℤ) :
    (centeredModZ M a) ^ 2 ≤ (a + p * M) ^ 2 := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have habs := Real.abs_centeredMod_le_abs_add_intCast_mul hMR (a : ℝ) p
  rw [← cast_centeredModZ] at habs
  exact_mod_cast (sq_le_sq.mpr habs :
    ((centeredModZ M a : ℝ)) ^ 2 ≤ ((a : ℝ) + (p : ℝ) * (M : ℝ)) ^ 2)

/-- Exact agreement between `Int.centeredModZ (b : ℤ) a` and `Int.centeredMod b a` for all
$b \in \mathbb{N}$ and $a \in \mathbb{Z}$. -/
@[simp]
theorem centeredModZ_natCast (b : ℕ) (a : ℤ) :
    centeredModZ (b : ℤ) a = centeredMod b a := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [centeredModZ_def, centeredMod_def]
    simp only [Nat.cast_zero, lt_self_iff_false, ↓reduceIte, EuclideanDomain.mod_zero]
    split_ifs <;> omega
  · obtain ⟨hlo, hhi⟩ := centeredModZ_bounds (by omega : (0 : ℤ) < (b : ℤ)) a
    exact (centeredMod_eq_of_modeq (centeredModZ_modEq (b : ℤ) a).symm hlo hhi).symm

/-- Real-cast compatibility for `Int.centeredMod b a` for all $b \in \mathbb{N}$ and
$a \in \mathbb{Z}$. -/
theorem cast_centeredMod (b : ℕ) (a : ℤ) :
    (centeredMod b a : ℝ) = Real.centeredMod (b : ℝ) (a : ℝ) := by
  simpa [centeredModZ_natCast] using cast_centeredModZ (b : ℤ) a

/-- Quadratic minimality of `Int.centeredMod b a` over all shifts $a + p b$ ($b > 0$). -/
theorem centeredMod_sq_le_add_mul_sq {b : ℕ} (hb : 0 < b) (a p : ℤ) :
    (centeredMod b a) ^ 2 ≤ (a + p * (b : ℤ)) ^ 2 := by
  rw [← centeredModZ_natCast]
  exact centeredModZ_sq_le_add_mul_sq (by exact_mod_cast hb) a p

end Int

namespace ArithmeticFunction

/-- Rigorous Diophantine quadratic lower bound on `mertensGaussianSum`:
$2 \sum \alpha^* - \sum \alpha^* |\gamma y - \psi|_{2\pi}^2 \le h_{T,k}(y)$. -/
theorem le_mertensGaussianSum (T k y : ℝ) :
    2 * (∑ ρ ∈ riemannZetaUpperZerosFinset T, zetaZeroDampedAlpha k ρ) -
        ∑ ρ ∈ riemannZetaUpperZerosFinset T,
          zetaZeroDampedAlpha k ρ * (Real.centeredModTwoPi (ρ.im * y - zetaZeroPsi ρ)) ^ 2 ≤
      mertensGaussianSum T k y := by
  rw [mertensGaussianSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  have hcos := Real.one_sub_centeredModTwoPi_sq_div_two_le_cos (ρ.im * y - zetaZeroPsi ρ)
  have hα := zetaZeroDampedAlpha_nonneg k ρ
  have hmul := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * zetaZeroDampedAlpha k ρ)
  linarith

/-- Rigorous Diophantine quadratic upper bound (negative-peak bound) on `mertensGaussianSum`:
$h_{T,k}(y) \le -2 \sum \alpha^* + \sum \alpha^* |\gamma y - \psi - \pi|_{2\pi}^2$. -/
theorem mertensGaussianSum_le (T k y : ℝ) :
    mertensGaussianSum T k y ≤
      -(2 * ∑ ρ ∈ riemannZetaUpperZerosFinset T, zetaZeroDampedAlpha k ρ) +
        ∑ ρ ∈ riemannZetaUpperZerosFinset T,
          zetaZeroDampedAlpha k ρ *
            (Real.centeredModTwoPi (ρ.im * y - zetaZeroPsi ρ - Real.pi)) ^ 2 := by
  rw [mertensGaussianSum_def, Finset.mul_sum, Finset.mul_sum, neg_eq_neg_one_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  have hcos :=
    Real.cos_le_neg_one_sub_centeredModTwoPi_sub_pi_sq_div_two (ρ.im * y - zetaZeroPsi ρ)
  have hα := zetaZeroDampedAlpha_nonneg k ρ
  have hmul := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * zetaZeroDampedAlpha k ρ)
  linarith

/-- Rigorous Diophantine quadratic lower bound on the undamped sum `mertensTrigSum`. -/
theorem le_mertensTrigSum (N y : ℝ) :
    2 * (∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) -
        ∑ ρ ∈ riemannZetaUpperZerosFinset N,
          zetaZeroAlpha ρ * (Real.centeredModTwoPi (ρ.im * y - zetaZeroPsi ρ)) ^ 2 ≤
      mertensTrigSum N y := by
  simpa [mertensTrigSum_def] using le_mertensGaussianSum N 0 y

/-- Rigorous Diophantine quadratic upper bound on the undamped sum `mertensTrigSum`. -/
theorem mertensTrigSum_le (N y : ℝ) :
    mertensTrigSum N y ≤
      -(2 * ∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) +
        ∑ ρ ∈ riemannZetaUpperZerosFinset N,
          zetaZeroAlpha ρ *
            (Real.centeredModTwoPi (ρ.im * y - zetaZeroPsi ρ - Real.pi)) ^ 2 := by
  simpa [mertensTrigSum_def] using mertensGaussianSum_le N 0 y

/-! ### 5. Canonical Open Ordinate Linear Independence Conjecture and Kronecker Oscillation -/

/-- **Ordinate Linear Independence Conjecture**: the positive critical-line ordinates
`riemannZetaCriticalLineOrdinate : ℕ → ℝ` of $\zeta(s)$ are linearly independent over $\mathbb{Q}$.
-/
@[expose] def RiemannZetaOrdinateLinearIndependence : Prop :=
  LinearIndependent ℚ riemannZetaCriticalLineOrdinate

/-- Definitional equality for `ArithmeticFunction.RiemannZetaOrdinateLinearIndependence`. -/
theorem riemannZetaOrdinateLinearIndependence_def :
    RiemannZetaOrdinateLinearIndependence =
      LinearIndependent ℚ riemannZetaCriticalLineOrdinate := rfl

/-- Unfolding equivalence for `ArithmeticFunction.RiemannZetaOrdinateLinearIndependence`. -/
theorem riemannZetaOrdinateLinearIndependence_iff :
    RiemannZetaOrdinateLinearIndependence ↔
      LinearIndependent ℚ riemannZetaCriticalLineOrdinate := Iff.rfl

/-- Bounded-height integer linear-independence predicate: there is no nontrivial integer relation
$\sum_{i < N} c_i \tau_i = 0$ with $|c_i| \le B$ among the first $N$ positive critical-line
ordinates $\tau_i$ of $\zeta(s)$. -/
@[expose] def HasNoBoundedOrdinateRelation (N B : ℕ) : Prop :=
  ∀ c : Fin N → ℤ, (∀ i, |c i| ≤ (B : ℤ)) →
    (∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i = 0) → c = 0

/-- Definitional equality for `ArithmeticFunction.HasNoBoundedOrdinateRelation`. -/
theorem hasNoBoundedOrdinateRelation_def (N B : ℕ) :
    HasNoBoundedOrdinateRelation N B =
      (∀ c : Fin N → ℤ, (∀ i, |c i| ≤ (B : ℤ)) →
        (∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i = 0) → c = 0) := rfl

/-- Unfolding equivalence for `ArithmeticFunction.HasNoBoundedOrdinateRelation`. -/
theorem hasNoBoundedOrdinateRelation_iff {N B : ℕ} :
    HasNoBoundedOrdinateRelation N B ↔
      ∀ c : Fin N → ℤ, (∀ i, |c i| ≤ (B : ℤ)) →
        (∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i = 0) → c = 0 := Iff.rfl

/-- Equivalence between `RiemannZetaOrdinateLinearIndependence` and the absence of nontrivial
finite integer linear relations $\sum_{i < N} c_i \tau_i = 0$. -/
theorem riemannZetaOrdinateLinearIndependence_iff_forall_int :
    RiemannZetaOrdinateLinearIndependence ↔
      ∀ (N : ℕ) (c : Fin N → ℤ),
        (∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i = 0) → c = 0 := by
  rw [riemannZetaOrdinateLinearIndependence_iff]
  constructor
  · intro hLI N c hsum
    have hLI_fin : LinearIndependent ℚ (fun i : Fin N ↦ riemannZetaCriticalLineOrdinate i) :=
      hLI.comp (fun i : Fin N ↦ (i : ℕ)) Fin.val_injective
    have hrat : ∑ i : Fin N, (c i : ℚ) • riemannZetaCriticalLineOrdinate i = 0 := by
      simpa [Rat.smul_def] using hsum
    have hzero := Fintype.linearIndependent_iff.mp hLI_fin (fun i ↦ (c i : ℚ)) hrat
    ext i; exact_mod_cast hzero i
  · intro hint
    rw [linearIndependent_iff']
    intro s g hsum n hn
    classical
    set N : ℕ := s.sup id + 1
    have hlt_N : ∀ k ∈ s, k < N := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    let q : Fin N → ℚ := fun i ↦ if (i : ℕ) ∈ s then g i else 0
    have hq_sum : ∑ i : Fin N, (q i : ℝ) * riemannZetaCriticalLineOrdinate i = 0 := by
      have hsub : s ⊆ (Finset.univ : Finset (Fin N)).image (fun i : Fin N ↦ (i : ℕ)) :=
        fun k hk ↦ Finset.mem_image.mpr ⟨⟨k, hlt_N k hk⟩, Finset.mem_univ _, rfl⟩
      have hinj : Set.InjOn (fun i : Fin N ↦ (i : ℕ)) ↑(Finset.univ : Finset (Fin N)) :=
        fun _ _ _ _ h ↦ Fin.ext h
      have h1 : (∑ i : Fin N, (q i : ℝ) * riemannZetaCriticalLineOrdinate i) =
          ∑ k ∈ (Finset.univ : Finset (Fin N)).image (fun i : Fin N ↦ (i : ℕ)),
            (if k ∈ s then (g k : ℝ) else 0) * riemannZetaCriticalLineOrdinate k := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [q]; split_ifs <;> simp
      rw [h1, ← Finset.sum_subset hsub]
      · have h2 : (∑ k ∈ s, (if k ∈ s then (g k : ℝ) else 0) *
            riemannZetaCriticalLineOrdinate k) =
            ∑ k ∈ s, g k • riemannZetaCriticalLineOrdinate k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [hk, Rat.smul_def]
        rw [h2, hsum]
      · intro k _ hks; simp [hks]
    let D : ℕ := ∏ i : Fin N, (q i).den
    let c : Fin N → ℤ := fun i ↦ (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)
    have hc_real : ∀ i : Fin N, (c i : ℝ) = (q i : ℝ) * (D : ℝ) := fun i ↦ by
      have hprod : ((q i).den : ℝ) * (∏ j ∈ Finset.univ.erase i, ((q j).den : ℝ)) = (D : ℝ) := by
        simp only [D]; push_cast
        exact Finset.mul_prod_erase Finset.univ (fun j : Fin N ↦ ((q j).den : ℝ))
          (Finset.mem_univ i)
      have hden_ne : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).pos.ne'
      simp only [c, Rat.cast_def]; push_cast; rw [← hprod]; field_simp [hden_ne]
    have hc_sum : ∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i = 0 := by
      calc ∑ i : Fin N, (c i : ℝ) * riemannZetaCriticalLineOrdinate i
          = (D : ℝ) * ∑ i : Fin N, (q i : ℝ) * riemannZetaCriticalLineOrdinate i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hc_real i]; ring
        _ = 0 := by rw [hq_sum, mul_zero]
    have hc0 : c = 0 := hint N c hc_sum
    let i₀ : Fin N := ⟨n, hlt_N n hn⟩
    have hprod_pos : (0 : ℤ) < ∏ j ∈ Finset.univ.erase i₀, ((q j).den : ℤ) :=
      Finset.prod_pos fun j _ ↦ by exact_mod_cast (q j).pos
    have hqi₀ : q i₀ = 0 :=
      Rat.num_eq_zero.mp ((mul_eq_zero.mp (congrFun hc0 i₀)).resolve_right hprod_pos.ne')
    simpa [q, i₀, hn] using hqi₀

/-- Conditional implication: `RiemannZetaOrdinateLinearIndependence` implies
`HasNoBoundedOrdinateRelation N B` for every dimension $N$ and coefficient bound $B$. -/
theorem RiemannZetaOrdinateLinearIndependence.hasNoBoundedOrdinateRelation
    (h : RiemannZetaOrdinateLinearIndependence) (N B : ℕ) :
    HasNoBoundedOrdinateRelation N B :=
  fun c _ hsum ↦ riemannZetaOrdinateLinearIndependence_iff_forall_int.mp h N c hsum

/-- Unconditional concrete positive witness at $N = 1$: since $\tau_0 > 0$, there is no nontrivial
$1$-term integer relation $c_0 \tau_0 = 0$ for any bound $B$. -/
theorem hasNoBoundedOrdinateRelation_one (B : ℕ) : HasNoBoundedOrdinateRelation 1 B := by
  intro c _ hsum
  rw [Fin.sum_univ_one, Fin.val_zero] at hsum
  have hc0 : c 0 = 0 := by
    exact_mod_cast (mul_eq_zero.mp hsum).resolve_right (riemannZetaCriticalLineOrdinate_pos 0).ne'
  ext i; fin_cases i; exact hc0

private lemma exists_gt_two_mul_sum_cos_gt {ι : Type*} [Fintype ι] {γ : ι → ℝ}
    (hγ : LinearIndependent ℚ γ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ψ : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (Y : ℝ) :
    ∃ y > Y, 2 * (∑ i : ι, w i) - ε < 2 * ∑ i : ι, w i * Real.cos (γ i * y - ψ i) := by
  set W : ℝ := ∑ i : ι, w i
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw i
  have hW1_pos : 0 < W + 1 := by linarith
  set δ : ℝ := Real.sqrt (ε / (W + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hW1_pos)
  set η : ℝ := δ / (2 * Real.pi)
  have hs_LI : LinearIndependent ℚ (fun i : ι ↦ γ i / (2 * Real.pi)) := by
    rw [Fintype.linearIndependent_iff] at hγ ⊢
    intro g hg
    refine hγ g ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (by simpa [Finset.mul_sum] using congrArg (fun x : ℝ ↦ (2 * Real.pi) * x) hg))
    simp only [Rat.smul_def]; field_simp [Real.two_pi_pos.ne']
  set Y₀ : ℝ := max Y 0 + 1
  obtain ⟨r, p, hr_pos, hr_approx⟩ := UnitAddTorus.exists_pos_abs_mul_sub_sub_lt hs_LI
    (fun i : ι ↦ (ψ i - Y₀ * γ i) / (2 * Real.pi)) (div_pos hδ_pos Real.two_pi_pos)
  refine ⟨Y₀ + r, by linarith [le_max_left Y 0], ?_⟩
  have hterm_ge : ∀ i : ι, 1 - δ ^ 2 / 2 ≤ Real.cos (γ i * (Y₀ + r) - ψ i) := fun i ↦ by
    have hi := mul_lt_mul_of_pos_left (hr_approx i) Real.two_pi_pos
    have hinner : γ i * (Y₀ + r) - ψ i - (p i : ℝ) * (2 * Real.pi) =
        (2 * Real.pi) * (r * (γ i / (2 * Real.pi)) - (p i : ℝ) -
          (ψ i - Y₀ * γ i) / (2 * Real.pi)) := by
      field_simp [Real.two_pi_pos.ne']; ring
    have hring_l : |γ i * (Y₀ + r) - ψ i - (p i : ℝ) * (2 * Real.pi)| =
        (2 * Real.pi) * |r * (γ i / (2 * Real.pi)) - (p i : ℝ) -
          (ψ i - Y₀ * γ i) / (2 * Real.pi)| := by
      rw [hinner, abs_mul, abs_of_pos Real.two_pi_pos]
    have hring_r : (2 * Real.pi) * η = δ := by simp only [η]; field_simp [Real.two_pi_pos.ne']
    rw [← hring_l, hring_r] at hi
    have hsq : (γ i * (Y₀ + r) - ψ i - (p i : ℝ) * (2 * Real.pi)) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi.le 2
    rw [← Real.cos_sub_int_mul_two_pi (γ i * (Y₀ + r) - ψ i) (p i)]
    linarith [Real.one_sub_sq_div_two_le_cos
      (x := γ i * (Y₀ + r) - ψ i - (p i : ℝ) * (2 * Real.pi))]
  have hsum_ge : 2 * W - W * δ ^ 2 ≤ 2 * ∑ i : ι, w i * Real.cos (γ i * (Y₀ + r) - ψ i) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hterm_ge i) (hw i)
    have h2 : 2 * ∑ i : ι, w i * (1 - δ ^ 2 / 2) = 2 * W - W * δ ^ 2 := by
      simp only [W, ← Finset.sum_mul]; ring
    linarith
  have hδ_sq : δ ^ 2 = ε / (W + 1) := Real.sq_sqrt (div_nonneg hε.le hW1_pos.le)
  rw [hδ_sq] at hsum_ge
  have hlt : W * (ε / (W + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hW1_pos]; nlinarith
  linarith

/-- **Kronecker simultaneous phase-alignment theorem**: for any finite $\mathbb{Q}$-linearly
independent family of frequencies $\gamma : \iota \to \mathbb{R}$, nonnegative weights
$w : \iota \to \mathbb{R}$, phases $\psi : \iota \to \mathbb{R}$, tolerance $\varepsilon > 0$, and
threshold $Y \in \mathbb{R}$, there exist $y_1 > Y$ and $y_2 > Y$ attaining within $\varepsilon$
of the positive and negative amplitude bounds $\pm 2 \sum_i w_i$. -/
theorem exists_gt_two_mul_sum_cos_gt_and_lt {ι : Type*} [Fintype ι] {γ : ι → ℝ}
    (hγ : LinearIndependent ℚ γ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ψ : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (Y : ℝ) :
    (∃ y₁ > Y, 2 * (∑ i : ι, w i) - ε < 2 * ∑ i : ι, w i * Real.cos (γ i * y₁ - ψ i)) ∧
      (∃ y₂ > Y, 2 * (∑ i : ι, w i * Real.cos (γ i * y₂ - ψ i)) <
        -(2 * ∑ i : ι, w i) + ε) := by
  refine ⟨exists_gt_two_mul_sum_cos_gt hγ hw ψ hε Y, ?_⟩
  obtain ⟨y₂, hy₂, hgt⟩ := exists_gt_two_mul_sum_cos_gt hγ hw (fun i ↦ ψ i + Real.pi) hε Y
  refine ⟨y₂, hy₂, ?_⟩
  have hsum : (∑ i : ι, w i * Real.cos (γ i * y₂ - (ψ i + Real.pi))) =
      -∑ i : ι, w i * Real.cos (γ i * y₂ - ψ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show γ i * y₂ - (ψ i + Real.pi) = (γ i * y₂ - ψ i) - Real.pi by ring,
      Real.cos_sub_pi, mul_neg]
  linarith

/-- **Conditional Kronecker oscillation of `mertensGaussianSum` under `RiemannHypothesis` and
`RiemannZetaOrdinateLinearIndependence`**: for every height $T \in \mathbb{R}$, damping
$k \in \mathbb{R}$, $\varepsilon > 0$, and threshold $Y \in \mathbb{R}$, there exist $y_1 > Y$ and
$y_2 > Y$ such that $2 \sum \alpha^* - \varepsilon < h_{T,k}(y_1)$ and
$h_{T,k}(y_2) < -2 \sum \alpha^* + \varepsilon$. -/
theorem exists_gt_mertensGaussianSum_gt_and_lt (hRH : RiemannHypothesis)
    (hLI : RiemannZetaOrdinateLinearIndependence) (T k : ℝ) {ε : ℝ} (hε : 0 < ε) (Y : ℝ) :
    (∃ y₁ > Y,
        2 * (∑ ρ ∈ riemannZetaUpperZerosFinset T, zetaZeroDampedAlpha k ρ) - ε <
          mertensGaussianSum T k y₁) ∧
      (∃ y₂ > Y,
        mertensGaussianSum T k y₂ <
          -(2 * ∑ ρ ∈ riemannZetaUpperZerosFinset T, zetaZeroDampedAlpha k ρ) + ε) := by
  let S : Finset ℂ := riemannZetaUpperZerosFinset T
  have hex_idx : ∀ ρ : S, ∃ n : ℕ, riemannZetaCriticalLineZero n = ρ.val := fun ρ ↦ by
    have hmem : ρ.val ∈ riemannZetaUpperZeros := (mem_riemannZetaUpperZerosFinset.mp ρ.property).1
    rwa [riemannZetaUpperZeros_eq_range_of_riemannHypothesis hRH] at hmem
  choose idx hidx using hex_idx
  have hidx_inj : Function.Injective idx := fun ρ₁ ρ₂ h ↦
    Subtype.ext (by rw [← hidx ρ₁, ← hidx ρ₂, h])
  have hγ_LI : LinearIndependent ℚ (fun ρ : S ↦ ρ.val.im) := by
    have hγ_eq : (fun ρ : S ↦ ρ.val.im) = fun ρ : S ↦ riemannZetaCriticalLineOrdinate (idx ρ) := by
      ext ρ; rw [← hidx ρ, riemannZetaCriticalLineZero_im]
    rw [hγ_eq]
    exact (riemannZetaOrdinateLinearIndependence_iff.mp hLI).comp idx hidx_inj
  have hmain := exists_gt_two_mul_sum_cos_gt_and_lt hγ_LI
    (w := fun ρ : S ↦ zetaZeroDampedAlpha k ρ.val) (fun ρ ↦ zetaZeroDampedAlpha_nonneg k ρ.val)
    (fun ρ : S ↦ zetaZeroPsi ρ.val) hε Y
  have hsum_w : (∑ ρ : S, zetaZeroDampedAlpha k ρ.val) = ∑ ρ ∈ S, zetaZeroDampedAlpha k ρ :=
    Finset.sum_coe_sort S _
  have hsum_cos : ∀ y : ℝ,
      2 * (∑ ρ : S, zetaZeroDampedAlpha k ρ.val * Real.cos (ρ.val.im * y - zetaZeroPsi ρ.val)) =
        mertensGaussianSum T k y := fun y ↦ by
    rw [mertensGaussianSum_def]
    exact congrArg (2 * ·)
      (Finset.sum_coe_sort S fun ρ ↦ zetaZeroDampedAlpha k ρ * Real.cos (ρ.im * y - zetaZeroPsi ρ))
  rcases hmain with ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
  rw [hsum_w, hsum_cos y₁] at h1
  rw [hsum_w, hsum_cos y₂] at h2
  exact ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩

/-- **Conditional Kronecker oscillation of the undamped sum `mertensTrigSum`** under
`RiemannHypothesis` and `RiemannZetaOrdinateLinearIndependence`. -/
theorem exists_gt_mertensTrigSum_gt_and_lt (hRH : RiemannHypothesis)
    (hLI : RiemannZetaOrdinateLinearIndependence) (N : ℝ) {ε : ℝ} (hε : 0 < ε) (Y : ℝ) :
    (∃ y₁ > Y,
        2 * (∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) - ε <
          mertensTrigSum N y₁) ∧
      (∃ y₂ > Y,
        mertensTrigSum N y₂ <
          -(2 * ∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) + ε) := by
  simpa [mertensTrigSum_def] using exists_gt_mertensGaussianSum_gt_and_lt hRH hLI N 0 hε Y

end ArithmeticFunction
