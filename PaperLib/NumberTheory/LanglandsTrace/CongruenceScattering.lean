module

public import PaperLib.NumberTheory.LanglandsTrace.CongruenceVolume
public import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
public import TauCeti.Analysis.Meromorphic.Conj
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Congruence Scattering Determinants and the Half-Rectangle Argument Principle

This module constructs the explicit Eisenstein scattering determinant $\varphi_{h, Q}$ and its
half-factor $H_{h, Q}$ for cofinite one-cusp congruence groups of level $N = h^2 Q$ ($h \mid 24$,
$Q$ squarefree) using the entire completion `TauCeti.LFunctions.zetaEntireCompletion`, establishes
all analytic, conjugation, nonvanishing, functional-equation, and bottom-row Dirichlet-series
identities, and proves the half-rectangle argument principle along `halfRectBoundary A T`.

It also exports general contour-integration and meromorphic rectangle argument-principle lemmas
(`frontier_rectangle_halfRect`, `frontier_rectangle_symmRect`,
`integral_rectBoundary_halfRect`, `argumentPrinciple_rectBoundary_of_meromorphic`) reused by the
Barnes double-gamma and Selberg zeta proof modules.

## Main declarations

- `AutomorphicForm.scatteringHalfFactor`, `AutomorphicForm.scatteringDet`
- `AutomorphicForm.argumentPrinciple_rectBoundary_of_meromorphic`
- `AutomorphicForm.isEisensteinScatteringDet_scatteringDet`
- `AutomorphicForm.scatteringDet_eq_dirichletSeries`
- `AutomorphicForm.scatteringDet_functional_eq`
- `AutomorphicForm.scatteringDet_argumentPrinciple`
- `AutomorphicForm.realScatteringDivisor_scatteringDet`
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

section CongruenceScatteringHelpers

open Complex ComplexConjugate Filter MeasureTheory Metric Set
open scoped ComplexOrder Interval MatrixGroups Real Topology

/-! ### General conjugation, cpow, and zeta-completion helpers -/

/-- For a positive real base $x > 0$, complex power commutes with conjugation:
$x^{\overline{s}} = \overline{x^s}$. -/
theorem ofReal_cpow_conj {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ conj s = conj ((x : ℂ) ^ s) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

/-- For a natural number $n > 0$, complex power commutes with conjugation:
$n^{\overline{s}} = \overline{n^s}$. -/
private lemma natCast_cpow_conj {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (n : ℂ) ^ conj s = conj ((n : ℂ) ^ s) := by
  simpa only [Complex.ofReal_natCast] using ofReal_cpow_conj (Nat.cast_pos.mpr hn) s

/-- For a positive real base $x > 0$, $s \mapsto x^s$ is entire. -/
theorem differentiable_ofReal_cpow {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have heq : (fun s : ℂ ↦ (x : ℂ) ^ s) = fun s : ℂ ↦ Complex.exp (Complex.log (x : ℂ) * s) :=
    funext fun s ↦ Complex.cpow_def_of_ne_zero hxC s
  rw [heq]; fun_prop

/-- For a natural number $n > 0$, $s \mapsto n^s$ is entire and nonvanishing. -/
theorem analyticAt_natCast_cpow {n : ℕ} (hn : 0 < n) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (n : ℂ) ^ z) s := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ (n : ℂ) ^ z) := by
    simpa only [Complex.ofReal_natCast] using differentiable_ofReal_cpow (Nat.cast_pos.mpr hn)
  exact (analyticOnNhd_univ_iff_differentiable.mpr hdiff) s (mem_univ s)

/-- For a positive natural number $n > 0$, $(n : \mathbb{C})^s \ne 0$. -/
theorem natCast_cpow_ne_zero {n : ℕ} (hn : 0 < n) (s : ℂ) : (n : ℂ) ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')]
  exact Complex.exp_ne_zero _

/-- For a prime $p$ and any $s \in \mathbb{C}$ with $\mathrm{Re}(s) \ne 0$, $p^s + 1 \ne 0$. -/
theorem prime_cpow_add_one_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hre : s.re ≠ 0) :
    (p : ℂ) ^ s + 1 ≠ 0 := by
  intro h0
  have heq : (p : ℂ) ^ s = -1 := eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖(p : ℂ) ^ s‖ = 1 := by rw [heq, norm_neg, norm_one]
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos)] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · linarith [Real.rpow_lt_one_of_one_lt_of_neg hp1 hneg]
  · linarith [Real.one_lt_rpow hp1 hpos]

/-- For a prime $p$ and any real $x \in \mathbb{R}$, $p^x + 1 \ne 0$. -/
theorem prime_cpow_add_one_ne_zero_of_real {p : ℕ} (hp : p.Prime) (x : ℝ) :
    (p : ℂ) ^ (x : ℂ) + 1 ≠ 0 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) x
  have hcast : (p : ℂ) ^ (x : ℂ) + 1 = (((p : ℝ) ^ x + 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr (by linarith)

/-- Conjugation symmetry of the entire completion `TauCeti.LFunctions.zetaEntireCompletion`. -/
theorem zetaEntireCompletion_conj (s : ℂ) :
    TauCeti.LFunctions.zetaEntireCompletion (conj s) =
      conj (TauCeti.LFunctions.zetaEntireCompletion s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · by_cases hs1 : s = 1
    · subst hs1; simp
    · have hcs0 : conj s ≠ 0 := fun h ↦ hs0 (by simpa using congrArg conj h)
      have hcs1 : conj s ≠ 1 := fun h ↦ hs1 (by simpa using congrArg conj h)
      rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hcs0 hcs1,
        TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1,
        completedRiemannZeta_conj]
      simp [map_mul, map_sub]

/-- Nonvanishing of `TauCeti.LFunctions.zetaEntireCompletion` on $\{\mathrm{Re}(s) \ge 1\}$. -/
theorem zetaEntireCompletion_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  · have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hs
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1]
    have hre_pos : 0 < s.re := by linarith
    have hGammaR : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre_pos
    have hcomp : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
      rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hGammaR]
    rw [hcomp]
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
      (mul_ne_zero hGammaR (riemannZeta_ne_zero_of_one_le_re hs))

/-- Nonvanishing of `TauCeti.LFunctions.zetaEntireCompletion` on $\{\mathrm{Re}(s) \le 0\}$. -/
theorem zetaEntireCompletion_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) :
    TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
  rw [← TauCeti.LFunctions.zetaEntireCompletion_one_sub]
  exact zetaEntireCompletion_ne_zero_of_one_le_re (by simp; linarith)

/-- Nonvanishing of `TauCeti.LFunctions.zetaEntireCompletion` on the entire real line. -/
theorem zetaEntireCompletion_ne_zero_of_real (x : ℝ) :
    TauCeti.LFunctions.zetaEntireCompletion (x : ℂ) ≠ 0 := by
  rcases le_or_gt x 0 with hle0 | hgt0
  · exact zetaEntireCompletion_ne_zero_of_re_le_zero (by simpa using hle0)
  · rcases le_or_gt 1 x with hge1 | hlt1
    · exact zetaEntireCompletion_ne_zero_of_one_le_re (by simpa using hge1)
    · have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt0.ne'
      have hx1 : (x : ℂ) ≠ 1 := fun h ↦ by
        have : x = 1 := by exact_mod_cast h
        linarith
      rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hx0 hx1]
      have hGammaR : Complex.Gammaℝ (x : ℂ) ≠ 0 :=
        Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using hgt0)
      have hcomp : completedRiemannZeta (x : ℂ) = Complex.Gammaℝ (x : ℂ) * riemannZeta (x : ℂ) := by
        rw [riemannZeta_def_of_ne_zero hx0, mul_div_cancel₀ _ hGammaR]
      have hzeta : riemannZeta (x : ℂ) ≠ 0 := by
        intro h0
        have hlt := TauCeti.riemannZeta_lt_zero hgt0 hlt1
        rw [h0] at hlt
        exact lt_irrefl (0 : ℂ) hlt
      rw [hcomp]
      exact mul_ne_zero (mul_ne_zero hx0 (sub_ne_zero.mpr hx1)) (mul_ne_zero hGammaR hzeta)

/-- Conjugation symmetry of `logDeriv` for a function commuting with complex conjugation. -/
theorem logDeriv_conj_of_conj_eq {f : ℂ → ℂ} (hconj : ∀ z : ℂ, f (conj z) = conj (f z)) (s : ℂ) :
    logDeriv f (conj s) = conj (logDeriv f s) := by
  have heq : f = conj ∘ f ∘ conj := funext fun z ↦ by
    simp [Function.comp_def, hconj z]
  conv_lhs => rw [heq]
  rw [logDeriv_apply, logDeriv_apply, deriv_conj_conj]
  simp

/-- Conjugation symmetry of `meromorphicOrderAt` for a function commuting with conjugation. -/
theorem meromorphicOrderAt_conj_of_conj_eq {f : ℂ → ℂ}
    (hconj : ∀ z : ℂ, f (conj z) = conj (f z)) (s : ℂ) :
    meromorphicOrderAt f (conj s) = meromorphicOrderAt f s := by
  have heq : (conj ∘ f ∘ conj) = f := funext fun z ↦ by
    simp [Function.comp_def, hconj z]
  simpa only [heq] using (TauCeti.meromorphicOrderAt_conj_conj (f := f) (x := s)).symm

/-! ### Rectangle frontier and general meromorphic argument principle -/

/-- The frontier of `Complex.Rectangle (1/2 - T * I) (A + T * I)` equals `halfRectBoundary A T`. -/
theorem frontier_rectangle_halfRect {A T : ℝ} (hA : 1 / 2 ≤ A) (hT : 0 ≤ T) :
    frontier (Complex.Rectangle ((1 / 2 : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I)) =
      halfRectBoundary A T := by
  rw [Complex.frontier_rectangle]
  have hzre : ((1 / 2 : ℂ) - (T : ℂ) * I).re = 1 / 2 := by simp
  have hzim : ((1 / 2 : ℂ) - (T : ℂ) * I).im = -T := by simp
  have hwre : ((A : ℂ) + (T : ℂ) * I).re = A := by simp
  have hwim : ((A : ℂ) + (T : ℂ) * I).im = T := by simp
  rw [hzre, hzim, hwre, hwim, uIcc_of_le hA, uIcc_of_le (by linarith : -T ≤ T)]
  ext s
  simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff, mem_halfRectBoundary_iff]

/-- The frontier of `Complex.Rectangle ((1 - A) - T * I) (A + T * I)` equals
`symmRectBoundary A T`. -/
theorem frontier_rectangle_symmRect {A T : ℝ} (hA : 1 / 2 ≤ A) (hT : 0 ≤ T) :
    frontier (Complex.Rectangle (((1 - A : ℝ) : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I)) =
      symmRectBoundary A T := by
  rw [Complex.frontier_rectangle]
  have hzre : (((1 - A : ℝ) : ℂ) - (T : ℂ) * I).re = 1 - A := by simp
  have hzim : (((1 - A : ℝ) : ℂ) - (T : ℂ) * I).im = -T := by simp
  have hwre : ((A : ℂ) + (T : ℂ) * I).re = A := by simp
  have hwim : ((A : ℂ) + (T : ℂ) * I).im = T := by simp
  rw [hzre, hzim, hwre, hwim, uIcc_of_le (by linarith : 1 - A ≤ A),
    uIcc_of_le (by linarith : -T ≤ T)]
  ext s
  simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff, mem_symmRectBoundary_iff]

/-- Contour integral around the half-rectangle boundary expressed in terms of
`polygonalContourIntegral` and the critical-line vertical integral. -/
theorem integral_rectBoundary_halfRect {f : ℂ → ℂ} {A T : ℝ} (hA : 1 / 2 ≤ A) (hT : 0 ≤ T)
    (hf : ContinuousOn f (halfRectBoundary A T)) :
    (∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary ((1 / 2 : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I)) t •
        f (Complex.rectBoundary ((1 / 2 : ℂ) - (T : ℂ) * I) ((A : ℂ) + (T : ℂ) * I) t)) =
      polygonalContourIntegral f A T -
        I * (∫ t : ℝ in (-T)..T, f ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  rw [Complex.integral_rectBoundary (by rw [frontier_rectangle_halfRect hA hT]; exact hf)]
  have hzre : ((1 / 2 : ℂ) - (T : ℂ) * I).re = 1 / 2 := by simp
  have hzim : ((1 / 2 : ℂ) - (T : ℂ) * I).im = -T := by simp
  have hwre : ((A : ℂ) + (T : ℂ) * I).re = A := by simp
  have hwim : ((A : ℂ) + (T : ℂ) * I).im = T := by simp
  rw [hzre, hzim, hwre, hwim, polygonalContourIntegral_def]
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- General rectangle argument principle for globally meromorphic functions that have no removable
singularities outside an optional interior finite set `S_extra` and are regular and nonvanishing on
the rectangle frontier. -/
theorem argumentPrinciple_rectBoundary_of_meromorphic {f : ℂ → ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hf : Meromorphic f) (hnt : ∀ s : ℂ, meromorphicOrderAt f s ≠ ⊤)
    (hfr : IsRegularNonvanishingOn f (frontier (Complex.Rectangle z w)))
    (S_extra : Finset ℂ)
    (hS_extra_fr : ∀ s ∈ S_extra, s ∉ frontier (Complex.Rectangle z w))
    (hclean : ∀ x ∈ Complex.Rectangle z w, x ∉ S_extra →
      meromorphicOrderAt f x = 0 → AnalyticAt ℂ f x ∧ f x ≠ 0) :
    (∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) t • logDeriv f (Complex.rectBoundary z w t)) =
      2 * (Real.pi : ℂ) * I *
        (∑ᶠ s : ℂ, Set.indicator (Complex.Rectangle z w)
          (fun u ↦ ((meromorphicOrderAt f u).untop₀ : ℂ)) s) := by
  classical
  have hK : IsCompact (Complex.Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin_supp :
      (Complex.Rectangle z w ∩ Function.support (MeromorphicOn.divisor f Set.univ)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact hK (subset_univ _) subset_rfl
  let S : Finset ℂ := hfin_supp.toFinset ∪ S_extra
  have hmem_S_iff {s : ℂ} (hsR : s ∈ Complex.Rectangle z w) (hs_ord : meromorphicOrderAt f s ≠ 0) :
      s ∈ S := by
    refine Finset.mem_union_left _ (hfin_supp.mem_toFinset.mpr ⟨hsR, ?_⟩)
    rw [Function.mem_support, MeromorphicOn.divisor_apply (meromorphicOn_univ.mpr hf) (mem_univ s)]
    intro h0
    have htop := hnt s
    have hcoe : (meromorphicOrderAt f s : WithTop ℤ) =
        (((meromorphicOrderAt f s).untop₀ : ℤ) : WithTop ℤ) :=
      (WithTop.coe_untop₀_of_ne_top htop).symm
    rw [h0] at hcoe
    exact hs_ord hcoe
  have hS_fr : ∀ s ∈ S, s ∉ frontier (Complex.Rectangle z w) := by
    intro s hs hmem_fr
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · have hsupp := (hfin_supp.mem_toFinset.mp hs1).2
      rw [Function.mem_support,
        MeromorphicOn.divisor_apply (meromorphicOn_univ.mpr hf) (mem_univ s)] at hsupp
      have ⟨han, hne⟩ := (isRegularNonvanishingOn_iff _ _).mp hfr s hmem_fr
      have h0 : meromorphicOrderAt f s = 0 := by
        rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]; rfl
      simp [h0] at hsupp
    · exact hS_extra_fr s hs2 hmem_fr
  have hball_ex (x : ℂ) (hx : x ∈ Complex.Rectangle z w) :
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, y ∉ S → AnalyticAt ℂ f y ∧ f y ≠ 0 := by
    by_cases hxS : x ∈ S
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, meromorphicOrderAt f x = n :=
        ⟨(meromorphicOrderAt f x).untop₀, (WithTop.coe_untop₀_of_ne_top (hnt x)).symm⟩
      obtain ⟨g, hgan, hgne, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf x)).mp hn
      have hge : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ g y ∧ g y ≠ 0 :=
        hgan.eventually_analyticAt.and (hgan.continuousAt.eventually_ne hgne)
      rw [eventually_nhdsWithin_iff] at hfg
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hge.and hfg)
      refine ⟨r, hr, fun y hy hyS ↦ ?_⟩
      have hyx : y ≠ x := fun h ↦ hyS (h ▸ hxS)
      have hsub : y - x ≠ 0 := sub_ne_zero.mpr hyx
      have hball_y := hball y hy
      have heq_nhds : f =ᶠ[𝓝 y] fun u ↦ (u - x) ^ n * g u := by
        filter_upwards [Filter.inter_mem (isOpen_ball.mem_nhds hy)
          ((isOpen_ne (x := x)).mem_nhds hyx)] with u hu
        exact (hball u hu.1).2 hu.2
      have hpow_an : AnalyticAt ℂ (fun u ↦ (u - x) ^ n) y :=
        (analyticAt_id.sub analyticAt_const).zpow hsub
      refine ⟨(hpow_an.mul hball_y.1.1).congr heq_nhds.symm, ?_⟩
      rw [hball_y.2 hyx]
      exact mul_ne_zero (zpow_ne_zero n hsub) hball_y.1.2
    · have hord0 : meromorphicOrderAt f x = 0 := by
        by_contra hne
        exact hxS (hmem_S_iff hx hne)
      have hnotE : x ∉ S_extra := fun h ↦ hxS (Finset.mem_union_right _ h)
      have ⟨hfan, hfne⟩ := hclean x hx hnotE hord0
      have hev : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y ∧ f y ≠ 0 :=
        hfan.eventually_analyticAt.and (hfan.continuousAt.eventually_ne hfne)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      exact ⟨r, hr, fun y hy _ ↦ hball y hy⟩
  choose r hr_pos hr_prop using hball_ex
  let U : Set ℂ := ⋃ (x : ℂ) (hx : x ∈ Complex.Rectangle z w), ball x (r x hx)
  have hU_open : IsOpen U := isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ isOpen_ball
  have hRU : Complex.Rectangle z w ⊆ U := fun x hx ↦
    mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, mem_ball_self (hr_pos x hx)⟩⟩
  have hoff : ∀ y ∈ U, y ∉ S → AnalyticAt ℂ f y ∧ f y ≠ 0 := by
    intro y hy hyS
    rcases mem_iUnion.mp hy with ⟨x, hy'⟩
    rcases mem_iUnion.mp hy' with ⟨hx, hyball⟩
    exact hr_prop x hx y hyball hyS
  have hap := TauCeti.Contour.argumentPrinciple_rectBoundary (f := f) (S := S) (U := U)
    (ord := fun s ↦ (meromorphicOrderAt f s).untop₀) hre him hU_open hRU hoff
    (fun s _ _ ↦ hf s) (fun s _ _ ↦ (WithTop.coe_untop₀_of_ne_top (hnt s)).symm) hS_fr
  rw [hap]
  congr 1
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun s hs ↦ ?_]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsR : s ∈ Complex.Rectangle z w <;> simp [Set.indicator, hsR]
  · simp only [Function.mem_support, ne_eq] at hs
    by_cases hsR : s ∈ Complex.Rectangle z w
    · simp only [Set.indicator_of_mem hsR, Int.cast_eq_zero] at hs
      refine hmem_S_iff hsR fun h0 ↦ hs ?_
      simp [h0]
    · simp [Set.indicator_of_notMem hsR] at hs

/-! ### Explicit scattering half-factor and scattering determinant -/

/-- The explicit scattering half-factor $H_{h, Q}(s)$ whose ratio $H_{h, Q}(1 - s) / H_{h, Q}(s)$
recovers the congruence Eisenstein scattering determinant $\varphi_{h, Q}(s)$. -/
noncomputable def scatteringHalfFactor (h Q : ℕ) (s : ℂ) : ℂ :=
  (h : ℂ) ^ s * (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ s + 1)) *
    TauCeti.LFunctions.zetaEntireCompletion (2 * s) / (s * (2 * s - 1))

/-- Defining formula for `AutomorphicForm.scatteringHalfFactor`. -/
lemma scatteringHalfFactor_def (h Q : ℕ) (s : ℂ) :
    scatteringHalfFactor h Q s =
      (h : ℂ) ^ s * (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ s + 1)) *
        TauCeti.LFunctions.zetaEntireCompletion (2 * s) / (s * (2 * s - 1)) := rfl

/-- The explicit Eisenstein scattering determinant $\varphi_{h, Q}(s)$ for a cofinite one-cusp
congruence group of level $N = h^2 Q$, expressed via `TauCeti.LFunctions.zetaEntireCompletion` so
that it is everywhere free of removable singularities and satisfies $\varphi_{h, Q}(1/2) = -1$. -/
noncomputable def scatteringDet (h Q : ℕ) (s : ℂ) : ℂ :=
  (h : ℂ) ^ (1 - 2 * s) *
    (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
    (s / (s - 1)) *
    (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
      TauCeti.LFunctions.zetaEntireCompletion (2 * s))

/-- Defining formula for `AutomorphicForm.scatteringDet`. -/
lemma scatteringDet_def (h Q : ℕ) (s : ℂ) :
    scatteringDet h Q s =
      (h : ℂ) ^ (1 - 2 * s) *
        (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
        (s / (s - 1)) *
        (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
          TauCeti.LFunctions.zetaEntireCompletion (2 * s)) := rfl

/-- Value of `scatteringDet h Q` at $s = 1 / 2$: $\varphi_{h, Q}(1 / 2) = -1$. -/
theorem scatteringDet_one_half (h Q : ℕ) :
    scatteringDet h Q (1 / 2) = -1 := by
  rw [scatteringDet_def]
  have h1 : (1 - 2 * (1 / 2 : ℂ)) = 0 := by ring
  have h2 : (1 - (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by ring
  have h3 : (2 * (1 / 2 : ℂ) - 1) = 0 := by ring
  have h4 : (2 * (1 / 2 : ℂ)) = 1 := by ring
  have hprod : (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 / 2 : ℂ) + 1) / ((p : ℂ) ^ (1 / 2 : ℂ) + 1)) =
      1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact div_self (prime_cpow_add_one_ne_zero hprime (by norm_num))
  rw [h1, h2, h3, h4, Complex.cpow_zero, hprod, TauCeti.LFunctions.zetaEntireCompletion_zero,
    TauCeti.LFunctions.zetaEntireCompletion_one]
  norm_num

/-- Conjugation symmetry of `scatteringHalfFactor`. -/
theorem scatteringHalfFactor_conj {h Q : ℕ} (hh : 0 < h) (s : ℂ) :
    scatteringHalfFactor h Q (conj s) = conj (scatteringHalfFactor h Q s) := by
  have h2s : 2 * conj s = conj (2 * s) := by rw [map_mul, map_ofNat]
  rw [scatteringHalfFactor_def, scatteringHalfFactor_def, map_div₀, map_mul, map_mul, map_mul,
    map_sub, map_one, map_prod, natCast_cpow_conj hh s, h2s, zetaEntireCompletion_conj]
  congr 2
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  rw [map_add, map_one, natCast_cpow_conj hp_pos s]

/-- Conjugation symmetry of `scatteringDet`. -/
theorem scatteringDet_conj {h Q : ℕ} (hh : 0 < h) (s : ℂ) :
    scatteringDet h Q (conj s) = conj (scatteringDet h Q s) := by
  rw [scatteringDet_def, scatteringDet_def, map_mul, map_mul, map_mul, map_div₀, map_div₀, map_prod]
  have h2s : 2 * conj s = conj (2 * s) := by rw [map_mul, map_ofNat]
  have h1 : (h : ℂ) ^ (1 - 2 * conj s) = conj ((h : ℂ) ^ (1 - 2 * s)) := by
    rw [show (1 - 2 * conj s : ℂ) = conj (1 - 2 * s) by rw [map_sub, map_one, h2s],
      natCast_cpow_conj hh]
  have h2 : (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - conj s) + 1) / ((p : ℂ) ^ conj s + 1)) =
      ∏ p ∈ Q.primeFactors, conj (((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    rw [map_div₀, map_add, map_add, map_one,
      show (1 - conj s : ℂ) = conj (1 - s) by rw [map_sub, map_one],
      natCast_cpow_conj hp_pos (1 - s), natCast_cpow_conj hp_pos s]
  have h3 : conj s / (conj s - 1) = conj s / conj (s - 1) := by rw [map_sub, map_one]
  have h4 : TauCeti.LFunctions.zetaEntireCompletion (2 * conj s - 1) =
      conj (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1)) := by
    rw [show 2 * conj s - 1 = conj (2 * s - 1) by rw [map_sub, map_one, h2s],
      zetaEntireCompletion_conj]
  have h5 : TauCeti.LFunctions.zetaEntireCompletion (2 * conj s) =
      conj (TauCeti.LFunctions.zetaEntireCompletion (2 * s)) := by
    rw [h2s, zetaEntireCompletion_conj]
  rw [h1, h2, h3, h4, h5]

/-- Factorization $\varphi_{h, Q}(s) = H_{h, Q}(1 - s) / H_{h, Q}(s)$ away from $\{1/2, 1\}$. -/
theorem scatteringDet_eq_halfFactor_ratio {h Q : ℕ} (hh : 0 < h) {s : ℂ}
    (hs12 : s ≠ 1 / 2) (hs1 : s ≠ 1) :
    scatteringDet h Q s = scatteringHalfFactor h Q (1 - s) / scatteringHalfFactor h Q s := by
  have hhC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hpow : (h : ℂ) ^ (1 - s) / (h : ℂ) ^ s = (h : ℂ) ^ (1 - 2 * s) := by
    rw [← Complex.cpow_sub _ _ hhC]; congr 1; ring
  have hxi : TauCeti.LFunctions.zetaEntireCompletion (2 * (1 - s)) =
      TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) := by
    rw [← TauCeti.LFunctions.zetaEntireCompletion_one_sub]
    congr 1; ring
  have h2s1 : 2 * s - 1 ≠ 0 := fun h ↦ hs12 (by linear_combination h / 2)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h1_2s : 2 * (1 - s) - 1 = -(2 * s - 1) := by ring
  rw [scatteringHalfFactor_def, scatteringHalfFactor_def, scatteringDet_def, hxi, h1_2s,
    Finset.prod_div_distrib]
  have hrat : (s * (2 * s - 1)) / ((1 - s) * -(2 * s - 1)) = s / (s - 1) := by
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [eq_div_iff hs1', div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero h1s (neg_ne_zero.mpr h2s1))]
    ring
  calc (h : ℂ) ^ (1 - 2 * s) *
          ((∏ x ∈ Q.primeFactors, ((x : ℂ) ^ (1 - s) + 1)) /
            ∏ x ∈ Q.primeFactors, ((x : ℂ) ^ s + 1)) *
          (s / (s - 1)) *
          (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
            TauCeti.LFunctions.zetaEntireCompletion (2 * s))
      = ((h : ℂ) ^ (1 - s) / (h : ℂ) ^ s) *
          ((∏ x ∈ Q.primeFactors, ((x : ℂ) ^ (1 - s) + 1)) /
            ∏ x ∈ Q.primeFactors, ((x : ℂ) ^ s + 1)) *
          ((s * (2 * s - 1)) / ((1 - s) * -(2 * s - 1))) *
          (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
            TauCeti.LFunctions.zetaEntireCompletion (2 * s)) := by rw [hpow, hrat]
    _ = ((h : ℂ) ^ (1 - s) * (∏ x ∈ Q.primeFactors, ((x : ℂ) ^ (1 - s) + 1)) *
            TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
            ((1 - s) * -(2 * s - 1))) /
          ((h : ℂ) ^ s * (∏ x ∈ Q.primeFactors, ((x : ℂ) ^ s + 1)) *
            TauCeti.LFunctions.zetaEntireCompletion (2 * s) /
            (s * (2 * s - 1))) := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ring

/-! ### Analyticity, meromorphy, and orders of `scatteringHalfFactor` and `scatteringDet` -/

private lemma analyticAt_eulerProd_num (Q : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∏ p ∈ Q.primeFactors, ((p : ℂ) ^ z + 1)) s := by
  refine Finset.analyticAt_fun_prod _ fun p hp ↦ ?_
  exact (analyticAt_natCast_cpow (Nat.prime_of_mem_primeFactors hp).pos s).add analyticAt_const

private lemma analyticAt_zetaEntireCompletion_two_mul (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z)) s := by
  have h1 := (analyticOnNhd_univ_iff_differentiable.mpr
    TauCeti.LFunctions.differentiable_zetaEntireCompletion) (2 * s) (mem_univ _)
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) s := analyticAt_const.mul analyticAt_id
  exact h1.fun_comp hlin

private lemma analyticAt_zetaEntireCompletion_two_mul_sub_one (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1)) s := by
  have h1 := (analyticOnNhd_univ_iff_differentiable.mpr
    TauCeti.LFunctions.differentiable_zetaEntireCompletion) (2 * s - 1) (mem_univ _)
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ 2 * z - 1) s :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact h1.comp (f := fun z : ℂ ↦ 2 * z - 1) hlin

private lemma analyticAt_natCast_cpow_one_sub_two_mul {n : ℕ} (hn : 0 < n) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (n : ℂ) ^ (1 - 2 * z)) s := by
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ 1 - 2 * z) s :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact (analyticAt_natCast_cpow hn (1 - 2 * s)).comp (f := fun z : ℂ ↦ 1 - 2 * z) hlin

/-- The numerator of `scatteringHalfFactor h Q` is entire. -/
private lemma analyticAt_halfFactorNum {h Q : ℕ} (hh : 0 < h) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (h : ℂ) ^ z * (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ z + 1)) *
      TauCeti.LFunctions.zetaEntireCompletion (2 * z)) s :=
  ((analyticAt_natCast_cpow hh s).mul (analyticAt_eulerProd_num Q s)).mul
    (analyticAt_zetaEntireCompletion_two_mul s)

/-- `scatteringHalfFactor h Q` is globally meromorphic. -/
theorem meromorphic_scatteringHalfFactor {h Q : ℕ} (hh : 0 < h) :
    Meromorphic (scatteringHalfFactor h Q) := by
  intro s
  have heq : scatteringHalfFactor h Q = fun z ↦
      ((h : ℂ) ^ z * (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ z + 1)) *
        TauCeti.LFunctions.zetaEntireCompletion (2 * z)) / (z * (2 * z - 1)) :=
    funext (scatteringHalfFactor_def h Q)
  rw [heq]
  exact (analyticAt_halfFactorNum hh s).meromorphicAt.div
    ((analyticAt_id.mul ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)).meromorphicAt)

/-- `scatteringHalfFactor h Q` is analytic away from $0$ and $1 / 2$. -/
theorem analyticAt_scatteringHalfFactor {h Q : ℕ} (hh : 0 < h) {s : ℂ}
    (hs0 : s ≠ 0) (hs12 : s ≠ 1 / 2) :
    AnalyticAt ℂ (scatteringHalfFactor h Q) s := by
  have heq : scatteringHalfFactor h Q = fun z ↦
      ((h : ℂ) ^ z * (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ z + 1)) *
        TauCeti.LFunctions.zetaEntireCompletion (2 * z)) / (z * (2 * z - 1)) :=
    funext (scatteringHalfFactor_def h Q)
  rw [heq]
  have hden : s * (2 * s - 1) ≠ 0 :=
    mul_ne_zero hs0 (fun h ↦ hs12 (by linear_combination h / 2))
  exact (analyticAt_halfFactorNum hh s).div
    (analyticAt_id.mul ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)) hden

/-- `scatteringHalfFactor h Q` is nonvanishing on
$\{\mathrm{Re}(s) \ge 1 / 2\} \setminus \{1 / 2\}$. -/
theorem scatteringHalfFactor_ne_zero_of_half_le_re {h Q : ℕ} (hh : 0 < h) {s : ℂ}
    (hre : 1 / 2 ≤ s.re) (hs12 : s ≠ 1 / 2) :
    scatteringHalfFactor h Q s ≠ 0 := by
  rw [scatteringHalfFactor_def]
  have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hre
  have hden : s * (2 * s - 1) ≠ 0 :=
    mul_ne_zero hs0 (fun h ↦ hs12 (by linear_combination h / 2))
  have hprod : (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ s + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      prime_cpow_add_one_ne_zero (Nat.prime_of_mem_primeFactors hp) (by linarith)
  have hxi : TauCeti.LFunctions.zetaEntireCompletion (2 * s) ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_one_le_re (by simp; linarith)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (natCast_cpow_ne_zero hh s) hprod) hxi) hden

/-- `scatteringHalfFactor h Q` is nonvanishing on $\{\mathrm{Re}(s) < 0\}$. -/
theorem scatteringHalfFactor_ne_zero_of_re_lt_zero {h Q : ℕ} (hh : 0 < h) {s : ℂ}
    (hre : s.re < 0) :
    scatteringHalfFactor h Q s ≠ 0 := by
  rw [scatteringHalfFactor_def]
  have hs0 : s ≠ 0 := fun h ↦ by subst h; simp at hre
  have h2s1 : 2 * s - 1 ≠ 0 := fun h ↦ by
    have : s.re = 1 / 2 := by
      have := congrArg Complex.re h
      simp at this; linarith
    linarith
  have hprod : (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ s + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      prime_cpow_add_one_ne_zero (Nat.prime_of_mem_primeFactors hp) hre.ne
  have hxi : TauCeti.LFunctions.zetaEntireCompletion (2 * s) ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_re_le_zero (by simp; linarith)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (natCast_cpow_ne_zero hh s) hprod) hxi)
    (mul_ne_zero hs0 h2s1)

/-- `scatteringHalfFactor h Q` is nonvanishing on $\mathbb{R} \setminus \{0, 1 / 2\}$. -/
theorem scatteringHalfFactor_ne_zero_of_real {h Q : ℕ} (hh : 0 < h) {x : ℝ}
    (hx0 : x ≠ 0) (hx12 : x ≠ 1 / 2) :
    scatteringHalfFactor h Q (x : ℂ) ≠ 0 := by
  rw [scatteringHalfFactor_def]
  have hx0C : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have h2x1 : 2 * (x : ℂ) - 1 ≠ 0 := fun h ↦ hx12 (by
    have := congrArg Complex.re h; simp at this; linarith)
  have hprod : (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (x : ℂ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      prime_cpow_add_one_ne_zero_of_real (Nat.prime_of_mem_primeFactors hp) x
  have hxi : TauCeti.LFunctions.zetaEntireCompletion (2 * (x : ℂ)) ≠ 0 := by
    rw [show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; rfl]
    exact zetaEntireCompletion_ne_zero_of_real (2 * x)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (natCast_cpow_ne_zero hh (x : ℂ)) hprod) hxi)
    (mul_ne_zero hx0C h2x1)

/-- Simple pole of `scatteringHalfFactor h Q` at $s = 0$. -/
theorem meromorphicOrderAt_scatteringHalfFactor_zero {h Q : ℕ} (hh : 0 < h) :
    meromorphicOrderAt (scatteringHalfFactor h Q) 0 = (-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphic_scatteringHalfFactor hh 0)]
  let g : ℂ → ℂ := fun z ↦
    ((h : ℂ) ^ z * (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ z + 1)) *
      TauCeti.LFunctions.zetaEntireCompletion (2 * z)) / (2 * z - 1)
  have hg_an : AnalyticAt ℂ g 0 :=
    (analyticAt_halfFactorNum hh 0).div
      ((analyticAt_const.mul analyticAt_id).sub analyticAt_const) (by norm_num)
  have hg_ne : g 0 ≠ 0 := by
    dsimp [g]
    have hprod : (∏ _p ∈ Q.primeFactors, ((1 : ℂ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
    simp only [Complex.cpow_zero, one_mul, mul_zero,
      TauCeti.LFunctions.zetaEntireCompletion_zero, mul_one]
    exact div_ne_zero hprod (by norm_num)
  refine ⟨g, hg_an, hg_ne, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  rw [scatteringHalfFactor_def, sub_zero, zpow_neg_one]
  simp only [g, div_eq_mul_inv, mul_inv]
  ring

/-- Simple pole of `scatteringHalfFactor h Q` at $s = 1 / 2$. -/
theorem meromorphicOrderAt_scatteringHalfFactor_half {h Q : ℕ} (hh : 0 < h) :
    meromorphicOrderAt (scatteringHalfFactor h Q) (1 / 2) = (-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphic_scatteringHalfFactor hh (1 / 2))]
  let g : ℂ → ℂ := fun z ↦
    ((h : ℂ) ^ z * (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ z + 1)) *
      TauCeti.LFunctions.zetaEntireCompletion (2 * z)) / (2 * z)
  have hg_an : AnalyticAt ℂ g (1 / 2) :=
    (analyticAt_halfFactorNum hh (1 / 2)).div
      (analyticAt_const.mul analyticAt_id) (by norm_num)
  have hg_ne : g (1 / 2) ≠ 0 := by
    dsimp [g]
    have hprod : (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 / 2 : ℂ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        prime_cpow_add_one_ne_zero (Nat.prime_of_mem_primeFactors hp) (by norm_num)
    have h212 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by ring
    rw [h212, TauCeti.LFunctions.zetaEntireCompletion_one, mul_one, div_one]
    exact mul_ne_zero (natCast_cpow_ne_zero hh (1 / 2)) hprod
  refine ⟨g, hg_an, hg_ne, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  rw [scatteringHalfFactor_def, zpow_neg_one]
  have h2z : 2 * z - 1 = 2 * (z - 1 / 2) := by ring
  rw [h2z]
  simp only [g, div_eq_mul_inv, mul_inv]
  ring

/-- `scatteringHalfFactor h Q` has finite meromorphic order everywhere. -/
theorem meromorphicOrderAt_scatteringHalfFactor_ne_top {h Q : ℕ} (hh : 0 < h) (s : ℂ) :
    meromorphicOrderAt (scatteringHalfFactor h Q) s ≠ ⊤ := by
  have h1 : meromorphicOrderAt (scatteringHalfFactor h Q) 1 = 0 := by
    have han := analyticAt_scatteringHalfFactor (Q := Q) hh one_ne_zero (by norm_num)
    have hne := scatteringHalfFactor_ne_zero_of_half_le_re (Q := Q) hh (s := 1)
      (by norm_num) (by norm_num)
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]; rfl
  have hm := meromorphicOn_univ.mpr (meromorphic_scatteringHalfFactor (Q := Q) hh)
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 1) (mem_univ s) (by simp [h1])

/-- `scatteringDet h Q` is globally meromorphic. -/
theorem meromorphic_scatteringDet {h Q : ℕ} (hh : 0 < h) :
    Meromorphic (scatteringDet h Q) := by
  intro s
  have heq : scatteringDet h Q = fun z ↦
      (h : ℂ) ^ (1 - 2 * z) *
        (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) *
        (z / (z - 1)) *
        (TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1) /
          TauCeti.LFunctions.zetaEntireCompletion (2 * z)) :=
    funext (scatteringDet_def h Q)
  rw [heq]
  have h1 : MeromorphicAt (fun z : ℂ ↦ (h : ℂ) ^ (1 - 2 * z)) s :=
    (analyticAt_natCast_cpow_one_sub_two_mul hh s).meromorphicAt
  have h2 : MeromorphicAt
      (fun z : ℂ ↦ ∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) s := by
    refine MeromorphicAt.fun_prod fun p hp ↦ ?_
    have hp_pos := (Nat.prime_of_mem_primeFactors hp).pos
    exact (((analyticAt_natCast_cpow hp_pos (1 - s)).comp
      (analyticAt_const.sub analyticAt_id)).add analyticAt_const).meromorphicAt.div
      ((analyticAt_natCast_cpow hp_pos s).add analyticAt_const).meromorphicAt
  have h3 : MeromorphicAt (fun z : ℂ ↦ z / (z - 1)) s :=
    analyticAt_id.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h4 : MeromorphicAt
      (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1) /
        TauCeti.LFunctions.zetaEntireCompletion (2 * z)) s :=
    (analyticAt_zetaEntireCompletion_two_mul_sub_one s).meromorphicAt.div
      (analyticAt_zetaEntireCompletion_two_mul s).meromorphicAt
  exact ((h1.mul h2).mul h3).mul h4

/-- `scatteringDet h Q` is analytic on $\{\mathrm{Re}(s) \ge 1 / 2\} \setminus \{1\}$. -/
theorem analyticAt_scatteringDet_of_half_le_re {h Q : ℕ} (hh : 0 < h) {s : ℂ}
    (hre : 1 / 2 ≤ s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (scatteringDet h Q) s := by
  have heq : scatteringDet h Q = fun z ↦
      (h : ℂ) ^ (1 - 2 * z) *
        (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) *
        (z / (z - 1)) *
        (TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1) /
          TauCeti.LFunctions.zetaEntireCompletion (2 * z)) :=
    funext (scatteringDet_def h Q)
  rw [heq]
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (h : ℂ) ^ (1 - 2 * z)) s :=
    analyticAt_natCast_cpow_one_sub_two_mul hh s
  have h2 : AnalyticAt ℂ
      (fun z : ℂ ↦ ∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) s := by
    refine Finset.analyticAt_fun_prod _ fun p hp ↦ ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact (((analyticAt_natCast_cpow hprime.pos (1 - s)).comp
      (analyticAt_const.sub analyticAt_id)).add analyticAt_const).div
      ((analyticAt_natCast_cpow hprime.pos s).add analyticAt_const)
      (prime_cpow_add_one_ne_zero hprime (by linarith))
  have h3 : AnalyticAt ℂ (fun z : ℂ ↦ z / (z - 1)) s :=
    analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs1)
  have h4 : AnalyticAt ℂ
      (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1) /
        TauCeti.LFunctions.zetaEntireCompletion (2 * z)) s :=
    (analyticAt_zetaEntireCompletion_two_mul_sub_one s).div
      (analyticAt_zetaEntireCompletion_two_mul s)
      (zetaEntireCompletion_ne_zero_of_one_le_re (by simp; linarith))
  exact ((h1.mul h2).mul h3).mul h4

/-- Simple pole of `scatteringDet h Q` at $s = 1$. -/
theorem meromorphicOrderAt_scatteringDet_one {h Q : ℕ} (hh : 0 < h) :
    meromorphicOrderAt (scatteringDet h Q) 1 = (-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphic_scatteringDet hh 1)]
  let g : ℂ → ℂ := fun z ↦
    (h : ℂ) ^ (1 - 2 * z) *
      (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) * z *
      (TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1) /
        TauCeti.LFunctions.zetaEntireCompletion (2 * z))
  have hg_an : AnalyticAt ℂ g 1 := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (h : ℂ) ^ (1 - 2 * z)) 1 :=
      analyticAt_natCast_cpow_one_sub_two_mul hh 1
    have h2 : AnalyticAt ℂ
        (fun z : ℂ ↦ ∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) 1 := by
      refine Finset.analyticAt_fun_prod _ fun p hp ↦ ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact (((analyticAt_natCast_cpow hprime.pos (1 - 1)).comp
        (analyticAt_const.sub analyticAt_id)).add analyticAt_const).div
        ((analyticAt_natCast_cpow hprime.pos 1).add analyticAt_const)
        (prime_cpow_add_one_ne_zero hprime (by norm_num))
    have h4 : AnalyticAt ℂ
        (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1) /
          TauCeti.LFunctions.zetaEntireCompletion (2 * z)) 1 :=
      (analyticAt_zetaEntireCompletion_two_mul_sub_one 1).div
        (analyticAt_zetaEntireCompletion_two_mul 1)
        (zetaEntireCompletion_ne_zero_of_one_le_re (by norm_num))
    exact ((h1.mul h2).mul analyticAt_id).mul h4
  have hg_ne : g 1 ≠ 0 := by
    dsimp [g]
    have hprod : (∏ p ∈ Q.primeFactors,
        ((p : ℂ) ^ (1 - (1 : ℂ)) + 1) / ((p : ℂ) ^ (1 : ℂ) + 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      refine div_ne_zero (by norm_num) (prime_cpow_add_one_ne_zero hprime (by norm_num))
    have hxi1 : TauCeti.LFunctions.zetaEntireCompletion (2 * (1 : ℂ) - 1) ≠ 0 := by
      rw [show (2 * (1 : ℂ) - 1 : ℂ) = 1 by ring, TauCeti.LFunctions.zetaEntireCompletion_one]
      exact one_ne_zero
    have hxi2 : TauCeti.LFunctions.zetaEntireCompletion (2 * (1 : ℂ)) ≠ 0 :=
      zetaEntireCompletion_ne_zero_of_one_le_re (by norm_num)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (natCast_cpow_ne_zero hh _) hprod) one_ne_zero)
      (div_ne_zero hxi1 hxi2)
  refine ⟨g, hg_an, hg_ne, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [scatteringDet_def, zpow_neg_one]
  dsimp [g]; ring

/-- `scatteringDet h Q` has finite meromorphic order everywhere. -/
theorem meromorphicOrderAt_scatteringDet_ne_top {h Q : ℕ} (hh : 0 < h) (s : ℂ) :
    meromorphicOrderAt (scatteringDet h Q) s ≠ ⊤ := by
  have hm := meromorphicOn_univ.mpr (meromorphic_scatteringDet (Q := Q) hh)
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 1) (mem_univ s)
    (by rw [meromorphicOrderAt_scatteringDet_one hh]; simp)

/-- Nonvanishing of `scatteringDet h Q` on $\{\mathrm{Re}(s) > 1\}$. -/
theorem scatteringDet_ne_zero_of_one_lt_re {h Q : ℕ} (hh : 0 < h) {s : ℂ} (hs : 1 < s.re) :
    scatteringDet h Q s ≠ 0 := by
  rw [scatteringDet_def]
  have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; norm_num at hs)
  have hprod : (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact div_ne_zero
      (prime_cpow_add_one_ne_zero hprime (by simp; linarith))
      (prime_cpow_add_one_ne_zero hprime (by linarith))
  have hxi1 : TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_one_le_re (by simp; linarith)
  have hxi2 : TauCeti.LFunctions.zetaEntireCompletion (2 * s) ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_one_le_re (by simp; linarith)
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (natCast_cpow_ne_zero hh _) hprod) (div_ne_zero hs0 hs1))
    (div_ne_zero hxi1 hxi2)

/-- Nonvanishing of `scatteringDet h Q` on $(1 / 2, \infty) \setminus \{1\}$. -/
theorem scatteringDet_ne_zero_of_real {h Q : ℕ} (hh : 0 < h) {x : ℝ}
    (hx12 : 1 / 2 < x) (hx1 : x ≠ 1) :
    scatteringDet h Q (x : ℂ) ≠ 0 := by
  rw [scatteringDet_def]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hx1' : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx1 (by exact_mod_cast h))
  have hprod : (∏ p ∈ Q.primeFactors,
      ((p : ℂ) ^ (1 - (x : ℂ)) + 1) / ((p : ℂ) ^ (x : ℂ) + 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [show (1 - (x : ℂ) : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl]
    exact div_ne_zero
      (prime_cpow_add_one_ne_zero_of_real hprime (1 - x))
      (prime_cpow_add_one_ne_zero_of_real hprime x)
  have hxi1 : TauCeti.LFunctions.zetaEntireCompletion (2 * (x : ℂ) - 1) ≠ 0 := by
    rw [show (2 * (x : ℂ) - 1 : ℂ) = ((2 * x - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact zetaEntireCompletion_ne_zero_of_real (2 * x - 1)
  have hxi2 : TauCeti.LFunctions.zetaEntireCompletion (2 * (x : ℂ)) ≠ 0 := by
    rw [show (2 * (x : ℂ) : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; rfl]
    exact zetaEntireCompletion_ne_zero_of_real (2 * x)
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (natCast_cpow_ne_zero hh _) hprod) (div_ne_zero hx0 hx1'))
    (div_ne_zero hxi1 hxi2)

/-- The real scattering divisor of `scatteringDet h Q` vanishes identically for every $A$. -/
theorem realScatteringDivisor_scatteringDet {h Q : ℕ} (hh : 0 < h) (A : ℝ) :
    realScatteringDivisor (scatteringDet h Q) A = 0 := by
  refine realScatteringDivisor_eq_zero _ fun x hx12 _ hx1 ↦ ?_
  have han := analyticAt_scatteringDet_of_half_le_re (Q := Q) hh (s := (x : ℂ))
    (by simpa using hx12.le) (fun h0 ↦ hx1 (by exact_mod_cast h0))
  have hne := scatteringDet_ne_zero_of_real (Q := Q) hh hx12 hx1
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]; rfl

/-- Functional equation $\varphi_{h, Q}(z)\varphi_{h, Q}(1 - z) = 1$ whenever both factors have
vanishing meromorphic order. -/
theorem scatteringDet_functional_eq {h Q : ℕ} (hh : 0 < h) {z : ℂ}
    (hz1 : meromorphicOrderAt (scatteringDet h Q) z = 0)
    (hz2 : meromorphicOrderAt (scatteringDet h Q) (1 - z) = 0) :
    scatteringDet h Q z * scatteringDet h Q (1 - z) = 1 := by
  have hz_ne1 : z ≠ 1 := by
    rintro rfl
    rw [meromorphicOrderAt_scatteringDet_one hh] at hz1
    simp at hz1
  have hz_ne0 : z ≠ 0 := by
    rintro rfl
    rw [sub_zero, meromorphicOrderAt_scatteringDet_one hh] at hz2
    simp at hz2
  by_cases hz12 : z = 1 / 2
  · subst hz12
    have h12 : (1 - (1 / 2 : ℂ)) = 1 / 2 := by ring
    rw [h12, scatteringDet_one_half]; norm_num
  · have h1z_ne1 : 1 - z ≠ 1 := fun h ↦ hz_ne0 (by linear_combination -h)
    have h1z_ne12 : 1 - z ≠ 1 / 2 := fun h ↦ hz12 (by linear_combination -h)
    have hratio1 := scatteringDet_eq_halfFactor_ratio (Q := Q) hh hz12 hz_ne1
    have hratio2 := scatteringDet_eq_halfFactor_ratio (Q := Q) hh h1z_ne12 h1z_ne1
    rw [sub_sub_cancel] at hratio2
    have hH_ne (w : ℂ) (hw0 : w ≠ 0) (hw12 : w ≠ 1 / 2)
        (hord1w : meromorphicOrderAt (scatteringDet h Q) (1 - w) = 0) :
        scatteringHalfFactor h Q w ≠ 0 := by
      rcases lt_or_ge w.re (1 / 2) with hlt | hge
      · have han1 := analyticAt_scatteringDet_of_half_le_re (Q := Q) hh (s := 1 - w)
          (by simp; linarith) (fun h ↦ hw0 (by linear_combination -h))
        have hne1 : scatteringDet h Q (1 - w) ≠ 0 := by
          by_contra h0
          have hpos : 0 < analyticOrderAt (scatteringDet h Q) (1 - w) :=
            (han1.analyticOrderAt_ne_zero.mpr h0).bot_lt
          rw [han1.meromorphicOrderAt_eq] at hord1w
          cases hord : analyticOrderAt (scatteringDet h Q) (1 - w) with
          | top => rw [hord] at hord1w; simp at hord1w
          | coe n =>
            rw [hord] at hord1w
            simp only [ENat.map_natCast, WithTop.coe_eq_zero, Nat.cast_eq_zero] at hord1w
            subst hord1w
            rw [hord] at hpos
            exact lt_irrefl 0 hpos
        rw [scatteringDet_eq_halfFactor_ratio hh
          (fun h ↦ hw12 (by linear_combination -h)) (fun h ↦ hw0 (by linear_combination -h)),
          sub_sub_cancel] at hne1
        exact fun h0 ↦ hne1 (by rw [h0, zero_div])
      · exact scatteringHalfFactor_ne_zero_of_half_le_re hh hge hw12
    have hHz : scatteringHalfFactor h Q z ≠ 0 := hH_ne z hz_ne0 hz12 hz2
    have hH1z : scatteringHalfFactor h Q (1 - z) ≠ 0 :=
      hH_ne (1 - z) (sub_ne_zero.mpr (Ne.symm hz_ne1)) h1z_ne12 (by simpa using hz1)
    rw [hratio1, hratio2]
    field_simp [hHz, hH1z]

/-- Along the critical line $\mathrm{Re}(s) = 1 / 2$, `scatteringDet h Q` has unit modulus. -/
theorem norm_scatteringDet_criticalLine {h Q : ℕ} (hh : 0 < h) (t : ℝ) :
    ‖scatteringDet h Q ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = 1 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1s : 1 - s = conj s := by
    apply Complex.ext <;> simp [s]; norm_num
  have hre : 1 / 2 ≤ s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this
  have h1s1 : 1 - s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this
  have hprod1 : scatteringDet h Q s * scatteringDet h Q (1 - s) = 1 := by
    by_cases ht0 : t = 0
    · have hs12 : s = 1 / 2 := by simp [s, ht0]
      rw [hs12, show (1 - (1 / 2 : ℂ)) = 1 / 2 by ring, scatteringDet_one_half]; norm_num
    · have hs12 : s ≠ 1 / 2 := fun h ↦ ht0 (by simpa [s] using congrArg Complex.im h)
      have h1s12 : 1 - s ≠ 1 / 2 := fun h ↦ hs12 (by linear_combination -h)
      rw [scatteringDet_eq_halfFactor_ratio hh hs12 hs1,
        scatteringDet_eq_halfFactor_ratio hh h1s12 h1s1, sub_sub_cancel]
      have hHs : scatteringHalfFactor h Q s ≠ 0 :=
        scatteringHalfFactor_ne_zero_of_half_le_re hh hre hs12
      have hH1s : scatteringHalfFactor h Q (1 - s) ≠ 0 :=
        scatteringHalfFactor_ne_zero_of_half_le_re hh (by simp [s]; norm_num) h1s12
      field_simp [hHs, hH1s]
  rw [h1s, scatteringDet_conj hh] at hprod1
  have hsq : ‖scatteringDet h Q s‖ ^ 2 = 1 := by
    have hnorm := congrArg norm hprod1
    rw [norm_mul, Complex.norm_conj, norm_one, ← sq] at hnorm
    exact hnorm
  nlinarith [norm_nonneg (scatteringDet h Q s)]

/-- `scatteringDet h Q` satisfies `PaperLib.AutomorphicForm.IsEisensteinScatteringDet`. -/
theorem isEisensteinScatteringDet_scatteringDet {h Q : ℕ} (hh : 0 < h) :
    IsEisensteinScatteringDet (scatteringDet h Q) := by
  rw [isEisensteinScatteringDet_iff]
  refine ⟨meromorphic_scatteringDet hh, meromorphicOrderAt_scatteringDet_ne_top hh,
    fun s hs ↦ analyticAt_scatteringDet_of_half_le_re hh (by linarith)
      (fun h ↦ by subst h; norm_num at hs),
    meromorphicOrderAt_scatteringDet_one hh,
    fun s hre him ↦ analyticAt_scatteringDet_of_half_le_re hh hre.le
      (fun h ↦ him (by subst h; simp)),
    Or.inl (scatteringDet_one_half h Q),
    fun t ↦ ⟨analyticAt_scatteringDet_of_half_le_re hh (by simp)
      (fun h ↦ by have := congrArg Complex.re h; simp at this),
      norm_scatteringDet_criticalLine hh t⟩⟩

/-- Exact identity between `scatteringDet h Q` and the Gamma-weighted bottom-row Dirichlet series
on $\{\mathrm{Re}(s) > 1\}$ for any cofinite one-cusp congruence group of level $N = h^2 Q$. -/
theorem scatteringDet_eq_dirichletSeries {N h Q : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (hh : 0 < h) (hh24 : h ∣ 24) (hQ : 0 < Q) (hQsq : Squarefree Q) (hN : N = h ^ 2 * Q)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
      ‖bottomRowDirichletTerm Γ s c‖) ∧
    scatteringDet h Q s =
      (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
        bottomRowDirichletSeries Γ s := by
  obtain ⟨hsum, hdir⟩ := bottomRowDirichletSeries_congruence_oneCusp hΓ hcong hh hh24 hQ hQsq hN hs
  refine ⟨hsum, ?_⟩
  rw [hdir, scatteringDet_def]
  have h2s1_0 : 2 * s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h2s1_1 : 2 * s - 1 ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h2s_0 : 2 * s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h2s_1 : 2 * s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; norm_num at hs)
  have hGR1 : Complex.Gammaℝ (2 * s - 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGR2 : Complex.Gammaℝ (2 * s) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hcomp1 : completedRiemannZeta (2 * s - 1) =
      Complex.Gammaℝ (2 * s - 1) * riemannZeta (2 * s - 1) := by
    rw [riemannZeta_def_of_ne_zero h2s1_0, mul_div_cancel₀ _ hGR1]
  have hcomp2 : completedRiemannZeta (2 * s) =
      Complex.Gammaℝ (2 * s) * riemannZeta (2 * s) := by
    rw [riemannZeta_def_of_ne_zero h2s_0, mul_div_cancel₀ _ hGR2]
  have hxi_ratio :
      (s / (s - 1)) * (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
        TauCeti.LFunctions.zetaEntireCompletion (2 * s)) =
      (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
        (riemannZeta (2 * s - 1) / riemannZeta (2 * s)) := by
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul h2s1_0 h2s1_1,
      TauCeti.LFunctions.zetaEntireCompletion_eq_mul h2s_0 h2s_1,
      hcomp1, hcomp2]
    have hpi_ratio :
        Complex.Gammaℝ (2 * s - 1) / Complex.Gammaℝ (2 * s) =
          (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) := by
      rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
      have harg1 : (2 * s - 1) / 2 = s - 1 / 2 := by ring
      have harg2 : (2 * s) / 2 = s := by ring
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hpow : (Real.pi : ℂ) ^ (-(2 * s - 1) / 2) / (Real.pi : ℂ) ^ (-(2 * s) / 2) =
          (Real.sqrt Real.pi : ℂ) := by
        rw [← Complex.cpow_sub _ _ hpiC,
          show -(2 * s - 1) / 2 - -(2 * s) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
      rw [harg1, harg2, mul_div_mul_comm, hpow]
    have hpoly :
        (s / (s - 1)) * (((2 * s - 1) * (2 * s - 1 - 1)) / ((2 * s) * (2 * s - 1))) = 1 := by
      rw [← mul_div_mul_comm,
        div_eq_one_iff_eq (mul_ne_zero hs1 (mul_ne_zero (mul_ne_zero two_ne_zero hs0) h2s1_0))]
      ring
    calc (s / (s - 1)) *
          ((2 * s - 1) * (2 * s - 1 - 1) * (Complex.Gammaℝ (2 * s - 1) * riemannZeta (2 * s - 1)) /
            (2 * s * (2 * s - 1) * (Complex.Gammaℝ (2 * s) * riemannZeta (2 * s))))
        = ((s / (s - 1)) * (((2 * s - 1) * (2 * s - 1 - 1)) / ((2 * s) * (2 * s - 1)))) *
            (Complex.Gammaℝ (2 * s - 1) / Complex.Gammaℝ (2 * s)) *
            (riemannZeta (2 * s - 1) / riemannZeta (2 * s)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
            (riemannZeta (2 * s - 1) / riemannZeta (2 * s)) := by
          rw [hpoly, one_mul, hpi_ratio]
  calc (h : ℂ) ^ (1 - 2 * s) *
        (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
        (s / (s - 1)) *
        (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
          TauCeti.LFunctions.zetaEntireCompletion (2 * s))
      = (h : ℂ) ^ (1 - 2 * s) *
          (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
          ((s / (s - 1)) * (TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) /
            TauCeti.LFunctions.zetaEntireCompletion (2 * s))) := by ring
    _ = (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
          ((h : ℂ) ^ (1 - 2 * s) *
            (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
            (riemannZeta (2 * s - 1) / riemannZeta (2 * s))) := by rw [hxi_ratio]; ring

/-! ### Half-rectangle argument principle for `scatteringDet h Q` -/

/-- Half-rectangle argument-principle identity for `scatteringDet h Q`. -/
theorem scatteringDet_argumentPrinciple {h Q : ℕ} (hh : 0 < h) :
    ∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T →
      IsRegularNonvanishingOn (scatteringDet h Q) (halfRectBoundary A T) →
      (1 / (4 * (Real.pi : ℂ) * I)) *
          polygonalContourIntegral (logDeriv (scatteringDet h Q)) A T =
        (scatteringZeroCountInStrip (scatteringDet h Q) A T : ℂ) - 1 / 2 +
          (realScatteringDivisor (scatteringDet h Q) A : ℂ) / 2 +
          (1 / (4 * (Real.pi : ℂ))) *
            ∫ t : ℝ in (-T)..T, logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  classical
  intro A T hA1 _ hT hreg
  let φ := scatteringDet h Q
  let z : ℂ := (1 / 2 : ℂ) - (T : ℂ) * I
  let w : ℂ := (A : ℂ) + (T : ℂ) * I
  have hre : z.re ≤ w.re := by simp [z, w]; linarith
  have him : z.im ≤ w.im := by simp [z, w]; linarith
  have hfr_eq : frontier (Complex.Rectangle z w) = halfRectBoundary A T :=
    frontier_rectangle_halfRect (by linarith) hT.le
  have hcont_ld : ContinuousOn (logDeriv φ) (halfRectBoundary A T) := by
    intro s hs
    have ⟨han, hne⟩ := (isRegularNonvanishingOn_iff _ _).mp hreg s hs
    exact ((han.deriv.continuousAt.div han.continuousAt hne).congr
      (Filter.Eventually.of_forall fun u ↦ (logDeriv_apply φ u).symm)).continuousWithinAt
  have hclean : ∀ x ∈ Complex.Rectangle z w, x ∉ (∅ : Finset ℂ) →
      meromorphicOrderAt φ x = 0 → AnalyticAt ℂ φ x ∧ φ x ≠ 0 := by
    intro x hx _ hord
    have hx_re : 1 / 2 ≤ x.re := by
      have hmem := hx.1
      rw [show z.re = 1 / 2 by simp [z], show w.re = A by simp [w],
        uIcc_of_le (by linarith)] at hmem
      exact hmem.1
    have hx1 : x ≠ 1 := by
      rintro rfl
      rw [meromorphicOrderAt_scatteringDet_one hh] at hord
      simp at hord
    have han := analyticAt_scatteringDet_of_half_le_re (Q := Q) hh hx_re hx1
    refine ⟨han, fun h0 ↦ ?_⟩
    have hpos : 0 < analyticOrderAt φ x := (han.analyticOrderAt_ne_zero.mpr h0).bot_lt
    rw [han.meromorphicOrderAt_eq] at hord
    cases ho : analyticOrderAt φ x with
    | top => rw [ho] at hord; simp at hord
    | coe n =>
      rw [ho] at hord
      simp only [ENat.map_natCast, WithTop.coe_eq_zero, Nat.cast_eq_zero] at hord
      subst hord
      rw [ho] at hpos; exact lt_irrefl 0 hpos
  have hap := argumentPrinciple_rectBoundary_of_meromorphic (f := φ) hre him
    (meromorphic_scatteringDet hh) (meromorphicOrderAt_scatteringDet_ne_top hh)
    (by rw [hfr_eq]; exact hreg) ∅ (by simp) hclean
  rw [integral_rectBoundary_halfRect (by linarith) hT.le hcont_ld] at hap
  -- Evaluate the divisor sum over `Rectangle z w`
  have hK : IsCompact (Complex.Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : (Complex.Rectangle z w ∩
      Function.support (MeromorphicOn.divisor φ Set.univ)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact hK (subset_univ _) subset_rfl
  let g : ℂ → ℤ := fun s ↦ Set.indicator (Complex.Rectangle z w)
    (fun u ↦ (meromorphicOrderAt φ u).untop₀) s
  have hg_supp : (Function.support g).Finite := by
    refine hfin.subset fun s hs ↦ ?_
    simp only [Function.mem_support, g, ne_eq] at hs
    by_cases hsR : s ∈ Complex.Rectangle z w
    · refine ⟨hsR, ?_⟩
      rw [Function.mem_support,
        MeromorphicOn.divisor_apply (meromorphicOn_univ.mpr (meromorphic_scatteringDet hh))
          (mem_univ s)]
      simpa [Set.indicator_of_mem hsR] using hs
    · simp [Set.indicator_of_notMem hsR] at hs
  let S : Finset ℂ := hg_supp.toFinset
  have h1_memR : (1 : ℂ) ∈ Complex.Rectangle z w := by
    refine ⟨?_, ?_⟩
    · rw [show z.re = 1 / 2 by simp [z], show w.re = A by simp [w], uIcc_of_le (by linarith)]
      exact ⟨by norm_num, hA1.le⟩
    · rw [show z.im = -T by simp [z], show w.im = T by simp [w], uIcc_of_le (by linarith)]
      simp [hT.le]
  have hmem_rect_iff (s : ℂ) :
      s ∈ Complex.Rectangle z w ↔ (1 / 2 ≤ s.re ∧ s.re ≤ A) ∧ (-T ≤ s.im ∧ s.im ≤ T) := by
    simp only [Complex.Rectangle, mem_reProdIm, show z.re = 1 / 2 by simp [z],
      show w.re = A by simp [w], show z.im = -T by simp [z], show w.im = T by simp [w],
      uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ A), uIcc_of_le (by linarith : -T ≤ T), mem_Icc]
  have hg_zero_of_fr {s : ℂ} (hs : s ∈ halfRectBoundary A T) : g s = 0 := by
    have ⟨han, hne⟩ := (isRegularNonvanishingOn_iff _ _).mp hreg s hs
    have h0 : meromorphicOrderAt φ s = 0 := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]; rfl
    by_cases hsR : s ∈ Complex.Rectangle z w
    · simp [g, Set.indicator_of_mem hsR, h0]
    · simp [g, Set.indicator_of_notMem hsR]
  have hg_conj (s : ℂ) : g (conj s) = g s := by
    have hmem : conj s ∈ Complex.Rectangle z w ↔ s ∈ Complex.Rectangle z w := by
      rw [hmem_rect_iff, hmem_rect_iff]
      simp only [conj_re, conj_im]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    dsimp [g]
    by_cases hsR : s ∈ Complex.Rectangle z w
    · have hcR : conj s ∈ Complex.Rectangle z w := hmem.mpr hsR
      rw [Set.indicator_of_mem hcR, Set.indicator_of_mem hsR,
        meromorphicOrderAt_conj_of_conj_eq (scatteringDet_conj hh)]
    · have hcR : conj s ∉ Complex.Rectangle z w := fun h ↦ hsR (hmem.mp h)
      rw [Set.indicator_of_notMem hcR, Set.indicator_of_notMem hsR]
  have hS_conj {s : ℂ} (hs : s ∈ S) : conj s ∈ S := by
    have hsupp := hg_supp.mem_toFinset.mp hs
    exact hg_supp.mem_toFinset.mpr (by simpa [Function.mem_support, hg_conj] using hsupp)
  have hg_real {s : ℂ} (hs : s ∈ S) (him0 : s.im = 0) : s = 1 := by
    have hne : g s ≠ 0 := hg_supp.mem_toFinset.mp hs
    have hsR : s ∈ Complex.Rectangle z w := by
      by_contra hnot; exact hne (by simp [g, Set.indicator_of_notMem hnot])
    have hnotfr : s ∉ halfRectBoundary A T := fun hfr' ↦ hne (hg_zero_of_fr hfr')
    have ⟨⟨h1, h2⟩, _⟩ := (hmem_rect_iff s).mp hsR
    have h1lt : 1 / 2 < s.re := lt_of_le_of_ne h1 fun heq ↦
      hnotfr (mem_halfRectBoundary_iff.mpr (Or.inr ⟨Or.inl heq.symm, by simp [him0, hT.le]⟩))
    have h2lt : s.re < A := lt_of_le_of_ne h2 fun heq ↦
      hnotfr (mem_halfRectBoundary_iff.mpr (Or.inr ⟨Or.inr heq, by simp [him0, hT.le]⟩))
    by_contra hs1
    have hre1 : s.re ≠ 1 := fun hre_eq ↦ hs1 (Complex.ext hre_eq (by simp [him0]))
    have hs_real : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
    have han := analyticAt_scatteringDet_of_half_le_re (Q := Q) hh h1 hs1
    have hne0 : φ s ≠ 0 := by rw [hs_real]; exact scatteringDet_ne_zero_of_real hh h1lt hre1
    have h0 : meromorphicOrderAt φ s = 0 := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne0]; rfl
    exact hne (by simp [g, Set.indicator_of_mem hsR, h0])
  have hsum_int : (∑ᶠ s : ℂ, g s) = 2 * (scatteringZeroCountInStrip φ A T : ℤ) - 1 := by
    rw [finsum_eq_sum_of_support_subset (s := S) _ fun s hs ↦ hg_supp.mem_toFinset.mpr hs]
    let Spos := S.filter (fun s : ℂ ↦ 0 < s.im)
    let Sneg := S.filter (fun s : ℂ ↦ s.im < 0)
    let Szero := S.filter (fun s : ℂ ↦ s.im = 0)
    have hS_split : ∑ s ∈ S, g s = (∑ s ∈ Spos, g s) + (∑ s ∈ Sneg, g s) + (∑ s ∈ Szero, g s) := by
      have hpart1 : S = Spos ∪ (S.filter (fun s : ℂ ↦ ¬ 0 < s.im)) :=
        (Finset.filter_union_filter_not_eq (fun s : ℂ ↦ 0 < s.im) S).symm
      have hdisj1 : Disjoint Spos (S.filter (fun s : ℂ ↦ ¬ 0 < s.im)) :=
        Finset.disjoint_filter_filter_not S S (fun s : ℂ ↦ 0 < s.im)
      have hpart2 : S.filter (fun s : ℂ ↦ ¬ 0 < s.im) = Sneg ∪ Szero := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_union, Sneg, Szero, not_lt]
        constructor
        · rintro ⟨hs, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hs, hlt⟩
          · exact Or.inr ⟨hs, heq⟩
        · rintro (⟨hs, hlt⟩ | ⟨hs, heq⟩)
          · exact ⟨hs, hlt.le⟩
          · exact ⟨hs, heq.le⟩
      have hdisj2 : Disjoint Sneg Szero := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter, Sneg, Szero] at h1 h2
        linarith [h1.2, h2.2]
      rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2, add_assoc]
    have hneg_eq : ∑ s ∈ Sneg, g s = ∑ s ∈ Spos, g s := by
      refine Finset.sum_nbij conj (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h)
        (fun s hs ↦ ?_) (fun s _ ↦ (hg_conj s).symm)
      · simp only [Finset.mem_filter, Sneg, Spos] at hs ⊢
        exact ⟨hS_conj hs.1, by simp [hs.2]⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Spos] at hs
        refine ⟨conj s, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Sneg]
        exact ⟨hS_conj hs.1, by simp [hs.2]⟩
    have hzero_eq : ∑ s ∈ Szero, g s = -1 := by
      have hord1 : meromorphicOrderAt φ 1 = (-1 : ℤ) := meromorphicOrderAt_scatteringDet_one hh
      have hg1 : g 1 = -1 := by
        rw [show g 1 = (meromorphicOrderAt φ 1).untop₀ from Set.indicator_of_mem h1_memR _, hord1]
        rfl
      have h1S : (1 : ℂ) ∈ S :=
        hg_supp.mem_toFinset.mpr (by rw [Function.mem_support, hg1]; norm_num)
      have hSzero_eq : Szero = {1} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_singleton, Szero]
        exact ⟨fun ⟨hs, him0⟩ ↦ hg_real hs him0, fun h ↦ h ▸ ⟨h1S, by simp⟩⟩
      rw [hSzero_eq, Finset.sum_singleton, hg1]
    have hpos_eq : ∑ s ∈ Spos, g s = (scatteringZeroCountInStrip φ A T : ℤ) := by
      rw [scatteringZeroCountInStrip_def, finsum_eq_sum_of_support_subset (s := Spos) _
        fun s hs ↦ ?_, Nat.cast_sum]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter, Spos] at hs
        have hne : g s ≠ 0 := hg_supp.mem_toFinset.mp hs.1
        have hsR : s ∈ Complex.Rectangle z w := by
          by_contra hnot; exact hne (by simp [g, Set.indicator_of_notMem hnot])
        have hnotfr : s ∉ halfRectBoundary A T := fun hfr' ↦ hne (hg_zero_of_fr hfr')
        have ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩ := (hmem_rect_iff s).mp hsR
        have h1lt : 1 / 2 < s.re := lt_of_le_of_ne h1 fun heq ↦
          hnotfr (mem_halfRectBoundary_iff.mpr
            (Or.inr ⟨Or.inl heq.symm, ⟨by linarith [hs.2], h4⟩⟩))
        have h2lt : s.re < A := lt_of_le_of_ne h2 fun heq ↦
          hnotfr (mem_halfRectBoundary_iff.mpr
            (Or.inr ⟨Or.inr heq, ⟨by linarith [hs.2], h4⟩⟩))
        have hcond : 1 / 2 < s.re ∧ s.re < A ∧ 0 < s.im ∧ s.im ≤ T := ⟨h1lt, h2lt, hs.2, h4⟩
        have hnn : 0 ≤ (meromorphicOrderAt φ s).untop₀ :=
          WithTop.untop₀_nonneg.mpr
            (analyticAt_scatteringDet_of_half_le_re hh h1
              (fun h ↦ by subst h; simp at hs)).meromorphicOrderAt_nonneg
        simp only [g, Set.indicator_of_mem hsR, eq_true hcond, ↓reduceIte, max_eq_left hnn,
          Int.natCast_natAbs, abs_of_nonneg hnn]
      · simp only [Function.mem_support, ne_eq] at hs
        by_cases hcond : 1 / 2 < s.re ∧ s.re < A ∧ 0 < s.im ∧ s.im ≤ T
        · simp only [eq_true hcond, ↓reduceIte, Int.natAbs_eq_zero] at hs
          have hsR : s ∈ Complex.Rectangle z w := (hmem_rect_iff s).mpr
            ⟨⟨hcond.1.le, hcond.2.1.le⟩, ⟨by linarith [hcond.2.2.1], hcond.2.2.2⟩⟩
          have hord_ne : (meromorphicOrderAt φ s).untop₀ ≠ 0 := fun h0 ↦ hs (by simp [h0])
          refine Finset.mem_filter.mpr ⟨hg_supp.mem_toFinset.mpr ?_, hcond.2.2.1⟩
          rw [Function.mem_support,
            show g s = (meromorphicOrderAt φ s).untop₀ from Set.indicator_of_mem hsR _]
          exact hord_ne
        · simp only [eq_false hcond, ↓reduceIte, not_true_eq_false] at hs
    rw [hS_split, hneg_eq, hzero_eq, hpos_eq]; ring
  have hsum_cast : (∑ᶠ s : ℂ, Set.indicator (Complex.Rectangle z w)
      (fun u ↦ ((meromorphicOrderAt φ u).untop₀ : ℂ)) s) =
      ((∑ᶠ s : ℂ, g s : ℤ) : ℂ) := by
    have heq : (fun s : ℂ ↦ Set.indicator (Complex.Rectangle z w)
        (fun u ↦ ((meromorphicOrderAt φ u).untop₀ : ℂ)) s) = fun s : ℂ ↦ (g s : ℂ) := by
      ext s
      by_cases hsR : s ∈ Complex.Rectangle z w
      · simp [g, Set.indicator_of_mem hsR]
      · simp [g, Set.indicator_of_notMem hsR]
    rw [heq, finsum_eq_sum_of_support_subset (s := S) _ (fun s hs ↦ by
      refine hg_supp.mem_toFinset.mpr ?_
      simpa [Function.mem_support] using hs),
      finsum_eq_sum_of_support_subset (s := S) _ (fun s hs ↦ hg_supp.mem_toFinset.mpr hs),
      Int.cast_sum]
  rw [hsum_cast, hsum_int] at hap
  rw [realScatteringDivisor_scatteringDet hh A]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4piI : 4 * (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpiC) I_ne_zero
  have hP : polygonalContourIntegral (logDeriv φ) A T =
      2 * (Real.pi : ℂ) * I * (2 * (scatteringZeroCountInStrip φ A T : ℂ) - 1) +
        I * (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    push_cast at hap
    linear_combination hap
  rw [hP]
  simp only [Int.cast_zero, zero_div, add_zero]
  field_simp [h4piI, hpiC, I_ne_zero]
  ring

end CongruenceScatteringHelpers

end AutomorphicForm
