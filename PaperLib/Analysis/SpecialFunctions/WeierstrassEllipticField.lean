module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.FieldTheory.RatFunc.Basic

import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
import PaperLib.Analysis.SpecialFunctions.SymmetricWeierstrass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# The Field of Elliptic Functions Associated to a Period Pair

This module develops the classical structure theory of doubly-periodic meromorphic (elliptic)
functions associated with a complex period pair `L : PeriodPair` and its lattice
`L.lattice = ℤ·L.ω₁ + ℤ·L.ω₂ ⊂ ℂ`.

## Main declarations

* `PeriodPair.IsElliptic`, `PeriodPair.isElliptic_def`, `PeriodPair.isElliptic_iff`: predicate for
  a complex function `f : ℂ → ℂ` to be meromorphic on `ℂ` and periodic under every lattice
  element `l ∈ L.lattice`.
* `PeriodPair.isElliptic_iff_periods`: equivalence with periodicity along the two generators
  `L.ω₁` and `L.ω₂`.
* `PeriodPair.const_of_isElliptic_analyticOnNhd`,
  `PeriodPair.const_of_isElliptic_meromorphicOrderAt_nonneg`: Liouville's theorem for elliptic
  functions — an entire (or pole-free) elliptic function is constant.
* `PeriodPair.evalRatFunc`: evaluation of a rational function `R : RatFunc ℂ` as
  `R.num.eval w / R.denom.eval w`.
* `PeriodPair.exists_ratFunc_of_isElliptic_even`: every even `L`-elliptic function is codiscretely
  a rational function of `℘[L]`.
* `PeriodPair.existsUnique_ratFunc_weierstrassP_add_deriv`: every `L`-elliptic function `f` is
  uniquely representable codiscretely (and pointwise wherever `f` is analytic and the denominators
  do not vanish) in the form `R₁(℘[L]) + ℘'[L] * R₂(℘[L])` with `R₁, R₂ : RatFunc ℂ`.

## Source correspondence

* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer GTM 41 (1990),
  Chapter 1, Theorems 1.11–1.12; D. F. Lawden, *Elliptic Functions and Applications*, Springer
  AMS 80 (1989).

## References

* Clayton Shonkwiler, *Looping Animations Using the Modular Flow and Elliptic Functions*,
  arXiv:2603.02088 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Module Polynomial Set Topology
open scoped Meromorphic

namespace PeriodPair

/-! ### Elliptic Functions and Closure Properties -/

/-- A function `f : ℂ → ℂ` is **elliptic** with respect to a period pair `L : PeriodPair` if it
is meromorphic on `ℂ` and periodic under every period `l ∈ L.lattice`. -/
def IsElliptic (L : PeriodPair) (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ∀ l ∈ L.lattice, Function.Periodic f l

/-- Definitional unfolding for `PeriodPair.IsElliptic`. -/
theorem isElliptic_def {L : PeriodPair} {f : ℂ → ℂ} :
    L.IsElliptic f = (Meromorphic f ∧ ∀ l ∈ L.lattice, Function.Periodic f l) :=
  (rfl)

/-- Unfolding equivalence for `PeriodPair.IsElliptic`. -/
@[simp, grind =]
theorem isElliptic_iff {L : PeriodPair} {f : ℂ → ℂ} :
    L.IsElliptic f ↔ Meromorphic f ∧ ∀ l ∈ L.lattice, Function.Periodic f l :=
  (Iff.rfl)

/-- An elliptic function with respect to `L` is equivalently a meromorphic function periodic along
the two period generators `L.ω₁` and `L.ω₂`. -/
theorem isElliptic_iff_periods {L : PeriodPair} {f : ℂ → ℂ} :
    L.IsElliptic f ↔
      Meromorphic f ∧ Function.Periodic f L.ω₁ ∧ Function.Periodic f L.ω₂ := by
  refine ⟨fun ⟨hm, hper⟩ ↦ ⟨hm, hper L.ω₁ L.ω₁_mem_lattice, hper L.ω₂ L.ω₂_mem_lattice⟩,
    fun ⟨hm, h₁, h₂⟩ ↦ ⟨hm, fun l hl z ↦ ?_⟩⟩
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hl
  have h1m : Function.Periodic f (m * L.ω₁) := by
    simpa [zsmul_eq_mul] using h₁.int_mul m
  have h2n : Function.Periodic f (n * L.ω₂) := by
    simpa [zsmul_eq_mul] using h₂.int_mul n
  calc
    f (z + (m * L.ω₁ + n * L.ω₂))
        = f (z + m * L.ω₁ + n * L.ω₂) := by ring_nf
    _ = f (z + m * L.ω₁) := h2n (z + m * L.ω₁)
    _ = f z := h1m z

/-- If `L` and `L'` generate the same lattice, they define the same elliptic functions. -/
theorem isElliptic_congr_lattice {L L' : PeriodPair} (h : L.lattice = L'.lattice)
    {f : ℂ → ℂ} : L.IsElliptic f ↔ L'.IsElliptic f := by
  simp [isElliptic_iff, h]

/-- Constant functions are elliptic for every period pair. -/
theorem isElliptic_const (L : PeriodPair) (c : ℂ) : L.IsElliptic (fun _ ↦ c) :=
  ⟨fun _ ↦ analyticAt_const.meromorphicAt, fun _ _ _ ↦ rfl⟩

/-- The Weierstrass `℘`-function `℘[L]` is elliptic for `L`. -/
theorem isElliptic_weierstrassP (L : PeriodPair) : L.IsElliptic ℘[L] :=
  ⟨L.meromorphic_weierstrassP, fun l hl ↦ L.periodic_weierstrassP ⟨l, hl⟩⟩

/-- The derivative `℘'[L]` of the Weierstrass `℘`-function is elliptic for `L`. -/
theorem isElliptic_derivWeierstrassP (L : PeriodPair) : L.IsElliptic ℘'[L] :=
  ⟨L.meromorphic_derivWeierstrassP, fun l hl ↦ L.periodic_derivWeierstrassP ⟨l, hl⟩⟩

/-- Elliptic functions are closed under addition. -/
theorem IsElliptic.add {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : L.IsElliptic f) (hg : L.IsElliptic g) : L.IsElliptic (fun z ↦ f z + g z) :=
  ⟨fun z ↦ (hf.1 z).fun_add (hg.1 z), fun l hl z ↦ by
    dsimp only; rw [hf.2 l hl z, hg.2 l hl z]⟩

/-- Elliptic functions are closed under negation. -/
theorem IsElliptic.neg {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) :
    L.IsElliptic (fun z ↦ -f z) :=
  ⟨fun z ↦ (hf.1 z).fun_neg, fun l hl z ↦ by dsimp only; rw [hf.2 l hl z]⟩

/-- Elliptic functions are closed under subtraction. -/
theorem IsElliptic.sub {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : L.IsElliptic f) (hg : L.IsElliptic g) : L.IsElliptic (fun z ↦ f z - g z) :=
  ⟨fun z ↦ (hf.1 z).fun_sub (hg.1 z), fun l hl z ↦ by
    dsimp only; rw [hf.2 l hl z, hg.2 l hl z]⟩

/-- Elliptic functions are closed under scalar multiplication. -/
theorem IsElliptic.const_mul {L : PeriodPair} {f : ℂ → ℂ} (c : ℂ) (hf : L.IsElliptic f) :
    L.IsElliptic (fun z ↦ c * f z) :=
  ⟨fun z ↦ (analyticAt_const.meromorphicAt).fun_mul (hf.1 z), fun l hl z ↦ by
    dsimp only; rw [hf.2 l hl z]⟩

/-- Elliptic functions are closed under multiplication. -/
theorem IsElliptic.mul {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : L.IsElliptic f) (hg : L.IsElliptic g) : L.IsElliptic (fun z ↦ f z * g z) :=
  ⟨fun z ↦ (hf.1 z).fun_mul (hg.1 z), fun l hl z ↦ by
    dsimp only; rw [hf.2 l hl z, hg.2 l hl z]⟩

/-- Elliptic functions are closed under natural-number powers. -/
theorem IsElliptic.pow {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) (n : ℕ) :
    L.IsElliptic (fun z ↦ f z ^ n) :=
  ⟨fun z ↦ (hf.1 z).fun_pow n, fun l hl z ↦ by dsimp only; rw [hf.2 l hl z]⟩

/-- Elliptic functions are closed under division. -/
theorem IsElliptic.div {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : L.IsElliptic f) (hg : L.IsElliptic g) : L.IsElliptic (fun z ↦ f z / g z) :=
  ⟨fun z ↦ (hf.1 z).fun_div (hg.1 z), fun l hl z ↦ by
    dsimp only; rw [hf.2 l hl z, hg.2 l hl z]⟩

/-- Elliptic functions are closed under composition with negation `z ↦ -z`. -/
theorem IsElliptic.comp_neg {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) :
    L.IsElliptic (fun z ↦ f (-z)) :=
  ⟨fun z ↦ by
    have hcomp := (hf.1 (-z)).comp_analyticAt (analyticAt_id.neg)
    simpa [Function.comp_def] using hcomp,
   fun l hl z ↦ by
    have hneg : -l ∈ L.lattice := L.lattice.neg_mem hl
    have h := hf.2 (-l) hneg (-z)
    simpa [neg_add_rev, add_comm] using h⟩

/-- The complex derivative of an elliptic function is elliptic. -/
theorem IsElliptic.deriv {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) :
    L.IsElliptic (_root_.deriv f) :=
  ⟨fun z ↦ (hf.1 z).deriv, fun l hl z ↦ by
    have heq : (fun w ↦ f (w + l)) = f := funext (hf.2 l hl)
    calc
      _root_.deriv f (z + l) = _root_.deriv (fun w ↦ f (w + l)) z := by
        simpa using (deriv_comp_add_const f l z).symm
      _ = _root_.deriv f z := by rw [heq]⟩

/-! ### Liouville's Theorem for Elliptic Functions -/

/-- **Liouville's theorem for entire elliptic functions**: every globally analytic (or
differentiable) `L`-elliptic function is constant on `ℂ`. -/
theorem const_of_isElliptic_analyticOnNhd {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsElliptic f) (hana : AnalyticOnNhd ℂ f Set.univ) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c := by
  let K : Set ℂ := closure (ZSpan.fundamentalDomain L.basis)
  have hK_cpt : IsCompact K := (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
  have hf_diff : Differentiable ℂ f := fun z ↦ (hana z (Set.mem_univ z)).differentiableAt
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    refine (hK_cpt.image hf_diff.continuous).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨ZSpan.fract L.basis z, subset_closure (ZSpan.fract_mem_fundamentalDomain L.basis z), ?_⟩
    have hfl : (ZSpan.floor L.basis z : ℂ) ∈ L.lattice := by
      rw [L.lattice_eq_span_range_basis]
      exact (ZSpan.floor L.basis z).property
    have hadd : ZSpan.fract L.basis z + (ZSpan.floor L.basis z : ℂ) = z := by
      rw [ZSpan.fract_apply, sub_add_cancel]
    calc
      f (ZSpan.fract L.basis z)
          = f (ZSpan.fract L.basis z + (ZSpan.floor L.basis z : ℂ)) :=
        (hf.2 _ hfl _).symm
      _ = f z := by rw [hadd]
  exact hf_diff.exists_const_forall_eq_of_bounded hf_bdd

private lemma codiscreteWithin_univ_dense (s : Set ℂ)
    (hs : s ∈ codiscreteWithin (Set.univ : Set ℂ)) : Dense s := by
  rw [dense_iff_closure_eq]
  ext z
  simp only [mem_univ, iff_true]
  by_contra hz
  have hopen : IsOpen (closure s)ᶜ := isClosed_closure.isOpen_compl
  have hdisj : Disjoint (closure s)ᶜ s :=
    disjoint_compl_left.mono_left (compl_subset_compl.mpr subset_closure)
  have hz_nhds : (closure s)ᶜ ∈ 𝓝 z := hopen.mem_nhds hz
  have hz_disc : s ∈ 𝓝[≠] z := by
    have h0 := Filter.disjoint_principal_right.mp (mem_codiscreteWithin.mp hs z (mem_univ z))
    rwa [show (Set.univ \ s)ᶜ = s by ext x; simp] at h0
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hz_disc
  have hmem : (closure s)ᶜ ∩ U ∈ 𝓝 z := inter_mem hz_nhds hU_nhds
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hmem
  have hne : (z + (r / 2 : ℂ)) ∈ (closure s)ᶜ ∩ U := by
    apply hr_ball
    simp only [Metric.mem_ball, dist_self_add_left, Complex.norm_div, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat]
    rw [abs_of_pos hr_pos]
    linarith
  have hne_z : z + (r / 2 : ℂ) ≠ z := by
    intro h
    have : (r / 2 : ℂ) = 0 := by linear_combination h
    norm_cast at this
    linarith
  have hs_mem : z + (r / 2 : ℂ) ∈ s := hU_sub ⟨hne.2, hne_z⟩
  exact hdisj.notMem_of_mem_left hne.1 hs_mem

private lemma codiscreteWithin_univ_add (l : ℂ) {p : ℂ → Prop}
    (hp : ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), p z) :
    ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), p (z + l) := by
  change {z | p (z + l)} ∈ codiscreteWithin Set.univ
  rw [mem_codiscreteWithin]
  intro x _
  have hx : ∀ᶠ y in 𝓝[≠] (x + l), p y := by
    have h0 := Filter.disjoint_principal_right.mp
      (mem_codiscreteWithin.mp hp (x + l) (mem_univ _))
    rwa [show (Set.univ \ {y | p y})ᶜ = {y | p y} by ext y; simp] at h0
  have htend : Tendsto (fun z : ℂ ↦ z + l) (𝓝[≠] x) (𝓝[≠] (x + l)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.add continuous_const).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using
      fun h : y + l = x + l ↦ hy (add_right_cancel h)
  rw [Filter.disjoint_principal_right, show (Set.univ \ {z | p (z + l)})ᶜ = {z | p (z + l)} by
    ext z; simp]
  exact htend.eventually hx

private lemma codiscreteWithin_univ_neg {p : ℂ → Prop}
    (hp : ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), p z) :
    ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), p (-z) := by
  change {z | p (-z)} ∈ codiscreteWithin Set.univ
  rw [mem_codiscreteWithin]
  intro x _
  have hx : ∀ᶠ y in 𝓝[≠] (-x), p y := by
    have h0 := Filter.disjoint_principal_right.mp
      (mem_codiscreteWithin.mp hp (-x) (mem_univ _))
    rwa [show (Set.univ \ {y | p y})ᶜ = {y | p y} by ext y; simp] at h0
  have htend : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] x) (𝓝[≠] (-x)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_neg : Continuous (Neg.neg : ℂ → ℂ)).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using fun h ↦ hy (neg_inj.mp h)
  rw [Filter.disjoint_principal_right, show (Set.univ \ {z | p (-z)})ᶜ = {z | p (-z)} by
    ext z; simp]
  exact htend.eventually hx

/-- **Liouville's theorem for pole-free meromorphic elliptic functions**: if `f` is `L`-elliptic
and has non-negative meromorphic order at every point of `ℂ`, then `f` is codiscretely constant. -/
theorem const_of_isElliptic_meromorphicOrderAt_nonneg {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsElliptic f) (hord : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z) :
    ∃ c : ℂ, f =ᶠ[codiscreteWithin Set.univ] fun _ ↦ c := by
  let g := toMeromorphicNFOn f Set.univ
  have hf_on : MeromorphicOn f Set.univ := fun z _ ↦ hf.1 z
  have hg_nf : MeromorphicNFOn g Set.univ := meromorphicNFOn_toMeromorphicNFOn f Set.univ
  have hg_div : 0 ≤ MeromorphicOn.divisor g Set.univ := by
    intro z
    rw [hg_nf.meromorphicOn.divisor_apply (mem_univ z),
      meromorphicOrderAt_toMeromorphicNFOn hf_on (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr (hord z)
  have hg_ana : AnalyticOnNhd ℂ g Set.univ :=
    hg_nf.divisor_nonneg_iff_analyticOnNhd.mp hg_div
  have hfg : f =ᶠ[codiscreteWithin Set.univ] g := toMeromorphicNFOn_eqOn_codiscrete hf_on
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun z ↦ (hg_ana z (mem_univ z)).continuousAt
  have hg_per : ∀ l ∈ L.lattice, Function.Periodic g l := by
    intro l hl
    have hcod : ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), g (z + l) = g z := by
      filter_upwards [hfg, codiscreteWithin_univ_add l hfg] with z h1 h2
      rw [← h2, ← h1, hf.2 l hl z]
    have hdense : Dense {z : ℂ | g (z + l) = g z} := codiscreteWithin_univ_dense _ hcod
    have hclosed : IsClosed {z : ℂ | g (z + l) = g z} :=
      isClosed_eq (hg_cont.comp (continuous_id.add continuous_const)) hg_cont
    have huniv : {z : ℂ | g (z + l) = g z} = Set.univ := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
    intro z
    exact (Set.ext_iff.mp huniv z).mpr (mem_univ z)
  have hg_ell : L.IsElliptic g := ⟨fun z ↦ hg_ana.meromorphicOn z (mem_univ z), hg_per⟩
  obtain ⟨c, hc⟩ := const_of_isElliptic_analyticOnNhd hg_ell hg_ana
  refine ⟨c, hfg.mono fun z hz ↦ ?_⟩
  rw [hz, hc z]

/-! ### Rational Functions of `℘[L]` and Even Elliptic Functions -/

/-- Evaluation of a rational function `R : RatFunc ℂ` at `w : ℂ`, defined as
`R.num.eval w / R.denom.eval w`. -/
def evalRatFunc (R : RatFunc ℂ) (w : ℂ) : ℂ :=
  R.num.eval w / R.denom.eval w

/-- Definitional unfolding for `PeriodPair.evalRatFunc`. -/
theorem evalRatFunc_def (R : RatFunc ℂ) (w : ℂ) :
    evalRatFunc R w = R.num.eval w / R.denom.eval w :=
  (rfl)

@[simp, grind =]
theorem evalRatFunc_zero (w : ℂ) : evalRatFunc 0 w = 0 := by
  simp [evalRatFunc]

@[simp, grind =]
theorem evalRatFunc_algebraMap (P : ℂ[X]) (w : ℂ) :
    evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P) w = P.eval w := by
  simp [evalRatFunc]

theorem evalRatFunc_div {P Q : ℂ[X]} {w : ℂ} (hQ : Q.eval w ≠ 0)
    (hD : (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).denom.eval w ≠ 0) :
    evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q) w =
      P.eval w / Q.eval w := by
  set R := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hQ
  have hmul := (RatFunc.num_mul_eq_mul_denom_iff (x := R) hQ0).mpr rfl
  have hev := congrArg (Polynomial.eval w) hmul
  simp only [Polynomial.eval_mul] at hev
  rw [evalRatFunc_def, div_eq_div_iff hD hQ]
  exact hev

private lemma meromorphic_eval_poly_weierstrassP (L : PeriodPair) (P : ℂ[X]) :
    Meromorphic (fun z ↦ P.eval (℘[L] z)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro z
    simp only [Polynomial.eval_add]
    exact (hp z).fun_add (hq z)
  | monomial n a =>
    intro z
    simp only [Polynomial.eval_monomial]
    exact (analyticAt_const.meromorphicAt).fun_mul ((L.meromorphic_weierstrassP z).fun_pow n)

private lemma isElliptic_eval_poly_weierstrassP (L : PeriodPair) (P : ℂ[X]) :
    L.IsElliptic (fun z ↦ P.eval (℘[L] z)) :=
  ⟨meromorphic_eval_poly_weierstrassP L P, fun l hl z ↦ by
    dsimp only; rw [L.weierstrassP_add_coe z ⟨l, hl⟩]⟩

private lemma isElliptic_evalRatFunc_weierstrassP (L : PeriodPair) (R : RatFunc ℂ) :
    L.IsElliptic (fun z ↦ evalRatFunc R (℘[L] z)) := by
  simpa [evalRatFunc_def] using
    (isElliptic_eval_poly_weierstrassP L R.num).div (isElliptic_eval_poly_weierstrassP L R.denom)

private lemma meromorphicOrderAt_eval_poly_weierstrassP_zero (L : PeriodPair) {P : ℂ[X]}
    (hP : P ≠ 0) :
    meromorphicOrderAt (fun z ↦ P.eval (℘[L] z)) 0 = -((2 * P.natDegree : ℕ) : ℤ) := by
  suffices h : ∀ d : ℕ, ∀ Q : ℂ[X], Q ≠ 0 → Q.natDegree ≤ d →
      meromorphicOrderAt (fun z ↦ Q.eval (℘[L] z)) 0 = -((2 * Q.natDegree : ℕ) : ℤ) from
    h P.natDegree P hP le_rfl
  intro d
  induction d with
  | zero =>
    intro Q hQ hdeg
    have hdeg0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hQ ⊢
    have hc : Q.coeff 0 ≠ 0 := by simpa using hQ
    simp [meromorphicOrderAt_const, hc]
  | succ d ih =>
    intro Q hQ hdeg
    by_cases hQ0 : Q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0] at hQ ⊢
      have hc : Q.coeff 0 ≠ 0 := by simpa using hQ
      simp [meromorphicOrderAt_const, hc]
    · have hdecomp : Q = Polynomial.C Q.leadingCoeff * X ^ Q.natDegree + Q.eraseLead := by
        rw [add_comm, Polynomial.eraseLead_add_C_mul_X_pow]
      have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      have hlead_mer : MeromorphicAt (fun z ↦ Q.leadingCoeff * ℘[L] z ^ Q.natDegree) 0 :=
        (analyticAt_const.meromorphicAt).fun_mul
          ((L.meromorphic_weierstrassP 0).fun_pow Q.natDegree)
      have hlead_ord :
          meromorphicOrderAt (fun z ↦ Q.leadingCoeff * ℘[L] z ^ Q.natDegree) 0 =
            -((2 * Q.natDegree : ℕ) : ℤ) := by
        change meromorphicOrderAt ((fun _ ↦ Q.leadingCoeff) * (℘[L] ^ Q.natDegree)) 0 = _
        rw [meromorphicOrderAt_mul (analyticAt_const.meromorphicAt)
          ((L.meromorphic_weierstrassP 0).pow Q.natDegree)]
        rw [meromorphicOrderAt_const]
        simp only [hlc, ↓reduceIte, zero_add]
        rw [meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
          L.order_weierstrassP 0 L.lattice.zero_mem]
        rw [show (Q.natDegree : WithTop ℤ) = ((Q.natDegree : ℤ) : WithTop ℤ) from rfl,
          show (-2 : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_mul]
        congr 1
        push_cast
        ring
      have herase_mer : MeromorphicAt (fun z ↦ Q.eraseLead.eval (℘[L] z)) 0 :=
        meromorphic_eval_poly_weierstrassP L Q.eraseLead 0
      have hlt : meromorphicOrderAt (fun z ↦ Q.leadingCoeff * ℘[L] z ^ Q.natDegree) 0 <
          meromorphicOrderAt (fun z ↦ Q.eraseLead.eval (℘[L] z)) 0 := by
        by_cases he0 : Q.eraseLead = 0
        · simp only [he0, Polynomial.eval_zero, meromorphicOrderAt_const, ↓reduceIte, hlead_ord]
          exact WithTop.coe_lt_top _
        · have hedeg : Q.eraseLead.natDegree < Q.natDegree :=
            (Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero Q).resolve_right he0
          have heord := ih Q.eraseLead he0 (Nat.le_of_lt_succ (lt_of_lt_of_le hedeg hdeg))
          rw [hlead_ord, heord]
          norm_cast
          omega
      have hfun : (fun z ↦ Q.eval (℘[L] z)) =
          (fun z ↦ Q.leadingCoeff * ℘[L] z ^ Q.natDegree) +
            (fun z ↦ Q.eraseLead.eval (℘[L] z)) := by
        ext z
        conv_lhs => rw [hdecomp]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [hfun, meromorphicOrderAt_add_of_ne hlead_mer herase_mer hlt.ne, min_eq_left hlt.le,
        hlead_ord]

private lemma codiscreteWithin_eval_poly_weierstrassP_ne_zero (L : PeriodPair) {P : ℂ[X]}
    (hP : P ≠ 0) :
    ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), P.eval (℘[L] z) ≠ 0 := by
  have hm : MeromorphicOn (fun z ↦ P.eval (℘[L] z)) Set.univ :=
    fun z _ ↦ meromorphic_eval_poly_weierstrassP L P z
  have hord0 : meromorphicOrderAt (fun z ↦ P.eval (℘[L] z)) 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_eval_poly_weierstrassP_zero L hP]
    exact WithTop.coe_ne_top
  have hall : ∀ z ∈ (Set.univ : Set ℂ),
      meromorphicOrderAt (fun w ↦ P.eval (℘[L] w)) z ≠ ⊤ :=
    (hm.exists_meromorphicOrderAt_ne_top_iff_forall_mem isConnected_univ).mp ⟨0, mem_univ _, hord0⟩
  exact hm.eventually_codiscreteWithin_apply_ne_zero hall

private lemma codiscreteWithin_derivWeierstrassP_ne_zero (L : PeriodPair) :
    ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), ℘'[L] z ≠ 0 := by
  have hm : MeromorphicOn ℘'[L] Set.univ := fun z _ ↦ L.meromorphic_derivWeierstrassP z
  have hord0 : meromorphicOrderAt ℘'[L] 0 = -3 := by
    rw [← L.deriv_weierstrassP]
    have hwp : meromorphicOrderAt ℘[L] 0 = ((-2 : ℤ) : WithTop ℤ) :=
      L.order_weierstrassP 0 L.lattice.zero_mem
    have h := meromorphicOrderAt_deriv_eq_sub_one (x := (0 : ℂ)) (n := (-2 : ℤ))
      (by norm_num) hwp
    simpa using h
  have hall : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt ℘'[L] z ≠ ⊤ :=
    (hm.exists_meromorphicOrderAt_ne_top_iff_forall_mem isConnected_univ).mp
      ⟨0, mem_univ _, by rw [hord0]; simp⟩
  exact hm.eventually_codiscreteWithin_apply_ne_zero hall

/-- A rational function evaluated at `℘[L]` vanishes codiscretely on `ℂ` if and only if the
rational function is zero. -/
theorem evalRatFunc_weierstrassP_eq_zero_iff (L : PeriodPair) {R : RatFunc ℂ} :
    (fun z ↦ evalRatFunc R (℘[L] z)) =ᶠ[codiscreteWithin Set.univ] 0 ↔ R = 0 := by
  refine ⟨fun h ↦ ?_, fun hR ↦ by subst hR; filter_upwards with z; simp⟩
  by_contra hR
  have hnum_ne : R.num ≠ 0 := RatFunc.num_ne_zero hR
  have hden_ne : R.denom ≠ 0 := RatFunc.denom_ne_zero R
  have h1 := codiscreteWithin_eval_poly_weierstrassP_ne_zero L hnum_ne
  have h2 := codiscreteWithin_eval_poly_weierstrassP_ne_zero L hden_ne
  obtain ⟨z, hz1, hz2, h0⟩ := (codiscreteWithin_univ_dense _ (h1.and (h2.and h))).nonempty
  have hdiv : evalRatFunc R (℘[L] z) = 0 := h0
  rw [evalRatFunc_def, div_eq_zero_iff] at hdiv
  exact hdiv.elim hz1 hz2

private lemma meromorphicTrailingCoeffAt_weierstrassP_zero (L : PeriodPair) :
    meromorphicTrailingCoeffAt ℘[L] 0 = 1 := by
  have hwp := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem
  let g : ℂ → ℂ := fun z ↦ (z - 0) ^ 2 * ℘[L - (0 : ℂ)] z + 1
  have hg_ana : AnalyticAt ℂ g 0 := by
    have h1 : AnalyticAt ℂ ℘[L - (0 : ℂ)] 0 := L.analyticOnNhd_weierstrassPExcept 0 0 (by simp)
    fun_prop
  have hg0 : g 0 = 1 := by simp [g]
  have heq : ℘[L] =ᶠ[𝓝[≠] 0] fun z ↦ (z - 0) ^ (-2 : ℤ) • g z := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    have h := hwp z
    simp only [hz, ↓reduceIte, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero] at h
    have hg_eq : g z = z ^ 2 * ℘[L - (0 : ℂ)] z + 1 := by simp [g]
    rw [smul_eq_mul, zpow_neg, zpow_ofNat, hg_eq, ← h]
    field_simp [hz]
    ring
  rw [hg_ana.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (by simp [hg0]) heq, hg0]

private lemma even_neg_meromorphicOrderAt_of_even {h : ℂ → ℂ} (heven : ∀ z, h (-z) = h z)
    (hm : MeromorphicAt h 0) (hne : meromorphicOrderAt h 0 ≠ ⊤) :
    Even ((meromorphicOrderAt h 0).untop₀) := by
  set n : ℤ := (meromorphicOrderAt h 0).untop₀
  obtain ⟨g, hg_ana, hg0, hrepr⟩ := (meromorphicOrderAt_ne_top_iff hm).1 hne
  have hrepr_neg : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (z - 0) ^ n * g z = ((-z) - 0) ^ n * g (-z) := by
    have hneg_map : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcn : ContinuousAt (fun z : ℂ ↦ -z) 0 := by
          simpa using (continuous_neg : Continuous (Neg.neg : ℂ → ℂ)).continuousAt (x := (0 : ℂ))
        simpa using hcn.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ)))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using neg_ne_zero.mpr hz
    filter_upwards [hrepr, hneg_map.eventually hrepr] with z hz1 hz2
    dsimp only [smul_eq_mul] at hz1 hz2
    rw [← hz1, ← hz2, heven z]
  have hpow : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = (-1 : ℂ) ^ n * g (-z) := by
    filter_upwards [hrepr_neg, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
    have hz_pow : z ^ n ≠ 0 := zpow_ne_zero n hz0
    have : z ^ n * g z = z ^ n * ((-1 : ℂ) ^ n * g (-z)) := by
      calc z ^ n * g z = (-z) ^ n * g (-z) := by simpa [sub_zero] using hz
        _ = (-1 : ℂ) ^ n * z ^ n * g (-z) := by rw [neg_eq_neg_one_mul, mul_zpow]
        _ = z ^ n * ((-1 : ℂ) ^ n * g (-z)) := by ring
    exact mul_left_cancel₀ hz_pow this
  have hg_cont : ContinuousAt g 0 := hg_ana.continuousAt
  have hg0_neg : ContinuousAt g (-0) := by simpa using hg_cont
  have hg_neg_cont : ContinuousAt (fun z : ℂ ↦ (-1 : ℂ) ^ n * g (-z)) 0 :=
    continuousAt_const.mul
      (hg0_neg.comp ((continuous_neg : Continuous (Neg.neg : ℂ → ℂ)).continuousAt (x := 0)))
  have heq0 : g 0 = (-1 : ℂ) ^ n * g 0 := by
    have ht1 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg_cont.continuousWithinAt.tendsto
    have ht2 : Tendsto (fun z : ℂ ↦ (-1 : ℂ) ^ n * g (-z)) (𝓝[≠] 0)
        (𝓝 ((-1 : ℂ) ^ n * g (-0))) := hg_neg_cont.continuousWithinAt.tendsto
    rw [neg_zero] at ht2
    exact tendsto_nhds_unique (ht1.congr' hpow) ht2
  have hneg1 : (-1 : ℂ) ^ n = 1 := by
    have : ((-1 : ℂ) ^ n - 1) * g 0 = 0 := by linear_combination -heq0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg0)
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd n
  · exact ⟨k, hk⟩
  · exfalso
    rw [hk, zpow_add₀ (by norm_num), zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one] at hneg1
    norm_num at hneg1

private lemma meromorphicOrderAt_sub_gt_of_eq_trailing {f₁ f₂ : ℂ → ℂ} {n : ℤ}
    (hf₁ : MeromorphicAt f₁ 0) (hf₂ : MeromorphicAt f₂ 0)
    (ho₁ : meromorphicOrderAt f₁ 0 = n) (ho₂ : meromorphicOrderAt f₂ 0 = n)
    (ht : meromorphicTrailingCoeffAt f₁ 0 = meromorphicTrailingCoeffAt f₂ 0) :
    (n : WithTop ℤ) < meromorphicOrderAt (fun z ↦ f₁ z - f₂ z) 0 := by
  obtain ⟨g₁, hg₁_ana, hg₁0, h₁⟩ := (meromorphicOrderAt_eq_int_iff hf₁).1 ho₁
  obtain ⟨g₂, hg₂_ana, hg₂0, h₂⟩ := (meromorphicOrderAt_eq_int_iff hf₂).1 ho₂
  have hc₁ : meromorphicTrailingCoeffAt f₁ 0 = g₁ 0 :=
    hg₁_ana.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg₁0 h₁
  have hc₂ : meromorphicTrailingCoeffAt f₂ 0 = g₂ 0 :=
    hg₂_ana.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg₂0 h₂
  have hg_diff0 : (g₁ - g₂) 0 = 0 := by simp [← hc₁, ← hc₂, ht]
  have hg_ana : AnalyticAt ℂ (g₁ - g₂) 0 := hg₁_ana.sub hg₂_ana
  have hord_diff : (1 : WithTop ℤ) ≤ meromorphicOrderAt (g₁ - g₂) 0 := by
    rw [hg_ana.meromorphicOrderAt_eq]
    have hne0 : analyticOrderAt (g₁ - g₂) 0 ≠ 0 :=
      hg_ana.analyticOrderAt_ne_zero.mpr hg_diff0
    have h1 : (1 : ℕ∞) ≤ analyticOrderAt (g₁ - g₂) 0 :=
      Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
    cases h : analyticOrderAt (g₁ - g₂) 0 with
    | top => simp
    | coe k =>
      have hk : 1 ≤ k := by rw [h] at h1; exact_mod_cast h1
      change (1 : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ)
      exact_mod_cast hk
  have hprod : (fun z ↦ f₁ z - f₂ z) =ᶠ[𝓝[≠] 0] (fun z : ℂ ↦ (z - 0) ^ n) * (g₁ - g₂) := by
    filter_upwards [h₁, h₂] with z hz1 hz2
    dsimp only [smul_eq_mul] at hz1 hz2
    rw [hz1, hz2, Pi.mul_apply, Pi.sub_apply]
    ring
  have hzpow_mer : MeromorphicAt (fun z : ℂ ↦ (z - 0) ^ n) 0 := by fun_prop
  have hzpow_ord : meromorphicOrderAt (fun z : ℂ ↦ (z - 0) ^ n) 0 = n :=
    meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := 0) (n := n)
  rw [meromorphicOrderAt_congr hprod,
    meromorphicOrderAt_mul hzpow_mer hg_ana.meromorphicAt, hzpow_ord]
  calc
    (n : WithTop ℤ) < (n : WithTop ℤ) + 1 := by exact_mod_cast Int.lt_succ n
    _ ≤ (n : WithTop ℤ) + meromorphicOrderAt (g₁ - g₂) 0 := add_le_add le_rfl hord_diff

private lemma exists_poly_of_isElliptic_even_analyticOnComplLattice
    (L : PeriodPair) {h : ℂ → ℂ} (hh : L.IsElliptic h) (heven : ∀ z, h (-z) = h z)
    (hcomp : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt h z) :
    ∃ P : ℂ[X], h =ᶠ[codiscreteWithin Set.univ] fun z ↦ P.eval (℘[L] z) := by
  suffices H : ∀ N : ℕ, ∀ u : ℂ → ℂ, L.IsElliptic u → (∀ z, u (-z) = u z) →
      (∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt u z) →
      (-min (meromorphicOrderAt u 0).untop₀ 0).toNat ≤ N →
      ∃ P : ℂ[X], u =ᶠ[codiscreteWithin Set.univ] fun z ↦ P.eval (℘[L] z) by
    exact H (-min (meromorphicOrderAt h 0).untop₀ 0).toNat h hh heven hcomp le_rfl
  intro N
  induction N with
  | zero =>
    intro u hu _ hu_comp hu_bd
    have hu0 : 0 ≤ (meromorphicOrderAt u 0).untop₀ := by omega
    have hu_all : ∀ z : ℂ, 0 ≤ meromorphicOrderAt u z := by
      intro z
      by_cases hz : z ∈ L.lattice
      · have h0 : meromorphicOrderAt u z = meromorphicOrderAt u 0 := by
          have := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := u) (x := 0) (c := z)
          rw [zero_add, show u ∘ (· + z) = u from funext (hu.2 z hz)] at this
          exact this.symm
        rw [h0]
        by_cases hutop : meromorphicOrderAt u 0 = ⊤
        · simp [hutop]
        · rw [← WithTop.coe_untop₀_of_ne_top hutop]
          exact_mod_cast hu0
      · exact hu_comp z hz
    obtain ⟨c, hc⟩ := const_of_isElliptic_meromorphicOrderAt_nonneg hu hu_all
    exact ⟨C c, by simpa using hc⟩
  | succ N ih =>
    intro u hu hu_even hu_comp hu_bd
    by_cases hu_nonneg : 0 ≤ (meromorphicOrderAt u 0).untop₀
    · have hu_all : ∀ z : ℂ, 0 ≤ meromorphicOrderAt u z := by
        intro z
        by_cases hz : z ∈ L.lattice
        · have h0 : meromorphicOrderAt u z = meromorphicOrderAt u 0 := by
            have := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt
              (f := u) (x := 0) (c := z)
            rw [zero_add, show u ∘ (· + z) = u from funext (hu.2 z hz)] at this
            exact this.symm
          rw [h0]
          by_cases hutop : meromorphicOrderAt u 0 = ⊤
          · simp [hutop]
          · rw [← WithTop.coe_untop₀_of_ne_top hutop]
            exact_mod_cast hu_nonneg
        · exact hu_comp z hz
      obtain ⟨c, hc⟩ := const_of_isElliptic_meromorphicOrderAt_nonneg hu hu_all
      exact ⟨C c, by simpa using hc⟩
    · have hutop : meromorphicOrderAt u 0 ≠ ⊤ := by
        intro ht
        simp [ht] at hu_nonneg
      have huneg : (meromorphicOrderAt u 0).untop₀ < 0 := lt_of_not_ge hu_nonneg
      have heven_ord : Even ((meromorphicOrderAt u 0).untop₀) :=
        even_neg_meromorphicOrderAt_of_even hu_even (hu.1 0) hutop
      obtain ⟨m, hm_eq⟩ := heven_ord
      have hm_neg : m < 0 := by omega
      set k : ℕ := (-m).toNat
      have hk_pos : 0 < k := by omega
      have hord_u : meromorphicOrderAt u 0 = ((-((2 * k : ℕ) : ℤ)) : WithTop ℤ) := by
        rw [← WithTop.coe_untop₀_of_ne_top hutop]
        norm_cast
        omega
      set c : ℂ := meromorphicTrailingCoeffAt u 0
      have hc_ne : c ≠ 0 := (hu.1 0).meromorphicTrailingCoeffAt_ne_zero hutop
      let term : ℂ → ℂ := fun z ↦ c * ℘[L] z ^ k
      let u₁ : ℂ → ℂ := fun z ↦ u z - term z
      have hterm_ell : L.IsElliptic term :=
        ((isElliptic_weierstrassP L).pow k).const_mul c
      have hu₁_ell : L.IsElliptic u₁ := hu.sub hterm_ell
      have hu₁_even : ∀ z, u₁ (-z) = u₁ z := fun z ↦ by
        simp only [u₁, term, hu_even z, L.weierstrassP_neg z]
      have hu₁_comp : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt u₁ z := by
        intro z hz
        have hterm_ana : AnalyticAt ℂ term z :=
          analyticAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).pow k)
        have hm_u : MeromorphicAt u z := hu.1 z
        have hm_t : MeromorphicAt term z := hterm_ana.meromorphicAt
        have hm_nt : MeromorphicAt (fun w ↦ -term w) z := hm_t.fun_neg
        have hle := meromorphicOrderAt_add hm_u hm_nt
        have h1 : (0 : WithTop ℤ) ≤
            min (meromorphicOrderAt u z) (meromorphicOrderAt (fun w ↦ -term w) z) :=
          le_min (hu_comp z hz)
            (by rw [← meromorphicOrderAt_fun_neg]; exact hterm_ana.meromorphicOrderAt_nonneg)
        rw [show u₁ = u + fun w ↦ -term w from rfl]
        exact h1.trans hle
      have hord_term : meromorphicOrderAt term 0 = ((-((2 * k : ℕ) : ℤ)) : WithTop ℤ) := by
        change meromorphicOrderAt ((fun _ ↦ c) * (℘[L] ^ k)) 0 = _
        rw [meromorphicOrderAt_mul analyticAt_const.meromorphicAt
          ((L.meromorphic_weierstrassP 0).pow k)]
        rw [meromorphicOrderAt_const]
        simp only [hc_ne, ↓reduceIte, zero_add]
        rw [meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
          L.order_weierstrassP 0 L.lattice.zero_mem]
        rw [show (k : WithTop ℤ) = ((k : ℤ) : WithTop ℤ) from rfl,
          show (-2 : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_mul]
        congr 1
        push_cast
        ring
      have htrail_term : meromorphicTrailingCoeffAt term 0 = c := by
        rw [MeromorphicAt.meromorphicTrailingCoeffAt_fun_mul analyticAt_const.meromorphicAt
          ((L.meromorphic_weierstrassP 0).fun_pow k)]
        rw [meromorphicTrailingCoeffAt_const,
          (L.meromorphic_weierstrassP 0).meromorphicTrailingCoeffAt_fun_pow,
          meromorphicTrailingCoeffAt_weierstrassP_zero L, one_pow, mul_one]
      have hgt : ((-((2 * k : ℕ) : ℤ)) : WithTop ℤ) < meromorphicOrderAt u₁ 0 :=
        meromorphicOrderAt_sub_gt_of_eq_trailing (hu.1 0) (hterm_ell.1 0)
          hord_u hord_term htrail_term.symm
      by_cases hu₁_top : meromorphicOrderAt u₁ 0 = ⊤
      · have hm₁ : MeromorphicOn u₁ Set.univ := fun z _ ↦ hu₁_ell.1 z
        have hall : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt u₁ z = ⊤ :=
          fun z _ ↦ hm₁.meromorphicOrderAt_eq_top_of_isPreconnected isConnected_univ.isPreconnected
            (mem_univ 0) (mem_univ z) hu₁_top
        have hcod : u₁ =ᶠ[codiscreteWithin Set.univ] 0 := by
          change {z | u₁ z = 0} ∈ codiscreteWithin Set.univ
          rw [mem_codiscreteWithin]
          intro z _
          rw [Filter.disjoint_principal_right,
            show (Set.univ \ {z | u₁ z = 0})ᶜ = {z | u₁ z = 0} by ext w; simp]
          exact meromorphicOrderAt_eq_top_iff.mp (hall z (mem_univ z))
        refine ⟨C c * X ^ k, hcod.mono fun z hz ↦ ?_⟩
        have hsub : u z - c * ℘[L] z ^ k = 0 := hz
        simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          using sub_eq_zero.mp hsub
      · have hbd' : (-min (meromorphicOrderAt u₁ 0).untop₀ 0).toNat ≤ N := by
          have hlt_int : -(2 * (k : ℤ)) < (meromorphicOrderAt u₁ 0).untop₀ := by
            rw [← WithTop.coe_untop₀_of_ne_top hu₁_top] at hgt
            exact_mod_cast hgt
          have h2k : (2 * k : ℕ) = (-min (meromorphicOrderAt u 0).untop₀ 0).toNat := by omega
          omega
        obtain ⟨P₁, hP₁⟩ := ih u₁ hu₁_ell hu₁_even hu₁_comp hbd'
        refine ⟨P₁ + C c * X ^ k, hP₁.mono fun z hz ↦ ?_⟩
        have hz' : u z - c * ℘[L] z ^ k = P₁.eval (℘[L] z) := hz
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination hz'

/-- **Even elliptic function theorem**: every even `L`-elliptic function `g` is codiscretely
equal to `evalRatFunc R (℘[L] z)` for a rational function `R : RatFunc ℂ`. -/
theorem exists_ratFunc_of_isElliptic_even {L : PeriodPair} {g : ℂ → ℂ}
    (hg : L.IsElliptic g) (heven : ∀ z, g (-z) = g z) :
    ∃ R : RatFunc ℂ, g =ᶠ[codiscreteWithin Set.univ] fun z ↦ evalRatFunc R (℘[L] z) := by
  by_cases htop : meromorphicOrderAt g 0 = ⊤
  · refine ⟨0, ?_⟩
    have hm : MeromorphicOn g Set.univ := fun z _ ↦ hg.1 z
    have hall : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt g z = ⊤ :=
      fun z _ ↦ hm.meromorphicOrderAt_eq_top_of_isPreconnected isConnected_univ.isPreconnected
        (mem_univ 0) (mem_univ z) htop
    have hcod : g =ᶠ[codiscreteWithin Set.univ] 0 := by
      change {z | g z = 0} ∈ codiscreteWithin Set.univ
      rw [mem_codiscreteWithin]
      intro z _
      rw [Filter.disjoint_principal_right,
        show (Set.univ \ {z | g z = 0})ᶜ = {z | g z = 0} by ext w; simp]
      exact meromorphicOrderAt_eq_top_iff.mp (hall z (mem_univ z))
    exact hcod.mono fun z hz ↦ by simp [hz]
  have hne : ∀ z : ℂ, meromorphicOrderAt g z ≠ ⊤ := fun z ↦
    MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (fun w _ ↦ hg.1 w)
      isConnected_univ.isPreconnected (mem_univ 0) (mem_univ z) htop
  let F : Set ℂ := ZSpan.fundamentalDomain L.basis
  have hF_bdd : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded L.basis
  have hS_div : (F ∩ Function.support (MeromorphicOn.divisor g Set.univ)).Finite :=
    MeromorphicOn.divisor_finite_inter_support hF_bdd (Set.subset_univ _)
  let S : Set ℂ := {a ∈ F | a ∉ L.lattice ∧ meromorphicOrderAt g a < 0}
  have hS_sub : S ⊆ F ∩ Function.support (MeromorphicOn.divisor g Set.univ) := by
    intro a ha
    refine ⟨ha.1, ?_⟩
    rw [Function.mem_support, MeromorphicOn.divisor_apply (fun z _ ↦ hg.1 z) (mem_univ a)]
    intro h0
    have hlt := ha.2.2
    rw [← WithTop.coe_untop₀_of_ne_top (hne a)] at hlt
    rw [h0] at hlt
    exact lt_irrefl (0 : WithTop ℤ) hlt
  have hS_fin : S.Finite := hS_div.subset hS_sub
  let N : ℂ → ℕ := fun a ↦ (-(meromorphicOrderAt g a).untop₀).toNat
  let Q : ℂ[X] := ∏ a ∈ hS_fin.toFinset, (X - C (℘[L] a)) ^ N a
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ ↦ (Polynomial.monic_X_sub_C _).pow _
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  let h : ℂ → ℂ := fun z ↦ Q.eval (℘[L] z) * g z
  have hh_ell : L.IsElliptic h := (isElliptic_eval_poly_weierstrassP L Q).mul hg
  have hh_even : ∀ z, h (-z) = h z := fun z ↦ by
    simp only [h, L.weierstrassP_neg z, heven z]
  have hh_comp : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt h z := by
    intro z hz
    let a : ℂ := ZSpan.fract L.basis z
    let l : ℂ := (ZSpan.floor L.basis z : ℂ)
    have hl : l ∈ L.lattice := by
      rw [L.lattice_eq_span_range_basis]
      exact (ZSpan.floor L.basis z).property
    have ha_F : a ∈ F := ZSpan.fract_mem_fundamentalDomain L.basis z
    have hza : z = a + l := by simp [a, l, ZSpan.fract_apply]
    have ha_lat : a ∉ L.lattice := fun haL ↦ hz (hza ▸ L.lattice.add_mem haL hl)
    have hord_eq : meromorphicOrderAt h z = meromorphicOrderAt h a := by
      rw [hza]
      have h1 := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := h) (x := a) (c := l)
      rw [show h ∘ (· + l) = h from funext (hh_ell.2 l hl)] at h1
      exact h1.symm
    rw [hord_eq]
    have hpoly_ana (P : ℂ[X]) : AnalyticAt ℂ (fun w ↦ P.eval (℘[L] w)) a := by
      have hwp : AnalyticAt ℂ ℘[L] a := L.analyticOnNhd_weierstrassP a ha_lat
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simpa only [Polynomial.eval_add] using hp.fun_add hq
      | monomial n c =>
        simpa only [Polynomial.eval_monomial] using
          analyticAt_const.fun_mul (hwp.fun_pow n)
    by_cases hga : 0 ≤ meromorphicOrderAt g a
    · have hQ_ana : AnalyticAt ℂ (fun w ↦ Q.eval (℘[L] w)) a := hpoly_ana Q
      change 0 ≤ meromorphicOrderAt ((fun w ↦ Q.eval (℘[L] w)) * g) a
      rw [meromorphicOrderAt_mul hQ_ana.meromorphicAt (hg.1 a)]
      exact add_nonneg hQ_ana.meromorphicOrderAt_nonneg hga
    · have hga_lt : meromorphicOrderAt g a < 0 := lt_of_not_ge hga
      have ha_S : a ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨ha_F, ha_lat, hga_lt⟩
      let Q' : ℂ[X] := ∏ b ∈ hS_fin.toFinset.erase a, (X - C (℘[L] b)) ^ N b
      have hQ_fac : Q = (X - C (℘[L] a)) ^ N a * Q' :=
        (Finset.mul_prod_erase hS_fin.toFinset (fun b ↦ (X - C (℘[L] b)) ^ N b) ha_S).symm
      have hQ'_ana : AnalyticAt ℂ (fun w ↦ Q'.eval (℘[L] w)) a := hpoly_ana Q'
      have hvan : AnalyticAt ℂ (fun w ↦ ℘[L] w - ℘[L] a) a :=
        (L.analyticOnNhd_weierstrassP a ha_lat).sub analyticAt_const
      have hord_ge1 : (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ ℘[L] w - ℘[L] a) a := by
        rw [hvan.meromorphicOrderAt_eq]
        have hne0 : analyticOrderAt (fun w ↦ ℘[L] w - ℘[L] a) a ≠ 0 :=
          hvan.analyticOrderAt_ne_zero.mpr (sub_self _)
        have h1 : (1 : ℕ∞) ≤ analyticOrderAt (fun w ↦ ℘[L] w - ℘[L] a) a :=
          Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
        cases hk : analyticOrderAt (fun w ↦ ℘[L] w - ℘[L] a) a with
        | top => simp
        | coe k =>
          have hk1 : 1 ≤ k := by rw [hk] at h1; exact_mod_cast h1
          change (1 : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ)
          exact_mod_cast hk1
      have hord_pow :
          (N a : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ (℘[L] w - ℘[L] a) ^ N a) a := by
        change (N a : WithTop ℤ) ≤ meromorphicOrderAt ((fun w ↦ ℘[L] w - ℘[L] a) ^ N a) a
        rw [meromorphicOrderAt_pow hvan.meromorphicAt]
        cases hord : meromorphicOrderAt (fun w ↦ ℘[L] w - ℘[L] a) a with
        | top =>
          by_cases hN0 : N a = 0
          · simp [hN0]
          · simp [WithTop.mul_top (by exact_mod_cast hN0 : (N a : WithTop ℤ) ≠ 0)]
        | coe m =>
          have hm1 : (1 : ℤ) ≤ m := by rw [hord] at hord_ge1; exact_mod_cast hord_ge1
          change ((N a : ℤ) : WithTop ℤ) ≤ ((N a : ℤ) : WithTop ℤ) * (m : WithTop ℤ)
          rw [← WithTop.coe_mul]
          exact_mod_cast (by nlinarith : (N a : ℤ) ≤ (N a : ℤ) * m)
      have hord_g : meromorphicOrderAt g a = (-(N a : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_untop₀_of_ne_top (hne a)]
        have hneg : (meromorphicOrderAt g a).untop₀ < 0 := by
          rw [← WithTop.coe_untop₀_of_ne_top (hne a)] at hga_lt
          exact_mod_cast hga_lt
        dsimp only [N]
        norm_cast
        omega
      have hfun : h = (fun w ↦ (℘[L] w - ℘[L] a) ^ N a) * ((fun w ↦ Q'.eval (℘[L] w)) * g) := by
        ext w
        simp only [h, hQ_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Pi.mul_apply]
        ring
      have hm1 : MeromorphicAt (fun w ↦ (℘[L] w - ℘[L] a) ^ N a) a := (hvan.pow _).meromorphicAt
      have hm2 : MeromorphicAt ((fun w ↦ Q'.eval (℘[L] w)) * g) a :=
        hQ'_ana.meromorphicAt.mul (hg.1 a)
      rw [hfun, meromorphicOrderAt_mul hm1 hm2,
        meromorphicOrderAt_mul hQ'_ana.meromorphicAt (hg.1 a)]
      have h0 : 0 ≤ (N a : WithTop ℤ) + (-(N a : ℤ) : WithTop ℤ) := by
        norm_cast
        omega
      calc
        0 ≤ (N a : WithTop ℤ) + (-(N a : ℤ) : WithTop ℤ) := h0
        _ = (N a : WithTop ℤ) + (0 + meromorphicOrderAt g a) := by rw [zero_add, hord_g]
        _ ≤ meromorphicOrderAt (fun w ↦ (℘[L] w - ℘[L] a) ^ N a) a +
              (meromorphicOrderAt (fun w ↦ Q'.eval (℘[L] w)) a + meromorphicOrderAt g a) :=
            add_le_add hord_pow (add_le_add hQ'_ana.meromorphicOrderAt_nonneg le_rfl)
  obtain ⟨P, hP⟩ := exists_poly_of_isElliptic_even_analyticOnComplLattice L hh_ell hh_even hh_comp
  refine ⟨algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  have hQ_cod : ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), Q.eval (℘[L] z) ≠ 0 :=
    codiscreteWithin_eval_poly_weierstrassP_ne_zero L hQ_ne
  have hD_cod : ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), R.denom.eval (℘[L] z) ≠ 0 :=
    codiscreteWithin_eval_poly_weierstrassP_ne_zero L (RatFunc.denom_ne_zero R)
  filter_upwards [hP, hQ_cod, hD_cod] with z hz hQz hDz
  have hev : evalRatFunc R (℘[L] z) = P.eval (℘[L] z) / Q.eval (℘[L] z) :=
    evalRatFunc_div hQz hDz
  rw [hev, eq_div_iff hQz, mul_comm]
  exact hz

/-! ### Fundamental Representation Theorem for Elliptic Functions -/

/-- **Fundamental representation theorem for elliptic functions**: every `L`-elliptic function
`f : ℂ → ℂ` admits unique rational functions `R₁, R₂ : RatFunc ℂ` such that codiscretely on `ℂ`,
`f z = evalRatFunc R₁ (℘[L] z) + ℘'[L] z * evalRatFunc R₂ (℘[L] z)`. -/
theorem existsUnique_ratFunc_weierstrassP_add_deriv {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsElliptic f) :
    ∃! p : RatFunc ℂ × RatFunc ℂ,
      f =ᶠ[codiscreteWithin Set.univ]
        fun z ↦ evalRatFunc p.1 (℘[L] z) + ℘'[L] z * evalRatFunc p.2 (℘[L] z) := by
  let g₁ : ℂ → ℂ := fun z ↦ (f z + f (-z)) / 2
  let g₂ : ℂ → ℂ := fun z ↦ (f z - f (-z)) / (2 * ℘'[L] z)
  have hf_neg : L.IsElliptic (fun z ↦ f (-z)) := hf.comp_neg
  have hg₁_ell : L.IsElliptic g₁ := by
    simpa [g₁, div_eq_inv_mul] using (hf.add hf_neg).const_mul (2 : ℂ)⁻¹
  have hg₁_even : ∀ z, g₁ (-z) = g₁ z := fun z ↦ by
    simp only [g₁, neg_neg, add_comm]
  have hg₂_ell : L.IsElliptic g₂ :=
    (hf.sub hf_neg).div ((isElliptic_derivWeierstrassP L).const_mul 2)
  have hg₂_even : ∀ z, g₂ (-z) = g₂ z := fun z ↦ by
    simp only [g₂, neg_neg, L.derivWeierstrassP_neg z]
    ring
  obtain ⟨R₁, hR₁⟩ := exists_ratFunc_of_isElliptic_even hg₁_ell hg₁_even
  obtain ⟨R₂, hR₂⟩ := exists_ratFunc_of_isElliptic_even hg₂_ell hg₂_even
  refine ⟨(R₁, R₂), ?_, ?_⟩
  · filter_upwards [hR₁, hR₂, codiscreteWithin_derivWeierstrassP_ne_zero L] with z hz1 hz2 hwp'
    have h1 : (f z + f (-z)) / 2 = evalRatFunc R₁ (℘[L] z) := hz1
    have h2 : (f z - f (-z)) / (2 * ℘'[L] z) = evalRatFunc R₂ (℘[L] z) := hz2
    have h2' : (f z - f (-z)) / 2 = ℘'[L] z * evalRatFunc R₂ (℘[L] z) := by
      rw [← h2]
      field_simp [hwp']
    linear_combination h1 + h2'
  · rintro ⟨S₁, S₂⟩ hS
    have hdiff :
        (fun z ↦ (evalRatFunc S₁ (℘[L] z) - evalRatFunc R₁ (℘[L] z)) +
          ℘'[L] z * (evalRatFunc S₂ (℘[L] z) - evalRatFunc R₂ (℘[L] z))) =ᶠ[
            codiscreteWithin Set.univ] 0 := by
      filter_upwards [hS, hR₁, hR₂, codiscreteWithin_derivWeierstrassP_ne_zero L]
        with z hSz hz1 hz2 hwp'
      have hfz : f z = evalRatFunc S₁ (℘[L] z) + ℘'[L] z * evalRatFunc S₂ (℘[L] z) := hSz
      have h1 : (f z + f (-z)) / 2 = evalRatFunc R₁ (℘[L] z) := hz1
      have h2 : (f z - f (-z)) / (2 * ℘'[L] z) = evalRatFunc R₂ (℘[L] z) := hz2
      have h2' : (f z - f (-z)) / 2 = ℘'[L] z * evalRatFunc R₂ (℘[L] z) := by
        rw [← h2]; field_simp [hwp']
      change (evalRatFunc S₁ (℘[L] z) - evalRatFunc R₁ (℘[L] z)) +
        ℘'[L] z * (evalRatFunc S₂ (℘[L] z) - evalRatFunc R₂ (℘[L] z)) = 0
      linear_combination -hfz + h1 + h2'
    have hev1 : (fun z ↦ evalRatFunc (S₁ - R₁) (℘[L] z)) =ᶠ[codiscreteWithin Set.univ] 0 := by
      have hneg := codiscreteWithin_univ_neg hdiff
      have hS₁_den := codiscreteWithin_eval_poly_weierstrassP_ne_zero L (RatFunc.denom_ne_zero S₁)
      have hR₁_den := codiscreteWithin_eval_poly_weierstrassP_ne_zero L (RatFunc.denom_ne_zero R₁)
      have hSR₁_den := codiscreteWithin_eval_poly_weierstrassP_ne_zero L
        (RatFunc.denom_ne_zero (S₁ - R₁))
      filter_upwards [hdiff, hneg, hS₁_den, hR₁_den, hSR₁_den] with z hpos hneg hSd hRd hSRd
      change evalRatFunc (S₁ - R₁) (℘[L] z) = 0
      have hpos' : (evalRatFunc S₁ (℘[L] z) - evalRatFunc R₁ (℘[L] z)) +
          ℘'[L] z * (evalRatFunc S₂ (℘[L] z) - evalRatFunc R₂ (℘[L] z)) = 0 := hpos
      have hneg' : (evalRatFunc S₁ (℘[L] z) - evalRatFunc R₁ (℘[L] z)) -
          ℘'[L] z * (evalRatFunc S₂ (℘[L] z) - evalRatFunc R₂ (℘[L] z)) = 0 := by
        simpa [L.weierstrassP_neg z, L.derivWeierstrassP_neg z, sub_eq_add_neg, neg_mul] using hneg
      have hsum : evalRatFunc S₁ (℘[L] z) - evalRatFunc R₁ (℘[L] z) = 0 := by
        linear_combination (hpos' + hneg') / 2
      have hsub_rat : S₁ - R₁ =
          algebraMap ℂ[X] (RatFunc ℂ) (S₁.num * R₁.denom - R₁.num * S₁.denom) /
            algebraMap ℂ[X] (RatFunc ℂ) (S₁.denom * R₁.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom S₁, ← RatFunc.num_div_denom R₁]
        rw [div_sub_div _ _ (RatFunc.algebraMap_ne_zero S₁.denom_ne_zero)
          (RatFunc.algebraMap_ne_zero R₁.denom_ne_zero), map_sub, map_mul, map_mul, map_mul]
        ring
      have hprod_ne : (S₁.denom * R₁.denom).eval (℘[L] z) ≠ 0 := by
        rw [Polynomial.eval_mul]; exact mul_ne_zero hSd hRd
      rw [hsub_rat, evalRatFunc_div hprod_ne (hsub_rat ▸ hSRd)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      rw [div_eq_zero_iff]
      left
      rw [evalRatFunc_def, evalRatFunc_def] at hsum
      have hdiv : S₁.num.eval (℘[L] z) / S₁.denom.eval (℘[L] z) =
          R₁.num.eval (℘[L] z) / R₁.denom.eval (℘[L] z) := sub_eq_zero.mp hsum
      exact sub_eq_zero.mpr ((div_eq_div_iff hSd hRd).mp hdiv)
    have hS₁R₁ : S₁ = R₁ := sub_eq_zero.mp ((evalRatFunc_weierstrassP_eq_zero_iff L).mp hev1)
    subst hS₁R₁
    have hev2 : (fun z ↦ evalRatFunc (S₂ - R₂) (℘[L] z)) =ᶠ[codiscreteWithin Set.univ] 0 := by
      have hS₂_den := codiscreteWithin_eval_poly_weierstrassP_ne_zero L (RatFunc.denom_ne_zero S₂)
      have hR₂_den := codiscreteWithin_eval_poly_weierstrassP_ne_zero L (RatFunc.denom_ne_zero R₂)
      have hSR₂_den := codiscreteWithin_eval_poly_weierstrassP_ne_zero L
        (RatFunc.denom_ne_zero (S₂ - R₂))
      filter_upwards [hdiff, codiscreteWithin_derivWeierstrassP_ne_zero L,
          hS₂_den, hR₂_den, hSR₂_den] with z hz hwp' hSd hRd hSRd
      change evalRatFunc (S₂ - R₂) (℘[L] z) = 0
      have hz' : ℘'[L] z * (evalRatFunc S₂ (℘[L] z) - evalRatFunc R₂ (℘[L] z)) = 0 := by
        simpa using hz
      have hsum : evalRatFunc S₂ (℘[L] z) - evalRatFunc R₂ (℘[L] z) = 0 :=
        (mul_eq_zero.mp hz').resolve_left hwp'
      have hsub_rat : S₂ - R₂ =
          algebraMap ℂ[X] (RatFunc ℂ) (S₂.num * R₂.denom - R₂.num * S₂.denom) /
            algebraMap ℂ[X] (RatFunc ℂ) (S₂.denom * R₂.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom S₂, ← RatFunc.num_div_denom R₂]
        rw [div_sub_div _ _ (RatFunc.algebraMap_ne_zero S₂.denom_ne_zero)
          (RatFunc.algebraMap_ne_zero R₂.denom_ne_zero), map_sub, map_mul, map_mul, map_mul]
        ring
      have hprod_ne : (S₂.denom * R₂.denom).eval (℘[L] z) ≠ 0 := by
        rw [Polynomial.eval_mul]; exact mul_ne_zero hSd hRd
      rw [hsub_rat, evalRatFunc_div hprod_ne (hsub_rat ▸ hSRd)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      rw [div_eq_zero_iff]
      left
      rw [evalRatFunc_def, evalRatFunc_def] at hsum
      have hdiv : S₂.num.eval (℘[L] z) / S₂.denom.eval (℘[L] z) =
          R₂.num.eval (℘[L] z) / R₂.denom.eval (℘[L] z) := sub_eq_zero.mp hsum
      exact sub_eq_zero.mpr ((div_eq_div_iff hSd hRd).mp hdiv)
    have hS₂R₂ : S₂ = R₂ := sub_eq_zero.mp ((evalRatFunc_weierstrassP_eq_zero_iff L).mp hev2)
    simp [hS₂R₂]

/-- Pointwise evaluation of the elliptic representation theorem: wherever `f` agrees codiscretely
with `evalRatFunc R₁ (℘[L] z) + ℘'[L] z * evalRatFunc R₂ (℘[L] z)` and is analytic at `z` with
`z ∉ L.lattice` and nonzero denominators, the identity holds pointwise at `z`. -/
theorem eq_evalRatFunc_weierstrassP_add_deriv {L : PeriodPair} {f : ℂ → ℂ}
    {R₁ R₂ : RatFunc ℂ}
    (hcod : f =ᶠ[codiscreteWithin Set.univ]
      fun z ↦ evalRatFunc R₁ (℘[L] z) + ℘'[L] z * evalRatFunc R₂ (℘[L] z))
    {z : ℂ} (hz : z ∉ L.lattice) (hf_ana : AnalyticAt ℂ f z)
    (hD₁ : R₁.denom.eval (℘[L] z) ≠ 0) (hD₂ : R₂.denom.eval (℘[L] z) ≠ 0) :
    f z = evalRatFunc R₁ (℘[L] z) + ℘'[L] z * evalRatFunc R₂ (℘[L] z) := by
  let rhs : ℂ → ℂ := fun w ↦ evalRatFunc R₁ (℘[L] w) + ℘'[L] w * evalRatFunc R₂ (℘[L] w)
  have hwp_cont : ContinuousAt ℘[L] z := (L.analyticOnNhd_weierstrassP z hz).continuousAt
  have hwp'_cont : ContinuousAt ℘'[L] z := (L.analyticOnNhd_derivWeierstrassP z hz).continuousAt
  have hr1_cont : ContinuousAt (fun w ↦ evalRatFunc R₁ (℘[L] w)) z :=
    ((R₁.num.continuous.continuousAt.comp hwp_cont).div
      (R₁.denom.continuous.continuousAt.comp hwp_cont) hD₁ : _)
  have hr2_cont : ContinuousAt (fun w ↦ evalRatFunc R₂ (℘[L] w)) z :=
    ((R₂.num.continuous.continuousAt.comp hwp_cont).div
      (R₂.denom.continuous.continuousAt.comp hwp_cont) hD₂ : _)
  have hrhs_cont : ContinuousAt rhs z := hr1_cont.add (hwp'_cont.mul hr2_cont)
  have hnhds : f =ᶠ[𝓝[≠] z] rhs := by
    have h0 := Filter.disjoint_principal_right.mp (mem_codiscreteWithin.mp hcod z (mem_univ z))
    change ∀ᶠ w in 𝓝[≠] z, f w = rhs w
    rwa [show (Set.univ \ {x | f x = rhs x})ᶜ = {w | f w = rhs w} by ext w; simp] at h0
  exact ((hf_ana.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hrhs_cont).mp
    hnhds).eq_of_nhds

end PeriodPair
