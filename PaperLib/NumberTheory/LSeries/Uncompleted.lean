module

public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic

import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

/-!
# Uncompleted Meromorphic $L$-Functions, Order Decomposition, and Trivial Zeros

Given a completed $L$-function record $d$ (`TauCeti.LFunctions.AnalyticLFunctionData`), solving the
defining archimedean relation $\Lambda_d(s) = N_d^{s / 2}\,\gamma_d(s)\,L(s)$ for the uncompleted
$L$-function replaces division by $\gamma_d(s)$ with multiplication by the entire reciprocal
$\gamma_d(s)^{-1}$ (`AnalyticLFunctionData.invGammaFactor`). Passing to the global meromorphic
normal form on $\mathbb{C}$ via `toMeromorphicNFOn` defines the canonical uncompleted $L$-function
`PaperLib.LSeries.lFunction` ($L(d, s)$), resolving removable pole-zero cancellations such as
$s = 0$ for the Riemann zeta function while assigning the standardized normal-form value $0$ at true
poles.

This module establishes the global normal-form and duality properties of $L(d, s)$, pointwise
evaluation at regular points and recovery of the canonical half-plane meromorphic continuation
`TauCeti.meromorphicContinuation`, exact meromorphic order decomposition and shifted gamma-lattice
trivial-zero multiplicities, the asymmetric functional equation relating $L(d, s)$ to
$L(d^\vee, 1 - s)$, and classical specializations to the Riemann zeta function (`riemannZetaData`)
and nonprincipal primitive Dirichlet $L$-functions (`dirichletData`), culminating in the sharp
parity criterion $L(0, \chi) = 0 \iff \chi(-1) = 1$ with concrete even and odd primitive witnesses.

## Main definitions

* `PaperLib.LSeries.lFunction`: canonical normal-form uncompleted $L$-function $L(d, s)$ attached
  to a completed $L$-function record `d`.

## Main results

* `PaperLib.LSeries.meromorphicNFOn_lFunction`, `PaperLib.LSeries.meromorphic_lFunction`,
  `PaperLib.LSeries.EqOffZero.lFunction_eq`, `PaperLib.LSeries.dual_lFunction`: normal form,
  off-zero invariance, and conjugation-reflection duality
  $L(d^\vee, s) = \overline{L(d, \overline{s})}$.
* `PaperLib.LSeries.HasMeromorphicContinuation.lFunction_eventuallyEq`,
  `PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero`,
  `PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero`,
  `PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction`,
  `PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries`,
  `PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_meromorphicContinuation`:
  punctured-germ agreement, analyticity and pointwise evaluation at regular points, and global
  identification with `TauCeti.meromorphicContinuation 1 (LSeries d.coeff)`.
* `PaperLib.LSeries.HasMeromorphicContinuation.meromorphicOrderAt_lFunction`,
  `PaperLib.LSeries.HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero`,
  `PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_iff`,
  `PaperLib.LSeries.HasMeromorphicContinuation.analyticOrderAt_lFunction_of_completed_ne_zero`,
  `PaperLib.LSeries.HasMeromorphicContinuation.lFunction_eq_zero_iff_of_completed_ne_zero`:
  exact meromorphic order decomposition
  $\mathrm{ord}_s L(d, \cdot) = \mathrm{ord}_s(\gamma_d^{-1}) + \mathrm{ord}_s \Lambda_d$,
  pole-cancellation analyticity criterion, and trivial-zero multiplicities.
* `PaperLib.LSeries.HasFunctionalEquation.lFunction_eq_mul_dual_lFunction_one_sub`:
  asymmetric functional equation of the uncompleted $L$-function.
* `PaperLib.LSeries.riemannZetaData_lFunction_eq_of_ne_one`,
  `PaperLib.LSeries.riemannZetaData_lFunction_zero`,
  `PaperLib.LSeries.meromorphicOrderAt_riemannZetaData_lFunction_one`,
  `PaperLib.LSeries.analyticOrderAt_riemannZetaData_lFunction_neg_two_mul_add_one`: Riemann zeta
  specialization on $\mathbb{C} \setminus \{1\}$ (including $s = 0$), simple pole at $s = 1$, and
  simple trivial zeros at $-2(n + 1)$.
* `PaperLib.LSeries.dirichletData_lFunction_eq`,
  `PaperLib.DirichletCharacter.analyticOrderAt_LFunction_of_even_of_re_nonpos`,
  `PaperLib.DirichletCharacter.analyticOrderAt_LFunction_of_odd_of_re_nonpos`,
  `PaperLib.DirichletCharacter.analyticOrderAt_LFunction_zero`,
  `PaperLib.DirichletCharacter.analyticOrderAt_LFunction_zero_of_even`,
  `PaperLib.DirichletCharacter.analyticOrderAt_LFunction_zero_of_odd`,
  `PaperLib.DirichletCharacter.LFunction_zero_eq_zero_iff_even`,
  `PaperLib.DirichletCharacter.exists_primitive_mod_five_LFunction_zero_eq_zero`,
  `PaperLib.DirichletCharacter.exists_primitive_mod_four_LFunction_zero_ne_zero`: global primitive
  Dirichlet identification, trivial-zero orders on $\mathrm{Re}(s) \le 0$, parity criterion at
  $s = 0$, and nontrivial positive and negative witnesses modulo $5$ and $4$.
-/

public section

open Complex ComplexConjugate Filter Topology

namespace PaperLib.LSeries

open TauCeti.LFunctions

/-! ### Definition, normal form, off-zero invariance, and duality -/

private lemma meromorphicNFAt_conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicNFAt f (conj x)) :
    MeromorphicNFAt (conj ∘ f ∘ conj) x := by
  rw [meromorphicNFAt_iff_analyticAt_or] at hf ⊢
  rcases hf with ha | ⟨hm, ho, hz⟩
  · exact Or.inl (TauCeti.analyticAt_conj_conj_iff.mpr ha)
  · exact Or.inr ⟨TauCeti.meromorphicAt_conj_conj_iff.mpr hm,
      by simpa only [TauCeti.meromorphicOrderAt_conj_conj] using ho,
      by simp [Function.comp_apply, hz]⟩

private lemma toMeromorphicNFOn_univ_conj_conj (f : ℂ → ℂ) (s : ℂ) :
    toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ s =
      conj (toMeromorphicNFOn f Set.univ (conj s)) := by
  by_cases hf : Meromorphic f
  · have hfc : Meromorphic (conj ∘ f ∘ conj) := hf.conj_conj
    have hnf1 : MeromorphicNFOn (toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ) Set.univ :=
      meromorphicNFOn_toMeromorphicNFOn _ _
    have hnf2 : MeromorphicNFOn (conj ∘ toMeromorphicNFOn f Set.univ ∘ conj) Set.univ :=
      fun z _ ↦ meromorphicNFAt_conj_conj
        (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ _))
    have hev1 : toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ =ᶠ[𝓝[≠] s] (conj ∘ f ∘ conj) :=
      hfc.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)
    have hconj : Tendsto conj (𝓝[≠] s) (𝓝[≠] (conj s)) :=
      Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin fun z hz ↦
        (starRingEnd ℂ).injective.ne hz
    have hev2 : (conj ∘ toMeromorphicNFOn f Set.univ ∘ conj) =ᶠ[𝓝[≠] s] (conj ∘ f ∘ conj) := by
      filter_upwards [hconj.eventually
          (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (conj s)))]
        with z hz
      simp [Function.comp_apply, hz]
    exact (((hnf1 (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hnf2 (Set.mem_univ s))).mp (hev1.trans hev2.symm)).eq_of_nhds
  · have hnf : ¬ MeromorphicOn f Set.univ := fun h ↦ hf (meromorphicOn_univ.mp h)
    have hnfc : ¬ MeromorphicOn (conj ∘ f ∘ conj) Set.univ := by
      intro hc
      apply hf
      intro z
      simpa only [Complex.conj_conj] using
        TauCeti.meromorphicAt_conj_conj_iff.mp (meromorphicOn_univ.mp hc (conj z))
    simp [toMeromorphicNFOn_of_not_meromorphicOn hnf, toMeromorphicNFOn_of_not_meromorphicOn hnfc]

private lemma analyticAt_conductor_cpow_neg_div_two (d : AnalyticLFunctionData) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s := by
  have hpos : 0 < (((d.conductor : ℕ) : ℂ).re) := by exact_mod_cast d.conductor.pos
  fun_prop (disch := exact Or.inl hpos)

/-- **Canonical normal-form uncompleted $L$-function** attached to a completed $L$-function record
`d`: the global meromorphic normal form on `ℂ` of
`s ↦ N^(-s / 2) * d.invGammaFactor s * d.completed s`, resolving removable pole-zero cancellations
and taking value `0` at poles. -/
noncomputable def lFunction (d : AnalyticLFunctionData) : ℂ → ℂ :=
  toMeromorphicNFOn
    (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s) Set.univ

/-- Defining formula for `PaperLib.LSeries.lFunction` in terms of `toMeromorphicNFOn`. -/
theorem lFunction_def (d : AnalyticLFunctionData) :
    lFunction d =
      toMeromorphicNFOn
        (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s)
        Set.univ :=
  (rfl)

/-- The uncompleted $L$-function of any record is in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_lFunction (d : AnalyticLFunctionData) :
    MeromorphicNFOn (lFunction d) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ _

/-- The uncompleted $L$-function of any record is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_lFunction (d : AnalyticLFunctionData) : Meromorphic (lFunction d) :=
  meromorphicOn_univ.mp (meromorphicNFOn_lFunction d).meromorphicOn

/-- The uncompleted $L$-function is meromorphic on any subset `U ⊆ ℂ`. -/
@[fun_prop]
theorem meromorphicOn_lFunction (d : AnalyticLFunctionData) {U : Set ℂ} :
    MeromorphicOn (lFunction d) U :=
  (meromorphic_lFunction d).meromorphicOn

/-- Off-zero equivalence of completed records preserves the uncompleted $L$-function identically on
all of `ℂ`. -/
theorem EqOffZero.lFunction_eq {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    lFunction d = lFunction e := by
  have hγ : d.invGammaFactor = e.invGammaFactor := by
    funext s
    rw [AnalyticLFunctionData.invGammaFactor_def, AnalyticLFunctionData.invGammaFactor_def,
      h.gammaFactor_eq]
  simp only [lFunction_def, h.conductor_eq, hγ, h.completed_eq]

/-- Duality commutes with passing to the uncompleted $L$-function via Schwarz conjugation
reflection: `lFunction d.dual s = conj (lFunction d (conj s))` for all `s : ℂ`. -/
@[simp, grind =]
theorem dual_lFunction (d : AnalyticLFunctionData) (s : ℂ) :
    lFunction d.dual s = conj (lFunction d (conj s)) := by
  let raw : ℂ → ℂ :=
    fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z
  have hraw : (fun z ↦ ((d.dual.conductor : ℕ) : ℂ) ^ (-z / 2) * d.dual.invGammaFactor z *
      d.dual.completed z) = conj ∘ raw ∘ conj := by
    funext z
    have hpow := (TauCeti.ofReal_cpow_conj (Nat.cast_nonneg (d.conductor : ℕ)) (-conj z / 2)).symm
    rw [Complex.ofReal_natCast, map_div₀, map_neg, Complex.conj_conj, map_ofNat] at hpow
    have hγ : d.dual.invGammaFactor z = conj (d.invGammaFactor (conj z)) := by
      simpa only [Complex.star_def] using AnalyticLFunctionData.invGammaFactor_dual d z
    simp only [Function.comp_apply, raw, AnalyticLFunctionData.dual_conductor, hγ,
      AnalyticLFunctionData.dual_completed_apply, map_mul, hpow]
  rw [lFunction_def, lFunction_def, hraw]
  exact toMeromorphicNFOn_univ_conj_conj raw s

/-! ### Regular evaluation, continuation recovery, and order decomposition -/

section MeromorphicContinuation

variable {d : AnalyticLFunctionData}

private lemma meromorphic_raw_uncompleted (hM : d.HasMeromorphicContinuation) :
    Meromorphic (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
      d.completed s) :=
  fun s ↦ (((analyticAt_conductor_cpow_neg_div_two d s).mul
    (d.analyticAt_invGammaFactor s)).meromorphicAt).mul (hM.meromorphic s)

/-- Under `HasMeromorphicContinuation`, `lFunction d` agrees with
`z ↦ N^(-z / 2) * d.invGammaFactor z * d.completed z` on a punctured neighborhood of every point
`s : ℂ`, poles included. -/
theorem HasMeromorphicContinuation.lFunction_eventuallyEq (hM : d.HasMeromorphicContinuation)
    (s : ℂ) :
    lFunction d =ᶠ[𝓝[≠] s]
      fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z := by
  rw [lFunction_def]
  exact (meromorphic_raw_uncompleted hM).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ s)

/-- At every point `s` where `d.polarOrder s = 0` (including all trivial zeros on the shifted
gamma-pole lattices), `lFunction d` is analytic at `s`. -/
theorem HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0) :
    AnalyticAt ℂ (lFunction d) s := by
  have ha : AnalyticAt ℂ
      (fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z) s :=
    ((analyticAt_conductor_cpow_neg_div_two d s).mul (d.analyticAt_invGammaFactor s)).mul
      (hM.analyticAt s hs)
  have heq : lFunction d =ᶠ[𝓝 s]
      fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z :=
    ((meromorphicNFOn_lFunction d (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt).mp (HasMeromorphicContinuation.lFunction_eventuallyEq hM s)
  exact ha.congr heq.symm

/-- At every regular point `d.polarOrder s = 0` (including trivial zeros), `lFunction d s` equals
the exact pointwise product `N^(-s / 2) * d.invGammaFactor s * d.completed s`. -/
theorem HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0) :
    lFunction d s =
      ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s := by
  rw [lFunction_def]
  exact TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_raw_uncompleted hM)
    (((analyticAt_conductor_cpow_neg_div_two d s).mul (d.analyticAt_invGammaFactor s)).mul
      (hM.analyticAt s hs))

/-- Off the recorded poles of `d` and the poles of `d.gammaFactor`, the completed $L$-function is
recovered pointwise as `d.completed s = N^(s / 2) * d.gammaFactor s * lFunction d s`. -/
theorem HasMeromorphicContinuation.completed_eq_mul_lFunction
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hγ : d.gammaFactor s ≠ 0) :
    d.completed s = ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * lFunction d s := by
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hs]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (s / 2) * ((d.conductor : ℕ) : ℂ) ^ (-s / 2) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    ring_nf
    exact cpow_zero _
  have hγinv : d.gammaFactor s * d.invGammaFactor s = 1 := by
    rw [mul_comm]
    exact d.invGammaFactor_mul_gammaFactor hγ
  calc
    d.completed s = 1 * 1 * d.completed s := by ring
    _ = (((d.conductor : ℕ) : ℂ) ^ (s / 2) * ((d.conductor : ℕ) : ℂ) ^ (-s / 2)) *
          (d.gammaFactor s * d.invGammaFactor s) * d.completed s := by rw [hpow, hγinv]
    _ = ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s *
          (((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s) := by ring

/-- When `d` satisfies `HasDirichletAgreement` and `HasMeromorphicContinuation` and has neither
recorded poles nor gamma poles at `s` with `1 < s.re`, `lFunction d s` agrees with the Dirichlet
series `LSeries d.coeff s`. -/
theorem HasDirichletAgreement.lFunction_eq_LSeries (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : 1 < s.re) (hp : d.polarOrder s = 0)
    (hγ : d.gammaFactor s ≠ 0) :
    lFunction d s = LSeries d.coeff s := by
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hp, hD.completed_eq s hs]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ (s / 2) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    ring_nf
    exact cpow_zero _
  have hγinv : d.invGammaFactor s * d.gammaFactor s = 1 := d.invGammaFactor_mul_gammaFactor hγ
  calc
    ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
        (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * LSeries d.coeff s) =
      (((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ (s / 2)) *
        (d.invGammaFactor s * d.gammaFactor s) * LSeries d.coeff s := by ring
    _ = LSeries d.coeff s := by rw [hpow, hγinv, one_mul, one_mul]

/-- If `d` satisfies `HasDirichletAgreement` and `HasMeromorphicContinuation`, and neither its
recorded poles nor its gamma poles meet `{s : ℂ | 1 < s.re}`, then `lFunction d` equals the
canonical whole-plane meromorphic normal-form continuation `meromorphicContinuation 1 (LSeries
d.coeff)` on all of `ℂ`. -/
theorem HasDirichletAgreement.lFunction_eq_meromorphicContinuation
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hp : ∀ s : ℂ, 1 < s.re → d.polarOrder s = 0)
    (hγ : ∀ s : ℂ, 1 < s.re → d.gammaFactor s ≠ 0) :
    lFunction d = TauCeti.meromorphicContinuation 1 (LSeries d.coeff) :=
  (TauCeti.meromorphicContinuation_eq (meromorphicNFOn_lFunction d) fun s hs ↦
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hs (hp s hs) (hγ s hs)).symm

/-- **Exact meromorphic order decomposition**: for every `s : ℂ` (poles and trivial zeros included),
`meromorphicOrderAt (lFunction d) s = meromorphicOrderAt d.invGammaFactor s + meromorphicOrderAt
d.completed s`. -/
theorem HasMeromorphicContinuation.meromorphicOrderAt_lFunction
    (hM : d.HasMeromorphicContinuation) (s : ℂ) :
    meromorphicOrderAt (lFunction d) s =
      meromorphicOrderAt d.invGammaFactor s + meromorphicOrderAt d.completed s := by
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s :=
    analyticAt_conductor_cpow_neg_div_two d s
  have hc0 : meromorphicOrderAt (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s = 0 :=
    hc.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero)))
  rw [meromorphicOrderAt_congr (HasMeromorphicContinuation.lFunction_eventuallyEq hM s),
    fun_meromorphicOrderAt_mul (f := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) *
      d.invGammaFactor z) (g := d.completed)
      ((hc.mul (d.analyticAt_invGammaFactor s)).meromorphicAt) (hM.meromorphic s),
    fun_meromorphicOrderAt_mul hc.meromorphicAt (d.analyticAt_invGammaFactor s).meromorphicAt,
    hc0, zero_add]

/-- At any recorded pole `d.polarOrder s ≠ 0`, the meromorphic order of `lFunction d` at `s` is
the integer difference between the analytic vanishing order of `d.invGammaFactor` and
`d.polarOrder s`. -/
theorem HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s ≠ 0) :
    meromorphicOrderAt (lFunction d) s =
      (((analyticOrderNatAt d.invGammaFactor s : ℤ) - (d.polarOrder s : ℤ) : ℤ) : WithTop ℤ) := by
  have ha := d.analyticAt_invGammaFactor s
  have hne : analyticOrderAt d.invGammaFactor s ≠ ⊤ := by
    intro htop
    have hm := d.meromorphicOrderAt_invGammaFactor_eq_count s
    rw [ha.meromorphicOrderAt_eq, htop, ENat.map_top] at hm
    exact WithTop.top_ne_coe hm
  rw [HasMeromorphicContinuation.meromorphicOrderAt_lFunction hM, hM.meromorphicOrderAt_eq s hs,
    ha.meromorphicOrderAt_eq, ← ENat.natCast_toNat_eq_self.mpr hne, ENat.map_natCast]
  rfl

/-- **Global analyticity criterion**: under `HasMeromorphicContinuation`, `lFunction d` is analytic
at `s` if and only if `d.polarOrder s ≤ analyticOrderNatAt d.invGammaFactor s` (i.e., the shifted
gamma-pole multiplicity at `s` is at least the recorded polar multiplicity). -/
theorem HasMeromorphicContinuation.analyticAt_lFunction_iff
    (hM : d.HasMeromorphicContinuation) (s : ℂ) :
    AnalyticAt ℂ (lFunction d) s ↔ d.polarOrder s ≤ analyticOrderNatAt d.invGammaFactor s := by
  by_cases hs : d.polarOrder s = 0
  · simp [hs, HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hs]
  · rw [← (meromorphicNFOn_lFunction d (Set.mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt,
      HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero hM hs]
    exact ⟨fun h ↦ by have : (0 : ℤ) ≤ _ := WithTop.coe_le_coe.mp h; omega,
      fun h ↦ WithTop.coe_le_coe.mpr (by omega)⟩

/-- At any regular point `d.polarOrder s = 0` where `d.completed s ≠ 0`, the analytic vanishing
order of `lFunction d` equals `analyticOrderAt d.invGammaFactor s` (which counts all matching
shifted poles in `d.gammaR` and `d.gammaC` via `analyticOrderAt_invGammaFactor_eq_count`). -/
theorem HasMeromorphicContinuation.analyticOrderAt_lFunction_of_completed_ne_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hne : d.completed s ≠ 0) :
    analyticOrderAt (lFunction d) s = analyticOrderAt d.invGammaFactor s := by
  have haL := HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hs
  have hac := hM.analyticAt s hs
  have hord := HasMeromorphicContinuation.meromorphicOrderAt_lFunction hM s
  rw [haL.meromorphicOrderAt_eq, (d.analyticAt_invGammaFactor s).meromorphicOrderAt_eq,
    hac.meromorphicOrderAt_eq, hac.analyticOrderAt_eq_zero.mpr hne] at hord
  simp only [ENat.map_zero, Nat.cast_zero, WithTop.coe_zero, add_zero] at hord
  exact ENat.map_natCast_injective hord

/-- At any regular point `d.polarOrder s = 0` where `d.completed s ≠ 0`, `lFunction d s = 0` holds
if and only if `s` lies on the shifted pole lattice of `d.gammaR` or `d.gammaC`. -/
theorem HasMeromorphicContinuation.lFunction_eq_zero_iff_of_completed_ne_zero
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hne : d.completed s ≠ 0) :
    lFunction d s = 0 ↔
      (∃ μ ∈ d.gammaR, ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) ∨
        (∃ ν ∈ d.gammaC, ∃ n : ℕ, s + ν = -(n : ℂ)) := by
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hs, mul_eq_zero,
    or_iff_left hne, mul_eq_zero,
    or_iff_right (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))),
    d.invGammaFactor_eq_zero_iff_exists]

/-! ### Asymmetric functional equation -/

/-- **Asymmetric functional equation** of the uncompleted $L$-function: for a meromorphically
continued record `d` satisfying `HasFunctionalEquation`, at every point `s : ℂ` with
`d.polarOrder s = 0` and `d.dual.gammaFactor (1 - s) ≠ 0`,
`lFunction d s = d.rootNumber * N^(1 / 2 - s) * d.invGammaFactor s * d.dual.gammaFactor (1 - s) *
lFunction d.dual (1 - s)`. -/
theorem HasFunctionalEquation.lFunction_eq_mul_dual_lFunction_one_sub
    (hF : d.HasFunctionalEquation) (hM : d.HasMeromorphicContinuation) {s : ℂ}
    (hs : d.polarOrder s = 0) (hγ : d.dual.gammaFactor (1 - s) ≠ 0) :
    lFunction d s =
      d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) * d.invGammaFactor s *
        d.dual.gammaFactor (1 - s) * lFunction d.dual (1 - s) := by
  have hs' : d.polarOrder (1 - conj s) = 0 := by rw [hF.polarOrder_one_sub_conj, hs]
  have hdual_pole : d.dual.polarOrder (1 - s) = 0 := by
    rw [AnalyticLFunctionData.dual_polarOrder_apply, map_sub, map_one]
    exact hs'
  rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hs,
    hF.completed_eq s hs hs',
    HasMeromorphicContinuation.completed_eq_mul_lFunction hM.dual hdual_pole hγ,
    AnalyticLFunctionData.dual_conductor]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) =
      ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    congr 1
    ring
  calc
    ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
        (d.rootNumber * (((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) * d.dual.gammaFactor (1 - s) *
          lFunction d.dual (1 - s))) =
      d.rootNumber * (((d.conductor : ℕ) : ℂ) ^ (-s / 2) *
        ((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2)) * d.invGammaFactor s *
        d.dual.gammaFactor (1 - s) * lFunction d.dual (1 - s) := by ring
    _ = d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) * d.invGammaFactor s *
          d.dual.gammaFactor (1 - s) * lFunction d.dual (1 - s) := by rw [hpow]

end MeromorphicContinuation

/-! ### Classical specializations: Riemann zeta and primitive Dirichlet $L$-functions -/

private lemma analyticOrderNatAt_riemannZetaData_invGammaFactor_zero :
    analyticOrderNatAt riemannZetaData.invGammaFactor 0 = 1 := by
  classical
  have hc := riemannZetaData.analyticOrderAt_invGammaFactor_eq_count 0
  have h1 : (riemannZetaData.gammaR.countP fun μ ↦ ∃ n : ℕ, (0 : ℂ) + μ = -(2 * (n : ℂ))) = 1 := by
    rw [riemannZetaData_gammaR, ← Multiset.cons_zero,
      Multiset.countP_cons_of_pos _ ⟨0, by simp⟩, Multiset.countP_zero]
  have h2 : (riemannZetaData.gammaC.countP fun ν ↦ ∃ n : ℕ, (0 : ℂ) + ν = -(n : ℂ)) = 0 := by
    simp
  rw [h1, h2] at hc
  simp only [analyticOrderNatAt, hc, Nat.add_zero, Nat.cast_one, ENat.toNat_one]

/-- The uncompleted $L$-function of `riemannZetaData` is analytic at every `s ≠ 1`, including at the
removable pole-zero cancellation `s = 0`. -/
theorem analyticAt_riemannZetaData_lFunction {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (lFunction riemannZetaData) s := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [HasMeromorphicContinuation.analyticAt_lFunction_iff
        riemannZetaData_hasMeromorphicContinuation,
      analyticOrderNatAt_riemannZetaData_invGammaFactor_zero]
    simp
  · exact HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
      riemannZetaData_hasMeromorphicContinuation (by simp [Ne.symm hs0, Ne.symm hs])

/-- For every `s ≠ 1`, `lFunction riemannZetaData s = riemannZeta s`, including at `s = 0` where
the simple zero of `Γ_ℝ(s)⁻¹` cancels the simple pole of `completedRiemannZeta`. -/
theorem riemannZetaData_lFunction_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    lFunction riemannZetaData s = riemannZeta s := by
  refine TauCeti.eq_of_meromorphic_of_eqOn_halfPlane
    (meromorphic_lFunction riemannZetaData) TauCeti.meromorphic_riemannZeta (σ := 1) ?_
    (analyticAt_riemannZetaData_lFunction hs) (analyticOn_riemannZeta s hs)
  intro z hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hp : riemannZetaData.polarOrder z = 0 := by simp [Ne.symm hz0, Ne.symm hz1]
  have hγ : riemannZetaData.gammaFactor z ≠ 0 := by
    rw [riemannZetaData_gammaFactor]
    exact Gammaℝ_ne_zero_of_re_pos (by linarith [Set.mem_ofPred_eq.mp hz])
  rw [HasDirichletAgreement.lFunction_eq_LSeries riemannZetaData_hasDirichletAgreement
    riemannZetaData_hasMeromorphicContinuation hz hp hγ]
  have hcoeff : riemannZetaData.coeff = fun n ↦ (ArithmeticFunction.zeta n : ℂ) :=
    funext riemannZetaData_coeff
  rw [hcoeff]
  exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz

/-- At `s = 0`, the removable singularity of `lFunction riemannZetaData` evaluates to `-1 / 2`. -/
@[simp, grind =]
theorem riemannZetaData_lFunction_zero : lFunction riemannZetaData 0 = -1 / 2 := by
  rw [riemannZetaData_lFunction_eq_of_ne_one zero_ne_one, riemannZeta_zero]

/-- `lFunction riemannZetaData` has a simple pole (`meromorphicOrderAt = -1`) at `s = 1`. -/
@[simp]
theorem meromorphicOrderAt_riemannZetaData_lFunction_one :
    meromorphicOrderAt (lFunction riemannZetaData) 1 = (-1 : ℤ) := by
  have hp : riemannZetaData.polarOrder 1 ≠ 0 := by simp
  rw [HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero
    riemannZetaData_hasMeromorphicContinuation hp]
  have hγ : riemannZetaData.invGammaFactor 1 ≠ 0 := by
    rw [Ne, AnalyticLFunctionData.invGammaFactor_eq_zero_iff, riemannZetaData_gammaFactor]
    exact Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have ho : analyticOrderNatAt riemannZetaData.invGammaFactor 1 = 0 := by
    rw [analyticOrderNatAt,
      (riemannZetaData.analyticAt_invGammaFactor 1).analyticOrderAt_eq_zero.mpr hγ,
      ENat.toNat_zero]
  simp [ho]

/-- At `s = 0`, `lFunction riemannZetaData` has analytic vanishing order `0` (it is analytic and
nonzero). -/
@[simp]
theorem analyticOrderAt_riemannZetaData_lFunction_zero :
    analyticOrderAt (lFunction riemannZetaData) 0 = 0 :=
  (analyticAt_riemannZetaData_lFunction zero_ne_one).analyticOrderAt_eq_zero.mpr (by simp)

/-- Every negative even integer `-(2 * (n + 1) : ℂ)` (`n : ℕ`) is a simple trivial zero of
`lFunction riemannZetaData` (`analyticOrderAt = 1`). -/
theorem analyticOrderAt_riemannZetaData_lFunction_neg_two_mul_add_one (n : ℕ) :
    analyticOrderAt (lFunction riemannZetaData) (-(2 * ((n : ℂ) + 1))) = 1 := by
  classical
  set s : ℂ := -(2 * ((n : ℂ) + 1))
  have hs0 : s ≠ 0 := by
    have hre : s.re = -(2 * ((n : ℝ) + 1)) := by simp [s]
    intro h
    rw [h, zero_re] at hre
    linarith
  have hs1 : s ≠ 1 := by
    have hre : s.re = -(2 * ((n : ℝ) + 1)) := by simp [s]
    intro h
    rw [h, one_re] at hre
    linarith
  have hp : riemannZetaData.polarOrder s = 0 := by simp [Ne.symm hs0, Ne.symm hs1]
  have h1s : 1 < (1 - s).re := by
    simp only [s, sub_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      add_re, natCast_re]
    linarith
  have hc : riemannZetaData.completed s ≠ 0 := by
    rw [riemannZetaData_completed, ← completedRiemannZeta_one_sub s]
    have h1s0 : 1 - s ≠ 0 := by
      intro h
      rw [h, zero_re] at h1s
      norm_num at h1s
    have hζ := riemannZeta_def_of_ne_zero h1s0
    have hζne : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1s
    intro hcomp
    rw [hcomp, zero_div] at hζ
    exact hζne hζ
  rw [HasMeromorphicContinuation.analyticOrderAt_lFunction_of_completed_ne_zero
      riemannZetaData_hasMeromorphicContinuation hp hc,
    riemannZetaData.analyticOrderAt_invGammaFactor_eq_count]
  have hcR : (riemannZetaData.gammaR.countP fun μ ↦ ∃ m : ℕ, s + μ = -(2 * (m : ℂ))) = 1 := by
    rw [riemannZetaData_gammaR, ← Multiset.cons_zero,
      Multiset.countP_cons_of_pos _ ⟨n + 1, by simp [s]⟩, Multiset.countP_zero]
  have hcC : (riemannZetaData.gammaC.countP fun ν ↦ ∃ m : ℕ, s + ν = -(m : ℂ)) = 0 := by simp
  rw [hcR, hcC]
  simp

/-- For every nonprincipal primitive Dirichlet character `χ ≠ 1`, the uncompleted $L$-function of
`dirichletData χ hχ` coincides with `χ.LFunction` on all of `ℂ`. -/
@[simp, grind =]
theorem dirichletData_lFunction_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    lFunction (dirichletData χ hχ) = χ.LFunction := by
  have hp0 : ∀ s : ℂ, (dirichletData χ hχ).polarOrder s = 0 := fun s ↦ by
    rw [dirichletData_polarOrder_eq_zero χ hχ hne]
    rfl
  have haL : AnalyticOnNhd ℂ (lFunction (dirichletData χ hχ)) Set.univ := fun s _ ↦
    HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
      (dirichletData_hasMeromorphicContinuation χ hχ) (hp0 s)
  have haχ : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun s _ ↦
    (DirichletCharacter.differentiable_LFunction hne).analyticAt s
  refine TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane haL.meromorphicNFOn haχ.meromorphicNFOn
    (σ := 1) fun s hs ↦ ?_
  have hγ : (dirichletData χ hχ).gammaFactor s ≠ 0 := by
    rw [dirichletData_gammaFactor]
    exact χ.gammaFactor_ne_zero_of_re_pos (by linarith [Set.mem_ofPred_eq.mp hs])
  rw [HasDirichletAgreement.lFunction_eq_LSeries (dirichletData_hasDirichletAgreement χ hχ)
      (dirichletData_hasMeromorphicContinuation χ hχ) hs (hp0 s) hγ,
    χ.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun hn ↦ dirichletData_coeff_of_ne_zero χ hχ hn) s

end PaperLib.LSeries

namespace PaperLib.DirichletCharacter

open PaperLib.LSeries TauCeti.LFunctions TauCeti.Multiquadratic

section TrivialZeros

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

private lemma subsingleton_subtype_eq_neg_two_mul (z : ℂ) :
    Subsingleton {m : ℕ // z = -(2 * (m : ℂ))} :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
    have hre := congrArg Complex.re (ha.symm.trans hb)
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero] at hre
    exact_mod_cast (by linarith : (a : ℝ) = b)⟩

private lemma analyticOrderAt_LFunction_eq_invGammaFactor_of_re_nonpos
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0) :
    analyticOrderAt χ.LFunction s =
      analyticOrderAt (dirichletData χ hχ).invGammaFactor s := by
  rw [← dirichletData_lFunction_eq χ hχ hne]
  have hp : (dirichletData χ hχ).polarOrder s = 0 := by
    rw [dirichletData_polarOrder_eq_zero χ hχ hne]
    rfl
  have hc : (dirichletData χ hχ).completed s ≠ 0 := by
    rw [← congrFun (dirichletData_entireCompletion_of_ne_one χ hχ hne) s]
    exact dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ hs
  exact HasMeromorphicContinuation.analyticOrderAt_lFunction_of_completed_ne_zero
    (dirichletData_hasMeromorphicContinuation χ hχ) hp hc

/-- On `s.re ≤ 0`, the analytic vanishing order of `χ.LFunction` for an even nonprincipal primitive
character `χ` is `1` at every nonpositive even integer `s = -2n` (`n : ℕ`) and `0` elsewhere. -/
theorem analyticOrderAt_LFunction_of_even_of_re_nonpos (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (he : χ.Even) {s : ℂ} (hs : s.re ≤ 0) :
    analyticOrderAt χ.LFunction s =
      (Nat.card {n : ℕ // s = -(2 * (n : ℂ))} : ℕ∞) := by
  classical
  rw [analyticOrderAt_LFunction_eq_invGammaFactor_of_re_nonpos hχ hne hs,
    (dirichletData χ hχ).analyticOrderAt_invGammaFactor_eq_count]
  have hC : ((dirichletData χ hχ).gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ)) = 0 := by simp
  rw [hC, add_zero, dirichletData_gammaR, ite_eq_left he, ← Multiset.cons_zero]
  by_cases hex : ∃ n : ℕ, s = -(2 * (n : ℂ))
  · obtain ⟨n, rfl⟩ := hex
    have hne_sub : Nonempty {m : ℕ // -(2 * (n : ℂ)) = -(2 * (m : ℂ))} := ⟨⟨n, rfl⟩⟩
    rw [Multiset.countP_cons_of_pos _ ⟨n, by simp⟩, Multiset.countP_zero,
      @Nat.card_unique _ hne_sub (subsingleton_subtype_eq_neg_two_mul _)]
  · have hex' : ¬ ∃ m : ℕ, s + 0 = -(2 * (m : ℂ)) := by simpa using hex
    have hempty : IsEmpty {m : ℕ // s = -(2 * (m : ℂ))} := ⟨fun ⟨m, hm⟩ ↦ hex ⟨m, hm⟩⟩
    rw [Multiset.countP_cons_of_neg (a := (0 : ℂ)) _ hex', Multiset.countP_zero,
      @Nat.card_of_isEmpty _ hempty]

/-- On `s.re ≤ 0`, the analytic vanishing order of `χ.LFunction` for an odd nonprincipal primitive
character `χ` is `1` at every negative odd integer `s = -(2n + 1)` (`n : ℕ`) and `0` elsewhere. -/
theorem analyticOrderAt_LFunction_of_odd_of_re_nonpos (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (ho : χ.Odd) {s : ℂ} (hs : s.re ≤ 0) :
    analyticOrderAt χ.LFunction s =
      (Nat.card {n : ℕ // s + 1 = -(2 * (n : ℂ))} : ℕ∞) := by
  classical
  rw [analyticOrderAt_LFunction_eq_invGammaFactor_of_re_nonpos hχ hne hs,
    (dirichletData χ hχ).analyticOrderAt_invGammaFactor_eq_count]
  have hC : ((dirichletData χ hχ).gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ)) = 0 := by simp
  rw [hC, add_zero, dirichletData_gammaR, ite_eq_right (DirichletCharacter.Odd.not_even χ ho),
    ← Multiset.cons_zero]
  by_cases hex : ∃ n : ℕ, s + 1 = -(2 * (n : ℂ))
  · rcases hex with ⟨n, hn⟩
    have hne_sub : Nonempty {m : ℕ // s + 1 = -(2 * (m : ℂ))} := ⟨⟨n, hn⟩⟩
    rw [Multiset.countP_cons_of_pos _ ⟨n, hn⟩, Multiset.countP_zero,
      @Nat.card_unique _ hne_sub (subsingleton_subtype_eq_neg_two_mul _)]
  · have hempty : IsEmpty {m : ℕ // s + 1 = -(2 * (m : ℂ))} := ⟨fun ⟨m, hm⟩ ↦ hex ⟨m, hm⟩⟩
    rw [Multiset.countP_cons_of_neg (a := (1 : ℂ)) _ hex, Multiset.countP_zero,
      @Nat.card_of_isEmpty _ hempty]

/-- On `s.re ≤ 0`, a nonprincipal primitive Dirichlet $L$-function vanishes at `s` if and only if
`s` lies on the shifted real-gamma pole lattice `(χ.Even ∧ ∃ n : ℕ, s = -2n) ∨ (χ.Odd ∧ ∃ n : ℕ,
s + 1 = -2n)`. -/
theorem LFunction_eq_zero_iff_exists_of_re_nonpos (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ}
    (hs : s.re ≤ 0) :
    χ.LFunction s = 0 ↔
      (χ.Even ∧ ∃ n : ℕ, s = -(2 * (n : ℂ))) ∨
        (χ.Odd ∧ ∃ n : ℕ, s + 1 = -(2 * (n : ℂ))) := by
  rw [← congrFun (dirichletData_lFunction_eq χ hχ hne) s]
  have hp : (dirichletData χ hχ).polarOrder s = 0 := by
    rw [dirichletData_polarOrder_eq_zero χ hχ hne]
    rfl
  have hc : (dirichletData χ hχ).completed s ≠ 0 := by
    rw [← congrFun (dirichletData_entireCompletion_of_ne_one χ hχ hne) s]
    exact dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ hs
  rw [HasMeromorphicContinuation.lFunction_eq_zero_iff_of_completed_ne_zero
    (dirichletData_hasMeromorphicContinuation χ hχ) hp hc]
  classical
  rcases χ.even_or_odd with he | ho
  · simp [he, DirichletCharacter.Even.not_odd χ he]
  · simp [ho, DirichletCharacter.Odd.not_even χ ho]

/-- An even nonprincipal primitive Dirichlet character has a simple zero (`analyticOrderAt = 1`) of
`χ.LFunction` at `s = 0`. -/
theorem analyticOrderAt_LFunction_zero_of_even (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (he : χ.Even) :
    analyticOrderAt χ.LFunction 0 = 1 := by
  rw [analyticOrderAt_LFunction_of_even_of_re_nonpos hχ hne he (by simp)]
  have hne_sub : Nonempty {n : ℕ // (0 : ℂ) = -(2 * (n : ℂ))} := ⟨⟨0, by simp⟩⟩
  rw [@Nat.card_unique _ hne_sub (subsingleton_subtype_eq_neg_two_mul _), Nat.cast_one]

/-- An odd nonprincipal primitive Dirichlet character is nonvanishing (`analyticOrderAt = 0`) at
`s = 0`. -/
theorem analyticOrderAt_LFunction_zero_of_odd (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (ho : χ.Odd) :
    analyticOrderAt χ.LFunction 0 = 0 := by
  rw [analyticOrderAt_LFunction_of_odd_of_re_nonpos hχ hne ho (by simp)]
  have hempty : IsEmpty {n : ℕ // (0 : ℂ) + 1 = -(2 * (n : ℂ))} :=
    ⟨fun ⟨n, hn⟩ ↦ by
      have hre := congrArg Complex.re hn
      simp only [zero_add, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
        mul_zero, sub_zero] at hre
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith⟩
  rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero]

/-- Unified parity characterization of `analyticOrderAt χ.LFunction 0` for any nonprincipal
primitive Dirichlet character `χ ≠ 1`: `(analyticOrderAt χ.LFunction 0 = 1 ∧ χ.Even) ∨
(analyticOrderAt χ.LFunction 0 = 0 ∧ χ.Odd)`. -/
theorem analyticOrderAt_LFunction_zero (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    (analyticOrderAt χ.LFunction 0 = 1 ∧ χ.Even) ∨
      (analyticOrderAt χ.LFunction 0 = 0 ∧ χ.Odd) := by
  rcases χ.even_or_odd with he | ho
  · exact Or.inl ⟨analyticOrderAt_LFunction_zero_of_even hχ hne he, he⟩
  · exact Or.inr ⟨analyticOrderAt_LFunction_zero_of_odd hχ hne ho, ho⟩

/-- **Parity criterion at $s = 0$**: for a nonprincipal primitive Dirichlet character `χ ≠ 1`,
`χ.LFunction 0 = 0` holds if and only if `χ` is even (`χ (-1) = 1`). -/
theorem LFunction_zero_eq_zero_iff_even (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction 0 = 0 ↔ χ.Even := by
  have ha := (DirichletCharacter.differentiable_LFunction hne).analyticAt 0
  rw [← ha.analyticOrderAt_ne_zero]
  rcases χ.even_or_odd with he | ho
  · simp [he, analyticOrderAt_LFunction_zero_of_even hχ hne he]
  · simp [DirichletCharacter.Odd.not_even χ ho, analyticOrderAt_LFunction_zero_of_odd hχ hne ho]

/-- Negated parity criterion at $s = 0$: for a nonprincipal primitive Dirichlet character `χ ≠ 1`,
`χ.LFunction 0 ≠ 0` holds if and only if `χ` is odd (`χ (-1) = -1`). -/
theorem LFunction_zero_ne_zero_iff_odd (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction 0 ≠ 0 ↔ χ.Odd := by
  rw [Ne, LFunction_zero_eq_zero_iff_even hχ hne]
  rcases χ.even_or_odd with he | ho
  · exact ⟨fun h ↦ (h he).elim, fun ho' ↦ (DirichletCharacter.Odd.not_even χ ho' he).elim⟩
  · exact ⟨fun _ ↦ ho, fun _ ↦ DirichletCharacter.Odd.not_even χ ho⟩

end TrivialZeros

/-! ### Non-vacuity witnesses on nontrivial moduli -/

/-- Positive non-vacuity witness: there exists a primitive nonprincipal complex Dirichlet character
modulo `5` (the even quadratic character attached to discriminant `5`) whose $L$-function has a
simple trivial zero at `s = 0`. -/
theorem exists_primitive_mod_five_LFunction_zero_eq_zero :
    ∃ χ : DirichletCharacter ℂ 5,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Even ∧ χ.LFunction 0 = 0 ∧ analyticOrderAt χ.LFunction 0 = 1 := by
  have h5 : Int.IsFundamentalDiscr 5 := by
    have hp : IsPrimeDiscriminant 5 :=
      isPrimeDiscriminant_iff.mpr (Or.inr ⟨5, by norm_num, Nat.odd_iff.mpr rfl,
        (oddPrimeDiscriminant_of_mod_four_eq_one (by norm_num)).symm⟩)
    exact hp.isFundamentalDiscr
  let χ : DirichletCharacter ℂ 5 := fundamentalDiscriminantCharCast ℂ 5 h5
  have hprim : χ.IsPrimitive := isPrimitive_fundamentalDiscriminantCharCast h5
  have hne : χ ≠ 1 := by
    intro h1
    have := (fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ) h5).mp h1
    norm_num at this
  have heven : χ.Even := by
    rw [DirichletCharacter.Even]
    have hval :=
      fundamentalDiscriminantCharCast_apply (D := 5) (R := ℂ) h5 (-1 : ZMod (5 : ℤ).natAbs)
    have hsign : (5 : ℤ).sign = 1 := rfl
    rw [fundamentalDiscriminantChar_neg_one, hsign, Int.cast_one] at hval
    exact hval
  exact ⟨χ, hprim, hne, heven, (LFunction_zero_eq_zero_iff_even hprim hne).mpr heven,
    analyticOrderAt_LFunction_zero_of_even hprim hne heven⟩

/-- Negative non-vacuity witness: there exists a primitive nonprincipal complex Dirichlet character
modulo `4` (the odd quadratic character attached to discriminant `-4`) whose $L$-function is
nonzero at `s = 0`. -/
theorem exists_primitive_mod_four_LFunction_zero_ne_zero :
    ∃ χ : DirichletCharacter ℂ 4,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Odd ∧ χ.LFunction 0 ≠ 0 ∧ analyticOrderAt χ.LFunction 0 = 0 := by
  have h4 : Int.IsFundamentalDiscr (-4) :=
    isEvenPrimeDiscriminant_neg_four.isPrimeDiscriminant.isFundamentalDiscr
  let χ : DirichletCharacter ℂ 4 := fundamentalDiscriminantCharCast ℂ (-4) h4
  have hprim : χ.IsPrimitive := isPrimitive_fundamentalDiscriminantCharCast h4
  have hne : χ ≠ 1 := by
    intro h1
    have := (fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ) h4).mp h1
    norm_num at this
  have hodd : χ.Odd := by
    rw [DirichletCharacter.Odd]
    have hval :=
      fundamentalDiscriminantCharCast_apply (D := -4) (R := ℂ) h4 (-1 : ZMod (-4 : ℤ).natAbs)
    have hsign : (-4 : ℤ).sign = -1 := rfl
    rw [fundamentalDiscriminantChar_neg_one, hsign, Int.cast_neg, Int.cast_one] at hval
    exact hval
  exact ⟨χ, hprim, hne, hodd, (LFunction_zero_ne_zero_iff_odd hprim hne).mpr hodd,
    analyticOrderAt_LFunction_zero_of_odd hprim hne hodd⟩

end PaperLib.DirichletCharacter
