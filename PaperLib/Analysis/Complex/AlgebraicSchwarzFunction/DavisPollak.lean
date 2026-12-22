/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.Basic
public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Local Schwarz Functions, the Davis–Pollak Law, and Canonical Schwarz Curves

This module constructs local holomorphic Schwarz functions at regular points of planar real
algebraic curves, proves their local uniqueness and involutivity, establishes the Davis–Pollak
local algebraic reflection law for meromorphic maps carrying a non-degenerate continuum on one
planar real algebraic curve into another, and verifies explicit algebraic Schwarz curves (the
real axis, the unit circle, and general Euclidean lines) inside `namespace Complex`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Complex.realAxisPoly`: defining polynomial `y` of the real axis in `ℝ[x, y]`.
* `Complex.unitCirclePoly`: defining polynomial `x ^ 2 + y ^ 2 - 1` of the unit circle.
* `Complex.lineThroughPoly`: defining polynomial of the Euclidean line through `z₁, z₂`.
* `Complex.lineThroughSchwarz`: entire affine Schwarz function of the Euclidean line
  through `z₁ ≠ z₂`.

## Main results

* `Complex.exists_local_schwarzFunction_at_regularPoint`,
  `Complex.eqOn_of_eq_conj_of_accPt`: existence, local uniqueness, and involutivity of
  the local holomorphic Schwarz function at any regular point.
* `Complex.davisPollak_local_relation`: the Davis–Pollak local algebraic reflection law
  for non-constant meromorphic maps between planar real algebraic curves.
* `Complex.complexifyRealPoly_realAxisPoly`,
  `Complex.isRegularPointOfRealPoly_realAxisPoly`,
  `Complex.eval_realAxisPoly_schwarz`: real-axis Schwarz curve characterization
  (`S(z) = z`).
* `Complex.complexifyRealPoly_unitCirclePoly`,
  `Complex.isRegularPointOfRealPoly_unitCirclePoly`,
  `Complex.eval_unitCirclePoly_schwarz`: unit-circle Schwarz curve characterization
  (`S(z) = z⁻¹`).
* `Complex.isRegularPointOfRealPoly_lineThroughPoly`,
  `Complex.eval_complexifyRealPoly_lineThroughPoly`,
  `Complex.eval_lineThroughPoly_schwarz`,
  `Complex.lineThroughSchwarz_eq_conj_iff`,
  `Complex.lineThroughSchwarz_involutive`: general Euclidean line Schwarz curve
  characterization.

## References

* P. J. Davis, *The Schwarz Function and Its Applications*, Carus Mathematical Monographs,
  Vol. 17, Mathematical Association of America, 1974, ISBN 978-0-88385-046-6,
  doi:10.5948/9781614440178.
* P. Davis and H. Pollak, *On the analytic continuation of mapping functions*, Trans. Amer.
  Math. Soc. **87** (1958), 198–225, doi:10.1090/s0002-9947-1958-0095254-8.
* M. Sakai, *Regularity of a boundary having a Schwarz function*, Acta Math. **166** (1991),
  263–297, doi:10.1007/bf02398888.
* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).

## Tags

Schwarz function, Davis-Pollak law, real algebraic curve, analytic continuation,
meromorphic reflection
-/

public section

namespace Complex

open Filter Metric MvPolynomial Polynomial Set Topology
open scoped ComplexConjugate

section LocalSchwarzFunction

/-- At any regular point `z₀` of a planar real algebraic curve `P(x, y) = 0`, there exists a
holomorphic local Schwarz function `S` defined on an open disc `ball z₀ r` satisfying
`S z₀ = conj z₀`, `Q(z, S z) = 0` on `ball z₀ r`, `S z = conj z` on `ball z₀ r' ∩ {P = 0}`,
and involutivity `conj (S (conj (S z))) = z` on `ball z₀ r''`. -/
theorem exists_local_schwarzFunction_at_regularPoint {P : MvPolynomial (Fin 2) ℝ} {z₀ : ℂ}
    (hreg : IsRegularPointOfRealPoly P z₀) :
    ∃ (r : ℝ) (S : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ S (Metric.ball z₀ r) ∧
      S z₀ = conj z₀ ∧
      (∀ z ∈ Metric.ball z₀ r, MvPolynomial.eval ![z, S z] (complexifyRealPoly P) = 0) ∧
      (∃ r' > 0, r' ≤ r ∧ ∀ z ∈ Metric.ball z₀ r' ∩ realPolyZeroLocus P, S z = conj z) ∧
      (∃ r'' > 0, r'' ≤ r ∧ ∀ z ∈ Metric.ball z₀ r'', conj (S (conj (S z))) = z) := by
  set Q := complexifyRealPoly P
  -- Step 1: Apply the holomorphic implicit function theorem to `Q(z, w) = 0` at `(z₀, conj z₀)`.
  have hf_an : AnalyticAt ℂ (fun v : ℂ × ℂ ↦ MvPolynomial.eval ![v.1, v.2] Q) (z₀, conj z₀) := by
    simpa only [MvPolynomial.aeval_eq_eval] using
      AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (E := ℂ × ℂ) (A := ℂ) (B := ℂ) (σ := Fin 2)
        (f := fun v (i : Fin 2) ↦ ![v.1, v.2] i)
        (fun i ↦ by fin_cases i; exacts [analyticAt_fst, analyticAt_snd]) Q
  have hf0 : MvPolynomial.eval ![z₀, conj z₀] Q = 0 := by
    rw [eval_complexifyRealPoly, hreg.1, ofReal_zero]
  have hderiv_ne : deriv (fun w : ℂ ↦ MvPolynomial.eval ![z₀, w] Q) (conj z₀) ≠ 0 := by
    have heq : (fun w : ℂ ↦ MvPolynomial.eval ![z₀, w] Q) =
        fun w ↦ ((toPolyInSecond Q).map (Polynomial.evalRingHom z₀)).eval w := by
      ext w; exact (eval_map_toPolyInSecond Q z₀ w).symm
    rw [heq, Polynomial.deriv, eval_derivative_map_toPolyInSecond]
    exact (eval_pderiv_one_complexifyRealPoly_ne_zero_iff hreg.1).mpr hreg
  obtain ⟨S, hSan, hSz₀, hSzero, hSiff⟩ :=
    hf_an.exists_analyticAt_eventually_eq_zero_iff hf0 hderiv_ne
  obtain ⟨r, hr, hball_r⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hSan.eventually_analyticAt.and hSzero)
  -- Step 2: Shrink discs to deduce `S z = conj z` on the curve and reflection involutivity.
  have hconj_tend : Tendsto (fun z : ℂ ↦ (z, conj z)) (𝓝 z₀) (𝓝 (z₀, conj z₀)) :=
    continuousAt_id.prodMk continuous_conj.continuousAt
  obtain ⟨r₁, hr₁, hball_r₁⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hconj_tend.eventually hSiff)
  have hrefl_tend : Tendsto (fun z : ℂ ↦ (conj (S z), conj z)) (𝓝 z₀) (𝓝 (z₀, conj z₀)) := by
    have h1 : Tendsto (fun z : ℂ ↦ conj (S z)) (𝓝 z₀) (𝓝 z₀) := by
      simpa only [Function.comp_def, hSz₀, conj_conj] using
        continuous_conj.continuousAt.tendsto.comp hSan.continuousAt.tendsto
    exact h1.prodMk_nhds continuous_conj.continuousAt.tendsto
  obtain ⟨r₂, hr₂, hball_r₂⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hrefl_tend.eventually hSiff)
  refine ⟨r, S, hr, fun z hz ↦ (hball_r z hz).1, hSz₀, fun z hz ↦ (hball_r z hz).2,
    ⟨min r r₁, lt_min hr hr₁, min_le_left _ _, fun z hz ↦ ?_⟩,
    ⟨min r r₂, lt_min hr hr₂, min_le_left _ _, fun z hz ↦ ?_⟩⟩
  · have hQ0 : MvPolynomial.eval ![z, conj z] Q = 0 := by
      rw [eval_complexifyRealPoly, hz.2, ofReal_zero]
    exact (hball_r₁ z (Metric.ball_subset_ball (min_le_right _ _) hz.1)).mp hQ0
  · have hQ0 : MvPolynomial.eval ![z, S z] Q = 0 :=
      (hball_r z (Metric.ball_subset_ball (min_le_left _ _) hz)).2
    have hQswap : MvPolynomial.eval ![conj (S z), conj z] Q = 0 := by
      have hh := hermitianInvolution_eval Q (conj (S z)) (conj z)
      rw [complexifyRealPoly_hermitian, conj_conj, conj_conj] at hh
      rw [hh, hQ0, map_zero]
    rw [(hball_r₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)).mp hQswap, conj_conj]

/-- Uniqueness of analytic functions agreeing with `conj` on a set with an accumulation point in
a preconnected set `U`. -/
theorem eqOn_of_eq_conj_of_accPt {U E : Set ℂ} (hUc : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hacc : AccPt z₀ (Filter.principal E))
    {S₁ S₂ : ℂ → ℂ} (hS₁ : AnalyticOnNhd ℂ S₁ U) (hS₂ : AnalyticOnNhd ℂ S₂ U)
    (hE₁ : ∀ z ∈ E, S₁ z = conj z) (hE₂ : ∀ z ∈ E, S₂ z = conj z) :
    Set.EqOn S₁ S₂ U := by
  refine hS₁.eqOn_of_preconnected_of_frequently_eq hS₂ hUc hz₀ ?_
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨W, hWo, hz₀W, hWV⟩ := mem_nhdsWithin.mp hV
  rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at hacc
  obtain ⟨w, hwW, hwE, hwne⟩ := hacc W (hWo.mem_nhds hz₀W)
  exact ⟨w, hWV ⟨hwW, hwne⟩, (hE₁ w hwE).trans (hE₂ w hwE).symm⟩

end LocalSchwarzFunction

section DavisPollak

/-- In a second-countable space `ℂ`, the set of isolated points `{z ∈ E | ¬ AccPt z (𝓟 E)}` of any
subset `E ⊆ ℂ` is countable. -/
private lemma countable_not_accPt (E : Set ℂ) :
    {z ∈ E | ¬ AccPt z (Filter.principal E)}.Countable := by
  set D : Set ℂ := {z ∈ E | ¬ AccPt z (Filter.principal E)}
  have hdisc : IsDiscrete D := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    have hnot : ¬ AccPt z (Filter.principal E) := hz.2
    rw [accPt_iff_nhds] at hnot
    push Not at hnot
    obtain ⟨V, hV, hempty⟩ := hnot
    rw [Filter.inf_principal_eq_bot, mem_nhdsWithin]
    refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV, ?_⟩
    intro w ⟨hwV, hw_ne⟩ hwD
    exact hw_ne (hempty w ⟨interior_subset hwV, hwD.1⟩)
  exact (HereditarilyLindelofSpace.isLindelof D).countable_of_isDiscrete hdisc

/-- An uncountable subset `A` of the zero locus of a nonzero real polynomial `P` meets the zero
locus of some irreducible factor `P₀ ∣ P` in an uncountable set. -/
private lemma exists_irreducible_dvd_uncountable_inter {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0)
    {A : Set ℂ} (hA_uncount : ¬ A.Countable) (hAP : A ⊆ realPolyZeroLocus P) :
    ∃ P₀ : MvPolynomial (Fin 2) ℝ,
      Irreducible P₀ ∧ P₀ ∣ P ∧ ¬ (A ∩ realPolyZeroLocus P₀).Countable := by
  classical
  obtain ⟨factors, hfactors_irr, hfactors_prod⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors P hP
  have hA_sub_union : A ⊆ ⋃ p ∈ factors.toFinset, realPolyZeroLocus p := by
    intro z hzA
    have hzP : MvPolynomial.eval ![z.re, z.im] P = 0 := hAP hzA
    obtain ⟨u, hu⟩ := hfactors_prod
    rw [← hu, MvPolynomial.eval_mul] at hzP
    have hu_ne : MvPolynomial.eval ![z.re, z.im] (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      rw [hceq, MvPolynomial.eval_C]
      exact hcu.ne_zero
    have hprod0 : (factors.map (fun p ↦ MvPolynomial.eval ![z.re, z.im] p)).prod = 0 := by
      simpa [map_multiset_prod] using (mul_eq_zero.mp hzP).resolve_right hu_ne
    obtain ⟨p, hp_mem, hp0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hp_mem) hp0
  have hex_P₀ : ∃ P₀ ∈ factors.toFinset, ¬ (A ∩ realPolyZeroLocus P₀).Countable := by
    by_contra hall_count
    push Not at hall_count
    have hunion_count : (⋃ p ∈ factors.toFinset, A ∩ realPolyZeroLocus p).Countable :=
      Finset.countable_toSet _ |>.biUnion hall_count
    have hA_eq : A = ⋃ p ∈ factors.toFinset, A ∩ realPolyZeroLocus p := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz, _⟩ ↦ hz⟩
      obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp (hA_sub_union hz)
      exact ⟨p, hp, hz, hzp⟩
    exact hA_uncount (hA_eq ▸ hunion_count)
  obtain ⟨P₀, hP₀_mem_fin, hA₀_uncount⟩ := hex_P₀
  have hP₀_mem : P₀ ∈ factors := Multiset.mem_toFinset.mp hP₀_mem_fin
  exact ⟨P₀, (hfactors_irr P₀ hP₀_mem).irreducible,
    (Multiset.dvd_prod hP₀_mem).trans hfactors_prod.dvd, hA₀_uncount⟩

/-- A meromorphic function `f : ℂ → ℂ` that is non-constant on its analytic locus has only
countably many critical points in its analytic locus. -/
private lemma countable_crit_of_meromorphic {f : ℂ → ℂ} (hf_mero : Meromorphic f)
    (hf_nonconst : ∃ w₁ w₂ : ℂ, AnalyticAt ℂ f w₁ ∧ AnalyticAt ℂ f w₂ ∧ f w₁ ≠ f w₂) :
    {z ∈ {w : ℂ | AnalyticAt ℂ f w} | deriv f z = 0}.Countable := by
  let Ω_f : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  have hΩ_f_open : IsOpen Ω_f := isOpen_analyticAt ℂ f
  have hΩ_f_conn : IsConnected Ω_f := by
    have hrank : 1 < Module.rank ℝ ℂ := by rw [rank_real_complex]; exact Nat.one_lt_ofNat
    simpa only [compl_compl] using
      hf_mero.countable_compl_analyticAt.isConnected_compl_of_one_lt_rank hrank
  have hdf_an : AnalyticOnNhd ℂ (deriv f) Ω_f := fun z hz ↦ hz.deriv
  have hdf_not_zero : ∃ w₀ ∈ Ω_f, deriv f w₀ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ := hf_nonconst
    have hdiff : DifferentiableOn ℂ f Ω_f :=
      fun z hz ↦ hz.differentiableAt.differentiableWithinAt
    exact hne (hΩ_f_open.is_const_of_deriv_eq_zero hΩ_f_conn.isPreconnected
      hdiff hall0 hw₂ hw₁).symm
  obtain ⟨w₀, hw₀_Ω, hdw₀_ne⟩ := hdf_not_zero
  set S_crit : Set ℂ := {z ∈ Ω_f | deriv f z = 0}
  have hdisc : IsDiscrete S_crit := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    by_contra hne_bot
    have : (𝓝[≠] z ⊓ Filter.principal S_crit).NeBot := ⟨hne_bot⟩
    have hfreq : ∃ᶠ w in 𝓝[≠] z, deriv f w = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨w, hwV, hwS⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem_inf hV (Filter.mem_principal_self S_crit))
      exact ⟨w, hwV, hwS.2⟩
    exact hdw₀_ne (hdf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hΩ_f_conn.isPreconnected hz.1 hfreq hw₀_Ω)
  exact (HereditarilyLindelofSpace.isLindelof S_crit).countable_of_isDiscrete hdisc

/-- If an irreducible polynomial `Q'₀ ∈ ℂ[z, w]` vanishes along `(f z, g z)` on a disc `ball z₀ r`
where `f` is analytic and `deriv f z₀ ≠ 0`, then `Q'₀` has strictly positive `w`-degree. -/
private lemma natDegree_toPolyInSecond_pos_of_vanishes_on_ball
    {Q'₀ : MvPolynomial (Fin 2) ℂ} (hQ'₀_irr : Irreducible Q'₀)
    {f g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr_pos : 0 < r)
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball z₀ r)) (hz₀_deriv : deriv f z₀ ≠ 0)
    (hQ'₀_van : ∀ z ∈ Metric.ball z₀ r, MvPolynomial.eval ![f z, g z] Q'₀ = 0) :
    0 < (toPolyInSecond Q'₀).natDegree := by
  by_contra hdeg0
  have h0 : (toPolyInSecond Q'₀).natDegree = 0 := by omega
  set p_z : Polynomial ℂ := (toPolyInSecond Q'₀).coeff 0
  have hp_z_eq : toPolyInSecond Q'₀ = Polynomial.C p_z :=
    Polynomial.eq_C_of_natDegree_eq_zero h0
  have hp_z_ne : p_z ≠ 0 := by
    intro hp0
    apply hQ'₀_irr.ne_zero
    apply toPolyInSecond.injective
    rw [hp_z_eq, hp0, Polynomial.C_0, map_zero]
  have hpf_zero : ∀ z ∈ Metric.ball z₀ r, p_z.eval (f z) = 0 := by
    intro z hz
    have hv := hQ'₀_van z hz
    rwa [← eval_map_toPolyInSecond, hp_z_eq, Polynomial.map_C, Polynomial.eval_C,
      Polynomial.coe_evalRingHom] at hv
  have hf_not_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball z₀ r, f z = c := by
    rintro ⟨c, hc⟩
    have hev_c : f =ᶠ[𝓝 z₀] fun _ ↦ c :=
      Filter.mem_of_superset (ball_mem_nhds z₀ hr_pos) hc
    exact hz₀_deriv (by rw [hev_c.deriv_eq, deriv_const])
  rcases hf_an.is_constant_or_isOpen (convex_ball z₀ r).isPreconnected with hconst | hopen
  · exact hf_not_const hconst
  · have himg_open : IsOpen (f '' Metric.ball z₀ r) :=
      hopen (Metric.ball z₀ r) Subset.rfl isOpen_ball
    have himg_fin : (f '' Metric.ball z₀ r).Finite := by
      refine (p_z.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_z_ne,
        Polynomial.IsRoot]
      exact hpf_zero z hz
    obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp himg_open (f z₀)
      ⟨z₀, mem_ball_self hr_pos, rfl⟩
    have hcball_nd : IsNonDegenerateContinuum (Metric.closedBall (f z₀) (ε / 2)) := by
      refine ⟨isCompact_closedBall (f z₀) (ε / 2),
        ⟨⟨f z₀, mem_closedBall_self (half_pos hε).le⟩, Metric.isPreconnected_closedBall⟩,
        ⟨f z₀, mem_closedBall_self (half_pos hε).le, f z₀ + (ε / 2 : ℝ), ?_, ?_⟩⟩
      · rw [mem_closedBall, dist_self_add_left, norm_real, Real.norm_of_nonneg (half_pos hε).le]
      · intro heq
        have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -heq
        linarith [ofReal_eq_zero.mp this]
    exact hcball_nd.infinite
      (himg_fin.subset ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball_ε))

/-- **Davis–Pollak local algebraic reflection law**: let `f : ℂ → ℂ` be meromorphic on `ℂ` and
non-constant on its analytic locus (`∃ w₁ w₂, AnalyticAt ℂ f w₁ ∧ AnalyticAt ℂ f w₂ ∧ f w₁ ≠ f w₂`).
Let `P, P' : MvPolynomial (Fin 2) ℝ` be nonzero, and let `A ⊆ ℂ` be a non-degenerate continuum
with `A ⊆ realPolyZeroLocus P` and `∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ realPolyZeroLocus P'`.
Then there exist an irreducible factor `P₀ ∣ P`, an irreducible factor
`Q'₀ ∣ complexifyRealPoly P'`, a regular point `z₀ ∈ A` of `P₀`, a radius `r > 0`, and an analytic
function `S` on `ball z₀ r` such that:
- `AnalyticOnNhd ℂ f (ball z₀ r)` and `deriv f z₀ ≠ 0`;
- `S z₀ = conj z₀`, `Q_{P₀}(z, S z) = 0` on `ball z₀ r`, and `S z = conj z` on
  `ball z₀ r ∩ realPolyZeroLocus P₀`;
- `0 < (toPolyInSecond Q'₀).natDegree`;
- for all `z ∈ ball z₀ r`, `u ↦ conj (f (conj (S u)))` is analytic at `z` and satisfies
  `Q'₀(f z, conj (f (conj (S z)))) = 0`. -/
theorem davisPollak_local_relation {f : ℂ → ℂ} (hf_mero : Meromorphic f)
    (hf_nonconst : ∃ w₁ w₂ : ℂ, AnalyticAt ℂ f w₁ ∧ AnalyticAt ℂ f w₂ ∧ f w₁ ≠ f w₂)
    {P P' : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hP' : P' ≠ 0)
    {A : Set ℂ} (hA : IsNonDegenerateContinuum A)
    (hAP : A ⊆ realPolyZeroLocus P)
    (hAfP' : ∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ realPolyZeroLocus P') :
    ∃ (P₀ : MvPolynomial (Fin 2) ℝ) (Q'₀ : MvPolynomial (Fin 2) ℂ)
      (z₀ : ℂ) (r : ℝ) (S : ℂ → ℂ),
      Irreducible P₀ ∧ P₀ ∣ P ∧
      Irreducible Q'₀ ∧ Q'₀ ∣ complexifyRealPoly P' ∧
      z₀ ∈ A ∧ IsRegularPointOfRealPoly P₀ z₀ ∧
      0 < r ∧ AnalyticOnNhd ℂ f (Metric.ball z₀ r) ∧ deriv f z₀ ≠ 0 ∧
      AnalyticOnNhd ℂ S (Metric.ball z₀ r) ∧ S z₀ = conj z₀ ∧
      (∀ z ∈ Metric.ball z₀ r, MvPolynomial.eval ![z, S z] (complexifyRealPoly P₀) = 0) ∧
      (∀ z ∈ Metric.ball z₀ r ∩ realPolyZeroLocus P₀, S z = conj z) ∧
      0 < (toPolyInSecond Q'₀).natDegree ∧
      ∀ z ∈ Metric.ball z₀ r,
        AnalyticAt ℂ (fun u ↦ conj (f (conj (S u)))) z ∧
        MvPolynomial.eval ![f z, conj (f (conj (S z)))] Q'₀ = 0 := by
  -- Step 1: Pick an irreducible factor `P₀ ∣ P` meeting `A` in an uncountable set `A₀`.
  obtain ⟨P₀, hP₀_irr, hP₀_dvd, hA₀_uncount⟩ :=
    exists_irreducible_dvd_uncountable_inter hP hA.uncountable hAP
  set A₀ : Set ℂ := A ∩ realPolyZeroLocus P₀
  -- Step 2: Avoid the countable set of poles, critical points, singular points, and isolated pts.
  let Ω_f : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  let Bad : Set ℂ :=
    Ω_fᶜ ∪ {z ∈ Ω_f | deriv f z = 0} ∪
      {z ∈ realPolyZeroLocus P₀ | ¬ IsRegularPointOfRealPoly P₀ z} ∪
      {z ∈ A₀ | ¬ AccPt z (Filter.principal A₀)}
  have hBad_count : Bad.Countable :=
    ((hf_mero.countable_compl_analyticAt.union
      (countable_crit_of_meromorphic hf_mero hf_nonconst)).union
      (finite_singularPoints_of_irreducible hP₀_irr).countable).union
      (countable_not_accPt A₀)
  have hex_z₀ : (A₀ \ Bad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hA₀_uncount (hBad_count.mono hempty)
  obtain ⟨z₀, hz₀_A₀, hz₀_good⟩ := hex_z₀
  simp only [Bad, Set.mem_union, not_or] at hz₀_good
  obtain ⟨⟨⟨hz₀_an_not, hz₀_crit_not⟩, hz₀_sing_not⟩, hz₀_iso_not⟩ := hz₀_good
  have hz₀_an : AnalyticAt ℂ f z₀ := not_not.mp (by simpa [Ω_f] using hz₀_an_not)
  have hz₀_deriv : deriv f z₀ ≠ 0 := fun h0 ↦ hz₀_crit_not ⟨hz₀_an, h0⟩
  have hz₀_reg : IsRegularPointOfRealPoly P₀ z₀ :=
    by_contra fun hnreg ↦ hz₀_sing_not ⟨hz₀_A₀.2, hnreg⟩
  have hz₀_acc : AccPt z₀ (Filter.principal A₀) :=
    by_contra fun hnacc ↦ hz₀_iso_not ⟨hz₀_A₀, hnacc⟩
  -- Step 3: Build local Schwarz function `S` at `z₀` and shrink `ball z₀ r` for `f` and `g_refl`.
  obtain ⟨r₁, S, hr₁_pos, hS_an₁, hSz₀, hS_Q₁, ⟨r'₁, hr'₁_pos, hr'₁_le, hS_conj₁⟩, -⟩ :=
    exists_local_schwarzFunction_at_regularPoint hz₀_reg
  have hΩ_f_open : IsOpen Ω_f := isOpen_analyticAt ℂ f
  have hconjS_tend : Tendsto (fun z : ℂ ↦ conj (S z)) (𝓝 z₀) (𝓝 z₀) := by
    have hcomp := continuous_conj.continuousAt.tendsto.comp
      (hS_an₁ z₀ (mem_ball_self hr₁_pos)).continuousAt.tendsto
    simpa only [Function.comp_def, hSz₀, conj_conj] using hcomp
  have hev_Ω : ∀ᶠ z in 𝓝 z₀, z ∈ Ω_f ∧ conj (S z) ∈ Ω_f :=
    Filter.inter_mem (hΩ_f_open.mem_nhds hz₀_an)
      (hconjS_tend (hΩ_f_open.mem_nhds hz₀_an))
  obtain ⟨r₂, hr₂_pos, hball_r₂⟩ := Metric.eventually_nhds_iff_ball.mp hev_Ω
  set r : ℝ := min r'₁ r₂
  have hr_pos : 0 < r := lt_min hr'₁_pos hr₂_pos
  have hr_le_r₁ : r ≤ r₁ := (min_le_left _ _).trans hr'₁_le
  have hf_an_ball : AnalyticOnNhd ℂ f (Metric.ball z₀ r) :=
    fun z hz ↦ (hball_r₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)).1
  have hS_an_ball : AnalyticOnNhd ℂ S (Metric.ball z₀ r) :=
    hS_an₁.mono (Metric.ball_subset_ball hr_le_r₁)
  let g_refl : ℂ → ℂ := fun u ↦ conj (f (conj (S u)))
  have hg_an_ball : AnalyticOnNhd ℂ g_refl (Metric.ball z₀ r) := fun z hz ↦
    (TauCeti.analyticAt_conj_conj_iff.mpr
      (hball_r₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)).2).comp (hS_an_ball z hz)
  -- Step 4: Propagate `Q'(f z, g_refl z) = 0` from `A₀` to `ball z₀ r` and factor out `Q'₀ ∣ Q'`.
  set Q' := complexifyRealPoly P'
  have hΨ_an : AnalyticOnNhd ℂ (fun z ↦ MvPolynomial.eval ![f z, g_refl z] Q')
      (Metric.ball z₀ r) := by
    simpa only [MvPolynomial.aeval_eq_eval] using
      AnalyticOnNhd.aeval_mvPolynomial (𝕜 := ℂ) (E := ℂ) (A := ℂ) (B := ℂ) (σ := Fin 2)
        (f := fun z (i : Fin 2) ↦ ![f z, g_refl z] i)
        (fun i ↦ by fin_cases i; exacts [hf_an_ball, hg_an_ball]) Q'
  have hΨ_freq0 : ∃ᶠ z in 𝓝[≠] z₀, MvPolynomial.eval ![f z, g_refl z] Q' = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨W, hWo, hz₀W, hWV⟩ := mem_nhdsWithin.mp hV
    rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at hz₀_acc
    obtain ⟨w, hw_in, hw_A₀, hw_ne⟩ :=
      hz₀_acc (W ∩ Metric.ball z₀ r)
        (Filter.inter_mem (hWo.mem_nhds hz₀W) (ball_mem_nhds z₀ hr_pos))
    refine ⟨w, hWV ⟨hw_in.1, hw_ne⟩, ?_⟩
    have hw_S : S w = conj w :=
      hS_conj₁ w ⟨Metric.ball_subset_ball (min_le_left _ _) hw_in.2, hw_A₀.2⟩
    have hgw : g_refl w = conj (f w) := by simp [g_refl, hw_S]
    have hfw_P' : MvPolynomial.eval ![(f w).re, (f w).im] P' = 0 :=
      hAfP' w hw_A₀.1 (hf_an_ball w hw_in.2)
    rw [hgw, eval_complexifyRealPoly, hfw_P', ofReal_zero]
  have hΨ_zero : ∀ z ∈ Metric.ball z₀ r, MvPolynomial.eval ![f z, g_refl z] Q' = 0 :=
    hΨ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball z₀ r).isPreconnected (mem_ball_self hr_pos) hΨ_freq0
  have hball_conn : IsConnected (Metric.ball z₀ r) :=
    ⟨⟨z₀, mem_ball_self hr_pos⟩, (convex_ball z₀ r).isPreconnected⟩
  obtain ⟨Q'₀, hQ'₀_irr, hQ'₀_dvd, hQ'₀_van⟩ :=
    exists_irreducible_dvd_eval_eq_zero (complexifyRealPoly_ne_zero hP') isOpen_ball hball_conn
      hf_an_ball hg_an_ball hΨ_zero
  -- Step 5: Verify `0 < (toPolyInSecond Q'₀).natDegree` via the open mapping theorem.
  have hdeg_pos : 0 < (toPolyInSecond Q'₀).natDegree :=
    natDegree_toPolyInSecond_pos_of_vanishes_on_ball hQ'₀_irr hr_pos hf_an_ball hz₀_deriv hQ'₀_van
  refine ⟨P₀, Q'₀, z₀, r, S, hP₀_irr, hP₀_dvd, hQ'₀_irr, hQ'₀_dvd, hz₀_A₀.1, hz₀_reg,
    hr_pos, hf_an_ball, hz₀_deriv, hS_an_ball, hSz₀,
    fun z hz ↦ hS_Q₁ z (Metric.ball_subset_ball hr_le_r₁ hz),
    fun z hz ↦ hS_conj₁ z ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩,
    hdeg_pos, fun z hz ↦ ⟨hg_an_ball z hz, hQ'₀_van z hz⟩⟩

end DavisPollak

section CanonicalCurves

/-- Defining polynomial `P(x, y) = y` of the real axis in `ℝ[x, y]`. -/
@[expose]
noncomputable def realAxisPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1

/-- Unfolded characterization of `Complex.realAxisPoly`. -/
theorem realAxisPoly_def : realAxisPoly = MvPolynomial.X 1 :=
  rfl

/-- Membership in the zero locus of `realAxisPoly` characterizes the real axis `z.im = 0`. -/
@[grind =]
theorem mem_realPolyZeroLocus_realAxisPoly {z : ℂ} :
    z ∈ realPolyZeroLocus realAxisPoly ↔ z.im = 0 := by
  simp [realAxisPoly]

/-- Complexification of `realAxisPoly` is `(z - w) / (2 * i)`. -/
theorem complexifyRealPoly_realAxisPoly :
    complexifyRealPoly realAxisPoly =
      MvPolynomial.C (1 / (2 * I) : ℂ) * (MvPolynomial.X 0 - MvPolynomial.X 1) :=
  complexifyRealPoly_X_one

/-- Every point on the real axis is a regular point of `realAxisPoly`. -/
theorem isRegularPointOfRealPoly_realAxisPoly {z : ℂ} (hz : z.im = 0) :
    IsRegularPointOfRealPoly realAxisPoly z := by
  refine ⟨by simp [realAxisPoly, hz], Or.inr ?_⟩
  simp [realAxisPoly, MvPolynomial.pderiv_X]

/-- The Schwarz function `S(z) = z` of the real axis satisfies the complexified equation
everywhere on `ℂ` and agrees with `conj` on `realPolyZeroLocus realAxisPoly`. -/
theorem eval_realAxisPoly_schwarz (z : ℂ) :
    MvPolynomial.eval ![z, z] (complexifyRealPoly realAxisPoly) = 0 ∧
      (z ∈ realPolyZeroLocus realAxisPoly → z = conj z) := by
  refine ⟨by simp [complexifyRealPoly_realAxisPoly], fun hz ↦ ?_⟩
  rw [mem_realPolyZeroLocus_realAxisPoly] at hz
  apply Complex.ext <;> simp [hz]

/-- Defining polynomial `P(x, y) = x ^ 2 + y ^ 2 - 1` of the unit circle in `ℝ[x, y]`. -/
@[expose]
noncomputable def unitCirclePoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1

/-- Unfolded characterization of `Complex.unitCirclePoly`. -/
theorem unitCirclePoly_def :
    unitCirclePoly = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :=
  rfl

/-- Membership in the zero locus of `unitCirclePoly` characterizes the unit circle `‖z‖ = 1`. -/
@[grind =]
theorem mem_realPolyZeroLocus_unitCirclePoly {z : ℂ} :
    z ∈ realPolyZeroLocus unitCirclePoly ↔ ‖z‖ = 1 := by
  rw [mem_realPolyZeroLocus, unitCirclePoly_def]
  have hev : MvPolynomial.eval ![z.re, z.im]
      (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - 1) =
      z.re * z.re + z.im * z.im - 1 := by
    simp [sq]
  rw [hev, sub_eq_zero, ← normSq_apply]
  constructor
  · intro h
    have hsq : ‖z‖ ^ 2 = 1 := by rwa [← normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  · intro h
    rw [normSq_eq_norm_sq, h, one_pow]

/-- Complexification of `unitCirclePoly` is `z * w - 1`. -/
theorem complexifyRealPoly_unitCirclePoly :
    complexifyRealPoly unitCirclePoly = MvPolynomial.X 0 * MvPolynomial.X 1 - 1 := by
  rw [unitCirclePoly_def]
  simp only [complexifyRealPoly_sub, complexifyRealPoly_add, sq, complexifyRealPoly_mul,
    complexifyRealPoly_X_zero, complexifyRealPoly_X_one, complexifyRealPoly_one]
  set c₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 2 : ℂ)
  set c₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / (2 * I) : ℂ)
  set x₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  set x₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  have h1 : c₁ * c₁ = MvPolynomial.C (1 / 4 : ℂ) := by
    simp only [c₁, ← map_mul]; norm_num
  have h2 : c₂ * c₂ = -MvPolynomial.C (1 / 4 : ℂ) := by
    simp only [c₂, ← map_mul, ← map_neg]
    congr 1
    have h2i : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    field_simp [h2i]
    rw [I_sq]
    norm_num
  have hsum : c₁ * (x₀ + x₁) * (c₁ * (x₀ + x₁)) + c₂ * (x₀ - x₁) * (c₂ * (x₀ - x₁)) =
      MvPolynomial.C (1 / 4 : ℂ) * ((x₀ + x₁) * (x₀ + x₁) - (x₀ - x₁) * (x₀ - x₁)) := by
    have hring : c₁ * (x₀ + x₁) * (c₁ * (x₀ + x₁)) + c₂ * (x₀ - x₁) * (c₂ * (x₀ - x₁)) =
        (c₁ * c₁) * ((x₀ + x₁) * (x₀ + x₁)) + (c₂ * c₂) * ((x₀ - x₁) * (x₀ - x₁)) := by ring
    rw [hring, h1, h2]
    ring
  have hdiff : (x₀ + x₁) * (x₀ + x₁) - (x₀ - x₁) * (x₀ - x₁) =
      MvPolynomial.C (4 : ℂ) * (x₀ * x₁) := by
    rw [map_ofNat]; ring
  rw [hsum, hdiff, ← mul_assoc, ← map_mul]
  norm_num

/-- Every point on the unit circle is a regular point of `unitCirclePoly`. -/
theorem isRegularPointOfRealPoly_unitCirclePoly {z : ℂ} (hz : ‖z‖ = 1) :
    IsRegularPointOfRealPoly unitCirclePoly z := by
  have hz_mem : z ∈ realPolyZeroLocus unitCirclePoly :=
    mem_realPolyZeroLocus_unitCirclePoly.mpr hz
  rw [← eval_pderiv_one_complexifyRealPoly_ne_zero_iff hz_mem,
    complexifyRealPoly_unitCirclePoly]
  have hpderiv : MvPolynomial.pderiv 1
      ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℂ)) =
      MvPolynomial.X 0 := by
    simp [map_sub, Derivation.leibniz, MvPolynomial.pderiv_X]
  rw [hpderiv]
  simp only [MvPolynomial.eval_X, Matrix.cons_val_zero]
  intro h0
  rw [h0, norm_zero] at hz
  norm_num at hz

/-- For `z ≠ 0`, the Schwarz function `S(z) = z⁻¹` of the unit circle satisfies the complexified
equation, agrees with `conj` on the unit circle, and has involutive reflection
`conj (S (conj (S z))) = z`. -/
theorem eval_unitCirclePoly_schwarz {z : ℂ} (hz : z ≠ 0) :
    MvPolynomial.eval ![z, z⁻¹] (complexifyRealPoly unitCirclePoly) = 0 ∧
      (z ∈ realPolyZeroLocus unitCirclePoly → z⁻¹ = conj z) ∧
      conj ((conj (z⁻¹))⁻¹) = z := by
  refine ⟨?_, ?_, by simp⟩
  · rw [complexifyRealPoly_unitCirclePoly]
    simp [mul_inv_cancel₀ hz]
  · intro hmem
    have hnorm : ‖z‖ = 1 := mem_realPolyZeroLocus_unitCirclePoly.mp hmem
    have hmul : z * conj z = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hnorm, one_pow, ofReal_one]
    exact inv_eq_of_mul_eq_one_right hmul

/-- Defining polynomial of the Euclidean line through two points `z₁, z₂ ∈ ℂ`:
`Im(z₂ - z₁) * (x - Re z₁) - Re(z₂ - z₁) * (y - Im z₁)`. -/
@[expose]
noncomputable def lineThroughPoly (z₁ z₂ : ℂ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (z₂ - z₁).im * (MvPolynomial.X 0 - MvPolynomial.C z₁.re) -
    MvPolynomial.C (z₂ - z₁).re * (MvPolynomial.X 1 - MvPolynomial.C z₁.im)

/-- Unfolded characterization of `Complex.lineThroughPoly`. -/
theorem lineThroughPoly_def (z₁ z₂ : ℂ) :
    lineThroughPoly z₁ z₂ =
      MvPolynomial.C (z₂ - z₁).im * (MvPolynomial.X 0 - MvPolynomial.C z₁.re) -
        MvPolynomial.C (z₂ - z₁).re * (MvPolynomial.X 1 - MvPolynomial.C z₁.im) :=
  rfl

/-- Entire affine Schwarz function `S(z) = conj z₁ + (conj (z₂ - z₁) / (z₂ - z₁)) * (z - z₁)` of the
Euclidean line through `z₁ ≠ z₂`. -/
@[expose]
noncomputable def lineThroughSchwarz (z₁ z₂ z : ℂ) : ℂ :=
  conj z₁ + (conj (z₂ - z₁) / (z₂ - z₁)) * (z - z₁)

/-- Unfolded characterization of `Complex.lineThroughSchwarz`. -/
theorem lineThroughSchwarz_def (z₁ z₂ z : ℂ) :
    lineThroughSchwarz z₁ z₂ z =
      conj z₁ + (conj (z₂ - z₁) / (z₂ - z₁)) * (z - z₁) :=
  rfl

/-- Evaluating `lineThroughSchwarz z₁ z₂` at `z₁` returns `conj z₁`. -/
@[simp]
theorem lineThroughSchwarz_self (z₁ z₂ : ℂ) :
    lineThroughSchwarz z₁ z₂ z₁ = conj z₁ := by
  simp [lineThroughSchwarz_def]

/-- Evaluating `lineThroughSchwarz z₁ z₂` at `z₂` (for `z₁ ≠ z₂`) returns `conj z₂`. -/
@[simp]
theorem lineThroughSchwarz_apply_second {z₁ z₂ : ℂ} (h12 : z₁ ≠ z₂) :
    lineThroughSchwarz z₁ z₂ z₂ = conj z₂ := by
  have hδ : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  rw [lineThroughSchwarz_def, div_mul_cancel₀ _ hδ, ← map_add, add_sub_cancel]

/-- Every point on the line through `z₁ ≠ z₂` is a regular point of `lineThroughPoly z₁ z₂`. -/
theorem isRegularPointOfRealPoly_lineThroughPoly {z₁ z₂ z : ℂ} (h12 : z₁ ≠ z₂)
    (hz : z ∈ realPolyZeroLocus (lineThroughPoly z₁ z₂)) :
    IsRegularPointOfRealPoly (lineThroughPoly z₁ z₂) z := by
  refine ⟨hz, ?_⟩
  have hdx : MvPolynomial.pderiv 0 (lineThroughPoly z₁ z₂) = MvPolynomial.C (z₂ - z₁).im := by
    simp [lineThroughPoly_def, map_sub, Derivation.leibniz, MvPolynomial.pderiv_X]
  have hdy : MvPolynomial.pderiv 1 (lineThroughPoly z₁ z₂) = -MvPolynomial.C (z₂ - z₁).re := by
    simp [lineThroughPoly_def, map_sub, Derivation.leibniz, MvPolynomial.pderiv_X]
  rw [hdx, hdy, MvPolynomial.eval_C, map_neg, MvPolynomial.eval_C, neg_ne_zero]
  by_contra hboth
  push Not at hboth
  apply h12.symm
  exact sub_eq_zero.mp (Complex.ext hboth.2 hboth.1)

private lemma ofReal_re_eq_add_conj (u : ℂ) : (u.re : ℂ) = (u + conj u) / 2 := by
  rw [add_conj]; push_cast; ring

private lemma ofReal_im_eq_sub_conj (u : ℂ) : (u.im : ℂ) = (u - conj u) / (2 * I) := by
  rw [sub_conj]
  have h2i : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  push_cast; field_simp [h2i]

/-- Evaluating `complexifyRealPoly (lineThroughPoly z₁ z₂)` at `(z, w)` yields
`(1 / (2 * i)) * ((z₂ - z₁) * (w - conj z₁) - conj (z₂ - z₁) * (z - z₁))`. -/
theorem eval_complexifyRealPoly_lineThroughPoly (z₁ z₂ z w : ℂ) :
    MvPolynomial.eval ![z, w] (complexifyRealPoly (lineThroughPoly z₁ z₂)) =
      (1 / (2 * I) : ℂ) *
        ((z₂ - z₁) * (w - conj z₁) - conj (z₂ - z₁) * (z - z₁)) := by
  rw [lineThroughPoly_def]
  simp only [complexifyRealPoly_sub, complexifyRealPoly_mul, complexifyRealPoly_C,
    complexifyRealPoly_X_zero, complexifyRealPoly_X_one, map_sub, map_mul, map_add,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  set δ : ℂ := z₂ - z₁
  have hcδ_eq : conj z₂ - conj z₁ = conj δ := (map_sub (starRingEnd ℂ) z₂ z₁).symm
  change ((δ.im : ℂ)) * (1 / 2 * (z + w) - (z₁.re : ℂ)) -
      ((δ.re : ℂ)) * (1 / (2 * I) * (z - w) - (z₁.im : ℂ)) =
    1 / (2 * I) * (δ * (w - conj z₁) - (conj z₂ - conj z₁) * (z - z₁))
  rw [hcδ_eq, ofReal_re_eq_add_conj δ, ofReal_im_eq_sub_conj δ,
    ofReal_re_eq_add_conj z₁, ofReal_im_eq_sub_conj z₁]
  have h2i : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  field_simp [h2i]
  ring

/-- For `z₁ ≠ z₂`, `lineThroughSchwarz z₁ z₂` satisfies the complexified line equation everywhere
on `ℂ`. -/
theorem eval_lineThroughPoly_schwarz {z₁ z₂ : ℂ} (h12 : z₁ ≠ z₂) (z : ℂ) :
    MvPolynomial.eval ![z, lineThroughSchwarz z₁ z₂ z]
      (complexifyRealPoly (lineThroughPoly z₁ z₂)) = 0 := by
  have hδ : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  rw [eval_complexifyRealPoly_lineThroughPoly, lineThroughSchwarz_def]
  field_simp [hδ]
  ring

/-- For `z₁ ≠ z₂`, `lineThroughSchwarz z₁ z₂ z = conj z` holds if and only if `z` lies on the line
`realPolyZeroLocus (lineThroughPoly z₁ z₂)`. -/
theorem lineThroughSchwarz_eq_conj_iff {z₁ z₂ : ℂ} (h12 : z₁ ≠ z₂) (z : ℂ) :
    lineThroughSchwarz z₁ z₂ z = conj z ↔ z ∈ realPolyZeroLocus (lineThroughPoly z₁ z₂) := by
  have hδ : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h2i : (1 / (2 * I) : ℂ) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
  rw [mem_realPolyZeroLocus, ← ofReal_eq_zero, ← eval_complexifyRealPoly,
    eval_complexifyRealPoly_lineThroughPoly, mul_eq_zero, or_iff_right h2i, sub_eq_zero,
    lineThroughSchwarz_def]
  constructor
  · intro h
    rw [← h]
    field_simp [hδ]
    ring
  · intro h
    have hdiv : conj z - conj z₁ = (conj (z₂ - z₁) / (z₂ - z₁)) * (z - z₁) := by
      rw [div_mul_eq_mul_div, eq_div_iff hδ, ← h]
      ring
    linear_combination -hdiv

/-- For `z₁ ≠ z₂`, the reflection `z ↦ conj (lineThroughSchwarz z₁ z₂ z)` is an involution on
`ℂ`. -/
theorem lineThroughSchwarz_involutive {z₁ z₂ : ℂ} (h12 : z₁ ≠ z₂) (z : ℂ) :
    conj (lineThroughSchwarz z₁ z₂ (conj (lineThroughSchwarz z₁ z₂ z))) = z := by
  let δ : ℂ := z₂ - z₁
  have hδ : δ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hcδ : conj δ ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hδ
  rw [lineThroughSchwarz_def, lineThroughSchwarz_def]
  change conj (conj z₁ + (conj δ / δ) * (conj (conj z₁ + (conj δ / δ) * (z - z₁)) - z₁)) = z
  simp only [map_add, map_mul, map_div₀, map_sub, conj_conj]
  field_simp [hδ, hcδ]
  ring

end CanonicalCurves

end Complex
