module

public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Third-Order Carathéodory–Schur Coefficient Parameterization

This module proves the third-order Carathéodory–Schur / Libera–Złotkiewicz–Grenander–Szegő
coefficient parameterization for the normalized Carathéodory class $\mathcal{P}$ on
`Metric.ball (0 : ℂ) 1`, together with the second-order Schur representation on the Schwarz class
$\Omega$, Pommerenke's sharp quadratic-centered second-coefficient bound, the third Taylor
coefficients of `Complex.caratheodoryExtremalOne` and `Complex.caratheodoryExtremalTwo`, and the
explicit rational obstruction refuting the unconjugated Libera–Złotkiewicz formula when
`(deriv p 0).im ≠ 0`.

## Main declarations

- `Complex.IsSchwarzMap.exists_deriv_and_second_repr`: second-order Schur coefficient
  representation `deriv ω 0 = t₁`, `iteratedDeriv 2 ω 0 / 2 = (1 - ‖t₁‖²) t₂` (`‖t₁‖, ‖t₂‖ ≤ 1`)
  for Schwarz maps `ω`.
- `Complex.IsNormalizedCaratheodory.norm_coeff_two_sub_half_sq_le`,
  `Complex.norm_coeff_two_sub_half_sq_cayleyCaratheodoryKernel`,
  `Complex.norm_coeff_two_sub_half_sq_caratheodoryExtremalTwo_of_norm_eq_one`,
  `Complex.norm_coeff_two_sub_half_sq_caratheodoryExtremalTwo_zero_one`: Pommerenke's sharp
  second-coefficient inequality `‖p''(0)/2 - p'(0)²/2‖ ≤ 2 - ‖p'(0)‖²/2` and boundary/interior
  attainment witnesses.
- `Complex.iteratedDeriv_three_caratheodoryExtremalTwo_zero_div_six`,
  `Complex.iteratedDeriv_three_caratheodoryExtremalOne_zero_div_six`: closed-form third Taylor
  coefficients at `0` of the rational Carathéodory extremal families `p_2(t₁, t₂; z)` and
  `p_1(t₁; z)`.
- `Complex.IsNormalizedCaratheodory.exists_coeff_one_two_three_repr`: third-order
  Carathéodory–Schur coefficient parameterization of `(p'(0), p''(0)/2, p'''(0)/6)` by
  `(t₁, t₂, t₃)` in the closed unit disc.
- `Complex.IsNormalizedCaratheodory.exists_liberaZlotkiewicz_repr`,
  `Complex.IsNormalizedCaratheodory.exists_liberaZlotkiewicz_repr_of_im_zero`,
  `Complex.not_forall_isNormalizedCaratheodory_unconjugated_liberaZlotkiewicz`: general conjugated
  Libera–Złotkiewicz normalization, its unconjugated specialization when `(deriv p 0).im = 0`, and
  refutation of the unconjugated formula without the real-derivative hypothesis.

## References

* Nanjundan Magesh, Şahsene Altınkaya, Sibel Yalçın, *Construction of Toeplitz Matrices whose
  elements are the coefficients of univalent functions associated with $q$-derivative operator*,
  arXiv:1708.03600 (2017) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Second-order Schur representation on $\Omega$ -/

section SchwarzSecondRepr

private lemma hasDerivAt_iteratedDeriv_two_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z := by
  have hfn : iteratedDeriv 2 f = deriv (deriv f) := by
    ext w
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfn, iteratedDeriv_succ, hfn]
  exact (((hf.deriv hU).deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma isSchwarzMap_dslope_one_two_three {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (ball 0 1) ∧
      dslope ω 0 0 = deriv ω 0 ∧
      (∀ z : ℂ, ω z = z * dslope ω 0 z) ∧
      iteratedDeriv 2 ω 0 / 2 = deriv (dslope ω 0) 0 ∧
      iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 (dslope ω 0) 0 / 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hderiv1_ev : deriv ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z + z * deriv ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hψz : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωz : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
      rw [show ω = fun w ↦ w * ψ w from funext hω_eq]
      exact (hasDerivAt_id' z).fun_mul hψz
    simpa [one_mul] using hωz.deriv
  have hderiv2_ev : iteratedDeriv 2 ω =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * deriv ψ z + z * iteratedDeriv 2 ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hderiv1_ev.eventuallyEq_nhds] with z hz heq
    have hψ1 : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hψ2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ z) z :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hψ_diff hz
    have hR := hψ1.fun_add ((hasDerivAt_id' z).fun_mul hψ2)
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hR.deriv]
    ring
  have h2_eq : iteratedDeriv 2 ω 0 / 2 = deriv ψ 0 := by
    have h0 := hderiv2_ev.self_of_nhds
    linear_combination h0 / 2
  have h3_eq : iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 ψ 0 / 2 := by
    have hψ2_0 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hψ_diff h0_mem
    have hψ3_0 : HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ 0) 0 :=
      hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hψ_diff h0_mem
    have hR0 := (hψ2_0.const_mul 2).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hψ3_0)
    rw [iteratedDeriv_succ, hderiv2_ev.deriv_eq, hR0.deriv]
    ring
  exact ⟨hψ_diff, hψ0, hω_eq, h2_eq, h3_eq⟩

private lemma isSchwarzMap_dslope_eqOn_const_of_norm_eq_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hnorm : ‖deriv ω 0‖ = 1) :
    EqOn (dslope ω 0) (Function.const ℂ (deriv ω 0)) (ball 0 1) := by
  obtain ⟨hψ_diff, hψ0, _, _, _⟩ := isSchwarzMap_dslope_one_two_three hω
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, hψ0, hnorm]
    exact hω.norm_dslope_le_one hz
  simpa only [hψ0] using eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax

private lemma isSchwarzMap_moebius_dslope_one_two {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (ht₁ : ‖deriv ω 0‖ < 1) :
    let t₁ := deriv ω 0
    let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z)
    IsSchwarzMap g ∧
      iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 ∧
      iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * (deriv g 0) ^ 2 := by
  intro t₁ g
  obtain ⟨hψ_diff, hψ0, _, hω2, hω3⟩ := isSchwarzMap_dslope_one_two_three hω
  let ψ : ℂ → ℂ := dslope ω 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz hismax
    have h0 : ‖ψ 0‖ = 1 := by rw [hconst h0_mem]; exact hmax
    have h0' : ‖deriv ω 0‖ = 1 := by rwa [show ψ 0 = deriv ω 0 from hψ0] at h0
    linarith
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_maps, by
        dsimp only [g, t₁]
        rw [dslope_same]
        simp⟩
  let c : ℂ := starRingEnd ℂ t₁
  have hbilin : (fun z ↦ ψ z * (1 + c * g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ t₁ + g z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hψz_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    have hcψ_lt : ‖c * ψ z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      dsimp only [t₁]
      nlinarith [norm_nonneg (deriv ω 0), norm_nonneg (ψ z)]
    have hden_ne : 1 - c * ψ z ≠ 0 := by
      intro h0
      have heq : c * ψ z = 1 := by linear_combination -h0
      have hn : ‖c * ψ z‖ = 1 := by simpa using congrArg norm heq
      linarith
    have hmul : g z * (1 - c * ψ z) = ψ z - t₁ := div_mul_cancel₀ (ψ z - t₁) hden_ne
    linear_combination -hmul
  have hderiv1_ev :
      (fun z ↦ deriv ψ z * (1 + c * g z) + c * ψ z * deriv g z) =ᶠ[𝓝 (0 : ℂ)] deriv g := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hbilin.eventuallyEq_nhds] with z hz heq
    have hψd : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgd : HasDerivAt g (deriv g z) z :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL := hψd.fun_mul ((hgd.const_mul c).const_add 1)
    have hR := hgd.const_add t₁
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have h1t₁_eq : 1 - c * t₁ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hdψ0 : deriv ψ 0 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 := by
    have h0 := hderiv1_ev.self_of_nhds
    simp only [hg.map_zero, mul_zero, add_zero, mul_one, show ψ 0 = t₁ from hψ0] at h0
    rw [← h1t₁_eq]
    linear_combination h0
  have hd2ψ0 : iteratedDeriv 2 ψ 0 / 2 =
      ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * c * (deriv g 0) ^ 2 := by
    have hψ1 : HasDerivAt ψ (deriv ψ 0) 0 :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hψ2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hψ_diff h0_mem
    have hg1 : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hg.differentiableOn h0_mem
    have hL := (hψ2.fun_mul ((hg1.const_mul c).const_add 1)).fun_add
      ((hψ1.const_mul c).fun_mul hg2)
    have hEq := hL.deriv.symm.trans (hderiv1_ev.deriv_eq.trans hg2.deriv)
    simp only [hg.map_zero, mul_zero, add_zero, mul_one, show ψ 0 = t₁ from hψ0] at hEq
    rw [hdψ0] at hEq
    rw [← h1t₁_eq] at hEq ⊢
    linear_combination hEq / 2
  exact ⟨hg, hω2.trans hdψ0, hω3.trans hd2ψ0⟩

/-- **Second-order Schur representation on $\Omega$.** For every Schwarz map `ω`, there exist
`t₁, t₂ : ℂ` with `‖t₁‖ ≤ 1` and `‖t₂‖ ≤ 1` such that `deriv ω 0 = t₁` and
`iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂`. -/
theorem IsSchwarzMap.exists_deriv_and_second_repr {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ t₁ t₂ : ℂ, ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ deriv ω 0 = t₁ ∧
      iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
  let t₁ : ℂ := deriv ω 0
  have ht₁_le : ‖t₁‖ ≤ 1 := by
    simpa [t₁, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases ht₁_le.eq_or_lt with ht₁_eq | ht₁_lt
  · refine ⟨t₁, 0, ht₁_le, by norm_num, rfl, ?_⟩
    obtain ⟨_, _, _, hω2, _⟩ := isSchwarzMap_dslope_one_two_three hω
    have hconst := isSchwarzMap_dslope_eqOn_const_of_norm_eq_one hω ht₁_eq
    have hd0 : deriv (dslope ω 0) 0 = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
      exact deriv_const 0 (deriv ω 0)
    rw [hω2, hd0, mul_zero]
  · obtain ⟨hg, hω2, _⟩ := isSchwarzMap_moebius_dslope_one_two hω ht₁_lt
    let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z)
    refine ⟨t₁, deriv g 0, ht₁_le, ?_, rfl, hω2⟩
    simpa [dslope_same] using hg.norm_dslope_le_one (mem_ball_self one_pos)

end SchwarzSecondRepr

/-! ### Pommerenke's sharp second-coefficient inequality and third extremal coefficients -/

section PommerenkeAndExtremalThree

/-- **Pommerenke's sharp second-coefficient inequality on $\mathcal{P}$.** Every normalized
Carathéodory function `p` satisfies
`‖iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2 / 2‖ ≤ 2 - ‖deriv p 0‖ ^ 2 / 2`. -/
theorem IsNormalizedCaratheodory.norm_coeff_two_sub_half_sq_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ‖iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2 / 2‖ ≤ 2 - ‖deriv p 0‖ ^ 2 / 2 := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hp₁, hp₂⟩ := hp.exists_coeff_one_two_repr
  have h1t₁_nonneg : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
  have hsub : iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2 / 2 =
      2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [hp₁, hp₂]
    ring
  have hnorm_p₁ : ‖deriv p 0‖ ^ 2 / 2 = 2 * ‖t₁‖ ^ 2 := by
    rw [hp₁, norm_mul, Complex.norm_ofNat]
    ring
  rw [hsub, hnorm_p₁, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg h1t₁_nonneg]
  nlinarith [norm_nonneg t₂]

/-- Boundary sharpness of `Complex.IsNormalizedCaratheodory.norm_coeff_two_sub_half_sq_le`: the
Cayley–Carathéodory kernel `cayleyCaratheodoryKernel` attains equality (with both sides equal to
`0` at `‖deriv cayleyCaratheodoryKernel 0‖ = 2`). -/
theorem norm_coeff_two_sub_half_sq_cayleyCaratheodoryKernel :
    ‖iteratedDeriv 2 cayleyCaratheodoryKernel 0 / 2 -
      (deriv cayleyCaratheodoryKernel 0) ^ 2 / 2‖ =
      2 - ‖deriv cayleyCaratheodoryKernel 0‖ ^ 2 / 2 := by
  have hc1 : deriv cayleyCaratheodoryKernel 0 = 2 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hc2 : iteratedDeriv 2 cayleyCaratheodoryKernel 0 / 2 = 2 := by
    simpa [Nat.factorial] using
      iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  rw [hc1, hc2]
  norm_num

/-- Extremal equality in Pommerenke's second-coefficient bound: for every `t₁, t₂ : ℂ` with
`‖t₁‖ ≤ 1` and `‖t₂‖ = 1`, `caratheodoryExtremalTwo t₁ t₂` satisfies
`‖p''(0)/2 - p'(0)²/2‖ = 2 - ‖p'(0)‖²/2`. -/
theorem norm_coeff_two_sub_half_sq_caratheodoryExtremalTwo_of_norm_eq_one {t₁ t₂ : ℂ}
    (ht₁ : ‖t₁‖ ≤ 1) (ht₂ : ‖t₂‖ = 1) :
    ‖iteratedDeriv 2 (caratheodoryExtremalTwo t₁ t₂) 0 / 2 -
      (deriv (caratheodoryExtremalTwo t₁ t₂) 0) ^ 2 / 2‖ =
      2 - ‖deriv (caratheodoryExtremalTwo t₁ t₂) 0‖ ^ 2 / 2 := by
  have h1t₁_nonneg : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
  rw [deriv_caratheodoryExtremalTwo_zero, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
  have hsub : 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ - (2 * t₁) ^ 2 / 2 =
      2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by ring
  rw [hsub, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg h1t₁_nonneg, ht₂]
  ring

/-- Interior sharpness of `Complex.IsNormalizedCaratheodory.norm_coeff_two_sub_half_sq_le`:
`caratheodoryExtremalTwo 0 1` belongs to `IsNormalizedCaratheodory` and attains equality (with both
sides equal to `2` at `deriv (caratheodoryExtremalTwo 0 1) 0 = 0`). -/
theorem norm_coeff_two_sub_half_sq_caratheodoryExtremalTwo_zero_one :
    ‖iteratedDeriv 2 (caratheodoryExtremalTwo 0 1) 0 / 2 -
      (deriv (caratheodoryExtremalTwo 0 1) 0) ^ 2 / 2‖ =
      2 - ‖deriv (caratheodoryExtremalTwo 0 1) 0‖ ^ 2 / 2 :=
  norm_coeff_two_sub_half_sq_caratheodoryExtremalTwo_of_norm_eq_one (by simp) (by simp)

/-- Third Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo t₁ t₂`: for all
`t₁, t₂ : ℂ`,
`iteratedDeriv 3 (caratheodoryExtremalTwo t₁ t₂) 0 / 6 =
  2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
    2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2`. -/
theorem iteratedDeriv_three_caratheodoryExtremalTwo_zero_div_six (t₁ t₂ : ℂ) :
    iteratedDeriv 3 (caratheodoryExtremalTwo t₁ t₂) 0 / 6 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 := by
  let a : ℂ := starRingEnd ℂ t₁ * t₂ + t₁
  let b : ℂ := starRingEnd ℂ t₁ * t₂ - t₁
  let N : ℂ → ℂ := fun z ↦ 1 + a * z + t₂ * z ^ 2
  let D : ℂ → ℂ := fun z ↦ 1 + b * z - t₂ * z ^ 2
  let f : ℂ → ℂ := caratheodoryExtremalTwo t₁ t₂
  have hN_d : ∀ z : ℂ, HasDerivAt N (a + 2 * t₂ * z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + a * w) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ t₂ * w ^ 2) (2 * t₂ * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 z).const_mul t₂
    exact h1.add h2
  have hD_d : ∀ z : ℂ, HasDerivAt D (b - 2 * t₂ * z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + b * w) b z := by
      simpa using ((hasDerivAt_id z).const_mul b).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ t₂ * w ^ 2) (2 * t₂ * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 z).const_mul t₂
    exact h1.sub h2
  let U : Set ℂ := {z : ℂ | D z ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hD_d z).continuousAt)
  have h0U : (0 : ℂ) ∈ U := by simp [U, D]
  have hf_eq : f = fun z ↦ N z / D z := by
    ext z
    simp [f, N, D, a, b, caratheodoryExtremalTwo_apply]
  have hf_diff : DifferentiableOn ℂ f U := by
    rw [hf_eq]
    exact DifferentiableOn.div (fun z _ ↦ (hN_d z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ (hD_d z).differentiableAt.differentiableWithinAt) fun _ hz ↦ hz
  have hprod_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [hf_eq]
    exact div_mul_cancel₀ (N z) hz
  have hderiv1_ev : (fun z ↦ deriv f z * D z + f z * (b - 2 * t₂ * z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ a + 2 * t₂ * z := by
    filter_upwards [hU_open.mem_nhds h0U, hprod_ev.eventuallyEq_nhds] with z hz heq
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hL := hfd.fun_mul (hD_d z)
    exact hL.deriv.symm.trans (heq.deriv_eq.trans (hN_d z).deriv)
  have hderiv2_ev :
      (fun z ↦ iteratedDeriv 2 f z * D z + 2 * deriv f z * (b - 2 * t₂ * z) - 2 * t₂ * f z)
        =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 2 * t₂ := by
    filter_upwards [hU_open.mem_nhds h0U, hderiv1_ev.eventuallyEq_nhds] with z hz heq
    have hf1 : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f z) z :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn hU_open hf_diff hz
    have hD' : HasDerivAt (fun w : ℂ ↦ b - 2 * t₂ * w) (-(2 * t₂)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * t₂)).const_sub b
    have hR : HasDerivAt (fun w : ℂ ↦ a + 2 * t₂ * w) (2 * t₂) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * t₂)).const_add a
    have hL := (hf2.fun_mul (hD_d z)).fun_add (hf1.fun_mul hD')
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have hf1_0 : HasDerivAt f (deriv f 0) 0 :=
    (hf_diff.differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
  have hf2_0 : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 :=
    hasDerivAt_iteratedDeriv_two_of_differentiableOn hU_open hf_diff h0U
  have hf3_0 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f 0) 0 :=
    hasDerivAt_iteratedDeriv_three_of_differentiableOn hU_open hf_diff h0U
  have hD'0 : HasDerivAt (fun w : ℂ ↦ b - 2 * t₂ * w) (-(2 * t₂)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * t₂)).const_sub b
  have hL0 := ((hf3_0.fun_mul (hD_d 0)).fun_add
    ((hf2_0.const_mul 2).fun_mul hD'0)).fun_sub (hf1_0.const_mul (2 * t₂))
  have hR0 : HasDerivAt (fun _ : ℂ ↦ 2 * t₂) 0 0 := hasDerivAt_const 0 (2 * t₂)
  have hEq := hL0.deriv.symm.trans (hderiv2_ev.deriv_eq.trans hR0.deriv)
  have hD0 : D 0 = 1 := by simp [D]
  have hc1 : deriv f 0 = 2 * t₁ := deriv_caratheodoryExtremalTwo_zero t₁ t₂
  have hc2 : iteratedDeriv 2 f 0 =
      2 * (2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) := by
    have h := iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two t₁ t₂
    linear_combination 2 * h
  simp only [hD0, mul_one, mul_zero, sub_zero, hc1, hc2] at hEq
  have hconj : t₁ * starRingEnd ℂ t₁ = ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hcast : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← hconj] at hEq ⊢
  dsimp only [b] at hEq
  linear_combination hEq / 6

/-- Third Taylor coefficient at `0` of `Complex.caratheodoryExtremalOne t₁` equals `2 * t₁ ^ 3`
for all `t₁ : ℂ`. -/
theorem iteratedDeriv_three_caratheodoryExtremalOne_zero_div_six (t₁ : ℂ) :
    iteratedDeriv 3 (caratheodoryExtremalOne t₁) 0 / 6 = 2 * t₁ ^ 3 := by
  have hfun : caratheodoryExtremalOne t₁ = caratheodoryExtremalTwo t₁ 0 := by
    ext z
    simp [caratheodoryExtremalOne_apply, caratheodoryExtremalTwo_apply, sub_eq_add_neg]
  rw [hfun, iteratedDeriv_three_caratheodoryExtremalTwo_zero_div_six]
  ring

end PommerenkeAndExtremalThree

/-! ### Third-order Carathéodory–Schur and Libera–Złotkiewicz parameterizations -/

section ThirdOrderParameterization

private lemma cayleySchwarzMap_deriv_one_two_three {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    let ω := cayleySchwarzMap p
    IsSchwarzMap ω ∧
      deriv p 0 = 2 * deriv ω 0 ∧
      iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (deriv ω 0) ^ 3) := by
  intro ω
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [hp_eq z hz, div_mul_cancel₀ _ h1ω]
  have hderiv1 : (fun z ↦ deriv p z * (1 - ω z) - p z * deriv ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hrel.eventuallyEq_nhds] with z hz heq
    have hpd : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωd : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL := hpd.fun_mul (hωd.const_sub 1)
    have hR := hωd.const_add 1
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have hderiv2 :
      (fun z ↦ iteratedDeriv 2 p z * (1 - ω z) - 2 * deriv p z * deriv ω z -
        p z * iteratedDeriv 2 ω z) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 ω := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hderiv1.eventuallyEq_nhds] with z hz heq
    have hp1 : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p z) z :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hp_diff hz
    have hω1 : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hω2 : HasDerivAt (deriv ω) (iteratedDeriv 2 ω z) z :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hω.differentiableOn hz
    have hL := (hp2.fun_mul (hω1.const_sub 1)).fun_sub (hp1.fun_mul hω2)
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hω2.deriv)
    linear_combination hEq
  have hc1 : deriv p 0 = 2 * deriv ω 0 := by
    have h0 := hderiv1.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at h0
    linear_combination h0
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) := by
    have h0 := hderiv2.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul, hc1] at h0
    linear_combination h0 / 2
  have hc3 : iteratedDeriv 3 p 0 / 6 =
      2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (deriv ω 0) ^ 3) := by
    have hp1 : HasDerivAt p (deriv p 0) 0 :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hp_diff h0_mem
    have hp3 : HasDerivAt (iteratedDeriv 2 p) (iteratedDeriv 3 p 0) 0 :=
      hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hp_diff h0_mem
    have hω1 : HasDerivAt ω (deriv ω 0) 0 :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hω2 : HasDerivAt (deriv ω) (iteratedDeriv 2 ω 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hω.differentiableOn h0_mem
    have hω3 : HasDerivAt (iteratedDeriv 2 ω) (iteratedDeriv 3 ω 0) 0 :=
      hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hω.differentiableOn h0_mem
    have hL0 := ((hp3.fun_mul (hω1.const_sub 1)).fun_sub
      ((hp2.const_mul 2).fun_mul hω2)).fun_sub (hp1.fun_mul hω3)
    have hEq := hL0.deriv.symm.trans (hderiv2.deriv_eq.trans hω3.deriv)
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at hEq
    linear_combination hEq / 6 + (deriv ω 0) * hc2 + (iteratedDeriv 2 ω 0 / 2) * hc1
  exact ⟨hω, hc1, hc2, hc3⟩

/-- **Third-order Carathéodory–Schur coefficient parameterization.** For every normalized
Carathéodory function `p`, there exist `t₁, t₂, t₃ : ℂ` in the closed unit disc (`‖t₁‖ ≤ 1`,
`‖t₂‖ ≤ 1`, `‖t₃‖ ≤ 1`) parameterizing the first three Taylor coefficients `deriv p 0`,
`iteratedDeriv 2 p 0 / 2`, and `iteratedDeriv 3 p 0 / 6` at `0`. -/
theorem IsNormalizedCaratheodory.exists_coeff_one_two_three_repr {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ t₁ t₂ t₃ : ℂ, ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧
      deriv p 0 = 2 * t₁ ∧
      iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
  obtain ⟨hω, hc1, hc2, hc3⟩ := cayleySchwarzMap_deriv_one_two_three hp
  let ω : ℂ → ℂ := cayleySchwarzMap p
  let t₁ : ℂ := deriv ω 0
  have ht₁_le : ‖t₁‖ ≤ 1 := by
    simpa [t₁, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases ht₁_le.eq_or_lt with ht₁_eq | ht₁_lt
  · refine ⟨t₁, 0, 0, ht₁_le, by norm_num, by norm_num, hc1, ?_, ?_⟩
    · obtain ⟨_, _, _, hω2, _⟩ := isSchwarzMap_dslope_one_two_three hω
      have hconst := isSchwarzMap_dslope_eqOn_const_of_norm_eq_one hω ht₁_eq
      have hd1 : deriv (dslope ω 0) 0 = 0 := by
        rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
        exact deriv_const 0 (deriv ω 0)
      rw [hc2, hω2, hd1]
      ring
    · obtain ⟨_, _, _, hω2, hω3⟩ := isSchwarzMap_dslope_one_two_three hω
      have hconst := isSchwarzMap_dslope_eqOn_const_of_norm_eq_one hω ht₁_eq
      have hev := hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hd1 : deriv (dslope ω 0) 0 = 0 := by
        rw [hev.deriv_eq]
        exact deriv_const 0 (deriv ω 0)
      have hd2 : iteratedDeriv 2 (dslope ω 0) 0 = 0 := by
        rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one,
          show deriv (Function.const ℂ (deriv ω 0)) = fun _ ↦ 0 from funext fun z ↦ deriv_const z _,
          deriv_const]
      rw [hc3, hω2, hω3, hd1, hd2]
      ring
  · obtain ⟨hg, hω2, hω3⟩ := isSchwarzMap_moebius_dslope_one_two hω ht₁_lt
    obtain ⟨t₂, t₃, ht₂, ht₃, hg1, hg2⟩ := hg.exists_deriv_and_second_repr
    refine ⟨t₁, t₂, t₃, ht₁_le, ht₂, ht₃, hc1, ?_, ?_⟩
    · rw [hc2, hω2, hg1]
      dsimp only [t₁, ω]
      ring
    · rw [hc3, hω2, hω3, hg1, hg2]
      dsimp only [t₁, ω]
      ring

/-- **Conjugated Libera–Złotkiewicz representation on $\mathcal{P}$.** For every normalized
Carathéodory function `p`, there exist `x, z : ℂ` with `‖x‖ ≤ 1` and `‖z‖ ≤ 1` expressing
`2 * (iteratedDeriv 2 p 0 / 2)` and `4 * (iteratedDeriv 3 p 0 / 6)` in terms of `deriv p 0`,
`starRingEnd ℂ (deriv p 0)`, and `4 - ‖deriv p 0‖ ^ 2`. -/
theorem IsNormalizedCaratheodory.exists_liberaZlotkiewicz_repr {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      2 * (iteratedDeriv 2 p 0 / 2) =
        (deriv p 0) ^ 2 + ((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) * x ∧
      4 * (iteratedDeriv 3 p 0 / 6) =
        (deriv p 0) ^ 3 + 2 * ((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) * deriv p 0 * x -
          starRingEnd ℂ (deriv p 0) * ((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) * x ^ 2 +
          2 * ((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  obtain ⟨t₁, t₂, t₃, _, ht₂, ht₃, hp₁, hp₂, hp₃⟩ := hp.exists_coeff_one_two_three_repr
  have h4 : ((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) = 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [hp₁, norm_mul, Complex.norm_ofNat]
    push_cast
    ring
  have hconj : starRingEnd ℂ (deriv p 0) = 2 * starRingEnd ℂ t₁ := by
    rw [hp₁, map_mul, map_ofNat]
  refine ⟨t₂, t₃, ht₂, ht₃, ?_, ?_⟩
  · rw [h4, hp₁, hp₂]
    ring
  · rw [h4, hconj, hp₁, hp₃]
    ring

/-- **Real-derivative Libera–Złotkiewicz representation on $\mathcal{P}$.** When
`(deriv p 0).im = 0`, every normalized Carathéodory function `p` admits `x, z : ℂ` with `‖x‖ ≤ 1`
and `‖z‖ ≤ 1` satisfying the unconjugated polynomial Libera–Złotkiewicz formulas. -/
theorem IsNormalizedCaratheodory.exists_liberaZlotkiewicz_repr_of_im_zero {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (him : (deriv p 0).im = 0) :
    ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      2 * (iteratedDeriv 2 p 0 / 2) = (deriv p 0) ^ 2 + (4 - (deriv p 0) ^ 2) * x ∧
      4 * (iteratedDeriv 3 p 0 / 6) =
        (deriv p 0) ^ 3 + 2 * (4 - (deriv p 0) ^ 2) * deriv p 0 * x -
          deriv p 0 * (4 - (deriv p 0) ^ 2) * x ^ 2 +
          2 * (4 - (deriv p 0) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  obtain ⟨x, z, hx, hz, h2, h3⟩ := hp.exists_liberaZlotkiewicz_repr
  have hre : deriv p 0 = ((deriv p 0).re : ℂ) := by
    have h := (re_add_im (deriv p 0)).symm
    simpa [him] using h
  have hconj : starRingEnd ℂ (deriv p 0) = deriv p 0 := by
    conv_lhs => rw [hre, conj_ofReal]
    exact hre.symm
  have hnorm_sq : ((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) = 4 - (deriv p 0) ^ 2 := by
    have hns : ‖deriv p 0‖ ^ 2 = (deriv p 0).re ^ 2 := by
      conv_lhs => rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hns, ofReal_sub, ofReal_ofNat, ofReal_pow, ← hre]
  rw [hnorm_sq] at h2
  rw [hconj, hnorm_sq] at h3
  exact ⟨x, z, hx, hz, h2, h3⟩

/-- **Refutation of the unconjugated Libera–Złotkiewicz formula without `(deriv p 0).im = 0`.**
There exists a normalized Carathéodory function — explicitly
`caratheodoryExtremalTwo (-1 / 2 + I / 4) (-1)` — for which no `x, z : ℂ` in the closed unit disc
satisfy the unconjugated Libera–Złotkiewicz system. -/
theorem not_forall_isNormalizedCaratheodory_unconjugated_liberaZlotkiewicz :
    ¬ ∀ p : ℂ → ℂ, IsNormalizedCaratheodory p →
      ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
        2 * (iteratedDeriv 2 p 0 / 2) = (deriv p 0) ^ 2 + (4 - (deriv p 0) ^ 2) * x ∧
        4 * (iteratedDeriv 3 p 0 / 6) =
          (deriv p 0) ^ 3 + 2 * (4 - (deriv p 0) ^ 2) * deriv p 0 * x -
            deriv p 0 * (4 - (deriv p 0) ^ 2) * x ^ 2 +
            2 * (4 - (deriv p 0) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  intro hall
  let t₁ : ℂ := -1 / 2 + I / 4
  let p : ℂ → ℂ := caratheodoryExtremalTwo t₁ (-1)
  have ht₁_sq : ‖t₁‖ ^ 2 = 5 / 16 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, div_ofNat_re, neg_re, one_re, I_re, zero_div, add_zero, add_im,
      div_ofNat_im, neg_im, one_im, neg_zero, I_im, one_div, zero_add, t₁]
    norm_num
  have ht₁_lt : ‖t₁‖ < 1 := by
    nlinarith [norm_nonneg t₁]
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_caratheodoryExtremalTwo ht₁_lt (by simp)
  obtain ⟨x, z, _, hz, heq1, heq2⟩ := hall p hp
  have h1t₁ : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 11 / 16 := by
    rw [ht₁_sq]
    norm_num
  have hc1 : deriv p 0 = -1 + I / 2 := by
    rw [show deriv p 0 = 2 * t₁ from deriv_caratheodoryExtremalTwo_zero t₁ (-1)]
    dsimp only [t₁]
    ring
  have hc2 : iteratedDeriv 2 p 0 / 2 = -1 - I / 2 := by
    rw [show iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (-1) from
      iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two t₁ (-1), h1t₁]
    rw [Complex.ext_iff]
    simp only [pow_two, mul_neg, mul_one, add_re, mul_re, re_ofNat, div_ofNat_re, neg_re, one_re,
      I_re, zero_div, add_zero, add_im, div_ofNat_im, neg_im, one_im, neg_zero, I_im, one_div,
      zero_add, im_ofNat, mul_im, zero_mul, sub_zero, mul_zero, sub_re, sub_im, zero_sub, t₁]
    norm_num
  have hc3 : iteratedDeriv 3 p 0 / 6 = 2 := by
    rw [show iteratedDeriv 3 p 0 / 6 =
        2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * (-1) -
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * (-1) ^ 2 from
      iteratedDeriv_three_caratheodoryExtremalTwo_zero_div_six t₁ (-1), h1t₁]
    rw [Complex.ext_iff]
    simp only [pow_three, mul_neg, mul_one, map_add, map_div₀, map_neg, map_one, map_ofNat, conj_I,
      pow_two, neg_neg, sub_re, add_re, mul_re, re_ofNat, div_ofNat_re, neg_re, one_re, I_re,
      zero_div, add_zero, add_im, div_ofNat_im, neg_im, one_im, neg_zero, I_im, one_div, zero_add,
      mul_im, im_ofNat, zero_mul, sub_zero, mul_zero, sub_im, t₁]
    norm_num
  let w : ℂ := 13 / 4 + I
  have hw_eq : 4 - (deriv p 0) ^ 2 = w := by
    rw [hc1, Complex.ext_iff]
    simp only [pow_two, sub_re, re_ofNat, mul_re, add_re, neg_re, one_re, div_ofNat_re, I_re,
      zero_div, add_zero, mul_neg, mul_one, neg_neg, add_im, neg_im, one_im, neg_zero,
      div_ofNat_im, I_im, one_div, zero_add, sub_im, im_ofNat, mul_im, neg_mul, one_mul, zero_sub,
      neg_add_rev, w]
    norm_num
  have hwx : w * x = -11 / 4 := by
    rw [hw_eq, hc2, hc1] at heq1
    have hsub : w * x = 2 * (-1 - I / 2) - (-1 + I / 2) ^ 2 := by linear_combination -heq1
    rw [hsub, Complex.ext_iff]
    simp only [pow_two, sub_re, mul_re, re_ofNat, neg_re, one_re, div_ofNat_re, I_re, zero_div,
      sub_zero, mul_neg, mul_one, im_ofNat, sub_im, neg_im, one_im, neg_zero, div_ofNat_im, I_im,
      one_div, zero_sub, zero_mul, add_re, add_zero, neg_neg, add_im, zero_add, mul_im, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀, neg_mul, one_mul]
    norm_num
  have hw_sq : ‖w‖ ^ 2 = 185 / 16 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, div_ofNat_re, re_ofNat, I_re, add_zero, add_im, div_ofNat_im, im_ofNat,
      zero_div, I_im, zero_add, mul_one, w]
    norm_num
  have hx_sq : 1 - ‖x‖ ^ 2 = 64 / 185 := by
    have hnorm := congrArg (fun u : ℂ ↦ ‖u‖ ^ 2) hwx
    rw [norm_mul, mul_pow, hw_sq] at hnorm
    have hrhs : ‖(-11 / 4 : ℂ)‖ ^ 2 = 121 / 16 := by norm_num
    rw [hrhs] at hnorm
    linarith
  have hx_cast : ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) = 64 / 185 := by
    rw [hx_sq]
    norm_num
  rw [hw_eq, hx_cast, hc3, hc1] at heq2
  have hz_eq : 2 * w ^ 2 * (64 / 185 : ℂ) * z = 11 * I := by
    have hstep : 2 * w ^ 2 * (64 / 185 : ℂ) * z =
        w * (4 * 2) - w * (-1 + I / 2) ^ 3 - 2 * w * (-1 + I / 2) * (w * x) +
          (-1 + I / 2) * (w * x) ^ 2 := by
      linear_combination -w * heq2
    rw [hstep, hwx, Complex.ext_iff]
    simp only [pow_three, pow_two, add_re, sub_re, mul_re, div_ofNat_re, re_ofNat, I_re, add_zero,
      im_ofNat, mul_zero, sub_zero, add_im, div_ofNat_im, zero_div, I_im, zero_add, mul_im,
      zero_mul, neg_re, one_re, mul_neg, mul_one, neg_neg, neg_im, one_im, neg_zero, one_div,
      neg_mul, one_mul, neg_sub, neg_add_rev, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_inv_cancel₀, sub_self, sub_im, w]
    norm_num
  have hnorm_z : 8 * ‖z‖ = 11 := by
    have hn := congrArg norm hz_eq
    have hlhs : ‖2 * w ^ 2 * (64 / 185 : ℂ) * z‖ = 8 * ‖z‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, hw_sq]
      norm_num
    have hrhs : ‖(11 : ℂ) * I‖ = 11 := by
      rw [norm_mul, norm_I]
      norm_num
    linarith
  linarith

end ThirdOrderParameterization

end Complex
