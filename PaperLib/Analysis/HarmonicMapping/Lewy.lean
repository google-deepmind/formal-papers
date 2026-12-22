module

public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Lewy's Theorem, Planar Harmonic Diffeomorphisms, and Real-Linear Postcomposition

This module proves Lewy's 1936 theorem under standard Lean axioms—every locally injective planar
harmonic mapping has nonvanishing complex Jacobian—and develops planar harmonic diffeomorphisms
between open subsets of `ℂ` together with planar real-linear operators
`T_{α, β}(w) = α w + β \bar w` and their postcomposition invariance laws.

## Main declarations

* `Complex.IsLocallyUnivalentAt`, `Complex.IsLocallyUnivalentOn`: local injectivity at a point and
  on a subset of `ℂ`, with open-ball characterizations, germ invariance, monotonicity, and
  positive/negative witnesses.
* `Complex.complexJacobian_ne_zero_of_harmonicAt_of_isLocallyUnivalentAt`,
  `Complex.isLocallyUnivalentAt_iff_complexJacobian_ne_zero`,
  `Complex.isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero`: Lewy's theorem and the exact
  characterization of local univalence of planar harmonic mappings by `complexJacobian f z ≠ 0`.
* `Complex.planarRealLinear`, `Complex.planarRealLinearEquiv`,
  `Complex.det_planarRealLinear`, `Complex.complexJacobian_planarRealLinear_comp`,
  `Complex.isSensePreservingOn_planarRealLinear_comp`: planar `ℝ`-linear endomorphisms and
  automorphisms `w ↦ α * w + β * conj w`, their real determinant and Wirtinger derivatives, explicit
  inverse formula, and postcomposition formulas for harmonicity, complex Jacobians, and
  sense-preservation.
* `Complex.IsHarmonicDiffeomorphOn`, `Complex.isHarmonicDiffeomorphOn_of_bijOn`,
  `Complex.IsHarmonicDiffeomorphOn.toDiffeomorph`,
  `Complex.isHarmonicDiffeomorphOn_planarRealLinear_comp`,
  `Complex.isHarmonicDiffeomorphOn_sub_const`: planar harmonic `C^∞` diffeomorphisms between open
  sets in `ℂ`, automatic upgrade of harmonic bijections to `C^∞` diffeomorphisms with nonvanishing
  complex Jacobian, bundled smooth manifold diffeomorphism extraction, and invariance under
  invertible real-linear postcomposition and translation.

## References

* Zhi-Gang Wang, Deguang Zhong, *A counterexample to an open problem of Dorff*, arXiv:2609.11556
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate ContDiff Manifold Topology

/-! ### Local univalence -/

section LocalUnivalence

/-- A planar mapping `f : ℂ → ℂ` is *locally univalent* (locally injective) at `z₀` if `f` is
injective on some neighborhood of `z₀`. -/
def IsLocallyUnivalentAt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ U ∈ 𝓝 z₀, Set.InjOn f U

/-- Definitional unfolding of `Complex.IsLocallyUnivalentAt`. -/
lemma isLocallyUnivalentAt_def (f : ℂ → ℂ) (z₀ : ℂ) :
    IsLocallyUnivalentAt f z₀ = (∃ U ∈ 𝓝 z₀, Set.InjOn f U) := rfl

@[simp, grind =]
lemma isLocallyUnivalentAt_iff {f : ℂ → ℂ} {z₀ : ℂ} :
    IsLocallyUnivalentAt f z₀ ↔ ∃ U ∈ 𝓝 z₀, Set.InjOn f U := Iff.rfl

/-- `f` is locally univalent at `z₀` if and only if `f` is injective on an open ball `B(z₀, r)` of
positive radius `r > 0`. -/
theorem isLocallyUnivalentAt_iff_exists_ball {f : ℂ → ℂ} {z₀ : ℂ} :
    IsLocallyUnivalentAt f z₀ ↔ ∃ r > 0, Set.InjOn f (ball z₀ r) := by
  constructor
  · rintro ⟨U, hU, hinj⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, hinj.mono hsub⟩
  · rintro ⟨r, hr, hinj⟩
    exact ⟨ball z₀ r, ball_mem_nhds z₀ hr, hinj⟩

/-- Germ transfer for `Complex.IsLocallyUnivalentAt`. -/
theorem _root_.Filter.EventuallyEq.isLocallyUnivalentAt {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ}
    (h : f₁ =ᶠ[𝓝 z₀] f₂) (hf₁ : IsLocallyUnivalentAt f₁ z₀) :
    IsLocallyUnivalentAt f₂ z₀ := by
  obtain ⟨U, hU, hinj⟩ := hf₁
  refine ⟨U ∩ {z | f₁ z = f₂ z}, Filter.inter_mem hU h, ?_⟩
  exact (hinj.mono inter_subset_left).congr fun _ hz ↦ hz.2

/-- Germ invariance of `Complex.IsLocallyUnivalentAt`. -/
theorem isLocallyUnivalentAt_congr {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ} (h : f₁ =ᶠ[𝓝 z₀] f₂) :
    IsLocallyUnivalentAt f₁ z₀ ↔ IsLocallyUnivalentAt f₂ z₀ :=
  ⟨h.isLocallyUnivalentAt, h.symm.isLocallyUnivalentAt⟩

/-- A planar mapping `f : ℂ → ℂ` is *locally univalent* on `Ω : Set ℂ` if it is locally univalent
at every point `z₀ ∈ Ω`. -/
def IsLocallyUnivalentOn (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ z₀ ∈ Ω, IsLocallyUnivalentAt f z₀

/-- Definitional unfolding of `Complex.IsLocallyUnivalentOn`. -/
lemma isLocallyUnivalentOn_def (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsLocallyUnivalentOn f Ω = ∀ z₀ ∈ Ω, IsLocallyUnivalentAt f z₀ := rfl

@[simp, grind =]
lemma isLocallyUnivalentOn_iff {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsLocallyUnivalentOn f Ω ↔ ∀ z₀ ∈ Ω, IsLocallyUnivalentAt f z₀ := Iff.rfl

/-- Monotonicity of `Complex.IsLocallyUnivalentOn` with respect to the domain. -/
theorem IsLocallyUnivalentOn.mono {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsLocallyUnivalentOn f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsLocallyUnivalentOn f Ω₁ :=
  fun z hz ↦ hf z (hsub hz)

/-- Global injectivity on an open set `Ω` implies local univalence on `Ω`. -/
theorem _root_.Set.InjOn.isLocallyUnivalentOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hinj : Set.InjOn f Ω) (hΩ : IsOpen Ω) :
    IsLocallyUnivalentOn f Ω :=
  fun _ hz ↦ ⟨Ω, hΩ.mem_nhds hz, hinj⟩

/-- Positive witness: the identity map is locally univalent at every point `z₀ : ℂ`. -/
theorem isLocallyUnivalentAt_id (z₀ : ℂ) : IsLocallyUnivalentAt id z₀ :=
  ⟨univ, univ_mem, Function.injective_id.injOn⟩

/-- Positive witness: the identity map is locally univalent on every set `Ω : Set ℂ`. -/
theorem isLocallyUnivalentOn_id (Ω : Set ℂ) : IsLocallyUnivalentOn id Ω :=
  fun z _ ↦ isLocallyUnivalentAt_id z

/-- Negative witness: the squaring map `z ↦ z ^ 2` is not locally univalent at `0`. -/
theorem not_isLocallyUnivalentAt_sq_zero : ¬ IsLocallyUnivalentAt (fun z : ℂ ↦ z ^ 2) 0 := by
  rw [isLocallyUnivalentAt_iff_exists_ball]
  rintro ⟨r, hr, hinj⟩
  let w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw : w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hnw : -w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hw
  have heq : w = -w := hinj hw hnw (by dsimp; ring)
  have hzero : w = 0 := by linear_combination heq / 2
  have hr0 : r / 2 = 0 := ofReal_eq_zero.mp hzero
  linarith

end LocalUnivalence

/-! ### Lewy's theorem -/

section LewyTheorem

private lemma exists_ne_zero_conj_mul_add_mul_eq_zero {a b : ℂ} (h : ‖a‖ = ‖b‖) :
    ∃ c : ℂ, c ≠ 0 ∧ conj c * a + c * b = 0 := by
  by_cases hb : b = 0
  · have ha : a = 0 := norm_eq_zero.mp (by simp [h, hb])
    exact ⟨1, one_ne_zero, by simp [ha, hb]⟩
  · let w : ℂ := -a / b
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_div, norm_neg, h]
      exact div_self (norm_ne_zero_iff.mpr hb)
    have hww : w * conj w = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hw_norm, one_pow, ofReal_one]
    have ha_eq : a = -(w * b) := by
      simp only [w]
      field_simp [hb]
    by_cases hw1 : w = -1
    · refine ⟨I, I_ne_zero, ?_⟩
      rw [ha_eq, hw1, conj_I]
      ring
    · refine ⟨1 + w, ?_, ?_⟩
      · intro h0
        exact hw1 (by linear_combination h0)
      · have hwc : w * conj (1 + w) = 1 + w := by
          rw [map_add, map_one, mul_add, mul_one, hww, add_comm]
        rw [ha_eq]
        calc
          conj (1 + w) * -(w * b) + (1 + w) * b
              = (-(w * conj (1 + w)) + (1 + w)) * b := by ring
          _ = 0 := by rw [hwc]; ring

private lemma false_of_three_paths_re_eq_zero {U : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f_tilde : ℂ → ℂ} (hinj : Set.InjOn f_tilde U) (hf0 : f_tilde z₀ = 0)
    {ε : ℝ} (hε : 0 < ε) {γ : Fin 3 → ℝ → ℂ}
    (hcont : ∀ k, ContinuousOn (fun t ↦ f_tilde (γ k t)) (Icc 0 ε))
    (hmem : ∀ k, ∀ t ∈ Icc 0 ε, γ k t ∈ U)
    (h0 : ∀ k, γ k 0 = z₀)
    (hne0 : ∀ k, ∀ t ∈ Ioc 0 ε, γ k t ≠ z₀)
    (hdisj : ∀ j k, j ≠ k → ∀ t₁ ∈ Ioc 0 ε, ∀ t₂ ∈ Ioc 0 ε, γ j t₁ ≠ γ k t₂)
    (hre : ∀ k, ∀ t ∈ Icc 0 ε, (f_tilde (γ k t)).re = 0) :
    False := by
  have him_ne : ∀ k, ∀ t ∈ Ioc 0 ε, (f_tilde (γ k t)).im ≠ 0 := by
    intro k t ht him
    have ht_icc : t ∈ Icc 0 ε := ⟨ht.1.le, ht.2⟩
    have hf_eq : f_tilde (γ k t) = f_tilde z₀ := by
      rw [hf0]
      exact Complex.ext (hre k t ht_icc) him
    exact hne0 k t ht (hinj (hmem k t ht_icc) hz₀ hf_eq)
  have hε_ioc : ε ∈ Ioc 0 ε := ⟨hε, le_rfl⟩
  let y : Fin 3 → ℝ := fun k ↦ (f_tilde (γ k ε)).im
  have hy_ne : ∀ k, y k ≠ 0 := fun k ↦ him_ne k ε hε_ioc
  let sgn : Fin 3 → Bool := fun k ↦ decide (0 < y k)
  obtain ⟨j₁, j₂, hj_ne, hsgn⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt sgn (by decide)
  have hpair : ∃ j k : Fin 3, j ≠ k ∧ sgn j = sgn k ∧ |y j| ≤ |y k| := by
    rcases le_total |y j₁| |y j₂| with hle | hle
    · exact ⟨j₁, j₂, hj_ne, hsgn, hle⟩
    · exact ⟨j₂, j₁, hj_ne.symm, hsgn.symm, hle⟩
  obtain ⟨j, k, hjk, hsgn_jk, habs_le⟩ := hpair
  let φ : ℝ → ℝ := fun t ↦ (f_tilde (γ k t)).im
  have hφ_cont : ContinuousOn φ (Icc 0 ε) :=
    Complex.imCLM.continuous.comp_continuousOn (hcont k)
  have hφ0 : φ 0 = 0 := by simp [φ, h0 k, hf0]
  have hφε : φ ε = y k := rfl
  have hexists : ∃ t₀ ∈ Icc 0 ε, φ t₀ = y j := by
    by_cases hyj_pos : 0 < y j
    · have hyk_pos : 0 < y k := by
        have hb : decide (0 < y k) = true := hsgn_jk.symm.trans (decide_eq_true hyj_pos)
        exact of_decide_eq_true hb
      have hmem_iv : y j ∈ Icc (φ 0) (φ ε) := by
        rw [hφ0, hφε]
        rw [abs_of_pos hyj_pos, abs_of_pos hyk_pos] at habs_le
        exact ⟨hyj_pos.le, habs_le⟩
      exact intermediate_value_Icc hε.le hφ_cont hmem_iv
    · have hyj_neg : y j < 0 := lt_of_le_of_ne (not_lt.mp hyj_pos) (hy_ne j)
      have hyk_neg : y k < 0 := by
        have hnot : ¬ 0 < y k := by
          intro hk_pos
          exact hyj_pos (of_decide_eq_true (hsgn_jk.trans (decide_eq_true hk_pos)))
        exact lt_of_le_of_ne (not_lt.mp hnot) (hy_ne k)
      have hmem_iv : y j ∈ Icc (φ ε) (φ 0) := by
        rw [hφ0, hφε]
        rw [abs_of_neg hyj_neg, abs_of_neg hyk_neg] at habs_le
        exact ⟨by linarith, hyj_neg.le⟩
      exact intermediate_value_Icc' hε.le hφ_cont hmem_iv
  obtain ⟨t₀, ht₀, hφ_eq⟩ := hexists
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 ?_
    intro ht0
    rw [← ht0, hφ0] at hφ_eq
    exact hy_ne j hφ_eq.symm
  have ht₀_ioc : t₀ ∈ Ioc 0 ε := ⟨ht₀_pos, ht₀.2⟩
  have hf_eq : f_tilde (γ k t₀) = f_tilde (γ j ε) :=
    Complex.ext ((hre k t₀ ht₀).trans (hre j ε ⟨hε.le, le_rfl⟩).symm) hφ_eq
  have hγ_eq : γ k t₀ = γ j ε :=
    hinj (hmem k t₀ ht₀) (hmem j ε ⟨hε.le, le_rfl⟩) hf_eq
  exact hdisj k j hjk.symm t₀ ht₀_ioc ε hε_ioc hγ_eq

private lemma exp_angle_ne_of_fin3 {m : ℕ} (hm : 2 ≤ m) {j k : Fin 3} (hjk : j ≠ k) :
    Complex.exp ((((2 * (j : ℝ) + 1) * π / (2 * (m : ℝ)) : ℝ) : ℂ) * I) ≠
      Complex.exp ((((2 * (k : ℝ) + 1) * π / (2 * (m : ℝ)) : ℝ) : ℂ) * I) := by
  let θ : Fin 3 → ℝ := fun idx ↦ (2 * (idx : ℝ) + 1) * π / (2 * (m : ℝ))
  change Complex.exp ((θ j : ℂ) * I) ≠ Complex.exp ((θ k : ℂ) * I)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le two_pos hm)
  have hdiff : θ j - θ k = ((j : ℝ) - (k : ℝ)) * π / (m : ℝ) := by
    dsimp only [θ]; field_simp [hm_pos.ne']; ring
  have hjk_val : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
  have habs_ge : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (hlt : (j : ℕ) + 1 ≤ (k : ℕ))
      rw [abs_of_neg (by linarith)]; linarith
    · exact (hjk_val heq).elim
    · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (hgt : (k : ℕ) + 1 ≤ (j : ℕ))
      rw [abs_of_pos (by linarith)]; linarith
  have habs_le : |(j : ℝ) - (k : ℝ)| ≤ 2 := by
    have hj2 : (j : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    rw [abs_le]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hθ_pos : 0 < |θ j - θ k| := by
    rw [hdiff, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]; positivity
  have hθ_lt : |θ j - θ k| < 2 * π := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hdiff, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
    have h1 : |(j : ℝ) - (k : ℝ)| * π / (m : ℝ) ≤ 2 * π / (m : ℝ) := by gcongr
    have h2 : 2 * π / (m : ℝ) ≤ 2 * π / 2 :=
      div_le_div_of_nonneg_left Real.two_pi_pos.le two_pos hm2
    linarith [Real.pi_pos]
  intro hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hlin_c : ((θ j - θ k : ℝ) : ℂ) = (n : ℂ) * (2 * π) := by
    apply mul_right_cancel₀ I_ne_zero; push_cast; linear_combination hn
  have hlin : θ j - θ k = (n : ℝ) * (2 * π) := by exact_mod_cast hlin_c
  by_cases hn0 : n = 0
  · rw [hn0, Int.cast_zero, zero_mul] at hlin
    rw [hlin, abs_zero] at hθ_pos
    exact lt_irrefl 0 hθ_pos
  · have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have habs_eq : |θ j - θ k| = |(n : ℝ)| * (2 * π) := by
      rw [hlin, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]

private lemma exists_three_paths_of_eventuallyEq_zero {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {Φ : ℂ → ℂ} (hΦ : ∀ᶠ z in 𝓝 z₀, Φ z = 0) :
    ∃ (ε : ℝ) (γ : Fin 3 → ℝ → ℂ), 0 < ε ∧
      (∀ k, ContinuousOn (γ k) (Icc 0 ε)) ∧
      (∀ k, ∀ t ∈ Icc 0 ε, γ k t ∈ ball z₀ R) ∧
      (∀ k, γ k 0 = z₀) ∧
      (∀ k, ∀ t ∈ Ioc 0 ε, γ k t ≠ z₀) ∧
      (∀ j k, j ≠ k → ∀ t₁ ∈ Ioc 0 ε, ∀ t₂ ∈ Ioc 0 ε, γ j t₁ ≠ γ k t₂) ∧
      (∀ k, ∀ t ∈ Icc 0 ε, (Φ (γ k t)).re = 0) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (ball_mem_nhds z₀ hR) hΦ)
  let u : Fin 3 → ℂ := fun k ↦
    Complex.exp ((((2 * (k : ℝ) + 1) * π / (2 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) * I)
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ norm_exp_ofReal_mul_I _
  have hmem_δ : ∀ k, ∀ t ∈ Icc (0 : ℝ) (δ / 2), z₀ + (t : ℂ) * u k ∈ ball z₀ δ := by
    intro k t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hu_norm k, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  refine ⟨δ / 2, fun k t ↦ z₀ + (t : ℂ) * u k, half_pos hδ, fun _ ↦ by fun_prop,
    fun k t ht ↦ (hsub (hmem_δ k t ht)).1, fun _ ↦ by simp, ?_, ?_,
    fun k t ht ↦ by rw [(hsub (hmem_δ k t ht)).2, zero_re]⟩
  · intro k t ht hzero
    have hnorm := congrArg norm (by linear_combination hzero : (t : ℂ) * u k = 0)
    rw [norm_mul, hu_norm k, mul_one, norm_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1] at hnorm
    linarith [ht.1]
  · intro j k hjk t₁ ht₁ t₂ ht₂ heq
    have hmul : (t₁ : ℂ) * u j = (t₂ : ℂ) * u k := by linear_combination heq
    have ht_eq : t₁ = t₂ := by
      have hnorm := congrArg norm hmul
      rwa [norm_mul, norm_mul, hu_norm j, hu_norm k, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht₁.1,
        abs_of_pos ht₂.1] at hnorm
    rw [ht_eq] at hmul
    exact exp_angle_ne_of_fin3 le_rfl hjk (mul_left_cancel₀ (ofReal_ne_zero.mpr ht₂.1.ne') hmul)

private lemma exists_analyticAt_local_coord {z₀ : ℂ} {m : ℕ} (hm0 : m ≠ 0) {Φ ψ : ℂ → ℂ}
    (hψ_an : AnalyticAt ℂ ψ z₀) (hψ0 : ψ z₀ ≠ 0)
    (hΦ_eq : Φ =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ m • ψ z) :
    ∃ ζ : ℂ → ℂ, AnalyticAt ℂ ζ z₀ ∧ ζ z₀ = 0 ∧ deriv ζ z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, (ζ z) ^ m = Φ z := by
  have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let q : ℂ → ℂ := fun z ↦ ψ z * (ψ z₀)⁻¹
  have hq_an : AnalyticAt ℂ q z₀ := hψ_an.mul analyticAt_const
  have hqz₀ : q z₀ = 1 := mul_inv_cancel₀ hψ0
  let η : ℂ → ℂ := fun z ↦ Complex.exp ((Complex.log (q z) + Complex.log (ψ z₀)) * (m : ℂ)⁻¹)
  have hη_an : AnalyticAt ℂ η z₀ :=
    (((hq_an.clog (hqz₀ ▸ Complex.one_mem_slitPlane)).add analyticAt_const).mul
      analyticAt_const).cexp
  have hη_pow : ∀ᶠ z in 𝓝 z₀, (η z) ^ m = ψ z := by
    filter_upwards [hq_an.continuousAt.eventually_ne (hqz₀ ▸ one_ne_zero)] with z hqz
    dsimp only [η]
    rw [← exp_natCast_mul]
    have hcancel : (m : ℂ) * ((Complex.log (q z) + Complex.log (ψ z₀)) * (m : ℂ)⁻¹) =
        Complex.log (q z) + Complex.log (ψ z₀) := by field_simp [hm_ne_c]
    rw [hcancel, Complex.exp_add, Complex.exp_log hqz, Complex.exp_log hψ0]
    exact inv_mul_cancel_right₀ hψ0 (ψ z)
  let ζ : ℂ → ℂ := fun z ↦ (z - z₀) * η z
  have hζ_deriv : HasDerivAt ζ (1 * η z₀ + (z₀ - z₀) * deriv η z₀) z₀ :=
    ((hasDerivAt_id z₀).sub_const z₀).mul hη_an.differentiableAt.hasDerivAt
  have hζ'_ne : deriv ζ z₀ ≠ 0 := by
    rw [hζ_deriv.deriv]; simp [Complex.exp_ne_zero _, η]
  refine ⟨ζ, (analyticAt_id.sub analyticAt_const).mul hη_an, by simp [ζ], hζ'_ne, ?_⟩
  filter_upwards [hη_pow, hΦ_eq] with z hηz hΦz
  change Φ z = (z - z₀) ^ m • ψ z at hΦz
  rw [hΦz, smul_eq_mul, ← hηz, ← mul_pow]

private lemma exists_three_paths_of_analyticOrderAt_ne_top {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {Φ : ℂ → ℂ} (hΦ_an : AnalyticAt ℂ Φ z₀) (hΦ0 : Φ z₀ = 0) (hΦ'0 : deriv Φ z₀ = 0)
    (hord : analyticOrderAt Φ z₀ ≠ ⊤) :
    ∃ (ε : ℝ) (γ : Fin 3 → ℝ → ℂ), 0 < ε ∧
      (∀ k, ContinuousOn (γ k) (Icc 0 ε)) ∧
      (∀ k, ∀ t ∈ Icc 0 ε, γ k t ∈ ball z₀ R) ∧
      (∀ k, γ k 0 = z₀) ∧
      (∀ k, ∀ t ∈ Ioc 0 ε, γ k t ≠ z₀) ∧
      (∀ j k, j ≠ k → ∀ t₁ ∈ Ioc 0 ε, ∀ t₂ ∈ Ioc 0 ε, γ j t₁ ≠ γ k t₂) ∧
      (∀ k, ∀ t ∈ Icc 0 ε, (Φ (γ k t)).re = 0) := by
  let m := analyticOrderNatAt Φ z₀
  obtain ⟨ψ, hψ_an, hψ0, hΦ_eq⟩ := hΦ_an.analyticOrderAt_ne_top.mp hord
  have hm0 : m ≠ 0 := fun h0 ↦ by
    have hval := hΦ_eq.self_of_nhds; dsimp only at hval; simp only [m] at h0
    rw [h0, pow_zero, one_smul, hΦ0] at hval; exact hψ0 hval.symm
  have hm1 : m ≠ 1 := fun h1 ↦ by
    have hΦ_eq1 : Φ =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) * ψ z := by
      filter_upwards [hΦ_eq] with z hz
      change Φ z = (z - z₀) ^ m • ψ z at hz; rw [hz, h1, pow_one, smul_eq_mul]
    have hd : HasDerivAt (fun z ↦ (z - z₀) * ψ z) (1 * ψ z₀ + (z₀ - z₀) * deriv ψ z₀) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).mul hψ_an.differentiableAt.hasDerivAt
    have hdΦ : deriv Φ z₀ = ψ z₀ := by rw [hΦ_eq1.deriv_eq, hd.deriv]; ring
    exact hψ0 (hdΦ.symm.trans hΦ'0)
  have hm2 : 2 ≤ m := by omega
  obtain ⟨ζ, hζ_an, hζ0, hζ'_ne, hζ_pow⟩ := exists_analyticAt_local_coord hm0 hψ_an hψ0 hΦ_eq
  have hstrict := hζ_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hζ'_ne
  let φ := hstrict.toOpenPartialHomeomorph ζ
  have h0_tgt : (0 : ℂ) ∈ φ.target := hζ0 ▸ hstrict.image_mem_toOpenPartialHomeomorph_target
  have hsymm0 : φ.symm 0 = z₀ := by
    simpa [φ, hζ0] using φ.left_inv hstrict.mem_toOpenPartialHomeomorph_source
  have hpre_nhds : φ.target ∩ φ.symm ⁻¹' (ball z₀ R ∩ {z | (ζ z) ^ m = Φ z}) ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (φ.open_target.mem_nhds h0_tgt)
      ((hsymm0 ▸ (φ.continuousAt_symm h0_tgt).tendsto)
        (Filter.inter_mem (ball_mem_nhds z₀ hR) hζ_pow))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let θ : Fin 3 → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * π / (2 * (m : ℝ))
  let u : Fin 3 → ℂ := fun k ↦ Complex.exp ((θ k : ℂ) * I)
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ norm_exp_ofReal_mul_I (θ k)
  let γ : Fin 3 → ℝ → ℂ := fun k t ↦ φ.symm ((t : ℂ) * u k)
  have htu_ball : ∀ k, ∀ t ∈ Icc (0 : ℝ) (δ / 2), (t : ℂ) * u k ∈ ball (0 : ℂ) δ := by
    intro k t ht
    rw [mem_ball_zero_iff, norm_mul, hu_norm k, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]; linarith [ht.2]
  refine ⟨δ / 2, γ, half_pos hδ,
    fun k ↦ φ.continuousOn_symm.comp (by fun_prop) fun t ht ↦ (hδ_sub (htu_ball k t ht)).1,
    fun k t ht ↦ (hδ_sub (htu_ball k t ht)).2.1, fun _ ↦ by simp [γ, hsymm0], ?_, ?_, ?_⟩
  · intro k t ht hγ0
    have htu_eq : (t : ℂ) * u k = 0 :=
      φ.symm.injOn ((hδ_sub (htu_ball k t ⟨ht.1.le, ht.2⟩)).1) h0_tgt
        (by simpa [γ, hsymm0] using hγ0)
    have hnorm := congrArg norm htu_eq
    rw [norm_mul, hu_norm k, mul_one, norm_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1] at hnorm; linarith [ht.1]
  · intro j k hjk t₁ ht₁ t₂ ht₂ hγ_eq
    have htu_eq : (t₁ : ℂ) * u j = (t₂ : ℂ) * u k :=
      φ.symm.injOn ((hδ_sub (htu_ball j t₁ ⟨ht₁.1.le, ht₁.2⟩)).1)
        ((hδ_sub (htu_ball k t₂ ⟨ht₂.1.le, ht₂.2⟩)).1) hγ_eq
    have ht_eq : t₁ = t₂ := by
      have hnorm := congrArg norm htu_eq
      rwa [norm_mul, norm_mul, hu_norm j, hu_norm k, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht₁.1,
        abs_of_pos ht₂.1] at hnorm
    rw [ht_eq] at htu_eq
    exact exp_angle_ne_of_fin3 hm2 hjk (mul_left_cancel₀ (ofReal_ne_zero.mpr ht₂.1.ne') htu_eq)
  · intro k t ht
    have hmem := hδ_sub (htu_ball k t ht)
    have hright : ζ (γ k t) = (t : ℂ) * u k := by simpa [φ, γ] using φ.right_inv hmem.1
    rw [← hmem.2.2, hright, mul_pow]
    have hu_pow : (u k) ^ m = (-1 : ℂ) ^ (k : ℕ) * I := by
      dsimp only [u, θ]; rw [← exp_natCast_mul]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le two_pos hm2)
      have hreal : (m : ℝ) * ((2 * (k : ℝ) + 1) * π / (2 * (m : ℝ))) = (k : ℝ) * π + π / 2 := by
        field_simp [hm_pos.ne']
      have harg : (m : ℂ) * ((((2 * (k : ℝ) + 1) * π / (2 * (m : ℝ)) : ℝ) : ℂ) * I) =
          (k : ℂ) * (π * I) + ((π / 2 : ℝ) : ℂ) * I := by
        calc
          (m : ℂ) * ((((2 * (k : ℝ) + 1) * π / (2 * (m : ℝ)) : ℝ) : ℂ) * I)
              = (((m : ℝ) * ((2 * (k : ℝ) + 1) * π / (2 * (m : ℝ))) : ℝ) : ℂ) * I := by
                push_cast; ring
          _ = (((k : ℝ) * π + π / 2 : ℝ) : ℂ) * I := by rw [hreal]
          _ = (k : ℂ) * (π * I) + ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_add, exp_natCast_mul, Complex.exp_pi_mul_I, Complex.exp_mul_I]
      simp
    rw [hu_pow]
    have hreal_pow : (t : ℂ) ^ m * ((-1 : ℂ) ^ (k : ℕ) * I) =
        (((t ^ m * (-1 : ℝ) ^ (k : ℕ) : ℝ) : ℂ) * I) := by push_cast; ring
    rw [hreal_pow, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- **Lewy's theorem** (1936): if `f : ℂ → ℂ` is harmonic at `z₀` and locally univalent at `z₀`,
then its complex Jacobian `complexJacobian f z₀` does not vanish. -/
theorem complexJacobian_ne_zero_of_harmonicAt_of_isLocallyUnivalentAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : HarmonicAt f z₀) (hinj : IsLocallyUnivalentAt f z₀) :
    complexJacobian f z₀ ≠ 0 := by
  intro hJ0
  obtain ⟨U₀, hU₀, hinjU⟩ := hinj
  have hnhds : {z | HarmonicAt f z} ∩ U₀ ∈ 𝓝 z₀ := Filter.inter_mem hf.eventually hU₀
  obtain ⟨R, hR, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hf_ball : HarmonicOnNhd f (ball z₀ R) := fun z hz ↦ (hball_sub hz).1
  have hinj_ball : Set.InjOn f (ball z₀ R) := hinjU.mono fun z hz ↦ (hball_sub hz).2
  obtain ⟨h, g, hh, hg, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf_ball
  have hz₀ : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hfeq : f =ᶠ[𝓝 z₀] fun z ↦ h z + conj (g z) :=
    Filter.eventually_of_mem (ball_mem_nhds z₀ hR) hfg
  have hJ_eq : complexJacobian f z₀ = ‖deriv h z₀‖ ^ 2 - ‖deriv g z₀‖ ^ 2 := by
    rw [complexJacobian_apply, hfeq.planarWirtingerDeriv, hfeq.planarWirtingerDerivBar,
      ← complexJacobian_apply,
      complexJacobian_add_conj (hh z₀ hz₀).differentiableAt (hg z₀ hz₀).differentiableAt]
  have hnorm_eq : ‖deriv h z₀‖ = ‖deriv g z₀‖ := by
    rw [hJ_eq, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hJ0
    exact hJ0
  obtain ⟨c, hc, hc_lin⟩ := exists_ne_zero_conj_mul_add_mul_eq_zero hnorm_eq
  let f_tilde : ℂ → ℂ := fun z ↦ conj c * (f z - f z₀)
  let Φ : ℂ → ℂ := fun z ↦ (conj c * h z + c * g z) - (conj c * h z₀ + c * g z₀)
  have hconj_ne : conj c ≠ 0 := star_ne_zero.mpr hc
  have hinj_tilde : Set.InjOn f_tilde (ball z₀ R) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hsub_eq : f z₁ - f z₀ = f z₂ - f z₀ := mul_left_cancel₀ hconj_ne heq
    exact hinj_ball hz₁ hz₂ (sub_left_inj.mp hsub_eq)
  have hcont_tilde : ContinuousOn f_tilde (ball z₀ R) :=
    continuousOn_const.mul (hf_ball.continuousOn.sub continuousOn_const)
  have hf_tilde0 : f_tilde z₀ = 0 := by simp [f_tilde]
  have hre_eq : ∀ z ∈ ball z₀ R, (f_tilde z).re = (Φ z).re := by
    intro z hz
    have h1 : f_tilde z =
        conj c * (h z - h z₀) + conj (c * (g z - g z₀)) := by
      simp only [f_tilde, hfg z hz, hfg z₀ hz₀, map_mul, map_sub]
      ring
    have h2 : Φ z = conj c * (h z - h z₀) + c * (g z - g z₀) := by
      dsimp only [Φ]
      ring
    rw [h1, h2, add_re, add_re, conj_re]
  have hΦ_an : AnalyticOnNhd ℂ Φ (ball z₀ R) :=
    ((analyticOnNhd_const.mul hh).add (analyticOnNhd_const.mul hg)).sub analyticOnNhd_const
  have hΦ0 : Φ z₀ = 0 := by simp [Φ]
  have hΦ'0 : deriv Φ z₀ = 0 := by
    have hd : HasDerivAt Φ (conj c * deriv h z₀ + c * deriv g z₀) z₀ :=
      (((hh z₀ hz₀).differentiableAt.hasDerivAt.const_mul (conj c)).add
        ((hg z₀ hz₀).differentiableAt.hasDerivAt.const_mul c)).sub_const _
    rw [hd.deriv, hc_lin]
  by_cases hord : analyticOrderAt Φ z₀ = ⊤
  · obtain ⟨ε, γ, hε, hγ_cont, hγ_mem, hγ0, hγ_ne0, hγ_disj, hγ_re⟩ :=
      exists_three_paths_of_eventuallyEq_zero hR (analyticOrderAt_eq_top.mp hord)
    exact false_of_three_paths_re_eq_zero hz₀ hinj_tilde hf_tilde0 hε
      (fun k ↦ hcont_tilde.comp (hγ_cont k) (hγ_mem k))
      hγ_mem hγ0 hγ_ne0 hγ_disj
      (fun k t ht ↦ (hre_eq (γ k t) (hγ_mem k t ht)).trans (hγ_re k t ht))
  · obtain ⟨ε, γ, hε, hγ_cont, hγ_mem, hγ0, hγ_ne0, hγ_disj, hγ_re⟩ :=
      exists_three_paths_of_analyticOrderAt_ne_top hR (hΦ_an z₀ hz₀) hΦ0 hΦ'0 hord
    exact false_of_three_paths_re_eq_zero hz₀ hinj_tilde hf_tilde0 hε
      (fun k ↦ hcont_tilde.comp (hγ_cont k) (hγ_mem k))
      hγ_mem hγ0 hγ_ne0 hγ_disj
      (fun k t ht ↦ (hre_eq (γ k t) (hγ_mem k t ht)).trans (hγ_re k t ht))

/-- A planar mapping `f : ℂ → ℂ` harmonic at `z₀` is locally univalent at `z₀` if and only if
`complexJacobian f z₀ ≠ 0`. -/
theorem isLocallyUnivalentAt_iff_complexJacobian_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : HarmonicAt f z₀) :
    IsLocallyUnivalentAt f z₀ ↔ complexJacobian f z₀ ≠ 0 := by
  constructor
  · exact complexJacobian_ne_zero_of_harmonicAt_of_isLocallyUnivalentAt hf
  · intro hJ
    obtain ⟨U, hU, _, hinj⟩ := exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero hf hJ
    exact ⟨U, hU, hinj⟩

/-- A planar mapping `f : ℂ → ℂ` harmonic on neighborhoods of `Ω` is locally univalent on `Ω` if
and only if `complexJacobian f z ≠ 0` for every `z ∈ Ω`. -/
theorem isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : HarmonicOnNhd f Ω) :
    IsLocallyUnivalentOn f Ω ↔ ∀ z ∈ Ω, complexJacobian f z ≠ 0 :=
  forall₂_congr fun z hz ↦ isLocallyUnivalentAt_iff_complexJacobian_ne_zero (hf z hz)

end LewyTheorem

/-! ### Planar real-linear operators -/

section PlanarRealLinear

/-- The planar `ℝ`-linear operator `T_{α, β}(w) = α * w + β * conj w` on `ℂ`. -/
noncomputable def planarRealLinear (α β : ℂ) : ℂ →L[ℝ] ℂ where
  toFun w := α * w + β * conj w
  map_add' w₁ w₂ := by simp only [map_add]; ring
  map_smul' r w := by
    simp only [Complex.real_smul, map_mul, conj_ofReal, RingHom.id_apply]
    ring
  cont := (continuous_const.mul continuous_id).add (continuous_const.mul continuous_conj)

/-- Function-level unfolding of `Complex.planarRealLinear`. -/
lemma planarRealLinear_def (α β : ℂ) :
    ⇑(planarRealLinear α β) = fun w ↦ α * w + β * conj w := rfl

@[simp, grind =]
lemma planarRealLinear_apply (α β w : ℂ) :
    planarRealLinear α β w = α * w + β * conj w := rfl

/-- Holomorphic Wirtinger derivative of `planarRealLinear α β`. -/
@[simp, grind =]
theorem planarWirtingerDeriv_planarRealLinear (α β z : ℂ) :
    planarWirtingerDeriv (planarRealLinear α β) z = α := by
  rw [planarWirtingerDeriv_eq_fderiv, (planarRealLinear α β).fderiv]
  simp only [planarRealLinear_apply, map_one, mul_one, conj_I, mul_neg]
  ring_nf
  simp only [I_sq]
  ring

/-- Antiholomorphic Wirtinger derivative of `planarRealLinear α β`. -/
@[simp, grind =]
theorem planarWirtingerDerivBar_planarRealLinear (α β z : ℂ) :
    planarWirtingerDerivBar (planarRealLinear α β) z = β := by
  rw [planarWirtingerDerivBar_eq_fderiv, (planarRealLinear α β).fderiv]
  simp only [planarRealLinear_apply, map_one, mul_one, conj_I, mul_neg]
  ring_nf
  simp only [I_sq]
  ring

/-- Complex Jacobian of `planarRealLinear α β`. -/
@[simp]
theorem complexJacobian_planarRealLinear (α β z : ℂ) :
    complexJacobian (planarRealLinear α β) z = ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
  rw [complexJacobian_apply, planarWirtingerDeriv_planarRealLinear,
    planarWirtingerDerivBar_planarRealLinear]

/-- Real linear determinant of `planarRealLinear α β`:
`det_ℝ (w ↦ α * w + β * conj w) = ‖α‖^2 - ‖β‖^2`. -/
theorem det_planarRealLinear (α β : ℂ) :
    LinearMap.det (planarRealLinear α β).toLinearMap = ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousLinearMap.coe_coe,
    planarRealLinear_apply, map_one, mul_one, conj_I, mul_neg, coe_basisOneI_repr,
    add_re, add_im, neg_re, neg_im, mul_re, mul_im, I_re, I_im, mul_zero,
    ← normSq_eq_norm_sq, normSq_apply]
  ring

private lemma conj_mul_self_sub_eq_ofReal (α β : ℂ) :
    α * conj α - β * conj β = ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, ofReal_sub]

/-- Bundled continuous `ℝ`-linear automorphism `T_{α, β} : ℂ ≃L[ℝ] ℂ` for `‖α‖^2 - ‖β‖^2 ≠ 0`,
with explicit inverse `w ↦ (conj α * w - β * conj w) / (‖α‖^2 - ‖β‖^2)`. -/
noncomputable def planarRealLinearEquiv (α β : ℂ) (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0) :
    ℂ ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toLinearMap := (planarRealLinear α β).toLinearMap
      invFun := fun w ↦ (conj α * w - β * conj w) / ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ)
      left_inv := fun w ↦ by
        have hΔ : ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
        change (conj α * (α * w + β * conj w) - β * conj (α * w + β * conj w)) /
            ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) = w
        rw [div_eq_iff hΔ]
        trans (α * conj α - β * conj β) * w
        · simp only [map_add, map_mul, conj_conj]
          ring
        · rw [conj_mul_self_sub_eq_ofReal, mul_comm]
      right_inv := fun w ↦ by
        have hΔ : ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
        change α * ((conj α * w - β * conj w) / ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ)) +
            β * conj ((conj α * w - β * conj w) / ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ)) = w
        simp only [map_div₀, map_sub, map_mul, conj_conj, conj_ofReal]
        field_simp [hΔ]
        trans (α * conj α - β * conj β) * w
        · ring
        · rw [conj_mul_self_sub_eq_ofReal, mul_comm] }
  continuous_toFun := (planarRealLinear α β).continuous
  continuous_invFun :=
    ((continuous_const.mul continuous_id).sub (continuous_const.mul continuous_conj)).div_const _

@[simp, grind =]
lemma planarRealLinearEquiv_apply (α β : ℂ) (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0) (w : ℂ) :
    planarRealLinearEquiv α β h w = α * w + β * conj w := rfl

@[simp, grind =]
lemma planarRealLinearEquiv_symm_apply (α β : ℂ) (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0) (w : ℂ) :
    (planarRealLinearEquiv α β h).symm w =
      (conj α * w - β * conj w) / ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) := rfl

@[simp]
lemma coe_planarRealLinearEquiv (α β : ℂ) (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0) :
    (planarRealLinearEquiv α β h : ℂ →L[ℝ] ℂ) = planarRealLinear α β := rfl

/-- Postcomposing a harmonic mapping with `planarRealLinear α β` preserves harmonicity. -/
theorem harmonicOnNhd_planarRealLinear_comp (α β : ℂ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : HarmonicOnNhd f U) :
    HarmonicOnNhd (fun z ↦ planarRealLinear α β (f z)) U :=
  hf.comp_CLM (planarRealLinear α β)

/-- Postcomposing any planar mapping `f : ℂ → ℂ` with `planarRealLinear α β` multiplies its complex
Jacobian by `‖α‖^2 - ‖β‖^2`. -/
theorem complexJacobian_planarRealLinear_comp (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian (fun w ↦ planarRealLinear α β (f w)) z =
      (‖α‖ ^ 2 - ‖β‖ ^ 2) * complexJacobian f z := by
  let g : ℂ → ℂ := fun w ↦ planarRealLinear α β (f w)
  change complexJacobian g z = (‖α‖ ^ 2 - ‖β‖ ^ 2) * complexJacobian f z
  by_cases hdet : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 0
  · rw [hdet, zero_mul]
    by_cases hα : α = 0
    · have hβ : β = 0 := by
        rw [hα, norm_zero, zero_pow two_ne_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff,
          norm_eq_zero] at hdet
        exact hdet
      have hg0 : g = 0 := by ext w; simp [g, hα, hβ]
      simp [hg0, complexJacobian_apply]
    · by_cases hg_diff : DifferentiableAt ℝ g z
      · have hzero_fn : (fun w ↦ planarRealLinear (conj α) (-β) (g w)) = 0 := by
          ext w
          simp only [g, planarRealLinear_apply, map_add, map_mul, conj_conj, Pi.zero_apply]
          trans ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) * f w
          · rw [← conj_mul_self_sub_eq_ofReal]
            ring
          · rw [hdet, ofReal_zero, zero_mul]
        have hd0 : planarWirtingerDeriv (planarRealLinear (conj α) (-β) ∘ g) z = 0 := by
          change planarWirtingerDeriv (fun w ↦ planarRealLinear (conj α) (-β) (g w)) z = 0
          rw [hzero_fn, planarWirtingerDeriv_zero]
        rw [planarWirtingerDeriv_comp (planarRealLinear (conj α) (-β)).differentiableAt hg_diff,
          planarWirtingerDeriv_planarRealLinear, planarWirtingerDerivBar_planarRealLinear] at hd0
        have heq_mul : conj α * planarWirtingerDeriv g z = β * conj (planarWirtingerDerivBar g z) :=
          by linear_combination hd0
        have hnorm_mul := congrArg norm heq_mul
        rw [norm_mul, norm_mul, norm_conj, norm_conj] at hnorm_mul
        have hαβ : ‖α‖ = ‖β‖ :=
          (sq_eq_sq₀ (norm_nonneg α) (norm_nonneg β)).mp (sub_eq_zero.mp hdet)
        rw [hαβ] at hnorm_mul
        have hβ_ne : ‖β‖ ≠ 0 := hαβ ▸ norm_ne_zero_iff.mpr hα
        have hnorm_g : ‖planarWirtingerDeriv g z‖ = ‖planarWirtingerDerivBar g z‖ :=
          mul_left_cancel₀ hβ_ne hnorm_mul
        rw [complexJacobian_apply, hnorm_g, sub_self]
      · have hfderiv0 : fderiv ℝ g z = 0 := fderiv_zero_of_not_differentiableAt hg_diff
        simp [complexJacobian_apply, planarWirtingerDeriv_eq_fderiv,
          planarWirtingerDerivBar_eq_fderiv, hfderiv0]
  · by_cases hf_diff : DifferentiableAt ℝ f z
    · have hg_comp : g = planarRealLinear α β ∘ f := rfl
      rw [complexJacobian_apply, hg_comp,
        planarWirtingerDeriv_comp (planarRealLinear α β).differentiableAt hf_diff,
        planarWirtingerDerivBar_comp (planarRealLinear α β).differentiableAt hf_diff,
        planarWirtingerDeriv_planarRealLinear, planarWirtingerDerivBar_planarRealLinear,
        complexJacobian_apply]
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
        conj_im]
      ring
    · have hg_not_diff : ¬ DifferentiableAt ℝ g z := by
        intro hg_diff
        have hfeq : f = (planarRealLinearEquiv α β hdet).symm ∘ g := by
          ext w
          exact ((planarRealLinearEquiv α β hdet).symm_apply_apply (f w)).symm
        rw [hfeq] at hf_diff
        exact hf_diff (((planarRealLinearEquiv α β hdet).symm.differentiableAt).comp z hg_diff)
      simp [complexJacobian_apply, planarWirtingerDeriv_eq_fderiv,
        planarWirtingerDerivBar_eq_fderiv, fderiv_zero_of_not_differentiableAt hf_diff,
        fderiv_zero_of_not_differentiableAt hg_not_diff]

/-- When `‖β‖ < ‖α‖`, postcomposition with `planarRealLinear α β` preserves `IsSensePreservingOn`
in both directions. -/
theorem isSensePreservingOn_planarRealLinear_comp_iff {α β : ℂ} (h : ‖β‖ < ‖α‖)
    {f : ℂ → ℂ} {U : Set ℂ} :
    IsSensePreservingOn (fun z ↦ planarRealLinear α β (f z)) U ↔ IsSensePreservingOn f U := by
  have hpos : 0 < ‖α‖ ^ 2 - ‖β‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg β) (norm_nonneg α)).mpr h)
  simp only [isSensePreservingOn_iff_complexJacobian_pos, complexJacobian_planarRealLinear_comp,
    mul_pos_iff_of_pos_left hpos]

/-- When `‖β‖ < ‖α‖`, postcomposing a sense-preserving mapping with `planarRealLinear α β` yields
a sense-preserving mapping. -/
theorem isSensePreservingOn_planarRealLinear_comp {α β : ℂ} (h : ‖β‖ < ‖α‖)
    {f : ℂ → ℂ} {U : Set ℂ} (hf : IsSensePreservingOn f U) :
    IsSensePreservingOn (fun z ↦ planarRealLinear α β (f z)) U :=
  (isSensePreservingOn_planarRealLinear_comp_iff h).mpr hf

/-- Subtracting a constant leaves `complexJacobian` unchanged everywhere. -/
@[simp]
theorem complexJacobian_sub_const (f : ℂ → ℂ) (c z : ℂ) :
    complexJacobian (fun w ↦ f w - c) z = complexJacobian f z := by
  rw [complexJacobian_apply, planarWirtingerDeriv_sub_const, planarWirtingerDerivBar_sub_const,
    ← complexJacobian_apply]

/-- Subtracting a constant preserves `IsSensePreservingOn` in both directions. -/
theorem isSensePreservingOn_sub_const_iff {f : ℂ → ℂ} {U : Set ℂ} (c : ℂ) :
    IsSensePreservingOn (fun z ↦ f z - c) U ↔ IsSensePreservingOn f U := by
  simp only [isSensePreservingOn_iff_complexJacobian_pos, complexJacobian_sub_const]

/-- Subtracting a constant from a sense-preserving mapping yields a sense-preserving mapping. -/
theorem isSensePreservingOn_sub_const {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsSensePreservingOn f U) (c : ℂ) :
    IsSensePreservingOn (fun z ↦ f z - c) U :=
  (isSensePreservingOn_sub_const_iff c).mpr hf

end PlanarRealLinear

/-! ### Planar harmonic diffeomorphisms -/

section HarmonicDiffeomorph

/-- `f : ℂ → ℂ` is a *planar harmonic diffeomorphism* from `U` onto `V` if `U` and `V` are open
subsets of `ℂ`, `f` is harmonic on neighborhoods of `U`, `f` maps `U` bijectively onto `V`, both
`f` on `U` and `Function.invFunOn f U` on `V` are `C^∞`-smooth over `ℝ`, and `complexJacobian f z`
is nonzero for every `z ∈ U`. -/
def IsHarmonicDiffeomorphOn (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  IsOpen U ∧ IsOpen V ∧ HarmonicOnNhd f U ∧ Set.BijOn f U V ∧
    ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ (Function.invFunOn f U) V ∧
    ∀ z ∈ U, complexJacobian f z ≠ 0

/-- Definitional unfolding of `Complex.IsHarmonicDiffeomorphOn`. -/
lemma isHarmonicDiffeomorphOn_def (f : ℂ → ℂ) (U V : Set ℂ) :
    IsHarmonicDiffeomorphOn f U V =
      (IsOpen U ∧ IsOpen V ∧ HarmonicOnNhd f U ∧ Set.BijOn f U V ∧
        ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ (Function.invFunOn f U) V ∧
        ∀ z ∈ U, complexJacobian f z ≠ 0) := rfl

@[simp, grind =]
lemma isHarmonicDiffeomorphOn_iff {f : ℂ → ℂ} {U V : Set ℂ} :
    IsHarmonicDiffeomorphOn f U V ↔
      IsOpen U ∧ IsOpen V ∧ HarmonicOnNhd f U ∧ Set.BijOn f U V ∧
        ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ (Function.invFunOn f U) V ∧
        ∀ z ∈ U, complexJacobian f z ≠ 0 := Iff.rfl

/-- Domain openness from `Complex.IsHarmonicDiffeomorphOn`. -/
lemma IsHarmonicDiffeomorphOn.isOpen_left {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) : IsOpen U := h.1

/-- Target openness from `Complex.IsHarmonicDiffeomorphOn`. -/
lemma IsHarmonicDiffeomorphOn.isOpen_right {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) : IsOpen V := h.2.1

/-- Harmonicity on `U` from `Complex.IsHarmonicDiffeomorphOn`. -/
lemma IsHarmonicDiffeomorphOn.harmonicOnNhd {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) : HarmonicOnNhd f U := h.2.2.1

/-- Bijectivity from `U` onto `V` from `Complex.IsHarmonicDiffeomorphOn`. -/
lemma IsHarmonicDiffeomorphOn.bijOn {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) : Set.BijOn f U V := h.2.2.2.1

/-- Smoothness of `f` on `U` from `Complex.IsHarmonicDiffeomorphOn`. -/
lemma IsHarmonicDiffeomorphOn.contDiffOn {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) : ContDiffOn ℝ ∞ f U := h.2.2.2.2.1

/-- Smoothness of `Function.invFunOn f U` on `V` from `Complex.IsHarmonicDiffeomorphOn`. -/
lemma IsHarmonicDiffeomorphOn.contDiffOn_invFunOn {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) : ContDiffOn ℝ ∞ (Function.invFunOn f U) V :=
  h.2.2.2.2.2.1

/-- Nonvanishing complex Jacobian on `U` from `Complex.IsHarmonicDiffeomorphOn`. -/
lemma IsHarmonicDiffeomorphOn.complexJacobian_ne_zero {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) {z : ℂ} (hz : z ∈ U) :
    complexJacobian f z ≠ 0 := h.2.2.2.2.2.2 z hz

private lemma contDiffAt_top_of_harmonicAt {f : ℂ → ℂ} {z : ℂ} (hf : HarmonicAt f z) :
    ContDiffAt ℝ ∞ f z := by
  have hre : AnalyticAt ℝ (fun w ↦ (f w).re) z :=
    _root_.HarmonicAt.analyticAt (hf.comp_CLM reCLM)
  have him : AnalyticAt ℝ (fun w ↦ (f w).im) z :=
    _root_.HarmonicAt.analyticAt (hf.comp_CLM imCLM)
  have hfeq : f = fun w ↦ planarRealLinear 1 0 (ofRealCLM ((f w).re)) +
      planarRealLinear I 0 (ofRealCLM ((f w).im)) := by
    ext w
    simp [mul_comm I, re_add_im]
  rw [hfeq]
  exact (((planarRealLinear 1 0).analyticAt _).comp
      ((ofRealCLM.analyticAt _).comp hre)).contDiffAt.add
    ((((planarRealLinear I 0).analyticAt _).comp
      ((ofRealCLM.analyticAt _).comp him)).contDiffAt)

/-- **Automatic smoothness and diffeomorphism upgrade for planar harmonic bijections**: any
harmonic mapping `f : ℂ → ℂ` mapping an open set `U` bijectively onto an open set `V` automatically
has nonvanishing complex Jacobian throughout `U`, is `C^∞` on `U`, and has `C^∞` inverse
`Function.invFunOn f U` on `V`. -/
theorem isHarmonicDiffeomorphOn_of_bijOn {f : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : HarmonicOnNhd f U) (hbij : Set.BijOn f U V) :
    IsHarmonicDiffeomorphOn f U V := by
  have hloc : IsLocallyUnivalentOn f U := hbij.injOn.isLocallyUnivalentOn hU
  have hJ : ∀ z ∈ U, complexJacobian f z ≠ 0 :=
    (isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hf).mp hloc
  have hcf : ContDiffOn ℝ ∞ f U :=
    fun z hz ↦ (contDiffAt_top_of_harmonicAt (hf z hz)).contDiffWithinAt
  have hcinv : ContDiffOn ℝ ∞ (Function.invFunOn f U) V := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    have hcf_z : ContDiffAt ℝ ∞ f z := contDiffAt_top_of_harmonicAt (hf z hz)
    have hdet : ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 ≠ 0 := by
      simpa only [complexJacobian_apply] using hJ z hz
    let e : ℂ ≃L[ℝ] ℂ :=
      planarRealLinearEquiv (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) hdet
    have hfderiv_eq : fderiv ℝ f z = (e : ℂ →L[ℝ] ℂ) := by
      ext v
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
        ContinuousLinearEquiv.coe_coe, planarRealLinearEquiv_apply]
    have hf' : HasFDerivAt f (e : ℂ →L[ℝ] ℂ) z := by
      rw [← hfderiv_eq]
      exact (hcf_z.differentiableAt (by simp)).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hinv_cf : ContDiffAt ℝ ∞ (hcf_z.localInverse hf' hn) (f z) :=
      hcf_z.to_localInverse hf' hn
    have hleft_nhds : ∀ᶠ x in 𝓝 z, Function.invFunOn f U (f x) = x := by
      filter_upwards [hU.mem_nhds hz] with x hx
      exact hbij.injOn.leftInvOn_invFunOn hx
    have hev_eq : Function.invFunOn f U =ᶠ[𝓝 (f z)] hcf_z.localInverse hf' hn :=
      (hcf_z.hasStrictFDerivAt hf' hn).localInverse_unique hleft_nhds
    exact (hinv_cf.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  exact ⟨hU, hV, hf, hbij, hcf, hcinv, hJ⟩

/-- Extract a bundled `C^∞` manifold diffeomorphism between
`(⟨U, h.isOpen_left⟩ : TopologicalSpace.Opens ℂ)` and
`(⟨V, h.isOpen_right⟩ : TopologicalSpace.Opens ℂ)` from `h : IsHarmonicDiffeomorphOn f U V`. -/
noncomputable def IsHarmonicDiffeomorphOn.toDiffeomorph {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V) :
    (⟨U, h.isOpen_left⟩ : TopologicalSpace.Opens ℂ) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
      (⟨V, h.isOpen_right⟩ : TopologicalSpace.Opens ℂ) where
  toEquiv :=
    { toFun := fun z ↦ ⟨f z.val, h.bijOn.mapsTo z.property⟩
      invFun := fun w ↦ ⟨Function.invFunOn f U w.val, h.bijOn.surjOn.mapsTo_invFunOn w.property⟩
      left_inv := fun z ↦ Subtype.ext (h.bijOn.invOn_invFunOn.1 z.property)
      right_inv := fun w ↦ Subtype.ext (h.bijOn.invOn_invFunOn.2 w.property) }
  contMDiff_toFun := by
    let U' : TopologicalSpace.Opens ℂ := ⟨U, h.isOpen_left⟩
    let V' : TopologicalSpace.Opens ℂ := ⟨V, h.isOpen_right⟩
    rw [← ContMDiff.subtypeVal_comp_iff V']
    intro z
    change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : U' ↦ f x.val) z
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact h.contDiffOn.contDiffAt (h.isOpen_left.mem_nhds z.property)
  contMDiff_invFun := by
    let U' : TopologicalSpace.Opens ℂ := ⟨U, h.isOpen_left⟩
    let V' : TopologicalSpace.Opens ℂ := ⟨V, h.isOpen_right⟩
    rw [← ContMDiff.subtypeVal_comp_iff U']
    intro w
    change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : V' ↦ Function.invFunOn f U y.val) w
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact h.contDiffOn_invFunOn.contDiffAt (h.isOpen_right.mem_nhds w.property)

@[simp]
lemma IsHarmonicDiffeomorphOn.toDiffeomorph_apply {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V)
    (z : (⟨U, h.isOpen_left⟩ : TopologicalSpace.Opens ℂ)) :
    h.toDiffeomorph z = ⟨f z.val, h.bijOn.mapsTo z.property⟩ := rfl

lemma IsHarmonicDiffeomorphOn.coe_toDiffeomorph_apply {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V)
    (z : (⟨U, h.isOpen_left⟩ : TopologicalSpace.Opens ℂ)) :
    (h.toDiffeomorph z : ℂ) = f z.val := rfl

@[simp]
lemma IsHarmonicDiffeomorphOn.toDiffeomorph_symm_apply {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V)
    (w : (⟨V, h.isOpen_right⟩ : TopologicalSpace.Opens ℂ)) :
    h.toDiffeomorph.symm w =
        ⟨Function.invFunOn f U w.val, h.bijOn.surjOn.mapsTo_invFunOn w.property⟩ := rfl

lemma IsHarmonicDiffeomorphOn.coe_toDiffeomorph_symm_apply {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHarmonicDiffeomorphOn f U V)
    (w : (⟨V, h.isOpen_right⟩ : TopologicalSpace.Opens ℂ)) :
    (h.toDiffeomorph.symm w : ℂ) = Function.invFunOn f U w.val := rfl

/-- Postcomposing a planar harmonic diffeomorphism `f` on `(U, V)` with an invertible planar
real-linear operator `planarRealLinear α β` (`‖α‖^2 - ‖β‖^2 ≠ 0`) yields a planar harmonic
diffeomorphism onto `planarRealLinear α β '' V`. -/
theorem isHarmonicDiffeomorphOn_planarRealLinear_comp {α β : ℂ} (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0)
    {f : ℂ → ℂ} {U V : Set ℂ} (hf : IsHarmonicDiffeomorphOn f U V) :
    IsHarmonicDiffeomorphOn (fun z ↦ planarRealLinear α β (f z)) U
      (planarRealLinear α β '' V) := by
  let e := planarRealLinearEquiv α β h
  have hV_open : IsOpen (planarRealLinear α β '' V) := e.toHomeomorph.isOpenMap V hf.isOpen_right
  have hbij_e : Set.BijOn (planarRealLinear α β) V (planarRealLinear α β '' V) :=
    e.injective.injOn.bijOn_image
  exact isHarmonicDiffeomorphOn_of_bijOn hf.isOpen_left hV_open
    (harmonicOnNhd_planarRealLinear_comp α β hf.harmonicOnNhd) (hbij_e.comp hf.bijOn)

/-- Subtracting a constant `c : ℂ` from a planar harmonic diffeomorphism on `(U, V)` yields a
planar harmonic diffeomorphism onto `(fun w ↦ w - c) '' V`. -/
theorem isHarmonicDiffeomorphOn_sub_const {f : ℂ → ℂ} {U V : Set ℂ}
    (hf : IsHarmonicDiffeomorphOn f U V) (c : ℂ) :
    IsHarmonicDiffeomorphOn (fun z ↦ f z - c) U ((fun w ↦ w - c) '' V) := by
  have hV_open : IsOpen ((fun w ↦ w - c) '' V) :=
    (Homeomorph.subRight c).isOpenMap V hf.isOpen_right
  have hbij_sub : Set.BijOn (fun w ↦ w - c) V ((fun w ↦ w - c) '' V) :=
    (sub_left_injective (b := c)).injOn.bijOn_image
  exact isHarmonicDiffeomorphOn_of_bijOn hf.isOpen_left hV_open
    (hf.harmonicOnNhd.sub (harmonicOnNhd_const c)) (hbij_sub.comp hf.bijOn)

/-- Positive witness: the identity map is a planar harmonic diffeomorphism from any open set `U`
onto itself. -/
theorem isHarmonicDiffeomorphOn_id {U : Set ℂ} (hU : IsOpen U) :
    IsHarmonicDiffeomorphOn id U U :=
  isHarmonicDiffeomorphOn_of_bijOn hU hU
    (fun _ _ ↦ _root_.AnalyticAt.harmonicAt analyticAt_id) (bijOn_id U)

/-- Negative witness: `z ↦ z ^ 2` is not a planar harmonic diffeomorphism from `univ` onto
`univ`. -/
theorem not_isHarmonicDiffeomorphOn_sq_univ :
    ¬ IsHarmonicDiffeomorphOn (fun z : ℂ ↦ z ^ 2) univ univ := by
  intro h
  have hJ := h.complexJacobian_ne_zero (mem_univ (0 : ℂ))
  rw [complexJacobian_apply, planarWirtingerDeriv_pow, planarWirtingerDerivBar_pow] at hJ
  norm_num at hJ

end HarmonicDiffeomorph

end Complex
