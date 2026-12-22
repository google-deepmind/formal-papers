module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GammaPairBounds
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Contour.Residue.SimplePole
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Simple-Pole Meromorphicity and Residues for Complex Gamma Pairs

This module establishes simple-pole meromorphicity, off-pole analyticity, and exact residue
formulas for `Complex.complexPairGamma` and `Complex.complexPairGammaPos`, under standard Lean
axioms.

## Main Results

* `Complex.meromorphicAt_complexPairGamma_sub`: everywhere meromorphicity of
  `z ↦ complexPairGamma (a - z) n`.
* `Complex.analyticAt_complexPairGammaPos_sub` and `Complex.analyticAt_complexPairGammaPos_add`:
  holomorphicity of `z ↦ complexPairGammaPos (a ∓ z) n` off the pole lattice.
* `Complex.tendsto_sub_mul_complexPairGammaPos_sub`,
  `Complex.meromorphicAt_complexPairGammaPos_sub_pole`,
  `Complex.meromorphicAt_complexPairGammaPos_sub`, and
  `Complex.residue_complexPairGammaPos_sub_pole`: simple-pole meromorphicity and exact residue
  `2 * I * (-1)^mt / (mt! * m!)` of `z ↦ complexPairGammaPos (a - z) (m - mt)` at
  `z₀ = a - (m + mt) * I`.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Topology Set

private lemma one_le_abs_sub_of_ne {k m : ℕ} (h : m ≠ k) :
    (1 : ℤ) ≤ |(k : ℤ) - (m : ℤ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [abs_of_pos (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- `z ↦ complexPairGamma (a - z) n` is meromorphic at every `z₀ : ℂ`. -/
theorem meromorphicAt_complexPairGamma_sub (a : ℂ) (n : ℤ) (z₀ : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ complexPairGamma (a - z) n) z₀ := by
  have hfn : (fun z : ℂ ↦ complexPairGamma (a - z) n) =
      (fun z ↦ Gamma (((n : ℂ) + I * (a - z)) / 2)) *
      (fun z ↦ (Gamma (1 + ((n : ℂ) - I * (a - z)) / 2))⁻¹) := by
    ext z
    simp [complexPairGamma_apply, div_eq_mul_inv]
  rw [hfn]
  have hden : MeromorphicAt (fun z : ℂ ↦ (Gamma (1 + ((n : ℂ) - I * (a - z)) / 2))⁻¹) z₀ := by
    let g : ℂ → ℂ := fun z ↦ 1 + ((n : ℂ) - I * (a - z)) / 2
    have harg : AnalyticAt ℂ g z₀ :=
      analyticAt_const.add
        ((analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))).div
          analyticAt_const (by norm_num))
    exact ((differentiable_one_div_Gamma.analyticAt (g z₀)).comp harg).meromorphicAt
  refine MeromorphicAt.mul ?_ hden
  set f : ℂ → ℂ := fun z ↦ ((n : ℂ) + I * (a - z)) / 2
  have hf_diff : ∀ z w : ℂ, f z - f w = -(I / 2) * (z - w) := by
    intro z w; simp only [f]; ring
  by_cases hne : ∀ k : ℕ, f z₀ ≠ -(k : ℂ)
  · have harg : AnalyticAt ℂ f z₀ :=
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))).div
        analyticAt_const (by norm_num)
    exact ((analyticAt_Gamma hne).comp harg).meromorphicAt
  · push Not at hne
    obtain ⟨k, hk⟩ := hne
    have hlim : Tendsto (fun z : ℂ ↦ (z - z₀) * Gamma (f z)) (𝓝[≠] z₀)
        (𝓝 (2 * I * ((-1 : ℂ) ^ k / (k.factorial : ℂ)))) := by
      have hrew : ∀ z : ℂ, (z - z₀) * Gamma (f z) =
          (2 * I) * ((f z - (-(k : ℂ))) * Gamma (f z)) := by
        intro z
        rw [← hk, hf_diff]
        have hI : 2 * I * -(I / 2) = 1 := by linear_combination -I_sq
        calc (z - z₀) * Gamma (f z) = (2 * I * -(I / 2)) * ((z - z₀) * Gamma (f z)) := by
              rw [hI, one_mul]
          _ = 2 * I * (-(I / 2) * (z - z₀) * Gamma (f z)) := by ring
      simp_rw [hrew]
      have hf_tend : Tendsto f (𝓝[≠] z₀) (𝓝[≠] (-(k : ℂ))) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · rw [← hk]
          have hc : Continuous f := by fun_prop
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          intro hfz
          have hsub : f z - f z₀ = 0 := by rw [hfz, hk, sub_self]
          rw [hf_diff] at hsub
          have hc_ne : -(I / 2) ≠ 0 := by simp [I_ne_zero]
          exact hz (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hc_ne))
      exact (((tendsto_add_natCast_mul_Gamma k).congr fun w ↦ by
        rw [← sub_neg_eq_add]).comp hf_tend).const_mul (2 * I)
    apply TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul _ hlim
    have hmem : Metric.ball z₀ 1 \ {z₀} ∈ 𝓝[≠] z₀ :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds _ one_pos) _
    filter_upwards [hmem] with z hz
    have harg : DifferentiableAt ℂ f z := by fun_prop
    refine (differentiableAt_Gamma (f z) ?_).comp z harg
    intro m hm
    have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have hne_z : z ≠ z₀ := by simpa [Set.mem_singleton_iff] using hz.2
    have hmk : m ≠ k := by
      intro h
      have h0 : f z - f z₀ = 0 := by rw [hm, hk, h, sub_self]
      rw [hf_diff] at h0
      exact hne_z (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by simp [I_ne_zero])))
    have hnorm : ‖f z - f z₀‖ = ‖z - z₀‖ / 2 := by
      rw [hf_diff, norm_mul, norm_neg, norm_div, norm_I, norm_ofNat]; ring
    have hnorm2 : ‖f z - f z₀‖ = |(k : ℝ) - (m : ℝ)| := by
      rw [hm, hk, sub_neg_eq_add, show -(m : ℂ) + (k : ℂ) = (((k : ℝ) - (m : ℝ) : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_eq_abs]
    have hge : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
      exact_mod_cast one_le_abs_sub_of_ne hmk
    linarith

/-- `z ↦ complexPairGammaPos (a - z) n` is analytic at every `z₀` outside the pole set
`{a - (m + mt) * I | m, mt : ℕ, m - mt = n}`. -/
theorem analyticAt_complexPairGammaPos_sub (a : ℂ) (n : ℤ) {z₀ : ℂ}
    (h : ∀ m mt : ℕ, (m : ℤ) - (mt : ℤ) = n → z₀ ≠ a - (((m : ℂ) + (mt : ℂ)) * I)) :
    AnalyticAt ℂ (fun z : ℂ ↦ complexPairGammaPos (a - z) n) z₀ := by
  have hfn : (fun z : ℂ ↦ complexPairGammaPos (a - z) n) =
      fun z ↦ (if n < 0 then (-1 : ℂ) ^ n else 1) *
        (Gamma ((((|n| : ℤ) : ℂ) + I * (a - z)) / 2) *
          (Gamma (1 + ((((|n| : ℤ) : ℂ) - I * (a - z)) / 2)))⁻¹) := by
    ext z
    rw [complexPairGammaPos_apply, complexPairGamma_apply, div_eq_mul_inv]
  rw [hfn]
  let g₁ : ℂ → ℂ := fun z ↦ ((((|n| : ℤ) : ℂ) + I * (a - z)) / 2)
  let g₂ : ℂ → ℂ := fun z ↦ 1 + ((((|n| : ℤ) : ℂ) - I * (a - z)) / 2)
  have hf1 : AnalyticAt ℂ g₁ z₀ :=
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))).div
      analyticAt_const (by norm_num)
  have hf2 : AnalyticAt ℂ g₂ z₀ :=
    analyticAt_const.add
      ((analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))).div
        analyticAt_const (by norm_num))
  have hne : ∀ k : ℕ, g₁ z₀ ≠ -(k : ℂ) := by
    intro k hk
    have hz₀ : z₀ = a - ((((|n| : ℤ) : ℂ) + 2 * (k : ℂ)) * I) := by
      have h1 : I * (a - z₀) = -(((|n| : ℤ) : ℂ) + 2 * (k : ℂ)) := by
        simp only [g₁] at hk; linear_combination 2 * hk
      have h2 : a - z₀ = ((((|n| : ℤ) : ℂ) + 2 * (k : ℂ)) * I) := by
        calc a - z₀ = (-I) * (I * (a - z₀)) := by linear_combination (a - z₀) * I_sq
          _ = (-I) * -(((|n| : ℤ) : ℂ) + 2 * (k : ℂ)) := by rw [h1]
          _ = ((((|n| : ℤ) : ℂ) + 2 * (k : ℂ)) * I) := by ring
      linear_combination -h2
    by_cases hn : 0 ≤ n
    · set m : ℕ := Int.toNat n + k
      have hm_sub : (m : ℤ) - (k : ℤ) = n := by
        simp only [m, Nat.cast_add, Int.toNat_of_nonneg hn]; ring
      have hm_add : (m : ℂ) + (k : ℂ) = ((|n| : ℤ) : ℂ) + 2 * (k : ℂ) := by
        have hcast : ((Int.toNat n : ℕ) : ℤ) = |n| := by
          rw [abs_of_nonneg hn, Int.toNat_of_nonneg hn]
        have hcastC : ((Int.toNat n : ℕ) : ℂ) = ((|n| : ℤ) : ℂ) := by exact_mod_cast hcast
        simp only [m, Nat.cast_add, hcastC]; ring
      exact h m k hm_sub (by rw [hm_add]; exact hz₀)
    · push Not at hn
      set mt : ℕ := Int.toNat (-n) + k
      have hmt_sub : (k : ℤ) - (mt : ℤ) = n := by
        simp only [mt, Nat.cast_add, Int.toNat_of_nonneg (by omega : 0 ≤ -n)]; ring
      have hmt_add : (k : ℂ) + (mt : ℂ) = ((|n| : ℤ) : ℂ) + 2 * (k : ℂ) := by
        have hcast : ((Int.toNat (-n) : ℕ) : ℤ) = |n| := by
          rw [abs_of_neg hn, Int.toNat_of_nonneg (by omega)]
        have hcastC : ((Int.toNat (-n) : ℕ) : ℂ) = ((|n| : ℤ) : ℂ) := by exact_mod_cast hcast
        simp only [mt, Nat.cast_add, hcastC]; ring
      exact h k mt hmt_sub (by rw [hmt_add]; exact hz₀)
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (g₁ z)) z₀ := (analyticAt_Gamma hne).comp hf1
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ (Gamma (g₂ z))⁻¹) z₀ :=
    (differentiable_one_div_Gamma.analyticAt (g₂ z₀)).comp hf2
  exact analyticAt_const.mul (hnum.mul hden)

/-- `z ↦ complexPairGammaPos (a + z) n` is analytic at every `z₀` outside the pole set
`{-a + (m + mt) * I | m, mt : ℕ, m - mt = n}`. -/
theorem analyticAt_complexPairGammaPos_add (a : ℂ) (n : ℤ) {z₀ : ℂ}
    (h : ∀ m mt : ℕ, (m : ℤ) - (mt : ℤ) = n → z₀ ≠ -a + (((m : ℂ) + (mt : ℂ)) * I)) :
    AnalyticAt ℂ (fun z : ℂ ↦ complexPairGammaPos (a + z) n) z₀ := by
  have hsub : AnalyticAt ℂ (fun w : ℂ ↦ complexPairGammaPos (a - w) n) (-z₀) := by
    apply analyticAt_complexPairGammaPos_sub a n
    intro m mt hmn heq
    apply h m mt hmn
    linear_combination -heq
  have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ complexPairGammaPos (a - (-z)) n) z₀ :=
    hsub.comp (analyticAt_id.neg : AnalyticAt ℂ (fun z : ℂ ↦ -z) z₀)
  have hfn : (fun z : ℂ ↦ complexPairGammaPos (a - (-z)) n) =
      fun z : ℂ ↦ complexPairGammaPos (a + z) n := by
    ext z; rw [sub_neg_eq_add]
  rwa [hfn] at hcomp

/-- Simple-pole limit of `(z - z₀) * complexPairGammaPos (a - z) (m - mt)` at the pole
`z₀ = a - (m + mt) * I`. The residue formula is identical for `m ≥ mt` and `m < mt`. -/
theorem tendsto_sub_mul_complexPairGammaPos_sub (a : ℂ) (m mt : ℕ) :
    Tendsto
      (fun z : ℂ ↦
        (z - (a - (((m : ℂ) + (mt : ℂ)) * I))) *
          complexPairGammaPos (a - z) ((m : ℤ) - (mt : ℤ)))
      (𝓝[≠] (a - (((m : ℂ) + (mt : ℂ)) * I)))
      (𝓝 (2 * I * (-1 : ℂ) ^ mt / ((mt.factorial : ℂ) * (m.factorial : ℂ)))) := by
  set n : ℤ := (m : ℤ) - (mt : ℤ)
  set z₀ : ℂ := a - (((m : ℂ) + (mt : ℂ)) * I)
  set f : ℂ → ℂ := fun z ↦ (((|n| : ℤ) : ℂ) + I * (a - z)) / 2
  set g : ℂ → ℂ := fun z ↦ 1 + (((|n| : ℤ) : ℂ) - I * (a - z)) / 2
  have hf_diff : ∀ z : ℂ, f z - f z₀ = -(I / 2) * (z - z₀) := by
    intro z; simp only [f]; ring
  have hfn : ∀ z : ℂ, (z - z₀) * complexPairGammaPos (a - z) n =
      (if n < 0 then (-1 : ℂ) ^ n else 1) *
        (((2 * I) * ((f z - f z₀) * Gamma (f z))) * (Gamma (g z))⁻¹) := by
    intro z
    rw [complexPairGammaPos_apply, complexPairGamma_apply, div_eq_mul_inv, hf_diff]
    have hI : 2 * I * -(I / 2) = 1 := by linear_combination -I_sq
    have h1 : (z - z₀) * Gamma (f z) = (2 * I) * (-(I / 2) * (z - z₀) * Gamma (f z)) := by
      calc (z - z₀) * Gamma (f z) = (2 * I * -(I / 2)) * ((z - z₀) * Gamma (f z)) := by
            rw [hI, one_mul]
        _ = (2 * I) * (-(I / 2) * (z - z₀) * Gamma (f z)) := by ring
    change (z - z₀) * ((if n < 0 then (-1 : ℂ) ^ n else 1) * (Gamma (f z) * (Gamma (g z))⁻¹)) = _
    calc (z - z₀) * ((if n < 0 then (-1 : ℂ) ^ n else 1) * (Gamma (f z) * (Gamma (g z))⁻¹))
        = (if n < 0 then (-1 : ℂ) ^ n else 1) * (((z - z₀) * Gamma (f z)) * (Gamma (g z))⁻¹) := by
          ring
      _ = (if n < 0 then (-1 : ℂ) ^ n else 1) *
            (((2 * I) * (-(I / 2) * (z - z₀) * Gamma (f z))) * (Gamma (g z))⁻¹) := by rw [h1]
  simp_rw [hfn]
  have hf_tend : Tendsto f (𝓝[≠] z₀) (𝓝[≠] (f z₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous f := by fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro hfz
      have h0 : f z - f z₀ = 0 := by rw [hfz, sub_self]
      rw [hf_diff] at h0
      exact hz (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by simp [I_ne_zero])))
  have hg_tend : Tendsto (fun z : ℂ ↦ (Gamma (g z))⁻¹) (𝓝[≠] z₀) (𝓝 (Gamma (g z₀))⁻¹) := by
    have hc : Continuous (fun z : ℂ ↦ (Gamma (g z))⁻¹) :=
      differentiable_one_div_Gamma.continuous.comp (by fun_prop)
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hle : mt ≤ m
  · have hn_nonneg : 0 ≤ n := by omega
    have habs : ((|n| : ℤ) : ℂ) = (m : ℂ) - (mt : ℂ) := by
      rw [abs_of_nonneg hn_nonneg]; simp [n]
    have hf0 : f z₀ = -(mt : ℂ) := by
      simp only [f, z₀, habs]
      linear_combination (((m : ℂ) + (mt : ℂ)) / 2) * I_sq
    have hg0 : g z₀ = (m : ℂ) + 1 := by
      simp only [g, z₀, habs]
      linear_combination -(((m : ℂ) + (mt : ℂ)) / 2) * I_sq
    have hnum := (((tendsto_add_natCast_mul_Gamma mt).congr fun w ↦ by
      rw [← sub_neg_eq_add]).comp (hf0 ▸ hf_tend)).const_mul (2 * I)
    have hprod := (hnum.mul hg_tend).const_mul (if n < 0 then (-1 : ℂ) ^ n else 1)
    have hlim_eq : (if n < 0 then (-1 : ℂ) ^ n else 1) *
        ((2 * I * ((-1 : ℂ) ^ mt / (mt.factorial : ℂ))) * (Gamma (g z₀))⁻¹) =
        2 * I * (-1 : ℂ) ^ mt / ((mt.factorial : ℂ) * (m.factorial : ℂ)) := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hn_nonneg (not_le.mpr h)), one_mul, hg0,
        Gamma_nat_eq_factorial]
      ring
    simpa [hf0, hlim_eq] using hprod
  · push Not at hle
    have hn_neg : n < 0 := by omega
    have habs : ((|n| : ℤ) : ℂ) = (mt : ℂ) - (m : ℂ) := by
      rw [abs_of_neg hn_neg]; simp [n]
    have hf0 : f z₀ = -(m : ℂ) := by
      simp only [f, z₀, habs]
      linear_combination (((m : ℂ) + (mt : ℂ)) / 2) * I_sq
    have hg0 : g z₀ = (mt : ℂ) + 1 := by
      simp only [g, z₀, habs]
      linear_combination -(((m : ℂ) + (mt : ℂ)) / 2) * I_sq
    have hnum := (((tendsto_add_natCast_mul_Gamma m).congr fun w ↦ by
      rw [← sub_neg_eq_add]).comp (hf0 ▸ hf_tend)).const_mul (2 * I)
    have hprod := (hnum.mul hg_tend).const_mul (if n < 0 then (-1 : ℂ) ^ n else 1)
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ m = (-1 : ℂ) ^ mt := by
      have hm_zpow : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m : ℤ) := (zpow_natCast _ _).symm
      have hmt_zpow : (-1 : ℂ) ^ mt = (-1 : ℂ) ^ (mt : ℤ) := (zpow_natCast _ _).symm
      rw [hm_zpow, hmt_zpow, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have hexp : n + (m : ℤ) = 2 * (m : ℤ) - (mt : ℤ) := by simp [n]; ring
      rw [hexp, sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_neg]
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_zpow]; norm_num
    have hlim_eq : (if n < 0 then (-1 : ℂ) ^ n else 1) *
        ((2 * I * ((-1 : ℂ) ^ m / (m.factorial : ℂ))) * (Gamma (g z₀))⁻¹) =
        2 * I * (-1 : ℂ) ^ mt / ((mt.factorial : ℂ) * (m.factorial : ℂ)) := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_neg h), hg0, Gamma_nat_eq_factorial]
      calc (-1 : ℂ) ^ n * (2 * I * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) * (mt.factorial : ℂ)⁻¹)
          = 2 * I * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ m) / ((mt.factorial : ℂ) * (m.factorial : ℂ)) := by
            ring
        _ = 2 * I * (-1 : ℂ) ^ mt / ((mt.factorial : ℂ) * (m.factorial : ℂ)) := by rw [hsign]
    simpa [hf0, hlim_eq] using hprod

/-- `z ↦ complexPairGammaPos (a - z) (m - mt)` is meromorphic at the simple pole
`z₀ = a - (m + mt) * I`. -/
theorem meromorphicAt_complexPairGammaPos_sub_pole (a : ℂ) (m mt : ℕ) :
    MeromorphicAt (fun z : ℂ ↦ complexPairGammaPos (a - z) ((m : ℤ) - (mt : ℤ)))
      (a - (((m : ℂ) + (mt : ℂ)) * I)) := by
  apply TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul _
    (tendsto_sub_mul_complexPairGammaPos_sub a m mt)
  set z₀ : ℂ := a - (((m : ℂ) + (mt : ℂ)) * I)
  have hmem : Metric.ball z₀ 1 \ {z₀} ∈ 𝓝[≠] z₀ :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds _ one_pos) _
  filter_upwards [hmem] with z hz
  refine (analyticAt_complexPairGammaPos_sub a ((m : ℤ) - (mt : ℤ)) ?_).differentiableAt
  intro m' mt' hmn heq
  have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
  have hne : z ≠ z₀ := by simpa [Set.mem_singleton_iff] using hz.2
  have hdiff_ne : m' ≠ m := by
    intro h
    have hmt : mt' = mt := by omega
    exact hne (by rw [heq, h, hmt])
  have hsum_diff : ((m : ℤ) + (mt : ℤ)) - ((m' : ℤ) + (mt' : ℤ)) = 2 * ((m : ℤ) - (m' : ℤ)) := by
    omega
  have hnorm : ‖z - z₀‖ = |((m : ℝ) + (mt : ℝ)) - ((m' : ℝ) + (mt' : ℝ))| := by
    have hsub : z - z₀ = (((((m : ℝ) + (mt : ℝ)) - ((m' : ℝ) + (mt' : ℝ))) : ℝ) : ℂ) * I := by
      rw [heq]; simp only [z₀]; push_cast; ring
    rw [hsub, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hge_int : (2 : ℤ) ≤ |((m : ℤ) + (mt : ℤ)) - ((m' : ℤ) + (mt' : ℤ))| := by
    rw [hsum_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    linarith [one_le_abs_sub_of_ne hdiff_ne]
  have hge : (2 : ℝ) ≤ |((m : ℝ) + (mt : ℝ)) - ((m' : ℝ) + (mt' : ℝ))| := by
    exact_mod_cast hge_int
  linarith

/-- `z ↦ complexPairGammaPos (a - z) n` is meromorphic at every `z₀ : ℂ`. -/
theorem meromorphicAt_complexPairGammaPos_sub (a : ℂ) (n : ℤ) (z₀ : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ complexPairGammaPos (a - z) n) z₀ := by
  by_cases h : ∀ m mt : ℕ, (m : ℤ) - (mt : ℤ) = n → z₀ ≠ a - (((m : ℂ) + (mt : ℂ)) * I)
  · exact (analyticAt_complexPairGammaPos_sub a n h).meromorphicAt
  · push Not at h
    obtain ⟨m, mt, rfl, rfl⟩ := h
    exact meromorphicAt_complexPairGammaPos_sub_pole a m mt

/-- Exact residue of `z ↦ complexPairGammaPos (a - z) (m - mt)` at the simple pole
`z₀ = a - (m + mt) * I`. -/
theorem residue_complexPairGammaPos_sub_pole (a : ℂ) (m mt : ℕ) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ complexPairGammaPos (a - z) ((m : ℤ) - (mt : ℤ)))
        (a - (((m : ℂ) + (mt : ℂ)) * I)) =
      2 * I * (-1 : ℂ) ^ mt / ((mt.factorial : ℂ) * (m.factorial : ℂ)) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_complexPairGammaPos_sub_pole a m mt)
    (tendsto_sub_mul_complexPairGammaPos_sub a m mt)

end Complex

end
