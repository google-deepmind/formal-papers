module

public import PaperLib.NumberTheory.LFunctions.Product
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import TauCeti.Analysis.Complex.VerticalStrip.Growth
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth

/-!
# Non-Termination of Dirichlet Series, Simple Poles at One, and Vertical-Strip Growth

Non-termination of Dirichlet coefficients (`exists_three_le_coeff_ne_zero`), simple-pole and residue
calculus at $s = 1$ (`HasAtMostSimplePoleAtOne`, `residueAtOne`), Phragmén–Lindelöf vertical-strip
polynomial growth (`hasVerticalStripGrowth_sub_one_mul_lFunction`,
`hasVerticalStripGrowth_lFunction`), and direct-product / positive iterated-power closure (`powPos`)
for `TauCeti.LFunctions.AnalyticLFunctionData`, with classical `riemannZetaData` and `dirichletData`
witnesses.

## Main declarations

* `AnalyticLFunctionData.exists_three_le_coeff_ne_zero`, `HasAtMostSimplePoleAtOne`,
  `residueAtOne`, `HasAtMostSimplePoleAtOne.residueAtOne_eq_zero_iff_analyticAt_one`,
  `HasAtMostSimplePoleAtOne.differentiable_update_sub_one_mul_lFunction`,
  `HasAtMostSimplePoleAtOne.analyticAt_sub_principalPart`,
  `HasAtMostSimplePoleAtOne.hasVerticalStripGrowth_sub_one_mul_lFunction`,
  `HasAtMostSimplePoleAtOne.hasVerticalStripGrowth_lFunction`.
* `AnalyticLFunctionData.lFunction_one`, `lFunction_legendreSplit`, `lFunction_mul_eventuallyEq`,
  `lFunction_mul_eq_toMeromorphicNFOn`, `lFunction_mul_apply_of_analyticAt`,
  `HasAtMostSimplePoleAtOne.mul_of_residueAtOne_right_eq_zero`,
  `HasAtMostSimplePoleAtOne.residueAtOne_mul_of_right_eq_zero`, `powPos`,
  `HasMeromorphicContinuation.lFunction_powPos`, `HasAtMostSimplePoleAtOne.powPos`,
  `HasAtMostSimplePoleAtOne.residueAtOne_powPos`.
* `riemannZetaData_hasAtMostSimplePoleAtOne`, `riemannZetaData_residueAtOne`,
  `dirichletData_hasAtMostSimplePoleAtOne`, `dirichletData_residueAtOne`,
  `riemannZetaData_mul_dirichletData_residueAtOne`,
  `not_hasAtMostSimplePoleAtOne_riemannZetaData_mul_self`.

## References

* Laurent Clozel, Peter Sarnak, *A universal lower bound for certain quadratic integrals of
  automorphic L-functions*, arXiv:2203.12475 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex ComplexConjugate Filter Set Topology
open PaperLib.LSeries
open scoped Real

namespace TauCeti.LFunctions

/-! ### Vertical Gamma bounds and non-termination of Dirichlet coefficients -/

private lemma multiset_map_abs_le_sum {α : Type*} (m : Multiset α) (f : α → ℝ) {x : α}
    (hx : x ∈ m) : |f x| ≤ (m.map fun y ↦ |f y|).sum :=
  Multiset.single_le_sum (fun _ h ↦ by rcases Multiset.mem_map.mp h with ⟨_, _, rfl⟩; positivity)
    (|f x|) (Multiset.mem_map_of_mem (fun y ↦ |f y|) hx)

private lemma multiset_map_abs_sum_nonneg {α : Type*} (m : Multiset α) (f : α → ℝ) :
    0 ≤ (m.map fun y ↦ |f y|).sum :=
  Multiset.sum_nonneg fun _ h ↦ by rcases Multiset.mem_map.mp h with ⟨_, _, rfl⟩; positivity

private lemma multiset_prod_norm_bounds {α : Type*} (m : Multiset α) (f : α → ℂ) (lo hi : ℝ)
    (hlo : 0 ≤ lo) (hbd : ∀ x ∈ m, lo ≤ ‖f x‖ ∧ ‖f x‖ ≤ hi) :
    lo ^ m.card ≤ ‖(m.map f).prod‖ ∧ ‖(m.map f).prod‖ ≤ hi ^ m.card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    have hx := hbd x (Multiset.mem_cons_self x m)
    have ihm := ih fun y hy ↦ hbd y (Multiset.mem_cons_of_mem hy)
    exact ⟨mul_le_mul hx.1 ihm.1 (pow_nonneg hlo _) (norm_nonneg _),
      mul_le_mul hx.2 ihm.2 (norm_nonneg _) ((norm_nonneg _).trans hx.2)⟩

private lemma rpow_add_le_const_mul {t y e : ℝ} (ht : 4 ≤ |t|) (hy : |y| ≤ |t| / 2) :
    (2 : ℝ) ^ (-|e|) * |t| ^ e ≤ |t + y| ^ e ∧ |t + y| ^ e ≤ (2 : ℝ) ^ (|e|) * |t| ^ e := by
  have htpos : 0 < |t| := by linarith
  have hlo : (1 / 2 : ℝ) * |t| ≤ |t + y| := by
    have := abs_sub_abs_le_abs_sub t (-y); rw [sub_neg_eq_add, abs_neg] at this; linarith
  have hhi : |t + y| ≤ 2 * |t| := (abs_add_le t y).trans (by linarith)
  have hpos : 0 < |t + y| := by linarith
  have h12 : (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (-e) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  rcases le_or_gt 0 e with he0 | he0
  · rw [abs_of_nonneg he0]
    exact ⟨by rw [← h12, ← Real.mul_rpow (by norm_num) htpos.le]
              exact Real.rpow_le_rpow (by positivity) hlo he0,
      (Real.rpow_le_rpow hpos.le hhi he0).trans_eq (Real.mul_rpow zero_le_two htpos.le)⟩
  · rw [abs_of_neg he0, neg_neg]
    exact ⟨(Real.mul_rpow zero_le_two htpos.le).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos hpos hhi he0.le),
      (Real.rpow_le_rpow_of_nonpos (by positivity) hlo he0.le).trans_eq
        (by rw [Real.mul_rpow (by norm_num) htpos.le, h12])⟩

private lemma single_gammaR_ratio_bounds {σ mR mI g₁ g₂ t : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hG : ∀ a ∈ Icc (min (σ - mR) (1 - σ - mR) / 2) (max (σ + mR) (1 - σ + mR) / 2), ∀ b : ℝ,
      1 ≤ |b| → g₁ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) ≤ ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ∧
        ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ≤ g₂ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2))
    (hmI : 0 ≤ mI) (ht : 2 * (2 + mI) ≤ |t|) {μ : ℂ} (hzre : |μ.re| ≤ mR) (hzim : |μ.im| ≤ mI - 1) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I
    let K : ℝ := (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) * (2 : ℝ) ^ (-(1 / 2 - σ))
    Complex.Gammaℝ (s + μ) ≠ 0 ∧ Complex.Gammaℝ (1 - s + conj μ) ≠ 0 ∧
      K * (g₁ / g₂) * (2 : ℝ) ^ (-|1 / 2 - σ|) * |t| ^ (1 / 2 - σ) ≤
        ‖(Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)‖ ∧
      ‖(Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)‖ ≤
        K * (g₂ / g₁) * (2 : ℝ) ^ |1 / 2 - σ| * |t| ^ (1 / 2 - σ) := by
  intro s K; set b₁ : ℝ := (t + μ.im) / 2
  have hb₁_abs : |b₁| = |t + μ.im| / 2 := by dsimp [b₁]; rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
  have htμ_ge : 4 ≤ |t + μ.im| := by
    have := abs_sub_abs_le_abs_sub t (-μ.im); rw [sub_neg_eq_add, abs_neg] at this; linarith
  have hb₁_ge : 1 ≤ |b₁| := by rw [hb₁_abs]; linarith
  have hz1_eq : (s + μ) / 2 = (((σ + μ.re) / 2 : ℝ) : ℂ) + (b₁ : ℂ) * I := by
    apply Complex.ext <;> simp [s, b₁, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hz2_eq : (1 - s + conj μ) / 2 = (((1 - σ + μ.re) / 2 : ℝ) : ℂ) + ((-b₁ : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [s, b₁, Complex.div_ofNat_re]
    · simp only [s, b₁, Complex.div_ofNat_im, add_im, sub_im, one_im, conj_im, ofReal_re,
        ofReal_im, mul_im, I_re, I_im]; ring
  have hB1 := hG ((σ + μ.re) / 2) ⟨div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (by linarith [neg_abs_le μ.re])) zero_le_two,
    div_le_div_of_nonneg_right
      ((by linarith [le_abs_self μ.re] : σ + μ.re ≤ σ + mR).trans (le_max_left _ _)) zero_le_two⟩
    b₁ hb₁_ge
  have hB2 := hG ((1 - σ + μ.re) / 2) ⟨div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (by linarith [neg_abs_le μ.re])) zero_le_two,
    div_le_div_of_nonneg_right
      ((by linarith [le_abs_self μ.re] : 1 - σ + μ.re ≤ 1 - σ + mR).trans (le_max_right _ _))
      zero_le_two⟩ (-b₁) (by rwa [abs_neg])
  rw [← hz1_eq] at hB1; rw [← hz2_eq, abs_neg] at hB2
  have hneG : ∀ {z : ℂ} {a : ℝ}, g₁ * |b₁| ^ (a - 1 / 2) * Real.exp (-π * |b₁| / 2) ≤
      ‖Complex.Gamma z‖ → Complex.Gamma z ≠ 0 := fun {z a} h h0 ↦ by
    rw [h0, norm_zero] at h
    linarith [show 0 < g₁ * |b₁| ^ (a - 1 / 2) * Real.exp (-π * |b₁| / 2) by positivity]
  have hneR : ∀ z : ℂ, Complex.Gamma (z / 2) ≠ 0 → Complex.Gammaℝ z ≠ 0 := fun z hz ↦ by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) hz
  have hnorm_split : ‖(Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)‖ =
      (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) *
        (‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖) := by
    have hp : ‖((Real.pi : ℂ) ^ (-(s + μ) / 2))⁻¹ * (Real.pi : ℂ) ^ (-(1 - s + conj μ) / 2)‖ =
        (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) := by
      rw [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
      congr 1; simp only [s, Complex.div_ofNat_re, neg_div, neg_re, add_re, sub_re, one_re,
        conj_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; ring
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_inv,
      show ((Real.pi : ℂ) ^ (-(s + μ) / 2))⁻¹ * (Complex.Gamma ((s + μ) / 2))⁻¹ *
          ((Real.pi : ℂ) ^ (-(1 - s + conj μ) / 2) * Complex.Gamma ((1 - s + conj μ) / 2)) =
        (((Real.pi : ℂ) ^ (-(s + μ) / 2))⁻¹ * (Real.pi : ℂ) ^ (-(1 - s + conj μ) / 2)) *
          (Complex.Gamma ((1 - s + conj μ) / 2) / Complex.Gamma ((s + μ) / 2)) by ring,
      norm_mul, hp, norm_div]
  have hpow_b : |b₁| ^ ((1 - σ + μ.re) / 2 - 1 / 2) / |b₁| ^ ((σ + μ.re) / 2 - 1 / 2) =
      (2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ) := by
    rw [← Real.rpow_sub (by linarith : 0 < |b₁|),
      show (1 - σ + μ.re) / 2 - 1 / 2 - ((σ + μ.re) / 2 - 1 / 2) = 1 / 2 - σ by ring, hb₁_abs,
      div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two, mul_comm]
  have hpow := rpow_add_le_const_mul (by linarith) (show |μ.im| ≤ |t| / 2 by linarith)
    (e := 1 / 2 - σ)
  have hq_lo : (g₁ / g₂) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ)) ≤
      ‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖ := by
    rw [show (g₁ / g₂) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ)) =
      (g₁ * |b₁| ^ ((1 - σ + μ.re) / 2 - 1 / 2) * Real.exp (-π * |b₁| / 2)) /
        (g₂ * |b₁| ^ ((σ + μ.re) / 2 - 1 / 2) * Real.exp (-π * |b₁| / 2)) by
      rw [← hpow_b]; field_simp]
    exact div_le_div₀ (by positivity) hB2.1 (norm_pos_iff.mpr (hneG hB1.1)) hB1.2
  have hq_hi : ‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖ ≤
      (g₂ / g₁) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ)) :=
    (div_le_div₀ (by positivity) hB2.2 (by positivity) hB1.1).trans_eq <| by
      rw [← hpow_b]; field_simp
  rw [hnorm_split]; refine ⟨hneR _ (hneG hB1.1), hneR _ (hneG hB2.1), ?_, ?_⟩
  · refine (le_of_eq (by ring : K * (g₁ / g₂) * (2 : ℝ) ^ (-|1 / 2 - σ|) * |t| ^ (1 / 2 - σ) =
        K * (g₁ / g₂) * ((2 : ℝ) ^ (-|1 / 2 - σ|) * |t| ^ (1 / 2 - σ)))).trans <|
      (mul_le_mul_of_nonneg_left hpow.1 (by dsimp [K]; positivity)).trans <|
      (le_of_eq (by dsimp [K]; ring)).trans (mul_le_mul_of_nonneg_left hq_lo (by positivity))
  · refine (mul_le_mul_of_nonneg_left hq_hi (by positivity)).trans <|
      (le_of_eq (by dsimp [K]; ring : _ = K * (g₂ / g₁) * |t + μ.im| ^ (1 / 2 - σ))).trans <|
      (mul_le_mul_of_nonneg_left hpow.2 (by dsimp [K]; positivity)).trans_eq (by ring)

private lemma exists_vertical_gammaFactor_ratio_line_bounds (d : AnalyticLFunctionData) (σ : ℝ) :
    ∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 4 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      d.gammaFactor s ≠ 0 ∧ d.dual.gammaFactor (1 - s) ≠ 0 ∧
      c₁ * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) ≤
        ‖d.invGammaFactor s * d.dual.gammaFactor (1 - s)‖ ∧
      ‖d.invGammaFactor s * d.dual.gammaFactor (1 - s)‖ ≤
        c₂ * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) := by
  let e := d.legendreSplit
  let mR : ℝ := (e.gammaR.map fun μ ↦ |μ.re|).sum + 1
  let mI : ℝ := (e.gammaR.map fun μ ↦ |μ.im|).sum + 1
  have hmI : 0 ≤ mI := add_nonneg (multiset_map_abs_sum_nonneg _ _) zero_le_one
  obtain ⟨g₁, g₂, hg₁, hg₂, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds
    (min (σ - mR) (1 - σ - mR) / 2) (max (σ + mR) (1 - σ + mR) / 2)
  let K : ℝ := (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) * (2 : ℝ) ^ (-(1 / 2 - σ))
  let p₁ : ℝ := K * (g₁ / g₂) * (2 : ℝ) ^ (-|1 / 2 - σ|)
  let p₂ : ℝ := K * (g₂ / g₁) * (2 : ℝ) ^ (|1 / 2 - σ|)
  refine ⟨p₁ ^ e.gammaR.card, p₂ ^ e.gammaR.card, 2 * (2 + mI), by dsimp [p₁, K]; positivity,
    by dsimp [p₂, K]; positivity, by linarith, fun t ht ↦ ?_⟩
  intro s
  have hR := fun μ (hμ : μ ∈ e.gammaR) ↦ single_gammaR_ratio_bounds hg₁ hg₂ hG hmI ht
    ((multiset_map_abs_le_sum e.gammaR Complex.re hμ).trans (by dsimp [mR]; linarith))
    ((multiset_map_abs_le_sum e.gammaR Complex.im hμ).trans (by dsimp [mI]; linarith))
  have hgam_s : d.gammaFactor s ≠ 0 := by
    rw [← d.gammaFactor_legendreSplit s, AnalyticLFunctionData.gammaFactor_def]
    simp only [AnalyticLFunctionData.legendreSplit_gammaC, Multiset.map_zero, Multiset.prod_zero,
      mul_one]
    exact Multiset.prod_ne_zero fun hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨μ, hμ, h0⟩; exact (hR μ hμ).1 h0
  have hgam_d : d.dual.gammaFactor (1 - s) ≠ 0 := by
    rw [← d.dual.gammaFactor_legendreSplit (1 - s), ← d.dual_legendreSplit,
      AnalyticLFunctionData.gammaFactor_def]
    simp only [AnalyticLFunctionData.dual_gammaR, AnalyticLFunctionData.dual_gammaC,
      AnalyticLFunctionData.legendreSplit_gammaC, Multiset.map_zero, Multiset.prod_zero, mul_one,
      Multiset.map_map]
    exact Multiset.prod_ne_zero fun hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨μ, hμ, h0⟩; exact (hR μ hμ).2.1 h0
  have hprod_eq : d.invGammaFactor s * d.dual.gammaFactor (1 - s) =
      (e.gammaR.map fun μ ↦ (Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)).prod := by
    rw [← d.invGammaFactor_legendreSplit s, ← d.dual.gammaFactor_legendreSplit (1 - s),
      ← d.dual_legendreSplit, AnalyticLFunctionData.invGammaFactor_eq_prod,
      AnalyticLFunctionData.gammaFactor_def]
    simp only [AnalyticLFunctionData.dual_gammaR, AnalyticLFunctionData.dual_gammaC,
      AnalyticLFunctionData.legendreSplit_gammaC, Multiset.map_zero, Multiset.prod_zero, mul_one,
      Multiset.map_map, Function.comp_def, ← Multiset.prod_map_mul]; rfl
  have hcard : (d.degree : ℝ) = e.gammaR.card := by
    have := d.degree_legendreSplit
    rw [AnalyticLFunctionData.degree_def, AnalyticLFunctionData.legendreSplit_gammaC,
      Multiset.card_zero, mul_zero, add_zero] at this
    exact_mod_cast this.symm
  have hbd := multiset_prod_norm_bounds e.gammaR
    (fun μ ↦ (Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ))
    (p₁ * |t| ^ (1 / 2 - σ)) (p₂ * |t| ^ (1 / 2 - σ))
    (by dsimp [p₁, K]; positivity) fun μ hμ ↦ (hR μ hμ).2.2
  have hpow_c : ∀ c : ℝ, (c * |t| ^ (1 / 2 - σ)) ^ e.gammaR.card =
      c ^ e.gammaR.card * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) := fun c ↦ by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (abs_nonneg _), hcard]
    congr 1; congr 1; ring
  rw [hpow_c, hpow_c, ← hprod_eq] at hbd; exact ⟨hgam_s, hgam_d, hbd.1, hbd.2⟩

namespace AnalyticLFunctionData

private noncomputable def abscissaMargin (d : AnalyticLFunctionData) : ℝ :=
  (∑ p ∈ d.polarOrder.support, |p.re|) + (d.gammaR.map fun μ ↦ |μ.re|).sum +
    (d.gammaC.map fun ν ↦ |ν.re|).sum

private lemma abscissaMargin_nonneg (d : AnalyticLFunctionData) : 0 ≤ d.abscissaMargin :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (multiset_map_abs_sum_nonneg _ _)) (multiset_map_abs_sum_nonneg _ _)

private lemma abscissaMargin_dual (d : AnalyticLFunctionData) :
    d.dual.abscissaMargin = d.abscissaMargin := by
  have hsupp : d.dual.polarOrder.support =
      d.polarOrder.support.map ⟨conj, (starRingEnd ℂ).injective⟩ := by
    ext p; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff,
      dual_polarOrder_apply]
    exact ⟨fun h ↦ ⟨conj p, by simpa using h, by simp⟩, by rintro ⟨q, hq, rfl⟩; simpa using hq⟩
  simp [abscissaMargin, hsupp, dual_gammaR, dual_gammaC, Multiset.map_map]

private lemma pole_gamma_abscissa_free (d : AnalyticLFunctionData) {z : ℂ}
    (hz : d.abscissaMargin + 1 < z.re) : d.polarOrder z = 0 ∧ d.gammaFactor z ≠ 0 := by
  have hmR := multiset_map_abs_sum_nonneg d.gammaR Complex.re
  have hmC := multiset_map_abs_sum_nonneg d.gammaC Complex.re
  have hmP : 0 ≤ ∑ p ∈ d.polarOrder.support, |p.re| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp [abscissaMargin] at hz
  refine ⟨by
    by_contra hne
    linarith [Finset.single_le_sum (f := fun p : ℂ ↦ |p.re|) (fun _ _ ↦ abs_nonneg _)
      (Finsupp.mem_support_iff.mpr hne), le_abs_self z.re], ?_⟩
  rw [gammaFactor_def, mul_ne_zero_iff]
  refine ⟨Multiset.prod_ne_zero fun hx ↦ ?_, Multiset.prod_ne_zero fun hx ↦ ?_⟩
  · rcases Multiset.mem_map.mp hx with ⟨μ, hμ, h0⟩
    refine Complex.Gammaℝ_ne_zero_of_re_pos ?_ h0
    have := multiset_map_abs_le_sum d.gammaR Complex.re hμ
    simp only [add_re]; linarith [neg_abs_le μ.re]
  · rcases Multiset.mem_map.mp hx with ⟨ν, hν, h0⟩
    obtain ⟨n, hn⟩ := (Complex.Gammaℂ_eq_zero_iff (z + ν)).mp h0
    have hre := congrArg Complex.re hn
    have := multiset_map_abs_le_sum d.gammaC Complex.re hν
    simp only [add_re, neg_re, natCast_re] at hre
    linarith [neg_abs_le ν.re, Nat.cast_nonneg (α := ℝ) n]

private lemma norm_lFunction_fe {d : AnalyticLFunctionData} (hM : d.HasMeromorphicContinuation)
    (hF : d.HasFunctionalEquation) {s : ℂ} (hp : d.polarOrder s = 0)
    (hγ : d.dual.gammaFactor (1 - s) ≠ 0) :
    ‖lFunction d s‖ = (d.conductor : ℝ) ^ (1 / 2 - s.re) *
      ‖d.invGammaFactor s * d.dual.gammaFactor (1 - s)‖ * ‖lFunction d.dual (1 - s)‖ := by
  have hN : ‖((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s)‖ = (d.conductor : ℝ) ^ (1 / 2 - s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (Nat.cast_pos.mpr d.conductor.pos)]; congr 1; simp
  rw [PaperLib.LSeries.HasFunctionalEquation.lFunction_eq_mul_dual_lFunction_one_sub hF hM hp hγ,
    show d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) * d.invGammaFactor s *
        d.dual.gammaFactor (1 - s) * lFunction d.dual (1 - s) =
      d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
        (d.invGammaFactor s * d.dual.gammaFactor (1 - s)) * lFunction d.dual (1 - s) by ring,
    norm_mul, norm_mul, norm_mul, hF.norm_rootNumber, one_mul, hN]

private lemma lFunction_eq_one_add_cpow_of_forall_three_le {d : AnalyticLFunctionData}
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hzero : ∀ n : ℕ, 3 ≤ n → d.coeff n = 0) (s : ℂ) :
    lFunction d s = 1 + d.coeff 2 * (2 : ℂ) ^ (-s) := by
  let G : ℂ → ℂ := fun z ↦ 1 + d.coeff 2 * (2 : ℂ) ^ (-z)
  have hG_an : AnalyticOnNhd ℂ G Set.univ := fun _ _ ↦ by
    have h2 : (2 : ℂ) ∈ slitPlane := by norm_num
    fun_prop (disch := exact Or.inl h2)
  have hL_eq : ∀ z : ℂ, LSeries d.coeff z = G z := fun z ↦ by
    have hfin : ∀ n ∉ Finset.range 3, LSeries.term d.coeff z n = 0 := fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [LSeries.term_of_ne_zero (by omega), hzero n hn, zero_div]
    rw [LSeries, tsum_eq_sum hfin, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [G, LSeries.term_zero, LSeries.term_of_ne_zero, hD.coeff_one, Complex.cpow_neg,
      div_eq_mul_inv]
  let σ₁ : ℝ := 2 + d.abscissaMargin
  have hagree : ∀ z : ℂ, σ₁ < z.re → lFunction d z = G z := fun z hz ↦ by
    obtain ⟨hp, hγ⟩ := pole_gamma_abscissa_free d (z := z) (by dsimp [σ₁] at hz; linarith)
    rw [PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries hD hM
      (by linarith [d.abscissaMargin_nonneg]) hp hγ, hL_eq z]
  have hev : lFunction d =ᶠ[𝓝[≠] ((σ₁ + 1 : ℝ) : ℂ)] G :=
    (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp)) hagree).filter_mono nhdsWithin_le_nhds
  exact (meromorphicNFOn_lFunction d).eqOn_of_isPreconnected hG_an.meromorphicNFOn
    isPreconnected_univ (Set.mem_univ ((σ₁ + 1 : ℝ) : ℂ)) hev (Set.mem_univ s)

/-- **Non-termination of Dirichlet coefficients**: any `AnalyticLFunctionData` satisfying
`HasDirichletAgreement`, `HasMeromorphicContinuation`, and `HasFunctionalEquation` satisfies
`∃ n ≥ 3, d.coeff n ≠ 0`. -/
theorem exists_three_le_coeff_ne_zero {d : AnalyticLFunctionData}
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hF : d.HasFunctionalEquation) : ∃ n : ℕ, 3 ≤ n ∧ d.coeff n ≠ 0 := by
  by_contra hno; push Not at hno
  have hL := lFunction_eq_one_add_cpow_of_forall_three_le hD hM hno
  have hLd : ∀ w : ℂ, lFunction d.dual w = 1 + conj (d.coeff 2) * (2 : ℂ) ^ (-w) := fun w ↦ by
    simpa [dual_coeff] using lFunction_eq_one_add_cpow_of_forall_three_le hD.dual hM.dual
      (fun n hn ↦ by simp [dual_coeff, hno n hn]) w
  obtain ⟨k, hk2, hk_small⟩ : ∃ k : ℕ, 2 ≤ k ∧ ‖d.coeff 2‖ * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ ‖d.coeff 2‖ * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul ‖d.coeff 2‖
    exact ((hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
      (eventually_ge_atTop 2)).exists.imp fun k ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  let σ : ℝ := k
  have hσ2 : 2 ≤ σ := by dsimp [σ]; exact_mod_cast hk2
  have hσ_small : ‖d.coeff 2‖ * (2 : ℝ) ^ (-σ) ≤ 1 / 2 := by
    rwa [show (2 : ℝ) ^ (-σ) = (1 / 2 : ℝ) ^ k by
      dsimp [σ]; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]]
  obtain ⟨c₁, _, T₀, hc₁, _, _, hgam⟩ := exists_vertical_gammaFactor_ratio_line_bounds d (1 - σ)
  let T_pol : ℝ := (∑ p ∈ d.polarOrder.support, |p.im|) + 1
  let C_N : ℝ := (d.conductor : ℝ) ^ (σ - 1 / 2)
  have hC_N : 0 < C_N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.conductor.pos) _
  have hdeg_pos : 0 < (d.degree : ℝ) * (σ - 1 / 2) :=
    mul_pos (by exact_mod_cast hD.degree_pos) (by linarith)
  have hgrow : Tendsto
      (fun t : ℝ ↦ C_N * c₁ * |t| ^ ((d.degree : ℝ) * (σ - 1 / 2)) * (1 / 2)) atTop atTop :=
    ((tendsto_rpow_atTop hdeg_pos).comp tendsto_abs_atTop_atTop).const_mul_atTop
      (by positivity) |>.atTop_mul_const (by norm_num)
  let B : ℝ := 1 + ‖d.coeff 2‖ * (2 : ℝ) ^ (σ - 1)
  obtain ⟨t, htB, htT⟩ :=
    ((hgrow.eventually_gt_atTop B).and (eventually_ge_atTop (max T₀ T_pol))).exists
  set s : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
  have hsre : s.re = 1 - σ := by simp [s]
  have ht0 : 0 ≤ t := by linarith [(le_max_left T₀ T_pol).trans htT]
  have hp : d.polarOrder s = 0 := by
    by_contra hne
    have hle : |s.im| ≤ T_pol - 1 := by
      dsimp [T_pol]; linarith [Finset.single_le_sum (f := fun p : ℂ ↦ |p.im|)
        (fun _ _ ↦ abs_nonneg _) (Finsupp.mem_support_iff.mpr hne)]
    rw [show s.im = t by simp [s], abs_of_nonneg ht0] at hle
    linarith [(le_max_right T₀ T_pol).trans htT]
  have hgam_s := hgam t (by rw [abs_of_nonneg ht0]; exact (le_max_left T₀ T_pol).trans htT)
  have hdual_lo : (1 / 2 : ℝ) ≤ ‖lFunction d.dual (1 - s)‖ := by
    rw [hLd]
    have h2 : ‖conj (d.coeff 2) * (2 : ℂ) ^ (-(1 - s))‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_conj, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, show (-(1 - s)).re = -σ by simp [hsre]]
      exact hσ_small
    have := norm_sub_norm_le (1 : ℂ) (-(conj (d.coeff 2) * (2 : ℂ) ^ (-(1 - s))))
    simp only [norm_one, sub_neg_eq_add, norm_neg] at this; linarith
  have hL_hi : ‖lFunction d s‖ ≤ B := by
    rw [hL]; refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, show (-s).re = σ - 1 by simp [hsre]]
  have hL_lo : C_N * c₁ * |t| ^ ((d.degree : ℝ) * (σ - 1 / 2)) * (1 / 2) ≤ ‖lFunction d s‖ := by
    rw [norm_lFunction_fe hM hF hp hgam_s.2.1,
      show (d.conductor : ℝ) ^ (1 / 2 - s.re) = C_N by dsimp [C_N]; congr 1; rw [hsre]; ring]
    have hgm := hgam_s.2.2.1; rw [show 1 / 2 - (1 - σ) = σ - 1 / 2 by ring] at hgm
    exact (le_of_eq (by ring : C_N * c₁ * |t| ^ ((d.degree : ℝ) * (σ - 1 / 2)) * (1 / 2) =
      C_N * (c₁ * |t| ^ ((d.degree : ℝ) * (σ - 1 / 2))) * (1 / 2))).trans (by gcongr)
  linarith

/-! ### At-most-simple pole at $s = 1$, canonical residue, and vertical-strip growth -/

/-- An uncompleted $L$-function `d.lFunction` has **at most a simple pole at $s = 1$** if it is
analytic on `ℂ \ {1}` and has meromorphic order at least `-1` at `1`. -/
def HasAtMostSimplePoleAtOne (d : AnalyticLFunctionData) : Prop :=
  (∀ p : ℂ, p ≠ 1 → AnalyticAt ℂ (lFunction d) p) ∧ -1 ≤ meromorphicOrderAt (lFunction d) 1

/-- Definitional expansion of `AnalyticLFunctionData.HasAtMostSimplePoleAtOne`. -/
theorem hasAtMostSimplePoleAtOne_def (d : AnalyticLFunctionData) :
    d.HasAtMostSimplePoleAtOne =
      ((∀ p : ℂ, p ≠ 1 → AnalyticAt ℂ (lFunction d) p) ∧
        -1 ≤ meromorphicOrderAt (lFunction d) 1) := rfl

@[grind =] theorem hasAtMostSimplePoleAtOne_iff (d : AnalyticLFunctionData) :
    d.HasAtMostSimplePoleAtOne ↔
      (∀ p : ℂ, p ≠ 1 → AnalyticAt ℂ (lFunction d) p) ∧ -1 ≤ meromorphicOrderAt (lFunction d) 1 :=
  Iff.rfl

/-- Off-zero equivalence preserves `HasAtMostSimplePoleAtOne`. -/
theorem EqOffZero.hasAtMostSimplePoleAtOne_iff {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    d.HasAtMostSimplePoleAtOne ↔ e.HasAtMostSimplePoleAtOne := by
  rw [hasAtMostSimplePoleAtOne_def, hasAtMostSimplePoleAtOne_def,
    PaperLib.LSeries.EqOffZero.lFunction_eq h]

@[simp, grind =] theorem hasAtMostSimplePoleAtOne_dual_iff (d : AnalyticLFunctionData) :
    d.dual.HasAtMostSimplePoleAtOne ↔ d.HasAtMostSimplePoleAtOne := by
  have aux : ∀ e : AnalyticLFunctionData, e.HasAtMostSimplePoleAtOne →
      e.dual.HasAtMostSimplePoleAtOne := fun e ⟨ha, ho⟩ ↦ by
    have hfn : lFunction e.dual = conj ∘ lFunction e ∘ conj := funext (dual_lFunction e)
    refine ⟨fun p hp ↦ hfn ▸ TauCeti.analyticAt_conj_conj_iff.mpr
      (ha (conj p) fun hc ↦ hp (by simpa using congrArg conj hc)), ?_⟩
    rw [hfn, show (1 : ℂ) = conj 1 from (map_one _).symm, TauCeti.meromorphicOrderAt_conj_conj]
    simpa only [map_one] using ho
  exact ⟨fun h ↦ by simpa using aux d.dual h, aux d⟩

/-- Any meromorphically continued record with `d.polarOrder = 0` has `HasAtMostSimplePoleAtOne`. -/
theorem HasMeromorphicContinuation.hasAtMostSimplePoleAtOne_of_polarOrder_eq_zero
    {d : AnalyticLFunctionData} (hM : d.HasMeromorphicContinuation) (hp : d.polarOrder = 0) :
    d.HasAtMostSimplePoleAtOne := by
  have ha : ∀ p : ℂ, AnalyticAt ℂ (lFunction d) p := fun p ↦
    PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM
      (by simp [hp])
  exact ⟨fun p _ ↦ ha p, (by decide : (-1 : WithTop ℤ) ≤ 0).trans (ha 1).meromorphicOrderAt_nonneg⟩

/-- **Canonical residue at $s = 1$** of the uncompleted $L$-function `d.lFunction`. -/
noncomputable def residueAtOne (d : AnalyticLFunctionData) : ℂ :=
  TauCeti.Contour.residue (lFunction d) 1

/-- Definitional expansion of `AnalyticLFunctionData.residueAtOne`. -/
theorem residueAtOne_def (d : AnalyticLFunctionData) :
    d.residueAtOne = TauCeti.Contour.residue (lFunction d) 1 := rfl

/-- Off-zero equivalence preserves `residueAtOne`. -/
theorem EqOffZero.residueAtOne_eq {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    d.residueAtOne = e.residueAtOne := by
  rw [residueAtOne_def, residueAtOne_def, PaperLib.LSeries.EqOffZero.lFunction_eq h]

/-- If `d.lFunction` is analytic at `1`, then `d.residueAtOne = 0`. -/
theorem residueAtOne_eq_zero_of_analyticAt {d : AnalyticLFunctionData}
    (ha : AnalyticAt ℂ (lFunction d) 1) : d.residueAtOne = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt ha

/-- Under `HasMeromorphicContinuation`, if `d.polarOrder 1 = 0`, then `d.residueAtOne = 0`. -/
theorem HasMeromorphicContinuation.residueAtOne_eq_zero_of_polarOrder_one_eq_zero
    {d : AnalyticLFunctionData} (hM : d.HasMeromorphicContinuation) (hp : d.polarOrder 1 = 0) :
    d.residueAtOne = 0 :=
  residueAtOne_eq_zero_of_analyticAt
    (PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hp)

/-- Under `HasAtMostSimplePoleAtOne`, `(s - 1) * d.lFunction s → d.residueAtOne` along `𝓝[≠] 1`. -/
theorem HasAtMostSimplePoleAtOne.tendsto_sub_one_mul_lFunction {d : AnalyticLFunctionData}
    (hP : d.HasAtMostSimplePoleAtOne) :
    Tendsto (fun s : ℂ ↦ (s - 1) * lFunction d s) (𝓝[≠] 1) (𝓝 d.residueAtOne) :=
  TauCeti.Contour.tendsto_sub_mul_nhds_residue (meromorphic_lFunction d 1) hP.2

@[simp, grind =] theorem HasAtMostSimplePoleAtOne.dual_residueAtOne {d : AnalyticLFunctionData}
    (hP : d.HasAtMostSimplePoleAtOne) : d.dual.residueAtOne = conj d.residueAtOne := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphic_lFunction d.dual 1) ?_
  have hconj : Tendsto conj (𝓝[≠] (1 : ℂ)) (𝓝[≠] (1 : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (Complex.continuous_conj.tendsto 1).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with z hz hc
         exact hz (by simpa using congrArg conj hc)⟩
  refine ((Complex.continuous_conj.tendsto d.residueAtOne).comp
    (hP.tendsto_sub_one_mul_lFunction.comp hconj)).congr fun s ↦ ?_
  simp [Function.comp_apply, dual_lFunction]

/-- Under `HasAtMostSimplePoleAtOne`, `d.residueAtOne = 0 ↔ AnalyticAt ℂ d.lFunction 1`. -/
theorem HasAtMostSimplePoleAtOne.residueAtOne_eq_zero_iff_analyticAt_one
    {d : AnalyticLFunctionData} (hP : d.HasAtMostSimplePoleAtOne) :
    d.residueAtOne = 0 ↔ AnalyticAt ℂ (lFunction d) 1 := by
  refine ⟨fun h0 ↦ ?_, residueAtOne_eq_zero_of_analyticAt⟩
  rw [← (meromorphicNFOn_lFunction d (Set.mem_univ 1)).meromorphicOrderAt_nonneg_iff_analyticAt]
  by_contra hneg; rw [not_le] at hneg
  have hord : meromorphicOrderAt (lFunction d) 1 = -1 := by
    have h1 := hP.2
    lift meromorphicOrderAt (lFunction d) 1 to ℤ using hneg.ne_top with m
    have hm1 : -1 ≤ m := WithTop.coe_le_coe.mp h1
    have hm2 : m < 0 := WithTop.coe_lt_coe.mp hneg
    obtain rfl : m = -1 := by omega
    rfl
  have htc := (meromorphic_lFunction d 1).meromorphicTrailingCoeffAt_ne_zero (by rw [hord]; decide)
  rw [← TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord] at htc
  exact htc h0

/-- Under `HasAtMostSimplePoleAtOne`, `Function.update (fun s ↦ (s - 1) * d.lFunction s) 1
d.residueAtOne` is entire. -/
theorem HasAtMostSimplePoleAtOne.differentiable_update_sub_one_mul_lFunction
    {d : AnalyticLFunctionData} (hP : d.HasAtMostSimplePoleAtOne) :
    Differentiable ℂ (Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne) := by
  have hpt : ∀ z ≠ (1 : ℂ), DifferentiableAt ℂ
      (Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne) z := fun z hz ↦ by
    have heq : (fun u ↦ (u - 1) * lFunction d u) =ᶠ[𝓝 z]
        Function.update (fun u ↦ (u - 1) * lFunction d u) 1 d.residueAtOne := by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu; simp [Function.update_of_ne hu]
    exact ((differentiableAt_id.sub_const 1).mul
      (hP.1 z hz).differentiableAt).congr_of_eventuallyEq heq.symm
  intro z; rcases eq_or_ne z 1 with rfl | hz
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr hP.tendsto_sub_one_mul_lFunction)).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with s hs using hpt s hs
  · exact hpt z hz

/-- Under `HasAtMostSimplePoleAtOne`, subtracting `d.residueAtOne / (s - 1)` yields an entire
function after normal-form extension at `s = 1`. -/
theorem HasAtMostSimplePoleAtOne.analyticAt_sub_principalPart {d : AnalyticLFunctionData}
    (hP : d.HasAtMostSimplePoleAtOne) (z : ℂ) :
    AnalyticAt ℂ (Function.update (fun s ↦ lFunction d s - d.residueAtOne / (s - 1)) 1
      (deriv (Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne) 1)) z := by
  set g : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne
  have hdslope : Function.update (fun s ↦ lFunction d s - d.residueAtOne / (s - 1)) 1
      (deriv g 1) = dslope g 1 := by
    ext s; rcases eq_or_ne s 1 with rfl | hs
    · simp
    · simp only [Function.update_of_ne hs, dslope_of_ne _ hs, slope_def_field,
        show g 1 = d.residueAtOne by simp [g],
        show g s = (s - 1) * lFunction d s by simp [g, Function.update_of_ne hs]]
      have : s - 1 ≠ 0 := sub_ne_zero.mpr hs
      field_simp
  rw [hdslope]
  exact ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ 1))).mpr
    hP.differentiable_update_sub_one_mul_lFunction.differentiableOn).analyticOnNhd isOpen_univ z
    (Set.mem_univ z)

private lemma isFiniteOrder_invGammaFactor (d : AnalyticLFunctionData) :
    TauCeti.IsFiniteOrder d.invGammaFactor := by
  have hm : ∀ (m : Multiset ℂ) (f : ℂ → ℂ),
      (∀ μ ∈ m, TauCeti.IsFiniteOrder (fun s ↦ f (s + μ))) →
        TauCeti.IsFiniteOrder (fun s ↦ (m.map fun μ ↦ f (s + μ)).prod) := by
    intro m f hf; induction m using Multiset.induction with
    | empty => simp
    | cons μ m ih =>
      simpa using (hf μ (Multiset.mem_cons_self μ m)).mul
        (ih fun ν hν ↦ hf ν (Multiset.mem_cons_of_mem hν))
  have hR := (TauCeti.orderLE_one_of_norm_le_exp_mul_log
    Complex.norm_inv_Gammaℝ_le_exp_mul_log).isFiniteOrder
  have hC := (TauCeti.orderLE_one_of_norm_le_exp_mul_log
    Complex.norm_inv_Gammaℂ_le_exp_mul_log).isFiniteOrder
  rw [funext d.invGammaFactor_eq_prod]
  exact (hm d.gammaR (fun z ↦ (Complex.Gammaℝ z)⁻¹) fun μ _ ↦ by
      simpa using hR.comp_mul_add 1 μ).mul
    (hm d.gammaC (fun z ↦ (Complex.Gammaℂ z)⁻¹) fun ν _ ↦ by simpa using hC.comp_mul_add 1 ν)

private lemma isFiniteOrder_update_sub_one_mul_lFunction {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (hFO : d.IsFiniteOrder) :
    TauCeti.IsFiniteOrder (Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne) := by
  set F : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne
  have hN : TauCeti.IsFiniteOrder (fun s : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2)) := by
    have hpos : (0 : ℝ) < d.conductor := Nat.cast_pos.mpr d.conductor.pos
    have heq : (fun s : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2)) =
        fun s : ℂ ↦ cexp ((-((Real.log d.conductor : ℝ) : ℂ) / 2) * s) := by
      ext s; rw [← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'), Complex.ofReal_log hpos.le]
      congr 1; ring
    exact heq ▸ (TauCeti.orderLE_cexp_mul _).isFiniteOrder
  have hprod_FO : TauCeti.IsFiniteOrder (fun z : ℂ ↦ d.polarPolynomial.eval z * F z) := by
    have hev : (Polynomial.X - 1 : Polynomial ℂ).eval = fun z : ℂ ↦ z - 1 := funext fun z ↦ by simp
    have hX1 : TauCeti.IsFiniteOrder (fun z : ℂ ↦ z - 1) :=
      hev ▸ (Polynomial.X - 1 : Polynomial ℂ).isFiniteOrder_eval
    refine (hX1.mul ((hN.mul (isFiniteOrder_invGammaFactor d)).mul hFO)).of_isBigO
      (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [(tendsto_norm_atTop_iff_cobounded.mpr tendsto_id).eventually_gt_atTop
      (1 + ∑ p ∈ d.polarOrder.support, ‖p‖)] with z hz
    dsimp only [id_eq] at hz
    have hz1 : z ≠ 1 := fun h ↦ by
      rw [h, norm_one] at hz
      linarith [Finset.sum_nonneg fun p (_ : p ∈ d.polarOrder.support) ↦ norm_nonneg p]
    have hp0 : d.polarOrder z = 0 := by
      by_contra hne
      linarith [Finset.single_le_sum (fun p _ ↦ norm_nonneg p) (Finsupp.mem_support_iff.mpr hne)]
    rw [show d.polarPolynomial.eval z * F z = (z - 1) *
        (((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.entireCompletion z) by
      simp only [F, Function.update_of_ne hz1,
        PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hp0,
        hM.entireCompletion_eq hp0]; ring, one_mul]
  exact (TauCeti.isFiniteOrder_polynomial_mul_iff d.monic_polarPolynomial.ne_zero).mp hprod_FO

private lemma norm_lFunction_le_tsum_of_abscissa {e : AnalyticLFunctionData}
    (heG : e.HasAverageCoefficientGrowth) (heD : e.HasDirichletAgreement)
    (heM : e.HasMeromorphicContinuation) {z : ℂ} (hz2 : 2 ≤ z.re)
    (hzbig : e.abscissaMargin + 1 < z.re) :
    ‖lFunction e z‖ ≤ ∑' n, ‖LSeries.term e.coeff (2 : ℂ) n‖ := by
  obtain ⟨hp, hγ⟩ := pole_gamma_abscissa_free e hzbig
  rw [PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries heD heM (by linarith) hp hγ,
    LSeries]
  have hsum2 := (heG.LSeriesSummable (s := (2 : ℂ)) (by norm_num)).norm
  have hle : ∀ n, ‖LSeries.term e.coeff z n‖ ≤ ‖LSeries.term e.coeff (2 : ℂ) n‖ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.re_ofNat]
      gcongr; exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum2)).trans
    ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum2).tsum_le_tsum hle hsum2)

private lemma left_line_bound_sub_one_mul_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hP : d.HasAtMostSimplePoleAtOne) {σ₁ : ℝ} (hσ₁_neg : σ₁ < 0)
    (hσ₁_margin : d.abscissaMargin + 2 ≤ 1 - σ₁) {k : ℕ}
    (hk_ge : (d.degree : ℝ) * (1 / 2 - σ₁) + 1 ≤ (k : ℝ)) :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ w : ℂ, w.re = σ₁ →
      ‖Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne w /
        (w - ((σ₁ - 1 : ℝ) : ℂ)) ^ k‖ ≤ C_L := by
  set F : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne
  set G : ℂ → ℂ := fun z ↦ F z / (z - ((σ₁ - 1 : ℝ) : ℂ)) ^ k
  obtain ⟨_, c₂, T_gam, _, hc₂, hT_gam, hgam⟩ := exists_vertical_gammaFactor_ratio_line_bounds d σ₁
  let T_pol : ℝ := (∑ p ∈ d.polarOrder.support, |p.im|) + T_gam + 1
  have hG_cont_line : Continuous (fun t : ℝ ↦ ‖G ((σ₁ : ℂ) + (t : ℂ) * I)‖) := by
    refine Continuous.norm <| (hP.differentiable_update_sub_one_mul_lFunction.continuous.comp
      (by fun_prop)).div (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).pow k) fun t ↦ pow_ne_zero k fun h0 ↦ ?_
    have := congrArg Complex.re (sub_eq_zero.mp h0)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at this; linarith
  obtain ⟨C_cpt, hC_cpt⟩ :=
    (isCompact_Icc (a := -T_pol) (b := T_pol)).bddAbove_image hG_cont_line.continuousOn
  let C_N : ℝ := (d.conductor : ℝ) ^ (1 / 2 - σ₁)
  have hC_N : 0 < C_N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.conductor.pos) _
  let M_L : ℝ := ∑' n, ‖LSeries.term d.dual.coeff (2 : ℂ) n‖
  let C_tail : ℝ := (|σ₁ - 1| + 2) * (C_N * c₂ * (M_L + 1)) + 1
  have hML0 : 0 ≤ M_L := tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨max C_cpt 0 + C_tail, by dsimp [C_tail]; positivity, fun w hw ↦ ?_⟩
  have hw_eq : w = (σ₁ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
  by_cases hwt : |w.im| ≤ T_pol
  · have h1 : ‖G w‖ ≤ C_cpt := hw_eq ▸ hC_cpt ⟨w.im, abs_le.mp hwt, rfl⟩
    have hCt : 0 < C_tail := by dsimp [C_tail]; positivity
    linarith [le_max_left C_cpt 0]
  · push Not at hwt
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw; linarith
    have hp : d.polarOrder w = 0 := by
      by_contra hne
      have := Finset.single_le_sum (f := fun p : ℂ ↦ |p.im|) (fun _ _ ↦ abs_nonneg _)
        (Finsupp.mem_support_iff.mpr hne)
      dsimp [T_pol] at hwt; linarith
    have him_ge : T_gam ≤ |w.im| := by
      have : 0 ≤ ∑ p ∈ d.polarOrder.support, |p.im| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [T_pol] at hwt; linarith
    have hgam_w := hgam w.im him_ge; rw [← hw_eq] at hgam_w
    have hdual_le : ‖lFunction d.dual (1 - w)‖ ≤ M_L :=
      norm_lFunction_le_tsum_of_abscissa hG.dual hD.dual hM.dual
        (by simp only [sub_re, one_re, hw]; linarith [d.abscissaMargin_nonneg])
        (by rw [d.abscissaMargin_dual]; simp only [sub_re, one_re, hw]; linarith)
    have hLw_le : ‖lFunction d w‖ ≤
        C_N * c₂ * (M_L + 1) * |w.im| ^ ((d.degree : ℝ) * (1 / 2 - σ₁)) := by
      rw [norm_lFunction_fe hM hF hp hgam_w.2.1, hw]
      have hgm := hgam_w.2.2.2
      exact (show C_N * ‖d.invGammaFactor w * d.dual.gammaFactor (1 - w)‖ *
          ‖lFunction d.dual (1 - w)‖ ≤
          C_N * (c₂ * |w.im| ^ ((d.degree : ℝ) * (1 / 2 - σ₁))) * (M_L + 1) by
        gcongr; linarith).trans_eq (by ring)
    have him1 : 1 ≤ |w.im| := by linarith [hT_gam]
    have hden_im : |w.im| ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (w - ((σ₁ - 1 : ℝ) : ℂ))
    have hw_sub1 : ‖w - 1‖ ≤ (|σ₁ - 1| + 2) * |w.im| := by
      have := Complex.norm_le_abs_re_add_abs_im (w - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, hw] at this
      nlinarith [abs_nonneg (σ₁ - 1)]
    have hpow_le : |w.im| ^ ((d.degree : ℝ) * (1 / 2 - σ₁) + 1) ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ k :=
      (Real.rpow_le_rpow_of_exponent_le him1 hk_ge).trans <|
        (Real.rpow_natCast _ _).le.trans (pow_le_pow_left₀ (abs_nonneg _) hden_im k)
    dsimp [G, F]
    rw [Function.update_of_ne hw1, norm_div, norm_mul, norm_pow,
      div_le_iff₀ (pow_pos (by linarith) k)]
    refine (mul_le_mul hw_sub1 hLw_le (norm_nonneg _) (by positivity)).trans <|
      (le_of_eq (by rw [Real.rpow_add_one (by linarith)]; ring :
        _ = (|σ₁ - 1| + 2) * (C_N * c₂ * (M_L + 1)) *
          |w.im| ^ ((d.degree : ℝ) * (1 / 2 - σ₁) + 1))).trans <|
      mul_le_mul (by dsimp [C_tail]; linarith [le_max_right C_cpt 0]) hpow_le (by positivity)
        (by dsimp [C_tail]; positivity)

/-- **Phragmén–Lindelöf vertical-strip polynomial growth**: under `HasAverageCoefficientGrowth`,
`HasDirichletAgreement`, `HasMeromorphicContinuation`, `HasFunctionalEquation`, `IsFiniteOrder`,
and `HasAtMostSimplePoleAtOne`, `Function.update (fun s ↦ (s - 1) * d.lFunction s) 1 d.residueAtOne`
satisfies `TauCeti.HasVerticalStripGrowth`. -/
theorem HasAtMostSimplePoleAtOne.hasVerticalStripGrowth_sub_one_mul_lFunction
    {d : AnalyticLFunctionData} (hG : d.HasAverageCoefficientGrowth)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hF : d.HasFunctionalEquation) (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne) :
    TauCeti.HasVerticalStripGrowth
      (Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne) := by
  set F : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * lFunction d s) 1 d.residueAtOne
  have hF_diff : Differentiable ℂ F := hP.differentiable_update_sub_one_mul_lFunction
  have hF_FO : TauCeti.IsFiniteOrder F := isFiniteOrder_update_sub_one_mul_lFunction hM hFO
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b _
  let σ₂ : ℝ := max b 2 + 2 + d.abscissaMargin
  let σ₁ : ℝ := min a (-σ₂) - 2
  have hσ₂_gt2 : 2 < σ₂ := by dsimp [σ₂]; linarith [le_max_right b 2, d.abscissaMargin_nonneg]
  have hσ₁_lt : σ₁ < a ∧ σ₁ < 0 ∧ σ₂ < 1 - σ₁ :=
    ⟨by dsimp [σ₁]; linarith [min_le_left a (-σ₂)], by dsimp [σ₁]; linarith [min_le_right a (-σ₂)],
     by dsimp [σ₁]; linarith [min_le_right a (-σ₂)]⟩
  have hσ₁_lt_σ₂ : σ₁ < σ₂ := by linarith [hσ₁_lt.2.1, hσ₂_gt2]
  let k : ℕ := ⌈(d.degree : ℝ) * (1 / 2 - σ₁)⌉₊ + 1
  have hk_ge : (d.degree : ℝ) * (1 / 2 - σ₁) + 1 ≤ (k : ℝ) := by
    dsimp [k]; push_cast; linarith [Nat.le_ceil ((d.degree : ℝ) * (1 / 2 - σ₁))]
  set G : ℂ → ℂ := fun z ↦ F z / (z - ((σ₁ - 1 : ℝ) : ℂ)) ^ k
  have hG_denom_ge : ∀ z : ℂ, σ₁ ≤ z.re → 1 ≤ ‖z - ((σ₁ - 1 : ℝ) : ℂ)‖ := fun z hz ↦
    (show 1 ≤ (z - ((σ₁ - 1 : ℝ) : ℂ)).re by simp only [sub_re, ofReal_re]; linarith).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hG_diff : DiffContOnCl ℂ G (Complex.re ⁻¹' Ioo σ₁ σ₂) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    have hzre : σ₁ ≤ z.re := closure_minimal (fun _ (h : _ ∈ Complex.re ⁻¹' Ioo σ₁ σ₂) ↦ h.1.le)
      (isClosed_le continuous_const Complex.continuous_re) hz
    refine ((hF_diff z).div ((differentiableAt_id.sub_const _).pow k)
      (pow_ne_zero k fun h0 ↦ ?_)).differentiableWithinAt
    have := congrArg Complex.re (sub_eq_zero.mp h0); simp only [ofReal_re] at this; linarith
  have hG_exp : ∃ A B : ℝ, G =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp hF_FO
    have h1 : G =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo σ₁ σ₂)] F := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [(eventually_mem_principal
        (Complex.re ⁻¹' Ioo σ₁ σ₂)).filter_mono inf_le_right] with w hw
      dsimp [G]; rw [one_mul, norm_div, norm_pow]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ (hG_denom_ge w hw.1.le))
    exact ⟨A + 1, 1, h1.trans (by simpa only [one_mul] using
      (hA.isBigO (by linarith : A < A + 1)).mono inf_le_left)⟩
  have hG_right_bd : ∃ C_R : ℝ, 0 < C_R ∧ ∀ w : ℂ, w.re = σ₂ → ‖G w‖ ≤ C_R := by
    let M_R : ℝ := ∑' n, ‖LSeries.term d.coeff (2 : ℂ) n‖
    have hMR0 : 0 ≤ M_R := tsum_nonneg fun _ ↦ norm_nonneg _
    refine ⟨(σ₂ - σ₁ + 2) * (M_R + 1), by positivity, fun w hw ↦ ?_⟩
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw; linarith
    have hL_w : ‖lFunction d w‖ ≤ M_R := norm_lFunction_le_tsum_of_abscissa hG hD hM (by linarith)
      (by dsimp [σ₂] at hw; linarith [le_max_right b 2])
    have hden1 : 1 ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := hG_denom_ge w (by linarith)
    have hnum_le : ‖w - 1‖ ≤ (σ₂ - σ₁ + 2) * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := by
      have hsplit : w - 1 = (w - ((σ₁ - 1 : ℝ) : ℂ)) + ((σ₁ - 2 : ℝ) : ℂ) := by push_cast; ring
      have h1 : ‖((σ₁ - 2 : ℝ) : ℂ)‖ ≤ σ₂ - σ₁ + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖w - 1‖ ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ + ‖((σ₁ - 2 : ℝ) : ℂ)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ + (σ₂ - σ₁ + 1) * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := by
            gcongr; exact h1.trans (le_mul_of_one_le_right (by linarith) hden1)
        _ = (σ₂ - σ₁ + 2) * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := by ring
    dsimp [G, F]; rw [Function.update_of_ne hw1, norm_div, norm_mul, norm_pow,
      div_le_iff₀ (pow_pos (by linarith) k)]
    have hk_split : ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ≤ ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ k := by
      simpa using pow_le_pow_right₀ hden1 (Nat.le_add_left 1 _)
    calc ‖w - 1‖ * ‖lFunction d w‖
        ≤ ((σ₂ - σ₁ + 2) * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖) * (M_R + 1) :=
          mul_le_mul hnum_le (by linarith) (norm_nonneg _) (by positivity)
      _ = (σ₂ - σ₁ + 2) * (M_R + 1) * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ := by ring
      _ ≤ (σ₂ - σ₁ + 2) * (M_R + 1) * ‖w - ((σ₁ - 1 : ℝ) : ℂ)‖ ^ k := by gcongr
  obtain ⟨C_R, _, hGR_bd⟩ := hG_right_bd
  obtain ⟨C_L, hCL, hGL_bd⟩ := left_line_bound_sub_one_mul_lFunction hG hD hM hF hP hσ₁_lt.2.1
    (by dsimp [σ₂] at hσ₁_lt; linarith [hσ₁_lt.2.2, le_max_right b 2]) hk_ge
  let C_PL := max C_L C_R
  have hC_PL : 0 < C_PL := lt_max_of_lt_left hCL
  have hPL : ∀ z : ℂ, z.re ∈ Icc σ₁ σ₂ → ‖G z‖ ≤ C_PL := fun z hz ↦
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hσ₁_lt_σ₂ hG_diff hG_exp
      (fun w hw ↦ (hGL_bd w hw).trans (le_max_left _ _))
      (fun w hw ↦ (hGR_bd w hw).trans (le_max_right _ _)) hz
  let K_den : ℝ := σ₂ - σ₁ + 3
  have hK_den : 0 < K_den := by dsimp [K_den]; linarith
  refine ⟨C_PL * K_den ^ k, by positivity, k, Nat.cast_nonneg k, 0, le_rfl, fun s hs _ ↦ ?_⟩
  have hs_in : s.re ∈ Icc σ₁ σ₂ := ⟨hσ₁_lt.1.le.trans hs.1,
    hs.2.trans <| by dsimp [σ₂]; linarith [le_max_left b 2, d.abscissaMargin_nonneg]⟩
  have hGs := hPL s hs_in
  have hden_pos : 0 < ‖s - ((σ₁ - 1 : ℝ) : ℂ)‖ := lt_of_lt_of_le zero_lt_one (hG_denom_ge s hs_in.1)
  have hden_hi : ‖s - ((σ₁ - 1 : ℝ) : ℂ)‖ ≤ K_den * (1 + |s.im|) := by
    have hre_bd : |(s - ((σ₁ - 1 : ℝ) : ℂ)).re| ≤ σ₂ - σ₁ + 1 := by
      simp only [sub_re, ofReal_re]
      exact abs_le.mpr ⟨by linarith [hs_in.1, hs_in.2], by linarith [hs_in.2]⟩
    have := Complex.norm_le_abs_re_add_abs_im (s - ((σ₁ - 1 : ℝ) : ℂ))
    simp only [sub_im, ofReal_im, sub_zero] at this; dsimp [K_den]; nlinarith [abs_nonneg s.im]
  dsimp [G] at hGs; rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hden_pos k)] at hGs
  exact hGs.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hden_hi k)
    hC_PL.le).trans_eq (by rw [mul_pow, Real.rpow_natCast]; ring)

/-- Under `HasAverageCoefficientGrowth`, `HasDirichletAgreement`, `HasMeromorphicContinuation`,
`HasFunctionalEquation`, `IsFiniteOrder`, and `HasAtMostSimplePoleAtOne`, `d.lFunction` satisfies
`TauCeti.HasVerticalStripGrowth`. -/
theorem HasAtMostSimplePoleAtOne.hasVerticalStripGrowth_lFunction
    {d : AnalyticLFunctionData} (hG : d.HasAverageCoefficientGrowth)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hF : d.HasFunctionalEquation) (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne) :
    TauCeti.HasVerticalStripGrowth (lFunction d) := by
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b hab
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := TauCeti.hasVerticalStripGrowth_iff.mp
    (hP.hasVerticalStripGrowth_sub_one_mul_lFunction hG hD hM hF hFO) a b hab
  refine ⟨C, hC, A, hA, max T₀ 1, le_max_of_le_right zero_le_one, fun s hs ht ↦ ?_⟩
  have ht1 : 1 ≤ |s.im| := (le_max_right T₀ 1).trans ht
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at ht1; linarith
  have hFs := hbd s hs ((le_max_left T₀ 1).trans ht)
  simp only [Function.update_of_ne hs1, norm_mul] at hFs
  exact (le_mul_of_one_le_left (norm_nonneg _)
    (ht1.trans (by simpa using Complex.abs_im_le_norm (s - 1)))).trans hFs

/-! ### Direct products and positive iterated powers -/

/-- The uncompleted $L$-function of the unit record `1` is identically `1`. -/
@[simp, grind =] theorem lFunction_one : lFunction (1 : AnalyticLFunctionData) = 1 := by
  ext s
  rw [PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero
    hasMeromorphicContinuation_one (by simp)]
  simp

/-- Legendre duplication splitting preserves the uncompleted $L$-function on all of `ℂ`. -/
@[simp, grind =] theorem lFunction_legendreSplit (d : AnalyticLFunctionData) :
    lFunction d.legendreSplit = lFunction d := by simp [lFunction_def]

/-- Punctured-germ multiplicativity `(d₁ * d₂).lFunction =ᶠ[𝓝[≠] s] d₁.lFunction * d₂.lFunction`. -/
theorem lFunction_mul_eventuallyEq {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation) (s : ℂ) :
    lFunction (d₁ * d₂) =ᶠ[𝓝[≠] s] lFunction d₁ * lFunction d₂ := by
  let raw : AnalyticLFunctionData → ℂ → ℂ := fun d z ↦
    ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z
  have hraw : raw (d₁ * d₂) = raw d₁ * raw d₂ := funext fun z ↦ by
    have hpow : (((d₁ * d₂).conductor : ℕ) : ℂ) ^ (-z / 2) =
        ((d₁.conductor : ℕ) : ℂ) ^ (-z / 2) * ((d₂.conductor : ℕ) : ℂ) ^ (-z / 2) := by
      simp only [mul_conductor, PNat.mul_coe, Nat.cast_mul, ← Complex.ofReal_natCast]
      exact Complex.ofReal_mul_cpow (Nat.cast_nonneg _) _ _
    dsimp [raw]; rw [hpow, invGammaFactor_mul, mul_completed_apply]; ring
  have hmero : Meromorphic (raw d₁ * raw d₂) := fun w ↦
    ((meromorphic_lFunction d₁ w).mul (meromorphic_lFunction d₂ w)).congr
      ((PaperLib.LSeries.HasMeromorphicContinuation.lFunction_eventuallyEq h₁ w).mul
        (PaperLib.LSeries.HasMeromorphicContinuation.lFunction_eventuallyEq h₂ w))
  rw [lFunction_def]
  change toMeromorphicNFOn (raw (d₁ * d₂)) Set.univ =ᶠ[𝓝[≠] s] lFunction d₁ * lFunction d₂
  rw [hraw]
  exact (hmero.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)).trans
    ((PaperLib.LSeries.HasMeromorphicContinuation.lFunction_eventuallyEq h₁ s).symm.mul
      (PaperLib.LSeries.HasMeromorphicContinuation.lFunction_eventuallyEq h₂ s).symm)

/-- Under `HasMeromorphicContinuation`, `(d₁ * d₂).lFunction` is the normal form of
`d₁.lFunction * d₂.lFunction`. -/
theorem lFunction_mul_eq_toMeromorphicNFOn {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation) :
    lFunction (d₁ * d₂) = toMeromorphicNFOn (lFunction d₁ * lFunction d₂) Set.univ := by
  ext s
  have hm : Meromorphic (lFunction d₁ * lFunction d₂) :=
    (meromorphic_lFunction d₁).mul (meromorphic_lFunction d₂)
  have hnf := (meromorphicNFOn_lFunction (d₁ * d₂)
    (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (meromorphicNFOn_toMeromorphicNFOn (lFunction d₁ * lFunction d₂) Set.univ (Set.mem_univ s))
  exact (hnf.mp ((lFunction_mul_eventuallyEq h₁ h₂ s).trans
    (hm.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)).symm)).eq_of_nhds

/-- Analyticity of `(d₁ * d₂).lFunction` at common analytic points of both factors. -/
theorem analyticAt_lFunction_mul {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation) {s : ℂ}
    (ha₁ : AnalyticAt ℂ (lFunction d₁) s) (ha₂ : AnalyticAt ℂ (lFunction d₂) s) :
    AnalyticAt ℂ (lFunction (d₁ * d₂)) s :=
  (ha₁.mul ha₂).congr (((meromorphicNFOn_lFunction (d₁ * d₂)
    (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (ha₁.mul ha₂).meromorphicNFAt).mp (lFunction_mul_eventuallyEq h₁ h₂ s)).symm

/-- Pointwise multiplicativity of `lFunction` at common points of analyticity. -/
theorem lFunction_mul_apply_of_analyticAt {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation) {s : ℂ}
    (ha₁ : AnalyticAt ℂ (lFunction d₁) s) (ha₂ : AnalyticAt ℂ (lFunction d₂) s) :
    lFunction (d₁ * d₂) s = lFunction d₁ s * lFunction d₂ s :=
  ((meromorphicNFOn_lFunction (d₁ * d₂) (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (ha₁.mul ha₂).meromorphicNFAt).mp (lFunction_mul_eventuallyEq h₁ h₂ s) |>.eq_of_nhds

/-- Under `HasAtMostSimplePoleAtOne` on both factors, `lFunction` is multiplicative away from `1`.
-/
theorem HasAtMostSimplePoleAtOne.lFunction_mul_apply_of_ne_one {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hP₁ : d₁.HasAtMostSimplePoleAtOne) (hP₂ : d₂.HasAtMostSimplePoleAtOne) {s : ℂ} (hs : s ≠ 1) :
    lFunction (d₁ * d₂) s = lFunction d₁ s * lFunction d₂ s :=
  lFunction_mul_apply_of_analyticAt h₁ h₂ (hP₁.1 s hs) (hP₂.1 s hs)

/-- Under `HasAtMostSimplePoleAtOne` and `d.residueAtOne = 0`, `d.lFunction` is entire. -/
theorem HasAtMostSimplePoleAtOne.analyticAt_of_residueAtOne_eq_zero {d : AnalyticLFunctionData}
    (hP : d.HasAtMostSimplePoleAtOne) (hr : d.residueAtOne = 0) (s : ℂ) :
    AnalyticAt ℂ (lFunction d) s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact hP.residueAtOne_eq_zero_iff_analyticAt_one.mp hr
  · exact hP.1 s hs

private lemma tendsto_sub_one_mul_lFunction_mul {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hP₁ : d₁.HasAtMostSimplePoleAtOne) (hP₂ : d₂.HasAtMostSimplePoleAtOne)
    (hr₂ : d₂.residueAtOne = 0) :
    Tendsto (fun s : ℂ ↦ (s - 1) * lFunction (d₁ * d₂) s) (𝓝[≠] 1)
      (𝓝 (d₁.residueAtOne * lFunction d₂ 1)) := by
  have hd₂ := (hP₂.analyticAt_of_residueAtOne_eq_zero hr₂ 1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
  refine (hP₁.tendsto_sub_one_mul_lFunction.mul hd₂).congr' ?_
  filter_upwards [lFunction_mul_eventuallyEq h₁ h₂ 1] with s hs
  simp only [Pi.mul_apply] at hs; rw [hs, mul_assoc]

/-- Closure of `HasAtMostSimplePoleAtOne` on `d₁ * d₂` when `d₂.residueAtOne = 0`. -/
theorem HasAtMostSimplePoleAtOne.mul_of_residueAtOne_right_eq_zero {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hP₁ : d₁.HasAtMostSimplePoleAtOne) (hP₂ : d₂.HasAtMostSimplePoleAtOne)
    (hr₂ : d₂.residueAtOne = 0) : (d₁ * d₂).HasAtMostSimplePoleAtOne :=
  ⟨fun p hp ↦ analyticAt_lFunction_mul h₁ h₂ (hP₁.1 p hp) (hP₂.1 p hp),
    TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
      (tendsto_sub_one_mul_lFunction_mul h₁ h₂ hP₁ hP₂ hr₂)⟩

/-- Closure of `HasAtMostSimplePoleAtOne` on `d₁ * d₂` when `d₁.residueAtOne = 0`. -/
theorem HasAtMostSimplePoleAtOne.mul_of_residueAtOne_left_eq_zero {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hP₁ : d₁.HasAtMostSimplePoleAtOne) (hP₂ : d₂.HasAtMostSimplePoleAtOne)
    (hr₁ : d₁.residueAtOne = 0) : (d₁ * d₂).HasAtMostSimplePoleAtOne :=
  mul_comm d₂ d₁ ▸ HasAtMostSimplePoleAtOne.mul_of_residueAtOne_right_eq_zero h₂ h₁ hP₂ hP₁ hr₁

/-- Product residue `(d₁ * d₂).residueAtOne = d₁.residueAtOne * d₂.lFunction 1` when
`d₂.residueAtOne = 0`. -/
theorem HasAtMostSimplePoleAtOne.residueAtOne_mul_of_right_eq_zero {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hP₁ : d₁.HasAtMostSimplePoleAtOne) (hP₂ : d₂.HasAtMostSimplePoleAtOne)
    (hr₂ : d₂.residueAtOne = 0) : (d₁ * d₂).residueAtOne = d₁.residueAtOne * lFunction d₂ 1 :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphic_lFunction (d₁ * d₂) 1)
    (tendsto_sub_one_mul_lFunction_mul h₁ h₂ hP₁ hP₂ hr₂)

/-- Product residue `(d₁ * d₂).residueAtOne = d₁.lFunction 1 * d₂.residueAtOne` when
`d₁.residueAtOne = 0`. -/
theorem HasAtMostSimplePoleAtOne.residueAtOne_mul_of_left_eq_zero {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hP₁ : d₁.HasAtMostSimplePoleAtOne) (hP₂ : d₂.HasAtMostSimplePoleAtOne)
    (hr₁ : d₁.residueAtOne = 0) : (d₁ * d₂).residueAtOne = lFunction d₁ 1 * d₂.residueAtOne := by
  rw [mul_comm d₁ d₂, HasAtMostSimplePoleAtOne.residueAtOne_mul_of_right_eq_zero h₂ h₁ hP₂ hP₁ hr₁,
    mul_comm]

/-- Vanishing of `(d₁ * d₂).residueAtOne` when both factors have vanishing residue at `s = 1`. -/
theorem HasAtMostSimplePoleAtOne.residueAtOne_mul_eq_zero {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hP₁ : d₁.HasAtMostSimplePoleAtOne) (hP₂ : d₂.HasAtMostSimplePoleAtOne)
    (hr₁ : d₁.residueAtOne = 0) (hr₂ : d₂.residueAtOne = 0) : (d₁ * d₂).residueAtOne = 0 := by
  rw [HasAtMostSimplePoleAtOne.residueAtOne_mul_of_right_eq_zero h₁ h₂ hP₁ hP₂ hr₂, hr₁, zero_mul]

/-- Positive iterated direct-product power (`d.powPos 1 = d`, `d.powPos (r + 1) = d.powPos r * d`
for `1 ≤ r`, totalized at `0` by `d.powPos 0 = d`). -/
noncomputable def powPos (d : AnalyticLFunctionData) : ℕ → AnalyticLFunctionData
  | 0 | 1 => d
  | r + 2 => d.powPos (r + 1) * d

/-- Explicit recursive presentation of `AnalyticLFunctionData.powPos`. -/
theorem powPos_def (d : AnalyticLFunctionData) (r : ℕ) :
    d.powPos r = match r with | 0 => d | 1 => d | m + 2 => d.powPos (m + 1) * d := by
  cases r with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =] theorem powPos_zero (d : AnalyticLFunctionData) : d.powPos 0 = d := rfl

@[simp, grind =] theorem powPos_one (d : AnalyticLFunctionData) : d.powPos 1 = d := rfl

@[simp, grind =] theorem powPos_add_two (d : AnalyticLFunctionData) (r : ℕ) :
    d.powPos (r + 2) = d.powPos (r + 1) * d := rfl

/-- For `1 ≤ r`, `d.powPos (r + 1) = d.powPos r * d`. -/
theorem powPos_add_one (d : AnalyticLFunctionData) {r : ℕ} (hr : 1 ≤ r) :
    d.powPos (r + 1) = d.powPos r * d := by cases r with | zero => omega | succ _ => rfl

private lemma powPos_closure (P : AnalyticLFunctionData → Prop) {d : AnalyticLFunctionData}
    (hd : P d) (hmul : ∀ {e}, P e → P (e * d)) : ∀ r : ℕ, P (d.powPos r)
  | 0 | 1 => hd
  | r + 2 => hmul (powPos_closure P hd hmul (r + 1))

@[simp, grind =] theorem dual_powPos (d : AnalyticLFunctionData) (r : ℕ) :
    (d.powPos r).dual = d.dual.powPos r := by
  induction r with
  | zero => rfl
  | succ m ih => cases m with | zero => rfl | succ _ => simp [powPos_add_two, ih]

/-- Off-zero equivalence is preserved by `powPos`. -/
theorem EqOffZero.powPos {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    ∀ r : ℕ, (d.powPos r).EqOffZero (e.powPos r)
  | 0 | 1 => h
  | r + 2 => (h.powPos (r + 1)).mul h

/-- The degree of `d.powPos r` for `1 ≤ r` is `r * d.degree`. -/
theorem degree_powPos (d : AnalyticLFunctionData) {r : ℕ} (hr : 1 ≤ r) :
    (d.powPos r).degree = r * d.degree := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [d.powPos_add_one hm, degree_mul, ih]; ring

private lemma polarOrder_powPos_support (d : AnalyticLFunctionData) (r : ℕ) :
    (d.powPos r).polarOrder.support = d.polarOrder.support :=
  powPos_closure (fun e ↦ e.polarOrder.support = d.polarOrder.support) rfl (fun {e} he ↦ by
    ext p; simp only [mul_polarOrder, Finsupp.mem_support_iff, add_apply]
    have hp : e.polarOrder p ≠ 0 ↔ d.polarOrder p ≠ 0 := by
      simpa only [Finsupp.mem_support_iff] using Finset.ext_iff.mp he p
    omega) r

/-- `HasAverageCoefficientGrowth` is closed under `powPos`. -/
theorem HasAverageCoefficientGrowth.powPos {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (r : ℕ) : (d.powPos r).HasAverageCoefficientGrowth :=
  powPos_closure HasAverageCoefficientGrowth hG (fun he ↦ he.mul hG) r

/-- `HasDirichletAgreement` is closed under `powPos` under `HasAverageCoefficientGrowth`. -/
theorem HasDirichletAgreement.powPos {d : AnalyticLFunctionData}
    (hD : d.HasDirichletAgreement) (hG : d.HasAverageCoefficientGrowth) (r : ℕ) :
    (d.powPos r).HasDirichletAgreement :=
  (powPos_closure (fun e ↦ e.HasDirichletAgreement ∧ e.HasAverageCoefficientGrowth)
    ⟨hD, hG⟩ (fun ⟨heD, heG⟩ ↦ ⟨heD.mul hD heG hG, heG.mul hG⟩) r).1

/-- `HasMeromorphicContinuation` is closed under `powPos`. -/
theorem HasMeromorphicContinuation.powPos {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) : ∀ r : ℕ, (d.powPos r).HasMeromorphicContinuation
  | 0 | 1 => hM
  | r + 2 => (hM.powPos (r + 1)).mul_of_polarOrder_support_eq hM (polarOrder_powPos_support d _)

/-- `HasFunctionalEquation` is closed under `powPos`. -/
theorem HasFunctionalEquation.powPos {d : AnalyticLFunctionData}
    (hF : d.HasFunctionalEquation) (r : ℕ) : (d.powPos r).HasFunctionalEquation :=
  powPos_closure HasFunctionalEquation hF (fun he ↦ he.mul hF) r

/-- `IsFiniteOrder` is closed under `powPos` for meromorphically continued records. -/
theorem IsFiniteOrder.powPos {d : AnalyticLFunctionData} (hM : d.HasMeromorphicContinuation)
    (hFO : d.IsFiniteOrder) : ∀ r : ℕ, (d.powPos r).IsFiniteOrder
  | 0 | 1 => hFO
  | r + 2 => IsFiniteOrder.mul (hM.powPos (r + 1)) hM (hFO.powPos hM (r + 1)) hFO

/-- Under `HasMeromorphicContinuation`, `(d.powPos r).lFunction s = d.lFunction s ^ r` for `1 ≤ r`
and all `s : ℂ` (poles and trivial zeros included). -/
theorem HasMeromorphicContinuation.lFunction_powPos {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {r : ℕ} (hr : 1 ≤ r) (s : ℂ) :
    lFunction (d.powPos r) s = lFunction d s ^ r := by
  by_cases ha : AnalyticAt ℂ (lFunction d) s
  · have key : ∀ m, 1 ≤ m →
        AnalyticAt ℂ (lFunction (d.powPos m)) s ∧ lFunction (d.powPos m) s = lFunction d s ^ m := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => exact ⟨ha, by simp⟩
      | succ k hk ih =>
        rw [d.powPos_add_one hk]
        exact ⟨analyticAt_lFunction_mul (hM.powPos k) hM ih.1 ha,
          by rw [lFunction_mul_apply_of_analyticAt (hM.powPos k) hM ih.1 ha, ih.2, pow_succ]⟩
    exact (key r hr).2
  · rcases (meromorphicNFAt_iff_analyticAt_or.mp (meromorphicNFOn_lFunction d (Set.mem_univ s)))
      with ha' | ⟨_, hord, hval⟩
    · exact absurd ha' ha
    have hord_r : meromorphicOrderAt (lFunction (d.powPos r)) s < 0 := by
      induction r, hr using Nat.le_induction with
      | base => simpa using hord
      | succ k hk ih =>
        rw [d.powPos_add_one hk,
          meromorphicOrderAt_congr (lFunction_mul_eventuallyEq (hM.powPos k) hM s),
          meromorphicOrderAt_mul (meromorphic_lFunction (d.powPos k) s) (meromorphic_lFunction d s)]
        lift meromorphicOrderAt (lFunction (d.powPos k)) s to ℤ using ih.ne_top with a
        lift meromorphicOrderAt (lFunction d) s to ℤ using hord.ne_top with b
        norm_cast at ih hord ⊢; omega
    rcases (meromorphicNFAt_iff_analyticAt_or.mp
        (meromorphicNFOn_lFunction (d.powPos r) (Set.mem_univ s))) with har | ⟨_, _, hvalr⟩
    · exact absurd har.meromorphicOrderAt_nonneg hord_r.not_ge
    · rw [hvalr, hval, zero_pow (by omega)]

/-- Closure of `HasAtMostSimplePoleAtOne` under `powPos` when `d.residueAtOne = 0`. -/
theorem HasAtMostSimplePoleAtOne.powPos {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (hP : d.HasAtMostSimplePoleAtOne)
    (hr0 : d.residueAtOne = 0) : ∀ r : ℕ, (d.powPos r).HasAtMostSimplePoleAtOne
  | 0 | 1 => hP
  | r + 2 => HasAtMostSimplePoleAtOne.mul_of_residueAtOne_right_eq_zero
      (hM.powPos (r + 1)) hM (hP.powPos hM hr0 (r + 1)) hP hr0

/-- Vanishing of `(d.powPos r).residueAtOne` when `d.residueAtOne = 0`. -/
theorem HasAtMostSimplePoleAtOne.residueAtOne_powPos {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (hP : d.HasAtMostSimplePoleAtOne)
    (hr0 : d.residueAtOne = 0) : ∀ r : ℕ, (d.powPos r).residueAtOne = 0
  | 0 | 1 => hr0
  | r + 2 => HasAtMostSimplePoleAtOne.residueAtOne_mul_eq_zero
      (hM.powPos (r + 1)) hM (hP.powPos hM hr0 (r + 1)) hP
      (hP.residueAtOne_powPos hM hr0 (r + 1)) hr0

end AnalyticLFunctionData

/-! ### Riemann zeta, primitive Dirichlet, quadratic-product, and double-pole witnesses -/

/-- `riemannZetaData` satisfies `HasAtMostSimplePoleAtOne`. -/
theorem riemannZetaData_hasAtMostSimplePoleAtOne : riemannZetaData.HasAtMostSimplePoleAtOne :=
  ⟨fun _ hp ↦ analyticAt_riemannZetaData_lFunction hp,
    by rw [meromorphicOrderAt_riemannZetaData_lFunction_one]; decide⟩

/-- The canonical residue of `riemannZetaData` at `s = 1` is `1`. -/
@[simp, grind =] theorem riemannZetaData_residueAtOne : riemannZetaData.residueAtOne = 1 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphic_lFunction riemannZetaData 1)
    (riemannZeta_residue_one.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs; rw [riemannZetaData_lFunction_eq_of_ne_one hs]

/-- Nonprincipal primitive Dirichlet records `dirichletData χ hχ` (`χ ≠ 1`) satisfy
`HasAtMostSimplePoleAtOne`. -/
theorem dirichletData_hasAtMostSimplePoleAtOne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) : (dirichletData χ hχ).HasAtMostSimplePoleAtOne :=
  (dirichletData_hasMeromorphicContinuation χ hχ).hasAtMostSimplePoleAtOne_of_polarOrder_eq_zero
    (dirichletData_polarOrder_eq_zero χ hχ hne)

/-- Nonprincipal primitive Dirichlet records `dirichletData χ hχ` (`χ ≠ 1`) have residue `0` at `1`.
-/
@[simp, grind =] theorem dirichletData_residueAtOne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) : (dirichletData χ hχ).residueAtOne = 0 :=
  (dirichletData_hasMeromorphicContinuation χ hχ).residueAtOne_eq_zero_of_polarOrder_one_eq_zero
    (by rw [dirichletData_polarOrder_eq_zero χ hχ hne]; rfl)

/-- For nonprincipal primitive `χ ≠ 1`, `riemannZetaData * dirichletData χ hχ` satisfies
`HasAtMostSimplePoleAtOne`. -/
theorem riemannZetaData_mul_dirichletData_hasAtMostSimplePoleAtOne {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    (riemannZetaData * dirichletData χ hχ).HasAtMostSimplePoleAtOne :=
  AnalyticLFunctionData.HasAtMostSimplePoleAtOne.mul_of_residueAtOne_right_eq_zero
    riemannZetaData_hasMeromorphicContinuation (dirichletData_hasMeromorphicContinuation χ hχ)
    riemannZetaData_hasAtMostSimplePoleAtOne (dirichletData_hasAtMostSimplePoleAtOne χ hχ hne)
    (dirichletData_residueAtOne χ hχ hne)

/-- For nonprincipal primitive `χ ≠ 1`, the residue of `riemannZetaData * dirichletData χ hχ` at
`s = 1` equals `χ.LFunction 1`. -/
@[simp, grind =] theorem riemannZetaData_mul_dirichletData_residueAtOne {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    (riemannZetaData * dirichletData χ hχ).residueAtOne = χ.LFunction 1 := by
  rw [AnalyticLFunctionData.HasAtMostSimplePoleAtOne.residueAtOne_mul_of_right_eq_zero
      riemannZetaData_hasMeromorphicContinuation (dirichletData_hasMeromorphicContinuation χ hχ)
      riemannZetaData_hasAtMostSimplePoleAtOne (dirichletData_hasAtMostSimplePoleAtOne χ hχ hne)
      (dirichletData_residueAtOne χ hχ hne),
    riemannZetaData_residueAtOne, one_mul, dirichletData_lFunction_eq χ hχ hne]

/-- Negative witness: `riemannZetaData * riemannZetaData` has a double pole at `s = 1` and fails
`HasAtMostSimplePoleAtOne`. -/
theorem not_hasAtMostSimplePoleAtOne_riemannZetaData_mul_self :
    ¬ (riemannZetaData * riemannZetaData).HasAtMostSimplePoleAtOne := by
  intro ⟨_, hord⟩
  have hM := riemannZetaData_hasMeromorphicContinuation.mul_self
  have hp1 : (riemannZetaData * riemannZetaData).polarOrder 1 = 2 := by
    simp [AnalyticLFunctionData.mul_polarOrder]
  have hγ1 : (riemannZetaData * riemannZetaData).invGammaFactor 1 ≠ 0 := by
    rw [Ne, AnalyticLFunctionData.invGammaFactor_eq_zero_iff,
      AnalyticLFunctionData.gammaFactor_mul, riemannZetaData_gammaFactor]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by norm_num))
      (Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have ho : analyticOrderNatAt (riemannZetaData * riemannZetaData).invGammaFactor 1 = 0 := by
    rw [analyticOrderNatAt,
      ((riemannZetaData * riemannZetaData).analyticAt_invGammaFactor 1).analyticOrderAt_eq_zero.mpr
        hγ1, ENat.toNat_zero]
  rw [PaperLib.LSeries.HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero
    hM (by omega), hp1, ho] at hord
  exact absurd hord (by decide)

end TauCeti.LFunctions
