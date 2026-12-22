module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CurveCapMultiplier

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Mixed-Norm Riesz–Thorin Interpolation and $C^2$ Curve $\ell^2(L^p)$ Decoupling ($2 \le p \le 6$)

Combines the $L^2$ and $L^6$ endpoint bounds for the parabolic cap multipliers from
`CurveCapMultiplier` via mixed-norm Riesz–Thorin interpolation (`2 < p < 6`), transfers the bound
to $K$-adic curve packets by simple-function density and exact multiplier reproduction, and
assembles the full Bourgain–Demeter $\ell^2(L^p(\mathbb{R}^2))$ decoupling theorem for
arbitrary nonvanishing $C^2([-1, 1])$ curves across $2 \le p \le 6$.

## Main declarations

* `MeasureTheory.eLpNorm_sum_le_of_l2_l6_bounds`: mixed-norm Riesz–Thorin interpolation from
  $\ell^2(L^2) \to L^2$ and $\ell^2(L^6) \to L^6$ to $\ell^2(L^p) \to L^p$ ($2 < p < 6$).
* `MeasureTheory.exists_kAdic_curve_lp_decoupling`: uniform $K$-adic $\ell^2(L^p)$ decoupling
  across `IsCurvedPhase c_eta M` for all $2 \le p \le 6$.
* `MeasureTheory.bourgainDemeter_curve_c2_l2_decoupling_aux`: complete proof in Lean with standard
  axioms of
  Bourgain–Demeter one-dimensional $C^2$ curve $\ell^2(L^p(\mathbb{R}^2))$ decoupling.
-/

@[expose] public section

open Set Function Filter MeasureTheory Complex
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace MeasureTheory

/-! ### Mixed-Norm Riesz–Thorin Interpolation Between $\ell^2(L^2)$ and $\ell^2(L^6)$ -/

section MixedRieszThorin

private noncomputable def rtpPowSign (w c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * Complex.exp (w * (Real.log ‖c‖ : ℂ))

private lemma rtpPowSign_one (c : ℂ) : rtpPowSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [rtpPowSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [rtpPowSign, one_mul, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]

private lemma rtpPowSign_zero_right (w : ℂ) : rtpPowSign w 0 = 0 := by simp [rtpPowSign]

private lemma norm_rtpPowSign_le (w c : ℂ) : ‖rtpPowSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [rtpPowSign_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [rtpPowSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private lemma norm_rtpPowSign_le_exp (w c : ℂ) :
    ‖rtpPowSign w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [rtpPowSign_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [rtpPowSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul]
    gcongr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

private noncomputable def rtpFiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (c : ℂ) : SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (u ⁻¹' {c})

private lemma rtpFiberInd_apply {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    rtpFiberInd u c x = if u x = c then 1 else 0 := by
  simp only [rtpFiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c),
    SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private lemma smul_rtpFiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (a c : ℂ) :
    a • rtpFiberInd u c = (SimpleFunc.const γ a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [rtpFiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

private lemma map_eq_sum_rtpFiberInd_filter {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) {ψ : ℂ → ℂ} (hψ0 : ψ 0 = 0) :
    u.map ψ = ∑ c ∈ u.range.filter (· ≠ 0), ψ c • rtpFiberInd u c := by
  have hall : u.map ψ = ∑ c ∈ u.range, ψ c • rtpFiberInd u c := by
    simp_rw [smul_rtpFiberInd]
    exact u.map_eq_sum_restrict_const ψ
  rw [hall, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c = 0
  · simp [hc, hψ0]
  · simp [hc]

private lemma map_apply_eq_sum_rtpFiberInd_filter {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) {ψ : ℂ → ℂ} (hψ0 : ψ 0 = 0) (x : γ) :
    u.map ψ x = ∑ c ∈ u.range.filter (· ≠ 0), ψ c * rtpFiberInd u c x := by
  have hall : u.map ψ x = ∑ c ∈ u.range, ψ c * rtpFiberInd u c x := by
    rw [u.map_apply_eq_sum_restrict_const]
    simp_rw [← smul_rtpFiberInd, _root_.smul_apply, smul_eq_mul]
  rw [hall, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c = 0
  · simp [hc, hψ0]
  · simp [hc]

private lemma memLp_rtpFiberInd_of_memLp {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (u : SimpleFunc γ ℂ) {s : ℝ≥0∞} (hu : MemLp (u : γ → ℂ) s ρ) {c : ℂ}
    (hc : c ≠ 0) :
    MemLp (rtpFiberInd u c : γ → ℂ) s ρ := by
  refine hu.of_le_mul (rtpFiberInd u c).aestronglyMeasurable (c := ‖c‖⁻¹)
    (Eventually.of_forall fun x ↦ ?_)
  rw [rtpFiberInd_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]
  · simp only [norm_zero]
    positivity

private lemma map_rtpPowSign_one {γ : Type*} [MeasurableSpace γ] (u : SimpleFunc γ ℂ) :
    u.map (rtpPowSign 1) = u :=
  SimpleFunc.ext fun x ↦ rtpPowSign_one (u x)

private lemma integrable_simpleFunc_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (t : Finset ι) (a : ι → ℂ) (v : ι → SimpleFunc α ℂ)
    (hv : ∀ i ∈ t, Integrable (v i : α → ℂ) μ) :
    Integrable ((∑ i ∈ t, a i • v i : SimpleFunc α ℂ) : α → ℂ) μ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, FunLike.coe_zero]
    exact integrable_zero _ _ _
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, FunLike.coe_add, FunLike.coe_smul]
    exact ((hv k (Finset.mem_insert_self k s)).smul (a k)).add
      (ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))

private lemma linear_map_simpleFunc_sum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : (α → ℂ) → (β → ℂ))
    (h0 : T 0 = 0)
    (hsmul : ∀ (a : ℂ) (f : α → ℂ), T (a • f) = a • T f)
    (hadd : ∀ f₁ f₂ : α → ℂ, Integrable f₁ μ → Integrable f₂ μ →
      T (f₁ + f₂) = T f₁ + T f₂)
    {ι : Type*} (t : Finset ι) (a : ι → ℂ) (v : ι → SimpleFunc α ℂ)
    (hv : ∀ i ∈ t, Integrable (v i : α → ℂ) μ) :
    T ((∑ i ∈ t, a i • v i : SimpleFunc α ℂ) : α → ℂ) =
      ∑ i ∈ t, a i • T (v i : α → ℂ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, FunLike.coe_zero] using h0
  | @insert k s hk ih =>
    have hvs : ∀ i ∈ s, Integrable (v i : α → ℂ) μ := fun i hi ↦
      hv i (Finset.mem_insert_of_mem hi)
    have hint_k : Integrable ((a k • v k : SimpleFunc α ℂ) : α → ℂ) μ := by
      rw [FunLike.coe_smul]
      exact (hv k (Finset.mem_insert_self k s)).smul (a k)
    have hint_s : Integrable ((∑ i ∈ s, a i • v i : SimpleFunc α ℂ) : α → ℂ) μ :=
      integrable_simpleFunc_sum s a v hvs
    rw [Finset.sum_insert hk, Finset.sum_insert hk, FunLike.coe_add,
      hadd _ _ hint_k hint_s, FunLike.coe_smul, hsmul, ih hvs]

private lemma finsetLpMixedNorm_two_const_smul {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (p : ℝ≥0∞) (c : ℂ) (f : ι → α → ℂ) :
    finsetLpMixedNorm s 2 p (fun i ↦ c • f i) μ =
      ‖c‖ₑ * finsetLpMixedNorm s 2 p f μ := by
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  have hterm : ∀ i ∈ s,
      eLpNorm (c • f i) p μ ^ (2 : ℝ) =
        ‖c‖ₑ ^ (2 : ℝ) * eLpNorm (f i) p μ ^ (2 : ℝ) :=
    fun i _ ↦ by rw [eLpNorm_const_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

private lemma single_le_finsetLpMixedNorm_two {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {p : ℝ≥0∞} {f : ι → α → ℂ} {j : ι} (hj : j ∈ s) :
    eLpNorm (f j) p μ ≤ finsetLpMixedNorm s 2 p f μ := by
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  calc eLpNorm (f j) p μ
      = (eLpNorm (f j) p μ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ (∑ i ∈ s, eLpNorm (f i) p μ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow
          (Finset.single_le_sum (f := fun i ↦ eLpNorm (f i) p μ ^ (2 : ℝ))
            (fun _ _ ↦ zero_le) hj) (by positivity)

private lemma finsetLpMixedNorm_two_single {N : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (p : ℝ≥0∞) (j : Fin N) (u : SimpleFunc α ℂ) :
    finsetLpMixedNorm Finset.univ 2 p
      (fun i : Fin N ↦ ((if i = j then u else 0 : SimpleFunc α ℂ) : α → ℂ)) μ =
      eLpNorm (u : α → ℂ) p μ := by
  classical
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  have hsum : ∑ i : Fin N,
      eLpNorm ((if i = j then u else 0 : SimpleFunc α ℂ) : α → ℂ) p μ ^ (2 : ℝ) =
      eLpNorm (u : α → ℂ) p μ ^ (2 : ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum, ← ENNReal.rpow_mul]
  norm_num

private lemma eLpNorm_single_le_of_sum_bound {N : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {L : Fin N → (α → ℂ) → (β → ℂ)} (h0 : ∀ j, L j 0 = 0)
    {s : ℝ≥0∞} {M : ℝ≥0}
    (hM : ∀ g : Fin N → SimpleFunc α ℂ,
      eLpNorm (∑ j : Fin N, L j (g j)) s ν ≤
        (M : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 s (fun j ↦ (g j : α → ℂ)) μ)
    (j : Fin N) (u : SimpleFunc α ℂ) :
    eLpNorm (L j (u : α → ℂ)) s ν ≤ (M : ℝ≥0∞) * eLpNorm (u : α → ℂ) s μ := by
  classical
  let g : Fin N → SimpleFunc α ℂ := fun i ↦ if i = j then u else 0
  have hsum : ∑ i : Fin N, L i (g i) = L j (u : α → ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp [g]
    · intro i _ hij; simp [g, hij, h0 i]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h := hM g
  rwa [hsum, finsetLpMixedNorm_two_single s j u] at h

private lemma enorm_integral_mul_le_of_conj {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {u v : β → ℂ} :
    ‖∫ y, u y * v y ∂ν‖ₑ ≤ eLpNorm u p ν * eLpNorm v q ν :=
  TauCeti.enorm_integral_mul_le

/-- Core mixed-norm Riesz–Thorin estimate with explicit `HolderConjugate` instance in scope. -/
private theorem eLpNorm_sum_le_of_l2_l6_bounds_aux {N : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {L : Fin N → (α → ℂ) → (β → ℂ)}
    (h0 : ∀ j, L j 0 = 0)
    (hsmul : ∀ j (c : ℂ) (f : α → ℂ), L j (c • f) = c • L j f)
    (hadd : ∀ j (f₁ f₂ : α → ℂ), Integrable f₁ μ → Integrable f₂ μ →
      L j (f₁ + f₂) = L j f₁ + L j f₂)
    {M₀ M₁ : ℝ≥0} (hM₀_pos : 0 < M₀) (hM₁_pos : 0 < M₁)
    (hM₀ : ∀ g : Fin N → SimpleFunc α ℂ,
      eLpNorm (∑ j : Fin N, L j (g j)) 2 ν ≤
        (M₀ : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 2 (fun j ↦ (g j : α → ℂ)) μ)
    (hM₁ : ∀ g : Fin N → SimpleFunc α ℂ,
      eLpNorm (∑ j : Fin N, L j (g j)) 6 ν ≤
        (M₁ : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 6 (fun j ↦ (g j : α → ℂ)) μ)
    {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6)
    [hp_conj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1)))]
    (g : Fin N → SimpleFunc α ℂ) :
    let θ : ℝ := 3 * (1 / 2 - 1 / p)
    eLpNorm (∑ j : Fin N, L j (g j)) (ENNReal.ofReal p) ν ≤
      ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
        finsetLpMixedNorm Finset.univ 2 (ENNReal.ofReal p) (fun j ↦ (g j : α → ℂ)) μ := by
  classical
  intro θ
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  set p' : ℝ := p / (p - 1)
  set p'E : ℝ≥0∞ := ENNReal.ofReal p'
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp'_pos : 0 < p' := div_pos hp_pos hp1
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpE_top : pE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp'E0 : p'E ≠ 0 := (ENNReal.ofReal_pos.mpr hp'_pos).ne'
  have hp'E_top : p'E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hθ0 : 0 < θ := by
    have : 1 / p < 1 / (2 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hp2
    dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by
    have : 1 / (6 : ℝ) < 1 / p := one_div_lt_one_div_of_lt hp_pos hp6
    dsimp only [θ]; linarith
  have hMθ_pos : (0 : ℝ≥0) < M₀ ^ (1 - θ) * M₁ ^ θ :=
    mul_pos (NNReal.rpow_pos hM₀_pos) (NNReal.rpow_pos hM₁_pos)
  by_cases htop : finsetLpMixedNorm Finset.univ 2 pE (fun j ↦ (g j : α → ℂ)) μ = ⊤
  · rw [htop, ENNReal.mul_top (by exact_mod_cast hMθ_pos.ne')]
    exact le_top
  -- Step 1: Three-lines bound for normalized simple family `u` and simple test function `v`.
  have hnorm_one : ∀ (u : Fin N → SimpleFunc α ℂ) (v : SimpleFunc β ℂ),
      finsetLpMixedNorm Finset.univ 2 pE (fun j ↦ (u j : α → ℂ)) μ ≤ 1 →
      eLpNorm (v : β → ℂ) p'E ν ≤ 1 →
      ‖∫ y, (∑ j : Fin N, L j (u j)) y * v y ∂ν‖ ≤
        (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
    intro u v hu hv
    let P : ℂ → ℂ := fun z ↦ (p : ℂ) * ((1 - z) / 2 + z / 6)
    let Q : ℂ → ℂ := fun z ↦ (p' : ℂ) * ((1 - z) / 2 + 5 * z / 6)
    have hP_re : ∀ z : ℂ, (P z).re = p * ((1 - z.re) / 2 + z.re / 6) := fun z ↦ by
      simp [P]
    have hQ_re : ∀ z : ℂ, (Q z).re = p' * ((1 - z.re) / 2 + 5 * z.re / 6) := fun z ↦ by
      simp [Q]
    have hP_θ : P (θ : ℂ) = 1 := by
      have hreal : p * ((1 - θ) / 2 + θ / 6) = 1 := by
        dsimp only [θ]; field_simp [hp_pos.ne']; ring
      have hcast : ((p * ((1 - θ) / 2 + θ / 6) : ℝ) : ℂ) = 1 := by exact_mod_cast hreal
      simpa [P] using hcast
    have hQ_θ : Q (θ : ℂ) = 1 := by
      have hreal : p' * ((1 - θ) / 2 + 5 * θ / 6) = 1 := by
        dsimp only [p', θ]; field_simp [hp_pos.ne', hp1.ne']; ring
      have hcast : ((p' * ((1 - θ) / 2 + 5 * θ / 6) : ℝ) : ℂ) = 1 := by exact_mod_cast hreal
      simpa [Q] using hcast
    have hu_le1 : ∀ j : Fin N, eLpNorm (u j : α → ℂ) pE μ ≤ 1 := fun j ↦
      (single_le_finsetLpMixedNorm_two (Finset.mem_univ j)).trans hu
    have hu_mem2 : ∀ j : Fin N, MemLp (u j : α → ℂ) 2 μ := fun j ↦
      (SimpleFunc.memLp_iff ENNReal.ofNat_ne_top).2
        ((SimpleFunc.memLp_iff hpE_top).1
          ((memLp_iff_eLpNorm_of_ne_zero hpE0).2 ((hu_le1 j).trans_lt ENNReal.one_lt_top)))
    have hu_int : ∀ j : Fin N, Integrable (u j : α → ℂ) μ := fun j ↦
      (SimpleFunc.memLp_iff_integrable ENNReal.ofNat_ne_top).1 (hu_mem2 j)
    have hv_mem2 : MemLp (v : β → ℂ) 2 ν :=
      (SimpleFunc.memLp_iff ENNReal.ofNat_ne_top).2
        ((SimpleFunc.memLp_iff hp'E_top).1
          ((memLp_iff_eLpNorm_of_ne_zero hp'E0).2 (hv.trans_lt ENNReal.one_lt_top)))
    let a : Fin N → ℝ := fun j ↦ (eLpNorm (u j : α → ℂ) pE μ).toReal
    have ha_nn : ∀ j, 0 ≤ a j := fun _ ↦ ENNReal.toReal_nonneg
    have ha_ofReal : ∀ j, ENNReal.ofReal (a j) = eLpNorm (u j : α → ℂ) pE μ := fun j ↦
      ENNReal.ofReal_toReal ((hu_le1 j).trans_lt ENNReal.one_lt_top).ne
    let w : Fin N → ℂ → ℂ := fun j z ↦
      if a j = 0 then 0 else Complex.exp ((1 - P z) * (Real.log (a j) : ℂ))
    let uz : ℂ → Fin N → SimpleFunc α ℂ :=
      fun z j ↦ w j z • (u j).map (rtpPowSign (P z))
    let vz : ℂ → SimpleFunc β ℂ := fun z ↦ v.map (rtpPowSign (Q z))
    have hfib_int : ∀ j : Fin N, ∀ c ∈ (u j).range.filter (· ≠ 0),
        Integrable (rtpFiberInd (u j) c : α → ℂ) μ := fun j c hc ↦
      (SimpleFunc.memLp_iff_integrable ENNReal.ofNat_ne_top).1
        (memLp_rtpFiberInd_of_memLp (u j) (hu_mem2 j) (Finset.mem_filter.mp hc).2)
    have hpair_int : ∀ j : Fin N, ∀ c ∈ (u j).range.filter (· ≠ 0),
        ∀ d ∈ v.range.filter (· ≠ 0),
        Integrable (fun y ↦ L j (rtpFiberInd (u j) c : α → ℂ) y *
          rtpFiberInd v d y) ν := by
      intro j c hc d hd
      have hfc2 : MemLp (rtpFiberInd (u j) c : α → ℂ) 2 μ :=
        memLp_rtpFiberInd_of_memLp (u j) (hu_mem2 j) (Finset.mem_filter.mp hc).2
      have hL2 : MemLp (L j (rtpFiberInd (u j) c : α → ℂ)) 2 ν :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
          ((eLpNorm_single_le_of_sum_bound h0 hM₀ j _).trans_lt
            (ENNReal.mul_lt_top ENNReal.coe_lt_top hfc2.eLpNorm_lt_top))
      have hvd2 : MemLp (rtpFiberInd v d : β → ℂ) 2 ν :=
        memLp_rtpFiberInd_of_memLp v hv_mem2 (Finset.mem_filter.mp hd).2
      exact hL2.integrable_mul hvd2
    let I : Fin N → ℂ → ℂ → ℂ := fun j c d ↦
      ∫ y, L j (rtpFiberInd (u j) c : α → ℂ) y * rtpFiberInd v d y ∂ν
    let Φ : ℂ → ℂ := fun z ↦
      ∑ j : Fin N, ∑ c ∈ (u j).range.filter (· ≠ 0), ∑ d ∈ v.range.filter (· ≠ 0),
        w j z * rtpPowSign (P z) c * rtpPowSign (Q z) d * I j c d
    have hΦ_eq : ∀ z : ℂ, Φ z = ∫ y, (∑ j : Fin N, L j (uz z j)) y * vz z y ∂ν := by
      intro z
      have hLuz : ∀ j : Fin N, L j (uz z j : α → ℂ) =
          ∑ c ∈ (u j).range.filter (· ≠ 0),
            (w j z * rtpPowSign (P z) c) • L j (rtpFiberInd (u j) c : α → ℂ) := by
        intro j
        have hmap : (u j).map (rtpPowSign (P z)) =
            ∑ c ∈ (u j).range.filter (· ≠ 0), rtpPowSign (P z) c • rtpFiberInd (u j) c :=
          map_eq_sum_rtpFiberInd_filter (u j) (rtpPowSign_zero_right _)
        change L j ((w j z • (u j).map (rtpPowSign (P z)) : SimpleFunc α ℂ) : α → ℂ) = _
        rw [FunLike.coe_smul, hsmul, hmap,
          linear_map_simpleFunc_sum (L j) (h0 j) (hsmul j) (hadd j) _ _ _ (hfib_int j),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_smul]
      have hpoint : ∀ y : β, (∑ j : Fin N, L j (uz z j)) y * vz z y =
          ∑ j : Fin N, ∑ c ∈ (u j).range.filter (· ≠ 0),
            ∑ d ∈ v.range.filter (· ≠ 0),
              (w j z * rtpPowSign (P z) c * rtpPowSign (Q z) d) *
                (L j (rtpFiberInd (u j) c : α → ℂ) y * rtpFiberInd v d y) := by
        intro y
        rw [Finset.sum_apply, map_apply_eq_sum_rtpFiberInd_filter v (rtpPowSign_zero_right _),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hLuz j, Finset.sum_apply, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hpoint]
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun c hc ↦
        integrable_finsetSum _ fun d hd ↦ (hpair_int j c hc d hd).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun d hd ↦
        (hpair_int j c hc d hd).const_mul _]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [integral_finsetSum _ fun d hd ↦ (hpair_int j c hc d hd).const_mul _]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_const_mul]
    have hdiff : Differentiable ℂ Φ := by
      refine Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun c _ ↦
        Differentiable.fun_sum fun d _ ↦ ?_
      have hwj : Differentiable ℂ (w j) := by
        by_cases haj : a j = 0
        · simp only [w, haj, ↓reduceIte]; exact differentiable_const 0
        · simp only [w, haj, ↓reduceIte, P]; fun_prop
      have hPc : Differentiable ℂ fun z ↦ rtpPowSign (P z) c := by
        simp only [rtpPowSign, P]; fun_prop
      have hQd : Differentiable ℂ fun z ↦ rtpPowSign (Q z) d := by
        simp only [rtpPowSign, Q]; fun_prop
      exact ((hwj.mul hPc).mul hQd).mul (differentiable_const _)
    have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      refine ⟨∑ j : Fin N, ∑ c ∈ (u j).range.filter (· ≠ 0),
        ∑ d ∈ v.range.filter (· ≠ 0),
          Real.exp ((1 + p / 2) * |Real.log (a j)|) *
            Real.exp ((p / 2) * |Real.log ‖c‖|) *
            Real.exp (p' * |Real.log ‖d‖|) * ‖I j c d‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : 0 ≤ z.re := hz.1
      have hz1 : z.re ≤ 1 := hz.2
      have hPre_le : |(P z).re| ≤ p / 2 := by
        rw [hP_re, abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
      have hQre_le : |(Q z).re| ≤ p' := by
        rw [hQ_re, abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)))
      rw [norm_mul, norm_mul, norm_mul]
      have hw_bd : ‖w j z‖ ≤ Real.exp ((1 + p / 2) * |Real.log (a j)|) := by
        dsimp only [w]
        split_ifs with haj
        · rw [norm_zero]; exact (Real.exp_pos _).le
        · rw [Complex.norm_exp]
          gcongr
          simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          have habs : |1 - (P z).re| ≤ 1 + p / 2 := by
            calc |1 - (P z).re| ≤ |1| + |(P z).re| := abs_sub _ _
              _ ≤ 1 + p / 2 := by rw [abs_one]; linarith
          calc (1 - (P z).re) * Real.log (a j)
              ≤ |(1 - (P z).re) * Real.log (a j)| := le_abs_self _
            _ = |1 - (P z).re| * |Real.log (a j)| := abs_mul _ _
            _ ≤ (1 + p / 2) * |Real.log (a j)| :=
                mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      have hP_bd : ‖rtpPowSign (P z) c‖ ≤ Real.exp ((p / 2) * |Real.log ‖c‖|) :=
        (norm_rtpPowSign_le_exp _ _).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hPre_le (abs_nonneg _)))
      have hQ_bd : ‖rtpPowSign (Q z) d‖ ≤ Real.exp (p' * |Real.log ‖d‖|) :=
        (norm_rtpPowSign_le_exp _ _).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hQre_le (abs_nonneg _)))
      gcongr
    have hbd_uz : ∀ {z : ℂ} {s : ℝ≥0∞}, 0 ≤ (P z).re →
        s⁻¹ = ENNReal.ofReal (P z).re * pE⁻¹ →
        finsetLpMixedNorm Finset.univ 2 s (fun j ↦ (uz z j : α → ℂ)) μ ≤ 1 := by
      intro z s hPre hs
      have hj_bd : ∀ j : Fin N,
          eLpNorm (uz z j : α → ℂ) s μ ≤ eLpNorm (u j : α → ℂ) pE μ := by
        intro j
        by_cases haj : a j = 0
        · have hzero : uz z j = 0 := by simp [uz, w, haj]
          rw [hzero, FunLike.coe_zero, eLpNorm_zero]
          exact zero_le
        · have haj_pos : 0 < a j := lt_of_le_of_ne (ha_nn j) (Ne.symm haj)
          have hw_norm : ‖w j z‖ = (a j) ^ (1 - (P z).re) := by
            simp only [w, haj, ↓reduceIte, Complex.norm_exp, Complex.mul_re, Complex.sub_re,
              Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
              Real.rpow_def_of_pos haj_pos, mul_comm]
          have hmap_bd : eLpNorm ((u j).map (rtpPowSign (P z)) : α → ℂ) s μ ≤
              eLpNorm (u j : α → ℂ) pE μ ^ (P z).re :=
            TauCeti.eLpNorm_le_eLpNorm_rpow hPre ((u j).map _).aestronglyMeasurable hs
              (Eventually.of_forall fun x ↦ norm_rtpPowSign_le (P z) (u j x))
          calc eLpNorm (uz z j : α → ℂ) s μ
              = ‖w j z‖ₑ * eLpNorm ((u j).map (rtpPowSign (P z)) : α → ℂ) s μ := by
                change eLpNorm ((w j z • (u j).map (rtpPowSign (P z)) :
                  SimpleFunc α ℂ) : α → ℂ) s μ = _
                rw [FunLike.coe_smul, eLpNorm_const_smul]
            _ ≤ ‖w j z‖ₑ * (eLpNorm (u j : α → ℂ) pE μ ^ (P z).re) := by gcongr
            _ = ENNReal.ofReal ((a j) ^ (1 - (P z).re)) *
                  ENNReal.ofReal ((a j) ^ (P z).re) := by
                rw [← ofReal_norm, hw_norm, ← ha_ofReal j,
                  ENNReal.ofReal_rpow_of_pos haj_pos]
            _ = ENNReal.ofReal ((a j) ^ (1 - (P z).re) * (a j) ^ (P z).re) :=
                (ENNReal.ofReal_mul (Real.rpow_nonneg haj_pos.le _)).symm
            _ = ENNReal.ofReal (a j) := by
                rw [← Real.rpow_add haj_pos, sub_add_cancel, Real.rpow_one]
            _ = eLpNorm (u j : α → ℂ) pE μ := ha_ofReal j
      calc finsetLpMixedNorm Finset.univ 2 s (fun j ↦ (uz z j : α → ℂ)) μ
          ≤ finsetLpMixedNorm Finset.univ 2 pE (fun j ↦ (u j : α → ℂ)) μ := by
            rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
              finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
              show (2 : ℝ≥0∞).toReal = 2 by simp]
            exact ENNReal.rpow_le_rpow
              (Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (hj_bd j) (by positivity))
              (by positivity)
        _ ≤ 1 := hu
    have hbd_vz : ∀ {z : ℂ} {s : ℝ≥0∞}, 0 ≤ (Q z).re →
        s⁻¹ = ENNReal.ofReal (Q z).re * p'E⁻¹ →
        eLpNorm (vz z : β → ℂ) s ν ≤ 1 := fun {z s} hQre hs ↦
      (TauCeti.eLpNorm_le_eLpNorm_rpow hQre (vz z).aestronglyMeasurable hs
        (Eventually.of_forall fun y ↦ norm_rtpPowSign_le (Q z) (v y))).trans
        (ENNReal.rpow_le_one hv hQre)
    have hb₀ : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (M₀ : ℝ) := by
      intro z hz
      have hzr : z.re = 0 := hz
      rw [hΦ_eq z]
      have hP0 : (P z).re = p / 2 := by rw [hP_re, hzr]; ring
      have hQ0 : (Q z).re = p' / 2 := by rw [hQ_re, hzr]; ring
      have h2P : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (P z).re * pE⁻¹ := by
        rw [hP0]
        change (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (p / 2) * (ENNReal.ofReal p)⁻¹
        rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_mul (by positivity)]
        have : p / 2 * p⁻¹ = (2 : ℝ)⁻¹ := by field_simp [hp_pos.ne']
        rw [this, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      have h2Q : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Q z).re * p'E⁻¹ := by
        rw [hQ0]
        change (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (p' / 2) * (ENNReal.ofReal p')⁻¹
        rw [← ENNReal.ofReal_inv_of_pos hp'_pos, ← ENNReal.ofReal_mul (by positivity)]
        have : p' / 2 * p'⁻¹ = (2 : ℝ)⁻¹ := by field_simp [hp'_pos.ne']
        rw [this, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      have hen : ‖∫ y, (∑ j : Fin N, L j (uz z j)) y * vz z y ∂ν‖ₑ ≤
          (M₀ : ℝ≥0∞) := by
        calc ‖∫ y, (∑ j : Fin N, L j (uz z j)) y * vz z y ∂ν‖ₑ
            ≤ eLpNorm (∑ j : Fin N, L j (uz z j)) 2 ν * eLpNorm (vz z : β → ℂ) 2 ν :=
              TauCeti.enorm_integral_mul_le
          _ ≤ ((M₀ : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 2
                (fun j ↦ (uz z j : α → ℂ)) μ) * 1 := by
              gcongr
              · exact hM₀ (uz z)
              · exact hbd_vz (by rw [hQ0]; positivity) h2Q
          _ ≤ (M₀ : ℝ≥0∞) * 1 * 1 := by
              gcongr
              exact hbd_uz (by rw [hP0]; positivity) h2P
          _ = (M₀ : ℝ≥0∞) := by simp
      exact_mod_cast eNorm_le_coe.1 hen
    have hb₁ : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (M₁ : ℝ) := by
      intro z hz
      have hzr : z.re = 1 := hz
      rw [hΦ_eq z]
      have hP1 : (P z).re = p / 6 := by rw [hP_re, hzr]; ring
      have hQ1 : (Q z).re = 5 * p' / 6 := by rw [hQ_re, hzr]; ring
      have h6P : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (P z).re * pE⁻¹ := by
        rw [hP1]
        change (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (p / 6) * (ENNReal.ofReal p)⁻¹
        rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_mul (by positivity)]
        have : p / 6 * p⁻¹ = (6 : ℝ)⁻¹ := by field_simp [hp_pos.ne']
        rw [this, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      have h6Q : (ENNReal.ofReal (6 / 5))⁻¹ = ENNReal.ofReal (Q z).re * p'E⁻¹ := by
        rw [hQ1]
        change (ENNReal.ofReal (6 / 5))⁻¹ =
          ENNReal.ofReal (5 * p' / 6) * (ENNReal.ofReal p')⁻¹
        rw [← ENNReal.ofReal_inv_of_pos hp'_pos, ← ENNReal.ofReal_mul (by positivity)]
        have : 5 * p' / 6 * p'⁻¹ = (6 / 5 : ℝ)⁻¹ := by field_simp [hp'_pos.ne']
        rw [this, ENNReal.ofReal_inv_of_pos (by norm_num)]
      have h6_conj : (6 : ℝ≥0∞).HolderConjugate (ENNReal.ofReal (6 / 5)) := by
        have hr : Real.HolderConjugate 6 (6 / 5) :=
          Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
        simpa [ENNReal.ofReal_ofNat] using hr.ennrealOfReal
      have hen : ‖∫ y, (∑ j : Fin N, L j (uz z j)) y * vz z y ∂ν‖ₑ ≤
          (M₁ : ℝ≥0∞) := by
        calc ‖∫ y, (∑ j : Fin N, L j (uz z j)) y * vz z y ∂ν‖ₑ
            ≤ eLpNorm (∑ j : Fin N, L j (uz z j)) 6 ν *
                eLpNorm (vz z : β → ℂ) (ENNReal.ofReal (6 / 5)) ν :=
              @enorm_integral_mul_le_of_conj β _ ν 6 (ENNReal.ofReal (6 / 5)) h6_conj _ _
          _ ≤ ((M₁ : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 6
                (fun j ↦ (uz z j : α → ℂ)) μ) * 1 := by
              gcongr
              · exact hM₁ (uz z)
              · exact hbd_vz (by rw [hQ1]; positivity) h6Q
          _ ≤ (M₁ : ℝ≥0∞) * 1 * 1 := by
              gcongr
              exact hbd_uz (by rw [hP1]; positivity) h6P
          _ = (M₁ : ℝ≥0∞) := by simp
      exact_mod_cast eNorm_le_coe.1 hen
    have hkey := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
        hθ0.le, hθ1.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
    have hθ_ae : (∑ j : Fin N, L j (uz (θ : ℂ) j)) =ᵐ[ν] ∑ j : Fin N, L j (u j) := by
      have hj_ae : ∀ j : Fin N,
          L j (uz (θ : ℂ) j : α → ℂ) =ᵐ[ν] L j (u j : α → ℂ) := by
        intro j
        by_cases haj : a j = 0
        · have hzero_p : eLpNorm (u j : α → ℂ) pE μ = 0 := by
            rw [← ha_ofReal j, haj, ENNReal.ofReal_zero]
          have huj0 : (u j : α → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hpE0).1 hzero_p
          have hL0 : eLpNorm (L j (u j : α → ℂ)) 2 ν = 0 :=
            nonpos_iff_eq_zero.1 ((eLpNorm_single_le_of_sum_bound h0 hM₀ j (u j)).trans_eq
              (by rw [eLpNorm_congr_ae huj0, eLpNorm_zero, mul_zero]))
          have hLae : L j (u j : α → ℂ) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff two_ne_zero).1 hL0
          have huz0 : uz (θ : ℂ) j = 0 := by simp [uz, w, haj]
          rw [huz0, FunLike.coe_zero, h0 j]
          exact hLae.symm
        · have hw1 : w j (θ : ℂ) = 1 := by simp [w, haj, hP_θ]
          have huz_eq : uz (θ : ℂ) j = u j := by
            simp [uz, hw1, hP_θ, map_rtpPowSign_one]
          rw [huz_eq]
      filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).2
        fun j _ ↦ hj_ae j] with y hy
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hy j (Finset.mem_univ j)
    have hΦ_θ : Φ (θ : ℂ) = ∫ y, (∑ j : Fin N, L j (u j)) y * v y ∂ν := by
      rw [hΦ_eq (θ : ℂ)]
      have hv_eq : vz (θ : ℂ) = v := by simp [vz, hQ_θ, map_rtpPowSign_one]
      rw [hv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hθ_ae] with y hy
      rw [hy]
    rw [hΦ_θ] at hkey
    simpa using hkey
  -- Step 2: Membership of `∑ j, L j (g j)` in `L^p(ν)` via `L^2 ∩ L^6`.
  have hLg_memp : MemLp (∑ j : Fin N, L j (g j)) pE ν := by
    have hg_mem2 : ∀ j : Fin N, MemLp (g j : α → ℂ) 2 μ := fun j ↦
      (SimpleFunc.memLp_iff ENNReal.ofNat_ne_top).2
        ((SimpleFunc.memLp_iff hpE_top).1
          ((memLp_iff_eLpNorm_of_ne_zero hpE0).2 (lt_of_le_of_lt
            (single_le_finsetLpMixedNorm_two (f := fun i ↦ (g i : α → ℂ))
              (Finset.mem_univ j))
            (lt_top_iff_ne_top.mpr htop))))
    have hg_mem6 : ∀ j : Fin N, MemLp (g j : α → ℂ) 6 μ := fun j ↦
      (SimpleFunc.memLp_iff ENNReal.ofNat_ne_top).2
        ((SimpleFunc.memLp_iff ENNReal.ofNat_ne_top).1 (hg_mem2 j))
    have h2 : MemLp (∑ j : Fin N, L j (g j)) 2 ν := by
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        ((hM₀ g).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.mpr fun j _ ↦
          ENNReal.rpow_lt_top_of_nonneg (by positivity) (hg_mem2 j).eLpNorm_ne_top).ne
    have h6 : MemLp (∑ j : Fin N, L j (g j)) 6 ν := by
      refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
        ((hM₁ g).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.mpr fun j _ ↦
          ENNReal.rpow_lt_top_of_nonneg (by positivity) (hg_mem6 j).eLpNorm_ne_top).ne
    set F : β → ℂ := ∑ j : Fin N, L j (g j)
    have hmeas : AEStronglyMeasurable F ν := h2.aestronglyMeasurable
    have hint2 : ∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
      have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas
      have hpow : eLpNorm F 2 ν ^ (2 : ℝ) = ∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ) ∂ν := by
        rw [heq, show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul]
        norm_num
      rw [← hpow]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h2.eLpNorm_ne_top
    have hint6 : ∫⁻ y, ‖F y‖ₑ ^ (6 : ℝ) ∂ν < ⊤ := by
      have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (6 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hmeas
      have hpow : eLpNorm F 6 ν ^ (6 : ℝ) = ∫⁻ y, ‖F y‖ₑ ^ (6 : ℝ) ∂ν := by
        rw [heq, show (6 : ℝ≥0∞).toReal = 6 by simp, ← ENNReal.rpow_mul]
        norm_num
      rw [← hpow]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h6.eLpNorm_ne_top
    have hintp : ∫⁻ y, ‖F y‖ₑ ^ p ∂ν < ⊤ := by
      have hpt : ∀ y,
          ‖F y‖ₑ ^ p ≤ ‖F y‖ₑ ^ (2 : ℝ) + ‖F y‖ₑ ^ (6 : ℝ) := fun y ↦ by
        rcases le_total ‖F y‖ₑ 1 with hy | hy
        · exact (ENNReal.rpow_le_rpow_of_exponent_ge hy hp2.le).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_le hy hp6.le).trans le_add_self
      calc ∫⁻ y, ‖F y‖ₑ ^ p ∂ν
          ≤ ∫⁻ y, (‖F y‖ₑ ^ (2 : ℝ) + ‖F y‖ₑ ^ (6 : ℝ)) ∂ν :=
            lintegral_mono hpt
        _ = (∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ) ∂ν) + ∫⁻ y, ‖F y‖ₑ ^ (6 : ℝ) ∂ν :=
            lintegral_add_left' (hmeas.eNorm.pow_const (2 : ℝ)) _
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨hint2, hint6⟩
    refine (memLp_iff_eLpNorm_of_ne_zero hpE0).2 ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hmeas,
      show pE.toReal = p from ENNReal.toReal_ofReal hp_pos.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hintp.ne
  -- Step 3: Duality against simple functions `v ∈ L^{p'}(ν)`.
  refine hLg_memp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := p'E) hpE_top
    fun v hv_mem ↦ ?_
  set A := finsetLpMixedNorm Finset.univ 2 pE (fun j ↦ (g j : α → ℂ)) μ
  set B := eLpNorm (v : β → ℂ) p'E ν
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hLg0 : (∑ j : Fin N, L j (g j)) =ᵐ[ν] 0 := by
      have hj0 : ∀ j : Fin N, L j (g j : α → ℂ) =ᵐ[ν] 0 := fun j ↦ by
        have hgp0 : eLpNorm (g j : α → ℂ) pE μ = 0 :=
          nonpos_iff_eq_zero.1 ((single_le_finsetLpMixedNorm_two (Finset.mem_univ j)).trans_eq hA0)
        have hgae : (g j : α → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hpE0).1 hgp0
        have hL0 : eLpNorm (L j (g j : α → ℂ)) 2 ν = 0 :=
          nonpos_iff_eq_zero.1 ((eLpNorm_single_le_of_sum_bound h0 hM₀ j (g j)).trans_eq
            (by rw [eLpNorm_congr_ae hgae, eLpNorm_zero, mul_zero]))
        exact (eLpNorm_eq_zero_iff two_ne_zero).1 hL0
      filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).2
        fun j _ ↦ hj0 j] with y hy
      simp only [Finset.sum_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ ↦ hy j (Finset.mem_univ j)
    rw [integral_eq_zero_of_ae (hLg0.mono fun y hy ↦ by simp [hy])]
    simp
  rcases eq_or_ne B 0 with hB0 | hB0
  · have hvae : (v : β → ℂ) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hp'E0).1 hB0
    rw [integral_eq_zero_of_ae (hvae.mono fun y hy ↦ by simp [hy])]
    simp
  have hB_top : B ≠ ⊤ := hv_mem.eLpNorm_ne_top
  set aR := A.toReal
  set bR := B.toReal
  have haR : 0 < aR := ENNReal.toReal_pos hA0 htop
  have hbR : 0 < bR := ENNReal.toReal_pos hB0 hB_top
  let u : Fin N → SimpleFunc α ℂ := fun j ↦ ((aR⁻¹ : ℝ) : ℂ) • g j
  let v' : SimpleFunc β ℂ := ((bR⁻¹ : ℝ) : ℂ) • v
  have hu_le : finsetLpMixedNorm Finset.univ 2 pE (fun j ↦ (u j : α → ℂ)) μ ≤ 1 := by
    have hcoe : (fun j ↦ (u j : α → ℂ)) =
        fun j ↦ ((aR⁻¹ : ℝ) : ℂ) • (g j : α → ℂ) := by
      ext j x; simp [u]
    rw [hcoe, finsetLpMixedNorm_two_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 haR.le), ENNReal.ofReal_inv_of_pos haR,
      ENNReal.ofReal_toReal htop, ENNReal.inv_mul_cancel hA0 htop]
  have hv'_le : eLpNorm (v' : β → ℂ) p'E ν ≤ 1 := by
    rw [show (v' : β → ℂ) = ((bR⁻¹ : ℝ) : ℂ) • (v : β → ℂ) from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hbR.le), ENNReal.ofReal_inv_of_pos hbR,
      ENNReal.ofReal_toReal hB_top, ENNReal.inv_mul_cancel hB0 hB_top]
  have hkey := hnorm_one u v' hu_le hv'_le
  have hscale : ∫ y, (∑ j : Fin N, L j (u j)) y * v' y ∂ν =
      ((aR⁻¹ * bR⁻¹ : ℝ) : ℂ) * ∫ y, (∑ j : Fin N, L j (g j)) y * v y ∂ν := by
    rw [← integral_const_mul]
    congr 1 with y
    have hLu : (∑ j : Fin N, L j (u j)) y =
        ((aR⁻¹ : ℝ) : ℂ) * (∑ j : Fin N, L j (g j)) y := by
      simp only [u, FunLike.coe_smul, hsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    rw [hLu]
    change (((aR⁻¹ : ℝ) : ℂ) * (∑ j : Fin N, L j (g j)) y) *
      (((bR⁻¹ : ℝ) : ℂ) * v y) = _
    push_cast
    ring
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hkey
  have hle : ‖∫ y, (∑ j : Fin N, L j (g j)) y * v y ∂ν‖ ≤
      (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * aR * bR := by
    refine ((le_div_iff₀' (by positivity)).2 hkey).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  calc ‖∫ y, (∑ j : Fin N, L j (g j)) y * v y ∂ν‖ₑ
      = ENNReal.ofReal ‖∫ y, (∑ j : Fin N, L j (g j)) y * v y ∂ν‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * aR * bR) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * A * B := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal htop, ENNReal.ofReal_toReal hB_top]
        congr 2
        rw [← NNReal.coe_rpow, ← NNReal.coe_rpow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

/-- **Mixed-norm Riesz–Thorin interpolation** between $\ell^2(L^2) \to L^2$ and
$\ell^2(L^6) \to L^6$ for a finite sum of linear operators on simple-function families
($2 < p < 6$). -/
theorem eLpNorm_sum_le_of_l2_l6_bounds {N : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {L : Fin N → (α → ℂ) → (β → ℂ)}
    (h0 : ∀ j, L j 0 = 0)
    (hsmul : ∀ j (c : ℂ) (f : α → ℂ), L j (c • f) = c • L j f)
    (hadd : ∀ j (f₁ f₂ : α → ℂ), Integrable f₁ μ → Integrable f₂ μ →
      L j (f₁ + f₂) = L j f₁ + L j f₂)
    {M₀ M₁ : ℝ≥0} (hM₀_pos : 0 < M₀) (hM₁_pos : 0 < M₁)
    (hM₀ : ∀ g : Fin N → SimpleFunc α ℂ,
      eLpNorm (∑ j : Fin N, L j (g j)) 2 ν ≤
        (M₀ : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 2 (fun j ↦ (g j : α → ℂ)) μ)
    (hM₁ : ∀ g : Fin N → SimpleFunc α ℂ,
      eLpNorm (∑ j : Fin N, L j (g j)) 6 ν ≤
        (M₁ : ℝ≥0∞) * finsetLpMixedNorm Finset.univ 2 6 (fun j ↦ (g j : α → ℂ)) μ)
    {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6)
    (g : Fin N → SimpleFunc α ℂ) :
    let θ : ℝ := 3 * (1 / 2 - 1 / p)
    eLpNorm (∑ j : Fin N, L j (g j)) (ENNReal.ofReal p) ν ≤
      ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
        finsetLpMixedNorm Finset.univ 2 (ENNReal.ofReal p) (fun j ↦ (g j : α → ℂ)) μ := by
  have hp_conj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    ((Real.holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl).ennrealOfReal
  exact @eLpNorm_sum_le_of_l2_l6_bounds_aux N α β _ _ μ ν L h0 hsmul hadd M₀ M₁
    hM₀_pos hM₁_pos hM₀ hM₁ p hp2 hp6 hp_conj g

end MixedRieszThorin

/-! ### Uniform $K$-adic $\ell^2(L^p)$ Decoupling Across $2 \le p \le 6$ -/

section KAdicLpDecoupling

private lemma finset_l2_add_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ≥0∞}
    (ha : ∀ i ∈ s, a i ≠ ⊤) (hb : ∀ i ∈ s, b i ≠ ⊤) :
    (∑ i ∈ s, (a i + b i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (∑ i ∈ s, a i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
        (∑ i ∈ s, b i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  let ar : ι → ℝ := fun i ↦ (a i).toReal
  let br : ι → ℝ := fun i ↦ (b i).toReal
  have har : ∀ i ∈ s, ENNReal.ofReal (ar i) = a i :=
    fun i hi ↦ ENNReal.ofReal_toReal (ha i hi)
  have hbr : ∀ i ∈ s, ENNReal.ofReal (br i) = b i :=
    fun i hi ↦ ENNReal.ofReal_toReal (hb i hi)
  have hreal_sq : ∑ i ∈ s, (ar i + br i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, ar i ^ 2) + Real.sqrt (∑ i ∈ s, br i ^ 2)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s ar br
    have hprod_nn : 0 ≤ ∑ i ∈ s, ar i * br i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hsqrt_le : ∑ i ∈ s, ar i * br i ≤
        Real.sqrt (∑ i ∈ s, ar i ^ 2) * Real.sqrt (∑ i ∈ s, br i ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (Real.le_sqrt hprod_nn (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mpr hcs
    have hexp : ∑ i ∈ s, (ar i + br i) ^ 2 =
        (∑ i ∈ s, ar i ^ 2) + 2 * (∑ i ∈ s, ar i * br i) + ∑ i ∈ s, br i ^ 2 := by
      calc ∑ i ∈ s, (ar i + br i) ^ 2
          = ∑ i ∈ s, (ar i ^ 2 + 2 * (ar i * br i) + br i ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i ∈ s, ar i ^ 2) + (∑ i ∈ s, 2 * (ar i * br i)) + ∑ i ∈ s, br i ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ i ∈ s, ar i ^ 2) + 2 * (∑ i ∈ s, ar i * br i) + ∑ i ∈ s, br i ^ 2 := by
            rw [Finset.mul_sum]
    have hsqA : Real.sqrt (∑ i ∈ s, ar i ^ 2) ^ 2 = ∑ i ∈ s, ar i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqB : Real.sqrt (∑ i ∈ s, br i ^ 2) ^ 2 = ∑ i ∈ s, br i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [hsqA, hsqB, hsqrt_le, hexp]
  have hreal : Real.sqrt (∑ i ∈ s, (ar i + br i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ar i ^ 2) + Real.sqrt (∑ i ∈ s, br i ^ 2) :=
    (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hreal_sq
  have hconv : ∀ (f : ι → ℝ), (∀ i ∈ s, 0 ≤ f i) →
      (∑ i ∈ s, ENNReal.ofReal (f i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal (Real.sqrt (∑ i ∈ s, f i ^ 2)) := fun f hf ↦ by
    have hsum : ∑ i ∈ s, ENNReal.ofReal (f i) ^ (2 : ℝ) =
        ENNReal.ofReal (∑ i ∈ s, f i ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (hf i hi) (by norm_num), Real.rpow_two]
    rw [hsum, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity), ← Real.sqrt_eq_rpow]
  have hL : (∑ i ∈ s, (a i + b i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (ar i + br i) ^ 2)) := by
    rw [← hconv (fun i ↦ ar i + br i) (fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, har i hi, hbr i hi]
  have hA : (∑ i ∈ s, a i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, ar i ^ 2)) := by
    rw [← hconv ar (fun _ _ ↦ ENNReal.toReal_nonneg)]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [har i hi]
  have hB : (∑ i ∈ s, b i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, br i ^ 2)) := by
    rw [← hconv br (fun _ _ ↦ ENNReal.toReal_nonneg)]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hbr i hi]
  rw [hL, hA, hB, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma eLpNorm_sum_kAdic_two_le {c_eta M : ℝ} {η : ℝ → ℝ}
    (hη : IsCurvedPhase η c_eta M) {K n : ℕ} (hK : 1 ≤ K)
    {f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : IsKAdicSupported K η n f) :
    eLpNorm (∑ j : Fin (K ^ n), f j) 2 volume ≤
      2 * finsetLpMixedNorm Finset.univ 2 2 f volume := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hKpos n
  let S : Fin (K ^ n) → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    curveNbhd η ((K : ℝ) ^ (2 * n))⁻¹ (kAdicInterval K n j)
  have hS_bdd : ∀ j, Bornology.IsBounded (S j) := fun j ↦
    isBounded_curveNbhd hη.1.continuous _ (isBounded_kAdicInterval K n j)
  let cls : Fin 2 → Finset (Fin (K ^ n)) := fun r ↦
    Finset.univ.filter fun j : Fin (K ^ n) ↦ j.val % 2 = r.val
  have hpart : (Finset.univ : Finset (Fin 2)).biUnion cls = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩, rfl⟩⟩
  have hdisj_cls : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 2)) cls := by
    intro r₁ _ r₂ _ hne
    change Disjoint (cls r₁) (cls r₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [cls, Finset.mem_filter] at hj₁ hj₂
    exact hne (Fin.ext (hj₁.2.symm.trans hj₂.2))
  have hsum_split : ∑ j : Fin (K ^ n), f j = ∑ r : Fin 2, ∑ j ∈ cls r, f j := by
    rw [← hpart, Finset.sum_biUnion hdisj_cls]
  have hcls : ∀ r : Fin 2, eLpNorm (∑ j ∈ cls r, f j) 2 volume ≤
      finsetLpMixedNorm Finset.univ 2 2 f volume := by
    intro r
    have heq := eLpNorm_sum_eq_finsetLpMixedNorm_two_of_inner_eq_zero (𝕜 := ℂ)
      (s := cls r) (f := f)
      (fun j _ ↦ (hf j).memLp (hS_bdd j) (by norm_num))
      fun j₁ hj₁ j₂ hj₂ hne ↦ by
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hdisjS : Disjoint (S j₂) (S j₁) := by
          rw [Set.disjoint_left]
          intro ξ h₂ h₁
          have hI₁ := (mem_kAdicInterval_iff.mp h₁.1)
          have hI₂ := (mem_kAdicInterval_iff.mp h₂.1)
          have hne_val : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hgap : (j₁ : ℝ) + 2 ≤ (j₂ : ℝ) := by
              exact_mod_cast (by omega : j₁.val + 2 ≤ j₂.val)
            have hlt_end : -1 + 2 * ((j₁ : ℝ) + 1) / (K : ℝ) ^ n <
                -1 + 2 * (j₂ : ℝ) / (K : ℝ) ^ n := by
              have : 2 * ((j₁ : ℝ) + 1) / (K : ℝ) ^ n < 2 * (j₂ : ℝ) / (K : ℝ) ^ n :=
                div_lt_div_of_pos_right (by linarith) hKn
              linarith
            linarith [hI₁.2, hI₂.1]
          · have hgap : (j₂ : ℝ) + 2 ≤ (j₁ : ℝ) := by
              exact_mod_cast (by omega : j₂.val + 2 ≤ j₁.val)
            have hlt_end : -1 + 2 * ((j₂ : ℝ) + 1) / (K : ℝ) ^ n <
                -1 + 2 * (j₁ : ℝ) / (K : ℝ) ^ n := by
              have : 2 * ((j₂ : ℝ) + 1) / (K : ℝ) ^ n < 2 * (j₁ : ℝ) / (K : ℝ) ^ n :=
                div_lt_div_of_pos_right (by linarith) hKn
              linarith
            linarith [hI₂.2, hI₁.1]
        have horth :=
          (hf j₂).integral_mul_conj_eq_zero (hS_bdd j₂) (hS_bdd j₁) (hf j₁) hdisjS
        simpa only [RCLike.inner_apply, Complex.star_def, mul_comm] using horth
    rw [heq]
    exact finsetLpMixedNorm_mono_finset (Finset.subset_univ _) 2 2 f volume
  rw [hsum_split]
  calc eLpNorm (∑ r : Fin 2, ∑ j ∈ cls r, f j) 2 volume
      ≤ ∑ r : Fin 2, eLpNorm (∑ j ∈ cls r, f j) 2 volume := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _r : Fin 2, finsetLpMixedNorm Finset.univ 2 2 f volume :=
        Finset.sum_le_sum fun r _ ↦ hcls r
    _ = 2 * finsetLpMixedNorm Finset.univ 2 2 f volume := by
        simp [Finset.sum_const, Finset.card_univ]

/-- **Uniform $K$-adic $\ell^2(L^p)$ decoupling across $2 \le p \le 6$** for all pinched
$C^2(\mathbb{R})$ phases `IsCurvedPhase η c_eta M`. -/
theorem exists_kAdic_curve_lp_decoupling {ε p M c_eta : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hM : 0 ≤ M) (hc : 0 < c_eta) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C_p : ℝ, 0 < C_p ∧ ∀ n : ℕ,
      ∀ η : ℝ → ℝ, IsCurvedPhase η c_eta M →
        ∀ f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ, IsKAdicSupported K η n f →
          eLpNorm (∑ j : Fin (K ^ n), f j) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C_p * (K : ℝ) ^ (2 * ε * (n : ℝ))) *
              finsetLpMixedNorm Finset.univ 2 (ENNReal.ofReal p) f volume := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · refine ⟨3, le_rfl, 2, zero_lt_two, fun n η hη f hf ↦ ?_⟩
    rw [ENNReal.ofReal_ofNat]
    have hKpow : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * ε * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc eLpNorm (∑ j : Fin (3 ^ n), f j) 2 volume
        ≤ 2 * finsetLpMixedNorm Finset.univ 2 2 f volume :=
          eLpNorm_sum_kAdic_two_le hη (by norm_num) hf
      _ ≤ ENNReal.ofReal (2 * ((3 : ℕ) : ℝ) ^ (2 * ε * (n : ℝ))) *
            finsetLpMixedNorm Finset.univ 2 2 f volume := by
          gcongr
          rw [← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal (by norm_num; linarith)
  rcases eq_or_lt_of_le hp6 with rfl | hp6_lt
  · obtain ⟨K, hK3, C₀, hC₀_pos, hdec6⟩ := exists_curveDec6_bound hε hc hM
    refine ⟨K, hK3, C₀, hC₀_pos, fun n η hη f hf ↦ ?_⟩
    rw [ENNReal.ofReal_ofNat]
    exact (curveDec6_le_iff.mp (hdec6 n)) η hη f hf
  -- Intermediate regime `2 < p < 6`: interpolate `curveCapOp` and pass to `f` by density.
  obtain ⟨K, hK3, C₀, hC₀_pos, hdec6⟩ := exists_curveDec6_bound hε hc hM
  have hK1 : 1 ≤ K := by omega
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  let θ : ℝ := 3 * (1 / 2 - 1 / p)
  have hθ0 : 0 < θ := by
    have : 1 / p < 1 / (2 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hp2_lt
    dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by
    have : 1 / (6 : ℝ) < 1 / p := one_div_lt_one_div_of_lt (by linarith) hp6_lt
    dsimp only [θ]; linarith
  let M₀ : ℝ≥0 := 4 * curveBaseL1NN M
  have hM₀_pos : 0 < M₀ := mul_pos (by norm_num) (curveBaseL1NN_pos M)
  let C₀_nn : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  have hC₀_nn_pos : 0 < C₀_nn := hC₀_pos
  let B_nn : ℝ≥0 := (curveCapOverlap M : ℝ≥0)
  have hB_pos : 0 < B_nn :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_curveCapOverlap M))
  let C_base : ℝ≥0 := M₀ ^ (1 - θ) * (2 * B_nn * C₀_nn * curveBaseL1NN M) ^ θ
  have hC_base_pos : 0 < C_base :=
    mul_pos (NNReal.rpow_pos hM₀_pos)
      (NNReal.rpow_pos (mul_pos (mul_pos (mul_pos (by norm_num) hB_pos) hC₀_nn_pos)
        (curveBaseL1NN_pos M)))
  refine ⟨K, hK3, (C_base : ℝ), hC_base_pos, fun n η hη f hf ↦ ?_⟩
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have hpE1 : 1 ≤ pE := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpE0 : pE ≠ 0 := (zero_lt_one.trans_le hpE1).ne'
  have hpE_top : pE ≠ ⊤ := ENNReal.ofReal_ne_top
  let D_n : ℝ≥0 := ⟨C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)), by positivity⟩
  have hDn_pos : 0 < D_n := by
    change 0 < C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))
    positivity
  have hDn_le : curveDec6 c_eta M K n ≤ (D_n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hdec6 n
  let M₁ : ℝ≥0 := 2 * B_nn * D_n * curveBaseL1NN M
  have hM₁_pos : 0 < M₁ :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB_pos) hDn_pos) (curveBaseL1NN_pos M)
  have hRiesz : ∀ g : Fin (K ^ n) → SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℂ,
      eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK1 j (g j)) pE volume ≤
        ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
          finsetLpMixedNorm Finset.univ 2 pE
            (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := fun g ↦
    eLpNorm_sum_le_of_l2_l6_bounds
      (L := fun j ↦ curveCapOp M η K n hK1 j)
      (fun j ↦ curveCapOp_zero M η K n hK1 j)
      (fun j ↦ curveCapOp_smul M η K n hK1 j)
      (fun j _ _ hg₁ hg₂ ↦ curveCapOp_add M η K n hK1 j hg₁ hg₂)
      hM₀_pos hM₁_pos
      (eLpNorm_sum_curveCapOp_two_le hη hc hM hK1)
      (eLpNorm_sum_curveCapOp_six_le hη hc hM hK1 hDn_pos hDn_le)
      hp2_lt hp6_lt g
  set C_int : ℝ≥0∞ := ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞)
  -- Density transfer from simple families `g` to `f`.
  have hdens : eLpNorm (∑ j : Fin (K ^ n), f j) pE volume ≤
      C_int * finsetLpMixedNorm Finset.univ 2 pE f volume := by
    have hf_mem : ∀ j : Fin (K ^ n), MemLp (f j) pE volume := fun j ↦
      (hf j).memLp (isBounded_curveNbhd hη.1.continuous _ (isBounded_kAdicInterval K n j)) hpE1
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let N : ℕ := K ^ n
    have hN_pos : 0 < N := pow_pos (by omega) n
    let denom : ℝ≥0∞ := (N : ℝ≥0∞) * (C_int + (curveBaseL1NN M : ℝ≥0∞) + 1)
    have hdenom0 : denom ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hN_pos.ne') ?_
      exact (lt_of_lt_of_le zero_lt_one (le_add_self)).ne'
    have hdenom_top : denom ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
        (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩,
          ENNReal.one_ne_top⟩)
    let ηδ : ℝ≥0∞ := (δ : ℝ≥0∞) / denom
    have hηδ0 : ηδ ≠ 0 :=
      (ENNReal.div_pos (by exact_mod_cast hδ.ne') hdenom_top).ne'
    have hηδ_top : ηδ ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hdenom0
    have hex : ∀ j : Fin (K ^ n), ∃ gj : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℂ,
        eLpNorm (f j - (gj : EuclideanSpace ℝ (Fin 2) → ℂ)) pE volume < ηδ ∧
          MemLp (gj : EuclideanSpace ℝ (Fin 2) → ℂ) pE volume := fun j ↦
      (hf_mem j).exists_simpleFunc_eLpNorm_sub_lt hpE_top hηδ0
    let g : Fin (K ^ n) → SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℂ := fun j ↦ (hex j).choose
    have hg_dist : ∀ j,
        eLpNorm (f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) pE volume < ηδ :=
      fun j ↦ (hex j).choose_spec.1
    have hg_mem : ∀ j, MemLp (g j : EuclideanSpace ℝ (Fin 2) → ℂ) pE volume :=
      fun j ↦ (hex j).choose_spec.2
    have hg_int : ∀ j, Integrable (g j : EuclideanSpace ℝ (Fin 2) → ℂ) volume := fun j ↦
      (SimpleFunc.memLp_iff_integrable hpE_top).1 (hg_mem j)
    have hsplit : ∑ j : Fin (K ^ n), f j =
        (∑ j : Fin (K ^ n), curveCapOp M η K n hK1 j (g j)) +
          ∑ j : Fin (K ^ n), curveCapOp M η K n hK1 j
            (f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [curveCapOp_sub M η K n hK1 j (hf j).2.1 (hg_int j),
        curveCapOp_eq_self hη hc.le hM hK1 j (hf j), add_sub_cancel]
    have hrem : eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK1 j
        (f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ))) pE volume ≤
        (N : ℝ≥0∞) * (curveBaseL1NN M : ℝ≥0∞) * ηδ := by
      calc eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK1 j
              (f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ))) pE volume
          ≤ ∑ j : Fin (K ^ n), eLpNorm (curveCapOp M η K n hK1 j
              (f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ))) pE volume := eLpNorm_sum_le hpE1
        _ ≤ ∑ _j : Fin (K ^ n), (curveBaseL1NN M : ℝ≥0∞) * ηδ :=
            Finset.sum_le_sum fun j _ ↦
              (eLpNorm_curveCapOp_le M η K n hK1 j hpE1
                ((hf j).1.aestronglyMeasurable.sub (g j).aestronglyMeasurable)).trans
                (mul_le_mul' (curveBaseL1Norm_le_coe M) (hg_dist j).le)
        _ = (N : ℝ≥0∞) * (curveBaseL1NN M : ℝ≥0∞) * ηδ := by
            simp [N, Finset.sum_const, Finset.card_univ, mul_assoc]
    have hg_mixed : finsetLpMixedNorm Finset.univ 2 pE
        (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume ≤
        finsetLpMixedNorm Finset.univ 2 pE f volume + (N : ℝ≥0∞) * ηδ := by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      have hj_tri : ∀ j : Fin (K ^ n),
          eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) pE volume ≤
            eLpNorm (f j) pE volume + ηδ := fun j ↦ by
        have hdecomp : (g j : EuclideanSpace ℝ (Fin 2) → ℂ) =
            f j + (-(f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ))) := by ext x; simp
        calc eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) pE volume
            ≤ eLpNorm (f j) pE volume +
                eLpNorm (-(f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ))) pE volume := by
              conv_lhs => rw [hdecomp]
              exact eLpNorm_add_le hpE1
          _ = eLpNorm (f j) pE volume +
                eLpNorm (f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) pE volume := by
              rw [eLpNorm_neg]
          _ ≤ eLpNorm (f j) pE volume + ηδ := by gcongr; exact (hg_dist j).le
      have hN_rpow : ((N : ℝ≥0∞) ^ (1 / (2 : ℝ))) ≤ (N : ℝ≥0∞) := by
        have h1N : (1 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hN_pos
        calc (N : ℝ≥0∞) ^ (1 / (2 : ℝ))
            ≤ (N : ℝ≥0∞) ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le h1N (by norm_num)
          _ = (N : ℝ≥0∞) := ENNReal.rpow_one _
      calc (∑ j : Fin (K ^ n),
              eLpNorm (g j : EuclideanSpace ℝ (Fin 2) → ℂ) pE volume ^ (2 : ℝ)) ^
                (1 / (2 : ℝ))
          ≤ (∑ j : Fin (K ^ n),
              (eLpNorm (f j) pE volume + ηδ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow
              (Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (hj_tri j) (by positivity))
              (by positivity)
        _ ≤ (∑ j : Fin (K ^ n), eLpNorm (f j) pE volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
              (∑ _j : Fin (K ^ n), ηδ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            finset_l2_add_le Finset.univ
              (fun j _ ↦ (hf_mem j).eLpNorm_ne_top) (fun _ _ ↦ hηδ_top)
        _ = (∑ j : Fin (K ^ n), eLpNorm (f j) pE volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
              (N : ℝ≥0∞) ^ (1 / (2 : ℝ)) * ηδ := by
            congr 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
            dsimp only [N]
            norm_num
        _ ≤ (∑ j : Fin (K ^ n), eLpNorm (f j) pE volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
              (N : ℝ≥0∞) * ηδ := by gcongr
    have herr : C_int * ((N : ℝ≥0∞) * ηδ) +
        (N : ℝ≥0∞) * (curveBaseL1NN M : ℝ≥0∞) * ηδ ≤ (δ : ℝ≥0∞) := by
      have hfactor : (N : ℝ≥0∞) * (C_int + (curveBaseL1NN M : ℝ≥0∞)) ≤ denom := by
        dsimp only [denom]
        exact mul_le_mul_right le_self_add (N : ℝ≥0∞)
      calc C_int * ((N : ℝ≥0∞) * ηδ) +
              (N : ℝ≥0∞) * (curveBaseL1NN M : ℝ≥0∞) * ηδ
          = (N : ℝ≥0∞) * (C_int + (curveBaseL1NN M : ℝ≥0∞)) * ηδ := by ring
        _ ≤ denom * ηδ := mul_le_mul_left hfactor ηδ
        _ = (δ : ℝ≥0∞) := ENNReal.mul_div_cancel hdenom0 hdenom_top
    calc eLpNorm (∑ j : Fin (K ^ n), f j) pE volume
        ≤ eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK1 j (g j)) pE volume +
            eLpNorm (∑ j : Fin (K ^ n), curveCapOp M η K n hK1 j
              (f j - (g j : EuclideanSpace ℝ (Fin 2) → ℂ))) pE volume := by
          rw [hsplit]; exact eLpNorm_add_le hpE1
      _ ≤ C_int * finsetLpMixedNorm Finset.univ 2 pE
              (fun j ↦ (g j : EuclideanSpace ℝ (Fin 2) → ℂ)) volume +
            (N : ℝ≥0∞) * (curveBaseL1NN M : ℝ≥0∞) * ηδ := add_le_add (hRiesz g) hrem
      _ ≤ C_int * (finsetLpMixedNorm Finset.univ 2 pE f volume + (N : ℝ≥0∞) * ηδ) +
            (N : ℝ≥0∞) * (curveBaseL1NN M : ℝ≥0∞) * ηδ := by gcongr
      _ = C_int * finsetLpMixedNorm Finset.univ 2 pE f volume +
            (C_int * ((N : ℝ≥0∞) * ηδ) +
              (N : ℝ≥0∞) * (curveBaseL1NN M : ℝ≥0∞) * ηδ) := by ring
      _ ≤ C_int * finsetLpMixedNorm Finset.univ 2 pE f volume + (δ : ℝ≥0∞) := by gcongr
  -- Step 4: Bound `C_int` by `ENNReal.ofReal (C_base * K ^ (2 * ε * n))`.
  have hC_bound : C_int ≤ ENNReal.ofReal ((C_base : ℝ) * (K : ℝ) ^ (2 * ε * (n : ℝ))) := by
    dsimp only [C_int]
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hKpow_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ (2 * ε * (n : ℝ)) :=
      Real.one_le_rpow hK_ge1 (by positivity)
    have hpow_le :
        ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ θ ≤ (K : ℝ) ^ (2 * ε * (n : ℝ)) := by
      calc ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ θ
          ≤ ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hKpow_ge1 hθ1.le
        _ = (K : ℝ) ^ (2 * ε * (n : ℝ)) := Real.rpow_one _
    have hM1_eq : (M₁ : ℝ) =
        ((2 * B_nn * C₀_nn * curveBaseL1NN M : ℝ≥0) : ℝ) *
          (K : ℝ) ^ (2 * ε * (n : ℝ)) := by
      change (2 : ℝ) * (B_nn : ℝ) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))) *
          (curveBaseL1NN M : ℝ) =
        (2 * (B_nn : ℝ) * C₀ * (curveBaseL1NN M : ℝ)) * (K : ℝ) ^ (2 * ε * (n : ℝ))
      ring
    calc ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ)
        = (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
          simp [NNReal.coe_mul, NNReal.coe_rpow]
      _ = (M₀ : ℝ) ^ (1 - θ) *
            (((2 * B_nn * C₀_nn * curveBaseL1NN M : ℝ≥0) : ℝ) ^ θ *
              ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ θ) := by
          rw [hM1_eq, Real.mul_rpow (NNReal.coe_nonneg _) (by positivity)]
      _ = (C_base : ℝ) * ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ θ := by
          simp only [C_base, NNReal.coe_mul, NNReal.coe_rpow]; ring
      _ ≤ (C_base : ℝ) * (K : ℝ) ^ (2 * ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (NNReal.coe_nonneg C_base)
  exact hdens.trans (by gcongr)

end KAdicLpDecoupling

/-! ### Final Assembly for Arbitrary Nonvanishing $C^2([-1, 1])$ Curves -/

section FinalAssembly

private lemma curveNbhd_of_hypersurfaceVerticalNbhd {η : ℝ → ℝ} {δ A : ℝ}
    {c : EuclideanSpace ℝ (Fin 1)} :
    hypersurfaceVerticalNbhd (fun x ↦ η (x 0)) (A * δ)
        (unitFreqCube 1 ∩ hypersurfaceCube c (A * Real.sqrt δ)) =
      curveNbhd η (A * δ)
        (Icc (-1) 1 ∩ Icc (c 0 - A * Real.sqrt δ / 2) (c 0 + A * Real.sqrt δ / 2)) := by
  ext (ξ : EuclideanSpace ℝ (Fin 2))
  rw [mem_hypersurfaceVerticalNbhd_iff, mem_curveNbhd_iff]
  simp only [Set.mem_inter_iff, mem_unitFreqCube_iff, mem_hypersurfaceCube_iff,
    Set.mem_Icc, hypersurfaceHorizProj_apply, Fin.forall_fin_one]
  have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  have h1 : Fin.last 1 = (1 : Fin 2) := rfl
  rw [h0, h1]
  constructor
  · rintro ⟨⟨hu, hc⟩, hv⟩
    rw [abs_le] at hc
    exact ⟨⟨hu, ⟨by linarith, by linarith⟩⟩, hv⟩
  · rintro ⟨⟨hu, hc⟩, hv⟩
    exact ⟨⟨hu, abs_le.2 ⟨by linarith, by linarith⟩⟩, hv⟩

/-- Complete proof under standard Lean axioms of Bourgain–Demeter one-dimensional $C^2$ curve
$\ell^2(L^p(\mathbb{R}^2))$ decoupling across $2 \le p \le 6$. -/
theorem bourgainDemeter_curve_c2_l2_decoupling_aux {ε p M c_eta A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ η : ℝ → ℝ, IsNonvanishingC2CurveOnUnitInterval η M c_eta →
        ∀ 𝓣, IsHypersurfaceCubeTiling 1 (Real.sqrt δ) 𝓣 →
          ∀ f : EuclideanSpace ℝ (Fin 1) → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
            IsHypersurfaceDecouplingSupported (fun x ↦ η (x 0)) δ A 𝓣 f →
              eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin 2) → ℂ))
                (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (C_dec * δ ^ (-ε)) *
                  (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin 2) → ℂ)
                    (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  classical
  obtain ⟨K, hK3, C_p, hCp_pos, hKdec⟩ := exists_kAdic_curve_lp_decoupling hε hp2 hp6 hM hc
  have hK1 : 1 ≤ K := by omega
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  let B : ℕ := ⌊2 * A * (K : ℝ) + A + 1⌋₊
  have hB_pos : 0 < B := by
    have hge1 : (1 : ℝ) ≤ 2 * A * (K : ℝ) + A + 1 := by nlinarith
    exact Nat.floor_pos.mpr hge1
  let C_dec : ℝ := 2 * Real.sqrt (B : ℝ) * C_p
  have hCdec_pos : 0 < C_dec :=
    mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by exact_mod_cast hB_pos))) hCp_pos
  refine ⟨C_dec, hCdec_pos, fun δ hδ0 hδ1 η hη 𝓣 h𝓣 f hf ↦ ?_⟩
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqδ_lt1 : Real.sqrt δ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hinv_gt1 : 1 < 1 / Real.sqrt δ := (one_lt_div hsqδ_pos).mpr hsqδ_lt1
  have hlog_pos : 0 < Real.log (1 / Real.sqrt δ) := Real.log_pos hinv_gt1
  let n : ℕ := ⌊Real.log (1 / Real.sqrt δ) / Real.log (K : ℝ)⌋₊
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hK_pos n
  have hKn_le : (K : ℝ) ^ n ≤ 1 / Real.sqrt δ := by
    have h1 : (n : ℝ) * Real.log (K : ℝ) ≤ Real.log (1 / Real.sqrt δ) :=
      (le_div_iff₀ hlogK_pos).mp (Nat.floor_le (div_nonneg hlog_pos.le hlogK_pos.le))
    calc (K : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (K : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK_pos, mul_comm]
      _ ≤ Real.exp (Real.log (1 / Real.sqrt δ)) := Real.exp_le_exp.mpr h1
      _ = 1 / Real.sqrt δ := Real.exp_log (by positivity)
  have hinv_lt : 1 / Real.sqrt δ < (K : ℝ) * (K : ℝ) ^ n := by
    have h1 : Real.log (1 / Real.sqrt δ) < ((n : ℝ) + 1) * Real.log (K : ℝ) :=
      (div_lt_iff₀ hlogK_pos).mp (Nat.lt_floor_add_one _)
    calc 1 / Real.sqrt δ = Real.exp (Real.log (1 / Real.sqrt δ)) :=
          (Real.exp_log (by positivity)).symm
      _ < Real.exp (((n : ℝ) + 1) * Real.log (K : ℝ)) := Real.exp_lt_exp.mpr h1
      _ = (K : ℝ) ^ (n + 1) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK_pos, Nat.cast_add, Nat.cast_one,
            mul_comm]
      _ = (K : ℝ) * (K : ℝ) ^ n := by rw [pow_succ']
  have hsqδ_le : Real.sqrt δ ≤ ((K : ℝ) ^ n)⁻¹ := by
    rw [le_inv_comm₀ hsqδ_pos hKn_pos]
    simpa [one_div] using hKn_le
  have hinvKn_lt : ((K : ℝ) ^ n)⁻¹ < (K : ℝ) * Real.sqrt δ := by
    rw [inv_lt_comm₀ hKn_pos (by positivity)]
    calc ((K : ℝ) * Real.sqrt δ)⁻¹ = (K : ℝ)⁻¹ * (1 / Real.sqrt δ) := by
          rw [mul_inv, one_div]
      _ < (K : ℝ)⁻¹ * ((K : ℝ) * (K : ℝ) ^ n) :=
          mul_lt_mul_of_pos_left hinv_lt (inv_pos.mpr hK_pos)
      _ = (K : ℝ) ^ n := by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
  have hK2ε_le : (K : ℝ) ^ (2 * ε * (n : ℝ)) ≤ δ ^ (-ε) := by
    have h1 : (K : ℝ) ^ (2 * ε * (n : ℝ)) = ((K : ℝ) ^ n) ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le, mul_comm (n : ℝ)]
    have h2 : (1 / Real.sqrt δ) ^ (2 * ε) = δ ^ (-ε) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hδ0.le, ← Real.rpow_mul hδ0.le]
      congr 1; ring
    rw [h1, ← h2]
    exact Real.rpow_le_rpow hKn_pos.le hKn_le (by positivity)
  have hA_pos : 0 < A := by linarith
  have hthick : A * δ ≤ (A / (K : ℝ) ^ n) ^ 2 := by
    have hδ_le : δ ≤ (((K : ℝ) ^ n)⁻¹) ^ 2 := by
      calc δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ0.le).symm
        _ ≤ (((K : ℝ) ^ n)⁻¹) ^ 2 := by nlinarith [hsqδ_pos, hsqδ_le]
    have hA_sq : A ≤ A ^ 2 := by nlinarith
    calc A * δ ≤ A ^ 2 * (((K : ℝ) ^ n)⁻¹) ^ 2 :=
          mul_le_mul hA_sq hδ_le hδ0.le (sq_nonneg A)
      _ = (A / (K : ℝ) ^ n) ^ 2 := by rw [div_pow, inv_pow, div_eq_mul_inv]
  let I : EuclideanSpace ℝ (Fin 1) → Set ℝ := fun c ↦
    Icc (-1) 1 ∩ Icc (c 0 - A * Real.sqrt δ / 2) (c 0 + A * Real.sqrt δ / 2)
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have hpE1 : 1 ≤ pE := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- Helper proving the decoupling bound for any extended phase with `IsCurvedPhase ηe c_eta M`.
  have hcore : ∀ (ηe : ℝ → ℝ) (hηe : IsCurvedPhase ηe c_eta M)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℂ),
      (∀ c ∈ 𝓣, IsCurvePacket (curveNbhd ηe (A * δ) (I c)) (g c)) →
      eLpNorm (∑ c ∈ 𝓣, g c) pE volume ≤
        ENNReal.ofReal (C_dec * δ ^ (-ε)) * finsetLpMixedNorm 𝓣 2 pE g volume := by
    intro ηe hηe g hg
    let s : Finset (EuclideanSpace ℝ (Fin 1)) := 𝓣.filter fun c ↦ (I c).Nonempty
    have hsum_eq : ∑ c ∈ 𝓣, g c = ∑ c ∈ s, g c := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ 𝓣) fun c hcT hcs ↦ ?_
      have hempty : I c = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        hcs (Finset.mem_filter.mpr ⟨hcT, hne⟩)
      have hF0 : 𝓕 (g c) = 0 := by
        ext ξ
        exact (hg c hcT).2.2 ξ fun hmem ↦ by
          have : ξ 0 ∈ (∅ : Set ℝ) := hempty ▸ hmem.1
          exact this
      exact (hg c hcT).1.eq_zero_of_fourier_eq_zero (hg c hcT).2.1 hF0
    have hcov := decoupling_of_covered_intervals (p := pE) (R := A) (B := B)
      hpE1 hK1 hA_pos (hKdec n) hηe s I g
      (fun c hc ↦ (hg c (Finset.mem_filter.mp hc).1).mono (curveNbhd_mono hthick subset_rfl))
      (fun c _ ↦ by
        refine ⟨max (-1) (c 0 - A * Real.sqrt δ / 2), min 1 (c 0 + A * Real.sqrt δ / 2),
          fun x hx ↦ ⟨max_le hx.1.1 hx.2.1, le_min hx.1.2 hx.2.2⟩,
          by linarith [le_max_left (-1) (c 0 - A * Real.sqrt δ / 2)],
          by linarith [min_le_left 1 (c 0 + A * Real.sqrt δ / 2)], ?_⟩
        have hdiff : min 1 (c 0 + A * Real.sqrt δ / 2) -
            max (-1) (c 0 - A * Real.sqrt δ / 2) ≤ A * Real.sqrt δ := by
          linarith [min_le_right 1 (c 0 + A * Real.sqrt δ / 2),
            le_max_right (-1) (c 0 - A * Real.sqrt δ / 2)]
        have hAr : A * Real.sqrt δ ≤ A / (K : ℝ) ^ n := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hsqδ_le hA_pos.le
        exact hdiff.trans hAr)
      (fun lo t hts ht ↦ by
        let lo' : ℝ := lo - (A + 1) * Real.sqrt δ / 2
        let hi' : ℝ := lo + 2 * A / (K : ℝ) ^ n + (A + 1) * Real.sqrt δ / 2
        let c_box : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(lo' + hi') / 2]
        let r_box : ℝ := hi' - lo'
        have hr_box_eq : r_box = 2 * A / (K : ℝ) ^ n + (A + 1) * Real.sqrt δ := by
          simp only [r_box, lo', hi']; ring
        have hr_box_nn : 0 ≤ r_box := by rw [hr_box_eq]; positivity
        have hsub_box : (⋃ c ∈ t, interior (hypersurfaceCube c (Real.sqrt δ))) ⊆
            hypersurfaceCube c_box r_box := by
          refine Set.iUnion₂_subset fun c hct y hy ↦ ?_
          have hcs : c ∈ s := hts hct
          obtain ⟨xc, hxc⟩ := (Finset.mem_filter.mp hcs).2
          have hxc_lo := ht c hct hxc
          rw [interior_hypersurfaceCube_eq] at hy
          have hy0 : |y 0 - c 0| < Real.sqrt δ / 2 := hy 0
          rw [abs_lt] at hy0
          rw [mem_hypersurfaceCube_iff, Fin.forall_fin_one]
          have hcb0 : c_box 0 = (lo' + hi') / 2 := rfl
          rw [hcb0, abs_le]
          constructor <;> linarith [hxc.2.1, hxc.2.2, hxc_lo.1, hxc_lo.2, hy0.1, hy0.2]
        have hdisj_t : (t : Set (EuclideanSpace ℝ (Fin 1))).PairwiseDisjoint
            fun c ↦ interior (hypersurfaceCube c (Real.sqrt δ)) := by
          intro c₁ hc₁ c₂ hc₂ hne
          exact h𝓣.2.2.2 c₁ (Finset.mem_filter.mp (hts hc₁)).1 c₂
            (Finset.mem_filter.mp (hts hc₂)).1 hne
        have hvol :
            (t.card : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt δ) ≤ ENNReal.ofReal r_box := by
          calc (t.card : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt δ)
              = ∑ c ∈ t, volume (interior (hypersurfaceCube c (Real.sqrt δ))) := by
                simp [volume_interior_hypersurfaceCube _ hsqδ_pos.le]
            _ = volume (⋃ c ∈ t, interior (hypersurfaceCube c (Real.sqrt δ))) :=
                (measure_biUnion_finset hdisj_t fun _ _ ↦ isOpen_interior.measurableSet).symm
            _ ≤ volume (hypersurfaceCube c_box r_box) := measure_mono hsub_box
            _ = ENNReal.ofReal r_box := by
                simpa using volume_hypersurfaceCube c_box hr_box_nn
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
        have hreal := (ENNReal.ofReal_le_ofReal_iff hr_box_nn).mp hvol
        have hr_le : r_box ≤ (2 * A * (K : ℝ) + A + 1) * Real.sqrt δ := by
          rw [hr_box_eq]
          have h1 : 2 * A / (K : ℝ) ^ n ≤ 2 * A * ((K : ℝ) * Real.sqrt δ) := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hinvKn_lt.le (by positivity)
          linarith
        have hcard_le : (t.card : ℝ) ≤ 2 * A * (K : ℝ) + A + 1 :=
          le_of_mul_le_mul_right (hreal.trans hr_le) hsqδ_pos
        exact Nat.le_floor hcard_le)
    have hconst : 2 * (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
        ENNReal.ofReal (C_p * (K : ℝ) ^ (2 * ε * (n : ℝ))) ≤
        ENNReal.ofReal (C_dec * δ ^ (-ε)) := by
      have hB_cast : (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt (B : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg B)
          (by positivity), ← Real.sqrt_eq_rpow]
      rw [hB_cast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 2 * Real.sqrt (B : ℝ) * (C_p * (K : ℝ) ^ (2 * ε * (n : ℝ)))
          = C_dec * (K : ℝ) ^ (2 * ε * (n : ℝ)) := by simp only [C_dec]; ring
        _ ≤ C_dec * δ ^ (-ε) := mul_le_mul_of_nonneg_left hK2ε_le hCdec_pos.le
    calc eLpNorm (∑ c ∈ 𝓣, g c) pE volume
        = eLpNorm (∑ c ∈ s, g c) pE volume := by rw [hsum_eq]
      _ ≤ 2 * (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
            ENNReal.ofReal (C_p * (K : ℝ) ^ (2 * ε * (n : ℝ))) *
            finsetLpMixedNorm s 2 pE g volume := hcov
      _ ≤ ENNReal.ofReal (C_dec * δ ^ (-ε)) * finsetLpMixedNorm 𝓣 2 pE g volume :=
          mul_le_mul' hconst
            (finsetLpMixedNorm_mono_finset (Finset.filter_subset _ 𝓣) 2 pE g volume)
  have hf_pkt : ∀ c ∈ 𝓣, IsCurvePacket (curveNbhd η (A * δ) (I c))
      (f c : EuclideanSpace ℝ (Fin 2) → ℂ) := fun c hcT ↦
    isCurvePacket_of_schwartz (f c) ((hf c hcT).trans_eq curveNbhd_of_hypersurfaceVerticalNbhd)
  have hmain : eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin 2) → ℂ)) pE volume ≤
      ENNReal.ofReal (C_dec * δ ^ (-ε)) *
        finsetLpMixedNorm 𝓣 2 pE
          (fun c ↦ (f c : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
    rcases exists_sign_extendCurvedPhase hη with ⟨ηe, hηe, heq⟩ | ⟨ηe, hηe, heq⟩
    · refine hcore ηe hηe (fun c ↦ (f c : EuclideanSpace ℝ (Fin 2) → ℂ)) fun c hcT ↦ ?_
      refine (hf_pkt c hcT).mono fun ξ hξ ↦ ?_
      rw [mem_curveNbhd_iff] at hξ ⊢
      exact ⟨hξ.1, by rw [heq hξ.1.1]; exact hξ.2⟩
    · have hrefl_pkt : ∀ c ∈ 𝓣, IsCurvePacket (curveNbhd ηe (A * δ) (I c))
          ((f c : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ reflectYCLE) := fun c hcT ↦ by
        refine (hf_pkt c hcT).comp_reflectYCLE.mono fun ξ hξ ↦ ?_
        rw [mem_curveNbhd_iff] at hξ ⊢
        exact ⟨hξ.1, by rw [heq hξ.1.1]; exact hξ.2⟩
      have hres :=
        hcore ηe hηe
          (fun c ↦ (f c : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ reflectYCLE) hrefl_pkt
      have hsum_comp :
          ∑ c ∈ 𝓣, ((f c : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ reflectYCLE) =
          (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin 2) → ℂ)) ∘ reflectYCLE := by
        ext x; simp [Finset.sum_apply]
      rw [hsum_comp, eLpNorm_comp_reflectYCLE] at hres
      have hmixed_eq : finsetLpMixedNorm 𝓣 2 pE
          (fun c ↦ (f c : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ reflectYCLE) volume =
          finsetLpMixedNorm 𝓣 2 pE
            (fun c ↦ (f c : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
        rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
          finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
        congr 1
        exact Finset.sum_congr rfl fun c _ ↦ by rw [eLpNorm_comp_reflectYCLE]
      rwa [hmixed_eq] at hres
  rwa [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp] at hmain

end FinalAssembly

end MeasureTheory
