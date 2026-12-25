module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.MeasureTheory.Function.VariableExponent.LebesgueSpace

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variable-Exponent Lebesgue Spaces $L^{p(\cdot)}(\mu; E)$

Theory of variable-exponent Lebesgue spaces $L^{p(\cdot)}(\mu; E)$ for a measure space `(α, μ)`,
bounded variable exponent `p : α → ℝ` (`1 ≤ pMin ≤ p x ≤ pMax < ∞` a.e.), and normed / Banach
target `E`, built atop the canonical `MeasureTheory.VarExpLp` carrier in
`PaperLib.MeasureTheory.Function.VariableExponent.LebesgueSpace`: classical and
$\varepsilon$-modified Young inequalities, modulars and Luxemburg seminorms, unit-ball and sandwich
comparisons, constant-exponent reduction to `eLpNorm`, and the Kov\'a\v{c}ik–R\'akosn\'ik
generalized H\"older inequality.

## Main declarations
* `Real.mul_le_rpow_div_add_rpow_div`, `Real.mul_eq_rpow_div_add_rpow_div_iff`,
  `Real.HolderConjugate.mul_le_rpow_div_add_rpow_div`,
  `Real.HolderConjugate.mul_eq_rpow_div_add_rpow_div_iff`,
  `Real.mul_rpow_sub_one_le_div_rpow_add`, `Real.mul_rpow_sub_one_eq_div_rpow_add_iff`.
* `MeasureTheory.IsBoundedExponent`, `MeasureTheory.essInf_ge_of_isBoundedExponent`,
  `MeasureTheory.essSup_le_of_isBoundedExponent`,
  `MeasureTheory.IsBoundedExponent.of_essInf_essSup`, `MeasureTheory.eVarLpModular`,
  `MeasureTheory.varLpModular`, `MeasureTheory.eVarLpNorm`, `MeasureTheory.varLpNorm`,
  `MeasureTheory.memVarLp_iff_eVarLpModular_lt_top`, `MeasureTheory.memVarLp_iff_integrable_rpow`.
* `MeasureTheory.eVarLpNorm_le_coe_iff`, `MeasureTheory.varLpModular_div_varLpNorm_eq_one`,
  `MeasureTheory.varLpNorm_lt_one_iff_modular_lt_one`,
  `MeasureTheory.varLpNorm_eq_one_iff_modular_eq_one`,
  `MeasureTheory.one_lt_varLpNorm_iff_one_lt_modular`,
  `MeasureTheory.varLpNorm_rpow_le_modular_and_le_of_le_one`,
  `MeasureTheory.varLpNorm_rpow_le_modular_and_le_of_one_le`,
  `MeasureTheory.tendsto_varLpNorm_sub_iff_tendsto_modular`,
  `MeasureTheory.min_rpow_le_modular_and_modular_le_max_rpow`.
* `MeasureTheory.VariableLp`, `MeasureTheory.MemVarLp.toVariableLp`,
  `MeasureTheory.eVarLpNorm_const`, `MeasureTheory.nontrivial_variableLp_sin`,
  `MeasureTheory.not_memVarLp_const_one_volume`.
* `MeasureTheory.IsBoundedExponent.conjugate`, `MeasureTheory.integrable_norm_mul_of_memVarLp`,
  `MeasureTheory.integral_norm_mul_le_of_memVarLp`, `MeasureTheory.VariableLp.integrable_mul`,
  `MeasureTheory.VariableLp.integral_abs_mul_le`, `MeasureTheory.VariableLp.integrable_inner`,
  `MeasureTheory.VariableLp.integral_abs_inner_le`.

## References

* O. Kováčik, J. Rákosník, *On spaces $L^{p(x)}$ and $W^{k,p(x)}$*, Czechoslovak Math. J. 41
  (1991), 592–618.
* X. Fan, D. Zhao, *On the Spaces $L^{p(x)}(\Omega)$ and $W^{m,p(x)}(\Omega)$*, J. Math. Anal.
  Appl. 263 (2001), 424–446.
* P. Harjulehto, P. Hästö, M. Pere, *Variable Exponent Lebesgue Spaces on Metric Spaces: The
  Hardy-Littlewood Maximal Operator*, Real Anal. Exch. 30 (2005), 87–104.
* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011.
* D. V. Cruz-Uribe, A. Fiorenza, *Variable Lebesgue Spaces: Foundations and Harmonic Analysis*,
  Birkhäuser, 2013.
-/

public noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Real

private lemma holderConj_of_inv_sum {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (h : 1 / p + 1 / q = 1) :
    p.HolderConjugate q := by
  simpa only [one_div, inv_inv] using
    Real.HolderConjugate.inv_inv (one_div_pos.2 (zero_lt_one.trans hp)) (one_div_pos.2 hq) h

/-- **Classical Young's inequality** for `s, t ≥ 0`, `p > 1`, `q > 0`, `1 / p + 1 / q = 1`. -/
theorem mul_le_rpow_div_add_rpow_div {s t p q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : 1 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1) : s * t ≤ s ^ p / p + t ^ q / q :=
  Real.young_inequality_of_nonneg hs ht (holderConj_of_inv_sum hp hq hpq)

/-- **Equality case of Young's inequality**: `s * t = s ^ p / p + t ^ q / q ↔ s ^ p = t ^ q`. -/
theorem mul_eq_rpow_div_add_rpow_div_iff {s t p q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : 1 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1) :
    s * t = s ^ p / p + t ^ q / q ↔ s ^ p = t ^ q :=
  Real.young_inequality_eq_iff_of_nonneg hs ht (holderConj_of_inv_sum hp hq hpq)

/-- **Classical Young's inequality** for `Real.HolderConjugate p q` and `s, t ≥ 0`. -/
theorem HolderConjugate.mul_le_rpow_div_add_rpow_div {p q : ℝ} (hpq : p.HolderConjugate q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : s * t ≤ s ^ p / p + t ^ q / q :=
  Real.young_inequality_of_nonneg hs ht hpq

/-- **Equality case of Young's inequality** for `Real.HolderConjugate p q` and `s, t ≥ 0`. -/
theorem HolderConjugate.mul_eq_rpow_div_add_rpow_div_iff {p q : ℝ} (hpq : p.HolderConjugate q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : s * t = s ^ p / p + t ^ q / q ↔ s ^ p = t ^ q :=
  Real.young_inequality_eq_iff_of_nonneg hs ht hpq

private lemma modified_young_terms {Φ Ψ p ε : ℝ} (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ) (hp : 1 < p)
    (hε : 0 < ε) :
    let q := p / (p - 1); let a := Φ / ε ^ ((p - 1) / p); let b := ε ^ ((p - 1) / p) * Ψ ^ (p - 1)
    p.HolderConjugate q ∧ 0 ≤ a ∧ 0 ≤ b ∧ a * b = Φ * Ψ ^ (p - 1) ∧
      a ^ p = Φ ^ p / ε ^ (p - 1) ∧ b ^ q = ε * Ψ ^ p ∧
      a ^ p / p + b ^ q / q = Φ ^ p / (p * ε ^ (p - 1)) + ((p - 1) / p) * ε * Ψ ^ p := by
  intro q a b; have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hεp : 0 < ε ^ ((p - 1) / p) := Real.rpow_pos_of_pos hε _
  have hab : a * b = Φ * Ψ ^ (p - 1) := by
    dsimp only [a, b]; rw [div_mul_eq_mul_div, mul_comm (ε ^ ((p - 1) / p)), ← mul_assoc,
      mul_div_cancel_right₀ _ hεp.ne']
  have hap : a ^ p = Φ ^ p / ε ^ (p - 1) := by
    dsimp only [a]; rw [Real.div_rpow hΦ hεp.le, ← Real.rpow_mul hε.le, div_mul_cancel₀ _ hp0.ne']
  have hbq : b ^ q = ε * Ψ ^ p := by
    dsimp only [b, q]
    rw [Real.mul_rpow hεp.le (Real.rpow_nonneg hΨ _), ← Real.rpow_mul hε.le, ← Real.rpow_mul hΨ,
      show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'],
      show (p - 1) * (p / (p - 1)) = p by field_simp [hp1.ne'], Real.rpow_one]
  refine ⟨(Real.holderConjugate_iff_eq_conjExponent hp).2 rfl, div_nonneg hΦ hεp.le,
    mul_nonneg hεp.le (Real.rpow_nonneg hΨ _), hab, hap, hbq, ?_⟩
  rw [hap, hbq]; dsimp only [q]; field_simp [hp0.ne', hp1.ne', (Real.rpow_pos_of_pos hε _).ne']

/-- **$\varepsilon$-modified Young's inequality**: for `Φ, Ψ ≥ 0`, `p > 1`, and `ε > 0`,
`Φ * Ψ ^ (p - 1) ≤ Φ ^ p / (p * ε ^ (p - 1)) + ((p - 1) / p) * ε * Ψ ^ p`. -/
theorem mul_rpow_sub_one_le_div_rpow_add {Φ Ψ p ε : ℝ} (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ)
    (hp : 1 < p) (hε : 0 < ε) :
    Φ * Ψ ^ (p - 1) ≤ Φ ^ p / (p * ε ^ (p - 1)) + ((p - 1) / p) * ε * Ψ ^ p := by
  obtain ⟨hpq, ha, hb, hab, _, _, hsum⟩ := modified_young_terms hΦ hΨ hp hε
  rw [← hab, ← hsum]; exact Real.young_inequality_of_nonneg ha hb hpq

/-- **Equality case of the $\varepsilon$-modified Young inequality**: equality holds iff
`Φ = ε * Ψ`. -/
theorem mul_rpow_sub_one_eq_div_rpow_add_iff {Φ Ψ p ε : ℝ} (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ)
    (hp : 1 < p) (hε : 0 < ε) :
    Φ * Ψ ^ (p - 1) = Φ ^ p / (p * ε ^ (p - 1)) + ((p - 1) / p) * ε * Ψ ^ p ↔ Φ = ε * Ψ := by
  obtain ⟨hpq, ha, hb, hab, hap, hbq, hsum⟩ := modified_young_terms hΦ hΨ hp hε
  rw [← hab, ← hsum, Real.young_inequality_eq_iff_of_nonneg ha hb hpq, hap, hbq,
    div_eq_iff (Real.rpow_pos_of_pos hε (p - 1)).ne']
  rw [show ε * Ψ ^ p * ε ^ (p - 1) = (ε * Ψ) ^ p by
    rw [Real.mul_rpow hε.le hΨ, mul_comm ε (Ψ ^ p), mul_assoc, mul_comm ε (ε ^ (p - 1)),
      ← Real.rpow_add_one hε.ne', sub_add_cancel, mul_comm]]
  exact ⟨fun h ↦ Real.rpow_left_injOn (zero_lt_one.trans hp).ne' (mem_Ici.2 hΦ)
    (mem_Ici.2 (mul_nonneg hε.le hΨ)) h, fun h ↦ by rw [h]⟩

end Real

namespace MeasureTheory

section BoundedExponents
variable {α : Type*} [MeasurableSpace α] {p : α → ℝ} {μ : Measure α} {pMin pMax : ℝ}

/-- An exponent `p : α → ℝ` is *bounded between `pMin` and `pMax`* on `(α, μ)` if
`1 ≤ pMin ≤ pMax`, `p` is `μ`-a.e. measurable, and `p x ∈ [pMin, pMax]` `μ`-a.e. -/
@[expose] def IsBoundedExponent (p : α → ℝ) (μ : Measure α) (pMin pMax : ℝ) : Prop :=
  1 ≤ pMin ∧ pMin ≤ pMax ∧ AEMeasurable p μ ∧ ∀ᵐ x ∂μ, p x ∈ Set.Icc pMin pMax
theorem isBoundedExponent_def (p : α → ℝ) (μ : Measure α) (pMin pMax : ℝ) :
    IsBoundedExponent p μ pMin pMax ↔
      1 ≤ pMin ∧ pMin ≤ pMax ∧ AEMeasurable p μ ∧ ∀ᵐ x ∂μ, p x ∈ Set.Icc pMin pMax := Iff.rfl
@[simp, grind =] theorem isBoundedExponent_iff :
    IsBoundedExponent p μ pMin pMax ↔
      1 ≤ pMin ∧ pMin ≤ pMax ∧ AEMeasurable p μ ∧ ∀ᵐ x ∂μ, p x ∈ Set.Icc pMin pMax := Iff.rfl

namespace IsBoundedExponent
theorem one_le_pMin (hp : IsBoundedExponent p μ pMin pMax) : 1 ≤ pMin := hp.1
theorem pMin_le_pMax (hp : IsBoundedExponent p μ pMin pMax) : pMin ≤ pMax := hp.2.1
theorem aemeasurable (hp : IsBoundedExponent p μ pMin pMax) : AEMeasurable p μ := hp.2.2.1
theorem ae_mem_Icc (hp : IsBoundedExponent p μ pMin pMax) : ∀ᵐ x ∂μ, p x ∈ Set.Icc pMin pMax :=
  hp.2.2.2
theorem ae_pMin_le (hp : IsBoundedExponent p μ pMin pMax) : ∀ᵐ x ∂μ, pMin ≤ p x :=
  hp.2.2.2.mono fun _ hx ↦ hx.1
theorem ae_le_pMax (hp : IsBoundedExponent p μ pMin pMax) : ∀ᵐ x ∂μ, p x ≤ pMax :=
  hp.2.2.2.mono fun _ hx ↦ hx.2
theorem ae_one_le (hp : IsBoundedExponent p μ pMin pMax) : ∀ᵐ x ∂μ, 1 ≤ p x :=
  hp.ae_pMin_le.mono fun _ hx ↦ hp.1.trans hx
theorem ae_pos (hp : IsBoundedExponent p μ pMin pMax) : ∀ᵐ x ∂μ, 0 < p x :=
  hp.ae_one_le.mono fun _ hx ↦ zero_lt_one.trans_le hx
theorem ae_nonneg (hp : IsBoundedExponent p μ pMin pMax) : ∀ᵐ x ∂μ, 0 ≤ p x :=
  hp.ae_pos.mono fun _ hx ↦ hx.le
theorem pMin_pos (hp : IsBoundedExponent p μ pMin pMax) : 0 < pMin := zero_lt_one.trans_le hp.1
theorem pMax_pos (hp : IsBoundedExponent p μ pMin pMax) : 0 < pMax := hp.pMin_pos.trans_le hp.2.1
/-- Every constant exponent `c ≥ 1` satisfies `IsBoundedExponent` with bounds `c` and `c`. -/
theorem const {c : ℝ} (hc : 1 ≤ c) (μ : Measure α) : IsBoundedExponent (fun _ : α ↦ c) μ c c :=
  ⟨hc, le_rfl, aemeasurable_const, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
/-- Restriction of a measure preserves `IsBoundedExponent`. -/
theorem restrict (hp : IsBoundedExponent p μ pMin pMax) (s : Set α) :
    IsBoundedExponent p (μ.restrict s) pMin pMax :=
  ⟨hp.1, hp.2.1, hp.2.2.1.restrict, ae_restrict_of_ae hp.2.2.2⟩
private lemma cobounded_le [NeZero μ] {q : α → ℝ} {m : ℝ} (h : ∀ᵐ x ∂μ, m ≤ q x) :
    IsCoboundedUnder (· ≤ ·) (ae μ) q :=
  ⟨m, fun _ ha ↦ let ⟨_, hxa, hxm⟩ := (ha.and h).exists; le_trans hxm hxa⟩
private lemma cobounded_ge [NeZero μ] {q : α → ℝ} {M : ℝ} (h : ∀ᵐ x ∂μ, q x ≤ M) :
    IsCoboundedUnder (· ≥ ·) (ae μ) q :=
  ⟨M, fun _ ha ↦ let ⟨_, hxa, hxM⟩ := (ha.and h).exists; le_trans hxa hxM⟩
/-- On a nonzero measure space, any a.e.-measurable exponent bounded a.e. in `[c₁, c₂]` with
`1 ≤ c₁` satisfies `IsBoundedExponent` with sharp bounds `essInf p μ` and `essSup p μ`. -/
theorem of_essInf_essSup [NeZero μ] {c₁ c₂ : ℝ} (hc₁ : 1 ≤ c₁) (hmeas : AEMeasurable p μ)
    (hbd : ∀ᵐ x ∂μ, p x ∈ Set.Icc c₁ c₂) : IsBoundedExponent p μ (essInf p μ) (essSup p μ) := by
  have hlo : ∀ᵐ x ∂μ, c₁ ≤ p x := hbd.mono fun _ hx ↦ hx.1
  have hhi : ∀ᵐ x ∂μ, p x ≤ c₂ := hbd.mono fun _ hx ↦ hx.2
  have hinf : ∀ᵐ x ∂μ, essInf p μ ≤ p x :=
    ae_essInf_le ⟨c₁, by simpa only [eventually_map] using hlo⟩
  have hsup : ∀ᵐ x ∂μ, p x ≤ essSup p μ :=
    ae_le_essSup ⟨c₂, by simpa only [eventually_map] using hhi⟩
  obtain ⟨_, hx1, hx2⟩ := (hinf.and hsup).exists
  exact ⟨hc₁.trans (le_essInf_of_ae_le c₁ hlo (cobounded_ge hhi)),
    hx1.trans hx2, hmeas, hinf.and hsup⟩
end IsBoundedExponent

/-- On a nonzero measure space, `IsBoundedExponent p μ pMin pMax` implies `pMin ≤ essInf p μ`. -/
theorem essInf_ge_of_isBoundedExponent [NeZero μ] (hp : IsBoundedExponent p μ pMin pMax) :
    pMin ≤ essInf p μ :=
  le_essInf_of_ae_le pMin hp.ae_pMin_le (IsBoundedExponent.cobounded_ge hp.ae_le_pMax)
/-- On a nonzero measure space, `IsBoundedExponent p μ pMin pMax` implies `essSup p μ ≤ pMax`. -/
theorem essSup_le_of_isBoundedExponent [NeZero μ] (hp : IsBoundedExponent p μ pMin pMax) :
    essSup p μ ≤ pMax :=
  essSup_le_of_ae_le pMax hp.ae_le_pMax (IsBoundedExponent.cobounded_le hp.ae_pMin_le)

/-- Every `IsBoundedExponent` witness yields an `IsBoundedVarExponent` instance. -/
theorem IsBoundedExponent.isBoundedVarExponent (hp : IsBoundedExponent p μ pMin pMax) :
    IsBoundedVarExponent p μ := ⟨hp.aemeasurable, hp.ae_one_le, ⟨pMax, hp.ae_le_pMax⟩⟩
/-- Every `IsBoundedVarExponent` admits an explicit `IsBoundedExponent p μ 1 pMax`. -/
theorem IsBoundedVarExponent.exists_isBoundedExponent [hp : IsBoundedVarExponent p μ] :
    ∃ pMax : ℝ, IsBoundedExponent p μ 1 pMax :=
  let ⟨M, hM⟩ := hp.bddAbove
  ⟨max 1 M, le_rfl, le_max_left 1 M, hp.aemeasurable,
    (hp.one_le.and hM).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (le_max_right 1 M)⟩⟩

end BoundedExponents

section ModularAndSeminorm
variable {α 𝕜 E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {p : α → ℝ} {u v : α → E}
  {μ : Measure α} {pMin pMax : ℝ}

/-- The extended-real variable-exponent modular `∫⁻ x, ‖u x‖ₑ ^ p x ∂μ`. -/
abbrev eVarLpModular (p : α → ℝ) (u : α → E) (μ : Measure α) : ℝ≥0∞ :=
  varExpModular p u μ
theorem eVarLpModular_def (p : α → ℝ) (u : α → E) (μ : Measure α) :
    eVarLpModular p u μ = ∫⁻ x, (‖u x‖ₑ) ^ p x ∂μ := rfl
/-- The real-valued variable-exponent modular `∫ x, ‖u x‖ ^ p x ∂μ`. -/
@[expose] def varLpModular (p : α → ℝ) (u : α → E) (μ : Measure α) : ℝ := ∫ x, ‖u x‖ ^ p x ∂μ
theorem varLpModular_def (p : α → ℝ) (u : α → E) (μ : Measure α) :
    varLpModular p u μ = ∫ x, ‖u x‖ ^ p x ∂μ := rfl
theorem varLpModular_nonneg (p : α → ℝ) (u : α → E) (μ : Measure α) : 0 ≤ varLpModular p u μ :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
/-- Almost-everywhere congruence invariance of `eVarLpModular`. -/
theorem eVarLpModular_congr_ae (h : u =ᵐ[μ] v) : eVarLpModular p u μ = eVarLpModular p v μ :=
  varExpModular_congr_ae h
/-- Almost-everywhere congruence invariance of `varLpModular`. -/
theorem varLpModular_congr_ae (h : u =ᵐ[μ] v) : varLpModular p u μ = varLpModular p v μ :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma ofReal_norm_rpow_eq {x : E} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (‖x‖ ^ t) = ‖x‖ₑ ^ t := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) ht, ofReal_norm]
private lemma ofReal_norm_div_rpow_eq {x : E} {r : ℝ≥0} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal ((‖x‖ / (r : ℝ)) ^ t) = (‖x‖ₑ / (r : ℝ≥0∞)) ^ t := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg x) r.coe_nonneg) ht,
    ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 hr), ofReal_norm, ENNReal.ofReal_coe_nnreal]

/-- For `0 ≤ p` a.e. and `Integrable (fun x ↦ ‖u x‖ ^ p x) μ`, `eVarLpModular p u μ` equals
`ENNReal.ofReal (varLpModular p u μ)`. -/
theorem eVarLpModular_eq_ofReal_varLpModular (hu : Integrable (fun x ↦ ‖u x‖ ^ p x) μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) : eVarLpModular p u μ = ENNReal.ofReal (varLpModular p u μ) := by
  rw [varLpModular_def, ofReal_integral_eq_lintegral_ofReal hu
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), eVarLpModular_def]
  exact lintegral_congr_ae (hp.mono fun _ hx ↦ (ofReal_norm_rpow_eq hx).symm)

/-- When `u` is a.e. strongly measurable, `p` is a.e. measurable and `≥ 0` a.e., and
`eVarLpModular p u μ < ∞`, `varLpModular p u μ = (eVarLpModular p u μ).toReal`. -/
theorem varLpModular_eq_toReal_eVarLpModular (hu : AEStronglyMeasurable u μ)
    (hp_meas : AEMeasurable p μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hfin : eVarLpModular p u μ < ∞) :
    varLpModular p u μ = (eVarLpModular p u μ).toReal := by
  have hint : Integrable (fun x ↦ ‖u x‖ ^ p x) μ :=
    ⟨(hu.norm.aemeasurable.pow hp_meas).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      rwa [lintegral_congr_ae (hp.mono fun _ hx ↦ ofReal_norm_rpow_eq hx)]⟩
  rw [eVarLpModular_eq_ofReal_varLpModular hint hp, ENNReal.toReal_ofReal (varLpModular_nonneg ..)]

/-- The extended-real variable-exponent Luxemburg seminorm
`⨅ (r : ℝ≥0) (_ : 0 < r) (_ : ∫⁻ x, (‖u x‖ₑ / r) ^ p x ∂μ ≤ 1), (r : ℝ≥0∞)`. -/
abbrev eVarLpNorm (p : α → ℝ) (u : α → E) (μ : Measure α) : ℝ≥0∞ :=
  eVarExpNorm p u μ
theorem eVarLpNorm_def (p : α → ℝ) (u : α → E) (μ : Measure α) :
    eVarLpNorm p u μ =
      ⨅ (r : ℝ≥0) (_ : 0 < r) (_ : ∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ ≤ 1), (r : ℝ≥0∞) := rfl
/-- The real-valued variable-exponent Luxemburg seminorm `(eVarLpNorm p u μ).toReal`. -/
abbrev varLpNorm (p : α → ℝ) (u : α → E) (μ : Measure α) : ℝ := varExpNorm p u μ
theorem varLpNorm_def (p : α → ℝ) (u : α → E) (μ : Measure α) :
    varLpNorm p u μ = (eVarLpNorm p u μ).toReal := rfl
theorem varLpNorm_nonneg (p : α → ℝ) (u : α → E) (μ : Measure α) : 0 ≤ varLpNorm p u μ :=
  varExpNorm_nonneg p u μ
theorem eVarLpNorm_congr_enorm_ae {u : α → E₁} {v : α → E₂} (h : ∀ᵐ x ∂μ, ‖u x‖ₑ = ‖v x‖ₑ) :
    eVarLpNorm p u μ = eVarLpNorm p v μ := eVarExpNorm_congr_enorm_ae h
theorem eVarLpNorm_congr_ae (h : u =ᵐ[μ] v) : eVarLpNorm p u μ = eVarLpNorm p v μ :=
  eVarExpNorm_congr_ae h
theorem varLpNorm_congr_ae (h : u =ᵐ[μ] v) : varLpNorm p u μ = varLpNorm p v μ :=
  varExpNorm_congr_ae h
theorem eVarLpNorm_neg (p : α → ℝ) (u : α → E) (μ : Measure α) :
    eVarLpNorm p (-u) μ = eVarLpNorm p u μ := eVarExpNorm_neg p u μ
/-- The extended Luxemburg seminorm of `0` vanishes whenever `0 < p` a.e. -/
theorem eVarLpNorm_zero (hp : ∀ᵐ x ∂μ, 0 < p x) : eVarLpNorm p (0 : α → E) μ = 0 :=
  eVarExpNorm_zero_of_pos hp
/-- Pointwise a.e. monotonicity of `eVarLpNorm` when `0 ≤ p` a.e. -/
theorem eVarLpNorm_mono_ae {u : α → E₁} {v : α → E₂} (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (huv : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ‖v x‖ₑ) : eVarLpNorm p u μ ≤ eVarLpNorm p v μ :=
  eVarExpNorm_mono_ae hp huv

/-- **Scalar homogeneity of `eVarLpNorm`** over any normed field `𝕜` when `0 < p` a.e. -/
theorem eVarLpNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (hp : ∀ᵐ x ∂μ, 0 < p x)
    (k : 𝕜) (u : α → E) : eVarLpNorm p (k • u) μ = ‖k‖ₑ * eVarLpNorm p u μ :=
  eVarExpNorm_const_smul_of_pos hp k u

/-- **Scalar homogeneity of `varLpNorm`** over any normed field `𝕜` when `0 < p` a.e. -/
theorem varLpNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (hp : ∀ᵐ x ∂μ, 0 < p x)
    (k : 𝕜) (u : α → E) : varLpNorm p (k • u) μ = ‖k‖ * varLpNorm p u μ :=
  varExpNorm_const_smul_of_pos hp k u

/-- Membership in $L^{p(\cdot)}(\mu; E)$: `AEStronglyMeasurable u μ ∧ eVarLpNorm p u μ < ∞`. -/
abbrev MemVarLp (p : α → ℝ) (u : α → E) (μ : Measure α) : Prop := MemVarExpLp p u μ
theorem memVarLp_def (p : α → ℝ) (u : α → E) (μ : Measure α) :
    MemVarLp p u μ ↔ AEStronglyMeasurable u μ ∧ eVarLpNorm p u μ < ∞ := Iff.rfl
theorem memVarLp_iff :
    MemVarLp p u μ ↔ AEStronglyMeasurable u μ ∧ eVarLpNorm p u μ < ∞ := Iff.rfl
theorem MemVarLp.aestronglyMeasurable (hu : MemVarLp p u μ) : AEStronglyMeasurable u μ := hu.1
theorem MemVarLp.eVarLpNorm_lt_top (hu : MemVarLp p u μ) : eVarLpNorm p u μ < ∞ := hu.2
theorem MemVarLp.congr_ae (hu : MemVarLp p u μ) (huv : u =ᵐ[μ] v) : MemVarLp p v μ :=
  MemVarExpLp.congr_ae hu huv
theorem MemVarLp.zero (hp : ∀ᵐ x ∂μ, 0 < p x) : MemVarLp p (0 : α → E) μ := MemVarExpLp.zero hp
theorem MemVarLp.neg (hu : MemVarLp p u μ) : MemVarLp p (-u) μ := MemVarExpLp.neg hu
theorem MemVarLp.const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (hp : ∀ᵐ x ∂μ, 0 < p x) (k : 𝕜)
    (hu : MemVarLp p u μ) : MemVarLp p (k • u) μ :=
  MemVarExpLp.const_smul hp k hu

private lemma lintegral_div_rpow_bounds (hp : IsBoundedExponent p μ pMin pMax)
    {r : ℝ≥0} (hr : 0 < r) :
    (max ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax))⁻¹ * eVarLpModular p u μ ≤
      ∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ ∧
    ∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ ≤
      (min ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax))⁻¹ * eVarLpModular p u μ := by
  have hpos : ∀ q : ℝ, 0 < (r : ℝ≥0∞) ^ q := fun _ ↦
    ENNReal.rpow_pos (ENNReal.coe_pos.2 hr) ENNReal.coe_ne_top
  have hmin0 : min ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax) ≠ 0 :=
    (lt_min (hpos pMin) (hpos pMax)).ne'
  have hmax0 : max ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax) ≠ 0 :=
    ((hpos pMin).trans_le (le_max_left _ _)).ne'
  have hbd : ∀ᵐ x ∂μ, min ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax) ≤ (r : ℝ≥0∞) ^ p x ∧
      (r : ℝ≥0∞) ^ p x ≤ max ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax) :=
    hp.ae_mem_Icc.mono fun _ hx ↦ (le_total (1 : ℝ≥0∞) r).elim
      (fun hr1 ↦ ⟨(min_le_left _ _).trans (ENNReal.rpow_le_rpow_of_exponent_le hr1 hx.1),
        (ENNReal.rpow_le_rpow_of_exponent_le hr1 hx.2).trans (le_max_right _ _)⟩)
      (fun hr1 ↦ ⟨(min_le_right _ _).trans (ENNReal.rpow_le_rpow_of_exponent_ge hr1 hx.2),
        (ENNReal.rpow_le_rpow_of_exponent_ge hr1 hx.1).trans (le_max_left _ _)⟩)
  have hrw : ∀ᵐ x ∂μ, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x = ((r : ℝ≥0∞) ^ p x)⁻¹ * ‖u x‖ₑ ^ p x :=
    hp.ae_nonneg.mono fun _ hpx ↦ by
      rw [ENNReal.div_rpow_of_nonneg _ _ hpx, div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [eVarLpModular_def, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hmax0)]
    exact lintegral_mono_ae ((hrw.and hbd).mono fun _ ⟨he, _, hh⟩ ↦
      he ▸ mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.2 hh) zero_le)
  · rw [eVarLpModular_def, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hmin0)]
    exact lintegral_mono_ae ((hrw.and hbd).mono fun _ ⟨he, hl, _⟩ ↦
      he ▸ mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.2 hl) zero_le)

/-- Under `IsBoundedExponent`, `eVarLpNorm p u μ < ∞ ↔ eVarLpModular p u μ < ∞`. -/
theorem eVarLpNorm_lt_top_iff_eVarLpModular_lt_top (hp : IsBoundedExponent p μ pMin pMax) :
    eVarLpNorm p u μ < ∞ ↔ eVarLpModular p u μ < ∞ := by
  refine ⟨fun hlt ↦ ?_, fun hmod ↦
    eVarExpNorm_lt_top_of_varExpModular_lt_top hp.ae_one_le hmod⟩
  simp only [eVarLpNorm_def, iInf_lt_iff, exists_prop] at hlt
  obtain ⟨r, hr, hint, -⟩ := hlt
  have hmax_top : max ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax) ≠ ∞ :=
    (max_lt (ENNReal.rpow_lt_top_of_nonneg hp.pMin_pos.le ENNReal.coe_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hp.pMax_pos.le ENNReal.coe_ne_top)).ne
  have hmax0 : max ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax) ≠ 0 :=
    ((ENNReal.rpow_pos (ENNReal.coe_pos.2 hr) ENNReal.coe_ne_top).trans_le (le_max_left _ _)).ne'
  have hle := (lintegral_div_rpow_bounds hp hr (u := u)).1.trans hint
  rw [ENNReal.inv_mul_le_iff hmax0 hmax_top, mul_one] at hle; exact hle.trans_lt hmax_top.lt_top

/-- Under `IsBoundedExponent`, `MemVarLp p u μ` iff `u` is a.e. strongly measurable and
`eVarLpModular p u μ < ∞`. -/
theorem memVarLp_iff_eVarLpModular_lt_top (hp : IsBoundedExponent p μ pMin pMax) :
    MemVarLp p u μ ↔ AEStronglyMeasurable u μ ∧ eVarLpModular p u μ < ∞ :=
  memVarExpLp_iff_varExpModular_lt_top hp.aemeasurable hp.1 hp.ae_mem_Icc

private lemma integrable_norm_div_rpow_of_memVarLp (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) {t : ℝ} (ht : 0 < t) : Integrable (fun x ↦ (‖u x‖ / t) ^ p x) μ := by
  let r : ℝ≥0 := ⟨t, ht.le⟩; have hr : 0 < r := ht
  have hmin0 : min ((r : ℝ≥0∞) ^ pMin) ((r : ℝ≥0∞) ^ pMax) ≠ 0 :=
    (lt_min (ENNReal.rpow_pos (ENNReal.coe_pos.2 hr) ENNReal.coe_ne_top)
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hr) ENNReal.coe_ne_top)).ne'
  refine ⟨((hu.1.norm.aemeasurable.div_const t).pow hp.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) ht.le) _),
    lintegral_congr_ae (hp.ae_nonneg.mono fun x hpx ↦
      show ENNReal.ofReal ((‖u x‖ / t) ^ p x) = (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x from
        ofReal_norm_div_rpow_eq (r := r) hr hpx)]
  exact (lintegral_div_rpow_bounds hp hr (u := u)).2.trans_lt
    (ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 hmin0).lt_top
      ((memVarLp_iff_eVarLpModular_lt_top hp).1 hu).2)

/-- Under `IsBoundedExponent`, `MemVarLp p u μ` holds iff `u` is a.e. strongly measurable and
`fun x ↦ ‖u x‖ ^ p x` is Bochner integrable. -/
theorem memVarLp_iff_integrable_rpow (hp : IsBoundedExponent p μ pMin pMax) :
    MemVarLp p u μ ↔ AEStronglyMeasurable u μ ∧ Integrable (fun x ↦ ‖u x‖ ^ p x) μ := by
  refine ⟨fun hu ↦ ⟨hu.1, by simpa using integrable_norm_div_rpow_of_memVarLp hp hu zero_lt_one⟩,
    fun ⟨hm, hint⟩ ↦ (memVarLp_iff_eVarLpModular_lt_top hp).2 ⟨hm, ?_⟩⟩
  rw [eVarLpModular_eq_ofReal_varLpModular hint hp.ae_nonneg]; exact ENNReal.ofReal_lt_top

/-- **Real infimum formula for the Luxemburg norm**: under `IsBoundedExponent` and `MemVarLp`,
`varLpNorm p u μ = sInf {t : ℝ | 0 < t ∧ ∫ x, (‖u x‖ / t) ^ p x ∂μ ≤ 1}`. -/
theorem varLpNorm_eq_sInf (hp : IsBoundedExponent p μ pMin pMax) (hu : MemVarLp p u μ) :
    varLpNorm p u μ = sInf {t : ℝ | 0 < t ∧ ∫ x, (‖u x‖ / t) ^ p x ∂μ ≤ 1} := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ ∫ x, (‖u x‖ / t) ^ p x ∂μ ≤ 1}
  have hmem : ∀ {r : ℝ≥0} (hr : 0 < r),
      (r : ℝ) ∈ S ↔ ∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ ≤ 1 := fun {r} hr ↦ by
    have hr' : (0 : ℝ) < r := hr
    have hl : ENNReal.ofReal (∫ x, (‖u x‖ / (r : ℝ)) ^ p x ∂μ) =
        ∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_div_rpow_of_memVarLp hp hu hr')
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) r.coe_nonneg) _)]
      exact lintegral_congr_ae (hp.ae_nonneg.mono fun _ hpx ↦ ofReal_norm_div_rpow_eq hr hpx)
    simp only [S, Set.mem_ofPred_eq, hr', true_and]; rw [← hl, ENNReal.ofReal_le_one]
  have hS_ne : S.Nonempty := by
    have hlt := hu.2; simp only [eVarLpNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨r, hr, hint, -⟩ := hlt; exact ⟨(r : ℝ), (hmem hr).2 hint⟩
  refine le_antisymm (le_csInf hS_ne fun t ht ↦ ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · let r : ℝ≥0 := ⟨t, ht.1.le⟩
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top
      (iInf₂_le_of_le r ht.1 (iInf_le _ ((hmem (r := r) ht.1).1 ht)) :
        eVarLpNorm p u μ ≤ (r : ℝ≥0∞))
    rwa [ENNReal.coe_toReal, show (r : ℝ) = t from rfl] at h1
  · let r : ℝ≥0 := (eVarLpNorm p u μ).toNNReal + ⟨ε, hε.le⟩
    have hlt : eVarLpNorm p u μ < (r : ℝ≥0∞) := by
      have hne : eVarLpNorm p u μ ≠ ∞ := hu.2.ne
      rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right _ hε
    simp only [eVarLpNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, hd0, hd_int, hdr⟩ := hlt
    refine (csInf_le ⟨0, fun _ (ht : _ ∈ S) ↦ ht.1.le⟩ ((hmem hd0).2 hd_int)).trans
      ((NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 hdr).le).trans_eq ?_)
    rw [show (r : ℝ) = ((eVarLpNorm p u μ).toNNReal : ℝ) + ε from rfl,
      ENNReal.coe_toNNReal_eq_toReal, varLpNorm_def]

end ModularAndSeminorm

section UnitBallAndSandwich
variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] {p : α → ℝ} {u v : α → E}
  {μ : Measure α} {pMin pMax : ℝ}

/-- **Threshold attainment**: for `0 < r : ℝ≥0`, `eVarLpNorm p u μ ≤ r ↔ ∫⁻ (‖u‖ₑ / r)^p ≤ 1`. -/
theorem eVarLpNorm_le_coe_iff (hp : IsBoundedExponent p μ pMin pMax) (hu : AEStronglyMeasurable u μ)
    {r : ℝ≥0} (hr : 0 < r) :
    eVarLpNorm p u μ ≤ (r : ℝ≥0∞) ↔ ∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ ≤ 1 :=
  eVarExpNorm_le_coe_iff hp.aemeasurable hp.ae_nonneg hu hr

/-- **Unit-ball characterization**: `eVarLpNorm p u μ ≤ 1 ↔ eVarLpModular p u μ ≤ 1`. -/
theorem eVarLpNorm_le_one_iff (hp : IsBoundedExponent p μ pMin pMax)
    (hu : AEStronglyMeasurable u μ) : eVarLpNorm p u μ ≤ 1 ↔ eVarLpModular p u μ ≤ 1 :=
  eVarExpNorm_le_one_iff hp.aemeasurable hp.ae_nonneg hu

/-- **Nullity characterization**: `eVarLpNorm p u μ = 0 ↔ ∀ᵐ x ∂μ, ‖u x‖ = 0`. -/
theorem eVarLpNorm_eq_zero_iff (hp : IsBoundedExponent p μ pMin pMax)
    (hu : AEStronglyMeasurable u μ) : eVarLpNorm p u μ = 0 ↔ ∀ᵐ x ∂μ, ‖u x‖ = 0 :=
  eVarExpNorm_eq_zero_iff hp.aemeasurable hp.ae_one_le hu

/-- On a normed group `F`, `eVarLpNorm p u μ = 0 ↔ u =ᵐ[μ] 0`. -/
theorem eVarLpNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F] {u : α → F}
    (hp : IsBoundedExponent p μ pMin pMax) (hu : AEStronglyMeasurable u μ) :
    eVarLpNorm p u μ = 0 ↔ u =ᵐ[μ] 0 :=
  eVarExpNorm_eq_zero_iff_ae_eq_zero hp.aemeasurable hp.ae_one_le hu

/-- On a normed group `F`, for `MemVarLp p u μ`, `varLpNorm p u μ = 0 ↔ u =ᵐ[μ] 0`. -/
theorem varLpNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F] {u : α → F}
    (hp : IsBoundedExponent p μ pMin pMax) (hu : MemVarLp p u μ) :
    varLpNorm p u μ = 0 ↔ u =ᵐ[μ] 0 := by
  rw [varLpNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hu.2.ne,
    eVarLpNorm_eq_zero_iff_ae_eq_zero hp hu.1]

/-- **Minkowski / triangle inequality for `eVarLpNorm`** under `IsBoundedExponent`. -/
theorem eVarLpNorm_add_le (hp : IsBoundedExponent p μ pMin pMax) (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) :
    eVarLpNorm p (u + v) μ ≤ eVarLpNorm p u μ + eVarLpNorm p v μ :=
  eVarExpNorm_add_le hp.aemeasurable hp.ae_one_le hu hv

/-- **Triangle inequality for `varLpNorm`** on `MemVarLp`. -/
theorem varLpNorm_add_le (hp : IsBoundedExponent p μ pMin pMax) (hu : MemVarLp p u μ)
    (hv : MemVarLp p v μ) : varLpNorm p (u + v) μ ≤ varLpNorm p u μ + varLpNorm p v μ :=
  varExpNorm_add_le hp.aemeasurable hp.ae_one_le hu.1 hv.1 hu.2.ne hv.2.ne
/-- Closure of `MemVarLp` under addition under `IsBoundedExponent`. -/
theorem MemVarLp.add (hp : IsBoundedExponent p μ pMin pMax) (hu : MemVarLp p u μ)
    (hv : MemVarLp p v μ) : MemVarLp p (u + v) μ :=
  MemVarExpLp.add hp.aemeasurable hp.ae_one_le hu hv
/-- Closure of `MemVarLp` under subtraction under `IsBoundedExponent`. -/
theorem MemVarLp.sub (hp : IsBoundedExponent p μ pMin pMax) (hu : MemVarLp p u μ)
    (hv : MemVarLp p v μ) : MemVarLp p (u - v) μ :=
  MemVarExpLp.sub hp.aemeasurable hp.ae_one_le hu hv

/-- **Exact unit modular attainment**: if `MemVarLp p u μ` and `varLpNorm p u μ ≠ 0`, then
`∫ x, (‖u x‖ / varLpNorm p u μ) ^ p x ∂μ = 1`. -/
theorem varLpModular_div_varLpNorm_eq_one (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) (h0 : varLpNorm p u μ ≠ 0) :
    ∫ x, (‖u x‖ / varLpNorm p u μ) ^ p x ∂μ = 1 := by
  set r := varLpNorm p u μ with hr_def
  have hr : 0 < r := lt_of_le_of_ne (varLpNorm_nonneg p u μ) h0.symm
  have he0 : eVarLpNorm p u μ ≠ 0 := fun h ↦
    h0 (by rw [hr_def, varLpNorm_def, h, ENNReal.toReal_zero])
  let rnn : ℝ≥0 := (eVarLpNorm p u μ).toNNReal
  have hrnn : 0 < rnn := ENNReal.toNNReal_pos he0 hu.2.ne
  have hle1 : ∫ x, (‖u x‖ / r) ^ p x ∂μ ≤ 1 := by
    have hof : ENNReal.ofReal (∫ x, (‖u x‖ / r) ^ p x ∂μ) =
        ∫⁻ x, (‖u x‖ₑ / (rnn : ℝ≥0∞)) ^ p x ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_div_rpow_of_memVarLp hp hu hr)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) hr.le) _)]
      exact lintegral_congr_ae (hp.ae_nonneg.mono fun _ hpx ↦ by
        dsimp only; rw [hr_def, varLpNorm_def, ← ENNReal.coe_toNNReal_eq_toReal (eVarLpNorm p u μ)]
        exact ofReal_norm_div_rpow_eq hrnn hpx)
    exact ENNReal.ofReal_le_one.1 (hof ▸ (eVarLpNorm_le_coe_iff hp hu.1 hrnn).1
      (ENNReal.coe_toNNReal hu.2.ne).symm.le)
  refine le_antisymm hle1 ?_; by_contra hlt; push Not at hlt
  let cSeq : ℕ → ℝ := fun n ↦ r * (1 - 1 / ((n : ℝ) + 2))
  have hc_half : ∀ n, r / 2 ≤ cSeq n ∧ cSeq n < r := fun n ↦ by
    have h1 := one_div_le_one_div_of_le zero_lt_two
      (show (2 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [cSeq]; nlinarith, mul_lt_of_lt_one_right hr (sub_lt_self 1 (by positivity))⟩
  have htend_c : Tendsto cSeq atTop (𝓝 r) := by
    simpa [cSeq] using (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))) :
      Tendsto (fun n : ℕ ↦ r * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 (r * (1 - 0))))
  have htend_int : Tendsto (fun n ↦ ∫ x, (‖u x‖ / cSeq n) ^ p x ∂μ) atTop
      (𝓝 (∫ x, (‖u x‖ / r) ^ p x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (‖u x‖ / (r / 2)) ^ p x)
      (fun n ↦ ((hu.1.norm.aemeasurable.div_const (cSeq n)).pow
        hp.aemeasurable).aestronglyMeasurable)
      (integrable_norm_div_rpow_of_memVarLp hp hu (half_pos hr))
      (fun n ↦ hp.ae_nonneg.mono fun _ hpx ↦ by
        have hcn : 0 < cSeq n := (half_pos hr).trans_le (hc_half n).1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hcn.le) _)]
        exact Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hcn.le)
          (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) (hc_half n).1) hpx)
      (hp.ae_nonneg.mono fun _ hpx ↦
        ((Real.continuous_rpow_const hpx).tendsto _).comp (tendsto_const_nhds.div htend_c hr.ne'))
  obtain ⟨n, hn⟩ := (htend_int.eventually (Iio_mem_nhds hlt)).exists
  have hcn : 0 < cSeq n := (half_pos hr).trans_le (hc_half n).1
  let cnn : ℝ≥0 := ⟨cSeq n, hcn.le⟩
  have hle_c : eVarLpNorm p u μ ≤ (cnn : ℝ≥0∞) := by
    rw [eVarLpNorm_le_coe_iff hp hu.1 hcn]
    have hof : ∫⁻ x, (‖u x‖ₑ / (cnn : ℝ≥0∞)) ^ p x ∂μ =
        ENNReal.ofReal (∫ x, (‖u x‖ / cSeq n) ^ p x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_div_rpow_of_memVarLp hp hu hcn)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) hcn.le) _)]
      exact lintegral_congr_ae (hp.ae_nonneg.mono fun _ hpx ↦
        (ofReal_norm_div_rpow_eq (r := cnn) hcn hpx).symm)
    rw [hof]; exact ENNReal.ofReal_le_one.2 hn.le
  have hr_le : r ≤ cSeq n := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top hle_c; rwa [ENNReal.coe_toReal] at h
  linarith [(hc_half n).2]

private lemma varLpModular_sandwich_of_pos {qLo qHi : ℝ} (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) (hr : 0 < varLpNorm p u μ)
    (hlo : ∀ᵐ x ∂μ, varLpNorm p u μ ^ qLo ≤ varLpNorm p u μ ^ p x)
    (hhi : ∀ᵐ x ∂μ, varLpNorm p u μ ^ p x ≤ varLpNorm p u μ ^ qHi) :
    varLpNorm p u μ ^ qLo ≤ varLpModular p u μ ∧ varLpModular p u μ ≤ varLpNorm p u μ ^ qHi := by
  set r := varLpNorm p u μ
  have hunit := varLpModular_div_varLpNorm_eq_one hp hu hr.ne'
  have hint_u := ((memVarLp_iff_integrable_rpow hp).1 hu).2
  have hint_r := integrable_norm_div_rpow_of_memVarLp hp hu hr
  have hfac : ∀ x, ‖u x‖ ^ p x = r ^ p x * (‖u x‖ / r) ^ p x := fun x ↦ by
    rw [← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le), mul_div_cancel₀ _ hr.ne']
  have hnn : ∀ x, 0 ≤ (‖u x‖ / r) ^ p x := fun _ ↦
    Real.rpow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  refine ⟨(by rw [integral_const_mul, hunit, mul_one] :
      r ^ qLo = ∫ x, r ^ qLo * (‖u x‖ / r) ^ p x ∂μ).trans_le ?_,
    (by
      rw [varLpModular_def]
      exact integral_mono_ae hint_u (hint_r.const_mul _) (hhi.mono fun x hx ↦ by
        dsimp only; rw [hfac x]; exact mul_le_mul_of_nonneg_right hx (hnn x))
      : varLpModular p u μ ≤ ∫ x, r ^ qHi * (‖u x‖ / r) ^ p x ∂μ).trans_eq
      (by rw [integral_const_mul, hunit, mul_one])⟩
  rw [varLpModular_def]
  exact integral_mono_ae (hint_r.const_mul _) hint_u (hlo.mono fun x hx ↦ by
    dsimp only; rw [hfac x]; exact mul_le_mul_of_nonneg_right hx (hnn x))

/-- **Unit-ball modular sandwich**: if `varLpNorm p u μ ≤ 1`, then
`varLpNorm p u μ ^ pMax ≤ varLpModular p u μ ≤ varLpNorm p u μ ^ pMin`. -/
theorem varLpNorm_rpow_le_modular_and_le_of_le_one (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) (h1 : varLpNorm p u μ ≤ 1) :
    varLpNorm p u μ ^ pMax ≤ varLpModular p u μ ∧ varLpModular p u μ ≤ varLpNorm p u μ ^ pMin := by
  rcases eq_or_lt_of_le (varLpNorm_nonneg p u μ) with hr0 | hr
  · have he0 : eVarLpNorm p u μ = 0 := by
      have h := hr0.symm; rwa [varLpNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hu.2.ne] at h
    have hmod0 : varLpModular p u μ = 0 := by
      rw [varLpModular_def, ← integral_zero α ℝ (μ := μ)]
      exact integral_congr_ae (((eVarLpNorm_eq_zero_iff hp hu.1).1 he0).and hp.ae_pos |>.mono
        fun _ ⟨hux, hpx⟩ ↦ by dsimp only; rw [hux, Real.zero_rpow hpx.ne'])
    rw [← hr0, hmod0, Real.zero_rpow hp.pMax_pos.ne', Real.zero_rpow hp.pMin_pos.ne']
    exact ⟨le_rfl, le_rfl⟩
  exact varLpModular_sandwich_of_pos hp hu hr
    (hp.ae_le_pMax.mono fun _ hpx ↦ Real.rpow_le_rpow_of_exponent_ge hr h1 hpx)
    (hp.ae_pMin_le.mono fun _ hpx ↦ Real.rpow_le_rpow_of_exponent_ge hr h1 hpx)

/-- **Exterior modular sandwich**: if `1 ≤ varLpNorm p u μ`, then
`varLpNorm p u μ ^ pMin ≤ varLpModular p u μ ≤ varLpNorm p u μ ^ pMax`. -/
theorem varLpNorm_rpow_le_modular_and_le_of_one_le (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) (h1 : 1 ≤ varLpNorm p u μ) :
    varLpNorm p u μ ^ pMin ≤ varLpModular p u μ ∧ varLpModular p u μ ≤ varLpNorm p u μ ^ pMax :=
  varLpModular_sandwich_of_pos hp hu (zero_lt_one.trans_le h1)
    (hp.ae_pMin_le.mono fun _ hpx ↦ Real.rpow_le_rpow_of_exponent_le h1 hpx)
    (hp.ae_le_pMax.mono fun _ hpx ↦ Real.rpow_le_rpow_of_exponent_le h1 hpx)

/-- Strict exterior modular sandwich (`1 < varLpNorm p u μ`). -/
theorem varLpNorm_rpow_le_modular_and_le_of_one_lt (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) (h1 : 1 < varLpNorm p u μ) :
    varLpNorm p u μ ^ pMin ≤ varLpModular p u μ ∧ varLpModular p u μ ≤ varLpNorm p u μ ^ pMax :=
  varLpNorm_rpow_le_modular_and_le_of_one_le hp hu h1.le

/-- **Strict unit-ball equivalence**: `varLpNorm p u μ < 1 ↔ varLpModular p u μ < 1`. -/
theorem varLpNorm_lt_one_iff_modular_lt_one (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) : varLpNorm p u μ < 1 ↔ varLpModular p u μ < 1 := by
  refine ⟨fun hlt ↦ (varLpNorm_rpow_le_modular_and_le_of_le_one hp hu hlt.le).2.trans_lt
    (Real.rpow_lt_one (varLpNorm_nonneg p u μ) hlt hp.pMin_pos), fun hlt ↦ ?_⟩
  by_contra hge; push Not at hge
  linarith [(Real.one_le_rpow hge hp.pMin_pos.le).trans
    (varLpNorm_rpow_le_modular_and_le_of_one_le hp hu hge).1]

/-- **Strict exterior equivalence**: `1 < varLpNorm p u μ ↔ 1 < varLpModular p u μ`. -/
theorem one_lt_varLpNorm_iff_one_lt_modular (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) : 1 < varLpNorm p u μ ↔ 1 < varLpModular p u μ := by
  refine ⟨fun hgt ↦ (Real.one_lt_rpow hgt hp.pMin_pos).trans_le
    (varLpNorm_rpow_le_modular_and_le_of_one_le hp hu hgt.le).1, fun hgt ↦ ?_⟩
  by_contra hle; push Not at hle
  linarith [(varLpNorm_rpow_le_modular_and_le_of_le_one hp hu hle).2.trans
    (Real.rpow_le_one (varLpNorm_nonneg p u μ) hle hp.pMin_pos.le)]

/-- **Unit-sphere equivalence**: `varLpNorm p u μ = 1 ↔ varLpModular p u μ = 1`. -/
theorem varLpNorm_eq_one_iff_modular_eq_one (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) : varLpNorm p u μ = 1 ↔ varLpModular p u μ = 1 := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have h := varLpNorm_rpow_le_modular_and_le_of_le_one hp hu h1.le
    rw [h1, Real.one_rpow, Real.one_rpow] at h; exact le_antisymm h.2 h.1
  · have hnotlt : ¬ varLpNorm p u μ < 1 := by
      rw [varLpNorm_lt_one_iff_modular_lt_one hp hu, h1]; exact lt_irrefl 1
    have hnotgt : ¬ 1 < varLpNorm p u μ := by
      rw [one_lt_varLpNorm_iff_one_lt_modular hp hu, h1]; exact lt_irrefl 1
    exact le_antisymm (not_lt.1 hnotgt) (not_lt.1 hnotlt)

/-- **Combined min/max modular sandwich**:
`min (‖u‖ ^ pMin) (‖u‖ ^ pMax) ≤ varLpModular p u μ ≤ max (‖u‖ ^ pMin) (‖u‖ ^ pMax)`. -/
theorem min_rpow_le_modular_and_modular_le_max_rpow (hp : IsBoundedExponent p μ pMin pMax)
    (hu : MemVarLp p u μ) :
    min (varLpNorm p u μ ^ pMin) (varLpNorm p u μ ^ pMax) ≤ varLpModular p u μ ∧
      varLpModular p u μ ≤ max (varLpNorm p u μ ^ pMin) (varLpNorm p u μ ^ pMax) :=
  (le_total (varLpNorm p u μ) 1).elim
    (fun hle ↦ let h := varLpNorm_rpow_le_modular_and_le_of_le_one hp hu hle
      ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_left _ _)⟩)
    (fun hge ↦ let h := varLpNorm_rpow_le_modular_and_le_of_one_le hp hu hge
      ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_right _ _)⟩)

/-- **Norm–modular convergence to zero**: `varLpNorm p (w m) μ → 0 ↔ varLpModular p (w m) μ → 0`. -/
theorem tendsto_varLpNorm_zero_iff_tendsto_modular {w : ℕ → α → E}
    (hp : IsBoundedExponent p μ pMin pMax) (hw : ∀ m, MemVarLp p (w m) μ) :
    Tendsto (fun m ↦ varLpNorm p (w m) μ) atTop (𝓝 0) ↔
      Tendsto (fun m ↦ varLpModular p (w m) μ) atTop (𝓝 0) := by
  refine ⟨fun hnorm ↦ ?_, fun hmod ↦ ?_⟩
  · have hpow : Tendsto (fun m ↦ varLpNorm p (w m) μ ^ pMin) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hp.pMin_pos.ne'] using
        ((Real.continuous_rpow_const hp.pMin_pos.le).tendsto 0).comp hnorm
    refine squeeze_zero' (Eventually.of_forall fun m ↦ varLpModular_nonneg p (w m) μ) ?_ hpow
    filter_upwards [hnorm.eventually (Iio_mem_nhds zero_lt_one)] with m hm
    exact (varLpNorm_rpow_le_modular_and_le_of_le_one hp (hw m) hm.le).2
  · have hpow : Tendsto (fun m ↦ varLpModular p (w m) μ ^ pMax⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (inv_pos.2 hp.pMax_pos).ne'] using
        ((Real.continuous_rpow_const (inv_pos.2 hp.pMax_pos).le).tendsto 0).comp hmod
    refine squeeze_zero' (Eventually.of_forall fun m ↦ varLpNorm_nonneg p (w m) μ) ?_ hpow
    filter_upwards [hmod.eventually (Iio_mem_nhds zero_lt_one)] with m hm
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg (varLpNorm_nonneg _ _ _) _)
      (varLpNorm_rpow_le_modular_and_le_of_le_one hp (hw m)
        ((varLpNorm_lt_one_iff_modular_lt_one hp (hw m)).2 hm).le).1 (inv_pos.2 hp.pMax_pos).le
    rwa [← Real.rpow_mul (varLpNorm_nonneg _ _ _), mul_inv_cancel₀ hp.pMax_pos.ne',
      Real.rpow_one] at hle

/-- **Norm–modular convergence equivalence for differences**:
`varLpNorm p (uSeq m - u) μ → 0 ↔ varLpModular p (uSeq m - u) μ → 0`. -/
theorem tendsto_varLpNorm_sub_iff_tendsto_modular {uSeq : ℕ → α → E}
    (hp : IsBoundedExponent p μ pMin pMax) (huSeq : ∀ m, MemVarLp p (uSeq m) μ)
    (hu : MemVarLp p u μ) :
    Tendsto (fun m ↦ varLpNorm p (uSeq m - u) μ) atTop (𝓝 0) ↔
      Tendsto (fun m ↦ varLpModular p (uSeq m - u) μ) atTop (𝓝 0) :=
  tendsto_varLpNorm_zero_iff_tendsto_modular hp fun m ↦ (huSeq m).sub hp hu

end UnitBallAndSandwich

section QuotientVariableLp

/-- The variable-exponent Lebesgue space `VariableLp E p μ` ($L^{p(\cdot)}(\mu; E)$) as an
abbreviation for the canonical carrier `VarExpLp E p μ` under `[IsBoundedVarExponent p μ]`. -/
abbrev VariableLp {α : Type*} (E : Type*) [MeasurableSpace α] [NormedAddCommGroup E]
    (p : α → ℝ) (μ : Measure α := by volume_tac) [IsBoundedVarExponent p μ] :
    AddSubgroup (α →ₘ[μ] E) :=
  VarExpLp E p μ

variable {α 𝕜 E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {p : α → ℝ} {μ : Measure α} [IsBoundedVarExponent p μ]

/-- Construct an element of `VariableLp E p μ` from a representative function in `MemVarLp`. -/
abbrev MemVarLp.toVariableLp (u : α → E) (hu : MemVarLp p u μ) : VariableLp E p μ :=
  MemVarExpLp.toVarExpLp u hu

namespace VariableLp

@[ext high] theorem ext {u v : VariableLp E p μ} (h : (u : α → E) =ᵐ[μ] v) : u = v :=
  VarExpLp.ext h
theorem mem_iff {u : α →ₘ[μ] E} :
    u ∈ VariableLp E p μ ↔ eVarLpNorm p u μ < ∞ := Iff.rfl
theorem eVarLpNorm_lt_top (u : VariableLp E p μ) : eVarLpNorm p u μ < ∞ := u.prop
theorem eVarLpNorm_ne_top (u : VariableLp E p μ) : eVarLpNorm p u μ ≠ ∞ := (eVarLpNorm_lt_top u).ne
@[fun_prop] protected theorem stronglyMeasurable (u : VariableLp E p μ) : StronglyMeasurable u :=
  u.val.stronglyMeasurable
@[fun_prop] protected theorem aestronglyMeasurable (u : VariableLp E p μ) :
    AEStronglyMeasurable u μ := u.val.aestronglyMeasurable
protected theorem memVarLp (u : VariableLp E p μ) : MemVarLp p u μ :=
  VarExpLp.memVarExpLp u
theorem coeFn_zero : ⇑(0 : VariableLp E p μ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
theorem coeFn_neg (u : VariableLp E p μ) : ⇑(-u) =ᵐ[μ] -u := AEEqFun.coeFn_neg _
theorem coeFn_add (u v : VariableLp E p μ) : ⇑(u + v) =ᵐ[μ] u + v := AEEqFun.coeFn_add _ _
theorem coeFn_sub (u v : VariableLp E p μ) : ⇑(u - v) =ᵐ[μ] u - v := AEEqFun.coeFn_sub _ _
theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (u : ι → VariableLp E p μ) :
    ⇑(∑ i ∈ s, u i) =ᵐ[μ] ∑ i ∈ s, ⇑(u i) :=
  VarExpLp.coeFn_finsetSum s u
theorem coeFn_toVariableLp {u : α → E} (hu : MemVarLp p u μ) :
    ⇑(hu.toVariableLp u) =ᵐ[μ] u := AEEqFun.coeFn_mk u hu.aestronglyMeasurable
theorem toVariableLp_congr {u v : α → E} (hu : MemVarLp p u μ) (hv : MemVarLp p v μ)
    (huv : u =ᵐ[μ] v) : hu.toVariableLp u = hv.toVariableLp v :=
  ext <| (coeFn_toVariableLp hu).trans (huv.trans (coeFn_toVariableLp hv).symm)
theorem toVariableLp_eq_iff {u v : α → E} (hu : MemVarLp p u μ) (hv : MemVarLp p v μ) :
    hu.toVariableLp u = hv.toVariableLp v ↔ u =ᵐ[μ] v :=
  VarExpLp.toVarExpLp_eq_iff hu hv
theorem toVariableLp_coeFn (u : VariableLp E p μ) :
    (VariableLp.memVarLp u).toVariableLp u = u := ext (coeFn_toVariableLp _)

theorem norm_def (u : VariableLp E p μ) : ‖u‖ = varLpNorm p u μ := rfl
theorem norm_toVariableLp {u : α → E} (hu : MemVarLp p u μ) :
    ‖hu.toVariableLp u‖ = varLpNorm p u μ :=
  VarExpLp.norm_toVarExpLp hu
theorem eq_zero_iff_ae_eq_zero {u : VariableLp E p μ} : u = 0 ↔ (u : α → E) =ᵐ[μ] 0 :=
  VarExpLp.eq_zero_iff_ae_eq_zero
protected theorem edist_dist (u v : VariableLp E p μ) : edist u v = .ofReal (dist u v) :=
  VarExpLp.edist_dist u v
/-- The extended norm on `VariableLp E p μ` equals `eVarLpNorm`. -/
theorem enorm_def (u : VariableLp E p μ) : ‖u‖ₑ = eVarLpNorm p u μ :=
  VarExpLp.enorm_def u
/-- Pointwise a.e. norm domination implies Luxemburg norm domination in `VariableLp`. -/
theorem norm_le_norm_of_ae_le {u : VariableLp E p μ} {v : VariableLp F p μ}
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) : ‖u‖ ≤ ‖v‖ :=
  VarExpLp.norm_le_norm_of_ae_le h
theorem coeFn_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜) (u : VariableLp E p μ) :
    ⇑(k • u) =ᵐ[μ] k • ⇑u := AEEqFun.coeFn_smul k (u : α →ₘ[μ] E)

variable {pMin pMax : ℝ}
/-- Strict unit-ball equivalence on `VariableLp E p μ`. -/
theorem norm_lt_one_iff_modular_lt_one (hpb : IsBoundedExponent p μ pMin pMax)
    (u : VariableLp E p μ) : ‖u‖ < 1 ↔ varLpModular p u μ < 1 :=
  varLpNorm_lt_one_iff_modular_lt_one hpb (VariableLp.memVarLp u)
/-- Unit-sphere equivalence on `VariableLp E p μ`. -/
theorem norm_eq_one_iff_modular_eq_one (hpb : IsBoundedExponent p μ pMin pMax)
    (u : VariableLp E p μ) : ‖u‖ = 1 ↔ varLpModular p u μ = 1 :=
  varLpNorm_eq_one_iff_modular_eq_one hpb (VariableLp.memVarLp u)
/-- Strict exterior equivalence on `VariableLp E p μ`. -/
theorem one_lt_norm_iff_one_lt_modular (hpb : IsBoundedExponent p μ pMin pMax)
    (u : VariableLp E p μ) : 1 < ‖u‖ ↔ 1 < varLpModular p u μ :=
  one_lt_varLpNorm_iff_one_lt_modular hpb (VariableLp.memVarLp u)
/-- Unit-ball power sandwich bounds on `VariableLp E p μ`. -/
theorem norm_rpow_le_modular_and_le_of_le_one (hpb : IsBoundedExponent p μ pMin pMax)
    {u : VariableLp E p μ} (h1 : ‖u‖ ≤ 1) :
    ‖u‖ ^ pMax ≤ varLpModular p u μ ∧ varLpModular p u μ ≤ ‖u‖ ^ pMin :=
  varLpNorm_rpow_le_modular_and_le_of_le_one hpb (VariableLp.memVarLp u) h1
/-- Exterior power sandwich bounds on `VariableLp E p μ`. -/
theorem norm_rpow_le_modular_and_le_of_one_le (hpb : IsBoundedExponent p μ pMin pMax)
    {u : VariableLp E p μ} (h1 : 1 ≤ ‖u‖) :
    ‖u‖ ^ pMin ≤ varLpModular p u μ ∧ varLpModular p u μ ≤ ‖u‖ ^ pMax :=
  varLpNorm_rpow_le_modular_and_le_of_one_le hpb (VariableLp.memVarLp u) h1
/-- Strict exterior power sandwich bounds on `VariableLp E p μ`. -/
theorem norm_rpow_le_modular_and_le_of_one_lt (hpb : IsBoundedExponent p μ pMin pMax)
    {u : VariableLp E p μ} (h1 : 1 < ‖u‖) :
    ‖u‖ ^ pMin ≤ varLpModular p u μ ∧ varLpModular p u μ ≤ ‖u‖ ^ pMax :=
  norm_rpow_le_modular_and_le_of_one_le hpb h1.le
/-- Combined min/max modular sandwich bounds on `VariableLp E p μ`. -/
theorem min_rpow_le_modular_and_modular_le_max_rpow (hpb : IsBoundedExponent p μ pMin pMax)
    (u : VariableLp E p μ) :
    min (‖u‖ ^ pMin) (‖u‖ ^ pMax) ≤ varLpModular p u μ ∧
      varLpModular p u μ ≤ max (‖u‖ ^ pMin) (‖u‖ ^ pMax) :=
  MeasureTheory.min_rpow_le_modular_and_modular_le_max_rpow hpb (VariableLp.memVarLp u)
/-- Norm–modular convergence equivalence on `VariableLp E p μ`. -/
theorem tendsto_norm_sub_iff_tendsto_modular (hpb : IsBoundedExponent p μ pMin pMax)
    (uSeq : ℕ → VariableLp E p μ) (u : VariableLp E p μ) :
    Tendsto (fun m ↦ ‖uSeq m - u‖) atTop (𝓝 0) ↔
      Tendsto (fun m ↦ varLpModular p (uSeq m - u) μ) atTop (𝓝 0) :=
  tendsto_varLpNorm_zero_iff_tendsto_modular hpb fun m ↦ VariableLp.memVarLp (uSeq m - u)

end VariableLp
end QuotientVariableLp

section ConstantExponent
variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]

/-- For any constant exponent `c > 0`, `eVarLpNorm (fun _ ↦ c) u μ = eLpNorm' u c μ`. -/
theorem eVarLpNorm_const_eq_eLpNorm' {c : ℝ} (hc : 0 < c) (u : α → E) (μ : Measure α) :
    eVarLpNorm (fun _ ↦ c) u μ = eLpNorm' u c μ := by
  have hcond : ∀ {r : ℝ≥0}, 0 < r →
      (∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ c ∂μ ≤ 1 ↔ eLpNorm' u c μ ≤ (r : ℝ≥0∞)) := fun {r} hr ↦ by
    have hrp0 : (r : ℝ≥0∞) ^ c ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hr) ENNReal.coe_ne_top).ne'
    have hrp_top : (r : ℝ≥0∞) ^ c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hc.le ENNReal.coe_ne_top
    have hfn : ∀ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ c = ((r : ℝ≥0∞) ^ c)⁻¹ * ‖u x‖ₑ ^ c := fun _ ↦ by
      rw [ENNReal.div_rpow_of_nonneg _ _ hc.le, div_eq_mul_inv, mul_comm]
    simp_rw [hfn, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hrp0)]
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hc, ENNReal.inv_mul_le_iff hrp0 hrp_top,
      mul_one, ENNReal.rpow_le_rpow_iff hc]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_)
    (le_iInf₂ fun _ hr ↦ le_iInf fun hint ↦ (hcond hr).1 hint)
  have hr : 0 < (eLpNorm' u c μ).toNNReal + ε := add_pos_of_nonneg_of_pos zero_le hε
  rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add]
  exact iInf₂_le_of_le _ hr <| iInf_le _ <| (hcond hr).2 <|
    (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add

/-- **Constant-exponent reduction**: for `1 ≤ c` and `AEStronglyMeasurable u μ`,
`eVarLpNorm (fun _ ↦ c) u μ = eLpNorm u (ENNReal.ofReal c) μ`. -/
theorem eVarLpNorm_const {c : ℝ} (hc : 1 ≤ c) {u : α → E} {μ : Measure α}
    (hu : AEStronglyMeasurable u μ) :
    eVarLpNorm (fun _ ↦ c) u μ = eLpNorm u (ENNReal.ofReal c) μ :=
  eVarExpNorm_const hc hu

/-- **Constant-exponent membership reduction**: `MemVarLp (fun _ ↦ c) u μ ↔ MemLp u (.ofReal c) μ`.
-/
theorem memVarLp_const_iff_memLp {c : ℝ} (hc : 1 ≤ c) {u : α → E} {μ : Measure α} :
    MemVarLp (fun _ ↦ c) u μ ↔ MemLp u (ENNReal.ofReal c) μ :=
  memVarExpLp_const_iff hc

end ConstantExponent

section GeneralizedHolder
variable {α : Type*} [MeasurableSpace α] {p p' : α → ℝ} {μ : Measure α} {pMin pMax : ℝ}

/-- **Conjugate exponent bounds**: if `IsBoundedExponent p μ pMin pMax` with `1 < pMin` and
`1 / p x + 1 / p' x = 1` a.e., then `p'` is bounded between `pMax / (pMax - 1)` and
`pMin / (pMin - 1)`. -/
theorem IsBoundedExponent.conjugate (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) :
    IsBoundedExponent p' μ (pMax / (pMax - 1)) (pMin / (pMin - 1)) := by
  have hsubMin : 0 < pMin - 1 := sub_pos.2 hpMin
  have hsubMax : 0 < pMax - 1 := sub_pos.2 (hpMin.trans_le hp.2.1)
  have hconj_eq : p' =ᵐ[μ] fun x ↦ p x / (p x - 1) := by
    filter_upwards [hp.ae_pMin_le, hp'] with x hpx heq
    have hpx1 : 1 < p x := hpMin.trans_le hpx
    exact (Real.holderConjugate_iff_eq_conjExponent hpx1).1
      (Real.holderConjugate_iff.2 ⟨hpx1, by simpa [one_div] using heq⟩)
  refine ⟨(one_le_div hsubMax).2 (by linarith),
    (div_le_div_iff₀ hsubMax hsubMin).2 (by nlinarith [hp.2.1]),
    (hp.aemeasurable.div (hp.aemeasurable.sub aemeasurable_const)).congr hconj_eq.symm, ?_⟩
  filter_upwards [hp.ae_mem_Icc, hconj_eq] with x hx heq
  have hsubx : 0 < p x - 1 := sub_pos.2 (hpMin.trans_le hx.1); rw [heq]
  exact ⟨(div_le_div_iff₀ hsubMax hsubx).2 (by nlinarith [hx.2]),
    (div_le_div_iff₀ hsubx hsubMin).2 (by nlinarith [hx.1])⟩

/-- Under `IsBoundedExponent p μ pMin pMax` with `1 < pMin`, a conjugate exponent `p'` satisfies
`IsBoundedVarExponent p' μ`. -/
theorem IsBoundedExponent.isBoundedVarExponent_conjugate (hp : IsBoundedExponent p μ pMin pMax)
    (hpMin : 1 < pMin) (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) : IsBoundedVarExponent p' μ :=
  (hp.conjugate hpMin hp').isBoundedVarExponent

private lemma holder_core {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) {u : α → E₁} {v : α → E₂}
    (hu : MemVarLp p u μ) (hv : MemVarLp p' v μ) :
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ ∧
      ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ (1 + 1 / pMin - 1 / pMax) * varLpNorm p u μ * varLpNorm p' v μ := by
  have hpc := hp.conjugate hpMin hp'
  rcases eq_or_lt_of_le (varLpNorm_nonneg p u μ) with hA0 | hA
  · have he0 : eVarLpNorm p u μ = 0 := by
      have h := hA0.symm; rwa [varLpNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hu.2.ne] at h
    have hae0 : (fun x ↦ ‖u x‖ * ‖v x‖) =ᵐ[μ] fun _ ↦ 0 :=
      ((eVarLpNorm_eq_zero_iff hp hu.1).1 he0).mono fun _ hx ↦ by simp [hx]
    refine ⟨(integrable_zero α ℝ μ).congr hae0.symm, ?_⟩
    rw [integral_congr_ae hae0, integral_zero, ← hA0, mul_zero, zero_mul]
  rcases eq_or_lt_of_le (varLpNorm_nonneg p' v μ) with hB0 | hB
  · have he0 : eVarLpNorm p' v μ = 0 := by
      have h := hB0.symm; rwa [varLpNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hv.2.ne] at h
    have hae0 : (fun x ↦ ‖u x‖ * ‖v x‖) =ᵐ[μ] fun _ ↦ 0 :=
      ((eVarLpNorm_eq_zero_iff hpc hv.1).1 he0).mono fun _ hx ↦ by simp [hx]
    refine ⟨(integrable_zero α ℝ μ).congr hae0.symm, ?_⟩
    rw [integral_congr_ae hae0, integral_zero, ← hB0, mul_zero]
  set A := varLpNorm p u μ; set B := varLpNorm p' v μ
  have hint_u := integrable_norm_div_rpow_of_memVarLp hp hu hA
  have hint_v := integrable_norm_div_rpow_of_memVarLp hpc hv hB
  have hdom : Integrable (fun x ↦ (A * B) *
      ((1 / pMin) * (‖u x‖ / A) ^ p x + (1 - 1 / pMax) * (‖v x‖ / B) ^ p' x)) μ :=
    ((hint_u.const_mul (1 / pMin)).add (hint_v.const_mul (1 - 1 / pMax))).const_mul (A * B)
  have hpt : ∀ᵐ x ∂μ, ‖u x‖ * ‖v x‖ ≤ (A * B) *
      ((1 / pMin) * (‖u x‖ / A) ^ p x + (1 - 1 / pMax) * (‖v x‖ / B) ^ p' x) := by
    filter_upwards [hp.ae_mem_Icc, hp', hpc.ae_pos] with x hx heq hp'x
    have hpx1 : 1 < p x := hpMin.trans_le hx.1
    have hy := Real.mul_le_rpow_div_add_rpow_div (div_nonneg (norm_nonneg (u x)) hA.le)
      (div_nonneg (norm_nonneg (v x)) hB.le) hpx1 hp'x heq
    have h1 : (‖u x‖ / A) ^ p x / p x ≤ (1 / pMin) * (‖u x‖ / A) ^ p x := by
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp.pMin_pos hx.1)
        (Real.rpow_nonneg (by positivity) _)
    have h2 : (‖v x‖ / B) ^ p' x / p' x ≤ (1 - 1 / pMax) * (‖v x‖ / B) ^ p' x := by
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (by linarith [one_div_le_one_div_of_le (zero_lt_one.trans hpx1) hx.2])
        (Real.rpow_nonneg (by positivity) _)
    have hmul := mul_le_mul_of_nonneg_left (show (‖u x‖ / A) * (‖v x‖ / B) ≤
      (1 / pMin) * (‖u x‖ / A) ^ p x + (1 - 1 / pMax) * (‖v x‖ / B) ^ p' x by linarith)
      (mul_pos hA hB).le
    rwa [show (A * B) * ((‖u x‖ / A) * (‖v x‖ / B)) = ‖u x‖ * ‖v x‖ by field_simp [hA.ne', hB.ne']]
      at hmul
  have hint : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ := hdom.mono' (hu.1.norm.mul hv.1.norm)
    (hpt.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  refine ⟨hint, (integral_mono_ae hint hdom hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_add (hint_u.const_mul _) (hint_v.const_mul _),
    integral_const_mul, integral_const_mul, varLpModular_div_varLpNorm_eq_one hp hu hA.ne',
    varLpModular_div_varLpNorm_eq_one hpc hv hB.ne']; ring

/-- **Generalized H\"older integrability** for pointwise norms of `MemVarLp` functions. -/
theorem integrable_norm_mul_of_memVarLp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) {u : α → E₁} {v : α → E₂}
    (hu : MemVarLp p u μ) (hv : MemVarLp p' v μ) : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ :=
  (holder_core hp hpMin hp' hu hv).1
/-- **Kov\'a\v{c}ik–R\'akosn\'ik generalized H\"older inequality** for Bochner norms. -/
theorem integral_norm_mul_le_of_memVarLp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) {u : α → E₁} {v : α → E₂}
    (hu : MemVarLp p u μ) (hv : MemVarLp p' v μ) :
    ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ (1 + 1 / pMin - 1 / pMax) * varLpNorm p u μ * varLpNorm p' v μ :=
  (holder_core hp hpMin hp' hu hv).2
/-- Generalized H\"older integrability for real-valued `MemVarLp` functions. -/
theorem integrable_mul_of_memVarLp (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) {u v : α → ℝ}
    (hu : MemVarLp p u μ) (hv : MemVarLp p' v μ) : Integrable (fun x ↦ u x * v x) μ :=
  (integrable_norm_mul_of_memVarLp hp hpMin hp' hu hv).mono' (hu.1.mul hv.1)
    (Eventually.of_forall fun _ ↦ by simp [norm_mul])
/-- **Generalized H\"older inequality** for real-valued `MemVarLp` functions. -/
theorem integral_abs_mul_le_of_memVarLp (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) {u v : α → ℝ}
    (hu : MemVarLp p u μ) (hv : MemVarLp p' v μ) :
    ∫ x, |u x * v x| ∂μ ≤ (1 + 1 / pMin - 1 / pMax) * varLpNorm p u μ * varLpNorm p' v μ := by
  simpa only [Real.norm_eq_abs, ← abs_mul] using integral_norm_mul_le_of_memVarLp hp hpMin hp' hu hv
/-- Generalized H\"older integrability for the real inner product of `MemVarLp` functions. -/
theorem integrable_inner_of_memVarLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) {u v : α → F}
    (hu : MemVarLp p u μ) (hv : MemVarLp p' v μ) : Integrable (fun x ↦ ⟪u x, v x⟫_ℝ) μ :=
  (integrable_norm_mul_of_memVarLp hp hpMin hp' hu hv).mono'
    (continuous_inner.comp_aestronglyMeasurable (hu.1.prodMk hv.1))
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (u x) (v x))
/-- **Generalized H\"older inequality** for the real inner product of `MemVarLp` functions. -/
theorem integral_abs_inner_le_of_memVarLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) {u v : α → F}
    (hu : MemVarLp p u μ) (hv : MemVarLp p' v μ) :
    ∫ x, |⟪u x, v x⟫_ℝ| ∂μ ≤ (1 + 1 / pMin - 1 / pMax) * varLpNorm p u μ * varLpNorm p' v μ :=
  (integral_mono (integrable_inner_of_memVarLp hp hpMin hp' hu hv).abs
    (integrable_norm_mul_of_memVarLp hp hpMin hp' hu hv)
    fun x ↦ abs_real_inner_le_norm (u x) (v x)).trans
    (integral_norm_mul_le_of_memVarLp hp hpMin hp' hu hv)
/-- **Generalized H\"older integrability** on `VariableLp ℝ`. -/
theorem VariableLp.integrable_mul [IsBoundedVarExponent p μ] [IsBoundedVarExponent p' μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) (u : VariableLp ℝ p μ) (v : VariableLp ℝ p' μ) :
    Integrable (fun x ↦ u x * v x) μ :=
  integrable_mul_of_memVarLp hp hpMin hp' (VariableLp.memVarLp u) (VariableLp.memVarLp v)
/-- **Kov\'a\v{c}ik–R\'akosn\'ik generalized H\"older inequality** on `VariableLp ℝ`. -/
theorem VariableLp.integral_abs_mul_le [IsBoundedVarExponent p μ] [IsBoundedVarExponent p' μ]
    (hp : IsBoundedExponent p μ pMin pMax) (hpMin : 1 < pMin)
    (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1) (u : VariableLp ℝ p μ) (v : VariableLp ℝ p' μ) :
    ∫ x, |u x * v x| ∂μ ≤ (1 + 1 / pMin - 1 / pMax) * ‖u‖ * ‖v‖ :=
  integral_abs_mul_le_of_memVarLp hp hpMin hp' (VariableLp.memVarLp u) (VariableLp.memVarLp v)
/-- **Generalized H\"older integrability** for inner products on `VariableLp F`. -/
theorem VariableLp.integrable_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [IsBoundedVarExponent p μ] [IsBoundedVarExponent p' μ] (hp : IsBoundedExponent p μ pMin pMax)
    (hpMin : 1 < pMin) (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1)
    (u : VariableLp F p μ) (v : VariableLp F p' μ) : Integrable (fun x ↦ ⟪u x, v x⟫_ℝ) μ :=
  integrable_inner_of_memVarLp hp hpMin hp' (VariableLp.memVarLp u) (VariableLp.memVarLp v)
/-- **Kov\'a\v{c}ik–R\'akosn\'ik generalized H\"older inequality** for inner products on
`VariableLp F`. -/
theorem VariableLp.integral_abs_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [IsBoundedVarExponent p μ] [IsBoundedVarExponent p' μ] (hp : IsBoundedExponent p μ pMin pMax)
    (hpMin : 1 < pMin) (hp' : ∀ᵐ x ∂μ, 1 / p x + 1 / p' x = 1)
    (u : VariableLp F p μ) (v : VariableLp F p' μ) :
    ∫ x, |⟪u x, v x⟫_ℝ| ∂μ ≤ (1 + 1 / pMin - 1 / pMax) * ‖u‖ * ‖v‖ :=
  integral_abs_inner_le_of_memVarLp hp hpMin hp' (VariableLp.memVarLp u) (VariableLp.memVarLp v)

end GeneralizedHolder

section NonVacuityWitnesses

/-- The smooth nonconstant exponent `x ↦ 2 + (sin x) ^ 2` lies in `[2, 3]` everywhere. -/
theorem isBoundedExponent_two_add_sin_sq (μ : Measure ℝ) :
    IsBoundedExponent (fun x : ℝ ↦ 2 + Real.sin x ^ 2) μ 2 3 := by
  refine ⟨by norm_num, by norm_num,
    (continuous_const.add (Real.continuous_sin.pow 2)).measurable.aemeasurable,
    Eventually.of_forall fun x ↦ ⟨by nlinarith [sq_nonneg (Real.sin x)], ?_⟩⟩
  linarith [show Real.sin x ^ 2 ≤ 1 by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]]
/-- `x ↦ 2 + (sin x) ^ 2` satisfies `IsBoundedVarExponent` for every measure on `ℝ`. -/
instance isBoundedVarExponent_two_add_sin_sq (μ : Measure ℝ) :
    IsBoundedVarExponent (fun x : ℝ ↦ 2 + Real.sin x ^ 2) μ :=
  (isBoundedExponent_two_add_sin_sq μ).isBoundedVarExponent
/-- **Positive non-vacuity witness**: `L^{2 + sin²(·)}((0, 1); ℝ)` is nontrivial. -/
theorem nontrivial_variableLp_sin :
    Nontrivial (VariableLp ℝ (fun x : ℝ ↦ 2 + Real.sin x ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hmem : MemVarLp (fun x : ℝ ↦ 2 + Real.sin x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    (memVarLp_iff_eVarLpModular_lt_top (isBoundedExponent_two_add_sin_sq μ)).2
      ⟨aestronglyMeasurable_const, by rw [eVarLpModular_def]; simp [μ, Real.volume_Ioo]⟩
  refine ⟨⟨hmem.toVariableLp (fun _ ↦ 1), 0, fun h ↦ ?_⟩⟩
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
    (VariableLp.coeFn_toVariableLp hmem).symm.trans (VariableLp.eq_zero_iff_ae_eq_zero.1 h)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have h1 : μ (Set.Ioo (0 : ℝ) 1) = 0 := by rw [h0]; simp
    have h2 : μ (Set.Ioo (0 : ℝ) 1) = 1 := by simp [μ, Real.volume_Ioo]
    exact one_ne_zero (h2.symm.trans h1)
  have : (ae μ).NeBot := ae_neBot.2 hμ_ne
  obtain ⟨_, hx⟩ := hae.exists; exact one_ne_zero hx
/-- **Negative witness**: constant `1` on `(ℝ, volume)` fails `MemVarLp` for bounded exponents. -/
theorem not_memVarLp_const_one_volume {p : ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsBoundedExponent p (volume : Measure ℝ) pMin pMax) :
    ¬ MemVarLp p (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := fun hmem ↦ by
  have hmod := ((memVarLp_iff_eVarLpModular_lt_top hp).1 hmem).2
  rw [eVarLpModular_def] at hmod; simp at hmod

end NonVacuityWitnesses
end MeasureTheory
