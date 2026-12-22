module

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.Basic
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Tactic.TFAE

/-!
# Rørdam Cut-Down Calculus and Murray–von Neumann Projection Recovery

Develops Rørdam's functional cut-down calculus for $(a - \varepsilon)_+$ in any non-unital
$C^*$-algebra, including positivity, Loewner domination, norm approximation, semigroup composition,
vanishing characterization, exact cut-down and plateau factorizations, spectral-gap recovery of
Murray–von Neumann subequivalence on $*$-projections, and exact agreement between Cuntz and
Murray–von Neumann comparison on $\mathcal{P}(A)$.

## Main declarations

- `CStarAlgebra.cutDown_nonneg`, `CStarAlgebra.cutDown_le_self`,
  `CStarAlgebra.norm_cutDown_sub_self_le`, `CStarAlgebra.cuntzSubequiv_cutDown`,
  `CStarAlgebra.cutDown_zero_eps`, `CStarAlgebra.cutDown_cutDown`,
  `CStarAlgebra.cutDown_eq_zero_iff`, `CStarAlgebra.cuntzSubequiv_of_forall_cutDown`:
  order, norm, semigroup, and vanishing properties of $(a - \varepsilon)_+$.
- `CStarAlgebra.exists_cutDown_eq_star_mul_cutDown`,
  `CStarAlgebra.exists_cutDown_eq_star_mul_plateau`: Rørdam's exact cut-down and plateau
  factorizations for $0 < \delta < \varepsilon$.
- `CStarAlgebra.murrayVonNeumannSubequiv_imp_norm_lt_one`,
  `CStarAlgebra.murrayVonNeumannSubequiv_of_norm_lt_one`,
  `CStarAlgebra.cuntzSubequiv_iff_exists_norm_lt_one`,
  `CStarAlgebra.cuntzSubequiv_iff_murrayVonNeumannSubequiv`,
  `CStarAlgebra.cuntzSubequiv_projection_tfae`,
  `CStarAlgebra.cuntzEquiv_iff_murrayVonNeumannSubequiv_and`,
  `CStarAlgebra.cfcₙ_plateauFun_of_isStarProjection`: spectral-gap recovery, exact agreement of
  Cuntz and Murray–von Neumann comparison on projections, and plateau idempotence on projections.

## References

* Jamie Bell, *Nonamenable groups whose reduced group C*-algebras are not pure*,
  arXiv:2609.10653 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra

namespace CStarAlgebra

/-! ### Rørdam Cut-Down Calculus and Projection Recovery -/

private lemma cfcₙ_conj_self {A : Type*} [NonUnitalCStarAlgebra A] {a : A} {f g : ℝ → ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0) (hg : Continuous g) (hg0 : g 0 = 0) :
    cfcₙ f a * cfcₙ g a * cfcₙ f a = cfcₙ (fun t ↦ f t * g t * f t) a := by
  rw [← cfcₙ_mul f g a hf.continuousOn hf0 hg.continuousOn hg0,
    ← cfcₙ_mul (fun t ↦ f t * g t) f a (hf.mul hg).continuousOn (by simp [hf0]) hf.continuousOn hf0]

section CutDownAndProjections
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every $\varepsilon$-cut-down $(a - \varepsilon)_+$ lies in the positive cone $A_+$. -/
@[simp] theorem cutDown_nonneg (ε : ℝ) (a : A) : 0 ≤ cutDown ε a :=
  cfcₙ_nonneg fun t _ ↦ cutFun_nonneg ε t

/-- For $a \in A_+$ and $\varepsilon \ge 0$, $(a - \varepsilon)_+ \le a$. -/
theorem cutDown_le_self {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) : cutDown ε a ≤ a := by
  rw [cutDown_def]; conv_rhs => rw [← cfcₙ_id' ℝ a ha.isSelfAdjoint]
  exact cfcₙ_mono (fun t ht ↦ max_le (by linarith) (quasispectrum_nonneg_of_nonneg a ha t ht))
    (continuous_cutFun ε).continuousOn continuousOn_id (cutFun_zero_of_nonneg hε) rfl

/-- Norm bound $\|(a - \varepsilon)_+ - a\| \le \varepsilon$ on $A_+$ for $\varepsilon \ge 0$. -/
theorem norm_cutDown_sub_self_le {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖cutDown ε a - a‖ ≤ ε := by
  rw [cutDown_def]; conv_lhs => enter [1, 2]; rw [← cfcₙ_id' ℝ a ha.isSelfAdjoint]
  rw [← cfcₙ_sub (cutFun ε) (fun t : ℝ ↦ t) a (continuous_cutFun ε).continuousOn
    (cutFun_zero_of_nonneg hε) continuousOn_id rfl]
  refine norm_cfcₙ_le fun t ht ↦ ?_; have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
  rw [Real.norm_eq_abs, abs_le, cutFun_apply]; by_cases htε : t ≤ ε
  · rw [max_eq_right (by linarith)]; constructor <;> linarith
  · push Not at htε; rw [max_eq_left (by linarith)]; constructor <;> linarith

/-- Cut-down subequivalence $(a - \varepsilon)_+ \precsim_{\mathrm{Cu}} a$ ($\varepsilon \ge 0$). -/
theorem cuntzSubequiv_cutDown {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    CuntzSubequiv (cutDown ε a) a := .of_le (cutDown_nonneg ε a) (cutDown_le_self ha hε)

/-- Zero-threshold identity $(a - 0)_+ = a$ for $a \in A_+$. -/
@[simp] theorem cutDown_zero_eps {a : A} (ha : 0 ≤ a) : cutDown 0 a = a := by
  rw [cutDown_def]; conv_rhs => rw [← cfcₙ_id' ℝ a ha.isSelfAdjoint]
  exact cfcₙ_congr fun t ht ↦ by
    rw [cutFun_apply, sub_zero, max_eq_left (quasispectrum_nonneg_of_nonneg a ha t ht)]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Iterated cut-down semigroup law for $\varepsilon_1, \varepsilon_2 \ge 0$. -/
theorem cutDown_cutDown (a : A) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    cutDown ε₂ (cutDown ε₁ a) = cutDown (ε₁ + ε₂) a := by
  by_cases ha : IsSelfAdjoint a
  · rw [cutDown_def, cutDown_def, cutDown_def,
      ← cfcₙ_comp (cutFun ε₂) (cutFun ε₁) a (continuous_cutFun ε₂).continuousOn
        (cutFun_zero_of_nonneg hε₂) (continuous_cutFun ε₁).continuousOn
        (cutFun_zero_of_nonneg hε₁) ha]
    refine cfcₙ_congr fun t _ ↦ ?_; simp only [Function.comp_apply, cutFun_apply]
    by_cases ht1 : t ≤ ε₁
    · rw [max_eq_right (show t - (ε₁ + ε₂) ≤ 0 by linarith),
        max_eq_right (show t - ε₁ ≤ 0 by linarith), max_eq_right (by linarith)]
    · push Not at ht1; rw [max_eq_left (show 0 ≤ t - ε₁ by linarith), sub_sub]
  · simp [cutDown_def, cfcₙ_apply_of_not_predicate a ha]

/-- Vanishing criterion $(a - \varepsilon)_+ = 0 \iff \|a\| \le \varepsilon$ on $A_+$. -/
theorem cutDown_eq_zero_iff {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    cutDown ε a = 0 ↔ ‖a‖ ≤ ε := by
  have ha_sa : IsSelfAdjoint a := ha.isSelfAdjoint
  rw [cutDown_def, ← norm_le_zero_iff, norm_cfcₙ_le_iff (cutFun ε) a 0
    (continuous_cutFun ε).continuousOn (cutFun_zero_of_nonneg hε) ha_sa]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨t, ht, ht_norm⟩ :=
      (NonUnitalIsometricContinuousFunctionalCalculus.isGreatest_norm_quasispectrum
        (𝕜 := ℝ) a ha_sa).1
    have ht_eq : t = ‖a‖ := by
      simpa only [Real.norm_of_nonneg (quasispectrum_nonneg_of_nonneg a ha t ht)] using ht_norm
    have hcut : ‖cutFun ε t‖ ≤ 0 := h t ht
    rw [Real.norm_of_nonneg (cutFun_nonneg ε t), cutFun_apply] at hcut
    linarith [le_max_left (t - ε) 0]
  · have h1 := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht ha_sa
    rw [Real.norm_of_nonneg (quasispectrum_nonneg_of_nonneg a ha t ht)] at h1
    rw [cutFun_apply, max_eq_right (sub_nonpos.mpr (h1.trans h)), norm_zero]

/-- Cut-down criterion for Cuntz subequivalence on $A_+$. -/
theorem cuntzSubequiv_of_forall_cutDown {a b : A} (ha : 0 ≤ a)
    (h : ∀ ε > 0, CuntzSubequiv (cutDown ε a) b) : CuntzSubequiv a b := by
  intro η hη; obtain ⟨d, hd⟩ := h (η / 2) (half_pos hη) (η / 2) (half_pos hη)
  have h1 := norm_cutDown_sub_self_le ha (half_pos hη).le; have hsplit : star d * b * d - a =
      (star d * b * d - cutDown (η / 2) a) + (cutDown (η / 2) a - a) := by abel
  exact ⟨d, hsplit ▸ (norm_add_le _ _).trans_lt
    ((add_lt_add_of_lt_of_le hd h1).trans_eq (add_halves η))⟩

/-- Rørdam's exact cut-down factorization $(a - \varepsilon)_+ = c^* (a - \delta)_+ c$. -/
theorem exists_cutDown_eq_star_mul_cutDown (a : A) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ c : A, 0 ≤ c ∧ cutDown ε a = star c * cutDown δ a * c := by
  have hε : 0 < ε := lt_trans hδ hδε
  let h : ℝ → ℝ := fun t ↦ Real.sqrt (cutFun ε t / max (t - δ) (ε - δ))
  have hden (t : ℝ) : 0 < max (t - δ) (ε - δ) := lt_of_lt_of_le (sub_pos.mpr hδε) (le_max_right _ _)
  have hh_c : Continuous h := Real.continuous_sqrt.comp <|
    Continuous.div (continuous_cutFun ε) ((continuous_id.sub continuous_const).max continuous_const)
      fun t ↦ ne_of_gt (hden t)
  have hh0 : h 0 = 0 := by
    dsimp only [h]; rw [cutFun_zero_of_nonneg hε.le, zero_div, Real.sqrt_zero]
  have hc : 0 ≤ cfcₙ h a := cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine ⟨cfcₙ h a, hc, ?_⟩; rw [hc.isSelfAdjoint.star_eq, cutDown_def, cutDown_def,
    cfcₙ_conj_self hh_c hh0 (continuous_cutFun δ) (cutFun_zero_of_nonneg hδ.le)]
  refine cfcₙ_congr fun t _ ↦ ?_
  rw [show h t * cutFun δ t * h t = (h t * h t) * cutFun δ t by ring,
    Real.mul_self_sqrt (div_nonneg (cutFun_nonneg ε t) (hden t).le)]
  by_cases htε : t ≤ ε
  · rw [cutFun_apply, max_eq_right (sub_nonpos.mpr htε), zero_div, zero_mul]
  · push Not at htε; rw [max_eq_left (show ε - δ ≤ t - δ by linarith),
      cutFun_apply δ t, max_eq_left (by linarith), div_mul_cancel₀ _ (ne_of_gt (by linarith))]

/-- Rørdam's exact plateau factorization of $(a - \varepsilon)_+$ for $0 < \delta < \varepsilon$. -/
theorem exists_cutDown_eq_star_mul_plateau (a : A) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ c₀ : A, 0 ≤ c₀ ∧ cutDown ε a = star c₀ * cfcₙ (plateauFun δ) a * c₀ := by
  have hε : 0 < ε := lt_trans hδ hδε; let h₀ : ℝ → ℝ := fun t ↦ Real.sqrt (cutFun ε t)
  have hh₀_c : Continuous h₀ := Real.continuous_sqrt.comp (continuous_cutFun ε)
  have hh₀0 : h₀ 0 = 0 := by dsimp only [h₀]; rw [cutFun_zero_of_nonneg hε.le, Real.sqrt_zero]
  have hc₀ : 0 ≤ cfcₙ h₀ a := cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine ⟨cfcₙ h₀ a, hc₀, ?_⟩; rw [hc₀.isSelfAdjoint.star_eq, cutDown_def,
    cfcₙ_conj_self hh₀_c hh₀0 (continuous_plateauFun δ) (plateauFun_zero δ)]
  refine cfcₙ_congr fun t _ ↦ ?_
  rw [show h₀ t * plateauFun δ t * h₀ t = (h₀ t * h₀ t) * plateauFun δ t by ring,
    Real.mul_self_sqrt (cutFun_nonneg ε t)]
  by_cases htε : t ≤ ε
  · rw [cutFun_apply, max_eq_right (sub_nonpos.mpr htε), zero_mul]
  · push Not at htε; have hdiv : 1 ≤ t / δ := (one_le_div hδ).mpr (le_trans hδε.le htε.le)
    rw [plateauFun_apply, max_eq_left (zero_le_one.trans hdiv), min_eq_right hdiv, mul_one]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma exists_compression_eq_of_murrayVonNeumannSubequiv {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : StarProjection.MurrayVonNeumannSubequiv p q) :
    ∃ w : A, star w * q * w = p := by
  rcases h with ⟨r, hr, hrq, hpr⟩
  have hqw : q * hpr.normalizedWitness = hpr.normalizedWitness :=
    calc q * hpr.normalizedWitness = (q * r) * hpr.normalizedWitness := by
            rw [mul_assoc, hpr.left_mul_normalizedWitness hr]
      _ = hpr.normalizedWitness := by rw [hrq.mul_eq_right hr hq, hpr.left_mul_normalizedWitness hr]
  exact ⟨hpr.normalizedWitness, by rw [mul_assoc, hqw, hpr.star_normalizedWitness_mul_self hp hr]⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- Murray–von Neumann subequivalence induces $< 1$ norm compression on $*$-projections. -/
theorem murrayVonNeumannSubequiv_imp_norm_lt_one {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : StarProjection.MurrayVonNeumannSubequiv p q) :
    ∃ d : A, ‖star d * q * d - p‖ < 1 := by
  obtain ⟨w, hw⟩ := exists_compression_eq_of_murrayVonNeumannSubequiv hp hq h
  exact ⟨w, by rw [hw, sub_self, norm_zero]; exact zero_lt_one⟩

private lemma corner_quasispectrum_gap {p z : A} (hp : IsStarProjection p) (hz : 0 ≤ z)
    (hpz : p * z = z) (hzp : z * p = z) : ∀ t ∈ quasispectrum ℝ z, t = 0 ∨ 1 - ‖z - p‖ ≤ t := by
  let α : ℝ := 1 - ‖z - p‖; have hz_sa : IsSelfAdjoint z := hz.isSelfAdjoint
  have hcomm_zp : Commute z p := hzp.trans hpz.symm; have hpz_le : p - z ≤ ‖z - p‖ • p := by
    simpa [hp.isSelfAdjoint.star_eq, mul_sub, sub_mul, hp.isIdempotentElem.eq, hpz, hzp,
      norm_sub_rev] using
      CStarAlgebra.star_left_conjugate_le_norm_smul p (p - z) (hp.isSelfAdjoint.sub hz_sa)
  have hαp_le_z : α • p ≤ z := by
    dsimp [α]; rw [sub_smul, one_smul, sub_le_iff_le_add]
    exact (sub_le_iff_le_add.mp hpz_le).trans_eq (add_comm _ _)
  have hαz_le : α • z ≤ z * z := by
    have hcomm_sqrt : Commute (CFC.sqrt z) p := hcomm_zp.cfcₙ_nnreal NNReal.sqrt
    have hconj := (CFC.sqrt_nonneg z).isSelfAdjoint.conjugate_nonneg (sub_nonneg.mpr hαp_le_z)
    have hsz := CFC.sqrt_mul_sqrt_self z hz; have h1 : CFC.sqrt z * z * CFC.sqrt z = z * z := by
      nth_rw 2 [← hsz]
      calc CFC.sqrt z * (CFC.sqrt z * CFC.sqrt z) * CFC.sqrt z
          = (CFC.sqrt z * CFC.sqrt z) * (CFC.sqrt z * CFC.sqrt z) := by noncomm_ring
        _ = z * z := by rw [hsz]
    have h2 : CFC.sqrt z * (α • p) * CFC.sqrt z = α • z := by
      rw [mul_smul_comm, smul_mul_assoc, hcomm_sqrt.eq, mul_assoc p, hsz, hpz]
    rw [mul_sub, sub_mul, h1, h2] at hconj; exact sub_nonneg.mp hconj
  have hspec : ∀ t ∈ quasispectrum ℝ z, α * t ≤ t * t := by
    have h1 : cfcₙ (fun t : ℝ ↦ α * t) z ≤ cfcₙ (fun t : ℝ ↦ t * t) z := by
      rw [cfcₙ_const_mul_id α z hz_sa, cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) z,
        cfcₙ_id' ℝ z hz_sa]; exact hαz_le
    exact (cfcₙ_le_iff (fun t : ℝ ↦ α * t) (fun t : ℝ ↦ t * t) z
      (continuous_const.mul continuous_id).continuousOn
      (continuous_id.mul continuous_id).continuousOn (by simp) (by simp) hz_sa).mp h1
  intro t ht; rcases (quasispectrum_nonneg_of_nonneg z hz t ht).eq_or_lt with rfl | ht_pos
  · exact Or.inl rfl
  · exact Or.inr (le_of_mul_le_mul_right (hspec t ht) ht_pos)

/-- Spectral gap recovery: $\|d^* q d - p\| < 1$ implies $p \precsim_A q$ on $\mathcal{P}(A)$. -/
theorem murrayVonNeumannSubequiv_of_norm_lt_one {p q d : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hd : ‖star d * q * d - p‖ < 1) :
    StarProjection.MurrayVonNeumannSubequiv p q := by
  by_cases hp0 : p = 0
  · subst hp0; exact (StarProjection.projLe_zero_left q).murrayVonNeumannSubequiv (.zero A)
  · let x : A := q * d * p; let z : A := star x * x
    have hz_nn : 0 ≤ z := star_mul_self_nonneg x; have hz_sa := hz_nn.isSelfAdjoint
    have hz_eq : z = p * (star d * q * d) * p := by
      simp only [z, x, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
      calc p * (star d * q) * (q * d * p) = p * (star d * (q * q) * d) * p := by noncomm_ring
        _ = p * (star d * q * d) * p := by rw [hq.isIdempotentElem.eq]
    have hpz : p * z = z := by
      rw [hz_eq, ← mul_assoc p (p * _), ← mul_assoc p p, hp.isIdempotentElem.eq]
    have hzp : z * p = z := by rw [hz_eq, mul_assoc _ p p, hp.isIdempotentElem.eq]
    have hcomm_zp : Commute z p := hzp.trans hpz.symm; have hp_le1 : ‖p‖ ≤ 1 := hp.norm_le
    have hzp_norm : ‖z - p‖ < 1 := by
      have hdiff : z - p = p * (star d * q * d - p) * p := by
        rw [hz_eq, mul_sub, sub_mul, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
      calc ‖z - p‖ ≤ ‖p‖ * ‖star d * q * d - p‖ * ‖p‖ := hdiff ▸ norm_mul₃_le
        _ ≤ 1 * ‖star d * q * d - p‖ * 1 := by gcongr
        _ < 1 := by linarith
    let α : ℝ := 1 - ‖z - p‖; have hα_pos : 0 < α := sub_pos.mpr hzp_norm
    have hgap := corner_quasispectrum_gap hp hz_nn hpz hzp
    let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0) / max t α
    have hψ_c : Continuous ψ :=
      Continuous.div (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
        (continuous_id.max continuous_const)
        fun t ↦ ne_of_gt (lt_of_lt_of_le hα_pos (le_max_right t α))
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    let u : A := cfcₙ ψ z; have hu_sa : IsSelfAdjoint u := (cfcₙ_nonneg fun t _ ↦
      div_nonneg (Real.sqrt_nonneg _) (le_trans hα_pos.le (le_max_right t α))).isSelfAdjoint
    have hcomm_up : Commute u p := hcomm_zp.cfcₙ_real ψ; let eFun : ℝ → ℝ := fun t ↦ t * (ψ t * ψ t)
    have heFun_c : Continuous eFun := continuous_id.mul (hψ_c.mul hψ_c)
    have heFun0 : eFun 0 = 0 := by simp [eFun]
    let e : A := z * (u * u); have he_cfc : e = cfcₙ eFun z := by
      calc z * (u * u) = cfcₙ (fun t : ℝ ↦ t) z * cfcₙ (fun t ↦ ψ t * ψ t) z := by
              rw [cfcₙ_mul ψ ψ z hψ_c.continuousOn hψ0 hψ_c.continuousOn hψ0, cfcₙ_id' ℝ z hz_sa]
        _ = cfcₙ eFun z := (cfcₙ_mul (fun t : ℝ ↦ t) (fun t ↦ ψ t * ψ t) z continuousOn_id rfl
              ((hψ_c.mul hψ_c).continuousOn) (by simp [hψ0])).symm
    have heFun_val (t : ℝ) (ht : t ∈ quasispectrum ℝ z) : t = 0 ∨ eFun t = 1 := by
      rcases hgap t ht with rfl | htα
      · exact Or.inl rfl
      · right; change α ≤ t at htα; have ht0 : 0 ≤ t := le_trans hα_pos.le htα
        have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hα_pos htα)
        simp only [eFun, ψ, max_eq_left ht0, max_eq_left htα]
        calc t * ((Real.sqrt t / t) * (Real.sqrt t / t))
            = (t * (Real.sqrt t * Real.sqrt t)) / (t * t) := by ring
          _ = 1 := by rw [Real.mul_self_sqrt ht0]; exact div_self (mul_ne_zero ht_ne ht_ne)
    have he_proj : IsStarProjection e := by
      rw [isStarProjection_iff, he_cfc]; refine ⟨?_, IsSelfAdjoint.cfcₙ⟩; rw [IsIdempotentElem,
        ← cfcₙ_mul eFun eFun z heFun_c.continuousOn heFun0 heFun_c.continuousOn heFun0]
      exact cfcₙ_congr fun t ht ↦ by
        rcases heFun_val t ht with rfl | h1 <;> [simp [heFun0]; rw [h1, one_mul]]
    have hez : e * z = z := by
      rw [he_cfc]; conv => enter [1, 2]; rw [(cfcₙ_id' ℝ z hz_sa).symm]
      conv_rhs => rw [(cfcₙ_id' ℝ z hz_sa).symm]
      rw [← cfcₙ_mul eFun (fun t : ℝ ↦ t) z heFun_c.continuousOn heFun0 continuousOn_id rfl]
      exact cfcₙ_congr fun t ht ↦ by
        rcases heFun_val t ht with rfl | h1 <;> [simp; rw [h1, one_mul]]
    have hep : StarProjection.ProjLe e p :=
      (StarProjection.projLe_iff_mul_eq_right he_proj hp).mpr (by dsimp [e]; rw [← mul_assoc, hpz])
    have hsub_proj : IsStarProjection (p - e) := hep.isStarProjection_sub he_proj hp
    have hpe_eq : p = e := by
      by_contra hne; have hsub_self : (p - e) * (p - z) * (p - e) = p - e := by
        have h1 : (p - e) * (p - z) = p - e := by
          rw [mul_sub, sub_mul (p : A) e z, hpz, hez, sub_self, sub_zero, sub_mul,
            hp.isIdempotentElem.eq, hep.mul_eq]
        rw [h1, hsub_proj.isIdempotentElem.eq]
      have hnorm_pos : 0 < ‖p - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hnorm_le1 : ‖p - e‖ ≤ 1 := hsub_proj.norm_le
      have hineq : ‖p - e‖ ≤ ‖p - e‖ * ‖z - p‖ * ‖p - e‖ := by
        simpa only [norm_sub_rev p z] using (congrArg norm hsub_self.symm).trans_le norm_mul₃_le
      linarith [show 1 ≤ ‖z - p‖ * ‖p - e‖ by nlinarith,
        mul_le_mul_of_nonneg_left hnorm_le1 (norm_nonneg (z - p))]
    have hpu : p * u = u := by
      rw [hpe_eq, he_cfc, ← cfcₙ_mul eFun ψ z heFun_c.continuousOn heFun0 hψ_c.continuousOn hψ0]
      exact cfcₙ_congr fun t ht ↦ by
        rcases heFun_val t ht with rfl | h1 <;> [simp [hψ0]; rw [h1, one_mul]]
    let v : A := x * u; have hvv1 : star v * v = p := by
      have hcomm_zu : Commute z u := by
        nth_rw 1 [(cfcₙ_id' ℝ z hz_sa).symm]; exact cfcₙ_commute_cfcₙ (fun t : ℝ ↦ t) ψ z
      calc star v * v = u * (star x * x) * u := by
              simp only [v, star_mul, hu_sa.star_eq]; noncomm_ring
        _ = z * (u * u) := by change (u * z) * u = _; rw [← hcomm_zu.eq, mul_assoc]
        _ = p := hpe_eq.symm
    let r : A := v * star v
    have hqv : q * v = v := by simp only [v, x, ← mul_assoc, hq.isIdempotentElem.eq]
    have hr_proj : IsStarProjection r :=
      ⟨calc r * r = v * (star v * v) * star v := by simp only [r]; noncomm_ring
        _ = x * (u * p) * star v := by rw [hvv1]; simp only [v, mul_assoc]
        _ = v * star v := by rw [hcomm_up.eq, hpu], .mul_star_self v⟩
    exact ⟨r, hr_proj, (StarProjection.projLe_iff_mul_eq_right hr_proj hq).mpr
      (by simp only [r, ← mul_assoc, hqv]), ⟨v, hvv1, rfl⟩⟩

/-- On $\mathcal{P}(A)$, $p \precsim_{\mathrm{Cu}} q \iff \exists d, \|d^* q d - p\| < 1$. -/
theorem cuntzSubequiv_iff_exists_norm_lt_one {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : CuntzSubequiv p q ↔ ∃ d : A, ‖star d * q * d - p‖ < 1 := by
  refine ⟨fun h ↦ h 1 zero_lt_one, fun ⟨d, hd⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_compression_eq_of_murrayVonNeumannSubequiv hp hq
    (murrayVonNeumannSubequiv_of_norm_lt_one hp hq hd)
  exact fun ε hε ↦ ⟨w, by rw [hw, sub_self, norm_zero]; exact hε⟩

/-- Exact agreement $p \precsim_{\mathrm{Cu}} q \iff p \precsim_A q$ on $*$-projections. -/
theorem cuntzSubequiv_iff_murrayVonNeumannSubequiv {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : CuntzSubequiv p q ↔ StarProjection.MurrayVonNeumannSubequiv p q :=
  (cuntzSubequiv_iff_exists_norm_lt_one hp hq).trans
    ⟨fun ⟨_, hd⟩ ↦ murrayVonNeumannSubequiv_of_norm_lt_one hp hq hd,
     murrayVonNeumannSubequiv_imp_norm_lt_one hp hq⟩

/-- Three-way TFAE characterization of projection comparison in any non-unital $C^*$-algebra. -/
theorem cuntzSubequiv_projection_tfae {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    List.TFAE [CuntzSubequiv p q, ∃ d : A, ‖star d * q * d - p‖ < 1,
      StarProjection.MurrayVonNeumannSubequiv p q] := by
  tfae_have 1 ↔ 2 := cuntzSubequiv_iff_exists_norm_lt_one hp hq
  tfae_have 1 ↔ 3 := cuntzSubequiv_iff_murrayVonNeumannSubequiv hp hq; tfae_finish

/-- On $\mathcal{P}(A)$, $p \sim_{\mathrm{Cu}} q \iff p \precsim_A q \land q \precsim_A p$. -/
theorem cuntzEquiv_iff_murrayVonNeumannSubequiv_and {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : CuntzEquiv p q ↔ StarProjection.MurrayVonNeumannSubequiv p q ∧
      StarProjection.MurrayVonNeumannSubequiv q p := by
  rw [cuntzEquiv_iff, cuntzSubequiv_iff_murrayVonNeumannSubequiv hp hq,
    cuntzSubequiv_iff_murrayVonNeumannSubequiv hq hp]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Plateau functional calculus on $p \in \mathcal{P}(A)$ for $0 < \varepsilon \le 1$. -/
theorem cfcₙ_plateauFun_of_isStarProjection {p : A} (hp : IsStarProjection p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : cfcₙ (plateauFun ε) p = p := by
  conv_rhs => rw [← cfcₙ_id' ℝ p hp.isSelfAdjoint]
  refine cfcₙ_congr fun t ht ↦ ?_
  rcases hp.isIdempotentElem.quasispectrum_subset ℝ ht with ht0 | ht1
  · rw [Set.mem_singleton_iff.mp ht0, plateauFun_zero]
  · rw [Set.mem_singleton_iff.mp ht1, plateauFun_apply]
    have hdiv : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
    rw [max_eq_left (zero_le_one.trans hdiv), min_eq_right hdiv]

end CutDownAndProjections

end CStarAlgebra
