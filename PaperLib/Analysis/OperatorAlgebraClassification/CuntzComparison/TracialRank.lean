module

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.Basic
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Tracial Dimension Functional $d_\tau(a)$, Monotonicity, and Orthogonal Additivity

Develops the tracial dimension functional (Cuntz rank)
$d_\tau(a) = \sup_{\varepsilon > 0} \mathrm{Re}\,\tau(g_\varepsilon(a)) \in [0, \infty]$
on a non-unital $C^*$-algebra $A$, establishing its rational saturation characterization,
projection exactness, tracial invariance, Cuntz monotonicity, and orthogonal additivity.

## Main declarations

- `PositiveLinearMap.cuntzRank`, `PositiveLinearMap.cuntzRank_def`,
  `PositiveLinearMap.cuntzRank_zero`, `PositiveLinearMap.cuntzRank_eq_iSup_ratSatFun`,
  `PositiveLinearMap.cuntzRank_of_isStarProjection`: Cuntz rank, rational saturation equivalence,
  and exact evaluation on projections.
- `PositiveLinearMap.map_cfcₙ_star_mul_self_eq`, `CStarAlgebra.cfcₙ_ratSatFun_mono`,
  `PositiveLinearMap.cuntzRank_mono_cuntz`, `PositiveLinearMap.cuntzRank_eq_of_cuntzEquiv`,
  `PositiveLinearMap.cuntzRank_rpow`, `PositiveLinearMap.cuntzRank_star_mul_self_comm`,
  `CStarAlgebra.cfcₙ_add_of_mul_eq_zero`, `PositiveLinearMap.cuntzRank_add_of_mul_eq_zero`,
  `PositiveLinearMap.exists_cuntzRank_one_and_zero_complex`: tracial invariance, operator
  monotonicity, Cuntz invariance, orthogonal additivity, and a `[Nontrivial]` witness on
  $\mathbb{C}$.

## References

* Jamie Bell, *Nonamenable groups whose reduced group C*-algebras are not pure*,
  arXiv:2609.10653 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder ContinuousMapZero ENNReal NNReal Topology

namespace PositiveLinearMap

section CuntzRankBasic
open CStarAlgebra
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- Tracial dimension functional (Cuntz rank) $d_\tau(a) \in [0, \infty]$. -/
def cuntzRank (τ : A →ₚ[ℂ] ℂ) (a : A) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (τ (cfcₙ (plateauFun ε) a)).re

/-- Definitional unfolding of `PositiveLinearMap.cuntzRank`. -/
lemma cuntzRank_def (τ : A →ₚ[ℂ] ℂ) (a : A) :
    τ.cuntzRank a = ⨆ ε ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (τ (cfcₙ (plateauFun ε) a)).re := rfl

/-- Evaluation of `cuntzRank` at $0$: $d_\tau(0) = 0$. -/
@[simp] theorem cuntzRank_zero (τ : A →ₚ[ℂ] ℂ) : τ.cuntzRank 0 = 0 := by simp [cuntzRank_def]

end CuntzRankBasic

section CuntzRankCalculus
open CStarAlgebra
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
private lemma re_map_mono (τ : A →ₚ[ℂ] ℂ) {x y : A} (hxy : x ≤ y) : (τ x).re ≤ (τ y).re :=
  (Complex.le_def.mp (τ.mono hxy)).1

private lemma plateau_eval_anti (τ : A →ₚ[ℂ] ℂ) (a : A) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    (τ (cfcₙ (plateauFun ε₂) a)).re ≤ (τ (cfcₙ (plateauFun ε₁) a)).re :=
  re_map_mono τ <| cfcₙ_mono (fun t _ ↦ plateauFun_anti hε₁ h₁₂ t)
    (continuous_plateauFun ε₂).continuousOn (continuous_plateauFun ε₁).continuousOn
    (plateauFun_zero ε₂) (plateauFun_zero ε₁)

private lemma mul_plateauFun_le_ratSatFun {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (m : ℝ) / (m + 1) * plateauFun ε t ≤ ratSatFun (ε / m) t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  by_cases ht0 : t ≤ 0
  · simp only [plateauFun_apply, ratSatFun_apply, max_eq_right ht0,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg ht0 hε.le), min_eq_left zero_le_one,
      mul_zero, zero_div, le_rfl]
  · push Not at ht0
    simp only [plateauFun_apply, ratSatFun_apply, max_eq_left ht0.le,
      max_eq_left (div_pos ht0 hε).le]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h2 : t / (t + ε / m) = (m * t) / (m * t + ε) := by field_simp
    by_cases htε : t < ε
    · rw [min_eq_left ((div_lt_one hε).mpr htε).le, div_mul_div_comm, h2,
        div_le_div_iff₀ (mul_pos hm1_pos hε) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_pos hm_pos ht0).le
    · push Not at htε; rw [min_eq_right ((one_le_div hε).mpr htε), mul_one, h2,
        div_le_div_iff₀ hm1_pos (by positivity)]; nlinarith

private lemma ratSatFun_le_plateauFun {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ratSatFun ε t ≤ plateauFun ε t := by
  by_cases ht0 : t ≤ 0
  · simp only [plateauFun_apply, ratSatFun_apply, max_eq_right ht0,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg ht0 hε.le), min_eq_left zero_le_one,
      zero_div, le_rfl]
  · push Not at ht0
    simp only [plateauFun_apply, ratSatFun_apply, max_eq_left ht0.le,
      max_eq_left (div_pos ht0 hε).le, le_min_iff]
    exact ⟨(div_le_div_iff₀ (by positivity) hε).mpr (by nlinarith),
      (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Plateau-vs-rational saturation equivalence for `cuntzRank`. -/
theorem cuntzRank_eq_iSup_ratSatFun (τ : A →ₚ[ℂ] ℂ) (a : A) :
    τ.cuntzRank a = ⨆ ε ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (τ (cfcₙ (ratSatFun ε) a)).re := by
  let S_rat : ℝ≥0∞ := ⨆ ε ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (τ (cfcₙ (ratSatFun ε) a)).re
  refine le_antisymm (iSup₂_le fun ε (hε : 0 < ε) ↦ ?_) (iSup₂_le fun ε (hε : 0 < ε) ↦ ?_)
  · have hterm (m : ℕ) : ENNReal.ofReal
        (((m : ℝ) + 1) / ((m : ℝ) + 2) * (τ (cfcₙ (plateauFun ε) a)).re) ≤ S_rat := by
      let k : ℕ := m + 1; have hεk : 0 < ε / k := div_pos hε (by positivity)
      have hcfc_le : ((k : ℝ) / (k + 1)) • cfcₙ (plateauFun ε) a ≤ cfcₙ (ratSatFun (ε / k)) a := by
        rw [← cfcₙ_const_mul ((k : ℝ) / (k + 1)) (plateauFun ε) a
          (continuous_plateauFun ε).continuousOn (plateauFun_zero ε)]
        exact cfcₙ_mono (fun t _ ↦ mul_plateauFun_le_ratSatFun hε (Nat.succ_le_succ m.zero_le) t)
          (continuous_const.mul (continuous_plateauFun ε)).continuousOn
          (continuous_ratSatFun hεk).continuousOn (by simp) (ratSatFun_zero _)
      have hlin : (τ (((k : ℝ) / (k + 1)) • cfcₙ (plateauFun ε) a)).re =
          ((m : ℝ) + 1) / ((m : ℝ) + 2) * (τ (cfcₙ (plateauFun ε) a)).re := by
        rw [← Complex.coe_smul, LinearMapClass.map_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1; dsimp [k]; push_cast; ring
      exact (ENNReal.ofReal_le_ofReal (hlin ▸ re_map_mono τ hcfc_le)).trans
        (le_iSup₂_of_le (ε / k) hεk le_rfl)
    have htend : Tendsto
        (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2) * (τ (cfcₙ (plateauFun ε) a)).re)
        atTop (𝓝 (τ (cfcₙ (plateauFun ε) a)).re) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
        rw [sub_zero] at h1; refine h1.congr fun m ↦ ?_
        have hne : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      simpa only [one_mul] using h2.mul_const (τ (cfcₙ (plateauFun ε) a)).re
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend)
      (Eventually.of_forall hterm)
  · exact (ENNReal.ofReal_le_ofReal (re_map_mono τ <| cfcₙ_mono
      (fun t _ ↦ ratSatFun_le_plateauFun hε t) (continuous_ratSatFun hε).continuousOn
      (continuous_plateauFun ε).continuousOn (ratSatFun_zero ε) (plateauFun_zero ε))).trans
      (le_iSup₂_of_le ε hε le_rfl)

/-- Exactness of `cuntzRank` on $*$-projections $p \in \mathcal{P}(A)$. -/
theorem cuntzRank_of_isStarProjection (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p) :
    τ.cuntzRank p = ENNReal.ofReal (τ p).re := by
  refine le_antisymm (iSup₂_le fun ε (hε : 0 < ε) ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · rcases le_or_gt ε 1 with hε1 | hε1
    · rw [cfcₙ_plateauFun_of_isStarProjection hp hε hε1]
    · exact (plateau_eval_anti τ p one_pos hε1.le).trans_eq
        (by rw [cfcₙ_plateauFun_of_isStarProjection hp one_pos le_rfl])
  · have hle : ENNReal.ofReal (τ (cfcₙ (plateauFun 1) p)).re ≤ τ.cuntzRank p :=
      le_iSup₂_of_le (1 : ℝ) one_pos (le_rfl : ENNReal.ofReal _ ≤ _)
    rwa [cfcₙ_plateauFun_of_isStarProjection hp one_pos le_rfl] at hle

/-- Tracial invariance of `cfcₙ` on $w^* w$ vs $w w^*$. -/
theorem map_cfcₙ_star_mul_self_eq (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ x y : A, τ (x * y) = τ (y * x)) (w : A) (f : ℝ → ℝ) :
    τ (cfcₙ f (star w * w)) = τ (cfcₙ f (w * star w)) := by
  by_cases hf0 : f 0 = 0
  · have ha : IsSelfAdjoint (star w * w) := .star_mul_self w
    have hb : IsSelfAdjoint (w * star w) := .mul_star_self w
    have hsp : quasispectrum ℝ (w * star w) = quasispectrum ℝ (star w * w) :=
      quasispectrum.mul_comm w (star w)
    by_cases hcont : ContinuousOn f (quasispectrum ℝ (star w * w))
    · let s : Set ℝ := quasispectrum ℝ (star w * w)
      have _ : CompactSpace s := isCompact_iff_compactSpace.mp
        (NonUnitalContinuousFunctionalCalculus.isCompact_quasispectrum _)
      have _ : Fact (0 ∈ s) := ⟨quasispectrum.zero_mem ℝ _⟩
      let φa : C(s, ℝ)₀ →⋆ₙₐ[ℝ] A := cfcₙHomSuperset ha subset_rfl
      let φb : C(s, ℝ)₀ →⋆ₙₐ[ℝ] A := cfcₙHomSuperset hb hsp.le
      have hid : φa (.id s) = star w * w ∧ φb (.id s) = w * star w :=
        ⟨cfcₙHomSuperset_id ha subset_rfl, cfcₙHomSuperset_id hb hsp.le⟩
      have hca := cfcₙHomSuperset_continuous (R := ℝ) ha subset_rfl
      have hcb := cfcₙHomSuperset_continuous (R := ℝ) hb hsp.le
      have hstar_id : star (.id s : C(s, ℝ)₀) = .id s := by ext; simp
      have hinter (F : C(s, ℝ)₀) : w * φa F = φb F * w := by
        induction F using ContinuousMapZero.induction_on_of_compact with
        | zero => simp
        | id => rw [hid.1, hid.2, mul_assoc]
        | star_id => rw [hstar_id, hid.1, hid.2, mul_assoc]
        | add _ _ h₁ h₂ => rw [map_add, map_add, mul_add, add_mul, h₁, h₂]
        | mul _ _ h₁ h₂ => rw [map_mul, map_mul, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
        | smul _ _ h₁ => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, h₁]
        | frequently F hF =>
          exact hF.mem_of_closed (isClosed_eq (continuous_const.mul hca) (hcb.mul continuous_const))
      let P (F : C(s, ℝ)₀) : Prop := τ (φa F) = τ (φb F) ∧ ∀ G, τ (φa (F * G)) = τ (φb (F * G))
      have h_id : P (.id s) := ⟨by rw [hid.1, hid.2, hτ], fun G ↦ by
        rw [map_mul φa, map_mul φb, hid.1, hid.2, mul_assoc, hinter G,
          hτ (star w) (φb G * w), mul_assoc, hτ (φb G) (w * star w)]⟩
      have hsm (r : ℝ) {X Y : A} (hXY : τ X = τ Y) : τ (r • X) = τ (r • Y) := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, LinearMapClass.map_smul,
          LinearMapClass.map_smul, hXY]
      have hP (F : C(s, ℝ)₀) : P F := by
        induction F using ContinuousMapZero.induction_on_of_compact with
        | zero => exact ⟨by simp, fun _ ↦ by simp⟩
        | id => exact h_id
        | star_id => exact hstar_id ▸ h_id
        | add _ _ h₁ h₂ => exact ⟨by rw [map_add, map_add, map_add, map_add, h₁.1, h₂.1],
            fun G ↦ by rw [add_mul, map_add φa, map_add φb, map_add, map_add, h₁.2 G, h₂.2 G]⟩
        | mul _ F₂ h₁ _ => exact ⟨h₁.2 F₂, fun G ↦ by rw [mul_assoc]; exact h₁.2 _⟩
        | smul r _ h₁ => exact ⟨by rw [map_smul φa, map_smul φb]; exact hsm r h₁.1,
            fun G ↦ by rw [smul_mul_assoc, map_smul φa, map_smul φb]; exact hsm r (h₁.2 G)⟩
        | frequently F hF =>
          have hcτ : Continuous τ := map_continuous τ
          have hset : {F | P F} = {F | τ (φa F) = τ (φb F)} ∩
              ⋂ G, {F | τ (φa (F * G)) = τ (φb (F * G))} := by ext; simp [P]
          refine hF.mem_of_closed (hset ▸ (isClosed_eq (hcτ.comp hca) (hcτ.comp hcb)).inter ?_)
          exact isClosed_iInter fun _ ↦
            isClosed_eq (hcτ.comp (hca.comp (continuous_id.mul continuous_const)))
              (hcτ.comp (hcb.comp (continuous_id.mul continuous_const)))
      let Ff : C(s, ℝ)₀ := ⟨⟨s.domRestrict f, hcont.domRestrict⟩, hf0⟩
      have hcb_f : ContinuousOn f (quasispectrum ℝ (w * star w)) := hsp ▸ hcont
      rw [cfcₙ_apply f _ hcont hf0 ha, cfcₙ_apply f _ hcb_f hf0 hb,
        show cfcₙHom ha _ = φa Ff from congrArg (cfcₙHom ha) (by ext; rfl),
        show cfcₙHom hb _ = φb Ff from congrArg (cfcₙHom hb) (by ext; rfl)]
      exact (hP Ff).1
    · rw [cfcₙ_apply_of_not_continuousOn _ hcont, cfcₙ_apply_of_not_continuousOn _ (hsp ▸ hcont)]
  · rw [cfcₙ_apply_of_not_map_zero _ hf0, cfcₙ_apply_of_not_map_zero _ hf0]

private lemma unitization_ratSatFun_inv_rep (w : A) (hw : 0 ≤ w) {η : ℝ} (hη : 0 < η) :
    ∃ u : (A⁺¹)ˣ, (u : A⁺¹) = (w : A⁺¹) + algebraMap ℝ A⁺¹ η ∧
      0 ≤ (u : A⁺¹) ∧ ((cfcₙ (ratSatFun η) w : A) : A⁺¹) = 1 - η • (↑u⁻¹ : A⁺¹) := by
  rw [Unitization.real_cfcₙ_eq_cfc_inr w (ratSatFun η) (ratSatFun_zero η)]
  have hη_nn : (0 : A⁺¹) ≤ algebraMap ℝ A⁺¹ η := by
    rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg hη.le zero_le_one
  have hsp : IsStrictlyPositive ((w : A⁺¹) + algebraMap ℝ A⁺¹ η) :=
    IsStrictlyPositive.nonneg_add (Unitization.inr_nonneg ℂ w hw)
      ⟨hη_nn, (isUnit_iff_ne_zero.mpr hη.ne').map (algebraMap ℝ A⁺¹)⟩
  let u : (A⁺¹)ˣ := hsp.isUnit.unit; refine ⟨u, rfl, hsp.nonneg, Units.mul_left_inj u |>.mp ?_⟩
  change cfc (ratSatFun η) (w : A⁺¹) * ((w : A⁺¹) + algebraMap ℝ A⁺¹ η) =
    (1 - η • (↑u⁻¹ : A⁺¹)) * (u : A⁺¹)
  have hrhs : (1 - η • (↑u⁻¹ : A⁺¹)) * (u : A⁺¹) = (w : A⁺¹) := by
    rw [sub_mul, one_mul, smul_mul_assoc, Units.inv_mul]
    change (w : A⁺¹) + algebraMap ℝ A⁺¹ η - η • (1 : A⁺¹) = (w : A⁺¹)
    rw [Algebra.algebraMap_eq_smul_one, add_sub_cancel_right]
  have hw_sa : IsSelfAdjoint (w : A⁺¹) := hw.isSelfAdjoint.inr ℂ
  have h1 : (w : A⁺¹) + algebraMap ℝ A⁺¹ η = cfc (fun t : ℝ ↦ t + η) (w : A⁺¹) := by
    rw [cfc_add (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ η) (a := (w : A⁺¹))
      (hf := continuousOn_id) (hg := continuousOn_const),
      cfc_id' ℝ (w : A⁺¹) hw_sa, cfc_const η (w : A⁺¹) hw_sa]
  rw [hrhs, h1, ← cfc_mul (ratSatFun η) (fun t : ℝ ↦ t + η) (w : A⁺¹)
    (continuous_ratSatFun hη).continuousOn (continuous_id.add continuous_const).continuousOn]
  conv_rhs => rw [← cfc_id' ℝ (w : A⁺¹) hw_sa]
  exact cfc_congr fun t ht ↦ by
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg ℂ w hw) ht
    simp only [ratSatFun_apply, max_eq_left ht0]
    exact div_mul_cancel₀ t (ne_of_gt (add_pos_of_nonneg_of_pos ht0 hη))

/-- Operator monotonicity of `cfcₙ (ratSatFun ε)` on $A_+$ for $\varepsilon > 0$. -/
theorem _root_.CStarAlgebra.cfcₙ_ratSatFun_mono {y z : A} (hy : 0 ≤ y) (hyz : y ≤ z)
    {ε : ℝ} (hε : 0 < ε) : cfcₙ (ratSatFun ε) y ≤ cfcₙ (ratSatFun ε) z := by
  rw [← Unitization.inr_le_inr_iff ℂ]
  obtain ⟨uy, huy_eq, huy_pos, hy_rep⟩ := unitization_ratSatFun_inv_rep y hy hε
  obtain ⟨uz, huz_eq, _, hz_rep⟩ := unitization_ratSatFun_inv_rep z (hy.trans hyz) hε
  rw [hy_rep, hz_rep]; have huy_le_uz : (uy : A⁺¹) ≤ (uz : A⁺¹) := by
    rw [huy_eq, huz_eq]; exact add_le_add_left (Unitization.inr_mono ℂ hyz) _
  exact sub_le_sub_left
    (smul_le_smul_of_nonneg_left (CStarAlgebra.inv_le_inv huy_pos huy_le_uz) hε.le) 1

private lemma unitization_ratSatFun_perturbation {a x : A} (ha : 0 ≤ a) (hx : 0 ≤ x) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hax : (a : A⁺¹) ≤ (x : A⁺¹) + algebraMap ℝ A⁺¹ δ) :
    ((cfcₙ (ratSatFun ε) a : A) : A⁺¹) ≤
      algebraMap ℝ A⁺¹ (δ / (ε + δ)) + ((cfcₙ (ratSatFun (ε + δ)) x : A) : A⁺¹) := by
  obtain ⟨ua, hua_eq, hua_pos, ha_rep⟩ := unitization_ratSatFun_inv_rep a ha hε
  obtain ⟨ux, hux_eq, _, hx_rep⟩ := unitization_ratSatFun_inv_rep x hx (add_pos hε hδ)
  have hua_le_ux : (ua : A⁺¹) ≤ (ux : A⁺¹) := by
    rw [hua_eq, hux_eq, map_add, add_comm ((algebraMap ℝ A⁺¹) ε), ← add_assoc]
    exact add_le_add_left hax _
  have hstep1 : 1 - ε • (↑ua⁻¹ : A⁺¹) ≤ 1 - ε • (↑ux⁻¹ : A⁺¹) := sub_le_sub_left
    (smul_le_smul_of_nonneg_left (CStarAlgebra.inv_le_inv hua_pos hua_le_ux) hε.le) 1
  have hfx_nn : (0 : A⁺¹) ≤ ((cfcₙ (ratSatFun (ε + δ)) x : A) : A⁺¹) :=
    Unitization.inr_nonneg ℂ _ (cfcₙ_nonneg fun t _ ↦ ratSatFun_nonneg (add_pos hε hδ) t)
  have hpos : ε + δ ≠ 0 := (add_pos hε hδ).ne'; have hux_id : 1 - ε • (↑ux⁻¹ : A⁺¹) =
      algebraMap ℝ A⁺¹ (δ / (ε + δ)) + (ε / (ε + δ)) • (1 - (ε + δ) • (↑ux⁻¹ : A⁺¹)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, div_mul_cancel₀ _ hpos]
    have h1 : (1 : A⁺¹) = (δ / (ε + δ)) • (1 : A⁺¹) + (ε / (ε + δ)) • (1 : A⁺¹) := by
      rw [← add_smul, show δ / (ε + δ) + ε / (ε + δ) = 1 by field_simp; ring, one_smul]
    conv_lhs => enter [1]; rw [h1]
    abel
  have hscale_le : (ε / (ε + δ)) • ((cfcₙ (ratSatFun (ε + δ)) x : A) : A⁺¹) ≤
      ((cfcₙ (ratSatFun (ε + δ)) x : A) : A⁺¹) := by
    simpa [one_smul] using smul_le_smul_of_nonneg_right
      ((div_le_one (add_pos hε hδ)).mpr (by linarith)) hfx_nn
  rw [ha_rep]; exact hstep1.trans (by rw [hux_id, ← hx_rep]; exact add_le_add_right hscale_le _)

private lemma exists_plateau_conj_approx (a : A) (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η > 0, let u := CFC.sqrt (cfcₙ (plateauFun η) a); ‖u * cfcₙ f a * u - cfcₙ f a‖ < γ := by
  obtain ⟨η, hη_pos, hη_f⟩ := Metric.continuousAt_iff.mp hf.continuousAt γ hγ
  refine ⟨η, hη_pos, ?_⟩; let uFun : ℝ → ℝ := fun t ↦ Real.sqrt (plateauFun η t)
  have huFun_c : Continuous uFun := Real.continuous_sqrt.comp (continuous_plateauFun η)
  have huFun0 : uFun 0 = 0 := by simp [uFun]
  have hu_eq : CFC.sqrt (cfcₙ (plateauFun η) a) = cfcₙ uFun a := by
    rw [CFC.sqrt_eq_iff (cfcₙ (plateauFun η) a) (cfcₙ uFun a)
      (cfcₙ_nonneg fun t _ ↦ plateauFun_nonneg η t) (cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
      ← cfcₙ_mul uFun uFun a huFun_c.continuousOn huFun0 huFun_c.continuousOn huFun0]
    exact cfcₙ_congr fun t _ ↦ Real.mul_self_sqrt (plateauFun_nonneg η t)
  dsimp only; rw [hu_eq, ← cfcₙ_mul uFun f a huFun_c.continuousOn huFun0 hf.continuousOn hf0,
    ← cfcₙ_mul (fun t ↦ uFun t * f t) uFun a (huFun_c.mul hf).continuousOn (by simp [huFun0])
      huFun_c.continuousOn huFun0,
    ← cfcₙ_sub (fun t ↦ uFun t * f t * uFun t) f a
      (((huFun_c.mul hf).mul huFun_c).continuousOn) (by simp [huFun0]) hf.continuousOn hf0]
  refine norm_cfcₙ_lt fun t ht ↦ ?_; have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
  rw [show uFun t * f t * uFun t - f t = (uFun t * uFun t - 1) * f t by ring,
    Real.mul_self_sqrt (plateauFun_nonneg η t), norm_mul]
  by_cases ht_lt : t < η
  · have hnorm1 : ‖plateauFun η t - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [plateauFun_nonneg η t], by linarith [plateauFun_le_one η t]⟩
    have hd_lt := hη_f (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact ht_lt)
    rw [Real.dist_eq, hf0, sub_zero, ← Real.norm_eq_abs] at hd_lt
    exact (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)).trans_lt (by linarith)
  · push Not at ht_lt; have hdiv : 1 ≤ t / η := (one_le_div hη_pos).mpr ht_lt
    rw [plateauFun_apply, max_eq_left (zero_le_one.trans hdiv), min_eq_right hdiv,
      sub_self, norm_zero, zero_mul]; exact hγ

private lemma cuntzRank_compression_step (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    {C : ℝ≥0} (hC_bound : ∀ y : A, ‖τ y‖ ≤ (C : ℝ) * ‖y‖) {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : CuntzSubequiv a b) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ ξ > 0, (τ (cfcₙ (ratSatFun ε) a)).re - κ ≤ (τ (cfcₙ (ratSatFun ξ) b)).re := by
  have hC1_pos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  let δ : ℝ := ε * (κ / (2 * ((C : ℝ) + 1))); have hδ : 0 < δ := by positivity
  obtain ⟨d, hd⟩ := hab δ hδ; let w : A := CFC.sqrt b * d; let x : A := star d * b * d
  have hx_eq : x = star w * w := by
    simp only [x, w, star_mul, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq]
    calc star d * b * d = star d * (CFC.sqrt b * CFC.sqrt b) * d := by
            rw [CFC.sqrt_mul_sqrt_self b hb]
      _ = star d * CFC.sqrt b * (CFC.sqrt b * d) := by noncomm_ring
  have hx_nn : 0 ≤ x := star_left_conjugate_nonneg hb d
  let M : ℝ := ‖d‖ ^ 2 + 1; have hM_pos : 0 < M := by positivity
  have hww_le : w * star w ≤ M • b := by
    have hdd_le : ((d * star d : A) : A⁺¹) ≤ algebraMap ℝ A⁺¹ (‖d‖ ^ 2) := by
      simpa [Unitization.norm_inr, ← Unitization.inr_star, ← Unitization.inr_mul] using
        CStarAlgebra.mul_star_le_algebraMap_norm_sq (d : A⁺¹)
    rw [← Unitization.inr_le_inr_iff ℂ]
    have hconj := ((CFC.sqrt_nonneg b).isSelfAdjoint.inr ℂ).conjugate_le_conjugate hdd_le
    have hlhs : ((CFC.sqrt b : A) : A⁺¹) * ((d * star d : A) : A⁺¹) * ((CFC.sqrt b : A) : A⁺¹) =
        ((w * star w : A) : A⁺¹) := by
      simp only [w, star_mul, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, ← Unitization.inr_mul]
      congr 1; noncomm_ring
    have hrhs : ((CFC.sqrt b : A) : A⁺¹) * algebraMap ℝ A⁺¹ (‖d‖ ^ 2) * ((CFC.sqrt b : A) : A⁺¹) =
        (((‖d‖ ^ 2 : ℝ) • b : A) : A⁺¹) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
        ← Unitization.inr_mul, CFC.sqrt_mul_sqrt_self b hb, Unitization.inr_smul]
    rw [hlhs, hrhs] at hconj; exact hconj.trans (Unitization.inr_mono ℂ
      (smul_le_smul_of_nonneg_right (show ‖d‖ ^ 2 ≤ M by dsimp [M]; linarith) hb))
  have hax : (a : A⁺¹) ≤ (x : A⁺¹) + algebraMap ℝ A⁺¹ δ := by
    have hle_n := ((ha.isSelfAdjoint.sub hx_nn.isSelfAdjoint).inr ℂ).le_algebraMap_norm_self
    rw [Unitization.norm_inr, norm_sub_rev] at hle_n
    have hsub : (a - x : A) ≤ algebraMap ℝ A⁺¹ δ := hle_n.trans (by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right hd.le zero_le_one)
    rw [Unitization.inr_sub, sub_le_iff_le_add] at hsub; rwa [add_comm] at hsub
  have hpert := unitization_ratSatFun_perturbation ha hx_nn hε hδ hax
  obtain ⟨η, hη_pos, hη_approx⟩ := exists_plateau_conj_approx a ha (continuous_ratSatFun hε)
    (ratSatFun_zero ε) (hγ := div_pos (half_pos hκ) hC1_pos)
  let uη : A := CFC.sqrt (cfcₙ (plateauFun η) a); have huη_sq : uη * uη = cfcₙ (plateauFun η) a :=
    CFC.sqrt_mul_sqrt_self _ (cfcₙ_nonneg fun t _ ↦ plateauFun_nonneg η t)
  have huη_sq_norm : ‖uη * uη‖ ≤ 1 := huη_sq ▸ norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (plateauFun_nonneg η t)]; exact plateauFun_le_one η t
  have hconj_pert : uη * cfcₙ (ratSatFun ε) a * uη ≤
      (δ / (ε + δ)) • (uη * uη) + uη * cfcₙ (ratSatFun (ε + δ)) x * uη := by
    rw [← Unitization.inr_le_inr_iff ℂ]
    simpa only [mul_add, add_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, ← Unitization.inr_mul, ← Unitization.inr_smul, ← Unitization.inr_add] using
      (((CFC.sqrt_nonneg _).isSelfAdjoint : IsSelfAdjoint uη).inr ℂ).conjugate_le_conjugate hpert
  let z : A := CFC.sqrt (cfcₙ (ratSatFun (ε + δ)) x)
  have hz_sq : z * z = cfcₙ (ratSatFun (ε + δ)) x :=
    CFC.sqrt_mul_sqrt_self _ (cfcₙ_nonneg fun t _ ↦ ratSatFun_nonneg (add_pos hε hδ) t)
  have htr_z : (τ (uη * cfcₙ (ratSatFun (ε + δ)) x * uη)).re ≤
      (τ (cfcₙ (ratSatFun ((ε + δ) / M)) b)).re := by
    have htr1 : τ (uη * cfcₙ (ratSatFun (ε + δ)) x * uη) = τ (z * (uη * uη) * z) := by
      rw [← hz_sq]; calc τ (uη * (z * z) * uη) = τ ((uη * z) * (z * uη)) := by congr 1; noncomm_ring
        _ = τ ((z * uη) * (uη * z)) := hτ _ _
        _ = τ (z * (uη * uη) * z) := by congr 1; noncomm_ring
    have hz_le : z * (uη * uη) * z ≤ cfcₙ (ratSatFun (ε + δ)) x := by
      have h1 := CStarAlgebra.star_left_conjugate_le_norm_smul z (uη * uη)
        (huη_sq ▸ IsSelfAdjoint.cfcₙ)
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, hz_sq] at h1
      simpa [one_smul] using h1.trans (smul_le_smul_of_nonneg_right huη_sq_norm
        (cfcₙ_nonneg (a := x) fun t _ ↦ ratSatFun_nonneg (add_pos hε hδ) t))
    have hmono_b : cfcₙ (ratSatFun (ε + δ)) (w * star w) ≤ cfcₙ (ratSatFun ((ε + δ) / M)) b := by
      refine (cfcₙ_ratSatFun_mono (mul_star_self_nonneg w) hww_le (add_pos hε hδ)).trans_eq ?_
      rw [← cfcₙ_comp_const_mul M (ratSatFun (ε + δ)) b
        (continuous_ratSatFun (add_pos hε hδ)).continuousOn (ratSatFun_zero _) hb.isSelfAdjoint]
      refine cfcₙ_congr fun t ht ↦ ?_; have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb t ht
      have hne : M ≠ 0 := hM_pos.ne'
      simp only [ratSatFun_apply, max_eq_left ht0, max_eq_left (mul_nonneg hM_pos.le ht0)]
      field_simp
    rw [htr1]; exact (re_map_mono τ hz_le).trans <|
      (congrArg Complex.re (hx_eq ▸ map_cfcₙ_star_mul_self_eq τ hτ w (ratSatFun (ε + δ)))).trans_le
        (re_map_mono τ hmono_b)
  have hterm_δ : (τ ((δ / (ε + δ)) • (uη * uη))).re ≤ κ / 2 := by
    have hnorm_smul : ‖τ ((δ / (ε + δ)) • (uη * uη))‖ ≤ (δ / (ε + δ)) * (C : ℝ) := by
      rw [← Complex.coe_smul, LinearMapClass.map_smul, norm_smul,
        Complex.norm_of_nonneg (div_pos hδ (add_pos hε hδ)).le]
      exact mul_le_mul_of_nonneg_left
        ((hC_bound (uη * uη)).trans (mul_le_of_le_one_right C.coe_nonneg huη_sq_norm))
        (div_pos hδ (add_pos hε hδ)).le
    have hdiv_le : δ / (ε + δ) ≤ δ / ε := div_le_div_of_nonneg_left hδ.le hε (by linarith)
    have hδε_eq : δ / ε = κ / (2 * ((C : ℝ) + 1)) := mul_div_cancel_left₀ _ hε.ne'
    have hne : (C : ℝ) + 1 ≠ 0 := hC1_pos.ne'; have heq_alg : κ / (2 * ((C : ℝ) + 1)) * (C : ℝ) =
        (κ / 2) * ((C : ℝ) / ((C : ℝ) + 1)) := by field_simp
    have hδ_small : (δ / (ε + δ)) * (C : ℝ) ≤ κ / 2 :=
      (mul_le_mul_of_nonneg_right hdiv_le C.coe_nonneg).trans <|
        (by rw [hδε_eq, heq_alg] : (δ / ε) * (C : ℝ) = _).trans_le <|
          (mul_le_mul_of_nonneg_left ((div_le_one hC1_pos).mpr (by linarith))
            (half_pos hκ).le).trans_eq (mul_one _)
    exact (Complex.re_le_norm _).trans (hnorm_smul.trans hδ_small)
  have hdiff_approx :
      (τ (cfcₙ (ratSatFun ε) a)).re - (τ (uη * cfcₙ (ratSatFun ε) a * uη)).re ≤ κ / 2 := by
    rw [← Complex.sub_re, ← map_sub]
    calc (τ (cfcₙ (ratSatFun ε) a - uη * cfcₙ (ratSatFun ε) a * uη)).re
        ≤ (C : ℝ) * ‖uη * cfcₙ (ratSatFun ε) a * uη - cfcₙ (ratSatFun ε) a‖ := by
          rw [norm_sub_rev]; exact (Complex.re_le_norm _).trans (hC_bound _)
      _ ≤ ((C : ℝ) + 1) * ((κ / 2) / ((C : ℝ) + 1)) :=
          mul_le_mul (by linarith) hη_approx.le (norm_nonneg _) hC1_pos.le
      _ = κ / 2 := mul_div_cancel₀ _ hC1_pos.ne'
  have hmp := re_map_mono τ hconj_pert; rw [map_add, Complex.add_re] at hmp
  exact ⟨(ε + δ) / M, div_pos (add_pos hε hδ) hM_pos, by linarith⟩

/-- Cuntz monotonicity of `cuntzRank` under tracial $\tau$. -/
theorem cuntzRank_mono_cuntz (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : CuntzSubequiv a b) :
    τ.cuntzRank a ≤ τ.cuntzRank b := by
  obtain ⟨C, hC_bound⟩ := τ.exists_norm_apply_le
  rw [cuntzRank_eq_iSup_ratSatFun τ a, cuntzRank_eq_iSup_ratSatFun τ b]
  refine iSup₂_le fun ε (hε : 0 < ε) ↦ ?_
  have h1 : Tendsto (fun n : ℕ ↦ (τ (cfcₙ (ratSatFun ε) a)).re - ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 ((τ (cfcₙ (ratSatFun ε) a)).re - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [sub_zero] at h1
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1)
    (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨ξ, hξ, hre⟩ := cuntzRank_compression_step τ hτ hC_bound ha hb hab hε
    (show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
  exact (ENNReal.ofReal_le_ofReal hre).trans (le_iSup₂_of_le ξ hξ le_rfl)

/-- Invariance of `cuntzRank` under Cuntz equivalence on $A_+$. -/
theorem cuntzRank_eq_of_cuntzEquiv (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : CuntzEquiv a b) : τ.cuntzRank a = τ.cuntzRank b :=
  le_antisymm (cuntzRank_mono_cuntz τ hτ ha hb hab.1) (cuntzRank_mono_cuntz τ hτ hb ha hab.2)

/-- Power invariance of `cuntzRank` on $A_+$ for $r > 0$. -/
theorem cuntzRank_rpow (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) :
    τ.cuntzRank (cfcₙ (fun t : ℝ ↦ max t 0 ^ r) a) = τ.cuntzRank a :=
  cuntzRank_eq_of_cuntzEquiv τ hτ
    (cfcₙ_nonneg fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) r) ha (cuntzEquiv_rpow ha hr).symm

/-- Adjoint invariance of `cuntzRank`: $d_\tau(x^* x) = d_\tau(x x^*)$ for all $x \in A$. -/
theorem cuntzRank_star_mul_self_comm (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (x : A) : τ.cuntzRank (star x * x) = τ.cuntzRank (x * star x) :=
  cuntzRank_eq_of_cuntzEquiv τ hτ (star_mul_self_nonneg x) (mul_star_self_nonneg x)
    (cuntzEquiv_star_mul_self_comm x)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Additivity of `cfcₙ` on orthogonal self-adjoint elements ($a b = 0$) when $f(0) = 0$. -/
theorem _root_.CStarAlgebra.cfcₙ_add_of_mul_eq_zero {a b : A} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) (hab : a * b = 0) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    cfcₙ f (a + b) = cfcₙ f a + cfcₙ f b := by
  have hab_sa := ha.add hb; let s := quasispectrum ℝ (a + b) ∪ quasispectrum ℝ a ∪ quasispectrum ℝ b
  have hs_cpct : CompactSpace s := isCompact_iff_compactSpace.mp <|
    ((NonUnitalContinuousFunctionalCalculus.isCompact_quasispectrum _).union
      (NonUnitalContinuousFunctionalCalculus.isCompact_quasispectrum _)).union
      (NonUnitalContinuousFunctionalCalculus.isCompact_quasispectrum _)
  have has1 : quasispectrum ℝ (a + b) ⊆ s := Set.subset_union_left.trans Set.subset_union_left
  have has2 : quasispectrum ℝ a ⊆ s := Set.subset_union_right.trans Set.subset_union_left
  have has3 : quasispectrum ℝ b ⊆ s := Set.subset_union_right
  have h0s : Fact (0 ∈ s) := ⟨has2 (quasispectrum.zero_mem ℝ a)⟩
  have mul₁ (F G : C(s, ℝ)₀) : (cfcₙHomSuperset ha has2 F) * (cfcₙHomSuperset hb has3 G) = 0 := by
    refine F.nonUnitalStarAlgHom_apply_mul_eq_zero _ _ ?_ ?_ (cfcₙHomSuperset_continuous ha has2)
    · refine G.mul_nonUnitalStarAlgHom_apply_eq_zero _ _ ?_ ?_
        (cfcₙHomSuperset_continuous hb has3) <;>
        simp [star_trivial, cfcₙHomSuperset_id ha has2, cfcₙHomSuperset_id hb has3, hab]
    · rw [star_trivial]; refine G.mul_nonUnitalStarAlgHom_apply_eq_zero _ _ ?_ ?_
        (cfcₙHomSuperset_continuous hb has3) <;>
        simp [star_trivial, cfcₙHomSuperset_id ha has2, cfcₙHomSuperset_id hb has3, hab]
  have mul₂ (F G : C(s, ℝ)₀) : (cfcₙHomSuperset hb has3 F) * (cfcₙHomSuperset ha has2 G) = 0 := by
    simpa only [star_mul, star_zero, ← map_star, star_trivial] using congrArg star (mul₁ G F)
  let ψ : C(s, ℝ)₀ →⋆ₙₐ[ℝ] A :=
    { (cfcₙHomSuperset ha has2 : C(s, ℝ)₀ →ₗ[ℝ] A) + (cfcₙHomSuperset hb has3 : C(s, ℝ)₀ →ₗ[ℝ] A)
        with
      toFun := cfcₙHomSuperset ha has2 + cfcₙHomSuperset hb has3,
      map_zero' := by simp [-cfcₙHomSuperset_apply], map_mul' := fun F G ↦ by
        simp only [Pi.add_apply, map_mul, mul_add, add_mul, mul₁, mul₂, add_zero, zero_add],
      map_star' := fun F ↦ by simp [← map_star] }
  have hid_eq : cfcₙHomSuperset hab_sa has1 (.id s) = ψ (.id s) := by
    change cfcₙHomSuperset hab_sa has1 (.id s) =
      cfcₙHomSuperset ha has2 (.id s) + cfcₙHomSuperset hb has3 (.id s)
    rw [cfcₙHomSuperset_id hab_sa has1, cfcₙHomSuperset_id ha has2, cfcₙHomSuperset_id hb has3]
  have hkey : cfcₙHomSuperset hab_sa has1 = ψ :=
    @ContinuousMapZero.UniqueHom.eq_of_continuous_of_map_id ℝ A _ _ _ _ _ _ _ _ _
      inferInstance inferInstance inferInstance s hs_cpct ⟨has1 (quasispectrum.zero_mem ℝ (a + b))⟩
      (cfcₙHomSuperset hab_sa has1) ψ (cfcₙHomSuperset_continuous hab_sa has1)
      ((cfcₙHomSuperset_continuous ha has2).add (cfcₙHomSuperset_continuous hb has3)) hid_eq
  let Ff : C(s, ℝ)₀ := ⟨⟨s.domRestrict f, hf.continuousOn.domRestrict⟩, hf0⟩
  rw [cfcₙ_apply f (a + b) hf.continuousOn hf0 hab_sa, cfcₙ_apply f a hf.continuousOn hf0 ha,
    cfcₙ_apply f b hf.continuousOn hf0 hb,
    show cfcₙHom hab_sa ⟨⟨_, hf.continuousOn.domRestrict⟩, hf0⟩ = cfcₙHomSuperset hab_sa has1 Ff
      from congrArg (cfcₙHom hab_sa) (by ext; rfl),
    show cfcₙHom ha ⟨⟨_, hf.continuousOn.domRestrict⟩, hf0⟩ = cfcₙHomSuperset ha has2 Ff from
      congrArg (cfcₙHom ha) (by ext; rfl),
    show cfcₙHom hb ⟨⟨_, hf.continuousOn.domRestrict⟩, hf0⟩ = cfcₙHomSuperset hb has3 Ff from
      congrArg (cfcₙHom hb) (by ext; rfl)]
  exact congr($hkey Ff)

/-- Orthogonal additivity of `cuntzRank` for $a, b \in A_+$ with $a b = 0$. -/
theorem cuntzRank_add_of_mul_eq_zero (τ : A →ₚ[ℂ] ℂ) {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b = 0) : τ.cuntzRank (a + b) = τ.cuntzRank a + τ.cuntzRank b := by
  have hpt (ε : ℝ) : ENNReal.ofReal (τ (cfcₙ (plateauFun ε) (a + b))).re =
      ENNReal.ofReal (τ (cfcₙ (plateauFun ε) a)).re +
        ENNReal.ofReal (τ (cfcₙ (plateauFun ε) b)).re := by
    rw [cfcₙ_add_of_mul_eq_zero ha.isSelfAdjoint hb.isSelfAdjoint hab
      (continuous_plateauFun ε) (plateauFun_zero ε), map_add, Complex.add_re, ENNReal.ofReal_add
      (Complex.le_def.mp (τ.map_nonneg (cfcₙ_nonneg fun t _ ↦ plateauFun_nonneg ε t))).1
      (Complex.le_def.mp (τ.map_nonneg (cfcₙ_nonneg fun t _ ↦ plateauFun_nonneg ε t))).1]
  refine le_antisymm (iSup₂_le fun ε (hε : 0 < ε) ↦ by
    rw [hpt ε]; exact add_le_add (le_iSup₂_of_le ε hε le_rfl) (le_iSup₂_of_le ε hε le_rfl)) ?_
  rw [cuntzRank_def τ a, ENNReal.iSup_add]; refine iSup_le fun ε₁ ↦ ?_
  by_cases hε₁ : 0 < ε₁
  · simp only [Set.mem_Ioi, hε₁, iSup_pos]; rw [cuntzRank_def τ b, ENNReal.add_iSup]
    refine iSup_le fun ε₂ ↦ ?_
    by_cases hε₂ : 0 < ε₂
    · simp only [Set.mem_Ioi, hε₂, iSup_pos]
      let ε : ℝ := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂; exact (add_le_add
        (ENNReal.ofReal_le_ofReal (plateau_eval_anti τ a hε (min_le_left _ _)))
        (ENNReal.ofReal_le_ofReal (plateau_eval_anti τ b hε (min_le_right _ _)))).trans
        ((hpt ε).symm.le.trans (le_iSup₂_of_le ε hε le_rfl))
    · simp only [Set.mem_Ioi, hε₂, not_false_eq_true, iSup_neg, ENNReal.bot_eq_zero, add_zero]
      exact le_iSup₂_of_le ε₁ hε₁ ((hpt ε₁).symm ▸ le_self_add)
  · simp only [Set.mem_Ioi, hε₁, not_false_eq_true, iSup_neg, ENNReal.bot_eq_zero, zero_add]
    exact iSup₂_le fun ε₂ (hε₂ : 0 < ε₂) ↦ le_iSup₂_of_le ε₂ hε₂ ((hpt ε₂).symm ▸ le_add_self)

end CuntzRankCalculus

section CuntzRankWitness

/-- Non-vacuity witness on the `[Nontrivial]` $C^*$-algebra $\mathbb{C}$: for the identity
positive tracial functional $\mathrm{id} : \mathbb{C} \to \mathbb{C}$, $d_{\mathrm{id}}(1) = 1$
while $d_{\mathrm{id}}(0) = 0$. -/
theorem exists_cuntzRank_one_and_zero_complex :
    ∃ τ : ℂ →ₚ[ℂ] ℂ, (∀ x y : ℂ, τ (x * y) = τ (y * x)) ∧
      τ.cuntzRank 1 = 1 ∧ τ.cuntzRank 0 = 0 := by
  refine ⟨PositiveLinearMap.mk₀ LinearMap.id fun _ hx ↦ hx,
    fun x y ↦ mul_comm x y, ?_, cuntzRank_zero _⟩
  rw [cuntzRank_of_isStarProjection _ ⟨IsIdempotentElem.one, IsSelfAdjoint.one ℂ⟩]
  change ENNReal.ofReal (1 : ℂ).re = 1; simp

end CuntzRankWitness

end PositiveLinearMap
