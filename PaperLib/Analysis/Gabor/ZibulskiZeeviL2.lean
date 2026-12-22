module

public import PaperLib.Analysis.Gabor.ZakStripFiber

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor

/-!
# Gabor Analysis: The $L^2$ Zibulski–Zeevi Frame Characterization

Extension of the Zibulski–Zeevi matrix characterization of rational-density Gabor frames from
continuous Wiener shift-space windows $W(L^\infty, \ell^1) \cap C(\mathbb{R})$ to arbitrary
windows $g \in L^2(\mathbb{R}, \mathbb{C})$, preserving exact Bessel and frame bounds $A, B > 0$,
together with rational density necessity $\alpha \beta \le 1$ and non-Wiener $L^2$ witnesses.

## Main declarations

- $L^2$ Zibulski–Zeevi Bessel and frame characterizations (`Gabor`):
  `isBesselFamily_gaborSystemLp_rat_one_iff_ae_zibulskiZeeviColsLp`,
  `isBesselFamily_gaborSystemLp_rat_one_iff_ae_unitSquare`,
  `isHilbertFrame_gaborSystemLp_rat_one_iff_ae_zibulskiZeeviColsLp`,
  `isHilbertFrame_gaborSystemLp_rat_one_iff_ae_unitSquare`,
  `isGaborFrameLp_rat_one_iff_exists_ae`,
  `isBesselFamily_gaborSystemLp_of_mul_eq_rat_iff_ae`,
  `isHilbertFrame_gaborSystemLp_of_mul_eq_rat_iff_ae`,
  `isGaborFrameLp_of_mul_eq_rat_iff_exists_ae`,
  `isGaborFrame_of_mul_eq_rat_iff_exists_ae`.
- Rational density necessity (`Gabor`):
  `not_isGaborFrameLp_rat_one_of_lt`, `not_isGaborFrameLp_of_mul_eq_rat_of_lt`,
  `not_isGaborFrame_rat_one_of_q_lt_p`, `not_isGaborFrame_of_mul_eq_rat_of_q_lt_p`.
- Concrete non-Wiener `L²` witnesses (`Gabor`): `sincBoxWindow`,
  `sincBoxWindow_memLp_two`, `not_memWienerShiftSpace_sincBoxWindow`,
  `isGaborFrame_sincBoxWindow_one_one`, `not_isGaborFrame_sincBoxWindow_two_one`.

## References

* Alexander Stangl, Christina Frederick, *The frameset of the second-order B-Spline along
  $ab=1/q$*, arXiv:2609.00481 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

private lemma isFiniteMeasure_Ico_one : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_Ico_inv (p : ℕ) :
    IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ)))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_zakStripMeasure (p : ℕ) : IsFiniteMeasure (zakStripMeasure p) := by
  have := isFiniteMeasure_Ico_one; have := isFiniteMeasure_Ico_inv p; rw [zakStripMeasure_def]
  infer_instance

private lemma isFiniteMeasure_unitSquareMeasure : IsFiniteMeasure unitSquareMeasure := by
  have := isFiniteMeasure_Ico_one; rw [unitSquareMeasure_def]; infer_instance

private lemma neBot_ae_zakStripMeasure {p : ℕ} (hp : 0 < p) : (ae (zakStripMeasure p)).NeBot :=
  ae_neBot.mpr fun h0 ↦ zakStripMeasure_univ_ne_zero hp (by simp [h0])

private lemma neBot_ae_unitSquareMeasure : (ae unitSquareMeasure).NeBot :=
  ae_neBot.mpr fun h0 ↦ zakStripMeasure_univ_ne_zero one_pos
    (le_antisymm ((zakStripMeasure_le_unitSquareMeasure one_pos Set.univ).trans_eq (by simp [h0]))
      bot_le)

private lemma stronglyMeasurable_zibulskiZeeviColsLp_coord (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (s : Fin q) :
    StronglyMeasurable (fun u : ℝ × ℝ ↦ zibulskiZeeviColsLp g p q u.1 u.2 s) :=
  (continuous_apply s).comp_stronglyMeasurable (stronglyMeasurable_zibulskiZeeviColsLp g p q)

private lemma pairwiseDisjoint_Ico_div_fin {p : ℕ} (hp : 0 < p) :
    Pairwise (Function.onFun Disjoint fun r : Fin p ↦
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y ⟨h1, h2⟩ ⟨h3, h4⟩
  have ha' : r₁.val < r₂.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h1.trans_lt h4)
  have hb' : r₂.val < r₁.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h3.trans_lt h2)
  exact hne (Fin.ext (by omega))

private lemma ae_entry_bound_of_ae_isBesselFamily {g : Lp ℂ 2 (volume : Measure ℝ)}
    {p q : ℕ} (hp : 0 < p) {B : ℝ} (hB : ∀ᵐ u ∂(zakStripMeasure p),
      InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B) :
    0 ≤ B ∧ ∀ᵐ u ∂(zakStripMeasure p), ∀ (s : Fin q) (r : Fin p),
      ‖zibulskiZeeviColsLp g p q u.1 u.2 s r‖ ^ 2 ≤ B := by
  have := neBot_ae_zakStripMeasure hp
  obtain ⟨u₀, hu₀⟩ := hB.exists
  refine ⟨hu₀.nonneg, hB.mono fun u hu s r ↦ ?_⟩
  let e_r : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (Pi.single r (1 : ℂ))
  have he_norm : ‖e_r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single r
      (fun r' _ hr' ↦ by simp [e_r, Pi.single_eq_of_ne hr'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [e_r]
  have hinner : ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, e_r⟫_ℂ =
      star (zibulskiZeeviColsLp g p q u.1 u.2 s r) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single r
      (fun r' _ hr' ↦ by simp [e_r, Pi.single_eq_of_ne hr'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [e_r, RCLike.inner_apply]
  have hle := hu.tsum_le e_r
  rw [tsum_fintype, he_norm, mul_one] at hle
  have hsingle := Finset.single_le_sum (f := fun s' : Fin q ↦
    ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s', e_r⟫_ℂ‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
  rw [hinner, norm_star] at hsingle
  exact hsingle.trans hle

private lemma memLp_fiber_inner_of_ae_isBesselFamily {g : Lp ℂ 2 (volume : Measure ℝ)}
    {p q : ℕ} (hp : 0 < p) {B : ℝ} (hB : ∀ᵐ u ∂(zakStripMeasure p),
      InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (s : Fin q) :
    MemLp (fun u : ℝ × ℝ ↦
      ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ) 2 (zakStripMeasure p) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
      ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ) (zakStripMeasure p) :=
    ((stronglyMeasurable_zibulskiZeeviColsLp_coord g p q s).inner
      (stronglyMeasurable_zakStripVec p f)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine ((integrable_zakStripVec_norm_sq hp f).const_mul B).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hB] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := hu.tsum_le (zakStripVec p f u.1 u.2)
  rw [tsum_fintype] at hle
  exact (Finset.single_le_sum (f := fun s' : Fin q ↦
    ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s', zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)).trans hle

private lemma exists_localized_zak_vec {p : ℕ} (hp : 0 < p) {E : Set (ℝ × ℝ)}
    (hE_meas : MeasurableSet E)
    (v : EuclideanSpace ℂ (Fin p)) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ u ∂(zakStripMeasure p),
        zakStripVec p f u.1 u.2 = E.indicator (fun _ ↦ v) u) ∧
      ‖f‖ ^ 2 = (zakStripMeasure p).real E * ‖v‖ ^ 2 := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let F₀ : ℝ × ℝ → ℂ := fun u ↦ ∑ r : Fin p,
    ((fun y : ℝ × ℝ ↦ (y.1, y.2 - (r : ℝ) / (p : ℝ))) ⁻¹' E ∩
      (Set.Ico (0 : ℝ) 1 ×ˢ
        Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)))).indicator
      (fun _ ↦ v r) u
  have hset_meas : ∀ r : Fin p, MeasurableSet
      ((fun y : ℝ × ℝ ↦ (y.1, y.2 - (r : ℝ) / (p : ℝ))) ⁻¹' E ∩
        (Set.Ico (0 : ℝ) 1 ×ˢ
          Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)))) :=
    fun r ↦ (hE_meas.preimage (measurable_fst.prodMk (measurable_snd.sub_const _))).inter
      (measurableSet_Ico.prod measurableSet_Ico)
  have hF₀_memLp : MemLp F₀ 2 unitSquareMeasure := by
    have := isFiniteMeasure_unitSquareMeasure
    refine memLp_finsetSum Finset.univ fun r _ ↦ MemLp.of_bound
      (aestronglyMeasurable_const.indicator (hset_meas r)) ‖v r‖ (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ (fun y : ℝ × ℝ ↦ (y.1, y.2 - (r : ℝ) / (p : ℝ))) ⁻¹' E ∩
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)))
    · simp [Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem hu, norm_nonneg]
  have hF₀_eval : ∀ u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)), ∀ r' : Fin p,
      F₀ (u.1, u.2 + (r' : ℝ) / (p : ℝ)) = E.indicator (fun _ ↦ v) u r' := by
    intro u hu r'
    have hterm : ∀ r : Fin p,
        ((fun y : ℝ × ℝ ↦ (y.1, y.2 - (r : ℝ) / (p : ℝ))) ⁻¹' E ∩
          (Set.Ico (0 : ℝ) 1 ×ˢ
            Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)))).indicator
          (fun _ ↦ v r) (u.1, u.2 + (r' : ℝ) / (p : ℝ)) =
          if r = r' then E.indicator (fun _ ↦ v) u r' else 0 := fun r ↦ by
      by_cases hrr' : r = r'
      · subst hrr'
        have hm_slice : (u.1, u.2 + (r : ℝ) / (p : ℝ)) ∈
            Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) :=
          ⟨hu.1, by linarith [hu.2.1], by
            rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
              field_simp [hp_pos.ne']; ring]
            linarith [hu.2.2]⟩
        have hpre : (u.1, u.2 + (r : ℝ) / (p : ℝ)) ∈
            (fun y : ℝ × ℝ ↦ (y.1, y.2 - (r : ℝ) / (p : ℝ))) ⁻¹' E ↔ u ∈ E := by
          simp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        by_cases huE : u ∈ E
        · rw [Set.indicator_of_mem (And.intro (hpre.mpr huE) hm_slice), Set.indicator_of_mem huE]
        · rw [Set.indicator_of_notMem (fun h : (u.1, u.2 + (r : ℝ) / (p : ℝ)) ∈
              (fun y : ℝ × ℝ ↦ (y.1, y.2 - (r : ℝ) / (p : ℝ))) ⁻¹' E ∩
              (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) ↦
              huE (hpre.mp h.1)),
            Set.indicator_of_notMem huE]; rfl
      · simp only [hrr', ↓reduceIte, Set.indicator_apply_eq_zero, Set.mem_inter_iff, Set.mem_prod]
        intro ⟨_, _, h1, h2⟩
        have hm1 : u.2 + (r' : ℝ) / p ∈
            Set.Ico ((r' : ℝ) / (p : ℝ)) (((r' : ℕ) + 1 : ℝ) / (p : ℝ)) :=
          ⟨by linarith [hu.2.1], by
            rw [show (((r' : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r' : ℝ) / (p : ℝ) by
              field_simp [hp_pos.ne']; ring]; linarith [hu.2.2]⟩
        have hm2 : u.2 + (r' : ℝ) / p ∈
            Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) := ⟨h1, h2⟩
        exact absurd hm1 (Set.disjoint_left.mp (pairwiseDisjoint_Ico_div_fin hp hrr') hm2)
    simp only [F₀, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let f : Lp ℂ 2 (volume : Measure ℝ) := zakTransformLp.symm (hF₀_memLp.toLp F₀)
  have hZf_ae : (⇑(zakTransformLp f) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] F₀ := by
    simp only [f, LinearIsometryEquiv.apply_symm_apply]; exact hF₀_memLp.coeFn_toLp
  have hmem : ∀ᵐ u ∂(zakStripMeasure p),
      u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
    rw [zakStripMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  have hall : ∀ᵐ u ∂(zakStripMeasure p), ∀ r : Fin p,
      (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / (p : ℝ)) =
        F₀ (u.1, u.2 + (r : ℝ) / (p : ℝ)) :=
    ae_all_iff.mpr fun r ↦ (quasiMeasurePreserving_add_div_unitSquare hp r).ae_eq_comp hZf_ae
  have hvec_ae : ∀ᵐ u ∂(zakStripMeasure p),
      zakStripVec p f u.1 u.2 = E.indicator (fun _ ↦ v) u := by
    filter_upwards [hmem, hall] with u hu hEq
    ext r; rw [zakStripVec_apply_of_mem_strip hp f hu.1 hu.2 r, hEq r, hF₀_eval u hu r]
  refine ⟨f, hvec_ae, ?_⟩
  rw [norm_sq_eq_integral_zakStripVec hp f,
    integral_congr_ae (g := E.indicator (fun _ ↦ ‖v‖ ^ 2)) (hvec_ae.mono fun u hu ↦ by
      rw [hu]; by_cases hE : u ∈ E <;> simp [hE]),
    integral_indicator hE_meas, integral_const, smul_eq_mul, Measure.real_def,
    Measure.real_def, Measure.restrict_apply_univ]

/-! ### 4. `L²` Zibulski–Zeevi Bessel, frame, and density necessity theorems -/

/-- Exact `L²` Zibulski–Zeevi Bessel characterization (unit frequency step): for arbitrary
`g : Lp ℂ 2 (volume : Measure ℝ)`, positive integers `p, q`, and `B : ℝ`, the Gabor system
`gaborSystemLp g (p / q) 1` is a `B`-Bessel family in `L²(ℝ, ℂ)` if and only if
`zibulskiZeeviColsLp g p q t x` is a `B`-Bessel family in `EuclideanSpace ℂ (Fin p)` for
`zakStripMeasure p`-almost every `(t, x) ∈ [0, 1) × [0, 1 / p)`. -/
theorem isBesselFamily_gaborSystemLp_rat_one_iff_ae_zibulskiZeeviColsLp
    (g : Lp ℂ 2 (volume : Measure ℝ)) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (B : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g ((p : ℝ) / q) 1) B ↔
      ∀ᵐ u ∂(zakStripMeasure p),
        InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B := by
  classical
  have := isFiniteMeasure_zakStripMeasure p
  have := neBot_ae_zakStripMeasure hp
  constructor
  · intro hB
    have hB0 : 0 ≤ B := hB.nonneg
    have hstrip_mem : ∀ᵐ u ∂(zakStripMeasure p),
        u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
      rw [zakStripMeasure_eq_restrict]
      exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
    let E_M : ℕ → Set (ℝ × ℝ) := fun M ↦
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ))) ∩
        {u : ℝ × ℝ | ∀ (s : Fin q) (r : Fin p), ‖zibulskiZeeviColsLp g p q u.1 u.2 s r‖ ≤ M}
    have hEM_meas : ∀ M : ℕ, MeasurableSet (E_M M) := fun M ↦ by
      refine (measurableSet_Ico.prod measurableSet_Ico).inter ?_
      have hset : {u : ℝ × ℝ | ∀ (s : Fin q) (r : Fin p),
          ‖zibulskiZeeviColsLp g p q u.1 u.2 s r‖ ≤ M} =
          ⋂ (s : Fin q) (r : Fin p),
            {u : ℝ × ℝ | ‖zibulskiZeeviColsLp g p q u.1 u.2 s r‖ ≤ M} := by
        ext u; simp
      rw [hset]
      refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun r ↦ ?_
      have hm : StronglyMeasurable (fun u : ℝ × ℝ ↦ ‖zibulskiZeeviColsLp g p q u.1 u.2 s r‖) :=
        ((EuclideanSpace.equiv (Fin p) ℂ).continuous.comp_stronglyMeasurable
          (stronglyMeasurable_zibulskiZeeviColsLp_coord g p q s) |>
            (continuous_apply r).comp_stronglyMeasurable).norm
      exact hm.measurable measurableSet_Iic
    have hEM_cov : ∀ᵐ u ∂(zakStripMeasure p), ∃ M : ℕ, u ∈ E_M M := hstrip_mem.mono fun u hu ↦ by
      let S : Finset (Fin q × Fin p) := Finset.univ
      have hne : S.Nonempty := ⟨(⟨0, hq⟩, ⟨0, hp⟩), Finset.mem_univ _⟩
      let mx : ℝ := S.sup' hne fun sr ↦ ‖zibulskiZeeviColsLp g p q u.1 u.2 sr.1 sr.2‖
      obtain ⟨M, hM⟩ := exists_nat_ge mx
      exact ⟨M, hu, fun s r ↦ (Finset.le_sup' (fun sr : Fin q × Fin p ↦
        ‖zibulskiZeeviColsLp g p q u.1 u.2 sr.1 sr.2‖) (Finset.mem_univ (s, r))).trans hM⟩
    obtain ⟨D, hD_count, hD_dense⟩ :=
      TopologicalSpace.exists_countable_dense (EuclideanSpace ℂ (Fin p))
    have hbad : ∀ (M : ℕ), ∀ v ∈ D,
        ∀ᵐ u ∂(zakStripMeasure p), u ∈ E_M M →
          ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2 ≤ B * ‖v‖ ^ 2 := by
      intro M v _
      let bad : Set (ℝ × ℝ) := E_M M ∩
        {u : ℝ × ℝ | B * ‖v‖ ^ 2 < ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2}
      have hbad_meas : MeasurableSet bad := by
        refine (hEM_meas M).inter ?_
        have hm : StronglyMeasurable (fun u : ℝ × ℝ ↦
            ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) :=
          Finset.stronglyMeasurable_fun_sum Finset.univ fun s _ ↦
            ((stronglyMeasurable_zibulskiZeeviColsLp_coord g p q s).inner
              stronglyMeasurable_const).norm.pow 2
        exact hm.measurable measurableSet_Ioi
      have hbad_zero : zakStripMeasure p bad = 0 := by
        by_contra hpos
        obtain ⟨f, hf_ae, hf_norm⟩ := exists_localized_zak_vec hp hbad_meas v
        have hf_mem : ∀ s : Fin q, MemLp (fun u : ℝ × ℝ ↦
            ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ) 2
            (zakStripMeasure p) := fun s ↦ by
          have hmeas_s : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
              ⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ)
              (zakStripMeasure p) :=
            ((stronglyMeasurable_zibulskiZeeviColsLp_coord g p q s).inner
              (stronglyMeasurable_zakStripVec p f)).aestronglyMeasurable
          refine MemLp.of_bound hmeas_s ((p : ℝ) * (M : ℝ) * ‖v‖) ?_
          filter_upwards [hf_ae] with u hu
          rw [hu]
          by_cases hbad_u : u ∈ bad
          · rw [Set.indicator_of_mem hbad_u]
            calc ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖
                ≤ ‖zibulskiZeeviColsLp g p q u.1 u.2 s‖ * ‖v‖ := norm_inner_le_norm _ _
              _ ≤ ((p : ℝ) * (M : ℝ)) * ‖v‖ := mul_le_mul_of_nonneg_right (by
                  rw [EuclideanSpace.norm_eq]
                  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
                  exact (Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                        (hbad_u.1.2 s r) 2).trans (by
                      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
                      nlinarith [sq_nonneg (M : ℝ)])
                  ) (norm_nonneg v)
              _ = (p : ℝ) * (M : ℝ) * ‖v‖ := by ring
          · rw [Set.indicator_of_notMem hbad_u, inner_zero_right, norm_zero]
            positivity
        have hHS := hasSum_norm_inner_gaborSystemLp_rat_one_of_memLp hp hq g f hf_mem
        have hupper := hB.tsum_le f
        rw [hHS.tsum_eq, hf_norm] at hupper
        have hint_eq : ∫ u : ℝ × ℝ, ∑ s : Fin q,
            ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
            ∂(zakStripMeasure p) =
            ∫ u : ℝ × ℝ, bad.indicator (fun u ↦
              ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u
              ∂(zakStripMeasure p) := by
          refine integral_congr_ae (hf_ae.mono fun u hu ↦ ?_)
          dsimp only; rw [hu]
          by_cases hbad_u : u ∈ bad
          · rw [Set.indicator_of_mem hbad_u, Set.indicator_of_mem hbad_u]
          · rw [Set.indicator_of_notMem hbad_u, Set.indicator_of_notMem hbad_u]; simp
        rw [hint_eq] at hupper
        have hint_bd : Integrable (bad.indicator (fun u : ℝ × ℝ ↦
            ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2))
            (zakStripMeasure p) := by
          refine (integrable_finsetSum Finset.univ fun s _ ↦ (hf_mem s).norm.integrable_sq).congr ?_
          refine hf_ae.mono fun u hu ↦ ?_
          dsimp only; rw [hu]
          by_cases hbad_u : u ∈ bad
          · rw [Set.indicator_of_mem hbad_u, Set.indicator_of_mem hbad_u]
          · rw [Set.indicator_of_notMem hbad_u, Set.indicator_of_notMem hbad_u]; simp
        have hstrict : B * ((zakStripMeasure p).real bad * ‖v‖ ^ 2) <
            ∫ u : ℝ × ℝ, bad.indicator (fun u ↦
              ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u
              ∂(zakStripMeasure p) := by
          rw [show B * ((zakStripMeasure p).real bad * ‖v‖ ^ 2) =
              ∫ u : ℝ × ℝ, bad.indicator (fun _ ↦ B * ‖v‖ ^ 2) u ∂(zakStripMeasure p) by
            rw [integral_indicator hbad_meas, integral_const, smul_eq_mul,
              Measure.real_def, Measure.real_def, Measure.restrict_apply_univ]; ring]
          have hsub_int : Integrable (fun u : ℝ × ℝ ↦
              bad.indicator (fun u ↦
                ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u -
              bad.indicator (fun _ ↦ B * ‖v‖ ^ 2) u) (zakStripMeasure p) :=
            hint_bd.sub ((integrable_const _).indicator hbad_meas)
          have hnonneg : 0 ≤ᵐ[zakStripMeasure p] fun u : ℝ × ℝ ↦
              bad.indicator (fun u ↦
                ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u -
              bad.indicator (fun _ ↦ B * ‖v‖ ^ 2) u := .of_forall fun u ↦ by
            by_cases hu : u ∈ bad
            · simp only [Pi.zero_apply, Set.indicator_of_mem hu, sub_nonneg]; exact hu.2.le
            · simp [Set.indicator_of_notMem hu]
          have hle := integral_mono_ae ((integrable_const _).indicator hbad_meas) hint_bd
            (hnonneg.mono fun u hu ↦ sub_nonneg.mp hu)
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hdiff0 : ∫ u : ℝ × ℝ, (bad.indicator (fun u ↦
                ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u -
              bad.indicator (fun _ ↦ B * ‖v‖ ^ 2) u) ∂(zakStripMeasure p) = 0 := by
            rw [integral_sub hint_bd ((integrable_const _).indicator hbad_meas), ← heq, sub_self]
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hsub_int).mp hdiff0
          have hbad_ae0 : ∀ᵐ u ∂(zakStripMeasure p), u ∉ bad := hae0.mono fun u hu hmem_u ↦ by
            simp only [Pi.zero_apply, Set.indicator_of_mem hmem_u, sub_eq_zero] at hu
            exact hmem_u.2.ne hu.symm
          exact hpos (measure_mono_null (fun u hu ↦ by simp [hu]) hbad_ae0)
        linarith
      have hbad_compl : ∀ᵐ u ∂(zakStripMeasure p), u ∉ bad := by
        rw [ae_iff]; convert hbad_zero using 2; ext u; simp
      filter_upwards [hbad_compl] with u hu huM
      by_contra hlt; push Not at hlt
      exact hu ⟨huM, hlt⟩
    have hbad_all : ∀ᵐ u ∂(zakStripMeasure p), ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin p)),
        v ∈ D → u ∈ E_M M →
          ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2 ≤ B * ‖v‖ ^ 2 :=
      ae_all_iff.mpr fun M ↦ (ae_ball_iff hD_count).mpr (hbad M)
    filter_upwards [hEM_cov, hbad_all] with u ⟨M, huM⟩ hu_all
    refine InnerProductSpace.isBesselFamily_iff.mpr ⟨hB0, fun v ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype]
    have hclosed : IsClosed {w : EuclideanSpace ℂ (Fin p) |
        ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, w⟫_ℂ‖ ^ 2 ≤ B * ‖w‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hD_sub : D ⊆ {w : EuclideanSpace ℂ (Fin p) |
        ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, w⟫_ℂ‖ ^ 2 ≤ B * ‖w‖ ^ 2} :=
      fun w hwD ↦ hu_all M w hwD huM
    have hcl := hclosed.closure_subset_iff.mpr hD_sub
    rw [hD_dense.closure_eq] at hcl
    exact hcl (Set.mem_univ v)
  · intro hB
    obtain ⟨hB0, _⟩ := ae_entry_bound_of_ae_isBesselFamily hp hB
    refine InnerProductSpace.isBesselFamily_iff.mpr ⟨hB0, fun f ↦ ?_⟩
    have hHS := hasSum_norm_inner_gaborSystemLp_rat_one_of_memLp hp hq g f
      (memLp_fiber_inner_of_ae_isBesselFamily hp hB f)
    refine ⟨hHS.summable, ?_⟩
    rw [hHS.tsum_eq, norm_sq_eq_integral_zakStripVec hp f, ← integral_const_mul]
    refine integral_mono_ae
      (integrable_finsetSum Finset.univ fun s _ ↦
        (memLp_fiber_inner_of_ae_isBesselFamily hp hB f s).norm.integrable_sq)
      ((integrable_zakStripVec_norm_sq hp f).const_mul B)
      (hB.mono fun u hu ↦ by simpa only [tsum_fintype] using hu.tsum_le (zakStripVec p f u.1 u.2))

/-- Exact `L²` Zibulski–Zeevi Bessel characterization on `unitSquareMeasure`: for arbitrary
`g : Lp ℂ 2 (volume : Measure ℝ)` and positive `p, q`, `gaborSystemLp g (p / q) 1` is `B`-Bessel
if and only if `zibulskiZeeviColsLp g p q u.1 u.2` is `B`-Bessel `unitSquareMeasure`-a.e. -/
theorem isBesselFamily_gaborSystemLp_rat_one_iff_ae_unitSquare
    (g : Lp ℂ 2 (volume : Measure ℝ)) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (B : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g ((p : ℝ) / q) 1) B ↔
      ∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B :=
  (isBesselFamily_gaborSystemLp_rat_one_iff_ae_zibulskiZeeviColsLp g hp hq B).trans
    (ae_isBesselFamily_zibulskiZeeviColsLp_unitSquare_iff_strip g hp q B).symm

/-- Exact `L²` Zibulski–Zeevi frame characterization (unit frequency step): for arbitrary
`g : Lp ℂ 2 (volume : Measure ℝ)`, positive integers `p, q`, and constants `A, B : ℝ`,
`gaborSystemLp g (p / q) 1` is an `(A, B)`-Hilbert frame in `L²(ℝ, ℂ)` if and only if
`zibulskiZeeviColsLp g p q u.1 u.2` is an `(A, B)`-Hilbert frame in `EuclideanSpace ℂ (Fin p)` for
`zakStripMeasure p`-almost every `u ∈ [0, 1) × [0, 1 / p)`. -/
theorem isHilbertFrame_gaborSystemLp_rat_one_iff_ae_zibulskiZeeviColsLp
    (g : Lp ℂ 2 (volume : Measure ℝ)) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g ((p : ℝ) / q) 1) A B ↔
      ∀ᵐ u ∂(zakStripMeasure p),
        InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q u.1 u.2) A B := by
  classical
  have := isFiniteMeasure_zakStripMeasure p
  have := neBot_ae_zakStripMeasure hp
  constructor
  · intro hAB
    obtain ⟨hA, hAB_le, hframe⟩ := InnerProductSpace.isHilbertFrame_iff.mp hAB
    have hB_ae : ∀ᵐ u ∂(zakStripMeasure p),
        InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B :=
      (isBesselFamily_gaborSystemLp_rat_one_iff_ae_zibulskiZeeviColsLp g hp hq B).mp
        hAB.isBesselFamily
    obtain ⟨D, hD_count, hD_dense⟩ :=
      TopologicalSpace.exists_countable_dense (EuclideanSpace ℂ (Fin p))
    have hlow_D : ∀ v ∈ D, ∀ᵐ u ∂(zakStripMeasure p),
        A * ‖v‖ ^ 2 ≤ ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2 := by
      intro v _
      let bad : Set (ℝ × ℝ) := (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ))) ∩
        {u : ℝ × ℝ |
          ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2 < A * ‖v‖ ^ 2}
      have hbad_meas : MeasurableSet bad := by
        refine (measurableSet_Ico.prod measurableSet_Ico).inter ?_
        have hm : StronglyMeasurable (fun u : ℝ × ℝ ↦
            ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) :=
          Finset.stronglyMeasurable_fun_sum Finset.univ fun s _ ↦
            ((stronglyMeasurable_zibulskiZeeviColsLp_coord g p q s).inner
              stronglyMeasurable_const).norm.pow 2
        exact hm.measurable measurableSet_Iio
      have hbad_zero : zakStripMeasure p bad = 0 := by
        by_contra hpos
        obtain ⟨f, hf_ae, hf_norm⟩ := exists_localized_zak_vec hp hbad_meas v
        have hmem_f := memLp_fiber_inner_of_ae_isBesselFamily hp hB_ae f
        have hHS := hasSum_norm_inner_gaborSystemLp_rat_one_of_memLp hp hq g f hmem_f
        have hlow := (hframe f).2.1
        rw [hHS.tsum_eq, hf_norm] at hlow
        have hint_eq : ∫ u : ℝ × ℝ, ∑ s : Fin q,
            ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2
            ∂(zakStripMeasure p) =
            ∫ u : ℝ × ℝ, bad.indicator (fun u ↦
              ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u
              ∂(zakStripMeasure p) := by
          refine integral_congr_ae (hf_ae.mono fun u hu ↦ ?_)
          dsimp only; rw [hu]
          by_cases hbad_u : u ∈ bad
          · rw [Set.indicator_of_mem hbad_u, Set.indicator_of_mem hbad_u]
          · rw [Set.indicator_of_notMem hbad_u, Set.indicator_of_notMem hbad_u]; simp
        rw [hint_eq] at hlow
        have hint_bd : Integrable (bad.indicator (fun u : ℝ × ℝ ↦
            ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2))
            (zakStripMeasure p) := by
          refine (integrable_finsetSum Finset.univ fun s _ ↦ (hmem_f s).norm.integrable_sq).congr ?_
          refine hf_ae.mono fun u hu ↦ ?_
          dsimp only; rw [hu]
          by_cases hbad_u : u ∈ bad
          · rw [Set.indicator_of_mem hbad_u, Set.indicator_of_mem hbad_u]
          · rw [Set.indicator_of_notMem hbad_u, Set.indicator_of_notMem hbad_u]; simp
        have hstrict : ∫ u : ℝ × ℝ, bad.indicator (fun u ↦
              ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u
              ∂(zakStripMeasure p) <
            A * ((zakStripMeasure p).real bad * ‖v‖ ^ 2) := by
          rw [show A * ((zakStripMeasure p).real bad * ‖v‖ ^ 2) =
              ∫ u : ℝ × ℝ, bad.indicator (fun _ ↦ A * ‖v‖ ^ 2) u ∂(zakStripMeasure p) by
            rw [integral_indicator hbad_meas, integral_const, smul_eq_mul,
              Measure.real_def, Measure.real_def, Measure.restrict_apply_univ]; ring]
          have hsub_int : Integrable (fun u : ℝ × ℝ ↦
              bad.indicator (fun _ ↦ A * ‖v‖ ^ 2) u -
              bad.indicator (fun u ↦
                ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u)
              (zakStripMeasure p) :=
            ((integrable_const _).indicator hbad_meas).sub hint_bd
          have hnonneg : 0 ≤ᵐ[zakStripMeasure p] fun u : ℝ × ℝ ↦
              bad.indicator (fun _ ↦ A * ‖v‖ ^ 2) u -
              bad.indicator (fun u ↦
                ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u :=
            .of_forall fun u ↦ by
              by_cases hu : u ∈ bad
              · simp only [Pi.zero_apply, Set.indicator_of_mem hu, sub_nonneg]; exact hu.2.le
              · simp [Set.indicator_of_notMem hu]
          have hle := integral_mono_ae hint_bd ((integrable_const _).indicator hbad_meas)
            (hnonneg.mono fun u hu ↦ sub_nonneg.mp hu)
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hdiff0 : ∫ u : ℝ × ℝ, (bad.indicator (fun _ ↦ A * ‖v‖ ^ 2) u -
              bad.indicator (fun u ↦
                ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2) u)
              ∂(zakStripMeasure p) = 0 := by
            rw [integral_sub ((integrable_const _).indicator hbad_meas) hint_bd, heq, sub_self]
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hsub_int).mp hdiff0
          have hbad_ae0 : ∀ᵐ u ∂(zakStripMeasure p), u ∉ bad := hae0.mono fun u hu hmem_u ↦ by
            simp only [Pi.zero_apply, Set.indicator_of_mem hmem_u, sub_eq_zero] at hu
            exact hmem_u.2.ne hu.symm
          exact hpos (measure_mono_null (fun u hu ↦ by simp [hu]) hbad_ae0)
        linarith
      have hstrip_mem : ∀ᵐ u ∂(zakStripMeasure p),
          u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
        rw [zakStripMeasure_eq_restrict]
        exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
      have hbad_compl : ∀ᵐ u ∂(zakStripMeasure p), u ∉ bad := by
        rw [ae_iff]; convert hbad_zero using 2; ext u; simp
      filter_upwards [hstrip_mem, hbad_compl] with u hu_mem hu_not
      by_contra hlt; push Not at hlt
      exact hu_not ⟨hu_mem, hlt⟩
    have hlow_all : ∀ᵐ u ∂(zakStripMeasure p), ∀ v ∈ D,
        A * ‖v‖ ^ 2 ≤ ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, v⟫_ℂ‖ ^ 2 :=
      (ae_ball_iff hD_count).mpr hlow_D
    filter_upwards [hB_ae, hlow_all] with u huB hu_low
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, hAB_le, fun v ↦ ⟨Summable.of_finite, ?_, by
      simpa only [tsum_fintype] using huB.tsum_le v⟩⟩
    rw [tsum_fintype]
    have hclosed : IsClosed {w : EuclideanSpace ℂ (Fin p) |
        A * ‖w‖ ^ 2 ≤ ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, w⟫_ℂ‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hcl := hclosed.closure_subset_iff.mpr hu_low
    rw [hD_dense.closure_eq] at hcl
    exact hcl (Set.mem_univ v)
  · intro hAB_ae
    obtain ⟨u₀, hu₀⟩ := hAB_ae.exists
    obtain ⟨hA, hAB_le, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hu₀
    have hB_ae : ∀ᵐ u ∂(zakStripMeasure p),
        InnerProductSpace.IsBesselFamily ℂ (zibulskiZeeviColsLp g p q u.1 u.2) B :=
      hAB_ae.mono fun _ hu ↦ hu.isBesselFamily
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, hAB_le, fun f ↦ ?_⟩
    have hmem_f := memLp_fiber_inner_of_ae_isBesselFamily hp hB_ae f
    have hHS := hasSum_norm_inner_gaborSystemLp_rat_one_of_memLp hp hq g f hmem_f
    have hint_lhs : Integrable (fun u : ℝ × ℝ ↦ A * ‖zakStripVec p f u.1 u.2‖ ^ 2)
        (zakStripMeasure p) := (integrable_zakStripVec_norm_sq hp f).const_mul A
    have hint_mid : Integrable (fun u : ℝ × ℝ ↦
        ∑ s : Fin q, ‖⟪zibulskiZeeviColsLp g p q u.1 u.2 s, zakStripVec p f u.1 u.2⟫_ℂ‖ ^ 2)
        (zakStripMeasure p) :=
      integrable_finsetSum Finset.univ fun s _ ↦ (hmem_f s).norm.integrable_sq
    have hint_rhs : Integrable (fun u : ℝ × ℝ ↦ B * ‖zakStripVec p f u.1 u.2‖ ^ 2)
        (zakStripMeasure p) := (integrable_zakStripVec_norm_sq hp f).const_mul B
    refine ⟨hHS.summable, ?_, ?_⟩
    · rw [hHS.tsum_eq, norm_sq_eq_integral_zakStripVec hp f, ← integral_const_mul]
      exact integral_mono_ae hint_lhs hint_mid (hAB_ae.mono fun u hu ↦ by
        simpa only [tsum_fintype] using
          ((InnerProductSpace.isHilbertFrame_iff.mp hu).2.2 (zakStripVec p f u.1 u.2)).2.1)
    · rw [hHS.tsum_eq, norm_sq_eq_integral_zakStripVec hp f, ← integral_const_mul]
      exact integral_mono_ae hint_mid hint_rhs (hAB_ae.mono fun u hu ↦ by
        simpa only [tsum_fintype] using
          ((InnerProductSpace.isHilbertFrame_iff.mp hu).2.2 (zakStripVec p f u.1 u.2)).2.2)

/-- Exact `L²` Zibulski–Zeevi frame characterization on `unitSquareMeasure`: for arbitrary
`g : Lp ℂ 2 (volume : Measure ℝ)` and positive `p, q`, `gaborSystemLp g (p / q) 1` is an
`(A, B)`-Hilbert frame if and only if `zibulskiZeeviColsLp g p q u.1 u.2` is an `(A, B)`-Hilbert
frame `unitSquareMeasure`-a.e. -/
theorem isHilbertFrame_gaborSystemLp_rat_one_iff_ae_unitSquare
    (g : Lp ℂ 2 (volume : Measure ℝ)) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g ((p : ℝ) / q) 1) A B ↔
      ∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q u.1 u.2) A B :=
  (isHilbertFrame_gaborSystemLp_rat_one_iff_ae_zibulskiZeeviColsLp g hp hq A B).trans
    (ae_isHilbertFrame_zibulskiZeeviColsLp_unitSquare_iff_strip g hp q A B).symm

/-- Existence-of-bounds form of the `L²` Zibulski–Zeevi frame characterization at `(p / q, 1)`. -/
theorem isGaborFrameLp_rat_one_iff_exists_ae (g : Lp ℂ 2 (volume : Measure ℝ))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    IsGaborFrameLp g ((p : ℝ) / q) 1 ↔
      ∃ A B : ℝ, ∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColsLp g p q u.1 u.2) A B := by
  simp only [isGaborFrameLp_iff]
  exact exists₂_congr fun A B ↦ isHilbertFrame_gaborSystemLp_rat_one_iff_ae_unitSquare g hp hq A B

private lemma dilateLinearIsometryEquiv_gaborSystemLp_inv {β : ℝ} (hβ : 0 < β)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (α : ℝ) :
    (fun km ↦ Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne')
        (gaborSystemLp g α β km)) =
      gaborSystemLp (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g)
        (α * β) 1 := by
  funext ⟨k, m⟩
  simp only [gaborSystemLp_apply,
    dilateLinearIsometryEquiv_timeFreqShiftLp (one_div_ne_zero hβ.ne')]
  rw [show α * (k : ℝ) / (1 / β) = α * β * (k : ℝ) by field_simp [hβ.ne'],
    show 1 / β * (β * (m : ℝ)) = 1 * (m : ℝ) by field_simp [hβ.ne']]

/-- General rational-density `L²` Zibulski–Zeevi Bessel characterization: if `0 < β`, `0 < p`,
`0 < q`, and `α * β = p / q`, then `gaborSystemLp g α β` is a `B`-Bessel family in `L²(ℝ, ℂ)` if
and only if `zibulskiZeeviColsLp (D_{1/β} g) p q u.1 u.2` is a `B`-Bessel family
`unitSquareMeasure`-almost everywhere. -/
theorem isBesselFamily_gaborSystemLp_of_mul_eq_rat_iff_ae (g : Lp ℂ 2 (volume : Measure ℝ))
    {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : α * β = (p : ℝ) / q)
    (B : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) B ↔
      ∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsBesselFamily ℂ
          (zibulskiZeeviColsLp
            (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g) p q u.1 u.2)
          B := by
  rw [← InnerProductSpace.isBesselFamily_map_linearIsometryEquiv_iff
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne')),
    dilateLinearIsometryEquiv_gaborSystemLp_inv hβ, hab]
  exact isBesselFamily_gaborSystemLp_rat_one_iff_ae_unitSquare _ hp hq B

/-- General rational-density `L²` Zibulski–Zeevi frame characterization (exact `(A, B)` bounds):
if `0 < β`, `0 < p`, `0 < q`, and `α * β = p / q`, then `gaborSystemLp g α β` is an `(A, B)`-Hilbert
frame in `L²(ℝ, ℂ)` if and only if `zibulskiZeeviColsLp (D_{1/β} g) p q u.1 u.2` is an
`(A, B)`-Hilbert frame `unitSquareMeasure`-almost everywhere. -/
theorem isHilbertFrame_gaborSystemLp_of_mul_eq_rat_iff_ae (g : Lp ℂ 2 (volume : Measure ℝ))
    {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : α * β = (p : ℝ) / q)
    (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B ↔
      ∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ
          (zibulskiZeeviColsLp
            (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g) p q u.1 u.2)
          A B := by
  rw [← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne')),
    dilateLinearIsometryEquiv_gaborSystemLp_inv hβ, hab]
  exact isHilbertFrame_gaborSystemLp_rat_one_iff_ae_unitSquare _ hp hq A B

/-- General rational-density `L²` Zibulski–Zeevi frame characterization (`IsGaborFrameLp`): for
arbitrary `g : Lp ℂ 2 (volume : Measure ℝ)`, `0 < β`, `0 < p`, `0 < q`, and `α * β = p / q`,
`IsGaborFrameLp g α β` holds if and only if there exist `A, B : ℝ` such that
`zibulskiZeeviColsLp (D_{1/β} g) p q u.1 u.2` is an `(A, B)`-frame `unitSquareMeasure`-a.e. -/
theorem isGaborFrameLp_of_mul_eq_rat_iff_exists_ae (g : Lp ℂ 2 (volume : Measure ℝ))
    {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : α * β = (p : ℝ) / q) :
    IsGaborFrameLp g α β ↔
      ∃ A B : ℝ, ∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ
          (zibulskiZeeviColsLp
            (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g) p q u.1 u.2)
          A B := by
  simp only [isGaborFrameLp_iff]
  exact exists₂_congr fun A B ↦ isHilbertFrame_gaborSystemLp_of_mul_eq_rat_iff_ae g hβ hp hq hab A B

/-- General rational-density `L²` Zibulski–Zeevi frame characterization for functions `g : ℝ → ℂ`:
`IsGaborFrame g α β` holds if and only if `g ∈ L²(ℝ, ℂ)` and for some `0 < A ≤ B`,
`zibulskiZeeviColsLp (D_{1/β} (hg.toLp g)) p q u.1 u.2` is an `(A, B)`-frame
`unitSquareMeasure`-almost everywhere. -/
theorem isGaborFrame_of_mul_eq_rat_iff_exists_ae {g : ℝ → ℂ} {α β : ℝ} (hβ : 0 < β)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : α * β = (p : ℝ) / q) :
    IsGaborFrame g α β ↔
      ∃ hg : MemLp g 2 volume, ∃ A B : ℝ, ∀ᵐ u ∂unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ
          (zibulskiZeeviColsLp
            (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') (hg.toLp g))
            p q u.1 u.2)
          A B := by
  rw [isGaborFrame_iff]
  exact exists_congr fun hg ↦ isGaborFrameLp_of_mul_eq_rat_iff_exists_ae (hg.toLp g) hβ hp hq hab

/-- Density necessity (`L²` version, unit frequency step): for **every** `g : Lp ℂ 2 volume`, if
`0 < q < p` (so `p / q > 1`), then `gaborSystemLp g (p / q) 1` is not a Gabor frame. -/
theorem not_isGaborFrameLp_rat_one_of_lt (g : Lp ℂ 2 (volume : Measure ℝ))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hlt : q < p) :
    ¬ IsGaborFrameLp g ((p : ℝ) / q) 1 := by
  intro hf
  obtain ⟨A, B, hframe⟩ := (isGaborFrameLp_rat_one_iff_exists_ae g hp hq).mp hf
  have := neBot_ae_unitSquareMeasure
  obtain ⟨u, hu⟩ := hframe.exists
  have hrank : (zibulskiZeeviMatrixLp g p q u.1 u.2).rank = p :=
    (isHilbertFrame_zibulskiZeeviColsLp_iff_rank g hp q u.1 u.2).mp ⟨A, B, hu⟩
  have hle : (zibulskiZeeviMatrixLp g p q u.1 u.2).rank ≤ q := Matrix.rank_le_height _
  omega

/-- Density necessity (`L²` version, general rational lattice): for **every**
`g : Lp ℂ 2 (volume : Measure ℝ)`, if `0 < β`, `0 < q < p`, and `α * β = p / q > 1`, then
`IsGaborFrameLp g α β` fails. -/
theorem not_isGaborFrameLp_of_mul_eq_rat_of_lt (g : Lp ℂ 2 (volume : Measure ℝ))
    {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hlt : q < p)
    (hab : α * β = (p : ℝ) / q) :
    ¬ IsGaborFrameLp g α β := by
  intro hf
  obtain ⟨A, B, hframe⟩ := (isGaborFrameLp_of_mul_eq_rat_iff_exists_ae g hβ hp hq hab).mp hf
  have := neBot_ae_unitSquareMeasure
  obtain ⟨u, hu⟩ := hframe.exists
  have hrank : (zibulskiZeeviMatrixLp
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g)
      p q u.1 u.2).rank = p :=
    (isHilbertFrame_zibulskiZeeviColsLp_iff_rank _ hp q u.1 u.2).mp ⟨A, B, hu⟩
  have hle : (zibulskiZeeviMatrixLp
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / β) (one_div_ne_zero hβ.ne') g)
      p q u.1 u.2).rank ≤ q :=
    Matrix.rank_le_height _
  omega

/-- Density necessity for arbitrary functions `g : ℝ → ℂ` at `(p / q, 1)` with `q < p`. -/
theorem not_isGaborFrame_rat_one_of_q_lt_p (g : ℝ → ℂ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hlt : q < p) : ¬ IsGaborFrame g ((p : ℝ) / q) 1 := by
  intro h; obtain ⟨hg, hf⟩ := isGaborFrame_iff.mp h
  exact not_isGaborFrameLp_rat_one_of_lt (hg.toLp g) hp hq hlt hf

/-- Density necessity for arbitrary functions `g : ℝ → ℂ` at general rational density
`α * β = p / q > 1` (`0 < β`, `0 < q < p`). -/
theorem not_isGaborFrame_of_mul_eq_rat_of_q_lt_p (g : ℝ → ℂ) {α β : ℝ} (hβ : 0 < β)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hlt : q < p) (hab : α * β = (p : ℝ) / q) :
    ¬ IsGaborFrame g α β := by
  intro h; obtain ⟨hg, hf⟩ := isGaborFrame_iff.mp h
  exact not_isGaborFrameLp_of_mul_eq_rat_of_lt (hg.toLp g) hβ hp hq hlt hab hf

/-! ### 5. Non-Wiener `L²` witnesses -/

/-- Canonical non-Wiener `L²` sinc-type window `g(x) = 𝓕 (1_{[0, 1)})(x)`. -/
def sincBoxWindow : ℝ → ℂ := 𝓕 (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))

private lemma integrable_indicator_Ico_one :
    Integrable (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) volume :=
  (integrableOn_const (C := (1 : ℂ))
    (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ico

/-- Positive `L²` membership of `sincBoxWindow`. -/
theorem sincBoxWindow_memLp_two : MemLp sincBoxWindow 2 volume :=
  integrable_indicator_Ico_one.memLp_fourier_two memWienerShiftSpace_indicator_Ico.memLp_two

private lemma sincBoxWindow_eq_of_ne (x : ℝ) (hx : x ≠ 0) :
    sincBoxWindow x =
      (1 - Complex.exp (-2 * Real.pi * Complex.I * x)) / (2 * Real.pi * Complex.I * x) := by
  rw [sincBoxWindow, Real.fourier_eq']
  simp only [Set.indicator_apply, Set.mem_Ico, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have heq : (fun v : ℝ ↦ Complex.exp (((-(2 * Real.pi * (x * v)) : ℝ) : ℂ) * Complex.I) *
        if 0 ≤ v ∧ v < 1 then (1 : ℂ) else 0) =
      (Set.Ico (0 : ℝ) 1).indicator
        (fun v : ℝ ↦ Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (v : ℂ))) := by
    funext v
    by_cases hv : v ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hv]; simp only [hv.1, hv.2, and_self, ↓reduceIte, mul_one]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hv]; simp only [Set.mem_Ico] at hv
      simp [hv]
  rw [show (∫ v : ℝ, Complex.exp (((-2 * Real.pi * (x * v) : ℝ) : ℂ) * Complex.I) *
        if 0 ≤ v ∧ v < 1 then (1 : ℂ) else 0) =
      ∫ v : ℝ, (Set.Ico (0 : ℝ) 1).indicator
        (fun v : ℝ ↦ Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (v : ℂ))) v by
      congr 1; convert heq using 1; funext v
      rw [show (-2 * Real.pi * (x * v)) = -(2 * Real.pi * (x * v)) by ring]]
  rw [integral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hc : (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hx]
  rw [integral_exp_mul_complex hc, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
    Complex.exp_zero]
  field_simp [hc]; ring

/-- Negative witness: `sincBoxWindow` decays only as `O(1 / |x|)` and does **not** lie in the
Wiener shift space `W(L∞, ℓ¹)`. -/
theorem not_memWienerShiftSpace_sincBoxWindow : ¬ MemWienerShiftSpace sincBoxWindow := by
  intro hg
  have hsum := hg.summable_norm_shift (1 / 2 : ℝ)
  have hpos_sum : Summable (fun n : ℕ ↦ ‖sincBoxWindow ((1 / 2 : ℝ) - ((n : ℤ) : ℝ))‖) :=
    hsum.comp_injective Int.ofNat_injective
  have hdiv : ¬ Summable (fun n : ℕ ↦ (1 / (Real.pi : ℝ)) * (1 / ((n : ℝ) + 1))) := by
    intro hs
    have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
      simpa [inv_mul_cancel_left₀ (one_div_ne_zero Real.pi_ne_zero)] using hs.mul_left Real.pi
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa only [Nat.cast_add, Nat.cast_one] using h1))
  refine hdiv (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hpos_sum)
  have hx_ne : (1 / 2 : ℝ) - ((n : ℤ) : ℝ) ≠ 0 := by
    intro h0; have : (1 / 2 : ℝ) = (n : ℝ) := sub_eq_zero.mp h0
    have hlt : (n : ℕ) < 1 := by exact_mod_cast (by linarith : ((n : ℕ) : ℝ) < 1)
    interval_cases n; norm_num at this
  rw [sincBoxWindow_eq_of_ne _ hx_ne]
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) - (n : ℝ) : ℝ) : ℂ)) =
      -1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) - (n : ℝ) : ℝ) : ℂ) =
        -(Real.pi * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hnum : 1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (((1 / 2 : ℝ) - ((n : ℤ) : ℝ) : ℝ) : ℂ)) = 2 := by
    rw [show (((1 / 2 : ℝ) - ((n : ℤ) : ℝ) : ℝ) : ℂ) =
      (((1 / 2 : ℝ) - (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, hexp]
    norm_num
  have hnorm_eq : ‖(1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((((1 / 2 : ℝ) - ((n : ℤ) : ℝ) : ℝ) : ℂ)))) /
      (2 * (Real.pi : ℂ) * Complex.I * ((((1 / 2 : ℝ) - ((n : ℤ) : ℝ) : ℝ) : ℂ)))‖ =
      (1 / Real.pi) * (1 / |(1 / 2 : ℝ) - ((n : ℤ) : ℝ)|) := by
    rw [hnum, norm_div, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    field_simp [Real.pi_ne_zero]
  have hnorm_eq' : ‖(1 - Complex.exp (-2 * Real.pi * Complex.I *
        (((1 / 2 : ℝ) - ((n : ℤ) : ℝ) : ℝ) : ℂ))) /
      (2 * Real.pi * Complex.I * (((1 / 2 : ℝ) - ((n : ℤ) : ℝ) : ℝ) : ℂ))‖ =
      (1 / Real.pi) * (1 / |(1 / 2 : ℝ) - ((n : ℤ) : ℝ)|) := by
    convert hnorm_eq using 2
  rw [hnorm_eq']
  have habs : |(1 / 2 : ℝ) - ((n : ℤ) : ℝ)| ≤ (n : ℝ) + 1 := by
    rw [Int.cast_natCast, abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (abs_pos.mpr hx_ne) habs)
    (one_div_nonneg.mpr Real.pi_pos.le)

/-- Positive non-Wiener `L²` frame witness at critical density `(1, 1)`: `sincBoxWindow` generates
a Gabor frame at `(1, 1)` (by Fourier duality with `1_{[0, 1)}`) even though
`sincBoxWindow ∉ W(L∞, ℓ¹)`. -/
theorem isGaborFrame_sincBoxWindow_one_one : IsGaborFrame sincBoxWindow 1 1 :=
  (isGaborFrame_fourier_iff integrable_indicator_Ico_one
    memWienerShiftSpace_indicator_Ico.memLp_two 1 1).mp isGaborFrame_indicator_Ico_one_one

/-- Negative non-Wiener `L²` density-necessity witness: `sincBoxWindow` cannot generate a Gabor
frame at `(2, 1)` by the `L²` Zibulski–Zeevi density necessity theorem
`not_isGaborFrame_rat_one_of_q_lt_p`. -/
theorem not_isGaborFrame_sincBoxWindow_two_one : ¬ IsGaborFrame sincBoxWindow 2 1 := by
  simpa only [show ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 by norm_num] using
    not_isGaborFrame_rat_one_of_q_lt_p sincBoxWindow (p := 2) (q := 1)
      (by omega) (by omega) (by omega)

end Gabor
