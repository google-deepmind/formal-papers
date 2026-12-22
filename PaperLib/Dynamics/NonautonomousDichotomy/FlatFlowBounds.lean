module

public import PaperLib.Dynamics.NonautonomousDichotomy.FlatCutoffFlow

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Anchored Picard Derivative Bounds for Mild Carathéodory Flows

This module establishes the foundational differentiation-under-the-integral lemmas, measurability of
Faà di Bruno compositions, and uniform-in-iterate exponential derivative growth bounds for the
anchored parameter-dependent Picard operator `anchoredParamPicard`, which are used in
`PaperLib.Dynamics.NonautonomousDichotomy.FlatFlowSmooth` to prove spatial $C^m$ regularity and
exponential derivative growth bounds for mild Carathéodory flows:

- `flatConj_aestronglyMeasurable_iteratedFDeriv_comp`,
  `flatConj_hasFTaylorSeriesUpToOn_intervalIntegral`: Carathéodory measurability and iterated
  differentiation under interval integrals;
- `anchoredParamPicard_iterate_smooth`, `anchoredParamPicard_flow_iter_rep`: smoothness,
  continuity, and integral representation for derivatives of anchored Picard iterates;
- `anchoredParamPicard_flow_iteratedFDeriv_bound`: uniform-in-iterate exponential derivative
  bounds $\|D_z^j U_n(\tau, t) z\| \le C_j e^{j (a + K + 1) |\tau - t|}$ ($1 \le j \le m$).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval NNReal Pointwise Topology

namespace Dynamics

section FlowBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinatewise `AEStronglyMeasurable` criterion for finite `Pi` types. -/
private lemma flatConj_aestronglyMeasurable_pi {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Finite ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    {g : α → ∀ i, G i} (hg : ∀ i, AEStronglyMeasurable (fun a ↦ g a i) μ) :
    AEStronglyMeasurable g μ := by
  classical
  cases nonempty_fintype ι
  have hsum : g = fun a ↦ ∑ i, Pi.single i (g a i) := by ext a i; simp
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa using continuous_id'
      · simpa [Pi.single_eq_of_ne h] using continuous_const).comp_aestronglyMeasurable (hg i)

/-- If `p : OrderedFinpartition j` has `p.length = 1`, then `p.partSize 0 = j` and the only factor
in `∏ i, f (p.partSize i)` is `f j`. -/
lemma orderedFinpartition_prod_of_length_eq_one {j : ℕ} {p : OrderedFinpartition j}
    (hlen : p.length = 1) (f : ℕ → ℝ) :
    ∏ i : Fin p.length, f (p.partSize i) = f j := by
  have hsum := p.sum_partSize
  rcases p with ⟨len, psize, hpos, emb, hmono, hp_mono, hdisj, hcov⟩
  dsimp only at hlen hsum ⊢
  subst hlen
  rw [Fin.sum_univ_one] at hsum
  rw [Fin.prod_univ_one, hsum]

/-- Exponential integral bound `|∫ q in t..r, exp (-μ * |r - q|)| ≤ 1 / μ` for `0 < μ`. -/
lemma flatConj_abs_integral_exp_neg_mul_abs_le {μ : ℝ} (hμ : 0 < μ) (t r : ℝ) :
    |∫ q in t..r, Real.exp (-μ * |r - q|)| ≤ 1 / μ := by
  rcases le_total t r with htr | hrt
  · have hnn : 0 ≤ ∫ q in t..r, Real.exp (-μ * |r - q|) :=
      intervalIntegral.integral_nonneg htr fun _ _ ↦ (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    have hcongr : ∫ q in t..r, Real.exp (-μ * |r - q|) =
        ∫ q in t..r, Real.exp (μ * q - μ * r) := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le htr] at hq
      rw [abs_of_nonneg (sub_nonneg.mpr hq.2)]
      congr 1; ring
    rw [hcongr, intervalIntegral.integral_comp_mul_sub Real.exp hμ.ne' (μ * r), integral_exp,
      sub_self, Real.exp_zero, smul_eq_mul, inv_mul_le_iff₀ hμ, mul_one_div_cancel hμ.ne']
    linarith [Real.exp_pos (μ * t - μ * r)]
  · have hsym : ∫ q in t..r, Real.exp (-μ * |r - q|) =
        - ∫ q in r..t, Real.exp (-μ * |r - q|) := intervalIntegral.integral_symm r t
    have hnn : 0 ≤ ∫ q in r..t, Real.exp (-μ * |r - q|) :=
      intervalIntegral.integral_nonneg hrt fun _ _ ↦ (Real.exp_pos _).le
    rw [hsym, abs_neg, abs_of_nonneg hnn]
    have hcongr : ∫ q in r..t, Real.exp (-μ * |r - q|) =
        ∫ q in r..t, Real.exp (μ * r - μ * q) := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hrt] at hq
      rw [abs_of_nonpos (sub_nonpos.mpr hq.1), neg_sub]
      congr 1; ring
    rw [hcongr, intervalIntegral.integral_comp_sub_mul Real.exp hμ.ne' (μ * r), integral_exp,
      sub_self, Real.exp_zero, smul_eq_mul, inv_mul_le_iff₀ hμ, mul_one_div_cancel hμ.ne']
    linarith [Real.exp_pos (μ * r - μ * t)]

omit [FiniteDimensional ℝ E] in
private lemma flatConj_iteratedFDeriv_id_eq_zero_of_two_le {j : ℕ} (hj : 2 ≤ j) (z : E) :
    iteratedFDeriv ℝ j (fun y : E ↦ y) z = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, comp_apply,
    show (fun y : E ↦ fderiv ℝ (fun w : E ↦ w) y) = fun _ ↦ ContinuousLinearMap.id ℝ E from
      funext fun _ ↦ fderiv_fun_id,
    iteratedFDeriv_succ_const, Pi.zero_apply, map_zero]

omit [FiniteDimensional ℝ E] in
private lemma flatConj_norm_iteratedFDeriv_id_le_one {j : ℕ} (hj : 1 ≤ j) (z : E) :
    ‖iteratedFDeriv ℝ j (fun y : E ↦ y) z‖ ≤ 1 := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [norm_iteratedFDeriv_one, fderiv_fun_id]
    exact ContinuousLinearMap.norm_id_le
  · simp [flatConj_iteratedFDeriv_id_eq_zero_of_two_le hj2 z]

omit [FiniteDimensional ℝ E] in
private lemma flatConj_iteratedFDeriv_clm_eq_zero_of_two_le (L : E →L[ℝ] E) {j : ℕ} (hj : 2 ≤ j)
    (z : E) : iteratedFDeriv ℝ j L z = 0 := by
  have heq : (L : E → E) = L ∘ fun y : E ↦ y := rfl
  rw [heq, L.iteratedFDeriv_comp_left (contDiffAt_fun_id (n := (j : ℕ∞))) le_rfl,
    flatConj_iteratedFDeriv_id_eq_zero_of_two_le hj z]
  ext; simp

/-- Measurability of $r \mapsto D_z^j (x \mapsto F(r, u(r, x)))(z)$ when $F$ is $C^m$-Carathéodory
and $u(r, \cdot)$ is $C^m$ with continuous time slices of its iterated derivatives on $[c, d]$. -/
lemma flatConj_aestronglyMeasurable_iteratedFDeriv_comp {m : ℕ}
    {F : ℝ → E → E} (hF_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ F r y) volume)
    (hF_diff : ∀ᵐ r ∂volume, ContDiff ℝ (m : ℕ∞) (F r))
    {c d : ℝ} {u : ℝ → E → E}
    (hu_diff : ∀ r ∈ Icc c d, ContDiff ℝ (m : ℕ∞) (u r))
    (hu_cont : ∀ i ≤ m, ∀ z : E, ContinuousOn (fun r ↦ iteratedFDeriv ℝ i (u r) z) (Icc c d))
    {j : ℕ} (hj : j ≤ m) (z : E) :
    AEStronglyMeasurable
      (fun r ↦ iteratedFDeriv ℝ j (fun y ↦ F r (u r y)) z)
      (volume.restrict (Icc c d)) := by
  have hu0_meas : AEStronglyMeasurable (fun r ↦ u r z) (volume.restrict (Icc c d)) := by
    have h0 := hu_cont 0 (Nat.zero_le m) z
    have h0' : ContinuousOn (fun r ↦ u r z) (Icc c d) := by
      refine ((continuousMultilinearCurryFin0 ℝ E E).continuous.comp_continuousOn h0).congr ?_
      intro r _
      simp [iteratedFDeriv_zero_eq_comp]
    exact h0'.aestronglyMeasurable measurableSet_Icc
  have hF_k_meas : ∀ k ≤ m,
      AEStronglyMeasurable (fun r ↦ iteratedFDeriv ℝ k (F r) (u r z))
        (volume.restrict (Icc c d)) := fun k hk ↦ by
    refine AEStronglyMeasurable.apply_of_forall_of_continuousAt hu0_meas
      (fun y ↦ (aestronglyMeasurable_iteratedFDeriv_of_contDiff_ae hF_meas hF_diff hk y).restrict)
      ?_
    exact (ae_restrict_of_ae hF_diff).mono fun r hr ↦
      (hr.continuous_iteratedFDeriv (mod_cast hk)).continuousAt
  have hsum_meas : AEStronglyMeasurable
      (fun r ↦ (ftaylorSeries ℝ (F r) (u r z)).taylorComp (ftaylorSeries ℝ (u r) z) j)
      (volume.restrict (Icc c d)) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦ ?_
    let B := p.compAlongOrderedFinpartitionL ℝ E E E
    have hp_meas : AEStronglyMeasurable
        (fun r ↦ (iteratedFDeriv ℝ p.length (F r) (u r z),
          fun i ↦ iteratedFDeriv ℝ (p.partSize i) (u r) z))
        (volume.restrict (Icc c d)) :=
      (hF_k_meas p.length (p.length_le.trans hj)).prodMk
        (flatConj_aestronglyMeasurable_pi fun i ↦
          (hu_cont (p.partSize i) ((p.partSize_le i).trans hj) z).aestronglyMeasurable
            measurableSet_Icc)
    exact B.continuous_uncurry_of_multilinear.comp_aestronglyMeasurable hp_meas
  refine hsum_meas.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hF_diff] with r hr hr_mem
  exact (iteratedFDeriv_comp (hr.contDiffAt.of_le (mod_cast hj))
    ((hu_diff r hr_mem).contDiffAt.of_le (mod_cast hj)) le_rfl).symm

omit [FiniteDimensional ℝ E] in
/-- Iterated differentiation under an interval integral on an open set `s ⊆ E`: if `w q` is `C^m`
for a.e. `q ∈ Ι a b` and its derivatives up to order `m` are measurable and bounded on `s` by a
constant `B i` a.e. on `Ι a b`, then `z ↦ ∫ q in a..b, w q z` is `C^m` on `s` with iterated
derivatives given by `∫ q in a..b, iteratedFDeriv ℝ j (w q) z`. -/
lemma flatConj_hasFTaylorSeriesUpToOn_intervalIntegral {m : ℕ}
    {s : Set E} (hs : IsOpen s) {a b : ℝ} {w : ℝ → E → E}
    (hw_diff : ∀ᵐ q ∂volume.restrict (Ι a b), ContDiff ℝ (m : ℕ∞) (w q))
    (hw_meas : ∀ z ∈ s, ∀ i ≤ m,
      AEStronglyMeasurable (fun q ↦ iteratedFDeriv ℝ i (w q) z) (volume.restrict (Ι a b)))
    {B : ℕ → ℝ} (hw_bd : ∀ᵐ q ∂volume.restrict (Ι a b), ∀ z ∈ s, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (w q) z‖ ≤ B i) :
    HasFTaylorSeriesUpToOn (m : ℕ∞) (fun z ↦ ∫ q in a..b, w q z)
      (fun z i ↦ ∫ q in a..b, iteratedFDeriv ℝ i (w q) z) s := by
  have : IsFiniteMeasure (volume.restrict (Ι a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
  have hint_const : ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
      Integrable (fun _ : ℝ ↦ B i) (volume.restrict (Ι a b)) :=
    fun i _ ↦ integrable_const (B i)
  have hw_meas' : ∀ x ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
      AEStronglyMeasurable (fun q ↦ ftaylorSeries ℝ (w q) x i) (volume.restrict (Ι a b)) :=
    fun x hx i hi ↦ hw_meas x hx i (by exact_mod_cast hi)
  have hw_bd' : ∀ᵐ q ∂volume.restrict (Ι a b), ∀ x ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
      ‖ftaylorSeries ℝ (w q) x i‖ ≤ B i :=
    hw_bd.mono fun q hq x hx i hi ↦ hq x hx i (by exact_mod_cast hi)
  have hser := hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (n := (m : ℕ∞))
    (F := fun z q ↦ w q z) (p := fun z q ↦ ftaylorSeries ℝ (w q) z)
    (bound := fun i _ ↦ B i) hs hw_meas' hw_bd' hint_const
    (hw_diff.mono fun q hq ↦ (hq.contDiffOn (s := s)).ftaylorSeriesWithin hs.uniqueDiffOn
      |>.congr_series fun i _ z hz ↦ iteratedFDerivWithin_of_isOpen i hs hz)
  set sg : ℝ := if a ≤ b then 1 else -1
  have hsmul := hser.const_smul sg
  refine (hsmul.congr fun z _ ↦ ?_).congr_series fun i _ z _ ↦ ?_
  · simp [intervalIntegral.intervalIntegral_eq_integral_uIoc, sg]
  · simp [intervalIntegral.intervalIntegral_eq_integral_uIoc, sg, ftaylorSeries]

omit [FiniteDimensional ℝ E] in
/-- Anchored parameter-dependent Picard operator anchored at `t`:
`P u r z = z + ∫ q in t..r, T t q (g q (T q t (u q z)))`. -/
@[expose]
noncomputable def anchoredParamPicard
    (T : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E → E) (t : ℝ) (u : ℝ → E → E) (r : ℝ) (z : E) : E :=
  z + ∫ q in t..r, T t q (g q (T q t (u q z)))

omit [FiniteDimensional ℝ E] in
lemma anchoredParamPicard_def
    (T : ℝ → ℝ → E →L[ℝ] E) (g : ℝ → E → E) (t : ℝ) (u : ℝ → E → E) (r : ℝ) (z : E) :
    anchoredParamPicard T g t u r z = z + ∫ q in t..r, T t q (g q (T q t (u q z))) :=
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Unordered closed interval `uIcc t r` lies inside `Icc c d` when `t, r ∈ Icc c d`. -/
lemma flatConj_uIcc_subset_Icc {c d t r : ℝ} (hcd : c ≤ d) (ht : t ∈ Icc c d)
    (hr : r ∈ Icc c d) : uIcc t r ⊆ Icc c d := by
  have ht_u : t ∈ uIcc c d := by rwa [uIcc_of_le hcd]
  have hr_u : r ∈ uIcc c d := by rwa [uIcc_of_le hcd]
  simpa only [uIcc_of_le hcd] using uIcc_subset_uIcc ht_u hr_u

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Unordered half-open interval `Ι t r` lies inside `Icc c d` when `t, r ∈ Icc c d`. -/
lemma flatConj_uIoc_subset_Icc {c d t r : ℝ} (hcd : c ≤ d) (ht : t ∈ Icc c d)
    (hr : r ∈ Icc c d) : Ι t r ⊆ Icc c d :=
  uIoc_subset_uIcc.trans (flatConj_uIcc_subset_Icc hcd ht hr)

/-- Induction on the Picard iterate index `n`: for `1 ≤ m`, each iterate `u_n` of
`anchoredParamPicard` starting from `u_0 r z = z` has `C^m` spatial slices on `[c, d]`, continuous
time slices of all spatial derivatives up to order `m`, uniform derivative bounds on `[c, d]`, and
differentiated integral representation. -/
lemma anchoredParamPicard_iterate_smooth {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {m : ℕ} (hm1 : 1 ≤ m) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_diff : ∀ᵐ r ∂volume, ContDiff ℝ (m : ℕ∞) (g r))
    {M₀ M_g L : ℝ} (hMg : 0 ≤ M_g) (hL : 0 ≤ L)
    (hg_bd0 : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_bd : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m → ∀ y : E, ‖iteratedFDeriv ℝ j (g r) y‖ ≤ M_g)
    {c d t : ℝ} (hcd : c ≤ d) (ht : t ∈ Icc c d) (n : ℕ) :
    let u := (anchoredParamPicard T g t)^[n] (fun _ z ↦ z)
    let u_next := (anchoredParamPicard T g t)^[n + 1] (fun _ z ↦ z)
    (∀ r ∈ Icc c d, ContDiff ℝ (m : ℕ∞) (u r)) ∧
    (∀ j ≤ m, ∀ z : E, ContinuousOn (fun r ↦ iteratedFDeriv ℝ j (u r) z) (Icc c d)) ∧
    (∀ j, 1 ≤ j → j ≤ m → ∃ B : ℝ, 0 ≤ B ∧
      ∀ r ∈ Icc c d, ∀ z : E, ‖iteratedFDeriv ℝ j (u r) z‖ ≤ B) ∧
    (∀ r ∈ Icc c d, ∀ j ≤ m, ∀ z : E,
      IntervalIntegrable
        (fun q ↦ iteratedFDeriv ℝ j (fun y ↦ T t q (g q (T q t (u q y)))) z) volume t r ∧
      iteratedFDeriv ℝ j (u_next r) z =
        iteratedFDeriv ℝ j (fun y : E ↦ y) z +
          ∫ q in t..r, iteratedFDeriv ℝ j (fun y ↦ T t q (g q (T q t (u q y)))) z) := by
  let F : ℝ → E → E := fun r y ↦ T t r (g r (T r t y))
  have hTt_cont : Continuous (fun r ↦ T t r) := flatConj_continuous_evol_snd hT t
  have hTr_cont : Continuous (fun r ↦ T r t) := flatConj_continuous_evol_fst hT t
  have hF_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ F r y) volume := fun y ↦
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      hTt_cont.aestronglyMeasurable
      ((hTr_cont.clm_apply continuous_const).aestronglyMeasurable.apply_of_forall_of_continuousAt
        hg_meas (hg_diff.mono fun _ hr ↦ hr.continuous.continuousAt))
  have hF_diff : ∀ᵐ r ∂volume, ContDiff ℝ (m : ℕ∞) (F r) := by
    filter_upwards [hg_diff] with r hr
    exact (T t r).contDiff.comp (hr.comp (T r t).contDiff)
  set MT : ℝ := K * Real.exp (a * (d - c))
  have hMT_nn : 0 ≤ MT := by positivity
  have hT_le : ∀ r ∈ Icc c d, ‖T t r‖ ≤ MT ∧ ‖T r t‖ ≤ MT := fun r hr ↦ by
    have htr : |t - r| ≤ d - c :=
      abs_sub_le_iff.mpr ⟨by linarith [ht.2, hr.1], by linarith [ht.1, hr.2]⟩
    have hrt : |r - t| ≤ d - c := by rwa [abs_sub_comm]
    exact ⟨(hbound t r).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htr ha)) hK),
      (hbound r t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrt ha)) hK)⟩
  have hF_bd0 : ∀ᵐ r ∂volume, r ∈ Icc c d → ∀ y : E,
      ‖F r y‖ ≤ MT * (M₀ + L * (MT * ‖y‖)) := by
    filter_upwards [hg_bd0] with r hr0 hr_mem y
    calc ‖T t r (g r (T r t y))‖
        ≤ ‖T t r‖ * ‖g r (T r t y)‖ := (T t r).le_opNorm _
      _ ≤ MT * (M₀ + L * ‖T r t y‖) :=
          mul_le_mul (hT_le r hr_mem).1 (hr0 _) (norm_nonneg _) hMT_nn
      _ ≤ MT * (M₀ + L * (MT * ‖y‖)) := by
          gcongr
          exact ((T r t).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right (hT_le r hr_mem).2 (norm_nonneg y))
  have hF_bd : ∀ᵐ r ∂volume, r ∈ Icc c d → ∀ j, 1 ≤ j → j ≤ m → ∀ y : E,
      ‖iteratedFDeriv ℝ j (F r) y‖ ≤ MT * (M_g * max 1 MT ^ j) := by
    filter_upwards [hg_diff, hg_bd] with r hr_diff hr_bd hr_mem j hj1 hjm y
    have h1 : iteratedFDeriv ℝ j (F r) y =
        (T t r).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun w ↦ g r (T r t w)) y) :=
      (T t r).iteratedFDeriv_comp_left
        ((hr_diff.comp (T r t).contDiff).contDiffAt) (mod_cast hjm)
    have h2 : iteratedFDeriv ℝ j (fun w ↦ g r (T r t w)) y =
        (iteratedFDeriv ℝ j (g r) (T r t y)).compContinuousLinearMap (fun _ ↦ T r t) :=
      (T r t).iteratedFDeriv_comp_right hr_diff y (mod_cast hjm)
    rw [h1, h2]
    calc ‖(T t r).compContinuousMultilinearMap
            ((iteratedFDeriv ℝ j (g r) (T r t y)).compContinuousLinearMap fun _ ↦ T r t)‖
        ≤ ‖T t r‖ *
            ‖(iteratedFDeriv ℝ j (g r) (T r t y)).compContinuousLinearMap fun _ ↦ T r t‖ :=
          (T t r).norm_compContinuousMultilinearMap_le _
      _ ≤ MT * (‖iteratedFDeriv ℝ j (g r) (T r t y)‖ * ∏ _i : Fin j, ‖T r t‖) :=
          mul_le_mul (hT_le r hr_mem).1
            (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _) hMT_nn
      _ ≤ MT * (M_g * ∏ _i : Fin j, max 1 MT) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hr_bd j hj1 hjm _) ?_
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hMg) hMT_nn
          gcongr with _
          exact (hT_le r hr_mem).2.trans (le_max_right _ _)
      _ = MT * (M_g * max 1 MT ^ j) := by simp
  have h_step : ∀ (u : ℝ → E → E),
      (∀ r ∈ Icc c d, ContDiff ℝ (m : ℕ∞) (u r)) →
      (∀ j ≤ m, ∀ z : E, ContinuousOn (fun r ↦ iteratedFDeriv ℝ j (u r) z) (Icc c d)) →
      (∀ j, 1 ≤ j → j ≤ m → ∃ B : ℝ, 0 ≤ B ∧
        ∀ r ∈ Icc c d, ∀ z : E, ‖iteratedFDeriv ℝ j (u r) z‖ ≤ B) →
      (∀ r ∈ Icc c d, ContDiff ℝ (m : ℕ∞) (anchoredParamPicard T g t u r)) ∧
      (∀ j ≤ m, ∀ z : E, ContinuousOn
        (fun r ↦ iteratedFDeriv ℝ j (anchoredParamPicard T g t u r) z) (Icc c d)) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Icc c d, ∀ z : E,
        ‖iteratedFDeriv ℝ j (anchoredParamPicard T g t u r) z‖ ≤ B) ∧
      (∀ r ∈ Icc c d, ∀ j ≤ m, ∀ z : E,
        IntervalIntegrable (fun q ↦ iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z) volume t r ∧
        iteratedFDeriv ℝ j (anchoredParamPicard T g t u r) z =
          iteratedFDeriv ℝ j (fun y : E ↦ y) z +
            ∫ q in t..r, iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z) := by
    intro u hu_diff hu_cont hu_bd
    choose B hB_nn hB using fun j : Fin m ↦
      hu_bd (j.val + 1) (Nat.succ_pos _) j.is_lt
    set Bmax : ℝ := ∑ j : Fin m, B j
    have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun j _ ↦ hB_nn j
    have hu_bd_all : ∀ k, 1 ≤ k → k ≤ m → ∀ r ∈ Icc c d, ∀ z : E,
        ‖iteratedFDeriv ℝ k (u r) z‖ ≤ Bmax := fun k hk1 hkm r hr z ↦ by
      let idx : Fin m := ⟨k - 1, by omega⟩
      have hidx : idx.val + 1 = k := by dsimp [idx]; omega
      have hle : B idx ≤ Bmax :=
        Finset.single_le_sum (fun j _ ↦ hB_nn j) (Finset.mem_univ idx)
      exact (hidx ▸ hB idx r hr z).trans hle
    have hu0_cont : ∀ z : E, ContinuousOn (fun r ↦ u r z) (Icc c d) := fun z ↦ by
      have h0 := hu_cont 0 (Nat.zero_le m) z
      refine ((continuousMultilinearCurryFin0 ℝ E E).continuous.comp_continuousOn h0).congr ?_
      intro r _
      simp [iteratedFDeriv_zero_eq_comp]
    set C_comp : ℕ → ℝ := fun k ↦
      max 1 Bmax ^ k * ∑ p : OrderedFinpartition k, MT * (M_g * max 1 MT ^ p.length)
    have hC_comp_nn : ∀ k, 0 ≤ C_comp k := fun k ↦ by
      dsimp only [C_comp]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left 1 Bmax)) _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hcomp_bd_pos : ∀ k, 1 ≤ k → k ≤ m →
        ∀ᵐ r ∂volume, r ∈ Icc c d → ∀ z : E,
          ‖iteratedFDeriv ℝ k (fun y ↦ F r (u r y)) z‖ ≤ C_comp k := by
      intro k hk1 hkm
      filter_upwards [hg_diff, hF_bd] with r hr_diff hr_Fbd hr_mem z
      have hF_at : ContDiffAt ℝ k (F r) (u r z) :=
        ((T t r).contDiff.comp (hr_diff.comp (T r t).contDiff)).contDiffAt.of_le (mod_cast hkm)
      have hu_at : ContDiffAt ℝ k (u r) z :=
        (hu_diff r hr_mem).contDiffAt.of_le (mod_cast hkm)
      refine (ContDiffAt.norm_iteratedFDeriv_comp_le_sum hF_at hu_at
        (fun i hi1 hik ↦ hu_bd_all i hi1 (hik.trans hkm) r hr_mem z)).trans ?_
      dsimp only [C_comp]
      gcongr with p _
      have hplen_pos : 1 ≤ p.length := p.length_pos (Nat.pos_of_ne_zero (by omega))
      exact hr_Fbd hr_mem p.length hplen_pos (p.length_le.trans hkm) (u r z)
    obtain ⟨Cu0, hCu0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu0_cont 0)
    have hu_lin : ∀ q ∈ Icc c d, ∀ y : E, ‖u q y‖ ≤ max Cu0 0 + Bmax * ‖y‖ := by
      intro q hq y
      have hdiff_q : Differentiable ℝ (u q) :=
        (hu_diff q hq).differentiable (by
          have : m ≠ 0 := by omega
          exact_mod_cast this)
      have hsub : ‖u q y - u q 0‖ ≤ Bmax * ‖y - 0‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff_q x)
          (fun x _ ↦ by
            rw [← norm_iteratedFDeriv_one]
            exact hu_bd_all 1 le_rfl hm1 q hq x)
          (mem_univ 0) (mem_univ y)
      calc ‖u q y‖ ≤ ‖u q 0‖ + ‖u q y - u q 0‖ := norm_le_insert' _ _
        _ ≤ max Cu0 0 + Bmax * ‖y‖ :=
            add_le_add ((hCu0 q hq).trans (le_max_left _ _)) (by simpa using hsub)
    have hint_Icc : ∀ j ≤ m, ∀ z : E, IntegrableOn
        (fun q ↦ iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z) (Icc c d) volume := by
      intro j hj z
      have hmeas := flatConj_aestronglyMeasurable_iteratedFDeriv_comp hF_meas hF_diff
        hu_diff hu_cont hj z
      set Cj : ℝ := if j = 0 then MT * (M₀ + L * (MT * (max Cu0 0 + Bmax * (‖z‖ + 1))))
        else C_comp j
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Cj)).mono' hmeas ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      rcases eq_or_ne j 0 with rfl | hj0
      · filter_upwards [hF_bd0] with q hq0 hq_mem
        simp only [Cj, ↓reduceIte, norm_iteratedFDeriv_zero]
        refine (hq0 hq_mem (u q z)).trans ?_
        have hu_le : ‖u q z‖ ≤ max Cu0 0 + Bmax * (‖z‖ + 1) :=
          (hu_lin q hq_mem z).trans (add_le_add_right
            (mul_le_mul_of_nonneg_left (by linarith) hBmax_nn) _)
        gcongr
      · filter_upwards [hcomp_bd_pos j (Nat.pos_of_ne_zero hj0) hj] with q hqj hq_mem
        simp only [Cj, hj0, ↓reduceIte]
        exact hqj hq_mem z
    have h_taylor_ball : ∀ r ∈ Icc c d, ∀ R : ℝ, 0 < R →
        HasFTaylorSeriesUpToOn (m : ℕ∞)
          (fun z ↦ ∫ q in t..r, F q (u q z))
          (fun z i ↦ ∫ q in t..r, iteratedFDeriv ℝ i (fun y ↦ F q (u q y)) z)
          (Metric.ball 0 R) := by
      intro r hr R hR
      have hsub_tr : Ι t r ⊆ Icc c d := flatConj_uIoc_subset_Icc hcd ht hr
      set B_ball : ℕ → ℝ := fun i ↦
        if i = 0 then MT * (M₀ + L * (MT * (max Cu0 0 + Bmax * R))) else C_comp i
      have hw_diff : ∀ᵐ q ∂volume.restrict (Ι t r),
          ContDiff ℝ (m : ℕ∞) (fun y ↦ F q (u q y)) := by
        rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hF_diff] with q hq hq_mem
        exact hq.comp (hu_diff q (hsub_tr hq_mem))
      have hw_meas : ∀ z ∈ Metric.ball (0 : E) R, ∀ i ≤ m,
          AEStronglyMeasurable (fun q ↦ iteratedFDeriv ℝ i (fun y ↦ F q (u q y)) z)
            (volume.restrict (Ι t r)) := fun z _ i hi ↦
        (flatConj_aestronglyMeasurable_iteratedFDeriv_comp hF_meas hF_diff hu_diff hu_cont
          hi z).mono_set hsub_tr
      have hw_bd : ∀ᵐ q ∂volume.restrict (Ι t r), ∀ z ∈ Metric.ball (0 : E) R, ∀ i ≤ m,
          ‖iteratedFDeriv ℝ i (fun y ↦ F q (u q y)) z‖ ≤ B_ball i := by
        rw [ae_restrict_iff' measurableSet_uIoc]
        have hpos_all : ∀ᵐ q ∂volume, ∀ k : Fin m, q ∈ Icc c d → ∀ z : E,
            ‖iteratedFDeriv ℝ (k.val + 1) (fun y ↦ F q (u q y)) z‖ ≤ C_comp (k.val + 1) :=
          eventually_all.mpr fun k ↦ hcomp_bd_pos (k.val + 1) (Nat.succ_pos _) k.is_lt
        filter_upwards [hF_bd0, hpos_all] with q hq0 hqpos hq_mem z hz i hi
        have hq_cd : q ∈ Icc c d := hsub_tr hq_mem
        rcases eq_or_ne i 0 with rfl | hi0
        · simp only [B_ball, ↓reduceIte, norm_iteratedFDeriv_zero]
          refine (hq0 hq_cd (u q z)).trans ?_
          have hz_le : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
          have hu_le : ‖u q z‖ ≤ max Cu0 0 + Bmax * R :=
            (hu_lin q hq_cd z).trans (add_le_add_right
              (mul_le_mul_of_nonneg_left hz_le hBmax_nn) _)
          gcongr
        · simp only [B_ball, hi0, ↓reduceIte]
          let idx : Fin m := ⟨i - 1, by omega⟩
          have hidx : idx.val + 1 = i := by dsimp [idx]; omega
          have hqp := hqpos idx hq_cd z
          rwa [hidx] at hqp
      exact flatConj_hasFTaylorSeriesUpToOn_intervalIntegral Metric.isOpen_ball
        hw_diff hw_meas hw_bd
    have h_int_diff : ∀ r ∈ Icc c d,
        ContDiff ℝ (m : ℕ∞) (fun z ↦ ∫ q in t..r, F q (u q z)) := fun r hr ↦ by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      exact (h_taylor_ball r hr (‖z₀‖ + 1) (by positivity)).contDiffOn.contDiffAt
        (Metric.isOpen_ball.mem_nhds (by simp))
    have h_int_deriv : ∀ r ∈ Icc c d, ∀ j ≤ m, ∀ z : E,
        iteratedFDeriv ℝ j (fun y ↦ ∫ q in t..r, F q (u q y)) z =
          ∫ q in t..r, iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z := by
      intro r hr j hj z
      have hz_mem : z ∈ Metric.ball (0 : E) (‖z‖ + 1) := by simp
      have hser := h_taylor_ball r hr (‖z‖ + 1) (by positivity)
      rw [← iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hz_mem]
      exact (hser.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hj)
        Metric.isOpen_ball.uniqueDiffOn hz_mem).symm
    have h_next_diff : ∀ r ∈ Icc c d,
        ContDiff ℝ (m : ℕ∞) (anchoredParamPicard T g t u r) := fun r hr ↦ by
      rw [show anchoredParamPicard T g t u r = fun y ↦ y + ∫ q in t..r, F q (u q y) from rfl]
      exact contDiff_fun_id.add (h_int_diff r hr)
    have h_next_rep : ∀ r ∈ Icc c d, ∀ j ≤ m, ∀ z : E,
        IntervalIntegrable (fun q ↦ iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z) volume t r ∧
        iteratedFDeriv ℝ j (anchoredParamPicard T g t u r) z =
          iteratedFDeriv ℝ j (fun y : E ↦ y) z +
            ∫ q in t..r, iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z := by
      intro r hr j hj z
      have hsub_tr : uIcc t r ⊆ Icc c d := flatConj_uIcc_subset_Icc hcd ht hr
      refine ⟨((hint_Icc j hj z).mono_set hsub_tr).intervalIntegrable, ?_⟩
      have hadd : iteratedFDeriv ℝ j (anchoredParamPicard T g t u r) z =
          iteratedFDeriv ℝ j (fun y : E ↦ y) z +
            iteratedFDeriv ℝ j (fun y ↦ ∫ q in t..r, F q (u q y)) z := by
        rw [show anchoredParamPicard T g t u r = fun y ↦ y + ∫ q in t..r, F q (u q y) from rfl]
        exact iteratedFDeriv_add_apply (contDiffAt_fun_id (n := (j : ℕ∞)))
          ((h_int_diff r hr).contDiffAt.of_le (mod_cast hj))
      rw [hadd, h_int_deriv r hr j hj z]
    refine ⟨h_next_diff, ?_, ?_, h_next_rep⟩
    · intro j hj z
      have hprim : ContinuousOn
          (fun r ↦ ∫ q in t..r, iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z) (Icc c d) := by
        have hI : IntegrableOn
            (fun q ↦ iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z) (uIcc c d) volume := by
          rw [uIcc_of_le hcd]
          exact hint_Icc j hj z
        have hc := intervalIntegral.continuousOn_primitive_interval'
          hI.intervalIntegrable (by rwa [uIcc_of_le hcd] : t ∈ uIcc c d)
        rwa [uIcc_of_le hcd] at hc
      set c_id : E [×j]→L[ℝ] E := iteratedFDeriv ℝ j (fun y : E ↦ y) z
      exact ((continuousOn_const (c := c_id)).add hprim).congr
        fun r hr ↦ (h_next_rep r hr j hj z).2
    · intro j hj1 hjm
      refine ⟨1 + C_comp j * (d - c), by
        have : 0 ≤ d - c := sub_nonneg.mpr hcd
        have := hC_comp_nn j
        positivity, fun r hr z ↦ ?_⟩
      rw [(h_next_rep r hr j hjm z).2]
      have hid_le := flatConj_norm_iteratedFDeriv_id_le_one hj1 z
      have hsub_tr : Ι t r ⊆ Icc c d := flatConj_uIoc_subset_Icc hcd ht hr
      have hint_le : ‖∫ q in t..r, iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z‖ ≤
          C_comp j * (d - c) := by
        have hae : ∀ᵐ q ∂volume.restrict (Ι t r),
            ‖iteratedFDeriv ℝ j (fun y ↦ F q (u q y)) z‖ ≤ C_comp j := by
          rw [ae_restrict_iff' measurableSet_uIoc]
          filter_upwards [hcomp_bd_pos j hj1 hjm] with q hqj hq_mem
          exact hqj (hsub_tr hq_mem) z
        have h1 := intervalIntegral.norm_integral_le_abs_of_norm_le hae intervalIntegrable_const
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
          abs_of_nonneg (hC_comp_nn j), mul_comm |r - t| (C_comp j)] at h1
        have hrt : |r - t| ≤ d - c :=
          abs_sub_le_iff.mpr ⟨by linarith [hr.2, ht.1], by linarith [hr.1, ht.2]⟩
        exact h1.trans (mul_le_mul_of_nonneg_left hrt (hC_comp_nn j))
      exact (norm_add_le _ _).trans (add_le_add hid_le hint_le)
  have h_base :
      (∀ r ∈ Icc c d, ContDiff ℝ (m : ℕ∞)
        ((anchoredParamPicard T g t)^[n] (fun _ z ↦ z) r)) ∧
      (∀ j ≤ m, ∀ z : E, ContinuousOn
        (fun r ↦ iteratedFDeriv ℝ j ((anchoredParamPicard T g t)^[n] (fun _ z ↦ z) r) z)
        (Icc c d)) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Icc c d, ∀ z : E,
        ‖iteratedFDeriv ℝ j ((anchoredParamPicard T g t)^[n] (fun _ z ↦ z) r) z‖ ≤ B) := by
    induction n with
    | zero =>
      dsimp only [iterate_zero, id_eq]
      refine ⟨fun _ _ ↦ contDiff_id, fun _ _ _ ↦ continuousOn_const, fun j hj1 _ ↦ ?_⟩
      exact ⟨1, zero_le_one, fun _ _ z ↦ flatConj_norm_iteratedFDeriv_id_le_one hj1 z⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨s1, s2, s3, _⟩ := h_step _ h1 h2 h3
      simpa only [iterate_succ_apply'] using ⟨s1, s2, s3⟩
  obtain ⟨h1, h2, h3⟩ := h_base
  obtain ⟨_, _, _, s4⟩ := h_step _ h1 h2 h3
  exact ⟨h1, h2, h3, fun r hr j hj z ↦ by simpa only [iterate_succ_apply'] using s4 r hr j hj z⟩

omit [FiniteDimensional ℝ E] in
/-- First-order derivative bound from global a.e. Lipschitz constant. -/
lemma flatConj_norm_iteratedFDeriv_one_le_of_lipschitz {g : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hg_lip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) (y : E) :
    ‖iteratedFDeriv ℝ 1 g y‖ ≤ L := by
  rw [norm_iteratedFDeriv_one]
  exact norm_fderiv_le_of_lip' ℝ hL (Eventually.of_forall fun x ↦ hg_lip x y)

omit [FiniteDimensional ℝ E] in
/-- Lipschitz bound on `iteratedFDeriv ℝ j g` from uniform bound on `iteratedFDeriv ℝ (j + 1) g`. -/
lemma flatConj_norm_iteratedFDeriv_sub_le_of_succ_le {j : ℕ} {g : E → E}
    (hcd : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) g) {M : ℝ}
    (hM : ∀ y : E, ‖iteratedFDeriv ℝ (j + 1) g y‖ ≤ M) (x y : E) :
    ‖iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j g y‖ ≤ M * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hcd.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j) z)
    (fun z _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hM z)
    (mem_univ y) (mem_univ x)

/-- Contractive recurrence `e (n + 1) ≤ (1 / 2) * e n + δ n` with `Summable δ` implies
`Summable e`. -/
lemma flatConj_summable_of_le_half_add {e δ : ℕ → ℝ}
    (he_nn : ∀ n, 0 ≤ e n) (hδ_nn : ∀ n, 0 ≤ δ n)
    (hstep : ∀ n, e (n + 1) ≤ (1 / 2 : ℝ) * e n + δ n) (hδ : Summable δ) :
    Summable e := by
  refine summable_of_sum_range_le he_nn (c := 2 * e 0 + 2 * ∑' n, δ n) fun N ↦ ?_
  have hsum_step : ∑ n ∈ Finset.range N, e (n + 1) ≤
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, e n + ∑ n ∈ Finset.range N, δ n := by
    calc ∑ n ∈ Finset.range N, e (n + 1)
        ≤ ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) * e n + δ n) :=
            Finset.sum_le_sum fun n _ ↦ hstep n
      _ = (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, e n + ∑ n ∈ Finset.range N, δ n := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_le : ∑ n ∈ Finset.range N, e n ≤ e 0 + ∑ n ∈ Finset.range N, e (n + 1) := by
    have h1 : ∑ n ∈ Finset.range (N + 1), e n = e 0 + ∑ n ∈ Finset.range N, e (n + 1) :=
      (Finset.sum_range_succ' e N).trans (add_comm _ _)
    have h2 : ∑ n ∈ Finset.range (N + 1), e n = ∑ n ∈ Finset.range N, e n + e N :=
      Finset.sum_range_succ e N
    linarith [he_nn N]
  have hδ_le : ∑ n ∈ Finset.range N, δ n ≤ ∑' n, δ n :=
    hδ.sum_le_tsum (Finset.range N) fun n _ ↦ hδ_nn n
  linarith

/-- Triangle equality along an unordered interval `uIcc t r`. -/
lemma flatConj_abs_sub_add_abs_sub_of_mem_uIcc {t r q : ℝ} (hq : q ∈ uIcc t r) :
    |r - q| + |q - t| = |r - t| := by
  rcases le_total t r with htr | hrt
  · rw [uIcc_of_le htr] at hq
    rw [abs_of_nonneg (sub_nonneg.mpr hq.2), abs_of_nonneg (sub_nonneg.mpr hq.1),
      abs_of_nonneg (sub_nonneg.mpr htr)]
    ring
  · rw [uIcc_comm, uIcc_of_le hrt] at hq
    rw [abs_of_nonpos (sub_nonpos.mpr hq.1), abs_of_nonpos (sub_nonpos.mpr hq.2),
      abs_of_nonpos (sub_nonpos.mpr hrt)]
    ring

/-- Smoothness and integral representation for spatial derivatives of the propagated Picard iterates
`U_n(r, z) = T r t (u_n r z)`. -/
lemma anchoredParamPicard_flow_iter_rep {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {m : ℕ} (hm1 : 1 ≤ m) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_diff : ∀ᵐ r ∂volume, ContDiff ℝ (m : ℕ∞) (g r))
    {M₀ M_g L : ℝ} (hMg : 0 ≤ M_g) (hL : 0 ≤ L)
    (hg_bd0 : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_bd : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m → ∀ y : E, ‖iteratedFDeriv ℝ j (g r) y‖ ≤ M_g)
    {c d t : ℝ} (hcd : c ≤ d) (ht : t ∈ Icc c d) (n : ℕ) :
    let u := (anchoredParamPicard T g t)^[n] (fun _ z ↦ z)
    let u_next := (anchoredParamPicard T g t)^[n + 1] (fun _ z ↦ z)
    let U : ℝ → E → E := fun r z ↦ T r t (u r z)
    let U_next : ℝ → E → E := fun r z ↦ T r t (u_next r z)
    (∀ r ∈ Icc c d, ContDiff ℝ (m : ℕ∞) (U r)) ∧
    (∀ j ≤ m, ∀ z : E, ContinuousOn (fun r ↦ iteratedFDeriv ℝ j (U r) z) (Icc c d)) ∧
    (∀ r ∈ Icc c d, ∀ j ≤ m, ∀ z : E,
      iteratedFDeriv ℝ j (U r) z =
        (T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ j (u r) z)) ∧
    (∀ r ∈ Icc c d, ∀ z : E,
      IntervalIntegrable (fun q ↦ T r q (g q (U q z))) volume t r ∧
      U_next r z = T r t z + ∫ q in t..r, T r q (g q (U q z))) ∧
    (∀ r ∈ Icc c d, ∀ j, 1 ≤ j → j ≤ m → ∀ z : E,
      IntervalIntegrable
        (fun q ↦ (T r q).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun y ↦ g q (U q y)) z)) volume t r ∧
      iteratedFDeriv ℝ j (U_next r) z =
        (T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun y : E ↦ y) z) +
          ∫ q in t..r, (T r q).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun y ↦ g q (U q y)) z)) := by
  have hs := anchoredParamPicard_iterate_smooth hT hK ha hbound hm1 hg_meas hg_diff hMg hL
    hg_bd0 hg_bd hcd ht n
  obtain ⟨h_cd, h_cont, _, h_rep⟩ := hs
  set u := (anchoredParamPicard T g t)^[n] (fun _ z ↦ z)
  set u_next := (anchoredParamPicard T g t)^[n + 1] (fun _ z ↦ z)
  set U : ℝ → E → E := fun r z ↦ T r t (u r z)
  set U_next : ℝ → E → E := fun r z ↦ T r t (u_next r z)
  have hU_cd : ∀ r ∈ Icc c d, ContDiff ℝ (m : ℕ∞) (U r) := fun r hr ↦
    (T r t).contDiff.comp (h_cd r hr)
  have hU_deriv_eq : ∀ r ∈ Icc c d, ∀ j ≤ m, ∀ z : E,
      iteratedFDeriv ℝ j (U r) z =
        (T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ j (u r) z) := by
    intro r hr j hj z
    exact (T r t).iteratedFDeriv_comp_left ((h_cd r hr).contDiffAt) (mod_cast hj)
  have hU_cont : ∀ j ≤ m, ∀ z : E,
      ContinuousOn (fun r ↦ iteratedFDeriv ℝ j (U r) z) (Icc c d) := by
    intro j hj z
    have hTrt : Continuous (fun r ↦ T r t) := flatConj_continuous_evol_fst hT t
    let compL : (E →L[ℝ] E) →L[ℝ] (E [×j]→L[ℝ] E) →L[ℝ] (E [×j]→L[ℝ] E) :=
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ E) E E
    have hcont_bilin : ContinuousOn
        (fun r ↦ (T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ j (u r) z)) (Icc c d) :=
      (ContinuousLinearMap.id ℝ ((E [×j]→L[ℝ] E) →L[ℝ] (E [×j]→L[ℝ] E))).isBoundedBilinearMap
        |>.continuous.comp_continuousOn
        ((compL.continuous.comp hTrt).continuousOn.prodMk (h_cont j hj z))
    exact hcont_bilin.congr fun r hr ↦ hU_deriv_eq r hr j hj z
  have hU_next_0 : ∀ r ∈ Icc c d, ∀ z : E,
      IntervalIntegrable (fun q ↦ T r q (g q (U q z))) volume t r ∧
      U_next r z = T r t z + ∫ q in t..r, T r q (g q (U q z)) := by
    intro r hr z
    obtain ⟨hint0, heq0⟩ := h_rep r hr 0 (Nat.zero_le m) z
    let ev0 : (E [×0]→L[ℝ] E) →L[ℝ] E :=
      (continuousMultilinearCurryFin0 ℝ E E).toLinearIsometry.toContinuousLinearMap
    have hint_v : IntervalIntegrable (fun q ↦ T t q (g q (U q z))) volume t r := by
      have hint_ev : IntervalIntegrable
          (fun q ↦ ev0 (iteratedFDeriv ℝ 0 (fun y ↦ T t q (g q (T q t (u q y)))) z)) volume t r :=
        intervalIntegrable_iff.mpr (ev0.integrable_comp hint0.def')
      refine hint_ev.congr_ae (Eventually.of_forall fun q ↦ ?_)
      simp [ev0, iteratedFDeriv_zero_eq_comp, U]
    have hcomm_int : T r t (∫ q in t..r, T t q (g q (U q z))) =
        ∫ q in t..r, T r t (T t q (g q (U q z))) :=
      ((T r t).intervalIntegral_comp_comm hint_v).symm
    have hcongr_int : (∫ q in t..r, T r t (T t q (g q (U q z)))) =
        ∫ q in t..r, T r q (g q (U q z)) :=
      intervalIntegral.integral_congr fun q _ ↦ hT.comp_apply r t q _
    have hint_r : IntervalIntegrable (fun q ↦ T r q (g q (U q z))) volume t r := by
      have hint_comp := intervalIntegrable_iff.mpr ((T r t).integrable_comp hint_v.def')
      refine hint_comp.congr_ae (Eventually.of_forall fun q ↦ ?_)
      exact hT.comp_apply r t q _
    refine ⟨hint_r, ?_⟩
    have heq_val : u_next r z = z + ∫ q in t..r, T t q (g q (U q z)) := by
      have h0 := congrArg (fun L : E [×0]→L[ℝ] E ↦ ev0 L) heq0
      have hcomm0 := ev0.intervalIntegral_comp_comm hint0
      simp only [map_add] at h0
      rw [← hcomm0] at h0
      have hcongr0 : (∫ q in t..r,
          ev0 (iteratedFDeriv ℝ 0 (fun y ↦ T t q (g q (T q t (u q y)))) z)) =
          ∫ q in t..r, T t q (g q (U q z)) :=
        intervalIntegral.integral_congr fun q _ ↦ by simp [ev0, iteratedFDeriv_zero_eq_comp, U]
      rw [hcongr0] at h0
      simpa [ev0, iteratedFDeriv_zero_eq_comp] using h0
    dsimp only [U_next]
    rw [heq_val, map_add, hcomm_int, hcongr_int]
  have hU_next_pos : ∀ r ∈ Icc c d, ∀ j, 1 ≤ j → j ≤ m → ∀ z : E,
      IntervalIntegrable
        (fun q ↦ (T r q).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun y ↦ g q (U q y)) z)) volume t r ∧
      iteratedFDeriv ℝ j (U_next r) z =
        (T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun y : E ↦ y) z) +
          ∫ q in t..r, (T r q).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun y ↦ g q (U q y)) z) := by
    intro r hr j hj1 hjm z
    have hs_next := anchoredParamPicard_iterate_smooth hT hK ha hbound hm1 hg_meas hg_diff hMg hL
      hg_bd0 hg_bd hcd ht (n + 1)
    have hu_next_cd : ContDiff ℝ (m : ℕ∞) (u_next r) := hs_next.1 r hr
    obtain ⟨hint_j, heq_j⟩ := h_rep r hr j hjm z
    let compL := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ E) E E
    have heq_integrand : ∀ᵐ q ∂volume, q ∈ Ι t r →
        (T r t).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun y ↦ T t q (g q (U q y))) z) =
        (T r q).compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun y ↦ g q (U q y)) z) := by
      filter_upwards [hg_diff] with q hq_diff hq_mem
      have hq_cd : q ∈ Icc c d := flatConj_uIoc_subset_Icc hcd ht hr hq_mem
      have hgu_cd : ContDiffAt ℝ j (fun y ↦ g q (U q y)) z :=
        (hq_diff.comp (hU_cd q hq_cd)).contDiffAt.of_le (mod_cast hjm)
      have h1 := (T t q).iteratedFDeriv_comp_left hgu_cd le_rfl
      change (T r t).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (⇑(T t q) ∘ fun y ↦ g q (U q y)) z) = _
      rw [h1]
      ext v
      exact hT.comp_apply r t q _
    have hint_r : IntervalIntegrable
        (fun q ↦ (T r q).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun y ↦ g q (U q y)) z)) volume t r := by
      have hint_comp := intervalIntegrable_iff.mpr ((compL (T r t)).integrable_comp hint_j.def')
      refine hint_comp.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [heq_integrand] with q hq hmem
      exact hq hmem
    refine ⟨hint_r, ?_⟩
    have hU_next_j : iteratedFDeriv ℝ j (U_next r) z =
        (T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ j (u_next r) z) :=
      (T r t).iteratedFDeriv_comp_left hu_next_cd.contDiffAt (mod_cast hjm)
    rw [hU_next_j, heq_j]
    change (compL (T r t)) (_ + _) = _
    rw [map_add, ← (compL (T r t)).intervalIntegral_comp_comm hint_j]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [heq_integrand] with q hq hmem
    exact hq hmem
  exact ⟨hU_cd, hU_cont, hU_deriv_eq, hU_next_0, hU_next_pos⟩

/-- Uniform-in-iterate exponential derivative growth bounds for the propagated Picard iterates:
for every `1 ≤ j ≤ m`, `‖D_z^j (T r t (u_n r z))‖ ≤ C_j exp (j * (a + K + 1) * |r - t|)`. -/
lemma anchoredParamPicard_flow_iteratedFDeriv_bound {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {m : ℕ} (hm1 : 1 ≤ m) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_diff : ∀ᵐ r ∂volume, ContDiff ℝ (m : ℕ∞) (g r))
    {M₀ M_g L : ℝ} (hMg : 0 ≤ M_g) (hL_nn : 0 ≤ L) (hL_le : L ≤ 1)
    (hg_bd0 : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip1 : ∀ᵐ r ∂volume, ∀ y : E, ‖iteratedFDeriv ℝ 1 (g r) y‖ ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m → ∀ y : E, ‖iteratedFDeriv ℝ j (g r) y‖ ≤ M_g) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {c d t : ℝ}, c ≤ d → t ∈ Icc c d → ∀ n : ℕ, ∀ r ∈ Icc c d, ∀ j, 1 ≤ j → j ≤ m →
        ∀ z : E,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ T r t ((anchoredParamPicard T g t)^[n] (fun _ w ↦ w) r y)) z‖ ≤
            C j * Real.exp (j * (a + K + 1) * |r - t|) := by
  have hmain : ∀ k : ℕ, k ≤ m → ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {c d t : ℝ}, c ≤ d → t ∈ Icc c d → ∀ n : ℕ, ∀ r ∈ Icc c d, ∀ j, 1 ≤ j → j ≤ k →
        ∀ z : E,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ T r t ((anchoredParamPicard T g t)^[n] (fun _ w ↦ w) r y)) z‖ ≤
            C j * Real.exp (j * (a + K + 1) * |r - t|) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ _ _ _ _ j hj1 hj0 ↦ by omega⟩
    | succ k ih =>
      intro hkm
      obtain ⟨Cprev, hCprev_nn, hCprev⟩ := ih (Nat.le_of_succ_le hkm)
      rcases eq_or_ne k 0 with rfl | hk0
      · set C1 : ℝ := K * (K + 1)
        have hC1_nn : 0 ≤ C1 := by positivity
        refine ⟨fun j ↦ if j = 1 then C1 else 0,
          fun j ↦ by dsimp only; split_ifs <;> positivity, ?_⟩
        intro c d t hcd ht n
        induction n with
        | zero =>
          intro r _ j hj1 hj_le z
          have hj_eq : j = 1 := by omega
          subst hj_eq
          simp only [↓reduceIte, iterate_zero, id_eq, norm_iteratedFDeriv_one,
            ContinuousLinearMap.fderiv]
          have hexp : Real.exp (a * |r - t|) ≤ Real.exp ((1 : ℕ) * (a + K + 1) * |r - t|) := by
            refine Real.exp_le_exp.mpr ?_
            have : (1 : ℝ) * (a + K + 1) * |r - t| = a * |r - t| + (K + 1) * |r - t| := by ring
            rw [Nat.cast_one, this]
            linarith [mul_nonneg (by linarith : 0 ≤ K + 1) (abs_nonneg (r - t))]
          calc ‖T r t‖ ≤ K * Real.exp (a * |r - t|) := hbound r t
            _ ≤ K * (K + 1) * Real.exp ((1 : ℕ) * (a + K + 1) * |r - t|) := by
                have h1 : K ≤ K * (K + 1) := by nlinarith
                exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
        | succ n ihn =>
          intro r hr j hj1 hj_le z
          have hj_eq : j = 1 := by omega
          subst hj_eq
          simp only [↓reduceIte]
          obtain ⟨hU_cd, -, -, -, hU_rep⟩ :=
            anchoredParamPicard_flow_iter_rep hT hK ha hbound hm1 hg_meas hg_diff hMg hL_nn
              hg_bd0 hg_bd hcd ht n
          set U : ℝ → E → E := fun q y ↦
            T q t ((anchoredParamPicard T g t)^[n] (fun _ w ↦ w) q y)
          obtain ⟨hint1, heq1⟩ := hU_rep r hr 1 le_rfl hm1 z
          rw [heq1]
          have hsub_tr : Ι t r ⊆ Icc c d := flatConj_uIoc_subset_Icc hcd ht hr
          have hK1_pos : 0 < K + 1 := by linarith
          have hae : ∀ᵐ q ∂volume.restrict (Ι t r),
              ‖(T r q).compContinuousMultilinearMap
                (iteratedFDeriv ℝ 1 (fun y ↦ g q (U q y)) z)‖ ≤
                K * L * C1 * Real.exp ((a + K + 1) * |r - t|) *
                  Real.exp (-(K + 1) * |r - q|) := by
            rw [ae_restrict_iff' measurableSet_uIoc]
            filter_upwards [hg_diff, hg_lip1] with q hq_diff hq_lip hq_mem
            have hq_cd : q ∈ Icc c d := hsub_tr hq_mem
            have hcomp_deriv : iteratedFDeriv ℝ 1 (fun y ↦ g q (U q y)) z =
                (iteratedFDeriv ℝ 1 (g q) (U q z)).compContinuousLinearMap
                  (fun _ ↦ fderiv ℝ (U q) z) := by
              have hm_ne : ((m : ℕ∞) : ℕ∞ω) ≠ 0 := by
                have h : m ≠ 0 := by omega
                exact_mod_cast h
              have hd_g := (hq_diff.differentiable hm_ne (U q z)).hasFDerivAt
              have hd_u := ((hU_cd q hq_cd).differentiable hm_ne z).hasFDerivAt
              ext v
              rw [iteratedFDeriv_one_apply,
                ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_one_apply]
              exact DFunLike.congr_fun (hd_g.comp z hd_u).fderiv (v 0)
            have hU_bd : ‖fderiv ℝ (U q) z‖ ≤ C1 * Real.exp ((a + K + 1) * |q - t|) := by
              rw [← norm_iteratedFDeriv_one]
              simpa using ihn q hq_cd 1 le_rfl (by omega) z
            have hnorm_comp : ‖iteratedFDeriv ℝ 1 (fun y ↦ g q (U q y)) z‖ ≤
                L * (C1 * Real.exp ((a + K + 1) * |q - t|)) := by
              rw [hcomp_deriv]
              refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
              simp only [Fin.prod_univ_one]
              exact mul_le_mul (hq_lip (U q z)) hU_bd (norm_nonneg _) hL_nn
            have htri : |r - q| + |q - t| = |r - t| :=
              flatConj_abs_sub_add_abs_sub_of_mem_uIcc (uIoc_subset_uIcc hq_mem)
            have hexp_eq : Real.exp (a * |r - q|) * Real.exp ((a + K + 1) * |q - t|) =
                Real.exp ((a + K + 1) * |r - t|) * Real.exp (-(K + 1) * |r - q|) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              linear_combination (a + K + 1) * htri
            calc ‖(T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ 1 (fun y ↦ g q (U q y)) z)‖
                ≤ ‖T r q‖ * ‖iteratedFDeriv ℝ 1 (fun y ↦ g q (U q y)) z‖ :=
                    (T r q).norm_compContinuousMultilinearMap_le _
              _ ≤ (K * Real.exp (a * |r - q|)) *
                    (L * (C1 * Real.exp ((a + K + 1) * |q - t|))) :=
                    mul_le_mul (hbound r q) hnorm_comp (norm_nonneg _) (by positivity)
              _ = K * L * C1 * (Real.exp (a * |r - q|) * Real.exp ((a + K + 1) * |q - t|)) := by
                    ring
              _ = K * L * C1 * Real.exp ((a + K + 1) * |r - t|) *
                    Real.exp (-(K + 1) * |r - q|) := by
                    rw [hexp_eq]; ring
          have hmaj_int : IntervalIntegrable
              (fun q ↦ K * L * C1 * Real.exp ((a + K + 1) * |r - t|) *
                Real.exp (-(K + 1) * |r - q|)) volume t r :=
            Continuous.intervalIntegrable (by fun_prop) _ _
          have hint_bd : ‖∫ q in t..r, (T r q).compContinuousMultilinearMap
                (iteratedFDeriv ℝ 1 (fun y ↦ g q (U q y)) z)‖ ≤
              K * K * Real.exp ((a + K + 1) * |r - t|) := by
            refine (intervalIntegral.norm_integral_le_abs_of_norm_le hae hmaj_int).trans ?_
            rw [intervalIntegral.integral_const_mul, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ K * L * C1 * Real.exp ((a + K + 1) * |r - t|))]
            have h_exp_int := flatConj_abs_integral_exp_neg_mul_abs_le hK1_pos t r
            calc K * L * C1 * Real.exp ((a + K + 1) * |r - t|) *
                  |∫ q in t..r, Real.exp (-(K + 1) * |r - q|)|
                ≤ K * L * (K * (K + 1)) * Real.exp ((a + K + 1) * |r - t|) * (1 / (K + 1)) := by
                    gcongr
              _ = (K * K * L) * Real.exp ((a + K + 1) * |r - t|) := by
                    field_simp [hK1_pos.ne']
              _ ≤ K * K * Real.exp ((a + K + 1) * |r - t|) :=
                    mul_le_mul_of_nonneg_right
                      ((mul_le_mul_of_nonneg_left hL_le (by positivity)).trans_eq (mul_one _))
                      (Real.exp_pos _).le
          have hT_le :
              ‖(T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ 1 (fun y : E ↦ y) z)‖ ≤
                K * Real.exp ((a + K + 1) * |r - t|) := by
            rw [← (T r t).iteratedFDeriv_comp_left (contDiffAt_fun_id (n := (1 : ℕ∞))) le_rfl]
            change ‖iteratedFDeriv ℝ 1 (T r t) z‖ ≤ _
            rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
            refine (hbound r t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
            linarith [mul_nonneg (by linarith : 0 ≤ K + 1) (abs_nonneg (r - t))]
          have hsum :
              ‖(T r t).compContinuousMultilinearMap (iteratedFDeriv ℝ 1 (fun y : E ↦ y) z) +
                ∫ q in t..r, (T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ 1 (fun y ↦ g q (U q y)) z)‖ ≤
              C1 * Real.exp ((1 : ℕ) * (a + K + 1) * |r - t|) := by
            refine (norm_add_le _ _).trans ((add_le_add hT_le hint_bd).trans_eq ?_)
            simp only [Nat.cast_one, one_mul, C1]; ring
          exact hsum
      · set m' := k + 1
        have hm'2 : 2 ≤ m' := by omega
        let B_m : ℝ := M_g * ∑ p : OrderedFinpartition m',
          if p.length = 1 then 0 else ∏ i : Fin p.length, Cprev (p.partSize i)
        have hBm_nn : 0 ≤ B_m := by
          refine mul_nonneg hMg (Finset.sum_nonneg fun p _ ↦ ?_)
          split_ifs
          · exact le_rfl
          · exact Finset.prod_nonneg fun i _ ↦ hCprev_nn _
        let Cm : ℝ := 2 * K * B_m
        have hCm_nn : 0 ≤ Cm := by positivity
        let C : ℕ → ℝ := fun j ↦ if j = m' then Cm else Cprev j
        refine ⟨C, fun j ↦ by dsimp only [C]; split_ifs; exacts [hCm_nn, hCprev_nn j], ?_⟩
        intro c d t hcd ht n
        induction n with
        | zero =>
          intro r hr j hj1 hjm z
          rcases lt_or_eq_of_le hjm with hlt | rfl
          · simpa only [C, Nat.ne_of_lt hlt, ↓reduceIte] using
              hCprev hcd ht 0 r hr j hj1 (Nat.lt_succ_iff.mp hlt) z
          · simp only [C, ↓reduceIte, iterate_zero, id_eq]
            rw [flatConj_iteratedFDeriv_clm_eq_zero_of_two_le (T r t) hm'2 z, norm_zero]
            positivity
        | succ n ihn =>
          intro r hr j hj1 hjm z
          rcases lt_or_eq_of_le hjm with hlt | rfl
          · simpa only [C, Nat.ne_of_lt hlt, ↓reduceIte] using
              hCprev hcd ht (n + 1) r hr j hj1 (Nat.lt_succ_iff.mp hlt) z
          · simp only [C, ↓reduceIte]
            obtain ⟨hU_cd, -, -, -, hU_rep⟩ :=
              anchoredParamPicard_flow_iter_rep hT hK ha hbound hm1 hg_meas hg_diff hMg hL_nn
                hg_bd0 hg_bd hcd ht n
            set U : ℝ → E → E := fun q y ↦
              T q t ((anchoredParamPicard T g t)^[n] (fun _ w ↦ w) q y)
            obtain ⟨_, heqj⟩ := hU_rep r hr m' (by omega) hkm z
            rw [heqj, flatConj_iteratedFDeriv_id_eq_zero_of_two_le hm'2 z,
              show (T r t).compContinuousMultilinearMap (0 : E [×m']→L[ℝ] E) = 0 from
                by ext v; simp,
              zero_add]
            have hsub_tr : Ι t r ⊆ Icc c d := flatConj_uIoc_subset_Icc hcd ht hr
            set μ_m : ℝ := (m' : ℝ) * (a + K + 1) - a
            have hμ_m_pos : 0 < μ_m := by
              have hm'_ge : (2 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'2
              dsimp only [μ_m]; nlinarith
            have hK_half : K / μ_m ≤ 1 / 2 := by
              have hm'_ge : (2 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'2
              rw [div_le_iff₀ hμ_m_pos]
              dsimp only [μ_m]; nlinarith
            have hae : ∀ᵐ q ∂volume.restrict (Ι t r),
                ‖(T r q).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ m' (fun y ↦ g q (U q y)) z)‖ ≤
                  (K * Cm + K * B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) *
                    Real.exp (-μ_m * |r - q|) := by
              rw [ae_restrict_iff' measurableSet_uIoc]
              filter_upwards [hg_diff, hg_lip1, hg_bd] with q hq_diff hq_lip hq_bd hq_mem
              have hq_cd : q ∈ Icc c d := hsub_tr hq_mem
              have hcomp_eq : iteratedFDeriv ℝ m' (fun y ↦ g q (U q y)) z =
                  ∑ p : OrderedFinpartition m',
                    p.compAlongOrderedFinpartition (iteratedFDeriv ℝ p.length (g q) (U q z))
                      (fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U q) z) :=
                iteratedFDeriv_comp (hq_diff.contDiffAt.of_le (mod_cast hkm))
                  ((hU_cd q hq_cd).contDiffAt.of_le (mod_cast hkm)) le_rfl
              have hterm_bd : ∀ p : OrderedFinpartition m',
                  ‖p.compAlongOrderedFinpartition (iteratedFDeriv ℝ p.length (g q) (U q z))
                    (fun i ↦ iteratedFDeriv ℝ (p.partSize i) (U q) z)‖ ≤
                    (if p.length = 1 then Cm
                      else M_g * ∏ i : Fin p.length, Cprev (p.partSize i)) *
                      Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) := by
                intro p
                refine (p.norm_compAlongOrderedFinpartition_le _ _).trans ?_
                rcases eq_or_ne p.length 1 with hlen1 | hlen_ne
                · simp only [hlen1, ↓reduceIte]
                  have h1 : ‖iteratedFDeriv ℝ 1 (g q) (U q z)‖ ≤ 1 :=
                    (hq_lip (U q z)).trans hL_le
                  have h2 : ∏ i : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize i) (U q) z‖ ≤
                      Cm * Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) := by
                    rw [orderedFinpartition_prod_of_length_eq_one hlen1
                      (fun d ↦ ‖iteratedFDeriv ℝ d (U q) z‖)]
                    simpa [C] using ihn q hq_cd m' (by omega) le_rfl z
                  have h1' : ‖iteratedFDeriv ℝ p.length (g q) (U q z)‖ ≤ 1 := by
                    rw [hlen1]; exact h1
                  calc ‖iteratedFDeriv ℝ p.length (g q) (U q z)‖ *
                        ∏ i : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize i) (U q) z‖
                      ≤ 1 * (Cm * Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|)) :=
                          mul_le_mul h1' h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
                    _ = Cm * Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) := one_mul _
                · have hlen2 : 2 ≤ p.length := by
                    have := p.length_pos (by omega : 0 < m')
                    omega
                  simp only [hlen_ne, ↓reduceIte]
                  have h1 : ‖iteratedFDeriv ℝ p.length (g q) (U q z)‖ ≤ M_g :=
                    hq_bd p.length (p.length_pos (by omega : 0 < m')) (p.length_le.trans hkm)
                      (U q z)
                  have h2 : ∏ i : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize i) (U q) z‖ ≤
                      (∏ i : Fin p.length, Cprev (p.partSize i)) *
                        Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) := by
                    have h_each : ∀ i : Fin p.length,
                        ‖iteratedFDeriv ℝ (p.partSize i) (U q) z‖ ≤
                          Cprev (p.partSize i) *
                            Real.exp ((p.partSize i : ℝ) * (a + K + 1) * |q - t|) := fun i ↦ by
                      have hlt : p.partSize i < m' :=
                        p.partSize_lt_of_ne_single (by omega) (fun h ↦ by simp [h] at hlen2) i
                      exact hCprev hcd ht n q hq_cd (p.partSize i) (p.partSize_pos i)
                        (Nat.lt_succ_iff.mp hlt) z
                    calc ∏ i : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize i) (U q) z‖
                        ≤ ∏ i : Fin p.length, (Cprev (p.partSize i) *
                            Real.exp ((p.partSize i : ℝ) * (a + K + 1) * |q - t|)) := by
                            gcongr with i
                            exact h_each i
                      _ = (∏ i : Fin p.length, Cprev (p.partSize i)) *
                            ∏ i : Fin p.length,
                              Real.exp ((p.partSize i : ℝ) * (a + K + 1) * |q - t|) :=
                            Finset.prod_mul_distrib
                      _ = (∏ i : Fin p.length, Cprev (p.partSize i)) *
                            Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) := by
                            congr 1
                            rw [← Real.exp_sum]
                            congr 1
                            have hsum : ∑ i : Fin p.length, (p.partSize i : ℝ) = (m' : ℝ) := by
                              exact_mod_cast p.sum_partSize
                            simp_rw [← Finset.sum_mul, hsum]
                  calc ‖iteratedFDeriv ℝ p.length (g q) (U q z)‖ *
                        ∏ i : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize i) (U q) z‖
                      ≤ M_g * ((∏ i : Fin p.length, Cprev (p.partSize i)) *
                          Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|)) :=
                          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hMg
                    _ = M_g * (∏ i : Fin p.length, Cprev (p.partSize i)) *
                          Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) := by ring
              have hsum_bd : ‖iteratedFDeriv ℝ m' (fun y ↦ g q (U q y)) z‖ ≤
                  (Cm + B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) := by
                rw [hcomp_eq]
                refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ hterm_bd p).trans ?_)
                rw [← Finset.sum_mul]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have hsplit : ∑ p : OrderedFinpartition m',
                      (if p.length = 1 then Cm
                        else M_g * ∏ i : Fin p.length, Cprev (p.partSize i)) ≤
                    Cm + B_m := by
                  have hle_sum : ∑ p : OrderedFinpartition m',
                        (if p.length = 1 then Cm
                          else M_g * ∏ i : Fin p.length, Cprev (p.partSize i)) =
                      (∑ p : OrderedFinpartition m', if p.length = 1 then Cm else 0) +
                        M_g * ∑ p : OrderedFinpartition m',
                          if p.length = 1 then 0 else ∏ i : Fin p.length, Cprev (p.partSize i) := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun p _ ↦ ?_
                    split_ifs <;> ring
                  rw [hle_sum]
                  refine add_le_add ?_ le_rfl
                  have hcard : (Finset.univ.filter fun p : OrderedFinpartition m' ↦
                      p.length = 1).card ≤ 1 :=
                    Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
                      ((OrderedFinpartition.eq_single_iff_length (by omega)).mpr
                          (Finset.mem_filter.mp hp₁).2).trans
                        ((OrderedFinpartition.eq_single_iff_length (by omega)).mpr
                          (Finset.mem_filter.mp hp₂).2).symm
                  calc ∑ p : OrderedFinpartition m', (if p.length = 1 then Cm else 0)
                      = (Finset.univ.filter fun p : OrderedFinpartition m' ↦
                          p.length = 1).card • Cm := by
                          simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
                    _ ≤ 1 • Cm := nsmul_le_nsmul_left hCm_nn hcard
                    _ = Cm := one_nsmul Cm
                exact hsplit
              have htri : |r - q| + |q - t| = |r - t| :=
                flatConj_abs_sub_add_abs_sub_of_mem_uIcc (uIoc_subset_uIcc hq_mem)
              have hexp_eq : Real.exp (a * |r - q|) *
                    Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|) =
                  Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) * Real.exp (-μ_m * |r - q|) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                dsimp only [μ_m]
                linear_combination ((m' : ℝ) * (a + K + 1)) * htri
              calc ‖(T r q).compContinuousMultilinearMap
                    (iteratedFDeriv ℝ m' (fun y ↦ g q (U q y)) z)‖
                  ≤ ‖T r q‖ * ‖iteratedFDeriv ℝ m' (fun y ↦ g q (U q y)) z‖ :=
                      (T r q).norm_compContinuousMultilinearMap_le _
                _ ≤ (K * Real.exp (a * |r - q|)) *
                      ((Cm + B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|)) :=
                      mul_le_mul (hbound r q) hsum_bd (norm_nonneg _) (by positivity)
                _ = (K * Cm + K * B_m) *
                      (Real.exp (a * |r - q|) * Real.exp ((m' : ℝ) * (a + K + 1) * |q - t|)) := by
                      ring
                _ = (K * Cm + K * B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) *
                      Real.exp (-μ_m * |r - q|) := by rw [hexp_eq]; ring
            have hmaj_int : IntervalIntegrable
                (fun q ↦ (K * Cm + K * B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) *
                  Real.exp (-μ_m * |r - q|)) volume t r :=
              Continuous.intervalIntegrable (by fun_prop) _ _
            refine (intervalIntegral.norm_integral_le_abs_of_norm_le hae hmaj_int).trans ?_
            rw [intervalIntegral.integral_const_mul, abs_mul,
              abs_of_nonneg (by positivity :
                0 ≤ (K * Cm + K * B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|))]
            have h_exp_int := flatConj_abs_integral_exp_neg_mul_abs_le hμ_m_pos t r
            calc (K * Cm + K * B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) *
                  |∫ q in t..r, Real.exp (-μ_m * |r - q|)|
                ≤ (K * Cm + K * B_m) * Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) *
                    (1 / μ_m) := by gcongr
              _ = ((K / μ_m) * Cm + (K / μ_m) * B_m) *
                    Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) := by ring
              _ ≤ ((1 / 2 : ℝ) * Cm + K * B_m) *
                    Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) := by
                    gcongr
                    have h1_le : 1 ≤ μ_m := by
                      have hm'_ge : (2 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'2
                      dsimp only [μ_m]; nlinarith
                    exact div_le_self hK h1_le
              _ = Cm * Real.exp ((m' : ℝ) * (a + K + 1) * |r - t|) := by
                    dsimp only [Cm]; ring
  exact hmain m le_rfl

end FlowBounds

end Dynamics
