module

public import PaperLib.Analysis.Complex.AnalyticZeroLimit.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Sokal's Analytic Zero-Limit Theorem

Proof of Sokal's 2004 analytic zero-limit theorem (Sokal 2004, *Combin. Probab. Comput.* 13) on
an open preconnected domain `D ⊆ ℂ`, together with `DifferentiableOn` corollaries, benchmark
evaluations, and sharpness counterexamples.

When `2 ≤ n`, `α, β : Fin n → ℂ → ℂ` are holomorphic on `D`, no `α i` or `β i` vanishes
identically on `D`, and no pair `i ≠ i'` satisfies `β i = ω * β i'` on `D` (`‖ω‖ = 1`) on a
dominance locus with nonempty interior, `Complex.analyticZeroLiminf D f =
Complex.analyticZeroLimsup D f` for `f m z = ∑ i : Fin n, α i z * β i z ^ m`, and a point
`z ∈ D` lies in this limit set if and only if either a unique index `i` strictly dominates all
other `‖β j z‖` and satisfies `α i z = 0`, or at least two distinct indices `i ≠ j` tie for the
maximum modulus `max_l ‖β l z‖`. All results are proved under standard Lean axioms.

## Main declarations

- `Complex.analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd`,
  `Complex.mem_analyticZeroLimsup_iff_of_analyticOnNhd`,
  `Complex.mem_analyticZeroLiminf_iff_of_analyticOnNhd`,
  `Complex.mem_analyticZeroLim_iff_of_analyticOnNhd`: Sokal's theorem under standard Lean axioms
  (plus `DifferentiableOn` corollaries `*_of_differentiableOn`).
- `Complex.analyticZeroLim_one_add_pow`, `Complex.analyticZeroLim_affine_add_pow_ball`,
  `Complex.analyticZeroLim_three_term_non_dom_proportional`: benchmark evaluations.
- `Complex.not_sokal_without_nondeg_divergent`, `Complex.not_sokal_without_nondeg_empty`,
  `Complex.not_sokal_n_one`, `Complex.not_sokal_without_alpha_ne`: sharpness counterexamples.

## References

* Innocent Ndikubwayo, *Around a Conjecture of K. Tran*, arXiv:1910.00278 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology
open Filter Metric Set

namespace Complex

/-! ### Private analytic and topological helpers -/

private lemma continuousOn_fun_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℝ} {U : Set ℂ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun w ↦ ∑ i ∈ s, g i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_fun_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℂ → ℝ} {U : Set ℂ} (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun w ↦ s.sup' hs fun i ↦ g i w) U := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun w ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i ↦ g i w) =
        fun w ↦ g a w ⊔ t.sup' hne fun i ↦ g i w from
      _root_.funext fun _ ↦ Finset.sup'_cons hne _]
    exact (hg a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma differentiableOn_fun_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {U : Set ℂ}
    (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) U) :
    DifferentiableOn ℂ (fun w ↦ ∑ i ∈ s, g i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, g i w) = fun w ↦ g a w + ∑ i ∈ s, g i w from
      _root_.funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma analytic_eqOn_zero_of_ball {D : Set ℂ} (hD_conn : IsPreconnected D)
    {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ D) {c : ℂ} (hc : c ∈ D) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ w ∈ Metric.ball c r, φ w = 0) :
    ∀ w ∈ D, φ w = 0 :=
  fun _ hw ↦ hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD_conn hc
    (Filter.eventually_of_mem (Metric.ball_mem_nhds c hr) hzero) hw

private def MeetsBallsIn (U V : Set ℂ) : Prop :=
  IsOpen V ∧ ∀ c : ℂ, ∀ δ : ℝ, 0 < δ → Metric.ball c δ ⊆ U → (Metric.ball c δ ∩ V).Nonempty

private lemma meetsBallsIn_univ (U : Set ℂ) : MeetsBallsIn U Set.univ :=
  ⟨isOpen_univ, fun c δ hδ _ ↦ ⟨c, Metric.mem_ball_self (x := c) (ε := δ) hδ, trivial⟩⟩

private lemma MeetsBallsIn.inter {U V₁ V₂ : Set ℂ} (h₁ : MeetsBallsIn U V₁)
    (h₂ : MeetsBallsIn U V₂) : MeetsBallsIn U (V₁ ∩ V₂) := by
  refine ⟨h₁.1.inter h₂.1, fun c δ hδ hsub ↦ ?_⟩
  obtain ⟨x, hxball, hx₁⟩ := h₁.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.inter h₁.1) x ⟨hxball, hx₁⟩
  obtain ⟨y, hyball, hy₂⟩ := h₂.2 x δ' hδ' fun t ht ↦ hsub (hsub' ht).1
  exact ⟨y, (hsub' hyball).1, (hsub' hyball).2, hy₂⟩

private lemma meetsBallsIn_biInter {ι : Type*} (s : Finset ι) {U : Set ℂ} {V : ι → Set ℂ}
    (h : ∀ i ∈ s, MeetsBallsIn U (V i)) : MeetsBallsIn U (⋂ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using meetsBallsIn_univ U
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eqOn_of_meetsBallsIn {U V : Set ℂ} (hU : IsOpen U) (hV : MeetsBallsIn U V)
    {f₁ f₂ : ℂ → ℝ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (heq : ∀ w ∈ U ∩ V, f₁ w = f₂ w) : ∀ w ∈ U, f₁ w = f₂ w := by
  intro w hw
  by_contra hne
  let ε : ℝ := dist (f₁ w) (f₂ w) / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  have h2ε : ε + ε = dist (f₁ w) (f₂ w) := add_halves (dist (f₁ w) (f₂ w))
  have hev : ∀ᶠ y in 𝓝 w, y ∈ U ∧ dist (f₁ y) (f₁ w) < ε ∧ dist (f₂ y) (f₂ w) < ε :=
    Filter.Eventually.and (hU.mem_nhds hw)
      ((Metric.tendsto_nhds.mp (hf₁.continuousAt (hU.mem_nhds hw)) ε hε).and
        (Metric.tendsto_nhds.mp (hf₂.continuousAt (hU.mem_nhds hw)) ε hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨y, hyball, hyV⟩ := hV.2 w δ hδ fun t ht ↦ (hball (Metric.mem_ball.mp ht)).1
  obtain ⟨hyU, hd₁, hd₂⟩ := hball (Metric.mem_ball.mp hyball)
  have htri : dist (f₁ w) (f₂ w) ≤ dist (f₁ y) (f₁ w) + dist (f₂ y) (f₂ w) := by
    rw [dist_comm (f₁ y) (f₁ w), ← heq y ⟨hyU, hyV⟩]
    exact dist_triangle (f₁ w) (f₁ y) (f₂ w)
  linarith

private lemma meetsBallsIn_analytic_ne_zero {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) (U : Set ℂ) (hUD : U ⊆ D) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ D) (hφ_ne : ∃ z ∈ D, φ z ≠ 0) :
    MeetsBallsIn U {w ∈ D | φ w ≠ 0} := by
  have hopen : IsOpen {w ∈ D | φ w ≠ 0} := by
    simpa [Set.inter_def] using hφ.continuousOn.isOpen_inter_preimage hD_open isOpen_ne
  refine ⟨hopen, fun c δ hδ hballU ↦ ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcD : c ∈ D := hUD (hballU (Metric.mem_ball_self hδ))
  have hzero : ∀ w ∈ Metric.ball c δ, φ w = 0 := fun w hw ↦ by_contra fun hw0 ↦ by
    have hmem : w ∈ Metric.ball c δ ∩ {w ∈ D | φ w ≠ 0} := ⟨hw, hUD (hballU hw), hw0⟩
    rwa [hemp] at hmem
  obtain ⟨z, hzD, hz_ne⟩ := hφ_ne
  exact hz_ne (analytic_eqOn_zero_of_ball hD_conn hφ hcD hδ hzero z hzD)

private lemma meetsBallsIn_analytic_norm_ne {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) (U : Set ℂ) (hUD : U ⊆ D) {φ ψ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ D) (hψ : AnalyticOnNhd ℂ ψ D) (hψ_ne : ∃ z ∈ D, ψ z ≠ 0)
    (hnonprop : ¬ ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ w ∈ D, φ w = ω * ψ w) :
    MeetsBallsIn U {w ∈ D | ‖φ w‖ ≠ ‖ψ w‖} := by
  have hopen : IsOpen {w ∈ D | ‖φ w‖ ≠ ‖ψ w‖} := by
    have hcont : ContinuousOn (fun w ↦ ‖φ w‖ - ‖ψ w‖) D :=
      hφ.continuousOn.norm.sub hψ.continuousOn.norm
    simpa [Set.inter_def, sub_ne_zero] using
      hcont.isOpen_inter_preimage hD_open (isOpen_ne (x := (0 : ℝ)))
  refine ⟨hopen, fun c δ hδ hballU ↦ ?_⟩
  have hballD : Metric.ball c δ ⊆ D := hballU.trans hUD
  obtain ⟨c', hc'ball, hc'D, hc'ψ⟩ :=
    (meetsBallsIn_analytic_ne_zero hD_open hD_conn (Metric.ball c δ) hballD hψ hψ_ne).2
      c δ hδ Subset.rfl
  have hopen_ball_ne : IsOpen (Metric.ball c δ ∩ {w ∈ D | ψ w ≠ 0}) :=
    Metric.isOpen_ball.inter
      (by simpa [Set.inter_def] using hψ.continuousOn.isOpen_inter_preimage hD_open isOpen_ne)
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp hopen_ball_ne c' ⟨hc'ball, hc'D, hc'ψ⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have heq_norm : ∀ w ∈ Metric.ball c' δ', ‖φ w‖ = ‖ψ w‖ := fun w hw ↦ by_contra fun hne ↦ by
    have hmem : w ∈ Metric.ball c δ ∩ {w ∈ D | ‖φ w‖ ≠ ‖ψ w‖} :=
      ⟨(hsub' hw).1, (hsub' hw).2.1, hne⟩
    rwa [hemp] at hmem
  let F : ℂ → ℂ := fun w ↦ φ w / ψ w
  have hsub'_D : Metric.ball c' δ' ⊆ D := fun w hw ↦ (hsub' hw).2.1
  have hF_diff : DifferentiableOn ℂ F (Metric.ball c' δ') :=
    (hφ.differentiableOn.mono hsub'_D).div (hψ.differentiableOn.mono hsub'_D)
      fun w hw ↦ (hsub' hw).2.2
  have hF_norm : ∀ w ∈ Metric.ball c' δ', ‖F w‖ = 1 := fun w hw ↦ by
    simp [F, heq_norm w hw, norm_ne_zero_iff.mpr (hsub' hw).2.2]
  have hc'_mem : c' ∈ Metric.ball c' δ' := Metric.mem_ball_self hδ'
  have hF_const : Set.EqOn F (Function.const ℂ (F c')) (Metric.ball c' δ') :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball c' δ').isPreconnected
      Metric.isOpen_ball hF_diff hc'_mem fun w hw ↦ by
        simp [Function.comp_apply, hF_norm w hw, hF_norm c' hc'_mem]
  have hzero_ball : ∀ w ∈ Metric.ball c' δ', φ w - F c' * ψ w = 0 := fun w hw ↦ by
    have hFw : φ w / ψ w = F c' := hF_const hw
    rw [← div_mul_cancel₀ (φ w) (hsub' hw).2.2, hFw, sub_self]
  refine hnonprop ⟨F c', hF_norm c' hc'_mem, fun w hw ↦ sub_eq_zero.mp ?_⟩
  exact analytic_eqOn_zero_of_ball hD_conn (hφ.sub (analyticOnNhd_const.mul hψ))
    hc'D hδ' hzero_ball w hw

private lemma norm_limit_eq_of_unique_dominant {n : ℕ} (α β : Fin n → ℂ → ℂ) (w : ℂ)
    {ν : ℕ → ℕ} (hν : Tendsto ν Filter.atTop Filter.atTop) {u : ℕ → ℂ} {L_lim : ℝ}
    (hu : Tendsto (fun m ↦ ‖u m‖) Filter.atTop (𝓝 L_lim))
    (hpow : ∀ m, u m ^ ν m = ∑ l : Fin n, α l w * β l w ^ ν m)
    {jstar : Fin n} (hα_ne : α jstar w ≠ 0) (hβ_pos : 0 < ‖β jstar w‖)
    (hdom : ∀ l : Fin n, l ≠ jstar → ‖β l w‖ < ‖β jstar w‖) :
    L_lim = ‖β jstar w‖ := by
  classical
  let L : ℝ := ‖β jstar w‖
  have hL_pos : 0 < L := hβ_pos
  have hL_lim_nn : 0 ≤ L_lim := ge_of_tendsto' hu fun m ↦ norm_nonneg _
  rcases lt_trichotomy L_lim L with hlt | heq | hgt
  · exfalso
    let μ : ℝ := (L_lim + L) / 2
    have hμ_gt : L_lim < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L := by dsimp [μ]; linarith
    have hμ_nn : 0 ≤ μ := by dsimp [μ]; linarith
    have hu_le : ∀ᶠ m in Filter.atTop, ‖u m‖ ≤ μ :=
      (hu.eventually (gt_mem_nhds hμ_gt)).mono fun m hm ↦ hm.le
    have htail_zero : Tendsto
        (fun k : ℕ ↦ ∑ l ∈ Finset.univ.erase jstar, ‖α l w‖ * (‖β l w‖ / L) ^ k)
        Filter.atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.univ.erase jstar)]
      exact tendsto_finsetSum (Finset.univ.erase jstar) fun l hl ↦ by
        have hratio : ‖β l w‖ / L < 1 :=
          (div_lt_one hL_pos).mpr (hdom l (Finset.ne_of_mem_erase hl))
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (norm_nonneg _) hL_pos.le) hratio).const_mul ‖α l w‖
    let a : ℝ := ‖α jstar w‖
    have ha_pos : 0 < a := norm_pos_iff.mpr hα_ne
    have htail_small := (htail_zero.comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    have hμL_small := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_nn hL_pos.le)
      ((div_lt_one hL_pos).mpr hμ_lt)).comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := (hu_le.and (htail_small.and hμL_small)).exists
    have hsplit : u m ^ ν m = α jstar w * β jstar w ^ ν m +
        ∑ l ∈ Finset.univ.erase jstar, α l w * β l w ^ ν m := by
      rw [hpow m, ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    have hLpow_pos : 0 < L ^ ν m := pow_pos hL_pos (ν m)
    dsimp only [Function.comp_apply] at hm₂ hm₃
    have hrem_lt : ‖∑ l ∈ Finset.univ.erase jstar, α l w * β l w ^ ν m‖ <
        (a / 2) * L ^ ν m := by
      refine ((norm_sum_le _ _).trans ?_).trans_lt (mul_lt_mul_of_pos_right hm₂ hLpow_pos)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ le_of_eq ?_
      rw [norm_mul, norm_pow, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hL_pos.ne')]
    have hlow : (a / 2) * L ^ ν m ≤ ‖u m ^ ν m‖ := by
      have htri := norm_sub_norm_le (α jstar w * β jstar w ^ ν m)
        (-∑ l ∈ Finset.univ.erase jstar, α l w * β l w ^ ν m)
      rw [sub_neg_eq_add, ← hsplit, norm_neg, norm_mul, norm_pow] at htri
      dsimp [a, L]; linarith
    have hle : a / 2 ≤ (μ / L) ^ ν m := by
      rw [div_pow, le_div_iff₀ hLpow_pos]
      exact hlow.trans ((norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) hm₁ (ν m)))
    dsimp [a, L] at hm₃ hle; linarith
  · exact heq
  · exfalso
    let μ : ℝ := (L + L_lim) / 2
    have hμ_gt : L < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L_lim := by dsimp [μ]; linarith
    have hμ_pos : 0 < μ := by dsimp [μ]; linarith
    have hu_ge := (hu.eventually (lt_mem_nhds hμ_lt)).mono fun m hm ↦ hm.le
    let A : ℝ := 1 + ∑ l : Fin n, ‖α l w‖
    have hLμ_zero : Tendsto (fun m ↦ A * (L / μ) ^ ν m) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hL_pos.le hμ_pos.le)
        ((div_lt_one hμ_pos).mpr hμ_gt)).comp hν).const_mul A
    obtain ⟨m, hm₁, hm₂⟩ := (hu_ge.and (hLμ_zero.eventually (gt_mem_nhds zero_lt_one))).exists
    have hμpow_pos : 0 < μ ^ ν m := pow_pos hμ_pos (ν m)
    have hlow : μ ^ ν m ≤ ‖u m ^ ν m‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ hμ_pos.le hm₁ (ν m)
    have hupp : ‖u m ^ ν m‖ ≤ A * L ^ ν m := by
      rw [hpow m]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun l ↦ ‖α l w‖ * L ^ ν m) fun l _ ↦ ?_).trans ?_)
      · rw [norm_mul, norm_pow]
        have hle_L : ‖β l w‖ ≤ L := if hlj : l = jstar then hlj ▸ le_rfl else (hdom l hlj).le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_L _) (norm_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (pow_nonneg hL_pos.le _)
    have hge : 1 ≤ A * (L / μ) ^ ν m := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ hμpow_pos, one_mul]
      exact hlow.trans hupp
    have hm₂' : A * (L / μ) ^ ν m < 1 := hm₂
    linarith

/-! ### Forward and backward steps of Sokal's theorem -/

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : ∃ i : Fin n, i ≠ j := by
  by_cases hj : j.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hval : 1 = j.val := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    have hval : 0 = j.val := congrArg Fin.val h
    exact hj hval.symm

private lemma exists_nhds_strict_dominant {n : ℕ} (hn : 2 ≤ n) {D : Set ℂ} (hD_open : IsOpen D)
    (β : Fin n → ℂ → ℂ) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D) {z : ℂ} (hz : z ∈ D)
    {jstar : Fin n} (hstrict : ∀ i : Fin n, i ≠ jstar → ‖β i z‖ < ‖β jstar z‖) :
    ∃ (θ r : ℝ), 0 < θ ∧ θ < 1 ∧ 0 < r ∧ Metric.ball z r ⊆ D ∧
      ∀ w ∈ Metric.ball z r, 0 < ‖β jstar w‖ ∧
        ∀ i ∈ Finset.univ.erase jstar, ‖β i w‖ < θ * ‖β jstar w‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_ne_fin hn jstar
  have hM_pos : 0 < ‖β jstar z‖ := (norm_nonneg _).trans_lt (hstrict i₀ hi₀)
  have herase_ne : (Finset.univ.erase jstar).Nonempty :=
    ⟨i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩⟩
  let m₁ : ℝ := (Finset.univ.erase jstar).sup' herase_ne fun i ↦ ‖β i z‖
  have hm₁_lt : m₁ < ‖β jstar z‖ :=
    (Finset.sup'_lt_iff herase_ne).mpr fun i hi ↦ hstrict i (Finset.ne_of_mem_erase hi)
  have hm₁_nn : 0 ≤ m₁ := (norm_nonneg _).trans
    (Finset.le_sup' (fun i ↦ ‖β i z‖) (Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩))
  let θ : ℝ := (m₁ / ‖β jstar z‖ + 1) / 2
  have hdiv_lt : m₁ / ‖β jstar z‖ < 1 := (div_lt_one hM_pos).mpr hm₁_lt
  have hdiv_nn : 0 ≤ m₁ / ‖β jstar z‖ := div_nonneg hm₁_nn hM_pos.le
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hev_dom : ∀ᶠ w in 𝓝 z, ∀ i ∈ Finset.univ.erase jstar, ‖β i w‖ < θ * ‖β jstar w‖ := by
    rw [Finset.eventually_all]
    intro i hi
    have hi_le : ‖β i z‖ ≤ m₁ := Finset.le_sup' (fun l ↦ ‖β l z‖) hi
    have hz_lt : ‖β i z‖ < θ * ‖β jstar z‖ :=
      hi_le.trans_lt ((div_lt_iff₀ hM_pos).mp (by dsimp [θ]; linarith))
    exact ((hβ_an i z hz).continuousAt.norm).eventually_lt
      ((hβ_an jstar z hz).continuousAt.norm.const_mul θ) hz_lt
  have hev_all : ∀ᶠ w in 𝓝 z, w ∈ D ∧ 0 < ‖β jstar w‖ ∧
      ∀ i ∈ Finset.univ.erase jstar, ‖β i w‖ < θ * ‖β jstar w‖ :=
    Filter.Eventually.and (hD_open.mem_nhds hz)
      ((((hβ_an jstar z hz).continuousAt.norm).eventually (lt_mem_nhds hM_pos)).and hev_dom)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  exact ⟨θ, r, hθ_pos, hθ_lt, hr, fun w hw ↦ (hball (Metric.mem_ball.mp hw)).1,
    fun w hw ↦ (hball (Metric.mem_ball.mp hw)).2⟩

private lemma sokal_forward {D : Set ℂ} (hD_open : IsOpen D) {n : ℕ} (hn : 2 ≤ n)
    (α β : Fin n → ℂ → ℂ) (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D)
    (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D) {z : ℂ} (hz : z ∈ D)
    (hnot : ¬ ((∃ i : Fin n, (∀ j : Fin n, j ≠ i → ‖β j z‖ < ‖β i z‖) ∧ α i z = 0) ∨
      (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ l : Fin n, ‖β l z‖ ≤ ‖β i z‖))) :
    z ∉ analyticZeroLimsup D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) := by
  classical
  obtain ⟨jstar, -, hjmax⟩ := Finset.exists_max_image Finset.univ
    (fun l : Fin n ↦ ‖β l z‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstrict : ∀ i : Fin n, i ≠ jstar → ‖β i z‖ < ‖β jstar z‖ := fun i hij ↦
    (lt_or_eq_of_le (hjmax i (Finset.mem_univ i))).resolve_right fun heq ↦
      hnot (Or.inr ⟨i, jstar, hij, heq,
        fun l ↦ (hjmax l (Finset.mem_univ l)).trans_eq heq.symm⟩)
  have hα_ne : α jstar z ≠ 0 := fun hroot ↦ hnot (Or.inl ⟨jstar, hstrict, hroot⟩)
  obtain ⟨θ, r₁, hθ_pos, hθ_lt, hr₁, _, hdom_ball⟩ :=
    exists_nhds_strict_dominant hn hD_open β hβ_an hz hstrict
  let c : ℝ := ‖α jstar z‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hα_ne)
  let A : ℝ := 1 + ∑ i : Fin n, ‖α i z‖
  have hA_pos : 0 < A := by
    have : 0 ≤ ∑ i : Fin n, ‖α i z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [A]; linarith
  have hev_A : ∀ᶠ w in 𝓝 z, ∀ i : Fin n, ‖α i w‖ < A := by
    rw [eventually_all]
    intro i
    have hle : ‖α i z‖ ≤ ∑ l : Fin n, ‖α l z‖ :=
      Finset.single_le_sum (f := fun l ↦ ‖α l z‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact ((hα_an i z hz).continuousAt.norm).eventually (gt_mem_nhds (by dsimp [A]; linarith))
  obtain ⟨r₂, hr₂, hα_ball⟩ := Metric.eventually_nhds_iff.mp
    ((((hα_an jstar z hz).continuousAt.norm).eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hα_ne)))).and hev_A)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hpow_zero : Tendsto (fun m : ℕ ↦ (n : ℝ) * A * θ ^ m) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).const_mul ((n : ℝ) * A)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hc_pos))
  have hne_zero : ∀ m ≥ N₀, ∀ w ∈ Metric.ball z r, ∑ i : Fin n, α i w * β i w ^ m ≠ 0 := by
    intro m hm w hw
    obtain ⟨hβw, hdomw⟩ := hdom_ball w (Metric.ball_subset_ball (min_le_left _ _) hw)
    obtain ⟨hαw, hAw⟩ := hα_ball ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
    have hsplit : ∑ i : Fin n, α i w * β i w ^ m = α jstar w * β jstar w ^ m +
        ∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    have hrem : ‖∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m‖ ≤
        (n : ℝ) * A * θ ^ m * ‖β jstar w‖ ^ m := by
      calc
        ‖∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m‖
            ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * ‖β i w‖ ^ m :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ _i ∈ Finset.univ.erase jstar, A * (θ * ‖β jstar w‖) ^ m :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul (hAw i).le
                (pow_le_pow_left₀ (norm_nonneg _) (hdomw i hi).le m)
                (pow_nonneg (norm_nonneg _) m) hA_pos.le
        _ ≤ (n : ℝ) * (A * (θ * ‖β jstar w‖) ^ m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast
                (Finset.card_le_univ (Finset.univ.erase jstar)).trans_eq (Fintype.card_fin n)
        _ = (n : ℝ) * A * θ ^ m * ‖β jstar w‖ ^ m := by rw [mul_pow]; ring
    have hpow_pos : 0 < ‖β jstar w‖ ^ m := pow_pos hβw m
    have hlt_main : ‖∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m‖ <
        ‖α jstar w * β jstar w ^ m‖ :=
      hrem.trans_lt ((mul_lt_mul_of_pos_right (hN₀ m hm) hpow_pos).trans
        ((mul_lt_mul_of_pos_right hαw hpow_pos).trans_eq (by rw [norm_mul, norm_pow])))
    intro heval0
    rw [hsplit] at heval0
    have hnorm_eq : ‖α jstar w * β jstar w ^ m‖ =
        ‖∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m‖ := by
      rw [eq_neg_of_add_eq_zero_left heval0, norm_neg]
    exact hlt_main.ne hnorm_eq.symm
  intro hz_mem
  have hev : ∀ᶠ m in Filter.atTop, ¬ ∃ w ∈ Metric.ball z r ∩ D,
      ∑ i : Fin n, α i w * β i w ^ m = 0 :=
    Filter.eventually_atTop.mpr ⟨N₀, fun m hm ⟨w, hw, hw0⟩ ↦ hne_zero m hm w hw.1 hw0⟩
  exact (Filter.not_frequently.mpr hev) (hz_mem.2 (Metric.ball z r) (Metric.ball_mem_nhds z hr))

private lemma extract_zero_free_ball_of_not_mem_analyticZeroLiminf {D : Set ℂ} (hD_open : IsOpen D)
    {f : ℕ → ℂ → ℂ} {z : ℂ} (hz : z ∈ D) (hznot : z ∉ analyticZeroLiminf D f) :
    ∃ (ψ : ℕ → ℕ) (r₀ : ℝ), StrictMono ψ ∧ (∀ m, 1 ≤ ψ m) ∧ 0 < r₀ ∧
      Metric.ball z r₀ ⊆ D ∧ ∀ m, ∀ w ∈ Metric.ball z r₀, f (ψ m) w ≠ 0 := by
  have hnot_all : ¬ ∀ U ∈ 𝓝 z, ∀ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0 :=
    fun h ↦ hznot ⟨hz, h⟩
  push Not at hnot_all
  obtain ⟨U, hU, hfreq⟩ := hnot_all
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hD_open.mem_nhds hz))
  obtain ⟨ψ₀, hψ₀_mono, hψ₀_ne⟩ :=
    Filter.extraction_of_frequently_atTop (hfreq.mono fun m hm w hw ↦ hm w (hball hw))
  exact ⟨fun m ↦ ψ₀ (m + 1), r₀, fun a b hab ↦ hψ₀_mono (Nat.add_lt_add_right hab 1),
    fun m ↦ (Nat.le_add_left 1 m).trans (hψ₀_mono.id_le (m + 1)), hr₀,
    fun w hw ↦ (hball hw).2, fun m ↦ hψ₀_ne (m + 1)⟩

private lemma sokal_backward_case_two {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ w ∈ D, α i w ≠ 0) {z : ℂ} (hz : z ∈ D) {ψ : ℕ → ℕ} {r₀ : ℝ}
    (hψ_mono : StrictMono ψ) (hr₀ : 0 < r₀)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r₀, ∑ j : Fin n, α j w * β j w ^ ψ m ≠ 0)
    {jstar : Fin n} (hstrict : ∀ i : Fin n, i ≠ jstar → ‖β i z‖ < ‖β jstar z‖)
    (hroot : α jstar z = 0) : False := by
  classical
  have hα_punct : ∀ᶠ w in 𝓝[≠] z, α jstar w ≠ 0 := by
    rcases (hα_an jstar z hz).eventually_eq_zero_or_eventually_ne_zero with hev0 | hpunct
    · exfalso
      obtain ⟨w, hwD, hw_ne⟩ := hα_ne jstar
      exact hw_ne ((hα_an jstar).eqOn_zero_of_preconnected_of_eventuallyEq_zero hD_conn hz hev0 hwD)
    · exact hpunct
  obtain ⟨r₁, hr₁, hα_ne_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hα_punct)
  obtain ⟨θ, r₂, hθ_pos, hθ_lt, hr₂, hr₂_D, hdom_ball⟩ :=
    exists_nhds_strict_dominant hn hD_open β hβ_an hz hstrict
  let r : ℝ := min r₀ (min r₁ r₂) / 2
  have hmin_pos : 0 < min r₀ (min r₁ r₂) := lt_min hr₀ (lt_min hr₁ hr₂)
  have hr_pos : 0 < r := half_pos hmin_pos
  have hr_lt₀ : r < r₀ := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hr_lt₁ : r < r₁ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt₂ : r < r₂ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcl_sub_r₂ : Metric.closedBall z r ⊆ Metric.ball z r₂ := Metric.closedBall_subset_ball hr_lt₂
  have hcl_sub_D : Metric.closedBall z r ⊆ D := hcl_sub_r₂.trans hr₂_D
  have hsphere_ne : (Metric.sphere z r).Nonempty := ⟨z + (r : ℂ), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]⟩
  have hsph_sub_D : Metric.sphere z r ⊆ D := Metric.sphere_subset_closedBall.trans hcl_sub_D
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_sphere z r).exists_isMinOn hsphere_ne
    (f := fun w ↦ ‖α jstar w‖) ((hα_an jstar).continuousOn.mono hsph_sub_D).norm
  let δ : ℝ := ‖α jstar w_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hα_ne_ball
    ((Metric.mem_sphere.mp hw_min_mem).trans_lt hr_lt₁) (ne_of_mem_sphere hw_min_mem hr_pos.ne'))
  obtain ⟨w_max, -, hw_max⟩ := (isCompact_sphere z r).exists_isMaxOn hsphere_ne
    (f := fun w ↦ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖)
    (continuousOn_fun_sum (Finset.univ.erase jstar) fun i _ ↦
      ((hα_an i).continuousOn.mono hsph_sub_D).norm)
  let A : ℝ := 1 + ∑ i ∈ Finset.univ.erase jstar, ‖α i w_max‖
  have hpow_zero : Tendsto (fun m ↦ A * θ ^ ψ m) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).comp
      hψ_mono.tendsto_atTop).const_mul A
  obtain ⟨m, hm⟩ := (hpow_zero.eventually (gt_mem_nhds hδ_pos)).exists
  let F : ℂ → ℂ := α jstar
  let Gm : ℂ → ℂ := fun w ↦ ∑ i ∈ Finset.univ.erase jstar, α i w * (β i w / β jstar w) ^ ψ m
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall z r) := (hα_an jstar).mono hcl_sub_D
  have hGm_diff : DifferentiableOn ℂ Gm (Metric.ball z r₂) :=
    differentiableOn_fun_sum (Finset.univ.erase jstar) fun i _ ↦
      ((hα_an i).differentiableOn.mono hr₂_D).mul
        ((((hβ_an i).differentiableOn.mono hr₂_D).div
          ((hβ_an jstar).differentiableOn.mono hr₂_D)
          fun w hw ↦ norm_pos_iff.mp (hdom_ball w hw).1).pow (ψ m))
  have hGm_an : AnalyticOnNhd ℂ Gm (Metric.closedBall z r) :=
    (hGm_diff.analyticOnNhd Metric.isOpen_ball).mono hcl_sub_r₂
  have hsphere_lt : ∀ w ∈ Metric.sphere z r, ‖Gm w‖ < ‖F w‖ := by
    intro w hw
    obtain ⟨hβw_pos, hdomw⟩ :=
      hdom_ball w (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hr_lt₂))
    have hsum_le : ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ ≤ A := by
      have hle := (hw_max hw).out; dsimp [A]; linarith
    calc
      ‖Gm w‖ ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * ‖β i w / β jstar w‖ ^ ψ m :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * θ ^ ψ m :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _)
                (by rw [norm_div, div_le_iff₀ hβw_pos]; exact (hdomw i hi).le) _)
              (norm_nonneg _)
      _ = (∑ i ∈ Finset.univ.erase jstar, ‖α i w‖) * θ ^ ψ m := (Finset.sum_mul _ _ _).symm
      _ ≤ A * θ ^ ψ m := mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hθ_pos.le _)
      _ < δ := hm
      _ ≤ ‖F w‖ := hw_min hw
  obtain ⟨w, hw_ball, hw_add⟩ := (TauCeti.rouche_add_exists_eq_zero_iff hF_an hGm_an hsphere_lt).mp
    ⟨z, Metric.mem_ball_self hr_pos, hroot⟩
  have hβw_ne : β jstar w ≠ 0 :=
    norm_pos_iff.mp (hdom_ball w (Metric.ball_subset_ball hr_lt₂.le hw_ball)).1
  have heval_eq : ∑ j : Fin n, α j w * β j w ^ ψ m = (F w + Gm w) * β jstar w ^ ψ m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    simp only [F, Gm, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hβw_ne)]
  exact hzero_free m w (Metric.ball_subset_ball hr_lt₀.le hw_ball)
    (by rw [heval_eq, hw_add, zero_mul])

private lemma exists_montel_root_limit {D : Set ℂ} {n : ℕ} (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (z : ℂ) {r : ℝ} (hr_pos : 0 < r) (hcl_D : Metric.closedBall z r ⊆ D)
    {ψ : ℕ → ℕ} (hψ_ge : ∀ m, 1 ≤ ψ m)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r, ∑ j : Fin n, α j w * β j w ^ ψ m ≠ 0) :
    ∃ (G : ℕ → ℂ → ℂ) (φ : ℕ → ℕ) (g : ℂ → ℂ),
      (∀ m, Set.EqOn (fun w ↦ G m w ^ ψ m)
        (fun w ↦ ∑ j : Fin n, α j w * β j w ^ ψ m) (Metric.ball z r)) ∧
      StrictMono φ ∧ DifferentiableOn ℂ g (Metric.ball z r) ∧
      TendstoLocallyUniformlyOn (fun m ↦ G (φ m)) g Filter.atTop (Metric.ball z r) := by
  let U : Set ℂ := Metric.ball z r
  let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ j : Fin n, α j w * β j w ^ m
  have hU_D : U ⊆ D := Metric.ball_subset_closedBall.trans hcl_D
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U :=
      (convex_ball z r).contractibleSpace ⟨z, Metric.mem_ball_self hr_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  have hroot_exists : ∀ m : ℕ, ∃ gm : ℂ → ℂ,
      DifferentiableOn ℂ gm U ∧ Set.EqOn (fun w ↦ gm w ^ ψ m) (f (ψ m)) U := fun m ↦ by
    have hfm_diff : DifferentiableOn ℂ (f (ψ m)) U := differentiableOn_fun_sum Finset.univ fun j _ ↦
      ((hα_an j).differentiableOn.mono hU_D).mul (((hβ_an j).differentiableOn.mono hU_D).pow _)
    have hfm_ne : (0 : ℂ) ∉ f (ψ m) '' U := by
      rintro ⟨w, hw, hw0⟩; exact hzero_free m w hw hw0
    exact TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball hfm_diff hfm_ne
      (by have := hψ_ge m; omega)
  choose G hG_diff hG_pow using hroot_exists
  obtain ⟨wα, -, hwα_max⟩ := (isCompact_closedBall z r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin n, ‖α l w‖)
    (continuousOn_fun_sum Finset.univ fun l _ ↦ ((hα_an l).continuousOn.mono hcl_D).norm)
  obtain ⟨wβ, -, hwβ_max⟩ := (isCompact_closedBall z r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin n, ‖β l w‖)
    (continuousOn_fun_sum Finset.univ fun l _ ↦ ((hβ_an l).continuousOn.mono hcl_D).norm)
  let Cα : ℝ := 1 + ∑ l : Fin n, ‖α l wα‖
  let Cβ : ℝ := 1 + ∑ l : Fin n, ‖β l wβ‖
  have hCα_ge : 1 ≤ Cα := by
    have : 0 ≤ ∑ l : Fin n, ‖α l wα‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [Cα]; linarith
  have hCβ_ge : 1 ≤ Cβ := by
    have : 0 ≤ ∑ l : Fin n, ‖β l wβ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [Cβ]; linarith
  let B : ℝ := Cα * Cβ
  have hG_bound : ∀ m : ℕ, ∀ w ∈ U, ‖G m w‖ ≤ B := fun m w hw ↦ by
    have hw_cl : w ∈ Metric.closedBall z r := Metric.ball_subset_closedBall hw
    have hsum_α : ∑ l : Fin n, ‖α l w‖ ≤ Cα := by
      have hle := (hwα_max hw_cl).out; dsimp [Cα]; linarith
    have h_each_β : ∀ l : Fin n, ‖β l w‖ ≤ Cβ := fun l ↦ by
      have h1 := Finset.single_le_sum (f := fun i ↦ ‖β i w‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
      have h2 := (hwβ_max hw_cl).out; dsimp [Cβ]; linarith
    have hCβ_nn : 0 ≤ Cβ := zero_le_one.trans hCβ_ge
    have hGw : G m w ^ ψ m = f (ψ m) w := hG_pow m hw
    have hpow_le : ‖G m w‖ ^ ψ m ≤ B ^ ψ m := by
      rw [← norm_pow, hGw]
      calc
        ‖f (ψ m) w‖ ≤ ∑ l : Fin n, ‖α l w‖ * ‖β l w‖ ^ ψ m :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ l : Fin n, ‖α l w‖ * Cβ ^ ψ m :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (h_each_β l) _) (norm_nonneg _)
        _ = (∑ l : Fin n, ‖α l w‖) * Cβ ^ ψ m := (Finset.sum_mul _ _ _).symm
        _ ≤ Cα * Cβ ^ ψ m := mul_le_mul_of_nonneg_right hsum_α (pow_nonneg hCβ_nn _)
        _ ≤ Cα ^ ψ m * Cβ ^ ψ m := mul_le_mul_of_nonneg_right
              (by simpa using pow_le_pow_right₀ hCα_ge (hψ_ge m)) (pow_nonneg hCβ_nn _)
        _ = B ^ ψ m := by rw [← mul_pow]
    exact le_of_pow_le_pow_left₀ (by have := hψ_ge m; omega)
      (mul_nonneg (zero_le_one.trans hCα_ge) hCβ_nn) hpow_le
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_conv⟩ := TauCeti.montel Metric.isOpen_ball hG_diff
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le hG_bound)
  exact ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩

private lemma sokal_backward_case_one {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ w ∈ D, α i w ≠ 0) (hβ_ne : ∀ i, ∃ w ∈ D, β i w ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ w ∈ D, β i w = ω * β i' w) ∧
      (interior {w ∈ D | ∀ j : Fin n, ‖β j w‖ ≤ ‖β i w‖}).Nonempty)
    {z : ℂ} (hz : z ∈ D) {ψ : ℕ → ℕ} {r₀ : ℝ} (hψ_mono : StrictMono ψ)
    (hψ_ge : ∀ m, 1 ≤ ψ m) (hr₀ : 0 < r₀) (hball_D : Metric.ball z r₀ ⊆ D)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r₀, ∑ j : Fin n, α j w * β j w ^ ψ m ≠ 0)
    {i₀ j₀ : Fin n} (hij₀ : i₀ ≠ j₀) (heq₀ : ‖β i₀ z‖ = ‖β j₀ z‖)
    (hmax₀ : ∀ l : Fin n, ‖β l z‖ ≤ ‖β i₀ z‖) : False := by
  classical
  let M : ℝ := ‖β i₀ z‖
  rcases eq_or_lt_of_le (norm_nonneg (β i₀ z)) with hM0 | hM_pos
  · have hall0 : ∀ l : Fin n, β l z = 0 := fun l ↦
      norm_eq_zero.mp (le_antisymm ((hmax₀ l).trans_eq hM0.symm) (norm_nonneg _))
    exact hzero_free 0 z (Metric.mem_ball_self hr₀)
      (by simp [hall0, zero_pow (by have := hψ_ge 0; omega : ψ 0 ≠ 0)])
  · let S : Finset (Fin n) := Finset.univ.filter fun l ↦ ‖β l z‖ = M
    have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq₀.symm⟩
    have hSne : S.Nonempty := ⟨i₀, hi₀S⟩
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let m_sub : ℝ := Finset.univ.sup' huniv_ne fun l ↦ if l ∈ S then (0 : ℝ) else ‖β l z‖
    have hm_sub_nn : 0 ≤ m_sub := by
      simpa [hi₀S] using Finset.le_sup'
        (fun l ↦ if l ∈ S then (0 : ℝ) else ‖β l z‖) (Finset.mem_univ i₀)
    have hm_sub_lt : m_sub < M := (Finset.sup'_lt_iff huniv_ne).mpr fun l _ ↦ by
      by_cases hlS : l ∈ S
      · simp only [hlS, ↓reduceIte]; exact hM_pos
      · simp only [hlS, ↓reduceIte]
        exact lt_of_le_of_ne (hmax₀ l) fun h ↦ hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
    let M' : ℝ := (m_sub + M) / 2
    let M₁ : ℝ := (M' + M) / 2
    have hM'_pos : 0 < M' := by dsimp [M']; linarith
    have hM'_lt : M' < M := by dsimp [M']; linarith
    have hM₁_gt : M' < M₁ := by dsimp [M₁]; linarith
    have hM₁_pos : 0 < M₁ := hM'_pos.trans hM₁_gt
    have hev_S : ∀ᶠ w in 𝓝 z, ∀ l ∈ S, M₁ < ‖β l w‖ := by
      rw [Finset.eventually_all]
      intro l hl
      have hlz : M₁ < ‖β l z‖ := by rw [(Finset.mem_filter.mp hl).2]; dsimp [M₁]; linarith
      exact ((hβ_an l z hz).continuousAt.norm).eventually (lt_mem_nhds hlz)
    have hev_Sc : ∀ᶠ w in 𝓝 z, ∀ l ∉ S, ‖β l w‖ < M' := by
      have hsub : ∀ᶠ w in 𝓝 z, ∀ l ∈ Sᶜ, ‖β l w‖ < M' := by
        rw [Finset.eventually_all]
        intro l hl
        have hle : ‖β l z‖ ≤ m_sub := by
          simpa [Finset.mem_compl.mp hl] using Finset.le_sup'
            (fun i ↦ if i ∈ S then (0 : ℝ) else ‖β i z‖) (Finset.mem_univ l)
        exact ((hβ_an l z hz).continuousAt.norm).eventually
          (gt_mem_nhds (by dsimp [M']; linarith))
      exact hsub.mono fun w hw l hl ↦ hw l (Finset.mem_compl.mpr hl)
    obtain ⟨r₁, hr₁, hsep_ball⟩ := Metric.eventually_nhds_iff.mp (hev_S.and hev_Sc)
    let r : ℝ := min r₀ r₁ / 2
    have hr_pos : 0 < r := half_pos (lt_min hr₀ hr₁)
    have hr_lt₀ : r < r₀ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_left _ _)
    have hr_lt₁ : r < r₁ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_right _ _)
    let U : Set ℂ := Metric.ball z r
    have hcl_sub_D : Metric.closedBall z r ⊆ D :=
      (Metric.closedBall_subset_ball hr_lt₀).trans hball_D
    have hU_D : U ⊆ D := Metric.ball_subset_closedBall.trans hcl_sub_D
    have hz_U : z ∈ U := Metric.mem_ball_self hr_pos
    have hS_lower : ∀ l ∈ S, ∀ w ∈ U, M₁ < ‖β l w‖ := fun l hl w hw ↦
      (hsep_ball ((Metric.mem_ball.mp hw).trans hr_lt₁)).1 l hl
    have hSc_upper : ∀ l ∉ S, ∀ w ∈ U, ‖β l w‖ < M' := fun l hl w hw ↦
      (hsep_ball ((Metric.mem_ball.mp hw).trans hr_lt₁)).2 l hl
    obtain ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩ := exists_montel_root_limit α β
      hα_an hβ_an z hr_pos hcl_sub_D hψ_ge fun m w hw ↦
        hzero_free m w (Metric.ball_subset_ball hr_lt₀.le hw)
    let allPairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter
      fun p ↦ ¬ ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ w ∈ D, β p.1 w = ω * β p.2 w
    let D_good : Set ℂ :=
      (⋂ l ∈ (Finset.univ : Finset (Fin n)), {w ∈ D | α l w ≠ 0}) ∩
        ⋂ p ∈ allPairs, {w ∈ D | ‖β p.1 w‖ ≠ ‖β p.2 w‖}
    have hD_meets : MeetsBallsIn U D_good :=
      (meetsBallsIn_biInter Finset.univ fun l _ ↦
        meetsBallsIn_analytic_ne_zero hD_open hD_conn U hU_D (hα_an l) (hα_ne l)).inter
        (meetsBallsIn_biInter allPairs fun p hp ↦
          meetsBallsIn_analytic_norm_ne hD_open hD_conn U hU_D (hβ_an p.1) (hβ_an p.2)
            (hβ_ne p.2) (Finset.mem_filter.mp hp).2)
    let Φ : ℂ → ℝ := fun w ↦ S.sup' hSne fun l ↦ ‖β l w‖
    have hg_eq_on_D : ∀ w ∈ U ∩ D_good, ‖g w‖ = Φ w := by
      intro w ⟨hwU, hwD_α, hwD_pair⟩
      have hwD : w ∈ D := hU_D hwU
      obtain ⟨jstar, hjstarS, hjstar_max⟩ :=
        Finset.exists_max_image S (fun l ↦ ‖β l w‖) hSne
      have hΦw : Φ w = ‖β jstar w‖ :=
        le_antisymm ((Finset.sup'_le_iff hSne _).mpr hjstar_max)
          (Finset.le_sup' (fun l ↦ ‖β l w‖) hjstarS)
      rw [hΦw]
      have hdom_w : ∀ l : Fin n, l ≠ jstar → ‖β l w‖ < ‖β jstar w‖ := by
        intro l hlj
        by_cases hlS : l ∈ S
        · by_cases hprop : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ y ∈ D, β l y = ω * β jstar y
          · exfalso
            obtain ⟨ω, hω_norm, hω_eq⟩ := hprop
            let C : Finset (Fin n) := Finset.univ.filter
              fun j' ↦ ∃ ω' : ℂ, ‖ω'‖ = 1 ∧ ∀ y ∈ D, β j' y = ω' * β jstar y
            have hC_lt : ∀ i ∉ C, ‖β i w‖ < ‖β jstar w‖ := fun i hiC ↦ by
              by_cases hiS : i ∈ S
              · have hp_mem : (i, jstar) ∈ allPairs := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                    fun h ↦ hiC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
                exact lt_of_le_of_ne (hjstar_max i hiS)
                  ((mem_iInter₂.mp hwD_pair) (i, jstar) hp_mem).2
              · exact (hSc_upper i hiS w hwU).trans (hM₁_gt.trans (hS_lower jstar hjstarS w hwU))
            have hev_dom_w : ∀ᶠ y in 𝓝 w, y ∈ D ∧ ∀ i ∈ Cᶜ, ‖β i y‖ < ‖β jstar y‖ := by
              refine Filter.Eventually.and (IsOpen.mem_nhds hD_open hwD) ?_
              rw [Finset.eventually_all]
              intro i hi
              exact ((hβ_an i w hwD).continuousAt.norm).eventually_lt
                ((hβ_an jstar w hwD).continuousAt.norm) (hC_lt i (Finset.mem_compl.mp hi))
            obtain ⟨δ, hδ_pos, hball_dom⟩ := Metric.eventually_nhds_iff.mp hev_dom_w
            have hball_sub_dom :
                Metric.ball w δ ⊆ {y ∈ D | ∀ j : Fin n, ‖β j y‖ ≤ ‖β l y‖} := by
              intro y hy
              obtain ⟨hyD, hy_lt⟩ := hball_dom (Metric.mem_ball.mp hy)
              refine ⟨hyD, fun j ↦ ?_⟩
              rw [hω_eq y hyD, norm_mul, hω_norm, one_mul]
              by_cases hjC : j ∈ C
              · obtain ⟨ω', hω'_norm, hω'_eq⟩ := (Finset.mem_filter.mp hjC).2
                rw [hω'_eq y hyD, norm_mul, hω'_norm, one_mul]
              · exact (hy_lt j (Finset.mem_compl.mpr hjC)).le
            exact hnondeg ⟨l, jstar, ω, hlj, hω_norm, hω_eq,
              ⟨w, (interior_maximal hball_sub_dom Metric.isOpen_ball)
                (Metric.mem_ball_self hδ_pos)⟩⟩
          · have hp_mem : (l, jstar) ∈ allPairs := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hprop⟩
            exact lt_of_le_of_ne (hjstar_max l hlS)
              ((mem_iInter₂.mp hwD_pair) (l, jstar) hp_mem).2
        · exact (hSc_upper l hlS w hwU).trans (hM₁_gt.trans (hS_lower jstar hjstarS w hwU))
      exact norm_limit_eq_of_unique_dominant α β w (hψ_mono.comp hφ_mono).tendsto_atTop
        (hg_conv.tendsto_at hwU).norm (fun m ↦ hG_pow (φ m) hwU)
        ((mem_iInter₂.mp hwD_α) jstar (Finset.mem_univ _)).2
        (hM₁_pos.trans (hS_lower jstar hjstarS w hwU)) hdom_w
    have hg_eq_Φ : ∀ w ∈ U, ‖g w‖ = Φ w :=
      eqOn_of_meetsBallsIn Metric.isOpen_ball hD_meets hg_diff.continuousOn.norm
        (continuousOn_fun_sup' hSne fun l _ ↦ ((hβ_an l).continuousOn.mono hU_D).norm) hg_eq_on_D
    have hg_ne_zero : ∀ w ∈ U, g w ≠ 0 := fun w hw ↦ norm_pos_iff.mp <| by
      rw [hg_eq_Φ w hw]
      exact (hM₁_pos.trans (hS_lower i₀ hi₀S w hw)).trans_le
        (Finset.le_sup' (fun l ↦ ‖β l w‖) hi₀S)
    have hΦ_z : Φ z = M := le_antisymm
      ((Finset.sup'_le_iff hSne _).mpr fun l hl ↦ ((Finset.mem_filter.mp hl).2).le)
      ((Finset.le_sup' (fun l ↦ ‖β l z‖) hi₀S).trans_eq' rfl)
    have hconst_of_mem : ∀ l ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w ∈ U, β l w = c * g w := by
      intro l hlS
      let q : ℂ → ℂ := fun w ↦ β l w / g w
      have hq_diff : DifferentiableOn ℂ q U :=
        ((hβ_an l).differentiableOn.mono hU_D).div hg_diff hg_ne_zero
      have hq_z : ‖q z‖ = 1 := by
        rw [norm_div, (Finset.mem_filter.mp hlS).2, hg_eq_Φ z hz_U, hΦ_z, div_self hM_pos.ne']
      have hq_eq : Set.EqOn q (Function.const ℂ (q z)) U :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z r).isPreconnected
          Metric.isOpen_ball hq_diff hz_U fun w hw ↦ by
            change ‖q w‖ ≤ ‖q z‖
            rw [hq_z, norm_div, div_le_one (norm_pos_iff.mpr (hg_ne_zero w hw)), hg_eq_Φ w hw]
            exact Finset.le_sup' (fun i ↦ ‖β i w‖) hlS
      refine ⟨q z, hq_z, fun w hw ↦ ?_⟩
      have hqw : q w = q z := hq_eq hw
      rw [← div_mul_cancel₀ (β l w) (hg_ne_zero w hw), ← hqw]
    obtain ⟨c₁, hc₁_norm, hc₁_eq⟩ := hconst_of_mem i₀ hi₀S
    obtain ⟨c₂, hc₂_norm, hc₂_eq⟩ := hconst_of_mem j₀ hj₀S
    let ω : ℂ := c₁ / c₂
    have hω_norm : ‖ω‖ = 1 := by rw [norm_div, hc₁_norm, hc₂_norm, div_one]
    have hc₂_ne : c₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₂_norm]; exact one_ne_zero)
    have hω_ball : ∀ w ∈ U, β i₀ w - ω * β j₀ w = 0 := fun w hw ↦ by
      rw [hc₁_eq w hw, hc₂_eq w hw, ← mul_assoc, div_mul_cancel₀ _ hc₂_ne, sub_self]
    have hω_D : ∀ w ∈ D, β i₀ w = ω * β j₀ w := fun w hw ↦ sub_eq_zero.mp <|
      analytic_eqOn_zero_of_ball hD_conn ((hβ_an i₀).sub (analyticOnNhd_const.mul (hβ_an j₀)))
        hz hr_pos hω_ball w hw
    have hU_dom : U ⊆ {w ∈ D | ∀ l : Fin n, ‖β l w‖ ≤ ‖β i₀ w‖} := fun w hwU ↦ by
      refine ⟨hU_D hwU, fun l ↦ ?_⟩
      have hi₀_norm : ‖β i₀ w‖ = ‖g w‖ := by rw [hc₁_eq w hwU, norm_mul, hc₁_norm, one_mul]
      by_cases hlS : l ∈ S
      · obtain ⟨c_l, hc_l_norm, hc_l_eq⟩ := hconst_of_mem l hlS
        rw [hc_l_eq w hwU, norm_mul, hc_l_norm, one_mul, hi₀_norm]
      · exact (hSc_upper l hlS w hwU).le.trans ((hM₁_gt.trans (hS_lower i₀ hi₀S w hwU)).le)
    exact hnondeg ⟨i₀, j₀, ω, hij₀, hω_norm, hω_D,
      ⟨z, (interior_maximal hU_dom Metric.isOpen_ball) hz_U⟩⟩

private lemma sokal_backward {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0) (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty)
    {z : ℂ} (hz : z ∈ D)
    (hrhs : (∃ i : Fin n, (∀ j : Fin n, j ≠ i → ‖β j z‖ < ‖β i z‖) ∧ α i z = 0) ∨
      (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ l : Fin n, ‖β l z‖ ≤ ‖β i z‖)) :
    z ∈ analyticZeroLiminf D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) := by
  by_contra hznot
  obtain ⟨ψ, r₀, hψ_mono, hψ_ge, hr₀, hball_D, hzero_free⟩ :=
    extract_zero_free_ball_of_not_mem_analyticZeroLiminf hD_open hz hznot
  rcases hrhs with ⟨jstar, hstrict, hroot⟩ | ⟨i₀, j₀, hij₀, heq₀, hmax₀⟩
  · exact sokal_backward_case_two hD_open hD_conn hn α β hα_an hβ_an hα_ne hz hψ_mono hr₀
      hzero_free hstrict hroot
  · exact sokal_backward_case_one hD_open hD_conn α β hα_an hβ_an hα_ne hβ_ne hnondeg hz
      hψ_mono hψ_ge hr₀ hball_D hzero_free hij₀ heq₀ hmax₀

/-! ### Sokal's (2004) analytic zero-limit theorem -/

/-- **Sokal's analytic zero-limit theorem** (equality of `analyticZeroLiminf` and
`analyticZeroLimsup`): let `D ⊆ ℂ` be open and preconnected, `n ≥ 2`, `α, β : Fin n → ℂ → ℂ` be
holomorphic on `D` with no `α i` or `β i` identically zero on `D`, and assume there is no
degenerate dominance with nonempty interior (`i ≠ i'`, `‖ω‖ = 1`, `β i = ω * β i'` on `D`, and
`interior {z ∈ D | ∀ j, ‖β j z‖ ≤ ‖β i z‖}` nonempty). Then
`analyticZeroLiminf D f = analyticZeroLimsup D f` for `f m w = ∑ i, α i w * β i w ^ m`. -/
theorem analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0) (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty) :
    analyticZeroLiminf D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) =
      analyticZeroLimsup D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) := by
  refine Subset.antisymm (analyticZeroLiminf_subset_analyticZeroLimsup _ _) fun z hz_sup ↦ ?_
  by_contra hznot
  exact hznot (sokal_backward hD_open hD_conn hn α β hα_an hβ_an hα_ne hβ_ne hnondeg hz_sup.1
    (by_contra fun hnot ↦ sokal_forward hD_open hn α β hα_an hβ_an hz_sup.1 hnot hz_sup))

/-- **Sokal's analytic zero-limit theorem** (characterization of `Complex.analyticZeroLimsup`). -/
theorem mem_analyticZeroLimsup_iff_of_analyticOnNhd {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0) (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty)
    {z : ℂ} (hz : z ∈ D) :
    z ∈ analyticZeroLimsup D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) ↔
      (∃ i : Fin n, (∀ j : Fin n, j ≠ i → ‖β j z‖ < ‖β i z‖) ∧ α i z = 0) ∨
        (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ l : Fin n, ‖β l z‖ ≤ ‖β i z‖) :=
  ⟨fun hz_mem ↦ by_contra fun hnot ↦ sokal_forward hD_open hn α β hα_an hβ_an hz hnot hz_mem,
   fun hrhs ↦ analyticZeroLiminf_subset_analyticZeroLimsup _ _
    (sokal_backward hD_open hD_conn hn α β hα_an hβ_an hα_ne hβ_ne hnondeg hz hrhs)⟩

/-- **Sokal's analytic zero-limit theorem** (characterization of `Complex.analyticZeroLiminf`). -/
theorem mem_analyticZeroLiminf_iff_of_analyticOnNhd {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0) (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty)
    {z : ℂ} (hz : z ∈ D) :
    z ∈ analyticZeroLiminf D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) ↔
      (∃ i : Fin n, (∀ j : Fin n, j ≠ i → ‖β j z‖ < ‖β i z‖) ∧ α i z = 0) ∨
        (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ l : Fin n, ‖β l z‖ ≤ ‖β i z‖) := by
  rw [analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd hD_open hD_conn hn α β hα_an hβ_an
    hα_ne hβ_ne hnondeg]
  exact mem_analyticZeroLimsup_iff_of_analyticOnNhd hD_open hD_conn hn α β hα_an hβ_an
    hα_ne hβ_ne hnondeg hz

/-- **Sokal's analytic zero-limit theorem** (characterization of `Complex.analyticZeroLim`). -/
theorem mem_analyticZeroLim_iff_of_analyticOnNhd {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0) (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty)
    {z : ℂ} (hz : z ∈ D) :
    z ∈ analyticZeroLim D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) ↔
      (∃ i : Fin n, (∀ j : Fin n, j ≠ i → ‖β j z‖ < ‖β i z‖) ∧ α i z = 0) ∨
        (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ l : Fin n, ‖β l z‖ ≤ ‖β i z‖) :=
  mem_analyticZeroLimsup_iff_of_analyticOnNhd hD_open hD_conn hn α β hα_an hβ_an hα_ne hβ_ne
    hnondeg hz

/-- **Sokal's analytic zero-limit theorem** (`DifferentiableOn` form for equality of
`analyticZeroLiminf` and `analyticZeroLimsup`). -/
theorem analyticZeroLiminf_eq_analyticZeroLimsup_of_differentiableOn {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n)
    (α β : Fin n → ℂ → ℂ) (hα_diff : ∀ i, DifferentiableOn ℂ (α i) D)
    (hβ_diff : ∀ i, DifferentiableOn ℂ (β i) D) (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0)
    (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty) :
    analyticZeroLiminf D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) =
      analyticZeroLimsup D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) :=
  analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd hD_open hD_conn hn α β
    (fun i ↦ (hα_diff i).analyticOnNhd hD_open) (fun i ↦ (hβ_diff i).analyticOnNhd hD_open)
    hα_ne hβ_ne hnondeg

/-- **Sokal's analytic zero-limit theorem** (`DifferentiableOn` form characterizing
`Complex.analyticZeroLim`). -/
theorem mem_analyticZeroLim_iff_of_differentiableOn {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_diff : ∀ i, DifferentiableOn ℂ (α i) D) (hβ_diff : ∀ i, DifferentiableOn ℂ (β i) D)
    (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0) (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty)
    {z : ℂ} (hz : z ∈ D) :
    z ∈ analyticZeroLim D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) ↔
      (∃ i : Fin n, (∀ j : Fin n, j ≠ i → ‖β j z‖ < ‖β i z‖) ∧ α i z = 0) ∨
        (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ l : Fin n, ‖β l z‖ ≤ ‖β i z‖) :=
  mem_analyticZeroLim_iff_of_analyticOnNhd hD_open hD_conn hn α β
    (fun i ↦ (hα_diff i).analyticOnNhd hD_open) (fun i ↦ (hβ_diff i).analyticOnNhd hD_open)
    hα_ne hβ_ne hnondeg hz

/-! ### Benchmark evaluations and sharpness witnesses -/

private lemma nondeg_const_id_pair {D : Set ℂ} (h0D : (0 : ℂ) ∈ D) :
    ¬ ∃ (i i' : Fin 2) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, (![fun _ : ℂ ↦ (1 : ℂ), fun z : ℂ ↦ z] : Fin 2 → ℂ → ℂ) i z =
        ω * (![fun _ : ℂ ↦ (1 : ℂ), fun z : ℂ ↦ z] : Fin 2 → ℂ → ℂ) i' z) ∧
      (interior {z ∈ D | ∀ j : Fin 2,
        ‖(![fun _ : ℂ ↦ (1 : ℂ), fun z : ℂ ↦ z] : Fin 2 → ℂ → ℂ) j z‖ ≤
        ‖(![fun _ : ℂ ↦ (1 : ℂ), fun z : ℂ ↦ z] : Fin 2 → ℂ → ℂ) i z‖}).Nonempty := by
  rintro ⟨i, i', ω, hii', hω, heq, -⟩
  have h0 := heq 0 h0D
  fin_cases i <;> fin_cases i'
  · exact hii' rfl
  · simp at h0
  · change (0 : ℂ) = ω * 1 at h0
    rw [mul_one] at h0
    rw [← h0, norm_zero] at hω
    exact zero_ne_one hω
  · exact hii' rfl

/-- Benchmark evaluation of `1 + z ^ m` on `ℂ`: both `analyticZeroLiminf`, `analyticZeroLimsup`,
and `analyticZeroLim` equal the unit circle `{z : ℂ | ‖z‖ = 1}`. -/
theorem analyticZeroLim_one_add_pow :
    analyticZeroLiminf Set.univ (fun m z ↦ 1 + z ^ m) = {z : ℂ | ‖z‖ = 1} ∧
      analyticZeroLimsup Set.univ (fun m z ↦ 1 + z ^ m) = {z : ℂ | ‖z‖ = 1} ∧
      analyticZeroLim Set.univ (fun m z ↦ 1 + z ^ m) = {z : ℂ | ‖z‖ = 1} := by
  let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 1]
  let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun z ↦ z]
  have hα_an : ∀ i, AnalyticOnNhd ℂ (α i) Set.univ := fun i ↦ by
    fin_cases i <;> exact analyticOnNhd_const
  have hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) Set.univ := fun i ↦ by
    fin_cases i
    · exact analyticOnNhd_const
    · exact analyticOnNhd_id
  have hα_ne : ∀ i, ∃ z ∈ (Set.univ : Set ℂ), α i z ≠ 0 := fun i ↦ by
    fin_cases i <;> exact ⟨0, trivial, one_ne_zero⟩
  have hβ_ne : ∀ i, ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ 0 := fun i ↦ by
    fin_cases i <;> exact ⟨1, trivial, one_ne_zero⟩
  have hnondeg := nondeg_const_id_pair (D := Set.univ) trivial
  have hsum : (fun m z ↦ 1 + z ^ m) = fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m :=
    _root_.funext fun _ ↦ _root_.funext fun _ ↦ by simp [Fin.sum_univ_two, α, β]
  have heq_sets : analyticZeroLiminf Set.univ (fun m z ↦ 1 + z ^ m) =
      analyticZeroLimsup Set.univ (fun m z ↦ 1 + z ^ m) := by
    rw [hsum]
    exact analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd isOpen_univ isPreconnected_univ
      (by omega) α β hα_an hβ_an hα_ne hβ_ne hnondeg
  have hlim_eq : analyticZeroLim Set.univ (fun m z ↦ 1 + z ^ m) = {z : ℂ | ‖z‖ = 1} := by
    ext z
    rw [hsum, mem_analyticZeroLim_iff_of_analyticOnNhd isOpen_univ isPreconnected_univ (by omega)
      α β hα_an hβ_an hα_ne hβ_ne hnondeg trivial, Set.mem_ofPred_eq]
    refine ⟨?_, fun hz ↦
      Or.inr ⟨0, 1, by decide, by simp [β, hz], fun l ↦ by fin_cases l <;> simp [β, hz]⟩⟩
    rintro (⟨i, -, hroot⟩ | ⟨i, j, hij, heq, -⟩)
    · fin_cases i <;> simp [α] at hroot
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simpa [β] using heq.symm | simpa [β] using heq
  exact ⟨heq_sets.trans hlim_eq, hlim_eq, hlim_eq⟩

/-- Benchmark evaluation on the bounded disk `Metric.ball 0 2` exercising both branches of Sokal's
theorem: `(z - 1 / 2) + z ^ m` has zero-limit set `{z : ℂ | ‖z‖ = 1} ∪ {1 / 2}`. -/
theorem analyticZeroLim_affine_add_pow_ball :
    analyticZeroLiminf (Metric.ball (0 : ℂ) 2) (fun m z ↦ (z - 1 / 2) + z ^ m) =
        {z : ℂ | ‖z‖ = 1} ∪ {1 / 2} ∧
      analyticZeroLim (Metric.ball (0 : ℂ) 2) (fun m z ↦ (z - 1 / 2) + z ^ m) =
        {z : ℂ | ‖z‖ = 1} ∪ {1 / 2} := by
  let D : Set ℂ := Metric.ball (0 : ℂ) 2
  let α : Fin 2 → ℂ → ℂ := ![fun z ↦ z - 1 / 2, fun _ ↦ 1]
  let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun z ↦ z]
  have hD_conn : IsPreconnected D := (convex_ball (0 : ℂ) 2).isPreconnected
  have hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D := fun i ↦ by
    fin_cases i
    · exact analyticOnNhd_id.sub analyticOnNhd_const
    · exact analyticOnNhd_const
  have hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D := fun i ↦ by
    fin_cases i
    · exact analyticOnNhd_const
    · exact analyticOnNhd_id
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self (by norm_num)
  have h1D : (1 : ℂ) ∈ D := by simp [D]
  have hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0 := fun i ↦ by
    fin_cases i
    · refine ⟨0, h0D, ?_⟩; dsimp [α]; norm_num
    · exact ⟨0, h0D, one_ne_zero⟩
  have hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0 := fun i ↦ by
    fin_cases i <;> exact ⟨1, h1D, one_ne_zero⟩
  have hnondeg := nondeg_const_id_pair h0D
  have hsum : (fun m z ↦ (z - 1 / 2) + z ^ m) = fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m :=
    _root_.funext fun _ ↦ _root_.funext fun _ ↦ by simp [Fin.sum_univ_two, α, β]
  have heq_sets : analyticZeroLiminf D (fun m z ↦ (z - 1 / 2) + z ^ m) =
      analyticZeroLimsup D (fun m z ↦ (z - 1 / 2) + z ^ m) := by
    rw [hsum]
    exact analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd Metric.isOpen_ball hD_conn
      (by omega) α β hα_an hβ_an hα_ne hβ_ne hnondeg
  have hlim_eq : analyticZeroLim D (fun m z ↦ (z - 1 / 2) + z ^ m) =
      {z : ℂ | ‖z‖ = 1} ∪ {1 / 2} := by
    ext z; constructor
    · intro hz_mem
      have hzD : z ∈ D := analyticZeroLim_subset D _ hz_mem
      rw [hsum, mem_analyticZeroLim_iff_of_analyticOnNhd Metric.isOpen_ball hD_conn (by omega)
        α β hα_an hβ_an hα_ne hβ_ne hnondeg hzD] at hz_mem
      rcases hz_mem with ⟨i, -, hroot⟩ | ⟨i, j, hij, heq, -⟩
      · fin_cases i
        · exact Or.inr (sub_eq_zero.mp hroot)
        · simp [α] at hroot
      · fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact Or.inl (by simpa [β] using heq.symm) |
            exact Or.inl (by simpa [β] using heq)
    · rintro (hz | rfl)
      · have hzD : z ∈ D := by change dist z 0 < 2; rw [dist_zero_right, hz]; norm_num
        rw [hsum, mem_analyticZeroLim_iff_of_analyticOnNhd Metric.isOpen_ball hD_conn (by omega)
          α β hα_an hβ_an hα_ne hβ_ne hnondeg hzD]
        exact Or.inr ⟨0, 1, by decide, by simpa [β] using hz.symm,
          fun l ↦ by fin_cases l <;> simp [β, hz.le]⟩
      · have hhalf_D : (1 / 2 : ℂ) ∈ D := by
          change dist (1 / 2 : ℂ) 0 < 2
          rw [dist_zero_right, norm_div, norm_one, Complex.norm_ofNat]; norm_num
        rw [hsum, mem_analyticZeroLim_iff_of_analyticOnNhd Metric.isOpen_ball hD_conn (by omega)
          α β hα_an hβ_an hα_ne hβ_ne hnondeg hhalf_D]
        refine Or.inl ⟨0, fun j hj ↦ ?_, by simp [α]⟩
        fin_cases j
        · exact absurd rfl hj
        · simp only [β]; norm_num
  exact ⟨heq_sets.trans hlim_eq, hlim_eq⟩

/-- Three-term benchmark with unimodularly proportional non-dominant bases (`β 1 = (-1) * β 2`):
`f m z = z * 2 ^ m + 1 + (-1) ^ m` satisfies all hypotheses of Sokal's theorem on `ℂ`, giving
`analyticZeroLiminf = analyticZeroLim = {0}`. -/
theorem analyticZeroLim_three_term_non_dom_proportional :
    analyticZeroLiminf Set.univ (fun m z ↦ z * (2 : ℂ) ^ m + 1 + (-1 : ℂ) ^ m) = {0} ∧
      analyticZeroLim Set.univ (fun m z ↦ z * (2 : ℂ) ^ m + 1 + (-1 : ℂ) ^ m) = {0} := by
  let α : Fin 3 → ℂ → ℂ := ![fun z ↦ z, fun _ ↦ 1, fun _ ↦ 1]
  let β : Fin 3 → ℂ → ℂ := ![fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ -1]
  have hα_an : ∀ i, AnalyticOnNhd ℂ (α i) Set.univ := fun i ↦ by
    fin_cases i
    · exact analyticOnNhd_id
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
  have hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) Set.univ := fun i ↦ by
    fin_cases i <;> exact analyticOnNhd_const
  have hα_ne : ∀ i, ∃ z ∈ (Set.univ : Set ℂ), α i z ≠ 0 := fun i ↦ by
    fin_cases i <;> exact ⟨1, trivial, one_ne_zero⟩
  have hβ_ne : ∀ i, ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ⟨0, trivial, two_ne_zero⟩
    · exact ⟨0, trivial, one_ne_zero⟩
    · exact ⟨0, trivial, neg_ne_zero.mpr one_ne_zero⟩
  have hnondeg : ¬ ∃ (i i' : Fin 3) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ (Set.univ : Set ℂ), β i z = ω * β i' z) ∧
      (interior {z ∈ (Set.univ : Set ℂ) | ∀ j : Fin 3, ‖β j z‖ ≤ ‖β i z‖}).Nonempty := by
    rintro ⟨i, i', ω, hii', hω, heq, z, hz_int⟩
    have hz_dom := interior_subset hz_int
    have h0 := heq 0 trivial
    fin_cases i
    · fin_cases i'
      · exact hii' rfl
      · have hnorm : ‖(2 : ℂ)‖ = ‖ω * 1‖ := congrArg norm h0; norm_num [hω] at hnorm
      · have hnorm : ‖(2 : ℂ)‖ = ‖ω * (-1)‖ := congrArg norm h0; norm_num [hω] at hnorm
    · have hle := hz_dom.2 0; norm_num [β] at hle
    · have hle := hz_dom.2 0; norm_num [β] at hle
  have hsum : (fun m z ↦ z * (2 : ℂ) ^ m + 1 + (-1 : ℂ) ^ m) =
      fun m w ↦ ∑ i : Fin 3, α i w * β i w ^ m :=
    _root_.funext fun _ ↦ _root_.funext fun _ ↦ by simp [Fin.sum_univ_three, α, β, add_assoc]
  have heq_sets : analyticZeroLiminf Set.univ (fun m z ↦ z * (2 : ℂ) ^ m + 1 + (-1 : ℂ) ^ m) =
      analyticZeroLimsup Set.univ (fun m z ↦ z * (2 : ℂ) ^ m + 1 + (-1 : ℂ) ^ m) := by
    rw [hsum]
    exact analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd isOpen_univ isPreconnected_univ
      (by omega) α β hα_an hβ_an hα_ne hβ_ne hnondeg
  have hlim_eq : analyticZeroLim Set.univ (fun m z ↦ z * (2 : ℂ) ^ m + 1 + (-1 : ℂ) ^ m) = {0} := by
    ext z
    rw [hsum, mem_analyticZeroLim_iff_of_analyticOnNhd isOpen_univ isPreconnected_univ (by omega)
      α β hα_an hβ_an hα_ne hβ_ne hnondeg trivial, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, hdom, hroot⟩ | ⟨i, j, hij, heq, hmax⟩)
      · fin_cases i
        · exact hroot
        · exfalso; have hlt := hdom 0 (by decide); norm_num [β] at hlt
        · exfalso; have hlt := hdom 0 (by decide); norm_num [β] at hlt
      · exfalso
        have hle_i := hmax 0
        fin_cases i <;> fin_cases j <;>
          first
          | exact hij rfl
          | (norm_num [β] at heq; done)
          | norm_num [β] at hle_i
    · rintro rfl
      refine Or.inl ⟨0, fun j hj ↦ ?_, by simp [α]⟩
      fin_cases j <;> first | exact absurd rfl hj | norm_num [β]
  exact ⟨heq_sets.trans hlim_eq, hlim_eq⟩

/-- **Sharpness of the no-degenerate-dominance hypothesis (failure of `Liminf = Limsup`).** -/
theorem not_sokal_without_nondeg_divergent :
    let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 1]
    let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ -1]
    let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m
    (∀ i, AnalyticOnNhd ℂ (α i) Set.univ) ∧ (∀ i, AnalyticOnNhd ℂ (β i) Set.univ) ∧
      (∀ i, ∃ z ∈ (Set.univ : Set ℂ), α i z ≠ 0) ∧
      (∀ i, ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ 0) ∧
      analyticZeroLiminf Set.univ f = ∅ ∧ analyticZeroLimsup Set.univ f = Set.univ ∧
      analyticZeroLiminf Set.univ f ≠ analyticZeroLimsup Set.univ f := by
  dsimp only
  let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 1]
  let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ -1]
  let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m
  have hf_eq : ∀ m w, f m w = 1 + (-1 : ℂ) ^ m := fun m w ↦ by
    simp [f, Fin.sum_univ_two, α, β]
  have hinf : analyticZeroLiminf Set.univ f = ∅ := by
    ext z
    simp only [mem_analyticZeroLiminf_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hz Set.univ Filter.univ_mem)
    obtain ⟨w, -, hw0⟩ := hN (2 * N) (by omega)
    rw [hf_eq, pow_mul] at hw0; norm_num at hw0
  have hsup : analyticZeroLimsup Set.univ f = Set.univ := by
    ext z
    simp only [mem_analyticZeroLimsup_iff, mem_univ, true_and, iff_true]
    intro U hU
    refine Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N + 1, by omega, z, ⟨mem_of_mem_nhds hU,
      trivial⟩, ?_⟩
    rw [hf_eq, pow_add, pow_mul]; norm_num
  refine ⟨fun i ↦ by fin_cases i <;> exact analyticOnNhd_const,
    fun i ↦ by fin_cases i <;> exact analyticOnNhd_const,
    fun i ↦ by fin_cases i <;> exact ⟨0, trivial, one_ne_zero⟩,
    fun i ↦ by
      fin_cases i
      · exact ⟨0, trivial, one_ne_zero⟩
      · exact ⟨0, trivial, by norm_num⟩,
    hinf, hsup, ?_⟩
  rw [hinf, hsup]; exact Set.empty_ne_univ

/-- **Sharpness of the no-degenerate-dominance hypothesis (failure of the locus formula).** -/
theorem not_sokal_without_nondeg_empty :
    let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]
    let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ -1]
    let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m
    (∃ i j : Fin 2, i ≠ j ∧ ‖β i 0‖ = ‖β j 0‖ ∧ ∀ l : Fin 2, ‖β l 0‖ ≤ ‖β i 0‖) ∧
      analyticZeroLiminf Set.univ f = ∅ ∧ analyticZeroLimsup Set.univ f = ∅ := by
  dsimp only
  let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]
  let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ -1]
  let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m
  have hf_ne : ∀ m w, f m w ≠ 0 := fun m w ↦ by
    simp only [f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, one_pow, α, β]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  have hsup : analyticZeroLimsup Set.univ f = ∅ := by
    ext z
    simp only [mem_analyticZeroLimsup_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨m, -, w, -, hw0⟩ := Filter.frequently_atTop.mp (hz Set.univ Filter.univ_mem) 0
    exact hf_ne m w hw0
  exact ⟨⟨0, 1, by decide, by simp, fun l ↦ by fin_cases l <;> simp⟩,
    Set.eq_empty_of_subset_empty ((analyticZeroLiminf_subset_analyticZeroLimsup _ _).trans hsup.le),
    hsup⟩

/-- **Necessity of `2 ≤ n` in Sokal's theorem.** -/
theorem not_sokal_n_one :
    let α : Fin 1 → ℂ → ℂ := ![fun _ ↦ 1]
    let β : Fin 1 → ℂ → ℂ := ![fun z ↦ z]
    let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 1, α i w * β i w ^ m
    (0 : ℂ) ∈ analyticZeroLiminf Set.univ f ∧
      ¬ ((∃ i : Fin 1, (∀ j : Fin 1, j ≠ i → ‖β j 0‖ < ‖β i 0‖) ∧ α i 0 = 0) ∨
        (∃ i j : Fin 1, i ≠ j ∧ ‖β i 0‖ = ‖β j 0‖ ∧ ∀ l : Fin 1, ‖β l 0‖ ≤ ‖β i 0‖)) := by
  dsimp only
  let α : Fin 1 → ℂ → ℂ := ![fun _ ↦ 1]
  let β : Fin 1 → ℂ → ℂ := ![fun z ↦ z]
  let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 1, α i w * β i w ^ m
  refine ⟨⟨trivial, fun U hU ↦ Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩, ?_⟩
  · exact ⟨0, ⟨mem_of_mem_nhds hU, trivial⟩, by simp [zero_pow (by omega : m ≠ 0)]⟩
  · rintro (⟨i, -, hroot⟩ | ⟨i, j, hij, -⟩)
    · fin_cases i; simp at hroot
    · exact hij (Subsingleton.elim i j)

/-- **Necessity of `hα_ne` in Sokal's theorem.** -/
theorem not_sokal_without_alpha_ne :
    let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 0, fun _ ↦ 1]
    let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 2, fun z ↦ z]
    let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m
    (∀ i, AnalyticOnNhd ℂ (α i) Set.univ) ∧ (∀ i, AnalyticOnNhd ℂ (β i) Set.univ) ∧
      (∀ i, ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ 0) ∧
      (¬ ∃ (i i' : Fin 2) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
        (∀ z ∈ (Set.univ : Set ℂ), β i z = ω * β i' z) ∧
        (interior {z ∈ (Set.univ : Set ℂ) | ∀ j : Fin 2, ‖β j z‖ ≤ ‖β i z‖}).Nonempty) ∧
      (∃ i : Fin 2, (∀ j : Fin 2, j ≠ i → ‖β j 1‖ < ‖β i 1‖) ∧ α i 1 = 0) ∧
      (1 : ℂ) ∉ analyticZeroLimsup Set.univ f := by
  dsimp only
  let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 0, fun _ ↦ 1]
  let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 2, fun z ↦ z]
  let f : ℕ → ℂ → ℂ := fun m w ↦ ∑ i : Fin 2, α i w * β i w ^ m
  have hf_eq : ∀ m w, f m w = w ^ m := fun m w ↦ by simp [f, Fin.sum_univ_two, α, β]
  refine ⟨fun i ↦ by fin_cases i <;> exact analyticOnNhd_const,
    fun i ↦ by
      fin_cases i
      · exact analyticOnNhd_const
      · exact analyticOnNhd_id,
    fun i ↦ by
      fin_cases i
      · exact ⟨0, trivial, two_ne_zero⟩
      · exact ⟨1, trivial, one_ne_zero⟩,
    ?_, ⟨0, fun j hj ↦ ?_, by simp⟩, ?_⟩
  · rintro ⟨i, i', ω, hii', hω, heq, -⟩
    have h0 := heq 0 trivial
    fin_cases i <;> fin_cases i'
    · exact hii' rfl
    · have hnorm : ‖(2 : ℂ)‖ = ‖ω * 0‖ := congrArg norm h0; norm_num at hnorm
    · change (0 : ℂ) = ω * 2 at h0
      have hnorm : ‖(0 : ℂ)‖ = ‖ω * 2‖ := congrArg norm h0; norm_num [hω] at hnorm
    · exact hii' rfl
  · fin_cases j
    · exact absurd rfl hj
    · norm_num [β]
  · intro h1
    obtain ⟨m, -, w, hwball, hw0⟩ := Filter.frequently_atTop.mp
      (h1.2 (Metric.ball 1 (1 / 2)) (Metric.ball_mem_nhds 1 (by norm_num))) 1
    have hfm : f m w = 0 := hw0
    rw [hf_eq] at hfm
    have hdist : dist w (1 : ℂ) < 1 / 2 := Metric.mem_ball.mp hwball.1
    rw [eq_zero_of_pow_eq_zero hfm, dist_zero_left, norm_one] at hdist
    norm_num at hdist

end Complex
