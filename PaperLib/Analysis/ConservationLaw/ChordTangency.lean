/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ConservationLaw.BuckleyLeverett

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# External Chord-Tangency Bifurcations for S-Shaped Fractional Flows

This module develops the external chord-tangency bifurcation and endpoint degeneration theory for
canonical Buckley–Leverett S-shaped fractional flows $f : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$
with interior inflection point $s^* \in (0, 1)$, analyzing solutions to the chord-tangency equation
$(s - \Lambda) f'(s) = f(s) - \Lambda$ for external reference states $\Lambda \notin [0, 1]$ and
at the boundary parameters $\Lambda \in \{0, 1\}$, under standard Lean axioms.

## Main declarations

* `ConservationLaw.chordResidual`: chord-tangency residual
  $R_{f,\Lambda}(s) = (s - \Lambda) f'(s) - (f(s) - \Lambda)$ measuring deviation between the
  characteristic speed $f'(s)$ and the secant slope $(f(s) - \Lambda) / (s - \Lambda)$ from
  $(\Lambda, \Lambda)$, together with `ConservationLaw.chordResidual_self`,
  `ConservationLaw.chordResidual_eq_zero_iff`, and
  `ConservationLaw.chordResidual_eq_zero_iff_deriv_eq_div`.
* `ConservationLaw.chordTangentLeft`, `ConservationLaw.chordTangentRight`: unique left and right
  external chord-tangency branches $s_\Lambda^1 \in (0, s^*)$ and $s_\Lambda^2 \in (s^*, 1)$ for
  $\Lambda < 0 \lor 1 < \Lambda$, satisfying $0 < s_\Lambda^1 < s^* < s_\Lambda^2 < 1$.
* `ConservationLaw.setOf_deriv_eq_div_eq_pair`,
  `ConservationLaw.setOf_chordResidual_eq_zero_eq_pair`: complete two-branch characterization of
  the external chord-tangency locus on $(0, 1)$ as $\{s_\Lambda^1, s_\Lambda^2\}$.
* `ConservationLaw.not_exists_chordTangent_zero_left`,
  `ConservationLaw.existsUnique_chordTangent_zero_right`,
  `ConservationLaw.not_exists_chordTangent_one_right`,
  `ConservationLaw.existsUnique_chordTangent_one_left`: boundary degeneration of one chord-tangency
  branch and unique survival of the complementary interior branch at $\Lambda = 0$ and
  $\Lambda = 1$.

## References

* A. C. Alvarez, J. Bruining, D. Marchesin, *Nonlinear wave interactions in geochemical
  modeling*, arXiv:2207.05625 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ConservationLaw

/-! ### Private root-finding helpers via IVT and strict monotonicity -/

private lemma existsUnique_Ioo_of_strictMonoOn_Ioc {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ioc a b)) (hmono : StrictMonoOn g (Ioc a b))
    (htend : Tendsto g (𝓝[>] a) (𝓝 L)) (hL : L < 0) (hb : 0 < g b) :
    ∃! x, x ∈ Ioo a b ∧ g x = 0 := by
  have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b ∧ g x < 0 :=
    eventually_and.2 ⟨Ioo_mem_nhdsGT hab, htend.eventually (gt_mem_nhds hL)⟩
  obtain ⟨c, hc_mem, hc_neg⟩ := hev.exists
  have hcont_cb : ContinuousOn g (Icc c b) :=
    hcont.mono (fun x hx ↦ ⟨hc_mem.1.trans_le hx.1, hx.2⟩)
  obtain ⟨x, hx_cb, hx0⟩ := intermediate_value_Icc hc_mem.2.le hcont_cb ⟨hc_neg.le, hb.le⟩
  have hcx : c < x := lt_of_le_of_ne hx_cb.1 fun h ↦ by subst h; linarith
  have hxb : x < b := lt_of_le_of_ne hx_cb.2 fun h ↦ by subst h; linarith
  refine ⟨x, ⟨⟨hc_mem.1.trans hcx, hxb⟩, hx0⟩, fun y ⟨hy_mem, hy0⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hy_mem.1, hy_mem.2.le⟩ ⟨hc_mem.1.trans hcx, hxb.le⟩ (hy0.trans hx0.symm)

private lemma existsUnique_Ioo_of_strictAntiOn_Ioc {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ioc a b)) (hanti : StrictAntiOn g (Ioc a b))
    (htend : Tendsto g (𝓝[>] a) (𝓝 L)) (hL : 0 < L) (hb : g b < 0) :
    ∃! x, x ∈ Ioo a b ∧ g x = 0 := by
  simpa only [Pi.neg_apply, neg_eq_zero] using
    existsUnique_Ioo_of_strictMonoOn_Ioc hab hcont.neg hanti.neg htend.neg
      (neg_lt_zero.2 hL) (neg_pos.2 hb)

private lemma existsUnique_Ioo_of_strictAntiOn_Ico {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ico a b)) (hanti : StrictAntiOn g (Ico a b))
    (ha : 0 < g a) (htend : Tendsto g (𝓝[<] b) (𝓝 L)) (hL : L < 0) :
    ∃! x, x ∈ Ioo a b ∧ g x = 0 := by
  have hev : ∀ᶠ x in 𝓝[<] b, x ∈ Ioo a b ∧ g x < 0 :=
    eventually_and.2 ⟨Ioo_mem_nhdsLT hab, htend.eventually (gt_mem_nhds hL)⟩
  obtain ⟨c, hc_mem, hc_neg⟩ := hev.exists
  have hcont_ac : ContinuousOn g (Icc a c) :=
    hcont.mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hc_mem.2⟩)
  obtain ⟨x, hx_ac, hx0⟩ := intermediate_value_Icc' hc_mem.1.le hcont_ac ⟨hc_neg.le, ha.le⟩
  have hax : a < x := lt_of_le_of_ne hx_ac.1 fun h ↦ by subst h; linarith
  have hxc : x < c := lt_of_le_of_ne hx_ac.2 fun h ↦ by subst h; linarith
  refine ⟨x, ⟨⟨hax, hxc.trans hc_mem.2⟩, hx0⟩, fun y ⟨hy_mem, hy0⟩ ↦ ?_⟩
  exact hanti.injOn ⟨hy_mem.1.le, hy_mem.2⟩ ⟨hax.le, hxc.trans hc_mem.2⟩ (hy0.trans hx0.symm)

private lemma existsUnique_Ioo_of_strictMonoOn_Ico {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ico a b)) (hmono : StrictMonoOn g (Ico a b))
    (ha : g a < 0) (htend : Tendsto g (𝓝[<] b) (𝓝 L)) (hL : 0 < L) :
    ∃! x, x ∈ Ioo a b ∧ g x = 0 := by
  simpa only [Pi.neg_apply, neg_eq_zero] using
    existsUnique_Ioo_of_strictAntiOn_Ico hab hcont.neg hmono.neg
      (neg_pos.2 ha) htend.neg (neg_lt_zero.2 hL)

/-! ### External chord-tangency bifurcation and boundary degeneration -/

section ChordTangency

/-- Chord-tangency residual $(s - \Lambda) f'(s) - (f(s) - \Lambda)$ measuring deviation between
the characteristic speed $f'(s)$ and the secant slope $(f(s) - \Lambda) / (s - \Lambda)$ from a
reference point $(\Lambda, \Lambda)$. -/
def chordResidual (f : ℝ → ℝ) (Λ s : ℝ) : ℝ :=
  (s - Λ) * deriv f s - (f s - Λ)

theorem chordResidual_def (f : ℝ → ℝ) (Λ s : ℝ) :
    chordResidual f Λ s = (s - Λ) * deriv f s - (f s - Λ) := rfl

/-- Evaluation of `chordResidual` at the reference point $s = \Lambda$ gives $\Lambda - f(\Lambda)$.
-/
@[simp, grind =]
theorem chordResidual_self (f : ℝ → ℝ) (Λ : ℝ) :
    chordResidual f Λ Λ = Λ - f Λ := by rw [chordResidual_def]; ring

/-- Vanishing of `chordResidual` is equivalent to the cleared chord-tangency equation
$(s - \Lambda) f'(s) = f(s) - \Lambda$. -/
@[simp, grind =]
theorem chordResidual_eq_zero_iff (f : ℝ → ℝ) (Λ s : ℝ) :
    chordResidual f Λ s = 0 ↔ (s - Λ) * deriv f s = f s - Λ := sub_eq_zero

/-- For $s \neq \Lambda$, vanishing of `chordResidual` is equivalent to the chord-tangency
equation $f'(s) = (f(s) - \Lambda) / (s - \Lambda)$. -/
theorem chordResidual_eq_zero_iff_deriv_eq_div {f : ℝ → ℝ} {Λ s : ℝ} (hs : s ≠ Λ) :
    chordResidual f Λ s = 0 ↔ deriv f s = (f s - Λ) / (s - Λ) := by
  rw [chordResidual_eq_zero_iff, mul_comm, eq_div_iff (sub_ne_zero.2 hs)]

section SShapedChord

variable {f : ℝ → ℝ} {sStar Λ : ℝ}

private lemma ne_of_mem_Ioo_of_ext {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hΛ : Λ < 0 ∨ 1 < Λ) :
    s ≠ Λ := by
  rcases hΛ with h | h <;> linarith [hs.1, hs.2]

private lemma hasDerivAt_chordResidual (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (chordResidual f Λ) ((s - Λ) * deriv (deriv f) s) s := by
  have h1 := ((hasDerivAt_id' s).sub_const Λ).fun_mul (hf.differentiableAt_deriv hs).hasDerivAt
  have h2 := (hf.differentiableAt hs).hasDerivAt.sub_const Λ
  exact (h1.fun_sub h2).congr_deriv (by ring)

private lemma continuousOn_chordResidual (hf : IsSShapedFlow f sStar) :
    ContinuousOn (chordResidual f Λ) (Ioo 0 1) :=
  fun _ hs ↦ (hasDerivAt_chordResidual hf hs).continuousAt.continuousWithinAt

private lemma tendsto_chordResidual_zero (hf : IsSShapedFlow f sStar) :
    Tendsto (chordResidual f Λ) (𝓝[>] 0) (𝓝 Λ) := by
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc := (hf.continuousOn 0 (left_mem_Icc.2 zero_le_one)).tendsto
    rw [hf.map_zero] at hc
    exact hc.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
  have h1 : Tendsto (fun s ↦ s - Λ) (𝓝[>] 0) (𝓝 (0 - Λ)) :=
    ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  change Tendsto (fun s ↦ (s - Λ) * deriv f s - (f s - Λ)) (𝓝[>] 0) (𝓝 Λ)
  simpa using (h1.mul hf.tendsto_deriv_zero).sub (hf0.sub tendsto_const_nhds)

private lemma tendsto_chordResidual_one (hf : IsSShapedFlow f sStar) :
    Tendsto (chordResidual f Λ) (𝓝[<] 1) (𝓝 (Λ - 1)) := by
  have hf1 : Tendsto f (𝓝[<] 1) (𝓝 1) := by
    have hc := (hf.continuousOn 1 (right_mem_Icc.2 zero_le_one)).tendsto
    rw [hf.map_one] at hc
    exact hc.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
  have h1 : Tendsto (fun s ↦ s - Λ) (𝓝[<] 1) (𝓝 (1 - Λ)) :=
    ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  change Tendsto (fun s ↦ (s - Λ) * deriv f s - (f s - Λ)) (𝓝[<] 1) (𝓝 (Λ - 1))
  simpa using (h1.mul hf.tendsto_deriv_one).sub (hf1.sub tendsto_const_nhds)

private lemma strictMonoOn_chordResidual_left_of_nonpos (hf : IsSShapedFlow f sStar)
    (hΛ : Λ ≤ 0) : StrictMonoOn (chordResidual f Λ) (Ioc 0 sStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 sStar)
    ((continuousOn_chordResidual hf).mono (Ioc_subset_Ioo_right hf.lt_one)) fun s hs ↦ ?_
  rw [interior_Ioc] at hs; rw [(hasDerivAt_chordResidual hf ⟨hs.1, hs.2.trans hf.lt_one⟩).deriv]
  exact mul_pos (by linarith [hs.1]) (hf.deriv2_pos hs)

private lemma strictAntiOn_chordResidual_right_of_nonpos (hf : IsSShapedFlow f sStar)
    (hΛ : Λ ≤ 0) : StrictAntiOn (chordResidual f Λ) (Ico sStar 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico sStar 1)
    ((continuousOn_chordResidual hf).mono (Ico_subset_Ioo_left hf.pos)) fun s hs ↦ ?_
  rw [interior_Ico] at hs; rw [(hasDerivAt_chordResidual hf ⟨hf.pos.trans hs.1, hs.2⟩).deriv]
  exact mul_neg_of_pos_of_neg (by linarith [hf.pos, hs.1]) (hf.deriv2_neg hs)

private lemma strictAntiOn_chordResidual_left_of_one_le (hf : IsSShapedFlow f sStar)
    (hΛ : 1 ≤ Λ) : StrictAntiOn (chordResidual f Λ) (Ioc 0 sStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 sStar)
    ((continuousOn_chordResidual hf).mono (Ioc_subset_Ioo_right hf.lt_one)) fun s hs ↦ ?_
  rw [interior_Ioc] at hs; rw [(hasDerivAt_chordResidual hf ⟨hs.1, hs.2.trans hf.lt_one⟩).deriv]
  exact mul_neg_of_neg_of_pos (by linarith [hs.2, hf.lt_one]) (hf.deriv2_pos hs)

private lemma strictMonoOn_chordResidual_right_of_one_le (hf : IsSShapedFlow f sStar)
    (hΛ : 1 ≤ Λ) : StrictMonoOn (chordResidual f Λ) (Ico sStar 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico sStar 1)
    ((continuousOn_chordResidual hf).mono (Ico_subset_Ioo_left hf.pos)) fun s hs ↦ ?_
  rw [interior_Ico] at hs; rw [(hasDerivAt_chordResidual hf ⟨hf.pos.trans hs.1, hs.2⟩).deriv]
  exact mul_pos_of_neg_of_neg (by linarith [hs.2]) (hf.deriv2_neg hs)

private lemma chordResidual_inflection_pos_of_nonpos (hf : IsSShapedFlow f sStar) (hΛ : Λ ≤ 0) :
    0 < chordResidual f Λ sStar := by
  rw [show chordResidual f Λ sStar =
    (sStar * deriv f sStar - f sStar) + (-Λ) * (deriv f sStar - 1) by rw [chordResidual_def]; ring]
  nlinarith [hf.lt_mul_deriv_inflection, hf.one_lt_deriv_inflection]

private lemma chordResidual_inflection_neg_of_one_le (hf : IsSShapedFlow f sStar) (hΛ : 1 ≤ Λ) :
    chordResidual f Λ sStar < 0 := by
  rw [show chordResidual f Λ sStar = -((1 - sStar) * deriv f sStar - (1 - f sStar)) -
    (Λ - 1) * (deriv f sStar - 1) by rw [chordResidual_def]; ring]
  nlinarith [hf.one_sub_lt_mul_deriv_inflection, hf.one_lt_deriv_inflection]

/-- For every external reference state $\Lambda < 0 \lor 1 < \Lambda$, there exists a unique left
chord-tangency point $s_1 \in (0, s^*)$ satisfying $(s_1 - \Lambda) f'(s_1) = f(s_1) - \Lambda$. -/
theorem existsUnique_chordTangent_left (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    ∃! s₁, s₁ ∈ Ioo 0 sStar ∧ (s₁ - Λ) * deriv f s₁ = f s₁ - Λ := by
  have hcont := (continuousOn_chordResidual (Λ := Λ) hf).mono (Ioc_subset_Ioo_right hf.lt_one)
  rcases hΛ with hneg | hgt
  · simpa only [chordResidual_eq_zero_iff] using
      existsUnique_Ioo_of_strictMonoOn_Ioc hf.pos hcont
        (strictMonoOn_chordResidual_left_of_nonpos hf hneg.le)
        (tendsto_chordResidual_zero hf) hneg (chordResidual_inflection_pos_of_nonpos hf hneg.le)
  · simpa only [chordResidual_eq_zero_iff] using
      existsUnique_Ioo_of_strictAntiOn_Ioc hf.pos hcont
        (strictAntiOn_chordResidual_left_of_one_le hf hgt.le)
        (tendsto_chordResidual_zero hf) (zero_lt_one.trans hgt)
        (chordResidual_inflection_neg_of_one_le hf hgt.le)

/-- Existence and uniqueness of the left chord-tangency point $s_1 \in (0, s^*)$ solving
$f'(s_1) = (f(s_1) - \Lambda) / (s_1 - \Lambda)$ for $\Lambda < 0 \lor 1 < \Lambda$. -/
theorem existsUnique_chordTangent_left_div (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    ∃! s₁, s₁ ∈ Ioo 0 sStar ∧ deriv f s₁ = (f s₁ - Λ) / (s₁ - Λ) := by
  refine (existsUnique_congr fun s ↦ and_congr_right fun hs ↦ ?_).1
    (existsUnique_chordTangent_left hf hΛ)
  rw [← chordResidual_eq_zero_iff,
    chordResidual_eq_zero_iff_deriv_eq_div (ne_of_mem_Ioo_of_ext ⟨hs.1, hs.2.trans hf.lt_one⟩ hΛ)]

/-- For every external reference state $\Lambda < 0 \lor 1 < \Lambda$, there exists a unique right
chord-tangency point $s_2 \in (s^*, 1)$ satisfying $(s_2 - \Lambda) f'(s_2) = f(s_2) - \Lambda$. -/
theorem existsUnique_chordTangent_right (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    ∃! s₂, s₂ ∈ Ioo sStar 1 ∧ (s₂ - Λ) * deriv f s₂ = f s₂ - Λ := by
  have hcont := (continuousOn_chordResidual (Λ := Λ) hf).mono (Ico_subset_Ioo_left hf.pos)
  rcases hΛ with hneg | hgt
  · simpa only [chordResidual_eq_zero_iff] using
      existsUnique_Ioo_of_strictAntiOn_Ico hf.lt_one hcont
        (strictAntiOn_chordResidual_right_of_nonpos hf hneg.le)
        (chordResidual_inflection_pos_of_nonpos hf hneg.le)
        (tendsto_chordResidual_one hf) (by linarith)
  · simpa only [chordResidual_eq_zero_iff] using
      existsUnique_Ioo_of_strictMonoOn_Ico hf.lt_one hcont
        (strictMonoOn_chordResidual_right_of_one_le hf hgt.le)
        (chordResidual_inflection_neg_of_one_le hf hgt.le)
        (tendsto_chordResidual_one hf) (sub_pos.2 hgt)

/-- Existence and uniqueness of the right chord-tangency point $s_2 \in (s^*, 1)$ solving
$f'(s_2) = (f(s_2) - \Lambda) / (s_2 - \Lambda)$ for $\Lambda < 0 \lor 1 < \Lambda$. -/
theorem existsUnique_chordTangent_right_div (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    ∃! s₂, s₂ ∈ Ioo sStar 1 ∧ deriv f s₂ = (f s₂ - Λ) / (s₂ - Λ) := by
  refine (existsUnique_congr fun s ↦ and_congr_right fun hs ↦ ?_).1
    (existsUnique_chordTangent_right hf hΛ)
  rw [← chordResidual_eq_zero_iff,
    chordResidual_eq_zero_iff_deriv_eq_div (ne_of_mem_Ioo_of_ext ⟨hf.pos.trans hs.1, hs.2⟩ hΛ)]

/-- Unique left chord-tangency point $s_\Lambda^1 \in (0, s^*)$ for $\Lambda < 0 \lor 1 < \Lambda$.
-/
def chordTangentLeft (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) : ℝ :=
  (existsUnique_chordTangent_left hf hΛ).choose

theorem chordTangentLeft_def (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentLeft hf hΛ = (existsUnique_chordTangent_left hf hΛ).choose := rfl

/-- Membership of `chordTangentLeft hf hΛ` in $(0, s^*)$. -/
theorem chordTangentLeft_mem (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentLeft hf hΛ ∈ Ioo 0 sStar :=
  (existsUnique_chordTangent_left hf hΛ).choose_spec.1.1

/-- Membership of `chordTangentLeft hf hΛ` in $(0, 1)$. -/
theorem chordTangentLeft_mem_Ioo (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentLeft hf hΛ ∈ Ioo 0 1 :=
  ⟨(chordTangentLeft_mem hf hΛ).1, (chordTangentLeft_mem hf hΛ).2.trans hf.lt_one⟩

@[simp, grind =]
theorem chordTangentLeft_spec (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    (chordTangentLeft hf hΛ - Λ) * deriv f (chordTangentLeft hf hΛ) =
      f (chordTangentLeft hf hΛ) - Λ :=
  (existsUnique_chordTangent_left hf hΛ).choose_spec.1.2

@[simp, grind =]
theorem chordResidual_chordTangentLeft (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordResidual f Λ (chordTangentLeft hf hΛ) = 0 :=
  (chordResidual_eq_zero_iff f Λ _).2 (chordTangentLeft_spec hf hΛ)

/-- Distinctness of the left chord-tangency point `chordTangentLeft hf hΛ` from $\Lambda$. -/
theorem chordTangentLeft_ne_lambda (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentLeft hf hΛ ≠ Λ :=
  ne_of_mem_Ioo_of_ext (chordTangentLeft_mem_Ioo hf hΛ) hΛ

/-- Quotient form of the chord-tangency equation at `chordTangentLeft hf hΛ`. -/
theorem chordTangentLeft_div_eq (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    deriv f (chordTangentLeft hf hΛ) =
      (f (chordTangentLeft hf hΛ) - Λ) / (chordTangentLeft hf hΛ - Λ) :=
  (chordResidual_eq_zero_iff_deriv_eq_div (chordTangentLeft_ne_lambda hf hΛ)).1
    ((chordResidual_eq_zero_iff f Λ _).2 (chordTangentLeft_spec hf hΛ))

/-- Uniqueness of `chordTangentLeft hf hΛ` among roots in $(0, s^*)$ of the cleared chord-tangency
equation. -/
theorem chordTangentLeft_unique (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) {s : ℝ}
    (hs : s ∈ Ioo 0 sStar) (heq : (s - Λ) * deriv f s = f s - Λ) :
    s = chordTangentLeft hf hΛ :=
  (existsUnique_chordTangent_left hf hΛ).choose_spec.2 s ⟨hs, heq⟩

/-- Uniqueness of `chordTangentLeft hf hΛ` among solutions in $(0, s^*)$ to the quotient
chord-tangency equation. -/
theorem chordTangentLeft_unique_div (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) {s : ℝ}
    (hs : s ∈ Ioo 0 sStar) (heq : deriv f s = (f s - Λ) / (s - Λ)) :
    s = chordTangentLeft hf hΛ :=
  chordTangentLeft_unique hf hΛ hs ((chordResidual_eq_zero_iff f Λ s).1
    ((chordResidual_eq_zero_iff_deriv_eq_div
      (ne_of_mem_Ioo_of_ext ⟨hs.1, hs.2.trans hf.lt_one⟩ hΛ)).2 heq))

/-- Unique right chord-tangency point $s_\Lambda^2 \in (s^*, 1)$ for
$\Lambda < 0 \lor 1 < \Lambda$. -/
def chordTangentRight (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) : ℝ :=
  (existsUnique_chordTangent_right hf hΛ).choose

theorem chordTangentRight_def (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentRight hf hΛ = (existsUnique_chordTangent_right hf hΛ).choose := rfl

/-- Membership of `chordTangentRight hf hΛ` in $(s^*, 1)$. -/
theorem chordTangentRight_mem (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentRight hf hΛ ∈ Ioo sStar 1 :=
  (existsUnique_chordTangent_right hf hΛ).choose_spec.1.1

/-- Membership of `chordTangentRight hf hΛ` in $(0, 1)$. -/
theorem chordTangentRight_mem_Ioo (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentRight hf hΛ ∈ Ioo 0 1 :=
  ⟨hf.pos.trans (chordTangentRight_mem hf hΛ).1, (chordTangentRight_mem hf hΛ).2⟩

@[simp, grind =]
theorem chordTangentRight_spec (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    (chordTangentRight hf hΛ - Λ) * deriv f (chordTangentRight hf hΛ) =
      f (chordTangentRight hf hΛ) - Λ :=
  (existsUnique_chordTangent_right hf hΛ).choose_spec.1.2

@[simp, grind =]
theorem chordResidual_chordTangentRight (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordResidual f Λ (chordTangentRight hf hΛ) = 0 :=
  (chordResidual_eq_zero_iff f Λ _).2 (chordTangentRight_spec hf hΛ)

/-- Distinctness of the right chord-tangency point `chordTangentRight hf hΛ` from $\Lambda$. -/
theorem chordTangentRight_ne_lambda (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentRight hf hΛ ≠ Λ :=
  ne_of_mem_Ioo_of_ext (chordTangentRight_mem_Ioo hf hΛ) hΛ

/-- Quotient form of the chord-tangency equation at `chordTangentRight hf hΛ`. -/
theorem chordTangentRight_div_eq (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    deriv f (chordTangentRight hf hΛ) =
      (f (chordTangentRight hf hΛ) - Λ) / (chordTangentRight hf hΛ - Λ) :=
  (chordResidual_eq_zero_iff_deriv_eq_div (chordTangentRight_ne_lambda hf hΛ)).1
    ((chordResidual_eq_zero_iff f Λ _).2 (chordTangentRight_spec hf hΛ))

/-- Uniqueness of `chordTangentRight hf hΛ` among roots in $(s^*, 1)$ of the cleared
chord-tangency equation. -/
theorem chordTangentRight_unique (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) {s : ℝ}
    (hs : s ∈ Ioo sStar 1) (heq : (s - Λ) * deriv f s = f s - Λ) :
    s = chordTangentRight hf hΛ :=
  (existsUnique_chordTangent_right hf hΛ).choose_spec.2 s ⟨hs, heq⟩

/-- Uniqueness of `chordTangentRight hf hΛ` among solutions in $(s^*, 1)$ to the quotient
chord-tangency equation. -/
theorem chordTangentRight_unique_div (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) {s : ℝ}
    (hs : s ∈ Ioo sStar 1) (heq : deriv f s = (f s - Λ) / (s - Λ)) :
    s = chordTangentRight hf hΛ :=
  chordTangentRight_unique hf hΛ hs ((chordResidual_eq_zero_iff f Λ s).1
    ((chordResidual_eq_zero_iff_deriv_eq_div
      (ne_of_mem_Ioo_of_ext ⟨hf.pos.trans hs.1, hs.2⟩ hΛ)).2 heq))

/-- Strict ordering `chordTangentLeft hf hΛ < sStar`. -/
theorem chordTangentLeft_lt_inflection (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    chordTangentLeft hf hΛ < sStar := (chordTangentLeft_mem hf hΛ).2

/-- Strict ordering `sStar < chordTangentRight hf hΛ`. -/
theorem inflection_lt_chordTangentRight (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    sStar < chordTangentRight hf hΛ := (chordTangentRight_mem hf hΛ).1

/-- Strict ordering `chordTangentLeft hf hΛ < chordTangentRight hf hΛ` between the two
external chord-tangency branches. -/
theorem chordTangentLeft_lt_chordTangentRight (hf : IsSShapedFlow f sStar)
    (hΛ : Λ < 0 ∨ 1 < Λ) : chordTangentLeft hf hΛ < chordTangentRight hf hΛ :=
  (chordTangentLeft_lt_inflection hf hΛ).trans (inflection_lt_chordTangentRight hf hΛ)

/-- Distinctness of the left and right external chord-tangency points. -/
theorem chordTangentLeft_ne_chordTangentRight (hf : IsSShapedFlow f sStar)
    (hΛ : Λ < 0 ∨ 1 < Λ) : chordTangentLeft hf hΛ ≠ chordTangentRight hf hΛ :=
  (chordTangentLeft_lt_chordTangentRight hf hΛ).ne

/-- Complete two-branch characterization of the external chord-tangency locus on $(0, 1)$: for
$\Lambda < 0 \lor 1 < \Lambda$, the solutions to $f'(s) = (f(s) - \Lambda) / (s - \Lambda)$ in
$(0, 1)$ are precisely $\{s_\Lambda^1, s_\Lambda^2\}$. -/
theorem setOf_deriv_eq_div_eq_pair (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    {s ∈ Ioo 0 1 | deriv f s = (f s - Λ) / (s - Λ)} =
      {chordTangentLeft hf hΛ, chordTangentRight hf hΛ} := by
  ext s
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hs, hdiv⟩
    have hres : chordResidual f Λ s = 0 :=
      (chordResidual_eq_zero_iff_deriv_eq_div (ne_of_mem_Ioo_of_ext hs hΛ)).2 hdiv
    rcases lt_trichotomy s sStar with hlt | rfl | hgt
    · exact Or.inl (chordTangentLeft_unique_div hf hΛ ⟨hs.1, hlt⟩ hdiv)
    · exfalso
      rcases hΛ with hneg | hpos
      · exact (chordResidual_inflection_pos_of_nonpos hf hneg.le).ne' hres
      · exact (chordResidual_inflection_neg_of_one_le hf hpos.le).ne hres
    · exact Or.inr (chordTangentRight_unique_div hf hΛ ⟨hgt, hs.2⟩ hdiv)
  · rintro (rfl | rfl)
    · exact ⟨chordTangentLeft_mem_Ioo hf hΛ, chordTangentLeft_div_eq hf hΛ⟩
    · exact ⟨chordTangentRight_mem_Ioo hf hΛ, chordTangentRight_div_eq hf hΛ⟩

/-- Complete two-branch characterization of the zeros of `chordResidual f Λ` on $(0, 1)$ for
$\Lambda < 0 \lor 1 < \Lambda$. -/
theorem setOf_chordResidual_eq_zero_eq_pair (hf : IsSShapedFlow f sStar) (hΛ : Λ < 0 ∨ 1 < Λ) :
    {s ∈ Ioo 0 1 | chordResidual f Λ s = 0} =
      {chordTangentLeft hf hΛ, chordTangentRight hf hΛ} := by
  rw [← setOf_deriv_eq_div_eq_pair hf hΛ]
  ext s; simp only [mem_ofPred_eq, and_congr_right_iff]
  exact fun hs ↦ chordResidual_eq_zero_iff_deriv_eq_div (ne_of_mem_Ioo_of_ext hs hΛ)

/-- At the left endpoint $\Lambda = 0$, no chord-tangency state exists in $(0, s^*]$. -/
theorem not_exists_chordTangent_zero_left (hf : IsSShapedFlow f sStar) :
    ¬ ∃ s ∈ Ioc 0 sStar, s * deriv f s = f s :=
  fun ⟨_, hs, heq⟩ ↦ (hf.lt_mul_deriv_of_mem_Ioc hs).ne heq.symm

/-- At the left endpoint $\Lambda = 0$, there exists a unique interior Welge chord-tangency point
$s_2 \in (s^*, 1)$ satisfying $s_2 f'(s_2) = f(s_2)$. -/
theorem existsUnique_chordTangent_zero_right (hf : IsSShapedFlow f sStar) :
    ∃! s₂, s₂ ∈ Ioo sStar 1 ∧ s₂ * deriv f s₂ = f s₂ := by
  simpa only [chordResidual_eq_zero_iff, sub_zero] using
    existsUnique_Ioo_of_strictAntiOn_Ico hf.lt_one
      ((continuousOn_chordResidual (Λ := 0) hf).mono (Ico_subset_Ioo_left hf.pos))
      (strictAntiOn_chordResidual_right_of_nonpos hf le_rfl)
      (chordResidual_inflection_pos_of_nonpos hf le_rfl)
      (tendsto_chordResidual_one hf) (by norm_num)

/-- At the right endpoint $\Lambda = 1$, no chord-tangency state exists in $[s^*, 1)$. -/
theorem not_exists_chordTangent_one_right (hf : IsSShapedFlow f sStar) :
    ¬ ∃ s ∈ Ico sStar 1, (s - 1) * deriv f s = f s - 1 := by
  rintro ⟨s, hs, heq⟩; linarith [hf.one_sub_lt_mul_deriv_of_mem_Ico hs]

/-- At the right endpoint $\Lambda = 1$, there exists a unique interior chord-tangency point
$s_1 \in (0, s^*)$ satisfying $(s_1 - 1) f'(s_1) = f(s_1) - 1$. -/
theorem existsUnique_chordTangent_one_left (hf : IsSShapedFlow f sStar) :
    ∃! s₁, s₁ ∈ Ioo 0 sStar ∧ (s₁ - 1) * deriv f s₁ = f s₁ - 1 := by
  simpa only [chordResidual_eq_zero_iff] using
    existsUnique_Ioo_of_strictAntiOn_Ioc hf.pos
      ((continuousOn_chordResidual (Λ := 1) hf).mono (Ioc_subset_Ioo_right hf.lt_one))
      (strictAntiOn_chordResidual_left_of_one_le hf le_rfl)
      (tendsto_chordResidual_zero hf) zero_lt_one
      (chordResidual_inflection_neg_of_one_le hf le_rfl)

end SShapedChord

end ChordTangency

end ConservationLaw
