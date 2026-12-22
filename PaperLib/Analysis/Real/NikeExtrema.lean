/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Nike and Second Nike Theorems for Higher-Order Derivatives

This module establishes the **Nike theorem** of Malešević, Lutovac, and Banjac (2018) and the
**Second Nike theorem** of Malešević and Mihailović (2021) for real functions of one variable on
an open interval `(a, b)` (with explicit `(0, c)` specializations), together with the monotone
gluing lemmas yielding uniqueness of the interior local extremum (Remark 1 of Malešević and
Mihailović, 2021) and concrete polynomial non-vacuity and sharpness witnesses under standard Lean
axioms.

Both theorems proceed by backward sign-change induction on `iteratedDeriv k f` from `k = m - 1`
down to `k = 0`:
* In the **Nike theorem** (`Real.nike_unique_zero_and_min`), `0 < iteratedDeriv m f` on `(a, b)`
  makes `iteratedDeriv (m - 1) f` strictly increasing, changing sign from negative near `a` to
  positive near `b` at a unique point `z_{m-1} ∈ (a, b)`.
* In the **Second Nike theorem** (`Real.second_nike_unique_zero_and_min`), `iteratedDeriv m f`
  changes sign once from positive to negative at `x_m ∈ (a, b)`. Hence `iteratedDeriv (m - 1) f`
  is strictly increasing on `(a, x_m]` and strictly decreasing on `[x_m, b)`. Because it is
  positive in `𝓝[<] b`, strict antitonicity forces `0 < iteratedDeriv (m - 1) f` throughout
  `[x_m, b)`, producing a unique sign-change zero `z_{m-1} ∈ (a, x_m)`.
* In the shared inductive step (`k + 1 → k`), negativity of `iteratedDeriv (k + 1) f` on
  `(a, z)` and positivity on `(z, b)` make `iteratedDeriv k f` strictly decreasing on `(a, z]`
  (hence strictly negative on `(a, z]` by the left-endpoint hypothesis) and strictly increasing
  on `[z, b)`, yielding a unique sign-change zero `z_k ∈ (z, b)`. At `k = 1` this gives the
  unique local extremum `t ∈ (a, b)` (the strict global minimum), and at `k = 0` it gives the
  unique zero `x₀ ∈ (t, b)`.

## Main declarations

* `Real.lt_of_strictAntiOn_Ioc_of_strictMonoOn_Ico`,
  `Real.isLocalMin_of_strictAntiOn_Ioc_of_strictMonoOn_Ico`,
  `Real.eq_of_isLocalExtr_of_strictAntiOn_Ioc_of_strictMonoOn_Ico`,
  `Real.existsUnique_isLocalExtr_of_strictAntiOn_Ioc_of_strictMonoOn_Ico`,
  `Real.existsUnique_isLocalExtr_of_continuousOn_Ioo`: monotone gluing criteria showing that a
  function strictly decreasing on `(a, t]` and strictly increasing on `[t, b)` with `t ∈ (a, b)`
  has `t` as its strict global minimum and unique local extremum on `(a, b)`.
* `Real.nike_unique_zero_and_min`, `Real.nike_unique_zero_and_min_of_zero`: the Nike theorem for
  all `m ≥ 2` on `(a, b)` and `(0, c)`.
* `Real.second_nike_unique_zero_and_min`, `Real.second_nike_unique_zero_and_min_of_zero`: the
  Second Nike theorem for all `m ≥ 2` on `(a, b)` and `(0, c)`.
* `Real.nike_witness_quadratic`, `Real.second_nike_witness_cubic`,
  `Real.nike_sharpness_order_one`, `Real.second_nike_sharpness_right_deriv`: concrete polynomial
  non-vacuity and sharpness witnesses verified under standard Lean axioms.

## References

* Bojan Banjac, Branko Malesevic, Milos Micovic, Bojana Mihailovic, Milica Savatovic, *The best
  possible constants approach for Wilker-Cusa-Huygens inequalities via stratification*,
  arXiv:2404.05733 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-! ### 1. Monotone Gluing and Unique Local Extrema on Open Intervals -/

/-- If `f : ℝ → ℝ` is strictly decreasing on `(a, t]` and strictly increasing on `[t, b)` with
`t ∈ (a, b)`, then `f t < f u` for every `u ∈ (a, b)` distinct from `t`. -/
theorem lt_of_strictAntiOn_Ioc_of_strictMonoOn_Ico {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hanti : StrictAntiOn f (Set.Ioc a t))
    (hmono : StrictMonoOn f (Set.Ico t b)) :
    ∀ u ∈ Set.Ioo a b, u ≠ t → f t < f u := by
  intro u hu hut
  rcases lt_trichotomy u t with hlt | rfl | hgt
  · exact hanti ⟨hu.1, hlt.le⟩ ⟨ht.1, le_rfl⟩ hlt
  · exact absurd rfl hut
  · exact hmono ⟨le_rfl, ht.2⟩ ⟨hgt.le, hu.2⟩ hgt

/-- If `f : ℝ → ℝ` is strictly decreasing on `(a, t]` and strictly increasing on `[t, b)` with
`t ∈ (a, b)`, then `t` is a local minimum of `f`. -/
theorem isLocalMin_of_strictAntiOn_Ioc_of_strictMonoOn_Ico {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hanti : StrictAntiOn f (Set.Ioc a t))
    (hmono : StrictMonoOn f (Set.Ico t b)) :
    IsLocalMin f t := by
  have hmin : IsMinOn f (Set.Ioo a b) t := fun u hu ↦ by
    by_cases hut : u = t
    · exact hut ▸ le_rfl
    · exact (lt_of_strictAntiOn_Ioc_of_strictMonoOn_Ico ht hanti hmono u hu hut).le
  exact hmin.isLocalMin (isOpen_Ioo.mem_nhds ht)

/-- If `f : ℝ → ℝ` is strictly decreasing on `(a, t]` and strictly increasing on `[t, b)`, then
`t` is the only possible local extremum of `f` in `(a, b)`. -/
theorem eq_of_isLocalExtr_of_strictAntiOn_Ioc_of_strictMonoOn_Ico {f : ℝ → ℝ} {a b t : ℝ}
    (hanti : StrictAntiOn f (Set.Ioc a t)) (hmono : StrictMonoOn f (Set.Ico t b)) :
    ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t := by
  intro u hu hex
  by_contra hut
  rcases hex with hmin | hmax
  · rcases lt_or_gt_of_ne hut with hlt | hgt
    · have : NeBot (𝓝[>] u) := nhdsGT_neBot_of_exists_gt ⟨t, hlt⟩
      rcases ((hmin.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt)).exists with
        ⟨x, hle, hx⟩
      exact absurd (hanti ⟨hu.1, hlt.le⟩ ⟨hu.1.trans hx.1, hx.2.le⟩ hx.1) (not_lt_of_ge hle)
    · have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨t, hgt⟩
      rcases ((hmin.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hgt)).exists with
        ⟨x, hle, hx⟩
      exact absurd (hmono ⟨hx.1.le, hx.2.trans hu.2⟩ ⟨hgt.le, hu.2⟩ hx.2) (not_lt_of_ge hle)
  · rcases lt_or_gt_of_ne hut with hlt | hgt
    · have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨a, hu.1⟩
      rcases ((hmax.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hu.1)).exists with
        ⟨x, hle, hx⟩
      exact absurd (hanti ⟨hx.1, hx.2.le.trans hlt.le⟩ ⟨hu.1, hlt.le⟩ hx.2) (not_lt_of_ge hle)
    · have : NeBot (𝓝[>] u) := nhdsGT_neBot_of_exists_gt ⟨b, hu.2⟩
      rcases ((hmax.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.2)).exists with
        ⟨x, hle, hx⟩
      exact absurd (hmono ⟨hgt.le, hu.2⟩ ⟨hgt.le.trans hx.1.le, hx.2⟩ hx.1) (not_lt_of_ge hle)

/-- If `f : ℝ → ℝ` is strictly decreasing on `(a, t]` and strictly increasing on `[t, b)` with
`t ∈ (a, b)`, then `t` is the unique local extremum of `f` on `(a, b)`. -/
theorem existsUnique_isLocalExtr_of_strictAntiOn_Ioc_of_strictMonoOn_Ico {f : ℝ → ℝ}
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (hanti : StrictAntiOn f (Set.Ioc a t))
    (hmono : StrictMonoOn f (Set.Ico t b)) :
    ∃! t' ∈ Set.Ioo a b, IsLocalExtr f t' :=
  ⟨t, ⟨ht, Or.inl (isLocalMin_of_strictAntiOn_Ioc_of_strictMonoOn_Ico ht hanti hmono)⟩,
    fun u ⟨hu, hex⟩ ↦ eq_of_isLocalExtr_of_strictAntiOn_Ioc_of_strictMonoOn_Ico
      hanti hmono u hu hex⟩

private lemma strictAntiOn_Ioc_of_continuousOn_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hcont : ContinuousOn f (Set.Ioo a b))
    (hanti : StrictAntiOn f (Set.Ioo a t)) :
    StrictAntiOn f (Set.Ioc a t) := by
  intro x hx y hy hxy
  rcases hy.2.eq_or_lt with rfl | hyt
  · have hlim : Tendsto f (𝓝[<] y) (𝓝 (f y)) :=
      (hcont.continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    have hmid : x < (x + y) / 2 := by linarith
    have hmidy : (x + y) / 2 < y := by linarith
    have hle_lim : f y ≤ f ((x + y) / 2) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hmidy] with w hw
      exact (hanti ⟨hx.1.trans hmid, hmidy⟩ ⟨hx.1.trans (hmid.trans hw.1), hw.2⟩ hw.1).le
    exact hle_lim.trans_lt (hanti ⟨hx.1, hxy⟩ ⟨hx.1.trans hmid, hmidy⟩ hmid)
  · exact hanti ⟨hx.1, hxy.trans hyt⟩ ⟨hy.1, hyt⟩ hxy

private lemma strictMonoOn_Ico_of_continuousOn_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hcont : ContinuousOn f (Set.Ioo a b))
    (hmono : StrictMonoOn f (Set.Ioo t b)) :
    StrictMonoOn f (Set.Ico t b) := by
  intro x hx y hy hxy
  have hanti_neg : StrictAntiOn (fun z ↦ f (-z)) (Set.Ioo (-b) (-t)) := fun u hu v hv huv ↦
    hmono ⟨lt_neg.mp hv.2, neg_lt.mp hv.1⟩ ⟨lt_neg.mp hu.2, neg_lt.mp hu.1⟩ (neg_lt_neg huv)
  have hcont_neg : ContinuousOn (fun z ↦ f (-z)) (Set.Ioo (-b) (-a)) :=
    hcont.comp continuous_neg.continuousOn fun z hz ↦ ⟨lt_neg.mp hz.2, neg_lt.mp hz.1⟩
  simpa only [neg_neg] using strictAntiOn_Ioc_of_continuousOn_Ioo
    ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩ hcont_neg hanti_neg
    ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩ (neg_lt_neg hxy)

/-- If `f : ℝ → ℝ` is continuous on `(a, b)`, strictly decreasing on `(a, t)`, and strictly
increasing on `(t, b)` for some `t ∈ (a, b)`, then `t` is the strict global minimum on `(a, b)`,
a local minimum, and the unique local extremum of `f` on `(a, b)`. -/
theorem existsUnique_isLocalExtr_of_continuousOn_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hcont : ContinuousOn f (Set.Ioo a b))
    (hanti : StrictAntiOn f (Set.Ioo a t)) (hmono : StrictMonoOn f (Set.Ioo t b)) :
    (∀ u ∈ Set.Ioo a b, u ≠ t → f t < f u) ∧ IsLocalMin f t ∧
      (∃! t' ∈ Set.Ioo a b, IsLocalExtr f t') := by
  have hanti_ioc := strictAntiOn_Ioc_of_continuousOn_Ioo ht hcont hanti
  have hmono_ico := strictMonoOn_Ico_of_continuousOn_Ioo ht hcont hmono
  exact ⟨lt_of_strictAntiOn_Ioc_of_strictMonoOn_Ico ht hanti_ioc hmono_ico,
    isLocalMin_of_strictAntiOn_Ioc_of_strictMonoOn_Ico ht hanti_ioc hmono_ico,
    existsUnique_isLocalExtr_of_strictAntiOn_Ioc_of_strictMonoOn_Ico ht hanti_ioc hmono_ico⟩

/-! ### 2. Backward Sign-Change Induction for Higher-Order Derivatives -/

private def SignChangeOn (g : ℝ → ℝ) (a b z : ℝ) : Prop :=
  z ∈ Set.Ioo a b ∧ (∀ x ∈ Set.Ioo a z, g x < 0) ∧ g z = 0 ∧ (∀ x ∈ Set.Ioo z b, 0 < g x)

private lemma interior_Ioc_subset_Ioo (a b : ℝ) : interior (Set.Ioc a b) ⊆ Set.Ioo a b := by
  intro x hx
  refine ⟨(interior_subset hx).1, ?_⟩
  change x ∈ Set.Iio b
  rw [← interior_Iic]
  exact interior_mono Set.Ioc_subset_Iic_self hx

private lemma strictAntiOn_Ioc_of_deriv_neg_Ioo {g : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hg : ContinuousOn g (Set.Ioo a b))
    (hneg : ∀ x ∈ Set.Ioo a t, deriv g x < 0) :
    StrictAntiOn g (Set.Ioc a t) :=
  strictAntiOn_of_deriv_neg (convex_Ioc a t)
    (hg.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩)
    fun x hx ↦ hneg x (interior_Ioc_subset_Ioo a t hx)

private lemma strictMonoOn_Ioc_of_deriv_pos_Ioo {g : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hg : ContinuousOn g (Set.Ioo a b))
    (hpos : ∀ x ∈ Set.Ioo a t, 0 < deriv g x) :
    StrictMonoOn g (Set.Ioc a t) :=
  strictMonoOn_of_deriv_pos (convex_Ioc a t)
    (hg.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩)
    fun x hx ↦ hpos x (interior_Ioc_subset_Ioo a t hx)

private lemma strictMonoOn_Ico_of_deriv_pos_Ioo {g : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hg : ContinuousOn g (Set.Ioo a b))
    (hpos : ∀ x ∈ Set.Ioo t b, 0 < deriv g x) :
    StrictMonoOn g (Set.Ico t b) :=
  strictMonoOn_of_deriv_pos (convex_Ico t b)
    (hg.mono fun _ hx ↦ ⟨ht.1.trans_le hx.1, hx.2⟩)
    fun x hx ↦ hpos x (by rwa [interior_Ico] at hx)

private lemma strictAntiOn_Ico_of_deriv_neg_Ioo {g : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hg : ContinuousOn g (Set.Ioo a b))
    (hneg : ∀ x ∈ Set.Ioo t b, deriv g x < 0) :
    StrictAntiOn g (Set.Ico t b) :=
  strictAntiOn_of_deriv_neg (convex_Ico t b)
    (hg.mono fun _ hx ↦ ⟨ht.1.trans_le hx.1, hx.2⟩)
    fun x hx ↦ hneg x (by rwa [interior_Ico] at hx)

private lemma signChangeOn_step {f : ℝ → ℝ} {a b z : ℝ} {k : ℕ}
    (hdiff : DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b))
    (hleft : ∀ᶠ x in 𝓝[>] a, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] b, 0 < iteratedDeriv k f x)
    (hz : SignChangeOn (iteratedDeriv (k + 1) f) a b z) :
    ∃ z' ∈ Set.Ioo z b, SignChangeOn (iteratedDeriv k f) a b z' := by
  rcases hz with ⟨hz_mem, hz_neg, _, hz_pos⟩
  have hg_cont : ContinuousOn (iteratedDeriv k f) (Set.Ioo a b) := hdiff.continuousOn
  have hanti : StrictAntiOn (iteratedDeriv k f) (Set.Ioc a z) :=
    strictAntiOn_Ioc_of_deriv_neg_Ioo hz_mem hg_cont fun x hx ↦ by
      rw [← iteratedDeriv_succ]; exact hz_neg x hx
  have hmono : StrictMonoOn (iteratedDeriv k f) (Set.Ico z b) :=
    strictMonoOn_Ico_of_deriv_pos_Ioo hz_mem hg_cont fun x hx ↦ by
      rw [← iteratedDeriv_succ]; exact hz_pos x hx
  have hle_neg : ∀ y ∈ Set.Ioc a z, iteratedDeriv k f y < 0 := fun y hy ↦ by
    have : NeBot (𝓝[>] a) := nhdsGT_neBot_of_exists_gt ⟨y, hy.1⟩
    rcases (hleft.and (Ioo_mem_nhdsGT hy.1)).exists with ⟨u, hu_neg, hu_oo⟩
    exact (hanti ⟨hu_oo.1, hu_oo.2.le.trans hy.2⟩ hy hu_oo.2).trans hu_neg
  have : NeBot (𝓝[<] b) := nhdsLT_neBot_of_exists_lt ⟨z, hz_mem.2⟩
  rcases (hright.and (Ioo_mem_nhdsLT hz_mem.2)).exists with ⟨v, hv_pos, hv_oo⟩
  have hcont_zv : ContinuousOn (iteratedDeriv k f) (Set.Icc z v) :=
    hg_cont.mono fun x hx ↦ ⟨hz_mem.1.trans_le hx.1, hx.2.trans_lt hv_oo.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (iteratedDeriv k f z) (iteratedDeriv k f v) :=
    ⟨hle_neg z ⟨hz_mem.1, le_rfl⟩, hv_pos⟩
  rcases intermediate_value_Ioo hv_oo.1.le hcont_zv h0_mem with ⟨z', hz'_zv, hz'_zero⟩
  have hz'_zb : z' ∈ Set.Ioo z b := ⟨hz'_zv.1, hz'_zv.2.trans hv_oo.2⟩
  refine ⟨z', hz'_zb, ⟨hz_mem.1.trans hz'_zb.1, hz'_zb.2⟩, ?_, hz'_zero, ?_⟩
  · intro x hx
    rcases le_or_gt x z with hxz | hzx
    · exact hle_neg x ⟨hx.1, hxz⟩
    · rw [← hz'_zero]
      exact hmono ⟨hzx.le, hx.2.trans hz'_zb.2⟩ ⟨hz'_zb.1.le, hz'_zb.2⟩ hx.2
  · intro x hx
    rw [← hz'_zero]
    exact hmono ⟨hz'_zb.1.le, hz'_zb.2⟩ ⟨(hz'_zb.1.trans hx.1).le, hx.2⟩ hx.1

private lemma signChangeOn_iteratedDeriv_one {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b))
    (hleft : ∀ᶠ x in 𝓝[>] a, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] b, ∀ k < m, 0 < iteratedDeriv k f x)
    (hbase : ∃ z, SignChangeOn (iteratedDeriv (m - 1) f) a b z) :
    ∃ t, SignChangeOn (iteratedDeriv 1 f) a b t := by
  have hdown : ∀ d ≤ m - 2, ∃ z, SignChangeOn (iteratedDeriv (m - 1 - d) f) a b z := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hd
      rcases ih (Nat.le_of_succ_le hd) with ⟨z, hz⟩
      have hk : m - 1 - (d + 1) + 1 = m - 1 - d := by omega
      have hk_lt : m - 1 - (d + 1) < m := by omega
      rw [← hk] at hz
      rcases signChangeOn_step (hdiff _ hk_lt)
        (hleft.mono fun x hx ↦ hx _ hk_lt)
        (hright.mono fun x hx ↦ hx _ hk_lt) hz with ⟨z', _, hz'⟩
      exact ⟨z', hz'⟩
  have h1 : m - 1 - (m - 2) = 1 := by omega
  simpa [h1] using hdown (m - 2) le_rfl

private lemma nike_conclusion_of_signChangeOn_m_pred {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b))
    (hleft : ∀ᶠ x in 𝓝[>] a, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] b, ∀ k < m, 0 < iteratedDeriv k f x)
    (hbase : ∃ z, SignChangeOn (iteratedDeriv (m - 1) f) a b z) :
    ∃ x₀ ∈ Set.Ioo a b,
      (∀ x ∈ Set.Ioo a x₀, f x < 0) ∧
      f x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ b, 0 < f x) ∧
      (∀ x ∈ Set.Ioo a b, f x = 0 → x = x₀) ∧
      ∃ t ∈ Set.Ioo a x₀,
        (∀ x ∈ Set.Ioo a b, x ≠ t → f t < f x) ∧
        f t < 0 ∧
        IsLocalMin f t ∧
        (∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t) := by
  rcases signChangeOn_iteratedDeriv_one hm hdiff hleft hright hbase with ⟨t, ht⟩
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo a b) := by
    simpa [iteratedDeriv_zero] using hdiff 0 (by omega)
  have hf_diff0 : DifferentiableOn ℝ (iteratedDeriv 0 f) (Set.Ioo a b) := by
    simpa [iteratedDeriv_zero] using hf_diff
  have hleft0 : ∀ᶠ x in 𝓝[>] a, iteratedDeriv 0 f x < 0 :=
    hleft.mono fun x hx ↦ hx 0 (by omega)
  have hright0 : ∀ᶠ x in 𝓝[<] b, 0 < iteratedDeriv 0 f x :=
    hright.mono fun x hx ↦ hx 0 (by omega)
  rcases signChangeOn_step hf_diff0 hleft0 hright0 (by simpa using ht) with
    ⟨x₀, hx₀_tb, hx₀⟩
  simp only [iteratedDeriv_zero] at hx₀
  rcases hx₀ with ⟨hx₀_ab, hx₀_neg, hx₀_zero, hx₀_pos⟩
  have huniq : ∀ x ∈ Set.Ioo a b, f x = 0 → x = x₀ := fun x hx hfx ↦ by
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · exact absurd hfx (ne_of_lt (hx₀_neg x ⟨hx.1, hlt⟩))
    · rfl
    · exact absurd hfx (ne_of_gt (hx₀_pos x ⟨hgt, hx.2⟩))
  have hanti : StrictAntiOn f (Set.Ioc a t) :=
    strictAntiOn_Ioc_of_deriv_neg_Ioo ht.1 hf_diff.continuousOn fun x hx ↦ by
      rw [← iteratedDeriv_one]; exact ht.2.1 x hx
  have hmono : StrictMonoOn f (Set.Ico t b) :=
    strictMonoOn_Ico_of_deriv_pos_Ioo ht.1 hf_diff.continuousOn fun x hx ↦ by
      rw [← iteratedDeriv_one]; exact ht.2.2.2 x hx
  have ht_ax₀ : t ∈ Set.Ioo a x₀ := ⟨ht.1.1, hx₀_tb.1⟩
  exact ⟨x₀, hx₀_ab, hx₀_neg, hx₀_zero, hx₀_pos, huniq, t, ht_ax₀,
    lt_of_strictAntiOn_Ioc_of_strictMonoOn_Ico ht.1 hanti hmono, hx₀_neg t ht_ax₀,
    isLocalMin_of_strictAntiOn_Ioc_of_strictMonoOn_Ico ht.1 hanti hmono,
    eq_of_isLocalExtr_of_strictAntiOn_Ioc_of_strictMonoOn_Ico hanti hmono⟩

/-! ### 3. The Nike Theorem and the Second Nike Theorem -/

/-- **Nike theorem** (Malešević, Lutovac, and Banjac, 2018; Remark 1 of Malešević and
Mihailović, 2021): if `f : ℝ → ℝ` has `m ≥ 2` derivatives on `(a, b)` with `0 < f^{(m)}` on
`(a, b)`, `f^{(k)} < 0` near `a⁺` for all `k < m`, and `0 < f^{(k)}` near `b⁻` for all `k < m`,
then `f` has a unique zero `x₀ ∈ (a, b)` (negative on `(a, x₀)` and positive on `(x₀, b)`) and a
unique local extremum `t ∈ (a, x₀)` on `(a, b)`, which is the strict global minimum on `(a, b)`.
-/
theorem nike_unique_zero_and_min {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b))
    (hm_pos : ∀ x ∈ Set.Ioo a b, 0 < iteratedDeriv m f x)
    (hleft : ∀ᶠ x in 𝓝[>] a, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] b, ∀ k < m, 0 < iteratedDeriv k f x) :
    ∃ x₀ ∈ Set.Ioo a b,
      (∀ x ∈ Set.Ioo a x₀, f x < 0) ∧
      f x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ b, 0 < f x) ∧
      (∀ x ∈ Set.Ioo a b, f x = 0 → x = x₀) ∧
      ∃ t ∈ Set.Ioo a x₀,
        (∀ x ∈ Set.Ioo a b, x ≠ t → f t < f x) ∧
        f t < 0 ∧
        IsLocalMin f t ∧
        (∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t) := by
  have hm_pred : m - 1 + 1 = m := by omega
  have hk_lt : m - 1 < m := by omega
  let g := iteratedDeriv (m - 1) f
  have hg_cont : ContinuousOn g (Set.Ioo a b) := (hdiff (m - 1) hk_lt).continuousOn
  have hg_mono : StrictMonoOn g (Set.Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hg_cont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    change 0 < deriv (iteratedDeriv (m - 1) f) x
    rw [← iteratedDeriv_succ, hm_pred]
    exact hm_pos x hx
  have : NeBot (𝓝[>] a) := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
  have : NeBot (𝓝[<] b) := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  rcases ((hleft.mono fun x hx ↦ hx (m - 1) hk_lt).and (Ioo_mem_nhdsGT hab)).exists with
    ⟨u, hu_neg, hu_oo⟩
  rcases ((hright.mono fun x hx ↦ hx (m - 1) hk_lt).and (Ioo_mem_nhdsLT hab)).exists with
    ⟨v, hv_pos, hv_oo⟩
  have huv : u < v := by
    by_contra hvu
    rcases (le_of_not_gt hvu).eq_or_lt with rfl | hlt
    · exact absurd (hv_pos.trans hu_neg) (lt_irrefl 0)
    · exact absurd ((hg_mono hv_oo hu_oo hlt).trans hu_neg) (not_lt_of_gt hv_pos)
  have hcont_uv : ContinuousOn g (Set.Icc u v) :=
    hg_cont.mono fun x hx ↦ ⟨hu_oo.1.trans_le hx.1, hx.2.trans_lt hv_oo.2⟩
  rcases intermediate_value_Ioo huv.le hcont_uv ⟨hu_neg, hv_pos⟩ with ⟨z, hz_uv, hz_zero⟩
  have hz_ab : z ∈ Set.Ioo a b := ⟨hu_oo.1.trans hz_uv.1, hz_uv.2.trans hv_oo.2⟩
  refine nike_conclusion_of_signChangeOn_m_pred hm hdiff hleft hright ⟨z, hz_ab, ?_, hz_zero, ?_⟩
  · intro x hx; rw [← hz_zero]; exact hg_mono ⟨hx.1, hx.2.trans hz_ab.2⟩ hz_ab hx.2
  · intro x hx; rw [← hz_zero]; exact hg_mono hz_ab ⟨hz_ab.1.trans hx.1, hx.2⟩ hx.1

/-- Specialization of `Real.nike_unique_zero_and_min` to `(0, c)` for `0 < c`. -/
theorem nike_unique_zero_and_min_of_zero {f : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hc : 0 < c) (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 c))
    (hm_pos : ∀ x ∈ Set.Ioo 0 c, 0 < iteratedDeriv m f x)
    (hleft : ∀ᶠ x in 𝓝[>] 0, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] c, ∀ k < m, 0 < iteratedDeriv k f x) :
    ∃ x₀ ∈ Set.Ioo 0 c,
      (∀ x ∈ Set.Ioo 0 x₀, f x < 0) ∧
      f x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ c, 0 < f x) ∧
      (∀ x ∈ Set.Ioo 0 c, f x = 0 → x = x₀) ∧
      ∃ t ∈ Set.Ioo 0 x₀,
        (∀ x ∈ Set.Ioo 0 c, x ≠ t → f t < f x) ∧
        f t < 0 ∧
        IsLocalMin f t ∧
        (∀ u ∈ Set.Ioo 0 c, IsLocalExtr f u → u = t) :=
  nike_unique_zero_and_min hc hm hdiff hm_pos hleft hright

/-- **Second Nike theorem** (Malešević and Mihailović, 2021): if `f : ℝ → ℝ` has `m ≥ 2`
derivatives on `(a, b)`, `f^{(m)}` changes sign once from positive to negative at `x_m ∈ (a, b)`,
`f^{(k)} < 0` near `a⁺` for all `k < m`, and `0 < f^{(k)}` near `b⁻` for all `k < m`, then `f`
has a unique zero `x₀ ∈ (a, b)` (negative on `(a, x₀)` and positive on `(x₀, b)`) and a unique
local extremum `t ∈ (a, x₀)` on `(a, b)`, which is the strict global minimum on `(a, b)`. -/
theorem second_nike_unique_zero_and_min {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b))
    (hm_sign : ∃ x_m ∈ Set.Ioo a b,
      (∀ x ∈ Set.Ioo a x_m, 0 < iteratedDeriv m f x) ∧
      iteratedDeriv m f x_m = 0 ∧
      (∀ x ∈ Set.Ioo x_m b, iteratedDeriv m f x < 0) ∧
      (∀ x ∈ Set.Ioo a b, iteratedDeriv m f x = 0 → x = x_m))
    (hleft : ∀ᶠ x in 𝓝[>] a, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] b, ∀ k < m, 0 < iteratedDeriv k f x) :
    ∃ x₀ ∈ Set.Ioo a b,
      (∀ x ∈ Set.Ioo a x₀, f x < 0) ∧
      f x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ b, 0 < f x) ∧
      (∀ x ∈ Set.Ioo a b, f x = 0 → x = x₀) ∧
      ∃ t ∈ Set.Ioo a x₀,
        (∀ x ∈ Set.Ioo a b, x ≠ t → f t < f x) ∧
        f t < 0 ∧
        IsLocalMin f t ∧
        (∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t) := by
  have hm_pred : m - 1 + 1 = m := by omega
  have hk_lt : m - 1 < m := by omega
  rcases hm_sign with ⟨x_m, hx_m, hm_pos, _, hm_neg, _⟩
  let g := iteratedDeriv (m - 1) f
  have hg_cont : ContinuousOn g (Set.Ioo a b) := (hdiff (m - 1) hk_lt).continuousOn
  have hg_mono : StrictMonoOn g (Set.Ioc a x_m) :=
    strictMonoOn_Ioc_of_deriv_pos_Ioo hx_m hg_cont fun x hx ↦ by
      change 0 < deriv (iteratedDeriv (m - 1) f) x
      rw [← iteratedDeriv_succ, hm_pred]; exact hm_pos x hx
  have hg_anti : StrictAntiOn g (Set.Ico x_m b) :=
    strictAntiOn_Ico_of_deriv_neg_Ioo hx_m hg_cont fun x hx ↦ by
      change deriv (iteratedDeriv (m - 1) f) x < 0
      rw [← iteratedDeriv_succ, hm_pred]; exact hm_neg x hx
  have : NeBot (𝓝[<] b) := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  have hg_pos_right : ∀ y ∈ Set.Ico x_m b, 0 < g y := fun y hy ↦ by
    have : NeBot (𝓝[<] b) := nhdsLT_neBot_of_exists_lt ⟨y, hy.2⟩
    rcases ((hright.mono fun x hx ↦ hx (m - 1) hk_lt).and (Ioo_mem_nhdsLT hy.2)).exists with
      ⟨v, hv_pos, hv_oo⟩
    exact hv_pos.trans (hg_anti hy ⟨hy.1.trans hv_oo.1.le, hv_oo.2⟩ hv_oo.1)
  have hgx_m_pos : 0 < g x_m := hg_pos_right x_m ⟨le_rfl, hx_m.2⟩
  have : NeBot (𝓝[>] a) := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
  rcases ((hleft.mono fun x hx ↦ hx (m - 1) hk_lt).and (Ioo_mem_nhdsGT hx_m.1)).exists with
    ⟨u, hu_neg, hu_oo⟩
  have hcont_ux : ContinuousOn g (Set.Icc u x_m) :=
    hg_cont.mono fun x hx ↦ ⟨hu_oo.1.trans_le hx.1, hx.2.trans_lt hx_m.2⟩
  rcases intermediate_value_Ioo hu_oo.2.le hcont_ux ⟨hu_neg, hgx_m_pos⟩ with
    ⟨z, hz_ux, hz_zero⟩
  have hz_ax : z ∈ Set.Ioo a x_m := ⟨hu_oo.1.trans hz_ux.1, hz_ux.2⟩
  have hz_ab : z ∈ Set.Ioo a b := ⟨hz_ax.1, hz_ax.2.trans hx_m.2⟩
  refine nike_conclusion_of_signChangeOn_m_pred hm hdiff hleft hright ⟨z, hz_ab, ?_, hz_zero, ?_⟩
  · intro x hx
    rw [← hz_zero]
    exact hg_mono ⟨hx.1, hx.2.le.trans hz_ax.2.le⟩ ⟨hz_ax.1, hz_ax.2.le⟩ hx.2
  · intro x hx
    rcases lt_or_ge x x_m with hxx | hxx
    · rw [← hz_zero]
      exact hg_mono ⟨hz_ax.1, hz_ax.2.le⟩ ⟨hz_ax.1.trans hx.1, hxx.le⟩ hx.1
    · exact hg_pos_right x ⟨hxx, hx.2⟩

/-- Specialization of `Real.second_nike_unique_zero_and_min` to `(0, c)` for `0 < c`. -/
theorem second_nike_unique_zero_and_min_of_zero {f : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hc : 0 < c) (hm : 2 ≤ m)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 c))
    (hm_sign : ∃ x_m ∈ Set.Ioo 0 c,
      (∀ x ∈ Set.Ioo 0 x_m, 0 < iteratedDeriv m f x) ∧
      iteratedDeriv m f x_m = 0 ∧
      (∀ x ∈ Set.Ioo x_m c, iteratedDeriv m f x < 0) ∧
      (∀ x ∈ Set.Ioo 0 c, iteratedDeriv m f x = 0 → x = x_m))
    (hleft : ∀ᶠ x in 𝓝[>] 0, ∀ k < m, iteratedDeriv k f x < 0)
    (hright : ∀ᶠ x in 𝓝[<] c, ∀ k < m, 0 < iteratedDeriv k f x) :
    ∃ x₀ ∈ Set.Ioo 0 c,
      (∀ x ∈ Set.Ioo 0 x₀, f x < 0) ∧
      f x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ c, 0 < f x) ∧
      (∀ x ∈ Set.Ioo 0 c, f x = 0 → x = x₀) ∧
      ∃ t ∈ Set.Ioo 0 x₀,
        (∀ x ∈ Set.Ioo 0 c, x ≠ t → f t < f x) ∧
        f t < 0 ∧
        IsLocalMin f t ∧
        (∀ u ∈ Set.Ioo 0 c, IsLocalExtr f u → u = t) :=
  second_nike_unique_zero_and_min hc hm hdiff hm_sign hleft hright

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

private lemma hasDerivAt_cubic {f f' : ℝ → ℝ} (a b c d : ℝ)
    (hf : ∀ x, f x = a * x ^ 3 + b * x ^ 2 + c * x + d)
    (hf' : ∀ x, f' x = 3 * a * x ^ 2 + 2 * b * x + c) (x : ℝ) :
    HasDerivAt f (f' x) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d)
      (a * ((3 : ℕ) * x ^ (3 - 1)) + b * ((2 : ℕ) * x ^ (2 - 1)) + c * 1 + 0) x :=
    ((((hasDerivAt_pow 3 x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul b)).add
      ((hasDerivAt_id' x).const_mul c)).add (hasDerivAt_const x d)
  rw [show f = fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d from funext hf, hf' x]
  convert h0 using 1
  norm_num; ring

private lemma differentiableOn_lt_two {f f' : ℝ → ℝ} {a b : ℝ}
    (h1 : Differentiable ℝ f) (h2 : Differentiable ℝ f') (hi1 : iteratedDeriv 1 f = f') :
    ∀ k < 2, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b) := fun k hk ↦ by
  match k with
  | 0 => simpa [iteratedDeriv_zero] using h1.differentiableOn
  | 1 => rw [hi1]; exact h2.differentiableOn
  | k + 2 => omega

private lemma eventually_lt_two_nhdsGT {f f' : ℝ → ℝ} (a : ℝ)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ f') (hi1 : iteratedDeriv 1 f = f')
    (ha : f a < 0) (ha' : f' a < 0) :
    ∀ᶠ x in 𝓝[>] a, ∀ k < 2, iteratedDeriv k f x < 0 := by
  have h0 : ∀ᶠ x in 𝓝[>] a, f x < 0 :=
    ((hf.continuous.tendsto a).mono_left nhdsWithin_le_nhds).eventually_lt tendsto_const_nhds ha
  have h1 : ∀ᶠ x in 𝓝[>] a, iteratedDeriv 1 f x < 0 := by
    rw [hi1]
    exact ((hf'.continuous.tendsto a).mono_left nhdsWithin_le_nhds).eventually_lt
      tendsto_const_nhds ha'
  filter_upwards [h0, h1] with x hx0 hx1 k hk
  match k with
  | 0 => simpa [iteratedDeriv_zero] using hx0
  | 1 => exact hx1
  | k + 2 => omega

private lemma eventually_pos_two_nhdsLT {f f' : ℝ → ℝ} (b : ℝ)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ f') (hi1 : iteratedDeriv 1 f = f')
    (hb : 0 < f b) (hb' : 0 < f' b) :
    ∀ᶠ x in 𝓝[<] b, ∀ k < 2, 0 < iteratedDeriv k f x := by
  have h0 : ∀ᶠ x in 𝓝[<] b, 0 < f x :=
    tendsto_const_nhds.eventually_lt ((hf.continuous.tendsto b).mono_left nhdsWithin_le_nhds) hb
  have h1 : ∀ᶠ x in 𝓝[<] b, 0 < iteratedDeriv 1 f x := by
    rw [hi1]
    exact tendsto_const_nhds.eventually_lt
      ((hf'.continuous.tendsto b).mono_left nhdsWithin_le_nhds) hb'
  filter_upwards [h0, h1] with x hx0 hx1 k hk
  match k with
  | 0 => simpa [iteratedDeriv_zero] using hx0
  | 1 => exact hx1
  | k + 2 => omega

/-- Non-vacuity witness for `Real.nike_unique_zero_and_min_of_zero` at order `m = 2`:
`f x = x ^ 2 - 4 * x - 5` on `(0, 6)` satisfies all hypotheses of the Nike theorem, with unique
zero `x₀ = 5` and unique local extremum (strict global minimum) `t = 2`. -/
theorem nike_witness_quadratic :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 - 4 * x - 5
    (∀ k < 2, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 6)) ∧
    (∀ x ∈ Set.Ioo 0 6, 0 < iteratedDeriv 2 f x) ∧
    (∀ᶠ x in 𝓝[>] 0, ∀ k < 2, iteratedDeriv k f x < 0) ∧
    (∀ᶠ x in 𝓝[<] 6, ∀ k < 2, 0 < iteratedDeriv k f x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 5, f x < 0) ∧ f 5 = 0 ∧ (∀ x ∈ Set.Ioo (5 : ℝ) 6, 0 < f x) ∧
    (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 5 ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 6, x ≠ 2 → f 2 < f x) ∧
    IsLocalMin f 2 ∧ (∀ u ∈ Set.Ioo (0 : ℝ) 6, IsLocalExtr f u → u = 2) := by
  intro f
  let f' : ℝ → ℝ := fun x ↦ 2 * x - 4
  have h1 : ∀ x, HasDerivAt f (f' x) x :=
    hasDerivAt_cubic 0 1 (-4) (-5) (fun x ↦ by dsimp [f]; ring) (fun x ↦ by dsimp [f']; ring)
  have h2 : ∀ x, HasDerivAt f' 2 x :=
    hasDerivAt_cubic 0 0 2 (-4) (fun x ↦ by dsimp [f']; ring) (fun _ ↦ by ring)
  have hi1 : iteratedDeriv 1 f = f' := by rw [iteratedDeriv_one]; exact funext fun x ↦ (h1 x).deriv
  have hi2 : iteratedDeriv 2 f = fun _ ↦ 2 := by
    rw [iteratedDeriv_succ, hi1]; exact funext fun x ↦ (h2 x).deriv
  have hf_diff : Differentiable ℝ f := fun x ↦ (h1 x).differentiableAt
  have hf'_diff : Differentiable ℝ f' := fun x ↦ (h2 x).differentiableAt
  have hdiff := differentiableOn_lt_two (a := 0) (b := 6) hf_diff hf'_diff hi1
  have hm_pos : ∀ x ∈ Set.Ioo 0 6, 0 < iteratedDeriv 2 f x := fun _ _ ↦ by rw [hi2]; norm_num
  have hleft := eventually_lt_two_nhdsGT 0 hf_diff hf'_diff hi1
    (by dsimp [f]; norm_num) (by dsimp [f']; norm_num)
  have hright := eventually_pos_two_nhdsLT 6 hf_diff hf'_diff hi1
    (by dsimp [f]; norm_num) (by dsimp [f']; norm_num)
  rcases nike_unique_zero_and_min_of_zero (by norm_num) le_rfl hdiff hm_pos hleft hright with
    ⟨x₀, _, hx₀_neg, hx₀_zero, hx₀_pos, huniq, t, ht_mem, ht_min, _, ht_loc, ht_uniq⟩
  have hx₀_eq : x₀ = 5 := (huniq 5 (by norm_num) (by dsimp [f]; norm_num)).symm
  subst hx₀_eq
  have ht_eq : t = 2 := by
    by_contra hne
    have h2_lt : f t < f 2 := ht_min 2 (by norm_num) (Ne.symm hne)
    have hge : f 2 ≤ f t := by dsimp [f]; nlinarith [sq_nonneg (t - 2)]
    linarith
  subst ht_eq
  exact ⟨hdiff, hm_pos, hleft, hright, hx₀_neg, hx₀_zero, hx₀_pos, ht_mem, ht_min, ht_loc,
    ht_uniq⟩

/-- Non-vacuity witness for `Real.second_nike_unique_zero_and_min_of_zero` at order `m = 2`:
`f x = -x ^ 3 + 6 * x ^ 2 - 3 * x - 11` on `(0, 3)` satisfies all hypotheses of the Second
Nike theorem with inflection sign-change point `x₂ = 2`. -/
theorem second_nike_witness_cubic :
    let f : ℝ → ℝ := fun x ↦ -x ^ 3 + 6 * x ^ 2 - 3 * x - 11
    (∀ k < 2, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 3)) ∧
    (∃ x₂ ∈ Set.Ioo 0 3,
      (∀ x ∈ Set.Ioo 0 x₂, 0 < iteratedDeriv 2 f x) ∧
      iteratedDeriv 2 f x₂ = 0 ∧
      (∀ x ∈ Set.Ioo x₂ 3, iteratedDeriv 2 f x < 0) ∧
      (∀ x ∈ Set.Ioo 0 3, iteratedDeriv 2 f x = 0 → x = x₂)) ∧
    (∀ᶠ x in 𝓝[>] 0, ∀ k < 2, iteratedDeriv k f x < 0) ∧
    (∀ᶠ x in 𝓝[<] 3, ∀ k < 2, 0 < iteratedDeriv k f x) ∧
    ∃ x₀ ∈ Set.Ioo 0 3,
      (∀ x ∈ Set.Ioo 0 x₀, f x < 0) ∧ f x₀ = 0 ∧ (∀ x ∈ Set.Ioo x₀ 3, 0 < f x) ∧
      ∃ t ∈ Set.Ioo 0 x₀, (∀ x ∈ Set.Ioo 0 3, x ≠ t → f t < f x) ∧ f t < 0 ∧
        IsLocalMin f t ∧ (∀ u ∈ Set.Ioo 0 3, IsLocalExtr f u → u = t) := by
  intro f
  let f' : ℝ → ℝ := fun x ↦ -3 * x ^ 2 + 12 * x - 3
  have h1 : ∀ x, HasDerivAt f (f' x) x :=
    hasDerivAt_cubic (-1) 6 (-3) (-11) (fun x ↦ by dsimp [f]; ring) (fun x ↦ by dsimp [f']; ring)
  have h2 : ∀ x, HasDerivAt f' (-6 * x + 12) x :=
    hasDerivAt_cubic 0 (-3) 12 (-3) (fun x ↦ by dsimp [f']; ring) (fun _ ↦ by ring)
  have hi1 : iteratedDeriv 1 f = f' := by rw [iteratedDeriv_one]; exact funext fun x ↦ (h1 x).deriv
  have hi2 : iteratedDeriv 2 f = fun x ↦ -6 * x + 12 := by
    rw [iteratedDeriv_succ, hi1]; exact funext fun x ↦ (h2 x).deriv
  have hf_diff : Differentiable ℝ f := fun x ↦ (h1 x).differentiableAt
  have hf'_diff : Differentiable ℝ f' := fun x ↦ (h2 x).differentiableAt
  have hdiff := differentiableOn_lt_two (a := 0) (b := 3) hf_diff hf'_diff hi1
  have hm_sign : ∃ x₂ ∈ Set.Ioo 0 3,
      (∀ x ∈ Set.Ioo 0 x₂, 0 < iteratedDeriv 2 f x) ∧
      iteratedDeriv 2 f x₂ = 0 ∧
      (∀ x ∈ Set.Ioo x₂ 3, iteratedDeriv 2 f x < 0) ∧
      (∀ x ∈ Set.Ioo 0 3, iteratedDeriv 2 f x = 0 → x = x₂) :=
    ⟨2, by norm_num, fun _ hx ↦ by rw [hi2]; linarith [hx.2], by rw [hi2]; norm_num,
      fun _ hx ↦ by rw [hi2]; linarith [hx.1], fun _ _ hx0 ↦ by rw [hi2] at hx0; linarith⟩
  have hleft := eventually_lt_two_nhdsGT 0 hf_diff hf'_diff hi1
    (by dsimp [f]; norm_num) (by dsimp [f']; norm_num)
  have hright := eventually_pos_two_nhdsLT 3 hf_diff hf'_diff hi1
    (by dsimp [f]; norm_num) (by dsimp [f']; norm_num)
  rcases second_nike_unique_zero_and_min_of_zero (by norm_num) le_rfl hdiff hm_sign hleft hright
    with ⟨x₀, hx₀_mem, hx₀_neg, hx₀_zero, hx₀_pos, _, t, ht_mem, ht_min, ht_neg, ht_loc, ht_u⟩
  exact ⟨hdiff, hm_sign, hleft, hright, x₀, hx₀_mem, hx₀_neg, hx₀_zero, hx₀_pos,
    t, ht_mem, ht_min, ht_neg, ht_loc, ht_u⟩

/-- Order sharpness (`m = 1` fails the extremum conclusion): `f x = x - 1` on `(0, 2)` satisfies
differentiability for `k < 1`, `0 < iteratedDeriv 1 f`, and both endpoint sign conditions for
`k < 1`, yet admits no local extremum anywhere in `(0, 2)`. -/
theorem nike_sharpness_order_one :
    let f : ℝ → ℝ := fun x ↦ x - 1
    (∀ k < 1, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 2)) ∧
    (∀ x ∈ Set.Ioo 0 2, 0 < iteratedDeriv 1 f x) ∧
    (∀ᶠ x in 𝓝[>] 0, ∀ k < 1, iteratedDeriv k f x < 0) ∧
    (∀ᶠ x in 𝓝[<] 2, ∀ k < 1, 0 < iteratedDeriv k f x) ∧
    ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 2, IsLocalExtr f t := by
  intro f
  have hd : ∀ x : ℝ, HasDerivAt f 1 x :=
    hasDerivAt_cubic 0 0 1 (-1) (fun x ↦ by dsimp [f]; ring) (fun _ ↦ by ring)
  have hf_diff : Differentiable ℝ f := fun x ↦ (hd x).differentiableAt
  have hi1 : iteratedDeriv 1 f = fun _ ↦ 1 := by
    rw [iteratedDeriv_one]; exact funext fun x ↦ (hd x).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simpa [iteratedDeriv_zero] using hf_diff.differentiableOn
  · intro x _; rw [hi1]; norm_num
  · have h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 0 :=
      ((hf_diff.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt
        tendsto_const_nhds (by dsimp [f]; norm_num)
    filter_upwards [h0] with x hx k hk
    have hk0 : k = 0 := by omega
    subst hk0; simpa [iteratedDeriv_zero] using hx
  · have h0 : ∀ᶠ x in 𝓝[<] (2 : ℝ), 0 < f x :=
      tendsto_const_nhds.eventually_lt
        ((hf_diff.continuous.tendsto 2).mono_left nhdsWithin_le_nhds) (by dsimp [f]; norm_num)
    filter_upwards [h0] with x hx k hk
    have hk0 : k = 0 := by omega
    subst hk0; simpa [iteratedDeriv_zero] using hx
  · rintro ⟨t, ht, hex⟩
    have hmono : StrictMono f := fun x y hxy ↦ by dsimp [f]; linarith
    rcases hex with hmin | hmax
    · have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
      rcases ((hmin.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ht.1)).exists with
        ⟨x, hle, hx⟩
      exact absurd (hmono hx.2) (not_lt_of_ge hle)
    · have : NeBot (𝓝[>] t) := nhdsGT_neBot_of_exists_gt ⟨2, ht.2⟩
      rcases ((hmax.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT ht.2)).exists with
        ⟨x, hle, hx⟩
      exact absurd (hmono hx.1) (not_lt_of_ge hle)

/-- Right-endpoint derivative sharpness for `Real.second_nike_unique_zero_and_min`: on `(0, 6)`,
`f x = -x ^ 3 + 9 * x ^ 2 - 15 * x - 1` satisfies `hdiff`, `hm_sign` at `x₂ = 3`, `hleft`, and
positivity of `f` itself near `6⁻` (omitting only positivity of `deriv f` near `6⁻`), yet admits
two distinct interior local extrema (`1` as a local minimum and `5` as a local maximum). -/
theorem second_nike_sharpness_right_deriv :
    let f : ℝ → ℝ := fun x ↦ -x ^ 3 + 9 * x ^ 2 - 15 * x - 1
    (∀ k < 2, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo 0 6)) ∧
    (∃ x₂ ∈ Set.Ioo 0 6,
      (∀ x ∈ Set.Ioo 0 x₂, 0 < iteratedDeriv 2 f x) ∧
      iteratedDeriv 2 f x₂ = 0 ∧
      (∀ x ∈ Set.Ioo x₂ 6, iteratedDeriv 2 f x < 0) ∧
      (∀ x ∈ Set.Ioo 0 6, iteratedDeriv 2 f x = 0 → x = x₂)) ∧
    (∀ᶠ x in 𝓝[>] 0, ∀ k < 2, iteratedDeriv k f x < 0) ∧
    (∀ᶠ x in 𝓝[<] 6, 0 < f x) ∧
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 6 ∧ (5 : ℝ) ∈ Set.Ioo (0 : ℝ) 6 ∧
    IsLocalMin f 1 ∧ IsLocalMax f 5 := by
  intro f
  let f' : ℝ → ℝ := fun x ↦ -3 * x ^ 2 + 18 * x - 15
  have h1 : ∀ x, HasDerivAt f (f' x) x :=
    hasDerivAt_cubic (-1) 9 (-15) (-1) (fun x ↦ by dsimp [f]; ring) (fun x ↦ by dsimp [f']; ring)
  have hd1 : deriv f = f' := funext fun x ↦ (h1 x).deriv
  have hi1 : iteratedDeriv 1 f = f' := by rw [iteratedDeriv_one, hd1]
  have h2 : ∀ x, HasDerivAt f' (-6 * x + 18) x :=
    hasDerivAt_cubic 0 (-3) 18 (-15) (fun x ↦ by dsimp [f']; ring) (fun _ ↦ by ring)
  have hi2 : iteratedDeriv 2 f = fun x ↦ -6 * x + 18 := by
    rw [iteratedDeriv_succ, hi1]; exact funext fun x ↦ (h2 x).deriv
  have hf_diff : Differentiable ℝ f := fun x ↦ (h1 x).differentiableAt
  have hf'_diff : Differentiable ℝ f' := fun x ↦ (h2 x).differentiableAt
  have hf'_fac : ∀ x : ℝ, f' x = -3 * (x - 1) * (x - 5) := fun x ↦ by dsimp [f']; ring
  have hanti_01 : ∀ x ∈ Set.Ioo 0 1, deriv f x < 0 := fun x hx ↦ by
    rw [hd1, hf'_fac]; nlinarith [hx.1, hx.2]
  have hmono_15 : ∀ x ∈ Set.Ioo 1 5, 0 < deriv f x := fun x hx ↦ by
    rw [hd1, hf'_fac]; nlinarith [hx.1, hx.2]
  have hanti_56 : ∀ x ∈ Set.Ioo 5 6, deriv f x < 0 := fun x hx ↦ by
    rw [hd1, hf'_fac]; nlinarith [hx.1, hx.2]
  refine ⟨differentiableOn_lt_two hf_diff hf'_diff hi1,
    ⟨3, by norm_num, fun _ hx ↦ by rw [hi2]; linarith [hx.2], by rw [hi2]; norm_num,
      fun _ hx ↦ by rw [hi2]; linarith [hx.1], fun _ _ hx0 ↦ by rw [hi2] at hx0; linarith⟩,
    eventually_lt_two_nhdsGT 0 hf_diff hf'_diff hi1 (by dsimp [f]; norm_num)
      (by dsimp [f']; norm_num),
    tendsto_const_nhds.eventually_lt ((hf_diff.continuous.tendsto 6).mono_left nhdsWithin_le_nhds)
      (by dsimp [f]; norm_num),
    by norm_num, by norm_num, ?_, ?_⟩
  · exact isLocalMin_of_strictAntiOn_Ioc_of_strictMonoOn_Ico (a := 0) (b := 5) (t := 1)
      (by norm_num)
      (strictAntiOn_Ioc_of_deriv_neg_Ioo (a := 0) (b := 5) (t := 1) (by norm_num)
        hf_diff.continuous.continuousOn hanti_01)
      (strictMonoOn_Ico_of_deriv_pos_Ioo (a := 0) (b := 5) (t := 1) (by norm_num)
        hf_diff.continuous.continuousOn hmono_15)
  · have hneg_diff : ContinuousOn (fun x ↦ -f x) (Set.Ioo 1 6) :=
      hf_diff.continuous.neg.continuousOn
    have hneg_deriv : ∀ x, deriv (fun t ↦ -f t) x = -deriv f x := fun x ↦ by simp
    have hneg_anti : StrictAntiOn (fun x ↦ -f x) (Set.Ioc 1 5) :=
      strictAntiOn_Ioc_of_deriv_neg_Ioo (a := 1) (b := 6) (t := 5) (by norm_num) hneg_diff
        fun x hx ↦ by rw [hneg_deriv]; exact neg_lt_zero.mpr (hmono_15 x hx)
    have hneg_mono : StrictMonoOn (fun x ↦ -f x) (Set.Ico 5 6) :=
      strictMonoOn_Ico_of_deriv_pos_Ioo (a := 1) (b := 6) (t := 5) (by norm_num) hneg_diff
        fun x hx ↦ by rw [hneg_deriv]; exact neg_pos.mpr (hanti_56 x hx)
    simpa only [neg_neg] using
      (isLocalMin_of_strictAntiOn_Ioc_of_strictMonoOn_Ico (a := 1) (b := 6) (t := 5)
        (by norm_num) hneg_anti hneg_mono).neg

end Real
