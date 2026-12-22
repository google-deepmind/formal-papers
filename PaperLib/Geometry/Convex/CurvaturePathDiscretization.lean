module

public import PaperLib.Geometry.Convex.CurvatureCentroid
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Geometry.Convex.NonSymmetricJohn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Total Variation Bound and Finite Discretization of the Curvature Path

This module establishes the John-position total-variation bound and finite directional
discretization of the curvature path `Convex.curvaturePath K` in finite-dimensional real inner
product spaces equipped with an additive Haar measure:

- `Convex.curvaturePath_john_variation_le`: the Euclidean path variation of
  `r ↦ A (curvaturePath K r)` over `r ≥ 0` is at most `4 * (Module.finrank ℝ E: ℝ) ^ 3` in John
  position `A '' K ⊆ q +ᵥ Metric.closedBall 0 (Module.finrank ℝ E)`.
- `Convex.exists_curvaturePath_discretization` and
  `Convex.exists_curvaturePath_discretization_interior`: for a convex body `K` in John position and
  `1 ≤ k`, there exists a `≤ (k + 1)`-point subset `D ⊆ interior K` (hence `D ⊆ K`) approximating
  every `curvaturePath K r` (`r ≥ 0`) within `(4 * d ^ 3 / k)` times the directional width of `K`.
- `Convex.exists_curvaturePath_discretization_of_compact_convex`: extension to arbitrary nonempty
  compact convex sets `K` (possibly lower-dimensional or singletons) and all strictly positive
  radii `r > 0`, obtained by factoring out the lowest positive Steiner power and applying John's
  theorem on `vectorSpan ℝ K`.

## Main declarations

- `Convex.curvaturePath_john_variation_le`
- `Convex.exists_curvaturePath_discretization`
- `Convex.exists_curvaturePath_discretization_interior`
- `Convex.exists_curvaturePath_discretization_of_compact_convex`

Textbook reference: R. Schneider (2014), *Convex Bodies: The Brunn-Minkowski Theory*, 2nd ed.,
Cambridge University Press, Section 5.4 (curvature centroids), combined with John's theorem and
bounded-variation bounds for real rational curves.

- module overview.
- `Convex.curvaturePath_john_variation_le`.
- `Convex.exists_curvaturePath_discretization`,
  `Convex.exists_curvaturePath_discretization_interior`.
-
  `Convex.exists_curvaturePath_discretization_of_compact_convex`.

## References

* Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, et
  al., *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms*, arXiv:2106.04819
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

section RationalVariation

private lemma range_sum_sub {k : ℕ} (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range k, (g (j + 1) - g j) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma poly_continuous (P : Polynomial ℝ) : Continuous (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Continuous.add (f := fun x ↦ p.eval x) (g := fun x ↦ q.eval x) hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Continuous.mul (f := fun _ : ℝ ↦ c) (g := fun x : ℝ ↦ x ^ n)
      continuous_const (continuous_id.pow n)

private lemma eval_sum_monomial {m : ℕ} (f : Fin m → ℝ) (s : ℝ) :
    (∑ i : Fin m, Polynomial.monomial i (f i)).eval s = ∑ i : Fin m, f i * s ^ (i : ℕ) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.eval_add,
      Polynomial.eval_monomial, ih]

private lemma eval_sum_monomial_filter {m : ℕ} (P_idx : Finset (Fin m)) (e : Fin m → ℕ)
    (f : Fin m → ℝ) (s : ℝ) :
    (∑ i ∈ P_idx, Polynomial.monomial (e i) (f i)).eval s =
      ∑ i ∈ P_idx, f i * s ^ (e i) := by
  classical
  induction P_idx using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.eval_add,
      Polynomial.eval_monomial, ih]

private lemma continuousOn_rat_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (S_idx : Finset (Fin m)) (e : Fin m → ℕ) (D_poly : Polynomial ℝ)
    (hD_pos : ∀ s : ℝ, 0 ≤ s → 0 < D_poly.eval s)
    (a : Fin m → ℝ) (v : Fin m → E) :
    ContinuousOn (fun s : ℝ ↦
      (D_poly.eval s)⁻¹ • ∑ i ∈ S_idx, (a i * s ^ (e i)) • v i) (Set.Ici 0) := by
  have hden : ContinuousOn (fun s : ℝ ↦ D_poly.eval s) (Set.Ici 0) :=
    (poly_continuous D_poly).continuousOn
  have hnum : ContinuousOn (fun s : ℝ ↦ ∑ i ∈ S_idx, (a i * s ^ (e i)) • v i) (Set.Ici 0) := by
    classical
    induction S_idx using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (((continuous_const.mul (continuous_id.pow (e i))).smul
        continuous_const).continuousOn).add ih
  exact (ContinuousOn.inv₀ hden fun s hs ↦ (hD_pos s hs).ne').smul hnum

private lemma monotone_on_Icc_of_le {k : ℕ} {s : ℕ → ℝ} (hs : MonotoneOn s (Set.Iic k))
    {j : ℕ} (hj : j ∈ Finset.range k) :
    s j ∈ Set.Icc (s 0) (s k) ∧ s (j + 1) ∈ Set.Icc (s 0) (s k) ∧ s j ≤ s (j + 1) := by
  have hjk : j < k := Finset.mem_range.mp hj
  exact ⟨⟨hs (Nat.zero_le k) hjk.le (Nat.zero_le j), hs hjk.le (Set.mem_Iic.mpr le_rfl) hjk.le⟩,
    ⟨hs (Nat.zero_le k) hjk (Nat.zero_le _), hs hjk (Set.mem_Iic.mpr le_rfl) hjk⟩,
    hs hjk.le hjk (Nat.le_succ j)⟩

private lemma monotone_range_var {f : ℝ → ℝ} {k : ℕ} {s : ℕ → ℝ}
    (hs : MonotoneOn s (Set.Iic k)) (hf : MonotoneOn f (Set.Icc (s 0) (s k))) :
    ∑ j ∈ Finset.range k, |f (s (j + 1)) - f (s j)| = f (s k) - f (s 0) := by
  rw [Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (sub_nonneg.mpr
    (let ⟨h1, h2, h3⟩ := monotone_on_Icc_of_le hs hj; hf h1 h2 h3))]
  exact range_sum_sub (fun i ↦ f (s i))

private lemma antitone_range_var {f : ℝ → ℝ} {k : ℕ} {s : ℕ → ℝ}
    (hs : MonotoneOn s (Set.Iic k)) (hf : AntitoneOn f (Set.Icc (s 0) (s k))) :
    ∑ j ∈ Finset.range k, |f (s (j + 1)) - f (s j)| = f (s 0) - f (s k) := by
  rw [Finset.sum_congr rfl fun j hj ↦ (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr
    (let ⟨h1, h2, h3⟩ := monotone_on_Icc_of_le hs hj; hf h1 h2 h3)))]
  simpa [sub_eq_add_neg, add_comm] using range_sum_sub (fun i ↦ -f (s i))

private lemma ratFun_monotone_or_antitone_on_Icc {D N : Polynomial ℝ}
    (hD_pos : ∀ r : ℝ, 0 ≤ r → 0 < D.eval r) {u v : ℝ} (hu : 0 ≤ u)
    (hW : ∀ x ∈ Set.Ioo u v, (Polynomial.wronskian D N).eval x ≠ 0) :
    MonotoneOn (fun r ↦ N.eval r / D.eval r) (Set.Icc u v) ∨
      AntitoneOn (fun r ↦ N.eval r / D.eval r) (Set.Icc u v) := by
  let f : ℝ → ℝ := fun r ↦ N.eval r / D.eval r; let W : Polynomial ℝ := Polynomial.wronskian D N
  have hf_cont : ContinuousOn f (Set.Icc u v) :=
    ContinuousOn.div (poly_continuous N).continuousOn (poly_continuous D).continuousOn
      fun x hx ↦ (hD_pos x (hu.trans hx.1)).ne'
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc u v)) := by
    rw [interior_Icc]; exact fun x hx ↦ (Polynomial.hasDerivAt_eval_div_eval
      (hD_pos x (hu.trans hx.1.le)).ne').differentiableAt.differentiableWithinAt
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioo u v) : deriv f x = W.eval x / D.eval x ^ 2 :=
    (Polynomial.hasDerivAt_eval_div_eval (hD_pos x (hu.trans hx.1.le)).ne').deriv
  by_cases hnonneg : ∀ x ∈ Set.Ioo u v, 0 ≤ W.eval x
  · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Icc u v) hf_cont hf_diff fun x hx ↦ ?_)
    rw [interior_Icc] at hx; rw [hderiv x hx]; exact div_nonneg (hnonneg x hx) (sq_nonneg _)
  · push Not at hnonneg; obtain ⟨x₀, hx₀, hx₀_neg⟩ := hnonneg
    refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Icc u v) hf_cont hf_diff fun x hx ↦ ?_)
    rw [interior_Icc] at hx; rw [hderiv x hx]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    by_contra hx_pos; have hx_pos' : 0 < W.eval x := lt_of_not_ge hx_pos
    rcases lt_trichotomy x₀ x with hlt | rfl | hgt
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (a := x₀) (b := x) (f := fun r ↦ W.eval r)
        hlt.le (poly_continuous W).continuousOn ⟨hx₀_neg.le, hx_pos'.le⟩
      exact hW c ⟨hx₀.1.trans_le hc.1, hc.2.trans_lt hx.2⟩ hc0
    · linarith
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (a := x) (b := x₀) (f := fun r ↦ W.eval r)
        hgt.le (poly_continuous W).continuousOn ⟨hx₀_neg.le, hx_pos'.le⟩
      exact hW c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hx₀.2⟩ hc0

private lemma ratFun_variation_le {d : ℕ} {D N : Polynomial ℝ}
    (hD_deg : D.natDegree ≤ d) (hN_deg : N.natDegree ≤ d)
    (hD_pos : ∀ r : ℝ, 0 ≤ r → 0 < D.eval r) {B : ℝ} (hB : 0 ≤ B)
    (hf_bound : ∀ r : ℝ, 0 ≤ r → |N.eval r / D.eval r| ≤ B)
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht0 : 0 ≤ t 0) (ht_mono : Monotone t) :
    ∑ j : Fin m,
      |N.eval (t j.succ) / D.eval (t j.succ) - N.eval (t j.castSucc) / D.eval (t j.castSucc)| ≤
      4 * (d : ℝ) * B := by
  let f : ℝ → ℝ := fun r ↦ N.eval r / D.eval r; let W : Polynomial ℝ := Polynomial.wronskian D N
  let t' : ℕ → ℝ := fun i ↦ if h : i < m + 1 then t ⟨i, h⟩ else t (Fin.last m)
  have ht'_0 : t' 0 = t 0 := by simp [t']
  have ht'_m : t' m = t (Fin.last m) := by simp [t', Fin.last]
  have ht'_mono : MonotoneOn t' (Set.Iic m) := fun a ha b hb hab ↦ by
    simp only [Set.mem_Iic] at ha hb
    simp only [t', show a < m + 1 by omega, show b < m + 1 by omega, ↓reduceDIte]
    exact ht_mono (Fin.mk_le_mk.mpr hab)
  have hsum_eq : ∑ j : Fin m, |f (t j.succ) - f (t j.castSucc)| =
      ∑ j ∈ Finset.range m, |f (t' (j + 1)) - f (t' j)| := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [t', Nat.succ_lt_succ j.isLt, Nat.lt_succ_of_lt j.isLt, ↓reduceDIte]; rfl
  rcases eq_or_ne W 0 with hW0 | hWne
  · have hf_cont : ContinuousOn f (Set.Ici 0) :=
      ContinuousOn.div (poly_continuous N).continuousOn (poly_continuous D).continuousOn
        fun x hx ↦ (hD_pos x hx).ne'
    have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici (0 : ℝ))) := by
      rw [interior_Ici]; exact fun x hx ↦ (Polynomial.hasDerivAt_eval_div_eval
        (hD_pos x hx.le).ne').differentiableAt.differentiableWithinAt
    have hd0 : ∀ x ∈ interior (Set.Ici (0 : ℝ)), deriv f x = 0 := by
      rw [interior_Ici]; intro x hx
      rw [(Polynomial.hasDerivAt_eval_div_eval (hD_pos x hx.le).ne').deriv]; simp [W, hW0]
    have hmon := monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont hf_diff fun x hx ↦ (hd0 x hx).ge
    have hant := antitoneOn_of_deriv_nonpos (convex_Ici 0) hf_cont hf_diff fun x hx ↦ (hd0 x hx).le
    have hconst : f (t' m) = f (t' 0) := by
      have hm0 : t' 0 ≤ t' m := ht'_mono (Nat.zero_le m) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)
      exact le_antisymm (hant (ht'_0 ▸ ht0) ((ht'_0 ▸ ht0).trans hm0) hm0)
        (hmon (ht'_0 ▸ ht0) ((ht'_0 ▸ ht0).trans hm0) hm0)
    change ∑ j : Fin m, |f (t j.succ) - f (t j.castSucc)| ≤ 4 * (d : ℝ) * B
    rw [hsum_eq, monotone_range_var ht'_mono (hmon.mono fun _ hx ↦ (ht'_0 ▸ ht0).trans hx.1),
      hconst, sub_self]; positivity
  · have hW_deg : W.natDegree < 2 * d :=
      (Polynomial.natDegree_wronskian_lt_add hWne).trans_le (by omega)
    let S : Finset ℝ := W.roots.toFinset.filter (fun x ↦ 0 < x)
    have hS_card : S.card ≤ W.natDegree := (Finset.card_filter_le _ _).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' W))
    have hind : ∀ n : ℕ, ∀ (k : ℕ) (s : ℕ → ℝ), 0 ≤ s 0 → MonotoneOn s (Set.Iic k) →
        (S.filter (fun x ↦ s 0 < x ∧ x < s k)).card ≤ n →
        ∑ j ∈ Finset.range k, |f (s (j + 1)) - f (s j)| ≤
          2 * (((S.filter (fun x ↦ s 0 < x ∧ x < s k)).card : ℝ) + 1) * B := by
      intro n; induction n with
      | zero =>
        intro k s hs0 hs_mono hcard
        have hemp : S.filter (fun x ↦ s 0 < x ∧ x < s k) = ∅ :=
          Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
        have hno_root : ∀ x ∈ Set.Ioo (s 0) (s k), W.eval x ≠ 0 := fun x hx hWx ↦ by
          have hm : x ∈ S.filter (fun y ↦ s 0 < y ∧ y < s k) := by
            simp [S, Polynomial.mem_roots', hWne, hWx, hs0.trans_lt hx.1, hx.1, hx.2]
          rw [hemp] at hm; exact Finset.notMem_empty x hm
        have h2B : |f (s k) - f (s 0)| ≤ 2 * B := (abs_sub _ _).trans ((add_le_add
          (hf_bound _ (hs0.trans (hs_mono (Nat.zero_le k) (Set.mem_Iic.mpr le_rfl)
            (Nat.zero_le k))))
          (hf_bound _ hs0)).trans_eq (by ring))
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_add, mul_one]
        rcases ratFun_monotone_or_antitone_on_Icc hD_pos hs0 hno_root with hmon | hant
        · rw [monotone_range_var hs_mono hmon]; exact (le_abs_self _).trans h2B
        · rw [antitone_range_var hs_mono hant]
          exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le h2B)
      | succ n ih =>
        intro k s hs0 hs_mono hcard
        rcases Nat.eq_zero_or_pos (S.filter (fun x ↦ s 0 < x ∧ x < s k)).card with hc0 | hcpos
        · exact ih k s hs0 hs_mono (by omega)
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp hcpos
          obtain ⟨hzS, hsz0, hszk⟩ := Finset.mem_filter.mp hz
          have hk_pos : 0 < k := by
            by_contra hk0; have : k = 0 := by omega
            subst this; linarith
          let J : Finset ℕ := (Finset.range k).filter (fun j ↦ s j ≤ z)
          have hJ_ne : J.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, hsz0.le⟩⟩
          let j₀ : ℕ := J.max' hJ_ne
          have hj₀_lt : j₀ < k := Finset.mem_range.mp (Finset.mem_filter.mp (J.max'_mem hJ_ne)).1
          have hj₀_le : s j₀ ≤ z := (Finset.mem_filter.mp (J.max'_mem hJ_ne)).2
          have hj₀_ge : z ≤ s (j₀ + 1) := by
            by_cases hlast : j₀ + 1 = k
            · rw [hlast]; exact hszk.le
            · have hnot : j₀ + 1 ∉ J := fun hm ↦
                not_lt.mpr (Finset.le_max' J _ hm) (Nat.lt_succ_self j₀)
              simp only [J, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot
              exact (hnot (by omega)).le
          let k₁ := j₀ + 1; let s₁ : ℕ → ℝ := fun i ↦ if i ≤ j₀ then s i else z
          let k₂ := k - j₀; let s₂ : ℕ → ℝ := fun i ↦ if i = 0 then z else s (j₀ + i)
          have hs₁_0 : s₁ 0 = s 0 := by simp [s₁]
          have hs₁_last : s₁ k₁ = z := by simp [s₁, k₁]
          have hs₂_0 : s₂ 0 = z := by simp [s₂]
          have hs₂_last : s₂ k₂ = s k := by
            simp only [s₂, k₂]; split_ifs with h
            · omega
            · congr 1; omega
          have hs₁_mono : MonotoneOn s₁ (Set.Iic k₁) := fun a _ b _ hab ↦ by
            dsimp only [s₁]; split_ifs with ha0 hb0 hb0
            · exact hs_mono (ha0.trans hj₀_lt.le) (hb0.trans hj₀_lt.le) hab
            · exact (hs_mono (ha0.trans hj₀_lt.le) hj₀_lt.le ha0).trans hj₀_le
            · omega
            · exact le_rfl
          have hs₂_mono : MonotoneOn s₂ (Set.Iic k₂) := fun a ha b hb hab ↦ by
            simp only [Set.mem_Iic, k₂] at ha hb; have hak : j₀ + a ≤ k := by omega
            have hbk : j₀ + b ≤ k := by omega
            dsimp only [s₂]; split_ifs with ha0 hb0 hb0
            · exact le_rfl
            · exact hj₀_ge.trans (hs_mono hj₀_lt hbk (by omega))
            · omega
            · exact hs_mono hak hbk (by omega)
          let SL := S.filter (fun x ↦ s₁ 0 < x ∧ x < s₁ k₁)
          let SR := S.filter (fun x ↦ s₂ 0 < x ∧ x < s₂ k₂)
          have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun x hxL hxR ↦ by
            have h2 := (Finset.mem_filter.mp hxL).2.2; have h1 := (Finset.mem_filter.mp hxR).2.1
            rw [hs₁_last] at h2; rw [hs₂_0] at h1; linarith
          have hunion_sub : SL ∪ SR ⊆ (S.filter (fun x ↦ s 0 < x ∧ x < s k)).erase z :=
            fun x hx ↦ by
            rw [Finset.mem_erase]; rcases Finset.mem_union.mp hx with hxL | hxR
            · obtain ⟨hxS, hx1, hx2⟩ := Finset.mem_filter.mp hxL
              rw [hs₁_0] at hx1; rw [hs₁_last] at hx2
              exact ⟨hx2.ne, Finset.mem_filter.mpr ⟨hxS, hx1, hx2.trans hszk⟩⟩
            · obtain ⟨hxS, hx1, hx2⟩ := Finset.mem_filter.mp hxR
              rw [hs₂_0] at hx1; rw [hs₂_last] at hx2
              exact ⟨hx1.ne', Finset.mem_filter.mpr ⟨hxS, hsz0.trans hx1, hx2⟩⟩
          have hcard_erase :
              SL.card + SR.card ≤ (S.filter (fun x ↦ s 0 < x ∧ x < s k)).card - 1 := by
            have h1 := Finset.card_le_card hunion_sub; rwa [Finset.card_union_of_disjoint hdisj,
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hzS, hsz0, hszk⟩)] at h1
          have hcard_sum : SL.card + SR.card ≤ n := by omega
          have hih₁ := ih k₁ s₁ (hs₁_0 ▸ hs0) hs₁_mono (Nat.le_of_add_right_le hcard_sum)
          have hih₂ :=
            ih k₂ s₂ (hs₂_0 ▸ (hs0.trans hsz0.le)) hs₂_mono (Nat.le_of_add_left_le hcard_sum)
          have hsum₁ : ∑ i ∈ Finset.range k₁, |f (s₁ (i + 1)) - f (s₁ i)| =
              (∑ j ∈ Finset.range j₀, |f (s (j + 1)) - f (s j)|) + |f z - f (s j₀)| := by
            rw [show k₁ = j₀ + 1 from rfl, Finset.sum_range_succ]
            simp only [s₁, Nat.not_succ_le_self, ↓reduceIte, le_rfl]
            exact congrArg (· + |f z - f (s j₀)|) (Finset.sum_congr rfl fun j hj ↦ by
              have hjj : j < j₀ := Finset.mem_range.mp hj
              simp [show j + 1 ≤ j₀ by omega, hjj.le])
          have hsum₂ : ∑ i ∈ Finset.range k₂, |f (s₂ (i + 1)) - f (s₂ i)| =
              |f (s (j₀ + 1)) - f z| + ∑ j ∈ Finset.Ico (j₀ + 1) k, |f (s (j + 1)) - f (s j)| := by
            rw [show k₂ = (k - j₀ - 1) + 1 by omega, Finset.sum_range_succ']
            simp only [s₂, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            rw [show j₀ + (0 + 1) = j₀ + 1 by omega, add_comm]; congr 1
            rw [Finset.sum_Ico_eq_sum_range]; exact Finset.sum_congr rfl fun (i : ℕ) _ ↦ by
              rw [show j₀ + (i + 1 + 1) = j₀ + 1 + i + 1 by omega,
                show j₀ + (i + 1) = j₀ + 1 + i by omega]
          have hdecomp : ∑ j ∈ Finset.range k, |f (s (j + 1)) - f (s j)| =
              (∑ j ∈ Finset.range j₀, |f (s (j + 1)) - f (s j)|) + |f (s (j₀ + 1)) - f (s j₀)| +
                ∑ j ∈ Finset.Ico (j₀ + 1) k, |f (s (j + 1)) - f (s j)| := by
            rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj₀_lt), Finset.sum_range_succ]
          have hnat : ((SL.card : ℝ) + 1) + ((SR.card : ℝ) + 1) ≤
              (((S.filter (fun x ↦ s 0 < x ∧ x < s k)).card : ℝ) + 1) := by
            exact_mod_cast (by omega : SL.card + 1 + (SR.card + 1) ≤
              (S.filter (fun x ↦ s 0 < x ∧ x < s k)).card + 1)
          calc ∑ j ∈ Finset.range k, |f (s (j + 1)) - f (s j)|
              ≤ ∑ i ∈ Finset.range k₁, |f (s₁ (i + 1)) - f (s₁ i)| +
                  ∑ i ∈ Finset.range k₂, |f (s₂ (i + 1)) - f (s₂ i)| := by
                linarith [hdecomp, hsum₁, hsum₂, abs_sub_le (f (s (j₀ + 1))) (f z) (f (s j₀))]
            _ ≤ 2 * (((SL.card : ℝ) + 1) + ((SR.card : ℝ) + 1)) * B := by linarith [hih₁, hih₂]
            _ ≤ 2 * (((S.filter (fun x ↦ s 0 < x ∧ x < s k)).card : ℝ) + 1) * B := by
                nlinarith [show (0 : ℝ) ≤ B from hB]
    have hfin := hind S.card m t' (ht'_0 ▸ ht0) ht'_mono (Finset.card_filter_le _ _)
    have hcard_le : (S.filter (fun x ↦ t' 0 < x ∧ x < t' m)).card ≤ S.card :=
      Finset.card_filter_le _ _
    have hdeg_le : ((S.filter (fun x ↦ t' 0 < x ∧ x < t' m)).card : ℝ) + 1 ≤ 2 * (d : ℝ) := by
      exact_mod_cast (by omega : (S.filter (fun x ↦ t' 0 < x ∧ x < t' m)).card + 1 ≤ 2 * d)
    change ∑ j : Fin m, |f (t j.succ) - f (t j.castSucc)| ≤ 4 * (d : ℝ) * B
    calc ∑ j : Fin m, |f (t j.succ) - f (t j.castSucc)|
        = ∑ j ∈ Finset.range m, |f (t' (j + 1)) - f (t' j)| := hsum_eq
      _ ≤ 2 * (((S.filter (fun x ↦ t' 0 < x ∧ x < t' m)).card : ℝ) + 1) * B := hfin
      _ ≤ 4 * (d : ℝ) * B := by nlinarith [show (0 : ℝ) ≤ B from hB]

end RationalVariation

section GreedyPartition

private lemma greedy_curve_partition {W : Type*} [NormedAddCommGroup W]
    (γ : ℝ → W) (hcont : ContinuousOn γ (Set.Ici 0)) {δ : ℝ} (hδ_pos : 0 < δ) {k : ℕ}
    (hk : 1 ≤ k) (hvar : ∀ {m : ℕ} {r : Fin (m + 1) → ℝ}, 0 ≤ r 0 → Monotone r →
      ∑ j : Fin m, ‖γ (r j.succ) - γ (r j.castSucc)‖ ≤ (k : ℝ) * δ) :
    ∃ r : ℕ → ℝ, (∀ j : ℕ, 0 ≤ r j) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ j ∈ Finset.range (k + 1), ‖γ s - γ (r j)‖ ≤ δ := by
  classical
  let S (x : ℝ) : Set ℝ := Set.Ici x ∩ {s : ℝ | δ < ‖γ s - γ x‖}
  let r : ℕ → ℝ := Nat.rec 0 fun _ prev ↦ if (S prev).Nonempty then sInf (S prev) else prev
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun j ↦ by
    by_cases hne : (S (r j)).Nonempty
    · simp only [r, hne, ↓reduceIte]; exact le_csInf hne fun s hs ↦ hs.1
    · simp only [r, hne, ↓reduceIte, le_rfl]
  have hr_nn (j : ℕ) : 0 ≤ r j := hr_mono (Nat.zero_le j)
  have hstep_ge {j : ℕ} (hne : (S (r j)).Nonempty) : δ ≤ ‖γ (r (j + 1)) - γ (r j)‖ := by
    have hreq : r (j + 1) = sInf (S (r j)) := by
      change (if (S (r j)).Nonempty then sInf (S (r j)) else r j) = sInf (S (r j))
      exact ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    rw [hreq]; let g : ℝ → ℝ := fun s ↦ ‖γ s - γ (r j)‖
    let F : Set ℝ := Set.Ici (r j) ∩ (Set.Ici 0 ∩ g ⁻¹' Set.Ici δ)
    have hF_closed : IsClosed F := isClosed_Ici.inter
      (((hcont.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_Ici)
    have hSF : S (r j) ⊆ F := fun s hs ↦ ⟨hs.1, (hr_nn j).trans hs.1, le_of_lt hs.2⟩
    exact (hF_closed.closure_subset_iff.mpr hSF (csInf_mem_closure hne ⟨r j, fun s hs ↦ hs.1⟩)).2.2
  have hSk_empty : ¬ (S (r k)).Nonempty := by
    intro hSk
    have hS_all (j : ℕ) (hj : j ≤ k) : (S (r j)).Nonempty := by
      by_contra hemp
      have heq_const : ∀ m : ℕ, r (j + m) = r j := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hSjm : ¬ (S (r (j + m))).Nonempty := by rwa [ihm]
          calc r (j + (m + 1)) = r ((j + m) + 1) := by ring_nf
            _ = if (S (r (j + m))).Nonempty then sInf (S (r (j + m))) else r (j + m) := rfl
            _ = r (j + m) := by split_ifs; rfl
            _ = r j := ihm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj; rw [heq_const m] at hSk; exact hemp hSk
    have hvar_k := hvar (m := k + 1) (r := fun i : Fin (k + 2) ↦ r i) (hr_nn 0)
      (fun (a b : Fin (k + 2)) (hab : a ≤ b) ↦ hr_mono hab)
    have hlower : ((k + 1 : ℕ) : ℝ) * δ ≤
        ∑ j : Fin (k + 1), ‖γ (r j.succ) - γ (r j.castSucc)‖ :=
      (by simp : ((k + 1 : ℕ) : ℝ) * δ = ∑ _j : Fin (k + 1), δ).trans_le
        (Finset.sum_le_sum fun j _ ↦ hstep_ge (hS_all j (Nat.lt_succ_iff.mp j.isLt)))
    have hgt : (k : ℝ) * δ < ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
    linarith
  refine ⟨r, hr_nn, fun s hs ↦ ?_⟩
  rcases le_or_gt (r k) s with hge_rk | hlt_rk
  · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k),
      not_lt.mp fun hgt ↦ hSk_empty ⟨s, hge_rk, hgt⟩⟩
  · let decP : DecidablePred (fun j : ℕ ↦ r j ≤ s) := fun j ↦ Classical.propDecidable (r j ≤ s)
    let J : Finset ℕ := @Finset.filter ℕ (fun j : ℕ ↦ r j ≤ s) decP (Finset.range k)
    have hmemJ {j : ℕ} : j ∈ J ↔ j < k ∧ r j ≤ s := by
      simp only [J, @Finset.mem_filter ℕ _ decP, Finset.mem_range]
    have hJ_ne : J.Nonempty := ⟨0, hmemJ.mpr ⟨hk, hs⟩⟩; let j₀ : ℕ := J.max' hJ_ne
    obtain ⟨hj₀_lt, hj₀_le⟩ := hmemJ.mp (J.max'_mem hJ_ne)
    have hj₀_lt_s : s < r (j₀ + 1) := by
      by_cases hlast : j₀ + 1 = k
      · rwa [hlast]
      · have hnot : j₀ + 1 ∉ J := fun hm ↦
          not_lt.mpr (Finset.le_max' J _ hm) (Nat.lt_succ_self j₀)
        rw [hmemJ, not_and_or, not_lt, not_le] at hnot; exact hnot.resolve_left (by omega)
    refine ⟨j₀, Finset.mem_range.mpr (by omega), not_lt.mp fun hgt ↦ ?_⟩
    have hne : (S (r j₀)).Nonempty := ⟨s, hj₀_le, hgt⟩
    have hreq : r (j₀ + 1) = sInf (S (r j₀)) := by
      change (if (S (r j₀)).Nonempty then sInf (S (r j₀)) else r j₀) = sInf (S (r j₀))
      exact ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    exact not_le.mpr hj₀_lt_s (hreq ▸ csInf_le ⟨r j₀, fun x hx ↦ hx.1⟩ ⟨hj₀_le, hgt⟩)

end GreedyPartition

section ConvexBodyDiscretization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [Nontrivial E] in
/-- **John-position total variation bound for the curvature path** (Schneider 2014, Section 5.4).
If `K` is a convex body in a nontrivial `d`-dimensional real inner product space `E` and
`A : E ≃ₗ[ℝ] E`, `q : E` satisfy `A '' K ⊆ q +ᵥ Metric.closedBall 0 (Module.finrank ℝ E)`, then for
every finite nondecreasing partition `0 ≤ r 0 ≤ r 1 ≤ ... ≤ r m`, the path variation of
`r ↦ A (curvaturePath K r)` is at most `4 * (Module.finrank ℝ E : ℝ) ^ 3`. -/
theorem curvaturePath_john_variation_le {K : Set E} (hK : IsConvexBody K) {q : E} {A : E ≃ₗ[ℝ] E}
    (hK_sub : A '' K ⊆ q +ᵥ Metric.closedBall (0 : E) (Module.finrank ℝ E : ℝ))
    {m : ℕ} {r : Fin (m + 1) → ℝ} (hr0 : 0 ≤ r 0) (hr_mono : Monotone r) :
    ∑ j : Fin m, ‖A (curvaturePath K (r j.succ)) - A (curvaturePath K (r j.castSucc))‖ ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 3 := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨a, c, ha_nn, _, ha0_pos, _, _, _, _, _, hcurv⟩ :=
    exists_steiner_polynomial_and_curvature_centroids hK
  let b := stdOrthonormalBasis ℝ E
  let D : Polynomial ℝ := ∑ i : Fin (d + 1), Polynomial.monomial i (a i)
  have hD_deg : D.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)
  have hD_eval (s : ℝ) : D.eval s = ∑ i : Fin (d + 1), a i * s ^ (i : ℕ) := eval_sum_monomial a s
  have hD_pos (s : ℝ) (hs : 0 ≤ s) : 0 < D.eval s := by
    rw [hD_eval]; exact lt_of_lt_of_le ha0_pos (by
      simpa using Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ a i * s ^ (i : ℕ))
        (fun i _ ↦ mul_nonneg (ha_nn i) (pow_nonneg hs _)) (Finset.mem_univ (0 : Fin (d + 1))))
  have hbound_vec {x : E} (hx : x ∈ K) : ‖A x - q‖ ≤ (d : ℝ) := by
    obtain ⟨y, hy, hyq⟩ := Set.mem_vadd_set.mp (hK_sub ⟨x, hx, rfl⟩)
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rwa [show A x - q = y by rw [← hyq, vadd_eq_add]; abel]
  have hcoord (l : Fin d) :
      ∑ j : Fin m, |⟪A (curvaturePath K (r j.succ)) - A (curvaturePath K (r j.castSucc)), b l⟫| ≤
        4 * (d : ℝ) ^ 2 := by
    let N : Polynomial ℝ := ∑ i : Fin (d + 1), Polynomial.monomial i (a i * ⟪A (c i) - q, b l⟫)
    have hN_deg : N.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)
    have hrat (s : ℝ) (hs : 0 ≤ s) : N.eval s / D.eval s = ⟪A (curvaturePath K s) - q, b l⟫ := by
      have hDs : D.eval s ≠ 0 := (hD_pos s hs).ne'
      have hsum_ne : (∑ i : Fin (d + 1), a i * s ^ (i : ℕ)) ≠ 0 := by rwa [← hD_eval]
      rw [div_eq_iff hDs, hcurv s hs, map_smul, map_sum, hD_eval]; simp_rw [map_smul]
      have hsub_q : (∑ i : Fin (d + 1), a i * s ^ (i : ℕ))⁻¹ •
          (∑ i : Fin (d + 1), (a i * s ^ (i : ℕ)) • A (c i)) - q =
          (∑ i : Fin (d + 1), a i * s ^ (i : ℕ))⁻¹ •
            ∑ i : Fin (d + 1), (a i * s ^ (i : ℕ)) • (A (c i) - q) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_sub, smul_smul,
          inv_mul_cancel₀ hsum_ne, one_smul]
      rw [hsub_q, inner_smul_left, RCLike.conj_to_real, sum_inner]
      simp_rw [inner_smul_left, RCLike.conj_to_real]
      rw [mul_right_comm, inv_mul_cancel₀ hsum_ne, one_mul, eval_sum_monomial]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hrat_bound (s : ℝ) (hs : 0 ≤ s) : |N.eval s / D.eval s| ≤ (d : ℝ) := by
      rw [hrat s hs]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hbound_vec (curvaturePath_mem hK hs))
        (by rw [b.orthonormal.1 l]) (norm_nonneg _) (Nat.cast_nonneg d)).trans_eq (mul_one _))
    have hdiff (j : Fin m) :
        |⟪A (curvaturePath K (r j.succ)) - A (curvaturePath K (r j.castSucc)), b l⟫| =
          |N.eval (r j.succ) / D.eval (r j.succ) -
            N.eval (r j.castSucc) / D.eval (r j.castSucc)| := by
      rw [hrat _ (hr0.trans (hr_mono (Fin.zero_le _))),
        hrat _ (hr0.trans (hr_mono (Fin.zero_le _))), ← inner_sub_left]; congr 2; abel
    simp_rw [hdiff]; exact (ratFun_variation_le hD_deg hN_deg hD_pos (Nat.cast_nonneg d)
      hrat_bound hr0 hr_mono).trans_eq (by ring)
  calc ∑ j : Fin m, ‖A (curvaturePath K (r j.succ)) - A (curvaturePath K (r j.castSucc))‖
      ≤ ∑ j : Fin m, ∑ l : Fin d,
          |⟪A (curvaturePath K (r j.succ)) - A (curvaturePath K (r j.castSucc)), b l⟫| :=
        Finset.sum_le_sum fun j _ ↦ by
          conv_lhs =>
            rw [← b.sum_repr (A (curvaturePath K (r j.succ)) - A (curvaturePath K (r j.castSucc)))]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 l, mul_one,
              OrthonormalBasis.repr_apply_apply, real_inner_comm])
    _ = ∑ l : Fin d, ∑ j : Fin m,
          |⟪A (curvaturePath K (r j.succ)) - A (curvaturePath K (r j.castSucc)), b l⟫| :=
        Finset.sum_comm
    _ ≤ ∑ _l : Fin d, (4 * (d : ℝ) ^ 2) := Finset.sum_le_sum fun l _ ↦ hcoord l
    _ = 4 * (d : ℝ) ^ 3 := by simp; ring

private lemma exists_curvaturePath_discretization_nodes {K : Set E} (hK : IsConvexBody K)
    {q : E} {A : E ≃ₗ[ℝ] E} (hq_sub : q +ᵥ Metric.closedBall (0 : E) 1 ⊆ A '' K)
    (hK_sub : A '' K ⊆ q +ᵥ Metric.closedBall (0 : E) (Module.finrank ℝ E : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ nodes : Finset ℝ, nodes.card ≤ k + 1 ∧ (∀ r ∈ nodes, 0 ≤ r) ∧
      ∀ r : ℝ, 0 ≤ r → ∃ r₀ ∈ nodes, ∀ u : E, ‖u‖ = 1 →
        |⟪curvaturePath K r - curvaturePath K r₀, u⟫| ≤
          (4 * (Module.finrank ℝ E : ℝ) ^ 3 / (k : ℝ)) *
            (sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K)) := by
  classical
  let d : ℕ := Module.finrank ℝ E
  have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hk_cast_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := 4 * (d : ℝ) ^ 3 / (k : ℝ); have hδ_pos : 0 < δ := by positivity
  obtain ⟨a, c, ha_nn, _, ha0_pos, _, _, _, _, _, hcurv⟩ :=
    exists_steiner_polynomial_and_curvature_centroids hK
  let D_poly : Polynomial ℝ := ∑ i : Fin (d + 1), Polynomial.monomial i (a i)
  have hD_eval (s : ℝ) : D_poly.eval s = ∑ i : Fin (d + 1), a i * s ^ (i : ℕ) :=
    eval_sum_monomial a s
  have hD_pos (s : ℝ) (hs : 0 ≤ s) : 0 < D_poly.eval s := by
    rw [hD_eval]; exact lt_of_lt_of_le ha0_pos (by
      simpa using Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ a i * s ^ (i : ℕ))
        (fun i _ ↦ mul_nonneg (ha_nn i) (pow_nonneg hs _)) (Finset.mem_univ (0 : Fin (d + 1))))
  have hcont : ContinuousOn (fun s : ℝ ↦ A (curvaturePath K s)) (Set.Ici 0) :=
    (continuousOn_rat_finset Finset.univ Fin.val D_poly hD_pos a fun i ↦ A (c i)).congr
      fun s hs ↦ by
        dsimp only; rw [hcurv s hs, map_smul, map_sum, hD_eval]
        simp_rw [map_smul]; rfl
  obtain ⟨r, hr_nn, hcover⟩ :=
    greedy_curve_partition (fun s ↦ A (curvaturePath K s)) hcont hδ_pos hk
      (fun {m} {r'} hr0 hr' ↦ (curvaturePath_john_variation_le hK hK_sub hr0 hr').trans_eq (by
        have hk_ne : (k : ℝ) ≠ 0 := hk_cast_pos.ne'
        dsimp [d, δ]; field_simp [hk_ne]))
  let nodes : Finset ℝ := (Finset.range (k + 1)).image r
  refine ⟨nodes, Finset.card_image_le.trans_eq (Finset.card_range (k + 1)), ?_, ?_⟩
  · intro s hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hr_nn j
  · intro s hs; obtain ⟨j, hj_mem, hj⟩ := hcover s hs
    refine ⟨r j, Finset.mem_image_of_mem _ hj_mem, fun u _ ↦ ?_⟩
    let v : E := (ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap) u
    have hinner (z : E) : ⟪z, u⟫ = ⟪A z, v⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right A.symm.toContinuousLinearMap (A z) u]
      exact congrArg (inner ℝ · u) (A.symm_apply_apply z).symm
    have hwidth_ge :
        2 * ‖v‖ ≤ sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K) := by
      have himg_comp : IsCompact ((fun x ↦ ⟪u, x⟫) '' K) :=
        hK.isCompact.image (continuous_const.inner continuous_id)
      rcases eq_or_ne v 0 with hv0 | hv_ne
      · obtain ⟨x₀, hx₀⟩ := hK.nonempty
        rw [hv0]; simpa using (csInf_le himg_comp.bddBelow ⟨x₀, hx₀, rfl⟩).trans
          (le_csSup himg_comp.bddAbove ⟨x₀, hx₀, rfl⟩)
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne; let w : E := (‖v‖⁻¹) • v
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
        obtain ⟨x₁, hx₁, hx₁_eq⟩ := hq_sub (Set.mem_vadd_set.mpr
          ⟨w, by rw [Metric.mem_closedBall, dist_zero_right, hw_norm], vadd_eq_add q w⟩)
        obtain ⟨x₂, hx₂, hx₂_eq⟩ := hq_sub (Set.mem_vadd_set.mpr
          ⟨-w, by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hw_norm],
            by rw [vadd_eq_add, ← sub_eq_add_neg]⟩)
        have hu₁ : ⟪u, x₁⟫ = ⟪q, v⟫ + ‖v‖ := by
          rw [real_inner_comm, hinner x₁, hx₁_eq, inner_add_left, inner_smul_left,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hv_pos.ne', one_mul]
        have hu₂ : ⟪u, x₂⟫ = ⟪q, v⟫ - ‖v‖ := by
          rw [real_inner_comm, hinner x₂, hx₂_eq, inner_sub_left, inner_smul_left,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hv_pos.ne', one_mul]
        linarith [le_csSup himg_comp.bddAbove ⟨x₁, hx₁, rfl⟩,
          csInf_le himg_comp.bddBelow ⟨x₂, hx₂, rfl⟩]
    calc |⟪curvaturePath K s - curvaturePath K (r j), u⟫|
        = |⟪A (curvaturePath K s) - A (curvaturePath K (r j)), v⟫| := by rw [hinner, map_sub]
      _ ≤ ‖A (curvaturePath K s) - A (curvaturePath K (r j))‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ δ * (sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K)) :=
          mul_le_mul hj (by linarith [norm_nonneg v]) (norm_nonneg v) hδ_pos.le

/-- **Interior finite directional discretization of the curvature path**: for a convex body `K` in
John position and `1 ≤ k`, there exists `D : Finset E` with `D.card ≤ k + 1` and
`(D : Set E) ⊆ interior K` approximating every `curvaturePath K r` (`r ≥ 0`) within
`(4 * d ^ 3 / k)` times the directional width of `K` in every unit direction `u`. -/
theorem exists_curvaturePath_discretization_interior {K : Set E} (hK : IsConvexBody K)
    {q : E} {A : E ≃ₗ[ℝ] E} (hq_sub : q +ᵥ Metric.closedBall (0 : E) 1 ⊆ A '' K)
    (hK_sub : A '' K ⊆ q +ᵥ Metric.closedBall (0 : E) (Module.finrank ℝ E : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset E, D.card ≤ k + 1 ∧ (D : Set E) ⊆ interior K ∧
      ∀ r : ℝ, 0 ≤ r → ∃ p ∈ D, ∀ u : E, ‖u‖ = 1 →
        |⟪curvaturePath K r - p, u⟫| ≤ (4 * (Module.finrank ℝ E : ℝ) ^ 3 / (k : ℝ)) *
          (sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K)) := by
  classical
  obtain ⟨nodes, hcard, hnn, happrox⟩ :=
    exists_curvaturePath_discretization_nodes hK hq_sub hK_sub hk
  refine ⟨nodes.image (curvaturePath K), Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro p hp; simp only [Finset.coe_image, Set.mem_image] at hp
    obtain ⟨r₀, hr₀, rfl⟩ := hp; exact curvaturePath_mem_interior hK (hnn r₀ hr₀)
  · intro r hr; obtain ⟨r₀, hr₀, hle⟩ := happrox r hr
    exact ⟨curvaturePath K r₀, Finset.mem_image_of_mem _ hr₀, hle⟩

/-- **Finite directional discretization of the curvature path** (Schneider 2014, Section 5.4).
If `K` is a convex body in a nontrivial `d`-dimensional real inner product space `E` in John
position (`q +ᵥ Metric.closedBall 0 1 ⊆ A '' K ⊆ q +ᵥ Metric.closedBall 0 d`) and `1 ≤ k`, then
there exists a finite subset `D : Finset E` of cardinality at most `k + 1` contained in `K` such
that every point `curvaturePath K r` (`r ≥ 0`) is approximated within `(4 * d ^ 3 / k)` times the
directional width of `K` in every unit direction `u`. -/
theorem exists_curvaturePath_discretization {K : Set E} (hK : IsConvexBody K)
    {q : E} {A : E ≃ₗ[ℝ] E} (hq_sub : q +ᵥ Metric.closedBall (0 : E) 1 ⊆ A '' K)
    (hK_sub : A '' K ⊆ q +ᵥ Metric.closedBall (0 : E) (Module.finrank ℝ E : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset E, D.card ≤ k + 1 ∧ (D : Set E) ⊆ K ∧
      ∀ r : ℝ, 0 ≤ r → ∃ p ∈ D, ∀ u : E, ‖u‖ = 1 →
        |⟪curvaturePath K r - p, u⟫| ≤ (4 * (Module.finrank ℝ E : ℝ) ^ 3 / (k : ℝ)) *
          (sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K)) := by
  obtain ⟨D, hcard, hsub, happrox⟩ :=
    exists_curvaturePath_discretization_interior hK hq_sub hK_sub hk
  exact ⟨D, hcard, hsub.trans interior_subset, happrox⟩

end ConvexBodyDiscretization

section CompactConvexDiscretization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isConvexBody_affineSubspaceTranslate {K : Set E} (hKc : Convex ℝ K)
    (hKcp : IsCompact K) {x₀ : E} (hx₀ : x₀ ∈ K) :
    IsConvexBody {y : vectorSpan ℝ K | x₀ + (y : E) ∈ K} := by
  let W := vectorSpan ℝ K
  let K' : Set W := {y : W | x₀ + (y : E) ∈ K}
  have hconv : Convex ℝ K' := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change x₀ + (a • (y₁ : E) + b • (y₂ : E)) ∈ K
    have heq : x₀ + (a • (y₁ : E) + b • (y₂ : E)) =
        a • (x₀ + (y₁ : E)) + b • (x₀ + (y₂ : E)) := by
      calc x₀ + (a • (y₁ : E) + b • (y₂ : E))
          = (a + b) • x₀ + (a • (y₁ : E) + b • (y₂ : E)) := by rw [hab, one_smul]
        _ = a • (x₀ + (y₁ : E)) + b • (x₀ + (y₂ : E)) := by rw [add_smul, smul_add, smul_add]; abel
    rw [heq]; exact hKc hy₁ hy₂ ha hb hab
  have hclosed : IsClosed K' := hKcp.isClosed.preimage (continuous_const.add W.subtypeL.continuous)
  have hcomp : IsCompact K' := by
    obtain ⟨R, hR⟩ := hKcp.isBounded.subset_closedBall 0
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max R 0 + ‖x₀‖, fun y hy ↦ ?_⟩
    have hyR := hR hy; rw [Metric.mem_closedBall, dist_zero_right] at hyR
    have hx : ‖x₀ + (y : E)‖ ≤ max R 0 := hyR.trans (le_max_left R 0)
    calc ‖y‖ = ‖(x₀ + (y : E)) - x₀‖ := by simp
      _ ≤ ‖x₀ + (y : E)‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ max R 0 + ‖x₀‖ := add_le_add_left hx _
  have h0_mem : (0 : W) ∈ K' := by change x₀ + (0 : E) ∈ K; simpa using hx₀
  have hspan_top : affineSpan ℝ K' = ⊤ := by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ _ h0_mem⟩,
      direction_affineSpan]
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective W)
    have hvs : vectorSpan ℝ K' = Submodule.span ℝ (K' -ᵥ K') := rfl
    rw [hvs, Submodule.map_span]
    have hvsub : W.subtype '' (K' -ᵥ K') = K -ᵥ K := by
      ext z; simp only [mem_image, Set.mem_vsub, Submodule.coe_subtype]
      refine ⟨fun ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, hyeq⟩ ↦
          ⟨x₀ + (y₁ : E), hy₁, x₀ + (y₂ : E), hy₂,
            by rw [← hyeq]; simp only [vsub_eq_sub, Submodule.coe_sub]; abel⟩,
        fun ⟨a, ha, b, hb, habe⟩ ↦ ?_⟩
      let y₁ : W := ⟨a - x₀, vsub_mem_vectorSpan ℝ ha hx₀⟩
      let y₂ : W := ⟨b - x₀, vsub_mem_vectorSpan ℝ hb hx₀⟩
      refine ⟨y₁ -ᵥ y₂, ⟨y₁, by change x₀ + (a - x₀) ∈ K; simpa using ha,
        y₂, by change x₀ + (b - x₀) ∈ K; simpa using hb, rfl⟩, ?_⟩
      rw [← habe]; simp only [vsub_eq_sub, Submodule.coe_sub, y₁, y₂]; abel
    rw [hvsub, Submodule.map_top W.subtype]; exact (Submodule.range_subtype W).symm
  exact ⟨hconv, hcomp, (Convex.interior_nonempty_iff_affineSpan_eq_top hconv).mpr hspan_top⟩

private lemma affineEquiv_apply_eq_linear_sub {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : W ≃ᵃ[ℝ] W) (y : W) : e y = e.linear y + e 0 := by
  simpa [vadd_eq_add] using e.map_vadd (0 : W) y

/-- **General compact-convex finite discretization of the curvature path**: for any nonempty
compact convex set `K` in a finite-dimensional real inner product space `E` (possibly
lower-dimensional or a singleton) and any `1 ≤ k`, there exists `D : Finset E` with
`D.card ≤ k + 1` and `(D : Set E) ⊆ K` approximating every positive-radius point
`curvaturePath K r` (`r > 0`) within `(4 * d ^ 3 / k)` times the directional width of `K` in every
unit direction `u`. -/
theorem exists_curvaturePath_discretization_of_compact_convex
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {K : Set E} (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset E, D.card ≤ k + 1 ∧ (D : Set E) ⊆ K ∧
      ∀ r : ℝ, 0 < r → ∃ p ∈ D, ∀ u : E, ‖u‖ = 1 →
        |⟪curvaturePath K r - p, u⟫| ≤ (4 * (Module.finrank ℝ E : ℝ) ^ 3 / (k : ℝ)) *
          (sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hKne
  let d : ℕ := Module.finrank ℝ E
  let W : Submodule ℝ E := vectorSpan ℝ K
  by_cases hnt : Nontrivial W
  · have : Nontrivial W := hnt
    let m : ℕ := Module.finrank ℝ W
    have hm_pos : 0 < m := Module.finrank_pos
    have hm_le_d : m ≤ d := Submodule.finrank_le W
    have hd_pos : 0 < d := lt_of_lt_of_le hm_pos hm_le_d
    let K' : Set W := {y : W | x₀ + (y : E) ∈ K}
    have hK'_body : IsConvexBody K' := isConvexBody_affineSubspaceTranslate hKc hKcp hx₀
    obtain ⟨e, h_in, h_out, _⟩ :=
      Convex.exists_affineEquiv_john_ellipsoid hK'_body.convex hK'_body.isCompact
        hK'_body.nonempty_interior
    let A_W : W ≃ₗ[ℝ] W := e.linear
    let q_W : W := -e 0
    have hq_sub : q_W +ᵥ Metric.closedBall (0 : W) 1 ⊆ A_W '' K' := by
      rintro _ ⟨w, hw, rfl⟩; obtain ⟨y, hyK', hey⟩ := h_in hw
      refine ⟨y, hyK', ?_⟩
      change A_W y = q_W +ᵥ w
      calc A_W y = e y - e 0 := eq_sub_of_add_eq (affineEquiv_apply_eq_linear_sub e y).symm
        _ = -e 0 + w := by rw [hey]; abel
        _ = q_W +ᵥ w := rfl
    have hK'_sub : A_W '' K' ⊆ q_W +ᵥ Metric.closedBall (0 : W) (m : ℝ) := by
      rintro _ ⟨y, hyK', rfl⟩
      have hey := h_out ⟨y, hyK', rfl⟩
      refine ⟨e y, hey, ?_⟩
      change q_W +ᵥ e y = A_W y
      rw [vadd_eq_add, affineEquiv_apply_eq_linear_sub e y]
      dsimp only [q_W, A_W]; abel
    have hbound_W {y : W} (hy : y ∈ K') : ‖A_W y - q_W‖ ≤ (m : ℝ) := by
      obtain ⟨z, hz, hzq⟩ := Set.mem_vadd_set.mp (hK'_sub ⟨y, hy, rfl⟩)
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rwa [show A_W y - q_W = z by rw [← hzq, vadd_eq_add]; abel]
    obtain ⟨a, c, ha_nn, _, had_pos, hc_mem, _, hcurv⟩ :=
      exists_steiner_polynomial_and_curvature_centroids_of_pos hKc hKcp ⟨x₀, hx₀⟩
    let S_pos : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ 0 < a i)
    have hS_ne : S_pos.Nonempty :=
      ⟨⟨d, Nat.lt_succ_self d⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, had_pos⟩⟩
    let i₀ : Fin (d + 1) := S_pos.min' hS_ne
    have hi₀_pos : 0 < a i₀ := (Finset.mem_filter.mp (Finset.min'_mem S_pos hS_ne)).2
    have ha_lt_zero : ∀ i : Fin (d + 1), (i : ℕ) < (i₀ : ℕ) → a i = 0 := by
      intro i hi
      have hnot : i ∉ S_pos := fun hm ↦
        not_le.mpr hi (Fin.le_iff_val_le_val.mp (Finset.min'_le S_pos i hm))
      simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (ha_nn i)
    let I_shift : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ (i₀ : ℕ) ≤ (i : ℕ))
    have hi₀_mem : i₀ ∈ I_shift := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    let exp_s : Fin (d + 1) → ℕ := fun i ↦ (i : ℕ) - (i₀ : ℕ)
    let D_poly : Polynomial ℝ := ∑ i ∈ I_shift, Polynomial.monomial (exp_s i) (a i)
    have hD_deg : D_poly.natDegree ≤ d :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_monomial_le _).trans (by dsimp [exp_s]; omega)
    have hD_eval (s : ℝ) : D_poly.eval s = ∑ i ∈ I_shift, a i * s ^ (exp_s i) :=
      eval_sum_monomial_filter I_shift exp_s a s
    have hD_pos (s : ℝ) (hs : 0 ≤ s) : 0 < D_poly.eval s := by
      rw [hD_eval]
      refine lt_of_lt_of_le hi₀_pos ?_
      have h0 : a i₀ = a i₀ * s ^ (exp_s i₀) := by simp [exp_s]
      rw [h0]
      exact Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ a i * s ^ (exp_s i))
        (fun i _ ↦ mul_nonneg (ha_nn i) (pow_nonneg hs _)) hi₀_mem
    let c' : Fin (d + 1) → W := fun i ↦ ⟨c i - x₀, vsub_mem_vectorSpan ℝ (hc_mem i) hx₀⟩
    have hc'_mem (i : Fin (d + 1)) : c' i ∈ K' := by
      change x₀ + (c i - x₀) ∈ K; simpa using hc_mem i
    let g_W : ℝ → W := fun s ↦
      (D_poly.eval s)⁻¹ • ∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • c' i
    have hgW_mem (s : ℝ) (hs : 0 ≤ s) : g_W s ∈ K' := by
      dsimp only [g_W]; rw [Finset.smul_sum]; simp_rw [smul_smul]
      refine hK'_body.convex.sum_mem
        (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hD_pos s hs).le)
          (mul_nonneg (ha_nn i) (pow_nonneg hs _)))
        ?_ (fun i _ ↦ hc'_mem i)
      rw [← Finset.mul_sum, ← hD_eval]; exact inv_mul_cancel₀ (hD_pos s hs).ne'
    have hgW_curv (s : ℝ) (hs : 0 < s) : x₀ + ((g_W s : W) : E) = curvaturePath K s := by
      rw [hcurv s hs]
      let S_full : ℝ := ∑ i : Fin (d + 1), a i * s ^ (i : ℕ)
      have hS_split : S_full = s ^ (i₀ : ℕ) * D_poly.eval s := by
        dsimp only [S_full]; rw [hD_eval, Finset.mul_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (d + 1) ↦ (i₀ : ℕ) ≤ (i : ℕ))]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ ¬ (i₀ : ℕ) ≤ (i : ℕ)),
            a i * s ^ (i : ℕ) = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hlt := not_le.mp (Finset.mem_filter.mp hi).2
          rw [ha_lt_zero i hlt, zero_mul]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle := (Finset.mem_filter.mp hi).2
        calc a i * s ^ (i : ℕ)
            = a i * (s ^ (i₀ : ℕ) * s ^ (exp_s i)) := by
              rw [← pow_add, show (i₀ : ℕ) + exp_s i = (i : ℕ) by dsimp [exp_s]; omega]
          _ = s ^ (i₀ : ℕ) * (a i * s ^ (exp_s i)) := by ring
      have hS_pos : 0 < S_full := by rw [hS_split]; exact mul_pos (pow_pos hs _) (hD_pos s hs.le)
      have hnum_eq : ∑ i ∈ I_shift, (a i * s ^ (i : ℕ)) • (c i - x₀) =
          s ^ (i₀ : ℕ) • ∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • (c i - x₀) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle := (Finset.mem_filter.mp hi).2
        rw [smul_smul]; congr 1
        calc a i * s ^ (i : ℕ)
            = a i * (s ^ (i₀ : ℕ) * s ^ (exp_s i)) := by
              rw [← pow_add, show (i₀ : ℕ) + exp_s i = (i : ℕ) by dsimp [exp_s]; omega]
          _ = s ^ (i₀ : ℕ) * (a i * s ^ (exp_s i)) := by ring
      have hfull_num : ∑ i : Fin (d + 1), (a i * s ^ (i : ℕ)) • c i =
          ∑ i ∈ I_shift, (a i * s ^ (i : ℕ)) • c i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (d + 1) ↦ (i₀ : ℕ) ≤ (i : ℕ))]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ ¬ (i₀ : ℕ) ≤ (i : ℕ)),
            (a i * s ^ (i : ℕ)) • c i = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hlt := not_le.mp (Finset.mem_filter.mp hi).2
          rw [ha_lt_zero i hlt, zero_mul, zero_smul]
        rw [hzero, add_zero]
      have hsum_I : ∑ i ∈ I_shift, a i * s ^ (i : ℕ) = S_full := by
        rw [hS_split, hD_eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle := (Finset.mem_filter.mp hi).2
        calc a i * s ^ (i : ℕ)
            = a i * (s ^ (i₀ : ℕ) * s ^ (exp_s i)) := by
              rw [← pow_add, show (i₀ : ℕ) + exp_s i = (i : ℕ) by dsimp [exp_s]; omega]
          _ = s ^ (i₀ : ℕ) * (a i * s ^ (exp_s i)) := by ring
      have hcoe : ((g_W s : W) : E) =
          S_full⁻¹ • ∑ i ∈ I_shift, (a i * s ^ (i : ℕ)) • (c i - x₀) := by
        dsimp only [g_W]
        simp only [SetLike.val_smul, Submodule.coe_sum]
        rw [hnum_eq, smul_smul]
        have hs0 : s ^ (i₀ : ℕ) ≠ 0 := (pow_pos hs _).ne'
        have hDs_pos : D_poly.eval s ≠ 0 := (hD_pos s hs.le).ne'
        rw [show S_full⁻¹ * s ^ (i₀ : ℕ) = (D_poly.eval s)⁻¹ by
          rw [hS_split]; field_simp [hs0, hDs_pos]]
      rw [hcoe]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_I, smul_sub, smul_smul,
        inv_mul_cancel₀ hS_pos.ne', one_smul]
      rw [hfull_num]; change x₀ + (S_full⁻¹ • ∑ i ∈ I_shift, (a i * s ^ (i : ℕ)) • c i - x₀) = _
      abel
    have hcont : ContinuousOn (fun s : ℝ ↦ A_W (g_W s)) (Set.Ici 0) :=
      (continuousOn_rat_finset I_shift exp_s D_poly hD_pos a fun i ↦ A_W (c' i)).congr
        fun s _ ↦ by dsimp only [g_W]; rw [map_smul, map_sum]; simp_rw [map_smul]
    let b_W := stdOrthonormalBasis ℝ W
    have hvar : ∀ {n : ℕ} {r' : Fin (n + 1) → ℝ}, 0 ≤ r' 0 → Monotone r' →
        ∑ j : Fin n, ‖A_W (g_W (r' j.succ)) - A_W (g_W (r' j.castSucc))‖ ≤ 4 * (d : ℝ) ^ 3 := by
      intro n r' hr'0 hr'_mono
      have hcoord (l : Fin m) :
          ∑ j : Fin n, |⟪A_W (g_W (r' j.succ)) - A_W (g_W (r' j.castSucc)), b_W l⟫| ≤
            4 * (d : ℝ) * (m : ℝ) := by
        let N : Polynomial ℝ :=
          ∑ i ∈ I_shift, Polynomial.monomial (exp_s i) (a i * ⟪A_W (c' i) - q_W, b_W l⟫)
        have hN_deg : N.natDegree ≤ d :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
            (Polynomial.natDegree_monomial_le _).trans (by dsimp [exp_s]; omega)
        have hrat (s : ℝ) (hs : 0 ≤ s) : N.eval s / D_poly.eval s = ⟪A_W (g_W s) - q_W, b_W l⟫ := by
          have hDs : D_poly.eval s ≠ 0 := (hD_pos s hs).ne'
          rw [div_eq_iff hDs]
          dsimp only [g_W]
          rw [map_smul, map_sum]; simp_rw [map_smul]
          have hsub_q : (D_poly.eval s)⁻¹ •
              (∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • A_W (c' i)) - q_W =
              (D_poly.eval s)⁻¹ •
                ∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • (A_W (c' i) - q_W) := by
            calc (D_poly.eval s)⁻¹ • (∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • A_W (c' i)) - q_W
                = (D_poly.eval s)⁻¹ • (∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • A_W (c' i)) -
                    (D_poly.eval s)⁻¹ • (D_poly.eval s • q_W) := by
                  rw [smul_smul, inv_mul_cancel₀ hDs, one_smul]
              _ = (D_poly.eval s)⁻¹ •
                    ((∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • A_W (c' i)) -
                      (∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • q_W)) := by
                  rw [← smul_sub, ← Finset.sum_smul, ← hD_eval]
              _ = (D_poly.eval s)⁻¹ •
                    ∑ i ∈ I_shift, (a i * s ^ (exp_s i)) • (A_W (c' i) - q_W) := by
                  rw [← Finset.sum_sub_distrib]; simp_rw [smul_sub]
          rw [hsub_q, real_inner_smul_left, sum_inner]
          simp_rw [real_inner_smul_left]
          rw [mul_comm _ (D_poly.eval s), ← mul_assoc, mul_inv_cancel₀ hDs, one_mul,
            eval_sum_monomial_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hrat_bound (s : ℝ) (hs : 0 ≤ s) : |N.eval s / D_poly.eval s| ≤ (m : ℝ) := by
          rw [hrat s hs]
          exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hbound_W (hgW_mem s hs))
            (by rw [b_W.orthonormal.1 l]) (norm_nonneg _) (Nat.cast_nonneg m)).trans_eq (mul_one _))
        have hdiff (j : Fin n) :
            |⟪A_W (g_W (r' j.succ)) - A_W (g_W (r' j.castSucc)), b_W l⟫| =
              |N.eval (r' j.succ) / D_poly.eval (r' j.succ) -
                N.eval (r' j.castSucc) / D_poly.eval (r' j.castSucc)| := by
          rw [hrat _ (hr'0.trans (hr'_mono (Fin.zero_le _))),
            hrat _ (hr'0.trans (hr'_mono (Fin.zero_le _))), ← inner_sub_left]; congr 2; abel
        simp_rw [hdiff]
        exact ratFun_variation_le hD_deg hN_deg hD_pos (Nat.cast_nonneg m) hrat_bound hr'0 hr'_mono
      calc ∑ j : Fin n, ‖A_W (g_W (r' j.succ)) - A_W (g_W (r' j.castSucc))‖
          ≤ ∑ j : Fin n, ∑ l : Fin m,
              |⟪A_W (g_W (r' j.succ)) - A_W (g_W (r' j.castSucc)), b_W l⟫| :=
            Finset.sum_le_sum fun j _ ↦ by
              conv_lhs =>
                rw [← b_W.sum_repr (A_W (g_W (r' j.succ)) - A_W (g_W (r' j.castSucc)))]
              exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
                rw [norm_smul, Real.norm_eq_abs, b_W.orthonormal.1 l, mul_one,
                  OrthonormalBasis.repr_apply_apply, real_inner_comm])
        _ = ∑ l : Fin m, ∑ j : Fin n,
              |⟪A_W (g_W (r' j.succ)) - A_W (g_W (r' j.castSucc)), b_W l⟫| :=
            Finset.sum_comm
        _ ≤ ∑ _l : Fin m, (4 * (d : ℝ) * (m : ℝ)) := Finset.sum_le_sum fun l _ ↦ hcoord l
        _ = 4 * (d : ℝ) * (m : ℝ) ^ 2 := by simp; ring
        _ ≤ 4 * (d : ℝ) ^ 3 := by
            have hm_leR : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm_le_d
            have hm_sq : (m : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg m) hm_leR 2
            calc 4 * (d : ℝ) * (m : ℝ) ^ 2 ≤ 4 * (d : ℝ) * (d : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hm_sq (by positivity)
              _ = 4 * (d : ℝ) ^ 3 := by ring
    have hk_cast_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let δ : ℝ := 4 * (d : ℝ) ^ 3 / (k : ℝ); have hδ_pos : 0 < δ := by positivity
    obtain ⟨r_seq, hr_nn, hcover⟩ := greedy_curve_partition (fun s ↦ A_W (g_W s)) hcont hδ_pos hk
      (fun {n} {r'} hr0 hr' ↦ (hvar hr0 hr').trans_eq (by
        have hk_ne : (k : ℝ) ≠ 0 := hk_cast_pos.ne'
        dsimp [δ]; field_simp [hk_ne]))
    let D : Finset E := (Finset.range (k + 1)).image fun j ↦ x₀ + ((g_W (r_seq j) : W) : E)
    refine ⟨D, Finset.card_image_le.trans_eq (Finset.card_range (k + 1)), ?_, ?_⟩
    · intro p hp; simp only [D, Finset.coe_image, Finset.coe_range, Set.mem_image] at hp
      obtain ⟨j, _, rfl⟩ := hp; exact hgW_mem (r_seq j) (hr_nn j)
    · intro s hs; obtain ⟨j, hj_mem, hj⟩ := hcover s hs.le
      let p : E := x₀ + ((g_W (r_seq j) : W) : E)
      refine ⟨p, Finset.mem_image_of_mem _ hj_mem, fun u _ ↦ ?_⟩
      let u_W : W := W.orthogonalProjectionOnto u
      let v_W : W := (ContinuousLinearMap.adjoint A_W.symm.toContinuousLinearMap) u_W
      have hproj_inner (z : W) : ⟪(z : E), u⟫ = ⟪z, u_W⟫ := by
        have hsub : ⟪u - (u_W : E), (z : E)⟫ = 0 := by
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
          exact W.starProjection_inner_eq_zero u (z : E) z.property
        have hEq : ⟪(z : E), u⟫ = ⟪(z : E), (u_W : E)⟫ := by
          rw [inner_sub_left] at hsub
          linarith [real_inner_comm u (z : E), real_inner_comm (u_W : E) (z : E)]
        exact hEq
      have hinner_W (z : W) : ⟪z, u_W⟫ = ⟪A_W z, v_W⟫ := by
        rw [ContinuousLinearMap.adjoint_inner_right A_W.symm.toContinuousLinearMap (A_W z) u_W]
        exact congrArg (inner ℝ · u_W) (A_W.symm_apply_apply z).symm
      have hwidth_ge :
          2 * ‖v_W‖ ≤ sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K) := by
        have himg_comp : IsCompact ((fun x ↦ ⟪u, x⟫) '' K) :=
          hKcp.image (continuous_const.inner continuous_id)
        rcases eq_or_ne v_W 0 with hv0 | hv_ne
        · rw [hv0]; simpa using (csInf_le himg_comp.bddBelow ⟨x₀, hx₀, rfl⟩).trans
            (le_csSup himg_comp.bddAbove ⟨x₀, hx₀, rfl⟩)
        · have hv_pos : 0 < ‖v_W‖ := norm_pos_iff.mpr hv_ne; let w : W := (‖v_W‖⁻¹) • v_W
          have hw_norm : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
              inv_mul_cancel₀ hv_pos.ne']
          obtain ⟨y₁, hy₁, hy₁_eq⟩ := hq_sub (Set.mem_vadd_set.mpr
            ⟨w, by rw [Metric.mem_closedBall, dist_zero_right, hw_norm], vadd_eq_add q_W w⟩)
          obtain ⟨y₂, hy₂, hy₂_eq⟩ := hq_sub (Set.mem_vadd_set.mpr
            ⟨-w, by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hw_norm],
              by rw [vadd_eq_add, ← sub_eq_add_neg]⟩)
          have hdiff_E : ⟪u, x₀ + (y₁ : E)⟫ - ⟪u, x₀ + (y₂ : E)⟫ = 2 * ‖v_W‖ := by
            have h1 : x₀ + (y₁ : E) - (x₀ + (y₂ : E)) = ((y₁ - y₂ : W) : E) := by
              simp only [Submodule.coe_sub]; abel
            calc ⟪u, x₀ + (y₁ : E)⟫ - ⟪u, x₀ + (y₂ : E)⟫
                = ⟪u, (x₀ + (y₁ : E)) - (x₀ + (y₂ : E))⟫ := by rw [← inner_sub_right]
              _ = ⟪(x₀ + (y₁ : E)) - (x₀ + (y₂ : E)), u⟫ := real_inner_comm _ _
              _ = ⟪((y₁ - y₂ : W) : E), u⟫ := by rw [h1]
              _ = ⟪A_W (y₁ - y₂), v_W⟫ := by rw [hproj_inner, hinner_W]
              _ = ⟪(q_W + w) - (q_W - w), v_W⟫ := by rw [map_sub, hy₁_eq, hy₂_eq]
              _ = ⟪(2 : ℝ) • w, v_W⟫ := by
                  rw [show (q_W + w) - (q_W - w) = (2 : ℝ) • w by rw [two_smul]; abel]
              _ = 2 * ‖v_W‖ := by
                  rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
                    ← mul_assoc ‖v_W‖⁻¹, inv_mul_cancel₀ hv_pos.ne', one_mul]
          linarith [le_csSup himg_comp.bddAbove ⟨x₀ + (y₁ : E), hy₁, rfl⟩,
            csInf_le himg_comp.bddBelow ⟨x₀ + (y₂ : E), hy₂, rfl⟩]
      have hdiff_curve : curvaturePath K s - p = ((g_W s - g_W (r_seq j) : W) : E) := by
        dsimp only [p]; rw [← hgW_curv s hs]; simp only [Submodule.coe_sub]; abel
      calc |⟪curvaturePath K s - p, u⟫|
          = |⟪A_W (g_W s) - A_W (g_W (r_seq j)), v_W⟫| := by
            rw [hdiff_curve, hproj_inner, hinner_W, map_sub]
        _ ≤ ‖A_W (g_W s) - A_W (g_W (r_seq j))‖ * ‖v_W‖ := abs_real_inner_le_norm _ _
        _ ≤ δ * (sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K)) :=
            mul_le_mul hj (by linarith [norm_nonneg v_W]) (norm_nonneg v_W) hδ_pos.le
  · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨{x₀}, by simp, by simpa using hx₀, fun r hr ↦ ⟨x₀, Finset.mem_singleton_self _, ?_⟩⟩
    intro u _
    have hcurv_mem : curvaturePath K r ∈ K := curvaturePath_mem_of_pos hKc hKcp ⟨x₀, hx₀⟩ hr
    let z : W := ⟨curvaturePath K r - x₀, vsub_mem_vectorSpan ℝ hcurv_mem hx₀⟩
    have hz0 : z = 0 := Subsingleton.elim z 0
    have hdiff0 : curvaturePath K r - x₀ = 0 := congrArg Subtype.val hz0
    rw [hdiff0, inner_zero_left, abs_zero]
    have himg_comp : IsCompact ((fun x ↦ ⟪u, x⟫) '' K) :=
      hKcp.image (continuous_const.inner continuous_id)
    have hwidth_nn : 0 ≤ sSup ((fun x ↦ ⟪u, x⟫) '' K) - sInf ((fun x ↦ ⟪u, x⟫) '' K) := by
      linarith [csInf_le himg_comp.bddBelow ⟨x₀, hx₀, rfl⟩,
        le_csSup himg_comp.bddAbove ⟨x₀, hx₀, rfl⟩]
    exact mul_nonneg (by positivity) hwidth_nn

end CompactConvexDiscretization

end Convex
