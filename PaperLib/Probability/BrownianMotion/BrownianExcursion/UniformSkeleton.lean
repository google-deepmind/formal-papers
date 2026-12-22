module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.BesselKernel
public import PaperLib.Probability.Combinatorics.Permuton.LawDeterminacy
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Probability.BrownianMotion.ExcursionPath
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform Catalan Skeleton Law of the Standard Brownian Excursion

This module proves that the Cartesian binary tree of the sorted uniform-time interval minima of
the standard unit-duration Brownian excursion (`stdBrownianExcursionMeasure`) is uniformly
distributed on binary trees of `k - 1` internal nodes, all under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Simplex Convolution of the Lévy First-Passage Density -/

private lemma lintegral_levyHitDensity_conv {z₁ z₂ t : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (ht : 0 < t) :
    ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (levyHitDensity z₁ s * levyHitDensity z₂ (t - s)) =
      ENNReal.ofReal (levyHitDensity (z₁ + z₂) t) := by
  have hint : IntegrableOn (fun s ↦ levyHitDensity z₁ s * levyHitDensity z₂ (t - s))
      (Set.Ioo 0 t) := by
    by_contra hnot; have h := integral_levyHitDensity_conv hz₁ hz₂ ht
    rw [MeasureTheory.integral_undef hnot] at h
    exact (levyHitDensity_pos (add_pos hz₁ hz₂) ht).ne h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s ↦
    mul_nonneg (levyHitDensity_nonneg hz₁.le s) (levyHitDensity_nonneg hz₂.le (t - s))),
    integral_levyHitDensity_conv hz₁ hz₂ ht]

private lemma measurable_levyHitDensity_uncurry :
    Measurable (fun p : ℝ × ℝ ↦ levyHitDensity p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ levyHitDensity p.1 p.2) = fun p ↦ if 0 < p.2 then
      (p.1 / Real.sqrt (2 * Real.pi * p.2 ^ 3)) * Real.exp (-p.1 ^ 2 / (2 * p.2)) else 0 from
    funext fun p ↦ levyHitDensity_def p.1 p.2]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const

private lemma measurable_levy_comp {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ levyHitDensity c (f x)) :=
  measurable_levyHitDensity_uncurry.comp (measurable_const.prodMk hf)

private def levySimplexProd (m : ℕ) (t : ℝ) (z : Fin (m + 2) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  levyHitDensity (z 0) (u 0) *
    (∏ j : Fin m, levyHitDensity (z j.succ.castSucc) (u j.succ - u j.castSucc)) *
    levyHitDensity (z (Fin.last (m + 1))) (t - u (Fin.last m))

private lemma measurable_levySimplexProd (m : ℕ) (z : Fin (m + 2) → ℝ) :
    Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ levySimplexProd m p.1 z p.2) :=
  ((measurable_levy_comp _ ((measurable_pi_apply 0).comp measurable_snd)).mul
    (Finset.measurable_prod Finset.univ fun j _ ↦ measurable_levy_comp _
      (((measurable_pi_apply j.succ).comp measurable_snd).sub
        ((measurable_pi_apply j.castSucc).comp measurable_snd)))).mul
    (measurable_levy_comp _ (measurable_fst.sub
      ((measurable_pi_apply (Fin.last m)).comp measurable_snd)))

private lemma measurableSet_openSimplex_uncurry (m : ℕ) :
    MeasurableSet {p : ℝ × (Fin (m + 1) → ℝ) |
      0 < p.2 0 ∧ StrictMono p.2 ∧ p.2 (Fin.last m) < p.1} := by
  rw [show {p : ℝ × (Fin (m + 1) → ℝ) | 0 < p.2 0 ∧ StrictMono p.2 ∧ p.2 (Fin.last m) < p.1} =
      {p | 0 < p.2 0} ∩ (⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1),
        if i < j then {p : ℝ × (Fin (m + 1) → ℝ) | p.2 i < p.2 j} else Set.univ) ∩
      {p | p.2 (Fin.last m) < p.1} from by
    ext ⟨s, u⟩; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨h0, hsm, ht⟩ ↦ ⟨⟨h0, fun i j ↦ by split_ifs with h; exacts [hsm h, trivial]⟩, ht⟩,
      fun ⟨⟨h0, hsm⟩, ht⟩ ↦ ⟨h0, fun i j h ↦ by simpa [h] using hsm i j, ht⟩⟩]
  exact ((measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
      split_ifs; exacts [measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd), MeasurableSet.univ])).inter
    (measurableSet_lt ((measurable_pi_apply (Fin.last m)).comp measurable_snd) measurable_fst)

private lemma measurableSet_openSimplex (m : ℕ) (t : ℝ) :
    MeasurableSet {u : Fin (m + 1) → ℝ | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last m) < t} :=
  (measurableSet_openSimplex_uncurry m).preimage (measurable_const.prodMk measurable_id)

/-- **Multi-dimensional simplex convolution of the Lévy first-passage density**:
integrating the product of `m + 2` Lévy first-passage densities over the open `(m + 1)`-simplex
`0 < u 0 < u 1 < ... < u m < t` collapses to `levyHitDensity (∑ i, z i) t`. -/
theorem lintegral_levyHitDensity_simplex :
    ∀ (m : ℕ) {t : ℝ} (_ht : 0 < t) (z : Fin (m + 2) → ℝ) (_hz : ∀ i, 0 < z i),
      ∫⁻ u in {u : Fin (m + 1) → ℝ | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last m) < t},
        ENNReal.ofReal (levyHitDensity (z 0) (u 0) *
          (∏ j : Fin m, levyHitDensity (z j.succ.castSucc) (u j.succ - u j.castSucc)) *
          levyHitDensity (z (Fin.last (m + 1))) (t - u (Fin.last m))) =
        ENNReal.ofReal (levyHitDensity (∑ i, z i) t)
  | 0, t, ht, z, hz => by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hS : {u : Fin 1 → ℝ | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last 0) < t} =
        e ⁻¹' Set.Ioo 0 t := by
      ext u; simp only [e, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.funUnique_apply,
        Set.mem_Ioo, Fin.last_zero]
      exact ⟨fun ⟨h0, _, ht'⟩ ↦ ⟨h0, ht'⟩, fun ⟨h0, ht'⟩ ↦ ⟨h0, fun i j h ↦ by omega, ht'⟩⟩
    have hcomp := (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb e.measurableEmbedding
      ((Set.Ioo 0 t).indicator fun s ↦
        ENNReal.ofReal (levyHitDensity (z 0) s * levyHitDensity (z 1) (t - s)))
    rw [lintegral_indicator measurableSet_Ioo] at hcomp
    change ∫⁻ u in {u : Fin 1 → ℝ | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last 0) < t},
        ENNReal.ofReal (levySimplexProd 0 t z u) = _
    rw [hS, ← lintegral_indicator (measurableSet_Ioo.preimage e.measurable),
      show (e ⁻¹' Set.Ioo 0 t).indicator (fun u ↦ ENNReal.ofReal (levySimplexProd 0 t z u)) =
        fun u ↦ (Set.Ioo 0 t).indicator (fun s ↦
          ENNReal.ofReal (levyHitDensity (z 0) s * levyHitDensity (z 1) (t - s))) (e u) from
        funext fun u ↦ by
          simp only [e, levySimplexProd, Fin.prod_univ_zero, mul_one, Fin.last_zero,
            MeasurableEquiv.funUnique_apply]; rfl]
    exact hcomp.trans (by rw [lintegral_levyHitDensity_conv (hz 0) (hz 1) ht, Fin.sum_univ_two])
  | m + 1, t, ht, z, hz => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
    have he_snd : ∀ (u : Fin (m + 2) → ℝ) (i : Fin (m + 1)), (e u).2 i = u i.castSucc :=
      fun _ _ ↦ by simp [e, Fin.init]
    let S : Set (Fin (m + 2) → ℝ) := {u | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last (m + 1)) < t}
    let T : Set (ℝ × (Fin (m + 1) → ℝ)) :=
      {p | p.1 ∈ Set.Ioo 0 t ∧ 0 < p.2 0 ∧ StrictMono p.2 ∧ p.2 (Fin.last m) < p.1}
    have hT_m : MeasurableSet T :=
      (measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_openSimplex_uncurry m)
    have hS_pre : S = e ⁻¹' T := by
      ext u; simp only [S, T, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, he_snd,
        Fin.castSucc_zero]; change _ ↔ (0 < u (Fin.last (m + 1)) ∧ u (Fin.last (m + 1)) < t) ∧ _
      refine ⟨fun ⟨h0, hsm, hlt⟩ ↦ ⟨⟨h0.trans (hsm (Fin.pos_iff_ne_zero.mpr Fin.last_pos.ne')),
          hlt⟩, h0, fun i j h ↦ by simpa [he_snd] using hsm (Fin.castSucc_lt_castSucc_iff.mpr h),
          hsm (Fin.castSucc_lt_last _)⟩,
        fun ⟨⟨_, hlt⟩, h0, hsm, hlast⟩ ↦ ⟨h0, fun i j hij ↦ ?_, hlt⟩⟩
      refine Fin.lastCases (fun hi ↦ Fin.lastCases (fun h ↦ absurd h (lt_irrefl _))
        (fun i' _ ↦ (show u i'.castSucc ≤ u (Fin.last m).castSucc by
          simpa [he_snd] using hsm.monotone (Fin.le_last i')).trans_lt hlast) i hi)
        (fun j' hi ↦ ?_) j hij
      have hi' : i.val < m + 1 := (Fin.lt_def.mp hi).trans j'.isLt
      rw [show i = Fin.castSucc ⟨i.val, hi'⟩ from Fin.ext rfl]
      simpa [he_snd] using hsm (show (⟨i.val, hi'⟩ : Fin (m + 1)) < j' from hi)
    let z' : Fin (m + 2) → ℝ := fun i ↦ z i.castSucc
    have hz' : ∀ i, 0 < z' i := fun i ↦ hz i.castSucc
    let g : ℝ × (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (levySimplexProd m p.1 z' p.2) *
        ENNReal.ofReal (levyHitDensity (z (Fin.last (m + 2))) (t - p.1))
    have hg_m : Measurable g :=
      (ENNReal.measurable_ofReal.comp (measurable_levySimplexProd m z')).mul
        (ENNReal.measurable_ofReal.comp
          (measurable_levy_comp _ (measurable_const.sub measurable_fst)))
    have hcomp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ)
      (Fin.last (m + 1))).lintegral_comp_emb e.measurableEmbedding (T.indicator g)
    change ∫⁻ u in S, ENNReal.ofReal (levySimplexProd (m + 1) t z u) = _
    rw [← lintegral_indicator (measurableSet_openSimplex (m + 1) t),
      show S.indicator (fun u ↦ ENNReal.ofReal (levySimplexProd (m + 1) t z u)) =
        fun u ↦ T.indicator g (e u) from funext fun u ↦ by
        by_cases hu : u ∈ S
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (Set.mem_preimage.mp (hS_pre ▸ hu))]
          dsimp only [g, z', levySimplexProd]; simp only [he_snd, Fin.castSucc_zero]
          change _ = ENNReal.ofReal (_ * _ * levyHitDensity _ (u (Fin.last (m + 1)) - _)) *
            ENNReal.ofReal (levyHitDensity _ (t - u (Fin.last (m + 1))))
          rw [Fin.prod_univ_castSucc, show (∏ j : Fin m, levyHitDensity (z j.succ.castSucc.castSucc)
              (u j.succ.castSucc - u j.castSucc.castSucc)) = ∏ j : Fin m, levyHitDensity
                (z j.castSucc.succ.castSucc) (u j.castSucc.succ - u j.castSucc.castSucc) from
              Finset.prod_congr rfl fun j _ ↦ by simp [Fin.castSucc_succ],
            show (Fin.last (m + 1)).castSucc = (Fin.last m).succ.castSucc by simp [Fin.succ_last],
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (levyHitDensity_nonneg (hz _).le _)
              (Finset.prod_nonneg fun _ _ ↦ levyHitDensity_nonneg (hz _).le _))
              (levyHitDensity_nonneg (hz _).le _))]
          congr 1; simp only [Fin.succ_last]; ring
        · rw [Set.indicator_of_notMem hu,
            Set.indicator_of_notMem fun h ↦ hu (hS_pre.symm ▸ Set.mem_preimage.mpr h)],
      hcomp, Measure.volume_eq_prod, lintegral_prod _ (hg_m.indicator hT_m).aemeasurable]
    simp_rw [show ∀ s : ℝ, (∫⁻ v : Fin (m + 1) → ℝ, T.indicator g (s, v)) =
        (Set.Ioo 0 t).indicator (fun s ↦ ENNReal.ofReal (levyHitDensity (∑ i, z' i) s *
          levyHitDensity (z (Fin.last (m + 2))) (t - s))) s from fun s ↦ by
      by_cases hs : s ∈ Set.Ioo 0 t
      · rw [Set.indicator_of_mem hs]
        let U : Set (Fin (m + 1) → ℝ) := {v | 0 < v 0 ∧ StrictMono v ∧ v (Fin.last m) < s}
        have hUm : MeasurableSet U := measurableSet_openSimplex m s
        have hUm_f : Measurable (U.indicator fun v : Fin (m + 1) → ℝ ↦
            ENNReal.ofReal (levySimplexProd m s z' v)) :=
          (ENNReal.measurable_ofReal.comp
            ((measurable_levySimplexProd m z').comp
              (measurable_const.prodMk measurable_id))).indicator hUm
        rw [show (fun v : Fin (m + 1) → ℝ ↦ T.indicator g (s, v)) = fun v ↦
            U.indicator (fun v ↦ ENNReal.ofReal (levySimplexProd m s z' v)) v *
              ENNReal.ofReal (levyHitDensity (z (Fin.last (m + 2))) (t - s)) from funext fun v ↦ by
            by_cases hv : v ∈ U
            · rw [Set.indicator_of_mem (show (s, v) ∈ T from ⟨hs, hv⟩), Set.indicator_of_mem hv]
            · rw [Set.indicator_of_notMem (show (s, v) ∉ T from fun h ↦ hv h.2),
                Set.indicator_of_notMem hv, zero_mul],
          lintegral_mul_const _ hUm_f, lintegral_indicator hUm]
        dsimp only [U, levySimplexProd]
        rw [lintegral_levyHitDensity_simplex m hs.1 z' hz',
          ← ENNReal.ofReal_mul (levyHitDensity_nonneg (Finset.sum_nonneg fun i _ ↦ (hz' i).le) s)]
      · rw [Set.indicator_of_notMem hs]
        exact (lintegral_congr fun v ↦
          Set.indicator_of_notMem (show (s, v) ∉ T from fun h ↦ hs h.1) _).trans lintegral_zero]
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_levyHitDensity_conv (Finset.sum_pos (fun i _ ↦ hz' i) Finset.univ_nonempty)
        (hz (Fin.last (m + 2))) ht, ← Fin.sum_univ_castSucc (f := z)]

/-! ### 2. Cartesian Binary Tree and Volume-Preserving Edge-Length Bijection -/

/-- Leftmost index attaining the minimum of a nonempty real tuple `r : Fin (m + 1) → ℝ`. -/
def leftArgminFin {m : ℕ} (r : Fin (m + 1) → ℝ) : Fin (m + 1) :=
  (Finset.univ.filter fun i : Fin (m + 1) ↦ ∀ j, r i ≤ r j).min'
    (let ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
     ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩)

/-- `leftArgminFin r` attains the global minimum of `r`. -/
theorem leftArgminFin_le {m : ℕ} (r : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    r (leftArgminFin r) ≤ r j :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun i : Fin (m + 1) ↦ ∀ l, r i ≤ r l) _)).2 j

private lemma leftArgminFin_le_of_isMin {m : ℕ} (r : Fin (m + 1) → ℝ) {i : Fin (m + 1)}
    (hi : ∀ j, r i ≤ r j) : leftArgminFin r ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma leftArgminFin_eq_iff {m : ℕ} (r : Fin (m + 1) → ℝ) (i₀ : Fin (m + 1)) :
    leftArgminFin r = i₀ ↔ (∀ j, r i₀ ≤ r j) ∧ (∀ j, j < i₀ → r i₀ < r j) :=
  ⟨fun h ↦ h ▸ ⟨leftArgminFin_le r, fun j hj ↦ lt_of_le_of_ne (leftArgminFin_le r j) fun heq ↦
      (leftArgminFin_le_of_isMin r fun l ↦ heq.symm.trans_le (leftArgminFin_le r l)).not_gt hj⟩,
   fun ⟨hmin, hlt⟩ ↦ le_antisymm (leftArgminFin_le_of_isMin r hmin)
    (by by_contra h; push Not at h; exact (hlt _ h).not_ge (leftArgminFin_le r i₀))⟩

private lemma leftArgminFin_eq_of_strictMin {m : ℕ} (r : Fin (m + 1) → ℝ) {i₀ : Fin (m + 1)}
    (h : ∀ j, j ≠ i₀ → r i₀ < r j) : leftArgminFin r = i₀ :=
  (leftArgminFin_eq_iff r i₀).mpr
    ⟨fun j ↦ if hij : j = i₀ then hij ▸ le_rfl else (h j hij).le, fun j hj ↦ h j hj.ne⟩

private lemma leftArgminFin_add_const {m : ℕ} (c : ℝ) (r : Fin (m + 1) → ℝ) :
    leftArgminFin (fun j ↦ c + r j) = leftArgminFin r := by
  have h := (leftArgminFin_eq_iff r (leftArgminFin r)).mp rfl
  exact (leftArgminFin_eq_iff _ _).mpr
    ⟨fun j ↦ add_le_add_right (h.1 j) c, fun j hj ↦ add_lt_add_right (h.2 j hj) c⟩

/-- The **Cartesian binary tree** `cartesianTree r : BinaryTree Unit` of a real tuple
`r : Fin m → ℝ`: empty tuples yield `.nil`, and nonempty tuples split at their leftmost minimum
`i₀ = leftArgminFin r` into left and right subtrees. -/
def cartesianTree : {m : ℕ} → (Fin m → ℝ) → BinaryTree Unit
  | 0, _ => .nil
  | m + 1, r =>
    let i₀ := leftArgminFin r
    .node () (cartesianTree (fun j : Fin i₀.val ↦ r ⟨j.val, by omega⟩))
      (cartesianTree (fun j : Fin (m - i₀.val) ↦ r ⟨i₀.val + 1 + j.val, by omega⟩))
termination_by m _ => m
decreasing_by all_goals omega

/-- Base case: `cartesianTree` of an empty tuple is `.nil`. -/
@[simp, grind =] theorem cartesianTree_zero (r : Fin 0 → ℝ) : cartesianTree r = .nil := by
  simp [cartesianTree]

/-- Recursive unfolding of `cartesianTree` on a nonempty tuple `r : Fin (m + 1) → ℝ`. -/
theorem cartesianTree_succ {m : ℕ} (r : Fin (m + 1) → ℝ) :
    cartesianTree r = let i₀ := leftArgminFin r
      .node () (cartesianTree (fun j : Fin i₀.val ↦ r ⟨j.val, by omega⟩))
        (cartesianTree (fun j : Fin (m - i₀.val) ↦ r ⟨i₀.val + 1 + j.val, by omega⟩)) := by
  conv_lhs => unfold cartesianTree

private lemma cartesianTree_eq_node_of_leftArgminFin {m : ℕ} (r : Fin (m + 1) → ℝ)
    {i₀ : Fin (m + 1)} (hi : leftArgminFin r = i₀) :
    cartesianTree r = .node () (cartesianTree (fun j : Fin i₀.val ↦ r ⟨j.val, by omega⟩))
      (cartesianTree (fun j : Fin (m - i₀.val) ↦ r ⟨i₀.val + 1 + j.val, by omega⟩)) := by
  subst hi; exact cartesianTree_succ r

/-- The Cartesian binary tree of `r : Fin m → ℝ` has exactly `m` internal nodes. -/
@[simp, grind =] theorem cartesianTree_numNodes {m : ℕ} (r : Fin m → ℝ) :
    (cartesianTree r).numNodes = m := by
  induction m using Nat.strongRecOn with
  | ind n ih => cases n with
    | zero => simp [BinaryTree.numNodes]
    | succ m =>
      rw [cartesianTree_succ]; simp only [BinaryTree.numNodes]
      have hi := (leftArgminFin r).isLt; rw [ih _ hi, ih _ (by omega)]; omega

/-- `cartesianTree` is invariant under adding a constant to every coordinate. -/
theorem cartesianTree_add_const {m : ℕ} (c : ℝ) (r : Fin m → ℝ) :
    cartesianTree (fun j ↦ c + r j) = cartesianTree r := by
  induction m using Nat.strongRecOn with
  | ind n ih => cases n with
    | zero => simp
    | succ m =>
      rw [cartesianTree_eq_node_of_leftArgminFin _ (leftArgminFin_add_const c r),
        cartesianTree_succ]
      have hi := (leftArgminFin r).isLt; congr 1; exacts [ih _ hi _, ih _ (by omega) _]

private lemma measurableSet_leftArgminFin_eq {m : ℕ} (i₀ : Fin (m + 1)) :
    MeasurableSet {r : Fin (m + 1) → ℝ | leftArgminFin r = i₀} := by
  rw [show {r : Fin (m + 1) → ℝ | leftArgminFin r = i₀} = (⋂ j : Fin (m + 1), {r | r i₀ ≤ r j}) ∩
      (⋂ j : Fin (m + 1), if j < i₀ then {r | r i₀ < r j} else Set.univ) from by
    ext r; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, leftArgminFin_eq_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ by split_ifs with hj; exacts [h2 j hj, trivial]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ by simpa [hj] using h2 j⟩⟩]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_pi_apply i₀) (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun j ↦ by
      split_ifs
      exacts [measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply j),
        MeasurableSet.univ])

/-- Every fiber `{r : Fin m → ℝ | cartesianTree r = t}` is Borel measurable. -/
theorem measurableSet_cartesianTree_eq {m : ℕ} (t : BinaryTree Unit) :
    MeasurableSet {r : Fin m → ℝ | cartesianTree r = t} := by
  induction m using Nat.strongRecOn generalizing t with
  | ind n ih => cases n with
    | zero =>
      by_cases ht : t = .nil; · subst ht; simp
      · rw [show {r : Fin 0 → ℝ | cartesianTree r = t} = ∅ from
          Set.eq_empty_of_forall_notMem fun r hr ↦ ht (by simpa using hr.symm)]
        exact MeasurableSet.empty
    | succ m => cases t with
      | nil =>
        rw [show {r : Fin (m + 1) → ℝ | cartesianTree r = .nil} = ∅ from
          Set.eq_empty_of_forall_notMem fun r (hr : cartesianTree r = .nil) ↦ by
            rw [cartesianTree_succ] at hr; cases hr]
        exact MeasurableSet.empty
      | node u l rSub =>
        cases u; by_cases hsz : l.numNodes < m + 1 ∧ m - l.numNodes = rSub.numNodes
        · let i₀ : Fin (m + 1) := ⟨l.numNodes, hsz.1⟩
          rw [show {r : Fin (m + 1) → ℝ | cartesianTree r = .node () l rSub} =
              {r | leftArgminFin r = i₀} ∩
              ((fun (r : Fin (m + 1) → ℝ) (j : Fin l.numNodes) ↦ r ⟨j.val, by omega⟩) ⁻¹'
                {rL | cartesianTree rL = l}) ∩
              ((fun (r : Fin (m + 1) → ℝ) (j : Fin (m - l.numNodes)) ↦
                r ⟨l.numNodes + 1 + j.val, by omega⟩) ⁻¹' {rR | cartesianTree rR = rSub}) from by
            ext r; simp only [Set.mem_ofPred_eq, mem_inter_iff, Set.mem_preimage]
            refine ⟨fun h ↦ ?_, fun ⟨⟨hi, hL⟩, hR⟩ ↦ by
              rw [cartesianTree_eq_node_of_leftArgminFin r hi]; dsimp only [i₀]; rw [hL, hR]⟩
            have hi : leftArgminFin r = i₀ := by
              have h1 := h; rw [cartesianTree_succ] at h1
              exact Fin.ext ((cartesianTree_numNodes _).symm.trans
                (congrArg BinaryTree.numNodes (BinaryTree.node.inj h1).2.1))
            rw [cartesianTree_eq_node_of_leftArgminFin r hi] at h
            exact ⟨⟨hi, (BinaryTree.node.inj h).2.1⟩, (BinaryTree.node.inj h).2.2⟩]
          exact ((measurableSet_leftArgminFin_eq i₀).inter ((ih l.numNodes hsz.1 l).preimage
            (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))).inter
            ((ih (m - l.numNodes) (by omega) rSub).preimage
              (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
        · rw [show {r : Fin (m + 1) → ℝ | cartesianTree r = .node () l rSub} = ∅ from
            Set.eq_empty_of_forall_notMem fun r (hr : cartesianTree r = .node () l rSub) ↦
              hsz <| by have h1 := congrArg BinaryTree.numNodes hr
                        simp only [cartesianTree_numNodes, BinaryTree.numNodes] at h1; omega]
          exact MeasurableSet.empty

private def finSplitEquiv (α : Type*) [MeasurableSpace α] (a b : ℕ) :
    (Fin (a + b) → α) ≃ᵐ (Fin a → α) × (Fin b → α) where
  toFun f := (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
  invFun p k := if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
  left_inv f := funext fun k ↦ by
    dsimp only; split_ifs with h; · rfl
    · exact congrArg f (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext
    (funext fun i ↦ by dsimp only; rw [dite_eq_left (by simp [i.isLt])]; rfl)
    (funext fun j ↦ by
      dsimp only; rw [dite_eq_right (by simp)]; exact congrArg p.2 (Fin.ext (by simp)))
  measurable_toFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun p : (Fin a → α) × (Fin b → α) ↦
      if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
    split_ifs
    exacts [(measurable_pi_apply _).comp measurable_fst,
      (measurable_pi_apply _).comp measurable_snd]

private lemma measurePreserving_finSplitEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (a b : ℕ) :
    MeasurePreserving (finSplitEquiv α a b) (Measure.pi fun _ : Fin (a + b) ↦ μ)
      ((Measure.pi fun _ : Fin a ↦ μ).prod (Measure.pi fun _ : Fin b ↦ μ)) := by
  refine (show MeasurePreserving (finSplitEquiv α a b).symm
      ((Measure.pi fun _ : Fin a ↦ μ).prod (Measure.pi fun _ : Fin b ↦ μ))
      (Measure.pi fun _ : Fin (a + b) ↦ μ) from
    ⟨(finSplitEquiv α a b).symm.measurable, ?_⟩).symm
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (finSplitEquiv α a b).symm.measurable (MeasurableSet.univ_pi hs),
    show (finSplitEquiv α a b).symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin a ↦ s (Fin.castAdd b i)) ×ˢ
      (Set.univ.pi fun j : Fin b ↦ s (Fin.natAdd a j)) from by
    ext ⟨f, g⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, finSplitEquiv,
      MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
    refine ⟨fun h ↦ ⟨fun i ↦ by
          have hi := h (Fin.castAdd b i); rwa [dite_eq_left (by simp [i.isLt])] at hi,
        fun j ↦ by
          have hj := h (Fin.natAdd a j); rw [dite_eq_right (by simp)] at hj
          convert hj using 2; ext; simp⟩,
      fun ⟨hf, hg⟩ k ↦ by
        split_ifs with hk; · exact hf ⟨k.val, hk⟩
        · convert hg ⟨k.val - a, by omega⟩ using 2; ext; dsimp; omega⟩,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private def finSplitMidEquiv (α : Type*) [MeasurableSpace α] (a b : ℕ) :
    (Fin (a + 1 + b) → α) ≃ᵐ α × ((Fin a → α) × (Fin b → α)) :=
  ((finSplitEquiv α (a + 1) b).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (a + 1) ↦ α) (Fin.last a)).prodCongr
      (MeasurableEquiv.refl (Fin b → α)))).trans MeasurableEquiv.prodAssoc

private lemma finSplitMidEquiv_apply {α : Type*} [MeasurableSpace α] (a b : ℕ)
    (f : Fin (a + 1 + b) → α) :
    finSplitMidEquiv α a b f = (f ⟨a, by omega⟩,
      (fun i : Fin a ↦ f ⟨i.val, by omega⟩, fun j : Fin b ↦ f ⟨a + 1 + j.val, by omega⟩)) :=
  Prod.ext rfl (Prod.ext (funext fun i ↦ congrArg f (Fin.ext (by simp [Fin.succAbove_last]))) rfl)

private lemma finSplitMidEquiv_symm_apply {α : Type*} [MeasurableSpace α] (a b : ℕ)
    (c : α) (fL : Fin a → α) (fR : Fin b → α) (k : Fin (a + 1 + b)) :
    (finSplitMidEquiv α a b).symm (c, (fL, fR)) k =
      if h1 : k.val < a then fL ⟨k.val, h1⟩
      else if h2 : k.val = a then c else fR ⟨k.val - (a + 1), by omega⟩ := by
  have heq : (finSplitMidEquiv α a b) (fun k : Fin (a + 1 + b) ↦
      if h1 : k.val < a then fL ⟨k.val, h1⟩
      else if h2 : k.val = a then c else fR ⟨k.val - (a + 1), by omega⟩) = (c, (fL, fR)) := by
    rw [finSplitMidEquiv_apply]
    refine Prod.ext (by simp) (Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ ?_))
    simp only [show ¬ (a + 1 + j.val < a) by omega, ↓reduceDIte,
      show ¬ (a + 1 + j.val = a) by omega]
    exact congrArg fR (Fin.ext (by dsimp; omega))
  exact congrFun ((MeasurableEquiv.symm_apply_apply _ _).symm.trans
    (congrArg (finSplitMidEquiv α a b).symm heq)).symm k

private lemma measurePreserving_finSplitMidEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (a b : ℕ) :
    MeasurePreserving (finSplitMidEquiv α a b) (Measure.pi fun _ : Fin (a + 1 + b) ↦ μ)
      (μ.prod ((Measure.pi fun _ : Fin a ↦ μ).prod (Measure.pi fun _ : Fin b ↦ μ))) :=
  (MeasureTheory.measurePreserving_prodAssoc μ _ _).comp
    (((measurePreserving_piFinSuccAbove (fun _ : Fin (a + 1) ↦ μ) (Fin.last a)).prod
      (MeasurePreserving.id _)).comp (measurePreserving_finSplitEquiv μ (a + 1) b))

private lemma measurePreserving_rearrange {α β γ δ ε : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ) (με : Measure ε)
    [SigmaFinite μα] [SigmaFinite μβ] [SigmaFinite μγ] [SigmaFinite μδ] [SigmaFinite με] :
    MeasurePreserving
      (fun p : α × ((β × γ) × (δ × ε)) ↦ ((p.2.1.1, p.2.2.1), (p.1, (p.2.1.2, p.2.2.2))))
      (μα.prod ((μβ.prod μγ).prod (μδ.prod με))) ((μβ.prod μδ).prod (μα.prod (μγ.prod με))) :=
  (MeasureTheory.measurePreserving_prodAssoc (μβ.prod μδ) μα (μγ.prod με)).comp
    (((Measure.measurePreserving_swap (μ := μα) (ν := μβ.prod μδ)).prod
      (MeasurePreserving.id _)).comp
    ((MeasureTheory.measurePreserving_prodAssoc μα (μβ.prod μδ) (μγ.prod με)).symm.comp
    (((MeasurePreserving.id μα).prod
      (MeasureTheory.measurePreserving_prodAssoc μβ μδ (μγ.prod με)).symm).comp
    (((MeasurePreserving.id μα).prod ((MeasurePreserving.id μβ).prod
      (MeasureTheory.measurePreserving_prodAssoc μδ μγ με))).comp
    (((MeasurePreserving.id μα).prod ((MeasurePreserving.id μβ).prod
      ((Measure.measurePreserving_swap (μ := μγ) (ν := μδ)).prod (MeasurePreserving.id με)))).comp
    (((MeasurePreserving.id μα).prod ((MeasurePreserving.id μβ).prod
      (MeasureTheory.measurePreserving_prodAssoc μγ μδ με).symm)).comp
    ((MeasurePreserving.id μα).prod
      (MeasureTheory.measurePreserving_prodAssoc μβ μγ (μδ.prod με)))))))))

private def rearrangeEquiv (α β γ δ ε : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε] :
    α × ((β × γ) × (δ × ε)) ≃ᵐ (β × δ) × (α × (γ × ε)) where
  toFun p := ((p.2.1.1, p.2.2.1), (p.1, (p.2.1.2, p.2.2.2)))
  invFun q := (q.2.1, ((q.1.1, q.2.2.1), (q.1.2, q.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by dsimp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by dsimp only [Equiv.coe_fn_symm_mk]; fun_prop

private lemma piCongrLeft_finCongr_apply {a b : ℕ} (h : a = b) (f : Fin a → ℝ) (j : Fin b) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr h) f j = f (j.cast h.symm) := by
  subst h; rfl

private def treeHeightsShiftEquiv (m₁ m₂ : ℕ) :
    ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) × ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ≃ᵐ
    ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) × ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) where
  toFun p := (p.1, ((fun j ↦ p.1 + p.2.1.1 j, fun j ↦ p.1 + p.2.1.2 j),
    (fun j ↦ p.1 + p.2.2.1 j, fun j ↦ p.1 + p.2.2.2 j)))
  invFun p := (p.1, ((fun j ↦ p.2.1.1 j - p.1, fun j ↦ p.2.1.2 j - p.1),
    (fun j ↦ p.2.2.1 j - p.1, fun j ↦ p.2.2.2 j - p.1)))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    dsimp only [Equiv.coe_fn_mk]
    have h1 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.1 + p.2.1.1 j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_fst.add
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    have h2 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.1 + p.2.1.2 j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_fst.add
        ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    have h3 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.1 + p.2.2.1 j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_fst.add
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have h4 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.1 + p.2.2.2 j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_fst.add
        ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact measurable_fst.prodMk ((h1.prodMk h2).prodMk (h3.prodMk h4))
  measurable_invFun := by
    dsimp only [Equiv.coe_fn_symm_mk]
    have h1 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.2.1.1 j - p.1) :=
      measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_fst.comp measurable_snd))).sub measurable_fst
    have h2 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.2.1.2 j - p.1) :=
      measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp
        (measurable_snd.comp (measurable_fst.comp measurable_snd))).sub measurable_fst
    have h3 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.2.2.1 j - p.1) :=
      measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub measurable_fst
    have h4 : Measurable (fun p : ℝ × (((Fin (m₁ + 1) → ℝ) × (Fin m₁ → ℝ)) ×
        ((Fin (m₂ + 1) → ℝ) × (Fin m₂ → ℝ))) ↦ fun j ↦ p.2.2.2 j - p.1) :=
      measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))).sub measurable_fst
    exact measurable_fst.prodMk ((h1.prodMk h2).prodMk (h3.prodMk h4))

/-- The **edge-length to height-profile bijection** `treeHeights t` for a binary tree
`t : BinaryTree Unit`, recursively mapping `2 * t.numNodes + 1` edge lengths to the leaf-height
and internal-node-height pair `(a, r)`. -/
def treeHeights : (t : BinaryTree Unit) →
    (Fin (2 * t.numNodes + 1) → ℝ) → (Fin (t.numNodes + 1) → ℝ) × (Fin t.numNodes → ℝ)
  | .nil, ℓ => (ℓ, Fin.elim0)
  | .node () l r, ℓ =>
    let c := ℓ ⟨2 * l.numNodes + 1, by simp [BinaryTree.numNodes]⟩
    let pL := treeHeights l fun i ↦ ℓ ⟨i.val, by simp [BinaryTree.numNodes]; omega⟩
    let pR := treeHeights r fun i ↦ ℓ ⟨2 * l.numNodes + 2 + i.val, by
      simp [BinaryTree.numNodes]; omega⟩
    (fun j ↦ if hj : j.val < l.numNodes + 1 then c + pL.1 ⟨j.val, hj⟩
        else c + pR.1 ⟨j.val - (l.numNodes + 1), by
          have := j.isLt; simp [BinaryTree.numNodes] at this; omega⟩,
     fun j ↦ if h1 : j.val < l.numNodes then c + pL.2 ⟨j.val, h1⟩
        else if h2 : j.val = l.numNodes then c
        else c + pR.2 ⟨j.val - (l.numNodes + 1), by
          have := j.isLt; simp [BinaryTree.numNodes] at this; omega⟩)

private lemma exists_treeHeights_equiv (t : BinaryTree Unit) :
    ∃ e : (Fin (2 * t.numNodes + 1) → ℝ) ≃ᵐ (Fin (t.numNodes + 1) → ℝ) × (Fin t.numNodes → ℝ),
      (∀ ℓ, e ℓ = treeHeights t ℓ) ∧ MeasurePreserving e volume volume := by
  induction t with
  | nil =>
    classical
    let e : (Fin 1 → ℝ) ≃ᵐ (Fin 1 → ℝ) × (Fin 0 → ℝ) :=
      { toFun := fun ℓ ↦ (ℓ, Fin.elim0), invFun := Prod.fst, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ Prod.ext rfl (funext fun j ↦ j.elim0),
        measurable_toFun := measurable_id.prodMk measurable_const,
        measurable_invFun := measurable_fst }
    have hmp0 : MeasurePreserving e (volume : Measure (Fin 1 → ℝ))
        (volume : Measure ((Fin 1 → ℝ) × (Fin 0 → ℝ))) := by
      refine ⟨e.measurable, ?_⟩
      have hvol0 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac Fin.elim0 :=
        Measure.pi_eq fun s _ ↦ by
          rw [Finset.prod_eq_one fun i _ ↦ i.elim0,
            Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i ↦ i.elim0)]; simp
      symm; rw [Measure.volume_eq_prod]; refine Measure.prod_eq fun A B hA hB ↦ ?_
      rw [Measure.map_apply e.measurable (hA.prod hB), hvol0, Measure.dirac_apply' _ hB,
        Set.indicator_apply, Pi.one_apply]
      split_ifs with hB0
      · rw [mul_one, show e ⁻¹' (A ×ˢ B) = A from Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hB0⟩⟩]
      · rw [mul_zero, show e ⁻¹' (A ×ˢ B) = ∅ from Set.ext fun _ ↦ ⟨fun h ↦ hB0 h.2, False.elim⟩,
          measure_empty]
    exact ⟨e, fun _ ↦ rfl, hmp0⟩
  | node u l r ihl ihr =>
    cases u; obtain ⟨eL, heL, hmpL⟩ := ihl; obtain ⟨eR, heR, hmpR⟩ := ihr
    have hnum : (BinaryTree.node () l r).numNodes = l.numNodes + r.numNodes + 1 := by
      simp [BinaryTree.numNodes]
    have hdom : 2 * (BinaryTree.node () l r).numNodes + 1 =
        (2 * l.numNodes + 1) + 1 + (2 * r.numNodes + 1) := by omega
    have ha : (BinaryTree.node () l r).numNodes + 1 = (l.numNodes + 1) + (r.numNodes + 1) := by
      omega
    have hr : (BinaryTree.node () l r).numNodes = l.numNodes + 1 + r.numNodes := by omega
    let e := (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr hdom)).trans
        (finSplitMidEquiv ℝ (2 * l.numNodes + 1) (2 * r.numNodes + 1))).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (eL.prodCongr eR))).trans
        ((treeHeightsShiftEquiv l.numNodes r.numNodes).trans ((rearrangeEquiv _ _ _ _ _).trans
        (((finSplitEquiv ℝ (l.numNodes + 1) (r.numNodes + 1)).symm.trans
            (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr ha.symm))).prodCongr
          ((finSplitMidEquiv ℝ l.numNodes r.numNodes).symm.trans
            (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr hr.symm))))))
    have hadd : ∀ (n : ℕ) (c : ℝ),
        MeasurePreserving (fun x : Fin n → ℝ ↦ fun j ↦ c + x j) volume volume := fun n c ↦ by
      simpa only [Pi.add_def] using
        measurePreserving_add_left (volume : Measure (Fin n → ℝ)) (fun _ ↦ c)
    have h3 : MeasurePreserving (treeHeightsShiftEquiv l.numNodes r.numNodes) volume volume := by
      refine ⟨(treeHeightsShiftEquiv _ _).measurable, ?_⟩; ext S hS
      rw [Measure.map_apply (treeHeightsShiftEquiv _ _).measurable hS, Measure.volume_eq_prod,
        Measure.prod_apply (hS.preimage (treeHeightsShiftEquiv _ _).measurable),
        Measure.prod_apply hS]
      exact lintegral_congr fun c ↦ (((hadd _ c).prod (hadd _ c)).prod
        ((hadd _ c).prod (hadd _ c))).measure_preimage
        (hS.preimage measurable_prodMk_left).nullMeasurableSet
    refine ⟨e, fun ℓ ↦ ?_, ?_⟩
    · have hpc : ∀ {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
          [MeasurableSpace γ] [MeasurableSpace δ] (f : α ≃ᵐ β) (g : γ ≃ᵐ δ) (x : α × γ),
          f.prodCongr g x = (f x.1, g x.2) := fun _ _ _ ↦ rfl
      simp only [e, MeasurableEquiv.trans_apply, hpc, MeasurableEquiv.refl_apply,
        finSplitMidEquiv_apply, piCongrLeft_finCongr_apply, heL, heR, treeHeightsShiftEquiv,
        rearrangeEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · dsimp only; rw [piCongrLeft_finCongr_apply]; rfl
      · dsimp only; rw [piCongrLeft_finCongr_apply, finSplitMidEquiv_symm_apply]; rfl
    · exact (((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr ha.symm)).comp
          (measurePreserving_finSplitEquiv (volume : Measure ℝ) _ _).symm).prod
        ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr hr.symm)).comp
          (measurePreserving_finSplitMidEquiv (volume : Measure ℝ) _ _).symm)).comp
        ((measurePreserving_rearrange volume volume volume volume volume).comp
          (h3.comp (((MeasurePreserving.id (volume : Measure ℝ)).prod (hmpL.prod hmpR)).comp
            ((measurePreserving_finSplitMidEquiv (volume : Measure ℝ) (2 * l.numNodes + 1)
              (2 * r.numNodes + 1)).comp
              (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr hdom))))))

/-- `treeHeights t` is bijective for every binary tree `t`. -/
theorem bijective_treeHeights (t : BinaryTree Unit) : Function.Bijective (treeHeights t) :=
  let ⟨e, he, _⟩ := exists_treeHeights_equiv t; (funext he) ▸ e.bijective

/-- `treeHeights t` preserves Lebesgue measure (`volume`) for every binary tree `t`. -/
theorem measurePreserving_treeHeights (t : BinaryTree Unit) :
    MeasurePreserving (treeHeights t) volume volume :=
  let ⟨_, he, hmp⟩ := exists_treeHeights_equiv t; (funext he) ▸ hmp

private lemma sum_fin_splitMid (a b : ℕ) (f : Fin (a + 1 + b) → ℝ) :
    ∑ k, f k = f ⟨a, by omega⟩ + (∑ i : Fin a, f ⟨i.val, by omega⟩) +
      ∑ j : Fin b, f ⟨a + 1 + j.val, by omega⟩ := by
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
  change ((∑ i : Fin a, f ⟨i.val, by omega⟩) + f ⟨a, by omega⟩) +
    ∑ j : Fin b, f ⟨a + 1 + j.val, by omega⟩ = _; ring

/-- **Exact sum identity for `treeHeights`**: for every binary tree `t` and edge-length tuple `ℓ`,
`∑ a_j - ∑ r_j = ∑ ℓ_i`. -/
theorem treeHeights_sum_eq (t : BinaryTree Unit) (ℓ : Fin (2 * t.numNodes + 1) → ℝ) :
    ∑ j, (treeHeights t ℓ).1 j - ∑ j, (treeHeights t ℓ).2 j = ∑ i, ℓ i := by
  induction t with
  | nil => change (∑ j : Fin 1, ℓ j) - (∑ j : Fin 0, Fin.elim0 j) = ∑ i : Fin 1, ℓ i; simp
  | node u l r ihl ihr =>
    have hnum : (BinaryTree.node u l r).numNodes = l.numNodes + r.numNodes + 1 := by
      simp [BinaryTree.numNodes]
    cases u; have hnum' : (BinaryTree.node () l r).numNodes = l.numNodes + r.numNodes + 1 := hnum
    let c := ℓ ⟨2 * l.numNodes + 1, by omega⟩
    let ℓL : Fin (2 * l.numNodes + 1) → ℝ := fun i ↦ ℓ ⟨i.val, by omega⟩
    let ℓR : Fin (2 * r.numNodes + 1) → ℝ := fun i ↦ ℓ ⟨2 * l.numNodes + 2 + i.val, by omega⟩
    have hcs : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin n₁ → ℝ),
        ∑ k : Fin n₁, f k = ∑ k : Fin n₂, f (k.cast h.symm) := fun h _ ↦ by subst h; rfl
    have hℓ_s : ∑ i, ℓ i = c + ∑ i, ℓL i + ∑ i, ℓR i := by
      rw [hcs (by omega : 2 * (BinaryTree.node () l r).numNodes + 1 =
        (2 * l.numNodes + 1) + 1 + (2 * r.numNodes + 1)), sum_fin_splitMid]; rfl
    have ha_s : ∑ j, (treeHeights (.node () l r) ℓ).1 j =
        (∑ j : Fin (l.numNodes + 1), (c + (treeHeights l ℓL).1 j)) +
        ∑ j : Fin (r.numNodes + 1), (c + (treeHeights r ℓR).1 j) := by
      rw [hcs (by omega : (BinaryTree.node () l r).numNodes + 1 =
        (l.numNodes + 1) + (r.numNodes + 1)), Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [treeHeights]
        first
        | (rw [dite_eq_left (by simp only [Fin.val_cast, Fin.val_castAdd]; exact j.isLt)]; rfl)
        | (rw [dite_eq_right (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)]
           exact congrArg (c + (treeHeights r ℓR).1 ·)
             (Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)))
    have hr_s : ∑ j, (treeHeights (.node () l r) ℓ).2 j =
        c + (∑ j : Fin l.numNodes, (c + (treeHeights l ℓL).2 j)) +
        ∑ j : Fin r.numNodes, (c + (treeHeights r ℓR).2 j) := by
      rw [hcs (by omega : (BinaryTree.node () l r).numNodes = l.numNodes + 1 + r.numNodes),
        sum_fin_splitMid]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (by dsimp only [treeHeights]
            rw [dite_eq_right (by simp only [Fin.val_cast]; omega),
              dite_eq_left (by simp only [Fin.val_cast])])
        (Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [treeHeights]
          rw [dite_eq_left (by simp only [Fin.val_cast]; exact i.isLt)]; rfl))
        (Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [treeHeights]
          rw [dite_eq_right (by simp only [Fin.val_cast]; omega),
            dite_eq_right (by simp only [Fin.val_cast]; omega)]
          exact congrArg (c +
            (treeHeights r ℓR).2 ·) (Fin.ext (by simp only [Fin.val_cast]; omega)))
    rw [ha_s, hr_s, hℓ_s]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith [ihl ℓL, ihr ℓR]

private def ValidSkeleton {m : ℕ} (ar : (Fin (m + 1) → ℝ) × (Fin m → ℝ)) : Prop :=
  (∀ j : Fin (m + 1), 0 < ar.1 j) ∧
    (∀ j : Fin m, 0 < ar.2 j ∧ ar.2 j < ar.1 j.castSucc ∧ ar.2 j < ar.1 j.succ)

private lemma cartesianTree_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : Fin n₁ → ℝ) :
    cartesianTree (fun j : Fin n₂ ↦ v (j.cast h.symm)) = cartesianTree v := by subst h; rfl

private lemma treeHeights_mem_valid_of_pos (t : BinaryTree Unit)
    {ℓ : Fin (2 * t.numNodes + 1) → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    ValidSkeleton (treeHeights t ℓ) ∧ cartesianTree (treeHeights t ℓ).2 = t := by
  induction t with
  | nil => exact ⟨⟨fun j ↦ hℓ j, fun j ↦ j.elim0⟩, by simp⟩
  | node u l r ihl ihr =>
    have hnum : (BinaryTree.node u l r).numNodes = l.numNodes + r.numNodes + 1 := by
      simp [BinaryTree.numNodes]
    cases u; have hnum' : (BinaryTree.node () l r).numNodes = l.numNodes + r.numNodes + 1 := hnum
    let c := ℓ ⟨2 * l.numNodes + 1, by omega⟩
    let ℓL : Fin (2 * l.numNodes + 1) → ℝ := fun i ↦ ℓ ⟨i.val, by omega⟩
    let ℓR : Fin (2 * r.numNodes + 1) → ℝ := fun i ↦ ℓ ⟨2 * l.numNodes + 2 + i.val, by omega⟩
    have hc : 0 < c := hℓ _
    obtain ⟨⟨haL, hrL⟩, htL⟩ := ihl (fun _ ↦ hℓ _)
    obtain ⟨⟨haR, hrR⟩, htR⟩ := ihr (fun _ ↦ hℓ _)
    refine ⟨⟨fun j ↦ by
        dsimp only [treeHeights]; split_ifs <;> exact add_pos hc (by solve_by_elim),
      fun j ↦ ?_⟩, ?_⟩
    · have hjlt : j.val < l.numNodes + r.numNodes + 1 := hnum' ▸ j.isLt
      have hcs : j.castSucc.val = j.val := rfl; have hsc : j.succ.val = j.val + 1 := rfl
      dsimp only [treeHeights]
      by_cases h1 : j.val < l.numNodes
      · rw [dite_eq_left h1, dite_eq_left (by omega), dite_eq_left (by omega)]
        have h := hrL ⟨j.val, h1⟩
        exact ⟨add_pos hc h.1, add_lt_add_right h.2.1 c, add_lt_add_right h.2.2 c⟩
      · by_cases h2 : j.val = l.numNodes
        · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (by omega), dite_eq_right (by omega)]
          exact ⟨hc, lt_add_of_pos_right c (haL _), lt_add_of_pos_right c (haR _)⟩
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right (by omega),
            dite_eq_right (by omega)]
          have hj : j.val - (l.numNodes + 1) < r.numNodes := by omega
          have h := hrR ⟨j.val - (l.numNodes + 1), hj⟩
          refine ⟨add_pos hc h.1, add_lt_add_right h.2.1 c, ?_⟩
          rw [show (⟨j.succ.val - (l.numNodes + 1), by omega⟩ : Fin (r.numNodes + 1)) =
            (⟨j.val - (l.numNodes + 1), hj⟩ : Fin r.numNodes).succ from
              Fin.ext (by dsimp [Fin.succ]; omega)]
          exact add_lt_add_right h.2.2 c
    · let rVec : Fin ((l.numNodes + r.numNodes) + 1) → ℝ :=
        fun j ↦ (treeHeights (.node () l r) ℓ).2 (j.cast hnum.symm)
      rw [← cartesianTree_cast hnum (treeHeights (.node () l r) ℓ).2]
      let i₀ : Fin ((l.numNodes + r.numNodes) + 1) := ⟨l.numNodes, by omega⟩
      have hmin : leftArgminFin rVec = i₀ := leftArgminFin_eq_of_strictMin rVec fun j hj ↦ by
        have hjne : j.val ≠ l.numNodes := fun h ↦ hj (Fin.ext h)
        dsimp only [rVec, i₀, treeHeights]
        rw [dite_eq_right (by simp only [Fin.val_cast]; omega),
          dite_eq_left (by simp only [Fin.val_cast])]
        by_cases h1 : j.val < l.numNodes
        · rw [dite_eq_left (by simp only [Fin.val_cast]; exact h1)]
          exact lt_add_of_pos_right c (hrL ⟨j.val, h1⟩).1
        · rw [dite_eq_right (by simp only [Fin.val_cast]; exact h1),
            dite_eq_right (by simp only [Fin.val_cast]; exact hjne)]
          exact lt_add_of_pos_right c (hrR _).1
      rw [cartesianTree_eq_node_of_leftArgminFin rVec hmin]
      have hm2 : (l.numNodes + r.numNodes) - i₀.val = r.numNodes := by dsimp [i₀]; omega
      rw [show (fun j : Fin i₀.val ↦ rVec ⟨j.val, by omega⟩) =
            fun j : Fin l.numNodes ↦ c + (treeHeights l ℓL).2 j from funext fun j ↦ by
          dsimp only [rVec, i₀, treeHeights]
          rw [dite_eq_left (by simp only [Fin.val_cast]; exact j.isLt)]; rfl,
        cartesianTree_add_const, htL, ← cartesianTree_cast hm2,
        show (fun j : Fin r.numNodes ↦ rVec ⟨i₀.val + 1 + (j.cast hm2.symm).val, by omega⟩) =
          fun j ↦ c + (treeHeights r ℓR).2 j from funext fun j ↦ by
            dsimp only [rVec, i₀, treeHeights]
            rw [dite_eq_right (by simp only [Fin.val_cast]; omega),
              dite_eq_right (by simp only [Fin.val_cast]; omega)]
            exact congrArg (c + (treeHeights r ℓR).2 ·)
              (Fin.ext (by simp only [Fin.val_cast]; omega)),
        cartesianTree_add_const, htR]

private lemma exists_pos_treeHeights_eq (t : BinaryTree Unit)
    {ar : (Fin (t.numNodes + 1) → ℝ) × (Fin t.numNodes → ℝ)}
    (hvalid : ValidSkeleton ar) (hinj : Function.Injective ar.2) (ht : cartesianTree ar.2 = t) :
    ∃ ℓ : Fin (2 * t.numNodes + 1) → ℝ, (∀ i, 0 < ℓ i) ∧ treeHeights t ℓ = ar := by
  induction t with
  | nil => exact ⟨ar.1, hvalid.1, Prod.ext rfl (funext fun j ↦ j.elim0)⟩
  | node u l r ihl ihr =>
    have hnum : (BinaryTree.node u l r).numNodes = l.numNodes + r.numNodes + 1 := by
      simp [BinaryTree.numNodes]
    cases u; rcases ar with ⟨a, rVec⟩
    have hnum' : (BinaryTree.node () l r).numNodes = l.numNodes + r.numNodes + 1 := hnum
    let r' : Fin ((l.numNodes + r.numNodes) + 1) → ℝ := fun j ↦ rVec (j.cast hnum.symm)
    have hct_cast : cartesianTree r' = .node () l r := (cartesianTree_cast hnum rVec).trans ht
    let i₀ : Fin ((l.numNodes + r.numNodes) + 1) := ⟨l.numNodes, by omega⟩
    have hi₀ : leftArgminFin r' = i₀ := by
      have h1 := hct_cast; rw [cartesianTree_succ] at h1
      exact Fin.ext ((cartesianTree_numNodes _).symm.trans
        (congrArg BinaryTree.numNodes (BinaryTree.node.inj h1).2.1))
    rw [cartesianTree_eq_node_of_leftArgminFin r' hi₀] at hct_cast
    let c : ℝ := rVec ⟨l.numNodes, by omega⟩
    have hc_lt : ∀ j : Fin (BinaryTree.node () l r).numNodes, j.val ≠ l.numNodes → c < rVec j :=
      fun j hjne ↦ by
        have hmin := leftArgminFin_le r' (j.cast hnum); rw [hi₀] at hmin
        exact lt_of_le_of_ne hmin fun h ↦ hjne (congrArg Fin.val (hinj h)).symm
    let aL : Fin (l.numNodes + 1) → ℝ := fun j ↦ a ⟨j.val, by omega⟩ - c
    let rL : Fin l.numNodes → ℝ := fun j ↦ rVec ⟨j.val, by omega⟩ - c
    let aR : Fin (r.numNodes + 1) → ℝ := fun j ↦ a ⟨l.numNodes + 1 + j.val, by omega⟩ - c
    let rR : Fin r.numNodes → ℝ := fun j ↦ rVec ⟨l.numNodes + 1 + j.val, by omega⟩ - c
    have hvalL : ValidSkeleton (aL, rL) := ⟨fun j ↦ sub_pos.mpr <| by
      by_cases hj : j.val < l.numNodes
      · exact (hc_lt ⟨j.val, by omega⟩ (by dsimp; omega)).trans (hvalid.2 ⟨j.val, by omega⟩).2.1
      · rw [show (⟨j.val, by omega⟩ : Fin ((BinaryTree.node () l r).numNodes + 1)) =
          (⟨l.numNodes, by omega⟩ : Fin (BinaryTree.node () l r).numNodes).castSucc from
            Fin.ext (by dsimp; omega)]
        exact (hvalid.2 ⟨l.numNodes, by omega⟩).2.1,
      fun j ↦ let h := hvalid.2 ⟨j.val, by omega⟩; ⟨sub_pos.mpr (hc_lt _ (by dsimp; omega)),
        sub_lt_sub_right h.2.1 c, sub_lt_sub_right h.2.2 c⟩⟩
    have hvalR : ValidSkeleton (aR, rR) := ⟨fun j ↦ sub_pos.mpr <| by
      by_cases hj : j.val = 0
      · rw [show (⟨l.numNodes + 1 + j.val, by omega⟩ :
            Fin ((BinaryTree.node () l r).numNodes + 1)) =
          (⟨l.numNodes, by omega⟩ : Fin (BinaryTree.node () l r).numNodes).succ from
            Fin.ext (by dsimp; omega)]
        exact (hvalid.2 ⟨l.numNodes, by omega⟩).2.2
      · rw [show (⟨l.numNodes + 1 + j.val, by omega⟩ :
            Fin ((BinaryTree.node () l r).numNodes + 1)) =
          (⟨l.numNodes + j.val, by omega⟩ : Fin (BinaryTree.node () l r).numNodes).succ from
            Fin.ext (by dsimp; omega)]
        exact (hc_lt ⟨l.numNodes + j.val, by omega⟩ (by dsimp; omega)).trans
          (hvalid.2 ⟨l.numNodes + j.val, by omega⟩).2.2,
      fun j ↦ by
        dsimp only [aR, rR]; have h := hvalid.2 ⟨l.numNodes + 1 + j.val, by omega⟩
        refine ⟨sub_pos.mpr (hc_lt _ (by dsimp; omega)), sub_lt_sub_right h.2.1 c, ?_⟩
        rw [show (⟨l.numNodes + 1 + j.succ.val, by omega⟩ :
            Fin ((BinaryTree.node () l r).numNodes + 1)) =
          (⟨l.numNodes + 1 + j.val, by omega⟩ : Fin (BinaryTree.node () l r).numNodes).succ from
            Fin.ext (by dsimp; omega)]
        exact sub_lt_sub_right h.2.2 c⟩
    have htL : cartesianTree rL = l := by
      rw [show rL = fun j ↦ (-c) + r' ⟨j.val, by omega⟩ from funext fun j ↦ by
        dsimp only [rL, r']; change rVec ⟨j.val, _⟩ - c = (-c) + rVec ⟨j.val, _⟩; ring,
        cartesianTree_add_const]; exact (BinaryTree.node.inj hct_cast).2.1
    have htR : cartesianTree rR = r := by
      have hm2 : (l.numNodes + r.numNodes) - i₀.val = r.numNodes := by dsimp [i₀]; omega
      let g : Fin ((l.numNodes + r.numNodes) - i₀.val) → ℝ :=
        fun k ↦ r' ⟨i₀.val + 1 + k.val, by omega⟩
      rw [show rR = fun j ↦ (-c) + g (j.cast hm2.symm) from funext fun j ↦ by
        dsimp only [rR, g, r', i₀]
        rw [show (⟨l.numNodes + 1 + (j.cast hm2.symm).val, by omega⟩ :
          Fin (l.numNodes + r.numNodes + 1)).cast hnum.symm =
          ⟨l.numNodes + 1 + j.val, by omega⟩ from Fin.ext (by simp)]; ring,
        cartesianTree_add_const, cartesianTree_cast hm2 g]
      exact (BinaryTree.node.inj hct_cast).2.2
    obtain ⟨ℓL, hℓL_pos, hℓL_eq⟩ := ihl hvalL (fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val (hinj (show rVec ⟨j₁.val, by omega⟩ =
        rVec ⟨j₂.val, by omega⟩ by dsimp only [rL] at h; linarith))
      exact Fin.ext hv) htL
    obtain ⟨ℓR, hℓR_pos, hℓR_eq⟩ := ihr hvalR (fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val (hinj (show rVec ⟨l.numNodes + 1 + j₁.val, by omega⟩ =
        rVec ⟨l.numNodes + 1 + j₂.val, by omega⟩ by dsimp only [rR] at h; linarith))
      exact Fin.ext (by dsimp at hv; omega)) htR
    let ℓ : Fin (2 * (BinaryTree.node () l r).numNodes + 1) → ℝ := fun i ↦
      if h1 : i.val < 2 * l.numNodes + 1 then ℓL ⟨i.val, h1⟩
      else if h2 : i.val = 2 * l.numNodes + 1 then c
      else ℓR ⟨i.val - (2 * l.numNodes + 2), by omega⟩
    refine ⟨ℓ, fun i ↦ by dsimp only [ℓ]; split_ifs; exacts [hℓL_pos _, (hvalid.2 _).1, hℓR_pos _],
      ?_⟩
    dsimp only [treeHeights]
    rw [show (fun i : Fin (2 * l.numNodes + 1) ↦ ℓ ⟨i.val, by omega⟩) = ℓL from
        funext fun i ↦ by dsimp only [ℓ]; rw [dite_eq_left i.isLt],
      show (fun i : Fin (2 * r.numNodes + 1) ↦ ℓ ⟨2 * l.numNodes + 2 + i.val, by omega⟩) = ℓR from
        funext fun i ↦ by
          dsimp only [ℓ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          exact congrArg ℓR (Fin.ext (by dsimp; omega)),
      show ℓ ⟨2 * l.numNodes + 1, by omega⟩ = c by simp [ℓ], hℓL_eq, hℓR_eq]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · dsimp only [aL, aR]; split_ifs; · ring
      · exact (add_sub_cancel c _).trans (congrArg a (Fin.ext (by dsimp; omega)))
    · dsimp only [rL, rR]; split_ifs with h1 h2; · ring
      · exact congrArg rVec (Fin.ext h2.symm)
      · exact (add_sub_cancel c _).trans (congrArg rVec (Fin.ext (by dsimp; omega)))

/-- The **sorted clamped uniform sample times** `sortedUnitTimes u : Fin k → unitInterval`
obtained by sorting `u : Fin k → ℝ` in nondecreasing order and projecting to `[0, 1]`. -/
def sortedUnitTimes {k : ℕ} (u : Fin k → ℝ) : Fin k → unitInterval :=
  fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (u (Tuple.sort u j))

/-- Pointwise evaluation of `sortedUnitTimes`. -/
theorem sortedUnitTimes_apply {k : ℕ} (u : Fin k → ℝ) (j : Fin k) :
    sortedUnitTimes u j = Set.projIcc (0 : ℝ) 1 zero_le_one (u (Tuple.sort u j)) := by
  rfl

/-- The **adjacent interval minima** `intervalMins hk e v : Fin (k - 1) → ℝ` of a continuous path
`e : C(unitInterval, ℝ)` between consecutive sample times `v j` and `v (j + 1)`. -/
def intervalMins {k : ℕ} (hk : 0 < k) (e : C(unitInterval, ℝ)) (v : Fin k → unitInterval) :
    Fin (k - 1) → ℝ :=
  fun j ↦ sInf (e '' Set.Icc (min (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩))
    (max (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩)))

/-- Pointwise evaluation of `intervalMins`. -/
theorem intervalMins_apply {k : ℕ} (hk : 0 < k) (e : C(unitInterval, ℝ))
    (v : Fin k → unitInterval) (j : Fin (k - 1)) :
    intervalMins hk e v j =
      sInf (e '' Set.Icc (min (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩))
        (max (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩))) := by
  rfl

/-- `sortedUnitTimes` is Borel measurable. -/
theorem measurable_sortedUnitTimes (k : ℕ) : Measurable (sortedUnitTimes (k := k)) :=
  measurable_pi_iff.mpr fun j ↦ continuous_projIcc.measurable.comp (measurable_of_Ici fun c ↦ by
    let N := (Finset.univ.filter fun l : Fin k ↦ j ≤ l).card
    rw [show (fun u : Fin k → ℝ ↦ u (Tuple.sort u j)) ⁻¹' Set.Ici c =
        ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card = N), ⋂ i ∈ S, {u | c ≤ u i}
      from by
        ext u; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨(Finset.univ.filter fun l : Fin k ↦ j ≤ l).image (Tuple.sort u),
            Finset.card_image_of_injective _ (Tuple.sort u).injective, fun i hi ↦ by
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
              exact h.trans (Tuple.monotone_sort u (Finset.mem_filter.mp hl).2)⟩,
          fun ⟨S, hcard, hS⟩ ↦ by
            by_contra hlt; push Not at hlt
            have hsub : Finset.univ.filter (fun l : Fin k ↦ Tuple.sort u l ∈ S) ⊂
                Finset.univ.filter fun l : Fin k ↦ j ≤ l :=
              Finset.ssubset_iff_subset_ne.mpr ⟨fun l hl ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ l, by by_contra hle; push Not at hle
                                       exact (hS _ (Finset.mem_filter.mp hl).2).not_gt
                                         ((Tuple.monotone_sort u hle.le).trans_lt hlt)⟩,
                fun heq ↦ by
                  have hmem : j ∈ Finset.univ.filter (fun l : Fin k ↦ Tuple.sort u l ∈ S) :=
                    heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
                  exact (hS _ (Finset.mem_filter.mp hmem).2).not_gt hlt⟩
            have hc1 : (Finset.univ.filter fun l : Fin k ↦ Tuple.sort u l ∈ S).card = S.card := by
              rw [show (Finset.univ.filter fun l : Fin k ↦ Tuple.sort u l ∈ S) =
                  S.image (Tuple.sort u).symm from by ext l; simp [Equiv.symm_apply_eq],
                Finset.card_image_of_injective _ (Tuple.sort u).symm.injective]
            exact (hc1 ▸ Finset.card_lt_card hsub).ne hcard⟩]
    exact MeasurableSet.biUnion (Finset.countable_toSet
        (Finset.univ.filter fun S : Finset (Fin k) ↦ S.card = N)) fun S _ ↦
      MeasurableSet.biInter (Finset.countable_toSet S) fun i _ ↦
        measurableSet_le measurable_const (measurable_pi_apply i))

private lemma measurable_intervalInf :
    Measurable (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
      sInf (p.1 '' Set.Icc (min p.2.1 p.2.2) (max p.2.1 p.2.2))) :=
  measurable_of_Ici fun c ↦ by
    let mn : C(unitInterval, ℝ) × unitInterval × unitInterval → unitInterval :=
      fun p ↦ min p.2.1 p.2.2
    let mx : C(unitInterval, ℝ) × unitInterval × unitInterval → unitInterval :=
      fun p ↦ max p.2.1 p.2.2
    have hmn : Measurable mn := (continuous_fst.min continuous_snd).measurable.comp measurable_snd
    have hmx : Measurable mx := (continuous_fst.max continuous_snd).measurable.comp measurable_snd
    rw [show (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
        sInf (p.1 '' Set.Icc (mn p) (mx p))) ⁻¹' Set.Ici c =
        {p | c ≤ p.1 (mn p)} ∩ {p | c ≤ p.1 (mx p)} ∩ ⋂ q : ℚ,
          {p | ¬ ((mn p : ℝ) < q ∧ (q : ℝ) < mx p)} ∪
            {p | c ≤ p.1 (Set.projIcc 0 1 zero_le_one q)} from by
      ext ⟨e, a, b⟩
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
        Set.mem_ofPred_eq, mn, mx, ← imp_iff_not_or]
      refine ⟨fun h ↦ ⟨⟨h.trans ((apply_intervalArgmin_eq_sInf e min_le_max).symm ▸
          apply_intervalArgmin_le e min_le_max ⟨le_rfl, min_le_max⟩),
        h.trans ((apply_intervalArgmin_eq_sInf e min_le_max).symm ▸
          apply_intervalArgmin_le e min_le_max ⟨min_le_max, le_rfl⟩)⟩, fun q ⟨h1, h2⟩ ↦ ?_⟩,
        fun ⟨⟨hmn_c, hmx_c⟩, hq_c⟩ ↦ ?_⟩
      · have hqI : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(min a b).property.1.trans h1.le, h2.le.trans (max a b).property.2⟩
        have hmem : Set.projIcc 0 1 zero_le_one (q : ℝ) ∈ Set.Icc (min a b) (max a b) := by
          constructor <;> change (_ : ℝ) ≤ (_ : ℝ) <;>
            rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hqI)] <;> linarith
        exact h.trans ((apply_intervalArgmin_eq_sInf e min_le_max).symm ▸
          apply_intervalArgmin_le e min_le_max hmem)
      · rw [← apply_intervalArgmin_eq_sInf e min_le_max]
        let x := intervalArgmin e (min a b) (max a b)
        change c ≤ e x
        have hx := intervalArgmin_mem_Icc e (min_le_max (a := a) (b := b))
        by_cases h1 : x = min a b; · exact h1 ▸ hmn_c
        by_cases h2 : x = max a b; · exact h2 ▸ hmx_c
        by_contra hlt; push Not at hlt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (e.continuous.continuousAt (x := x))
          (c - e x) (sub_pos.mpr hlt)
        have h1' : (min a b : ℝ) < (x : ℝ) := lt_of_le_of_ne hx.1 fun h ↦ h1 (Subtype.ext h.symm)
        have h2' : (x : ℝ) < (max a b : ℝ) := lt_of_le_of_ne hx.2 fun h ↦ h2 (Subtype.ext h)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (min a b : ℝ) ((x : ℝ) - δ) <
          min (max a b : ℝ) ((x : ℝ) + δ) from lt_min
            (max_lt (h1'.trans h2') (by linarith)) (max_lt (by linarith) (by linarith)))
        have hqI : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(min a b).property.1.trans ((le_max_left _ _).trans hq1.le),
            (hq2.le.trans (min_le_left _ _)).trans (max a b).property.2⟩
        have heq := hball (by
          rw [Subtype.dist_eq, Real.dist_eq,
            congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hqI),
            abs_lt]; constructor <;> linarith [le_max_right (min a b : ℝ) ((x : ℝ) - δ),
              min_le_right (max a b : ℝ) ((x : ℝ) + δ)])
        rw [Real.dist_eq, abs_lt] at heq
        linarith [hq_c q ⟨(le_max_left _ _).trans_lt hq1, hq2.trans_le (min_le_left _ _)⟩]]
    exact ((measurableSet_le measurable_const (continuous_eval.measurable.comp
        (measurable_fst.prodMk hmn))).inter
      (measurableSet_le measurable_const (continuous_eval.measurable.comp
        (measurable_fst.prodMk hmx)))).inter
      (MeasurableSet.iInter fun q ↦
        ((measurableSet_lt (measurable_subtypeVal.comp hmn) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_subtypeVal.comp hmx))).compl.union
        (measurableSet_le measurable_const
          ((continuous_eval_const _).measurable.comp measurable_fst)))

/-- `intervalMins` is jointly Borel measurable in `(v, e)`. -/
theorem measurable_intervalMins {k : ℕ} (hk : 0 < k) :
    Measurable (fun p : (Fin k → unitInterval) × C(unitInterval, ℝ) ↦ intervalMins hk p.2 p.1) :=
  measurable_pi_iff.mpr fun j ↦ by
    have hpair : Measurable (fun p : (Fin k → unitInterval) × C(unitInterval, ℝ) ↦
        (p.2, (p.1 ⟨j.val, by omega⟩, p.1 ⟨j.val + 1, by omega⟩))) :=
      measurable_snd.prodMk
        (((measurable_pi_apply (⟨j.val, by omega⟩ : Fin k)).comp measurable_fst).prodMk
          ((measurable_pi_apply (⟨j.val + 1, by omega⟩ : Fin k)).comp measurable_fst))
    exact measurable_intervalInf.comp hpair

/-- Joint measurability of path evaluations and adjacent interval minima on a strictly
increasing time grid `v`. -/
theorem measurable_eval_intervalMins {m : ℕ} {v : Fin (m + 1) → unitInterval} (hv : StrictMono v) :
    Measurable (fun e : C(unitInterval, ℝ) ↦
      (fun j ↦ e (v j), fun j : Fin (m.succ - 1) ↦
        sInf (e '' Set.Icc (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩)))) :=
  (measurable_pi_iff.mpr fun j ↦ (continuous_eval_const (v j)).measurable).prodMk
    (measurable_pi_iff.mpr fun j ↦ by
      have hle : v ⟨j.val, by omega⟩ ≤ v ⟨j.val + 1, by omega⟩ :=
        hv.monotone (Fin.mk_le_mk.mpr (Nat.le_succ _))
      simpa only [Function.comp_def, id_eq, min_eq_left hle, max_eq_right hle] using
        measurable_intervalInf.comp (measurable_id.prodMk
          (measurable_const (a := (v ⟨j.val, by omega⟩, v ⟨j.val + 1, by omega⟩)))))

private lemma measurableSet_not_injective (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ¬ Function.Injective x} := by
  rw [show {x : Fin n → ℝ | ¬ Function.Injective x} =
      ⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {x : Fin n → ℝ | x i = x j} else ∅ from by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.Injective, not_forall]
    exact ⟨fun ⟨i, j, hij, hne⟩ ↦ ⟨i, j, by simp [hne, hij]⟩,
      fun ⟨i, j, h⟩ ↦ by split_ifs at h with hne; exacts [⟨i, j, h, hne⟩, h.elim]⟩]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ by
    split_ifs; exacts [measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j),
      MeasurableSet.empty]

private lemma volume_not_injective_eq_zero (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {x | ¬ Function.Injective x} = 0 := by
  refine measure_mono_null (show {x : Fin n → ℝ | ¬ Function.Injective x} ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {x : Fin n → ℝ | x i = x j} else ∅ from fun x hx ↦ by
    simp only [Function.Injective, not_forall] at hx; obtain ⟨i, j, hij, hne⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simp [hne, hij]⟩⟩)
    (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_)
  split_ifs with hne
  · cases n with
    | zero => exact i.elim0
    | succ m =>
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne.symm
      have hmS : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
      rw [show {x : Fin (m + 1) → ℝ | x i = x (i.succAbove j')} =
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i ⁻¹'
            {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} from rfl,
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).measure_preimage
          hmS.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hmS]
      exact (lintegral_congr fun _ ↦ Real.volume_singleton).trans lintegral_zero
  · exact measure_empty

private lemma volume_prod_not_injective_eq_zero (a b : ℕ) :
    (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ)))
      (Prod.snd ⁻¹' {r : Fin b → ℝ | ¬ Function.Injective r}) = 0 := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply ((measurableSet_not_injective b).preimage measurable_snd)]
  exact (lintegral_congr fun _ ↦ volume_not_injective_eq_zero b).trans lintegral_zero

private lemma strictMono_perm_fin_eq_refl {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : StrictMono σ) :
    σ = Equiv.refl (Fin n) := by
  have hge : ∀ (σ : Equiv.Perm (Fin n)), StrictMono σ → ∀ i : Fin n, i ≤ σ i :=
    fun σ hσ ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
    | succ k ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (hσ (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)))
  have hsymm : StrictMono σ.symm := fun _ _ hab ↦ by
    by_contra hle; push Not at hle; exact (h.monotone hle).not_gt (by simpa using hab)
  exact Equiv.ext fun i ↦ le_antisymm (by simpa using hge σ.symm hsymm (σ i)) (hge σ h i)

private lemma pi_unitUniformMeasure_eq_restrict (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ unitUniformMeasure) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib]
  change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Set.univ.pi fun i ↦ s i ∩ Set.Ioo (0 : ℝ) 1) = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply (hs i)]

private lemma lintegral_comp_sortedUnitTimes {m : ℕ} (f : (Fin (m + 1) → unitInterval) → ℝ≥0∞) :
    ∫⁻ u, f (sortedUnitTimes u) ∂(Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure) =
      ((m + 1).factorial : ℝ≥0∞) *
        ∫⁻ u in {u : Fin (m + 1) → ℝ | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last m) < 1},
          f (fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (u j)) := by
  rw [pi_unitUniformMeasure_eq_restrict]
  let Δ : Set (Fin (m + 1) → ℝ) := {u | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last m) < 1}
  let C : Equiv.Perm (Fin (m + 1)) → Set (Fin (m + 1) → ℝ) :=
    fun τ ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ.symm) ⁻¹' Δ
  have hpc : ∀ (τ : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1) → ℝ),
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ.symm u = u ∘ τ := fun τ u ↦
    funext fun _ ↦ by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hC_mem : ∀ τ u, u ∈ C τ ↔ 0 < u (τ 0) ∧ StrictMono (u ∘ τ) ∧ u (τ (Fin.last m)) < 1 :=
    fun τ u ↦ by simp only [C, Δ, Set.mem_preimage, Set.mem_ofPred_eq, hpc, Function.comp_apply]
  have hC_m : ∀ τ, MeasurableSet (C τ) := fun τ ↦
    (measurableSet_openSimplex m 1).preimage
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ.symm).measurable
  have hsm_eq : ∀ {u : Fin (m + 1) → ℝ} {τ₁ τ₂ : Equiv.Perm (Fin (m + 1))},
      StrictMono (u ∘ τ₁) → StrictMono (u ∘ τ₂) → τ₁ = τ₂ := fun {u τ₁ τ₂} h1 h2 ↦
    Equiv.ext fun i ↦ by
      have hsm : StrictMono (τ₂.trans τ₁.symm) := fun a b hab ↦ by
        by_contra hle; push Not at hle
        exact (h1.monotone hle).not_gt (by simpa using h2 hab)
      simpa using congrArg τ₁ (Equiv.congr_fun (strictMono_perm_fin_eq_refl hsm) i).symm
  have hUnion_ae : (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
      ⋃ τ : Equiv.Perm (Fin (m + 1)), C τ := ae_eq_set.mpr
    ⟨measure_mono_null (show (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioo (0 : ℝ) 1) \
          (⋃ τ : Equiv.Perm (Fin (m + 1)), C τ) ⊆ {u | ¬ Function.Injective u} from
        fun u ⟨huI, huU⟩ hinj ↦ huU (Set.mem_iUnion.mpr ⟨Tuple.sort u,
          (hC_mem _ _).mpr ⟨(huI _ trivial).1, (Tuple.monotone_sort u).strictMono_of_injective
            (hinj.comp (Tuple.sort u).injective), (huI _ trivial).2⟩⟩))
      (volume_not_injective_eq_zero _),
      measure_mono_null (Set.sdiff_eq_empty.mpr (show (⋃ τ : Equiv.Perm (Fin (m + 1)), C τ) ⊆
          Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 from Set.iUnion_subset fun τ u hu j _ ↦ by
        obtain ⟨h0, hsm, h1⟩ := (hC_mem τ u).mp hu
        exact ⟨h0.trans_le (by simpa using hsm.monotone (Fin.zero_le (τ.symm j))),
          (show u j ≤ u (τ (Fin.last m)) by
            simpa using hsm.monotone (Fin.le_last (τ.symm j))).trans_lt
            h1⟩) ▸ Set.Subset.rfl) measure_empty⟩
  rw [Measure.restrict_congr_set hUnion_ae, lintegral_iUnion hC_m
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (hsm_eq ((hC_mem _ _).mp h1).2.1 ((hC_mem _ _).mp h2).2.1)]
  simp_rw [show ∀ τ : Equiv.Perm (Fin (m + 1)), ∫⁻ u in C τ, f (sortedUnitTimes u) =
      ∫⁻ u in Δ, f (fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (u j)) from fun τ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ.symm
    have hsort : ∀ u ∈ C τ, sortedUnitTimes u = fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (e u j) :=
      fun u hu ↦ by
        obtain ⟨_, hsm, _⟩ := (hC_mem τ u).mp hu
        have hteq : Tuple.sort u = τ := hsm_eq ((Tuple.monotone_sort u).strictMono_of_injective
          ((hsm.injective.of_comp_right τ.surjective).comp (Tuple.sort u).injective)) hsm
        funext j; simp only [sortedUnitTimes, hteq, e, hpc, Function.comp_apply]
    rw [← lintegral_indicator (hC_m τ), show (C τ).indicator (fun u ↦ f (sortedUnitTimes u)) =
      fun u ↦ Δ.indicator (fun v ↦ f (fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (v j))) (e u) from
      funext fun u ↦ by
        by_cases hu : u ∈ C τ
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show e u ∈ Δ from hu), hsort u hu]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show e u ∉ Δ from hu)],
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) τ.symm).lintegral_comp_emb
        e.measurableEmbedding, lintegral_indicator (measurableSet_openSimplex m 1)]]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma lintegral_excursionSkeletonDensity_simplex {m : ℕ}
    (ar : (Fin (m + 1) → ℝ) × (Fin m → ℝ)) :
    ∫⁻ u in {u : Fin (m + 1) → ℝ | 0 < u 0 ∧ StrictMono u ∧ u (Fin.last m) < 1},
      ENNReal.ofReal (excursionSkeletonDensity (Nat.succ_pos m) u ar.1 ar.2) =
      {p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) | ValidSkeleton p}.indicator (fun p ↦
        ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ m *
          levyHitDensity (2 * (∑ j, p.1 j - ∑ j, p.2 j)) 1)) ar := by
  rcases ar with ⟨a, r⟩
  by_cases hval : ValidSkeleton (a, r)
  · rw [Set.indicator_of_mem hval]
    let z : Fin (m + 2) → ℝ := fun i ↦ if h0 : i.val = 0 then a 0
      else if h1 : i.val < m + 1 then
        a ⟨i.val - 1, by omega⟩ + a ⟨i.val, by omega⟩ - 2 * r ⟨i.val - 1, by omega⟩
      else a (Fin.last m)
    have hz_mid : ∀ j : Fin m, z j.succ.castSucc = a j.castSucc + a j.succ - 2 * r j := fun j ↦ by
      dsimp only [z]; rw [dite_eq_right (by simp), dite_eq_left (by simp)]
      simp only [Fin.val_castSucc, Fin.val_succ, add_tsub_cancel_right]; rfl
    have hz_pos : ∀ i : Fin (m + 2), 0 < z i := fun i ↦ by
      dsimp only [z]; split_ifs with h0 h1
      · exact hval.1 0
      · have h := hval.2 ⟨i.val - 1, by omega⟩; dsimp only at h
        have hcs : (⟨i.val - 1, by omega⟩ : Fin m).castSucc = ⟨i.val - 1, by omega⟩ := rfl
        have hsc : (⟨i.val - 1, by omega⟩ : Fin m).succ = ⟨i.val, by omega⟩ :=
          Fin.ext (by dsimp [Fin.succ]; omega)
        linarith [hcs ▸ h.2.1, hsc ▸ h.2.2]
      · exact hval.1 (Fin.last m)
    have hz_sum : ∑ i, z i = 2 * (∑ j, a j - ∑ j, r j) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero, show z 0 = a 0 by simp [z],
        show z (Fin.last (m + 1)) = a (Fin.last m) by simp [z],
        show (∑ j : Fin m, z j.succ.castSucc) =
          (∑ j : Fin m, a j.castSucc) + (∑ j : Fin m, a j.succ) - 2 * ∑ j : Fin m, r j from by
            rw [Finset.sum_congr rfl fun j _ ↦ hz_mid j, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum]]
      linarith [Fin.sum_univ_succ (f := a), Fin.sum_univ_castSucc (f := a)]
    have hC_nn : 0 ≤ 2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ m := by positivity
    simp_rw [show ∀ u : Fin (m + 1) → ℝ,
        ENNReal.ofReal (excursionSkeletonDensity (Nat.succ_pos m) u a r) =
        ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ m) *
          ENNReal.ofReal (levySimplexProd m 1 z u) from fun u ↦ by
      rw [excursionSkeletonDensity_def]; split_ifs with hcond
      · rw [← ENNReal.ofReal_mul hC_nn]; congr 1
        dsimp only [levySimplexProd]
        rw [show z 0 = a 0 by simp [z], show z (Fin.last (m + 1)) = a (Fin.last m) by simp [z],
          show (∏ j : Fin (m.succ - 1), levyHitDensity
              (a ⟨j.val, by omega⟩ + a ⟨j.val + 1, by omega⟩ - 2 * r j)
              (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) =
              ∏ j : Fin m, levyHitDensity (z j.succ.castSucc) (u j.succ - u j.castSucc) from
            Finset.prod_congr rfl fun j _ ↦ by rw [hz_mid]; rfl,
          show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 from rfl,
          show (⟨m.succ - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext rfl,
          show (2 : ℝ) ^ (m.succ - 1) = (2 : ℝ) ^ m from rfl]; ring
      · exact absurd hval hcond]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    dsimp only [levySimplexProd]
    rw [lintegral_levyHitDensity_simplex m zero_lt_one z hz_pos, hz_sum, ← ENNReal.ofReal_mul hC_nn]
  · rw [Set.indicator_of_notMem hval]
    exact (lintegral_congr fun u ↦ by
      rw [excursionSkeletonDensity_def]; split_ifs with hcond
      exacts [absurd hcond hval, ENNReal.ofReal_zero]).trans lintegral_zero

private lemma measurable_excursionSkeletonDensity_uncurry (m : ℕ) :
    Measurable (fun p : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦
      excursionSkeletonDensity (Nat.succ_pos m) p.1 p.2.1 p.2.2) := by
  classical
  simp_rw [excursionSkeletonDensity_def]
  let ma : ∀ j : Fin (m + 1),
      Measurable (fun p : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦ p.2.1 j) :=
    fun j ↦ (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  let mr : ∀ j : Fin m,
      Measurable (fun p : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦ p.2.2 j) :=
    fun j ↦ (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  let mu : ∀ j : Fin (m + 1),
      Measurable (fun p : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦ p.1 j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hcond : MeasurableSet {p : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) |
      (∀ j : Fin m.succ, 0 < p.2.1 j) ∧ ∀ j : Fin (m.succ - 1),
        0 < p.2.2 j ∧ p.2.2 j < p.2.1 ⟨j.val, by omega⟩ ∧
          p.2.2 j < p.2.1 ⟨j.val + 1, by omega⟩} := by
    convert (MeasurableSet.iInter fun j ↦ measurableSet_lt (measurable_const (a :=
      (0 : ℝ))) (ma j)).inter
      (MeasurableSet.iInter fun j ↦ ((measurableSet_lt (measurable_const (a :=
        (0 : ℝ))) (mr j)).inter
        (measurableSet_lt (mr j) (ma ⟨j.val, by omega⟩))).inter
        (measurableSet_lt (mr j) (ma ⟨j.val + 1, by omega⟩))) using 1
    ext; simp [and_assoc]
  exact Measurable.ite hcond
    ((((measurable_const.mul (measurable_levyHitDensity_uncurry.comp ((ma _).prodMk (mu _)))).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦ measurable_levyHitDensity_uncurry.comp
        ((((ma ⟨j.val, by omega⟩).add (ma ⟨j.val + 1, by omega⟩)).sub
          (measurable_const.mul (mr j))).prodMk ((mu ⟨j.val + 1, by omega⟩).sub
            (mu ⟨j.val, by omega⟩))))).mul
      (measurable_levyHitDensity_uncurry.comp
        ((ma _).prodMk (measurable_const.sub (mu _)))))) measurable_const

private lemma lintegral_skeleton_tree_eq (s : BinaryTree Unit) :
    (∫⁻ ar in {ar : (Fin (s.numNodes + 1) → ℝ) × (Fin s.numNodes → ℝ) | cartesianTree ar.2 = s},
      {p : (Fin (s.numNodes + 1) → ℝ) × (Fin s.numNodes → ℝ) | ValidSkeleton p}.indicator (fun p ↦
        ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ s.numNodes *
          levyHitDensity (2 * (∑ j, p.1 j - ∑ j, p.2 j)) 1)) ar) =
    ∫⁻ ℓ in {ℓ : Fin (2 * s.numNodes + 1) → ℝ | ∀ i, 0 < ℓ i},
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ s.numNodes *
        levyHitDensity (2 * ∑ i, ℓ i) 1) := by
  let g : (Fin (s.numNodes + 1) → ℝ) × (Fin s.numNodes → ℝ) → ℝ≥0∞ := fun ar ↦
    ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ s.numNodes *
      levyHitDensity (2 * (∑ j, ar.1 j - ∑ j, ar.2 j)) 1)
  let A : Set ((Fin (s.numNodes + 1) → ℝ) × (Fin s.numNodes → ℝ)) :=
    {ar | ValidSkeleton ar ∧ cartesianTree ar.2 = s}
  let P : Set (Fin (2 * s.numNodes + 1) → ℝ) := {ℓ | ∀ i, 0 < ℓ i}
  have hP_m : MeasurableSet P := by
    rw [show P = ⋂ i : Fin (2 * s.numNodes + 1), {ℓ | 0 < ℓ i} from by ext; simp [P]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  obtain ⟨e, he, hmp⟩ := exists_treeHeights_equiv s
  have hset : A =ᵐ[volume] (e '' P) := ae_eq_set.mpr
    ⟨measure_mono_null (show A \ (e '' P) ⊆
          Prod.snd ⁻¹' {r : Fin s.numNodes → ℝ | ¬ Function.Injective r} from
        fun ar ⟨⟨hval, hct⟩, hnot⟩ hinj ↦ by
          obtain ⟨ℓ, hℓ, heq⟩ := exists_pos_treeHeights_eq s hval hinj hct
          exact hnot ⟨ℓ, hℓ, (he ℓ).trans heq⟩)
      (volume_prod_not_injective_eq_zero _ _),
      measure_mono_null (Set.sdiff_eq_empty.mpr (show (e '' P) ⊆ A from by
        rintro _ ⟨ℓ, hℓ, rfl⟩; rw [he ℓ]; exact treeHeights_mem_valid_of_pos s hℓ) ▸ Set.Subset.rfl)
        measure_empty⟩
  have hEq_ind : (∫⁻ ar in {ar | cartesianTree ar.2 = s},
        {p | ValidSkeleton p}.indicator g ar) = ∫⁻ ar, A.indicator g ar := by
    change (∫⁻ ar in Prod.snd ⁻¹' {r | cartesianTree r = s}, {p | ValidSkeleton p}.indicator g ar) =
      _
    rw [← lintegral_indicator ((measurableSet_cartesianTree_eq s).preimage measurable_snd)]
    exact lintegral_congr fun ar ↦ by
      by_cases h1 : cartesianTree ar.2 = s <;> by_cases h2 : ValidSkeleton ar <;> simp [A, h1, h2]
  have hA_ae : A.indicator g =ᵐ[volume] (e '' P).indicator g :=
    hset.mono fun ar har ↦ by
      by_cases h : ar ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (har.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' ↦ h (har.mpr h')]
  rw [hEq_ind, lintegral_congr_ae hA_ae, ← hmp.lintegral_comp_emb e.measurableEmbedding,
    show (fun ℓ ↦ (e '' P).indicator g (e ℓ)) =
      P.indicator (fun ℓ ↦ ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ s.numNodes *
        levyHitDensity (2 * ∑ i, ℓ i) 1)) from funext fun ℓ ↦ by
      by_cases hℓ : ℓ ∈ P
      · rw [Set.indicator_of_mem (⟨ℓ, hℓ, rfl⟩ : e ℓ ∈ e '' P), Set.indicator_of_mem hℓ, he ℓ]
        simp only [g, treeHeights_sum_eq]
      · rw [Set.indicator_of_notMem fun h ↦
          hℓ (by obtain ⟨_, hℓ', heq⟩ := h; exact e.injective heq ▸ hℓ'),
          Set.indicator_of_notMem hℓ],
    lintegral_indicator hP_m]

private lemma measure_cartesianTree_intervalMins_eq_lintegral {m : ℕ} (s : BinaryTree Unit)
    {u : Fin (m + 1) → ℝ} (hu0 : 0 < u 0) (husm : StrictMono u) (hu1 : u (Fin.last m) < 1) :
    stdBrownianExcursionMeasure.toMeasure
      {e | cartesianTree (intervalMins (Nat.succ_pos m) e
        (fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (u j))) = s} =
      ∫⁻ ar in {ar : (Fin (m + 1) → ℝ) × (Fin m → ℝ) | cartesianTree ar.2 = s},
        ENNReal.ofReal (excursionSkeletonDensity (Nat.succ_pos m) u ar.1 ar.2) := by
  let uI : Fin (m + 1) → unitInterval := fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (u j)
  have huI_coe : ∀ j, (uI j : ℝ) = u j := fun j ↦ congrArg Subtype.val
    (Set.projIcc_of_mem zero_le_one ⟨(hu0.trans_le (husm.monotone (Fin.zero_le j))).le,
      ((husm.monotone (Fin.le_last j)).trans_lt hu1).le⟩)
  have hu_sm : StrictMono uI := fun i j hij ↦ by
    change (uI i : ℝ) < (uI j : ℝ); rw [huI_coe, huI_coe]; exact husm hij
  have hT_m : MeasurableSet
      {ar : (Fin (m + 1) → ℝ) × (Fin (m.succ - 1) → ℝ) | cartesianTree ar.2 = s} :=
    (measurableSet_cartesianTree_eq s).preimage measurable_snd
  have hmeas := congrArg (fun ν : Measure _ ↦ ν
      {ar : (Fin (m + 1) → ℝ) × (Fin (m.succ - 1) → ℝ) | cartesianTree ar.2 = s})
    (map_eval_intervalMin_stdBrownianExcursionMeasure (Nat.succ_pos m)
      (by rw [huI_coe]; exact hu0) hu_sm (by rw [huI_coe]; exact hu1))
  rw [Measure.map_apply (measurable_eval_intervalMins hu_sm) hT_m,
    withDensity_apply _ hT_m] at hmeas
  have hpre : (fun e : C(unitInterval, ℝ) ↦ (fun j ↦ e (uI j), fun j : Fin (m.succ - 1) ↦
      sInf (e '' Set.Icc (uI ⟨j.val, by omega⟩) (uI ⟨j.val + 1, by omega⟩)))) ⁻¹'
      {ar | cartesianTree ar.2 = s} = {e | cartesianTree (intervalMins (Nat.succ_pos m) e uI) =
        s} := by
    ext e; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact Iff.of_eq (congrArg (fun r ↦ cartesianTree r = s) (funext fun j ↦ by
      have hle := hu_sm.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j.val) :
        (⟨j.val, by omega⟩ : Fin (m + 1)) ≤ ⟨j.val + 1, by omega⟩)
      simp only [intervalMins, min_eq_left hle, max_eq_right hle]))
  rwa [hpre, show (fun j : Fin (m + 1) ↦ (uI j : ℝ)) = u from funext huI_coe] at hmeas

/-- **Uniform Catalan law of the Brownian excursion Cartesian skeleton**: for every `k ≥ 1` and
every binary tree `t` with `k - 1` internal nodes, the Cartesian tree of the adjacent interval
minima of `stdBrownianExcursionMeasure` between `k` i.i.d. uniform sample times in `(0, 1)` equals
`t` with probability `(catalan (k - 1))⁻¹`. -/
theorem uniform_cartesianTree_stdBrownianExcursionMeasure {k : ℕ} (hk : 0 < k)
    (t : BinaryTree Unit) (ht : t.numNodes = k - 1) :
    ((Measure.pi fun _ : Fin k ↦ unitUniformMeasure).prod stdBrownianExcursionMeasure.toMeasure)
      {ue | cartesianTree (intervalMins hk ue.2 (sortedUnitTimes ue.1)) = t} =
      (catalan (k - 1) : ℝ≥0∞)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.add_one_sub_one] at ht ⊢
  let μU : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure
  let μE : Measure C(unitInterval, ℝ) := stdBrownianExcursionMeasure.toMeasure
  let I : ℝ≥0∞ := ((m + 1).factorial : ℝ≥0∞) *
    ∫⁻ ℓ in {ℓ : Fin (2 * m + 1) → ℝ | ∀ i, 0 < ℓ i},
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ m *
        levyHitDensity (2 * ∑ i, ℓ i) 1)
  have hm_im : Measurable (fun ue : (Fin (m + 1) → ℝ) × C(unitInterval, ℝ) ↦
      intervalMins (Nat.succ_pos m) ue.2 (sortedUnitTimes ue.1)) :=
    (measurable_intervalMins (Nat.succ_pos m)).comp
      (((measurable_sortedUnitTimes (m + 1)).comp measurable_fst).prodMk measurable_snd)
  have hconst : ∀ s : BinaryTree Unit, s.numNodes = m →
      (μU.prod μE) {ue | cartesianTree (intervalMins (Nat.succ_pos m) ue.2
        (sortedUnitTimes ue.1)) = s} = I := fun s hs ↦ by
    rw [Measure.prod_apply (show MeasurableSet {ue : (Fin (m + 1) → ℝ) × C(unitInterval, ℝ) |
        cartesianTree (intervalMins (Nat.succ_pos m) ue.2 (sortedUnitTimes ue.1)) = s} from
      (measurableSet_cartesianTree_eq s).preimage hm_im)]
    change ∫⁻ u, μE {e | cartesianTree (intervalMins (Nat.succ_pos m) e (sortedUnitTimes u)) = s}
      ∂μU = I
    rw [lintegral_comp_sortedUnitTimes (fun v ↦
      μE {e | cartesianTree (intervalMins (Nat.succ_pos m) e v) = s})]
    congr 1
    rw [setLIntegral_congr_fun (measurableSet_openSimplex m 1)
      (fun u hu ↦ measure_cartesianTree_intervalMins_eq_lintegral s hu.1 hu.2.1 hu.2.2),
      lintegral_lintegral_swap (f := fun (x : Fin (m + 1) → ℝ)
          (ar : (Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦
            ENNReal.ofReal (excursionSkeletonDensity (Nat.succ_pos m) x ar.1 ar.2))
        (ENNReal.measurable_ofReal.comp
          (measurable_excursionSkeletonDensity_uncurry m)).aemeasurable]
    simp_rw [lintegral_excursionSkeletonDensity_simplex]
    subst hs; exact lintegral_skeleton_tree_eq s
  have hsum : ∑ s ∈ BinaryTree.treesOfNumNodesEq m,
      (μU.prod μE) {ue | cartesianTree (intervalMins (Nat.succ_pos m) ue.2
        (sortedUnitTimes ue.1)) = s} = 1 := by
    rw [← measure_biUnion_finset (f := fun s ↦ {ue : (Fin (m + 1) → ℝ) × C(unitInterval, ℝ) |
        cartesianTree (intervalMins (Nat.succ_pos m) ue.2 (sortedUnitTimes ue.1)) = s})
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ (h1 : _ = _) (h2 : _ =
        _) ↦ hne (h1.symm.trans h2))
      (fun s _ ↦ (measurableSet_cartesianTree_eq s).preimage hm_im),
      show (⋃ s ∈ BinaryTree.treesOfNumNodesEq m,
        {ue : (Fin (m + 1) → ℝ) × C(unitInterval, ℝ) |
          cartesianTree (intervalMins (Nat.succ_pos m) ue.2 (sortedUnitTimes ue.1)) = s}) =
        Set.univ from Set.eq_univ_of_forall fun _ ↦ Set.mem_biUnion
          (BinaryTree.mem_treesOfNumNodesEq.mpr (cartesianTree_numNodes _)) rfl, measure_univ]
  have hsum_eq : (catalan m : ℝ≥0∞) * I = 1 := by
    rw [← hsum, Finset.sum_congr rfl fun s hs ↦ hconst s (BinaryTree.mem_treesOfNumNodesEq.mp hs),
      Finset.sum_const, nsmul_eq_mul, BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  have hcat_ne0 : (catalan m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by
    rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    exact (Finset.card_pos.mpr ⟨t, BinaryTree.mem_treesOfNumNodesEq.mpr ht⟩).ne')
  rw [hconst t ht, ← mul_one (catalan m : ℝ≥0∞)⁻¹, ← hsum_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel hcat_ne0 (ENNReal.natCast_ne_top _), one_mul]

end PaperLib.ProbabilityTheory
