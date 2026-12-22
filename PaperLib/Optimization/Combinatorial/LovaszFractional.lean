module

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Choquet Layer-Cake Representation, Symmetric Volume Medians, and Fractional Lovász Minimization

This module develops the analytical and fractional-optimization theory of the Lovász extension on
finite ground sets:

* **Ascending step formula and Choquet layer-cake integral**: for normalized `f : Finset E → K`
  (`f ∅ = 0`) and any nondecreasing enumeration `σ : Fin (d + 1) ≃ E` of `x`, `lovaszExtension f x`
  expands into nonnegative adjacent differences against strict upper-level sets
  (`lovaszExtension_eq_sum_asc_step`), yielding the Choquet layer-cake interval integral
  representation over `ℝ` (`intervalIntegrable_filter_lt`, `lovaszExtension_eq_intervalIntegral`,
  `lovaszExtension_eq_intervalIntegral_of_bounds`,
  `lovaszExtension_eq_intervalIntegral_of_nonneg`).
* **Signed indicators, order bounds, and strict positivity**: evaluation on `{-1, +1}`-indicators
  (`lovaszExtension_signedIndicator`, `lovaszExtension_signedIndicator_of_map_empty_of_map_univ`),
  evenness for complement-symmetric set functions (`lovaszExtension_neg_of_compl_symm`), pointwise
  monotonicity and nonnegativity (`lovaszExtension_mono_of_nonneg`,
  `lovaszExtension_mono_of_map_empty`, `lovaszExtension_nonneg_of_nonneg`), the pointwise-minimum
  upper bound (`lovaszExtension_min_le`, `lovaszExtension_min_le_of_nonneg`) with `{0, 1}`-indicator
  agreement (`min_lovaszExtension_indicator_of_map_empty`), and strict positivity on nonconstant
  vectors (`lovaszExtension_pos_iff_exists_ne`, `lovaszExtension_eq_zero_iff_forall_eq`).
* **Exact fractional Lovász minimization and majorant principle**: on `[Fintype E] [Nontrivial E]`,
  continuous Rayleigh-quotient minimization `H x / lovaszExtension g x` over nonconstant `x : E → ℝ`
  attains the exact discrete minimum `min_{∅ ⊂ S ⊂ E} f S / g S` for any majorant `H ≥ f̂` tight
  along discrete test vectors (`isLeast_majorant_div_lovaszExtension`,
  `sInf_majorant_div_lovaszExtension_eq`), specializing to `H = lovaszExtension f`
  (`isLeast_lovaszExtension_div`, `sInf_lovaszExtension_div_eq`), `{0, 1}`-indicator-tight and
  `{-1, +1}`-indicator-tight majorants, and pointwise minima `min (f₁ S) (f₂ S)`
  (`isLeast_min_lovaszExtension_div`, `sInf_min_lovaszExtension_div_eq_sInf_div`,
  `sInf_min_lovaszExtension_div_eq_sInf_lovaszExtension_div`).
* **Symmetric modular volume medians and directed graph cuts**: for `volMin d S = min (d S) (d Sᶜ)`
  with `d ≥ 0`, `lovaszExtension (volMin d) x` equals `inf_{c ∈ ℝ} ∑ e, d e * |x e - c|` attained at
  a coordinate `x e₀` (`exists_isLeast_sum_mul_abs_sub`, `lovaszExtension_volMin_eq_sInf`), implying
  convexity and submodularity (`convexOn_lovaszExtension_volMin`, `isSubmodular_volMin`); for any
  `W : E → E → ℝ`, the directed cut extension equals `∑ i, ∑ j, W i j * max 0 (x i - x j)`
  (`lovaszExtension_directedCut_eq_sum_max`, `lovaszExtension_directedCut_eq_sum_abs`,
  `lovaszExtension_cut_of_symm`, `isSubmodular_directedCut`).
* **Strictness and sharpness examples**: explicit `Fin 2` and `Fin 3` examples showing
  strict `<` in `lovaszExtension_min_le` with equal fractional minima, necessity of
  `g Finset.univ = h Finset.univ` on signed vectors, and weighted median evaluation.

## Main declarations

* `lovaszExtension_eq_sum_asc_step`, `intervalIntegrable_filter_lt`,
  `lovaszExtension_eq_intervalIntegral`, `lovaszExtension_eq_intervalIntegral_of_bounds`,
  `lovaszExtension_eq_intervalIntegral_of_nonneg`.
* `lovaszExtension_signedIndicator`, `lovaszExtension_signedIndicator_of_map_empty_of_map_univ`,
  `lovaszExtension_neg_of_compl_symm`, `lovaszExtension_mono_of_nonneg`,
  `lovaszExtension_mono_of_map_empty`, `lovaszExtension_nonneg_of_nonneg`, `lovaszExtension_min_le`,
  `lovaszExtension_min_le_of_nonneg`, `min_lovaszExtension_indicator_of_map_empty`,
  `lovaszExtension_pos_iff_exists_ne`, `lovaszExtension_eq_zero_iff_forall_eq`.
* `nonempty_setOf_finset_nonempty_ne_univ`, `nonempty_setOf_exists_ne`,
  `exists_isLeast_div_properNonempty`, `exists_div_le_lovaszExtension_div`,
  `isLeast_majorant_div_lovaszExtension`, `sInf_majorant_div_lovaszExtension_eq`,
  `isLeast_majorant_div_lovaszExtension_of_indicator`,
  `sInf_majorant_div_lovaszExtension_eq_of_indicator`,
  `isLeast_majorant_div_lovaszExtension_of_signedIndicator`,
  `sInf_majorant_div_lovaszExtension_eq_of_signedIndicator`,
  `sInf_majorant_div_lovaszExtension_eq_of_compl_symm`, `isLeast_lovaszExtension_div`,
  `sInf_lovaszExtension_div_eq`, `sInf_lovaszExtension_div_nonneg`,
  `isLeast_min_lovaszExtension_div`, `sInf_min_lovaszExtension_div_eq_sInf_div`,
  `sInf_min_lovaszExtension_div_eq_sInf_lovaszExtension_div`.
* `volMin`, `volMin_def`, `volMin_apply`, `exists_isLeast_sum_mul_abs_sub`,
  `lovaszExtension_volMin_eq_sInf`, `convexOn_lovaszExtension_volMin`, `isSubmodular_volMin`,
  `lovaszExtension_directedCut_eq_sum_max`, `lovaszExtension_directedCut_eq_sum_abs`,
  `lovaszExtension_cut_of_symm`, `convexOn_lovaszExtension_directedCut`, `isSubmodular_directedCut`.
* `exists_lovaszExtension_min_lt_and_sInf_eq_fin_three`,
  `exists_gt_min_lovaszExtension_of_map_univ_ne_fin_two`, `exists_volMin_median_eval_fin_three`.

## References

* Sihong Shao, Chuan Yang, Xinyang Ye, *Conductance Estimation in Digraphs: Submodular
  Transformation, Lovász Extension and Dinkelbach Iteration*, arXiv:2506.23131 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Optimization

private lemma exists_fin_succ_equiv_monotone {E α : Type*} [Finite E] [Nonempty E] [LinearOrder α]
    (x : E → α) :
    ∃ (d : ℕ) (σ : Fin (d + 1) ≃ E), Monotone (x ∘ σ) := by
  let _ := Fintype.ofFinite E
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := E))
  obtain ⟨σ₀, hxσ₀⟩ := exists_equiv_monotone x
  exact ⟨d, (finCongr hd.symm).trans σ₀, fun i j hij ↦ hxσ₀ (Fin.le_iff_val_le_val.mpr hij)⟩

private lemma exists_notMem_of_ne_univ {E : Type*} [Fintype E] {S : Finset E}
    (hS : S ≠ Finset.univ) : ∃ e : E, e ∉ S := by
  by_contra hall; push Not at hall; exact hS (Finset.eq_univ_iff_forall.mpr hall)

private lemma filter_lt_eq_compl_chainPrefix {E α : Type*} [Fintype E] [DecidableEq E]
    [LinearOrder α] {d : ℕ} {σ : Fin (d + 1) ≃ E} {x : E → α} (hxσ : Monotone (x ∘ σ)) {i : Fin d}
    (hlt : x (σ i.castSucc) < x (σ i.succ)) :
    (Finset.univ.filter fun e ↦ x (σ i.castSucc) < x e) = (chainPrefix σ i.castSucc.succ)ᶜ := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, mem_chainPrefix_iff,
    Fin.val_succ, Fin.val_castSucc, not_lt]
  refine ⟨fun hxe ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hnot
    have hk : σ.symm e ≤ i.castSucc :=
      Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hnot))
    exact hxe.not_ge (by simpa using hxσ hk)
  · have hk : i.succ ≤ σ.symm e := Fin.le_iff_val_le_val.mpr hle
    exact hlt.trans_le (by simpa using hxσ hk)

/-! ### Ascending step formula and Choquet layer-cake interval integral -/

section AscStepAndChoquet
variable {E : Type*} [Fintype E]

/-- **Ascending-enumeration step-difference formula**: for normalized `f : Finset E → K`
(`f ∅ = 0`) and any nondecreasing enumeration `σ : Fin (d + 1) ≃ E` of `x : E → K`,
`lovaszExtension f x` expands into adjacent differences weighted by strict upper-level sets plus
`f Finset.univ * x (σ 0)`. -/
theorem lovaszExtension_eq_sum_asc_step {K : Type*} [CommRing K] [LinearOrder K]
    {f : Finset E → K} (hf0 : f ∅ = 0) {x : E → K} {d : ℕ} {σ : Fin (d + 1) ≃ E}
    (hxσ : Monotone (x ∘ σ)) :
    lovaszExtension f x =
      ∑ i : Fin d, (x (σ i.succ) - x (σ i.castSucc)) *
        f (Finset.univ.filter fun e ↦ x (σ i.castSucc) < x e) +
      f Finset.univ * x (σ 0) := by
  classical
  let τ : Fin (d + 1) ≃ E := Fin.revPerm.trans σ
  have hxτ : Antitone (x ∘ τ) := fun i j hij ↦ hxσ (Fin.rev_le_rev.mpr hij)
  rw [lovaszExtension_eq_sum_greedyVec f hxτ,
    sum_mul_eq_sum_sub_mul_chainPrefix τ x (greedyVec f τ),
    sum_greedyVec_univ_of_map_empty hf0 τ, ← Equiv.sum_comp Fin.revPerm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_greedyVec_chainPrefix_of_map_empty hf0 τ]
    have hcs : τ (Fin.revPerm i).castSucc = σ i.succ := by simp [τ, Fin.rev_castSucc]
    have hsu : τ (Fin.revPerm i).succ = σ i.castSucc := by simp [τ, Fin.rev_succ]
    rw [hcs, hsu]
    by_cases heq : x (σ i.castSucc) = x (σ i.succ)
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have hlt : x (σ i.castSucc) < x (σ i.succ) :=
        lt_of_le_of_ne (hxσ (Fin.castSucc_le_succ i)) heq
      congr 1; apply congrArg f
      rw [filter_lt_eq_compl_chainPrefix hxσ hlt]
      ext e
      simp only [mem_chainPrefix_iff, Finset.mem_compl, Fin.val_succ, Fin.val_castSucc,
        Fin.revPerm_apply]
      have hsymm : τ.symm e = (σ.symm e).rev := rfl
      rw [hsymm, Fin.val_rev, Fin.val_rev]
      have := (σ.symm e).isLt; have := i.isLt; omega
  · have hlast : τ (Fin.last d) = σ 0 := by simp [τ]
    rw [hlast, mul_comm]

/-- For any finite ground type `E`, set function `f : Finset E → ℝ`, vector `x : E → ℝ`, and
endpoints `a b : ℝ`, the strict upper-level integrand `t ↦ f {e | t < x e}` is interval integrable
with respect to Lebesgue measure on `a..b`. -/
theorem intervalIntegrable_filter_lt (f : Finset E → ℝ) (x : E → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ f (Finset.univ.filter fun e ↦ t < x e))
      MeasureTheory.volume a b := by
  classical
  let piece : Finset E → ℝ → ℝ := fun S ↦
    Set.indicator ((⋂ e ∈ S, Set.Iio (x e)) ∩ (⋂ e ∈ Sᶜ, Set.Ici (x e))) (fun _ ↦ f S)
  have hpiece : ∀ S : Finset E, IntervalIntegrable (piece S) MeasureTheory.volume a b := fun S ↦ by
    have hmeas : MeasurableSet ((⋂ e ∈ S, Set.Iio (x e)) ∩ (⋂ e ∈ Sᶜ, Set.Ici (x e))) :=
      (Finset.measurableSet_biInter S fun _ _ ↦ measurableSet_Iio).inter
        (Finset.measurableSet_biInter Sᶜ fun _ _ ↦ measurableSet_Ici)
    have hc : IntervalIntegrable (fun _ : ℝ ↦ f S) MeasureTheory.volume a b :=
      intervalIntegrable_const
    exact ⟨hc.1.indicator hmeas, hc.2.indicator hmeas⟩
  have hsum : IntervalIntegrable (∑ S ∈ (Finset.univ : Finset (Finset E)), piece S)
      MeasureTheory.volume a b :=
    IntervalIntegrable.sum (ε := ℝ) (Finset.univ : Finset (Finset E)) (f := piece)
      fun S _ ↦ hpiece S
  refine hsum.congr fun t _ ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single (Finset.univ.filter fun e ↦ t < x e)]
  · dsimp only [piece]
    rw [Set.indicator_of_mem]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, not_lt, Set.mem_Iio, Set.mem_Ici]
    exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  · intro S _ hne
    dsimp only [piece]
    rw [Set.indicator_of_notMem]
    intro hmem
    refine hne (Finset.ext fun e ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl, Set.mem_Iio,
      Set.mem_Ici] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmem.1 e, fun htx ↦ by by_contra heS; exact htx.not_ge (hmem.2 e heS)⟩
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Choquet layer-cake interval integral representation**: on `[Nonempty E]`, for normalized
`f : Finset E → ℝ` (`f ∅ = 0`) and `x : E → ℝ`, `lovaszExtension f x` equals the interval integral
of `t ↦ f {e | t < x e}` from `min_e x e` to `max_e x e` plus `f Finset.univ * min_e x e`. -/
theorem lovaszExtension_eq_intervalIntegral [Nonempty E] {f : Finset E → ℝ} (hf0 : f ∅ = 0)
    (x : E → ℝ) :
    lovaszExtension f x =
      (∫ t in (Finset.univ.inf' Finset.univ_nonempty x)..(Finset.univ.sup' Finset.univ_nonempty x),
        f (Finset.univ.filter fun e ↦ t < x e)) +
      f Finset.univ * Finset.univ.inf' Finset.univ_nonempty x := by
  obtain ⟨d, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x (σ 0) :=
    le_antisymm (Finset.inf'_le x (Finset.mem_univ _))
      (Finset.le_inf' Finset.univ_nonempty x fun e _ ↦ by simpa using hxσ (Fin.zero_le (σ.symm e)))
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x (σ (Fin.last d)) :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty x fun e _ ↦
        by simpa using hxσ (Fin.le_last (σ.symm e)))
      (Finset.le_sup' x (Finset.mem_univ _))
  rw [lovaszExtension_eq_sum_asc_step hf0 hxσ, hinf, hsup]
  congr 1
  let a : ℕ → ℝ := fun k ↦ if hk : k < d + 1 then x (σ ⟨k, hk⟩) else 0
  have ha0 : a 0 = x (σ 0) := by simp [a]
  have had : a d = x (σ (Fin.last d)) := by simp [a]; rfl
  rw [← ha0, ← had, ← intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
    intervalIntegrable_filter_lt f x (a k) (a (k + 1)), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hak : a i.val = x (σ i.castSucc) := by simp [a]; rfl
  have hak1 : a (i.val + 1) = x (σ i.succ) := by simp [a]; rfl
  have hle : x (σ i.castSucc) ≤ x (σ i.succ) := hxσ (Fin.castSucc_le_succ i)
  rw [hak, hak1]
  symm
  rw [intervalIntegral.integral_congr_Ioo_of_le hle fun t ht ↦ ?_,
    intervalIntegral.integral_const, smul_eq_mul]
  refine congrArg f (Finset.ext fun e ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨ht.1.trans, fun hxlt ↦ ht.2.trans_le ?_⟩
  have hk : i.succ ≤ σ.symm e := by
    by_contra hnot
    have hle' : σ.symm e ≤ i.castSucc :=
      Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hnot))
    exact hxlt.not_ge (by simpa using hxσ hle')
  simpa using hxσ hk

/-- **Outer-interval Choquet layer-cake representation**: for normalized `f : Finset E → ℝ`
(`f ∅ = 0`), `x : E → ℝ`, and `a ≤ b` bounding `a ≤ x e ≤ b`,
`lovaszExtension f x = (∫ t in a..b, f {e | t < x e}) + f Finset.univ * a`. -/
theorem lovaszExtension_eq_intervalIntegral_of_bounds {f : Finset E → ℝ} (hf0 : f ∅ = 0)
    {x : E → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : ∀ e, a ≤ x e) (hb : ∀ e, x e ≤ b) :
    lovaszExtension f x =
      (∫ t in a..b, f (Finset.univ.filter fun e ↦ t < x e)) + f Finset.univ * a := by
  by_cases hE : Nonempty E
  · let lo := Finset.univ.inf' Finset.univ_nonempty x
    let hi := Finset.univ.sup' Finset.univ_nonempty x
    have halo : a ≤ lo := Finset.le_inf' Finset.univ_nonempty x fun e _ ↦ ha e
    have hhib : hi ≤ b := Finset.sup'_le Finset.univ_nonempty x fun e _ ↦ hb e
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_filter_lt f x a lo) (intervalIntegrable_filter_lt f x lo hi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_filter_lt f x a lo).trans (intervalIntegrable_filter_lt f x lo hi))
      (intervalIntegrable_filter_lt f x hi b)
    have hleft : ∫ t in a..lo, f (Finset.univ.filter fun e ↦ t < x e) =
        (lo - a) * f Finset.univ := by
      rw [intervalIntegral.integral_congr_Ioo_of_le halo fun t ht ↦ ?_,
        intervalIntegral.integral_const, smul_eq_mul]
      rw [Finset.filter_true_of_mem fun e _ ↦ ht.2.trans_le (Finset.inf'_le x (Finset.mem_univ e))]
    have hright : ∫ t in hi..b, f (Finset.univ.filter fun e ↦ t < x e) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hhib fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Finset.filter_false_of_mem fun e _ ↦
        (ht.1.trans_le' (Finset.le_sup' x (Finset.mem_univ e))).not_gt, hf0]
    rw [← h2, ← h1, hleft, hright, add_zero, lovaszExtension_eq_intervalIntegral hf0 x]
    dsimp only [lo, hi]; ring
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [Subsingleton.elim x 0, lovaszExtension_zero,
      Subsingleton.elim (Finset.univ : Finset E) ∅, hf0, zero_mul, add_zero]
    symm
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (0 : ℝ)) hab
      fun _ _ ↦ by simp [hf0], intervalIntegral.integral_zero]

/-- **Nonnegative Choquet layer-cake formula**: on `[Nonempty E]`, for normalized `f` (`f ∅ = 0`)
and nonnegative `x : E → ℝ` (`∀ e, 0 ≤ x e`), `lovaszExtension f x` is the pure layer-cake integral
`∫ t in 0..(sup' univ x), f {e | t < x e}`. -/
theorem lovaszExtension_eq_intervalIntegral_of_nonneg [Nonempty E] {f : Finset E → ℝ}
    (hf0 : f ∅ = 0) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    lovaszExtension f x =
      ∫ t in (0 : ℝ)..(Finset.univ.sup' Finset.univ_nonempty x),
        f (Finset.univ.filter fun e ↦ t < x e) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty x :=
    (hx e₀).trans (Finset.le_sup' x (Finset.mem_univ e₀))
  rw [lovaszExtension_eq_intervalIntegral_of_bounds hf0 hsup hx
    (fun e ↦ Finset.le_sup' x (Finset.mem_univ e)), mul_zero, add_zero]

end AscStepAndChoquet

/-! ### Signed indicators, order bounds, pointwise minima, and strict positivity -/

section OrderAndPositivity
variable {E K : Type*} [Fintype E] [CommRing K] [LinearOrder K]

/-- Evaluating `lovaszExtension f` at the `{-1, +1}`-signed indicator of `S` yields
`2 * (f S - f ∅) - (f Finset.univ - f ∅)`. -/
theorem lovaszExtension_signedIndicator [DecidableEq E] [IsOrderedRing K] (f : Finset E → K)
    (S : Finset E) :
    lovaszExtension f (fun e ↦ if e ∈ S then (1 : K) else -1) =
      2 * (f S - f ∅) - (f Finset.univ - f ∅) := by
  have hvec : (fun e ↦ if e ∈ S then (1 : K) else -1) =
      fun e ↦ ((2 : K) • fun d ↦ if d ∈ S then (1 : K) else 0) e + (-1) := by
    ext e; by_cases he : e ∈ S <;> simp [he]; ring
  have h2 : (0 : K) ≤ 2 := zero_le_two
  rw [hvec, lovaszExtension_add_const, lovaszExtension_smul_nonneg f h2, lovaszExtension_indicator]
  ring

/-- When `f ∅ = 0` and `f Finset.univ = 0`, evaluating `lovaszExtension f` at the `{-1, +1}`-signed
indicator of `S` recovers `2 * f S`. -/
theorem lovaszExtension_signedIndicator_of_map_empty_of_map_univ [DecidableEq E] [IsOrderedRing K]
    {f : Finset E → K} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0) (S : Finset E) :
    lovaszExtension f (fun e ↦ if e ∈ S then (1 : K) else -1) = 2 * f S := by
  rw [lovaszExtension_signedIndicator, hf0, hfU, sub_zero, sub_zero, sub_zero]

/-- **Evenness under complement symmetry**: if `g ∅ = 0` and `g Sᶜ = g S` for all `S`, then
`lovaszExtension g (-x) = lovaszExtension g x` for every `x : E → K`. -/
theorem lovaszExtension_neg_of_compl_symm [DecidableEq E] [IsOrderedRing K] {g : Finset E → K}
    (hg0 : g ∅ = 0) (hgsym : ∀ S : Finset E, g Sᶜ = g S) (x : E → K) :
    lovaszExtension g (-x) = lovaszExtension g x := by
  have hgU : g Finset.univ = 0 := by rw [← Finset.compl_empty, hgsym, hg0]
  by_cases hE : Nonempty E
  · obtain ⟨d, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
    have hnxσ : Antitone ((-x) ∘ σ) := fun i j hij ↦ neg_le_neg (hxσ hij)
    rw [lovaszExtension_eq_sum_greedyVec g hnxσ,
      sum_mul_eq_sum_sub_mul_chainPrefix σ (-x) (greedyVec g σ),
      sum_greedyVec_univ_of_map_empty hg0 σ, lovaszExtension_eq_sum_asc_step hg0 hxσ,
      hgU, mul_zero, zero_mul, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_greedyVec_chainPrefix_of_map_empty hg0 σ]
    simp only [Pi.neg_apply, neg_sub_neg]
    by_cases heq : x (σ i.castSucc) = x (σ i.succ)
    · rw [heq, sub_self, zero_mul, zero_mul]
    · rw [filter_lt_eq_compl_chainPrefix hxσ (lt_of_le_of_ne (hxσ (Fin.castSucc_le_succ i)) heq),
        hgsym]
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [Subsingleton.elim (-x) x]

/-- **Pointwise monotonicity on nonnegative vectors**: if `f ∅ = 0`, `g ∅ = 0`, and
`∀ S, f S ≤ g S`, then `lovaszExtension f x ≤ lovaszExtension g x` for all `x ≥ 0`. -/
theorem lovaszExtension_mono_of_nonneg [IsOrderedRing K] {f g : Finset E → K} (hf0 : f ∅ = 0)
    (hg0 : g ∅ = 0) (hfg : ∀ S : Finset E, f S ≤ g S) {x : E → K} (hx : ∀ e, 0 ≤ x e) :
    lovaszExtension f x ≤ lovaszExtension g x := by
  by_cases hE : Nonempty E
  · obtain ⟨d, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
    rw [lovaszExtension_eq_sum_asc_step hf0 hxσ, lovaszExtension_eq_sum_asc_step hg0 hxσ]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hfg _) (sub_nonneg.mpr (hxσ (Fin.castSucc_le_succ i))))
      (mul_le_mul_of_nonneg_right (hfg Finset.univ) (hx (σ 0)))
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [Subsingleton.elim x 0, lovaszExtension_zero, lovaszExtension_zero]

/-- **Pointwise monotonicity on signed vectors**: if `f ∅ = 0`, `g ∅ = 0`,
`f Finset.univ = g Finset.univ`, and `∀ S, f S ≤ g S`, then
`lovaszExtension f x ≤ lovaszExtension g x` for all `x : E → K`. -/
theorem lovaszExtension_mono_of_map_empty [IsOrderedRing K] {f g : Finset E → K} (hf0 : f ∅ = 0)
    (hg0 : g ∅ = 0) (hU : f Finset.univ = g Finset.univ) (hfg : ∀ S : Finset E, f S ≤ g S)
    (x : E → K) :
    lovaszExtension f x ≤ lovaszExtension g x := by
  by_cases hE : Nonempty E
  · obtain ⟨d, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
    rw [lovaszExtension_eq_sum_asc_step hf0 hxσ, lovaszExtension_eq_sum_asc_step hg0 hxσ, hU]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hfg _) (sub_nonneg.mpr (hxσ (Fin.castSucc_le_succ i)))) le_rfl
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [Subsingleton.elim x 0, lovaszExtension_zero, lovaszExtension_zero]

/-- **Nonnegativity**: if `f ∅ = 0`, `f Finset.univ = 0`, and `∀ S, 0 ≤ f S`, then
`0 ≤ lovaszExtension f x` for all signed vectors `x : E → K`. -/
theorem lovaszExtension_nonneg_of_nonneg [IsOrderedRing K] {f : Finset E → K} (hf0 : f ∅ = 0)
    (hfU : f Finset.univ = 0) (hf_nn : ∀ S : Finset E, 0 ≤ f S) (x : E → K) :
    0 ≤ lovaszExtension f x := by
  simpa only [lovaszExtension_const_left] using
    lovaszExtension_mono_of_map_empty (f := fun _ ↦ (0 : K)) rfl hf0 hfU.symm hf_nn x

/-- **Pointwise-minimum upper bound on signed vectors**: if `g ∅ = 0`, `h ∅ = 0`, and
`g Finset.univ = h Finset.univ`, then
`lovaszExtension (fun S ↦ min (g S) (h S)) x ≤ min (lovaszExtension g x) (lovaszExtension h x)`. -/
theorem lovaszExtension_min_le [IsOrderedRing K] {g h : Finset E → K} (hg0 : g ∅ = 0)
    (hh0 : h ∅ = 0) (hU : g Finset.univ = h Finset.univ) (x : E → K) :
    lovaszExtension (fun S ↦ min (g S) (h S)) x ≤
      min (lovaszExtension g x) (lovaszExtension h x) := by
  have hm0 : min (g ∅) (h ∅) = 0 := by rw [hg0, hh0, min_self]
  exact le_min
    (lovaszExtension_mono_of_map_empty hm0 hg0 (by rw [hU, min_self]) (fun _ ↦ min_le_left _ _) x)
    (lovaszExtension_mono_of_map_empty hm0 hh0 (by rw [hU, min_self]) (fun _ ↦ min_le_right _ _) x)

/-- **Pointwise-minimum upper bound on nonnegative vectors**: if `g ∅ = 0` and `h ∅ = 0`, then for
every `x ≥ 0`,
`lovaszExtension (fun S ↦ min (g S) (h S)) x ≤ min (lovaszExtension g x) (lovaszExtension h x)`. -/
theorem lovaszExtension_min_le_of_nonneg [IsOrderedRing K] {g h : Finset E → K} (hg0 : g ∅ = 0)
    (hh0 : h ∅ = 0) {x : E → K} (hx : ∀ e, 0 ≤ x e) :
    lovaszExtension (fun S ↦ min (g S) (h S)) x ≤
      min (lovaszExtension g x) (lovaszExtension h x) := by
  have hm0 : min (g ∅) (h ∅) = 0 := by rw [hg0, hh0, min_self]
  exact le_min (lovaszExtension_mono_of_nonneg hm0 hg0 (fun _ ↦ min_le_left _ _) hx)
    (lovaszExtension_mono_of_nonneg hm0 hh0 (fun _ ↦ min_le_right _ _) hx)

/-- **Indicator agreement for pointwise minima**: when `f₁ ∅ = 0` and `f₂ ∅ = 0`, both
`min (lovaszExtension f₁ ·) (lovaszExtension f₂ ·)` and
`lovaszExtension (fun T ↦ min (f₁ T) (f₂ T))` evaluate to `min (f₁ S) (f₂ S)` on the
`{0, 1}`-indicator of `S`. -/
theorem min_lovaszExtension_indicator_of_map_empty [DecidableEq E] [IsOrderedRing K]
    {f₁ f₂ : Finset E → K} (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (S : Finset E) :
    min (lovaszExtension f₁ (fun e ↦ if e ∈ S then 1 else 0))
        (lovaszExtension f₂ (fun e ↦ if e ∈ S then 1 else 0)) =
      lovaszExtension (fun T ↦ min (f₁ T) (f₂ T)) (fun e ↦ if e ∈ S then 1 else 0) ∧
    lovaszExtension (fun T ↦ min (f₁ T) (f₂ T)) (fun e ↦ if e ∈ S then 1 else 0) =
      min (f₁ S) (f₂ S) := by
  have hm0 : min (f₁ ∅) (f₂ ∅) = 0 := by rw [hf₁0, hf₂0, min_self]
  rw [lovaszExtension_indicator_of_map_empty hf₁0, lovaszExtension_indicator_of_map_empty hf₂0,
    lovaszExtension_indicator_of_map_empty hm0]
  exact ⟨rfl, rfl⟩

/-- **Strict positivity on nonconstant vectors**: if `g ∅ = 0`, `g Finset.univ = 0`, and
`0 < g S` for every nonempty proper subset `S`, then `0 < lovaszExtension g x` if and only if `x`
is nonconstant (`∃ e₁ e₂, x e₁ ≠ x e₂`). -/
theorem lovaszExtension_pos_iff_exists_ne [IsStrictOrderedRing K] {g : Finset E → K}
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) (x : E → K) :
    0 < lovaszExtension g x ↔ ∃ e₁ e₂ : E, x e₁ ≠ x e₂ := by
  classical
  refine ⟨fun hpos ↦ ?_, fun ⟨e₁, e₂, hne⟩ ↦ ?_⟩
  · by_contra hconst
    push Not at hconst
    by_cases hE : Nonempty E
    · obtain ⟨e₀⟩ := hE
      have hx_eq : x = fun e ↦ (0 : E → K) e + x e₀ := funext fun e ↦ by simp [hconst e e₀]
      rw [hx_eq, lovaszExtension_add_const, lovaszExtension_zero, hgU, hg0, sub_zero, mul_zero,
        add_zero] at hpos
      exact lt_irrefl 0 hpos
    · have : IsEmpty E := not_nonempty_iff.mp hE
      rw [Subsingleton.elim x 0, lovaszExtension_zero] at hpos
      exact lt_irrefl 0 hpos
  · have : Nonempty E := ⟨e₁⟩
    obtain ⟨d, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
    have hlt_ends : x (σ 0) < x (σ (Fin.last d)) := by
      refine lt_of_le_of_ne (hxσ (Fin.zero_le (Fin.last d))) fun heq ↦ hne ?_
      have hconst : ∀ e : E, x e = x (σ 0) := fun e ↦ le_antisymm
        ((by simpa using hxσ (Fin.le_last (σ.symm e)) : x e ≤ x (σ (Fin.last d))).trans_eq
          heq.symm)
        (by simpa using hxσ (Fin.zero_le (σ.symm e)))
      rw [hconst e₁, hconst e₂]
    have hex_step : ∃ i : Fin d, x (σ i.castSucc) < x (σ i.succ) := by
      by_contra hall; push Not at hall
      have hconst_fin : ∀ k : Fin (d + 1), x (σ k) = x (σ 0) := fun k ↦ by
        induction k using Fin.induction with
        | zero => rfl
        | succ i ih => exact (le_antisymm (hall i) (hxσ (Fin.castSucc_le_succ i))).trans ih
      exact hlt_ends.ne (hconst_fin (Fin.last d)).symm
    obtain ⟨i₀, hi₀⟩ := hex_step
    have hg_nn : ∀ S : Finset E, 0 ≤ g S := fun S ↦ by
      by_cases hS0 : S.Nonempty
      · exact if hSU : S = Finset.univ then hSU ▸ hgU.ge else (hg_pos S hS0 hSU).le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS0, hg0]
    rw [lovaszExtension_eq_sum_asc_step hg0 hxσ, hgU, zero_mul, add_zero]
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg
      (sub_nonneg.mpr (hxσ (Fin.castSucc_le_succ i))) (hg_nn _)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hne_S : (Finset.univ.filter fun e ↦ x (σ i₀.castSucc) < x e).Nonempty :=
      ⟨σ i₀.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have hnu_S : (Finset.univ.filter fun e ↦ x (σ i₀.castSucc) < x e) ≠ Finset.univ := by
      intro hU
      have hmem : σ i₀.castSucc ∈ Finset.univ.filter fun e ↦ x (σ i₀.castSucc) < x e := by
        rw [hU]; exact Finset.mem_univ _
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    exact mul_pos (sub_pos.mpr hi₀) (hg_pos _ hne_S hnu_S)

/-- **Zero locus on constant vectors**: if `g ∅ = 0`, `g Finset.univ = 0`, and `0 < g S` for every
nonempty proper subset `S`, then `lovaszExtension g x = 0` if and only if `x` is constant. -/
theorem lovaszExtension_eq_zero_iff_forall_eq [IsStrictOrderedRing K] {g : Finset E → K}
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) (x : E → K) :
    lovaszExtension g x = 0 ↔ ∀ e₁ e₂ : E, x e₁ = x e₂ := by
  classical
  have hg_nn : ∀ S : Finset E, 0 ≤ g S := fun S ↦ by
    by_cases hS0 : S.Nonempty
    · exact if hSU : S = Finset.univ then hSU ▸ hgU.ge else (hg_pos S hS0 hSU).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS0, hg0]
  have hnn : 0 ≤ lovaszExtension g x := lovaszExtension_nonneg_of_nonneg hg0 hgU hg_nn x
  have hiff : lovaszExtension g x = 0 ↔ ¬ 0 < lovaszExtension g x :=
    ⟨fun h0 hlt ↦ hlt.ne' h0, fun hnlt ↦ le_antisymm (not_lt.mp hnlt) hnn⟩
  rw [hiff, lovaszExtension_pos_iff_exists_ne hg0 hgU hg_pos]
  push Not; rfl

end OrderAndPositivity

/-! ### Exact fractional Lovász minimization and majorant equivalence -/

section FractionalLovasz

/-- On any nontrivial type `E`, the set `{x : E → ℝ | ∃ e₁ e₂, x e₁ ≠ x e₂}` of nonconstant real
vectors is nonempty. -/
theorem nonempty_setOf_exists_ne {E : Type*} [Nontrivial E] :
    {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}.Nonempty := by
  classical
  obtain ⟨e₁, e₂, hne⟩ := exists_pair_ne E
  exact ⟨fun e ↦ if e = e₁ then 1 else 0, e₁, e₂, by simp [hne.symm]⟩

variable {E : Type*} [Fintype E]

/-- On any nontrivial finite type `E`, `{S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}` is
nonempty. -/
theorem nonempty_setOf_finset_nonempty_ne_univ [Nontrivial E] :
    {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}.Nonempty := by
  obtain ⟨e₁, e₂, hne⟩ := exists_pair_ne E
  exact ⟨{e₁}, Finset.singleton_nonempty e₁, fun hU ↦
    hne.symm (Finset.mem_singleton.mp (hU ▸ Finset.mem_univ e₂))⟩

/-- On `[Fintype E] [Nontrivial E]`, `S ↦ f S / g S` attains its minimum over proper nonempty
subsets. -/
theorem exists_isLeast_div_properNonempty [Nontrivial E] (f g : Finset E → ℝ) :
    ∃ S : Finset E, S.Nonempty ∧ S ≠ Finset.univ ∧
      IsLeast ((fun T ↦ f T / g T) '' {T : Finset E | T.Nonempty ∧ T ≠ Finset.univ})
        (f S / g S) := by
  classical
  obtain ⟨S₀, hS₀⟩ := nonempty_setOf_finset_nonempty_ne_univ (E := E)
  let D : Finset (Finset E) := Finset.univ.filter fun T : Finset E ↦ T.Nonempty ∧ T ≠ Finset.univ
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image D (fun T ↦ f T / g T)
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀⟩⟩
  obtain ⟨-, hS_ne, hS_nu⟩ := Finset.mem_filter.mp hS_mem
  refine ⟨S, hS_ne, hS_nu, ⟨S, ⟨hS_ne, hS_nu⟩, rfl⟩, ?_⟩
  rintro _ ⟨T, ⟨hT_ne, hT_nu⟩, rfl⟩
  exact hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_ne, hT_nu⟩)

/-- **Pointwise fractional lower bound**: for any nonconstant `x : E → ℝ`, some proper nonempty
subset `S` satisfies `f S / g S ≤ lovaszExtension f x / lovaszExtension g x`. -/
theorem exists_div_le_lovaszExtension_div {f g : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hfU : f Finset.univ = 0) (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) {x : E → ℝ}
    (hx : ∃ e₁ e₂ : E, x e₁ ≠ x e₂) :
    ∃ S : Finset E, S.Nonempty ∧ S ≠ Finset.univ ∧
      f S / g S ≤ lovaszExtension f x / lovaszExtension g x := by
  obtain ⟨e₁, e₂, hne⟩ := hx
  have : Nontrivial E := ⟨⟨e₁, e₂, fun heq ↦ hne (congrArg x heq)⟩⟩
  obtain ⟨Sstar, hS_ne, hS_nu, hLeast⟩ := exists_isLeast_div_properNonempty f g
  refine ⟨Sstar, hS_ne, hS_nu, ?_⟩
  rw [le_div_iff₀ ((lovaszExtension_pos_iff_exists_ne hg0 hgU hg_pos x).mpr ⟨e₁, e₂, hne⟩)]
  obtain ⟨d, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
  rw [lovaszExtension_eq_sum_asc_step hf0 hxσ, lovaszExtension_eq_sum_asc_step hg0 hxσ,
    hfU, hgU, zero_mul, add_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases heq : x (σ i.castSucc) = x (σ i.succ)
  · simp [heq]
  · have hlt : x (σ i.castSucc) < x (σ i.succ) :=
      lt_of_le_of_ne (hxσ (Fin.castSucc_le_succ i)) heq
    let Si := Finset.univ.filter fun e ↦ x (σ i.castSucc) < x e
    have hSi_ne : Si.Nonempty := ⟨σ i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have hSi_nu : Si ≠ Finset.univ := by
      intro hU
      have hmem : σ i.castSucc ∈ Si := by rw [hU]; exact Finset.mem_univ _
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hle_mul : f Sstar / g Sstar * g Si ≤ f Si :=
      (le_div_iff₀ (hg_pos Si hSi_ne hSi_nu)).mp (hLeast.2 ⟨Si, ⟨hSi_ne, hSi_nu⟩, rfl⟩)
    calc
      f Sstar / g Sstar * ((x (σ i.succ) - x (σ i.castSucc)) * g Si) =
          (x (σ i.succ) - x (σ i.castSucc)) * (f Sstar / g Sstar * g Si) := by ring
      _ ≤ (x (σ i.succ) - x (σ i.castSucc)) * f Si :=
          mul_le_mul_of_nonneg_left hle_mul (sub_nonneg.mpr hlt.le)

/-- **General Majorant Fractional Theorem (`IsLeast`)**: for any `H : (E → ℝ) → ℝ` majorizing
`lovaszExtension f` and admitting for each proper nonempty `S` a nonconstant vector `x_S` with
`H x_S / lovaszExtension g x_S ≤ f S / g S`, `H x / lovaszExtension g x` over nonconstant `x`
attains `sInf ((fun S ↦ f S / g S) '' {S | S.Nonempty ∧ S ≠ Finset.univ})`. -/
theorem isLeast_majorant_div_lovaszExtension [Nontrivial E] {f g : Finset E → ℝ}
    {H : (E → ℝ) → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0) (hg0 : g ∅ = 0)
    (hgU : g Finset.univ = 0) (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S)
    (hH_ge : ∀ x : E → ℝ, lovaszExtension f x ≤ H x)
    (hH_att : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ →
      ∃ x_S : E → ℝ, (∃ e₁ e₂ : E, x_S e₁ ≠ x_S e₂) ∧
        H x_S / lovaszExtension g x_S ≤ f S / g S) :
    IsLeast ((fun x ↦ H x / lovaszExtension g x) '' {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂})
      (sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ})) := by
  obtain ⟨Sstar, hS_ne, hS_nu, hLeast⟩ := exists_isLeast_div_properNonempty f g
  rw [hLeast.csInf_eq]
  have hlb : ∀ x : E → ℝ, (∃ e₁ e₂ : E, x e₁ ≠ x e₂) →
      f Sstar / g Sstar ≤ H x / lovaszExtension g x := fun x hx ↦ by
    obtain ⟨S, hT_ne, hT_nu, hdiv⟩ :=
      exists_div_le_lovaszExtension_div hf0 hfU hg0 hgU hg_pos hx
    have hg_x_pos : 0 < lovaszExtension g x :=
      (lovaszExtension_pos_iff_exists_ne hg0 hgU hg_pos x).mpr hx
    exact (hLeast.2 ⟨S, ⟨hT_ne, hT_nu⟩, rfl⟩).trans
      (hdiv.trans (div_le_div_of_nonneg_right (hH_ge x) hg_x_pos.le))
  obtain ⟨xS, hxS_ne, hxS_le⟩ := hH_att Sstar hS_ne hS_nu
  refine ⟨⟨xS, hxS_ne, le_antisymm hxS_le (hlb xS hxS_ne)⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact hlb x hx

/-- **General Majorant Fractional Theorem (`sInf` equality)**. -/
theorem sInf_majorant_div_lovaszExtension_eq [Nontrivial E] {f g : Finset E → ℝ}
    {H : (E → ℝ) → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0) (hg0 : g ∅ = 0)
    (hgU : g Finset.univ = 0) (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S)
    (hH_ge : ∀ x : E → ℝ, lovaszExtension f x ≤ H x)
    (hH_att : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ →
      ∃ x_S : E → ℝ, (∃ e₁ e₂ : E, x_S e₁ ≠ x_S e₂) ∧
        H x_S / lovaszExtension g x_S ≤ f S / g S) :
    sInf ((fun x ↦ H x / lovaszExtension g x) '' {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}) :=
  (isLeast_majorant_div_lovaszExtension hf0 hfU hg0 hgU hg_pos hH_ge hH_att).csInf_eq

/-- **Indicator-Tight Majorant Fractional Theorem (`IsLeast`)**: if `lovaszExtension f ≤ H` and
`H` agrees with `f` on `{0, 1}`-indicators of proper nonempty subsets, `H / lovaszExtension g`
attains the discrete fractional minimum. -/
theorem isLeast_majorant_div_lovaszExtension_of_indicator [DecidableEq E] [Nontrivial E]
    {f g : Finset E → ℝ} {H : (E → ℝ) → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S)
    (hH_ge : ∀ x : E → ℝ, lovaszExtension f x ≤ H x)
    (hH_ind : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ →
      H (fun e ↦ if e ∈ S then (1 : ℝ) else 0) = f S) :
    IsLeast ((fun x ↦ H x / lovaszExtension g x) '' {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂})
      (sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ})) := by
  refine isLeast_majorant_div_lovaszExtension hf0 hfU hg0 hgU hg_pos hH_ge fun S hS_ne hS_nu ↦ ?_
  have ⟨e₁, he₁⟩ := hS_ne
  obtain ⟨e₂, he₂⟩ := exists_notMem_of_ne_univ hS_nu
  refine ⟨fun e ↦ if e ∈ S then 1 else 0, ⟨e₁, e₂, by simp [he₁, he₂]⟩, ?_⟩
  rw [hH_ind S hS_ne hS_nu, lovaszExtension_indicator_of_map_empty hg0]

/-- **Indicator-Tight Majorant Fractional Theorem (`sInf` equality)**. -/
theorem sInf_majorant_div_lovaszExtension_eq_of_indicator [DecidableEq E] [Nontrivial E]
    {f g : Finset E → ℝ} {H : (E → ℝ) → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S)
    (hH_ge : ∀ x : E → ℝ, lovaszExtension f x ≤ H x)
    (hH_ind : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ →
      H (fun e ↦ if e ∈ S then (1 : ℝ) else 0) = f S) :
    sInf ((fun x ↦ H x / lovaszExtension g x) '' {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}) :=
  (isLeast_majorant_div_lovaszExtension_of_indicator
    hf0 hfU hg0 hgU hg_pos hH_ge hH_ind).csInf_eq

/-- **Signed-Indicator-Tight Majorant Fractional Theorem (`IsLeast`)**: if `lovaszExtension f ≤ H`
and `H` evaluates to `2 * f S` on `{-1, +1}`-indicators of proper nonempty subsets `S`, then
`H / lovaszExtension g` attains the discrete fractional minimum. -/
theorem isLeast_majorant_div_lovaszExtension_of_signedIndicator [DecidableEq E] [Nontrivial E]
    {f g : Finset E → ℝ} {H : (E → ℝ) → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S)
    (hH_ge : ∀ x : E → ℝ, lovaszExtension f x ≤ H x)
    (hH_sind : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ →
      H (fun e ↦ if e ∈ S then (1 : ℝ) else -1) = 2 * f S) :
    IsLeast ((fun x ↦ H x / lovaszExtension g x) '' {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂})
      (sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ})) := by
  refine isLeast_majorant_div_lovaszExtension hf0 hfU hg0 hgU hg_pos hH_ge fun S hS_ne hS_nu ↦ ?_
  have ⟨e₁, he₁⟩ := hS_ne
  obtain ⟨e₂, he₂⟩ := exists_notMem_of_ne_univ hS_nu
  refine ⟨fun e ↦ if e ∈ S then 1 else -1, ⟨e₁, e₂, by norm_num [he₁, he₂]⟩, ?_⟩
  rw [hH_sind S hS_ne hS_nu, lovaszExtension_signedIndicator_of_map_empty_of_map_univ hg0 hgU,
    mul_div_mul_left _ _ two_ne_zero]

/-- **Signed-Indicator-Tight Majorant Fractional Theorem (`sInf` equality)**. -/
theorem sInf_majorant_div_lovaszExtension_eq_of_signedIndicator [DecidableEq E] [Nontrivial E]
    {f g : Finset E → ℝ} {H : (E → ℝ) → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S)
    (hH_ge : ∀ x : E → ℝ, lovaszExtension f x ≤ H x)
    (hH_sind : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ →
      H (fun e ↦ if e ∈ S then (1 : ℝ) else -1) = 2 * f S) :
    sInf ((fun x ↦ H x / lovaszExtension g x) '' {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}) :=
  (isLeast_majorant_div_lovaszExtension_of_signedIndicator
    hf0 hfU hg0 hgU hg_pos hH_ge hH_sind).csInf_eq

/-- **Complement-Symmetric Signed-Indicator Majorant Theorem**: when `g ∅ = 0` and `g Sᶜ = g S` for
all `S`, any majorant `H ≥ lovaszExtension f` satisfying `H (signedInd S) = 2 * f S` on proper
nonempty subsets has the same fractional infimum as `f / g`. -/
theorem sInf_majorant_div_lovaszExtension_eq_of_compl_symm [DecidableEq E] [Nontrivial E]
    {f g : Finset E → ℝ} {H : (E → ℝ) → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgsym : ∀ S : Finset E, g Sᶜ = g S)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S)
    (hH_ge : ∀ x : E → ℝ, lovaszExtension f x ≤ H x)
    (hH_sind : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ →
      H (fun e ↦ if e ∈ S then (1 : ℝ) else -1) = 2 * f S) :
    sInf ((fun x ↦ H x / lovaszExtension g x) '' {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}) := by
  have hgU : g Finset.univ = 0 := by rw [← Finset.compl_empty, hgsym, hg0]
  exact sInf_majorant_div_lovaszExtension_eq_of_signedIndicator
    hf0 hfU hg0 hgU hg_pos hH_ge hH_sind

/-- **Exact Fractional Lovász Minimization (`IsLeast`)**: the continuous Rayleigh quotient
`lovaszExtension f x / lovaszExtension g x` over nonconstant `x : E → ℝ` attains the discrete
minimum of `f S / g S` over proper nonempty subsets `S`. -/
theorem isLeast_lovaszExtension_div [Nontrivial E] {f g : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hfU : f Finset.univ = 0) (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) :
    IsLeast ((fun x ↦ lovaszExtension f x / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂})
      (sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ})) := by
  classical
  exact isLeast_majorant_div_lovaszExtension_of_indicator hf0 hfU hg0 hgU hg_pos
    (fun _ ↦ le_rfl) fun S _ _ ↦ lovaszExtension_indicator_of_map_empty hf0 S

/-- **Exact Fractional Lovász Minimization (`sInf` equality)**: minimizing
`lovaszExtension f x / lovaszExtension g x` over nonconstant `x : E → ℝ` equals minimizing
`f S / g S` over proper nonempty subsets `S`. -/
theorem sInf_lovaszExtension_div_eq [Nontrivial E] {f g : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hfU : f Finset.univ = 0) (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) :
    sInf ((fun x ↦ lovaszExtension f x / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun S ↦ f S / g S) '' {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}) :=
  (isLeast_lovaszExtension_div hf0 hfU hg0 hgU hg_pos).csInf_eq

/-- When `∀ S, 0 ≤ f S`, the fractional Lovász minimum is nonnegative. -/
theorem sInf_lovaszExtension_div_nonneg [Nontrivial E] {f g : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hfU : f Finset.univ = 0) (hf_nn : ∀ S : Finset E, 0 ≤ f S) (hg0 : g ∅ = 0)
    (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) :
    0 ≤ sInf ((fun x ↦ lovaszExtension f x / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) := by
  rw [sInf_lovaszExtension_div_eq hf0 hfU hg0 hgU hg_pos]
  obtain ⟨Sstar, hS_ne, hS_nu, hLeast⟩ := exists_isLeast_div_properNonempty f g
  rw [hLeast.csInf_eq]
  exact div_nonneg (hf_nn Sstar) (hg_pos Sstar hS_ne hS_nu).le

/-- **Pointwise-Minimum Fractional Lovász Theorem (`IsLeast`)**: for `f₁, f₂ : Finset E → ℝ`
vanishing at `∅` and `Finset.univ`, minimizing
`min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x` over nonconstant `x`
attains `sInf ((fun S ↦ min (f₁ S) (f₂ S) / g S) '' {S | S.Nonempty ∧ S ≠ Finset.univ})`. -/
theorem isLeast_min_lovaszExtension_div [Nontrivial E] {f₁ f₂ g : Finset E → ℝ}
    (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (hf₁U : f₁ Finset.univ = 0) (hf₂U : f₂ Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) :
    IsLeast ((fun x ↦ min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂})
      (sInf ((fun S ↦ min (f₁ S) (f₂ S) / g S) ''
        {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ})) := by
  classical
  have hm0 : min (f₁ ∅) (f₂ ∅) = 0 := by rw [hf₁0, hf₂0, min_self]
  have hmU : min (f₁ Finset.univ) (f₂ Finset.univ) = 0 := by rw [hf₁U, hf₂U, min_self]
  refine isLeast_majorant_div_lovaszExtension_of_indicator
    (f := fun S ↦ min (f₁ S) (f₂ S)) hm0 hmU hg0 hgU hg_pos
    (lovaszExtension_min_le hf₁0 hf₂0 (hf₁U.trans hf₂U.symm)) fun S _ _ ↦ ?_
  have hind := min_lovaszExtension_indicator_of_map_empty hf₁0 hf₂0 S
  exact hind.1.trans hind.2

/-- **Pointwise-Minimum Fractional Lovász Theorem (`sInf` discrete equality)**. -/
theorem sInf_min_lovaszExtension_div_eq_sInf_div [Nontrivial E] {f₁ f₂ g : Finset E → ℝ}
    (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (hf₁U : f₁ Finset.univ = 0) (hf₂U : f₂ Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) :
    sInf ((fun x ↦ min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun S ↦ min (f₁ S) (f₂ S) / g S) ''
        {S : Finset E | S.Nonempty ∧ S ≠ Finset.univ}) :=
  (isLeast_min_lovaszExtension_div hf₁0 hf₂0 hf₁U hf₂U hg0 hgU hg_pos).csInf_eq

/-- **Pointwise-Minimum Fractional Lovász Theorem (`sInf` continuous equality)**. -/
theorem sInf_min_lovaszExtension_div_eq_sInf_lovaszExtension_div [Nontrivial E]
    {f₁ f₂ g : Finset E → ℝ} (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (hf₁U : f₁ Finset.univ = 0)
    (hf₂U : f₂ Finset.univ = 0) (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S : Finset E, S.Nonempty → S ≠ Finset.univ → 0 < g S) :
    sInf ((fun x ↦ min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) =
      sInf ((fun x ↦ lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x / lovaszExtension g x) ''
        {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}) := by
  have hm0 : min (f₁ ∅) (f₂ ∅) = 0 := by rw [hf₁0, hf₂0, min_self]
  have hmU : min (f₁ Finset.univ) (f₂ Finset.univ) = 0 := by rw [hf₁U, hf₂U, min_self]
  rw [sInf_min_lovaszExtension_div_eq_sInf_div hf₁0 hf₂0 hf₁U hf₂U hg0 hgU hg_pos,
    sInf_lovaszExtension_div_eq hm0 hmU hg0 hgU hg_pos]

end FractionalLovasz

/-! ### Symmetric modular volume medians and directed cut extensions -/

section VolMinBasic
variable {E K : Type*} [Fintype E] [DecidableEq E] [AddCommMonoid K] [LinearOrder K]

/-- The **symmetric modular volume** `volMin d S = min (∑ e ∈ S, d e) (∑ e ∈ Sᶜ, d e)` of a finite
subset `S : Finset E` with respect to weights `d : E → K`. -/
def volMin (d : E → K) (S : Finset E) : K := min (∑ e ∈ S, d e) (∑ e ∈ Sᶜ, d e)

/-- Definitional formula for `volMin`. -/
theorem volMin_def (d : E → K) : volMin d = fun S ↦ min (∑ e ∈ S, d e) (∑ e ∈ Sᶜ, d e) := by rfl

/-- Pointwise evaluation of `volMin`. -/
@[grind =]
theorem volMin_apply (d : E → K) (S : Finset E) :
    volMin d S = min (∑ e ∈ S, d e) (∑ e ∈ Sᶜ, d e) := by rfl

/-- `volMin d` is invariant under set complementation. -/
@[simp, grind =]
theorem volMin_compl (d : E → K) (S : Finset E) : volMin d Sᶜ = volMin d S := by
  rw [volMin_apply, compl_compl, min_comm, volMin_apply]

/-- For nonnegative weights `d`, `volMin d ∅ = 0`. -/
theorem volMin_empty [IsOrderedAddMonoid K] {d : E → K} (hd : ∀ e, 0 ≤ d e) : volMin d ∅ = 0 := by
  rw [volMin_apply, Finset.sum_empty, min_eq_left (Finset.sum_nonneg fun e _ ↦ hd e)]

/-- For nonnegative weights `d`, `volMin d Finset.univ = 0`. -/
theorem volMin_univ [IsOrderedAddMonoid K] {d : E → K} (hd : ∀ e, 0 ≤ d e) :
    volMin d Finset.univ = 0 := by
  rw [← Finset.compl_empty, volMin_compl, volMin_empty hd]

/-- For nonnegative weights `d`, `0 ≤ volMin d S` for every `S`. -/
theorem volMin_nonneg [IsOrderedAddMonoid K] {d : E → K} (hd : ∀ e, 0 ≤ d e) (S : Finset E) :
    0 ≤ volMin d S :=
  le_min (Finset.sum_nonneg fun e _ ↦ hd e) (Finset.sum_nonneg fun e _ ↦ hd e)

/-- For strictly positive weights `d`, `0 < volMin d S` for every nonempty proper subset `S`. -/
theorem volMin_pos [IsOrderedCancelAddMonoid K] {d : E → K} (hd : ∀ e, 0 < d e) {S : Finset E}
    (hS_ne : S.Nonempty) (hS_nu : S ≠ Finset.univ) : 0 < volMin d S := by
  obtain ⟨e, he⟩ := exists_notMem_of_ne_univ hS_nu
  exact lt_min (Finset.sum_pos (fun x _ ↦ hd x) hS_ne)
    (Finset.sum_pos (fun x _ ↦ hd x) ⟨e, Finset.mem_compl.mpr he⟩)

end VolMinBasic

section VolMinAndDirectedCut

private lemma sub_eq_sum_step_fin {K : Type*} [AddCommGroup K] {m : ℕ} (v : Fin (m + 1) → K)
    {a b : Fin (m + 1)} (hab : a ≤ b) :
    v b - v a =
      ∑ i : Fin m, if a.val ≤ i.val ∧ i.val < b.val then v i.succ - v i.castSucc else 0 := by
  induction b using Fin.induction with
  | zero => obtain rfl : a = 0 := le_bot_iff.mp hab; simp
  | succ i₀ ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [sub_self]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with h
      · omega
      · rfl
    · have ha : a ≤ i₀.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hi₀_hi : a.val ≤ i₀.val ∧ i₀.val < i₀.succ.val :=
        ⟨Fin.le_iff_val_le_val.mp ha, Nat.lt_succ_self _⟩
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      have herase : (∑ i ∈ Finset.univ.erase i₀,
          if a.val ≤ i.val ∧ i.val < i₀.succ.val then v i.succ - v i.castSucc else 0) =
          ∑ i : Fin m,
            if a.val ≤ i.val ∧ i.val < i₀.castSucc.val then v i.succ - v i.castSucc else 0 := by
        rw [← Finset.sum_erase_add (s := Finset.univ) (a := i₀) _ (Finset.mem_univ i₀)]
        have hi₀_lo : ¬ (a.val ≤ i₀.val ∧ i₀.val < i₀.castSucc.val) := by simp [Fin.val_castSucc]
        simp only [hi₀_lo, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.val ≠ i₀.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
        exact if_ctx_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simp at h2 ⊢; omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by simp at h2 ⊢; omega⟩⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [herase, ← ih ha]
      split_ifs
      abel

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma sum_mul_abs_sub_sigma_eq {m : ℕ} (σ : Fin (m + 1) ≃ E) (d : E → ℝ) {x : E → ℝ}
    (hxσ : Monotone (x ∘ σ)) (k : Fin (m + 1)) :
    ∑ e : E, d e * |x e - x (σ k)| =
      ∑ i : Fin m, (x (σ i.succ) - x (σ i.castSucc)) *
        if i.val < k.val then ∑ e ∈ chainPrefix σ i.castSucc.succ, d e
        else ∑ e ∈ (chainPrefix σ i.castSucc.succ)ᶜ, d e := by
  rw [← Equiv.sum_comp σ]
  have hterm : ∀ j : Fin (m + 1), d (σ j) * |x (σ j) - x (σ k)| =
      ∑ i : Fin m, (x (σ i.succ) - x (σ i.castSucc)) *
        if (i.val < k.val ∧ j.val ≤ i.val) ∨ (k.val ≤ i.val ∧ i.val < j.val)
        then d (σ j) else 0 := fun j ↦ by
    rcases le_or_gt j k with hjk | hkj
    · have hle : x (σ j) ≤ x (σ k) := hxσ hjk
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
        sub_eq_sum_step_fin (fun r ↦ x (σ r)) hjk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcond : (j.val ≤ i.val ∧ i.val < k.val) ↔
          (i.val < k.val ∧ j.val ≤ i.val) ∨ (k.val ≤ i.val ∧ i.val < j.val) := by
        have := Fin.le_iff_val_le_val.mp hjk; omega
      split_ifs with h1 h2 h2
      · exact mul_comm _ _
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h2) h1
      · ring
    · have hle : x (σ k) ≤ x (σ j) := hxσ hkj.le
      rw [abs_of_nonneg (sub_nonneg.mpr hle),
        sub_eq_sum_step_fin (fun r ↦ x (σ r)) hkj.le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcond : (k.val ≤ i.val ∧ i.val < j.val) ↔
          (i.val < k.val ∧ j.val ≤ i.val) ∨ (k.val ≤ i.val ∧ i.val < j.val) := by
        have := Fin.lt_def.mp hkj; omega
      split_ifs with h1 h2 h2
      · exact mul_comm _ _
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h2) h1
      · ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hsum_set : ∀ S : Finset E, ∑ e ∈ S, d e =
      ∑ j : Fin (m + 1), if σ j ∈ S then d (σ j) else 0 := fun S ↦ by
    symm
    rw [Equiv.sum_comp σ (fun e ↦ if e ∈ S then d e else 0), Finset.sum_ite_mem,
      Finset.univ_inter]
  by_cases hik : i.val < k.val
  · simp only [hik, true_and, ↓reduceIte, hsum_set]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_iff : (j.val ≤ i.val ∨ k.val ≤ i.val ∧ i.val < j.val) ↔
        σ j ∈ chainPrefix σ i.castSucc.succ := by
      rw [mem_chainPrefix_iff, Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc]
      omega
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hj_iff.mp h1) h2
    · exact absurd (hj_iff.mpr h2) h1
    · rfl
  · simp only [hik, false_and, false_or, ↓reduceIte, hsum_set]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_iff : (k.val ≤ i.val ∧ i.val < j.val) ↔
        σ j ∈ (chainPrefix σ i.castSucc.succ)ᶜ := by
      rw [Finset.mem_compl, mem_chainPrefix_iff, Equiv.symm_apply_apply, Fin.val_succ,
        Fin.val_castSucc]
      omega
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hj_iff.mp h1) h2
    · exact absurd (hj_iff.mpr h2) h1
    · rfl

/-- **Weighted Median Attainment for `volMin`**: on `[Nonempty E]` with nonnegative weights
`d : E → ℝ`, there exists `e₀ : E` such that `x e₀` minimizes `c ↦ ∑ e, d e * |x e - c|` over `ℝ`
and achieves `lovaszExtension (volMin d) x`. -/
theorem exists_isLeast_sum_mul_abs_sub [Nonempty E] {d : E → ℝ} (hd : ∀ e, 0 ≤ d e) (x : E → ℝ) :
    ∃ e₀ : E,
      IsLeast ((fun c : ℝ ↦ ∑ e : E, d e * |x e - c|) '' Set.univ)
        (∑ e : E, d e * |x e - x e₀|) ∧
      lovaszExtension (volMin d) x = ∑ e : E, d e * |x e - x e₀| := by
  obtain ⟨m, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
  let D : ℝ := ∑ e : E, d e
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun e _ ↦ hd e
  let M : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun k : Fin (m + 1) ↦ D / 2 ≤ ∑ e ∈ chainPrefix σ k.succ, d e
  have hM_ne : M.Nonempty := by
    refine ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change D / 2 ≤ ∑ e ∈ chainPrefix σ (Fin.last (m + 1)), d e
    rw [chainPrefix_last]; linarith
  let kstar : Fin (m + 1) := M.min' hM_ne
  have hkstar_mem : D / 2 ≤ ∑ e ∈ chainPrefix σ kstar.succ, d e :=
    (Finset.mem_filter.mp (Finset.min'_mem M hM_ne)).2
  have hlov_le_grid : ∀ k : Fin (m + 1),
      lovaszExtension (volMin d) x ≤ ∑ e : E, d e * |x e - x (σ k)| := fun k ↦ by
    rw [lovaszExtension_eq_sum_asc_step (volMin_empty hd) hxσ, volMin_univ hd, zero_mul, add_zero,
      sum_mul_abs_sub_sigma_eq σ d hxσ k]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases heq : x (σ i.castSucc) = x (σ i.succ)
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have hlt : x (σ i.castSucc) < x (σ i.succ) :=
        lt_of_le_of_ne (hxσ (Fin.castSucc_le_succ i)) heq
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlt.le)
      rw [filter_lt_eq_compl_chainPrefix hxσ hlt, volMin_compl, volMin_apply]
      split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]
  have hlov_eq_kstar : lovaszExtension (volMin d) x = ∑ e : E, d e * |x e - x (σ kstar)| := by
    rw [lovaszExtension_eq_sum_asc_step (volMin_empty hd) hxσ, volMin_univ hd, zero_mul, add_zero,
      sum_mul_abs_sub_sigma_eq σ d hxσ kstar]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases heq : x (σ i.castSucc) = x (σ i.succ)
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have hlt : x (σ i.castSucc) < x (σ i.succ) :=
        lt_of_le_of_ne (hxσ (Fin.castSucc_le_succ i)) heq
      congr 1
      rw [filter_lt_eq_compl_chainPrefix hxσ hlt, volMin_compl, volMin_apply]
      have htot : ∑ e ∈ chainPrefix σ i.castSucc.succ, d e +
          ∑ e ∈ (chainPrefix σ i.castSucc.succ)ᶜ, d e = D := Finset.sum_add_sum_compl _ d
      by_cases hik : i.val < kstar.val
      · simp only [hik, ↓reduceIte]
        have hlt_half : ∑ e ∈ chainPrefix σ i.castSucc.succ, d e < D / 2 := by
          by_contra hge
          exact (Fin.lt_def.mpr hik).not_ge (Finset.min'_le M i.castSucc
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩))
        exact min_eq_left (by linarith)
      · simp only [hik, ↓reduceIte]
        have hsub : chainPrefix σ kstar.succ ⊆ chainPrefix σ i.castSucc.succ :=
          chainPrefix_mono σ (Fin.le_iff_val_le_val.mpr (by simp; omega))
        have hge_half : D / 2 ≤ ∑ e ∈ chainPrefix σ i.castSucc.succ, d e :=
          hkstar_mem.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hd e)
        exact min_eq_right (by linarith)
  refine ⟨σ kstar, ⟨⟨x (σ kstar), Set.mem_univ _, rfl⟩, ?_⟩, hlov_eq_kstar⟩
  rintro _ ⟨c, -, rfl⟩
  rw [← hlov_eq_kstar]
  by_cases hclo : c ≤ x (σ 0)
  · refine (hlov_le_grid 0).trans (Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left ?_ (hd e))
    have h0e : x (σ 0) ≤ x e := by simpa using hxσ (Fin.zero_le (σ.symm e))
    rw [abs_of_nonneg (sub_nonneg.mpr h0e), abs_of_nonneg (sub_nonneg.mpr (hclo.trans h0e))]
    linarith
  · by_cases hchi : x (σ (Fin.last m)) ≤ c
    · refine (hlov_le_grid (Fin.last m)).trans (Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left ?_ (hd e))
      have hem : x e ≤ x (σ (Fin.last m)) := by simpa using hxσ (Fin.le_last (σ.symm e))
      rw [abs_of_nonpos (sub_nonpos.mpr hem), abs_of_nonpos (sub_nonpos.mpr (hem.trans hchi))]
      linarith
    · push Not at hclo hchi
      let U : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ c < x (σ k)
      have hU_ne : U.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchi⟩⟩
      let k₁ : Fin (m + 1) := U.min' hU_ne
      have hk₁_gt : c < x (σ k₁) := (Finset.mem_filter.mp (Finset.min'_mem U hU_ne)).2
      have hk₁_ne0 : k₁ ≠ 0 := fun h0 ↦ by rw [h0] at hk₁_gt; exact hk₁_gt.not_gt hclo
      obtain ⟨i₀, hi₀_eq⟩ := Fin.eq_succ_of_ne_zero hk₁_ne0
      rw [hi₀_eq] at hk₁_gt
      have hi₀_le : x (σ i₀.castSucc) ≤ c := by
        by_contra hgt
        have hle_min := Finset.min'_le U i₀.castSucc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
        change k₁ ≤ i₀.castSucc at hle_min
        rw [hi₀_eq] at hle_min
        exact (Fin.castSucc_lt_succ (i := i₀)).not_ge hle_min
      let a := x (σ i₀.castSucc); let b := x (σ i₀.succ)
      have hab : a < b := hi₀_le.trans_lt hk₁_gt
      let θ : ℝ := (c - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hi₀_le) (sub_nonneg.mpr hab.le)
      have hθ1 : 0 ≤ 1 - θ := by
        have h1 : 1 - θ = (b - c) / (b - a) := by
          dsimp only [θ]; field_simp [sub_ne_zero.mpr hab.ne']; ring
        exact h1 ▸ div_nonneg (sub_nonneg.mpr hk₁_gt.le) (sub_nonneg.mpr hab.le)
      have hlin_c : (1 - θ) * a + θ * b = c := by
        dsimp only [θ]; field_simp [sub_ne_zero.mpr hab.ne']; ring
      have hlin_sum : ∑ e : E, d e * |x e - c| =
          (1 - θ) * (∑ e : E, d e * |x e - a|) + θ * (∑ e : E, d e * |x e - b|) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        let j := σ.symm e
        rw [← σ.apply_symm_apply e]
        by_cases hji : j ≤ i₀.castSucc
        · have hxa : x (σ j) ≤ a := hxσ hji
          rw [abs_of_nonpos (sub_nonpos.mpr (hxa.trans hi₀_le)), abs_of_nonpos (sub_nonpos.mpr hxa),
            abs_of_nonpos (sub_nonpos.mpr (hxa.trans hab.le)), ← hlin_c]; ring
        · have hbx : b ≤ x (σ j) := hxσ (Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hji))
          rw [abs_of_nonneg (sub_nonneg.mpr (hk₁_gt.le.trans hbx)),
            abs_of_nonneg (sub_nonneg.mpr (hab.le.trans hbx)),
            abs_of_nonneg (sub_nonneg.mpr hbx), ← hlin_c]; ring
      dsimp only
      rw [hlin_sum]
      calc
        lovaszExtension (volMin d) x =
            (1 - θ) * lovaszExtension (volMin d) x + θ * lovaszExtension (volMin d) x := by ring
        _ ≤ (1 - θ) * (∑ e : E, d e * |x e - a|) + θ * (∑ e : E, d e * |x e - b|) :=
            add_le_add (mul_le_mul_of_nonneg_left (hlov_le_grid i₀.castSucc) hθ1)
              (mul_le_mul_of_nonneg_left (hlov_le_grid i₀.succ) hθ0)

/-- **Lovász Extension of Symmetric Modular Volume**: for nonnegative weights `d : E → ℝ`,
`lovaszExtension (volMin d) x = sInf ((fun c : ℝ ↦ ∑ e, d e * |x e - c|) '' Set.univ)`. -/
theorem lovaszExtension_volMin_eq_sInf {d : E → ℝ} (hd : ∀ e, 0 ≤ d e) (x : E → ℝ) :
    lovaszExtension (volMin d) x =
      sInf ((fun c : ℝ ↦ ∑ e : E, d e * |x e - c|) '' Set.univ) := by
  by_cases hE : Nonempty E
  · obtain ⟨e₀, hLeast, heq⟩ := exists_isLeast_sum_mul_abs_sub hd x
    rw [heq, hLeast.csInf_eq]
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [Subsingleton.elim x 0, lovaszExtension_zero]
    have himg : ((fun c : ℝ ↦ ∑ e : E, d e * |(0 : E → ℝ) e - c|) '' Set.univ) = {0} := by
      ext y; simp
    rw [himg, csInf_singleton]

/-- For nonnegative weights `d : E → ℝ`, `lovaszExtension (volMin d)` is convex on `E → ℝ`. -/
theorem convexOn_lovaszExtension_volMin {d : E → ℝ} (hd : ∀ e, 0 ≤ d e) :
    ConvexOn ℝ Set.univ (lovaszExtension (volMin d)) := by
  rw [convexOn_lovaszExtension_iff_subadditive]
  intro u v
  by_cases hE : Nonempty E
  · obtain ⟨eu, -, heu⟩ := exists_isLeast_sum_mul_abs_sub hd u
    obtain ⟨ev, -, hev⟩ := exists_isLeast_sum_mul_abs_sub hd v
    obtain ⟨euv, hLeast_uv, heuv⟩ := exists_isLeast_sum_mul_abs_sub hd (u + v)
    rw [heuv, heu, hev]
    refine (hLeast_uv.2 ⟨u eu + v ev, Set.mem_univ _, rfl⟩).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hd e)
    have hsplit : (u + v) e - (u eu + v ev) = (u e - u eu) + (v e - v ev) := by
      simp only [Pi.add_apply]; ring
    exact hsplit ▸ abs_add_le _ _
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [Subsingleton.elim (u + v) 0, Subsingleton.elim u 0, Subsingleton.elim v 0]
    simp

/-- For nonnegative weights `d : E → ℝ`, the symmetric modular volume `volMin d` is submodular. -/
theorem isSubmodular_volMin {d : E → ℝ} (hd : ∀ e, 0 ≤ d e) :
    TauCeti.IsSubmodular (volMin d) :=
  (isSubmodular_iff_convexOn_lovaszExtension (volMin_empty hd)).mpr
    (convexOn_lovaszExtension_volMin hd)

/-- **Directed Cut Lovász Extension (`max` form)**: for any weight matrix `W : E → E → ℝ` and
`x : E → ℝ`, `lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x` equals
`∑ i, ∑ j, W i j * max 0 (x i - x j)`. -/
theorem lovaszExtension_directedCut_eq_sum_max (W : E → E → ℝ) (x : E → ℝ) :
    lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x =
      ∑ i : E, ∑ j : E, W i j * max 0 (x i - x j) := by
  let cutW : Finset E → ℝ := fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j
  have hc0 : cutW ∅ = 0 := by simp [cutW]
  have hcU : cutW Finset.univ = 0 := by simp [cutW]
  by_cases hE : Nonempty E
  · obtain ⟨m, σ, hxσ⟩ := exists_fin_succ_equiv_monotone x
    rw [lovaszExtension_eq_sum_asc_step hc0 hxσ, hcU, zero_mul, add_zero, ← Equiv.sum_comp σ]
    simp_rw [← Equiv.sum_comp σ]
    have hpair : ∀ a b : Fin (m + 1), W (σ a) (σ b) * max 0 (x (σ a) - x (σ b)) =
        ∑ k : Fin m, (x (σ k.succ) - x (σ k.castSucc)) *
          if b.val ≤ k.val ∧ k.val < a.val then W (σ a) (σ b) else 0 := fun a b ↦ by
      rcases le_or_gt b a with hba | hab
      · have hle : x (σ b) ≤ x (σ a) := hxσ hba
        rw [max_eq_right (sub_nonneg.mpr hle), sub_eq_sum_step_fin (fun r ↦ x (σ r)) hba,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      · have hle : x (σ a) ≤ x (σ b) := hxσ hab.le
        rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        have hfalse : ¬ (b.val ≤ k.val ∧ k.val < a.val) := by
          have := Fin.lt_def.mp hab; omega
        simp [hfalse]
    simp_rw [hpair]
    have hcomm : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ k : Fin m,
        (x (σ k.succ) - x (σ k.castSucc)) *
          if b.val ≤ k.val ∧ k.val < a.val then W (σ a) (σ b) else 0) =
        ∑ k : Fin m, ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          (x (σ k.succ) - x (σ k.castSucc)) *
            if b.val ≤ k.val ∧ k.val < a.val then W (σ a) (σ b) else 0 := by
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    rw [hcomm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases heq : x (σ k.castSucc) = x (σ k.succ)
    · simp [heq]
    · have hlt : x (σ k.castSucc) < x (σ k.succ) :=
        lt_of_le_of_ne (hxσ (Fin.castSucc_le_succ k)) heq
      simp_rw [← Finset.mul_sum]; congr 1
      rw [filter_lt_eq_compl_chainPrefix hxσ hlt]
      dsimp only [cutW]
      rw [compl_compl]
      have hsum_outer : ∑ i ∈ (chainPrefix σ k.castSucc.succ)ᶜ,
          ∑ j ∈ chainPrefix σ k.castSucc.succ, W i j =
          ∑ a : Fin (m + 1), if σ a ∈ (chainPrefix σ k.castSucc.succ)ᶜ then
            ∑ j ∈ chainPrefix σ k.castSucc.succ, W (σ a) j else 0 := by
        symm
        rw [Equiv.sum_comp σ (fun i ↦ if i ∈ (chainPrefix σ k.castSucc.succ)ᶜ then
          ∑ j ∈ chainPrefix σ k.castSucc.succ, W i j else 0), Finset.sum_ite_mem,
          Finset.univ_inter]
      rw [hsum_outer]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : k.val < a.val
      · have hmem : σ a ∈ (chainPrefix σ k.castSucc.succ)ᶜ := by
          rw [Finset.mem_compl, mem_chainPrefix_iff, Equiv.symm_apply_apply, Fin.val_succ,
            Fin.val_castSucc]
          omega
        simp only [hmem, ↓reduceIte]
        have hsum_inner : ∑ j ∈ chainPrefix σ k.castSucc.succ, W (σ a) j =
            ∑ b : Fin (m + 1),
              if σ b ∈ chainPrefix σ k.castSucc.succ then W (σ a) (σ b) else 0 := by
          symm
          rw [Equiv.sum_comp σ
            (fun j ↦ if j ∈ chainPrefix σ k.castSucc.succ then W (σ a) j else 0),
            Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum_inner]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hb_iff : σ b ∈ chainPrefix σ k.castSucc.succ ↔ b.val ≤ k.val ∧ k.val < a.val := by
          rw [mem_chainPrefix_iff, Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc]
          omega
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hb_iff.mp h1) h2
        · exact absurd (hb_iff.mpr h2) h1
        · rfl
      · have hnotMem : σ a ∉ (chainPrefix σ k.castSucc.succ)ᶜ := by
          rw [Finset.mem_compl, mem_chainPrefix_iff, Equiv.symm_apply_apply, Fin.val_succ,
            Fin.val_castSucc]
          omega
        simp only [hnotMem, ↓reduceIte]
        exact (Finset.sum_eq_zero fun b _ ↦ by
          have hfalse : ¬ (b.val ≤ k.val ∧ k.val < a.val) := fun h ↦ ha h.2
          simp [hfalse]).symm
  · have : IsEmpty E := not_nonempty_iff.mp hE
    simp [Subsingleton.elim x 0]

/-- **Directed Cut Lovász Extension (`|·|` form)**: for any `W : E → E → ℝ` and `x : E → ℝ`,
`lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x` equals
`∑ i, ∑ j, (W i j / 2) * (x i - x j + |x i - x j|)`. -/
theorem lovaszExtension_directedCut_eq_sum_abs (W : E → E → ℝ) (x : E → ℝ) :
    lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x =
      ∑ i : E, ∑ j : E, (W i j / 2) * (x i - x j + |x i - x j|) := by
  rw [lovaszExtension_directedCut_eq_sum_max]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases le_or_gt 0 (x i - x j) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h.le, abs_of_neg h]; ring

/-- **Symmetric Undirected Cut Lovász Extension**: when `W i j = W j i` for all `i, j`,
`lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x = (1 / 2) * ∑ i, ∑ j, W i j * |x i - x j|`. -/
theorem lovaszExtension_cut_of_symm {W : E → E → ℝ} (hW_symm : ∀ i j : E, W i j = W j i)
    (x : E → ℝ) :
    lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x =
      (1 / 2) * ∑ i : E, ∑ j : E, W i j * |x i - x j| := by
  have h1 := lovaszExtension_directedCut_eq_sum_abs W x
  have hswap : (∑ i : E, ∑ j : E, (W i j / 2) * (x i - x j + |x i - x j|)) =
      ∑ i : E, ∑ j : E, (W i j / 2) * (x j - x i + |x i - x j|) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hW_symm j i, abs_sub_comm (x j) (x i)]
  have h2 : lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x +
      lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) x =
      ∑ i : E, ∑ j : E, W i j * |x i - x j| := by
    rw [h1]; nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [Finset.mul_sum (Finset.univ : Finset E)
    (fun i ↦ ∑ j : E, W i j * |x i - x j|) (1 / 2 : ℝ)]

/-- For nonnegative edge weights `W : E → E → ℝ`, the directed cut Lovász extension is convex. -/
theorem convexOn_lovaszExtension_directedCut {W : E → E → ℝ} (hW : ∀ i j : E, 0 ≤ W i j) :
    ConvexOn ℝ Set.univ (lovaszExtension (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j)) := by
  rw [convexOn_lovaszExtension_iff_subadditive]
  intro u v
  simp only [lovaszExtension_directedCut_eq_sum_max, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hW i j)
  have hsplit : u i + v i - (u j + v j) = (u i - u j) + (v i - v j) := by ring
  exact hsplit ▸ max_le (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
    (add_le_add (le_max_right 0 _) (le_max_right 0 _))

/-- For nonnegative edge weights `W : E → E → ℝ`, the directed cut function
`S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j` is submodular. -/
theorem isSubmodular_directedCut {W : E → E → ℝ} (hW : ∀ i j : E, 0 ≤ W i j) :
    TauCeti.IsSubmodular (fun S ↦ ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) :=
  (isSubmodular_iff_convexOn_lovaszExtension (by simp)).mpr
    (convexOn_lovaszExtension_directedCut hW)

end VolMinAndDirectedCut

/-! ### Non-vacuity, strictness, and sharpness witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- **Strictness and Fractional Equality Witness on `Fin 3`**: there exist
`f₁, f₂ : Finset (Fin 3) → ℝ` vanishing at `∅` and `Finset.univ`, `g = volMin 1`, and
`x : Fin 3 → ℝ` such that `lovaszExtension (min f₁ f₂) x < min (lovaszExtension f₁ x)
(lovaszExtension f₂ x)` strictly (`2 < 4`), while both fractional Rayleigh quotients over
nonconstant vectors attain the common minimum `1`. -/
theorem exists_lovaszExtension_min_lt_and_sInf_eq_fin_three :
    ∃ (f₁ f₂ g : Finset (Fin 3) → ℝ) (x : Fin 3 → ℝ),
      f₁ ∅ = 0 ∧ f₂ ∅ = 0 ∧ f₁ Finset.univ = 0 ∧ f₂ Finset.univ = 0 ∧
      g ∅ = 0 ∧ g Finset.univ = 0 ∧
      (∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ → 0 < g S) ∧
      lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x <
        min (lovaszExtension f₁ x) (lovaszExtension f₂ x) ∧
      sInf ((fun y ↦ min (lovaszExtension f₁ y) (lovaszExtension f₂ y) / lovaszExtension g y) ''
          {y : Fin 3 → ℝ | ∃ e₁ e₂ : Fin 3, y e₁ ≠ y e₂}) = 1 ∧
      sInf ((fun y ↦ lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) y / lovaszExtension g y) ''
          {y : Fin 3 → ℝ | ∃ e₁ e₂ : Fin 3, y e₁ ≠ y e₂}) = 1 := by
  let f₁ : Finset (Fin 3) → ℝ := fun S ↦
    if S = ∅ ∨ S = Finset.univ then 0 else if S = {1, 2} then 3 else 1
  let f₂ : Finset (Fin 3) → ℝ := fun S ↦
    if S = ∅ ∨ S = Finset.univ then 0 else if S = {2} then 3 else 1
  let g : Finset (Fin 3) → ℝ := volMin (fun _ : Fin 3 ↦ (1 : ℝ))
  let x : Fin 3 → ℝ := ![0, 1, 2]
  have hf₁0 : f₁ ∅ = 0 := by simp [f₁]
  have hf₂0 : f₂ ∅ = 0 := by simp [f₂]
  have hf₁U : f₁ Finset.univ = 0 := by simp [f₁]
  have hf₂U : f₂ Finset.univ = 0 := by simp [f₂]
  have hg0 : g ∅ = 0 := volMin_empty fun _ ↦ zero_le_one
  have hgU : g Finset.univ = 0 := volMin_univ fun _ ↦ zero_le_one
  have hg_pos : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ → 0 < g S :=
    fun _ hne hnu ↦ volMin_pos (fun _ ↦ zero_lt_one) hne hnu
  have hx_mono : Monotone (x ∘ Equiv.refl (Fin 3)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x]
  have hS0 : (Finset.univ.filter fun e : Fin 3 ↦ x 0 < x e) = {1, 2} := by
    ext e; fin_cases e <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] <;> norm_num [x]
  have hS1 : (Finset.univ.filter fun e : Fin 3 ↦ x 1 < x e) = {2} := by
    ext e; fin_cases e <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> norm_num [x]
  have h12 : ¬ (({1, 2} : Finset (Fin 3)) = ∅ ∨ ({1, 2} : Finset (Fin 3)) = Finset.univ) := by
    decide
  have h2 : ¬ (({2} : Finset (Fin 3)) = ∅ ∨ ({2} : Finset (Fin 3)) = Finset.univ) := by decide
  have h12_ne : ({1, 2} : Finset (Fin 3)) ≠ {2} := by decide
  have heval1 : lovaszExtension f₁ x = 4 := by
    rw [lovaszExtension_eq_sum_asc_step hf₁0 hx_mono, Fin.sum_univ_two]
    repeat rw [Equiv.refl_apply]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hS0, hS1, hf₁U]
    simp only [f₁, h12, h2, h12_ne.symm, ↓reduceIte]
    norm_num [x]
  have heval2 : lovaszExtension f₂ x = 4 := by
    rw [lovaszExtension_eq_sum_asc_step hf₂0 hx_mono, Fin.sum_univ_two]
    repeat rw [Equiv.refl_apply]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hS0, hS1, hf₂U]
    simp only [f₂, h12, h2, h12_ne, ↓reduceIte]
    norm_num [x]
  have hmin_fn : ∀ S : Finset (Fin 3),
      min (f₁ S) (f₂ S) = if S = ∅ ∨ S = Finset.univ then 0 else 1 := fun S ↦ by
    by_cases h0U : S = ∅ ∨ S = Finset.univ
    · simp [f₁, f₂, h0U]
    · simp only [f₁, f₂, h0U, ↓reduceIte]
      by_cases hs12 : S = {1, 2}
      · subst hs12; simp [h12_ne]
      · simp only [hs12, ↓reduceIte]; split_ifs <;> norm_num
  have heval_min : lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x = 2 := by
    have hm0 : min (f₁ ∅) (f₂ ∅) = 0 := by rw [hf₁0, hf₂0, min_self]
    rw [lovaszExtension_eq_sum_asc_step hm0 hx_mono, Fin.sum_univ_two]
    repeat rw [Equiv.refl_apply]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hS0, hS1, hmin_fn, hmin_fn, hmin_fn]
    simp only [h12, h2, or_true, ↓reduceIte]
    norm_num [x]
  have hsInf_disc : sInf ((fun S ↦ min (f₁ S) (f₂ S) / g S) ''
      {S : Finset (Fin 3) | S.Nonempty ∧ S ≠ Finset.univ}) = 1 := by
    have hconst : ((fun S ↦ min (f₁ S) (f₂ S) / g S) ''
        {S : Finset (Fin 3) | S.Nonempty ∧ S ≠ Finset.univ}) = {1} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ?_⟩
      · rintro ⟨S, ⟨hSne, hSnu⟩, rfl⟩
        have h0U : ¬ (S = ∅ ∨ S = Finset.univ) := by
          rintro (rfl | rfl) <;> [exact Finset.not_nonempty_empty hSne; exact hSnu rfl]
        have hg1 : g S = 1 := by
          dsimp only [g]
          rw [volMin_apply, Finset.sum_const, Finset.sum_const, nsmul_one, nsmul_one,
            Finset.card_compl, Fintype.card_fin]
          have hcard_le : S.card ≤ 3 := (Finset.card_le_univ S).trans_eq (by decide)
          have hcard_pos : 0 < S.card := Finset.Nonempty.card_pos hSne
          have hcard_ne3 : S.card ≠ 3 := fun hc3 ↦
            hSnu (Finset.eq_univ_of_card S (hc3.trans (by decide)))
          rcases (by omega : S.card = 1 ∨ S.card = 2) with hc | hc <;> rw [hc] <;> norm_num
        rw [hmin_fn S]
        simp only [h0U, ↓reduceIte, hg1, div_one]
      · subst hr
        refine ⟨{0}, ⟨Finset.singleton_nonempty 0, by decide⟩, ?_⟩
        have h0U : ¬ (({0} : Finset (Fin 3)) = ∅ ∨ ({0} : Finset (Fin 3)) = Finset.univ) := by
          decide
        have hc1 : ({0} : Finset (Fin 3)).card = 1 := by decide
        have hc2 : ({0} : Finset (Fin 3))ᶜ.card = 2 := by decide
        dsimp only [g]
        rw [hmin_fn, volMin_apply, Finset.sum_const, Finset.sum_const, nsmul_one, nsmul_one, hc1,
          hc2]
        simp only [h0U, ↓reduceIte]
        norm_num
    rw [hconst, csInf_singleton]
  have hsInf1 := sInf_min_lovaszExtension_div_eq_sInf_div hf₁0 hf₂0 hf₁U hf₂U hg0 hgU hg_pos
  have hsInf2 := sInf_min_lovaszExtension_div_eq_sInf_lovaszExtension_div
    hf₁0 hf₂0 hf₁U hf₂U hg0 hgU hg_pos
  exact ⟨f₁, f₂, g, x, hf₁0, hf₂0, hf₁U, hf₂U, hg0, hgU, hg_pos,
    by rw [heval_min, heval1, heval2]; norm_num, hsInf1.trans hsInf_disc,
    hsInf2.symm.trans (hsInf1.trans hsInf_disc)⟩

/-- **Sharpness Witness on `Fin 2`**: when `g Finset.univ ≠ h Finset.univ`, the inequality
`lovaszExtension (min g h) x ≤ min (lovaszExtension g x) (lovaszExtension h x)` can fail on
nonconstant signed vectors `x : Fin 2 → ℝ`. -/
theorem exists_gt_min_lovaszExtension_of_map_univ_ne_fin_two :
    ∃ (g h : Finset (Fin 2) → ℝ) (x : Fin 2 → ℝ),
      g ∅ = 0 ∧ h ∅ = 0 ∧ (∃ e₁ e₂ : Fin 2, x e₁ ≠ x e₂) ∧
      min (lovaszExtension g x) (lovaszExtension h x) <
        lovaszExtension (fun S ↦ min (g S) (h S)) x := by
  let g : Finset (Fin 2) → ℝ := fun _ ↦ 0
  let h : Finset (Fin 2) → ℝ := fun S ↦ if S = ∅ then 0 else 1
  let x : Fin 2 → ℝ := ![-2, -1]
  refine ⟨g, h, x, rfl, by simp [h], ⟨0, 1, by simp [x]⟩, ?_⟩
  have hmin_eq : (fun S ↦ min (g S) (h S)) = g := funext fun S ↦ by
    dsimp only [g, h]; split_ifs <;> norm_num
  have hx_mono : Monotone (x ∘ Equiv.refl (Fin 2)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x]
  have hS : (Finset.univ.filter fun e : Fin 2 ↦ x 0 < x e) = {1} := by
    ext e; fin_cases e <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> norm_num [x]
  have h1_ne : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hU_ne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  have hh_eval : lovaszExtension h x = -1 := by
    rw [lovaszExtension_eq_sum_asc_step (by simp [h]) hx_mono, Fin.sum_univ_one]
    repeat rw [Equiv.refl_apply]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hS]
    simp only [h, h1_ne, hU_ne, ↓reduceIte]
    norm_num [x]
  rw [hmin_eq, lovaszExtension_const_left 0 x, hh_eval]; norm_num

/-- **Weighted Median Witness on `Fin 3`**: for weights `d = ![1, 2, 2]` and `x = ![0, 3, 5]`,
`lovaszExtension (volMin d) x = 7` is attained at the median coordinate `x 1 = 3`. -/
theorem exists_volMin_median_eval_fin_three :
    let d : Fin 3 → ℝ := ![1, 2, 2]
    let x : Fin 3 → ℝ := ![0, 3, 5]
    lovaszExtension (volMin d) x = 7 ∧
      IsLeast ((fun c : ℝ ↦ ∑ e : Fin 3, d e * |x e - c|) '' Set.univ) 7 ∧
      ∑ e : Fin 3, d e * |x e - x 1| = 7 := by
  intro d x
  have hd : ∀ e : Fin 3, 0 ≤ d e := fun e ↦ by fin_cases e <;> norm_num [d]
  have hx_mono : Monotone (x ∘ Equiv.refl (Fin 3)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x]
  have hS0 : (Finset.univ.filter fun e : Fin 3 ↦ x 0 < x e) = {1, 2} := by
    ext e; fin_cases e <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] <;> norm_num [x]
  have hS1 : (Finset.univ.filter fun e : Fin 3 ↦ x 1 < x e) = {2} := by
    ext e; fin_cases e <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> norm_num [x]
  have hc12 : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  have hc2 : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
  have hv12 : volMin d ({1, 2} : Finset (Fin 3)) = 1 := by
    rw [volMin_apply, hc12, Finset.sum_pair (by decide), Finset.sum_singleton]; norm_num [d]
  have hv2 : volMin d ({2} : Finset (Fin 3)) = 2 := by
    rw [volMin_apply, hc2, Finset.sum_singleton, Finset.sum_pair (by decide)]; norm_num [d]
  have hlov : lovaszExtension (volMin d) x = 7 := by
    rw [lovaszExtension_eq_sum_asc_step (volMin_empty hd) hx_mono, Fin.sum_univ_two,
      volMin_univ hd]
    repeat rw [Equiv.refl_apply]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hS0, hS1, hv12, hv2]
    norm_num [x]
  have hmed : ∑ e : Fin 3, d e * |x e - x 1| = 7 := by rw [Fin.sum_univ_three]; norm_num [d, x]
  obtain ⟨e₀, hLeast, heq⟩ := exists_isLeast_sum_mul_abs_sub hd x
  exact ⟨hlov, (hlov.symm.trans heq) ▸ hLeast, hmed⟩

end Witnesses

end Optimization

end
