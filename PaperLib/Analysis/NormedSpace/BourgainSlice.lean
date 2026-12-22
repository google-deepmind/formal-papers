module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.Dual

import PaperLib.Analysis.LocallyConvex.ConeSeparation
import Mathlib.Analysis.Convex.Caratheodory
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Bourgain's Lemma on Weakly Open Slices of the Unit Ball

This module formalizes Bourgain's lemma on nonempty relatively weakly open subsets of the closed
unit ball of a nontrivial real normed space (Ghoussoub--Godefroy--Maurey--Schachermayer 1987,
Lemma II.1), without assuming completeness.

## Main declarations

* `NormedSpace.IsRelWeaklyOpen`: predicate stating that `U` is relatively weakly open in `S`.
* `NormedSpace.isRelWeaklyOpen_def`, `NormedSpace.isRelWeaklyOpen_iff`,
  `NormedSpace.isRelWeaklyOpen_inter_preimage`, `NormedSpace.isRelWeaklyOpen_empty`,
  `NormedSpace.isRelWeaklyOpen_self`, `NormedSpace.IsRelWeaklyOpen.inter`,
  `NormedSpace.isRelWeaklyOpen_iUnion`, `NormedSpace.isRelWeaklyOpen_closedBall_lt_abs`,
  `NormedSpace.isRelWeaklyOpen_closedBall_gt`: API for relatively weakly open subsets.
* `NormedSpace.bourgain_slice`: every nonempty relatively weakly open subset `U` of the closed unit
  ball contains a finite strict convex combination of weak slices defined by unit functionals.
* `NormedSpace.bourgain_slice_lt`, `NormedSpace.bourgain_slice_weakSpace`: strict-inequality and
  `WeakSpace` open-set variants of Bourgain's lemma.
* Positive and negative witnesses on `ℝ` and `Fin 2 → ℝ`:
  `NormedSpace.isRelWeaklyOpen_real_closedBall_inter_Ioo`,
  `NormedSpace.bourgain_slice_real_Ioo`,
  `NormedSpace.exists_two_slice_real_Ioo`,
  `NormedSpace.isRelWeaklyOpen_ball_fin_two_real`,
  `NormedSpace.not_single_slice_of_subset_ball`,
  `NormedSpace.not_single_slice_ball_fin_two_real`.

## References

* Stefano Ciaci, *On the transfinite symmetric strong diameter two property*, arXiv:2302.14414
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set

namespace NormedSpace

/-! ### Relatively weakly open subsets -/

section RelWeaklyOpen

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `U : Set E` is **relatively weakly open** in `S : Set E` if `U ⊆ S` and `U` is the
intersection of `S` with the preimage under `toWeakSpace ℝ E` of an open set in `WeakSpace ℝ E`. -/
@[expose]
def IsRelWeaklyOpen (S U : Set E) : Prop :=
  U ⊆ S ∧ ∃ V : Set (WeakSpace ℝ E), IsOpen V ∧ U = S ∩ toWeakSpace ℝ E ⁻¹' V

variable {E}

/-- Definitional equality for `NormedSpace.IsRelWeaklyOpen`. -/
theorem isRelWeaklyOpen_def {S U : Set E} :
    IsRelWeaklyOpen E S U =
      (U ⊆ S ∧ ∃ V : Set (WeakSpace ℝ E), IsOpen V ∧ U = S ∩ toWeakSpace ℝ E ⁻¹' V) :=
  rfl

/-- Unfolding characterization of `NormedSpace.IsRelWeaklyOpen`. -/
theorem isRelWeaklyOpen_iff {S U : Set E} :
    IsRelWeaklyOpen E S U ↔
      U ⊆ S ∧ ∃ V : Set (WeakSpace ℝ E), IsOpen V ∧ U = S ∩ toWeakSpace ℝ E ⁻¹' V :=
  Iff.rfl

/-- A relatively weakly open subset of `S` is contained in `S`. -/
theorem IsRelWeaklyOpen.subset {S U : Set E} (hU : IsRelWeaklyOpen E S U) : U ⊆ S :=
  hU.1

/-- Extract a witnessing open set in `WeakSpace ℝ E` from `NormedSpace.IsRelWeaklyOpen`. -/
theorem IsRelWeaklyOpen.exists_isOpen {S U : Set E} (hU : IsRelWeaklyOpen E S U) :
    ∃ V : Set (WeakSpace ℝ E), IsOpen V ∧ U = S ∩ toWeakSpace ℝ E ⁻¹' V :=
  hU.2

/-- Intersecting `S` with the preimage of a weakly open set yields a relatively weakly open
subset of `S`. -/
@[simp]
theorem isRelWeaklyOpen_inter_preimage (S : Set E) {V : Set (WeakSpace ℝ E)} (hV : IsOpen V) :
    IsRelWeaklyOpen E S (S ∩ toWeakSpace ℝ E ⁻¹' V) :=
  ⟨inter_subset_left, V, hV, rfl⟩

/-- The empty set is relatively weakly open in any subset `S`. -/
@[simp]
theorem isRelWeaklyOpen_empty (S : Set E) : IsRelWeaklyOpen E S ∅ :=
  ⟨empty_subset S, ∅, isOpen_empty, by simp⟩

/-- Any subset `S` is relatively weakly open in itself. -/
@[simp]
theorem isRelWeaklyOpen_self (S : Set E) : IsRelWeaklyOpen E S S :=
  ⟨Subset.rfl, univ, isOpen_univ, by simp⟩

/-- Finite intersections preserve relative weak openness in `S`. -/
theorem IsRelWeaklyOpen.inter {S U₁ U₂ : Set E} (h₁ : IsRelWeaklyOpen E S U₁)
    (h₂ : IsRelWeaklyOpen E S U₂) : IsRelWeaklyOpen E S (U₁ ∩ U₂) := by
  obtain ⟨_, V₁, hV₁, rfl⟩ := h₁
  obtain ⟨_, V₂, hV₂, rfl⟩ := h₂
  refine ⟨inter_subset_left.trans inter_subset_left, V₁ ∩ V₂, hV₁.inter hV₂, ?_⟩
  ext x; simp only [mem_inter_iff, mem_preimage]; tauto

/-- Arbitrary unions preserve relative weak openness in `S`. -/
theorem isRelWeaklyOpen_iUnion {ι : Type*} {S : Set E} {U : ι → Set E}
    (h : ∀ i, IsRelWeaklyOpen E S (U i)) : IsRelWeaklyOpen E S (⋃ i, U i) := by
  choose V hV_open hV_eq using fun i ↦ (h i).exists_isOpen
  refine ⟨iUnion_subset fun i ↦ (h i).subset, ⋃ i, V i, isOpen_iUnion hV_open, ?_⟩
  ext x; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨i, hi⟩; rw [hV_eq i] at hi; exact ⟨hi.1, i, hi.2⟩
  · rintro ⟨hxS, i, hxi⟩; exact ⟨i, by rw [hV_eq i]; exact ⟨hxS, hxi⟩⟩

/-- Every finite-intersection strip `{x ∈ S | ∀ i : ι, |f i x| < δ}` cut out by continuous
linear functionals is relatively weakly open in `S`. -/
theorem isRelWeaklyOpen_sep_lt_abs {ι : Type*} [Finite ι] (S : Set E)
    (f : ι → StrongDual ℝ E) (δ : ℝ) :
    IsRelWeaklyOpen E S {x ∈ S | ∀ i : ι, |f i x| < δ} := by
  let V : Set (WeakSpace ℝ E) :=
    ⋂ i : ι, (fun y : WeakSpace ℝ E ↦ |f i ((toWeakSpace ℝ E).symm y)|) ⁻¹' Iio δ
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦
    isOpen_Iio.preimage (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (f i)).abs
  have hEq : {x ∈ S | ∀ i : ι, |f i x| < δ} = S ∩ toWeakSpace ℝ E ⁻¹' V := by ext x; simp [V]
  exact hEq ▸ isRelWeaklyOpen_inter_preimage S hV_open

/-- Every finite-intersection open half-space cut `{x ∈ S | ∀ i : ι, α i < f i x}` is relatively
weakly open in `S`. -/
theorem isRelWeaklyOpen_sep_gt {ι : Type*} [Finite ι] (S : Set E)
    (f : ι → StrongDual ℝ E) (α : ι → ℝ) :
    IsRelWeaklyOpen E S {x ∈ S | ∀ i : ι, α i < f i x} := by
  let V : Set (WeakSpace ℝ E) :=
    ⋂ i : ι, (fun y : WeakSpace ℝ E ↦ f i ((toWeakSpace ℝ E).symm y)) ⁻¹' Ioi (α i)
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (f i))
  have hEq : {x ∈ S | ∀ i : ι, α i < f i x} = S ∩ toWeakSpace ℝ E ⁻¹' V := by ext x; simp [V]
  exact hEq ▸ isRelWeaklyOpen_inter_preimage S hV_open

/-- Subsets of the closed unit ball cut out by finitely many strict bounds `|f i x| < δ` are
relatively weakly open in the closed unit ball. -/
theorem isRelWeaklyOpen_closedBall_lt_abs {ι : Type*} [Finite ι]
    (f : ι → StrongDual ℝ E) (δ : ℝ) :
    IsRelWeaklyOpen E (Metric.closedBall (0 : E) 1)
      {x ∈ Metric.closedBall (0 : E) 1 | ∀ i : ι, |f i x| < δ} :=
  isRelWeaklyOpen_sep_lt_abs (Metric.closedBall (0 : E) 1) f δ

/-- Simp-normal form of `isRelWeaklyOpen_closedBall_lt_abs`. -/
@[simp]
theorem isRelWeaklyOpen_closedBall_norm_lt_abs {ι : Type*} [Finite ι]
    (f : ι → StrongDual ℝ E) (δ : ℝ) :
    IsRelWeaklyOpen E (Metric.closedBall (0 : E) 1)
      {x : E | ‖x‖ ≤ 1 ∧ ∀ i : ι, |f i x| < δ} := by
  simpa only [mem_closedBall, dist_zero_right] using isRelWeaklyOpen_closedBall_lt_abs f δ

/-- Subsets of the closed unit ball cut out by finitely many open half-space conditions
`α i < f i x` are relatively weakly open in the closed unit ball. -/
theorem isRelWeaklyOpen_closedBall_gt {ι : Type*} [Finite ι]
    (f : ι → StrongDual ℝ E) (α : ι → ℝ) :
    IsRelWeaklyOpen E (Metric.closedBall (0 : E) 1)
      {x ∈ Metric.closedBall (0 : E) 1 | ∀ i : ι, α i < f i x} :=
  isRelWeaklyOpen_sep_gt (Metric.closedBall (0 : E) 1) f α

/-- Simp-normal form of `isRelWeaklyOpen_closedBall_gt`. -/
@[simp]
theorem isRelWeaklyOpen_closedBall_norm_gt {ι : Type*} [Finite ι]
    (f : ι → StrongDual ℝ E) (α : ι → ℝ) :
    IsRelWeaklyOpen E (Metric.closedBall (0 : E) 1)
      {x : E | ‖x‖ ≤ 1 ∧ ∀ i : ι, α i < f i x} := by
  simpa only [mem_closedBall, dist_zero_right] using isRelWeaklyOpen_closedBall_gt f α

end RelWeaklyOpen

/-! ### Bourgain's lemma for weakly open slices -/

section BourgainSlice

private lemma exists_unit_slice_subset_of_extremePoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E]
    {K W : Set (WeakDual ℝ (StrongDual ℝ E))}
    (hK_eq : K = WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {e : WeakDual ℝ (StrongDual ℝ E)} (he : e ∈ K.extremePoints ℝ)
    (hW_open : IsOpen W) (heW : e ∈ W) :
    ∃ (xStar : StrongDual ℝ E) (ε : ℝ),
      ‖xStar‖ = 1 ∧ 0 < ε ∧ ∀ y ∈ K, 1 - ε ≤ y xStar → y ∈ W := by
  obtain ⟨l, α, hl_lt, hl_gt⟩ :=
    hK_comp.exists_strongDual_slice_subset hK_conv he hW_open heW
  obtain ⟨g, hg⟩ := WeakDual.exists_forall_apply_eq_apply l
  let h : StrongDual ℝ E := -g
  let β : ℝ := -α
  have hβ_lt : β < e h := by
    have he_lt : e g < α := by simpa [hg] using hl_lt
    change -α < e (-g); rw [map_neg]; linarith
  have hβ_gt : ∀ y ∈ K \ W, y h < β := fun y hy ↦ by
    have hy_gt : α < y g := by simpa [hg] using hl_gt y hy
    change y (-g) < -α; rw [map_neg]; linarith
  by_cases hh : h = 0
  · have hK_sub_W : K ⊆ W := fun y hyK ↦ by
      by_contra hyW
      have hy_lt : y h < β := hβ_gt y ⟨hyK, hyW⟩
      rw [hh, map_zero] at hβ_lt hy_lt; linarith
    obtain ⟨xStar, hxStar_norm, -⟩ := exists_dual_vector' ℝ (0 : E)
    exact ⟨xStar, 2, hxStar_norm, by norm_num, fun y hyK _ ↦ hK_sub_W hyK⟩
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let xStar : StrongDual ℝ E := ‖h‖⁻¹ • h
    have hxStar_norm : ‖xStar‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), inv_mul_cancel₀ hh_pos.ne']
    have he_norm : ‖WeakDual.toStrongDual e‖ ≤ 1 := by
      simpa [hK_eq] using extremePoints_subset he
    have he_le : e h ≤ ‖h‖ := (Real.le_norm_self (e h)).trans <|
      ((WeakDual.toStrongDual e).le_opNorm h).trans <|
        by simpa using mul_le_mul_of_nonneg_right he_norm hh_pos.le
    let ε : ℝ := 1 - β / ‖h‖
    have hε_pos : 0 < ε := by
      have hdiv : β / ‖h‖ < 1 := (div_lt_one hh_pos).mpr (hβ_lt.trans_le he_le)
      linarith
    refine ⟨xStar, ε, hxStar_norm, hε_pos, fun y hyK hy_slice ↦ ?_⟩
    by_contra hyW
    have hy_lt : y h < β := hβ_gt y ⟨hyK, hyW⟩
    have hy_eval : y xStar = ‖h‖⁻¹ * y h := by
      change y (‖h‖⁻¹ • h) = ‖h‖⁻¹ * y h; rw [map_smul, smul_eq_mul]
    have hmul : β ≤ y h := by
      have h1 : β / ‖h‖ ≤ ‖h‖⁻¹ * y h := by dsimp only [ε] at hy_slice; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
      rwa [mul_div_cancel₀ _ hh_pos.ne', ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at h2
    linarith

/-- **Bourgain's lemma** (GGMS 1987, Lemma II.1): every nonempty relatively weakly open subset `U`
of the closed unit ball of a nontrivial real normed space contains the convex combination
`∑ i, r i • x i` whenever `x i ∈ closedBall 0 1` lies in the closed slice `{y | 1 - ε ≤ xStar i y}`
for some finite collection of unit functionals `xStar : Fin n → StrongDual ℝ E`, positive weights
`r : Fin n → ℝ` summing to `1`, and `ε > 0`. Completeness of `E` is not required. -/
theorem bourgain_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {U : Set E} (hUne : U.Nonempty)
    (hUopen : IsRelWeaklyOpen E (Metric.closedBall (0 : E) 1) U) :
    ∃ n : ℕ, 0 < n ∧ ∃ (xStar : Fin n → StrongDual ℝ E) (r : Fin n → ℝ) (ε : ℝ),
      (∀ i, ‖xStar i‖ = 1) ∧ 0 < ε ∧ (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      ∀ x : Fin n → E,
        (∀ i, x i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - ε ≤ xStar i (x i)) →
        (∑ i, r i • x i) ∈ U := by
  obtain ⟨-, V, hV_open, hU_eq⟩ := hUopen
  obtain ⟨u₀, hu₀⟩ := hUne
  have hu₀_mem : u₀ ∈ Metric.closedBall (0 : E) 1 ∧ toWeakSpace ℝ E u₀ ∈ V := by
    rw [hU_eq] at hu₀; exact hu₀
  let jw := inclusionInDoubleDualWeak ℝ E
  obtain ⟨W₀, hW₀_open, hW₀_pre⟩ :=
    (isEmbedding_inclusionInDoubleDualWeak ℝ E).isInducing.isOpen_iff.mp hV_open
  let K : Set (WeakDual ℝ (StrongDual ℝ E)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hK_eq : closure (jw '' (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)) = K :=
    closure_image_inclusionInDoubleDualWeak_closedBall_zero_one ℝ E
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall 0 1
  have hK_conv : Convex ℝ K :=
    (convex_closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1).linear_preimage
      WeakDual.toStrongDual.toLinearMap
  have hK_km : closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
    closure_convexHull_extremePoints hK_comp hK_conv
  let p₀ : WeakDual ℝ (StrongDual ℝ E) := jw (toWeakSpace ℝ E u₀)
  have hp₀_K : p₀ ∈ K :=
    hK_eq ▸ subset_closure ⟨toWeakSpace ℝ E u₀, ⟨u₀, hu₀_mem.1, rfl⟩, rfl⟩
  have hp₀_W₀ : p₀ ∈ W₀ := by
    change toWeakSpace ℝ E u₀ ∈ jw ⁻¹' W₀; rw [hW₀_pre]; exact hu₀_mem.2
  obtain ⟨q, hq_W₀, hq_hull⟩ :=
    mem_closure_iff.mp (hK_km.symm ▸ hp₀_K) W₀ hW₀_open hp₀_W₀
  obtain ⟨ι, _, z, w, hz_range, -, hw_pos, hw_sum, hzq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hq_hull
  have hι_ne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hw_sum; exact zero_ne_one hw_sum
  let n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Finset.card_pos.mpr hι_ne
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let z' : Fin n → WeakDual ℝ (StrongDual ℝ E) := z ∘ e.symm
  let r : Fin n → ℝ := w ∘ e.symm
  have hr_pos : ∀ i, 0 < r i := fun i ↦ hw_pos (e.symm i)
  have hr_sum : ∑ i : Fin n, r i = 1 := by
    change ∑ i : Fin n, w (e.symm i) = 1; rw [Equiv.sum_comp e.symm w, hw_sum]
  have hz'_ext : ∀ i, z' i ∈ K.extremePoints ℝ := fun i ↦ hz_range ⟨e.symm i, rfl⟩
  have hz'_sum : ∑ i : Fin n, r i • z' i = q := by
    change ∑ i : Fin n, w (e.symm i) • z (e.symm i) = q
    rw [Equiv.sum_comp e.symm (fun j ↦ w j • z j), hzq]
  let Φ : (Fin n → WeakDual ℝ (StrongDual ℝ E)) → WeakDual ℝ (StrongDual ℝ E) :=
    fun y ↦ ∑ i, r i • y i
  have hz'_mem : z' ∈ Φ ⁻¹' W₀ := by change Φ z' ∈ W₀; simpa [Φ, hz'_sum] using hq_W₀
  obtain ⟨W, hW_prop, hW_sub⟩ :=
    (isOpen_pi_iff'.mp (hW₀_open.preimage (by fun_prop : Continuous Φ))) z' hz'_mem
  choose xStar ε_vec hxStar_norm hε_vec_pos hslice using fun i : Fin n ↦
    exists_unit_slice_subset_of_extremePoint rfl hK_comp hK_conv (hz'_ext i)
      (hW_prop i).1 (hW_prop i).2
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let ε : ℝ := Finset.univ.inf' hfin_ne ε_vec
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hfin_ne).mpr fun i _ ↦ hε_vec_pos i
  refine ⟨n, hn_pos, xStar, r, ε, hxStar_norm, hε_pos, hr_pos, hr_sum, fun x hx ↦ ?_⟩
  have hx_ball : ∑ i, r i • x i ∈ Metric.closedBall (0 : E) 1 :=
    (convex_closedBall (0 : E) 1).sum_mem (fun i _ ↦ (hr_pos i).le) hr_sum fun i _ ↦ (hx i).1
  let y : Fin n → WeakDual ℝ (StrongDual ℝ E) := fun i ↦ jw (toWeakSpace ℝ E (x i))
  have hy_W : ∀ i, y i ∈ W i := fun i ↦ by
    have hy_K : y i ∈ K :=
      hK_eq ▸ subset_closure ⟨toWeakSpace ℝ E (x i), ⟨x i, (hx i).1, rfl⟩, rfl⟩
    have hε_le : ε ≤ ε_vec i := Finset.inf'_le ε_vec (Finset.mem_univ i)
    have hy_slice : 1 - ε_vec i ≤ y i (xStar i) := by
      have heval : y i (xStar i) = xStar i (x i) := by
        dsimp only [y, jw]
        rw [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
          StrongDual.toWeakDual_apply, dual_def]
      linarith [(hx i).2, hε_le]
    exact hslice i (y i) hy_K hy_slice
  have hx_V : toWeakSpace ℝ E (∑ i, r i • x i) ∈ V := by
    rw [← hW₀_pre, mem_preimage, show jw (toWeakSpace ℝ E (∑ i, r i • x i)) = Φ y by
      simp only [map_sum, map_smul, Φ, y]]
    exact hW_sub fun i _ ↦ hy_W i
  exact hU_eq ▸ ⟨hx_ball, hx_V⟩

/-- Strict-inequality variant of Bourgain's lemma (`1 - ε < xStar i (x i)`). -/
theorem bourgain_slice_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {U : Set E} (hUne : U.Nonempty)
    (hUopen : IsRelWeaklyOpen E (Metric.closedBall (0 : E) 1) U) :
    ∃ n : ℕ, 0 < n ∧ ∃ (xStar : Fin n → StrongDual ℝ E) (r : Fin n → ℝ) (ε : ℝ),
      (∀ i, ‖xStar i‖ = 1) ∧ 0 < ε ∧ (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      ∀ x : Fin n → E,
        (∀ i, x i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - ε < xStar i (x i)) →
        (∑ i, r i • x i) ∈ U := by
  obtain ⟨n, hn, xStar, r, ε, hxStar, hε, hr, hsum, hmem⟩ := bourgain_slice hUne hUopen
  exact ⟨n, hn, xStar, r, ε, hxStar, hε, hr, hsum,
    fun x hx ↦ hmem x fun i ↦ ⟨(hx i).1, (hx i).2.le⟩⟩

/-- `WeakSpace` open-set formulation of Bourgain's lemma: if `V ⊆ WeakSpace ℝ E` is weakly open
and meets `closedBall (0 : E) 1`, then a finite convex combination of weak slices maps into `V`. -/
theorem bourgain_slice_weakSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {V : Set (WeakSpace ℝ E)} (hV_open : IsOpen V)
    (hV_ne : (Metric.closedBall (0 : E) 1 ∩ toWeakSpace ℝ E ⁻¹' V).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ ∃ (xStar : Fin n → StrongDual ℝ E) (r : Fin n → ℝ) (ε : ℝ),
      (∀ i, ‖xStar i‖ = 1) ∧ 0 < ε ∧ (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      ∀ x : Fin n → E,
        (∀ i, x i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - ε ≤ xStar i (x i)) →
        toWeakSpace ℝ E (∑ i, r i • x i) ∈ V := by
  obtain ⟨n, hn, xStar, r, ε, hxStar, hε, hr, hsum, hmem⟩ :=
    bourgain_slice hV_ne (isRelWeaklyOpen_inter_preimage (Metric.closedBall (0 : E) 1) hV_open)
  exact ⟨n, hn, xStar, r, ε, hxStar, hε, hr, hsum, fun x hx ↦ (hmem x hx).2⟩

end BourgainSlice

/-! ### Positive and negative witnesses -/

section Witnesses

/-- On `ℝ`, the intersection `closedBall 0 1 ∩ Ioo (-1 / 2) (1 / 2)` is relatively weakly open in
the closed unit ball. -/
theorem isRelWeaklyOpen_real_closedBall_inter_Ioo :
    IsRelWeaklyOpen ℝ (Metric.closedBall (0 : ℝ) 1)
      (Metric.closedBall (0 : ℝ) 1 ∩ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  have hEq :
      Metric.closedBall (0 : ℝ) 1 ∩ Set.Ioo (-1 / 2 : ℝ) (1 / 2) =
        {x ∈ Metric.closedBall (0 : ℝ) 1 |
          ∀ _ : Unit, |(ContinuousLinearMap.id ℝ ℝ) x| < 1 / 2} := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_sep_iff, ContinuousLinearMap.coe_id', id_eq,
      forall_const, abs_lt]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> exact ⟨hx, by linarith, h2⟩
  exact hEq ▸ isRelWeaklyOpen_closedBall_lt_abs (fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) (1 / 2)

/-- Positive witness on `ℝ`: `bourgain_slice` applies to the relatively weakly open neighborhood
`closedBall 0 1 ∩ Ioo (-1 / 2) (1 / 2)`. -/
theorem bourgain_slice_real_Ioo :
    ∃ n : ℕ, 0 < n ∧ ∃ (xStar : Fin n → StrongDual ℝ ℝ) (r : Fin n → ℝ) (ε : ℝ),
      (∀ i, ‖xStar i‖ = 1) ∧ 0 < ε ∧ (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      ∀ x : Fin n → ℝ,
        (∀ i, x i ∈ Metric.closedBall (0 : ℝ) 1 ∧ 1 - ε ≤ xStar i (x i)) →
        (∑ i, r i • x i) ∈ Metric.closedBall (0 : ℝ) 1 ∩ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
  bourgain_slice ⟨(0 : ℝ), by norm_num⟩ isRelWeaklyOpen_real_closedBall_inter_Ioo

/-- Explicit two-slice witness on `ℝ`: averaging the opposite unit slices `{x ≥ 1 / 2}` and
`{-x ≥ 1 / 2}` (`n = 2`, weights `1 / 2`, `ε = 1 / 2`) lands inside
`closedBall 0 1 ∩ Ioo (-1 / 2) (1 / 2)`. -/
theorem exists_two_slice_real_Ioo :
    ∃ (xStar : Fin 2 → StrongDual ℝ ℝ) (r : Fin 2 → ℝ) (ε : ℝ),
      (∀ i, ‖xStar i‖ = 1) ∧ 0 < ε ∧ (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      ∀ x : Fin 2 → ℝ,
        (∀ i, x i ∈ Metric.closedBall (0 : ℝ) 1 ∧ 1 - ε ≤ xStar i (x i)) →
        (∑ i, r i • x i) ∈ Metric.closedBall (0 : ℝ) 1 ∩ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  let xStar : Fin 2 → StrongDual ℝ ℝ :=
    ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ]
  let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  refine ⟨xStar, r, 1 / 2, fun i ↦ by fin_cases i <;> simp [xStar], by norm_num,
    fun i ↦ by fin_cases i <;> norm_num [r], by norm_num [r], fun x hx ↦ ?_⟩
  have hx0 := hx 0; have hx1 := hx 1
  simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_id',
    id_eq, neg_apply, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hx0 hx1
  rw [show ∑ i : Fin 2, r i • x i = (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 by
    simp [Fin.sum_univ_two, r]]
  refine ⟨?_, ⟨by linarith, by linarith⟩⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- On `Fin 2 → ℝ`, the open ball `ball 0 (1 / 2)` is relatively weakly open in `closedBall 0 1`. -/
theorem isRelWeaklyOpen_ball_fin_two_real :
    IsRelWeaklyOpen (Fin 2 → ℝ) (Metric.closedBall (0 : Fin 2 → ℝ) 1)
      (Metric.ball (0 : Fin 2 → ℝ) (1 / 2)) := by
  let proj : Fin 2 → StrongDual ℝ (Fin 2 → ℝ) := fun i ↦ ContinuousLinearMap.proj i
  have hEq :
      Metric.ball (0 : Fin 2 → ℝ) (1 / 2) =
        {x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 | ∀ i : Fin 2, |proj i x| < 1 / 2} := by
    ext x
    simp only [proj, mem_ball_zero_iff, mem_closedBall_zero_iff, ContinuousLinearMap.proj_apply,
      pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2), Real.norm_eq_abs]
    refine ⟨fun hx ↦ ⟨?_, hx⟩, And.right⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ by rw [Real.norm_eq_abs]; exact (hx i).le.trans (by norm_num)
  exact hEq ▸ isRelWeaklyOpen_closedBall_lt_abs proj (1 / 2)

/-- **Necessity of convex combinations (`n > 1`)**: no single slice (`n = 1`) of the closed unit
ball can be contained in any subset `U ⊆ ball (0 : E) R` with `R ≤ 1`. -/
theorem not_single_slice_of_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {R : ℝ} (hR : R ≤ 1) (hU : U ⊆ Metric.ball (0 : E) R) :
    ¬ ∃ (xStar : Fin 1 → StrongDual ℝ E) (r : Fin 1 → ℝ) (ε : ℝ),
      (∀ i, ‖xStar i‖ = 1) ∧ 0 < ε ∧ (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      ∀ x : Fin 1 → E,
        (∀ i, x i ∈ Metric.closedBall (0 : E) 1 ∧ 1 - ε ≤ xStar i (x i)) →
        (∑ i, r i • x i) ∈ U := by
  rintro ⟨xStar, r, ε, hxStar_norm, hε_pos, -, hr_sum, hmem⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have h1_sub_δ_nonneg : 0 ≤ 1 - δ := by have hδ_le : δ ≤ 1 / 2 := min_le_right _ _; linarith
  have h1_sub_δ_lt : 1 - δ < ‖xStar 0‖ := by
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
    rw [hxStar_norm 0]; linarith
  obtain ⟨y, hy⟩ := (xStar 0).exists_mul_lt_of_lt_opNorm h1_sub_δ_nonneg h1_sub_δ_lt
  have hy_norm_pos : 0 < ‖y‖ := by
    by_contra hle
    have h0 : ‖y‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg y)
    rw [h0, norm_eq_zero.mp h0, map_zero, norm_zero, mul_zero] at hy
    exact lt_irrefl 0 hy
  let sgn : ℝ := if 0 ≤ xStar 0 y then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  let z : E := (sgn * ‖y‖⁻¹) • y
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
      abs_of_nonneg (inv_nonneg.mpr hy_norm_pos.le), inv_mul_cancel₀ hy_norm_pos.ne']
  have hz_eval : 1 - ε ≤ xStar 0 z := by
    have hsgn_mul : sgn * xStar 0 y = ‖xStar 0 y‖ := by
      dsimp only [sgn]; rw [Real.norm_eq_abs]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hzx : xStar 0 z = ‖xStar 0 y‖ * ‖y‖⁻¹ := by
      dsimp only [z]; rw [map_smul, smul_eq_mul, mul_comm sgn ‖y‖⁻¹, mul_assoc, hsgn_mul, mul_comm]
    have hlt : 1 - δ < ‖xStar 0 y‖ * ‖y‖⁻¹ := (lt_mul_inv_iff₀ hy_norm_pos).mpr hy
    linarith
  have hr0 : r 0 = 1 := by simpa using hr_sum
  have hz_in_U : (∑ i : Fin 1, r i • (fun _ : Fin 1 ↦ z) i) ∈ U :=
    hmem (fun _ ↦ z) fun i ↦ by fin_cases i; exact ⟨by simp [hz_norm], hz_eval⟩
  rw [show ∑ i : Fin 1, r i • (fun _ : Fin 1 ↦ z) i = z by simp [hr0]] at hz_in_U
  have hz_lt_R : ‖z‖ < R := mem_ball_zero_iff.mp (hU hz_in_U)
  linarith

/-- Concrete negative witness on `Fin 2 → ℝ`: the relatively weakly open unit-ball neighborhood
`ball (0 : Fin 2 → ℝ) (1 / 2)` cannot be approximated by a single slice (`n = 1`), even though
`bourgain_slice` applies to it with `n ≥ 2`. -/
theorem not_single_slice_ball_fin_two_real :
    IsRelWeaklyOpen (Fin 2 → ℝ) (Metric.closedBall (0 : Fin 2 → ℝ) 1)
        (Metric.ball (0 : Fin 2 → ℝ) (1 / 2)) ∧
      (Metric.ball (0 : Fin 2 → ℝ) (1 / 2)).Nonempty ∧
      ¬ ∃ (xStar : Fin 1 → StrongDual ℝ (Fin 2 → ℝ)) (r : Fin 1 → ℝ) (ε : ℝ),
        (∀ i, ‖xStar i‖ = 1) ∧ 0 < ε ∧ (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
        ∀ x : Fin 1 → (Fin 2 → ℝ),
          (∀ i, x i ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 ∧ 1 - ε ≤ xStar i (x i)) →
          (∑ i, r i • x i) ∈ Metric.ball (0 : Fin 2 → ℝ) (1 / 2) :=
  ⟨isRelWeaklyOpen_ball_fin_two_real,
    ⟨0, Metric.mem_ball_self (by norm_num)⟩,
    not_single_slice_of_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) Subset.rfl⟩

end Witnesses

end NormedSpace
