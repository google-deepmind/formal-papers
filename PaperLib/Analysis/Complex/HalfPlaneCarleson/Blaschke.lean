module

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.ReproducingKernel
public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality

/-!
# Half-Plane Blaschke Sequences, Blaschke Products, and Hardy Zero Theorems

Half-plane Blaschke sequences `Complex.IsHalfPlaneBlaschkeSeq`, normalized Blaschke factors
`Complex.halfPlaneBlaschkeFactor` and products `Complex.halfPlaneBlaschkeProduct` (with `b_1(s) =
(1 - s) / (1 + s)` matching `rightHalfPlaneCayleyInv 0 1`), local uniform convergence and
zero-locus realization in `Complex.HalfPlaneH2Space`, single-zero Blaschke division, Blaschke
zero necessity, and non-Blaschke criteria on arithmetic sequences and subsets of `ℕ`.

## References

* I. Chalendar, J.R. Partington, *Boundedness and compactness of weighted composition operators
  and monomial operators*, arXiv:2212.02172 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Complex

/-! ### Half-Plane Blaschke Sequences -/

section HalfPlaneBlaschkeSeq

/-- An indexed family `z : ι → ℂ` is a **half-plane Blaschke sequence** if every term lies in
`openRightHalfPlane` and `∑' i, (z i).re / (1 + ‖z i‖ ^ 2) < ∞`. -/
def IsHalfPlaneBlaschkeSeq {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ i : ι, z i ∈ openRightHalfPlane) ∧
    Summable (fun i : ι ↦ (z i).re / (1 + ‖z i‖ ^ 2))

/-- Definitional formula for `Complex.IsHalfPlaneBlaschkeSeq`. -/
theorem isHalfPlaneBlaschkeSeq_def {ι : Type*} (z : ι → ℂ) :
    IsHalfPlaneBlaschkeSeq z = ((∀ i : ι, z i ∈ openRightHalfPlane) ∧
      Summable (fun i : ι ↦ (z i).re / (1 + ‖z i‖ ^ 2))) := by
  rw [IsHalfPlaneBlaschkeSeq]

/-- Characterization of `Complex.IsHalfPlaneBlaschkeSeq`. -/
@[simp, grind =]
theorem isHalfPlaneBlaschkeSeq_iff {ι : Type*} {z : ι → ℂ} :
    IsHalfPlaneBlaschkeSeq z ↔ (∀ i : ι, z i ∈ openRightHalfPlane) ∧
      Summable (fun i : ι ↦ (z i).re / (1 + ‖z i‖ ^ 2)) := by
  rw [IsHalfPlaneBlaschkeSeq]

/-- Every term of a half-plane Blaschke sequence lies in `openRightHalfPlane`. -/
theorem IsHalfPlaneBlaschkeSeq.mem_openRightHalfPlane {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) (i : ι) : z i ∈ openRightHalfPlane :=
  (isHalfPlaneBlaschkeSeq_iff.mp hz).1 i

/-- The defining Blaschke series of a half-plane Blaschke sequence is summable. -/
theorem IsHalfPlaneBlaschkeSeq.summable {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) : Summable (fun i : ι ↦ (z i).re / (1 + ‖z i‖ ^ 2)) :=
  (isHalfPlaneBlaschkeSeq_iff.mp hz).2

/-- Any family indexed by an empty type is a half-plane Blaschke sequence. -/
theorem isHalfPlaneBlaschkeSeq_of_isEmpty {ι : Type*} [IsEmpty ι] (z : ι → ℂ) :
    IsHalfPlaneBlaschkeSeq z := isHalfPlaneBlaschkeSeq_iff.mpr ⟨isEmptyElim, summable_empty⟩

/-- Any finite family in `openRightHalfPlane` is a half-plane Blaschke sequence. -/
theorem isHalfPlaneBlaschkeSeq_of_finite {ι : Type*} [Finite ι] {z : ι → ℂ}
    (hz : ∀ i : ι, z i ∈ openRightHalfPlane) : IsHalfPlaneBlaschkeSeq z := by
  cases nonempty_fintype ι
  exact isHalfPlaneBlaschkeSeq_iff.mpr
    ⟨hz, (hasSum_fintype (fun i : ι ↦ (z i).re / (1 + ‖z i‖ ^ 2))).summable⟩

/-- Precomposing a half-plane Blaschke sequence with an injection preserves it. -/
theorem IsHalfPlaneBlaschkeSeq.comp_injective {ι ι' : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) {f : ι' → ι} (hf : Function.Injective f) :
    IsHalfPlaneBlaschkeSeq (z ∘ f) :=
  isHalfPlaneBlaschkeSeq_iff.mpr
    ⟨fun i ↦ hz.mem_openRightHalfPlane (f i), hz.summable.comp_injective hf⟩

/-- Every half-plane Blaschke sequence has countable index type. -/
theorem IsHalfPlaneBlaschkeSeq.countable {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) : Countable ι := by
  have hsupp : Function.support (fun i : ι ↦ (z i).re / (1 + ‖z i‖ ^ 2)) = Set.univ := by
    ext i; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (div_pos (mem_openRightHalfPlane_iff.mp (hz.mem_openRightHalfPlane i))
      (by positivity)).ne'
  exact Set.countable_univ_iff.mp (hsupp ▸ hz.summable.countable_support)

end HalfPlaneBlaschkeSeq

/-! ### Half-Plane Blaschke Factors, Products, and Cayley Transfer -/

section HalfPlaneBlaschkeProduct

/-- Normalized half-plane Blaschke factor `b_α(s)` for `α ∈ openRightHalfPlane`:
`b_1(s) = (1 - s) / (1 + s)` at `α = 1`, matching `rightHalfPlaneCayleyInv 0 1 s`, and
`b_α(s) = (‖1 - α ^ 2‖ / (1 - α ^ 2)) * ((s - α) / (s + conj α))` for `α ≠ 1`. -/
def halfPlaneBlaschkeFactor (α s : ℂ) : ℂ :=
  if α = 1 then (1 - s) / (1 + s)
  else ((‖1 - α ^ 2‖ : ℂ) / (1 - α ^ 2)) * ((s - α) / (s + star α))

/-- Definitional formula for `Complex.halfPlaneBlaschkeFactor`. -/
theorem halfPlaneBlaschkeFactor_def (α : ℂ) :
    halfPlaneBlaschkeFactor α = fun s : ℂ ↦
      if α = 1 then (1 - s) / (1 + s)
      else ((‖1 - α ^ 2‖ : ℂ) / (1 - α ^ 2)) * ((s - α) / (s + star α)) := by
  ext s; rw [halfPlaneBlaschkeFactor]

/-- Evaluation of `halfPlaneBlaschkeFactor` at center `α = 1`. -/
@[simp]
theorem halfPlaneBlaschkeFactor_one (s : ℂ) :
    halfPlaneBlaschkeFactor 1 s = (1 - s) / (1 + s) := by simp [halfPlaneBlaschkeFactor]

/-- Evaluation of `halfPlaneBlaschkeFactor` at center `α ≠ 1`. -/
theorem halfPlaneBlaschkeFactor_of_ne_one {α : ℂ} (hα : α ≠ 1) (s : ℂ) :
    halfPlaneBlaschkeFactor α s =
      ((‖1 - α ^ 2‖ : ℂ) / (1 - α ^ 2)) * ((s - α) / (s + star α)) := by
  simp [halfPlaneBlaschkeFactor, hα]

private lemma one_add_ne_zero_of_closedRightHalfPlane {s : ℂ}
    (hs : s ∈ closedRightHalfPlane) : 1 + s ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [add_re, one_re, zero_re] at hre; linarith [mem_closedRightHalfPlane_iff.mp hs]

private lemma add_star_ne_zero_of_mem {α s : ℂ} (hα : α ∈ openRightHalfPlane)
    (hs : s ∈ closedRightHalfPlane) : s + star α ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [add_re, Complex.star_def, conj_re, zero_re] at hre
  linarith [mem_closedRightHalfPlane_iff.mp hs, mem_openRightHalfPlane_iff.mp hα]

/-- Exact Cayley-transform identity: for `α ∈ openRightHalfPlane` and `s ∈ closedRightHalfPlane`,
`halfPlaneBlaschkeFactor α s` equals `normalizedBlaschkeFactor` transferred via
`rightHalfPlaneCayleyInv 0 1`. -/
theorem halfPlaneBlaschkeFactor_eq_normalizedBlaschkeFactor {α s : ℂ}
    (hα : α ∈ openRightHalfPlane) (hs : s ∈ closedRightHalfPlane) :
    halfPlaneBlaschkeFactor α s =
      normalizedBlaschkeFactor (rightHalfPlaneCayleyInv 0 1 α)
        (rightHalfPlaneCayleyInv 0 1 s) := by
  have h1α := one_add_ne_zero_of_closedRightHalfPlane
    (openRightHalfPlane_subset_closedRightHalfPlane hα)
  have h1s := one_add_ne_zero_of_closedRightHalfPlane hs
  by_cases hα1 : α = 1
  · subst hα1
    rw [halfPlaneBlaschkeFactor_one, show rightHalfPlaneCayleyInv 0 1 (1 : ℂ) = 0 by
      simp [rightHalfPlaneCayleyInv_apply], normalizedBlaschkeFactor_zero]
    simp [rightHalfPlaneCayleyInv_apply]
  · have ha_def : rightHalfPlaneCayleyInv 0 1 α = (1 - α) / (1 + α) := by
      simp [rightHalfPlaneCayleyInv_apply]
    have hs_def : rightHalfPlaneCayleyInv 0 1 s = (1 - s) / (1 + s) := by
      simp [rightHalfPlaneCayleyInv_apply]
    have h1mα : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    have ha_ne : rightHalfPlaneCayleyInv 0 1 α ≠ 0 := by rw [ha_def]; exact div_ne_zero h1mα h1α
    rw [halfPlaneBlaschkeFactor_of_ne_one hα1, normalizedBlaschkeFactor_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne, ha_def, hs_def, ← Complex.star_def]
    have h1sα : 1 + star α ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, one_re, Complex.star_def, conj_re, zero_re] at hre
      linarith [mem_openRightHalfPlane_iff.mp hα]
    have hsα := add_star_ne_zero_of_mem hα hs
    have hnorm_1mα : (‖1 - α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1mα)
    have hnorm_1pα : (‖1 + α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1α)
    have hsq_mα : (1 - star α) * (1 - α) = (‖1 - α‖ : ℂ) ^ 2 := by
      have h := Complex.conj_mul' (1 - α)
      rw [← Complex.star_def, star_sub, star_one] at h; exact_mod_cast h
    have h1mα2 : 1 - α ^ 2 ≠ 0 :=
      (show (1 : ℂ) - α ^ 2 = (1 - α) * (1 + α) by ring) ▸ mul_ne_zero h1mα h1α
    have hnorm_1mα2 : (‖1 - α ^ 2‖ : ℂ) = (‖1 - α‖ : ℂ) * (‖1 + α‖ : ℂ) := by
      rw [show (1 : ℂ) - α ^ 2 = (1 - α) * (1 + α) by ring, norm_mul, Complex.ofReal_mul]
    have hsub_eq : (1 - α) / (1 + α) - (1 - s) / (1 + s) =
        2 * (s - α) / ((1 + α) * (1 + s)) := by field_simp [h1α, h1s]; ring
    have hden_eq : 1 - ((1 - star α) / (1 + star α)) * ((1 - s) / (1 + s)) =
        2 * (s + star α) / ((1 + star α) * (1 + s)) := by field_simp [h1sα, h1s]; ring
    rw [norm_div, Complex.ofReal_div, hnorm_1mα2, star_div₀, star_sub, star_add, star_one,
      hsub_eq, hden_eq]
    field_simp [h1mα2, h1α, h1sα, h1s, hsα, hnorm_1mα, hnorm_1pα]
    rw [← hsq_mα]; ring

/-- On `imagAxisSet`, every half-plane Blaschke factor with center in `openRightHalfPlane` is
unimodular (`‖b_α(iω)‖ = 1`). -/
theorem norm_halfPlaneBlaschkeFactor_eq_one_of_mem_imagAxisSet {α s : ℂ}
    (hα : α ∈ openRightHalfPlane) (hs : s ∈ imagAxisSet) :
    ‖halfPlaneBlaschkeFactor α s‖ = 1 := by
  have hs_cl := imagAxisSet_subset_closedRightHalfPlane hs
  rw [halfPlaneBlaschkeFactor_eq_normalizedBlaschkeFactor hα hs_cl]
  have hstar_s : star s = -s := Complex.ext (by simp [mem_imagAxisSet_iff.mp hs]) (by simp)
  have hnorm_w : ‖rightHalfPlaneCayleyInv 0 1 s‖ = 1 := by
    simp only [rightHalfPlaneCayleyInv_apply, ofReal_one, ofReal_zero, sub_zero, norm_div]
    rw [show ‖1 - s‖ = ‖1 + s‖ from (norm_star _).symm.trans (by simp [hstar_s]),
      div_self (norm_ne_zero_iff.mpr (one_add_ne_zero_of_closedRightHalfPlane hs_cl))]
  exact norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
    (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (mem_openRightHalfPlane_iff.mp hα)) hnorm_w

/-- On `openRightHalfPlane`, `‖halfPlaneBlaschkeFactor α s‖ < 1`. -/
theorem norm_halfPlaneBlaschkeFactor_lt_one {α s : ℂ} (hα : α ∈ openRightHalfPlane)
    (hs : s ∈ openRightHalfPlane) : ‖halfPlaneBlaschkeFactor α s‖ < 1 := by
  rw [halfPlaneBlaschkeFactor_eq_normalizedBlaschkeFactor hα
    (openRightHalfPlane_subset_closedRightHalfPlane hs),
    norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
    (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (mem_openRightHalfPlane_iff.mp hs))
    (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (mem_openRightHalfPlane_iff.mp hα))

/-- On `closedRightHalfPlane`, `‖halfPlaneBlaschkeFactor α s‖ ≤ 1`. -/
theorem norm_halfPlaneBlaschkeFactor_le_one {α s : ℂ} (hα : α ∈ openRightHalfPlane)
    (hs : s ∈ closedRightHalfPlane) : ‖halfPlaneBlaschkeFactor α s‖ ≤ 1 := by
  rcases eq_or_lt_of_le (mem_closedRightHalfPlane_iff.mp hs) with hs0 | hs_pos
  · exact (norm_halfPlaneBlaschkeFactor_eq_one_of_mem_imagAxisSet hα
      (mem_imagAxisSet_iff.mpr hs0.symm)).le
  · exact (norm_halfPlaneBlaschkeFactor_lt_one hα (mem_openRightHalfPlane_iff.mpr hs_pos)).le

/-- Exact zero characterization of `halfPlaneBlaschkeFactor α` on `closedRightHalfPlane`. -/
theorem halfPlaneBlaschkeFactor_eq_zero_iff {α s : ℂ} (hα : α ∈ openRightHalfPlane)
    (hs : s ∈ closedRightHalfPlane) : halfPlaneBlaschkeFactor α s = 0 ↔ s = α := by
  have h1s := one_add_ne_zero_of_closedRightHalfPlane hs
  by_cases hα1 : α = 1
  · subst hα1
    rw [halfPlaneBlaschkeFactor_one, div_eq_zero_iff, or_iff_left h1s, sub_eq_zero, eq_comm]
  · have h1mα2 : 1 - α ^ 2 ≠ 0 :=
      (show (1 : ℂ) - α ^ 2 = (1 - α) * (1 + α) by ring) ▸ mul_ne_zero
        (sub_ne_zero.mpr (Ne.symm hα1)) (one_add_ne_zero_of_closedRightHalfPlane
          (openRightHalfPlane_subset_closedRightHalfPlane hα))
    have hfac_ne : (‖1 - α ^ 2‖ : ℂ) / (1 - α ^ 2) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1mα2)) h1mα2
    rw [halfPlaneBlaschkeFactor_of_ne_one hα1, mul_eq_zero, or_iff_right hfac_ne,
      div_eq_zero_iff, or_iff_left (add_star_ne_zero_of_mem hα hs), sub_eq_zero]

/-- Each half-plane Blaschke factor with center in `openRightHalfPlane` is holomorphic on
`openRightHalfPlane`. -/
theorem differentiableOn_halfPlaneBlaschkeFactor {α : ℂ} (hα : α ∈ openRightHalfPlane) :
    DifferentiableOn ℂ (halfPlaneBlaschkeFactor α) openRightHalfPlane := by
  by_cases hα1 : α = 1
  · subst hα1
    rw [show halfPlaneBlaschkeFactor 1 = fun s : ℂ ↦ (1 - s) / (1 + s) from
      funext halfPlaneBlaschkeFactor_one]
    exact ((differentiableOn_const 1).sub differentiableOn_id).div
      ((differentiableOn_const 1).add differentiableOn_id) fun _ hs ↦
        one_add_ne_zero_of_closedRightHalfPlane (openRightHalfPlane_subset_closedRightHalfPlane hs)
  · rw [show halfPlaneBlaschkeFactor α = fun s : ℂ ↦
        ((‖1 - α ^ 2‖ : ℂ) / (1 - α ^ 2)) * ((s - α) / (s + star α)) from
      funext (halfPlaneBlaschkeFactor_of_ne_one hα1)]
    exact (differentiableOn_const _).mul ((differentiableOn_id.sub (differentiableOn_const α)).div
      (differentiableOn_id.add (differentiableOn_const (star α))) fun _ hs ↦
        add_star_ne_zero_of_mem hα (openRightHalfPlane_subset_closedRightHalfPlane hs))

/-- Cayley transfer of Blaschke sequences: if `z` is a half-plane Blaschke sequence, then
`rightHalfPlaneCayleyInv 0 1 ∘ z` is a unit-disk Blaschke sequence (`Complex.IsBlaschkeSeq`). -/
theorem isBlaschkeSeq_rightHalfPlaneCayleyInv_of_isHalfPlaneBlaschkeSeq {ι : Type*}
    {z : ι → ℂ} (hz : IsHalfPlaneBlaschkeSeq z) :
    IsBlaschkeSeq (rightHalfPlaneCayleyInv 0 1 ∘ z) := by
  rw [isBlaschkeSeq_iff]
  have hball : ∀ i : ι, (rightHalfPlaneCayleyInv 0 1 ∘ z) i ∈ ball (0 : ℂ) 1 := fun i ↦ by
    rw [Function.comp_apply, mem_ball_zero_iff]
    exact norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
      (mem_openRightHalfPlane_iff.mp (hz.mem_openRightHalfPlane i))
  refine ⟨hball, Summable.of_nonneg_of_le (fun i ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp
    (hball i)).le) (fun i ↦ ?_) (hz.summable.mul_left 4)⟩
  let α := z i
  have hα_re : 0 < α.re := mem_openRightHalfPlane_iff.mp (hz.mem_openRightHalfPlane i)
  have h1α := one_add_ne_zero_of_closedRightHalfPlane
    (openRightHalfPlane_subset_closedRightHalfPlane (hz.mem_openRightHalfPlane i))
  let a := rightHalfPlaneCayleyInv 0 1 α
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp (hball i)
  have hnorm_sq_diff : ‖1 + α‖ ^ 2 - ‖1 - α‖ ^ 2 = 4 * α.re := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, sub_re, sub_im, zero_sub]; ring
  have hden_ge : 1 + ‖α‖ ^ 2 ≤ ‖1 + α‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]; nlinarith
  calc 1 - ‖(rightHalfPlaneCayleyInv 0 1 ∘ z) i‖
      ≤ 1 - ‖a‖ ^ 2 := by change 1 - ‖a‖ ≤ _; nlinarith [norm_nonneg a]
    _ = 4 * α.re / ‖1 + α‖ ^ 2 := by
        rw [show a = (1 - α) / (1 + α) by simp [a, rightHalfPlaneCayleyInv_apply], norm_div,
          div_pow, one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1α)), hnorm_sq_diff]
    _ ≤ 4 * α.re / (1 + ‖α‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 4 * ((z i).re / (1 + ‖z i‖ ^ 2)) := by ring

/-- The infinite half-plane Blaschke product `B_z(s) = ∏' i, b_{z_i}(s)`. -/
def halfPlaneBlaschkeProduct {ι : Type*} (z : ι → ℂ) (s : ℂ) : ℂ :=
  ∏' i : ι, halfPlaneBlaschkeFactor (z i) s

/-- Definitional formula for `Complex.halfPlaneBlaschkeProduct`. -/
theorem halfPlaneBlaschkeProduct_def {ι : Type*} (z : ι → ℂ) :
    halfPlaneBlaschkeProduct z = fun s : ℂ ↦ ∏' i : ι, halfPlaneBlaschkeFactor (z i) s := by
  ext s; rw [halfPlaneBlaschkeProduct]

/-- Pointwise evaluation formula for `Complex.halfPlaneBlaschkeProduct`. -/
@[simp]
theorem halfPlaneBlaschkeProduct_apply {ι : Type*} (z : ι → ℂ) (s : ℂ) :
    halfPlaneBlaschkeProduct z s = ∏' i : ι, halfPlaneBlaschkeFactor (z i) s := by
  rw [halfPlaneBlaschkeProduct]

/-- On `openRightHalfPlane`, `halfPlaneBlaschkeProduct z` agrees with the Cayley pullback of
`blaschkeSeqMap 1 (rightHalfPlaneCayleyInv 0 1 ∘ z)`. -/
theorem halfPlaneBlaschkeProduct_eq_blaschkeSeqMap {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i : ι, z i ∈ openRightHalfPlane) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    halfPlaneBlaschkeProduct z s =
      blaschkeSeqMap 1 (rightHalfPlaneCayleyInv 0 1 ∘ z) (rightHalfPlaneCayleyInv 0 1 s) := by
  rw [halfPlaneBlaschkeProduct_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul]
  congr 1; ext i
  exact halfPlaneBlaschkeFactor_eq_normalizedBlaschkeFactor (hz i)
    (openRightHalfPlane_subset_closedRightHalfPlane hs)

/-- Local uniform convergence of `∏' i, b_{z_i}(s)` on `openRightHalfPlane` for any half-plane
Blaschke sequence `z`. -/
theorem hasProdLocallyUniformlyOn_halfPlaneBlaschkeFactor {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) :
    HasProdLocallyUniformlyOn (fun i s ↦ halfPlaneBlaschkeFactor (z i) s)
      (halfPlaneBlaschkeProduct z) openRightHalfPlane := by
  have ha := isBlaschkeSeq_rightHalfPlaneCayleyInv_of_isHalfPlaneBlaschkeSeq hz
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_openRightHalfPlane
    fun K hK_sub hK_comp ↦ ?_
  by_cases hKe : K = ∅
  · subst hKe; rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]; exact tendstoUniformlyOn_empty
  · obtain ⟨s₀, hs₀, hmax⟩ := hK_comp.exists_isMaxOn (Set.ne_empty_iff_nonempty.mp hKe)
      ((analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one).continuousOn.mono
        fun s hs ↦ mem_openRightHalfPlane_iff.mp (hK_sub hs)).norm
    let r : ℝ := ‖rightHalfPlaneCayleyInv 0 1 s₀‖
    have hr1 : r < 1 :=
      norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (mem_openRightHalfPlane_iff.mp (hK_sub hs₀))
    have hsub : ∀ᶠ i in cofinite, ∀ s ∈ K,
        ‖halfPlaneBlaschkeFactor (z i) s - 1‖ ≤ ((1 + r) / (1 - r)) *
          (1 - ‖(rightHalfPlaneCayleyInv 0 1 ∘ z) i‖) := by
      filter_upwards [ha.2.tendsto_cofinite_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi s hs
      let a := (rightHalfPlaneCayleyInv 0 1 ∘ z) i
      let w := rightHalfPlaneCayleyInv 0 1 s
      have ha0 : a ≠ 0 := fun h0 ↦ by
        have hi' : 1 - ‖a‖ < 1 / 2 := hi; rw [h0, norm_zero, sub_zero] at hi'; linarith
      have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp (ha.1 i)
      have hden_ge : 1 - r ≤ ‖1 - star a * w‖ := by
        have htri := norm_sub_le (1 - star a * w) (-(star a * w))
        rw [show (1 - star a * w) - (-(star a * w)) = 1 by ring,
          norm_one, norm_neg, norm_mul, norm_star] at htri
        linarith [mul_le_mul ha_lt.le (hmax hs) (norm_nonneg _) zero_le_one]
      have hden_pos : 0 < ‖1 - star a * w‖ := lt_of_lt_of_le (sub_pos.mpr hr1) hden_ge
      have hunit : ‖star a / (‖a‖ : ℂ)‖ = 1 := by
        have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        rw [norm_div, norm_star, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
      have hw : ‖w‖ ≤ r := hmax hs
      have hr_nonneg : 0 ≤ r := norm_nonneg _
      have hnum_le : ‖1 + (star a / (‖a‖ : ℂ)) * w‖ ≤ 1 + r :=
        (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
      have ha_nonneg : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha_lt.le
      rw [halfPlaneBlaschkeFactor_eq_normalizedBlaschkeFactor (hz.mem_openRightHalfPlane i)
          (openRightHalfPlane_subset_closedRightHalfPlane (hK_sub hs)), norm_sub_rev]
      change ‖1 - normalizedBlaschkeFactor a w‖ ≤ ((1 + r) / (1 - r)) * (1 - ‖a‖)
      rw [one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'), norm_div,
        norm_mul, Complex.norm_of_nonneg ha_nonneg, ← Complex.star_def, div_le_iff₀ hden_pos]
      calc (1 - ‖a‖) * ‖1 + (star a / (‖a‖ : ℂ)) * w‖
          ≤ (1 - ‖a‖) * (1 + r) := mul_le_mul_of_nonneg_left hnum_le ha_nonneg
        _ = (((1 + r) / (1 - r)) * (1 - ‖a‖)) * (1 - r) := by field_simp [(sub_pos.mpr hr1).ne']
        _ ≤ (((1 + r) / (1 - r)) * (1 - ‖a‖)) * ‖1 - star a * w‖ :=
            mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (div_nonneg
              (by linarith) (sub_nonneg.mpr hr1.le)) ha_nonneg)
    have hcts : ∀ i : ι, ContinuousOn (fun s ↦ halfPlaneBlaschkeFactor (z i) s - 1) K :=
      fun i ↦ ((differentiableOn_halfPlaneBlaschkeFactor
        (hz.mem_openRightHalfPlane i)).continuousOn.mono hK_sub).sub continuousOn_const
    simpa [halfPlaneBlaschkeProduct_def] using Summable.hasProdUniformlyOn_one_add hK_comp
      (ha.2.mul_left ((1 + r) / (1 - r))) hsub hcts

/-- For every half-plane Blaschke sequence `z`, `halfPlaneBlaschkeProduct z` is holomorphic on
`openRightHalfPlane`. -/
theorem differentiableOn_halfPlaneBlaschkeProduct {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) :
    DifferentiableOn ℂ (halfPlaneBlaschkeProduct z) openRightHalfPlane :=
  (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (hasProdLocallyUniformlyOn_halfPlaneBlaschkeFactor hz)).differentiableOn
    (Eventually.of_forall fun _ ↦ DifferentiableOn.fun_finsetProd fun i _ ↦
      differentiableOn_halfPlaneBlaschkeFactor (hz.mem_openRightHalfPlane i))
    isOpen_openRightHalfPlane

/-- For every half-plane Blaschke sequence `z` and `s ∈ openRightHalfPlane`,
`‖halfPlaneBlaschkeProduct z s‖ ≤ 1`. -/
theorem norm_halfPlaneBlaschkeProduct_le_one {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    ‖halfPlaneBlaschkeProduct z s‖ ≤ 1 := by
  rw [halfPlaneBlaschkeProduct_eq_blaschkeSeqMap z hz.mem_openRightHalfPlane hs]
  let ha := isBlaschkeSeq_rightHalfPlaneCayleyInv_of_isHalfPlaneBlaschkeSeq hz
  let w : ball (0 : ℂ) 1 := ⟨rightHalfPlaneCayleyInv 0 1 s, mem_ball_zero_iff.mpr
    (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (mem_openRightHalfPlane_iff.mp hs))⟩
  simpa [coe_blaschkeSeqHInfty_apply] using
    (BoundedContinuousFunction.norm_coe_le_norm (blaschkeSeqHInfty 1 ha).val w).trans
      (norm_blaschkeSeqHInfty_le_one 1 ha)

/-- Exact interior zero locus of `halfPlaneBlaschkeProduct z`: for `s ∈ openRightHalfPlane`,
`halfPlaneBlaschkeProduct z s = 0 ↔ ∃ i, s = z i`. -/
theorem halfPlaneBlaschkeProduct_eq_zero_iff {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    halfPlaneBlaschkeProduct z s = 0 ↔ ∃ i : ι, s = z i := by
  rw [halfPlaneBlaschkeProduct_eq_blaschkeSeqMap z hz.mem_openRightHalfPlane hs]
  let ha := isBlaschkeSeq_rightHalfPlaneCayleyInv_of_isHalfPlaneBlaschkeSeq hz
  let w : ball (0 : ℂ) 1 := ⟨rightHalfPlaneCayleyInv 0 1 s, mem_ball_zero_iff.mpr
    (norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (mem_openRightHalfPlane_iff.mp hs))⟩
  have hiff := coe_blaschkeSeqHInfty_eq_zero_iff 1 ha w
  rw [coe_blaschkeSeqHInfty_apply] at hiff
  refine hiff.trans ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, by simp [w, hi]⟩⟩
  have hs1 : (1 : ℂ) + (s - (0 : ℂ)) ≠ 0 := by
    simpa [sub_zero] using one_add_ne_zero_of_closedRightHalfPlane
      (openRightHalfPlane_subset_closedRightHalfPlane hs)
  have hzi1 : (1 : ℂ) + (z i - (0 : ℂ)) ≠ 0 := by
    simpa [sub_zero] using one_add_ne_zero_of_closedRightHalfPlane
      (openRightHalfPlane_subset_closedRightHalfPlane (hz.mem_openRightHalfPlane i))
  calc s = rightHalfPlaneCayley 0 1 (rightHalfPlaneCayleyInv 0 1 s) :=
        (rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero hs1).symm
    _ = rightHalfPlaneCayley 0 1 (rightHalfPlaneCayleyInv 0 1 (z i)) := by
        simpa [w] using congrArg (rightHalfPlaneCayley 0 1) hi
    _ = z i := rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero hzi1

private lemma not_countable_openRightHalfPlane : ¬ openRightHalfPlane.Countable := by
  intro hcnt
  have hsub : Ioi (0 : ℝ) ⊆ (fun x : ℝ ↦ (x : ℂ)) ⁻¹' openRightHalfPlane := fun x hx ↦ by
    rw [mem_preimage, mem_openRightHalfPlane_iff, ofReal_re]; exact hx
  have hmk_le : Cardinal.mk (Ioi (0 : ℝ)) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr ((hcnt.preimage Complex.ofReal_injective).mono hsub)
  rw [Cardinal.mk_Ioi_real] at hmk_le
  exact not_lt_of_ge hmk_le Cardinal.aleph0_lt_continuum

/-- **Half-Plane Blaschke Zero Sufficiency**: for any half-plane Blaschke sequence `z : ι → ℂ`,
`F_z(s) = B_z(s) / (s + 1)` defines a nonzero element `F : HalfPlaneH2Space` whose zeros in
`openRightHalfPlane` are precisely `{z i : i : ι}`. -/
theorem exists_hardy_zeros_of_isHalfPlaneBlaschkeSeq {ι : Type*} {z : ι → ℂ}
    (hz : IsHalfPlaneBlaschkeSeq z) :
    ∃ F : HalfPlaneH2Space, F ≠ 0 ∧
      ∀ s ∈ openRightHalfPlane, HalfPlaneH2Space.eval F s = 0 ↔ ∃ i : ι, s = z i := by
  have hF₀ : HasHalfPlaneVerticalL2Bound (fun s ↦ halfPlaneBlaschkeProduct z s * (s + 1)⁻¹) :=
    isInHalfPlaneHardy_inv_add_one.hasHalfPlaneVerticalL2Bound.mul_of_norm_le
      (differentiableOn_halfPlaneBlaschkeProduct hz)
      (fun s hs ↦ norm_halfPlaneBlaschkeProduct_le_one hz hs)
  let F := HalfPlaneH2Space.mkOfVerticalBound hF₀
  have heval_iff : ∀ s ∈ openRightHalfPlane,
      HalfPlaneH2Space.eval F s = 0 ↔ ∃ i : ι, s = z i := fun s hs ↦ by
    have hs1 : s + 1 ≠ 0 := by
      rw [add_comm]
      exact one_add_ne_zero_of_closedRightHalfPlane
        (openRightHalfPlane_subset_closedRightHalfPlane hs)
    rw [HalfPlaneH2Space.mkOfVerticalBound_eval hF₀ hs, mul_eq_zero,
      or_iff_left (inv_ne_zero hs1)]
    exact halfPlaneBlaschkeProduct_eq_zero_iff hz hs
  refine ⟨F, fun h0 ↦ ?_, heval_iff⟩
  have hsub : openRightHalfPlane ⊆ Set.range z := fun s hs ↦ by
    obtain ⟨i, hi⟩ := (heval_iff s hs).mp (by rw [h0, HalfPlaneH2Space.eval_zero])
    exact ⟨i, hi.symm⟩
  have : Countable ι := hz.countable
  exact not_countable_openRightHalfPlane ((Set.countable_range z).mono hsub)

end HalfPlaneBlaschkeProduct

/-! ### Blaschke Zero Necessity in `HalfPlaneH2Space` -/

namespace HalfPlaneH2Space

private lemma norm_add_star_eq_norm_sub_of_mem_imagAxisSet {α s : ℂ} (hs : s ∈ imagAxisSet) :
    ‖s + star α‖ = ‖s - α‖ := by
  have hstar : star s = -s := Complex.ext (by simp [mem_imagAxisSet_iff.mp hs]) (by simp)
  calc ‖s + star α‖ = ‖star (s + star α)‖ := (norm_star _).symm
    _ = ‖-(s - α)‖ := by simp [hstar]; ring_nf
    _ = ‖s - α‖ := norm_neg _

private lemma sub_mul_I_ne_zero_of_mem {w : ℂ} (hw : w ∈ openRightHalfPlane) (ω : ℝ) :
    w - I * (ω : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [sub_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    ofReal_re, sub_zero, zero_re] at hre
  linarith [mem_openRightHalfPlane_iff.mp hw]

private lemma integrable_inv_sub_mul_canonicalExt (F : HalfPlaneH2Space) {z : ℂ}
    (hz : z ∈ openRightHalfPlane) :
    Integrable (fun ω : ℝ ↦ (z - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) volume := by
  have hae : (fun s : ℂ ↦ ⟪(reproducingKernel z : Lp ℂ 2 imagAxisMeasure) s,
      (F : Lp ℂ 2 imagAxisMeasure) s⟫_ℂ) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ (z - s)⁻¹ * canonicalExt F s := by
    filter_upwards [canonicalExt_ae_eq_coeLp (reproducingKernel z),
      canonicalExt_ae_eq_coeLp F, ae_mem_imagAxisSet] with s hk hF hs_im
    rw [← hk, ← hF,
      reproducingKernel_canonicalExt hz (imagAxisSet_subset_closedRightHalfPlane hs_im),
      RCLike.inner_apply', ← Complex.star_def, star_inv₀, star_add, star_star]
    have hstar : star s = -s := Complex.ext (by simp [mem_imagAxisSet_iff.mp hs_im]) (by simp)
    simp [hstar, sub_eq_add_neg, add_comm]
  exact integrable_imagAxisMeasure_iff.mp ((L2.integrable_inner _ _).congr hae)

/-- **Single-zero Blaschke division** in `HalfPlaneH2Space`: if `F ∈ H²(ℂ_+)` vanishes at
`α ∈ openRightHalfPlane`, then `F(s) = ((s - α) / (s + conj α)) * H(s)` for a unique
`H ∈ H²(ℂ_+)` with `‖H‖ = ‖F‖`. -/
theorem exists_div_blaschkeFactor (F : HalfPlaneH2Space) {α : ℂ}
    (hα : α ∈ openRightHalfPlane) (hFα : eval F α = 0) :
    ∃ H : HalfPlaneH2Space, ‖H‖ = ‖F‖ ∧
      (∀ s ∈ openRightHalfPlane, eval F s = ((s - α) / (s + star α)) * eval H s) ∧
      (∀ s ∈ openRightHalfPlane, s ≠ α → eval H s = ((s + star α) / (s - α)) * eval F s) := by
  let g₁ : ℂ → ℂ := fun s ↦ ((s + star α) / (s - α)) * canonicalExt F s
  have hg₁_meas : Measurable g₁ :=
    ((measurable_id.add measurable_const).div (measurable_id.sub measurable_const)).mul
      (measurable_canonicalExt F)
  have hg₁_bound : ∀ᵐ s ∂imagAxisMeasure, ‖g₁ s‖ ≤ ‖(F : Lp ℂ 2 imagAxisMeasure) s‖ := by
    filter_upwards [canonicalExt_ae_eq_coeLp F, ae_mem_imagAxisSet] with s hF hs_im
    have hden : s - α ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [sub_re, mem_imagAxisSet_iff.mp hs_im, zero_sub, zero_re] at hre
      linarith [mem_openRightHalfPlane_iff.mp hα]
    rw [show ‖g₁ s‖ = ‖(s + star α) / (s - α)‖ * ‖canonicalExt F s‖ from norm_mul _ _, norm_div,
      norm_add_star_eq_norm_sub_of_mem_imagAxisSet hs_im, div_self (norm_ne_zero_iff.mpr hden),
      one_mul, hF]
  have hg₁_memLp : MemLp g₁ 2 imagAxisMeasure :=
    (Lp.memLp (F : Lp ℂ 2 imagAxisMeasure)).mono hg₁_meas.aestronglyMeasurable hg₁_bound
  let gLp : Lp ℂ 2 imagAxisMeasure := hg₁_memLp.toLp g₁
  have hgLp_norm_le : ‖gLp‖ ≤ ‖F‖ := by
    change ‖gLp‖ ≤ ‖(F : Lp ℂ 2 imagAxisMeasure)‖; rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      ((eLpNorm_congr_ae hg₁_memLp.coeFn_toLp).trans_le
        (eLpNorm_mono_ae hg₁_meas.aestronglyMeasurable hg₁_bound))
  let H : HalfPlaneH2Space := HalfPlaneH2Space.orthogonalProjectionOnto gLp
  have hH_norm_le : ‖H‖ ≤ ‖F‖ := (ContinuousLinearMap.le_opNorm _ gLp).trans
    ((mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le HalfPlaneH2Space)
      (norm_nonneg _)).trans (by simpa using hgLp_norm_le))
  have heval_H : ∀ s₀ ∈ openRightHalfPlane, s₀ ≠ α →
      eval H s₀ = ((s₀ + star α) / (s₀ - α)) * eval F s₀ := by
    intro s₀ hs₀ hs₀α
    have hinner_eq : ⟪reproducingKernel s₀, H⟫_ℂ =
        ⟪(reproducingKernel s₀ : Lp ℂ 2 imagAxisMeasure), gLp⟫_ℂ := by
      have h1 : ⟪(reproducingKernel s₀ : Lp ℂ 2 imagAxisMeasure),
          gLp - HalfPlaneH2Space.starProjection gLp⟫_ℂ = 0 := by
        rw [← inner_conj_symm,
          Submodule.starProjection_inner_eq_zero gLp _ (reproducingKernel s₀).property, map_zero]
      rw [inner_sub_right, sub_eq_zero] at h1
      change ⟪(reproducingKernel s₀ : Lp ℂ 2 imagAxisMeasure), (H : Lp ℂ 2 imagAxisMeasure)⟫_ℂ = _
      rw [show (H : Lp ℂ 2 imagAxisMeasure) = HalfPlaneH2Space.starProjection gLp from
        (Submodule.starProjection_apply HalfPlaneH2Space gLp).symm]
      exact h1.symm
    have hae_inner : (fun s : ℂ ↦ ⟪(reproducingKernel s₀ : Lp ℂ 2 imagAxisMeasure) s,
        gLp s⟫_ℂ) =ᵐ[imagAxisMeasure]
        fun s : ℂ ↦ (s₀ - s)⁻¹ * (((s + star α) / (s - α)) * canonicalExt F s) := by
      filter_upwards [canonicalExt_ae_eq_coeLp (reproducingKernel s₀),
        hg₁_memLp.coeFn_toLp, ae_mem_imagAxisSet] with s hk hg₁_ae hs_im
      rw [← hk, reproducingKernel_canonicalExt hs₀ (imagAxisSet_subset_closedRightHalfPlane hs_im),
        hg₁_ae, RCLike.inner_apply', ← Complex.star_def, star_inv₀, star_add, star_star]
      have hstar : star s = -s := Complex.ext (by simp [mem_imagAxisSet_iff.mp hs_im]) (by simp)
      simp [g₁, hstar, sub_eq_add_neg, add_comm]
    have hpf : ∀ ω : ℝ,
        (s₀ - I * (ω : ℂ))⁻¹ * (((I * (ω : ℂ) + star α) / (I * (ω : ℂ) - α)) *
            canonicalExt F (I * (ω : ℂ))) =
          ((s₀ + star α) / (s₀ - α)) * ((s₀ - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) -
          ((α + star α) / (s₀ - α)) * ((α - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) := by
      intro ω
      have hw_α : I * (ω : ℂ) - α ≠ 0 :=
        fun h0 ↦ sub_mul_I_ne_zero_of_mem hα ω (by linear_combination -h0)
      field_simp [sub_ne_zero.mpr hs₀α, sub_mul_I_ne_zero_of_mem hs₀ ω,
        sub_mul_I_ne_zero_of_mem hα ω, hw_α]; ring
    have hα_int : ∫ ω : ℝ, (α - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ)) = 0 := by
      have h := eval_eq_integral_inv_sub_canonicalExt F hα; rw [hFα] at h
      exact (mul_eq_zero.mp h.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (inv_pos.mpr Real.two_pi_pos).ne')
    rw [← inner_reproducingKernel_left hs₀ H, hinner_eq, L2.inner_def,
      integral_congr_ae hae_inner, integral_imagAxisMeasure_eq, Complex.real_smul,
      show (fun ω : ℝ ↦ (s₀ - I * (ω : ℂ))⁻¹ * (((I * (ω : ℂ) + star α) /
        (I * (ω : ℂ) - α)) * canonicalExt F (I * (ω : ℂ)))) = _ from funext hpf,
      integral_sub ((integrable_inv_sub_mul_canonicalExt F hs₀).const_mul _)
        ((integrable_inv_sub_mul_canonicalExt F hα).const_mul _),
      integral_const_mul, integral_const_mul, hα_int, mul_zero, sub_zero, mul_left_comm,
      ← eval_eq_integral_inv_sub_canonicalExt F hs₀]
  let m : ℂ → ℂ := fun s ↦ (s - α) / (s + star α)
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane :=
    (differentiableOn_id.sub (differentiableOn_const α)).div
      (differentiableOn_id.add (differentiableOn_const (star α)))
      fun _ hs ↦ add_star_ne_zero_of_mem hα (openRightHalfPlane_subset_closedRightHalfPlane hs)
  have hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ 1 := fun s hs ↦ by
    rw [norm_div, div_le_one (norm_pos_iff.mpr
      (add_star_ne_zero_of_mem hα (openRightHalfPlane_subset_closedRightHalfPlane hs)))]
    have hsq : ‖s - α‖ ^ 2 ≤ ‖s + star α‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [sub_re, sub_im, add_re, add_im, Complex.star_def, conj_re, conj_im]
      nlinarith [mem_openRightHalfPlane_iff.mp hs, mem_openRightHalfPlane_iff.mp hα]
    nlinarith [norm_nonneg (s - α), norm_nonneg (s + star α)]
  have hF_mul : ∀ s ∈ openRightHalfPlane, eval F s = m s * eval H s := fun s hs ↦ by
    by_cases hsα : s = α
    · subst hsα; simp [m, hFα]
    · rw [heval_H s hs hsα]
      have hs_den := add_star_ne_zero_of_mem hα (openRightHalfPlane_subset_closedRightHalfPlane hs)
      dsimp only [m]; field_simp [sub_ne_zero.mpr hsα, hs_den]
  have hF_eq : F = mulBoundedHolomorphic hm_diff hm_le H :=
    ext_eval fun s hs ↦ by rw [hF_mul s hs, mulBoundedHolomorphic_eval hm_diff hm_le H hs]
  exact ⟨H, le_antisymm hH_norm_le
    (hF_eq ▸ (norm_mulBoundedHolomorphic_apply_le hm_diff hm_le H).trans_eq (one_mul _)),
    hF_mul, heval_H⟩

private lemma exists_finset_blaschkeDiv {ι : Type*} {s₀ : ℂ} (hs₀ : s₀ ∈ openRightHalfPlane)
    (J : Finset ι) {z : ι → ℂ} (hinj : Function.Injective z)
    (hz : ∀ i : ι, z i ∈ openRightHalfPlane) :
    ∀ G : HalfPlaneH2Space, (∀ i ∈ J, eval G (z i) = 0) →
      ∃ G_J : HalfPlaneH2Space, ‖G_J‖ = ‖G‖ ∧
        eval G s₀ = (∏ i ∈ J, (s₀ - z i) / (s₀ + star (z i))) * eval G_J s₀ := by
  classical
  induction J using Finset.induction_on with
  | empty => intro G _; exact ⟨G, rfl, by simp⟩
  | @insert a s ha ih =>
    intro G hG
    obtain ⟨H, hH_norm, hH_mul, hH_div⟩ :=
      exists_div_blaschkeFactor G (hz a) (hG a (Finset.mem_insert_self a s))
    obtain ⟨G_s, hGs_norm, hGs_eq⟩ := ih H fun i hi ↦ by
      rw [hH_div (z i) (hz i) (hinj.ne (fun h ↦ ha (h ▸ hi))),
        hG i (Finset.mem_insert_of_mem hi), mul_zero]
    exact ⟨G_s, hGs_norm.trans hH_norm, by rw [Finset.prod_insert ha, hH_mul s₀ hs₀, hGs_eq]; ring⟩

/-- **Half-Plane Blaschke Zero Necessity**: if `F : HalfPlaneH2Space` is nonzero and
`z : ι → ℂ` is an injective family of zeros of `F` in `openRightHalfPlane`, then `z` is a
half-plane Blaschke sequence. -/
theorem isHalfPlaneBlaschkeSeq_of_forall_eval_eq_zero {ι : Type*} {F : HalfPlaneH2Space}
    (hF : F ≠ 0) {z : ι → ℂ} (hinj : Function.Injective z)
    (hz : ∀ i : ι, z i ∈ openRightHalfPlane) (hzero : ∀ i : ι, eval F (z i) = 0) :
    IsHalfPlaneBlaschkeSeq z := by
  rw [isHalfPlaneBlaschkeSeq_iff]
  refine ⟨hz, ?_⟩
  have hnot : ¬ ∀ s ∈ openRightHalfPlane, eval F s = 0 := fun h ↦
    hF ((eq_zero_iff_forall_eval_eq_zero F).mpr h)
  push Not at hnot
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := hnot
  have hs₀_re : 0 < s₀.re := mem_openRightHalfPlane_iff.mp hs₀
  have hF_norm_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF
  have hsqrt_pos : 0 < Real.sqrt (2 * s₀.re) := Real.sqrt_pos.mpr (by linarith)
  let c₀ : ℝ := Real.sqrt (2 * s₀.re) * ‖eval F s₀‖ / ‖F‖
  have hc₀_pos : 0 < c₀ := by have : 0 < ‖eval F s₀‖ := norm_pos_iff.mpr hs₀_ne; positivity
  let K : ℝ := max 1 (‖s₀‖ ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : ℝ := 2 * s₀.re / K
  have hA_pos : 0 < A := div_pos (by linarith) hK_pos
  refine summable_of_sum_le (c := -(2 * Real.log c₀) / A)
    (fun i ↦ div_nonneg (mem_openRightHalfPlane_iff.mp (hz i)).le (by positivity)) fun J ↦ ?_
  obtain ⟨F_J, hFJ_norm, hFJ_eq⟩ := exists_finset_blaschkeDiv hs₀ J hinj hz F fun i _ ↦ hzero i
  have hev_le : ‖eval F_J s₀‖ ≤ (Real.sqrt (2 * s₀.re))⁻¹ * ‖F‖ := by
    simpa [hFJ_norm] using norm_eval_le F_J hs₀
  let r : ι → ℝ := fun i ↦ ‖(s₀ - z i) / (s₀ + star (z i))‖
  have hprod_ge : c₀ ≤ ∏ i ∈ J, r i := by
    have hnorm : ‖eval F s₀‖ = (∏ i ∈ J, r i) * ‖eval F_J s₀‖ := by rw [hFJ_eq, norm_mul, norm_prod]
    have hle : ‖eval F s₀‖ ≤ (∏ i ∈ J, r i) * ((Real.sqrt (2 * s₀.re))⁻¹ * ‖F‖) :=
      hnorm.le.trans (mul_le_mul_of_nonneg_left hev_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    dsimp only [c₀]; rw [div_le_iff₀ hF_norm_pos]
    calc Real.sqrt (2 * s₀.re) * ‖eval F s₀‖
        ≤ Real.sqrt (2 * s₀.re) * ((∏ i ∈ J, r i) * ((Real.sqrt (2 * s₀.re))⁻¹ * ‖F‖)) :=
          mul_le_mul_of_nonneg_left hle hsqrt_pos.le
      _ = (∏ i ∈ J, r i) * ‖F‖ := by field_simp [hsqrt_pos.ne']
  have hprod_exp : ∏ i ∈ J, r i ^ 2 ≤ Real.exp (-∑ i ∈ J, (1 - r i ^ 2)) := by
    calc ∏ i ∈ J, r i ^ 2
        ≤ ∏ i ∈ J, Real.exp (-(1 - r i ^ 2)) := Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
            fun i _ ↦ by linarith [Real.add_one_le_exp (-(1 - r i ^ 2))]
      _ = Real.exp (-∑ i ∈ J, (1 - r i ^ 2)) := by rw [← Real.exp_sum J _, Finset.sum_neg_distrib]
  have hlog := Real.log_le_log (sq_pos_of_pos hc₀_pos)
    (((Finset.prod_pow J 2 r).symm ▸ pow_le_pow_left₀ hc₀_pos.le hprod_ge 2).trans hprod_exp)
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
  have hterm : ∀ i : ι, A * ((z i).re / (1 + ‖z i‖ ^ 2)) ≤ 1 - r i ^ 2 := fun i ↦ by
    have hzi_re : 0 < (z i).re := mem_openRightHalfPlane_iff.mp (hz i)
    have hden_ne := add_star_ne_zero_of_mem (hz i)
      (openRightHalfPlane_subset_closedRightHalfPlane hs₀)
    have hdiff_sq : ‖s₀ + star (z i)‖ ^ 2 - ‖s₀ - z i‖ ^ 2 = 4 * s₀.re * (z i).re := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [add_re, add_im, sub_re, sub_im, Complex.star_def, conj_re, conj_im]; ring
    have hden_le : ‖s₀ + star (z i)‖ ^ 2 ≤ 2 * K * (1 + ‖z i‖ ^ 2) := by
      have hsq1 : ‖s₀ + star (z i)‖ ^ 2 ≤ (‖s₀‖ + ‖z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_add_le s₀ (star (z i))) 2
      have hsq2 : (‖s₀‖ + ‖z i‖) ^ 2 ≤ 2 * (‖s₀‖ ^ 2 + ‖z i‖ ^ 2) := by
        nlinarith [sq_nonneg (‖s₀‖ - ‖z i‖)]
      have hsq3 : ‖s₀‖ ^ 2 + ‖z i‖ ^ 2 ≤ K * (1 + ‖z i‖ ^ 2) := by
        have hK1 : 1 ≤ K := le_max_left _ _; have hKs : ‖s₀‖ ^ 2 ≤ K := le_max_right _ _
        nlinarith [sq_nonneg ‖z i‖]
      linarith
    rw [show 1 - r i ^ 2 = (4 * s₀.re * (z i).re) / ‖s₀ + star (z i)‖ ^ 2 by
      dsimp only [r]
      rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_ne)), hdiff_sq]]
    calc A * ((z i).re / (1 + ‖z i‖ ^ 2))
        = (4 * s₀.re * (z i).re) / (2 * K * (1 + ‖z i‖ ^ 2)) := by
          dsimp only [A]; field_simp [hK_pos.ne']; ring
      _ ≤ (4 * s₀.re * (z i).re) / ‖s₀ + star (z i)‖ ^ 2 := div_le_div_of_nonneg_left
          (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hden_ne)) hden_le
  calc ∑ i ∈ J, (z i).re / (1 + ‖z i‖ ^ 2)
      = (∑ i ∈ J, A * ((z i).re / (1 + ‖z i‖ ^ 2))) / A := by
        rw [← Finset.mul_sum]; field_simp [hA_pos.ne']
    _ ≤ (∑ i ∈ J, (1 - r i ^ 2)) / A :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hterm i) hA_pos.le
    _ ≤ -(2 * Real.log c₀) / A := div_le_div_of_nonneg_right (by linarith) hA_pos.le

/-- If an injective family `z : ι → ℂ` in `openRightHalfPlane` fails the Blaschke condition, then
any `F : HalfPlaneH2Space` vanishing on `z` must be identically zero. -/
theorem eq_zero_of_not_isHalfPlaneBlaschkeSeq {ι : Type*} {F : HalfPlaneH2Space}
    {z : ι → ℂ} (hinj : Function.Injective z) (hz : ¬ IsHalfPlaneBlaschkeSeq z)
    (hmem : ∀ i : ι, z i ∈ openRightHalfPlane) (hzero : ∀ i : ι, eval F (z i) = 0) :
    F = 0 := by
  by_contra hF; exact hz (isHalfPlaneBlaschkeSeq_of_forall_eval_eq_zero hF hinj hmem hzero)

end HalfPlaneH2Space

/-! ### Non-Blaschke and Positive Blaschke Sequence Criteria -/

section NonBlaschke

private lemma inv_nat_add_one_le_blaschke_term (n : ℕ) :
    (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) ≤
      ((n : ℝ) + 1 / 2 : ℂ).re / (1 + ‖((n : ℝ) + 1 / 2 : ℂ)‖ ^ 2) := by
  have hr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hre : ((n : ℝ) + 1 / 2 : ℂ).re = (n : ℝ) + 1 / 2 := by norm_num
  have hnorm : ‖((n : ℝ) + 1 / 2 : ℂ)‖ = (n : ℝ) + 1 / 2 := by
    have hcast : ((n : ℝ) + 1 / 2 : ℂ) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hre, hnorm]
  have hnum : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) + 1 / 2 := by linarith
  have hden : 1 + ((n : ℝ) + 1 / 2) ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
  calc (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))
      = ((1 / 2 : ℝ) * ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ ((n : ℝ) + 1 / 2) / (2 * ((n : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((n : ℝ) + 1 / 2) / (1 + ((n : ℝ) + 1 / 2) ^ 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hden

/-- Any subset `S : Set ℕ` whose shifted reciprocals `1 / (n + 1)` are non-summable yields a
non-Blaschke sequence `n ↦ (n : ℝ) + 1 / 2` in `openRightHalfPlane`. -/
theorem not_isHalfPlaneBlaschkeSeq_of_subset {S : Set ℕ}
    (hS : ¬ Summable (fun n : S ↦ (1 : ℝ) / ((n : ℝ) + 1))) :
    ¬ IsHalfPlaneBlaschkeSeq (fun n : S ↦ (((n : ℕ) : ℝ) + 1 / 2 : ℂ)) := fun hz ↦
  hS (by
    simpa [← mul_assoc] using (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n : S ↦ inv_nat_add_one_le_blaschke_term n.val) hz.summable).mul_left 4)

/-- The arithmetic sequence `n ↦ n + 1 / 2` in `openRightHalfPlane` is not a half-plane
Blaschke sequence. -/
theorem not_isHalfPlaneBlaschkeSeq_nat_add_half :
    ¬ IsHalfPlaneBlaschkeSeq (fun n : ℕ ↦ ((n : ℝ) + 1 / 2 : ℂ)) := by
  intro hz
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
    simpa [← mul_assoc] using (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      inv_nat_add_one_le_blaschke_term hz.summable).mul_left 4
  have hshift : (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by ext n; simp [Nat.cast_add, Nat.cast_one]
  rw [← hshift] at hnat
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp hnat)

/-- Positive geometric witness: `n ↦ (1 / 2) ^ n` is a half-plane Blaschke sequence. -/
theorem isHalfPlaneBlaschkeSeq_pow_half :
    IsHalfPlaneBlaschkeSeq (fun n : ℕ ↦ (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)) := by
  rw [isHalfPlaneBlaschkeSeq_iff]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [mem_openRightHalfPlane_iff, ofReal_re]; positivity
  · refine Summable.of_nonneg_of_le (fun n ↦ by rw [ofReal_re]; positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hden : (1 : ℝ) ≤ 1 + ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ 2 := by
      have : 0 ≤ ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ 2 := sq_nonneg _
      linarith
    rw [ofReal_re]; exact div_le_self (by positivity) hden

end NonBlaschke

end Complex

end
