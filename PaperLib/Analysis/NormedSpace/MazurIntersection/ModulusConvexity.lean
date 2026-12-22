module

public import PaperLib.Analysis.NormedSpace.MazurIntersection.Slices
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.BishopPhelps

/-!
# Unit-Sphere Modulus of Convexity, Slice Diameter Bounds, and Quantitative BPB

This module connects weak-star slice geometry
(`PaperLib.Analysis.NormedSpace.MazurIntersection.Slices`) with uniform convexity and
variational norm attainment on real normed and Banach spaces:

* `NormedSpace.sphereModulusOfConvexity`: the unit-sphere modulus of convexity
  $\delta_E^{\mathrm{sph}}(t) =
    \inf (\{1\} \cup \{1 - \|x + y\|/2 : x, y \in S(E),\, \|x - y\| \ge t\})$,
  with `le_sphereModulusOfConvexity_iff`, `modulusOfConvexity_le_sphereModulusOfConvexity`, and
  identification `sphereModulusOfConvexity_eq_modulusOfConvexity` with
  `TauCeti.modulusOfConvexity` whenever `2 ≤ Module.rank ℝ E`.
* `NormedSpace.modulusOfConvexity_le_half`: elementary upper bound
  `TauCeti.modulusOfConvexity E t ≤ t / 2` for nontrivial spaces and `0 ≤ t`.
* `NormedSpace.diam_weakStarUnitBallSlice_lt_of_modulusOfConvexity`: strict diameter bound `< t`
  for the weak-star slice determined by `(x, 1 - 2 * δ_{E*}(t / 2))` around `f ∈ unitSupportSet E x`
  when `StrongDual ℝ E` is uniformly convex.
* `NormedSpace.exists_unitSupportSet_norm_sub_lt` and
  `NormedSpace.exists_unitSupportSet_norm_sub_lt_of_norm_le_one`: quantitative
  Bishop–Phelps–Bollobás approximation theorems on real Banach spaces.

## References

* Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property*, arXiv:2404.11970 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set

namespace NormedSpace

/-! ### Unit-Sphere Modulus of Convexity and Slice Diameter Bound -/

section SphereModulus

variable (E : Type*) [SeminormedAddCommGroup E]

/-- The unit-sphere modulus of convexity: infimum of `1 - ‖x + y‖ / 2` over pairs `x, y ∈ S(E)`
with `‖x - y‖ ≥ t`, capped at `1` when the pair set is empty. -/
def sphereModulusOfConvexity (t : ℝ) : ℝ :=
  sInf (insert 1 {d | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t ≤ ‖x - y‖ ∧ d = 1 - ‖x + y‖ / 2})

variable {E}

/-- Definitional unfolding of `NormedSpace.sphereModulusOfConvexity`. -/
theorem sphereModulusOfConvexity_def (t : ℝ) :
    sphereModulusOfConvexity E t =
      sInf (insert 1 {d | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t ≤ ‖x - y‖ ∧
        d = 1 - ‖x + y‖ / 2}) := by
  rfl

private theorem sphereModulus_bddBelow (t : ℝ) :
    BddBelow (insert 1 {d | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t ≤ ‖x - y‖ ∧
      d = 1 - ‖x + y‖ / 2}) := by
  refine ⟨0, ?_⟩
  rintro d (rfl | ⟨x, y, hx, hy, -, rfl⟩)
  · norm_num
  · linarith [norm_add_le x y]

/-- Lower-bound characterization for `sphereModulusOfConvexity`. -/
theorem le_sphereModulusOfConvexity_iff {t a : ℝ} :
    a ≤ sphereModulusOfConvexity E t ↔ a ≤ 1 ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → t ≤ ‖x - y‖ → a ≤ 1 - ‖x + y‖ / 2 := by
  rw [sphereModulusOfConvexity_def,
    le_csInf_iff (sphereModulus_bddBelow t) (insert_nonempty _ _)]
  constructor
  · intro h
    exact ⟨h _ (mem_insert _ _), fun x y hx hy hxy ↦
      h _ (mem_insert_of_mem _ ⟨x, y, hx, hy, hxy, rfl⟩)⟩
  · rintro ⟨ha, h⟩ d (rfl | ⟨x, y, hx, hy, hxy, rfl⟩)
    · exact ha
    · exact h x y hx hy hxy

/-- The closed-ball modulus of convexity is always at most the unit-sphere modulus of convexity. -/
theorem modulusOfConvexity_le_sphereModulusOfConvexity (t : ℝ) :
    TauCeti.modulusOfConvexity E t ≤ sphereModulusOfConvexity E t :=
  le_sphereModulusOfConvexity_iff.2 ⟨TauCeti.modulusOfConvexity_le_one E t,
    fun _ _ hx hy hxy ↦ TauCeti.modulusOfConvexity_le E hx.le hy.le hxy⟩

end SphereModulus

section SphereModulusNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any nontrivial real normed space, `TauCeti.modulusOfConvexity E t ≤ t / 2` for all
`0 ≤ t`. -/
theorem modulusOfConvexity_le_half [Nontrivial E] {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.modulusOfConvexity E t ≤ t / 2 := by
  by_cases ht2 : t ≤ 2
  · obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
    set y : E := (1 - t) • x
    have hy : ‖y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, hx, mul_one, abs_le]
      constructor <;> linarith
    have hxy : t ≤ ‖x - y‖ := by
      have : x - y = t • x := by dsimp [y]; module
      rw [this, norm_smul, Real.norm_of_nonneg ht, hx, mul_one]
    have hmod := TauCeti.modulusOfConvexity_le E hx.le hy hxy
    have hadd : x + y = (2 - t) • x := by dsimp [y]; module
    rw [hadd, norm_smul, Real.norm_of_nonneg (by linarith), hx, mul_one] at hmod
    linarith
  · push Not at ht2
    exact (TauCeti.modulusOfConvexity_le_one E t).trans (by linarith)

private theorem exists_norm_one_ker_eq_zero_of_two_le_rank [Nontrivial E]
    (hrank : 2 ≤ Module.rank ℝ E) (h : StrongDual ℝ E) : ∃ u : E, ‖u‖ = 1 ∧ h u = 0 := by
  by_contra! hno
  have hker : LinearMap.ker (h : E →ₗ[ℝ] ℝ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hv0' : h v = 0 := hv
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    exact hno (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvnorm.le),
      inv_mul_cancel₀ hvnorm.ne']) (by rw [map_smul, smul_eq_mul, hv0', mul_zero])
  have hrank_le : Module.rank ℝ E ≤ 1 := by
    by_cases h0 : h = 0
    · obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
      exact (hno v hv (by simp [h0])).elim
    · obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero h0
      have hspan : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ {v} := by
        intro z _
        rw [Submodule.mem_span_singleton]
        refine ⟨h z / h v, ?_⟩
        have hsub : z - (h z / h v) • v ∈ LinearMap.ker (h : E →ₗ[ℝ] ℝ) := by
          simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
            smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
        rw [hker, Submodule.mem_bot, sub_eq_zero] at hsub
        exact hsub.symm
      calc Module.rank ℝ E = Module.rank ℝ (⊤ : Submodule ℝ E) := (rank_top ℝ E).symm
        _ ≤ Module.rank ℝ (Submodule.span ℝ {v}) := Submodule.rank_mono hspan
        _ ≤ 1 := (rank_span_le ({v} : Set E)).trans_eq (by simp)
  have : (2 : Cardinal) ≤ 1 := hrank.trans hrank_le
  norm_num at this

private theorem exists_pos_norm_add_smul_eq_one {x u : E} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ‖x + c • u‖ = 1 := by
  have hcont : Continuous fun s : ℝ ↦ ‖x + s • u‖ := by fun_prop
  have h0 : (fun s : ℝ ↦ ‖x + s • u‖) 0 ≤ 1 := by simpa using hx
  have h2 : 1 ≤ (fun s : ℝ ↦ ‖x + s • u‖) 2 := by
    have htri := norm_sub_norm_le ((2 : ℝ) • u) (-x)
    have heq : (2 : ℝ) • u - (-x) = x + (2 : ℝ) • u := by module
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two, hu, mul_one] at htri
    linarith
  obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc zero_le_two hcont.continuousOn ⟨h0, h2⟩
  exact ⟨c, hc.1, hceq⟩

private theorem sphereModulusOfConvexity_eq_modulusOfConvexity_of_nontrivial [Nontrivial E]
    (hrank : 2 ≤ Module.rank ℝ E) (t : ℝ) :
    sphereModulusOfConvexity E t = TauCeti.modulusOfConvexity E t := by
  refine le_antisymm ?_ (modulusOfConvexity_le_sphereModulusOfConvexity t)
  by_cases ht2 : 2 < t
  · rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt E ht2, sphereModulusOfConvexity_def]
    exact csInf_le (sphereModulus_bddBelow t) (mem_insert _ _)
  push Not at ht2
  by_cases ht0 : t ≤ 0
  · rw [TauCeti.modulusOfConvexity_eq_zero_of_nonpos E ht0]
    obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
    have hxx : 1 - ‖x + x‖ / 2 = 0 := by
      rw [← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two, hx]
      norm_num
    refine csInf_le (sphereModulus_bddBelow t) (mem_insert_of_mem _ ?_)
    exact ⟨x, x, hx, hx, by simpa using ht0, hxx.symm⟩
  push Not at ht0
  rw [TauCeti.modulusOfConvexity_eq_sInf E ht2]
  refine le_csInf ?_ ?_
  · obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
    refine ⟨1, x, -x, hx.le, by simpa using hx.le, ?_, by simp⟩
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two, hx, mul_one]
    exact ht2
  · rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    obtain ⟨h, hh1, hhn⟩ := exists_dual_vector' ℝ (x + y)
    obtain ⟨u, hu1, hu0⟩ := exists_norm_one_ker_eq_zero_of_two_le_rank hrank h
    obtain ⟨c₁, hc₁0, hc₁⟩ := exists_pos_norm_add_smul_eq_one hx hu1
    obtain ⟨c₂, hc₂0, hc₂⟩ := exists_pos_norm_add_smul_eq_one hx (by simpa using hu1 : ‖-u‖ = 1)
    obtain ⟨d₁, hd₁0, hd₁⟩ := exists_pos_norm_add_smul_eq_one hy hu1
    obtain ⟨d₂, hd₂0, hd₂⟩ := exists_pos_norm_add_smul_eq_one hy (by simpa using hu1 : ‖-u‖ = 1)
    set x₁ : E := x + c₁ • u
    set x₂ : E := x - c₂ • u
    set y₁ : E := y + d₁ • u
    set y₂ : E := y - d₂ • u
    have hx₂' : ‖x₂‖ = 1 := by simpa [x₂, smul_neg, sub_eq_add_neg] using hc₂
    have hy₂' : ‖y₂‖ = 1 := by simpa [y₂, smul_neg, sub_eq_add_neg] using hd₂
    have hnorm_sum (α β : ℝ) : ‖x + y‖ ≤ ‖(x + α • u) + (y + β • u)‖ := by
      calc ‖x + y‖ = h (x + y) := by simpa using hhn.symm
        _ = h ((x + α • u) + (y + β • u)) := by simp [hu0]
        _ ≤ |h ((x + α • u) + (y + β • u))| := le_abs_self _
        _ ≤ ‖h‖ * ‖(x + α • u) + (y + β • u)‖ := h.le_opNorm _
        _ = ‖(x + α • u) + (y + β • u)‖ := by rw [hh1, one_mul]
    have hsum12 : ‖x + y‖ ≤ ‖x₁ + y₂‖ := by
      simpa [x₁, y₂, sub_eq_add_neg, smul_neg] using hnorm_sum c₁ (-d₂)
    have hsum21 : ‖x + y‖ ≤ ‖x₂ + y₁‖ := by
      simpa [x₂, y₁, sub_eq_add_neg, smul_neg] using hnorm_sum (-c₂) d₁
    set A : ℝ := c₁ + d₂
    set B : ℝ := c₂ + d₁
    have hdiff_conv : t ≤ ‖x₁ - y₂‖ ∨ t ≤ ‖x₂ - y₁‖ := by
      by_cases hAB : A + B = 0
      · have hc₁z : c₁ = 0 := by dsimp only [A, B] at hAB; linarith
        have hd₂z : d₂ = 0 := by dsimp only [A, B] at hAB; linarith
        left
        simpa [x₁, y₂, hc₁z, hd₂z] using hxy
      · have hAB_pos : 0 < A + B := by positivity
        set μ : ℝ := B / (A + B)
        have hμ0 : 0 ≤ μ := div_nonneg (by positivity) hAB_pos.le
        have hμ1 : μ ≤ 1 := (div_le_one hAB_pos).mpr (by dsimp only [A, B]; linarith)
        have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1
        have hcomb : μ • (x₁ - y₂) + (1 - μ) • (x₂ - y₁) = x - y := by
          dsimp only [μ, A, B, x₁, x₂, y₁, y₂]
          have hsc : (B / (c₁ + d₂ + (c₂ + d₁))) * (c₁ + d₂) -
              (1 - B / (c₁ + d₂ + (c₂ + d₁))) * (c₂ + d₁) = 0 := by
            dsimp only [B]
            field_simp [show c₁ + d₂ + (c₂ + d₁) ≠ 0 from hAB]
            ring
          calc (B / (c₁ + d₂ + (c₂ + d₁))) • (x + c₁ • u - (y - d₂ • u)) +
                (1 - B / (c₁ + d₂ + (c₂ + d₁))) • (x - c₂ • u - (y + d₁ • u))
              = (x - y) + ((B / (c₁ + d₂ + (c₂ + d₁))) * (c₁ + d₂) -
                  (1 - B / (c₁ + d₂ + (c₂ + d₁))) * (c₂ + d₁)) • u := by module
            _ = x - y := by rw [hsc, zero_smul, add_zero]
        have hmax := hxy.trans (by
          calc ‖x - y‖ = ‖μ • (x₁ - y₂) + (1 - μ) • (x₂ - y₁)‖ := by rw [hcomb]
            _ ≤ ‖μ • (x₁ - y₂)‖ + ‖(1 - μ) • (x₂ - y₁)‖ := norm_add_le _ _
            _ = μ * ‖x₁ - y₂‖ + (1 - μ) * ‖x₂ - y₁‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ0, Real.norm_of_nonneg h1μ])
        by_contra! hboth
        nlinarith [mul_le_mul_of_nonneg_left hboth.1.le hμ0,
          mul_le_mul_of_nonneg_left hboth.2.le h1μ]
    rcases hdiff_conv with h12 | h21
    · have hm := csInf_le (sphereModulus_bddBelow t)
        (mem_insert_of_mem _ ⟨x₁, y₂, hc₁, hy₂', h12, rfl⟩)
      rw [← sphereModulusOfConvexity_def] at hm
      linarith only [hm, hsum12]
    · have hm := csInf_le (sphereModulus_bddBelow t)
        (mem_insert_of_mem _ ⟨x₂, y₁, hx₂', hd₁, h21, rfl⟩)
      rw [← sphereModulusOfConvexity_def] at hm
      linarith only [hm, hsum21]

/-- In any real normed space of dimension at least `2`, the unit-sphere modulus of convexity equals
the closed-ball modulus `TauCeti.modulusOfConvexity` for every `t : ℝ`. -/
theorem sphereModulusOfConvexity_eq_modulusOfConvexity (hrank : 2 ≤ Module.rank ℝ E) (t : ℝ) :
    sphereModulusOfConvexity E t = TauCeti.modulusOfConvexity E t := by
  have hnt : Nontrivial E := by
    rw [nontrivial_iff_exists_ne 0]
    by_contra! hsub
    have hss : Subsingleton E := ⟨fun a b ↦ by rw [hsub a, hsub b]⟩
    have hrank0 : Module.rank ℝ E = 0 := by
      let _ := hss
      exact rank_subsingleton' ℝ E
    rw [hrank0] at hrank
    norm_num at hrank
  exact @sphereModulusOfConvexity_eq_modulusOfConvexity_of_nontrivial E _ _ hnt hrank t

private lemma norm_sub_lt_of_gt_one_sub_two_mul_modulus
    {x : E} (hx : ‖x‖ = 1) {f g : StrongDual ℝ E} (hf : ‖f‖ = 1) (hfx : f x = 1)
    (hg : ‖g‖ ≤ 1) {s : ℝ} (hgt : 1 - 2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) s < g x) :
    ‖f - g‖ < s := by
  by_contra! hge
  have hmod := TauCeti.modulusOfConvexity_le (StrongDual ℝ E) hf.le hg hge
  have h1 : 1 - TauCeti.modulusOfConvexity (StrongDual ℝ E) s < (f + g) x / 2 := by
    simp only [add_apply, hfx]
    linarith
  have h2 : (f + g) x ≤ ‖f + g‖ :=
    (le_abs_self _).trans (((f + g).le_opNorm x).trans_eq (by rw [hx, mul_one]))
  linarith

/-- If `E*` is uniformly convex, `f ∈ unitSupportSet E x` (`‖x‖ = 1`), and `t > 0`, then the
weak-star slice at threshold `1 - 2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 2)` has
diameter strictly less than `t`. -/
theorem diam_weakStarUnitBallSlice_lt_of_modulusOfConvexity
    (huc : UniformConvexSpace (StrongDual ℝ E)) {x : E} {f : StrongDual ℝ E} (hx : ‖x‖ = 1)
    (hf : f ∈ unitSupportSet E x) {t : ℝ} (ht : 0 < t) :
    diam (weakStarUnitBallSlice E x
      (1 - 2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 2))) < t := by
  have : UniformConvexSpace (StrongDual ℝ E) := huc
  by_cases ht2 : 2 < t
  · exact (diam_weakStarUnitBallSlice_le_two x _).trans_lt ht2
  push Not at ht2
  rw [mem_unitSupportSet_iff] at hf
  set δ : ℝ := TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 2) with hδ
  have hδpos : 0 < δ := TauCeti.modulusOfConvexity_pos (StrongDual ℝ E) (half_pos ht)
  set S : Set (StrongDual ℝ E) := weakStarUnitBallSlice E x (1 - 2 * δ)
  have hfS : f ∈ S := mem_weakStarUnitBallSlice_iff.mpr ⟨hf.1.le, by rw [hf.2]; linarith⟩
  have hdist_f : ∀ g ∈ S, ‖f - g‖ < t / 2 := fun g hg ↦
    norm_sub_lt_of_gt_one_sub_two_mul_modulus hx hf.1 hf.2
      (mem_weakStarUnitBallSlice_iff.mp hg).1 (mem_weakStarUnitBallSlice_iff.mp hg).2
  have hdiam_le : diam S ≤ t := by
    refine diam_le_of_forall_dist_le ht.le fun g hg h hh ↦ ?_
    rw [dist_eq_norm]
    calc ‖g - h‖ = ‖(g - f) + (f - h)‖ := by congr 1; abel
      _ ≤ ‖g - f‖ + ‖f - h‖ := norm_add_le _ _
      _ = ‖f - g‖ + ‖f - h‖ := by rw [norm_sub_rev]
      _ ≤ t / 2 + t / 2 := add_le_add (hdist_f g hg).le (hdist_f h hh).le
      _ = t := add_halves t
  refine lt_of_le_of_ne hdiam_le fun hdiam_eq ↦ ?_
  set δ₂ : ℝ := TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 4) with hδ₂
  have hδ₂pos : 0 < δ₂ := TauCeti.modulusOfConvexity_pos (StrongDual ℝ E) (by positivity)
  set μ : ℝ := 4 / t * δ₂ with hμ
  have hμpos : 0 < μ := by positivity
  set γ : ℝ := TauCeti.modulusOfConvexity (StrongDual ℝ E) μ with hγ
  have hγpos : 0 < γ := TauCeti.modulusOfConvexity_pos (StrongDual ℝ E) hμpos
  set thr : ℝ := max (t * (1 - γ)) (t / 2) with hthr
  have hthr_lt : thr < diam S := by
    rw [hdiam_eq]
    exact max_lt (by nlinarith) (half_lt_self ht)
  have hthr0 : 0 ≤ thr := le_trans (by positivity) (le_max_right _ _)
  have hex : ∃ g ∈ S, ∃ h ∈ S, thr < dist g h := by
    by_contra! hle
    have := diam_le_of_forall_dist_le hthr0 hle
    linarith
  obtain ⟨g, hgS, h, hhS, hgh⟩ := hex
  rw [dist_eq_norm] at hgh
  have hgh_gt1 : t * (1 - γ) < ‖g - h‖ := (le_max_left _ _).trans_lt hgh
  have hgh_gt2 : t / 2 < ‖g - h‖ := (le_max_right _ _).trans_lt hgh
  set u : StrongDual ℝ E := (2 / t) • (f - g)
  set v : StrongDual ℝ E := (2 / t) • (h - f)
  have hu1 : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 / t) * ‖f - g‖ ≤ (2 / t) * (t / 2) :=
          mul_le_mul_of_nonneg_left (hdist_f g hgS).le (by positivity)
      _ = 1 := by field_simp [ht.ne']
  have hv1 : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 / t) * ‖h - f‖ = (2 / t) * ‖f - h‖ := by rw [norm_sub_rev]
      _ ≤ (2 / t) * (t / 2) := mul_le_mul_of_nonneg_left (hdist_f h hhS).le (by positivity)
      _ = 1 := by field_simp [ht.ne']
  have huv_lt : ‖u - v‖ < μ := by
    by_contra! hge
    have hmod := TauCeti.modulusOfConvexity_le (StrongDual ℝ E) hu1 hv1 hge
    have hadd : u + v = (2 / t) • (h - g) := by
      dsimp only [u, v]
      module
    have hadd_norm : ‖u + v‖ / 2 = ‖g - h‖ / t := by
      rw [hadd, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      ring
    have h1 : 1 - γ < ‖g - h‖ / t := by
      rwa [lt_div_iff₀ ht, mul_comm]
    linarith
  set m : StrongDual ℝ E := (1 / 2 : ℝ) • (g + h)
  have hfm_lt : ‖f - m‖ < δ₂ := by
    have heq : f - m = (t / 4) • (u - v) := by
      dsimp only [m, u, v]
      ext z
      simp only [sub_apply, smul_apply, add_apply, smul_eq_mul]
      field_simp [ht.ne']
      ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hμeq : (t / 4) * μ = δ₂ := by dsimp [μ]; field_simp [ht.ne']
    calc (t / 4) * ‖u - v‖ < (t / 4) * μ := mul_lt_mul_of_pos_left huv_lt (by positivity)
      _ = δ₂ := hμeq
  have hmx : 1 - δ₂ < m x := by
    have h1 : f x - m x = (f - m) x := rfl
    have h2 : (f - m) x ≤ ‖f - m‖ :=
      (le_abs_self _).trans (((f - m).le_opNorm x).trans_eq (by rw [hx, mul_one]))
    linarith [hf.2]
  have hgx1 : g x ≤ 1 :=
    (le_abs_self _).trans
      ((g.le_opNorm x).trans (by rw [hx, mul_one]; exact (mem_weakStarUnitBallSlice_iff.mp hgS).1))
  have hhx1 : h x ≤ 1 :=
    (le_abs_self _).trans
      ((h.le_opNorm x).trans (by rw [hx, mul_one]; exact (mem_weakStarUnitBallSlice_iff.mp hhS).1))
  have hmx_eq : m x = (g x + h x) / 2 := by
    simp [m]
    ring
  have hgx_gt : 1 - 2 * δ₂ < g x := by linarith
  have hhx_gt : 1 - 2 * δ₂ < h x := by linarith
  have hfg_lt : ‖f - g‖ < t / 4 :=
    norm_sub_lt_of_gt_one_sub_two_mul_modulus hx hf.1 hf.2
      (mem_weakStarUnitBallSlice_iff.mp hgS).1 hgx_gt
  have hfh_lt : ‖f - h‖ < t / 4 :=
    norm_sub_lt_of_gt_one_sub_two_mul_modulus hx hf.1 hf.2
      (mem_weakStarUnitBallSlice_iff.mp hhS).1 hhx_gt
  have hgh_lt : ‖g - h‖ < t / 2 := by
    calc ‖g - h‖ = ‖(g - f) + (f - h)‖ := by congr 1; abel
      _ ≤ ‖g - f‖ + ‖f - h‖ := norm_add_le _ _
      _ = ‖f - g‖ + ‖f - h‖ := by rw [norm_sub_rev]
      _ < t / 4 + t / 4 := add_lt_add hfg_lt hfh_lt
      _ = t / 2 := by ring
  linarith

end SphereModulusNormed

/-! ### Quantitative Bishop–Phelps–Bollobás Theorem -/

section BishopPhelpsBollobas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quantitative Bishop–Phelps–Bollobás theorem.** On a real Banach space `E`, if `‖g‖ = 1`,
`‖x‖ ≤ 1`, `0 < k < 1`, and `1 - k ^ 2 / 2 < g x`, then there exist `y : E` and
`h ∈ unitSupportSet E y` with `‖y‖ = 1`, `‖y - x‖ < k / 2`, and `‖g - h‖ ≤ 2 * k`. -/
theorem exists_unitSupportSet_norm_sub_lt [CompleteSpace E] {x : E} {g : StrongDual ℝ E}
    {k : ℝ} (hg : ‖g‖ = 1) (hx : ‖x‖ ≤ 1) (hk0 : 0 < k) (hk1 : k < 1)
    (hgx : 1 - k ^ 2 / 2 < g x) :
    ∃ y : E, ∃ h ∈ unitSupportSet E y, ‖y‖ = 1 ∧ ‖y - x‖ < k / 2 ∧ ‖g - h‖ ≤ 2 * k := by
  have hgne : g ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hg
    norm_num at hg
  have hbdd : BddAbove ((fun w : E ↦ RCLike.re (g w)) '' closedBall 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa [RCLike.re_to_real] using (le_abs_self (g w)).trans
      ((g.le_opNorm w).trans (by rw [hg, one_mul]; exact mem_closedBall_zero_iff.mp hw))
  obtain ⟨y, hyC, hyx, h₀, hh₀ne, hmax, hpos⟩ :=
    (convex_closedBall (0 : E) 1).exists_isMaxOn_re_of_bddAbove
      isClosed_closedBall.isComplete hgne hbdd hk0 hk1 (mem_closedBall_zero_iff.mpr hx)
  simp only [RCLike.re_to_real] at hyx hmax hpos
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyC
  have hyx_lt : ‖y - x‖ < k / 2 := by
    have hgy_le : g y ≤ 1 := (le_abs_self (g y)).trans ((g.le_opNorm y).trans
      (by rw [hg, one_mul]; exact hy1))
    have hk_eq : k * ‖g‖ * ‖y - x‖ = k * ‖y - x‖ := by rw [hg, mul_one]
    rw [hk_eq, map_sub] at hyx
    have hlt : k * ‖y - x‖ < k ^ 2 / 2 := by linarith
    have hsq : k ^ 2 / 2 = k * (k / 2) := by ring
    rw [hsq] at hlt
    exact lt_of_mul_lt_mul_left hlt hk0.le
  obtain ⟨c, hc0, hgc⟩ := g.exists_pos_norm_sub_ofReal_smul_le h₀ hk0.le hk1 hgne
    (fun w hw ↦ hpos w (by simpa [RCLike.re_to_real] using hw))
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgc
  rw [hg, mul_one] at hgc
  set f₀ : StrongDual ℝ E := c • h₀
  have hf₀_ne : f₀ ≠ 0 := by
    intro hf0
    have hnorm := hgc
    rw [hf0, sub_zero, hg] at hnorm
    linarith
  have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
  set h : StrongDual ℝ E := ‖f₀‖⁻¹ • f₀
  have hh_norm : ‖h‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le), inv_mul_cancel₀ hf₀_pos.ne']
  have hh_max : IsMaxOn h (closedBall 0 1) y := by
    intro w hw
    simp only [h, f₀, smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmax hw) hc0.le)
      (inv_nonneg.mpr hf₀_pos.le)
  have hhy_eq : h y = 1 := by
    have hy0 : 0 ≤ h y := by
      have h0_mem : (0 : E) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
      have h0_le : h 0 ≤ h y := hh_max h0_mem
      simpa using h0_le
    have hge : 1 ≤ h y := by
      rw [← hh_norm]
      refine ContinuousLinearMap.opNorm_le_bound h hy0 fun w ↦ ?_
      rcases eq_or_ne w 0 with rfl | hwne
      · simp
      · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
        have hpos_dir : h (‖w‖⁻¹ • w) ≤ h y := hh_max (mem_closedBall_zero_iff.mpr
          (show ‖‖w‖⁻¹ • w‖ ≤ 1 by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le),
              inv_mul_cancel₀ hwpos.ne']))
        have hneg_dir : h (-(‖w‖⁻¹ • w)) ≤ h y := hh_max (mem_closedBall_zero_iff.mpr
          (show ‖-(‖w‖⁻¹ • w)‖ ≤ 1 by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le),
              inv_mul_cancel₀ hwpos.ne']))
        rw [map_neg, map_smul, smul_eq_mul] at hneg_dir
        rw [map_smul, smul_eq_mul] at hpos_dir
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have h1 := mul_le_mul_of_nonneg_left hneg_dir hwpos.le
          have h2 : ‖w‖ * -(‖w‖⁻¹ * h w) = -h w := by field_simp [hwpos.ne']
          linarith only [h1, h2]
        · have h1 := mul_le_mul_of_nonneg_left hpos_dir hwpos.le
          have h2 : ‖w‖ * (‖w‖⁻¹ * h w) = h w := by field_simp [hwpos.ne']
          linarith only [h1, h2]
    have hle : h y ≤ 1 :=
      (le_abs_self (h y)).trans ((h.le_opNorm y).trans (by rw [hh_norm, one_mul]; exact hy1))
    linarith
  have hy_norm : ‖y‖ = 1 := by
    refine le_antisymm hy1 ?_
    have h1 := (le_abs_self (h y)).trans (h.le_opNorm y)
    rw [hh_norm, one_mul, hhy_eq] at h1
    exact h1
  have hf₀_h : ‖f₀ - h‖ ≤ k := by
    have heq : f₀ - h = (‖f₀‖ - 1) • h := by
      ext z
      simp only [h, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hf₀_pos.ne']
    rw [heq, norm_smul, Real.norm_eq_abs, hh_norm, mul_one]
    have h1 : |‖g‖ - ‖f₀‖| ≤ ‖g - f₀‖ := abs_norm_sub_norm_le g f₀
    rw [hg, abs_sub_comm] at h1
    exact h1.trans hgc
  have hgh : ‖g - h‖ ≤ 2 * k := by
    calc ‖g - h‖ = ‖(g - f₀) + (f₀ - h)‖ := by congr 1; abel
      _ ≤ ‖g - f₀‖ + ‖f₀ - h‖ := norm_add_le _ _
      _ ≤ k + k := add_le_add hgc hf₀_h
      _ = 2 * k := by ring
  exact ⟨y, h, mem_unitSupportSet_iff.mpr ⟨hh_norm, hhy_eq⟩, hy_norm, hyx_lt, hgh⟩

/-- Quantitative Bishop–Phelps–Bollobás approximation for functionals of norm at most `1`:
if `‖g‖ ≤ 1`, `‖x‖ ≤ 1`, `0 < k < 1`, and `1 - k ^ 2 / 2 < g x`, then there exist `y : E` and
`h ∈ unitSupportSet E y` with `‖y‖ = 1`, `‖y - x‖ < k / 2`, and `‖g - h‖ < 3 * k`. -/
theorem exists_unitSupportSet_norm_sub_lt_of_norm_le_one [CompleteSpace E]
    {x : E} {g : StrongDual ℝ E} {k : ℝ} (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hk0 : 0 < k) (hk1 : k < 1) (hgx : 1 - k ^ 2 / 2 < g x) :
    ∃ y : E, ∃ h ∈ unitSupportSet E y, ‖y‖ = 1 ∧ ‖y - x‖ < k / 2 ∧ ‖g - h‖ < 3 * k := by
  have hk2 : k ^ 2 / 2 < 1 / 2 := by nlinarith
  have hgpos : 0 < ‖g‖ := by
    have h1 : 1 - k ^ 2 / 2 < ‖g‖ :=
      hgx.trans_le ((le_abs_self (g x)).trans ((g.le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx)))
    linarith
  set g₁ : StrongDual ℝ E := ‖g‖⁻¹ • g
  have hg₁_norm : ‖g₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgpos.le), inv_mul_cancel₀ hgpos.ne']
  have hg₁_x : 1 - k ^ 2 / 2 < g₁ x := by
    have hnonneg : 0 ≤ g x := by linarith
    have h1 : g x ≤ g₁ x := by
      simp only [g₁, smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left hnonneg ((one_le_inv₀ hgpos).mpr hg)
    linarith
  obtain ⟨y, h, hh, hy_norm, hyx, hgh₁⟩ :=
    exists_unitSupportSet_norm_sub_lt hg₁_norm hx hk0 hk1 hg₁_x
  have hgg₁ : ‖g - g₁‖ < k := by
    have heq : g - g₁ = (‖g‖ - 1) • g₁ := by
      ext z
      simp only [g₁, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hgpos.ne']
    rw [heq, norm_smul, Real.norm_eq_abs, hg₁_norm, mul_one, abs_of_nonpos (by linarith), neg_sub]
    have hnorm_ge : 1 - k ^ 2 / 2 < ‖g‖ :=
      hgx.trans_le ((le_abs_self (g x)).trans ((g.le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx)))
    have hsq : k ^ 2 / 2 < k := by nlinarith
    linarith
  refine ⟨y, h, hh, hy_norm, hyx, ?_⟩
  calc ‖g - h‖ = ‖(g - g₁) + (g₁ - h)‖ := by congr 1; abel
    _ ≤ ‖g - g₁‖ + ‖g₁ - h‖ := norm_add_le _ _
    _ < k + 2 * k := add_lt_add_of_lt_of_le hgg₁ hgh₁
    _ = 3 * k := by ring

end BishopPhelpsBollobas

end NormedSpace
