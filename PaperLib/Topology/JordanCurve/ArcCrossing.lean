module

public import PaperLib.Topology.Circle.Geodesic
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.Path.Arc
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Topology.Path.Arc

/-!
# Maehara's Rectangle Crossing Theorem and Alternating Crosscuts on Jordan Curves

This module develops four-point cyclic pair separation on arbitrary Jordan curves together with
the interior and exterior alternating-chord crossing theorems and their sharp non-alternating
converse for planar Jordan curves:

1. **Maehara's rectangle crossing theorem (`TauCeti.exists_eq_of_mem_Icc_prod_Icc`)**: continuous
   curves `γ, δ : unitInterval → ℝ × ℝ` in `Set.Icc a b ×ˢ Set.Icc c d` joining opposite coordinate
   sides intersect, plus the `ℂ` specialization (`TauCeti.exists_eq_of_mem_Icc_reProdIm`), proved
   via `ℓ∞` normalization on `[-1, 1]²` and `TauCeti.brouwerFixedPoint_compactConvex`.
2. **Intrinsic four-point pair separation (`TauCeti.CurveSeparates`)**: `{a, b}` separates `{c, d}`
   along `C ⊆ X` when `a, b, c, d ∈ C`, `a ≠ b`, `c, d ∉ {a, b}`, and `c, d` lie in distinct
   connected components of `C \ {a, b}`, with `Circle.Separates` and `¬ JoinedIn (C \ {a, b}) c d`
   equivalences, dihedral symmetries, Hausdorff injection invariance, and four-point trichotomy.
3. **Planar interior and exterior alternating-chord crossing**: for any planar Jordan curve
   `C ⊆ ℂ` with `CurveSeparates C a b c d`, continuous paths `γ : Path a b` and `δ : Path c d` in
   `filledHull C` (or `(filledHull C \ C)ᶜ`) intersect, and open-interior crosscuts in
   `filledHull C \ C` (or `(filledHull C)ᶜ`) intersect on `Set.Ioo 0 1`.
4. **Sharp non-alternating converse and crossing `TFAE`**: for pairwise distinct `a, b, c, d ∈ C`
   with `¬ CurveSeparates C a b c d`, pulling Euclidean disc chords across Schoenflies yields
   injective interior crosscuts with disjoint closed ranges.

## Main declarations

* `TauCeti.exists_eq_of_mem_Icc_prod_Icc`, `TauCeti.range_inter_nonempty_of_mem_Icc_prod_Icc`,
  `TauCeti.exists_eq_of_mem_Icc_reProdIm`, `TauCeti.range_inter_nonempty_of_mem_Icc_reProdIm`.
* `TauCeti.CurveSeparates`, `TauCeti.curveSeparates_def`, `TauCeti.curveSeparates_iff`,
  `TauCeti.curveSeparates_swap_left`, `TauCeti.curveSeparates_swap_right`,
  `TauCeti.curveSeparates_image_homeomorph_iff`, `TauCeti.curveSeparates_of_isClosed_cover`,
  `TauCeti.curveSeparates_iff_circleSeparates`, `TauCeti.curveSeparates_iff_exists_circleSeparates`,
  `TauCeti.curveSeparates_univ_circle_iff`, `TauCeti.IsJordanCurve.curveSeparates_iff_not_joinedIn`,
  `TauCeti.IsJordanCurve.curveSeparates_tfae`, `TauCeti.IsJordanCurve.curveSeparates_comm`,
  `TauCeti.IsJordanCurve.curveSeparates_image_iff`,
  `TauCeti.IsJordanCurve.not_curveSeparates_of_curveSeparates`,
  `TauCeti.IsJordanCurve.curveSeparates_trichotomy`.
* `TauCeti.IsJordanCurve.exists_eq_of_curveSeparates_of_subset_filledHull`,
  `TauCeti.IsJordanCurve.range_inter_nonempty_of_curveSeparates_filledHull`,
  `TauCeti.IsJordanCurve.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff`,
  `TauCeti.IsJordanCurve.image_Ioo_inter_nonempty_of_curveSeparates_inside`,
  `TauCeti.IsJordanCurve.exists_eq_of_curveSeparates_compl_filledHull_sdiff`,
  `TauCeti.IsJordanCurve.range_inter_nonempty_of_curveSeparates_compl_inside`,
  `TauCeti.IsJordanCurve.exists_mem_Ioo_eq_of_curveSeparates_compl_filledHull`,
  `TauCeti.IsJordanCurve.image_Ioo_inter_nonempty_of_curveSeparates_outside`.
* `TauCeti.IsJordanCurve.exists_disjoint_path_of_not_curveSeparates`,
  `TauCeti.IsJordanCurve.curveSeparates_iff_forall_path_inter_nonempty`,
  `TauCeti.IsJordanCurve.curveSeparates_iff_forall_crosscut_inter_nonempty`,
  `TauCeti.IsJordanCurve.curveSeparates_crossing_tfae`,
  `TauCeti.curveSeparates_sphere_neg_one_one_neg_I_I`,
  `TauCeti.not_curveSeparates_sphere_neg_one_I_one_neg_I`,
  `TauCeti.exists_curveSeparates_sphere`,
  `TauCeti.exists_pairwise_ne_not_curveSeparates_sphere`,
  `TauCeti.exists_curveSeparates_crosscut_witness`.

## References

* Jing An, Christopher Henderson, Lenya Ryzhik, *Pushed, pulled and pushmi-pullyu fronts of the
  Burgers-FKPP equation*, arXiv:2108.07861 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Complex Function Metric Set Topology

/-! ### 1. Maehara's rectangle crossing theorem -/

/-- **Maehara's Rectangle Crossing Theorem**: if `γ, δ : unitInterval → ℝ × ℝ` are continuous maps
into `Set.Icc a b ×ˢ Set.Icc c d` with `(γ 0).1 = a`, `(γ 1).1 = b`, `(δ 0).2 = c`, and
`(δ 1).2 = d`, then `γ s = δ t` for some `s, t : unitInterval` (`a ≤ b` and `c ≤ d` follow
automatically from `γ 0 ∈ Set.Icc a b ×ˢ Set.Icc c d`). -/
theorem exists_eq_of_mem_Icc_prod_Icc {a b c d : ℝ} {γ δ : unitInterval → ℝ × ℝ}
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγs : ∀ s, γ s ∈ Icc a b ×ˢ Icc c d) (hδt : ∀ t, δ t ∈ Icc a b ×ˢ Icc c d)
    (hγ₀ : (γ 0).1 = a) (hγ₁ : (γ 1).1 = b) (hδ₀ : (δ 0).2 = c) (hδ₁ : (δ 1).2 = d) :
    ∃ s t : unitInterval, γ s = δ t := by
  by_contra! hne
  let τ : ℝ → unitInterval := fun u ↦ projIcc 0 1 zero_le_one ((u + 1) / 2)
  have hτ_cont : Continuous τ := by dsimp only [τ]; fun_prop
  have hτ_neg_one : τ (-1) = 0 := by ext; simp [τ]
  have hτ_one : τ 1 = 1 := by ext; norm_num [τ]
  let V₁ : ℝ × ℝ → ℝ := fun p ↦ (δ (τ p.2)).1 - (γ (τ p.1)).1
  let V₂ : ℝ × ℝ → ℝ := fun p ↦ (γ (τ p.1)).2 - (δ (τ p.2)).2
  let M : ℝ × ℝ → ℝ := fun p ↦ max |V₁ p| |V₂ p|
  have hV₁_cont : Continuous V₁ := by dsimp only [V₁]; fun_prop
  have hV₂_cont : Continuous V₂ := by dsimp only [V₂]; fun_prop
  have hM_cont : Continuous M := (continuous_abs.comp hV₁_cont).max (continuous_abs.comp hV₂_cont)
  have hM_pos : ∀ p : ℝ × ℝ, 0 < M p := fun p ↦ by
    by_contra! hle
    have hv₁ := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have hv₂ := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    exact hne (τ p.1) (τ p.2) (Prod.ext (by dsimp only [V₁] at hv₁; linarith)
      (by dsimp only [V₂] at hv₂; linarith))
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (V₁ p / M p, V₂ p / M p)
  have hF_cont : Continuous F :=
    (hV₁_cont.div hM_cont fun p ↦ (hM_pos p).ne').prodMk
      (hV₂_cont.div hM_cont fun p ↦ (hM_pos p).ne')
  let Q : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hF_maps : MapsTo F Q Q := fun p _ ↦ by
    have hp := hM_pos p
    exact ⟨abs_le.mp (by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact le_max_left _ _),
      abs_le.mp (by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact le_max_right _ _)⟩
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_conv : Convex ℝ Q := (convex_Icc (-1) 1).prod (convex_Icc (-1) 1)
  have hQ_ne : Q.Nonempty := ⟨(0, 0), by norm_num, by norm_num⟩
  obtain ⟨⟨p, _⟩, hfix⟩ := brouwerFixedPoint_compactConvex hQ_comp hQ_conv hQ_ne
    ⟨hF_maps.restrict F Q Q, hF_cont.continuousOn.mapsToRestrict hF_maps⟩
  have hFp : F p = p := congrArg Subtype.val hfix
  have hp₁ : V₁ p / M p = p.1 := congrArg Prod.fst hFp
  have hp₂ : V₂ p / M p = p.2 := congrArg Prod.snd hFp
  have hp_pos : 0 < M p := hM_pos p
  have hmax : max |p.1| |p.2| = 1 := by
    rw [← hp₁, ← hp₂, abs_div, abs_div, abs_of_pos hp_pos]
    rcases le_total |V₁ p| |V₂ p| with hle | hle
    · rw [max_eq_right (div_le_div_of_nonneg_right hle hp_pos.le), ← max_eq_right hle,
        div_self hp_pos.ne']
    · rw [max_eq_left (div_le_div_of_nonneg_right hle hp_pos.le), ← max_eq_left hle,
        div_self hp_pos.ne']
  rcases max_choice |p.1| |p.2| with hm | hm <;> rw [hm] at hmax
  · rcases abs_eq zero_le_one |>.mp hmax with hp1 | hp1
    · have hle : V₁ p ≤ 0 := by
        dsimp only [V₁]; rw [hp1, hτ_one, hγ₁]; linarith [(hδt (τ p.2)).1.2]
      linarith [div_nonpos_of_nonpos_of_nonneg hle hp_pos.le]
    · have hge : 0 ≤ V₁ p := by
        dsimp only [V₁]; rw [hp1, hτ_neg_one, hγ₀]; linarith [(hδt (τ p.2)).1.1]
      linarith [div_nonneg hge hp_pos.le]
  · rcases abs_eq zero_le_one |>.mp hmax with hp2 | hp2
    · have hle : V₂ p ≤ 0 := by
        dsimp only [V₂]; rw [hp2, hτ_one, hδ₁]; linarith [(hγs (τ p.1)).2.2]
      linarith [div_nonpos_of_nonpos_of_nonneg hle hp_pos.le]
    · have hge : 0 ≤ V₂ p := by
        dsimp only [V₂]; rw [hp2, hτ_neg_one, hδ₀]; linarith [(hγs (τ p.1)).2.1]
      linarith [div_nonneg hge hp_pos.le]

/-- Set-intersection form of Maehara's rectangle crossing theorem in `ℝ × ℝ`. -/
theorem range_inter_nonempty_of_mem_Icc_prod_Icc {a b c d : ℝ} {γ δ : unitInterval → ℝ × ℝ}
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγs : ∀ s, γ s ∈ Icc a b ×ˢ Icc c d) (hδt : ∀ t, δ t ∈ Icc a b ×ˢ Icc c d)
    (hγ₀ : (γ 0).1 = a) (hγ₁ : (γ 1).1 = b) (hδ₀ : (δ 0).2 = c) (hδ₁ : (δ 1).2 = d) :
    (range γ ∩ range δ).Nonempty := by
  obtain ⟨s, t, hst⟩ := exists_eq_of_mem_Icc_prod_Icc hγ hδ hγs hδt hγ₀ hγ₁ hδ₀ hδ₁
  exact ⟨γ s, mem_range_self s, t, hst.symm⟩

/-- Complex-plane specialization of Maehara's rectangle crossing theorem on
`Set.Icc a b ×ℂ Set.Icc c d`. -/
theorem exists_eq_of_mem_Icc_reProdIm {a b c d : ℝ} {γ δ : unitInterval → ℂ}
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγs : ∀ s, γ s ∈ Icc a b ×ℂ Icc c d) (hδt : ∀ t, δ t ∈ Icc a b ×ℂ Icc c d)
    (hγ₀ : (γ 0).re = a) (hγ₁ : (γ 1).re = b) (hδ₀ : (δ 0).im = c) (hδ₁ : (δ 1).im = d) :
    ∃ s t : unitInterval, γ s = δ t := by
  obtain ⟨s, t, hst⟩ := exists_eq_of_mem_Icc_prod_Icc
    ((continuous_re.comp hγ).prodMk (continuous_im.comp hγ))
    ((continuous_re.comp hδ).prodMk (continuous_im.comp hδ))
    (fun s ↦ hγs s) (fun t ↦ hδt t) hγ₀ hγ₁ hδ₀ hδ₁
  exact ⟨s, t, Complex.ext (congrArg Prod.fst hst) (congrArg Prod.snd hst)⟩

/-- Set-intersection form of Maehara's rectangle crossing theorem in `ℂ`. -/
theorem range_inter_nonempty_of_mem_Icc_reProdIm {a b c d : ℝ} {γ δ : unitInterval → ℂ}
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγs : ∀ s, γ s ∈ Icc a b ×ℂ Icc c d) (hδt : ∀ t, δ t ∈ Icc a b ×ℂ Icc c d)
    (hγ₀ : (γ 0).re = a) (hγ₁ : (γ 1).re = b) (hδ₀ : (δ 0).im = c) (hδ₁ : (δ 1).im = d) :
    (range γ ∩ range δ).Nonempty := by
  obtain ⟨s, t, hst⟩ := exists_eq_of_mem_Icc_reProdIm hγ hδ hγs hδt hγ₀ hγ₁ hδ₀ hδ₁
  exact ⟨γ s, mem_range_self s, t, hst.symm⟩

/-! ### 2. Intrinsic four-point pair separation on curves -/

section GeneralTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X} {a b c d : X}

/-- Intrinsic four-point pair separation along a subset `C ⊆ X`: `{a, b}` separates `{c, d}` along
`C` when `a, b, c, d ∈ C`, `a ≠ b`, `c, d ∉ {a, b}`, and `c` and `d` lie in distinct connected
components of `C \ {a, b}`. -/
def CurveSeparates (C : Set X) (a b c d : X) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧ a ≠ b ∧ c ∉ ({a, b} : Set X) ∧ d ∉ ({a, b} : Set X) ∧
    connectedComponentIn (C \ {a, b}) c ≠ connectedComponentIn (C \ {a, b}) d

/-- Definitional unfolding of `TauCeti.CurveSeparates`. -/
theorem curveSeparates_def (C : Set X) (a b c d : X) :
    CurveSeparates C a b c d =
      (a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧ a ≠ b ∧ c ∉ ({a, b} : Set X) ∧ d ∉ ({a, b} : Set X) ∧
        connectedComponentIn (C \ {a, b}) c ≠ connectedComponentIn (C \ {a, b}) d) := by
  rfl

/-- Logical characterization of `TauCeti.CurveSeparates`. -/
@[simp, grind =]
theorem curveSeparates_iff :
    CurveSeparates C a b c d ↔
      a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧ a ≠ b ∧ c ∉ ({a, b} : Set X) ∧ d ∉ ({a, b} : Set X) ∧
        connectedComponentIn (C \ {a, b}) c ≠ connectedComponentIn (C \ {a, b}) d := by
  rfl

/-- First curve-membership projection from `CurveSeparates`. -/
theorem CurveSeparates.mem_first (h : CurveSeparates C a b c d) : a ∈ C := h.1

/-- Second curve-membership projection from `CurveSeparates`. -/
theorem CurveSeparates.mem_second (h : CurveSeparates C a b c d) : b ∈ C := h.2.1

/-- Third curve-membership projection from `CurveSeparates`. -/
theorem CurveSeparates.mem_third (h : CurveSeparates C a b c d) : c ∈ C := h.2.2.1

/-- Fourth curve-membership projection from `CurveSeparates`. -/
theorem CurveSeparates.mem_fourth (h : CurveSeparates C a b c d) : d ∈ C := h.2.2.2.1

/-- If `{a, b}` separates `{c, d}` along `C`, then `a ≠ b`. -/
theorem CurveSeparates.ne_left (h : CurveSeparates C a b c d) : a ≠ b := h.2.2.2.2.1

/-- If `{a, b}` separates `{c, d}` along `C`, then `c ∉ {a, b}`. -/
theorem CurveSeparates.notMem_pair_left (h : CurveSeparates C a b c d) :
    c ∉ ({a, b} : Set X) := h.2.2.2.2.2.1

/-- If `{a, b}` separates `{c, d}` along `C`, then `d ∉ {a, b}`. -/
theorem CurveSeparates.notMem_pair_right (h : CurveSeparates C a b c d) :
    d ∉ ({a, b} : Set X) := h.2.2.2.2.2.2.1

/-- Connected-component non-equality projection from `CurveSeparates`. -/
theorem CurveSeparates.connectedComponentIn_ne (h : CurveSeparates C a b c d) :
    connectedComponentIn (C \ {a, b}) c ≠ connectedComponentIn (C \ {a, b}) d := h.2.2.2.2.2.2.2

/-- If `{a, b}` separates `{c, d}` along `C`, then `c ≠ d`. -/
theorem CurveSeparates.ne_right (h : CurveSeparates C a b c d) : c ≠ d :=
  fun hcd ↦ h.connectedComponentIn_ne (hcd ▸ rfl)

/-- If `{a, b}` separates `{c, d}` along `C`, then `a, b, c, d` are pairwise distinct. -/
theorem CurveSeparates.pairwise_ne (h : CurveSeparates C a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hc := h.notMem_pair_left; have hd := h.notMem_pair_right
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hc hd
  exact ⟨h.ne_left, Ne.symm hc.1, Ne.symm hd.1, Ne.symm hc.2, Ne.symm hd.2, h.ne_right⟩

/-- Swapping `a` and `b` preserves `CurveSeparates`. -/
theorem curveSeparates_swap_left (C : Set X) (a b c d : X) :
    CurveSeparates C b a c d ↔ CurveSeparates C a b c d := by
  simp only [curveSeparates_iff, pair_comm b a, ne_comm (a := b) (b := a)]; tauto

/-- Swapping `c` and `d` preserves `CurveSeparates`. -/
theorem curveSeparates_swap_right (C : Set X) (a b c d : X) :
    CurveSeparates C a b d c ↔ CurveSeparates C a b c d := by
  simp only [curveSeparates_iff, ne_comm (a := connectedComponentIn (C \ {a, b}) d)]; tauto

/-- Closed-arc cover criterion for `CurveSeparates`: if `C = A ∪ B` for closed sets `A, B` with
`A ∩ B ⊆ {a, b}`, `a, b ∈ C` distinct, `c ∈ A \ {a, b}`, and `d ∈ B \ {a, b}`, then `{a, b}`
separates `{c, d}` along `C`. -/
theorem curveSeparates_of_isClosed_cover {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = C) (hinter : A ∩ B ⊆ {a, b}) (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (hcA : c ∈ A) (hc : c ∉ ({a, b} : Set X)) (hdB : d ∈ B) (hd : d ∉ ({a, b} : Set X)) :
    CurveSeparates C a b c d := by
  have hcC : c ∈ C := hAB ▸ Or.inl hcA
  have hdC : d ∈ C := hAB ▸ Or.inr hdB
  refine ⟨ha, hb, hcC, hdC, hab, hc, hd, fun heq ↦ ?_⟩
  have hd_mem : d ∈ connectedComponentIn (C \ {a, b}) c := heq ▸ mem_connectedComponentIn ⟨hdC, hd⟩
  have hcov : connectedComponentIn (C \ {a, b}) c ⊆ A ∪ B :=
    (connectedComponentIn_subset _ _).trans (sdiff_subset.trans hAB.ge)
  obtain ⟨z, hzcomp, hzA, hzB⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    A B hA hB hcov ⟨c, mem_connectedComponentIn ⟨hcC, hc⟩, hcA⟩ ⟨d, hd_mem, hdB⟩
  exact (connectedComponentIn_subset _ _ hzcomp).2 (hinter ⟨hzA, hzB⟩)

/-- An ambient homeomorphism `e : X ≃ₜ Y` preserves `CurveSeparates`. -/
theorem CurveSeparates.image_homeomorph (h : CurveSeparates C a b c d) (e : X ≃ₜ Y) :
    CurveSeparates (e '' C) (e a) (e b) (e c) (e d) := by
  obtain ⟨ha, hb, hc, hd, hab, hcab, hdab, hcomp⟩ := h
  have hsdiff : e '' C \ {e a, e b} = e '' (C \ {a, b}) := by
    rw [← image_pair, image_sdiff e.injective]
  have hc_mem : c ∈ C \ {a, b} := ⟨hc, hcab⟩
  have hd_mem : d ∈ C \ {a, b} := ⟨hd, hdab⟩
  refine ⟨mem_image_of_mem e ha, mem_image_of_mem e hb, mem_image_of_mem e hc,
    mem_image_of_mem e hd, e.injective.ne hab, ?_, ?_, ?_⟩
  · rwa [← image_pair, e.injective.mem_set_image]
  · rwa [← image_pair, e.injective.mem_set_image]
  · rw [hsdiff, ← e.image_connectedComponentIn hc_mem,
      ← e.image_connectedComponentIn hd_mem, e.injective.image_injective.ne_iff]
    exact hcomp

/-- `CurveSeparates` is invariant under ambient homeomorphisms `e : X ≃ₜ Y`. -/
theorem curveSeparates_image_homeomorph_iff (e : X ≃ₜ Y) :
    CurveSeparates (e '' C) (e a) (e b) (e c) (e d) ↔ CurveSeparates C a b c d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_homeomorph e⟩
  have h' := h.image_homeomorph e.symm
  have himg : e.symm '' (e '' C) = C := e.symm_image_image C
  rwa [himg, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] at h'

/-! #### Equivalence with `Circle.Separates`, symmetries, and trichotomy on Jordan curves -/

private lemma image_jordanParam_connectedComponentIn (e : C ≃ₜ Circle) {u v x : Circle}
    (hx : x ∈ ({u, v} : Set Circle)ᶜ) :
    jordanParam e '' connectedComponentIn ({u, v}ᶜ) x =
      connectedComponentIn (C \ {jordanParam e u, jordanParam e v}) (jordanParam e x) := by
  set g := jordanParam e
  have hinj : Injective g := jordanParam_injective e
  have hsdiff : g '' ({u, v} : Set Circle)ᶜ = C \ {g u, g v} := by
    rw [compl_eq_univ_sdiff, image_sdiff hinj, image_univ, range_jordanParam, image_pair]
  refine Subset.antisymm
    ((isPreconnected_connectedComponentIn.image _
      (continuous_jordanParam e).continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩
      (hsdiff ▸ image_mono (connectedComponentIn_subset _ _))) ?_
  set K := connectedComponentIn (C \ {g u, g v}) (g x)
  have hK_sub : K ⊆ g '' ({u, v} : Set Circle)ᶜ := hsdiff ▸ connectedComponentIn_subset _ _
  have hK_range : K ⊆ range g := hK_sub.trans (image_subset_range _ _)
  have hpre : IsPreconnected (g ⁻¹' K) := by
    rw [← (isInducing_jordanParam e).isPreconnected_image, image_preimage_eq_of_subset hK_range]
    exact isPreconnected_connectedComponentIn
  have hx_pre : x ∈ g ⁻¹' K := mem_connectedComponentIn (hsdiff ▸ mem_image_of_mem g hx)
  have hpre_sub : g ⁻¹' K ⊆ ({u, v} : Set Circle)ᶜ := fun w hw ↦ by
    obtain ⟨y, hy, hyw⟩ := hK_sub hw; exact hinj hyw ▸ hy
  calc
    K = g '' (g ⁻¹' K) := (image_preimage_eq_of_subset hK_range).symm
    _ ⊆ g '' connectedComponentIn ({u, v}ᶜ) x :=
      image_mono (hpre.subset_connectedComponentIn hx_pre hpre_sub)

/-- **Circle-homeomorphism characterization of `CurveSeparates`**: for `e : C ≃ₜ Circle` and
`a, b, c, d ∈ C`, `{a, b}` separates `{c, d}` along `C` iff `{e ⟨a, ha⟩, e ⟨b, hb⟩}` separates
`{e ⟨c, hc⟩, e ⟨d, hd⟩}` on `Circle`. -/
theorem curveSeparates_iff_circleSeparates (e : C ≃ₜ Circle) (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) (hd : d ∈ C) :
    CurveSeparates C a b c d ↔
      Circle.Separates (e ⟨a, ha⟩) (e ⟨b, hb⟩) (e ⟨c, hc⟩) (e ⟨d, hd⟩) := by
  set u := e ⟨a, ha⟩; set v := e ⟨b, hb⟩; set x := e ⟨c, hc⟩; set y := e ⟨d, hd⟩
  have hne_iff {p q : X} (hp : p ∈ C) (hq : q ∈ C) : p ≠ q ↔ e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ :=
    ⟨fun h heq ↦ h (congrArg Subtype.val (e.injective heq)), fun h heq ↦ h (by subst heq; rfl)⟩
  have hpair_iff {p : X} (hp : p ∈ C) :
      p ∉ ({a, b} : Set X) ↔ e ⟨p, hp⟩ ∉ ({u, v} : Set Circle) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact and_congr (hne_iff hp ha) (hne_iff hp hb)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have huv := (hne_iff ha hb).mp h.ne_left
    have hx := (hpair_iff hc).mp h.notMem_pair_left
    have hy := (hpair_iff hd).mp h.notMem_pair_right
    rw [Circle.separates_iff_connectedComponentIn_compl_pair_ne huv hx hy]
    intro heq; apply h.connectedComponentIn_ne
    have h₁ := image_jordanParam_connectedComponentIn e (u := u) (v := v) hx
    have h₂ := image_jordanParam_connectedComponentIn e (u := u) (v := v) hy
    simp only [u, v, jordanParam_apply_apply] at h₁ h₂
    rw [← h₁, ← h₂, heq]
  · refine ⟨ha, hb, hc, hd, (hne_iff ha hb).mpr h.ne_left,
      (hpair_iff hc).mpr h.notMem_pair_left, (hpair_iff hd).mpr h.notMem_pair_right, ?_⟩
    have hne := (Circle.separates_iff_connectedComponentIn_compl_pair_ne
      h.ne_left h.notMem_pair_left h.notMem_pair_right).mp h
    have h₁ := image_jordanParam_connectedComponentIn e (u := u) (v := v) h.notMem_pair_left
    have h₂ := image_jordanParam_connectedComponentIn e (u := u) (v := v) h.notMem_pair_right
    simp only [u, v, x, y, jordanParam_apply_apply] at h₁ h₂
    rw [← h₁, ← h₂]
    exact (jordanParam_injective e).image_injective.ne hne

/-- Existential-membership circle characterization of `CurveSeparates` for `e : C ≃ₜ Circle`. -/
theorem curveSeparates_iff_exists_circleSeparates (e : C ≃ₜ Circle) :
    CurveSeparates C a b c d ↔
      ∃ (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C),
        Circle.Separates (e ⟨a, ha⟩) (e ⟨b, hb⟩) (e ⟨c, hc⟩) (e ⟨d, hd⟩) :=
  ⟨fun h ↦ ⟨h.mem_first, h.mem_second, h.mem_third, h.mem_fourth,
    (curveSeparates_iff_circleSeparates e h.mem_first h.mem_second h.mem_third h.mem_fourth).mp h⟩,
    fun ⟨ha, hb, hc, hd, hsep⟩ ↦ (curveSeparates_iff_circleSeparates e ha hb hc hd).mpr hsep⟩

/-- On `Set.univ : Set Circle`, `CurveSeparates` coincides with `Circle.Separates`. -/
theorem curveSeparates_univ_circle_iff (u₁ u₂ v₁ v₂ : Circle) :
    CurveSeparates (univ : Set Circle) u₁ u₂ v₁ v₂ ↔ Circle.Separates u₁ u₂ v₁ v₂ := by
  simpa using curveSeparates_iff_circleSeparates (Homeomorph.Set.univ Circle)
    (mem_univ u₁) (mem_univ u₂) (mem_univ v₁) (mem_univ v₂)

/-- **Path-component characterization of `CurveSeparates` on a Jordan curve**: for `a, b, c, d ∈ C`
on `hC : IsJordanCurve C`, `{a, b}` separates `{c, d}` along `C` iff `a ≠ b`, `c, d ∉ {a, b}`, and
`¬ JoinedIn (C \ {a, b}) c d`. -/
theorem IsJordanCurve.curveSeparates_iff_not_joinedIn (hC : IsJordanCurve C) (ha : a ∈ C)
    (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) :
    CurveSeparates C a b c d ↔
      a ≠ b ∧ c ∉ ({a, b} : Set X) ∧ d ∉ ({a, b} : Set X) ∧ ¬ JoinedIn (C \ {a, b}) c d := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  rw [curveSeparates_iff_circleSeparates e ha hb hc hd]
  set u := e ⟨a, ha⟩; set v := e ⟨b, hb⟩; set x := e ⟨c, hc⟩; set y := e ⟨d, hd⟩
  refine ⟨fun h ↦ ?_, fun ⟨hab, hcab, hdab, hnot⟩ ↦ ?_⟩
  · have hsep := (curveSeparates_iff_circleSeparates e ha hb hc hd).mpr h
    refine ⟨hsep.ne_left, hsep.notMem_pair_left, hsep.notMem_pair_right, fun ⟨γ, hγ⟩ ↦ ?_⟩
    exact hsep.connectedComponentIn_ne (connectedComponentIn_eq <|
      (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
        (range_subset_iff.mpr hγ) ⟨1, γ.target⟩)
  · have huv : u ≠ v := fun heq ↦ hab (congrArg Subtype.val (e.injective heq))
    have hnot_pair {p : X} (hp : p ∈ C) (hpab : p ∉ ({a, b} : Set X)) :
        e ⟨p, hp⟩ ∉ ({u, v} : Set Circle) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpab ⊢
      exact ⟨fun heq ↦ hpab.1 (congrArg Subtype.val (e.injective heq)),
        fun heq ↦ hpab.2 (congrArg Subtype.val (e.injective heq))⟩
    rw [Circle.separates_iff_not_joinedIn_compl_pair huv (hnot_pair hc hcab) (hnot_pair hd hdab)]
    intro ⟨γ, hγ⟩; apply hnot
    refine ⟨(γ.map (continuous_jordanParam e)).cast
      (jordanParam_apply_apply e hc).symm (jordanParam_apply_apply e hd).symm, fun t ↦ ?_⟩
    simp only [Path.cast_coe, Path.map_coe, comp_apply]
    have hmemC : jordanParam e (γ t) ∈ C :=
      (range_jordanParam e).subset (mem_range_self (f := jordanParam e) (γ t))
    have ht : γ t ∉ ({u, v} : Set Circle) := hγ t
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
    refine ⟨hmemC, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun heq ↦ ht.1 (jordanParam_injective e (heq.trans (jordanParam_apply_apply e ha).symm)),
      fun heq ↦ ht.2 (jordanParam_injective e (heq.trans (jordanParam_apply_apply e hb).symm))⟩

/-- Equivalence of `CurveSeparates`, `Circle.Separates` along `e : C ≃ₜ Circle`, connected-component
separation in `C \ {a, b}`, and path-component separation `¬ JoinedIn (C \ {a, b}) c d`. -/
theorem IsJordanCurve.curveSeparates_tfae (e : C ≃ₜ Circle) (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) (hd : d ∈ C) :
    List.TFAE
      [CurveSeparates C a b c d,
        Circle.Separates (e ⟨a, ha⟩) (e ⟨b, hb⟩) (e ⟨c, hc⟩) (e ⟨d, hd⟩),
        a ≠ b ∧ c ∉ ({a, b} : Set X) ∧ d ∉ ({a, b} : Set X) ∧
          connectedComponentIn (C \ {a, b}) c ≠ connectedComponentIn (C \ {a, b}) d,
        a ≠ b ∧ c ∉ ({a, b} : Set X) ∧ d ∉ ({a, b} : Set X) ∧
          ¬ JoinedIn (C \ {a, b}) c d] := by
  have hC : IsJordanCurve C := isJordanCurve_iff.mpr ⟨e⟩
  refine List.tfae_of_forall (b := CurveSeparates C a b c d) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (curveSeparates_iff_circleSeparates e ha hb hc hd).symm
  · simp [curveSeparates_iff, ha, hb, hc, hd]
  · exact (hC.curveSeparates_iff_not_joinedIn ha hb hc hd).symm

/-- **Pair-exchange symmetry on a Jordan curve**: `{a, b}` separates `{c, d}` along `C` iff `{c, d}`
separates `{a, b}` along `C`. -/
theorem IsJordanCurve.curveSeparates_comm (hC : IsJordanCurve C) :
    CurveSeparates C a b c d ↔ CurveSeparates C c d a b := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  rw [curveSeparates_iff_exists_circleSeparates e, curveSeparates_iff_exists_circleSeparates e]
  exact ⟨fun ⟨ha, hb, hc, hd, hsep⟩ ↦ ⟨hc, hd, ha, hb, (Circle.separates_comm _ _ _ _).mp hsep⟩,
    fun ⟨hc, hd, ha, hb, hsep⟩ ↦ ⟨ha, hb, hc, hd, (Circle.separates_comm _ _ _ _).mpr hsep⟩⟩

/-- **Invariance of `CurveSeparates` under continuous injections into Hausdorff spaces**. -/
theorem IsJordanCurve.curveSeparates_image_iff [T2Space Y] (hC : IsJordanCurve C) {g : X → Y}
    (hg : ContinuousOn g C) (hgi : InjOn g C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hd : d ∈ C) :
    CurveSeparates (g '' C) (g a) (g b) (g c) (g d) ↔ CurveSeparates C a b c d := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  have hcomp : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let φ : C ≃ₜ g '' C :=
    Continuous.homeoOfEquivCompactToT2 (f := hgi.bijOn_image.equiv g)
      (hg.mapsToRestrict hgi.bijOn_image.mapsTo)
  let e' : g '' C ≃ₜ Circle := φ.symm.trans e
  have heval (x : X) (hx : x ∈ C) : e' ⟨g x, mem_image_of_mem g hx⟩ = e ⟨x, hx⟩ := by
    have hφ : φ ⟨x, hx⟩ = ⟨g x, mem_image_of_mem g hx⟩ := rfl
    simp [e', ← hφ]
  rw [curveSeparates_iff_circleSeparates e' (mem_image_of_mem g ha) (mem_image_of_mem g hb)
    (mem_image_of_mem g hc) (mem_image_of_mem g hd),
    curveSeparates_iff_circleSeparates e ha hb hc hd,
    heval a ha, heval b hb, heval c hc, heval d hd]

/-- Forward transport of `CurveSeparates` along a continuous injection on `C` into a `T2Space`. -/
theorem CurveSeparates.image [T2Space Y] (h : CurveSeparates C a b c d) (hC : IsJordanCurve C)
    {g : X → Y} (hg : ContinuousOn g C) (hgi : InjOn g C) :
    CurveSeparates (g '' C) (g a) (g b) (g c) (g d) :=
  (hC.curveSeparates_image_iff hg hgi h.mem_first h.mem_second h.mem_third h.mem_fourth).mpr h

private lemma circle_not_separates_swap_of_separates {u₁ u₂ u₃ u₄ : Circle}
    (h : Circle.Separates u₁ u₂ u₃ u₄) : ¬ Circle.Separates u₁ u₃ u₂ u₄ := by
  rw [Circle.separates_iff] at h ⊢
  rintro (⟨h123, h341⟩ | ⟨h143, h321⟩)
  · rcases h with ⟨h132, _⟩ | ⟨h142, _⟩
    · exact h123.asymm h132.rotate
    · exact (h123.trans h341.rotate.rotate).asymm h142.rotate
  · rcases h with ⟨h132, h241⟩ | ⟨_, h231⟩
    · exact (h132.trans h241.rotate.rotate).asymm h143.rotate
    · exact h231.asymm h321.rotate.rotate

private lemma circle_separates_of_angleDiff_lt {u x y z : Circle}
    (h₀ : 0 < Circle.angleDiff u x) (hxy : Circle.angleDiff u x < Circle.angleDiff u y)
    (hyz : Circle.angleDiff u y < Circle.angleDiff u z) :
    Circle.Separates u y x z :=
  Circle.separates_iff.mpr <| Or.inl
    ⟨Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨h₀, hxy⟩,
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨h₀.trans hxy, hyz⟩).rotate⟩

/-- **Mutual exclusivity of four-point pair separation on a Jordan curve**: if `{a, b}` separates
`{c, d}` along `C`, then neither `{a, c}` separates `{b, d}` nor `{a, d}` separates `{b, c}`. -/
theorem IsJordanCurve.not_curveSeparates_of_curveSeparates (hC : IsJordanCurve C)
    (h : CurveSeparates C a b c d) :
    ¬ CurveSeparates C a c b d ∧ ¬ CurveSeparates C a d b c := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  have ha := h.mem_first; have hb := h.mem_second; have hc := h.mem_third; have hd := h.mem_fourth
  have hsep := (curveSeparates_iff_circleSeparates e ha hb hc hd).mp h
  refine ⟨fun hac ↦ circle_not_separates_swap_of_separates hsep
    ((curveSeparates_iff_circleSeparates e ha hc hb hd).mp hac), fun had ↦ ?_⟩
  exact circle_not_separates_swap_of_separates ((Circle.separates_swap_right _ _ _ _).mpr hsep)
    ((curveSeparates_iff_circleSeparates e ha hd hb hc).mp had)

/-- **Four-point trichotomy on a Jordan curve**: for any four pairwise distinct points
`a, b, c, d ∈ C` on a Jordan curve `C`, `{a, b}` separates `{c, d}`, or `{a, c}` separates
`{b, d}`, or `{a, d}` separates `{b, c}` along `C` (mutually exclusively). -/
theorem IsJordanCurve.curveSeparates_trichotomy (hC : IsJordanCurve C) (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) (hd : d ∈ C) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    CurveSeparates C a b c d ∨ CurveSeparates C a c b d ∨ CurveSeparates C a d b c := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  rw [curveSeparates_iff_circleSeparates e ha hb hc hd,
    curveSeparates_iff_circleSeparates e ha hc hb hd,
    curveSeparates_iff_circleSeparates e ha hd hb hc]
  set u₁ := e ⟨a, ha⟩; set u₂ := e ⟨b, hb⟩; set u₃ := e ⟨c, hc⟩; set u₄ := e ⟨d, hd⟩
  have hθ₂ : 0 < Circle.angleDiff u₁ u₂ :=
    Circle.angleDiff_pos fun h ↦ hab (congrArg Subtype.val (e.injective h))
  have hθ₃ : 0 < Circle.angleDiff u₁ u₃ :=
    Circle.angleDiff_pos fun h ↦ hac (congrArg Subtype.val (e.injective h))
  have hθ₄ : 0 < Circle.angleDiff u₁ u₄ :=
    Circle.angleDiff_pos fun h ↦ had (congrArg Subtype.val (e.injective h))
  have hne_angle {x y : Circle} (hxy : x ≠ y) :
      Circle.angleDiff u₁ x ≠ Circle.angleDiff u₁ y := fun heq ↦ hxy <| by
    rw [← Circle.exp_angleDiff_mul (x := u₁) (y := x),
      ← Circle.exp_angleDiff_mul (x := u₁) (y := y), heq]
  have h₂₃ : u₂ ≠ u₃ := fun h ↦ hbc (congrArg Subtype.val (e.injective h))
  have h₂₄ : u₂ ≠ u₄ := fun h ↦ hbd (congrArg Subtype.val (e.injective h))
  have h₃₄ : u₃ ≠ u₄ := fun h ↦ hcd (congrArg Subtype.val (e.injective h))
  rcases lt_or_gt_of_ne (hne_angle h₂₃) with h23 | h32 <;>
    rcases lt_or_gt_of_ne (hne_angle h₂₄) with h24 | h42 <;>
    rcases lt_or_gt_of_ne (hne_angle h₃₄) with h34 | h43
  · exact Or.inr (Or.inl (circle_separates_of_angleDiff_lt hθ₂ h23 h34))
  · exact Or.inr (Or.inr (circle_separates_of_angleDiff_lt hθ₂ h24 h43))
  · exfalso; linarith
  · exact Or.inl ((Circle.separates_swap_right _ _ _ _).mp
      (circle_separates_of_angleDiff_lt hθ₄ h42 h23))
  · exact Or.inl (circle_separates_of_angleDiff_lt hθ₃ h32 h24)
  · exfalso; linarith
  · exact Or.inr (Or.inr ((Circle.separates_swap_right _ _ _ _).mp
      (circle_separates_of_angleDiff_lt hθ₃ h34 h42)))
  · exact Or.inr (Or.inl ((Circle.separates_swap_right _ _ _ _).mp
      (circle_separates_of_angleDiff_lt hθ₄ h43 h32)))

end GeneralTopology

/-! ### 3. Angular normalization on the unit disc and interior alternating-chord crossing -/

private lemma strictMono_if_le {f g : ℝ → ℝ} {c : ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hfg : f c = g c) : StrictMono fun x ↦ if x ≤ c then f x else g x :=
  hf.ite' hg (fun _ _ hxy hy ↦ hxy.le.trans hy)
    fun _ _ hx hy _ ↦ (hf.monotone hx).trans_lt (hfg ▸ hg (not_le.mp hy))

private noncomputable def fourNodeInterp (θ₁ θ₂ θ₃ x : ℝ) : ℝ :=
  if x ≤ θ₁ then Real.pi + Real.pi / 2 / θ₁ * x
  else if x ≤ θ₂ then 3 * Real.pi / 2 + Real.pi / 2 / (θ₂ - θ₁) * (x - θ₁)
  else if x ≤ θ₃ then 2 * Real.pi + Real.pi / 2 / (θ₃ - θ₂) * (x - θ₂)
  else 5 * Real.pi / 2 + Real.pi / 2 / (2 * Real.pi - θ₃) * (x - θ₃)

private lemma continuous_fourNodeInterp {θ₁ θ₂ θ₃ : ℝ} (h₀₁ : 0 < θ₁) (h₁₂ : θ₁ < θ₂)
    (h₂₃ : θ₂ < θ₃) : Continuous (fourNodeInterp θ₁ θ₂ θ₃) := by
  have hc₃ : Continuous fun x : ℝ ↦
      if x ≤ θ₃ then 2 * Real.pi + Real.pi / 2 / (θ₃ - θ₂) * (x - θ₂)
      else 5 * Real.pi / 2 + Real.pi / 2 / (2 * Real.pi - θ₃) * (x - θ₃) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ by
      subst hx; rw [div_mul_cancel₀ _ (sub_pos.mpr h₂₃).ne']; ring
  have hc₂ : Continuous fun x : ℝ ↦
      if x ≤ θ₂ then 3 * Real.pi / 2 + Real.pi / 2 / (θ₂ - θ₁) * (x - θ₁)
      else if x ≤ θ₃ then 2 * Real.pi + Real.pi / 2 / (θ₃ - θ₂) * (x - θ₂)
      else 5 * Real.pi / 2 + Real.pi / 2 / (2 * Real.pi - θ₃) * (x - θ₃) :=
    Continuous.if_le (by fun_prop) hc₃ continuous_id continuous_const fun x hx ↦ by
      subst hx; simp only [h₂₃.le, ↓reduceIte]; rw [div_mul_cancel₀ _ (sub_pos.mpr h₁₂).ne']; ring
  refine Continuous.if_le (by fun_prop) hc₂ continuous_id continuous_const fun x hx ↦ ?_
  subst hx; simp only [h₁₂.le, ↓reduceIte]; rw [div_mul_cancel₀ _ h₀₁.ne']; ring

private lemma strictMono_fourNodeInterp {θ₁ θ₂ θ₃ : ℝ} (h₀₁ : 0 < θ₁) (h₁₂ : θ₁ < θ₂)
    (h₂₃ : θ₂ < θ₃) (h₃π : θ₃ < 2 * Real.pi) : StrictMono (fourNodeInterp θ₁ θ₂ θ₃) := by
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hm {c d a : ℝ} (hd : 0 < d) : StrictMono fun x : ℝ ↦ c + Real.pi / 2 / d * (x - a) :=
    fun x y hxy ↦ by linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) (div_pos hpi2 hd)]
  have hm₁ : StrictMono fun x : ℝ ↦ Real.pi + Real.pi / 2 / θ₁ * x :=
    fun x y hxy ↦ by linarith [mul_lt_mul_of_pos_left hxy (div_pos hpi2 h₀₁)]
  have hs₃ := strictMono_if_le
    (hm (c := 2 * Real.pi) (a := θ₂) (sub_pos.mpr h₂₃))
    (hm (c := 5 * Real.pi / 2) (a := θ₃) (sub_pos.mpr h₃π)) (c := θ₃)
    (by rw [div_mul_cancel₀ _ (sub_pos.mpr h₂₃).ne']; ring)
  have hs₂ := strictMono_if_le
    (hm (c := 3 * Real.pi / 2) (a := θ₁) (sub_pos.mpr h₁₂)) hs₃ (c := θ₂)
    (by simp only [h₂₃.le, ↓reduceIte]; rw [div_mul_cancel₀ _ (sub_pos.mpr h₁₂).ne']; ring)
  exact strictMono_if_le hm₁ hs₂ (c := θ₁)
    (by simp only [h₁₂.le, ↓reduceIte]; rw [div_mul_cancel₀ _ h₀₁.ne']; ring)

private lemma fourNodeInterp_nodes {θ₁ θ₂ θ₃ : ℝ} (h₀₁ : 0 < θ₁) (h₁₂ : θ₁ < θ₂)
    (h₂₃ : θ₂ < θ₃) (h₃π : θ₃ < 2 * Real.pi) :
    fourNodeInterp θ₁ θ₂ θ₃ 0 = Real.pi ∧
    fourNodeInterp θ₁ θ₂ θ₃ θ₁ = 3 * Real.pi / 2 ∧
    fourNodeInterp θ₁ θ₂ θ₃ θ₂ = 2 * Real.pi ∧
    fourNodeInterp θ₁ θ₂ θ₃ θ₃ = 5 * Real.pi / 2 ∧
    fourNodeInterp θ₁ θ₂ θ₃ (2 * Real.pi) = 3 * Real.pi := by
  refine ⟨by simp [fourNodeInterp, h₀₁.le], ?_, ?_, ?_, ?_⟩
  · simp only [fourNodeInterp, le_rfl, ↓reduceIte]; rw [div_mul_cancel₀ _ h₀₁.ne']; ring
  · simp only [fourNodeInterp, not_le.mpr h₁₂, le_rfl, ↓reduceIte]
    rw [div_mul_cancel₀ _ (sub_pos.mpr h₁₂).ne']; ring
  · simp only [fourNodeInterp, not_le.mpr (h₁₂.trans h₂₃), not_le.mpr h₂₃, le_rfl, ↓reduceIte]
    rw [div_mul_cancel₀ _ (sub_pos.mpr h₂₃).ne']; ring
  · simp only [fourNodeInterp, not_le.mpr ((h₁₂.trans h₂₃).trans h₃π),
      not_le.mpr (h₂₃.trans h₃π), not_le.mpr h₃π, ↓reduceIte]
    rw [div_mul_cancel₀ _ (sub_pos.mpr h₃π).ne']; ring

private lemma exists_disc_cardinal_homeomorph {u₁ u₂ v₁ v₂ : Circle}
    (h₁ : Circle.IsStrictCyclicTriple u₁ v₁ u₂) (h₂ : Circle.IsStrictCyclicTriple u₂ v₂ u₁) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z : ℂ, ‖Φ z‖ = ‖z‖) ∧
      Φ (u₁ : ℂ) = -1 ∧ Φ (u₂ : ℂ) = 1 ∧ Φ (v₁ : ℂ) = -I ∧ Φ (v₂ : ℂ) = I := by
  set w₁ : Circle := u₁⁻¹ * v₁; set w₂ : Circle := u₁⁻¹ * u₂; set w₃ : Circle := u₁⁻¹ * v₂
  have hw₁₂ : Circle.IsStrictCyclicTriple 1 w₁ w₂ := by
    simpa [w₁, w₂] using (Circle.isStrictCyclicTriple_mul_left u₁⁻¹ u₁ v₁ u₂).mpr h₁
  have hw₂₃ : Circle.IsStrictCyclicTriple 1 w₂ w₃ := by
    simpa [w₂, w₃] using (Circle.isStrictCyclicTriple_mul_left u₁⁻¹ u₁ u₂ v₂).mpr h₂.rotate.rotate
  set θ₁ := Circle.angleDiff 1 w₁; set θ₂ := Circle.angleDiff 1 w₂; set θ₃ := Circle.angleDiff 1 w₃
  obtain ⟨h₀₁, h₁₂⟩ := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hw₁₂
  obtain ⟨_, h₂₃⟩ := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hw₂₃
  have h₃π : θ₃ < 2 * Real.pi := Circle.angleDiff_lt_two_pi 1 w₃
  obtain ⟨hφ0, hφ1, hφ2, hφ3, hφ2π⟩ := fourNodeInterp_nodes h₀₁ h₁₂ h₂₃ h₃π
  let h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let φ : ℝ → ℝ := fourNodeInterp θ₁ θ₂ θ₃
  have hφ_cont : Continuous φ := continuous_fourNodeInterp h₀₁ h₁₂ h₂₃
  have hφ_mono : StrictMono φ := strictMono_fourNodeInterp h₀₁ h₁₂ h₂₃ h₃π
  let ψ₀ : ℝ → Circle := fun x ↦ Circle.exp (φ x)
  have hψ₀_per : ψ₀ 0 = ψ₀ (2 * Real.pi) := by
    dsimp only [ψ₀, φ]
    rw [hφ0, hφ2π, show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring, Circle.exp_add_two_pi]
  let ψ_add : AddCircle (2 * Real.pi) → Circle := AddCircle.liftIco (2 * Real.pi) 0 ψ₀
  have hψ_add_cont : Continuous ψ_add :=
    AddCircle.liftIco_zero_continuous hψ₀_per (Circle.exp.continuous.comp hφ_cont).continuousOn
  have hψ_add_bij : Bijective ψ_add := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · let xa := AddCircle.equivIco (2 * Real.pi) 0 a
      let xb := AddCircle.equivIco (2 * Real.pi) 0 b
      have hxa : (xa : ℝ) ∈ Ico 0 (2 * Real.pi) := by simpa using xa.property
      have hxb : (xb : ℝ) ∈ Ico 0 (2 * Real.pi) := by simpa using xb.property
      have ha_coe := AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0) (y := a)
      have hb_coe := AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0) (y := b)
      have ha_eq : ψ_add a = Circle.exp (φ xa) := by
        dsimp only [ψ_add, ψ₀]; rw [← ha_coe, AddCircle.liftIco_zero_coe_apply hxa]
      have hb_eq : ψ_add b = Circle.exp (φ xb) := by
        dsimp only [ψ_add, ψ₀]; rw [← hb_coe, AddCircle.liftIco_zero_coe_apply hxb]
      rw [ha_eq, hb_eq] at hab
      have hφa : φ xa ∈ Ico Real.pi (3 * Real.pi) :=
        ⟨by linarith [hφ_mono.monotone hxa.1], by linarith [hφ_mono hxa.2]⟩
      have hφb : φ xb ∈ Ico Real.pi (3 * Real.pi) :=
        ⟨by linarith [hφ_mono.monotone hxb.1], by linarith [hφ_mono hxb.2]⟩
      have hx_eq := hφ_mono.injective (Circle.exp_injOn_Ico (by linarith) hφa hφb hab)
      rw [← ha_coe, ← hb_coe, hx_eq]
    · have hy_mem : Complex.arg (y : ℂ) + 2 * Real.pi ∈ Icc (φ 0) (φ (2 * Real.pi)) := by
        dsimp only [φ]; rw [hφ0, hφ2π]
        exact ⟨by linarith [Complex.neg_pi_lt_arg (y : ℂ)], by linarith [Complex.arg_le_pi (y : ℂ)]⟩
      obtain ⟨x, hx, hφx⟩ :=
        intermediate_value_Icc Real.two_pi_pos.le hφ_cont.continuousOn hy_mem
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · refine ⟨(0 : ℝ), ?_⟩
        dsimp only [ψ_add, ψ₀]
        rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, Real.two_pi_pos⟩]
        have h3 : φ (2 * Real.pi) = φ 0 + 2 * Real.pi := by dsimp only [φ]; linarith
        rw [h3] at hφx
        have harg : φ 0 = Complex.arg (y : ℂ) := by linarith
        rw [harg, Circle.exp_arg]
      · refine ⟨(x : AddCircle (2 * Real.pi)), ?_⟩
        dsimp only [ψ_add, ψ₀]
        rw [AddCircle.liftIco_zero_coe_apply ⟨hx.1, hx_lt⟩, hφx, Circle.exp_add_two_pi,
          Circle.exp_arg]
  let σ : Circle ≃ₜ Circle :=
    ((Homeomorph.mulLeft u₁⁻¹).trans AddCircle.homeomorphCircle'.symm).trans
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ_add hψ_add_bij) hψ_add_cont)
  let σ_sph : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    (Circle.homeomorphSphere.symm.trans σ).trans Circle.homeomorphSphere
  have heval_angle (w : Circle) {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi))
      (hexp : Circle.exp θ = u₁⁻¹ * w) : σ_sph.sphereCone (w : ℂ) = (Circle.exp (φ θ) : ℂ) := by
    have hcone : σ_sph.sphereCone (w : ℂ) = (σ w : ℂ) := by
      simpa [σ_sph] using σ_sph.sphereCone_apply_coe (Circle.homeomorphSphere w)
    have hsymm : AddCircle.homeomorphCircle'.symm (u₁⁻¹ * w) = (θ : AddCircle (2 * Real.pi)) :=
      AddCircle.homeomorphCircle'.injective <| by
        rw [AddCircle.homeomorphCircle'.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk,
          hexp]
    have hσw : σ w = Circle.exp (φ θ) := by
      have hdef : σ w = ψ_add (AddCircle.homeomorphCircle'.symm (u₁⁻¹ * w)) := rfl
      rw [hdef, hsymm]
      exact AddCircle.liftIco_zero_coe_apply hθ
    rw [hcone, hσw]
  refine ⟨σ_sph.sphereCone, σ_sph.norm_sphereCone_apply, ?_, ?_, ?_, ?_⟩
  · rw [heval_angle u₁ ⟨le_rfl, Real.two_pi_pos⟩ (by simp)]
    dsimp only [φ]; rw [hφ0, Circle.coe_exp, Complex.exp_pi_mul_I]
  · have hexp₂ : Circle.exp θ₂ = u₁⁻¹ * u₂ := by
      simpa [θ₂, w₂] using Circle.exp_angleDiff_mul (x := 1) (y := w₂)
    rw [heval_angle u₂ ⟨(h₀₁.trans h₁₂).le, h₂₃.trans h₃π⟩ hexp₂]
    dsimp only [φ]; rw [hφ2, Circle.exp_two_pi, Circle.coe_one]
  · have hexp₁ : Circle.exp θ₁ = u₁⁻¹ * v₁ := by
      simpa [θ₁, w₁] using Circle.exp_angleDiff_mul (x := 1) (y := w₁)
    rw [heval_angle v₁ ⟨h₀₁.le, (h₁₂.trans h₂₃).trans h₃π⟩ hexp₁]; dsimp only [φ]; rw [hφ1]
    rw [show (3 * Real.pi / 2 : ℝ) = -Real.pi / 2 + 2 * Real.pi by ring,
      Circle.exp_add_two_pi, Circle.coe_exp]
    push_cast
    exact Complex.exp_neg_pi_div_two_mul_I
  · have hexp₃ : Circle.exp θ₃ = u₁⁻¹ * v₂ := by
      simpa [θ₃, w₃] using Circle.exp_angleDiff_mul (x := 1) (y := w₃)
    rw [heval_angle v₂ ⟨((h₀₁.trans h₁₂).trans h₂₃).le, h₃π⟩ hexp₃]; dsimp only [φ]; rw [hφ3]
    rw [show (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Circle.exp_add_two_pi, Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I

private lemma exists_eq_unit_disc_of_circleSeparates {u₁ u₂ v₁ v₂ : Circle}
    (hsep : Circle.Separates u₁ u₂ v₁ v₂) {γ : Path (u₁ : ℂ) (u₂ : ℂ)}
    {δ : Path (v₁ : ℂ) (v₂ : ℂ)} (hγ : range γ ⊆ closedBall 0 1)
    (hδ : range δ ⊆ closedBall 0 1) : ∃ s t : unitInterval, γ s = δ t := by
  have hcase {w₁ w₂ : Circle} (h₁ : Circle.IsStrictCyclicTriple u₁ w₁ u₂)
      (h₂ : Circle.IsStrictCyclicTriple u₂ w₂ u₁) (δ₀ : Path (w₁ : ℂ) (w₂ : ℂ))
      (hδ₀ : range δ₀ ⊆ closedBall 0 1) : ∃ s t : unitInterval, γ s = δ₀ t := by
    obtain ⟨Φ, hΦ_norm, hΦu₁, hΦu₂, hΦw₁, hΦw₂⟩ := exists_disc_cardinal_homeomorph h₁ h₂
    have hrect {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : Φ z ∈ Icc (-1) 1 ×ℂ Icc (-1) 1 := by
      have hΦz : ‖Φ z‖ ≤ 1 := (hΦ_norm z).trans_le (mem_closedBall_zero_iff.mp hz)
      exact ⟨abs_le.mp ((Complex.abs_re_le_norm (Φ z)).trans hΦz),
        abs_le.mp ((Complex.abs_im_le_norm (Φ z)).trans hΦz)⟩
    obtain ⟨s, t, hst⟩ := exists_eq_of_mem_Icc_reProdIm (Φ.continuous.comp γ.continuous)
      (Φ.continuous.comp δ₀.continuous) (fun s ↦ hrect (hγ (mem_range_self s)))
      (fun t ↦ hrect (hδ₀ (mem_range_self t)))
      (by simp [comp_apply, hΦu₁]) (by simp [comp_apply, hΦu₂])
      (by simp [comp_apply, hΦw₁]) (by simp [comp_apply, hΦw₂])
    exact ⟨s, t, Φ.injective hst⟩
  rcases Circle.separates_iff.mp hsep with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hcase h₁ h₂ δ hδ
  · obtain ⟨s, t, hst⟩ := hcase h₁ h₂ δ.symm (by rwa [Path.symm_range])
    exact ⟨s, unitInterval.symm t, hst⟩

private lemma curveSeparates_sphere_iff_circleSeparates (u₁ u₂ v₁ v₂ : Circle) :
    CurveSeparates (sphere (0 : ℂ) 1) (u₁ : ℂ) (u₂ : ℂ) (v₁ : ℂ) (v₂ : ℂ) ↔
      Circle.Separates u₁ u₂ v₁ v₂ := by
  have heq := curveSeparates_iff_circleSeparates Circle.homeomorphSphere.symm u₁.property
      u₂.property v₁.property v₂.property
  have hsymm (z : Circle) : Circle.homeomorphSphere.symm ⟨(z : ℂ), z.property⟩ = z := by ext; simp
  rwa [hsymm u₁, hsymm u₂, hsymm v₁, hsymm v₂] at heq

private lemma circleSeparates_of_schoenflies {C : Set ℂ} {a b c d : ℂ} {e : ℂ ≃ₜ ℂ}
    (heS : e '' sphere 0 1 = C) (hsep : CurveSeparates C a b c d)
    (ha : e.symm a ∈ sphere (0 : ℂ) 1) (hb : e.symm b ∈ sphere (0 : ℂ) 1)
    (hc : e.symm c ∈ sphere (0 : ℂ) 1) (hd : e.symm d ∈ sphere (0 : ℂ) 1) :
    Circle.Separates (Circle.homeomorphSphere.symm ⟨e.symm a, ha⟩)
      (Circle.homeomorphSphere.symm ⟨e.symm b, hb⟩)
      (Circle.homeomorphSphere.symm ⟨e.symm c, hc⟩)
      (Circle.homeomorphSphere.symm ⟨e.symm d, hd⟩) := by
  rw [← curveSeparates_iff_circleSeparates Circle.homeomorphSphere.symm ha hb hc hd]
  have himg : e.symm '' C = sphere (0 : ℂ) 1 := heS ▸ e.symm_image_image (sphere 0 1)
  simpa only [himg] using hsep.image_homeomorph e.symm

/-- **Interior alternating-chord crossing (parameter form)**: if `C ⊆ ℂ` is a planar Jordan curve
and `CurveSeparates C a b c d`, then any continuous paths `γ : Path a b` and `δ : Path c d` in
`filledHull C` satisfy `γ s = δ t` for some `s, t : unitInterval`. -/
theorem IsJordanCurve.exists_eq_of_curveSeparates_of_subset_filledHull {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d) {γ : Path a b} {δ : Path c d}
    (hγ : range γ ⊆ filledHull C) (hδ : range δ ⊆ filledHull C) :
    ∃ s t : unitInterval, γ s = δ t := by
  obtain ⟨e, heS, -, heD⟩ := hC.exists_homeomorph_image_sphere
  have hmemS {x : ℂ} (hx : x ∈ C) : e.symm x ∈ sphere (0 : ℂ) 1 := by
    rw [← heS] at hx; obtain ⟨z, hz, rfl⟩ := hx; simpa using hz
  have hD_sub {p : ℂ} (hp : p ∈ filledHull C) : e.symm p ∈ closedBall (0 : ℂ) 1 := by
    rw [← heD] at hp; obtain ⟨z, hz, rfl⟩ := hp; simpa using hz
  let u₁ := Circle.homeomorphSphere.symm ⟨e.symm a, hmemS hsep.mem_first⟩
  let u₂ := Circle.homeomorphSphere.symm ⟨e.symm b, hmemS hsep.mem_second⟩
  let v₁ := Circle.homeomorphSphere.symm ⟨e.symm c, hmemS hsep.mem_third⟩
  let v₂ := Circle.homeomorphSphere.symm ⟨e.symm d, hmemS hsep.mem_fourth⟩
  have hsep_circ : Circle.Separates u₁ u₂ v₁ v₂ :=
    circleSeparates_of_schoenflies heS hsep (hmemS hsep.mem_first)
      (hmemS hsep.mem_second) (hmemS hsep.mem_third) (hmemS hsep.mem_fourth)
  obtain ⟨s, t, hst⟩ := exists_eq_unit_disc_of_circleSeparates hsep_circ
    (γ := (γ.map e.symm.continuous).cast (by simp [u₁]) (by simp [u₂]))
    (δ := (δ.map e.symm.continuous).cast (by simp [v₁]) (by simp [v₂]))
    (by rintro _ ⟨s, rfl⟩; exact hD_sub (hγ (mem_range_self s)))
    (by rintro _ ⟨t, rfl⟩; exact hD_sub (hδ (mem_range_self t)))
  exact ⟨s, t, e.symm.injective hst⟩

/-- **Interior alternating-chord crossing (set-intersection form)**. -/
theorem IsJordanCurve.range_inter_nonempty_of_curveSeparates_filledHull {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d) {γ : Path a b} {δ : Path c d}
    (hγ : range γ ⊆ filledHull C) (hδ : range δ ⊆ filledHull C) :
    (range γ ∩ range δ).Nonempty := by
  obtain ⟨s, t, hst⟩ := hC.exists_eq_of_curveSeparates_of_subset_filledHull hsep hγ hδ
  exact ⟨γ s, mem_range_self s, t, hst.symm⟩

private lemma mem_Ioo_of_eq_of_mapsTo_disjoint {C U : Set ℂ} {a b c d : ℂ}
    (hsep : CurveSeparates C a b c d) (hdisj : Disjoint U C)
    {γ : Path a b} {δ : Path c d} (hγ : γ '' Ioo 0 1 ⊆ U) (hδ : δ '' Ioo 0 1 ⊆ U)
    {s t : unitInterval} (hst : γ s = δ t) :
    s ∈ Ioo (0 : unitInterval) 1 ∧ t ∈ Ioo (0 : unitInterval) 1 ∧ γ s ∈ U := by
  have mem_Ioo_of_ne (u : unitInterval) (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) :
      u ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_ne (unitInterval.nonneg u) hu₀.symm, lt_of_le_of_ne (unitInterval.le_one u) hu₁⟩
  obtain ⟨_, hac, had, hbc, hbd, _⟩ := hsep.pairwise_ne
  have not_mem_C_of_eq {x : ℂ} (hx : x ∈ C) (hx_ne₀ : x ≠ c) (hx_ne₁ : x ≠ d) (hxδ : x = δ t) :
      False := by
    by_cases ht₀ : t = 0
    · exact hx_ne₀ (hxδ.trans (ht₀ ▸ δ.source))
    · by_cases ht₁ : t = 1
      · exact hx_ne₁ (hxδ.trans (ht₁ ▸ δ.target))
      · exact hdisj.notMem_of_mem_left (hδ (mem_image_of_mem δ (mem_Ioo_of_ne t ht₀ ht₁)))
          (hxδ ▸ hx)
  have hs_Ioo := mem_Ioo_of_ne s
    (fun hs ↦ not_mem_C_of_eq hsep.mem_first hac had (γ.source.symm.trans (hs ▸ hst)))
    (fun hs ↦ not_mem_C_of_eq hsep.mem_second hbc hbd (γ.target.symm.trans (hs ▸ hst)))
  have hγs : γ s ∈ U := hγ (mem_image_of_mem γ hs_Ioo)
  have ht_Ioo := mem_Ioo_of_ne t
    (fun ht ↦ hdisj.notMem_of_mem_left hγs ((hst.trans (ht ▸ δ.source)).symm ▸ hsep.mem_third))
    (fun ht ↦ hdisj.notMem_of_mem_left hγs ((hst.trans (ht ▸ δ.target)).symm ▸ hsep.mem_fourth))
  exact ⟨hs_Ioo, ht_Ioo, hγs⟩

/-- **Strict interior alternating-chord crossing (parameter form)**: when `γ '' Set.Ioo 0 1` and
`δ '' Set.Ioo 0 1` lie in `filledHull C \ C`, they intersect inside `filledHull C \ C` at interior
parameters `s, t ∈ Set.Ioo 0 1`. -/
theorem IsJordanCurve.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff {C : Set ℂ}
    {a b c d : ℂ} (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d)
    {γ : Path a b} {δ : Path c d} (hγ : γ '' Ioo 0 1 ⊆ filledHull C \ C)
    (hδ : δ '' Ioo 0 1 ⊆ filledHull C \ C) :
    ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1,
      γ s = δ t ∧ γ s ∈ filledHull C \ C := by
  have hγ_range : range γ ⊆ filledHull C := by
    rw [← Path.closure_image_Ioo γ, ← hC.closure_filledHull_sdiff]; exact closure_mono hγ
  have hδ_range : range δ ⊆ filledHull C := by
    rw [← Path.closure_image_Ioo δ, ← hC.closure_filledHull_sdiff]; exact closure_mono hδ
  obtain ⟨s, t, hst⟩ :=
    hC.exists_eq_of_curveSeparates_of_subset_filledHull hsep hγ_range hδ_range
  obtain ⟨hs, ht, hmem⟩ := mem_Ioo_of_eq_of_mapsTo_disjoint hsep disjoint_sdiff_left hγ hδ hst
  exact ⟨s, hs, t, ht, hst, hmem⟩

/-- **Strict interior alternating-chord crossing (open-arc intersection form)**. -/
theorem IsJordanCurve.image_Ioo_inter_nonempty_of_curveSeparates_inside {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d) {γ : Path a b} {δ : Path c d}
    (hγ : γ '' Ioo 0 1 ⊆ filledHull C \ C) (hδ : δ '' Ioo 0 1 ⊆ filledHull C \ C) :
    (γ '' Ioo 0 1 ∩ δ '' Ioo 0 1).Nonempty := by
  obtain ⟨s, hs, t, ht, hst, -⟩ :=
    hC.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff hsep hγ hδ
  exact ⟨γ s, mem_image_of_mem γ hs, t, ht, hst.symm⟩

/-! ### 4. Planar exterior alternating-chord crossing -/

/-- **Exterior alternating-chord crossing (parameter form)**: on a planar Jordan curve `C ⊆ ℂ` with
`CurveSeparates C a b c d`, any continuous paths `γ : Path a b` and `δ : Path c d` in
`(filledHull C \ C)ᶜ` satisfy `γ s = δ t` for some `s, t : unitInterval`. -/
theorem IsJordanCurve.exists_eq_of_curveSeparates_compl_filledHull_sdiff {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d) {γ : Path a b} {δ : Path c d}
    (hγ : range γ ⊆ (filledHull C \ C)ᶜ) (hδ : range δ ⊆ (filledHull C \ C)ᶜ) :
    ∃ s t : unitInterval, γ s = δ t := by
  obtain ⟨e, heS, heB, -⟩ := hC.exists_homeomorph_image_sphere
  have hmemS {x : ℂ} (hx : x ∈ C) : e.symm x ∈ sphere (0 : ℂ) 1 := by
    rw [← heS] at hx; obtain ⟨z, hz, rfl⟩ := hx; simpa using hz
  let u₁ := Circle.homeomorphSphere.symm ⟨e.symm a, hmemS hsep.mem_first⟩
  let u₂ := Circle.homeomorphSphere.symm ⟨e.symm b, hmemS hsep.mem_second⟩
  let v₁ := Circle.homeomorphSphere.symm ⟨e.symm c, hmemS hsep.mem_third⟩
  let v₂ := Circle.homeomorphSphere.symm ⟨e.symm d, hmemS hsep.mem_fourth⟩
  have hsep_inv : Circle.Separates u₁⁻¹ u₂⁻¹ v₁⁻¹ v₂⁻¹ :=
    (Circle.separates_inv u₁ u₂ v₁ v₂).mpr <|
      circleSeparates_of_schoenflies heS hsep (hmemS hsep.mem_first)
        (hmemS hsep.mem_second) (hmemS hsep.mem_third) (hmemS hsep.mem_fourth)
  have hex_norm {p : ℂ} (hp : p ∈ (filledHull C \ C)ᶜ) : 1 ≤ ‖e.symm p‖ := by
    by_contra! hlt
    exact hp (heB ▸ ⟨e.symm p, mem_ball_zero_iff.mpr hlt, e.apply_symm_apply p⟩)
  let invPath {x y : ℂ} (p : Path x y) (hp : range p ⊆ (filledHull C \ C)ᶜ)
      (ux uy : Circle) (hux : (e.symm x)⁻¹ = (ux⁻¹ : Circle))
      (huy : (e.symm y)⁻¹ = (uy⁻¹ : Circle)) :
      Path ((ux⁻¹ : Circle) : ℂ) ((uy⁻¹ : Circle) : ℂ) :=
    { toFun := fun s ↦ (e.symm (p s))⁻¹
      continuous_toFun := (e.symm.continuous.comp p.continuous).inv₀ fun s h0 ↦ by
        have h0' : e.symm (p s) = 0 := h0
        have h1 := hex_norm (hp (mem_range_self s)); rw [h0', norm_zero] at h1; linarith
      source' := by rw [p.source]; exact hux
      target' := by rw [p.target]; exact huy }
  let γ_inv := invPath γ hγ u₁ u₂ (by simp [u₁]) (by simp [u₂])
  let δ_inv := invPath δ hδ v₁ v₂ (by simp [v₁]) (by simp [v₂])
  have hmem_inv {x y : ℂ} (p : Path x y) (hp : range p ⊆ (filledHull C \ C)ᶜ)
      (ux uy : Circle) (hux : (e.symm x)⁻¹ = (ux⁻¹ : Circle))
      (huy : (e.symm y)⁻¹ = (uy⁻¹ : Circle)) :
      range (invPath p hp ux uy hux huy) ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨s, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hex_norm (hp (mem_range_self s))))
  obtain ⟨s, t, hst⟩ := exists_eq_unit_disc_of_circleSeparates hsep_inv (γ := γ_inv) (δ := δ_inv)
    (hmem_inv γ hγ u₁ u₂ (by simp [u₁]) (by simp [u₂]))
    (hmem_inv δ hδ v₁ v₂ (by simp [v₁]) (by simp [v₂]))
  exact ⟨s, t, e.symm.injective (inv_injective hst)⟩

/-- **Exterior alternating-chord crossing (set-intersection form)**. -/
theorem IsJordanCurve.range_inter_nonempty_of_curveSeparates_compl_inside {C : Set ℂ}
    {a b c d : ℂ} (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d)
    {γ : Path a b} {δ : Path c d} (hγ : range γ ⊆ (filledHull C \ C)ᶜ)
    (hδ : range δ ⊆ (filledHull C \ C)ᶜ) :
    (range γ ∩ range δ).Nonempty := by
  obtain ⟨s, t, hst⟩ := hC.exists_eq_of_curveSeparates_compl_filledHull_sdiff hsep hγ hδ
  exact ⟨γ s, mem_range_self s, t, hst.symm⟩

/-- **Strict exterior alternating-chord crossing (parameter form)**: when `γ '' Set.Ioo 0 1` and
`δ '' Set.Ioo 0 1` lie in `(filledHull C)ᶜ`, they intersect inside `(filledHull C)ᶜ` at interior
parameters `s, t ∈ Set.Ioo 0 1`. -/
theorem IsJordanCurve.exists_mem_Ioo_eq_of_curveSeparates_compl_filledHull {C : Set ℂ}
    {a b c d : ℂ} (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d)
    {γ : Path a b} {δ : Path c d} (hγ : γ '' Ioo 0 1 ⊆ (filledHull C)ᶜ)
    (hδ : δ '' Ioo 0 1 ⊆ (filledHull C)ᶜ) :
    ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1,
      γ s = δ t ∧ γ s ∈ (filledHull C)ᶜ := by
  have hγ_range : range γ ⊆ (filledHull C \ C)ᶜ := by
    rw [← Path.closure_image_Ioo γ, ← hC.closure_compl_filledHull]; exact closure_mono hγ
  have hδ_range : range δ ⊆ (filledHull C \ C)ᶜ := by
    rw [← Path.closure_image_Ioo δ, ← hC.closure_compl_filledHull]; exact closure_mono hδ
  obtain ⟨s, t, hst⟩ :=
    hC.exists_eq_of_curveSeparates_compl_filledHull_sdiff hsep hγ_range hδ_range
  obtain ⟨hs, ht, hmem⟩ := mem_Ioo_of_eq_of_mapsTo_disjoint hsep
    (disjoint_compl_left_iff_subset.mpr subset_filledHull) hγ hδ hst
  exact ⟨s, hs, t, ht, hst, hmem⟩

/-- **Strict exterior alternating-chord crossing (open-arc intersection form)**. -/
theorem IsJordanCurve.image_Ioo_inter_nonempty_of_curveSeparates_outside {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (hsep : CurveSeparates C a b c d) {γ : Path a b} {δ : Path c d}
    (hγ : γ '' Ioo 0 1 ⊆ (filledHull C)ᶜ) (hδ : δ '' Ioo 0 1 ⊆ (filledHull C)ᶜ) :
    (γ '' Ioo 0 1 ∩ δ '' Ioo 0 1).Nonempty := by
  obtain ⟨s, hs, t, ht, hst, -⟩ :=
    hC.exists_mem_Ioo_eq_of_curveSeparates_compl_filledHull hsep hγ hδ
  exact ⟨γ s, mem_image_of_mem γ hs, t, ht, hst.symm⟩

/-! ### 5. Sharp non-alternating converse, crossing equivalence, and concrete witnesses -/

private lemma exists_disjoint_disc_paths_of_cyclic {u₁ u₂ w₁ w₂ : Circle}
    (h₁ : Circle.IsStrictCyclicTriple u₁ u₂ w₁) (h₂ : Circle.IsStrictCyclicTriple w₁ w₂ u₁) :
    ∃ (γ : Path (u₁ : ℂ) (u₂ : ℂ)) (δ : Path (w₁ : ℂ) (w₂ : ℂ)),
      Injective γ ∧ Injective δ ∧ γ '' Ioo 0 1 ⊆ ball 0 1 ∧ δ '' Ioo 0 1 ⊆ ball 0 1 ∧
      Disjoint (range γ) (range δ) := by
  obtain ⟨Φ, hΦ_norm, hΦu₁, hΦw₁, hΦu₂, hΦw₂⟩ := exists_disc_cardinal_homeomorph h₁ h₂
  have hcross₁ := Path.isCrosscut_segment_ball (c := 0) (r := 1) (x := -1) (y := -I)
    (by simp) (by simp) (fun h ↦ by simpa using congrArg Complex.re h)
  have hcross₂ := Path.isCrosscut_segment_ball (c := 0) (r := 1) (x := 1) (y := I)
    (by simp) (by simp) (fun h ↦ by simpa using congrArg Complex.re h)
  have hdisj : Disjoint (range (Path.segment (-1 : ℂ) (-I))) (range (Path.segment (1 : ℂ) I)) := by
    rw [Path.range_segment, Path.range_segment]
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨a₁, b₁, _, _, hab₁, rfl⟩ := hz₁
    obtain ⟨a₂, b₂, _, _, hab₂, heq⟩ := hz₂
    have hsum₁ : (a₁ • (-1 : ℂ) + b₁ • (-I)).re + (a₁ • (-1 : ℂ) + b₁ • (-I)).im = -1 := by
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, smul_eq_mul]
      linarith
    have hsum₂ : (a₂ • (1 : ℂ) + b₂ • I).re + (a₂ • (1 : ℂ) + b₂ • I).im = 1 := by
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
      linarith
    rw [← heq] at hsum₁
    linarith
  have hball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Φ.symm z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← hΦ_norm, Φ.apply_symm_apply]; exact mem_ball_zero_iff.mp hz
  let γ := ((Path.segment (-1 : ℂ) (-I)).map Φ.symm.continuous).cast
    (Φ.symm_apply_eq.mpr hΦu₁.symm).symm (Φ.symm_apply_eq.mpr hΦu₂.symm).symm
  let δ := ((Path.segment (1 : ℂ) I).map Φ.symm.continuous).cast
    (Φ.symm_apply_eq.mpr hΦw₁.symm).symm (Φ.symm_apply_eq.mpr hΦw₂.symm).symm
  refine ⟨γ, δ, Φ.symm.injective.comp hcross₁.injective, Φ.symm.injective.comp hcross₂.injective,
    ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hball (hcross₁.mapsTo_interior hs)
  · rintro _ ⟨t, ht, rfl⟩; exact hball (hcross₂.mapsTo_interior ht)
  · have hrγ : range γ = Φ.symm '' range (Path.segment (-1 : ℂ) (-I)) := by rw [← range_comp]; rfl
    have hrδ : range δ = Φ.symm '' range (Path.segment (1 : ℂ) I) := by rw [← range_comp]; rfl
    rw [hrγ, hrδ]; exact Set.disjoint_image_of_injective Φ.symm.injective hdisj

/-- **Sharp converse for non-alternating quadruples**: if `a, b, c, d ∈ C` are four pairwise
distinct points on a planar Jordan curve `C ⊆ ℂ` with `¬ CurveSeparates C a b c d`, then there
exist injective continuous paths `γ : Path a b` and `δ : Path c d` with open interiors in
`filledHull C \ C` and disjoint closed ranges. -/
theorem IsJordanCurve.exists_disjoint_path_of_not_curveSeparates {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnot : ¬ CurveSeparates C a b c d) :
    ∃ (γ : Path a b) (δ : Path c d),
      Injective γ ∧ Injective δ ∧
      γ '' Ioo 0 1 ⊆ filledHull C \ C ∧ δ '' Ioo 0 1 ⊆ filledHull C \ C ∧
      Disjoint (range γ) (range δ) := by
  obtain ⟨e, heS, heB, -⟩ := hC.exists_homeomorph_image_sphere
  have hmemS {x : ℂ} (hx : x ∈ C) : e.symm x ∈ sphere (0 : ℂ) 1 := by
    rw [← heS] at hx; obtain ⟨z, hz, rfl⟩ := hx; simpa using hz
  let u₁ := Circle.homeomorphSphere.symm ⟨e.symm a, hmemS ha⟩
  let u₂ := Circle.homeomorphSphere.symm ⟨e.symm b, hmemS hb⟩
  let v₁ := Circle.homeomorphSphere.symm ⟨e.symm c, hmemS hc⟩
  let v₂ := Circle.homeomorphSphere.symm ⟨e.symm d, hmemS hd⟩
  have htri := (hC.curveSeparates_trichotomy ha hb hc hd hab hac had hbc hbd hcd).resolve_left hnot
  have hsep_alt : Circle.Separates u₁ v₁ u₂ v₂ ∨ Circle.Separates u₁ v₂ u₂ v₁ := by
    rcases htri with hac_sep | had_sep
    · exact Or.inl (circleSeparates_of_schoenflies heS hac_sep (hmemS ha) (hmemS hc)
        (hmemS hb) (hmemS hd))
    · exact Or.inr (circleSeparates_of_schoenflies heS had_sep (hmemS ha) (hmemS hd)
        (hmemS hb) (hmemS hc))
  have symm_Ioo {x y : ℂ} (p : Path x y) : p.symm '' Ioo 0 1 ⊆ p '' Ioo 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, rfl⟩
    · rw [← unitInterval.symm_one]; exact unitInterval.strictAnti_symm ht.2
    · rw [← unitInterval.symm_zero]; exact unitInterval.strictAnti_symm ht.1
  have hdisc : ∃ (γ₀ : Path (u₁ : ℂ) (u₂ : ℂ)) (δ₀ : Path (v₁ : ℂ) (v₂ : ℂ)),
      Injective γ₀ ∧ Injective δ₀ ∧ γ₀ '' Ioo 0 1 ⊆ ball 0 1 ∧ δ₀ '' Ioo 0 1 ⊆ ball 0 1 ∧
      Disjoint (range γ₀) (range δ₀) := by
    rcases hsep_alt with h1 | h2
    · rcases Circle.separates_iff.mp h1 with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
      · exact exists_disjoint_disc_paths_of_cyclic hc₁ hc₂
      · obtain ⟨γ₀, δ₀, hγi, hδi, hγb, hδb, hdisj⟩ := exists_disjoint_disc_paths_of_cyclic
          (hc₁.trans hc₂.rotate.rotate).rotate.rotate (hc₂.trans hc₁.rotate.rotate).rotate.rotate
        exact ⟨γ₀.symm, δ₀.symm, Path.injective_symm_iff.mpr hγi,
          Path.injective_symm_iff.mpr hδi, (symm_Ioo γ₀).trans hγb,
          (symm_Ioo δ₀).trans hδb, by simpa only [Path.symm_range] using hdisj⟩
    · rcases Circle.separates_iff.mp h2 with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
      · obtain ⟨γ₀, δ₀, hγi, hδi, hγb, hδb, hdisj⟩ :=
          exists_disjoint_disc_paths_of_cyclic hc₁ hc₂
        exact ⟨γ₀, δ₀.symm, hγi, Path.injective_symm_iff.mpr hδi, hγb,
          (symm_Ioo δ₀).trans hδb, by simpa only [Path.symm_range] using hdisj⟩
      · obtain ⟨γ₀, δ₀, hγi, hδi, hγb, hδb, hdisj⟩ := exists_disjoint_disc_paths_of_cyclic
          (hc₁.trans hc₂.rotate.rotate).rotate.rotate (hc₂.trans hc₁.rotate.rotate).rotate.rotate
        exact ⟨γ₀.symm, δ₀, Path.injective_symm_iff.mpr hγi, hδi,
          (symm_Ioo γ₀).trans hγb, hδb, by simpa only [Path.symm_range] using hdisj⟩
  obtain ⟨γ₀, δ₀, hγi, hδi, hγb, hδb, hdisj₀⟩ := hdisc
  let γ : Path a b := (γ₀.map e.continuous).cast (by simp [u₁]) (by simp [u₂])
  let δ : Path c d := (δ₀.map e.continuous).cast (by simp [v₁]) (by simp [v₂])
  refine ⟨γ, δ, e.injective.comp hγi, e.injective.comp hδi, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact heB ▸ ⟨γ₀ s, hγb (mem_image_of_mem γ₀ hs), rfl⟩
  · rintro _ ⟨t, ht, rfl⟩; exact heB ▸ ⟨δ₀ t, hδb (mem_image_of_mem δ₀ ht), rfl⟩
  · have hrγ : range γ = e '' range γ₀ := by rw [← range_comp]; rfl
    have hrδ : range δ = e '' range δ₀ := by rw [← range_comp]; rfl
    rw [hrγ, hrδ]; exact Set.disjoint_image_of_injective e.injective hdisj₀

/-- **Universal filled-hull path-crossing characterization of `CurveSeparates`**. -/
theorem IsJordanCurve.curveSeparates_iff_forall_path_inter_nonempty {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    CurveSeparates C a b c d ↔
      ∀ (γ : Path a b) (δ : Path c d),
        range γ ⊆ filledHull C → range δ ⊆ filledHull C → (range γ ∩ range δ).Nonempty := by
  refine ⟨fun hsep γ δ hγ hδ ↦
    hC.range_inter_nonempty_of_curveSeparates_filledHull hsep hγ hδ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨γ, δ, -, -, hγ_in, hδ_in, hdisj⟩ :=
    hC.exists_disjoint_path_of_not_curveSeparates ha hb hc hd hab hac had hbc hbd hcd hnot
  have hγ_sub : range γ ⊆ filledHull C := by
    rw [← Path.closure_image_Ioo γ, ← hC.closure_filledHull_sdiff]; exact closure_mono hγ_in
  have hδ_sub : range δ ⊆ filledHull C := by
    rw [← Path.closure_image_Ioo δ, ← hC.closure_filledHull_sdiff]; exact closure_mono hδ_in
  obtain ⟨z, hzγ, hzδ⟩ := hall γ δ hγ_sub hδ_sub
  exact Set.disjoint_left.mp hdisj hzγ hzδ

/-- **Universal interior-crosscut crossing characterization of `CurveSeparates`**. -/
theorem IsJordanCurve.curveSeparates_iff_forall_crosscut_inter_nonempty {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    CurveSeparates C a b c d ↔
      ∀ (γ : Path a b) (δ : Path c d), Injective γ → Injective δ →
        γ '' Ioo 0 1 ⊆ filledHull C \ C → δ '' Ioo 0 1 ⊆ filledHull C \ C →
        (γ '' Ioo 0 1 ∩ δ '' Ioo 0 1).Nonempty := by
  refine ⟨fun hsep γ δ _ _ hγ hδ ↦
    hC.image_Ioo_inter_nonempty_of_curveSeparates_inside hsep hγ hδ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨γ, δ, hγi, hδi, hγ_in, hδ_in, hdisj⟩ :=
    hC.exists_disjoint_path_of_not_curveSeparates ha hb hc hd hab hac had hbc hbd hcd hnot
  obtain ⟨z, hzγ, hzδ⟩ := hall γ δ hγi hδi hγ_in hδ_in
  exact Set.disjoint_left.mp hdisj (image_subset_range _ _ hzγ) (image_subset_range _ _ hzδ)

/-- `List.TFAE` equivalence between intrinsic four-point separation, universal path crossing in
`filledHull C`, and universal injective crosscut crossing in `filledHull C \ C`. -/
theorem IsJordanCurve.curveSeparates_crossing_tfae {C : Set ℂ} {a b c d : ℂ}
    (hC : IsJordanCurve C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    List.TFAE
      [CurveSeparates C a b c d,
        ∀ (γ : Path a b) (δ : Path c d),
          range γ ⊆ filledHull C → range δ ⊆ filledHull C → (range γ ∩ range δ).Nonempty,
        ∀ (γ : Path a b) (δ : Path c d), Injective γ → Injective δ →
          γ '' Ioo 0 1 ⊆ filledHull C \ C → δ '' Ioo 0 1 ⊆ filledHull C \ C →
          (γ '' Ioo 0 1 ∩ δ '' Ioo 0 1).Nonempty] := by
  refine List.tfae_of_forall (b := CurveSeparates C a b c d) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact
      (hC.curveSeparates_iff_forall_path_inter_nonempty ha hb hc hd hab hac had hbc hbd hcd).symm
  · exact (hC.curveSeparates_iff_forall_crosscut_inter_nonempty ha hb hc hd hab hac had hbc hbd
      hcd).symm

/-! #### Concrete cardinal-point and `[Nontrivial]` witnesses on `Metric.sphere (0 : ℂ) 1` -/

/-- Explicit positive witness on `Metric.sphere (0 : ℂ) 1`: `{-1, 1}` separates `{-I, I}`. -/
theorem curveSeparates_sphere_neg_one_one_neg_I_I :
    CurveSeparates (sphere (0 : ℂ) 1) (-1) 1 (-I) I := by
  have h := Circle.separates_one_neg_one_exp_pi_div_two_exp_neg_pi_div_two
  rw [← Circle.separates_swap_left, ← Circle.separates_swap_right,
    ← curveSeparates_sphere_iff_circleSeparates] at h
  simpa only [Circle.coe_neg, Circle.coe_one, Circle.coe_exp, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
    Complex.exp_neg_pi_div_two_mul_I] using h

/-- Explicit negative witness on four pairwise distinct points of `Metric.sphere (0 : ℂ) 1`. -/
theorem not_curveSeparates_sphere_neg_one_I_one_neg_I :
    ¬ CurveSeparates (sphere (0 : ℂ) 1) (-1) I 1 (-I) :=
  ((isJordanCurve_sphere 0 one_pos).not_curveSeparates_of_curveSeparates
    ((curveSeparates_swap_right _ _ _ _ _).mpr curveSeparates_sphere_neg_one_one_neg_I_I)).1

/-- Non-vacuity witness: there exist four points on `Metric.sphere (0 : ℂ) 1` satisfying
`CurveSeparates`. -/
theorem exists_curveSeparates_sphere :
    ∃ a b c d : ℂ, CurveSeparates (sphere (0 : ℂ) 1) a b c d :=
  ⟨-1, 1, -I, I, curveSeparates_sphere_neg_one_one_neg_I_I⟩

/-- Strengthened non-tautology witness on four pairwise distinct points of `sphere (0 : ℂ) 1`. -/
theorem exists_pairwise_ne_not_curveSeparates_sphere :
    ∃ a b c d : ℂ,
      a ∈ sphere (0 : ℂ) 1 ∧ b ∈ sphere (0 : ℂ) 1 ∧
      c ∈ sphere (0 : ℂ) 1 ∧ d ∈ sphere (0 : ℂ) 1 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ¬ CurveSeparates (sphere (0 : ℂ) 1) a b c d := by
  have hsep := curveSeparates_sphere_neg_one_one_neg_I_I
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hsep.pairwise_ne
  exact ⟨-1, I, 1, -I, hsep.mem_first, hsep.mem_fourth, hsep.mem_second, hsep.mem_third,
    had, hab, hac, hbd.symm, hcd.symm, hbc, not_curveSeparates_sphere_neg_one_I_one_neg_I⟩

/-- Active non-vacuity witness for strict interior alternating-chord crossing on
`Metric.sphere (0 : ℂ) 1`. -/
theorem exists_curveSeparates_crosscut_witness :
    ∃ (C : Set ℂ) (a b c d : ℂ) (γ : Path a b) (δ : Path c d),
      IsJordanCurve C ∧ CurveSeparates C a b c d ∧
      γ '' Ioo 0 1 ⊆ filledHull C \ C ∧ δ '' Ioo 0 1 ⊆ filledHull C \ C := by
  have hsep := curveSeparates_sphere_neg_one_one_neg_I_I
  obtain ⟨hab, _, _, _, _, hcd⟩ := hsep.pairwise_ne
  have hcross₁ := Path.isCrosscut_segment_ball hsep.mem_first hsep.mem_second hab
  have hcross₂ := Path.isCrosscut_segment_ball hsep.mem_third hsep.mem_fourth hcd
  have hins : ball (0 : ℂ) 1 ⊆ filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
    rw [filledHull_sphere 0 zero_le_one]
    exact fun z hz ↦ ⟨ball_subset_closedBall hz, fun hs ↦
      (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)⟩
  refine ⟨sphere 0 1, -1, 1, -I, I, Path.segment (-1) 1, Path.segment (-I) I,
    isJordanCurve_sphere 0 one_pos, hsep, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hins (hcross₁.mapsTo_interior hs)
  · rintro _ ⟨t, ht, rfl⟩; exact hins (hcross₂.mapsTo_interior ht)

end TauCeti
