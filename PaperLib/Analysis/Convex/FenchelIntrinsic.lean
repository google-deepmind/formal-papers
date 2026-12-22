/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.CompositionSubdiff
public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Mathlib.Analysis.Convex.Intrinsic

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Finite-Dimensional Convex Separation and Relative-Interior Fenchel–Rockafellar Duality

In a finite-dimensional real normed space `E`, every nonempty convex set has nonempty intrinsic
interior (`Set.Nonempty.intrinsicInterior`). Consequently, any two disjoint nonempty convex sets
can be separated by a nonzero linear functional (`Convex.exists_linearMap_sep_of_disjoint_convex`)
without requiring either set to have nonempty ambient interior, and strong Fenchel–Rockafellar
duality holds under Rockafellar's relative-interior qualification
`(intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {x | g x ≠ ⊤}).Nonempty`
(`Convex.fenchel_rockafellar_duality_intrinsicInterior`) as well as in coordinate Euclidean form
with `TauCeti.piDotPairing` (`Convex.fenchel_rockafellar_duality_piDotPairing_intrinsicInterior`).

## Main declarations

* `Convex.exists_linearMap_sep_of_disjoint_convex`: nonzero linear separation of arbitrary
  disjoint nonempty convex sets in a finite-dimensional real normed space.
* `Convex.fenchel_rockafellar_duality_intrinsicInterior`: finite-dimensional Fenchel–Rockafellar
  strong duality (`IsGreatest`) under overlapping intrinsic interiors of effective domains.
* `Convex.fenchel_rockafellar_duality_piDotPairing_intrinsicInterior`: coordinate Euclidean
  specialization for `ι → ℝ` (`[Fintype ι]`, in particular `Fin L → ℝ`) with `TauCeti.piDotPairing`.
-/

public section

open Filter Set Topology
open scoped Pointwise

open TauCeti

namespace Convex

/-! ### Finite-dimensional separation of disjoint nonempty convex sets -/

section Separation

private lemma exists_linearMap_nonpos_of_zero_notMem_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} (hD_conv : Convex ℝ D)
    (hD_ne : D.Nonempty) (h0_notMem : (0 : E) ∉ D) :
    ∃ φ : E →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ d ∈ D, φ d ≤ 0 := by
  by_cases h0_span : (0 : E) ∈ affineSpan ℝ D
  · let V : Submodule ℝ E := (affineSpan ℝ D).direction
    let e : V ≃ₜ affineSpan ℝ D :=
      { toFun v := ⟨(v : E), by
          simpa using AffineSubspace.vadd_mem_of_mem_direction v.property h0_span⟩
        invFun x := ⟨(x : E), by
          simpa using AffineSubspace.vsub_mem_direction x.property h0_span⟩
        left_inv _ := Subtype.ext rfl
        right_inv _ := Subtype.ext rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hpre_eq : e ⁻¹' ((↑) ⁻¹' D : Set (affineSpan ℝ D)) = V.subtype ⁻¹' D := rfl
    obtain ⟨x_int, hx_int⟩ := hD_ne.intrinsicInterior hD_conv
    obtain ⟨y_int, hy_int, -⟩ := mem_intrinsicInterior.1 hx_int
    let U : Set V := interior (V.subtype ⁻¹' D)
    have hU_mem : e.symm y_int ∈ U := by
      change e.symm y_int ∈ interior (V.subtype ⁻¹' D)
      rw [← hpre_eq, ← e.preimage_interior]
      simpa using hy_int
    have hU_ne : U.Nonempty := ⟨e.symm y_int, hU_mem⟩
    have hD_sub_conv : Convex ℝ (V.subtype ⁻¹' D) := hD_conv.linear_preimage V.subtype
    have h0_notMem_U : (0 : V) ∉ U := fun h0 ↦
      h0_notMem (interior_subset (s := V.subtype ⁻¹' D) h0)
    obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hD_sub_conv.interior isOpen_interior
      h0_notMem_U
    have hg_nonpos : ∀ v ∈ V.subtype ⁻¹' D, g v ≤ 0 := fun v hv ↦ by
      have hcl : v ∈ closure U := by
        rw [hD_sub_conv.closure_interior_eq_closure_of_nonempty_interior hU_ne]
        exact subset_closure hv
      exact closure_minimal (fun u hu ↦ by simpa using (hg u hu).le)
        (isClosed_Iic.preimage g.continuous) hcl
    obtain ⟨φ, hφ_ext⟩ := LinearMap.exists_extend g.toLinearMap
    have hφ_apply (v : V) : φ (v : E) = g v := by
      simpa using DFunLike.congr_fun hφ_ext v
    refine ⟨φ, fun h0 ↦ ?_, fun d hd ↦ ?_⟩
    · have hv0 : g (e.symm y_int) < 0 := by simpa using hg (e.symm y_int) hU_mem
      have hφ0 : φ ((e.symm y_int : V) : E) = 0 := by simp [h0]
      linarith [hφ_apply (e.symm y_int)]
    · have hd_V : d ∈ V := by
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hd) h0_span
      have hval := hg_nonpos ⟨d, hd_V⟩ hd
      rwa [← hφ_apply ⟨d, hd_V⟩] at hval
  · obtain ⟨d₀, hd₀⟩ := hD_ne
    let V : Submodule ℝ E := vectorSpan ℝ D
    have hd₀_notMem : d₀ ∉ V := fun hd₀_mem ↦ by
      have hdir : -d₀ ∈ (affineSpan ℝ D).direction := by
        rw [direction_affineSpan]; exact neg_mem hd₀_mem
      have h0_mem : (0 : E) ∈ affineSpan ℝ D := by
        simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ D hd₀)
      exact h0_span h0_mem
    obtain ⟨φ, hφ_ker, hφ_d₀⟩ :=
      LinearMap.exists_extend_of_notMem (0 : V →ₗ[ℝ] ℝ) hd₀_notMem (-1 : ℝ)
    refine ⟨φ, fun h0 ↦ by simp [h0] at hφ_d₀, fun d hd ↦ ?_⟩
    have hdiff_V : d - d₀ ∈ V := vsub_mem_vectorSpan ℝ hd hd₀
    have hφ_diff : φ (d - d₀) = 0 := by
      simpa using DFunLike.congr_fun hφ_ker ⟨d - d₀, hdiff_V⟩
    rw [map_sub, hφ_d₀] at hφ_diff
    linarith

/-- **Finite-dimensional separation of disjoint nonempty convex sets.** In a finite-dimensional
real normed space `E`, any two disjoint nonempty convex sets `s` and `t` are separated by a
nonzero linear functional `φ : E →ₗ[ℝ] ℝ` and a threshold `γ : ℝ` with `φ x ≤ γ` on `s` and
`γ ≤ φ y` on `t`, without any ambient interior hypothesis. -/
theorem exists_linearMap_sep_of_disjoint_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s t : Set E} (hs : Convex ℝ s) (ht : Convex ℝ t)
    (hsne : s.Nonempty) (htne : t.Nonempty) (hdisj : Disjoint s t) :
    ∃ (φ : E →ₗ[ℝ] ℝ) (γ : ℝ), φ ≠ 0 ∧ (∀ x ∈ s, φ x ≤ γ) ∧ ∀ y ∈ t, γ ≤ φ y := by
  let L : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E - LinearMap.snd ℝ E E
  let D : Set E := L '' (s ×ˢ t)
  have hD_conv : Convex ℝ D := (hs.prod ht).linear_image L
  have hD_ne : D.Nonempty := (hsne.prod htne).image L
  have h0_notMem : (0 : E) ∉ D := by
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    have heq : x = y := sub_eq_zero.1 (by simpa [L] using hxy)
    exact Set.disjoint_left.1 hdisj hx (heq ▸ hy)
  obtain ⟨φ, hφ_ne, hφ_D⟩ :=
    exists_linearMap_nonpos_of_zero_notMem_convex hD_conv hD_ne h0_notMem
  have hxy (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ t) : φ x ≤ φ y := by
    have hmem : x - y ∈ D := ⟨(x, y), ⟨hx, hy⟩, by simp [L]⟩
    have hle := hφ_D (x - y) hmem
    rw [map_sub] at hle
    linarith
  obtain ⟨y₀, hy₀⟩ := htne
  have hbdd : BddAbove (φ '' s) := ⟨φ y₀, forall_mem_image.2 fun x hx ↦ hxy x hx y₀ hy₀⟩
  refine ⟨φ, sSup (φ '' s), hφ_ne, fun x hx ↦ le_csSup hbdd (mem_image_of_mem φ hx),
    fun y hy ↦ csSup_le (hsne.image φ) (forall_mem_image.2 fun x hx ↦ hxy x hx y hy)⟩

end Separation

/-! ### Relative-interior Fenchel–Rockafellar strong duality -/

section FenchelIntrinsic

private lemma mem_intrinsicInterior_translate_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ {x : E | f x ≠ ⊤}) :
    (0 : E) ∈ intrinsicInterior ℝ {w : E | f (x₀ + w) ≠ ⊤} := by
  let T : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-x₀)
  have himg : T '' {x : E | f x ≠ ⊤} = {w : E | f (x₀ + w) ≠ ⊤} := by
    ext w
    simp only [mem_image, mem_ofPred_eq, T, AffineEquiv.constVAdd_apply, vadd_eq_add]
    refine ⟨?_, fun hw ↦ ⟨x₀ + w, hw, by abel⟩⟩
    rintro ⟨x, hx, rfl⟩
    simpa [add_neg_cancel_left] using hx
  rw [← himg, AffineEquiv.intrinsicInterior_image]
  exact ⟨x₀, hx₀, by simp [T]⟩

private lemma convex_epigraph_translate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (x₀ : E) :
    Convex ℝ {p : E × ℝ | f (x₀ + p.1) ≤ p.2} := by
  let T : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ) := AffineEquiv.constVAdd ℝ (E × ℝ) (x₀, 0)
  have hpre : {p : E × ℝ | f (x₀ + p.1) ≤ p.2} = T.toAffineMap ⁻¹' {p : E × ℝ | f p.1 ≤ p.2} := by
    ext ⟨w, r⟩
    simp [T]
  rw [hpre]
  exact hf.affine_preimage T.toAffineMap

private lemma fenchelConjugate_piDotPairing_eq {ι : Type*} [Fintype ι] (f : (ι → ℝ) → EReal)
    (v : ι → ℝ) :
    fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip f
      (LinearMap.toContinuousLinearMap ((piDotPairing ι).flip v)) =
      fenchelConjugate (piDotPairing ι) f v := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp [LinearMap.flip_apply, topDualPairing_apply]

private lemma intrinsicInterior_sep_alpha_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ g₀ : E → EReal} (hf₀_bot : ∀ w, f₀ w ≠ ⊥) (hf₀_0 : f₀ 0 ≠ ⊤) (hg₀_0 : g₀ 0 ≠ ⊤)
    (h0_f_int : (0 : E) ∈ intrinsicInterior ℝ {w : E | f₀ w ≠ ⊤})
    (h0_g_int : (0 : E) ∈ intrinsicInterior ℝ {w : E | g₀ w ≠ ⊤}) (μ : ℝ)
    {V₀ : Submodule ℝ E}
    (hV₀ : V₀ = Submodule.span ℝ ({w : E | f₀ w ≠ ⊤} ∪ {w : E | g₀ w ≠ ⊤}))
    (Φ : (V₀ × ℝ) →ₗ[ℝ] ℝ) (γ : ℝ) (hΦ_ne : Φ ≠ 0)
    (hC₂_le : ∀ p : V₀ × ℝ, g₀ (p.1 : E) ≤ ((μ - p.2 : ℝ) : EReal) → Φ p ≤ γ)
    (hC₁_ge : ∀ q : V₀ × ℝ, f₀ (q.1 : E) < (q.2 : EReal) → γ ≤ Φ q) :
    0 < Φ (0, 1) := by
  let η₀ : V₀ →ₗ[ℝ] ℝ := Φ.comp (LinearMap.inl ℝ V₀ ℝ)
  let α : ℝ := Φ (0, 1)
  have hΦ_decomp (w : V₀) (r : ℝ) : Φ (w, r) = η₀ w + α * r := by
    conv_lhs => rw [show ((w, r) : V₀ × ℝ) = (w, 0) + r • ((0 : V₀), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul]
    simp only [η₀, α, LinearMap.comp_apply, LinearMap.inl_apply]
    ring
  have hC₁_mem_of_pos {w : E} (hw : f₀ w ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
      f₀ w < (((f₀ w).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hw (hf₀_bot w)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα_neg
    set r₀ := max ((f₀ 0).toReal + 1) ((γ - 1) / α)
    have hr₀_mem : f₀ ((0 : V₀) : E) < (r₀ : EReal) := by
      change f₀ 0 < (r₀ : EReal)
      conv_lhs => rw [← EReal.coe_toReal hf₀_0 (hf₀_bot 0)]
      exact EReal.coe_lt_coe_iff.2 ((lt_add_one _).trans_le (le_max_left _ _))
    have hge := hC₁_ge (0, r₀) hr₀_mem
    rw [hΦ_decomp, map_zero, zero_add] at hge
    have hmul : α * r₀ ≤ γ - 1 := by
      have hdiv := le_max_right ((f₀ 0).toReal + 1) ((γ - 1) / α)
      have hmul' := mul_le_mul_of_nonpos_left hdiv hα_neg.le
      rwa [mul_div_cancel₀ _ hα_neg.ne] at hmul'
    linarith
  refine hα_nonneg.lt_of_ne' fun hα0 ↦ ?_
  have hη₀_ne : η₀ ≠ 0 := fun h0 ↦ hΦ_ne <| LinearMap.ext fun p ↦ by
    rw [← Prod.eta p, hΦ_decomp, h0, hα0]; simp
  have hγ_le_zero : γ ≤ 0 := by
    have hge := hC₁_ge (0, (f₀ 0).toReal + 1) (hC₁_mem_of_pos hf₀_0 zero_lt_one)
    rw [hΦ_decomp, map_zero, hα0, zero_mul, add_zero] at hge
    exact hge
  have hzero_le_γ : 0 ≤ γ := by
    have hmem : g₀ ((0 : V₀) : E) ≤ ((μ - (μ - (g₀ 0).toReal) : ℝ) : EReal) := by
      change g₀ 0 ≤ ((μ - (μ - (g₀ 0).toReal) : ℝ) : EReal)
      rw [sub_sub_cancel]
      exact EReal.le_coe_toReal hg₀_0
    have hle := hC₂_le (0, μ - (g₀ 0).toReal) hmem
    rw [hΦ_decomp, map_zero, hα0, zero_mul, add_zero] at hle
    exact hle
  have hγ0 : γ = 0 := le_antisymm hγ_le_zero hzero_le_γ
  obtain ⟨η, hη_ext⟩ := LinearMap.exists_extend η₀
  have hη_apply (v : V₀) : η (v : E) = η₀ v := by simpa using DFunLike.congr_fun hη_ext v
  have hη_f_nonneg : ∀ x ∈ {w : E | f₀ w ≠ ⊤}, 0 ≤ η.toAffineMap x := fun x hx ↦ by
    have hxV : x ∈ V₀ := hV₀ ▸ Submodule.subset_span (Or.inl hx)
    have hge := hC₁_ge (⟨x, hxV⟩, (f₀ x).toReal + 1) (hC₁_mem_of_pos hx zero_lt_one)
    rw [hΦ_decomp, hα0, zero_mul, add_zero, hγ0, ← hη_apply ⟨x, hxV⟩] at hge
    exact hge
  have hη_g_nonpos : ∀ y ∈ {w : E | g₀ w ≠ ⊤}, 0 ≤ (-η.toAffineMap) y := fun y hy ↦ by
    have hyV : y ∈ V₀ := hV₀ ▸ Submodule.subset_span (Or.inr hy)
    have hmem : g₀ ((⟨y, hyV⟩ : V₀) : E) ≤ ((μ - (μ - (g₀ y).toReal) : ℝ) : EReal) := by
      change g₀ y ≤ ((μ - (μ - (g₀ y).toReal) : ℝ) : EReal)
      rw [sub_sub_cancel]
      exact EReal.le_coe_toReal hy
    have hle := hC₂_le (⟨y, hyV⟩, μ - (g₀ y).toReal) hmem
    rw [hΦ_decomp, hα0, zero_mul, add_zero, hγ0, ← hη_apply ⟨y, hyV⟩] at hle
    simpa using hle
  have hdom_ker : {w : E | f₀ w ≠ ⊤} ∪ {w : E | g₀ w ≠ ⊤} ⊆ LinearMap.ker η := by
    rintro z (hz | hz)
    · exact TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hη_f_nonneg h0_f_int (by simp) hz
    · have hneg0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hη_g_nonpos h0_g_int
        (by simp) hz
      simpa using hneg0
  have hV₀_ker : V₀ ≤ LinearMap.ker η := hV₀ ▸ Submodule.span_le.2 hdom_ker
  exact hη₀_ne <| LinearMap.ext fun v ↦ by
    rw [← hη_apply v, LinearMap.mem_ker.1 (hV₀_ker v.property), LinearMap.zero_apply]

private lemma fenchelConjugate_le_of_sep_C1 {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {f : E → EReal} (hf_bot : ∀ x, f x ≠ ⊥) {x₀ : E} (V₀ : Submodule ℝ E)
    (hV₀ : ∀ w : E, f (x₀ + w) ≠ ⊤ → w ∈ V₀) (η₀ : V₀ →ₗ[ℝ] ℝ) {α γ : ℝ} (hα : 0 < α)
    (hC₁_ge : ∀ (w : V₀) (r : ℝ), f (x₀ + (w : E)) < (r : EReal) → γ ≤ η₀ w + α * r)
    (ψ : StrongDual ℝ E) (hψ : ∀ w : V₀, ψ (w : E) = -α⁻¹ * η₀ w) :
    fenchelConjugate (topDualPairing ℝ E).flip f ψ ≤ ((ψ x₀ - γ / α : ℝ) : EReal) := by
  refine fenchelConjugate_le _ fun x ↦ ?_
  simp only [LinearMap.flip_apply, topDualPairing_apply]
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.sub_top]; exact bot_le
  · set w : E := x - x₀
    have hxw : x = x₀ + w := by simp [w]
    have hfw : f (x₀ + w) ≠ ⊤ := by simpa [← hxw] using hfx
    have hwV : w ∈ V₀ := hV₀ w hfw
    have hle_real : ψ x - (f x).toReal ≤ ψ x₀ - γ / α := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hC₁_mem : f (x₀ + ((⟨w, hwV⟩ : V₀) : E)) < (((f (x₀ + w)).toReal + ε : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal hfw (hf_bot (x₀ + w))]
        exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
      have hsep := hC₁_ge ⟨w, hwV⟩ ((f (x₀ + w)).toReal + ε) hC₁_mem
      have hψw : ψ w = -α⁻¹ * η₀ ⟨w, hwV⟩ := hψ ⟨w, hwV⟩
      have hψx : ψ x = ψ x₀ + ψ w := by rw [hxw, map_add]
      have hfx_eq : (f x).toReal = (f (x₀ + w)).toReal := by rw [← hxw]
      have hmul := mul_le_mul_of_nonneg_left hsep (inv_nonneg.2 hα.le)
      have h1 : α⁻¹ * γ = γ / α := by ring
      have h2 : α⁻¹ * (η₀ ⟨w, hwV⟩ + α * ((f (x₀ + w)).toReal + ε)) =
          -ψ w + (f (x₀ + w)).toReal + ε := by
        rw [hψw]; field_simp [hα.ne']; ring
      linarith
    rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hle_real

private lemma fenchelConjugate_neg_le_of_sep_C2 {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {g : E → EReal} (hg_bot : ∀ y, g y ≠ ⊥) {x₀ : E} {μ : ℝ} (V₀ : Submodule ℝ E)
    (hV₀ : ∀ w : E, g (x₀ + w) ≠ ⊤ → w ∈ V₀) (η₀ : V₀ →ₗ[ℝ] ℝ) {α γ : ℝ} (hα : 0 < α)
    (hC₂_le : ∀ (w : V₀) (r : ℝ), g (x₀ + (w : E)) ≤ ((μ - r : ℝ) : EReal) → η₀ w + α * r ≤ γ)
    (ψ : StrongDual ℝ E) (hψ : ∀ w : V₀, ψ (w : E) = -α⁻¹ * η₀ w) :
    fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) ≤ ((-ψ x₀ + γ / α - μ : ℝ) : EReal) := by
  refine fenchelConjugate_le _ fun y ↦ ?_
  simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply]
  rcases eq_or_ne (g y) ⊤ with hgy | hgy
  · rw [hgy, EReal.sub_top]; exact bot_le
  · set w : E := y - x₀
    have hyw : y = x₀ + w := by simp [w]
    have hgw : g (x₀ + w) ≠ ⊤ := by simpa [← hyw] using hgy
    have hwV : w ∈ V₀ := hV₀ w hgw
    have hC₂_mem : g (x₀ + ((⟨w, hwV⟩ : V₀) : E)) ≤
        ((μ - (μ - (g (x₀ + w)).toReal) : ℝ) : EReal) := by
      rw [sub_sub_cancel]
      exact EReal.le_coe_toReal hgw
    have hsep := hC₂_le ⟨w, hwV⟩ (μ - (g (x₀ + w)).toReal) hC₂_mem
    have hψw : ψ w = -α⁻¹ * η₀ ⟨w, hwV⟩ := hψ ⟨w, hwV⟩
    have hψy : ψ y = ψ x₀ + ψ w := by rw [hyw, map_add]
    have hgy_eq : (g y).toReal = (g (x₀ + w)).toReal := by rw [← hyw]
    have hmul := mul_le_mul_of_nonneg_left hsep (inv_nonneg.2 hα.le)
    have h1 : α⁻¹ * γ = γ / α := by ring
    have h2 : α⁻¹ * (η₀ ⟨w, hwV⟩ + α * (μ - (g (x₀ + w)).toReal)) =
        -ψ w + μ - (g (x₀ + w)).toReal := by
      rw [hψw]; field_simp [hα.ne']; ring
    rw [← EReal.coe_toReal hgy (hg_bot y), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- **Finite-dimensional Fenchel–Rockafellar strong duality under relative-interior
qualification.** Let `E` be a finite-dimensional real normed space and let `f, g : E → EReal`
have convex real epigraphs and never take the value `⊥`. If the intrinsic interiors of their
effective domains intersect (`(intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ
{x | g x ≠ ⊤}).Nonempty`) and `(⨅ x : E, (f x + g x)) ≠ ⊥`, then `(⨅ x : E, (f x + g x)) ≠ ⊤`
and some `ψ : StrongDual ℝ E` attains zero duality gap and maximizes the dual objective. -/
theorem fenchel_rockafellar_duality_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {x : E | f x ≠ ⊤} ∩
      intrinsicInterior ℝ {x : E | g x ≠ ⊤}).Nonempty)
    (hμ_bot : (⨅ x : E, (f x + g x)) ≠ ⊥) :
    (⨅ x : E, (f x + g x)) ≠ ⊤ ∧
      (∃ ψ : StrongDual ℝ E, fenchelConjugate (topDualPairing ℝ E).flip f ψ ≠ ⊤ ∧
        fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) ≠ ⊤ ∧
        (⨅ x : E, (f x + g x)) = -fenchelConjugate (topDualPairing ℝ E).flip f ψ -
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ)) ∧
      IsGreatest ((fun ψ : StrongDual ℝ E ↦
        -fenchelConjugate (topDualPairing ℝ E).flip f ψ -
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ)) ''
        {ψ : StrongDual ℝ E | fenchelConjugate (topDualPairing ℝ E).flip f ψ ≠ ⊤ ∧
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) ≠ ⊤}) (⨅ x : E, (f x + g x)) := by
  obtain ⟨x₀, hx₀_f_int, hx₀_g_int⟩ := hqual
  have hx₀_f : f x₀ ≠ ⊤ := intrinsicInterior_subset hx₀_f_int
  have hx₀_g : g x₀ ≠ ⊤ := intrinsicInterior_subset hx₀_g_int
  set μE := ⨅ x : E, (f x + g x)
  have hμ_top : μE ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hx₀_f hx₀_g) (iInf_le (fun x ↦ f x + g x) x₀)
  set μ := μE.toReal
  have hμ_coe : (μ : EReal) = μE := EReal.coe_toReal hμ_top hμ_bot
  let f₀ : E → EReal := fun w ↦ f (x₀ + w)
  let g₀ : E → EReal := fun w ↦ g (x₀ + w)
  have hf₀_conv : Convex ℝ {p : E × ℝ | f₀ p.1 ≤ p.2} := convex_epigraph_translate hf x₀
  have hg₀_conv : Convex ℝ {q : E × ℝ | g₀ q.1 ≤ q.2} := convex_epigraph_translate hg x₀
  have hf₀_bot (w : E) : f₀ w ≠ ⊥ := hf_bot (x₀ + w)
  have hg₀_bot (w : E) : g₀ w ≠ ⊥ := hg_bot (x₀ + w)
  have h0_f_int : (0 : E) ∈ intrinsicInterior ℝ {w : E | f₀ w ≠ ⊤} :=
    mem_intrinsicInterior_translate_zero hx₀_f_int
  have h0_g_int : (0 : E) ∈ intrinsicInterior ℝ {w : E | g₀ w ≠ ⊤} :=
    mem_intrinsicInterior_translate_zero hx₀_g_int
  have hf₀_0 : f₀ 0 ≠ ⊤ := by simpa [f₀] using hx₀_f
  have hg₀_0 : g₀ 0 ≠ ⊤ := by simpa [g₀] using hx₀_g
  let V₀ : Submodule ℝ E := Submodule.span ℝ ({w : E | f₀ w ≠ ⊤} ∪ {w : E | g₀ w ≠ ⊤})
  let C₁ : Set (V₀ × ℝ) := {p | f₀ (p.1 : E) < (p.2 : EReal)}
  let C₂ : Set (V₀ × ℝ) := {p | g₀ (p.1 : E) ≤ ((μ - p.2 : ℝ) : EReal)}
  have hC₁_conv : Convex ℝ C₁ := by
    let L₁ : V₀ × ℝ →ₗ[ℝ] E × ℝ := V₀.subtype.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    have hpre : C₁ = L₁ ⁻¹' strictEpigraph f₀ := by
      ext ⟨w, r⟩; simp [C₁, L₁, mem_strictEpigraph_iff]
    rw [hpre]
    exact (convex_strictEpigraph_iff.2 hf₀_conv).linear_preimage L₁
  have hC₂_conv : Convex ℝ C₂ := by
    let M₂ : (V₀ × ℝ) →ᵃ[ℝ] (E × ℝ) :=
      V₀.subtype.toAffineMap.prodMap (AffineMap.const ℝ ℝ μ - AffineMap.id ℝ ℝ)
    have hpre : C₂ = M₂ ⁻¹' {q : E × ℝ | g₀ q.1 ≤ q.2} := by
      ext ⟨w, r⟩; simp [C₂, M₂]
    rw [hpre]
    exact hg₀_conv.affine_preimage M₂
  have hC₁_ne : C₁.Nonempty := ⟨(0, (f₀ 0).toReal + 1), by
    change f₀ 0 < (((f₀ 0).toReal + 1 : ℝ) : EReal)
    conv_lhs => rw [← EReal.coe_toReal hf₀_0 (hf₀_bot 0)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_one _)⟩
  have hC₂_ne : C₂.Nonempty := ⟨(0, μ - (g₀ 0).toReal), by
    change g₀ 0 ≤ ((μ - (μ - (g₀ 0).toReal) : ℝ) : EReal)
    rw [sub_sub_cancel]
    exact EReal.le_coe_toReal hg₀_0⟩
  have hdisj : Disjoint C₂ C₁ := by
    rw [Set.disjoint_left]
    rintro ⟨w, r⟩ hC₂ hC₁
    change g₀ (w : E) ≤ ((μ - r : ℝ) : EReal) at hC₂
    change f₀ (w : E) < (r : EReal) at hC₁
    have hfw_top : f₀ (w : E) ≠ ⊤ := ne_top_of_lt hC₁
    have hgw_top : g₀ (w : E) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hC₂
    have hfw_lt : (f₀ (w : E)).toReal < r := by
      conv_lhs at hC₁ => rw [← EReal.coe_toReal hfw_top (hf₀_bot w)]
      exact EReal.coe_lt_coe_iff.1 hC₁
    have hgw_le : (g₀ (w : E)).toReal ≤ μ - r := by
      simpa only [EReal.toReal_coe] using
        EReal.toReal_le_toReal hC₂ (hg₀_bot w) (EReal.coe_ne_top _)
    have hsum_lt : f₀ (w : E) + g₀ (w : E) < μE := by
      rw [← hμ_coe, ← EReal.coe_toReal hfw_top (hf₀_bot w),
        ← EReal.coe_toReal hgw_top (hg₀_bot w), ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    have hle : μE ≤ f₀ (w : E) + g₀ (w : E) := iInf_le (fun x ↦ f x + g x) (x₀ + (w : E))
    exact (hle.trans_lt hsum_lt).false
  obtain ⟨Φ, γ, hΦ_ne, hC₂_le, hC₁_ge⟩ :=
    exists_linearMap_sep_of_disjoint_convex hC₂_conv hC₁_conv hC₂_ne hC₁_ne hdisj
  let η₀ : V₀ →ₗ[ℝ] ℝ := Φ.comp (LinearMap.inl ℝ V₀ ℝ)
  let α : ℝ := Φ (0, 1)
  have hΦ_decomp (w : V₀) (r : ℝ) : Φ (w, r) = η₀ w + α * r := by
    conv_lhs => rw [show ((w, r) : V₀ × ℝ) = (w, 0) + r • ((0 : V₀), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul]
    simp only [η₀, α, LinearMap.comp_apply, LinearMap.inl_apply]
    ring
  have hα_pos : 0 < α :=
    intrinsicInterior_sep_alpha_pos hf₀_bot hf₀_0 hg₀_0 h0_f_int h0_g_int μ rfl Φ γ hΦ_ne
      (fun p hp ↦ hC₂_le p hp) (fun q hq ↦ hC₁_ge q hq)
  let ψ₀ : V₀ →ₗ[ℝ] ℝ := (-α⁻¹) • η₀
  obtain ⟨ψ_lin, hψ_ext⟩ := LinearMap.exists_extend ψ₀
  let ψ : StrongDual ℝ E := LinearMap.toContinuousLinearMap ψ_lin
  have hψ_apply (w : V₀) : ψ (w : E) = -α⁻¹ * η₀ w := by
    have h := DFunLike.congr_fun hψ_ext w
    change ψ_lin (w : E) = ψ₀ w at h
    change ψ_lin (w : E) = -α⁻¹ * η₀ w
    rw [h]
    simp [ψ₀]
  have hf_conj_le : fenchelConjugate (topDualPairing ℝ E).flip f ψ ≤
      ((ψ x₀ - γ / α : ℝ) : EReal) :=
    fenchelConjugate_le_of_sep_C1 hf_bot V₀ (fun w hw ↦ Submodule.subset_span (Or.inl hw)) η₀
      hα_pos (fun w r hr ↦ by simpa [hΦ_decomp] using hC₁_ge (w, r) hr) ψ hψ_apply
  have hg_conj_le : fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) ≤
      ((-ψ x₀ + γ / α - μ : ℝ) : EReal) :=
    fenchelConjugate_neg_le_of_sep_C2 hg_bot V₀ (fun w hw ↦ Submodule.subset_span (Or.inr hw)) η₀
      hα_pos (fun w r hr ↦ by simpa [hΦ_decomp] using hC₂_le (w, r) hr) ψ hψ_apply
  have hf_ne_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hf_conj_le
  have hg_ne_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hg_conj_le
  have hf_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hx₀_f ψ
  have hg_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hx₀_g (-ψ)
  have hadj (x : E) (φ : StrongDual ℝ E) :
      (topDualPairing ℝ E).flip x ((LinearMap.id : StrongDual ℝ E →ₗ[ℝ] StrongDual ℝ E) φ) =
        (topDualPairing ℝ E).flip ((LinearMap.id : E →ₗ[ℝ] E) x) φ := rfl
  have hzero_gap : μE = -fenchelConjugate (topDualPairing ℝ E).flip f ψ -
      fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) := by
    refine le_antisymm ?_
      (weak_fenchel_duality_le_iInf (topDualPairing ℝ E).flip (topDualPairing ℝ E).flip
        LinearMap.id LinearMap.id hadj hf_bot hg_bot hf_ne_top hg_ne_top)
    have hfc := EReal.toReal_le_toReal hf_conj_le hf_ne_bot (EReal.coe_ne_top _)
    have hgc := EReal.toReal_le_toReal hg_conj_le hg_ne_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hfc hgc
    rw [← hμ_coe, ← EReal.coe_toReal hf_ne_top hf_ne_bot,
      ← EReal.coe_toReal hg_ne_top hg_ne_bot, ← EReal.coe_neg, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith
  refine ⟨hμ_top, ⟨ψ, hf_ne_top, hg_ne_top, hzero_gap⟩,
    ⟨ψ, ⟨hf_ne_top, hg_ne_top⟩, hzero_gap.symm⟩, ?_⟩
  rintro _ ⟨φ, ⟨hφf, hφg⟩, rfl⟩
  exact weak_fenchel_duality_le_iInf (topDualPairing ℝ E).flip (topDualPairing ℝ E).flip
    LinearMap.id LinearMap.id hadj hf_bot hg_bot hφf hφg

/-- **Coordinate Euclidean Fenchel–Rockafellar strong duality under relative-interior
qualification.** On `ι → ℝ` with `[Fintype ι]` (in particular `Fin L → ℝ`) paired by
`TauCeti.piDotPairing ι`, if `f, g : (ι → ℝ) → EReal` have convex real epigraphs, never take
`⊥`, satisfy `(intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {x | g x ≠ ⊤}).Nonempty`,
and have `(⨅ x, (f x + g x)) ≠ ⊥`, then the primal infimum is finite and some `v : ι → ℝ`
attains zero duality gap and maximizes the dual objective. -/
theorem fenchel_rockafellar_duality_piDotPairing_intrinsicInterior {ι : Type*} [Fintype ι]
    {f g : (ι → ℝ) → EReal}
    (hf : Convex ℝ {p : (ι → ℝ) × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : (ι → ℝ) × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : (intrinsicInterior ℝ {x : ι → ℝ | f x ≠ ⊤} ∩
      intrinsicInterior ℝ {x : ι → ℝ | g x ≠ ⊤}).Nonempty)
    (hμ_bot : (⨅ x : ι → ℝ, (f x + g x)) ≠ ⊥) :
    (⨅ x : ι → ℝ, (f x + g x)) ≠ ⊤ ∧
      (∃ v : ι → ℝ, fenchelConjugate (piDotPairing ι) f v ≠ ⊤ ∧
        fenchelConjugate (piDotPairing ι) g (-v) ≠ ⊤ ∧
        (⨅ x : ι → ℝ, (f x + g x)) = -fenchelConjugate (piDotPairing ι) f v -
          fenchelConjugate (piDotPairing ι) g (-v)) ∧
      IsGreatest ((fun v : ι → ℝ ↦
        -fenchelConjugate (piDotPairing ι) f v -
          fenchelConjugate (piDotPairing ι) g (-v)) ''
        {v : ι → ℝ | fenchelConjugate (piDotPairing ι) f v ≠ ⊤ ∧
          fenchelConjugate (piDotPairing ι) g (-v) ≠ ⊤}) (⨅ x : ι → ℝ, (f x + g x)) := by
  obtain ⟨hμ_top, ⟨ψ, hψf, hψg, hgap⟩, -⟩ :=
    fenchel_rockafellar_duality_intrinsicInterior hf hg hf_bot hg_bot hqual hμ_bot
  obtain ⟨v, rfl⟩ := exists_eq_toContinuousLinearMap_piDotPairing ψ
  have hv_f : fenchelConjugate (piDotPairing ι) f v ≠ ⊤ := by
    rwa [fenchelConjugate_piDotPairing_eq] at hψf
  have hv_g : fenchelConjugate (piDotPairing ι) g (-v) ≠ ⊤ := by
    rwa [← map_neg, ← map_neg, fenchelConjugate_piDotPairing_eq] at hψg
  have hv_gap : (⨅ x : ι → ℝ, (f x + g x)) =
      -fenchelConjugate (piDotPairing ι) f v -
        fenchelConjugate (piDotPairing ι) g (-v) := by
    rwa [fenchelConjugate_piDotPairing_eq, ← map_neg, ← map_neg,
      fenchelConjugate_piDotPairing_eq] at hgap
  have hadj (x w : ι → ℝ) : piDotPairing ι x ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) w) =
      piDotPairing ι ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) x) w := rfl
  refine ⟨hμ_top, ⟨v, hv_f, hv_g, hv_gap⟩, ⟨v, ⟨hv_f, hv_g⟩, hv_gap.symm⟩, ?_⟩
  rintro _ ⟨w, ⟨hwf, hwg⟩, rfl⟩
  exact weak_fenchel_duality_le_iInf (piDotPairing ι) (piDotPairing ι) LinearMap.id LinearMap.id
    hadj hf_bot hg_bot hwf hwg

end FenchelIntrinsic

end Convex
