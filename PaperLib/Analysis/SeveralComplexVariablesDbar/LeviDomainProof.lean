module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import PaperLib.Analysis.SeveralComplexVariablesDbar.ExhaustionDelBar
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Domains of Holomorphy from Smooth Strictly Plurisubharmonic Exhaustions

This module proves that every open set `Ω ⊆ ι → ℂ` (`ι` finite) admitting a smooth strictly
plurisubharmonic exhaustion function is a domain of holomorphy
(`Complex.isDomainOfHolomorphy_of_hasSmoothStrictlyPshExhaustion`), completing the Oka–Cartan–
Norguet–Grauert equivalence without invoking any axioms beyond (under standard Lean axioms).

## Proof architecture

1. **Affine and hyperplane-slice inheritance**: `HasSmoothStrictlyPshExhaustion` is preserved under
   preimage by invertible complex-affine maps and under restriction to the coordinate hyperplane
   `{z | z 0 = 0}` via `sliceCLM n : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 2) → ℂ)`.
2. **Holomorphic extension from a complex hyperplane**: using a two-element smooth partition of
   unity subordinate to `{z ∈ Ω | (0, z') ∈ Ω}` and `{z ∈ Ω | z 0 ≠ 0}`, any holomorphic function
   `h` on `sliceCLM n ⁻¹' Ω` lifts to a `C^∞` extension `H` on `Ω` whose `∂̄`-derivative vanishes
   near `{z 0 = 0}`; solving `∂̄ u = (z 0)⁻¹ ∂̄ H` via
   `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_exhaustion` produces a holomorphic extension
   `F z = H z - z 0 * u z` on `Ω`.
3. **Dimension induction**: reducing `ι → ℂ` to `Fin n → ℂ`, the base cases `n = 0` and `n = 1` are
   immediate, and the inductive step `n + 1 → n + 2` finds a boundary point `p ∈ frontier W ∩ U₂`
   of the connected component `W` of `Ω ∩ U₂` containing `z₀`, shears a nearby point
   `q ∈ W ∩ B(p, r)` into `{z 0 = 0}`, applies the inductive hypothesis on the slice, and extends
   to `Ω` via hyperplane extension.
-/

@[expose] public section

open Set Filter Metric Topology ContinuousLinearMap
open scoped ContDiff Manifold

namespace Complex

section AffineAndSlice

private def sliceLinear (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ) where
  toFun z := Fin.cons 0 z
  map_add' x y := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c x := by ext i; refine Fin.cases ?_ ?_ i <;> simp

private noncomputable def sliceCLM (n : ℕ) : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 2) → ℂ) :=
  (sliceLinear n).toContinuousLinearMap

private def tailLinear (n : ℕ) : (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def tailCLM (n : ℕ) : (Fin (n + 2) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  (tailLinear n).toContinuousLinearMap

private lemma sliceCLM_apply (n : ℕ) (z : Fin (n + 1) → ℂ) :
    sliceCLM n z = Fin.cons 0 z := rfl

private lemma sliceCLM_apply_zero (n : ℕ) (z : Fin (n + 1) → ℂ) :
    sliceCLM n z 0 = 0 := by simp [sliceCLM_apply]

private lemma tailCLM_apply (n : ℕ) (z : Fin (n + 2) → ℂ) :
    tailCLM n z = Fin.tail z := rfl

private lemma tailCLM_sliceCLM (n : ℕ) (z : Fin (n + 1) → ℂ) :
    tailCLM n (sliceCLM n z) = z := by simp [tailCLM_apply, sliceCLM_apply]

private lemma sliceCLM_tailCLM_of_zero {n : ℕ} {z : Fin (n + 2) → ℂ} (h0 : z 0 = 0) :
    sliceCLM n (tailCLM n z) = z := by
  rw [sliceCLM_apply, tailCLM_apply, ← h0]
  exact Fin.cons_self_tail z

private lemma sliceCLM_injective (n : ℕ) : Function.Injective (sliceCLM n) := fun x y h ↦ by
  simpa only [tailCLM_sliceCLM] using congrArg (tailCLM n) h

private lemma hasSmoothStrictlyPshExhaustion_preimage_affine {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (p : V) (e : V ≃L[ℂ] V) {Ω : Set V}
    (hΩ : HasSmoothStrictlyPshExhaustion Ω) :
    HasSmoothStrictlyPshExhaustion ((fun z : V ↦ p + e z) ⁻¹' Ω) := by
  obtain ⟨hopen, ψ, hsmooth, hstrict, hexh⟩ := hΩ
  let Φ : V → V := fun z ↦ p + e z
  let Ψ : V → V := fun w ↦ e.symm (w - p)
  have hΦ_cont : Continuous Φ := continuous_const.add e.continuous
  have hΨ_cont : Continuous Ψ := e.symm.continuous.comp (continuous_id.sub continuous_const)
  have hΦ_cd (k : WithTop ℕ∞) : ContDiff ℂ k Φ := contDiff_const.add (e.contDiff (n := k))
  have hΦ_fderiv (z : V) : fderiv ℂ Φ z = (e : V →L[ℂ] V) := by
    have h1 : HasFDerivAt Φ (e : V →L[ℂ] V) z := by
      have hadd := (hasFDerivAt_const p z).add e.hasFDerivAt
      rw [zero_add] at hadd
      exact hadd
    exact h1.fderiv
  refine ⟨hopen.preimage hΦ_cont, ψ ∘ Φ,
    hsmooth.comp ((hΦ_cd ∞).restrict_scalars ℝ).contDiffOn fun _ hz ↦ hz,
    fun z hz ↦ ?_, fun c ↦ ?_⟩
  · have hψ2 : ContDiffAt ℝ 2 ψ (Φ z) :=
      (hsmooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt (hopen.mem_nhds hz)
    exact (hstrict (Φ z) hz).comp hψ2 (hΦ_cd 2).contDiffAt (by rw [hΦ_fderiv z]; exact e.injective)
  · have hsub_eq : {z ∈ Φ ⁻¹' Ω | ψ (Φ z) ≤ c} = Ψ '' {w ∈ Ω | ψ w ≤ c} := by
      ext z; constructor
      · rintro ⟨hzΩ, hle⟩
        exact ⟨Φ z, ⟨hzΩ, hle⟩, by simp [Φ, Ψ]⟩
      · rintro ⟨w, ⟨hwΩ, hle⟩, rfl⟩
        have hΦΨ : Φ (Ψ w) = w := by simp [Φ, Ψ]
        exact ⟨by simpa [hΦΨ] using hwΩ, by simpa [hΦΨ] using hle⟩
    change IsCompact {z ∈ Φ ⁻¹' Ω | ψ (Φ z) ≤ c}
    rw [hsub_eq]
    exact (hexh c).image hΨ_cont

private lemma hasSmoothStrictlyPshExhaustion_preimage_slice {n : ℕ}
    {Ω : Set (Fin (n + 2) → ℂ)} (hΩ : HasSmoothStrictlyPshExhaustion Ω) :
    HasSmoothStrictlyPshExhaustion (sliceCLM n ⁻¹' Ω) := by
  obtain ⟨hopen, ψ, hsmooth, hstrict, hexh⟩ := hΩ
  refine ⟨hopen.preimage (sliceCLM n).continuous, ψ ∘ sliceCLM n,
    hsmooth.comp (((sliceCLM n).contDiff (n := ∞)).restrict_scalars ℝ).contDiffOn fun _ hz ↦ hz,
    fun z hz ↦ ?_, fun c ↦ ?_⟩
  · have hψ2 : ContDiffAt ℝ 2 ψ (sliceCLM n z) :=
      (hsmooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt (hopen.mem_nhds hz)
    exact (hstrict (sliceCLM n z) hz).comp hψ2 ((sliceCLM n).contDiff (n := 2)).contDiffAt
      (by rw [(sliceCLM n).fderiv]; exact sliceCLM_injective n)
  · have hsub_eq : {z ∈ sliceCLM n ⁻¹' Ω | ψ (sliceCLM n z) ≤ c} =
        tailCLM n '' ({w ∈ Ω | ψ w ≤ c} ∩ {w : Fin (n + 2) → ℂ | w 0 = 0}) := by
      ext z; constructor
      · rintro ⟨hzΩ, hle⟩
        exact ⟨sliceCLM n z, ⟨⟨hzΩ, hle⟩, sliceCLM_apply_zero n z⟩, tailCLM_sliceCLM n z⟩
      · rintro ⟨w, ⟨⟨hwΩ, hle⟩, hw0⟩, rfl⟩
        have hst : sliceCLM n (tailCLM n w) = w := sliceCLM_tailCLM_of_zero hw0
        exact ⟨by simpa [hst] using hwΩ, by simpa [hst] using hle⟩
    change IsCompact {z ∈ sliceCLM n ⁻¹' Ω | ψ (sliceCLM n z) ≤ c}
    rw [hsub_eq]
    exact ((hexh c).inter_right (isClosed_eq (continuous_apply 0) continuous_const)).image
      (tailCLM n).continuous

private lemma exists_cle_apply_zero_eq_zero {n : ℕ} (v : Fin (n + 2) → ℂ) :
    ∃ T : (Fin (n + 2) → ℂ) ≃L[ℂ] (Fin (n + 2) → ℂ), T v 0 = 0 := by
  by_cases hv0 : v 0 = 0
  · exact ⟨ContinuousLinearEquiv.refl ℂ (Fin (n + 2) → ℂ), hv0⟩
  · let c : ℂ := v 1 / v 0
    have hcons2 (z : Fin (n + 2) → ℂ) :
        Fin.cons (z 0) (Fin.cons (z 1) (Fin.tail (Fin.tail z))) = z := by
      have htail : Fin.cons (z 1) (Fin.tail (Fin.tail z)) = Fin.tail z := by
        simpa only [Fin.tail, Fin.succ_zero_eq_one] using Fin.cons_self_tail (Fin.tail z)
      rw [htail]
      exact Fin.cons_self_tail z
    let e : (Fin (n + 2) → ℂ) ≃ₗ[ℂ] (Fin (n + 2) → ℂ) :=
      { toFun := fun z ↦ Fin.cons (z 1 - c * z 0) (Fin.cons (z 0) (Fin.tail (Fin.tail z)))
        invFun := fun w ↦ Fin.cons (w 1) (Fin.cons (w 0 + c * w 1) (Fin.tail (Fin.tail w)))
        map_add' := fun x y ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ ?_ j) i
          · simp; ring
          · simp
          · intro k; simp [Fin.tail]
        map_smul' := fun a x ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ ?_ j) i
          · simp; ring
          · simp
          · intro k; simp [Fin.tail]
        left_inv := fun z ↦ by
          let u : Fin (n + 2) → ℂ :=
            Fin.cons (z 1 - c * z 0) (Fin.cons (z 0) (Fin.tail (Fin.tail z)))
          have h0 : u 0 = z 1 - c * z 0 := rfl
          have h1 : u 1 = z 0 := rfl
          have ht : Fin.tail (Fin.tail u) = Fin.tail (Fin.tail z) := by simp [u]
          change Fin.cons (u 1) (Fin.cons (u 0 + c * u 1) (Fin.tail (Fin.tail u))) = z
          rw [h0, h1, ht, show z 1 - c * z 0 + c * z 0 = z 1 by ring]
          exact hcons2 z
        right_inv := fun w ↦ by
          let u : Fin (n + 2) → ℂ :=
            Fin.cons (w 1) (Fin.cons (w 0 + c * w 1) (Fin.tail (Fin.tail w)))
          have h0 : u 0 = w 1 := rfl
          have h1 : u 1 = w 0 + c * w 1 := rfl
          have ht : Fin.tail (Fin.tail u) = Fin.tail (Fin.tail w) := by simp [u]
          change Fin.cons (u 1 - c * u 0) (Fin.cons (u 0) (Fin.tail (Fin.tail u))) = w
          rw [h0, h1, ht, show w 0 + c * w 1 - c * w 1 = w 0 by ring]
          exact hcons2 w }
    let T : (Fin (n + 2) → ℂ) ≃L[ℂ] (Fin (n + 2) → ℂ) :=
      { e with
        continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
    refine ⟨T, ?_⟩
    change v 1 - (v 1 / v 0) * v 0 = 0
    rw [div_mul_cancel₀ _ hv0, sub_self]

end AffineAndSlice

section HyperplaneExtension

private lemma exists_differentiableOn_restrict_hyperplane_eq {n : ℕ}
    {Ω : Set (Fin (n + 2) → ℂ)} (hΩ : HasSmoothStrictlyPshExhaustion Ω)
    {h : (Fin (n + 1) → ℂ) → ℂ} (hh : DifferentiableOn ℂ h (sliceCLM n ⁻¹' Ω)) :
    ∃ F : (Fin (n + 2) → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧
      ∀ z' ∈ sliceCLM n ⁻¹' Ω, F (sliceCLM n z') = h z' := by
  classical
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  let p0 : (Fin (n + 2) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) ↦ ℂ) 0
  let U₁ : Set (Fin (n + 2) → ℂ) := {z ∈ Ω | sliceCLM n (tailCLM n z) ∈ Ω}
  let U₂ : Set (Fin (n + 2) → ℂ) := {z ∈ Ω | z 0 ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    hΩ_open.inter (hΩ_open.preimage ((sliceCLM n).comp (tailCLM n)).continuous)
  have hU₂_open : IsOpen U₂ := hΩ_open.inter (isOpen_ne.preimage (continuous_apply 0))
  let Ωo : TopologicalSpace.Opens (Fin (n + 2) → ℂ) := ⟨Ω, hΩ_open⟩
  have : LocallyCompactSpace Ωo := hΩ_open.locallyCompactSpace
  let U : Bool → Set (Fin (n + 2) → ℂ) := fun b ↦ bif b then U₂ else U₁
  have hUo (b : Bool) : IsOpen (U b) := by cases b <;> assumption
  let V : Bool → Set Ωo := fun b ↦ Subtype.val ⁻¹' U b
  have hVo (b : Bool) : IsOpen (V b) := (hUo b).preimage continuous_subtypeVal
  have hVcov : (univ : Set Ωo) ⊆ ⋃ b : Bool, V b := fun x _ ↦ by
    by_cases h0 : x.val 0 = 0
    · exact mem_iUnion.mpr ⟨false, x.property, by simp [sliceCLM_tailCLM_of_zero h0]⟩
    · exact mem_iUnion.mpr ⟨true, x.property, h0⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin (n + 2) → ℂ)
    (M := Ωo) isClosed_univ V hVo hVcov
  let χ : (Fin (n + 2) → ℂ) → ℝ := Subtype.val.extend (fun x : Ωo ↦ ρ false x) 0
  have hχ_at {z : Fin (n + 2) → ℂ} (hz : z ∈ Ω) : ContDiffAt ℝ ∞ χ z :=
    ((ContMDiffMap.contMDiffOn_extend Ωo (ρ false) 0).contDiffOn).contDiffAt (hΩ_open.mem_nhds hz)
  have hχ_apply {z : Fin (n + 2) → ℂ} (hz : z ∈ Ω) : χ z = ρ false ⟨z, hz⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  have hρ_sum (x : Ωo) : ρ true x + ρ false x = 1 := by
    have hsum := ρ.sum_finsupport' x (mem_univ x) (Finset.subset_univ _)
    simpa [Fintype.sum_bool] using hsum
  have hh_comp_diff : DifferentiableOn ℂ (h ∘ tailCLM n) U₁ :=
    hh.comp (tailCLM n).differentiable.differentiableOn fun _ hz ↦ hz.2
  have hh_comp_sm : ContDiffOn ℝ ∞ (h ∘ tailCLM n) U₁ :=
    (hh_comp_diff.contDiffOn_of_finiteDimensional (n := ∞) hU₁_open).restrict_scalars ℝ
  let H_ext : (Fin (n + 2) → ℂ) → ℂ := U₁.indicator fun w ↦ (χ w : ℂ) * h (tailCLM n w)
  have hH_at {z : Fin (n + 2) → ℂ} (hz : z ∈ Ω) : ContDiffAt ℝ ∞ H_ext z := by
    by_cases hz₁ : z ∈ U₁
    · have hev : H_ext =ᶠ[𝓝 z] fun w ↦ (χ w : ℂ) * h (tailCLM n w) :=
        Filter.eventually_of_mem (hU₁_open.mem_nhds hz₁) fun w hw ↦ indicator_of_mem hw _
      have h1 : ContDiffAt ℝ ∞ (fun w ↦ (χ w : ℂ)) z :=
        (ofRealCLM.contDiff (n := ∞)).contDiffAt.comp z (hχ_at hz)
      have h2 : ContDiffAt ℝ ∞ (h ∘ tailCLM n) z := hh_comp_sm.contDiffAt (hU₁_open.mem_nhds hz₁)
      exact (h1.mul h2).congr_of_eventuallyEq hev
    · let x : Ωo := ⟨z, hz⟩
      have hx_not_ts : x ∉ tsupport (ρ false) := fun hmem ↦ hz₁ (hρ false hmem)
      let N : Set (Fin (n + 2) → ℂ) := Subtype.val '' (tsupport (ρ false))ᶜ
      have hN_open : IsOpen N :=
        hΩ_open.isOpenMap_subtypeVal _ (isClosed_tsupport _).isOpen_compl
      have hzN : z ∈ N := ⟨x, hx_not_ts, rfl⟩
      have hev : H_ext =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem (hN_open.mem_nhds hzN) fun w hw ↦ by
        rcases hw with ⟨y, hy, rfl⟩
        have hχ0 : χ y.val = 0 := by
          rw [hχ_apply y.property]
          exact image_eq_zero_of_notMem_tsupport hy
        by_cases hy₁ : y.val ∈ U₁
        · simp [H_ext, indicator_of_mem hy₁, hχ0]
        · simp [H_ext, indicator_of_notMem hy₁]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hH_near_zero {z : Fin (n + 2) → ℂ} (hz : z ∈ Ω) (hz0 : z 0 = 0) :
      ∃ N : Set (Fin (n + 2) → ℂ), IsOpen N ∧ z ∈ N ∧ N ⊆ U₁ ∧
        ∀ w ∈ N, H_ext w = h (tailCLM n w) := by
    let x : Ωo := ⟨z, hz⟩
    have hx_not_ts : x ∉ tsupport (ρ true) := fun hmem ↦ (hρ true hmem).2 hz0
    let N : Set (Fin (n + 2) → ℂ) := (Subtype.val '' (tsupport (ρ true))ᶜ) ∩ U₁
    have hN_open : IsOpen N :=
      (hΩ_open.isOpenMap_subtypeVal _ (isClosed_tsupport _).isOpen_compl).inter hU₁_open
    have hz₁ : z ∈ U₁ := ⟨hz, by simpa [sliceCLM_tailCLM_of_zero hz0] using hz⟩
    refine ⟨N, hN_open, ⟨⟨x, hx_not_ts, rfl⟩, hz₁⟩, inter_subset_right, fun w hw ↦ ?_⟩
    rcases hw.1 with ⟨y, hy, rfl⟩
    have hρ1 : ρ true y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hχ1 : χ y.val = 1 := by
      rw [hχ_apply y.property]
      linarith [hρ_sum y]
    simp [H_ext, indicator_of_mem hw.2, hχ1]
  have hdH_zero_near {z : Fin (n + 2) → ℂ} (hz : z ∈ Ω) (hz0 : z 0 = 0) :
      ∀ᶠ w in 𝓝 z, ∀ j : Fin (n + 2),
        TauCeti.conjWirtingerDeriv H_ext w (Pi.single j 1) = 0 := by
    obtain ⟨N, hN_open, hzN, hNU₁, hN_eq⟩ := hH_near_zero hz hz0
    refine Filter.eventually_of_mem (hN_open.mem_nhds hzN) fun w hw j ↦ ?_
    have hev : H_ext =ᶠ[𝓝 w] h ∘ tailCLM n :=
      Filter.eventually_of_mem (hN_open.mem_nhds hw) hN_eq
    have hdiff : DifferentiableAt ℂ (h ∘ tailCLM n) w :=
      hh_comp_diff.differentiableAt (hU₁_open.mem_nhds (hNU₁ hw))
    rw [hev.conjWirtingerDeriv_eq, hdiff.conjWirtingerDeriv_eq_zero]
    rfl
  let α : Fin (n + 2) → (Fin (n + 2) → ℂ) → ℂ := fun j w ↦
    (w 0)⁻¹ * TauCeti.conjWirtingerDeriv H_ext w (Pi.single j 1)
  have hα_sm (j : Fin (n + 2)) : ContDiffOn ℝ ∞ (α j) Ω := fun z hz ↦ by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz0 : z 0 = 0
    · have hev : α j =ᶠ[𝓝 z] 0 := (hdH_zero_near hz hz0).mono fun w hw ↦ by
        simp [α, hw j]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hinv_c : ContDiffAt ℂ ∞ (fun w : Fin (n + 2) → ℂ ↦ (w 0)⁻¹) z :=
        (contDiffAt_inv ℂ hz0).comp z (p0.contDiff (n := ∞)).contDiffAt
      have hdH : ContDiffAt ℝ ∞ (fun w ↦ TauCeti.conjWirtingerDeriv H_ext w (Pi.single j 1)) z :=
        (hH_at hz).conjWirtingerDeriv_apply (by simp) (Pi.single j 1)
      exact (hinv_c.restrict_scalars ℝ).mul hdH
  have hα_cl : IsDelBarClosedOn α Ω := isDelBarClosedOn_iff.2 fun z hz i j ↦ by
    by_cases hz0 : z 0 = 0
    · have hev (k : Fin (n + 2)) : α k =ᶠ[𝓝 z] 0 :=
        (hdH_zero_near hz hz0).mono fun w hw ↦ by simp [α, hw k]
      rw [(hev j).conjWirtingerDeriv_eq, (hev i).conjWirtingerDeriv_eq]
      simp
    · have hinv_diff : DifferentiableAt ℂ (fun w : Fin (n + 2) → ℂ ↦ (w 0)⁻¹) z :=
        p0.differentiableAt.inv hz0
      have hinv_rdiff : DifferentiableAt ℝ (fun w : Fin (n + 2) → ℂ ↦ (w 0)⁻¹) z :=
        hinv_diff.restrictScalars ℝ
      have hH2 : ContDiffAt ℝ 2 H_ext z := (hH_at hz).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      have hdH_diff (k : Fin (n + 2)) :
          DifferentiableAt ℝ (fun w ↦ TauCeti.conjWirtingerDeriv H_ext w (Pi.single k 1)) z :=
        (hH2.conjWirtingerDeriv_apply (m := 1) (by norm_num) (Pi.single k 1)).differentiableAt
          (by norm_num)
      have hmul (k l : Fin (n + 2)) :
          TauCeti.conjWirtingerDeriv (α k) z (Pi.single l 1) =
            (z 0)⁻¹ * TauCeti.conjWirtingerDeriv
              (fun w ↦ TauCeti.conjWirtingerDeriv H_ext w (Pi.single k 1)) z (Pi.single l 1) := by
        have h := congrArg (fun L ↦ L (Pi.single l 1))
          (TauCeti.conjWirtingerDeriv_fun_mul hinv_rdiff (hdH_diff k))
        rw [hinv_diff.conjWirtingerDeriv_eq_zero] at h
        simpa [α] using h
      rw [hmul j i, hmul i j,
        TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm hH2 (Pi.single j 1) (Pi.single i 1)]
  obtain ⟨u, hu_sm, hu_dbar⟩ := exists_contDiffOn_conjWirtingerDeriv_eq_of_exhaustion hΩ hα_sm hα_cl
  let F : (Fin (n + 2) → ℂ) → ℂ := fun z ↦ H_ext z - z 0 * u z
  refine ⟨F, fun z hz ↦ (?_ : DifferentiableAt ℂ F z).differentiableWithinAt, fun z' hz' ↦ ?_⟩
  · have hH_rdiff : DifferentiableAt ℝ H_ext z :=
      ((hH_at hz).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt (by norm_num)
    have hu_rdiff : DifferentiableAt ℝ u z :=
      ((hu_sm.contDiffAt (hΩ_open.mem_nhds hz)).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt (by norm_num)
    have hcoord_cdiff : DifferentiableAt ℂ (fun w : Fin (n + 2) → ℂ ↦ w 0) z := p0.differentiableAt
    have hcoord_rdiff : DifferentiableAt ℝ (fun w : Fin (n + 2) → ℂ ↦ w 0) z :=
      hcoord_cdiff.restrictScalars ℝ
    have hF_rdiff : DifferentiableAt ℝ F z := hH_rdiff.sub (hcoord_rdiff.mul hu_rdiff)
    refine differentiableAt_of_conjWirtingerDeriv_single_eq_zero hF_rdiff fun j ↦ ?_
    have hsub := TauCeti.conjWirtingerDeriv_sub hH_rdiff (hcoord_rdiff.mul hu_rdiff)
    have hmul := congrArg (fun L ↦ L (Pi.single j 1))
      (TauCeti.conjWirtingerDeriv_fun_mul hcoord_rdiff hu_rdiff)
    have hcoord0 : TauCeti.conjWirtingerDeriv (fun w : Fin (n + 2) → ℂ ↦ w 0) z = 0 :=
      hcoord_cdiff.conjWirtingerDeriv_eq_zero
    have hEq : z 0 * α j z = TauCeti.conjWirtingerDeriv H_ext z (Pi.single j 1) := by
      by_cases hz0 : z 0 = 0
      · have h0 := (hdH_zero_near hz hz0).self_of_nhds j
        simp [hz0, h0]
      · dsimp only [α]
        exact mul_inv_cancel_left₀ hz0 _
    calc TauCeti.conjWirtingerDeriv F z (Pi.single j 1)
        = TauCeti.conjWirtingerDeriv H_ext z (Pi.single j 1) -
            TauCeti.conjWirtingerDeriv (fun w ↦ w 0 * u w) z (Pi.single j 1) := by
          have hsub' : TauCeti.conjWirtingerDeriv F z =
              TauCeti.conjWirtingerDeriv H_ext z -
                TauCeti.conjWirtingerDeriv (fun w ↦ w 0 * u w) z := hsub
          simpa using congrArg (fun L ↦ L (Pi.single j 1)) hsub'
      _ = TauCeti.conjWirtingerDeriv H_ext z (Pi.single j 1) -
            z 0 * TauCeti.conjWirtingerDeriv u z (Pi.single j 1) := by
          rw [hmul, hcoord0]; simp
      _ = 0 := by rw [hu_dbar z hz j, hEq, sub_self]
  · obtain ⟨N, _, hzN, _, hN_eq⟩ := hH_near_zero hz' (sliceCLM_apply_zero n z')
    dsimp only [F]
    rw [hN_eq _ hzN, tailCLM_sliceCLM, sliceCLM_apply_zero, zero_mul, sub_zero]

end HyperplaneExtension

section DimensionInduction

private lemma exists_mem_frontier_connectedComponentIn_notMem {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω U₂ : Set V} (hΩ : IsOpen Ω) (hU₂ : IsOpen U₂)
    (hconn : IsConnected U₂) (hnot : ¬ U₂ ⊆ Ω) {z₀ : V} (hz₀ : z₀ ∈ Ω ∩ U₂) :
    ∃ p ∈ frontier (connectedComponentIn (Ω ∩ U₂) z₀) ∩ U₂, p ∉ Ω := by
  let W : Set V := connectedComponentIn (Ω ∩ U₂) z₀
  have hW_open : IsOpen W := (hΩ.inter hU₂).connectedComponentIn
  have hz₀W : z₀ ∈ W := mem_connectedComponentIn hz₀
  have hW_sub : W ⊆ Ω ∩ U₂ := connectedComponentIn_subset (Ω ∩ U₂) z₀
  have hfr_ne : (frontier W ∩ U₂).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hcov : U₂ ⊆ W ∪ (closure W)ᶜ := fun x hxU₂ ↦ by
      by_cases hxcl : x ∈ closure W
      · refine Or.inl ?_
        by_contra hxW
        have hxfr : x ∈ frontier W := ⟨hxcl, by rwa [hW_open.interior_eq]⟩
        exact (eq_empty_iff_forall_notMem.mp hemp x) ⟨hxfr, hxU₂⟩
      · exact Or.inr hxcl
    have hU₂W : U₂ ⊆ W := hconn.isPreconnected.subset_left_of_subset_union hW_open
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcov
      ⟨z₀, hz₀.2, hz₀W⟩
    exact hnot (hU₂W.trans (hW_sub.trans inter_subset_left))
  obtain ⟨p, hp_fr, hpU₂⟩ := hfr_ne
  refine ⟨p, ⟨hp_fr, hpU₂⟩, fun hpΩ ↦ ?_⟩
  let Wp : Set V := connectedComponentIn (Ω ∩ U₂) p
  have hWp_open : IsOpen Wp := (hΩ.inter hU₂).connectedComponentIn
  have hpWp : p ∈ Wp := mem_connectedComponentIn ⟨hpΩ, hpU₂⟩
  obtain ⟨y, hyWp, hyW⟩ := mem_closure_iff.mp hp_fr.1 Wp hWp_open hpWp
  have h1 : Wp = connectedComponentIn (Ω ∩ U₂) y := connectedComponentIn_eq hyWp
  have h2 : W = connectedComponentIn (Ω ∩ U₂) y := connectedComponentIn_eq hyW
  have hpW : p ∈ W := (h1.trans h2.symm) ▸ hpWp
  exact hp_fr.2 (hW_open.interior_eq.symm ▸ hpW)

private lemma isDomainOfHolomorphy_of_hasSmoothStrictlyPshExhaustion_fin :
    ∀ {n : ℕ} {Ω : Set (Fin n → ℂ)},
      HasSmoothStrictlyPshExhaustion Ω → IsDomainOfHolomorphy Ω
  | 0, Ω, _ => by
      rcases Ω.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact isDomainOfHolomorphy_empty
      · have huniv : Ω = univ := eq_univ_of_forall fun y ↦ by
          rwa [Subsingleton.elim y x]
        rw [huniv]
        exact isDomainOfHolomorphy_univ
  | 1, _, hΩ => isDomainOfHolomorphy_of_isOpen_fin_one hΩ.isOpen
  | n + 2, Ω, hΩ => by
      have ih := @isDomainOfHolomorphy_of_hasSmoothStrictlyPshExhaustion_fin (n + 1)
      have hΩ_open : IsOpen Ω := hΩ.isOpen
      refine ⟨hΩ_open, fun U₁ U₂ hU₁ hU₂ ⟨z₀, hz₀⟩ hsub hconn hnot ↦ ?_⟩
      let W : Set (Fin (n + 2) → ℂ) := connectedComponentIn (Ω ∩ U₂) z₀
      have hW_open : IsOpen W := (hΩ_open.inter hU₂).connectedComponentIn
      have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
      have hz₀W : z₀ ∈ W := mem_connectedComponentIn (hsub hz₀)
      have hW_sub : W ⊆ Ω ∩ U₂ := connectedComponentIn_subset (Ω ∩ U₂) z₀
      obtain ⟨p, ⟨hp_fr, hpU₂⟩, hpΩ⟩ :=
        exists_mem_frontier_connectedComponentIn_notMem hΩ_open hU₂ hconn hnot (hsub hz₀)
      obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU₂ p hpU₂
      obtain ⟨q, hq_ball, hqW⟩ := mem_closure_iff.mp hp_fr.1 (ball p r) isOpen_ball
        (mem_ball_self hr_pos)
      obtain ⟨T, hTq⟩ := exists_cle_apply_zero_eq_zero (q - p)
      let Φ : (Fin (n + 2) → ℂ) → (Fin (n + 2) → ℂ) := fun z ↦ p + T.symm z
      let Ψ : (Fin (n + 2) → ℂ) → (Fin (n + 2) → ℂ) := fun w ↦ T (w - p)
      have hΦ_cont : Continuous Φ := continuous_const.add T.symm.continuous
      have hΦ_diff : Differentiable ℂ Φ :=
        (differentiable_const p).add T.symm.differentiable
      have hΨ_diff : Differentiable ℂ Ψ :=
        T.differentiable.comp (differentiable_id.sub_const p)
      let Ω' : Set (Fin (n + 2) → ℂ) := Φ ⁻¹' Ω
      have hΩ' : HasSmoothStrictlyPshExhaustion Ω' :=
        hasSmoothStrictlyPshExhaustion_preimage_affine p T.symm hΩ
      let Ω_H : Set (Fin (n + 1) → ℂ) := sliceCLM n ⁻¹' Ω'
      have hΩ_H : HasSmoothStrictlyPshExhaustion Ω_H :=
        hasSmoothStrictlyPshExhaustion_preimage_slice hΩ'
      let U₁_H : Set (Fin (n + 1) → ℂ) := sliceCLM n ⁻¹' (Φ ⁻¹' (W ∩ ball p r))
      let U₂_H : Set (Fin (n + 1) → ℂ) := sliceCLM n ⁻¹' (Φ ⁻¹' ball p r)
      have hU₁_H_open : IsOpen U₁_H :=
        ((hW_open.inter isOpen_ball).preimage hΦ_cont).preimage (sliceCLM n).continuous
      have hU₂_H_open : IsOpen U₂_H :=
        (isOpen_ball.preimage hΦ_cont).preimage (sliceCLM n).continuous
      have hq'_mem : tailCLM n (Ψ q) ∈ U₁_H := by
        have hst : sliceCLM n (tailCLM n (Ψ q)) = Ψ q := sliceCLM_tailCLM_of_zero hTq
        change Φ (sliceCLM n (tailCLM n (Ψ q))) ∈ W ∩ ball p r
        rw [hst]
        simpa [Φ, Ψ] using And.intro hqW hq_ball
      have hsub_H : U₁_H ⊆ Ω_H ∩ U₂_H := fun x hx ↦ ⟨(hW_sub hx.1).1, hx.2⟩
      have h0_mem : (0 : Fin (n + 1) → ℂ) ∈ U₂_H := by
        change Φ (sliceCLM n 0) ∈ ball p r
        rw [map_zero]
        simpa [Φ] using mem_ball_self (x := p) hr_pos
      have hU₂_H_conv : Convex ℝ U₂_H := fun x hx y hy a b ha hb hab ↦ by
        change Φ (sliceCLM n (a • x + b • y)) ∈ ball p r
        have hmap (c : ℝ) (v : Fin (n + 1) → ℂ) :
            T.symm (sliceCLM n (c • v)) = c • T.symm (sliceCLM n v) := by
          rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul]
        have haff : Φ (sliceCLM n (a • x + b • y)) =
            a • Φ (sliceCLM n x) + b • Φ (sliceCLM n y) := by
          have hp_eq : p = a • p + b • p := by rw [← add_smul, hab, one_smul]
          dsimp only [Φ]
          rw [map_add, map_add, hmap a x, hmap b y, smul_add, smul_add]
          conv_lhs => rw [hp_eq]
          abel
        rw [haff]
        exact convex_ball p r hx hy ha hb hab
      have hnot_H : ¬ U₂_H ⊆ Ω_H := fun h ↦ by
        have h0Ω : (0 : Fin (n + 1) → ℂ) ∈ Ω_H := h h0_mem
        change Φ (sliceCLM n 0) ∈ Ω at h0Ω
        exact hpΩ (by simpa [Φ] using h0Ω)
      obtain ⟨h, hh, hh_noext⟩ := (ih hΩ_H).2 U₁_H U₂_H hU₁_H_open hU₂_H_open
        ⟨tailCLM n (Ψ q), hq'_mem⟩ hsub_H (hU₂_H_conv.isConnected ⟨0, h0_mem⟩) hnot_H
      obtain ⟨F, hF, hF_ext⟩ := exists_differentiableOn_restrict_hyperplane_eq hΩ' hh
      let f : (Fin (n + 2) → ℂ) → ℂ := F ∘ Ψ
      have hf : DifferentiableOn ℂ f Ω :=
        hF.comp hΨ_diff.differentiableOn fun z hz ↦ by
          change Φ (Ψ z) ∈ Ω
          simpa [Φ, Ψ] using hz
      refine ⟨f, hf, fun g hg heq ↦ ?_⟩
      have hf_an : AnalyticOnNhd ℂ f W :=
        (hf.mono (hW_sub.trans inter_subset_left)).analyticOnNhd_of_finiteDimensional hW_open
      have hg_an : AnalyticOnNhd ℂ g W :=
        (hg.mono (hW_sub.trans inter_subset_right)).analyticOnNhd_of_finiteDimensional hW_open
      have hev : f =ᶠ[𝓝 z₀] g := Filter.eventually_of_mem (hU₁.mem_nhds hz₀) heq
      have heqW : EqOn f g W :=
        hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hW_conn hz₀W hev
      let g' : (Fin (n + 1) → ℂ) → ℂ := g ∘ Φ ∘ sliceCLM n
      have hg' : DifferentiableOn ℂ g' U₂_H :=
        hg.comp (hΦ_diff.comp (sliceCLM n).differentiable).differentiableOn fun x hx ↦ hball_sub hx
      refine hh_noext g' hg' fun x hx ↦ ?_
      have hxΩ : x ∈ Ω_H := (hsub_H hx).1
      have hxW : Φ (sliceCLM n x) ∈ W := hx.1
      have hfg : f (Φ (sliceCLM n x)) = g (Φ (sliceCLM n x)) := heqW hxW
      have hf_eq : f (Φ (sliceCLM n x)) = h x := by
        dsimp only [f, Function.comp_apply]
        have hΨΦ : Ψ (Φ (sliceCLM n x)) = sliceCLM n x := by simp [Φ, Ψ]
        rw [hΨΦ, hF_ext x hxΩ]
      exact hf_eq.symm.trans hfg

/-- Every open subset `Ω ⊆ ι → ℂ` (`ι` finite) admitting a smooth strictly plurisubharmonic
exhaustion function is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_of_hasSmoothStrictlyPshExhaustion {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : HasSmoothStrictlyPshExhaustion Ω) : IsDomainOfHolomorphy Ω := by
  let e : (ι → ℂ) ≃L[ℂ] (Fin (Fintype.card ι) → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) (Fintype.equivFin ι)
  rw [← isDomainOfHolomorphy_image_continuousLinearEquiv e]
  exact isDomainOfHolomorphy_of_hasSmoothStrictlyPshExhaustion_fin
    ((hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv e).mpr hΩ)

end DimensionInduction

end Complex
