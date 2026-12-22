module

public import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
public import PaperLib.Topology.SurfaceMappingClass.AnnulusBigon
public import PaperLib.Topology.SurfaceMappingClass.AnnulusSeamApprox
public import PaperLib.Topology.SurfaceMappingClass.PlanarAnnulus

import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Full Annulus Mapping Class Group and Core-Curve Isotopy Theorems

This module establishes the full classification of the relative mapping class group of the compact
annulus `CompactAnnulus = AddCircle (1 : ℝ) × I` fixing `annulusBoundary`, together with the
annular core-curve ambient isotopy theorem (both on planar annuli in `ℂ` and on `CompactAnnulus`):

1. **Full Annulus Mapping Class Group Theorem**:
   - `TauCeti.exists_ambientIsotopy_annulus_rel_boundary_of_zero_twist`: every boundary-fixing
     `f : CompactAnnulus ≃ₜ CompactAnnulus` whose strip lift fixing `0` also fixes `Complex.I`
     is the time-`1` homeomorphism of a boundary-fixing `AmbientIsotopy CompactAnnulus`.
   - `TopologicalSpace.mem_relIsotopyIdentitySubgroup_annulus_of_zero_twist`,
     `TopologicalSpace.bijective_annulusTwistHom`, and
     `TopologicalSpace.relMappingClassGroupCompactAnnulusMulEquiv`: proves
     `RelMappingClassGroup CompactAnnulus annulusBoundary ≃* Multiplicative ℤ`.
2. **Annulus Core-Curve Isotopy Theorems**:
   - `TauCeti.exists_ambientIsotopy_complex_annulus_core`: for `0 < r₁ < r₀ < r₂`, every planar
     Jordan curve `J ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}` with `0 ∈ filledHull J` is the image of
     `Metric.sphere 0 r₀` under an `AmbientIsotopy ℂ` fixing
     `{z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}ᶜ`.
   - `TauCeti.compactAnnulusToComplex` and
     `TauCeti.exists_ambientIsotopy_compactAnnulus_core`:
     the corresponding core-curve ambient isotopy theorem directly on `CompactAnnulus`.
-/

public section

open Set Function Metric Topology unitInterval TopologicalSpace
open scoped Real

namespace TauCeti

/-! ### 1. Full Annulus Mapping Class Group Theorem -/

/-- The strip lift of `annulusTwistHomeo k` fixing `0` and shifting `im = 1` by `k`. -/
private noncomputable def twistStripLift (k : ℤ) : annulusStrip ≃ₜ annulusStrip where
  toFun z := ⟨z.val + (k : ℂ) * (z.val.im : ℂ), by
    have hz := z.property; simp only [annulusStrip_def, mem_ofPred_eq] at hz ⊢; simpa using hz⟩
  invFun z := ⟨z.val - (k : ℂ) * (z.val.im : ℂ), by
    have hz := z.property; simp only [annulusStrip_def, mem_ofPred_eq] at hz ⊢; simpa using hz⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk (continuous_subtypeVal.add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp continuous_subtypeVal)))) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtypeVal.sub
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp continuous_subtypeVal)))) _

private lemma stripToAnnulus_twistStripLift (k : ℤ) (z : annulusStrip) :
    stripToAnnulus (twistStripLift k z) = annulusTwistHomeo k (stripToAnnulus z) := by
  rw [stripToAnnulus_apply, stripToAnnulus_apply, annulusTwistHomeo_apply]
  refine Prod.ext ?_ (Subtype.ext (by simp [twistStripLift]))
  simp [twistStripLift, QuotientAddGroup.mk_add]

/-- **Full Annulus Mapping Class Group triviality (zero-twist rel boundary)**: every
self-homeomorphism `f : CompactAnnulus ≃ₜ CompactAnnulus` fixing `annulusBoundary` pointwise
whose strip lift fixing `0` also fixes `Complex.I` is the time-`1` homeomorphism of an ambient
isotopy of `CompactAnnulus` fixing `annulusBoundary` pointwise. -/
theorem exists_ambientIsotopy_annulus_rel_boundary_of_zero_twist
    (f : CompactAnnulus ≃ₜ CompactAnnulus) (hfbd : ∀ p ∈ annulusBoundary, f p = p)
    (hzero : ∀ F : annulusStrip ≃ₜ annulusStrip,
      (∀ z, stripToAnnulus (F z) = f (stripToAnnulus z)) →
      (F ⟨0, by simp [annulusStrip_def]⟩ : ℂ) = 0 →
      (F ⟨Complex.I, by simp [annulusStrip_def]⟩ : ℂ) = Complex.I) :
    ∃ Φ : AmbientIsotopy CompactAnnulus,
      Φ.finalHomeomorph = f ∧
      ∀ s : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (s, p) = p := by
  obtain ⟨F, k, hFcov, hFshift, hF_bot, hF_top_k⟩ := exists_strip_lift_homeo f hfbd
  have hF0 : (F ⟨0, by simp [annulusStrip_def]⟩ : ℂ) = 0 :=
    congrArg Subtype.val (hF_bot ⟨0, by simp [annulusStrip_def]⟩ rfl)
  have hFI : (F ⟨Complex.I, by simp [annulusStrip_def]⟩ : ℂ) = Complex.I := hzero F hFcov hF0
  have hk0 : k = 0 := by
    have h1 := congrArg Subtype.val (hF_top_k ⟨Complex.I, by simp [annulusStrip_def]⟩ rfl)
    rw [hFI, stripShift_coe] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.I_re, Complex.add_re, Complex.intCast_re, zero_add] at hre
    exact_mod_cast hre.symm
  have hF_top (z : annulusStrip) (hz : z.val.im = 1) : F z = z := by
    rw [hF_top_k z hz, hk0]; exact Subtype.ext (by simp [stripShift_coe])
  obtain ⟨x₀, γ, hγ, hx₀, hγ_collar⟩ :=
    exists_isAnnulusSeamArc_in_lift_collar hFshift hF_bot hF_top
  let α : Path (0 : ℂ) Complex.I :=
    { toFun := fun t ↦ (F.symm ⟨γ t, hγ.mem_strip t⟩ : ℂ)
      continuous_toFun := continuous_subtypeVal.comp
        (F.symm.continuous.comp (Continuous.subtype_mk γ.continuous _))
      source' := by
        have h0 : (⟨γ 0, hγ.mem_strip 0⟩ : annulusStrip) =
            F ⟨0, by simp [annulusStrip_def]⟩ :=
          Subtype.ext (by simp [γ.source, hF0])
        rw [h0, F.symm_apply_apply]
      target' := by
        have h1 : (⟨γ 1, hγ.mem_strip 1⟩ : annulusStrip) =
            F ⟨Complex.I, by simp [annulusStrip_def]⟩ :=
          Subtype.ext (by simp [γ.target, hFI])
        rw [h1, F.symm_apply_apply] }
  let seamPath : Path (0 : ℂ) Complex.I :=
    { toFun := fun t ↦ ((t : ℝ) : ℂ) * Complex.I
      continuous_toFun := (Complex.continuous_ofReal.comp continuous_subtypeVal).mul
        continuous_const
      source' := by simp
      target' := by simp }
  have hseam_i : Injective seamPath := fun s t h ↦
    Subtype.ext (by simpa [seamPath] using congrArg Complex.im h)
  have hα_i : Injective α := fun s t h ↦ hγ.injective <|
    congrArg Subtype.val (F.symm.injective (Subtype.ext h))
  obtain ⟨Θ, hΘ_bd, hΘ_fin⟩ := exists_ambientIsotopy_compactAnnulus_of_strip_crosscut
    (x₀ := 1 / 2) hseam_i hα_i
    (fun t ↦ by simp [seamPath]; norm_num)
    (fun t ↦ by
      rcases eq_or_lt_of_le t.property.1 with h0 | h0
      · rw [show t = 0 from Subtype.ext h0.symm, α.source]; norm_num
      · rcases eq_or_lt_of_le t.property.2 with h1 | h1
        · rw [show t = 1 from Subtype.ext h1, α.target]; norm_num
        · have h := hγ_collar t ⟨h0, h1⟩
          change (1 / 2 : ℝ) - 1 < (F.symm ⟨γ t, hγ.mem_strip t⟩ : ℂ).re ∧
            (F.symm ⟨γ t, hγ.mem_strip t⟩ : ℂ).re < 1 / 2
          exact ⟨by linarith [h.1], by linarith [h.2.1]⟩)
    (fun t ht ↦ by simpa [seamPath] using ht)
    (fun t ht ↦ ⟨(hγ_collar t ht).2.2.1, (hγ_collar t ht).2.2.2⟩)
  obtain ⟨Φ₁, Ψ₁, hΦ₁_bd, hΨ₁_cov, hγ₁_re⟩ :=
    exists_ambientIsotopy_annulus_disjoint_vertical hx₀ hγ
  have hΨ₁_end (z : annulusStrip) (hz : z.val.im = 0 ∨ z.val.im = 1) :
      Ψ₁.finalHomeomorph z = z := by
    have hcomp : stripToAnnulus ∘ (fun s : I ↦ Ψ₁.toContinuousMap (s, z)) =
        stripToAnnulus ∘ (fun _ : I ↦ z) := funext fun s ↦ by
      simp only [Function.comp_apply, hΨ₁_cov]
      refine hΦ₁_bd s (stripToAnnulus z) ((mem_annulusBoundary_iff _).mpr ?_)
      rw [stripToAnnulus_apply]; exact hz
    have heq := isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (Ψ₁.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const hcomp 0
      (by simp [Ψ₁.map_zero_left])
    simpa [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using congrFun heq 1
  let γ₁ : Path (0 : ℂ) Complex.I :=
    { toFun := fun t ↦ (Ψ₁.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ)
      continuous_toFun := continuous_subtypeVal.comp
        (Ψ₁.finalHomeomorph.continuous.comp (Continuous.subtype_mk γ.continuous _))
      source' := by
        simpa [γ.source] using
          congrArg Subtype.val (hΨ₁_end ⟨γ 0, hγ.mem_strip 0⟩ (by simp [γ.source]))
      target' := by
        simpa [γ.target] using
          congrArg Subtype.val (hΨ₁_end ⟨γ 1, hγ.mem_strip 1⟩ (by simp [γ.target])) }
  have hγ₁_i : Injective γ₁ := fun s t h ↦ hγ.injective <|
    congrArg Subtype.val (Ψ₁.finalHomeomorph.injective (Subtype.ext h))
  have hγ₁_im : ∀ t ∈ Ioo (0 : I) 1, 0 < (γ₁ t).im ∧ (γ₁ t).im < 1 := fun t ht ↦ by
    have him := (Ψ₁.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩).property
    refine ⟨lt_of_le_of_ne him.1 fun h0 ↦ ?_, lt_of_le_of_ne him.2 fun h1 ↦ ?_⟩
    · have hEq := congrArg Subtype.val
        (Ψ₁.finalHomeomorph.injective (hΨ₁_end _ (Or.inl h0.symm)))
      linarith [(hγ.interior_im t ht).1, h0 ▸ congrArg Complex.im hEq]
    · have hEq := congrArg Subtype.val
        (Ψ₁.finalHomeomorph.injective (hΨ₁_end _ (Or.inr h1)))
      linarith [(hγ.interior_im t ht).2, h1 ▸ congrArg Complex.im hEq]
  obtain ⟨Φ₂, hΦ₂_bd, hΦ₂_fin⟩ :=
    exists_ambientIsotopy_compactAnnulus_of_strip_crosscut (x₀ := x₀)
      hγ₁_i hseam_i hγ₁_re
      (fun t ↦ by
        change x₀ - 1 < (((t : ℝ) : ℂ) * Complex.I).re ∧ (((t : ℝ) : ℂ) * Complex.I).re < x₀
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
        exact ⟨by linarith [hx₀.2], hx₀.1⟩)
      hγ₁_im (fun t ht ↦ by simpa [seamPath] using ht)
  let g : CompactAnnulus ≃ₜ CompactAnnulus :=
    Φ₂.finalHomeomorph * (Φ₁.finalHomeomorph * (f * Θ.finalHomeomorph))
  have hfix_sub {Φ : AmbientIsotopy CompactAnnulus}
      (hbd : ∀ s : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (s, p) = p)
      (p : CompactAnnulus) (hp : p ∈ annulusBoundary) : Φ.finalHomeomorph p = p := by
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]; exact hbd 1 p hp
  have hg_bd_seam : ∀ p ∈ annulusBoundary ∪ annulusSeam, g p = p := by
    rintro p (hp | hp)
    · simp only [g, Homeomorph.mul_apply, hfix_sub hΘ_bd p hp, hfbd p hp,
        hfix_sub hΦ₁_bd p hp, hfix_sub hΦ₂_bd p hp]
    · rw [mem_annulusSeam_iff] at hp
      have hp_eq : p = stripToAnnulus ⟨seamPath p.2, by
          simp [annulusStrip_def, seamPath, p.2.property.1, p.2.property.2]⟩ := by
        rw [stripToAnnulus_apply]
        exact Prod.ext (by simp [seamPath, hp]) (Subtype.ext (by simp [seamPath]))
      rw [hp_eq]
      simp only [g, Homeomorph.mul_apply]
      rw [hΘ_fin p.2 _ (F.symm ⟨γ p.2, hγ.mem_strip p.2⟩).property]
      have hf_α : f (stripToAnnulus (F.symm ⟨γ p.2, hγ.mem_strip p.2⟩)) =
          stripToAnnulus ⟨γ p.2, hγ.mem_strip p.2⟩ := by
        rw [← hFcov, F.apply_symm_apply]
      have hα_sub : (⟨α p.2, (F.symm ⟨γ p.2, hγ.mem_strip p.2⟩).property⟩ : annulusStrip) =
          F.symm ⟨γ p.2, hγ.mem_strip p.2⟩ := Subtype.ext rfl
      rw [hα_sub, hf_α]
      have hΦ₁_γ : Φ₁.finalHomeomorph (stripToAnnulus ⟨γ p.2, hγ.mem_strip p.2⟩) =
          stripToAnnulus ⟨γ₁ p.2, (Ψ₁.finalHomeomorph ⟨γ p.2, hγ.mem_strip p.2⟩).property⟩ := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, ← hΨ₁_cov]
        congr 1; apply Subtype.ext
        rw [← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply]; rfl
      rw [hΦ₁_γ, hΦ₂_fin p.2 _
        (by simp [annulusStrip_def, seamPath, p.2.property.1, p.2.property.2])]
  obtain ⟨Φg, hΦg_fin, hΦg_bd⟩ :=
    Homeomorph.exists_ambientIsotopy_compactAnnulus_seam g hg_bd_seam
  let mkMem (h : CompactAnnulus ≃ₜ CompactAnnulus) (hh : ∀ p ∈ annulusBoundary, h p = p) :
      fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary :=
    ⟨h, (mem_fixingSubgroup_iff _).mpr hh⟩
  have hmem_of_iso {Φ : AmbientIsotopy CompactAnnulus}
      (hbd : ∀ s : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (s, p) = p) :
      mkMem Φ.finalHomeomorph (hfix_sub hbd) ∈
        Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
    rw [Homeomorph.mem_relIsotopyIdentitySubgroup_iff,
      Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy]
    exact ⟨Φ, rfl, hbd⟩
  have hΦg_mem : mkMem g (fun p hp ↦ hg_bd_seam p (Or.inl hp)) ∈
      Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
    rw [Homeomorph.mem_relIsotopyIdentitySubgroup_iff,
      Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy]
    exact ⟨Φg, hΦg_fin, fun s p hp ↦ hΦg_bd s p (Or.inl hp)⟩
  have hf_eq_prod : mkMem f hfbd =
      (mkMem Φ₁.finalHomeomorph (hfix_sub hΦ₁_bd))⁻¹ *
        ((mkMem Φ₂.finalHomeomorph (hfix_sub hΦ₂_bd))⁻¹ *
          (mkMem g (fun p hp ↦ hg_bd_seam p (Or.inl hp)) *
            (mkMem Θ.finalHomeomorph (hfix_sub hΘ_bd))⁻¹)) := by
    apply Subtype.ext
    change f =
      Φ₁.finalHomeomorph⁻¹ * (Φ₂.finalHomeomorph⁻¹ * (g * Θ.finalHomeomorph⁻¹))
    simp [g, mul_assoc]
  have hf_mem : mkMem f hfbd ∈
      Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
    rw [hf_eq_prod]
    exact mul_mem (inv_mem (hmem_of_iso hΦ₁_bd))
      (mul_mem (inv_mem (hmem_of_iso hΦ₂_bd))
        (mul_mem hΦg_mem (inv_mem (hmem_of_iso hΘ_bd))))
  rw [Homeomorph.mem_relIsotopyIdentitySubgroup_iff,
    Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy] at hf_mem
  exact hf_mem

end TauCeti

namespace TopologicalSpace

/-- **Annulus Mapping Class Group triviality (zero-twist criterion)**: every element `f` of
`Homeomorph.fixingSubgroup annulusBoundary` whose strip lift fixing `0` also fixes `Complex.I`
lies in `Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary`. -/
theorem mem_relIsotopyIdentitySubgroup_annulus_of_zero_twist
    (f : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary)
    (hzero : ∀ F : TauCeti.annulusStrip ≃ₜ TauCeti.annulusStrip,
      (∀ z, TauCeti.stripToAnnulus (F z) = f.val (TauCeti.stripToAnnulus z)) →
      (F ⟨0, by simp [TauCeti.annulusStrip_def]⟩ : ℂ) = 0 →
      (F ⟨Complex.I, by simp [TauCeti.annulusStrip_def]⟩ : ℂ) = Complex.I) :
    f ∈ Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
  rw [Homeomorph.mem_relIsotopyIdentitySubgroup_iff,
    Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy]
  exact TauCeti.exists_ambientIsotopy_annulus_rel_boundary_of_zero_twist f.val
    ((mem_fixingSubgroup_iff _).mp f.property) hzero

/-- **Full Annulus Mapping Class Group Theorem**: the Dehn-twist homomorphism
`annulusTwistHom : Multiplicative ℤ →* RelMappingClassGroup CompactAnnulus annulusBoundary` is
bijective. -/
theorem bijective_annulusTwistHom : Function.Bijective annulusTwistHom := by
  refine ⟨annulusTwistHom_injective, fun x ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective annulusBoundary x
  have hfbd : ∀ p ∈ annulusBoundary, f.val p = p := (mem_fixingSubgroup_iff _).mp f.property
  obtain ⟨F, k, hFcov, -, hF_bot, hF_top⟩ := TauCeti.exists_strip_lift_homeo f.val hfbd
  have hF0 : (F ⟨0, by simp [TauCeti.annulusStrip_def]⟩ : ℂ) = 0 :=
    congrArg Subtype.val (hF_bot ⟨0, by simp [TauCeti.annulusStrip_def]⟩ rfl)
  have hFI :
      (F ⟨Complex.I, by simp [TauCeti.annulusStrip_def]⟩ : ℂ) = Complex.I + (k : ℂ) := by
    have := congrArg Subtype.val (hF_top ⟨Complex.I, by simp [TauCeti.annulusStrip_def]⟩ rfl)
    simpa [TauCeti.stripShift_coe] using this
  refine ⟨Multiplicative.ofAdd k, ?_⟩
  rw [annulusTwistHom_ofAdd, eq_comm, Homeomorph.RelMappingClassGroup.mk_eq_mk_iff]
  have hmem : annulusTwist (-k) * f ∈
      Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
    refine mem_relIsotopyIdentitySubgroup_annulus_of_zero_twist (annulusTwist (-k) * f) ?_
    intro G hGcov hG0
    let G₀ := F.trans (TauCeti.twistStripLift (-k))
    have hG₀cov (z : TauCeti.annulusStrip) :
        TauCeti.stripToAnnulus (G₀ z) = (annulusTwist (-k) * f).val (TauCeti.stripToAnnulus z) := by
      change TauCeti.stripToAnnulus (TauCeti.twistStripLift (-k) (F z)) =
        annulusTwistHomeo (-k) (f.val (TauCeti.stripToAnnulus z))
      rw [TauCeti.stripToAnnulus_twistStripLift, hFcov]
    have hG₀0 : G₀ ⟨0, by simp [TauCeti.annulusStrip_def]⟩ =
        ⟨0, by simp [TauCeti.annulusStrip_def]⟩ :=
      Subtype.ext (by
        change (F ⟨0, _⟩ : ℂ) + ((-k : ℤ) : ℂ) * ((F ⟨0, _⟩ : ℂ).im : ℂ) = 0
        simp [hF0])
    have hG_eq : G = G₀ := Homeomorph.ext fun z ↦ congrFun
      (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq G.continuous G₀.continuous
        (funext fun w ↦ by rw [Function.comp_apply, Function.comp_apply, hGcov, hG₀cov])
        ⟨0, by simp [TauCeti.annulusStrip_def]⟩ (by rw [hG₀0]; exact Subtype.ext hG0)) z
    rw [hG_eq]
    change (F ⟨Complex.I, _⟩ : ℂ) + ((-k : ℤ) : ℂ) * ((F ⟨Complex.I, _⟩ : ℂ).im : ℂ) =
      Complex.I
    rw [hFI]; simp only [Complex.add_im, Complex.I_im, Complex.intCast_im, add_zero,
      Complex.ofReal_one, mul_one, Int.cast_neg]; ring
  have hrel := Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mp hmem
  have hmul : f = annulusTwist k * (annulusTwist (-k) * f) := by
    rw [← mul_assoc, ← annulusTwist_add, add_neg_cancel, annulusTwist_zero, one_mul]
  rw [hmul]
  have h1 := Homeomorph.IsRelIsotopic.refl_of_mem (annulusTwist k).property
  simpa [mul_one] using (h1.mul hrel).symm

/-- Canonical group isomorphism
`Multiplicative ℤ ≃* Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary`. -/
noncomputable def relMappingClassGroupCompactAnnulusMulEquiv :
    Multiplicative ℤ ≃* Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary :=
  MulEquiv.ofBijective annulusTwistHom bijective_annulusTwistHom

/-- Evaluation of `relMappingClassGroupCompactAnnulusMulEquiv`. -/
@[simp]
theorem relMappingClassGroupCompactAnnulusMulEquiv_apply (g : Multiplicative ℤ) :
    relMappingClassGroupCompactAnnulusMulEquiv g = annulusTwistHom g := by rfl

end TopologicalSpace

/-! ### 2. Annulus Core-Curve Isotopy Theorems -/

namespace TauCeti

section CoreCurveIsotopy

/-- Piecewise-linear radial map sending `[0, 1]` onto `[r₁, r₂]` with `1 / 2 ↦ r₀`. -/
private noncomputable def radMap (r₁ r₀ r₂ s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then r₁ + 2 * (r₀ - r₁) * s else r₀ + 2 * (r₂ - r₀) * (s - 1 / 2)

/-- Inverse radial map sending `[r₁, r₂]` onto `[0, 1]` with `r₀ ↦ 1 / 2`. -/
private noncomputable def radInv (r₁ r₀ r₂ r : ℝ) : ℝ :=
  if r ≤ r₀ then (r - r₁) / (2 * (r₀ - r₁)) else 1 / 2 + (r - r₀) / (2 * (r₂ - r₀))

private lemma radMap_bounds {r₁ r₀ r₂ : ℝ} (h10 : r₁ < r₀) (h02 : r₀ < r₂) (s : I) :
    r₁ ≤ radMap r₁ r₀ r₂ s ∧ radMap r₁ r₀ r₂ s ≤ r₂ := by
  dsimp only [radMap]; split_ifs with h
  · exact ⟨by nlinarith [s.property.1], by nlinarith [s.property.2]⟩
  · exact ⟨by nlinarith, by nlinarith [s.property.2]⟩

private lemma continuous_radMap (r₁ r₀ r₂ : ℝ) :
    Continuous (fun s : I ↦ radMap r₁ r₀ r₂ s) :=
  Continuous.if_le
    (continuous_const.add (continuous_const.mul continuous_subtypeVal))
    (continuous_const.add (continuous_const.mul (continuous_subtypeVal.sub continuous_const)))
    continuous_subtypeVal continuous_const
    (fun s hs ↦ by rw [hs]; ring)

private lemma continuous_radInv {r₁ r₀ : ℝ} (h10 : r₁ < r₀) (r₂ : ℝ) :
    Continuous (fun r : ℝ ↦ radInv r₁ r₀ r₂ r) :=
  Continuous.if_le
    ((continuous_id.sub continuous_const).div_const _)
    (continuous_const.add ((continuous_id.sub continuous_const).div_const _))
    continuous_id continuous_const
    (fun r hr ↦ by rw [hr]; field_simp [(sub_pos.mpr h10).ne']; ring)

private lemma mem_unitSphere_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.mpr hz

private def mkCircle (z : ℂ) (hz : ‖z‖ = 1) : Circle :=
  ⟨z, mem_unitSphere_of_norm_eq_one hz⟩

/-- Standard radial homeomorphism `CompactAnnulus ≃ₜ ↥(closedBall 0 r₂ \ ball 0 r₁)` carrying
`univ ×ˢ {0}` to `sphere 0 r₁`, `univ ×ˢ {1/2}` to `sphere 0 r₀`, and `univ ×ˢ {1}` to
`sphere 0 r₂`. -/
private noncomputable def stdComplexAnnulus {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) :
    CompactAnnulus ≃ₜ ↥(closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) where
  toFun p :=
    ⟨(radMap r₁ r₀ r₂ p.2 : ℂ) * (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ), by
      have hb := radMap_bounds h10 h02 p.2
      have hpos : 0 < radMap r₁ r₀ r₂ p.2 := lt_of_lt_of_le hr₁ hb.1
      have hn : ‖(radMap r₁ r₀ r₂ p.2 : ℂ) *
          (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)‖ = radMap r₁ r₀ r₂ p.2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, Circle.norm_coe, mul_one]
      exact ⟨mem_closedBall_zero_iff.mpr (by rw [hn]; exact hb.2),
        fun h ↦ not_lt_of_ge hb.1 (by rw [← hn]; exact mem_ball_zero_iff.mp h)⟩⟩
  invFun z :=
    have hz_ge : r₁ ≤ ‖(z : ℂ)‖ := not_lt.mp fun h ↦ z.property.2 (mem_ball_zero_iff.mpr h)
    have hz_pos : 0 < ‖(z : ℂ)‖ := lt_of_lt_of_le hr₁ hz_ge
    have hz_le : ‖(z : ℂ)‖ ≤ r₂ := mem_closedBall_zero_iff.mp z.property.1
    ((AddCircle.homeomorphCircle one_ne_zero).symm
      (mkCircle ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) <| by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']),
     ⟨radInv r₁ r₀ r₂ ‖(z : ℂ)‖, by
      dsimp only [radInv]; split_ifs with h
      · exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
      · have hnn : 0 ≤ (‖(z : ℂ)‖ - r₀) / (2 * (r₂ - r₀)) :=
          div_nonneg (by linarith) (by linarith)
        have hle : (‖(z : ℂ)‖ - r₀) / (2 * (r₂ - r₀)) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
        exact ⟨by linarith, by linarith⟩⟩)
  left_inv := fun ⟨θ, s⟩ ↦ by
    have hb := radMap_bounds h10 h02 s
    have hpos : 0 < radMap r₁ r₀ r₂ s := lt_of_lt_of_le hr₁ hb.1
    let cθ : Circle := AddCircle.homeomorphCircle one_ne_zero θ
    have hn : ‖(radMap r₁ r₀ r₂ s : ℂ) * (cθ : ℂ)‖ = radMap r₁ r₀ r₂ s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, Circle.norm_coe, mul_one]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp only
      have hdiv : (radMap r₁ r₀ r₂ s : ℂ) * (cθ : ℂ) /
          (‖(radMap r₁ r₀ r₂ s : ℂ) * (cθ : ℂ)‖ : ℂ) = (cθ : ℂ) := by
        rw [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
      have hcEq : mkCircle ((radMap r₁ r₀ r₂ s : ℂ) * (cθ : ℂ) /
          (‖(radMap r₁ r₀ r₂ s : ℂ) * (cθ : ℂ)‖ : ℂ)) (by rw [hdiv, Circle.norm_coe]) = cθ :=
        Subtype.ext hdiv
      rw [hcEq, (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply]
    · dsimp only; rw [hn]; dsimp only [radInv, radMap]
      split_ifs with h1 h2 h3
      · field_simp [(sub_pos.mpr h10).ne']; ring
      · exfalso
        have : 2 * (r₀ - r₁) * (s : ℝ) ≤ r₀ - r₁ := by nlinarith
        linarith
      · exfalso
        have : 0 < 2 * (r₂ - r₀) * ((s : ℝ) - 1 / 2) := by nlinarith
        linarith
      · field_simp [(sub_pos.mpr h02).ne']; ring
  right_inv := fun z ↦ Subtype.ext <| by
    have hz_ge : r₁ ≤ ‖(z : ℂ)‖ := not_lt.mp fun h ↦ z.property.2 (mem_ball_zero_iff.mpr h)
    have hz_pos : 0 < ‖(z : ℂ)‖ := lt_of_lt_of_le hr₁ hz_ge
    dsimp only
    rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
    change (radMap r₁ r₀ r₂ (radInv r₁ r₀ r₂ ‖(z : ℂ)‖) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = (z : ℂ)
    have hrad_inv :
        radMap r₁ r₀ r₂ (radInv r₁ r₀ r₂ ‖(z : ℂ)‖) = ‖(z : ℂ)‖ := by
      dsimp only [radMap, radInv]; split_ifs with h1 h2 h3
      · field_simp [(sub_pos.mpr h10).ne']; ring
      · exfalso
        have : (‖(z : ℂ)‖ - r₁) / (2 * (r₀ - r₁)) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
        linarith
      · exfalso
        have : 0 < (‖(z : ℂ)‖ - r₀) / (2 * (r₂ - r₀)) :=
          div_pos (by linarith) (by linarith)
        linarith
      · field_simp [(sub_pos.mpr h02).ne']; ring
    rw [hrad_inv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
  continuous_toFun := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp ((continuous_radMap r₁ r₀ r₂).comp continuous_snd)).mul
      (continuous_subtypeVal.comp
        ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_fst))) _
  continuous_invFun := by
    have hnz :
        ∀ z : ↥(closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁), (‖(z : ℂ)‖ : ℂ) ≠ 0 :=
      fun z ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hr₁
        (not_lt.mp fun h ↦ z.property.2 (mem_ball_zero_iff.mpr h))).ne'
    exact ((AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
      (Continuous.subtype_mk
        (continuous_subtypeVal.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtypeVal)) hnz) _))
      |>.prodMk (Continuous.subtype_mk
        ((continuous_radInv h10 r₂).comp (continuous_norm.comp continuous_subtypeVal)) _)

private lemma stdComplexAnnulus_coe {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) (p : CompactAnnulus) :
    (stdComplexAnnulus hr₁ h10 h02 p : ℂ) =
      (radMap r₁ r₀ r₂ p.2 : ℂ) *
        (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ) := by rfl

/-- Glue two continuous maps on `CompactAnnulus` that agree along the seam `s = 1` / `s = 0`. -/
private noncomputable def glueHalfAnnulus (f₁ f₂ : CompactAnnulus → ℂ)
    (p : CompactAnnulus) : ℂ :=
  if h : (p.2 : ℝ) ≤ 1 / 2 then
    f₁ (p.1, ⟨2 * (p.2 : ℝ), by linarith [p.2.property.1], by linarith⟩)
  else
    f₂ (p.1, ⟨2 * (p.2 : ℝ) - 1, by linarith, by linarith [p.2.property.2]⟩)

private lemma continuous_glueHalfAnnulus {f₁ f₂ : CompactAnnulus → ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hmatch : ∀ θ, f₁ (θ, 1) = f₂ (θ, 0)) :
    Continuous (glueHalfAnnulus f₁ f₂) := by
  let S₁ : Set CompactAnnulus := {p | (p.2 : ℝ) ≤ 1 / 2}
  let S₂ : Set CompactAnnulus := {p | (1 / 2 : ℝ) ≤ (p.2 : ℝ)}
  have hcov : S₁ ∪ S₂ = univ := by
    ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
  refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const)
    (isClosed_le continuous_const (continuous_subtypeVal.comp continuous_snd)))
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : S₁.domRestrict (glueHalfAnnulus f₁ f₂) = fun q : S₁ ↦
        f₁ (q.val.1, ⟨2 * (q.val.2 : ℝ), by linarith [q.val.2.property.1],
          by have hq : (q.val.2 : ℝ) ≤ 1 / 2 := q.property; linarith⟩) := by
      ext ⟨p, hp⟩
      have hp' : (p.2 : ℝ) ≤ 1 / 2 := hp
      change glueHalfAnnulus f₁ f₂ p = _; dsimp only [glueHalfAnnulus]
      split_ifs with h
      · rfl
      · exact absurd hp' h
    rw [hEq]
    exact hf₁.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
      (Continuous.subtype_mk (continuous_const.mul
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))) _))
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : S₂.domRestrict (glueHalfAnnulus f₁ f₂) = fun q : S₂ ↦
        f₂ (q.val.1, ⟨2 * (q.val.2 : ℝ) - 1,
          by have hq : (1 / 2 : ℝ) ≤ q.val.2 :=
              q.property; linarith, by linarith [q.val.2.property.2]⟩) := by
      ext ⟨p, hp⟩
      have hp' : (1 / 2 : ℝ) ≤ p.2 := hp
      change glueHalfAnnulus f₁ f₂ p = _; dsimp only [glueHalfAnnulus]; split_ifs with h
      · have hhalf : (p.2 : ℝ) = 1 / 2 := le_antisymm h hp'
        have e1 : (⟨2 * (p.2 : ℝ), by linarith [p.2.property.1], by linarith⟩ : I) = 1 :=
          Subtype.ext (by change 2 * (p.2 : ℝ) = 1; linarith)
        have e2 : (⟨2 * (p.2 : ℝ) - 1, by linarith, by linarith [p.2.property.2]⟩ : I) = 0 :=
          Subtype.ext (by change 2 * (p.2 : ℝ) - 1 = 0; linarith)
        rw [e1, e2, hmatch]
      · rfl
    rw [hEq]
    exact hf₂.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
      (Continuous.subtype_mk ((continuous_const.mul
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))).sub
          continuous_const) _))

/-- **Planar Annulus Core-Curve Isotopy Theorem**: given `0 < r₁ < r₀ < r₂` and a planar
Jordan curve `J ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}` with `0 ∈ filledHull J`, there is an ambient
isotopy `Φ : AmbientIsotopy ℂ` fixing `{z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}ᶜ` pointwise throughout such
that `Φ.finalHomeomorph '' Metric.sphere (0 : ℂ) r₀ = J`. -/
theorem exists_ambientIsotopy_complex_annulus_core {r₁ r₀ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h10 : r₁ < r₀) (h02 : r₀ < r₂)
    {J : Set ℂ} (hJ : IsJordanCurve J)
    (hJ_ann : J ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (h0_in : (0 : ℂ) ∈ filledHull J) :
    ∃ Φ : AmbientIsotopy ℂ,
      (∀ t : I, ∀ z : ℂ,
        (‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖) → Φ.toContinuousMap (t, z) = z) ∧
      Φ.finalHomeomorph '' sphere (0 : ℂ) r₀ = J := by
  have : CompactSpace CompactAnnulus := compactSpace_compactAnnulus
  have hr₂ : 0 < r₂ := hr₁.trans (h10.trans h02)
  have hS1_jc : IsJordanCurve (sphere (0 : ℂ) r₁) := isJordanCurve_sphere 0 hr₁
  have hS2_jc : IsJordanCurve (sphere (0 : ℂ) r₂) := isJordanCurve_sphere 0 hr₂
  have hcb1_sub_J : closedBall (0 : ℂ) r₁ ⊆ filledHull J \ J := by
    have hdisj : closedBall (0 : ℂ) r₁ ⊆ Jᶜ := fun z hz hJ_mem ↦
      not_lt_of_ge (mem_closedBall_zero_iff.mp hz) (hJ_ann hJ_mem).1
    intro z hz
    have hcc := (convex_closedBall (0 : ℂ) r₁).isPreconnected.subset_connectedComponentIn
      (mem_closedBall_self hr₁.le) hdisj hz
    exact ⟨(mem_filledHull_iff_of_mem_connectedComponentIn hcc).mpr h0_in, hdisj hz⟩
  have hS1_sub_J : sphere (0 : ℂ) r₁ ⊆ filledHull J \ J :=
    sphere_subset_closedBall.trans hcb1_sub_J
  have hJ_sub_S2 : J ⊆ filledHull (sphere (0 : ℂ) r₂) \ sphere (0 : ℂ) r₂ := by
    rw [filledHull_sphere 0 hr₂.le, closedBall_sdiff_sphere]
    exact fun z hz ↦ mem_ball_zero_iff.mpr (hJ_ann hz).2
  obtain ⟨e₁, he₁0, he₁1⟩ :=
    exists_homeomorph_compactAnnulus_of_jordanCurves hS1_jc hJ hS1_sub_J
  obtain ⟨e₂, he₂0, he₂1⟩ :=
    exists_homeomorph_compactAnnulus_of_jordanCurves hJ hS2_jc hJ_sub_S2
  let cH : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hS1_eq :
      filledHull (sphere (0 : ℂ) r₁) \ sphere (0 : ℂ) r₁ = ball (0 : ℂ) r₁ := by
    rw [filledHull_sphere 0 hr₁.le, closedBall_sdiff_sphere]
  have hS2_eq : filledHull (sphere (0 : ℂ) r₂) = closedBall (0 : ℂ) r₂ :=
    filledHull_sphere 0 hr₂.le
  let mkBdryHomeo {A : Set ℂ} {S : Set ℂ} (e : CompactAnnulus ≃ₜ A) (s : I)
      (himg : (fun p : CompactAnnulus ↦ (e p : ℂ)) '' (univ ×ˢ {s}) = S) :
      AddCircle (1 : ℝ) ≃ₜ S :=
    have hmem (θ : AddCircle (1 : ℝ)) : (e (θ, s) : ℂ) ∈ S :=
      himg ▸ ⟨(θ, s), ⟨mem_univ _, mem_singleton_iff.mpr rfl⟩, rfl⟩
    let f : AddCircle (1 : ℝ) → S := fun θ ↦ ⟨(e (θ, s) : ℂ), hmem θ⟩
    have hcont : Continuous f :=
      Continuous.subtype_mk (continuous_subtypeVal.comp
        (e.continuous.comp (continuous_id.prodMk continuous_const))) _
    have hbij : Bijective f :=
      ⟨fun θ₁ θ₂ h ↦ by
        have hv : (e (θ₁, s) : ℂ) = (e (θ₂, s) : ℂ) := by
          simpa [f] using congrArg Subtype.val h
        exact (Prod.mk.inj (e.injective (Subtype.ext hv))).1,
       fun ⟨z, hz⟩ ↦ by
        rw [← himg] at hz; rcases hz with ⟨⟨θ, s'⟩, ⟨-, hs'⟩, rfl⟩
        have hs'Eq : s' = s := mem_singleton_iff.mp hs'
        exact ⟨θ, Subtype.ext (by
          change (e (θ, s) : ℂ) = (e (θ, s') : ℂ); rw [hs'Eq])⟩⟩
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont
  let b10 : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℂ) r₁ := mkBdryHomeo e₁ 0 he₁0
  let b11 : AddCircle (1 : ℝ) ≃ₜ J := mkBdryHomeo e₁ 1 he₁1
  let b20 : AddCircle (1 : ℝ) ≃ₜ J := mkBdryHomeo e₂ 0 he₂0
  let b21 : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℂ) r₂ := mkBdryHomeo e₂ 1 he₂1
  let s1Homeo : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℂ) r₁ :=
    cH.trans (sphereCircleHomeomorph (0 : ℂ) hr₁).symm
  let s2Homeo : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℂ) r₂ :=
    cH.trans (sphereCircleHomeomorph (0 : ℂ) hr₂).symm
  let φ₁ : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := s1Homeo.trans b10.symm
  let e₁' := (φ₁.prodCongr (Homeomorph.refl I)).trans e₁
  let φ_J : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := φ₁.trans (b11.trans b20.symm)
  let e₂' := (φ_J.prodCongr (Homeomorph.refl I)).trans e₂
  have he₁'_0 (θ : AddCircle (1 : ℝ)) :
      (e₁' (θ, 0) : ℂ) = (r₁ : ℂ) * (cH θ : ℂ) := by
    have := congrArg Subtype.val (b10.apply_symm_apply (s1Homeo θ))
    change (b10 (b10.symm (s1Homeo θ)) : ℂ) = (r₁ : ℂ) * (cH θ : ℂ)
    rw [this]
    change (((sphereCircleHomeomorph (0 : ℂ) hr₁).symm (cH θ) : sphere (0 : ℂ) r₁) : ℂ) = _
    rw [coe_sphereCircleHomeomorph_symm_apply, zero_add]
  have he₁'e₂'_match (θ : AddCircle (1 : ℝ)) :
      (e₁' (θ, 1) : ℂ) = (e₂' (θ, 0) : ℂ) := by
    change (b11 (φ₁ θ) : ℂ) = (b20 (b20.symm (b11 (φ₁ θ))) : ℂ)
    rw [b20.apply_symm_apply]
  let ψ : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := φ_J.trans (b21.trans s2Homeo.symm)
  have he₂'_1 (θ : AddCircle (1 : ℝ)) :
      (e₂' (θ, 1) : ℂ) = (r₂ : ℂ) * (cH (ψ θ) : ℂ) := by
    have h1 := congrArg Subtype.val (s2Homeo.apply_symm_apply (b21 (φ_J θ)))
    change (b21 (φ_J θ) : ℂ) = _
    rw [← h1]
    change (((sphereCircleHomeomorph (0 : ℂ) hr₂).symm (cH (ψ θ)) :
      sphere (0 : ℂ) r₂) : ℂ) = _
    rw [coe_sphereCircleHomeomorph_symm_apply, zero_add]
  have hJ_sub_cb : filledHull J ⊆ closedBall (0 : ℂ) r₂ := by
    have hsub : J ⊆ filledHull (sphere (0 : ℂ) r₂) := fun z hz ↦ by
      rw [hS2_eq]; exact ball_subset_closedBall (mem_ball_zero_iff.mpr (hJ_ann hz).2)
    rw [← hS2_eq]
    exact (filledHull_mono hsub).trans (by rw [filledHull_filledHull])
  have hmem_glue
      {g₂ : CompactAnnulus → ↥(filledHull (sphere (0 : ℂ) r₂) \ (filledHull J \ J))}
      (p : CompactAnnulus) :
      glueHalfAnnulus (fun q ↦ (e₁' q : ℂ)) (fun q ↦ (g₂ q : ℂ)) p ∈
        closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁ := by
    dsimp only [glueHalfAnnulus]; split_ifs with h
    · obtain ⟨hm1, hm2⟩ :=
        (e₁' (p.1, ⟨2 * (p.2 : ℝ), by linarith [p.2.property.1], by linarith⟩)).property
      exact ⟨hJ_sub_cb hm1, fun hb ↦ hm2 ((Set.ext_iff.mp hS1_eq _).mpr hb)⟩
    · obtain ⟨hm1, hm2⟩ :=
        (g₂ (p.1, ⟨2 * (p.2 : ℝ) - 1, by linarith, by linarith [p.2.property.2]⟩)).property
      exact ⟨(Set.ext_iff.mp hS2_eq _).mp hm1,
        fun hb ↦ hm2 (hcb1_sub_J (ball_subset_closedBall hb))⟩
  let Hfun := glueHalfAnnulus (fun q ↦ (e₁' q : ℂ)) (fun q ↦ (e₂' q : ℂ))
  have hH_cont : Continuous Hfun :=
    continuous_glueHalfAnnulus (continuous_subtypeVal.comp e₁'.continuous)
      (continuous_subtypeVal.comp e₂'.continuous) he₁'e₂'_match
  have hH_nz (p : CompactAnnulus) : Hfun p ≠ 0 := fun h0 ↦
    (hmem_glue (g₂ := fun q ↦ e₂' q) p).2 (by change Hfun p ∈ _; rw [h0]; exact mem_ball_self hr₁)
  let ψC : Circle ≃ₜ Circle := cH.symm.trans (ψ.trans cH)
  have hψC_orient : Homeomorph.circleOrientationHom ψC = 1 := by
    let Hq : I × Circle → ℂ := fun q ↦ Hfun (cH.symm q.2, q.1)
    have hHq_cont : Continuous Hq :=
      hH_cont.comp ((cH.symm.continuous.comp continuous_snd).prodMk continuous_fst)
    have hhom : (ContinuousMap.id Circle).Homotopic ψC.toContinuousMap := by
      refine ⟨{ toFun := fun q ↦ ⟨Hq q / (‖Hq q‖ : ℂ), mem_unitSphere_of_norm_eq_one <| by
                  have hpos : 0 < ‖Hq q‖ := norm_pos_iff.mpr (hH_nz _)
                  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
                    div_self hpos.ne']⟩
                continuous_toFun := Continuous.subtype_mk
                  (hHq_cont.div (Complex.continuous_ofReal.comp (continuous_norm.comp hHq_cont))
                    (fun q ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hH_nz _)))) _
                map_zero_left := fun u ↦ Subtype.ext <| by
                  have h0 : Hq (0, u) = (r₁ : ℂ) * (u : ℂ) := by
                    dsimp only [Hq, Hfun, glueHalfAnnulus]
                    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
                    simp only [hle, ↓reduceDIte]
                    have e0 : (⟨2 * ((0 : I) : ℝ), by norm_num, by norm_num⟩ : I) = 0 :=
                      Subtype.ext (by norm_num)
                    rw [e0, he₁'_0, cH.apply_symm_apply]
                  simp only [h0, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg hr₁.le, Circle.norm_coe, mul_one,
                    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr₁.ne'),
                    ContinuousMap.id_apply]
                map_one_left := fun u ↦ Subtype.ext <| by
                  have h1 : Hq (1, u) = (r₂ : ℂ) * (ψC u : ℂ) := by
                    dsimp only [Hq, Hfun, glueHalfAnnulus]
                    have hgt : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
                    simp only [hgt, ↓reduceDIte]
                    have e1 : (⟨2 * ((1 : I) : ℝ) - 1, by norm_num, by norm_num⟩ : I) = 1 :=
                      Subtype.ext (by norm_num)
                    rw [e1, he₂'_1]; rfl
                  simp only [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le,
                    Circle.norm_coe, mul_one,
                    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr₂.ne'),
                    Homeomorph.coe_toContinuousMap] }⟩
    exact (Homeomorph.homotopic_iff_circleOrientationHom_eq.mp hhom.symm).trans
      Homeomorph.circleOrientationHom_refl
  obtain ⟨Φψ, hΦψ_fin⟩ :=
    Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one
      ψC.symm (by rw [Homeomorph.circleOrientationHom_symm, hψC_orient, inv_one])
  let ΦA : AmbientIsotopy (AddCircle (1 : ℝ)) := Φψ.transport cH.symm
  have hΦA_fin (θ : AddCircle (1 : ℝ)) : ΦA.finalHomeomorph θ = ψ.symm θ := by
    rw [show ΦA.finalHomeomorph θ = cH.symm (Φψ.finalHomeomorph (cH θ)) by
      simp [ΦA, AmbientIsotopy.finalHomeomorph_transport], hΦψ_fin]
    change cH.symm (cH (ψ.symm (cH.symm (cH θ)))) = ψ.symm θ; simp
  let e₂'' : CompactAnnulus ≃ₜ ↥(filledHull (sphere (0 : ℂ) r₂) \ (filledHull J \ J)) :=
    { toFun := fun p ↦ e₂' (ΦA.toContinuousMap (p.2, p.1), p.2)
      invFun := fun z ↦
        let q := e₂'.symm z; ((ΦA.totalHomeomorph.symm (q.2, q.1)).2, q.2)
      left_inv := fun ⟨θ, s⟩ ↦ by
        dsimp only; rw [e₂'.symm_apply_apply]
        refine Prod.ext ?_ rfl
        have := congrArg Prod.snd (ΦA.totalHomeomorph.symm_apply_apply (s, θ))
        simpa [AmbientIsotopy.totalHomeomorph_apply] using this
      right_inv := fun z ↦ by
        dsimp only
        have ht := ΦA.totalHomeomorph_symm_fst ((e₂'.symm z).2, (e₂'.symm z).1)
        have hv := congrArg Prod.snd (ΦA.totalHomeomorph.apply_symm_apply
          ((e₂'.symm z).2, (e₂'.symm z).1))
        rw [AmbientIsotopy.totalHomeomorph_apply] at hv; dsimp only at hv
        rw [← Prod.mk.eta (p := ΦA.totalHomeomorph.symm ((e₂'.symm z).2, (e₂'.symm z).1)),
          ht] at hv
        rw [hv, e₂'.apply_symm_apply]
      continuous_toFun := e₂'.continuous.comp
        ((ΦA.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd)
      continuous_invFun :=
        (continuous_snd.comp (ΦA.totalHomeomorph.symm.continuous.comp
          ((continuous_snd.comp e₂'.symm.continuous).prodMk
            (continuous_fst.comp e₂'.symm.continuous)))).prodMk
          (continuous_snd.comp e₂'.symm.continuous) }
  have he₂''_0 (θ : AddCircle (1 : ℝ)) : (e₂'' (θ, 0) : ℂ) = (e₁' (θ, 1) : ℂ) := by
    change (e₂' (ΦA.toContinuousMap (0, θ), 0) : ℂ) = _
    rw [ΦA.map_zero_left, he₁'e₂'_match]
  have he₂''_1 (θ : AddCircle (1 : ℝ)) :
      (e₂'' (θ, 1) : ℂ) = (r₂ : ℂ) * (cH θ : ℂ) := by
    change (e₂' (ΦA.toContinuousMap (1, θ), 1) : ℂ) = _
    rw [← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΦA_fin,
      he₂'_1, ψ.apply_symm_apply]
  let H'fun := glueHalfAnnulus (fun q ↦ (e₁' q : ℂ)) (fun q ↦ (e₂'' q : ℂ))
  have hH'_cont : Continuous H'fun :=
    continuous_glueHalfAnnulus (continuous_subtypeVal.comp e₁'.continuous)
      (continuous_subtypeVal.comp e₂''.continuous) (fun θ ↦ (he₂''_0 θ).symm)
  have he₁'_J_iff (p : CompactAnnulus) : (e₁' p : ℂ) ∈ J ↔ p.2 = 1 := by
    rcases p with ⟨θ₀, s₀⟩
    constructor
    · intro hp
      obtain ⟨⟨θ, s⟩, ⟨-, hs⟩, hEq⟩ := (Set.ext_iff.mp he₁1 _).mpr hp
      exact (Prod.mk.inj (e₁.injective (Subtype.ext hEq.symm))).2.trans (mem_singleton_iff.mp hs)
    · rintro rfl
      exact (Set.ext_iff.mp he₁1 _).mp
        ⟨(φ₁ θ₀, 1), ⟨mem_univ _, mem_singleton_iff.mpr rfl⟩, rfl⟩
  have he₂''_J_iff (p : CompactAnnulus) : (e₂'' p : ℂ) ∈ J ↔ p.2 = 0 := by
    rcases p with ⟨θ₀, s₀⟩
    constructor
    · intro hp
      obtain ⟨⟨θ, s⟩, ⟨-, hs⟩, hEq⟩ := (Set.ext_iff.mp he₂0 _).mpr hp
      exact (Prod.mk.inj (e₂.injective (Subtype.ext hEq.symm))).2.trans (mem_singleton_iff.mp hs)
    · rintro rfl
      exact (Set.ext_iff.mp he₂0 _).mp
        ⟨(φ_J (ΦA.toContinuousMap (0, θ₀)), 0), ⟨mem_univ _, mem_singleton_iff.mpr rfl⟩, rfl⟩
  have hH'_bij : Bijective (fun p : CompactAnnulus ↦ (⟨H'fun p, hmem_glue p⟩ :
      ↥(closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁))) := by
    constructor
    · intro p₁ p₂ hEq; have h := congrArg Subtype.val hEq
      dsimp only [H'fun, glueHalfAnnulus] at h
      split_ifs at h with h1 h2
      · obtain ⟨hθ, hs⟩ := Prod.mk.inj (e₁'.injective (Subtype.ext h))
        refine Prod.ext hθ (Subtype.ext ?_)
        have hs' := congrArg Subtype.val hs; dsimp only at hs'; linarith
      · let q₁ : CompactAnnulus :=
          (p₁.1, ⟨2 * (p₁.2 : ℝ), by linarith [p₁.2.property.1], by linarith⟩)
        let q₂ : CompactAnnulus :=
          (p₂.1, ⟨2 * (p₂.2 : ℝ) - 1, by linarith, by linarith [p₂.2.property.2]⟩)
        have hm1 := (e₁' q₁).property; have hm2 := (e₂'' q₂).property
        have hinJ : (e₂'' q₂ : ℂ) ∈ J := by
          by_contra hnot; exact hm2.2 ⟨h ▸ hm1.1, hnot⟩
        have hq0 : (q₂.2 : ℝ) = 0 := congrArg Subtype.val ((he₂''_J_iff q₂).mp hinJ)
        dsimp only [q₂] at hq0; linarith
      · let q₁ : CompactAnnulus :=
          (p₁.1, ⟨2 * (p₁.2 : ℝ) - 1, by linarith, by linarith [p₁.2.property.2]⟩)
        let q₂ : CompactAnnulus :=
          (p₂.1, ⟨2 * (p₂.2 : ℝ), by linarith [p₂.2.property.1], by linarith⟩)
        have hm1 := (e₁' q₂).property; have hm2 := (e₂'' q₁).property
        have hinJ : (e₂'' q₁ : ℂ) ∈ J := by
          by_contra hnot; exact hm2.2 ⟨h.symm ▸ hm1.1, hnot⟩
        have hq0 : (q₁.2 : ℝ) = 0 := congrArg Subtype.val ((he₂''_J_iff q₁).mp hinJ)
        dsimp only [q₁] at hq0; linarith
      · obtain ⟨hθ, hs⟩ := Prod.mk.inj (e₂''.injective (Subtype.ext h))
        refine Prod.ext hθ (Subtype.ext ?_)
        have hs' := congrArg Subtype.val hs; dsimp only at hs'; linarith
    · rintro ⟨z, hz⟩
      by_cases hzJ : z ∈ filledHull J
      · obtain ⟨⟨θ, s⟩, hEq⟩ := e₁'.surjective ⟨z, hzJ, by rw [hS1_eq]; exact hz.2⟩
        refine ⟨(θ, ⟨(s : ℝ) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩),
          Subtype.ext ?_⟩
        dsimp only [H'fun, glueHalfAnnulus]
        have hle : (s : ℝ) / 2 ≤ 1 / 2 := by linarith [s.property.2]
        simp only [hle, ↓reduceDIte]
        have hsEq : (⟨2 * ((s : ℝ) / 2), by linarith [s.property.1], by linarith [s.property.2]⟩ :
            I) = s :=
          Subtype.ext (by ring)
        rw [hsEq]; exact congrArg Subtype.val hEq
      · obtain ⟨⟨θ, s⟩, hEq⟩ :=
          e₂''.surjective ⟨z, by rw [hS2_eq]; exact hz.1, fun h ↦ hzJ h.1⟩
        have hs_pos : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 fun h0 ↦ by
          have hEq' : (e₂'' (θ, s) : ℂ) = z := congrArg Subtype.val hEq
          exact hzJ (subset_filledHull (hEq' ▸ (he₂''_J_iff (θ, s)).mpr (Subtype.ext h0.symm)))
        refine ⟨(θ, ⟨(1 + (s : ℝ)) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩),
          Subtype.ext ?_⟩
        dsimp only [H'fun, glueHalfAnnulus]
        have hgt : ¬((1 + (s : ℝ)) / 2 ≤ 1 / 2) := by linarith
        simp only [hgt, ↓reduceDIte]
        have hsEq :
            (⟨2 * ((1 + (s : ℝ)) / 2) - 1, by linarith, by linarith [s.property.2]⟩ : I) = s :=
          Subtype.ext (by ring)
        rw [hsEq]; exact congrArg Subtype.val hEq
  let H' : CompactAnnulus ≃ₜ ↥(closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hH'_bij)
      (Continuous.subtype_mk hH'_cont _)
  let stdA := stdComplexAnnulus hr₁ h10 h02
  let h : CompactAnnulus ≃ₜ CompactAnnulus := H'.trans stdA.symm
  have hh_bd : ∀ p ∈ annulusBoundary, h p = p := by
    intro p hp; apply stdA.injective
    rw [show h p = stdA.symm (H' p) from rfl, stdA.apply_symm_apply]; apply Subtype.ext
    rcases (mem_annulusBoundary_iff p).mp hp with h0 | h1
    · rw [stdComplexAnnulus_coe]; change H'fun p = _
      dsimp only [H'fun, glueHalfAnnulus, radMap]
      have hle : (p.2 : ℝ) ≤ 1 / 2 := by linarith
      simp only [hle, ↓reduceDIte, ↓reduceIte]
      have e0 : (⟨2 * (p.2 : ℝ), by linarith [p.2.property.1], by linarith⟩ : I) = 0 :=
        Subtype.ext (by change 2 * (p.2 : ℝ) = (0 : I); rw [h0]; simp)
      rw [e0, he₁'_0, h0]; simp [cH]
    · rw [stdComplexAnnulus_coe]; change H'fun p = _
      dsimp only [H'fun, glueHalfAnnulus, radMap]
      have hgt : ¬((p.2 : ℝ) ≤ 1 / 2) := by linarith
      simp only [hgt, ↓reduceDIte, ↓reduceIte]
      have e1 : (⟨2 * (p.2 : ℝ) - 1, by linarith, by linarith [p.2.property.2]⟩ : I) = 1 :=
        Subtype.ext (by change 2 * (p.2 : ℝ) - 1 = (1 : I); rw [h1]; norm_num)
      rw [e1, he₂''_1, h1]; dsimp only [cH]; congr 1; norm_cast; ring
  obtain ⟨Fh, k, hFh_cov, hFh_shift, hFh_bot, hFh_top⟩ := exists_strip_lift_homeo h hh_bd
  have hFh_0 : (Fh ⟨0, by simp [annulusStrip_def]⟩ : ℂ) = 0 :=
    congrArg Subtype.val (hFh_bot ⟨0, by simp [annulusStrip_def]⟩ rfl)
  have hFh_I : (Fh ⟨Complex.I, by simp [annulusStrip_def]⟩ : ℂ) = Complex.I + (k : ℂ) := by
    have := congrArg Subtype.val (hFh_top ⟨Complex.I, by simp [annulusStrip_def]⟩ rfl)
    simpa [stripShift_coe] using this
  let h₀ : CompactAnnulus ≃ₜ CompactAnnulus := (annulusTwistHomeo (-k)).trans h
  have hh₀_bd : ∀ p ∈ annulusBoundary, h₀ p = p := fun p hp ↦ by
    change h (annulusTwistHomeo (-k) p) = p
    have htw : annulusTwistHomeo (-k) p = p :=
      (mem_fixingSubgroup_iff _).mp (annulusTwistHomeo_mem_fixingSubgroup (-k)) p hp
    rw [htw, hh_bd p hp]
  have hh₀_zero : ∀ G : annulusStrip ≃ₜ annulusStrip,
      (∀ z, stripToAnnulus (G z) = h₀ (stripToAnnulus z)) →
      (G ⟨0, by simp [annulusStrip_def]⟩ : ℂ) = 0 →
      (G ⟨Complex.I, by simp [annulusStrip_def]⟩ : ℂ) = Complex.I := by
    intro G hGcov hG0
    let G₀ := (twistStripLift (-k)).trans Fh
    have hG₀cov (z : annulusStrip) : stripToAnnulus (G₀ z) = h₀ (stripToAnnulus z) := by
      change stripToAnnulus (Fh (twistStripLift (-k) z)) =
        h (annulusTwistHomeo (-k) (stripToAnnulus z))
      rw [hFh_cov, stripToAnnulus_twistStripLift]
    have hG₀0 :
        G₀ ⟨0, by simp [annulusStrip_def]⟩ = ⟨0, by simp [annulusStrip_def]⟩ := by
      change Fh (twistStripLift (-k) ⟨0, _⟩) = _
      have ht0 : twistStripLift (-k) ⟨0, by simp [annulusStrip_def]⟩ =
          ⟨0, by simp [annulusStrip_def]⟩ := Subtype.ext (by simp [twistStripLift])
      rw [ht0]; exact Subtype.ext hFh_0
    have hG_eq : G = G₀ := Homeomorph.ext fun z ↦ congrFun
      (isCoveringMap_stripToAnnulus.eq_of_comp_eq G.continuous G₀.continuous
        (funext fun w ↦ by rw [Function.comp_apply, Function.comp_apply, hGcov, hG₀cov])
        ⟨0, by simp [annulusStrip_def]⟩ (by rw [hG₀0]; exact Subtype.ext hG0)) z
    rw [hG_eq]
    change (Fh (twistStripLift (-k) ⟨Complex.I, _⟩) : ℂ) = Complex.I
    have hTI : twistStripLift (-k) ⟨Complex.I, by simp [annulusStrip_def]⟩ =
        stripShift (-k) ⟨Complex.I, by simp [annulusStrip_def]⟩ :=
      Subtype.ext (by simp [twistStripLift, stripShift_coe])
    rw [hTI, hFh_shift, stripShift_coe, hFh_I]; push_cast; ring
  obtain ⟨ΦA₀, hΦA₀_fin, hΦA₀_bd⟩ :=
    exists_ambientIsotopy_annulus_rel_boundary_of_zero_twist h₀ hh₀_bd hh₀_zero
  let ι : CompactAnnulus → ℂ := fun p ↦ (stdA p : ℂ)
  have hι_open : IsOpen (ι '' annulusBoundaryᶜ) := by
    have hEq : ι '' annulusBoundaryᶜ = {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
      ext z; simp only [mem_image, mem_compl_iff, mem_annulusBoundary_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨θ, s⟩, hs, rfl⟩
        have hs0 : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (Ne.symm (not_or.mp hs).1)
        have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (not_or.mp hs).2
        have hn : ‖ι (θ, s)‖ = radMap r₁ r₀ r₂ s := by
          dsimp only [ι]; rw [stdComplexAnnulus_coe, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (lt_of_lt_of_le hr₁ (radMap_bounds h10 h02 s).1).le,
            Circle.norm_coe, mul_one]
        rw [hn]; dsimp only [radMap]; split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        have hzA : z ∈ closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁ :=
          ⟨mem_closedBall_zero_iff.mpr h2.le,
            fun hb ↦ not_lt_of_ge h1.le (mem_ball_zero_iff.mp hb)⟩
        refine ⟨stdA.symm ⟨z, hzA⟩, ?_,
          by change (stdA (stdA.symm ⟨z, hzA⟩) : ℂ) = z; simp⟩
        rintro (h0 | h1')
        · have hn := congrArg norm (show (stdA (stdA.symm ⟨z, hzA⟩) : ℂ) = z by simp)
          rw [stdComplexAnnulus_coe, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at hn
          have hr : radMap r₁ r₀ r₂ (stdA.symm ⟨z, hzA⟩).2 = r₁ := by
            dsimp only [radMap]; rw [h0]
            have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
            simp only [hle, ↓reduceIte]; ring
          rw [hr, Real.norm_of_nonneg hr₁.le] at hn; linarith
        · have hn := congrArg norm (show (stdA (stdA.symm ⟨z, hzA⟩) : ℂ) = z by simp)
          rw [stdComplexAnnulus_coe, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at hn
          have hr : radMap r₁ r₀ r₂ (stdA.symm ⟨z, hzA⟩).2 = r₂ := by
            dsimp only [radMap]; rw [h1']
            have hgt : ¬((1 : ℝ) ≤ 1 / 2) := by norm_num
            simp only [hgt, ↓reduceIte]; ring
          rw [hr, Real.norm_of_nonneg hr₂.le] at hn; linarith
    rw [hEq]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  obtain ⟨Φ, hΦ_in, hΦ_out⟩ := exists_extendAmbientIsotopy_of_open_interior ι
    (continuous_subtypeVal.comp stdA.continuous) (Subtype.val_injective.comp stdA.injective)
    hι_open ΦA₀ hΦA₀_bd
  refine ⟨Φ, fun t z hz ↦ ?_, ?_⟩
  · by_cases hr : z ∈ range ι
    · obtain ⟨p, rfl⟩ := hr
      have hp_bd : p ∈ annulusBoundary := by
        have hn : ‖ι p‖ = radMap r₁ r₀ r₂ p.2 := by
          dsimp only [ι]; rw [stdComplexAnnulus_coe, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (lt_of_lt_of_le hr₁ (radMap_bounds h10 h02 p.2).1).le,
            Circle.norm_coe, mul_one]
        rw [hn] at hz; rw [mem_annulusBoundary_iff]; dsimp only [radMap] at hz
        rcases hz with h1 | h2
        · left; split_ifs at h1 <;> nlinarith [p.2.property.1, p.2.property.2]
        · right; split_ifs at h2 <;> nlinarith [p.2.property.1, p.2.property.2]
      rw [hΦ_in t p, hΦA₀_bd t p hp_bd]
    · exact hΦ_out t hr
  · let s₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hsph_eq : sphere (0 : ℂ) r₀ = ι '' (univ ×ˢ {s₀}) := by
      ext z; simp only [mem_sphere_zero_iff_norm, mem_image, mem_prod, mem_univ, mem_singleton_iff,
        true_and]
      constructor
      · intro hn
        have hzA : z ∈ closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁ :=
          ⟨mem_closedBall_zero_iff.mpr (hn ▸ h02.le),
            fun hb ↦ by linarith [mem_ball_zero_iff.mp hb]⟩
        refine ⟨stdA.symm ⟨z, hzA⟩, ?_,
          by change (stdA (stdA.symm ⟨z, hzA⟩) : ℂ) = z; simp⟩
        apply Subtype.ext; change radInv r₁ r₀ r₂ ‖z‖ = 1 / 2
        rw [hn]; dsimp only [radInv]; simp only [le_refl, ↓reduceIte]
        field_simp [(sub_pos.mpr h10).ne']
      · rintro ⟨⟨θ, s⟩, rfl, rfl⟩
        dsimp only [ι]; rw [stdComplexAnnulus_coe, norm_mul, Complex.norm_real, Circle.norm_coe,
          mul_one]
        have hr : radMap r₁ r₀ r₂ s₀ = r₀ := by
          dsimp only [radMap, s₀]; simp only [le_refl, ↓reduceIte]; ring
        rw [hr, Real.norm_of_nonneg (hr₁.trans h10).le]
    rw [hsph_eq, image_image]
    ext z; simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨θ, s⟩, rfl, rfl⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, hΦ_in 1 (θ, s₀),
        ← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΦA₀_fin]
      change (stdA (h (annulusTwistHomeo (-k) (θ, s₀))) : ℂ) ∈ J
      rw [show h _ = stdA.symm (H' _) from rfl, stdA.apply_symm_apply, annulusTwistHomeo_apply]
      change H'fun (θ + (((-k : ℤ) : ℝ) * (s₀ : ℝ) : ℝ), s₀) ∈ J
      dsimp only [H'fun, glueHalfAnnulus, s₀]; simp only [le_refl, ↓reduceDIte]
      exact (he₁'_J_iff _).mpr (Subtype.ext (by norm_num))
    · intro hzJ
      have hz_mem :
          z ∈ filledHull J \ (filledHull (sphere (0 : ℂ) r₁) \ sphere (0 : ℂ) r₁) := by
        refine ⟨subset_filledHull hzJ, ?_⟩
        rw [hS1_eq]
        exact fun hb ↦ not_lt_of_ge (hJ_ann hzJ).1.le (mem_ball_zero_iff.mp hb)
      obtain ⟨⟨θ, s⟩, hEq⟩ := e₁'.surjective ⟨z, hz_mem⟩
      have hs1 : s = 1 := (he₁'_J_iff (θ, s)).mp (by rw [congrArg Subtype.val hEq]; exact hzJ)
      subst hs1
      refine ⟨(θ - (((-k : ℤ) : ℝ) * (1 / 2 : ℝ) : ℝ), s₀), rfl, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, hΦ_in 1,
        ← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΦA₀_fin]
      change (stdA (h (annulusTwistHomeo (-k)
        (θ - (((-k : ℤ) : ℝ) * (1 / 2 : ℝ) : ℝ), s₀))) : ℂ) = z
      rw [show h _ = stdA.symm (H' _) from rfl, stdA.apply_symm_apply, annulusTwistHomeo_apply]
      have hθ_simp : θ - (((-k : ℤ) : ℝ) * (1 / 2 : ℝ) : ℝ) +
          (((-k : ℤ) : ℝ) * (s₀ : ℝ) : ℝ) = θ := by dsimp only [s₀]; abel
      rw [hθ_simp]
      change H'fun (θ, s₀) = z; dsimp only [H'fun, glueHalfAnnulus, s₀]
      simp only [le_refl, ↓reduceDIte]
      have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : I) = 1 :=
        Subtype.ext (by norm_num)
      rw [h1]; exact congrArg Subtype.val hEq

/-- Standard radial homeomorphism `CompactAnnulus ≃ₜ ↥(closedBall 0 2 \ ball 0 1)`
sending `(θ, s)` to `(1 + s) * exp(2πi θ)`. -/
noncomputable def compactAnnulusToComplex :
    CompactAnnulus ≃ₜ ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) :=
  stdComplexAnnulus (r₁ := 1) (r₀ := 3 / 2) (r₂ := 2) zero_lt_one (by norm_num) (by norm_num)

/-- Explicit formula for `compactAnnulusToComplex`. -/
theorem compactAnnulusToComplex_apply (p : CompactAnnulus) :
    (compactAnnulusToComplex p : ℂ) =
      ((1 + (p.2 : ℝ) : ℝ) : ℂ) * (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ) := by
  change (stdComplexAnnulus zero_lt_one (by norm_num) (by norm_num) p : ℂ) = _
  rw [stdComplexAnnulus_coe]
  congr 1; congr 1; dsimp only [radMap]; split_ifs <;> ring

/-- **Annulus Core-Curve Isotopy Theorem (on `CompactAnnulus`)**: every curve
`J ⊆ annulusInterior` whose image under `compactAnnulusToComplex` is a planar Jordan curve
enclosing `0` is the image of `univ ×ˢ {1/2}` under a boundary-fixing
`AmbientIsotopy CompactAnnulus`. -/
theorem exists_ambientIsotopy_compactAnnulus_core {J : Set CompactAnnulus}
    (hJ_int : J ⊆ annulusInterior)
    (hJ_jc : IsJordanCurve ((fun p : CompactAnnulus ↦ (compactAnnulusToComplex p : ℂ)) '' J))
    (h0_in : (0 : ℂ) ∈
      filledHull ((fun p : CompactAnnulus ↦ (compactAnnulusToComplex p : ℂ)) '' J)) :
    ∃ Φ : AmbientIsotopy CompactAnnulus,
      (∀ t : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (t, p) = p) ∧
      Φ.finalHomeomorph '' (univ ×ˢ {(⟨1 / 2, by norm_num, by norm_num⟩ : I)}) = J := by
  let e := compactAnnulusToComplex
  let Jℂ : Set ℂ := (fun p : CompactAnnulus ↦ (e p : ℂ)) '' J
  have hJℂ_ann : Jℂ ⊆ {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_i := (mem_annulusInterior_iff p).mp (hJ_int hp)
    have hn : ‖(e p : ℂ)‖ = 1 + (p.2 : ℝ) := by
      rw [compactAnnulusToComplex_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [p.2.property.1]), Circle.norm_coe, mul_one]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Φℂ, hΦℂ_fix, hΦℂ_img⟩ := exists_ambientIsotopy_complex_annulus_core
    (r₁ := 1) (r₀ := 3 / 2) (r₂ := 2) zero_lt_one (by norm_num) (by norm_num)
    hJ_jc hJℂ_ann h0_in
  have hΦℂ_A (t : I) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) :
      Φℂ.toContinuousMap (t, z) ∈ closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1 := by
    by_contra hnot
    have hnorm :
        ‖Φℂ.toContinuousMap (t, z)‖ < 1 ∨ 2 < ‖Φℂ.toContinuousMap (t, z)‖ := by
      simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and, not_not] at hnot
      by_cases h2 : ‖Φℂ.toContinuousMap (t, z)‖ ≤ 2
      · exact Or.inl (hnot h2)
      · exact Or.inr (lt_of_not_ge h2)
    have hfix_w :
        Φℂ.toContinuousMap (t, Φℂ.toContinuousMap (t, z)) = Φℂ.toContinuousMap (t, z) :=
      hΦℂ_fix t _ (hnorm.elim (Or.inl ∘ le_of_lt) (Or.inr ∘ le_of_lt))
    have hEq := (Φℂ.isHomeomorph_apply t).injective hfix_w
    rcases hnorm with h1 | h2
    · exact hz.2 (mem_ball_zero_iff.mpr (hEq ▸ h1))
    · exact not_lt_of_ge (mem_closedBall_zero_iff.mp hz.1) (hEq ▸ h2)
  let ΦA : AmbientIsotopy ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) :=
    { toContinuousMap :=
        ⟨fun q ↦ ⟨Φℂ.toContinuousMap (q.1, q.2.val), hΦℂ_A q.1 q.2.val q.2.property⟩,
         Continuous.subtype_mk (Φℂ.continuous.comp
           (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))) _⟩
      isHomeomorph_total' := by
        have hinv_mem (q : I × ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1)) :
            (Φℂ.totalHomeomorph.symm (q.1, q.2.val)).2 ∈
              closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1 := by
          have ht_eq := Φℂ.totalHomeomorph_symm_fst (q.1, q.2.val)
          have hval := congrArg Prod.snd (Φℂ.totalHomeomorph.apply_symm_apply (q.1, q.2.val))
          rw [AmbientIsotopy.totalHomeomorph_apply] at hval; dsimp only at hval
          rw [← Prod.mk.eta (p := Φℂ.totalHomeomorph.symm (q.1, q.2.val)), ht_eq] at hval
          by_contra hnot
          have hnorm : ‖(Φℂ.totalHomeomorph.symm (q.1, q.2.val)).2‖ < 1 ∨
              2 < ‖(Φℂ.totalHomeomorph.symm (q.1, q.2.val)).2‖ := by
            simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and,
              not_not] at hnot
            by_cases h2 : ‖(Φℂ.totalHomeomorph.symm (q.1, q.2.val)).2‖ ≤ 2
            · exact Or.inl (hnot h2)
            · exact Or.inr (lt_of_not_ge h2)
          have hfix := hΦℂ_fix q.1 _ (hnorm.elim (Or.inl ∘ le_of_lt) (Or.inr ∘ le_of_lt))
          rw [hval] at hfix
          rcases hnorm with h1 | h2
          · exact q.2.property.2 (mem_ball_zero_iff.mpr (hfix ▸ h1))
          · exact not_lt_of_ge (mem_closedBall_zero_iff.mp q.2.property.1) (hfix ▸ h2)
        let H : (I × ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1)) ≃ₜ
            (I × ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1)) :=
          { toFun := fun q ↦
              (q.1, ⟨Φℂ.toContinuousMap (q.1, q.2.val), hΦℂ_A q.1 q.2.val q.2.property⟩)
            invFun := fun q ↦ (q.1, ⟨(Φℂ.totalHomeomorph.symm (q.1, q.2.val)).2, hinv_mem q⟩)
            left_inv := fun q ↦ Prod.ext rfl (Subtype.ext <| by
              have := congrArg Prod.snd (Φℂ.totalHomeomorph.symm_apply_apply (q.1, q.2.val))
              simpa [AmbientIsotopy.totalHomeomorph_apply] using this)
            right_inv := fun q ↦ Prod.ext rfl (Subtype.ext <| by
              have ht_eq := Φℂ.totalHomeomorph_symm_fst (q.1, q.2.val)
              have hval := congrArg Prod.snd (Φℂ.totalHomeomorph.apply_symm_apply (q.1, q.2.val))
              rw [AmbientIsotopy.totalHomeomorph_apply] at hval; dsimp only at hval
              rw [← Prod.mk.eta (p := Φℂ.totalHomeomorph.symm (q.1, q.2.val)), ht_eq] at hval
              exact hval)
            continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk
              (Φℂ.continuous.comp (continuous_fst.prodMk
                (continuous_subtypeVal.comp continuous_snd))) _)
            continuous_invFun := continuous_fst.prodMk (Continuous.subtype_mk
              (continuous_snd.comp (Φℂ.totalHomeomorph.symm.continuous.comp
                (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))) _) }
        exact H.isHomeomorph
      map_zero_left' := fun z ↦ Subtype.ext (Φℂ.map_zero_left z.val) }
  let Φ : AmbientIsotopy CompactAnnulus := ΦA.transport e.symm
  refine ⟨Φ, fun t p hp ↦ ?_, ?_⟩
  · rw [show Φ.toContinuousMap (t, p) = e.symm (ΦA.toContinuousMap (t, e p)) from
      ΦA.transport_apply e.symm (t, p)]
    have hfix : ΦA.toContinuousMap (t, e p) = e p := Subtype.ext <| by
      refine hΦℂ_fix t (e p : ℂ) ?_
      have hn : ‖(e p : ℂ)‖ = 1 + (p.2 : ℝ) := by
        rw [compactAnnulusToComplex_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [p.2.property.1]), Circle.norm_coe, mul_one]
      rcases (mem_annulusBoundary_iff p).mp hp with h0 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [hfix, e.symm_apply_apply]
  · let s₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hcore :
        (fun p : CompactAnnulus ↦ (e p : ℂ)) '' (univ ×ˢ {s₀}) = sphere (0 : ℂ) (3 / 2) := by
      ext z; simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and,
        mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨⟨θ, s⟩, rfl, rfl⟩
        rw [compactAnnulusToComplex_apply, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
        norm_num [s₀]
      · intro hn
        have hzA : z ∈ closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1 :=
          ⟨mem_closedBall_zero_iff.mpr (by linarith),
            fun hb ↦ by linarith [mem_ball_zero_iff.mp hb]⟩
        refine ⟨e.symm ⟨z, hzA⟩, ?_, by simp⟩
        have hnorm := congrArg norm (show (e (e.symm ⟨z, hzA⟩) : ℂ) = z by simp)
        rw [compactAnnulusToComplex_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [(e.symm ⟨z, hzA⟩).2.property.1]), Circle.norm_coe,
          mul_one] at hnorm
        exact Subtype.ext (by dsimp only [s₀]; linarith)
    apply Set.image_injective.mpr (Subtype.val_injective.comp e.injective)
    have hEq_lhs : (Subtype.val ∘ e) '' (Φ.finalHomeomorph '' (univ ×ˢ {s₀})) =
        Φℂ.finalHomeomorph ''
          ((fun p : CompactAnnulus ↦ (e p : ℂ)) '' (univ ×ˢ {s₀})) := by
      rw [image_image, image_image]
      refine image_congr fun p _ ↦ ?_
      change (e (Φ.finalHomeomorph p) : ℂ) = Φℂ.finalHomeomorph (e p : ℂ)
      rw [show Φ.finalHomeomorph p = e.symm (ΦA.finalHomeomorph (e p)) by
        simp [Φ, AmbientIsotopy.finalHomeomorph_transport], e.apply_symm_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      rfl
    change (Subtype.val ∘ e) '' (Φ.finalHomeomorph '' (univ ×ˢ {s₀})) =
      (Subtype.val ∘ e) '' J
    rw [hEq_lhs, hcore, hΦℂ_img]; rfl

end CoreCurveIsotopy

end TauCeti
