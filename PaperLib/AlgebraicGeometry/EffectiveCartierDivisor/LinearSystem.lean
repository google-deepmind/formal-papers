module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineLine
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

/-!
# Linear Systems of Regular Global Sections Modulo Global Units

For an invertible sheaf `L : InvertibleSheaf X` on an arbitrary scheme `X`, every regular global
section `s ∈ Γ(L.obj, ⊤)` (`L.IsRegularSection s`) cuts out an effective Cartier divisor
`L.zeroLocusIdealSheaf s` whose invertible ideal sheaf has Picard class `[L]⁻¹` and whose divisor
line bundle `𝒪_X(D)` lies in the Picard class `[L]`.

Two regular global sections cut out the same effective Cartier divisor if and only if they differ
by a unique global unit `u ∈ Γ(X, ⊤)ˣ`. Passing to `Γ(X, ⊤)ˣ`-orbits yields the complete linear
system bijection `InvertibleSheaf.regularSectionOrbitEquivDivisor` on arbitrary schemes (Stacks
Tag 01X0), compatibly with tensor products of global sections (`zeroLocusIdealSheaf_tmulSection`,
`isRegularSection_tmulSection_iff`). Finally, `InvertibleSheaf.trivialSpecSection` provides
explicit `[Nontrivial]` witnesses on `Spec (.of (Polynomial ℚ))` distinguishing global sections,
their `Γ(X, ⊤)ˣ`-orbits, and non-regular sections.

## Main declarations

* `IsRegularSection.isEffectiveCartier_zeroLocusIdealSheaf`,
  `IsRegularSection.mk_toInvertibleSheaf_zeroLocusIdealSheaf`,
  `IsRegularSection.mk_divisorLineBundle_zeroLocusIdealSheaf`: effective Cartier property and
  Picard class formulas for zero-locus ideal sheaves of regular global sections.
* `existsUnique_units_smul_eq_of_zeroLocusIdealSheaf_eq`, `zeroLocusIdealSheaf_eq_iff`,
  `exists_isRegularSection_zeroLocusIdealSheaf_eq_iff`, and `regularSectionOrbitEquivDivisor`:
  Stacks Tag 01X0 complete linear system bijection on arbitrary schemes.
* `zeroLocusIdealSheaf_tmulSection`, `isRegularSection_tmulSection_iff`, and
  `IsRegularSection.tmulSection`: tensor multiplicativity of zero-locus ideal sheaves and
  regularity of tensor-product sections.
* `InvertibleSheaf.trivialSpecSection`: `[Nontrivial]` witnesses on `Spec (.of (Polynomial ℚ))`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace MonoidalCategory MonoidalClosed

universe u

/-! ### 1. Complete linear system bijection on arbitrary schemes (Stacks Tag 01X0) -/

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

section LinearSystemBijection

variable {X : Scheme.{u}}

/-- The zero-locus ideal sheaf of any regular global section `s ∈ Γ(L.obj, ⊤)` on an arbitrary
scheme `X` cuts out an effective Cartier divisor. -/
theorem IsRegularSection.isEffectiveCartier_zeroLocusIdealSheaf {L : InvertibleSheaf X}
    {s : Γ(L.obj, ⊤)} (hs : L.IsRegularSection s) :
    (L.zeroLocusIdealSheaf s).IsEffectiveCartier := by
  let _ : Mono (L.dualEvaluationHom s) := L.isRegularSection_iff.mp hs
  rw [L.zeroLocusIdealSheaf_def]
  exact (InvertibleSheaf.dual L).isEffectiveCartier_imageIdealSheaf (L.dualEvaluationHom s)

/-- The invertible ideal sheaf `𝒪_X(-D)` cut out by a regular global section `s` of `L` has Picard
class `[L]⁻¹`. -/
@[simp, grind =]
theorem IsRegularSection.mk_toInvertibleSheaf_zeroLocusIdealSheaf {L : InvertibleSheaf X}
    {s : Γ(L.obj, ⊤)} (hs : L.IsRegularSection s) :
    LineBundleClass.mk hs.isEffectiveCartier_zeroLocusIdealSheaf.toInvertibleSheaf =
      (LineBundleClass.mk L)⁻¹ := by
  let _ : Mono (L.dualEvaluationHom s) := L.isRegularSection_iff.mp hs
  exact (LineBundleClass.mk_toInvertibleSheaf_congr hs.isEffectiveCartier_zeroLocusIdealSheaf
    ((InvertibleSheaf.dual L).isEffectiveCartier_imageIdealSheaf (L.dualEvaluationHom s))
    (L.zeroLocusIdealSheaf_def s)).trans
    (((InvertibleSheaf.dual L).mk_toInvertibleSheaf_imageIdealSheaf
      (L.dualEvaluationHom s)).trans (LineBundleClass.inv_mk L).symm)

/-- The divisor line bundle `𝒪_X(D)` of the effective Cartier divisor cut out by a regular global
section `s` of `L` lies in the Picard class `[L]`. -/
@[grind =]
theorem IsRegularSection.mk_divisorLineBundle_zeroLocusIdealSheaf {L : InvertibleSheaf X}
    {s : Γ(L.obj, ⊤)} (hs : L.IsRegularSection s) :
    LineBundleClass.mk hs.isEffectiveCartier_zeroLocusIdealSheaf.divisorLineBundle =
      LineBundleClass.mk L := by
  rw [Scheme.IdealSheafData.IsEffectiveCartier.mk_divisorLineBundle,
    hs.mk_toInvertibleSheaf_zeroLocusIdealSheaf, inv_inv]

/-- Scaling any global section `s` by a global unit `u ∈ Γ(X, ⊤)ˣ` leaves `L.zeroLocusIdealSheaf s`
unchanged. -/
@[simp, grind =]
theorem zeroLocusIdealSheaf_units_smul (L : InvertibleSheaf X) (u : Γ(X, ⊤)ˣ)
    (s : Γ(L.obj, ⊤)) :
    L.zeroLocusIdealSheaf ((u : Γ(X, ⊤)) • s) = L.zeroLocusIdealSheaf s := by
  rw [zeroLocusIdealSheaf_def, zeroLocusIdealSheaf_def, L.dualEvaluationHom_smul]
  have := Scheme.Modules.isIso_globalSectionsSmul_units (InvertibleSheaf.dual L).obj u
  exact Scheme.Modules.Hom.imageIdealSheaf_comp_iso (L.dualEvaluationHom s)
    (asIso ((InvertibleSheaf.dual L).obj.globalSectionsSmul (u : Γ(X, ⊤))))

/-- Scaling a global section `s` by a global unit `u ∈ Γ(X, ⊤)ˣ` preserves and reflects regularity.
-/
@[simp, grind =]
theorem isRegularSection_units_smul_iff (L : InvertibleSheaf X) (u : Γ(X, ⊤)ˣ)
    (s : Γ(L.obj, ⊤)) :
    L.IsRegularSection ((u : Γ(X, ⊤)) • s) ↔ L.IsRegularSection s := by
  rw [isRegularSection_iff, isRegularSection_iff, L.dualEvaluationHom_smul]
  let α := (InvertibleSheaf.dual L).obj.globalSectionsSmul (u : Γ(X, ⊤))
  exact ⟨fun h ↦ by
      have h' : Mono (inv α ≫ α ≫ L.dualEvaluationHom s) := mono_comp _ _
      rwa [IsIso.inv_hom_id_assoc] at h',
    fun h ↦ mono_comp _ _⟩

private lemma eqToHom_sheaf_comp_sheafι {I J : X.IdealSheafData} (h : I = J) :
    (eqToHom (congrArg Scheme.IdealSheafData.sheaf h) : I.sheaf ⟶ J.sheaf) ≫
      (J.sheafι : J.sheaf ⟶ 𝟙_ X.Modules) = (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules) := by
  subst h; exact Category.id_comp _

/-- **Global unit uniqueness.** If two regular global sections `s₁, s₂ ∈ Γ(L.obj, ⊤)` cut out the
same effective Cartier divisor, then there exists a **unique** global unit `u ∈ Γ(X, ⊤)ˣ` with
`u • s₁ = s₂`. -/
theorem existsUnique_units_smul_eq_of_zeroLocusIdealSheaf_eq {L : InvertibleSheaf X}
    {s₁ s₂ : Γ(L.obj, ⊤)} (hs₁ : L.IsRegularSection s₁) (hs₂ : L.IsRegularSection s₂)
    (h : L.zeroLocusIdealSheaf s₁ = L.zeroLocusIdealSheaf s₂) :
    ∃! u : Γ(X, ⊤)ˣ, (u : Γ(X, ⊤)) • s₁ = s₂ := by
  let φ₁ := L.dualEvaluationHom s₁
  let φ₂ := L.dualEvaluationHom s₂
  let _ : Mono φ₁ := L.isRegularSection_iff.mp hs₁
  let _ : Mono φ₂ := L.isRegularSection_iff.mp hs₂
  have hI : φ₁.imageIdealSheaf = φ₂.imageIdealSheaf :=
    (L.zeroLocusIdealSheaf_def s₁).symm.trans (h.trans (L.zeroLocusIdealSheaf_def s₂))
  let eqSheaf : φ₂.imageIdealSheaf.sheaf ≅ φ₁.imageIdealSheaf.sheaf :=
    eqToIso (congrArg Scheme.IdealSheafData.sheaf hI.symm)
  let αIso : (InvertibleSheaf.dual L).obj ≅ (InvertibleSheaf.dual L).obj :=
    φ₂.imageIdealSheafIso ≪≫ eqSheaf ≪≫ φ₁.imageIdealSheafIso.symm
  have hinv₁ : φ₁.imageIdealSheafIso.inv ≫ φ₁ = φ₁.imageIdealSheaf.sheafι :=
    (Iso.inv_comp_eq φ₁.imageIdealSheafIso).mpr φ₁.imageIdealSheafIso_hom_ι.symm
  have hαφ : αIso.hom ≫ φ₁ = φ₂ := by
    dsimp only [αIso, eqSheaf, eqToIso.hom, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, hinv₁, eqToHom_sheaf_comp_sheafι hI.symm,
      φ₂.imageIdealSheafIso_hom_ι]
  let u : Γ(X, ⊤)ˣ :=
    (Scheme.Modules.unitsGlobalSectionsMulEquivAut (InvertibleSheaf.dual L).obj).symm
      (Aut.of αIso)
  have hu_smul : (InvertibleSheaf.dual L).obj.globalSectionsSmul (u : Γ(X, ⊤)) = αIso.hom :=
    Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm _ (Aut.of αIso)
  have hu : (u : Γ(X, ⊤)) • s₁ = s₂ := by
    apply L.dualEvaluationHom_injective
    rw [L.dualEvaluationHom_smul, hu_smul]
    exact hαφ
  refine ⟨u, hu, fun v hv ↦ Units.ext ?_⟩
  apply Scheme.Modules.globalSectionsAction_injective (InvertibleSheaf.dual L).obj
  rw [Scheme.Modules.globalSectionsAction_apply, Scheme.Modules.globalSectionsAction_apply]
  congr 1
  apply (cancel_mono φ₁).mp
  rw [← L.dualEvaluationHom_smul, ← L.dualEvaluationHom_smul, hv, hu]

/-- Two regular global sections `s₁, s₂ ∈ Γ(L.obj, ⊤)` cut out the same effective Cartier divisor if
and only if they lie in the same `Γ(X, ⊤)ˣ`-orbit. -/
theorem zeroLocusIdealSheaf_eq_iff {L : InvertibleSheaf X} {s₁ s₂ : Γ(L.obj, ⊤)}
    (hs₁ : L.IsRegularSection s₁) (hs₂ : L.IsRegularSection s₂) :
    L.zeroLocusIdealSheaf s₁ = L.zeroLocusIdealSheaf s₂ ↔
      ∃ u : Γ(X, ⊤)ˣ, (u : Γ(X, ⊤)) • s₁ = s₂ :=
  ⟨fun h ↦ let ⟨u, hu, _⟩ := existsUnique_units_smul_eq_of_zeroLocusIdealSheaf_eq hs₁ hs₂ h
    ⟨u, hu⟩,
    fun ⟨u, hu⟩ ↦ by rw [← hu, L.zeroLocusIdealSheaf_units_smul]⟩

/-- **Essential image of `zeroLocusIdealSheaf` on regular sections.** An effective Cartier divisor
`I` is cut out by a regular global section of `L` if and only if `[𝒪_X(D)] = [L]` in `Pic(X)`. -/
theorem exists_isRegularSection_zeroLocusIdealSheaf_eq_iff (L : InvertibleSheaf X)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    (∃ s : Γ(L.obj, ⊤), L.IsRegularSection s ∧ L.zeroLocusIdealSheaf s = I) ↔
      LineBundleClass.mk hI.divisorLineBundle = LineBundleClass.mk L := by
  constructor
  · rintro ⟨s, hs, hIs⟩
    rw [Scheme.IdealSheafData.IsEffectiveCartier.mk_divisorLineBundle,
      ← LineBundleClass.mk_toInvertibleSheaf_congr hs.isEffectiveCartier_zeroLocusIdealSheaf hI hIs,
      hs.mk_toInvertibleSheaf_zeroLocusIdealSheaf, inv_inv]
  · intro hmk
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    exact ⟨e.hom.app ⊤ hI.canonicalSection,
      (isRegularSection_iso_app_iff e hI.canonicalSection).mpr hI.isRegularSection_canonicalSection,
      (zeroLocusIdealSheaf_iso_app e hI.canonicalSection).trans
        hI.zeroLocusIdealSheaf_canonicalSection⟩

/-- Scalar action of global units `Γ(X, ⊤)ˣ` on `{s : Γ(L.obj, ⊤) // L.IsRegularSection s}`. -/
noncomputable instance instSMulUnitsRegularSection (L : InvertibleSheaf X) :
    SMul Γ(X, ⊤)ˣ {s : Γ(L.obj, ⊤) // L.IsRegularSection s} where
  smul u s := ⟨(u : Γ(X, ⊤)) • s.val, (L.isRegularSection_units_smul_iff u s.val).mpr s.property⟩

/-- Coercing `u • s` on regular global sections to `Γ(L.obj, ⊤)` gives `(u : Γ(X, ⊤)) • s.1`. -/
@[simp, grind =]
theorem coe_units_smul_regularSection (L : InvertibleSheaf X) (u : Γ(X, ⊤)ˣ)
    (s : {s : Γ(L.obj, ⊤) // L.IsRegularSection s}) :
    ((u • s : {s : Γ(L.obj, ⊤) // L.IsRegularSection s}) : Γ(L.obj, ⊤)) =
      (u : Γ(X, ⊤)) • (s : Γ(L.obj, ⊤)) := by
  rfl

/-- Multiplicative action of the global unit group `Γ(X, ⊤)ˣ` on the subtype of regular global
sections `{s : Γ(L.obj, ⊤) // L.IsRegularSection s}`. -/
noncomputable instance instMulActionUnitsRegularSection (L : InvertibleSheaf X) :
    MulAction Γ(X, ⊤)ˣ {s : Γ(L.obj, ⊤) // L.IsRegularSection s} where
  one_smul s := Subtype.ext (by rw [coe_units_smul_regularSection, Units.val_one, one_smul])
  mul_smul u v s := Subtype.ext
    (by rw [coe_units_smul_regularSection, coe_units_smul_regularSection,
      coe_units_smul_regularSection, Units.val_mul, mul_smul])

/-- **Stacks Tag 01X0 complete linear system bijection on arbitrary schemes.** For any invertible
sheaf `L` on an arbitrary scheme `X`, sending a regular global section `s ∈ Γ(L.obj, ⊤)` to
`L.zeroLocusIdealSheaf s` descends to a canonical bijection between `Γ(X, ⊤)ˣ`-orbits of regular
global sections of `L` and effective Cartier divisors on `X` whose divisor line bundle has Picard
class `LineBundleClass.mk L`. -/
noncomputable def regularSectionOrbitEquivDivisor (L : InvertibleSheaf X) :
    Quotient (MulAction.orbitRel Γ(X, ⊤)ˣ {s : Γ(L.obj, ⊤) // L.IsRegularSection s}) ≃
      {I : X.IdealSheafData //
        ∃ hI : I.IsEffectiveCartier,
          LineBundleClass.mk hI.divisorLineBundle = LineBundleClass.mk L} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun s : {s : Γ(L.obj, ⊤) // L.IsRegularSection s} ↦
        ⟨L.zeroLocusIdealSheaf s.val, s.property.isEffectiveCartier_zeroLocusIdealSheaf,
          s.property.mk_divisorLineBundle_zeroLocusIdealSheaf⟩)
      (fun s₁ s₂ hrel ↦ by
        obtain ⟨u, hu⟩ := hrel
        apply Subtype.ext
        dsimp only
        have hu' : (u : Γ(X, ⊤)) • s₂.val = s₁.val := congrArg Subtype.val hu
        rw [← hu', L.zeroLocusIdealSheaf_units_smul]))
    ⟨fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn with | _ s₁ =>
        induction q₂ using Quotient.inductionOn with | _ s₂ =>
        have hI : L.zeroLocusIdealSheaf s₁.val = L.zeroLocusIdealSheaf s₂.val :=
          congrArg Subtype.val h
        obtain ⟨u, hu⟩ := (zeroLocusIdealSheaf_eq_iff s₂.property s₁.property).mp hI.symm
        exact Quotient.sound ⟨u, Subtype.ext hu⟩,
      fun ⟨I, hI, hmk⟩ ↦ by
        obtain ⟨s, hs, hIs⟩ := (L.exists_isRegularSection_zeroLocusIdealSheaf_eq_iff hI).mpr hmk
        exact ⟨Quotient.mk _ ⟨s, hs⟩, Subtype.ext hIs⟩⟩

/-- Formula for `L.regularSectionOrbitEquivDivisor` on the `Γ(X, ⊤)ˣ`-orbit `Quotient.mk _ s` of a
regular global section `s` of `L` on a scheme `X`. -/
theorem regularSectionOrbitEquivDivisor_mk (L : InvertibleSheaf X)
    (s : {s : Γ(L.obj, ⊤) // L.IsRegularSection s}) :
    L.regularSectionOrbitEquivDivisor (Quotient.mk _ s) =
      ⟨L.zeroLocusIdealSheaf s.val, s.property.isEffectiveCartier_zeroLocusIdealSheaf,
        s.property.mk_divisorLineBundle_zeroLocusIdealSheaf⟩ := by
  rfl

/-- Applying `regularSectionOrbitEquivDivisor` to the `Γ(X, ⊤)ˣ`-orbit of a regular section `s`
returns `L.zeroLocusIdealSheaf s`. -/
@[simp, grind =]
theorem regularSectionOrbitEquivDivisor_apply_mk (L : InvertibleSheaf X)
    (s : {s : Γ(L.obj, ⊤) // L.IsRegularSection s}) :
    (L.regularSectionOrbitEquivDivisor (Quotient.mk _ s)).val = L.zeroLocusIdealSheaf s.val := by
  rfl

/-- Characterization of the inverse linear-system bijection on effective Cartier divisors in class
`[L]`. -/
theorem regularSectionOrbitEquivDivisor_symm_eq_mk_iff (L : InvertibleSheaf X)
    (D : {I : X.IdealSheafData //
      ∃ hI : I.IsEffectiveCartier, LineBundleClass.mk hI.divisorLineBundle = LineBundleClass.mk L})
    (s : {s : Γ(L.obj, ⊤) // L.IsRegularSection s}) :
    L.regularSectionOrbitEquivDivisor.symm D = Quotient.mk _ s ↔
      L.zeroLocusIdealSheaf s.val = D.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, regularSectionOrbitEquivDivisor_apply_mk]
  exact eq_comm

/-! ### Tensor multiplicativity of `zeroLocusIdealSheaf` and `IsRegularSection` -/

private lemma exists_affineOpen_tmulSection_coord (L₁ L₂ : InvertibleSheaf X) (x : X) :
    ∃ (V₁ V₂ V₁₂ : X.Opens)
      (t₁ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V₁) PUnit ≅ L₁.obj.over V₁)
      (t₂ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V₂) PUnit ≅ L₂.obj.over V₂)
      (t₁₂ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V₁₂) PUnit ≅
        (L₁.tensorProduct L₂).obj.over V₁₂)
      (U : X.affineOpens) (hUV₁ : U.val ≤ V₁) (hUV₂ : U.val ≤ V₂) (hUV₁₂ : U.val ≤ V₁₂)
      (c : Γ(X, U)),
      x ∈ U.val ∧ IsUnit c ∧
      ∀ (s₁ : Γ(L₁.obj, ⊤)) (s₂ : Γ(L₂.obj, ⊤)),
        Scheme.Modules.trivializationCoordinate (L₁.tensorProduct L₂).obj t₁₂ (homOfLE hUV₁₂)
          ((L₁.tensorProduct L₂).obj.presheaf.map U.val.leTop.op (tmulSection L₁ L₂ ⊤ s₁ s₂)) =
          Scheme.Modules.trivializationCoordinate L₁.obj t₁ (homOfLE hUV₁)
            (L₁.obj.presheaf.map U.val.leTop.op s₁) *
          Scheme.Modules.trivializationCoordinate L₂.obj t₂ (homOfLE hUV₂)
            (L₂.obj.presheaf.map U.val.leTop.op s₂) * c := by
  obtain ⟨V₁, t₁, hx₁⟩ := Scheme.Modules.exists_mem_trivialization L₁.obj x
  obtain ⟨V₂, t₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization L₂.obj x
  obtain ⟨V₁₂, t₁₂, hx₁₂⟩ :=
    Scheme.Modules.exists_mem_trivialization (L₁.tensorProduct L₂).obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (⟨⟨hx₁, hx₂⟩, hx₁₂⟩ : x ∈ (V₁ ⊓ V₂) ⊓ V₁₂) ((V₁ ⊓ V₂) ⊓ V₁₂).isOpen
  have hUV₁ : U ≤ V₁ := hUV.trans (inf_le_left.trans inf_le_left)
  have hUV₂ : U ≤ V₂ := hUV.trans (inf_le_left.trans inf_le_right)
  have hUV₁₂ : U ≤ V₁₂ := hUV.trans inf_le_right
  let e₁ := L₁.obj.presheaf.map (homOfLE hUV₁).op
    (Scheme.Modules.trivializationGenerator L₁.obj t₁)
  let e₂ := L₂.obj.presheaf.map (homOfLE hUV₂).op
    (Scheme.Modules.trivializationGenerator L₂.obj t₂)
  let e₁₂ := (L₁.tensorProduct L₂).obj.presheaf.map (homOfLE hUV₁₂).op
    (Scheme.Modules.trivializationGenerator (L₁.tensorProduct L₂).obj t₁₂)
  let c : Γ(X, U) := Scheme.Modules.trivializationCoordinate (L₁.tensorProduct L₂).obj t₁₂
    (homOfLE hUV₁₂) (tmulSection L₁ L₂ U e₁ e₂)
  have hnonvan : (L₁.tensorProduct L₂).obj.nonvanishingLocus (tmulSection L₁ L₂ U e₁ e₂) = U := by
    rw [nonvanishingLocus_tmulSection, Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr hUV₁,
      Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr hUV₂, inf_idem]
  have hbij := (Scheme.Modules.le_nonvanishingLocus_iff (M := (L₁.tensorProduct L₂).obj)
    (tmulSection L₁ L₂ U e₁ e₂) (𝟙 U)).mp hnonvan.symm.le U (𝟙 U)
  obtain ⟨r, hr⟩ := hbij.2 e₁₂
  beta_reduce at hr
  rw [Category.comp_id, op_id, (L₁.tensorProduct L₂).obj.presheaf.map_id,
    ConcreteCategory.id_apply] at hr
  have hrc : r * c = 1 := by
    have h1 := congrArg (Scheme.Modules.trivializationCoordinate (L₁.tensorProduct L₂).obj t₁₂
      (homOfLE hUV₁₂)) hr
    dsimp only [e₁₂] at h1
    rw [LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul] at h1
    exact h1
  refine ⟨V₁, V₂, V₁₂, t₁, t₂, t₁₂, ⟨U, hU⟩, hUV₁, hUV₂, hUV₁₂, c, hxU,
    (Units.mkOfMulEqOne c r ((mul_comm c r).trans hrc)).isUnit, fun s₁ s₂ ↦ ?_⟩
  let a₁ : Γ(X, U) := Scheme.Modules.trivializationCoordinate L₁.obj t₁ (homOfLE hUV₁)
    (L₁.obj.presheaf.map U.leTop.op s₁)
  let a₂ : Γ(X, U) := Scheme.Modules.trivializationCoordinate L₂.obj t₂ (homOfLE hUV₂)
    (L₂.obj.presheaf.map U.leTop.op s₂)
  have hs₁ : L₁.obj.presheaf.map U.leTop.op s₁ = a₁ • e₁ :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L₁.obj t₁
      (homOfLE hUV₁) _
  have hs₂ : L₂.obj.presheaf.map U.leTop.op s₂ = a₂ • e₂ :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L₂.obj t₂
      (homOfLE hUV₂) _
  change Scheme.Modules.trivializationCoordinate (L₁.tensorProduct L₂).obj t₁₂ (homOfLE hUV₁₂)
      ((L₁.tensorProduct L₂).obj.presheaf.map U.leTop.op (tmulSection L₁ L₂ ⊤ s₁ s₂)) =
    a₁ * a₂ * c
  rw [map_tmulSection, hs₁, hs₂, tmulSection_smul_left, tmulSection_smul_right,
    LinearEquiv.map_smul, LinearEquiv.map_smul, smul_eq_mul, smul_eq_mul]
  exact (mul_assoc a₁ a₂ c).symm

/-- **Tensor multiplicativity of zero-locus ideal sheaves.** For arbitrary global sections
`s₁ ∈ Γ(L₁.obj, ⊤)` and `s₂ ∈ Γ(L₂.obj, ⊤)` on an arbitrary scheme `X`, the zero-locus ideal sheaf
of `tmulSection L₁ L₂ ⊤ s₁ s₂` equals `L₁.zeroLocusIdealSheaf s₁ * L₂.zeroLocusIdealSheaf s₂`. -/
@[simp, grind =]
theorem zeroLocusIdealSheaf_tmulSection (L₁ L₂ : InvertibleSheaf X) (s₁ : Γ(L₁.obj, ⊤))
    (s₂ : Γ(L₂.obj, ⊤)) :
    (L₁.tensorProduct L₂).zeroLocusIdealSheaf (tmulSection L₁ L₂ ⊤ s₁ s₂) =
      L₁.zeroLocusIdealSheaf s₁ * L₂.zeroLocusIdealSheaf s₂ := by
  have hchart (x : X) : ∃ U : X.affineOpens, x ∈ U.val ∧
      ((L₁.tensorProduct L₂).zeroLocusIdealSheaf (tmulSection L₁ L₂ ⊤ s₁ s₂)).ideal U =
        (L₁.zeroLocusIdealSheaf s₁ * L₂.zeroLocusIdealSheaf s₂).ideal U := by
    obtain ⟨V₁, V₂, V₁₂, t₁, t₂, t₁₂, U, hUV₁, hUV₂, hUV₁₂, c, hxU, hc, hcoord⟩ :=
      exists_affineOpen_tmulSection_coord L₁ L₂ x
    refine ⟨U, hxU, ?_⟩
    rw [(L₁.tensorProduct L₂).zeroLocusIdealSheaf_ideal_eq_span t₁₂ U hUV₁₂,
      Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      L₁.zeroLocusIdealSheaf_ideal_eq_span t₁ U hUV₁,
      L₂.zeroLocusIdealSheaf_ideal_eq_span t₂ U hUV₂,
      hcoord s₁ s₂, Ideal.span_singleton_mul_right_unit hc,
      Ideal.span_singleton_mul_span_singleton]
  choose U hxU hUeq using hchart
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) hUeq

private lemma isSMulRegular_of_mul_isUnit {R : Type*} [CommRing R] {a b c : R}
    (hc : IsUnit c) (h : IsSMulRegular R (a * b * c)) :
    IsSMulRegular R a ∧ IsSMulRegular R b := by
  obtain ⟨u, rfl⟩ := hc
  have hab : IsSMulRegular R (a * b) := by
    simpa only [mul_assoc, Units.mul_inv, mul_one] using h.mul (u⁻¹.isUnit.isSMulRegular R)
  refine ⟨fun r₁ r₂ hr ↦ hab ?_, fun r₁ r₂ hr ↦ hab ?_⟩
  · dsimp only [smul_eq_mul] at hr ⊢
    calc a * b * r₁ = b * (a * r₁) := by ring
      _ = b * (a * r₂) := by rw [hr]
      _ = a * b * r₂ := by ring
  · dsimp only [smul_eq_mul] at hr ⊢
    calc a * b * r₁ = a * (b * r₁) := by ring
      _ = a * (b * r₂) := by rw [hr]
      _ = a * b * r₂ := by ring

/-- Tensoring two global sections `s₁` and `s₂` yields a regular global section if and only if both
`s₁` and `s₂` are regular global sections. -/
@[simp, grind =]
theorem isRegularSection_tmulSection_iff (L₁ L₂ : InvertibleSheaf X) (s₁ : Γ(L₁.obj, ⊤))
    (s₂ : Γ(L₂.obj, ⊤)) :
    (L₁.tensorProduct L₂).IsRegularSection (tmulSection L₁ L₂ ⊤ s₁ s₂) ↔
      L₁.IsRegularSection s₁ ∧ L₂.IsRegularSection s₂ := by
  constructor
  · intro htmul
    refine ⟨(isRegularSection_iff_affineOpens_isSMulRegular _ _).mpr fun x ↦ ?_,
      (isRegularSection_iff_affineOpens_isSMulRegular _ _).mpr fun x ↦ ?_⟩
    · obtain ⟨V₁, V₂, V₁₂, t₁, t₂, t₁₂, U, hUV₁, hUV₂, hUV₁₂, c, hxU, hc, hcoord⟩ :=
        exists_affineOpen_tmulSection_coord L₁ L₂ x
      have hreg := htmul.isSMulRegular_trivializationCoordinate t₁₂ (homOfLE hUV₁₂)
      rw [hcoord s₁ s₂] at hreg
      exact ⟨V₁, t₁, U, hUV₁, hxU, (isSMulRegular_of_mul_isUnit hc hreg).1⟩
    · obtain ⟨V₁, V₂, V₁₂, t₁, t₂, t₁₂, U, hUV₁, hUV₂, hUV₁₂, c, hxU, hc, hcoord⟩ :=
        exists_affineOpen_tmulSection_coord L₁ L₂ x
      have hreg := htmul.isSMulRegular_trivializationCoordinate t₁₂ (homOfLE hUV₁₂)
      rw [hcoord s₁ s₂] at hreg
      exact ⟨V₂, t₂, U, hUV₂, hxU, (isSMulRegular_of_mul_isUnit hc hreg).2⟩
  · rintro ⟨hs₁, hs₂⟩
    refine (isRegularSection_iff_affineOpens_isSMulRegular _ _).mpr fun x ↦ ?_
    obtain ⟨V₁, V₂, V₁₂, t₁, t₂, t₁₂, U, hUV₁, hUV₂, hUV₁₂, c, hxU, hc, hcoord⟩ :=
      exists_affineOpen_tmulSection_coord L₁ L₂ x
    refine ⟨V₁₂, t₁₂, U, hUV₁₂, hxU, ?_⟩
    rw [hcoord s₁ s₂]
    exact ((hs₁.isSMulRegular_trivializationCoordinate t₁ (homOfLE hUV₁)).mul
      (hs₂.isSMulRegular_trivializationCoordinate t₂ (homOfLE hUV₂))).mul
      (hc.isSMulRegular Γ(X, U))

/-- The tensor-product section `tmulSection L₁ L₂ ⊤ s₁ s₂` of two regular global sections is
regular. -/
theorem IsRegularSection.tmulSection {L₁ L₂ : InvertibleSheaf X} {s₁ : Γ(L₁.obj, ⊤)}
    {s₂ : Γ(L₂.obj, ⊤)} (hs₁ : L₁.IsRegularSection s₁) (hs₂ : L₂.IsRegularSection s₂) :
    (L₁.tensorProduct L₂).IsRegularSection (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂) :=
  (isRegularSection_tmulSection_iff L₁ L₂ s₁ s₂).mpr ⟨hs₁, hs₂⟩

end LinearSystemBijection

/-! ### 2. `[Nontrivial]` witnesses on `Spec (.of (Polynomial ℚ))` -/

section Witnesses

open _root_.Polynomial

/-- Global section of `InvertibleSheaf.trivial (Spec (.of R))` corresponding to `r : R` under
`Scheme.ΓSpecIso` and `trivialObjIsoUnit`. -/
noncomputable def trivialSpecSection {R : Type u} [CommRing R] (r : R) :
    Γ((InvertibleSheaf.trivial (Spec (.of R))).obj, ⊤) :=
  (Scheme.Modules.sectionsTopLinearEquivOfIsoUnit
    (InvertibleSheaf.trivialObjIsoUnit (Spec (.of R)))).symm
      ((Scheme.ΓSpecIso (.of R)).inv r)

/-- Unfolding equation for `trivialSpecSection` over a commutative ring `R`. -/
theorem trivialSpecSection_def {R : Type u} [CommRing R] (r : R) :
    trivialSpecSection r =
      (Scheme.Modules.sectionsTopLinearEquivOfIsoUnit
        (InvertibleSheaf.trivialObjIsoUnit (Spec (.of R)))).symm
          ((Scheme.ΓSpecIso (.of R)).inv r) := by
  rfl

/-- `trivialSpecSection` is injective on `R`. -/
theorem trivialSpecSection_injective (R : Type u) [CommRing R] :
    Function.Injective (trivialSpecSection (R := R)) :=
  (Scheme.Modules.sectionsTopLinearEquivOfIsoUnit _).symm.injective.comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1

/-- `trivialSpecSection` sends `0 : R` to the zero global section. -/
@[simp, grind =]
theorem trivialSpecSection_zero (R : Type u) [CommRing R] :
    trivialSpecSection (0 : R) = 0 := by
  rw [trivialSpecSection_def, map_zero, map_zero]

/-- On `Spec (.of R)`, the zero-locus ideal sheaf of `trivialSpecSection r` is generated by the
global section image of `r`. -/
theorem zeroLocusIdealSheaf_trivialSpecSection {R : Type u} [CommRing R] (r : R) :
    (InvertibleSheaf.trivial (Spec (.of R))).zeroLocusIdealSheaf (trivialSpecSection r) =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {r}).map (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let Y := Spec (.of R)
  let U0 : InvertibleSheaf Y := ⟨𝟙_ Y.Modules, SheafOfModules.isInvertible_tensorUnit Y⟩
  let e : (InvertibleSheaf.trivial Y).obj ≅ U0.obj := InvertibleSheaf.trivialObjIsoUnit Y
  let g : Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
  let oneSec : Γ(U0.obj, ⊤) := (1 : Γ(Y, ⊤))
  have he : e.hom.app ⊤ (trivialSpecSection r) = g • oneSec := by
    rw [← Scheme.Modules.sectionsTopLinearEquivOfIsoUnit_apply e, trivialSpecSection_def,
      LinearEquiv.apply_symm_apply]
    exact (mul_one g).symm
  have h1 := (zeroLocusIdealSheaf_iso_app (L := InvertibleSheaf.trivial Y) (K := U0)
    e (trivialSpecSection r)).symm
  rw [he] at h1
  rw [h1, zeroLocusIdealSheaf_def, U0.dualEvaluationHom_smul g oneSec,
    Scheme.Modules.globalSectionsSmul_naturality]
  have hone_id :
      (show 𝟙_ Y.Modules ⟶ U0.obj from U0.obj.unitHomEquivTop.symm oneSec) = 𝟙 (𝟙_ Y.Modules) := by
    refine _root_.SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦ ?_
    induction W with | op W =>
    refine ModuleCat.hom_ext <| LinearMap.ext fun q ↦ ?_
    have hmap1 : (show Γ(Y, W) from U0.obj.presheaf.map W.leTop.op oneSec) = 1 :=
      map_one (Y.presheaf.map W.leTop.op).hom
    refine (U0.obj.unitHomEquivTop_symm_val_app oneSec W q).trans ?_
    refine (Scheme.Modules.unit_smul_eq_mul Y W q (U0.obj.presheaf.map W.leTop.op oneSec)).trans ?_
    rw [hmap1]
    exact mul_one (show Γ(Y, W) from q)
  have hone_iso : IsIso (U0.dualEvaluationHom oneSec) := by
    rw [dualEvaluationHom_def, hone_id, Scheme.Modules.dualHomUnitEquiv_symm_apply,
      id_whiskerRight, Category.id_comp]
    let _ : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) U0.obj := U0.property
    let M0 : _root_.SheafOfModules Y.ringCatSheaf := U0.obj
    have : IsIso ((ihom.ev M0).app (_root_.SheafOfModules.unit Y.ringCatSheaf)) :=
      _root_.SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := Y.sheaf) M0
    have : IsIso ((ihom.ev U0.obj).app (𝟙_ Y.Modules)) := this
    exact IsIso.comp_isIso
  rw [← asIso_hom (f := U0.dualEvaluationHom oneSec),
    Scheme.Modules.Hom.imageIdealSheaf_comp_iso ((𝟙_ Y.Modules).globalSectionsSmul g)
      (asIso (U0.dualEvaluationHom oneSec))]
  ext U s
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]
  have happ (q : Γ(𝟙_ Y.Modules, U.val)) :
      ((𝟙_ Y.Modules).globalSectionsSmul g).app U.val q =
        Y.presheaf.map U.val.leTop.op g * (show Γ(Y, U.val) from q) := by
    rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply]
    exact Scheme.Modules.unit_smul_eq_mul Y U.val _ q
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.symm.trans (happ q)⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, (happ q).trans hq.symm⟩⟩

/-- On `Spec (.of R[X])`, the zero-locus ideal sheaf of `trivialSpecSection p` agrees with
`TauCeti`'s `Polynomial.zeroIdealSheaf p`. -/
@[simp, grind =]
theorem zeroLocusIdealSheaf_trivialSpecSection_polynomial {R : Type u} [CommRing R] (p : R[X]) :
    (InvertibleSheaf.trivial (Spec (.of R[X]))).zeroLocusIdealSheaf (trivialSpecSection p) =
      p.zeroIdealSheaf :=
  (zeroLocusIdealSheaf_trivialSpecSection p).trans
    (_root_.Polynomial.zeroIdealSheaf_eq_ofIdealTop p).symm

/-- `Spec (.of (Polynomial ℚ))` is a `[Nontrivial]` scheme: `(0)` and `(X)` are distinct primes. -/
instance instNontrivialSpecPolynomialRat : Nontrivial (Spec (.of (Polynomial ℚ))) := by
  have hprime : (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  refine ⟨⟨⊥, inferInstance⟩, ⟨Ideal.span {Polynomial.X}, hprime⟩, ?_⟩
  intro h
  have h' : (⊥ : Ideal (Polynomial ℚ)) = Ideal.span {Polynomial.X} :=
    congrArg PrimeSpectrum.asIdeal h
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (h'.symm ▸ Ideal.mem_span_singleton_self _))

/-- Global sections of `InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))` form a `[Nontrivial]`
module. -/
instance instNontrivialSectionsTrivialSpecRatPoly :
    Nontrivial Γ((InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).obj, ⊤) :=
  ⟨trivialSpecSection (0 : Polynomial ℚ), trivialSpecSection (1 : Polynomial ℚ),
    fun h ↦ zero_ne_one (trivialSpecSection_injective (Polynomial ℚ) h)⟩

/-- On `Spec (.of (Polynomial ℚ))`, the global section corresponding to `Polynomial.X` is regular.
-/
theorem isRegularSection_trivialSpecSection_X :
    (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection
      (trivialSpecSection (Polynomial.X : Polynomial ℚ)) := by
  rw [isRegularSection_iff_ne_zero, ← trivialSpecSection_zero (Polynomial ℚ)]
  exact fun h ↦ Polynomial.X_ne_zero (trivialSpecSection_injective (Polynomial ℚ) h)

/-- On `Spec (.of (Polynomial ℚ))`, the global section corresponding to `2 * Polynomial.X` is
regular. -/
theorem isRegularSection_trivialSpecSection_two_mul_X :
    (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection
      (trivialSpecSection (2 * Polynomial.X : Polynomial ℚ)) := by
  rw [isRegularSection_iff_ne_zero, ← trivialSpecSection_zero (Polynomial ℚ)]
  intro h
  have h2X : (2 * Polynomial.X : Polynomial ℚ) = 0 :=
    trivialSpecSection_injective (Polynomial ℚ) h
  rcases mul_eq_zero.mp h2X with h2 | hX
  · exact two_ne_zero h2
  · exact Polynomial.X_ne_zero hX

/-- On `Spec (.of (Polynomial ℚ))`, the global section corresponding to `Polynomial.X - 1` is
regular. -/
theorem isRegularSection_trivialSpecSection_X_sub_one :
    (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection
      (trivialSpecSection (Polynomial.X - 1 : Polynomial ℚ)) := by
  rw [isRegularSection_iff_ne_zero, ← trivialSpecSection_zero (Polynomial ℚ)]
  intro h
  have hsub : (Polynomial.X - 1 : Polynomial ℚ) = 0 :=
    trivialSpecSection_injective (Polynomial ℚ) h
  have heval := congrArg (Polynomial.eval 0) hsub
  simp at heval

/-- Negative non-tautology witness: on `Spec (.of (Polynomial ℚ))`, the zero global section of
`InvertibleSheaf.trivial` is not regular. -/
theorem not_isRegularSection_trivial_zero_spec_rat_poly :
    ¬ (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection 0 :=
  not_isRegularSection_zero _

/-- The regular global sections on `Spec (.of (Polynomial ℚ))` corresponding to `Polynomial.X` and
`2 * Polynomial.X` are distinct. -/
theorem trivialSpecSection_X_ne_two_mul_X :
    trivialSpecSection (Polynomial.X : Polynomial ℚ) ≠
      trivialSpecSection (2 * Polynomial.X : Polynomial ℚ) := by
  intro h
  have hpoly := trivialSpecSection_injective (Polynomial ℚ) h
  have heval := congrArg (Polynomial.eval 1) hpoly
  norm_num at heval

/-- Although `trivialSpecSection X` and `trivialSpecSection (2 * X)` are distinct global sections on
`Spec (.of (Polynomial ℚ))`, they cut out the **same** effective Cartier divisor. -/
theorem zeroLocusIdealSheaf_trivialSpecSection_two_mul_X :
    (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf
        (trivialSpecSection (2 * Polynomial.X : Polynomial ℚ)) =
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf
        (trivialSpecSection (Polynomial.X : Polynomial ℚ)) := by
  rw [zeroLocusIdealSheaf_trivialSpecSection_polynomial,
    zeroLocusIdealSheaf_trivialSpecSection_polynomial]
  have hu : IsUnit (2 : Polynomial ℚ) :=
    (_root_.Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0))).map
      (RingHom.id _)
  rw [_root_.Polynomial.zeroIdealSheaf_eq_ofIdealTop,
    _root_.Polynomial.zeroIdealSheaf_eq_ofIdealTop,
    mul_comm (2 : Polynomial ℚ) Polynomial.X, Ideal.span_singleton_mul_right_unit hu]

/-- The regular global sections on `Spec (.of (Polynomial ℚ))` corresponding to `Polynomial.X` and
`Polynomial.X - 1` cut out **distinct** effective Cartier divisors. -/
theorem zeroLocusIdealSheaf_X_ne_X_sub_one :
    (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf
        (trivialSpecSection (Polynomial.X : Polynomial ℚ)) ≠
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf
        (trivialSpecSection (Polynomial.X - 1 : Polynomial ℚ)) := by
  rw [zeroLocusIdealSheaf_trivialSpecSection_polynomial,
    zeroLocusIdealSheaf_trivialSpecSection_polynomial]
  have hm1 : (Polynomial.X : Polynomial ℚ).Monic := Polynomial.monic_X
  have hm2 : (Polynomial.X - 1 : Polynomial ℚ).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : ℚ)
  rw [Ne, hm1.zeroIdealSheaf_eq_iff hm2]
  intro h
  have heval := congrArg (Polynomial.eval 0) h
  simp at heval

/-- Bundled `[Nontrivial]` witness on `Spec (.of (Polynomial ℚ))` exhibiting two distinct regular
global sections (`X` and `2 * X`) cutting out the same effective Cartier divisor. -/
theorem exists_same_zeroLocusIdealSheaf_spec_rat_poly :
    ∃ s₁ s₂ : Γ((InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).obj, ⊤),
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection s₁ ∧
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection s₂ ∧
      s₁ ≠ s₂ ∧
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf s₁ =
        (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf s₂ :=
  ⟨trivialSpecSection Polynomial.X, trivialSpecSection (2 * Polynomial.X),
    isRegularSection_trivialSpecSection_X, isRegularSection_trivialSpecSection_two_mul_X,
    trivialSpecSection_X_ne_two_mul_X, zeroLocusIdealSheaf_trivialSpecSection_two_mul_X.symm⟩

/-- Bundled `[Nontrivial]` witness on `Spec (.of (Polynomial ℚ))` exhibiting two regular global
sections (`X` and `X - 1`) cutting out distinct effective Cartier divisors, together with a
non-regular global section (`0`). -/
theorem exists_ne_zeroLocusIdealSheaf_spec_rat_poly :
    (∃ s₁ s₂ : Γ((InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).obj, ⊤),
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection s₁ ∧
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection s₂ ∧
      (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf s₁ ≠
        (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).zeroLocusIdealSheaf s₂) ∧
    (∃ s₀ : Γ((InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).obj, ⊤),
      ¬ (InvertibleSheaf.trivial (Spec (.of (Polynomial ℚ)))).IsRegularSection s₀) :=
  ⟨⟨trivialSpecSection Polynomial.X, trivialSpecSection (Polynomial.X - 1),
      isRegularSection_trivialSpecSection_X, isRegularSection_trivialSpecSection_X_sub_one,
      zeroLocusIdealSheaf_X_ne_X_sub_one⟩,
    ⟨0, not_isRegularSection_trivial_zero_spec_rat_poly⟩⟩

end Witnesses

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
