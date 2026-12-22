module

public import PaperLib.CategoryTheory.SemiAbelian.AlgebraicallyCoherent
public import PaperLib.CategoryTheory.SemiAbelian.HuqCommutator
public import PaperLib.CategoryTheory.SemiAbelian.SmithCommutator

/-!
# The Smith is Huq Condition in Semi-Abelian and Algebraically Coherent Categories

This module develops the relationship between the Smith--Pedicchio commutator of effective
equivalence relations and the Huq commutator of their normalizations in semi-abelian categories:

1. **Unconditional forward direction**: centralizing double relations and relative Smith connectors
   induce Huq cooperation of kernel normalizations, yielding `[I_R, I_S] ≤ I_{[R, S]_Smith}`.
2. **Unconditional indiscrete case (`⊤ = ∇_A`)**: `R.SmithCentralize ⊤ ↔ HuqCooperate I_R (𝟙 A)`,
   `I_{[R, ⊤]_Smith} = [I_R, ⊤]`, and `I_{∇_A^{[k]}} = γ^k_A(⊤)(⊤)` in every semi-abelian category.
3. **The `SmithIsHuq` condition**: characterizes `(SH)` via Huq cooperation, `[R, S]_Smith = ⊥ ↔
   [I_R, I_S] = ⊥`, and `I_{[R, S]_Smith} = [I_R, I_S]`, with criteria for kernel pairs `Eq(f)`.
4. **Cigoli--Gray--Van der Linden theorem**: every algebraically coherent semi-abelian category
   satisfies `SmithIsHuq` (including abelian categories, `ModuleCat R`, and `GrpCat`).
5. **Witnesses**: exhibits `[Nontrivial]` semi-abelian categories both satisfying (`GrpCat.{0}`) and
   failing (`TriAlg`, hence also failing algebraic coherence) `SmithIsHuq`.

## Main declarations
- `CategoryTheory.IsCentralizingDoubleRel.huqCooperate_kernel_comp`,
  `CategoryTheory.HasRelativeSmithConnector.huqCooperate_kernel_comp`,
  `CategoryTheory.huqComm_le_normalization_smithComm`: `[I_R, I_S] ≤ I_{[R, S]_Smith}`.
- `CategoryTheory.hasSmithConnector_prod_right_of_huqCooperate`,
  `CategoryTheory.EffEqRel.smithCentralize_top_right_iff`,
  `CategoryTheory.normalization_smithComm_top_right`, `CategoryTheory.normalization_iterSmithComm`.
- `CategoryTheory.SmithIsHuq`, `CategoryTheory.smithIsHuq_iff_smithComm_eq_bot`,
  `CategoryTheory.SmithIsHuq.normalization_smithComm`,
  `CategoryTheory.smithIsHuq_iff_normalization_smithComm_eq_huqComm`,
  `CategoryTheory.SmithIsHuq.smithCentralize_ofKernelPair_iterSmithComm_iff`.
- `CategoryTheory.IsAlgebraicallyCoherent.smithIsHuq`, `CategoryTheory.smithIsHuq_of_abelian`,
  `ModuleCat.smithIsHuq`, `GrpCat.smithIsHuq`: algebraic coherence implies `SmithIsHuq`.
- `CategoryTheory.exists_nontrivial_smithIsHuq`,
  `CategoryTheory.exists_nontrivial_isSemiAbelian_not_smithIsHuq`,
  `CategoryTheory.exists_nontrivial_isSemiAbelian_not_isAlgebraicallyCoherent`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

/-! ### Unconditional forward direction: Smith centralization implies Huq cooperation -/

section ForwardDirection
variable {C : Type u} [Category.{v} C]

private lemma isRegularEpi_comp_of_regular [Regular C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi f] [IsRegularEpi g] : IsRegularEpi (f ≫ g) :=
  have := strongEpi_comp f g; isRegularEpi_of_strongEpi (f ≫ g)

/-- Any centralizing double equivalence relation between internal equivalence relations `(r₁, r₂)`
and `(s₁, s₂)` induces Huq cooperation between their kernel normalizations `kernel.ι r₁ ≫ r₂` and
`kernel.ι s₁ ≫ s₂`. -/
theorem IsCentralizingDoubleRel.huqCooperate_kernel_comp [HasZeroMorphisms C] [HasBinaryProducts C]
    {D R S A : C} {ρ₁ ρ₂ : D ⟶ R} {π₁ π₂ : D ⟶ S} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    [HasKernel r₁] [HasKernel s₁] (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂)
    (hD : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂) :
    HuqCooperate (kernel.ι r₁ ≫ r₂) (kernel.ι s₁ ≫ s₂) := by
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.refl; obtain ⟨δS, hδS₁, hδS₂⟩ := hs.refl
  obtain ⟨δρ, hδρ₁, hδρ₂⟩ := hD.isInternalEqRel_ρ.refl
  obtain ⟨δπ, hδπ₁, hδπ₂⟩ := hD.isInternalEqRel_π.refl
  have hδρ_π₁ : δρ ≫ π₁ = r₁ ≫ δS := hs.hom_ext
    (by rw [assoc, ← hD.w₁₁, ← assoc, hδρ₁, id_comp, assoc, hδS₁, comp_id])
    (by rw [assoc, ← hD.w₂₁, ← assoc, hδρ₂, id_comp, assoc, hδS₂, comp_id])
  have hδπ_ρ₁ : δπ ≫ ρ₁ = s₁ ≫ δR := hr.hom_ext
    (by rw [assoc, hD.w₁₁, ← assoc, hδπ₁, id_comp, assoc, hδR₁, comp_id])
    (by rw [assoc, hD.w₁₂, ← assoc, hδπ₂, id_comp, assoc, hδR₂, comp_id])
  let u : kernel r₁ ⨯ kernel s₁ ⟶ D := hD.isPullback_ρ₁_π₁.lift (prod.fst ≫ kernel.ι r₁)
    (prod.snd ≫ kernel.ι s₁)
    (by rw [assoc, kernel.condition, comp_zero, assoc, kernel.condition, comp_zero])
  have hu₁ : prod.lift (𝟙 (kernel r₁)) 0 ≫ u = kernel.ι r₁ ≫ δρ := hD.isPullback_ρ₁_π₁.hom_ext
    (by rw [assoc, hD.isPullback_ρ₁_π₁.lift_fst, prod.lift_fst_assoc, id_comp, assoc, hδρ₁,
          comp_id])
    (by rw [assoc, hD.isPullback_ρ₁_π₁.lift_snd, prod.lift_snd_assoc, zero_comp, assoc, hδρ_π₁,
          ← assoc, kernel.condition, zero_comp])
  have hu₂ : prod.lift 0 (𝟙 (kernel s₁)) ≫ u = kernel.ι s₁ ≫ δπ := hD.isPullback_ρ₁_π₁.hom_ext
    (by rw [assoc, hD.isPullback_ρ₁_π₁.lift_fst, prod.lift_fst_assoc, zero_comp, assoc, hδπ_ρ₁,
          ← assoc, kernel.condition, zero_comp])
    (by rw [assoc, hD.isPullback_ρ₁_π₁.lift_snd, prod.lift_snd_assoc, id_comp, assoc, hδπ₁,
          comp_id])
  exact (huqCooperate_iff _ _).mpr ⟨u ≫ ρ₂ ≫ r₂,
    by rw [← assoc, hu₁, assoc, ← assoc δρ, hδρ₂, id_comp],
    by rw [hD.w₂₂, ← assoc, hu₂, assoc, ← assoc δπ, hδπ₂, id_comp]⟩

/-- If two internal equivalence relations `(r₁, r₂)` and `(s₁, s₂)` centralize each other in the
sense of Smith, their kernel normalizations `kernel.ι r₁ ≫ r₂` and `kernel.ι s₁ ≫ s₂` cooperate in
the sense of Huq. -/
theorem SmithCentralize.huqCooperate_kernel_comp [HasZeroMorphisms C] [HasBinaryProducts C]
    {R S A : C} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A} [HasKernel r₁] [HasKernel s₁]
    (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂) (h : SmithCentralize r₁ r₂ s₁ s₂) :
    HuqCooperate (kernel.ι r₁ ≫ r₂) (kernel.ι s₁ ≫ s₂) := by
  rw [smithCentralize_iff] at h; obtain ⟨_, _, _, _, _, hD⟩ := h
  exact hD.huqCooperate_kernel_comp hr hs

/-- Any relative Smith connector between `(r₁, r₂)` and `(s₁, s₂)` along `g : A ⟶ B` induces Huq
cooperation between `(kernel.ι r₁ ≫ r₂) ≫ g` and `(kernel.ι s₁ ≫ s₂) ≫ g`. -/
theorem HasRelativeSmithConnector.huqCooperate_kernel_comp [HasZeroMorphisms C]
    [HasBinaryProducts C] {R S A B : C} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    [HasKernel r₁] [HasKernel s₁] [HasPullback r₂ s₁] {g : A ⟶ B}
    (hr : IsInternalEqRel r₁ r₂) (h : HasRelativeSmithConnector r₁ r₂ s₁ s₂ g) :
    HuqCooperate ((kernel.ι r₁ ≫ r₂) ≫ g) ((kernel.ι s₁ ≫ s₂) ≫ g) := by
  rw [hasRelativeSmithConnector_iff] at h
  obtain ⟨p, δR, δS, _, _, hδR₂, hδS₁, hp1, hp2⟩ := h; obtain ⟨σR, hσR₁, hσR₂⟩ := hr.symm
  let v : kernel r₁ ⨯ kernel s₁ ⟶ pullback r₂ s₁ :=
    pullback.lift (prod.fst ≫ kernel.ι r₁ ≫ σR) (prod.snd ≫ kernel.ι s₁)
      (by rw [assoc, assoc, hσR₂, kernel.condition, comp_zero, assoc, kernel.condition, comp_zero])
  have hv₁ : prod.lift (𝟙 (kernel r₁)) 0 ≫ v = (kernel.ι r₁ ≫ σR) ≫
      pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]) := pullback.hom_ext
    (by dsimp [v]; rw [assoc, pullback.lift_fst, prod.lift_fst_assoc, id_comp, assoc,
          pullback.lift_fst, comp_id])
    (by dsimp [v]; rw [assoc, pullback.lift_snd, prod.lift_snd_assoc, zero_comp, assoc,
          pullback.lift_snd, assoc (kernel.ι r₁) σR, ← assoc σR, hσR₂, ← assoc,
          kernel.condition, zero_comp])
  have hv₂ : prod.lift 0 (𝟙 (kernel s₁)) ≫ v = kernel.ι s₁ ≫
      pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]) := pullback.hom_ext
    (by dsimp [v]; rw [assoc, pullback.lift_fst, prod.lift_fst_assoc, zero_comp, assoc,
          pullback.lift_fst, ← assoc, kernel.condition, zero_comp])
    (by dsimp [v]; rw [assoc, pullback.lift_snd, prod.lift_snd_assoc, id_comp, assoc,
          pullback.lift_snd, comp_id])
  exact (huqCooperate_iff _ _).mpr ⟨v ≫ p,
    by rw [← assoc, hv₁, assoc, hp1, ← assoc, assoc (kernel.ι r₁), hσR₁],
    by rw [← assoc, hv₂, assoc, hp2, assoc]⟩

private lemma huqCooperate_normalization_arrow_iff [HasZeroMorphisms C] [HasBinaryProducts C]
    (hC : IsHomological C) {R S A B : C} (r₁ r₂ : R ⟶ A) [HasKernel r₁]
    (hr : IsEffectiveEqRel r₁ r₂) (s₁ s₂ : S ⟶ A) [HasKernel s₁]
    (hs : IsEffectiveEqRel s₁ s₂) (g : A ⟶ B) :
    HuqCooperate
        ((effEqRelOrderIsoNormalSubobject hC A (EffEqRel.mk r₁ r₂ hr)).toSubobject.arrow ≫ g)
        ((effEqRelOrderIsoNormalSubobject hC A (EffEqRel.mk s₁ s₂ hs)).toSubobject.arrow ≫ g) ↔
      HuqCooperate ((kernel.ι r₁ ≫ r₂) ≫ g) ((kernel.ι s₁ ≫ s₂) ≫ g) := by
  have := hr.isNormalMono_kernel_comp.mono; have := hs.isNormalMono_kernel_comp.mono
  rw [effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp hC r₁ r₂ hr,
    effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp hC s₁ s₂ hs,
    NormalSubobject.toSubobject_mk_of_mono, NormalSubobject.toSubobject_mk_of_mono]
  let eR := Subobject.underlyingIso (kernel.ι r₁ ≫ r₂)
  let eS := Subobject.underlyingIso (kernel.ι s₁ ≫ s₂)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.comp_left eR.inv eS.inv
    rwa [← assoc, Subobject.underlyingIso_arrow, ← assoc, Subobject.underlyingIso_arrow] at h'
  · have h' := h.comp_left eR.hom eS.hom
    rwa [← assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      ← assoc, Subobject.underlyingIso_hom_comp_eq_mk] at h'

/-- In any homological category, if two effective equivalence relations `R, S : EffEqRel A`
centralize each other in the sense of Smith, then their normalizations cooperate in the sense of
Huq. -/
theorem EffEqRel.SmithCentralize.huqCooperate_normalization [HasZeroMorphisms C]
    [HasBinaryProducts C] (hC : IsHomological C) {A : C} {R S : EffEqRel A}
    (h : R.SmithCentralize S) :
    HuqCooperate (effEqRelOrderIsoNormalSubobject hC A R).toSubobject.arrow
      (effEqRelOrderIsoNormalSubobject hC A S).toSubobject.arrow := by
  have : Regular C := hC.regular; have : HasZeroObject C := hC.hasZeroObject
  induction R, S using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  have hiff := huqCooperate_normalization_arrow_iff hC r₁ r₂ hr s₁ s₂ hs (𝟙 A)
  rw [comp_id, comp_id, comp_id, comp_id] at hiff
  exact hiff.mpr (((EffEqRel.smithCentralize_mk_iff hr hs).mp h).huqCooperate_kernel_comp
    hr.isInternalEqRel hs.isInternalEqRel)

/-- **Unconditional commutator inequality**: in every semi-abelian category `C`, for any two
effective equivalence relations `R, S : EffEqRel A`, `[I_R, I_S] ≤ I_{[R, S]_Smith}`. -/
theorem huqComm_le_normalization_smithComm [HasZeroMorphisms C] (hC : IsSemiAbelian C)
    {A : C} (R S : EffEqRel A) :
    huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject ≤
      effEqRelOrderIsoNormalSubobject hC.isHomological A (smithComm hC R S) := by
  have : Regular C := hC.regular; have : HasZeroObject C := hC.hasZeroObject
  induction R, S using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  generalize hT : smithComm hC (EffEqRel.mk r₁ r₂ hr) (EffEqRel.mk s₁ s₂ hs) = T
  induction T using EffEqRel.ind with | h t₁ t₂ ht =>
  obtain ⟨hcoeq, _⟩ := ht.hasCoequalizer_and_isKernelPair
  let q := coequalizer.π t₁ t₂
  have : IsRegularEpi q := ⟨⟨coequalizerRegular t₁ t₂⟩⟩
  have hT_kp : EffEqRel.mk t₁ t₂ ht = EffEqRel.ofKernelPair q := by
    simpa only [OrderIso.apply_symm_apply, regQuotOrderIsoEffEqRel_mk] using
      congrArg (regQuotOrderIsoEffEqRel A) (regQuotOrderIsoEffEqRel_symm_mk t₁ t₂ ht)
  have hrel : HasRelativeSmithConnector r₁ r₂ s₁ s₂ q :=
    (smithComm_mk_le_ofKernelPair_iff hC r₁ r₂ hr s₁ s₂ hs q).mp (by rw [hT, hT_kp])
  rw [effEqRelOrderIsoNormalSubobject_mk hC.isHomological t₁ t₂ ht, huqComm_le_ofKernel_iff]
  exact (huqCooperate_normalization_arrow_iff hC.isHomological r₁ r₂ hr s₁ s₂ hs q).mpr
    (hrel.huqCooperate_kernel_comp hr.isInternalEqRel)

/-- In every semi-abelian category, Smith centralization of `R` and `S` forces the Huq commutator
of their normalizations to vanish. -/
theorem huqComm_normalization_eq_bot_of_smithCentralize [HasZeroMorphisms C] [HasZeroObject C]
    (hC : IsSemiAbelian C) {A : C} {R S : EffEqRel A} (h : R.SmithCentralize S) :
    huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject
      (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject = ⊥ := by
  rw [← le_bot_iff, ← normalization_bot hC.isHomological A, ← (smithComm_eq_bot_iff hC R S).mpr h]
  exact huqComm_le_normalization_smithComm hC R S

end ForwardDirection

/-! ### Unconditional case when one relation is `⊤ = ∇_A` (Bourn--Gran / Gran--Van der Linden) -/

section IndiscreteRelation
variable {C : Type u} [Category.{v} C]

/-- In any finitely complete pointed-protomodular category `C`, if `(r₁, r₂ : R ⟶ A)` is an
internal equivalence relation whose kernel normalization `kernel.ι r₁ ≫ r₂` cooperates with `𝟙 A`,
then `(r₁, r₂)` admits a Smith connector with `(prod.fst, prod.snd : A ⨯ A ⟶ A)`. -/
theorem hasSmithConnector_prod_right_of_huqCooperate [HasZeroMorphisms C] [HasFiniteLimits C]
    (hP : IsProtomodular C) {R A : C} {r₁ r₂ : R ⟶ A} (hr : IsInternalEqRel r₁ r₂)
    (h : HuqCooperate (kernel.ι r₁ ≫ r₂) (𝟙 A)) :
    HasSmithConnector r₁ r₂ (prod.fst : A ⨯ A ⟶ A) prod.snd := by
  obtain ⟨σR, hσR₁, hσR₂⟩ := hr.symm; obtain ⟨δR, hδR₁, hδR₂⟩ := hr.refl
  let sKR : kernel r₂ ⟶ kernel r₁ :=
    kernel.lift r₁ (kernel.ι r₂ ≫ σR) (by rw [assoc, hσR₁, kernel.condition])
  have hcoop₂ : HuqCooperate (kernel.ι r₂ ≫ r₁) (𝟙 A) := by
    have h' := h.comp_left sKR (𝟙 A); rwa [← assoc, kernel.lift_ι, assoc, hσR₂, id_comp] at h'
  rw [huqCooperate_iff] at hcoop₂; obtain ⟨φ, hφ₁, hφ₂⟩ := hcoop₂
  let S₁ : SplitShortExact C :=
    ⟨prod.lift (𝟙 (kernel r₂)) 0, prod.snd, prod.lift 0 (𝟙 A), prod.lift_snd _ _,
      KernelFork.IsLimit.ofι _ _ (fun g _ ↦ g ≫ prod.fst)
        (fun g hg ↦ prod.hom_ext (by simp) (by simp [hg]))
        (fun _ _ m hm ↦ by simpa using hm =≫ prod.fst), prod.lift_snd _ _⟩
  let S₂ : SplitShortExact C :=
    ⟨kernel.ι r₂, r₂, δR, kernel.condition r₂, kernelIsKernel r₂, hδR₂⟩
  let Φ : kernel r₂ ⨯ A ⟶ A ⨯ A := prod.lift φ prod.snd
  let mR : R ⟶ A ⨯ A := prod.lift r₁ r₂
  have hmR : Mono mR := ⟨fun u v huv ↦ hr.hom_ext
    (by simpa only [assoc, mR, prod.lift_fst] using huv =≫ prod.fst)
    (by simpa only [assoc, mR, prod.lift_snd] using huv =≫ prod.snd)⟩
  let m : pullback Φ mR ⟶ kernel r₂ ⨯ A := pullback.fst Φ mR
  have : Mono m := pullback.fst_of_mono
  have hkΦ : S₁.k ≫ Φ = kernel.ι r₂ ≫ mR := prod.hom_ext
    (by dsimp [S₁, Φ, mR]; rw [assoc, prod.lift_fst, hφ₁, assoc, prod.lift_fst])
    (by dsimp [S₁, Φ, mR]; rw [assoc, prod.lift_snd, prod.lift_snd, assoc, prod.lift_snd,
          kernel.condition])
  have hsΦ : S₁.s ≫ Φ = δR ≫ mR := prod.hom_ext
    (by dsimp [S₁, Φ, mR]; rw [assoc, prod.lift_fst, hφ₂, assoc, prod.lift_fst, hδR₁])
    (by dsimp [S₁, Φ, mR]; rw [assoc, prod.lift_snd, prod.lift_snd, assoc, prod.lift_snd, hδR₂])
  have : IsIso m := S₁.isIso_of_mono_of_fac_of_isProtomodular hP m
    (pullback.lift S₁.k (kernel.ι r₂) hkΦ) (pullback.lift S₁.s δR hsΦ)
    (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
  let ψ : kernel r₂ ⨯ A ⟶ R := inv m ≫ pullback.snd Φ mR
  have hψ_mR : ψ ≫ mR = Φ := by
    dsimp [ψ, m]; rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have hψ₁ : ψ ≫ r₁ = φ := by simpa only [assoc, mR, Φ, prod.lift_fst] using hψ_mR =≫ prod.fst
  have hψ₂ : ψ ≫ r₂ = prod.snd := by
    simpa only [assoc, mR, Φ, prod.lift_snd] using hψ_mR =≫ prod.snd
  have hkψ : S₁.k ≫ ψ = kernel.ι r₂ := hr.hom_ext (by rw [assoc, hψ₁]; exact hφ₁)
    (by dsimp [S₁]; rw [assoc, hψ₂, prod.lift_snd, kernel.condition])
  have hsψ : S₁.s ≫ ψ = δR := hr.hom_ext (by rw [assoc, hψ₁, hφ₂, hδR₁])
    (by dsimp [S₁]; rw [assoc, hψ₂, prod.lift_snd, hδR₂])
  let homS : S₁ ⟶ S₂ := ⟨𝟙 (kernel r₂), ψ, 𝟙 A, by dsimp [S₂]; rw [id_comp, hkψ],
    by dsimp [S₁, S₂]; rw [hψ₂, comp_id], by dsimp [S₂]; rw [id_comp, hsψ]⟩
  have : IsIso ψ := SplitShortExact.isIso_τA_of_isProtomodular hP homS
  let u : R ⟶ kernel r₂ := inv ψ ≫ prod.fst
  have hu_sec : δR ≫ u = 0 := by
    dsimp [u]; rw [← hsψ, assoc, IsIso.hom_inv_id_assoc]; exact prod.lift_fst 0 (𝟙 A)
  have hu_id : prod.lift u r₂ = inv ψ := prod.hom_ext (prod.lift_fst _ _)
    (by rw [prod.lift_snd, ← hψ₂, IsIso.inv_hom_id_assoc])
  have hu_φ : prod.lift u r₂ ≫ φ = r₁ := by rw [hu_id, ← hψ₁, IsIso.inv_hom_id_assoc]
  let p : pullback r₂ (prod.fst : A ⨯ A ⟶ A) ⟶ A :=
    prod.lift (pullback.fst r₂ prod.fst ≫ u) (pullback.snd r₂ prod.fst ≫ prod.snd) ≫ φ
  refine (hasSmithConnector_iff _ _ _ _).mpr ⟨p, (isSmithConnector_iff _ _ _ _ _).mpr
    ⟨δR, prod.lift (𝟙 A) (𝟙 A), hδR₁, prod.lift_snd _ _, hδR₂, prod.lift_fst _ _, ?_, ?_⟩⟩
  · dsimp [p]; rw [← assoc]
    have h1 : pullback.lift (𝟙 R) (r₂ ≫ prod.lift (𝟙 A) (𝟙 A))
        (by rw [id_comp, assoc, prod.lift_fst, comp_id]) ≫
        prod.lift (pullback.fst r₂ prod.fst ≫ u) (pullback.snd r₂ prod.fst ≫ prod.snd) =
        prod.lift u r₂ := prod.hom_ext
      (by simp only [assoc, prod.lift_fst, pullback.lift_fst_assoc, id_comp])
      (by simp only [assoc, prod.lift_snd, pullback.lift_snd_assoc, comp_id])
    rw [h1, hu_φ]
  · dsimp [p]; rw [← assoc]
    have h2 : pullback.lift (prod.fst ≫ δR) (𝟙 (A ⨯ A)) (by rw [assoc, hδR₂, comp_id, id_comp]) ≫
        prod.lift (pullback.fst r₂ prod.fst ≫ u) (pullback.snd r₂ prod.fst ≫ prod.snd) =
        prod.snd ≫ prod.lift 0 (𝟙 A) := prod.hom_ext
      (by simp only [assoc, prod.lift_fst, pullback.lift_fst_assoc, hu_sec, comp_zero])
      (by simp only [assoc, prod.lift_snd, pullback.lift_snd_assoc, id_comp, comp_id])
    rw [h2, assoc, hφ₂, comp_id]

/-- In any finitely complete pointed-protomodular category `C`, Huq cooperation of
`kernel.ι r₁ ≫ r₂` with `𝟙 A` implies `SmithCentralize r₁ r₂ prod.fst prod.snd`. -/
theorem smithCentralize_prod_right_of_huqCooperate [HasZeroMorphisms C] [HasFiniteLimits C]
    (hP : IsProtomodular C) {R A : C} {r₁ r₂ : R ⟶ A} (hr : IsInternalEqRel r₁ r₂)
    (h : HuqCooperate (kernel.ι r₁ ≫ r₂) (𝟙 A)) :
    SmithCentralize r₁ r₂ (prod.fst : A ⨯ A ⟶ A) prod.snd :=
  (hasSmithConnector_prod_right_of_huqCooperate hP hr h).smithCentralize hP.isBournProtomodular hr
    (isEffectiveEqRel_prod A).isInternalEqRel

/-- **Bourn--Gran / Gran--Van der Linden Theorem**: in every semi-abelian category `C`, an
effective equivalence relation `R : EffEqRel A` centralizes `⊤` iff its normalization cooperates
with `𝟙 A`. -/
theorem EffEqRel.smithCentralize_top_right_iff [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasTerminal C] (hC : IsSemiAbelian C) {A : C} (R : EffEqRel A) :
    R.SmithCentralize ⊤ ↔
      HuqCooperate (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject.arrow
        (𝟙 A) := by
  have : Regular C := hC.regular; have : HasZeroObject C := hC.hasZeroObject
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcoop := h.huqCooperate_normalization hC.isHomological
    rw [normalization_top hC.isHomological A, NormalSubobject.toSubobject_top] at hcoop
    have h' := hcoop.comp_left (𝟙 _) (inv (⊤ : Subobject A).arrow)
    rwa [id_comp, IsIso.inv_hom_id] at h'
  · induction R using EffEqRel.ind with | h r₁ r₂ hr =>
    rw [EffEqRel.top_eq_mk_prod A, EffEqRel.smithCentralize_mk_iff]
    have := hr.isNormalMono_kernel_comp.mono
    rw [effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp hC.isHomological r₁ r₂ hr,
      NormalSubobject.toSubobject_mk_of_mono] at h
    have h' := h.comp_left (Subobject.underlyingIso (kernel.ι r₁ ≫ r₂)).inv (𝟙 A)
    rw [Subobject.underlyingIso_arrow, id_comp] at h'
    exact smithCentralize_prod_right_of_huqCooperate hC.isProtomodular hr.isInternalEqRel h'

/-- Symmetric form: in every semi-abelian category `C`, `⊤.SmithCentralize S` holds if and only if
`𝟙 A` cooperates with the normalization of `S`. -/
theorem EffEqRel.smithCentralize_top_left_iff [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasTerminal C] (hC : IsSemiAbelian C) {A : C} (S : EffEqRel A) :
    (⊤ : EffEqRel A).SmithCentralize S ↔
      HuqCooperate (𝟙 A)
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject.arrow :=
  ⟨fun h ↦ ((EffEqRel.smithCentralize_top_right_iff hC S).mp h.symm).symm,
    fun h ↦ ((EffEqRel.smithCentralize_top_right_iff hC S).mpr h.symm).symm⟩

private lemma smithComm_le_ofKernelPair_of_quot_smithCentralize [HasZeroMorphisms C]
    (hC : IsSemiAbelian C) [Regular C] {A Q : C} (R S : EffEqRel A) (q : A ⟶ Q) [IsRegularEpi q]
    (M_R M_S : NormalSubobject Q)
    (hMR : M_R.toSubobject =
      (Subobject.«exists» q).obj (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject)
    (hMS : M_S.toSubobject =
      (Subobject.«exists» q).obj (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject)
    (hcent : ((effEqRelOrderIsoNormalSubobject hC.isHomological Q).symm M_R).SmithCentralize
      ((effEqRelOrderIsoNormalSubobject hC.isHomological Q).symm M_S)) :
    smithComm hC R S ≤ EffEqRel.ofKernelPair q := by
  induction R, S using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  induction M_R, M_S using NormalSubobject.ind₂ with | h kR hkR kS hkS =>
  obtain ⟨hcokR, hseR⟩ := hkR.hasCokernel_and_isShortExact hC.isProtomodular
  obtain ⟨hcokS, hseS⟩ := hkS.hasCokernel_and_isShortExact hC.isProtomodular
  let πR := cokernel.π kR; let πS := cokernel.π kS
  have : IsRegularEpi πR := hseR.isRegularEpi_f; have : IsRegularEpi πS := hseS.isRegularEpi_f
  have : IsRegularEpi (q ≫ πR) := isRegularEpi_comp_of_regular q πR
  have : IsRegularEpi (q ≫ πS) := isRegularEpi_comp_of_regular q πS
  have hRQ := effEqRelOrderIsoNormalSubobject_symm_mk hC.isHomological kR hkR
  have hSQ := effEqRelOrderIsoNormalSubobject_symm_mk hC.isHomological kS hkS
  have hMR_ker : NormalSubobject.ofKernel πR = NormalSubobject.mk kR hkR := by
    rw [← normalization_ofKernelPair hC.isHomological πR, ← hRQ, OrderIso.apply_symm_apply]
  have hMS_ker : NormalSubobject.ofKernel πS = NormalSubobject.mk kS hkS := by
    rw [← normalization_ofKernelPair hC.isHomological πS, ← hSQ, OrderIso.apply_symm_apply]
  have hR_le : EffEqRel.mk r₁ r₂ hr ≤ EffEqRel.ofKernelPair (q ≫ πR) := by
    rw [← (effEqRelOrderIsoNormalSubobject hC.isHomological A).le_iff_le,
      normalization_ofKernelPair hC.isHomological (q ≫ πR),
      ← NormalSubobject.toSubobject.le_iff_le, NormalSubobject.toSubobject_ofKernel,
      ← Subobject.pullback_kernelSubobject, ← NormalSubobject.toSubobject_ofKernel πR,
      hMR_ker, hMR]
    exact Subobject.le_pullback_exists q _
  have hS_le : EffEqRel.mk s₁ s₂ hs ≤ EffEqRel.ofKernelPair (q ≫ πS) := by
    rw [← (effEqRelOrderIsoNormalSubobject hC.isHomological A).le_iff_le,
      normalization_ofKernelPair hC.isHomological (q ≫ πS),
      ← NormalSubobject.toSubobject.le_iff_le, NormalSubobject.toSubobject_ofKernel,
      ← Subobject.pullback_kernelSubobject, ← NormalSubobject.toSubobject_ofKernel πS,
      hMS_ker, hMS]
    exact Subobject.le_pullback_exists q _
  obtain ⟨wR, hwR₁, hwR₂⟩ := (EffEqRel.mk_le_mk_iff hr _).mp hR_le
  obtain ⟨wS, hwS₁, hwS₂⟩ := (EffEqRel.mk_le_mk_iff hs _).mp hS_le
  let uR : _ ⟶ pullback πR πR := pullback.lift (r₁ ≫ q) (r₂ ≫ q) (by
    rw [assoc, ← hwR₁, assoc, pullback.condition (f := q ≫ πR), ← assoc, hwR₂, assoc])
  let uS : _ ⟶ pullback πS πS := pullback.lift (s₁ ≫ q) (s₂ ≫ q) (by
    rw [assoc, ← hwS₁, assoc, pullback.condition (f := q ≫ πS), ← assoc, hwS₂, assoc])
  rw [hRQ, hSQ] at hcent
  have hconnQ : HasSmithConnector (pullback.fst πR πR) (pullback.snd πR πR)
      (pullback.fst πS πS) (pullback.snd πS πS) :=
    ((EffEqRel.smithCentralize_mk_iff _ _).mp hcent).hasSmithConnector
      (IsKernelPair.of_hasPullback πR).isInternalEqRel
      (IsKernelPair.of_hasPullback πS).isInternalEqRel
  rw [hasSmithConnector_iff] at hconnQ; obtain ⟨pQ, hconnQ⟩ := hconnQ
  rw [isSmithConnector_iff] at hconnQ
  obtain ⟨δRQ, δSQ, hδRQ₁, hδSQ₂, hδRQ₂, hδSQ₁, hpQ₁, hpQ₂⟩ := hconnQ
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.isInternalEqRel.refl
  obtain ⟨δS, hδS₁, hδS₂⟩ := hs.isInternalEqRel.refl
  have hδR_u : δR ≫ uR = q ≫ δRQ := pullback.hom_ext
    (by dsimp [uR]; rw [assoc, pullback.lift_fst, ← assoc, hδR₁, id_comp, assoc, hδRQ₁, comp_id])
    (by dsimp [uR]; rw [assoc, pullback.lift_snd, ← assoc, hδR₂, id_comp, assoc, hδRQ₂, comp_id])
  have hδS_u : δS ≫ uS = q ≫ δSQ := pullback.hom_ext
    (by dsimp [uS]; rw [assoc, pullback.lift_fst, ← assoc, hδS₁, id_comp, assoc, hδSQ₁, comp_id])
    (by dsimp [uS]; rw [assoc, pullback.lift_snd, ← assoc, hδS₂, id_comp, assoc, hδSQ₂, comp_id])
  let m : pullback r₂ s₁ ⟶ pullback (pullback.snd πR πR) (pullback.fst πS πS) :=
    pullback.lift (pullback.fst r₂ s₁ ≫ uR) (pullback.snd r₂ s₁ ≫ uS) (by
      dsimp [uR, uS]; rw [assoc, pullback.lift_snd, assoc, pullback.lift_fst, ← assoc, ← assoc,
        pullback.condition])
  rw [smithComm_mk_le_ofKernelPair_iff, hasRelativeSmithConnector_iff]
  refine ⟨m ≫ pQ, δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, ?_, ?_⟩
  · have hm₁ : pullback.lift (𝟙 _) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]) ≫ m =
        uR ≫ pullback.lift (𝟙 _) (pullback.snd πR πR ≫ δSQ)
          (by rw [id_comp, assoc, hδSQ₁, comp_id]) := pullback.hom_ext
      (by dsimp [m]; rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, id_comp,
            assoc, pullback.lift_fst, comp_id])
      (by dsimp [m, uR]; rw [assoc, pullback.lift_snd, pullback.lift_snd_assoc, assoc, hδS_u,
            assoc, pullback.lift_snd, ← assoc uR, pullback.lift_snd, assoc])
    rw [← assoc, hm₁, assoc, hpQ₁]; exact pullback.lift_fst _ _ _
  · have hm₂ : pullback.lift (s₁ ≫ δR) (𝟙 _) (by rw [assoc, hδR₂, comp_id, id_comp]) ≫ m =
        uS ≫ pullback.lift (pullback.fst πS πS ≫ δRQ) (𝟙 _)
          (by rw [assoc, hδRQ₂, comp_id, id_comp]) := pullback.hom_ext
      (by dsimp [m, uS]; rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, assoc, hδR_u,
            assoc, pullback.lift_fst, ← assoc uS, pullback.lift_fst, assoc])
      (by dsimp [m]; rw [assoc, pullback.lift_snd, pullback.lift_snd_assoc, id_comp,
            assoc, pullback.lift_snd, comp_id])
    rw [← assoc, hm₂, assoc, hpQ₂]; exact pullback.lift_snd _ _ _

private lemma huqCooperate_quot_of_huqComm_le_ofKernel [HasZeroMorphisms C] (hC : IsSemiAbelian C)
    [Regular C] {A Q : C} {X Y : Subobject A} {q : A ⟶ Q} [IsRegularEpi q]
    (hle : huqComm hC X Y ≤ NormalSubobject.ofKernel q) (M_X M_Y : NormalSubobject Q)
    (hMX : M_X.toSubobject = (Subobject.«exists» q).obj X)
    (hMY : M_Y.toSubobject = (Subobject.«exists» q).obj Y) :
    HuqCooperate M_X.toSubobject.arrow M_Y.toSubobject.arrow := by
  have : HasZeroObject C := hC.hasZeroObject
  have hle_sub : (huqComm hC X Y).toSubobject ≤ kernelSubobject q := by
    rw [← NormalSubobject.toSubobject_ofKernel]; exact NormalSubobject.toSubobject.monotone hle
  have hbot : (Subobject.«exists» q).obj (huqComm hC X Y).toSubobject = ⊥ :=
    (Subobject.exists_eq_bot_iff_le_kernel q _).mpr hle_sub
  rw [exists_huqComm_of_regularEpi hC q X Y, ← hMX, ← hMY, ← NormalSubobject.toSubobject_bot Q]
    at hbot
  exact (huqComm_eq_bot_iff hC M_X.toSubobject M_Y.toSubobject).mp
    (NormalSubobject.toSubobject.injective hbot)

/-- In **every** semi-abelian category `C`, for any effective equivalence relation `R : EffEqRel A`,
the normalization of `[R, ⊤]_Smith` coincides with the Huq commutator `[I_R, ⊤]`. -/
theorem normalization_smithComm_top_right [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasTerminal C] (hC : IsSemiAbelian C) {A : C} (R : EffEqRel A) :
    effEqRelOrderIsoNormalSubobject hC.isHomological A (smithComm hC R ⊤) =
      huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject ⊤ := by
  have : Regular C := hC.regular; have : HasZeroObject C := hC.hasZeroObject
  refine le_antisymm ?_ ?_
  · obtain ⟨Q, q, _, hqN⟩ := hC.isHomological.exists_regularEpi_ofKernel
      (huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject ⊤)
    obtain ⟨M_R, hMR⟩ := Subobject.exists_normal_of_regularEpi hC q
      (effEqRelOrderIsoNormalSubobject hC.isHomological A R)
    have hMT : (⊤ : NormalSubobject Q).toSubobject = (Subobject.«exists» q).obj
        (effEqRelOrderIsoNormalSubobject hC.isHomological A (⊤ : EffEqRel A)).toSubobject := by
      rw [normalization_top hC.isHomological A, NormalSubobject.toSubobject_top,
        NormalSubobject.toSubobject_top, Subobject.exists_top_of_regularEpi q]
    have hcoop := huqCooperate_quot_of_huqComm_le_ofKernel hC
      (by rw [hqN, normalization_top hC.isHomological A, NormalSubobject.toSubobject_top])
      M_R ⊤ hMR hMT
    have hcoop_id : HuqCooperate M_R.toSubobject.arrow (𝟙 Q) := by
      rw [NormalSubobject.toSubobject_top] at hcoop
      have h' := hcoop.comp_left (𝟙 _) (inv (⊤ : Subobject Q).arrow)
      rwa [id_comp, IsIso.inv_hom_id] at h'
    have hcent : ((effEqRelOrderIsoNormalSubobject hC.isHomological Q).symm M_R).SmithCentralize
        ((effEqRelOrderIsoNormalSubobject hC.isHomological Q).symm ⊤) := by
      rw [(effEqRelOrderIsoNormalSubobject hC.isHomological Q).symm.map_top,
        EffEqRel.smithCentralize_top_right_iff hC, OrderIso.apply_symm_apply]; exact hcoop_id
    have hle := smithComm_le_ofKernelPair_of_quot_smithCentralize hC R ⊤ q M_R ⊤ hMR hMT hcent
    rw [← hqN, ← normalization_ofKernelPair hC.isHomological q]
    exact (effEqRelOrderIsoNormalSubobject hC.isHomological A).monotone hle
  · simpa only [normalization_top hC.isHomological A, NormalSubobject.toSubobject_top] using
      huqComm_le_normalization_smithComm hC R ⊤

/-- Symmetric form: in **every** semi-abelian category `C`, the normalization of `[⊤, S]_Smith`
coincides with `[⊤, I_S]`. -/
theorem normalization_smithComm_top_left [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasTerminal C] (hC : IsSemiAbelian C) {A : C} (S : EffEqRel A) :
    effEqRelOrderIsoNormalSubobject hC.isHomological A (smithComm hC ⊤ S) =
      huqComm hC ⊤ (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject := by
  rw [smithComm_symm, normalization_smithComm_top_right, huqComm_symm]

/-- In every semi-abelian category `C`, for any regular epimorphism `f : A ⟶ B`, the normalization
of `[Eq(f), ⊤]_Smith` is `[ker(f), ⊤]`. -/
theorem normalization_smithComm_ofKernelPair_top [HasZeroMorphisms C] [Regular C]
    (hC : IsSemiAbelian C) {A B : C} (f : A ⟶ B) [IsRegularEpi f] :
    effEqRelOrderIsoNormalSubobject hC.isHomological A (smithComm hC (EffEqRel.ofKernelPair f) ⊤) =
      huqComm hC (kernelSubobject f) ⊤ := by
  rw [normalization_smithComm_top_right, normalization_ofKernelPair hC.isHomological f,
    NormalSubobject.toSubobject_ofKernel]

/-- In every semi-abelian category `C`, the normalization of `[⊤, ⊤]_Smith` (`[∇_A, ∇_A]_Smith`) is
`[⊤, ⊤]` (`[A, A]`). -/
theorem normalization_smithComm_top_top [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasTerminal C] (hC : IsSemiAbelian C) (A : C) :
    effEqRelOrderIsoNormalSubobject hC.isHomological A (smithComm hC ⊤ ⊤) = huqComm hC ⊤ ⊤ := by
  rw [normalization_smithComm_top_right, normalization_top hC.isHomological A,
    NormalSubobject.toSubobject_top]

/-- In **every** semi-abelian category `C`, for all `A : C` and `k : ℕ`, the normalization of the
`k`-th iterated Smith--Pedicchio commutator `iterSmithComm hC A k` (`∇_A^{[k]}`) coincides as a
subobject of `A` with the `k`-th iterated Huq commutator `iterHuqComm hC ⊤ k ⊤` (`γ^k_A(A)(A)`). -/
theorem normalization_iterSmithComm [HasZeroMorphisms C] (hC : IsSemiAbelian C) (A : C) (k : ℕ) :
    (effEqRelOrderIsoNormalSubobject hC.isHomological A (iterSmithComm hC A k)).toSubobject =
      iterHuqComm hC ⊤ k ⊤ := by
  have : Regular C := hC.regular
  induction k with
  | zero => rw [iterSmithComm_zero, normalization_top hC.isHomological A,
      NormalSubobject.toSubobject_top, iterHuqComm_zero]
  | succ k ih => rw [iterSmithComm_succ, normalization_smithComm_top_left, ih, iterHuqComm_succ]

/-- In every semi-abelian category `C`, a regular epimorphism `q : A ⟶ Q` has kernel pair equal to
`iterSmithComm hC A k` (`∇_A^{[k]}`) if and only if its kernel subobject equals
`iterHuqComm hC ⊤ k ⊤` (`γ^k_A(A)(A)`). -/
theorem ofKernelPair_eq_iterSmithComm_iff [HasZeroMorphisms C] [Regular C] (hC : IsSemiAbelian C)
    {A Q : C} (q : A ⟶ Q) [IsRegularEpi q] (k : ℕ) :
    EffEqRel.ofKernelPair q = iterSmithComm hC A k ↔
      kernelSubobject q = iterHuqComm hC ⊤ k ⊤ := by
  rw [← (effEqRelOrderIsoNormalSubobject hC.isHomological A).injective.eq_iff,
    ← NormalSubobject.toSubobject.injective.eq_iff,
    normalization_ofKernelPair hC.isHomological q, NormalSubobject.toSubobject_ofKernel,
    normalization_iterSmithComm hC A k]

end IndiscreteRelation

/-! ### The Smith is Huq (`SmithIsHuq`) condition and Ursini--Huq normalization identity -/

section SmithIsHuqCondition
variable {C : Type u} [Category.{v} C]

/-- A semi-abelian category `C` satisfies the **Smith is Huq** (`(SH)`) condition if for every
object `A : C` and every pair of effective equivalence relations `R, S : EffEqRel A`, `R` and `S`
centralize each other in the sense of Smith if and only if their normalizations cooperate in the
sense of Huq. -/
def SmithIsHuq [HasZeroMorphisms C] (hC : IsSemiAbelian C) : Prop :=
  ∀ ⦃A : C⦄ (R S : EffEqRel A),
    have := hC.regular
    R.SmithCentralize S ↔
      HuqCooperate
        (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject.arrow
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject.arrow

/-- Definitional unfolding of `CategoryTheory.SmithIsHuq`. -/
lemma smithIsHuq_def [HasZeroMorphisms C] (hC : IsSemiAbelian C) :
    SmithIsHuq hC =
      ∀ ⦃A : C⦄ (R S : EffEqRel A),
        have := hC.regular
        R.SmithCentralize S ↔
          HuqCooperate
            (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject.arrow
            (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject.arrow := rfl

/-- Definitional characterization of `CategoryTheory.SmithIsHuq`. -/
@[simp, grind =]
lemma smithIsHuq_iff [HasZeroMorphisms C] (hC : IsSemiAbelian C) :
    SmithIsHuq hC ↔
      ∀ ⦃A : C⦄ (R S : EffEqRel A),
        have := hC.regular
        R.SmithCentralize S ↔
          HuqCooperate
            (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject.arrow
            (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject.arrow := Iff.rfl

/-- Characterization of `CategoryTheory.SmithIsHuq` under ambient `[HasBinaryProducts C]`. -/
@[grind =]
lemma smithIsHuq_iff_huqCooperate [HasZeroMorphisms C] [HasBinaryProducts C]
    (hC : IsSemiAbelian C) :
    SmithIsHuq hC ↔
      ∀ ⦃A : C⦄ (R S : EffEqRel A),
        R.SmithCentralize S ↔
          HuqCooperate
            (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject.arrow
            (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject.arrow := Iff.rfl

namespace SmithIsHuq
variable [HasZeroMorphisms C] {hC : IsSemiAbelian C}

/-- Under `SmithIsHuq hC`, Smith centralization of `R` and `S` is equivalent to Huq cooperation of
their normalizations. -/
theorem smithCentralize_iff_huqCooperate [HasBinaryProducts C] (hSH : SmithIsHuq hC)
    {A : C} (R S : EffEqRel A) :
    R.SmithCentralize S ↔
      HuqCooperate
        (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject.arrow
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject.arrow :=
  (smithIsHuq_iff_huqCooperate hC).mp hSH R S

/-- Under `SmithIsHuq hC`, `[R, S]_Smith = ⊥` holds if and only if `[I_R, I_S] = ⊥`. -/
theorem smithComm_eq_bot_iff_huqComm_eq_bot [HasZeroObject C] (hSH : SmithIsHuq hC)
    {A : C} (R S : EffEqRel A) :
    smithComm hC R S = ⊥ ↔
      huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject = ⊥ := by
  have : Regular C := hC.regular
  rw [smithComm_eq_bot_iff, hSH.smithCentralize_iff_huqCooperate, huqComm_eq_bot_iff]

/-- **Martins-Ferreira--Van der Linden / Mantovani--Metere Normalization Theorem**: under
`SmithIsHuq hC`, for every object `A : C` and all `R, S : EffEqRel A`, the normalization of
`[R, S]_Smith` coincides with the Huq commutator `[I_R, I_S]`. -/
theorem normalization_smithComm (hSH : SmithIsHuq hC) {A : C} (R S : EffEqRel A) :
    effEqRelOrderIsoNormalSubobject hC.isHomological A (smithComm hC R S) =
      huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject := by
  have : Regular C := hC.regular; have : HasZeroObject C := hC.hasZeroObject
  refine le_antisymm ?_ (huqComm_le_normalization_smithComm hC R S)
  obtain ⟨Q, q, _, hqN⟩ := hC.isHomological.exists_regularEpi_ofKernel
    (huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject
      (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject)
  obtain ⟨M_R, hMR⟩ := Subobject.exists_normal_of_regularEpi hC q
    (effEqRelOrderIsoNormalSubobject hC.isHomological A R)
  obtain ⟨M_S, hMS⟩ := Subobject.exists_normal_of_regularEpi hC q
    (effEqRelOrderIsoNormalSubobject hC.isHomological A S)
  have hcoop := huqCooperate_quot_of_huqComm_le_ofKernel hC hqN.ge M_R M_S hMR hMS
  have hcent : ((effEqRelOrderIsoNormalSubobject hC.isHomological Q).symm M_R).SmithCentralize
      ((effEqRelOrderIsoNormalSubobject hC.isHomological Q).symm M_S) := by
    rw [hSH.smithCentralize_iff_huqCooperate, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact hcoop
  have hle := smithComm_le_ofKernelPair_of_quot_smithCentralize hC R S q M_R M_S hMR hMS hcent
  rw [← hqN, ← normalization_ofKernelPair hC.isHomological q]
  exact (effEqRelOrderIsoNormalSubobject hC.isHomological A).monotone hle

/-- Under `SmithIsHuq hC`, for any regular epimorphism `f : A ⟶ B` and any `S : EffEqRel A`,
`Eq(f)` and `S` centralize each other if and only if `[ker(f), I_S] = ⊥`. -/
theorem smithCentralize_ofKernelPair_iff [HasZeroObject C] [Regular C] (hSH : SmithIsHuq hC)
    {A B : C} (f : A ⟶ B) [IsRegularEpi f] (S : EffEqRel A) :
    (EffEqRel.ofKernelPair f).SmithCentralize S ↔
      huqComm hC (kernelSubobject f)
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject = ⊥ := by
  rw [← smithComm_eq_bot_iff hC, hSH.smithComm_eq_bot_iff_huqComm_eq_bot,
    normalization_ofKernelPair hC.isHomological f, NormalSubobject.toSubobject_ofKernel]

/-- Under `SmithIsHuq hC`, for any regular epimorphism `f : A ⟶ B` and `S : EffEqRel A`,
`[Eq(f), S]_Smith = ⊥` if and only if `[ker(f), I_S] = ⊥`. -/
theorem smithComm_ofKernelPair_eq_bot_iff [HasZeroObject C] [Regular C] (hSH : SmithIsHuq hC)
    {A B : C} (f : A ⟶ B) [IsRegularEpi f] (S : EffEqRel A) :
    smithComm hC (EffEqRel.ofKernelPair f) S = ⊥ ↔
      huqComm hC (kernelSubobject f)
        (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject = ⊥ := by
  rw [smithComm_eq_bot_iff, hSH.smithCentralize_ofKernelPair_iff]

/-- Under `SmithIsHuq hC`, for any regular epimorphism `f : A ⟶ B` and `k : ℕ`, `Eq(f)` and
`iterSmithComm hC A k` (`∇_A^{[k]}`) centralize each other iff `[ker(f), γ^k_A(⊤)(⊤)] = ⊥`. -/
theorem smithCentralize_ofKernelPair_iterSmithComm_iff [HasZeroObject C] [Regular C]
    (hSH : SmithIsHuq hC) {A B : C} (f : A ⟶ B) [IsRegularEpi f] (k : ℕ) :
    (EffEqRel.ofKernelPair f).SmithCentralize (iterSmithComm hC A k) ↔
      huqComm hC (kernelSubobject f) (iterHuqComm hC ⊤ k ⊤) = ⊥ := by
  rw [hSH.smithCentralize_ofKernelPair_iff, normalization_iterSmithComm]

/-- Under `SmithIsHuq hC`, for any regular epimorphism `f : A ⟶ B` and `k : ℕ`,
`[Eq(f), ∇_A^{[k]}]_Smith = ⊥` if and only if `[ker(f), γ^k_A(⊤)(⊤)] = ⊥`. -/
theorem smithComm_ofKernelPair_iterSmithComm_eq_bot_iff [HasZeroObject C] [Regular C]
    (hSH : SmithIsHuq hC) {A B : C} (f : A ⟶ B) [IsRegularEpi f] (k : ℕ) :
    smithComm hC (EffEqRel.ofKernelPair f) (iterSmithComm hC A k) = ⊥ ↔
      huqComm hC (kernelSubobject f) (iterHuqComm hC ⊤ k ⊤) = ⊥ := by
  rw [smithComm_eq_bot_iff, hSH.smithCentralize_ofKernelPair_iterSmithComm_iff]

end SmithIsHuq

/-- Equivalent commutator formulation of `SmithIsHuq`: `[R, S]_Smith = ⊥ ↔ [I_R, I_S] = ⊥` for all
`A : C` and `R, S : EffEqRel A`. -/
theorem smithIsHuq_iff_smithComm_eq_bot [HasZeroMorphisms C] [HasZeroObject C]
    (hC : IsSemiAbelian C) :
    SmithIsHuq hC ↔
      ∀ ⦃A : C⦄ (R S : EffEqRel A),
        smithComm hC R S = ⊥ ↔
          huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject
            (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject = ⊥ := by
  have : Regular C := hC.regular; rw [smithIsHuq_iff_huqCooperate]
  exact forall_congr' fun A ↦ forall₂_congr fun R S ↦ by
    rw [← smithComm_eq_bot_iff hC R S, huqComm_eq_bot_iff]

/-- Equivalent normalization formulation of `SmithIsHuq`: `(SH)` holds if and only if
`I_{[R, S]_Smith} = [I_R, I_S]` for all `A : C` and `R, S : EffEqRel A`. -/
theorem smithIsHuq_iff_normalization_smithComm_eq_huqComm [HasZeroMorphisms C]
    (hC : IsSemiAbelian C) :
    SmithIsHuq hC ↔
      ∀ ⦃A : C⦄ (R S : EffEqRel A),
        effEqRelOrderIsoNormalSubobject hC.isHomological A (smithComm hC R S) =
          huqComm hC (effEqRelOrderIsoNormalSubobject hC.isHomological A R).toSubobject
            (effEqRelOrderIsoNormalSubobject hC.isHomological A S).toSubobject := by
  have : HasZeroObject C := hC.hasZeroObject
  refine ⟨fun hSH _ R S ↦ hSH.normalization_smithComm R S, fun h ↦ ?_⟩
  rw [smithIsHuq_iff_smithComm_eq_bot]; intro A R S
  rw [← h R S, ← normalization_bot hC.isHomological A]
  exact (effEqRelOrderIsoNormalSubobject hC.isHomological A).injective.eq_iff.symm

end SmithIsHuqCondition

/-! ### Algebraic coherence implies Smith is Huq (Cigoli--Gray--Van der Linden) -/

section AlgebraicallyCoherentSmithIsHuq
variable {C : Type u} [Category.{v} C]

/-- **Cigoli--Gray--Van der Linden Theorem**: every algebraically coherent
semi-abelian category satisfies the `SmithIsHuq` condition `(SH)`. -/
theorem IsAlgebraicallyCoherent.smithIsHuq [HasZeroMorphisms C] [HasFiniteLimits C]
    (hSemi : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C) :
    SmithIsHuq hSemi := by
  have : Regular C := hSemi.regular; have : HasBinaryCoproducts C := hSemi.hasBinaryCoproducts
  have : HasZeroObject C := hSemi.hasZeroObject; have hP : IsProtomodular C := hSemi.isProtomodular
  rw [smithIsHuq_iff_huqCooperate]; intro A R S
  refine ⟨fun h ↦ h.huqCooperate_normalization hSemi.isHomological, fun hcoop_norm ↦ ?_⟩
  induction R, S using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  have hcoop₁ : HuqCooperate (kernel.ι r₁ ≫ r₂) (kernel.ι s₁ ≫ s₂) := by
    have hiff := huqCooperate_normalization_arrow_iff hSemi.isHomological r₁ r₂ hr s₁ s₂ hs (𝟙 A)
    rw [comp_id, comp_id, comp_id, comp_id] at hiff; exact hiff.mp hcoop_norm
  obtain ⟨σR, hσR₁, hσR₂⟩ := hr.isInternalEqRel.symm
  let sKR : kernel r₂ ⟶ kernel r₁ :=
    kernel.lift r₁ (kernel.ι r₂ ≫ σR) (by rw [assoc, hσR₁, kernel.condition])
  have hcoop₂ : HuqCooperate (kernel.ι r₂ ≫ r₁) (kernel.ι s₁ ≫ s₂) := by
    have h' := hcoop₁.comp_left sKR (𝟙 (kernel s₁))
    rwa [← assoc, kernel.lift_ι, assoc, hσR₂, id_comp] at h'
  rw [huqCooperate_iff] at hcoop₂; obtain ⟨φ, hφ₁, hφ₂⟩ := hcoop₂
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.isInternalEqRel.refl
  obtain ⟨δS, hδS₁, hδS₂⟩ := hs.isInternalEqRel.refl
  let PR : PtCat A := ⟨_, r₂, δR, hδR₂⟩; let PS : PtCat A := ⟨_, s₁, δS, hδS₁⟩
  let PRS : PtCat A := ⟨pullback r₂ s₁, pullback.fst r₂ s₁ ≫ r₂,
    pullback.lift δR δS (hδR₂.trans hδS₁.symm), by rw [pullback.lift_fst_assoc, hδR₂]⟩
  let i₁ : PR ⟶ PRS :=
    { hom := pullback.lift (𝟙 _) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id])
      w_p := by dsimp [PR, PRS]; rw [pullback.lift_fst_assoc, id_comp]
      w_s := pullback.hom_ext (by dsimp [PR, PRS]; simp only [assoc, pullback.lift_fst, comp_id])
        (by dsimp [PR, PRS]; simp only [assoc, pullback.lift_snd, reassoc_of% hδR₂]) }
  let i₂ : PS ⟶ PRS :=
    { hom := pullback.lift (s₁ ≫ δR) (𝟙 _) (by rw [assoc, hδR₂, comp_id, id_comp])
      w_p := by dsimp [PS, PRS]; rw [pullback.lift_fst_assoc, assoc, hδR₂, comp_id]
      w_s := pullback.hom_ext
        (by dsimp [PS, PRS]; simp only [assoc, pullback.lift_fst, reassoc_of% hδS₁])
        (by dsimp [PS, PRS]; simp only [assoc, pullback.lift_snd, comp_id]) }
  let Zpt : PtCat A := ⟨PRS.obj ⨯ A, prod.fst ≫ PRS.p, prod.lift PRS.s (𝟙 A),
    by rw [prod.lift_fst_assoc, PRS.sec]⟩
  let u₁ : PR ⟶ Zpt := ⟨prod.lift i₁.hom r₁, by dsimp [Zpt]; rw [prod.lift_fst_assoc, i₁.w_p],
    prod.hom_ext (by dsimp [PR, Zpt]; rw [assoc, prod.lift_fst, i₁.w_s, prod.lift_fst])
      (by dsimp [PR, Zpt]; rw [assoc, prod.lift_snd, hδR₁, prod.lift_snd])⟩
  let u₂ : PS ⟶ Zpt := ⟨prod.lift i₂.hom s₂, by dsimp [Zpt]; rw [prod.lift_fst_assoc, i₂.w_p],
    prod.hom_ext (by dsimp [PS, Zpt]; rw [assoc, prod.lift_fst, i₂.w_s, prod.lift_fst])
      (by dsimp [PS, Zpt]; rw [assoc, prod.lift_snd, hδS₂, prod.lift_snd])⟩
  let fac := Regular.strongEpiMonoFactorisation (coprod.desc u₁.hom u₂.hom)
  have : Mono fac.m := fac.m_mono
  have hsec_eq : δR ≫ coprod.inl ≫ fac.e = δS ≫ coprod.inr ≫ fac.e := (cancel_mono fac.m).mp
    (by rw [assoc, assoc, fac.fac, coprod.inl_desc, u₁.w_s, assoc, assoc, fac.fac, coprod.inr_desc,
          u₂.w_s])
  let M : PtCat A := ⟨fac.I, fac.m ≫ Zpt.p, δR ≫ coprod.inl ≫ fac.e,
    by rw [assoc, assoc, ← assoc fac.e, fac.fac, coprod.inl_desc_assoc, u₁.w_p, PR.sec]⟩
  let e₁ : PR ⟶ M := ⟨coprod.inl ≫ fac.e,
    by dsimp [M]; rw [assoc, ← assoc fac.e, fac.fac, coprod.inl_desc_assoc, u₁.w_p], rfl⟩
  let e₂ : PS ⟶ M := ⟨coprod.inr ≫ fac.e,
    by dsimp [M]; rw [assoc, ← assoc fac.e, fac.fac, coprod.inr_desc_assoc, u₂.w_p], hsec_eq.symm⟩
  have hJSE_M : IsJointlyStronglyEpi e₁ e₂ := by
    rw [isJointlyStronglyEpi_iff]; intro N n _ ⟨a, ha⟩ ⟨b, hb⟩
    have : Mono n.hom := (PtCat.mono_iff_mono_hom n).mp inferInstance
    have hsq : CommSq (coprod.desc a.hom b.hom) fac.e n.hom (𝟙 fac.I) := ⟨coprod.hom_ext
      (by rw [coprod.inl_desc_assoc, comp_id]; exact congrArg PtCat.Hom.hom ha)
      (by rw [coprod.inr_desc_assoc, comp_id]; exact congrArg PtCat.Hom.hom hb)⟩
    have : IsIso n.hom := ⟨⟨hsq.lift,
      (cancel_mono n.hom).mp (by rw [assoc, hsq.fac_right, comp_id, id_comp]), hsq.fac_right⟩⟩
    exact PtCat.isIso_of_isIso_hom n
  let π₁ : M ⟶ PRS := ⟨fac.m ≫ prod.fst, assoc fac.m prod.fst PRS.p, by
    dsimp [M]; rw [assoc, assoc, ← assoc fac.e, fac.fac, coprod.inl_desc_assoc,
      show u₁.hom ≫ prod.fst = i₁.hom from prod.lift_fst _ _, i₁.w_s]⟩
  let π₂ : fac.I ⟶ A := fac.m ≫ prod.snd
  have he₁_π₁ : e₁ ≫ π₁ = i₁ := PtCat.hom_ext (by
    change (coprod.inl ≫ fac.e) ≫ fac.m ≫ prod.fst = i₁.hom
    rw [assoc, ← assoc fac.e, fac.fac, coprod.inl_desc_assoc]; exact prod.lift_fst _ _)
  have he₂_π₁ : e₂ ≫ π₁ = i₂ := PtCat.hom_ext (by
    change (coprod.inr ≫ fac.e) ≫ fac.m ≫ prod.fst = i₂.hom
    rw [assoc, ← assoc fac.e, fac.fac, coprod.inr_desc_assoc]; exact prod.lift_fst _ _)
  have he₁_π₂ : e₁.hom ≫ π₂ = r₁ := by
    dsimp [e₁, π₂]; rw [assoc, ← assoc fac.e, fac.fac, coprod.inl_desc_assoc]
    exact prod.lift_snd _ _
  have he₂_π₂ : e₂.hom ≫ π₂ = s₂ := by
    dsimp [e₂, π₂]; rw [assoc, ← assoc fac.e, fac.fac, coprod.inr_desc_assoc]
    exact prod.lift_snd _ _
  let j₁ : kernel r₂ ⟶ kernel M.p :=
    kernel.lift M.p (kernel.ι r₂ ≫ e₁.hom) (by rw [assoc, e₁.w_p]; exact kernel.condition r₂)
  let j₂ : kernel s₁ ⟶ kernel M.p :=
    kernel.lift M.p (kernel.ι s₁ ≫ e₂.hom) (by rw [assoc, e₂.w_p]; exact kernel.condition s₁)
  have hJSE_K : IsJointlyStronglyEpi j₁ j₂ :=
    hCoh.kerFunctor_preserves_jointlyStronglyEpi A e₁ e₂ hJSE_M
  let eKRS : kernel PRS.p ≅ kernel r₂ ⨯ kernel s₁ :=
    { hom := prod.lift
        (kernel.lift r₂ (kernel.ι PRS.p ≫ pullback.fst r₂ s₁)
          (by dsimp [PRS]; rw [assoc]; exact kernel.condition PRS.p))
        (kernel.lift s₁ (kernel.ι PRS.p ≫ pullback.snd r₂ s₁)
          (by dsimp [PRS]; rw [assoc, ← pullback.condition]; exact kernel.condition PRS.p))
      inv := kernel.lift PRS.p
        (pullback.lift (prod.fst ≫ kernel.ι r₂) (prod.snd ≫ kernel.ι s₁)
          (by rw [assoc, kernel.condition, comp_zero, assoc, kernel.condition, comp_zero]))
        (by dsimp [PRS]; rw [pullback.lift_fst_assoc, assoc, kernel.condition, comp_zero])
      hom_inv_id := (cancel_mono (kernel.ι PRS.p)).mp <| pullback.hom_ext
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_fst, prod.lift_fst_assoc,
              kernel.lift_ι, id_comp])
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_snd, prod.lift_snd_assoc,
              kernel.lift_ι, id_comp])
      inv_hom_id := prod.hom_ext
        ((cancel_mono (kernel.ι r₂)).mp <| by rw [assoc, assoc, prod.lift_fst_assoc, kernel.lift_ι,
          kernel.lift_ι_assoc, pullback.lift_fst, id_comp])
        ((cancel_mono (kernel.ι s₁)).mp <| by rw [assoc, assoc, prod.lift_snd_assoc, kernel.lift_ι,
          kernel.lift_ι_assoc, pullback.lift_snd, id_comp]) }
  let fM : kernel M.p ⟶ kernel PRS.p :=
    kernel.lift PRS.p (kernel.ι M.p ≫ π₁.hom) (by rw [assoc, π₁.w_p, kernel.condition])
  let k₁ : kernel M.p ⟶ kernel r₂ ⨯ kernel s₁ := fM ≫ eKRS.hom
  let k₂ : kernel M.p ⟶ A := kernel.ι M.p ≫ π₂
  have hj₁_fM : j₁ ≫ fM =
      kernel.lift PRS.p (kernel.ι r₂ ≫ i₁.hom) (by rw [assoc, i₁.w_p]; exact kernel.condition r₂) :=
    (cancel_mono (kernel.ι PRS.p)).mp (by
      dsimp [j₁, fM]; rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, kernel.lift_ι, ← he₁_π₁, assoc]
      rfl)
  have hj₂_fM : j₂ ≫ fM =
      kernel.lift PRS.p (kernel.ι s₁ ≫ i₂.hom) (by rw [assoc, i₂.w_p]; exact kernel.condition s₁) :=
    (cancel_mono (kernel.ι PRS.p)).mp (by
      dsimp [j₂, fM]; rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, kernel.lift_ι, ← he₂_π₁, assoc]
      rfl)
  have hk₁_e₁ : j₁ ≫ k₁ = prod.lift (𝟙 (kernel r₂)) 0 := by
    dsimp [k₁]; rw [← assoc, hj₁_fM]
    refine prod.hom_ext ((cancel_mono (kernel.ι r₂)).mp ?_) ((cancel_mono (kernel.ι s₁)).mp ?_)
    · dsimp [eKRS, i₁]; rw [assoc, assoc, prod.lift_fst_assoc, kernel.lift_ι, kernel.lift_ι_assoc,
        assoc, pullback.lift_fst, comp_id, prod.lift_fst, id_comp]
    · dsimp [eKRS, i₁]; rw [assoc, assoc, prod.lift_snd_assoc, kernel.lift_ι, kernel.lift_ι_assoc,
        assoc, pullback.lift_snd, ← assoc, kernel.condition, zero_comp, prod.lift_snd, zero_comp]
  have hk₁_e₂ : j₂ ≫ k₁ = prod.lift 0 (𝟙 (kernel s₁)) := by
    dsimp [k₁]; rw [← assoc, hj₂_fM]
    refine prod.hom_ext ((cancel_mono (kernel.ι r₂)).mp ?_) ((cancel_mono (kernel.ι s₁)).mp ?_)
    · dsimp [eKRS, i₂]; rw [assoc, assoc, prod.lift_fst_assoc, kernel.lift_ι, kernel.lift_ι_assoc,
        assoc, pullback.lift_fst, ← assoc, kernel.condition, zero_comp, prod.lift_fst, zero_comp]
    · dsimp [eKRS, i₂]; rw [assoc, assoc, prod.lift_snd_assoc, kernel.lift_ι, kernel.lift_ι_assoc,
        assoc, pullback.lift_snd, comp_id, prod.lift_snd, id_comp]
  have hk₂_e₁ : j₁ ≫ k₂ = kernel.ι r₂ ≫ r₁ := by
    dsimp [j₁, k₂]; rw [← assoc, kernel.lift_ι, assoc, he₁_π₂]
  have hk₂_e₂ : j₂ ≫ k₂ = kernel.ι s₁ ≫ s₂ := by
    dsimp [j₂, k₂]; rw [← assoc, kernel.lift_ι, assoc, he₂_π₂]
  have hk₁φ : k₁ ≫ φ = k₂ := hJSE_K.hom_ext
    (by rw [← assoc, hk₁_e₁, hφ₁, hk₂_e₁]) (by rw [← assoc, hk₁_e₂, hφ₂, hk₂_e₂])
  have : Mono k₁ := ⟨fun a b hab ↦ by
    have hab₂ : a ≫ k₂ = b ≫ k₂ := by rw [← hk₁φ, ← assoc, hab, assoc]
    have hab₁ : a ≫ kernel.ι M.p ≫ π₁.hom = b ≫ kernel.ι M.p ≫ π₁.hom := by
      have hι : kernel.ι M.p ≫ π₁.hom = k₁ ≫ eKRS.inv ≫ kernel.ι PRS.p := by
        dsimp [k₁, fM]; rw [assoc, eKRS.hom_inv_id_assoc, kernel.lift_ι]
      rw [hι, ← assoc, hab, assoc]
    have hfac_m : fac.m = prod.lift π₁.hom π₂ := prod.hom_ext (by simp [π₁]) (by simp [π₂])
    have hab_m : (a ≫ kernel.ι M.p) ≫ fac.m = (b ≫ kernel.ι M.p) ≫ fac.m := by
      rw [hfac_m]; exact prod.hom_ext (by simpa only [assoc, prod.lift_fst] using hab₁)
        (by simpa only [assoc, prod.lift_snd] using hab₂)
    exact (cancel_mono (kernel.ι M.p)).mp ((cancel_mono fac.m).mp hab_m)⟩
  have hctp : coprod.desc j₁ j₂ ≫ k₁ = coprodToProd (kernel r₂) (kernel s₁) := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, hk₁_e₁, inl_coprodToProd])
    (by rw [coprod.inr_desc_assoc, hk₁_e₂, inr_coprodToProd])
  have : IsRegularEpi (coprodToProd (kernel r₂) (kernel s₁)) :=
    isRegularEpi_coprodToProd hP (kernel r₂) (kernel s₁)
  have : StrongEpi (coprod.desc j₁ j₂ ≫ k₁) := by rw [hctp]; infer_instance
  have : StrongEpi k₁ := strongEpi_of_strongEpi (coprod.desc j₁ j₂) k₁
  have : IsIso k₁ := isIso_of_mono_of_strongEpi k₁
  have : IsIso fM := by
    have heq : fM = k₁ ≫ eKRS.inv := by dsimp [k₁]; rw [assoc, eKRS.hom_inv_id, comp_id]
    rw [heq]; exact IsIso.comp_isIso' ‹IsIso k₁› (Iso.isIso_inv eKRS)
  have : IsIso ((PtCat.kerFunctor A).map π₁) := ‹IsIso fM›
  have : (PtCat.kerFunctor A).ReflectsIsomorphisms := hP.kerFunctor_reflectsIsomorphisms A
  have : IsIso π₁ := isIso_of_reflects_iso π₁ (PtCat.kerFunctor A)
  have : IsIso π₁.hom := (PtCat.isIso_iff_isIso_hom π₁).mp inferInstance
  rw [EffEqRel.smithCentralize_mk_iff, smithCentralize_iff_hasSmithConnector
    hP.isBournProtomodular hr.isInternalEqRel hs.isInternalEqRel, hasSmithConnector_iff]
  refine ⟨inv π₁.hom ≫ π₂, (isSmithConnector_iff _ _ _ _ _).mpr
    ⟨δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, ?_, ?_⟩⟩
  · have hi₁ : i₁.hom = e₁.hom ≫ π₁.hom := congrArg PtCat.Hom.hom he₁_π₁.symm
    change i₁.hom ≫ inv π₁.hom ≫ π₂ = r₁; rw [hi₁, assoc, IsIso.hom_inv_id_assoc, he₁_π₂]
  · have hi₂ : i₂.hom = e₂.hom ≫ π₁.hom := congrArg PtCat.Hom.hom he₂_π₁.symm
    change i₂.hom ≫ inv π₁.hom ≫ π₂ = s₂; rw [hi₂, assoc, IsIso.hom_inv_id_assoc, he₂_π₂]

/-- In any algebraically coherent semi-abelian category `C`, the normalization of `[R, S]_Smith`
equals the Huq commutator `[I_R, I_S]` for all `A : C` and `R, S : EffEqRel A`. -/
theorem IsAlgebraicallyCoherent.normalization_smithComm [HasZeroMorphisms C] [HasFiniteLimits C]
    (hSemi : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C) {A : C} (R S : EffEqRel A) :
    effEqRelOrderIsoNormalSubobject hSemi.isHomological A (smithComm hSemi R S) =
      huqComm hSemi (effEqRelOrderIsoNormalSubobject hSemi.isHomological A R).toSubobject
        (effEqRelOrderIsoNormalSubobject hSemi.isHomological A S).toSubobject :=
  (hCoh.smithIsHuq hSemi).normalization_smithComm R S

end AlgebraicallyCoherentSmithIsHuq

section ConcreteCategories

/-- Every abelian category satisfies `SmithIsHuq`. -/
theorem smithIsHuq_of_abelian (D : Type u) [Category.{v} D] [Abelian D] :
    SmithIsHuq (isSemiAbelian_of_abelian D) :=
  (isAlgebraicallyCoherent_of_abelian D).smithIsHuq (isSemiAbelian_of_abelian D)

/-- For every ring `R`, `ModuleCat R` satisfies `SmithIsHuq`. -/
theorem _root_.ModuleCat.smithIsHuq (R : Type*) [Ring R] :
    SmithIsHuq (ModuleCat.isSemiAbelian.{u} R) :=
  (ModuleCat.isAlgebraicallyCoherent R).smithIsHuq (ModuleCat.isSemiAbelian R)

/-- For every universe `u`, the non-abelian semi-abelian category `GrpCat.{u}` of groups satisfies
`SmithIsHuq`. -/
theorem _root_.GrpCat.smithIsHuq : SmithIsHuq GrpCat.isSemiAbelian.{u} :=
  GrpCat.isAlgebraicallyCoherent.smithIsHuq GrpCat.isSemiAbelian

/-- Positive `[Nontrivial]` non-vacuity witness: `GrpCat.{0}` is a nontrivial non-abelian
semi-abelian category satisfying `SmithIsHuq`. -/
lemma exists_nontrivial_smithIsHuq :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : Nontrivial C)
      (hC : IsSemiAbelian C),
      SmithIsHuq hC ∧ ∃ (G : C), ¬ IsAbelianObj hC G :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, inferInstance, GrpCat.isSemiAbelian,
    GrpCat.smithIsHuq, GrpCat.of (Equiv.Perm (Fin 3)), not_isAbelianObj_perm_fin_three⟩

end ConcreteCategories

noncomputable section NegativeWitness

private structure TriAlg : Type 1 where
  carrier : Type
  [str : AddCommGroup carrier]
  tri : carrier → carrier → carrier → carrier
  tri_add₁ : ∀ a₁ a₂ b c, tri (a₁ + a₂) b c = tri a₁ b c + tri a₂ b c
  tri_add₂ : ∀ a b₁ b₂ c, tri a (b₁ + b₂) c = tri a b₁ c + tri a b₂ c
  tri_add₃ : ∀ a b c₁ c₂, tri a b (c₁ + c₂) = tri a b c₁ + tri a b c₂
  tri_self : ∀ x, tri x x x = 0

attribute [instance] TriAlg.str

private lemma TriAlg.tri_zero₁ (X : TriAlg) (b c : X.carrier) : X.tri 0 b c = 0 :=
  add_left_cancel (a := X.tri 0 b c) (by rw [← X.tri_add₁, zero_add, add_zero])

private lemma TriAlg.tri_zero₂ (X : TriAlg) (a c : X.carrier) : X.tri a 0 c = 0 :=
  add_left_cancel (a := X.tri a 0 c) (by rw [← X.tri_add₂, zero_add, add_zero])

private lemma TriAlg.tri_zero₃ (X : TriAlg) (a b : X.carrier) : X.tri a b 0 = 0 :=
  add_left_cancel (a := X.tri a b 0) (by rw [← X.tri_add₃, zero_add, add_zero])

private def TriAlg.triHom (X : TriAlg) : X.carrier →+ X.carrier →+ X.carrier →+ X.carrier :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun b ↦ AddMonoidHom.mk' (X.tri a b)
    (X.tri_add₃ a b)) (fun b₁ b₂ ↦ AddMonoidHom.ext fun c ↦ X.tri_add₂ a b₁ b₂ c))
    (fun a₁ a₂ ↦ AddMonoidHom.ext fun b ↦ AddMonoidHom.ext fun c ↦ X.tri_add₁ a₁ a₂ b c)

@[ext]
private structure TriAlg.Hom (X Y : TriAlg) : Type where
  hom : X.carrier →+ Y.carrier
  map_tri : ∀ a b c, hom (X.tri a b c) = Y.tri (hom a) (hom b) (hom c)

private instance : Category.{0} TriAlg where
  Hom := TriAlg.Hom
  id X := ⟨AddMonoidHom.id X.carrier, fun _ _ _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun a b c ↦ (congrArg g.hom (f.map_tri a b c)).trans
    (g.map_tri _ _ _)⟩

@[ext]
private lemma TriAlg.hom_ext {X Y : TriAlg} {f g : X ⟶ Y} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  TriAlg.Hom.ext (AddMonoidHom.ext h)

private lemma TriAlg.congr_hom {X Y : TriAlg} {f g : X ⟶ Y} (h : f = g) (x : X.carrier) :
    f.hom x = g.hom x := congrArg (fun k : TriAlg.Hom X Y ↦ k.hom x) h

private abbrev TriAlg.ofZero (G : Type) [AddCommGroup G] : TriAlg :=
  { carrier := G, tri := fun _ _ _ ↦ 0, tri_add₁ := fun _ _ _ _ ↦ (zero_add 0).symm,
    tri_add₂ := fun _ _ _ _ ↦ (zero_add 0).symm, tri_add₃ := fun _ _ _ _ ↦ (zero_add 0).symm,
    tri_self := fun _ ↦ rfl }

private instance : HasZeroMorphisms TriAlg where
  zero _ Y := ⟨0, fun _ _ _ ↦ (Y.tri_zero₁ 0 0).symm⟩
  zero_comp _ _ _ f := TriAlg.hom_ext fun _ ↦ f.hom.map_zero
  comp_zero _ _ := TriAlg.hom_ext fun _ ↦ rfl

private lemma TriAlg.isZero_punit : IsZero (TriAlg.ofZero PUnit) where
  unique_to Y := ⟨⟨(0 : TriAlg.ofZero PUnit ⟶ Y)⟩,
    fun f ↦ TriAlg.hom_ext fun ⟨⟩ ↦ f.hom.map_zero⟩
  unique_from X := ⟨⟨(0 : X ⟶ TriAlg.ofZero PUnit)⟩,
    fun _ ↦ TriAlg.hom_ext fun _ ↦ Subsingleton.elim _ _⟩

private instance : HasZeroObject TriAlg := ⟨⟨TriAlg.ofZero PUnit, TriAlg.isZero_punit⟩⟩

private def TriAlg.elHom {X : TriAlg} (x : X.carrier) : TriAlg.ofZero ℤ ⟶ X where
  hom := zmultiplesHom X.carrier x
  map_tri a b c := by
    change zmultiplesHom X.carrier x 0 = ((X.triHom (a • x)) (b • x)) (c • x)
    rw [map_zero, map_zsmul, map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, map_zsmul,
      AddMonoidHom.coe_smul, Pi.smul_apply, AddMonoidHom.coe_smul, Pi.smul_apply]
    change (0 : X.carrier) = c • b • a • X.tri x x x
    rw [X.tri_self, smul_zero, smul_zero, smul_zero]

private lemma TriAlg.elHom_zero (X : TriAlg) : TriAlg.elHom (0 : X.carrier) = 0 :=
  TriAlg.hom_ext fun n ↦ zsmul_zero n

private lemma TriAlg.elHom_one {X : TriAlg} (x : X.carrier) : (TriAlg.elHom x).hom (1 : ℤ) = x :=
  one_zsmul x

private lemma TriAlg.elHom_comp {X Y : TriAlg} (x : X.carrier) (f : X ⟶ Y) :
    TriAlg.elHom x ≫ f = TriAlg.elHom (f.hom x) := TriAlg.hom_ext fun n ↦ map_zsmul f.hom n x

private lemma TriAlg.elHom_inj {X : TriAlg} {x y : X.carrier}
    (h : TriAlg.elHom x = TriAlg.elHom y) : x = y :=
  (TriAlg.elHom_one x).symm.trans ((TriAlg.congr_hom h (1 : ℤ)).trans (TriAlg.elHom_one y))

private def TriAlg.prodObj (X Y : TriAlg) : TriAlg :=
  { carrier := X.carrier × Y.carrier, tri := fun a b c ↦ (X.tri a.1 b.1 c.1, Y.tri a.2 b.2 c.2),
    tri_add₁ := fun _ _ _ _ ↦ Prod.ext (X.tri_add₁ _ _ _ _) (Y.tri_add₁ _ _ _ _),
    tri_add₂ := fun _ _ _ _ ↦ Prod.ext (X.tri_add₂ _ _ _ _) (Y.tri_add₂ _ _ _ _),
    tri_add₃ := fun _ _ _ _ ↦ Prod.ext (X.tri_add₃ _ _ _ _) (Y.tri_add₃ _ _ _ _),
    tri_self := fun x ↦ Prod.ext (X.tri_self x.1) (Y.tri_self x.2) }

private instance : HasBinaryProducts TriAlg :=
  let _ : ∀ {X Y : TriAlg}, HasLimit (pair X Y) := fun {X Y} ↦
    ⟨⟨⟨BinaryFan.mk (P := TriAlg.prodObj X Y)
        ⟨AddMonoidHom.fst _ _, fun _ _ _ ↦ rfl⟩ ⟨AddMonoidHom.snd _ _, fun _ _ _ ↦ rfl⟩,
      BinaryFan.IsLimit.mk _
        (fun f g ↦ ⟨f.hom.prod g.hom, fun a b c ↦ Prod.ext (f.map_tri a b c) (g.map_tri a b c)⟩)
        (fun _ _ ↦ TriAlg.hom_ext fun _ ↦ rfl) (fun _ _ ↦ TriAlg.hom_ext fun _ ↦ rfl)
        (fun _ _ _ h₁ h₂ ↦ TriAlg.hom_ext fun z ↦ Prod.ext
          (TriAlg.congr_hom h₁ z) (TriAlg.congr_hom h₂ z))⟩⟩⟩
  hasBinaryProducts_of_hasLimit_pair TriAlg

private def TriAlg.eqObj {X Y : TriAlg} (f g : X ⟶ Y) : TriAlg :=
  { carrier := f.hom.eqLocus g.hom
    tri := fun a b c ↦ ⟨X.tri a.val b.val c.val, by
      change f.hom (X.tri a.val b.val c.val) = g.hom (X.tri a.val b.val c.val)
      rw [f.map_tri, g.map_tri, a.property, b.property, c.property]⟩
    tri_add₁ := fun _ _ _ _ ↦ Subtype.ext (X.tri_add₁ _ _ _ _)
    tri_add₂ := fun _ _ _ _ ↦ Subtype.ext (X.tri_add₂ _ _ _ _)
    tri_add₃ := fun _ _ _ _ ↦ Subtype.ext (X.tri_add₃ _ _ _ _)
    tri_self := fun x ↦ Subtype.ext (X.tri_self x.val) }

private instance : HasEqualizers TriAlg :=
  let _ : ∀ {X Y : TriAlg} {f g : X ⟶ Y}, HasLimit (parallelPair f g) := fun {_ _ f g} ↦
    ⟨⟨⟨Fork.ofι (P := TriAlg.eqObj f g) ⟨(f.hom.eqLocus g.hom).subtype, fun _ _ _ ↦ rfl⟩
        (TriAlg.hom_ext fun x ↦ x.property),
      Fork.IsLimit.mk _
        (fun s ↦ ⟨s.ι.hom.codRestrict (f.hom.eqLocus g.hom) (TriAlg.congr_hom s.condition),
          fun a b c ↦ Subtype.ext (s.ι.map_tri a b c)⟩)
        (fun _ ↦ TriAlg.hom_ext fun _ ↦ rfl)
        (fun _ _ hm ↦ TriAlg.hom_ext fun z ↦ Subtype.ext (TriAlg.congr_hom hm z))⟩⟩⟩
  hasEqualizers_of_hasLimit_parallelPair TriAlg

private instance : HasFiniteProducts TriAlg :=
  let _ : HasTerminal TriAlg := TriAlg.isZero_punit.isTerminal.hasTerminal
  hasFiniteProducts_of_has_binary_and_terminal

private instance : HasFiniteLimits TriAlg := hasFiniteLimits_of_hasEqualizers_and_finite_products

private lemma TriAlg.mono_iff_injective {X Y : TriAlg} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom :=
  ⟨fun _ _ _ hx ↦ TriAlg.elHom_inj <| (cancel_mono f).mp <| by
    rw [TriAlg.elHom_comp, TriAlg.elHom_comp, hx],
   fun hf ↦ ⟨fun _ _ h ↦ TriAlg.hom_ext fun z ↦ hf (TriAlg.congr_hom h z)⟩⟩

private lemma TriAlg.isIso_of_bijective {X Y : TriAlg} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom) : IsIso f := by
  let e := AddEquiv.ofBijective f.hom hf
  have he (y : Y.carrier) : f.hom (e.symm y) = y := e.apply_symm_apply y
  refine ⟨⟨⟨e.symm.toAddMonoidHom, fun a b c ↦ hf.1 ?_⟩,
    TriAlg.hom_ext e.symm_apply_apply, TriAlg.hom_ext e.apply_symm_apply⟩⟩
  change f.hom (e.symm (Y.tri a b c)) = f.hom (X.tri (e.symm a) (e.symm b) (e.symm c))
  rw [he, f.map_tri, he, he, he]

private lemma TriAlg.bijective_of_isIso {X Y : TriAlg} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.hom :=
  ⟨fun x₁ x₂ hx ↦ (TriAlg.congr_hom (IsIso.hom_inv_id f) x₁).symm.trans
    ((congrArg (inv f).hom hx).trans (TriAlg.congr_hom (IsIso.hom_inv_id f) x₂)),
   fun y ↦ ⟨(inv f).hom y, TriAlg.congr_hom (IsIso.inv_hom_id f) y⟩⟩

private lemma TriAlg.exists_ker_lift {K A B : TriAlg} {k : K ⟶ A} {f : A ⟶ B} {w : k ≫ f = 0}
    (hk : IsLimit (KernelFork.ofι k w)) {a : A.carrier} (ha : f.hom a = 0) :
    ∃ x : K.carrier, k.hom x = a := by
  let l := KernelFork.IsLimit.lift' hk (TriAlg.elHom a)
    (by rw [TriAlg.elHom_comp, ha]; exact TriAlg.elHom_zero B)
  exact ⟨l.val.hom (1 : ℤ), (TriAlg.congr_hom l.property (1 : ℤ)).trans (TriAlg.elHom_one a)⟩

private theorem TriAlg.isProtomodular : IsProtomodular TriAlg := by
  refine SplitShortExact.isProtomodular_of_forall_hom fun {S₁ S₂} φ _ _ ↦
    TriAlg.isIso_of_bijective φ.τA ⟨(AddMonoidHom.ker_eq_bot_iff φ.τA.hom).mp
      (eq_bot_iff.mpr fun a (ha : φ.τA.hom a = 0) ↦ ?_), fun y ↦ ?_⟩
  · have h1 : φ.τB.hom (S₁.f.hom a) = 0 := (TriAlg.congr_hom φ.comm_f a).symm.trans
      (by change S₂.f.hom (φ.τA.hom a) = 0; rw [ha, map_zero])
    obtain ⟨x, rfl⟩ := TriAlg.exists_ker_lift S₁.isKernel
      ((TriAlg.bijective_of_isIso φ.τB).1 (h1.trans (map_zero _).symm))
    have hkx : S₂.k.hom (φ.τK.hom x) = 0 := (TriAlg.congr_hom φ.comm_k x).trans ha
    have hτKx : φ.τK.hom x = 0 :=
      (TriAlg.mono_iff_injective S₂.k).mp S₂.mono_k (hkx.trans (map_zero _).symm)
    simp [(TriAlg.bijective_of_isIso φ.τK).1 (hτKx.trans (map_zero _).symm)]
  · let b₁ := (inv φ.τB).hom (S₂.f.hom y)
    have hb₁ : φ.τB.hom b₁ = S₂.f.hom y := TriAlg.congr_hom (IsIso.inv_hom_id φ.τB) (S₂.f.hom y)
    have hy' : S₂.f.hom (y - S₂.s.hom (S₂.f.hom y)) = 0 := by
      rw [map_sub, show S₂.f.hom (S₂.s.hom (S₂.f.hom y)) = S₂.f.hom y from
        TriAlg.congr_hom S₂.sec (S₂.f.hom y), sub_self]
    obtain ⟨x₂, hx₂⟩ := TriAlg.exists_ker_lift S₂.isKernel hy'
    let x₁ := (inv φ.τK).hom x₂
    have hx₁ : φ.τK.hom x₁ = x₂ := TriAlg.congr_hom (IsIso.inv_hom_id φ.τK) x₂
    refine ⟨S₁.k.hom x₁ + S₁.s.hom b₁, ?_⟩
    calc φ.τA.hom (S₁.k.hom x₁ + S₁.s.hom b₁)
      _ = (S₁.k ≫ φ.τA).hom x₁ + (S₁.s ≫ φ.τA).hom b₁ := map_add _ _ _
      _ = S₂.k.hom (φ.τK.hom x₁) + S₂.s.hom (φ.τB.hom b₁) := by rw [← φ.comm_k, ← φ.comm_s]; rfl
      _ = y := by rw [hx₁, hx₂, hb₁, sub_add_cancel]

private inductive CoprodSyn (X Y : Type) : Type
  | inl : X → CoprodSyn X Y | inr : Y → CoprodSyn X Y | zero : CoprodSyn X Y
  | neg : CoprodSyn X Y → CoprodSyn X Y | add : CoprodSyn X Y → CoprodSyn X Y → CoprodSyn X Y
  | tri : CoprodSyn X Y → CoprodSyn X Y → CoprodSyn X Y → CoprodSyn X Y

private def CoprodSyn.eval {X Y Z : TriAlg} (f : X ⟶ Z) (g : Y ⟶ Z) :
    CoprodSyn X.carrier Y.carrier → Z.carrier
  | .inl x => f.hom x | .inr y => g.hom y | .zero => 0 | .neg u => -eval f g u
  | .add u v => eval f g u + eval f g v | .tri u v w => Z.tri (eval f g u) (eval f g v) (eval f g w)

private def TriAlg.coprodSetoid (X Y : TriAlg) : Setoid (CoprodSyn X.carrier Y.carrier) where
  r u v := ∀ (Z : TriAlg) (f : X ⟶ Z) (g : Y ⟶ Z), CoprodSyn.eval f g u = CoprodSyn.eval f g v
  iseqv := ⟨fun _ _ _ _ ↦ rfl, fun h Z f g ↦ (h Z f g).symm,
    fun h₁ h₂ Z f g ↦ (h₁ Z f g).trans (h₂ Z f g)⟩

private instance (X Y : TriAlg) : AddCommGroup (Quotient (TriAlg.coprodSetoid X Y)) :=
  let s := TriAlg.coprodSetoid X Y
  let zQ : Quotient s := Quotient.mk s .zero
  let nQ : Quotient s → Quotient s := Quotient.lift (fun u ↦ Quotient.mk s (.neg u)) fun _ _ h ↦
    Quotient.sound fun Z f g ↦ congrArg Neg.neg (h Z f g)
  let aQ : Quotient s → Quotient s → Quotient s :=
    Quotient.lift₂ (fun u v ↦ Quotient.mk s (.add u v)) fun _ _ _ _ h₁ h₂ ↦
      Quotient.sound fun Z f g ↦ congrArg₂ HAdd.hAdd (h₁ Z f g) (h₂ Z f g)
  let nsm := @nsmulRec (Quotient s) ⟨zQ⟩ ⟨aQ⟩
  { add := aQ, zero := zQ, neg := nQ, nsmul := nsm
    zsmul := @zsmulRec (Quotient s) ⟨zQ⟩ ⟨aQ⟩ ⟨nQ⟩ nsm
    nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl
    zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl, zsmul_neg' := fun _ _ ↦ rfl
    add_assoc := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ ↦
      Quotient.sound fun _ _ _ ↦ add_assoc _ _ _
    zero_add := fun a ↦ Quotient.inductionOn a fun _ ↦ Quotient.sound fun _ _ _ ↦ zero_add _
    add_zero := fun a ↦ Quotient.inductionOn a fun _ ↦ Quotient.sound fun _ _ _ ↦ add_zero _
    neg_add_cancel := fun a ↦ Quotient.inductionOn a fun _ ↦
      Quotient.sound fun _ _ _ ↦ neg_add_cancel _
    add_comm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
      Quotient.sound fun _ _ _ ↦ add_comm _ _ }

private def TriAlg.coprodObj (X Y : TriAlg) : TriAlg :=
  let s := TriAlg.coprodSetoid X Y
  { carrier := Quotient s
    tri := fun qa qb qc ↦ Quotient.liftOn₂ qa qb
      (fun a b ↦ Quotient.liftOn qc (fun c ↦ Quotient.mk s (.tri a b c))
        fun _ _ hc ↦ Quotient.sound fun Z f g ↦ congrArg (Z.tri _ _) (hc Z f g))
      fun _ _ _ _ ha hb ↦ Quotient.inductionOn qc fun _ ↦
        Quotient.sound fun Z f g ↦ by change Z.tri _ _ _ = Z.tri _ _ _; rw [ha Z f g, hb Z f g]
    tri_add₁ := fun a₁ a₂ b c ↦ Quotient.inductionOn₃ a₁ a₂ b fun _ _ _ ↦
      Quotient.inductionOn c fun _ ↦ Quotient.sound fun Z _ _ ↦ Z.tri_add₁ _ _ _ _
    tri_add₂ := fun a b₁ b₂ c ↦ Quotient.inductionOn₃ a b₁ b₂ fun _ _ _ ↦
      Quotient.inductionOn c fun _ ↦ Quotient.sound fun Z _ _ ↦ Z.tri_add₂ _ _ _ _
    tri_add₃ := fun a b c₁ c₂ ↦ Quotient.inductionOn₃ a b c₁ fun _ _ _ ↦
      Quotient.inductionOn c₂ fun _ ↦ Quotient.sound fun Z _ _ ↦ Z.tri_add₃ _ _ _ _
    tri_self := fun x ↦ Quotient.inductionOn x fun _ ↦ Quotient.sound fun Z _ _ ↦ Z.tri_self _ }

private instance : HasBinaryCoproducts TriAlg := by
  have : ∀ {X Y : TriAlg}, HasColimit (pair X Y) := fun {X Y} ↦ by
    let s := TriAlg.coprodSetoid X Y
    let inl : X ⟶ TriAlg.coprodObj X Y :=
      ⟨AddMonoidHom.mk' (fun x ↦ Quotient.mk s (.inl x)) fun _ _ ↦
        Quotient.sound fun _ f _ ↦ map_add f.hom _ _,
       fun _ _ _ ↦ Quotient.sound fun _ f _ ↦ f.map_tri _ _ _⟩
    let inr : Y ⟶ TriAlg.coprodObj X Y :=
      ⟨AddMonoidHom.mk' (fun y ↦ Quotient.mk s (.inr y)) fun _ _ ↦
        Quotient.sound fun _ _ g ↦ map_add g.hom _ _,
       fun _ _ _ ↦ Quotient.sound fun _ _ g ↦ g.map_tri _ _ _⟩
    let desc {Z : TriAlg} (f : X ⟶ Z) (g : Y ⟶ Z) : TriAlg.coprodObj X Y ⟶ Z :=
      ⟨AddMonoidHom.mk' (Quotient.lift (CoprodSyn.eval f g) fun _ _ h ↦ h Z f g)
        (fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ rfl),
       fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ ↦ rfl⟩
    refine ⟨⟨⟨BinaryCofan.mk inl inr, BinaryCofan.IsColimit.mk _ (fun f g ↦ desc f g)
      (fun _ _ ↦ TriAlg.hom_ext fun _ ↦ rfl) (fun _ _ ↦ TriAlg.hom_ext fun _ ↦ rfl)
      (fun f g m h₁ h₂ ↦ TriAlg.hom_ext fun q ↦ Quotient.inductionOn q fun u ↦ ?_)⟩⟩⟩
    induction u with
    | inl x => exact TriAlg.congr_hom h₁ x
    | inr y => exact TriAlg.congr_hom h₂ y
    | zero => exact m.hom.map_zero
    | neg u ih => exact (map_neg m.hom (Quotient.mk s u)).trans (congrArg Neg.neg ih)
    | add u v ihu ihv =>
      exact (map_add m.hom (Quotient.mk s u) (Quotient.mk s v)).trans (congrArg₂ HAdd.hAdd ihu ihv)
    | tri u v w ihu ihv ihw =>
      exact (m.map_tri (Quotient.mk s u) (Quotient.mk s v) (Quotient.mk s w)).trans
        (by rw [ihu, ihv, ihw]; rfl)
  exact hasBinaryCoproducts_of_hasColimit_pair TriAlg

private def TriAlg.quotObj {X : TriAlg} (c : AddCon X.carrier)
    (htri : ∀ {a₁ a₂ b₁ b₂ d₁ d₂}, c a₁ a₂ → c b₁ b₂ → c d₁ d₂ →
      c (X.tri a₁ b₁ d₁) (X.tri a₂ b₂ d₂)) : TriAlg where
  carrier := c.Quotient
  tri qa qb qd := Quotient.liftOn₂ qa qb
    (fun a b ↦ Quotient.liftOn qd (fun d ↦ c.mk' (X.tri a b d))
      fun _ _ hd ↦ (AddCon.eq c).mpr (htri (c.refl a) (c.refl b) hd))
    fun _ _ _ _ ha hb ↦ Quotient.inductionOn qd fun d ↦
      (AddCon.eq c).mpr (htri ha hb (c.refl d))
  tri_add₁ a₁ a₂ b d := Quotient.inductionOn₃ a₁ a₂ b fun x₁ x₂ y ↦ Quotient.inductionOn d fun z ↦
    by change c.mk' (X.tri (x₁ + x₂) y z) = c.mk' _ + c.mk' _; rw [X.tri_add₁, map_add]
  tri_add₂ a b₁ b₂ d := Quotient.inductionOn₃ a b₁ b₂ fun x y₁ y₂ ↦ Quotient.inductionOn d fun z ↦
    by change c.mk' (X.tri x (y₁ + y₂) z) = c.mk' _ + c.mk' _; rw [X.tri_add₂, map_add]
  tri_add₃ a b d₁ d₂ := Quotient.inductionOn₃ a b d₁ fun x y z₁ ↦ Quotient.inductionOn d₂ fun z₂ ↦
    by change c.mk' (X.tri x y (z₁ + z₂)) = c.mk' _ + c.mk' _; rw [X.tri_add₃, map_add]
  tri_self q := Quotient.inductionOn q fun x ↦ by
    change c.mk' (X.tri x x x) = 0; rw [X.tri_self, map_zero]

private def TriAlg.coeqCon {X Y : TriAlg} (f g : X ⟶ Y) : AddCon Y.carrier where
  r y₁ y₂ := ∀ (Z : TriAlg) (h : Y ⟶ Z), f ≫ h = g ≫ h → h.hom y₁ = h.hom y₂
  iseqv := ⟨fun _ _ _ _ ↦ rfl, fun hr Z h hfg ↦ (hr Z h hfg).symm,
    fun h₁ h₂ Z h hfg ↦ (h₁ Z h hfg).trans (h₂ Z h hfg)⟩
  add' h₁ h₂ Z h hfg := by rw [map_add, map_add, h₁ Z h hfg, h₂ Z h hfg]

private def TriAlg.coeqCofork {X Y : TriAlg} (f g : X ⟶ Y) : Cofork f g :=
  let c := TriAlg.coeqCon f g
  Cofork.ofπ (P := TriAlg.quotObj c fun ha hb hd Z h hfg ↦ by
      rw [h.map_tri, h.map_tri, ha Z h hfg, hb Z h hfg, hd Z h hfg]) ⟨c.mk', fun _ _ _ ↦ rfl⟩
    (TriAlg.hom_ext fun x ↦ (AddCon.eq c).mpr fun _ _ hfg ↦ TriAlg.congr_hom hfg x)

private def TriAlg.coeqIsColimit {X Y : TriAlg} (f g : X ⟶ Y) :
    IsColimit (TriAlg.coeqCofork f g) :=
  let c := TriAlg.coeqCon f g
  Cofork.IsColimit.mk _
    (fun s ↦ ⟨c.lift s.π.hom fun _ _ hy ↦ hy s.pt s.π s.condition,
      fun qa qb qd ↦ Quotient.inductionOn₃ qa qb qd fun a b d ↦ s.π.map_tri a b d⟩)
    (fun _ ↦ TriAlg.hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ TriAlg.hom_ext (AddCon.mk'_surjective.forall.mpr (TriAlg.congr_hom hm)))

private instance : HasCoequalizers TriAlg :=
  let _ : ∀ {X Y : TriAlg} {f g : X ⟶ Y}, HasColimit (parallelPair f g) :=
    fun {_ _ f g} ↦ ⟨⟨⟨TriAlg.coeqCofork f g, TriAlg.coeqIsColimit f g⟩⟩⟩
  hasCoequalizers_of_hasColimit_parallelPair TriAlg

private lemma TriAlg.isRegularEpi_iff_surjective {X Y : TriAlg} (f : X ⟶ Y) :
    IsRegularEpi f ↔ Function.Surjective f.hom := by
  refine ⟨fun hf y ↦ ?_, fun hf ↦ ?_⟩
  · let reg := hf.getStruct
    let e := (TriAlg.coeqIsColimit reg.left reg.right).coconePointUniqueUpToIso reg.isColimit
    have hcomp : (TriAlg.coeqCofork reg.left reg.right).π ≫ e.hom = f :=
      (TriAlg.coeqIsColimit reg.left reg.right).comp_coconePointUniqueUpToIso_hom reg.isColimit
        .one
    have : IsIso e.hom := e.isIso_hom
    obtain ⟨q, hq⟩ := (TriAlg.bijective_of_isIso e.hom).2 y
    obtain ⟨x, rfl⟩ := AddCon.mk'_surjective q
    exact ⟨x, (TriAlg.congr_hom hcomp x).symm.trans hq⟩
  · have : Epi f := ⟨fun _ _ h ↦ TriAlg.hom_ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hf y; exact TriAlg.congr_hom h x⟩
    let r₁ := pullback.fst f f; let r₂ := pullback.snd f f
    have hrel {x₁ x₂ : X.carrier} (hx : f.hom x₁ = f.hom x₂) (s : Cofork r₁ r₂) :
        s.π.hom x₁ = s.π.hom x₂ := by
      have hcomm : TriAlg.elHom x₁ ≫ f = TriAlg.elHom x₂ ≫ f := by
        rw [TriAlg.elHom_comp, TriAlg.elHom_comp, hx]
      let z := (pullback.lift (TriAlg.elHom x₁) (TriAlg.elHom x₂) hcomm).hom (1 : ℤ)
      have hz₁ : r₁.hom z = x₁ :=
        (TriAlg.congr_hom (pullback.lift_fst _ _ hcomm) (1 : ℤ)).trans (TriAlg.elHom_one x₁)
      have hz₂ : r₂.hom z = x₂ :=
        (TriAlg.congr_hom (pullback.lift_snd _ _ hcomm) (1 : ℤ)).trans (TriAlg.elHom_one x₂)
      rw [← hz₁, ← hz₂]; exact TriAlg.congr_hom s.condition z
    let hdesc (s : Cofork r₁ r₂) : Y ⟶ s.pt :=
      ⟨AddMonoidHom.mk' (fun y ↦ s.π.hom (Classical.choose (hf y))) (fun y₁ y₂ ↦
        (hrel (by rw [Classical.choose_spec (hf (y₁ + y₂)), map_add,
          Classical.choose_spec (hf y₁), Classical.choose_spec (hf y₂)]) s).trans
          (map_add s.π.hom _ _)),
       fun a b c ↦ (hrel (by rw [Classical.choose_spec (hf (Y.tri a b c)), f.map_tri,
         Classical.choose_spec (hf a), Classical.choose_spec (hf b),
         Classical.choose_spec (hf c)]) s).trans (s.π.map_tri _ _ _)⟩
    have hfac (s : Cofork r₁ r₂) : f ≫ hdesc s = s.π :=
      TriAlg.hom_ext fun x ↦ hrel (Classical.choose_spec (hf (f.hom x))) s
    exact ⟨⟨{ W := pullback f f, left := r₁, right := r₂, w := pullback.condition
              isColimit := Cofork.IsColimit.mk _ hdesc hfac
                fun s _ hm ↦ (cancel_epi f).mp (hm.trans (hfac s).symm) }⟩⟩

private instance : Regular TriAlg where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {P X Y B f g f' g'} sq hg := by
        rw [MorphismProperty.regularEpi_iff, TriAlg.isRegularEpi_iff_surjective] at hg ⊢
        intro x; obtain ⟨y, hy⟩ := hg (f.hom x)
        have hcomm : TriAlg.elHom y ≫ g = TriAlg.elHom x ≫ f := by
          rw [TriAlg.elHom_comp, TriAlg.elHom_comp, hy]
        exact ⟨(sq.lift (TriAlg.elHom y) (TriAlg.elHom x) hcomm).hom (1 : ℤ),
          (TriAlg.congr_hom (sq.lift_snd _ _ hcomm) (1 : ℤ)).trans (TriAlg.elHom_one x)⟩ }

private theorem TriAlg.isBarrExact : IsBarrExact TriAlg := by
  refine ⟨⟨inferInstance⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  have hinj {z₁ z₂ : R.carrier} (h₁ : r₁.hom z₁ = r₁.hom z₂) (h₂ : r₂.hom z₁ = r₂.hom z₂) :
      z₁ = z₂ := TriAlg.elHom_inj <| hr.hom_ext
    (by rw [TriAlg.elHom_comp, TriAlg.elHom_comp, h₁])
    (by rw [TriAlg.elHom_comp, TriAlg.elHom_comp, h₂])
  let c : AddCon X.carrier :=
    { r x₁ x₂ := ∃ z : R.carrier, r₁.hom z = x₁ ∧ r₂.hom z = x₂
      iseqv :=
        { refl x := let ⟨δ, hδ₁, hδ₂⟩ := hr.refl
            ⟨δ.hom x, TriAlg.congr_hom hδ₁ x, TriAlg.congr_hom hδ₂ x⟩
          symm := fun ⟨z, hz₁, hz₂⟩ ↦ let ⟨σ, hσ₁, hσ₂⟩ := hr.symm
            ⟨σ.hom z, (TriAlg.congr_hom hσ₁ z).trans hz₂, (TriAlg.congr_hom hσ₂ z).trans hz₁⟩
          trans := fun ⟨z, hz₁, hz₂⟩ ⟨w, hw₁, hw₂⟩ ↦ by
            obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
            have h₁ : r₁.hom (δ.hom (r₂.hom z)) = r₂.hom z := TriAlg.congr_hom hδ₁ (r₂.hom z)
            have h₂ : r₂.hom (δ.hom (r₂.hom z)) = r₂.hom z := TriAlg.congr_hom hδ₂ (r₂.hom z)
            exact ⟨z - δ.hom (r₂.hom z) + w,
              by rw [map_add, map_sub, h₁, hz₁, hz₂, hw₁, sub_add_cancel],
              by rw [map_add, map_sub, h₂, sub_self, zero_add, hw₂]⟩ }
      add' := fun ⟨z, hz₁, hz₂⟩ ⟨w, hw₁, hw₂⟩ ↦
        ⟨z + w, by rw [map_add, hz₁, hw₁], by rw [map_add, hz₂, hw₂]⟩ }
  let Q := TriAlg.quotObj c fun ⟨z₁, h₁₁, h₁₂⟩ ⟨z₂, h₂₁, h₂₂⟩ ⟨z₃, h₃₁, h₃₂⟩ ↦
    ⟨R.tri z₁ z₂ z₃, by rw [r₁.map_tri, h₁₁, h₂₁, h₃₁], by rw [r₂.map_tri, h₁₂, h₂₂, h₃₂]⟩
  let q : X ⟶ Q := ⟨c.mk', fun _ _ _ ↦ rfl⟩
  have hw : r₁ ≫ q = r₂ ≫ q := TriAlg.hom_ext fun z ↦ (AddCon.eq c).mpr ⟨z, rfl, rfl⟩
  have hex (s : PullbackCone q q) (w : s.pt.carrier) :
      ∃ z : R.carrier, r₁.hom z = s.fst.hom w ∧ r₂.hom z = s.snd.hom w :=
    (AddCon.eq c).mp (TriAlg.congr_hom s.condition w)
  let z (s : PullbackCone q q) (w : s.pt.carrier) : R.carrier := Classical.choose (hex s w)
  have hz₁ (s : PullbackCone q q) (w : s.pt.carrier) : r₁.hom (z s w) = s.fst.hom w :=
    (Classical.choose_spec (hex s w)).1
  have hz₂ (s : PullbackCone q q) (w : s.pt.carrier) : r₂.hom (z s w) = s.snd.hom w :=
    (Classical.choose_spec (hex s w)).2
  refine ⟨Q, q, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ ⟨AddMonoidHom.mk' (z s) (fun a b ↦ hinj
        ((hz₁ s (a + b)).trans (by rw [map_add, map_add, hz₁, hz₁]))
        ((hz₂ s (a + b)).trans (by rw [map_add, map_add, hz₂, hz₂]))),
      fun a b d ↦ hinj
        ((hz₁ s _).trans (by simp only [s.fst.map_tri, r₁.map_tri, AddMonoidHom.mk'_apply, hz₁]))
        ((hz₂ s _).trans (by simp only [s.snd.map_tri, r₂.map_tri, AddMonoidHom.mk'_apply, hz₂]))⟩)
    (fun s ↦ TriAlg.hom_ext (hz₁ s)) (fun s ↦ TriAlg.hom_ext (hz₂ s))
    (fun s _ hm₁ hm₂ ↦ TriAlg.hom_ext fun w ↦ hinj
      ((TriAlg.congr_hom hm₁ w).trans (hz₁ s w).symm)
      ((TriAlg.congr_hom hm₂ w).trans (hz₂ s w).symm))⟩⟩⟩

private theorem TriAlg.isSemiAbelian : IsSemiAbelian TriAlg :=
  ⟨⟨inferInstance⟩, TriAlg.isProtomodular, TriAlg.isBarrExact, inferInstance,
    hasCokernels_of_hasCoequalizers TriAlg⟩

private def TriAlg.V4 : TriAlg where
  carrier := Fin 4 → ℤ
  tri a b c i := if i = 3 then (a 0 * b 1 - a 1 * b 0) * c 2 else 0
  tri_add₁ _ _ _ _ := funext fun i ↦ by
    simp only [Pi.add_apply]; by_cases hi : i = 3 <;> simp [hi]; ring
  tri_add₂ _ _ _ _ := funext fun i ↦ by
    simp only [Pi.add_apply]; by_cases hi : i = 3 <;> simp [hi]; ring
  tri_add₃ _ _ _ _ := funext fun i ↦ by
    simp only [Pi.add_apply]; by_cases hi : i = 3 <;> simp [hi]; ring
  tri_self x := funext fun i ↦ by by_cases hi : i = 3 <;> simp [hi, mul_comm (x 0) (x 1)]

private lemma TriAlg.V4_tri (a b c : TriAlg.V4.carrier) (i : Fin 4) :
    TriAlg.V4.tri a b c i = if i = 3 then (a 0 * b 1 - a 1 * b 0) * c 2 else 0 := rfl

private lemma TriAlg.V4_tri_eq_zero {a b c : TriAlg.V4.carrier} (ha : a 0 = 0) (hb : b 0 = 0) :
    TriAlg.V4.tri a b c = 0 :=
  funext fun i ↦ by rw [TriAlg.V4_tri, ha, hb]; simp; rfl

private theorem TriAlg.not_smithIsHuq : ¬ SmithIsHuq TriAlg.isSemiAbelian := by
  intro hSH
  let Z2 := TriAlg.ofZero (ℤ × ℤ)
  let fI : TriAlg.V4 ⟶ Z2 :=
    ⟨AddMonoidHom.mk' (fun v ↦ (v 0, v 2)) fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  let fJ : TriAlg.V4 ⟶ Z2 :=
    ⟨AddMonoidHom.mk' (fun v ↦ (v 0, v 1)) fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have : IsRegularEpi fI := (TriAlg.isRegularEpi_iff_surjective fI).mpr fun ⟨x, y⟩ ↦
    ⟨fun i ↦ if i = 0 then x else if i = 2 then y else 0, rfl⟩
  have : IsRegularEpi fJ := (TriAlg.isRegularEpi_iff_surjective fJ).mpr fun ⟨x, y⟩ ↦
    ⟨fun i ↦ if i = 0 then x else if i = 1 then y else 0, rfl⟩
  let KI := kernelSubobject fI; let KJ := kernelSubobject fJ
  let fstK : (KI : TriAlg) ⨯ (KJ : TriAlg) ⟶ TriAlg.V4 := prod.fst ≫ KI.arrow
  let sndK : (KI : TriAlg) ⨯ (KJ : TriAlg) ⟶ TriAlg.V4 := prod.snd ≫ KJ.arrow
  have hfst0 (w : ((KI : TriAlg) ⨯ (KJ : TriAlg)).carrier) : fstK.hom w 0 = 0 :=
    congrArg _root_.Prod.fst (TriAlg.congr_hom
      (by dsimp [fstK]; rw [assoc, kernelSubobject_arrow_comp, comp_zero] : fstK ≫ fI = 0) w)
  have hsnd0 (w : ((KI : TriAlg) ⨯ (KJ : TriAlg)).carrier) : sndK.hom w 0 = 0 :=
    congrArg _root_.Prod.fst (TriAlg.congr_hom
      (by dsimp [sndK]; rw [assoc, kernelSubobject_arrow_comp, comp_zero] : sndK ≫ fJ = 0) w)
  have hadd0 (w : ((KI : TriAlg) ⨯ (KJ : TriAlg)).carrier) : ((fstK.hom + sndK.hom) w) 0 = 0 :=
    show fstK.hom w 0 + sndK.hom w 0 = 0 by rw [hfst0, hsnd0, add_zero]
  let φK : (KI : TriAlg) ⨯ (KJ : TriAlg) ⟶ TriAlg.V4 :=
    ⟨fstK.hom + sndK.hom, fun w₁ w₂ w₃ ↦ by
      change fstK.hom _ + sndK.hom _ = _
      rw [fstK.map_tri, sndK.map_tri, TriAlg.V4_tri_eq_zero (hfst0 _) (hfst0 _),
        TriAlg.V4_tri_eq_zero (hsnd0 _) (hsnd0 _), zero_add,
        TriAlg.V4_tri_eq_zero (hadd0 _) (hadd0 _)]⟩
  have hcoopK : HuqCooperate KI.arrow KJ.arrow := (huqCooperate_iff _ _).mpr ⟨φK,
    TriAlg.hom_ext fun x ↦ by
      change (prod.lift (𝟙 _) 0 ≫ fstK).hom x + (prod.lift (𝟙 _) 0 ≫ sndK).hom x = _
      dsimp [fstK, sndK]; rw [prod.lift_fst_assoc, id_comp, prod.lift_snd_assoc, zero_comp]
      exact add_zero _,
    TriAlg.hom_ext fun y ↦ by
      change (prod.lift 0 (𝟙 _) ≫ fstK).hom y + (prod.lift 0 (𝟙 _) ≫ sndK).hom y = _
      dsimp [fstK, sndK]; rw [prod.lift_fst_assoc, zero_comp, prod.lift_snd_assoc, id_comp]
      exact zero_add _⟩
  have hcent : (EffEqRel.ofKernelPair fI).SmithCentralize (EffEqRel.ofKernelPair fJ) := by
    rw [hSH.smithCentralize_iff_huqCooperate,
      normalization_ofKernelPair TriAlg.isSemiAbelian.isHomological fI,
      normalization_ofKernelPair TriAlg.isSemiAbelian.isHomological fJ,
      NormalSubobject.toSubobject_ofKernel, NormalSubobject.toSubobject_ofKernel]
    exact hcoopK
  let r₁ := pullback.fst fI fI; let r₂ := pullback.snd fI fI
  let s₁ := pullback.fst fJ fJ; let s₂ := pullback.snd fJ fJ
  have hr : IsInternalEqRel r₁ r₂ := (IsKernelPair.of_hasPullback fI).isInternalEqRel
  have hs : IsInternalEqRel s₁ s₂ := (IsKernelPair.of_hasPullback fJ).isInternalEqRel
  have hconn : HasSmithConnector r₁ r₂ s₁ s₂ :=
    (smithCentralize_iff_hasSmithConnector TriAlg.isProtomodular.isBournProtomodular hr hs).mp
      ((EffEqRel.smithCentralize_mk_iff _ _).mp hcent)
  rw [hasSmithConnector_iff] at hconn; obtain ⟨p, hp⟩ := hconn
  rw [isSmithConnector_iff] at hp; obtain ⟨δR, δS, _, _, hδR₂, hδS₁, hp1, hp2⟩ := hp
  let e0 : TriAlg.V4.carrier := fun i ↦ if i = 0 then 1 else 0
  let e1 : TriAlg.V4.carrier := fun i ↦ if i = 1 then 1 else 0
  let e2 : TriAlg.V4.carrier := fun i ↦ if i = 2 then 1 else 0
  let a0 : TriAlg.ofZero ℤ ⟶ pullback fI fI :=
    pullback.lift (TriAlg.elHom e0) (TriAlg.elHom e0) rfl
  let a1 : TriAlg.ofZero ℤ ⟶ pullback fI fI := pullback.lift (TriAlg.elHom e1) 0
    (by rw [TriAlg.elHom_comp, zero_comp]; exact TriAlg.elHom_zero Z2)
  let b2 : TriAlg.ofZero ℤ ⟶ pullback fJ fJ := pullback.lift 0 (TriAlg.elHom e2)
    (by rw [TriAlg.elHom_comp, zero_comp]; exact (TriAlg.elHom_zero Z2).symm)
  let ι₁ : pullback fI fI ⟶ pullback r₂ s₁ :=
    pullback.lift (𝟙 _) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id])
  let ι₂ : pullback fJ fJ ⟶ pullback r₂ s₁ :=
    pullback.lift (s₁ ≫ δR) (𝟙 _) (by rw [assoc, hδR₂, comp_id, id_comp])
  let w0 := (a0 ≫ ι₁).hom (1 : ℤ); let w1 := (a1 ≫ ι₁).hom (1 : ℤ); let w2 := (b2 ≫ ι₂).hom (1 : ℤ)
  have hpw0 : p.hom w0 = e0 := by
    change (a0 ≫ ι₁ ≫ p).hom (1 : ℤ) = e0; rw [hp1]
    exact (TriAlg.congr_hom (pullback.lift_fst (TriAlg.elHom e0) _ _) (1 : ℤ)).trans
      (TriAlg.elHom_one e0)
  have hpw1 : p.hom w1 = e1 := by
    change (a1 ≫ ι₁ ≫ p).hom (1 : ℤ) = e1; rw [hp1]
    exact (TriAlg.congr_hom (pullback.lift_fst (TriAlg.elHom e1) _ _) (1 : ℤ)).trans
      (TriAlg.elHom_one e1)
  have hpw2 : p.hom w2 = e2 := by
    change (b2 ≫ ι₂ ≫ p).hom (1 : ℤ) = e2; rw [hp2]
    exact (TriAlg.congr_hom (pullback.lift_snd 0 (TriAlg.elHom e2) _) (1 : ℤ)).trans
      (TriAlg.elHom_one e2)
  have hπSw1 : (pullback.snd r₂ s₁).hom w1 = 0 := by
    change (a1 ≫ ι₁ ≫ pullback.snd r₂ s₁).hom (1 : ℤ) = 0
    dsimp [ι₁, a1]; rw [pullback.lift_snd, ← assoc, pullback.lift_snd, zero_comp]; rfl
  have hπRw2 : (pullback.fst r₂ s₁).hom w2 = 0 := by
    change (b2 ≫ ι₂ ≫ pullback.fst r₂ s₁).hom (1 : ℤ) = 0
    dsimp [ι₂, b2]; rw [pullback.lift_fst, ← assoc, pullback.lift_fst, zero_comp]; rfl
  have htri_w : (pullback r₂ s₁).tri w0 w1 w2 = 0 := by
    apply TriAlg.elHom_inj; rw [TriAlg.elHom_zero]; refine pullback.hom_ext ?_ ?_
    · rw [TriAlg.elHom_comp, zero_comp, (pullback.fst r₂ s₁).map_tri, hπRw2, TriAlg.tri_zero₃]
      exact TriAlg.elHom_zero _
    · rw [TriAlg.elHom_comp, zero_comp, (pullback.snd r₂ s₁).map_tri, hπSw1, TriAlg.tri_zero₂]
      exact TriAlg.elHom_zero _
  have hp_tri : p.hom ((pullback r₂ s₁).tri w0 w1 w2) = TriAlg.V4.tri e0 e1 e2 := by
    rw [p.map_tri, hpw0, hpw1, hpw2]
  rw [htri_w, map_zero] at hp_tri
  have h3 : (0 : Fin 4 → ℤ) 3 = TriAlg.V4.tri e0 e1 e2 3 := congrFun hp_tri 3
  rw [Pi.zero_apply, TriAlg.V4_tri] at h3; simp [e0, e1, e2] at h3

private lemma TriAlg.nontrivial : Nontrivial TriAlg :=
  ⟨TriAlg.ofZero PUnit, TriAlg.ofZero ℤ, fun h ↦ by
    let e : TriAlg.ofZero PUnit ≅ TriAlg.ofZero ℤ := eqToIso h
    have : IsIso e.hom := e.isIso_hom
    obtain ⟨x, h1⟩ := (TriAlg.bijective_of_isIso e.hom).2 (1 : ℤ)
    rw [Subsingleton.elim x 0, map_zero] at h1; exact zero_ne_one h1⟩

/-- Negative `[Nontrivial]` non-tautology witness: there exists a nontrivial semi-abelian category
failing `SmithIsHuq`. -/
lemma exists_nontrivial_isSemiAbelian_not_smithIsHuq :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : Nontrivial C)
      (hC : IsSemiAbelian C), ¬ SmithIsHuq hC :=
  ⟨TriAlg, inferInstance, inferInstance, TriAlg.nontrivial, TriAlg.isSemiAbelian,
    TriAlg.not_smithIsHuq⟩

/-- Consequently, there exists a `[Nontrivial]` semi-abelian category that is not algebraically
coherent. -/
lemma exists_nontrivial_isSemiAbelian_not_isAlgebraicallyCoherent :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : HasFiniteLimits C)
      (_ : Nontrivial C), IsSemiAbelian C ∧ ¬ IsAlgebraicallyCoherent C :=
  ⟨TriAlg, inferInstance, inferInstance, inferInstance, TriAlg.nontrivial, TriAlg.isSemiAbelian,
    fun hCoh ↦ TriAlg.not_smithIsHuq (hCoh.smithIsHuq TriAlg.isSemiAbelian)⟩

end NegativeWitness

end CategoryTheory
