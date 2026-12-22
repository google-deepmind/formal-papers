module

public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject

import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks

/-!
# Smith--Pedicchio Commutators and Centralizing Double Equivalence Relations

Bounded order on `EffEqRel A`, explicit normalization $I_R = [\ker(r_1) \gg r_2]$, centralizing
double equivalence relations and Bourn--Gran connectors, the Barr--Kock pullback theorem for
vertical quotients, Pedicchio's universal connector quotient `smithComm`, the iterated commutator
`iterSmithComm` ($\nabla_A^{[k]}$), and witnesses on $\mathbb{Z}$ and $S_3$.

## Main declarations
- `CategoryTheory.EffEqRel.instOrderBot`, `CategoryTheory.EffEqRel.instBoundedOrder`,
  `CategoryTheory.IsKernelPair.isLimitKernelFork_comp`,
  `CategoryTheory.effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp`: bounded order on
  `EffEqRel A` and explicit normalization formula.
- `CategoryTheory.IsCentralizingDoubleRel`, `CategoryTheory.SmithCentralize`,
  `CategoryTheory.IsSmithConnector`, `CategoryTheory.HasSmithConnector`,
  `CategoryTheory.smithCentralize_iff_hasSmithConnector`,
  `CategoryTheory.IsCentralizingDoubleRel.uniqueUpToIso`: centralizing double equivalence relations
  and the Bourn--Gran connector theorem.
- `CategoryTheory.IsCentralizingDoubleRel.isPullback_fst_quot`,
  `CategoryTheory.IsCentralizingDoubleRel.isPullback_snd_quot`,
  `CategoryTheory.IsCentralizingDoubleRel.exists_vertical_quotients_isPullback`: Barr--Kock
  pullback theorem for vertical quotients.
- `CategoryTheory.smithComm`, `CategoryTheory.smithComm_mk_le_ofKernelPair_iff`,
  `CategoryTheory.smithComm_eq_bot_iff`, `CategoryTheory.iterSmithComm`: Pedicchio's universal
  connector commutator and its iterated chain $\nabla_A^{[k]}$.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

namespace CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C]
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc

/-! ### Bounded order on `EffEqRel` and explicit normalization -/

/-- Binary induction principle for predicates on `EffEqRel A`. -/
@[elab_as_elim] lemma EffEqRel.ind₂ {A : C} {motive : EffEqRel A → EffEqRel A → Prop}
    (h : ∀ ⦃R S : C⦄ (r₁ r₂ : R ⟶ A) (hr : IsEffectiveEqRel r₁ r₂) (s₁ s₂ : S ⟶ A)
      (hs : IsEffectiveEqRel s₁ s₂), motive (EffEqRel.mk r₁ r₂ hr) (EffEqRel.mk s₁ s₂ hs))
    (x y : EffEqRel A) : motive x y :=
  EffEqRel.ind (fun _ r₁ r₂ hr ↦ EffEqRel.ind (fun _ s₁ s₂ hs ↦ h r₁ r₂ hr s₁ s₂ hs) y) x

/-- The identity pair `(𝟙 A, 𝟙 A)` is an effective equivalence relation on `A`. -/
lemma isEffectiveEqRel_id (A : C) : IsEffectiveEqRel (𝟙 A) (𝟙 A) :=
  (isEffectiveEqRel_iff _ _).mpr ⟨A, 𝟙 A, IsPullback.of_id_fst⟩

/-- The discrete equivalence relation `(𝟙 A, 𝟙 A)` is the bottom element of `EffEqRel A`. -/
instance EffEqRel.instOrderBot (A : C) : OrderBot (EffEqRel A) where
  bot := EffEqRel.mk (𝟙 A) (𝟙 A) (isEffectiveEqRel_id A)
  bot_le x := EffEqRel.ind (fun _ _ _ hr ↦
    let ⟨δ, h₁, h₂⟩ := hr.isInternalEqRel.refl; (EffEqRel.mk_le_mk_iff _ _).mpr ⟨δ, h₁, h₂⟩) x

/-- The bottom element `⊥` of `EffEqRel A` is represented by `(𝟙 A, 𝟙 A)`. -/
lemma EffEqRel.bot_eq_mk_id (A : C) :
    (⊥ : EffEqRel A) = EffEqRel.mk (𝟙 A) (𝟙 A) (isEffectiveEqRel_id A) := rfl

/-- When `pullback (𝟙 A) (𝟙 A)` exists, `⊥` equals `EffEqRel.ofKernelPair (𝟙 A)`. -/
lemma EffEqRel.bot_eq_ofKernelPair_id (A : C) [HasPullback (𝟙 A) (𝟙 A)] :
    (⊥ : EffEqRel A) = EffEqRel.ofKernelPair (𝟙 A) :=
  le_antisymm bot_le ((EffEqRel.mk_le_mk_iff _ _).mpr ⟨pullback.fst (𝟙 A) (𝟙 A), comp_id _,
    (comp_id _).trans (by simpa using (pullback.condition (f := 𝟙 A) (g := 𝟙 A)))⟩)

/-- `(prod.fst, prod.snd)` on `A ⨯ A` is the kernel pair of `terminal.from A`. -/
lemma isEffectiveEqRel_prod [HasBinaryProducts C] [HasTerminal C] (A : C) :
    IsEffectiveEqRel (prod.fst : A ⨯ A ⟶ A) prod.snd :=
  (isEffectiveEqRel_iff _ _).mpr ⟨⊤_ C, terminal.from A, ⟨⟨terminal.hom_ext _ _⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦ prod.lift s.fst s.snd) (fun _ ↦ prod.lift_fst _ _)
      (fun _ ↦ prod.lift_snd _ _) (fun _ _ h₁ h₂ ↦ prod.hom_ext
        (h₁.trans (prod.lift_fst _ _).symm) (h₂.trans (prod.lift_snd _ _).symm))⟩⟩⟩

/-- Bounded-order structure on `EffEqRel A` (`⊥ = [𝟙 A, 𝟙 A]`, `⊤ = [prod.fst, prod.snd]`). -/
noncomputable instance EffEqRel.instBoundedOrder [HasBinaryProducts C] [HasTerminal C] (A : C) :
    BoundedOrder (EffEqRel A) where
  __ := EffEqRel.instOrderBot A
  top := EffEqRel.mk prod.fst prod.snd (isEffectiveEqRel_prod A)
  le_top x := EffEqRel.ind (fun _ r₁ r₂ hr ↦ (EffEqRel.mk_le_mk_iff hr _).mpr
    ⟨prod.lift r₁ r₂, prod.lift_fst _ _, prod.lift_snd _ _⟩) x

/-- The top element `⊤` of `EffEqRel A` is represented by `(prod.fst, prod.snd)` on `A ⨯ A`. -/
lemma EffEqRel.top_eq_mk_prod [HasBinaryProducts C] [HasTerminal C] (A : C) :
    (⊤ : EffEqRel A) = EffEqRel.mk prod.fst prod.snd (isEffectiveEqRel_prod A) := rfl

/-- In a pointed category with binary products, `⊤` equals `EffEqRel.ofKernelPair (0 : A ⟶ 0)`. -/
lemma EffEqRel.top_eq_ofKernelPair_zero [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryProducts C] [HasTerminal C] (A : C) [HasPullback (0 : A ⟶ 0) (0 : A ⟶ 0)] :
    (⊤ : EffEqRel A) = EffEqRel.ofKernelPair (0 : A ⟶ 0) :=
  le_antisymm ((EffEqRel.mk_le_mk_iff _ _).mpr ⟨pullback.lift prod.fst prod.snd (by simp),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩) le_top

/-- For any kernel pair `(r₁, r₂)` of `q : A ⟶ Q`, `kernel.ι r₁ ≫ r₂` is a kernel of `q`. -/
@[nolint defsWithUnderscore]
noncomputable def IsKernelPair.isLimitKernelFork_comp [HasZeroMorphisms C] {R A Q : C}
    {q : A ⟶ Q} {r₁ r₂ : R ⟶ A} [HasKernel r₁] (hkp : IsKernelPair q r₁ r₂) :
    IsLimit (KernelFork.ofι (f := q) (kernel.ι r₁ ≫ r₂)
      (by rw [assoc, ← hkp.w, ← assoc, kernel.condition, zero_comp])) :=
  KernelFork.IsLimit.ofι (kernel.ι r₁ ≫ r₂) _
    (fun x hx ↦ kernel.lift r₁ (hkp.lift 0 x (by rw [zero_comp, hx])) (hkp.lift_fst _ _ _))
    (fun _ _ ↦ by rw [← assoc, kernel.lift_ι, hkp.lift_snd]) (fun _ _ _ hm ↦
      (cancel_mono (kernel.ι r₁)).mp <| by
        rw [kernel.lift_ι]
        exact hkp.hom_ext (by rw [assoc, kernel.condition, comp_zero, hkp.lift_fst])
          (by rw [assoc, hm, hkp.lift_snd]))

/-- For any effective equivalence relation `(r₁, r₂)`, `kernel.ι r₁ ≫ r₂` is a normal mono. -/
lemma IsEffectiveEqRel.isNormalMono_kernel_comp [HasZeroMorphisms C] {R A : C}
    {r₁ r₂ : R ⟶ A} [HasKernel r₁] (hr : IsEffectiveEqRel r₁ r₂) :
    IsNormalMono (kernel.ι r₁ ≫ r₂) :=
  let ⟨Y, f, hkp⟩ := hr
  ⟨{ Z := Y, g := f, w := by rw [assoc, ← hkp.w, ← assoc, kernel.condition, zero_comp],
     isLimit := IsKernelPair.isLimitKernelFork_comp hkp }⟩

/-- Explicit normalization formula: `effEqRelOrderIsoNormalSubobject` sends `[r₁, r₂]` to
`[kernel.ι r₁ ≫ r₂]`. -/
theorem effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp [HasZeroMorphisms C]
    (hC : IsHomological C) {R A : C} (r₁ r₂ : R ⟶ A) [HasKernel r₁] (hr : IsEffectiveEqRel r₁ r₂) :
    effEqRelOrderIsoNormalSubobject hC A (EffEqRel.mk r₁ r₂ hr) =
      NormalSubobject.mk (kernel.ι r₁ ≫ r₂) hr.isNormalMono_kernel_comp := by
  have : Regular C := hC.regular; obtain ⟨hcoeq, hkp⟩ := hr.hasCoequalizer_and_isKernelPair
  rw [effEqRelOrderIsoNormalSubobject_mk hC r₁ r₂ hr, NormalSubobject.ofKernel_def]
  let hk := IsKernelPair.isLimitKernelFork_comp hkp
  exact le_antisymm
    ((NormalSubobject.mk_le_mk_iff _ _).mpr ⟨(KernelFork.IsLimit.lift' hk
      (kernel.ι (coequalizer.π r₁ r₂)) (kernel.condition _)).val,
      (KernelFork.IsLimit.lift' hk _ _).property⟩)
    ((NormalSubobject.mk_le_mk_iff _ _).mpr ⟨kernel.lift (coequalizer.π r₁ r₂) (kernel.ι r₁ ≫ r₂)
      (by rw [assoc, ← hkp.w, ← assoc, kernel.condition, zero_comp]), kernel.lift_ι _ _ _⟩)

/-- Normalization of the kernel pair of a regular epimorphism `f` is `NormalSubobject.ofKernel`. -/
@[grind =] lemma normalization_ofKernelPair [HasZeroMorphisms C] (hC : IsHomological C)
    {A B : C} (f : A ⟶ B) [IsRegularEpi f] [HasPullback f f] [HasKernel f] :
    effEqRelOrderIsoNormalSubobject hC A (EffEqRel.ofKernelPair f) =
      NormalSubobject.ofKernel f := by
  have : Regular C := hC.regular; rw [effEqRelOrderIsoNormalSubobject_apply]
  exact (congrArg _ (OrderIso.symm_apply_apply (regQuotOrderIsoEffEqRel A) (RegQuot.mk f))).trans
    (regQuotOrderIsoNormalSubobject_mk hC f)

/-- Normalization sends the indiscrete equivalence relation `⊤` to `⊤`. -/
@[grind =] lemma normalization_top [HasZeroMorphisms C] (hC : IsHomological C)
    [HasBinaryProducts C] [HasTerminal C] (A : C) [OrderTop (NormalSubobject A)] :
    effEqRelOrderIsoNormalSubobject hC A ⊤ = ⊤ := (effEqRelOrderIsoNormalSubobject hC A).map_top

/-- Normalization sends the discrete equivalence relation `⊥` to `⊥`. -/
@[grind =] lemma normalization_bot [HasZeroMorphisms C] (hC : IsHomological C) (A : C)
    [OrderBot (NormalSubobject A)] :
    effEqRelOrderIsoNormalSubobject hC A ⊥ = ⊥ := (effEqRelOrderIsoNormalSubobject hC A).map_bot

/-! ### Bourn-protomodular span and reflexive-graph helpers -/

private lemma bourn_isIso_of_mono_of_fac [HasPullbacks C] (hB : IsBournProtomodular C)
    {E B M : C} (f : E ⟶ B) (Q : PtCat B) (m : M ⟶ Q.obj) [Mono m]
    (s' : B ⟶ M) (hs : s' ≫ m = Q.s) (k' : pullback Q.p f ⟶ M)
    (hk : k' ≫ m = pullback.fst Q.p f) : IsIso m := by
  let P : PtCat B := ⟨M, m ≫ Q.p, s', by rw [← assoc, hs, Q.sec]⟩; let u : P ⟶ Q := ⟨m, rfl, hs⟩
  have : (PtCat.pullback f).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB f
  let uPb : pullback P.p f ⟶ pullback Q.p f := ((PtCat.pullback f).map u).hom
  let invPb : pullback Q.p f ⟶ pullback P.p f :=
    pullback.lift k' (pullback.snd Q.p f) (by dsimp [P]; rw [← assoc, hk, pullback.condition])
  have hu₁ : uPb ≫ pullback.fst Q.p f = pullback.fst P.p f ≫ m := pullback.lift_fst _ _ _
  have hu₂ : uPb ≫ pullback.snd Q.p f = pullback.snd P.p f := pullback.lift_snd _ _ _
  have hi₁ : invPb ≫ pullback.fst P.p f = k' := pullback.lift_fst _ _ _
  have hi₂ : invPb ≫ pullback.snd P.p f = pullback.snd Q.p f := pullback.lift_snd _ _ _
  have : IsIso ((PtCat.pullback f).map u).hom := show IsIso uPb from ⟨⟨invPb,
    pullback.hom_ext ((cancel_mono m).mp (by
      rw [assoc, assoc, ← assoc invPb, hi₁, hk, hu₁, id_comp])) (by rw [assoc, hi₂, hu₂, id_comp]),
    pullback.hom_ext (by rw [assoc, hu₁, ← assoc, hi₁, hk, id_comp])
      (by rw [assoc, hu₂, hi₂, id_comp])⟩⟩
  have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
  exact (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.pullback f))

private lemma prod_factor_of_isIso [HasBinaryProducts C] [HasPullbacks C] {Q X T : C}
    (φ : Q ⟶ X ⨯ X) (t₁ t₂ : T ⟶ X) [IsIso (pullback.fst φ (prod.lift t₁ t₂))] :
    ∃ d : Q ⟶ T, d ≫ t₁ = φ ≫ prod.fst ∧ d ≫ t₂ = φ ≫ prod.snd := by
  let d := inv (pullback.fst φ (prod.lift t₁ t₂)) ≫ pullback.snd φ (prod.lift t₁ t₂)
  have hd : d ≫ prod.lift t₁ t₂ = φ := by
    dsimp [d]; rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨d, by simpa only [assoc, prod.lift_fst] using hd =≫ prod.fst,
    by simpa only [assoc, prod.lift_snd] using hd =≫ prod.snd⟩

private lemma bourn_span_isIso [HasPullbacks C] (hB : IsBournProtomodular C) {R S A M : C}
    {r₂ : R ⟶ A} {s₁ : S ⟶ A} {δR : A ⟶ R} (hδR₂ : δR ≫ r₂ = 𝟙 A)
    {δS : A ⟶ S} (hδS₁ : δS ≫ s₁ = 𝟙 A) (m : M ⟶ pullback r₂ s₁) [Mono m]
    (s' : R ⟶ M) (hs' : s' ≫ m = pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁,
      comp_id])) (k' : S ⟶ M) (hk' : k' ≫ m = pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂,
      comp_id, id_comp])) : IsIso m := by
  let Q : PtCat R := ⟨pullback r₂ s₁, pullback.fst r₂ s₁,
    pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]), pullback.lift_fst _ _ _⟩
  have hpQ : IsPullback (pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]))
      s₁ Q.p δR := ⟨⟨pullback.lift_fst _ _ _⟩, ⟨PullbackCone.IsLimit.mk (pullback.lift_fst _ _ _)
    (fun s ↦ s.fst ≫ pullback.snd r₂ s₁)
    (fun s ↦ pullback.hom_ext (by rw [assoc, pullback.lift_fst, ← assoc, assoc s.fst,
        ← pullback.condition, ← assoc, s.condition, assoc, assoc, ← assoc δR, hδR₂, id_comp])
      (by rw [assoc, pullback.lift_snd, comp_id]))
    (fun s ↦ by rw [assoc, ← pullback.condition, ← assoc, s.condition, assoc, hδR₂, comp_id])
    (fun _ _ h₁ _ ↦ by simpa only [assoc, pullback.lift_snd, comp_id] using
      h₁ =≫ pullback.snd r₂ s₁)⟩⟩
  let eQ : pullback Q.p δR ≅ S :=
    (IsPullback.of_hasPullback Q.p δR).isLimit.conePointUniqueUpToIso hpQ.isLimit
  exact bourn_isIso_of_mono_of_fac hB δR Q m s' hs' (eQ.hom ≫ k') (by rw [assoc, hk']; exact
    (IsPullback.of_hasPullback Q.p δR).isLimit.conePointUniqueUpToIso_hom_comp hpQ.isLimit .left)

private lemma bourn_span_prod_factor [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {R S A X T : C} {r₂ : R ⟶ A} {s₁ : S ⟶ A} {δR : A ⟶ R} (hδR₂ : δR ≫ r₂ = 𝟙 A)
    {δS : A ⟶ S} (hδS₁ : δS ≫ s₁ = 𝟙 A) (φ : pullback r₂ s₁ ⟶ X ⨯ X)
    {t₁ t₂ : T ⟶ X} (hmono : Mono (prod.lift t₁ t₂)) (sT : R ⟶ T)
    (hsT : pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]) ≫ φ =
      sT ≫ prod.lift t₁ t₂) (kT : S ⟶ T)
    (hkT : pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]) ≫ φ =
      kT ≫ prod.lift t₁ t₂) :
    ∃ d : pullback r₂ s₁ ⟶ T, d ≫ t₁ = φ ≫ prod.fst ∧ d ≫ t₂ = φ ≫ prod.snd := by
  have : Mono (pullback.fst φ (prod.lift t₁ t₂)) := pullback.fst_of_mono
  have : IsIso (pullback.fst φ (prod.lift t₁ t₂)) := bourn_span_isIso hB hδR₂ hδS₁ _
    (pullback.lift _ sT hsT) (pullback.lift_fst _ _ _)
    (pullback.lift _ kT hkT) (pullback.lift_fst _ _ _)
  exact prod_factor_of_isIso φ t₁ t₂

private lemma isInternalEqRel_of_reflexive [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {R X : C} {r₁ r₂ : R ⟶ X} (hmono : Mono (prod.lift r₁ r₂))
    {δ : X ⟶ R} (hδ₁ : δ ≫ r₁ = 𝟙 X) (hδ₂ : δ ≫ r₂ = 𝟙 X) : IsInternalEqRel r₁ r₂ := by
  rw [isInternalEqRel_iff]
  let Qs : PtCat R := ⟨pullback r₁ r₁, pullback.fst r₁ r₁, pullback.lift (𝟙 R) (𝟙 R) rfl,
    pullback.lift_fst _ _ _⟩
  let φs := prod.lift (pullback.fst r₁ r₁ ≫ r₂) (pullback.snd r₁ r₁ ≫ r₂)
  have : Mono (pullback.fst φs (prod.lift r₁ r₂)) := pullback.fst_of_mono
  have : IsIso (pullback.fst φs (prod.lift r₁ r₂)) := bourn_isIso_of_mono_of_fac hB δ Qs _
    (pullback.lift Qs.s (r₂ ≫ δ) (prod.hom_ext (by simp [Qs, φs, hδ₁]) (by simp [Qs, φs, hδ₂])))
    (pullback.lift_fst _ _ _)
    (pullback.lift (pullback.fst Qs.p δ) (pullback.fst Qs.p δ ≫ pullback.snd r₁ r₁)
      (prod.hom_ext (by
        have hc : pullback.fst Qs.p δ ≫ pullback.fst r₁ r₁ = pullback.snd Qs.p δ ≫ δ :=
          pullback.condition
        dsimp [Qs, φs] at hc ⊢; rw [assoc, prod.lift_fst, assoc, prod.lift_fst, ← assoc, hc, assoc,
          hδ₂, comp_id, assoc, ← pullback.condition, ← assoc, hc, assoc, hδ₁, comp_id])
        (by simp [Qs, φs]))) (pullback.lift_fst _ _ _)
  obtain ⟨dsym, hdsym₁, hdsym₂⟩ := prod_factor_of_isIso φs r₁ r₂
  obtain ⟨dtr, hdtr₁, hdtr₂⟩ := bourn_span_prod_factor hB hδ₂ hδ₁
    (prod.lift (pullback.fst r₂ r₁ ≫ r₁) (pullback.snd r₂ r₁ ≫ r₂)) hmono (𝟙 R)
    (prod.hom_ext (by simp) (by simp [hδ₂])) (𝟙 R) (prod.hom_ext (by simp [hδ₁]) (by simp))
  exact ⟨fun _ _ _ hu₁ hu₂ ↦ (cancel_mono (prod.lift r₁ r₂)).mp (prod.hom_ext (by simp [hu₁])
    (by simp [hu₂])), ⟨δ, hδ₁, hδ₂⟩,
    ⟨pullback.lift (𝟙 R) (r₁ ≫ δ) (by rw [id_comp, assoc, hδ₁, comp_id]) ≫ dsym,
      by simp [φs, hdsym₁], by simp [φs, hdsym₂, hδ₂]⟩,
    fun _ a b hab ↦ ⟨pullback.lift a b hab ≫ dtr, by simp [hdtr₁], by simp [hdtr₂]⟩⟩

private lemma isInternalEqRel_swap {R A : C} {r₁ r₂ : R ⟶ A} (hr : IsInternalEqRel r₁ r₂) :
    IsInternalEqRel r₂ r₁ :=
  (isInternalEqRel_iff r₂ r₁).mpr ⟨fun _ _ _ h₁ h₂ ↦ hr.hom_ext h₂ h₁,
    let ⟨δ, h₁, h₂⟩ := hr.refl; ⟨δ, h₂, h₁⟩, let ⟨σ, h₁, h₂⟩ := hr.symm; ⟨σ, h₂, h₁⟩,
    fun _ a b hab ↦ let ⟨c, hc₁, hc₂⟩ := hr.trans b a hab.symm; ⟨c, hc₂, hc₁⟩⟩

private lemma isInternalEqRel_comp_iso {R A B : C} {r₁ r₂ : R ⟶ A} (hr : IsInternalEqRel r₁ r₂)
    (e : A ≅ B) : IsInternalEqRel (r₁ ≫ e.hom) (r₂ ≫ e.hom) :=
  (isInternalEqRel_iff _ _).mpr ⟨fun _ _ _ h₁ h₂ ↦ hr.hom_ext
    ((cancel_mono e.hom).mp (by simpa only [assoc] using h₁))
    ((cancel_mono e.hom).mp (by simpa only [assoc] using h₂)),
    let ⟨δ, h₁, h₂⟩ := hr.refl; ⟨e.inv ≫ δ, by rw [assoc, ← assoc δ, h₁, id_comp, e.inv_hom_id],
      by rw [assoc, ← assoc δ, h₂, id_comp, e.inv_hom_id]⟩,
    let ⟨σ, h₁, h₂⟩ := hr.symm; ⟨σ, by rw [← assoc, h₁], by rw [← assoc, h₂]⟩, fun _ a b hab ↦ by
      obtain ⟨c, hc₁, hc₂⟩ := hr.trans a b
        ((cancel_mono e.hom).mp (by simpa only [assoc] using hab))
      exact ⟨c, by rw [← assoc, hc₁, assoc], by rw [← assoc, hc₂, assoc]⟩⟩

private lemma isInternalEqRel_symm_iso {R A : C} {r₁ r₂ : R ⟶ A} (hr : IsInternalEqRel r₁ r₂)
    {σ : R ⟶ R} (hσ₁ : σ ≫ r₁ = r₂) (hσ₂ : σ ≫ r₂ = r₁) : σ ≫ σ = 𝟙 R :=
  hr.hom_ext (by rw [assoc, hσ₁, hσ₂, id_comp]) (by rw [assoc, hσ₂, hσ₁, id_comp])

private lemma isInternalEqRel_mono_lift [HasBinaryProducts C] {R A : C} {r₁ r₂ : R ⟶ A}
    (hr : IsInternalEqRel r₁ r₂) : Mono (prod.lift r₁ r₂) :=
  ⟨fun _ _ h ↦ hr.hom_ext (by simpa only [assoc, prod.lift_fst] using h =≫ prod.fst)
    (by simpa only [assoc, prod.lift_snd] using h =≫ prod.snd)⟩

/-! ### Centralizing double equivalence relations and Smith connectors -/

/-- A centralizing double equivalence relation `(D, ρ₁, ρ₂, π₁, π₂)` on `(R, r₁, r₂)` and
`(S, s₁, s₂)`: vertical and horizontal internal equivalence relations commuting in all four squares
with `(ρ₁, π₁, r₁, s₁)` a pullback square. -/
structure IsCentralizingDoubleRel {D R S A : C} (ρ₁ ρ₂ : D ⟶ R) (π₁ π₂ : D ⟶ S)
    (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A) : Prop where
  /-- Vertical internal equivalence relation `(ρ₁, ρ₂)`. -/
  isInternalEqRel_ρ : IsInternalEqRel ρ₁ ρ₂
  /-- Horizontal internal equivalence relation `(π₁, π₂)`. -/
  isInternalEqRel_π : IsInternalEqRel π₁ π₂
  /-- Commutativity `ρ₁ ≫ r₁ = π₁ ≫ s₁`. -/
  w₁₁ : ρ₁ ≫ r₁ = π₁ ≫ s₁
  /-- Commutativity `ρ₁ ≫ r₂ = π₂ ≫ s₁`. -/
  w₁₂ : ρ₁ ≫ r₂ = π₂ ≫ s₁
  /-- Commutativity `ρ₂ ≫ r₁ = π₁ ≫ s₂`. -/
  w₂₁ : ρ₂ ≫ r₁ = π₁ ≫ s₂
  /-- Commutativity `ρ₂ ≫ r₂ = π₂ ≫ s₂`. -/
  w₂₂ : ρ₂ ≫ r₂ = π₂ ≫ s₂
  /-- Pullback square `(ρ₁, π₁, r₁, s₁)`. -/
  isPullback_ρ₁_π₁ : IsPullback ρ₁ π₁ r₁ s₁

/-- Definitional characterization of `CategoryTheory.IsCentralizingDoubleRel`. -/
@[grind =] lemma isCentralizingDoubleRel_iff {D R S A : C} (ρ₁ ρ₂ : D ⟶ R) (π₁ π₂ : D ⟶ S)
    (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A) :
    IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂ ↔
      IsInternalEqRel ρ₁ ρ₂ ∧ IsInternalEqRel π₁ π₂ ∧ ρ₁ ≫ r₁ = π₁ ≫ s₁ ∧
        ρ₁ ≫ r₂ = π₂ ≫ s₁ ∧ ρ₂ ≫ r₁ = π₁ ≫ s₂ ∧ ρ₂ ≫ r₂ = π₂ ≫ s₂ ∧ IsPullback ρ₁ π₁ r₁ s₁ :=
  ⟨fun h ↦ ⟨h.isInternalEqRel_ρ, h.isInternalEqRel_π, h.w₁₁, h.w₁₂, h.w₂₁, h.w₂₂,
      h.isPullback_ρ₁_π₁⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

namespace IsCentralizingDoubleRel
variable {D R S A : C} {ρ₁ ρ₂ : D ⟶ R} {π₁ π₂ : D ⟶ S} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
/-- Transposing a centralizing double equivalence relation swaps `(R, r₁, r₂)` and `(S, s₁, s₂)`. -/
lemma flip (h : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂) :
    IsCentralizingDoubleRel π₁ π₂ ρ₁ ρ₂ s₁ s₂ r₁ r₂ :=
  ⟨h.isInternalEqRel_π, h.isInternalEqRel_ρ, h.w₁₁.symm, h.w₂₁.symm, h.w₁₂.symm, h.w₂₂.symm,
    h.isPullback_ρ₁_π₁.flip⟩

/-- Second pullback square `(ρ₂, π₁, r₁, s₂)`. -/
lemma isPullback_ρ₂_π₁ (h : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    (hs : IsInternalEqRel s₁ s₂) : IsPullback ρ₂ π₁ r₁ s₂ := by
  obtain ⟨σρ, hσρ₁, hσρ₂⟩ := h.isInternalEqRel_ρ.symm; obtain ⟨σS, hσS₁, hσS₂⟩ := hs.symm
  have hρ := isInternalEqRel_symm_iso h.isInternalEqRel_ρ hσρ₁ hσρ₂
  have hS := isInternalEqRel_symm_iso hs hσS₁ hσS₂
  exact h.isPullback_ρ₁_π₁.of_iso ⟨σρ, σρ, hρ, hρ⟩ (Iso.refl R) ⟨σS, σS, hS, hS⟩ (Iso.refl A)
    (by simp [hσρ₂]) (hs.hom_ext (by dsimp only; rw [assoc, hσS₁, ← h.w₂₁, ← hσρ₁, assoc, h.w₁₁,
      assoc]) (by dsimp only; rw [assoc, hσS₂, ← h.w₁₁, ← hσρ₂, assoc, h.w₂₁, assoc]))
    (by simp) (by simp [hσS₂])

/-- Third pullback square `(ρ₁, π₂, r₂, s₁)`. -/
lemma isPullback_ρ₁_π₂ (h : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    (hr : IsInternalEqRel r₁ r₂) : IsPullback ρ₁ π₂ r₂ s₁ := (h.flip.isPullback_ρ₂_π₁ hr).flip

/-- Swapping `(r₁, r₂)` and `(π₁, π₂)` preserves `IsCentralizingDoubleRel`. -/
lemma swap_horizontal (h : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    (hr : IsInternalEqRel r₁ r₂) : IsCentralizingDoubleRel ρ₁ ρ₂ π₂ π₁ r₂ r₁ s₁ s₂ :=
  ⟨h.isInternalEqRel_ρ, isInternalEqRel_swap h.isInternalEqRel_π,
    h.w₁₂, h.w₁₁, h.w₂₂, h.w₂₁, h.isPullback_ρ₁_π₂ hr⟩

/-- Fourth pullback square `(ρ₂, π₂, r₂, s₂)`. -/
lemma isPullback_ρ₂_π₂ (h : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂) : IsPullback ρ₂ π₂ r₂ s₂ :=
  (h.swap_horizontal hr).isPullback_ρ₂_π₁ hs

/-- Transporting a centralizing double relation across isomorphisms on `R` and `S`. -/
lemma of_iso {R' S' : C} {r₁' r₂' : R' ⟶ A} {s₁' s₂' : S' ⟶ A}
    (h : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    (eR : R ≅ R') (hr₁ : eR.hom ≫ r₁' = r₁) (hr₂ : eR.hom ≫ r₂' = r₂)
    (eS : S ≅ S') (hs₁ : eS.hom ≫ s₁' = s₁) (hs₂ : eS.hom ≫ s₂' = s₂) :
    IsCentralizingDoubleRel (ρ₁ ≫ eR.hom) (ρ₂ ≫ eR.hom) (π₁ ≫ eS.hom) (π₂ ≫ eS.hom)
      r₁' r₂' s₁' s₂' :=
  ⟨isInternalEqRel_comp_iso h.isInternalEqRel_ρ eR, isInternalEqRel_comp_iso h.isInternalEqRel_π eS,
    by rw [assoc, hr₁, assoc, hs₁, h.w₁₁], by rw [assoc, hr₂, assoc, hs₁, h.w₁₂],
    by rw [assoc, hr₁, assoc, hs₂, h.w₂₁], by rw [assoc, hr₂, assoc, hs₂, h.w₂₂],
    h.isPullback_ρ₁_π₁.of_iso (Iso.refl D) eR eS (Iso.refl A)
      (by simp) (by simp) (by simp [hr₁]) (by simp [hs₁])⟩
end IsCentralizingDoubleRel

/-- Two internal equivalence relations centralize each other if they admit a centralizing double
equivalence relation. -/
def SmithCentralize {R S A : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A) : Prop :=
  ∃ (D : C) (ρ₁ ρ₂ : D ⟶ R) (π₁ π₂ : D ⟶ S), IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂

/-- Definitional characterization of `CategoryTheory.SmithCentralize`. -/
@[grind =] lemma smithCentralize_iff {R S A : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A) :
    SmithCentralize r₁ r₂ s₁ s₂ ↔ ∃ (D : C) (ρ₁ ρ₂ : D ⟶ R) (π₁ π₂ : D ⟶ S),
      IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂ := Iff.rfl

/-- Symmetry of `SmithCentralize`. -/
lemma SmithCentralize.symm {R S A : C} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (h : SmithCentralize r₁ r₂ s₁ s₂) : SmithCentralize s₁ s₂ r₁ r₂ :=
  let ⟨D, ρ₁, ρ₂, π₁, π₂, hD⟩ := h; ⟨D, π₁, π₂, ρ₁, ρ₂, hD.flip⟩

/-- Existence of a relative Smith connector `p : pullback r₂ s₁ ⟶ B` along `g : A ⟶ B`. -/
def HasRelativeSmithConnector {R S A B : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A) [HasPullback r₂ s₁]
    (g : A ⟶ B) : Prop :=
  ∃ (p : pullback r₂ s₁ ⟶ B) (δR : A ⟶ R) (δS : A ⟶ S), δR ≫ r₁ = 𝟙 A ∧ δS ≫ s₂ = 𝟙 A ∧
    ∃ (hδR₂ : δR ≫ r₂ = 𝟙 A) (hδS₁ : δS ≫ s₁ = 𝟙 A),
      pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]) ≫ p = r₁ ≫ g ∧
      pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]) ≫ p = s₂ ≫ g

/-- Definitional characterization of `CategoryTheory.HasRelativeSmithConnector`. -/
@[grind =] lemma hasRelativeSmithConnector_iff {R S A B : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A)
    [HasPullback r₂ s₁] (g : A ⟶ B) :
    HasRelativeSmithConnector r₁ r₂ s₁ s₂ g ↔
      ∃ (p : pullback r₂ s₁ ⟶ B) (δR : A ⟶ R) (δS : A ⟶ S), δR ≫ r₁ = 𝟙 A ∧ δS ≫ s₂ = 𝟙 A ∧
        ∃ (hδR₂ : δR ≫ r₂ = 𝟙 A) (hδS₁ : δS ≫ s₁ = 𝟙 A),
          pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]) ≫ p = r₁ ≫ g ∧
          pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]) ≫ p = s₂ ≫ g :=
  Iff.rfl

/-- A morphism `p : pullback r₂ s₁ ⟶ A` is a Smith connector between `(r₁, r₂)` and `(s₁, s₂)`. -/
def IsSmithConnector {R S A : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A) [HasPullback r₂ s₁]
    (p : pullback r₂ s₁ ⟶ A) : Prop :=
  ∃ (δR : A ⟶ R) (δS : A ⟶ S), δR ≫ r₁ = 𝟙 A ∧ δS ≫ s₂ = 𝟙 A ∧
    ∃ (hδR₂ : δR ≫ r₂ = 𝟙 A) (hδS₁ : δS ≫ s₁ = 𝟙 A),
      pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]) ≫ p = r₁ ∧
      pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]) ≫ p = s₂

/-- Definitional characterization of `CategoryTheory.IsSmithConnector`. -/
@[grind =] lemma isSmithConnector_iff {R S A : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A)
    [HasPullback r₂ s₁] (p : pullback r₂ s₁ ⟶ A) :
    IsSmithConnector r₁ r₂ s₁ s₂ p ↔
      ∃ (δR : A ⟶ R) (δS : A ⟶ S), δR ≫ r₁ = 𝟙 A ∧ δS ≫ s₂ = 𝟙 A ∧
        ∃ (hδR₂ : δR ≫ r₂ = 𝟙 A) (hδS₁ : δS ≫ s₁ = 𝟙 A),
          pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]) ≫ p = r₁ ∧
          pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]) ≫ p = s₂ :=
  Iff.rfl

/-- Existence of a Smith connector `p : pullback r₂ s₁ ⟶ A` between `(r₁, r₂)` and `(s₁, s₂)`. -/
def HasSmithConnector {R S A : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A) [HasPullback r₂ s₁] : Prop :=
  ∃ p, IsSmithConnector r₁ r₂ s₁ s₂ p

/-- Definitional characterization of `CategoryTheory.HasSmithConnector`. -/
@[grind =] lemma hasSmithConnector_iff {R S A : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A)
    [HasPullback r₂ s₁] :
    HasSmithConnector r₁ r₂ s₁ s₂ ↔ ∃ p, IsSmithConnector r₁ r₂ s₁ s₂ p := Iff.rfl

/-- A relative Smith connector along `𝟙 A` is the same as a Smith connector. -/
@[simp, grind =] lemma hasRelativeSmithConnector_id_iff {R S A : C} (r₁ r₂ : R ⟶ A) (s₁ s₂ : S ⟶ A)
    [HasPullback r₂ s₁] :
    HasRelativeSmithConnector r₁ r₂ s₁ s₂ (𝟙 A) ↔ HasSmithConnector r₁ r₂ s₁ s₂ := by
  simp only [HasRelativeSmithConnector, HasSmithConnector, IsSmithConnector, comp_id]

/-- Uniqueness of Smith connectors in a finitely complete Bourn-protomodular category. -/
lemma isSmithConnector_unique [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {R S A : C} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂)
    {p p' : pullback r₂ s₁ ⟶ A} (hp : IsSmithConnector r₁ r₂ s₁ s₂ p)
    (hp' : IsSmithConnector r₁ r₂ s₁ s₂ p') : p = p' := by
  obtain ⟨δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, hp1, hp2⟩ := hp
  obtain ⟨δR', δS', hδR₁', hδS₂', hδR₂', hδS₁', hp1', hp2'⟩ := hp'
  cases hr.hom_ext (hδR₁'.trans hδR₁.symm) (hδR₂'.trans hδR₂.symm)
  cases hs.hom_ext (hδS₁'.trans hδS₁.symm) (hδS₂'.trans hδS₂.symm)
  have : IsIso (equalizer.ι p p') := bourn_span_isIso hB hδR₂ hδS₁ (equalizer.ι p p')
    (equalizer.lift _ (hp1.trans hp1'.symm)) (equalizer.lift_ι _ _)
    (equalizer.lift _ (hp2.trans hp2'.symm)) (equalizer.lift_ι _ _)
  exact (cancel_epi (equalizer.ι p p')).mp (equalizer.condition p p')

private lemma isSmithConnector_of_centralizing [HasPullbacks C] {D R S A : C}
    {ρ₁ ρ₂ : D ⟶ R} {π₁ π₂ : D ⟶ S} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂)
    (hD : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂) :
    IsSmithConnector r₁ r₂ s₁ s₂ ((hD.isPullback_ρ₁_π₂ hr).lift (pullback.fst r₂ s₁)
      (pullback.snd r₂ s₁) pullback.condition ≫ ρ₂ ≫ r₁) := by
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.refl; obtain ⟨δS, hδS₁, hδS₂⟩ := hs.refl
  obtain ⟨δρ, hδρ₁, hδρ₂⟩ := hD.isInternalEqRel_ρ.refl
  obtain ⟨δπ, hδπ₁, hδπ₂⟩ := hD.isInternalEqRel_π.refl
  have hp := hD.isPullback_ρ₁_π₂ hr; let e := hp.lift _ _ pullback.condition
  refine ⟨δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, ?_, ?_⟩
  · have hδρ_π₂ : δρ ≫ π₂ = r₂ ≫ δS := hs.hom_ext
      (by rw [assoc, ← hD.w₁₂, ← assoc, hδρ₁, id_comp, assoc, hδS₁, comp_id])
      (by rw [assoc, ← hD.w₂₂, ← assoc, hδρ₂, id_comp, assoc, hδS₂, comp_id])
    rw [← assoc, show _ ≫ e = δρ from hp.hom_ext (by simp [e, hδρ₁]) (by simp [e, hδρ_π₂]),
      ← assoc, hδρ₂, id_comp]
  · have hδπ_ρ₁ : δπ ≫ ρ₁ = s₁ ≫ δR := hr.hom_ext
      (by rw [assoc, hD.w₁₁, ← assoc, hδπ₁, id_comp, assoc, hδR₁, comp_id])
      (by rw [assoc, hD.w₁₂, ← assoc, hδπ₂, id_comp, assoc, hδR₂, comp_id])
    rw [← assoc, show _ ≫ e = δπ from hp.hom_ext (by simp [e, hδπ_ρ₁]) (by simp [e, hδπ₂]),
      hD.w₂₁, ← assoc, hδπ₁, id_comp]

/-- Every centralizing double equivalence relation yields a Smith connector. -/
lemma SmithCentralize.hasSmithConnector [HasPullbacks C] {R S A : C}
    {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A} (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂)
    (h : SmithCentralize r₁ r₂ s₁ s₂) : HasSmithConnector r₁ r₂ s₁ s₂ :=
  let ⟨_, _, _, _, _, hD⟩ := h; ⟨_, isSmithConnector_of_centralizing hr hs hD⟩

/-- In a finitely complete Bourn-protomodular category, a Smith connector produces a centralizing
double equivalence relation. -/
lemma HasSmithConnector.smithCentralize [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {R S A : C} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂)
    (h : HasSmithConnector r₁ r₂ s₁ s₂) : SmithCentralize r₁ r₂ s₁ s₂ := by
  obtain ⟨p, δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, hp1, hp2⟩ := h; obtain ⟨σR, hσR₁, hσR₂⟩ := hr.symm
  obtain ⟨α, hα₁, hα₂⟩ := bourn_span_prod_factor hB hδR₂ hδS₁
    (prod.lift (pullback.fst r₂ s₁ ≫ r₁) p) (isInternalEqRel_mono_lift hs) (r₁ ≫ δS)
    (prod.hom_ext (by simp [hδS₁]) (by simp [hp1, hδS₂])) (𝟙 S)
    (prod.hom_ext (by simp [hδR₁]) (by simp [hp2]))
  obtain ⟨β, hβ₁, hβ₂⟩ := bourn_span_prod_factor hB hδR₂ hδS₁
    (prod.lift p (pullback.snd r₂ s₁ ≫ s₂)) (isInternalEqRel_mono_lift hr) (𝟙 R)
    (prod.hom_ext (by simp [hp1]) (by simp [hδS₂])) (s₂ ≫ δR)
    (prod.hom_ext (by simp [hp2, hδR₁]) (by simp [hδR₂]))
  simp only [prod.lift_fst, prod.lift_snd] at hα₁ hα₂ hβ₁ hβ₂
  let D := pullback r₁ s₁; let ρ₁ := pullback.fst r₁ s₁; let π₁ := pullback.snd r₁ s₁
  let w : D ⟶ pullback r₂ s₁ := pullback.lift (ρ₁ ≫ σR) π₁ (by rw [assoc, hσR₂, pullback.condition])
  let π₂ : D ⟶ S := w ≫ α; let ρ₂ : D ⟶ R := w ≫ β ≫ σR
  have hw₁₁ : ρ₁ ≫ r₁ = π₁ ≫ s₁ := pullback.condition
  have hw₁₂ : ρ₁ ≫ r₂ = π₂ ≫ s₁ := by
    dsimp [π₂]; rw [assoc, hα₁, ← assoc, pullback.lift_fst, assoc, hσR₁]
  have hw₂₁ : ρ₂ ≫ r₁ = π₁ ≫ s₂ := by
    dsimp [ρ₂]; rw [assoc, assoc, hσR₁, hβ₂, ← assoc, pullback.lift_snd]
  have hw₂₂ : ρ₂ ≫ r₂ = π₂ ≫ s₂ := by dsimp [ρ₂, π₂]; rw [assoc, assoc, hσR₂, hβ₁, assoc, hα₂]
  have hmonoρ : Mono (prod.lift ρ₁ ρ₂) := ⟨fun u v h ↦ by
    have h1 := by simpa only [assoc, prod.lift_fst] using h =≫ prod.fst
    have h2 := by simpa only [assoc, prod.lift_snd] using h =≫ prod.snd
    exact pullback.hom_ext h1 (hs.hom_ext (by rw [assoc, ← hw₁₁, ← assoc, h1, assoc, hw₁₁, assoc])
      (by rw [assoc, ← hw₂₁, ← assoc, h2, assoc, hw₂₁, assoc]))⟩
  have hmonoπ : Mono (prod.lift π₁ π₂) := ⟨fun u v h ↦ by
    have h1 := by simpa only [assoc, prod.lift_fst] using h =≫ prod.fst
    have h2 := by simpa only [assoc, prod.lift_snd] using h =≫ prod.snd
    exact pullback.hom_ext (hr.hom_ext (by rw [assoc, hw₁₁, ← assoc, h1, assoc, ← hw₁₁, assoc])
      (by rw [assoc, hw₁₂, ← assoc, h2, assoc, ← hw₁₂, assoc])) h1⟩
  let δρ : R ⟶ D := pullback.lift (𝟙 R) (r₁ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id])
  have hδρ₂ : δρ ≫ ρ₂ = 𝟙 R := by
    have hδρw : δρ ≫ w = σR ≫ pullback.lift (𝟙 R) (r₂ ≫ δS)
        (by rw [id_comp, assoc, hδS₁, comp_id]) := pullback.hom_ext (by simp [δρ, w, ρ₁])
      (by rw [assoc, pullback.lift_snd, pullback.lift_snd, assoc, pullback.lift_snd, ← assoc, hσR₂])
    refine hr.hom_ext (by rw [assoc, hw₂₁, ← assoc, pullback.lift_snd, assoc, hδS₂, comp_id,
      id_comp]) ?_
    rw [assoc, hw₂₂, id_comp]; dsimp [π₂]; rw [← assoc, ← assoc, hδρw, assoc, assoc, hα₂, hp1, hσR₁]
  let δπ : S ⟶ D := pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₁, comp_id, id_comp])
  have hδπ₂ : δπ ≫ π₂ = 𝟙 S := by
    have hδRσ : δR ≫ σR = δR := hr.hom_ext (by rw [assoc, hσR₁, hδR₂, hδR₁])
      (by rw [assoc, hσR₂, hδR₁, hδR₂])
    have hδπw : δπ ≫ w = pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]) :=
      pullback.hom_ext (by simp [δπ, w, ρ₁, hδRσ]) (by simp [δπ, w, π₁])
    refine hs.hom_ext (by rw [assoc, ← hw₁₂, ← assoc, pullback.lift_fst, assoc, hδR₂, comp_id,
      id_comp]) ?_
    dsimp [π₂]; rw [← assoc, hδπw, assoc, hα₂, hp2, id_comp]
  exact ⟨D, ρ₁, ρ₂, π₁, π₂, isInternalEqRel_of_reflexive hB hmonoρ (pullback.lift_fst _ _ _) hδρ₂,
    isInternalEqRel_of_reflexive hB hmonoπ (pullback.lift_snd _ _ _) hδπ₂, hw₁₁, hw₁₂, hw₂₁, hw₂₂,
    IsPullback.of_hasPullback r₁ s₁⟩

/-- **Bourn--Gran Connector Theorem**: in any finitely complete Bourn-protomodular category,
two internal equivalence relations centralize each other iff they admit a Smith connector. -/
theorem smithCentralize_iff_hasSmithConnector [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {R S A : C} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂) :
    SmithCentralize r₁ r₂ s₁ s₂ ↔ HasSmithConnector r₁ r₂ s₁ s₂ :=
  ⟨fun h ↦ h.hasSmithConnector hr hs, fun h ↦ h.smithCentralize hB hr hs⟩

/-- In a finitely complete Bourn-protomodular category, a centralizing double equivalence relation
on `(r₁, r₂)` and `(s₁, s₂)` is unique up to isomorphism commuting with all four projections. -/
theorem IsCentralizingDoubleRel.uniqueUpToIso [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {D D' R S A : C} {ρ₁ ρ₂ : D ⟶ R} {π₁ π₂ : D ⟶ S} {ρ₁' ρ₂' : D' ⟶ R} {π₁' π₂' : D' ⟶ S}
    {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A} (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂)
    (h : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    (h' : IsCentralizingDoubleRel ρ₁' ρ₂' π₁' π₂' r₁ r₂ s₁ s₂) :
    ∃ e : D ≅ D', e.hom ≫ ρ₁' = ρ₁ ∧ e.hom ≫ ρ₂' = ρ₂ ∧ e.hom ≫ π₁' = π₁ ∧ e.hom ≫ π₂' = π₂ := by
  have hp := h.isPullback_ρ₁_π₂ hr; have hp' := h'.isPullback_ρ₁_π₂ hr
  let e : D ≅ D' := hp.isLimit.conePointUniqueUpToIso hp'.isLimit
  have heρ₁ : e.hom ≫ ρ₁' = ρ₁ := hp.isLimit.conePointUniqueUpToIso_hom_comp hp'.isLimit .left
  have heπ₂ : e.hom ≫ π₂' = π₂ := hp.isLimit.conePointUniqueUpToIso_hom_comp hp'.isLimit .right
  let l := hp.lift _ _ pullback.condition; let l' := hp'.lift _ _ pullback.condition
  have hle : l ≫ e.hom = l' := hp'.hom_ext (by rw [assoc, heρ₁, hp.lift_fst, hp'.lift_fst])
    (by rw [assoc, heπ₂, hp.lift_snd, hp'.lift_snd])
  have : IsIso l := ⟨⟨pullback.lift ρ₁ π₂ h.w₁₂, pullback.hom_ext (by simp [l]) (by simp [l]),
    hp.hom_ext (by simp [l]) (by simp [l])⟩⟩
  have hpeq := isSmithConnector_unique hB hr hs
    (isSmithConnector_of_centralizing hr hs h) (isSmithConnector_of_centralizing hr hs h')
  have heρ₂ : e.hom ≫ ρ₂' = ρ₂ := hr.hom_ext
    (by rw [assoc]; exact (cancel_epi l).mp (by rw [← assoc, hle, hpeq]))
    (by rw [assoc, h'.w₂₂, ← assoc, heπ₂, h.w₂₂])
  exact ⟨e, heρ₁, heρ₂, hs.hom_ext (by rw [assoc, ← h'.w₁₁, ← assoc, heρ₁, h.w₁₁])
    (by rw [assoc, ← h'.w₂₁, ← assoc, heρ₂, h.w₂₁]), heπ₂⟩

private lemma smithCentralize_wd {A : C} (r₁ r₂ s₁ s₂ : EffEqRelRep A)
    (hr : AntisymmRel (· ≤ ·) r₁ r₂) (hs : AntisymmRel (· ≤ ·) s₁ s₂) :
    SmithCentralize r₁.val.fst r₁.val.snd s₁.val.fst s₁.val.snd =
      SmithCentralize r₂.val.fst r₂.val.snd s₂.val.fst s₂.val.snd := by
  obtain ⟨eR, heR₁, heR₂⟩ := (EffEqRel.mk_eq_mk_iff r₁.property r₂.property).mp (Quotient.sound hr)
  obtain ⟨eS, heS₁, heS₂⟩ := (EffEqRel.mk_eq_mk_iff s₁.property s₂.property).mp (Quotient.sound hs)
  exact propext ⟨fun ⟨D, ρ₁, ρ₂, π₁, π₂, hD⟩ ↦ ⟨D, ρ₁ ≫ eR.hom, ρ₂ ≫ eR.hom, π₁ ≫ eS.hom,
      π₂ ≫ eS.hom, hD.of_iso eR heR₁ heR₂ eS heS₁ heS₂⟩,
    fun ⟨D, ρ₁, ρ₂, π₁, π₂, hD⟩ ↦ ⟨D, ρ₁ ≫ eR.inv, ρ₂ ≫ eR.inv, π₁ ≫ eS.inv, π₂ ≫ eS.inv,
      hD.of_iso eR.symm (by simp [← heR₁]) (by simp [← heR₂])
        eS.symm (by simp [← heS₁]) (by simp [← heS₂])⟩⟩

/-- Two effective equivalence relations `R, S : EffEqRel A` centralize each other in the sense of
Smith if their representatives satisfy `SmithCentralize`. -/
def EffEqRel.SmithCentralize {A : C} (R S : EffEqRel A) : Prop :=
  Quotient.lift₂ (fun r s : EffEqRelRep A ↦ CategoryTheory.SmithCentralize r.val.fst r.val.snd
    s.val.fst s.val.snd) (fun r₁ s₁ r₂ s₂ hr hs ↦ by exact smithCentralize_wd r₁ r₂ s₁ s₂ hr hs) R S

/-- Definitional unfolding of `CategoryTheory.EffEqRel.SmithCentralize`. -/
lemma EffEqRel.smithCentralize_def {A : C} (R S : EffEqRel A) :
    R.SmithCentralize S = Quotient.lift₂ (fun r s : EffEqRelRep A ↦
      CategoryTheory.SmithCentralize r.val.fst r.val.snd s.val.fst s.val.snd)
      (fun r₁ s₁ r₂ s₂ hr hs ↦ by exact smithCentralize_wd r₁ r₂ s₁ s₂ hr hs) R S := rfl

/-- Evaluation of `EffEqRel.SmithCentralize` on representatives. -/
@[simp, grind =] lemma EffEqRel.smithCentralize_mk_iff {R S A : C} {r₁ r₂ : R ⟶ A}
    (hr : IsEffectiveEqRel r₁ r₂) {s₁ s₂ : S ⟶ A} (hs : IsEffectiveEqRel s₁ s₂) :
    (EffEqRel.mk r₁ r₂ hr).SmithCentralize (EffEqRel.mk s₁ s₂ hs) ↔
      CategoryTheory.SmithCentralize r₁ r₂ s₁ s₂ := Iff.rfl

/-- Symmetry of `EffEqRel.SmithCentralize`. -/
lemma EffEqRel.SmithCentralize.symm {A : C} {R S : EffEqRel A} (h : R.SmithCentralize S) :
    S.SmithCentralize R :=
  EffEqRel.ind₂ (fun _ _ _ _ _ _ _ _ h ↦ CategoryTheory.SmithCentralize.symm h) R S h

/-- The discrete relation `⊥` centralizes every effective equivalence relation on the left. -/
@[simp] lemma EffEqRel.smithCentralize_bot_left {A : C} (S : EffEqRel A) :
    (⊥ : EffEqRel A).SmithCentralize S :=
  EffEqRel.ind (fun _ s₁ s₂ hs ↦ ⟨_, s₁, s₂, 𝟙 _, 𝟙 _, hs.isInternalEqRel,
    (isEffectiveEqRel_id _).isInternalEqRel, (comp_id _).trans (id_comp _).symm,
    (comp_id _).trans (id_comp _).symm, (comp_id _).trans (id_comp _).symm,
    (comp_id _).trans (id_comp _).symm, IsPullback.of_id_snd⟩) S

/-- The discrete relation `⊥` centralizes every effective equivalence relation on the right. -/
@[simp] lemma EffEqRel.smithCentralize_bot_right {A : C} (R : EffEqRel A) :
    R.SmithCentralize (⊥ : EffEqRel A) := (EffEqRel.smithCentralize_bot_left R).symm

private lemma hasRelativeSmithConnector_mono [HasPullbacks C] {R₁ R₂ S₁ S₂ A B : C}
    {r₁₁ r₁₂ : R₁ ⟶ A} {r₂₁ r₂₂ : R₂ ⟶ A} {s₁₁ s₁₂ : S₁ ⟶ A} {s₂₁ s₂₂ : S₂ ⟶ A}
    (hr₁ : IsInternalEqRel r₁₁ r₁₂) (hr₂ : IsInternalEqRel r₂₁ r₂₂)
    (hs₁ : IsInternalEqRel s₁₁ s₁₂) (hs₂ : IsInternalEqRel s₂₁ s₂₂)
    {u : R₁ ⟶ R₂} (hu₁ : u ≫ r₂₁ = r₁₁) (hu₂ : u ≫ r₂₂ = r₁₂)
    {v : S₁ ⟶ S₂} (hv₁ : v ≫ s₂₁ = s₁₁) (hv₂ : v ≫ s₂₂ = s₁₂)
    {g : A ⟶ B} (h : HasRelativeSmithConnector r₂₁ r₂₂ s₂₁ s₂₂ g) :
    HasRelativeSmithConnector r₁₁ r₁₂ s₁₁ s₁₂ g := by
  obtain ⟨p, δR₂, δS₂, hδR₂₁, hδS₂₂, hδR₂₂, hδS₂₁, hp1, hp2⟩ := h
  obtain ⟨δR₁, hδR₁₁, hδR₁₂⟩ := hr₁.refl; obtain ⟨δS₁, hδS₁₁, hδS₁₂⟩ := hs₁.refl
  have hδRu : δR₁ ≫ u = δR₂ := hr₂.hom_ext (by rw [assoc, hu₁, hδR₁₁, hδR₂₁])
    (by rw [assoc, hu₂, hδR₁₂, hδR₂₂])
  have hδSv : δS₁ ≫ v = δS₂ := hs₂.hom_ext (by rw [assoc, hv₁, hδS₁₁, hδS₂₁])
    (by rw [assoc, hv₂, hδS₁₂, hδS₂₂])
  let m := pullback.lift (pullback.fst r₁₂ s₁₁ ≫ u) (pullback.snd r₁₂ s₁₁ ≫ v)
    (by rw [assoc, hu₂, assoc, hv₁, pullback.condition])
  refine ⟨m ≫ p, δR₁, δS₁, hδR₁₁, hδS₁₂, hδR₁₂, hδS₁₁, ?_, ?_⟩
  · rw [← assoc, show _ ≫ m = u ≫ pullback.lift (𝟙 R₂) (r₂₂ ≫ δS₂)
      (by rw [id_comp, assoc, hδS₂₁, comp_id]) from pullback.hom_ext (by simp [m])
      (by simp [m, ← hu₂, assoc, hδSv]), assoc, hp1, ← assoc, hu₁]
  · rw [← assoc, show _ ≫ m = v ≫ pullback.lift (s₂₁ ≫ δR₂) (𝟙 S₂)
      (by rw [assoc, hδR₂₂, comp_id, id_comp]) from pullback.hom_ext
      (by simp [m, ← hv₁, assoc, hδRu]) (by simp [m]), assoc, hp2, ← assoc, hv₂]

private lemma hasRelativeSmithConnector_symm [HasPullbacks C] {R S A B : C}
    {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A} (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂)
    {g : A ⟶ B} (h : HasRelativeSmithConnector r₁ r₂ s₁ s₂ g) :
    HasRelativeSmithConnector s₁ s₂ r₁ r₂ g := by
  obtain ⟨p, δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, hp1, hp2⟩ := h
  obtain ⟨σR, hσR₁, hσR₂⟩ := hr.symm; obtain ⟨σS, hσS₁, hσS₂⟩ := hs.symm
  have hδRσ : δR ≫ σR = δR := hr.hom_ext (by rw [assoc, hσR₁, hδR₂, hδR₁])
    (by rw [assoc, hσR₂, hδR₁, hδR₂])
  have hδSσ : δS ≫ σS = δS := hs.hom_ext (by rw [assoc, hσS₁, hδS₂, hδS₁])
    (by rw [assoc, hσS₂, hδS₁, hδS₂])
  let τ := pullback.lift (pullback.snd s₂ r₁ ≫ σR) (pullback.fst s₂ r₁ ≫ σS)
    (by rw [assoc, hσR₂, assoc, hσS₁, pullback.condition.symm])
  refine ⟨τ ≫ p, δS, δR, hδS₁, hδR₂, hδS₂, hδR₁, ?_, ?_⟩
  · rw [← assoc, show _ ≫ τ = σS ≫ pullback.lift (s₁ ≫ δR) (𝟙 S)
      (by rw [assoc, hδR₂, comp_id, id_comp]) from pullback.hom_ext
      (by dsimp [τ]; rw [assoc, pullback.lift_fst, pullback.lift_snd_assoc, assoc, hδRσ,
        assoc, pullback.lift_fst, ← assoc, hσS₁])
      (by simp [τ]), assoc, hp2, ← assoc, hσS₂]
  · rw [← assoc, show _ ≫ τ = σR ≫ pullback.lift (𝟙 R) (r₂ ≫ δS)
      (by rw [id_comp, assoc, hδS₁, comp_id]) from pullback.hom_ext (by simp [τ])
      (by dsimp [τ]; rw [assoc, pullback.lift_snd, pullback.lift_fst_assoc, assoc, hδSσ,
        assoc, pullback.lift_snd, ← assoc, hσR₂]),
      assoc, hp1, ← assoc, hσR₁]

/-- Downward monotonicity of `EffEqRel.SmithCentralize` in a finitely complete Bourn-protomodular
category. -/
lemma EffEqRel.SmithCentralize.mono [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {A : C} {R₁ R₂ S₁ S₂ : EffEqRel A} (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂)
    (h : R₂.SmithCentralize S₂) : R₁.SmithCentralize S₁ := by
  induction R₁, R₂ using EffEqRel.ind₂ with | h r₁₁ r₁₂ hr₁ r₂₁ r₂₂ hr₂ =>
  induction S₁, S₂ using EffEqRel.ind₂ with | h s₁₁ s₁₂ hs₁ s₂₁ s₂₂ hs₂ =>
  obtain ⟨u, hu₁, hu₂⟩ := (EffEqRel.mk_le_mk_iff hr₁ hr₂).mp hR
  obtain ⟨v, hv₁, hv₂⟩ := (EffEqRel.mk_le_mk_iff hs₁ hs₂).mp hS
  rw [EffEqRel.smithCentralize_mk_iff, smithCentralize_iff_hasSmithConnector hB
    hr₁.isInternalEqRel hs₁.isInternalEqRel, ← hasRelativeSmithConnector_id_iff]
  rw [EffEqRel.smithCentralize_mk_iff, smithCentralize_iff_hasSmithConnector hB
    hr₂.isInternalEqRel hs₂.isInternalEqRel, ← hasRelativeSmithConnector_id_iff] at h
  exact hasRelativeSmithConnector_mono hr₁.isInternalEqRel hr₂.isInternalEqRel
    hs₁.isInternalEqRel hs₂.isInternalEqRel hu₁ hu₂ hv₁ hv₂ h

/-! ### Barr--Kock Pullback Theorem for vertical quotients -/

/-- **Barr--Kock Pullback Theorem** (first projection) for vertical quotients of a centralizing
double equivalence relation in any regular category. -/
theorem IsCentralizingDoubleRel.isPullback_fst_quot [Regular C]
    {D R S A E Q : C} {ρ₁ ρ₂ : D ⟶ R} {π₁ π₂ : D ⟶ S} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hD : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    {ψ : R ⟶ E} [IsRegularEpi ψ] (hψ : IsKernelPair ψ ρ₁ ρ₂)
    {φ : A ⟶ Q} (hφ : IsKernelPair φ s₁ s₂)
    {f₁Bar : E ⟶ Q} (hf₁ : ψ ≫ f₁Bar = r₁ ≫ φ) : IsPullback ψ r₁ f₁Bar φ := by
  let pE := pullback.fst f₁Bar φ; let pA := pullback.snd f₁Bar φ; let c := pullback.lift ψ r₁ hf₁
  have hc_mono : Mono c := ⟨fun {W} u v huv ↦ by
    have hψuv : u ≫ ψ = v ≫ ψ := by simpa only [assoc, c, pE, pullback.lift_fst] using huv =≫ pE
    have hr₁uv : u ≫ r₁ = v ≫ r₁ := by simpa only [assoc, c, pA, pullback.lift_snd] using huv =≫ pA
    let w : W ⟶ D := hψ.lift u v hψuv
    have hw₁ : w ≫ ρ₁ = u := hψ.lift_fst _ _ _; have hw₂ : w ≫ ρ₂ = v := hψ.lift_snd _ _ _
    obtain ⟨δρ, hδρ₁, hδρ₂⟩ := hD.isInternalEqRel_ρ.refl
    have hw_eq : w = u ≫ δρ := hD.isPullback_ρ₁_π₁.hom_ext (by rw [hw₁, assoc, hδρ₁, comp_id])
      (hφ.hom_ext (by rw [assoc, ← hD.w₁₁, ← assoc, hw₁, assoc, assoc, ← hD.w₁₁, ← assoc, assoc,
          ← assoc δρ, hδρ₁, id_comp])
        (by rw [assoc, ← hD.w₂₁, ← assoc, hw₂, ← hr₁uv, assoc, assoc, ← hD.w₂₁, ← assoc, assoc,
          ← assoc δρ, hδρ₂, id_comp]))
    rw [← hw₂, hw_eq, assoc, hδρ₂, comp_id]⟩
  let q₁ := pullback.fst ψ pE; let q₂ := pullback.snd ψ pE
  have hq₂_se : StrongEpi q₂ := inferInstance
  let α := hφ.lift (q₁ ≫ r₁) (q₂ ≫ pA) (by rw [assoc, ← hf₁, ← assoc,
    pullback.condition (f := ψ) (g := pE), assoc, pullback.condition (f := f₁Bar) (g := φ), assoc])
  let d := hD.isPullback_ρ₁_π₁.lift q₁ α (hφ.lift_fst _ _ _).symm
  have ht_fac : (d ≫ ρ₂) ≫ c = q₂ := pullback.hom_ext
    (by rw [assoc, pullback.lift_fst, assoc, ← hψ.w, ← assoc, hD.isPullback_ρ₁_π₁.lift_fst,
      pullback.condition])
    (by rw [assoc, pullback.lift_snd, assoc, hD.w₂₁, ← assoc, hD.isPullback_ρ₁_π₁.lift_snd,
      hφ.lift_snd])
  have : StrongEpi c := by rw [← ht_fac] at hq₂_se; exact strongEpi_of_strongEpi (d ≫ ρ₂) c
  have : IsIso c := isIso_of_mono_of_strongEpi c
  exact (IsPullback.of_hasPullback f₁Bar φ).of_iso (asIso c).symm (Iso.refl E) (Iso.refl A)
    (Iso.refl Q) (by simp [c]) (by simp [c]) (by simp) (by simp)

/-- **Barr--Kock Pullback Theorem** (second projection) for vertical quotients of a centralizing
double equivalence relation in any regular category. -/
theorem IsCentralizingDoubleRel.isPullback_snd_quot [Regular C]
    {D R S A E Q : C} {ρ₁ ρ₂ : D ⟶ R} {π₁ π₂ : D ⟶ S} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hD : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂) (hr : IsInternalEqRel r₁ r₂)
    {ψ : R ⟶ E} [IsRegularEpi ψ] (hψ : IsKernelPair ψ ρ₁ ρ₂)
    {φ : A ⟶ Q} (hφ : IsKernelPair φ s₁ s₂)
    {f₂Bar : E ⟶ Q} (hf₂ : ψ ≫ f₂Bar = r₂ ≫ φ) : IsPullback ψ r₂ f₂Bar φ :=
  (hD.swap_horizontal hr).isPullback_fst_quot hψ hφ hf₂

/-- Existence packaging of the Barr--Kock Pullback Theorem in a Barr-exact category. -/
theorem IsCentralizingDoubleRel.exists_vertical_quotients_isPullback
    (hExact : IsBarrExact C) {D R S A : C} {ρ₁ ρ₂ : D ⟶ R} {π₁ π₂ : D ⟶ S}
    {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hD : IsCentralizingDoubleRel ρ₁ ρ₂ π₁ π₂ r₁ r₂ s₁ s₂)
    (hr : IsInternalEqRel r₁ r₂) (hs : IsInternalEqRel s₁ s₂) :
    ∃ (E Q : C) (ψ : R ⟶ E) (φ : A ⟶ Q) (f₁Bar f₂Bar : E ⟶ Q) (δBar : Q ⟶ E),
      IsRegularEpi ψ ∧ IsRegularEpi φ ∧ IsKernelPair ψ ρ₁ ρ₂ ∧ IsKernelPair φ s₁ s₂ ∧
      ψ ≫ f₁Bar = r₁ ≫ φ ∧ ψ ≫ f₂Bar = r₂ ≫ φ ∧
      (∀ (δR : A ⟶ R), δR ≫ r₁ = 𝟙 A → δR ≫ r₂ = 𝟙 A → φ ≫ δBar = δR ≫ ψ) ∧
      δBar ≫ f₁Bar = 𝟙 Q ∧ δBar ≫ f₂Bar = 𝟙 Q ∧
      IsPullback ψ r₁ f₁Bar φ ∧ IsPullback ψ r₂ f₂Bar φ := by
  have : Regular C := hExact.regular
  obtain ⟨_, hψ⟩ :=
    (show IsEffectiveEqRel ρ₁ ρ₂ from hExact.exists_isKernelPair hD.isInternalEqRel_ρ
      ).hasCoequalizer_and_isKernelPair
  obtain ⟨_, hφ⟩ :=
    (show IsEffectiveEqRel s₁ s₂ from hExact.exists_isKernelPair hs).hasCoequalizer_and_isKernelPair
  let ψ := coequalizer.π ρ₁ ρ₂; let φ := coequalizer.π s₁ s₂
  have hψre : IsRegularEpi ψ := ⟨⟨coequalizerRegular ρ₁ ρ₂⟩⟩
  have hφre : IsRegularEpi φ := ⟨⟨coequalizerRegular s₁ s₂⟩⟩
  have : Epi φ := hφre.regularEpi.some.epi
  let f₁Bar : coequalizer ρ₁ ρ₂ ⟶ coequalizer s₁ s₂ := coequalizer.desc (r₁ ≫ φ)
    (by rw [← assoc, hD.w₁₁, assoc, hφ.w, ← assoc, ← hD.w₂₁, assoc])
  let f₂Bar : coequalizer ρ₁ ρ₂ ⟶ coequalizer s₁ s₂ := coequalizer.desc (r₂ ≫ φ)
    (by rw [← assoc, hD.w₁₂, assoc, hφ.w, ← assoc, ← hD.w₂₂, assoc])
  have hf₁ : ψ ≫ f₁Bar = r₁ ≫ φ := coequalizer.π_desc _ _
  have hf₂ : ψ ≫ f₂Bar = r₂ ≫ φ := coequalizer.π_desc _ _
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.refl; obtain ⟨δπ, hδπ₁, hδπ₂⟩ := hD.isInternalEqRel_π.refl
  have hδπρ₁ : δπ ≫ ρ₁ = s₁ ≫ δR := hr.hom_ext
    (by rw [assoc, hD.w₁₁, ← assoc, hδπ₁, id_comp, assoc, hδR₁, comp_id])
    (by rw [assoc, hD.w₁₂, ← assoc, hδπ₂, id_comp, assoc, hδR₂, comp_id])
  have hδπρ₂ : δπ ≫ ρ₂ = s₂ ≫ δR := hr.hom_ext
    (by rw [assoc, hD.w₂₁, ← assoc, hδπ₁, id_comp, assoc, hδR₁, comp_id])
    (by rw [assoc, hD.w₂₂, ← assoc, hδπ₂, id_comp, assoc, hδR₂, comp_id])
  let δBar : coequalizer s₁ s₂ ⟶ coequalizer ρ₁ ρ₂ := coequalizer.desc (δR ≫ ψ)
    (by rw [← assoc, ← hδπρ₁, assoc, hψ.w, ← assoc, hδπρ₂, assoc])
  have hδ_fac : φ ≫ δBar = δR ≫ ψ := coequalizer.π_desc _ _
  exact ⟨_, _, ψ, φ, f₁Bar, f₂Bar, δBar, hψre, hφre, hψ, hφ, hf₁, hf₂,
    fun δR' h₁ h₂ ↦ by rw [hr.hom_ext (h₁.trans hδR₁.symm) (h₂.trans hδR₂.symm)]; exact hδ_fac,
    (cancel_epi φ).mp (by rw [← assoc, hδ_fac, assoc, hf₁, ← assoc, hδR₁, id_comp, comp_id]),
    (cancel_epi φ).mp (by rw [← assoc, hδ_fac, assoc, hf₂, ← assoc, hδR₂, id_comp, comp_id]),
    hD.isPullback_fst_quot hψ hφ hf₁, hD.isPullback_snd_quot hr hψ hφ hf₂⟩

/-! ### Smith--Pedicchio commutator and iterated commutators -/

private lemma ofKernelPair_eq_regQuot [Regular C] {A B : C} (g : A ⟶ B) [IsRegularEpi g]
    [HasPullback g g] : EffEqRel.ofKernelPair g = regQuotOrderIsoEffEqRel A (RegQuot.mk g) :=
  le_antisymm ((EffEqRel.mk_le_mk_iff _ _).mpr ⟨pullback.lift _ _ pullback.condition,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩)
    ((EffEqRel.mk_le_mk_iff _ _).mpr ⟨pullback.lift _ _ pullback.condition,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩)

section SmithPedicchioCommutator
variable [HasZeroMorphisms C]

private lemma hasCoequalizers_of_isSemiAbelian (hC : IsSemiAbelian C) : HasCoequalizers C := by
  have : Regular C := hC.regular; have : HasBinaryCoproducts C := hC.hasBinaryCoproducts
  have hB : IsBournProtomodular C := hC.isHomological.isBournProtomodular
  have : ∀ {X Y : C} (u v : X ⟶ Y), HasCoequalizer u v := fun {X Y} u v ↦ by
    let φ : X ⨿ Y ⟶ Y ⨯ Y := coprod.desc (prod.lift u v) (prod.lift (𝟙 Y) (𝟙 Y))
    let fac := Regular.strongEpiMonoFactorisation φ
    let t₁ := fac.m ≫ prod.fst; let t₂ := fac.m ≫ prod.snd
    have hmono : Mono (prod.lift t₁ t₂) := by
      rw [show prod.lift t₁ t₂ = fac.m from prod.hom_ext (by simp [t₁]) (by simp [t₂])]
      exact fac.m_mono
    have hfinr : (coprod.inr ≫ fac.e) ≫ fac.m = prod.lift (𝟙 Y) (𝟙 Y) := by
      rw [assoc, fac.fac]; exact coprod.inr_desc _ _
    have hfinl : (coprod.inl ≫ fac.e) ≫ fac.m = prod.lift u v := by
      rw [assoc, fac.fac]; exact coprod.inl_desc _ _
    obtain ⟨_, _, hkp⟩ := hC.isBarrExact.exists_isKernelPair (isInternalEqRel_of_reflexive hB hmono
      (by dsimp [t₁]; rw [← assoc, hfinr, prod.lift_fst])
      (by dsimp [t₂]; rw [← assoc, hfinr, prod.lift_snd]))
    have : HasCoequalizer t₁ t₂ := Regular.hasCoequalizer_of_isKernelPair hkp
    let π := coequalizer.π t₁ t₂
    have : Epi fac.e := (IsRegularEpi.getStruct fac.e).epi; have : Epi π := inferInstance
    have hu_t : (coprod.inl ≫ fac.e) ≫ t₁ = u := by dsimp [t₁]; rw [← assoc, hfinl, prod.lift_fst]
    have hv_t : (coprod.inl ≫ fac.e) ≫ t₂ = v := by dsimp [t₂]; rw [← assoc, hfinl, prod.lift_snd]
    have hw : u ≫ π = v ≫ π := by
      rw [← hu_t, ← hv_t, assoc (coprod.inl ≫ fac.e), assoc (coprod.inl ≫ fac.e),
        coequalizer.condition]
    have hs (s : Cofork u v) : t₁ ≫ s.π = t₂ ≫ s.π := (cancel_epi fac.e).mp <| by
      dsimp only [t₁, t₂]; rw [← assoc, ← assoc, fac.fac, ← assoc, ← assoc, fac.fac]
      exact coprod.hom_ext
        (by dsimp [φ]; simp only [← assoc, coprod.inl_desc, prod.lift_fst, prod.lift_snd]
            exact s.condition)
        (by dsimp [φ]; simp only [← assoc, coprod.inr_desc, prod.lift_fst, prod.lift_snd])
    exact ⟨⟨⟨Cofork.ofπ π hw, Cofork.IsColimit.mk _ (fun s ↦ coequalizer.desc s.π (hs s))
      (fun _ ↦ coequalizer.π_desc _ _)
      (fun _ _ hm ↦ (cancel_epi π).mp (hm.trans (coequalizer.π_desc _ _).symm))⟩⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair C

private lemma hasPushouts_of_isSemiAbelian (hC : IsSemiAbelian C) : HasPushouts C :=
  have : HasBinaryCoproducts C := hC.hasBinaryCoproducts
  have : HasCoequalizers C := hasCoequalizers_of_isSemiAbelian hC
  hasPushouts_of_hasBinaryCoproducts_of_hasCoequalizers C

/-- Pedicchio's universal connector quotient morphism `A ⟶ Q` for two effective equivalence
relations `(r₁, r₂)` and `(s₁, s₂)` on `A` in a semi-abelian category. -/
noncomputable def smithCommQuot (hC : IsSemiAbelian C) {R S A : C}
    (r₁ r₂ : R ⟶ A) (hr : IsEffectiveEqRel r₁ r₂)
    (s₁ s₂ : S ⟶ A) (hs : IsEffectiveEqRel s₁ s₂) : Σ Q : C, A ⟶ Q :=
  have : Regular C := hC.regular
  have : HasPushouts C := by exact hasPushouts_of_isSemiAbelian hC
  have : HasCoequalizers C := by exact hasCoequalizers_of_isSemiAbelian hC
  let δR := hr.isInternalEqRel.refl.choose; let δS := hs.isInternalEqRel.refl.choose
  let i₁ := pullback.lift (𝟙 R) (r₂ ≫ δS)
    (by rw [id_comp, assoc, hs.isInternalEqRel.refl.choose_spec.1, comp_id])
  let i₂ := pullback.lift (s₁ ≫ δR) (𝟙 S)
    (by rw [assoc, hr.isInternalEqRel.refl.choose_spec.2, comp_id, id_comp])
  let j : pushout δR δS ⟶ pullback r₂ s₁ := pushout.desc i₁ i₂ (pullback.hom_ext
    (by rw [assoc, pullback.lift_fst, comp_id, assoc, pullback.lift_fst, ← assoc,
      hs.isInternalEqRel.refl.choose_spec.1, id_comp])
    (by rw [assoc, pullback.lift_snd, assoc, pullback.lift_snd, comp_id, ← assoc,
      hr.isInternalEqRel.refl.choose_spec.2, id_comp]))
  let ψ : pushout δR δS ⟶ A := pushout.desc r₁ s₂
    (hr.isInternalEqRel.refl.choose_spec.1.trans hs.isInternalEqRel.refl.choose_spec.2.symm)
  ⟨coequalizer (pullback.fst j j ≫ ψ) (pullback.snd j j ≫ ψ),
    coequalizer.π (pullback.fst j j ≫ ψ) (pullback.snd j j ≫ ψ)⟩

private lemma smithCommQuot_isRegularEpi (hC : IsSemiAbelian C) {R S A : C}
    (r₁ r₂ : R ⟶ A) (hr : IsEffectiveEqRel r₁ r₂) (s₁ s₂ : S ⟶ A) (hs : IsEffectiveEqRel s₁ s₂) :
    IsRegularEpi (smithCommQuot hC r₁ r₂ hr s₁ s₂ hs).2 :=
  have : Regular C := hC.regular; have : HasPushouts C := hasPushouts_of_isSemiAbelian hC
  have : HasCoequalizers C := hasCoequalizers_of_isSemiAbelian hC; ⟨⟨coequalizerRegular _ _⟩⟩

private lemma smithCommQuot_le_ofKernelPair_iff (hC : IsSemiAbelian C) {R S A B : C}
    (r₁ r₂ : R ⟶ A) (hr : IsEffectiveEqRel r₁ r₂) (s₁ s₂ : S ⟶ A) (hs : IsEffectiveEqRel s₁ s₂)
    (g : A ⟶ B) [IsRegularEpi g] [HasPullback r₂ s₁] [HasPullback g g]
    [HasPullback (smithCommQuot hC r₁ r₂ hr s₁ s₂ hs).2 (smithCommQuot hC r₁ r₂ hr s₁ s₂ hs).2] :
    EffEqRel.ofKernelPair (smithCommQuot hC r₁ r₂ hr s₁ s₂ hs).2 ≤ EffEqRel.ofKernelPair g ↔
      HasRelativeSmithConnector r₁ r₂ s₁ s₂ g := by
  have : Regular C := hC.regular; have : HasPushouts C := hasPushouts_of_isSemiAbelian hC
  have : HasCoequalizers C := hasCoequalizers_of_isSemiAbelian hC
  have hB : IsBournProtomodular C := hC.isHomological.isBournProtomodular
  let δR := hr.isInternalEqRel.refl.choose; let δS := hs.isInternalEqRel.refl.choose
  have ⟨hδR₁, hδR₂⟩ := hr.isInternalEqRel.refl.choose_spec
  have ⟨hδS₁, hδS₂⟩ := hs.isInternalEqRel.refl.choose_spec
  let i₁ := pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id])
  let i₂ := pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp])
  have hi_w : δR ≫ i₁ = δS ≫ i₂ := pullback.hom_ext
    (by rw [assoc, pullback.lift_fst, comp_id, assoc, pullback.lift_fst, ← assoc, hδS₁, id_comp])
    (by rw [assoc, pullback.lift_snd, assoc, pullback.lift_snd, comp_id, ← assoc, hδR₂, id_comp])
  let j : pushout δR δS ⟶ pullback r₂ s₁ := pushout.desc i₁ i₂ hi_w
  let ψ : pushout δR δS ⟶ A := pushout.desc r₁ s₂ (hδR₁.trans hδS₂.symm)
  let q := coequalizer.π (pullback.fst j j ≫ ψ) (pullback.snd j j ≫ ψ)
  have hq_re : IsRegularEpi q := ⟨⟨coequalizerRegular _ _⟩⟩
  have hj_re : IsRegularEpi j := by
    let fac := Regular.strongEpiMonoFactorisation j
    have : IsIso fac.m := bourn_span_isIso hB hδR₂ hδS₁ fac.m (pushout.inl δR δS ≫ fac.e)
      (by rw [assoc, fac.fac, pushout.inl_desc]) (pushout.inr δR δS ≫ fac.e)
      (by rw [assoc, fac.fac, pushout.inr_desc])
    have : StrongEpi j := by rw [← fac.fac]; exact strongEpi_comp fac.e fac.m
    exact isRegularEpi_of_strongEpi j
  have hle_iff : EffEqRel.ofKernelPair q ≤ EffEqRel.ofKernelPair g ↔
      pullback.fst j j ≫ ψ ≫ g = pullback.snd j j ≫ ψ ≫ g := by
    rw [ofKernelPair_eq_regQuot q, ofKernelPair_eq_regQuot g, OrderIso.le_iff_le,
      RegQuot.mk_le_mk_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ by rw [← hh, ← assoc, ← assoc, ← assoc, ← assoc,
        coequalizer.condition (pullback.fst j j ≫ ψ) (pullback.snd j j ≫ ψ)],
      fun hcond ↦ ⟨coequalizer.desc g (by simpa only [assoc] using hcond), coequalizer.π_desc _ _⟩⟩
  change EffEqRel.ofKernelPair q ≤ EffEqRel.ofKernelPair g ↔ _; rw [hle_iff]
  let hcj : IsColimit (Cofork.ofπ j (pullback.condition (f := j) (g := j))) :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct j)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback j)
  refine ⟨fun hcond ↦ ?_, fun ⟨p, δR', δS', hδR₁', hδS₂', hδR₂', hδS₁', hp1, hp2⟩ ↦ ?_⟩
  · let p := hcj.desc (Cofork.ofπ (ψ ≫ g) hcond)
    have hp : j ≫ p = ψ ≫ g := Cofork.IsColimit.π_desc hcj
    exact ⟨p, δR, δS, hδR₁, hδS₂, hδR₂, hδS₁,
      by change i₁ ≫ p = r₁ ≫ g; rw [← pushout.inl_desc i₁ i₂ hi_w, assoc, hp, ← assoc,
        pushout.inl_desc],
      by change i₂ ≫ p = s₂ ≫ g; rw [← pushout.inr_desc i₁ i₂ hi_w, assoc, hp, ← assoc,
        pushout.inr_desc]⟩
  · cases hr.hom_ext (hδR₁'.trans hδR₁.symm) (hδR₂'.trans hδR₂.symm)
    cases hs.hom_ext (hδS₁'.trans hδS₁.symm) (hδS₂'.trans hδS₂.symm)
    rw [← show j ≫ p = ψ ≫ g from pushout.hom_ext
      (by rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc]; exact hp1)
      (by rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc]; exact hp2),
      ← assoc, ← assoc, pullback.condition]

private lemma smithCommQuot_mono (hC : IsSemiAbelian C) {A : C}
    {r₁ r₂ s₁ s₂ : EffEqRelRep A} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    have : Regular C := hC.regular
    EffEqRel.ofKernelPair
        (smithCommQuot hC r₁.val.fst r₁.val.snd r₁.property
          s₁.val.fst s₁.val.snd s₁.property).2 ≤
      EffEqRel.ofKernelPair
        (smithCommQuot hC r₂.val.fst r₂.val.snd r₂.property
          s₂.val.fst s₂.val.snd s₂.property).2 := by
  have : Regular C := hC.regular; obtain ⟨u, hu₁, hu₂⟩ := hr; obtain ⟨v, hv₁, hv₂⟩ := hs
  let q₂ := (smithCommQuot hC r₂.val.fst r₂.val.snd r₂.property s₂.val.fst s₂.val.snd s₂.property).2
  have : IsRegularEpi q₂ := smithCommQuot_isRegularEpi hC _ _ r₂.property _ _ s₂.property
  exact (smithCommQuot_le_ofKernelPair_iff hC _ _ r₁.property _ _ s₁.property q₂).mpr
    (hasRelativeSmithConnector_mono r₁.property.isInternalEqRel r₂.property.isInternalEqRel
      s₁.property.isInternalEqRel s₂.property.isInternalEqRel hu₁ hu₂ hv₁ hv₂
      ((smithCommQuot_le_ofKernelPair_iff hC _ _ r₂.property _ _ s₂.property q₂).mp le_rfl))

/-- **Smith--Pedicchio commutator** `[R, S]_Smith` of two effective equivalence relations on `A`
in a semi-abelian category, constructed via Pedicchio's universal connector quotient. -/
noncomputable def smithComm (hC : IsSemiAbelian C) {A : C} (R S : EffEqRel A) : EffEqRel A :=
  have : Regular C := hC.regular
  Quotient.lift₂ (fun r s : EffEqRelRep A ↦ EffEqRel.ofKernelPair
      (smithCommQuot hC r.val.fst r.val.snd r.property s.val.fst s.val.snd s.property).2)
    (fun r₁ s₁ r₂ s₂ hr hs ↦ by
      exact le_antisymm (smithCommQuot_mono hC hr.1 hs.1) (smithCommQuot_mono hC hr.2 hs.2)) R S

/-- Definitional unfolding of `CategoryTheory.smithComm`. -/
lemma smithComm_def (hC : IsSemiAbelian C) {A : C} (R S : EffEqRel A) :
    smithComm hC R S = (have : Regular C := hC.regular
      Quotient.lift₂ (fun r s : EffEqRelRep A ↦ EffEqRel.ofKernelPair
          (smithCommQuot hC r.val.fst r.val.snd r.property s.val.fst s.val.snd s.property).2)
        (fun r₁ s₁ r₂ s₂ hr hs ↦ by
          exact le_antisymm (smithCommQuot_mono hC hr.1 hs.1) (smithCommQuot_mono hC hr.2 hs.2))
        R S) := rfl

/-- Universal property of `smithComm`: `[R, S]_Smith ≤ Eq(g)` iff `(R, S)` admits a relative
Smith connector along the regular epimorphism `g`. -/
theorem smithComm_mk_le_ofKernelPair_iff (hC : IsSemiAbelian C) {R S A B : C}
    (r₁ r₂ : R ⟶ A) (hr : IsEffectiveEqRel r₁ r₂) (s₁ s₂ : S ⟶ A) (hs : IsEffectiveEqRel s₁ s₂)
    (g : A ⟶ B) [IsRegularEpi g] [HasPullback r₂ s₁] [HasPullback g g] :
    smithComm hC (EffEqRel.mk r₁ r₂ hr) (EffEqRel.mk s₁ s₂ hs) ≤ EffEqRel.ofKernelPair g ↔
      HasRelativeSmithConnector r₁ r₂ s₁ s₂ g :=
  have : Regular C := hC.regular; smithCommQuot_le_ofKernelPair_iff hC r₁ r₂ hr s₁ s₂ hs g

/-- Universal property of `smithComm` against any effective equivalence relation `T = [t₁, t₂]`. -/
theorem smithComm_mk_le_mk_iff (hC : IsSemiAbelian C) {R S T A : C}
    (r₁ r₂ : R ⟶ A) (hr : IsEffectiveEqRel r₁ r₂) (s₁ s₂ : S ⟶ A) (hs : IsEffectiveEqRel s₁ s₂)
    (t₁ t₂ : T ⟶ A) (ht : IsEffectiveEqRel t₁ t₂) [HasPullback r₂ s₁] [HasCoequalizer t₁ t₂] :
    smithComm hC (EffEqRel.mk r₁ r₂ hr) (EffEqRel.mk s₁ s₂ hs) ≤ EffEqRel.mk t₁ t₂ ht ↔
      HasRelativeSmithConnector r₁ r₂ s₁ s₂ (coequalizer.π t₁ t₂) := by
  have : Regular C := hC.regular
  have : IsRegularEpi (coequalizer.π t₁ t₂) := ⟨⟨coequalizerRegular t₁ t₂⟩⟩
  rw [show EffEqRel.mk t₁ t₂ ht = EffEqRel.ofKernelPair (coequalizer.π t₁ t₂) by
    simpa only [OrderIso.apply_symm_apply, regQuotOrderIsoEffEqRel_mk] using
      congrArg (regQuotOrderIsoEffEqRel A) (regQuotOrderIsoEffEqRel_symm_mk t₁ t₂ ht),
    smithComm_mk_le_ofKernelPair_iff]

/-- `[R, S]_Smith = ⊥` if and only if `R` and `S` centralize each other. -/
theorem smithComm_eq_bot_iff (hC : IsSemiAbelian C) {A : C} (R S : EffEqRel A) :
    smithComm hC R S = ⊥ ↔ R.SmithCentralize S := by
  have : Regular C := hC.regular
  have hB : IsBournProtomodular C := hC.isHomological.isBournProtomodular
  induction R, S using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  rw [le_bot_iff.symm, EffEqRel.bot_eq_ofKernelPair_id A, smithComm_mk_le_ofKernelPair_iff,
    hasRelativeSmithConnector_id_iff, EffEqRel.smithCentralize_mk_iff,
    smithCentralize_iff_hasSmithConnector hB hr.isInternalEqRel hs.isInternalEqRel]

/-- Monotonicity of the Smith--Pedicchio commutator in both arguments. -/
lemma smithComm_mono (hC : IsSemiAbelian C) {A : C} {R₁ R₂ S₁ S₂ : EffEqRel A}
    (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) : smithComm hC R₁ S₁ ≤ smithComm hC R₂ S₂ := by
  induction R₁, R₂ using EffEqRel.ind₂ with | h r₁₁ r₁₂ hr₁ r₂₁ r₂₂ hr₂ =>
  induction S₁, S₂ using EffEqRel.ind₂ with | h s₁₁ s₁₂ hs₁ s₂₁ s₂₂ hs₂ =>
  exact smithCommQuot_mono hC hR hS

/-- Symmetry of the Smith--Pedicchio commutator: `[R, S]_Smith = [S, R]_Smith`. -/
theorem smithComm_symm (hC : IsSemiAbelian C) {A : C} (R S : EffEqRel A) :
    smithComm hC R S = smithComm hC S R := by
  have : Regular C := hC.regular
  induction R, S using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  have hle {U V : C} (u₁ u₂ : U ⟶ A) (hu : IsEffectiveEqRel u₁ u₂) (v₁ v₂ : V ⟶ A)
      (hv : IsEffectiveEqRel v₁ v₂) : smithComm hC (EffEqRel.mk u₁ u₂ hu) (EffEqRel.mk v₁ v₂ hv) ≤
        smithComm hC (EffEqRel.mk v₁ v₂ hv) (EffEqRel.mk u₁ u₂ hu) := by
    let q := (smithCommQuot hC v₁ v₂ hv u₁ u₂ hu).2
    have : IsRegularEpi q := smithCommQuot_isRegularEpi hC v₁ v₂ hv u₁ u₂ hu
    exact (smithComm_mk_le_ofKernelPair_iff hC u₁ u₂ hu v₁ v₂ hv q).mpr
      (hasRelativeSmithConnector_symm hv.isInternalEqRel hu.isInternalEqRel
        ((smithCommQuot_le_ofKernelPair_iff hC v₁ v₂ hv u₁ u₂ hu q).mp le_rfl))
  exact le_antisymm (hle r₁ r₂ hr s₁ s₂ hs) (hle s₁ s₂ hs r₁ r₂ hr)

/-- The Smith--Pedicchio commutator satisfies `[R, S]_Smith ≤ R`. -/
lemma smithComm_le_left (hC : IsSemiAbelian C) {A : C} (R S : EffEqRel A) :
    smithComm hC R S ≤ R := by
  have : Regular C := hC.regular
  induction R, S using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  obtain ⟨hcoeq, _⟩ := hr.hasCoequalizer_and_isKernelPair; rw [smithComm_mk_le_mk_iff]
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.isInternalEqRel.refl
  obtain ⟨δS, hδS₁, hδS₂⟩ := hs.isInternalEqRel.refl
  exact ⟨pullback.snd r₂ s₁ ≫ s₂ ≫ coequalizer.π r₁ r₂, δR, δS, hδR₁, hδS₂, hδR₂, hδS₁,
    by rw [pullback.lift_snd_assoc, assoc, ← assoc δS, hδS₂, id_comp, ← coequalizer.condition],
    by rw [pullback.lift_snd_assoc, id_comp]⟩

/-- The Smith--Pedicchio commutator satisfies `[R, S]_Smith ≤ S`. -/
lemma smithComm_le_right (hC : IsSemiAbelian C) {A : C} (R S : EffEqRel A) :
    smithComm hC R S ≤ S := by rw [smithComm_symm]; exact smithComm_le_left hC S R

/-- The Smith--Pedicchio commutator satisfies `[R, S]_Smith ≤ R ⊓ S`. -/
lemma smithComm_le_inf (hC : IsSemiAbelian C) {A : C} (R S : EffEqRel A) :
    smithComm hC R S ≤ (EffEqRel.semilatticeInf hC.isHomological A).inf R S :=
  (EffEqRel.semilatticeInf hC.isHomological A).le_inf _ _ _
    (smithComm_le_left hC R S) (smithComm_le_right hC R S)

/-- Iterated Smith--Pedicchio commutator $\nabla_A^{[k]}$: $\nabla_A^{[0]} = \nabla_A$ and
$\nabla_A^{[k+1]} = [\nabla_A, \nabla_A^{[k]}]$. -/
noncomputable def iterSmithComm (hC : IsSemiAbelian C) (A : C) : ℕ → EffEqRel A
  | 0 => have : HasFiniteLimits C := hC.regular.toHasFiniteLimits; (⊤ : EffEqRel A)
  | k + 1 => have : HasFiniteLimits C := hC.regular.toHasFiniteLimits
      smithComm hC (⊤ : EffEqRel A) (iterSmithComm hC A k)

/-- Evaluation of `iterSmithComm` at `0`. -/
@[simp, grind =] lemma iterSmithComm_zero (hC : IsSemiAbelian C) [HasBinaryProducts C]
    [HasTerminal C] (A : C) : iterSmithComm hC A 0 = ⊤ :=
  have : HasFiniteLimits C := hC.regular.toHasFiniteLimits
  le_antisymm le_top (@OrderTop.le_top _ _ (EffEqRel.instBoundedOrder A).toOrderTop _)

/-- Evaluation of `iterSmithComm` at `k + 1`. -/
@[simp, grind =] lemma iterSmithComm_succ (hC : IsSemiAbelian C) [HasBinaryProducts C]
    [HasTerminal C] (A : C) (k : ℕ) :
    iterSmithComm hC A (k + 1) = smithComm hC ⊤ (iterSmithComm hC A k) := by
  have : HasFiniteLimits C := hC.regular.toHasFiniteLimits
  exact congrArg (smithComm hC · (iterSmithComm hC A k))
    (le_antisymm le_top (@OrderTop.le_top _ _ (EffEqRel.instBoundedOrder A).toOrderTop _))

/-- The iterated Smith--Pedicchio commutator chain $\nabla_A^{[k]}$ is antitone in `k`. -/
lemma iterSmithComm_antitone (hC : IsSemiAbelian C) (A : C) : Antitone (iterSmithComm hC A) :=
  have : HasFiniteLimits C := hC.regular.toHasFiniteLimits
  antitone_nat_of_succ_le fun k ↦ by
    rw [iterSmithComm_succ]; exact smithComm_le_right hC _ _
end SmithPedicchioCommutator

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive witness on `ModuleCat.of ℤ ℤ`: $\nabla_{\mathbb{Z}}$ admits the Mal'tsev connector
`x - y + z`, so `HasSmithConnector`, `SmithCentralize`, `EffEqRel.SmithCentralize ⊤ ⊤`, and
`smithComm (ModuleCat.isSemiAbelian ℤ) ⊤ ⊤ = ⊥` all hold. -/
lemma smithComm_top_top_int :
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    Nontrivial Z ∧ HasSmithConnector (prod.fst : Z ⨯ Z ⟶ Z) prod.snd prod.fst prod.snd ∧
      SmithCentralize (prod.fst : Z ⨯ Z ⟶ Z) prod.snd prod.fst prod.snd ∧
      (⊤ : EffEqRel Z).SmithCentralize ⊤ ∧
      smithComm (ModuleCat.isSemiAbelian ℤ) (⊤ : EffEqRel Z) ⊤ = ⊥ := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ; let δ : Z ⟶ Z ⨯ Z := prod.lift (𝟙 Z) (𝟙 Z)
  let p : pullback (prod.snd : Z ⨯ Z ⟶ Z) (prod.fst : Z ⨯ Z ⟶ Z) ⟶ Z :=
    pullback.fst prod.snd prod.fst ≫ prod.fst - pullback.fst prod.snd prod.fst ≫ prod.snd +
      pullback.snd prod.snd prod.fst ≫ prod.snd
  have hconn : HasSmithConnector (prod.fst : Z ⨯ Z ⟶ Z) prod.snd prod.fst prod.snd :=
    ⟨p, δ, δ, prod.lift_fst _ _, prod.lift_snd _ _, prod.lift_snd _ _, prod.lift_fst _ _,
      by simp [p, δ], by simp [p, δ]⟩
  have hcent : SmithCentralize (prod.fst : Z ⨯ Z ⟶ Z) prod.snd prod.fst prod.snd :=
    (smithCentralize_iff_hasSmithConnector (ModuleCat.isBournProtomodular ℤ)
      (isEffectiveEqRel_prod Z).isInternalEqRel (isEffectiveEqRel_prod Z).isInternalEqRel).mpr hconn
  exact ⟨inferInstanceAs (Nontrivial ℤ), hconn, hcent, hcent,
    (smithComm_eq_bot_iff (ModuleCat.isSemiAbelian ℤ) (⊤ : EffEqRel Z) ⊤).mpr hcent⟩

/-- Negative witness on `GrpCat.of (Equiv.Perm (Fin 3))`: $\nabla_{S_3}$ does not centralize
itself (`¬ HasSmithConnector`, `¬ SmithCentralize`, `¬ EffEqRel.SmithCentralize ⊤ ⊤`, and
`smithComm GrpCat.isSemiAbelian ⊤ ⊤ ≠ ⊥`). -/
lemma not_smithCentralize_top_top_perm3 :
    let G : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 3))
    Nontrivial G ∧ ¬ HasSmithConnector (prod.fst : G ⨯ G ⟶ G) prod.snd prod.fst prod.snd ∧
      ¬ SmithCentralize (prod.fst : G ⨯ G ⟶ G) prod.snd prod.fst prod.snd ∧
      ¬ (⊤ : EffEqRel G).SmithCentralize ⊤ ∧
      smithComm GrpCat.isSemiAbelian (⊤ : EffEqRel G) ⊤ ≠ ⊥ := by
  let G : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 3))
  let a : G := Equiv.swap (0 : Fin 3) 1; let b : G := Equiv.swap (1 : Fin 3) 2
  have hab : a * b ≠ b * a := by decide
  have hnot_conn : ¬ HasSmithConnector (prod.fst : G ⨯ G ⟶ G) prod.snd prod.fst prod.snd := by
    rintro ⟨p, δ₁, δ₂, hδ₁₁, hδ₂₂, hδ₁₂, hδ₂₁, hp1, hp2⟩
    let P := pullback (prod.snd : G ⨯ G ⟶ G) (prod.fst : G ⨯ G ⟶ G)
    let pb₁ : P ⟶ G ⨯ G := pullback.fst (prod.snd : G ⨯ G ⟶ G) (prod.fst : G ⨯ G ⟶ G)
    let pb₂ : P ⟶ G ⨯ G := pullback.snd (prod.snd : G ⨯ G ⟶ G) (prod.fst : G ⨯ G ⟶ G)
    let i₁ : G ⨯ G ⟶ P := pullback.lift (f := (prod.snd : G ⨯ G ⟶ G)) (g := (prod.fst : G ⨯ G ⟶ G))
      (𝟙 (G ⨯ G)) (prod.snd ≫ δ₂) (by rw [id_comp, assoc, hδ₂₁, comp_id])
    let i₂ : G ⨯ G ⟶ P := pullback.lift (f := (prod.snd : G ⨯ G ⟶ G)) (g := (prod.fst : G ⨯ G ⟶ G))
      (prod.fst ≫ δ₁) (𝟙 (G ⨯ G)) (by rw [assoc, hδ₁₂, comp_id, id_comp])
    let U : GrpCat.{0} := GrpCat.of (ULift.{0} (Multiplicative ℤ))
    let u₁ : U := ULift.up (Multiplicative.ofAdd (1 : ℤ))
    let fa : U ⟶ G ⨯ G := prod.lift (GrpCat.elHom a) (GrpCat.elHom (1 : G))
    let fb : U ⟶ G ⨯ G := prod.lift (GrpCat.elHom (1 : G)) (GrpCat.elHom b)
    let x := (fa ≫ i₁) u₁; let y := (fb ≫ i₂) u₁
    have ev (f : U ⟶ G) {g : G} (hf : f = GrpCat.elHom g) : f u₁ = g :=
      (ConcreteCategory.congr_hom hf u₁).trans (GrpCat.elHom_up_one g)
    have hxa : p x = a := ev ((fa ≫ i₁) ≫ p) (by rw [assoc, hp1]; exact prod.lift_fst _ _)
    have hyb : p y = b := ev ((fb ≫ i₂) ≫ p) (by rw [assoc, hp2]; exact prod.lift_snd _ _)
    have ceq (f : P ⟶ G) (gx gy : G) (hx : (fa ≫ i₁) ≫ f = GrpCat.elHom gx)
        (hy : (fb ≫ i₂) ≫ f = GrpCat.elHom gy) (hc : gx * gy = gy * gx) :
        GrpCat.elHom (x * y) ≫ f = GrpCat.elHom (y * x) ≫ f := by
      have hfx : f x = gx := ev _ hx; have hfy : f y = gy := ev _ hy
      rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, hfx, hfy, hc]
    have hxy : x * y = y * x := GrpCat.elHom_inj (pullback.hom_ext
      (prod.hom_ext
        (by simpa only [assoc] using (ceq (pb₁ ≫ prod.fst) a 1 (by simp [fa, i₁, pb₁])
          (by simp [fb, i₂, pb₁, hδ₁₁]) (by simp)))
        (by simpa only [assoc] using (ceq (pb₁ ≫ prod.snd) 1 1 (by simp [fa, i₁, pb₁])
          (by simp [fb, i₂, pb₁, hδ₁₂]) rfl)))
      (prod.hom_ext
        (by simpa only [assoc] using (ceq (pb₂ ≫ prod.fst) 1 1 (by simp [fa, i₁, pb₂, hδ₂₁])
          (by simp [fb, i₂, pb₂]) rfl))
        (by simpa only [assoc] using (ceq (pb₂ ≫ prod.snd) 1 b (by simp [fa, i₁, pb₂, hδ₂₂])
          (by simp [fb, i₂, pb₂]) (by simp)))))
    exact hab (by rw [← hxa, ← hyb, ← map_mul, hxy, map_mul])
  have hnot_cent : ¬ SmithCentralize (prod.fst : G ⨯ G ⟶ G) prod.snd prod.fst prod.snd := fun h ↦
    hnot_conn ((smithCentralize_iff_hasSmithConnector GrpCat.isBournProtomodular
      (isEffectiveEqRel_prod G).isInternalEqRel (isEffectiveEqRel_prod G).isInternalEqRel).mp h)
  exact ⟨⟨a, 1, by decide⟩, hnot_conn, hnot_cent, hnot_cent,
    fun h ↦ hnot_cent ((smithComm_eq_bot_iff GrpCat.isSemiAbelian (⊤ : EffEqRel G) ⊤).mp h)⟩

/-- Negative witness: zero morphisms on `ModuleCat.of ℤ ℤ` do not form a centralizing double
equivalence relation. -/
lemma not_isCentralizingDoubleRel_zero_int :
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    ¬ IsCentralizingDoubleRel (0 : Z ⟶ Z) (0 : Z ⟶ Z) (0 : Z ⟶ Z) (0 : Z ⟶ Z)
        (0 : Z ⟶ Z) (0 : Z ⟶ Z) (0 : Z ⟶ Z) (0 : Z ⟶ Z) :=
  fun h ↦ not_isInternalEqRel_zero_int h.isInternalEqRel_ρ
end CategoryTheory
