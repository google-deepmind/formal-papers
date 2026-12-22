module

public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.GroupTheory.Perm.Fin

/-!
# Huq Cooperation, the Huq Commutator, Normal Closure, and Iterated Commutators

Develops Huq cooperation (`HuqCooperate`), subobject direct-image and normal-subobject calculus,
the Huq commutator `huqComm`, `normalClosure` and the Mantovani--Metere ambient-change formula,
iterated Huq commutators `iterHuqComm`, `IsAbelianObj`, `IsNilpotentObj`, and nontrivial witnesses
on `ModuleCat.of ℤ ℤ` and `GrpCat.of (Equiv.Perm (Fin 3))`.

## Main declarations
- `CategoryTheory.isNormalMono_id`, `CategoryTheory.isNormalMono_zero`,
  `CategoryTheory.NormalSubobject.instOrderTop`, `CategoryTheory.NormalSubobject.instOrderBot`,
  `CategoryTheory.NormalSubobject.instBoundedOrder`,
  `CategoryTheory.NormalSubobject.top_eq_mk_id`, `CategoryTheory.NormalSubobject.bot_eq_mk_zero`.
- `CategoryTheory.HuqCooperate`, `CategoryTheory.HuqCooperate.cooperator_unique`,
  `CategoryTheory.HuqCooperate.of_comp_regularEpi_left`, `CategoryTheory.HuqCooperate.of_comp_mono`.
- `CategoryTheory.Subobject.exists_top_of_regularEpi`, `CategoryTheory.Subobject.exists_bot`,
  `CategoryTheory.Subobject.exists_sup`, `CategoryTheory.Subobject.exists_eq_bot_iff_le_kernel`,
  `CategoryTheory.Subobject.exists_normal_of_regularEpi`,
  `CategoryTheory.SplitShortExact.sup_kernel_section_eq_top`,
  `CategoryTheory.Subobject.pullback_exists_eq_sup_kernel`.
- `CategoryTheory.huqComm`, `CategoryTheory.huqComm_le_ofKernel_iff`,
  `CategoryTheory.huqComm_le_iff`, `CategoryTheory.huqComm_eq_bot_iff`,
  `CategoryTheory.huqComm_symm`, `CategoryTheory.huqComm_mono`,
  `CategoryTheory.huqComm_le_inf_of_normal`, `CategoryTheory.exists_huqComm_of_regularEpi`.
- `CategoryTheory.normalClosure`, `CategoryTheory.isNormalMono_of_huqCooperate_id`,
  `CategoryTheory.normalClosure_toSubobject_eq_sup_huqComm`,
  `CategoryTheory.huqComm_map_eq_normalClosure`, `CategoryTheory.huqComm_map_toSubobject`.
- `CategoryTheory.iterHuqComm`, `CategoryTheory.IsAbelianObj`, `CategoryTheory.IsNilpotentObj`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open ZeroObject

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

section RegularProdHelpers
variable {C : Type u} [Category.{v} C]

private lemma subobject_map_arrow_iso {X Y : C} (m : X ⟶ Y) [Mono m] (S : Subobject X) :
    ∃ e : (((Subobject.map m).obj S : Subobject Y) : C) ≅ (S : C),
      ((Subobject.map m).obj S).arrow = e.hom ≫ S.arrow ≫ m := by
  induction S using Subobject.ind with | _ i =>
  rw [Subobject.map_mk]
  exact ⟨Subobject.underlyingIso (i ≫ m) ≪≫ (Subobject.underlyingIso i).symm, by
    rw [Iso.trans_hom, Iso.symm_hom, assoc, Subobject.underlyingIso_arrow_assoc,
      Subobject.underlyingIso_hom_comp_eq_mk]⟩

variable [Regular C]

private lemma isRegularEpi_comp_of_regular {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi f] [IsRegularEpi g] : IsRegularEpi (f ≫ g) :=
  have := strongEpi_comp f g; isRegularEpi_of_strongEpi (f ≫ g)

private lemma isRegularEpi_prod_map_id_right {X' X Y : C} (p : X' ⟶ X) [IsRegularEpi p] :
    IsRegularEpi (Limits.prod.map p (𝟙 Y)) := by
  have hp : IsPullback (Limits.prod.map p (𝟙 Y)) Limits.prod.fst Limits.prod.fst p :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk (by simp)
      (fun s ↦ Limits.prod.lift s.snd (s.fst ≫ Limits.prod.snd))
      (fun s ↦ Limits.prod.hom_ext (by simp [s.condition]) (by simp)) (fun _ ↦ by simp)
      (fun _ _ hm₁ hm₂ ↦ Limits.prod.hom_ext (by simp [hm₂])
        (by simpa using hm₁ =≫ Limits.prod.snd))⟩⟩
  exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback hp.flip ‹IsRegularEpi p›

private lemma isRegularEpi_prod_map {X' X Y' Y : C} (p : X' ⟶ X) (q : Y' ⟶ Y)
    [IsRegularEpi p] [IsRegularEpi q] : IsRegularEpi (Limits.prod.map p q) := by
  have : IsRegularEpi (Limits.prod.map p (𝟙 Y')) := isRegularEpi_prod_map_id_right p
  have : IsRegularEpi (Limits.prod.map q (𝟙 X)) := isRegularEpi_prod_map_id_right q
  have hq : Limits.prod.map (𝟙 X) q = (Limits.prod.braiding X Y').hom ≫
      Limits.prod.map q (𝟙 X) ≫ (Limits.prod.braiding Y X).hom := by ext <;> simp
  have : IsRegularEpi (Limits.prod.map (𝟙 X) q) := by
    rw [hq]
    have : IsRegularEpi (Limits.prod.map q (𝟙 X) ≫ (Limits.prod.braiding Y X).hom) :=
      isRegularEpi_comp_of_regular _ _
    exact isRegularEpi_comp_of_regular _ _
  have hfac : Limits.prod.map p (𝟙 Y') ≫ Limits.prod.map (𝟙 X) q = Limits.prod.map p q := by
    ext <;> simp
  rw [← hfac]; exact isRegularEpi_comp_of_regular _ _

end RegularProdHelpers
section NormalSubobjectBounds
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

private lemma isNormalMono_iso_comp {K K' X : C} (e : K' ≅ K) {k : K ⟶ X} (hk : IsNormalMono k) :
    IsNormalMono (e.hom ≫ k) := by
  rw [isNormalMono_iff] at hk ⊢; obtain ⟨nm⟩ := hk
  exact ⟨NormalMono.ofArrowIso nm (Arrow.isoMk e.symm (Iso.refl X) (by simp))⟩

private lemma isRegularEpi_cokernel_π {X Y : C} (f : X ⟶ Y) [HasCokernel f] :
    IsRegularEpi (cokernel.π f) := ⟨⟨coequalizerRegular f 0⟩⟩

/-- The identity morphism `𝟙 X` is a normal monomorphism (as the kernel of `0 : X ⟶ X`). -/
lemma isNormalMono_id (X : C) : IsNormalMono (𝟙 X) :=
  ⟨{ Z := X
     g := 0
     w := comp_zero
     isLimit := KernelFork.IsLimit.ofι _ _ (fun x _ ↦ x) (fun _ _ ↦ comp_id _)
       (fun _ _ _ hm ↦ (comp_id _).symm.trans hm) }⟩

/-- In a pointed category, the zero morphism `0 : 0 ⟶ X` is a normal monomorphism (as the kernel of
`𝟙 X`). -/
lemma isNormalMono_zero [HasZeroObject C] (X : C) : IsNormalMono (0 : (0 : C) ⟶ X) :=
  ⟨{ Z := X
     g := 𝟙 X
     w := zero_comp
     isLimit := KernelFork.IsLimit.ofι _ _ (fun _ _ ↦ 0)
       (fun x hx ↦ by rw [zero_comp, ← comp_id x, hx])
       (fun _ _ m _ ↦ (isZero_zero C).eq_of_tgt m 0) }⟩

/-- The underlying arrow `N.toSubobject.arrow` of any normal subobject is a normal monomorphism. -/
lemma NormalSubobject.isNormalMono_toSubobject_arrow {X : C} (N : NormalSubobject X) :
    IsNormalMono N.toSubobject.arrow := by
  induction N using NormalSubobject.ind with | h k hk =>
  have := hk.mono; change IsNormalMono (Subobject.mk k).arrow
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  exact isNormalMono_iso_comp (Subobject.underlyingIso k) hk

namespace NormalSubobject

/-- Top element `⊤ = [𝟙 X]` of `NormalSubobject X`. -/
instance instOrderTop (X : C) : OrderTop (NormalSubobject X) where
  top := mk (𝟙 X) (isNormalMono_id X)
  le_top x := ind (fun _ k hk ↦ (mk_le_mk_iff hk _).mpr ⟨k, comp_id k⟩) x

/-- Bottom element `⊥ = [0 : 0 ⟶ X]` of `NormalSubobject X` in a pointed category. -/
noncomputable instance instOrderBot [HasZeroObject C] (X : C) : OrderBot (NormalSubobject X) where
  bot := mk (0 : (0 : C) ⟶ X) (isNormalMono_zero X)
  bot_le x := ind (fun _ _ hk ↦ (mk_le_mk_iff _ hk).mpr ⟨0, zero_comp⟩) x

/-- Bounded order on `NormalSubobject X` in a pointed category. -/
noncomputable instance instBoundedOrder [HasZeroObject C] (X : C) :
    BoundedOrder (NormalSubobject X) where
  __ := instOrderTop X
  __ := instOrderBot X

/-- Definitional characterization of `⊤ : NormalSubobject X` as `mk (𝟙 X) (isNormalMono_id X)`. -/
lemma top_eq_mk_id (X : C) : (⊤ : NormalSubobject X) = mk (𝟙 X) (isNormalMono_id X) := rfl

/-- Definitional characterization of `⊥ : NormalSubobject X` as `mk 0 (isNormalMono_zero X)`. -/
lemma bot_eq_mk_zero [HasZeroObject C] (X : C) :
    (⊥ : NormalSubobject X) = mk (0 : (0 : C) ⟶ X) (isNormalMono_zero X) := rfl

/-- `NormalSubobject.toSubobject` preserves `⊤`. -/
@[simp] lemma toSubobject_top (X : C) : toSubobject (⊤ : NormalSubobject X) = ⊤ := rfl

/-- `NormalSubobject.toSubobject` preserves `⊥`. -/
@[simp] lemma toSubobject_bot [HasZeroObject C] (X : C) :
    toSubobject (⊥ : NormalSubobject X) = ⊥ := Subobject.bot_eq_zero.symm

/-- The kernel normal subobject of `𝟙 X` is `⊥`. -/
@[simp] lemma ofKernel_id [HasZeroObject C] (X : C) [HasKernel (𝟙 X)] :
    ofKernel (𝟙 X) = (⊥ : NormalSubobject X) :=
  le_antisymm ((mk_le_mk_iff _ _).mpr ⟨0, by rw [zero_comp, ← comp_id (kernel.ι (𝟙 X)),
    kernel.condition]⟩) bot_le

/-- `NormalSubobject.toSubobject` sends `ofKernel f` to `kernelSubobject f`. -/
@[simp] lemma toSubobject_ofKernel {X Y : C} (f : X ⟶ Y) [HasKernel f] :
    toSubobject (ofKernel f) = kernelSubobject f := rfl

end NormalSubobject

private noncomputable abbrev prodSplitShortExact [HasBinaryProducts C] (X Y : C) :
    SplitShortExact C :=
  { K := X, A := X ⨯ Y, B := Y, k := Limits.prod.lift (𝟙 X) 0, f := Limits.prod.snd
    s := Limits.prod.lift 0 (𝟙 Y), w := Limits.prod.lift_snd _ _
    isKernel := KernelFork.IsLimit.ofι _ _ (fun g _ ↦ g ≫ Limits.prod.fst)
      (fun g hg ↦ Limits.prod.hom_ext (by simp) (by simp [hg]))
      (fun _ _ m hm ↦ by simpa using hm =≫ Limits.prod.fst)
    sec := Limits.prod.lift_snd _ _ }

private lemma prod_factor_of_splitShortExact [HasBinaryProducts C] [HasPullbacks C]
    (hP : IsProtomodular C) (S : SplitShortExact C) {X R : C} (φ : S.A ⟶ X ⨯ X) {r₀ r₁ : R ⟶ X}
    (hmono : Mono (Limits.prod.lift r₀ r₁)) (kR : S.K ⟶ R) (sR : S.B ⟶ R)
    (hkR : S.k ≫ φ = kR ≫ Limits.prod.lift r₀ r₁) (hsR : S.s ≫ φ = sR ≫ Limits.prod.lift r₀ r₁) :
    ∃ d : S.A ⟶ R, d ≫ r₀ = φ ≫ Limits.prod.fst ∧ d ≫ r₁ = φ ≫ Limits.prod.snd := by
  let m := Limits.pullback.fst φ (Limits.prod.lift r₀ r₁)
  have : Mono m := Limits.pullback.fst_of_mono
  have : IsIso m := S.isIso_of_mono_of_fac_of_isProtomodular hP m
    (Limits.pullback.lift S.k kR hkR) (Limits.pullback.lift S.s sR hsR)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
  let d : S.A ⟶ R := inv m ≫ Limits.pullback.snd φ (Limits.prod.lift r₀ r₁)
  have hd : d ≫ Limits.prod.lift r₀ r₁ = φ := by
    dsimp [d, m]; rw [assoc, ← Limits.pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨d, by simpa only [assoc, Limits.prod.lift_fst] using hd =≫ Limits.prod.fst,
    by simpa only [assoc, Limits.prod.lift_snd] using hd =≫ Limits.prod.snd⟩

private lemma isInternalEqRel_of_reflexive [HasFiniteLimits C] (hP : IsProtomodular C)
    {R X : C} {r₀ r₁ : R ⟶ X} (hmono : Mono (Limits.prod.lift r₀ r₁))
    {δ : X ⟶ R} (hδ₀ : δ ≫ r₀ = 𝟙 X) (hδ₁ : δ ≫ r₁ = 𝟙 X) : IsInternalEqRel r₀ r₁ := by
  let S₀ : SplitShortExact C :=
    { K := kernel r₀, A := R, B := X, k := kernel.ι r₀, f := r₀, s := δ
      w := kernel.condition r₀, isKernel := kernelIsKernel r₀, sec := hδ₀ }
  let Ssym : SplitShortExact C :=
    { K := kernel r₀, A := Limits.pullback r₀ r₀, B := R
      k := Limits.pullback.lift 0 (kernel.ι r₀) (by simp), f := Limits.pullback.fst r₀ r₀
      s := Limits.pullback.lift (𝟙 R) (𝟙 R) rfl, w := Limits.pullback.lift_fst _ _ _
      isKernel := (SplitShortExact.ofKernelPair (w := kernel.condition r₀)
        (kernelIsKernel r₀)).isKernel, sec := Limits.pullback.lift_fst _ _ _ }
  let Str : SplitShortExact C :=
    { K := kernel r₀, A := Limits.pullback r₀ r₁, B := R
      k := Limits.pullback.lift (kernel.ι r₀) 0 (by simp), f := Limits.pullback.snd r₀ r₁
      s := Limits.pullback.lift (r₁ ≫ δ) (𝟙 R) (by rw [assoc, hδ₀, comp_id, id_comp])
      w := Limits.pullback.lift_snd _ _ _, isKernel := (S₀.pullbackAlong r₁).isKernel
      sec := Limits.pullback.lift_snd _ _ _ }
  obtain ⟨dsym, hdsym₀, hdsym₁⟩ := prod_factor_of_splitShortExact hP Ssym
    (Limits.prod.lift (Limits.pullback.fst r₀ r₀ ≫ r₁) (Limits.pullback.snd r₀ r₀ ≫ r₁)) hmono
    (kernel.ι r₀) (r₁ ≫ δ)
    (Limits.prod.hom_ext (by dsimp [Ssym]; simp) (by dsimp [Ssym]; simp))
    (Limits.prod.hom_ext
      (by dsimp [Ssym]; simp [assoc, hδ₀]) (by dsimp [Ssym]; simp [assoc, hδ₁]))
  obtain ⟨dtr, hdtr₀, hdtr₁⟩ := prod_factor_of_splitShortExact hP Str
    (Limits.prod.lift (Limits.pullback.snd r₀ r₁ ≫ r₀) (Limits.pullback.fst r₀ r₁ ≫ r₁)) hmono
    (kernel.ι r₀) (𝟙 R)
    (Limits.prod.hom_ext (by dsimp [Str]; simp) (by dsimp [Str]; simp))
    (Limits.prod.hom_ext (by dsimp [Str]; simp) (by dsimp [Str]; simp [assoc, hδ₁]))
  exact ⟨fun _ _ _ hu₀ hu₁ ↦ (cancel_mono (Limits.prod.lift r₀ r₁)).mp (Limits.prod.hom_ext
    (by simp [hu₀]) (by simp [hu₁])), ⟨δ, hδ₀, hδ₁⟩,
    ⟨Limits.pullback.lift (𝟙 R) (r₀ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]) ≫ dsym,
      by simp [assoc, hdsym₀], by simp [assoc, hdsym₁, hδ₁]⟩,
    fun _ a b hab ↦ ⟨Limits.pullback.lift b a hab.symm ≫ dtr,
      by simp [assoc, hdtr₀], by simp [assoc, hdtr₁]⟩⟩

end NormalSubobjectBounds
section HuqCooperation
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]

/-- Two morphisms `x : X ⟶ A` and `y : Y ⟶ A` cooperate (in the sense of Huq) if there exists a
cooperator `φ : X ⨯ Y ⟶ A` with `⟨𝟙 X, 0⟩ ≫ φ = x` and `⟨0, 𝟙 Y⟩ ≫ φ = y`. -/
def HuqCooperate {X Y A : C} (x : X ⟶ A) (y : Y ⟶ A) : Prop :=
  ∃ φ : X ⨯ Y ⟶ A, Limits.prod.lift (𝟙 X) 0 ≫ φ = x ∧ Limits.prod.lift 0 (𝟙 Y) ≫ φ = y

/-- Definitional characterization of `CategoryTheory.HuqCooperate`. -/
@[grind =] lemma huqCooperate_iff {X Y A : C} (x : X ⟶ A) (y : Y ⟶ A) :
    HuqCooperate x y ↔
      ∃ φ : X ⨯ Y ⟶ A, Limits.prod.lift (𝟙 X) 0 ≫ φ = x ∧ Limits.prod.lift 0 (𝟙 Y) ≫ φ = y :=
  Iff.rfl

/-- Huq cooperation is symmetric. -/
lemma HuqCooperate.symm {X Y A : C} {x : X ⟶ A} {y : Y ⟶ A} (h : HuqCooperate x y) :
    HuqCooperate y x := by
  obtain ⟨φ, h₁, h₂⟩ := h
  exact ⟨(Limits.prod.braiding Y X).hom ≫ φ,
    by rw [← assoc, (Limits.prod.hom_ext (by simp) (by simp) :
      Limits.prod.lift (𝟙 Y) 0 ≫ (Limits.prod.braiding Y X).hom = Limits.prod.lift 0 (𝟙 Y)), h₂],
    by rw [← assoc, (Limits.prod.hom_ext (by simp) (by simp) :
      Limits.prod.lift 0 (𝟙 X) ≫ (Limits.prod.braiding Y X).hom = Limits.prod.lift (𝟙 X) 0), h₁]⟩

/-- Postcomposition preserves Huq cooperation. -/
lemma HuqCooperate.comp_right {X Y A B : C} {x : X ⟶ A} {y : Y ⟶ A} (h : HuqCooperate x y)
    (f : A ⟶ B) : HuqCooperate (x ≫ f) (y ≫ f) :=
  let ⟨φ, h₁, h₂⟩ := h; ⟨φ ≫ f, by rw [← assoc, h₁], by rw [← assoc, h₂]⟩

/-- Precomposition preserves Huq cooperation. -/
lemma HuqCooperate.comp_left {X' X Y' Y A : C} {x : X ⟶ A} {y : Y ⟶ A} (h : HuqCooperate x y)
    (u : X' ⟶ X) (v : Y' ⟶ Y) : HuqCooperate (u ≫ x) (v ≫ y) := by
  obtain ⟨φ, h₁, h₂⟩ := h
  exact ⟨Limits.prod.map u v ≫ φ,
    by rw [← assoc, (Limits.prod.hom_ext (by simp) (by simp) :
      Limits.prod.lift (𝟙 X') 0 ≫ Limits.prod.map u v = u ≫ Limits.prod.lift (𝟙 X) 0), assoc, h₁],
    by rw [← assoc, (Limits.prod.hom_ext (by simp) (by simp) :
      Limits.prod.lift 0 (𝟙 Y') ≫ Limits.prod.map u v = v ≫ Limits.prod.lift 0 (𝟙 Y)), assoc, h₂]⟩

/-- The zero morphism cooperates on the left with every morphism. -/
lemma huqCooperate_zero_left {X Y A : C} (y : Y ⟶ A) : HuqCooperate (0 : X ⟶ A) y :=
  ⟨Limits.prod.snd ≫ y, by simp, by simp⟩

/-- The zero morphism cooperates on the right with every morphism. -/
lemma huqCooperate_zero_right {X Y A : C} (x : X ⟶ A) : HuqCooperate x (0 : Y ⟶ A) :=
  (huqCooperate_zero_left x).symm

/-- In a pointed-protomodular category with equalizers, a Huq cooperator is unique. -/
lemma HuqCooperate.cooperator_unique [HasEqualizers C] (hP : IsProtomodular C)
    {X Y A : C} {x : X ⟶ A} {y : Y ⟶ A} {φ₁ φ₂ : X ⨯ Y ⟶ A}
    (h₁₁ : Limits.prod.lift (𝟙 X) 0 ≫ φ₁ = x) (h₁₂ : Limits.prod.lift 0 (𝟙 Y) ≫ φ₁ = y)
    (h₂₁ : Limits.prod.lift (𝟙 X) 0 ≫ φ₂ = x) (h₂₂ : Limits.prod.lift 0 (𝟙 Y) ≫ φ₂ = y) :
    φ₁ = φ₂ :=
  (prodSplitShortExact X Y).hom_ext_of_isProtomodular hP (h₁₁.trans h₂₁.symm) (h₁₂.trans h₂₂.symm)

/-- In a pointed-protomodular category with pullbacks, Huq cooperation descends along monos. -/
lemma HuqCooperate.of_comp_mono [HasPullbacks C] (hP : IsProtomodular C)
    {X Y A B : C} {x : X ⟶ A} {y : Y ⟶ A} {m : A ⟶ B} [Mono m]
    (h : HuqCooperate (x ≫ m) (y ≫ m)) : HuqCooperate x y := by
  obtain ⟨φB, h₁, h₂⟩ := h; have : Mono (Limits.pullback.fst φB m) := Limits.pullback.fst_of_mono
  have : IsIso (Limits.pullback.fst φB m) :=
    (prodSplitShortExact X Y).isIso_of_mono_of_fac_of_isProtomodular hP (Limits.pullback.fst φB m)
      (Limits.pullback.lift (Limits.prod.lift (𝟙 X) 0) x h₁)
      (Limits.pullback.lift (Limits.prod.lift 0 (𝟙 Y)) y h₂)
      (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
  let φ : X ⨯ Y ⟶ A := inv (Limits.pullback.fst φB m) ≫ Limits.pullback.snd φB m
  have hφm : φ ≫ m = φB := by
    dsimp [φ]; rw [assoc, ← Limits.pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨φ, (cancel_mono m).mp (by rw [assoc, hφm, h₁]),
    (cancel_mono m).mp (by rw [assoc, hφm, h₂])⟩

end HuqCooperation
section HuqCooperationRegular
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [Regular C]

/-- **Borceux--Bourn Regular Epimorphism Descent**: in a regular pointed-protomodular category, Huq
cooperation descends on the left along regular epimorphisms. -/
lemma HuqCooperate.of_comp_regularEpi_left (hP : IsProtomodular C) {X' X Y A : C} {p : X' ⟶ X}
    [IsRegularEpi p] {x : X ⟶ A} {y : Y ⟶ A} (h : HuqCooperate (p ≫ x) y) : HuqCooperate x y := by
  obtain ⟨φ', h₁, h₂⟩ := h; have : Epi p := (IsRegularEpi.getStruct p).epi
  let q : X' ⨯ Y ⟶ X ⨯ Y := Limits.prod.map p (𝟙 Y)
  have : IsRegularEpi q := isRegularEpi_prod_map_id_right p
  let r₁ : Limits.pullback p p ⨯ Y ⟶ X' ⨯ Y := Limits.prod.map (Limits.pullback.fst p p) (𝟙 Y)
  let r₂ : Limits.pullback p p ⨯ Y ⟶ X' ⨯ Y := Limits.prod.map (Limits.pullback.snd p p) (𝟙 Y)
  have hkp_w : r₁ ≫ q = r₂ ≫ q := by dsimp [r₁, r₂, q]; ext <;> simp [Limits.pullback.condition]
  have hkp : IsKernelPair q r₁ r₂ := ⟨⟨hkp_w⟩, ⟨PullbackCone.IsLimit.mk hkp_w
    (fun s ↦ Limits.prod.lift (Limits.pullback.lift (s.fst ≫ Limits.prod.fst)
      (s.snd ≫ Limits.prod.fst) (by simpa [q] using s.condition =≫ Limits.prod.fst))
      (s.fst ≫ Limits.prod.snd))
    (fun _ ↦ Limits.prod.hom_ext (by simp [r₁]) (by simp [r₁]))
    (fun s ↦ Limits.prod.hom_ext (by simp [r₂])
      (by simpa [r₂, q] using s.condition =≫ Limits.prod.snd))
    (fun _ _ hm₁ hm₂ ↦ Limits.prod.hom_ext
      (Limits.pullback.hom_ext (by simpa [r₁] using hm₁ =≫ Limits.prod.fst)
        (by simpa [r₂] using hm₂ =≫ Limits.prod.fst))
      (by simpa [r₁] using hm₁ =≫ Limits.prod.snd))⟩⟩
  have hcoeq : r₁ ≫ φ' = r₂ ≫ φ' :=
    (prodSplitShortExact (Limits.pullback p p) Y).hom_ext_of_isProtomodular hP
      (by
        rw [← assoc, (by ext <;> simp [r₁] :
            Limits.prod.lift (𝟙 _) 0 ≫ r₁ = Limits.pullback.fst p p ≫ Limits.prod.lift (𝟙 X') 0),
          assoc, h₁, ← assoc, Limits.pullback.condition, assoc, ← h₁, ← assoc, ← (by ext <;> simp
            [r₂] : Limits.prod.lift (𝟙 _) 0 ≫ r₂ =
              Limits.pullback.snd p p ≫ Limits.prod.lift (𝟙 X') 0), assoc])
      (by
        rw [← assoc,
          (by ext <;> simp [r₁] : Limits.prod.lift 0 (𝟙 Y) ≫ r₁ = Limits.prod.lift 0 (𝟙 Y)),
          ← assoc,
          (by ext <;> simp [r₂] : Limits.prod.lift 0 (𝟙 Y) ≫ r₂ = Limits.prod.lift 0 (𝟙 Y))])
  let hc :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q)).isColimitCoforkOfIsPullback hkp
  let φ : X ⨯ Y ⟶ A := hc.desc (Cofork.ofπ φ' hcoeq)
  have hqφ : q ≫ φ = φ' := Cofork.IsColimit.π_desc hc
  exact ⟨φ, (cancel_epi p).mp (by
      rw [← assoc, (by ext <;> simp [q] : p ≫ Limits.prod.lift (𝟙 X) 0 =
        Limits.prod.lift (𝟙 X') 0 ≫ q), assoc, hqφ, h₁]),
    by rw [(by ext <;> simp [q] : Limits.prod.lift 0 (𝟙 Y) = Limits.prod.lift 0 (𝟙 Y) ≫ q),
      assoc, hqφ, h₂]⟩

/-- Huq cooperation descends on the right along regular epimorphisms. -/
lemma HuqCooperate.of_comp_regularEpi_right (hP : IsProtomodular C) {X Y' Y A : C} {q : Y' ⟶ Y}
    [IsRegularEpi q] {x : X ⟶ A} {y : Y ⟶ A} (h : HuqCooperate x (q ≫ y)) : HuqCooperate x y :=
  (h.symm.of_comp_regularEpi_left hP).symm

end HuqCooperationRegular

/-- In a preadditive category with binary products, all parallel-target pairs cooperate. -/
lemma huqCooperate_of_preadditive {D : Type u} [Category.{v} D] [Preadditive D]
    [HasBinaryProducts D] {X Y A : D} (x : X ⟶ A) (y : Y ⟶ A) : HuqCooperate x y :=
  ⟨Limits.prod.fst ≫ x + Limits.prod.snd ≫ y, by simp, by simp⟩

section SubobjectDirectImage
variable {C : Type u} [Category.{v} C]

private noncomputable def existsFactorEpi [HasImages C] {A B : C} (g : A ⟶ B) (S : Subobject A) :
    (S : C) ⟶ ((Subobject.«exists» g).obj S : C) :=
  factorThruImage (S.arrow ≫ g) ≫ (Subobject.existsIsoImage g S).inv

private lemma existsFactorEpi_comp_arrow [HasImages C] {A B : C} (g : A ⟶ B) (S : Subobject A) :
    existsFactorEpi g S ≫ ((Subobject.«exists» g).obj S).arrow = S.arrow ≫ g :=
  (Subobject.imageFactorisation g S).F.fac

private lemma isRegularEpi_existsFactorEpi [Regular C] {A B : C} (g : A ⟶ B) (S : Subobject A) :
    IsRegularEpi (existsFactorEpi g S) :=
  have : StrongEpi (existsFactorEpi g S) := strongEpi_comp _ _; isRegularEpi_of_strongEpi _

/-- Direct image of `⊤` along a regular epimorphism is `⊤`. -/
@[simp] lemma Subobject.exists_top_of_regularEpi [Regular C] {A B : C} (g : A ⟶ B)
    [IsRegularEpi g] : (Subobject.«exists» g).obj ⊤ = ⊤ := by
  have := isRegularEpi_existsFactorEpi g ⊤
  have : StrongEpi (existsFactorEpi g ⊤ ≫ ((Subobject.«exists» g).obj ⊤).arrow) := by
    rw [existsFactorEpi_comp_arrow]; exact strongEpi_comp _ _
  have : StrongEpi (((Subobject.«exists» g).obj ⊤).arrow) :=
    strongEpi_of_strongEpi (existsFactorEpi g ⊤) _
  have : IsIso (((Subobject.«exists» g).obj ⊤).arrow) := isIso_of_mono_of_strongEpi _
  exact Subobject.eq_top_of_isIso_arrow _

/-- Direct image along any morphism preserves `⊥`. -/
@[simp] lemma Subobject.exists_bot [HasImages C] [HasPullbacks C] [HasInitial C]
    [InitialMonoClass C] {A B : C} (g : A ⟶ B) : (Subobject.«exists» g).obj ⊥ = ⊥ :=
  (Subobject.existsPullbackAdj g).gc.l_bot

/-- Direct image along any morphism preserves binary joins. -/
@[simp] lemma Subobject.exists_sup [HasImages C] [HasPullbacks C] [HasBinaryCoproducts C]
    {A B : C} (g : A ⟶ B) (S T : Subobject A) :
    (Subobject.«exists» g).obj (S ⊔ T) =
      (Subobject.«exists» g).obj S ⊔ (Subobject.«exists» g).obj T :=
  (Subobject.existsPullbackAdj g).gc.l_sup

/-- Direct image `(Subobject.«exists» g).obj S` vanishes iff `S ≤ kernelSubobject g`. -/
lemma Subobject.exists_eq_bot_iff_le_kernel [HasZeroMorphisms C] [HasZeroObject C]
    [HasImages C] [HasPullbacks C] {A B : C} (g : A ⟶ B) [HasKernel g] (S : Subobject A) :
    (Subobject.«exists» g).obj S = ⊥ ↔ S ≤ kernelSubobject g := by
  rw [← le_bot_iff, (Subobject.existsPullbackAdj g).gc.le_iff_le]
  refine ⟨fun h ↦ le_kernelSubobject g S ((Subobject.bot_factors_iff_zero _).mp
    ((pullback_factors_iff g ⊥ S.arrow).mp
      ((Subobject.factors_iff _ _).mpr ⟨Subobject.ofLE _ _ h, Subobject.ofLE_arrow h⟩))),
    fun h ↦ ?_⟩
  have hfac : ((Subobject.pullback g).obj ⊥).Factors S.arrow :=
    (pullback_factors_iff g ⊥ S.arrow).mpr ((Subobject.bot_factors_iff_zero _).mpr
      (by rw [← Subobject.ofLE_arrow h, assoc, kernelSubobject_arrow_comp, comp_zero]))
  exact Subobject.le_of_comm (Subobject.factorThru _ _ hfac) (Subobject.factorThru_arrow _ _ hfac)

/-- The join of the kernel and section subobjects of any split short exact sequence is `⊤`. -/
lemma SplitShortExact.sup_kernel_section_eq_top [HasZeroMorphisms C] [HasImages C]
    [HasBinaryCoproducts C] (hP : IsProtomodular C) (S : SplitShortExact C) :
    @Subobject.mk _ _ _ _ S.k S.mono_k ⊔ @Subobject.mk _ _ _ _ S.s S.mono_s = ⊤ := by
  have := S.mono_k; have := S.mono_s; let M : Subobject S.A := Subobject.mk S.k ⊔ Subobject.mk S.s
  have : IsIso M.arrow := S.isIso_of_mono_of_fac_of_isProtomodular hP M.arrow
    ((Subobject.underlyingIso S.k).inv ≫ Subobject.ofLE (Subobject.mk S.k) M le_sup_left)
    ((Subobject.underlyingIso S.s).inv ≫ Subobject.ofLE (Subobject.mk S.s) M le_sup_right)
    (by simp [assoc]) (by simp [assoc])
  exact Subobject.eq_top_of_isIso_arrow M

/-- Pulling back the regular direct image of `Z` along `q` yields `Z ⊔ kernelSubobject q`. -/
lemma Subobject.pullback_exists_eq_sup_kernel [HasZeroMorphisms C] [HasZeroObject C] [Regular C]
    [HasBinaryCoproducts C] (hP : IsProtomodular C) {A Q : C} (q : A ⟶ Q) [IsRegularEpi q]
    (Z : Subobject A) :
    (Subobject.pullback q).obj ((Subobject.«exists» q).obj Z) = Z ⊔ kernelSubobject q := by
  let U := (Subobject.«exists» q).obj Z; let W := (Subobject.pullback q).obj U
  let M := Z ⊔ kernelSubobject q
  have hMW : M ≤ W := sup_le (Subobject.le_pullback_exists q Z)
    (((Subobject.existsPullbackAdj q).gc.le_iff_le.mp
      (le_bot_iff.mpr ((Subobject.exists_eq_bot_iff_le_kernel q _).mpr le_rfl))).trans
      ((Subobject.pullback q).monotone bot_le))
  refine le_antisymm ?_ hMW
  let m : (M : C) ⟶ (W : C) := Subobject.ofLE M W hMW
  have hp : IsPullback W.arrow (Subobject.pullbackπ q U) q U.arrow :=
    (Subobject.isPullback q U).flip
  have hW : IsShortExact (hp.lift (kernel.ι q) 0 (by simp)) (Subobject.pullbackπ q U) :=
    ((isShortExact_iff (kernel.ι q) q).mpr
      ⟨kernel.condition q, ⟨kernelIsKernel q⟩, inferInstance⟩).of_isPullback hp
  let kM : kernel q ⟶ (M : C) :=
    (kernelSubobjectIso q).inv ≫ Subobject.ofLE (kernelSubobject q) M le_sup_right
  have hkMm : kM ≫ m = hp.lift (kernel.ι q) 0 (by simp) := (cancel_mono W.arrow).mp (by
    dsimp [kM, m]; rw [assoc, Subobject.ofLE_arrow, assoc, Subobject.ofLE_arrow,
      kernelSubobject_arrow', hp.lift_fst])
  have heZ : Subobject.ofLE Z M le_sup_left ≫ (m ≫ Subobject.pullbackπ q U) =
      existsFactorEpi q Z := (cancel_mono U.arrow).mp (by
    rw [assoc, assoc, ← hp.w, ← assoc m, Subobject.ofLE_arrow, ← assoc, Subobject.ofLE_arrow,
      existsFactorEpi_comp_arrow])
  have := isRegularEpi_existsFactorEpi q Z
  have : StrongEpi (Subobject.ofLE Z M le_sup_left ≫ (m ≫ Subobject.pullbackπ q U)) := by
    rw [heZ]; infer_instance
  have : StrongEpi (m ≫ Subobject.pullbackπ q U) :=
    strongEpi_of_strongEpi (Subobject.ofLE Z M le_sup_left) _
  have hM_w : kM ≫ (m ≫ Subobject.pullbackπ q U) = 0 := by rw [← assoc, hkMm, hW.w]
  have : Mono (kM ≫ m) := by rw [hkMm]; exact hW.mono_k
  have : Mono kM := mono_of_mono kM m
  have hM_se : IsShortExact kM (m ≫ Subobject.pullbackπ q U) :=
    ⟨hM_w, ⟨KernelFork.IsLimit.ofι _ _
      (fun x hx ↦ (KernelFork.IsLimit.lift' hW.isLimitKernelFork (x ≫ m) (by rw [assoc, hx])).val)
      (fun x hx ↦ (cancel_mono m).mp
        (by rw [assoc, hkMm]; exact (KernelFork.IsLimit.lift' _ _ _).property))
      (fun x hx l hl ↦ (cancel_mono kM).mp (hl.trans ((cancel_mono m).mp
        (by rw [assoc, hkMm]; exact
            (KernelFork.IsLimit.lift' hW.isLimitKernelFork _ _).property)).symm))⟩,
      isRegularEpi_of_strongEpi _⟩
  have : IsIso m := hM_se.isIso_mid_of_isProtomodular hP hW (𝟙 (kernel q)) m (𝟙 (U : C))
    (by rw [id_comp, hkMm]) (by rw [comp_id])
  exact Subobject.le_of_comm (inv m)
    (by rw [IsIso.inv_comp_eq]; exact (Subobject.ofLE_arrow hMW).symm)

/-- In a semi-abelian category, the regular direct image of a normal subobject along a regular
epimorphism is normal. -/
theorem Subobject.exists_normal_of_regularEpi [HasZeroMorphisms C] (hC : IsSemiAbelian C)
    [Regular C] {A B : C} (g : A ⟶ B) [IsRegularEpi g] (N : NormalSubobject A) :
    ∃ M : NormalSubobject B, M.toSubobject = (Subobject.«exists» g).obj N.toSubobject := by
  have hPush := hC.isHomological.hasPushoutsOfRegularEpis_of_isBarrExact hC.isBarrExact
  induction N using NormalSubobject.ind with | h k hk =>
  have := hk.mono; obtain ⟨hcok, hq_se⟩ := hk.hasCokernel_and_isShortExact hC.isProtomodular
  let q := cokernel.π k; have : IsRegularEpi q := hq_se.isRegularEpi_f
  have : HasPushout q g := hPush q g
  let pQ := pushout.inl q g; let pB := pushout.inr q g
  have : IsRegularEpi pB := ⟨⟨regularOfIsPushoutFstOfRegular (IsRegularEpi.getStruct q)
    pushout.condition (pushoutIsPushout q g)⟩⟩
  have : IsRegularEpi pQ := ⟨⟨regularOfIsPushoutSndOfRegular (IsRegularEpi.getStruct g)
    pushout.condition (pushoutIsPushout q g)⟩⟩
  let r₁₀ := Limits.pullback.fst g g; let r₁₁ := Limits.pullback.snd g g
  let r₂₀ := Limits.pullback.fst q q; let r₂₁ := Limits.pullback.snd q q
  let δ₁ : A ⟶ Limits.pullback g g := Limits.pullback.lift (𝟙 A) (𝟙 A) rfl
  let δ₂ : A ⟶ Limits.pullback q q := Limits.pullback.lift (𝟙 A) (𝟙 A) rfl
  let S := Limits.pullback r₁₁ r₂₀
  let a₁ : S ⟶ A := Limits.pullback.fst r₁₁ r₂₀ ≫ r₁₀
  let a₂ : S ⟶ A := Limits.pullback.fst r₁₁ r₂₀ ≫ r₁₁
  let a₃ : S ⟶ A := Limits.pullback.snd r₁₁ r₂₀ ≫ r₂₁
  let fac := Regular.strongEpiMonoFactorisation (Limits.prod.lift a₁ a₃)
  let t₀ : fac.I ⟶ A := fac.m ≫ Limits.prod.fst; let t₁ : fac.I ⟶ A := fac.m ≫ Limits.prod.snd
  have het₀ : fac.e ≫ t₀ = a₁ := by dsimp [t₀]; rw [← assoc, fac.fac, Limits.prod.lift_fst]
  have het₁ : fac.e ≫ t₁ = a₃ := by dsimp [t₁]; rw [← assoc, fac.fac, Limits.prod.lift_snd]
  have hmono_t : Mono (Limits.prod.lift t₀ t₁) := by
    rw [(Limits.prod.hom_ext (by simp [t₀]) (by simp [t₁]) : Limits.prod.lift t₀ t₁ = fac.m)]
    exact fac.m_mono
  let δS : A ⟶ S := Limits.pullback.lift δ₁ δ₂ (by simp [δ₁, δ₂, r₁₁, r₂₀])
  have hδt₀ : (δS ≫ fac.e) ≫ t₀ = 𝟙 A := by rw [assoc, het₀]; simp [δS, a₁, δ₁, r₁₀]
  have hδt₁ : (δS ≫ fac.e) ≫ t₁ = 𝟙 A := by rw [assoc, het₁]; simp [δS, a₃, δ₂, r₂₁]
  have heff : IsEffectiveEqRel t₀ t₁ := hC.isBarrExact.exists_isKernelPair
    (isInternalEqRel_of_reflexive hC.isProtomodular hmono_t hδt₀ hδt₁)
  obtain ⟨hcoeq, hkp⟩ := heff.hasCoequalizer_and_isKernelPair
  let j₁ : Limits.pullback g g ⟶ S := Limits.pullback.lift (𝟙 _) (r₁₁ ≫ δ₂) (by simp [δ₂, r₂₀])
  let j₂ : Limits.pullback q q ⟶ S := Limits.pullback.lift (r₂₀ ≫ δ₁) (𝟙 _) (by simp [δ₁, r₁₁])
  have hw₁ : r₁₀ ≫ coequalizer.π t₀ t₁ = r₁₁ ≫ coequalizer.π t₀ t₁ := by
    have h0 : (j₁ ≫ fac.e) ≫ t₀ = r₁₀ := by rw [assoc, het₀]; simp [j₁, a₁]
    have h1 : (j₁ ≫ fac.e) ≫ t₁ = r₁₁ := by rw [assoc, het₁]; simp [j₁, a₃, δ₂, r₂₁]
    rw [← h0, ← h1, assoc (j₁ ≫ fac.e), assoc (j₁ ≫ fac.e), coequalizer.condition]
  have hw₂ : r₂₀ ≫ coequalizer.π t₀ t₁ = r₂₁ ≫ coequalizer.π t₀ t₁ := by
    have h0 : (j₂ ≫ fac.e) ≫ t₀ = r₂₀ := by rw [assoc, het₀]; simp [j₂, a₁, δ₁, r₁₀]
    have h1 : (j₂ ≫ fac.e) ≫ t₁ = r₂₁ := by rw [assoc, het₁]; simp [j₂, a₃]
    rw [← h0, ← h1, assoc (j₂ ≫ fac.e), assoc (j₂ ≫ fac.e), coequalizer.condition]
  let hcg := (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct g)).isColimitCoforkOfIsPullback
    (IsKernelPair.of_hasPullback g)
  let hcq := (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q)).isColimitCoforkOfIsPullback
    (IsKernelPair.of_hasPullback q)
  let dQ : cokernel k ⟶ coequalizer t₀ t₁ := hcq.desc (Cofork.ofπ (coequalizer.π t₀ t₁) hw₂)
  let dB : B ⟶ coequalizer t₀ t₁ := hcg.desc (Cofork.ofπ (coequalizer.π t₀ t₁) hw₁)
  have hdQ : q ≫ dQ = coequalizer.π t₀ t₁ := Cofork.IsColimit.π_desc hcq
  have hdB : g ≫ dB = coequalizer.π t₀ t₁ := Cofork.IsColimit.π_desc hcg
  have hpush_eq : t₀ ≫ (g ≫ pB) = t₁ ≫ (q ≫ pQ) := by
    have : Epi fac.e := (IsRegularEpi.getStruct fac.e).epi
    refine (cancel_epi fac.e).mp ?_; rw [← assoc fac.e t₀, het₀, ← assoc fac.e t₁, het₁]
    dsimp [a₁, a₃, r₁₀, r₁₁, r₂₀, r₂₁, pQ, pB]
    rw [assoc, Limits.pullback.condition_assoc (f := g) (g := g),
      ← pushout.condition (f := q) (g := g), ← assoc,
      Limits.pullback.condition (f := r₁₁) (g := r₂₀), assoc,
      Limits.pullback.condition_assoc (f := q) (g := q), assoc]
  let uPush : coequalizer t₀ t₁ ⟶ pushout q g :=
    coequalizer.desc (g ≫ pB) (by rw [hpush_eq, ← pushout.condition])
  let vPush : pushout q g ⟶ coequalizer t₀ t₁ := pushout.desc dQ dB (hdQ.trans hdB.symm)
  have huPush : coequalizer.π t₀ t₁ ≫ uPush = g ≫ pB := coequalizer.π_desc _ _
  have hvQ : pQ ≫ vPush = dQ := pushout.inl_desc _ _ _
  have hvB : pB ≫ vPush = dB := pushout.inr_desc _ _ _
  have : Epi q := hq_se.epi_f; have : Epi g := (IsRegularEpi.getStruct g).epi
  have : IsIso uPush := ⟨⟨vPush,
    (cancel_epi (coequalizer.π t₀ t₁)).mp (by rw [← assoc, huPush, assoc, hvB, hdB, comp_id]),
    pushout.hom_ext
      ((cancel_epi q).mp (by change q ≫ pQ ≫ vPush ≫ uPush = q ≫ pQ ≫ 𝟙 _
                             rw [← assoc pQ, hvQ, ← assoc, hdQ, huPush, comp_id]
                             exact pushout.condition.symm))
      ((cancel_epi g).mp (by change g ≫ pB ≫ vPush ≫ uPush = g ≫ pB ≫ 𝟙 _
                             rw [← assoc pB, hvB, ← assoc, hdB, huPush, comp_id]))⟩⟩
  have hkp' : IsKernelPair (g ≫ pB) t₀ t₁ := by rw [← huPush]; exact hkp.comp_of_mono
  let φ : fac.I ⟶ Limits.pullback pB pQ := Limits.pullback.lift (t₀ ≫ g) (t₁ ≫ q)
    (by simp only [assoc]; exact hpush_eq)
  have hpb_φ : IsPullback φ (Limits.prod.lift t₀ t₁)
      (Limits.prod.lift (Limits.pullback.fst pB pQ) (Limits.pullback.snd pB pQ))
      (Limits.prod.map g q) :=
    ⟨⟨Limits.prod.hom_ext (by simp [φ]) (by simp [φ])⟩, ⟨PullbackCone.IsLimit.mk
      (Limits.prod.hom_ext (by simp [φ]) (by simp [φ]))
      (fun s ↦ hkp'.lift (s.snd ≫ Limits.prod.fst) (s.snd ≫ Limits.prod.snd) (by
        have h1 : (s.snd ≫ Limits.prod.fst) ≫ g = s.fst ≫ Limits.pullback.fst pB pQ := by
          simpa [assoc] using (s.condition =≫ Limits.prod.fst).symm
        have h2 : (s.snd ≫ Limits.prod.snd) ≫ q = s.fst ≫ Limits.pullback.snd pB pQ := by
          simpa [assoc] using (s.condition =≫ Limits.prod.snd).symm
        rw [← assoc, h1, assoc, Limits.pullback.condition, ← assoc, ← h2, ← pushout.condition,
          assoc]))
      (fun s ↦ Limits.pullback.hom_ext
        (by rw [assoc, Limits.pullback.lift_fst, ← assoc, hkp'.lift_fst]
            simpa [assoc] using (s.condition =≫ Limits.prod.fst).symm)
        (by rw [assoc, Limits.pullback.lift_snd, ← assoc, hkp'.lift_snd]
            simpa [assoc] using (s.condition =≫ Limits.prod.snd).symm))
      (fun _ ↦ Limits.prod.hom_ext (by simp [hkp'.lift_fst]) (by simp [hkp'.lift_snd]))
      (fun _ _ _ hm₂ ↦ (cancel_mono (Limits.prod.lift t₀ t₁)).mp (hm₂.trans
        (Limits.prod.hom_ext (by simp [hkp'.lift_fst]) (by simp [hkp'.lift_snd])).symm))⟩⟩
  have : IsRegularEpi φ :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb_φ.flip (isRegularEpi_prod_map g q)
  have hcomp_eq : a₂ ≫ Limits.pullback.lift g q pushout.condition.symm = fac.e ≫ φ :=
    Limits.pullback.hom_ext
      (by dsimp [φ, a₂, r₁₁, pQ, pB]
          rw [assoc, Limits.pullback.lift_fst, assoc fac.e, Limits.pullback.lift_fst, ← assoc, het₀]
          dsimp [a₁, r₁₀, r₁₁]
          simp only [assoc, Limits.pullback.condition (f := g) (g := g)])
      (by dsimp [φ, a₂, pQ, pB]
          rw [assoc, Limits.pullback.lift_snd, assoc fac.e, Limits.pullback.lift_snd, ← assoc, het₁]
          dsimp [a₃]
          rw [Limits.pullback.condition (f := r₁₁) (g := r₂₀), assoc, assoc]
          dsimp [r₂₀, r₂₁]; rw [Limits.pullback.condition (f := q) (g := q)])
  have : StrongEpi (a₂ ≫ Limits.pullback.lift g q pushout.condition.symm) := by
    rw [hcomp_eq]; exact strongEpi_comp fac.e φ
  have : StrongEpi (Limits.pullback.lift g q pushout.condition.symm) :=
    strongEpi_of_strongEpi a₂ _
  have hrp : IsRegularPushout q g pQ pB := (isRegularPushout_iff_of_hasPullback q g pQ pB).mpr
    ⟨pushout.condition, inferInstance, inferInstance, inferInstance, inferInstance,
      isRegularEpi_of_strongEpi _⟩
  let k' : _ ⟶ kernel pB :=
    kernel.lift pB (k ≫ g) (by rw [assoc, ← pushout.condition, ← assoc, hq_se.w, zero_comp])
  have hpB_se : IsShortExact (kernel.ι pB) pB :=
    (isShortExact_iff _ _).mpr ⟨kernel.condition pB, ⟨kernelIsKernel pB⟩, inferInstance⟩
  have : IsRegularEpi k' := (isRegularPushout_iff_isRegularEpi_kernel hC.isProtomodular hq_se
    hpB_se (kernel.lift_ι _ _ _) pushout.condition).mp hrp
  refine ⟨NormalSubobject.ofKernel pB, ?_⟩
  rw [NormalSubobject.toSubobject_ofKernel, NormalSubobject.toSubobject_mk_of_mono]
  have hfac_kg : existsFactorEpi g (Subobject.mk k) ≫
      ((Subobject.«exists» g).obj (Subobject.mk k)).arrow =
      ((Subobject.underlyingIso k).hom ≫ k') ≫ kernel.ι pB := by
    rw [existsFactorEpi_comp_arrow, assoc, kernel.lift_ι,
      Subobject.underlyingIso_hom_comp_eq_mk_assoc]
  have : StrongEpi ((Subobject.underlyingIso k).hom ≫ k') := strongEpi_comp _ _
  have : StrongEpi (existsFactorEpi g (Subobject.mk k)) :=
    let _ := isRegularEpi_existsFactorEpi g (Subobject.mk k); inferInstance
  have hsq₁ : CommSq (existsFactorEpi g (Subobject.mk k)) ((Subobject.underlyingIso k).hom ≫ k')
      ((Subobject.«exists» g).obj (Subobject.mk k)).arrow (kernel.ι pB) := ⟨hfac_kg⟩
  have hsq₂ : CommSq ((Subobject.underlyingIso k).hom ≫ k') (existsFactorEpi g (Subobject.mk k))
      (kernel.ι pB) ((Subobject.«exists» g).obj (Subobject.mk k)).arrow := ⟨hfac_kg.symm⟩
  exact le_antisymm (Subobject.mk_le_of_comm hsq₁.lift hsq₁.fac_right)
    (Subobject.le_mk_of_comm hsq₂.lift hsq₂.fac_right)

end SubobjectDirectImage
section HuqCommutator
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The comparison morphism `coprodToProd U V : U ⨿ V ⟶ U ⨯ V` from `⟨𝟙 U, 0⟩` and `⟨0, 𝟙 V⟩`. -/
noncomputable def coprodToProd [HasBinaryProducts C] [HasBinaryCoproducts C] (U V : C) :
    U ⨿ V ⟶ U ⨯ V :=
  coprod.desc (Limits.prod.lift (𝟙 U) 0) (Limits.prod.lift 0 (𝟙 V))

/-- Definitional unfolding of `CategoryTheory.coprodToProd`. -/
lemma coprodToProd_def [HasBinaryProducts C] [HasBinaryCoproducts C] (U V : C) :
    coprodToProd U V = coprod.desc (Limits.prod.lift (𝟙 U) 0) (Limits.prod.lift 0 (𝟙 V)) := rfl

/-- Left coproduct injection followed by `coprodToProd U V` is `⟨𝟙 U, 0⟩`. -/
@[reassoc (attr := simp)] lemma inl_coprodToProd [HasBinaryProducts C] [HasBinaryCoproducts C]
    (U V : C) : coprod.inl ≫ coprodToProd U V = Limits.prod.lift (𝟙 U) 0 := coprod.inl_desc _ _

/-- Right coproduct injection followed by `coprodToProd U V` is `⟨0, 𝟙 V⟩`. -/
@[reassoc (attr := simp)] lemma inr_coprodToProd [HasBinaryProducts C] [HasBinaryCoproducts C]
    (U V : C) : coprod.inr ≫ coprodToProd U V = Limits.prod.lift 0 (𝟙 V) := coprod.inr_desc _ _

/-- In a regular pointed-protomodular category with binary coproducts, `coprodToProd U V` is a
regular epimorphism. -/
lemma isRegularEpi_coprodToProd [Regular C] [HasBinaryCoproducts C] (hP : IsProtomodular C)
    (U V : C) : IsRegularEpi (coprodToProd U V) := by
  let F := Regular.strongEpiMonoFactorisation (coprodToProd U V)
  have : IsIso F.m := (prodSplitShortExact U V).isIso_of_mono_of_fac_of_isProtomodular hP F.m
    (coprod.inl ≫ F.e) (coprod.inr ≫ F.e)
    (by rw [assoc, F.fac, inl_coprodToProd]) (by rw [assoc, F.fac, inr_coprodToProd])
  have : StrongEpi (coprodToProd U V) := by rw [← F.fac]; exact strongEpi_comp F.e F.m
  exact isRegularEpi_of_strongEpi _

/-- `x` and `y` cooperate iff `kernel.ι (coprodToProd U V) ≫ coprod.desc x y = 0`. -/
lemma huqCooperate_iff_kernel_coprodToProd_comp_eq_zero [Regular C] [HasBinaryCoproducts C]
    (hP : IsProtomodular C) {U V B : C} (x : U ⟶ B) (y : V ⟶ B) :
    HuqCooperate x y ↔ kernel.ι (coprodToProd U V) ≫ coprod.desc x y = 0 := by
  have hreg : IsRegularEpi (coprodToProd U V) := isRegularEpi_coprodToProd hP U V
  refine ⟨fun ⟨φ, h₁, h₂⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hdesc : coprodToProd U V ≫ φ = coprod.desc x y :=
      coprod.hom_ext (by rw [inl_coprodToProd_assoc, h₁, coprod.inl_desc])
        (by rw [inr_coprodToProd_assoc, h₂, coprod.inr_desc])
    rw [← hdesc, kernel.condition_assoc, zero_comp]
  · have hse : IsShortExact (kernel.ι (coprodToProd U V)) (coprodToProd U V) :=
      (isShortExact_iff _ _).mpr ⟨kernel.condition _, ⟨kernelIsKernel _⟩, hreg⟩
    let hc := hse.isColimitCokernelCofork hP
    let φ : U ⨯ V ⟶ B := hc.desc (CokernelCofork.ofπ (coprod.desc x y) h0)
    have hφ : coprodToProd U V ≫ φ = coprod.desc x y := Cofork.IsColimit.π_desc hc
    exact ⟨φ, by rw [← inl_coprodToProd, assoc, hφ, coprod.inl_desc],
      by rw [← inr_coprodToProd, assoc, hφ, coprod.inr_desc]⟩

/-- The Huq commutator `[X, Y]` of subobjects `X, Y : Subobject A` in a semi-abelian category. -/
noncomputable def huqComm (hC : IsSemiAbelian C) {A : C} (X Y : Subobject A) :
    NormalSubobject A :=
  have := hC.regular; have := hC.hasBinaryCoproducts; have := hC.hasCokernels
  NormalSubobject.ofKernel
    (cokernel.π (kernel.ι (coprodToProd (X : C) (Y : C)) ≫ coprod.desc X.arrow Y.arrow))

/-- Definitional unfolding of `CategoryTheory.huqComm`. -/
lemma huqComm_def (hC : IsSemiAbelian C) [Regular C] [HasBinaryCoproducts C] [HasCokernels C]
    {A : C} (X Y : Subobject A) :
    huqComm hC X Y = NormalSubobject.ofKernel
      (cokernel.π (kernel.ι (coprodToProd (X : C) (Y : C)) ≫ coprod.desc X.arrow Y.arrow)) := rfl

/-- Universal property of the Huq commutator with respect to a regular epimorphism `q : A ⟶ Q`. -/
theorem huqComm_le_ofKernel_iff (hC : IsSemiAbelian C) [Regular C] {A Q : C}
    (X Y : Subobject A) (q : A ⟶ Q) [IsRegularEpi q] :
    huqComm hC X Y ≤ NormalSubobject.ofKernel q ↔ HuqCooperate (X.arrow ≫ q) (Y.arrow ≫ q) := by
  have := hC.hasBinaryCoproducts; have := hC.hasCokernels
  let w := kernel.ι (coprodToProd (X : C) (Y : C)) ≫ coprod.desc X.arrow Y.arrow
  have : IsRegularEpi (cokernel.π w) := isRegularEpi_cokernel_π w
  rw [huqComm_def, ← regQuotOrderIsoNormalSubobject_mk hC.isHomological (cokernel.π w),
    ← regQuotOrderIsoNormalSubobject_mk hC.isHomological q,
    (regQuotOrderIsoNormalSubobject hC.isHomological A).le_iff_le, RegQuot.mk_le_mk_iff,
    huqCooperate_iff_kernel_coprodToProd_comp_eq_zero hC.isProtomodular]
  have hwq : w ≫ q = kernel.ι (coprodToProd (X : C) (Y : C)) ≫
      coprod.desc (X.arrow ≫ q) (Y.arrow ≫ q) := by
    dsimp [w]; rw [assoc]; congr 1; exact coprod.hom_ext (by simp) (by simp)
  exact ⟨fun ⟨h, hh⟩ ↦ by rw [← hwq, ← hh, cokernel.condition_assoc, zero_comp],
    fun h0 ↦ ⟨cokernel.desc w q (hwq.trans h0), cokernel.π_desc _ _ _⟩⟩

/-- In a regular homological category, every normal subobject `N : NormalSubobject A` is the kernel
normal subobject `NormalSubobject.ofKernel q` of a regular epimorphism `q : A ⟶ Q`. -/
lemma IsHomological.exists_regularEpi_ofKernel (hC : IsHomological C) [Regular C]
    {A : C} (N : NormalSubobject A) :
    ∃ (Q : C) (q : A ⟶ Q) (_ : IsRegularEpi q), NormalSubobject.ofKernel q = N := by
  induction N using NormalSubobject.ind with | h k hk =>
  obtain ⟨hcok, hse⟩ := hk.hasCokernel_and_isShortExact hC.isProtomodular
  have : IsRegularEpi (cokernel.π k) := hse.isRegularEpi_f
  exact ⟨cokernel k, cokernel.π k, inferInstance, by
    rw [← regQuotOrderIsoNormalSubobject_mk hC (cokernel.π k),
      ← regQuotOrderIsoNormalSubobject_symm_mk hC k hk, OrderIso.apply_symm_apply]⟩

/-- Universal property of the Huq commutator with respect to an arbitrary normal subobject `N`. -/
theorem huqComm_le_iff (hC : IsSemiAbelian C) [Regular C] {A : C}
    (X Y : Subobject A) (N : NormalSubobject A) :
    huqComm hC X Y ≤ N ↔ ∀ ⦃Q : C⦄ (q : A ⟶ Q) [IsRegularEpi q],
      NormalSubobject.ofKernel q = N → HuqCooperate (X.arrow ≫ q) (Y.arrow ≫ q) := by
  refine ⟨fun h Q q _ hq ↦ (huqComm_le_ofKernel_iff hC X Y q).mp (hq ▸ h), fun h ↦ ?_⟩
  obtain ⟨Q, q, _, hq⟩ := hC.isHomological.exists_regularEpi_ofKernel N
  rw [← hq]; exact (huqComm_le_ofKernel_iff hC X Y q).mpr (h q hq)

/-- Two subobjects `X, Y : Subobject A` commute (`[X, Y] = ⊥`) iff their arrows cooperate. -/
theorem huqComm_eq_bot_iff (hC : IsSemiAbelian C) [HasZeroObject C] [Regular C]
    {A : C} (X Y : Subobject A) : huqComm hC X Y = ⊥ ↔ HuqCooperate X.arrow Y.arrow := by
  rw [← le_bot_iff, ← NormalSubobject.ofKernel_id A, huqComm_le_ofKernel_iff hC X Y (𝟙 A),
    comp_id, comp_id]

/-- The Huq commutator is symmetric: `[X, Y] = [Y, X]`. -/
theorem huqComm_symm (hC : IsSemiAbelian C) {A : C} (X Y : Subobject A) :
    huqComm hC X Y = huqComm hC Y X :=
  have := hC.regular
  le_antisymm
    ((huqComm_le_iff hC X Y _).mpr fun _ q _ hq ↦
      ((huqComm_le_ofKernel_iff hC Y X q).mp hq.ge).symm)
    ((huqComm_le_iff hC Y X _).mpr fun _ q _ hq ↦
      ((huqComm_le_ofKernel_iff hC X Y q).mp hq.ge).symm)

/-- The Huq commutator is monotone in both arguments. -/
theorem huqComm_mono (hC : IsSemiAbelian C) {A : C} {X₁ X₂ Y₁ Y₂ : Subobject A}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) : huqComm hC X₁ Y₁ ≤ huqComm hC X₂ Y₂ := by
  have := hC.regular; refine (huqComm_le_iff hC X₁ Y₁ _).mpr fun _ q _ hq ↦ ?_
  simpa only [← assoc, Subobject.ofLE_arrow] using
    ((huqComm_le_ofKernel_iff hC X₂ Y₂ q).mp hq.ge).comp_left
      (Subobject.ofLE X₁ X₂ hX) (Subobject.ofLE Y₁ Y₂ hY)

/-- `[⊥, Y] = ⊥` for any subobject `Y`. -/
@[simp] lemma huqComm_bot_left (hC : IsSemiAbelian C) [HasZeroObject C] {A : C} (Y : Subobject A) :
    huqComm hC ⊥ Y = ⊥ := by
  have := hC.regular; rw [huqComm_eq_bot_iff, Subobject.bot_arrow]; exact huqCooperate_zero_left _

/-- `[X, ⊥] = ⊥` for any subobject `X`. -/
@[simp] lemma huqComm_bot_right (hC : IsSemiAbelian C) [HasZeroObject C] {A : C} (X : Subobject A) :
    huqComm hC X ⊥ = ⊥ := by rw [huqComm_symm, huqComm_bot_left]

/-- For a normal subobject `X` and any subobject `Y`, `[X, Y] ≤ X`. -/
lemma huqComm_le_of_normal_left (hC : IsSemiAbelian C) {A : C}
    (X : NormalSubobject A) (Y : Subobject A) : huqComm hC X.toSubobject Y ≤ X := by
  have := hC.regular; refine (huqComm_le_iff hC _ Y X).mpr fun _ q _ hq ↦ ?_
  rw [show X.toSubobject.arrow ≫ q = 0 by
    rw [← hq, NormalSubobject.toSubobject_ofKernel, kernelSubobject_arrow_comp]]
  exact huqCooperate_zero_left _

/-- For any subobject `X` and a normal subobject `Y`, `[X, Y] ≤ Y`. -/
lemma huqComm_le_of_normal_right (hC : IsSemiAbelian C) {A : C}
    (X : Subobject A) (Y : NormalSubobject A) : huqComm hC X Y.toSubobject ≤ Y := by
  rw [huqComm_symm]; exact huqComm_le_of_normal_left hC Y X

/-- For normal subobjects `X` and `Y`, `[X, Y] ≤ X ⊓ Y`. -/
theorem huqComm_le_inf_of_normal (hC : IsSemiAbelian C) [HasFiniteLimits C] {A : C}
    (X Y : NormalSubobject A) : huqComm hC X.toSubobject Y.toSubobject ≤ X ⊓ Y :=
  le_inf (huqComm_le_of_normal_left hC X Y.toSubobject)
    (huqComm_le_of_normal_right hC X.toSubobject Y)

/-- Regular direct images preserve the Huq commutator: `g([X, Y]_A) = [g(X), g(Y)]_B`. -/
theorem exists_huqComm_of_regularEpi (hC : IsSemiAbelian C) [Regular C] {A B : C}
    (g : A ⟶ B) [IsRegularEpi g] (X Y : Subobject A) :
    (Subobject.«exists» g).obj (huqComm hC X Y).toSubobject =
      (huqComm hC ((Subobject.«exists» g).obj X) ((Subobject.«exists» g).obj Y)).toSubobject := by
  have h_le : ∀ ⦃Q : C⦄ (q : B ⟶ Q) [IsRegularEpi q],
      (Subobject.«exists» g).obj (huqComm hC X Y).toSubobject ≤
        (NormalSubobject.ofKernel q).toSubobject ↔
      huqComm hC ((Subobject.«exists» g).obj X) ((Subobject.«exists» g).obj Y) ≤
        NormalSubobject.ofKernel q := by
    intro Q q _; have : IsRegularEpi (g ≫ q) := isRegularEpi_comp_of_regular g q
    rw [(Subobject.existsPullbackAdj g).gc.le_iff_le, NormalSubobject.toSubobject_ofKernel,
      Subobject.pullback_kernelSubobject, ← NormalSubobject.toSubobject_ofKernel (g ≫ q),
      NormalSubobject.toSubobject.le_iff_le, huqComm_le_ofKernel_iff hC X Y (g ≫ q),
      huqComm_le_ofKernel_iff hC _ _ q]
    have hX : existsFactorEpi g X ≫ (((Subobject.«exists» g).obj X).arrow ≫ q) =
        X.arrow ≫ g ≫ q := by rw [← assoc, existsFactorEpi_comp_arrow, assoc]
    have hY : existsFactorEpi g Y ≫ (((Subobject.«exists» g).obj Y).arrow ≫ q) =
        Y.arrow ≫ g ≫ q := by rw [← assoc, existsFactorEpi_comp_arrow, assoc]
    have := isRegularEpi_existsFactorEpi g X; have := isRegularEpi_existsFactorEpi g Y
    exact ⟨fun h ↦ by rw [← hX, ← hY] at h
                      exact (h.of_comp_regularEpi_left hC.isProtomodular).of_comp_regularEpi_right
                        hC.isProtomodular,
      fun h ↦ by rw [← hX, ← hY]; exact h.comp_left (existsFactorEpi g X) (existsFactorEpi g Y)⟩
  obtain ⟨M, hM⟩ := Subobject.exists_normal_of_regularEpi hC g (huqComm hC X Y)
  rw [← hM]; congr 1
  obtain ⟨Q₁, q₁, _, hq₁⟩ := hC.isHomological.exists_regularEpi_ofKernel M
  obtain ⟨Q₂, q₂, _, hq₂⟩ := hC.isHomological.exists_regularEpi_ofKernel
    (huqComm hC ((Subobject.«exists» g).obj X) ((Subobject.«exists» g).obj Y))
  exact le_antisymm
    (by rw [← NormalSubobject.toSubobject.le_iff_le, hM, ← hq₂]; exact (h_le q₂).mpr hq₂.ge)
    (by rw [← hq₁]; exact (h_le q₁).mp (by rw [← hM, hq₁]))

end HuqCommutator
section NormalClosureAndAmbientChange
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The normal closure of a subobject `Z : Subobject A` in a semi-abelian category. -/
noncomputable def normalClosure (hC : IsSemiAbelian C) {A : C} (Z : Subobject A) :
    NormalSubobject A :=
  have := hC.regular; have := hC.hasCokernels; NormalSubobject.ofKernel (cokernel.π Z.arrow)

/-- Definitional unfolding of `CategoryTheory.normalClosure`. -/
lemma normalClosure_def (hC : IsSemiAbelian C) [Regular C] [HasCokernels C] {A : C}
    (Z : Subobject A) : normalClosure hC Z = NormalSubobject.ofKernel (cokernel.π Z.arrow) := rfl

/-- Universal property of `normalClosure`: `normalClosure hC Z ≤ N ↔ Z ≤ N.toSubobject`. -/
@[simp, grind =]
theorem normalClosure_le_iff (hC : IsSemiAbelian C) {A : C}
    (Z : Subobject A) (N : NormalSubobject A) :
    normalClosure hC Z ≤ N ↔ Z ≤ N.toSubobject := by
  have := hC.regular; have := hC.hasCokernels
  obtain ⟨Q, q, _, hq⟩ := hC.isHomological.exists_regularEpi_ofKernel N
  rw [← hq, normalClosure_def]
  have : IsRegularEpi (cokernel.π Z.arrow) := isRegularEpi_cokernel_π Z.arrow
  rw [NormalSubobject.toSubobject_ofKernel,
    ← regQuotOrderIsoNormalSubobject_mk hC.isHomological (cokernel.π Z.arrow),
    ← regQuotOrderIsoNormalSubobject_mk hC.isHomological q,
    (regQuotOrderIsoNormalSubobject hC.isHomological A).le_iff_le, RegQuot.mk_le_mk_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ le_kernelSubobject q Z (by rw [← hh, cokernel.condition_assoc, zero_comp]),
    fun hle ↦ ⟨cokernel.desc Z.arrow q (by
      rw [← Subobject.ofLE_arrow hle, assoc, kernelSubobject_arrow_comp, comp_zero]),
      cokernel.π_desc _ _ _⟩⟩

/-- Every subobject is contained in its normal closure. -/
lemma le_normalClosure (hC : IsSemiAbelian C) {A : C} (Z : Subobject A) :
    Z ≤ (normalClosure hC Z).toSubobject := (normalClosure_le_iff hC Z _).mp le_rfl

/-- The normal closure of an already normal subobject `N.toSubobject` is `N`. -/
@[simp] lemma normalClosure_toSubobject (hC : IsSemiAbelian C) {A : C} (N : NormalSubobject A) :
    normalClosure hC N.toSubobject = N :=
  le_antisymm ((normalClosure_le_iff hC _ _).mpr le_rfl)
    (NormalSubobject.toSubobject.le_iff_le.mp (le_normalClosure hC N.toSubobject))

/-- Normal closure is monotone. -/
lemma normalClosure_mono (hC : IsSemiAbelian C) {A : C} {Z₁ Z₂ : Subobject A} (h : Z₁ ≤ Z₂) :
    normalClosure hC Z₁ ≤ normalClosure hC Z₂ :=
  (normalClosure_le_iff hC Z₁ _).mpr (h.trans (le_normalClosure hC Z₂))

/-- The normal closure of `⊥` is `⊥`. -/
@[simp] lemma normalClosure_bot (hC : IsSemiAbelian C) [HasZeroObject C] {A : C} :
    normalClosure hC (⊥ : Subobject A) = ⊥ :=
  le_antisymm ((normalClosure_le_iff hC ⊥ ⊥).mpr bot_le) bot_le

/-- In a semi-abelian category, any monomorphism `u : U ⟶ Q` cooperating with `𝟙 Q` is normal. -/
theorem isNormalMono_of_huqCooperate_id (hC : IsSemiAbelian C) [Regular C] {U Q : C}
    (u : U ⟶ Q) [Mono u] (h : HuqCooperate u (𝟙 Q)) : IsNormalMono u := by
  have := hC.hasZeroObject; obtain ⟨φ, hφ₁, hφ₂⟩ := h
  have h₁_se : IsShortExact (Limits.prod.lift (𝟙 U) (0 : U ⟶ Q)) Limits.prod.snd :=
    (prodSplitShortExact U Q).isSplitShortExact.isShortExact
  let S₂ : SplitShortExact C :=
    { K := Q, A := Q ⨯ Q, B := Q, k := Limits.prod.lift 0 (𝟙 Q), f := Limits.prod.fst
      s := Limits.prod.lift (𝟙 Q) (𝟙 Q), w := Limits.prod.lift_fst _ _
      isKernel := KernelFork.IsLimit.ofι _ _ (fun g _ ↦ g ≫ Limits.prod.snd)
        (fun g hg ↦ Limits.prod.hom_ext (by simp [hg]) (by simp))
        (fun _ _ m hm ↦ by simpa using hm =≫ Limits.prod.snd)
      sec := Limits.prod.lift_fst _ _ }
  have hmono : Mono (Limits.prod.lift Limits.prod.snd φ) :=
    h₁_se.mono_mid_of_isProtomodular hC.isProtomodular S₂.isSplitShortExact.isShortExact u
      (Limits.prod.lift Limits.prod.snd φ) (𝟙 Q)
      (Limits.prod.hom_ext (by dsimp [S₂]; simp) (by dsimp [S₂]; simp [hφ₁]))
      (by dsimp [S₂]; simp)
  obtain ⟨Y, f, hkp⟩ := hC.isBarrExact.exists_isKernelPair
    (isInternalEqRel_of_reflexive hC.isProtomodular hmono (Limits.prod.lift_snd 0 (𝟙 Q)) hφ₂)
  have huf : u ≫ f = 0 := by
    rw [← hφ₁, assoc, ← hkp.w, ← assoc, Limits.prod.lift_snd, zero_comp]
  have hfac_u : ∀ {W : C} (x : W ⟶ Q) (hx : x ≫ f = 0),
      (hkp.lift 0 x (by rw [zero_comp, hx]) ≫ Limits.prod.fst) ≫ u = x := fun x hx ↦ by
    let v := hkp.lift 0 x (by rw [zero_comp, hx])
    have hv : (v ≫ Limits.prod.fst) ≫ Limits.prod.lift (𝟙 U) 0 = v :=
      Limits.prod.hom_ext (by simp) (by simp [v, hkp.lift_fst])
    rw [← hφ₁, ← assoc, hv, hkp.lift_snd]
  exact ⟨{ Z := Y
           g := f
           w := huf
           isLimit := KernelFork.IsLimit.ofι _ _
             (fun x hx ↦ hkp.lift 0 x (by rw [zero_comp, hx]) ≫ Limits.prod.fst)
             (fun x hx ↦ hfac_u x hx)
             (fun x hx _ hm ↦ (cancel_mono u).mp (hm.trans (hfac_u x hx).symm)) }⟩

/-- **Mantovani--Metere normal-closure formula**: `(normalClosure hC Z).toSubobject = Z ⊔ [Z, ⊤]`.
-/
theorem normalClosure_toSubobject_eq_sup_huqComm (hC : IsSemiAbelian C) [HasZeroObject C]
    [Regular C] [HasBinaryCoproducts C] {A : C} (Z : Subobject A) :
    (normalClosure hC Z).toSubobject = Z ⊔ (huqComm hC Z ⊤).toSubobject := by
  refine le_antisymm ?_ (sup_le (le_normalClosure hC Z) (NormalSubobject.toSubobject.monotone
    ((huqComm_mono hC (le_normalClosure hC Z) le_rfl).trans
      (huqComm_le_of_normal_left hC (normalClosure hC Z) ⊤))))
  obtain ⟨Q, q, _, hq⟩ := hC.isHomological.exists_regularEpi_ofKernel (huqComm hC Z ⊤)
  have hcoop : HuqCooperate (Z.arrow ≫ q) ((⊤ : Subobject A).arrow ≫ q) :=
    (huqComm_le_ofKernel_iff hC Z ⊤ q).mp hq.ge
  let U := (Subobject.«exists» q).obj Z
  have := isRegularEpi_existsFactorEpi q Z
  have := isRegularEpi_comp_of_regular (⊤ : Subobject A).arrow q
  have hcoop_u : HuqCooperate U.arrow (𝟙 Q) := by
    rw [← existsFactorEpi_comp_arrow q Z, ← comp_id ((⊤ : Subobject A).arrow ≫ q)] at hcoop
    exact (hcoop.of_comp_regularEpi_left hC.isProtomodular).of_comp_regularEpi_right
      hC.isProtomodular
  obtain ⟨R, r, _, hr⟩ := hC.isHomological.exists_regularEpi_ofKernel
    (NormalSubobject.mk U.arrow (isNormalMono_of_huqCooperate_id hC U.arrow hcoop_u))
  have hW_norm : (Subobject.pullback q).obj U = (NormalSubobject.ofKernel (q ≫ r)).toSubobject := by
    rw [show U = kernelSubobject r by rw [← NormalSubobject.toSubobject_ofKernel, hr,
      NormalSubobject.toSubobject_mk_of_mono, Subobject.mk_arrow],
      Subobject.pullback_kernelSubobject, NormalSubobject.toSubobject_ofKernel]
  have hZ_le : normalClosure hC Z ≤ NormalSubobject.ofKernel (q ≫ r) :=
    (normalClosure_le_iff hC Z _).mpr (by rw [← hW_norm]; exact Subobject.le_pullback_exists q Z)
  calc (normalClosure hC Z).toSubobject
    _ ≤ (NormalSubobject.ofKernel (q ≫ r)).toSubobject := NormalSubobject.toSubobject.monotone hZ_le
    _ = (Subobject.pullback q).obj U := hW_norm.symm
    _ = Z ⊔ kernelSubobject q := Subobject.pullback_exists_eq_sup_kernel hC.isProtomodular q Z
    _ = Z ⊔ (huqComm hC Z ⊤).toSubobject := by rw [← NormalSubobject.toSubobject_ofKernel, hq]

/-- Ambient change along a mono `m : X ⟶ Y`: `[m(S), m(T)]_Y` is the normal closure of
`m([S, T]_X)` in `Y`. -/
theorem huqComm_map_eq_normalClosure (hC : IsSemiAbelian C) {X Y : C} (m : X ⟶ Y) [Mono m]
    (S T : Subobject X) :
    huqComm hC ((Subobject.map m).obj S) ((Subobject.map m).obj T) =
      normalClosure hC ((Subobject.map m).obj (huqComm hC S T).toSubobject) := by
  have := hC.regular
  obtain ⟨eS, heS⟩ := subobject_map_arrow_iso m S; obtain ⟨eT, heT⟩ := subobject_map_arrow_iso m T
  have h_le : ∀ ⦃Q : C⦄ (q : Y ⟶ Q) [IsRegularEpi q],
      huqComm hC ((Subobject.map m).obj S) ((Subobject.map m).obj T) ≤ NormalSubobject.ofKernel q ↔
      normalClosure hC ((Subobject.map m).obj (huqComm hC S T).toSubobject) ≤
        NormalSubobject.ofKernel q := by
    intro Q q _
    rw [huqComm_le_ofKernel_iff hC _ _ q, normalClosure_le_iff,
      (Subobject.mapPullbackAdj m).gc.le_iff_le, NormalSubobject.toSubobject_ofKernel,
      Subobject.pullback_kernelSubobject]
    let F := Regular.strongEpiMonoFactorisation (m ≫ q); have : Mono F.m := F.m_mono
    have hker : kernelSubobject (m ≫ q) = (NormalSubobject.ofKernel F.e).toSubobject := by
      rw [NormalSubobject.toSubobject_ofKernel]
      refine le_antisymm (le_kernelSubobject F.e _ ((cancel_mono F.m).mp
          (by rw [assoc, F.fac, kernelSubobject_arrow_comp, zero_comp])))
        (le_kernelSubobject (m ≫ q) _ ?_)
      calc (kernelSubobject F.e).arrow ≫ m ≫ q
        _ = (kernelSubobject F.e).arrow ≫ F.e ≫ F.m := by rw [F.fac]
        _ = 0 := by rw [← assoc, kernelSubobject_arrow_comp, zero_comp]
    rw [hker, NormalSubobject.toSubobject.le_iff_le, huqComm_le_ofKernel_iff hC S T F.e]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [heS, heT] at h
      exact (by simpa only [assoc, Iso.inv_hom_id_assoc, F.fac] using h.comp_left eS.inv eT.inv :
        HuqCooperate ((S.arrow ≫ F.e) ≫ F.m) ((T.arrow ≫ F.e) ≫ F.m)).of_comp_mono hC.isProtomodular
    · rw [heS, heT]
      simpa only [assoc] using (by simpa only [assoc, F.fac] using h.comp_right F.m :
        HuqCooperate (S.arrow ≫ m ≫ q) (T.arrow ≫ m ≫ q)).comp_left eS.hom eT.hom
  obtain ⟨Q₁, q₁, _, hq₁⟩ := hC.isHomological.exists_regularEpi_ofKernel
    (huqComm hC ((Subobject.map m).obj S) ((Subobject.map m).obj T))
  obtain ⟨Q₂, q₂, _, hq₂⟩ := hC.isHomological.exists_regularEpi_ofKernel
    (normalClosure hC ((Subobject.map m).obj (huqComm hC S T).toSubobject))
  exact le_antisymm (hq₂ ▸ (h_le q₂).mpr hq₂.ge) (hq₁ ▸ (h_le q₁).mp hq₁.ge)

/-- Ambient-change inclusion: `m([S, T]_X) ≤ [m(S), m(T)]_Y` for any monomorphism `m : X ⟶ Y`. -/
lemma map_huqComm_le (hC : IsSemiAbelian C) {X Y : C} (m : X ⟶ Y) [Mono m] (S T : Subobject X) :
    (Subobject.map m).obj (huqComm hC S T).toSubobject ≤
      (huqComm hC ((Subobject.map m).obj S) ((Subobject.map m).obj T)).toSubobject := by
  rw [huqComm_map_eq_normalClosure]; exact le_normalClosure hC _

/-- Ambient-change formula: `[m(S), m(T)]_Y = m([S, T]_X) ⊔ [m([S, T]_X), ⊤]_Y`. -/
theorem huqComm_map_toSubobject (hC : IsSemiAbelian C) [HasZeroObject C] [Regular C]
    [HasBinaryCoproducts C] {X Y : C} (m : X ⟶ Y) [Mono m] (S T : Subobject X) :
    (huqComm hC ((Subobject.map m).obj S) ((Subobject.map m).obj T)).toSubobject =
      (Subobject.map m).obj (huqComm hC S T).toSubobject ⊔
        (huqComm hC ((Subobject.map m).obj (huqComm hC S T).toSubobject) ⊤).toSubobject := by
  rw [huqComm_map_eq_normalClosure, normalClosure_toSubobject_eq_sup_huqComm]

/-- If `[S, T]_X = ⊥`, then `[m(S), m(T)]_Y = ⊥` for any monomorphism `m : X ⟶ Y`. -/
lemma huqComm_map_eq_bot_of_eq_bot (hC : IsSemiAbelian C) [HasZeroObject C] {X Y : C}
    (m : X ⟶ Y) [Mono m] {S T : Subobject X} (h : huqComm hC S T = ⊥) :
    huqComm hC ((Subobject.map m).obj S) ((Subobject.map m).obj T) = ⊥ := by
  rw [huqComm_map_eq_normalClosure, h, NormalSubobject.toSubobject_bot, Subobject.map_bot,
    normalClosure_bot]

/-- If a subobject `X : Subobject A` satisfies `[⊤, ⊤]_X = ⊥`, then `[X, X]_A = ⊥`. -/
lemma huqComm_self_eq_bot_of_top (hC : IsSemiAbelian C) [HasZeroObject C] {A : C}
    (X : Subobject A) (h : huqComm hC (⊤ : Subobject (X : C)) ⊤ = ⊥) : huqComm hC X X = ⊥ := by
  have hmap : (Subobject.map X.arrow).obj ⊤ = X := by rw [Subobject.map_top, Subobject.mk_arrow]
  simpa only [hmap] using huqComm_map_eq_bot_of_eq_bot hC X.arrow h

end NormalClosureAndAmbientChange
section IteratedHuqCommutator
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The `n`-fold iterated Huq commutator `γ^n_S(T)` of subobjects `S, T : Subobject A`. -/
noncomputable def iterHuqComm (hC : IsSemiAbelian C) {A : C} (S : Subobject A) :
    ℕ → Subobject A → Subobject A
  | 0, T => T
  | n + 1, T => (huqComm hC S (iterHuqComm hC S n T)).toSubobject

/-- Zero-step iterated Huq commutator `γ^0_S(T) = T`. -/
@[simp, grind =] lemma iterHuqComm_zero (hC : IsSemiAbelian C) {A : C} (S T : Subobject A) :
    iterHuqComm hC S 0 T = T := rfl

/-- Successor step `γ^{n + 1}_S(T) = [S, γ^n_S(T)]` for iterated Huq commutators. -/
@[simp, grind =] lemma iterHuqComm_succ (hC : IsSemiAbelian C) {A : C} (S T : Subobject A) (n : ℕ) :
    iterHuqComm hC S (n + 1) T = (huqComm hC S (iterHuqComm hC S n T)).toSubobject := rfl

/-- The iterated Huq commutator `iterHuqComm hC S n T` is monotone in both `S` and `T`. -/
lemma iterHuqComm_mono (hC : IsSemiAbelian C) {A : C} {S₁ S₂ T₁ T₂ : Subobject A}
    (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) (n : ℕ) :
    iterHuqComm hC S₁ n T₁ ≤ iterHuqComm hC S₂ n T₂ := by
  induction n with
  | zero => exact hT
  | succ n ih => exact NormalSubobject.toSubobject.monotone (huqComm_mono hC hS ih)

/-- Composition law `γ^{m + n}_S(T) = γ^m_S(γ^n_S(T))` for iterated Huq commutators. -/
lemma iterHuqComm_add (hC : IsSemiAbelian C) {A : C} (S T : Subobject A) (m n : ℕ) :
    iterHuqComm hC S (m + n) T = iterHuqComm hC S m (iterHuqComm hC S n T) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterHuqComm_succ, iterHuqComm_succ, ih]

/-- Iterated Huq commutator on `⊥` vanishes in every degree. -/
@[simp] lemma iterHuqComm_bot (hC : IsSemiAbelian C) [HasZeroObject C] {A : C}
    (S : Subobject A) (n : ℕ) : iterHuqComm hC S n ⊥ = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterHuqComm_succ, ih, huqComm_bot_right, NormalSubobject.toSubobject_bot]

/-- Every positive-step iterated Huq commutator `iterHuqComm hC S (n + 1) T` is normal. -/
lemma iterHuqComm_succ_isNormal (hC : IsSemiAbelian C) {A : C} (S T : Subobject A) (n : ℕ) :
    IsNormalMono (iterHuqComm hC S (n + 1) T).arrow :=
  NormalSubobject.isNormalMono_toSubobject_arrow _

/-- For any normal subobject `N`, `iterHuqComm hC S n N.toSubobject ≤ N.toSubobject`. -/
lemma iterHuqComm_le_of_normal (hC : IsSemiAbelian C) {A : C} (S : Subobject A)
    (N : NormalSubobject A) (n : ℕ) : iterHuqComm hC S n N.toSubobject ≤ N.toSubobject := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact NormalSubobject.toSubobject.monotone
      ((huqComm_mono hC le_rfl ih).trans (huqComm_le_of_normal_right hC S N))

/-- Regular direct images commute with iterated Huq commutators. -/
theorem exists_iterHuqComm_of_regularEpi (hC : IsSemiAbelian C) [Regular C] {A B : C}
    (g : A ⟶ B) [IsRegularEpi g] (S T : Subobject A) (n : ℕ) :
    (Subobject.«exists» g).obj (iterHuqComm hC S n T) =
      iterHuqComm hC ((Subobject.«exists» g).obj S) n ((Subobject.«exists» g).obj T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterHuqComm_succ, exists_huqComm_of_regularEpi, ih, iterHuqComm_succ]

/-- Ambient-change inclusion for iterated Huq commutators along a monomorphism `m : X ⟶ Y`:
`m(γ^n_S(T)) ≤ γ^n_{m(S)}(m(T))`. -/
lemma map_iterHuqComm_le (hC : IsSemiAbelian C) {X Y : C} (m : X ⟶ Y) [Mono m]
    (S T : Subobject X) (n : ℕ) :
    (Subobject.map m).obj (iterHuqComm hC S n T) ≤
      iterHuqComm hC ((Subobject.map m).obj S) n ((Subobject.map m).obj T) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterHuqComm_succ, iterHuqComm_succ]
    exact (map_huqComm_le hC m S (iterHuqComm hC S n T)).trans
      (NormalSubobject.toSubobject.monotone (huqComm_mono hC le_rfl ih))

/-- An object `A` of a semi-abelian category is abelian if `[⊤, ⊤]_A = ⊥`. -/
def IsAbelianObj (hC : IsSemiAbelian C) (A : C) : Prop :=
  let _ := hC.hasZeroObject; huqComm hC (⊤ : Subobject A) ⊤ = ⊥

/-- Characterization of `CategoryTheory.IsAbelianObj` under ambient `[HasZeroObject C]`. -/
@[grind =] lemma isAbelianObj_iff (hC : IsSemiAbelian C) [HasZeroObject C] (A : C) :
    IsAbelianObj hC A ↔ huqComm hC (⊤ : Subobject A) ⊤ = ⊥ := by
  have : ‹HasZeroObject C› = hC.hasZeroObject := Subsingleton.elim _ _; subst this; rfl

/-- An object `A` of a semi-abelian category is abelian iff `𝟙 A` cooperates with itself. -/
theorem isAbelianObj_iff_huqCooperate (hC : IsSemiAbelian C) [Regular C] (A : C) :
    IsAbelianObj hC A ↔ HuqCooperate (𝟙 A) (𝟙 A) := by
  have := hC.hasZeroObject; rw [isAbelianObj_iff, huqComm_eq_bot_iff]
  let e : ((⊤ : Subobject A) : C) ≅ A := asIso (⊤ : Subobject A).arrow
  exact ⟨fun h ↦ by simpa only [e, asIso_inv, IsIso.inv_hom_id] using
      HuqCooperate.comp_left h e.inv e.inv,
    fun h ↦ by simpa only [comp_id] using
      HuqCooperate.comp_left h (⊤ : Subobject A).arrow (⊤ : Subobject A).arrow⟩

/-- An object `A` of a semi-abelian category is `n`-nilpotent if `iterHuqComm hC ⊤ n ⊤ = ⊥`. -/
def IsNilpotentObj (hC : IsSemiAbelian C) (n : ℕ) (A : C) : Prop :=
  let _ := hC.hasZeroObject; iterHuqComm hC (⊤ : Subobject A) n ⊤ = ⊥

/-- Characterization of `CategoryTheory.IsNilpotentObj` under ambient `[HasZeroObject C]`. -/
@[grind =] lemma isNilpotentObj_iff (hC : IsSemiAbelian C) [HasZeroObject C] (n : ℕ) (A : C) :
    IsNilpotentObj hC n A ↔ iterHuqComm hC (⊤ : Subobject A) n ⊤ = ⊥ := by
  have : ‹HasZeroObject C› = hC.hasZeroObject := Subsingleton.elim _ _; subst this; rfl

/-- An object `A` is `0`-nilpotent if and only if `A` is a zero object. -/
theorem isNilpotentObj_zero_iff_isZero (hC : IsSemiAbelian C) (A : C) :
    IsNilpotentObj hC 0 A ↔ IsZero A := by
  have := hC.hasZeroObject; rw [isNilpotentObj_iff, iterHuqComm_zero]
  exact ⟨fun h ↦ (isZero_zero C).of_iso ((asIso (⊤ : Subobject A).arrow).symm ≪≫
    Subobject.isoOfEq ⊤ ⊥ h ≪≫ Subobject.botCoeIsoZero),
    fun h ↦ @Subsingleton.elim _ (Subobject.subsingleton_of_isZero h) _ _⟩

/-- An object `A` is `1`-nilpotent if and only if `A` is abelian. -/
theorem isNilpotentObj_one_iff_isAbelianObj (hC : IsSemiAbelian C) (A : C) :
    IsNilpotentObj hC 1 A ↔ IsAbelianObj hC A := by
  have := hC.hasZeroObject
  rw [isNilpotentObj_iff, isAbelianObj_iff, iterHuqComm_succ, iterHuqComm_zero,
    ← NormalSubobject.toSubobject_bot A]
  exact NormalSubobject.toSubobject.injective.eq_iff

/-- Nilpotency is upward-closed in the class bound. -/
theorem IsNilpotentObj.mono_nat (hC : IsSemiAbelian C) {m n : ℕ} {A : C}
    (hmn : m ≤ n) (hm : IsNilpotentObj hC m A) : IsNilpotentObj hC n A := by
  have := hC.hasZeroObject; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [isNilpotentObj_iff, iterHuqComm_add, (isNilpotentObj_iff hC m A).mp hm, iterHuqComm_bot]

end IteratedHuqCommutator
section AbelianObjectsInAbelianCategories
variable {D : Type u} [Category.{v} D] [Abelian D]

/-- Every object of an abelian category is an abelian object in the semi-abelian sense. -/
lemma isAbelianObj_of_abelian (A : D) : IsAbelianObj (isSemiAbelian_of_abelian D) A :=
  (isAbelianObj_iff_huqCooperate (isSemiAbelian_of_abelian D) A).mpr
    (huqCooperate_of_preadditive (𝟙 A) (𝟙 A))

end AbelianObjectsInAbelianCategories
section HuqCommutatorWitnesses

/-- Positive non-vacuity witness: `𝟙 (ModuleCat.of ℤ ℤ)` cooperates with itself. -/
lemma exists_nontrivial_huqCooperate :
    ∃ (A : ModuleCat.{0} ℤ) (_ : Nontrivial A), HuqCooperate (𝟙 A) (𝟙 A) :=
  ⟨ModuleCat.of ℤ ℤ, inferInstance, huqCooperate_of_preadditive (𝟙 _) (𝟙 _)⟩

/-- Negative non-tautology witness: on $S_3$, `𝟙 S₃` does not cooperate with itself. -/
lemma not_huqCooperate_id_perm_fin_three :
    ¬ HuqCooperate (𝟙 (GrpCat.of (Equiv.Perm (Fin 3))))
      (𝟙 (GrpCat.of (Equiv.Perm (Fin 3)))) := by
  rintro ⟨φ, h₁, h₂⟩
  let S : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 3))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let a : (S ⨯ S : GrpCat.{0}) := (Limits.prod.lift (𝟙 S) 0 : S ⟶ S ⨯ S) σ
  let b : (S ⨯ S : GrpCat.{0}) := (Limits.prod.lift 0 (𝟙 S) : S ⟶ S ⨯ S) τ
  have ha1 : (Limits.prod.fst : S ⨯ S ⟶ S) a = σ :=
    ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 S) (0 : S ⟶ S)) σ
  have ha2 : (Limits.prod.snd : S ⨯ S ⟶ S) a = 1 :=
    (ConcreteCategory.congr_hom (Limits.prod.lift_snd (𝟙 S) (0 : S ⟶ S)) σ).trans rfl
  have hb1 : (Limits.prod.fst : S ⨯ S ⟶ S) b = 1 :=
    (ConcreteCategory.congr_hom (Limits.prod.lift_fst (0 : S ⟶ S) (𝟙 S)) τ).trans rfl
  have hb2 : (Limits.prod.snd : S ⨯ S ⟶ S) b = τ :=
    ConcreteCategory.congr_hom (Limits.prod.lift_snd (0 : S ⟶ S) (𝟙 S)) τ
  have hcomm : a * b = b * a := GrpCat.elHom_inj (Limits.prod.hom_ext
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha1, hb1, mul_one, one_mul])
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha2, hb2, one_mul, mul_one]))
  have hστ : σ * τ = τ * σ := by
    have hφa : φ a = σ := ConcreteCategory.congr_hom h₁ σ
    have hφb : φ b = τ := ConcreteCategory.congr_hom h₂ τ
    calc σ * τ = φ a * φ b := by rw [hφa, hφb]
      _ = φ (a * b) := (map_mul φ.hom a b).symm
      _ = φ (b * a) := by rw [hcomm]
      _ = φ b * φ a := map_mul φ.hom b a
      _ = τ * σ := by rw [hφa, hφb]
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) hστ

/-- Positive non-vacuity witness: `ModuleCat.of ℤ ℤ` is a nontrivial abelian object. -/
lemma exists_nontrivial_isAbelianObj :
    ∃ (A : ModuleCat.{0} ℤ) (_ : Nontrivial A), IsAbelianObj (ModuleCat.isSemiAbelian ℤ) A :=
  ⟨ModuleCat.of ℤ ℤ, inferInstance, isAbelianObj_of_abelian (ModuleCat.of ℤ ℤ)⟩

/-- Negative non-tautology witness: $S_3$ is not abelian in `GrpCat.{0}`. -/
lemma not_isAbelianObj_perm_fin_three :
    ¬ IsAbelianObj GrpCat.isSemiAbelian (GrpCat.of (Equiv.Perm (Fin 3))) :=
  fun h ↦ not_huqCooperate_id_perm_fin_three
    ((isAbelianObj_iff_huqCooperate GrpCat.isSemiAbelian _).mp h)

/-- Negative non-tautology witness: the nontrivial module `ℤ` is not `0`-nilpotent. -/
lemma not_isNilpotentObj_zero_int :
    ¬ IsNilpotentObj (ModuleCat.isSemiAbelian ℤ) 0 (ModuleCat.of ℤ ℤ) :=
  fun h ↦ not_id_eq_zero_int
    (((isNilpotentObj_zero_iff_isZero (ModuleCat.isSemiAbelian ℤ) _).mp h).eq_of_src _ _)

/-- Negative non-tautology witness: $S_3$ is not `1`-nilpotent in `GrpCat.{0}`. -/
lemma not_isNilpotentObj_one_perm_fin_three :
    ¬ IsNilpotentObj GrpCat.isSemiAbelian 1 (GrpCat.of (Equiv.Perm (Fin 3))) :=
  fun h ↦ not_isAbelianObj_perm_fin_three
    ((isNilpotentObj_one_iff_isAbelianObj GrpCat.isSemiAbelian _).mp h)

end HuqCommutatorWitnesses
end CategoryTheory
