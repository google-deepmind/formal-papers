module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UnitInterval

/-!
# Triviality of Fiber Bundles over Real Intervals and Radial Ball Homeomorphisms

Map-based trivial and locally trivial topological fiber bundles (`Topology.IsTrivialFiberBundle`,
`Topology.IsLocallyTrivialFiberBundle`), gluing across locally finite closed covers and single-point
seams, global triviality over compact, open, half-open, and unbounded real intervals, and radial
homeomorphism criteria recognizing Euclidean balls, Euclidean spaces, and closed balls.

## Main declarations

* `Topology.IsTrivialFiberBundle`, `Topology.IsLocallyTrivialFiberBundle`,
  `Topology.isOpenMap_restrictPreimage`, `Topology.IsTrivialFiberBundle.restrict`,
  `Topology.IsLocallyTrivialFiberBundle.restrict`, `Topology.IsTrivialFiberBundle.congr`,
  `Topology.IsLocallyTrivialFiberBundle.congr`, `FiberBundle.isLocallyTrivialFiberBundle_proj`.
* `Topology.isTrivialFiberBundle_of_locallyFinite_closed_cover`,
  `Topology.isTrivialFiberBundle_of_closed_union_inter_singleton`,
  `Topology.isTrivialFiberBundle_Icc_pasting`, `Topology.isTrivialFiberBundle_Icc`,
  `Topology.isTrivialFiberBundle_Iic`, `Topology.isTrivialFiberBundle_Ici`,
  `Topology.isTrivialFiberBundle_real`, `Topology.isTrivialFiberBundle_Ioo`,
  `Topology.isTrivialFiberBundle_Ioi`, `Topology.isTrivialFiberBundle_Iio`,
  `Topology.isTrivialFiberBundle_Ioc`, `Topology.isTrivialFiberBundle_Ico`.
* `Topology.normedBallHomeomorphUniv`, `Topology.homeomorph_euclidean_ball_univ`,
  `Topology.homeomorph_ball_euclidean_of_punctured`, `Topology.homeomorph_euclidean_of_punctured`,
  `Topology.homeomorph_closedBall_of_compl_point`.
* `Topology.normPuncturedProj`, `Topology.isTrivialFiberBundle_normPuncturedProj`,
  `Topology.absIciProj`, `Topology.not_isLocallyTrivialFiberBundle_absIciProj`.

## References

* Alexander Lytchak, Koichi Nagano, Stephan Stadler, *CAT(0) 4-manifolds are Euclidean*,
  arXiv:2109.09438 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Metric Set

namespace Topology

private def subtypeHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (T : Set Y) (e : X ≃ₜ Y) (hST : ∀ x, x ∈ S ↔ e x ∈ T) : S ≃ₜ T where
  toFun x := ⟨e x.val, (hST x.val).mp x.property⟩
  invFun y := ⟨e.symm y.val, (hST (e.symm y.val)).mpr (by simp)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def sepSubtypeHomeomorph {X : Type*} [TopologicalSpace X] {U T : Set X} {P : X → Prop}
    (h : ∀ x, x ∈ T ↔ x ∈ U ∧ P x) : {u : U // P u.val} ≃ₜ T where
  toFun u := ⟨u.val.val, (h u.val.val).mpr ⟨u.val.property, u.property⟩⟩
  invFun x := ⟨⟨x.val, ((h x.val).mp x.property).1⟩, ((h x.val).mp x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-! ### 1. Trivial and Locally Trivial Fiber Bundles -/

section FiberBundleDef

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A map `p : E → B` is a trivial fiber bundle with model fiber `F` if there exists a
homeomorphism `e : E ≃ₜ B × F` intertwining `p` with `Prod.fst`. -/
def IsTrivialFiberBundle (p : E → B) (F : Type*) [TopologicalSpace F] : Prop :=
  ∃ e : E ≃ₜ B × F, ∀ x, (e x).1 = p x

theorem isTrivialFiberBundle_def (p : E → B) (F : Type*) [TopologicalSpace F] :
    IsTrivialFiberBundle p F = ∃ e : E ≃ₜ B × F, ∀ x, (e x).1 = p x := rfl

/-- A map `p : E → B` is a locally trivial fiber bundle with model fiber `F` if `p` is continuous
and every `b : B` has an open neighborhood `U` over which `p ⁻¹' U → U` is trivial with `F`. -/
def IsLocallyTrivialFiberBundle (p : E → B) (F : Type*) [TopologicalSpace F] : Prop :=
  Continuous p ∧ ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    IsTrivialFiberBundle (fun x : p ⁻¹' U ↦ (⟨p x.val, x.property⟩ : U)) F

theorem isLocallyTrivialFiberBundle_def (p : E → B) (F : Type*) [TopologicalSpace F] :
    IsLocallyTrivialFiberBundle p F = (Continuous p ∧ ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      IsTrivialFiberBundle (fun x : p ⁻¹' U ↦ (⟨p x.val, x.property⟩ : U)) F) := rfl

end FiberBundleDef

/-- Restricting an open map `f : X → Y` to `f ⁻¹' S → S` over any subset `S : Set Y` yields an open
map. -/
theorem isOpenMap_restrictPreimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) (S : Set Y) : IsOpenMap (S.restrictPreimage f) := by
  intro U hU
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
  have himg : S.restrictPreimage f '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (f '' V) := by
    ext ⟨y, hyS⟩
    exact ⟨fun ⟨⟨x, _⟩, hxV, hxy⟩ ↦ ⟨x, hxV, congrArg Subtype.val hxy⟩,
      fun ⟨x, hxV, hxy⟩ ↦ ⟨⟨x, show f x ∈ S from hxy ▸ hyS⟩, hxV, Subtype.ext hxy⟩⟩
  rw [himg]
  exact (hf V hV_open).preimage continuous_subtypeVal

section FiberBundleBasic

variable {E E' B B' F F' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F] [TopologicalSpace F']

@[grind =] theorem isTrivialFiberBundle_iff {p : E → B} :
    IsTrivialFiberBundle p F ↔ ∃ e : E ≃ₜ B × F, ∀ x, (e x).1 = p x := Iff.rfl

/-- Bridge identifying `Topology.IsTrivialFiberBundle` with `IsHomeomorphicTrivialFiberBundle`. -/
theorem isTrivialFiberBundle_iff_isHomeomorphicTrivialFiberBundle {p : E → B} :
    IsTrivialFiberBundle p F ↔ IsHomeomorphicTrivialFiberBundle F p := Iff.rfl

@[grind =] theorem isLocallyTrivialFiberBundle_iff {p : E → B} :
    IsLocallyTrivialFiberBundle p F ↔ Continuous p ∧ ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      IsTrivialFiberBundle (fun x : p ⁻¹' U ↦ (⟨p x.val, x.property⟩ : U)) F := Iff.rfl

@[simp] theorem isTrivialFiberBundle_fst : IsTrivialFiberBundle (Prod.fst : B × F → B) F :=
  isHomeomorphicTrivialFiberBundle_fst F

@[simp] theorem isTrivialFiberBundle_snd : IsTrivialFiberBundle (Prod.snd : F × B → B) F :=
  isHomeomorphicTrivialFiberBundle_snd F

protected theorem IsTrivialFiberBundle.continuous {p : E → B} (hp : IsTrivialFiberBundle p F) :
    Continuous p := IsHomeomorphicTrivialFiberBundle.continuous_proj hp

protected theorem IsTrivialFiberBundle.isOpenMap {p : E → B} (hp : IsTrivialFiberBundle p F) :
    IsOpenMap p := IsHomeomorphicTrivialFiberBundle.isOpenMap_proj hp

protected theorem IsTrivialFiberBundle.surjective [Nonempty F] {p : E → B}
    (hp : IsTrivialFiberBundle p F) : Surjective p :=
  IsHomeomorphicTrivialFiberBundle.surjective_proj hp

protected theorem IsTrivialFiberBundle.isQuotientMap [Nonempty F] {p : E → B}
    (hp : IsTrivialFiberBundle p F) : IsQuotientMap p :=
  IsHomeomorphicTrivialFiberBundle.isQuotientMap_proj hp

/-- Restricting a trivial fiber bundle `p : E → B` to any subset `S : Set B` is trivial. -/
protected theorem IsTrivialFiberBundle.restrict {p : E → B} (hp : IsTrivialFiberBundle p F)
    (S : Set B) : IsTrivialFiberBundle (fun x : p ⁻¹' S ↦ (⟨p x.val, x.property⟩ : S)) F := by
  obtain ⟨e, he⟩ := hp
  refine ⟨{
    toFun := fun x ↦ (⟨(e x.val).1, by rw [he x.val]; exact x.property⟩, (e x.val).2)
    invFun := fun y ↦ ⟨e.symm (y.1.val, y.2), by
      change p (e.symm (y.1.val, y.2)) ∈ S; rw [← he, e.apply_symm_apply]; exact y.1.property⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }, fun x ↦ Subtype.ext (he x.val)⟩

/-- Every trivial fiber bundle is locally trivial. -/
protected theorem IsTrivialFiberBundle.isLocallyTrivialFiberBundle {p : E → B}
    (hp : IsTrivialFiberBundle p F) : IsLocallyTrivialFiberBundle p F :=
  ⟨hp.continuous, fun _ ↦ ⟨univ, isOpen_univ, mem_univ _, hp.restrict univ⟩⟩

@[simp] theorem isLocallyTrivialFiberBundle_fst :
    IsLocallyTrivialFiberBundle (Prod.fst : B × F → B) F :=
  isTrivialFiberBundle_fst.isLocallyTrivialFiberBundle

@[simp] theorem isLocallyTrivialFiberBundle_snd :
    IsLocallyTrivialFiberBundle (Prod.snd : F × B → B) F :=
  isTrivialFiberBundle_snd.isLocallyTrivialFiberBundle

/-- Total-space, base, and fiber homeomorphism invariance for `Topology.IsTrivialFiberBundle`. -/
protected theorem IsTrivialFiberBundle.congr {p : E → B} {p' : E' → B'}
    (hp : IsTrivialFiberBundle p F) (eE : E ≃ₜ E') (eB : B ≃ₜ B') (eF : F ≃ₜ F')
    (hcomm : ∀ x, p' (eE x) = eB (p x)) : IsTrivialFiberBundle p' F' := by
  obtain ⟨e, he⟩ := hp
  refine ⟨eE.symm.trans (e.trans (Homeomorph.prodCongr eB eF)), fun y ↦ ?_⟩
  simpa [he (eE.symm y)] using (hcomm (eE.symm y)).symm

theorem IsTrivialFiberBundle.congr_iff {p : E → B} {p' : E' → B'}
    (eE : E ≃ₜ E') (eB : B ≃ₜ B') (eF : F ≃ₜ F') (hcomm : ∀ x, p' (eE x) = eB (p x)) :
    IsTrivialFiberBundle p F ↔ IsTrivialFiberBundle p' F' :=
  ⟨fun h ↦ h.congr eE eB eF hcomm, fun h ↦ h.congr eE.symm eB.symm eF.symm fun y ↦ by
    simpa using congrArg eB.symm (hcomm (eE.symm y)).symm⟩

protected theorem IsTrivialFiberBundle.comp_homeomorph {p : E → B}
    (hp : IsTrivialFiberBundle p F) (eE : E' ≃ₜ E) : IsTrivialFiberBundle (p ∘ eE) F :=
  hp.congr eE.symm (Homeomorph.refl B) (Homeomorph.refl F) fun x ↦ by simp

@[simp] theorem isTrivialFiberBundle_comp_homeomorph_iff (p : E → B) (eE : E' ≃ₜ E) :
    IsTrivialFiberBundle (p ∘ eE) F ↔ IsTrivialFiberBundle p F :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_homeomorph eE.symm,
    fun h ↦ h.comp_homeomorph eE⟩

protected theorem IsTrivialFiberBundle.homeomorph_comp {p : E → B}
    (hp : IsTrivialFiberBundle p F) (eB : B ≃ₜ B') : IsTrivialFiberBundle (eB ∘ p) F :=
  hp.congr (Homeomorph.refl E) eB (Homeomorph.refl F) fun _ ↦ rfl

@[simp] theorem isTrivialFiberBundle_homeomorph_comp_iff (p : E → B) (eB : B ≃ₜ B') :
    IsTrivialFiberBundle (eB ∘ p) F ↔ IsTrivialFiberBundle p F :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.homeomorph_comp eB.symm,
    fun h ↦ h.homeomorph_comp eB⟩

protected theorem IsTrivialFiberBundle.congr_fiber {p : E → B}
    (hp : IsTrivialFiberBundle p F) (eF : F ≃ₜ F') : IsTrivialFiberBundle p F' :=
  hp.congr (Homeomorph.refl E) (Homeomorph.refl B) eF fun _ ↦ rfl

theorem isTrivialFiberBundle_congr_fiber (p : E → B) (eF : F ≃ₜ F') :
    IsTrivialFiberBundle p F ↔ IsTrivialFiberBundle p F' :=
  ⟨fun h ↦ h.congr_fiber eF, fun h ↦ h.congr_fiber eF.symm⟩

/-- Restricting a triviality witness over `U : Set B` to any subset `T ⊆ U`. -/
protected theorem IsTrivialFiberBundle.restrict_subset {p : E → B} {T U : Set B} (hTU : T ⊆ U)
    (hU : IsTrivialFiberBundle (fun x : p ⁻¹' U ↦ (⟨p x.val, x.property⟩ : U)) F) :
    IsTrivialFiberBundle (fun x : p ⁻¹' T ↦ (⟨p x.val, x.property⟩ : T)) F :=
  (hU.restrict {u : U | u.val ∈ T}).congr
    (sepSubtypeHomeomorph (U := p ⁻¹' U) (T := p ⁻¹' T) (P := fun x ↦ p x ∈ T)
      fun _ ↦ ⟨fun h ↦ ⟨hTU h, h⟩, fun h ↦ h.2⟩)
    (sepSubtypeHomeomorph (U := U) (T := T) (P := (· ∈ T))
      fun _ ↦ ⟨fun h ↦ ⟨hTU h, h⟩, fun h ↦ h.2⟩)
    (Homeomorph.refl F) fun _ ↦ rfl

/-- Total-space, base, and fiber homeomorphism invariance for
`Topology.IsLocallyTrivialFiberBundle`. -/
protected theorem IsLocallyTrivialFiberBundle.congr {p : E → B} {p' : E' → B'}
    (hp : IsLocallyTrivialFiberBundle p F) (eE : E ≃ₜ E') (eB : B ≃ₜ B') (eF : F ≃ₜ F')
    (hcomm : ∀ x, p' (eE x) = eB (p x)) : IsLocallyTrivialFiberBundle p' F' := by
  have hp' : p' = (eB ∘ p) ∘ eE.symm := funext fun y ↦ by simpa using hcomm (eE.symm y)
  refine ⟨hp' ▸ (eB.continuous.comp hp.1).comp eE.symm.continuous, fun b' ↦ ?_⟩
  obtain ⟨U, hUo, hbU, hU⟩ := hp.2 (eB.symm b')
  refine ⟨eB.symm ⁻¹' U, hUo.preimage eB.symm.continuous, hbU, ?_⟩
  exact hU.congr
    (subtypeHomeomorph (p ⁻¹' U) (p' ⁻¹' (eB.symm ⁻¹' U)) eE fun x ↦ by
      simp [mem_preimage, hcomm x])
    (subtypeHomeomorph U (eB.symm ⁻¹' U) eB fun _ ↦ by simp)
    eF fun x ↦ Subtype.ext (hcomm x.val)

theorem IsLocallyTrivialFiberBundle.congr_iff {p : E → B} {p' : E' → B'}
    (eE : E ≃ₜ E') (eB : B ≃ₜ B') (eF : F ≃ₜ F') (hcomm : ∀ x, p' (eE x) = eB (p x)) :
    IsLocallyTrivialFiberBundle p F ↔ IsLocallyTrivialFiberBundle p' F' :=
  ⟨fun h ↦ h.congr eE eB eF hcomm, fun h ↦ h.congr eE.symm eB.symm eF.symm fun y ↦ by
    simpa using congrArg eB.symm (hcomm (eE.symm y)).symm⟩

protected theorem IsLocallyTrivialFiberBundle.comp_homeomorph {p : E → B}
    (hp : IsLocallyTrivialFiberBundle p F) (eE : E' ≃ₜ E) :
    IsLocallyTrivialFiberBundle (p ∘ eE) F :=
  hp.congr eE.symm (Homeomorph.refl B) (Homeomorph.refl F) fun x ↦ by simp

@[simp] theorem isLocallyTrivialFiberBundle_comp_homeomorph_iff (p : E → B) (eE : E' ≃ₜ E) :
    IsLocallyTrivialFiberBundle (p ∘ eE) F ↔ IsLocallyTrivialFiberBundle p F :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_homeomorph eE.symm,
    fun h ↦ h.comp_homeomorph eE⟩

protected theorem IsLocallyTrivialFiberBundle.homeomorph_comp {p : E → B}
    (hp : IsLocallyTrivialFiberBundle p F) (eB : B ≃ₜ B') :
    IsLocallyTrivialFiberBundle (eB ∘ p) F :=
  hp.congr (Homeomorph.refl E) eB (Homeomorph.refl F) fun _ ↦ rfl

@[simp] theorem isLocallyTrivialFiberBundle_homeomorph_comp_iff (p : E → B) (eB : B ≃ₜ B') :
    IsLocallyTrivialFiberBundle (eB ∘ p) F ↔ IsLocallyTrivialFiberBundle p F :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.homeomorph_comp eB.symm,
    fun h ↦ h.homeomorph_comp eB⟩

protected theorem IsLocallyTrivialFiberBundle.congr_fiber {p : E → B}
    (hp : IsLocallyTrivialFiberBundle p F) (eF : F ≃ₜ F') : IsLocallyTrivialFiberBundle p F' :=
  hp.congr (Homeomorph.refl E) (Homeomorph.refl B) eF fun _ ↦ rfl

theorem isLocallyTrivialFiberBundle_congr_fiber (p : E → B) (eF : F ≃ₜ F') :
    IsLocallyTrivialFiberBundle p F ↔ IsLocallyTrivialFiberBundle p F' :=
  ⟨fun h ↦ h.congr_fiber eF, fun h ↦ h.congr_fiber eF.symm⟩

/-- Restricting a locally trivial fiber bundle `p : E → B` to any subset `S : Set B`. -/
protected theorem IsLocallyTrivialFiberBundle.restrict {p : E → B}
    (hp : IsLocallyTrivialFiberBundle p F) (S : Set B) :
    IsLocallyTrivialFiberBundle (fun x : p ⁻¹' S ↦ (⟨p x.val, x.property⟩ : S)) F := by
  refine ⟨(hp.1.comp continuous_subtypeVal).subtype_mk fun x ↦ x.property, fun b ↦ ?_⟩
  obtain ⟨U, hUo, hbU, hU⟩ := hp.2 b.val
  refine ⟨Subtype.val ⁻¹' U, hUo.preimage continuous_subtypeVal, hbU, ?_⟩
  exact (hU.restrict_subset (inter_subset_right (s := S))).congr
    (sepSubtypeHomeomorph (U := p ⁻¹' S) (T := p ⁻¹' (S ∩ U)) (P := fun x ↦ p x ∈ U)
      fun _ ↦ Iff.rfl).symm
    (sepSubtypeHomeomorph (U := S) (T := S ∩ U) (P := (· ∈ U)) fun _ ↦ Iff.rfl).symm
    (Homeomorph.refl F) fun _ ↦ rfl

end FiberBundleBasic

/-! ### 2. Pasting Lemma and Triviality over Real Intervals -/

private def fiberTransitionFun {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] {p : E → B} {A₁ A₂ : Set B} {b₀ : B}
    (hb₁ : b₀ ∈ A₁) (hb₂ : b₀ ∈ A₂) (e₁ : p ⁻¹' A₁ ≃ₜ A₁ × F)
    (e₂ : p ⁻¹' A₂ ≃ₜ A₂ × F) (he₂ : ∀ x, (e₂ x).1.val = p x.val) (f : F) : F :=
  (e₁ ⟨(e₂.symm (⟨b₀, hb₂⟩, f)).val, by
    change p (e₂.symm (⟨b₀, hb₂⟩, f)).val ∈ A₁; rw [← he₂, e₂.apply_symm_apply]; exact hb₁⟩).2

private lemma fiberTransitionFun_apply_snd {E B F : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace F] {p : E → B} {A₁ A₂ : Set B} {b₀ : B}
    (hb₁ : b₀ ∈ A₁) (hb₂ : b₀ ∈ A₂) (e₁ : p ⁻¹' A₁ ≃ₜ A₁ × F)
    (e₂ : p ⁻¹' A₂ ≃ₜ A₂ × F) (he₂ : ∀ x, (e₂ x).1.val = p x.val)
    {x : E} (hx : p x = b₀) (hx₁ : p x ∈ A₁) (hx₂ : p x ∈ A₂) :
    fiberTransitionFun hb₁ hb₂ e₁ e₂ he₂ (e₂ ⟨x, hx₂⟩).2 = (e₁ ⟨x, hx₁⟩).2 := by
  have he₂_eq : e₂ ⟨x, hx₂⟩ = (⟨b₀, hb₂⟩, (e₂ ⟨x, hx₂⟩).2) :=
    Prod.ext (Subtype.ext ((he₂ ⟨x, hx₂⟩).trans hx)) rfl
  have hsymm : e₂.symm (⟨b₀, hb₂⟩, (e₂ ⟨x, hx₂⟩).2) = ⟨x, hx₂⟩ := by
    rw [← he₂_eq, e₂.symm_apply_apply]
  have hval : (e₂.symm (⟨b₀, hb₂⟩, (e₂ ⟨x, hx₂⟩).2)).val = x := congrArg Subtype.val hsymm
  exact congrArg (fun z : p ⁻¹' A₁ ↦ (e₁ z).2) (Subtype.ext hval)

private lemma fiberTransitionFun_cancel {E B F : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace F] {p : E → B} {A₁ A₂ : Set B} {b₀ : B}
    (hb₁ : b₀ ∈ A₁) (hb₂ : b₀ ∈ A₂)
    (e₁ : p ⁻¹' A₁ ≃ₜ A₁ × F) (he₁ : ∀ x, (e₁ x).1.val = p x.val)
    (e₂ : p ⁻¹' A₂ ≃ₜ A₂ × F) (he₂ : ∀ x, (e₂ x).1.val = p x.val) (f : F) :
    fiberTransitionFun hb₂ hb₁ e₂ e₁ he₁ (fiberTransitionFun hb₁ hb₂ e₁ e₂ he₂ f) = f := by
  let z₂ : p ⁻¹' A₂ := e₂.symm (⟨b₀, hb₂⟩, f)
  have hz₂_p : p z₂.val = b₀ := (he₂ z₂).symm.trans (by simp [z₂])
  have hz₁ : p z₂.val ∈ A₁ := by rw [hz₂_p]; exact hb₁
  exact (fiberTransitionFun_apply_snd hb₂ hb₁ e₂ e₁ he₁ hz₂_p z₂.property hz₁).trans (by simp [z₂])

private def fiberTransitionHomeomorph {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] {p : E → B} {A₁ A₂ : Set B} {b₀ : B}
    (hb₁ : b₀ ∈ A₁) (hb₂ : b₀ ∈ A₂)
    (e₁ : p ⁻¹' A₁ ≃ₜ A₁ × F) (he₁ : ∀ x, (e₁ x).1.val = p x.val)
    (e₂ : p ⁻¹' A₂ ≃ₜ A₂ × F) (he₂ : ∀ x, (e₂ x).1.val = p x.val) : F ≃ₜ F where
  toFun := fiberTransitionFun hb₁ hb₂ e₁ e₂ he₂
  invFun := fiberTransitionFun hb₂ hb₁ e₂ e₁ he₁
  left_inv := fiberTransitionFun_cancel hb₁ hb₂ e₁ he₁ e₂ he₂
  right_inv := fiberTransitionFun_cancel hb₂ hb₁ e₂ he₂ e₁ he₁
  continuous_toFun := by unfold fiberTransitionFun; fun_prop
  continuous_invFun := by unfold fiberTransitionFun; fun_prop

private def homeomorphIoiReal (a : ℝ) : Ioi a ≃ₜ ℝ where
  toFun t := Real.log (t.val - a)
  invFun y := ⟨Real.exp y + a, mem_Ioi.mpr (by linarith [Real.exp_pos y])⟩
  left_inv t := Subtype.ext <| by
    dsimp only; rw [Real.exp_log (sub_pos.mpr (mem_Ioi.mp t.property)), sub_add_cancel]
  right_inv y := by dsimp only; rw [add_sub_cancel_right, Real.log_exp]
  continuous_toFun := Continuous.log (continuous_subtypeVal.sub continuous_const)
    fun t ↦ (sub_pos.mpr (mem_Ioi.mp t.property)).ne'
  continuous_invFun := by fun_prop

private def homeomorphIooIoi {a b : ℝ} (hab : a < b) : Ioo a b ≃ₜ Ioi (0 : ℝ) where
  toFun t := ⟨(b - a) / (b - t.val) - 1, mem_Ioi.mpr <| sub_pos.mpr <|
    (one_lt_div (sub_pos.mpr (mem_Ioo.mp t.property).2)).mpr (by linarith
      [(mem_Ioo.mp t.property).1])⟩
  invFun y := ⟨b - (b - a) / (1 + y.val), by
    have hy := mem_Ioi.mp y.property; have h1 : 0 < 1 + y.val := by linarith
    refine mem_Ioo.mpr ⟨?_, sub_lt_self b (div_pos (sub_pos.mpr hab) h1)⟩
    rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ h1]; nlinarith⟩
  left_inv t := Subtype.ext <| by
    dsimp only; have hb : b - t.val ≠ 0 := (sub_pos.mpr (mem_Ioo.mp t.property).2).ne'
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [hb, hba]; ring
  right_inv y := Subtype.ext <| by
    dsimp only; have h1 : (1 : ℝ) + y.val ≠ 0 := by linarith [mem_Ioi.mp y.property]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [h1, hba]; ring
  continuous_toFun := by fun_prop (disch := intro t; linarith [(mem_Ioo.mp t.property).2])
  continuous_invFun := by fun_prop (disch := intro y; linarith [mem_Ioi.mp y.property])

private def homeomorphIocIic {a b : ℝ} (hab : a < b) : Ioc a b ≃ₜ Iic (0 : ℝ) where
  toFun t := ⟨1 - (b - a) / (t.val - a), mem_Iic.mpr <| sub_nonpos.mpr <|
    (one_le_div (sub_pos.mpr (mem_Ioc.mp t.property).1)).mpr (by linarith
      [(mem_Ioc.mp t.property).2])⟩
  invFun y := ⟨a + (b - a) / (1 - y.val), by
    have hy := mem_Iic.mp y.property; have h1 : 0 < 1 - y.val := by linarith
    refine mem_Ioc.mpr ⟨lt_add_of_pos_right a (div_pos (sub_pos.mpr hab) h1), ?_⟩
    rw [← le_sub_iff_add_le', div_le_iff₀ h1]; nlinarith⟩
  left_inv t := Subtype.ext <| by
    dsimp only; have ha : t.val - a ≠ 0 := (sub_pos.mpr (mem_Ioc.mp t.property).1).ne'
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [ha, hba]; ring
  right_inv y := Subtype.ext <| by
    dsimp only; have h1 : (1 : ℝ) - y.val ≠ 0 := by linarith [mem_Iic.mp y.property]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [h1, hba]; ring
  continuous_toFun := by fun_prop (disch := intro t; linarith [(mem_Ioc.mp t.property).1])
  continuous_invFun := by fun_prop (disch := intro y; linarith [mem_Iic.mp y.property])

section GluingAndIntervals

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

/-- Gluing compatible piece trivializations across a locally finite closed cover of `B`. -/
theorem isTrivialFiberBundle_of_locallyFinite_closed_cover {ι : Type*} {p : E → B}
    (hp : Continuous p) {A : ι → Set B} (hLF : LocallyFinite A) (hA : ∀ i, IsClosed (A i))
    (hcov : ⋃ i, A i = univ) (e : ∀ i, p ⁻¹' A i ≃ₜ A i × F)
    (he_proj : ∀ i (x : p ⁻¹' A i), (e i x).1.val = p x.val)
    (he_compat : ∀ i j (x : E) (hi : p x ∈ A i) (hj : p x ∈ A j),
      (e i ⟨x, hi⟩).2 = (e j ⟨x, hj⟩).2) :
    IsTrivialFiberBundle p F := by
  let EA : ι → Set E := fun i ↦ p ⁻¹' A i
  have hEA_cov : ⋃ i, EA i = univ := by rw [← preimage_iUnion, hcov, preimage_univ]
  let PA : ι → Set (B × F) := fun i ↦ Prod.fst ⁻¹' A i
  have hPA_cov : ⋃ i, PA i = univ := by rw [← preimage_iUnion, hcov, preimage_univ]
  let φ : ∀ i, EA i → B × F := fun i x ↦ (p x.val, (e i x).2)
  have hφ_compat : ∀ i j (x : E) (hi : x ∈ EA i) (hj : x ∈ EA j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩ :=
    fun i j x hi hj ↦ Prod.ext rfl (he_compat i j x hi hj)
  have hΦ_cont : Continuous (Set.liftCover EA φ hφ_compat hEA_cov) := by
    refine (hLF.preimage_continuous hp).continuous hEA_cov (fun i ↦ (hA i).preimage hp) fun i ↦ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have h_eq : (EA i).domRestrict (Set.liftCover EA φ hφ_compat hEA_cov) = φ i :=
      funext fun x ↦ Set.liftCover_coe (hS := hEA_cov) x
    rw [h_eq]; dsimp only [φ]; fun_prop
  let ψ : ∀ i, PA i → E := fun i y ↦ ((e i).symm (⟨y.val.1, y.property⟩, y.val.2)).val
  have hψ_compat : ∀ i j (y : B × F) (hi : y ∈ PA i) (hj : y ∈ PA j),
      ψ i ⟨y, hi⟩ = ψ j ⟨y, hj⟩ := by
    intro i j y hi hj
    let z : p ⁻¹' A i := (e i).symm (⟨y.1, hi⟩, y.2)
    have hz_p : p z.val = y.1 := (he_proj i z).symm.trans (by simp [z])
    have hz_j : z.val ∈ p ⁻¹' A j := by change p z.val ∈ A j; rw [hz_p]; exact hj
    have hej : e j ⟨z.val, hz_j⟩ = (⟨y.1, hj⟩, y.2) :=
      Prod.ext (Subtype.ext ((he_proj j ⟨z.val, hz_j⟩).trans hz_p))
        ((he_compat j i z.val hz_j z.property).trans (by simp [z]))
    exact congrArg Subtype.val (((e j).symm_apply_eq.mpr hej.symm).symm)
  have hΨ_cont : Continuous (Set.liftCover PA ψ hψ_compat hPA_cov) := by
    refine (hLF.preimage_continuous continuous_fst).continuous hPA_cov
      (fun i ↦ (hA i).preimage continuous_fst) fun i ↦ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have h_eq : (PA i).domRestrict (Set.liftCover PA ψ hψ_compat hPA_cov) = ψ i :=
      funext fun y ↦ Set.liftCover_coe (hS := hPA_cov) y
    rw [h_eq]; dsimp only [ψ]; fun_prop
  refine ⟨{
    toFun := Set.liftCover EA φ hφ_compat hEA_cov
    invFun := Set.liftCover PA ψ hψ_compat hPA_cov
    left_inv := fun x ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hEA_cov ▸ mem_univ x)
      have hΦx := Set.liftCover_of_mem (f := φ) (hf := hφ_compat) (hS := hEA_cov) hi
      have hmem : Set.liftCover EA φ hφ_compat hEA_cov x ∈ PA i := by
        change (Set.liftCover EA φ hφ_compat hEA_cov x).1 ∈ A i; rw [hΦx]; exact hi
      rw [Set.liftCover_of_mem (hS := hPA_cov) hmem]; simp only [ψ, hΦx]
      have hpair : (⟨p x, hi⟩, (e i ⟨x, hi⟩).2) = e i ⟨x, hi⟩ :=
        Prod.ext (Subtype.ext (he_proj i ⟨x, hi⟩).symm) rfl
      rw [hpair, (e i).symm_apply_apply]
    right_inv := fun y ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hPA_cov ▸ mem_univ y)
      let z : p ⁻¹' A i := (e i).symm (⟨y.1, hi⟩, y.2)
      have hΨy : Set.liftCover PA ψ hψ_compat hPA_cov y = z.val :=
        Set.liftCover_of_mem (hS := hPA_cov) hi
      have hz_p : p z.val = y.1 := (he_proj i z).symm.trans (by simp [z])
      have hmem : Set.liftCover PA ψ hψ_compat hPA_cov y ∈ EA i := by
        change p (Set.liftCover PA ψ hψ_compat hPA_cov y) ∈ A i; rw [hΨy, hz_p]; exact hi
      rw [Set.liftCover_of_mem (hS := hEA_cov) hmem]
      have hsub : (⟨Set.liftCover PA ψ hψ_compat hPA_cov y, hmem⟩ : EA i) = z := Subtype.ext hΨy
      exact Prod.ext (by dsimp only [φ]; rw [hΨy, hz_p]) (by dsimp only [φ]; rw [hsub]; simp [z])
    continuous_toFun := hΦ_cont
    continuous_invFun := hΨ_cont
  }, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hEA_cov ▸ mem_univ x)
  change (Set.liftCover EA φ hφ_compat hEA_cov x).1 = p x
  rw [Set.liftCover_of_mem (hS := hEA_cov) hi]

/-- **Single-point seam pasting**: if `B = A₁ ∪ A₂` is covered by two closed sets intersecting in
`{b₀}`, triviality of `p` over `A₁` and `A₂` implies global triviality over `B`. -/
theorem isTrivialFiberBundle_of_closed_union_inter_singleton {p : E → B} (hp : Continuous p)
    {A₁ A₂ : Set B} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hcov : A₁ ∪ A₂ = univ)
    {b₀ : B} (hb₁ : b₀ ∈ A₁) (hb₂ : b₀ ∈ A₂) (hinter : ∀ b, b ∈ A₁ → b ∈ A₂ → b = b₀)
    (htriv₁ : IsTrivialFiberBundle (fun x : p ⁻¹' A₁ ↦ (⟨p x.val, x.property⟩ : A₁)) F)
    (htriv₂ : IsTrivialFiberBundle (fun x : p ⁻¹' A₂ ↦ (⟨p x.val, x.property⟩ : A₂)) F) :
    IsTrivialFiberBundle p F := by
  obtain ⟨e₁, he₁⟩ := htriv₁; obtain ⟨e₂, he₂⟩ := htriv₂
  have he₁' : ∀ x : p ⁻¹' A₁, (e₁ x).1.val = p x.val := fun x ↦ congrArg Subtype.val (he₁ x)
  have he₂' : ∀ x : p ⁻¹' A₂, (e₂ x).1.val = p x.val := fun x ↦ congrArg Subtype.val (he₂ x)
  let e₂' := e₂.trans (Homeomorph.prodCongr (Homeomorph.refl A₂)
    (fiberTransitionHomeomorph hb₁ hb₂ e₁ he₁' e₂ he₂'))
  let A : Bool → Set B := fun i ↦ if i then A₂ else A₁
  have hA_cov : ⋃ i, A i = univ := eq_univ_of_forall fun b ↦
    (eq_univ_iff_forall.mp hcov b).elim (fun hb ↦ mem_iUnion.mpr ⟨false, hb⟩)
      (fun hb ↦ mem_iUnion.mpr ⟨true, hb⟩)
  refine isTrivialFiberBundle_of_locallyFinite_closed_cover hp (locallyFinite_of_finite A)
    (fun i ↦ by cases i <;> assumption) hA_cov (fun i ↦ by cases i; exacts [e₁, e₂'])
    (fun i x ↦ by cases i; exacts [he₁' x, he₂' x]) (fun i j x hi hj ↦ ?_)
  cases i <;> cases j
  · rfl
  · exact (fiberTransitionFun_apply_snd hb₁ hb₂ e₁ e₂ he₂' (hinter (p x) hi hj) hi hj).symm
  · exact fiberTransitionFun_apply_snd hb₁ hb₂ e₁ e₂ he₂' (hinter (p x) hj hi) hj hi
  · rfl

private theorem isTrivialFiberBundle_restrict_union_inter_singleton {p : E → B}
    (hp : Continuous p) {A₁ A₂ : Set B} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    {b₀ : B} (hb₁ : b₀ ∈ A₁) (hb₂ : b₀ ∈ A₂) (hinter : ∀ b, b ∈ A₁ → b ∈ A₂ → b = b₀)
    (htriv₁ : IsTrivialFiberBundle (fun x : p ⁻¹' A₁ ↦ (⟨p x.val, x.property⟩ : A₁)) F)
    (htriv₂ : IsTrivialFiberBundle (fun x : p ⁻¹' A₂ ↦ (⟨p x.val, x.property⟩ : A₂)) F) :
    IsTrivialFiberBundle
      (fun x : p ⁻¹' (A₁ ∪ A₂) ↦ (⟨p x.val, x.property⟩ : (A₁ ∪ A₂ : Set B))) F := by
  let U : Set B := A₁ ∪ A₂
  let pU : p ⁻¹' U → U := fun x ↦ ⟨p x.val, x.property⟩
  have lift {T : Set B} (hTU : T ⊆ U)
      (ht : IsTrivialFiberBundle (fun x : p ⁻¹' T ↦ (⟨p x.val, x.property⟩ : T)) F) :
      IsTrivialFiberBundle
        (fun x : pU ⁻¹' (Subtype.val ⁻¹' T) ↦ (⟨pU x.val, x.property⟩ : Subtype.val ⁻¹' T)) F :=
    ht.congr
      (sepSubtypeHomeomorph (U := p ⁻¹' U) (T := p ⁻¹' T) (P := fun x ↦ p x ∈ T)
        fun _ ↦ ⟨fun h ↦ ⟨hTU h, h⟩, fun h ↦ h.2⟩).symm
      (sepSubtypeHomeomorph (U := U) (T := T) (P := (· ∈ T))
        fun _ ↦ ⟨fun h ↦ ⟨hTU h, h⟩, fun h ↦ h.2⟩).symm
      (Homeomorph.refl F) fun _ ↦ rfl
  exact isTrivialFiberBundle_of_closed_union_inter_singleton
    ((hp.comp continuous_subtypeVal).subtype_mk fun x ↦ x.property)
    (hA₁.preimage continuous_subtypeVal) (hA₂.preimage continuous_subtypeVal)
    (eq_univ_of_forall fun u ↦ u.property) (b₀ := ⟨b₀, Or.inl hb₁⟩) hb₁ hb₂
    (fun u hu₁ hu₂ ↦ Subtype.ext (hinter u.val hu₁ hu₂))
    (lift subset_union_left htriv₁) (lift subset_union_right htriv₂)

/-- **Interval subdivision pasting**: for `a ≤ b` and `b ≤ c`, if `p : E → Icc a c` is continuous
and trivial over `[a, b]` and `[b, c]`, then `p` is trivial over `[a, c]`. -/
theorem isTrivialFiberBundle_Icc_pasting {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {p : E → Icc a c} (hp : Continuous p)
    (h_left : IsTrivialFiberBundle
      (fun x : {x : E // (p x).val ≤ b} ↦
        (⟨(p x.val).val, (mem_Icc.mp (p x.val).property).1, x.property⟩ : Icc a b)) F)
    (h_right : IsTrivialFiberBundle
      (fun x : {x : E // b ≤ (p x).val} ↦
        (⟨(p x.val).val, x.property, (mem_Icc.mp (p x.val).property).2⟩ : Icc b c)) F) :
    IsTrivialFiberBundle p F := by
  let eLeft : Icc a b ≃ₜ ({t : Icc a c | t.val ≤ b} : Set (Icc a c)) :=
    (sepSubtypeHomeomorph (U := Icc a c) (T := Icc a b) (P := (· ≤ b)) fun _ ↦ by
      simp only [mem_Icc]; exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hbc⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩).symm
  let eRight : Icc b c ≃ₜ ({t : Icc a c | b ≤ t.val} : Set (Icc a c)) :=
    (sepSubtypeHomeomorph (U := Icc a c) (T := Icc b c) (P := (b ≤ ·)) fun _ ↦ by
      simp only [mem_Icc]; exact ⟨fun h ↦ ⟨⟨hab.trans h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩).symm
  exact isTrivialFiberBundle_of_closed_union_inter_singleton hp
    (isClosed_le continuous_subtypeVal continuous_const)
    (isClosed_le continuous_const continuous_subtypeVal)
    (eq_univ_of_forall fun t ↦ le_total t.val b)
    (b₀ := ⟨b, mem_Icc.mpr ⟨hab, hbc⟩⟩) (show b ≤ b from le_rfl) (show b ≤ b from le_rfl)
    (fun _ ht₁ ht₂ ↦ Subtype.ext (le_antisymm ht₁ ht₂))
    (h_left.congr (Homeomorph.refl _) eLeft (Homeomorph.refl F) fun _ ↦ rfl)
    (h_right.congr (Homeomorph.refl _) eRight (Homeomorph.refl F) fun _ ↦ rfl)

/-- Every locally trivial fiber bundle over `Icc a b` (`a ≤ b`) is globally trivial. -/
theorem isTrivialFiberBundle_Icc {a b : ℝ} (hab : a ≤ b) {p : E → Icc a b}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F := by
  choose U hU_open hmem_U hU_triv using hp.2
  obtain ⟨t, ht0_val, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    hU_open (fun s _ ↦ mem_iUnion.mpr ⟨s, hmem_U s⟩)
  have hstep : ∀ n, IsTrivialFiberBundle
      (fun x : p ⁻¹' Icc (t n) (t (n + 1)) ↦ (⟨p x.val, x.property⟩ : Icc (t n) (t (n + 1)))) F :=
    fun n ↦ let ⟨s, hs⟩ := hsub n; (hU_triv s).restrict_subset hs
  have hind : ∀ k, IsTrivialFiberBundle
      (fun x : p ⁻¹' Icc (t 0) (t k) ↦ (⟨p x.val, x.property⟩ : Icc (t 0) (t k))) F := by
    intro k; induction k with
    | zero => exact (hstep 0).restrict_subset (Icc_subset_Icc_right (hmono (Nat.zero_le 1)))
    | succ k ih =>
      have h0k := hmono (Nat.zero_le k); have hkk := hmono (Nat.le_succ k)
      have hunion := Icc_union_Icc_eq_Icc h0k hkk
      exact (isTrivialFiberBundle_restrict_union_inter_singleton hp.1 isClosed_Icc isClosed_Icc
        ⟨h0k, le_rfl⟩ ⟨le_rfl, hkk⟩ (fun _ hv₁ hv₂ ↦ le_antisymm hv₁.2 hv₂.1)
        ih (hstep k)).congr
        (Homeomorph.setCongr (congrArg (p ⁻¹' ·) hunion)) (Homeomorph.setCongr hunion)
        (Homeomorph.refl F) fun _ ↦ rfl
  have huniv : Icc (t 0) (t m) = (univ : Set (Icc a b)) := eq_univ_of_forall fun s ↦
    ⟨Subtype.coe_le_coe.mp (ht0_val.symm ▸ s.property.1),
      Subtype.coe_le_coe.mp ((hm m le_rfl).symm ▸ s.property.2)⟩
  exact (hind m).congr
    ((Homeomorph.setCongr (congrArg (p ⁻¹' ·) huniv)).trans (Homeomorph.Set.univ E))
    ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ (Icc a b)))
    (Homeomorph.refl F) fun _ ↦ rfl

private theorem isTrivialFiberBundle_Iic_zero {p : E → Iic (0 : ℝ)}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F := by
  let A : ℕ → Set (Iic (0 : ℝ)) := fun n ↦ {t | -((n : ℝ) + 1) ≤ t.val ∧ t.val ≤ -(n : ℝ)}
  have hA_cl : ∀ n, IsClosed (A n) := fun n ↦
    (isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const)
  have hA_cov : ⋃ n, A n = univ := eq_univ_of_forall fun t ↦ mem_iUnion.mpr
    ⟨⌊-t.val⌋₊, by linarith [(Nat.lt_floor_add_one (-t.val)).le],
      by linarith [Nat.floor_le (neg_nonneg.mpr (mem_Iic.mp t.property))]⟩
  have hA_lf : LocallyFinite A := fun t ↦
    ⟨{s : Iic (0 : ℝ) | t.val - 1 < s.val},
      (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds (sub_one_lt t.val),
      (Finset.finite_toSet (Finset.range (⌊1 - t.val⌋₊ + 1))).subset fun n ⟨s, hsA, hsW⟩ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor (by linarith [hsA.2, show t.val - 1 < s.val from hsW])))⟩
  have hAn_triv : ∀ n, IsTrivialFiberBundle (fun x : p ⁻¹' A n ↦ (⟨p x.val,
    x.property⟩ : A n)) F := by
    intro n
    have hn_nonpos : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    let eAn : A n ≃ₜ Icc (-((n : ℝ) + 1)) (-(n : ℝ)) :=
      sepSubtypeHomeomorph (U := Iic (0 : ℝ)) (T := Icc (-((n : ℝ) + 1)) (-(n : ℝ)))
        (P := fun r ↦ -((n : ℝ) + 1) ≤ r ∧ r ≤ -(n : ℝ)) fun _ ↦
        ⟨fun h ↦ ⟨mem_Iic.mpr ((mem_Icc.mp h).2.trans hn_nonpos), mem_Icc.mp h⟩,
          fun h ↦ mem_Icc.mpr h.2⟩
    exact (isTrivialFiberBundle_Icc (by linarith) ((hp.restrict (A n)).homeomorph_comp eAn)).congr
      (Homeomorph.refl _) eAn.symm (Homeomorph.refl F) fun x ↦ by simp
  let e₀ : ∀ n, p ⁻¹' A n ≃ₜ A n × F := fun n ↦ (hAn_triv n).choose
  have he₀ : ∀ n (x : p ⁻¹' A n), (e₀ n x).1.val = p x.val :=
    fun n x ↦ congrArg Subtype.val ((hAn_triv n).choose_spec x)
  let j : ℕ → Iic (0 : ℝ) := fun n ↦
    ⟨-((n : ℝ) + 1), mem_Iic.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hj_l : ∀ n, j n ∈ A n := fun _ ↦ ⟨le_rfl, by linarith⟩
  have hj_r : ∀ n, j n ∈ A (n + 1) := fun _ ↦ ⟨by push_cast; linarith, by push_cast; linarith⟩
  let τ : ℕ → (F ≃ₜ F) := fun n ↦
    fiberTransitionHomeomorph (hj_l n) (hj_r n) (e₀ n) (he₀ n) (e₀ (n + 1)) (he₀ (n + 1))
  let φ : ℕ → (F ≃ₜ F) := fun n ↦ Nat.rec (Homeomorph.refl F) (fun k ih ↦ (τ k).trans ih) n
  let e : ∀ n, p ⁻¹' A n ≃ₜ A n × F := fun n ↦
    (e₀ n).trans (Homeomorph.prodCongr (Homeomorph.refl (A n)) (φ n))
  have h_adj : ∀ n (x : E) (hi : p x ∈ A n) (hj : p x ∈ A (n + 1)),
      (e n ⟨x, hi⟩).2 = (e (n + 1) ⟨x, hj⟩).2 := by
    intro n x hi hj
    have hj_hi : (p x).val ≤ -((n : ℝ) + 1) := by have h2 := hj.2; push_cast at h2; exact h2
    have hτ := fiberTransitionFun_apply_snd (hj_l n) (hj_r n)
      (e₀ n) (e₀ (n + 1)) (he₀ (n + 1)) (Subtype.ext (le_antisymm hj_hi hi.1)) hi hj
    change φ n (e₀ n ⟨x, hi⟩).2 = φ n (τ n (e₀ (n + 1) ⟨x, hj⟩).2); rw [← hτ]; rfl
  refine isTrivialFiberBundle_of_locallyFinite_closed_cover hp.1 hA_lf hA_cl hA_cov e
    (fun n x ↦ he₀ n x) (fun m k x hm hk ↦ ?_)
  rcases lt_trichotomy m k with hmk | rfl | hkm
  · have hle : k ≤ m + 1 := by exact_mod_cast (by linarith [hm.1, hk.2] : (k : ℝ) ≤ m + 1)
    obtain rfl : k = m + 1 := by omega
    exact h_adj m x hm hk
  · rfl
  · have hle : m ≤ k + 1 := by exact_mod_cast (by linarith [hk.1, hm.2] : (m : ℝ) ≤ k + 1)
    obtain rfl : m = k + 1 := by omega
    exact (h_adj k x hk hm).symm

/-- Every locally trivial fiber bundle over `Iic a` is globally trivial. -/
theorem isTrivialFiberBundle_Iic {a : ℝ} {p : E → Iic a}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F := by
  let eShift := subtypeHomeomorph (Iic a) (Iic (0 : ℝ)) (Homeomorph.addRight (-a))
    fun x ↦ by simp [mem_Iic]
  exact (isTrivialFiberBundle_Iic_zero (hp.homeomorph_comp eShift)).congr
    (Homeomorph.refl E) eShift.symm (Homeomorph.refl F) fun x ↦ by simp

/-- Every locally trivial fiber bundle over `Ici a` is globally trivial. -/
theorem isTrivialFiberBundle_Ici {a : ℝ} {p : E → Ici a}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F := by
  let eNeg := subtypeHomeomorph (Ici a) (Iic (-a)) (Homeomorph.neg ℝ)
    fun x ↦ by simp [mem_Ici, mem_Iic]
  exact (isTrivialFiberBundle_Iic (hp.homeomorph_comp eNeg)).congr
    (Homeomorph.refl E) eNeg.symm (Homeomorph.refl F) fun x ↦ by simp

/-- Every locally trivial fiber bundle over `ℝ` is globally trivial. -/
theorem isTrivialFiberBundle_real {p : E → ℝ} (hp : IsLocallyTrivialFiberBundle p F) :
    IsTrivialFiberBundle p F :=
  isTrivialFiberBundle_of_closed_union_inter_singleton hp.1 isClosed_Iic isClosed_Ici
    Iic_union_Ici (mem_Iic.mpr le_rfl) (mem_Ici.mpr le_rfl)
    (fun _ hb₁ hb₂ ↦ le_antisymm (mem_Iic.mp hb₁) (mem_Ici.mp hb₂))
    (isTrivialFiberBundle_Iic (hp.restrict (Iic 0)))
    (isTrivialFiberBundle_Ici (hp.restrict (Ici 0)))

/-- Every locally trivial fiber bundle over `Ioi a` is globally trivial. -/
theorem isTrivialFiberBundle_Ioi {a : ℝ} {p : E → Ioi a}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F :=
  (isTrivialFiberBundle_real (hp.homeomorph_comp (homeomorphIoiReal a))).congr
    (Homeomorph.refl E) (homeomorphIoiReal a).symm (Homeomorph.refl F) fun x ↦ by simp

/-- Every locally trivial fiber bundle over `Iio a` is globally trivial. -/
theorem isTrivialFiberBundle_Iio {a : ℝ} {p : E → Iio a}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F := by
  let eNeg := subtypeHomeomorph (Iio a) (Ioi (-a)) (Homeomorph.neg ℝ)
    fun x ↦ by simp [mem_Iio, mem_Ioi]
  exact (isTrivialFiberBundle_Ioi (hp.homeomorph_comp eNeg)).congr
    (Homeomorph.refl E) eNeg.symm (Homeomorph.refl F) fun x ↦ by simp

/-- Every locally trivial fiber bundle over `Ioo a b` (`a < b`) is globally trivial. -/
theorem isTrivialFiberBundle_Ioo {a b : ℝ} (hab : a < b) {p : E → Ioo a b}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F :=
  (isTrivialFiberBundle_Ioi (hp.homeomorph_comp (homeomorphIooIoi hab))).congr
    (Homeomorph.refl E) (homeomorphIooIoi hab).symm (Homeomorph.refl F) fun x ↦ by simp

/-- Every locally trivial fiber bundle over `Ioc a b` (`a < b`) is globally trivial. -/
theorem isTrivialFiberBundle_Ioc {a b : ℝ} (hab : a < b) {p : E → Ioc a b}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F :=
  (isTrivialFiberBundle_Iic (hp.homeomorph_comp (homeomorphIocIic hab))).congr
    (Homeomorph.refl E) (homeomorphIocIic hab).symm (Homeomorph.refl F) fun x ↦ by simp

/-- Every locally trivial fiber bundle over `Ico a b` (`a < b`) is globally trivial. -/
theorem isTrivialFiberBundle_Ico {a b : ℝ} (hab : a < b) {p : E → Ico a b}
    (hp : IsLocallyTrivialFiberBundle p F) : IsTrivialFiberBundle p F := by
  let eNeg := subtypeHomeomorph (Ico a b) (Ioc (-b) (-a)) (Homeomorph.neg ℝ)
    fun x ↦ by simp [mem_Ico, mem_Ioc, and_comm]
  exact (isTrivialFiberBundle_Ioc (neg_lt_neg hab) (hp.homeomorph_comp eNeg)).congr
    (Homeomorph.refl E) eNeg.symm (Homeomorph.refl F) fun x ↦ by simp

end GluingAndIntervals

/-! ### 3. Radial Punctured-Ball and Closed-Ball Homeomorphisms -/

private lemma unitNormalize_mem_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private def polarSubHomeomorph {n : ℕ} {I_set : Set ℝ} (hI_pos : ∀ t ∈ I_set, 0 < t) :
    {v : {v : EuclideanSpace ℝ (Fin n) | v = 0 ∨ ‖v‖ ∈ I_set} // v.val ≠ 0} ≃ₜ
      I_set × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := (⟨‖x.val.val‖, x.val.property.resolve_left x.property⟩, ⟨‖x.val.val‖⁻¹ • x.val.val,
    unitNormalize_mem_sphere x.property⟩)
  invFun p := ⟨⟨p.1.val • p.2.val, Or.inr <| by
    rw [norm_smul, Real.norm_of_nonneg (hI_pos _ p.1.property).le, norm_eq_of_mem_sphere p.2,
      mul_one]
    exact p.1.property⟩, fun h0 ↦ by
    dsimp only at h0
    have hn : ‖p.1.val • p.2.val‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (hI_pos _ p.1.property).le, norm_eq_of_mem_sphere p.2,
      mul_one] at hn
    linarith [hI_pos _ p.1.property]⟩
  left_inv x := Subtype.ext <| Subtype.ext <| by
    dsimp only; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.property), one_smul]
  right_inv p := by
    have ht : 0 < p.1.val := hI_pos _ p.1.property
    have hnorm : ‖p.1.val • p.2.val‖ = p.1.val := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere p.2, mul_one]
    refine Prod.ext (Subtype.ext hnorm) (Subtype.ext ?_)
    dsimp only; rw [hnorm, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  continuous_toFun := by
    have hcv : Continuous
        (fun x : {v : {v : EuclideanSpace ℝ (Fin n) | v = 0 ∨
          ‖v‖ ∈ I_set} // v.val ≠ 0} ↦ x.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    refine Continuous.prodMk (hcv.norm.subtype_mk fun x ↦ x.val.property.resolve_left x.property) ?_
    exact ((Continuous.inv₀ hcv.norm fun x ↦ norm_ne_zero_iff.mpr x.property).smul hcv).subtype_mk
      fun x ↦ unitNormalize_mem_sphere x.property
  continuous_invFun := by fun_prop

private lemma extendPointEquivAndCont {X : Type*} [TopologicalSpace X] [T1Space X] {o : X} {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (h0W : (0 : EuclideanSpace ℝ (Fin n)) ∈ W)
    {ρ : X → ℝ} (hρ_cont : Continuous ρ) (hρ_zero : ρ o = 0)
    (g : {y : X // y ≠ o} ≃ₜ {v : W // v.val ≠ 0}) (hg : ∀ y, ‖(g y).val.val‖ = ρ y.val) :
    ∃ eqv : X ≃ W, Continuous eqv ∧ (∀ v : W, ρ (eqv.symm v) = ‖v.val‖) ∧
      eqv.symm ⟨0, h0W⟩ = o ∧ ∀ (v : W) (hv : v.val ≠ 0), eqv.symm v = (g.symm ⟨v, hv⟩).val := by
  classical
  let toF : X → W := fun y ↦ if hy : y = o then ⟨0, h0W⟩ else (g ⟨y, hy⟩).val
  let invF : W → X := fun v ↦ if hv : v.val = 0 then o else (g.symm ⟨v, hv⟩).val
  have hto_ne : ∀ (y : X) (hy : y ≠ o), toF y = (g ⟨y, hy⟩).val :=
    fun _ hy ↦ by dsimp only [toF]; split_ifs with h; exacts [(hy h).elim, rfl]
  have hinv_zero : invF ⟨0, h0W⟩ = o := by
    dsimp only [invF]; split_ifs with h; exacts [rfl, (h rfl).elim]
  have hinv_ne : ∀ (v : W) (hv : v.val ≠ 0), invF v = (g.symm ⟨v, hv⟩).val :=
    fun _ hv ↦ by dsimp only [invF]; split_ifs with h; exacts [(hv h).elim, rfl]
  have hnorm : ∀ y : X, ‖(toF y).val‖ = ρ y := fun y ↦ by
    by_cases hy : y = o; · simp [toF, hy, hρ_zero]
    · rw [hto_ne y hy, hg ⟨y, hy⟩]
  have hrho_inv : ∀ v : W, ρ (invF v) = ‖v.val‖ := fun v ↦ by
    by_cases hv : v.val = 0; · simp [invF, hv, hρ_zero]
    · rw [hinv_ne v hv, ← hg (g.symm ⟨v, hv⟩), g.apply_symm_apply]
  let eqv : X ≃ W := {
    toFun := toF
    invFun := invF
    left_inv := fun y ↦ by
      by_cases hy : y = o; · simp [toF, invF, hy]
      · rw [hto_ne y hy, hinv_ne (g ⟨y, hy⟩).val (g ⟨y, hy⟩).property, Subtype.coe_eta,
        g.symm_apply_apply]
    right_inv := fun v ↦ by
      by_cases hv : v.val = 0; · exact Subtype.ext (by simp [toF, invF, hv])
      · rw [hinv_ne v hv, hto_ne _ (g.symm ⟨v, hv⟩).property, Subtype.coe_eta, g.apply_symm_apply] }
  have hcont : Continuous eqv := by
    change Continuous toF; rw [continuous_iff_continuousAt]; intro y₀
    by_cases hy₀ : y₀ = o
    · subst hy₀; rw [IsInducing.subtypeVal.continuousAt_iff]
      change Tendsto (fun y ↦ (toF y).val) (𝓝 y₀) (𝓝 (toF y₀).val)
      have h0 : (toF y₀).val = 0 := by simp [toF]
      rw [h0, tendsto_zero_iff_norm_tendsto_zero]; simp_rw [hnorm]
      exact hρ_cont.tendsto' y₀ 0 hρ_zero
    · refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (isOpen_ne.mem_nhds hy₀)
      have heq : {y : X | y ≠ o}.domRestrict toF = fun u : {y : X // y ≠ o} ↦ (g u).val :=
        funext fun u ↦ hto_ne u.val u.property
      rw [heq]; exact continuous_subtypeVal.comp g.continuous
  exact ⟨eqv, hcont, hrho_inv, hinv_zero, hinv_ne⟩

private lemma polarConeHomeomorphMetric {X : Type*} [MetricSpace X] {o : X} {n : ℕ}
    (I_set : Set ℝ) (hI_pos : ∀ t ∈ I_set, 0 < t) {S : Set X} (ho : o ∈ S)
    (e : {y : S // y.val ≠ o} ≃ₜ I_set × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (he : ∀ y, (e y).1.val = dist o y.val.val) :
    Nonempty (S ≃ₜ {v : EuclideanSpace ℝ (Fin n) | v = 0 ∨ ‖v‖ ∈ I_set}) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) := {v | v = 0 ∨ ‖v‖ ∈ I_set}
  let oS : S := ⟨o, ho⟩
  let eS := (subtypeHomeomorph {y : S | y ≠ oS} {y : S | y.val ≠ o} (Homeomorph.refl S)
    fun _ ↦ Subtype.ext_iff.not).trans e
  let g : {y : S // y ≠ oS} ≃ₜ {v : W // v.val ≠ 0} := eS.trans (polarSubHomeomorph hI_pos).symm
  have hg : ∀ y, ‖(g y).val.val‖ = dist o y.val.val := fun y ↦ by
    have h1 : ((polarSubHomeomorph hI_pos) (g y)).1.val = ‖(g y).val.val‖ := rfl
    rw [← h1]
    exact (congrArg (fun p ↦ p.1.val) ((polarSubHomeomorph hI_pos).apply_symm_apply (eS y))).trans
      (he ⟨y.val, Subtype.ext_iff.not.mp y.property⟩)
  obtain ⟨eqv, hcont, hrho_inv, hsymm_zero, hsymm_ne⟩ := extendPointEquivAndCont (W := W)
    (Or.inl rfl) (continuous_const.dist continuous_subtypeVal) (dist_self o) g hg
  refine ⟨⟨eqv, hcont, ?_⟩⟩
  change Continuous eqv.symm; rw [continuous_iff_continuousAt]; intro v₀
  by_cases hv₀ : v₀.val = 0
  · obtain rfl : v₀ = ⟨0, Or.inl rfl⟩ := Subtype.ext hv₀
    rw [IsInducing.subtypeVal.continuousAt_iff]
    have h0_eq : (eqv.symm ⟨0, Or.inl rfl⟩ : S).val = o := congrArg Subtype.val hsymm_zero
    change Tendsto (fun v : W ↦ (eqv.symm v : S).val) (𝓝 ⟨0, Or.inl rfl⟩)
      (𝓝 (eqv.symm ⟨0, Or.inl rfl⟩ : S).val)
    rw [h0_eq, tendsto_iff_dist_tendsto_zero]
    have hdist : (fun v : W ↦ dist (eqv.symm v : S).val o) = fun v : W ↦ ‖v.val‖ :=
      funext fun v ↦ (dist_comm _ o).trans (hrho_inv v)
    rw [hdist]
    exact Continuous.tendsto' (f := fun v : W ↦ ‖v.val‖) (by fun_prop) ⟨0, Or.inl rfl⟩ 0 norm_zero
  · have hVo : IsOpen {v : W | v.val ≠ 0} := isOpen_ne.preimage continuous_subtypeVal
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hVo.mem_nhds hv₀)
    have heq : {v : W | v.val ≠ 0}.domRestrict eqv.symm =
      fun v : {v : W // v.val ≠ 0} ↦ (g.symm v).val :=
      funext fun v ↦ hsymm_ne v.val v.property
    rw [heq]; exact continuous_subtypeVal.comp g.symm.continuous

section RadialHomeomorph

/-- Explicit radial homeomorphism `v ↦ (r / (r - ‖v‖)) • v` from `Metric.ball (0 : V) r` (`0 < r`)
onto a real seminormed vector space `V`, with inverse `w ↦ (r / (r + ‖w‖)) • w`. -/
def normedBallHomeomorphUniv (V : Type*) [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) : Metric.ball (0 : V) r ≃ₜ V where
  toFun v := (r / (r - ‖(v : V)‖)) • (v : V)
  invFun w := ⟨(r / (r + ‖w‖)) • w, by
    have hden : 0 < r + ‖w‖ := by positivity
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hden.le),
      div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg w]⟩
  left_inv v := Subtype.ext <| by
    have hsub : 0 < r - ‖(v : V)‖ := sub_pos.mpr (mem_ball_zero_iff.mp v.property)
    dsimp only; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hsub.le), smul_smul]
    have hd : r + r / (r - ‖(v : V)‖) * ‖(v : V)‖ = r ^ 2 / (r - ‖(v : V)‖) := by
      field_simp [hsub.ne']; ring
    have h1 : (r / (r + r / (r - ‖(v : V)‖) * ‖(v : V)‖)) * (r / (r - ‖(v : V)‖)) = 1 := by
      rw [hd]; field_simp [hsub.ne', hr.ne']
    rw [h1, one_smul]
  right_inv w := by
    have hadd : 0 < r + ‖w‖ := by positivity
    dsimp only; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hadd.le), smul_smul]
    have hd : r - r / (r + ‖w‖) * ‖w‖ = r ^ 2 / (r + ‖w‖) := by field_simp [hadd.ne']; ring
    have h1 : (r / (r - r / (r + ‖w‖) * ‖w‖)) * (r / (r + ‖w‖)) = 1 := by
      rw [hd]; field_simp [hadd.ne', hr.ne']
    rw [h1, one_smul]
  continuous_toFun := by fun_prop (disch := intro v; linarith [mem_ball_zero_iff.mp v.property])
  continuous_invFun := by fun_prop (disch := intro w; positivity)

@[simp] theorem normedBallHomeomorphUniv_apply {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ} (hr : 0 < r) (v : Metric.ball (0 : V) r) :
    normedBallHomeomorphUniv V hr v = (r / (r - ‖(v : V)‖)) • (v : V) := rfl

@[simp] theorem coe_normedBallHomeomorphUniv_symm_apply {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ} (hr : 0 < r) (w : V) :
    ((normedBallHomeomorphUniv V hr).symm w : V) = (r / (r + ‖w‖)) • w := rfl

/-- Every Euclidean open ball `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r` (`0 < r`) is
homeomorphic to `EuclideanSpace ℝ (Fin n)`. -/
theorem homeomorph_euclidean_ball_univ (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ≃ₜ EuclideanSpace ℝ (Fin n)) :=
  ⟨normedBallHomeomorphUniv (EuclideanSpace ℝ (Fin n)) hr⟩

/-- If `Metric.ball x r \ {x}` (`0 < r`) is homeomorphic to `Ioo 0 r × S^{n-1}` preserving distance
to `x`, then `Metric.ball x r` is homeomorphic to `Metric.ball 0 r ⊆ ℝ^n` and to `ℝ^n`. -/
theorem homeomorph_ball_euclidean_of_punctured {X : Type*} [MetricSpace X] {x : X} {r : ℝ}
    (hr : 0 < r) {n : ℕ}
    (e : {y : Metric.ball x r // y.val ≠ x} ≃ₜ
      Ioo (0 : ℝ) r × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (he : ∀ y, (e y).1.val = dist x y.val) :
    Nonempty (Metric.ball x r ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ∧
      Nonempty (Metric.ball x r ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨hcone⟩ := polarConeHomeomorphMetric (Ioo (0 : ℝ) r) (fun _ ht ↦ (mem_Ioo.mp ht).1)
    (mem_ball_self hr) e he
  let eBall := subtypeHomeomorph {v : EuclideanSpace ℝ (Fin n) | v = 0 ∨ ‖v‖ ∈ Ioo (0 : ℝ) r}
    (Metric.ball 0 r) (Homeomorph.refl _) fun v ↦ by
      simp only [mem_ofPred_eq, Homeomorph.refl_apply, mem_Ioo, mem_ball_zero_iff]
      exact ⟨fun h ↦ h.elim (fun hv ↦ by simp [hv, hr]) (fun hv ↦ hv.2),
        fun h ↦ by by_cases hv : v = 0; exacts [Or.inl hv, Or.inr ⟨norm_pos_iff.mpr hv, h⟩]⟩
  exact ⟨⟨hcone.trans eBall⟩,
    ⟨(hcone.trans eBall).trans (normedBallHomeomorphUniv (EuclideanSpace ℝ (Fin n)) hr)⟩⟩

/-- If `X \ {x}` is homeomorphic to `Ioi 0 × S^{n-1}` preserving distance to `x`, then `X` is
homeomorphic to `EuclideanSpace ℝ (Fin n)`. -/
theorem homeomorph_euclidean_of_punctured {X : Type*} [MetricSpace X] {x : X} {n : ℕ}
    (e : {y : X // y ≠ x} ≃ₜ Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (he : ∀ y, (e y).1.val = dist x y.val) :
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  let eTop : {y : (univ : Set X) // y.val ≠ x} ≃ₜ {y : X | y ≠ x} :=
    sepSubtypeHomeomorph (U := univ) (T := {y : X | y ≠ x}) (P := (· ≠ x))
      fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  obtain ⟨hcone⟩ := polarConeHomeomorphMetric (Ioi (0 : ℝ)) (fun _ ht ↦ mem_Ioi.mp ht) (mem_univ x)
    (eTop.trans e) (fun y ↦ he (eTop y))
  let eUniv := subtypeHomeomorph {v : EuclideanSpace ℝ (Fin n) | v = 0 ∨ ‖v‖ ∈ Ioi (0 : ℝ)} univ
    (Homeomorph.refl _) fun v ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by
        by_cases hv : v = 0; exacts [Or.inl hv, Or.inr (mem_Ioi.mpr (norm_pos_iff.mpr hv))]⟩
  exact ⟨(Homeomorph.Set.univ X).symm.trans ((hcone.trans eUniv).trans (Homeomorph.Set.univ _))⟩

/-- For compact Hausdorff `X`, `o : X`, and continuous `ρ : X → ℝ` with `ρ o = 0` and
`∀ y ≠ o, ρ y ∈ Ioc 0 1`, if `{y : X // y ≠ o} ≃ₜ Ioc 0 1 × S^{n-1}` has first coordinate `ρ`, then
`X` is homeomorphic to `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem homeomorph_closedBall_of_compl_point {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {o : X} {n : ℕ} {ρ : X → ℝ} (hρ_cont : Continuous ρ) (hρ_zero : ρ o = 0)
    (hρ_mem : ∀ y ≠ o, ρ y ∈ Ioc (0 : ℝ) 1)
    (e : {y : X // y ≠ o} ≃ₜ Ioc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (he : ∀ y, (e y).1.val = ρ y.val) :
    Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) := {v | v = 0 ∨ ‖v‖ ∈ Ioc (0 : ℝ) 1}
  let e' : {y : X // y ≠ o} ≃ₜ Ioc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toFun := fun y ↦ (⟨ρ y.val, hρ_mem y.val y.property⟩, (e y).2)
      invFun := e.symm
      left_inv := fun y ↦ by
        have hp : (⟨ρ y.val, hρ_mem y.val y.property⟩, (e y).2) = e y :=
          Prod.ext (Subtype.ext (he y).symm) rfl
        dsimp only; rw [hp, e.symm_apply_apply]
      right_inv := fun z ↦ Prod.ext
        (Subtype.ext ((he (e.symm z)).symm.trans (by simp))) (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := e.symm.continuous }
  let g : {y : X // y ≠ o} ≃ₜ {v : W // v.val ≠ 0} :=
    e'.trans (polarSubHomeomorph (fun _ ht ↦ (mem_Ioc.mp ht).1)).symm
  have hg : ∀ y, ‖(g y).val.val‖ = ρ y.val := fun y ↦ by
    have h1 : ((polarSubHomeomorph (fun _ ht ↦ (mem_Ioc.mp ht).1)) (g y)).1.val = ‖(g y).val.val‖ :=
      rfl
    rw [← h1]
    exact congrArg (fun p ↦ p.1.val)
      ((polarSubHomeomorph (fun _ ht ↦ (mem_Ioc.mp ht).1)).apply_symm_apply (e' y))
  obtain ⟨eqv, hcont, _, _, _⟩ := extendPointEquivAndCont (W := W) (Or.inl rfl)
    hρ_cont hρ_zero g hg
  let eClosed := subtypeHomeomorph W (Metric.closedBall 0 1) (Homeomorph.refl _) fun v ↦ by
    simp only [W, mem_ofPred_eq, Homeomorph.refl_apply, mem_Ioc, mem_closedBall_zero_iff]
    exact ⟨fun h ↦ h.elim (fun hv ↦ by simp [hv]) (fun hv ↦ hv.2),
      fun h ↦ by by_cases hv : v = 0; exacts [Or.inl hv, Or.inr ⟨norm_pos_iff.mpr hv, h⟩]⟩
  exact ⟨hcont.homeoOfEquivCompactToT2.trans eClosed⟩

end RadialHomeomorph

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Radial norm projection `{v : EuclideanSpace ℝ (Fin n) // v ≠ 0} → Ioi (0 : ℝ)`. -/
def normPuncturedProj (n : ℕ) (x : {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) : Ioi (0 : ℝ) :=
  ⟨‖x.val‖, mem_Ioi.mpr (norm_pos_iff.mpr x.property)⟩

@[simp] theorem coe_normPuncturedProj_apply (n : ℕ) (x : {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :
    (normPuncturedProj n x : ℝ) = ‖x.val‖ := rfl

/-- Every positive-dimensional Euclidean unit sphere `S^n ⊆ ℝ^{n+1}` is `[Nontrivial]`. -/
theorem nontrivial_sphere_euclidean_succ (n : ℕ) :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  refine ⟨⟨v, by simp [v]⟩, ⟨-v, by simp [v]⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ u.val 0) h
  simp [v] at h0; norm_num at h0

/-- Positive geometric witness: the Euclidean norm on punctured `ℝ^n` is a trivial fiber bundle
over `Ioi (0 : ℝ)` with fiber `S^{n-1}`. -/
theorem isTrivialFiberBundle_normPuncturedProj (n : ℕ) :
    IsTrivialFiberBundle (normPuncturedProj n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) := {v | v = 0 ∨ ‖v‖ ∈ Ioi (0 : ℝ)}
  let eSrc : {v : EuclideanSpace ℝ (Fin n) | v ≠ 0} ≃ₜ {v : W // v.val ≠ 0} :=
    (sepSubtypeHomeomorph (U := W) (T := {v | v ≠ 0}) (P := (· ≠ 0)) fun v ↦
      ⟨fun hv ↦ ⟨Or.inr (mem_Ioi.mpr (norm_pos_iff.mpr hv)), hv⟩, fun h ↦ h.2⟩).symm
  exact ⟨eSrc.trans (polarSubHomeomorph fun _ ht ↦ mem_Ioi.mp ht), fun _ ↦ rfl⟩

/-- Positive geometric witness: `normPuncturedProj n` is locally trivial over `Ioi (0 : ℝ)`. -/
theorem isLocallyTrivialFiberBundle_normPuncturedProj (n : ℕ) :
    IsLocallyTrivialFiberBundle (normPuncturedProj n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isTrivialFiberBundle_normPuncturedProj n).isLocallyTrivialFiberBundle

/-- Continuous surjective folding map `x ↦ |x|` from `ℝ` onto `Ici (0 : ℝ)`. -/
def absIciProj (x : ℝ) : Ici (0 : ℝ) := ⟨|x|, mem_Ici.mpr (abs_nonneg x)⟩

@[simp] theorem coe_absIciProj_apply (x : ℝ) : (absIciProj x : ℝ) = |x| := rfl

/-- Negative witness on `[Nontrivial]` carriers: `absIciProj` is not locally trivial for any `F`. -/
theorem not_isLocallyTrivialFiberBundle_absIciProj (F : Type*) [TopologicalSpace F] :
    ¬ IsLocallyTrivialFiberBundle absIciProj F := by
  rintro ⟨_, hloc⟩
  obtain ⟨U₀, _, h0U, e₀, he₀⟩ := hloc ⟨0, mem_Ici.mpr le_rfl⟩
  have hsub : Subsingleton F := ⟨fun f₁ f₂ ↦ by
    let z₁ := e₀.symm (⟨⟨0, mem_Ici.mpr le_rfl⟩, h0U⟩, f₁)
    let z₂ := e₀.symm (⟨⟨0, mem_Ici.mpr le_rfl⟩, h0U⟩, f₂)
    have hz₁ : z₁.val = 0 := abs_eq_zero.mp
      ((congrArg (fun u : U₀ ↦ u.val.val) (he₀ z₁)).symm.trans (by simp [z₁]))
    have hz₂ : z₂.val = 0 := abs_eq_zero.mp
      ((congrArg (fun u : U₀ ↦ u.val.val) (he₀ z₂)).symm.trans (by simp [z₂]))
    simpa [z₁, z₂] using congrArg (fun z ↦ (e₀ z).2) (Subtype.ext (hz₁.trans hz₂.symm))⟩
  obtain ⟨U₁, _, h1U, e₁, he₁⟩ := hloc ⟨1, mem_Ici.mpr zero_le_one⟩
  have hp1 : absIciProj 1 = ⟨1, mem_Ici.mpr zero_le_one⟩ := Subtype.ext (abs_of_nonneg zero_le_one)
  have hm1 : absIciProj (-1) = ⟨1, mem_Ici.mpr zero_le_one⟩ := Subtype.ext (by norm_num)
  let xp : absIciProj ⁻¹' U₁ := ⟨1, by change absIciProj 1 ∈ U₁; rw [hp1]; exact h1U⟩
  let xm : absIciProj ⁻¹' U₁ := ⟨-1, by change absIciProj (-1) ∈ U₁; rw [hm1]; exact h1U⟩
  have heq₁ : e₁ xp = e₁ xm := Prod.ext
    ((he₁ xp).trans ((Subtype.ext (by simp [xp, xm, hp1, hm1])).trans (he₁ xm).symm))
    (Subsingleton.elim _ _)
  have h1_eq_m1 : (1 : ℝ) = -1 := congrArg Subtype.val (e₁.injective heq₁)
  norm_num at h1_eq_m1

/-- Negative witness on `[Nontrivial]` carriers: `absIciProj` is not trivial for any `F`. -/
theorem not_isTrivialFiberBundle_absIciProj (F : Type*) [TopologicalSpace F] :
    ¬ IsTrivialFiberBundle absIciProj F :=
  fun h ↦ not_isLocallyTrivialFiberBundle_absIciProj F h.isLocallyTrivialFiberBundle

end Witnesses

end Topology

/-- Every bundled `FiberBundle F Z` has locally trivial projection `π F Z`. -/
theorem FiberBundle.isLocallyTrivialFiberBundle_proj {B : Type*} (F : Type*) (Z : B → Type*)
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F Z)]
    [∀ b, TopologicalSpace (Z b)] [FiberBundle F Z] :
    Topology.IsLocallyTrivialFiberBundle (π F Z) F := by
  refine ⟨FiberBundle.continuous_proj F Z, fun b ↦ ?_⟩
  let t := trivializationAt F Z b
  refine ⟨t.baseSet, t.open_baseSet, mem_baseSet_trivializationAt F Z b, ?_⟩
  have hsrc : (π F Z) ⁻¹' t.baseSet = t.source := t.source_eq.symm
  let e₁ := (Homeomorph.setCongr hsrc).trans t.toHomeomorphSourceTarget
  let e₂ := (Homeomorph.setCongr t.target_eq).trans
    ((Homeomorph.Set.prod t.baseSet (univ : Set F)).trans
      (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.Set.univ F)))
  refine ⟨e₁.trans e₂, fun x ↦ Subtype.ext ?_⟩
  have hx : x.val ∈ t.source := by rw [← hsrc]; exact x.property
  exact t.coe_fst hx
