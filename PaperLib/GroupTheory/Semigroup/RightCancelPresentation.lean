module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.GroupTheory.Semigroup.InversePresentation
public import PaperLib.GroupTheory.Semigroup.Presentation
public import Mathlib.GroupTheory.Finiteness

/-!
# Greatest Right-Cancellative Quotients, Presentations, and Effective Word Problems

Foundations for greatest right-cancellative monoid quotients
$\mathrm{MonRC}\langle X \mid R \rangle$, finite, finite right-cancellative, and recursive
presentations, group-embeddability, computably enumerable congruence closures, recursive
presentation embeddings for finitely generated submonoids, and separation witnesses.

## Main declarations

- `Monoid.rightCancelCon`, `Monoid.isRightCancelMul_rightCancelCon`,
  `Monoid.rightCancelCon_le_ker`, `PresentedMonoid.RightCancelQuotient`,
  `PresentedMonoid.RightCancelQuotient.liftEquiv`,
  `PresentedMonoid.mulEquivRightCancelQuotient`.
- `Monoid.IsFinitelyPresented`, `Monoid.IsFinitelyRCPresented`, `Monoid.IsRecursivelyPresented`,
  `Monoid.IsGroupEmbeddable`, `Monoid.isGroupEmbeddable_iff_injective_envelopingGroup`.
- `Con.rePred_conGen`, `PresentedMonoid.rePred_mk_eq_mk`,
  `PresentedMonoid.isRecursivelyPresented`, `SpecialInverseMonoid.rePred_mkWord_eq_mkWord`,
  `SpecialInverseMonoid.isRecursivelyPresented`, `PresentedGroup.isRecursivelyPresented`,
  `Monoid.isRecursivelyPresented_of_fg_embedding`, `Submonoid.isRecursivelyPresented_of_fg`.
- `IsRightCancelMul.isGroupEmbeddable_of_finite`, `Fin3NonCancelMonoid`,
  `Fin3LeftZeroSemigroup`, `InjNatEndo`.

## References

* Igor Dolinka, Robert D. Gray, *Prefix monoids of groups and right units of special inverse
  monoids*, arXiv:2304.08084 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### 1. Greatest Right-Cancellative Quotient and Presentation Classes -/

namespace Monoid
section RightCancelCon
variable (M : Type u) [Monoid M]

/-- The least congruence on a monoid `M` whose quotient is right cancellative. -/
def rightCancelCon : Con M := sInf {c : Con M | IsRightCancelMul c.Quotient}

lemma rightCancelCon_def : rightCancelCon M = sInf {c : Con M | IsRightCancelMul c.Quotient} := rfl

/-- Any congruence with a right-cancellative quotient lies above `rightCancelCon M`. -/
theorem rightCancelCon_le_of_isRightCancelMul {c : Con M} (hc : IsRightCancelMul c.Quotient) :
    rightCancelCon M ≤ c := sInf_le hc

/-- The quotient `(rightCancelCon M).Quotient` is right cancellative. -/
instance isRightCancelMul_rightCancelCon : IsRightCancelMul (rightCancelCon M).Quotient where
  mul_right_cancel a b c h := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective a; obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective c
    have hxz := (rightCancelCon M).eq.mp h; refine (rightCancelCon M).eq.mpr ?_
    rw [rightCancelCon_def, Con.coe_sInf] at hxz ⊢
    simp only [sInf_image, iInf_apply, iInf_Prop_eq] at hxz ⊢
    intro d hd
    exact d.eq.mp (@mul_right_cancel d.Quotient _ hd (d.mk' y) (d.mk' x) (d.mk' z)
      (d.eq.mpr (hxz d hd)))

/-- Any monoid homomorphism into a right-cancellative monoid factors through `rightCancelCon M`. -/
theorem rightCancelCon_le_ker {N : Type v} [Monoid N] [IsRightCancelMul N] (φ : M →* N) :
    rightCancelCon M ≤ Con.ker φ := by
  refine rightCancelCon_le_of_isRightCancelMul M ⟨fun {a b c} h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective a; obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective c
  refine (Con.ker φ).eq.mpr (mul_right_cancel (b := φ x) ?_)
  change φ y * φ x = φ z * φ x; rw [← map_mul, ← map_mul]; exact (Con.ker φ).eq.mp h

end RightCancelCon
end Monoid

namespace PresentedMonoid
section RightCancelQuotient
variable {α : Type u} (rels : FreeMonoid α → FreeMonoid α → Prop)

/-- The greatest right-cancellative quotient
$\mathrm{MonRC}\langle \alpha \mid \mathrm{rels} \rangle$ of `PresentedMonoid rels`. -/
def RightCancelQuotient : Type u := (Monoid.rightCancelCon (PresentedMonoid rels)).Quotient

namespace RightCancelQuotient
lemma def_eq :
    RightCancelQuotient rels = (Monoid.rightCancelCon (PresentedMonoid rels)).Quotient := rfl

instance instMonoid : Monoid (RightCancelQuotient rels) :=
  inferInstanceAs (Monoid (Monoid.rightCancelCon (PresentedMonoid rels)).Quotient)

instance instInhabited : Inhabited (RightCancelQuotient rels) := ⟨1⟩

instance instIsRightCancelMul : IsRightCancelMul (RightCancelQuotient rels) :=
  Monoid.isRightCancelMul_rightCancelCon (PresentedMonoid rels)

/-- The canonical projection `PresentedMonoid rels →* RightCancelQuotient rels`. -/
def toQuotient : PresentedMonoid rels →* RightCancelQuotient rels :=
  (Monoid.rightCancelCon (PresentedMonoid rels)).mk'

lemma toQuotient_def :
    toQuotient rels = (Monoid.rightCancelCon (PresentedMonoid rels)).mk' := rfl

/-- The canonical quotient homomorphism `FreeMonoid α →* RightCancelQuotient rels`. -/
def mk : FreeMonoid α →* RightCancelQuotient rels :=
  (toQuotient rels).comp (PresentedMonoid.mk rels)

lemma mk_def : mk rels = (toQuotient rels).comp (PresentedMonoid.mk rels) := rfl

/-- The canonical generator map `α → RightCancelQuotient rels`. -/
def of (a : α) : RightCancelQuotient rels := mk rels (FreeMonoid.of a)

lemma of_def (a : α) : of rels a = mk rels (FreeMonoid.of a) := rfl

/-- Surjectivity of `RightCancelQuotient.mk`. -/
theorem surjective_mk : Function.Surjective (mk rels) :=
  Quotient.mk_surjective.comp Quotient.mk_surjective

/-- Induction principle for `RightCancelQuotient rels`. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : RightCancelQuotient rels → Prop}
    (x : RightCancelQuotient rels) (h : ∀ w : FreeMonoid α, motive (mk rels w)) : motive x := by
  obtain ⟨w, rfl⟩ := surjective_mk rels x; exact h w

/-- Defining relations hold in `RightCancelQuotient rels`. -/
theorem mk_eq_mk_of_rel {u v : FreeMonoid α} (h : rels u v) : mk rels u = mk rels v :=
  congrArg (toQuotient rels) (PresentedMonoid.mk_eq_mk_of_rel h)

/-- Two monoid homomorphisms out of `RightCancelQuotient rels` agree iff they agree on `of`. -/
@[ext] theorem hom_ext {N : Type v} [Monoid N] {f g : RightCancelQuotient rels →* N}
    (h : ∀ a : α, f (of rels a) = g (of rels a)) : f = g := by
  ext x; induction x with | h w =>
    suffices ∀ xs : List α,
        f (mk rels (.ofList xs)) = g (mk rels (.ofList xs)) from this w.toList
    intro xs; induction xs with
    | nil => simp only [FreeMonoid.ofList_nil, map_one]
    | cons a xs ih =>
      rw [show FreeMonoid.ofList (a :: xs) = FreeMonoid.of a * .ofList xs from rfl,
        map_mul, map_mul, ih]
      have hfa : f (mk rels (FreeMonoid.of a)) = g (mk rels (FreeMonoid.of a)) := h a
      rw [hfa, ← map_mul]

/-- Congruence-inclusion lemma for `RightCancelQuotient.lift`. -/
theorem lift_con {N : Type v} [Monoid N] [IsRightCancelMul N] {f : α → N}
    (hf : ∀ ⦃u v : FreeMonoid α⦄, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v) :
    Monoid.rightCancelCon (PresentedMonoid rels) ≤ Con.ker (PresentedMonoid.lift f hf) :=
  Monoid.rightCancelCon_le_ker (PresentedMonoid rels) (PresentedMonoid.lift f hf)

/-- Universal property of `RightCancelQuotient rels` for right-cancellative targets `N`. -/
def lift {N : Type v} [Monoid N] [IsRightCancelMul N] {f : α → N}
    (hf : ∀ ⦃u v : FreeMonoid α⦄, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v) :
    RightCancelQuotient rels →* N :=
  (Monoid.rightCancelCon (PresentedMonoid rels)).lift (PresentedMonoid.lift f hf) (lift_con rels hf)

lemma lift_def {N : Type v} [Monoid N] [IsRightCancelMul N] {f : α → N}
    (hf : ∀ ⦃u v : FreeMonoid α⦄, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v) :
    lift rels hf = (Monoid.rightCancelCon (PresentedMonoid rels)).lift
      (PresentedMonoid.lift f hf) (lift_con rels hf) := rfl

@[simp, grind =] theorem lift_mk {N : Type v} [Monoid N] [IsRightCancelMul N] {f : α → N}
    (hf : ∀ ⦃u v : FreeMonoid α⦄, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (w : FreeMonoid α) : lift rels hf (mk rels w) = FreeMonoid.lift f w := rfl

@[simp, grind =] theorem lift_of {N : Type v} [Monoid N] [IsRightCancelMul N] {f : α → N}
    (hf : ∀ ⦃u v : FreeMonoid α⦄, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v) (a : α) :
    lift rels hf (of rels a) = f a := rfl

/-- Uniqueness of `RightCancelQuotient.lift`. -/
theorem lift_unique {N : Type v} [Monoid N] [IsRightCancelMul N] {f : α → N}
    (hf : ∀ ⦃u v : FreeMonoid α⦄, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (φ : RightCancelQuotient rels →* N) (hφ : ∀ a : α, φ (of rels a) = f a) :
    φ = lift rels hf := hom_ext rels fun a ↦ by rw [hφ, lift_of]

/-- Universal equivalence `(RightCancelQuotient rels →* N) ≃ {f // ...}` for right-cancellative
targets `N`. -/
def liftEquiv {N : Type v} [Monoid N] [IsRightCancelMul N] : (RightCancelQuotient rels →* N) ≃
    {f : α → N // ∀ ⦃u v : FreeMonoid α⦄, rels u v →
      FreeMonoid.lift f u = FreeMonoid.lift f v} where
  toFun φ := ⟨fun a ↦ φ (of rels a), fun u v huv ↦ by
    have hcomp : ∀ w : FreeMonoid α,
        FreeMonoid.lift (fun a ↦ φ (of rels a)) w = φ (mk rels w) := fun w ↦ by
      suffices ∀ xs : List α,
          FreeMonoid.lift (fun a ↦ φ (of rels a)) (.ofList xs) =
            φ (mk rels (.ofList xs)) from this w.toList
      intro xs; induction xs with
      | nil => simp only [FreeMonoid.ofList_nil, map_one]
      | cons a xs ih =>
        rw [show FreeMonoid.ofList (a :: xs) = FreeMonoid.of a * .ofList xs from rfl,
          map_mul, FreeMonoid.lift_eval_of, ih, map_mul, ← map_mul]; rfl
    rw [hcomp u, hcomp v, mk_eq_mk_of_rel rels huv]⟩
  invFun f := lift rels f.property
  left_inv φ := (lift_unique rels _ φ fun _ ↦ rfl).symm
  right_inv _ := rfl

@[simp, grind =] lemma liftEquiv_apply {N : Type v} [Monoid N] [IsRightCancelMul N]
    (φ : RightCancelQuotient rels →* N) (a : α) :
    (liftEquiv rels φ : α → N) a = φ (of rels a) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply {N : Type v} [Monoid N] [IsRightCancelMul N]
    (f : {f : α → N // ∀ ⦃u v : FreeMonoid α⦄, rels u v →
      FreeMonoid.lift f u = FreeMonoid.lift f v}) :
    (liftEquiv rels).symm f = lift rels f.property := rfl

end RightCancelQuotient

/-- When `PresentedMonoid rels` is right cancellative, it is isomorphic to `RightCancelQuotient`. -/
def mulEquivRightCancelQuotient
    (hRC : IsRightCancelMul (PresentedMonoid rels)) :
    PresentedMonoid rels ≃* RightCancelQuotient rels where
  toFun := RightCancelQuotient.toQuotient rels
  invFun :=
    (Monoid.rightCancelCon (PresentedMonoid rels)).lift (MonoidHom.id (PresentedMonoid rels))
      (Monoid.rightCancelCon_le_ker (PresentedMonoid rels) (MonoidHom.id (PresentedMonoid rels)))
  left_inv _ := rfl; right_inv x := by obtain ⟨_, rfl⟩ := Quotient.mk_surjective x; rfl
  map_mul' := (RightCancelQuotient.toQuotient rels).map_mul

end RightCancelQuotient
end PresentedMonoid

namespace Monoid
section PresentationClasses
variable (M : Type u) [Monoid M]

/-- A monoid `M` is *finitely presented* if `M ≃* PresentedMonoid rels` for a finite alphabet `α`
and a finite relation `rels`. -/
def IsFinitelyPresented : Prop :=
  ∃ (α : Type) (_ : Fintype α) (rels : FreeMonoid α → FreeMonoid α → Prop),
    Set.Finite {p : FreeMonoid α × FreeMonoid α | rels p.1 p.2} ∧
    Nonempty (M ≃* PresentedMonoid rels)

lemma isFinitelyPresented_def : IsFinitelyPresented M ↔
    ∃ (α : Type) (_ : Fintype α) (rels : FreeMonoid α → FreeMonoid α → Prop),
      Set.Finite {p : FreeMonoid α × FreeMonoid α | rels p.1 p.2} ∧
      Nonempty (M ≃* PresentedMonoid rels) := Iff.rfl

/-- A monoid `M` is *finitely RC-presented* if `M ≃* PresentedMonoid.RightCancelQuotient rels`
for a finite alphabet `α` and a finite relation `rels`. -/
def IsFinitelyRCPresented : Prop :=
  ∃ (α : Type) (_ : Fintype α) (rels : FreeMonoid α → FreeMonoid α → Prop),
    Set.Finite {p : FreeMonoid α × FreeMonoid α | rels p.1 p.2} ∧
    Nonempty (M ≃* PresentedMonoid.RightCancelQuotient rels)

lemma isFinitelyRCPresented_def : IsFinitelyRCPresented M ↔
    ∃ (α : Type) (_ : Fintype α) (rels : FreeMonoid α → FreeMonoid α → Prop),
      Set.Finite {p : FreeMonoid α × FreeMonoid α | rels p.1 p.2} ∧
      Nonempty (M ≃* PresentedMonoid.RightCancelQuotient rels) := Iff.rfl

/-- A monoid `M` is *recursively presented* if `M ≃* PresentedMonoid rels` for a finite
computable alphabet `α` and a computably enumerable relation `rels`. -/
def IsRecursivelyPresented : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : Primcodable α) (rels : FreeMonoid α → FreeMonoid α → Prop),
    REPred (fun p : FreeMonoid α × FreeMonoid α ↦ rels p.1 p.2) ∧
    Nonempty (M ≃* PresentedMonoid rels)

lemma isRecursivelyPresented_def : IsRecursivelyPresented M ↔
    ∃ (α : Type) (_ : Fintype α) (_ : Primcodable α) (rels : FreeMonoid α → FreeMonoid α → Prop),
      REPred (fun p : FreeMonoid α × FreeMonoid α ↦ rels p.1 p.2) ∧
      Nonempty (M ≃* PresentedMonoid rels) := Iff.rfl

/-- A monoid `M` is *group-embeddable* if it admits an injective monoid homomorphism into some
group `G`. -/
def IsGroupEmbeddable : Prop :=
  ∃ (G : Type u) (_ : Group G) (φ : M →* G), Function.Injective φ

lemma isGroupEmbeddable_def : IsGroupEmbeddable M ↔
    ∃ (G : Type u) (_ : Group G) (φ : M →* G), Function.Injective φ := Iff.rfl

/-- Invariance of `IsFinitelyPresented` under `MulEquiv`. -/
theorem mulEquiv_isFinitelyPresented_iff {N : Type v} [Monoid N] (e : M ≃* N) :
    IsFinitelyPresented M ↔ IsFinitelyPresented N :=
  ⟨fun ⟨α, hα, rels, hfin, ⟨φ⟩⟩ ↦ ⟨α, hα, rels, hfin, ⟨e.symm.trans φ⟩⟩,
   fun ⟨α, hα, rels, hfin, ⟨φ⟩⟩ ↦ ⟨α, hα, rels, hfin, ⟨e.trans φ⟩⟩⟩

/-- Invariance of `IsFinitelyRCPresented` under `MulEquiv`. -/
theorem mulEquiv_isFinitelyRCPresented_iff {N : Type v} [Monoid N] (e : M ≃* N) :
    IsFinitelyRCPresented M ↔ IsFinitelyRCPresented N :=
  ⟨fun ⟨α, hα, rels, hfin, ⟨φ⟩⟩ ↦ ⟨α, hα, rels, hfin, ⟨e.symm.trans φ⟩⟩,
   fun ⟨α, hα, rels, hfin, ⟨φ⟩⟩ ↦ ⟨α, hα, rels, hfin, ⟨e.trans φ⟩⟩⟩

/-- Invariance of `IsRecursivelyPresented` under `MulEquiv`. -/
theorem mulEquiv_isRecursivelyPresented_iff {N : Type v} [Monoid N] (e : M ≃* N) :
    IsRecursivelyPresented M ↔ IsRecursivelyPresented N :=
  ⟨fun ⟨α, hα, hp, rels, hre, ⟨φ⟩⟩ ↦ ⟨α, hα, hp, rels, hre, ⟨e.symm.trans φ⟩⟩,
   fun ⟨α, hα, hp, rels, hre, ⟨φ⟩⟩ ↦ ⟨α, hα, hp, rels, hre, ⟨e.trans φ⟩⟩⟩

private lemma freeMonoid_hom_ext {γ N : Type*} [Monoid N] {f g : FreeMonoid γ →* N}
    (h : ∀ c : γ, f (FreeMonoid.of c) = g (FreeMonoid.of c)) : f = g := by ext c; exact h c

private def freeMonoidMulEquivOfEquiv {γ α : Type*} (e : γ ≃ α) :
    FreeMonoid γ ≃* FreeMonoid α where
  toFun := FreeMonoid.lift (fun c ↦ FreeMonoid.of (e c))
  invFun := FreeMonoid.lift (fun a ↦ FreeMonoid.of (e.symm a))
  left_inv w := DFunLike.congr_fun (show (FreeMonoid.lift fun a ↦ FreeMonoid.of (e.symm a)).comp
    (FreeMonoid.lift fun c ↦ FreeMonoid.of (e c)) = MonoidHom.id _ from
      freeMonoid_hom_ext fun c ↦ by simp) w
  right_inv w := DFunLike.congr_fun (show (FreeMonoid.lift fun c ↦ FreeMonoid.of (e c)).comp
    (FreeMonoid.lift fun a ↦ FreeMonoid.of (e.symm a)) = MonoidHom.id _ from
      freeMonoid_hom_ext fun a ↦ by simp) w
  map_mul' := map_mul _

/-- Every finitely presented monoid is recursively presented. -/
theorem IsFinitelyPresented.isRecursivelyPresented (hM : IsFinitelyPresented M) :
    IsRecursivelyPresented M := by
  rcases hM with ⟨α, _, rels, hfin, ⟨e⟩⟩
  let eqvWord : FreeMonoid (Fin (Fintype.card α)) ≃* FreeMonoid α :=
    freeMonoidMulEquivOfEquiv (Fintype.equivFin α).symm
  let rels' : FreeMonoid (Fin (Fintype.card α)) → FreeMonoid (Fin (Fintype.card α)) → Prop :=
    fun u v ↦ rels (eqvWord u) (eqvWord v)
  have hfin' : Set.Finite {p : FreeMonoid _ × FreeMonoid _ | rels' p.1 p.2} :=
    hfin.preimage ((eqvWord.injective.prodMap eqvWord.injective).injOn)
  have hfwd : ∀ u v : FreeMonoid α, conGen rels u v →
      PresentedMonoid.mk rels' (eqvWord.symm u) = PresentedMonoid.mk rels' (eqvWord.symm v) := by
    intro u v huv; induction huv with
    | of x y hxy =>
      exact PresentedMonoid.mk_eq_mk_of_rel (by
        change rels (eqvWord (eqvWord.symm x)) (eqvWord (eqvWord.symm y))
        simpa only [MulEquiv.apply_symm_apply] using hxy)
    | refl _ => rfl | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂ | mul _ _ ih₁ ih₂ => simp only [map_mul, ih₁, ih₂]
  have hbwd : ∀ u v : FreeMonoid (Fin (Fintype.card α)), conGen rels' u v →
      PresentedMonoid.mk rels (eqvWord u) = PresentedMonoid.mk rels (eqvWord v) := by
    intro u v huv; induction huv with
    | of _ _ hxy => exact PresentedMonoid.mk_eq_mk_of_rel hxy
    | refl _ => rfl | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂ | mul _ _ ih₁ ih₂ => simp only [map_mul, ih₁, ih₂]
  let ePres : PresentedMonoid rels ≃* PresentedMonoid rels' :=
    { toFun := Quot.lift (fun u ↦ PresentedMonoid.mk rels' (eqvWord.symm u)) hfwd
      invFun := Quot.lift (fun u ↦ PresentedMonoid.mk rels (eqvWord u)) hbwd
      left_inv := fun q ↦ by
        obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
        exact congrArg (PresentedMonoid.mk rels) (eqvWord.apply_symm_apply w)
      right_inv := fun q ↦ by
        obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
        exact congrArg (PresentedMonoid.mk rels') (eqvWord.symm_apply_apply w)
      map_mul' := fun q₁ q₂ ↦ by
        obtain ⟨w₁, rfl⟩ := Quotient.mk_surjective q₁
        obtain ⟨w₂, rfl⟩ := Quotient.mk_surjective q₂
        change PresentedMonoid.mk rels' (eqvWord.symm (w₁ * w₂)) =
          PresentedMonoid.mk rels' (eqvWord.symm w₁) * PresentedMonoid.mk rels' (eqvWord.symm w₂)
        rw [map_mul, map_mul] }
  exact ⟨Fin (Fintype.card α), inferInstance, inferInstance, rels', PaperLib.REPred.finite hfin',
    ⟨e.trans ePres⟩⟩

/-- Every right-cancellative finitely presented monoid is finitely RC-presented. -/
theorem IsFinitelyPresented.isFinitelyRCPresented
    (hFP : IsFinitelyPresented M) (hRC : IsRightCancelMul M) : IsFinitelyRCPresented M := by
  rcases hFP with ⟨α, hα, rels, hfin, ⟨e⟩⟩
  have hRC_pres : IsRightCancelMul (PresentedMonoid rels) :=
    { mul_right_cancel := fun a b c h ↦ e.symm.injective (mul_right_cancel (b := e.symm a)
        (by simpa only [← map_mul] using congrArg e.symm h)) }
  exact ⟨α, hα, rels, hfin,
    ⟨e.trans (PresentedMonoid.mulEquivRightCancelQuotient rels hRC_pres)⟩⟩

/-- Group-embeddability is equivalent to injectivity into `Semigroup.EnvelopingGroup M`. -/
theorem isGroupEmbeddable_iff_injective_envelopingGroup :
    IsGroupEmbeddable M ↔ Function.Injective (Semigroup.EnvelopingGroup.ofMonoidHom (M := M)) := by
  refine ⟨fun ⟨G, hG, φ, hφ⟩ ↦ ?_, fun hinj ↦
    ⟨Semigroup.EnvelopingGroup M, inferInstance, Semigroup.EnvelopingGroup.ofMonoidHom, hinj⟩⟩
  let _ : Group G := hG
  have hcomp : Semigroup.EnvelopingGroup.lift φ.toMulHom ∘
      Semigroup.EnvelopingGroup.ofMonoidHom (M := M) = φ := by
    ext x; exact Semigroup.EnvelopingGroup.lift_of φ.toMulHom x
  exact Function.Injective.of_comp (hcomp ▸ hφ)

/-- Every group-embeddable monoid is two-sided cancellative. -/
theorem IsGroupEmbeddable.isCancelMul (hM : IsGroupEmbeddable M) : IsCancelMul M := by
  rcases hM with ⟨G, hG, φ, hφ⟩; let _ : Group G := hG
  exact
    { mul_left_cancel := fun a b c h ↦
        hφ (@mul_left_cancel G _ _ (φ a) (φ b) (φ c) (by simpa [map_mul] using congrArg φ h))
      mul_right_cancel := fun a b c h ↦
        hφ (@mul_right_cancel G _ _ (φ b) (φ a) (φ c) (by simpa [map_mul] using congrArg φ h)) }

/-- Every group-embeddable monoid is right cancellative. -/
theorem IsGroupEmbeddable.isRightCancelMul (hM : IsGroupEmbeddable M) : IsRightCancelMul M :=
  (hM.isCancelMul M).toIsRightCancelMul

end PresentationClasses
end Monoid

/-! ### 2. Effective Congruence Closure and Recursive Presentation Embeddings -/

namespace Con
section Computable
variable {M : Type u} [Primcodable M] [Monoid M] [IsComputableMonoid M]

private def stepRel (r : M → M → Prop) (x y : M) : Prop :=
  ∃ a b u v : M, (r u v ∨ r v u) ∧ x = a * u * b ∧ y = a * v * b

omit [Primcodable M] [IsComputableMonoid M] in
private lemma reflTransGen_stepRel_iff_conGen {r : M → M → Prop} (x y : M) :
    Relation.ReflTransGen (stepRel r) x y ↔ conGen r x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact (conGen r).refl x
    | tail _ hstep ih =>
      obtain ⟨a, b, u, v, huv, rfl, rfl⟩ := hstep
      refine (conGen r).trans ih ((conGen r).mul ((conGen r).mul ((conGen r).refl a) ?_)
        ((conGen r).refl b))
      rcases huv with huv | hvu
      · exact ConGen.Rel.of u v huv
      · exact (conGen r).symm (ConGen.Rel.of v u hvu)
  · induction h with
    | of u v huv => exact Relation.ReflTransGen.single ⟨1, 1, u, v, Or.inl huv, by simp, by simp⟩
    | refl _ => exact Relation.ReflTransGen.refl
    | symm hxy ih =>
      clear hxy
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih' =>
        obtain ⟨a, b, u, v, huv, rfl, rfl⟩ := hstep
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨a, b, v, u, huv.symm, rfl, rfl⟩) ih'
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @mul _ x' y' _ _ _ ih₁ ih₂ =>
      refine (ih₁.lift (· * y') fun _ _ ⟨a, b, u, v, huv, h1, h2⟩ ↦
        ⟨a, b * y', u, v, huv, by simp [h1, mul_assoc], by simp [h2, mul_assoc]⟩).trans ?_
      exact ih₂.lift (x' * ·) fun _ _ ⟨a, b, u, v, huv, h1, h2⟩ ↦
        ⟨x' * a, b, u, v, huv, by simp [h1, mul_assoc], by simp [h2, mul_assoc]⟩

private def chainPairs {α : Type*} (x : α) : List α → List (α × α)
  | [] => [] | z :: zs => (x, z) :: chainPairs z zs

private def chainEnd {α : Type*} (x : α) : List α → α
  | [] => x | z :: zs => chainEnd z zs

omit [Primcodable M] [IsComputableMonoid M] in
private lemma exists_chain_iff_reflTransGen {r : M → M → Prop} (x y : M) :
    (∃ zs : List M, (∀ p ∈ chainPairs x zs, stepRel r p.1 p.2) ∧ chainEnd x zs = y) ↔
      Relation.ReflTransGen (stepRel r) x y := by
  constructor
  · rintro ⟨zs, hzs, hend⟩; induction zs generalizing x with
    | nil => cases hend; exact Relation.ReflTransGen.refl
    | cons z zs ih =>
      refine Relation.ReflTransGen.head (hzs (x, z) (by simp [chainPairs])) ?_
      exact ih z (fun p hp ↦ hzs p (by simp [chainPairs, hp])) hend
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], fun _ h ↦ by simp [chainPairs] at h, rfl⟩
    | head hstep _ ih =>
      obtain ⟨zs, hzs, hend⟩ := ih
      exact ⟨_ :: zs, fun p hp ↦ by
        rcases List.mem_cons.mp hp with rfl | hp'; exacts [hstep, hzs p hp'], hend⟩

private lemma rePred_stepRel {r : M → M → Prop} (hr : REPred (fun p : M × M ↦ r p.1 p.2)) :
    REPred (fun p : M × M ↦ stepRel r p.1 p.2) := by
  have hprod : REPred (fun t : (M × M) × (M × M) ↦ r t.2.1 t.2.2 ∨ r t.2.2 t.2.1) :=
    PaperLib.REPred.preimage Computable.snd
      (hr.or (PaperLib.REPred.preimage (Computable.pair Computable.snd Computable.fst) hr))
  have ha : Computable fun t : (M × M) × (M × M) ↦ t.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun t : (M × M) × (M × M) ↦ t.1.2 := Computable.snd.comp Computable.fst
  have hu : Computable fun t : (M × M) × (M × M) ↦ t.2.1 := Computable.fst.comp Computable.snd
  have hv : Computable fun t : (M × M) × (M × M) ↦ t.2.2 := Computable.snd.comp Computable.snd
  refine (PaperLib.REPred.image hprod
    (Computable.pair ((ha.mul hu).mul hb) ((ha.mul hv).mul hb))).of_eq fun ⟨x, y⟩ ↦
      ⟨fun ⟨⟨⟨a, b⟩, ⟨u, v⟩⟩, huv, heq⟩ ↦ ?_,
       fun ⟨a, b, u, v, huv, hx, hy⟩ ↦ ⟨((a, b), (u, v)), huv, Prod.ext hx.symm hy.symm⟩⟩
  rcases Prod.ext_iff.mp heq with ⟨hx, hy⟩; exact ⟨a, b, u, v, huv, hx.symm, hy.symm⟩

omit [Monoid M] [IsComputableMonoid M] in
private lemma primrec_chainPairs : Primrec (fun t : M × List M ↦ chainPairs t.1 t.2) := by
  have hstep : Primrec₂ (fun (_ : M × List M) (p : (List (M × M) × M) × M) ↦
      (p.1.1 ++ [(p.1.2, p.2)], p.2)) :=
    Primrec.to₂ <| Primrec.pair
      (Primrec.list_concat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec (fun t : M × List M ↦
      t.2.foldl (fun (s : List (M × M) × M) a ↦ (s.1 ++ [(s.2, a)], a)) ([], t.1)) :=
    Primrec.list_foldl Primrec.snd
      (Primrec.pair (Primrec.const ([] : List (M × M))) Primrec.fst) hstep
  refine (Primrec.fst.comp hfold).of_eq fun ⟨x, zs⟩ ↦ ?_
  suffices ∀ acc : List (M × M), ∀ x₀ : M,
      zs.foldl (fun (s : List (M × M) × M) a ↦ (s.1 ++ [(s.2, a)], a)) (acc, x₀) =
        (acc ++ chainPairs x₀ zs, chainEnd x₀ zs) from (congrArg Prod.fst (this [] x)).trans rfl
  intro acc x₀; induction zs generalizing acc x₀ with
  | nil => simp [chainPairs, chainEnd]
  | cons _ _ ih => simp [List.foldl_cons, chainPairs, chainEnd, ih, List.append_assoc]

omit [Monoid M] [IsComputableMonoid M] in
private lemma primrec_chainEnd : Primrec (fun t : M × List M ↦ chainEnd t.1 t.2) := by
  refine (Primrec.list_foldl Primrec.snd Primrec.fst (Primrec.snd.comp Primrec.snd).to₂).of_eq
    fun ⟨x, zs⟩ ↦ ?_
  induction zs generalizing x with | nil => rfl | cons z _ ih => exact ih z

/-- In a computable monoid `[IsComputableMonoid M]`, `conGen r` of any c.e. relation `r` is
computably enumerable on `M × M`. -/
theorem rePred_conGen {r : M → M → Prop} (hr : REPred (fun p : M × M ↦ r p.1 p.2)) :
    REPred (fun p : M × M ↦ conGen r p.1 p.2) := by
  have hpairs : REPred (fun t : (M × M) × List M ↦
      ∀ p ∈ chainPairs t.1.1 t.2, stepRel r p.1 p.2) :=
    PaperLib.REPred.forall_mem_list
      (primrec_chainPairs.to_comp.comp
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
      (PaperLib.REPred.preimage Computable.snd (rePred_stepRel hr))
  have htarg : ComputablePred (fun t : (M × M) × List M ↦ chainEnd t.1.1 t.2 = t.1.2) :=
    Computable.computablePred_eq
      (primrec_chainEnd.to_comp.comp
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
      (Computable.snd.comp Computable.fst)
  refine (PaperLib.REPred.exists_primcodable (hpairs.and htarg.to_re)).of_eq fun ⟨x, y⟩ ↦ ?_
  change (∃ zs : List M, (∀ p ∈ chainPairs x zs, stepRel r p.1 p.2) ∧ chainEnd x zs = y) ↔
    conGen r x y
  rw [exists_chain_iff_reflTransGen, reflTransGen_stepRel_iff_conGen]

end Computable
end Con

namespace PresentedMonoid

/-- Equality of words in `PresentedMonoid rels` is c.e. whenever `rels` is c.e. -/
theorem rePred_mk_eq_mk {α : Type*} [Primcodable α]
    {rels : FreeMonoid α → FreeMonoid α → Prop}
    (hrels : REPred (fun p : FreeMonoid α × FreeMonoid α ↦ rels p.1 p.2)) :
    REPred (fun p : FreeMonoid α × FreeMonoid α ↦ mk rels p.1 = mk rels p.2) :=
  (Con.rePred_conGen hrels).of_eq fun ⟨u, v⟩ ↦ ((conGen rels).eq (a := u) (b := v)).symm

/-- Every presented monoid on a finite computable alphabet with c.e. relations is recursively
presented. -/
theorem isRecursivelyPresented {α : Type} [Finite α] [Primcodable α]
    {rels : FreeMonoid α → FreeMonoid α → Prop}
    (hrels : REPred (fun p : FreeMonoid α × FreeMonoid α ↦ rels p.1 p.2)) :
    Monoid.IsRecursivelyPresented (PresentedMonoid rels) :=
  ⟨α, Fintype.ofFinite α, inferInstance, rels, hrels, ⟨MulEquiv.refl _⟩⟩

end PresentedMonoid

section EmbeddingPresentations

private lemma computable_signedStar (α : Type*) [Primcodable α] :
    Computable (FreeMonoid.signedStar : FreeMonoid (α × Bool) → FreeMonoid (α × Bool)) :=
  (FreeMonoid.primrec_ofList.comp <| Primrec.list_reverse.comp <|
    Primrec.list_map FreeMonoid.primrec_toList
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂).to_comp

private def specialPresentedRel {α : Type*} (W : Set (FreeMonoid (α × Bool)))
    (u v : FreeMonoid (α × Bool)) : Prop :=
  wagnerRel α u v ∨ (u ∈ W ∧ v = 1)

private lemma rePred_specialPresentedRel {α : Type*} [Primcodable α]
    {W : Set (FreeMonoid (α × Bool))} (hW : REPred (· ∈ W)) :
    REPred (fun p : FreeMonoid (α × Bool) × FreeMonoid (α × Bool) ↦
      specialPresentedRel W p.1 p.2) := by
  let st : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) := fun x ↦ x * x.signedStar
  have hst : Computable st := Computable.id.mul (computable_signedStar α)
  have hreg : ComputablePred (fun p : FreeMonoid (α × Bool) × FreeMonoid (α × Bool) ↦
      p.1 = p.2 * p.2.signedStar * p.2) :=
    Computable.computablePred_eq Computable.fst ((hst.comp Computable.snd).mul Computable.snd)
  have hcomm_map : Computable (fun t : FreeMonoid (α × Bool) × FreeMonoid (α × Bool) ↦
      (st t.1 * st t.2, st t.2 * st t.1)) :=
    Computable.pair ((hst.comp Computable.fst).mul (hst.comp Computable.snd))
      ((hst.comp Computable.snd).mul (hst.comp Computable.fst))
  have hcomm : REPred (fun p : FreeMonoid (α × Bool) × FreeMonoid (α × Bool) ↦
      ∃ u v : FreeMonoid (α × Bool),
        p.1 = u * u.signedStar * v * v.signedStar ∧
        p.2 = v * v.signedStar * u * u.signedStar) := by
    refine (PaperLib.REPred.image PaperLib.REPred.true hcomm_map).of_eq fun ⟨x, y⟩ ↦
      ⟨fun ⟨⟨u, v⟩, _, heq⟩ ↦ ?_, fun ⟨u, v, h1, h2⟩ ↦ ⟨(u, v), trivial, Prod.ext ?_ ?_⟩⟩
    · rcases Prod.ext_iff.mp heq with ⟨hx, hy⟩
      exact ⟨u, v, hx.symm.trans (by simp [st, mul_assoc]), hy.symm.trans (by simp [st, mul_assoc])⟩
    · simpa only [st, mul_assoc] using h1.symm
    · simpa only [st, mul_assoc] using h2.symm
  have hwagner : REPred (fun p : FreeMonoid (α × Bool) × FreeMonoid (α × Bool) ↦
      wagnerRel α p.1 p.2) := (hreg.to_re.or hcomm).of_eq fun ⟨x, y⟩ ↦ by
    change (x = y * y.signedStar * y ∨ _) ↔ wagnerRel α x y
    rw [wagnerRel_iff]; exact or_congr_left ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨_, hx, hy⟩ ↦ hy ▸ hx⟩
  exact hwagner.or ((PaperLib.REPred.preimage Computable.fst hW).and
    (Computable.snd.computablePred_eq (Computable.const 1)).to_re)

private lemma specialPresented_mk_eq_iff {α : Type*} (W : Set (FreeMonoid (α × Bool)))
    (u v : FreeMonoid (α × Bool)) :
    PresentedMonoid.mk (specialPresentedRel W) u = PresentedMonoid.mk (specialPresentedRel W) v ↔
      SpecialInverseMonoid.mkWord W u = SpecialInverseMonoid.mkWord W v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : conGen (specialPresentedRel W) ≤ Con.ker (SpecialInverseMonoid.mkWord W) :=
      Con.conGen_le.mpr fun x y hxy ↦ by
        rcases hxy with hxy | ⟨hx, rfl⟩
        · exact congrArg (SpecialInverseMonoid.mk W) (FreeInverseMonoid.mk_eq_mk_of_rel hxy)
        · change SpecialInverseMonoid.mkWord W x = SpecialInverseMonoid.mkWord W 1
          rw [SpecialInverseMonoid.mkWord_eq_one_of_mem W hx, map_one]
    exact hle ((@Con.eq _ _ (conGen (specialPresentedRel W)) u v).mp h)
  · let φ₀ : FreeInverseMonoid α →* PresentedMonoid (specialPresentedRel W) :=
      (wagnerCon α).lift (PresentedMonoid.mk (specialPresentedRel W)) <|
        Con.conGen_le.mpr fun _ _ hxy ↦ PresentedMonoid.mk_eq_mk_of_rel (Or.inl hxy)
    let φ : SpecialInverseMonoid W →* PresentedMonoid (specialPresentedRel W) :=
      (conGen (specialInverseRel W)).lift φ₀ <| Con.conGen_le.mpr <| by
        rintro _ _ ⟨w, hw, rfl, rfl⟩; exact PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨hw, rfl⟩)
    exact congrArg φ h

/-- In `SpecialInverseMonoid W` on a `Primcodable α` with c.e. `W`, `mkWord W u = mkWord W v` is
computably enumerable. -/
theorem SpecialInverseMonoid.rePred_mkWord_eq_mkWord {α : Type*} [Primcodable α]
    {W : Set (FreeMonoid (α × Bool))} (hW : REPred (· ∈ W)) :
    REPred (fun p : FreeMonoid (α × Bool) × FreeMonoid (α × Bool) ↦
      SpecialInverseMonoid.mkWord W p.1 = SpecialInverseMonoid.mkWord W p.2) :=
  (PresentedMonoid.rePred_mk_eq_mk (rePred_specialPresentedRel hW)).of_eq
    fun p ↦ specialPresented_mk_eq_iff W p.1 p.2

/-- Every special inverse monoid on a finite alphabet `α` with c.e. `W` is recursively presented. -/
theorem SpecialInverseMonoid.isRecursivelyPresented {α : Type} [Finite α] [Primcodable α]
    {W : Set (FreeMonoid (α × Bool))} (hW : REPred (· ∈ W)) :
    Monoid.IsRecursivelyPresented (SpecialInverseMonoid W) := by
  let f : α × Bool → SpecialInverseMonoid W :=
    fun g ↦ cond g.2 (SpecialInverseMonoid.of W g.1) (star (SpecialInverseMonoid.of W g.1))
  have hlift : FreeMonoid.lift f = SpecialInverseMonoid.mkWord W := by
    refine Monoid.freeMonoid_hom_ext fun ⟨_, b⟩ ↦ by cases b <;> rfl
  refine ⟨α × Bool, Fintype.ofFinite (α × Bool), inferInstance,
    specialPresentedRel W, rePred_specialPresentedRel hW, ⟨?_⟩⟩
  refine (PresentedMonoid.mulEquivOfKer f
    (fun u v huv ↦ by
      rw [hlift]; exact (specialPresented_mk_eq_iff W u v).mp (PresentedMonoid.mk_eq_mk_of_rel huv))
    (hlift.symm ▸ SpecialInverseMonoid.surjective_mkWord W) fun u v huv ↦ by
      rw [hlift] at huv
      exact (@Con.eq _ _ (conGen (specialPresentedRel W)) u v).mp
        ((specialPresented_mk_eq_iff W u v).mpr huv)).symm

private def grpPresentedRel {α : Type*} (R : Set (FreeGroup α))
    (u v : FreeMonoid (α × Bool)) : Prop :=
  (u.signedToFreeGroup = 1 ∧ v = 1) ∨ (u.signedToFreeGroup ∈ R ∧ v = 1)

private lemma conGen_grpPresentedRel_of_eq {α : Type*} (R : Set (FreeGroup α))
    {u v : FreeMonoid (α × Bool)} (h1 : conGen (grpPresentedRel R) (u * v.signedStar) 1) :
    conGen (grpPresentedRel R) u v := by
  have h2 : conGen (grpPresentedRel R) (v.signedStar * v) 1 :=
    ConGen.Rel.of _ _ (Or.inl ⟨by simp, rfl⟩)
  have h3 : conGen (grpPresentedRel R) u (u * (v.signedStar * v)) := by
    simpa only [mul_one] using (conGen (grpPresentedRel R)).mul
      ((conGen (grpPresentedRel R)).refl u) ((conGen (grpPresentedRel R)).symm h2)
  have h4 : conGen (grpPresentedRel R) (u * (v.signedStar * v)) v := by
    simpa only [← mul_assoc, one_mul] using (conGen (grpPresentedRel R)).mul
      h1 ((conGen (grpPresentedRel R)).refl v)
  exact h3.trans h4

private lemma conGen_grpPresentedRel_of_mem_normalClosure {α : Type*} (R : Set (FreeGroup α))
    {w : FreeMonoid (α × Bool)} (hw : w.signedToFreeGroup ∈ Subgroup.normalClosure R) :
    conGen (grpPresentedRel R) w 1 := by
  have hfree : ∀ u v : FreeMonoid (α × Bool), u.signedToFreeGroup = v.signedToFreeGroup →
      conGen (grpPresentedRel R) u v := fun u v huv ↦
    conGen_grpPresentedRel_of_eq R (ConGen.Rel.of _ _ (Or.inl ⟨by simp [huv], rfl⟩))
  have hinv : ∀ u : FreeMonoid (α × Bool),
      conGen (grpPresentedRel R) u 1 → conGen (grpPresentedRel R) u.signedStar 1 := fun u hu ↦ by
    have h2 : conGen (grpPresentedRel R) (u.signedStar * u) u.signedStar := by
      simpa only [mul_one] using (conGen (grpPresentedRel R)).mul
        ((conGen (grpPresentedRel R)).refl u.signedStar) hu
    exact h2.symm.trans (ConGen.Rel.of _ _ (Or.inl ⟨by simp, rfl⟩))
  let K : Subgroup (FreeGroup α) :=
    { carrier := {g | ∀ u : FreeMonoid (α × Bool),
        u.signedToFreeGroup = g → conGen (grpPresentedRel R) u 1}
      one_mem' := fun u hu ↦ ConGen.Rel.of u 1 (Or.inl ⟨hu, rfl⟩)
      mul_mem' := fun {a b} ha hb u hu ↦ by
        classical
        let wa := FreeMonoid.ofList (FreeGroup.toWord a)
        let wb := FreeMonoid.ofList (FreeGroup.toWord b)
        have hwa : wa.signedToFreeGroup = a := FreeGroup.mk_toWord
        have hwb : wb.signedToFreeGroup = b := FreeGroup.mk_toWord
        have hprod : conGen (grpPresentedRel R) (wa * wb) (1 * 1) :=
          (conGen (grpPresentedRel R)).mul (ha wa hwa) (hb wb hwb)
        rw [one_mul] at hprod
        exact (hfree u (wa * wb) (by simp [hu, hwa, hwb])).trans hprod
      inv_mem' := fun {a} ha u hu ↦ by
        classical
        let wa := FreeMonoid.ofList (FreeGroup.toWord a)
        have hwa : wa.signedToFreeGroup = a := FreeGroup.mk_toWord
        exact (hfree u wa.signedStar (by simp [hu, hwa])).trans (hinv wa (ha wa hwa)) }
  have hK_norm : K.Normal := ⟨fun n hn g u hu ↦ by
    classical
    let wn := FreeMonoid.ofList (FreeGroup.toWord n)
    let wg := FreeMonoid.ofList (FreeGroup.toWord g)
    have hwn : wn.signedToFreeGroup = n := FreeGroup.mk_toWord
    have hwg : wg.signedToFreeGroup = g := FreeGroup.mk_toWord
    have h1 : conGen (grpPresentedRel R) (wg * wn * wg.signedStar) (wg * 1 * wg.signedStar) :=
      (conGen (grpPresentedRel R)).mul
        ((conGen (grpPresentedRel R)).mul ((conGen (grpPresentedRel R)).refl wg) (hn wn hwn))
        ((conGen (grpPresentedRel R)).refl wg.signedStar)
    rw [mul_one] at h1
    exact ((hfree u (wg * wn * wg.signedStar) (by simp [hu, hwg, hwn])).trans h1).trans
      (ConGen.Rel.of _ _ (Or.inl ⟨by simp, rfl⟩))⟩
  have hsub : Subgroup.normalClosure R ≤ K :=
    Subgroup.normalClosure_le_normal fun _ hr _ hu ↦ ConGen.Rel.of _ 1 (Or.inr ⟨hu ▸ hr, rfl⟩)
  exact hsub hw w rfl

/-- Every presented group `PresentedGroup R` on a finite alphabet `α` with a c.e. relator set `R`
is recursively presented as a monoid. -/
theorem PresentedGroup.isRecursivelyPresented {α : Type} [Finite α] [Primcodable α]
    {R : Set (FreeGroup α)} (hR : REPred (· ∈ R)) :
    Monoid.IsRecursivelyPresented (PresentedGroup R) := by
  have hto : Computable (FreeMonoid.signedToFreeGroup (α := α)) := by
    have hcons : Computable₂ (fun (p : α × Bool) (acc : List (FreeGroup α)) ↦
        (cond p.2 (FreeGroup.of p.1) (FreeGroup.of p.1)⁻¹) :: acc) :=
      Computable₂.mk <| Computable.list_cons.comp
        (Computable.cond (Computable.snd.comp Computable.fst)
          (FreeGroup.computable_of.comp (Computable.fst.comp Computable.fst))
          (computable_inv.comp
            (FreeGroup.computable_of.comp (Computable.fst.comp Computable.fst)))) Computable.snd
    have hmap : Computable (fun w : FreeMonoid (α × Bool) ↦
        w.toList.map (fun p : α × Bool ↦ cond p.2 (FreeGroup.of p.1) (FreeGroup.of p.1)⁻¹)) :=
      ((Computable.list_foldr hcons ([] : List (FreeGroup α))).comp
        FreeMonoid.primrec_toList.to_comp).of_eq fun w ↦ by
          generalize w.toList = l; induction l with | nil => rfl | cons _ _ _ => simp
    exact (Computable.list_prod hmap).of_eq fun w ↦ by
      change (w.toList.map fun p ↦ cond p.2 (FreeGroup.of p.1) (FreeGroup.of p.1)⁻¹).prod =
        FreeGroup.mk w.toList
      induction w.toList with
      | nil => rfl
      | cons g gs ih =>
        rcases g with ⟨a, b⟩
        rw [List.map_cons, List.prod_cons, ih,
          show FreeGroup.mk ((a, b) :: gs) = FreeGroup.mk [(a, b)] * FreeGroup.mk gs from rfl]
        cases b <;> rfl
  have hrels : REPred (fun p : FreeMonoid (α × Bool) × FreeMonoid (α × Bool) ↦
      grpPresentedRel R p.1 p.2) :=
    ((((hto.comp Computable.fst).computablePred_eq (Computable.const 1)).to_re.or
      (PaperLib.REPred.preimage (hto.comp Computable.fst) hR)).and
      (Computable.snd.computablePred_eq (Computable.const 1)).to_re).of_eq fun ⟨_, _⟩ ↦ by
      simp only [grpPresentedRel]; tauto
  let f : α × Bool → PresentedGroup R :=
    fun g ↦ cond g.2 (PresentedGroup.of g.1) (PresentedGroup.of g.1)⁻¹
  have hlift : ∀ w : FreeMonoid (α × Bool),
      FreeMonoid.lift f w = PresentedGroup.mk R w.signedToFreeGroup := fun w ↦ by
    suffices ∀ xs : List (α × Bool),
        FreeMonoid.lift f (.ofList xs) = PresentedGroup.mk R (FreeGroup.mk xs) from this w.toList
    intro xs; induction xs with
    | nil => simp only [FreeMonoid.ofList_nil, map_one]; rfl
    | cons g xs ih =>
      rcases g with ⟨a, b⟩
      rw [show FreeMonoid.ofList ((a, b) :: xs) = FreeMonoid.of (a, b) * .ofList xs from rfl,
        map_mul, ih, show FreeGroup.mk ((a, b) :: xs) = FreeGroup.mk [(a, b)] * FreeGroup.mk xs
          from rfl, map_mul]
      cases b <;> rfl
  refine ⟨α × Bool, Fintype.ofFinite (α × Bool), inferInstance, grpPresentedRel R, hrels, ⟨?_⟩⟩
  refine (PresentedMonoid.mulEquivOfKer f
    (fun u v huv ↦ by
      rw [hlift u, hlift v]
      rcases huv with ⟨hu1, rfl⟩ | ⟨huR, rfl⟩
      · simp [hu1]
      · simp only [map_one]
        exact (QuotientGroup.eq_one_iff u.signedToFreeGroup).mpr
          (Subgroup.subset_normalClosure huR))
    (fun g ↦ by
      classical
      obtain ⟨fg, rfl⟩ := Quotient.mk_surjective g
      refine ⟨FreeMonoid.ofList (FreeGroup.toWord fg), ?_⟩
      change FreeMonoid.lift f (.ofList (FreeGroup.toWord fg)) = PresentedGroup.mk R fg
      rw [hlift, FreeMonoid.signedToFreeGroup_def, FreeMonoid.toList_ofList, FreeGroup.mk_toWord])
    (fun u v huv ↦ by
      rw [hlift u, hlift v] at huv
      refine conGen_grpPresentedRel_of_eq R (conGen_grpPresentedRel_of_mem_normalClosure R ?_)
      rw [map_mul, FreeMonoid.toFreeGroup_signedStar]
      exact QuotientGroup.eq_iff_div_mem.mp huv)).symm

/-- **Finitely generated submonoid embedding theorem**: if a finitely generated monoid `S` injects
into a recursively presented monoid `M`, then `S` is recursively presented. -/
theorem Monoid.isRecursivelyPresented_of_fg_embedding {S : Type u} {M : Type v}
    [Monoid S] [Monoid M] (hFG : Monoid.FG S) (hM : Monoid.IsRecursivelyPresented M)
    (ι : S →* M) (hι : Function.Injective ι) : Monoid.IsRecursivelyPresented S := by
  rcases hM with ⟨α, _, hpα, rels, hrels, ⟨eM⟩⟩
  let _ : Primcodable α := hpα; obtain ⟨T, hT⟩ := hFG
  let n : ℕ := Fintype.card {x : S // x ∈ T}
  let eγ : Fin n ≃ {x : S // x ∈ T} := (Fintype.equivFin {x : S // x ∈ T}).symm
  let f : Fin n → S := fun b ↦ (eγ b).val
  have hsurj : Function.Surjective (FreeMonoid.lift f) := fun s ↦ by
    have hle : Subsemigroup.closure (T : Set S) ≤ (Submonoid.closure (T : Set S)).toSubsemigroup :=
      Subsemigroup.closure_le.mpr Submonoid.subset_closure
    have hs : s ∈ Submonoid.closure (T : Set S) := hle (by rw [hT]; exact Subsemigroup.mem_top s)
    induction hs using Submonoid.closure_induction with
    | mem x hx => exact ⟨FreeMonoid.of (eγ.symm ⟨x, hx⟩), by simp [f]⟩
    | one => exact ⟨1, map_one _⟩
    | mul _ _ _ _ ihx ihy =>
      obtain ⟨wx, hwx⟩ := ihx; obtain ⟨wy, hwy⟩ := ihy
      exact ⟨wx * wy, by rw [map_mul, hwx, hwy]⟩
  let L : List (FreeMonoid α) := (List.finRange n).map fun b ↦ Quotient.out (eM (ι (f b)))
  let g : Fin n → FreeMonoid α := fun b ↦ L.getD b.val 1
  have hg_mk : ∀ b : Fin n, PresentedMonoid.mk rels (g b) = eM (ι (f b)) := fun b ↦ by
    have hg_eq : g b = Quotient.out (eM (ι (f b))) := by
      change L.getD b.val 1 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
      simp [List.getElem_finRange]
    exact hg_eq ▸ Quotient.out_eq (eM (ι (f b)))
  have hg_comp : Computable (FreeMonoid.lift g) := by
    have hg_prim : Primrec g := ((Primrec.list_getD (α := FreeMonoid α) 1).comp
      (Primrec.const L) Primrec.fin_val).of_eq fun _ ↦ rfl
    have hmap : Computable (fun w : FreeMonoid (Fin n) ↦ w.toList.map g) :=
      ((Primrec.list_map FreeMonoid.primrec_toList
        (hg_prim.comp Primrec.snd).to₂).to_comp).of_eq fun _ ↦ rfl
    exact (Computable.list_prod hmap).of_eq fun w ↦ by
      suffices ∀ xs : List (Fin n), (xs.map g).prod = FreeMonoid.lift g (.ofList xs) from
        this w.toList
      intro xs; induction xs with
      | nil => rfl
      | cons b xs ih =>
        rw [List.map_cons, List.prod_cons, ih,
          show FreeMonoid.ofList (b :: xs) = FreeMonoid.of b * .ofList xs from rfl, map_mul,
          FreeMonoid.lift_eval_of]
  let relsS : FreeMonoid (Fin n) → FreeMonoid (Fin n) → Prop :=
    fun u v ↦ PresentedMonoid.mk rels (FreeMonoid.lift g u) =
      PresentedMonoid.mk rels (FreeMonoid.lift g v)
  have hrelsS : REPred (fun p : FreeMonoid (Fin n) × FreeMonoid (Fin n) ↦ relsS p.1 p.2) :=
    PaperLib.REPred.preimage
      (Computable.pair (hg_comp.comp Computable.fst) (hg_comp.comp Computable.snd))
      (PresentedMonoid.rePred_mk_eq_mk hrels)
  have hlift : ∀ w : FreeMonoid (Fin n),
      PresentedMonoid.mk rels (FreeMonoid.lift g w) = eM (ι (FreeMonoid.lift f w)) := fun w ↦ by
    suffices ∀ xs : List (Fin n),
        PresentedMonoid.mk rels (FreeMonoid.lift g (.ofList xs)) =
          eM (ι (FreeMonoid.lift f (.ofList xs))) from this w.toList
    intro xs; induction xs with
    | nil => simp only [FreeMonoid.ofList_nil, map_one]
    | cons b xs ih =>
      rw [show FreeMonoid.ofList (b :: xs) = FreeMonoid.of b * .ofList xs from rfl,
        map_mul, map_mul, FreeMonoid.lift_eval_of, hg_mk b, ih, map_mul, map_mul,
        FreeMonoid.lift_eval_of, ← map_mul, ← map_mul]
  have heq : ∀ u v : FreeMonoid (Fin n),
      FreeMonoid.lift f u = FreeMonoid.lift f v ↔ conGen relsS u v := fun u v ↦
    ⟨fun h ↦ ConGen.Rel.of u v (by simp only [relsS, hlift, h]), fun h ↦ by
      induction h with
      | of x y hxy => exact hι (eM.injective (by rw [← hlift x, ← hlift y]; exact hxy))
      | refl => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | mul _ _ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂]⟩
  exact ⟨Fin n, inferInstance, inferInstance, relsS, hrelsS, ⟨(PresentedMonoid.mulEquivOfKer f
    (fun u v huv ↦ hι (eM.injective (by rw [← hlift u, ← hlift v]; exact huv)))
    hsurj (fun u v h ↦ (heq u v).mp h)).symm⟩⟩

/-- Every finitely generated submonoid of a recursively presented monoid is recursively
presented. -/
theorem Submonoid.isRecursivelyPresented_of_fg {M : Type u} [Monoid M]
    (hM : Monoid.IsRecursivelyPresented M) (S : Submonoid M) (hS : Monoid.FG S) :
    Monoid.IsRecursivelyPresented S :=
  Monoid.isRecursivelyPresented_of_fg_embedding hS hM S.subtype Subtype.val_injective

end EmbeddingPresentations

/-! ### 3. `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- The free monogenic monoid `Multiplicative ℕ` is finitely presented. -/
theorem isFinitelyPresented_multiplicative_nat : Monoid.IsFinitelyPresented (Multiplicative ℕ) := by
  refine ⟨Unit, inferInstance, (fun _ _ ↦ False), Set.finite_empty, ⟨?_⟩⟩
  let lenHom : FreeMonoid Unit →* Multiplicative ℕ := FreeMonoid.lift fun _ ↦ Multiplicative.ofAdd 1
  have hlen : ∀ w : FreeMonoid Unit, lenHom w = Multiplicative.ofAdd w.toList.length := fun w ↦ by
    suffices ∀ xs : List Unit,
        lenHom (FreeMonoid.ofList xs) = Multiplicative.ofAdd xs.length from this w.toList
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih =>
      rw [show FreeMonoid.ofList (_ :: xs) = FreeMonoid.of () * .ofList xs from rfl,
        map_mul, ih, FreeMonoid.lift_eval_of, List.length_cons, ← ofAdd_add, Nat.add_comm 1]
  let invHom : PresentedMonoid (fun (_ _ : FreeMonoid Unit) ↦ False) →* Multiplicative ℕ :=
    (conGen fun _ _ ↦ False).lift lenHom (Con.conGen_le.mpr fun _ _ h ↦ False.elim h)
  have hmk : ∀ w : FreeMonoid Unit, invHom (PresentedMonoid.mk _ w) = lenHom w :=
    fun w ↦ Con.lift_coe (c := conGen fun _ _ ↦ False) (H := _) w
  refine (
    { toFun := fun x ↦ PresentedMonoid.mk _ (FreeMonoid.of () ^ Multiplicative.toAdd x)
      invFun := invHom
      left_inv := fun x ↦ by
        dsimp only; rw [hmk, map_pow, FreeMonoid.lift_eval_of, ← ofAdd_nsmul, smul_eq_mul, mul_one,
          ofAdd_toAdd]
      right_inv := fun y ↦ by
        obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
        change PresentedMonoid.mk _ (FreeMonoid.of () ^
          Multiplicative.toAdd (invHom (PresentedMonoid.mk _ w))) = PresentedMonoid.mk _ w
        rw [hmk, hlen, toAdd_ofAdd]
        have hw : w = FreeMonoid.of () ^ w.toList.length := by
          suffices ∀ xs : List Unit, FreeMonoid.ofList xs = FreeMonoid.of () ^ xs.length from
            this w.toList
          intro xs; induction xs with
          | nil => rfl
          | cons u xs ih =>
            rcases u with ⟨⟩
            rw [show FreeMonoid.ofList (() :: xs) = FreeMonoid.of () * .ofList xs from rfl,
              ih, List.length_cons, pow_succ']
        exact congrArg (PresentedMonoid.mk _) hw.symm
      map_mul' := fun x y ↦ by simp only [toAdd_mul, pow_add, map_mul] })

/-- `Multiplicative ℕ` is group-embeddable (via `Multiplicative ℕ →* Multiplicative ℤ`). -/
theorem isGroupEmbeddable_multiplicative_nat : Monoid.IsGroupEmbeddable (Multiplicative ℕ) :=
  ⟨Multiplicative ℤ, inferInstance,
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x : ℕ) : ℤ)
      map_one' := rfl
      map_mul' := fun x y ↦ by simp only [toAdd_mul, Nat.cast_add, ofAdd_add] },
    fun _ _ h ↦ Multiplicative.toAdd.injective (Int.ofNat.inj (Multiplicative.ofAdd.injective h))⟩

/-- `Multiplicative ℕ` is finitely right-cancellatively presented. -/
theorem isFinitelyRCPresented_multiplicative_nat :
    Monoid.IsFinitelyRCPresented (Multiplicative ℕ) :=
  isFinitelyPresented_multiplicative_nat.isFinitelyRCPresented (Multiplicative ℕ)
    (isGroupEmbeddable_multiplicative_nat.isRightCancelMul (Multiplicative ℕ))

/-- Every finite right-cancellative monoid is left cancellative and group-embeddable. -/
theorem IsRightCancelMul.isGroupEmbeddable_of_finite {M : Type u}
    [Finite M] [Monoid M] [IsRightCancelMul M] : Monoid.IsGroupEmbeddable M := by
  have hinv : ∀ a : M, ∃ b : M, b * a = 1 :=
    fun a ↦ Finite.injective_iff_surjective.mp (fun _ _ h ↦ mul_right_cancel h) 1
  choose inv hinv_left using hinv
  exact ⟨M, { inv := inv, inv_mul_cancel := hinv_left }, MonoidHom.id M, Function.injective_id⟩

/-- A concrete 3-element monoid on `Fin 3` with `0 = 1` and `x * y = x` for `x ≠ 0`. -/
structure Fin3NonCancelMonoid where
  /-- Underlying `Fin 3` element. -/
  val : Fin 3
  deriving DecidableEq

namespace Fin3NonCancelMonoid
instance instMonoid : Monoid Fin3NonCancelMonoid where
  one := ⟨0⟩; mul x y := if x.val = 0 then y else x
  mul_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  one_mul := by rintro ⟨y⟩; fin_cases y <;> rfl
  mul_one := by rintro ⟨x⟩; fin_cases x <;> rfl

instance instNontrivial : Nontrivial Fin3NonCancelMonoid := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Witness on `Fin3NonCancelMonoid` (`Fin 3`) showing failure of left cancellation
(`1 * 1 = 1 * 2` with `1 ≠ 2`) and hence failure of group-embeddability. -/
theorem not_isGroupEmbeddable :
    (∃ a b c : Fin3NonCancelMonoid, a * b = a * c ∧ b ≠ c) ∧
      ¬ Monoid.IsGroupEmbeddable Fin3NonCancelMonoid := by
  refine ⟨⟨⟨1⟩, ⟨1⟩, ⟨2⟩, rfl, by decide⟩, fun h ↦ ?_⟩
  have hcancel : IsCancelMul Fin3NonCancelMonoid := h.isCancelMul Fin3NonCancelMonoid
  exact absurd (congrArg Fin3NonCancelMonoid.val
    (@mul_left_cancel Fin3NonCancelMonoid _ hcancel.toIsLeftCancelMul ⟨1⟩ ⟨1⟩ ⟨2⟩ rfl)) (by decide)
end Fin3NonCancelMonoid

/-- A concrete 3-element left-zero semigroup on `Fin 3` (`x * y = x`). -/
structure Fin3LeftZeroSemigroup where
  /-- Underlying `Fin 3` element. -/
  val : Fin 3
  deriving DecidableEq

namespace Fin3LeftZeroSemigroup
instance instSemigroup : Semigroup Fin3LeftZeroSemigroup where mul x _ := x; mul_assoc _ _ _ := rfl

instance instNontrivial : Nontrivial Fin3LeftZeroSemigroup := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

instance instIsRightCancelMul : IsRightCancelMul Fin3LeftZeroSemigroup where
  mul_right_cancel _ _ _ h := h

/-- `Fin3LeftZeroSemigroup` is right cancellative yet fails left cancellation. -/
theorem spec :
    IsRightCancelMul Fin3LeftZeroSemigroup ∧
      (∃ a b c : Fin3LeftZeroSemigroup, a * b = a * c ∧ b ≠ c) :=
  ⟨inferInstance, ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, rfl, by decide⟩⟩
end Fin3LeftZeroSemigroup

/-- The monoid of injective self-maps `ℕ → ℕ` under reverse composition `(f * g) n = g (f n)`. -/
def InjNatEndo : Type := {f : ℕ → ℕ // Function.Injective f}

namespace InjNatEndo
lemma def_eq : InjNatEndo = {f : ℕ → ℕ // Function.Injective f} := rfl

instance instMonoid : Monoid InjNatEndo where
  one := ⟨id, Function.injective_id⟩; mul f g := ⟨g.val ∘ f.val, g.property.comp f.property⟩
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl

instance instNontrivial : Nontrivial InjNatEndo :=
  ⟨⟨1, ⟨Nat.succ, Nat.succ_injective⟩, fun h ↦
    Nat.zero_ne_add_one 0 (congrArg (fun f : InjNatEndo ↦ f.val 0) h)⟩⟩

instance instIsRightCancelMul : IsRightCancelMul InjNatEndo where
  mul_right_cancel a _ _ heq := Subtype.ext <| funext fun n ↦
    a.property (congrArg (fun k : InjNatEndo ↦ k.val n) heq)

/-- `InjNatEndo` is right cancellative yet fails left cancellation (`a * b = a * c` with `b ≠ c`)
and hence is not group-embeddable. -/
theorem not_isGroupEmbeddable :
    (∃ a b c : InjNatEndo, a * b = a * c ∧ b ≠ c) ∧ ¬ Monoid.IsGroupEmbeddable InjNatEndo := by
  let a : InjNatEndo := ⟨fun n ↦ 2 * n, fun _ _ h ↦ by dsimp only at h; omega⟩
  let b : InjNatEndo := 1
  let c : InjNatEndo := ⟨fun n ↦ if n = 1 then 3 else if n = 3 then 1 else n, fun m n h ↦ by
    dsimp only at h; split_ifs at h with hm1 hm3 hn1 hn3 <;> omega⟩
  have habc : a * b = a * c := Subtype.ext <| funext fun n ↦ by
    change 2 * n = if 2 * n = 1 then 3 else if 2 * n = 3 then 1 else 2 * n
    split_ifs <;> omega
  have hbc : b ≠ c := fun h ↦ by
    have hval : (1 : ℕ) = 3 := congrArg (fun k : InjNatEndo ↦ k.val 1) h; omega
  refine ⟨⟨a, b, c, habc, hbc⟩, fun h ↦ ?_⟩
  have : IsCancelMul InjNatEndo := h.isCancelMul InjNatEndo; exact hbc (mul_left_cancel habc)
end InjNatEndo

end Witnesses
end
