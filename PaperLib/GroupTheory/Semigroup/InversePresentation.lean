module

public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Inverse Monoid Presentations and Right-Unit Submonoids

Foundations for free inverse monoids, inverse and special inverse monoid presentations, the
Ivanov–Margolis–Meakin prefix characterization of right-unit submonoids, free-reduction invariance
for right units, and bicyclic special inverse monoid witnesses.

## Main declarations

- `FreeMonoid.signedStar`, `FreeMonoid.signedToFreeGroup`, `wagnerRel`, `wagnerCon`,
  `FreeInverseMonoid`, `FreeInverseMonoid.mk`, `FreeInverseMonoid.of`, `FreeInverseMonoid.lift`,
  `FreeInverseMonoid.liftEquiv`, `FreeInverseMonoid.hom_ext`, `FreeInverseMonoid.toFreeGroup`.
- `PresentedInverseMonoid`, `PresentedInverseMonoid.mk`, `PresentedInverseMonoid.mkWord`,
  `PresentedInverseMonoid.of`, `PresentedInverseMonoid.lift`, `PresentedInverseMonoid.liftEquiv`,
  `PresentedInverseMonoid.hom_ext`, `PresentedInverseMonoid.mk_eq_mk_of_rel`.
- `SpecialInverseMonoid`, `SpecialInverseMonoid.mkWord`, `SpecialInverseMonoid.of`,
  `SpecialInverseMonoid.lift`, `SpecialInverseMonoid.liftEquiv`, `SpecialInverseMonoid.hom_ext`,
  `SpecialInverseMonoid.mkWord_eq_one_of_mem`, `SpecialInverseMonoid.toPresentedGroup`,
  `SpecialInverseMonoid.toGroup`.
- `Monoid.mem_rightUnitSubmonoid_of_mul_right`,
  `InverseMonoid.mul_mul_star_eq_left_of_mem_rightUnitSubmonoid`,
  `InverseMonoid.evalSignedWord_eq_reduce_of_mem_rightUnitSubmonoid`,
  `SpecialInverseMonoid.rightUnitSubmonoid_eq_closure_prefixes`.
- `bicyclicSpecialRel`, `bicyclicSpecialMulEquiv`,
  `star_of_notMem_rightUnitSubmonoid_bicyclicSpecial`.

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### 1. Signed-Word Involution and Free Inverse Monoids -/

namespace FreeMonoid
variable {α : Type u}

/-- Formal word involution on `FreeMonoid (α × Bool)`, reversing and flipping every polarity bit. -/
def signedStar (w : FreeMonoid (α × Bool)) : FreeMonoid (α × Bool) :=
  ofList (FreeGroup.invRev w.toList)

lemma signedStar_def (w : FreeMonoid (α × Bool)) :
    w.signedStar = ofList (FreeGroup.invRev w.toList) := rfl

@[simp, grind =] lemma toList_signedStar (w : FreeMonoid (α × Bool)) :
    w.signedStar.toList = FreeGroup.invRev w.toList := rfl

@[simp, grind =] lemma signedStar_one : signedStar (1 : FreeMonoid (α × Bool)) = 1 := rfl

@[simp, grind =] lemma signedStar_of (p : α × Bool) :
    (of p).signedStar = of (p.1, !p.2) := by simp [signedStar_def, FreeGroup.invRev]

@[simp, grind =] lemma signedStar_mul (u v : FreeMonoid (α × Bool)) :
    (u * v).signedStar = v.signedStar * u.signedStar := by
  simp only [signedStar_def, toList_mul, FreeGroup.invRev_append, ofList_append]

@[simp, grind =] lemma signedStar_signedStar (w : FreeMonoid (α × Bool)) :
    w.signedStar.signedStar = w := by simp [signedStar_def, FreeGroup.invRev_invRev]

/-- Canonical homomorphism `FreeMonoid (α × Bool) →* FreeGroup α` sending `(a, true) ↦ a`,
`(a, false) ↦ a⁻¹`. -/
def signedToFreeGroup : FreeMonoid (α × Bool) →* FreeGroup α where
  toFun w := FreeGroup.mk w.toList; map_one' := rfl; map_mul' _ _ := rfl

lemma signedToFreeGroup_def (w : FreeMonoid (α × Bool)) :
    w.signedToFreeGroup = FreeGroup.mk w.toList := rfl

@[simp, grind =] lemma signedToFreeGroup_of (a : α) (b : Bool) :
    (of (a, b)).signedToFreeGroup = cond b (FreeGroup.of a) (FreeGroup.of a)⁻¹ := by cases b <;> rfl

@[simp, grind =] lemma toFreeGroup_signedStar (w : FreeMonoid (α × Bool)) :
    w.signedStar.signedToFreeGroup = w.signedToFreeGroup⁻¹ := rfl

end FreeMonoid

/-- Defining Wagner relation on `FreeMonoid (α × Bool)`: regularity `u * u† * u ~ u` and
idempotent commutation `u * u† * v * v† ~ v * v† * u * u†`. -/
inductive wagnerRel (α : Type u) : FreeMonoid (α × Bool) → FreeMonoid (α × Bool) → Prop
  | regular (u : FreeMonoid (α × Bool)) : wagnerRel α (u * u.signedStar * u) u
  | idemp_comm (u v : FreeMonoid (α × Bool)) :
      wagnerRel α (u * u.signedStar * v * v.signedStar) (v * v.signedStar * u * u.signedStar)

/-- Characterization of `wagnerRel α`. -/
theorem wagnerRel_iff {α : Type u} {x y : FreeMonoid (α × Bool)} :
    wagnerRel α x y ↔ (∃ u, x = u * u.signedStar * u ∧ y = u) ∨
      (∃ u v, x = u * u.signedStar * v * v.signedStar ∧
        y = v * v.signedStar * u * u.signedStar) := by
  constructor
  · rintro (_ | _); exacts [.inl ⟨_, rfl, rfl⟩, .inr ⟨_, _, rfl, rfl⟩]
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩)
    exacts [wagnerRel.regular _, wagnerRel.idemp_comm _ _]

/-- The Wagner congruence `conGen (wagnerRel α)` on `FreeMonoid (α × Bool)`. -/
def wagnerCon (α : Type u) : Con (FreeMonoid (α × Bool)) := conGen (wagnerRel α)

lemma wagnerCon_def (α : Type u) : wagnerCon α = conGen (wagnerRel α) := rfl

/-- The Wagner congruence is invariant under `FreeMonoid.signedStar`. -/
theorem wagnerCon_signedStar {α : Type u} {u v : FreeMonoid (α × Bool)}
    (h : wagnerCon α u v) : wagnerCon α u.signedStar v.signedStar := by
  induction h with
  | of _ y hxy =>
    cases hxy with
    | regular =>
      exact ConGen.Rel.of _ _ <| by
        simpa only [FreeMonoid.signedStar_mul, FreeMonoid.signedStar_signedStar, mul_assoc] using
          wagnerRel.regular y.signedStar
    | idemp_comm a b =>
      simp only [FreeMonoid.signedStar_mul, FreeMonoid.signedStar_signedStar, mul_assoc]
      exact ConGen.Rel.of _ _ (by simpa [mul_assoc] using wagnerRel.idemp_comm b a)
  | refl x => exact (wagnerCon α).refl x.signedStar
  | symm _ ih => exact (wagnerCon α).symm ih
  | trans _ _ ih₁ ih₂ => exact (wagnerCon α).trans ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [FreeMonoid.signedStar_mul, FreeMonoid.signedStar_mul]; exact (wagnerCon α).mul ih₂ ih₁

/-- The *free inverse monoid* on `α`, defined as `(wagnerCon α).Quotient`. -/
def FreeInverseMonoid (α : Type u) : Type u := (wagnerCon α).Quotient

namespace FreeInverseMonoid
variable {α : Type u}

lemma def_eq (α : Type u) : FreeInverseMonoid α = (wagnerCon α).Quotient := rfl

/-- Auxiliary `Monoid` instance on `FreeInverseMonoid α`. -/
@[instance_reducible] def instMonoidAux (α : Type u) : Monoid (FreeInverseMonoid α) :=
  inferInstanceAs (Monoid (wagnerCon α).Quotient)
attribute [local instance] instMonoidAux

/-- The canonical quotient homomorphism `FreeMonoid (α × Bool) →* FreeInverseMonoid α`. -/
def mk : FreeMonoid (α × Bool) →* FreeInverseMonoid α := (wagnerCon α).mk'

lemma mk_def : (mk : FreeMonoid (α × Bool) →* FreeInverseMonoid α) = (wagnerCon α).mk' := rfl

/-- Surjectivity of `FreeInverseMonoid.mk`. -/
theorem surjective_mk : Function.Surjective (mk : FreeMonoid (α × Bool) → FreeInverseMonoid α) :=
  Quotient.mk_surjective

/-- Induction principle for `FreeInverseMonoid α`. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : FreeInverseMonoid α → Prop} (x : FreeInverseMonoid α)
    (h : ∀ w : FreeMonoid (α × Bool), motive (mk w)) : motive x := by
  obtain ⟨w, rfl⟩ := surjective_mk x; exact h w

@[simp, grind =] theorem mk_eq_mk_iff {u v : FreeMonoid (α × Bool)} :
    mk u = mk v ↔ wagnerCon α u v := (wagnerCon α).eq

/-- Relation membership implies equality in `FreeInverseMonoid α`. -/
theorem mk_eq_mk_of_rel {u v : FreeMonoid (α × Bool)} (h : wagnerRel α u v) : mk u = mk v :=
  mk_eq_mk_iff.mpr (ConGen.Rel.of u v h)

/-- Auxiliary `Star` instance on `FreeInverseMonoid α` induced by `FreeMonoid.signedStar`. -/
@[instance_reducible] def instStarAux (α : Type u) : Star (FreeInverseMonoid α) where
  star := Quotient.lift (fun w ↦ mk w.signedStar) fun _ _ h ↦
    mk_eq_mk_iff.mpr (wagnerCon_signedStar h)
attribute [local instance] instStarAux

/-- Auxiliary `InvolutiveStar` instance on `FreeInverseMonoid α`. -/
@[instance_reducible] def instInvolutiveStarAux (α : Type u) :
    InvolutiveStar (FreeInverseMonoid α) where
  star_involutive x := by induction x with | h w => change mk w.signedStar.signedStar = mk w; simp
attribute [local instance] instInvolutiveStarAux

/-- Auxiliary `StarMul` instance on `FreeInverseMonoid α`. -/
@[instance_reducible] def instStarMulAux (α : Type u) : StarMul (FreeInverseMonoid α) where
  star_mul x y := by
    induction x with | h u => induction y with | h v =>
      change mk (u * v).signedStar = mk v.signedStar * mk u.signedStar
      rw [FreeMonoid.signedStar_mul, map_mul]
attribute [local instance] instStarMulAux

/-- Auxiliary `InverseSemigroup` instance on `FreeInverseMonoid α`. -/
@[instance_reducible] def instInverseSemigroupAux (α : Type u) :
    InverseSemigroup (FreeInverseMonoid α) where
  mul_star_mul_self x := by induction x with | h w => exact mk_eq_mk_of_rel (wagnerRel.regular w)
  comm_of_idempotent {e f} he hf := by
    have hreg : ∀ x : FreeInverseMonoid α, x * star x * x = x := fun x ↦ by
      induction x with | h w => exact mk_eq_mk_of_rel (wagnerRel.regular w)
    have hcomm : ∀ x y : FreeInverseMonoid α,
        (x * star x) * (y * star y) = (y * star y) * (x * star x) := fun x y ↦ by
      induction x with | h u => induction y with | h v =>
        change mk (u * u.signedStar) * mk (v * v.signedStar) =
          mk (v * v.signedStar) * mk (u * u.signedStar)
        rw [← map_mul, ← map_mul]
        exact mk_eq_mk_of_rel (by simpa only [mul_assoc] using wagnerRel.idemp_comm u v)
    have hrep : ∀ a : FreeInverseMonoid α, IsIdempotentElem a →
        a = a * star a * (star a * star (star a)) := fun a ha ↦ by
      calc a = a * star a * a := (hreg a).symm
        _ = a * star (a * a) * a := by rw [ha.eq]
        _ = a * star a * (star a * star (star a)) := by rw [star_mul, star_star]; simp [mul_assoc]
    have hswap : ∀ a b : FreeInverseMonoid α,
        (a * star a * (star a * star (star a))) * (b * star b) =
          (b * star b) * (a * star a * (star a * star (star a))) := fun a b ↦ by
      rw [mul_assoc (a * star a), hcomm (star a) b, ← mul_assoc (a * star a), hcomm a b,
        mul_assoc (b * star b)]
    rw [hrep e he, hrep f hf, ← mul_assoc, hswap e f, mul_assoc (f * star f), hswap e (star f),
      ← mul_assoc]

/-- Canonical `InverseMonoid` structure on `FreeInverseMonoid α`. -/
instance instInverseMonoid : InverseMonoid (FreeInverseMonoid α) :=
  { instMonoidAux α, instInverseSemigroupAux α with }

instance instInhabited : Inhabited (FreeInverseMonoid α) := ⟨1⟩

@[simp, grind =] lemma star_mk (w : FreeMonoid (α × Bool)) : star (mk w) = mk w.signedStar := rfl

/-- The canonical injection `α → FreeInverseMonoid α` sending `a` to `(a, true)`. -/
def of (a : α) : FreeInverseMonoid α := mk (FreeMonoid.of (a, true))

lemma of_def (a : α) : of a = mk (FreeMonoid.of (a, true)) := rfl

@[simp, grind =] lemma mk_of_true (a : α) : mk (FreeMonoid.of (a, true)) = of a := rfl

@[simp, grind =] lemma mk_of_false (a : α) : mk (FreeMonoid.of (a, false)) = star (of a) := by
  rw [of_def, star_mk, FreeMonoid.signedStar_of]; rfl

/-- Two monoid homomorphisms out of `FreeInverseMonoid α` agree iff they agree on `of a`. -/
@[ext] theorem hom_ext {M : Type v} [InverseMonoid M] {f g : FreeInverseMonoid α →* M}
    (h : ∀ a : α, f (of a) = g (of a)) : f = g := by
  ext x; induction x with | h w =>
    suffices ∀ xs : List (α × Bool),
        f (mk (.ofList xs)) = g (mk (.ofList xs)) from this w.toList
    intro xs; induction xs with
    | nil => simp only [FreeMonoid.ofList_nil, map_one]
    | cons p xs ih =>
      rcases p with ⟨a, b⟩
      change f (mk (FreeMonoid.of (a, b)) * mk (.ofList xs)) =
        g (mk (FreeMonoid.of (a, b)) * mk (.ofList xs))
      rw [map_mul, map_mul, ih]
      cases b with
      | true => rw [mk_of_true, h a]
      | false =>
        have hf : f (star (of a)) = star (f (of a)) := InverseSemigroup.map_star f.toMulHom (of a)
        have hg : g (star (of a)) = star (g (of a)) := InverseSemigroup.map_star g.toMulHom (of a)
        rw [mk_of_false, hf, hg, h a]

section EvalLift
variable {M : Type v}

/-- Evaluation of a signed word `w : FreeMonoid (α × Bool)` under `f : α → M`. -/
def evalSignedWord [Monoid M] [Star M] (f : α → M) (w : FreeMonoid (α × Bool)) : M :=
  FreeMonoid.lift (fun p : α × Bool ↦ cond p.2 (f p.1) (star (f p.1))) w

lemma evalSignedWord_def [Monoid M] [Star M] (f : α → M) (w : FreeMonoid (α × Bool)) :
    evalSignedWord f w =
      FreeMonoid.lift (fun p : α × Bool ↦ cond p.2 (f p.1) (star (f p.1))) w := rfl

/-- `evalSignedWord f` as a monoid homomorphism `FreeMonoid (α × Bool) →* M`. -/
def evalSignedWordHom [Monoid M] [Star M] (f : α → M) : FreeMonoid (α × Bool) →* M :=
  FreeMonoid.lift (fun p : α × Bool ↦ cond p.2 (f p.1) (star (f p.1)))

lemma evalSignedWordHom_def [Monoid M] [Star M] (f : α → M) : evalSignedWordHom f =
    FreeMonoid.lift (fun p : α × Bool ↦ cond p.2 (f p.1) (star (f p.1))) := rfl

@[simp, grind =] lemma evalSignedWord_one [Monoid M] [Star M] (f : α → M) :
    evalSignedWord f 1 = 1 := (evalSignedWordHom f).map_one

@[simp, grind =] lemma evalSignedWord_mul [Monoid M] [Star M] (f : α → M)
    (u v : FreeMonoid (α × Bool)) :
    evalSignedWord f (u * v) = evalSignedWord f u * evalSignedWord f v :=
  (evalSignedWordHom f).map_mul u v

@[simp, grind =] lemma evalSignedWord_of_true [Monoid M] [Star M] (f : α → M) (a : α) :
    evalSignedWord f (FreeMonoid.of (a, true)) = f a := rfl

@[simp, grind =] lemma evalSignedWord_of_false [Monoid M] [Star M] (f : α → M) (a : α) :
    evalSignedWord f (FreeMonoid.of (a, false)) = star (f a) := rfl

/-- `evalSignedWord f` intertwines `signedStar` and `star`. -/
@[simp, grind =] theorem evalSignedWord_signedStar [Monoid M] [StarMul M]
    (f : α → M) (w : FreeMonoid (α × Bool)) :
    evalSignedWord f w.signedStar = star (evalSignedWord f w) := by
  suffices ∀ xs : List (α × Bool), evalSignedWord f (.ofList (FreeGroup.invRev xs)) =
      star (evalSignedWord f (.ofList xs)) from this w.toList
  intro xs; induction xs with
  | nil => simp only [FreeGroup.invRev_empty, FreeMonoid.ofList_nil, evalSignedWord_one, star_one]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    have hinv : FreeMonoid.ofList (FreeGroup.invRev ((a, b) :: xs)) =
        .ofList (FreeGroup.invRev xs) * FreeMonoid.of (a, !b) := by
      rw [FreeGroup.invRev_cons]; rfl
    rw [show FreeMonoid.ofList ((a, b) :: xs) = FreeMonoid.of (a, b) * .ofList xs from rfl,
      hinv, evalSignedWord_mul, evalSignedWord_mul, star_mul, ih]
    cases b <;> simp

variable [InverseMonoid M]

/-- `evalSignedWordHom f` factors through `wagnerCon α`. -/
theorem evalSignedWord_wagnerCon (f : α → M) : wagnerCon α ≤ Con.ker (evalSignedWordHom f) :=
  Con.conGen_le.mpr fun x y hxy ↦ by
    change evalSignedWord f x = evalSignedWord f y
    cases hxy with
    | regular =>
      simp only [evalSignedWord_mul, evalSignedWord_signedStar, InverseSemigroup.mul_star_mul_self]
    | idemp_comm u v =>
      simp only [evalSignedWord_mul, evalSignedWord_signedStar, mul_assoc]
      simpa only [mul_assoc] using InverseSemigroup.comm_of_idempotent
        (InverseSemigroup.mul_star_self_mem_idempotents (evalSignedWord f u))
        (InverseSemigroup.mul_star_self_mem_idempotents (evalSignedWord f v))

/-- Universal lift `(α → M) → (FreeInverseMonoid α →* M)` for any `[InverseMonoid M]`. -/
def lift (f : α → M) : FreeInverseMonoid α →* M :=
  (wagnerCon α).lift (evalSignedWordHom f) (evalSignedWord_wagnerCon f)

lemma lift_def (f : α → M) :
    lift f = (wagnerCon α).lift (evalSignedWordHom f) (evalSignedWord_wagnerCon f) := rfl

@[simp, grind =] theorem lift_mk (f : α → M) (w : FreeMonoid (α × Bool)) :
    lift f (mk w) = evalSignedWord f w := rfl

@[simp, grind =] theorem lift_of (f : α → M) (a : α) : lift f (of a) = f a := rfl

@[simp, grind =] theorem lift_star (f : α → M) (x : FreeInverseMonoid α) :
    lift f (star x) = star (lift f x) := InverseSemigroup.map_star (lift f).toMulHom x

/-- Uniqueness of `FreeInverseMonoid.lift`. -/
theorem lift_unique (f : α → M) (φ : FreeInverseMonoid α →* M) (hφ : ∀ a : α, φ (of a) = f a) :
    φ = lift f := hom_ext fun a ↦ by rw [hφ, lift_of]

/-- The universal equivalence `(FreeInverseMonoid α →* M) ≃ (α → M)` for `[InverseMonoid M]`. -/
def liftEquiv : (FreeInverseMonoid α →* M) ≃ (α → M) where
  toFun φ a := φ (of a); invFun := lift
  left_inv φ := (lift_unique _ φ fun _ ↦ rfl).symm; right_inv _ := rfl

@[simp, grind =] lemma liftEquiv_apply (φ : FreeInverseMonoid α →* M) (a : α) :
    liftEquiv φ a = φ (of a) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply (f : α → M) : liftEquiv.symm f = lift f := rfl

end EvalLift

/-- `FreeMonoid.signedToFreeGroup` factors through `wagnerCon α`. -/
theorem toFreeGroup_wagnerCon : wagnerCon α ≤ Con.ker (FreeMonoid.signedToFreeGroup (α := α)) :=
  Con.conGen_le.mpr fun x y hxy ↦ by
    change x.signedToFreeGroup = y.signedToFreeGroup
    cases hxy <;> simp only [map_mul, FreeMonoid.toFreeGroup_signedStar, mul_inv_cancel, one_mul]

/-- The canonical projection `FreeInverseMonoid α →* FreeGroup α` onto the free group. -/
def toFreeGroup : FreeInverseMonoid α →* FreeGroup α :=
  (wagnerCon α).lift FreeMonoid.signedToFreeGroup toFreeGroup_wagnerCon

lemma toFreeGroup_def : (toFreeGroup : FreeInverseMonoid α →* FreeGroup α) =
    (wagnerCon α).lift FreeMonoid.signedToFreeGroup toFreeGroup_wagnerCon := rfl

@[simp, grind =] lemma toFreeGroup_mk (w : FreeMonoid (α × Bool)) :
    toFreeGroup (mk w) = w.signedToFreeGroup := rfl

@[simp, grind =] lemma toFreeGroup_of (a : α) : toFreeGroup (of a) = FreeGroup.of a := rfl

@[simp, grind =] lemma toFreeGroup_star (x : FreeInverseMonoid α) :
    toFreeGroup (star x) = (toFreeGroup x)⁻¹ := by
  induction x with | h w => simp only [star_mk, toFreeGroup_mk, FreeMonoid.toFreeGroup_signedStar]

end FreeInverseMonoid

/-! ### 2. Presented Inverse Monoids and Special Inverse Monoids -/

/-- The *presented inverse monoid* $\mathrm{Inv}\langle \alpha \mid \mathrm{rels} \rangle$,
defined as `(conGen rels).Quotient`. -/
def PresentedInverseMonoid {α : Type u} (rels : FreeInverseMonoid α → FreeInverseMonoid α → Prop) :
    Type u := (conGen rels).Quotient

namespace PresentedInverseMonoid
variable {α : Type u} (rels : FreeInverseMonoid α → FreeInverseMonoid α → Prop)

lemma def_eq : PresentedInverseMonoid rels = (conGen rels).Quotient := rfl

/-- Auxiliary `Monoid` instance on `PresentedInverseMonoid rels`. -/
@[instance_reducible] def instMonoidAux : Monoid (PresentedInverseMonoid rels) :=
  inferInstanceAs (Monoid (conGen rels).Quotient)

/-- Auxiliary `InverseSemigroup` instance on `PresentedInverseMonoid rels`. -/
@[instance_reducible] def instInverseSemigroupAux :
    InverseSemigroup (PresentedInverseMonoid rels) := Con.instInverseSemigroupQuotient (conGen rels)

/-- Canonical `InverseMonoid` structure on `PresentedInverseMonoid rels`. -/
instance instInverseMonoid : InverseMonoid (PresentedInverseMonoid rels) :=
  { instMonoidAux rels, instInverseSemigroupAux rels with }

instance instInhabited : Inhabited (PresentedInverseMonoid rels) := ⟨1⟩

/-- The canonical quotient homomorphism `FreeInverseMonoid α →* PresentedInverseMonoid rels`. -/
def mk : FreeInverseMonoid α →* PresentedInverseMonoid rels := (conGen rels).mk'

lemma mk_def :
    (mk rels : FreeInverseMonoid α →* PresentedInverseMonoid rels) = (conGen rels).mk' := rfl

/-- The canonical quotient homomorphism `FreeMonoid (α × Bool) →* PresentedInverseMonoid rels`. -/
def mkWord : FreeMonoid (α × Bool) →* PresentedInverseMonoid rels :=
  (mk rels).comp FreeInverseMonoid.mk

lemma mkWord_def : mkWord rels = (mk rels).comp FreeInverseMonoid.mk := rfl

/-- The canonical generator map `α → PresentedInverseMonoid rels`. -/
def of (a : α) : PresentedInverseMonoid rels := mk rels (FreeInverseMonoid.of a)

lemma of_def (a : α) : of rels a = mk rels (FreeInverseMonoid.of a) := rfl

/-- Surjectivity of `PresentedInverseMonoid.mk`. -/
theorem surjective_mk : Function.Surjective (mk rels) := Quotient.mk_surjective

/-- Surjectivity of `PresentedInverseMonoid.mkWord`. -/
theorem surjective_mkWord : Function.Surjective (mkWord rels) :=
  (surjective_mk rels).comp FreeInverseMonoid.surjective_mk

/-- Induction principle for `PresentedInverseMonoid rels`. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : PresentedInverseMonoid rels → Prop}
    (x : PresentedInverseMonoid rels) (h : ∀ u : FreeInverseMonoid α, motive (mk rels u)) :
    motive x := by obtain ⟨u, rfl⟩ := surjective_mk rels x; exact h u

/-- Word induction principle for `PresentedInverseMonoid rels`. -/
theorem inductionOnWord {motive : PresentedInverseMonoid rels → Prop}
    (x : PresentedInverseMonoid rels) (h : ∀ w : FreeMonoid (α × Bool), motive (mkWord rels w)) :
    motive x := by obtain ⟨w, rfl⟩ := surjective_mkWord rels x; exact h w

@[simp, grind =] lemma mk_star (u : FreeInverseMonoid α) :
    mk rels (star u) = star (mk rels u) := rfl

@[simp, grind =] lemma mkWord_signedStar (w : FreeMonoid (α × Bool)) :
    mkWord rels w.signedStar = star (mkWord rels w) := rfl

@[simp, grind =] lemma mk_of (a : α) : mk rels (FreeInverseMonoid.of a) = of rels a := rfl

@[simp, grind =] lemma mkWord_of_true (a : α) :
    mkWord rels (FreeMonoid.of (a, true)) = of rels a := rfl

@[simp, grind =] lemma mkWord_of_false (a : α) :
    mkWord rels (FreeMonoid.of (a, false)) = star (of rels a) := rfl

@[simp, grind =] theorem mk_eq_mk_iff {u v : FreeInverseMonoid α} :
    mk rels u = mk rels v ↔ conGen rels u v := (conGen rels).eq

/-- Defining relations hold in `PresentedInverseMonoid rels`. -/
theorem mk_eq_mk_of_rel {u v : FreeInverseMonoid α} (h : rels u v) : mk rels u = mk rels v :=
  (mk_eq_mk_iff rels).mpr (ConGen.Rel.of u v h)

/-- Two monoid homomorphisms out of `PresentedInverseMonoid rels` agree iff they agree on `of`. -/
@[ext] theorem hom_ext {M : Type v} [InverseMonoid M] {f g : PresentedInverseMonoid rels →* M}
    (h : ∀ a : α, f (of rels a) = g (of rels a)) : f = g := by
  have hcomp : f.comp (mk rels) = g.comp (mk rels) :=
    FreeInverseMonoid.hom_ext fun a ↦ by simp only [MonoidHom.comp_apply, mk_of, h a]
  ext x; induction x with | h u => exact DFunLike.congr_fun hcomp u

/-- Universal lift from `PresentedInverseMonoid rels` into any inverse monoid `M`. -/
def lift {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v) :
    PresentedInverseMonoid rels →* M :=
  (conGen rels).lift (FreeInverseMonoid.lift f) (Con.conGen_le.mpr hf)

lemma lift_def {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v) :
    lift rels hf = (conGen rels).lift (FreeInverseMonoid.lift f) (Con.conGen_le.mpr hf) := rfl

@[simp, grind =] theorem lift_mk {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v) (u : FreeInverseMonoid α) :
    lift rels hf (mk rels u) = FreeInverseMonoid.lift f u := rfl

@[simp, grind =] theorem lift_mkWord {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v) (w : FreeMonoid (α × Bool)) :
    lift rels hf (mkWord rels w) = FreeInverseMonoid.evalSignedWord f w := rfl

@[simp, grind =] theorem lift_of {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v) (a : α) :
    lift rels hf (of rels a) = f a := rfl

@[simp, grind =] theorem lift_star {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v)
    (x : PresentedInverseMonoid rels) : lift rels hf (star x) = star (lift rels hf x) :=
  InverseSemigroup.map_star (lift rels hf).toMulHom x

/-- Uniqueness of `PresentedInverseMonoid.lift`. -/
theorem lift_unique {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v)
    (φ : PresentedInverseMonoid rels →* M) (hφ : ∀ a : α, φ (of rels a) = f a) :
    φ = lift rels hf := hom_ext rels fun a ↦ by rw [hφ, lift_of]

/-- Universal equivalence between morphisms out of `PresentedInverseMonoid rels` and maps `α → M`
respecting `rels`. -/
def liftEquiv {M : Type v} [InverseMonoid M] : (PresentedInverseMonoid rels →* M) ≃
    {f : α → M // ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v} where
  toFun φ := ⟨fun a ↦ φ (of rels a), fun u v huv ↦ by
    have hcomp : FreeInverseMonoid.lift (fun a ↦ φ (of rels a)) = φ.comp (mk rels) :=
      (FreeInverseMonoid.lift_unique _ (φ.comp (mk rels)) fun _ ↦ rfl).symm
    rw [hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply, mk_eq_mk_of_rel rels huv]⟩
  invFun f := lift rels f.property
  left_inv φ := (lift_unique rels _ φ fun _ ↦ rfl).symm
  right_inv _ := rfl

@[simp, grind =] lemma liftEquiv_apply {M : Type v} [InverseMonoid M]
    (φ : PresentedInverseMonoid rels →* M) (a : α) :
    (liftEquiv rels φ : α → M) a = φ (of rels a) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply {M : Type v} [InverseMonoid M]
    (f : {f : α → M // ∀ ⦃u v : FreeInverseMonoid α⦄, rels u v →
      FreeInverseMonoid.lift f u = FreeInverseMonoid.lift f v}) :
    (liftEquiv rels).symm f = lift rels f.property := rfl

end PresentedInverseMonoid

/-- Defining relation on `FreeInverseMonoid α` for `W`, equating each `w ∈ W` with `1`. -/
def specialInverseRel {α : Type u} (W : Set (FreeMonoid (α × Bool))) :
    FreeInverseMonoid α → FreeInverseMonoid α → Prop :=
  fun u v ↦ ∃ w ∈ W, u = FreeInverseMonoid.mk w ∧ v = 1

lemma specialInverseRel_def {α : Type u} (W : Set (FreeMonoid (α × Bool)))
    (u v : FreeInverseMonoid α) :
    specialInverseRel W u v ↔ ∃ w ∈ W, u = FreeInverseMonoid.mk w ∧ v = 1 := Iff.rfl

/-- The *special inverse monoid* $\mathrm{Inv}\langle \alpha \mid w = 1 \ (w \in W) \rangle$. -/
def SpecialInverseMonoid {α : Type u} (W : Set (FreeMonoid (α × Bool))) : Type u :=
  PresentedInverseMonoid (specialInverseRel W)

namespace SpecialInverseMonoid
variable {α : Type u} (W : Set (FreeMonoid (α × Bool)))

lemma def_eq : SpecialInverseMonoid W = PresentedInverseMonoid (specialInverseRel W) := rfl

/-- Canonical `InverseMonoid` structure on `SpecialInverseMonoid W`. -/
instance instInverseMonoid : InverseMonoid (SpecialInverseMonoid W) :=
  PresentedInverseMonoid.instInverseMonoid (specialInverseRel W)

instance instInhabited : Inhabited (SpecialInverseMonoid W) := ⟨1⟩

/-- The canonical quotient homomorphism `FreeInverseMonoid α →* SpecialInverseMonoid W`. -/
def mk : FreeInverseMonoid α →* SpecialInverseMonoid W :=
  PresentedInverseMonoid.mk (specialInverseRel W)

lemma mk_def : (mk W : FreeInverseMonoid α →* SpecialInverseMonoid W) =
    PresentedInverseMonoid.mk (specialInverseRel W) := rfl

/-- The canonical quotient homomorphism `FreeMonoid (α × Bool) →* SpecialInverseMonoid W`. -/
def mkWord : FreeMonoid (α × Bool) →* SpecialInverseMonoid W :=
  PresentedInverseMonoid.mkWord (specialInverseRel W)

lemma mkWord_def : (mkWord W : FreeMonoid (α × Bool) →* SpecialInverseMonoid W) =
    PresentedInverseMonoid.mkWord (specialInverseRel W) := rfl

/-- The canonical generator map `α → SpecialInverseMonoid W`. -/
def of (a : α) : SpecialInverseMonoid W := PresentedInverseMonoid.of (specialInverseRel W) a

lemma of_def (a : α) : of W a = PresentedInverseMonoid.of (specialInverseRel W) a := rfl

/-- Surjectivity of `SpecialInverseMonoid.mk`. -/
theorem surjective_mk : Function.Surjective (mk W) :=
  PresentedInverseMonoid.surjective_mk (specialInverseRel W)

/-- Surjectivity of `SpecialInverseMonoid.mkWord`. -/
theorem surjective_mkWord : Function.Surjective (mkWord W) :=
  PresentedInverseMonoid.surjective_mkWord (specialInverseRel W)

/-- Induction principle for `SpecialInverseMonoid W`. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : SpecialInverseMonoid W → Prop} (x : SpecialInverseMonoid W)
    (h : ∀ u : FreeInverseMonoid α, motive (mk W u)) : motive x :=
  PresentedInverseMonoid.inductionOn (specialInverseRel W) x h

/-- Word induction principle for `SpecialInverseMonoid W`. -/
theorem inductionOnWord {motive : SpecialInverseMonoid W → Prop} (x : SpecialInverseMonoid W)
    (h : ∀ w : FreeMonoid (α × Bool), motive (mkWord W w)) : motive x :=
  PresentedInverseMonoid.inductionOnWord (specialInverseRel W) x h

@[simp, grind =] lemma mk_star (u : FreeInverseMonoid α) : mk W (star u) = star (mk W u) := rfl

@[simp, grind =] lemma mkWord_signedStar (w : FreeMonoid (α × Bool)) :
    mkWord W w.signedStar = star (mkWord W w) := rfl

@[simp, grind =] lemma mk_of (a : α) : mk W (FreeInverseMonoid.of a) = of W a := rfl

@[simp, grind =] lemma mkWord_of_true (a : α) : mkWord W (FreeMonoid.of (a, true)) = of W a := rfl

@[simp, grind =] lemma mkWord_of_false (a : α) :
    mkWord W (FreeMonoid.of (a, false)) = star (of W a) := rfl

/-- Every defining relator `w ∈ W` equals `1` in `SpecialInverseMonoid W`. -/
@[simp, grind =] theorem mkWord_eq_one_of_mem {w : FreeMonoid (α × Bool)} (hw : w ∈ W) :
    mkWord W w = 1 :=
  PresentedInverseMonoid.mk_eq_mk_of_rel (specialInverseRel W) ⟨w, hw, rfl, rfl⟩

/-- Two monoid homomorphisms out of `SpecialInverseMonoid W` agree iff they agree on `of W`. -/
@[ext] theorem hom_ext {M : Type v} [InverseMonoid M] {f g : SpecialInverseMonoid W →* M}
    (h : ∀ a : α, f (of W a) = g (of W a)) : f = g :=
  PresentedInverseMonoid.hom_ext (specialInverseRel W) h

/-- Congruence-inclusion lemma for `SpecialInverseMonoid.lift`. -/
theorem lift_con {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1) :
    conGen (specialInverseRel W) ≤ Con.ker (FreeInverseMonoid.lift f) :=
  Con.conGen_le.mpr fun _ _ ⟨w, hw, hu, hv⟩ ↦ by
    change FreeInverseMonoid.lift f _ = FreeInverseMonoid.lift f _
    rw [hu, hv, FreeInverseMonoid.lift_mk, map_one, hf w hw]

/-- Universal lift from `SpecialInverseMonoid W` into any inverse monoid `M`. -/
def lift {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1) : SpecialInverseMonoid W →* M :=
  (conGen (specialInverseRel W)).lift (FreeInverseMonoid.lift f) (lift_con W hf)

lemma lift_def {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1) : lift W hf =
    (conGen (specialInverseRel W)).lift (FreeInverseMonoid.lift f) (lift_con W hf) := rfl

@[simp, grind =] theorem lift_mk {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1) (u : FreeInverseMonoid α) :
    lift W hf (mk W u) = FreeInverseMonoid.lift f u := rfl

@[simp, grind =] theorem lift_mkWord {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1) (w : FreeMonoid (α × Bool)) :
    lift W hf (mkWord W w) = FreeInverseMonoid.evalSignedWord f w := rfl

@[simp, grind =] theorem lift_of {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1) (a : α) :
    lift W hf (of W a) = f a := rfl

@[simp, grind =] theorem lift_star {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1) (x : SpecialInverseMonoid W) :
    lift W hf (star x) = star (lift W hf x) := InverseSemigroup.map_star (lift W hf).toMulHom x

/-- Uniqueness of `SpecialInverseMonoid.lift`. -/
theorem lift_unique {M : Type v} [InverseMonoid M] {f : α → M}
    (hf : ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1)
    (φ : SpecialInverseMonoid W →* M) (hφ : ∀ a : α, φ (of W a) = f a) :
    φ = lift W hf := hom_ext W fun a ↦ by rw [hφ, lift_of]

/-- Universal equivalence between morphisms out of `SpecialInverseMonoid W` and maps `α → M`
killing every relator `w ∈ W`. -/
def liftEquiv {M : Type v} [InverseMonoid M] : (SpecialInverseMonoid W →* M) ≃
    {f : α → M // ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1} where
  toFun φ := ⟨fun a ↦ φ (of W a), fun w hw ↦ by
    have hcomp : FreeInverseMonoid.evalSignedWordHom (fun a ↦ φ (of W a)) = φ.comp (mkWord W) := by
      ext ⟨a, b⟩; cases b with
      | true => rfl
      | false =>
        simp only [FreeInverseMonoid.evalSignedWordHom_def, FreeMonoid.lift_eval_of,
          Bool.cond_false, MonoidHom.comp_apply, mkWord_of_false]
        exact (InverseSemigroup.map_star φ.toMulHom (of W a)).symm
    change FreeInverseMonoid.evalSignedWordHom (fun a ↦ φ (of W a)) w = 1
    rw [hcomp, MonoidHom.comp_apply, mkWord_eq_one_of_mem W hw, map_one]⟩
  invFun f := lift W f.property
  left_inv φ := (lift_unique W _ φ fun _ ↦ rfl).symm
  right_inv _ := rfl

@[simp, grind =] lemma liftEquiv_apply {M : Type v} [InverseMonoid M]
    (φ : SpecialInverseMonoid W →* M) (a : α) : (liftEquiv W φ : α → M) a = φ (of W a) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply {M : Type v} [InverseMonoid M]
    (f : {f : α → M // ∀ w ∈ W, FreeInverseMonoid.evalSignedWord f w = 1}) :
    (liftEquiv W).symm f = lift W f.property := rfl

/-- Congruence-inclusion lemma for `SpecialInverseMonoid.toGroup`. -/
theorem toGroup_con {G : Type v} [Group G] {f : α → G}
    (hf : ∀ w ∈ W, FreeGroup.lift f w.signedToFreeGroup = 1) :
    conGen (specialInverseRel W) ≤
      Con.ker ((FreeGroup.lift f).comp FreeInverseMonoid.toFreeGroup) :=
  Con.conGen_le.mpr fun _ _ ⟨w, hw, hu, hv⟩ ↦ by
    change (FreeGroup.lift f).comp FreeInverseMonoid.toFreeGroup _ =
      (FreeGroup.lift f).comp FreeInverseMonoid.toFreeGroup _
    rw [hu, hv, MonoidHom.comp_apply, MonoidHom.comp_apply,
      FreeInverseMonoid.toFreeGroup_mk, map_one, map_one, hf w hw]

/-- Universal property of `SpecialInverseMonoid W` into any group `G`. -/
def toGroup {G : Type v} [Group G] {f : α → G}
    (hf : ∀ w ∈ W, FreeGroup.lift f w.signedToFreeGroup = 1) : SpecialInverseMonoid W →* G :=
  (conGen (specialInverseRel W)).lift
    ((FreeGroup.lift f).comp FreeInverseMonoid.toFreeGroup) (toGroup_con W hf)

lemma toGroup_def {G : Type v} [Group G] {f : α → G}
    (hf : ∀ w ∈ W, FreeGroup.lift f w.signedToFreeGroup = 1) :
    toGroup W hf = (conGen (specialInverseRel W)).lift
      ((FreeGroup.lift f).comp FreeInverseMonoid.toFreeGroup) (toGroup_con W hf) := rfl

@[simp, grind =] theorem toGroup_mkWord {G : Type v} [Group G] {f : α → G}
    (hf : ∀ w ∈ W, FreeGroup.lift f w.signedToFreeGroup = 1) (w : FreeMonoid (α × Bool)) :
    toGroup W hf (mkWord W w) = FreeGroup.lift f w.signedToFreeGroup := rfl

@[simp, grind =] theorem toGroup_of {G : Type v} [Group G] {f : α → G}
    (hf : ∀ w ∈ W, FreeGroup.lift f w.signedToFreeGroup = 1) (a : α) :
    toGroup W hf (of W a) = f a := FreeGroup.lift_apply_of

@[simp, grind =] theorem toGroup_star {G : Type v} [Group G] {f : α → G}
    (hf : ∀ w ∈ W, FreeGroup.lift f w.signedToFreeGroup = 1) (x : SpecialInverseMonoid W) :
    toGroup W hf (star x) = (toGroup W hf x)⁻¹ := by
  induction x with | h u =>
    change FreeGroup.lift f (FreeInverseMonoid.toFreeGroup (star u)) =
      (FreeGroup.lift f (FreeInverseMonoid.toFreeGroup u))⁻¹
    rw [FreeInverseMonoid.toFreeGroup_star, map_inv]

/-- Defining relators of `SpecialInverseMonoid W` map to `1` in `PresentedGroup`. -/
theorem toPresentedGroup_rel :
    ∀ w ∈ W, FreeGroup.lift (PresentedGroup.of (rels := FreeMonoid.signedToFreeGroup '' W))
      w.signedToFreeGroup = 1 := fun w hw ↦ by
  have hcomp :
      FreeGroup.lift (PresentedGroup.mk (FreeMonoid.signedToFreeGroup '' W) ∘ FreeGroup.of) =
      PresentedGroup.mk (FreeMonoid.signedToFreeGroup '' W) := FreeGroup.ext_hom _ _ fun _ ↦ by simp
  change FreeGroup.lift (PresentedGroup.mk (FreeMonoid.signedToFreeGroup '' W) ∘ FreeGroup.of)
    w.signedToFreeGroup = 1
  rw [hcomp]
  exact (QuotientGroup.eq_one_iff w.signedToFreeGroup).mpr
    (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ hw))

/-- Canonical projection `SpecialInverseMonoid W →* PresentedGroup (signedToFreeGroup '' W)`. -/
def toPresentedGroup :
    SpecialInverseMonoid W →* PresentedGroup (FreeMonoid.signedToFreeGroup '' W) :=
  toGroup W (toPresentedGroup_rel W)

lemma toPresentedGroup_def : toPresentedGroup W = toGroup W (toPresentedGroup_rel W) := rfl

@[simp, grind =] theorem toPresentedGroup_of (a : α) :
    toPresentedGroup W (of W a) = PresentedGroup.of a := by
  rw [toPresentedGroup_def]; exact toGroup_of W (toPresentedGroup_rel W) a

@[simp, grind =] theorem toPresentedGroup_mkWord (w : FreeMonoid (α × Bool)) :
    toPresentedGroup W (mkWord W w) =
      FreeGroup.lift (PresentedGroup.of (rels := FreeMonoid.signedToFreeGroup '' W))
        w.signedToFreeGroup := by
  rw [toPresentedGroup_def]; exact toGroup_mkWord W (toPresentedGroup_rel W) w

@[simp, grind =] theorem toPresentedGroup_star (x : SpecialInverseMonoid W) :
    toPresentedGroup W (star x) = (toPresentedGroup W x)⁻¹ := by
  rw [toPresentedGroup_def]; exact toGroup_star W (toPresentedGroup_rel W) x

/-- Every group homomorphism from `SpecialInverseMonoid W` factors through `toPresentedGroup W`. -/
theorem toGroup_eq_toGroup_comp_toPresentedGroup {G : Type v} [Group G] {f : α → G}
    (hf : ∀ w ∈ W, FreeGroup.lift f w.signedToFreeGroup = 1) :
    toGroup W hf = (PresentedGroup.toGroup (rels := FreeMonoid.signedToFreeGroup '' W) (f := f)
      fun _ ⟨w, hw, h⟩ ↦ h ▸ hf w hw).comp (toPresentedGroup W) := by
  have hrel : ∀ r ∈ FreeMonoid.signedToFreeGroup '' W, FreeGroup.lift f r = 1 := fun _ ⟨w, hw, h⟩ ↦
    h ▸ hf w hw
  ext x; induction x with | h u =>
    change FreeGroup.lift f u.toFreeGroup =
      PresentedGroup.toGroup hrel (FreeGroup.lift PresentedGroup.of u.toFreeGroup)
    induction u.toFreeGroup using FreeGroup.induction_on with
    | one => simp only [map_one]
    | of a => simp only [FreeGroup.lift_apply_of, PresentedGroup.toGroup.of]
    | inv_of a _ => simp only [map_inv, FreeGroup.lift_apply_of, PresentedGroup.toGroup.of]
    | mul _ _ ih₁ ih₂ => simp only [map_mul, ih₁, ih₂]

end SpecialInverseMonoid

/-! ### 3. Right-Unit Free-Reduction Invariance and Ivanov–Margolis–Meakin Proposition 4.2 -/

namespace Monoid
/-- If `p * x ∈ rightUnitSubmonoid M` in any monoid `M`, then `p ∈ rightUnitSubmonoid M`. -/
theorem mem_rightUnitSubmonoid_of_mul_right {M : Type u} [Monoid M] {p x : M}
    (hpx : p * x ∈ rightUnitSubmonoid M) : p ∈ rightUnitSubmonoid M := by
  obtain ⟨y, hy⟩ := mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mp hpx
  exact mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨x * y, by rw [← mul_assoc, hy]⟩
end Monoid

namespace InverseMonoid

/-- **Gray's right-unit absorption lemma**: in any inverse monoid `M`, if `p ∈ R₁(M)` and
`p * x ∈ R₁(M)`, then `p * (x * star x) = p`. -/
theorem mul_mul_star_eq_left_of_mem_rightUnitSubmonoid {M : Type u} [InverseMonoid M] {p x : M}
    (hp : p ∈ Monoid.rightUnitSubmonoid M) (hpx : p * x ∈ Monoid.rightUnitSubmonoid M) :
    p * (x * star x) = p := by
  rw [Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one] at hp hpx
  calc p * (x * star x) = (p * star p * p) * (x * star x) := by rw [hp, one_mul]
    _ = p * ((star p * p) * (x * star x)) := by simp only [mul_assoc]
    _ = p * ((x * star x) * (star p * p)) := by
        rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.star_mul_self_mem_idempotents p)
          (InverseSemigroup.mul_star_self_mem_idempotents x)]
    _ = ((p * x) * star (p * x)) * p := by rw [star_mul]; simp only [mul_assoc]
    _ = p := by rw [hpx, one_mul]

private theorem evalSignedWord_eq_of_redStep {α : Type u} {M : Type v} [InverseMonoid M]
    (f : α → M) {u v : List (α × Bool)} (hstep : FreeGroup.Red.Step u v)
    (hu : FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList u) ∈
      Monoid.rightUnitSubmonoid M) :
    FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList u) =
      FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList v) := by
  cases hstep with
  | @not l₁ l₂ x b =>
    rw [show l₁ ++ (x, b) :: (x, !b) :: l₂ = l₁ ++ [(x, b), (x, !b)] ++ l₂ by simp] at hu ⊢
    simp only [FreeMonoid.ofList_append, FreeInverseMonoid.evalSignedWord_mul] at hu ⊢
    have hpair : FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList [(x, b), (x, !b)]) =
        cond b (f x) (star (f x)) * star (cond b (f x) (star (f x))) := by
      rw [show FreeMonoid.ofList [(x, b), (x, !b)] =
        FreeMonoid.of (x, b) * FreeMonoid.of (x, !b) from rfl, FreeInverseMonoid.evalSignedWord_mul]
      cases b <;> simp
    rw [hpair] at hu ⊢
    have hleft : FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList l₁) *
        cond b (f x) (star (f x)) ∈ Monoid.rightUnitSubmonoid M :=
      Monoid.mem_rightUnitSubmonoid_of_mul_right <|
        Monoid.mem_rightUnitSubmonoid_of_mul_right <| by simpa only [mul_assoc] using hu
    rw [mul_mul_star_eq_left_of_mem_rightUnitSubmonoid
      (Monoid.mem_rightUnitSubmonoid_of_mul_right hleft) hleft]

/-- **Right-unit free-reduction invariance (Gray, Cor. 3.2)**: if the image of a signed word `w`
in an inverse monoid `M` lies in `R₁(M)`, its evaluation equals that of `FreeGroup.reduce w`. -/
theorem evalSignedWord_eq_reduce_of_mem_rightUnitSubmonoid {α : Type u} {M : Type v}
    [DecidableEq α] [InverseMonoid M] (f : α → M) (w : List (α × Bool))
    (hw : FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList w) ∈
      Monoid.rightUnitSubmonoid M) :
    FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList w) =
      FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList (FreeGroup.reduce w)) := by
  have hred : ∀ {u v : List (α × Bool)}, FreeGroup.Red u v →
      FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList u) ∈ Monoid.rightUnitSubmonoid M →
      FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList u) =
        FreeInverseMonoid.evalSignedWord f (FreeMonoid.ofList v) := fun h ↦ by
    induction h with
    | refl => exact fun _ ↦ rfl
    | tail _ hstep ih =>
      intro huv; have heq := ih huv
      exact heq.trans (evalSignedWord_eq_of_redStep f hstep (heq ▸ huv))
  exact hred FreeGroup.reduce.red hw

end InverseMonoid

namespace SpecialInverseMonoid
section RightUnitSubmonoid

private noncomputable def partialPermOfMul {M : Type u} [InverseMonoid M]
    {P : Submonoid M} (hPR : P ≤ Monoid.rightUnitSubmonoid M) (x : M) :
    InverseSemigroup.PartialPerm P where
  toPEquiv :=
    { toFun := fun p ↦
        have := Classical.propDecidable ((p : M) * x ∈ P)
        if h : (p : M) * x ∈ P then some ⟨(p : M) * x, h⟩ else none
      invFun := fun q ↦
        have := Classical.propDecidable ((q : M) * star x ∈ P)
        if h : (q : M) * star x ∈ P then some ⟨(q : M) * star x, h⟩ else none
      inv := fun p q ↦ by
        classical
        refine ⟨fun hinv ↦ ?_, fun hto ↦ ?_⟩
        · split_ifs at hinv with hqmem; rcases hinv with ⟨⟩
          have hmul : ((⟨(q : M) * star x, hqmem⟩ : P) : M) * x = (q : M) := by
            simpa only [mul_assoc, star_star] using
              InverseMonoid.mul_mul_star_eq_left_of_mem_rightUnitSubmonoid (hPR q.property)
                  (hPR hqmem)
          have hmem : ((⟨(q : M) * star x, hqmem⟩ : P) : M) * x ∈ P := by
              rw [hmul]; exact q.property
          simp only [hmem, ↓reduceDIte]; exact congrArg some (Subtype.ext hmul)
        · split_ifs at hto with hpmem; rcases hto with ⟨⟩
          have hmul : ((⟨(p : M) * x, hpmem⟩ : P) : M) * star x = (p : M) := by
            simpa only [mul_assoc] using
              InverseMonoid.mul_mul_star_eq_left_of_mem_rightUnitSubmonoid (hPR p.property)
                  (hPR hpmem)
          have hmem : ((⟨(p : M) * x, hpmem⟩ : P) : M) * star x ∈ P := by
              rw [hmul]; exact p.property
          simp only [hmem, ↓reduceDIte]; exact congrArg some (Subtype.ext hmul) }

private theorem mem_toPEquiv_partialPermOfMul_iff {M : Type u} [InverseMonoid M]
    {P : Submonoid M} (hPR : P ≤ Monoid.rightUnitSubmonoid M) (x : M) (p q : P) :
    q ∈ (partialPermOfMul hPR x).toPEquiv p ↔ (p : M) * x = (q : M) := by
  classical
  change (if h : (p : M) * x ∈ P then some ⟨(p : M) * x, h⟩ else none) = some q ↔ _
  refine ⟨fun h ↦ ?_, fun hpq ↦ ?_⟩
  · split_ifs at h with hp; exact congrArg Subtype.val (Option.some.inj h)
  · have hp : (p : M) * x ∈ P := hpq ▸ q.property
    simp only [hp, ↓reduceDIte]; exact congrArg some (Subtype.ext hpq)

private theorem toPEquiv_one_apply_self {X : Type*} (x : X) :
    (1 : InverseSemigroup.PartialPerm X).toPEquiv x = some x := by
  classical
  have hmem : x ∈ ((⟨PEquiv.single x x⟩ : InverseSemigroup.PartialPerm X) * 1).toPEquiv x := by
    rw [mul_one]; exact (PEquiv.mem_single_iff x x x x).mpr ⟨rfl, rfl⟩
  rw [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hmem
  rcases hmem with ⟨y, hy1, hy2⟩
  obtain ⟨_, hyx⟩ := (PEquiv.mem_single_iff x x y x).mp hy1; exact hyx ▸ hy2

private lemma action_step_of_letter {α : Type u} (W : Set (FreeMonoid (α × Bool)))
    {P : Submonoid (SpecialInverseMonoid W)}
    (hPR : P ≤ Monoid.rightUnitSubmonoid (SpecialInverseMonoid W))
    (Φ : FreeInverseMonoid α →* InverseSemigroup.PartialPerm P)
    (hΦ : ∀ a : α, Φ (FreeInverseMonoid.of a) = partialPermOfMul hPR (of W a))
    (p r : P) (a : α) (b : Bool) :
    r ∈ (Φ (FreeInverseMonoid.mk (.of (a, b)))).toPEquiv p ↔
      (r : SpecialInverseMonoid W) = (p : SpecialInverseMonoid W) * mkWord W (.of (a, b)) := by
  cases b with
  | true =>
    rw [FreeInverseMonoid.mk_of_true, hΦ a, mem_toPEquiv_partialPermOfMul_iff, mkWord_of_true,
      eq_comm]
  | false =>
    have hst : Φ (star (FreeInverseMonoid.of a)) = star (Φ (FreeInverseMonoid.of a)) :=
      InverseSemigroup.map_star Φ.toMulHom (FreeInverseMonoid.of a)
    rw [FreeInverseMonoid.mk_of_false, hst, hΦ a]
    change r ∈ (partialPermOfMul hPR (of W a)).toPEquiv.symm p ↔ _
    rw [PEquiv.mem_iff_mem, mem_toPEquiv_partialPermOfMul_iff, mkWord_of_false]
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · rw [← hr, mul_assoc]
      exact (InverseMonoid.mul_mul_star_eq_left_of_mem_rightUnitSubmonoid
        (hPR r.property) (hPR (hr.symm ▸ p.property))).symm
    · rw [hr, mul_assoc, ← star_star (of W a)]
      exact InverseMonoid.mul_mul_star_eq_left_of_mem_rightUnitSubmonoid
        (hPR p.property) (hPR (hr ▸ r.property))

private theorem action_of_prefix_mem {α : Type u} (W : Set (FreeMonoid (α × Bool)))
    {P : Submonoid (SpecialInverseMonoid W)}
    (hPR : P ≤ Monoid.rightUnitSubmonoid (SpecialInverseMonoid W))
    (Φ : FreeInverseMonoid α →* InverseSemigroup.PartialPerm P)
    (hΦ : ∀ a : α, Φ (FreeInverseMonoid.of a) = partialPermOfMul hPR (of W a))
    (p : P) (u : List (α × Bool))
    (hpref : ∀ t : List (α × Bool), t <+: u →
      (p : SpecialInverseMonoid W) * mkWord W (.ofList t) ∈ P) :
    ⟨(p : SpecialInverseMonoid W) * mkWord W (.ofList u),
      hpref u (List.prefix_refl u)⟩ ∈ (Φ (FreeInverseMonoid.mk (.ofList u))).toPEquiv p := by
  induction u generalizing p with
  | nil =>
    have hp1 : (⟨(p : SpecialInverseMonoid W) * mkWord W (.ofList []),
        hpref [] (List.prefix_refl [])⟩ : P) = p := by
      ext; change (p : SpecialInverseMonoid W) * mkWord W 1 = p; rw [map_one, mul_one]
    rw [hp1, FreeMonoid.ofList_nil, map_one, map_one]
    exact Option.mem_def.mpr (toPEquiv_one_apply_self p)
  | cons g tail ih =>
    rcases g with ⟨a, b⟩
    have hp1_mem : (p : SpecialInverseMonoid W) * mkWord W (.ofList [(a, b)]) ∈ P :=
      hpref [(a, b)] ⟨tail, rfl⟩
    let p₁ : P := ⟨(p : SpecialInverseMonoid W) * mkWord W (.ofList [(a, b)]), hp1_mem⟩
    have hstep1 : p₁ ∈ (Φ (FreeInverseMonoid.mk (FreeMonoid.of (a, b)))).toPEquiv p :=
      (action_step_of_letter W hPR Φ hΦ p p₁ a b).mpr rfl
    have htail_pref : ∀ t : List (α × Bool), t <+: tail →
        (p₁ : SpecialInverseMonoid W) * mkWord W (.ofList t) ∈ P := fun t ht ↦ by
      have hmul : (p₁ : SpecialInverseMonoid W) * mkWord W (.ofList t) =
          (p : SpecialInverseMonoid W) * mkWord W (.ofList ((a, b) :: t)) := by
        rw [show FreeMonoid.ofList ((a, b) :: t) = FreeMonoid.of (a, b) * .ofList t from rfl,
          map_mul, ← mul_assoc]; rfl
      exact hmul ▸ hpref ((a, b) :: t) (List.cons_prefix_cons.mpr ⟨rfl, ht⟩)
    have hfin : (⟨(p₁ : SpecialInverseMonoid W) * mkWord W (.ofList tail),
        htail_pref tail (List.prefix_refl tail)⟩ : P) =
        ⟨(p : SpecialInverseMonoid W) * mkWord W (.ofList ((a, b) :: tail)),
          hpref ((a, b) :: tail) (List.prefix_refl _)⟩ := by
      ext; change (p₁ : SpecialInverseMonoid W) * mkWord W (.ofList tail) =
        (p : SpecialInverseMonoid W) * mkWord W (FreeMonoid.of (a, b) * .ofList tail)
      rw [map_mul, ← mul_assoc]; rfl
    have hmul : Φ (FreeInverseMonoid.mk (.ofList ((a, b) :: tail))) =
        Φ (FreeInverseMonoid.mk (.of (a, b))) * Φ (FreeInverseMonoid.mk (.ofList tail)) := by
      rw [show FreeMonoid.ofList ((a, b) :: tail) = FreeMonoid.of (a, b) * .ofList tail from rfl,
        map_mul, map_mul]
    rw [hmul, InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    exact ⟨p₁, hstep1, hfin ▸ ih p₁ htail_pref⟩

private theorem eq_mul_of_mem_action {α : Type u} (W : Set (FreeMonoid (α × Bool)))
    {P : Submonoid (SpecialInverseMonoid W)}
    (hPR : P ≤ Monoid.rightUnitSubmonoid (SpecialInverseMonoid W))
    (Φ : FreeInverseMonoid α →* InverseSemigroup.PartialPerm P)
    (hΦ : ∀ a : α, Φ (FreeInverseMonoid.of a) = partialPermOfMul hPR (of W a))
    (u : List (α × Bool)) (p q : P) :
    q ∈ (Φ (FreeInverseMonoid.mk (.ofList u))).toPEquiv p →
      (q : SpecialInverseMonoid W) = (p : SpecialInverseMonoid W) * mkWord W (.ofList u) := by
  induction u generalizing p q with
  | nil =>
    rw [FreeMonoid.ofList_nil, map_one, map_one]; intro h
    obtain rfl : p = q := Option.some.inj ((toPEquiv_one_apply_self p).symm.trans h)
    exact (mul_one (p : SpecialInverseMonoid W)).symm
  | cons g tail ih =>
    rcases g with ⟨a, b⟩
    rw [show FreeMonoid.ofList ((a, b) :: tail) = FreeMonoid.of (a, b) * .ofList tail from rfl,
      map_mul, map_mul, InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    rintro ⟨r, hr1, hr2⟩
    rw [ih r q hr2, (action_step_of_letter W hPR Φ hΦ p r a b).mp hr1, mul_assoc, ← map_mul]

/-- **Ivanov–Margolis–Meakin Proposition 4.2**: in any special inverse monoid
$M = \mathrm{Inv}\langle \alpha \mid w = 1 \ (w \in W) \rangle$, the right-unit submonoid $R_1(M)$
equals the submonoid generated by the prefixes of all defining relators $w \in W$. -/
theorem rightUnitSubmonoid_eq_closure_prefixes {α : Type u} (W : Set (FreeMonoid (α × Bool))) :
    Monoid.rightUnitSubmonoid (SpecialInverseMonoid W) =
      Submonoid.closure (mkWord W '' {p | ∃ w ∈ W, p.toList <+: w.toList}) := by
  let P : Submonoid (SpecialInverseMonoid W) :=
    Submonoid.closure (mkWord W '' {p | ∃ w ∈ W, p.toList <+: w.toList})
  have hPR : P ≤ Monoid.rightUnitSubmonoid (SpecialInverseMonoid W) :=
    Submonoid.closure_le.mpr fun _ ⟨p, ⟨w, hw, qL, hqL⟩, hp⟩ ↦ hp ▸
      Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨mkWord W (.ofList qL), by
        rw [← map_mul, show p * FreeMonoid.ofList qL = w from FreeMonoid.ext hqL,
          mkWord_eq_one_of_mem W hw]⟩
  refine le_antisymm ?_ hPR
  let Φ : FreeInverseMonoid α →* InverseSemigroup.PartialPerm P :=
    FreeInverseMonoid.lift (fun a ↦ partialPermOfMul hPR (of W a))
  have hΦ : ∀ a : α, Φ (FreeInverseMonoid.of a) = partialPermOfMul hPR (of W a) :=
    FreeInverseMonoid.lift_of _
  let Ψ : SpecialInverseMonoid W →* InverseSemigroup.PartialPerm P :=
    PresentedInverseMonoid.lift (specialInverseRel W) <| by
      rintro u v ⟨w, hw, rfl, rfl⟩; rw [map_one]
      refine InverseSemigroup.PartialPerm.ext_mem_iff fun p q ↦ ⟨fun hpq ↦ ?_, fun hpq ↦ ?_⟩
      · have hmul := eq_mul_of_mem_action W hPR Φ hΦ w.toList p q hpq
        have h1 : mkWord W (FreeMonoid.ofList w.toList) = 1 := mkWord_eq_one_of_mem W hw
        rw [h1, mul_one] at hmul; obtain rfl : p = q := Subtype.ext hmul.symm
        exact Option.mem_def.mpr (toPEquiv_one_apply_self p)
      · obtain rfl : p = q := Option.some.inj ((toPEquiv_one_apply_self p).symm.trans hpq)
        have hpref : ∀ t : List (α × Bool), t <+: w.toList →
            (p : SpecialInverseMonoid W) * mkWord W (.ofList t) ∈ P := fun t ht ↦
          P.mul_mem p.property (Submonoid.subset_closure ⟨FreeMonoid.ofList t, ⟨w, hw, ht⟩, rfl⟩)
        have hact := action_of_prefix_mem W hPR Φ hΦ p w.toList hpref
        have hpq' : (⟨(p : SpecialInverseMonoid W) * mkWord W (.ofList w.toList),
            hpref w.toList (List.prefix_refl w.toList)⟩ : P) = p := by
          ext; change (p : SpecialInverseMonoid W) * mkWord W w = p
          rw [mkWord_eq_one_of_mem W hw, mul_one]
        have hwlist : FreeMonoid.ofList w.toList = w := rfl
        rw [hpq'] at hact; exact hwlist ▸ hact
  intro x hx; obtain ⟨u, rfl⟩ := surjective_mkWord W x
  have hx1 : Ψ (mkWord W u) * star (Ψ (mkWord W u)) = 1 := by
    have hst : star (Ψ (mkWord W u)) = Ψ (star (mkWord W u)) :=
      (InverseSemigroup.map_star Ψ.toMulHom (mkWord W u)).symm
    rw [hst, ← map_mul, Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hx, map_one]
  have h1 : (1 : P) ∈ (Ψ (mkWord W u) * star (Ψ (mkWord W u))).toPEquiv (1 : P) := by
    rw [hx1]; exact Option.mem_def.mpr (toPEquiv_one_apply_self 1)
  rw [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at h1
  rcases h1 with ⟨q, hq, -⟩
  have hmul := eq_mul_of_mem_action W hPR Φ hΦ u.toList (1 : P) q hq
  have hx_eq : mkWord W u = (q : SpecialInverseMonoid W) := by
    simpa only [Submonoid.coe_one, one_mul] using hmul.symm
  exact hx_eq ▸ q.property

end RightUnitSubmonoid
end SpecialInverseMonoid

/-! ### 4. `[Nontrivial]` Bicyclic Special Inverse Monoid Witnesses -/

section BicyclicWitnesses

/-- The defining one-relator special inverse relation `p * star p = 1` for the bicyclic monoid. -/
def bicyclicSpecialRel : Set (FreeMonoid (Unit × Bool)) :=
  {FreeMonoid.of ((), true) * FreeMonoid.of ((), false)}

lemma bicyclicSpecialRel_def :
    bicyclicSpecialRel = {FreeMonoid.of ((), true) * FreeMonoid.of ((), false)} := rfl

/-- Helper proof that `Semigroup.BicyclicMonoid.p` satisfies `p * star p = 1`. -/
theorem bicyclicSpecial_rel_holds (w : FreeMonoid (Unit × Bool)) (hw : w ∈ bicyclicSpecialRel) :
    FreeInverseMonoid.evalSignedWord (fun _ : Unit ↦ Semigroup.BicyclicMonoid.p) w = 1 := by
  rcases Set.mem_singleton_iff.mp hw with rfl; simp [Semigroup.BicyclicMonoid.p_mul_q]

/-- The one-relator special inverse monoid $\mathrm{Inv}\langle p \mid p p^* = 1 \rangle$ is
isomorphic to `Semigroup.BicyclicMonoid`. -/
def bicyclicSpecialMulEquiv :
    SpecialInverseMonoid bicyclicSpecialRel ≃* Semigroup.BicyclicMonoid where
  toFun := SpecialInverseMonoid.lift bicyclicSpecialRel bicyclicSpecial_rel_holds
  invFun x := star (SpecialInverseMonoid.of bicyclicSpecialRel ()) ^ x.left *
    SpecialInverseMonoid.of bicyclicSpecialRel () ^ x.right
  left_inv x := by
    obtain ⟨w, rfl⟩ := SpecialInverseMonoid.surjective_mkWord bicyclicSpecialRel x; dsimp only
    let p := SpecialInverseMonoid.of bicyclicSpecialRel ()
    have hpq : p * star p = 1 :=
      SpecialInverseMonoid.mkWord_eq_one_of_mem bicyclicSpecialRel (Set.mem_singleton _)
    suffices ∀ xs : List (Unit × Bool),
        star p ^ (FreeInverseMonoid.evalSignedWord
          (fun _ : Unit ↦ Semigroup.BicyclicMonoid.p) (FreeMonoid.ofList xs)).left *
        p ^ (FreeInverseMonoid.evalSignedWord
          (fun _ : Unit ↦ Semigroup.BicyclicMonoid.p) (FreeMonoid.ofList xs)).right =
        SpecialInverseMonoid.mkWord bicyclicSpecialRel (FreeMonoid.ofList xs) from this w.toList
    intro xs; induction xs with
    | nil => change star p ^ (0 : ℕ) * p ^ (0 : ℕ) = 1; simp only [pow_zero, one_mul]
    | cons g xs ih =>
      rcases g with ⟨⟨⟩, b⟩
      rw [show FreeMonoid.ofList (((), b) :: xs) = FreeMonoid.of ((), b) * .ofList xs from rfl,
        FreeInverseMonoid.evalSignedWord_mul, map_mul, ← ih]
      let e := FreeInverseMonoid.evalSignedWord
        (fun _ : Unit ↦ Semigroup.BicyclicMonoid.p) (FreeMonoid.ofList xs)
      cases b with
      | true =>
        simp only [FreeInverseMonoid.evalSignedWord_of_true, Semigroup.BicyclicMonoid.mul_left,
          Semigroup.BicyclicMonoid.mul_right, SpecialInverseMonoid.mkWord_of_true]
        change star p ^ (0 + e.left - min 1 e.left) * p ^ (1 + e.right - min 1 e.left) =
          p * (star p ^ e.left * p ^ e.right)
        rcases e.left with _ | k
        · simp only [zero_add, Nat.min_zero, Nat.sub_zero, pow_zero, one_mul]
          rw [add_comm 1 e.right, pow_succ']
        · rw [show min 1 (k + 1) = 1 by omega, show 0 + (k + 1) - 1 = k by omega,
            show 1 + e.right - 1 = e.right by omega, pow_succ', ← mul_assoc, ← mul_assoc, hpq,
            one_mul]
      | false =>
        simp only [FreeInverseMonoid.evalSignedWord_of_false, Semigroup.BicyclicMonoid.mul_left,
          Semigroup.BicyclicMonoid.mul_right, SpecialInverseMonoid.mkWord_of_false]
        have hqleft : (star Semigroup.BicyclicMonoid.p).left = 1 := rfl
        have hqright : (star Semigroup.BicyclicMonoid.p).right = 0 := rfl
        rw [hqleft, hqright, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero,
          zero_add, add_comm 1 e.left, pow_succ', mul_assoc]
  right_inv x := by
    dsimp only; rw [map_mul, map_pow, map_pow, SpecialInverseMonoid.lift_star,
      SpecialInverseMonoid.lift_of]
    exact Semigroup.BicyclicMonoid.q_pow_mul_p_pow x.left x.right
  map_mul' := (SpecialInverseMonoid.lift bicyclicSpecialRel bicyclicSpecial_rel_holds).map_mul

instance instNontrivial_bicyclicSpecial : Nontrivial (SpecialInverseMonoid bicyclicSpecialRel) :=
  ⟨⟨1, SpecialInverseMonoid.of bicyclicSpecialRel (), fun h ↦ by
    have := congrArg bicyclicSpecialMulEquiv h; simp only [map_one] at this
    exact one_ne_zero (congrArg Semigroup.BicyclicMonoid.right this).symm⟩⟩

/-- In `SpecialInverseMonoid bicyclicSpecialRel`, `star (of ()) ∉ R₁`. -/
theorem star_of_notMem_rightUnitSubmonoid_bicyclicSpecial :
    star (SpecialInverseMonoid.of bicyclicSpecialRel ()) ∉
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid bicyclicSpecialRel) := by
  intro h
  have heq := Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp h; rw [star_star] at heq
  have h1 := congrArg bicyclicSpecialMulEquiv heq; simp only [map_mul, map_one] at h1
  exact one_ne_zero ((rfl : (star Semigroup.BicyclicMonoid.p * Semigroup.BicyclicMonoid.p).left =
    1).symm.trans (congrArg Semigroup.BicyclicMonoid.left h1))

end BicyclicWitnesses
end
