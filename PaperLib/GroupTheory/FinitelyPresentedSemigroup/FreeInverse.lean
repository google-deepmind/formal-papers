module

public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.ReesQuotient

/-!
# Partial Transformations, Free Inverse Semigroups, and Schein's Presentation of $FI_1$

This module develops the monoid of partial transformations $\mathcal{PT}(X)$ under left-to-right
composition, the general non-unital free inverse semigroup `FreeInverseSemigroup α` via Wagner's
congruence on `FreeSemigroup (α × Bool)`, the explicit integer-triple model
`InverseSemigroup.MonogenicFreeInverse` ($FI_1$) of the monogenic free inverse semigroup together
with its idempotent semilattice, natural partial order, $\mathcal{D}$-classes, and cofinite ideals,
Schein's positive semigroup presentation of $FI_1$, and `FreeInverseSemigroup Unit ≃* FI_1`.

## Main declarations

- `Semigroup.PartialTrans`, `Semigroup.PartialTrans.instMonoid`, `Semigroup.PartialTrans.empty`:
  partial transformations $\mathcal{PT}(X)$ under left-to-right `Option.bind` composition.
- `FreeSemigroup.signedStar`, `wagnerSemigroupRel`, `wagnerSemigroupCon`, `FreeInverseSemigroup`,
  `FreeInverseSemigroup.mk`, `FreeInverseSemigroup.of`, `FreeInverseSemigroup.lift`,
  `FreeInverseSemigroup.liftEquiv`: non-unital free inverse semigroups and universal property.
- `InverseSemigroup.MonogenicFreeInverse`, `InverseSemigroup.MonogenicFreeInverse.toIntTriple`,
  `InverseSemigroup.MonogenicFreeInverse.range_toIntTriple`,
  `InverseSemigroup.MonogenicFreeInverse.instInverseSemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.gen`, `InverseSemigroup.MonogenicFreeInverse.genInv`,
  `InverseSemigroup.MonogenicFreeInverse.swapMulEquiv`: integer-triple model of $FI_1$, reflection
  automorphism, positive-power formulas, idempotents (`idem`, `idempotentOrderIso`), and
  $\mathcal{D}$-classes (`dClass`, `cSet`, `idealFrom`).
- `InverseSemigroup.MonogenicFreeInverse.genEval`,
  `InverseSemigroup.MonogenicFreeInverse.scheinRels`,
  `InverseSemigroup.MonogenicFreeInverse.normalWord`,
  `InverseSemigroup.MonogenicFreeInverse.ker_lift_genEval_eq_con_scheinRels`,
  `InverseSemigroup.MonogenicFreeInverse.presentedScheinMulEquiv`,
  `InverseSemigroup.MonogenicFreeInverse.freeInverseUnitMulEquiv`,
  `InverseSemigroup.MonogenicFreeInverse.liftEquiv`: Schein's semigroup presentation of $FI_1$,
  universal isomorphism $FI(\{*\}) \cong FI_1$, and monogenic universal property.

## References

* Jung Won Cho, Nik Ruskuc, *On Finite Presentability of Subsemigroups of the Monogenic Free
  Inverse Semigroup*, arXiv:2404.05244 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v

/-! ### 1. Partial Transformation Monoid $\mathcal{PT}(X)$ -/

namespace Semigroup

/-- The monoid $\mathcal{PT}(X)$ of partial transformations on `X`, modeled as `X → Option X` under
left-to-right composition `(f * g).toFun x = (f.toFun x).bind g.toFun`. -/
@[ext] structure PartialTrans (X : Type u) where
  /-- Pointwise partial evaluation map `X → Option X`. -/
  toFun : X → Option X

namespace PartialTrans
variable {X : Type u}

/-- Canonical bijection between `PartialTrans X` and `X → Option X`. -/
def equivFun : PartialTrans X ≃ (X → Option X) := ⟨toFun, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equivFun_apply (f : PartialTrans X) : equivFun f = f.toFun := rfl
@[simp, grind =] lemma equivFun_symm_apply (g : X → Option X) : equivFun.symm g = ⟨g⟩ := rfl

/-- Left-to-right composition `(f * g).toFun x = (f.toFun x).bind g.toFun` on `PartialTrans X`. -/
instance instMul : Mul (PartialTrans X) := ⟨fun f g ↦ ⟨fun x ↦ (f.toFun x).bind g.toFun⟩⟩
/-- Identity partial transformation `some : X → Option X` on `PartialTrans X`. -/
instance instOne : One (PartialTrans X) := ⟨⟨some⟩⟩
@[simp, grind =] lemma mul_toFun (f g : PartialTrans X) (x : X) :
    (f * g).toFun x = (f.toFun x).bind g.toFun := rfl
@[simp, grind =] lemma one_toFun (x : X) : (1 : PartialTrans X).toFun x = some x := rfl
lemma one_toFun_eq : (1 : PartialTrans X).toFun = some := rfl

/-- Monoid structure on `PartialTrans X` under left-to-right composition. -/
instance instMonoid : Monoid (PartialTrans X) where
  mul_assoc f g h := PartialTrans.ext (funext fun x ↦ Option.bind_assoc (f.toFun x) g.toFun h.toFun)
  one_mul _ := PartialTrans.ext rfl
  mul_one f := PartialTrans.ext (funext fun x ↦ by rw [mul_toFun]; cases f.toFun x <;> rfl)

/-- `Inhabited` instance on `PartialTrans X` pointed at `1`. -/
instance instInhabited : Inhabited (PartialTrans X) := ⟨1⟩

/-- The nowhere-defined empty partial transformation `fun _ ↦ none` in `PartialTrans X`. -/
def empty : PartialTrans X := ⟨fun _ ↦ none⟩
lemma empty_def : (empty : PartialTrans X) = ⟨fun _ ↦ none⟩ := rfl
@[simp, grind =] lemma empty_toFun (x : X) : (empty : PartialTrans X).toFun x = none := rfl
@[simp, grind =] lemma empty_mul (f : PartialTrans X) : empty * f = empty := PartialTrans.ext rfl
@[simp, grind =] lemma mul_empty (f : PartialTrans X) : f * empty = empty :=
  PartialTrans.ext (funext fun x ↦ by rw [mul_toFun, empty_toFun]; cases f.toFun x <;> rfl)

/-- `PartialTrans X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (PartialTrans X) :=
  Finite.of_equiv (X → Option X) equivFun.symm

/-- Decidable equality on `PartialTrans X` when `X` is a decidable `Fintype`. -/
instance instDecidableEq [Fintype X] [DecidableEq X] : DecidableEq (PartialTrans X) :=
  equivFun.decidableEq

/-- `PartialTrans X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (PartialTrans X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨1, empty, fun h ↦ by simpa using congrArg (fun f : PartialTrans X ↦ f.toFun x) h⟩⟩

end PartialTrans
end Semigroup

/-! ### 2. Non-Unital Free Inverse Semigroup `FreeInverseSemigroup α` -/

namespace FreeSemigroup
variable {α : Type u}

/-- Formal signed-word involution on `FreeSemigroup (α × Bool)`, reversing letter order and
negating every polarity bit `(a, !b)`. -/
def signedStar (w : FreeSemigroup (α × Bool)) : FreeSemigroup (α × Bool) :=
  MulOpposite.unop (FreeSemigroup.lift (fun p ↦ MulOpposite.op (of (p.1, !p.2))) w)
lemma signedStar_def (w : FreeSemigroup (α × Bool)) :
    w.signedStar =
      MulOpposite.unop (FreeSemigroup.lift (fun p ↦ MulOpposite.op (of (p.1, !p.2))) w) := rfl
@[simp, grind =] lemma signedStar_of (p : α × Bool) : (of p).signedStar = of (p.1, !p.2) := rfl
@[simp, grind =] lemma signedStar_mul (u v : FreeSemigroup (α × Bool)) :
    (u * v).signedStar = v.signedStar * u.signedStar := by
  simp only [signedStar_def, map_mul, MulOpposite.unop_mul]
@[simp, grind =] lemma signedStar_signedStar (w : FreeSemigroup (α × Bool)) :
    w.signedStar.signedStar = w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp only [signedStar_of, Bool.not_not]
  | ih2 _ _ ih₁ ih₂ => simp only [signedStar_mul, ih₁, ih₂]
@[simp, grind =] lemma toList_signedStar (w : FreeSemigroup (α × Bool)) :
    w.signedStar.toList = FreeGroup.invRev w.toList := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 p v _ ihv =>
    rcases p with ⟨a, b⟩
    rw [signedStar_mul, signedStar_of, toList_mul, toList_mul, toList_of, toList_of,
      List.singleton_append, FreeGroup.invRev_cons, ihv]
    rfl

end FreeSemigroup

/-- Defining Wagner semigroup relation on `FreeSemigroup (α × Bool)`: regularity
`u * u.signedStar * u ~ u` and idempotent commutation
`u * u.signedStar * v * v.signedStar ~ v * v.signedStar * u * u.signedStar`. -/
inductive wagnerSemigroupRel (α : Type u) :
    FreeSemigroup (α × Bool) → FreeSemigroup (α × Bool) → Prop
  /-- Regularity law `(u * u.signedStar * u) ~ u`. -/
  | regular (u : FreeSemigroup (α × Bool)) : wagnerSemigroupRel α (u * u.signedStar * u) u
  /-- Commutation of word idempotents `(u * u† * v * v†) ~ (v * v† * u * u†)`. -/
  | idemp_comm (u v : FreeSemigroup (α × Bool)) :
      wagnerSemigroupRel α (u * u.signedStar * v * v.signedStar)
        (v * v.signedStar * u * u.signedStar)

/-- Characterization of `wagnerSemigroupRel α`. -/
theorem wagnerSemigroupRel_iff {α : Type u} {x y : FreeSemigroup (α × Bool)} :
    wagnerSemigroupRel α x y ↔
      (∃ u, x = u * u.signedStar * u ∧ y = u) ∨
        (∃ u v, x = u * u.signedStar * v * v.signedStar ∧
          y = v * v.signedStar * u * u.signedStar) := by
  constructor
  · rintro (_ | _); exacts [.inl ⟨_, rfl, rfl⟩, .inr ⟨_, _, rfl, rfl⟩]
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩); exacts [.regular _, .idemp_comm _ _]

/-- The Wagner congruence `conGen (wagnerSemigroupRel α)` on `FreeSemigroup (α × Bool)`. -/
def wagnerSemigroupCon (α : Type u) : Con (FreeSemigroup (α × Bool)) :=
  conGen (wagnerSemigroupRel α)
lemma wagnerSemigroupCon_def (α : Type u) :
    wagnerSemigroupCon α = conGen (wagnerSemigroupRel α) := rfl

/-- `wagnerSemigroupCon α` is invariant under `FreeSemigroup.signedStar`. -/
theorem wagnerSemigroupCon_signedStar {α : Type u} {u v : FreeSemigroup (α × Bool)}
    (h : wagnerSemigroupCon α u v) : wagnerSemigroupCon α u.signedStar v.signedStar := by
  induction h with
  | of _ y hxy =>
    cases hxy with
    | regular =>
      exact ConGen.Rel.of _ _ <| by
        simpa only [FreeSemigroup.signedStar_mul, FreeSemigroup.signedStar_signedStar,
          mul_assoc] using wagnerSemigroupRel.regular y.signedStar
    | idemp_comm a b =>
      simp only [FreeSemigroup.signedStar_mul, FreeSemigroup.signedStar_signedStar, mul_assoc]
      exact ConGen.Rel.of _ _ (by simpa only [mul_assoc] using wagnerSemigroupRel.idemp_comm b a)
  | refl x => exact (wagnerSemigroupCon α).refl x.signedStar
  | symm _ ih => exact (wagnerSemigroupCon α).symm ih
  | trans _ _ ih₁ ih₂ => exact (wagnerSemigroupCon α).trans ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [FreeSemigroup.signedStar_mul, FreeSemigroup.signedStar_mul]
    exact (wagnerSemigroupCon α).mul ih₂ ih₁

/-- The non-unital *free inverse semigroup* on `α`, defined as `(wagnerSemigroupCon α).Quotient`. -/
def FreeInverseSemigroup (α : Type u) : Type u := (wagnerSemigroupCon α).Quotient

namespace FreeInverseSemigroup
variable {α : Type u}

lemma def_eq (α : Type u) : FreeInverseSemigroup α = (wagnerSemigroupCon α).Quotient := rfl
/-- Auxiliary `Semigroup` instance on `FreeInverseSemigroup α`. -/
@[instance_reducible] def instSemigroupAux (α : Type u) : Semigroup (FreeInverseSemigroup α) :=
  inferInstanceAs (Semigroup (wagnerSemigroupCon α).Quotient)
attribute [local instance] instSemigroupAux

/-- Canonical quotient homomorphism `FreeSemigroup (α × Bool) →ₙ* FreeInverseSemigroup α`. -/
def mk : FreeSemigroup (α × Bool) →ₙ* FreeInverseSemigroup α := (wagnerSemigroupCon α).mkMulHom
lemma mk_def : (mk : FreeSemigroup (α × Bool) →ₙ* FreeInverseSemigroup α) =
    (wagnerSemigroupCon α).mkMulHom := rfl
/-- Surjectivity of `FreeInverseSemigroup.mk`. -/
theorem surjective_mk :
    Function.Surjective (mk : FreeSemigroup (α × Bool) → FreeInverseSemigroup α) :=
  Quotient.mk''_surjective

/-- Quotient induction principle on `FreeInverseSemigroup α`. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : FreeInverseSemigroup α → Prop} (x : FreeInverseSemigroup α)
    (h : ∀ w : FreeSemigroup (α × Bool), motive (mk w)) : motive x := Quotient.ind h x
@[simp, grind =] theorem mk_eq_mk_iff {u v : FreeSemigroup (α × Bool)} :
    mk u = mk v ↔ wagnerSemigroupCon α u v := Quotient.eq
/-- Defining Wagner relations hold in `FreeInverseSemigroup α`. -/
theorem mk_eq_mk_of_rel {u v : FreeSemigroup (α × Bool)} (h : wagnerSemigroupRel α u v) :
    mk u = mk v := mk_eq_mk_iff.mpr (ConGen.Rel.of u v h)

/-- Auxiliary `Star` instance on `FreeInverseSemigroup α`. -/
@[instance_reducible] def instStarAux (α : Type u) : Star (FreeInverseSemigroup α) where
  star := Quotient.lift (fun w ↦ mk w.signedStar) fun _ _ h ↦
    mk_eq_mk_iff.mpr (wagnerSemigroupCon_signedStar h)
attribute [local instance] instStarAux

/-- Auxiliary `InvolutiveStar` instance on `FreeInverseSemigroup α`. -/
@[instance_reducible] def instInvolutiveStarAux (α : Type u) :
    InvolutiveStar (FreeInverseSemigroup α) where
  star_involutive x := by induction x with | h w => change mk w.signedStar.signedStar = mk w; simp
attribute [local instance] instInvolutiveStarAux

/-- Auxiliary `StarMul` instance on `FreeInverseSemigroup α`. -/
@[instance_reducible] def instStarMulAux (α : Type u) : StarMul (FreeInverseSemigroup α) where
  star_mul x y := by
    induction x with | h u => induction y with | h v =>
      change mk (u * v).signedStar = mk v.signedStar * mk u.signedStar
      rw [FreeSemigroup.signedStar_mul, map_mul]
attribute [local instance] instStarMulAux

/-- Canonical `InverseSemigroup` structure on `FreeInverseSemigroup α`. -/
instance instInverseSemigroup (α : Type u) : InverseSemigroup (FreeInverseSemigroup α) :=
  { instSemigroupAux α, instStarMulAux α with
    mul_star_mul_self := fun x ↦ by
      induction x with | h w => exact mk_eq_mk_of_rel (wagnerSemigroupRel.regular w)
    comm_of_idempotent := fun {e f} he hf ↦ by
      have hreg : ∀ x : FreeInverseSemigroup α, x * star x * x = x := fun x ↦ by
        induction x with | h w => exact mk_eq_mk_of_rel (wagnerSemigroupRel.regular w)
      have hcomm : ∀ x y : FreeInverseSemigroup α,
          (x * star x) * (y * star y) = (y * star y) * (x * star x) := fun x y ↦ by
        induction x with | h u => induction y with | h v =>
          change mk (u * u.signedStar) * mk (v * v.signedStar) =
            mk (v * v.signedStar) * mk (u * u.signedStar)
          rw [← map_mul, ← map_mul]
          exact mk_eq_mk_of_rel (by simpa only [mul_assoc] using wagnerSemigroupRel.idemp_comm u v)
      have hrep : ∀ a : FreeInverseSemigroup α, IsIdempotentElem a →
          a = a * star a * (star a * star (star a)) := fun a ha ↦ by
        calc a = a * star a * a := (hreg a).symm
          _ = a * star (a * a) * a := by rw [ha.eq]
          _ = a * star a * (star a * star (star a)) := by
            rw [star_mul, star_star]; simp only [mul_assoc]
      have hswap : ∀ a b : FreeInverseSemigroup α,
          (a * star a * (star a * star (star a))) * (b * star b) =
            (b * star b) * (a * star a * (star a * star (star a))) := fun a b ↦ by
        rw [mul_assoc (a * star a), hcomm (star a) b, ← mul_assoc (a * star a), hcomm a b,
          mul_assoc (b * star b)]
      rw [hrep e he, hrep f hf, ← mul_assoc, hswap e f, mul_assoc (f * star f), hswap e (star f),
        ← mul_assoc] }

@[simp, grind =] lemma star_mk (w : FreeSemigroup (α × Bool)) : star (mk w) = mk w.signedStar := rfl
/-- Canonical generator map `α → FreeInverseSemigroup α` sending `a` to `mk (.of (a, true))`. -/
def of (a : α) : FreeInverseSemigroup α := mk (.of (a, true))
lemma of_def (a : α) : of a = mk (.of (a, true)) := rfl
@[simp, grind =] lemma mk_of_true (a : α) : mk (.of (a, true)) = of a := rfl
@[simp, grind =] lemma mk_of_false (a : α) : mk (.of (a, false)) = star (of a) := rfl
/-- `FreeInverseSemigroup α` is nonempty whenever `α` is nonempty. -/
instance instNonempty [Nonempty α] : Nonempty (FreeInverseSemigroup α) :=
  let ⟨a⟩ := ‹Nonempty α›; ⟨of a⟩

/-- Two semigroup homomorphisms out of `FreeInverseSemigroup α` into an inverse semigroup agree iff
they agree on `of a` for all `a : α`. -/
@[ext] theorem hom_ext {S : Type v} [InverseSemigroup S] {f g : FreeInverseSemigroup α →ₙ* S}
    (h : ∀ a : α, f (of a) = g (of a)) : f = g :=
  DFunLike.ext f g fun x ↦ by
    induction x with | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 p =>
      rcases p with ⟨a, b⟩; cases b with
      | true => exact h a
      | false => rw [mk_of_false, InverseSemigroup.map_star f, InverseSemigroup.map_star g, h a]
    | ih2 p v ihp ihv =>
      change f (mk (.of p) * mk v) = g (mk (.of p) * mk v); rw [map_mul, map_mul, ihp, ihv]

section EvalLift
variable {S : Type v}

/-- Evaluation of a signed word `w : FreeSemigroup (α × Bool)` in a semigroup with `Star`. -/
def evalSignedWord [Semigroup S] [Star S] (f : α → S) : FreeSemigroup (α × Bool) →ₙ* S :=
  FreeSemigroup.lift (fun p ↦ cond p.2 (f p.1) (star (f p.1)))
lemma evalSignedWord_def [Semigroup S] [Star S] (f : α → S) :
    evalSignedWord f = FreeSemigroup.lift (fun p ↦ cond p.2 (f p.1) (star (f p.1))) := rfl
@[simp, grind =] lemma evalSignedWord_of_true [Semigroup S] [Star S] (f : α → S) (a : α) :
    evalSignedWord f (.of (a, true)) = f a := rfl
@[simp, grind =] lemma evalSignedWord_of_false [Semigroup S] [Star S] (f : α → S) (a : α) :
    evalSignedWord f (.of (a, false)) = star (f a) := rfl

/-- `evalSignedWord f` intertwines `FreeSemigroup.signedStar` with `star`. -/
@[simp, grind =] theorem evalSignedWord_signedStar [Semigroup S] [StarMul S] (f : α → S)
    (w : FreeSemigroup (α × Bool)) :
    evalSignedWord f w.signedStar = star (evalSignedWord f w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 p => rcases p with ⟨_, b⟩; cases b <;> simp
  | ih2 _ _ ihp ihv => simp only [FreeSemigroup.signedStar_mul, map_mul, star_mul, ihp, ihv]

variable [InverseSemigroup S]

/-- `evalSignedWord f` factors through `wagnerSemigroupCon α`. -/
theorem evalSignedWord_wagnerSemigroupCon (f : α → S) :
    wagnerSemigroupCon α ≤ Con.ker (evalSignedWord f) :=
  Con.conGen_le.mpr fun _ _ hxy ↦ by
    cases hxy with
    | regular u =>
      change evalSignedWord f _ = evalSignedWord f _
      simp only [map_mul, evalSignedWord_signedStar, InverseSemigroup.mul_star_mul_self]
    | idemp_comm u v =>
      change evalSignedWord f _ = evalSignedWord f _
      simp only [map_mul, evalSignedWord_signedStar, mul_assoc]
      simpa only [mul_assoc] using InverseSemigroup.comm_of_idempotent
        (InverseSemigroup.mul_star_self_mem_idempotents (evalSignedWord f u))
        (InverseSemigroup.mul_star_self_mem_idempotents (evalSignedWord f v))

/-- Universal lift `(α → S) → (FreeInverseSemigroup α →ₙ* S)` into any inverse semigroup `S`. -/
def lift (f : α → S) : FreeInverseSemigroup α →ₙ* S where
  toFun q := Con.liftOn q (evalSignedWord f) fun _ _ hab ↦
    evalSignedWord_wagnerSemigroupCon f hab
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun w₁ w₂ ↦ map_mul (evalSignedWord f) w₁ w₂
@[simp, grind =] theorem lift_mk (f : α → S) (w : FreeSemigroup (α × Bool)) :
    lift f (mk w) = evalSignedWord f w := rfl
@[simp, grind =] theorem lift_of (f : α → S) (a : α) : lift f (of a) = f a := rfl
@[simp, grind =] theorem lift_star (f : α → S) (x : FreeInverseSemigroup α) :
    lift f (star x) = star (lift f x) := InverseSemigroup.map_star (lift f) x
/-- Uniqueness of `FreeInverseSemigroup.lift`. -/
theorem lift_unique (f : α → S) (φ : FreeInverseSemigroup α →ₙ* S)
    (hφ : ∀ a : α, φ (of a) = f a) : φ = lift f := hom_ext fun a ↦ by rw [hφ, lift_of]

/-- Universal property equivalence `(FreeInverseSemigroup α →ₙ* S) ≃ (α → S)`. -/
def liftEquiv : (FreeInverseSemigroup α →ₙ* S) ≃ (α → S) where
  toFun φ a := φ (of a); invFun := lift
  left_inv φ := (lift_unique _ φ fun _ ↦ rfl).symm; right_inv _ := rfl
@[simp, grind =] lemma liftEquiv_apply (φ : FreeInverseSemigroup α →ₙ* S) (a : α) :
    liftEquiv φ a = φ (of a) := rfl
@[simp, grind =] lemma liftEquiv_symm_apply (f : α → S) : liftEquiv.symm f = lift f := rfl

end EvalLift
end FreeInverseSemigroup

/-! ### 3. Canonical Monogenic Free Inverse Semigroup Model $FI_1$ -/

namespace InverseSemigroup

/-- Canonical integer-triple model $FI_1 = \{(-a, p, b) \in \mathbb{Z}^3 : a, b \ge 0,\,
a + b > 0,\, -a \le p \le b\}$ of the monogenic free inverse semigroup. -/
@[ext] structure MonogenicFreeInverse where
  /-- Left non-negative excursion parameter $a \ge 0$ (representing left endpoint $-a$). -/
  a : ℕ
  /-- Net translation / displacement $p \in [-a, b]$. -/
  p : ℤ
  /-- Right non-negative excursion parameter $b \ge 0$ (representing right endpoint $b$). -/
  b : ℕ
  /-- Non-emptiness of the Munn interval: $a + b > 0$. -/
  add_pos : 0 < a + b
  /-- Left endpoint bound $-a \le p$. -/
  neg_a_le : -(a : ℤ) ≤ p
  /-- Right endpoint bound $p \le b$. -/
  le_b : p ≤ (b : ℤ)
  deriving DecidableEq

namespace MonogenicFreeInverse

/-- Extensionality for `MonogenicFreeInverse` via `ℤ`-cast coordinates. -/
protected lemma ext_int {x y : MonogenicFreeInverse}
    (ha : (x.a : ℤ) = (y.a : ℤ)) (hp : x.p = y.p) (hb : (x.b : ℤ) = (y.b : ℤ)) : x = y :=
  MonogenicFreeInverse.ext (Nat.cast_injective ha) hp (Nat.cast_injective hb)

/-- Embedding `MonogenicFreeInverse → ℤ × ℤ × ℤ` sending `⟨a, p, b, ...⟩` to `(-a, p, b)`. -/
def toIntTriple (x : MonogenicFreeInverse) : ℤ × ℤ × ℤ := (-(x.a : ℤ), x.p, (x.b : ℤ))
lemma toIntTriple_def (x : MonogenicFreeInverse) :
    toIntTriple x = (-(x.a : ℤ), x.p, (x.b : ℤ)) := rfl
@[simp, grind =] lemma fst_toIntTriple (x : MonogenicFreeInverse) :
    (toIntTriple x).1 = -(x.a : ℤ) := rfl
@[simp, grind =] lemma fst_snd_toIntTriple (x : MonogenicFreeInverse) :
    (toIntTriple x).2.1 = x.p := rfl
@[simp, grind =] lemma snd_snd_toIntTriple (x : MonogenicFreeInverse) :
    (toIntTriple x).2.2 = (x.b : ℤ) := rfl

/-- `MonogenicFreeInverse.toIntTriple` is injective. -/
theorem toIntTriple_injective : Function.Injective toIntTriple := fun _ _ h ↦ by
  simp only [toIntTriple_def, Prod.mk.injEq, neg_inj] at h
  exact MonogenicFreeInverse.ext_int h.1 h.2.1 h.2.2

/-- Exact range characterization of `MonogenicFreeInverse.toIntTriple` in `ℤ × ℤ × ℤ`. -/
theorem range_toIntTriple :
    Set.range toIntTriple =
      {t : ℤ × ℤ × ℤ | t.1 ≤ 0 ∧ 0 ≤ t.2.2 ∧ 0 < -t.1 + t.2.2 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} := by
  ext ⟨t₁, t₂, t₃⟩
  simp only [Set.mem_range, toIntTriple_def, Prod.mk.injEq, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨ht₁, ht₃, hpos, hle₁, hle₂⟩ ↦ ?_⟩
  · rintro ⟨x, rfl, rfl, rfl⟩
    have := x.add_pos; have := x.neg_a_le; have := x.le_b; omega
  · refine ⟨⟨(-t₁).toNat, t₂, t₃.toNat, by omega, by omega, by omega⟩,
      by dsimp; omega, rfl, by dsimp; omega⟩

/-- Multiplication on `MonogenicFreeInverse`:
`((-a₁, p₁, b₁) * (-a₂, p₂, b₂)) = (-max a₁ (a₂ - p₁), p₁ + p₂, max b₁ (b₂ + p₁))`. -/
instance instMul : Mul MonogenicFreeInverse where
  mul x y :=
    { a := Int.toNat (max (x.a : ℤ) ((y.a : ℤ) - x.p))
      p := x.p + y.p
      b := Int.toNat (max (x.b : ℤ) ((y.b : ℤ) + x.p))
      add_pos := by have := x.add_pos; omega
      neg_a_le := by have := x.neg_a_le; have := y.neg_a_le; omega
      le_b := by have := x.le_b; have := y.le_b; omega }

lemma mul_a (x y : MonogenicFreeInverse) :
    (x * y).a = Int.toNat (max (x.a : ℤ) ((y.a : ℤ) - x.p)) := rfl
@[simp, grind =] lemma mul_p (x y : MonogenicFreeInverse) : (x * y).p = x.p + y.p := rfl
lemma mul_b (x y : MonogenicFreeInverse) :
    (x * y).b = Int.toNat (max (x.b : ℤ) ((y.b : ℤ) + x.p)) := rfl
@[simp, grind =] theorem coe_mul_a (x y : MonogenicFreeInverse) :
    ((x * y).a : ℤ) = max (x.a : ℤ) ((y.a : ℤ) - x.p) := by
  rw [mul_a, Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _))]
@[simp, grind =] theorem coe_mul_b (x y : MonogenicFreeInverse) :
    ((x * y).b : ℤ) = max (x.b : ℤ) ((y.b : ℤ) + x.p) := by
  rw [mul_b, Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _))]
@[simp, grind =] theorem toIntTriple_mul (x y : MonogenicFreeInverse) :
    toIntTriple (x * y) =
      (min (-(x.a : ℤ)) (x.p - (y.a : ℤ)), x.p + y.p, max (x.b : ℤ) ((y.b : ℤ) + x.p)) := by
  rw [toIntTriple_def, coe_mul_a, mul_p, coe_mul_b]; exact Prod.ext (by omega) rfl

/-- Semigroup inverse involution `star (-a, p, b) = (-(a + p), -p, b - p)` on $FI_1$. -/
instance instStar : Star MonogenicFreeInverse where
  star x :=
    { a := Int.toNat ((x.a : ℤ) + x.p)
      p := -x.p
      b := Int.toNat ((x.b : ℤ) - x.p)
      add_pos := by have := x.add_pos; have := x.neg_a_le; have := x.le_b; omega
      neg_a_le := by have := x.neg_a_le; omega
      le_b := by have := x.le_b; omega }

lemma star_a (x : MonogenicFreeInverse) : (star x).a = Int.toNat ((x.a : ℤ) + x.p) := rfl
@[simp, grind =] lemma star_p (x : MonogenicFreeInverse) : (star x).p = -x.p := rfl
lemma star_b (x : MonogenicFreeInverse) : (star x).b = Int.toNat ((x.b : ℤ) - x.p) := rfl
@[simp, grind =] theorem coe_star_a (x : MonogenicFreeInverse) :
    ((star x).a : ℤ) = (x.a : ℤ) + x.p := by have := x.neg_a_le; rw [star_a]; omega
@[simp, grind =] theorem coe_star_b (x : MonogenicFreeInverse) :
    ((star x).b : ℤ) = (x.b : ℤ) - x.p := by have := x.le_b; rw [star_b]; omega
@[simp, grind =] theorem toIntTriple_star (x : MonogenicFreeInverse) :
    toIntTriple (star x) = (-((x.a : ℤ) + x.p), -x.p, (x.b : ℤ) - x.p) := by
  simp only [toIntTriple_def, coe_star_a, star_p, coe_star_b]
@[simp, grind =] lemma star_add_eq (x : MonogenicFreeInverse) :
    (star x).a + (star x).b = x.a + x.b := by
  apply Nat.cast_injective (R := ℤ); push_cast; rw [coe_star_a, coe_star_b]; omega

/-- Semigroup structure on `MonogenicFreeInverse`. -/
instance instSemigroup : Semigroup MonogenicFreeInverse where
  mul_assoc x y z := MonogenicFreeInverse.ext_int (by simp only [coe_mul_a, mul_p]; omega)
    (by simp only [mul_p]; omega) (by simp only [coe_mul_b, mul_p]; omega)

/-- Involutive star structure on `MonogenicFreeInverse`. -/
instance instInvolutiveStar : InvolutiveStar MonogenicFreeInverse where
  star_involutive x := MonogenicFreeInverse.ext_int (by simp only [coe_star_a, star_p]; omega)
    (by simp only [star_p, neg_neg]) (by simp only [coe_star_b, star_p]; omega)

/-- Anti-multiplicative star structure on `MonogenicFreeInverse`. -/
instance instStarMul : StarMul MonogenicFreeInverse where
  star_mul x y := MonogenicFreeInverse.ext_int
    (by simp only [coe_star_a, coe_mul_a, mul_p, star_p]; omega)
    (by simp only [star_p, mul_p]; omega)
    (by simp only [coe_star_b, coe_mul_b, mul_p, star_p]; omega)

/-- `InverseSemigroup` structure on `MonogenicFreeInverse`. -/
instance instInverseSemigroup : InverseSemigroup MonogenicFreeInverse where
  mul_star_mul_self x := MonogenicFreeInverse.ext_int
    (by simp only [coe_mul_a, coe_star_a, mul_p, star_p]; omega)
    (by simp only [mul_p, star_p]; omega)
    (by simp only [coe_mul_b, coe_star_b, mul_p, star_p]; omega)
  comm_of_idempotent {e f} he hf := by
    have hep : e.p = 0 := by have := congrArg p he; simp only [mul_p] at this; omega
    have hfp : f.p = 0 := by have := congrArg p hf; simp only [mul_p] at this; omega
    exact MonogenicFreeInverse.ext_int (by simp only [coe_mul_a, hep, hfp]; omega)
      (by simp only [mul_p, hep, hfp]) (by simp only [coe_mul_b, hep, hfp]; omega)

/-- Canonical monogenic generator `(0, 1, 1)` of `MonogenicFreeInverse`. -/
def gen : MonogenicFreeInverse := ⟨0, 1, 1, by omega, by omega, by omega⟩
/-- Inverse generator `star gen = (-1, -1, 0)` of `MonogenicFreeInverse`. -/
def genInv : MonogenicFreeInverse := star gen
lemma genInv_def : genInv = star gen := rfl
@[simp, grind =] lemma gen_a : gen.a = 0 := rfl
@[simp, grind =] lemma gen_p : gen.p = 1 := rfl
@[simp, grind =] lemma gen_b : gen.b = 1 := rfl
@[simp, grind =] lemma toIntTriple_gen : toIntTriple gen = (0, 1, 1) := rfl
@[simp, grind =] lemma genInv_a : genInv.a = 1 := rfl
@[simp, grind =] lemma genInv_p : genInv.p = -1 := rfl
@[simp, grind =] lemma genInv_b : genInv.b = 0 := rfl
@[simp, grind =] lemma toIntTriple_genInv : toIntTriple genInv = (-1, -1, 0) := rfl
@[simp, grind =] lemma star_gen : star gen = genInv := rfl
@[simp, grind =] lemma star_genInv : star genInv = gen := star_star gen

/-- `gen` and `genInv` are distinct elements of `MonogenicFreeInverse`. -/
theorem gen_ne_genInv : gen ≠ genInv := fun h ↦ by
  have := congrArg p h; simp only [gen_p, genInv_p] at this; omega

/-- `Inhabited` instance on `MonogenicFreeInverse` pointed at `gen`. -/
instance instInhabited : Inhabited MonogenicFreeInverse := ⟨gen⟩
/-- `MonogenicFreeInverse` is countable via `toIntTriple_injective`. -/
instance instCountable : Countable MonogenicFreeInverse := toIntTriple_injective.countable
/-- `MonogenicFreeInverse` is infinite (hence also `Nontrivial`). -/
instance instInfinite : Infinite MonogenicFreeInverse :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n + 1, 0, 0, by omega, by omega, by omega⟩ :
    MonogenicFreeInverse)) fun _ _ h ↦ by have := congrArg a h; dsimp at this; omega

/-- Involutive reflection automorphism `(-a, p, b) ↦ (-b, -p, a)` of `MonogenicFreeInverse`. -/
def swapMulEquiv : MonogenicFreeInverse ≃* MonogenicFreeInverse where
  toFun x := ⟨x.b, -x.p, x.a, by have := x.add_pos; omega,
    by have := x.le_b; omega, by have := x.neg_a_le; omega⟩
  invFun x := ⟨x.b, -x.p, x.a, by have := x.add_pos; omega,
    by have := x.le_b; omega, by have := x.neg_a_le; omega⟩
  left_inv x := MonogenicFreeInverse.ext rfl (neg_neg x.p) rfl
  right_inv x := MonogenicFreeInverse.ext rfl (neg_neg x.p) rfl
  map_mul' x y := MonogenicFreeInverse.ext_int (by simp only [coe_mul_b, coe_mul_a]; omega)
    (by simp only [mul_p]; omega) (by simp only [coe_mul_a, coe_mul_b]; omega)

@[simp, grind =] lemma swapMulEquiv_a (x : MonogenicFreeInverse) : (swapMulEquiv x).a = x.b := rfl
@[simp, grind =] lemma swapMulEquiv_p (x : MonogenicFreeInverse) : (swapMulEquiv x).p = -x.p := rfl
@[simp, grind =] lemma swapMulEquiv_b (x : MonogenicFreeInverse) : (swapMulEquiv x).b = x.a := rfl
/-- Formula for `toIntTriple (swapMulEquiv x)`: `(-b, -p, a)`. -/
theorem toIntTriple_swapMulEquiv (x : MonogenicFreeInverse) :
    toIntTriple (swapMulEquiv x) = (-(x.b : ℤ), -x.p, (x.a : ℤ)) := rfl
@[simp] theorem swapMulEquiv_symm : swapMulEquiv.symm = swapMulEquiv := rfl
@[simp, grind =] theorem swapMulEquiv_swapMulEquiv (x : MonogenicFreeInverse) :
    swapMulEquiv (swapMulEquiv x) = x := swapMulEquiv.symm_apply_apply x
@[simp, grind =] theorem swapMulEquiv_gen : swapMulEquiv gen = genInv := rfl
@[simp, grind =] theorem swapMulEquiv_genInv : swapMulEquiv genInv = gen := rfl
@[simp, grind =] theorem swapMulEquiv_star (x : MonogenicFreeInverse) :
    swapMulEquiv (star x) = star (swapMulEquiv x) :=
  InverseSemigroup.map_star swapMulEquiv.toMulHom x

/-! #### Positive Power Formulas on `MonogenicFreeInverse` -/

@[simp, grind =] theorem ppow_p (x : MonogenicFreeInverse) (k : ℕ+) :
    (Semigroup.ppow x k).p = (k : ℕ) * x.p := by
  induction k using PNat.recOn with
  | one => simp
  | succ m ih =>
    rw [Semigroup.ppow_succ, mul_p, ih, PNat.add_coe, PNat.one_coe]; push_cast
    rw [add_mul, one_mul]

/-- For `0 < x.p` and `k : ℕ+`, `(Semigroup.ppow x k).a = x.a`. -/
theorem ppow_a_of_p_pos {x : MonogenicFreeInverse} (hx : 0 < x.p) (k : ℕ+) :
    (Semigroup.ppow x k).a = x.a := by
  induction k using PNat.recOn with
  | one => rfl
  | succ m ih =>
    apply Nat.cast_injective (R := ℤ); rw [Semigroup.ppow_succ, coe_mul_a, ih, ppow_p]
    have hpos : 0 < ((m : ℕ) : ℤ) * x.p := mul_pos (Nat.cast_pos.mpr m.pos) hx; omega

/-- For `0 < x.p` and `k : ℕ+`, `((Semigroup.ppow x k).b : ℤ) = k * x.p + (x.b - x.p)`. -/
theorem coe_ppow_b_of_p_pos {x : MonogenicFreeInverse} (hx : 0 < x.p) (k : ℕ+) :
    ((Semigroup.ppow x k).b : ℤ) = (k : ℕ) * x.p + ((x.b : ℤ) - x.p) := by
  induction k using PNat.recOn with
  | one => simp
  | succ m ih =>
    rw [Semigroup.ppow_succ, coe_mul_b, ih, ppow_p, PNat.add_coe, PNat.one_coe]
    push_cast; rw [add_mul, one_mul]; set mp : ℤ := (m : ℕ) * x.p; omega

/-- For `x.p < 0` and `k : ℕ+`, `((Semigroup.ppow x k).a : ℤ) = k * (-x.p) + (x.a + x.p)`. -/
theorem coe_ppow_a_of_p_neg {x : MonogenicFreeInverse} (hx : x.p < 0) (k : ℕ+) :
    ((Semigroup.ppow x k).a : ℤ) = (k : ℕ) * (-x.p) + ((x.a : ℤ) + x.p) := by
  have hy : 0 < (swapMulEquiv x).p := by simp only [swapMulEquiv_p]; omega
  have h := coe_ppow_b_of_p_pos hy k
  have hmap : swapMulEquiv (Semigroup.ppow x k) = Semigroup.ppow (swapMulEquiv x) k :=
    Semigroup.map_ppow swapMulEquiv.toMulHom x k
  rw [← hmap, swapMulEquiv_b, swapMulEquiv_p, sub_neg_eq_add] at h
  exact h

/-- For `x.p < 0` and `k : ℕ+`, `(Semigroup.ppow x k).b = x.b`. -/
theorem ppow_b_of_p_neg {x : MonogenicFreeInverse} (hx : x.p < 0) (k : ℕ+) :
    (Semigroup.ppow x k).b = x.b := by
  have hy : 0 < (swapMulEquiv x).p := by simp only [swapMulEquiv_p]; omega
  have h := ppow_a_of_p_pos hy k
  have hmap : swapMulEquiv (Semigroup.ppow x k) = Semigroup.ppow (swapMulEquiv x) k :=
    Semigroup.map_ppow swapMulEquiv.toMulHom x k
  rwa [← hmap, swapMulEquiv_a, swapMulEquiv_a] at h

@[simp, grind =] lemma ppow_gen_a (k : ℕ+) : (Semigroup.ppow gen k).a = 0 :=
  ppow_a_of_p_pos (by simp) k
@[simp, grind =] lemma ppow_gen_b (k : ℕ+) : (Semigroup.ppow gen k).b = (k : ℕ) :=
  Nat.cast_injective (R := ℤ) (by simpa using coe_ppow_b_of_p_pos (x := gen) (by simp) k)
@[simp, grind =] lemma ppow_genInv_a (k : ℕ+) : (Semigroup.ppow genInv k).a = (k : ℕ) :=
  Nat.cast_injective (R := ℤ) (by simpa using coe_ppow_a_of_p_neg (x := genInv) (by simp) k)
@[simp, grind =] lemma ppow_genInv_b (k : ℕ+) : (Semigroup.ppow genInv k).b = 0 :=
  ppow_b_of_p_neg (by simp) k

/-! #### Idempotents, Natural Partial Order, and $\mathcal{D}$-Classes -/

/-- An element `x : MonogenicFreeInverse` is idempotent if and only if `x.p = 0`. -/
@[simp, grind =] theorem isIdempotentElem_iff_p_eq_zero {x : MonogenicFreeInverse} :
    IsIdempotentElem x ↔ x.p = 0 := by
  refine ⟨fun hx ↦ ?_, fun hp ↦ MonogenicFreeInverse.ext_int (by simp [hp]) (by simp [hp])
    (by simp [hp])⟩
  have h := congrArg p hx.eq; simp only [mul_p] at h; omega

/-- Membership in `idempotents MonogenicFreeInverse` is characterized by `x.p = 0`. -/
@[grind =] theorem mem_idempotents_iff {x : MonogenicFreeInverse} :
    x ∈ idempotents MonogenicFreeInverse ↔ x.p = 0 :=
  mem_idempotents_iff_isIdempotentElem.trans isIdempotentElem_iff_p_eq_zero

/-- `swapMulEquiv` preserves and reflects idempotents. -/
@[grind =] theorem isIdempotentElem_swapMulEquiv_iff {x : MonogenicFreeInverse} :
    IsIdempotentElem (swapMulEquiv x) ↔ IsIdempotentElem x := by
  simp only [isIdempotentElem_iff_p_eq_zero, swapMulEquiv_p, neg_eq_zero]

/-- Canonical constructor `(-a, 0, b)` for idempotents of `MonogenicFreeInverse` (`0 < a + b`). -/
def idem (a b : ℕ) (h : 0 < a + b) : MonogenicFreeInverse := ⟨a, 0, b, h, by omega, by omega⟩
@[simp, grind =] lemma idem_a (a b : ℕ) (h : 0 < a + b) : (idem a b h).a = a := rfl
@[simp, grind =] lemma idem_p (a b : ℕ) (h : 0 < a + b) : (idem a b h).p = 0 := rfl
@[simp, grind =] lemma idem_b (a b : ℕ) (h : 0 < a + b) : (idem a b h).b = b := rfl
@[grind .] lemma isIdempotentElem_idem (a b : ℕ) (h : 0 < a + b) :
    IsIdempotentElem (idem a b h) := isIdempotentElem_iff_p_eq_zero.mpr rfl
@[simp, grind =] lemma star_idem (a b : ℕ) (h : 0 < a + b) : star (idem a b h) = idem a b h :=
  star_eq_self_of_mem_idempotents (isIdempotentElem_idem a b h)
@[simp, grind =] theorem idem_mul_idem (a b : ℕ) (h₁ : 0 < a + b) (c d : ℕ) (h₂ : 0 < c + d) :
    idem a b h₁ * idem c d h₂ = idem (max a c) (max b d) (by omega) :=
  MonogenicFreeInverse.ext_int (by simp) (by simp) (by simp)
@[simp, grind =] theorem swapMulEquiv_idem (a b : ℕ) (h : 0 < a + b) :
    swapMulEquiv (idem a b h) = idem b a (by omega) := MonogenicFreeInverse.ext rfl rfl rfl
@[simp, grind =] theorem mul_star_self (x : MonogenicFreeInverse) :
    x * star x = idem x.a x.b x.add_pos :=
  MonogenicFreeInverse.ext_int (by simp) (by simp) (by simp)
@[simp, grind =] theorem star_mul_self (x : MonogenicFreeInverse) :
    star x * x = idem (star x).a (star x).b (star x).add_pos :=
  MonogenicFreeInverse.ext_int (by simp) (by simp) (by simp)

/-- Characterization of the natural partial order `NaturalLE` on `MonogenicFreeInverse`. -/
theorem naturalLE_iff {x y : MonogenicFreeInverse} :
    NaturalLE x y ↔ x.p = y.p ∧ y.a ≤ x.a ∧ y.b ≤ x.b := by
  rw [InverseSemigroup.naturalLE_iff, mul_assoc, star_mul_self]
  refine ⟨fun h ↦ ?_, fun ⟨hp, ha, hb⟩ ↦ ?_⟩
  · have hp : x.p = y.p := by
      have := congrArg p h; simpa only [mul_p, idem_p, add_zero] using this
    have ha : (y.a : ℤ) ≤ (x.a : ℤ) := by
      have := congrArg (fun z : MonogenicFreeInverse ↦ (z.a : ℤ)) h
      simp only [coe_mul_a, idem_a, coe_star_a, hp] at this; omega
    have hb : (y.b : ℤ) ≤ (x.b : ℤ) := by
      have := congrArg (fun z : MonogenicFreeInverse ↦ (z.b : ℤ)) h
      simp only [coe_mul_b, idem_b, coe_star_b, hp] at this; omega
    exact ⟨hp, Int.ofNat_le.mp ha, Int.ofNat_le.mp hb⟩
  · have ha' : (y.a : ℤ) ≤ (x.a : ℤ) := by exact_mod_cast ha
    have hb' : (y.b : ℤ) ≤ (x.b : ℤ) := by exact_mod_cast hb
    exact MonogenicFreeInverse.ext_int
      (by simp only [coe_mul_a, idem_a, coe_star_a, hp]; omega)
      (by simp only [mul_p, idem_p, hp, add_zero])
      (by simp only [coe_mul_b, idem_b, coe_star_b, hp]; omega)

/-- On idempotents of `MonogenicFreeInverse`, `NaturalLE e f` holds iff `f.a ≤ e.a ∧ f.b ≤ e.b`. -/
theorem naturalLE_idempotent_iff {e f : MonogenicFreeInverse}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    NaturalLE e f ↔ f.a ≤ e.a ∧ f.b ≤ e.b := by
  rw [naturalLE_iff, isIdempotentElem_iff_p_eq_zero.mp he, isIdempotentElem_iff_p_eq_zero.mp hf]
  simp

/-- Order isomorphism between the Rees idempotent poset of `MonogenicFreeInverse` and the dual of
nonzero pairs in `ℕ × ℕ` under componentwise order. -/
def idempotentOrderIso :
    Semigroup.IdempotentPoset MonogenicFreeInverse ≃o ({p : ℕ × ℕ // p ≠ (0, 0)})ᵒᵈ where
  toFun e := OrderDual.toDual ⟨(e.val.a, e.val.b), fun h ↦ by
    have := e.val.add_pos; simp only [Prod.mk.injEq] at h; omega⟩
  invFun q :=
    let p := OrderDual.ofDual q
    have hpos : 0 < p.val.1 + p.val.2 := by
      by_contra h0; exact p.property (Prod.ext (by omega) (by omega))
    ⟨idem p.val.1 p.val.2 hpos, isIdempotentElem_idem _ _ hpos⟩
  left_inv e := Semigroup.IdempotentPoset.ext <| MonogenicFreeInverse.ext rfl
    (isIdempotentElem_iff_p_eq_zero.mp e.isIdempotent).symm rfl
  right_inv q := by rcases OrderDual.ofDual q with ⟨⟨_, _⟩, _⟩; rfl
  map_rel_iff' {e f} := by
    rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]
    have hep := isIdempotentElem_iff_p_eq_zero.mp e.isIdempotent
    have hfp := isIdempotentElem_iff_p_eq_zero.mp f.isIdempotent
    change f.val.a ≤ e.val.a ∧ f.val.b ≤ e.val.b ↔ e.val * f.val = e.val
    refine ⟨fun ⟨ha, hb⟩ ↦ MonogenicFreeInverse.ext_int
        (by simp only [coe_mul_a, hep, sub_zero]; exact_mod_cast max_eq_left ha)
        (by simp only [mul_p, hep, hfp, add_zero])
        (by simp only [coe_mul_b, hep, add_zero]; exact_mod_cast max_eq_left hb),
      fun h ↦ ?_⟩
    have ha := congrArg (fun z : MonogenicFreeInverse ↦ (z.a : ℤ)) h
    have hb := congrArg (fun z : MonogenicFreeInverse ↦ (z.b : ℤ)) h
    simp only [coe_mul_a, coe_mul_b, hep, sub_zero, add_zero] at ha hb
    exact ⟨by omega, by omega⟩

@[simp, grind =] lemma ofDual_idempotentOrderIso_apply
    (e : Semigroup.IdempotentPoset MonogenicFreeInverse) :
    (OrderDual.ofDual (idempotentOrderIso e)).val = (e.val.a, e.val.b) := rfl
@[simp, grind =] lemma idempotentOrderIso_symm_val (q : ({p : ℕ × ℕ // p ≠ (0, 0)})ᵒᵈ) :
    (idempotentOrderIso.symm q).val =
      idem (OrderDual.ofDual q).val.1 (OrderDual.ofDual q).val.2 (by
        by_contra h0; exact (OrderDual.ofDual q).property (Prod.ext (by omega) (by omega))) := rfl

/-- Green's $\mathcal{D}$-relation on `MonogenicFreeInverse` is characterized by equality of span
length `x.a + x.b = y.a + y.b`. -/
theorem greenD_iff_add_eq {x y : MonogenicFreeInverse} :
    Semigroup.GreenD x y ↔ x.a + x.b = y.a + y.b := by
  have hrx : Semigroup.GreenD x (x * star x) := (greenR_mul_star_self x).greenD
  have hry : Semigroup.GreenD y (y * star y) := (greenR_mul_star_self y).greenD
  have heq : Semigroup.GreenD x y ↔ Semigroup.GreenD (x * star x) (y * star y) :=
    ⟨fun h ↦ hrx.symm.trans (h.trans hry), fun h ↦ hrx.trans (h.trans hry.symm)⟩
  rw [heq, greenD_idempotents_iff (mul_star_self_mem_idempotents x)
    (mul_star_self_mem_idempotents y), mul_star_self, mul_star_self]
  refine ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · rw [mul_star_self] at hz₁; rw [star_mul_self] at hz₂
    have ha₁ : z.a = x.a := by simpa using congrArg MonogenicFreeInverse.a hz₁
    have hb₁ : z.b = x.b := by simpa using congrArg MonogenicFreeInverse.b hz₁
    have ha₂ : (star z).a = y.a := by simpa using congrArg MonogenicFreeInverse.a hz₂
    have hb₂ : (star z).b = y.b := by simpa using congrArg MonogenicFreeInverse.b hz₂
    have hsz := star_add_eq z; omega
  · refine ⟨⟨x.a, (y.a : ℤ) - (x.a : ℤ), x.b, x.add_pos, by omega, by omega⟩, ?_, ?_⟩
    · rw [mul_star_self]
    · rw [star_mul_self]; exact MonogenicFreeInverse.ext_int (by simp) rfl (by simp; omega)

/-- The $n$-th $\mathcal{D}$-class `{x : MonogenicFreeInverse | x.a + x.b = n}` of $FI_1$. -/
def dClass (n : ℕ) : Set MonogenicFreeInverse := {x | x.a + x.b = n}
lemma dClass_def (n : ℕ) : dClass n = {x | x.a + x.b = n} := rfl
@[simp, grind =] lemma mem_dClass_iff {n : ℕ} {x : MonogenicFreeInverse} :
    x ∈ dClass n ↔ x.a + x.b = n := Iff.rfl
@[simp, grind =] lemma dClass_zero : dClass 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have := x.add_pos; rw [mem_dClass_iff] at hx; omega

/-- Every `dClass n` in `MonogenicFreeInverse` is finite. -/
theorem finite_dClass (n : ℕ) : (dClass n).Finite := by
  let enc : dClass n → Fin (n + 1) × Fin (2 * n + 1) := fun x ↦
    have hx : x.val.a + x.val.b = n := x.property
    have h1 := x.val.neg_a_le; have h2 := x.val.le_b
    (⟨x.val.a, by omega⟩, ⟨(x.val.p + (n : ℤ)).toNat, by omega⟩)
  have henc : Function.Injective enc := fun x y h ↦ by
    have hxa : x.val.a + x.val.b = n := x.property; have hya : y.val.a + y.val.b = n := y.property
    have hx1 := x.val.neg_a_le; have hy1 := y.val.neg_a_le
    have ha : x.val.a = y.val.a := congrArg (fun p ↦ p.1.val) h
    have hp : (x.val.p + (n : ℤ)).toNat = (y.val.p + (n : ℤ)).toNat := congrArg (fun p ↦ p.2.val) h
    exact Subtype.ext (MonogenicFreeInverse.ext ha (by omega) (by omega))
  exact Set.finite_coe_iff.mp (Finite.of_injective enc henc)

/-- Finite union $C_n = \bigcup_{1 \le i \le n} D_i$ of the first $n$ $\mathcal{D}$-classes. -/
def cSet (n : ℕ) : Set MonogenicFreeInverse := ⋃ i ∈ Set.Icc 1 n, dClass i
lemma cSet_def (n : ℕ) : cSet n = ⋃ i ∈ Set.Icc 1 n, dClass i := rfl
/-- Characterization `cSet n = {x | x.a + x.b ≤ n}`. -/
theorem cSet_eq (n : ℕ) : cSet n = {x | x.a + x.b ≤ n} := by
  ext x; simp only [cSet_def, Set.mem_iUnion, Set.mem_Icc, mem_dClass_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨_, hi⟩, hx⟩ ↦ hx ▸ hi, fun hx ↦ ⟨x.a + x.b, ⟨x.add_pos, hx⟩, rfl⟩⟩
@[simp, grind =] lemma mem_cSet_iff {n : ℕ} {x : MonogenicFreeInverse} :
    x ∈ cSet n ↔ x.a + x.b ≤ n := by rw [cSet_eq]; rfl
/-- Every `cSet n` in `MonogenicFreeInverse` is finite. -/
theorem finite_cSet (n : ℕ) : (cSet n).Finite :=
  (Set.finite_Icc 1 n).biUnion fun i _ ↦ finite_dClass i

/-- Upper tail $I_n = \bigcup_{i \ge n} D_i$ of $\mathcal{D}$-classes in `MonogenicFreeInverse`. -/
def idealFrom (n : ℕ) : Set MonogenicFreeInverse := ⋃ i ≥ n, dClass i
lemma idealFrom_def (n : ℕ) : idealFrom n = ⋃ i ≥ n, dClass i := rfl
/-- Characterization `idealFrom n = {x | n ≤ x.a + x.b}`. -/
theorem idealFrom_eq (n : ℕ) : idealFrom n = {x | n ≤ x.a + x.b} := by
  ext x; simp only [idealFrom_def, Set.mem_iUnion, mem_dClass_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hi, hx⟩ ↦ hx ▸ hi, fun hx ↦ ⟨x.a + x.b, hx, rfl⟩⟩
@[simp, grind =] lemma mem_idealFrom_iff {n : ℕ} {x : MonogenicFreeInverse} :
    x ∈ idealFrom n ↔ n ≤ x.a + x.b := by rw [idealFrom_eq]; rfl

/-- Every `idealFrom n` is a two-sided ideal of `MonogenicFreeInverse`. -/
theorem isTwoSidedIdeal_idealFrom (n : ℕ) : Semigroup.IsTwoSidedIdeal (idealFrom n) := by
  rw [Semigroup.isTwoSidedIdeal_iff]
  refine ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
  · rw [mem_idealFrom_iff] at hx ⊢
    have hle : ((x.a + x.b : ℕ) : ℤ) ≤ (((s * x).a + (s * x).b : ℕ) : ℤ) := by
      push_cast; rw [coe_mul_a, coe_mul_b]; omega
    exact le_trans hx (Int.ofNat_le.mp hle)
  · rw [mem_idealFrom_iff] at hx ⊢
    have hle : ((x.a + x.b : ℕ) : ℤ) ≤ (((x * s).a + (x * s).b : ℕ) : ℤ) := by
      push_cast; rw [coe_mul_a, coe_mul_b]; omega
    exact le_trans hx (Int.ofNat_le.mp hle)

/-- Complementarity `cSet n = (idealFrom (n + 1))ᶜ`. -/
theorem cSet_eq_compl_idealFrom (n : ℕ) : cSet n = (idealFrom (n + 1))ᶜ := by
  ext x; simp only [mem_cSet_iff, Set.mem_compl_iff, mem_idealFrom_iff]; omega

/-! ### 4. Schein's Semigroup Presentation of $FI_1$ and Universal Isomorphism -/

/-- Generator assignment `Bool → MonogenicFreeInverse` (`true ↦ gen`, `false ↦ genInv`). -/
def genEval : Bool → MonogenicFreeInverse
  | true => gen
  | false => genInv
@[simp, grind =] lemma genEval_true : genEval true = gen := rfl
@[simp, grind =] lemma genEval_false : genEval false = genInv := rfl

/-- Positive generator word `x` (`.of true`) in `FreeSemigroup Bool`. -/
def xWord : FreeSemigroup Bool := .of true
/-- Inverse generator word `x⁻¹` (`.of false`) in `FreeSemigroup Bool`. -/
def xInvWord : FreeSemigroup Bool := .of false
/-- Word $x^{-i} x^i$ (`i : ℕ+`) in `FreeSemigroup Bool`. -/
def idemLeftWord (i : ℕ+) : FreeSemigroup Bool :=
  Semigroup.ppow xInvWord i * Semigroup.ppow xWord i
/-- Word $x^j x^{-j}$ (`j : ℕ+`) in `FreeSemigroup Bool`. -/
def idemRightWord (j : ℕ+) : FreeSemigroup Bool :=
  Semigroup.ppow xWord j * Semigroup.ppow xInvWord j

/-- Idempotent word $x^{-i} x^i x^j x^{-j}$ (`0 < i + j`) in `FreeSemigroup Bool`. -/
def idemPairWord (i j : ℕ) (h : 0 < i + j) : FreeSemigroup Bool :=
  if hi : i = 0 then idemRightWord (j.toPNat (by omega))
  else if hj : j = 0 then idemLeftWord (i.toPNat (Nat.pos_of_ne_zero hi))
  else idemLeftWord (i.toPNat (Nat.pos_of_ne_zero hi)) *
    idemRightWord (j.toPNat (Nat.pos_of_ne_zero hj))

/-- Swapped idempotent word $x^j x^{-j} x^{-i} x^i$ (`0 < i + j`) in `FreeSemigroup Bool`. -/
def idemPairSwapWord (i j : ℕ) (h : 0 < i + j) : FreeSemigroup Bool :=
  if hi : i = 0 then idemRightWord (j.toPNat (by omega))
  else if hj : j = 0 then idemLeftWord (i.toPNat (Nat.pos_of_ne_zero hi))
  else idemRightWord (j.toPNat (Nat.pos_of_ne_zero hj)) *
    idemLeftWord (i.toPNat (Nat.pos_of_ne_zero hi))

@[simp] lemma idemPairWord_zero_left (j : ℕ) (h : 0 < 0 + j) :
    idemPairWord 0 j h = idemRightWord (j.toPNat (by omega)) := rfl
@[simp] lemma idemPairWord_zero_right (i : ℕ) (h : 0 < i + 0) :
    idemPairWord i 0 h = idemLeftWord (i.toPNat (by omega)) := by
  have hi : i ≠ 0 := by omega
  simp only [idemPairWord, hi, ↓reduceDIte]
lemma idemPairWord_of_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : 0 < i + j) :
    idemPairWord i j h = idemLeftWord (i.toPNat hi) * idemRightWord (j.toPNat hj) := by
  have hi0 : i ≠ 0 := Nat.ne_of_gt hi; have hj0 : j ≠ 0 := Nat.ne_of_gt hj
  simp only [idemPairWord, hi0, hj0, ↓reduceDIte]

@[simp] lemma idemPairSwapWord_zero_left (j : ℕ) (h : 0 < 0 + j) :
    idemPairSwapWord 0 j h = idemRightWord (j.toPNat (by omega)) := rfl
@[simp] lemma idemPairSwapWord_zero_right (i : ℕ) (h : 0 < i + 0) :
    idemPairSwapWord i 0 h = idemLeftWord (i.toPNat (by omega)) := by
  have hi : i ≠ 0 := by omega
  simp only [idemPairSwapWord, hi, ↓reduceDIte]
lemma idemPairSwapWord_of_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : 0 < i + j) :
    idemPairSwapWord i j h = idemRightWord (j.toPNat hj) * idemLeftWord (i.toPNat hi) := by
  have hi0 : i ≠ 0 := Nat.ne_of_gt hi; have hj0 : j ≠ 0 := Nat.ne_of_gt hj
  simp only [idemPairSwapWord, hi0, hj0, ↓reduceDIte]

/-- Schein's infinite set $\mathfrak{R}$ of defining semigroup relations for $FI_1$:
$x x^{-1} x = x$, $x^{-1} x x^{-1} = x^{-1}$, and
$x^{-i} x^i x^j x^{-j} = x^j x^{-j} x^{-i} x^i$ for all $i + j > 0$. -/
def scheinRels : Set (FreeSemigroup Bool × FreeSemigroup Bool) :=
  {(xWord * xInvWord * xWord, xWord), (xInvWord * xWord * xInvWord, xInvWord)} ∪
    {(idemPairWord i j h, idemPairSwapWord i j h) | (i : ℕ) (j : ℕ) (h : 0 < i + j)}

/-- Schein normal-form word $x^{-a} x^a x^b x^{-b} x^p$ for `s : MonogenicFreeInverse`. -/
def normalWord (s : MonogenicFreeInverse) : FreeSemigroup Bool :=
  if hp0 : s.p = 0 then
    idemPairWord s.a s.b s.add_pos
  else if hp_pos : 0 < s.p then
    idemPairWord s.a s.b s.add_pos * Semigroup.ppow xWord (s.p.toNat.toPNat (by omega))
  else
    idemPairWord s.a s.b s.add_pos * Semigroup.ppow xInvWord ((-s.p).toNat.toPNat (by omega))

lemma normalWord_of_p_eq_zero {s : MonogenicFreeInverse} (h : s.p = 0) :
    normalWord s = idemPairWord s.a s.b s.add_pos := by simp only [normalWord, h, ↓reduceDIte]
lemma normalWord_of_p_pos {s : MonogenicFreeInverse} (h : 0 < s.p) :
    normalWord s =
      idemPairWord s.a s.b s.add_pos * Semigroup.ppow xWord (s.p.toNat.toPNat (by omega)) := by
  have h0 : s.p ≠ 0 := by omega
  simp only [normalWord, h0, h, ↓reduceDIte]
lemma normalWord_of_p_neg {s : MonogenicFreeInverse} (h : s.p < 0) :
    normalWord s = idemPairWord s.a s.b s.add_pos *
      Semigroup.ppow xInvWord ((-s.p).toNat.toPNat (by omega)) := by
  have h0 : s.p ≠ 0 := by omega
  have hnp : ¬ 0 < s.p := by omega
  simp only [normalWord, h0, hnp, ↓reduceDIte]

section ScheinProof

private lemma coe_toPNat_eq (n : ℕ) (h : 0 < n) : (n.toPNat h : ℕ) = n := rfl

private lemma star_ppow_eq {S : Type*} [Semigroup S] [StarMul S] (z : S) (k : ℕ+) :
    star (Semigroup.ppow z k) = Semigroup.ppow (star z) k := by
  induction k using PNat.recOn with
  | one => rfl
  | succ m ih =>
    rw [Semigroup.ppow_succ, star_mul, ih, add_comm m 1, Semigroup.ppow_add, Semigroup.ppow_one]

/-- Every element `z` of an inverse semigroup `S` satisfies `scheinRels` under
`true ↦ z`, `false ↦ star z`. -/
theorem lift_scheinRels_of_inverseSemigroup {S : Type*} [InverseSemigroup S] (z : S)
    (u v : FreeSemigroup Bool) (huv : (u, v) ∈ scheinRels) :
    FreeSemigroup.lift (fun b : Bool ↦ cond b z (star z)) u =
      FreeSemigroup.lift (fun b : Bool ↦ cond b z (star z)) v := by
  let φ := FreeSemigroup.lift (fun b : Bool ↦ cond b z (star z))
  have hx : φ xWord = z := rfl; have hy : φ xInvWord = star z := rfl
  have hidL : ∀ i : ℕ+, φ (idemLeftWord i) ∈ idempotents S := fun i ↦ by
    change φ (Semigroup.ppow xInvWord i * Semigroup.ppow xWord i) ∈ idempotents S
    rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow, hx, hy, ← star_ppow_eq]
    exact star_mul_self_mem_idempotents (Semigroup.ppow z i)
  have hidR : ∀ j : ℕ+, φ (idemRightWord j) ∈ idempotents S := fun j ↦ by
    change φ (Semigroup.ppow xWord j * Semigroup.ppow xInvWord j) ∈ idempotents S
    rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow, hx, hy, ← star_ppow_eq]
    exact mul_star_self_mem_idempotents (Semigroup.ppow z j)
  rcases huv with ((h1 | h2) | ⟨i, j, h, hpair⟩)
  · cases h1; change φ (xWord * xInvWord * xWord) = φ xWord
    simp only [map_mul, hx, hy, InverseSemigroup.mul_star_mul_self]
  · cases h2; change φ (xInvWord * xWord * xInvWord) = φ xInvWord
    simp only [map_mul, hx, hy, star_mul_self_mul_star]
  · cases hpair; change φ (idemPairWord i j h) = φ (idemPairSwapWord i j h)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · rw [idemPairWord_of_pos hi hj, idemPairSwapWord_of_pos hi hj, map_mul, map_mul]
        exact InverseSemigroup.comm_of_idempotent (hidL _) (hidR _)

private lemma lift_genEval_idemLeftWord (i : ℕ+) :
    FreeSemigroup.lift genEval (idemLeftWord i) = idem (i : ℕ) 0 (by exact i.pos) := by
  change FreeSemigroup.lift genEval (Semigroup.ppow xInvWord i * Semigroup.ppow xWord i) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow]
  change Semigroup.ppow genInv i * Semigroup.ppow gen i = _
  exact MonogenicFreeInverse.ext_int (by simp) (by simp) (by simp)

private lemma lift_genEval_idemRightWord (j : ℕ+) :
    FreeSemigroup.lift genEval (idemRightWord j) = idem 0 (j : ℕ) (by simp) := by
  change FreeSemigroup.lift genEval (Semigroup.ppow xWord j * Semigroup.ppow xInvWord j) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow]
  change Semigroup.ppow gen j * Semigroup.ppow genInv j = _
  exact MonogenicFreeInverse.ext_int (by simp) (by simp) (by simp)

private lemma lift_genEval_idemPairWord (i j : ℕ) (h : 0 < i + j) :
    FreeSemigroup.lift genEval (idemPairWord i j h) = idem i j h := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [idemPairWord_zero_left, lift_genEval_idemRightWord]; rfl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [idemPairWord_zero_right, lift_genEval_idemLeftWord]; rfl
    · rw [idemPairWord_of_pos hi hj, map_mul, lift_genEval_idemLeftWord,
        lift_genEval_idemRightWord, idem_mul_idem]
      exact MonogenicFreeInverse.ext (Nat.max_zero i) rfl (Nat.zero_max j)

/-- Evaluating `normalWord s` under `FreeSemigroup.lift genEval` recovers `s`. -/
@[simp, grind =] theorem lift_genEval_normalWord (s : MonogenicFreeInverse) :
    FreeSemigroup.lift genEval (normalWord s) = s := by
  rcases lt_trichotomy s.p 0 with hp_neg | hp0 | hp_pos
  · rw [normalWord_of_p_neg hp_neg, map_mul, lift_genEval_idemPairWord, Semigroup.map_ppow]
    change idem s.a s.b s.add_pos * Semigroup.ppow genInv ((-s.p).toNat.toPNat _) = s
    have hge := s.neg_a_le
    exact MonogenicFreeInverse.ext_int (by simp [coe_toPNat_eq]; omega)
      (by simp [coe_toPNat_eq]; omega) (by simp)
  · rw [normalWord_of_p_eq_zero hp0, lift_genEval_idemPairWord]
    exact MonogenicFreeInverse.ext rfl hp0.symm rfl
  · rw [normalWord_of_p_pos hp_pos, map_mul, lift_genEval_idemPairWord, Semigroup.map_ppow]
    change idem s.a s.b s.add_pos * Semigroup.ppow gen (s.p.toNat.toPNat _) = s
    have hle := s.le_b
    exact MonogenicFreeInverse.ext_int (by simp)
      (by simp [coe_toPNat_eq]; omega) (by simp [coe_toPNat_eq]; omega)

/-- `FreeSemigroup.lift genEval` is surjective onto `MonogenicFreeInverse`. -/
theorem surjective_lift_genEval : Function.Surjective (FreeSemigroup.lift genEval) :=
  fun s ↦ ⟨normalWord s, lift_genEval_normalWord s⟩

private abbrev xQ : PresentedSemigroup scheinRels := PresentedSemigroup.of scheinRels true
private abbrev yQ : PresentedSemigroup scheinRels := PresentedSemigroup.of scheinRels false
private def eQ (i : ℕ+) : PresentedSemigroup scheinRels :=
  PresentedSemigroup.mk scheinRels (idemLeftWord i)
private def fQ (j : ℕ+) : PresentedSemigroup scheinRels :=
  PresentedSemigroup.mk scheinRels (idemRightWord j)
private def pairQ (i j : ℕ) (h : 0 < i + j) : PresentedSemigroup scheinRels :=
  PresentedSemigroup.mk scheinRels (idemPairWord i j h)

private lemma eQ_eq (i : ℕ+) : eQ i = Semigroup.ppow yQ i * Semigroup.ppow xQ i := by
  change PresentedSemigroup.mk scheinRels (Semigroup.ppow xInvWord i * Semigroup.ppow xWord i) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow]; rfl
private lemma fQ_eq (j : ℕ+) : fQ j = Semigroup.ppow xQ j * Semigroup.ppow yQ j := by
  change PresentedSemigroup.mk scheinRels (Semigroup.ppow xWord j * Semigroup.ppow xInvWord j) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow]; rfl

private lemma xQ_mul_yQ_mul_xQ : xQ * yQ * xQ = xQ := by
  change PresentedSemigroup.mk scheinRels xWord * PresentedSemigroup.mk scheinRels xInvWord *
    PresentedSemigroup.mk scheinRels xWord = PresentedSemigroup.mk scheinRels xWord
  rw [← map_mul, ← map_mul]; exact PresentedSemigroup.mk_eq_mk_of_mem (Or.inl (Or.inl rfl))

private lemma yQ_mul_xQ_mul_yQ : yQ * xQ * yQ = yQ := by
  change PresentedSemigroup.mk scheinRels xInvWord * PresentedSemigroup.mk scheinRels xWord *
    PresentedSemigroup.mk scheinRels xInvWord = PresentedSemigroup.mk scheinRels xInvWord
  rw [← map_mul, ← map_mul]; exact PresentedSemigroup.mk_eq_mk_of_mem (Or.inl (Or.inr rfl))

private lemma eQ_mul_fQ (i j : ℕ+) : eQ i * fQ j = fQ j * eQ i := by
  have h : 0 < (i : ℕ) + (j : ℕ) := Nat.add_pos_left i.pos j
  have heq := PresentedSemigroup.mk_eq_mk_of_mem (R := scheinRels) (Or.inr ⟨i, j, h, rfl⟩)
  have hi : (i : ℕ).toPNat i.pos = i := PNat.eq rfl
  have hj : (j : ℕ).toPNat j.pos = j := PNat.eq rfl
  rw [idemPairWord_of_pos i.pos j.pos h, idemPairSwapWord_of_pos i.pos j.pos h,
    hi, hj, map_mul, map_mul] at heq
  exact heq

private def flipWord : FreeSemigroup Bool →ₙ* FreeSemigroup Bool :=
  FreeSemigroup.lift fun b ↦ .of (!b)
private lemma flipWord_idemLeftWord (i : ℕ+) : flipWord (idemLeftWord i) = idemRightWord i := by
  change flipWord (Semigroup.ppow xInvWord i * Semigroup.ppow xWord i) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow]; rfl
private lemma flipWord_idemRightWord (j : ℕ+) : flipWord (idemRightWord j) = idemLeftWord j := by
  change flipWord (Semigroup.ppow xWord j * Semigroup.ppow xInvWord j) = _
  rw [map_mul, Semigroup.map_ppow, Semigroup.map_ppow]; rfl

private def flipQ : PresentedSemigroup scheinRels →ₙ* PresentedSemigroup scheinRels :=
  PresentedSemigroup.lift (fun b ↦ PresentedSemigroup.of scheinRels (!b)) fun u v huv ↦ by
    have hcomp : FreeSemigroup.lift (fun b ↦ PresentedSemigroup.of scheinRels (!b)) =
        (PresentedSemigroup.mk scheinRels).comp flipWord :=
      FreeSemigroup.hom_ext (funext fun _ ↦ rfl)
    rw [hcomp, MulHom.comp_apply, MulHom.comp_apply]
    rcases huv with ((h1 | h2) | ⟨i, j, h, hp⟩)
    · cases h1; exact yQ_mul_xQ_mul_yQ
    · cases h2; exact xQ_mul_yQ_mul_xQ
    · cases hp
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [idemPairWord_zero_left, idemPairSwapWord_zero_left]
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp only [idemPairWord_zero_right, idemPairSwapWord_zero_right]
        · rw [idemPairWord_of_pos hi hj h, idemPairSwapWord_of_pos hi hj h]
          simp only [map_mul, flipWord_idemLeftWord, flipWord_idemRightWord]
          exact (eQ_mul_fQ (j.toPNat hj) (i.toPNat hi)).symm

private lemma flipQ_xQ : flipQ xQ = yQ := rfl
private lemma flipQ_yQ : flipQ yQ = xQ := rfl
private lemma flipQ_mk (w : FreeSemigroup Bool) :
    flipQ (PresentedSemigroup.mk scheinRels w) =
      PresentedSemigroup.mk scheinRels (flipWord w) := by
  have hcomp : flipQ.comp (PresentedSemigroup.mk scheinRels) =
      (PresentedSemigroup.mk scheinRels).comp flipWord :=
    FreeSemigroup.hom_ext (funext fun _ ↦ rfl)
  exact DFunLike.congr_fun hcomp w

private lemma ppow_xQ_reg (k : ℕ+) :
    Semigroup.ppow xQ k * Semigroup.ppow yQ k * Semigroup.ppow xQ k = Semigroup.ppow xQ k := by
  induction k using PNat.recOn with
  | one => exact xQ_mul_yQ_mul_xQ
  | succ m ih =>
    have hx : Semigroup.ppow xQ (m + 1) = xQ * Semigroup.ppow xQ m := by
      rw [add_comm m 1, Semigroup.ppow_add, Semigroup.ppow_one]
    have hy : Semigroup.ppow yQ (m + 1) = Semigroup.ppow yQ m * yQ := Semigroup.ppow_succ yQ m
    have hcomm : (Semigroup.ppow xQ m * Semigroup.ppow yQ m) * (yQ * xQ) =
        (yQ * xQ) * (Semigroup.ppow xQ m * Semigroup.ppow yQ m) := by
      simpa only [eQ_eq, fQ_eq, Semigroup.ppow_one] using (eQ_mul_fQ 1 m).symm
    calc Semigroup.ppow xQ (m + 1) * Semigroup.ppow yQ (m + 1) * Semigroup.ppow xQ (m + 1)
        = xQ * ((Semigroup.ppow xQ m * Semigroup.ppow yQ m) * (yQ * xQ)) *
            Semigroup.ppow xQ m := by rw [hx, hy]; simp only [mul_assoc]
      _ = (xQ * yQ * xQ) * (Semigroup.ppow xQ m * Semigroup.ppow yQ m * Semigroup.ppow xQ m) := by
          rw [hcomm]; simp only [mul_assoc]
      _ = Semigroup.ppow xQ (m + 1) := by rw [xQ_mul_yQ_mul_xQ, ih, ← hx]

private lemma ppow_yQ_reg (k : ℕ+) :
    Semigroup.ppow yQ k * Semigroup.ppow xQ k * Semigroup.ppow yQ k = Semigroup.ppow yQ k := by
  simpa only [map_mul, Semigroup.map_ppow, flipQ_xQ, flipQ_yQ] using
    congrArg flipQ (ppow_xQ_reg k)

private lemma eQ_mul_eQ (i k : ℕ+) : eQ i * eQ k = eQ (max i k) := by
  have hle : ∀ {a b : ℕ+}, a ≤ b → eQ a * eQ b = eQ b ∧ eQ b * eQ a = eQ b := fun {a b} hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hid : eQ a * eQ a = eQ a := by rw [eQ_eq, ← mul_assoc, ppow_yQ_reg]
      exact ⟨hid, hid⟩
    · have hlt_nat : (a : ℕ) < (b : ℕ) := hlt
      let d : ℕ+ := ((b : ℕ) - (a : ℕ)).toPNat (Nat.sub_pos_of_lt hlt_nat)
      have habd : a + d = b := PNat.eq (by rw [PNat.add_coe, coe_toPNat_eq]; omega)
      rw [← habd]
      have h1 : eQ a * Semigroup.ppow yQ a = Semigroup.ppow yQ a := by rw [eQ_eq, ppow_yQ_reg]
      have h2 : Semigroup.ppow xQ a * eQ a = Semigroup.ppow xQ a := by
        rw [eQ_eq, ← mul_assoc, ppow_xQ_reg]
      refine ⟨?_, ?_⟩
      · calc eQ a * eQ (a + d)
            = (eQ a * Semigroup.ppow yQ a) * Semigroup.ppow yQ d * Semigroup.ppow xQ (a + d) := by
              rw [eQ_eq (a + d), Semigroup.ppow_add yQ a d]; simp only [mul_assoc]
          _ = eQ (a + d) := by rw [h1, ← Semigroup.ppow_add yQ a d, ← eQ_eq]
      · have hxa : Semigroup.ppow xQ (a + d) = Semigroup.ppow xQ d * Semigroup.ppow xQ a := by
          rw [add_comm a d, Semigroup.ppow_add]
        calc eQ (a + d) * eQ a
            = Semigroup.ppow yQ (a + d) * Semigroup.ppow xQ d * (Semigroup.ppow xQ a * eQ a) := by
              rw [eQ_eq (a + d), hxa]; simp only [mul_assoc]
          _ = eQ (a + d) := by rw [h2, mul_assoc, ← hxa, ← eQ_eq]
  rcases le_total i k with hik | hki
  · rw [max_eq_right hik]; exact (hle hik).1
  · rw [max_eq_left hki]; exact (hle hki).2

private lemma fQ_mul_fQ (i k : ℕ+) : fQ i * fQ k = fQ (max i k) := by
  have hf : ∀ m : ℕ+, flipQ (eQ m) = fQ m := fun m ↦ by
    dsimp only [eQ, fQ]; rw [flipQ_mk, flipWord_idemLeftWord]
  simpa only [map_mul, hf] using congrArg flipQ (eQ_mul_eQ i k)

private lemma pairQ_zero_left (b : ℕ) (h : 0 < 0 + b) : pairQ 0 b h = fQ (b.toPNat (by omega)) := by
  dsimp only [pairQ, fQ]; rw [idemPairWord_zero_left]
private lemma pairQ_zero_right (a : ℕ) (h : 0 < a + 0) :
    pairQ a 0 h = eQ (a.toPNat (by omega)) := by
  dsimp only [pairQ, eQ]; rw [idemPairWord_zero_right]
private lemma pairQ_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 0 < a + b) :
    pairQ a b h = eQ (a.toPNat ha) * fQ (b.toPNat hb) := by
  dsimp only [pairQ, eQ, fQ]; rw [idemPairWord_of_pos ha hb h, map_mul]

private lemma pairQ_mul_fQ (a b : ℕ) (h : 0 < a + b) (k : ℕ+) :
    pairQ a b h * fQ k = pairQ a (max b (k : ℕ)) (by have := k.pos; omega) := by
  have hmk : 0 < max b (k : ℕ) := by have := k.pos; omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pairQ_zero_left, pairQ_zero_left, fQ_mul_fQ]; exact congrArg fQ (PNat.eq rfl)
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [pairQ_zero_right, pairQ_of_pos ha hmk]
      exact congrArg (eQ (a.toPNat ha) * fQ ·) (PNat.eq (Nat.zero_max _).symm)
    · rw [pairQ_of_pos ha hb, pairQ_of_pos ha hmk, mul_assoc, fQ_mul_fQ]
      exact congrArg (eQ (a.toPNat ha) * fQ ·) (PNat.eq rfl)

private lemma pairQ_mul_eQ (a b : ℕ) (h : 0 < a + b) (k : ℕ+) :
    pairQ a b h * eQ k = pairQ (max a (k : ℕ)) b (by have := k.pos; omega) := by
  have hmk : 0 < max a (k : ℕ) := by have := k.pos; omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 0 < b := by omega
    rw [pairQ_zero_left, pairQ_of_pos hmk hb, ← eQ_mul_fQ]
    exact congrArg (eQ · * fQ (b.toPNat hb)) (PNat.eq (Nat.zero_max _).symm)
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [pairQ_zero_right, pairQ_zero_right, eQ_mul_eQ]; exact congrArg eQ (PNat.eq rfl)
    · rw [pairQ_of_pos ha hb, pairQ_of_pos hmk hb, mul_assoc, ← eQ_mul_fQ k (b.toPNat hb),
        ← mul_assoc, eQ_mul_eQ]
      exact congrArg (eQ · * fQ (b.toPNat hb)) (PNat.eq rfl)

private lemma ppow_yQ_succ_mul_xQ (m : ℕ+) :
    Semigroup.ppow yQ (m + 1) * xQ = eQ (m + 1) * Semigroup.ppow yQ m := by
  have hx : Semigroup.ppow xQ (m + 1) = xQ * Semigroup.ppow xQ m := by
    rw [add_comm m 1, Semigroup.ppow_add, Semigroup.ppow_one]
  have hy : Semigroup.ppow yQ (m + 1) = Semigroup.ppow yQ m * yQ := Semigroup.ppow_succ yQ m
  have hcomm : (Semigroup.ppow xQ m * Semigroup.ppow yQ m) * (yQ * xQ) =
      (yQ * xQ) * (Semigroup.ppow xQ m * Semigroup.ppow yQ m) := by
    simpa only [eQ_eq, fQ_eq, Semigroup.ppow_one] using (eQ_mul_fQ 1 m).symm
  calc Semigroup.ppow yQ (m + 1) * xQ
      = (Semigroup.ppow yQ m * Semigroup.ppow xQ m * Semigroup.ppow yQ m) * (yQ * xQ) := by
          rw [ppow_yQ_reg, hy, mul_assoc]
    _ = Semigroup.ppow yQ m * ((Semigroup.ppow xQ m * Semigroup.ppow yQ m) * (yQ * xQ)) := by
          simp only [mul_assoc]
    _ = Semigroup.ppow yQ m * ((yQ * xQ) * (Semigroup.ppow xQ m * Semigroup.ppow yQ m)) := by
          rw [hcomm]
    _ = (Semigroup.ppow yQ (m + 1) * Semigroup.ppow xQ (m + 1)) * Semigroup.ppow yQ m := by
          rw [hy, hx]; simp only [mul_assoc]
    _ = eQ (m + 1) * Semigroup.ppow yQ m := by rw [eQ_eq]

private lemma pairQ_congr {a₁ b₁ a₂ b₂ : ℕ} {h₁ : 0 < a₁ + b₁} {h₂ : 0 < a₂ + b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : pairQ a₁ b₁ h₁ = pairQ a₂ b₂ h₂ := by
  subst ha; subst hb; rfl

private lemma idemPairWord_congr {a₁ b₁ a₂ b₂ : ℕ} {h₁ : 0 < a₁ + b₁} {h₂ : 0 < a₂ + b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : idemPairWord a₁ b₁ h₁ = idemPairWord a₂ b₂ h₂ := by
  subst ha; subst hb; rfl

private lemma mk_normalWord_mul_xQ (s : MonogenicFreeInverse) :
    PresentedSemigroup.mk scheinRels (normalWord s) * xQ =
      PresentedSemigroup.mk scheinRels (normalWord (s * gen)) := by
  have hsa : (s * gen).a = s.a := by
    apply Nat.cast_injective (R := ℤ)
    rw [coe_mul_a, gen_a]; have := s.neg_a_le; dsimp; omega
  have hsp : (s * gen).p = s.p + 1 := rfl
  rcases lt_trichotomy s.p 0 with hp_neg | hp0 | hp_pos
  · have hsb : (s * gen).b = s.b := by
      apply Nat.cast_injective (R := ℤ); rw [coe_mul_b, gen_b]; dsimp; omega
    by_cases hp1 : s.p = -1
    · have hsg0 : (s * gen).p = 0 := by omega
      have hk1 : (-s.p).toNat.toPNat (by omega) = 1 :=
        PNat.eq (show (-s.p).toNat = 1 by omega)
      rw [normalWord_of_p_neg hp_neg, normalWord_of_p_eq_zero hsg0, map_mul,
        Semigroup.map_ppow, hk1, Semigroup.ppow_one]
      change pairQ s.a s.b s.add_pos * yQ * xQ = pairQ (s * gen).a (s * gen).b _
      have he1 : yQ * xQ = eQ 1 := by rw [eQ_eq, Semigroup.ppow_one, Semigroup.ppow_one]
      rw [mul_assoc, he1, pairQ_mul_eQ]
      have ha_max : max s.a ((1 : ℕ+) : ℕ) = (s * gen).a := by
        change max s.a 1 = (s * gen).a; have := s.neg_a_le; omega
      exact pairQ_congr ha_max hsb.symm
    · have hsg_neg : (s * gen).p < 0 := by omega
      let m : ℕ+ := (-(s * gen).p).toNat.toPNat (by omega)
      have hm1 : (-s.p).toNat.toPNat (by omega) = m + 1 :=
        PNat.eq (show (-s.p).toNat = (-(s * gen).p).toNat + 1 by omega)
      rw [normalWord_of_p_neg hp_neg, normalWord_of_p_neg hsg_neg, map_mul, map_mul,
        Semigroup.map_ppow, Semigroup.map_ppow, hm1]
      change pairQ s.a s.b s.add_pos * Semigroup.ppow yQ (m + 1) * xQ =
        pairQ (s * gen).a (s * gen).b _ * Semigroup.ppow yQ m
      rw [mul_assoc, ppow_yQ_succ_mul_xQ, ← mul_assoc, pairQ_mul_eQ]
      have ha_max : max s.a ((m + 1 : ℕ+) : ℕ) = (s * gen).a := by
        change max s.a ((-(s * gen).p).toNat + 1) = (s * gen).a
        have := s.neg_a_le; omega
      exact congrArg (· * Semigroup.ppow yQ m) (pairQ_congr ha_max hsb.symm)
  · have hsg_pos : 0 < (s * gen).p := by omega
    have hsb : (s * gen).b = max s.b 1 := by
      apply Nat.cast_injective (R := ℤ); rw [coe_mul_b, gen_b, hp0]; push_cast; omega
    have hp1 : (s * gen).p.toNat.toPNat (by omega) = 1 :=
      PNat.eq (show (s * gen).p.toNat = 1 by omega)
    rw [normalWord_of_p_eq_zero hp0, normalWord_of_p_pos hsg_pos, map_mul,
      Semigroup.map_ppow, hp1, Semigroup.ppow_one]
    change pairQ s.a s.b s.add_pos * xQ = pairQ (s * gen).a (s * gen).b _ * xQ
    conv_lhs => rw [← xQ_mul_yQ_mul_xQ]
    have hf1 : xQ * yQ = fQ 1 := by rw [fQ_eq, Semigroup.ppow_one, Semigroup.ppow_one]
    rw [← mul_assoc (pairQ _ _ _), hf1, pairQ_mul_fQ]
    exact congrArg (· * xQ) (pairQ_congr hsa.symm hsb.symm)
  · let k : ℕ+ := s.p.toNat.toPNat (by omega)
    have hsg_pos : 0 < (s * gen).p := by omega
    have hsb : (s * gen).b = max s.b ((k + 1 : ℕ+) : ℕ) := by
      apply Nat.cast_injective (R := ℤ)
      change ((s * gen).b : ℤ) = ((max s.b (s.p.toNat + 1) : ℕ) : ℤ)
      rw [coe_mul_b, gen_b]; push_cast; omega
    have hpk : (s * gen).p.toNat.toPNat (by omega) = k + 1 :=
      PNat.eq (show (s * gen).p.toNat = s.p.toNat + 1 by omega)
    rw [normalWord_of_p_pos hp_pos, normalWord_of_p_pos hsg_pos, map_mul, map_mul,
      Semigroup.map_ppow, Semigroup.map_ppow, hpk]
    change pairQ s.a s.b s.add_pos * Semigroup.ppow xQ k * xQ =
      pairQ (s * gen).a (s * gen).b _ * Semigroup.ppow xQ (k + 1)
    have hfk : Semigroup.ppow xQ (k + 1) = fQ (k + 1) * Semigroup.ppow xQ (k + 1) := by
      rw [fQ_eq, ppow_xQ_reg]
    rw [mul_assoc, ← Semigroup.ppow_succ xQ k]
    conv_lhs => rw [hfk]
    rw [← mul_assoc (pairQ _ _ _), pairQ_mul_fQ]
    exact congrArg (· * Semigroup.ppow xQ (k + 1)) (pairQ_congr hsa.symm hsb.symm)

private lemma flipQ_pairQ (a b : ℕ) (h : 0 < a + b) :
    flipQ (pairQ a b h) = pairQ b a (by omega) := by
  have hfL : ∀ i : ℕ+, flipQ (eQ i) = fQ i := fun i ↦ by
    dsimp only [eQ, fQ]; rw [flipQ_mk, flipWord_idemLeftWord]
  have hfR : ∀ j : ℕ+, flipQ (fQ j) = eQ j := fun j ↦ by
    dsimp only [eQ, fQ]; rw [flipQ_mk, flipWord_idemRightWord]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pairQ_zero_left, pairQ_zero_right, hfR]
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [pairQ_zero_right, pairQ_zero_left, hfL]
    · rw [pairQ_of_pos ha hb, pairQ_of_pos hb ha, map_mul, hfL, hfR, eQ_mul_fQ]

private lemma flipQ_mk_normalWord (s : MonogenicFreeInverse) :
    flipQ (PresentedSemigroup.mk scheinRels (normalWord s)) =
      PresentedSemigroup.mk scheinRels (normalWord (swapMulEquiv s)) := by
  rcases lt_trichotomy s.p 0 with hp_neg | hp0 | hp_pos
  · have hsp_pos : 0 < (swapMulEquiv s).p := by simp only [swapMulEquiv_p]; omega
    have hnat : (-s.p).toNat.toPNat (by omega) =
        (swapMulEquiv s).p.toNat.toPNat (by omega) := PNat.eq rfl
    rw [normalWord_of_p_neg hp_neg, normalWord_of_p_pos hsp_pos, map_mul, map_mul,
      map_mul, Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.map_ppow]
    change flipQ (pairQ s.a s.b s.add_pos) * Semigroup.ppow (flipQ yQ) _ =
      pairQ s.b s.a _ * Semigroup.ppow xQ _
    rw [flipQ_pairQ, flipQ_yQ, hnat]
  · have hsp0 : (swapMulEquiv s).p = 0 := by simp [hp0]
    rw [normalWord_of_p_eq_zero hp0, normalWord_of_p_eq_zero hsp0]; exact flipQ_pairQ s.a s.b _
  · have hsp_neg : (swapMulEquiv s).p < 0 := by simp only [swapMulEquiv_p]; omega
    have hnat : s.p.toNat.toPNat (by omega) =
        (-(swapMulEquiv s).p).toNat.toPNat (by omega) := PNat.eq (by simp)
    rw [normalWord_of_p_pos hp_pos, normalWord_of_p_neg hsp_neg, map_mul, map_mul,
      map_mul, Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.map_ppow]
    change flipQ (pairQ s.a s.b s.add_pos) * Semigroup.ppow (flipQ xQ) _ =
      pairQ s.b s.a _ * Semigroup.ppow yQ _
    rw [flipQ_pairQ, flipQ_xQ, hnat]

private lemma mk_normalWord_mul_of (s : MonogenicFreeInverse) (b : Bool) :
    PresentedSemigroup.mk scheinRels (normalWord s) * PresentedSemigroup.of scheinRels b =
      PresentedSemigroup.mk scheinRels (normalWord (s * genEval b)) := by
  cases b with
  | true => exact mk_normalWord_mul_xQ s
  | false =>
    have h1 := congrArg flipQ (mk_normalWord_mul_xQ (swapMulEquiv s))
    have hmul : swapMulEquiv s * gen = swapMulEquiv (s * genInv) := by
      rw [map_mul, swapMulEquiv_genInv]
    rw [map_mul, flipQ_mk_normalWord, swapMulEquiv_swapMulEquiv, flipQ_xQ, hmul,
      flipQ_mk_normalWord, swapMulEquiv_swapMulEquiv] at h1
    exact h1

private lemma mk_normalWord_mul_mk (s : MonogenicFreeInverse) (w : FreeSemigroup Bool) :
    PresentedSemigroup.mk scheinRels (normalWord s) * PresentedSemigroup.mk scheinRels w =
      PresentedSemigroup.mk scheinRels (normalWord (s * FreeSemigroup.lift genEval w)) := by
  induction w using FreeSemigroup.recOnMul generalizing s with
  | ih1 b => exact mk_normalWord_mul_of s b
  | ih2 b v _ ihv =>
    rw [map_mul, PresentedSemigroup.mk_of, ← mul_assoc, mk_normalWord_mul_of, ihv, map_mul,
      FreeSemigroup.lift_of, mul_assoc]

private theorem mk_eq_mk_normalWord_lift (w : FreeSemigroup Bool) :
    PresentedSemigroup.mk scheinRels w =
      PresentedSemigroup.mk scheinRels (normalWord (FreeSemigroup.lift genEval w)) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b =>
    cases b with
    | true =>
      have hg : normalWord gen = xWord * xInvWord * xWord := by
        have hp1 : gen.p.toNat.toPNat (by decide) = 1 := PNat.eq rfl
        have h1 : (1 : ℕ).toPNat (by omega) = 1 := PNat.eq rfl
        rw [normalWord_of_p_pos (by simp), hp1, Semigroup.ppow_one,
          idemPairWord_congr (h₂ := Nat.zero_lt_one) gen_a gen_b, idemPairWord_zero_left, h1]
        rfl
      change xQ = PresentedSemigroup.mk scheinRels (normalWord gen)
      rw [hg, map_mul, map_mul]; exact xQ_mul_yQ_mul_xQ.symm
    | false =>
      have hg : normalWord genInv = xInvWord * xWord * xInvWord := by
        have hp1 : (-genInv.p).toNat.toPNat (by simp) = 1 := PNat.eq rfl
        have h1 : (1 : ℕ).toPNat (by omega) = 1 := PNat.eq rfl
        rw [normalWord_of_p_neg (by simp), hp1, Semigroup.ppow_one,
          idemPairWord_congr (h₂ := by omega) genInv_a genInv_b, idemPairWord_zero_right, h1]
        rfl
      change yQ = PresentedSemigroup.mk scheinRels (normalWord genInv)
      rw [hg, map_mul, map_mul]; exact yQ_mul_xQ_mul_yQ.symm
  | ih2 b v ihb _ => rw [map_mul, ihb, mk_normalWord_mul_mk, map_mul]

/-- `scheinRels` hold under `FreeSemigroup.lift genEval`. -/
theorem scheinRels_holds (u v : FreeSemigroup Bool) (huv : (u, v) ∈ scheinRels) :
    FreeSemigroup.lift genEval u = FreeSemigroup.lift genEval v := by
  have heq : genEval = fun b : Bool ↦ cond b gen (star gen) := funext fun b ↦ by cases b <;> rfl
  rw [heq]; exact lift_scheinRels_of_inverseSemigroup gen u v huv

end ScheinProof

/-- **Schein's Presentation Theorem (Kernel Form)**: the kernel congruence of
`FreeSemigroup.lift genEval` equals `SemigroupPresentation.con scheinRels`. -/
theorem ker_lift_genEval_eq_con_scheinRels :
    Con.ker (FreeSemigroup.lift genEval) = SemigroupPresentation.con scheinRels := by
  refine le_antisymm (fun u v huv ↦ ?_)
    (Con.conGen_le.mpr fun u v huv ↦ scheinRels_holds u v huv)
  change FreeSemigroup.lift genEval u = FreeSemigroup.lift genEval v at huv
  exact PresentedSemigroup.mk_eq_mk_iff.mp
    ((mk_eq_mk_normalWord_lift u).trans (huv ▸ (mk_eq_mk_normalWord_lift v).symm))

/-- **Schein's Presentation Theorem**: `PresentedSemigroup scheinRels` is multiplicatively
isomorphic to `MonogenicFreeInverse`. -/
def presentedScheinMulEquiv : PresentedSemigroup scheinRels ≃* MonogenicFreeInverse where
  toFun := PresentedSemigroup.lift genEval scheinRels_holds
  invFun s := PresentedSemigroup.mk scheinRels (normalWord s)
  left_inv q := by
    induction q using PresentedSemigroup.inductionOn with
    | h w => exact (mk_eq_mk_normalWord_lift w).symm
  right_inv := lift_genEval_normalWord
  map_mul' := (PresentedSemigroup.lift genEval scheinRels_holds).map_mul

@[simp, grind =] lemma presentedScheinMulEquiv_mk (w : FreeSemigroup Bool) :
    presentedScheinMulEquiv (PresentedSemigroup.mk scheinRels w) =
      FreeSemigroup.lift genEval w := rfl
@[simp, grind =] lemma presentedScheinMulEquiv_of (b : Bool) :
    presentedScheinMulEquiv (PresentedSemigroup.of scheinRels b) = genEval b := rfl
@[simp, grind =] lemma presentedScheinMulEquiv_symm_apply (s : MonogenicFreeInverse) :
    presentedScheinMulEquiv.symm s = PresentedSemigroup.mk scheinRels (normalWord s) := rfl

/-- Universal isomorphism `FreeInverseSemigroup Unit ≃* MonogenicFreeInverse` sending
`FreeInverseSemigroup.of ()` to `gen`. -/
def freeInverseUnitMulEquiv : FreeInverseSemigroup Unit ≃* MonogenicFreeInverse where
  toFun := FreeInverseSemigroup.lift fun _ ↦ gen
  invFun := (PresentedSemigroup.lift
      (fun b ↦ cond b (FreeInverseSemigroup.of ()) (star (FreeInverseSemigroup.of ())))
      (lift_scheinRels_of_inverseSemigroup (FreeInverseSemigroup.of ()))).comp
    presentedScheinMulEquiv.symm.toMulHom
  left_inv x := by
    let bwdSchein := PresentedSemigroup.lift
      (fun b ↦ cond b (FreeInverseSemigroup.of ()) (star (FreeInverseSemigroup.of ())))
      (lift_scheinRels_of_inverseSemigroup (FreeInverseSemigroup.of ()))
    have hhom : (bwdSchein.comp presentedScheinMulEquiv.symm.toMulHom).comp
        (FreeInverseSemigroup.lift fun _ ↦ gen) = MulHom.id _ :=
      FreeInverseSemigroup.hom_ext fun ⟨⟩ ↦ by
        have hgen : presentedScheinMulEquiv.symm gen = PresentedSemigroup.of scheinRels true :=
          presentedScheinMulEquiv.symm_apply_apply (PresentedSemigroup.of scheinRels true)
        change bwdSchein (presentedScheinMulEquiv.symm gen) = FreeInverseSemigroup.of ()
        rw [hgen]; rfl
    exact DFunLike.congr_fun hhom x
  right_inv s := by
    let fwd : FreeInverseSemigroup Unit →ₙ* MonogenicFreeInverse :=
      FreeInverseSemigroup.lift fun _ ↦ gen
    let bwdSchein := PresentedSemigroup.lift
      (fun b ↦ cond b (FreeInverseSemigroup.of ()) (star (FreeInverseSemigroup.of ())))
      (lift_scheinRels_of_inverseSemigroup (FreeInverseSemigroup.of ()))
    obtain ⟨w, rfl⟩ := surjective_lift_genEval s
    change fwd (bwdSchein (presentedScheinMulEquiv.symm
      (presentedScheinMulEquiv (PresentedSemigroup.mk scheinRels w)))) = _
    rw [MulEquiv.symm_apply_apply]
    have hcomp : fwd.comp bwdSchein = presentedScheinMulEquiv.toMulHom :=
      PresentedSemigroup.ext fun b ↦ by
        cases b <;> simp [fwd, bwdSchein, FreeInverseSemigroup.lift_star]
    exact DFunLike.congr_fun hcomp (PresentedSemigroup.mk scheinRels w)
  map_mul' := (FreeInverseSemigroup.lift fun _ ↦ gen).map_mul

@[simp, grind =] lemma freeInverseUnitMulEquiv_of :
    freeInverseUnitMulEquiv (FreeInverseSemigroup.of ()) = gen := rfl
@[simp, grind =] lemma freeInverseUnitMulEquiv_symm_gen :
    freeInverseUnitMulEquiv.symm gen = FreeInverseSemigroup.of () :=
  freeInverseUnitMulEquiv.symm_apply_apply (FreeInverseSemigroup.of ())
@[simp, grind =] lemma freeInverseUnitMulEquiv_symm_genInv :
    freeInverseUnitMulEquiv.symm genInv = star (FreeInverseSemigroup.of ()) :=
  (InverseSemigroup.map_star freeInverseUnitMulEquiv.symm.toMulHom gen).trans
    (congrArg star freeInverseUnitMulEquiv_symm_gen)

/-- Two semigroup homomorphisms out of `MonogenicFreeInverse` into an inverse semigroup agree iff
they agree on `gen`. -/
@[ext] theorem hom_ext {S : Type v} [InverseSemigroup S] {φ ψ : MonogenicFreeInverse →ₙ* S}
    (h : φ gen = ψ gen) : φ = ψ :=
  DFunLike.ext φ ψ fun x ↦ by
    have hcomp : φ.comp freeInverseUnitMulEquiv.toMulHom =
        ψ.comp freeInverseUnitMulEquiv.toMulHom :=
      FreeInverseSemigroup.hom_ext fun ⟨⟩ ↦ h
    simpa using DFunLike.congr_fun hcomp (freeInverseUnitMulEquiv.symm x)

/-- Universal lift `S → (MonogenicFreeInverse →ₙ* S)` sending `gen` to `s : S`. -/
def lift {S : Type v} [InverseSemigroup S] (s : S) : MonogenicFreeInverse →ₙ* S :=
  (FreeInverseSemigroup.lift fun _ : Unit ↦ s).comp freeInverseUnitMulEquiv.symm.toMulHom
@[simp, grind =] theorem lift_gen {S : Type v} [InverseSemigroup S] (s : S) : lift s gen = s := by
  change FreeInverseSemigroup.lift (fun _ : Unit ↦ s) (freeInverseUnitMulEquiv.symm gen) = s
  rw [freeInverseUnitMulEquiv_symm_gen, FreeInverseSemigroup.lift_of]
@[simp, grind =] theorem lift_genInv {S : Type v} [InverseSemigroup S] (s : S) :
    lift s genInv = star s := by rw [← star_gen, InverseSemigroup.map_star (lift s), lift_gen]
@[simp, grind =] theorem lift_star {S : Type v} [InverseSemigroup S] (s : S)
    (x : MonogenicFreeInverse) : lift s (star x) = star (lift s x) :=
  InverseSemigroup.map_star (lift s) x
/-- Evaluating `lift s` along `FreeSemigroup.lift genEval` agrees with evaluating words in
`FreeSemigroup Bool` at `s` and `star s`. -/
theorem lift_lift_genEval {S : Type v} [InverseSemigroup S] (s : S) (w : FreeSemigroup Bool) :
    lift s (FreeSemigroup.lift genEval w) =
      FreeSemigroup.lift (fun b : Bool ↦ cond b s (star s)) w := by
  have hcomp : (lift s).comp (FreeSemigroup.lift genEval) =
      FreeSemigroup.lift (fun b : Bool ↦ cond b s (star s)) :=
    FreeSemigroup.hom_ext (funext fun b ↦ by cases b <;> simp)
  exact DFunLike.congr_fun hcomp w

/-- Explicit evaluation formula for `MonogenicFreeInverse.lift s` on any element `u = (-a, p, b)`
via its canonical normal-form word $x^{-a} x^a x^b x^{-b} x^p$. -/
theorem lift_eq_lift_normalWord {S : Type v} [InverseSemigroup S] (s : S)
    (u : MonogenicFreeInverse) :
    lift s u = FreeSemigroup.lift (fun b : Bool ↦ cond b s (star s)) (normalWord u) := by
  conv_lhs => rw [← lift_genEval_normalWord u]
  exact lift_lift_genEval s (normalWord u)

/-- Uniqueness of `MonogenicFreeInverse.lift`. -/
theorem lift_unique {S : Type v} [InverseSemigroup S] (s : S) (φ : MonogenicFreeInverse →ₙ* S)
    (hφ : φ gen = s) : φ = lift s := hom_ext (hφ.trans (lift_gen s).symm)

/-- Universal property equivalence `(MonogenicFreeInverse →ₙ* S) ≃ S` evaluating at `gen`. -/
def liftEquiv {S : Type v} [InverseSemigroup S] : (MonogenicFreeInverse →ₙ* S) ≃ S where
  toFun φ := φ gen; invFun := lift
  left_inv φ := (lift_unique (φ gen) φ rfl).symm; right_inv := lift_gen
@[simp, grind =] lemma liftEquiv_apply {S : Type v} [InverseSemigroup S]
    (φ : MonogenicFreeInverse →ₙ* S) : liftEquiv φ = φ gen := rfl
@[simp, grind =] lemma liftEquiv_symm_apply {S : Type v} [InverseSemigroup S] (s : S) :
    liftEquiv.symm s = lift s := rfl

end MonogenicFreeInverse
end InverseSemigroup
end
