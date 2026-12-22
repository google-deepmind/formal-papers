module

public import PaperLib.Algebra.HomLie.Subalgebra
public import Mathlib.Algebra.Lie.Quotient

/-!
# Quotient Hom-Lie Algebras and Isomorphism Theorems

Quotient Hom-Lie algebras `L ⧸ I` by a `HomLieIdeal I`, the canonical quotient morphism `mkQ`,
the universal property `liftQ`, functoriality `mapQ`, the first isomorphism theorem
`quotKerEquivRange`, quotient equivalences for products and trivial ideals, and the bridge to
Mathlib's `LieSubmodule.Quotient`.

## Main declarations

- `HomLieIdeal.Quotient.homLieAlgebra`: the quotient Hom-Lie algebra structure on
  `L ⧸ I.toSubmodule`.
- `HomLieIdeal.mkQ`, `HomLieIdeal.liftQ`, `HomLieIdeal.mapQ`: quotient morphism, universal
  property, and induced maps between quotients.
- `HomLieHom.quotKerEquivRange`, `HomLieHom.quotKerEquivOfSurjective`: first isomorphism
  theorem for Hom-Lie algebras.
- `HomLieIdeal.prodQuotientEquiv`, `HomLieIdeal.quotBotEquiv`, `HomLieIdeal.quotEquivOfEq`,
  `HomLieIdeal.quotientLieEquiv`: quotient isomorphism for products, quotient by `⊥`, and bridge
  to `L ⧸ I.toLieIdeal`.

## References

* Shadi Shaqaqha, Nadeen Kdaisat, *Extraction Algorithm of Hom-Lie Algebras Based on Solvable
  and Nilpotent Groups*, arXiv:2303.14826 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib

universe u v w w₁

namespace HomLieIdeal

section QuotientAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
variable {H : HomLieAlgebra R L} (I : HomLieIdeal H)

/-- The quotient Hom-Lie algebra structure on `L ⧸ I.toSubmodule` for a Hom-Lie ideal `I`. -/
def Quotient.homLieAlgebra : HomLieAlgebra R (L ⧸ I.toSubmodule) :=
  let bL : L → (L ⧸ I.toSubmodule) →ₗ[R] (L ⧸ I.toSubmodule) := fun x ↦
    I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp (H.bracket x)) fun y hy ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact I.bracket_mem_right hy
  { twist :=
      I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp H.twist) fun x hx ↦ by
        simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact I.twist_mem hx
    bracket :=
      I.toSubmodule.liftQ
        { toFun := bL
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
            induction q using Submodule.Quotient.induction_on with
            | _ y =>
              simp only [LinearMap.add_apply]
              change Submodule.Quotient.mk (H.bracket (x₁ + x₂) y) =
                Submodule.Quotient.mk (H.bracket x₁ y) + Submodule.Quotient.mk (H.bracket x₂ y)
              rw [H.bracket_add_left x₁ x₂ y]
              rfl
          map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
            induction q using Submodule.Quotient.induction_on with
            | _ y =>
              simp only [RingHom.id_apply, LinearMap.smul_apply]
              change Submodule.Quotient.mk (H.bracket (r • x) y) =
                r • Submodule.Quotient.mk (H.bracket x y)
              rw [map_smul, LinearMap.smul_apply]
              rfl }
        fun x hx ↦ by
          simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
          refine LinearMap.ext fun q ↦ ?_
          induction q using Submodule.Quotient.induction_on with
          | _ y =>
            change Submodule.Quotient.mk (H.bracket x y) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact I.bracket_mem_left hx
    bracket_skew' q₁ q₂ := by
      induction q₁ using Submodule.Quotient.induction_on with
      | _ x =>
        induction q₂ using Submodule.Quotient.induction_on with
        | _ y =>
          change bL x (Submodule.Quotient.mk y) = -(bL y (Submodule.Quotient.mk x))
          change Submodule.Quotient.mk (H.bracket x y) = -Submodule.Quotient.mk (H.bracket y x)
          rw [H.bracket_skew x y, Submodule.Quotient.mk_neg]
    hom_jacobi' q₁ q₂ q₃ := by
      induction q₁ using Submodule.Quotient.induction_on with
      | _ x =>
        induction q₂ using Submodule.Quotient.induction_on with
        | _ y =>
          induction q₃ using Submodule.Quotient.induction_on with
          | _ z =>
            change Submodule.Quotient.mk
                (H.bracket (H.twist x) (H.bracket y z) +
                  H.bracket (H.twist y) (H.bracket z x) +
                  H.bracket (H.twist z) (H.bracket x y)) = 0
            rw [H.hom_jacobi x y z, Submodule.Quotient.mk_zero] }

/-- Evaluation of `twist` on a coset in `Quotient.homLieAlgebra I`. -/
@[simp, grind =]
theorem Quotient.twist_mk (x : L) :
    (Quotient.homLieAlgebra I).twist (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (H.twist x) :=
  rfl

/-- Evaluation of `bracket` on cosets in `Quotient.homLieAlgebra I`. -/
@[simp, grind =]
theorem Quotient.bracket_mk (x y : L) :
    (Quotient.homLieAlgebra I).bracket (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.bracket x y) :=
  rfl

/-- Every quotient of a multiplicative Hom-Lie algebra is multiplicative. -/
instance Quotient.instIsMultiplicative [H.IsMultiplicative] :
    (Quotient.homLieAlgebra I).IsMultiplicative where
  map_bracket' q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        simp only [Quotient.bracket_mk, Quotient.twist_mk,
          PaperLib.HomLieAlgebra.IsMultiplicative.map_bracket]

/-- Every quotient of an abelian Hom-Lie algebra is abelian. -/
instance Quotient.instIsAbelian [H.IsAbelian] :
    (Quotient.homLieAlgebra I).IsAbelian where
  bracket_eq_zero q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        simp only [Quotient.bracket_mk, PaperLib.HomLieAlgebra.IsAbelian.bracket_apply,
          Submodule.Quotient.mk_zero]

/-- Canonical quotient Hom-Lie morphism `L → L ⧸ I`. -/
def mkQ : HomLieHom H (Quotient.homLieAlgebra I) where
  toLinearMap := I.toSubmodule.mkQ
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

/-- Evaluation of `HomLieIdeal.mkQ`. -/
@[simp, grind =]
theorem mkQ_apply (x : L) : I.mkQ x = Submodule.Quotient.mk x := rfl

/-- `HomLieIdeal.mkQ` is surjective. -/
theorem mkQ_surjective : Function.Surjective I.mkQ :=
  Submodule.mkQ_surjective I.toSubmodule

/-- The kernel of `I.mkQ` is `I`. -/
@[simp]
theorem ker_mkQ : _root_.HomLieHom.ker I.mkQ = I := by
  ext x
  simp [_root_.HomLieHom.mem_ker, mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The range of `I.mkQ` is `⊤`. -/
@[simp]
theorem range_mkQ : _root_.HomLieHom.range I.mkQ = ⊤ :=
  _root_.HomLieHom.range_eq_top_of_surjective I.mkQ I.mkQ_surjective

end QuotientAlgebra

section Universal

variable {R : Type u} {L : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable {H : HomLieAlgebra R L} {H₂ : HomLieAlgebra R L₂} {H₃ : HomLieAlgebra R L₃}

/-- Universal property of the quotient: a Hom-Lie morphism vanishing on `I` factors through
`Quotient.homLieAlgebra I`. -/
def liftQ (I : HomLieIdeal H) (f : HomLieHom H H₂) (hf : I ≤ _root_.HomLieHom.ker f) :
    HomLieHom (Quotient.homLieAlgebra I) H₂ where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap fun x hx ↦
    (_root_.HomLieHom.mem_ker f).mp (hf hx)
  map_twist' q := by
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change f (H.twist x) = H₂.twist (f x)
      exact f.map_twist x
  map_bracket' q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        change f (H.bracket x y) = H₂.bracket (f x) (f y)
        exact f.map_bracket x y

/-- Evaluation of `HomLieIdeal.liftQ` on a coset. -/
@[simp, grind =]
theorem liftQ_mk (I : HomLieIdeal H) (f : HomLieHom H H₂) (hf : I ≤ _root_.HomLieHom.ker f)
    (x : L) :
    I.liftQ f hf (Submodule.Quotient.mk x) = f x := rfl

/-- Composition `I.liftQ f hf ∘ I.mkQ = f`. -/
@[simp]
theorem liftQ_comp_mkQ (I : HomLieIdeal H) (f : HomLieHom H H₂)
    (hf : I ≤ _root_.HomLieHom.ker f) :
    (I.liftQ f hf).comp I.mkQ = f := by
  ext x; rfl

/-- Uniqueness of the factorization through `I.mkQ`. -/
theorem liftQ_unique (I : HomLieIdeal H) (f : HomLieHom H H₂) (hf : I ≤ _root_.HomLieHom.ker f)
    (g : HomLieHom (Quotient.homLieAlgebra I) H₂) (hg : g.comp I.mkQ = f) :
    g = I.liftQ f hf := by
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ x => exact DFunLike.congr_fun hg x

/-- `I.liftQ f hf` is surjective whenever `f` is surjective. -/
theorem liftQ_surjective_of_surjective (I : HomLieIdeal H) (f : HomLieHom H H₂)
    (hf : I ≤ _root_.HomLieHom.ker f) (hsurj : Function.Surjective f) :
    Function.Surjective (I.liftQ f hf) := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- Induced Hom-Lie morphism between quotients `L ⧸ I → L₂ ⧸ J` when `f '' I ⊆ J`. -/
def mapQ (I : HomLieIdeal H) (J : HomLieIdeal H₂) (f : HomLieHom H H₂)
    (hf : I ≤ J.comap f) :
    HomLieHom (Quotient.homLieAlgebra I) (Quotient.homLieAlgebra J) :=
  I.liftQ (J.mkQ.comp f) fun x hx ↦ by
    simp only [_root_.HomLieHom.mem_ker, PaperLib.HomLieHom.comp_apply, mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hf hx

/-- Evaluation of `HomLieIdeal.mapQ` on a coset. -/
@[simp, grind =]
theorem mapQ_mk (I : HomLieIdeal H) (J : HomLieIdeal H₂) (f : HomLieHom H H₂)
    (hf : I ≤ J.comap f) (x : L) :
    mapQ I J f hf (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

end Universal

end HomLieIdeal

namespace HomLieHom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L₂] [Module R L₂]
variable {H : HomLieAlgebra R L} {H₂ : HomLieAlgebra R L₂}

/-- **First Isomorphism Theorem for Hom-Lie algebras**: `L ⧸ f.ker ≃ f.range`. -/
noncomputable def quotKerEquivRange (f : HomLieHom H H₂) :
    HomLieEquiv (HomLieIdeal.Quotient.homLieAlgebra (ker f)) (range f).toHomLieAlgebra := by
  let core : HomLieHom H (range f).toHomLieAlgebra :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨f x, (mem_range f).mpr ⟨x, rfl⟩⟩
          map_add' := fun x y ↦ Subtype.ext (map_add f x y)
          map_smul' := fun r x ↦ Subtype.ext (map_smul f r x) }
      map_twist' := fun x ↦ Subtype.ext (f.map_twist x)
      map_bracket' := fun x y ↦ Subtype.ext (f.map_bracket x y) }
  have hker : ker f ≤ ker core := fun x hx ↦ by
    simp only [mem_ker] at hx ⊢
    exact Subtype.ext hx
  refine HomLieEquiv.ofBijective ((ker f).liftQ core hker) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x₁ =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ x₂ =>
        simp only [HomLieIdeal.liftQ_mk, Subtype.ext_iff] at hq
        change f x₁ = f x₂ at hq
        rw [Submodule.Quotient.eq, HomLieIdeal.mem_toSubmodule, mem_ker, map_sub,
          sub_eq_zero, hq]
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (mem_range f).mp hy
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- Evaluation of `HomLieHom.quotKerEquivRange` on a coset. -/
@[simp, grind =]
theorem quotKerEquivRange_mk (f : HomLieHom H H₂) (x : L) :
    ((quotKerEquivRange f (Submodule.Quotient.mk x) : range f) : L₂) = f x := rfl

/-- Isomorphism `L ⧸ f.ker ≃ L₂` induced by a surjective Hom-Lie morphism `f`. -/
noncomputable def quotKerEquivOfSurjective (f : HomLieHom H H₂) (hf : Function.Surjective f) :
    HomLieEquiv (HomLieIdeal.Quotient.homLieAlgebra (ker f)) H₂ :=
  HomLieEquiv.ofBijective ((ker f).liftQ f le_rfl)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Submodule.Quotient.induction_on with
      | _ x₁ =>
        induction q₂ using Submodule.Quotient.induction_on with
        | _ x₂ =>
          simp only [HomLieIdeal.liftQ_mk] at hq
          rw [Submodule.Quotient.eq, HomLieIdeal.mem_toSubmodule, mem_ker, map_sub,
            sub_eq_zero, hq],
      HomLieIdeal.liftQ_surjective_of_surjective (ker f) f le_rfl hf⟩

/-- Evaluation of `HomLieHom.quotKerEquivOfSurjective` on a coset. -/
@[simp, grind =]
theorem quotKerEquivOfSurjective_mk (f : HomLieHom H H₂) (hf : Function.Surjective f) (x : L) :
    quotKerEquivOfSurjective f hf (Submodule.Quotient.mk x) = f x := rfl

end HomLieHom

namespace HomLieIdeal

section Equivs

variable {R : Type u} [CommRing R]

/-- Canonical Hom-Lie equivalence `L ⧸ ⊥ ≃ L`. -/
def quotBotEquiv {L : Type v} [AddCommGroup L] [Module R L] (H : HomLieAlgebra R L) :
    HomLieEquiv (Quotient.homLieAlgebra (⊥ : HomLieIdeal H)) H where
  toLinearEquiv :=
    { toFun := fun q ↦ (⊥ : HomLieIdeal H).liftQ (HomLieHom.id H) (fun _ hx ↦ hx) q
      invFun := fun x ↦ Submodule.Quotient.mk x
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | _ x => rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun q₁ q₂ ↦ map_add _ q₁ q₂
      map_smul' := fun r q ↦ map_smul _ r q }
  map_twist' q := by
    induction q using Submodule.Quotient.induction_on with
    | _ x => rfl
  map_bracket' q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y => rfl

/-- Evaluation of `quotBotEquiv` on a coset. -/
theorem quotBotEquiv_mk {L : Type v} [AddCommGroup L] [Module R L] (H : HomLieAlgebra R L)
    (x : L) : quotBotEquiv H (Submodule.Quotient.mk x) = x := rfl

/-- `L ⧸ ⊤` is subsingleton. -/
instance quotTopSubsingleton {L : Type v} [AddCommGroup L] [Module R L] (H : HomLieAlgebra R L) :
    Subsingleton (L ⧸ (⊤ : HomLieIdeal H).toSubmodule) where
  allEq q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x₁ =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ x₂ =>
        rw [Submodule.Quotient.eq]
        trivial

/-- Hom-Lie equivalence `L ⧸ I ≃ L ⧸ J` induced by `I = J`. -/
def quotEquivOfEq {L : Type v} [AddCommGroup L] [Module R L] {H : HomLieAlgebra R L}
    {I J : HomLieIdeal H} (h : I = J) :
    HomLieEquiv (Quotient.homLieAlgebra I) (Quotient.homLieAlgebra J) where
  toLinearEquiv := Submodule.quotEquivOfEq I.toSubmodule J.toSubmodule (congrArg toSubmodule h)
  map_twist' q := by
    induction q using Submodule.Quotient.induction_on with
    | _ x => rfl
  map_bracket' q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y => rfl

/-- Product quotient isomorphism `(L₁ × L₂) ⧸ (I₁ × I₂) ≃ (L₁ ⧸ I₁) × (L₂ ⧸ I₂)`. -/
noncomputable def prodQuotientEquiv
    {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    (I₁ : HomLieIdeal H₁) (I₂ : HomLieIdeal H₂) :
    HomLieEquiv (Quotient.homLieAlgebra (I₁.prod I₂))
      ((Quotient.homLieAlgebra I₁).prod (Quotient.homLieAlgebra I₂)) := by
  let f : HomLieHom (H₁.prod H₂) ((Quotient.homLieAlgebra I₁).prod (Quotient.homLieAlgebra I₂)) :=
    I₁.mkQ.prodMap I₂.mkQ
  have hker : _root_.HomLieHom.ker f = I₁.prod I₂ := by
    ext ⟨x₁, x₂⟩
    simp [f, _root_.HomLieHom.mem_ker, Prod.ext_iff, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective f := fun ⟨q₁, q₂⟩ ↦ by
    obtain ⟨x₁, rfl⟩ := I₁.mkQ_surjective q₁
    obtain ⟨x₂, rfl⟩ := I₂.mkQ_surjective q₂
    exact ⟨(x₁, x₂), rfl⟩
  exact (quotEquivOfEq hker.symm).trans (_root_.HomLieHom.quotKerEquivOfSurjective f hsurj)

/-- Evaluation of `prodQuotientEquiv` on a coset. -/
@[simp, grind =]
theorem prodQuotientEquiv_mk
    {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    (I₁ : HomLieIdeal H₁) (I₂ : HomLieIdeal H₂) (x : L₁ × L₂) :
    prodQuotientEquiv I₁ I₂ (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2) := rfl

/-- Canonical Hom-Lie equivalence `(L₁ × L₂) ⧸ (⊤ × ⊥) ≃ L₂`. -/
noncomputable def prodTopBotQuotEquiv
    {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) :
    HomLieEquiv (Quotient.homLieAlgebra ((⊤ : HomLieIdeal H₁).prod (⊥ : HomLieIdeal H₂))) H₂ :=
  let proj : HomLieHom
      ((Quotient.homLieAlgebra (⊤ : HomLieIdeal H₁)).prod
        (Quotient.homLieAlgebra (⊥ : HomLieIdeal H₂)))
      (Quotient.homLieAlgebra (⊥ : HomLieIdeal H₂)) :=
    HomLieHom.snd _ _
  let e : HomLieEquiv
      ((Quotient.homLieAlgebra (⊤ : HomLieIdeal H₁)).prod
        (Quotient.homLieAlgebra (⊥ : HomLieIdeal H₂)))
      (Quotient.homLieAlgebra (⊥ : HomLieIdeal H₂)) :=
    { toLinearEquiv :=
        { toFun := proj
          invFun := fun q ↦ (0, q)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun x y ↦ map_add proj x y
          map_smul' := fun r x ↦ map_smul proj r x }
      map_twist' := fun x ↦ proj.map_twist x
      map_bracket' := fun x y ↦ proj.map_bracket x y }
  ((prodQuotientEquiv (⊤ : HomLieIdeal H₁) (⊥ : HomLieIdeal H₂)).trans e).trans (quotBotEquiv H₂)

/-- Evaluation of `prodTopBotQuotEquiv` on a coset. -/
@[simp, grind =]
theorem prodTopBotQuotEquiv_mk
    {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) (x : L₁ × L₂) :
    prodTopBotQuotEquiv H₁ H₂ (Submodule.Quotient.mk x) = x.2 := rfl

end Equivs

section LieBridge

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Bridge between Hom-Lie quotients and Mathlib's `LieSubmodule.Quotient`. -/
def quotientLieEquiv (I : HomLieIdeal (PaperLib.HomLieAlgebra.ofLieAlgebra R L)) :
    HomLieEquiv (Quotient.homLieAlgebra I)
      (PaperLib.HomLieAlgebra.ofLieAlgebra R (L ⧸ I.toLieIdeal)) where
  toLinearEquiv := LinearEquiv.refl R (L ⧸ I.toSubmodule)
  map_twist' q := by
    induction q using Submodule.Quotient.induction_on with
    | _ x => rfl
  map_bracket' q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y => rfl

end LieBridge

end HomLieIdeal
