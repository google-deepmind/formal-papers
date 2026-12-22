module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Semidirect Products of Monoids and Klawe's Strong-Følner Obstruction

This module develops reusable algebraic and combinatorial infrastructure for semigroups and
monoids underlying amenability of non-cancellative and one-sided cancellative semigroups:

1. **Opposite endomorphism actions**: `Monoid.End.opMulEquiv : Monoid.End T ≃* Monoid.End Tᵐᵒᵖ`,
   `MonoidHom.opAction : (M →* Monoid.End T) → (M →* Monoid.End Tᵐᵒᵖ)`, and the injective
   forgetful homomorphism `MulAut.toMonoidEnd : MulAut T →* Monoid.End T`.
2. **Left semidirect products (`Monoid.SemidirectLeft`)**: for monoids $T, S$ and a left action
   $\varphi : S \to \mathrm{End}(T)$ by monoid endomorphisms, $T \rtimes_\varphi S$ with product
   $(t_1, s_1)(t_2, s_2) = (t_1 \, \varphi(s_1)(t_2),\, s_1 s_2)$, canonical inclusions `inl` and
   `inr`, retraction `proj`, normal form, semiconjugation law, universal `lift`, and isomorphism
   `mulEquivSemidirectProduct` with Mathlib's group `SemidirectProduct`.
3. **Right semidirect products (`Monoid.SemidirectRight`) and opposite duality**: for monoids
   $S, T$ and $\psi : S^{\mathrm{op}} \to \mathrm{End}(T)$, $S \ltimes_\psi T$ with product
   $(s_1, t_1)(s_2, t_2) = (s_1 s_2,\, \psi(\mathrm{op}\, s_2)(t_1)\, t_2)$, inclusions,
   retraction, universal `lift`, and opposite duality `Monoid.SemidirectRight.mulEquivOpLeft`
   realizing $S \ltimes_\psi T \simeq^*
   (T^{\mathrm{op}} \rtimes_{\psi^{\mathrm{op}}} S^{\mathrm{op}})^{\mathrm{op}}$.
4. **Klawe's strong-Følner obstruction in right-cancellative semigroups**: for $s \ne t$ with
   $r s = r t$ and finite $A \subseteq S$,
   $|A| \le 2 |A \setminus r A| + |A \setminus s A| + |A \setminus t A|$ (hence the $(2, 1, 2)$,
   $(2, 2, 2)$, $(3, 1)$, and $(3, 2)$ bounds, plus the $1/4$ and $1/5$ boundary dichotomies).
5. **Witnesses and sharpness**: non-abelian monoid semidirect products by non-bijective
   endomorphisms, finite non-unital and infinite unital right-cancellative witnesses, and failure
   on $(\mathbb{Z}/2\mathbb{Z}, \cdot)$ without right cancellability.

## Main declarations

- `Monoid.End.opMulEquiv`, `MonoidHom.opAction`, `MulAut.toMonoidEnd`,
  `MulAut.toMonoidEnd_injective`
- `Monoid.SemidirectLeft`, `Monoid.SemidirectLeft.inl`, `Monoid.SemidirectLeft.inr`,
  `Monoid.SemidirectLeft.proj`, `Monoid.SemidirectLeft.lift`,
  `Monoid.SemidirectLeft.mulEquivProd`, `Monoid.SemidirectLeft.mulEquivSemidirectProduct`
- `Monoid.SemidirectRight`, `Monoid.SemidirectRight.inl`, `Monoid.SemidirectRight.inr`,
  `Monoid.SemidirectRight.proj`, `Monoid.SemidirectRight.lift`,
  `Monoid.SemidirectRight.mulEquivProd`, `Monoid.SemidirectRight.mulEquivOpLeft`
- `Semigroup.klawe_card_le_two_one_one`, `Semigroup.klawe_card_le_asymm`,
  `Semigroup.klawe_card_le`, `Semigroup.klawe_card_le_three_add_one`,
  `Semigroup.klawe_card_le_three_add_two`, `Semigroup.klawe_div_four_le_or`,
  `Semigroup.klawe_div_five_le_or`, `Semigroup.klawe_div_five_le_symmDiff_or`
- `Semigroup.exists_nontrivial_monoidSemidirect_nonBijective`,
  `Semigroup.exists_finite_rightCancel_klawe_witness`,
  `Semigroup.exists_infinite_monoid_rightCancel_klawe_witness`,
  `Semigroup.exists_not_klawe_without_isRightCancelMul`

## References

* Tom Hutchcroft, Nicolas Monod, Omer Tamuz, *A fixed-point theorem for face maps, or
  deletion-tolerant random finite sets*, arXiv:2505.21484 (2025) (source licensed under CC BY
  4.0).
-/

public section

/-! ### 1. Opposite Endomorphism Isomorphism and Induced Opposite Actions -/

namespace Monoid.End
section Opposite
variable {T : Type*} [MulOneClass T]

/-- Canonical multiplicative isomorphism $\mathrm{End}(T) \simeq^* \mathrm{End}(T^{\mathrm{op}})$
sending a monoid endomorphism $f : T \to T$ to $\mathrm{op} \circ f \circ \mathrm{unop}$. Because
multiplication in `Monoid.End` is function composition, passing to `MulOpposite` on the carrier is
covariant rather than contravariant. -/
def opMulEquiv : Monoid.End T ≃* Monoid.End Tᵐᵒᵖ :=
  { MonoidHom.op with map_mul' := fun _ _ ↦ rfl }

lemma opMulEquiv_def (f : Monoid.End T) : opMulEquiv f = MonoidHom.op f := (rfl)

@[simp, grind =] theorem opMulEquiv_apply (f : Monoid.End T) (x : Tᵐᵒᵖ) :
    opMulEquiv f x = MulOpposite.op (f x.unop) := (rfl)

@[simp, grind =] theorem opMulEquiv_symm_apply (f : Monoid.End Tᵐᵒᵖ) (t : T) :
    opMulEquiv.symm f t = (f (MulOpposite.op t)).unop := (rfl)
end Opposite
end Monoid.End

namespace MonoidHom
section OpAction
variable {M T : Type*} [MulOneClass M] [MulOneClass T]

/-- Given a monoid action $\psi : M \to \mathrm{End}(T)$ by endomorphisms, the induced action
$\psi^{\mathrm{op}} : M \to \mathrm{End}(T^{\mathrm{op}})$ on the opposite carrier obtained by
post-composing with `Monoid.End.opMulEquiv`. -/
def opAction (ψ : M →* Monoid.End T) : M →* Monoid.End Tᵐᵒᵖ :=
  Monoid.End.opMulEquiv.toMonoidHom.comp ψ

lemma opAction_def (ψ : M →* Monoid.End T) :
    ψ.opAction = Monoid.End.opMulEquiv.toMonoidHom.comp ψ := (rfl)

@[simp, grind =] theorem opAction_apply (ψ : M →* Monoid.End T) (m : M) (x : Tᵐᵒᵖ) :
    ψ.opAction m x = MulOpposite.op (ψ m x.unop) := (rfl)
end OpAction
end MonoidHom

namespace MulAut
section ToMonoidEnd
variable {T : Type*} [MulOneClass T]

/-- Canonical monoid homomorphism $\mathrm{Aut}(T) \to \mathrm{End}(T)$ forgetting invertibility
of a multiplicative automorphism. -/
def toMonoidEnd : MulAut T →* Monoid.End T :=
  ⟨⟨fun e ↦ e.toMonoidHom, rfl⟩, fun _ _ ↦ rfl⟩

lemma toMonoidEnd_def (e : MulAut T) : toMonoidEnd e = e.toMonoidHom := (rfl)

@[simp, grind =] theorem toMonoidEnd_apply (e : MulAut T) (t : T) : toMonoidEnd e t = e t := (rfl)

/-- The forgetful homomorphism `MulAut.toMonoidEnd` is injective. -/
theorem toMonoidEnd_injective : Function.Injective (toMonoidEnd : MulAut T → Monoid.End T) :=
  fun _ _ h ↦ MulEquiv.ext fun t ↦ DFunLike.congr_fun h t
end ToMonoidEnd
end MulAut

/-! ### 2. Left Semidirect Product of Monoids (`Monoid.SemidirectLeft`) -/

namespace Monoid

/-- Left semidirect product $T \rtimes_\varphi S$ of monoids $T$ and $S$ with respect to a left
action $\varphi : S \to \mathrm{End}(T)$ by monoid endomorphisms, equipped with multiplication
$(t_1, s_1)(t_2, s_2) = (t_1 \, \varphi(s_1)(t_2),\, s_1 s_2)$ and identity $(1, 1)$. -/
@[ext]
structure SemidirectLeft {T S : Type*} [Monoid T] [Monoid S]
    (φ : S →* Monoid.End T) where
  /-- The normal-side factor in $T$. -/
  left : T
  /-- The acting-monoid factor in $S$. -/
  right : S
  deriving DecidableEq

namespace SemidirectLeft
section Basic
variable {T S : Type*} [Monoid T] [Monoid S] {φ : S →* Monoid.End T}

/-- Monoid structure on the left semidirect product $T \rtimes_\varphi S$ with multiplication
$(t_1, s_1)(t_2, s_2) = (t_1 \, \varphi(s_1)(t_2),\, s_1 s_2)$ and identity $(1, 1)$. -/
instance instMonoid : Monoid (SemidirectLeft φ) where
  mul a b := ⟨a.left * φ a.right b.left, a.right * b.right⟩
  mul_assoc a b c := SemidirectLeft.ext
    (by change a.left * φ a.right b.left * φ (a.right * b.right) c.left =
          a.left * φ a.right (b.left * φ b.right c.left); simp [mul_assoc])
    (mul_assoc a.right b.right c.right)
  one := ⟨1, 1⟩
  one_mul a := SemidirectLeft.ext
    (by change (1 : T) * φ 1 a.left = a.left; simp) (one_mul a.right)
  mul_one a := SemidirectLeft.ext
    (by change a.left * φ a.right 1 = a.left; simp) (mul_one a.right)

lemma mul_def (a b : SemidirectLeft φ) :
    a * b = ⟨a.left * φ a.right b.left, a.right * b.right⟩ := (rfl)

@[simp, grind =] theorem mk_mul_mk (t₁ t₂ : T) (s₁ s₂ : S) :
    (⟨t₁, s₁⟩ * ⟨t₂, s₂⟩ : SemidirectLeft φ) = ⟨t₁ * φ s₁ t₂, s₁ * s₂⟩ := (rfl)

@[simp, grind =] theorem mul_left (a b : SemidirectLeft φ) :
    (a * b).left = a.left * φ a.right b.left := (rfl)

@[simp, grind =] theorem mul_right (a b : SemidirectLeft φ) :
    (a * b).right = a.right * b.right := (rfl)

lemma one_def : (1 : SemidirectLeft φ) = ⟨1, 1⟩ := (rfl)

@[simp, grind =] theorem one_left : (1 : SemidirectLeft φ).left = 1 := (rfl)

@[simp, grind =] theorem one_right : (1 : SemidirectLeft φ).right = 1 := (rfl)

/-- Default element $(1, 1)$ of `Monoid.SemidirectLeft φ`. -/
instance instInhabited : Inhabited (SemidirectLeft φ) := ⟨1⟩

/-- Underlying set-theoretic bijection between `Monoid.SemidirectLeft φ` and `T × S`. -/
def equivProd : SemidirectLeft φ ≃ T × S :=
  ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply (x : SemidirectLeft φ) :
    equivProd x = (x.left, x.right) := (rfl)

@[simp, grind =] theorem equivProd_symm_apply (p : T × S) :
    (equivProd : SemidirectLeft φ ≃ T × S).symm p = ⟨p.1, p.2⟩ := (rfl)

/-- Finiteness of `Monoid.SemidirectLeft φ` when both factors are finite. -/
instance instFinite [Finite T] [Finite S] : Finite (SemidirectLeft φ) :=
  Finite.of_equiv (T × S) equivProd.symm

/-- `Fintype` structure on `Monoid.SemidirectLeft φ` transported along `equivProd`. -/
instance instFintype [Fintype T] [Fintype S] : Fintype (SemidirectLeft φ) :=
  Fintype.ofEquiv (T × S) equivProd.symm

/-- Nontriviality of `Monoid.SemidirectLeft φ` from nontriviality of $T$. -/
instance instNontrivialLeft [Nontrivial T] : Nontrivial (SemidirectLeft φ) :=
  let ⟨t₁, t₂, hne⟩ := exists_pair_ne T; ⟨⟨⟨t₁, 1⟩, ⟨t₂, 1⟩, fun h ↦ hne (congrArg left h)⟩⟩

/-- Nontriviality of `Monoid.SemidirectLeft φ` from nontriviality of $S$. -/
instance instNontrivialRight [Nontrivial S] : Nontrivial (SemidirectLeft φ) :=
  let ⟨s₁, s₂, hne⟩ := exists_pair_ne S; ⟨⟨⟨1, s₁⟩, ⟨1, s₂⟩, fun h ↦ hne (congrArg right h)⟩⟩

/-- When the twisting action is trivial ($\varphi = 1$), `Monoid.SemidirectLeft 1` is canonically
isomorphic to the direct product monoid $T \times S$. -/
def mulEquivProd : SemidirectLeft (1 : S →* Monoid.End T) ≃* T × S :=
  { equivProd with map_mul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem mulEquivProd_apply (x : SemidirectLeft (1 : S →* Monoid.End T)) :
    mulEquivProd x = (x.left, x.right) := (rfl)

@[simp, grind =] theorem mulEquivProd_symm_apply (p : T × S) :
    (mulEquivProd : SemidirectLeft (1 : S →* Monoid.End T) ≃* T × S).symm p = ⟨p.1, p.2⟩ := (rfl)

/-- Canonical left inclusion $T \to^* T \rtimes_\varphi S$ sending $t \mapsto (t, 1)$. -/
def inl : T →* SemidirectLeft φ := ⟨⟨fun t ↦ ⟨t, 1⟩, rfl⟩, fun _ _ ↦ by ext <;> simp⟩

lemma inl_def (t : T) : (inl t : SemidirectLeft φ) = ⟨t, 1⟩ := (rfl)

@[simp, grind =] theorem left_inl (t : T) : (inl t : SemidirectLeft φ).left = t := (rfl)

@[simp, grind =] theorem right_inl (t : T) : (inl t : SemidirectLeft φ).right = 1 := (rfl)

/-- The canonical inclusion `inl : T →* Monoid.SemidirectLeft φ` is injective. -/
theorem inl_injective : Function.Injective (inl : T → SemidirectLeft φ) :=
  Function.LeftInverse.injective left_inl

@[simp, grind =] theorem inl_inj {t₁ t₂ : T} :
    (inl t₁ : SemidirectLeft φ) = inl t₂ ↔ t₁ = t₂ := inl_injective.eq_iff

/-- Canonical right section $S \to^* T \rtimes_\varphi S$ sending $s \mapsto (1, s)$. -/
def inr : S →* SemidirectLeft φ := ⟨⟨fun s ↦ ⟨1, s⟩, rfl⟩, fun _ _ ↦ by ext <;> simp⟩

lemma inr_def (s : S) : (inr s : SemidirectLeft φ) = ⟨1, s⟩ := (rfl)

@[simp, grind =] theorem left_inr (s : S) : (inr s : SemidirectLeft φ).left = 1 := (rfl)

@[simp, grind =] theorem right_inr (s : S) : (inr s : SemidirectLeft φ).right = s := (rfl)

/-- The canonical section `inr : S →* Monoid.SemidirectLeft φ` is injective. -/
theorem inr_injective : Function.Injective (inr : S → SemidirectLeft φ) :=
  Function.LeftInverse.injective right_inr

@[simp, grind =] theorem inr_inj {s₁ s₂ : S} :
    (inr s₁ : SemidirectLeft φ) = inr s₂ ↔ s₁ = s₂ := inr_injective.eq_iff

/-- Canonical retraction homomorphism $T \rtimes_\varphi S \to^* S$ projecting onto the right
factor. -/
def proj : SemidirectLeft φ →* S := ⟨⟨right, rfl⟩, fun _ _ ↦ rfl⟩

lemma proj_def (x : SemidirectLeft φ) : proj x = x.right := (rfl)

@[simp, grind =] theorem proj_apply (x : SemidirectLeft φ) : proj x = x.right := (rfl)

@[simp, grind =] theorem proj_comp_inl : (proj : SemidirectLeft φ →* S).comp inl = 1 := by
  ext; simp

@[simp, grind =] theorem proj_comp_inr :
    (proj : SemidirectLeft φ →* S).comp inr = MonoidHom.id S := by ext; simp

/-- The retraction projection `proj : Monoid.SemidirectLeft φ →* S` is surjective. -/
theorem proj_surjective : Function.Surjective (proj : SemidirectLeft φ → S) :=
  fun s ↦ ⟨(inr s : SemidirectLeft φ), (rfl)⟩

/-- Normal-form factorization $\mathrm{inl}(t)\,\mathrm{inr}(s) = (t, s)$ in
$T \rtimes_\varphi S$. -/
theorem inl_mul_inr (t : T) (s : S) : (inl t * inr s : SemidirectLeft φ) = ⟨t, s⟩ := by
  ext <;> simp

@[simp, grind =] theorem inl_left_mul_inr_right (x : SemidirectLeft φ) :
    inl x.left * inr x.right = x := by ext <;> simp

/-- Semiconjugation law
$\mathrm{inr}(s)\,\mathrm{inl}(t) = \mathrm{inl}(\varphi(s)(t))\,\mathrm{inr}(s)$ encoding the
endomorphism action of $S$ on $T$ inside $T \rtimes_\varphi S$. -/
theorem inr_mul_inl (s : S) (t : T) :
    (inr s * inl t : SemidirectLeft φ) = inl (φ s t) * inr s := by ext <;> simp
end Basic

section LiftAndGroupBridge
variable {T S M : Type*} [Monoid T] [Monoid S] [Monoid M] {φ : S →* Monoid.End T}

/-- Universal property of the left semidirect product of monoids: monoid homomorphisms
$f_T : T \to^* M$ and $f_S : S \to^* M$ satisfying $f_S(s)\,f_T(t) = f_T(\varphi(s)(t))\,f_S(s)$
for all $s \in S$ and $t \in T$ assemble into a monoid homomorphism
$T \rtimes_\varphi S \to^* M$ given by $(t, s) \mapsto f_T(t)\,f_S(s)$. -/
def lift (fT : T →* M) (fS : S →* M)
    (h : ∀ s t, fS s * fT t = fT (φ s t) * fS s) : SemidirectLeft φ →* M where
  toFun x := fT x.left * fS x.right
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_left, mul_right, map_mul, mul_assoc]
    rw [← mul_assoc (fT (φ a.right b.left)), ← h a.right b.left, mul_assoc]

lemma lift_def (fT : T →* M) (fS : S →* M)
    (h : ∀ s t, fS s * fT t = fT (φ s t) * fS s) (x : SemidirectLeft φ) :
    lift fT fS h x = fT x.left * fS x.right := (rfl)

@[simp, grind =] theorem lift_mk (fT : T →* M) (fS : S →* M)
    (h : ∀ s t, fS s * fT t = fT (φ s t) * fS s) (t : T) (s : S) :
    lift fT fS h ⟨t, s⟩ = fT t * fS s := (rfl)

@[simp, grind =] theorem lift_inl (fT : T →* M) (fS : S →* M)
    (h : ∀ s t, fS s * fT t = fT (φ s t) * fS s) (t : T) :
    lift fT fS h (inl t) = fT t := by simp [lift_def]

@[simp, grind =] theorem lift_comp_inl (fT : T →* M) (fS : S →* M)
    (h : ∀ s t, fS s * fT t = fT (φ s t) * fS s) :
    (lift fT fS h).comp inl = fT := by ext; simp

@[simp, grind =] theorem lift_inr (fT : T →* M) (fS : S →* M)
    (h : ∀ s t, fS s * fT t = fT (φ s t) * fS s) (s : S) :
    lift fT fS h (inr s) = fS s := by simp [lift_def]

@[simp, grind =] theorem lift_comp_inr (fT : T →* M) (fS : S →* M)
    (h : ∀ s t, fS s * fT t = fT (φ s t) * fS s) :
    (lift fT fS h).comp inr = fS := by ext; simp

/-- Two monoid homomorphisms out of $T \rtimes_\varphi S$ are equal if they agree on `inl` and
`inr`. -/
theorem hom_ext {F G : SemidirectLeft φ →* M}
    (hl : F.comp inl = G.comp inl) (hr : F.comp inr = G.comp inr) : F = G := by
  ext x; rw [← inl_left_mul_inr_right x, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl x.left) (DFunLike.congr_fun hr x.right)

/-- Uniqueness in the universal property of `Monoid.SemidirectLeft.lift`. -/
theorem lift_unique {fT : T →* M} {fS : S →* M}
    {h : ∀ s t, fS s * fT t = fT (φ s t) * fS s} {F : SemidirectLeft φ →* M}
    (hT : F.comp inl = fT) (hS : F.comp inr = fS) : F = lift fT fS h :=
  hom_ext (hT.trans (lift_comp_inl fT fS h).symm) (hS.trans (lift_comp_inr fT fS h).symm)

/-- When $N$ and $G$ are groups and $\varphi : G \to^* \mathrm{Aut}(N)$ acts by automorphisms,
`Monoid.SemidirectLeft (MulAut.toMonoidEnd.comp φ)` is canonically isomorphic to Mathlib's group
`SemidirectProduct N G φ`. -/
def mulEquivSemidirectProduct {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) :
    SemidirectLeft (MulAut.toMonoidEnd.comp φ) ≃* N ⋊[φ] G :=
  ⟨⟨fun x ↦ ⟨x.left, x.right⟩, fun y ↦ ⟨y.left, y.right⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩

@[simp, grind =] theorem mulEquivSemidirectProduct_apply {N G : Type*} [Group N] [Group G]
    (φ : G →* MulAut N) (x : SemidirectLeft (MulAut.toMonoidEnd.comp φ)) :
    mulEquivSemidirectProduct φ x = ⟨x.left, x.right⟩ := (rfl)

@[simp, grind =] theorem mulEquivSemidirectProduct_symm_apply {N G : Type*} [Group N] [Group G]
    (φ : G →* MulAut N) (y : N ⋊[φ] G) :
    (mulEquivSemidirectProduct φ).symm y = ⟨y.left, y.right⟩ := (rfl)
end LiftAndGroupBridge
end SemidirectLeft

/-! ### 3. Right Semidirect Product of Monoids (`Monoid.SemidirectRight`) and Opposite Duality -/

/-- Right semidirect product $S \ltimes_\psi T$ of monoids $S$ and $T$ with respect to a right
action $\psi : S^{\mathrm{op}} \to \mathrm{End}(T)$ by monoid endomorphisms
($t^s = \psi(\mathrm{op}\, s)(t)$), equipped with multiplication
$(s_1, t_1)(s_2, t_2) = (s_1 s_2,\, \psi(\mathrm{op}\, s_2)(t_1)\, t_2)$ and identity $(1, 1)$. -/
@[ext]
structure SemidirectRight {S T : Type*} [Monoid S] [Monoid T]
    (ψ : Sᵐᵒᵖ →* Monoid.End T) where
  /-- The acting-monoid factor in $S$. -/
  left : S
  /-- The normal-side factor in $T$. -/
  right : T
  deriving DecidableEq

namespace SemidirectRight
section Basic
variable {S T : Type*} [Monoid S] [Monoid T] {ψ : Sᵐᵒᵖ →* Monoid.End T}

/-- Monoid structure on the right semidirect product $S \ltimes_\psi T$ with multiplication
$(s_1, t_1)(s_2, t_2) = (s_1 s_2,\, \psi(\mathrm{op}\, s_2)(t_1)\, t_2)$ and identity $(1, 1)$. -/
instance instMonoid : Monoid (SemidirectRight ψ) where
  mul a b := ⟨a.left * b.left, ψ (MulOpposite.op b.left) a.right * b.right⟩
  mul_assoc a b c := SemidirectRight.ext (mul_assoc a.left b.left c.left)
    (by change ψ (MulOpposite.op c.left) (ψ (MulOpposite.op b.left) a.right * b.right) * c.right =
          ψ (MulOpposite.op (b.left * c.left)) a.right *
            (ψ (MulOpposite.op c.left) b.right * c.right)
        rw [map_mul, mul_assoc, MulOpposite.op_mul, map_mul]; rfl)
  one := ⟨1, 1⟩
  one_mul a := SemidirectRight.ext (one_mul a.left)
    (by change ψ (MulOpposite.op a.left) 1 * a.right = a.right; simp)
  mul_one a := SemidirectRight.ext (mul_one a.left)
    (by change ψ (MulOpposite.op 1) a.right * 1 = a.right; simp)

lemma mul_def (a b : SemidirectRight ψ) :
    a * b = ⟨a.left * b.left, ψ (MulOpposite.op b.left) a.right * b.right⟩ := (rfl)

@[simp, grind =] theorem mk_mul_mk (s₁ s₂ : S) (t₁ t₂ : T) :
    (⟨s₁, t₁⟩ * ⟨s₂, t₂⟩ : SemidirectRight ψ) =
      ⟨s₁ * s₂, ψ (MulOpposite.op s₂) t₁ * t₂⟩ := (rfl)

@[simp, grind =] theorem mul_left (a b : SemidirectRight ψ) :
    (a * b).left = a.left * b.left := (rfl)

@[simp, grind =] theorem mul_right (a b : SemidirectRight ψ) :
    (a * b).right = ψ (MulOpposite.op b.left) a.right * b.right := (rfl)

lemma one_def : (1 : SemidirectRight ψ) = ⟨1, 1⟩ := (rfl)

@[simp, grind =] theorem one_left : (1 : SemidirectRight ψ).left = 1 := (rfl)

@[simp, grind =] theorem one_right : (1 : SemidirectRight ψ).right = 1 := (rfl)

/-- Default element $(1, 1)$ of `Monoid.SemidirectRight ψ`. -/
instance instInhabited : Inhabited (SemidirectRight ψ) := ⟨1⟩

/-- Underlying set-theoretic bijection between `Monoid.SemidirectRight ψ` and `S × T`. -/
def equivProd : SemidirectRight ψ ≃ S × T :=
  ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply (x : SemidirectRight ψ) :
    equivProd x = (x.left, x.right) := (rfl)

@[simp, grind =] theorem equivProd_symm_apply (p : S × T) :
    (equivProd : SemidirectRight ψ ≃ S × T).symm p = ⟨p.1, p.2⟩ := (rfl)

/-- Finiteness of `Monoid.SemidirectRight ψ` when both factors are finite. -/
instance instFinite [Finite S] [Finite T] : Finite (SemidirectRight ψ) :=
  Finite.of_equiv (S × T) equivProd.symm

/-- `Fintype` structure on `Monoid.SemidirectRight ψ` transported along `equivProd`. -/
instance instFintype [Fintype S] [Fintype T] : Fintype (SemidirectRight ψ) :=
  Fintype.ofEquiv (S × T) equivProd.symm

/-- Nontriviality of `Monoid.SemidirectRight ψ` from nontriviality of $S$. -/
instance instNontrivialLeft [Nontrivial S] : Nontrivial (SemidirectRight ψ) :=
  let ⟨s₁, s₂, hne⟩ := exists_pair_ne S; ⟨⟨⟨s₁, 1⟩, ⟨s₂, 1⟩, fun h ↦ hne (congrArg left h)⟩⟩

/-- Nontriviality of `Monoid.SemidirectRight ψ` from nontriviality of $T$. -/
instance instNontrivialRight [Nontrivial T] : Nontrivial (SemidirectRight ψ) :=
  let ⟨t₁, t₂, hne⟩ := exists_pair_ne T; ⟨⟨⟨1, t₁⟩, ⟨1, t₂⟩, fun h ↦ hne (congrArg right h)⟩⟩

/-- When the right action is trivial ($\psi = 1$), `Monoid.SemidirectRight 1` is canonically
isomorphic to the direct product monoid $S \times T$. -/
def mulEquivProd : SemidirectRight (1 : Sᵐᵒᵖ →* Monoid.End T) ≃* S × T :=
  { equivProd with map_mul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem mulEquivProd_apply
    (x : SemidirectRight (1 : Sᵐᵒᵖ →* Monoid.End T)) :
    mulEquivProd x = (x.left, x.right) := (rfl)

@[simp, grind =] theorem mulEquivProd_symm_apply (p : S × T) :
    (mulEquivProd : SemidirectRight (1 : Sᵐᵒᵖ →* Monoid.End T) ≃* S × T).symm p =
      ⟨p.1, p.2⟩ := (rfl)

/-- Canonical left section $S \to^* S \ltimes_\psi T$ sending $s \mapsto (s, 1)$. -/
def inl : S →* SemidirectRight ψ := ⟨⟨fun s ↦ ⟨s, 1⟩, rfl⟩, fun _ _ ↦ by ext <;> simp⟩

lemma inl_def (s : S) : (inl s : SemidirectRight ψ) = ⟨s, 1⟩ := (rfl)

@[simp, grind =] theorem left_inl (s : S) : (inl s : SemidirectRight ψ).left = s := (rfl)

@[simp, grind =] theorem right_inl (s : S) : (inl s : SemidirectRight ψ).right = 1 := (rfl)

/-- The canonical section `inl : S →* Monoid.SemidirectRight ψ` is injective. -/
theorem inl_injective : Function.Injective (inl : S → SemidirectRight ψ) :=
  Function.LeftInverse.injective left_inl

@[simp, grind =] theorem inl_inj {s₁ s₂ : S} :
    (inl s₁ : SemidirectRight ψ) = inl s₂ ↔ s₁ = s₂ := inl_injective.eq_iff

/-- Canonical right inclusion $T \to^* S \ltimes_\psi T$ sending $t \mapsto (1, t)$. -/
def inr : T →* SemidirectRight ψ := ⟨⟨fun t ↦ ⟨1, t⟩, rfl⟩, fun _ _ ↦ by ext <;> simp⟩

lemma inr_def (t : T) : (inr t : SemidirectRight ψ) = ⟨1, t⟩ := (rfl)

@[simp, grind =] theorem left_inr (t : T) : (inr t : SemidirectRight ψ).left = 1 := (rfl)

@[simp, grind =] theorem right_inr (t : T) : (inr t : SemidirectRight ψ).right = t := (rfl)

/-- The canonical inclusion `inr : T →* Monoid.SemidirectRight ψ` is injective. -/
theorem inr_injective : Function.Injective (inr : T → SemidirectRight ψ) :=
  Function.LeftInverse.injective right_inr

@[simp, grind =] theorem inr_inj {t₁ t₂ : T} :
    (inr t₁ : SemidirectRight ψ) = inr t₂ ↔ t₁ = t₂ := inr_injective.eq_iff

/-- Canonical retraction homomorphism $S \ltimes_\psi T \to^* S$ projecting onto the left
factor. -/
def proj : SemidirectRight ψ →* S := ⟨⟨left, rfl⟩, fun _ _ ↦ rfl⟩

lemma proj_def (x : SemidirectRight ψ) : proj x = x.left := (rfl)

@[simp, grind =] theorem proj_apply (x : SemidirectRight ψ) : proj x = x.left := (rfl)

@[simp, grind =] theorem proj_comp_inl :
    (proj : SemidirectRight ψ →* S).comp inl = MonoidHom.id S := by ext; simp

@[simp, grind =] theorem proj_comp_inr :
    (proj : SemidirectRight ψ →* S).comp inr = 1 := by ext; simp

/-- The retraction projection `proj : Monoid.SemidirectRight ψ →* S` is surjective. -/
theorem proj_surjective : Function.Surjective (proj : SemidirectRight ψ → S) :=
  fun s ↦ ⟨(inl s : SemidirectRight ψ), (rfl)⟩

/-- Normal-form factorization $\mathrm{inl}(s)\,\mathrm{inr}(t) = (s, t)$ in
$S \ltimes_\psi T$. -/
theorem inl_mul_inr (s : S) (t : T) : (inl s * inr t : SemidirectRight ψ) = ⟨s, t⟩ := by
  ext <;> simp

@[simp, grind =] theorem inl_left_mul_inr_right (x : SemidirectRight ψ) :
    inl x.left * inr x.right = x := by ext <;> simp

/-- Right-action commutation law
$\mathrm{inr}(t)\,\mathrm{inl}(s) = \mathrm{inl}(s)\,\mathrm{inr}(\psi(\mathrm{op}\, s)(t))$ in
$S \ltimes_\psi T$. -/
theorem inr_mul_inl (t : T) (s : S) :
    (inr t * inl s : SemidirectRight ψ) = inl s * inr (ψ (MulOpposite.op s) t) := by
  ext <;> simp
end Basic

section LiftAndOpDuality
variable {S T M : Type*} [Monoid S] [Monoid T] [Monoid M] {ψ : Sᵐᵒᵖ →* Monoid.End T}

/-- Universal property of the right semidirect product of monoids: monoid homomorphisms
$f_S : S \to^* M$ and $f_T : T \to^* M$ satisfying
$f_T(t)\,f_S(s) = f_S(s)\,f_T(\psi(\mathrm{op}\, s)(t))$ for all $s \in S$ and $t \in T$ assemble
into a monoid homomorphism $S \ltimes_\psi T \to^* M$ given by $(s, t) \mapsto f_S(s)\,f_T(t)$. -/
def lift (fS : S →* M) (fT : T →* M)
    (h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t)) :
    SemidirectRight ψ →* M where
  toFun x := fS x.left * fT x.right
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_left, mul_right, map_mul, mul_assoc]
    rw [← mul_assoc (fS b.left), ← h b.left a.right, mul_assoc]

lemma lift_def (fS : S →* M) (fT : T →* M)
    (h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t))
    (x : SemidirectRight ψ) :
    lift fS fT h x = fS x.left * fT x.right := (rfl)

@[simp, grind =] theorem lift_mk (fS : S →* M) (fT : T →* M)
    (h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t)) (s : S) (t : T) :
    lift fS fT h ⟨s, t⟩ = fS s * fT t := (rfl)

@[simp, grind =] theorem lift_inl (fS : S →* M) (fT : T →* M)
    (h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t)) (s : S) :
    lift fS fT h (inl s) = fS s := by simp [lift_def]

@[simp, grind =] theorem lift_comp_inl (fS : S →* M) (fT : T →* M)
    (h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t)) :
    (lift fS fT h).comp inl = fS := by ext; simp

@[simp, grind =] theorem lift_inr (fS : S →* M) (fT : T →* M)
    (h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t)) (t : T) :
    lift fS fT h (inr t) = fT t := by simp [lift_def]

@[simp, grind =] theorem lift_comp_inr (fS : S →* M) (fT : T →* M)
    (h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t)) :
    (lift fS fT h).comp inr = fT := by ext; simp

/-- Two monoid homomorphisms out of $S \ltimes_\psi T$ are equal if they agree on `inl` and
`inr`. -/
theorem hom_ext {F G : SemidirectRight ψ →* M}
    (hl : F.comp inl = G.comp inl) (hr : F.comp inr = G.comp inr) : F = G := by
  ext x; rw [← inl_left_mul_inr_right x, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl x.left) (DFunLike.congr_fun hr x.right)

/-- Uniqueness in the universal property of `Monoid.SemidirectRight.lift`. -/
theorem lift_unique {fS : S →* M} {fT : T →* M}
    {h : ∀ s t, fT t * fS s = fS s * fT (ψ (MulOpposite.op s) t)}
    {F : SemidirectRight ψ →* M} (hS : F.comp inl = fS) (hT : F.comp inr = fT) :
    F = lift fS fT h :=
  hom_ext (hS.trans (lift_comp_inl fS fT h).symm) (hT.trans (lift_comp_inr fS fT h).symm)

/-- Canonical opposite-duality multiplicative isomorphism
$S \ltimes_\psi T \simeq^*
(T^{\mathrm{op}} \rtimes_{\psi^{\mathrm{op}}} S^{\mathrm{op}})^{\mathrm{op}}$
sending $(s, t) \mapsto \mathrm{op}(\mathrm{op}(t), \mathrm{op}(s))$. -/
def mulEquivOpLeft : SemidirectRight ψ ≃* (SemidirectLeft ψ.opAction)ᵐᵒᵖ :=
  ⟨⟨fun x ↦ MulOpposite.op ⟨MulOpposite.op x.right, MulOpposite.op x.left⟩,
    fun y ↦ ⟨y.unop.right.unop, y.unop.left.unop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

lemma mulEquivOpLeft_def (x : SemidirectRight ψ) :
    mulEquivOpLeft x = MulOpposite.op ⟨MulOpposite.op x.right, MulOpposite.op x.left⟩ := (rfl)

@[simp, grind =] theorem mulEquivOpLeft_apply (x : SemidirectRight ψ) :
    mulEquivOpLeft x = MulOpposite.op ⟨MulOpposite.op x.right, MulOpposite.op x.left⟩ := (rfl)

@[simp, grind =] theorem mulEquivOpLeft_symm_apply (y : (SemidirectLeft ψ.opAction)ᵐᵒᵖ) :
    (mulEquivOpLeft : SemidirectRight ψ ≃* (SemidirectLeft ψ.opAction)ᵐᵒᵖ).symm y =
      ⟨y.unop.right.unop, y.unop.left.unop⟩ := (rfl)

/-- `mulEquivOpLeft` sends the left section `inl s` to `op (SemidirectLeft.inr (op s))`. -/
theorem mulEquivOpLeft_inl (s : S) :
    mulEquivOpLeft (inl s : SemidirectRight ψ) =
      MulOpposite.op (SemidirectLeft.inr (MulOpposite.op s)) := (rfl)

/-- `mulEquivOpLeft` sends the right inclusion `inr t` to `op (SemidirectLeft.inl (op t))`. -/
theorem mulEquivOpLeft_inr (t : T) :
    mulEquivOpLeft (inr t : SemidirectRight ψ) =
      MulOpposite.op (SemidirectLeft.inl (MulOpposite.op t)) := (rfl)
end LiftAndOpDuality
end SemidirectRight

end Monoid

/-! ### 4. Klawe's Combinatorial Strong-Følner Obstruction in Right-Cancellative Semigroups -/

namespace Semigroup
section Klawe
variable {S : Type*} [Semigroup S] [IsRightCancelMul S] [DecidableEq S]

private lemma card_image_sdiff_add_card {α : Type*} [DecidableEq α] (f : α → α) (A : Finset α) :
    (A.image f \ A).card + A.card = (A \ A.image f).card + (A.image f).card := by
  have h1 := Finset.card_sdiff_add_card_inter (A.image f) A
  have h2 := Finset.card_sdiff_add_card_inter A (A.image f)
  rw [Finset.inter_comm] at h1
  omega

private lemma card_add_card_image_le {α β : Type*} [DecidableEq β]
    (f : α → β) {X A : Finset α} (hXA : X ⊆ A) :
    X.card + (A.image f).card ≤ (X.image f).card + A.card := by
  classical
  have himg : A.image f = X.image f ∪ (A \ X).image f := by
    rw [← Finset.image_union, Finset.union_sdiff_of_subset hXA]
  have hcard : (A.image f).card ≤ (X.image f).card + ((A \ X).image f).card :=
    himg ▸ Finset.card_union_le (X.image f) ((A \ X).image f)
  have hrem : ((A \ X).image f).card ≤ (A \ X).card := Finset.card_image_le
  have hpart : (A \ X).card + X.card = A.card := Finset.card_sdiff_add_card_eq_card hXA
  omega

private lemma exists_subset_card_eq_card_image {α β : Type*} [DecidableEq β]
    (f : α → β) (X : Finset α) :
    ∃ X' ⊆ X, X'.card = (X.image f).card ∧ Set.InjOn f X' := by
  classical
  let g : {y // y ∈ X.image f} → α := fun y ↦ (Finset.mem_image.mp y.property).choose
  let X' : Finset α := (X.image f).attach.image g
  have hsub : X' ⊆ X := fun a ha ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_image.mp y.property).choose_spec.1
  have himg : X'.image f = X.image f := Finset.Subset.antisymm (Finset.image_subset_image hsub)
    fun z hz ↦ Finset.mem_image.mpr ⟨g ⟨z, hz⟩,
      Finset.mem_image_of_mem g (Finset.mem_attach _ ⟨z, hz⟩),
      (Finset.mem_image.mp hz).choose_spec.2⟩
  have hcard : X'.card = (X.image f).card := le_antisymm
    (Finset.card_image_le.trans_eq Finset.card_attach)
    (himg ▸ Finset.card_image_le)
  exact ⟨X', hsub, hcard, Finset.card_image_iff.mp ((congrArg Finset.card himg).trans hcard.symm)⟩

private lemma card_filter_notMem_le {α : Type*} [DecidableEq α] {f : α → α} {X A : Finset α}
    (hXA : X ⊆ A) (hf : Set.InjOn f X) :
    (X.filter (fun x ↦ f x ∉ A)).card ≤ (A.image f \ A).card := by
  rw [← Finset.card_image_of_injOn (hf.mono (Finset.filter_subset _ X))]
  refine Finset.card_le_card fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hxX, hfxA⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f (hXA hxX), hfxA⟩

private lemma card_le_two_mul_sdiff_of_injOn {r s t : S} (hst : s ≠ t) (hr : r * s = r * t)
    {B A : Finset S} (hsB : Set.InjOn (s * ·) B) (hB : ∀ x ∈ B, s * x ∈ A ∧ t * x ∈ A) :
    B.card ≤ 2 * (A \ A.image (r * ·)).card := by
  set SB := B.image (s * ·)
  set Br := A.image (r * ·)
  have hSB_card : SB.card = B.card := Finset.card_image_of_injOn hsB
  have hSBA : SB ⊆ A := fun y hy ↦ by
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
    exact (hB x hxB).1
  have hSB_sum : SB.card = ∑ w ∈ Br, {z ∈ SB | r * z = w}.card :=
    Finset.card_eq_sum_card_fiberwise fun z hz ↦ Finset.mem_image_of_mem (r * ·) (hSBA hz)
  have hA_sum : A.card = ∑ w ∈ Br, {z ∈ A | r * z = w}.card :=
    Finset.card_eq_sum_card_fiberwise fun z hz ↦ Finset.mem_image_of_mem (r * ·) hz
  have hBr_two : 2 * Br.card = ∑ _w ∈ Br, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_le : SB.card + 2 * Br.card ≤ 2 * A.card := by
    rw [hSB_sum, hBr_two, ← Finset.sum_add_distrib, two_mul A.card, hA_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hsub_fib : {z ∈ SB | r * z = w} ⊆ {z ∈ A | r * z = w} :=
      Finset.filter_subset_filter _ hSBA
    have hle_fib : {z ∈ SB | r * z = w}.card ≤ {z ∈ A | r * z = w}.card :=
      Finset.card_le_card hsub_fib
    obtain ⟨z₀, hz₀A, rfl⟩ := Finset.mem_image.mp hw
    have hpos_fib : 0 < {z ∈ A | r * z = r * z₀}.card :=
      Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz₀A, rfl⟩⟩
    by_cases hk1 : {z ∈ SB | r * z = r * z₀}.card = 1
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < {z ∈ SB | r * z = r * z₀}.card)
      obtain ⟨hzSB, hrz⟩ := Finset.mem_filter.mp hz
      obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hzSB
      have htwo : 1 < {z ∈ A | r * z = r * z₀}.card :=
        Finset.one_lt_card.mpr ⟨s * x, Finset.mem_filter.mpr ⟨(hB x hxB).1, hrz⟩,
          t * x, Finset.mem_filter.mpr ⟨(hB x hxB).2, by rw [← mul_assoc, ← hr, mul_assoc, hrz]⟩,
          fun heq ↦ hst (mul_right_cancel heq)⟩
      omega
    · omega
  have hAr : A.card ≤ Br.card + (A \ Br).card := by
    have h := Finset.card_sdiff_add_card_inter A Br
    have hle : (A ∩ Br).card ≤ Br.card := Finset.card_le_card Finset.inter_subset_right
    omega
  omega

/-- Klawe's sharp $(2, 1, 1)$ finite-set inequality in a right-cancellative semigroup: if
$s \ne t$ and $r s = r t$, then for every finite subset $A \subseteq S$,
$|A| \le 2 |A \setminus r A| + |A \setminus s A| + |A \setminus t A|$. -/
theorem klawe_card_le_two_one_one {r s t : S} (hst : s ≠ t) (hr : r * s = r * t) (A : Finset S) :
    A.card ≤ 2 * (A \ A.image (r * ·)).card + (A \ A.image (s * ·)).card +
      (A \ A.image (t * ·)).card := by
  obtain ⟨A₀, hA₀A, hA₀_card, hs₀⟩ := exists_subset_card_eq_card_image (s * ·) A
  obtain ⟨A₁, hA₁A₀, hA₁_card, ht₁⟩ := exists_subset_card_eq_card_image (t * ·) A₀
  have hA₁A : A₁ ⊆ A := hA₁A₀.trans hA₀A
  have hs₁ : Set.InjOn (s * ·) A₁ := hs₀.mono hA₁A₀
  set B := A₁.filter (fun x ↦ s * x ∈ A ∧ t * x ∈ A)
  have hB_part : (A₁ \ B).card + B.card = A₁.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A₁)
  have hA₁_sdiff_sub : A₁ \ B ⊆
      A₁.filter (fun x ↦ s * x ∉ A) ∪ A₁.filter (fun x ↦ t * x ∉ A) := fun x hx ↦ by
    obtain ⟨hxA₁, hxB⟩ := Finset.mem_sdiff.mp hx
    by_cases hsx : s * x ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA₁, fun htx ↦
        hxB (Finset.mem_filter.mpr ⟨hxA₁, hsx, htx⟩)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA₁, hsx⟩)
  have hA₁_sdiff_le : (A₁ \ B).card ≤
      (A.image (s * ·) \ A).card + (A.image (t * ·) \ A).card :=
    (Finset.card_le_card hA₁_sdiff_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (card_filter_notMem_le hA₁A hs₁) (card_filter_notMem_le hA₁A ht₁)))
  have hdrop := card_add_card_image_le (t * ·) hA₀A
  have hs_id := card_image_sdiff_add_card (s * ·) A
  have ht_id := card_image_sdiff_add_card (t * ·) A
  have hB_le : B.card ≤ 2 * (A \ A.image (r * ·)).card :=
    card_le_two_mul_sdiff_of_injOn hst hr (hs₁.mono (Finset.filter_subset _ A₁))
      fun _ hx ↦ (Finset.mem_filter.mp hx).2
  omega

/-- Klawe's $(2, 1, 2)$ finite-set inequality in a right-cancellative semigroup: if $s \ne t$ and
$r s = r t$, then for every finite subset $A \subseteq S$,
$|A| \le 2 |A \setminus r A| + |A \setminus s A| + 2 |A \setminus t A|$. -/
theorem klawe_card_le_asymm {r s t : S} (hst : s ≠ t) (hr : r * s = r * t) (A : Finset S) :
    A.card ≤ 2 * (A \ A.image (r * ·)).card + (A \ A.image (s * ·)).card +
      2 * (A \ A.image (t * ·)).card := by
  have h := klawe_card_le_two_one_one hst hr A; omega

/-- Klawe's symmetric $(2, 2, 2)$ finite-set inequality in a right-cancellative semigroup: if
$s \ne t$ and $r s = r t$, then for every finite subset $A \subseteq S$,
$|A| \le 2 |A \setminus r A| + 2 |A \setminus s A| + 2 |A \setminus t A|$. -/
theorem klawe_card_le {r s t : S} (hst : s ≠ t) (hr : r * s = r * t) (A : Finset S) :
    A.card ≤ 2 * (A \ A.image (r * ·)).card + 2 * (A \ A.image (s * ·)).card +
      2 * (A \ A.image (t * ·)).card := by
  have h := klawe_card_le_two_one_one hst hr A; omega

/-- Klawe's sharp $(3, 1)$ finite-set inequality in a right-cancellative semigroup: if
$s_1 \ne s_2$ and $s_1 s_1 = s_1 s_2$, then for every finite subset $A \subseteq S$,
$|A| \le 3 |A \setminus s_1 A| + |A \setminus s_2 A|$. -/
theorem klawe_card_le_three_add_one {s₁ s₂ : S} (hne : s₁ ≠ s₂) (heq : s₁ * s₁ = s₁ * s₂)
    (A : Finset S) :
    A.card ≤ 3 * (A \ A.image (s₁ * ·)).card + (A \ A.image (s₂ * ·)).card := by
  have h := klawe_card_le_two_one_one hne heq A; omega

/-- Klawe's $(3, 2)$ finite-set inequality in a right-cancellative semigroup: if $s_1 \ne s_2$ and
$s_1 s_1 = s_1 s_2$, then for every finite subset $A \subseteq S$,
$|A| \le 3 |A \setminus s_1 A| + 2 |A \setminus s_2 A|$. -/
theorem klawe_card_le_three_add_two {s₁ s₂ : S} (hne : s₁ ≠ s₂) (heq : s₁ * s₁ = s₁ * s₂)
    (A : Finset S) :
    A.card ≤ 3 * (A \ A.image (s₁ * ·)).card + 2 * (A \ A.image (s₂ * ·)).card := by
  have h := klawe_card_le_three_add_one hne heq A; omega

/-- Klawe's $1/4$ strong-Følner obstruction in a right-cancellative semigroup: if $s_1 \ne s_2$
and $s_1 s_1 = s_1 s_2$, then for every finite subset $A \subseteq S$, either
$|A| / 4 \le |A \setminus s_1 A|$ or $|A| / 4 \le |A \setminus s_2 A|$. -/
theorem klawe_div_four_le_or {s₁ s₂ : S} (hne : s₁ ≠ s₂) (heq : s₁ * s₁ = s₁ * s₂)
    (A : Finset S) :
    (A.card : ℝ) / 4 ≤ ((A \ A.image (s₁ * ·)).card : ℝ) ∨
      (A.card : ℝ) / 4 ≤ ((A \ A.image (s₂ * ·)).card : ℝ) := by
  have hreal : (A.card : ℝ) ≤
      3 * ((A \ A.image (s₁ * ·)).card : ℝ) + ((A \ A.image (s₂ * ·)).card : ℝ) := by
    exact_mod_cast klawe_card_le_three_add_one hne heq A
  by_contra! hlt; linarith [hlt.1, hlt.2]

/-- Klawe's $1/5$ strong-Følner obstruction in a right-cancellative semigroup: if $s_1 \ne s_2$
and $s_1 s_1 = s_1 s_2$, then for every finite subset $A \subseteq S$, either
$|A| / 5 \le |A \setminus s_1 A|$ or $|A| / 5 \le |A \setminus s_2 A|$. -/
theorem klawe_div_five_le_or {s₁ s₂ : S} (hne : s₁ ≠ s₂) (heq : s₁ * s₁ = s₁ * s₂)
    (A : Finset S) :
    (A.card : ℝ) / 5 ≤ ((A \ A.image (s₁ * ·)).card : ℝ) ∨
      (A.card : ℝ) / 5 ≤ ((A \ A.image (s₂ * ·)).card : ℝ) :=
  (klawe_div_four_le_or hne heq A).imp
    (fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) A.card])
    (fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) A.card])

/-- Symmetric-difference form of Klawe's $1/5$ obstruction: if $s_1 \ne s_2$ and
$s_1 s_1 = s_1 s_2$ in a right-cancellative semigroup $S$, then for every finite subset
$A \subseteq S$, either $|A| / 5 \le |s_1 A \triangle A|$ or $|A| / 5 \le |s_2 A \triangle A|$. -/
theorem klawe_div_five_le_symmDiff_or {s₁ s₂ : S} (hne : s₁ ≠ s₂) (heq : s₁ * s₁ = s₁ * s₂)
    (A : Finset S) :
    (A.card : ℝ) / 5 ≤ ((symmDiff (A.image (s₁ * ·)) A).card : ℝ) ∨
      (A.card : ℝ) / 5 ≤ ((symmDiff (A.image (s₂ * ·)) A).card : ℝ) := by
  have hsub : ∀ B : Finset S, A \ B ⊆ symmDiff B A := fun B _ hx ↦
    Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx))
  exact (klawe_div_five_le_or hne heq A).imp
    (fun h ↦ h.trans (Nat.cast_le.mpr (Finset.card_le_card (hsub _))))
    (fun h ↦ h.trans (Nat.cast_le.mpr (Finset.card_le_card (hsub _))))

end Klawe

/-! ### 5. Domain-Authentic Witnesses and Hypothesis Sharpness -/

section Witnesses

private def fstProjEnd (M : Type*) [Monoid M] : Monoid.End (M × M) where
  toFun p := (p.1, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (mul_one 1).symm

/-- Non-abelian left and right monoid semidirect products on `Multiplicative (ZMod 2) ×
Multiplicative (ZMod 2)` acted upon by `Multiplicative ℕ` via a genuinely non-invertible
(non-bijective) monoid endomorphism, together with verification of `mulEquivOpLeft`. -/
theorem exists_nontrivial_monoidSemidirect_nonBijective :
    ∃ (S T : Type) (_ : Monoid S) (_ : Monoid T)
      (φ : S →* Monoid.End T) (ψ : Sᵐᵒᵖ →* Monoid.End T),
      Nontrivial (Monoid.SemidirectLeft φ) ∧ Nontrivial (Monoid.SemidirectRight ψ) ∧
      (∃ s : S, ¬ Function.Bijective (φ s)) ∧
      (∃ s : S, ¬ Function.Bijective (ψ (MulOpposite.op s))) ∧
      (∃ a b : Monoid.SemidirectLeft φ, a * b ≠ b * a) ∧
      (∃ a b : Monoid.SemidirectRight ψ, a * b ≠ b * a) ∧
      Nonempty (Monoid.SemidirectRight ψ ≃* (Monoid.SemidirectLeft ψ.opAction)ᵐᵒᵖ) := by
  let M := Multiplicative (ZMod 2)
  let T := M × M
  let S := Multiplicative ℕ
  let e : Monoid.End T := fstProjEnd M
  have he_idem : e * e = e := by ext ⟨_, _⟩ <;> rfl
  let φ : S →* Monoid.End T :=
    { toFun s := if Multiplicative.toAdd s = 0 then 1 else e
      map_one' := rfl
      map_mul' s₁ s₂ := by
        change (if Multiplicative.toAdd s₁ + Multiplicative.toAdd s₂ = 0 then 1 else e) =
          (if Multiplicative.toAdd s₁ = 0 then 1 else e) *
            (if Multiplicative.toAdd s₂ = 0 then 1 else e)
        by_cases h1 : Multiplicative.toAdd s₁ = 0 <;> by_cases h2 : Multiplicative.toAdd s₂ = 0
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2, he_idem] }
  let unopHom : Sᵐᵒᵖ →* S :=
    { toFun x := x.unop, map_one' := rfl, map_mul' x y := mul_comm y.unop x.unop }
  let ψ : Sᵐᵒᵖ →* Monoid.End T := φ.comp unopHom
  let g : M := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1 : g ≠ 1 := fun h ↦ by
    have h0 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
    revert h0; decide
  let s1 : S := Multiplicative.ofAdd 1
  have hnot_surj : ¬ Function.Bijective (φ s1) := by
    rintro ⟨_, hsurj⟩
    obtain ⟨⟨_, _⟩, hxy⟩ := hsurj (1, g)
    exact hg1 (congrArg Prod.snd hxy).symm
  refine ⟨S, T, inferInstance, inferInstance, φ, ψ, inferInstance, inferInstance,
    ⟨s1, hnot_surj⟩, ⟨s1, hnot_surj⟩, ?_, ?_, ⟨Monoid.SemidirectRight.mulEquivOpLeft⟩⟩
  · refine ⟨Monoid.SemidirectLeft.inr s1, Monoid.SemidirectLeft.inl (1, g), fun hcomm ↦ ?_⟩
    have hl := congrArg (fun z : Monoid.SemidirectLeft φ ↦ z.left.2) hcomm
    simp only [Monoid.SemidirectLeft.mul_left, Monoid.SemidirectLeft.left_inr,
      Monoid.SemidirectLeft.right_inr, Monoid.SemidirectLeft.left_inl,
      Monoid.SemidirectLeft.right_inl, one_mul, map_one, mul_one] at hl
    exact hg1 hl.symm
  · refine ⟨Monoid.SemidirectRight.inr (1, g), Monoid.SemidirectRight.inl s1, fun hcomm ↦ ?_⟩
    have hr := congrArg (fun z : Monoid.SemidirectRight ψ ↦ z.right.2) hcomm
    simp only [Monoid.SemidirectRight.mul_right, Monoid.SemidirectRight.left_inl,
      Monoid.SemidirectRight.right_inr, Monoid.SemidirectRight.right_inl,
      Monoid.SemidirectRight.left_inr, mul_one, MulOpposite.op_one, map_one, one_mul] at hr
    exact hg1 hr.symm

private structure BoolLeftZero where val : Bool deriving DecidableEq

private instance instSemigroupBoolLeftZero : Semigroup BoolLeftZero where
  mul x _ := x
  mul_assoc _ _ _ := rfl

private instance instIsRightCancelMulBoolLeftZero : IsRightCancelMul BoolLeftZero where
  mul_right_cancel _ _ _ h := h

/-- Finite non-unital right-cancellative witness for Klawe's inequality on the two-element
left-zero semigroup: right cancellability holds while left cancellability fails, and Klawe's
$(3, 1)$ and $(3, 2)$ bounds hold non-vacuously on the full two-element subset. -/
theorem exists_finite_rightCancel_klawe_witness :
    ∃ (S : Type) (_ : Semigroup S) (_ : IsRightCancelMul S) (_ : DecidableEq S)
      (s₁ s₂ : S) (A : Finset S),
      Finite S ∧ ¬ IsLeftCancelMul S ∧ A.Nonempty ∧ s₁ ≠ s₂ ∧ s₁ * s₁ = s₁ * s₂ ∧
      A.card ≤ 3 * (A \ A.image (s₁ * ·)).card + 2 * (A \ A.image (s₂ * ·)).card := by
  let s₁ : BoolLeftZero := ⟨true⟩
  let s₂ : BoolLeftZero := ⟨false⟩
  let A : Finset BoolLeftZero := {s₁, s₂}
  have hfin : Finite BoolLeftZero :=
    Finite.of_equiv Bool ⟨fun b ↦ ⟨b⟩, BoolLeftZero.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  have hne : s₁ ≠ s₂ := fun h ↦ Bool.noConfusion (congrArg BoolLeftZero.val h)
  have hnotL : ¬ IsLeftCancelMul BoolLeftZero := fun hL ↦
    hne (@IsLeftCancelMul.mul_left_cancel _ _ hL s₁ s₁ s₂ rfl)
  exact ⟨BoolLeftZero, inferInstance, inferInstance, inferInstance, s₁, s₂, A,
    hfin, hnotL, ⟨s₁, by simp [A]⟩, hne, rfl, klawe_card_le_three_add_two hne rfl A⟩

private def injEndSubmonoid : Submonoid (Function.End ℕ) where
  carrier := {f | Function.Injective f}
  one_mem' := Function.injective_id
  mul_mem' hf hg := hf.comp hg

private instance instLeftCancelMonoidInjEndSubmonoid : LeftCancelMonoid injEndSubmonoid where
  mul_left_cancel a _ _ h :=
    Subtype.ext (funext fun n ↦ a.prop (congrFun (congrArg Subtype.val h) n))

/-- Infinite non-commutative right-cancellative monoid witness for Klawe's inequality modeled on
the opposite monoid of injective maps $\mathbb{N} \to \mathbb{N}$ with simplicial coface
generators $\delta_0(n) = n + 1$ and $\delta_1(0) = 0$, $\delta_1(n + 1) = n + 2$, satisfying
$s_1 \ne s_2$, $s_1^2 = s_1 s_2$, right cancellability, and failure of left cancellability. -/
theorem exists_infinite_monoid_rightCancel_klawe_witness :
    ∃ (S : Type) (_ : Monoid S) (_ : IsRightCancelMul S) (s₁ s₂ : S),
      Infinite S ∧ ¬ IsLeftCancelMul S ∧ s₁ ≠ s₂ ∧ s₁ * s₁ = s₁ * s₂ ∧
      ∀ [DecidableEq S] (A : Finset S),
        (A.card : ℝ) / 5 ≤ ((A \ A.image (s₁ * ·)).card : ℝ) ∨
          (A.card : ℝ) / 5 ≤ ((A \ A.image (s₂ * ·)).card : ℝ) := by
  let d0 : injEndSubmonoid := ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.succ.inj h⟩
  let d1 : injEndSubmonoid :=
    ⟨fun n ↦ if n = 0 then 0 else n + 1, fun a b hab ↦ by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all⟩
  have hd_ne : d0 ≠ d1 := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; simp [d0, d1] at h0
  have hd_rel : d1 * d0 = d0 * d0 := Subtype.ext (funext fun n ↦ by
    change (if n + 1 = 0 then 0 else (n + 1) + 1) = (n + 1) + 1; simp)
  let s₁ : injEndSubmonoidᵐᵒᵖ := MulOpposite.op d0
  let s₂ : injEndSubmonoidᵐᵒᵖ := MulOpposite.op d1
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hd_ne (MulOpposite.op_injective h)
  have hs_rel : s₁ * s₁ = s₁ * s₂ := by
    change MulOpposite.op (d0 * d0) = MulOpposite.op (d1 * d0); rw [hd_rel]
  have hinf : Infinite injEndSubmonoidᵐᵒᵖ :=
    Infinite.of_injective
      (fun k : ℕ ↦ MulOpposite.op (⟨fun n ↦ n + k, fun _ _ h ↦ Nat.add_right_cancel h⟩ :
        injEndSubmonoid))
      fun _ _ hij ↦ by
        simpa using congrFun (congrArg Subtype.val (MulOpposite.op_injective hij)) 0
  have hnotL : ¬ IsLeftCancelMul injEndSubmonoidᵐᵒᵖ := fun hL ↦
    hs_ne (@IsLeftCancelMul.mul_left_cancel _ _ hL s₁ s₁ s₂ hs_rel)
  exact ⟨injEndSubmonoidᵐᵒᵖ, inferInstance, inferInstance, s₁, s₂,
    hinf, hnotL, hs_ne, hs_rel, fun A ↦ klawe_div_five_le_or hs_ne hs_rel A⟩

/-- Sharpness of the right-cancellability hypothesis `[IsRightCancelMul S]` in Klawe's inequality:
on the multiplicative monoid `ZMod 2`, the elements $s_1 = 0$ and $s_2 = 1$ satisfy $s_1 \ne s_2$
and $s_1^2 = s_1 s_2$, yet for $A = \{0\}$ both $A \setminus s_1 A$ and $A \setminus s_2 A$ are
empty while $|A| = 1$. -/
theorem exists_not_klawe_without_isRightCancelMul :
    ∃ (s₁ s₂ : ZMod 2) (A : Finset (ZMod 2)),
      s₁ ≠ s₂ ∧ s₁ * s₁ = s₁ * s₂ ∧ A.Nonempty ∧
      ¬ (A.card ≤ 3 * (A \ A.image (s₁ * ·)).card + 2 * (A \ A.image (s₂ * ·)).card) :=
  ⟨0, 1, {0}, by decide, by decide, ⟨0, by simp⟩, by decide⟩

end Witnesses
end Semigroup
