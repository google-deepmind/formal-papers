module

public import Mathlib.Algebra.Star.Module
public import Mathlib.RingTheory.OreLocalization.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Regular.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Quasicommuting Elements and Self-Adjoint Ore Localizations

This module develops the theory of quasicommuting elements and left Ore sets of powers in
associative semirings, together with self-adjoint multiplicative submonoids and the induced
$*$-semiring and $*$-module structures on left Ore localizations $A[S^{-1}]$:

1. **Quasicommuting elements and left Ore sets of powers**:
   - `OreLocalization.IsQuasicommutingVia`: elements $s \in A$ satisfying $s a = \alpha(a) s$ for
     all $a \in A$, iterated quasicommutation $s^n a = \alpha^{[n]}(a) s^n$
     (`OreLocalization.IsQuasicommutingVia.pow_mul`), product closure
     (`OreLocalization.IsQuasicommutingVia.mul`), and two-sided regularity from left cancellativity
     under ring automorphisms (`OreLocalization.IsQuasicommutingVia.isRegular_of_isLeftRegular`).
   - `OreLocalization.oreSetPowersOfQuasicommuting`: the left Ore set structure on
     $S_s = \{s^n \mid n \in \mathbb{N}\}$ for right-regular quasicommuting $s$, and injectivity of
     `OreLocalization.numeratorRingHom` when $s$ is two-sided regular
     (`OreLocalization.numeratorRingHom_injective_of_quasicommuting`).
2. **Self-adjoint submonoids and $*$-localization**:
   - `OreLocalization.IsSelfAdjointSubmonoid`: multiplicative submonoids $S \subseteq A$ whose
     elements satisfy $s^* = s$, commutativity (`OreLocalization.IsSelfAdjointSubmonoid.mul_comm`),
     and closure of powers (`OreLocalization.IsSelfAdjointSubmonoid.powers`).
   - `OreLocalization.starOfSelfAdjoint`: the unique $*$-involution on $A[S^{-1}]$ extending that
     of $A$ via $(a /_{\mathrm{o}} s)^* = (a^* /_{\mathrm{o}} 1)(1 /_{\mathrm{o}} s)$, the induced
     `StarRing` structure `OreLocalization.instStarRingOfSelfAdjoint`, uniqueness
     (`OreLocalization.starOfSelfAdjoint_unique`), and the `StarModule` structure
     `OreLocalization.instStarModuleOfSelfAdjoint` for central self-adjoint Ore submonoids.
3. **Non-vacuity and non-tautology witnesses**:
   - Noncommutative `[Nontrivial]` positive and negative witnesses on $M_2(\mathbb{Z})$ under
     matrix transpose for `OreLocalization.IsQuasicommutingVia` and
     `OreLocalization.IsSelfAdjointSubmonoid`.

## Main declarations

* `OreLocalization.IsQuasicommutingVia`, `OreLocalization.IsQuasicommutingVia.pow_mul`,
  `OreLocalization.IsQuasicommutingVia.isRegular_of_isLeftRegular`,
  `OreLocalization.IsQuasicommutingVia.mul`, `OreLocalization.oreSetPowersOfQuasicommuting`,
  `OreLocalization.numeratorRingHom_injective_of_quasicommuting`
* `OreLocalization.IsSelfAdjointSubmonoid`, `OreLocalization.IsSelfAdjointSubmonoid.mul_comm`,
  `OreLocalization.IsSelfAdjointSubmonoid.powers`, `OreLocalization.starOpRingHom`,
  `OreLocalization.starOpUnitsHom`,
  `OreLocalization.starOpRingHom_coe_eq_starOpUnitsHom`, `OreLocalization.starOfSelfAdjoint`,
  `OreLocalization.starOfSelfAdjoint_oreDiv`, `OreLocalization.starOfSelfAdjoint_involutive`,
  `OreLocalization.starOfSelfAdjoint_oreDiv_of_central`,
  `OreLocalization.instStarRingOfSelfAdjoint`, `OreLocalization.starOfSelfAdjoint_unique`,
  `OreLocalization.instStarModuleOfSelfAdjoint`
-/

@[expose] public section

section QuasicommutingOrePowers

namespace OreLocalization

variable {A : Type*} [Semiring A]

/-- An element $s \in A$ left-quasicommutes with a semiring $A$ via a map $\alpha : A \to A$ if
$s a = \alpha(a) s$ for all $a \in A$. -/
def IsQuasicommutingVia (α : A → A) (s : A) : Prop :=
  ∀ a : A, s * a = α a * s

/-- Definitional equation for `OreLocalization.IsQuasicommutingVia`. -/
theorem isQuasicommutingVia_def (α : A → A) (s : A) :
    IsQuasicommutingVia α s = ∀ a : A, s * a = α a * s :=
  rfl

/-- Characterization of `OreLocalization.IsQuasicommutingVia` via `s * a = α a * s`. -/
@[grind =]
theorem isQuasicommutingVia_iff {α : A → A} {s : A} :
    IsQuasicommutingVia α s ↔ ∀ a : A, s * a = α a * s :=
  Iff.rfl

namespace IsQuasicommutingVia

variable {α : A → A} {σ : A ≃+* A} {s : A}

/-- Iterated quasicommutation: if $s \in A$ left-quasicommutes via $\alpha : A \to A$, then
$s^n a = \alpha^{[n]}(a) s^n$ for all $n \in \mathbb{N}$ and $a \in A$. -/
theorem pow_mul (hs : IsQuasicommutingVia α s) (n : ℕ) (a : A) :
    s ^ n * a = (α^[n] a) * s ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, hs a, ← mul_assoc, ih (α a), mul_assoc, ← pow_succ,
      Function.iterate_succ_apply]

/-- Two-sided regularity of $s \in A$ deduced from left cancellativity when $s$ left-quasicommutes
with $A$ via a ring automorphism $\sigma : A \simeq_{+*} A$. -/
theorem isRegular_of_isLeftRegular (hs : IsQuasicommutingVia σ s)
    (hleft : IsLeftRegular s) : IsRegular s := by
  refine ⟨hleft, fun a₁ a₂ h ↦ ?_⟩
  have hsymm : ∀ a : A, a * s = s * σ.symm a := fun a ↦
    (congrArg (· * s) (σ.apply_symm_apply a).symm).trans (hs (σ.symm a)).symm
  exact σ.symm.injective (hleft ((hsymm a₁).symm.trans (h.trans (hsymm a₂))))

/-- Product closure of quasicommuting elements: if $s_1 \in A$ left-quasicommutes via
$\alpha_1 : A \to A$ and $s_2 \in A$ left-quasicommutes via $\alpha_2 : A \to A$, then $s_1 s_2$
left-quasicommutes via $\alpha_1 \circ \alpha_2$. -/
theorem mul {α₁ α₂ : A → A} {s₁ s₂ : A}
    (h₁ : IsQuasicommutingVia α₁ s₁) (h₂ : IsQuasicommutingVia α₂ s₂) :
    IsQuasicommutingVia (α₁ ∘ α₂) (s₁ * s₂) := fun a ↦ by
  rw [mul_assoc, h₂ a, ← mul_assoc, h₁ (α₂ a), Function.comp_apply, mul_assoc]

end IsQuasicommutingVia

/-- Left Ore set of powers of a quasicommuting element: if $s \in A$ left-quasicommutes with $A$
via $\alpha : A \to A$ and is right-regular, then $S_s = \{s^n \mid n \in \mathbb{N}\}$ is a left
Ore set in $A$. -/
@[instance_reducible]
noncomputable def oreSetPowersOfQuasicommuting {α : A → A} {s : A}
    (hs : IsQuasicommutingVia α s) (hreg : IsRightRegular s) : OreSet (Submonoid.powers s) where
  ore_right_cancel r₁ r₂ t h := by
    rcases t.property with ⟨n, hn⟩
    exact ⟨1, by rw [(hn ▸ IsRightRegular.pow n hreg : IsRightRegular (t : A)) h]⟩
  oreNum r t := (α^[Classical.choose ((Submonoid.mem_powers_iff (t : A) s).mp t.property)]) r
  oreDenom _ t := t
  ore_eq r t := by
    have ht := Classical.choose_spec ((Submonoid.mem_powers_iff (t : A) s).mp t.property)
    calc (t : A) * r =
      s ^ Classical.choose ((Submonoid.mem_powers_iff (t : A) s).mp t.property) * r := by
          rw [ht]
      _ = α^[Classical.choose ((Submonoid.mem_powers_iff (t : A) s).mp t.property)] r * (t : A)
        := by
          rw [hs.pow_mul, ht]

/-- Injectivity of the localization map at a regular quasicommuting element: if $s \in A$
left-quasicommutes with $A$ via $\alpha : A \to A$ and is two-sided regular (`IsRegular`), then the
canonical homomorphism $\iota : A \to A[S_s^{-1}]$ is injective. -/
theorem numeratorRingHom_injective_of_quasicommuting {α : A → A} {s : A}
    (hs : IsQuasicommutingVia α s) (hreg : IsRegular s) :
    @Function.Injective A
      (@OreLocalization A _ (Submonoid.powers s)
        (oreSetPowersOfQuasicommuting hs hreg.right) A _)
      (@numeratorRingHom A _ (Submonoid.powers s)
        (oreSetPowersOfQuasicommuting hs hreg.right)) := by
  let : OreSet (Submonoid.powers s) := oreSetPowersOfQuasicommuting hs hreg.right
  intro a₁ a₂ h
  rw [numeratorRingHom_apply, numeratorRingHom_apply, oreDiv_eq_iff] at h
  rcases h with ⟨u, v, h₁, h₂⟩
  simp only [Submonoid.coe_one, mul_one, Submonoid.smul_def, smul_eq_mul] at h₁ h₂
  rcases u.property with ⟨n, hn⟩
  exact ((hn ▸ IsLeftRegular.pow n hreg.left : IsLeftRegular (u : A)) (h₂ ▸ h₁)).symm

end OreLocalization

end QuasicommutingOrePowers

section SelfAdjointSubmonoids

namespace OreLocalization

/-- A multiplicative submonoid $S \subseteq A$ of a type equipped with `Star` is self-adjoint if
every element $s \in S$ satisfies $s^* = s$. -/
def IsSelfAdjointSubmonoid {A : Type*} [MulOneClass A] [Star A] (S : Submonoid A) : Prop :=
  ∀ s : S, IsSelfAdjoint (s : A)

/-- Definitional equation for `OreLocalization.IsSelfAdjointSubmonoid`. -/
theorem isSelfAdjointSubmonoid_def {A : Type*} [MulOneClass A] [Star A] (S : Submonoid A) :
    IsSelfAdjointSubmonoid S = ∀ s : S, IsSelfAdjoint (s : A) :=
  rfl

/-- Characterization of `OreLocalization.IsSelfAdjointSubmonoid` via `IsSelfAdjoint` on elements. -/
@[grind =]
theorem isSelfAdjointSubmonoid_iff {A : Type*} [MulOneClass A] [Star A] {S : Submonoid A} :
    IsSelfAdjointSubmonoid S ↔ ∀ s : S, IsSelfAdjoint (s : A) :=
  Iff.rfl

/-- Commutativity of a self-adjoint submonoid: if $s^* = s$ for all $s \in S$ in a `StarMul`
monoid $A$, then $s_1 s_2 = s_2 s_1$ for all $s_1, s_2 \in S$. -/
theorem IsSelfAdjointSubmonoid.mul_comm {A : Type*} [Monoid A] [StarMul A] {S : Submonoid A}
    (hS : IsSelfAdjointSubmonoid S) (s₁ s₂ : S) : (s₁ : A) * (s₂ : A) = (s₂ : A) * (s₁ : A) := by
  calc (s₁ : A) * (s₂ : A) = star ((s₁ * s₂ : S) : A) := (hS (s₁ * s₂)).symm
    _ = (s₂ : A) * (s₁ : A) := by rw [Submonoid.coe_mul, star_mul, hS s₂, hS s₁]

/-- If $s \in A$ is self-adjoint in a $*$-semiring $A$, then `Submonoid.powers` applied to $s$ is a
self-adjoint submonoid. -/
theorem IsSelfAdjointSubmonoid.powers {A : Type*} [Semiring A] [StarRing A] {s : A}
    (hs : IsSelfAdjoint s) :
    IsSelfAdjointSubmonoid (Submonoid.powers s) := by
  rintro ⟨_, n, rfl⟩
  exact hs.pow n

end OreLocalization

end SelfAdjointSubmonoids

section SelfAdjointOreLocalization

namespace OreLocalization

variable {A : Type*} [Semiring A] [StarRing A] {S : Submonoid A} [OreSet S]

variable (S) in
/-- Ring homomorphism $A \to_{+*} (A[S^{-1}])^{\mathrm{op}}$ sending
$a \mapsto \mathrm{op}(\iota(a^*))$. -/
def starOpRingHom : A →+* (A[S⁻¹])ᵐᵒᵖ where
  toFun a := MulOpposite.op (numeratorRingHom (S := S) (star a))
  map_one' := by rw [star_one, map_one, MulOpposite.op_one]
  map_mul' a b := by rw [star_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [star_zero, map_zero, MulOpposite.op_zero]
  map_add' a b := by rw [star_add, map_add, MulOpposite.op_add]

variable (S) in
/-- Definitional equation for `OreLocalization.starOpRingHom`. -/
theorem starOpRingHom_def :
    (starOpRingHom S : A → (A[S⁻¹])ᵐᵒᵖ) =
      fun a ↦ MulOpposite.op (numeratorRingHom (S := S) (star a)) :=
  rfl

/-- Evaluation of `OreLocalization.starOpRingHom` on an element `a : A`. -/
@[simp, grind =]
theorem starOpRingHom_apply (a : A) :
    starOpRingHom S a = MulOpposite.op (numeratorRingHom (S := S) (star a)) :=
  rfl

/-- Monoid homomorphism $S \to ((A[S^{-1}])^{\mathrm{op}})^\times$ sending
$s \mapsto \mathrm{op}(s /_{\mathrm{o}} 1)$ with inverse $\mathrm{op}(1 /_{\mathrm{o}} s)$ for a
self-adjoint Ore submonoid $S \subseteq A$. -/
def starOpUnitsHom (hS : IsSelfAdjointSubmonoid S) :
    S →* ((A[S⁻¹])ᵐᵒᵖ)ˣ where
  toFun s :=
    { val := MulOpposite.op ((s : A) /ₒ (1 : S))
      inv := MulOpposite.op ((1 : A) /ₒ s)
      val_inv := (MulOpposite.op_mul _ _).symm.trans
        (congrArg MulOpposite.op (numeratorUnit s).inv_val)
      inv_val := (MulOpposite.op_mul _ _).symm.trans
        (congrArg MulOpposite.op (numeratorUnit s).val_inv) }
  map_one' := by ext; exact congrArg MulOpposite.op OreLocalization.one_def.symm
  map_mul' s₁ s₂ := by
    ext
    rw [Units.val_mul]
    dsimp
    rw [← MulOpposite.op_mul, mul_div_one, hS.mul_comm s₁ s₂]

/-- Definitional equation for `OreLocalization.starOpUnitsHom`. -/
theorem starOpUnitsHom_def (hS : IsSelfAdjointSubmonoid S) (s : S) :
    starOpUnitsHom hS s =
      { val := MulOpposite.op ((s : A) /ₒ (1 : S))
        inv := MulOpposite.op ((1 : A) /ₒ s)
        val_inv := (MulOpposite.op_mul _ _).symm.trans
          (congrArg MulOpposite.op (numeratorUnit s).inv_val)
        inv_val := (MulOpposite.op_mul _ _).symm.trans
          (congrArg MulOpposite.op (numeratorUnit s).val_inv) } :=
  rfl

/-- Underlying value of `OreLocalization.starOpUnitsHom` at `s : S`. -/
@[simp, grind =]
theorem starOpUnitsHom_apply (hS : IsSelfAdjointSubmonoid S) (s : S) :
    (starOpUnitsHom hS s : (A[S⁻¹])ᵐᵒᵖ) = MulOpposite.op ((s : A) /ₒ (1 : S)) :=
  rfl

/-- Underlying value of the inverse unit `(starOpUnitsHom hS s)⁻¹` at `s : S`. -/
@[simp, grind =]
theorem coe_inv_starOpUnitsHom (hS : IsSelfAdjointSubmonoid S) (s : S) :
    (((starOpUnitsHom hS s)⁻¹ : ((A[S⁻¹])ᵐᵒᵖ)ˣ) : (A[S⁻¹])ᵐᵒᵖ) =
      MulOpposite.op ((1 : A) /ₒ s) :=
  rfl

/-- Compatibility of `OreLocalization.starOpRingHom` and `OreLocalization.starOpUnitsHom` on $S$. -/
theorem starOpRingHom_coe_eq_starOpUnitsHom (hS : IsSelfAdjointSubmonoid S) (s : S) :
    starOpRingHom S (s : A) = ↑(starOpUnitsHom hS s) := by
  rw [starOpRingHom_apply, starOpUnitsHom_apply, hS s, numeratorRingHom_apply]

/-- Extension of the $*$-involution to $A[S^{-1}]$ for a self-adjoint Ore submonoid
$S \subseteq A$, satisfying
$(a /_{\mathrm{o}} s)^* = (a^* /_{\mathrm{o}} 1) (1 /_{\mathrm{o}} s)$. -/
def starOfSelfAdjoint (hS : IsSelfAdjointSubmonoid S) (x : A[S⁻¹]) : A[S⁻¹] :=
  (universalHom (starOpRingHom S) (starOpUnitsHom hS)
    (starOpRingHom_coe_eq_starOpUnitsHom hS) x).unop

/-- Definitional equation for `OreLocalization.starOfSelfAdjoint`. -/
theorem starOfSelfAdjoint_def (hS : IsSelfAdjointSubmonoid S) (x : A[S⁻¹]) :
    starOfSelfAdjoint hS x =
      (universalHom (starOpRingHom S) (starOpUnitsHom hS)
        (starOpRingHom_coe_eq_starOpUnitsHom hS) x).unop :=
  rfl

/-- Formula `(a /ₒ s)* = (star a /ₒ 1) * (1 /ₒ s)` for `OreLocalization.starOfSelfAdjoint`. -/
@[simp, grind =]
theorem starOfSelfAdjoint_oreDiv (hS : IsSelfAdjointSubmonoid S) (a : A) (s : S) :
    starOfSelfAdjoint hS (a /ₒ s) = (star a /ₒ 1) * (1 /ₒ s) := by
  rw [starOfSelfAdjoint_def, universalHom_apply, coe_inv_starOpUnitsHom, starOpRingHom_apply,
    numeratorRingHom_apply, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]

/-- Involutivity of `OreLocalization.starOfSelfAdjoint`: $(x^*)^* = x$ for all
$x \in A[S^{-1}]$. -/
@[simp, grind =]
theorem starOfSelfAdjoint_involutive (hS : IsSelfAdjointSubmonoid S) (x : A[S⁻¹]) :
    starOfSelfAdjoint hS (starOfSelfAdjoint hS x) = x := by
  have hmul : ∀ u v : A[S⁻¹],
      starOfSelfAdjoint hS (u * v) = starOfSelfAdjoint hS v * starOfSelfAdjoint hS u :=
    fun u v ↦ by rw [starOfSelfAdjoint_def, map_mul, MulOpposite.unop_mul]; rfl
  induction x using OreLocalization.ind with | _ a s =>
  rw [starOfSelfAdjoint_oreDiv, hmul, starOfSelfAdjoint_oreDiv, star_one,
    ← OreLocalization.one_def, one_mul, starOfSelfAdjoint_oreDiv, star_star,
    ← OreLocalization.one_def, mul_one, OreLocalization.one_div_mul, one_mul]

/-- `StarRing` structure on $A[S^{-1}]$ for a self-adjoint Ore submonoid $S \subseteq A$. -/
@[instance_reducible]
def instStarRingOfSelfAdjoint (hS : IsSelfAdjointSubmonoid S) :
    StarRing (A[S⁻¹]) where
  star := starOfSelfAdjoint hS
  star_involutive := starOfSelfAdjoint_involutive hS
  star_mul x y := by rw [starOfSelfAdjoint_def, map_mul, MulOpposite.unop_mul]; rfl
  star_add x y := by rw [starOfSelfAdjoint_def, map_add, MulOpposite.unop_add]; rfl

private lemma star_eq_starOfSelfAdjoint (hS : IsSelfAdjointSubmonoid S) (x : A[S⁻¹]) :
    @Star.star (A[S⁻¹]) (instStarRingOfSelfAdjoint hS).toStar x = starOfSelfAdjoint hS x :=
  rfl

/-- Uniqueness of the $*$-involution on $A[S^{-1}]$: any ring homomorphism
$\tau : A[S^{-1}] \to_{+*} (A[S^{-1}])^{\mathrm{op}}$ agreeing with
`OreLocalization.starOpRingHom` on `OreLocalization.numeratorHom` equals the lift defining
`OreLocalization.starOfSelfAdjoint`. -/
theorem starOfSelfAdjoint_unique (hS : IsSelfAdjointSubmonoid S)
    (τ : A[S⁻¹] →+* (A[S⁻¹])ᵐᵒᵖ)
    (hτ : ∀ a : A, τ (numeratorHom a) = starOpRingHom S a) (x : A[S⁻¹]) :
    (τ x).unop = starOfSelfAdjoint hS x :=
  congrArg (fun f : A[S⁻¹] →+* (A[S⁻¹])ᵐᵒᵖ ↦ (f x).unop)
    (universalHom_unique (starOpRingHom S) (starOpUnitsHom hS)
      (starOpRingHom_coe_eq_starOpUnitsHom hS) τ hτ)

private lemma mul_comm_of_le_center {M : Type*} [Monoid M] {T : Submonoid M}
    (hcenter : T ≤ Submonoid.center M) (s : T) (a : M) : (s : M) * a = a * (s : M) :=
  (Submonoid.mem_center_iff.mp (hcenter s.property) a).symm

/-- Over a central self-adjoint Ore submonoid $S \subseteq A$, `OreLocalization.starOfSelfAdjoint`
acts on fractions by $(a /_{\mathrm{o}} s)^* = a^* /_{\mathrm{o}} s$. -/
theorem starOfSelfAdjoint_oreDiv_of_central (hS : IsSelfAdjointSubmonoid S)
    (hcenter : S ≤ Submonoid.center A) (a : A) (s : S) :
    starOfSelfAdjoint hS (a /ₒ s) = (star a) /ₒ s := by
  rw [starOfSelfAdjoint_oreDiv,
    oreDiv_mul_char (star a) 1 1 s (star a) s (mul_comm_of_le_center hcenter s (star a)),
    mul_one, mul_one]

private lemma algebra_smul_oreDiv {k B : Type*} [CommSemiring k] [Semiring B] [Algebra k B]
    {T : Submonoid B} [OreSet T] (hcenter : T ≤ Submonoid.center B)
    (c : k) (a : B) (s : T) :
    c • (a /ₒ s) = (c • a) /ₒ s := by
  rw [← smul_one_oreDiv_one_smul, smul_eq_mul,
    oreDiv_mul_char (c • 1) a 1 s (c • 1) s (mul_comm_of_le_center hcenter s (c • 1)), mul_one,
    Algebra.smul_mul_assoc, one_mul]

/-- `StarModule` structure of $k$ on $A[S^{-1}]$ for a central self-adjoint Ore submonoid
$S \subseteq A$. -/
theorem instStarModuleOfSelfAdjoint {k : Type*} [CommSemiring k] [StarRing k]
    [Algebra k A] [StarModule k A] (hS : IsSelfAdjointSubmonoid S)
    (hcenter : S ≤ Submonoid.center A) :
    @StarModule k (A[S⁻¹]) _ (instStarRingOfSelfAdjoint hS).toStar _ := by
  let : StarRing (A[S⁻¹]) := instStarRingOfSelfAdjoint hS
  refine ⟨fun c x ↦ ?_⟩
  induction x using OreLocalization.ind with | _ a s =>
  rw [star_eq_starOfSelfAdjoint hS, star_eq_starOfSelfAdjoint hS, algebra_smul_oreDiv hcenter,
    starOfSelfAdjoint_oreDiv_of_central hS hcenter,
    starOfSelfAdjoint_oreDiv_of_central hS hcenter, algebra_smul_oreDiv hcenter, star_smul]

end OreLocalization

end SelfAdjointOreLocalization

section SelfAdjointSubmonoidWitnesses

open scoped Matrix

namespace OreLocalization

private def swapMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swapMatrix_mul_self : swapMatrix * swapMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [swapMatrix]

private lemma isSelfAdjoint_swapMatrix : IsSelfAdjoint swapMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapMatrix, Matrix.star_apply]

private lemma swapMatrix_ne_one : swapMatrix ≠ 1 := fun h ↦ by
  have h00 := congr_fun (congr_fun h 0) 0
  simp [swapMatrix] at h00

/-- Noncommutative positive non-vacuity witness for `OreLocalization.IsQuasicommutingVia`: in
$M_2(\mathbb{Z})$, the off-diagonal permutation matrix $P = \left(\begin{smallmatrix} 0 & 1 \\
1 & 0 \end{smallmatrix}\right)$ left-quasicommutes via conjugation $M \mapsto P M P$. -/
theorem exists_isQuasicommutingVia :
    ∃ (B : Type) (_ : Ring B) (_ : Nontrivial B) (α : B → B) (s : B),
      s ≠ 0 ∧ s ≠ 1 ∧ IsRegular s ∧ IsQuasicommutingVia α s := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance,
    fun M ↦ swapMatrix * M * swapMatrix, swapMatrix, ?_, swapMatrix_ne_one, ?_, fun M ↦ ?_⟩
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [swapMatrix] at h01
  · refine ⟨fun M₁ M₂ h ↦ ?_, fun M₁ M₂ h ↦ ?_⟩
    · have h' : swapMatrix * M₁ = swapMatrix * M₂ := h
      calc M₁ = (swapMatrix * swapMatrix) * M₁ := by rw [swapMatrix_mul_self, one_mul]
        _ = swapMatrix * (swapMatrix * M₂) := by rw [mul_assoc, h']
        _ = M₂ := by rw [← mul_assoc, swapMatrix_mul_self, one_mul]
    · have h' : M₁ * swapMatrix = M₂ * swapMatrix := h
      calc M₁ = M₁ * (swapMatrix * swapMatrix) := by rw [swapMatrix_mul_self, mul_one]
        _ = (M₂ * swapMatrix) * swapMatrix := by rw [← mul_assoc, h']
        _ = M₂ := by rw [mul_assoc, swapMatrix_mul_self, mul_one]
  · rw [mul_assoc (swapMatrix * M), swapMatrix_mul_self, mul_one]

/-- Negative non-tautology witness for `OreLocalization.IsQuasicommutingVia` on
$M_2(\mathbb{Z})$. -/
theorem exists_not_isQuasicommutingVia :
    ∃ (B : Type) (_ : Ring B) (_ : Nontrivial B) (α : B → B) (s : B),
      ¬ IsQuasicommutingVia α s := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, fun M ↦ M + 1, 1, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun (h 0) 0) 0
  simp at h00

/-- Positive non-vacuity witness for `OreLocalization.IsSelfAdjointSubmonoid` on a nontrivial
submonoid of the noncommutative $*$-ring $M_2(\mathbb{Z})$ under transpose: the powers of the
symmetric permutation matrix $P = \left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right)$
form a nontrivial self-adjoint submonoid. -/
theorem exists_isSelfAdjointSubmonoid :
    ∃ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Nontrivial B)
      (S : Submonoid B) (_ : Nontrivial S), IsSelfAdjointSubmonoid S :=
  ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, inferInstance,
    Submonoid.powers swapMatrix,
    ⟨⟨⟨1, 0, pow_zero swapMatrix⟩, ⟨swapMatrix, 1, pow_one swapMatrix⟩,
      fun h ↦ swapMatrix_ne_one (Subtype.mk.inj h).symm⟩⟩,
    IsSelfAdjointSubmonoid.powers isSelfAdjoint_swapMatrix⟩

/-- Negative non-tautology witness for `OreLocalization.IsSelfAdjointSubmonoid`: in
$M_2(\mathbb{Z})$ under transpose, the nontrivial submonoid of powers of $I_2 + E_{01}$ is not
self-adjoint. -/
theorem exists_not_isSelfAdjointSubmonoid :
    ∃ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Nontrivial B)
      (S : Submonoid B) (_ : Nontrivial S), ¬ IsSelfAdjointSubmonoid S := by
  let u : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
  have hu_ne_one : u ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [u] at h01
  refine ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, inferInstance,
    Submonoid.powers u,
    ⟨⟨⟨1, 0, pow_zero u⟩, ⟨u, 1, pow_one u⟩, fun h ↦ hu_ne_one (Subtype.mk.inj h).symm⟩⟩,
    fun hS ↦ ?_⟩
  have h01 := congr_fun (congr_fun (hS ⟨u, 1, pow_one u⟩) 0) 1
  simp [u, Matrix.star_apply] at h01

end OreLocalization

end SelfAdjointSubmonoidWitnesses
