module

public import PaperLib.Algebra.Lie.LieAffgebra.Defs
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.Abel

/-!
# Model Lie Affgebras and Classification via Generalized Derivations

This module develops the model theory and structure theorems for Lie affgebras over commutative
rings via generalized derivations (Leger and Luks, *J. Algebra* 228 (2000), 165–203;
Andruszkiewicz, Brzeziński, and Radziszewski, *Results Math.* 80 (2025), art. 61):

1. **Generalized derivation pairs (`LieAlgebra.IsGeneralizedDerivation`,
   `LieAlgebra.Affgebra.IsGenDerivPair`)**: linear endomorphisms `κ, lam : g →ₗ[K] g` satisfying
   `lam ⁅a, b⁆ = ⁅lam a, b⁆ + ⁅a, lam b⁆ - ⁅a, κ b⁆`, proving that `lam` is a generalized
   derivation (with `lam' = lam - κ`, `lam'' = lam`) and that `⁅a, κ a⁆ = 0` and
   `⁅a, κ b⁆ = ⁅κ a, b⁆`.
2. **Model Lie affgebra (`LieAlgebra.Affgebra.Model`)**: the affine space `a(g; κ, lam, s)`
   modelled on `g` with bracket `{a, b} = ⁅a, b⁆ + κ a + lam (b - a) + s`, its tangent Lie
   isomorphism `Model.tangentLieEquiv` onto `g`, the converse reconstruction theorem
   `Affgebra.reconstructEquiv` for any Lie affgebra `[Affgebra K P]` with basepoint `o : P`, and
   uniqueness of the defining triple `(κ, lam, s)`.
3. **Homomorphism, isomorphism, and subaffgebra characterizations** (`Model.isHom_iff`,
   `Model.nonempty_equiv_iff`, `Model.isSubaffgebra_iff`, `Model.subaffgebraEquiv`): complete
   classification of morphisms, isomorphisms, and nonempty Lie subaffgebras of `a(g; κ, lam, s)`.

All declarations in this module rely only on standard Lean axioms.

## References

* Tarik Anowar, Ripan Saha, Sayan Thokdar, *Nilpotency and Engel-Type Theorems for Lie
  Affgebras*, arXiv:2608.15190 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace LieAlgebra

/-! ### Section 1: Generalized Derivations and Generalized Derivation Pairs -/

/-- A `K`-linear endomorphism `lam : g →ₗ[K] g` of a Lie algebra `g` is a *generalized
derivation* (Leger–Luks) if there exist `lam', lam'' : g →ₗ[K] g` such that
`⁅lam a, b⁆ + ⁅a, lam' b⁆ = lam'' ⁅a, b⁆` for all `a, b : g`. -/
def IsGeneralizedDerivation (K : Type*) {g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
    (lam : g →ₗ[K] g) : Prop :=
  ∃ lam' lam'' : g →ₗ[K] g, ∀ a b : g, ⁅lam a, b⁆ + ⁅a, lam' b⁆ = lam'' ⁅a, b⁆

theorem isGeneralizedDerivation_def (K : Type*) {g : Type*} [CommRing K] [LieRing g]
    [LieAlgebra K g] (lam : g →ₗ[K] g) :
    IsGeneralizedDerivation K lam ↔
      ∃ lam' lam'' : g →ₗ[K] g, ∀ a b : g, ⁅lam a, b⁆ + ⁅a, lam' b⁆ = lam'' ⁅a, b⁆ := Iff.rfl

@[simp, grind =] theorem isGeneralizedDerivation_iff {K g : Type*} [CommRing K] [LieRing g]
    [LieAlgebra K g] {lam : g →ₗ[K] g} :
    IsGeneralizedDerivation K lam ↔
      ∃ lam' lam'' : g →ₗ[K] g, ∀ a b : g, ⁅lam a, b⁆ + ⁅a, lam' b⁆ = lam'' ⁅a, b⁆ := Iff.rfl

namespace Affgebra

/-- A pair `(κ, lam)` of `K`-linear endomorphisms of a Lie algebra `g` is a *generalized
derivation pair* if `lam ⁅a, b⁆ = ⁅lam a, b⁆ + ⁅a, lam b⁆ - ⁅a, κ b⁆` for all `a, b : g`. -/
def IsGenDerivPair (K : Type*) {g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
    (κ lam : g →ₗ[K] g) : Prop :=
  ∀ a b : g, lam ⁅a, b⁆ = ⁅lam a, b⁆ + ⁅a, lam b⁆ - ⁅a, κ b⁆

theorem isGenDerivPair_def (K : Type*) {g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
    (κ lam : g →ₗ[K] g) :
    IsGenDerivPair K κ lam ↔
      ∀ a b : g, lam ⁅a, b⁆ = ⁅lam a, b⁆ + ⁅a, lam b⁆ - ⁅a, κ b⁆ := Iff.rfl

@[simp, grind =] theorem isGenDerivPair_iff {K g : Type*} [CommRing K] [LieRing g]
    [LieAlgebra K g] {κ lam : g →ₗ[K] g} :
    IsGenDerivPair K κ lam ↔
      ∀ a b : g, lam ⁅a, b⁆ = ⁅lam a, b⁆ + ⁅a, lam b⁆ - ⁅a, κ b⁆ := Iff.rfl

namespace IsGenDerivPair

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] {κ lam : g →ₗ[K] g}

/-- Every generalized derivation pair `(κ, lam)` makes `lam` a generalized derivation in the sense
of Leger and Luks (with `lam' = lam - κ` and `lam'' = lam`). -/
theorem isGeneralizedDerivation (h : IsGenDerivPair K κ lam) : IsGeneralizedDerivation K lam := by
  refine ⟨lam - κ, lam, fun a b ↦ ?_⟩
  simp only [LinearMap.sub_apply, lie_sub, h a b]; abel

/-- Every generalized derivation pair `(κ, lam)` satisfies `⁅a, κ a⁆ = 0` for all `a : g`. -/
theorem lie_self_kappa_eq_zero (h : IsGenDerivPair K κ lam) (a : g) : ⁅a, κ a⁆ = 0 := by
  have ha := h a a
  rw [lie_self, map_zero, ← lie_skew a (lam a)] at ha
  have h1 : -⁅a, κ a⁆ = 0 := by
    calc -⁅a, κ a⁆ = ⁅lam a, a⁆ + -⁅lam a, a⁆ - ⁅a, κ a⁆ := by abel
      _ = 0 := ha.symm
  exact neg_eq_zero.mp h1

/-- Polarization of `⁅a, κ a⁆ = 0`: `⁅a, κ b⁆ = ⁅κ a, b⁆` for all `a, b : g`. -/
theorem lie_kappa_eq (h : IsGenDerivPair K κ lam) (a b : g) : ⁅a, κ b⁆ = ⁅κ a, b⁆ := by
  have h1 := h.lie_self_kappa_eq_zero (a + b)
  simp only [map_add, add_lie, lie_add, h.lie_self_kappa_eq_zero, zero_add, add_zero] at h1
  rw [← lie_skew (κ a) b]
  exact eq_neg_of_add_eq_zero_right h1

/-- Shifting `lam` by `+ ad c` preserves `IsGenDerivPair K κ`. -/
theorem add_ad (h : IsGenDerivPair K κ lam) (c : g) :
    IsGenDerivPair K κ (lam + (LieAlgebra.ad K g c : g →ₗ[K] g)) := by
  intro a b
  simp only [LinearMap.add_apply, LieAlgebra.ad_apply, add_lie, lie_add]
  have hj : ⁅c, ⁅a, b⁆⁆ = ⁅⁅c, a⁆, b⁆ + ⁅a, ⁅c, b⁆⁆ := leibniz_lie c a b
  rw [h a b, hj]; abel

/-- Shifting `lam` by `- ad c` preserves `IsGenDerivPair K κ`. -/
theorem sub_ad (h : IsGenDerivPair K κ lam) (c : g) :
    IsGenDerivPair K κ (lam - (LieAlgebra.ad K g c : g →ₗ[K] g)) := by
  have hneg := h.add_ad (-c)
  simpa only [map_neg, sub_eq_add_neg] using hneg

end IsGenDerivPair

/-! ### Section 2: Model Lie Affgebras and Reconstruction -/

/-- The model Lie affgebra `a(g; κ, lam, s)` associated to a `K`-Lie algebra `g`, a generalized
derivation pair `(κ, lam)`, and a constant `s : g`, with underlying affine space `g`. -/
@[expose] def Model (K : Type*) (g : Type*) [CommRing K] [LieRing g] [LieAlgebra K g]
    (_κ _lam : g →ₗ[K] g) (_hpair : IsGenDerivPair K _κ _lam) (_s : g) : Type _ := g

namespace Model

section Core

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] {κ lam : g →ₗ[K] g}
  {hpair : IsGenDerivPair K κ lam} {s : g}

/-- Canonical bijection wrapping an element of `g` into `Model K g κ lam hpair s`. -/
def ofVal (a : g) : Model K g κ lam hpair s := a

/-- Underlying element of `g` for an element of `Model K g κ lam hpair s`. -/
def val (x : Model K g κ lam hpair s) : g := x

@[ext] theorem ext {x y : Model K g κ lam hpair s} (h : val x = val y) : x = y := h

@[simp] theorem val_ofVal (a : g) : val (ofVal a : Model K g κ lam hpair s) = a := by rfl

@[simp] theorem ofVal_val (x : Model K g κ lam hpair s) : ofVal (val x) = x := by rfl

/-- Canonical bijection between `Model K g κ lam hpair s` and `g`. -/
def valEquiv : Model K g κ lam hpair s ≃ g :=
  ⟨Model.val, Model.ofVal, ofVal_val, val_ofVal⟩

@[simp, grind =] theorem valEquiv_apply (x : Model K g κ lam hpair s) :
    valEquiv x = val x := by rfl

@[simp, grind =] theorem valEquiv_symm_apply (a : g) :
    (valEquiv : Model K g κ lam hpair s ≃ g).symm a = ofVal a := by rfl

instance instVAdd : VAdd g (Model K g κ lam hpair s) := ⟨fun v x ↦ ofVal (v + val x)⟩

instance instVSub : VSub g (Model K g κ lam hpair s) := ⟨fun x y ↦ val x - val y⟩

instance instAddTorsor : AddTorsor g (Model K g κ lam hpair s) where
  nonempty := ⟨ofVal 0⟩
  zero_vadd x := by apply ext; change (0 : g) + val x = val x; exact zero_add (val x)
  add_vadd v₁ v₂ x := by
    apply ext; change (v₁ + v₂) + val x = v₁ + (v₂ + val x); exact add_assoc _ _ _
  vsub_vadd' x y := by apply ext; change (val x - val y) + val y = val x; exact sub_add_cancel _ _
  vadd_vsub' v x := by change (v + val x) - val x = v; exact add_sub_cancel_right _ _

@[simp, grind =] theorem val_vadd (v : g) (x : Model K g κ lam hpair s) :
    val (v +ᵥ x) = v + val x := by rfl

@[simp, grind =] theorem vsub_eq (x y : Model K g κ lam hpair s) :
    x -ᵥ y = val x - val y := by rfl

@[simp, grind =] theorem vadd_ofVal (v a : g) :
    (v +ᵥ ofVal a : Model K g κ lam hpair s) = ofVal (v + a) := by rfl

/-- `Model K g κ lam hpair s` carries an `Affgebra K` structure with bracket
`{a, b} = ⁅a, b⁆ + κ a + lam (b - a) + s`. -/
@[instance_reducible]
instance instAffgebra : Affgebra K (Model K g κ lam hpair s) where
  ibracket x y := ofVal (⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s)
  ibracketRight x :=
    { toFun := fun y ↦ ofVal (⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s)
      linear :=
        { toFun := fun v ↦ ⁅val x, v⁆ + lam v
          map_add' := fun _ _ ↦ by simp [lie_add, map_add]; abel
          map_smul' := fun _ _ ↦ by simp [lie_smul, map_smul, smul_add] }
      map_vadd' := fun y v ↦ by
        apply ext
        change ⁅val x, v + val y⁆ + κ (val x) + lam ((v + val y) - val x) + s =
          (⁅val x, v⁆ + lam v) + (⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s)
        have hsub : v + val y - val x = v + (val y - val x) := by abel
        rw [lie_add, hsub, map_add]; abel }
  ibracketLeft y :=
    { toFun := fun x ↦ ofVal (⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s)
      linear :=
        { toFun := fun v ↦ ⁅v, val y⁆ + κ v - lam v
          map_add' := fun _ _ ↦ by simp [add_lie, map_add]; abel
          map_smul' := fun _ _ ↦ by simp [smul_lie, map_smul, smul_sub] }
      map_vadd' := fun x v ↦ by
        apply ext
        change ⁅v + val x, val y⁆ + κ (v + val x) + lam (val y - (v + val x)) + s =
          (⁅v, val y⁆ + κ v - lam v) + (⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s)
        have hsub : val y - (v + val x) = (val y - val x) - v := by abel
        rw [add_lie, map_add, hsub, map_sub]; abel }
  ibracketRight_apply _ _ := by rfl
  ibracketLeft_apply _ _ := by rfl
  ibracket_antisymm x y := by
    apply ext
    change (⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s -
        (⁅val x, val x⁆ + κ (val x) + lam (val x - val x) + s)) +
        (⁅val y, val x⁆ + κ (val y) + lam (val x - val y) + s) =
      ⁅val y, val y⁆ + κ (val y) + lam (val y - val y) + s
    have hlam : lam (val y - val x) + lam (val x - val y) = 0 := by
      rw [← map_add, sub_add_sub_cancel', sub_self, map_zero]
    rw [lie_self, lie_self, sub_self, sub_self, map_zero, ← lie_skew (val x) (val y)]
    calc (-⁅val y, val x⁆ + κ (val x) + lam (val y - val x) + s - (0 + κ (val x) + 0 + s)) +
        (⁅val y, val x⁆ + κ (val y) + lam (val x - val y) + s)
      _ = (lam (val y - val x) + lam (val x - val y)) + κ (val y) + s := by abel
      _ = 0 + κ (val y) + 0 + s := by rw [hlam]; abel
  ibracket_jacobi x y z := by
    apply ext
    let a := val x; let b := val y; let c := val z
    have hterm : ∀ u v w : g,
        ⁅u, ⁅v, w⁆ + κ v + lam (w - v) + s⁆ + κ u +
            lam ((⁅v, w⁆ + κ v + lam (w - v) + s) - u) + s -
          (⁅u, κ u + s⁆ + κ u + lam ((κ u + s) - u) + s) =
        ⁅u, ⁅v, w⁆⁆ + ⁅u, κ v⁆ + ⁅u, lam (w - v)⁆ - ⁅u, κ u⁆ +
          lam ⁅v, w⁆ + lam (κ v - κ u) + lam (lam (w - v)) := fun u v w ↦ by
      have hsub1 : (⁅v, w⁆ + κ v + lam (w - v) + s) - u =
          ⁅v, w⁆ + (κ v - κ u) + lam (w - v) + (κ u + s - u) := by abel
      rw [lie_add, lie_add, lie_add, lie_add, hsub1, map_add, map_add, map_add,
        hpair.lie_self_kappa_eq_zero]; abel
    have hp : ∀ u v : g, ⁅u, κ v⁆ + ⁅v, lam u⁆ - ⁅u, lam v⁆ + lam ⁅u, v⁆ = 0 := fun u v ↦ by
      rw [hpair u v, ← lie_skew (lam u) v]; abel
    change (((⁅a, ⁅b, c⁆ + κ b + lam (c - b) + s⁆ + κ a +
        lam ((⁅b, c⁆ + κ b + lam (c - b) + s) - a) + s -
      (⁅a, ⁅a, a⁆ + κ a + lam (a - a) + s⁆ + κ a +
        lam ((⁅a, a⁆ + κ a + lam (a - a) + s) - a) + s)) +
      (⁅b, ⁅c, a⁆ + κ c + lam (a - c) + s⁆ + κ b +
        lam ((⁅c, a⁆ + κ c + lam (a - c) + s) - b) + s)) -
      (⁅b, ⁅b, b⁆ + κ b + lam (b - b) + s⁆ + κ b +
        lam ((⁅b, b⁆ + κ b + lam (b - b) + s) - b) + s)) +
      (⁅c, ⁅a, b⁆ + κ a + lam (b - a) + s⁆ + κ c +
        lam ((⁅a, b⁆ + κ a + lam (b - a) + s) - c) + s) =
      ⁅c, ⁅c, c⁆ + κ c + lam (c - c) + s⁆ + κ c +
        lam ((⁅c, c⁆ + κ c + lam (c - c) + s) - c) + s
    simp only [lie_self, sub_self, map_zero, add_zero, zero_add]
    rw [← sub_eq_zero]
    have hsplit : ∀ p₁ q₁ p₂ q₂ p₃ q₃ : g,
        ((p₁ - q₁ + p₂) - q₂) + p₃ - q₃ =
          (p₁ - q₁) + (p₂ - q₂) + (p₃ - q₃) := fun _ _ _ _ _ _ ↦ by abel
    rw [hsplit, hterm a b c, hterm b c a, hterm c a b]
    simp only [lie_sub, map_sub, hpair.lie_self_kappa_eq_zero, sub_zero]
    have hjac : ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ = 0 := lie_jacobi a b c
    calc (⁅a, ⁅b, c⁆⁆ + ⁅a, κ b⁆ + (⁅a, lam c⁆ - ⁅a, lam b⁆) + lam ⁅b, c⁆ +
          (lam (κ b) - lam (κ a)) + (lam (lam c) - lam (lam b))) +
        (⁅b, ⁅c, a⁆⁆ + ⁅b, κ c⁆ + (⁅b, lam a⁆ - ⁅b, lam c⁆) + lam ⁅c, a⁆ +
          (lam (κ c) - lam (κ b)) + (lam (lam a) - lam (lam c))) +
        (⁅c, ⁅a, b⁆⁆ + ⁅c, κ a⁆ + (⁅c, lam b⁆ - ⁅c, lam a⁆) + lam ⁅a, b⁆ +
          (lam (κ a) - lam (κ c)) + (lam (lam b) - lam (lam a)))
      _ = (⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆) +
          (⁅a, κ b⁆ + ⁅b, lam a⁆ - ⁅a, lam b⁆ + lam ⁅a, b⁆) +
          (⁅b, κ c⁆ + ⁅c, lam b⁆ - ⁅b, lam c⁆ + lam ⁅b, c⁆) +
          (⁅c, κ a⁆ + ⁅a, lam c⁆ - ⁅c, lam a⁆ + lam ⁅c, a⁆) := by abel
      _ = 0 := by rw [hjac, hp a b, hp b c, hp c a, add_zero, add_zero, add_zero]

@[simp, grind =] theorem ibracket_apply (a b : g) :
    val (ibracket (K := K) (ofVal a : Model K g κ lam hpair s) (ofVal b)) =
      ⁅a, b⁆ + κ a + lam (b - a) + s := by rfl

/-- The tangent Lie algebra of `Model K g κ lam hpair s` at any origin `o` is canonically
isomorphic to `g` via `a ↦ val (ofTangent o a) - val o`. -/
def tangentLieEquiv (o : Model K g κ lam hpair s) :
    TangentFibre K (Model K g κ lam hpair s) o ≃ₗ⁅K⁆ g :=
  { TangentFibre.toVectorLinearEquiv o with
    map_lie' := fun {a b} ↦ by
      change (TangentFibre.toVectorLinearEquiv (K := K) o) ⁅a, b⁆ =
        ⁅(TangentFibre.toVectorLinearEquiv (K := K) o) a,
          (TangentFibre.toVectorLinearEquiv (K := K) o) b⁆
      rw [TangentFibre.toVectorLinearEquiv_lie]
      simp only [vsub_eq, TangentFibre.toVectorLinearEquiv_apply]
      let u := val (ofTangent o a) - val o
      let v := val (ofTangent o b) - val o
      have ha : val (ofTangent o a) = val o + u := by simp [u]
      have hb : val (ofTangent o b) = val o + v := by simp [v]
      have hib : ∀ x y : Model K g κ lam hpair s,
          val (ibracket (K := K) x y) = ⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s :=
        fun x y ↦ by rw [← ofVal_val x, ← ofVal_val y, ibracket_apply]; rfl
      rw [hib, hib, hib, hib, ha, hb]
      simp only [add_sub_cancel_left, add_sub_add_left_eq_sub, lie_add, add_lie, map_add,
        map_sub]
      abel }

@[simp, grind =] theorem tangentLieEquiv_apply (o : Model K g κ lam hpair s)
    (a : TangentFibre K (Model K g κ lam hpair s) o) :
    tangentLieEquiv o a = val (ofTangent o a) - val o := by
  change (TangentFibre.toVectorLinearEquiv (K := K) o) a = val (ofTangent o a) - val o
  simp

@[simp, grind =] theorem tangentLieEquiv_symm_apply (o : Model K g κ lam hpair s) (v : g) :
    (tangentLieEquiv o).symm v = toTangent o (ofVal (v + val o)) :=
  (tangentLieEquiv o).toLinearEquiv.symm_apply_eq.mpr (by simp [tangentLieEquiv_apply])

end Core

/-- Uniqueness of the defining generalized derivation triple `(κ, lam, s)` on `g`: two models
determining the same bracket on `g` have equal parameters `(κ, lam, s)`. -/
theorem params_unique {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
    {κ₁ lam₁ κ₂ lam₂ : g →ₗ[K] g} {hp₁ : IsGenDerivPair K κ₁ lam₁}
    {hp₂ : IsGenDerivPair K κ₂ lam₂} {s₁ s₂ : g}
    (h : ∀ a b : g,
      val (ibracket (K := K) (ofVal a : Model K g κ₁ lam₁ hp₁ s₁) (ofVal b)) =
        val (ibracket (K := K) (ofVal a : Model K g κ₂ lam₂ hp₂ s₂) (ofVal b))) :
    κ₁ = κ₂ ∧ lam₁ = lam₂ ∧ s₁ = s₂ := by
  have hs : s₁ = s₂ := by simpa using h 0 0
  have hlam : lam₁ = lam₂ := by
    ext x
    have hx := h 0 x
    simp only [ibracket_apply, zero_lie, map_zero, sub_zero, zero_add, hs] at hx
    exact add_right_cancel hx
  have hκ : κ₁ = κ₂ := by
    ext x
    have hx := h x x
    simp only [ibracket_apply, lie_self, sub_self, map_zero, add_zero, zero_add, hs] at hx
    exact add_right_cancel hx
  exact ⟨hκ, hlam, hs⟩

end Model

section Reconstruction

variable {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- The reconstructed `κ`-endomorphism on `TangentFibre K P o` extracted from the diagonal of
`ibracket`: `κ(a) = toTangent o {ofTangent o a, ofTangent o a} - toTangent o {o, o}`. -/
def reconstructKappa (o : P) : TangentFibre K P o →ₗ[K] TangentFibre K P o :=
  (TangentFibre.toVectorLinearEquiv o).symm.toLinearMap.comp
    ((ibracketDiag K P o).linear.comp (TangentFibre.toVectorLinearEquiv o).toLinearMap)

/-- The reconstructed `lam`-endomorphism on `TangentFibre K P o`:
`lam(b) = toTangent o (ibracket o (ofTangent o b)) - toTangent o {o, o}`. -/
def reconstructLam (o : P) : TangentFibre K P o →ₗ[K] TangentFibre K P o :=
  (TangentFibre.toVectorLinearEquiv o).symm.toLinearMap.comp
    ((ibracketRight (K := K) o).linear.comp (TangentFibre.toVectorLinearEquiv o).toLinearMap)

/-- The reconstructed constant element `s = toTangent o {o, o}` in `TangentFibre K P o`. -/
def reconstructS (o : P) : TangentFibre K P o :=
  toTangent o (ibracket (K := K) o o)

@[simp, grind =] theorem reconstructKappa_apply (o : P) (a : TangentFibre K P o) :
    reconstructKappa (K := K) o a =
      toTangent o (ibracket (K := K) (ofTangent o a) (ofTangent o a)) -
        toTangent o (ibracket (K := K) o o) := by
  apply (TangentFibre.toVectorLinearEquiv (K := K) o).injective
  simp [reconstructKappa]

@[simp, grind =] theorem reconstructLam_apply (o : P) (b : TangentFibre K P o) :
    reconstructLam (K := K) o b =
      toTangent o (ibracket (K := K) o (ofTangent o b)) -
        toTangent o (ibracket (K := K) o o) := by
  apply (TangentFibre.toVectorLinearEquiv (K := K) o).injective
  simp [reconstructLam]

private theorem reconstruct_mu_decomp (o : P) (a b : TangentFibre K P o) :
    toTangent (K := K) o (ibracket (K := K) (ofTangent o a) (ofTangent o b)) =
      ⁅a, b⁆ + (reconstructKappa (K := K) o a - reconstructLam (K := K) o a) +
        reconstructLam (K := K) o b + reconstructS (K := K) o := by
  have hdiag := ibracket_self_eq (K := K) o (ofTangent o a)
  have hκ : reconstructKappa (K := K) o a - reconstructLam (K := K) o a =
      toTangent o (ibracket (K := K) (ofTangent o a) o) -
        toTangent o (ibracket (K := K) o o) := by
    rw [reconstructKappa_apply, reconstructLam_apply, hdiag, TangentFibre.toTangent_vsub_vadd]
    abel
  rw [hκ, reconstructLam_apply, reconstructS, TangentFibre.bracket_def]; abel

/-- For every Lie affgebra `P` and origin `o : P`, `(reconstructKappa o, reconstructLam o)` is a
generalized derivation pair on the tangent Lie algebra `TangentFibre K P o`. -/
theorem reconstruct_isGenDerivPair (o : P) :
    IsGenDerivPair K (reconstructKappa (K := K) o) (reconstructLam (K := K) o) := by
  let T := toTangent (K := K) o
  let F := ofTangent (K := K) o
  let μ : TangentFibre K P o → TangentFibre K P o :=
    fun x ↦ reconstructKappa (K := K) o x - reconstructLam (K := K) o x
  let lmap := reconstructLam (K := K) o
  let s := reconstructS (K := K) o
  have hdec : ∀ u v : TangentFibre K P o,
      ibracket (K := K) (F u) (F v) = F (⁅u, v⁆ + μ u + lmap v + s) := fun u v ↦ by
    rw [← ofTangent_toTangent (K := K) o (ibracket (K := K) (F u) (F v))]
    exact congrArg F (reconstruct_mu_decomp o u v)
  have hj_id : ∀ x y z : TangentFibre K P o,
      (T (ibracket (K := K) (F x) (ibracket (K := K) (F y) (F z))) -
        T (ibracket (K := K) (F x) (ibracket (K := K) (F x) (F x)))) +
      (T (ibracket (K := K) (F y) (ibracket (K := K) (F z) (F x))) -
        T (ibracket (K := K) (F y) (ibracket (K := K) (F y) (F y)))) +
      (T (ibracket (K := K) (F z) (ibracket (K := K) (F x) (F y))) -
        T (ibracket (K := K) (F z) (ibracket (K := K) (F z) (F z)))) = 0 := fun x y z ↦ by
    have hj := sub_eq_zero.mpr <| congrArg T
      (ibracket_jacobi (K := K) (F x) (F y) (F z))
    simp only [T, TangentFibre.toTangent_vsub_vadd] at hj
    convert hj using 1; abel
  have hterm : ∀ u v w : TangentFibre K P o,
      T (ibracket (K := K) (F u) (ibracket (K := K) (F v) (F w))) -
        T (ibracket (K := K) (F u) (ibracket (K := K) (F u) (F u))) =
      ⁅u, ⁅v, w⁆⁆ + ⁅u, μ v⁆ + ⁅u, lmap w⁆ - ⁅u, μ u + lmap u⁆ +
        lmap ⁅v, w⁆ + lmap (μ v - μ u) + lmap (lmap w - lmap u) := fun u v w ↦ by
    have hvw := hdec v w
    have huu : ibracket (K := K) (F u) (F u) = F (μ u + lmap u + s) := by
      simpa only [lie_self, zero_add] using hdec u u
    simp only [T, F] at hvw huu ⊢
    rw [hvw, huu, reconstruct_mu_decomp, reconstruct_mu_decomp]
    simp only [μ, lie_add, map_add, map_sub]; abel
  have hzL : ∀ v : TangentFibre K P o, ⁅(0 : TangentFibre K P o), v⁆ = 0 := fun _ ↦ zero_lie _
  have hzR : ∀ u : TangentFibre K P o, ⁅u, (0 : TangentFibre K P o)⁆ = 0 := fun _ ↦ lie_zero _
  have hμ0 : μ 0 = 0 := by simp [μ]
  have hdiag : ∀ u : TangentFibre K P o, ⁅u, μ u + lmap u⁆ = 0 := fun u ↦ by
    have h0 := hj_id 0 u 0
    rw [hterm 0 u 0, hterm u 0 0, hterm 0 0 u] at h0
    simp only [hμ0, map_zero, hzL, hzR, zero_add, add_zero, zero_sub, sub_zero, map_neg] at h0
    have hneg : -⁅u, μ u + lmap u⁆ = 0 := by convert h0 using 1; abel
    exact neg_eq_zero.mp hneg
  intro a b
  have h0 := hj_id a b 0
  rw [hterm a b 0, hterm b 0 a, hterm 0 a b] at h0
  simp only [hμ0, map_zero, hzL, hzR, zero_add, add_zero, zero_sub, sub_zero, hdiag,
    map_sub, map_neg] at h0
  have h0' : ⁅a, μ b⁆ + ⁅b, lmap a⁆ + lmap ⁅a, b⁆ = 0 := by convert h0 using 1; abel
  dsimp only [μ] at h0'
  rw [lie_sub, ← lie_skew b (lmap a)] at h0'
  rw [← sub_eq_zero]; convert h0' using 1; abel

/-- Converse reconstruction theorem: every Lie affgebra `P` with chosen origin `o : P` is
isomorphic as a Lie affgebra to `Model K (TangentFibre K P o) (reconstructKappa o)
(reconstructLam o) (reconstruct_isGenDerivPair o) (reconstructS o)`. -/
def reconstructEquiv (o : P) :
    Equiv K P
      (Model K (TangentFibre K P o) (reconstructKappa (K := K) o) (reconstructLam (K := K) o)
        (reconstruct_isGenDerivPair (K := K) o) (reconstructS (K := K) o)) where
  toFun p := Model.ofVal (toTangent o p)
  invFun x := ofTangent o (Model.val x)
  left_inv p := by simp
  right_inv x := by simp
  linear := (TangentFibre.toVectorLinearEquiv o).symm
  map_vadd' p v := by
    apply Model.ext
    apply (TangentFibre.toVectorLinearEquiv (K := K) o).injective
    change (TangentFibre.toVectorLinearEquiv (K := K) o) (toTangent o (v +ᵥ p)) =
      (TangentFibre.toVectorLinearEquiv (K := K) o)
        ((TangentFibre.toVectorLinearEquiv (K := K) o).symm v + toTangent o p)
    simp [vadd_vsub_assoc]
  map_ibracket' a b := by
    apply Model.ext
    change toTangent (K := K) o (ibracket (K := K) a b) =
      ⁅toTangent o a, toTangent o b⁆ + reconstructKappa o (toTangent o a) +
        reconstructLam o (toTangent o b - toTangent o a) + reconstructS o
    have h := reconstruct_mu_decomp (K := K) o (toTangent o a) (toTangent o b)
    simp only [ofTangent_toTangent, map_sub] at h ⊢
    rw [h]; abel

@[simp, grind =] theorem reconstructEquiv_apply (o p : P) :
    reconstructEquiv (K := K) o p = Model.ofVal (toTangent o p) := by rfl

@[simp, grind =] theorem reconstructEquiv_symm_apply (o : P)
    (x : Model K (TangentFibre K P o) (reconstructKappa (K := K) o) (reconstructLam (K := K) o)
      (reconstruct_isGenDerivPair (K := K) o) (reconstructS (K := K) o)) :
    (reconstructEquiv (K := K) o).symm x = ofTangent o (Model.val x) := by
  apply (reconstructEquiv (K := K) o).toAffineEquiv.injective
  rw [Equiv.coe_toAffineEquiv, Equiv.apply_symm_apply, reconstructEquiv_apply]
  simp

end Reconstruction

/-! ### Section 3: Homomorphisms, Isomorphisms, and Subaffgebras of Models -/

namespace Model

section Morphisms

variable {K g g' : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] [LieRing g'] [LieAlgebra K g']
  {κ lam : g →ₗ[K] g} {hpair : IsGenDerivPair K κ lam} {s : g}
  {κ' lam' : g' →ₗ[K] g'} {hpair' : IsGenDerivPair K κ' lam'} {s' : g'}

/-- Characterization of Lie affgebra homomorphisms between model Lie affgebras
`a(g; κ, lam, s) → a(g'; κ', lam', s')`. -/
theorem isHom_iff
    (φ : Model K g κ lam hpair s → Model K g' κ' lam' hpair' s') :
    (∃ Φ : Hom K (Model K g κ lam hpair s) (Model K g' κ' lam' hpair' s'), ⇑Φ = φ) ↔
      ∃ (ψ : g →ₗ⁅K⁆ g') (q' : g'),
        (∀ a : g, val (φ (ofVal a)) = ψ a + q') ∧
        ψ.toLinearMap.comp κ = κ'.comp ψ.toLinearMap ∧
        ψ.toLinearMap.comp lam = (LieAlgebra.ad K g' q' + lam').comp ψ.toLinearMap ∧
        ψ s = s' - q' + κ' q' := by
  constructor
  · rintro ⟨Φ, rfl⟩
    let q' : g' := val (Φ (ofVal 0))
    let lin : g →ₗ[K] g' := Φ.toAffineMap.linear
    have hval : ∀ a : g, val (Φ (ofVal a)) = lin a + q' := fun a ↦ by
      have ha : (ofVal a : Model K g κ lam hpair s) =
          a +ᵥ (ofVal 0 : Model K g κ lam hpair s) := by simp
      rw [ha, ← Hom.coe_toAffineMap Φ, Φ.toAffineMap.map_vadd]; rfl
    have hbr : ∀ a b : g,
        lin (⁅a, b⁆ + κ a + lam (b - a) + s) + q' =
          ⁅lin a + q', lin b + q'⁆ + κ' (lin a + q') + lam' (lin b - lin a) + s' := fun a b ↦ by
      have hb := congrArg Model.val (Φ.map_ibracket (ofVal a) (ofVal b))
      change val (Φ (ofVal (⁅a, b⁆ + κ a + lam (b - a) + s))) =
        val (ibracket (K := K) (Φ (ofVal a)) (Φ (ofVal b))) at hb
      rw [hval, ← ofVal_val (Φ (ofVal a)), ← ofVal_val (Φ (ofVal b)), ibracket_apply, hval,
        hval] at hb
      simpa only [add_sub_add_right_eq_sub] using hb
    have hs : lin s = s' - q' + κ' q' := by
      have h00 := hbr 0 0
      simp only [lie_self, map_zero, sub_self, zero_add, add_zero] at h00
      rw [← eq_sub_iff_add_eq] at h00; rw [h00]; abel
    have hlam : lin.comp lam = (LieAlgebra.ad K g' q' + lam').comp lin := by
      ext b
      have h0b := hbr 0 b
      simp only [zero_lie, map_zero, sub_zero, zero_add, lie_add, lie_self, add_zero] at h0b
      have h0b' : lin (lam b) + (lin s + q') =
          ⁅q', lin b⁆ + lam' (lin b) + (κ' q' + s') := by
        calc lin (lam b) + (lin s + q') = lin (lam b + s) + q' := by rw [map_add]; abel
          _ = ⁅q', lin b⁆ + lam' (lin b) + (κ' q' + s') := by rw [h0b]; abel
      have hconst : lin s + q' = κ' q' + s' := by rw [hs]; abel
      rw [hconst] at h0b'
      have hres := add_right_cancel h0b'
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, LieHom.coe_toLinearMap,
        LieAlgebra.ad_apply] using hres
    have hκ : lin.comp κ = κ'.comp lin := by
      ext a
      have haa := hbr a a
      simp only [lie_self, sub_self, map_zero, add_zero, zero_add] at haa
      have hconst : lin s + q' = κ' q' + s' := by rw [hs]; abel
      have haa' : lin (κ a) + (lin s + q') = κ' (lin a) + (κ' q' + s') := by
        calc lin (κ a) + (lin s + q') = lin (κ a + s) + q' := by rw [map_add]; abel
          _ = κ' (lin a + q') + s' := haa
          _ = κ' (lin a) + (κ' q' + s') := by rw [map_add]; abel
      rw [hconst] at haa'
      exact add_right_cancel haa'
    have hlie : ∀ {a b : g}, lin ⁅a, b⁆ = ⁅lin a, lin b⁆ := fun {a b} ↦ by
      have hab := hbr a b
      have hlam_eq : lin (lam (b - a)) = ⁅q', lin b - lin a⁆ + lam' (lin b - lin a) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hlam (b - a)
      have hκ_eq : lin (κ a) = κ' (lin a) := LinearMap.congr_fun hκ a
      simp only [map_add, lie_add, add_lie, lie_self, add_zero] at hab
      rw [← lie_skew (lin a) q', hκ_eq, hlam_eq, hs, lie_sub] at hab
      rw [← sub_eq_zero]
      calc lin ⁅a, b⁆ - ⁅lin a, lin b⁆
        _ = (lin ⁅a, b⁆ + κ' (lin a) + (⁅q', lin b⁆ - ⁅q', lin a⁆ + lam' (lin b - lin a)) +
              (s' - q' + κ' q') + q') -
            (⁅lin a, lin b⁆ + ⁅q', lin b⁆ + -⁅q', lin a⁆ +
              (κ' (lin a) + κ' q') + lam' (lin b - lin a) + s') := by abel
        _ = 0 := by rw [hab, sub_self]
    refine ⟨{ lin with map_lie' := hlie }, q', hval, hκ, hlam, hs⟩
  · rintro ⟨ψ, q', hφ, hκ, hlam, hs⟩
    refine ⟨{
      toFun := fun x ↦ ofVal (ψ (val x) + q')
      linear := ψ.toLinearMap
      map_vadd' := fun x v ↦ by
        apply ext
        change ψ (v + val x) + q' = ψ v + (ψ (val x) + q')
        rw [map_add]; abel
      map_ibracket' := fun x y ↦ by
        apply ext
        change ψ (⁅val x, val y⁆ + κ (val x) + lam (val y - val x) + s) + q' =
          ⁅ψ (val x) + q', ψ (val y) + q'⁆ + κ' (ψ (val x) + q') +
            lam' ((ψ (val y) + q') - (ψ (val x) + q')) + s'
        have hκ_eq : ψ (κ (val x)) = κ' (ψ (val x)) := LinearMap.congr_fun hκ (val x)
        have hlam_eq : ψ (lam (val y - val x)) =
            ⁅q', ψ (val y - val x)⁆ + lam' (ψ (val y - val x)) := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun hlam (val y - val x)
        simp only [map_add, ψ.map_lie]
        rw [hκ_eq, hlam_eq, hs, map_sub ψ (val y) (val x)]
        simp only [lie_add, add_lie, lie_sub, lie_self, add_zero, add_sub_add_right_eq_sub,
          map_sub, ← lie_skew (ψ (val x)) q']
        abel }, funext fun x ↦ by
      apply ext
      have hx := hφ (val x)
      change val (ofVal (ψ (val x) + q')) = val (φ x)
      rw [← ofVal_val x] at hx ⊢; exact hx.symm⟩

/-- Characterization of isomorphisms between model Lie affgebras
`a(g; κ, lam, s) ≃ a(g'; κ', lam', s')`. -/
theorem nonempty_equiv_iff :
    Nonempty (Equiv K (Model K g κ lam hpair s) (Model K g' κ' lam' hpair' s')) ↔
      ∃ (Ψ : g ≃ₗ⁅K⁆ g') (q : g),
        κ' = Ψ.toLinearMap.comp (κ.comp Ψ.symm.toLinearMap) ∧
        lam' = Ψ.toLinearMap.comp ((lam - LieAlgebra.ad K g q).comp Ψ.symm.toLinearMap) ∧
        s' = Ψ (s + q - κ q) := by
  constructor
  · rintro ⟨Φ⟩
    have hhom : ∃ F : Hom K (Model K g κ lam hpair s) (Model K g' κ' lam' hpair' s'),
        ⇑F = ⇑Φ := ⟨Φ.toHom, by ext x; simp⟩
    obtain ⟨ψ, q', hval, hκ, hlam, hs⟩ := (isHom_iff (⇑Φ)).mp hhom
    have hlin : Φ.toAffineEquiv.linear.toLinearMap = ψ.toLinearMap := by
      ext v
      have hv := hval v
      have h0 := hval 0
      simp only [map_zero, zero_add] at h0
      have hv' : val (Φ (v +ᵥ (ofVal 0 : Model K g κ lam hpair s))) =
          Φ.toAffineEquiv.linear v + val (Φ (ofVal 0)) := by
        rw [← Equiv.coe_toAffineEquiv Φ, Φ.toAffineEquiv.map_vadd]; rfl
      rw [vadd_ofVal, add_zero] at hv'
      rw [hv', h0] at hv
      exact add_right_cancel hv
    let Ψ : g ≃ₗ⁅K⁆ g' :=
      { Φ.toAffineEquiv.linear with
        map_lie' := fun {a b} ↦ by
          have ha : Φ.toAffineEquiv.linear a = ψ a := LinearMap.congr_fun hlin a
          have hb : Φ.toAffineEquiv.linear b = ψ b := LinearMap.congr_fun hlin b
          have hab : Φ.toAffineEquiv.linear ⁅a, b⁆ = ψ ⁅a, b⁆ := LinearMap.congr_fun hlin ⁅a, b⁆
          change Φ.toAffineEquiv.linear ⁅a, b⁆ =
            ⁅Φ.toAffineEquiv.linear a, Φ.toAffineEquiv.linear b⁆
          rw [ha, hb, hab, ψ.map_lie] }
    let q : g := Ψ.symm q'
    have hq' : Ψ q = q' := Ψ.apply_symm_apply q'
    have hΨlin : Ψ.toLinearMap = ψ.toLinearMap := hlin
    have hκ' : κ' = Ψ.toLinearMap.comp (κ.comp Ψ.symm.toLinearMap) := by
      ext y
      have h := LinearMap.congr_fun hκ (Ψ.symm y)
      simp only [LinearMap.comp_apply, ← hΨlin] at h ⊢
      have h' : Ψ (κ (Ψ.symm y)) = κ' (Ψ (Ψ.symm y)) := h
      rw [Ψ.apply_symm_apply] at h'; exact h'.symm
    have hlam' :
        lam' = Ψ.toLinearMap.comp ((lam - LieAlgebra.ad K g q).comp Ψ.symm.toLinearMap) := by
      ext y
      have h := LinearMap.congr_fun hlam (Ψ.symm y)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LieHom.coe_toLinearMap, LieAlgebra.ad_apply] at h ⊢
      have heq : ψ (lam (Ψ.symm y)) = ⁅q', ψ (Ψ.symm y)⁆ + lam' (ψ (Ψ.symm y)) := h
      have hψeq : ∀ z : g, ψ z = Ψ z := fun z ↦ (LinearMap.congr_fun hΨlin z).symm
      rw [hψeq, hψeq, Ψ.apply_symm_apply, ← hq'] at heq
      have hlie : Ψ ⁅q, Ψ.symm y⁆ = ⁅Ψ q, Ψ (Ψ.symm y)⁆ := Ψ.map_lie q (Ψ.symm y)
      rw [Ψ.apply_symm_apply y] at hlie
      calc lam' y = Ψ (lam (Ψ.symm y)) - ⁅Ψ q, y⁆ := eq_sub_of_add_eq' heq.symm
        _ = Ψ (lam (Ψ.symm y)) - Ψ ⁅q, Ψ.symm y⁆ := by rw [← hlie]
        _ = Ψ (lam (Ψ.symm y) - ⁅q, Ψ.symm y⁆) := by rw [map_sub]
    have hs' : s' = Ψ (s + q - κ q) := by
      have h := hs
      have hψs : ψ s = Ψ s := (LinearMap.congr_fun hΨlin s).symm
      rw [hψs, ← hq'] at h
      have hκq : κ' (Ψ q) = Ψ (κ q) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hκ' (Ψ q)
      rw [hκq] at h
      calc s' = Ψ s + Ψ q - Ψ (κ q) := by rw [← sub_eq_zero]; rw [h]; abel
        _ = Ψ (s + q - κ q) := by simp [map_add, map_sub]
    exact ⟨Ψ, q, hκ', hlam', hs'⟩
  · rintro ⟨Ψ, q, hκ, hlam, hs⟩
    have hκ_comp : Ψ.toLinearMap.comp κ = κ'.comp Ψ.toLinearMap := by
      ext x; rw [hκ]; simp
    have hlam_comp :
        Ψ.toLinearMap.comp lam = (LieAlgebra.ad K g' (Ψ q) + lam').comp Ψ.toLinearMap := by
      ext x; rw [hlam]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LieHom.coe_toLinearMap, LieAlgebra.ad_apply]
      change Ψ (lam x) = ⁅Ψ q, Ψ x⁆ + Ψ (lam (Ψ.symm (Ψ x)) - ⁅q, Ψ.symm (Ψ x)⁆)
      rw [Ψ.symm_apply_apply, map_sub, Ψ.map_lie]; abel
    have hs_eq : Ψ s = s' - Ψ q + κ' (Ψ q) := by
      have hκq : κ' (Ψ q) = Ψ (κ q) := (LinearMap.congr_fun hκ_comp q).symm
      rw [hs, hκq, map_sub, map_add]; abel
    have hhom := (isHom_iff (fun x : Model K g κ lam hpair s ↦
      (ofVal (Ψ (val x) + Ψ q) : Model K g' κ' lam' hpair' s'))).mpr
        ⟨Ψ.toLieHom, Ψ q, fun _ ↦ rfl, hκ_comp, hlam_comp, hs_eq⟩
    obtain ⟨Φ, hΦ⟩ := hhom
    have hlin_eq : Φ.toAffineMap.linear = Ψ.toLinearEquiv.toLinearMap := by
      ext v
      have hv := congrArg Model.val (congrFun hΦ (ofVal v))
      have h0 := congrArg Model.val (congrFun hΦ (ofVal 0))
      have hv' : val (Φ (v +ᵥ (ofVal 0 : Model K g κ lam hpair s))) =
          Φ.toAffineMap.linear v + val (Φ (ofVal 0 : Model K g κ lam hpair s)) := by
        rw [← Hom.coe_toAffineMap Φ, Φ.toAffineMap.map_vadd]; rfl
      rw [vadd_ofVal, add_zero] at hv'
      rw [hv', h0, val_ofVal, val_ofVal, val_ofVal, map_zero, zero_add] at hv
      exact add_right_cancel hv
    refine ⟨{
      toFun := Φ
      invFun := fun y ↦ ofVal (Ψ.symm (val y) - q)
      left_inv := fun x ↦ by
        apply ext
        have hx : val (Φ x) = Ψ (val x) + Ψ q :=
          congrArg Model.val (congrFun hΦ x)
        change val (ofVal (Ψ.symm (val (Φ x)) - q)) = val x
        rw [val_ofVal, hx, map_add, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
        abel
      right_inv := fun y ↦ by
        apply ext
        have hy : val (Φ (ofVal (Ψ.symm (val y) - q))) = Ψ (Ψ.symm (val y) - q) + Ψ q :=
          congrArg Model.val (congrFun hΦ (ofVal (Ψ.symm (val y) - q)))
        change val (Φ (ofVal (Ψ.symm (val y) - q))) = val y
        rw [hy, map_sub, Ψ.apply_symm_apply]; abel
      linear := Ψ.toLinearEquiv
      map_vadd' := fun x v ↦ by
        have hv : Φ (v +ᵥ x) = Φ.toAffineMap.linear v +ᵥ Φ x := by
          rw [← Hom.coe_toAffineMap Φ, Φ.toAffineMap.map_vadd]
        change Φ (v +ᵥ x) = Ψ.toLinearEquiv v +ᵥ Φ x
        rw [hv, hlin_eq]; rfl
      map_ibracket' := Φ.map_ibracket }⟩

end Morphisms

section Subaffgebra

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] {κ lam : g →ₗ[K] g}
  {hpair : IsGenDerivPair K κ lam} {s : g}

/-- Characterization of nonempty Lie subaffgebras of the model Lie affgebra
`a(g; κ, lam, s)`. -/
theorem isSubaffgebra_iff (B : AffineSubspace K (Model K g κ lam hpair s)) [Nonempty B] :
    IsSubaffgebra K B ↔
      ∃ (a : g) (h : LieSubalgebra K g),
        B = AffineSubspace.mk' (ofVal a) h.toSubmodule ∧
        κ a + s - a ∈ h ∧
        (∀ x ∈ h, κ x ∈ h) ∧
        (∀ x ∈ h, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) := by
  rw [Affgebra.isSubaffgebra_iff]
  constructor
  · intro hB
    obtain ⟨p₀, hp₀⟩ := ‹Nonempty B›
    let a : g := val p₀
    have haB : (ofVal a : Model K g κ lam hpair s) ∈ B := by simpa [a] using hp₀
    have hmem_dir : ∀ v : g, v ∈ B.direction ↔ (ofVal (a + v) : Model K g κ lam hpair s) ∈ B :=
      fun v ↦ by
        rw [← AffineSubspace.mk'_eq haB, AffineSubspace.mem_mk']
        simp [vsub_eq]
    have hdiag_mem : κ a + s - a ∈ B.direction := by
      have h1 := hB (ofVal a) haB (ofVal a) haB
      rw [← AffineSubspace.mk'_eq haB, AffineSubspace.mem_mk'] at h1
      simpa [vsub_eq, lie_self] using h1
    have hκ_mem : ∀ x ∈ B.direction, κ x ∈ B.direction := fun x hx ↦ by
      have hax : (ofVal (a + x) : Model K g κ lam hpair s) ∈ B := (hmem_dir x).mp hx
      have hsub := B.vsub_mem_direction (hB (ofVal (a + x)) hax (ofVal (a + x)) hax)
        (hB (ofVal a) haB (ofVal a) haB)
      simpa [vsub_eq, lie_self] using hsub
    have hlam_mem : ∀ x ∈ B.direction,
        (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ B.direction := fun x hx ↦ by
      have hax : (ofVal (a + x) : Model K g κ lam hpair s) ∈ B := (hmem_dir x).mp hx
      have hsub := B.vsub_mem_direction (hB (ofVal a) haB (ofVal (a + x)) hax)
        (hB (ofVal a) haB (ofVal a) haB)
      have heq : ibracket (K := K) (ofVal a : Model K g κ lam hpair s) (ofVal (a + x)) -ᵥ
          ibracket (K := K) (ofVal a : Model K g κ lam hpair s) (ofVal a) =
          lam x + ⁅a, x⁆ := by
        simp only [vsub_eq, ibracket_apply, lie_add, lie_self, zero_add, add_sub_cancel_left,
          sub_self, map_zero]
        abel
      rw [heq] at hsub
      simpa [add_comm] using hsub
    have hlie_mem : ∀ {x y : g}, x ∈ B.direction → y ∈ B.direction → ⁅x, y⁆ ∈ B.direction :=
      fun {x y} hx hy ↦ by
        have hax : (ofVal (a + x) : Model K g κ lam hpair s) ∈ B := (hmem_dir x).mp hx
        have hay : (ofVal (a + y) : Model K g κ lam hpair s) ∈ B := (hmem_dir y).mp hy
        have h1 := B.vsub_mem_direction (hB (ofVal (a + x)) hax (ofVal (a + y)) hay)
          (hB (ofVal (a + x)) hax (ofVal a) haB)
        have h2 := B.vsub_mem_direction (hB (ofVal a) haB (ofVal (a + y)) hay)
          (hB (ofVal a) haB (ofVal a) haB)
        have h3 := B.direction.sub_mem h1 h2
        have heq :
            (ibracket (K := K) (ofVal (a + x) : Model K g κ lam hpair s) (ofVal (a + y)) -ᵥ
              ibracket (K := K) (ofVal (a + x) : Model K g κ lam hpair s) (ofVal a)) -
            (ibracket (K := K) (ofVal a : Model K g κ lam hpair s) (ofVal (a + y)) -ᵥ
              ibracket (K := K) (ofVal a : Model K g κ lam hpair s) (ofVal a)) = ⁅x, y⁆ := by
          simp only [vsub_eq, ibracket_apply, add_lie, lie_add, lie_self, add_zero, zero_add,
            add_sub_cancel_left, sub_self, map_zero, sub_add_eq_sub_sub, zero_sub, map_sub,
            map_neg]
          abel
        rw [heq] at h3; exact h3
    let h : LieSubalgebra K g := { B.direction with lie_mem' := hlie_mem }
    exact ⟨a, h, (AffineSubspace.mk'_eq haB).symm, hdiag_mem, hκ_mem, hlam_mem⟩
  · rintro ⟨a, h, hB, hs, hκ, hlam⟩ p₁ hp₁ p₂ hp₂
    rw [hB, AffineSubspace.mem_mk', vsub_eq, val_ofVal] at hp₁ hp₂ ⊢
    let x := val p₁ - a
    let y := val p₂ - a
    have hx : x ∈ h := hp₁
    have hy : y ∈ h := hp₂
    have hp₁' : val p₁ = a + x := by simp [x]
    have hp₂' : val p₂ = a + y := by simp [y]
    have hexp : val (ibracket (K := K) p₁ p₂) - a =
        ⁅x, y⁆ + κ x + (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) y -
          (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x + (κ a + s - a) := by
      rw [← ofVal_val p₁, ← ofVal_val p₂, ibracket_apply, hp₁', hp₂']
      simp only [LinearMap.add_apply, LieAlgebra.ad_apply, add_lie,
        lie_add, lie_self, zero_add, add_sub_add_left_eq_sub, map_add, map_sub,
        ← lie_skew a x]
      abel
    rw [hexp]
    exact h.add_mem (h.sub_mem (h.add_mem (h.add_mem (h.lie_mem hx hy) (hκ x hx))
      (hlam y hy)) (hlam x hx)) hs

/-- Every nonempty Lie subaffgebra `B = AffineSubspace.mk' (ofVal a) h.toSubmodule` of
`Model K g κ lam hpair s` is isomorphic as a Lie affgebra to
`Model K h κ_h (lam + ad a)_h hpair_h ⟨κ a + s - a, hs⟩`. -/
def subaffgebraEquiv (B : AffineSubspace K (Model K g κ lam hpair s)) (a : g)
    (h : LieSubalgebra K g) (hB : B = AffineSubspace.mk' (ofVal a) h.toSubmodule)
    (hs : κ a + s - a ∈ h) (hκ : ∀ x ∈ h, κ x ∈ h)
    (hlam : ∀ x ∈ h, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) :
    let _ : Nonempty B := ⟨⟨ofVal a, by rw [hB, AffineSubspace.mem_mk']; simp⟩⟩
    let hsub : IsSubaffgebra K B :=
      (isSubaffgebra_iff B).mpr ⟨a, h, hB, hs, hκ, hlam⟩
    let κ_h : h →ₗ[K] h := κ.restrict fun x hx ↦ hκ x hx
    let lam_h : h →ₗ[K] h :=
      (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)).restrict fun x hx ↦ hlam x hx
    have hpair_h : IsGenDerivPair K κ_h lam_h := by
      intro u v
      apply Subtype.ext
      have h1 := (hpair.add_ad a) u.val v.val
      simp only [κ_h, lam_h, LinearMap.add_apply, LieAlgebra.ad_apply] at h1 ⊢
      exact h1
    @Equiv K B.direction h B (Model K h κ_h lam_h hpair_h ⟨κ a + s - a, hs⟩)
      _ _ _ _ _ _ _ hsub.affgebra inferInstance := by
  let _ : Nonempty B := ⟨⟨ofVal a, by rw [hB, AffineSubspace.mem_mk']; simp⟩⟩
  let hsub : IsSubaffgebra K B := (isSubaffgebra_iff B).mpr ⟨a, h, hB, hs, hκ, hlam⟩
  let κ_h : h →ₗ[K] h := κ.restrict fun x hx ↦ hκ x hx
  let lam_h : h →ₗ[K] h :=
    (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)).restrict fun x hx ↦ hlam x hx
  have hpair_h : IsGenDerivPair K κ_h lam_h := by
    intro u v
    apply Subtype.ext
    have h1 := (hpair.add_ad a) u.val v.val
    simp only [κ_h, lam_h, LinearMap.add_apply, LieAlgebra.ad_apply] at h1 ⊢
    exact h1
  let _ := hsub.affgebra
  have hdir : B.direction = h.toSubmodule := by rw [hB, AffineSubspace.direction_mk']
  let lin : B.direction ≃ₗ[K] h := LinearEquiv.ofEq B.direction h.toSubmodule hdir
  refine {
    toFun := fun p ↦ Model.ofVal ⟨val p.val - a, by
      have hp : p.val ∈ AffineSubspace.mk' (ofVal a) h.toSubmodule := hB ▸ p.property
      rw [AffineSubspace.mem_mk', vsub_eq] at hp; exact hp⟩
    invFun := fun x ↦ ⟨ofVal (a + (Model.val x).val), by
      have hx : (ofVal (a + (Model.val x).val) : Model K g κ lam hpair s) ∈
          AffineSubspace.mk' (ofVal a) h.toSubmodule := by
        rw [AffineSubspace.mem_mk', vsub_eq]; simp
      exact hB ▸ hx⟩
    left_inv := fun p ↦ by apply Subtype.ext; apply Model.ext; simp
    right_inv := fun x ↦ by apply Model.ext; apply Subtype.ext; simp
    linear := lin
    map_vadd' := fun p v ↦ by
      apply Model.ext; apply Subtype.ext
      change (v.val + val p.val) - a = v.val + (val p.val - a)
      abel
    map_ibracket' := fun p₁ p₂ ↦ by
      apply Model.ext; apply Subtype.ext
      let x := val p₁.val - a
      let y := val p₂.val - a
      have hp₁' : val p₁.val = a + x := by simp [x]
      have hp₂' : val p₂.val = a + y := by simp [y]
      have hcoe : (ibracket (K := K) p₁ p₂).val = ibracket (K := K) p₁.val p₂.val :=
        IsSubaffgebra.coe_ibracket _ p₁ p₂
      change val (ibracket (K := K) p₁ p₂).val - a =
        ⁅x, y⁆ + κ x + (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) (y - x) + (κ a + s - a)
      rw [hcoe, ← ofVal_val p₁.val, ← ofVal_val p₂.val, ibracket_apply, hp₁', hp₂']
      simp only [LinearMap.add_apply, LieAlgebra.ad_apply, add_lie,
        lie_add, lie_self, zero_add, add_sub_add_left_eq_sub, map_add, map_sub,
        ← lie_skew a x]
      abel }

end Subaffgebra

end Model

end Affgebra

end LieAlgebra
