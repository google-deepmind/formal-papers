module

public import PaperLib.Topology.Constructions.Sym.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Topology.Instances.Rat

import Mathlib.Tactic.FinCases

/-!
# Coordinate-Permutation Setoids and Universal Descent on Symmetric Powers

This module develops universal permutation descent on the canonical `n`-th symmetric power
`Sym X n` (equipped with the quotient topology coinduced along `Sym.ofFn : (Fin n → X) → Sym X n`
from `TauCeti.Topology.Sym.Basic` and `PaperLib.Topology.Constructions.Sym.Basic`).

1. **Coordinate-permutation setoid and computable universal descent**:
   we define `PaperLib.Sym.permSetoid n X` on `Fin n → X` by `∃ σ : Equiv.Perm (Fin n), y = x ∘ σ`,
   identify it with `MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → X)`
   (`PaperLib.Sym.permSetoid_eq_orbitRel`), construct computable unary and binary universal descent
   maps `PaperLib.Sym.liftOfFn` and `PaperLib.Sym.liftOfFn₂` along `Sym.ofFn`, and build the
   canonical quotient equivalence
   `PaperLib.Sym.quotientPermEquiv : Quotient (PaperLib.Sym.permSetoid n X) ≃ Sym X n`.
2. **Continuous permutation descent, quotient homeomorphism, and compact preimages**:
   we package coordinate precomposition as `PaperLib.Sym.compPermHomeomorph`, prove continuity of
   unary and binary permutation descent (`PaperLib.Sym.continuous_liftOfFn`,
   `PaperLib.Sym.continuous_liftOfFn₂`), upgrade `PaperLib.Sym.quotientPermEquiv` to
   `PaperLib.Sym.quotientPermHomeomorph`, establish the compact-preimage criterion
   `PaperLib.Sym.isCompact_iff_isCompact_preimage_ofFn`, and provide domain-authentic rational
   witnesses `PaperLib.Sym.continuous_liftOfFn_rat_sum_two` and
   `PaperLib.Sym.not_exists_descent_fst_rat_two`.

## Main definitions

- `PaperLib.Sym.permSetoid`: coordinate-permutation setoid on `Fin n → X`.
- `PaperLib.Sym.liftOfFn`, `PaperLib.Sym.liftOfFn₂`: computable unary and binary universal descent
  across `Sym.ofFn`.
- `PaperLib.Sym.quotientPermEquiv`, `PaperLib.Sym.quotientPermHomeomorph`,
  `PaperLib.Sym.compPermHomeomorph`: set-theoretic and topological identifications
  `Quotient (PaperLib.Sym.permSetoid n X) ≃ₜ Sym X n` and coordinate precomposition homeomorphisms.

## Main results

- `PaperLib.Sym.permSetoid_r_iff`, `PaperLib.Sym.permSetoid_eq_orbitRel`: characterization of the
  coordinate-permutation setoid and identification with the `(Equiv.Perm (Fin n))ᵈᵐᵃ` orbit
  relation.
- `PaperLib.Sym.liftOfFn_def`, `PaperLib.Sym.liftOfFn_ofFn`, `PaperLib.Sym.liftOfFn_unique`,
  `PaperLib.Sym.liftOfFn₂_def`, `PaperLib.Sym.liftOfFn₂_ofFn`, `PaperLib.Sym.liftOfFn₂_unique`:
  evaluation and uniqueness laws for unary and binary universal descent.
- `PaperLib.Sym.continuous_liftOfFn`, `PaperLib.Sym.continuous_liftOfFn₂`,
  `PaperLib.Sym.isCompact_iff_isCompact_preimage_ofFn`,
  `PaperLib.Sym.continuous_liftOfFn_rat_sum_two`, `PaperLib.Sym.not_exists_descent_fst_rat_two`:
  continuous permutation descent, compact-preimage criterion, and positive/negative nontrivial
  rational witnesses.

## References

* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966), Hermann,
  Paris; Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont., vii+437, MR0205210.
* [R. Engelking, *General topology*][engelking1989] (1989), Heldermann Verlag, Berlin, vol. 6,
  viii+529, ISBN 3-88538-006-4, MR1039321.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press,
  ISBN 0-521-79540-0.
* Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd Shah, Umair Abdul Halim, Hishamuddin Zainuddin, *Qubit
  Geometry through Holomorphic Quantization*, arXiv:2504.16426 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Function Set Topology

namespace PaperLib.Sym

/-! ### Coordinate-permutation setoid and universal descent on `Sym X n` -/

section PermDescent

/-- The coordinate-permutation setoid on `Fin n → X`, identifying tuples `x` and `y` when
`y = x ∘ σ` for some permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose]
def permSetoid (n : ℕ) (X : Type*) : Setoid (Fin n → X) where
  r x y := ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ
  iseqv := {
    refl x := ⟨1, rfl⟩
    symm := by
      rintro x y ⟨σ, rfl⟩
      exact ⟨σ⁻¹, funext fun i ↦ by simp⟩
    trans := by
      rintro x y z ⟨σ, rfl⟩ ⟨τ, rfl⟩
      exact ⟨σ * τ, rfl⟩
  }

/-- Two tuples `x, y : Fin n → X` are related by `PaperLib.Sym.permSetoid n X` if and only if
`y = x ∘ σ` for some permutation `σ : Equiv.Perm (Fin n)`. -/
@[grind =]
theorem permSetoid_r_iff {n : ℕ} {X : Type*} {x y : Fin n → X} :
    (permSetoid n X).r x y ↔ ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ :=
  Iff.rfl

/-- The coordinate-permutation setoid coincides with the orbit relation of the domain-precomposition
action of `(Equiv.Perm (Fin n))ᵈᵐᵃ` on `Fin n → X`. -/
theorem permSetoid_eq_orbitRel (n : ℕ) (X : Type*) :
    permSetoid n X = MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → X) := by
  ext x y
  simp only [permSetoid_r_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨DomMulAct.mk σ⁻¹, ?_⟩
    ext i
    simp [DomMulAct.smul_apply, Equiv.Perm.smul_def]
  · rintro ⟨g, rfl⟩
    refine ⟨(DomMulAct.mk.symm g : Equiv.Perm (Fin n))⁻¹, ?_⟩
    ext i
    simp [DomMulAct.smul_apply, Equiv.Perm.smul_def]

private lemma ofFn_get_eq_of_perm {n : ℕ} {X : Type*} (v₁ v₂ : List.Vector X n)
    (h : v₁.val.Perm v₂.val) : _root_.Sym.ofFn v₁.get = _root_.Sym.ofFn v₂.get := by
  apply _root_.Sym.coe_injective
  rw [_root_.Sym.coe_ofFn, _root_.Sym.coe_ofFn]
  have h1 : List.ofFn v₁.get = v₁.toList := by
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  have h2 : List.ofFn v₂.get = v₂.toList := by
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rw [h1, h2]
  exact Multiset.coe_eq_coe.mpr h

/-- Universal descent of a permutation-invariant map `f : (Fin n → X) → Y` across
`Sym.ofFn : (Fin n → X) → Sym X n`. -/
@[expose]
def liftOfFn {n : ℕ} {X Y : Type*} (f : (Fin n → X) → Y)
    (hf : ∀ (x : Fin n → X) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x) (s : _root_.Sym X n) : Y :=
  Quotient.liftOn (_root_.Sym.symEquivSym' s) (fun v ↦ f v.get) fun v₁ v₂ h ↦ by
    obtain ⟨σ, hσ⟩ := _root_.Sym.ofFn_eq_ofFn_iff.mp (ofFn_get_eq_of_perm v₁ v₂ h)
    rw [← hσ, hf]

/-- Definitional unfolding of `PaperLib.Sym.liftOfFn`. -/
theorem liftOfFn_def {n : ℕ} {X Y : Type*} (f : (Fin n → X) → Y)
    (hf : ∀ (x : Fin n → X) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x) (s : _root_.Sym X n) :
    liftOfFn f hf s =
      Quotient.liftOn (_root_.Sym.symEquivSym' s) (fun v ↦ f v.get) (fun v₁ v₂ h ↦ by
        obtain ⟨σ, hσ⟩ := _root_.Sym.ofFn_eq_ofFn_iff.mp (ofFn_get_eq_of_perm v₁ v₂ h)
        rw [← hσ, hf]) :=
  rfl

/-- Evaluating `PaperLib.Sym.liftOfFn f hf` on `Sym.ofFn x` recovers `f x`. -/
@[simp, grind =]
theorem liftOfFn_ofFn {n : ℕ} {X Y : Type*} (f : (Fin n → X) → Y)
    (hf : ∀ (x : Fin n → X) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x) (x : Fin n → X) :
    liftOfFn f hf (_root_.Sym.ofFn x) = f x := by
  let q : _root_.Sym.Sym' X n := Quotient.mk (List.Vector.Perm.isSetoid X n) (List.Vector.ofFn x)
  have hq : _root_.Sym.symEquivSym' (_root_.Sym.ofFn x) = q := by
    apply _root_.Sym.symEquivSym'.symm.injective
    rw [Equiv.symm_apply_apply]
    apply _root_.Sym.coe_injective
    rw [_root_.Sym.coe_ofFn, ← List.Vector.toList_ofFn]
    rfl
  rw [liftOfFn_def, hq]
  change f (List.Vector.ofFn x).get = f x
  congr 1
  ext i
  exact List.Vector.get_ofFn x i

/-- Uniqueness of universal descent along `Sym.ofFn`. -/
theorem liftOfFn_unique {n : ℕ} {X Y : Type*} {f : (Fin n → X) → Y}
    (hf : ∀ (x : Fin n → X) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x)
    {k : _root_.Sym X n → Y} (hk : ∀ x : Fin n → X, k (_root_.Sym.ofFn x) = f x) :
    k = liftOfFn f hf := by
  ext s
  obtain ⟨x, rfl⟩ := _root_.Sym.ofFn_surjective s
  rw [hk, liftOfFn_ofFn]

/-- Binary universal descent of a map `g : (Fin n → X) → (Fin m → Y) → Z` invariant under
independent coordinate permutations in `Equiv.Perm (Fin n)` and `Equiv.Perm (Fin m)`. -/
@[expose]
def liftOfFn₂ {n m : ℕ} {X Y Z : Type*} (g : (Fin n → X) → (Fin m → Y) → Z)
    (hg : ∀ (x : Fin n → X) (y : Fin m → Y) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      g (x ∘ σ) (y ∘ τ) = g x y)
    (s : _root_.Sym X n) (t : _root_.Sym Y m) : Z :=
  liftOfFn
    (fun x ↦ liftOfFn (fun y ↦ g x y)
      (fun y τ ↦ by simpa only [Equiv.coe_refl, Function.comp_id] using hg x y (.refl _) τ) t)
    (fun x σ ↦ by
      obtain ⟨y, rfl⟩ := _root_.Sym.ofFn_surjective t
      rw [liftOfFn_ofFn, liftOfFn_ofFn]
      simpa only [Equiv.coe_refl, Function.comp_id] using hg x y σ (.refl _)) s

/-- Definitional unfolding of `PaperLib.Sym.liftOfFn₂`. -/
theorem liftOfFn₂_def {n m : ℕ} {X Y Z : Type*} (g : (Fin n → X) → (Fin m → Y) → Z)
    (hg : ∀ (x : Fin n → X) (y : Fin m → Y) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      g (x ∘ σ) (y ∘ τ) = g x y)
    (s : _root_.Sym X n) (t : _root_.Sym Y m) :
    liftOfFn₂ g hg s t =
      liftOfFn
        (fun x ↦ liftOfFn (fun y ↦ g x y)
          (fun y τ ↦ by simpa only [Equiv.coe_refl, Function.comp_id] using hg x y (.refl _) τ) t)
        (fun x σ ↦ by
          obtain ⟨y, rfl⟩ := _root_.Sym.ofFn_surjective t
          rw [liftOfFn_ofFn, liftOfFn_ofFn]
          simpa only [Equiv.coe_refl, Function.comp_id] using hg x y σ (.refl _)) s :=
  rfl

/-- Evaluating `PaperLib.Sym.liftOfFn₂ g hg` on `Sym.ofFn x` and `Sym.ofFn y` recovers `g x y`. -/
@[simp, grind =]
theorem liftOfFn₂_ofFn {n m : ℕ} {X Y Z : Type*} (g : (Fin n → X) → (Fin m → Y) → Z)
    (hg : ∀ (x : Fin n → X) (y : Fin m → Y) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      g (x ∘ σ) (y ∘ τ) = g x y)
    (x : Fin n → X) (y : Fin m → Y) :
    liftOfFn₂ g hg (_root_.Sym.ofFn x) (_root_.Sym.ofFn y) = g x y := by
  rw [liftOfFn₂_def, liftOfFn_ofFn, liftOfFn_ofFn]

/-- Uniqueness of binary universal descent along `Sym.ofFn` on both factors. -/
theorem liftOfFn₂_unique {n m : ℕ} {X Y Z : Type*} {g : (Fin n → X) → (Fin m → Y) → Z}
    (hg : ∀ (x : Fin n → X) (y : Fin m → Y) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      g (x ∘ σ) (y ∘ τ) = g x y)
    {k : _root_.Sym X n → _root_.Sym Y m → Z}
    (hk : ∀ (x : Fin n → X) (y : Fin m → Y), k (_root_.Sym.ofFn x) (_root_.Sym.ofFn y) = g x y) :
    k = liftOfFn₂ g hg := by
  ext s t
  obtain ⟨x, rfl⟩ := _root_.Sym.ofFn_surjective s
  obtain ⟨y, rfl⟩ := _root_.Sym.ofFn_surjective t
  rw [hk, liftOfFn₂_ofFn]

/-- Canonical equivalence `Quotient (PaperLib.Sym.permSetoid n X) ≃ Sym X n` identifying the
coordinate-permutation quotient of `Fin n → X` with `Sym X n` via `Sym.ofFn`. -/
@[expose]
def quotientPermEquiv {n : ℕ} {X : Type*} : Quotient (permSetoid n X) ≃ _root_.Sym X n where
  toFun := Quotient.lift _root_.Sym.ofFn fun x y ⟨σ, hσ⟩ ↦ hσ ▸ (_root_.Sym.ofFn_comp_perm σ x).symm
  invFun := liftOfFn (Quotient.mk (permSetoid n X)) fun x σ ↦
    Quotient.sound ⟨σ⁻¹, funext fun i ↦ by simp⟩
  left_inv q := by
    induction q using Quotient.ind with
    | _ x => exact liftOfFn_ofFn _ _ x
  right_inv s := by
    obtain ⟨x, rfl⟩ := _root_.Sym.ofFn_surjective s
    rw [liftOfFn_ofFn]
    rfl

/-- Definitional unfolding of `PaperLib.Sym.quotientPermEquiv`. -/
theorem quotientPermEquiv_def {n : ℕ} {X : Type*} :
    quotientPermEquiv (n := n) (X := X) =
      { toFun := Quotient.lift _root_.Sym.ofFn fun x y ⟨σ, hσ⟩ ↦
          hσ ▸ (_root_.Sym.ofFn_comp_perm σ x).symm
        invFun := liftOfFn (Quotient.mk (permSetoid n X)) fun x σ ↦
          Quotient.sound ⟨σ⁻¹, funext fun i ↦ by simp⟩
        left_inv := quotientPermEquiv.left_inv
        right_inv := quotientPermEquiv.right_inv } :=
  rfl

/-- Forward evaluation of `PaperLib.Sym.quotientPermEquiv` on a quotient class `Quotient.mk _ x`. -/
@[simp, grind =]
theorem quotientPermEquiv_mk {n : ℕ} {X : Type*} (x : Fin n → X) :
    quotientPermEquiv (Quotient.mk (permSetoid n X) x) = _root_.Sym.ofFn x :=
  rfl

/-- Inverse evaluation of `PaperLib.Sym.quotientPermEquiv` on `Sym.ofFn x`. -/
@[simp, grind =]
theorem quotientPermEquiv_symm_ofFn {n : ℕ} {X : Type*} (x : Fin n → X) :
    quotientPermEquiv.symm (_root_.Sym.ofFn x) = Quotient.mk (permSetoid n X) x :=
  quotientPermEquiv.symm_apply_eq.mpr rfl

end PermDescent

section PermTopology

variable {n m : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Coordinate precomposition by a permutation `σ : Equiv.Perm (Fin n)` as a self-homeomorphism of
`Fin n → X`. -/
@[expose]
def compPermHomeomorph (σ : Equiv.Perm (Fin n)) : (Fin n → X) ≃ₜ (Fin n → X) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := funext fun i ↦ by simp
  right_inv x := funext fun i ↦ by simp
  continuous_toFun := Pi.continuous_precomp σ
  continuous_invFun := Pi.continuous_precomp σ.symm

/-- Definitional unfolding of `PaperLib.Sym.compPermHomeomorph`. -/
theorem compPermHomeomorph_def (σ : Equiv.Perm (Fin n)) :
    compPermHomeomorph (X := X) σ =
      { toFun := fun x ↦ x ∘ σ
        invFun := fun x ↦ x ∘ σ.symm
        left_inv := fun x ↦ funext fun i ↦ by simp
        right_inv := fun x ↦ funext fun i ↦ by simp
        continuous_toFun := Pi.continuous_precomp σ
        continuous_invFun := Pi.continuous_precomp σ.symm } :=
  rfl

/-- Forward evaluation of `PaperLib.Sym.compPermHomeomorph σ` on a tuple `x : Fin n → X`. -/
@[simp, grind =]
theorem compPermHomeomorph_apply (σ : Equiv.Perm (Fin n)) (x : Fin n → X) :
    compPermHomeomorph σ x = x ∘ σ :=
  rfl

/-- Inverse evaluation of `PaperLib.Sym.compPermHomeomorph σ` on a tuple `x : Fin n → X`. -/
@[simp, grind =]
theorem compPermHomeomorph_symm_apply (σ : Equiv.Perm (Fin n)) (x : Fin n → X) :
    (compPermHomeomorph σ).symm x = x ∘ σ.symm :=
  rfl

/-- Any continuous permutation-invariant map `f : (Fin n → X) → Y` descends to a continuous map
`PaperLib.Sym.liftOfFn f hf : Sym X n → Y`. -/
@[continuity, fun_prop]
theorem continuous_liftOfFn {f : (Fin n → X) → Y}
    (hf : ∀ (x : Fin n → X) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x)
    (hcont : Continuous f) : Continuous (liftOfFn f hf) := by
  rw [_root_.Sym.continuous_iff_comp_ofFn]
  have hcomp : liftOfFn f hf ∘ _root_.Sym.ofFn = f := funext (liftOfFn_ofFn f hf)
  rwa [hcomp]

/-- Any map `g : (Fin n → X) → (Fin m → Y) → Z` that is jointly continuous on
`(Fin n → X) × (Fin m → Y)` and invariant under `Equiv.Perm (Fin n) × Equiv.Perm (Fin m)` descends
to a jointly continuous map on `Sym X n × Sym Y m`. -/
@[continuity, fun_prop]
theorem continuous_liftOfFn₂ {g : (Fin n → X) → (Fin m → Y) → Z}
    (hg : ∀ (x : Fin n → X) (y : Fin m → Y) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      g (x ∘ σ) (y ∘ τ) = g x y)
    (hcont : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry (liftOfFn₂ g hg)) := by
  rw [← (_root_.Sym.isOpenQuotientMap_ofFn.prodMap
    _root_.Sym.isOpenQuotientMap_ofFn).continuous_comp_iff]
  have hcomp : Function.uncurry (liftOfFn₂ g hg) ∘ Prod.map _root_.Sym.ofFn _root_.Sym.ofFn =
      Function.uncurry g := by
    ext ⟨x, y⟩
    exact liftOfFn₂_ofFn g hg x y
  rwa [hcomp]

/-- Canonical homeomorphism `Quotient (PaperLib.Sym.permSetoid n X) ≃ₜ Sym X n` between the
topological quotient of `Fin n → X` by `PaperLib.Sym.permSetoid n X` and `Sym X n`. -/
@[expose]
def quotientPermHomeomorph : Quotient (permSetoid n X) ≃ₜ _root_.Sym X n where
  toEquiv := quotientPermEquiv
  continuous_toFun := continuous_quot_lift _ _root_.Sym.continuous_ofFn
  continuous_invFun := continuous_liftOfFn (f := Quotient.mk (permSetoid n X))
    (fun x σ ↦ Quotient.sound ⟨σ⁻¹, funext fun i ↦ by simp⟩) continuous_quot_mk

/-- Definitional unfolding of `PaperLib.Sym.quotientPermHomeomorph`. -/
theorem quotientPermHomeomorph_def :
    quotientPermHomeomorph (n := n) (X := X) =
      { toEquiv := quotientPermEquiv
        continuous_toFun := quotientPermHomeomorph.continuous_toFun
        continuous_invFun := quotientPermHomeomorph.continuous_invFun } :=
  rfl

/-- Underlying equivalence of `PaperLib.Sym.quotientPermHomeomorph`. -/
@[simp, grind =]
theorem quotientPermHomeomorph_toEquiv :
    (quotientPermHomeomorph (n := n) (X := X)).toEquiv = quotientPermEquiv :=
  rfl

/-- Forward evaluation of `PaperLib.Sym.quotientPermHomeomorph` on a quotient class
`Quotient.mk _ x`. -/
@[simp, grind =]
theorem quotientPermHomeomorph_mk (x : Fin n → X) :
    quotientPermHomeomorph (Quotient.mk (permSetoid n X) x) = _root_.Sym.ofFn x :=
  rfl

/-- Inverse evaluation of `PaperLib.Sym.quotientPermHomeomorph` on `Sym.ofFn x`. -/
@[simp, grind =]
theorem quotientPermHomeomorph_symm_ofFn (x : Fin n → X) :
    quotientPermHomeomorph.symm (_root_.Sym.ofFn x) = Quotient.mk (permSetoid n X) x :=
  quotientPermEquiv_symm_ofFn x

/-- A subset `K : Set (Sym X n)` is compact if and only if its preimage `Sym.ofFn ⁻¹' K` in
`Fin n → X` is compact. -/
theorem isCompact_iff_isCompact_preimage_ofFn {K : Set (_root_.Sym X n)} :
    IsCompact K ↔ IsCompact (_root_.Sym.ofFn ⁻¹' K) := by
  refine ⟨fun hK ↦ PaperLib.Sym.isProperMap_ofFn.isCompact_preimage hK, fun hpre ↦ ?_⟩
  rw [← Set.image_preimage_eq K _root_.Sym.ofFn_surjective]
  exact hpre.image _root_.Sym.continuous_ofFn

end PermTopology

/-! ### Domain-authentic permutation-descent witnesses on `ℚ` -/

/-- Non-vacuity witness on `ℚ` (equipped with its Euclidean metric topology): the coordinate-sum
map `x ↦ x 0 + x 1` on `Fin 2 → ℚ` is `Equiv.Perm (Fin 2)`-invariant and descends via
`PaperLib.Sym.liftOfFn` to a continuous non-constant map `Sym ℚ 2 → ℚ` sending `{1, 2}` to `3` and
`{0, 0}` to `0`, while identifying `![1, 2]` and `![2, 1]` under `PaperLib.Sym.permSetoid 2 ℚ` and
distinguishing `![1, 2]` from `![0, 0]`. -/
theorem continuous_liftOfFn_rat_sum_two :
    (permSetoid 2 ℚ).r (![1, 2] : Fin 2 → ℚ) ![2, 1] ∧
      ¬ (permSetoid 2 ℚ).r (![1, 2] : Fin 2 → ℚ) ![0, 0] ∧
      ∃ φ : _root_.Sym ℚ 2 → ℚ, Continuous φ ∧
        φ (_root_.Sym.ofFn ![1, 2]) = 3 ∧ φ (_root_.Sym.ofFn ![0, 0]) = 0 := by
  refine ⟨⟨Equiv.swap 0 1, ?_⟩, ?_, ?_⟩
  · ext i
    fin_cases i <;> rfl
  · rintro ⟨σ, hσ⟩
    have h0 : (![0, 0] : Fin 2 → ℚ) (σ.symm 0) = (![1, 2] : Fin 2 → ℚ) (σ (σ.symm 0)) :=
      congrFun hσ (σ.symm 0)
    rw [Equiv.apply_symm_apply] at h0
    have hz : ∀ k : Fin 2, (![0, 0] : Fin 2 → ℚ) k = 0 := fun k ↦ by fin_cases k <;> rfl
    have h0' : (0 : ℚ) = 1 := (hz (σ.symm 0)).symm.trans h0
    norm_num at h0'
  · have hinv : ∀ (x : Fin 2 → ℚ) (σ : Equiv.Perm (Fin 2)),
        (x ∘ σ) 0 + (x ∘ σ) 1 = x 0 + x 1 := fun x σ ↦ by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, i₀ = σ 0 := ⟨σ 0, rfl⟩
      obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin 2, i₁ = σ 1 := ⟨σ 1, rfl⟩
      have hne : i₀ ≠ i₁ := by
        rw [hi₀, hi₁]
        exact σ.injective.ne (by decide)
      change x (σ 0) + x (σ 1) = x 0 + x 1
      rw [← hi₀, ← hi₁]
      fin_cases i₀ <;> fin_cases i₁
      · exact absurd rfl hne
      · rfl
      · exact add_comm (x 1) (x 0)
      · exact absurd rfl hne
    refine ⟨liftOfFn (fun x : Fin 2 → ℚ ↦ x 0 + x 1) hinv, ?_, ?_, ?_⟩
    · exact continuous_liftOfFn hinv ((continuous_apply 0).add (continuous_apply 1))
    · rw [liftOfFn_ofFn]
      norm_num
    · rw [liftOfFn_ofFn]
      norm_num

/-- Negative sharpness witness on `ℚ`: `Quotient (PaperLib.Sym.permSetoid 2 ℚ)` is nontrivial, and
the non-permutation-invariant first-coordinate projection `x ↦ x 0` on `Fin 2 → ℚ` admits no
descent `k : Sym ℚ 2 → ℚ` satisfying `k (Sym.ofFn x) = x 0` for all `x`. -/
theorem not_exists_descent_fst_rat_two :
    Nontrivial (Quotient (permSetoid 2 ℚ)) ∧
      ¬ ∃ k : _root_.Sym ℚ 2 → ℚ, ∀ x : Fin 2 → ℚ, k (_root_.Sym.ofFn x) = x 0 := by
  refine ⟨⟨Quotient.mk (permSetoid 2 ℚ) ![1, 2], Quotient.mk (permSetoid 2 ℚ) ![0, 0],
      fun h ↦ continuous_liftOfFn_rat_sum_two.2.1 (Quotient.exact h)⟩, ?_⟩
  rintro ⟨k, hk⟩
  have hsym : _root_.Sym.ofFn (![1, 2] : Fin 2 → ℚ) = _root_.Sym.ofFn ![2, 1] := by
    rw [_root_.Sym.ofFn_eq_ofFn_iff]
    exact ⟨Equiv.swap 0 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  have hval : (1 : ℚ) = 2 := (hk ![1, 2]).symm.trans ((congrArg k hsym).trans (hk ![2, 1]))
  norm_num at hval

end PaperLib.Sym
