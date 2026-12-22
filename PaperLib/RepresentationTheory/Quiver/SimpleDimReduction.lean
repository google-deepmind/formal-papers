module

public import PaperLib.RepresentationTheory.Quiver.ArrowContraction

import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MvPolynomial.Fin.Two

/-!
# Unit-Decrement Deformation for Simple Quiver Dimension Vectors

This module proves the unit-decrement Burnside deformation step in the backward direction of
**Le Bruyn--Procesi's Theorem 1** (Le Bruyn and Procesi, *Semisimple representations of quivers*,
Trans. Amer. Math. Soc. **317** (1990), no. 2, 585--598, Theorem 1):

Given a positively Burnside-surjective representation of dimension vector `d'` over an infinite
field `k` and a vertex `i` with `0 < d' i` satisfying the strict Euler inequalities
`d' i < ∑ x, |x ⟶ i| * d' x` and `d' i < ∑ y, |i ⟶ y| * d' y`, deforming by a generic rank-one
extension at `i` produces a positively Burnside-surjective representation of dimension vector
`d' + e_i`.

## Main declarations

* `Quiver.exists_posBurnside_unitDecrement`: unit-decrement Burnside deformation over any infinite
  field.

## Source correspondence

* L. Le Bruyn and C. Procesi, *Semisimple representations of quivers*, Trans. Amer. Math. Soc.
  **317** (1990), no. 2, 585--598, Theorem 1 (Section 2: rank-one extension deformation).

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Quiver

section UnitDecrement

universe u v w

@[ext]
private structure Block4 (κ' R : Type*) where
  phi : Matrix κ' κ' R
  psi : κ' → R
  theta : κ' → R
  omega : R

private instance instAddBlock4 {κ' R : Type*} [Add R] : Add (Block4 κ' R) where
  add B₁ B₂ := ⟨B₁.phi + B₂.phi, B₁.psi + B₂.psi, B₁.theta + B₂.theta, B₁.omega + B₂.omega⟩

private instance instZeroBlock4 {κ' R : Type*} [Zero R] : Zero (Block4 κ' R) where
  zero := ⟨0, 0, 0, 0⟩

private instance instAddCommMonoidBlock4 {κ' R : Type*} [AddCommMonoid R] :
    AddCommMonoid (Block4 κ' R) where
  add_assoc _ _ _ := by ext i j <;> exact add_assoc _ _ _
  zero_add _ := by ext i j <;> exact zero_add _
  add_zero _ := by ext i j <;> exact add_zero _
  nsmul n B := ⟨n • B.phi, n • B.psi, n • B.theta, n • B.omega⟩
  nsmul_zero _ := by ext i j <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext i j <;> exact succ_nsmul _ _
  add_comm _ _ := by ext i j <;> exact add_comm _ _

private def smulBlock4 {κ' R : Type*} [Mul R] (c : R) (B : Block4 κ' R) : Block4 κ' R where
  phi := c • B.phi
  psi := c • B.psi
  theta := c • B.theta
  omega := c * B.omega

@[simp] private lemma Block4.zero_phi {κ' R : Type*} [Zero R] : (0 : Block4 κ' R).phi = 0 := rfl

@[simp] private lemma Block4.zero_psi {κ' R : Type*} [Zero R] : (0 : Block4 κ' R).psi = 0 := rfl

@[simp] private lemma Block4.zero_theta {κ' R : Type*} [Zero R] :
    (0 : Block4 κ' R).theta = 0 := rfl

@[simp] private lemma Block4.zero_omega {κ' R : Type*} [Zero R] :
    (0 : Block4 κ' R).omega = 0 := rfl

@[simp] private lemma Block4.add_phi {κ' R : Type*} [Add R] (A B : Block4 κ' R) :
    (A + B).phi = A.phi + B.phi := rfl

@[simp] private lemma Block4.add_psi {κ' R : Type*} [Add R] (A B : Block4 κ' R) :
    (A + B).psi = A.psi + B.psi := rfl

@[simp] private lemma Block4.add_theta {κ' R : Type*} [Add R] (A B : Block4 κ' R) :
    (A + B).theta = A.theta + B.theta := rfl

@[simp] private lemma Block4.add_omega {κ' R : Type*} [Add R] (A B : Block4 κ' R) :
    (A + B).omega = A.omega + B.omega := rfl

private lemma smulBlock4_zero_left {κ' R : Type*} [MulZeroClass R] (B : Block4 κ' R) :
    smulBlock4 (0 : R) B = 0 := by ext i j <;> simp [smulBlock4]

private lemma smulBlock4_add_left {κ' R : Type*} [Semiring R] (r₁ r₂ : R) (B : Block4 κ' R) :
    smulBlock4 (r₁ + r₂) B = smulBlock4 r₁ B + smulBlock4 r₂ B := by
  ext i j <;> simp [smulBlock4, add_smul, add_mul]

private def mapBlock4 {κ' R S : Type*} (f : R → S) (B : Block4 κ' R) : Block4 κ' S where
  phi := B.phi.map f
  psi := f ∘ B.psi
  theta := f ∘ B.theta
  omega := f B.omega

private def mulJet {κ' R : Type*} [Fintype κ'] [CommRing R] (t s : R)
    (B₂ B₁ : Block4 κ' R) : Block4 κ' R where
  phi := B₂.phi * B₁.phi + (t * s) • Matrix.of fun i j ↦ B₂.psi i * B₁.theta j
  psi := B₂.phi *ᵥ B₁.psi + (t * s) • (B₁.omega • B₂.psi)
  theta := B₁.phiᵀ *ᵥ B₂.theta + (t * s) • (B₂.omega • B₁.theta)
  omega := B₂.theta ⬝ᵥ B₁.psi + (t * s) • (B₂.omega * B₁.omega)

private def embedBlock4 {κ' R : Type*} [CommRing R] (t s : R)
    (B : Block4 κ' R) : Matrix (Option κ') (Option κ') R :=
  Matrix.of fun r c ↦
    match r, c with
    | none, none => t * s * B.omega
    | none, some j => t * B.theta j
    | some i, none => s * B.psi i
    | some i, some j => B.phi i j

private def rowScale {κ' R : Type*} [CommRing R] (t s : R) : Option κ' × Option κ' → R
  | (none, none) => t * s
  | (none, some _) => t
  | (some _, none) => s
  | (some _, some _) => 1

private def rawEntry {κ' R : Type*} (B : Block4 κ' R) : Option κ' × Option κ' → R
  | (none, none) => B.omega
  | (none, some j) => B.theta j
  | (some i, none) => B.psi i
  | (some i, some j) => B.phi i j

private lemma embedBlock4_eq_rowScale_mul {κ' R : Type*} [CommRing R] (t s : R)
    (B : Block4 κ' R) (τ : Option κ' × Option κ') :
    embedBlock4 t s B τ.1 τ.2 = rowScale t s τ * rawEntry B τ := by
  rcases τ with ⟨r, c⟩
  cases r <;> cases c <;> simp [embedBlock4, rowScale, rawEntry]

private lemma mapBlock4_mulJet {κ' R S : Type*} [Fintype κ'] [CommRing R] [CommRing S]
    (f : R →+* S) (t s : R) (B₂ B₁ : Block4 κ' R) :
    mapBlock4 f (mulJet t s B₂ B₁) =
      mulJet (f t) (f s) (mapBlock4 f B₂) (mapBlock4 f B₁) := by
  ext i j <;>
    simp [mapBlock4, mulJet, Matrix.mul_apply, Matrix.mulVec, dotProduct, map_sum]

private lemma mapBlock4_add {κ' R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (B₁ B₂ : Block4 κ' R) : mapBlock4 f (B₁ + B₂) = mapBlock4 f B₁ + mapBlock4 f B₂ := by
  ext i j <;> simp [mapBlock4]

private lemma mapBlock4_zero {κ' R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    mapBlock4 f (0 : Block4 κ' R) = (0 : Block4 κ' S) := by ext i j <;> simp [mapBlock4]

private lemma mapBlock4_smulBlock4 {κ' R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : R) (B : Block4 κ' R) :
    mapBlock4 f (smulBlock4 c B) = smulBlock4 (f c) (mapBlock4 f B) := by
  ext i j <;> simp [mapBlock4, smulBlock4]

private lemma embedBlock4_mulJet {κ' R : Type*} [Fintype κ'] [CommRing R]
    (t s : R) (B₂ B₁ : Block4 κ' R) :
    embedBlock4 t s (mulJet t s B₂ B₁) = embedBlock4 t s B₂ * embedBlock4 t s B₁ := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases r <;> cases c
  · simp only [embedBlock4, mulJet, Matrix.of_apply, dotProduct, smul_eq_mul, mul_add]
    rw [Finset.mul_sum, add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [embedBlock4, mulJet, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [embedBlock4, mulJet, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [embedBlock4, mulJet, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [add_comm]; congr 1; ring

private def blockPosPath {Q : Type v} [Quiver.{w} Q] {κ' R : Type*} [Fintype κ'] [CommRing R]
    (t s : R) (arrBlock : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' R) :
    ∀ {a b : Q}, Path a b → Block4 κ' R
  | _, _, .nil => 0
  | _, _, .cons .nil e => arrBlock e
  | _, _, .cons (.cons q e₀) e =>
    mulJet t s (arrBlock e) (blockPosPath t s arrBlock (q.cons e₀))

private lemma blockPosPath_nil {Q : Type v} [Quiver.{w} Q] {κ' R : Type*} [Fintype κ']
    [CommRing R] (t s : R) (arrBlock : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' R) (a : Q) :
    blockPosPath t s arrBlock (.nil : Path a a) = 0 := by simp [blockPosPath]

private lemma blockPosPath_singleton {Q : Type v} [Quiver.{w} Q] {κ' R : Type*} [Fintype κ']
    [CommRing R] (t s : R) (arrBlock : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' R)
    {a b : Q} (e : a ⟶ b) :
    blockPosPath t s arrBlock (Path.nil.cons e) = arrBlock e := by
  simp [blockPosPath]

private lemma blockPosPath_cons_cons {Q : Type v} [Quiver.{w} Q] {κ' R : Type*} [Fintype κ']
    [CommRing R] (t s : R) (arrBlock : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' R)
    {a b c d : Q} (q : Path a b) (e₀ : b ⟶ c) (e : c ⟶ d) :
    blockPosPath t s arrBlock ((q.cons e₀).cons e) =
      mulJet t s (arrBlock e) (blockPosPath t s arrBlock (q.cons e₀)) := by
  simp [blockPosPath]

private lemma mapBlock4_blockPosPath {Q : Type v} [Quiver.{w} Q] {κ' R S : Type*}
    [Fintype κ'] [CommRing R] [CommRing S] (f : R →+* S) (t s : R)
    (arrBlock : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' R) {a b : Q} (p : Path a b) :
    mapBlock4 f (blockPosPath t s arrBlock p) =
      blockPosPath (f t) (f s) (fun e ↦ mapBlock4 f (arrBlock e)) p := by
  induction p with
  | nil => rw [blockPosPath_nil, blockPosPath_nil]; exact mapBlock4_zero f
  | @cons c b q e ih =>
    cases q with
    | nil => rw [blockPosPath_singleton, blockPosPath_singleton]
    | cons q' e' =>
      rw [blockPosPath_cons_cons, blockPosPath_cons_cons, mapBlock4_mulJet, ih]

private lemma blockPosPath_comp {Q : Type v} [Quiver.{w} Q] {κ' R : Type*} [Fintype κ']
    [CommRing R] (arrBlock : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' R) :
    ∀ {a b c : Q} (p : Path a b) (q : Path b c), 0 < p.length → 0 < q.length →
      blockPosPath (0 : R) 0 arrBlock (p.comp q) =
        mulJet 0 0 (blockPosPath 0 0 arrBlock q) (blockPosPath 0 0 arrBlock p) := by
  intro a b c p q hp hq
  induction q with
  | nil => simp at hq
  | @cons d c q' e ih =>
    cases q' with
    | nil =>
      cases p with
      | nil => simp at hp
      | cons p' e' =>
        rw [Path.comp_cons, Path.comp_nil, blockPosPath_cons_cons, blockPosPath_singleton]
    | cons q'' e₀ =>
      rw [Path.comp_cons]
      have hp' : 0 < (p.comp (q''.cons e₀)).length := by simp
      have hcons : ∀ {x y z : Q} (r : Path x y) (f : y ⟶ z), 0 < r.length →
          blockPosPath (0 : R) 0 arrBlock (r.cons f) =
            mulJet 0 0 (arrBlock f) (blockPosPath 0 0 arrBlock r) := by
        intro x y z r f hr
        cases r with
        | nil => simp at hr
        | cons r₀ g => rw [blockPosPath_cons_cons]
      rw [hcons _ e hp', ih (by simp), blockPosPath_cons_cons]
      refine Block4.ext ?_ ?_ ?_ ?_
      · simp [mulJet, Matrix.mul_assoc]
      · simp [mulJet, Matrix.mulVec_mulVec]
      · simp [mulJet, Matrix.transpose_mul, Matrix.mulVec_mulVec]
      · simp [mulJet, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma mulJet_zero_add_left {κ' R : Type*} [Fintype κ'] [CommRing R]
    (B C₁ C₂ : Block4 κ' R) :
    mulJet 0 0 B (C₁ + C₂) = mulJet 0 0 B C₁ + mulJet 0 0 B C₂ := by
  refine Block4.ext ?_ ?_ ?_ ?_
  · simp [mulJet, Matrix.mul_add]
  · simp [mulJet, Matrix.mulVec_add]
  · simp [mulJet, Matrix.transpose_add, Matrix.add_mulVec]
  · simp [mulJet, dotProduct_add]

private lemma mulJet_zero_add_right {κ' R : Type*} [Fintype κ'] [CommRing R]
    (B₁ B₂ C : Block4 κ' R) :
    mulJet 0 0 (B₁ + B₂) C = mulJet 0 0 B₁ C + mulJet 0 0 B₂ C := by
  refine Block4.ext ?_ ?_ ?_ ?_
  · simp [mulJet, Matrix.add_mul]
  · simp [mulJet, Matrix.add_mulVec]
  · simp [mulJet, Matrix.mulVec_add]
  · simp [mulJet, add_dotProduct]

private lemma mulJet_zero_smul_left {κ' R : Type*} [Fintype κ'] [CommRing R]
    (r : R) (B C : Block4 κ' R) :
    mulJet 0 0 B (smulBlock4 r C) = smulBlock4 r (mulJet 0 0 B C) := by
  ext i j <;>
    simp [mulJet, smulBlock4, Matrix.mul_smul, Matrix.mulVec_smul, Matrix.transpose_smul,
      Matrix.smul_mulVec, dotProduct_smul]

private lemma mulJet_zero_smul_right {κ' R : Type*} [Fintype κ'] [CommRing R]
    (r : R) (B C : Block4 κ' R) :
    mulJet 0 0 (smulBlock4 r B) C = smulBlock4 r (mulJet 0 0 B C) := by
  ext i j <;>
    simp [mulJet, smulBlock4, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_dotProduct, smul_eq_mul]

private lemma mulJet_zero_zero_left {κ' R : Type*} [Fintype κ'] [CommRing R]
    (B : Block4 κ' R) : mulJet 0 0 B 0 = 0 := by
  refine Block4.ext ?_ ?_ ?_ ?_ <;> simp [mulJet]

private lemma mulJet_zero_zero_right {κ' R : Type*} [Fintype κ'] [CommRing R]
    (C : Block4 κ' R) : mulJet 0 0 0 C = 0 := by
  refine Block4.ext ?_ ?_ ?_ ?_ <;> simp [mulJet]

private abbrev AugSpace (k : Type u) {Q : Type v} [DecidableEq Q] (i : Q) (d' : Q → ℕ)
    (a : Q) :=
  (Fin (if a = i then 1 else 0) → k) × (Fin (d' a) → k)

private def augLinearEquiv (k : Type u) [Field k] {Q : Type v} [DecidableEq Q]
    (i : Q) (d' : Q → ℕ) (a : Q) :
    AugSpace k i d' a ≃ₗ[k] (Fin (if a = i then d' i + 1 else d' a) → k) :=
  if ha : a = i then
    have h1 : (if a = i then 1 else 0) = 1 := ite_eq_left ha
    have h2 : (if a = i then d' i + 1 else d' a) = d' i + 1 := ite_eq_left ha
    { toFun := fun v r ↦
        let r' : Fin (d' i + 1) := r.cast h2
        if hr : r'.val = 0 then v.1 (Fin.cast h1.symm 0)
        else v.2 (Fin.cast (congrArg d' ha.symm) ⟨r'.val - 1, by omega⟩)
      invFun := fun h ↦
        ( (fun _ ↦ h (Fin.cast h2.symm 0)),
          fun s ↦ h (Fin.cast h2.symm ⟨s.val + 1, by
            have hs : s.val < d' i := by rw [← ha]; exact s.isLt
            omega⟩) )
      map_add' := fun u v ↦ funext fun r ↦ by dsimp only; by_cases hr : r.val = 0 <;> simp [hr]
      map_smul' := fun c u ↦ funext fun r ↦ by dsimp only; by_cases hr : r.val = 0 <;> simp [hr]
      left_inv := fun v ↦ Prod.ext
        (funext fun j ↦ by
          dsimp only; rw [dite_eq_left (by simp)]
          refine congrArg v.1 (Fin.ext ?_)
          have hj : j.val < 1 := Nat.lt_of_lt_of_eq j.isLt h1
          simp; omega)
        (funext fun s ↦ by dsimp only; rw [dite_eq_right (by simp)]; simp)
      right_inv := fun h ↦ funext fun r ↦ by
        dsimp only
        by_cases hr : (r.cast h2).val = 0
        · rw [dite_eq_left hr]; congr 1
          exact Fin.ext (by simp only [Fin.val_cast, Fin.val_zero]; exact hr.symm)
        · rw [dite_eq_right hr]; congr 1
          have hr0 : r.val ≠ 0 := by simpa [Fin.val_cast] using hr
          exact Fin.ext (by simp only [Fin.val_cast]; omega) }
  else
    have h1 : (if a = i then 1 else 0) = 0 := ite_eq_right ha
    have h2 : (if a = i then d' i + 1 else d' a) = d' a := ite_eq_right ha
    { toFun := fun v r ↦ v.2 (r.cast h2)
      invFun := fun h ↦
        ( (fun j ↦ absurd (Nat.lt_of_lt_of_eq j.isLt h1) (Nat.not_lt_zero _)),
          fun s ↦ h (s.cast h2.symm) )
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦
        Prod.ext (funext fun j ↦
          absurd (Nat.lt_of_lt_of_eq j.isLt h1) (Nat.not_lt_zero _)) rfl
      right_inv := fun _ ↦ rfl }

private def flatBaseEquiv (k : Type u) [Field k] (Q : Type v) [Fintype Q] [DecidableEq Q]
    (d' : Q → ℕ) :
    DirectSum Q (fun a ↦ Fin (d' a) → k) ≃ₗ[k] ((Σ a : Q, Fin (d' a)) → k) where
  toFun w p := w p.1 p.2
  invFun f := ∑ a : Q, DirectSum.lof k Q (fun a ↦ Fin (d' a) → k) a (fun r ↦ f ⟨a, r⟩)
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl
  left_inv w := DFinsupp.ext fun a ↦ by
    change (∑ b : Q, DirectSum.of (fun a ↦ Fin (d' a) → k) b (w b)) a = w a
    rw [DirectSum.sum_apply, Finset.sum_eq_single a (fun b _ hba ↦
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba)) (fun ha ↦ absurd (Finset.mem_univ a) ha),
      DirectSum.of_eq_same]
  right_inv f := funext fun ⟨a, r⟩ ↦ by
    change (∑ b : Q, DirectSum.of (fun a ↦ Fin (d' a) → k) b (fun r' ↦ f ⟨b, r'⟩)) a r = f ⟨a, r⟩
    rw [DirectSum.sum_apply, Finset.sum_eq_single a (fun b _ hba ↦
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba)) (fun ha ↦ absurd (Finset.mem_univ a) ha),
      DirectSum.of_eq_same]

private def flatAugEquiv (k : Type u) [Field k] (Q : Type v) [Fintype Q] [DecidableEq Q]
    (i : Q) (d' : Q → ℕ) :
    DirectSum Q (AugSpace k i d') ≃ₗ[k] (Option (Σ a : Q, Fin (d' a)) → k) where
  toFun w
    | none => (w i).1 (Fin.cast (ite_eq_left rfl).symm 0)
    | some p => (w p.1).2 p.2
  invFun f :=
    DirectSum.lof k Q (AugSpace k i d') i (fun _ ↦ f none, 0) +
      ∑ a : Q, DirectSum.lof k Q (AugSpace k i d') a (0, fun r ↦ f (some ⟨a, r⟩))
  map_add' _ _ := funext fun o ↦ by cases o <;> rfl
  map_smul' _ _ := funext fun o ↦ by cases o <;> rfl
  left_inv w := DFinsupp.ext fun a ↦ Prod.ext
    (funext fun j ↦ by
      have ha : a = i := by
        by_contra hne
        exact absurd (Nat.lt_of_lt_of_eq j.isLt (ite_eq_right hne)) (Nat.not_lt_zero _)
      subst ha
      have hfst : ((DirectSum.lof k Q (AugSpace k a d') a (fun _ ↦ (w a).1
          (Fin.cast (ite_eq_left rfl).symm 0), 0) +
          ∑ b : Q, DirectSum.lof k Q (AugSpace k a d') b (0, fun r ↦ (w b).2 r)) a).1 j =
          (w a).1 (Fin.cast (ite_eq_left rfl).symm 0) := by
        rw [DirectSum.add_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.sum_apply,
          Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
        have h0 : (∑ b : Q, (DirectSum.lof k Q (AugSpace k a d') b
            (0, fun r ↦ (w b).2 r) a).1 j) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            rw [DirectSum.lof_eq_of]
            by_cases hba : b = a
            · subst hba; rw [DirectSum.of_eq_same]; rfl
            · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba)]; rfl
        rw [h0, add_zero]
      rw [hfst]; refine congrArg (w a).1 (Fin.ext ?_)
      have hj : j.val < 1 := Nat.lt_of_lt_of_eq j.isLt (ite_eq_left rfl)
      simp; omega)
    (funext fun j ↦ by
      rw [DirectSum.add_apply, DirectSum.sum_apply, DirectSum.lof_eq_of, Prod.snd_add]
      have h1 : (DirectSum.of (AugSpace k i d') i
          (fun _ ↦ (w i).1 (Fin.cast (ite_eq_left rfl).symm 0), 0) a).2 j = 0 := by
        by_cases hia : i = a
        · subst hia; rw [DirectSum.of_eq_same]; rfl
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hia)]; rfl
      have h2 : (∑ b : Q, DirectSum.lof k Q (AugSpace k i d') b (0, fun r ↦ (w b).2 r) a).2 j =
          (w a).2 j := by
        have hs : (∑ b : Q, DirectSum.of (AugSpace k i d') b (0, fun r ↦ (w b).2 r) a) =
            (0, fun r ↦ (w a).2 r) := by
          rw [Finset.sum_eq_single a (fun b _ hba ↦ DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba))
            (fun ha ↦ absurd (Finset.mem_univ a) ha), DirectSum.of_eq_same]
        simp only [DirectSum.lof_eq_of, hs]
      change (DirectSum.of (AugSpace k i d') i _ a).2 j +
        (∑ b : Q, DirectSum.lof k Q (AugSpace k i d') b (0, fun r ↦ (w b).2 r) a).2 j = (w a).2 j
      rw [h1, zero_add, h2])
  right_inv f := funext fun o ↦ by
    cases o with
    | none =>
      change (DirectSum.of (AugSpace k i d') i (fun _ ↦ f none, 0) i +
        (∑ b : Q, DirectSum.of (AugSpace k i d') b (0, fun r ↦ f (some ⟨b, r⟩))) i).1
          (Fin.cast (ite_eq_left rfl).symm 0) = f none
      rw [DirectSum.of_eq_same, DirectSum.sum_apply, Prod.fst_add, Prod.fst_sum, Pi.add_apply,
        Finset.sum_apply]
      have h0 : (∑ b : Q, (DirectSum.of (AugSpace k i d') b (0, fun r ↦ f (some ⟨b, r⟩)) i).1
          (Fin.cast (ite_eq_left rfl).symm 0)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          by_cases hbi : b = i
          · subst hbi; rw [DirectSum.of_eq_same]; rfl
          · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hbi)]; rfl
      rw [h0, add_zero]
    | some p =>
      rcases p with ⟨a, r⟩
      dsimp only
      rw [DirectSum.add_apply, DirectSum.sum_apply, DirectSum.lof_eq_of, Prod.snd_add]
      have h1 : (DirectSum.of (AugSpace k i d') i (fun _ ↦ f none, 0) a).2 r = 0 := by
        by_cases hia : i = a
        · subst hia; rw [DirectSum.of_eq_same]; rfl
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hia)]; rfl
      have h2 : (∑ b : Q, DirectSum.lof k Q (AugSpace k i d') b
          (0, fun r' ↦ f (some ⟨b, r'⟩)) a).2 r = f (some ⟨a, r⟩) := by
        have hs : (∑ b : Q, DirectSum.of (AugSpace k i d') b
            (0, fun r' ↦ f (some ⟨b, r'⟩)) a) = (0, fun r' ↦ f (some ⟨a, r'⟩)) := by
          rw [Finset.sum_eq_single a (fun b _ hba ↦ DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba))
            (fun ha ↦ absurd (Finset.mem_univ a) ha), DirectSum.of_eq_same]
        simp only [DirectSum.lof_eq_of, hs]
      change (DirectSum.of (AugSpace k i d') i (fun _ ↦ f none, 0) a).2 r +
        (∑ b : Q, DirectSum.lof k Q (AugSpace k i d') b
          (0, fun r' ↦ f (some ⟨b, r'⟩)) a).2 r = f (some ⟨a, r⟩)
      rw [h1, zero_add, h2]

private lemma flatAugEquiv_apply_none {k : Type u} [Field k] (Q : Type v) [Fintype Q]
    [DecidableEq Q] (i : Q) (d' : Q → ℕ) (w : DirectSum Q (AugSpace k i d')) :
    flatAugEquiv k Q i d' w none = (w i).1 (Fin.cast (ite_eq_left rfl).symm 0) := rfl

private lemma flatAugEquiv_apply_some {k : Type u} [Field k] (Q : Type v) [Fintype Q]
    [DecidableEq Q] (i : Q) (d' : Q → ℕ) (w : DirectSum Q (AugSpace k i d'))
    (p : Σ a : Q, Fin (d' a)) :
    flatAugEquiv k Q i d' w (some p) = (w p.1).2 p.2 := rfl

private def endEquivOfFlat {k A κ : Type*} [Field k] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Module k A] (e : A ≃ₗ[k] (κ → k)) :
    Module.End k A ≃ₗ[k] Matrix κ κ k where
  toFun T := LinearMap.toMatrix' (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap)
  invFun M := e.symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.toLinearMap
  map_add' _ _ := Matrix.ext fun _ _ ↦ by simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by simp [LinearMap.smul_comp, LinearMap.comp_smul]
  left_inv T := LinearMap.ext fun w ↦ e.injective <| by
    change e (e.symm ((LinearMap.toMatrix' _).mulVecLin (e w))) = e (T w)
    rw [e.apply_symm_apply, LinearMap.mulVecLin_toMatrix']
    simp
  right_inv M := Matrix.ext fun p q ↦ by
    change LinearMap.toMatrix' (e.toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ
      M.mulVecLin ∘ₗ e.toLinearMap ∘ₗ e.symm.toLinearMap) p q = M p q
    simp

private lemma endEquivOfFlat_apply {k A κ : Type*} [Field k] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Module k A] (e : A ≃ₗ[k] (κ → k)) (T : Module.End k A) :
    endEquivOfFlat e T = LinearMap.toMatrix' (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) := rfl

private lemma endEquivOfFlat_mul {k A κ : Type*} [Field k] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Module k A] (e : A ≃ₗ[k] (κ → k)) (T₁ T₂ : Module.End k A) :
    endEquivOfFlat e (T₂ ∘ₗ T₁) = endEquivOfFlat e T₂ * endEquivOfFlat e T₁ := by
  change LinearMap.toMatrix' (e.toLinearMap ∘ₗ (T₂ ∘ₗ T₁) ∘ₗ e.symm.toLinearMap) =
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ T₂ ∘ₗ e.symm.toLinearMap) *
      LinearMap.toMatrix' (e.toLinearMap ∘ₗ T₁ ∘ₗ e.symm.toLinearMap)
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  exact LinearMap.ext fun _ ↦ by simp

private lemma endEquivOfFlat_symm_apply {k A κ : Type*} [Field k] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Module k A] (e : A ≃ₗ[k] (κ → k)) (M : Matrix κ κ k) (v : κ → k) :
    (endEquivOfFlat e).symm M (e.symm v) = e.symm (M *ᵥ v) := by
  change (e.symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.toLinearMap) (e.symm v) = e.symm (M *ᵥ v)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    e.apply_symm_apply, Matrix.mulVecLin_apply]

private lemma apply_endEquivOfFlat_symm {k A κ : Type*} [Field k] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Module k A] (e : A ≃ₗ[k] (κ → k)) (M : Matrix κ κ k) (w : A) :
    e ((endEquivOfFlat e).symm M w) = M *ᵥ e w := by
  change e ((e.symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.toLinearMap) w) = M *ᵥ e w
  simp

private noncomputable def repPathEnd {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : TauCeti.RepSpace k Q V) {a b : Q} (p : Path a b) : Module.End k (DirectSum Q V) :=
  TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩

private theorem repPathEnd_apply {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : TauCeti.RepSpace k Q V) {a b : Q} (p : Path a b) (z : DirectSum Q V) :
    repPathEnd x p z =
      DirectSum.lof k Q V b (x.evalPath p (DirectSum.component k Q V a z)) := by
  have h := TauCeti.QuiverRep.pathEnd_mk_apply k Q x.toQuiverRep p z
  change repPathEnd x p z =
    DirectSum.lof k Q V b (TauCeti.QuiverRep.mapₗ k Q x.toQuiverRep p
      (DirectSum.component k Q V a z)) at h
  rw [h, TauCeti.RepSpace.mapₗ_toQuiverRep]; rfl

private theorem repPathEnd_comp {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : TauCeti.RepSpace k Q V) {a b c : Q} (p : Path a b) (q : Path b c) :
    repPathEnd x (p.comp q) = repPathEnd x q ∘ₗ repPathEnd x p :=
  (TauCeti.QuiverRep.pathEnd_mul_pathEnd_of_comp k Q x.toQuiverRep q p).symm

private theorem repPathEnd_comp_ne {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : TauCeti.RepSpace k Q V) {a₁ b₁ a₂ b₂ : Q} (p₁ : Path a₁ b₁) (p₂ : Path a₂ b₂)
    (hba : b₁ ≠ a₂) :
    repPathEnd x p₂ ∘ₗ repPathEnd x p₁ = 0 :=
  TauCeti.QuiverRep.pathEnd_mul_pathEnd_of_not_composable k Q x.toQuiverRep
    (x := ⟨a₂, b₂, p₂⟩) (y := ⟨a₁, b₁, p₁⟩) hba

private theorem repPathEnd_span_eq_top {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : TauCeti.RepSpace k Q V) :
    x.IsPosBurnsideSurjective ↔
      Submodule.span k (Set.range fun p : Σ (a b : Q), {q : Path a b // 0 < q.length} ↦
        repPathEnd x p.2.2.val) = ⊤ :=
  TauCeti.RepSpace.isPosBurnsideSurjective_iff x

private def castHomSrc {Q : Type v} [Quiver.{w} Q] {a b c : Q} : a = b → (a ⟶ c) → (b ⟶ c)
  | rfl, e => e

private def castHomTgt {Q : Type v} [Quiver.{w} Q] {a b c : Q} : b = c → (a ⟶ b) → (a ⟶ c)
  | rfl, e => e

private def deformRepSpace {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [DecidableEq Q]
    (i : Q) (d' : Q → ℕ) (x' : TauCeti.RepSpace k Q (fun a ↦ Fin (d' a) → k))
    (β : ∀ b : Q, (i ⟶ b) → (Fin (d' b) → k))
    (α : ∀ a : Q, (a ⟶ i) → ((Fin (d' a) → k) →ₗ[k] k)) (t s : k) :
    TauCeti.RepSpace k Q (AugSpace k i d') :=
  fun a b e ↦
    { toFun := fun v ↦
        ( (if hb : b = i then fun _ ↦ t * α a (castHomTgt hb e) v.2 else 0),
          (if ha : a = i then
            fun r' ↦ s * v.1 ⟨0, by rw [ite_eq_left ha]; omega⟩ * β b (castHomSrc ha e) r'
          else 0) +
            x' a b e v.2 )
      map_add' := fun u v ↦ Prod.ext
        (funext fun _ ↦ by dsimp; split_ifs <;> simp [map_add, mul_add])
        (funext fun _ ↦ by
          dsimp; split_ifs with ha
          · simp [Pi.add_apply, map_add]; ring
          · simp [map_add])
      map_smul' := fun c v ↦ Prod.ext (funext fun _ ↦ by dsimp; split_ifs <;> simp [map_smul]; ring)
        (funext fun _ ↦ by
          dsimp; split_ifs with ha
          · simp [Pi.smul_apply, smul_eq_mul, map_smul]; ring
          · simp [map_smul]) }

private abbrev FreePath (Q : Type v) [Quiver.{w} Q] :=
  Σ (a b : Q), {p : Path a b // 0 < p.length}

private abbrev FreeComb (k : Type u) [Field k] (Q : Type v) [Quiver.{w} Q] :=
  FreePath Q →₀ k

private noncomputable def dualOfFlat {k : Type u} [Field k] {W' κ' : Type*}
    [Fintype κ'] [DecidableEq κ'] [AddCommGroup W'] [Module k W']
    (bFlat : W' ≃ₗ[k] (κ' → k)) : (κ' → k) ≃ₗ[k] (W' →ₗ[k] k) where
  toFun θ :=
    { toFun := fun w ↦ θ ⬝ᵥ bFlat w
      map_add' := fun w₁ w₂ ↦ by simp [map_add, dotProduct_add]
      map_smul' := fun c w ↦ by simp [map_smul, dotProduct_smul] }
  invFun φ p := φ (bFlat.symm (Pi.single p 1))
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_dotProduct]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_dotProduct]
  left_inv θ := funext fun p ↦ by
    change θ ⬝ᵥ bFlat (bFlat.symm (Pi.single p 1)) = θ p
    rw [bFlat.apply_symm_apply]; simp
  right_inv φ := LinearMap.ext fun w ↦ by
    change (fun p ↦ φ (bFlat.symm (Pi.single p 1))) ⬝ᵥ bFlat w = φ w
    have hsum : ∑ p : κ', φ (bFlat.symm (Pi.single p 1)) * bFlat w p =
        φ (bFlat.symm (∑ p : κ', bFlat w p • Pi.single p 1)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp only [map_smul, smul_eq_mul, mul_comm]
    have hvec : (∑ p : κ', bFlat w p • Pi.single p (1 : k)) = bFlat w :=
      funext fun q ↦ by simp [Pi.single_apply]
    rw [dotProduct, hsum, hvec, bFlat.symm_apply_apply]

private lemma dualOfFlat_mulVec {k : Type u} [Field k] {W' κ' : Type*}
    [Fintype κ'] [DecidableEq κ'] [AddCommGroup W'] [Module k W']
    (bFlat : W' ≃ₗ[k] (κ' → k)) (M : Matrix κ' κ' k) (θ : κ' → k) (w : W') :
    dualOfFlat bFlat (Mᵀ *ᵥ θ) w = dualOfFlat bFlat θ ((endEquivOfFlat bFlat).symm M w) := by
  change (Mᵀ *ᵥ θ) ⬝ᵥ bFlat w = θ ⬝ᵥ bFlat ((endEquivOfFlat bFlat).symm M w)
  rw [apply_endEquivOfFlat_symm bFlat M w, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

private noncomputable def unitDecArr {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [Fintype Q] [DecidableEq Q] (i : Q) (d' : Q → ℕ)
    (x' : TauCeti.RepSpace k Q (fun a ↦ Fin (d' a) → k))
    (β : ∀ b : Q, (i ⟶ b) → (Fin (d' b) → k))
    (α : ∀ a : Q, (a ⟶ i) → ((Fin (d' a) → k) →ₗ[k] k)) :
    ∀ {a b : Q}, (a ⟶ b) → Block4 (Σ a : Q, Fin (d' a)) k := fun {a b} e ↦
  let bFlat := flatBaseEquiv k Q d'
  { phi := endEquivOfFlat bFlat (repPathEnd x' e.toPath)
    psi := if ha : a = i then
      bFlat (DirectSum.lof k Q (fun a ↦ Fin (d' a) → k) b (β b (castHomSrc ha e))) else 0
    theta := if hb : b = i then fun ⟨c, r⟩ ↦
      if hc : c = a then α a (castHomTgt hb e) (Pi.single (Fin.cast (congrArg d' hc) r) 1)
      else 0
      else 0
    omega := 0 }

private noncomputable def block0Comb {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {κ' : Type*} [Fintype κ'] (arr : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k)
    (C : FreeComb k Q) : Block4 κ' k :=
  C.sum fun p c ↦ smulBlock4 c (blockPosPath 0 0 arr p.2.2.val)

private lemma block0Comb_zero {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {κ' : Type*} [Fintype κ'] (arr : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k) :
    block0Comb arr (0 : FreeComb k Q) = 0 := by
  dsimp only [block0Comb]; exact Finsupp.sum_zero_index

private lemma block0Comb_add {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {κ' : Type*} [Fintype κ'] (arr : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k)
    (C₁ C₂ : FreeComb k Q) :
    block0Comb arr (C₁ + C₂) = block0Comb arr C₁ + block0Comb arr C₂ :=
  Finsupp.sum_add_index' (fun _ ↦ smulBlock4_zero_left _)
    (fun _ c₁ c₂ ↦ smulBlock4_add_left c₁ c₂ _)

private lemma block0Comb_smul {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {κ' : Type*} [Fintype κ'] (arr : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k)
    (c : k) (C : FreeComb k Q) :
    block0Comb arr (c • C) = smulBlock4 c (block0Comb arr C) := by
  have hsm0 : smulBlock4 c (0 : Block4 κ' k) = 0 := by ext i j <;> simp [smulBlock4]
  have hsmadd : ∀ B₁ B₂ : Block4 κ' k,
      smulBlock4 c (B₁ + B₂) = smulBlock4 c B₁ + smulBlock4 c B₂ := fun B₁ B₂ ↦ by
    ext i j <;> simp [smulBlock4, smul_add, mul_add]
  have hsmsmul : ∀ a : k, ∀ B : Block4 κ' k,
      smulBlock4 (c * a) B = smulBlock4 c (smulBlock4 a B) := fun a B ↦ by
    ext i j <;> simp [smulBlock4, mul_smul, mul_assoc]
  induction C using Finsupp.induction_linear with
  | zero => rw [smul_zero, block0Comb_zero, hsm0]
  | add C₁ C₂ ih₁ ih₂ => rw [smul_add, block0Comb_add, ih₁, ih₂, block0Comb_add, hsmadd]
  | single p a =>
    dsimp only [block0Comb]
    rw [Finsupp.smul_single, Finsupp.sum_single_index (smulBlock4_zero_left _),
      Finsupp.sum_single_index (smulBlock4_zero_left _), smul_eq_mul, hsmsmul]

private lemma block0Comb_single {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {κ' : Type*} [Fintype κ'] (arr : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k)
    {a b : Q} (p : Path a b) (hp : 0 < p.length) :
    block0Comb arr (Finsupp.single ⟨a, b, p, hp⟩ 1) = blockPosPath 0 0 arr p := by
  dsimp only [block0Comb]
  rw [Finsupp.sum_single_index (smulBlock4_zero_left _)]
  refine Block4.ext ?_ ?_ ?_ ?_ <;> simp [smulBlock4]

private noncomputable def compPathComb {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] (p₁ p₂ : FreePath Q) : FreeComb k Q :=
  if h : p₁.2.1 = p₂.1 then
    Finsupp.single ⟨p₁.1, p₂.2.1, p₁.2.2.val.comp
        (h.symm ▸ p₂.2.2.val), by simp [p₁.2.2.property]⟩ 1
  else 0

private noncomputable def compComb {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] (C₁ C₂ : FreeComb k Q) : FreeComb k Q :=
  C₁.sum fun p₁ c₁ ↦ C₂.sum fun p₂ c₂ ↦ (c₁ * c₂) • compPathComb p₁ p₂

section UnitDecLemmas

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Fintype Q] [DecidableEq Q]
  (i : Q) (d' : Q → ℕ)
  (x' : TauCeti.RepSpace k Q (fun a ↦ Fin (d' a) → k))
  (β : ∀ b : Q, (i ⟶ b) → (Fin (d' b) → k))
  (α : ∀ a : Q, (a ⟶ i) → ((Fin (d' a) → k) →ₗ[k] k))

private lemma unitDec_phi_single {a b : Q} (p : Path a b) (hp : 0 < p.length) :
    (blockPosPath 0 0 (unitDecArr i d' x' β α) p).phi =
      endEquivOfFlat (flatBaseEquiv k Q d') (repPathEnd x' p) := by
  induction p with
  | nil => simp at hp
  | @cons c b q e ih =>
    cases q with
    | nil => rw [blockPosPath_singleton]; rfl
    | cons q' e' =>
      have ih' := ih (by simp)
      have hm : (blockPosPath 0 0 (unitDecArr i d' x' β α) ((q'.cons e').cons e)).phi =
          (unitDecArr i d' x' β α e).phi *
            (blockPosPath 0 0 (unitDecArr i d' x' β α) (q'.cons e')).phi := by
        rw [blockPosPath_cons_cons]; simp [mulJet]
      rw [hm, ih']
      dsimp only [unitDecArr]
      rw [← endEquivOfFlat_mul, ← repPathEnd_comp]
      rfl

private lemma unitDec_psi_support {a b : Q} (p : Path a b) (hp : 0 < p.length) (c : Q)
    (hcb : c ≠ b) :
    ((flatBaseEquiv k Q d').symm (blockPosPath 0 0 (unitDecArr i d' x' β α) p).psi) c = 0 := by
  let bFlat := flatBaseEquiv k Q d'
  induction p with
  | nil => simp at hp
  | @cons d b q e _ =>
    cases q with
    | nil =>
      rw [blockPosPath_singleton]; dsimp only [unitDecArr]
      split_ifs with ha
      · rw [bFlat.symm_apply_apply, DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne _ _ _ hcb
      · rw [map_zero]; rfl
    | cons q' e' =>
      rw [blockPosPath_cons_cons]
      have hpsi : (mulJet 0 0 (unitDecArr i d' x' β α e)
          (blockPosPath 0 0 (unitDecArr i d' x' β α) (q'.cons e'))).psi =
          (unitDecArr i d' x' β α e).phi *ᵥ
            (blockPosPath 0 0 (unitDecArr i d' x' β α) (q'.cons e')).psi := by
        simp [mulJet]
      rw [hpsi, ← endEquivOfFlat_symm_apply bFlat]
      have hphi_e : (endEquivOfFlat bFlat).symm (unitDecArr i d' x' β α e).phi =
          repPathEnd x' e.toPath := by
        change (endEquivOfFlat bFlat).symm (endEquivOfFlat bFlat (repPathEnd x' e.toPath)) = _
        rw [(endEquivOfFlat bFlat).symm_apply_apply]
      change ((endEquivOfFlat bFlat).symm (unitDecArr i d' x' β α e).phi _) c = 0
      rw [hphi_e, repPathEnd_apply, DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne _ _ _ hcb

private lemma unitDec_theta_support {a b : Q} (p : Path a b) (hp : 0 < p.length)
    (c : Q) (hca : c ≠ a) (v : Fin (d' c) → k) :
    dualOfFlat (flatBaseEquiv k Q d') (blockPosPath 0 0 (unitDecArr i d' x' β α) p).theta
      (DirectSum.lof k Q (fun u ↦ Fin (d' u) → k) c v) = 0 := by
  let bFlat := flatBaseEquiv k Q d'
  let V' : Q → Type _ := fun u ↦ Fin (d' u) → k
  induction p with
  | nil => simp at hp
  | @cons d b q e _ =>
    cases q with
    | nil =>
      rw [blockPosPath_singleton]
      change (unitDecArr i d' x' β α e).theta ⬝ᵥ bFlat (DirectSum.lof k Q V' c v) = 0
      dsimp only [unitDecArr]
      split_ifs with hb
      · rw [dotProduct, Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hc' : c' = a
        · subst hc'
          have hof : bFlat (DirectSum.lof k Q V' c v) ⟨c', r⟩ = 0 := by
            change DirectSum.lof k Q V' c v c' r = 0
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hca.symm]; rfl
          rw [hof, mul_zero]
        · dsimp only; rw [dite_eq_right hc', zero_mul]
      · simp
    | cons q' e' =>
      have htheta : (blockPosPath 0 0 (unitDecArr i d' x' β α) ((q'.cons e').cons e)).theta =
          (blockPosPath 0 0 (unitDecArr i d' x' β α) (q'.cons e')).phiᵀ *ᵥ
            (unitDecArr i d' x' β α e).theta := by
        rw [blockPosPath_cons_cons]; simp [mulJet]
      rw [htheta, dualOfFlat_mulVec, unitDec_phi_single i d' x' β α _ (by simp),
        (endEquivOfFlat bFlat).symm_apply_apply, repPathEnd_apply]
      have hcomp0 : DirectSum.component k Q V' a (DirectSum.lof k Q V' c v) = 0 := by
        rw [DirectSum.component.of, dite_eq_right hca]
      rw [hcomp0, map_zero, map_zero, map_zero]

private lemma unitDec_block0Comb_comp (C₁ C₂ : FreeComb k Q) :
    block0Comb (unitDecArr i d' x' β α) (compComb C₁ C₂) =
      mulJet 0 0 (block0Comb (unitDecArr i d' x' β α) C₂)
        (block0Comb (unitDecArr i d' x' β α) C₁) := by
  let arr : ∀ {a b : Q}, (a ⟶ b) → Block4 (Σ u : Q, Fin (d' u)) k :=
    fun e ↦ unitDecArr i d' x' β α e
  let bFlat := flatBaseEquiv k Q d'
  let endEquiv := endEquivOfFlat bFlat
  let dualOfVec := dualOfFlat bFlat
  let V' : Q → Type _ := fun u ↦ Fin (d' u) → k
  have hsingle_val : ∀ (p : FreePath Q) (c : k),
      block0Comb arr (Finsupp.single p c) = smulBlock4 c (blockPosPath 0 0 arr p.2.2.val) :=
    fun p c ↦ Finsupp.sum_single_index (smulBlock4_zero_left _)
  have hsingle : ∀ p₁ p₂ : FreePath Q,
      block0Comb arr (compPathComb p₁ p₂) =
        mulJet 0 0 (blockPosPath 0 0 arr p₂.2.2.val) (blockPosPath 0 0 arr p₁.2.2.val) := by
    rintro ⟨a₁, b₁, p₁, hp₁⟩ ⟨a₂, b₂, p₂, hp₂⟩
    by_cases hba : b₁ = a₂
    · subst hba; dsimp only [compPathComb]; rw [dite_eq_left rfl, block0Comb_single]
      exact blockPosPath_comp arr p₁ p₂ hp₁ hp₂
    · dsimp only [compPathComb]; rw [dite_eq_right hba, block0Comb_zero]
      set B₁ := blockPosPath (0 : k) 0 arr p₁
      set B₂ := blockPosPath (0 : k) 0 arr p₂
      have hphi0 : B₂.phi * B₁.phi = 0 := by
        dsimp only [B₁, B₂]
        rw [unitDec_phi_single i d' x' β α p₂ hp₂, unitDec_phi_single i d' x' β α p₁ hp₁,
          ← endEquivOfFlat_mul, repPathEnd_comp_ne x' p₁ p₂ hba, map_zero]
      have hpsi0 : B₂.phi *ᵥ B₁.psi = 0 := by
        apply bFlat.symm.injective
        rw [← endEquivOfFlat_symm_apply bFlat, map_zero]
        dsimp only [B₂]
        rw [unitDec_phi_single i d' x' β α p₂ hp₂, endEquiv.symm_apply_apply, repPathEnd_apply]
        have hcomp0 : DirectSum.component k Q V' a₂ (bFlat.symm B₁.psi) = 0 :=
          unitDec_psi_support i d' x' β α p₁ hp₁ a₂ (Ne.symm hba)
        rw [hcomp0, map_zero, map_zero]
      have htheta0 : B₁.phiᵀ *ᵥ B₂.theta = 0 := by
        apply dualOfVec.injective; rw [map_zero]; refine LinearMap.ext fun w ↦ ?_
        rw [dualOfFlat_mulVec, LinearMap.zero_apply]
        dsimp only [B₁]
        rw [unitDec_phi_single i d' x' β α p₁ hp₁, endEquiv.symm_apply_apply, repPathEnd_apply]
        exact unitDec_theta_support i d' x' β α p₂ hp₂ b₁ hba _
      have homega0 : B₂.theta ⬝ᵥ B₁.psi = 0 := by
        rw [← bFlat.apply_symm_apply B₁.psi]
        change dualOfVec B₂.theta (bFlat.symm B₁.psi) = 0
        have hw : bFlat.symm B₁.psi = DirectSum.lof k Q V' b₁ (bFlat.symm B₁.psi b₁) := by
          refine DFinsupp.ext fun c ↦ ?_
          by_cases hc : c = b₁
          · subst hc; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
          · rw [unitDec_psi_support i d' x' β α p₁ hp₁ c hc,
              DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hc]
        rw [hw]; exact unitDec_theta_support i d' x' β α p₂ hp₂ b₁ hba _
      refine Block4.ext ?_ ?_ ?_ ?_ <;> dsimp only [mulJet] <;>
        simp [hphi0, hpsi0, htheta0, homega0]
  have hcomp_single : ∀ (p₁ : FreePath Q) (C₂' : FreeComb k Q),
      block0Comb arr (C₂'.sum fun p₂ c₂ ↦ c₂ • compPathComb p₁ p₂) =
        mulJet 0 0 (block0Comb arr C₂') (blockPosPath 0 0 arr p₁.2.2.val) := by
    intro p₁ C₂'
    induction C₂' using Finsupp.induction_linear with
    | zero => simp [Finsupp.sum_zero_index, block0Comb_zero, mulJet_zero_zero_right]
    | add C₂' C₂'' ih ih' =>
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul]),
        block0Comb_add, ih, ih', block0Comb_add, mulJet_zero_add_right]
    | single p₂ c₂ =>
      rw [Finsupp.sum_single_index (by simp), block0Comb_smul, hsingle,
        hsingle_val, mulJet_zero_smul_right]
  dsimp only [compComb]
  induction C₁ using Finsupp.induction_linear with
  | zero => simp [Finsupp.sum_zero_index, block0Comb_zero, mulJet_zero_zero_left]
  | add C₁ C₁' ih ih' =>
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun p₁ c₁ c₁' ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun p₂ _ ↦ by rw [add_mul, add_smul]),
      block0Comb_add, ih, ih', block0Comb_add, mulJet_zero_add_left]
  | single p₁ c₁ =>
    have hfactor : (C₂.sum fun p₂ c₂ ↦ (c₁ * c₂) • compPathComb (k := k) p₁ p₂) =
        c₁ • (C₂.sum fun p₂ c₂ ↦ c₂ • compPathComb (k := k) p₁ p₂) := by
      rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun p₂ _ ↦ (smul_smul _ _ _).symm
    rw [Finsupp.sum_single_index (by simp), hfactor, block0Comb_smul,
      hcomp_single, hsingle_val, mulJet_zero_smul_left]

private lemma unitDec_exists_basis (hd'i : 0 < d' i) (hx' : x'.IsPosBurnsideSurjective)
    (hβ : β ∉ LinearMap.range
      ({ toFun := fun v b e ↦ x' i b e v
         map_add' := fun u v ↦ funext fun _ ↦ funext fun _ ↦ map_add _ u v
         map_smul' := fun c u ↦ funext fun _ ↦ funext fun _ ↦ map_smul _ c u } :
        (Fin (d' i) → k) →ₗ[k] (∀ b : Q, (i ⟶ b) → (Fin (d' b) → k))))
    (hα : α ∉ LinearMap.range
      ({ toFun := fun ξ a e ↦ ξ.comp (x' a i e)
         map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
         map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl } :
        ((Fin (d' i) → k) →ₗ[k] k) →ₗ[k] (∀ a : Q, (a ⟶ i) → ((Fin (d' a) → k) →ₗ[k] k)))) :
    ∃ Cbasis : Option (Σ a : Q, Fin (d' a)) × Option (Σ a : Q, Fin (d' a)) → FreeComb k Q,
      ∀ τ τ', rawEntry (block0Comb (unitDecArr i d' x' β α) (Cbasis τ)) τ' =
        if τ' = τ then 1 else 0 := by
  classical
  let V' : Q → Type _ := fun a ↦ Fin (d' a) → k
  let W' := DirectSum Q V'
  let κ' := Σ a : Q, Fin (d' a)
  let bFlat := flatBaseEquiv k Q d'
  let endEquiv := endEquivOfFlat bFlat
  let dualOfVec := dualOfFlat bFlat
  let arr : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k := fun e ↦ unitDecArr i d' x' β α e
  let Φ : FreeComb k Q →ₗ[k] Module.End k W' :=
    { toFun := fun C ↦ endEquiv.symm (block0Comb arr C).phi
      map_add' := fun _ _ ↦ by rw [block0Comb_add]; exact map_add endEquiv.symm _ _
      map_smul' := fun _ _ ↦ by rw [block0Comb_smul]; exact map_smul endEquiv.symm _ _ }
  let Ψ : FreeComb k Q →ₗ[k] W' :=
    { toFun := fun C ↦ bFlat.symm (block0Comb arr C).psi
      map_add' := fun _ _ ↦ by rw [block0Comb_add]; exact map_add bFlat.symm _ _
      map_smul' := fun _ _ ↦ by rw [block0Comb_smul]; exact map_smul bFlat.symm _ _ }
  let Θ : FreeComb k Q →ₗ[k] (W' →ₗ[k] k) :=
    { toFun := fun C ↦ dualOfVec (block0Comb arr C).theta
      map_add' := fun _ _ ↦ by rw [block0Comb_add]; exact map_add dualOfVec _ _
      map_smul' := fun _ _ ↦ by rw [block0Comb_smul]; exact map_smul dualOfVec _ _ }
  let Ω : FreeComb k Q →ₗ[k] k :=
    { toFun := fun C ↦ (block0Comb arr C).omega
      map_add' := fun _ _ ↦ by rw [block0Comb_add]; rfl
      map_smul' := fun _ _ ↦ by rw [block0Comb_smul]; rfl }
  have hΦ_single : ∀ {a b : Q} (p : Path a b) (hp : 0 < p.length),
      Φ (Finsupp.single ⟨a, b, p, hp⟩ 1) = repPathEnd x' p := fun {a b} p hp ↦ by
    change endEquiv.symm (block0Comb arr (Finsupp.single ⟨a, b, p, hp⟩ 1)).phi = repPathEnd x' p
    rw [block0Comb_single arr p hp, unitDec_phi_single i d' x' β α p hp, endEquiv.symm_apply_apply]
  have hΦ_surj : Function.Surjective Φ := fun T ↦ by
    rw [repPathEnd_span_eq_top] at hx'
    have hT : T ∈ Submodule.span k (Set.range fun p : FreePath Q ↦ repPathEnd x' p.2.2.val) := by
      rw [hx']; trivial
    refine Submodule.span_induction (p := fun U _ ↦ ∃ C : FreeComb k Q, Φ C = U)
      ?_ ?_ ?_ ?_ hT
    · rintro _ ⟨⟨a, b, p, hp⟩, rfl⟩; exact ⟨Finsupp.single ⟨a, b, p, hp⟩ 1, hΦ_single p hp⟩
    · exact ⟨0, map_zero Φ⟩
    · rintro _ _ _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩; exact ⟨C₁ + C₂, map_add Φ C₁ C₂⟩
    · rintro c _ _ ⟨C, rfl⟩; exact ⟨c • C, map_smul Φ c C⟩
  have hΦ_comp : ∀ C₁ C₂ : FreeComb k Q, Φ (compComb C₁ C₂) = Φ C₂ ∘ₗ Φ C₁ := fun C₁ C₂ ↦ by
    change endEquiv.symm (block0Comb arr (compComb C₁ C₂)).phi =
      endEquiv.symm (block0Comb arr C₂).phi ∘ₗ endEquiv.symm (block0Comb arr C₁).phi
    rw [unitDec_block0Comb_comp]
    apply endEquiv.injective
    rw [endEquiv.apply_symm_apply, endEquivOfFlat_mul, endEquiv.apply_symm_apply,
      endEquiv.apply_symm_apply]
    simp [mulJet, arr]
  have hΨ_comp : ∀ C₁ C₂ : FreeComb k Q, Ψ (compComb C₁ C₂) = Φ C₂ (Ψ C₁) := fun C₁ C₂ ↦ by
    change bFlat.symm (block0Comb arr (compComb C₁ C₂)).psi =
      endEquiv.symm (block0Comb arr C₂).phi (bFlat.symm (block0Comb arr C₁).psi)
    rw [unitDec_block0Comb_comp]
    have hpsi : (mulJet 0 0 (block0Comb arr C₂) (block0Comb arr C₁)).psi =
        (block0Comb arr C₂).phi *ᵥ (block0Comb arr C₁).psi := by simp [mulJet]
    rw [hpsi, ← bFlat.apply_symm_apply (block0Comb arr C₁).psi, ← endEquivOfFlat_symm_apply bFlat]
  have hΘ_comp : ∀ C₁ C₂ : FreeComb k Q, Θ (compComb C₁ C₂) = Θ C₂ ∘ₗ Φ C₁ := fun C₁ C₂ ↦ by
    change dualOfVec (block0Comb arr (compComb C₁ C₂)).theta =
      dualOfVec (block0Comb arr C₂).theta ∘ₗ endEquiv.symm (block0Comb arr C₁).phi
    rw [unitDec_block0Comb_comp]
    have htheta : (mulJet 0 0 (block0Comb arr C₂) (block0Comb arr C₁)).theta =
        (block0Comb arr C₁).phiᵀ *ᵥ (block0Comb arr C₂).theta := by simp [mulJet]
    exact LinearMap.ext fun w ↦ by rw [htheta, LinearMap.comp_apply, dualOfFlat_mulVec]
  have hΩ_comp : ∀ C₁ C₂ : FreeComb k Q, Ω (compComb C₁ C₂) = Θ C₂ (Ψ C₁) := fun C₁ C₂ ↦ by
    change (block0Comb arr (compComb C₁ C₂)).omega =
      dualOfVec (block0Comb arr C₂).theta (bFlat.symm (block0Comb arr C₁).psi)
    rw [unitDec_block0Comb_comp]
    have homega : (mulJet 0 0 (block0Comb arr C₂) (block0Comb arr C₁)).omega =
        (block0Comb arr C₂).theta ⬝ᵥ (block0Comb arr C₁).psi := by simp [mulJet]
    change (mulJet 0 0 (block0Comb arr C₂) (block0Comb arr C₁)).omega =
      (block0Comb arr C₂).theta ⬝ᵥ bFlat (bFlat.symm (block0Comb arr C₁).psi)
    rw [homega, bFlat.apply_symm_apply]
  have hex_kerΦ_Ψ : ∃ Cψ : FreeComb k Q, Φ Cψ = 0 ∧ Ψ Cψ ≠ 0 := by
    by_contra hno; push Not at hno
    let L : Module.End k W' → W' := fun T ↦ Ψ (hΦ_surj T).choose
    have hL_eq : ∀ C : FreeComb k Q, Ψ C = L (Φ C) := fun C ↦ by
      have hker : Φ (C - (hΦ_surj (Φ C)).choose) = 0 := by
        rw [map_sub, (hΦ_surj (Φ C)).choose_spec, sub_self]
      have hpsi : Ψ (C - (hΦ_surj (Φ C)).choose) = 0 := hno _ hker
      rwa [map_sub, sub_eq_zero] at hpsi
    let w : W' := L 1
    have hLT : ∀ T : Module.End k W', L T = T w := fun T ↦ by
      obtain ⟨C₁, hC₁⟩ := hΦ_surj 1; obtain ⟨C₂, hC₂⟩ := hΦ_surj T
      calc L T = L (Φ C₂ ∘ₗ Φ C₁) := by
              rw [hC₁, hC₂, Module.End.one_eq_id, LinearMap.comp_id]
        _ = L (Φ (compComb C₁ C₂)) := by rw [hΦ_comp]
        _ = Ψ (compComb C₁ C₂) := (hL_eq _).symm
        _ = Φ C₂ (Ψ C₁) := hΨ_comp C₁ C₂
        _ = T (L 1) := by rw [hC₂, hL_eq C₁, hC₁]
    let v₀ : V' i := DirectSum.component k Q V' i w
    refine hβ ⟨v₀, funext fun b ↦ funext fun e ↦ ?_⟩
    let C := Finsupp.single (⟨i, b, e.toPath, by simp⟩ : FreePath Q) (1 : k)
    have h1 : Ψ C = DirectSum.lof k Q V' b (β b e) := by
      change bFlat.symm (block0Comb arr C).psi = _
      dsimp only [C]
      rw [block0Comb_single arr e.toPath (by simp), show e.toPath = Path.nil.cons e from rfl,
        blockPosPath_singleton]
      dsimp only [arr, unitDecArr]; rw [dite_eq_left rfl, bFlat.symm_apply_apply]; rfl
    have h2 : Ψ C = DirectSum.lof k Q V' b (x' i b e v₀) := by
      rw [hL_eq C, hLT]; dsimp only [C]
      rw [hΦ_single e.toPath (by simp), repPathEnd_apply, TauCeti.RepSpace.evalPath_toPath]
    have hres := congrArg (DirectSum.component k Q V' b) (h2.symm.trans h1)
    simp only [DirectSum.component.lof_self] at hres
    exact hres
  have hΦΨ_surj : Function.Surjective
      (fun C ↦ (Φ C, Ψ C) : FreeComb k Q → Module.End k W' × W') := by
    obtain ⟨Cψ, hCψ_Φ, hCψ_Ψ⟩ := hex_kerΦ_Ψ
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : κ', bFlat (Ψ Cψ) p₀ ≠ 0 := by
      by_contra hno; push Not at hno
      exact hCψ_Ψ (bFlat.injective (funext fun p ↦ by simpa using hno p))
    rintro ⟨T, w⟩
    obtain ⟨C₁, hC₁⟩ := hΦ_surj T
    let wRem : W' := w - Ψ C₁
    let S : Module.End k W' :=
      { toFun := fun z ↦ ((bFlat (Ψ Cψ) p₀)⁻¹ * bFlat z p₀) • wRem
        map_add' := fun _ _ ↦ by simp [map_add, mul_add, add_smul]
        map_smul' := fun _ _ ↦ by simp [map_smul, smul_smul]; ring_nf }
    obtain ⟨C₂, hC₂⟩ := hΦ_surj S
    have hSw : S (Ψ Cψ) = wRem := by
      change ((bFlat (Ψ Cψ) p₀)⁻¹ * bFlat (Ψ Cψ) p₀) • wRem = wRem
      rw [inv_mul_cancel₀ hp₀, one_smul]
    exact ⟨C₁ + compComb Cψ C₂, Prod.ext
      (by dsimp only; rw [map_add, hΦ_comp, hCψ_Φ, LinearMap.comp_zero, add_zero, hC₁])
      (by dsimp only; rw [map_add, hΨ_comp, hC₂, hSw, add_sub_cancel])⟩
  have hex_kerΦΨ_Θ : ∃ Cθ : FreeComb k Q, Φ Cθ = 0 ∧ Ψ Cθ = 0 ∧ Θ Cθ ≠ 0 := by
    by_contra hno; push Not at hno
    let N : Module.End k W' → W' → (W' →ₗ[k] k) := fun T w ↦ Θ (hΦΨ_surj (T, w)).choose
    have hN_eq : ∀ C : FreeComb k Q, Θ C = N (Φ C) (Ψ C) := fun C ↦ by
      have hspec := (hΦΨ_surj (Φ C, Ψ C)).choose_spec
      dsimp only at hspec; rw [Prod.mk.injEq] at hspec
      have hkerΦ : Φ (C - (hΦΨ_surj (Φ C, Ψ C)).choose) = 0 := by
        rw [map_sub, hspec.1, sub_self]
      have hkerΨ : Ψ (C - (hΦΨ_surj (Φ C, Ψ C)).choose) = 0 := by
        rw [map_sub, hspec.2, sub_self]
      have htheta : Θ (C - (hΦΨ_surj (Φ C, Ψ C)).choose) = 0 := hno _ hkerΦ hkerΨ
      rwa [map_sub, sub_eq_zero] at htheta
    have hN_zero_w : ∀ w : W', N 0 w = 0 := fun w ↦ by
      obtain ⟨C₂, hC₂⟩ := hΦΨ_surj (0, w); obtain ⟨C₁, hC₁⟩ := hΦΨ_surj (1, 0)
      dsimp only at hC₁ hC₂; rw [Prod.mk.injEq] at hC₁ hC₂
      have hcalc := hN_eq (compComb C₂ C₁)
      rw [hΦ_comp, hΨ_comp, hΘ_comp, hC₂.1, hC₁.1, hC₂.2, Module.End.one_eq_id, LinearMap.id_comp,
        LinearMap.comp_zero, LinearMap.id_apply] at hcalc
      exact hcalc.symm
    have hN_add : ∀ (T₁ T₂ : Module.End k W') (w₁ w₂ : W'),
        N (T₁ + T₂) (w₁ + w₂) = N T₁ w₁ + N T₂ w₂ := fun T₁ T₂ w₁ w₂ ↦ by
      obtain ⟨C₁, hC₁⟩ := hΦΨ_surj (T₁, w₁); obtain ⟨C₂, hC₂⟩ := hΦΨ_surj (T₂, w₂)
      dsimp only at hC₁ hC₂; rw [Prod.mk.injEq] at hC₁ hC₂
      have h1 := hN_eq (C₁ + C₂)
      rw [map_add, map_add, map_add, hN_eq C₁, hN_eq C₂, hC₁.1, hC₁.2, hC₂.1, hC₂.2] at h1
      exact h1.symm
    have hN_eq_zero : ∀ (T : Module.End k W') (w : W'), N T w = N T 0 := fun T w ↦ by
      have h := hN_add T 0 0 w; rwa [add_zero, zero_add, hN_zero_w, add_zero] at h
    let φ₀ : W' →ₗ[k] k := N 1 0
    have hNT : ∀ T : Module.End k W', N T 0 = φ₀ ∘ₗ T := fun T ↦ by
      obtain ⟨C₁, hC₁⟩ := hΦΨ_surj (T, 0); obtain ⟨C₂, hC₂⟩ := hΦΨ_surj (1, 0)
      dsimp only at hC₁ hC₂; rw [Prod.mk.injEq] at hC₁ hC₂
      have hcalc := hN_eq (compComb C₁ C₂)
      rw [hΦ_comp, hΨ_comp, hΘ_comp, hC₂.1, hC₁.1, hC₁.2, Module.End.one_eq_id, LinearMap.id_comp,
        map_zero] at hcalc
      have hC₂_eq : Θ C₂ = φ₀ := by rw [hN_eq C₂, hC₂.1, hC₂.2]
      exact (hC₂_eq ▸ hcalc).symm
    let ξ : V' i →ₗ[k] k := φ₀ ∘ₗ DirectSum.lof k Q V' i
    refine hα ⟨ξ, funext fun a ↦ funext fun e ↦ LinearMap.ext fun v ↦ ?_⟩
    let C := Finsupp.single (⟨a, i, e.toPath, by simp⟩ : FreePath Q) (1 : k)
    have h1 : Θ C (DirectSum.lof k Q V' a v) = α a e v := by
      change dualOfVec (block0Comb arr C).theta (DirectSum.lof k Q V' a v) = α a e v
      dsimp only [C]
      rw [block0Comb_single arr e.toPath (by simp), show e.toPath = Path.nil.cons e from rfl,
        blockPosPath_singleton]
      change (arr e).theta ⬝ᵥ bFlat (DirectSum.lof k Q V' a v) = α a e v
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single a]
      · dsimp only [arr, unitDecArr]
        trans α a e (∑ r : Fin (d' a), v r • Pi.single r 1)
        · rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          have h1 : (if hb : i = i then (fun x : κ' ↦ if hc : x.fst = a then
              α a (castHomTgt hb e) (Pi.single (Fin.cast (congrArg d' hc) x.snd) 1)
              else 0) else 0) ⟨a, r⟩ = α a e (Pi.single r 1) := by
            by_cases hb : i = i
            · rw [dite_eq_left hb]; dsimp only; split_ifs <;> first | contradiction | rfl
            · exact absurd rfl hb
          have hbval : bFlat (DirectSum.lof k Q V' a v) ⟨a, r⟩ = v r := by
            change DirectSum.of V' a v a r = v r; rw [DirectSum.of_eq_same]
          rw [h1, hbval, map_smul, smul_eq_mul, mul_comm]
        · rw [show (∑ r : Fin (d' a), v r • Pi.single r (1 : k)) = v from
            funext fun j ↦ by simp [Pi.single_apply]]
      · intro c _ hca; exact Finset.sum_eq_zero fun r _ ↦ by
          have hof : bFlat (DirectSum.lof k Q V' a v) ⟨c, r⟩ = 0 := by
            change DirectSum.of V' a v c r = 0
            rw [DirectSum.of_eq_of_ne (β := V') _ _ _ hca]; rfl
          rw [hof, mul_zero]
      · exact fun ha' ↦ absurd (Finset.mem_univ a) ha'
    have h2 : Θ C (DirectSum.lof k Q V' a v) = ξ (x' a i e v) := by
      rw [hN_eq C, hN_eq_zero, hNT, LinearMap.comp_apply]
      dsimp only [C]
      rw [hΦ_single e.toPath (by simp), repPathEnd_apply, DirectSum.component.lof_self,
        TauCeti.RepSpace.evalPath_toPath]; rfl
    exact h2.symm.trans h1
  have hΦΨΘ_surj : Function.Surjective
      (fun C ↦ (Φ C, Ψ C, Θ C) : FreeComb k Q → Module.End k W' × W' × (W' →ₗ[k] k)) := by
    obtain ⟨Cθ, hCθ_Φ, hCθ_Ψ, hCθ_Θ⟩ := hex_kerΦΨ_Θ
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : W', Θ Cθ u₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hCθ_Θ (LinearMap.ext hno)
    rintro ⟨T, w, φ⟩
    obtain ⟨C₁, hC₁⟩ := hΦΨ_surj (T, w); dsimp only at hC₁; rw [Prod.mk.injEq] at hC₁
    let φRem : W' →ₗ[k] k := φ - Θ C₁
    let S : Module.End k W' :=
      { toFun := fun z ↦ ((Θ Cθ u₀)⁻¹ * φRem z) • u₀
        map_add' := fun _ _ ↦ by simp [map_add, mul_add, add_smul]
        map_smul' := fun _ _ ↦ by simp [map_smul, smul_smul]; ring_nf }
    obtain ⟨C₂, hC₂⟩ := hΦΨ_surj (S, 0); dsimp only at hC₂; rw [Prod.mk.injEq] at hC₂
    have hcomp_Θ : Θ (compComb C₂ Cθ) = φRem := by
      rw [hΘ_comp, hC₂.1]; refine LinearMap.ext fun z ↦ ?_
      change Θ Cθ (((Θ Cθ u₀)⁻¹ * φRem z) • u₀) = φRem z
      rw [map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hu₀, one_mul]
    exact ⟨C₁ + compComb C₂ Cθ, Prod.ext
      (by dsimp only; rw [map_add, hΦ_comp, hCθ_Φ, LinearMap.zero_comp, add_zero, hC₁.1])
      (Prod.ext
        (by dsimp only; rw [map_add, hΨ_comp, hCθ_Φ, LinearMap.zero_apply, add_zero, hC₁.2])
        (by dsimp only; rw [map_add, hcomp_Θ, add_sub_cancel]))⟩
  have hΦΨΘΩ_surj : Function.Surjective
      (fun C ↦ (Φ C, Ψ C, Θ C, Ω C) :
        FreeComb k Q → Module.End k W' × W' × (W' →ₗ[k] k) × k) := by
    let w₁ : W' := DirectSum.lof k Q V' i (fun _ ↦ 1)
    let φ₁ : W' →ₗ[k] k :=
      { toFun := fun z ↦ bFlat z ⟨i, ⟨0, hd'i⟩⟩
        map_add' := fun _ _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ by simp [map_smul] }
    have hφ₁w₁ : φ₁ w₁ = 1 := by
      change DirectSum.of V' i (fun _ ↦ (1 : k)) i ⟨0, hd'i⟩ = 1
      rw [DirectSum.of_eq_same]
    obtain ⟨C₁, hC₁⟩ := hΦΨΘ_surj (0, w₁, 0); obtain ⟨C₂, hC₂⟩ := hΦΨΘ_surj (0, 0, φ₁)
    dsimp only at hC₁ hC₂; rw [Prod.mk.injEq, Prod.mk.injEq] at hC₁ hC₂
    let Cω : FreeComb k Q := compComb C₁ C₂
    have hCω_Φ : Φ Cω = 0 := by rw [hΦ_comp, hC₂.1, LinearMap.zero_comp]
    have hCω_Ψ : Ψ Cω = 0 := by rw [hΨ_comp, hC₂.1, LinearMap.zero_apply]
    have hCω_Θ : Θ Cω = 0 := by rw [hΘ_comp, hC₁.1, LinearMap.comp_zero]
    have hCω_Ω : Ω Cω = 1 := by rw [hΩ_comp, hC₂.2.2, hC₁.2.1, hφ₁w₁]
    rintro ⟨T, w, φ, c⟩; obtain ⟨C₀, hC₀⟩ := hΦΨΘ_surj (T, w, φ)
    dsimp only at hC₀; rw [Prod.mk.injEq, Prod.mk.injEq] at hC₀
    let cRem : k := c - Ω C₀
    exact ⟨C₀ + cRem • Cω, Prod.ext
      (by dsimp; rw [map_add, map_smul, hCω_Φ, smul_zero, add_zero, hC₀.1]) (Prod.ext
      (by dsimp; rw [map_add, map_smul, hCω_Ψ, smul_zero, add_zero, hC₀.2.1]) (Prod.ext
      (by dsimp; rw [map_add, map_smul, hCω_Θ, smul_zero, add_zero, hC₀.2.2])
      (by dsimp; rw [map_add, map_smul, hCω_Ω, smul_eq_mul, mul_one, add_sub_cancel])))⟩
  have hbasis_comb : ∀ τ : Option κ' × Option κ', ∃ C : FreeComb k Q,
      ∀ τ' : Option κ' × Option κ', rawEntry (block0Comb arr C) τ' = if τ' = τ then 1 else 0 := by
    intro τ
    let Btarget : Block4 κ' k :=
      match τ with
      | (none, none) => ⟨0, 0, 0, 1⟩
      | (none, some j) => ⟨0, 0, Pi.single j 1, 0⟩
      | (some i', none) => ⟨0, Pi.single i' 1, 0, 0⟩
      | (some i', some j) => ⟨Matrix.single i' j 1, 0, 0, 0⟩
    obtain ⟨C, hC⟩ := hΦΨΘΩ_surj
      (endEquiv.symm Btarget.phi, bFlat.symm Btarget.psi, dualOfVec Btarget.theta, Btarget.omega)
    dsimp only at hC; rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hC
    refine ⟨C, fun τ' ↦ ?_⟩
    have hB_eq : block0Comb arr C = Btarget := Block4.ext (endEquiv.symm.injective hC.1)
      (bFlat.symm.injective hC.2.1) (dualOfVec.injective hC.2.2.1) hC.2.2.2
    rw [hB_eq]; rcases τ with ⟨r, c⟩; rcases τ' with ⟨r', c'⟩
    · cases r <;> cases c <;> cases r' <;> cases c'
      all_goals
        simp only [Btarget, rawEntry, Pi.single_apply, Matrix.single_apply,
          Option.some.injEq, Prod.mk.injEq, reduceCtorEq, true_and, and_true]
      all_goals try rfl
      all_goals split_ifs <;> simp_all
  choose Cbasis hCbasis using hbasis_comb
  exact ⟨Cbasis, hCbasis⟩

private lemma unitDec_single_arrow (t₀ s₀ : k) {a b : Q} (e : a ⟶ b) :
    endEquivOfFlat (flatAugEquiv k Q i d')
        (repPathEnd (deformRepSpace i d' x' β α t₀ s₀) e.toPath) =
      embedBlock4 t₀ s₀ (unitDecArr i d' x' β α e) := by
  let V' : Q → Type _ := fun u ↦ Fin (d' u) → k
  let κ' := Σ u : Q, Fin (d' u)
  let bFlat := flatBaseEquiv k Q d'
  let E_aug := flatAugEquiv k Q i d'
  let xDef := deformRepSpace i d' x' β α t₀ s₀
  let arr : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k := fun e ↦ unitDecArr i d' x' β α e
  have hEsym_none : E_aug.symm (Pi.single none (1 : k)) =
      DirectSum.lof k Q (AugSpace k i d') i (fun _ ↦ 1, 0) := by
    apply E_aug.injective; rw [E_aug.apply_symm_apply]; refine funext fun o ↦ ?_
    cases o with
    | none =>
      rw [show E_aug = flatAugEquiv k Q i d' from rfl, flatAugEquiv_apply_none,
        DirectSum.lof_eq_of, DirectSum.of_eq_same]; rfl
    | some p =>
      rcases p with ⟨a', r⟩
      change 0 = (DirectSum.of (AugSpace k i d') i (fun _ ↦ (1 : k), 0) a').2 r
      by_cases hia : i = a'
      · subst hia; rw [DirectSum.of_eq_same]; rfl
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hia)]; rfl
  have hEsym_some : ∀ (c' : Q) (s' : Fin (d' c')),
      E_aug.symm (Pi.single (some (⟨c', s'⟩ : κ')) (1 : k)) =
        DirectSum.lof k Q (AugSpace k i d') c' (0, Pi.single s' 1) := fun c' s' ↦ by
    apply E_aug.injective; rw [E_aug.apply_symm_apply]; refine funext fun o ↦ ?_
    cases o with
    | none =>
      change 0 = (DirectSum.of (AugSpace k i d') c' (0, Pi.single s' (1 : k)) i).1
        (Fin.cast (ite_eq_left rfl).symm 0)
      by_cases hci : c' = i
      · subst hci; rw [DirectSum.of_eq_same]; rfl
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hci)]; rfl
    | some p =>
      rcases p with ⟨a', r⟩
      change (Pi.single (M := fun _ : Option κ' ↦ k) (some (⟨c', s'⟩ : κ')) (1 : k))
          (some (⟨a', r⟩ : κ')) =
        (DirectSum.of (AugSpace k i d') c' (0, Pi.single s' (1 : k)) a').2 r
      by_cases hca : c' = a'
      · subst hca; rw [DirectSum.of_eq_same]; by_cases h : s' = r
        · subst h; simp
        · have hne : (some ⟨c', r⟩ : Option κ') ≠ some ⟨c', s'⟩ := fun h' ↦
              h (eq_of_heq (Sigma.mk.inj (Option.some.inj h')).2).symm
          dsimp only; rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Ne.symm h)]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hca), Pi.single_eq_of_ne fun h ↦
          hca (congrArg Sigma.fst (Option.some.inj h)).symm]; rfl
  have hbFlat_single : ∀ (c' : Q) (s' : Fin (d' c')),
      bFlat.symm (Pi.single (⟨c', s'⟩ : κ') 1) =
        DirectSum.lof k Q V' c' (Pi.single s' 1) := fun c' s' ↦ by
    apply bFlat.injective; rw [bFlat.apply_symm_apply]; refine funext fun ⟨d₀, j₀⟩ ↦ ?_
    change (Pi.single (M := fun _ : κ' ↦ k) (⟨c', s'⟩ : κ') (1 : k)) (⟨d₀, j₀⟩ : κ') =
      DirectSum.of V' c' (Pi.single s' 1) d₀ j₀
    by_cases hcd : c' = d₀
    · subst hcd; rw [DirectSum.of_eq_same]; by_cases h : s' = j₀
      · subst h; simp
      · have hne : (⟨c', j₀⟩ : κ') ≠ ⟨c', s'⟩ := fun h' ↦ h (eq_of_heq (Sigma.mk.inj h').2).symm
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Ne.symm h)]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hcd),
        Pi.single_eq_of_ne fun h ↦ hcd (congrArg Sigma.fst h).symm]; rfl
  refine Matrix.ext fun r c ↦ ?_
  rw [endEquivOfFlat_apply, LinearMap.toMatrix'_apply, LinearMap.coe_comp, LinearMap.coe_comp,
    Function.comp_apply, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap]
  cases c with
  | none =>
    rw [hEsym_none, repPathEnd_apply, TauCeti.RepSpace.evalPath_toPath]
    by_cases hai : a = i
    · subst hai; rw [DirectSum.component.lof_self]
      cases r with
      | none =>
        rw [flatAugEquiv_apply_none, DirectSum.lof_eq_of]
        dsimp only [embedBlock4, Matrix.of_apply, arr, unitDecArr]
        by_cases hba : b = a
        · subst hba; rw [DirectSum.of_eq_same]; simp [deformRepSpace]
        · rw [DirectSum.of_eq_of_ne (β := fun u ↦ AugSpace k a d' u) _ _ _ (Ne.symm hba)]; simp
      | some p =>
        rcases p with ⟨b', r'⟩
        rw [flatAugEquiv_apply_some, DirectSum.lof_eq_of]
        dsimp only [embedBlock4, Matrix.of_apply, arr, unitDecArr]; rw [dite_eq_left rfl]
        by_cases hbb : b = b'
        · subst hbb; rw [DirectSum.of_eq_same]
          simp only [deformRepSpace, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero, mul_one]
          change s₀ * β b e r' = s₀ * DirectSum.of V' b (β b (castHomSrc rfl e)) b r'
          rw [DirectSum.of_eq_same]; rfl
        · rw [DirectSum.of_eq_of_ne (β := fun u ↦ AugSpace k a d' u) _ _ _ (Ne.symm hbb)]
          change 0 = s₀ * DirectSum.of V' b (β b e) b' r'
          rw [DirectSum.of_eq_of_ne (β := V') _ _ _ (Ne.symm hbb)]; exact (mul_zero s₀).symm
    · rw [DirectSum.component.of, dite_eq_right (fun h ↦ hai h.symm), map_zero, map_zero, map_zero]
      cases r with
      | none => simp [embedBlock4, unitDecArr]
      | some p => simp [embedBlock4, unitDecArr, hai]
  | some q =>
    rcases q with ⟨c', s'⟩
    rw [hEsym_some c' s', repPathEnd_apply, TauCeti.RepSpace.evalPath_toPath]
    by_cases hac : a = c'
    · subst hac; rw [DirectSum.component.lof_self]
      cases r with
      | none =>
        rw [flatAugEquiv_apply_none, DirectSum.lof_eq_of]
        dsimp only [embedBlock4, Matrix.of_apply, arr, unitDecArr]
        by_cases hbi : b = i
        · subst hbi; rw [DirectSum.of_eq_same]
          simp only [deformRepSpace, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte]
          have hc : ∀ h : b = b, castHomTgt h e = e := fun h ↦ by rw [Subsingleton.elim h rfl]; rfl
          simp only [hc, Fin.cast_refl, id_eq]
        · rw [DirectSum.of_eq_of_ne (β := fun u ↦ AugSpace k i d' u) _ _ _ (Ne.symm hbi),
            dite_eq_right hbi]; simp
      | some p =>
        rcases p with ⟨b', r'⟩
        rw [flatAugEquiv_apply_some, DirectSum.lof_eq_of]
        change (DirectSum.of (AugSpace k i d') b
          (xDef a b e (0, Pi.single s' 1)) b').2 r' = (arr e).phi ⟨b', r'⟩ ⟨a, s'⟩
        have hphi_eq : (arr e).phi ⟨b', r'⟩ ⟨a, s'⟩ =
            DirectSum.of V' b (x' a b e (Pi.single s' 1)) b' r' := by
          change endEquivOfFlat bFlat (repPathEnd x' e.toPath) ⟨b', r'⟩ ⟨a, s'⟩ = _
          rw [endEquivOfFlat_apply, LinearMap.toMatrix'_apply, LinearMap.coe_comp,
            LinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
                LinearEquiv.coe_toLinearMap,
            LinearEquiv.coe_toLinearMap, hbFlat_single a s', repPathEnd_apply,
            DirectSum.component.lof_self, TauCeti.RepSpace.evalPath_toPath]; rfl
        rw [hphi_eq]
        by_cases hbb : b = b'
        · subst hbb; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          simp only [xDef, deformRepSpace, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
          split_ifs with ha <;> simp
        · rw [DirectSum.of_eq_of_ne (β := fun u ↦ AugSpace k i d' u) _ _ _ (Ne.symm hbb),
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hbb)]; rfl
    · rw [DirectSum.component.of, dite_eq_right (fun h ↦ hac h.symm), map_zero, map_zero, map_zero]
      cases r with
      | none =>
        dsimp only [embedBlock4, Matrix.of_apply, arr, unitDecArr]
        by_cases hbi : b = i
        · rw [dite_eq_left hbi]; dsimp only; rw [dite_eq_right (Ne.symm hac)]; simp
        · rw [dite_eq_right hbi]; simp
      | some p =>
        rcases p with ⟨b', r'⟩; dsimp only [embedBlock4, Matrix.of_apply, arr, unitDecArr]
        change 0 = endEquivOfFlat bFlat (repPathEnd x' e.toPath) ⟨b', r'⟩ ⟨c', s'⟩
        rw [endEquivOfFlat_apply, LinearMap.toMatrix'_apply, LinearMap.coe_comp,
          LinearMap.coe_comp, Function.comp_apply, Function.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.coe_toLinearMap, hbFlat_single c' s', repPathEnd_apply,
              DirectSum.component.of,
          dite_eq_right (fun h ↦ hac h.symm), map_zero, map_zero, map_zero]; rfl

end UnitDecLemmas

/-- **Unit-decrement Burnside deformation**: if `x'` is a positively Burnside-surjective
representation of `Q` of dimension vector `d'` over an infinite field `k`, and vertex `i : Q`
satisfies both strict Euler inequalities `d' i < ∑ a, |a ⟶ i| * d' a` and
`d' i < ∑ b, |i ⟶ b| * d' b`, then there exists a positively Burnside-surjective representation of
dimension vector `fun a ↦ if a = i then d' i + 1 else d' a`. -/
theorem exists_posBurnside_unitDecrement (k : Type u) [Field k] [Infinite k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (i : Q) (d' : Q → ℕ) (hd'i : 0 < d' i)
    (heuler_in : d' i < ∑ a : Q, Fintype.card (a ⟶ i) * d' a)
    (heuler_out : d' i < ∑ b : Q, Fintype.card (i ⟶ b) * d' b)
    (x' : TauCeti.RepSpace k Q (fun a ↦ Fin (d' a) → k))
    (hx' : x'.IsPosBurnsideSurjective) :
    ∃ x : TauCeti.RepSpace k Q (fun a ↦ Fin (if a = i then d' i + 1 else d' a) → k),
      x.IsPosBurnsideSurjective := by
  classical
  let V' : Q → Type _ := fun a ↦ Fin (d' a) → k
  let OutSpace := ∀ b : Q, (i ⟶ b) → V' b
  let outMap : V' i →ₗ[k] OutSpace :=
    { toFun := fun v b e ↦ x' i b e v
      map_add' := fun u v ↦ funext fun b ↦ funext fun e ↦ map_add _ u v
      map_smul' := fun c u ↦ funext fun b ↦ funext fun e ↦ map_smul _ c u }
  have hβ_not_surj : LinearMap.range outMap ≠ ⊤ := fun htop ↦ by
    have hle : Module.finrank k OutSpace ≤ Module.finrank k (V' i) := by
      have := LinearMap.finrank_range_le outMap; rwa [htop, finrank_top] at this
    have hfin_out : Module.finrank k OutSpace = ∑ b : Q, Fintype.card (i ⟶ b) * d' b := by
      dsimp only [OutSpace, V']; rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun b _ ↦ by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Module.finrank_fin_fun]
    have hfin_i : Module.finrank k (V' i) = d' i := Module.finrank_fin_fun k
    omega
  obtain ⟨β, hβ⟩ : ∃ β : OutSpace, β ∉ LinearMap.range outMap := by
    by_contra hno; push Not at hno; exact hβ_not_surj (eq_top_iff.mpr fun β _ ↦ hno β)
  let InDualSpace := ∀ a : Q, (a ⟶ i) → (V' a →ₗ[k] k)
  let inDualMap : (V' i →ₗ[k] k) →ₗ[k] InDualSpace :=
    { toFun := fun ξ a e ↦ ξ.comp (x' a i e)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  have hα_not_surj : LinearMap.range inDualMap ≠ ⊤ := fun htop ↦ by
    have hle : Module.finrank k InDualSpace ≤ Module.finrank k (V' i →ₗ[k] k) := by
      have := LinearMap.finrank_range_le inDualMap; rwa [htop, finrank_top] at this
    have hfin_in : Module.finrank k InDualSpace = ∑ a : Q, Fintype.card (a ⟶ i) * d' a := by
      dsimp only [InDualSpace, V']; rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          show Module.finrank k (V' a →ₗ[k] k) = Module.finrank k (V' a) from
            Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    have hfin_dual : Module.finrank k (V' i →ₗ[k] k) = d' i := by
      change Module.finrank k (Module.Dual k (Fin (d' i) → k)) = d' i
      rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    omega
  obtain ⟨α, hα⟩ : ∃ α : InDualSpace, α ∉ LinearMap.range inDualMap := by
    by_contra hno; push Not at hno; exact hα_not_surj (eq_top_iff.mpr fun α _ ↦ hno α)
  let κ' := Σ a : Q, Fin (d' a)
  let arrBlock0 : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' k := fun e ↦ unitDecArr i d' x' β α e
  obtain ⟨Cbasis, hCbasis⟩ := unitDec_exists_basis i d' x' β α hd'i hx' hβ hα
  let R := MvPolynomial (Fin 2) k
  let tPoly : R := MvPolynomial.X 0; let sPoly : R := MvPolynomial.X 1
  let arrBlockPoly : ∀ {a b : Q}, (a ⟶ b) → Block4 κ' R := fun e ↦
    mapBlock4 MvPolynomial.C (arrBlock0 e)
  let Mpoly (τ : Option κ' × Option κ') : Block4 κ' R :=
    (Cbasis τ).sum fun p c ↦
      smulBlock4 (MvPolynomial.C c) (blockPosPath tPoly sPoly arrBlockPoly p.2.2.val)
  let A_raw : Matrix (Option κ' × Option κ') (Option κ' × Option κ') R :=
    Matrix.of fun τ' τ ↦ rawEntry (Mpoly τ) τ'
  have hsmul0 : ∀ (r : R) (B : Block4 κ' R), r = 0 → smulBlock4 r B = 0 := fun r B hr ↦ by
    subst hr; exact smulBlock4_zero_left B
  have hmap_Mpoly : ∀ (u₀ v₀ : k) (τ : Option κ' × Option κ'),
      mapBlock4 (MvPolynomial.eval ![u₀, v₀]) (Mpoly τ) =
        (Cbasis τ).sum fun p c ↦ smulBlock4 c (blockPosPath u₀ v₀ arrBlock0 p.2.2.val) := by
    intro u₀ v₀ τ; let ev : R →+* k := MvPolynomial.eval ![u₀, v₀]; dsimp only [Mpoly]
    have hsum_map : ∀ (C : FreeComb k Q) (g : FreePath Q → k → Block4 κ' R),
        (∀ p, g p 0 = 0) → (∀ p c₁ c₂, g p (c₁ + c₂) = g p c₁ + g p c₂) →
        mapBlock4 ev (C.sum g) = C.sum fun p c ↦ mapBlock4 ev (g p c) := by
      intro C g hg0 hgadd; induction C using Finsupp.induction_linear with
      | zero => simp [Finsupp.sum_zero_index, mapBlock4_zero ev]
      | add C₁ C₂ ih₁ ih₂ =>
        rw [Finsupp.sum_add_index' hg0 hgadd, mapBlock4_add ev, ih₁, ih₂,
          Finsupp.sum_add_index' (fun p ↦ by rw [hg0, mapBlock4_zero ev])
            (fun p c₁ c₂ ↦ by rw [hgadd, mapBlock4_add ev])]
      | single p c =>
        rw [Finsupp.sum_single_index (hg0 p),
          Finsupp.sum_single_index (by rw [hg0, mapBlock4_zero])]
    rw [hsum_map (Cbasis τ) _ (fun p ↦ hsmul0 _ _ (map_zero MvPolynomial.C))
      (fun p c₁ c₂ ↦ by rw [map_add]; exact smulBlock4_add_left _ _ _)]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [mapBlock4_smulBlock4, mapBlock4_blockPosPath]
    have hev : ∀ p : R, ev p = MvPolynomial.eval ![u₀, v₀] p := fun _ ↦ rfl
    have hevarr_fun : (fun {a b : Q} (e : a ⟶ b) ↦ mapBlock4 ev (arrBlockPoly e)) = @arrBlock0 :=
      funext fun {a} ↦ funext fun {b} ↦ funext fun e ↦ Block4.ext
        (Matrix.ext fun _ _ ↦ by change ev (MvPolynomial.C _) = _; rw [hev, MvPolynomial.eval_C])
        (funext fun _ ↦ by change ev (MvPolynomial.C _) = _; rw [hev, MvPolynomial.eval_C])
        (funext fun _ ↦ by change ev (MvPolynomial.C _) = _; rw [hev, MvPolynomial.eval_C])
        (by change ev (MvPolynomial.C _) = _; rw [hev, MvPolynomial.eval_C])
    rw [MvPolynomial.eval_C,
      show ev tPoly = u₀ by rw [hev]; dsimp only [tPoly]; rw [MvPolynomial.eval_X]; rfl,
      show ev sPoly = v₀ by rw [hev]; dsimp only [sPoly]; rw [MvPolynomial.eval_X]; rfl,
      hevarr_fun]
  have hraw_map : ∀ (f : R →+* k) (B : Block4 κ' R) (τ' : Option κ' × Option κ'),
      f (rawEntry B τ') = rawEntry (mapBlock4 f B) τ' := fun f B ⟨r, c⟩ ↦ by
    cases r <;> cases c <;> rfl
  let ev0 : R →+* k := MvPolynomial.eval ![0, 0]
  have hA0 : A_raw.map ev0 = 1 := Matrix.ext fun τ' τ ↦ by
    change ev0 (rawEntry (Mpoly τ) τ') = _
    rw [hraw_map ev0 (Mpoly τ) τ', hmap_Mpoly 0 0 τ]
    change rawEntry (block0Comb arrBlock0 (Cbasis τ)) τ' = (1 : Matrix _ _ k) τ' τ
    rw [hCbasis τ τ', Matrix.one_apply]
  have hdet0 : ev0 A_raw.det = 1 := by
    rw [RingHom.map_det]; change (A_raw.map ev0).det = 1; rw [hA0, Matrix.det_one]
  have hdet_ne : A_raw.det ≠ 0 := fun h ↦
    zero_ne_one (by rw [h, map_zero] at hdet0; exact hdet0)
  have hH_ne : tPoly * sPoly * A_raw.det ≠ 0 :=
    mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hdet_ne
  obtain ⟨v, hvH, _, _⟩ := MvPolynomial.exists_eval_ne_zero_and_div_notMem hH_ne ∅
  let t₀ : k := v 0; let s₀ : k := v 1; let ev : R →+* k := MvPolynomial.eval v
  have hv_prod : t₀ * s₀ * ev A_raw.det ≠ 0 := by
    simpa [ev, t₀, s₀, tPoly, sPoly, map_mul] using hvH
  have ht₀_ne : t₀ ≠ 0 := fun h ↦ hv_prod (by simp [h])
  have hs₀_ne : s₀ ≠ 0 := fun h ↦ hv_prod (by simp [h])
  have hdet_ev_ne : (A_raw.map ev).det ≠ 0 := by
    change (ev.mapMatrix A_raw).det ≠ 0; rw [← RingHom.map_det]
    exact fun h ↦ hv_prod (by simp [h])
  let A_scaled : Matrix (Option κ' × Option κ') (Option κ' × Option κ') k :=
    Matrix.diagonal (rowScale t₀ s₀) * A_raw.map ev
  have hrow_ne : ∀ τ' : Option κ' × Option κ', rowScale t₀ s₀ τ' ≠ 0 := fun ⟨r, c⟩ ↦ by
    cases r <;> cases c <;> simp [rowScale, ht₀_ne, hs₀_ne]
  have hAscaled_det : IsUnit A_scaled.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun τ' _ ↦ hrow_ne τ') hdet_ev_ne
  have hAscaled_mul : A_scaled * A_scaled⁻¹ = 1 := Matrix.mul_nonsing_inv A_scaled hAscaled_det
  have hAscaled_entry : ∀ τ' τ : Option κ' × Option κ',
      A_scaled τ' τ = embedBlock4 t₀ s₀ (mapBlock4 ev (Mpoly τ)) τ'.1 τ'.2 := fun τ' τ ↦ by
    dsimp only [A_scaled, A_raw]
    rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.of_apply,
      embedBlock4_eq_rowScale_mul, hraw_map ev (Mpoly τ) τ']
  have hembed_zero : embedBlock4 t₀ s₀ (0 : Block4 κ' k) = 0 :=
    Matrix.ext fun r c ↦ by cases r <;> cases c <;> simp [embedBlock4]
  have hembed_add : ∀ B₁ B₂ : Block4 κ' k, embedBlock4 t₀ s₀ (B₁ + B₂) =
      embedBlock4 t₀ s₀ B₁ + embedBlock4 t₀ s₀ B₂ := fun B₁ B₂ ↦
    Matrix.ext fun r c ↦ by cases r <;> cases c <;> simp [embedBlock4] <;> ring
  have hembed_smul : ∀ (c : k) (B : Block4 κ' k), embedBlock4 t₀ s₀ (smulBlock4 c B) =
      c • embedBlock4 t₀ s₀ B := fun c B ↦
    Matrix.ext fun r c' ↦ by cases r <;> cases c' <;> simp [embedBlock4, smulBlock4] <;> ring
  let xDef : TauCeti.RepSpace k Q (AugSpace k i d') := deformRepSpace i d' x' β α t₀ s₀
  let endAugEquiv := endEquivOfFlat (flatAugEquiv k Q i d')
  have hpos_path : ∀ {a b : Q} (p : Path a b), 0 < p.length →
      endAugEquiv (repPathEnd xDef p) = embedBlock4 t₀ s₀ (blockPosPath t₀ s₀ arrBlock0 p) := by
    intro a b p hp; induction p with
    | nil => simp at hp
    | @cons c b q e ih =>
      cases q with
      | nil => rw [blockPosPath_singleton]; exact unitDec_single_arrow i d' x' β α t₀ s₀ e
      | cons q' e' =>
        conv_lhs =>
          rw [show (q'.cons e').cons e = (q'.cons e').comp e.toPath from rfl, repPathEnd_comp]
        rw [endEquivOfFlat_mul, unitDec_single_arrow i d' x' β α t₀ s₀ e, ih (by simp),
          ← embedBlock4_mulJet]
        dsimp only [arrBlock0]; rw [blockPosPath_cons_cons]
  let J_mat : Submodule k (Matrix (Option κ') (Option κ') k) := Submodule.span k
    (Set.range fun p : FreePath Q ↦ endAugEquiv (repPathEnd xDef p.2.2.val))
  have hcomb_mem : ∀ C : FreeComb k Q,
      embedBlock4 t₀ s₀ (C.sum fun p c ↦ smulBlock4 c (blockPosPath t₀ s₀ arrBlock0 p.2.2.val)) ∈
        J_mat := fun C ↦ by
    induction C using Finsupp.induction_linear with
    | zero => rw [Finsupp.sum_zero_index, hembed_zero]; exact J_mat.zero_mem
    | add C₁ C₂ ih₁ ih₂ =>
      rw [Finsupp.sum_add_index' (fun _ ↦ smulBlock4_zero_left _)
        (fun _ c₁ c₂ ↦ smulBlock4_add_left c₁ c₂ _), hembed_add]
      exact J_mat.add_mem ih₁ ih₂
    | single p c =>
      rw [Finsupp.sum_single_index (smulBlock4_zero_left _), hembed_smul,
        ← hpos_path p.2.2.val p.2.2.property]
      exact J_mat.smul_mem c (Submodule.subset_span ⟨p, rfl⟩)
  have hxDef : xDef.IsPosBurnsideSurjective := by
    rw [repPathEnd_span_eq_top, eq_top_iff]; intro T _
    let M : Matrix (Option κ') (Option κ') k := endAugEquiv T
    have hmul_row : ∀ r c (τ' : Option κ' × Option κ'),
        (∑ τ : Option κ' × Option κ', A_scaled (r, c) τ * A_scaled⁻¹ τ τ') =
          if (r, c) = τ' then 1 else 0 := fun r c τ' ↦ by
      change (A_scaled * A_scaled⁻¹) (r, c) τ' = _; rw [hAscaled_mul, Matrix.one_apply]
    have hM_eq : M = ∑ τ : Option κ' × Option κ',
        (∑ τ' : Option κ' × Option κ', A_scaled⁻¹ τ τ' * M τ'.1 τ'.2) •
          embedBlock4 t₀ s₀ (mapBlock4 ev (Mpoly τ)) := by
      refine Matrix.ext fun r c ↦ ?_; rw [Matrix.sum_apply]
      simp_rw [Matrix.smul_apply, smul_eq_mul, ← hAscaled_entry (r, c), Finset.sum_mul]
      rw [Finset.sum_comm]
      have hrow : ∀ τ', (∑ τ, A_scaled⁻¹ τ τ' * M τ'.1 τ'.2 * A_scaled (r, c) τ) =
          (∑ τ, A_scaled (r, c) τ * A_scaled⁻¹ τ τ') * M τ'.1 τ'.2 := fun τ' ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
      simp_rw [hrow, hmul_row r c]; simp
    have hM_J : M ∈ J_mat := by
      rw [hM_eq]; refine J_mat.sum_mem fun τ _ ↦ J_mat.smul_mem _ ?_
      have hv_eq : ![t₀, s₀] = v := funext fun j ↦ match j with | 0 => rfl | 1 => rfl
      dsimp only [ev]; rw [← hv_eq, hmap_Mpoly t₀ s₀ τ]; exact hcomb_mem (Cbasis τ)
    rw [(endAugEquiv.symm_apply_apply T).symm]
    refine Submodule.span_induction (p := fun N _ ↦ endAugEquiv.symm N ∈
        Submodule.span k (Set.range fun p : FreePath Q ↦ repPathEnd xDef p.2.2.val))
      ?_ ?_ ?_ ?_ hM_J
    · rintro _ ⟨p, rfl⟩; rw [endAugEquiv.symm_apply_apply]; exact Submodule.subset_span ⟨p, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro _ _ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c _ _ h; rw [map_smul]; exact Submodule.smul_mem _ c h
  exact ⟨_, TauCeti.RepSpace.isPosBurnsideSurjective_transport (augLinearEquiv k i d') hxDef⟩

end UnitDecrement

end Quiver

