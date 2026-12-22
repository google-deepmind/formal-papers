module

public import PaperLib.RingTheory.Localization.UniversalLocalization.Inverting
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.Jacobson.Radical

import TauCeti.RingTheory.Jacobson.Basic

/-!
# Aryapoor–Cohn Iterated Local Factorizations of Ring Homomorphisms

Given an arbitrary ring homomorphism `ϕ : A →+* B` between (not necessarily commutative) unital
rings, a single universal localization `PaperLib.Ring.Inverting A {a | IsUnit (ϕ a)}` inverts the
elements of `A` whose images in `B` are units, yet the resulting ring may acquire new elements (such
as linear combinations involving formal inverses) whose images in `B` are units without yet being
invertible in the first stage. Iterating Cohn's universal localization along `ℕ` and passing to the
filtered colimit produces the Aryapoor–Cohn localizing ring `PaperLib.Ring.LocalFactorization ϕ`
(`A_ϕ`), equipped with canonical ring homomorphisms
`PaperLib.Ring.LocalFactorization.of ϕ : A →+* LocalFactorization ϕ` (`Λ_ϕ`) and
`PaperLib.Ring.LocalFactorization.toTarget ϕ : LocalFactorization ϕ →+* B` (`Ψ_ϕ`).

This module constructs the countable stage tower `PaperLib.Ring.LocalFactorization.Stage ϕ`, its
transition homomorphisms `PaperLib.Ring.LocalFactorization.stageHom ϕ`, and the direct limit
`PaperLib.Ring.LocalFactorization ϕ`, and proves:

* `PaperLib.Ring.LocalFactorization.toTarget_comp_of`: `(toTarget ϕ).comp (of ϕ) = ϕ`;
* `PaperLib.Ring.LocalFactorization.instIsLocalHomToTarget`: `toTarget ϕ` is a local ring
  homomorphism (`IsLocalHom (toTarget ϕ)`), and hence
  `RingHom.ker (toTarget ϕ) ≤ Ring.jacobson (LocalFactorization ϕ)`
  (`PaperLib.Ring.LocalFactorization.ker_toTarget_le_jacobson`);
* `PaperLib.Ring.LocalFactorization.hom_ext`: `of ϕ : A →+* LocalFactorization ϕ` is an
  epimorphism in the category of rings;
* `PaperLib.Ring.LocalFactorization.liftOfIsLocalHom` and
  `PaperLib.Ring.LocalFactorization.existsUnique_lift_of_isLocalHom`: any commutative square
  `g ∘ f = h ∘ ϕ` with `IsLocalHom g` admits a unique ring homomorphism
  `χ : LocalFactorization ϕ →+* C` extending `f`, and this lift automatically satisfies
  `g ∘ χ = h ∘ toTarget ϕ`.

## Main declarations

* `PaperLib.Ring.LocalFactorization.StageRing`, `PaperLib.Ring.LocalFactorization.stageRing`,
  `PaperLib.Ring.LocalFactorization.Stage`, `PaperLib.Ring.LocalFactorization.stageToTarget`,
  `PaperLib.Ring.LocalFactorization.stepHom`, `PaperLib.Ring.LocalFactorization.stageHom`: the
  countable Aryapoor–Cohn universal-inverting tower over `ϕ : A →+* B`.
* `PaperLib.Ring.LocalFactorization`: the filtered colimit ring `A_ϕ = \varinjlim_n A_n`.
* `PaperLib.Ring.LocalFactorization.ofStage`, `PaperLib.Ring.LocalFactorization.of`,
  `PaperLib.Ring.LocalFactorization.toTarget`, `PaperLib.Ring.LocalFactorization.exists_ofStage`:
  canonical stage maps, base map `Λ_ϕ`, target map `Ψ_ϕ`, and finite-stage exhaustion.
* `PaperLib.Ring.LocalFactorization.instIsLocalHomToTarget`,
  `PaperLib.Ring.LocalFactorization.ker_toTarget_le_jacobson`: `toTarget ϕ` reflects units and its
  kernel lies in `Ring.jacobson (LocalFactorization ϕ)`.
* `PaperLib.Ring.LocalFactorization.hom_ext`,
  `PaperLib.Ring.LocalFactorization.liftOfIsLocalHom`,
  `PaperLib.Ring.LocalFactorization.existsUnique_lift_of_isLocalHom`,
  `PaperLib.Ring.LocalFactorization.ringEquivOfIsLocalHom`: epimorphism uniqueness, universal
  lifting across local homomorphisms, and isomorphism when `ϕ` is already local.
* `PaperLib.Ring.LocalFactorization.instCommRing`,
  `PaperLib.Ring.LocalFactorization.nontrivial_iff`: commutativity preservation over commutative
  base rings and nontriviality characterization.

## References

* M. Aryapoor, *Noncommutative Henselizations*, 2021, `arXiv:2101.08098`,
  `doi:10.48550/arxiv.2101.08098`.
* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Cambridge University Press, 1995,
  `doi:10.1017/cbo9781139087193`.
* A. H. Schofield, *Representations of Rings over Skew Fields*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511661914`.
-/

public noncomputable section

universe u v w u'

namespace PaperLib.Ring

/-! ### Iterated universal-inverting tower -/

namespace LocalFactorization

/-- Bundled stage ring over `B` in the Aryapoor–Cohn localizing tower, packaging a carrier type in
`Type u`, its unital ring structure, and its canonical ring homomorphism into `B`. -/
structure StageRing (B : Type v) [Ring B] : Type (max (u + 1) v) where
  /-- Underlying carrier type of the stage ring. -/
  Carrier : Type u
  /-- Unital associative ring structure on `Carrier`. -/
  [instRing : Ring Carrier]
  /-- Canonical ring homomorphism from `Carrier` to the target ring `B`. -/
  toTarget : Carrier →+* B

attribute [instance] StageRing.instRing

section Tower

variable {A : Type u} {B : Type v} [Ring A] [Ring B]

/-- Recursive construction of the Aryapoor–Cohn localizing tower of `ϕ : A →+* B`: stage `0` is
`(A, ϕ)`, and stage `n + 1` universally inverts all elements of stage `n` mapped by `toTarget` to
units of `B`. -/
@[expose]
def stageRing (ϕ : A →+* B) : ℕ → StageRing.{u} B
  | 0 =>
    { Carrier := A
      instRing := inferInstance
      toTarget := ϕ }
  | n + 1 =>
    let prev := stageRing ϕ n
    { Carrier := Inverting prev.Carrier {s | IsUnit (prev.toTarget s)}
      instRing := inferInstance
      toTarget := Inverting.lift prev.toTarget (fun _ hs ↦ hs) }

/-- Carrier type `A_n` of stage `n` in the Aryapoor–Cohn localizing tower of `ϕ : A →+* B`. -/
@[expose]
def Stage (ϕ : A →+* B) (n : ℕ) : Type u :=
  (stageRing ϕ n).Carrier

/-- Unital ring structure on the `n`-th stage `Stage ϕ n`. -/
instance instRingStage (ϕ : A →+* B) (n : ℕ) : Ring (Stage ϕ n) :=
  (stageRing ϕ n).instRing

/-- Canonical ring homomorphism `ψ_n : Stage ϕ n →+* B` from the `n`-th stage to `B`. -/
@[expose]
def stageToTarget (ϕ : A →+* B) (n : ℕ) : Stage ϕ n →+* B :=
  (stageRing ϕ n).toTarget

/-- Subset `S_n ⊆ Stage ϕ n` of elements whose image under `stageToTarget ϕ n` is a unit in `B`. -/
@[expose]
def stageInvSet (ϕ : A →+* B) (n : ℕ) : Set (Stage ϕ n) :=
  {s | IsUnit (stageToTarget ϕ n s)}

@[simp, grind =]
theorem mem_stageInvSet_iff {ϕ : A →+* B} {n : ℕ} {s : Stage ϕ n} :
    s ∈ stageInvSet ϕ n ↔ IsUnit (stageToTarget ϕ n s) := by
  rfl

@[simp]
theorem stageToTarget_zero (ϕ : A →+* B) :
    stageToTarget ϕ 0 = ϕ := by
  rfl

/-- One-step canonical localization homomorphism `λ_{n+1} : Stage ϕ n →+* Stage ϕ (n + 1)`. -/
def stepHom (ϕ : A →+* B) (n : ℕ) : Stage ϕ n →+* Stage ϕ (n + 1) :=
  Inverting.of (stageInvSet ϕ n)

theorem stepHom_def (ϕ : A →+* B) (n : ℕ) :
    stepHom ϕ n = Inverting.of (stageInvSet ϕ n) := by
  rfl

@[simp, grind =]
theorem stageToTarget_stepHom (ϕ : A →+* B) (n : ℕ) (x : Stage ϕ n) :
    stageToTarget ϕ (n + 1) (stepHom ϕ n x) = stageToTarget ϕ n x :=
  Inverting.lift_of (stageToTarget ϕ n) (fun _ hs ↦ hs) x

@[simp]
theorem stageToTarget_comp_stepHom (ϕ : A →+* B) (n : ℕ) :
    (stageToTarget ϕ (n + 1)).comp (stepHom ϕ n) = stageToTarget ϕ n :=
  Inverting.lift_comp_of (stageToTarget ϕ n) (fun _ hs ↦ hs)

/-- Every element of `Stage ϕ n` sent to a unit in `B` becomes a unit in `Stage ϕ (n + 1)`. -/
theorem isUnit_stepHom_of_isUnit_stageToTarget {ϕ : A →+* B} {n : ℕ} {x : Stage ϕ n}
    (hx : IsUnit (stageToTarget ϕ n x)) :
    IsUnit (stepHom ϕ n x) :=
  Inverting.isUnit_of hx

/-- Directed transition ring homomorphism `Stage ϕ m →+* Stage ϕ n` for `m ≤ n`, obtained by
iterating `stepHom ϕ`. -/
def stageHom (ϕ : A →+* B) {m n : ℕ} (h : m ≤ n) : Stage ϕ m →+* Stage ϕ n :=
  Nat.leRecOn h (@fun k g ↦ (stepHom ϕ k).comp g) (RingHom.id (Stage ϕ m))

@[simp]
theorem stageHom_rfl (ϕ : A →+* B) {n : ℕ} :
    stageHom ϕ (le_rfl : n ≤ n) = RingHom.id (Stage ϕ n) :=
  Nat.leRecOn_self _

theorem stageHom_succ (ϕ : A →+* B) {m n : ℕ} (h : m ≤ n) :
    stageHom ϕ (Nat.le_add_right_of_le h) = (stepHom ϕ n).comp (stageHom ϕ h) :=
  Nat.leRecOn_succ h _

@[simp]
theorem stageHom_step (ϕ : A →+* B) (n : ℕ) :
    stageHom ϕ (Nat.le_succ n) = stepHom ϕ n := by
  rw [stageHom_succ ϕ le_rfl, stageHom_rfl, RingHom.comp_id]

/-- Functoriality of `stageHom ϕ` with respect to transitivity of `≤` on `ℕ`. -/
theorem stageHom_trans (ϕ : A →+* B) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    stageHom ϕ (h₁.trans h₂) = (stageHom ϕ h₂).comp (stageHom ϕ h₁) := by
  induction k, h₂ using Nat.le_induction with
  | base =>
    rw [stageHom_rfl, RingHom.id_comp]
  | succ k hk ih =>
    rw [show h₁.trans (Nat.le_succ_of_le hk) = Nat.le_add_right_of_le (k := 1) (h₁.trans hk)
        from rfl,
      show Nat.le_succ_of_le hk = Nat.le_add_right_of_le (k := 1) hk from rfl,
      stageHom_succ ϕ (h₁.trans hk), stageHom_succ ϕ hk, ih, RingHom.comp_assoc]

@[simp]
theorem stageHom_comp_stageHom (ϕ : A →+* B) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    (stageHom ϕ h₂).comp (stageHom ϕ h₁) = stageHom ϕ (h₁.trans h₂) :=
  (stageHom_trans ϕ h₁ h₂).symm

@[simp, grind =]
theorem stageHom_apply_stageHom (ϕ : A →+* B) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k)
    (x : Stage ϕ m) :
    stageHom ϕ h₂ (stageHom ϕ h₁ x) = stageHom ϕ (h₁.trans h₂) x :=
  (DFunLike.congr_fun (stageHom_trans ϕ h₁ h₂) x).symm

/-- Compatibility of the target projections `stageToTarget ϕ` with `stageHom ϕ`. -/
@[simp]
theorem stageToTarget_comp_stageHom (ϕ : A →+* B) {m n : ℕ} (h : m ≤ n) :
    (stageToTarget ϕ n).comp (stageHom ϕ h) = stageToTarget ϕ m := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [stageHom_rfl, RingHom.comp_id]
  | succ k hk ih =>
    rw [show Nat.le_succ_of_le hk = Nat.le_add_right_of_le (k := 1) hk from rfl,
      stageHom_succ ϕ hk, ← RingHom.comp_assoc, stageToTarget_comp_stepHom, ih]

@[simp, grind =]
theorem stageToTarget_stageHom (ϕ : A →+* B) {m n : ℕ} (h : m ≤ n) (x : Stage ϕ m) :
    stageToTarget ϕ n (stageHom ϕ h x) = stageToTarget ϕ m x :=
  DFunLike.congr_fun (stageToTarget_comp_stageHom ϕ h) x

/-- The Aryapoor–Cohn tower `(Stage ϕ, stageHom ϕ)` forms a directed system indexed by `ℕ`. -/
instance instDirectedSystemStage (ϕ : A →+* B) :
    DirectedSystem (Stage ϕ) (fun _ _ h ↦ stageHom ϕ h) where
  map_self _ x := by simp [stageHom_rfl]
  map_map _ _ _ hij hjk x := stageHom_apply_stageHom ϕ hij hjk x

end Tower

end LocalFactorization

/-! ### Direct limit `LocalFactorization ϕ` and canonical homomorphisms -/

/-- The Aryapoor–Cohn localizing ring `A_ϕ` of a ring homomorphism `ϕ : A →+* B`, defined as the
filtered colimit `DirectLimit (Stage ϕ) (stageHom ϕ)` of the iterated universal-inverting tower. -/
@[expose]
def LocalFactorization {A : Type u} {B : Type v} [Ring A] [Ring B] (ϕ : A →+* B) : Type u :=
  DirectLimit (LocalFactorization.Stage ϕ) (fun _ _ h ↦ LocalFactorization.stageHom ϕ h)

namespace LocalFactorization

section Basic

variable {A : Type u} {B : Type v} [Ring A] [Ring B]

/-- Unital associative ring structure on `LocalFactorization ϕ`. -/
instance instRing (ϕ : A →+* B) : Ring (LocalFactorization ϕ) :=
  inferInstanceAs
    (Ring (DirectLimit (Stage ϕ) (fun _ _ h ↦ stageHom ϕ h)))

/-- Default inhabitant `0` of `LocalFactorization ϕ`. -/
instance instInhabited (ϕ : A →+* B) : Inhabited (LocalFactorization ϕ) :=
  ⟨0⟩

/-- Canonical colimit insertion `Stage ϕ n →+* LocalFactorization ϕ` from stage `n`. -/
def ofStage (ϕ : A →+* B) (n : ℕ) : Stage ϕ n →+* LocalFactorization ϕ :=
  DirectLimit.Ring.of (Stage ϕ) (fun _ _ h ↦ stageHom ϕ h) n

theorem ofStage_def (ϕ : A →+* B) (n : ℕ) :
    ofStage ϕ n = DirectLimit.Ring.of (Stage ϕ) (fun _ _ h ↦ stageHom ϕ h) n := by
  rfl

@[simp, grind =]
theorem ofStage_stageHom (ϕ : A →+* B) {m n : ℕ} (h : m ≤ n) (x : Stage ϕ m) :
    ofStage ϕ n (stageHom ϕ h x) = ofStage ϕ m x :=
  DirectLimit.Ring.of_f h x

@[simp]
theorem ofStage_comp_stageHom (ϕ : A →+* B) {m n : ℕ} (h : m ≤ n) :
    (ofStage ϕ n).comp (stageHom ϕ h) = ofStage ϕ m := by
  ext x
  exact ofStage_stageHom ϕ h x

@[simp, grind =]
theorem ofStage_stepHom (ϕ : A →+* B) (n : ℕ) (x : Stage ϕ n) :
    ofStage ϕ (n + 1) (stepHom ϕ n x) = ofStage ϕ n x := by
  rw [← stageHom_step, ofStage_stageHom]

@[simp]
theorem ofStage_comp_stepHom (ϕ : A →+* B) (n : ℕ) :
    (ofStage ϕ (n + 1)).comp (stepHom ϕ n) = ofStage ϕ n := by
  ext x
  exact ofStage_stepHom ϕ n x

/-- The canonical base ring homomorphism `Λ_ϕ : A →+* LocalFactorization ϕ` (`ofStage ϕ 0`). -/
def of (ϕ : A →+* B) : A →+* LocalFactorization ϕ :=
  ofStage ϕ 0

theorem of_def (ϕ : A →+* B) :
    of ϕ = ofStage ϕ 0 := by
  rfl

@[simp]
theorem ofStage_zero (ϕ : A →+* B) :
    ofStage ϕ 0 = of ϕ := by
  rfl

/-- Every element of `LocalFactorization ϕ` arises from `Stage ϕ n` at some finite stage `n : ℕ`. -/
theorem exists_ofStage {ϕ : A →+* B} (x : LocalFactorization ϕ) :
    ∃ n : ℕ, ∃ y : Stage ϕ n, ofStage ϕ n y = x := by
  obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk (fun _ _ h ↦ stageHom ϕ h) x
  exact ⟨n, y, rfl⟩

/-- The canonical target ring homomorphism `Ψ_ϕ : LocalFactorization ϕ →+* B` induced from the
compatible family `stageToTarget ϕ` on the direct limit. -/
def toTarget (ϕ : A →+* B) : LocalFactorization ϕ →+* B :=
  DirectLimit.Ring.lift (Stage ϕ) (fun _ _ h ↦ stageHom ϕ h) B (stageToTarget ϕ)
    (fun _ _ hij x ↦ stageToTarget_stageHom ϕ hij x)

theorem toTarget_def (ϕ : A →+* B) :
    toTarget ϕ =
      DirectLimit.Ring.lift (Stage ϕ) (fun _ _ h ↦ stageHom ϕ h) B (stageToTarget ϕ)
        (fun _ _ hij x ↦ stageToTarget_stageHom ϕ hij x) := by
  rfl

@[simp, grind =]
theorem toTarget_ofStage {ϕ : A →+* B} (n : ℕ) (x : Stage ϕ n) :
    toTarget ϕ (ofStage ϕ n x) = stageToTarget ϕ n x := by
  rfl

@[simp]
theorem toTarget_comp_ofStage {ϕ : A →+* B} (n : ℕ) :
    (toTarget ϕ).comp (ofStage ϕ n) = stageToTarget ϕ n := by
  rfl

@[simp, grind =]
theorem toTarget_of {ϕ : A →+* B} (a : A) :
    toTarget ϕ (of ϕ a) = ϕ a := by
  rfl

@[simp]
theorem toTarget_comp_of {ϕ : A →+* B} :
    (toTarget ϕ).comp (of ϕ) = ϕ := by
  rfl

end Basic

/-! ### Locality, Jacobson radical containment, and universal lifting -/

section Universal

variable {A : Type u} {B : Type v} [Ring A] [Ring B]

/-- The canonical homomorphism `toTarget ϕ : LocalFactorization ϕ →+* B` (`Ψ_ϕ`) is a local ring
homomorphism: every element of `LocalFactorization ϕ` whose image in `B` is invertible is already a
unit in `LocalFactorization ϕ` (inverted at the next stage of the tower). -/
instance instIsLocalHomToTarget (ϕ : A →+* B) : IsLocalHom (toTarget ϕ) where
  map_nonunit x hx := by
    obtain ⟨n, y, rfl⟩ := exists_ofStage x
    have hy : IsUnit (stageToTarget ϕ n y) := by simpa using hx
    have hstep : IsUnit (stepHom ϕ n y) := isUnit_stepHom_of_isUnit_stageToTarget hy
    simpa using hstep.map (ofStage ϕ (n + 1))

/-- Because `toTarget ϕ : LocalFactorization ϕ →+* B` is a local homomorphism, its kernel is
contained in the Jacobson radical `Ring.jacobson (LocalFactorization ϕ)`. -/
theorem ker_toTarget_le_jacobson (ϕ : A →+* B) :
    RingHom.ker (toTarget ϕ) ≤ _root_.Ring.jacobson (LocalFactorization ϕ) := fun x hx ↦ by
  rw [RingHom.mem_ker] at hx
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.2 fun y ↦ ?_
  exact (isUnit_map_iff (toTarget ϕ) (1 + y * x)).mp (by simp [hx])

/-- Epimorphism uniqueness for `LocalFactorization ϕ`: for any ring `C`, two ring homomorphisms
`χ₁ χ₂ : LocalFactorization ϕ →+* C` are equal as soon as `χ₁.comp (of ϕ) = χ₂.comp (of ϕ)`. -/
@[ext]
theorem hom_ext {C : Type w} [Ring C] {ϕ : A →+* B}
    {χ₁ χ₂ : LocalFactorization ϕ →+* C} (h : χ₁.comp (of ϕ) = χ₂.comp (of ϕ)) :
    χ₁ = χ₂ := by
  apply DirectLimit.Ring.hom_ext
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    apply Inverting.hom_ext
    calc
      (χ₁.comp (ofStage ϕ (n + 1))).comp (stepHom ϕ n)
          = χ₁.comp ((ofStage ϕ (n + 1)).comp (stepHom ϕ n)) := RingHom.comp_assoc _ _ _
      _ = χ₁.comp (ofStage ϕ n) := by rw [ofStage_comp_stepHom]
      _ = χ₂.comp (ofStage ϕ n) := ih
      _ = χ₂.comp ((ofStage ϕ (n + 1)).comp (stepHom ϕ n)) := by rw [ofStage_comp_stepHom]
      _ = (χ₂.comp (ofStage ϕ (n + 1))).comp (stepHom ϕ n) := (RingHom.comp_assoc _ _ _).symm

/-- Coherent inductive stage lifts of `(f, g, h, hcomm)` across the Aryapoor–Cohn tower when
`IsLocalHom g`. -/
def stageLiftOfIsLocalHom {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) :
    ∀ n : ℕ, { fn : Stage ϕ n →+* C // g.comp fn = h.comp (stageToTarget ϕ n) }
  | 0 => ⟨f, hcomm⟩
  | n + 1 =>
    let prev := stageLiftOfIsLocalHom ϕ f g h hcomm n
    have hunit : ∀ s ∈ stageInvSet ϕ n, IsUnit (prev.val s) := fun s hs ↦ by
      have hgs : g (prev.val s) = h (stageToTarget ϕ n s) := DFunLike.congr_fun prev.property s
      have huD : IsUnit (g (prev.val s)) := hgs ▸ hs.map h
      exact (isUnit_map_iff g (prev.val s)).mp huD
    ⟨Inverting.lift prev.val hunit, by
      apply Inverting.hom_ext
      calc
        (g.comp (Inverting.lift prev.val hunit)).comp (stepHom ϕ n)
            = g.comp ((Inverting.lift prev.val hunit).comp (Inverting.of (stageInvSet ϕ n))) :=
              RingHom.comp_assoc _ _ _
        _ = g.comp prev.val := by rw [Inverting.lift_comp_of]
        _ = h.comp (stageToTarget ϕ n) := prev.property
        _ = h.comp ((stageToTarget ϕ (n + 1)).comp (stepHom ϕ n)) := by
              rw [stageToTarget_comp_stepHom]
        _ = (h.comp (stageToTarget ϕ (n + 1))).comp (stepHom ϕ n) :=
              (RingHom.comp_assoc _ _ _).symm⟩

/-- One-step transition compatibility of `stageLiftOfIsLocalHom`. -/
theorem stageLiftOfIsLocalHom_comp_stepHom {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) (n : ℕ) :
    ((stageLiftOfIsLocalHom ϕ f g h hcomm (n + 1)).val).comp (stepHom ϕ n) =
      (stageLiftOfIsLocalHom ϕ f g h hcomm n).val := by
  dsimp only [stageLiftOfIsLocalHom, stepHom_def]
  exact Inverting.lift_comp_of _ _

/-- Multi-step transition compatibility of `stageLiftOfIsLocalHom` across `m ≤ n`. -/
theorem stageLiftOfIsLocalHom_comp_stageHom {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) {m n : ℕ} (hmn : m ≤ n) :
    ((stageLiftOfIsLocalHom ϕ f g h hcomm n).val).comp (stageHom ϕ hmn) =
      (stageLiftOfIsLocalHom ϕ f g h hcomm m).val := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [stageHom_rfl, RingHom.comp_id]
  | succ k hk ih =>
    rw [show Nat.le_succ_of_le hk = Nat.le_add_right_of_le (k := 1) hk from rfl,
      stageHom_succ ϕ hk, ← RingHom.comp_assoc, stageLiftOfIsLocalHom_comp_stepHom, ih]

/-- Universal lifting property of `LocalFactorization ϕ` across local homomorphisms: given a
commutative square `g.comp f = h.comp ϕ` where `g : C →+* D` is a local homomorphism, `f : A →+* C`
extends canonically to `LocalFactorization ϕ →+* C`. -/
def liftOfIsLocalHom {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) :
    LocalFactorization ϕ →+* C :=
  DirectLimit.Ring.lift (Stage ϕ) (fun _ _ hmn ↦ stageHom ϕ hmn) C
    (fun n ↦ (stageLiftOfIsLocalHom ϕ f g h hcomm n).val)
    (fun _ _ hij x ↦
      DFunLike.congr_fun (stageLiftOfIsLocalHom_comp_stageHom ϕ f g h hcomm hij) x)

theorem liftOfIsLocalHom_def {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) :
    liftOfIsLocalHom ϕ f g h hcomm =
      DirectLimit.Ring.lift (Stage ϕ) (fun _ _ hmn ↦ stageHom ϕ hmn) C
        (fun n ↦ (stageLiftOfIsLocalHom ϕ f g h hcomm n).val)
        (fun _ _ hij x ↦
          DFunLike.congr_fun (stageLiftOfIsLocalHom_comp_stageHom ϕ f g h hcomm hij) x) := by
  rfl

@[simp, grind =]
theorem liftOfIsLocalHom_ofStage {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) (n : ℕ) (x : Stage ϕ n) :
    liftOfIsLocalHom ϕ f g h hcomm (ofStage ϕ n x) =
      (stageLiftOfIsLocalHom ϕ f g h hcomm n).val x := by
  rfl

@[simp, grind =]
theorem liftOfIsLocalHom_of {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) (a : A) :
    liftOfIsLocalHom ϕ f g h hcomm (of ϕ a) = f a := by
  rfl

@[simp]
theorem liftOfIsLocalHom_comp_of {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) :
    (liftOfIsLocalHom ϕ f g h hcomm).comp (of ϕ) = f := by
  rfl

@[simp]
theorem comp_liftOfIsLocalHom {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) :
    g.comp (liftOfIsLocalHom ϕ f g h hcomm) = h.comp (toTarget ϕ) := by
  ext a
  simpa using DFunLike.congr_fun hcomm a

@[simp, grind =]
theorem apply_liftOfIsLocalHom {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) (x : LocalFactorization ϕ) :
    g (liftOfIsLocalHom ϕ f g h hcomm x) = h (toTarget ϕ x) :=
  DFunLike.congr_fun (comp_liftOfIsLocalHom ϕ f g h hcomm) x

/-- Given a commutative square `g.comp f = h.comp ϕ` with `IsLocalHom g`, there exists a unique
ring homomorphism `χ : LocalFactorization ϕ →+* C` satisfying `χ.comp (of ϕ) = f`. -/
theorem existsUnique_lift_of_isLocalHom {C : Type w} {D : Type u'} [Ring C] [Ring D]
    (ϕ : A →+* B) (f : A →+* C) (g : C →+* D) [IsLocalHom g] (h : B →+* D)
    (hcomm : g.comp f = h.comp ϕ) :
    ∃! χ : LocalFactorization ϕ →+* C, χ.comp (of ϕ) = f :=
  ⟨liftOfIsLocalHom ϕ f g h hcomm, liftOfIsLocalHom_comp_of ϕ f g h hcomm,
    fun _ hχ ↦ hom_ext hχ⟩

/-- When `ϕ : A →+* B` is already a local ring homomorphism, `of ϕ` is a ring isomorphism
`A ≃+* LocalFactorization ϕ`. -/
def ringEquivOfIsLocalHom (ϕ : A →+* B) [IsLocalHom ϕ] :
    A ≃+* LocalFactorization ϕ :=
  RingEquiv.ofRingHom
    (of ϕ)
    (liftOfIsLocalHom ϕ (RingHom.id A) ϕ (RingHom.id B) rfl)
    (by ext a; simp)
    (by ext a; simp)

@[simp, grind =]
theorem ringEquivOfIsLocalHom_apply (ϕ : A →+* B) [IsLocalHom ϕ] (a : A) :
    ringEquivOfIsLocalHom ϕ a = of ϕ a := by
  rfl

@[simp, grind =]
theorem ringEquivOfIsLocalHom_symm_of (ϕ : A →+* B) [IsLocalHom ϕ] (a : A) :
    (ringEquivOfIsLocalHom ϕ).symm (of ϕ a) = a := by
  rfl

/-- Over a nontrivial target ring `B`, `LocalFactorization ϕ` is nontrivial. -/
instance instNontrivial [Nontrivial B] (ϕ : A →+* B) : Nontrivial (LocalFactorization ϕ) :=
  (toTarget ϕ).domain_nontrivial

/-- Over a subsingleton target ring `B`, `LocalFactorization ϕ` collapses to a subsingleton ring. -/
instance instSubsingleton [Subsingleton B] (ϕ : A →+* B) :
    Subsingleton (LocalFactorization ϕ) := by
  refine subsingleton_of_zero_eq_one ?_
  have hu : IsUnit (toTarget ϕ 0) := by
    rw [Subsingleton.elim (toTarget ϕ 0) 1]
    exact isUnit_one
  obtain ⟨u, hu0⟩ := (isUnit_map_iff (toTarget ϕ) 0).mp hu
  have hmul : (0 : LocalFactorization ϕ) * ↑u⁻¹ = 1 := hu0 ▸ u.mul_inv
  simpa using hmul

/-- `LocalFactorization ϕ` is nontrivial if and only if the target ring `B` is nontrivial. -/
theorem nontrivial_iff (ϕ : A →+* B) :
    Nontrivial (LocalFactorization ϕ) ↔ Nontrivial B :=
  ⟨fun _ ↦ by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    exact false_of_nontrivial_of_subsingleton (LocalFactorization ϕ),
   fun _ ↦ inferInstance⟩

end Universal

/-! ### Commutativity preservation -/

section CommRing

variable {R : Type u} {B : Type v} [CommRing R] [Ring B]

/-- Multiplication in every stage `Stage ϕ n` of the Aryapoor–Cohn tower is commutative when the
source ring `R` is commutative. -/
theorem stage_mul_comm (ϕ : R →+* B) : ∀ (n : ℕ) (x y : Stage ϕ n), x * y = y * x
  | 0, x, y => mul_comm (G := R) x y
  | n + 1, x, y => by
    let _ : CommRing (Stage ϕ n) := { instRingStage ϕ n with mul_comm := stage_mul_comm ϕ n }
    exact (Inverting.instCommRing (stageInvSet ϕ n)).mul_comm x y

/-- When the source ring `R` is commutative, every stage `Stage ϕ n` of the Aryapoor–Cohn tower is
commutative. -/
instance instCommRingStage (ϕ : R →+* B) (n : ℕ) : CommRing (Stage ϕ n) :=
  { instRingStage ϕ n with
    mul_comm := stage_mul_comm ϕ n }

/-- When the source ring `R` is commutative, `LocalFactorization ϕ` is a commutative ring. -/
instance instCommRing (ϕ : R →+* B) : CommRing (LocalFactorization ϕ) :=
  { instRing ϕ with
    mul_comm := fun x y ↦ by
      obtain ⟨m, x₀, rfl⟩ := exists_ofStage x
      obtain ⟨n, y₀, rfl⟩ := exists_ofStage y
      rw [← ofStage_stageHom ϕ (Nat.le_max_left m n) x₀,
        ← ofStage_stageHom ϕ (Nat.le_max_right m n) y₀,
        ← map_mul, ← map_mul, stage_mul_comm ϕ (max m n)] }

end CommRing

end LocalFactorization

end PaperLib.Ring
