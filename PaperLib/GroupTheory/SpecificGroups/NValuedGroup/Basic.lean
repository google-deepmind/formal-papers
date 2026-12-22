module

public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Basic theory and canonical examples of n-valued groups

This file develops the elementary theory of `n`-valued groups, `n`-valued powers `nvPow`,
cyclic `n`-valued groups `IsCyclic`, the correspondence between 1-valued groups and ordinary
groups, and canonical finite and infinite examples of 2-valued groups.

## Main definitions

* `PaperLib.Group.NValuedGroup.nvPow`: the `k`-th `n`-valued power of an element as a symmetric
  power in `Sym X (n ^ k)`.
* `PaperLib.Group.NValuedGroup.IsCyclic`: predicate asserting generation of all elements by
  positive powers of a single element.
* `PaperLib.Group.NValuedGroup.ofGroup` and `PaperLib.Group.NValuedGroup.toGroup`: the equivalence
  between 1-valued groups and ordinary `Group` structures, including
  `monoidHomEquivNValuedGroupHom` and `mulEquivEquivNValuedGroupEquiv`.
* `PaperLib.Group.NValuedGroup.natTwoValued`: the canonical 2-valued group structure on `ℕ` with
  `nvMul x y = [x + y, |x - y|]`.
* `PaperLib.Group.NValuedGroup.boolTwoValued`: the irreducible 2-valued group of order 2 on `Bool`
  (modeling `ℤ / 3ℤ` modulo inversion).

## Main results

* `PaperLib.Group.NValuedGroup.one_unique`: uniqueness of left and right units in an `n`-valued
  group.
* `PaperLib.Group.NValuedGroup.mem_nvPow_add`, `PaperLib.Group.NValuedGroup.nvPow_succ_left`, and
  `PaperLib.Group.NValuedGroup.map_nvPow`: power laws and homomorphism invariance.
* `PaperLib.Group.NValuedGroup.natTwoValued_isCyclic` and
  `PaperLib.Group.NValuedGroup.boolTwoValued_isCyclic`: cyclicity of canonical 2-valued groups.

## References

* V. M. Buchstaber and S. P. Novikov, *Formal groups, power systems and Adams operators*,
  Mat. Sb. (N.S.) **84 (126)** (1971), 81–118; English transl. Math. USSR-Sb. **13** (1971),
  80–116, DOI `10.1070/sm1971v013n01abeh001030`.
* V. M. Buchstaber, *n-valued groups: theory and applications*, Moscow Math. J. **6** (2006),
  57–84, DOI `10.17323/1609-4514-2006-6-1-57-84`.
* Mikhail Kornev, *$n$-valued Coset Groups and Dynamics*, arXiv:2401.12718 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped PaperLib.Sym

namespace PaperLib.Group.NValuedGroup

section Elementary

variable {X Y : Type*} {n : ℕ} [NValuedGroup X n] [NValuedGroup Y n]

/-- A left unit in an `n`-valued group must equal `NValuedGroup.one`. -/
theorem one_unique (e' : X) (h : ∀ x : X, nvMul e' x = Sym.replicate n x) :
    e' = one (X := X) n := by
  have h1 := h (one n)
  rw [nvMul_one, Sym.replicate_right_inj (n_pos (X := X) (n := n)).ne'] at h1
  exact h1

/-- A right unit in an `n`-valued group must equal `NValuedGroup.one`. -/
theorem one_unique_right (e' : X) (h : ∀ x : X, nvMul x e' = Sym.replicate n x) :
    e' = one (X := X) n := by
  have h1 := h (one n)
  rw [one_nvMul, Sym.replicate_right_inj (n_pos (X := X) (n := n)).ne'] at h1
  exact h1

/-- In any `n`-valued group, `one` lies in `nvMul one one`. -/
theorem one_mem_nvMul_one_one :
    one (X := X) n ∈ nvMul (n := n) (one n) (one n) := by
  rw [one_nvMul, Sym.mem_replicate]
  exact ⟨(n_pos (X := X) (n := n)).ne', rfl⟩

/-- Any `n`-valued group over the empty type is uninhabited. -/
theorem isEmpty_of_empty (m : ℕ) : IsEmpty (NValuedGroup Empty m) :=
  ⟨fun inst ↦ Empty.elim inst.one⟩

/-- No type admits a `0`-valued group structure. -/
theorem isEmpty_zero (α : Type*) : IsEmpty (NValuedGroup α 0) :=
  ⟨fun inst ↦ @Nat.not_lt_zero 0 (@n_pos α 0 inst)⟩

end Elementary

section Powers

variable {X Y : Type*} {n : ℕ} [NValuedGroup X n] [NValuedGroup Y n]

/-- The `k`-th `n`-valued power of `x : X`, living in `Sym X (n ^ k)`.
At `k = 0`, it is the singleton symmetric power `[one]` of length `1 = n ^ 0`; at `k + 1`, each
element of `nvPow x k` is multiplied on the right by `x`. -/
def nvPow (x : X) : (k : ℕ) → Sym X (n ^ k)
  | 0 => Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv (one n))
  | k + 1 => Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (nvPow x k) (fun y ↦ nvMul y x))

/-- Base case `k = 0` for `nvPow`. -/
theorem nvPow_zero (x : X) :
    nvPow (n := n) x 0 = Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv (one n)) := by
  rfl

/-- Inductive step `k + 1` for `nvPow`. -/
theorem nvPow_succ (x : X) (k : ℕ) :
    nvPow (n := n) x (k + 1) =
      Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (nvPow x k) (fun y ↦ nvMul y x)) := by
  rfl

/-- Membership in `nvPow x 0` characterizes equality with `one`. -/
@[simp]
theorem mem_nvPow_zero {x y : X} : y ∈ nvPow (n := n) x 0 ↔ y = one n := by
  rw [nvPow_zero, Sym.mem_cast, ← Sym.mem_coe, Sym.oneEquiv_apply]
  simp

/-- The first `n`-valued power `nvPow x 1` consists of `n` copies of `x`. -/
theorem nvPow_one (x : X) :
    nvPow (n := n) x 1 = Sym.cast (Nat.pow_one n).symm (Sym.replicate n x) := by
  apply Sym.ext
  rw [nvPow_succ, nvPow_zero, Sym.coe_cast, PaperLib.Sym.coe_bind, Sym.coe_cast, Sym.coe_cast,
    Sym.oneEquiv_apply]
  simp [Sym.coe_replicate]

/-- Membership in `nvPow x 1` characterizes equality with `x`. -/
@[simp]
theorem mem_nvPow_one {x y : X} : y ∈ nvPow (n := n) x 1 ↔ y = x := by
  rw [nvPow_one, Sym.mem_cast, Sym.mem_replicate,
    and_iff_right (n_pos (X := X) (n := n)).ne']

/-- Right and left multiplication of `nvPow x k` by `x` coincide in `Sym X (n ^ k * n)`. -/
theorem nvPow_succ_bind_comm (x : X) (k : ℕ) :
    PaperLib.Sym.bind (nvPow (n := n) x k) (fun y ↦ nvMul (n := n) y x) =
      PaperLib.Sym.bind (nvPow (n := n) x k) (nvMul (n := n) x) := by
  induction k with
  | zero =>
    apply Sym.ext
    rw [nvPow_zero, PaperLib.Sym.coe_bind, PaperLib.Sym.coe_bind, Sym.coe_cast, Sym.oneEquiv_apply]
    simp
  | succ k ih =>
    have ih_coe : (PaperLib.Sym.bind (nvPow (n := n) x k) (fun y ↦ nvMul (n := n) y x) :
        Multiset X) =
        (PaperLib.Sym.bind (nvPow (n := n) x k) (nvMul (n := n) x) : Multiset X) :=
      congrArg Sym.toMultiset ih
    simp only [PaperLib.Sym.coe_bind] at ih_coe
    apply Sym.ext
    simp only [nvPow_succ, PaperLib.Sym.coe_bind, Sym.coe_cast]
    conv_lhs => rw [ih_coe]
    simp only [Multiset.bind_assoc]
    refine Multiset.bind_congr fun y _ ↦ ?_
    have hassoc := congrArg Sym.toMultiset (nvMul_assoc (n := n) x y x)
    simp only [PaperLib.Sym.coe_bind] at hassoc
    exact hassoc.symm

/-- Inductive step for `nvPow` expressed using left multiplication by `x`. -/
theorem nvPow_succ_left (x : X) (k : ℕ) :
    nvPow (n := n) x (k + 1) =
      Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (nvPow x k) (nvMul (n := n) x)) := by
  rw [nvPow_succ, nvPow_succ_bind_comm]

/-- Membership in `nvPow x (k + 1)` via right multiplication by `x`. -/
theorem mem_nvPow_succ {x y : X} {k : ℕ} :
    y ∈ nvPow (n := n) x (k + 1) ↔ ∃ z ∈ nvPow (n := n) x k, y ∈ nvMul (n := n) z x := by
  simp [nvPow_succ]

/-- Membership in `nvPow x (k + 1)` via left multiplication by `x`. -/
theorem mem_nvPow_succ_left {x y : X} {k : ℕ} :
    y ∈ nvPow (n := n) x (k + 1) ↔ ∃ z ∈ nvPow (n := n) x k, y ∈ nvMul (n := n) x z := by
  simp [nvPow_succ_left]

/-- Multiplying `nvPow x j` with `nvPow x k` via `PaperLib.Sym.bind` yields `n` copies of
`nvPow x (j + k)` (accounting for the unit factor `one * one` of length `n`). -/
theorem bind_nvPow_add (x : X) (j k : ℕ) :
    PaperLib.Sym.bind (nvPow (n := n) x j)
      (fun a ↦ PaperLib.Sym.bind (nvPow (n := n) x k) (nvMul (n := n) a)) =
      Sym.cast (by rw [Nat.pow_add, Nat.mul_comm n, Nat.mul_assoc])
        (PaperLib.Sym.bind (Sym.replicate n (one (X := X) n))
          (fun _ ↦ nvPow (n := n) x (j + k))) := by
  induction k with
  | zero =>
    apply Sym.ext
    have hcomm := congrArg Sym.toMultiset
      (PaperLib.Sym.bind_const_eq_comm (nvPow (n := n) x j) (one (X := X) n) n)
    simp only [nvPow_zero, PaperLib.Sym.coe_bind, Sym.coe_cast, Sym.coe_replicate] at hcomm ⊢
    simp only [Nat.add_zero]
    rw [← hcomm]
    refine Multiset.bind_congr fun y _ ↦ ?_
    simp [Sym.oneEquiv_apply, Sym.coe_replicate]
  | succ k ih =>
    have ih_coe := congrArg Sym.toMultiset ih
    apply Sym.ext
    simp only [nvPow_succ, PaperLib.Sym.coe_bind, Sym.coe_cast] at ih_coe ⊢
    have hlhs : ((nvPow (n := n) x j : Multiset X).bind fun a ↦
          ((nvPow (n := n) x k : Multiset X).bind fun y ↦ (nvMul (n := n) y x : Multiset X)).bind
            fun t ↦ (nvMul (n := n) a t : Multiset X)) =
        ((nvPow (n := n) x j : Multiset X).bind fun a ↦
          (nvPow (n := n) x k : Multiset X).bind fun y ↦ (nvMul (n := n) a y : Multiset X)).bind
            fun t ↦ (nvMul (n := n) t x : Multiset X) := by
      rw [Multiset.bind_assoc]
      refine Multiset.bind_congr fun a _ ↦ ?_
      rw [Multiset.bind_assoc, Multiset.bind_assoc]
      refine Multiset.bind_congr fun y _ ↦ ?_
      have hassoc := congrArg Sym.toMultiset (nvMul_assoc (n := n) a y x)
      simp only [PaperLib.Sym.coe_bind] at hassoc
      exact hassoc
    rw [hlhs, ih_coe, Multiset.bind_assoc, ← Nat.add_assoc]
    simp [nvPow_succ]

/-- An element lies in `nvPow x (j + k)` iff it appears in `nvMul a b` for some `a ∈ nvPow x j`
and `b ∈ nvPow x k`. -/
theorem mem_nvPow_add {x z : X} {j k : ℕ} :
    z ∈ nvPow (n := n) x (j + k) ↔
      ∃ a ∈ nvPow (n := n) x j, ∃ b ∈ nvPow (n := n) x k, z ∈ nvMul (n := n) a b := by
  have hne : n ≠ 0 := (n_pos (X := X) (n := n)).ne'
  have h1 : z ∈ nvPow (n := n) x (j + k) ↔
      z ∈ PaperLib.Sym.bind (Sym.replicate n (one (X := X) n))
        (fun _ ↦ nvPow (n := n) x (j + k)) :=
    ⟨fun hz ↦ PaperLib.Sym.mem_bind.2 ⟨one n, Sym.mem_replicate.2 ⟨hne, rfl⟩, hz⟩,
      fun hz ↦ by
        rcases PaperLib.Sym.mem_bind.1 hz with ⟨_, _, h⟩
        exact h⟩
  rw [h1]
  have hbind := congrArg (fun s : Sym X (n ^ j * (n ^ k * n)) ↦ z ∈ s)
    (bind_nvPow_add x j k)
  simp only [Sym.mem_cast, PaperLib.Sym.mem_bind] at hbind ⊢
  exact hbind.symm.to_iff

/-- Closure of `nvPow` under `n`-valued multiplication. -/
theorem nvMul_mem_nvPow_add {x a b c : X} {j k : ℕ}
    (ha : a ∈ nvPow (n := n) x j) (hb : b ∈ nvPow (n := n) x k)
    (hc : c ∈ nvMul (n := n) a b) : c ∈ nvPow (n := n) x (j + k) :=
  mem_nvPow_add.2 ⟨a, ha, b, hb, hc⟩

/-- Homomorphisms of `n`-valued groups preserve `nvPow`. -/
@[simp]
theorem map_nvPow (f : NValuedGroupHom X Y n) (x : X) (k : ℕ) :
    (nvPow (n := n) x k).map f = nvPow (n := n) (f x) k := by
  induction k with
  | zero =>
    apply Sym.ext
    rw [nvPow_zero, nvPow_zero, PaperLib.Sym.map_cast, Sym.coe_cast, Sym.coe_cast, Sym.coe_map,
      Sym.oneEquiv_apply, Sym.oneEquiv_apply, Sym.coe_mk, Sym.coe_mk, Multiset.map_singleton,
      f.map_one]
  | succ k ih =>
    have ih_coe := congrArg Sym.toMultiset ih
    apply Sym.ext
    simp only [nvPow_succ, PaperLib.Sym.map_cast, Sym.coe_cast, Sym.coe_map,
      PaperLib.Sym.coe_bind] at ih_coe ⊢
    rw [Multiset.map_bind]
    have hmap : ((nvPow (n := n) x k : Multiset X).bind fun z ↦
        Multiset.map (⇑f) (nvMul (n := n) z x : Multiset X)) =
        ((nvPow (n := n) x k : Multiset X).bind fun z ↦
          (nvMul (n := n) (f z) (f x) : Multiset Y)) :=
      Multiset.bind_congr fun z _ ↦ (congrArg Sym.toMultiset (f.map_nvMul z x)).symm
    rw [hmap, ← Multiset.bind_map (↑(nvPow (n := n) x k))
      (fun a ↦ (nvMul (n := n) a (f x) : Multiset Y)) f, ih_coe]

/-- If `a ∈ nvPow x k`, then `f a ∈ nvPow (f x) k` for any homomorphism `f`. -/
theorem mem_nvPow_map (f : NValuedGroupHom X Y n) {x a : X} {k : ℕ}
    (ha : a ∈ nvPow (n := n) x k) : f a ∈ nvPow (n := n) (f x) k := by
  rw [← map_nvPow]
  exact Sym.mem_map.2 ⟨a, ha, rfl⟩

end Powers

section Cyclic

/-- An `n`-valued group `X` is cyclic if there exists `g : X` such that every element of `X`
appears in `nvPow g k` for some `k > 0`. -/
def IsCyclic (X : Type*) (n : ℕ) [NValuedGroup X n] : Prop :=
  ∃ g : X, ∀ h : X, ∃ k : ℕ, 0 < k ∧ h ∈ nvPow (n := n) g k

variable {X Y : Type*} {n : ℕ} [NValuedGroup X n] [NValuedGroup Y n]

/-- Definitional unfolding of `NValuedGroup.IsCyclic`. -/
theorem isCyclic_def :
    IsCyclic X n ↔ ∃ g : X, ∀ h : X, ∃ k : ℕ, 0 < k ∧ h ∈ nvPow (n := n) g k := by
  rfl

/-- Characterization of `NValuedGroup.IsCyclic`. -/
theorem isCyclic_iff :
    IsCyclic X n ↔ ∃ g : X, ∀ h : X, ∃ k : ℕ, 0 < k ∧ h ∈ nvPow (n := n) g k := by
  rfl

/-- Surjective homomorphisms preserve cyclicity of `n`-valued groups. -/
theorem isCyclic_of_surjective (f : NValuedGroupHom X Y n)
    (hf : Function.Surjective f) (hx : IsCyclic X n) : IsCyclic Y n := by
  obtain ⟨g, hg⟩ := hx
  refine ⟨f g, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨k, hkpos, hkx⟩ := hg x
  exact ⟨k, hkpos, mem_nvPow_map f hkx⟩

/-- Isomorphic `n`-valued groups have the same cyclicity property. -/
theorem isCyclic_congr (e : NValuedGroupEquiv X Y n) : IsCyclic X n ↔ IsCyclic Y n :=
  ⟨isCyclic_of_surjective e.toNValuedGroupHom (by simpa [Function.Surjective] using e.surjective),
    isCyclic_of_surjective e.symm.toNValuedGroupHom
      (by simpa [Function.Surjective] using e.symm.surjective)⟩

end Cyclic

section OneValued

/-- Every ordinary group `G` carries a canonical `1`-valued group structure with
`nvMul x y = Sym.oneEquiv (x * y)`. -/
@[expose, instance_reducible]
def ofGroup (G : Type*) [Group G] : NValuedGroup G 1 where
  nvMul x y := Sym.oneEquiv (x * y)
  one := 1
  nvInv x := x⁻¹
  nvMul_assoc x y z := by
    simp only [PaperLib.Sym.bind_oneEquiv, mul_assoc]
  one_nvMul x := by
    apply Sym.ext
    simp [Sym.oneEquiv_apply, Sym.coe_replicate]
  nvMul_one x := by
    apply Sym.ext
    simp [Sym.oneEquiv_apply, Sym.coe_replicate]
  nvInv_nvMul x := by simp [Sym.oneEquiv_apply]
  nvMul_nvInv x := by simp [Sym.oneEquiv_apply]

/-- Multiplication in `ofGroup G` evaluates to the singleton `Sym.oneEquiv (x * y)`. -/
@[simp]
theorem ofGroup_nvMul (G : Type*) [Group G] (x y : G) :
    (ofGroup G).nvMul x y = Sym.oneEquiv (x * y) := by
  rfl

/-- The unit element of `ofGroup G` is `1 : G`. -/
@[simp]
theorem ofGroup_one (G : Type*) [Group G] : (ofGroup G).one = (1 : G) := by
  rfl

/-- Inversion in `ofGroup G` is group inversion. -/
@[simp]
theorem ofGroup_nvInv (G : Type*) [Group G] (x : G) : (ofGroup G).nvInv x = x⁻¹ := by
  rfl

/-- Every `1`-valued group carries an ordinary `Group` structure via `Sym.oneEquiv.symm`. -/
@[expose, instance_reducible]
def toGroup (X : Type*) [NValuedGroup X 1] : Group X where
  mul x y := Sym.oneEquiv.symm (nvMul x y)
  one := one 1
  inv x := nvInv 1 x
  mul_assoc x y z := by
    have hassoc := nvMul_assoc (n := 1) x y z
    set p := Sym.oneEquiv.symm (nvMul x y)
    set q := Sym.oneEquiv.symm (nvMul y z)
    have hp : nvMul x y = Sym.oneEquiv p := (Sym.oneEquiv.apply_symm_apply _).symm
    have hq : nvMul y z = Sym.oneEquiv q := (Sym.oneEquiv.apply_symm_apply _).symm
    rw [hp, hq, PaperLib.Sym.bind_oneEquiv, PaperLib.Sym.bind_oneEquiv] at hassoc
    have hassoc' : nvMul x q = nvMul p z :=
      (Sym.cast (Nat.one_mul 1).symm).injective hassoc
    exact (congrArg Sym.oneEquiv.symm hassoc').symm
  one_mul x := by
    have h : nvMul (one 1) x = Sym.oneEquiv x := by
      rw [one_nvMul]
      apply Sym.ext
      simp [Sym.oneEquiv_apply, Sym.coe_replicate]
    change Sym.oneEquiv.symm (nvMul (one 1) x) = x
    rw [h, Equiv.symm_apply_apply]
  mul_one x := by
    have h : nvMul x (one 1) = Sym.oneEquiv x := by
      rw [nvMul_one]
      apply Sym.ext
      simp [Sym.oneEquiv_apply, Sym.coe_replicate]
    change Sym.oneEquiv.symm (nvMul x (one 1)) = x
    rw [h, Equiv.symm_apply_apply]
  inv_mul_cancel x := by
    change Sym.oneEquiv.symm (nvMul (nvInv 1 x) x) = one 1
    exact PaperLib.Sym.oneEquiv_symm_eq_of_mem (nvInv_nvMul x)

/-- Multiplication in `toGroup X` is the unique element of `nvMul x y`. -/
@[simp]
theorem toGroup_mul (X : Type*) [NValuedGroup X 1] (x y : X) :
    (toGroup X).mul x y = Sym.oneEquiv.symm (nvMul x y) := by
  rfl

/-- The unit of `toGroup X` is `NValuedGroup.one`. -/
@[simp]
theorem toGroup_one (X : Type*) [NValuedGroup X 1] :
    (toGroup X).one = one (X := X) 1 := by
  rfl

/-- Inversion in `toGroup X` is `NValuedGroup.nvInv`. -/
@[simp]
theorem toGroup_inv (X : Type*) [NValuedGroup X 1] (x : X) :
    (toGroup X).inv x = nvInv (X := X) 1 x := by
  rfl

/-- Converting a `1`-valued group to a `Group` and back recovers the exact `1`-valued group
instance. -/
theorem ofGroup_toGroup (X : Type*) (inst : NValuedGroup X 1) :
    @ofGroup X (@toGroup X inst) = inst :=
  NValuedGroup.ext (fun _ _ ↦ Sym.oneEquiv.apply_symm_apply _) rfl (fun _ ↦ rfl)

/-- Converting a `Group` to a `1`-valued group and back recovers the original multiplication. -/
theorem toGroup_ofGroup_mul (G : Type*) [Group G] (x y : G) :
    (@toGroup G (ofGroup G)).mul x y = x * y := by
  change Sym.oneEquiv.symm (Sym.oneEquiv (x * y)) = x * y
  exact Equiv.symm_apply_apply _ _

/-- Group homomorphisms between ordinary groups correspond bijectively to `1`-valued group
homomorphisms between their induced `1`-valued groups. -/
def monoidHomEquivNValuedGroupHom (G H : Type*) [Group G] [Group H] :
    (G →* H) ≃ @NValuedGroupHom G H 1 (ofGroup G) (ofGroup H) where
  toFun f :=
    let _ := ofGroup G
    let _ := ofGroup H
    { toFun := f
      map_one' := f.map_one
      map_nvInv' := f.map_inv
      map_nvMul' := fun x y ↦ by
        simp only [ofGroup_nvMul]
        apply Sym.ext
        simp [Sym.oneEquiv_apply, f.map_mul] }
  invFun φ :=
    let _ := ofGroup G
    let _ := ofGroup H
    { toFun := φ
      map_one' := φ.map_one
      map_mul' := fun x y ↦ by
        have h := φ.map_nvMul x y
        simp only [ofGroup_nvMul] at h
        apply Sym.oneEquiv.injective
        rw [h]
        apply Sym.ext
        simp [Sym.oneEquiv_apply] }
  left_inv f := by
    ext
    rfl
  right_inv φ := by
    apply @NValuedGroupHom.ext G H 1 (ofGroup G) (ofGroup H)
    intro x
    rfl

/-- Group isomorphisms between ordinary groups correspond bijectively to `1`-valued group
isomorphisms between their induced `1`-valued groups. -/
def mulEquivEquivNValuedGroupEquiv (G H : Type*) [Group G] [Group H] :
    (G ≃* H) ≃ @NValuedGroupEquiv G H 1 (ofGroup G) (ofGroup H) where
  toFun e :=
    let _ := ofGroup G
    let _ := ofGroup H
    { toEquiv := e.toEquiv
      map_one' := e.map_one
      map_nvInv' := e.map_inv
      map_nvMul' := fun x y ↦ by
        simp only [ofGroup_nvMul]
        apply Sym.ext
        simp [Sym.oneEquiv_apply, e.map_mul] }
  invFun φ :=
    let _ := ofGroup G
    let _ := ofGroup H
    { toEquiv := φ.toEquiv
      map_mul' := fun x y ↦ by
        have h := φ.map_nvMul x y
        simp only [ofGroup_nvMul] at h
        apply Sym.oneEquiv.injective
        change Sym.oneEquiv (φ (x * y)) = Sym.oneEquiv (φ x * φ y)
        rw [h]
        apply Sym.ext
        simp [Sym.oneEquiv_apply] }
  left_inv e := by
    ext
    rfl
  right_inv φ := by
    apply @NValuedGroupEquiv.ext G H 1 (ofGroup G) (ofGroup H)
    intro x
    rfl

/-- Non-commutativity witness for `1`-valued groups: `Equiv.Perm (Fin 3)` under `ofGroup` has
non-commuting elements. -/
theorem ofGroup_perm_fin3_noncomm :
    ∃ x y : Equiv.Perm (Fin 3),
      (ofGroup (Equiv.Perm (Fin 3))).nvMul x y ≠ (ofGroup (Equiv.Perm (Fin 3))).nvMul y x := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2
      invFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2
      left_inv := by rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      right_inv := by rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl }
  let τ : Equiv.Perm (Fin 3) :=
    { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
      invFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
      left_inv := by rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      right_inv := by rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl }
  refine ⟨σ, τ, fun h ↦ ?_⟩
  simp only [ofGroup_nvMul, EmbeddingLike.apply_eq_iff_eq] at h
  have h0 : (σ * τ) 0 = (τ * σ) 0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) h
  simp only [Equiv.Perm.mul_apply] at h0
  revert h0
  decide

end OneValued

section TwoValuedExamples

/-- Helper identity expanding the left-associated triple product in the canonical 2-valued group
on `ℕ` into a symmetric 4-element multiset. -/
private theorem natTwoValued_assoc_lhs (x y z : ℕ) :
    ((PaperLib.Sym.bind ((y + z) ::ₛ Int.natAbs ((y : ℤ) - z) ::ₛ Sym.nil)
      (fun t ↦ (x + t) ::ₛ Int.natAbs ((x : ℤ) - t) ::ₛ Sym.nil) : Sym ℕ 4) : Multiset ℕ) =
      (x + y + z) ::ₘ ((x : ℤ) + y - z).natAbs ::ₘ ((x : ℤ) - y + z).natAbs ::ₘ
        (-(x : ℤ) + y + z).natAbs ::ₘ 0 := by
  simp only [PaperLib.Sym.coe_bind, Sym.coe_cons, Sym.coe_nil, Multiset.cons_bind,
    Multiset.zero_bind, add_zero, Multiset.cons_add, Multiset.zero_add]
  by_cases hyz : y ≤ z
  · have h1 : x + Int.natAbs ((y : ℤ) - z) = ((x : ℤ) - y + z).natAbs := by omega
    have h2 : Int.natAbs ((x : ℤ) - ↑(y + z)) = (-(x : ℤ) + y + z).natAbs := by omega
    have h3 : Int.natAbs ((x : ℤ) - Int.natAbs ((y : ℤ) - z)) = ((x : ℤ) + y - z).natAbs := by
      omega
    rw [h1, h2, h3, ← add_assoc]
    rw [Multiset.cons_swap (((x : ℤ) - y + z).natAbs) (((x : ℤ) + y - z).natAbs)]
    rw [Multiset.cons_swap ((-(x : ℤ) + y + z).natAbs) (((x : ℤ) + y - z).natAbs)]
    rw [Multiset.cons_swap ((-(x : ℤ) + y + z).natAbs) (((x : ℤ) - y + z).natAbs)]
  · have h1 : x + Int.natAbs ((y : ℤ) - z) = ((x : ℤ) + y - z).natAbs := by omega
    have h2 : Int.natAbs ((x : ℤ) - ↑(y + z)) = (-(x : ℤ) + y + z).natAbs := by omega
    have h3 : Int.natAbs ((x : ℤ) - Int.natAbs ((y : ℤ) - z)) = ((x : ℤ) - y + z).natAbs := by
      omega
    rw [h1, h2, h3, ← add_assoc]
    rw [Multiset.cons_swap ((-(x : ℤ) + y + z).natAbs) (((x : ℤ) + y - z).natAbs)]
    rw [Multiset.cons_swap ((-(x : ℤ) + y + z).natAbs) (((x : ℤ) - y + z).natAbs)]

/-- Helper identity expanding the right-associated triple product in the canonical 2-valued group
on `ℕ` into the same symmetric 4-element multiset. -/
private theorem natTwoValued_assoc_rhs (x y z : ℕ) :
    ((PaperLib.Sym.bind ((x + y) ::ₛ Int.natAbs ((x : ℤ) - y) ::ₛ Sym.nil)
      (fun t ↦ (t + z) ::ₛ Int.natAbs ((t : ℤ) - z) ::ₛ Sym.nil) : Sym ℕ 4) : Multiset ℕ) =
      (x + y + z) ::ₘ ((x : ℤ) + y - z).natAbs ::ₘ ((x : ℤ) - y + z).natAbs ::ₘ
        (-(x : ℤ) + y + z).natAbs ::ₘ 0 := by
  simp only [PaperLib.Sym.coe_bind, Sym.coe_cons, Sym.coe_nil, Multiset.cons_bind,
    Multiset.zero_bind, add_zero, Multiset.cons_add, Multiset.zero_add]
  by_cases hxy : x ≤ y
  · have h1 : Int.natAbs ((↑(x + y) : ℤ) - z) = ((x : ℤ) + y - z).natAbs := by omega
    have h2 : Int.natAbs ((x : ℤ) - y) + z = (-(x : ℤ) + y + z).natAbs := by omega
    have h3 : Int.natAbs ((Int.natAbs ((x : ℤ) - y) : ℤ) - z) = ((x : ℤ) - y + z).natAbs := by
      omega
    rw [h1, h2, h3]
    rw [Multiset.cons_swap ((-(x : ℤ) + y + z).natAbs) (((x : ℤ) - y + z).natAbs)]
  · have h1 : Int.natAbs ((↑(x + y) : ℤ) - z) = ((x : ℤ) + y - z).natAbs := by omega
    have h2 : Int.natAbs ((x : ℤ) - y) + z = ((x : ℤ) - y + z).natAbs := by omega
    have h3 : Int.natAbs ((Int.natAbs ((x : ℤ) - y) : ℤ) - z) = (-(x : ℤ) + y + z).natAbs := by
      omega
    rw [h1, h2, h3]

/-- The canonical Buchstaber–Novikov 2-valued group structure on `ℕ` with
`nvMul x y = [x + y, |x - y|]`, unit `0`, and self-inverse `nvInv x = x`. -/
@[expose, instance_reducible]
def natTwoValued : NValuedGroup ℕ 2 where
  nvMul x y := (x + y) ::ₛ Int.natAbs ((x : ℤ) - y) ::ₛ Sym.nil
  one := 0
  nvInv x := x
  nvMul_assoc x y z := by
    apply Sym.ext
    exact (natTwoValued_assoc_lhs x y z).trans (natTwoValued_assoc_rhs x y z).symm
  one_nvMul x := by
    apply Sym.ext
    simp [Sym.coe_cons, Sym.coe_replicate]
  nvMul_one x := by
    apply Sym.ext
    simp [Sym.coe_cons, Sym.coe_replicate]
  nvInv_nvMul x := by
    simp
  nvMul_nvInv x := by
    simp

/-- Evaluation of `natTwoValued.nvMul`. -/
@[simp]
theorem natTwoValued_nvMul (x y : ℕ) :
    natTwoValued.nvMul x y = (x + y) ::ₛ Int.natAbs ((x : ℤ) - y) ::ₛ Sym.nil := by
  rfl

/-- The unit of `natTwoValued` is `0`. -/
@[simp]
theorem natTwoValued_one : natTwoValued.one = 0 := by
  rfl

/-- Inversion in `natTwoValued` is the identity function. -/
@[simp]
theorem natTwoValued_nvInv (x : ℕ) : natTwoValued.nvInv x = x := by
  rfl

/-- Multiplication in `natTwoValued` is commutative. -/
theorem natTwoValued_comm (x y : ℕ) :
    natTwoValued.nvMul x y = natTwoValued.nvMul y x := by
  apply Sym.ext
  have habs : Int.natAbs ((x : ℤ) - y) = Int.natAbs ((y : ℤ) - x) := by
    rw [← Int.natAbs_neg, Int.neg_sub]
  simp [add_comm, habs]

/-- Explicit non-degenerate multiplication check in `natTwoValued`: `nvMul 3 5 = [8, 2]`. -/
theorem natTwoValued_nontrivial_mul :
    8 ∈ natTwoValued.nvMul 3 5 ∧ 2 ∈ natTwoValued.nvMul 3 5 := by
  simp

/-- In `natTwoValued`, every positive integer `k` lies in the `k`-th power of `1`. -/
theorem mem_nvPow_one_natTwoValued : ∀ k : ℕ, 0 < k →
    k ∈ @nvPow ℕ 2 natTwoValued 1 k
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ => (@mem_nvPow_one ℕ 2 natTwoValued 1 1).2 rfl
  | k + 2, _ => by
    have ih := mem_nvPow_one_natTwoValued (k + 1) (Nat.succ_pos k)
    refine (@mem_nvPow_succ ℕ 2 natTwoValued 1 (k + 2) (k + 1)).2 ⟨k + 1, ih, ?_⟩
    simp

/-- The canonical 2-valued group `natTwoValued` on `ℕ` is cyclic, generated by `1`. -/
theorem natTwoValued_isCyclic : @IsCyclic ℕ 2 natTwoValued := by
  refine ⟨1, fun h ↦ ?_⟩
  rcases h with rfl | h
  · refine ⟨2, by omega, (@mem_nvPow_succ ℕ 2 natTwoValued 1 0 1).2
      ⟨1, (@mem_nvPow_one ℕ 2 natTwoValued 1 1).2 rfl, ?_⟩⟩
    simp
  · exact ⟨h + 1, Nat.succ_pos h, mem_nvPow_one_natTwoValued (h + 1) (Nat.succ_pos h)⟩

/-- The irreducible 2-valued group of order 2 on `Bool` (isomorphic to `ℤ / 3ℤ` modulo sign):
`false` is the unit and `true * true = [false, true]`. -/
@[expose, instance_reducible]
def boolTwoValued : NValuedGroup Bool 2 where
  nvMul x y := match x, y with
    | false, y => Sym.replicate 2 y
    | x, false => Sym.replicate 2 x
    | true, true => false ::ₛ true ::ₛ Sym.nil
  one := false
  nvInv x := x
  nvMul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> ext c <;> cases c <;>
      simp [Sym.coe_cons, Sym.coe_replicate]
  one_nvMul x := by cases x <;> rfl
  nvMul_one x := by cases x <;> rfl
  nvInv_nvMul x := by cases x <;> simp
  nvMul_nvInv x := by cases x <;> simp

/-- Evaluation of `boolTwoValued.nvMul`. -/
@[simp]
theorem boolTwoValued_nvMul (x y : Bool) :
    boolTwoValued.nvMul x y = match x, y with
      | false, y => Sym.replicate 2 y
      | x, false => Sym.replicate 2 x
      | true, true => false ::ₛ true ::ₛ Sym.nil := by
  rfl

/-- The unit of `boolTwoValued` is `false`. -/
@[simp]
theorem boolTwoValued_one : boolTwoValued.one = false := by
  rfl

/-- Inversion in `boolTwoValued` is the identity function. -/
@[simp]
theorem boolTwoValued_nvInv (x : Bool) : boolTwoValued.nvInv x = x := by
  rfl

/-- Non-degeneracy of `boolTwoValued`: `true * true` contains both `false` and `true`. -/
theorem boolTwoValued_nontrivial_mul :
    false ∈ boolTwoValued.nvMul true true ∧ true ∈ boolTwoValued.nvMul true true := by
  simp

/-- The irreducible 2-valued group `boolTwoValued` is cyclic, generated by `true`. -/
theorem boolTwoValued_isCyclic : @IsCyclic Bool 2 boolTwoValued := by
  refine ⟨true, fun h ↦ ?_⟩
  cases h with
  | false =>
    exact ⟨2, by omega, (@mem_nvPow_succ Bool 2 boolTwoValued true false 1).2
      ⟨true, (@mem_nvPow_one Bool 2 boolTwoValued true true).2 rfl, by simp⟩⟩
  | true => exact ⟨1, by omega, (@mem_nvPow_one Bool 2 boolTwoValued true true).2 rfl⟩

end TwoValuedExamples

end PaperLib.Group.NValuedGroup
