module

public import Mathlib.LinearAlgebra.Alternating.Curry

import Mathlib.GroupTheory.Perm.Fin

/-!
# Matsushima--Nijenhuis Pre-Lie Cochains, Unshuffles, and Circle Product

This module develops pre-Lie cochain complexes, block unshuffles, and the Matsushima--Nijenhuis
graded circle product and graded commutator bracket over an arbitrary commutative ring `R`,
without characteristic or invertibility assumptions:

1. **Pre-Lie cochains**: `PreLie.PreLieCochain R g V p`, modeling
   `C^{p+1}(g; V) = Hom_R(∧^p g ⊗ g, V)` via Mathlib's `AlternatingMap R g (g →ₗ[R] V) (Fin p)`,
   equipped with `apply`, `@[ext]` extensionality, alternation lemmas (`map_eq_zero_of_eq`,
   `map_swap`, `map_perm`), degree-`0` and degree-`1` constructors `ofLinearMap` and `ofBilin`,
   Cartan interior product `interior`, and index-cast equivalences `domCongr`.
2. **Block unshuffles**: `PreLie.IsUnshuffle2`, `PreLie.unshuffle2Finset`, `PreLie.IsUnshuffle3`,
   and `PreLie.unshuffle3Finset` on `Equiv.Perm (Fin m)`.
3. **Matsushima--Nijenhuis circle product and bracket**: partial compositions `PreLie.mnCircle1`
   and `PreLie.mnCircle2`, the graded circle product `PreLie.mnCircle`, the graded commutator
   bracket `PreLie.mnBracket`, and `R`-bilinearity (`mnCircle_add_left`, `mnCircle_add_right`,
   `mnCircle_smul_left`, `mnCircle_smul_right`).

## Main declarations

- `PreLie.PreLieCochain`, `PreLie.PreLieCochain.apply`, `PreLie.PreLieCochain.ext`,
  `PreLie.PreLieCochain.toAltLinearEquiv`, `PreLie.PreLieCochain.map_eq_zero_of_eq`,
  `PreLie.PreLieCochain.map_swap`, `PreLie.PreLieCochain.map_perm`,
  `PreLie.PreLieCochain.ofLinearMap`, `PreLie.PreLieCochain.ofBilin`,
  `PreLie.PreLieCochain.interior`, `PreLie.PreLieCochain.domCongr`.
- `PreLie.IsUnshuffle2`, `PreLie.unshuffle2Finset`, `PreLie.IsUnshuffle3`,
  `PreLie.unshuffle3Finset`.
- `PreLie.mnCircle1`, `PreLie.mnCircle2`, `PreLie.mnCircle`, `PreLie.mnBracket`,
  `PreLie.mnCircle_add_left`, `PreLie.mnCircle_add_right`, `PreLie.mnCircle_smul_left`,
  `PreLie.mnCircle_smul_right`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

/-! ### 1. Pre-Lie Cochains and Cartan Interior Product -/

section Cochain

/-- A `(p + 1)`-cochain on an `R`-module `g` with values in `V`, represented as an alternating
`p`-linear map `∧^p g →ₗ[R] (g →ₗ[R] V)` in the first `p` arguments and `R`-linear in the last
argument. -/
structure PreLieCochain (R g V : Type*) [CommRing R] [AddCommGroup g] [Module R g]
    [AddCommGroup V] [Module R V] (p : ℕ) where
  /-- The underlying alternating multilinear map `g [⋀^Fin p]→ₗ[R] (g →ₗ[R] V)`. -/
  toAlt : g [⋀^Fin p]→ₗ[R] (g →ₗ[R] V)

namespace PreLieCochain

variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- Evaluate a pre-Lie cochain `P : PreLieCochain R g V p` at `xs : Fin p → g` and `z : g`. -/
@[expose]
def apply {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (z : g) : V :=
  P.toAlt xs z

/-- Definitional unfolding of `PreLieCochain.apply`. -/
theorem apply_def {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (z : g) :
    P.apply xs z = P.toAlt xs z := rfl

@[simp, grind =]
theorem apply_mk {p : ℕ} (f : g [⋀^Fin p]→ₗ[R] (g →ₗ[R] V)) (xs : Fin p → g) (z : g) :
    (⟨f⟩ : PreLieCochain R g V p).apply xs z = f xs z := rfl

/-- Pointwise extensionality for `PreLieCochain` via `PreLieCochain.apply`. -/
@[ext]
theorem ext {p : ℕ} {P Q : PreLieCochain R g V p}
    (h : ∀ (xs : Fin p → g) (z : g), P.apply xs z = Q.apply xs z) : P = Q := by
  cases P; cases Q; congr 1; ext xs z; exact h xs z

instance {p : ℕ} : Zero (PreLieCochain R g V p) := ⟨⟨0⟩⟩

instance {p : ℕ} : Inhabited (PreLieCochain R g V p) := ⟨0⟩

instance {p : ℕ} : Add (PreLieCochain R g V p) := ⟨fun P Q ↦ ⟨P.toAlt + Q.toAlt⟩⟩

instance {p : ℕ} : Neg (PreLieCochain R g V p) := ⟨fun P ↦ ⟨-P.toAlt⟩⟩

instance {p : ℕ} : Sub (PreLieCochain R g V p) := ⟨fun P Q ↦ ⟨P.toAlt - Q.toAlt⟩⟩

instance {p : ℕ} : SMul ℕ (PreLieCochain R g V p) := ⟨fun n P ↦ ⟨n • P.toAlt⟩⟩

instance {p : ℕ} : SMul ℤ (PreLieCochain R g V p) := ⟨fun z P ↦ ⟨z • P.toAlt⟩⟩

instance {p : ℕ} : SMul R (PreLieCochain R g V p) := ⟨fun r P ↦ ⟨r • P.toAlt⟩⟩

@[simp, grind =] theorem toAlt_zero {p : ℕ} : (0 : PreLieCochain R g V p).toAlt = 0 := rfl

@[simp, grind =] theorem toAlt_add {p : ℕ} (P Q : PreLieCochain R g V p) :
    (P + Q).toAlt = P.toAlt + Q.toAlt := rfl

@[simp, grind =] theorem toAlt_neg {p : ℕ} (P : PreLieCochain R g V p) :
    (-P).toAlt = -P.toAlt := rfl

@[simp, grind =] theorem toAlt_sub {p : ℕ} (P Q : PreLieCochain R g V p) :
    (P - Q).toAlt = P.toAlt - Q.toAlt := rfl

@[simp, grind =] theorem toAlt_nsmul {p : ℕ} (n : ℕ) (P : PreLieCochain R g V p) :
    (n • P).toAlt = n • P.toAlt := rfl

@[simp, grind =] theorem toAlt_zsmul {p : ℕ} (z : ℤ) (P : PreLieCochain R g V p) :
    (z • P).toAlt = z • P.toAlt := rfl

@[simp, grind =] theorem toAlt_smul {p : ℕ} (r : R) (P : PreLieCochain R g V p) :
    (r • P).toAlt = r • P.toAlt := rfl

@[simp, grind =] theorem zero_apply {p : ℕ} (xs : Fin p → g) (z : g) :
    (0 : PreLieCochain R g V p).apply xs z = 0 := rfl

@[simp, grind =] theorem add_apply {p : ℕ} (P Q : PreLieCochain R g V p) (xs : Fin p → g) (z : g) :
    (P + Q).apply xs z = P.apply xs z + Q.apply xs z := rfl

@[simp, grind =] theorem neg_apply {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (z : g) :
    (-P).apply xs z = -P.apply xs z := rfl

@[simp, grind =] theorem sub_apply {p : ℕ} (P Q : PreLieCochain R g V p) (xs : Fin p → g) (z : g) :
    (P - Q).apply xs z = P.apply xs z - Q.apply xs z := rfl

@[simp] theorem nsmul_apply {p : ℕ} (n : ℕ) (P : PreLieCochain R g V p) (xs : Fin p → g) (z : g) :
    (n • P).apply xs z = n • P.apply xs z := rfl

@[simp] theorem zsmul_apply {p : ℕ} (k : ℤ) (P : PreLieCochain R g V p) (xs : Fin p → g) (z : g) :
    (k • P).apply xs z = k • P.apply xs z := rfl

@[simp, grind =] theorem smul_apply {p : ℕ} (r : R) (P : PreLieCochain R g V p) (xs : Fin p → g)
    (z : g) : (r • P).apply xs z = r • P.apply xs z := rfl

instance instAddCommGroup {p : ℕ} : AddCommGroup (PreLieCochain R g V p) where
  add_assoc P Q S := by ext; simp [add_assoc]
  zero_add P := by ext; simp
  add_zero P := by ext; simp
  nsmul n P := n • P
  nsmul_zero P := by ext; simp
  nsmul_succ n P := by ext; simp [add_smul]
  zsmul k P := k • P
  zsmul_zero' P := by ext; simp
  zsmul_succ' n P := by ext; simp [add_smul]
  zsmul_neg' n P := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel P := by ext; simp
  add_comm P Q := by ext; simp [add_comm]
  sub_eq_add_neg P Q := by ext; simp [sub_eq_add_neg]

instance instModule {p : ℕ} : Module R (PreLieCochain R g V p) where
  one_smul P := by ext; simp
  mul_smul r s P := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r P Q := by ext; simp [smul_add]
  add_smul r s P := by ext; simp [add_smul]
  zero_smul P := by ext; simp

/-- Canonical `R`-linear equivalence between `PreLieCochain R g V p` and
`g [⋀^Fin p]→ₗ[R] (g →ₗ[R] V)`. -/
@[expose]
def toAltLinearEquiv (p : ℕ) : PreLieCochain R g V p ≃ₗ[R] (g [⋀^Fin p]→ₗ[R] (g →ₗ[R] V)) where
  toFun P := P.toAlt
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toAltLinearEquiv_apply (p : ℕ) (P : PreLieCochain R g V p) :
    toAltLinearEquiv p P = P.toAlt := rfl

@[simp, grind =] theorem toAltLinearEquiv_symm_apply (p : ℕ)
    (f : g [⋀^Fin p]→ₗ[R] (g →ₗ[R] V)) : (toAltLinearEquiv p).symm f = ⟨f⟩ := rfl

/-- Linearity of `P.apply xs` in the last argument `z`. -/
@[simp]
theorem apply_add_right {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (z₁ z₂ : g) :
    P.apply xs (z₁ + z₂) = P.apply xs z₁ + P.apply xs z₂ :=
  (P.toAlt xs).map_add z₁ z₂

/-- Zero property of `P.apply xs` in the last argument. -/
@[simp]
theorem apply_zero_right {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) :
    P.apply xs 0 = 0 :=
  (P.toAlt xs).map_zero

/-- Scalar linearity of `P.apply xs` in the last argument. -/
@[simp]
theorem apply_smul_right {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (r : R) (z : g) :
    P.apply xs (r • z) = r • P.apply xs z :=
  (P.toAlt xs).map_smul r z

/-- Multilinear additivity in coordinate `i` of the first `p` arguments. -/
@[simp]
theorem apply_update_add {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (i : Fin p)
    (x y z : g) :
    P.apply (Function.update xs i (x + y)) z =
      P.apply (Function.update xs i x) z + P.apply (Function.update xs i y) z := by
  simp [apply_def]

/-- Multilinear scalar homogeneity in coordinate `i` of the first `p` arguments. -/
@[simp]
theorem apply_update_smul {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (i : Fin p)
    (r : R) (x z : g) :
    P.apply (Function.update xs i (r • x)) z = r • P.apply (Function.update xs i x) z := by
  simp [apply_def]

/-- Vanishing when one of the first `p` arguments is `0`. -/
theorem map_coord_zero {p : ℕ} (P : PreLieCochain R g V p) {xs : Fin p → g} (i : Fin p)
    (h : xs i = 0) (z : g) : P.apply xs z = 0 := by
  simp [apply_def, P.toAlt.map_coord_zero i h]

/-- Alternation: `P.apply xs z = 0` whenever two distinct indices `i ≠ j` have `xs i = xs j`. -/
theorem map_eq_zero_of_eq {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) {i j : Fin p}
    (h : xs i = xs j) (hij : i ≠ j) (z : g) : P.apply xs z = 0 := by
  simp [apply_def, P.toAlt.map_eq_zero_of_eq xs h hij]

/-- Swapping two distinct indices `i ≠ j` in `xs` negates `P.apply xs z`. -/
theorem map_swap {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) {i j : Fin p}
    (hij : i ≠ j) (z : g) : P.apply (xs ∘ Equiv.swap i j) z = -P.apply xs z := by
  simp [apply_def, P.toAlt.map_swap xs hij]

/-- Permuting the first `p` arguments by `σ : Equiv.Perm (Fin p)` scales `P.apply xs z` by
`Equiv.Perm.sign σ`. -/
theorem map_perm {p : ℕ} (P : PreLieCochain R g V p) (xs : Fin p → g) (σ : Equiv.Perm (Fin p))
    (z : g) : P.apply (xs ∘ σ) z = Equiv.Perm.sign σ • P.apply xs z := by
  simp [apply_def, P.toAlt.map_perm xs σ]

/-- Construct a `0`-cochain (`1`-cochain in `C^1(g; V)`) from an `R`-linear map `f : g →ₗ[R] V`. -/
@[expose]
def ofLinearMap (f : g →ₗ[R] V) : PreLieCochain R g V 0 :=
  ⟨AlternatingMap.constOfIsEmpty R g (Fin 0) f⟩

/-- Definitional unfolding of `PreLieCochain.ofLinearMap`. -/
theorem ofLinearMap_def (f : g →ₗ[R] V) :
    ofLinearMap f = ⟨AlternatingMap.constOfIsEmpty R g (Fin 0) f⟩ := rfl

@[simp, grind =]
theorem ofLinearMap_apply (f : g →ₗ[R] V) (xs : Fin 0 → g) (z : g) :
    (ofLinearMap f).apply xs z = f z := rfl

/-- Construct a `1`-cochain (`2`-cochain in `C^2(g; V)`) from an `R`-bilinear map
`mul : g →ₗ[R] g →ₗ[R] V`. -/
@[expose]
def ofBilin (mul : g →ₗ[R] g →ₗ[R] V) : PreLieCochain R g V 1 :=
  ⟨AlternatingMap.ofSubsingleton R g (g →ₗ[R] V) (0 : Fin 1) mul⟩

/-- Definitional unfolding of `PreLieCochain.ofBilin`. -/
theorem ofBilin_def (mul : g →ₗ[R] g →ₗ[R] V) :
    ofBilin mul = ⟨AlternatingMap.ofSubsingleton R g (g →ₗ[R] V) (0 : Fin 1) mul⟩ := rfl

@[simp, grind =]
theorem ofBilin_apply (mul : g →ₗ[R] g →ₗ[R] V) (xs : Fin 1 → g) (z : g) :
    (ofBilin mul).apply xs z = mul (xs 0) z := rfl

/-- Cartan interior contraction `ι_x : PreLieCochain R g V (p + 1) →ₗ[R] PreLieCochain R g V p`
fixing the first alternating argument to `x : g`. -/
@[expose]
def interior {p : ℕ} (x : g) : PreLieCochain R g V (p + 1) →ₗ[R] PreLieCochain R g V p where
  toFun P := ⟨P.toAlt.curryLeft x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PreLieCochain.interior`. -/
theorem interior_def {p : ℕ} (x : g) (P : PreLieCochain R g V (p + 1)) :
    interior x P = ⟨P.toAlt.curryLeft x⟩ := rfl

@[simp, grind =]
theorem interior_apply {p : ℕ} (x : g) (P : PreLieCochain R g V (p + 1)) (ys : Fin p → g) (z : g) :
    (interior x P).apply ys z = P.apply (Fin.cons x ys) z := rfl

theorem apply_cons_add {p : ℕ} (P : PreLieCochain R g V (p + 1)) (x y : g) (ys : Fin p → g)
    (z : g) :
    P.apply (Fin.cons (α := fun _ ↦ g) (x + y) ys) z =
      P.apply (Fin.cons (α := fun _ ↦ g) x ys) z +
        P.apply (Fin.cons (α := fun _ ↦ g) y ys) z :=
  DFunLike.congr_fun (P.toAlt.map_vecCons_add ys x y) z

theorem apply_cons_smul {p : ℕ} (P : PreLieCochain R g V (p + 1)) (r : R) (x : g) (ys : Fin p → g)
    (z : g) :
    P.apply (Fin.cons (α := fun _ ↦ g) (r • x) ys) z =
      r • P.apply (Fin.cons (α := fun _ ↦ g) x ys) z :=
  DFunLike.congr_fun (P.toAlt.map_vecCons_smul ys r x) z

/-- Contracting twice with the same vector `x : g` vanishes identically. -/
@[simp]
theorem interior_self {p : ℕ} (x : g) (P : PreLieCochain R g V (p + 2)) :
    interior x (interior x P) = 0 := by
  ext ys z
  have h := AlternatingMap.curryLeft_same P.toAlt x
  exact DFunLike.congr_fun (AlternatingMap.congr_fun h ys) z

/-- Contracting with `x` then `y` is the negative of contracting with `y` then `x`. -/
theorem interior_swap {p : ℕ} (x y : g) (P : PreLieCochain R g V (p + 2)) :
    interior x (interior y P) = -interior y (interior x P) := by
  ext ys z
  have hne : (0 : Fin (p + 2)) ≠ 1 := Fin.zero_ne_one
  have hswap := P.map_swap (Fin.cons y (Fin.cons x ys)) hne z
  have hcomp : (Fin.cons y (Fin.cons x ys)) ∘ Equiv.swap (0 : Fin (p + 2)) 1 =
      Fin.cons x (Fin.cons y ys) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp
      · have hk0 : k.succ.succ ≠ (0 : Fin (p + 2)) := Fin.succ_ne_zero _
        have hk1 : k.succ.succ ≠ (1 : Fin (p + 2)) := by simp [Fin.ext_iff]
        simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  rw [hcomp] at hswap
  simp only [toAlt_neg, _root_.neg_apply, LinearMap.neg_apply, interior_def,
    AlternatingMap.curryLeft_apply_apply, PreLieCochain.apply_def] at hswap ⊢
  have h := congrArg Neg.neg hswap
  rw [neg_neg] at h
  exact h.symm

/-- Transport of cochain degree along an equality `h : p = q` via `finCongr h`. -/
@[expose]
def domCongr {p q : ℕ} (h : p = q) : PreLieCochain R g V p ≃ₗ[R] PreLieCochain R g V q where
  toFun P := ⟨P.toAlt.domDomCongr (finCongr h)⟩
  invFun Q := ⟨Q.toAlt.domDomCongr (finCongr h.symm)⟩
  left_inv P := by subst h; rfl
  right_inv Q := by subst h; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem domCongr_apply {p q : ℕ} (h : p = q) (P : PreLieCochain R g V p) (xs : Fin q → g)
    (z : g) : (P.domCongr h).apply xs z = P.apply (xs ∘ finCongr h) z := rfl

@[simp]
theorem domCongr_rfl {p : ℕ} (P : PreLieCochain R g V p) : P.domCongr rfl = P := rfl

theorem domCongr_trans {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) (P : PreLieCochain R g V p) :
    (P.domCongr h₁).domCongr h₂ = P.domCongr (h₁.trans h₂) := by
  subst h₁ h₂; rfl

end PreLieCochain

end Cochain

/-! ### 2. Block Unshuffles on `Equiv.Perm (Fin m)` -/

section Unshuffles

/-- A permutation `σ : Equiv.Perm (Fin (p + q))` is a `(p, q)`-unshuffle if it is strictly
increasing on the first `p` indices `Fin.castAdd q i` and on the last `q` indices
`Fin.natAdd p j`. -/
@[expose]
def IsUnshuffle2 (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  StrictMono (fun i : Fin p ↦ σ (Fin.castAdd q i)) ∧
    StrictMono (fun j : Fin q ↦ σ (Fin.natAdd p j))

/-- Definitional unfolding of `PreLie.IsUnshuffle2`. -/
theorem isUnshuffle2_def (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) :
    IsUnshuffle2 p q σ ↔
      StrictMono (fun i : Fin p ↦ σ (Fin.castAdd q i)) ∧
        StrictMono (fun j : Fin q ↦ σ (Fin.natAdd p j)) := Iff.rfl

theorem isUnshuffle2_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    IsUnshuffle2 p q σ ↔
      StrictMono (fun i : Fin p ↦ σ (Fin.castAdd q i)) ∧
        StrictMono (fun j : Fin q ↦ σ (Fin.natAdd p j)) := Iff.rfl

instance instDecidablePredIsUnshuffle2 (p q : ℕ) : DecidablePred (IsUnshuffle2 p q) :=
  fun σ ↦ inferInstanceAs (Decidable
    ((∀ i j : Fin p, i < j → σ (Fin.castAdd q i) < σ (Fin.castAdd q j)) ∧
      (∀ i j : Fin q, i < j → σ (Fin.natAdd p i) < σ (Fin.natAdd p j))))

/-- The finite set of all `(p, q)`-unshuffles in `Equiv.Perm (Fin (p + q))`. -/
@[expose]
def unshuffle2Finset (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter (IsUnshuffle2 p q)

@[simp, grind =]
theorem mem_unshuffle2Finset_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    σ ∈ unshuffle2Finset p q ↔ IsUnshuffle2 p q σ := by
  simp [unshuffle2Finset]

theorem one_mem_unshuffle2Finset (p q : ℕ) :
    (1 : Equiv.Perm (Fin (p + q))) ∈ unshuffle2Finset p q := by
  rw [mem_unshuffle2Finset_iff, isUnshuffle2_def]
  exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ Nat.add_lt_add_left h p⟩

private lemma strictMono_perm_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : StrictMono σ) :
    σ = 1 := by
  have heq : h.orderIsoOfSurjective σ σ.surjective = OrderIso.refl (Fin n) :=
    Subsingleton.elim _ _
  ext i
  exact congrArg (fun e : Fin n ≃o Fin n ↦ (e i).val) heq

@[simp]
theorem unshuffle2Finset_zero_left (q : ℕ) : unshuffle2Finset 0 q = {1} := by
  ext σ
  simp only [mem_unshuffle2Finset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, h₂⟩ ↦ strictMono_perm_eq_one fun i j hij ↦ ?_,
    fun h ↦ h ▸ (mem_unshuffle2Finset_iff.mp (one_mem_unshuffle2Finset 0 q))⟩
  have hi : i = Fin.natAdd (n := 0) (m := q) (Fin.cast (Nat.zero_add q) i) := by ext; simp
  have hj : j = Fin.natAdd (n := 0) (m := q) (Fin.cast (Nat.zero_add q) j) := by ext; simp
  rw [hi, hj]
  exact h₂ hij

@[simp]
theorem unshuffle2Finset_zero_right (p : ℕ) : unshuffle2Finset p 0 = {1} := by
  ext σ
  simp only [mem_unshuffle2Finset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h₁, _⟩ ↦ strictMono_perm_eq_one fun i j hij ↦ ?_,
    fun h ↦ h ▸ (mem_unshuffle2Finset_iff.mp (one_mem_unshuffle2Finset p 0))⟩
  have hi : i = Fin.castAdd 0 i := by ext; simp
  have hj : j = Fin.castAdd 0 j := by ext; simp
  rw [hi, hj]
  exact h₁ hij

/-- A permutation `σ : Equiv.Perm (Fin (a + b + c))` is an `(a, b, c)`-unshuffle if it is
strictly increasing on each of the three contiguous blocks of lengths `a`, `b`, and `c`. -/
@[expose]
def IsUnshuffle3 (a b c : ℕ) (σ : Equiv.Perm (Fin (a + b + c))) : Prop :=
  StrictMono (fun i : Fin a ↦ σ (Fin.castAdd c (Fin.castAdd b i))) ∧
    StrictMono (fun j : Fin b ↦ σ (Fin.castAdd c (Fin.natAdd a j))) ∧
    StrictMono (fun k : Fin c ↦ σ (Fin.natAdd (a + b) k))

/-- Definitional unfolding of `PreLie.IsUnshuffle3`. -/
theorem isUnshuffle3_def (a b c : ℕ) (σ : Equiv.Perm (Fin (a + b + c))) :
    IsUnshuffle3 a b c σ ↔
      StrictMono (fun i : Fin a ↦ σ (Fin.castAdd c (Fin.castAdd b i))) ∧
        StrictMono (fun j : Fin b ↦ σ (Fin.castAdd c (Fin.natAdd a j))) ∧
        StrictMono (fun k : Fin c ↦ σ (Fin.natAdd (a + b) k)) := Iff.rfl

theorem isUnshuffle3_iff {a b c : ℕ} {σ : Equiv.Perm (Fin (a + b + c))} :
    IsUnshuffle3 a b c σ ↔
      StrictMono (fun i : Fin a ↦ σ (Fin.castAdd c (Fin.castAdd b i))) ∧
        StrictMono (fun j : Fin b ↦ σ (Fin.castAdd c (Fin.natAdd a j))) ∧
        StrictMono (fun k : Fin c ↦ σ (Fin.natAdd (a + b) k)) := Iff.rfl

instance instDecidablePredIsUnshuffle3 (a b c : ℕ) : DecidablePred (IsUnshuffle3 a b c) :=
  fun σ ↦ inferInstanceAs (Decidable
    ((∀ i j : Fin a, i < j →
        σ (Fin.castAdd c (Fin.castAdd b i)) < σ (Fin.castAdd c (Fin.castAdd b j))) ∧
      (∀ i j : Fin b, i < j →
        σ (Fin.castAdd c (Fin.natAdd a i)) < σ (Fin.castAdd c (Fin.natAdd a j))) ∧
      (∀ i j : Fin c, i < j →
        σ (Fin.natAdd (a + b) i) < σ (Fin.natAdd (a + b) j))))

/-- The finite set of all `(a, b, c)`-unshuffles in `Equiv.Perm (Fin (a + b + c))`. -/
@[expose]
def unshuffle3Finset (a b c : ℕ) : Finset (Equiv.Perm (Fin (a + b + c))) :=
  Finset.univ.filter (IsUnshuffle3 a b c)

@[simp, grind =]
theorem mem_unshuffle3Finset_iff {a b c : ℕ} {σ : Equiv.Perm (Fin (a + b + c))} :
    σ ∈ unshuffle3Finset a b c ↔ IsUnshuffle3 a b c σ := by
  simp [unshuffle3Finset]

theorem one_mem_unshuffle3Finset (a b c : ℕ) :
    (1 : Equiv.Perm (Fin (a + b + c))) ∈ unshuffle3Finset a b c := by
  rw [mem_unshuffle3Finset_iff, isUnshuffle3_def]
  exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ Nat.add_lt_add_left h a,
    fun _ _ h ↦ Nat.add_lt_add_left h (a + b)⟩

@[simp]
theorem unshuffle3Finset_zero_zero (b : ℕ) : unshuffle3Finset 0 b 0 = {1} := by
  ext σ
  simp only [mem_unshuffle3Finset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, h₂, _⟩ ↦ strictMono_perm_eq_one fun i j hij ↦ ?_,
    fun h ↦ h ▸ (mem_unshuffle3Finset_iff.mp (one_mem_unshuffle3Finset 0 b 0))⟩
  let i' : Fin b := Fin.cast (by omega) i
  let j' : Fin b := Fin.cast (by omega) j
  have hi : i = Fin.castAdd 0 (Fin.natAdd (n := 0) (m := b) i') := by ext; simp [i']
  have hj : j = Fin.castAdd 0 (Fin.natAdd (n := 0) (m := b) j') := by ext; simp [j']
  rw [hi, hj]
  exact h₂ (show i' < j' from hij)

private def alternatingOfAdj {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} (f : (Fin n → M) →ₘₗ[R] N)
    (hadj : ∀ (w : Fin n → M) (k : ℕ) (hk : k + 1 < n),
      w ⟨k, by omega⟩ = w ⟨k + 1, hk⟩ → f w = 0) :
    M [⋀^Fin n]→ₗ[R] N where
  toMultilinearMap := f
  map_eq_zero_of_eq' v i j hv hij := by
    have hswap_adj : ∀ (w : Fin n → M) (k : ℕ) (hk : k + 1 < n),
        f (w ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) = -f w := by
      intro w k hk
      let a : Fin n := ⟨k, by omega⟩
      let b : Fin n := ⟨k + 1, hk⟩
      have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
      have h0 : f (Function.update (Function.update w a (w a + w b)) b (w a + w b)) = 0 :=
        hadj _ k hk (by simp [a, b, Function.update_self])
      rw [Function.update_comm hab, f.map_update_add, Function.update_comm hab.symm,
        Function.update_comm hab.symm, f.map_update_add, f.map_update_add] at h0
      have h1 : f (Function.update (Function.update w a (w a)) b (w a)) = 0 :=
        hadj _ k hk (by simp [a, b, Function.update_self])
      have h2 : f (Function.update (Function.update w a (w b)) b (w b)) = 0 :=
        hadj _ k hk (by simp [a, b, Function.update_self])
      rw [h1, h2, zero_add, add_zero] at h0
      have hw1 : Function.update (Function.update w a (w a)) b (w b) = w := by
        rw [Function.update_eq_self, Function.update_eq_self]
      have hw2 : Function.update (Function.update w a (w b)) b (w a) = w ∘ Equiv.swap a b := by
        ext x
        rcases eq_or_ne x a with rfl | hxa
        · simp [Function.update_of_ne hab, Equiv.swap_apply_left]
        · rcases eq_or_ne x b with rfl | hxb
          · simp [Equiv.swap_apply_right]
          · simp [Function.update_of_ne hxb, Function.update_of_ne hxa,
              Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rw [hw1, hw2, add_comm] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hlt_zero : ∀ (d : ℕ) (w : Fin n → M) (i j : Fin n),
        i < j → j.val - i.val - 1 = d → w i = w j → f w = 0 := by
      intro d
      induction d with
      | zero =>
        intro w i j hij hd hw
        have hij' : i.val < j.val := Fin.lt_def.mp hij
        have hk : i.val + 1 < n := by omega
        have hj : j = ⟨i.val + 1, hk⟩ := by ext; change j.val = i.val + 1; omega
        subst hj
        exact hadj w i.val hk hw
      | succ d ih =>
        intro w i j hij hd hw
        have hij' : i.val < j.val := Fin.lt_def.mp hij
        let k := j.val - 1
        have hk : k + 1 < n := by omega
        let a : Fin n := ⟨k, by omega⟩
        let b : Fin n := ⟨k + 1, hk⟩
        have hb : b = j := by ext; simp [b, k]; omega
        have hia : i ≠ a := by simp [a, k, Fin.ext_iff]; omega
        have hib : i ≠ b := hb ▸ hij.ne
        rw [hb] at hib
        have hwa : (w ∘ Equiv.swap a b) i = (w ∘ Equiv.swap a b) a := by
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hia hib,
            Equiv.swap_apply_left, hb, hw]
        have hzero := ih (w ∘ Equiv.swap a b) i a (by simp [Fin.lt_def, a, k]; omega)
          (by simp [a, k]; omega) hwa
        rw [hswap_adj w k hk, neg_eq_zero] at hzero
        exact hzero
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt_zero (j.val - i.val - 1) v i j hij rfl hv
    · exact (hij rfl).elim
    · exact hlt_zero (i.val - j.val - 1) v j i hji rfl hv.symm

private lemma strictMono_swap_adj_comp {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (k : ℕ) (hk : k + 1 < n)
    (hnot : ¬(⟨k, by omega⟩ ∈ Set.range f ∧ ⟨k + 1, hk⟩ ∈ Set.range f)) :
    StrictMono (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ ∘ f) := by
  intro x y hxy
  have hfxy : (f x).val < (f y).val := Fin.lt_def.mp (hf hxy)
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, hk⟩
  have ha_val : a.val = k := rfl
  have hb_val : b.val = k + 1 := rfl
  change (Equiv.swap a b (f x)).val < (Equiv.swap a b (f y)).val
  by_cases hxa : f x = a
  · have hyb : f y ≠ b := fun hyb ↦ hnot ⟨⟨x, hxa⟩, ⟨y, hyb⟩⟩
    have hxa_val : (f x).val = k := congrArg Fin.val hxa
    have hyb_val : (f y).val ≠ k + 1 := fun h ↦ hyb (Fin.ext h)
    rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) hyb]
    omega
  · by_cases hxb : f x = b
    · have hxb_val : (f x).val = k + 1 := congrArg Fin.val hxb
      have hya : f y ≠ a := fun h ↦ by have := congrArg Fin.val h; omega
      have hyb : f y ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
      rw [hxb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
      omega
    · by_cases hya : f y = a
      · have hya_val : (f y).val = k := congrArg Fin.val hya
        rw [hya, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        omega
      · by_cases hyb : f y = b
        · have hyb_val : (f y).val = k + 1 := congrArg Fin.val hyb
          have hxa_val : (f x).val ≠ k := fun h ↦ hxa (Fin.ext h)
          rw [hyb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact hfxy

end Unshuffles

/-! ### 3. Matsushima--Nijenhuis Circle Product and Graded Lie Bracket -/

section CircleAndBracket

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma update_comp_castAdd {m n : ℕ} {α : Type*} [DecidableEq (Fin (m + n))]
    (ys : Fin (m + n) → α) (i₀ : Fin m) (w' : α) :
    (fun i : Fin m ↦ Function.update ys (Fin.castAdd n i₀) w' (Fin.castAdd n i)) =
      Function.update (fun i ↦ ys (Fin.castAdd n i)) i₀ w' := by
  ext i; by_cases hi : i = i₀
  · subst hi; simp
  · rw [Function.update_of_ne hi, Function.update_of_ne]
    intro h; exact hi (Fin.ext (by simpa using congrArg Fin.val h))

private lemma update_comp_natAdd {m n : ℕ} {α : Type*} [DecidableEq (Fin (m + n))]
    (ys : Fin (m + n) → α) (j₀ : Fin n) (w' : α) :
    (fun j : Fin n ↦ Function.update ys (Fin.natAdd m j₀) w' (Fin.natAdd m j)) =
      Function.update (fun j ↦ ys (Fin.natAdd m j)) j₀ w' := by
  ext j; by_cases hj : j = j₀
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne]
    intro h; exact hj (Fin.ext (by simpa using congrArg Fin.val h))

private lemma sum_unshuffle_adj_vanish {n : ℕ} (s : Finset (Equiv.Perm (Fin n)))
    (base : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ g) (g →ₗ[R] g))
    (w : Fin n → g) (k : ℕ) (hk : k + 1 < n) (hw : w ⟨k, by omega⟩ = w ⟨k + 1, hk⟩)
    (sameBlock : Equiv.Perm (Fin n) → Prop)
    (hvanish : ∀ σ, sameBlock σ → base (w ∘ σ) = 0)
    (hsame : ∀ σ, sameBlock (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ * σ) ↔ sameBlock σ)
    (hmem : ∀ σ ∈ s, ¬sameBlock σ →
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ * σ ∈ s) :
    (∑ σ ∈ s, Equiv.Perm.sign σ • base.domDomCongr σ) w = 0 := by
  ext z
  simp only [sum_apply, smul_apply, MultilinearMap.domDomCongr_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.zero_apply]
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, hk⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  classical
  refine Finset.sum_involution (M := g)
    (fun σ _ ↦ if sameBlock σ then σ else τ * σ) ?_ ?_ ?_ ?_
  · intro σ _
    by_cases hpair : sameBlock σ
    · have hv : base (fun i ↦ w (σ i)) = 0 := hvanish σ hpair
      simp only [hpair, ↓reduceIte, hv, LinearMap.zero_apply, smul_zero, add_zero]
    · have hwτ : (fun i ↦ w ((τ * σ) i)) = fun i ↦ w (σ i) :=
        funext fun x ↦ Equiv.apply_swap_eq_self hw (σ x)
      simp only [hpair, ↓reduceIte, hwτ]
      dsimp only [τ]
      simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.neg_smul]
  · intro σ _ hne0
    by_cases hpair : sameBlock σ
    · have hv : base (fun i ↦ w (σ i)) = 0 := hvanish σ hpair
      rw [hv, LinearMap.zero_apply, smul_zero] at hne0
      exact (hne0 rfl).elim
    · simp only [hpair, ↓reduceIte] at *
      intro hfix
      have h1 : τ = 1 := mul_right_cancel (hfix.trans (one_mul σ).symm)
      exact hab.symm (by simpa [τ] using congrArg (· a) h1)
  · intro σ hσ
    by_cases hpair : sameBlock σ
    · simpa [hpair] using hσ
    · simp only [hpair, ↓reduceIte]
      exact hmem σ hσ hpair
  · intro σ _
    by_cases hpair : sameBlock σ
    · simp [hpair]
    · have hpair' : ¬sameBlock (τ * σ) := fun h ↦ hpair ((hsame σ).mp h)
      simp only [hpair, hpair', ↓reduceIte, ← mul_assoc]
      dsimp only [τ]
      simp [Equiv.swap_mul_self]

/-- First partial Matsushima--Nijenhuis composition `P ∘₁ Q`, inserting `Q` into the first
alternating argument of `P` (and vanishing when `p = 0`). -/
def mnCircle1 {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    PreLieCochain R g g (p + q) :=
  match p with
  | 0 => 0
  | p' + 1 =>
    let base : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1 + p') ↦ g) (g →ₗ[R] g) :=
      { toFun := fun ys ↦
          P.toAlt
            (Fin.cons (α := fun _ ↦ g)
              (Q.apply (fun i ↦ ys (Fin.castAdd p' (Fin.castAdd 1 i)))
                (ys (Fin.castAdd p' (Fin.natAdd q 0))))
              (fun k ↦ ys (Fin.natAdd (q + 1) k)))
        map_update_add' := fun ys idx u v ↦ by
          ext z
          by_cases h1 : idx.val < q
          · let i₀ : Fin q := ⟨idx.val, h1⟩
            have hidx : Fin.castAdd p' (Fin.castAdd 1 i₀) = idx := by ext; simp [i₀]
            rw [← hidx]
            have hupd : ∀ w',
                (fun i : Fin q ↦ Function.update ys (Fin.castAdd p' (Fin.castAdd 1 i₀)) w'
                  (Fin.castAdd p' (Fin.castAdd 1 i))) =
                Function.update (fun i ↦ ys (Fin.castAdd p' (Fin.castAdd 1 i))) i₀ w' := by
              intro w'; ext i; by_cases hi : i = i₀
              · subst hi; simp
              · rw [Function.update_of_ne hi, Function.update_of_ne]
                intro h; exact hi (Fin.ext (by simpa using congrArg Fin.val h))
            have hmid : ∀ w', Function.update ys (Fin.castAdd p' (Fin.castAdd 1 i₀)) w'
                (Fin.castAdd p' (Fin.natAdd q 0)) = ys (Fin.castAdd p' (Fin.natAdd q 0)) :=
              fun w' ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
            have htail : ∀ w' k, Function.update ys (Fin.castAdd p' (Fin.castAdd 1 i₀)) w'
                (Fin.natAdd (q + 1) k) = ys (Fin.natAdd (q + 1) k) :=
              fun w' k ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
            simp only [hupd, hmid, htail, Q.apply_update_add, ← PreLieCochain.apply_def,
              P.apply_cons_add, LinearMap.add_apply]
          · by_cases h2 : idx.val = q
            · have hidx : Fin.castAdd p' (Fin.natAdd q 0) = idx := by ext; simp [h2]
              rw [← hidx]
              have hhead : ∀ w' i, Function.update ys (Fin.castAdd p' (Fin.natAdd q 0)) w'
                  (Fin.castAdd p' (Fin.castAdd 1 i)) = ys (Fin.castAdd p' (Fin.castAdd 1 i)) :=
                fun w' i ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              have htail : ∀ w' k, Function.update ys (Fin.castAdd p' (Fin.natAdd q 0)) w'
                  (Fin.natAdd (q + 1) k) = ys (Fin.natAdd (q + 1) k) :=
                fun w' k ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              simp only [hhead, htail, Function.update_self, Q.apply_add_right,
                ← PreLieCochain.apply_def, P.apply_cons_add, LinearMap.add_apply]
            · let r₀ : Fin p' := ⟨idx.val - (q + 1), by omega⟩
              have hidx : Fin.natAdd (q + 1) r₀ = idx := by ext; simp [r₀]; omega
              rw [← hidx]
              have hhead : ∀ w' i, Function.update ys (Fin.natAdd (q + 1) r₀) w'
                  (Fin.castAdd p' (Fin.castAdd 1 i)) = ys (Fin.castAdd p' (Fin.castAdd 1 i)) :=
                fun w' i ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              have hmid : ∀ w', Function.update ys (Fin.natAdd (q + 1) r₀) w'
                  (Fin.castAdd p' (Fin.natAdd q 0)) = ys (Fin.castAdd p' (Fin.natAdd q 0)) :=
                fun w' ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              have hcons : ∀ w', Fin.cons (α := fun _ ↦ g)
                  (Q.apply (fun i ↦ ys (Fin.castAdd p' (Fin.castAdd 1 i)))
                    (ys (Fin.castAdd p' (Fin.natAdd q 0))))
                  (fun k : Fin p' ↦ Function.update ys (Fin.natAdd (q + 1) r₀) w'
                    (Fin.natAdd (q + 1) k)) =
                  Function.update
                    (Fin.cons (α := fun _ ↦ g)
                      (Q.apply (fun i ↦ ys (Fin.castAdd p' (Fin.castAdd 1 i)))
                        (ys (Fin.castAdd p' (Fin.natAdd q 0))))
                      (fun k ↦ ys (Fin.natAdd (q + 1) k)))
                    r₀.succ w' := by
                intro w'; rw [update_comp_natAdd]; ext m
                refine Fin.cases ?_ (fun k ↦ ?_) m
                · simp [Function.update_of_ne, Fin.ext_iff]
                · by_cases hk : k = r₀
                  · subst hk; simp
                  · rw [Fin.cons_succ, Function.update_of_ne ((Fin.succ_injective _).ne hk),
                      Function.update_of_ne hk, Fin.cons_succ]
              simp only [hhead, hmid, hcons, P.toAlt.map_update_add, LinearMap.add_apply]
        map_update_smul' := fun ys idx c u ↦ by
          ext z
          by_cases h1 : idx.val < q
          · let i₀ : Fin q := ⟨idx.val, h1⟩
            have hidx : Fin.castAdd p' (Fin.castAdd 1 i₀) = idx := by ext; simp [i₀]
            rw [← hidx]
            have hupd : ∀ w',
                (fun i : Fin q ↦ Function.update ys (Fin.castAdd p' (Fin.castAdd 1 i₀)) w'
                  (Fin.castAdd p' (Fin.castAdd 1 i))) =
                Function.update (fun i ↦ ys (Fin.castAdd p' (Fin.castAdd 1 i))) i₀ w' := by
              intro w'; ext i; by_cases hi : i = i₀
              · subst hi; simp
              · rw [Function.update_of_ne hi, Function.update_of_ne]
                intro h; exact hi (Fin.ext (by simpa using congrArg Fin.val h))
            have hmid : ∀ w', Function.update ys (Fin.castAdd p' (Fin.castAdd 1 i₀)) w'
                (Fin.castAdd p' (Fin.natAdd q 0)) = ys (Fin.castAdd p' (Fin.natAdd q 0)) :=
              fun w' ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
            have htail : ∀ w' k, Function.update ys (Fin.castAdd p' (Fin.castAdd 1 i₀)) w'
                (Fin.natAdd (q + 1) k) = ys (Fin.natAdd (q + 1) k) :=
              fun w' k ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
            simp only [hupd, hmid, htail, Q.apply_update_smul, ← PreLieCochain.apply_def,
              P.apply_cons_smul, LinearMap.smul_apply, RingHom.id_apply]
          · by_cases h2 : idx.val = q
            · have hidx : Fin.castAdd p' (Fin.natAdd q 0) = idx := by ext; simp [h2]
              rw [← hidx]
              have hhead : ∀ w' i, Function.update ys (Fin.castAdd p' (Fin.natAdd q 0)) w'
                  (Fin.castAdd p' (Fin.castAdd 1 i)) = ys (Fin.castAdd p' (Fin.castAdd 1 i)) :=
                fun w' i ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              have htail : ∀ w' k, Function.update ys (Fin.castAdd p' (Fin.natAdd q 0)) w'
                  (Fin.natAdd (q + 1) k) = ys (Fin.natAdd (q + 1) k) :=
                fun w' k ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              simp only [hhead, htail, Function.update_self, Q.apply_smul_right,
                ← PreLieCochain.apply_def, P.apply_cons_smul, LinearMap.smul_apply,
                RingHom.id_apply]
            · let r₀ : Fin p' := ⟨idx.val - (q + 1), by omega⟩
              have hidx : Fin.natAdd (q + 1) r₀ = idx := by ext; simp [r₀]; omega
              rw [← hidx]
              have hhead : ∀ w' i, Function.update ys (Fin.natAdd (q + 1) r₀) w'
                  (Fin.castAdd p' (Fin.castAdd 1 i)) = ys (Fin.castAdd p' (Fin.castAdd 1 i)) :=
                fun w' i ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              have hmid : ∀ w', Function.update ys (Fin.natAdd (q + 1) r₀) w'
                  (Fin.castAdd p' (Fin.natAdd q 0)) = ys (Fin.castAdd p' (Fin.natAdd q 0)) :=
                fun w' ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
              have hcons : ∀ w', Fin.cons (α := fun _ ↦ g)
                  (Q.apply (fun i ↦ ys (Fin.castAdd p' (Fin.castAdd 1 i)))
                    (ys (Fin.castAdd p' (Fin.natAdd q 0))))
                  (fun k : Fin p' ↦ Function.update ys (Fin.natAdd (q + 1) r₀) w'
                    (Fin.natAdd (q + 1) k)) =
                  Function.update
                    (Fin.cons (α := fun _ ↦ g)
                      (Q.apply (fun i ↦ ys (Fin.castAdd p' (Fin.castAdd 1 i)))
                        (ys (Fin.castAdd p' (Fin.natAdd q 0))))
                      (fun k ↦ ys (Fin.natAdd (q + 1) k)))
                    r₀.succ w' := by
                intro w'; rw [update_comp_natAdd]; ext m
                refine Fin.cases ?_ (fun k ↦ ?_) m
                · simp [Function.update_of_ne, Fin.ext_iff]
                · by_cases hk : k = r₀
                  · subst hk; simp
                  · rw [Fin.cons_succ, Function.update_of_ne ((Fin.succ_injective _).ne hk),
                      Function.update_of_ne hk, Fin.cons_succ]
              simp only [hhead, hmid, hcons, P.toAlt.map_update_smul, LinearMap.smul_apply,
                RingHom.id_apply] }
    (⟨alternatingOfAdj
      (∑ σ ∈ unshuffle3Finset q 1 p', Equiv.Perm.sign σ • base.domDomCongr σ)
      (fun w k hk hw ↦ by
        let a : Fin (q + 1 + p') := ⟨k, by omega⟩
        let b : Fin (q + 1 + p') := ⟨k + 1, by omega⟩
        have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
        let τ : Equiv.Perm (Fin (q + 1 + p')) := Equiv.swap a b
        let sameBlock : Equiv.Perm (Fin (q + 1 + p')) → Prop := fun σ ↦
          (a ∈ Set.range (fun i : Fin q ↦ σ (Fin.castAdd p' (Fin.castAdd 1 i))) ∧
            b ∈ Set.range (fun i : Fin q ↦ σ (Fin.castAdd p' (Fin.castAdd 1 i)))) ∨
          (a ∈ Set.range (fun r : Fin p' ↦ σ (Fin.natAdd (q + 1) r)) ∧
            b ∈ Set.range (fun r : Fin p' ↦ σ (Fin.natAdd (q + 1) r)))
        refine sum_unshuffle_adj_vanish (unshuffle3Finset q 1 p') base w k hk hw sameBlock ?_ ?_ ?_
        · intro σ hpair
          ext z; simp only [MultilinearMap.coe_mk, Function.comp_apply, LinearMap.zero_apply, base]
          rcases hpair with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
          · dsimp only at hi₁ hi₂
            have hne : i₁ ≠ i₂ := fun h ↦ hab (hi₁.symm.trans (h ▸ hi₂))
            have heq : w (σ (Fin.castAdd p' (Fin.castAdd 1 i₁))) =
                w (σ (Fin.castAdd p' (Fin.castAdd 1 i₂))) := by rw [hi₁, hi₂]; exact hw
            rw [Q.map_eq_zero_of_eq _ heq hne,
              P.toAlt.map_coord_zero (0 : Fin (p' + 1)) rfl, LinearMap.zero_apply]
          · dsimp only at hr₁ hr₂
            have hne : r₁.succ ≠ r₂.succ :=
              (Fin.succ_injective _).ne (fun h ↦ hab (hr₁.symm.trans (h ▸ hr₂)))
            have heq : Fin.cons (α := fun _ ↦ g)
                (Q.apply (fun i ↦ w (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
                  (w (σ (Fin.castAdd p' (Fin.natAdd q 0)))))
                (fun r ↦ w (σ (Fin.natAdd (q + 1) r))) r₁.succ =
                Fin.cons (α := fun _ ↦ g)
                (Q.apply (fun i ↦ w (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
                  (w (σ (Fin.castAdd p' (Fin.natAdd q 0)))))
                (fun r ↦ w (σ (Fin.natAdd (q + 1) r))) r₂.succ := by
              rw [Fin.cons_succ, Fin.cons_succ, hr₁, hr₂]; exact hw
            rw [P.toAlt.map_eq_zero_of_eq _ heq hne, LinearMap.zero_apply]
        · intro σ
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
            · dsimp only at hi₁ hi₂ ⊢
              have h1 : σ (Fin.castAdd p' (Fin.castAdd 1 i₁)) = b := by
                have := congrArg τ hi₁
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                  Equiv.swap_apply_left] at this
                exact this
              have h2 : σ (Fin.castAdd p' (Fin.castAdd 1 i₂)) = a := by
                have := congrArg τ hi₂
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                  Equiv.swap_apply_right] at this
                exact this
              exact Or.inl ⟨⟨i₂, h2⟩, ⟨i₁, h1⟩⟩
            · dsimp only at hr₁ hr₂ ⊢
              have h1 : σ (Fin.natAdd (q + 1) r₁) = b := by
                have := congrArg τ hr₁
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                  Equiv.swap_apply_left] at this
                exact this
              have h2 : σ (Fin.natAdd (q + 1) r₂) = a := by
                have := congrArg τ hr₂
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                  Equiv.swap_apply_right] at this
                exact this
              exact Or.inr ⟨⟨r₂, h2⟩, ⟨r₁, h1⟩⟩
          · rcases h with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
            · dsimp only at hi₁ hi₂
              have h2 : (τ * σ) (Fin.castAdd p' (Fin.castAdd 1 i₂)) = a := by
                rw [Equiv.Perm.mul_apply, hi₂]; exact Equiv.swap_apply_right a b
              have h1 : (τ * σ) (Fin.castAdd p' (Fin.castAdd 1 i₁)) = b := by
                rw [Equiv.Perm.mul_apply, hi₁]; exact Equiv.swap_apply_left a b
              exact Or.inl ⟨⟨i₂, h2⟩, ⟨i₁, h1⟩⟩
            · dsimp only at hr₁ hr₂
              have h2 : (τ * σ) (Fin.natAdd (q + 1) r₂) = a := by
                rw [Equiv.Perm.mul_apply, hr₂]; exact Equiv.swap_apply_right a b
              have h1 : (τ * σ) (Fin.natAdd (q + 1) r₁) = b := by
                rw [Equiv.Perm.mul_apply, hr₁]; exact Equiv.swap_apply_left a b
              exact Or.inr ⟨⟨r₂, h2⟩, ⟨r₁, h1⟩⟩
        · intro σ hσ hpair
          rw [mem_unshuffle3Finset_iff, isUnshuffle3_def] at hσ ⊢
          rcases hσ with ⟨h₁, _, h₃⟩
          refine ⟨strictMono_swap_adj_comp h₁ k hk (fun h ↦ hpair (Or.inl h)),
            fun i j hij ↦ by have := Fin.lt_def.mp hij; omega,
            strictMono_swap_adj_comp h₃ k hk (fun h ↦ hpair (Or.inr h))⟩)⟩ :
      PreLieCochain R g g (q + 1 + p')).domCongr (by omega)

@[simp]
theorem mnCircle1_zero_left {q : ℕ} (P : PreLieCochain R g g 0) (Q : PreLieCochain R g g q) :
    mnCircle1 P Q = 0 := by
  unfold mnCircle1; rfl

theorem mnCircle1_succ_apply {p' q : ℕ} (P : PreLieCochain R g g (p' + 1))
    (Q : PreLieCochain R g g q) (xs : Fin (p' + 1 + q) → g) (z : g) :
    (mnCircle1 P Q).apply xs z =
      let xs' := xs ∘ finCongr (by omega : q + 1 + p' = p' + 1 + q)
      ∑ σ ∈ unshuffle3Finset q 1 p',
        Equiv.Perm.sign σ •
          P.apply
            (Fin.cons (α := fun _ ↦ g)
              (Q.apply (fun i ↦ xs' (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
                (xs' (σ (Fin.castAdd p' (Fin.natAdd q 0)))))
              (fun k ↦ xs' (σ (Fin.natAdd (q + 1) k))))
            z := by
  unfold mnCircle1
  simp only [PreLieCochain.domCongr_apply, PreLieCochain.apply_mk]
  simp only [alternatingOfAdj, AlternatingMap.coe_mk, MultilinearMap.coe_mk, sum_apply,
    smul_apply, MultilinearMap.domDomCongr_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    PreLieCochain.apply_def]

/-- Second partial Matsushima--Nijenhuis composition `P ∘₂ Q`, inserting `Q` into the last
(non-alternating) argument of `P`. -/
def mnCircle2 {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    PreLieCochain R g g (p + q) :=
  let base : MultilinearMap (RingHom.id R) (fun _ : Fin (p + q) ↦ g) (g →ₗ[R] g) :=
    { toFun := fun ys ↦
        P.toAlt (fun i ↦ ys (Fin.castAdd q i)) ∘ₗ Q.toAlt (fun j ↦ ys (Fin.natAdd p j))
      map_update_add' := fun ys idx u v ↦ by
        ext z
        by_cases h1 : idx.val < p
        · let i₀ : Fin p := ⟨idx.val, h1⟩
          have hidx : Fin.castAdd q i₀ = idx := by ext; simp [i₀]
          rw [← hidx]
          have hright : ∀ w' j, Function.update ys (Fin.castAdd q i₀) w' (Fin.natAdd p j) =
              ys (Fin.natAdd p j) :=
            fun w' j ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
          rw [update_comp_castAdd, update_comp_castAdd, update_comp_castAdd]
          simp only [hright, P.toAlt.map_update_add, LinearMap.add_apply, LinearMap.comp_apply]
        · let j₀ : Fin q := ⟨idx.val - p, by omega⟩
          have hidx : Fin.natAdd p j₀ = idx := by ext; simp [j₀]; omega
          rw [← hidx]
          have hleft : ∀ w' i, Function.update ys (Fin.natAdd p j₀) w' (Fin.castAdd q i) =
              ys (Fin.castAdd q i) :=
            fun w' i ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
          rw [update_comp_natAdd, update_comp_natAdd, update_comp_natAdd]
          simp only [hleft, Q.toAlt.map_update_add, LinearMap.add_apply, LinearMap.comp_apply,
            (P.toAlt _).map_add]
      map_update_smul' := fun ys idx c u ↦ by
        ext z
        by_cases h1 : idx.val < p
        · let i₀ : Fin p := ⟨idx.val, h1⟩
          have hidx : Fin.castAdd q i₀ = idx := by ext; simp [i₀]
          rw [← hidx]
          have hright : ∀ w' j, Function.update ys (Fin.castAdd q i₀) w' (Fin.natAdd p j) =
              ys (Fin.natAdd p j) :=
            fun w' j ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
          rw [update_comp_castAdd, update_comp_castAdd]
          simp only [hright, P.toAlt.map_update_smul, LinearMap.smul_apply, LinearMap.comp_apply,
            RingHom.id_apply]
        · let j₀ : Fin q := ⟨idx.val - p, by omega⟩
          have hidx : Fin.natAdd p j₀ = idx := by ext; simp [j₀]; omega
          rw [← hidx]
          have hleft : ∀ w' i, Function.update ys (Fin.natAdd p j₀) w' (Fin.castAdd q i) =
              ys (Fin.castAdd q i) :=
            fun w' i ↦ by apply Function.update_of_ne; simp [Fin.ext_iff]; omega
          rw [update_comp_natAdd, update_comp_natAdd]
          simp only [hleft, Q.toAlt.map_update_smul, LinearMap.smul_apply, LinearMap.comp_apply,
            (P.toAlt _).map_smul, RingHom.id_apply] }
  ⟨alternatingOfAdj
    (∑ σ ∈ unshuffle2Finset p q, Equiv.Perm.sign σ • base.domDomCongr σ)
    (fun w k hk hw ↦ by
      let a : Fin (p + q) := ⟨k, by omega⟩
      let b : Fin (p + q) := ⟨k + 1, hk⟩
      have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
      let τ : Equiv.Perm (Fin (p + q)) := Equiv.swap a b
      let sameBlock : Equiv.Perm (Fin (p + q)) → Prop := fun σ ↦
        (a ∈ Set.range (fun i : Fin p ↦ σ (Fin.castAdd q i)) ∧
          b ∈ Set.range (fun i : Fin p ↦ σ (Fin.castAdd q i))) ∨
        (a ∈ Set.range (fun j : Fin q ↦ σ (Fin.natAdd p j)) ∧
          b ∈ Set.range (fun j : Fin q ↦ σ (Fin.natAdd p j)))
      refine sum_unshuffle_adj_vanish (unshuffle2Finset p q) base w k hk hw sameBlock ?_ ?_ ?_
      · intro σ hpair
        ext z
        simp only [MultilinearMap.coe_mk, Function.comp_apply, LinearMap.comp_apply,
          LinearMap.zero_apply, base]
        rcases hpair with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
        · dsimp only at hi₁ hi₂
          have hne : i₁ ≠ i₂ := fun h ↦ hab (hi₁.symm.trans (h ▸ hi₂))
          have heq : w (σ (Fin.castAdd q i₁)) = w (σ (Fin.castAdd q i₂)) := by
            rw [hi₁, hi₂]; exact hw
          rw [P.toAlt.map_eq_zero_of_eq _ heq hne, LinearMap.zero_apply]
        · dsimp only at hj₁ hj₂
          have hne : j₁ ≠ j₂ := fun h ↦ hab (hj₁.symm.trans (h ▸ hj₂))
          have heq : w (σ (Fin.natAdd p j₁)) = w (σ (Fin.natAdd p j₂)) := by rw [hj₁, hj₂]; exact hw
          rw [Q.toAlt.map_eq_zero_of_eq _ heq hne, LinearMap.zero_apply, (P.toAlt _).map_zero]
      · intro σ
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
          · dsimp only at hi₁ hi₂ ⊢
            have h1 : σ (Fin.castAdd q i₁) = b := by
              have := congrArg τ hi₁
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                Equiv.swap_apply_left] at this
              exact this
            have h2 : σ (Fin.castAdd q i₂) = a := by
              have := congrArg τ hi₂
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                Equiv.swap_apply_right] at this
              exact this
            exact Or.inl ⟨⟨i₂, h2⟩, ⟨i₁, h1⟩⟩
          · dsimp only at hj₁ hj₂ ⊢
            have h1 : σ (Fin.natAdd p j₁) = b := by
              have := congrArg τ hj₁
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                Equiv.swap_apply_left] at this
              exact this
            have h2 : σ (Fin.natAdd p j₂) = a := by
              have := congrArg τ hj₂
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                Equiv.swap_apply_right] at this
              exact this
            exact Or.inr ⟨⟨j₂, h2⟩, ⟨j₁, h1⟩⟩
        · rcases h with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
          · dsimp only at hi₁ hi₂
            have h2 : (τ * σ) (Fin.castAdd q i₂) = a := by
              rw [Equiv.Perm.mul_apply, hi₂]; exact Equiv.swap_apply_right a b
            have h1 : (τ * σ) (Fin.castAdd q i₁) = b := by
              rw [Equiv.Perm.mul_apply, hi₁]; exact Equiv.swap_apply_left a b
            exact Or.inl ⟨⟨i₂, h2⟩, ⟨i₁, h1⟩⟩
          · dsimp only at hj₁ hj₂
            have h2 : (τ * σ) (Fin.natAdd p j₂) = a := by
              rw [Equiv.Perm.mul_apply, hj₂]; exact Equiv.swap_apply_right a b
            have h1 : (τ * σ) (Fin.natAdd p j₁) = b := by
              rw [Equiv.Perm.mul_apply, hj₁]; exact Equiv.swap_apply_left a b
            exact Or.inr ⟨⟨j₂, h2⟩, ⟨j₁, h1⟩⟩
      · intro σ hσ hpair
        rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ ⊢
        rcases hσ with ⟨h₁, h₂⟩
        exact ⟨strictMono_swap_adj_comp h₁ k hk (fun h ↦ hpair (Or.inl h)),
          strictMono_swap_adj_comp h₂ k hk (fun h ↦ hpair (Or.inr h))⟩)⟩

theorem mnCircle2_apply {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q)
    (xs : Fin (p + q) → g) (z : g) :
    (mnCircle2 P Q).apply xs z =
      ∑ σ ∈ unshuffle2Finset p q,
        Equiv.Perm.sign σ •
          P.apply (fun i ↦ xs (σ (Fin.castAdd q i)))
            (Q.apply (fun j ↦ xs (σ (Fin.natAdd p j))) z) := by
  unfold mnCircle2
  simp only [alternatingOfAdj, AlternatingMap.coe_mk,
    MultilinearMap.coe_mk, sum_apply, smul_apply, MultilinearMap.domDomCongr_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, PreLieCochain.apply_def]

/-- The Matsushima--Nijenhuis graded circle product
`P ∘ Q = P ∘₁ Q + (-1)^(p * q) • (P ∘₂ Q) : PreLieCochain R g g (p + q)`. -/
@[expose]
def mnCircle {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    PreLieCochain R g g (p + q) :=
  mnCircle1 P Q + (-1 : ℤ) ^ (p * q) • mnCircle2 P Q

/-- Definitional unfolding of `PreLie.mnCircle`. -/
theorem mnCircle_def {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnCircle P Q = mnCircle1 P Q + (-1 : ℤ) ^ (p * q) • mnCircle2 P Q := rfl

theorem mnCircle_apply {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q)
    (xs : Fin (p + q) → g) (z : g) :
    (mnCircle P Q).apply xs z =
      (mnCircle1 P Q).apply xs z + (-1 : ℤ) ^ (p * q) • (mnCircle2 P Q).apply xs z := rfl

/-- The Matsushima--Nijenhuis graded commutator bracket
`[P, Q] = P ∘ Q - (-1)^(p * q) • (Q ∘ P)` in `PreLieCochain R g g (p + q)`. -/
@[expose]
def mnBracket {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    PreLieCochain R g g (p + q) :=
  mnCircle P Q - (-1 : ℤ) ^ (p * q) • (mnCircle Q P).domCongr (Nat.add_comm q p)

/-- Definitional unfolding of `PreLie.mnBracket`. -/
theorem mnBracket_def {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnBracket P Q =
      mnCircle P Q - (-1 : ℤ) ^ (p * q) • (mnCircle Q P).domCongr (Nat.add_comm q p) := rfl

theorem mnBracket_apply {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q)
    (xs : Fin (p + q) → g) (z : g) :
    (mnBracket P Q).apply xs z =
      (mnCircle P Q).apply xs z -
        (-1 : ℤ) ^ (p * q) • ((mnCircle Q P).domCongr (Nat.add_comm q p)).apply xs z := rfl

@[simp]
theorem mnCircle1_zero_right {p q : ℕ} (P : PreLieCochain R g g p) :
    mnCircle1 P (0 : PreLieCochain R g g q) = 0 := by
  cases p with
  | zero => exact mnCircle1_zero_left P 0
  | succ p' =>
    ext xs z
    simp only [mnCircle1_succ_apply, PreLieCochain.zero_apply]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [P.map_coord_zero (0 : Fin (p' + 1)) (Fin.cons_zero _ _) z, smul_zero]

@[simp]
theorem mnCircle2_zero_left {p q : ℕ} (Q : PreLieCochain R g g q) :
    mnCircle2 (0 : PreLieCochain R g g p) Q = 0 := by
  ext xs z; simp [mnCircle2_apply]

@[simp]
theorem mnCircle2_zero_right {p q : ℕ} (P : PreLieCochain R g g p) :
    mnCircle2 P (0 : PreLieCochain R g g q) = 0 := by
  ext xs z; simp [mnCircle2_apply]

@[simp]
theorem mnCircle_zero_left {p q : ℕ} (Q : PreLieCochain R g g q) :
    mnCircle (0 : PreLieCochain R g g p) Q = 0 := by
  cases p with
  | zero => simp [mnCircle_def]
  | succ p' =>
    ext xs z
    simp [mnCircle_apply, mnCircle1_succ_apply]

@[simp]
theorem mnCircle_zero_right {p q : ℕ} (P : PreLieCochain R g g p) :
    mnCircle P (0 : PreLieCochain R g g q) = 0 := by
  simp [mnCircle_def]

theorem mnCircle_add_left {p q : ℕ} (P₁ P₂ : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnCircle (P₁ + P₂) Q = mnCircle P₁ Q + mnCircle P₂ Q := by
  ext xs z
  cases p with
  | zero =>
    simp only [mnCircle_apply, mnCircle1_zero_left, PreLieCochain.zero_apply, zero_add,
      mnCircle2_apply, PreLieCochain.add_apply, smul_add, Finset.sum_add_distrib]
  | succ p' =>
    simp only [mnCircle_apply, mnCircle1_succ_apply, mnCircle2_apply, PreLieCochain.add_apply,
      smul_add, Finset.sum_add_distrib]
    abel

theorem mnCircle_add_right {p q : ℕ} (P : PreLieCochain R g g p) (Q₁ Q₂ : PreLieCochain R g g q) :
    mnCircle P (Q₁ + Q₂) = mnCircle P Q₁ + mnCircle P Q₂ := by
  ext xs z
  cases p with
  | zero =>
    simp only [mnCircle_apply, mnCircle1_zero_left, PreLieCochain.zero_apply, zero_add,
      mnCircle2_apply, PreLieCochain.add_apply, PreLieCochain.apply_add_right, smul_add,
      Finset.sum_add_distrib]
  | succ p' =>
    simp only [mnCircle_apply, mnCircle1_succ_apply, mnCircle2_apply, PreLieCochain.add_apply,
      P.apply_cons_add, PreLieCochain.apply_add_right, smul_add, Finset.sum_add_distrib]
    abel

theorem mnCircle_smul_left {p q : ℕ} (c : R) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle (c • P) Q = c • mnCircle P Q := by
  ext xs z
  cases p with
  | zero =>
    simp only [mnCircle_apply, mnCircle1_zero_left, PreLieCochain.zero_apply, zero_add,
      PreLieCochain.smul_apply, mnCircle2_apply, smul_comm _ c, Finset.smul_sum]
  | succ p' =>
    simp only [mnCircle_apply, mnCircle1_succ_apply, mnCircle2_apply, PreLieCochain.smul_apply,
      smul_comm _ c, Finset.smul_sum, smul_add]

theorem mnCircle_smul_right {p q : ℕ} (c : R) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle P (c • Q) = c • mnCircle P Q := by
  ext xs z
  cases p with
  | zero =>
    simp only [mnCircle_apply, mnCircle1_zero_left, PreLieCochain.zero_apply, zero_add,
      PreLieCochain.smul_apply, PreLieCochain.apply_smul_right, mnCircle2_apply, smul_comm _ c,
      Finset.smul_sum]
  | succ p' =>
    simp only [mnCircle_apply, mnCircle1_succ_apply, mnCircle2_apply, PreLieCochain.smul_apply,
      P.apply_cons_smul, PreLieCochain.apply_smul_right, smul_comm _ c, Finset.smul_sum, smul_add]

end CircleAndBracket

end PreLie
