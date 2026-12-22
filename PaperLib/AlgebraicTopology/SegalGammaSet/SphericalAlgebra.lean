module

public import PaperLib.AlgebraicTopology.SegalGammaSet.DayConvolution
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.Ring.PUnit
import Mathlib.Data.ZMod.Basic

/-!
# Spherical Monoid Algebras, Hopf Coproducts, and Odd Frobenius Endomorphisms

This module develops spherical monoid $\mathbb{S}$-algebras $\mathbb{S}[M]$ and
$\mathbb{S}[\pm 1][M]$ for monoids with zero $M$, their adjunction with the level-$1$ monoid
functor $A \mapsto A(1_+)$, their compatibility with Lydakis--Day and relative tensor products,
the canonical Hopf coproduct and pointwise convolution algebra structure on
$\mathrm{Hom}_{\mathbb{S}[\pm 1]}(\mathbb{S}[\pm 1][M], A)$ (together with sharpness
counterexamples), and odd Frobenius endomorphisms.

## Main declarations

- `SegalGammaSet.SphericalElem`, `SegalGammaSet.sphericalSAlgebra`,
  `SegalGammaSet.isCommSAlgebra_sphericalSAlgebra`, `SegalGammaSet.sphericalObj1Equiv`,
  `SegalGammaSet.sphericalMap`, `SegalGammaSet.sphericalHomEquiv`,
  `SegalGammaSet.sphericalDayTensorIso`: spherical monoid $\mathbb{S}$-algebras $\mathbb{S}[M]$,
  their level-$1$ identification, left-adjoint universal property, and Lydakis--Day tensor
  compatibility $\mathbb{S}[M] \otimes_{\mathrm{Day}} \mathbb{S}[N] \cong \mathbb{S}[M \wedge
  N]$.
- `SegalGammaSet.spmBaseOver`, `SegalGammaSet.spmBaseOverInitialHom`,
  `SegalGammaSet.spmSphericalSAlgebra`, `SegalGammaSet.spmSphericalOver`,
  `SegalGammaSet.spmSphericalMap`, `SegalGammaSet.spmSphericalHomEquiv`,
  `SegalGammaSet.spmSphericalEmHomEquiv`, `SegalGammaSet.spmSphericalTensorIso`: initial base
  object $\mathbb{S}[\pm 1]$, spherical $\mathbb{S}[\pm 1]$-algebras $\mathbb{S}[\pm 1][M]$,
  universal property, Eilenberg--MacLane specialization, and relative tensor compatibility
  $\mathbb{S}[\pm 1][M] \otimes_{\mathbb{S}[\pm 1]} \mathbb{S}[\pm 1][N] \cong
  \mathbb{S}[\pm 1][M \wedge N]$.
- `SegalGammaSet.spmSphericalCoproduct`, `SegalGammaSet.spmPointConvMul`,
  `SegalGammaSet.spmPointConvOne`, `SegalGammaSet.spmPointConvInv`,
  `SegalGammaSet.spmPointConvCommSemigroup`, `SegalGammaSet.spmPointConvCommMonoid`,
  `SegalGammaSet.spmPointConvCommGroup`, `SegalGammaSet.not_exists_twoSided_id_zmodTwoProd`,
  `SegalGammaSet.not_exists_twoSided_id_punit`: diagonal Hopf coproduct, pointwise convolution
  commutative semigroup/monoid/group structures on morphism sets, and sharpness counterexamples.
- `SegalGammaSet.spmSphericalFrobenius`, `SegalGammaSet.spmSphericalFrobenius_one`,
  `SegalGammaSet.spmSphericalFrobenius_mul`,
  `SegalGammaSet.not_exists_sq_spmSAlgebraU_endomorphism`: odd Frobenius endomorphisms $x \mapsto
  x^n$ and even-exponent obstruction witness.

## References

* Alain Connes, Caterina Consani, *The Absolute Twistor Line and the Geometry of
  $\overline{\text{Spec}\, \mathbf Z}$*, arXiv:2609.00299 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open CategoryTheory

namespace SegalGammaSet

universe u

section SphericalMonoidAlgebra

/-- Elements of the spherical monoid $\mathbb{S}$-algebra $\mathbb{S}[M](k_+) = M \wedge k_+$,
realized on `Option ({m : M // m ≠ 0} × Fin k)` with `none` as the basepoint. -/
def SphericalElem (M : Type u) [Zero M] (k : ℕ) : Type u :=
  Option ({m : M // m ≠ 0} × Fin k)

namespace SphericalElem

/-- Distinguished basepoint $0 \in \mathbb{S}[M](k_+)$. -/
def zero (M : Type u) [Zero M] (k : ℕ) : SphericalElem M k := none

variable {M N : Type u} [Zero M] [Zero N]

/-- Smash constructor $m \wedge i \in \mathbb{S}[M](k_+)$, collapsing $m = 0$ or $i = 0$ to
`SphericalElem.zero`. -/
noncomputable def mk {k : ℕ} (m : M) (i : Fin (k + 1)) : SphericalElem M k := by
  classical
  exact Fin.cases (zero M k) (fun j ↦ if hm : m = 0 then zero M k else some (⟨m, hm⟩, j)) i

@[simp, grind =] lemma mk_zero_left {k : ℕ} (i : Fin (k + 1)) : mk (0 : M) i = zero M k := by
  classical refine Fin.cases rfl (fun j ↦ ?_) i; dsimp only [mk]; simp

@[simp, grind =] lemma mk_zero_right {k : ℕ} (m : M) : mk m (0 : Fin (k + 1)) = zero M k := rfl

/-- Evaluation of `SphericalElem.mk` on a nonzero scalar and successor index. -/
lemma mk_of_ne_zero {k : ℕ} {m : M} (hm : m ≠ 0) (j : Fin k) :
    mk m j.succ = (some (⟨m, hm⟩, j) : Option _) := by
  classical dsimp only [mk]; simp [hm]; rfl

@[simp, grind =] lemma mk_eq_zero_iff {k : ℕ} {m : M} {i : Fin (k + 1)} :
    mk m i = zero M k ↔ m = 0 ∨ i = 0 := by
  classical
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  by_cases hm : m = 0
  · simp [hm]
  · rw [mk_of_ne_zero hm j]; simp only [hm, Fin.succ_ne_zero, or_self, iff_false]
    intro h
    have h' : (some (⟨m, hm⟩, j) : Option ({m : M // m ≠ 0} × Fin k)) = none := h
    cases h'

/-- Every element of `SphericalElem M k` has the form `SphericalElem.mk m i`. -/
lemma exists_mk {k : ℕ} (x : SphericalElem M k) : ∃ (m : M) (i : Fin (k + 1)), x = mk m i := by
  cases x with
  | none => exact ⟨0, 0, rfl⟩
  | some p => exact ⟨p.1.val, p.2.succ, (mk_of_ne_zero p.1.property p.2).symm⟩

/-- Injectivity of `SphericalElem.mk` on nonzero elements. -/
lemma mk_inj {k : ℕ} {m₁ m₂ : M} {j₁ j₂ : Fin k} (hm₁ : m₁ ≠ 0)
    (h : mk m₁ j₁.succ = mk m₂ j₂.succ) : m₁ = m₂ ∧ j₁ = j₂ := by
  by_cases hm₂ : m₂ = 0
  · subst hm₂; rw [mk_zero_left] at h; exact absurd (mk_eq_zero_iff.mp h) (by simp [hm₁])
  · rw [mk_of_ne_zero hm₁ j₁, mk_of_ne_zero hm₂ j₂] at h
    have hp := Option.some.inj h
    exact ⟨congrArg Subtype.val (Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩

/-- Functorial action $\mathbb{S}[M](f) : \mathbb{S}[M](k_+) \to \mathbb{S}[M](\ell_+)$ along
$f : k_+ \longrightarrow \ell_+$ in $\Gamma^{\mathrm{op}}$. -/
noncomputable def map {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) :
    SphericalElem M k → SphericalElem M ℓ
  | none => zero M ℓ
  | some p => mk p.1.val (f p.2.succ)

@[simp, grind =] lemma map_zero {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) :
    map f (zero M k) = zero M ℓ := rfl

@[simp, grind =] lemma map_mk {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (m : M) (i : Fin (k + 1)) : map f (mk m i) = mk m (f i) := by
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  by_cases hm : m = 0
  · subst hm; simp
  · rw [mk_of_ne_zero hm j]; rfl

@[simp, grind =] lemma map_id (k : ℕ) (x : SphericalElem M k) :
    map (𝟙 (SegalGammaOp.mk k)) x = x := by obtain ⟨m, i, rfl⟩ := exists_mk x; simp

@[simp, grind =] lemma map_comp {k ℓ r : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (g : SegalGammaOp.mk ℓ ⟶ SegalGammaOp.mk r) (x : SphericalElem M k) :
    map (f ≫ g) x = map g (map f x) := by obtain ⟨m, i, rfl⟩ := exists_mk x; simp

/-- Smash multiplication on `SphericalElem` multiplying scalars in $M$ and indices via
`sphereMul`. -/
noncomputable def mul [Mul M] {k ℓ : ℕ} :
    SphericalElem M k → SphericalElem M ℓ → SphericalElem M (k * ℓ)
  | none, _ | _, none => zero M (k * ℓ)
  | some p, some q => mk (p.1.val * q.1.val) (SegalGammaOp.smashPair p.2 q.2)

@[simp, grind =] lemma mul_zero_left [Mul M] {k ℓ : ℕ} (y : SphericalElem M ℓ) :
    mul (zero M k) y = zero M (k * ℓ) := rfl

@[simp, grind =] lemma mul_zero_right [Mul M] {k ℓ : ℕ} (x : SphericalElem M k) :
    mul x (zero M ℓ) = zero M (k * ℓ) := by cases x <;> rfl

@[simp, grind =] lemma mul_mk {M : Type u} [MulZeroClass M] {k ℓ : ℕ}
    (m₁ m₂ : M) (x : Fin (k + 1)) (y : Fin (ℓ + 1)) :
    mul (mk m₁ x) (mk m₂ y) = mk (m₁ * m₂) (sphereMul x y) := by
  refine Fin.cases (by simp) (fun i ↦ ?_) x
  refine Fin.cases (by simp) (fun j ↦ ?_) y
  by_cases hm₁ : m₁ = 0
  · subst hm₁; simp
  · by_cases hm₂ : m₂ = 0
    · subst hm₂; simp
    · rw [mk_of_ne_zero hm₁ i, mk_of_ne_zero hm₂ j, sphereMul_succ_succ]; rfl

/-- Extract the underlying scalar in $M$ from a level-$1$ spherical element. -/
def toScalar (x : SphericalElem M 1) : M :=
  match x with | none => 0 | some p => p.1.val

@[simp, grind =] lemma toScalar_mk (m : M) (i : Fin 2) :
    toScalar (mk m i) = if i = 0 then 0 else m := by
  refine Fin.cases rfl (fun j ↦ ?_) i
  rw [Subsingleton.elim j 0]
  by_cases hm : m = 0
  · subst hm; simp [toScalar, zero]
  · rw [mk_of_ne_zero hm 0]; simp [toScalar]

/-- Map a `SphericalElem` along a zero-preserving function $f : M \to N$. -/
noncomputable def mapScalar (f : M → N) {k : ℕ} : SphericalElem M k → SphericalElem N k
  | none => zero N k
  | some p => mk (f p.1.val) p.2.succ

@[simp, grind =] lemma mapScalar_mk {f : M → N} (hf0 : f 0 = 0) {k : ℕ} (m : M)
    (i : Fin (k + 1)) : mapScalar f (mk m i) = mk (f m) i := by
  refine Fin.cases (by simp [mapScalar, zero]; rfl) (fun q ↦ ?_) i
  by_cases hm : m = 0
  · subst hm; simp [hf0, mapScalar, zero]; rfl
  · rw [mk_of_ne_zero hm q]; rfl

/-- Evaluate a `SphericalElem` in an arbitrary $\mathbb{S}$-algebra $A$ along $f : M \to A(1_+)$. -/
def liftApp {A : SAlgebra.{u}} (f : M → A.Obj1) {k : ℕ} : SphericalElem M k → A.obj k
  | none => A.zero k
  | some p => A.map (SegalGammaOp.elemMap p.2.succ) (f p.1.val).val

@[simp, grind =] lemma liftApp_mk {A : SAlgebra.{u}} {f : M → A.Obj1} (hf0 : f 0 = 0) {k : ℕ}
    (m : M) (i : Fin (k + 1)) :
    liftApp f (mk m i) = A.map (SegalGammaOp.elemMap i) (f m).val := by
  refine Fin.cases (by simp [liftApp, zero]) (fun q ↦ ?_) i
  by_cases hm : m = 0
  · subst hm
    have h0 : (f 0).val = A.zero 1 := congrArg SAlgebra.Obj1.val hf0
    rw [mk_zero_left, h0, A.map_zero]; rfl
  · rw [mk_of_ne_zero hm q]; rfl

end SphericalElem

/-- Spherical monoid $\mathbb{S}$-algebra $\mathbb{S}[M]$ of an arbitrary monoid with zero $M$
(without assuming `NoZeroDivisors M`). -/
noncomputable def sphericalSAlgebra (M : Type u) [MonoidWithZero M] : SAlgebra.{u} where
  obj k := SphericalElem M k
  zero k := SphericalElem.zero M k
  subsingleton_zero := ⟨fun a b ↦ by
    cases a with
    | none => cases b with | none => rfl | some q => exact Fin.elim0 q.2
    | some p => exact Fin.elim0 p.2⟩
  map f := SphericalElem.map f
  map_zero f := SphericalElem.map_zero f
  map_id := SphericalElem.map_id
  map_comp := SphericalElem.map_comp
  one := SphericalElem.mk (1 : M) (0 : Fin 1).succ
  mul := SphericalElem.mul
  mul_zero_left := SphericalElem.mul_zero_left
  mul_zero_right := SphericalElem.mul_zero_right
  mul_naturality f g w₁ w₂ := by
    obtain ⟨m₁, x, rfl⟩ := SphericalElem.exists_mk w₁
    obtain ⟨m₂, y, rfl⟩ := SphericalElem.exists_mk w₂
    change SphericalElem.map (SegalGammaOp.smashMap f g)
        (SphericalElem.mul (SphericalElem.mk m₁ x) (SphericalElem.mk m₂ y)) =
      SphericalElem.mul (SphericalElem.map f (SphericalElem.mk m₁ x))
        (SphericalElem.map g (SphericalElem.mk m₂ y))
    rw [SphericalElem.mul_mk, SphericalElem.map_mk, SphericalElem.map_mk, SphericalElem.map_mk,
      SphericalElem.mul_mk, sphereMul_naturality]
  one_mul w := by
    obtain ⟨m, y, rfl⟩ := SphericalElem.exists_mk w
    change SphericalElem.map _ (SphericalElem.mul
        (SphericalElem.mk (1 : M) (0 : Fin 1).succ) (SphericalElem.mk m y)) = _
    rw [SphericalElem.mul_mk, SphericalElem.map_mk, one_mul, sphereMul_one_left]
  mul_one w := by
    obtain ⟨m, x, rfl⟩ := SphericalElem.exists_mk w
    change SphericalElem.map _ (SphericalElem.mul
        (SphericalElem.mk m x) (SphericalElem.mk (1 : M) (0 : Fin 1).succ)) = _
    rw [SphericalElem.mul_mk, SphericalElem.map_mk, mul_one, sphereMul_one_right]
  mul_assoc w₁ w₂ w₃ := by
    obtain ⟨m₁, x, rfl⟩ := SphericalElem.exists_mk w₁
    obtain ⟨m₂, y, rfl⟩ := SphericalElem.exists_mk w₂
    obtain ⟨m₃, z, rfl⟩ := SphericalElem.exists_mk w₃
    change SphericalElem.map _ (SphericalElem.mul
        (SphericalElem.mul (SphericalElem.mk m₁ x) (SphericalElem.mk m₂ y))
        (SphericalElem.mk m₃ z)) =
      SphericalElem.mul (SphericalElem.mk m₁ x)
        (SphericalElem.mul (SphericalElem.mk m₂ y) (SphericalElem.mk m₃ z))
    rw [SphericalElem.mul_mk, SphericalElem.mul_mk, SphericalElem.map_mk,
      SphericalElem.mul_mk, SphericalElem.mul_mk, mul_assoc, sphereMul_assoc]

@[simp, grind =] lemma sphericalSAlgebra_obj (M : Type u) [MonoidWithZero M] (k : ℕ) :
    (sphericalSAlgebra M).obj k = SphericalElem M k := rfl

@[simp, grind =] lemma sphericalSAlgebra_zero (M : Type u) [MonoidWithZero M] (k : ℕ) :
    (sphericalSAlgebra M).zero k = SphericalElem.zero M k := rfl

@[simp, grind =] lemma sphericalSAlgebra_one (M : Type u) [MonoidWithZero M] :
    (sphericalSAlgebra M).one = SphericalElem.mk (1 : M) (0 : Fin 1).succ := rfl

@[simp, grind =] lemma sphericalSAlgebra_map (M : Type u) [MonoidWithZero M] {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : SphericalElem M k) :
    (sphericalSAlgebra M).map f x = SphericalElem.map f x := rfl

@[simp, grind =] lemma sphericalSAlgebra_mul (M : Type u) [MonoidWithZero M] {k ℓ : ℕ}
    (x : SphericalElem M k) (y : SphericalElem M ℓ) :
    (sphericalSAlgebra M).mul x y = SphericalElem.mul x y := rfl

/-- Commutativity of $\mathbb{S}[M]$ whenever $M$ is a commutative monoid with zero. -/
theorem isCommSAlgebra_sphericalSAlgebra (M : Type u) [CommMonoidWithZero M] :
    IsCommSAlgebra (sphericalSAlgebra M) := fun {k ℓ} w₁ w₂ ↦ by
  obtain ⟨m₁, x, rfl⟩ := SphericalElem.exists_mk w₁
  obtain ⟨m₂, y, rfl⟩ := SphericalElem.exists_mk w₂
  change SphericalElem.map (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom
      (SphericalElem.mul (SphericalElem.mk m₁ x) (SphericalElem.mk m₂ y)) =
    SphericalElem.mul (SphericalElem.mk m₂ y) (SphericalElem.mk m₁ x)
  rw [SphericalElem.mul_mk, SphericalElem.map_mk, SphericalElem.mul_mk, mul_comm m₁ m₂,
    sphereMul_braiding]

private lemma smashPair_zero_zero :
    SegalGammaOp.smashPair (0 : Fin 1) (0 : Fin 1) = (0 : Fin (1 * 1)).succ := by
  rcases Fin.eq_zero_or_eq_succ (SegalGammaOp.smashPair (0 : Fin 1) (0 : Fin 1)) with h | ⟨r, hr⟩
  · exact absurd h (SegalGammaOp.smashPair_ne_zero 0 0)
  · have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
    rw [hr0] at hr; exact hr

private lemma sphereMul_one_one :
    sphereMul (0 : Fin 1).succ (0 : Fin 1).succ = (0 : Fin 1).succ :=
  (sphereMul_succ_succ (0 : Fin 1) (0 : Fin 1)).trans smashPair_zero_zero

/-- Canonical multiplicative equivalence identifying `(sphericalSAlgebra M).Obj1` with $M$. -/
noncomputable def sphericalObj1Equiv (M : Type u) [MonoidWithZero M] :
    (sphericalSAlgebra M).Obj1 ≃* M where
  toFun x := SphericalElem.toScalar x.val
  invFun m := ⟨SphericalElem.mk m (0 : Fin 1).succ⟩
  left_inv x := SAlgebra.Obj1.ext (by
    obtain ⟨m, i, hx⟩ := SphericalElem.exists_mk x.val
    change SphericalElem.mk (SphericalElem.toScalar x.val) (0 : Fin 1).succ = x.val
    rw [hx, SphericalElem.toScalar_mk]
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [Subsingleton.elim j 0]; simp)
  right_inv m := by
    change SphericalElem.toScalar (SphericalElem.mk m (0 : Fin 1).succ) = m
    simp
  map_mul' x y := by
    obtain ⟨m₁, i₁, hx⟩ := SphericalElem.exists_mk x.val
    obtain ⟨m₂, i₂, hy⟩ := SphericalElem.exists_mk y.val
    change SphericalElem.toScalar (SphericalElem.mul x.val y.val) =
      SphericalElem.toScalar x.val * SphericalElem.toScalar y.val
    rw [hx, hy, SphericalElem.mul_mk, SphericalElem.toScalar_mk, SphericalElem.toScalar_mk,
      SphericalElem.toScalar_mk]
    refine Fin.cases (by simp) (fun j₁ ↦ ?_) i₁
    refine Fin.cases (by simp) (fun j₂ ↦ ?_) i₂
    rw [Subsingleton.elim j₁ 0, Subsingleton.elim j₂ 0, sphereMul_one_one]; simp

@[simp, grind =] lemma sphericalObj1Equiv_mk (M : Type u) [MonoidWithZero M] (m : M) :
    sphericalObj1Equiv M ⟨SphericalElem.mk m 1⟩ = m :=
  (sphericalObj1Equiv M).apply_symm_apply m

@[simp, grind =] lemma sphericalObj1Equiv_symm_val (M : Type u) [MonoidWithZero M] (m : M) :
    ((sphericalObj1Equiv M).symm m).val = SphericalElem.mk m (0 : Fin 1).succ := rfl

/-- Functorial morphism $\mathbb{S}[\varphi] : \mathbb{S}[M] \longrightarrow \mathbb{S}[N]$
induced by a monoid-with-zero homomorphism $\varphi : M \to^{*_0} N$. -/
noncomputable def sphericalMap {M N : Type u} [MonoidWithZero M] [MonoidWithZero N]
    (φ : M →*₀ N) : sphericalSAlgebra M ⟶ sphericalSAlgebra N where
  toHom := SModule.homMk (fun _ x ↦ SphericalElem.mapScalar φ x) (fun _ ↦ rfl)
    (fun f x ↦ by
      obtain ⟨m, i, rfl⟩ := SphericalElem.exists_mk x
      change SphericalElem.mapScalar φ (SphericalElem.map f (SphericalElem.mk m i)) =
        SphericalElem.map f (SphericalElem.mapScalar φ (SphericalElem.mk m i))
      rw [SphericalElem.map_mk, SphericalElem.mapScalar_mk φ.map_zero,
        SphericalElem.mapScalar_mk φ.map_zero, SphericalElem.map_mk])
  map_one := by
    change SphericalElem.mapScalar φ (SphericalElem.mk (1 : M) (0 : Fin 1).succ) =
      SphericalElem.mk (1 : N) (0 : Fin 1).succ
    rw [SphericalElem.mapScalar_mk φ.map_zero, φ.map_one]
  map_mul x y := by
    obtain ⟨m₁, i₁, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨m₂, i₂, rfl⟩ := SphericalElem.exists_mk y
    change SphericalElem.mapScalar φ
        (SphericalElem.mul (SphericalElem.mk m₁ i₁) (SphericalElem.mk m₂ i₂)) =
      SphericalElem.mul (SphericalElem.mapScalar φ (SphericalElem.mk m₁ i₁))
        (SphericalElem.mapScalar φ (SphericalElem.mk m₂ i₂))
    rw [SphericalElem.mul_mk, SphericalElem.mapScalar_mk φ.map_zero,
      SphericalElem.mapScalar_mk φ.map_zero, SphericalElem.mapScalar_mk φ.map_zero,
      φ.map_mul, SphericalElem.mul_mk]

@[simp, grind =] lemma sphericalMap_toHom_app_mk {M N : Type u} [MonoidWithZero M]
    [MonoidWithZero N] (φ : M →*₀ N) {k : ℕ} (m : M) (i : Fin (k + 1)) :
    (sphericalMap φ).toHom.app k (SphericalElem.mk m i) = SphericalElem.mk (φ m) i :=
  SphericalElem.mapScalar_mk φ.map_zero m i

@[simp, grind =] lemma sphericalMap_id (M : Type u) [MonoidWithZero M] :
    sphericalMap (MonoidWithZeroHom.id M) = 𝟙 (sphericalSAlgebra M) :=
  SAlgebra.hom_ext fun _ x ↦ by
    obtain ⟨m, i, rfl⟩ := SphericalElem.exists_mk x
    exact sphericalMap_toHom_app_mk (MonoidWithZeroHom.id M) m i

@[simp, grind =] lemma sphericalMap_comp {M N P : Type u} [MonoidWithZero M] [MonoidWithZero N]
    [MonoidWithZero P] (φ : M →*₀ N) (ψ : N →*₀ P) :
    sphericalMap (ψ.comp φ) = sphericalMap φ ≫ sphericalMap ψ :=
  SAlgebra.hom_ext fun k x ↦ by
    obtain ⟨m, i, rfl⟩ := SphericalElem.exists_mk x
    change (sphericalMap (ψ.comp φ)).toHom.app k (SphericalElem.mk m i) =
      (sphericalMap ψ).toHom.app k ((sphericalMap φ).toHom.app k (SphericalElem.mk m i))
    rw [sphericalMap_toHom_app_mk, sphericalMap_toHom_app_mk, sphericalMap_toHom_app_mk]
    rfl

/-- Lift a monoid-with-zero homomorphism $f : M \to^{*_0} A(1_+)$ to an $\mathbb{S}$-algebra
morphism $\mathbb{S}[M] \longrightarrow A$. -/
noncomputable def sphericalLift {M : Type u} [MonoidWithZero M] {A : SAlgebra.{u}}
    (f : M →*₀ A.Obj1) : sphericalSAlgebra M ⟶ A where
  toHom := SModule.homMk (fun _ x ↦ SphericalElem.liftApp f x) (fun _ ↦ rfl)
    (fun g x ↦ by
      obtain ⟨m, i, rfl⟩ := SphericalElem.exists_mk x
      change SphericalElem.liftApp f (SphericalElem.map g (SphericalElem.mk m i)) =
        A.map g (SphericalElem.liftApp f (SphericalElem.mk m i))
      rw [SphericalElem.map_mk, SphericalElem.liftApp_mk f.map_zero,
        SphericalElem.liftApp_mk f.map_zero, ← A.map_comp, SegalGammaOp.elemMap_comp])
  map_one := by
    change SphericalElem.liftApp f (SphericalElem.mk (1 : M) (0 : Fin 1).succ) = A.one
    rw [SphericalElem.liftApp_mk f.map_zero, congrArg SAlgebra.Obj1.val f.map_one]
    change A.map (SegalGammaOp.elemMap (1 : Fin 2)) A.one = A.one
    rw [SegalGammaOp.elemMap_one_eq_id, A.map_id]
  map_mul x y := by
    obtain ⟨m₁, i₁, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨m₂, i₂, rfl⟩ := SphericalElem.exists_mk y
    change SphericalElem.liftApp f
        (SphericalElem.mul (SphericalElem.mk m₁ i₁) (SphericalElem.mk m₂ i₂)) =
      A.mul (SphericalElem.liftApp f (SphericalElem.mk m₁ i₁))
        (SphericalElem.liftApp f (SphericalElem.mk m₂ i₂))
    rw [SphericalElem.mul_mk, SphericalElem.liftApp_mk f.map_zero,
      SphericalElem.liftApp_mk f.map_zero, SphericalElem.liftApp_mk f.map_zero,
      ← A.mul_naturality, congrArg SAlgebra.Obj1.val (f.map_mul m₁ m₂)]
    have helem : SegalGammaOp.elemMap (sphereMul i₁ i₂) =
        SegalGammaOp.smashMap (SegalGammaOp.elemMap i₁) (SegalGammaOp.elemMap i₂) := by
      refine SegalGammaOp.hom_ext (Fin.cases (by simp) fun j ↦ ?_)
      have hj : j = 0 := Fin.ext (by have hlt := j.isLt; exact Nat.lt_one_iff.mp hlt)
      rw [hj]
      change sphereMul i₁ i₂ =
        SegalGammaOp.smashMap (SegalGammaOp.elemMap i₁) (SegalGammaOp.elemMap i₂)
          (0 : Fin (1 * 1)).succ
      rw [← smashPair_zero_zero]; rfl
    rw [helem]; rfl

@[simp, grind =] lemma sphericalLift_toHom_app_mk {M : Type u} [MonoidWithZero M] {A : SAlgebra.{u}}
    (f : M →*₀ A.Obj1) {k : ℕ} (m : M) (i : Fin (k + 1)) :
    (sphericalLift f).toHom.app k (SphericalElem.mk m i) =
      A.map (SegalGammaOp.elemMap i) (f m).val :=
  SphericalElem.liftApp_mk f.map_zero m i

/-- Adjunction bijection $(\mathbb{S}[M] \longrightarrow A) \simeq (M \to^{*_0} A(1_+))$. -/
noncomputable def sphericalHomEquiv (M : Type u) [MonoidWithZero M] (A : SAlgebra.{u}) :
    (sphericalSAlgebra M ⟶ A) ≃ (M →*₀ A.Obj1) where
  toFun Φ := Φ.toObj1Hom.comp ((sphericalObj1Equiv M).symm : M →*₀ (sphericalSAlgebra M).Obj1)
  invFun := sphericalLift
  left_inv Φ := SAlgebra.hom_ext fun k x ↦ by
    obtain ⟨m, i, rfl⟩ := SphericalElem.exists_mk x
    rw [sphericalLift_toHom_app_mk]
    have hval : ((Φ.toObj1Hom.comp
        ((sphericalObj1Equiv M).symm : M →*₀ (sphericalSAlgebra M).Obj1)) m).val =
        Φ.toHom.app 1 (SphericalElem.mk m (0 : Fin 1).succ) := rfl
    rw [hval]
    have hnat := SModule.naturality Φ.toHom (SegalGammaOp.elemMap i)
      (SphericalElem.mk m (0 : Fin 1).succ)
    refine hnat.symm.trans (congrArg (Φ.toHom.app k) ?_)
    change SphericalElem.map (SegalGammaOp.elemMap i) (SphericalElem.mk m (0 : Fin 1).succ) = _
    rw [SphericalElem.map_mk]; rfl
  right_inv f := MonoidWithZeroHom.ext fun m ↦ SAlgebra.Obj1.ext (by
    change (sphericalLift f).toHom.app 1 (SphericalElem.mk m (0 : Fin 1).succ) = (f m).val
    rw [sphericalLift_toHom_app_mk]
    change A.map (SegalGammaOp.elemMap (1 : Fin 2)) (f m).val = (f m).val
    rw [SegalGammaOp.elemMap_one_eq_id, A.map_id])

@[simp, grind =] lemma sphericalHomEquiv_apply_val {M : Type u} [MonoidWithZero M]
    {A : SAlgebra.{u}} (Φ : sphericalSAlgebra M ⟶ A) (m : M) :
    (sphericalHomEquiv M A Φ m).val = Φ.toHom.app 1 (SphericalElem.mk m (0 : Fin 1).succ) := rfl

@[simp, grind =] lemma sphericalHomEquiv_symm_apply {M : Type u} [MonoidWithZero M]
    {A : SAlgebra.{u}} (f : M →*₀ A.Obj1) :
    (sphericalHomEquiv M A).symm f = sphericalLift f := rfl

@[simp, grind =] lemma sphericalHomEquiv_comp_right {M : Type u} [MonoidWithZero M]
    {A B : SAlgebra.{u}} (Φ : sphericalSAlgebra M ⟶ A) (ψ : A ⟶ B) :
    sphericalHomEquiv M B (Φ ≫ ψ) = ψ.toObj1Hom.comp (sphericalHomEquiv M A Φ) :=
  MonoidWithZeroHom.ext fun _ ↦ SAlgebra.Obj1.ext rfl

@[grind =] lemma sphericalHomEquiv_comp_left {M N : Type u} [MonoidWithZero M]
    [MonoidWithZero N] {A : SAlgebra.{u}} (φ : M →*₀ N) (Φ : sphericalSAlgebra N ⟶ A) :
    sphericalHomEquiv M A (sphericalMap φ ≫ Φ) = (sphericalHomEquiv N A Φ).comp φ :=
  MonoidWithZeroHom.ext fun m ↦ SAlgebra.Obj1.ext (by
    change Φ.toHom.app 1 ((sphericalMap φ).toHom.app 1 (SphericalElem.mk m (0 : Fin 1).succ)) =
      Φ.toHom.app 1 (SphericalElem.mk (φ m) (0 : Fin 1).succ)
    rw [sphericalMap_toHom_app_mk])

/-- Canonical isomorphism
$\mathbb{S}[M] \otimes_{\mathrm{Day}} \mathbb{S}[N] \cong \mathbb{S}[M \wedge N]$ of commutative
$\mathbb{S}$-algebras. -/
noncomputable def sphericalDayTensorIso (M N : Type u) [CommMonoidWithZero M]
    [CommMonoidWithZero N] :
    SAlgebra.dayTensor (sphericalSAlgebra M) (sphericalSAlgebra N)
        (isCommSAlgebra_sphericalSAlgebra M) (isCommSAlgebra_sphericalSAlgebra N) ≅
      sphericalSAlgebra (MonoidWithZeroSmash M N) where
  hom := (SAlgebra.dayTensorHomEquiv (sphericalSAlgebra M) (sphericalSAlgebra N)
      (sphericalSAlgebra (MonoidWithZeroSmash M N))
      (isCommSAlgebra_sphericalSAlgebra M) (isCommSAlgebra_sphericalSAlgebra N)
      (isCommSAlgebra_sphericalSAlgebra (MonoidWithZeroSmash M N))).symm
    (sphericalMap (MonoidWithZeroSmash.smashInl M N),
      sphericalMap (MonoidWithZeroSmash.smashInr M N))
  inv :=
    let T := SAlgebra.dayTensor (sphericalSAlgebra M) (sphericalSAlgebra N)
      (isCommSAlgebra_sphericalSAlgebra M) (isCommSAlgebra_sphericalSAlgebra N)
    let _ : CommMonoidWithZero T.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 T (SAlgebra.isCommSAlgebra_dayTensor _ _ _ _)
    (sphericalHomEquiv (MonoidWithZeroSmash M N) T).symm
      (MonoidWithZeroSmash.liftHom
        (sphericalHomEquiv M T (SAlgebra.dayTensorInl _ _ _ _))
        (sphericalHomEquiv N T (SAlgebra.dayTensorInr _ _ _ _)))
  hom_inv_id := by
    have hM : IsCommSAlgebra (sphericalSAlgebra M) := isCommSAlgebra_sphericalSAlgebra M
    have hN : IsCommSAlgebra (sphericalSAlgebra N) := isCommSAlgebra_sphericalSAlgebra N
    let T := SAlgebra.dayTensor (sphericalSAlgebra M) (sphericalSAlgebra N) hM hN
    have hT : IsCommSAlgebra T := SAlgebra.isCommSAlgebra_dayTensor _ _ hM hN
    let _ : CommMonoidWithZero T.Obj1 := SAlgebra.commMonoidWithZeroObj1 T hT
    apply (SAlgebra.dayTensorHomEquiv
      (sphericalSAlgebra M) (sphericalSAlgebra N) T hM hN hT).injective
    refine Prod.ext ?_ ?_
    · change SAlgebra.dayTensorInl (sphericalSAlgebra M) (sphericalSAlgebra N) hM hN ≫ _ =
        SAlgebra.dayTensorInl (sphericalSAlgebra M) (sphericalSAlgebra N) hM hN ≫ 𝟙 T
      rw [Category.comp_id, ← Category.assoc, SAlgebra.dayTensorInl_comp_dayTensorHomEquiv_symm]
      apply (sphericalHomEquiv M T).injective
      rw [sphericalHomEquiv_comp_left, Equiv.apply_symm_apply,
        MonoidWithZeroSmash.liftHom_comp_smashInl]
    · change SAlgebra.dayTensorInr (sphericalSAlgebra M) (sphericalSAlgebra N) hM hN ≫ _ =
        SAlgebra.dayTensorInr (sphericalSAlgebra M) (sphericalSAlgebra N) hM hN ≫ 𝟙 T
      rw [Category.comp_id, ← Category.assoc, SAlgebra.dayTensorInr_comp_dayTensorHomEquiv_symm]
      apply (sphericalHomEquiv N T).injective
      rw [sphericalHomEquiv_comp_left, Equiv.apply_symm_apply,
        MonoidWithZeroSmash.liftHom_comp_smashInr]
  inv_hom_id := by
    have hM : IsCommSAlgebra (sphericalSAlgebra M) := isCommSAlgebra_sphericalSAlgebra M
    have hN : IsCommSAlgebra (sphericalSAlgebra N) := isCommSAlgebra_sphericalSAlgebra N
    let T := SAlgebra.dayTensor (sphericalSAlgebra M) (sphericalSAlgebra N) hM hN
    let _ : CommMonoidWithZero T.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 T (SAlgebra.isCommSAlgebra_dayTensor _ _ hM hN)
    let _ : CommMonoidWithZero (sphericalSAlgebra (MonoidWithZeroSmash M N)).Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 _ (isCommSAlgebra_sphericalSAlgebra _)
    apply (sphericalHomEquiv (MonoidWithZeroSmash M N) _).injective
    rw [sphericalHomEquiv_comp_right, Equiv.apply_symm_apply]
    apply (MonoidWithZeroSmash.liftHomEquiv M N _).injective
    rw [MonoidWithZeroSmash.liftHomEquiv_apply, MonoidWithZeroSmash.liftHomEquiv_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [MonoidWithZeroHom.comp_assoc, MonoidWithZeroSmash.liftHom_comp_smashInl,
        ← sphericalHomEquiv_comp_right]
      have hinl := SAlgebra.dayTensorInl_comp_dayTensorHomEquiv_symm hM hN
        (isCommSAlgebra_sphericalSAlgebra (MonoidWithZeroSmash M N))
        (sphericalMap (MonoidWithZeroSmash.smashInl M N),
          sphericalMap (MonoidWithZeroSmash.smashInr M N))
      rw [hinl, ← sphericalHomEquiv_comp_left, Category.comp_id]
    · dsimp only
      rw [MonoidWithZeroHom.comp_assoc, MonoidWithZeroSmash.liftHom_comp_smashInr,
        ← sphericalHomEquiv_comp_right]
      have hinr := SAlgebra.dayTensorInr_comp_dayTensorHomEquiv_symm hM hN
        (isCommSAlgebra_sphericalSAlgebra (MonoidWithZeroSmash M N))
        (sphericalMap (MonoidWithZeroSmash.smashInl M N),
          sphericalMap (MonoidWithZeroSmash.smashInr M N))
      rw [hinr, ← sphericalHomEquiv_comp_left, Category.comp_id]

@[simp, grind =] lemma dayTensorInl_comp_sphericalDayTensorIso_hom (M N : Type u)
    [CommMonoidWithZero M] [CommMonoidWithZero N] :
    SAlgebra.dayTensorInl (sphericalSAlgebra M) (sphericalSAlgebra N)
        (isCommSAlgebra_sphericalSAlgebra M) (isCommSAlgebra_sphericalSAlgebra N) ≫
        (sphericalDayTensorIso M N).hom =
      sphericalMap (MonoidWithZeroSmash.smashInl M N) :=
  SAlgebra.dayTensorInl_comp_dayTensorHomEquiv_symm _ _ (isCommSAlgebra_sphericalSAlgebra _) _

@[simp, grind =] lemma dayTensorInr_comp_sphericalDayTensorIso_hom (M N : Type u)
    [CommMonoidWithZero M] [CommMonoidWithZero N] :
    SAlgebra.dayTensorInr (sphericalSAlgebra M) (sphericalSAlgebra N)
        (isCommSAlgebra_sphericalSAlgebra M) (isCommSAlgebra_sphericalSAlgebra N) ≫
        (sphericalDayTensorIso M N).hom =
      sphericalMap (MonoidWithZeroSmash.smashInr M N) :=
  SAlgebra.dayTensorInr_comp_dayTensorHomEquiv_symm _ _ (isCommSAlgebra_sphericalSAlgebra _) _

end SphericalMonoidAlgebra

section SpmSphericalAlgebras

/-- The base commutative $\mathbb{S}[\pm 1]$-algebra $\mathbb{S}[\pm 1]$ in
`CommSAlgebraOver spmSAlgebraU`. -/
def spmBaseOver : CommSAlgebraOver spmSAlgebraU.{u} where
  toSAlgebra := spmSAlgebraU.{u}
  isComm := isCommSAlgebra_spmSAlgebraU.{u}
  structureHom := 𝟙 spmSAlgebraU.{u}

/-- Canonical morphism from the initial object `spmBaseOver` to any
`CommSAlgebraOver spmSAlgebraU`. -/
def spmBaseOverInitialHom (A : CommSAlgebraOver spmSAlgebraU.{u}) : spmBaseOver.{u} ⟶ A :=
  CommSAlgebraOver.homMk A.structureHom (Category.id_comp A.structureHom)

/-- Uniqueness of morphisms out of `spmBaseOver`, showing that $\mathbb{S}[\pm 1]$ is initial in
`CommSAlgebraOver spmSAlgebraU`. -/
theorem spmBaseOver_hom_eq_initialHom (A : CommSAlgebraOver spmSAlgebraU.{u})
    (φ : spmBaseOver.{u} ⟶ A) : φ = spmBaseOverInitialHom A :=
  CommSAlgebraOver.Hom.ext ((Category.id_comp φ.toHom).symm.trans φ.map_structure)

/-- Canonical `MonoidWithZeroHom` $\{-1, 0, 1\} \to^{*_0} A(1_+)$ associated to any
`CommSAlgebraOver spmSAlgebraU`, sending $-1$ to the image of `spmSAlgebraUEps`. -/
def spmSignHom (A : CommSAlgebraOver spmSAlgebraU.{u}) : SignType →*₀ A.toSAlgebra.Obj1 where
  toFun
    | .zero => 0
    | .pos => 1
    | .neg => ⟨A.structureHom.toHom.app 1 spmSAlgebraUEps.{u}⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' c₁ c₂ := by
    let e : A.toSAlgebra.Obj1 := ⟨A.structureHom.toHom.app 1 spmSAlgebraUEps.{u}⟩
    cases c₁ with
    | zero => cases c₂ with
      | zero => exact (zero_mul (0 : A.toSAlgebra.Obj1)).symm
      | neg => exact (zero_mul e).symm
      | pos => exact (zero_mul (1 : A.toSAlgebra.Obj1)).symm
    | neg => cases c₂ with
      | zero => exact (mul_zero e).symm
      | neg => exact SAlgebra.Obj1.ext (by
          have hsq : A.toSAlgebra.mul e.val e.val = A.toSAlgebra.one := by
            rw [← A.structureHom.map_mul, spmSAlgebraUEps_mul_self, A.structureHom.map_one]
          exact hsq.symm)
      | pos => exact (mul_one e).symm
    | pos => cases c₂ with
      | zero => exact (mul_zero (1 : A.toSAlgebra.Obj1)).symm
      | neg => exact (one_mul e).symm
      | pos => exact (one_mul (1 : A.toSAlgebra.Obj1)).symm

@[simp, grind =] lemma spmSignHom_neg_val (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    (spmSignHom A (-1)).val = A.structureHom.toHom.app 1 spmSAlgebraUEps.{u} := rfl

private lemma spmSAlgebraU_eq_mkSign (k : ℕ) (w : spmSAlgebraU.{u}.obj k) :
    ∃ (c : SignType) (i : Fin (k + 1)), w = ULift.up (SpmElem.mkSign c i) := by
  obtain ⟨c, i, h⟩ := SpmElem.exists_mkSign w.down
  exact ⟨c, i, ULift.ext h⟩

/-- Underlying $\mathbb{S}$-algebra $\mathbb{S}[\pm 1][M] = \mathbb{S}[\{-1, 0, 1\} \wedge M]$. -/
noncomputable def spmSphericalSAlgebra (M : Type u) [MonoidWithZero M] : SAlgebra.{u} :=
  sphericalSAlgebra (MonoidWithZeroSmash SignType M)

/-- Map `SpmElem` elements into `SphericalElem (MonoidWithZeroSmash SignType M)`. -/
noncomputable def spmElemToSpherical (M : Type u) [MonoidWithZero M] {k : ℕ} :
    SpmElem k → SphericalElem (MonoidWithZeroSmash SignType M) k
  | SpmElem.zero => SphericalElem.zero _ k
  | SpmElem.pos i => SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) 1) i.succ
  | SpmElem.neg i => SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) 1) i.succ

@[simp, grind =] lemma spmElemToSpherical_mkSign (M : Type u) [MonoidWithZero M] {k : ℕ}
    (c : SignType) (i : Fin (k + 1)) :
    spmElemToSpherical M (SpmElem.mkSign c i) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk c (1 : M)) i := by
  refine Fin.cases rfl (fun q ↦ ?_) i
  cases c with
  | zero => simp [spmElemToSpherical]
  | pos => rfl
  | neg => rfl

/-- Structure morphism $\mathbb{S}[\pm 1] \longrightarrow \mathbb{S}[\pm 1][M]$. -/
noncomputable def spmSphericalStructureHom (M : Type u) [MonoidWithZero M] :
    spmSAlgebraU.{u} ⟶ spmSphericalSAlgebra M where
  toHom := SModule.homMk (fun _ w ↦ spmElemToSpherical M w.down) (fun _ ↦ rfl)
    (fun f w ↦ by
      obtain ⟨c, i, rfl⟩ := spmSAlgebraU_eq_mkSign _ w
      change spmElemToSpherical M (SpmElem.map f (SpmElem.mkSign c i)) =
        SphericalElem.map f (spmElemToSpherical M (SpmElem.mkSign c i))
      rw [SpmElem.map_mkSign, spmElemToSpherical_mkSign, spmElemToSpherical_mkSign,
        SphericalElem.map_mk])
  map_one := rfl
  map_mul w₁ w₂ := by
    obtain ⟨c₁, x, rfl⟩ := spmSAlgebraU_eq_mkSign _ w₁
    obtain ⟨c₂, y, rfl⟩ := spmSAlgebraU_eq_mkSign _ w₂
    change spmElemToSpherical M (SpmElem.mul (SpmElem.mkSign c₁ x) (SpmElem.mkSign c₂ y)) =
      SphericalElem.mul (spmElemToSpherical M (SpmElem.mkSign c₁ x))
        (spmElemToSpherical M (SpmElem.mkSign c₂ y))
    rw [SpmElem.mul_mkSign, spmElemToSpherical_mkSign, spmElemToSpherical_mkSign,
      spmElemToSpherical_mkSign, SphericalElem.mul_mk, MonoidWithZeroSmash.smashMk_mul_smashMk,
      mul_one]

@[simp, grind =] lemma spmSphericalStructureHom_mkSign (M : Type u) [MonoidWithZero M] {k : ℕ}
    (c : SignType) (i : Fin (k + 1)) :
    (spmSphericalStructureHom M).toHom.app k (ULift.up (SpmElem.mkSign c i)) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk c (1 : M)) i :=
  spmElemToSpherical_mkSign M c i

/-- The spherical commutative $\mathbb{S}[\pm 1]$-algebra $\mathbb{S}[\pm 1][M]$ in
`CommSAlgebraOver spmSAlgebraU`. -/
noncomputable def spmSphericalOver (M : Type u) [CommMonoidWithZero M] :
    CommSAlgebraOver spmSAlgebraU.{u} where
  toSAlgebra := spmSphericalSAlgebra M
  isComm := isCommSAlgebra_sphericalSAlgebra (MonoidWithZeroSmash SignType M)
  structureHom := spmSphericalStructureHom M

/-- Functorial morphism $\mathbb{S}[\pm 1][\varphi] : \mathbb{S}[\pm 1][M] \longrightarrow
\mathbb{S}[\pm 1][N]$ in `CommSAlgebraOver spmSAlgebraU`. -/
noncomputable def spmSphericalMap {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    (φ : M →*₀ N) : spmSphericalOver M ⟶ spmSphericalOver N :=
  CommSAlgebraOver.homMk
    (sphericalMap (MonoidWithZeroSmash.liftHom (MonoidWithZeroSmash.smashInl SignType N)
      ((MonoidWithZeroSmash.smashInr SignType N).comp φ)))
    (SAlgebra.hom_ext fun k w ↦ by
      obtain ⟨c, i, rfl⟩ := spmSAlgebraU_eq_mkSign k w
      change (sphericalMap _).toHom.app k
          ((spmSphericalStructureHom M).toHom.app k (ULift.up (SpmElem.mkSign c i))) =
        (spmSphericalStructureHom N).toHom.app k (ULift.up (SpmElem.mkSign c i))
      rw [spmSphericalStructureHom_mkSign, spmSphericalStructureHom_mkSign,
        sphericalMap_toHom_app_mk, MonoidWithZeroSmash.liftHom_smashMk]
      simp)

@[simp, grind =] lemma spmSphericalMap_app_mk {M N : Type u} [CommMonoidWithZero M]
    [CommMonoidWithZero N] (φ : M →*₀ N) {k : ℕ} (c : SignType) (m : M) (i : Fin (k + 1)) :
    (spmSphericalMap φ).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk c (φ m)) i := by
  change (sphericalMap _).toHom.app k (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) = _
  rw [sphericalMap_toHom_app_mk, MonoidWithZeroSmash.liftHom_smashMk]; simp

@[simp, grind =] lemma spmSphericalMap_id (M : Type u) [CommMonoidWithZero M] :
    spmSphericalMap (MonoidWithZeroHom.id M) = 𝟙 (spmSphericalOver M) :=
  CommSAlgebraOver.hom_ext fun k x ↦ by
    obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
    exact spmSphericalMap_app_mk (MonoidWithZeroHom.id M) c m i

@[simp, grind =] lemma spmSphericalMap_comp {M N P : Type u} [CommMonoidWithZero M]
    [CommMonoidWithZero N] [CommMonoidWithZero P] (φ : M →*₀ N) (ψ : N →*₀ P) :
    spmSphericalMap (ψ.comp φ) = spmSphericalMap φ ≫ spmSphericalMap ψ :=
  CommSAlgebraOver.hom_ext fun k x ↦ by
    obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
    change (spmSphericalMap (ψ.comp φ)).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
      (spmSphericalMap ψ).toHom.toHom.app k ((spmSphericalMap φ).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i))
    rw [spmSphericalMap_app_mk, spmSphericalMap_app_mk, spmSphericalMap_app_mk]; rfl

/-- Adjunction equivalence
$(\mathbb{S}[\pm 1][M] \longrightarrow A) \simeq (M \to^{*_0} A(1_+))$ in
`CommSAlgebraOver spmSAlgebraU`. -/
noncomputable def spmSphericalHomEquiv (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    (spmSphericalOver M ⟶ A) ≃ (M →*₀ A.toSAlgebra.Obj1) where
  toFun Φ := (sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra Φ.toHom).comp
    (MonoidWithZeroSmash.smashInr SignType M)
  invFun f :=
    let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    CommSAlgebraOver.homMk
      ((sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra).symm
        (MonoidWithZeroSmash.liftHom (spmSignHom A) f))
      (SAlgebra.hom_ext fun k w ↦ by
        obtain ⟨c, i, rfl⟩ := spmSAlgebraU_eq_mkSign k w
        change (sphericalLift (MonoidWithZeroSmash.liftHom (spmSignHom A) f)).toHom.app k
            ((spmSphericalStructureHom M).toHom.app k (ULift.up (SpmElem.mkSign c i))) =
          A.structureHom.toHom.app k (ULift.up (SpmElem.mkSign c i))
        rw [spmSphericalStructureHom_mkSign, sphericalLift_toHom_app_mk,
          MonoidWithZeroSmash.liftHom_smashMk, f.map_one, mul_one]
        have hnat : A.structureHom.toHom.app k (ULift.up (SpmElem.mkSign c i)) =
            A.toSAlgebra.map (SegalGammaOp.elemMap i)
              (A.structureHom.toHom.app 1 (ULift.up (SpmElem.mkSign c (0 : Fin 1).succ))) := by
          have hn := SModule.naturality A.structureHom.toHom (SegalGammaOp.elemMap i)
            (ULift.up (SpmElem.mkSign c (0 : Fin 1).succ))
          refine (congrArg (A.structureHom.toHom.app k) ?_).trans hn
          apply ULift.ext
          change SpmElem.mkSign c i =
            SpmElem.map (SegalGammaOp.elemMap i) (SpmElem.mkSign c (0 : Fin 1).succ)
          rw [SpmElem.map_mkSign]; rfl
        rw [hnat]; congr 1
        cases c with
        | zero => exact (SModule.app_zero A.structureHom.toHom 1).symm
        | pos => exact A.structureHom.map_one.symm
        | neg => rfl)
  left_inv Φ := by
    let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    apply CommSAlgebraOver.Hom.ext
    apply (sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra).injective
    change sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra
        ((sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra).symm
          (MonoidWithZeroSmash.liftHom (spmSignHom A)
            ((sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra Φ.toHom).comp
              (MonoidWithZeroSmash.smashInr SignType M)))) =
      sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra Φ.toHom
    rw [Equiv.apply_symm_apply]
    apply (MonoidWithZeroSmash.liftHomEquiv SignType M A.toSAlgebra.Obj1).injective
    rw [MonoidWithZeroSmash.liftHomEquiv_apply, MonoidWithZeroSmash.liftHomEquiv_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [MonoidWithZeroSmash.liftHom_comp_smashInl]
      ext c
      change (spmSignHom A c).val =
        Φ.toHom.toHom.app 1 (SphericalElem.mk (MonoidWithZeroSmash.smashMk c 1) (0 : Fin 1).succ)
      have hst := congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦
        ψ.toHom.app 1 (ULift.up (SpmElem.mkSign c (0 : Fin 1).succ))) Φ.map_structure
      change Φ.toHom.toHom.app 1
          ((spmSphericalStructureHom M).toHom.app 1
            (ULift.up (SpmElem.mkSign c (0 : Fin 1).succ))) =
        A.structureHom.toHom.app 1 (ULift.up (SpmElem.mkSign c (0 : Fin 1).succ)) at hst
      rw [spmSphericalStructureHom_mkSign] at hst; rw [hst]
      cases c with
      | zero => exact (SModule.app_zero A.structureHom.toHom 1).symm
      | pos => exact A.structureHom.map_one.symm
      | neg => rfl
    · rw [MonoidWithZeroSmash.liftHom_comp_smashInr]
  right_inv f := by
    let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    ext m
    change ((sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra
        ((sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra).symm
          (MonoidWithZeroSmash.liftHom (spmSignHom A) f)))
      (MonoidWithZeroSmash.smashInr SignType M m)).val = (f m).val
    rw [Equiv.apply_symm_apply, MonoidWithZeroSmash.smashInr_apply,
      MonoidWithZeroSmash.liftHom_smashMk, map_one, one_mul]

@[simp, grind =] lemma spmSphericalHomEquiv_apply_val {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (Φ : spmSphericalOver M ⟶ A) (m : M) :
    (spmSphericalHomEquiv M A Φ m).val =
      Φ.toHom.toHom.app 1 (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m)
        (0 : Fin 1).succ) := rfl

@[simp, grind =] lemma spmSphericalHomEquiv_symm_app_mk {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (f : M →*₀ A.toSAlgebra.Obj1) {k : ℕ}
    (c : SignType) (m : M) (i : Fin (k + 1)) :
    ((spmSphericalHomEquiv M A).symm f).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
      A.toSAlgebra.map (SegalGammaOp.elemMap i)
        (A.toSAlgebra.mul (spmSignHom A c).val (f m).val) := by
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  change (sphericalLift (MonoidWithZeroSmash.liftHom (spmSignHom A) f)).toHom.app k
      (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) = _
  rw [sphericalLift_toHom_app_mk, MonoidWithZeroSmash.liftHom_smashMk]; rfl

@[simp, grind =] lemma spmSphericalHomEquiv_comp_right {M : Type u} [CommMonoidWithZero M]
    {A B : CommSAlgebraOver spmSAlgebraU.{u}} (Φ : spmSphericalOver M ⟶ A) (ψ : A ⟶ B) :
    spmSphericalHomEquiv M B (Φ ≫ ψ) = ψ.toHom.toObj1Hom.comp (spmSphericalHomEquiv M A Φ) :=
  MonoidWithZeroHom.ext fun _ ↦ SAlgebra.Obj1.ext rfl

@[grind =] lemma spmSphericalHomEquiv_comp_left {M N : Type u} [CommMonoidWithZero M]
    [CommMonoidWithZero N] {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ : M →*₀ N)
    (Φ : spmSphericalOver N ⟶ A) :
    spmSphericalHomEquiv M A (spmSphericalMap φ ≫ Φ) = (spmSphericalHomEquiv N A Φ).comp φ :=
  MonoidWithZeroHom.ext fun m ↦ SAlgebra.Obj1.ext (by
    change Φ.toHom.toHom.app 1 ((spmSphericalMap φ).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ)) =
      Φ.toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) (φ m)) (0 : Fin 1).succ)
    rw [spmSphericalMap_app_mk])

/-- Specialization of `spmSphericalHomEquiv` to an Eilenberg--MacLane target $HR$ for a commutative
ring $R$: $(\mathbb{S}[\pm 1][M] \longrightarrow HR) \simeq (M \to^{*_0} R)$. -/
noncomputable def spmSphericalEmHomEquiv (M R : Type u) [CommMonoidWithZero M] [CommRing R] :
    (spmSphericalOver M ⟶ emCommSAlgebraOverSpm R) ≃ (M →*₀ R) :=
  (spmSphericalHomEquiv M (emCommSAlgebraOverSpm R)).trans
    { toFun := fun f ↦ (emObj1Equiv R : (emSAlgebra R).Obj1 →*₀ R).comp f
      invFun := fun g ↦ ((emObj1Equiv R).symm : R →*₀ (emSAlgebra R).Obj1).comp g
      left_inv := fun f ↦ MonoidWithZeroHom.ext fun m ↦ (emObj1Equiv R).symm_apply_apply (f m)
      right_inv := fun g ↦ MonoidWithZeroHom.ext fun m ↦ (emObj1Equiv R).apply_symm_apply (g m) }

@[simp, grind =] lemma spmSphericalEmHomEquiv_apply (M R : Type u) [CommMonoidWithZero M]
    [CommRing R] (Φ : spmSphericalOver M ⟶ emCommSAlgebraOverSpm R) (m : M) :
    spmSphericalEmHomEquiv M R Φ m =
      emObj1Equiv R (spmSphericalHomEquiv M (emCommSAlgebraOverSpm R) Φ m) := rfl

@[simp, grind =] lemma spmSphericalEmHomEquiv_symm_apply (M R : Type u) [CommMonoidWithZero M]
    [CommRing R] (g : M →*₀ R) :
    (spmSphericalEmHomEquiv M R).symm g =
      (spmSphericalHomEquiv M (emCommSAlgebraOverSpm R)).symm
        (((emObj1Equiv R).symm : R →*₀ (emSAlgebra R).Obj1).comp g) := rfl

/-- Canonical isomorphism
$\mathbb{S}[\pm 1][M] \otimes_{\mathbb{S}[\pm 1]} \mathbb{S}[\pm 1][N] \cong
\mathbb{S}[\pm 1][M \wedge N]$ in `CommSAlgebraOver spmSAlgebraU`. -/
noncomputable def spmSphericalTensorIso (M N : Type u) [CommMonoidWithZero M]
    [CommMonoidWithZero N] :
    (spmSphericalOver M).tensor (spmSphericalOver N) ≅
      spmSphericalOver (MonoidWithZeroSmash M N) where
  hom := (CommSAlgebraOver.tensorHomEquiv (spmSphericalOver M) (spmSphericalOver N)
      (spmSphericalOver (MonoidWithZeroSmash M N))).symm
    (spmSphericalMap (MonoidWithZeroSmash.smashInl M N),
      spmSphericalMap (MonoidWithZeroSmash.smashInr M N))
  inv :=
    let T := (spmSphericalOver M).tensor (spmSphericalOver N)
    let _ : CommMonoidWithZero T.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
    (spmSphericalHomEquiv (MonoidWithZeroSmash M N) T).symm
      (MonoidWithZeroSmash.liftHom
        (spmSphericalHomEquiv M T (CommSAlgebraOver.tensorInl _ _))
        (spmSphericalHomEquiv N T (CommSAlgebraOver.tensorInr _ _)))
  hom_inv_id := by
    let T := (spmSphericalOver M).tensor (spmSphericalOver N)
    let _ : CommMonoidWithZero T.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
    apply (CommSAlgebraOver.tensorHomEquiv _ _ T).injective
    rw [CommSAlgebraOver.tensorHomEquiv_apply, CommSAlgebraOver.tensorHomEquiv_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Category.comp_id, ← Category.assoc, CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm]
      apply (spmSphericalHomEquiv M T).injective
      rw [spmSphericalHomEquiv_comp_left, Equiv.apply_symm_apply,
        MonoidWithZeroSmash.liftHom_comp_smashInl]
    · dsimp only
      rw [Category.comp_id, ← Category.assoc, CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm]
      apply (spmSphericalHomEquiv N T).injective
      rw [spmSphericalHomEquiv_comp_left, Equiv.apply_symm_apply,
        MonoidWithZeroSmash.liftHom_comp_smashInr]
  inv_hom_id := by
    let T := (spmSphericalOver M).tensor (spmSphericalOver N)
    let _ : CommMonoidWithZero T.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
    let _ : CommMonoidWithZero (spmSphericalOver (MonoidWithZeroSmash M N)).toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 _ (spmSphericalOver _).isComm
    apply (spmSphericalHomEquiv (MonoidWithZeroSmash M N) _).injective
    rw [spmSphericalHomEquiv_comp_right, Equiv.apply_symm_apply]
    apply (MonoidWithZeroSmash.liftHomEquiv M N _).injective
    rw [MonoidWithZeroSmash.liftHomEquiv_apply, MonoidWithZeroSmash.liftHomEquiv_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [MonoidWithZeroHom.comp_assoc, MonoidWithZeroSmash.liftHom_comp_smashInl,
        ← spmSphericalHomEquiv_comp_right, CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm,
        ← spmSphericalHomEquiv_comp_left, Category.comp_id]
    · dsimp only
      rw [MonoidWithZeroHom.comp_assoc, MonoidWithZeroSmash.liftHom_comp_smashInr,
        ← spmSphericalHomEquiv_comp_right, CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm,
        ← spmSphericalHomEquiv_comp_left, Category.comp_id]

@[simp, grind =] lemma tensorInl_comp_spmSphericalTensorIso_hom (M N : Type u)
    [CommMonoidWithZero M] [CommMonoidWithZero N] :
    CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver N) ≫
        (spmSphericalTensorIso M N).hom =
      spmSphericalMap (MonoidWithZeroSmash.smashInl M N) :=
  CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm _ _ _ _

@[simp, grind =] lemma tensorInr_comp_spmSphericalTensorIso_hom (M N : Type u)
    [CommMonoidWithZero M] [CommMonoidWithZero N] :
    CommSAlgebraOver.tensorInr (spmSphericalOver M) (spmSphericalOver N) ≫
        (spmSphericalTensorIso M N).hom =
      spmSphericalMap (MonoidWithZeroSmash.smashInr M N) :=
  CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm _ _ _ _

end SpmSphericalAlgebras

section HopfCoproductAndConvolution

/-- Diagonal homomorphism $M \to^{*_0} M \wedge M$ sending $m \mapsto m \wedge m$. -/
noncomputable def MonoidWithZeroSmash.diagHom (M : Type u) [MonoidWithZero M] :
    M →*₀ MonoidWithZeroSmash M M where
  toFun m := MonoidWithZeroSmash.smashMk m m
  map_zero' := MonoidWithZeroSmash.smashMk_zero_left 0
  map_one' := MonoidWithZeroSmash.smashMk_one_one
  map_mul' m₁ m₂ := (MonoidWithZeroSmash.smashMk_mul_smashMk m₁ m₂ m₁ m₂).symm

@[simp, grind =] lemma MonoidWithZeroSmash.diagHom_apply (M : Type u) [MonoidWithZero M] (m : M) :
    MonoidWithZeroSmash.diagHom M m = MonoidWithZeroSmash.smashMk m m := rfl

/-- Canonical Hopf coproduct
$\Delta_M : \mathbb{S}[\pm 1][M] \longrightarrow
\mathbb{S}[\pm 1][M] \otimes_{\mathbb{S}[\pm 1]} \mathbb{S}[\pm 1][M]$ induced by the diagonal
$m \mapsto m \wedge m$. -/
noncomputable def spmSphericalCoproduct (M : Type u) [CommMonoidWithZero M] :
    spmSphericalOver M ⟶ (spmSphericalOver M).tensor (spmSphericalOver M) :=
  spmSphericalMap (MonoidWithZeroSmash.diagHom M) ≫ (spmSphericalTensorIso M M).inv

/-- Pointwise convolution multiplication on `spmSphericalOver M ⟶ A` induced by
`spmSphericalCoproduct`. -/
noncomputable def spmPointConvMul (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ₁ φ₂ : spmSphericalOver M ⟶ A) :
    spmSphericalOver M ⟶ A :=
  spmSphericalCoproduct M ≫
    (CommSAlgebraOver.tensorHomEquiv (spmSphericalOver M) (spmSphericalOver M) A).symm (φ₁, φ₂)

/-- Under `spmSphericalHomEquiv`, convolution multiplication `spmPointConvMul` agrees with
pointwise multiplication of `MonoidWithZeroHom`s into $A(1_+)$. -/
theorem spmPointConvMul_homEquiv (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ₁ φ₂ : spmSphericalOver M ⟶ A) (m : M) :
    spmSphericalHomEquiv M A (spmPointConvMul M A φ₁ φ₂) m =
      spmSphericalHomEquiv M A φ₁ m * spmSphericalHomEquiv M A φ₂ m := by
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  let ψ := (CommSAlgebraOver.tensorHomEquiv (spmSphericalOver M) (spmSphericalOver M) A).symm
    (φ₁, φ₂)
  have hcomp : (spmSphericalTensorIso M M).inv ≫ ψ =
      (spmSphericalHomEquiv (MonoidWithZeroSmash M M) A).symm
        (MonoidWithZeroSmash.liftHom (spmSphericalHomEquiv M A φ₁)
          (spmSphericalHomEquiv M A φ₂)) := by
    apply (spmSphericalHomEquiv (MonoidWithZeroSmash M M) A).injective
    rw [Equiv.apply_symm_apply]
    apply (MonoidWithZeroSmash.liftHomEquiv M M A.toSAlgebra.Obj1).injective
    rw [MonoidWithZeroSmash.liftHomEquiv_apply, MonoidWithZeroSmash.liftHomEquiv_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [MonoidWithZeroSmash.liftHom_comp_smashInl, ← spmSphericalHomEquiv_comp_left,
        ← tensorInl_comp_spmSphericalTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
      dsimp only [ψ]; rw [CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm]
    · dsimp only
      rw [MonoidWithZeroSmash.liftHom_comp_smashInr, ← spmSphericalHomEquiv_comp_left,
        ← tensorInr_comp_spmSphericalTensorIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
      dsimp only [ψ]; rw [CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm]
  change spmSphericalHomEquiv M A
      ((spmSphericalMap (MonoidWithZeroSmash.diagHom M) ≫ (spmSphericalTensorIso M M).inv) ≫ ψ) m =
    _
  rw [Category.assoc, hcomp, spmSphericalHomEquiv_comp_left, Equiv.apply_symm_apply,
    MonoidWithZeroHom.comp_apply, MonoidWithZeroSmash.diagHom_apply,
    MonoidWithZeroSmash.liftHom_smashMk]

/-- Commutative semigroup structure on `spmSphericalOver M ⟶ A` induced by `spmPointConvMul`. -/
@[instance_reducible]
noncomputable def spmPointConvCommSemigroup (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) : CommSemigroup (spmSphericalOver M ⟶ A) where
  mul := spmPointConvMul M A
  mul_assoc φ₁ φ₂ φ₃ := by
    apply (spmSphericalHomEquiv M A).injective; ext m
    change (spmSphericalHomEquiv M A
        (spmPointConvMul M A (spmPointConvMul M A φ₁ φ₂) φ₃) m).val =
      (spmSphericalHomEquiv M A (spmPointConvMul M A φ₁ (spmPointConvMul M A φ₂ φ₃)) m).val
    simp only [spmPointConvMul_homEquiv, mul_assoc]
  mul_comm φ₁ φ₂ := by
    let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    apply (spmSphericalHomEquiv M A).injective; ext m
    change (spmSphericalHomEquiv M A (spmPointConvMul M A φ₁ φ₂) m).val =
      (spmSphericalHomEquiv M A (spmPointConvMul M A φ₂ φ₁) m).val
    simp only [spmPointConvMul_homEquiv, mul_comm]

/-- Canonical convolution identity morphism $\mathbb{S}[\pm 1][M] \longrightarrow A$ when $M$ is
nontrivial with no zero divisors, sending $0 \mapsto 0$ and every $m \neq 0$ to $1$. -/
noncomputable def spmPointConvOne (M : Type u) [CommMonoidWithZero M] [Nontrivial M]
    [NoZeroDivisors M] (A : CommSAlgebraOver spmSAlgebraU.{u}) : spmSphericalOver M ⟶ A := by
  classical
  exact (spmSphericalHomEquiv M A).symm
    { toFun := fun m ↦ if m = 0 then 0 else 1
      map_zero' := ite_eq_left rfl
      map_one' := ite_eq_right one_ne_zero
      map_mul' := fun x y ↦ by split_ifs <;> simp_all }

@[simp, grind =] lemma spmPointConvOne_homEquiv_of_ne_zero (M : Type u) [CommMonoidWithZero M]
    [Nontrivial M] [NoZeroDivisors M] (A : CommSAlgebraOver spmSAlgebraU.{u}) {m : M}
    (hm : m ≠ 0) :
    spmSphericalHomEquiv M A (spmPointConvOne M A) m = 1 := by
  classical
  dsimp only [spmPointConvOne]; rw [Equiv.apply_symm_apply]; exact ite_eq_right hm

/-- Commutative monoid structure on `spmSphericalOver M ⟶ A` under `[Nontrivial M]` and
`[NoZeroDivisors M]`. -/
@[instance_reducible]
noncomputable def spmPointConvCommMonoid (M : Type u) [CommMonoidWithZero M] [Nontrivial M]
    [NoZeroDivisors M] (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    CommMonoid (spmSphericalOver M ⟶ A) where
  toCommSemigroup := spmPointConvCommSemigroup M A
  one := spmPointConvOne M A
  one_mul φ := by
    apply (spmSphericalHomEquiv M A).injective; ext m
    change (spmSphericalHomEquiv M A (spmPointConvMul M A (spmPointConvOne M A) φ) m).val =
      (spmSphericalHomEquiv M A φ m).val
    rw [spmPointConvMul_homEquiv]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [spmPointConvOne_homEquiv_of_ne_zero M A hm, one_mul]
  mul_one φ := by
    apply (spmSphericalHomEquiv M A).injective; ext m
    change (spmSphericalHomEquiv M A (spmPointConvMul M A φ (spmPointConvOne M A)) m).val =
      (spmSphericalHomEquiv M A φ m).val
    rw [spmPointConvMul_homEquiv]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [spmPointConvOne_homEquiv_of_ne_zero M A hm, mul_one]

/-- Pointwise inverse morphism on `spmSphericalOver M ⟶ A` when $M$ is a `CommGroupWithZero`,
sending $m \mapsto \varphi(m^{-1})$. -/
noncomputable def spmPointConvInv (M : Type u) [CommGroupWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ : spmSphericalOver M ⟶ A) :
    spmSphericalOver M ⟶ A :=
  (spmSphericalHomEquiv M A).symm
    { toFun := fun m ↦ spmSphericalHomEquiv M A φ m⁻¹
      map_zero' := by rw [inv_zero, map_zero]
      map_one' := by rw [inv_one, map_one]
      map_mul' := fun x y ↦ by rw [mul_inv, map_mul] }

/-- Commutative group structure on `spmSphericalOver M ⟶ A` when $M$ is a `CommGroupWithZero`. -/
@[instance_reducible]
noncomputable def spmPointConvCommGroup (M : Type u) [CommGroupWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) : CommGroup (spmSphericalOver M ⟶ A) where
  toCommMonoid := spmPointConvCommMonoid M A
  inv := spmPointConvInv M A
  inv_mul_cancel φ := by
    apply (spmSphericalHomEquiv M A).injective; ext m
    change (spmSphericalHomEquiv M A (spmPointConvMul M A (spmPointConvInv M A φ) φ) m).val =
      (spmSphericalHomEquiv M A (spmPointConvOne M A) m).val
    rw [spmPointConvMul_homEquiv]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [spmPointConvOne_homEquiv_of_ne_zero M A hm]
      have hinv : spmSphericalHomEquiv M A (spmPointConvInv M A φ) m =
          spmSphericalHomEquiv M A φ m⁻¹ := by
        dsimp only [spmPointConvInv]; rw [Equiv.apply_symm_apply]; rfl
      rw [hinv, ← map_mul, inv_mul_cancel₀ hm, map_one]

/-- Sharpness counterexample (`NoZeroDivisors` necessary): on `M = ZMod 2 × ZMod 2` over
`emCommSAlgebraOverSpm ℤ`, the convolution semigroup `spmPointConvMul` admits no two-sided
identity. -/
theorem not_exists_twoSided_id_zmodTwoProd :
    ¬ ∃ e : spmSphericalOver (ZMod 2 × ZMod 2) ⟶ emCommSAlgebraOverSpm ℤ,
      ∀ φ : spmSphericalOver (ZMod 2 × ZMod 2) ⟶ emCommSAlgebraOverSpm ℤ,
        spmPointConvMul (ZMod 2 × ZMod 2) (emCommSAlgebraOverSpm ℤ) e φ = φ := by
  rintro ⟨e, he⟩
  have hmul_zmod : ∀ x y : ZMod 2,
      (if x * y = 0 then (0 : ℤ) else 1) = (if x = 0 then 0 else 1) * (if y = 0 then 0 else 1) := by
    decide
  let f₁ : (ZMod 2 × ZMod 2) →*₀ ℤ :=
    { toFun := fun p ↦ if p.1 = 0 then 0 else 1
      map_zero' := rfl
      map_one' := by decide
      map_mul' := fun a b ↦ hmul_zmod a.1 b.1 }
  let f₂ : (ZMod 2 × ZMod 2) →*₀ ℤ :=
    { toFun := fun p ↦ if p.2 = 0 then 0 else 1
      map_zero' := rfl
      map_one' := by decide
      map_mul' := fun a b ↦ hmul_zmod a.2 b.2 }
  let g := spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ e
  have hconv (f : (ZMod 2 × ZMod 2) →*₀ ℤ) (p : ZMod 2 × ZMod 2) : g p * f p = f p := by
    have h := congrArg (fun ψ ↦ spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ ψ p)
      (he ((spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ).symm f))
    rw [spmSphericalEmHomEquiv_apply, spmPointConvMul_homEquiv] at h
    have hmul : emObj1Equiv ℤ
          (spmSphericalHomEquiv (ZMod 2 × ZMod 2) (emCommSAlgebraOverSpm ℤ) e p *
            spmSphericalHomEquiv (ZMod 2 × ZMod 2) (emCommSAlgebraOverSpm ℤ)
              ((spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ).symm f) p) =
        g p * f p := by
      let a : (emSAlgebra ℤ).Obj1 :=
        spmSphericalHomEquiv (ZMod 2 × ZMod 2) (emCommSAlgebraOverSpm ℤ) e p
      let b : (emSAlgebra ℤ).Obj1 :=
        spmSphericalHomEquiv (ZMod 2 × ZMod 2) (emCommSAlgebraOverSpm ℤ)
          ((spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ).symm f) p
      have hm : emObj1Equiv ℤ (a * b) = emObj1Equiv ℤ a * emObj1Equiv ℤ b :=
        (emObj1Equiv ℤ).map_mul a b
      have hrf : emObj1Equiv ℤ b = f p := by
        change spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ
          ((spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ).symm f) p = f p
        rw [Equiv.apply_symm_apply]
      exact hm.trans (by rw [hrf]; rfl)
    have hrhs : spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ
        ((spmSphericalEmHomEquiv (ZMod 2 × ZMod 2) ℤ).symm f) p = f p := by
      rw [Equiv.apply_symm_apply]
    exact hmul.symm.trans (h.trans hrhs)
  have h1 : g (1, 0) = 1 := by
    have := hconv f₁ (1, 0)
    have hf1 : f₁ (1, 0) = 1 := by change (if (1 : ZMod 2) = 0 then (0 : ℤ) else 1) = 1; decide
    rwa [hf1, mul_one] at this
  have h2 : g (0, 1) = 1 := by
    have := hconv f₂ (0, 1)
    have hf2 : f₂ (0, 1) = 1 := by change (if (1 : ZMod 2) = 0 then (0 : ℤ) else 1) = 1; decide
    rwa [hf2, mul_one] at this
  have hmul : g ((1, 0) * (0, 1)) = 1 := by rw [g.map_mul, h1, h2, mul_one]
  have hzero : ((1 : ZMod 2), (0 : ZMod 2)) * (0, 1) = 0 := by decide
  rw [hzero, g.map_zero] at hmul
  exact zero_ne_one hmul

/-- Sharpness counterexample (`Nontrivial` necessary): on `M = PUnit` over
`emCommSAlgebraOverSpm ℤ`, the morphism type is empty, hence no two-sided identity exists. -/
theorem not_exists_twoSided_id_punit :
    ¬ ∃ e : spmSphericalOver PUnit.{1} ⟶ emCommSAlgebraOverSpm ℤ,
      ∀ φ : spmSphericalOver PUnit.{1} ⟶ emCommSAlgebraOverSpm ℤ,
        spmPointConvMul PUnit.{1} (emCommSAlgebraOverSpm ℤ) e φ = φ := by
  rintro ⟨e, _⟩
  let g := spmSphericalEmHomEquiv PUnit.{1} ℤ e
  have h := (g.map_zero.symm.trans (congrArg g (rfl : (0 : PUnit.{1}) = 1))).trans g.map_one
  exact zero_ne_one h

end HopfCoproductAndConvolution

section OddFrobenius

/-- Odd Frobenius endomorphism $F_n : \mathbb{S}[\pm 1][M] \longrightarrow \mathbb{S}[\pm 1][M]$
acting on scalars by $x \mapsto x^n$ for odd $n \in \mathbb{N}$. -/
noncomputable def spmSphericalFrobenius (M : Type u) [CommMonoidWithZero M] (n : ℕ) (hn : Odd n) :
    spmSphericalOver M ⟶ spmSphericalOver M :=
  spmSphericalMap (powMonoidWithZeroHom (show n ≠ 0 by rintro rfl; exact Nat.not_odd_zero hn))

@[simp, grind =] lemma spmSphericalFrobenius_app_mk (M : Type u) [CommMonoidWithZero M]
    (n : ℕ) (hn : Odd n) {k : ℕ} (c : SignType) (m : M) (i : Fin (k + 1)) :
    (spmSphericalFrobenius M n hn).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk c (m ^ n)) i := by
  dsimp only [spmSphericalFrobenius]
  rw [spmSphericalMap_app_mk, powMonoidWithZeroHom_apply]

/-- The odd Frobenius endomorphism at $n = 1$ is the identity. -/
@[simp, grind =] theorem spmSphericalFrobenius_one (M : Type u) [CommMonoidWithZero M] :
    spmSphericalFrobenius M 1 odd_one = 𝟙 (spmSphericalOver M) :=
  CommSAlgebraOver.hom_ext fun k x ↦ by
    obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
    change (spmSphericalFrobenius M 1 odd_one).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i
    rw [spmSphericalFrobenius_app_mk, pow_one]

/-- Multiplicativity of odd Frobenius endomorphisms: $F_{m n} = F_m \circ F_n$. -/
@[simp, grind =] theorem spmSphericalFrobenius_mul (M : Type u) [CommMonoidWithZero M]
    {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    spmSphericalFrobenius M (m * n) (hm.mul hn) =
      spmSphericalFrobenius M m hm ≫ spmSphericalFrobenius M n hn :=
  CommSAlgebraOver.hom_ext fun k x ↦ by
    obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨c, a, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
    change (spmSphericalFrobenius M (m * n) (hm.mul hn)).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c a) i) =
      (spmSphericalFrobenius M n hn).toHom.toHom.app k
        ((spmSphericalFrobenius M m hm).toHom.toHom.app k
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk c a) i))
    rw [spmSphericalFrobenius_app_mk, spmSphericalFrobenius_app_mk,
      spmSphericalFrobenius_app_mk, pow_mul]

/-- Negative sharpness witness: squaring on `spmSAlgebraU` sends `spmSAlgebraUEps` to $1$, which
differs from `spmSAlgebraUEps`, so no $\mathbb{S}[\pm 1]$-algebra endomorphism can act as
squaring on level $1$. -/
theorem not_exists_sq_spmSAlgebraU_endomorphism :
    ¬ ∃ φ : spmBaseOver.{u} ⟶ spmBaseOver.{u},
      ∀ x : spmSAlgebraU.{u}.Obj1, φ.toHom.toObj1Hom x = x * x := by
  rintro ⟨φ, hφ⟩
  have h1 : φ = 𝟙 spmBaseOver.{u} := by
    rw [spmBaseOver_hom_eq_initialHom spmBaseOver.{u} φ]
    exact (spmBaseOver_hom_eq_initialHom spmBaseOver.{u} (𝟙 spmBaseOver.{u})).symm
  have heps := hφ ⟨spmSAlgebraUEps.{u}⟩
  have hid : φ.toHom.toObj1Hom ⟨spmSAlgebraUEps.{u}⟩ = ⟨spmSAlgebraUEps.{u}⟩ := by
    rw [h1]; rfl
  have hEq : (⟨spmSAlgebraUEps.{u}⟩ : spmSAlgebraU.{u}.Obj1) = 1 :=
    hid.symm.trans (heps.trans spmSAlgebraUEps_obj1_sq)
  have hval := congrArg (fun y : spmSAlgebraU.{u}.Obj1 ↦ y.val.down) hEq
  exact (by decide : SpmElem.neg (0 : Fin 1) ≠ SpmElem.pos 0) hval

end OddFrobenius

end SegalGammaSet
