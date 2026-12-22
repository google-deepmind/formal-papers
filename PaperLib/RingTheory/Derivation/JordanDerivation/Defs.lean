module

public import PaperLib.RingTheory.Derivation.HigherDerivation
public import Mathlib.Algebra.Ring.CentroidHom
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# Jordan Derivations, Centralizers, Commuting Maps, and Generalized Jordan Derivations

This module develops the foundational hierarchy of additive maps on rings and non-associative or
non-unital semirings underlying Jordan derivations, centralizers, and commuting maps:

1. **Ring derivations and Jordan derivations** (`PaperLib.AddMonoidHom.IsRingDerivation`,
   `PaperLib.AddMonoidHom.IsJordanDerivation`, `PaperLib.AddMonoidHom.innerDerivation`):
   binary and square Leibniz predicates, bridges to `TauCeti.BimoduleDerivation` and `Derivation`,
   anticommutator polarization, vanishing on `1`, additive closure, `RingEquiv` transport
   (`PaperLib.AddMonoidHom.conj`), and inner derivations `x ↦ a * x - x * a`.
2. **Centralizers and Jordan centralizers** (`PaperLib.AddMonoidHom.IsLeftCentralizer`,
   `PaperLib.AddMonoidHom.IsRightCentralizer`, `PaperLib.AddMonoidHom.toCentroidHom`,
   `PaperLib.AddMonoidHom.IsJordanLeftCentralizer`,
   `PaperLib.AddMonoidHom.IsJordanRightCentralizer`):
   left/right and Jordan left/right centralizers, bundling into `CentroidHom`, anticommutator
   polarization, and unital characterizations `g x = g 1 * x` and `g x = x * g 1`.
3. **Generalized Jordan derivations** (`PaperLib.AddMonoidHom.IsGeneralizedJordanDerivation`,
   `PaperLib.AddMonoidHom.IsGeneralizedJordanDerivationMap`):
   additive maps `D` paired with a Jordan derivation `d` satisfying `D (x * x) = D x * x + x * d x`,
   polarized anticommutator formula, additive closure, and `RingEquiv` transport.
4. **Centralizing and commuting maps** (`PaperLib.AddMonoidHom.IsCentralizingMap`,
   `PaperLib.AddMonoidHom.IsCommutingMap`):
   maps whose commutators `⁅F x, x⁆` lie in `Set.center R` or vanish (`Commute (F x) x`), polarized
   commutator/anticommutator identities, and centrality of `F 1` on unital rings.
5. **Commuting Jordan structures and unital decomposition**
   (`PaperLib.AddMonoidHom.IsCommutingJordanDerivation`,
   `PaperLib.AddMonoidHom.IsCommutingJordanLeftCentralizer`,
   `PaperLib.AddMonoidHom.IsCommutingGeneralizedJordanDerivation`,
   `PaperLib.AddMonoidHom.IsCommutingGeneralizedJordanDerivationMap`):
   on any unital ring `R`, without `2`-torsion-freeness or primeness assumptions, every commuting
   generalized Jordan derivation `D` with associated Jordan derivation `d` satisfies
   `D 1 ∈ Subring.center R`, `D x = D 1 * x + d x`, and forces `d` itself to be a commuting Jordan
   derivation (`IsCommutingGeneralizedJordanDerivation.isCommutingJordanDerivation_right`).
6. **Jordan higher derivations** (`PaperLib.AddMonoidHom.IsJordanHigherDerivation`,
   `PaperLib.AddMonoidHom.IsCommutingJordanHigherDerivation`):
   sequences `d : ℕ → R →+ R` with `d 0 = id` and `d n (x * x) = ∑ k ≤ n, d (n - k) x * d k x`,
   bridge from normalized `Algebra.HigherDerivation`, minimal-nonzero-degree reduction to ordinary
   (commuting) Jordan derivations, and strong-induction vanishing.
7. **Hosseini–Jing identities and characteristic-`2` sharpness benchmarks**:
   square, anticommutator, and `2`-torsion-free triple-product identities `d (x * y * x)` for
   commuting Jordan derivations, together with concrete matrix, rational polynomial, and
   `(ZMod 2)[X]` benchmarks demonstrating nontriviality and sharpness of `2`-torsion-freeness.

## Main declarations

- `PaperLib.AddMonoidHom.conj`, `PaperLib.AddMonoidHom.IsRingDerivation`,
  `PaperLib.AddMonoidHom.IsRingDerivation.toBimoduleDerivation`,
  `PaperLib.AddMonoidHom.IsRingDerivation.toDerivation`,
  `PaperLib.AddMonoidHom.IsJordanDerivation`, `PaperLib.AddMonoidHom.innerDerivation`
- `PaperLib.AddMonoidHom.IsLeftCentralizer`, `PaperLib.AddMonoidHom.IsRightCentralizer`,
  `PaperLib.AddMonoidHom.toCentroidHom`, `PaperLib.AddMonoidHom.IsJordanLeftCentralizer`,
  `PaperLib.AddMonoidHom.IsJordanRightCentralizer`
- `PaperLib.AddMonoidHom.IsGeneralizedJordanDerivation`,
  `PaperLib.AddMonoidHom.IsGeneralizedJordanDerivationMap`
- `PaperLib.AddMonoidHom.IsCentralizingMap`, `PaperLib.AddMonoidHom.IsCommutingMap`
- `PaperLib.AddMonoidHom.IsCommutingJordanDerivation`,
  `PaperLib.AddMonoidHom.IsCommutingJordanLeftCentralizer`,
  `PaperLib.AddMonoidHom.IsCommutingGeneralizedJordanDerivation`,
  `PaperLib.AddMonoidHom.IsCommutingGeneralizedJordanDerivationMap`,
  `PaperLib.AddMonoidHom.IsCommutingGeneralizedJordanDerivation.apply_eq_map_one_mul_add`,
  `PaperLib.AddMonoidHom.IsCommutingGeneralizedJordanDerivation.isCommutingJordanDerivation_right`
- `PaperLib.AddMonoidHom.IsJordanHigherDerivation`,
  `PaperLib.AddMonoidHom.IsCommutingJordanHigherDerivation`,
  `PaperLib.Algebra.HigherDerivation.IsNormalized.isCommutingJordanHigherDerivation`
- `PaperLib.AddMonoidHom.IsCommutingJordanDerivation.map_mul_mul_self_left`,
  `PaperLib.AddMonoidHom.IsCommutingJordanDerivation.map_mul_mul_self_right`,
  `PaperLib.AddMonoidHom.IsCommutingJordanDerivation.map_mul_mul_self_eq_left`,
  `PaperLib.AddMonoidHom.IsCommutingJordanDerivation.map_mul_mul_self_eq_right`
- `PaperLib.AddMonoidHom.charTwoCoeffThreeHom`,
  `PaperLib.AddMonoidHom.isCommutingJordanDerivation_charTwoCoeffThreeHom`,
  `PaperLib.AddMonoidHom.charTwoCoeffThreeHom_triple_counterexample`

## References

* Sk Aziz, Om Prakash, Arindam Ghosh, *Commuting Jordan derivations over a Ring with
  idempotents*, arXiv:2412.09300 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace PaperLib.AddMonoidHom

/-! ### Conjugation of additive endomorphisms -/

section Conj
variable {R S : Type*} [AddZeroClass R] [AddZeroClass S]
/-- Conjugation of `f : R →+ R` across `e : R ≃+ S`, sending `y ↦ e (f (e.symm y))`. -/
@[expose] def conj (e : R ≃+ S) (f : R →+ R) : S →+ S :=
  e.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)
theorem conj_def (e : R ≃+ S) (f : R →+ R) :
    conj e f = e.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom) := rfl
@[simp, grind =] theorem conj_apply (e : R ≃+ S) (f : R →+ R) (y : S) :
    conj e f y = e (f (e.symm y)) := rfl
@[simp] theorem conj_refl (f : R →+ R) : conj (.refl R) f = f := by ext; rfl
@[simp] theorem conj_symm_conj (e : R ≃+ S) (f : R →+ R) : conj e.symm (conj e f) = f := by
  ext; simp
end Conj

section ConjAddCommMonoid
variable {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
@[simp] theorem conj_zero (e : R ≃+ S) : conj e (0 : R →+ R) = 0 := by ext; simp
@[simp] theorem conj_add (e : R ≃+ S) (f g : R →+ R) :
    conj e (f + g) = conj e f + conj e g := by
  ext; simp
private lemma nsmul_closed {P : (R →+ R) → Prop} (h0 : P 0)
    (hadd : ∀ {f g}, P f → P g → P (f + g)) {f : R →+ R} (hf : P f) (n : ℕ) : P (n • f) := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [succ_nsmul]; exact hadd ih hf
end ConjAddCommMonoid

section ConjAddCommGroup
variable {R : Type*} [AddCommGroup R]
private lemma zsmul_closed {P : (R →+ R) → Prop} (h0 : P 0)
    (hadd : ∀ {f g}, P f → P g → P (f + g)) (hneg : ∀ {f}, P f → P (-f)) {f : R →+ R} (hf : P f)
    (z : ℤ) : P (z • f) := by
  cases z with
  | ofNat n => simpa using nsmul_closed h0 hadd hf n
  | negSucc n => simpa [negSucc_zsmul] using hneg (nsmul_closed h0 hadd hf (n + 1))
end ConjAddCommGroup

/-! ### 1. Ring derivations and Jordan derivations -/

section RingAndJordanDerivations

section NonUnitalNonAssocSemiring
variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- An additive map `d : R →+ R` is a *ring derivation* if `d (x * y) = d x * y + x * d y`. -/
@[expose] def IsRingDerivation (d : R →+ R) : Prop :=
  ∀ x y : R, d (x * y) = d x * y + x * d y
theorem isRingDerivation_def (d : R →+ R) :
    IsRingDerivation d = ∀ x y : R, d (x * y) = d x * y + x * d y := rfl
@[grind =] theorem isRingDerivation_iff {d : R →+ R} :
    IsRingDerivation d ↔ ∀ x y : R, d (x * y) = d x * y + x * d y := Iff.rfl
theorem IsRingDerivation.map_mul {d : R →+ R} (hd : IsRingDerivation d) (x y : R) :
    d (x * y) = d x * y + x * d y := hd x y
theorem IsRingDerivation.zero : IsRingDerivation (0 : R →+ R) := fun _ _ ↦ by simp
theorem IsRingDerivation.add {d₁ d₂ : R →+ R}
    (h₁ : IsRingDerivation d₁) (h₂ : IsRingDerivation d₂) : IsRingDerivation (d₁ + d₂) :=
  fun x y ↦ by
    simp only [_root_.AddMonoidHom.add_apply, h₁ x y, h₂ x y, add_mul, mul_add]; abel
theorem IsRingDerivation.nsmul {d : R →+ R} (hd : IsRingDerivation d) (n : ℕ) :
    IsRingDerivation (n • d) := nsmul_closed .zero .add hd n
theorem IsRingDerivation.conj {d : R →+ R} (hd : IsRingDerivation d) (e : R ≃+* S) :
    IsRingDerivation (conj e.toAddEquiv d) := fun x y ↦ by
  change e (d (e.symm (x * y))) = e (d (e.symm x)) * y + x * e (d (e.symm y))
  rw [_root_.map_mul, hd, map_add, _root_.map_mul, _root_.map_mul, e.apply_symm_apply,
    e.apply_symm_apply]

/-- An additive map `d : R →+ R` is a *Jordan derivation* if `d (x * x) = d x * x + x * d x`. -/
@[expose] def IsJordanDerivation (d : R →+ R) : Prop :=
  ∀ x : R, d (x * x) = d x * x + x * d x
theorem isJordanDerivation_def (d : R →+ R) :
    IsJordanDerivation d = ∀ x : R, d (x * x) = d x * x + x * d x := rfl
@[grind =] theorem isJordanDerivation_iff {d : R →+ R} :
    IsJordanDerivation d ↔ ∀ x : R, d (x * x) = d x * x + x * d x := Iff.rfl
theorem IsJordanDerivation.map_mul_self {d : R →+ R} (hd : IsJordanDerivation d) (x : R) :
    d (x * x) = d x * x + x * d x := hd x
/-- Every ring derivation is a Jordan derivation. -/
theorem IsRingDerivation.isJordanDerivation {d : R →+ R} (hd : IsRingDerivation d) :
    IsJordanDerivation d := fun x ↦ hd x x
theorem IsJordanDerivation.zero : IsJordanDerivation (0 : R →+ R) := fun _ ↦ by simp
theorem IsJordanDerivation.add {d₁ d₂ : R →+ R}
    (h₁ : IsJordanDerivation d₁) (h₂ : IsJordanDerivation d₂) : IsJordanDerivation (d₁ + d₂) :=
  fun x ↦ by simp only [_root_.AddMonoidHom.add_apply, h₁ x, h₂ x, add_mul, mul_add]; abel
theorem IsJordanDerivation.nsmul {d : R →+ R} (hd : IsJordanDerivation d) (n : ℕ) :
    IsJordanDerivation (n • d) := nsmul_closed .zero .add hd n
theorem IsJordanDerivation.conj {d : R →+ R} (hd : IsJordanDerivation d) (e : R ≃+* S) :
    IsJordanDerivation (conj e.toAddEquiv d) := fun x ↦ by
  change e (d (e.symm (x * x))) = e (d (e.symm x)) * x + x * e (d (e.symm x))
  rw [map_mul, hd, map_add, map_mul, map_mul, e.apply_symm_apply]
end NonUnitalNonAssocSemiring

section Semiring
variable {R : Type*} [Semiring R]
theorem isJordanDerivation_iff_sq {d : R →+ R} :
    IsJordanDerivation d ↔ ∀ x : R, d (x ^ 2) = d x * x + x * d x := by
  simp [IsJordanDerivation, sq]
theorem IsJordanDerivation.map_sq {d : R →+ R} (hd : IsJordanDerivation d) (x : R) :
    d (x ^ 2) = d x * x + x * d x := by rw [sq, hd x]
end Semiring

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]
theorem IsRingDerivation.neg {d : R →+ R} (hd : IsRingDerivation d) : IsRingDerivation (-d) :=
  fun x y ↦ by simp only [_root_.AddMonoidHom.neg_apply, hd x y, neg_mul, mul_neg]; abel
theorem IsRingDerivation.sub {d₁ d₂ : R →+ R}
    (h₁ : IsRingDerivation d₁) (h₂ : IsRingDerivation d₂) : IsRingDerivation (d₁ - d₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsRingDerivation.zsmul {d : R →+ R} (hd : IsRingDerivation d) (z : ℤ) :
    IsRingDerivation (z • d) := zsmul_closed .zero .add .neg hd z
theorem IsJordanDerivation.neg {d : R →+ R} (hd : IsJordanDerivation d) :
    IsJordanDerivation (-d) :=
  fun x ↦ by simp only [_root_.AddMonoidHom.neg_apply, hd x, neg_mul, mul_neg]; abel
theorem IsJordanDerivation.sub {d₁ d₂ : R →+ R}
    (h₁ : IsJordanDerivation d₁) (h₂ : IsJordanDerivation d₂) : IsJordanDerivation (d₁ - d₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsJordanDerivation.zsmul {d : R →+ R} (hd : IsJordanDerivation d) (z : ℤ) :
    IsJordanDerivation (z • d) := zsmul_closed .zero .add .neg hd z

private lemma map_anticommutator_of_map_mul_self (f : R →+ R) (B : R → R → R)
    (hsq : ∀ x : R, f (x * x) = B x x)
    (haddL : ∀ x₁ x₂ y : R, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (haddR : ∀ x y₁ y₂ : R, B x (y₁ + y₂) = B x y₁ + B x y₂) (x y : R) :
    f (x * y + y * x) = B x y + B y x := by
  have hxy := hsq (x + y)
  have hexp : (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by
    simp only [mul_add, add_mul]; abel
  rw [hexp, map_add, map_add, hsq x, hsq y, haddL, haddR, haddR] at hxy
  have hsub : f (x * y + y * x) - (B x y + B y x) = 0 := by
    have h := sub_eq_zero.mpr hxy; abel_nf at h ⊢; exact h
  exact sub_eq_zero.mp hsub

/-- Polarization of the Jordan Leibniz rule on any non-unital, non-associative ring:
`d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x`. -/
theorem IsJordanDerivation.map_mul_add_mul {d : R →+ R} (hd : IsJordanDerivation d) (x y : R) :
    d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x := by
  simpa [add_assoc] using map_anticommutator_of_map_mul_self d (fun u v ↦ d u * v + u * d v) hd
    (fun x₁ x₂ v ↦ by simp only [map_add, add_mul]; abel)
    (fun u y₁ y₂ ↦ by simp only [map_add, mul_add]; abel) x y
end NonUnitalNonAssocRing

section NonUnitalRing
variable {R : Type*} [NonUnitalRing R]
/-- The *inner derivation* on `R` determined by `a : R`, sending `x ↦ a * x - x * a`. -/
@[expose] def innerDerivation (a : R) : R →+ R where
  toFun x := a * x - x * a
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]; abel
theorem innerDerivation_def (a x : R) : innerDerivation a x = a * x - x * a := rfl
@[simp, grind =] theorem innerDerivation_apply (a x : R) :
    innerDerivation a x = a * x - x * a := rfl
/-- Every inner derivation `x ↦ a * x - x * a` is a ring derivation. -/
theorem isRingDerivation_innerDerivation (a : R) : IsRingDerivation (innerDerivation a) :=
  fun x y ↦ by simp only [innerDerivation_apply, sub_mul, mul_sub, mul_assoc]; abel
/-- Every inner derivation `x ↦ a * x - x * a` is a Jordan derivation. -/
theorem isJordanDerivation_innerDerivation (a : R) : IsJordanDerivation (innerDerivation a) :=
  (isRingDerivation_innerDerivation a).isJordanDerivation
end NonUnitalRing

section Ring
variable {R : Type*} [Ring R]
/-- Every Jordan derivation on a unital ring vanishes on `1`. -/
theorem IsJordanDerivation.map_one {d : R →+ R} (hd : IsJordanDerivation d) : d 1 = 0 := by
  have h1 := hd 1; rw [mul_one, mul_one, one_mul] at h1; exact left_eq_add.mp h1
/-- Every ring derivation on a unital ring vanishes on `1`. -/
theorem IsRingDerivation.map_one {d : R →+ R} (hd : IsRingDerivation d) : d 1 = 0 :=
  hd.isJordanDerivation.map_one
/-- Bundle a ring derivation `d : R →+ R` on an associative unital ring `R` as a `ℤ`-linear
bimodule derivation `TauCeti.BimoduleDerivation ℤ R R`. -/
@[expose] def IsRingDerivation.toBimoduleDerivation {d : R →+ R} (hd : IsRingDerivation d) :
    TauCeti.BimoduleDerivation ℤ R R where
  toLinearMap := d.toIntLinearMap
  map_one_eq_zero' := hd.map_one
  leibniz' x y := by
    change d (x * y) = x • d y + MulOpposite.op y • d x
    rw [hd x y, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_comm]
theorem IsRingDerivation.toBimoduleDerivation_toLinearMap {d : R →+ R} (hd : IsRingDerivation d) :
    (IsRingDerivation.toBimoduleDerivation hd : R →ₗ[ℤ] R) = d.toIntLinearMap := rfl
@[simp, grind =] theorem IsRingDerivation.toBimoduleDerivation_apply {d : R →+ R}
    (hd : IsRingDerivation d) (x : R) : IsRingDerivation.toBimoduleDerivation hd x = d x := rfl
end Ring

section CommRing
variable {R : Type*} [CommRing R]
/-- Bundle a ring derivation `d : R →+ R` on a commutative ring `R` as `Derivation ℤ R R`. -/
@[expose] def IsRingDerivation.toDerivation {d : R →+ R} (hd : IsRingDerivation d) :
    Derivation ℤ R R where
  toLinearMap := d.toIntLinearMap
  map_one_eq_zero' := hd.map_one
  leibniz' x y := by
    change d (x * y) = x • d y + y • d x
    rw [hd x y, smul_eq_mul, smul_eq_mul, mul_comm y (d x), add_comm]
theorem IsRingDerivation.toDerivation_toLinearMap {d : R →+ R} (hd : IsRingDerivation d) :
    (IsRingDerivation.toDerivation hd : R →ₗ[ℤ] R) = d.toIntLinearMap := rfl
@[simp, grind =] theorem IsRingDerivation.toDerivation_apply {d : R →+ R}
    (hd : IsRingDerivation d) (x : R) : IsRingDerivation.toDerivation hd x = d x := rfl
end CommRing

end RingAndJordanDerivations

/-! ### 2. Left/right centralizers and Jordan left/right centralizers -/

section Centralizers

section NonUnitalNonAssocSemiring
variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- An additive map `f : R →+ R` is a *left centralizer* if `f (x * y) = f x * y`. -/
@[expose] def IsLeftCentralizer (f : R →+ R) : Prop := ∀ x y : R, f (x * y) = f x * y
theorem isLeftCentralizer_def (f : R →+ R) :
    IsLeftCentralizer f = ∀ x y : R, f (x * y) = f x * y := rfl
@[grind =] theorem isLeftCentralizer_iff {f : R →+ R} :
    IsLeftCentralizer f ↔ ∀ x y : R, f (x * y) = f x * y := Iff.rfl
theorem IsLeftCentralizer.map_mul {f : R →+ R} (hf : IsLeftCentralizer f) (x y : R) :
    f (x * y) = f x * y := hf x y
theorem IsLeftCentralizer.zero : IsLeftCentralizer (0 : R →+ R) := fun _ _ ↦ by simp
theorem IsLeftCentralizer.add {f₁ f₂ : R →+ R}
    (h₁ : IsLeftCentralizer f₁) (h₂ : IsLeftCentralizer f₂) : IsLeftCentralizer (f₁ + f₂) :=
  fun x y ↦ by simp [h₁ x y, h₂ x y, add_mul]
theorem IsLeftCentralizer.nsmul {f : R →+ R} (hf : IsLeftCentralizer f) (n : ℕ) :
    IsLeftCentralizer (n • f) := nsmul_closed .zero .add hf n
theorem IsLeftCentralizer.conj {f : R →+ R} (hf : IsLeftCentralizer f) (e : R ≃+* S) :
    IsLeftCentralizer (conj e.toAddEquiv f) := fun x y ↦ by
  change e (f (e.symm (x * y))) = e (f (e.symm x)) * y
  rw [_root_.map_mul, hf, _root_.map_mul, e.apply_symm_apply]

/-- An additive map `f : R →+ R` is a *right centralizer* if `f (x * y) = x * f y`. -/
@[expose] def IsRightCentralizer (f : R →+ R) : Prop := ∀ x y : R, f (x * y) = x * f y
theorem isRightCentralizer_def (f : R →+ R) :
    IsRightCentralizer f = ∀ x y : R, f (x * y) = x * f y := rfl
@[grind =] theorem isRightCentralizer_iff {f : R →+ R} :
    IsRightCentralizer f ↔ ∀ x y : R, f (x * y) = x * f y := Iff.rfl
theorem IsRightCentralizer.map_mul {f : R →+ R} (hf : IsRightCentralizer f) (x y : R) :
    f (x * y) = x * f y := hf x y
theorem IsRightCentralizer.zero : IsRightCentralizer (0 : R →+ R) := fun _ _ ↦ by simp
theorem IsRightCentralizer.add {f₁ f₂ : R →+ R}
    (h₁ : IsRightCentralizer f₁) (h₂ : IsRightCentralizer f₂) : IsRightCentralizer (f₁ + f₂) :=
  fun x y ↦ by simp [h₁ x y, h₂ x y, mul_add]
theorem IsRightCentralizer.nsmul {f : R →+ R} (hf : IsRightCentralizer f) (n : ℕ) :
    IsRightCentralizer (n • f) := nsmul_closed .zero .add hf n
theorem IsRightCentralizer.conj {f : R →+ R} (hf : IsRightCentralizer f) (e : R ≃+* S) :
    IsRightCentralizer (conj e.toAddEquiv f) := fun x y ↦ by
  change e (f (e.symm (x * y))) = x * e (f (e.symm y))
  rw [_root_.map_mul, hf, _root_.map_mul, e.apply_symm_apply]

/-- Bundle a left and right centralizer `f : R →+ R` into a `CentroidHom R`. -/
@[expose] def toCentroidHom (f : R →+ R)
    (hfL : IsLeftCentralizer f) (hfR : IsRightCentralizer f) : CentroidHom R := ⟨f, hfR, hfL⟩
theorem toCentroidHom_toAddMonoidHom (f : R →+ R)
    (hfL : IsLeftCentralizer f) (hfR : IsRightCentralizer f) :
    (toCentroidHom f hfL hfR : R →+ R) = f := rfl
@[simp, grind =] theorem toCentroidHom_apply (f : R →+ R)
    (hfL : IsLeftCentralizer f) (hfR : IsRightCentralizer f) (x : R) :
    toCentroidHom f hfL hfR x = f x := rfl

/-- An additive map `g : R →+ R` is a *Jordan left centralizer* if `g (x * x) = g x * x`. -/
@[expose] def IsJordanLeftCentralizer (g : R →+ R) : Prop := ∀ x : R, g (x * x) = g x * x
theorem isJordanLeftCentralizer_def (g : R →+ R) :
    IsJordanLeftCentralizer g = ∀ x : R, g (x * x) = g x * x := rfl
@[grind =] theorem isJordanLeftCentralizer_iff {g : R →+ R} :
    IsJordanLeftCentralizer g ↔ ∀ x : R, g (x * x) = g x * x := Iff.rfl
theorem IsJordanLeftCentralizer.map_mul_self {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (x : R) : g (x * x) = g x * x := hg x
/-- Every left centralizer is a Jordan left centralizer. -/
theorem IsLeftCentralizer.isJordanLeftCentralizer {f : R →+ R} (hf : IsLeftCentralizer f) :
    IsJordanLeftCentralizer f := fun x ↦ hf x x
theorem IsJordanLeftCentralizer.zero : IsJordanLeftCentralizer (0 : R →+ R) :=
  fun _ ↦ by simp
theorem IsJordanLeftCentralizer.add {g₁ g₂ : R →+ R}
    (h₁ : IsJordanLeftCentralizer g₁) (h₂ : IsJordanLeftCentralizer g₂) :
    IsJordanLeftCentralizer (g₁ + g₂) := fun x ↦ by simp [h₁ x, h₂ x, add_mul]
theorem IsJordanLeftCentralizer.nsmul {g : R →+ R} (hg : IsJordanLeftCentralizer g) (n : ℕ) :
    IsJordanLeftCentralizer (n • g) := nsmul_closed .zero .add hg n
theorem IsJordanLeftCentralizer.conj {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (e : R ≃+* S) :
    IsJordanLeftCentralizer (conj e.toAddEquiv g) := fun x ↦ by
  change e (g (e.symm (x * x))) = e (g (e.symm x)) * x
  rw [map_mul, hg, map_mul, e.apply_symm_apply]

/-- An additive map `g : R →+ R` is a *Jordan right centralizer* if `g (x * x) = x * g x`. -/
@[expose] def IsJordanRightCentralizer (g : R →+ R) : Prop := ∀ x : R, g (x * x) = x * g x
theorem isJordanRightCentralizer_def (g : R →+ R) :
    IsJordanRightCentralizer g = ∀ x : R, g (x * x) = x * g x := rfl
@[grind =] theorem isJordanRightCentralizer_iff {g : R →+ R} :
    IsJordanRightCentralizer g ↔ ∀ x : R, g (x * x) = x * g x := Iff.rfl
theorem IsJordanRightCentralizer.map_mul_self {g : R →+ R}
    (hg : IsJordanRightCentralizer g) (x : R) : g (x * x) = x * g x := hg x
/-- Every right centralizer is a Jordan right centralizer. -/
theorem IsRightCentralizer.isJordanRightCentralizer {f : R →+ R} (hf : IsRightCentralizer f) :
    IsJordanRightCentralizer f := fun x ↦ hf x x
theorem IsJordanRightCentralizer.zero : IsJordanRightCentralizer (0 : R →+ R) :=
  fun _ ↦ by simp
theorem IsJordanRightCentralizer.add {g₁ g₂ : R →+ R}
    (h₁ : IsJordanRightCentralizer g₁) (h₂ : IsJordanRightCentralizer g₂) :
    IsJordanRightCentralizer (g₁ + g₂) := fun x ↦ by simp [h₁ x, h₂ x, mul_add]
theorem IsJordanRightCentralizer.nsmul {g : R →+ R} (hg : IsJordanRightCentralizer g) (n : ℕ) :
    IsJordanRightCentralizer (n • g) := nsmul_closed .zero .add hg n
theorem IsJordanRightCentralizer.conj {g : R →+ R}
    (hg : IsJordanRightCentralizer g) (e : R ≃+* S) :
    IsJordanRightCentralizer (conj e.toAddEquiv g) := fun x ↦ by
  change e (g (e.symm (x * x))) = x * e (g (e.symm x))
  rw [map_mul, hg, map_mul, e.apply_symm_apply]
end NonUnitalNonAssocSemiring

section Semiring
variable {R : Type*} [Semiring R]
theorem isJordanLeftCentralizer_iff_sq {g : R →+ R} :
    IsJordanLeftCentralizer g ↔ ∀ x : R, g (x ^ 2) = g x * x := by
  simp [IsJordanLeftCentralizer, sq]
theorem IsJordanLeftCentralizer.map_sq {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (x : R) : g (x ^ 2) = g x * x := by rw [sq, hg x]
theorem isJordanRightCentralizer_iff_sq {g : R →+ R} :
    IsJordanRightCentralizer g ↔ ∀ x : R, g (x ^ 2) = x * g x := by
  simp [IsJordanRightCentralizer, sq]
theorem IsJordanRightCentralizer.map_sq {g : R →+ R}
    (hg : IsJordanRightCentralizer g) (x : R) : g (x ^ 2) = x * g x := by rw [sq, hg x]
end Semiring

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]
theorem IsLeftCentralizer.neg {f : R →+ R} (hf : IsLeftCentralizer f) : IsLeftCentralizer (-f) :=
  fun x y ↦ by simp [hf x y]
theorem IsLeftCentralizer.sub {f₁ f₂ : R →+ R}
    (h₁ : IsLeftCentralizer f₁) (h₂ : IsLeftCentralizer f₂) : IsLeftCentralizer (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsLeftCentralizer.zsmul {f : R →+ R} (hf : IsLeftCentralizer f) (z : ℤ) :
    IsLeftCentralizer (z • f) := zsmul_closed .zero .add .neg hf z
theorem IsRightCentralizer.neg {f : R →+ R} (hf : IsRightCentralizer f) :
    IsRightCentralizer (-f) := fun x y ↦ by simp [hf x y]
theorem IsRightCentralizer.sub {f₁ f₂ : R →+ R}
    (h₁ : IsRightCentralizer f₁) (h₂ : IsRightCentralizer f₂) : IsRightCentralizer (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsRightCentralizer.zsmul {f : R →+ R} (hf : IsRightCentralizer f) (z : ℤ) :
    IsRightCentralizer (z • f) := zsmul_closed .zero .add .neg hf z
theorem IsJordanLeftCentralizer.neg {g : R →+ R} (hg : IsJordanLeftCentralizer g) :
    IsJordanLeftCentralizer (-g) := fun x ↦ by simp [hg x]
theorem IsJordanLeftCentralizer.sub {g₁ g₂ : R →+ R}
    (h₁ : IsJordanLeftCentralizer g₁) (h₂ : IsJordanLeftCentralizer g₂) :
    IsJordanLeftCentralizer (g₁ - g₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsJordanLeftCentralizer.zsmul {g : R →+ R} (hg : IsJordanLeftCentralizer g) (z : ℤ) :
    IsJordanLeftCentralizer (z • g) := zsmul_closed .zero .add .neg hg z
theorem IsJordanRightCentralizer.neg {g : R →+ R} (hg : IsJordanRightCentralizer g) :
    IsJordanRightCentralizer (-g) := fun x ↦ by simp [hg x]
theorem IsJordanRightCentralizer.sub {g₁ g₂ : R →+ R}
    (h₁ : IsJordanRightCentralizer g₁) (h₂ : IsJordanRightCentralizer g₂) :
    IsJordanRightCentralizer (g₁ - g₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsJordanRightCentralizer.zsmul {g : R →+ R} (hg : IsJordanRightCentralizer g) (z : ℤ) :
    IsJordanRightCentralizer (z • g) := zsmul_closed .zero .add .neg hg z

/-- Polarization of a Jordan left centralizer on any non-unital, non-associative ring:
`g (x * y + y * x) = g x * y + g y * x`. -/
theorem IsJordanLeftCentralizer.map_mul_add_mul {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (x y : R) : g (x * y + y * x) = g x * y + g y * x :=
  map_anticommutator_of_map_mul_self g (fun u v ↦ g u * v) hg
    (fun x₁ x₂ v ↦ by rw [map_add, add_mul]) (fun u y₁ y₂ ↦ mul_add (g u) y₁ y₂) x y

/-- Polarization of a Jordan right centralizer on any non-unital, non-associative ring:
`g (x * y + y * x) = x * g y + y * g x`. -/
theorem IsJordanRightCentralizer.map_mul_add_mul {g : R →+ R}
    (hg : IsJordanRightCentralizer g) (x y : R) : g (x * y + y * x) = x * g y + y * g x :=
  map_anticommutator_of_map_mul_self g (fun u v ↦ u * g v) hg
    (fun x₁ x₂ v ↦ add_mul x₁ x₂ (g v)) (fun u y₁ y₂ ↦ by rw [map_add, mul_add]) x y
end NonUnitalNonAssocRing

section Ring
variable {R : Type*} [Ring R]
/-- On any unital ring `R`, every Jordan left centralizer `g` satisfies `g x = g 1 * x`. -/
theorem IsJordanLeftCentralizer.map_eq_map_one_mul {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (x : R) : g x = g 1 * x := by
  have hpol := hg.map_mul_add_mul x 1
  rw [mul_one, one_mul, map_add, mul_one] at hpol; exact add_left_cancel hpol
/-- On any unital ring `R`, every Jordan left centralizer is a left centralizer. -/
theorem IsJordanLeftCentralizer.isLeftCentralizer_of_ring {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) : IsLeftCentralizer g := fun x y ↦ by
  rw [hg.map_eq_map_one_mul (x * y), hg.map_eq_map_one_mul x, mul_assoc]
/-- On any unital ring `R`, every Jordan right centralizer `g` satisfies `g x = x * g 1`. -/
theorem IsJordanRightCentralizer.map_eq_mul_map_one {g : R →+ R}
    (hg : IsJordanRightCentralizer g) (x : R) : g x = x * g 1 := by
  have hpol := hg.map_mul_add_mul x 1
  rw [mul_one, one_mul, map_add, one_mul] at hpol; exact add_right_cancel hpol
/-- On any unital ring `R`, every Jordan right centralizer is a right centralizer. -/
theorem IsJordanRightCentralizer.isRightCentralizer_of_ring {g : R →+ R}
    (hg : IsJordanRightCentralizer g) : IsRightCentralizer g := fun x y ↦ by
  rw [hg.map_eq_mul_map_one (x * y), hg.map_eq_mul_map_one y, mul_assoc]
end Ring

end Centralizers

/-! ### 3. Generalized Jordan derivations -/

section GeneralizedJordanDerivations

section NonUnitalNonAssocSemiring
variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- `D : R →+ R` is a *generalized Jordan derivation* with associated Jordan derivation `d` if
`IsJordanDerivation d` and `D (x * x) = D x * x + x * d x` for all `x : R`. -/
@[expose] def IsGeneralizedJordanDerivation (D d : R →+ R) : Prop :=
  IsJordanDerivation d ∧ ∀ x : R, D (x * x) = D x * x + x * d x
theorem isGeneralizedJordanDerivation_def (D d : R →+ R) :
    IsGeneralizedJordanDerivation D d =
      (IsJordanDerivation d ∧ ∀ x : R, D (x * x) = D x * x + x * d x) := rfl
@[grind =] theorem isGeneralizedJordanDerivation_iff {D d : R →+ R} :
    IsGeneralizedJordanDerivation D d ↔
      IsJordanDerivation d ∧ ∀ x : R, D (x * x) = D x * x + x * d x := Iff.rfl
theorem IsGeneralizedJordanDerivation.isJordanDerivation {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) : IsJordanDerivation d := hD.1
theorem IsGeneralizedJordanDerivation.map_mul_self {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) (x : R) : D (x * x) = D x * x + x * d x := hD.2 x
/-- Every Jordan derivation `d` is a generalized Jordan derivation with itself. -/
theorem IsJordanDerivation.isGeneralizedJordanDerivation_self {d : R →+ R}
    (hd : IsJordanDerivation d) : IsGeneralizedJordanDerivation d d := ⟨hd, hd⟩
/-- `D` is a generalized Jordan derivation with associated derivation `0` iff `D` is a Jordan left
centralizer. -/
theorem isGeneralizedJordanDerivation_zero_right_iff {D : R →+ R} :
    IsGeneralizedJordanDerivation D 0 ↔ IsJordanLeftCentralizer D := by
  simp [IsGeneralizedJordanDerivation, IsJordanLeftCentralizer, IsJordanDerivation.zero]
alias ⟨IsGeneralizedJordanDerivation.of_zero_right,
  IsJordanLeftCentralizer.isGeneralizedJordanDerivation_zero⟩ :=
  isGeneralizedJordanDerivation_zero_right_iff
theorem IsGeneralizedJordanDerivation.zero :
    IsGeneralizedJordanDerivation (0 : R →+ R) 0 := ⟨IsJordanDerivation.zero, fun _ ↦ by simp⟩
theorem IsGeneralizedJordanDerivation.add {D₁ d₁ D₂ d₂ : R →+ R}
    (h₁ : IsGeneralizedJordanDerivation D₁ d₁) (h₂ : IsGeneralizedJordanDerivation D₂ d₂) :
    IsGeneralizedJordanDerivation (D₁ + D₂) (d₁ + d₂) :=
  ⟨h₁.1.add h₂.1, fun x ↦ by
    simp only [_root_.AddMonoidHom.add_apply, h₁.2 x, h₂.2 x, add_mul, mul_add]; abel⟩
theorem IsGeneralizedJordanDerivation.nsmul {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) (n : ℕ) :
    IsGeneralizedJordanDerivation (n • D) (n • d) := by
  induction n with
  | zero => simpa using IsGeneralizedJordanDerivation.zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add hD
theorem IsGeneralizedJordanDerivation.conj {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) (e : R ≃+* S) :
    IsGeneralizedJordanDerivation (conj e.toAddEquiv D) (conj e.toAddEquiv d) :=
  ⟨hD.1.conj e, fun x ↦ by
    change e (D (e.symm (x * x))) = e (D (e.symm x)) * x + x * e (d (e.symm x))
    rw [map_mul, hD.2, map_add, map_mul, map_mul, e.apply_symm_apply]⟩

/-- `D : R →+ R` is a generalized Jordan derivation for some Jordan derivation `d : R →+ R`. -/
@[expose] def IsGeneralizedJordanDerivationMap (D : R →+ R) : Prop :=
  ∃ d : R →+ R, IsGeneralizedJordanDerivation D d
theorem isGeneralizedJordanDerivationMap_def (D : R →+ R) :
    IsGeneralizedJordanDerivationMap D = ∃ d : R →+ R, IsGeneralizedJordanDerivation D d := rfl
@[grind =] theorem isGeneralizedJordanDerivationMap_iff {D : R →+ R} :
    IsGeneralizedJordanDerivationMap D ↔ ∃ d : R →+ R, IsGeneralizedJordanDerivation D d := Iff.rfl
theorem IsGeneralizedJordanDerivation.isGeneralizedJordanDerivationMap {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) : IsGeneralizedJordanDerivationMap D := ⟨d, hD⟩
theorem IsGeneralizedJordanDerivationMap.zero :
    IsGeneralizedJordanDerivationMap (0 : R →+ R) := ⟨0, IsGeneralizedJordanDerivation.zero⟩
theorem IsGeneralizedJordanDerivationMap.add {D₁ D₂ : R →+ R}
    (h₁ : IsGeneralizedJordanDerivationMap D₁) (h₂ : IsGeneralizedJordanDerivationMap D₂) :
    IsGeneralizedJordanDerivationMap (D₁ + D₂) := by
  rcases h₁ with ⟨d₁, hd₁⟩; rcases h₂ with ⟨d₂, hd₂⟩; exact ⟨d₁ + d₂, hd₁.add hd₂⟩
theorem IsGeneralizedJordanDerivationMap.conj {D : R →+ R}
    (hD : IsGeneralizedJordanDerivationMap D) (e : R ≃+* S) :
    IsGeneralizedJordanDerivationMap (conj e.toAddEquiv D) := by
  rcases hD with ⟨d, hd⟩; exact ⟨AddMonoidHom.conj e.toAddEquiv d, hd.conj e⟩
end NonUnitalNonAssocSemiring

section Semiring
variable {R : Type*} [Semiring R]
theorem isGeneralizedJordanDerivation_iff_sq {D d : R →+ R} :
    IsGeneralizedJordanDerivation D d ↔
      IsJordanDerivation d ∧ ∀ x : R, D (x ^ 2) = D x * x + x * d x := by
  simp [IsGeneralizedJordanDerivation, sq]
theorem IsGeneralizedJordanDerivation.map_sq {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) (x : R) :
    D (x ^ 2) = D x * x + x * d x := by rw [sq, hD.2 x]
theorem isGeneralizedJordanDerivationMap_iff_sq {D : R →+ R} :
    IsGeneralizedJordanDerivationMap D ↔
      ∃ d : R →+ R, IsJordanDerivation d ∧ ∀ x : R, D (x ^ 2) = D x * x + x * d x := by
  simp only [isGeneralizedJordanDerivationMap_iff, isGeneralizedJordanDerivation_iff_sq]
end Semiring

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]
theorem IsGeneralizedJordanDerivation.neg {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) : IsGeneralizedJordanDerivation (-D) (-d) :=
  ⟨hD.1.neg, fun x ↦ by
    simp only [_root_.AddMonoidHom.neg_apply, hD.2 x, neg_mul, mul_neg]; abel⟩
theorem IsGeneralizedJordanDerivation.sub {D₁ d₁ D₂ d₂ : R →+ R}
    (h₁ : IsGeneralizedJordanDerivation D₁ d₁) (h₂ : IsGeneralizedJordanDerivation D₂ d₂) :
    IsGeneralizedJordanDerivation (D₁ - D₂) (d₁ - d₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsGeneralizedJordanDerivation.zsmul {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) (z : ℤ) :
    IsGeneralizedJordanDerivation (z • D) (z • d) := by
  cases z with
  | ofNat n => simpa using hD.nsmul n
  | negSucc n => simpa [negSucc_zsmul] using (hD.nsmul (n + 1)).neg
theorem IsGeneralizedJordanDerivationMap.neg {D : R →+ R}
    (hD : IsGeneralizedJordanDerivationMap D) : IsGeneralizedJordanDerivationMap (-D) := by
  rcases hD with ⟨d, hd⟩; exact ⟨-d, hd.neg⟩
theorem IsGeneralizedJordanDerivationMap.sub {D₁ D₂ : R →+ R}
    (h₁ : IsGeneralizedJordanDerivationMap D₁) (h₂ : IsGeneralizedJordanDerivationMap D₂) :
    IsGeneralizedJordanDerivationMap (D₁ - D₂) := by
  rcases h₁ with ⟨d₁, hd₁⟩; rcases h₂ with ⟨d₂, hd₂⟩; exact ⟨d₁ - d₂, hd₁.sub hd₂⟩

/-- Polarization of a generalized Jordan derivation on any non-unital, non-associative ring:
`D (x * y + y * x) = D x * y + D y * x + x * d y + y * d x`. -/
theorem IsGeneralizedJordanDerivation.map_mul_add_mul {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) (x y : R) :
    D (x * y + y * x) = D x * y + D y * x + x * d y + y * d x := by
  have h := map_anticommutator_of_map_mul_self D (fun u v ↦ D u * v + u * d v) hD.2
    (fun x₁ x₂ v ↦ by simp only [map_add, add_mul]; abel)
    (fun u y₁ y₂ ↦ by simp only [map_add, mul_add]; abel) x y
  have hsub : D (x * y + y * x) - (D x * y + D y * x + x * d y + y * d x) = 0 := by
    have h0 := sub_eq_zero.mpr h; abel_nf at h0 ⊢; exact h0
  exact sub_eq_zero.mp hsub
end NonUnitalNonAssocRing

end GeneralizedJordanDerivations

/-! ### 4. Centralizing and commuting maps -/

section CentralizingAndCommutingMaps

section CommutingSemiring
variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- An additive map `F : R →+ R` is a *commuting map* if `Commute (F x) x` for all `x : R`. -/
@[expose] def IsCommutingMap (F : R →+ R) : Prop := ∀ x : R, Commute (F x) x
theorem isCommutingMap_def (F : R →+ R) : IsCommutingMap F = ∀ x : R, Commute (F x) x := rfl
@[grind =] theorem isCommutingMap_iff {F : R →+ R} :
    IsCommutingMap F ↔ ∀ x : R, Commute (F x) x := Iff.rfl
theorem isCommutingMap_iff_mul_eq {F : R →+ R} :
    IsCommutingMap F ↔ ∀ x : R, F x * x = x * F x := by simp [IsCommutingMap, commute_iff_eq]
theorem IsCommutingMap.commute {F : R →+ R} (hF : IsCommutingMap F) (x : R) :
    Commute (F x) x := hF x
theorem IsCommutingMap.mul_eq {F : R →+ R} (hF : IsCommutingMap F) (x : R) :
    F x * x = x * F x := (hF x).eq
theorem IsCommutingMap.zero : IsCommutingMap (0 : R →+ R) := fun _ ↦ by simp
theorem IsCommutingMap.add {F₁ F₂ : R →+ R}
    (h₁ : IsCommutingMap F₁) (h₂ : IsCommutingMap F₂) : IsCommutingMap (F₁ + F₂) :=
  fun x ↦ (h₁ x).add_left (h₂ x)
theorem IsCommutingMap.nsmul {F : R →+ R} (hF : IsCommutingMap F) (n : ℕ) :
    IsCommutingMap (n • F) := nsmul_closed .zero .add hF n
theorem IsCommutingMap.conj {F : R →+ R} (hF : IsCommutingMap F) (e : R ≃+* S) :
    IsCommutingMap (conj e.toAddEquiv F) :=
  isCommutingMap_iff_mul_eq.mpr fun y ↦ by
    change e (F (e.symm y)) * y = y * e (F (e.symm y))
    have hmul := congr_arg e ((hF (e.symm y)).eq)
    rwa [_root_.map_mul, _root_.map_mul, e.apply_symm_apply] at hmul
end CommutingSemiring

section CentralizingAndCommutingRing
variable {R S : Type*} [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing S]

/-- `F : R →+ R` is a *centralizing map* if `⁅F x, x⁆ ∈ Set.center R` for every `x : R`. -/
@[expose] def IsCentralizingMap (F : R →+ R) : Prop := ∀ x : R, ⁅F x, x⁆ ∈ Set.center R
theorem isCentralizingMap_def (F : R →+ R) :
    IsCentralizingMap F = ∀ x : R, ⁅F x, x⁆ ∈ Set.center R := rfl
@[grind =] theorem isCentralizingMap_iff {F : R →+ R} :
    IsCentralizingMap F ↔ ∀ x : R, ⁅F x, x⁆ ∈ Set.center R := Iff.rfl
theorem isCentralizingMap_iff_sub_mem_center {F : R →+ R} :
    IsCentralizingMap F ↔ ∀ x : R, F x * x - x * F x ∈ Set.center R := Iff.rfl
theorem isCommutingMap_iff_lie_eq_zero {F : R →+ R} :
    IsCommutingMap F ↔ ∀ x : R, ⁅F x, x⁆ = 0 := by simp [IsCommutingMap, commute_iff_lie_eq]
theorem isCommutingMap_iff_sub_eq_zero {F : R →+ R} :
    IsCommutingMap F ↔ ∀ x : R, F x * x - x * F x = 0 := isCommutingMap_iff_lie_eq_zero
/-- Every commuting map is a centralizing map. -/
theorem IsCommutingMap.isCentralizingMap {F : R →+ R} (hF : IsCommutingMap F) :
    IsCentralizingMap F := fun x ↦ by
  rw [Ring.lie_def, (hF x).eq, sub_self]; exact Set.zero_mem_center
theorem IsCentralizingMap.zero : IsCentralizingMap (0 : R →+ R) :=
  IsCommutingMap.zero.isCentralizingMap
theorem IsCentralizingMap.add {F₁ F₂ : R →+ R}
    (h₁ : IsCentralizingMap F₁) (h₂ : IsCentralizingMap F₂) : IsCentralizingMap (F₁ + F₂) :=
  fun x ↦ by
    have hrew : ⁅(F₁ + F₂) x, x⁆ = ⁅F₁ x, x⁆ + ⁅F₂ x, x⁆ := by
      simp only [_root_.AddMonoidHom.add_apply, Ring.lie_def, add_mul, mul_add]; abel
    rw [hrew]; exact Set.add_mem_center (h₁ x) (h₂ x)
theorem IsCentralizingMap.neg {F : R →+ R} (hF : IsCentralizingMap F) :
    IsCentralizingMap (-F) := fun x ↦ by
  have hrew : ⁅(-F) x, x⁆ = -⁅F x, x⁆ := by
    simp only [_root_.AddMonoidHom.neg_apply, Ring.lie_def, neg_mul, mul_neg]; abel
  rw [hrew]; exact Set.neg_mem_center (hF x)
theorem IsCentralizingMap.sub {F₁ F₂ : R →+ R}
    (h₁ : IsCentralizingMap F₁) (h₂ : IsCentralizingMap F₂) : IsCentralizingMap (F₁ - F₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsCentralizingMap.nsmul {F : R →+ R} (hF : IsCentralizingMap F) (n : ℕ) :
    IsCentralizingMap (n • F) := nsmul_closed .zero .add hF n
theorem IsCentralizingMap.zsmul {F : R →+ R} (hF : IsCentralizingMap F) (z : ℤ) :
    IsCentralizingMap (z • F) := zsmul_closed .zero .add .neg hF z
theorem IsCentralizingMap.conj {F : R →+ R} (hF : IsCentralizingMap F) (e : R ≃+* S) :
    IsCentralizingMap (conj e.toAddEquiv F) := fun y ↦ by
  have hrew : ⁅AddMonoidHom.conj e.toAddEquiv F y, y⁆ = e ⁅F (e.symm y), e.symm y⁆ := by
    change e (F (e.symm y)) * y - y * e (F (e.symm y)) =
      e (F (e.symm y) * e.symm y - e.symm y * F (e.symm y))
    rw [map_sub, map_mul, map_mul, e.apply_symm_apply]
  rw [hrew]; exact MulEquivClass.apply_mem_center e (hF (e.symm y))
theorem IsCommutingMap.neg {F : R →+ R} (hF : IsCommutingMap F) : IsCommutingMap (-F) :=
  fun x ↦ (hF x).neg_left
theorem IsCommutingMap.sub {F₁ F₂ : R →+ R}
    (h₁ : IsCommutingMap F₁) (h₂ : IsCommutingMap F₂) : IsCommutingMap (F₁ - F₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsCommutingMap.zsmul {F : R →+ R} (hF : IsCommutingMap F) (z : ℤ) :
    IsCommutingMap (z • F) := zsmul_closed .zero .add .neg hF z

/-- Polarization of a commuting map: `F x * y + F y * x = x * F y + y * F x` for all `x, y : R`. -/
theorem IsCommutingMap.map_mul_add_map_mul {F : R →+ R} (hF : IsCommutingMap F) (x y : R) :
    F x * y + F y * x = x * F y + y * F x := by
  have hxy := (hF (x + y)).eq
  rw [map_add] at hxy; simp only [add_mul, mul_add, (hF x).eq, (hF y).eq] at hxy
  have hsub : F x * y + F y * x - (x * F y + y * F x) = 0 := by
    have h := sub_eq_zero.mpr hxy; abel_nf at h ⊢; exact h
  exact sub_eq_zero.mp hsub

/-- Commutator form of the polarized commuting-map identity:
`F x * y - y * F x = x * F y - F y * x` for all `x, y : R`. -/
theorem IsCommutingMap.commutator_eq {F : R →+ R} (hF : IsCommutingMap F) (x y : R) :
    F x * y - y * F x = x * F y - F y * x := by
  have h := sub_eq_zero.mpr (hF.map_mul_add_map_mul x y)
  have hsub : F x * y - y * F x - (x * F y - F y * x) = 0 := by abel_nf at h ⊢; exact h
  exact sub_eq_zero.mp hsub
end CentralizingAndCommutingRing

section UnitalRing
variable {R : Type*} [Ring R]
theorem isCentralizingMap_iff_sub_mem_subringCenter {F : R →+ R} :
    IsCentralizingMap F ↔ ∀ x : R, F x * x - x * F x ∈ Subring.center R := Iff.rfl
/-- For any commuting map `F` on a unital ring `R`, `F 1` commutes with every element of `R`. -/
theorem IsCommutingMap.commute_map_one {F : R →+ R} (hF : IsCommutingMap F) (x : R) :
    Commute (F 1) x := by
  have h := hF.commutator_eq 1 x; rw [one_mul, mul_one, sub_self] at h; exact sub_eq_zero.mp h
/-- For any commuting map `F` on a unital ring `R`, `F 1` lies in the center `Subring.center R`. -/
theorem IsCommutingMap.map_one_mem_center {F : R →+ R} (hF : IsCommutingMap F) :
    F 1 ∈ Subring.center R := Subring.mem_center_iff.mpr fun x ↦ (hF.commute_map_one x).symm.eq
end UnitalRing

end CentralizingAndCommutingMaps

/-! ### 5. Commuting Jordan derivations, centralizers, and unital decomposition -/

section CommutingJordanStructures

section NonUnitalNonAssocSemiring
variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- `d : R →+ R` is a *commuting Jordan derivation* if it is a Jordan derivation and commuting. -/
@[expose] def IsCommutingJordanDerivation (d : R →+ R) : Prop :=
  IsJordanDerivation d ∧ IsCommutingMap d
theorem isCommutingJordanDerivation_def (d : R →+ R) :
    IsCommutingJordanDerivation d = (IsJordanDerivation d ∧ IsCommutingMap d) := rfl
@[simp, grind =] theorem isCommutingJordanDerivation_iff {d : R →+ R} :
    IsCommutingJordanDerivation d ↔ IsJordanDerivation d ∧ IsCommutingMap d := Iff.rfl
theorem IsCommutingJordanDerivation.isJordanDerivation {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) : IsJordanDerivation d := hd.1
theorem IsCommutingJordanDerivation.isCommutingMap {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) : IsCommutingMap d := hd.2
theorem IsCommutingJordanDerivation.zero : IsCommutingJordanDerivation (0 : R →+ R) :=
  ⟨IsJordanDerivation.zero, IsCommutingMap.zero⟩
theorem IsCommutingJordanDerivation.add {d₁ d₂ : R →+ R}
    (h₁ : IsCommutingJordanDerivation d₁) (h₂ : IsCommutingJordanDerivation d₂) :
    IsCommutingJordanDerivation (d₁ + d₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
theorem IsCommutingJordanDerivation.nsmul {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (n : ℕ) : IsCommutingJordanDerivation (n • d) :=
  ⟨hd.1.nsmul n, hd.2.nsmul n⟩
theorem IsCommutingJordanDerivation.conj {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (e : R ≃+* S) :
    IsCommutingJordanDerivation (conj e.toAddEquiv d) := ⟨hd.1.conj e, hd.2.conj e⟩

/-- `D : R →+ R` is a *commuting Jordan left centralizer* if it is a Jordan left centralizer and
commuting. -/
@[expose] def IsCommutingJordanLeftCentralizer (D : R →+ R) : Prop :=
  IsJordanLeftCentralizer D ∧ IsCommutingMap D
theorem isCommutingJordanLeftCentralizer_def (D : R →+ R) :
    IsCommutingJordanLeftCentralizer D = (IsJordanLeftCentralizer D ∧ IsCommutingMap D) := rfl
@[simp, grind =] theorem isCommutingJordanLeftCentralizer_iff {D : R →+ R} :
    IsCommutingJordanLeftCentralizer D ↔ IsJordanLeftCentralizer D ∧ IsCommutingMap D := Iff.rfl
theorem IsCommutingJordanLeftCentralizer.isJordanLeftCentralizer {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) : IsJordanLeftCentralizer D := hD.1
theorem IsCommutingJordanLeftCentralizer.isCommutingMap {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) : IsCommutingMap D := hD.2
/-- Every commuting Jordan left centralizer is automatically a Jordan right centralizer. -/
theorem IsCommutingJordanLeftCentralizer.isJordanRightCentralizer {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) : IsJordanRightCentralizer D := fun x ↦
  (hD.1 x).trans (hD.2.mul_eq x)
theorem IsCommutingJordanLeftCentralizer.zero :
    IsCommutingJordanLeftCentralizer (0 : R →+ R) :=
  ⟨IsJordanLeftCentralizer.zero, IsCommutingMap.zero⟩
theorem IsCommutingJordanLeftCentralizer.add {D₁ D₂ : R →+ R}
    (h₁ : IsCommutingJordanLeftCentralizer D₁) (h₂ : IsCommutingJordanLeftCentralizer D₂) :
    IsCommutingJordanLeftCentralizer (D₁ + D₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
theorem IsCommutingJordanLeftCentralizer.nsmul {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) (n : ℕ) :
    IsCommutingJordanLeftCentralizer (n • D) := ⟨hD.1.nsmul n, hD.2.nsmul n⟩
theorem IsCommutingJordanLeftCentralizer.conj {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) (e : R ≃+* S) :
    IsCommutingJordanLeftCentralizer (conj e.toAddEquiv D) := ⟨hD.1.conj e, hD.2.conj e⟩

/-- `D : R →+ R` is a *commuting generalized Jordan derivation* with associated Jordan derivation
`d` if `IsGeneralizedJordanDerivation D d` and `IsCommutingMap D`. -/
@[expose] def IsCommutingGeneralizedJordanDerivation (D d : R →+ R) : Prop :=
  IsGeneralizedJordanDerivation D d ∧ IsCommutingMap D
theorem isCommutingGeneralizedJordanDerivation_def (D d : R →+ R) :
    IsCommutingGeneralizedJordanDerivation D d =
      (IsGeneralizedJordanDerivation D d ∧ IsCommutingMap D) := rfl
@[simp, grind =] theorem isCommutingGeneralizedJordanDerivation_iff {D d : R →+ R} :
    IsCommutingGeneralizedJordanDerivation D d ↔
      IsGeneralizedJordanDerivation D d ∧ IsCommutingMap D := Iff.rfl
theorem IsCommutingGeneralizedJordanDerivation.isGeneralizedJordanDerivation {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) : IsGeneralizedJordanDerivation D d := hD.1
theorem IsCommutingGeneralizedJordanDerivation.isJordanDerivation {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) : IsJordanDerivation d := hD.1.1
theorem IsCommutingGeneralizedJordanDerivation.isCommutingMap {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) : IsCommutingMap D := hD.2
/-- If `D` is a commuting generalized Jordan derivation with associated derivation `d = 0`, then
`D` is a commuting Jordan left centralizer. -/
theorem IsCommutingGeneralizedJordanDerivation.isCommutingJordanLeftCentralizer_of_eq_zero
    {D d : R →+ R} (hD : IsCommutingGeneralizedJordanDerivation D d) (hd0 : d = 0) :
    IsCommutingJordanLeftCentralizer D := by subst hd0; exact ⟨hD.1.of_zero_right, hD.2⟩
theorem IsCommutingGeneralizedJordanDerivation.zero :
    IsCommutingGeneralizedJordanDerivation (0 : R →+ R) 0 :=
  ⟨IsGeneralizedJordanDerivation.zero, IsCommutingMap.zero⟩
theorem IsCommutingGeneralizedJordanDerivation.add {D₁ d₁ D₂ d₂ : R →+ R}
    (h₁ : IsCommutingGeneralizedJordanDerivation D₁ d₁)
    (h₂ : IsCommutingGeneralizedJordanDerivation D₂ d₂) :
    IsCommutingGeneralizedJordanDerivation (D₁ + D₂) (d₁ + d₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
theorem IsCommutingGeneralizedJordanDerivation.nsmul {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) (n : ℕ) :
    IsCommutingGeneralizedJordanDerivation (n • D) (n • d) := ⟨hD.1.nsmul n, hD.2.nsmul n⟩
theorem IsCommutingGeneralizedJordanDerivation.conj {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) (e : R ≃+* S) :
    IsCommutingGeneralizedJordanDerivation (conj e.toAddEquiv D) (conj e.toAddEquiv d) :=
  ⟨hD.1.conj e, hD.2.conj e⟩

/-- `D : R →+ R` is a commuting generalized Jordan derivation for some Jordan derivation `d`. -/
@[expose] def IsCommutingGeneralizedJordanDerivationMap (D : R →+ R) : Prop :=
  ∃ d : R →+ R, IsCommutingGeneralizedJordanDerivation D d
theorem isCommutingGeneralizedJordanDerivationMap_def (D : R →+ R) :
    IsCommutingGeneralizedJordanDerivationMap D =
      ∃ d : R →+ R, IsCommutingGeneralizedJordanDerivation D d := rfl
@[grind =] theorem isCommutingGeneralizedJordanDerivationMap_iff {D : R →+ R} :
    IsCommutingGeneralizedJordanDerivationMap D ↔
      ∃ d : R →+ R, IsCommutingGeneralizedJordanDerivation D d := Iff.rfl
theorem IsCommutingGeneralizedJordanDerivation.isCommutingGeneralizedJordanDerivationMap
    {D d : R →+ R} (hD : IsCommutingGeneralizedJordanDerivation D d) :
    IsCommutingGeneralizedJordanDerivationMap D := ⟨d, hD⟩
theorem IsCommutingGeneralizedJordanDerivationMap.zero :
    IsCommutingGeneralizedJordanDerivationMap (0 : R →+ R) :=
  ⟨0, IsCommutingGeneralizedJordanDerivation.zero⟩
theorem IsCommutingGeneralizedJordanDerivationMap.add {D₁ D₂ : R →+ R}
    (h₁ : IsCommutingGeneralizedJordanDerivationMap D₁)
    (h₂ : IsCommutingGeneralizedJordanDerivationMap D₂) :
    IsCommutingGeneralizedJordanDerivationMap (D₁ + D₂) := by
  rcases h₁ with ⟨d₁, hd₁⟩; rcases h₂ with ⟨d₂, hd₂⟩; exact ⟨d₁ + d₂, hd₁.add hd₂⟩
theorem IsCommutingGeneralizedJordanDerivationMap.conj {D : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivationMap D) (e : R ≃+* S) :
    IsCommutingGeneralizedJordanDerivationMap (conj e.toAddEquiv D) := by
  rcases hD with ⟨d, hd⟩; exact ⟨AddMonoidHom.conj e.toAddEquiv d, hd.conj e⟩
end NonUnitalNonAssocSemiring

section Semiring
variable {R : Type*} [Semiring R]
theorem isCommutingJordanDerivation_iff_sq {d : R →+ R} :
    IsCommutingJordanDerivation d ↔
      (∀ x : R, d (x ^ 2) = d x * x + x * d x) ∧ ∀ x : R, d x * x = x * d x := by
  rw [isCommutingJordanDerivation_iff, isJordanDerivation_iff_sq, isCommutingMap_iff_mul_eq]
theorem isCommutingJordanLeftCentralizer_iff_sq {D : R →+ R} :
    IsCommutingJordanLeftCentralizer D ↔
      (∀ x : R, D (x ^ 2) = D x * x) ∧ ∀ x : R, D x * x = x * D x := by
  rw [isCommutingJordanLeftCentralizer_iff, isJordanLeftCentralizer_iff_sq,
    isCommutingMap_iff_mul_eq]
theorem isCommutingGeneralizedJordanDerivation_iff_sq {D d : R →+ R} :
    IsCommutingGeneralizedJordanDerivation D d ↔
      IsJordanDerivation d ∧
        (∀ x : R, D (x ^ 2) = D x * x + x * d x) ∧ ∀ x : R, D x * x = x * D x := by
  rw [isCommutingGeneralizedJordanDerivation_iff, isGeneralizedJordanDerivation_iff_sq,
    isCommutingMap_iff_mul_eq, and_assoc]
theorem isCommutingGeneralizedJordanDerivationMap_iff_sq {D : R →+ R} :
    IsCommutingGeneralizedJordanDerivationMap D ↔
      ∃ d : R →+ R, IsJordanDerivation d ∧
        (∀ x : R, D (x ^ 2) = D x * x + x * d x) ∧ ∀ x : R, D x * x = x * D x := by
  simp only [isCommutingGeneralizedJordanDerivationMap_iff,
    isCommutingGeneralizedJordanDerivation_iff_sq]
end Semiring

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]
theorem IsCommutingJordanDerivation.neg {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) : IsCommutingJordanDerivation (-d) := ⟨hd.1.neg, hd.2.neg⟩
theorem IsCommutingJordanDerivation.sub {d₁ d₂ : R →+ R}
    (h₁ : IsCommutingJordanDerivation d₁) (h₂ : IsCommutingJordanDerivation d₂) :
    IsCommutingJordanDerivation (d₁ - d₂) := ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩
theorem IsCommutingJordanDerivation.zsmul {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (z : ℤ) : IsCommutingJordanDerivation (z • d) :=
  ⟨hd.1.zsmul z, hd.2.zsmul z⟩
theorem IsCommutingJordanLeftCentralizer.neg {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) : IsCommutingJordanLeftCentralizer (-D) :=
  ⟨hD.1.neg, hD.2.neg⟩
theorem IsCommutingJordanLeftCentralizer.sub {D₁ D₂ : R →+ R}
    (h₁ : IsCommutingJordanLeftCentralizer D₁) (h₂ : IsCommutingJordanLeftCentralizer D₂) :
    IsCommutingJordanLeftCentralizer (D₁ - D₂) := ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩
theorem IsCommutingJordanLeftCentralizer.zsmul {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) (z : ℤ) :
    IsCommutingJordanLeftCentralizer (z • D) := ⟨hD.1.zsmul z, hD.2.zsmul z⟩
theorem IsCommutingGeneralizedJordanDerivation.neg {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) :
    IsCommutingGeneralizedJordanDerivation (-D) (-d) := ⟨hD.1.neg, hD.2.neg⟩
theorem IsCommutingGeneralizedJordanDerivation.sub {D₁ d₁ D₂ d₂ : R →+ R}
    (h₁ : IsCommutingGeneralizedJordanDerivation D₁ d₁)
    (h₂ : IsCommutingGeneralizedJordanDerivation D₂ d₂) :
    IsCommutingGeneralizedJordanDerivation (D₁ - D₂) (d₁ - d₂) := ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩
theorem IsCommutingGeneralizedJordanDerivation.zsmul {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) (z : ℤ) :
    IsCommutingGeneralizedJordanDerivation (z • D) (z • d) := ⟨hD.1.zsmul z, hD.2.zsmul z⟩
end NonUnitalNonAssocRing

section UnitalDecomposition
variable {R : Type*} [Ring R]

/-- For any commuting generalized Jordan derivation `D` on a unital ring `R`, `D 1` lies in
`Subring.center R`. -/
theorem IsCommutingGeneralizedJordanDerivation.map_one_mem_center {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) : D 1 ∈ Subring.center R :=
  hD.2.map_one_mem_center
/-- On any unital ring `R`, if `IsGeneralizedJordanDerivation D d`, then `D x = D 1 * x + d x`. -/
theorem IsGeneralizedJordanDerivation.apply_eq_map_one_mul_add {D d : R →+ R}
    (hD : IsGeneralizedJordanDerivation D d) (x : R) : D x = D 1 * x + d x := by
  have hpol := hD.map_mul_add_mul x 1
  rw [mul_one, one_mul, map_add, mul_one, hD.1.map_one, mul_zero, add_zero, one_mul, add_assoc]
    at hpol
  exact add_left_cancel hpol
/-- **Unital decomposition of commuting generalized Jordan derivations**: on any unital ring `R`,
`D x = D 1 * x + d x` for all `x : R` without any `2`-torsion-freeness assumption. -/
theorem IsCommutingGeneralizedJordanDerivation.apply_eq_map_one_mul_add {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) (x : R) : D x = D 1 * x + d x :=
  hD.1.apply_eq_map_one_mul_add x
/-- On any unital ring `R`, if `D` is a commuting generalized Jordan derivation with associated
Jordan derivation `d`, then `d` is automatically a commuting Jordan derivation. -/
theorem IsCommutingGeneralizedJordanDerivation.isCommutingJordanDerivation_right {D d : R →+ R}
    (hD : IsCommutingGeneralizedJordanDerivation D d) : IsCommutingJordanDerivation d := by
  refine ⟨hD.1.1, isCommutingMap_iff_mul_eq.mpr fun x ↦ ?_⟩
  have hcomm := hD.2.mul_eq x
  have h1x : x * (D 1 * x) = D 1 * x * x := by rw [← mul_assoc, ← (hD.2.commute_map_one x).eq]
  rw [hD.apply_eq_map_one_mul_add x, add_mul, mul_add, h1x] at hcomm
  exact add_left_cancel hcomm
end UnitalDecomposition

end CommutingJordanStructures

/-! ### 6. Jordan higher derivations and commuting Jordan higher derivations -/

section JordanHigherDerivations

section NonUnitalNonAssocSemiring
variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- `d : ℕ → R →+ R` is a *Jordan higher derivation* if `d 0 = id` and
`d n (x * x) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x` for all `n : ℕ` and `x : R`. -/
@[expose] def IsJordanHigherDerivation (d : ℕ → R →+ R) : Prop :=
  (∀ x : R, d 0 x = x) ∧
    ∀ (n : ℕ) (x : R), d n (x * x) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x
theorem isJordanHigherDerivation_def (d : ℕ → R →+ R) :
    IsJordanHigherDerivation d =
      ((∀ x : R, d 0 x = x) ∧
        ∀ (n : ℕ) (x : R), d n (x * x) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x) := rfl
@[grind =] theorem isJordanHigherDerivation_iff {d : ℕ → R →+ R} :
    IsJordanHigherDerivation d ↔
      (∀ x : R, d 0 x = x) ∧
        ∀ (n : ℕ) (x : R), d n (x * x) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x :=
  Iff.rfl
theorem IsJordanHigherDerivation.apply_zero {d : ℕ → R →+ R}
    (hd : IsJordanHigherDerivation d) (x : R) : d 0 x = x := hd.1 x
theorem IsJordanHigherDerivation.map_mul_self {d : ℕ → R →+ R}
    (hd : IsJordanHigherDerivation d) (n : ℕ) (x : R) :
    d n (x * x) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x := hd.2 n x
theorem IsJordanHigherDerivation.conj {d : ℕ → R →+ R}
    (hd : IsJordanHigherDerivation d) (e : R ≃+* S) :
    IsJordanHigherDerivation (fun n ↦ conj e.toAddEquiv (d n)) := by
  refine ⟨fun y ↦ ?_, fun n y ↦ ?_⟩
  · change e (d 0 (e.symm y)) = y; rw [hd.1, e.apply_symm_apply]
  · change e (d n (e.symm (y * y))) =
      ∑ k ∈ Finset.range (n + 1), e (d (n - k) (e.symm y)) * e (d k (e.symm y))
    rw [map_mul, hd.2 n (e.symm y), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ map_mul e _ _

/-- The degree-`1` component `d 1` of any Jordan higher derivation is a Jordan derivation. -/
theorem IsJordanHigherDerivation.isJordanDerivation_one {d : ℕ → R →+ R}
    (hd : IsJordanHigherDerivation d) : IsJordanDerivation (d 1) := fun x ↦ by
  rw [hd.2 1 x, Finset.sum_range_succ, Finset.sum_range_one]; simp [hd.1 x]

/-- If `d` is a Jordan higher derivation, `0 < n`, and `d k = 0` for `0 < k < n`, then `d n` is an
ordinary Jordan derivation. -/
theorem IsJordanHigherDerivation.isJordanDerivation_of_lt_eq_zero {d : ℕ → R →+ R}
    (hd : IsJordanHigherDerivation d) {n : ℕ} (hn : 0 < n)
    (hvan : ∀ k : ℕ, 0 < k → k < n → d k = 0) : IsJordanDerivation (d n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  intro x
  rw [hd.2 (m + 1) x, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ i ∈ Finset.range m, d (m + 1 - (i + 1)) x * d (i + 1) x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hvan (i + 1) (Nat.succ_pos i) (by simp [Finset.mem_range] at hi; omega),
        _root_.AddMonoidHom.zero_apply, mul_zero]
  simp only [Nat.sub_zero, Nat.sub_self, hd.1 x, hmid, zero_add]

/-- `d : ℕ → R →+ R` is a *commuting Jordan higher derivation* if it is a Jordan higher derivation
and every `d n` is a commuting map. -/
@[expose] def IsCommutingJordanHigherDerivation (d : ℕ → R →+ R) : Prop :=
  IsJordanHigherDerivation d ∧ ∀ n : ℕ, IsCommutingMap (d n)
theorem isCommutingJordanHigherDerivation_def (d : ℕ → R →+ R) :
    IsCommutingJordanHigherDerivation d =
      (IsJordanHigherDerivation d ∧ ∀ n : ℕ, IsCommutingMap (d n)) := rfl
@[grind =] theorem isCommutingJordanHigherDerivation_iff {d : ℕ → R →+ R} :
    IsCommutingJordanHigherDerivation d ↔
      IsJordanHigherDerivation d ∧ ∀ n : ℕ, IsCommutingMap (d n) := Iff.rfl
theorem IsCommutingJordanHigherDerivation.isJordanHigherDerivation {d : ℕ → R →+ R}
    (hd : IsCommutingJordanHigherDerivation d) : IsJordanHigherDerivation d := hd.1
theorem IsCommutingJordanHigherDerivation.isCommutingMap {d : ℕ → R →+ R}
    (hd : IsCommutingJordanHigherDerivation d) (n : ℕ) : IsCommutingMap (d n) := hd.2 n
theorem IsCommutingJordanHigherDerivation.conj {d : ℕ → R →+ R}
    (hd : IsCommutingJordanHigherDerivation d) (e : R ≃+* S) :
    IsCommutingJordanHigherDerivation (fun n ↦ conj e.toAddEquiv (d n)) :=
  ⟨hd.1.conj e, fun n ↦ (hd.2 n).conj e⟩
theorem IsCommutingJordanHigherDerivation.isCommutingJordanDerivation_one {d : ℕ → R →+ R}
    (hd : IsCommutingJordanHigherDerivation d) : IsCommutingJordanDerivation (d 1) :=
  ⟨hd.1.isJordanDerivation_one, hd.2 1⟩
/-- If `d` is a commuting Jordan higher derivation, `0 < n`, and `d k = 0` for `0 < k < n`, then
`d n` is a commuting Jordan derivation. -/
theorem IsCommutingJordanHigherDerivation.isCommutingJordanDerivation_of_lt_eq_zero
    {d : ℕ → R →+ R} (hd : IsCommutingJordanHigherDerivation d) {n : ℕ} (hn : 0 < n)
    (hvan : ∀ k : ℕ, 0 < k → k < n → d k = 0) : IsCommutingJordanDerivation (d n) :=
  ⟨hd.1.isJordanDerivation_of_lt_eq_zero hn hvan, hd.2 n⟩
/-- If every commuting Jordan derivation on `R` vanishes, then `d n = 0` for every `0 < n`. -/
theorem IsCommutingJordanHigherDerivation.eq_zero_of_forall_isCommutingJordanDerivation_eq_zero
    {d : ℕ → R →+ R} (hd : IsCommutingJordanHigherDerivation d)
    (hzero : ∀ δ : R →+ R, IsCommutingJordanDerivation δ → δ = 0) :
    ∀ n : ℕ, 0 < n → d n = 0 := fun n ↦
  Nat.strongRecOn n fun m ih hm ↦
    hzero (d m) (hd.isCommutingJordanDerivation_of_lt_eq_zero hm fun k hk0 hkm ↦ ih k hkm hk0)
end NonUnitalNonAssocSemiring

section Semiring
variable {R : Type*} [Semiring R]
theorem isJordanHigherDerivation_iff_sq {d : ℕ → R →+ R} :
    IsJordanHigherDerivation d ↔
      (∀ x : R, d 0 x = x) ∧
        ∀ (n : ℕ) (x : R), d n (x ^ 2) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x := by
  simp [IsJordanHigherDerivation, sq]
theorem isCommutingJordanHigherDerivation_iff_sq {d : ℕ → R →+ R} :
    IsCommutingJordanHigherDerivation d ↔
      ((∀ x : R, d 0 x = x) ∧
        ∀ (n : ℕ) (x : R), d n (x ^ 2) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x) ∧
        ∀ (n : ℕ) (x : R), d n x * x = x * d n x := by
  simp only [isCommutingJordanHigherDerivation_iff, isJordanHigherDerivation_iff_sq,
    isCommutingMap_iff_mul_eq]
end Semiring

end JordanHigherDerivations

end PaperLib.AddMonoidHom

/-! ### Bridge from `Algebra.HigherDerivation` -/

namespace PaperLib.Algebra.HigherDerivation
section JordanBridge
variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
/-- Every normalized Hasse–Schmidt higher derivation `D : Algebra.HigherDerivation k A` induces a
commuting Jordan higher derivation `fun n ↦ (D n).toAddMonoidHom`. -/
theorem IsNormalized.isCommutingJordanHigherDerivation {D : _root_.Algebra.HigherDerivation k A}
    (hN : D.IsNormalized) :
    PaperLib.AddMonoidHom.IsCommutingJordanHigherDerivation (fun n ↦ (D n).toAddMonoidHom) := by
  refine ⟨⟨fun a ↦ hN.apply_zero a, fun n a ↦ ?_⟩, fun n a ↦ Commute.all _ a⟩
  change D n (a * a) = ∑ j ∈ Finset.range (n + 1), D (n - j) a * D j a
  rw [D.apply_mul_eq_sum_range n a a,
    ← Finset.sum_range_reflect (fun j ↦ D (n - j) a * D j a) (n + 1)]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
/-- Every normalized Hasse–Schmidt higher derivation induces a Jordan higher derivation. -/
theorem IsNormalized.isJordanHigherDerivation {D : _root_.Algebra.HigherDerivation k A}
    (hN : D.IsNormalized) :
    PaperLib.AddMonoidHom.IsJordanHigherDerivation (fun n ↦ (D n).toAddMonoidHom) :=
  (IsNormalized.isCommutingJordanHigherDerivation hN).1
end JordanBridge
end PaperLib.Algebra.HigherDerivation

namespace PaperLib.AddMonoidHom

/-! ### 7. Hosseini–Jing identities for commuting Jordan derivations -/

section HosseiniJingIdentities

section NonUnitalNonAssocSemiring
variable {R : Type*} [NonUnitalNonAssocSemiring R]
/-- For a commuting Jordan derivation `d`, `d (x * x) = (2 : ℕ) • (d x * x)`. -/
theorem IsCommutingJordanDerivation.map_mul_self_eq_two_nsmul_mul_right {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x : R) : d (x * x) = (2 : ℕ) • (d x * x) := by
  rw [hd.1 x, ← hd.2.mul_eq x, two_nsmul]
/-- For a commuting Jordan derivation `d`, `d (x * x) = (2 : ℕ) • (x * d x)`. -/
theorem IsCommutingJordanDerivation.map_mul_self_eq_two_nsmul_mul_left {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x : R) : d (x * x) = (2 : ℕ) • (x * d x) := by
  rw [hd.1 x, hd.2.mul_eq x, two_nsmul]
end NonUnitalNonAssocSemiring

section Semiring
variable {R : Type*} [Semiring R]
/-- Over a semiring, a commuting Jordan derivation satisfies `d (x ^ 2) = 2 * d x * x`. -/
theorem IsCommutingJordanDerivation.map_sq_eq_two_mul_right {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x : R) : d (x ^ 2) = 2 * d x * x := by
  rw [sq, hd.map_mul_self_eq_two_nsmul_mul_right x, two_nsmul, ← two_mul, mul_assoc]
/-- Over a semiring, a commuting Jordan derivation satisfies `d (x ^ 2) = 2 * x * d x`. -/
theorem IsCommutingJordanDerivation.map_sq_eq_two_mul_left {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x : R) : d (x ^ 2) = 2 * x * d x := by
  rw [sq, hd.map_mul_self_eq_two_nsmul_mul_left x, two_nsmul, ← two_mul, mul_assoc]
end Semiring

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]
/-- Right-derivative Hosseini–Jing anticommutator identity:
`d (x * y + y * x) = (2 : ℕ) • (x * d y + y * d x)`. -/
theorem IsCommutingJordanDerivation.map_anticommutator_eq_two_nsmul_mul_map {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x y : R) :
    d (x * y + y * x) = (2 : ℕ) • (x * d y + y * d x) := by
  rw [two_nsmul]
  have ha := sub_eq_zero.mpr (hd.1.map_mul_add_mul x y)
  have hb := sub_eq_zero.mpr (hd.2.map_mul_add_map_mul x y)
  have hc : d (x * y + y * x) - (d x * y + x * d y + d y * x + y * d x) +
      (d x * y + d y * x - (x * d y + y * d x)) = 0 := by rw [ha, hb, add_zero]
  have hsub : d (x * y + y * x) - (x * d y + y * d x + (x * d y + y * d x)) = 0 := by
    abel_nf at hc ⊢; exact hc
  exact sub_eq_zero.mp hsub
/-- Left-derivative Hosseini–Jing anticommutator identity:
`d (x * y + y * x) = (2 : ℕ) • (d x * y + d y * x)`. -/
theorem IsCommutingJordanDerivation.map_anticommutator_eq_two_nsmul_map_mul {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x y : R) :
    d (x * y + y * x) = (2 : ℕ) • (d x * y + d y * x) := by
  rw [hd.map_anticommutator_eq_two_nsmul_mul_map x y, ← hd.2.map_mul_add_map_mul x y]
end NonUnitalNonAssocRing

section NonUnitalRing
variable {R : Type*} [NonUnitalRing R]
private lemma anticommutator_anticommutator_eq (x y : R) :
    x * (x * y + y * x) + (x * y + y * x) * x =
      (x * x) * y + y * (x * x) + (2 : ℕ) • (x * y * x) := by
  simp only [mul_add, add_mul, mul_assoc, two_nsmul]; abel

/-- Left Hosseini–Jing Jordan triple-product identity on a `2`-torsion-free non-unital associative
ring: `d (x * y * x) = (3 : ℕ) • (d x * y * x) + d y * (x * x) - d x * x * y`. -/
theorem IsCommutingJordanDerivation.map_mul_mul_self_left {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0) (x y : R) :
    d (x * y * x) = (3 : ℕ) • (d x * y * x) + d y * (x * x) - d x * x * y := by
  have hlhs := hd.map_anticommutator_eq_two_nsmul_map_mul x (x * y + y * x)
  rw [hd.map_anticommutator_eq_two_nsmul_map_mul x y] at hlhs
  have hrhs : d (x * (x * y + y * x) + (x * y + y * x) * x) =
      (2 : ℕ) • ((2 : ℕ) • (d x * x * y) + d y * (x * x) + d (x * y * x)) := by
    rw [anticommutator_anticommutator_eq, map_add,
      hd.map_anticommutator_eq_two_nsmul_map_mul (x * x) y,
      hd.map_mul_self_eq_two_nsmul_mul_right x, map_nsmul, smul_mul_assoc, ← smul_add]
  refine sub_eq_zero.mp (h2 _ ?_)
  have hdiff : (2 : ℕ) • ((2 : ℕ) • (d x * x * y) + d y * (x * x) + d (x * y * x)) -
      (2 : ℕ) • (d x * (x * y + y * x) + (2 : ℕ) • (d x * y + d y * x) * x) = 0 :=
    sub_eq_zero.mpr (hrhs.symm.trans hlhs)
  rw [← smul_sub] at hdiff; convert hdiff using 2
  rw [show (3 : ℕ) • (d x * y * x) = d x * y * x + d x * y * x + d x * y * x by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]]
  simp only [two_nsmul, mul_add, add_mul, ← mul_assoc]; abel

/-- Right Hosseini–Jing Jordan triple-product identity on a `2`-torsion-free non-unital associative
ring: `d (x * y * x) = (x * x) * d y + (3 : ℕ) • (x * y * d x) - y * x * d x`. -/
theorem IsCommutingJordanDerivation.map_mul_mul_self_right {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0) (x y : R) :
    d (x * y * x) = (x * x) * d y + (3 : ℕ) • (x * y * d x) - y * x * d x := by
  have hlhs := hd.map_anticommutator_eq_two_nsmul_mul_map x (x * y + y * x)
  rw [hd.map_anticommutator_eq_two_nsmul_mul_map x y] at hlhs
  have hrhs : d (x * (x * y + y * x) + (x * y + y * x) * x) =
      (2 : ℕ) • ((x * x) * d y + (2 : ℕ) • (y * x * d x) + d (x * y * x)) := by
    rw [anticommutator_anticommutator_eq, map_add,
      hd.map_anticommutator_eq_two_nsmul_mul_map (x * x) y,
      hd.map_mul_self_eq_two_nsmul_mul_left x, map_nsmul, mul_smul_comm, ← smul_add]
    congr 1; rw [mul_assoc y x (d x)]
  refine sub_eq_zero.mp (h2 _ ?_)
  have hdiff : (2 : ℕ) • ((x * x) * d y + (2 : ℕ) • (y * x * d x) + d (x * y * x)) -
      (2 : ℕ) • (x * (2 : ℕ) • (x * d y + y * d x) + (x * y + y * x) * d x) = 0 :=
    sub_eq_zero.mpr (hrhs.symm.trans hlhs)
  rw [← smul_sub] at hdiff; convert hdiff using 2
  rw [show (3 : ℕ) • (x * y * d x) = x * y * d x + x * y * d x + x * y * d x by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]]
  simp only [two_nsmul, mul_add, add_mul, ← mul_assoc]; abel
end NonUnitalRing

section Ring
variable {R : Type*} [Ring R]
/-- Ring `2 * (...)` form of the right-derivative Hosseini–Jing anticommutator identity. -/
theorem IsCommutingJordanDerivation.map_anticommutator_eq_two_mul_right {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x y : R) :
    d (x * y + y * x) = 2 * (x * d y + y * d x) := by
  rw [hd.map_anticommutator_eq_two_nsmul_mul_map x y, two_nsmul, two_mul]
/-- Ring `2 * (...)` form of the left-derivative Hosseini–Jing anticommutator identity. -/
theorem IsCommutingJordanDerivation.map_anticommutator_eq_two_mul_left {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (x y : R) :
    d (x * y + y * x) = 2 * (d x * y + d y * x) := by
  rw [hd.map_anticommutator_eq_two_nsmul_map_mul x y, two_nsmul, two_mul]
/-- Unital-ring `3 * ...` form of the left Hosseini–Jing Jordan triple-product identity. -/
theorem IsCommutingJordanDerivation.map_mul_mul_self_eq_left {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0) (x y : R) :
    d (x * y * x) = 3 * d x * y * x + d y * x ^ 2 - d x * x * y := by
  rw [hd.map_mul_mul_self_left h2 x y, sq, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc]
/-- Unital-ring `3 * ...` form of the right Hosseini–Jing Jordan triple-product identity. -/
theorem IsCommutingJordanDerivation.map_mul_mul_self_eq_right {d : R →+ R}
    (hd : IsCommutingJordanDerivation d) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0) (x y : R) :
    d (x * y * x) = x ^ 2 * d y + 3 * x * y * d x - y * x * d x := by
  rw [hd.map_mul_mul_self_right h2 x y, sq, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc]
end Ring

end HosseiniJingIdentities

/-! ### 8. Nontrivial benchmarks and characteristic-`2` sharpness witnesses -/

section Benchmarks

/-- `innerDerivation (Matrix.single 0 1 1)` is nonzero on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem innerDerivation_matrix_single_ne_zero :
    innerDerivation (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ≠ 0 := by
  intro h
  have heval := congr_arg
    (fun f : Matrix (Fin 2) (Fin 2) ℚ →+ Matrix (Fin 2) (Fin 2) ℚ ↦
      f (Matrix.single 1 0 1) 0 0) h
  simp only [innerDerivation_apply, _root_.AddMonoidHom.zero_apply, Matrix.sub_apply,
    Matrix.zero_apply, Matrix.single_mul_single_same, one_mul, Matrix.single_apply_same] at heval
  have h10 : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ) 0 0 = 0 := by simp [Matrix.single]
  rw [h10, sub_zero] at heval; exact one_ne_zero heval

/-- `innerDerivation (Matrix.single 0 1 1)` on `Matrix (Fin 2) (Fin 2) ℚ` is not commuting. -/
theorem not_isCommutingMap_innerDerivation_matrix_single :
    ¬ IsCommutingMap (innerDerivation (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) := by
  intro hcomm
  let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have hlhs : innerDerivation E01 E10 * E10 = -E10 := by simp [E01, E10, sub_mul]
  have hrhs : E10 * innerDerivation E01 E10 = E10 := by simp [E01, E10, mul_sub]
  have heq : (-E10 : Matrix (Fin 2) (Fin 2) ℚ) = E10 :=
    hlhs.symm.trans ((hcomm.mul_eq E10).trans hrhs)
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) heq
  simp only [E10, Matrix.neg_apply, Matrix.single_apply_same] at h10; linarith

/-- `Polynomial.derivative` on `ℚ[X]` is a commuting Jordan derivation. -/
theorem isCommutingJordanDerivation_ratPolyDerivative :
    IsCommutingJordanDerivation (Polynomial.derivative : ℚ[X] →ₗ[ℚ] ℚ[X]).toAddMonoidHom := by
  refine ⟨fun f ↦ ?_, fun f ↦ Commute.all _ f⟩
  change Polynomial.derivative (f * f) = Polynomial.derivative f * f + f * Polynomial.derivative f
  rw [Polynomial.derivative_mul, add_comm]

/-- `Polynomial.derivative` on `ℚ[X]` is nonzero. -/
theorem ratPolyDerivative_ne_zero :
    (Polynomial.derivative : ℚ[X] →ₗ[ℚ] ℚ[X]).toAddMonoidHom ≠ 0 :=
  fun h ↦ by simpa using congr_arg (fun d : ℚ[X] →+ ℚ[X] ↦ d Polynomial.X) h

/-- Over `(ZMod 2)[X]`, the degree-`3` coefficient of every square `f * f` vanishes. -/
theorem charTwo_coeff_mul_self_three (f : (ZMod 2)[X]) : (f * f).coeff 3 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    f.coeff i * f.coeff j) 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub]
  have htwo : (2 : ZMod 2) = 0 := by decide
  have h03 : f.coeff 0 * f.coeff 3 + f.coeff 3 * f.coeff 0 = 0 := by
    rw [mul_comm (f.coeff 3) (f.coeff 0), ← two_mul, htwo, zero_mul]
  have h12 : f.coeff 1 * f.coeff 2 + f.coeff 2 * f.coeff 1 = 0 := by
    rw [mul_comm (f.coeff 2) (f.coeff 1), ← two_mul, htwo, zero_mul]
  calc
    f.coeff 0 * f.coeff 3 + f.coeff 1 * f.coeff 2 + f.coeff 2 * f.coeff 1 + f.coeff 3 * f.coeff 0
      = (f.coeff 0 * f.coeff 3 + f.coeff 3 * f.coeff 0) +
          (f.coeff 1 * f.coeff 2 + f.coeff 2 * f.coeff 1) := by abel
    _ = 0 := by rw [h03, h12, add_zero]

/-- Characteristic-`2` benchmark map `f ↦ Polynomial.C (f.coeff 3)` on `(ZMod 2)[X]`. -/
@[expose] noncomputable def charTwoCoeffThreeHom : (ZMod 2)[X] →+ (ZMod 2)[X] where
  toFun f := Polynomial.C (f.coeff 3)
  map_zero' := by simp
  map_add' f g := by simp [map_add]
theorem charTwoCoeffThreeHom_def (f : (ZMod 2)[X]) :
    charTwoCoeffThreeHom f = Polynomial.C (f.coeff 3) := rfl
@[simp, grind =] theorem charTwoCoeffThreeHom_apply (f : (ZMod 2)[X]) :
    charTwoCoeffThreeHom f = Polynomial.C (f.coeff 3) := rfl

/-- `charTwoCoeffThreeHom` (`f ↦ Polynomial.C (f.coeff 3)`) is a commuting Jordan derivation on
`(ZMod 2)[X]`. -/
theorem isCommutingJordanDerivation_charTwoCoeffThreeHom :
    IsCommutingJordanDerivation charTwoCoeffThreeHom := by
  refine ⟨fun f ↦ ?_, fun f ↦ Commute.all _ f⟩
  rw [charTwoCoeffThreeHom_apply, charTwoCoeffThreeHom_apply, charTwo_coeff_mul_self_three,
    map_zero, mul_comm f (Polynomial.C (f.coeff 3)), ← two_mul]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    change ((2 : ℕ) : (ZMod 2)[X]) = 0; rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
  rw [h2, zero_mul]

/-- Sharpness of `2`-torsion-freeness in the Hosseini–Jing triple-product identity: on
`(ZMod 2)[X]`, `charTwoCoeffThreeHom (X * X * X) = 1` while the triple-product formula gives `0`. -/
theorem charTwoCoeffThreeHom_triple_counterexample :
    charTwoCoeffThreeHom ((Polynomial.X : (ZMod 2)[X]) * Polynomial.X * Polynomial.X) = 1 ∧
      3 * charTwoCoeffThreeHom Polynomial.X * Polynomial.X * Polynomial.X +
        charTwoCoeffThreeHom Polynomial.X * Polynomial.X ^ 2 -
        charTwoCoeffThreeHom Polynomial.X * Polynomial.X * Polynomial.X = 0 ∧
      charTwoCoeffThreeHom ((Polynomial.X : (ZMod 2)[X]) * Polynomial.X * Polynomial.X) ≠
        3 * charTwoCoeffThreeHom Polynomial.X * Polynomial.X * Polynomial.X +
          charTwoCoeffThreeHom Polynomial.X * Polynomial.X ^ 2 -
          charTwoCoeffThreeHom Polynomial.X * Polynomial.X * Polynomial.X := by
  have hdX : charTwoCoeffThreeHom Polynomial.X = 0 := by
    rw [charTwoCoeffThreeHom_apply, Polynomial.coeff_X_of_ne_one (by decide), map_zero]
  have hdX3 : charTwoCoeffThreeHom
      ((Polynomial.X : (ZMod 2)[X]) * Polynomial.X * Polynomial.X) = 1 := by
    rw [show (Polynomial.X : (ZMod 2)[X]) * Polynomial.X * Polynomial.X = Polynomial.X ^ 3 by ring,
      charTwoCoeffThreeHom_apply, Polynomial.coeff_X_pow_self, map_one]
  have hrhs : 3 * charTwoCoeffThreeHom Polynomial.X * Polynomial.X * Polynomial.X +
      charTwoCoeffThreeHom Polynomial.X * Polynomial.X ^ 2 -
      charTwoCoeffThreeHom Polynomial.X * Polynomial.X * Polynomial.X = 0 := by simp [hdX]
  exact ⟨hdX3, hrhs, by rw [hdX3, hrhs]; exact one_ne_zero⟩

end Benchmarks

end PaperLib.AddMonoidHom
