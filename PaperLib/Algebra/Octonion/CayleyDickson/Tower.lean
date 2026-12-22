module

public import PaperLib.Algebra.Octonion.CayleyDickson.Basic

/-!
# Iterated Cayley–Dickson Tower, Step Equivalences, Trace, Norm, and Invertibility

Over any commutative ring `R`, given a dimension parameter `t : ℕ` and parameter tuple
`γ : Fin t → R`, the **iterated Cayley–Dickson tower** `PaperLib.CayleyDickson.Tower R t γ` starts
at `t = 0` from `PaperLib.TrivialStarWrapper R` and doubles inductively via
`Double R (Tower R t (Fin.init γ)) (γ (Fin.last t))`.

This module constructs the tower carrier, its algebraic structures, step equivalences, and scalar
invariants:

1. **Congruence for parameterized doubles (`PaperLib.CayleyDickson.Double.congr`)**:
   transports `Double R A g₁` to `Double R B g₂` along a star-preserving `R`-linear ring
   isomorphism `A ≃+* B` and equal parameters `g₁ = g₂`.
2. **Recursive tower carrier and algebraic instances (`PaperLib.CayleyDickson.Tower`)**:
   - `NonAssocRing`, `StarRing`, `Module R`, `IsScalarTower R _ _`, `SMulCommClass R _ _`,
     `StructurableAlgebra.IsLinearStar R`, `StructurableAlgebra.IsScalarInvolution R`,
     `IsFlexible`, `IsPowerAssociative`, `Nontrivial`, and `Subsingleton`.
   - Step isomorphisms `Tower.zeroEquiv`, `Tower.zeroEquivBase`, `Tower.succEquiv`,
     `Tower.zeroLinearEquiv`, `Tower.succLinearEquiv`, `Tower.castParam`, `Tower.snocEquiv`,
     coordinate maps (`Tower.mkZero`, `Tower.mkPair`, `Tower.fst`, `Tower.snd`), canonical
     embeddings (`Tower.inl`, `Tower.inr`, `Tower.doublingUnit`, `Tower.embedLe`), and `R`-linear
     coordinate projections (`Tower.stepProj`, `Tower.baseProj`).
3. **Scalar trace, scalar norm, and norm-unit invertibility**:
   - `Tower.cdTrace`, `Tower.cdTraceLinearMap`, `Tower.cdNorm`,
     `Tower.self_add_star_eq_cdTrace`, `Tower.self_mul_star_eq_cdNorm`,
     `Tower.star_mul_self_eq_cdNorm`, `Tower.mul_self_eq_cdTrace_smul_sub_cdNorm`,
     `Tower.isTwoSidedInverse_of_cdNorm_isUnit`, and
     `Tower.exists_isTwoSidedInverse_of_cdNorm_ne_zero`.

## Main declarations

- `PaperLib.CayleyDickson.Double.congr`
- `PaperLib.CayleyDickson.Tower`, `PaperLib.CayleyDickson.Tower.zeroEquiv`,
  `PaperLib.CayleyDickson.Tower.zeroEquivBase`, `PaperLib.CayleyDickson.Tower.succEquiv`,
  `PaperLib.CayleyDickson.Tower.zeroLinearEquiv`, `PaperLib.CayleyDickson.Tower.succLinearEquiv`,
  `PaperLib.CayleyDickson.Tower.castParam`, `PaperLib.CayleyDickson.Tower.snocEquiv`,
  `PaperLib.CayleyDickson.Tower.mkZero`, `PaperLib.CayleyDickson.Tower.mkPair`,
  `PaperLib.CayleyDickson.Tower.fst`, `PaperLib.CayleyDickson.Tower.snd`,
  `PaperLib.CayleyDickson.Tower.inl`, `PaperLib.CayleyDickson.Tower.inr`,
  `PaperLib.CayleyDickson.Tower.doublingUnit`, `PaperLib.CayleyDickson.Tower.embedLe`,
  `PaperLib.CayleyDickson.Tower.stepProj`, `PaperLib.CayleyDickson.Tower.baseProj`
- `PaperLib.CayleyDickson.Tower.cdTrace`, `PaperLib.CayleyDickson.Tower.cdTraceLinearMap`,
  `PaperLib.CayleyDickson.Tower.cdNorm`, `PaperLib.CayleyDickson.Tower.self_add_star_eq_cdTrace`,
  `PaperLib.CayleyDickson.Tower.self_mul_star_eq_cdNorm`,
  `PaperLib.CayleyDickson.Tower.star_mul_self_eq_cdNorm`,
  `PaperLib.CayleyDickson.Tower.mul_self_eq_cdTrace_smul_sub_cdNorm`,
  `PaperLib.CayleyDickson.Tower.isTwoSidedInverse_of_cdNorm_isUnit`,
  `PaperLib.CayleyDickson.Tower.isTwoSidedInverse_inv_smul_star`,
  `PaperLib.CayleyDickson.Tower.exists_isTwoSidedInverse_of_cdNorm_ne_zero`,
  `PaperLib.CayleyDickson.Tower.two_mul_baseProj_eq_cdTrace`

## References

- R. D. Schafer, *On the algebras formed by the Cayley--Dickson process*, Amer. J. Math. **76**
  (1954), 435--446. DOI: `10.2307/2372583`.
- R. Brown, *On generalized Cayley--Dickson algebras*, Pacific J. Math. **20** (1967),
  415--422. DOI: `10.2140/pjm.1967.20.415`.
- K. McCrimmon, *Nonassociative algebras with scalar involution*, Pacific J. Math. **116**
  (1985), 85--109. DOI: `10.2140/pjm.1985.116.85`.
- J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145--205.
  DOI: `10.1090/s0273-0979-01-00934-x`.
- T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer Monographs in Mathematics, Springer, 2000. DOI: `10.1007/978-3-662-12622-6`.
* Cristina Flaut, Diana Savin, *Some remarks regarding l elements defined in algebras obtained
  by the Cayley-Dickson process*, arXiv:1807.05601 (2018) (source licensed under CC BY 4.0).
-/

namespace PaperLib

public section

namespace CayleyDickson

/-! ### 1. Congruence for parameterized Cayley–Dickson doubles -/

namespace Double

section Congr

variable {R A B : Type*} [Ring R] [NonAssocRing A] [StarRing A] [Module R A]
  [NonAssocRing B] [StarRing B] [Module R B]

/-- Ring isomorphism between parameterized Cayley–Dickson doubles `Double R A g₁` and
`Double R B g₂` induced by an `R`-linear, `star`-preserving ring isomorphism `e : A ≃+* B` and
equal doubling parameters `g₁ = g₂`. -/
@[expose] def congr {g₁ g₂ : R} (e : A ≃+* B)
    (hstar : ∀ a : A, e (star a) = star (e a))
    (hsmul : ∀ (r : R) (a : A), e (r • a) = r • e a) (hg : g₁ = g₂) :
    Double R A g₁ ≃+* Double R B g₂ where
  toFun x := ⟨e x.fst, e x.snd⟩
  invFun y := ⟨e.symm y.fst, e.symm y.snd⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    subst hg
    ext
    · simp only [mul_fst, map_add, map_mul, hsmul, hstar]
    · simp only [mul_snd, map_add, map_mul, hstar]
  map_add' x y := by ext <;> simp

/-- Definitional formula for `Double.congr`. -/
theorem congr_def {g₁ g₂ : R} (e : A ≃+* B)
    (hstar : ∀ a : A, e (star a) = star (e a))
    (hsmul : ∀ (r : R) (a : A), e (r • a) = r • e a) (hg : g₁ = g₂) (x : Double R A g₁) :
    congr e hstar hsmul hg x = ⟨e x.fst, e x.snd⟩ := rfl

@[simp, grind =] theorem congr_apply {g₁ g₂ : R} (e : A ≃+* B)
    (hstar : ∀ a : A, e (star a) = star (e a))
    (hsmul : ∀ (r : R) (a : A), e (r • a) = r • e a) (hg : g₁ = g₂) (x : Double R A g₁) :
    congr e hstar hsmul hg x = ⟨e x.fst, e x.snd⟩ := rfl

@[simp, grind =] theorem congr_symm_apply {g₁ g₂ : R} (e : A ≃+* B)
    (hstar : ∀ a : A, e (star a) = star (e a))
    (hsmul : ∀ (r : R) (a : A), e (r • a) = r • e a) (hg : g₁ = g₂) (y : Double R B g₂) :
    (congr e hstar hsmul hg).symm y = ⟨e.symm y.fst, e.symm y.snd⟩ := rfl

@[grind =] theorem congr_map_star {g₁ g₂ : R} (e : A ≃+* B)
    (hstar : ∀ a : A, e (star a) = star (e a))
    (hsmul : ∀ (r : R) (a : A), e (r • a) = r • e a) (hg : g₁ = g₂) (x : Double R A g₁) :
    congr e hstar hsmul hg (star x) = star (congr e hstar hsmul hg x) := by
  ext <;> simp [hstar]

@[grind =] theorem congr_map_smul {g₁ g₂ : R} (e : A ≃+* B)
    (hstar : ∀ a : A, e (star a) = star (e a))
    (hsmul : ∀ (r : R) (a : A), e (r • a) = r • e a) (hg : g₁ = g₂) (r : R)
    (x : Double R A g₁) :
    congr e hstar hsmul hg (r • x) = r • congr e hstar hsmul hg x := by
  ext <;> simp [hsmul]

end Congr

end Double

/-! ### 2. The iterated Cayley–Dickson tower `PaperLib.CayleyDickson.Tower` -/

/-- Recursive underlying carrier for the `t`-step iterated Cayley–Dickson algebra over `R` with
parameter tuple `γ : Fin t → R`. -/
@[expose] def TowerRepr (R : Type*) [CommRing R] : (t : ℕ) → (Fin t → R) → Type _
  | 0, _ => PaperLib.TrivialStarWrapper R
  | t + 1, γ => Double R (TowerRepr R t (Fin.init γ)) (γ (Fin.last t))

/-- Auxiliary algebraic structure bundle transported recursively across `TowerRepr`. -/
structure TowerOps (R : Type*) [CommRing R] (A : Type*) where
  /-- Unital nonassociative ring structure. -/
  nonAssocRing : NonAssocRing A
  /-- Ring involution structure. -/
  starRing : StarRing A
  /-- Left `R`-module structure. -/
  module : Module R A
  /-- Compatibility of left scalar multiplication with algebra multiplication. -/
  isScalarTower : @IsScalarTower R A A SMulZeroClass.toSMul
    (@instSMulOfMul A nonAssocRing.toMul) SMulZeroClass.toSMul
  /-- Compatibility of right multiplication with `R`-scalar multiplication. -/
  smulCommClass : @SMulCommClass R A A SMulZeroClass.toSMul
    (@instSMulOfMul A nonAssocRing.toMul)
  /-- `R`-linearity of the ring involution `star`. -/
  isLinearStar : StructurableAlgebra.IsLinearStar R A
  /-- Scalar-involution property over `R`. -/
  isScalarInvolution : @StructurableAlgebra.IsScalarInvolution R A _ nonAssocRing starRing module
    isScalarTower smulCommClass
  /-- Flexibility law `(x * y) * x = x * (y * x)`. -/
  isFlexible : @IsFlexible A nonAssocRing.toMul
  /-- Power-associativity of single-element powers. -/
  isPowerAssociative : @IsPowerAssociative A nonAssocRing.toMul

/-- Base-step algebraic bundle on `PaperLib.TrivialStarWrapper R`. -/
@[expose] def zeroTowerOps (R : Type*) [CommRing R] :
    TowerOps R (PaperLib.TrivialStarWrapper R) where
  nonAssocRing := inferInstance
  starRing := inferInstance
  module := inferInstance
  isScalarTower := inferInstance
  smulCommClass := inferInstance
  isLinearStar := inferInstance
  isScalarInvolution := inferInstance
  isFlexible := inferInstance
  isPowerAssociative := inferInstance

/-- Inductive doubling step for `TowerOps`, transporting all algebraic structures from `A` to
`Double R A γ`. -/
@[expose] def stepTowerOps {R : Type*} [CommRing R] {A : Type*} (γ : R) (p : TowerOps R A) :
    TowerOps R (Double R A γ) :=
  let _ := p.nonAssocRing
  let _ := p.starRing
  let _ := p.module
  let _ := p.isScalarTower
  let _ := p.smulCommClass
  let _ := p.isLinearStar
  let _ := p.isScalarInvolution
  let _ := p.isFlexible
  let _ := p.isPowerAssociative
  { nonAssocRing := inferInstance
    starRing := inferInstance
    module := inferInstance
    isScalarTower := inferInstance
    smulCommClass := inferInstance
    isLinearStar := inferInstance
    isScalarInvolution := inferInstance
    isFlexible := inferInstance
    isPowerAssociative := inferInstance }

/-- Recursive construction of `TowerOps R (TowerRepr R t γ)`. -/
@[expose] def towerReprOps (R : Type*) [CommRing R] :
    ∀ (t : ℕ) (γ : Fin t → R), TowerOps R (TowerRepr R t γ)
  | 0, _ => zeroTowerOps R
  | t + 1, γ => stepTowerOps (γ (Fin.last t)) (towerReprOps R t (Fin.init γ))

/-- The **`t`-step iterated Cayley–Dickson algebra** `A_t(R; γ)` over a commutative ring `R`
with parameters `γ : Fin t → R`, defined starting from `R` (with trivial involution) by applying
the parameterized Cayley–Dickson doubling process `t` times. -/
@[ext]
structure Tower (R : Type*) [CommRing R] (t : ℕ) (γ : Fin t → R) where
  /-- Underlying recursive Cayley–Dickson carrier element. -/
  toRepr : TowerRepr R t γ

namespace Tower

section Instances

variable {R : Type*} [CommRing R] {t : ℕ} {γ : Fin t → R}

@[instance_reducible]
instance instNonAssocRing : NonAssocRing (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  { zero := ⟨0⟩
    one := ⟨1⟩
    add x y := ⟨x.toRepr + y.toRepr⟩
    neg x := ⟨-x.toRepr⟩
    sub x y := ⟨x.toRepr - y.toRepr⟩
    mul x y := ⟨x.toRepr * y.toRepr⟩
    nsmul n x := ⟨n • x.toRepr⟩
    zsmul z x := ⟨z • x.toRepr⟩
    natCast n := ⟨n⟩
    intCast z := ⟨z⟩
    add_assoc x y z := Tower.ext (add_assoc x.toRepr y.toRepr z.toRepr)
    zero_add x := Tower.ext (zero_add x.toRepr)
    add_zero x := Tower.ext (add_zero x.toRepr)
    nsmul_zero x := Tower.ext (zero_nsmul x.toRepr)
    nsmul_succ n x := Tower.ext (succ_nsmul x.toRepr n)
    neg_add_cancel x := Tower.ext (neg_add_cancel x.toRepr)
    sub_eq_add_neg x y := Tower.ext (sub_eq_add_neg x.toRepr y.toRepr)
    zsmul_zero' x := Tower.ext (zero_zsmul x.toRepr)
    zsmul_succ' n x := Tower.ext (SubNegMonoid.zsmul_succ' n x.toRepr)
    zsmul_neg' n x := Tower.ext (SubNegMonoid.zsmul_neg' n x.toRepr)
    add_comm x y := Tower.ext (add_comm x.toRepr y.toRepr)
    left_distrib x y z := Tower.ext (left_distrib x.toRepr y.toRepr z.toRepr)
    right_distrib x y z := Tower.ext (right_distrib x.toRepr y.toRepr z.toRepr)
    zero_mul x := Tower.ext (zero_mul x.toRepr)
    mul_zero x := Tower.ext (mul_zero x.toRepr)
    one_mul x := Tower.ext (one_mul x.toRepr)
    mul_one x := Tower.ext (mul_one x.toRepr)
    natCast_zero := Tower.ext Nat.cast_zero
    natCast_succ n := Tower.ext (Nat.cast_succ n)
    intCast_ofNat n := Tower.ext (Int.cast_natCast n)
    intCast_negSucc n := Tower.ext (Int.cast_negSucc n) }

@[instance_reducible]
instance instStarRing : StarRing (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).starRing
  { star x := ⟨star x.toRepr⟩
    star_involutive x := Tower.ext (star_star x.toRepr)
    star_mul x y := Tower.ext (star_mul x.toRepr y.toRepr)
    star_add x y := Tower.ext (star_add x.toRepr y.toRepr) }

@[instance_reducible]
instance instModule : Module R (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).module
  { smul r x := ⟨r • x.toRepr⟩
    one_smul x := Tower.ext (one_smul R x.toRepr)
    mul_smul r s x := Tower.ext (mul_smul r s x.toRepr)
    smul_zero r := Tower.ext (smul_zero r)
    smul_add r x y := Tower.ext (smul_add r x.toRepr y.toRepr)
    add_smul r s x := Tower.ext (add_smul r s x.toRepr)
    zero_smul x := Tower.ext (zero_smul R x.toRepr) }

instance instIsScalarTower : IsScalarTower R (Tower R t γ) (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).module
  let _ := (towerReprOps R t γ).isScalarTower
  { smul_assoc r x y := Tower.ext (smul_assoc r x.toRepr y.toRepr) }

instance instSMulCommClass : SMulCommClass R (Tower R t γ) (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).module
  let _ := (towerReprOps R t γ).smulCommClass
  { smul_comm r x y := Tower.ext (smul_comm r x.toRepr y.toRepr) }

instance instIsLinearStar : StructurableAlgebra.IsLinearStar R (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).starRing
  let _ := (towerReprOps R t γ).module
  let _ := (towerReprOps R t γ).isLinearStar
  { star_smul r x := Tower.ext (StructurableAlgebra.star_smul r x.toRepr) }

instance instIsScalarInvolution :
    StructurableAlgebra.IsScalarInvolution R (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).starRing
  let _ := (towerReprOps R t γ).module
  let _ := (towerReprOps R t γ).isScalarTower
  let _ := (towerReprOps R t γ).smulCommClass
  let _ := (towerReprOps R t γ).isScalarInvolution
  { exists_trace x := by
      obtain ⟨c, hc⟩ := StructurableAlgebra.IsScalarInvolution.exists_trace (R := R) x.toRepr
      exact ⟨c, Tower.ext hc⟩
    exists_norm x := by
      obtain ⟨c, hc⟩ := StructurableAlgebra.IsScalarInvolution.exists_norm (R := R) x.toRepr
      exact ⟨c, Tower.ext hc⟩ }

instance instIsFlexible : IsFlexible (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).isFlexible
  { flexible x y := Tower.ext (IsFlexible.flexible x.toRepr y.toRepr) }

instance instIsPowerAssociative : IsPowerAssociative (Tower R t γ) :=
  let _ := (towerReprOps R t γ).nonAssocRing
  let _ := (towerReprOps R t γ).isPowerAssociative
  { rightMulPow_mul x a b := by
      have h : ∀ k : ℕ, (rightMulPow x k).toRepr = rightMulPow x.toRepr k := by
        intro k
        induction k with
        | zero => rw [rightMulPow_zero, rightMulPow_zero]
        | succ k ih =>
          rw [rightMulPow_succ, rightMulPow_succ]
          exact congrArg (x.toRepr * ·) ih
      apply Tower.ext
      change (rightMulPow x a).toRepr * (rightMulPow x b).toRepr =
        (rightMulPow x (a + b + 1)).toRepr
      rw [h a, h b, h (a + b + 1), IsPowerAssociative.rightMulPow_mul] }

/-- Default inhabitant `0` on `Tower R t γ`. -/
instance instInhabited : Inhabited (Tower R t γ) := ⟨0⟩

end Instances

section SizeInstances

variable {R : Type*} [CommRing R]

private lemma nontrivial_towerRepr_iff :
    ∀ {s : ℕ} (δ : Fin s → R), Nontrivial (TowerRepr R s δ) ↔ Nontrivial R
  | 0, _ => TrivialStarWrapper.nontrivial_iff
  | _ + 1, δ => Double.nontrivial_iff.trans (nontrivial_towerRepr_iff (Fin.init δ))

private lemma subsingleton_towerRepr_iff :
    ∀ {s : ℕ} (δ : Fin s → R), Subsingleton (TowerRepr R s δ) ↔ Subsingleton R
  | 0, _ => TrivialStarWrapper.subsingleton_iff
  | _ + 1, δ => Double.subsingleton_iff.trans (subsingleton_towerRepr_iff (Fin.init δ))

/-- `Tower R t γ` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial {t : ℕ} {γ : Fin t → R} [Nontrivial R] : Nontrivial (Tower R t γ) := by
  obtain ⟨a, b, hab⟩ := (nontrivial_towerRepr_iff (R := R) γ).mpr ‹Nontrivial R›
  exact ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg toRepr h)⟩⟩

/-- `Tower R t γ` is nontrivial if and only if `R` is nontrivial. -/
@[grind =] theorem nontrivial_iff {t : ℕ} {γ : Fin t → R} :
    Nontrivial (Tower R t γ) ↔ Nontrivial R := by
  refine ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ (nontrivial_towerRepr_iff (R := R) γ).mp ?_, fun _ ↦ inferInstance⟩
  exact ⟨⟨x.toRepr, y.toRepr, fun h ↦ hxy (Tower.ext h)⟩⟩

/-- `Tower R t γ` is a subsingleton whenever `R` is a subsingleton. -/
instance instSubsingleton {t : ℕ} {γ : Fin t → R} [Subsingleton R] : Subsingleton (Tower R t γ) :=
  have _ : Subsingleton (TowerRepr R t γ) := (subsingleton_towerRepr_iff (R := R) γ).mpr ‹_›
  ⟨fun _ _ ↦ Tower.ext (Subsingleton.elim _ _)⟩

/-- `Tower R t γ` is a subsingleton if and only if `R` is a subsingleton. -/
@[grind =] theorem subsingleton_iff {t : ℕ} {γ : Fin t → R} :
    Subsingleton (Tower R t γ) ↔ Subsingleton R := by
  refine ⟨fun _ ↦ (subsingleton_towerRepr_iff (R := R) γ).mp ?_, fun _ ↦ inferInstance⟩
  exact ⟨fun a b ↦ congrArg toRepr (Subsingleton.elim (Tower.mk a) (Tower.mk b))⟩

end SizeInstances

/-! ### 3. Base and doubling equivalences, step coordinates, and embeddings -/

section StepEquivs

variable (R : Type*) [CommRing R]

/-- At step `t = 0`, `Tower R 0 γ` is ring-isomorphic to `PaperLib.TrivialStarWrapper R`. -/
@[expose] def zeroEquiv (γ : Fin 0 → R) : Tower R 0 γ ≃+* PaperLib.TrivialStarWrapper R where
  toFun x := x.toRepr
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- At step `t = 0`, `Tower R 0 γ` is ring-isomorphic to the base ring `R`. -/
@[expose] def zeroEquivBase (γ : Fin 0 → R) : Tower R 0 γ ≃+* R :=
  (zeroEquiv R γ).trans (TrivialStarWrapper.ringEquivBase R)

/-- At step `t + 1`, `Tower R (t + 1) γ` is ring-isomorphic to the parameterized Cayley–Dickson
double `Double R (Tower R t (Fin.init γ)) (γ (Fin.last t))`. -/
@[expose] def succEquiv {t : ℕ} (γ : Fin (t + 1) → R) :
    Tower R (t + 1) γ ≃+* Double R (Tower R t (Fin.init γ)) (γ (Fin.last t)) where
  toFun x := ⟨⟨x.toRepr.fst⟩, ⟨x.toRepr.snd⟩⟩
  invFun p := ⟨⟨p.fst.toRepr, p.snd.toRepr⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `R`-linear equivalence `Tower R 0 γ ≃ₗ[R] R` at step `t = 0`. -/
@[expose] def zeroLinearEquiv (γ : Fin 0 → R) : Tower R 0 γ ≃ₗ[R] R where
  __ := zeroEquivBase R γ
  map_smul' _ _ := rfl

/-- `R`-linear equivalence `Tower R (t + 1) γ ≃ₗ[R] Tower R t (Fin.init γ) × Tower R t (Fin.init γ)`
at step `t + 1`. -/
@[expose] def succLinearEquiv {t : ℕ} (γ : Fin (t + 1) → R) :
    Tower R (t + 1) γ ≃ₗ[R] Tower R t (Fin.init γ) × Tower R t (Fin.init γ) where
  toFun x := Double.linearEquivProd R (succEquiv R γ x)
  invFun p := (succEquiv R γ).symm ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R}

/-- Base-level element constructor `mkZero r : Tower R 0 γ`. -/
@[expose] def mkZero {γ : Fin 0 → R} (r : R) : Tower R 0 γ := (zeroEquivBase R γ).symm r

/-- Definitional unfolding of `Tower.zeroEquiv`. -/
theorem zeroEquiv_def (γ : Fin 0 → R) (x : Tower R 0 γ) : zeroEquiv R γ x = x.toRepr := rfl

/-- Definitional unfolding of `Tower.zeroEquivBase`. -/
theorem zeroEquivBase_def (γ : Fin 0 → R) (x : Tower R 0 γ) :
    zeroEquivBase R γ x = x.toRepr.val := rfl

/-- Definitional unfolding of `Tower.mkZero`. -/
theorem mkZero_def {γ : Fin 0 → R} (r : R) :
    (mkZero r : Tower R 0 γ) = (zeroEquivBase R γ).symm r := rfl

@[simp, grind =] theorem zeroEquivBase_mkZero (γ : Fin 0 → R) (r : R) :
    zeroEquivBase R γ (mkZero r) = r := rfl

@[simp, grind =] theorem mkZero_zeroEquivBase (γ : Fin 0 → R) (x : Tower R 0 γ) :
    mkZero (zeroEquivBase R γ x) = x := rfl

@[grind =] theorem zeroEquiv_map_star (γ : Fin 0 → R) (x : Tower R 0 γ) :
    zeroEquiv R γ (star x) = star (zeroEquiv R γ x) := rfl

@[grind =] theorem zeroEquiv_map_smul (γ : Fin 0 → R) (r : R) (x : Tower R 0 γ) :
    zeroEquiv R γ (r • x) = r • zeroEquiv R γ x := rfl

@[grind =] theorem zeroEquivBase_map_star (γ : Fin 0 → R) (x : Tower R 0 γ) :
    zeroEquivBase R γ (star x) = zeroEquivBase R γ x := rfl

@[grind =] theorem zeroEquivBase_map_smul (γ : Fin 0 → R) (r : R) (x : Tower R 0 γ) :
    zeroEquivBase R γ (r • x) = r * zeroEquivBase R γ x := rfl

/-- Definitional unfolding of `Tower.succEquiv`. -/
theorem succEquiv_def {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    succEquiv R γ x = ⟨⟨x.toRepr.fst⟩, ⟨x.toRepr.snd⟩⟩ := rfl

@[simp, grind =] theorem succEquiv_apply {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    succEquiv R γ x = ⟨⟨x.toRepr.fst⟩, ⟨x.toRepr.snd⟩⟩ := rfl

@[simp, grind =] theorem succEquiv_symm_apply {t : ℕ} (γ : Fin (t + 1) → R)
    (p : Double R (Tower R t (Fin.init γ)) (γ (Fin.last t))) :
    (succEquiv R γ).symm p = ⟨⟨p.fst.toRepr, p.snd.toRepr⟩⟩ := rfl

@[grind =] theorem succEquiv_map_star {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    succEquiv R γ (star x) = star (succEquiv R γ x) := rfl

@[grind =] theorem succEquiv_symm_map_star {t : ℕ} (γ : Fin (t + 1) → R)
    (p : Double R (Tower R t (Fin.init γ)) (γ (Fin.last t))) :
    (succEquiv R γ).symm (star p) = star ((succEquiv R γ).symm p) := rfl

@[grind =] theorem succEquiv_map_smul {t : ℕ} (γ : Fin (t + 1) → R) (r : R)
    (x : Tower R (t + 1) γ) :
    succEquiv R γ (r • x) = r • succEquiv R γ x := rfl

@[grind =] theorem succEquiv_symm_map_smul {t : ℕ} (γ : Fin (t + 1) → R) (r : R)
    (p : Double R (Tower R t (Fin.init γ)) (γ (Fin.last t))) :
    (succEquiv R γ).symm (r • p) = r • (succEquiv R γ).symm p := rfl

@[simp, grind =] theorem zeroLinearEquiv_apply (γ : Fin 0 → R) (x : Tower R 0 γ) :
    zeroLinearEquiv R γ x = zeroEquivBase R γ x := rfl

@[simp, grind =] theorem zeroLinearEquiv_symm_apply (γ : Fin 0 → R) (r : R) :
    (zeroLinearEquiv R γ).symm r = mkZero r := rfl

@[simp, grind =] theorem succLinearEquiv_apply {t : ℕ} (γ : Fin (t + 1) → R)
    (x : Tower R (t + 1) γ) :
    succLinearEquiv R γ x = ((succEquiv R γ x).fst, (succEquiv R γ x).snd) := rfl

@[simp, grind =] theorem succLinearEquiv_symm_apply {t : ℕ} (γ : Fin (t + 1) → R)
    (p : Tower R t (Fin.init γ) × Tower R t (Fin.init γ)) :
    (succLinearEquiv R γ).symm p = (succEquiv R γ).symm ⟨p.1, p.2⟩ := rfl

end StepEquivs

section StepOperations

variable {R : Type*} [CommRing R]

/-- First coordinate in `Tower R t (Fin.init γ)` of an element `x : Tower R (t + 1) γ`. -/
@[expose] def fst {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    Tower R t (Fin.init γ) :=
  (succEquiv R γ x).fst

/-- Second coordinate in `Tower R t (Fin.init γ)` of an element `x : Tower R (t + 1) γ`. -/
@[expose] def snd {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    Tower R t (Fin.init γ) :=
  (succEquiv R γ x).snd

/-- Pair constructor `(a, b) ↦ mkPair a b` in `Tower R (t + 1) γ`. -/
@[expose] def mkPair {t : ℕ} {γ : Fin (t + 1) → R} (a b : Tower R t (Fin.init γ)) :
    Tower R (t + 1) γ :=
  (succEquiv R γ).symm ⟨a, b⟩

/-- Definitional unfolding of `Tower.fst`. -/
theorem fst_def {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    x.fst = (succEquiv R γ x).fst := rfl

/-- Definitional unfolding of `Tower.snd`. -/
theorem snd_def {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    x.snd = (succEquiv R γ x).snd := rfl

/-- Definitional unfolding of `Tower.mkPair`. -/
theorem mkPair_def {t : ℕ} {γ : Fin (t + 1) → R} (a b : Tower R t (Fin.init γ)) :
    mkPair a b = (succEquiv R γ).symm ⟨a, b⟩ := rfl

/-- Coordinate extensionality at step `t + 1`: elements with equal `fst` and `snd` agree. -/
theorem ext_succ {t : ℕ} {γ : Fin (t + 1) → R} {x y : Tower R (t + 1) γ}
    (hfst : x.fst = y.fst) (hsnd : x.snd = y.snd) : x = y :=
  (succEquiv R γ).injective (Double.ext hfst hsnd)

@[simp, grind =] theorem fst_mkPair {t : ℕ} {γ : Fin (t + 1) → R} (a b : Tower R t (Fin.init γ)) :
    (mkPair a b : Tower R (t + 1) γ).fst = a := rfl

@[simp, grind =] theorem snd_mkPair {t : ℕ} {γ : Fin (t + 1) → R} (a b : Tower R t (Fin.init γ)) :
    (mkPair a b : Tower R (t + 1) γ).snd = b := rfl

@[simp, grind =] theorem mkPair_fst_snd {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    mkPair x.fst x.snd = x := rfl

@[simp, grind =] theorem mkPair_inj {t : ℕ} {γ : Fin (t + 1) → R}
    {a₁ b₁ a₂ b₂ : Tower R t (Fin.init γ)} :
    (mkPair a₁ b₁ : Tower R (t + 1) γ) = mkPair a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨congrArg fst h, congrArg snd h⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

@[simp, grind =] theorem fst_zero {t : ℕ} {γ : Fin (t + 1) → R} :
    (0 : Tower R (t + 1) γ).fst = 0 := rfl

@[simp, grind =] theorem snd_zero {t : ℕ} {γ : Fin (t + 1) → R} :
    (0 : Tower R (t + 1) γ).snd = 0 := rfl

@[simp, grind =] theorem fst_one {t : ℕ} {γ : Fin (t + 1) → R} :
    (1 : Tower R (t + 1) γ).fst = 1 := rfl

@[simp, grind =] theorem snd_one {t : ℕ} {γ : Fin (t + 1) → R} :
    (1 : Tower R (t + 1) γ).snd = 0 := rfl

@[simp, grind =] theorem fst_add {t : ℕ} {γ : Fin (t + 1) → R} (x y : Tower R (t + 1) γ) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem snd_add {t : ℕ} {γ : Fin (t + 1) → R} (x y : Tower R (t + 1) γ) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem fst_neg {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    (-x).fst = -x.fst := rfl

@[simp, grind =] theorem snd_neg {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    (-x).snd = -x.snd := rfl

@[simp, grind =] theorem fst_sub {t : ℕ} {γ : Fin (t + 1) → R} (x y : Tower R (t + 1) γ) :
    (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem snd_sub {t : ℕ} {γ : Fin (t + 1) → R} (x y : Tower R (t + 1) γ) :
    (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem fst_smul {t : ℕ} {γ : Fin (t + 1) → R} (r : R)
    (x : Tower R (t + 1) γ) : (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem snd_smul {t : ℕ} {γ : Fin (t + 1) → R} (r : R)
    (x : Tower R (t + 1) γ) : (r • x).snd = r • x.snd := rfl

@[simp, grind =] theorem fst_star {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    (star x).fst = star x.fst := rfl

@[simp, grind =] theorem snd_star {t : ℕ} {γ : Fin (t + 1) → R} (x : Tower R (t + 1) γ) :
    (star x).snd = -x.snd := rfl

@[simp, grind =] theorem fst_mul {t : ℕ} {γ : Fin (t + 1) → R} (x y : Tower R (t + 1) γ) :
    (x * y).fst = x.fst * y.fst + γ (Fin.last t) • (star y.snd * x.snd) := rfl

@[simp, grind =] theorem snd_mul {t : ℕ} {γ : Fin (t + 1) → R} (x y : Tower R (t + 1) γ) :
    (x * y).snd = y.snd * x.fst + x.snd * star y.fst := rfl

@[grind =] theorem succEquiv_mkPair {t : ℕ} {γ : Fin (t + 1) → R}
    (a b : Tower R t (Fin.init γ)) : succEquiv R γ (mkPair a b) = ⟨a, b⟩ := rfl

@[simp, grind =] theorem mkPair_add {t : ℕ} {γ : Fin (t + 1) → R}
    (a b c d : Tower R t (Fin.init γ)) :
    (mkPair a b : Tower R (t + 1) γ) + mkPair c d = mkPair (a + c) (b + d) := rfl

@[simp, grind =] theorem neg_mkPair {t : ℕ} {γ : Fin (t + 1) → R}
    (a b : Tower R t (Fin.init γ)) :
    -(mkPair a b : Tower R (t + 1) γ) = mkPair (-a) (-b) := rfl

@[simp, grind =] theorem mkPair_sub {t : ℕ} {γ : Fin (t + 1) → R}
    (a b c d : Tower R t (Fin.init γ)) :
    (mkPair a b : Tower R (t + 1) γ) - mkPair c d = mkPair (a - c) (b - d) := rfl

@[simp, grind =] theorem smul_mkPair {t : ℕ} {γ : Fin (t + 1) → R} (r : R)
    (a b : Tower R t (Fin.init γ)) :
    r • (mkPair a b : Tower R (t + 1) γ) = mkPair (r • a) (r • b) := rfl

@[simp, grind =] theorem star_mkPair {t : ℕ} {γ : Fin (t + 1) → R}
    (a b : Tower R t (Fin.init γ)) :
    star (mkPair a b : Tower R (t + 1) γ) = mkPair (star a) (-b) := rfl

@[simp, grind =] theorem mkPair_mul {t : ℕ} {γ : Fin (t + 1) → R}
    (a b c d : Tower R t (Fin.init γ)) :
    (mkPair a b : Tower R (t + 1) γ) * mkPair c d =
      mkPair (a * c + γ (Fin.last t) • (star d * b)) (d * a + b * star c) := rfl

section Embeddings

variable (R)

/-- Canonical base-algebra embedding `Tower R t (Fin.init γ) →+* Tower R (t + 1) γ`. -/
@[expose] def inl {t : ℕ} (γ : Fin (t + 1) → R) :
    Tower R t (Fin.init γ) →+* Tower R (t + 1) γ where
  toFun a := mkPair a 0
  map_one' := rfl
  map_mul' _ _ := by apply ext_succ <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply ext_succ <;> simp

/-- Canonical second-slot additive embedding `Tower R t (Fin.init γ) →+ Tower R (t + 1) γ`. -/
@[expose] def inr {t : ℕ} (γ : Fin (t + 1) → R) :
    Tower R t (Fin.init γ) →+ Tower R (t + 1) γ where
  toFun a := mkPair 0 a
  map_zero' := rfl
  map_add' _ _ := by apply ext_succ <;> simp

/-- Canonical step doubling unit `⟨0, 1⟩ : Tower R (t + 1) γ`. -/
@[expose] def doublingUnit {t : ℕ} (γ : Fin (t + 1) → R) : Tower R (t + 1) γ := mkPair 0 1

variable {R}

/-- Definitional unfolding of `Tower.inl`. -/
theorem inl_def {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    inl R γ a = mkPair a 0 := rfl

/-- Definitional unfolding of `Tower.inr`. -/
theorem inr_def {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    inr R γ a = mkPair 0 a := rfl

/-- Definitional unfolding of `Tower.doublingUnit`. -/
theorem doublingUnit_def {t : ℕ} (γ : Fin (t + 1) → R) :
    doublingUnit R γ = mkPair 0 1 := rfl

@[simp, grind =] theorem fst_inl {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    (inl R γ a).fst = a := rfl

@[simp, grind =] theorem snd_inl {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    (inl R γ a).snd = 0 := rfl

@[simp, grind =] theorem fst_inr {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    (inr R γ a).fst = 0 := rfl

@[simp, grind =] theorem snd_inr {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    (inr R γ a).snd = a := rfl

@[simp, grind =] theorem fst_doublingUnit {t : ℕ} (γ : Fin (t + 1) → R) :
    (doublingUnit R γ).fst = 0 := rfl

@[simp, grind =] theorem snd_doublingUnit {t : ℕ} (γ : Fin (t + 1) → R) :
    (doublingUnit R γ).snd = 1 := rfl

/-- `Tower.inl` is injective. -/
theorem inl_injective {t : ℕ} (γ : Fin (t + 1) → R) :
    Function.Injective (inl R γ) := fun _ _ h ↦ congrArg fst h

/-- `Tower.inr` is injective. -/
theorem inr_injective {t : ℕ} (γ : Fin (t + 1) → R) :
    Function.Injective (inr R γ) := fun _ _ h ↦ congrArg snd h

@[simp, grind =] theorem inl_inj {t : ℕ} (γ : Fin (t + 1) → R)
    {a b : Tower R t (Fin.init γ)} : inl R γ a = inl R γ b ↔ a = b :=
  (inl_injective γ).eq_iff

@[simp, grind =] theorem inr_inj {t : ℕ} (γ : Fin (t + 1) → R)
    {a b : Tower R t (Fin.init γ)} : inr R γ a = inr R γ b ↔ a = b :=
  (inr_injective γ).eq_iff

@[simp, grind =] theorem star_inl {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    star (inl R γ a) = inl R γ (star a) := by apply ext_succ <;> simp

@[simp, grind =] theorem star_inr {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    star (inr R γ a) = -inr R γ a := by apply ext_succ <;> simp

@[simp, grind =] theorem inl_smul {t : ℕ} (γ : Fin (t + 1) → R) (r : R)
    (a : Tower R t (Fin.init γ)) : inl R γ (r • a) = r • inl R γ a := by apply ext_succ <;> simp

@[simp, grind =] theorem inr_smul {t : ℕ} (γ : Fin (t + 1) → R) (r : R)
    (a : Tower R t (Fin.init γ)) : inr R γ (r • a) = r • inr R γ a := by apply ext_succ <;> simp

@[simp, grind =] theorem star_doublingUnit {t : ℕ} (γ : Fin (t + 1) → R) :
    star (doublingUnit R γ) = -doublingUnit R γ := by apply ext_succ <;> simp

@[simp, grind =] theorem doublingUnit_mul_self {t : ℕ} (γ : Fin (t + 1) → R) :
    doublingUnit R γ * doublingUnit R γ = γ (Fin.last t) • (1 : Tower R (t + 1) γ) := by
  apply ext_succ <;> simp

@[simp, grind =] theorem inl_mul_doublingUnit {t : ℕ} (γ : Fin (t + 1) → R)
    (a : Tower R t (Fin.init γ)) : inl R γ a * doublingUnit R γ = inr R γ a := by
  apply ext_succ <;> simp

@[simp, grind =] theorem doublingUnit_mul_inl {t : ℕ} (γ : Fin (t + 1) → R)
    (a : Tower R t (Fin.init γ)) : doublingUnit R γ * inl R γ a = inr R γ (star a) := by
  apply ext_succ <;> simp

@[simp, grind =] theorem inl_mul_inr {t : ℕ} (γ : Fin (t + 1) → R)
    (a d : Tower R t (Fin.init γ)) : inl R γ a * inr R γ d = inr R γ (d * a) := by
  apply ext_succ <;> simp

@[simp, grind =] theorem inr_mul_inl {t : ℕ} (γ : Fin (t + 1) → R)
    (b c : Tower R t (Fin.init γ)) : inr R γ b * inl R γ c = inr R γ (b * star c) := by
  apply ext_succ <;> simp

@[simp, grind =] theorem inr_mul_inr {t : ℕ} (γ : Fin (t + 1) → R)
    (b d : Tower R t (Fin.init γ)) :
    inr R γ b * inr R γ d = γ (Fin.last t) • inl R γ (star d * b) := by
  apply ext_succ <;> simp

/-- Decomposition `x = inl R γ x.fst + inl R γ x.snd * doublingUnit R γ`. -/
theorem decomp_inl_doublingUnit {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    x = inl R γ x.fst + inl R γ x.snd * doublingUnit R γ := by
  apply ext_succ <;> simp

end Embeddings

end StepOperations

section CastAndSnoc

variable (R : Type*) [CommRing R]

/-- Parameter-transport ring isomorphism `Tower R t γ₁ ≃+* Tower R t γ₂` induced by `γ₁ = γ₂`. -/
@[expose] def castParam {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂) :
    Tower R t γ₁ ≃+* Tower R t γ₂ :=
  h ▸ RingEquiv.refl _

variable {R}

@[simp, grind =] theorem castParam_rfl {t : ℕ} (γ : Fin t → R) (x : Tower R t γ) :
    castParam R (rfl : γ = γ) x = x := rfl

@[grind =] theorem castParam_map_star {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂)
    (x : Tower R t γ₁) : castParam R h (star x) = star (castParam R h x) := by
  subst h; rfl

@[grind =] theorem castParam_map_smul {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂) (r : R)
    (x : Tower R t γ₁) : castParam R h (r • x) = r • castParam R h x := by
  subst h; rfl

@[grind =] theorem castParam_symm_map_star {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂)
    (y : Tower R t γ₂) : (castParam R h).symm (star y) = star ((castParam R h).symm y) := by
  subst h; rfl

@[grind =] theorem castParam_symm_map_smul {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂) (r : R)
    (y : Tower R t γ₂) : (castParam R h).symm (r • y) = r • (castParam R h).symm y := by
  subst h; rfl

variable (R)

/-- Clean doubling equivalence `Tower R (t + 1) (Fin.snoc γ v) ≃+* Double R (Tower R t γ) v`
for snoc-extended parameter tuples, avoiding `Fin.init` casts. -/
@[expose] def snocEquiv {t : ℕ} (γ : Fin t → R) (v : R) :
    Tower R (t + 1) (Fin.snoc γ v) ≃+* Double R (Tower R t γ) v :=
  (succEquiv R (Fin.snoc γ v)).trans
    (Double.congr
      (castParam R (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ R) v γ))
      (castParam_map_star _) (castParam_map_smul _)
      (Fin.snoc_last (α := fun _ : Fin (t + 1) ↦ R) v γ))

variable {R}

/-- Definitional formula for `Tower.snocEquiv`. -/
theorem snocEquiv_def {t : ℕ} (γ : Fin t → R) (v : R) (x : Tower R (t + 1) (Fin.snoc γ v)) :
    snocEquiv R γ v x =
      ⟨castParam R (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ R) v γ) x.fst,
        castParam R (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ R) v γ) x.snd⟩ := rfl

@[simp, grind =] theorem snocEquiv_apply {t : ℕ} (γ : Fin t → R) (v : R)
    (x : Tower R (t + 1) (Fin.snoc γ v)) :
    snocEquiv R γ v x =
      ⟨castParam R (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ R) v γ) x.fst,
        castParam R (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ R) v γ) x.snd⟩ := rfl

@[simp, grind =] theorem snocEquiv_symm_apply {t : ℕ} (γ : Fin t → R) (v : R)
    (p : Double R (Tower R t γ) v) :
    (snocEquiv R γ v).symm p =
      mkPair ((castParam R (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ R) v γ)).symm p.fst)
        ((castParam R (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ R) v γ)).symm p.snd) := rfl

@[grind =] theorem snocEquiv_map_star {t : ℕ} (γ : Fin t → R) (v : R)
    (x : Tower R (t + 1) (Fin.snoc γ v)) :
    snocEquiv R γ v (star x) = star (snocEquiv R γ v x) := by
  apply Double.ext <;> simp [castParam_map_star]

@[grind =] theorem snocEquiv_symm_map_star {t : ℕ} (γ : Fin t → R) (v : R)
    (p : Double R (Tower R t γ) v) :
    (snocEquiv R γ v).symm (star p) = star ((snocEquiv R γ v).symm p) := by
  apply ext_succ <;> simp [castParam_symm_map_star]

@[grind =] theorem snocEquiv_map_smul {t : ℕ} (γ : Fin t → R) (v : R) (r : R)
    (x : Tower R (t + 1) (Fin.snoc γ v)) :
    snocEquiv R γ v (r • x) = r • snocEquiv R γ v x := by
  apply Double.ext <;> simp [castParam_map_smul]

@[grind =] theorem snocEquiv_symm_map_smul {t : ℕ} (γ : Fin t → R) (v : R) (r : R)
    (p : Double R (Tower R t γ) v) :
    (snocEquiv R γ v).symm (r • p) = r • (snocEquiv R γ v).symm p := by
  apply ext_succ <;> simp [castParam_symm_map_smul]

variable (R) in
/-- Inductive embedding of `Tower R k` into `Tower R (k + d)` along initial parameter slices. -/
@[expose] def embedAdd (k : ℕ) :
    ∀ (d : ℕ) (γ : Fin (k + d) → R),
      Tower R k (fun i ↦ γ (Fin.castAdd d i)) →+* Tower R (k + d) γ
  | 0, _ => RingHom.id _
  | d + 1, γ => (inl R γ).comp (embedAdd k d (Fin.init γ))

theorem embedAdd_map_star (k : ℕ) :
    ∀ (d : ℕ) (γ : Fin (k + d) → R) (x : Tower R k (fun i ↦ γ (Fin.castAdd d i))),
      embedAdd R k d γ (star x) = star (embedAdd R k d γ x)
  | 0, _, _ => rfl
  | d + 1, γ, x =>
    let x' : Tower R k (fun i ↦ Fin.init γ (Fin.castAdd d i)) := x
    (congrArg (inl R γ) (embedAdd_map_star k d (Fin.init γ) x')).trans (star_inl γ _).symm

theorem embedAdd_map_smul (k : ℕ) :
    ∀ (d : ℕ) (γ : Fin (k + d) → R) (r : R) (x : Tower R k (fun i ↦ γ (Fin.castAdd d i))),
      embedAdd R k d γ (r • x) = r • embedAdd R k d γ x
  | 0, _, _, _ => rfl
  | d + 1, γ, r, x =>
    let x' : Tower R k (fun i ↦ Fin.init γ (Fin.castAdd d i)) := x
    (congrArg (inl R γ) (embedAdd_map_smul k d (Fin.init γ) r x')).trans (inl_smul γ r _)

theorem embedAdd_injective (k : ℕ) :
    ∀ (d : ℕ) (γ : Fin (k + d) → R), Function.Injective (embedAdd R k d γ)
  | 0, _ => Function.injective_id
  | d + 1, γ => (inl_injective γ).comp (embedAdd_injective k d (Fin.init γ))

/-- Dimension-cast transport `Tower R k γ₁ ≃+* Tower R t γ₂` along `h : k = t` and pointwise equal
parameters. -/
@[expose] def castStep {k t : ℕ} (h : k = t) {γ₁ : Fin k → R} {γ₂ : Fin t → R}
    (hγ : ∀ i : Fin k, γ₁ i = γ₂ (Fin.cast h i)) :
    Tower R k γ₁ ≃+* Tower R t γ₂ := by
  subst h
  exact castParam R (funext hγ)

theorem castStep_map_star {k t : ℕ} (h : k = t) {γ₁ : Fin k → R} {γ₂ : Fin t → R}
    (hγ : ∀ i : Fin k, γ₁ i = γ₂ (Fin.cast h i)) (x : Tower R k γ₁) :
    castStep h hγ (star x) = star (castStep h hγ x) := by
  subst h
  exact castParam_map_star _ x

theorem castStep_map_smul {k t : ℕ} (h : k = t) {γ₁ : Fin k → R} {γ₂ : Fin t → R}
    (hγ : ∀ i : Fin k, γ₁ i = γ₂ (Fin.cast h i)) (r : R) (x : Tower R k γ₁) :
    castStep h hγ (r • x) = r • castStep h hγ x := by
  subst h
  exact castParam_map_smul _ r x

variable (R)

/-- Canonical unital ring embedding of a lower-level algebra `A_k(R; γ|_k)` into `A_t(R; γ)` for
any `k ≤ t`. -/
@[expose] def embedLe {k t : ℕ} (hkt : k ≤ t) (γ : Fin t → R) :
    Tower R k (fun i ↦ γ (Fin.castLE hkt i)) →+* Tower R t γ :=
  let hadd : k + (t - k) = t := Nat.add_sub_of_le hkt
  let e1 : Tower R (k + (t - k)) (fun j ↦ γ (Fin.cast hadd j)) ≃+* Tower R t γ :=
    castStep hadd (fun _ ↦ rfl)
  e1.toRingHom.comp (embedAdd R k (t - k) (fun j ↦ γ (Fin.cast hadd j)))

variable {R}

/-- `Tower.embedLe` is injective. -/
theorem embedLe_injective {k t : ℕ} (hkt : k ≤ t) (γ : Fin t → R) :
    Function.Injective (embedLe R hkt γ) :=
  (castStep (Nat.add_sub_of_le hkt) _).injective.comp (embedAdd_injective k (t - k) _)

/-- `Tower.embedLe` commutes with `star`. -/
@[grind =] theorem embedLe_map_star {k t : ℕ} (hkt : k ≤ t) (γ : Fin t → R)
    (x : Tower R k (fun i ↦ γ (Fin.castLE hkt i))) :
    embedLe R hkt γ (star x) = star (embedLe R hkt γ x) := by
  dsimp only [embedLe, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [embedAdd_map_star, castStep_map_star]

/-- `Tower.embedLe` is `R`-linear. -/
@[grind =] theorem embedLe_map_smul {k t : ℕ} (hkt : k ≤ t) (γ : Fin t → R) (r : R)
    (x : Tower R k (fun i ↦ γ (Fin.castLE hkt i))) :
    embedLe R hkt γ (r • x) = r • embedLe R hkt γ x := by
  dsimp only [embedLe, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [embedAdd_map_smul, castStep_map_smul]

end CastAndSnoc

/-! ### 4. Scalar trace, scalar norm, and norm-unit invertibility -/

section TraceAndNorm

variable {R : Type*} [CommRing R]

/-- Recursive scalar trace `T : Tower R t γ → R`, given by `2 * val x` at `t = 0` and
`cdTrace x.fst` at step `t + 1`. -/
@[expose] def cdTrace : ∀ {t : ℕ} {γ : Fin t → R}, Tower R t γ → R
  | 0, γ, x => 2 * zeroEquivBase R γ x
  | _ + 1, _, x => cdTrace x.fst

/-- Recursive scalar norm `N : Tower R t γ → R`, given by `(val x) ^ 2` at `t = 0` and
`cdNorm x.fst - γ (Fin.last t) * cdNorm x.snd` at step `t + 1`. -/
@[expose] def cdNorm : ∀ {t : ℕ} {γ : Fin t → R}, Tower R t γ → R
  | 0, γ, x => zeroEquivBase R γ x * zeroEquivBase R γ x
  | t + 1, γ, x => cdNorm x.fst - γ (Fin.last t) * cdNorm x.snd

@[grind =] theorem cdTrace_zero_step (γ : Fin 0 → R) (x : Tower R 0 γ) :
    cdTrace x = 2 * zeroEquivBase R γ x := rfl

@[grind =] theorem cdTrace_succ_step {t : ℕ} (γ : Fin (t + 1) → R)
    (x : Tower R (t + 1) γ) : cdTrace x = cdTrace x.fst := rfl

@[grind =] theorem cdNorm_zero_step (γ : Fin 0 → R) (x : Tower R 0 γ) :
    cdNorm x = zeroEquivBase R γ x * zeroEquivBase R γ x := rfl

@[grind =] theorem cdNorm_succ_step {t : ℕ} (γ : Fin (t + 1) → R)
    (x : Tower R (t + 1) γ) : cdNorm x = cdNorm x.fst - γ (Fin.last t) * cdNorm x.snd := rfl

@[simp, grind =] theorem cdTrace_zero {t : ℕ} {γ : Fin t → R} :
    cdTrace (0 : Tower R t γ) = 0 := by
  induction t with
  | zero => rw [cdTrace_zero_step, map_zero, mul_zero]
  | succ t ih => rw [cdTrace_succ_step, fst_zero, ih]

@[simp, grind =] theorem cdTrace_one {t : ℕ} {γ : Fin t → R} :
    cdTrace (1 : Tower R t γ) = 2 := by
  induction t with
  | zero => rw [cdTrace_zero_step, map_one, mul_one]
  | succ t ih => rw [cdTrace_succ_step, fst_one, ih]

@[simp, grind =] theorem cdTrace_add {t : ℕ} {γ : Fin t → R} (x y : Tower R t γ) :
    cdTrace (x + y) = cdTrace x + cdTrace y := by
  induction t with
  | zero => rw [cdTrace_zero_step, cdTrace_zero_step, cdTrace_zero_step, map_add, mul_add]
  | succ t ih => rw [cdTrace_succ_step, cdTrace_succ_step, cdTrace_succ_step, fst_add, ih]

@[simp, grind =] theorem cdTrace_neg {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    cdTrace (-x) = -cdTrace x := by
  induction t with
  | zero => rw [cdTrace_zero_step, cdTrace_zero_step, map_neg, mul_neg]
  | succ t ih => rw [cdTrace_succ_step, cdTrace_succ_step, fst_neg, ih]

@[simp, grind =] theorem cdTrace_sub {t : ℕ} {γ : Fin t → R} (x y : Tower R t γ) :
    cdTrace (x - y) = cdTrace x - cdTrace y := by
  induction t with
  | zero => rw [cdTrace_zero_step, cdTrace_zero_step, cdTrace_zero_step, map_sub, mul_sub]
  | succ t ih => rw [cdTrace_succ_step, cdTrace_succ_step, cdTrace_succ_step, fst_sub, ih]

@[simp, grind =] theorem cdTrace_smul {t : ℕ} {γ : Fin t → R} (r : R) (x : Tower R t γ) :
    cdTrace (r • x) = r * cdTrace x := by
  induction t with
  | zero => rw [cdTrace_zero_step, cdTrace_zero_step, zeroEquivBase_map_smul]; ring
  | succ t ih => rw [cdTrace_succ_step, cdTrace_succ_step, fst_smul, ih]

@[simp, grind =] theorem cdTrace_star {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    cdTrace (star x) = cdTrace x := by
  induction t with
  | zero => rw [cdTrace_zero_step, cdTrace_zero_step, zeroEquivBase_map_star]
  | succ t ih => rw [cdTrace_succ_step, cdTrace_succ_step, fst_star, ih]

@[simp, grind =] theorem cdTrace_inl {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    cdTrace (inl R γ a) = cdTrace a := by rw [cdTrace_succ_step, fst_inl]

@[simp, grind =] theorem cdTrace_inr {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    cdTrace (inr R γ a) = 0 := by rw [cdTrace_succ_step, fst_inr, cdTrace_zero]

@[simp, grind =] theorem cdTrace_doublingUnit {t : ℕ} (γ : Fin (t + 1) → R) :
    cdTrace (doublingUnit R γ) = 0 := by rw [cdTrace_succ_step, fst_doublingUnit, cdTrace_zero]

variable (R) in
/-- Bundled `R`-linear trace form `Tower R t γ →ₗ[R] R`. -/
@[expose] def cdTraceLinearMap {t : ℕ} (γ : Fin t → R) :
    Tower R t γ →ₗ[R] R where
  toFun := cdTrace
  map_add' := cdTrace_add
  map_smul' := cdTrace_smul

@[simp, grind =] theorem cdTraceLinearMap_apply {t : ℕ} (γ : Fin t → R) (x : Tower R t γ) :
    cdTraceLinearMap R γ x = cdTrace x := rfl

@[simp, grind =] theorem cdNorm_zero {t : ℕ} {γ : Fin t → R} :
    cdNorm (0 : Tower R t γ) = 0 := by
  induction t with
  | zero => rw [cdNorm_zero_step, map_zero, mul_zero]
  | succ t ih => rw [cdNorm_succ_step, fst_zero, snd_zero, ih, mul_zero, sub_zero]

@[simp, grind =] theorem cdNorm_one {t : ℕ} {γ : Fin t → R} :
    cdNorm (1 : Tower R t γ) = 1 := by
  induction t with
  | zero => rw [cdNorm_zero_step, map_one, mul_one]
  | succ t ih => rw [cdNorm_succ_step, fst_one, snd_one, ih, cdNorm_zero, mul_zero, sub_zero]

@[simp, grind =] theorem cdNorm_neg {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    cdNorm (-x) = cdNorm x := by
  induction t with
  | zero => rw [cdNorm_zero_step, cdNorm_zero_step, map_neg, neg_mul_neg]
  | succ t ih => rw [cdNorm_succ_step, cdNorm_succ_step, fst_neg, snd_neg, ih, ih]

@[simp, grind =] theorem cdNorm_star {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    cdNorm (star x) = cdNorm x := by
  induction t with
  | zero => rw [cdNorm_zero_step, cdNorm_zero_step, zeroEquivBase_map_star]
  | succ t ih => rw [cdNorm_succ_step, cdNorm_succ_step, fst_star, snd_star, ih, cdNorm_neg]

@[simp, grind =] theorem cdNorm_smul {t : ℕ} {γ : Fin t → R} (r : R) (x : Tower R t γ) :
    cdNorm (r • x) = r ^ 2 * cdNorm x := by
  induction t with
  | zero => rw [cdNorm_zero_step, cdNorm_zero_step, zeroEquivBase_map_smul]; ring
  | succ t ih => rw [cdNorm_succ_step, cdNorm_succ_step, fst_smul, snd_smul, ih, ih]; ring

@[simp, grind =] theorem cdNorm_mkPair {t : ℕ} {γ : Fin (t + 1) → R}
    (a b : Tower R t (Fin.init γ)) :
    cdNorm (mkPair a b : Tower R (t + 1) γ) = cdNorm a - γ (Fin.last t) * cdNorm b := rfl

@[simp, grind =] theorem cdNorm_inl {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    cdNorm (inl R γ a) = cdNorm a := by simp [cdNorm_succ_step]

@[simp, grind =] theorem cdNorm_inr {t : ℕ} (γ : Fin (t + 1) → R) (a : Tower R t (Fin.init γ)) :
    cdNorm (inr R γ a) = -(γ (Fin.last t) * cdNorm a) := by simp [cdNorm_succ_step]

@[simp, grind =] theorem cdNorm_doublingUnit {t : ℕ} (γ : Fin (t + 1) → R) :
    cdNorm (doublingUnit R γ) = -γ (Fin.last t) := by simp [cdNorm_succ_step]

@[grind =] theorem cdTrace_castParam {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂)
    (x : Tower R t γ₁) : cdTrace (castParam R h x) = cdTrace x := by subst h; rfl

@[grind =] theorem cdTrace_castParam_symm {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂)
    (y : Tower R t γ₂) : cdTrace ((castParam R h).symm y) = cdTrace y := by subst h; rfl

@[grind =] theorem cdNorm_castParam {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂)
    (x : Tower R t γ₁) : cdNorm (castParam R h x) = cdNorm x := by subst h; rfl

@[grind =] theorem cdNorm_castParam_symm {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂)
    (y : Tower R t γ₂) : cdNorm ((castParam R h).symm y) = cdNorm y := by subst h; rfl

@[grind =] theorem cdTrace_snoc {t : ℕ} (γ : Fin t → R) (v : R) (a b : Tower R t γ) :
    cdTrace ((snocEquiv R γ v).symm ⟨a, b⟩) = cdTrace a := by
  rw [snocEquiv_symm_apply, cdTrace_succ_step, fst_mkPair, cdTrace_castParam_symm]

@[grind =] theorem cdNorm_snoc {t : ℕ} (γ : Fin t → R) (v : R) (a b : Tower R t γ) :
    cdNorm ((snocEquiv R γ v).symm ⟨a, b⟩) = cdNorm a - v * cdNorm b := by
  rw [snocEquiv_symm_apply, cdNorm_mkPair, cdNorm_castParam_symm, cdNorm_castParam_symm,
    Fin.snoc_last (α := fun _ : Fin (t + 1) ↦ R) v γ]

private theorem cdNorm_castStep {k t : ℕ} (h : k = t) {γ₁ : Fin k → R} {γ₂ : Fin t → R}
    (hγ : ∀ i : Fin k, γ₁ i = γ₂ (Fin.cast h i)) (x : Tower R k γ₁) :
    cdNorm (castStep h hγ x) = cdNorm x := by
  subst h
  exact cdNorm_castParam _ x

@[grind =] theorem cdNorm_embedLe {k t : ℕ} (hkt : k ≤ t) (γ : Fin t → R)
    (x : Tower R k (fun i ↦ γ (Fin.castLE hkt i))) : cdNorm (embedLe R hkt γ x) = cdNorm x := by
  dsimp only [embedLe, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  have hemb : ∀ (d : ℕ) (δ : Fin (k + d) → R)
      (z : Tower R k (fun i ↦ δ (Fin.castAdd d i))), cdNorm (embedAdd R k d δ z) = cdNorm z := by
    intro d
    induction d with
    | zero => intro δ z; rfl
    | succ d ih =>
      intro δ z
      let z' : Tower R k (fun i ↦ Fin.init δ (Fin.castAdd d i)) := z
      change cdNorm (inl R δ (embedAdd R k d (Fin.init δ) z')) = cdNorm z'
      rw [cdNorm_inl, ih (Fin.init δ) z']
  rw [cdNorm_castStep, hemb]

/-- Every element `x : Tower R t γ` satisfies `x + star x = cdTrace x • 1`. -/
theorem self_add_star_eq_cdTrace {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    x + star x = cdTrace x • (1 : Tower R t γ) := by
  induction t with
  | zero =>
    apply (zeroEquivBase R γ).injective
    rw [map_add, zeroEquivBase_map_star, cdTrace_zero_step, zeroEquivBase_map_smul, map_one,
      mul_one, two_mul]
  | succ t ih =>
    apply ext_succ
    · simp only [fst_add, fst_star, fst_smul, fst_one, cdTrace_succ_step, ih]
    · simp

/-- Mirror form `star x + x = cdTrace x • 1`. -/
theorem star_add_self_eq_cdTrace {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    star x + x = cdTrace x • (1 : Tower R t γ) := by
  rw [add_comm, self_add_star_eq_cdTrace]

/-- Every element `x : Tower R t γ` satisfies `x * star x = cdNorm x • 1`. -/
theorem self_mul_star_eq_cdNorm {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    x * star x = cdNorm x • (1 : Tower R t γ) := by
  induction t with
  | zero =>
    apply (zeroEquivBase R γ).injective
    rw [map_mul, zeroEquivBase_map_star, cdNorm_zero_step, zeroEquivBase_map_smul, map_one,
      mul_one]
  | succ t ih =>
    have hsn := StructurableAlgebra.IsScalarInvolution.star_mul_self_eq_mul_star R x.snd
    apply ext_succ
    · simp only [fst_mul, fst_star, snd_star, star_neg, neg_mul, smul_neg, ih, hsn,
        smul_smul, cdNorm_succ_step, fst_smul, fst_one, sub_eq_add_neg]
      rw [add_smul, neg_smul]
    · simp [star_star]

/-- Every element `x : Tower R t γ` satisfies `star x * x = cdNorm x • 1`. -/
theorem star_mul_self_eq_cdNorm {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    star x * x = cdNorm x • (1 : Tower R t γ) := by
  rw [StructurableAlgebra.IsScalarInvolution.star_mul_self_eq_mul_star R x,
    self_mul_star_eq_cdNorm]

/-- Quadratic rank-two equation `x * x = cdTrace x • x - cdNorm x • 1` in `Tower R t γ`. -/
theorem mul_self_eq_cdTrace_smul_sub_cdNorm {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    x * x = cdTrace x • x - cdNorm x • (1 : Tower R t γ) := by
  have hstar : star x = cdTrace x • (1 : Tower R t γ) - x :=
    eq_sub_of_add_eq' (self_add_star_eq_cdTrace x)
  have hmul : x * star x = cdTrace x • x - x * x := by
    rw [hstar, mul_sub, mul_smul_comm, mul_one]
  rw [self_mul_star_eq_cdNorm] at hmul
  calc
    x * x = cdTrace x • x - (cdTrace x • x - x * x) := by abel
    _ = cdTrace x • x - cdNorm x • (1 : Tower R t γ) := by rw [← hmul]

/-- **Norm-unit two-sided invertibility**: if `IsUnit (cdNorm x)`, then
`Ring.inverse (cdNorm x) • star x` is a two-sided inverse of `x` in `Tower R t γ`. -/
theorem isTwoSidedInverse_of_cdNorm_isUnit {t : ℕ} {γ : Fin t → R} {x : Tower R t γ}
    (hx : IsUnit (cdNorm x)) :
    NonAssocRing.IsTwoSidedInverse x (Ring.inverse (cdNorm x) • star x) :=
  StructurableAlgebra.isTwoSidedInverse_of_mul_star_eq_smul_one (R := R)
    (self_mul_star_eq_cdNorm x) hx

/-- Over a field `K`, any element `x : Tower K t γ` with `cdNorm x ≠ 0` has explicit two-sided
inverse `(cdNorm x)⁻¹ • star x`. -/
theorem isTwoSidedInverse_inv_smul_star {K : Type*} [Field K] {t : ℕ} {γ : Fin t → K}
    {x : Tower K t γ} (hx : cdNorm x ≠ 0) :
    NonAssocRing.IsTwoSidedInverse x ((cdNorm x)⁻¹ • star x) := by
  simpa [Ring.inverse_eq_inv] using isTwoSidedInverse_of_cdNorm_isUnit hx.isUnit

/-- Over a field `K`, any element `x : Tower K t γ` with `cdNorm x ≠ 0` is two-sided invertible in
`Tower K t γ`. -/
theorem exists_isTwoSidedInverse_of_cdNorm_ne_zero {K : Type*} [Field K] {t : ℕ} {γ : Fin t → K}
    {x : Tower K t γ} (hx : cdNorm x ≠ 0) :
    ∃ y : Tower K t γ, NonAssocRing.IsTwoSidedInverse x y :=
  ⟨(cdNorm x)⁻¹ • star x, isTwoSidedInverse_inv_smul_star hx⟩

end TraceAndNorm

section Projections

variable (R : Type*) [CommRing R]

/-- One-step `R`-linear projection `Tower R (t + 1) γ →ₗ[R] Tower R t (Fin.init γ)`
taking the first coordinate `fst`. -/
@[expose] def stepProj {t : ℕ} (γ : Fin (t + 1) → R) :
    Tower R (t + 1) γ →ₗ[R] Tower R t (Fin.init γ) where
  toFun := fst
  map_add' := fst_add
  map_smul' := fst_smul

variable {R}

/-- Definitional unfolding of `Tower.stepProj`. -/
theorem stepProj_def {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    stepProj R γ x = x.fst := rfl

@[simp, grind =] theorem stepProj_apply {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    stepProj R γ x = x.fst := rfl

@[simp, grind =] theorem stepProj_inl {t : ℕ} (γ : Fin (t + 1) → R)
    (a : Tower R t (Fin.init γ)) : stepProj R γ (inl R γ a) = a := rfl

@[simp, grind =] theorem stepProj_inr {t : ℕ} (γ : Fin (t + 1) → R)
    (a : Tower R t (Fin.init γ)) : stepProj R γ (inr R γ a) = 0 := rfl

@[simp, grind =] theorem stepProj_star {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    stepProj R γ (star x) = star (stepProj R γ x) := rfl

@[simp, grind =] theorem stepProj_one {t : ℕ} (γ : Fin (t + 1) → R) :
    stepProj R γ (1 : Tower R (t + 1) γ) = 1 := rfl

/-- Product formula for `stepProj R γ (x * star y)`. -/
theorem stepProj_mul_star {t : ℕ} (γ : Fin (t + 1) → R) (x y : Tower R (t + 1) γ) :
    stepProj R γ (x * star y) =
      x.fst * star y.fst - γ (Fin.last t) • (star y.snd * x.snd) := by
  rw [stepProj_apply, fst_mul, fst_star, snd_star, star_neg, neg_mul, smul_neg, ← sub_eq_add_neg]

variable (R) in
/-- Canonical `R`-linear projection `Tower R t γ →ₗ[R] R` onto the base ring `R`. -/
@[expose] def baseProj : ∀ {t : ℕ} (γ : Fin t → R), Tower R t γ →ₗ[R] R
  | 0, γ => (zeroLinearEquiv R γ).toLinearMap
  | _ + 1, γ => (baseProj (Fin.init γ)).comp (stepProj R γ)

@[simp, grind =] theorem baseProj_zero (γ : Fin 0 → R) (x : Tower R 0 γ) :
    baseProj R γ x = zeroEquivBase R γ x := rfl

@[simp, grind =] theorem baseProj_succ {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    baseProj R γ x = baseProj R (Fin.init γ) x.fst := rfl

@[grind =] theorem baseProj_castParam {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂)
    (x : Tower R t γ₁) : baseProj R γ₂ (castParam R h x) = baseProj R γ₁ x := by
  subst h; rfl

private theorem baseProj_castStep {k t : ℕ} (h : k = t) {γ₁ : Fin k → R} {γ₂ : Fin t → R}
    (hγ : ∀ i : Fin k, γ₁ i = γ₂ (Fin.cast h i)) (x : Tower R k γ₁) :
    baseProj R γ₂ (castStep h hγ x) = baseProj R γ₁ x := by
  subst h; exact baseProj_castParam _ x

@[simp, grind =] theorem baseProj_inl {t : ℕ} (γ : Fin (t + 1) → R)
    (a : Tower R t (Fin.init γ)) :
    baseProj R γ (inl R γ a) = baseProj R (Fin.init γ) a := rfl

@[grind =] theorem baseProj_inr {t : ℕ} (γ : Fin (t + 1) → R)
    (a : Tower R t (Fin.init γ)) :
    baseProj R γ (inr R γ a) = 0 := by
  rw [baseProj_succ, fst_inr, map_zero]

@[simp, grind =] theorem baseProj_star {t : ℕ} (γ : Fin t → R) (x : Tower R t γ) :
    baseProj R γ (star x) = baseProj R γ x := by
  induction t with
  | zero => exact zeroEquivBase_map_star γ x
  | succ t ih => exact ih (Fin.init γ) x.fst

@[simp, grind =] theorem baseProj_one {t : ℕ} (γ : Fin t → R) :
    baseProj R γ (1 : Tower R t γ) = 1 := by
  induction t with
  | zero => exact map_one (zeroEquivBase R γ)
  | succ t ih => exact ih (Fin.init γ)

@[simp, grind =] theorem baseProj_embedLe_zero {t : ℕ} (γ : Fin t → R) (r : R) :
    baseProj R γ (embedLe R (Nat.zero_le t) γ (mkZero r)) = r := by
  dsimp only [embedLe, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [baseProj_castStep]
  have hemb : ∀ (d : ℕ) (δ : Fin (0 + d) → R)
      (z : Tower R 0 (fun i ↦ δ (Fin.castAdd d i))),
      baseProj R δ (embedAdd R 0 d δ z) = zeroEquivBase R _ z := by
    intro d
    induction d with
    | zero => intro δ z; rfl
    | succ d ih =>
      intro δ z
      let z' : Tower R 0 (fun i ↦ Fin.init δ (Fin.castAdd d i)) := z
      change baseProj R δ (inl R δ (embedAdd R 0 d (Fin.init δ) z')) = zeroEquivBase R _ z'
      rw [baseProj_inl, ih (Fin.init δ) z']
  rw [hemb, zeroEquivBase_mkZero]

/-- Relation between `baseProj` and `cdTrace`: `2 * baseProj R γ x = cdTrace x`. -/
theorem two_mul_baseProj_eq_cdTrace {t : ℕ} (γ : Fin t → R) (x : Tower R t γ) :
    2 * baseProj R γ x = cdTrace x := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih (Fin.init γ) x.fst

end Projections

end Tower

end CayleyDickson

end -- public section

end PaperLib
