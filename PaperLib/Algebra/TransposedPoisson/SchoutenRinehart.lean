module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
public import PaperLib.Algebra.TransposedPoisson.ExteriorAtiyah
public import PaperLib.Algebra.TransposedPoisson.Gerstenhaber

import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Bundled Lie–Rinehart Structures and the Schouten–Rinehart Gerstenhaber Bracket

This module constructs the Schouten–Rinehart Gerstenhaber calculus on exterior algebras
`ExteriorAlgebra A L` over an arbitrary commutative ring `R` and commutative unital `R`-algebra
`A`, unconditionally in all characteristics:

1. **Bundled Lie–Rinehart structures**:
   `LieRinehartStructure R A L`, equipped with extensionality, skew-symmetry, left-slot Leibniz
   rule, the trivial structure `LieRinehartStructure.trivial`, and the canonical constructor
   `LieRinehartStructure.ofLieRinehartAlgebra` from `[LieRinehartAlgebra R A L]`.
2. **Schouten–Rinehart bracket via the graded operator jet algebra**:
   `LieRinehartStructure.schoutenRinehartBracket` constructed unconditionally over any commutative
   rings `R` and `A` via a 2-component graded derivation jet algebra (`SRJet`), together with
   generator evaluation `@[simp, grind =]` lemmas, alternating degree-`1` self-bracket vanishing
   `schoutenRinehartBracket_ι_self`, and `isGerstenhaberAlgebra_schoutenRinehartBracket`.
3. **Typeclass Schouten–Rinehart API, generator uniqueness, and `[Nontrivial R]` witnesses**:
   `LieRinehartAlgebra.schoutenRinehartBracket`, Gerstenhaber instance theorem
   `LieRinehartAlgebra.isGerstenhaberAlgebra_schoutenRinehartBracket`, generator extensionality
   `LieRinehartAlgebra.gerstenhaber_exterior_ext`, uniqueness
   `LieRinehartAlgebra.eq_schoutenRinehartBracket`, trivial-case vanishing
   `LieRinehartAlgebra.schoutenRinehartBracket_trivial_eq_zero`, and `[Nontrivial R]` separation
   witnesses on `Polynomial R`.

Huebschmann's correspondence, characteristic-`2` sharpness, complete transposed Gerstenhaber
rigidity, low-degree exterior-annihilator obstructions, the field case, and gauge Lie–Rinehart
rigidity are established in `PaperLib.Algebra.TransposedPoisson.Huebschmann`.

## Main declarations

- `LieRinehartStructure`, `LieRinehartStructure.trivial`,
  `LieRinehartStructure.ofLieRinehartAlgebra`, `LieRinehartStructure.bracket_skew`,
  `LieRinehartStructure.bracket_smul_left`.
- `LieRinehartStructure.schoutenRinehartBracket`,
  `LieRinehartStructure.schoutenRinehartBracket_algebraMap_algebraMap`,
  `LieRinehartStructure.schoutenRinehartBracket_ι_algebraMap`,
  `LieRinehartStructure.schoutenRinehartBracket_algebraMap_ι`,
  `LieRinehartStructure.schoutenRinehartBracket_ι_ι`,
  `LieRinehartStructure.schoutenRinehartBracket_ι_self`,
  `LieRinehartStructure.isGerstenhaberAlgebra_schoutenRinehartBracket`,
  `LieRinehartStructure.schoutenRinehartBracket_trivial`.
- `LieRinehartAlgebra.schoutenRinehartBracket`, `LieRinehartAlgebra.schoutenRinehartBracket_def`,
  `LieRinehartAlgebra.schoutenRinehartBracket_ι_self`,
  `LieRinehartAlgebra.isGerstenhaberAlgebra_schoutenRinehartBracket`,
  `LieRinehartAlgebra.gerstenhaber_exterior_ext`,
  `LieRinehartAlgebra.eq_schoutenRinehartBracket`,
  `LieRinehartAlgebra.schoutenRinehartBracket_trivial_eq_zero`,
  `LieRinehartAlgebra.schoutenRinehartBracket_polynomialDerivativeAction_ne_zero`.
-/

@[expose] public section

open scoped DirectSum LieRinehartAlgebra

/-! ### 1. Bundled Lie–Rinehart structures -/

/-- A bundled **Lie–Rinehart structure** on an `(R, A)`-module `L`, consisting of an `A`-linear
anchor `L →ₗ[A] Derivation R A A` and an alternating `R`-bilinear Lie bracket satisfying the
Lie–Rinehart Leibniz rule and anchor bracket homomorphism law. -/
@[ext]
structure LieRinehartStructure (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] where
  /-- The `A`-linear anchor map `L →ₗ[A] Derivation R A A`. -/
  anchor : L →ₗ[A] Derivation R A A
  /-- The `R`-bilinear Lie bracket `L →ₗ[R] L →ₗ[R] L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- Alternating property `[x, x] = 0`. -/
  bracket_self : ∀ x : L, bracket x x = 0
  /-- Jacobi identity `[x, [y, z]] = [[x, y], z] + [y, [x, z]]`. -/
  bracket_jacobi : ∀ x y z : L,
    bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z)
  /-- Right Leibniz rule `[x, a • y] = a • [x, y] + anchor x a • y`. -/
  bracket_smul_right : ∀ (x y : L) (a : A),
    bracket x (a • y) = a • bracket x y + anchor x a • y
  /-- Anchor preserves the Lie bracket `anchor [x, y] = [anchor x, anchor y]`. -/
  anchor_bracket : ∀ x y : L, anchor (bracket x y) = ⁅anchor x, anchor y⁆

namespace LieRinehartStructure

section Basic

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L]

/-- Skew-symmetry `[y, x] = -[x, y]` of a bundled `LieRinehartStructure`. -/
theorem bracket_skew (S : LieRinehartStructure R A L) (x y : L) :
    S.bracket y x = -S.bracket x y := by
  have h := S.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, S.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Left-slot Leibniz rule `[a • x, y] = a • [x, y] - anchor y a • x`. -/
theorem bracket_smul_left (S : LieRinehartStructure R A L) (a : A) (x y : L) :
    S.bracket (a • x) y = a • S.bracket x y - S.anchor y a • x := by
  rw [← neg_neg (S.bracket (a • x) y), ← S.bracket_skew, S.bracket_smul_right,
    S.bracket_skew, smul_neg, neg_add, neg_neg, sub_eq_add_neg]

variable (R A L) in
/-- The **trivial Lie–Rinehart structure** on `L` with zero anchor and zero bracket. -/
def trivial : LieRinehartStructure R A L where
  anchor := 0
  bracket := 0
  bracket_self _ := rfl
  bracket_jacobi _ _ _ := by simp
  bracket_smul_right _ _ _ := by simp
  anchor_bracket _ _ := by simp

@[simp, grind =] theorem trivial_anchor : (trivial R A L).anchor = 0 := rfl

@[simp, grind =] theorem trivial_bracket : (trivial R A L).bracket = 0 := rfl

end Basic

section OfLieRinehartAlgebra

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieAlgebra R L] [LieRinehartAlgebra R A L]

/-- Package a typeclass `[LieRinehartAlgebra R A L]` as a bundled `LieRinehartStructure R A L`. -/
def ofLieRinehartAlgebra : LieRinehartStructure R A L where
  anchor :=
    { toFun := LieRinehartAlgebra.anchor R A L
      map_add' := fun x y ↦ (LieRinehartAlgebra.anchor R A L).map_add x y
      map_smul' := fun a x ↦ (LieRinehartAlgebra.anchor R A L).map_smul_id a x }
  bracket :=
    LinearMap.mk₂ R (fun x y : L ↦ ⁅x, y⁆)
      (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
      (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)
  bracket_self := lie_self
  bracket_jacobi := leibniz_lie
  bracket_smul_right x y a := LieRinehartRing.leibniz_smul_right x y a
  anchor_bracket x y := (LieRinehartAlgebra.anchor R A L).map_lie x y

variable {R A L}

@[simp, grind =]
theorem ofLieRinehartAlgebra_anchor (x : L) (a : A) :
    (ofLieRinehartAlgebra R A L).anchor x a = ⁅x, a⁆ := rfl

@[simp, grind =]
theorem ofLieRinehartAlgebra_bracket (x y : L) :
    (ofLieRinehartAlgebra R A L).bracket x y = ⁅x, y⁆ := rfl

end OfLieRinehartAlgebra

end LieRinehartStructure

end

/-! ### 2. Graded derivation jet algebra and Schouten–Rinehart bracket -/

public section

namespace LieRinehartStructure

section JetConstruction

private lemma units_smul_mul_left_sr {B : Type*} [Ring B] (u : ℤˣ) (x y : B) :
    (u • x) * y = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma mul_units_smul_right_sr {B : Type*} [Ring B] (u : ℤˣ) (x y : B) :
    x * (u • y) = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

variable (R A L) in
private noncomputable def srRightAct :
    ExteriorAlgebra A L →ₗ[R]
      Module.End R (ExteriorAlgebra A L) →ₗ[R] Module.End R (ExteriorAlgebra A L) :=
  (DirectSum.toModule R ℤ
    (Module.End R (ExteriorAlgebra A L) →ₗ[R] Module.End R (ExteriorAlgebra A L))
    fun q ↦
      LinearMap.mk₂ R
        (fun (u : TauCeti.exteriorIntGradingR R A L q) (F : Module.End R (ExteriorAlgebra A L)) ↦
          (LinearMap.mulRight R (u : ExteriorAlgebra A L)) ∘ₗ F ∘ₗ
            (((-q).negOnePow : ℤ) •
              (TauCeti.InternalGrading.ofDecomposition
                (TauCeti.exteriorIntGradingR R A L)).koszulTwist q))
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add])
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul])
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := TauCeti.exteriorIntGradingR R A L)).toLinearMap

private lemma srRightAct_of_mem {q r : ℤ} {u v : ExteriorAlgebra A L}
    (hu : u ∈ TauCeti.exteriorIntGradingR R A L q) (hv : v ∈ TauCeti.exteriorIntGradingR R A L r)
    (F : Module.End R (ExteriorAlgebra A L)) :
    srRightAct R A L u F v = (q * (r - 1)).negOnePow • (F v * u) := by
  rw [srRightAct, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (ℳ := TauCeti.exteriorIntGradingR R A L) hu,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ ↦ TauCeti.exteriorIntGradingR R A L i),
    DirectSum.toModule_lof]
  simp only [LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.mulRight_apply,
    TauCeti.InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hv q,
    LinearMap.map_smul_of_tower, Int.cast_smul_eq_zsmul, ← Units.smul_def,
    smul_smul, ← Int.negOnePow_add]
  have hexp : (-q + q * r).negOnePow = (q * (r - 1)).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
  rw [hexp]

private lemma srRightAct_one (F : Module.End R (ExteriorAlgebra A L)) :
    srRightAct R A L (1 : ExteriorAlgebra A L) F = F := by
  refine (TauCeti.InternalGrading.ofDecomposition
    (TauCeti.exteriorIntGradingR R A L)).linearMap_ext fun r v hv ↦ ?_
  rw [TauCeti.InternalGrading.ofDecomposition_piece] at hv
  rw [srRightAct_of_mem (SetLike.one_mem_graded _) hv, zero_mul, Int.negOnePow_zero, one_smul,
    mul_one]

private lemma srRightAct_algebraMap (a : A) (F : Module.End R (ExteriorAlgebra A L)) :
    srRightAct R A L (algebraMap A (ExteriorAlgebra A L) a) F =
      LinearMap.mulLeft R (algebraMap A (ExteriorAlgebra A L) a) ∘ₗ F := by
  refine (TauCeti.InternalGrading.ofDecomposition
    (TauCeti.exteriorIntGradingR R A L)).linearMap_ext fun r v hv ↦ ?_
  rw [TauCeti.InternalGrading.ofDecomposition_piece] at hv
  rw [srRightAct_of_mem (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a) hv, zero_mul,
    Int.negOnePow_zero, one_smul, LinearMap.comp_apply, LinearMap.mulLeft_apply, Algebra.commutes]

private lemma srRightAct_mul (u₁ u₂ : ExteriorAlgebra A L)
    (F : Module.End R (ExteriorAlgebra A L)) :
    srRightAct R A L (u₁ * u₂) F = srRightAct R A L u₂ (srRightAct R A L u₁ F) := by
  induction u₁ using DirectSum.Decomposition.inductionOn (TauCeti.exteriorIntGradingR R A L) with
  | zero => simp
  | add _ _ hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
  | @homogeneous p u₁ =>
    induction u₂ using DirectSum.Decomposition.inductionOn (TauCeti.exteriorIntGradingR R A L) with
    | zero => simp
    | add _ _ hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]
    | @homogeneous q u₂ =>
      refine (TauCeti.InternalGrading.ofDecomposition
        (TauCeti.exteriorIntGradingR R A L)).linearMap_ext fun r v hv ↦ ?_
      rw [TauCeti.InternalGrading.ofDecomposition_piece] at hv
      rw [srRightAct_of_mem (SetLike.mul_mem_graded u₁.property u₂.property) hv,
        srRightAct_of_mem u₂.property hv, srRightAct_of_mem u₁.property hv,
        units_smul_mul_left_sr, smul_smul, ← Int.negOnePow_add, mul_assoc,
        show (p + q) * (r - 1) = q * (r - 1) + p * (r - 1) by ring]

private lemma srRightAct_mulLeft (u₁ u₂ : ExteriorAlgebra A L)
    (F : Module.End R (ExteriorAlgebra A L)) :
    srRightAct R A L u₂ (LinearMap.mulLeft R u₁ ∘ₗ F) =
      LinearMap.mulLeft R u₁ ∘ₗ srRightAct R A L u₂ F := by
  induction u₂ using DirectSum.Decomposition.inductionOn (TauCeti.exteriorIntGradingR R A L) with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, LinearMap.comp_add, hx, hy]
  | @homogeneous q u₂ =>
    refine (TauCeti.InternalGrading.ofDecomposition
      (TauCeti.exteriorIntGradingR R A L)).linearMap_ext fun r v hv ↦ ?_
    rw [TauCeti.InternalGrading.ofDecomposition_piece] at hv
    change srRightAct R A L u₂.val (LinearMap.mulLeft R u₁ ∘ₗ F) v =
      LinearMap.mulLeft R u₁ (srRightAct R A L u₂.val F v)
    rw [srRightAct_of_mem u₂.property hv, srRightAct_of_mem u₂.property hv, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_units_smul_right_sr, mul_assoc]

variable (R A L) in
@[ext]
private structure SRJet where
  fst : ExteriorAlgebra A L
  snd : Module.End R (ExteriorAlgebra A L)

private def srJetEquiv :
    SRJet R A L ≃ ExteriorAlgebra A L × Module.End R (ExteriorAlgebra A L) :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : AddCommGroup (SRJet R A L) := srJetEquiv.addCommGroup

private instance : One (SRJet R A L) := ⟨⟨1, 0⟩⟩

private noncomputable instance : Mul (SRJet R A L) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, LinearMap.mulLeft R x.fst ∘ₗ y.snd + srRightAct R A L y.fst x.snd⟩⟩

private lemma srJet_zero_snd : (0 : SRJet R A L).snd = 0 := rfl

private lemma srJet_one_snd : (1 : SRJet R A L).snd = 0 := rfl

private lemma srJet_add_snd (x y : SRJet R A L) : (x + y).snd = x.snd + y.snd := rfl

private lemma srJet_mul_snd (x y : SRJet R A L) :
    (x * y).snd = LinearMap.mulLeft R x.fst ∘ₗ y.snd + srRightAct R A L y.fst x.snd := rfl

private noncomputable instance instRingSRJet : Ring (SRJet R A L) where
  one_mul x := SRJet.ext (one_mul _) (by
    rw [srJet_mul_snd, srJet_one_snd]
    change LinearMap.mulLeft R (1 : ExteriorAlgebra A L) ∘ₗ x.snd + srRightAct R A L x.fst 0 = x.snd
    ext v; simp)
  mul_one x := SRJet.ext (mul_one _) (by
    rw [srJet_mul_snd, srJet_one_snd]
    change LinearMap.mulLeft R x.fst ∘ₗ 0 + srRightAct R A L 1 x.snd = x.snd
    rw [srRightAct_one]; ext v; simp)
  zero_mul x := SRJet.ext (zero_mul _) (by
    rw [srJet_mul_snd, srJet_zero_snd]
    change LinearMap.mulLeft R (0 : ExteriorAlgebra A L) ∘ₗ x.snd + srRightAct R A L x.fst 0 = 0
    ext v; simp)
  mul_zero x := SRJet.ext (mul_zero _) (by
    rw [srJet_mul_snd, srJet_zero_snd]
    change LinearMap.mulLeft R x.fst ∘ₗ 0 + srRightAct R A L 0 x.snd = 0
    ext v; simp)
  left_distrib x y z := SRJet.ext (left_distrib _ _ _) (by
    rw [srJet_mul_snd, srJet_add_snd, srJet_add_snd, srJet_mul_snd, srJet_mul_snd]
    change LinearMap.mulLeft R x.fst ∘ₗ (y.snd + z.snd) + srRightAct R A L (y.fst + z.fst) x.snd =
      _
    rw [LinearMap.comp_add, map_add, LinearMap.add_apply]; abel)
  right_distrib x y z := SRJet.ext (right_distrib _ _ _) (by
    rw [srJet_mul_snd, srJet_add_snd, srJet_add_snd, srJet_mul_snd, srJet_mul_snd]
    change LinearMap.mulLeft R (x.fst + y.fst) ∘ₗ z.snd + srRightAct R A L z.fst (x.snd + y.snd) =
      _
    rw [map_add]; ext v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, add_mul]; abel)
  mul_assoc x y z := SRJet.ext (mul_assoc _ _ _) (by
    rw [srJet_mul_snd, srJet_mul_snd, srJet_mul_snd, srJet_mul_snd]
    change LinearMap.mulLeft R (x.fst * y.fst) ∘ₗ z.snd +
        srRightAct R A L z.fst
          (LinearMap.mulLeft R x.fst ∘ₗ y.snd + srRightAct R A L y.fst x.snd) =
      LinearMap.mulLeft R x.fst ∘ₗ
        (LinearMap.mulLeft R y.fst ∘ₗ z.snd + srRightAct R A L z.fst y.snd) +
        srRightAct R A L (y.fst * z.fst) x.snd
    rw [map_add, srRightAct_mulLeft, ← srRightAct_mul, LinearMap.comp_add, add_assoc]
    congr 1; ext v; simp)
  npow := npowRec

private def anchorDual (S : LieRinehartStructure R A L) (a : A) : Module.Dual A L where
  toFun x := S.anchor x a
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def anchorContract (S : LieRinehartStructure R A L) (a : A) :
    Module.End R (ExteriorAlgebra A L) :=
  -(CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A L)) (anchorDual S a)).restrictScalars R

private lemma anchorContract_algebraMap (S : LieRinehartStructure R A L) (a b : A) :
    anchorContract S a (algebraMap A (ExteriorAlgebra A L) b) = 0 := by simp [anchorContract]

private lemma anchorContract_ι (S : LieRinehartStructure R A L) (a : A) (x : L) :
    anchorContract S a (ExteriorAlgebra.ι A x) =
      -algebraMap A (ExteriorAlgebra A L) (S.anchor x a) := by simp [anchorContract, anchorDual]

private lemma anchorContract_mem (S : LieRinehartStructure R A L) (a : A) {p : ℤ}
    {v : ExteriorAlgebra A L} (hv : v ∈ TauCeti.exteriorIntGradingR R A L p) :
    anchorContract S a v ∈ TauCeti.exteriorIntGradingR R A L (p - 1) := by
  rw [TauCeti.mem_exteriorIntGradingR_iff] at hv ⊢
  exact neg_mem (TauCeti.ExteriorAlgebra.contractLeft_mem_integerGrading _ hv)

private lemma anchorContract_mul (S : LieRinehartStructure R A L) (a : A) {p : ℤ}
    {u : ExteriorAlgebra A L} (hu : u ∈ TauCeti.exteriorIntGradingR R A L p)
    (v : ExteriorAlgebra A L) :
    anchorContract S a (u * v) =
      anchorContract S a u * v + p.negOnePow • (u * anchorContract S a v) := by
  simp only [anchorContract, LinearMap.neg_apply, LinearMap.coe_restrictScalars]
  rw [CliffordAlgebra.contractLeft_mul,
    TauCeti.ExteriorAlgebra.involute_of_mem_integerGrading
      ((TauCeti.mem_exteriorIntGradingR_iff).mp hu),
    units_smul_mul_left_sr, neg_add, neg_mul, mul_neg, smul_neg]

private lemma anchorContract_isGradedDerivation (S : LieRinehartStructure R A L) (a : A) :
    TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A L) (-1) (anchorContract S a) where
  map_mem {_ _} hv := by simpa only [← sub_eq_add_neg] using anchorContract_mem S a hv
  leibniz {_ _} hu v := by
    simpa only [neg_mul, one_mul, Int.negOnePow_neg] using anchorContract_mul S a hu v

private lemma srRightAct_anchorContract (S : LieRinehartStructure R A L)
    (u : ExteriorAlgebra A L) (a : A) :
    srRightAct R A L u (anchorContract S a) = LinearMap.mulLeft R u ∘ₗ anchorContract S a := by
  induction u using DirectSum.Decomposition.inductionOn (TauCeti.exteriorIntGradingR R A L) with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂]; ext v; simp [add_mul]
  | @homogeneous q u =>
    refine (TauCeti.InternalGrading.ofDecomposition
      (TauCeti.exteriorIntGradingR R A L)).linearMap_ext fun r v hv ↦ ?_
    rw [TauCeti.InternalGrading.ofDecomposition_piece] at hv
    rw [srRightAct_of_mem u.property hv, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      TauCeti.IsGradedCommutative.mul_comm_koszul (anchorContract_mem S a hv) u.property,
      smul_smul, mul_comm (r - 1) q, Int.units_mul_self, one_smul]

private def adAtiyah (S : LieRinehartStructure R A L) (x : L) : AtiyahDerivation R A L where
  toLinearMap := S.bracket x
  symbol := S.anchor x
  leibniz' a y := S.bracket_smul_right x y a

private lemma srJetLift_smul_isGradedDerivation (S : LieRinehartStructure R A L) (a : A) (x : L) :
    TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A L) 0
      (LinearMap.mulLeft R (algebraMap A (ExteriorAlgebra A L) a) ∘ₗ
        (adAtiyah S x).toExteriorDerivation +
        srRightAct R A L (ExteriorAlgebra.ι A x) (anchorContract S a)) := by
  refine ⟨fun {r v} hv ↦ ?_, fun {p u} hu v ↦ ?_⟩
  · rw [add_zero, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      srRightAct_of_mem (TauCeti.ι_mem_exteriorIntGradingR_one x) hv]
    refine add_mem ?_ ?_
    · rw [← zero_add r]
      exact SetLike.mul_mem_graded (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
        ((adAtiyah S x).toExteriorDerivation_mem_grading hv)
    · rw [Units.smul_def]; refine zsmul_mem ?_ _
      rw [show r = (r - 1) + 1 by ring]
      exact SetLike.mul_mem_graded (anchorContract_mem S a hv)
        (TauCeti.ι_mem_exteriorIntGradingR_one x)
  · rw [zero_mul, Int.negOnePow_zero, one_smul]
    induction v using DirectSum.Decomposition.inductionOn (TauCeti.exteriorIntGradingR R A L) with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]; abel
    | @homogeneous q v =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        (adAtiyah S x).toExteriorDerivation_mul,
        srRightAct_of_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
          (SetLike.mul_mem_graded hu v.property),
        srRightAct_of_mem (TauCeti.ι_mem_exteriorIntGradingR_one x) hu,
        srRightAct_of_mem (TauCeti.ι_mem_exteriorIntGradingR_one x) v.property,
        anchorContract_mul S a hu v.val]
      have hcomm_a : algebraMap A (ExteriorAlgebra A L) a *
          (u * (adAtiyah S x).toExteriorDerivation v.val) =
          u * (algebraMap A (ExteriorAlgebra A L) a *
            (adAtiyah S x).toExteriorDerivation v.val) := by
        rw [← mul_assoc, Algebra.commutes a u, mul_assoc]
      have hcomm_v : (anchorContract S a u * v.val) * ExteriorAlgebra.ι A x =
          q.negOnePow • ((anchorContract S a u * ExteriorAlgebra.ι A x) * v.val) := by
        rw [mul_assoc,
          TauCeti.IsGradedCommutative.mul_comm_koszul v.property
            (TauCeti.ι_mem_exteriorIntGradingR_one x),
          mul_one, mul_units_smul_right_sr, mul_assoc]
      rw [mul_add, ← mul_assoc, hcomm_a, add_mul, hcomm_v]
      simp only [add_mul, mul_add, smul_add, units_smul_mul_left_sr, mul_units_smul_right_sr,
        smul_smul, mul_assoc]
      have hs1 : (1 * (p + q - 1)).negOnePow * q.negOnePow = (1 * (p - 1)).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨q, by ring⟩
      have hs2 : (1 * (p + q - 1)).negOnePow * p.negOnePow = (1 * (q - 1)).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p, by ring⟩
      rw [hs1, hs2]; abel

@[instance_reducible]
private noncomputable def srJetAlgebraA (S : LieRinehartStructure R A L) :
    Algebra A (SRJet R A L) :=
  let φA : A →+* SRJet R A L :=
    { toFun := fun a ↦ ⟨algebraMap A (ExteriorAlgebra A L) a, anchorContract S a⟩
      map_one' := SRJet.ext (map_one _) (by
        rw [srJet_one_snd]; ext v
        have h0 : anchorDual S 1 = 0 := by ext x; simp [anchorDual]
        simp [anchorContract, h0])
      map_mul' := fun a b ↦ SRJet.ext (map_mul _ a b) (by
        rw [srJet_mul_snd]
        change anchorContract S (a * b) =
          LinearMap.mulLeft R (algebraMap A (ExteriorAlgebra A L) a) ∘ₗ anchorContract S b +
          srRightAct R A L (algebraMap A (ExteriorAlgebra A L) b) (anchorContract S a)
        rw [srRightAct_algebraMap]
        have hd : anchorDual S (a * b) = a • anchorDual S b + b • anchorDual S a := by
          ext x; simp [anchorDual, Derivation.leibniz, smul_eq_mul, add_comm]
        ext v
        simp only [anchorContract, hd, map_add, map_smul, LinearMap.neg_apply,
          LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.coe_restrictScalars, Algebra.smul_def, neg_add, mul_neg]
        abel)
      map_zero' := SRJet.ext (map_zero _) (by
        rw [srJet_zero_snd]; ext v
        have h0 : anchorDual S 0 = 0 := by ext x; simp [anchorDual]
        simp [anchorContract, h0])
      map_add' := fun a b ↦ SRJet.ext (map_add _ a b) (by
        rw [srJet_add_snd]
        have hd : anchorDual S (a + b) = anchorDual S a + anchorDual S b := by
          ext x; simp [anchorDual]
        ext v
        simp only [anchorContract, hd, map_add, LinearMap.neg_apply, LinearMap.add_apply,
          LinearMap.coe_restrictScalars, neg_add]) }
  φA.toAlgebra' fun a x ↦ SRJet.ext (Algebra.commutes a x.fst) (by
    rw [srJet_mul_snd, srJet_mul_snd]
    change LinearMap.mulLeft R (algebraMap A (ExteriorAlgebra A L) a) ∘ₗ x.snd +
        srRightAct R A L x.fst (anchorContract S a) =
      LinearMap.mulLeft R x.fst ∘ₗ anchorContract S a +
        srRightAct R A L (algebraMap A (ExteriorAlgebra A L) a) x.snd
    rw [srRightAct_algebraMap, srRightAct_anchorContract, add_comm])

private lemma srJetAlgebraA_apply (S : LieRinehartStructure R A L) (a : A) :
    let _ := srJetAlgebraA S
    algebraMap A (SRJet R A L) a = ⟨algebraMap A _ a, anchorContract S a⟩ := rfl

private noncomputable def srJetLift (S : LieRinehartStructure R A L) :
    let _ := srJetAlgebraA S
    ExteriorAlgebra A L →ₐ[A] SRJet R A L := by
  let _ := srJetAlgebraA S
  refine ExteriorAlgebra.lift A ⟨?_, ?_⟩
  · refine
      { toFun := fun x ↦ ⟨ExteriorAlgebra.ι A x, (adAtiyah S x).toExteriorDerivation⟩
        map_add' := fun x y ↦ SRJet.ext (map_add _ x y) (by
          rw [srJet_add_snd]
          have h : adAtiyah S (x + y) = adAtiyah S x + adAtiyah S y :=
            AtiyahDerivation.ext (fun _ ↦ by simp [adAtiyah]) (fun _ ↦ by simp [adAtiyah])
          change (adAtiyah S (x + y)).toExteriorDerivation =
            (adAtiyah S x).toExteriorDerivation + (adAtiyah S y).toExteriorDerivation
          rw [h, AtiyahDerivation.toExteriorDerivation_add])
        map_smul' := fun a x ↦ by
          rw [RingHom.id_apply, Algebra.smul_def, srJetAlgebraA_apply]
          refine SRJet.ext ?_ ?_
          · change ExteriorAlgebra.ι A (a • x) = algebraMap A _ a * ExteriorAlgebra.ι A x
            rw [map_smul, Algebra.smul_def]
          · rw [srJet_mul_snd]
            change (adAtiyah S (a • x)).toExteriorDerivation =
              LinearMap.mulLeft R (algebraMap A (ExteriorAlgebra A L) a) ∘ₗ
                (adAtiyah S x).toExteriorDerivation +
                srRightAct R A L (ExteriorAlgebra.ι A x) (anchorContract S a)
            refine AtiyahDerivation.exteriorGradedDerivation_ext Even.zero
              (adAtiyah S (a • x)).isGradedDerivation_toExteriorDerivation
              (srJetLift_smul_isGradedDerivation S a x) (fun b ↦ ?_) (fun y ↦ ?_)
            · rw [AtiyahDerivation.toExteriorDerivation_algebraMap, LinearMap.add_apply,
                LinearMap.comp_apply, LinearMap.mulLeft_apply,
                AtiyahDerivation.toExteriorDerivation_algebraMap,
                srRightAct_of_mem (TauCeti.ι_mem_exteriorIntGradingR_one (R := R) x)
                  (TauCeti.algebraMap_mem_exteriorIntGradingR_zero (R := R) (E := L) b),
                anchorContract_algebraMap, zero_mul, smul_zero, add_zero]
              change algebraMap A _ ((S.anchor (a • x)) b) = algebraMap A _ a * algebraMap A _ _
              rw [map_smul, smul_apply, smul_eq_mul, map_mul]; rfl
            · rw [AtiyahDerivation.toExteriorDerivation_ι, LinearMap.add_apply,
                LinearMap.comp_apply, LinearMap.mulLeft_apply,
                AtiyahDerivation.toExteriorDerivation_ι,
                srRightAct_of_mem (TauCeti.ι_mem_exteriorIntGradingR_one (R := R) x)
                  (TauCeti.ι_mem_exteriorIntGradingR_one (R := R) y),
                sub_self, mul_zero, Int.negOnePow_zero, one_smul, anchorContract_ι, neg_mul]
              change ExteriorAlgebra.ι A (S.bracket (a • x) y) =
                algebraMap A _ a * ExteriorAlgebra.ι A (S.bracket x y) + _
              rw [S.bracket_smul_left, map_sub, LinearMap.map_smul, LinearMap.map_smul,
                Algebra.smul_def, Algebra.smul_def, sub_eq_add_neg] }
  · intro x
    refine SRJet.ext (ExteriorAlgebra.ι_sq_zero x) ?_
    rw [srJet_mul_snd]
    change LinearMap.mulLeft R (ExteriorAlgebra.ι A x) ∘ₗ (adAtiyah S x).toExteriorDerivation +
        srRightAct R A L (ExteriorAlgebra.ι A x) (adAtiyah S x).toExteriorDerivation = 0
    refine (TauCeti.InternalGrading.ofDecomposition
      (TauCeti.exteriorIntGradingR R A L)).linearMap_ext fun r v hv ↦ ?_
    rw [TauCeti.InternalGrading.ofDecomposition_piece] at hv
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.zero_apply, srRightAct_of_mem (TauCeti.ι_mem_exteriorIntGradingR_one x) hv]
    rw [TauCeti.IsGradedCommutative.mul_comm_koszul
        ((adAtiyah S x).toExteriorDerivation_mem_grading hv)
        (TauCeti.ι_mem_exteriorIntGradingR_one x),
      mul_one, smul_smul, ← Int.negOnePow_add,
      Int.negOnePow_odd _ ⟨r - 1, by ring⟩, Units.neg_smul, one_smul, add_neg_cancel]

private lemma fst_srJetLift (S : LieRinehartStructure R A L) (u : ExteriorAlgebra A L) :
    (srJetLift S u).fst = u := by
  let _ := srJetAlgebraA S
  let fstAlg : SRJet R A L →ₐ[A] ExteriorAlgebra A L :=
    { toFun := fun u ↦ u.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun a ↦ by rw [srJetAlgebraA_apply] }
  have hcomp : fstAlg.comp (srJetLift S) = AlgHom.id A (ExteriorAlgebra A L) := by
    ext x; change (srJetLift S (ExteriorAlgebra.ι A x)).fst = ExteriorAlgebra.ι A x
    rw [srJetLift, ExteriorAlgebra.lift_ι_apply]; rfl
  exact AlgHom.congr_fun hcomp u

/-- The **Schouten–Rinehart bracket** `[-, -]_SR` on `ExteriorAlgebra A L` attached to any bundled
`LieRinehartStructure R A L`, constructed unconditionally in all characteristics via the graded
derivation jet algebra. -/
noncomputable def schoutenRinehartBracket (S : LieRinehartStructure R A L) :
    ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L :=
  let _ := srJetAlgebraA S
  { toFun := fun u ↦ (srJetLift S u).snd
    map_add' := fun _ _ ↦ by rw [map_add, srJet_add_snd]
    map_smul' := fun r u ↦ by
      change (srJetLift S (r • u)).snd = r • (srJetLift S u).snd
      rw [← algebraMap_smul A r u, map_smul, Algebra.smul_def, srJetAlgebraA_apply, srJet_mul_snd]
      have h0 : anchorContract S (algebraMap R A r) = 0 := by
        have hd0 : anchorDual S (algebraMap R A r) = 0 := by ext x; simp [anchorDual]
        ext v; simp [anchorContract, hd0]
      have hu : (srJetLift S u).fst = u := fst_srJetLift S u
      rw [hu, h0, map_zero, add_zero]
      ext v
      change algebraMap A (ExteriorAlgebra A L) (algebraMap R A r) * (srJetLift S u).snd v =
        r • (srJetLift S u).snd v
      rw [← IsScalarTower.algebraMap_apply R A, ← Algebra.smul_def] }

private lemma schoutenRinehartBracket_algebraMap_left (S : LieRinehartStructure R A L) (a : A) :
    S.schoutenRinehartBracket (algebraMap A (ExteriorAlgebra A L) a) = anchorContract S a := by
  let _ := srJetAlgebraA S
  change (srJetLift S (algebraMap A (ExteriorAlgebra A L) a)).snd = _
  rw [AlgHom.commutes, srJetAlgebraA_apply]

private lemma schoutenRinehartBracket_ι_left (S : LieRinehartStructure R A L) (x : L) :
    S.schoutenRinehartBracket (ExteriorAlgebra.ι A x) = (adAtiyah S x).toExteriorDerivation := by
  let _ := srJetAlgebraA S
  change (srJetLift S (ExteriorAlgebra.ι A x)).snd = _
  rw [srJetLift, ExteriorAlgebra.lift_ι_apply]; rfl

/-- Action of `S.schoutenRinehartBracket` on two degree-`0` scalars. -/
@[simp, grind =]
theorem schoutenRinehartBracket_algebraMap_algebraMap (S : LieRinehartStructure R A L) (a b : A) :
    S.schoutenRinehartBracket (algebraMap A (ExteriorAlgebra A L) a)
      (algebraMap A (ExteriorAlgebra A L) b) = 0 := by
  rw [schoutenRinehartBracket_algebraMap_left]; exact anchorContract_algebraMap S a b

/-- Action of `S.schoutenRinehartBracket` on `ι A x` and `algebraMap A _ a`. -/
@[simp, grind =]
theorem schoutenRinehartBracket_ι_algebraMap (S : LieRinehartStructure R A L) (x : L) (a : A) :
    S.schoutenRinehartBracket (ExteriorAlgebra.ι A x) (algebraMap A (ExteriorAlgebra A L) a) =
      algebraMap A (ExteriorAlgebra A L) (S.anchor x a) := by
  rw [schoutenRinehartBracket_ι_left]; simp [adAtiyah]

/-- Action of `S.schoutenRinehartBracket` on `algebraMap A _ a` and `ι A x`. -/
@[simp, grind =]
theorem schoutenRinehartBracket_algebraMap_ι (S : LieRinehartStructure R A L) (a : A) (x : L) :
    S.schoutenRinehartBracket (algebraMap A (ExteriorAlgebra A L) a) (ExteriorAlgebra.ι A x) =
      -algebraMap A (ExteriorAlgebra A L) (S.anchor x a) := by
  rw [schoutenRinehartBracket_algebraMap_left]; exact anchorContract_ι S a x

/-- Action of `S.schoutenRinehartBracket` on two degree-`1` generators `ι A x` and `ι A y`. -/
@[simp, grind =]
theorem schoutenRinehartBracket_ι_ι (S : LieRinehartStructure R A L) (x y : L) :
    S.schoutenRinehartBracket (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y) =
      ExteriorAlgebra.ι A (S.bracket x y) := by
  rw [schoutenRinehartBracket_ι_left]; simp [adAtiyah]

private lemma schoutenRinehartBracket_mul_left (S : LieRinehartStructure R A L)
    {q r : ℤ} {u₁ u₂ v : ExteriorAlgebra A L}
    (hu₂ : u₂ ∈ TauCeti.exteriorIntGradingR R A L q)
    (hv : v ∈ TauCeti.exteriorIntGradingR R A L r) :
    S.schoutenRinehartBracket (u₁ * u₂) v =
      (q * (r - 1)).negOnePow • (S.schoutenRinehartBracket u₁ v * u₂) +
        u₁ * S.schoutenRinehartBracket u₂ v := by
  let _ := srJetAlgebraA S
  have hf1 : (srJetLift S u₁).fst = u₁ := fst_srJetLift S u₁
  have hf2 : (srJetLift S u₂).fst = u₂ := fst_srJetLift S u₂
  change (srJetLift S (u₁ * u₂)).snd v = _
  rw [map_mul, srJet_mul_snd, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, hf1, hf2, srRightAct_of_mem hu₂ hv, add_comm]; rfl

private lemma schoutenRinehartBracket_isGradedDerivation (S : LieRinehartStructure R A L)
    {p : ℤ} {u : ExteriorAlgebra A L} (hu : u ∈ TauCeti.exteriorIntGradingR R A L p) :
    TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A L) (p - 1)
      (S.schoutenRinehartBracket u) := by
  refine ExteriorAlgebra.hom_induction (fun p u ↦ TauCeti.IsGradedDerivation
      (TauCeti.exteriorIntGradingR R A L) (p - 1) (S.schoutenRinehartBracket u))
    (fun _ ↦ by rw [map_zero]; exact TauCeti.isGradedDerivation_zero _ _)
    (fun _ _ _ hx hy ↦ by rw [map_add]; exact hx.add hy)
    (fun a ↦ by
      rw [zero_sub, schoutenRinehartBracket_algebraMap_left]
      exact anchorContract_isGradedDerivation S a)
    (fun k e x hx ih ↦ ⟨fun {r v} hv ↦ ?_, fun {q v} hv w ↦ ?_⟩) hu
  · rw [schoutenRinehartBracket_mul_left S hx hv]
    refine add_mem ?_ ?_
    · rw [Units.smul_def]; refine zsmul_mem ?_ _
      rw [show r + ((k : ℤ) + 1 - 1) = r + (k : ℤ) by ring, schoutenRinehartBracket_ι_left]
      exact SetLike.mul_mem_graded ((adAtiyah S e).toExteriorDerivation_mem_grading hv) hx
    · rw [show r + ((k : ℤ) + 1 - 1) = 1 + (r + ((k : ℤ) - 1)) by ring]
      exact SetLike.mul_mem_graded (TauCeti.ι_mem_exteriorIntGradingR_one e) (ih.map_mem hv)
  · induction w using DirectSum.Decomposition.inductionOn (TauCeti.exteriorIntGradingR R A L) with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂, smul_add]; abel
    | @homogeneous s w =>
      have he_mul : S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) (v * w.val) =
          S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) v * w.val +
            v * S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) w.val := by
        simp only [schoutenRinehartBracket_ι_left, AtiyahDerivation.toExteriorDerivation_mul]
      rw [schoutenRinehartBracket_mul_left S hx (SetLike.mul_mem_graded hv w.property),
        schoutenRinehartBracket_mul_left S hx hv, schoutenRinehartBracket_mul_left S hx w.property,
        he_mul, ih.leibniz hv w.val]
      have hcomm_w : (S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) v * w.val) * x =
          ((k : ℤ) * s).negOnePow •
            ((S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) v * x) * w.val) := by
        rw [mul_assoc, TauCeti.IsGradedCommutative.mul_comm_koszul w.property hx,
          mul_comm s (k : ℤ), mul_units_smul_right_sr, mul_assoc]
      have hcomm_iv : ExteriorAlgebra.ι A e * (v * S.schoutenRinehartBracket x w.val) =
          q.negOnePow • (v * (ExteriorAlgebra.ι A e * S.schoutenRinehartBracket x w.val)) := by
        rw [← mul_assoc,
          TauCeti.IsGradedCommutative.mul_comm_koszul
            (TauCeti.ι_mem_exteriorIntGradingR_one e) hv,
          one_mul, units_smul_mul_left_sr, mul_assoc]
      rw [add_mul, hcomm_w, mul_assoc v _ x, smul_add, smul_smul, mul_add,
        mul_units_smul_right_sr, hcomm_iv, smul_smul,
        add_mul, mul_add, smul_add, units_smul_mul_left_sr,
        mul_units_smul_right_sr, smul_smul]
      simp only [mul_assoc]
      have hs1 : ((k : ℤ) * (q + s - 1)).negOnePow * ((k : ℤ) * s).negOnePow =
          ((k : ℤ) * (q - 1)).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨(k : ℤ) * s, by ring⟩
      have hs2 : ((k : ℤ) * (q + s - 1)).negOnePow =
          (((k : ℤ) + 1 - 1) * q).negOnePow * ((k : ℤ) * (s - 1)).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
      have hs3 : (((k : ℤ) - 1) * q).negOnePow * q.negOnePow =
          (((k : ℤ) + 1 - 1) * q).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
      rw [hs1, hs2, hs3]; abel

private lemma schoutenRinehartBracket_skew (S : LieRinehartStructure R A L) {p q : ℤ}
    {u v : ExteriorAlgebra A L}
    (hu : u ∈ TauCeti.exteriorIntGradingR R A L p)
    (hv : v ∈ TauCeti.exteriorIntGradingR R A L q) :
    S.schoutenRinehartBracket v u =
      -(((p + -1) * (q + -1)).negOnePow • S.schoutenRinehartBracket u v) := by
  have hmain : ∀ (p' : ℤ) (x : ExteriorAlgebra A L),
      x ∈ TauCeti.exteriorIntGradingR R A L p' →
      ∀ ⦃q' : ℤ⦄ ⦃y : ExteriorAlgebra A L⦄, y ∈ TauCeti.exteriorIntGradingR R A L q' →
      S.schoutenRinehartBracket y x =
        -(((p' - 1) * (q' - 1)).negOnePow • S.schoutenRinehartBracket x y) := by
    intro p' x hx
    refine ExteriorAlgebra.hom_induction
      (fun p' x ↦ ∀ ⦃q' : ℤ⦄ ⦃y : ExteriorAlgebra A L⦄,
        y ∈ TauCeti.exteriorIntGradingR R A L q' →
        S.schoutenRinehartBracket y x =
          -(((p' - 1) * (q' - 1)).negOnePow • S.schoutenRinehartBracket x y))
      (fun _ _ _ _ ↦ by simp)
      (fun _ _ _ ih₁ ih₂ _ _ hy ↦ by
        simp only [map_add, LinearMap.add_apply, ih₁ hy, ih₂ hy, smul_add, neg_add])
      (fun a q' y hy ↦ ?_)
      (fun k e x hx' ihx q' y hy ↦ ?_) hx
    · refine ExteriorAlgebra.hom_induction
        (fun q' y ↦ S.schoutenRinehartBracket y (algebraMap A _ a) =
          -(((0 - 1) * (q' - 1)).negOnePow •
            S.schoutenRinehartBracket (algebraMap A _ a) y))
        (fun _ ↦ by simp)
        (fun _ _ _ ih₁ ih₂ ↦ by
          simp only [map_add, LinearMap.add_apply, ih₁, ih₂, smul_add, neg_add])
        (fun _ ↦ by simp)
        (fun k e y hy' ihy ↦ ?_) hy
      rw [schoutenRinehartBracket_mul_left S hy'
          (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a),
        schoutenRinehartBracket_ι_algebraMap, ihy]
      have hal : S.schoutenRinehartBracket (algebraMap A _ a) (ExteriorAlgebra.ι A e * y) =
          S.schoutenRinehartBracket (algebraMap A _ a) (ExteriorAlgebra.ι A e) * y +
            ((-1 : ℤ) * 1).negOnePow •
              (ExteriorAlgebra.ι A e * S.schoutenRinehartBracket (algebraMap A _ a) y) := by
        simp only [schoutenRinehartBracket_algebraMap_left]
        exact (anchorContract_isGradedDerivation S a).leibniz
          (TauCeti.ι_mem_exteriorIntGradingR_one e) y
      rw [hal, schoutenRinehartBracket_algebraMap_ι S a e,
        smul_add, neg_add, neg_mul, smul_neg, neg_neg, mul_neg,
        mul_units_smul_right_sr, smul_smul]
      have hs1 : ((k : ℤ) * (0 - 1)).negOnePow = ((0 - 1) * ((k : ℤ) + 1 - 1)).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
      have hs2 : ((0 - 1) * ((k : ℤ) - 1)).negOnePow =
          ((0 - 1) * ((k : ℤ) + 1 - 1)).negOnePow * ((-1 : ℤ) * 1).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨1, by ring⟩
      rw [hs1, hs2]
    · have hι_skew : S.schoutenRinehartBracket y (ExteriorAlgebra.ι A e) =
          -S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) y := by
        refine ExteriorAlgebra.hom_induction
          (fun _ y ↦ S.schoutenRinehartBracket y (ExteriorAlgebra.ι A e) =
            -S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) y)
          (fun _ ↦ by simp)
          (fun _ _ _ ih₁ ih₂ ↦ by simp only [map_add, LinearMap.add_apply, ih₁, ih₂, neg_add])
          (fun b ↦ by
            rw [schoutenRinehartBracket_algebraMap_ι, schoutenRinehartBracket_ι_algebraMap])
          (fun l f y hy' ihy ↦ ?_) hy
        have he_mul : S.schoutenRinehartBracket (ExteriorAlgebra.ι A e)
            (ExteriorAlgebra.ι A f * y) =
          S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) (ExteriorAlgebra.ι A f) * y +
            ExteriorAlgebra.ι A f * S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) y := by
          simp only [schoutenRinehartBracket_ι_left, AtiyahDerivation.toExteriorDerivation_mul]
        rw [schoutenRinehartBracket_mul_left S hy' (TauCeti.ι_mem_exteriorIntGradingR_one e),
          sub_self, mul_zero, Int.negOnePow_zero, one_smul, schoutenRinehartBracket_ι_ι, ihy,
          he_mul, schoutenRinehartBracket_ι_ι, S.bracket_skew e f, map_neg, neg_mul, mul_neg,
          neg_add]
      rw [(S.schoutenRinehartBracket_isGradedDerivation hy).leibniz
          (TauCeti.ι_mem_exteriorIntGradingR_one e) x,
        schoutenRinehartBracket_mul_left S hx' hy, hι_skew, ihx hy]
      simp only [mul_one, neg_mul, mul_neg, smul_add, smul_neg, neg_add, smul_smul,
        mul_units_smul_right_sr]
      have hs1 : (((k : ℤ) + 1 - 1) * (q' - 1)).negOnePow * ((k : ℤ) * (q' - 1)).negOnePow = 1 := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_one_iff]; exact ⟨k * (q' - 1), by ring⟩
      have hs2 : (q' - 1).negOnePow * (((k : ℤ) - 1) * (q' - 1)).negOnePow =
          (((k : ℤ) + 1 - 1) * (q' - 1)).negOnePow := by
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
      rw [hs1, one_smul, hs2]
  simpa only [← sub_eq_add_neg] using hmain p u hu hv

private lemma schoutenRinehartBracket_jacobi_mul_right (S : LieRinehartStructure R A L)
    {a b₁ b₂ s : ℤ} {u₁ v₁ v₂ z : ExteriorAlgebra A L}
    (hu₁ : u₁ ∈ TauCeti.exteriorIntGradingR R A L a)
    (hv₁ : v₁ ∈ TauCeti.exteriorIntGradingR R A L b₁)
    (hv₂ : v₂ ∈ TauCeti.exteriorIntGradingR R A L b₂)
    (hz : z ∈ TauCeti.exteriorIntGradingR R A L s)
    (ih₁ : S.schoutenRinehartBracket (S.schoutenRinehartBracket u₁ v₁) z =
      TauCeti.gradedEndBracket (a - 1) (b₁ - 1)
        (S.schoutenRinehartBracket u₁) (S.schoutenRinehartBracket v₁) z)
    (ih₂ : S.schoutenRinehartBracket (S.schoutenRinehartBracket u₁ v₂) z =
      TauCeti.gradedEndBracket (a - 1) (b₂ - 1)
        (S.schoutenRinehartBracket u₁) (S.schoutenRinehartBracket v₂) z) :
    S.schoutenRinehartBracket (S.schoutenRinehartBracket u₁ (v₁ * v₂)) z =
      TauCeti.gradedEndBracket (a - 1) (b₁ + b₂ - 1)
        (S.schoutenRinehartBracket u₁) (S.schoutenRinehartBracket (v₁ * v₂)) z := by
  simp only [TauCeti.gradedEndBracket_apply] at ih₁ ih₂ ⊢
  have hu₁v₂ := (S.schoutenRinehartBracket_isGradedDerivation hu₁).map_mem hv₂
  have hu₁z := (S.schoutenRinehartBracket_isGradedDerivation hu₁).map_mem hz
  have hv₁z := (S.schoutenRinehartBracket_isGradedDerivation hv₁).map_mem hz
  rw [(S.schoutenRinehartBracket_isGradedDerivation hu₁).leibniz hv₁ v₂,
    map_add, LinearMap.add_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    schoutenRinehartBracket_mul_left S hv₂ hz, schoutenRinehartBracket_mul_left S hu₁v₂ hz,
    schoutenRinehartBracket_mul_left S hv₂ hz, schoutenRinehartBracket_mul_left S hv₂ hu₁z,
    ih₁, ih₂, map_add, LinearMap.map_smul_of_tower,
    (S.schoutenRinehartBracket_isGradedDerivation hu₁).leibniz hv₁z v₂,
    (S.schoutenRinehartBracket_isGradedDerivation hu₁).leibniz hv₁
      (S.schoutenRinehartBracket v₂ z)]
  simp only [sub_mul, mul_sub, smul_add, smul_sub, units_smul_mul_left_sr,
    mul_units_smul_right_sr, smul_smul]
  have s1 : (b₂ * s - b₂ * 1).negOnePow * (a * b₁ - 1 * b₁ - (a * 1 - 1 * 1)).negOnePow =
      (a * (b₁ + b₂) - 1 * (b₁ + b₂) - (a * 1 - 1 * 1)).negOnePow *
        (b₂ * (s + (a - 1)) - b₂ * 1).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨-(a - 1) * b₂, by ring⟩
  have s2 : (a * b₁ - 1 * b₁).negOnePow * ((b₂ + (a - 1)) * s - (b₂ + (a - 1)) * 1).negOnePow =
      (b₂ * s - b₂ * 1).negOnePow * (a * (s + (b₁ - 1)) - 1 * (s + (b₁ - 1))).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
  have s3 : (a * b₁ - 1 * b₁).negOnePow * (a * b₂ - 1 * b₂ - (a * 1 - 1 * 1)).negOnePow =
      (a * (b₁ + b₂) - 1 * (b₁ + b₂) - (a * 1 - 1 * 1)).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
  rw [s1, s2, s3]; abel

private lemma schoutenRinehartBracket_jacobi (S : LieRinehartStructure R A L) {p q : ℤ}
    {u v : ExteriorAlgebra A L}
    (hu : u ∈ TauCeti.exteriorIntGradingR R A L p)
    (hv : v ∈ TauCeti.exteriorIntGradingR R A L q) (w : ExteriorAlgebra A L) :
    S.schoutenRinehartBracket u (S.schoutenRinehartBracket v w) =
      S.schoutenRinehartBracket (S.schoutenRinehartBracket u v) w +
        ((p + -1) * (q + -1)).negOnePow •
          S.schoutenRinehartBracket v (S.schoutenRinehartBracket u w) := by
  let J (a b : ℤ) (x y z : ExteriorAlgebra A L) : Prop :=
    S.schoutenRinehartBracket (S.schoutenRinehartBracket x y) z =
      TauCeti.gradedEndBracket (a - 1) (b - 1)
        (S.schoutenRinehartBracket x) (S.schoutenRinehartBracket y) z
  have hgen_z : ∀ ⦃a b : ℤ⦄ ⦃x y : ExteriorAlgebra A L⦄,
      x ∈ TauCeti.exteriorIntGradingR R A L a → y ∈ TauCeti.exteriorIntGradingR R A L b →
      (∀ c : A, J a b x y (algebraMap A _ c)) →
      (∀ e : L, J a b x y (ExteriorAlgebra.ι A e)) →
      S.schoutenRinehartBracket (S.schoutenRinehartBracket x y) =
        TauCeti.gradedEndBracket (a - 1) (b - 1)
          (S.schoutenRinehartBracket x) (S.schoutenRinehartBracket y) := by
    intro a b x y hx hy hA hL
    have hxy : S.schoutenRinehartBracket x y ∈ TauCeti.exteriorIntGradingR R A L (a + b - 1) := by
      simpa only [show b + (a - 1) = a + b - 1 by ring] using
        (S.schoutenRinehartBracket_isGradedDerivation hx).map_mem hy
    have hD1 : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A L) ((a - 1) + (b - 1))
        (S.schoutenRinehartBracket (S.schoutenRinehartBracket x y)) := by
      simpa only [show (a + b - 1) - 1 = (a - 1) + (b - 1) by ring] using
        S.schoutenRinehartBracket_isGradedDerivation hxy
    have hD2 := (S.schoutenRinehartBracket_isGradedDerivation hx).gradedEndBracket
      (S.schoutenRinehartBracket_isGradedDerivation hy)
    ext t
    induction t using ExteriorAlgebra.induction with
    | algebraMap c => exact hA c
    | ι e => exact hL e
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul _ _ ih₁ ih₂ => rw [hD1.leibniz_koszulTwist, hD2.leibniz_koszulTwist, ih₁, ih₂]
  have hjac_pt : ∀ (s : ℤ) (z : ExteriorAlgebra A L),
      z ∈ TauCeti.exteriorIntGradingR R A L s →
      (∀ a b : A, J 0 0 (algebraMap A _ a) (algebraMap A _ b) z) →
      (∀ (e : L) (b : A), J 1 0 (ExteriorAlgebra.ι A e) (algebraMap A _ b) z) →
      (∀ e f : L, J 1 1 (ExteriorAlgebra.ι A e) (ExteriorAlgebra.ι A f) z) →
      J p q u v z := by
    intro s z hz hAA hLA hLL
    have hsym : ∀ ⦃a b : ℤ⦄ ⦃u₁ u₂ : ExteriorAlgebra A L⦄,
        u₁ ∈ TauCeti.exteriorIntGradingR R A L a → u₂ ∈ TauCeti.exteriorIntGradingR R A L b →
        J a b u₁ u₂ z → J b a u₂ u₁ z := by
      intro a b u₁ u₂ hu₁ hu₂ h
      simp only [J] at h ⊢
      rw [S.schoutenRinehartBracket_skew hu₁ hu₂, map_neg, LinearMap.neg_apply,
        LinearMap.map_smul_of_tower, LinearMap.smul_apply, h,
        TauCeti.gradedEndBracket_skew (b - 1) (a - 1), LinearMap.neg_apply]
      simp only [← sub_eq_add_neg, mul_comm (a - 1) (b - 1)]
      rcases Int.units_eq_one_or ((b - 1) * (a - 1)).negOnePow with hs | hs <;> simp [hs]
    have hadd_r : ∀ ⦃a b : ℤ⦄ ⦃u₁ v₁ v₂ : ExteriorAlgebra A L⦄,
        J a b u₁ v₁ z → J a b u₁ v₂ z → J a b u₁ (v₁ + v₂) z := by
      intro a b u₁ v₁ v₂ h1 h2
      simp only [J, map_add, LinearMap.add_apply, TauCeti.gradedEndBracket_apply] at h1 h2 ⊢
      rw [h1, h2, smul_add]; abel
    have hA_all : ∀ (a : A) ⦃b : ℤ⦄ ⦃y : ExteriorAlgebra A L⦄,
        y ∈ TauCeti.exteriorIntGradingR R A L b → J 0 b (algebraMap A _ a) y z := by
      intro a b y hy
      refine ExteriorAlgebra.hom_induction
        (fun b y ↦ J 0 b (algebraMap A _ a) y z)
        (fun _ ↦ by simp [J])
        (fun _ _ _ ih₁ ih₂ ↦ hadd_r ih₁ ih₂)
        (fun b ↦ hAA a b)
        (fun _ f _ hy' ihy ↦ ?_) hy
      simpa only [add_comm (1 : ℤ)] using S.schoutenRinehartBracket_jacobi_mul_right
        (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
        (TauCeti.ι_mem_exteriorIntGradingR_one f) hy' hz
        (hsym (TauCeti.ι_mem_exteriorIntGradingR_one f)
          (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a) (hLA f a)) ihy
    have hL_all : ∀ (e : L) ⦃b : ℤ⦄ ⦃y : ExteriorAlgebra A L⦄,
        y ∈ TauCeti.exteriorIntGradingR R A L b → J 1 b (ExteriorAlgebra.ι A e) y z := by
      intro e b y hy
      refine ExteriorAlgebra.hom_induction
        (fun b y ↦ J 1 b (ExteriorAlgebra.ι A e) y z)
        (fun _ ↦ by simp [J])
        (fun _ _ _ ih₁ ih₂ ↦ hadd_r ih₁ ih₂)
        (fun b ↦ hLA e b)
        (fun _ f _ hy' ihy ↦ ?_) hy
      simpa only [add_comm (1 : ℤ)] using S.schoutenRinehartBracket_jacobi_mul_right
        (TauCeti.ι_mem_exteriorIntGradingR_one e)
        (TauCeti.ι_mem_exteriorIntGradingR_one f) hy' hz (hLL e f) ihy
    refine hsym hv hu ?_
    refine ExteriorAlgebra.hom_induction
      (fun a x ↦ J q a v x z)
      (fun _ ↦ by simp [J])
      (fun _ _ _ ih₁ ih₂ ↦ hadd_r ih₁ ih₂)
      (fun a ↦ hsym (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a) hv (hA_all a hv))
      (fun _ e _ hx' ihx ↦ ?_) hu
    simpa only [add_comm (1 : ℤ)] using S.schoutenRinehartBracket_jacobi_mul_right hv
      (TauCeti.ι_mem_exteriorIntGradingR_one e) hx' hz
      (hsym (TauCeti.ι_mem_exteriorIntGradingR_one e) hv (hL_all e hv)) ihx
  have hderiv := hgen_z hu hv
    (fun c ↦ hjac_pt 0 (algebraMap A _ c) (TauCeti.algebraMap_mem_exteriorIntGradingR_zero c)
      (fun a b ↦ by simp [J]) (fun e b ↦ by simp [J])
      (fun e f ↦ by
        change S.schoutenRinehartBracket
            (S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) (ExteriorAlgebra.ι A f))
            (algebraMap A _ c) = _
        simp only [TauCeti.gradedEndBracket_apply, sub_self, zero_mul, Int.negOnePow_zero,
          one_smul, schoutenRinehartBracket_ι_ι, schoutenRinehartBracket_ι_algebraMap,
          S.anchor_bracket, Derivation.commutator_apply, map_sub]))
    (fun z ↦ hjac_pt 1 (ExteriorAlgebra.ι A z) (TauCeti.ι_mem_exteriorIntGradingR_one z)
      (fun a b ↦ by simp [J])
      (fun e b ↦ by
        change S.schoutenRinehartBracket
            (S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) (algebraMap A _ b))
            (ExteriorAlgebra.ι A z) = _
        simp only [TauCeti.gradedEndBracket_apply, sub_self, zero_mul, Int.negOnePow_zero,
          one_smul, schoutenRinehartBracket_ι_algebraMap, schoutenRinehartBracket_algebraMap_ι,
          schoutenRinehartBracket_ι_ι, map_neg, sub_neg_eq_add]
        have hval := congrArg (fun d : Derivation R A A ↦ d b) (S.anchor_bracket e z)
        rw [Derivation.commutator_apply] at hval
        have hgoal : -(S.anchor z (S.anchor e b)) =
            -(S.anchor e (S.anchor z b)) + S.anchor (S.bracket e z) b := by rw [hval]; abel
        simpa only [map_neg, map_add] using congrArg (algebraMap A (ExteriorAlgebra A L)) hgoal)
      (fun e f ↦ by
        change S.schoutenRinehartBracket
            (S.schoutenRinehartBracket (ExteriorAlgebra.ι A e) (ExteriorAlgebra.ι A f))
            (ExteriorAlgebra.ι A z) = _
        simp only [TauCeti.gradedEndBracket_apply, sub_self, zero_mul, Int.negOnePow_zero,
          one_smul, schoutenRinehartBracket_ι_ι]
        rw [S.bracket_jacobi e f z, map_add, add_sub_cancel_right]))
  have heq := LinearMap.congr_fun hderiv w
  rw [TauCeti.gradedEndBracket_apply] at heq
  simpa only [← sub_eq_add_neg] using eq_add_of_sub_eq heq.symm

end JetConstruction
end LieRinehartStructure
end

@[expose] public section

namespace LieRinehartStructure

section GerstenhaberAPI

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- **Existence of the Schouten–Rinehart Gerstenhaber algebra**: for every bundled
`LieRinehartStructure R A L`, `S.schoutenRinehartBracket` is a Gerstenhaber bracket on
`(ExteriorAlgebra A L, exteriorIntGradingR R A L)`. -/
theorem isGerstenhaberAlgebra_schoutenRinehartBracket (S : LieRinehartStructure R A L) :
    TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L)
      S.schoutenRinehartBracket := by
  refine TauCeti.isGerstenhaberAlgebra_iff.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p q u v hu hv
    have h := (S.schoutenRinehartBracket_isGradedDerivation hu).map_mem hv
    rwa [show q + (p - 1) = p + q + -1 by ring] at h
  · intro p q u v hu hv; exact S.schoutenRinehartBracket_skew hu hv
  · intro p q _ u v w hu hv _; exact S.schoutenRinehartBracket_jacobi hu hv w
  · intro p q u v w hu hv; exact (S.schoutenRinehartBracket_isGradedDerivation hu).leibniz hv w

/-- `S.schoutenRinehartBracket` is alternating on degree-`1` generators (`[ι x, ι x]_SR = 0`)
in every characteristic. -/
@[grind =]
theorem schoutenRinehartBracket_ι_self (S : LieRinehartStructure R A L) (x : L) :
    S.schoutenRinehartBracket (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0 := by
  rw [S.schoutenRinehartBracket_ι_ι, S.bracket_self, map_zero]

end GerstenhaberAPI

end LieRinehartStructure

/-! ### 3. Typeclass Schouten–Rinehart API, uniqueness, and separation witnesses -/

namespace LieRinehartAlgebra

section SchoutenRinehartAPI

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieAlgebra R L] [LieRinehartAlgebra R A L]

/-- The canonical **Schouten–Rinehart Gerstenhaber bracket** on `ExteriorAlgebra A L` for any
Lie–Rinehart algebra `(R, A, L)` over arbitrary commutative rings `R` and `A`. -/
noncomputable def schoutenRinehartBracket :
    ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L :=
  (LieRinehartStructure.ofLieRinehartAlgebra R A L).schoutenRinehartBracket

/-- Definitional formula for `LieRinehartAlgebra.schoutenRinehartBracket`. -/
theorem schoutenRinehartBracket_def :
    schoutenRinehartBracket R A L =
      (LieRinehartStructure.ofLieRinehartAlgebra R A L).schoutenRinehartBracket := rfl

@[simp, grind =]
theorem schoutenRinehartBracket_algebraMap_algebraMap (a b : A) :
    schoutenRinehartBracket R A L (algebraMap A (ExteriorAlgebra A L) a)
      (algebraMap A (ExteriorAlgebra A L) b) = 0 :=
  (LieRinehartStructure.ofLieRinehartAlgebra R A L).schoutenRinehartBracket_algebraMap_algebraMap
    a b

@[simp, grind =]
theorem schoutenRinehartBracket_ι_algebraMap (x : L) (a : A) :
    schoutenRinehartBracket R A L (ExteriorAlgebra.ι A x)
      (algebraMap A (ExteriorAlgebra A L) a) =
      algebraMap A (ExteriorAlgebra A L) ⁅x, a⁆ :=
  (LieRinehartStructure.ofLieRinehartAlgebra R A L).schoutenRinehartBracket_ι_algebraMap x a

@[simp, grind =]
theorem schoutenRinehartBracket_algebraMap_ι (a : A) (x : L) :
    schoutenRinehartBracket R A L (algebraMap A (ExteriorAlgebra A L) a)
      (ExteriorAlgebra.ι A x) =
      -algebraMap A (ExteriorAlgebra A L) ⁅x, a⁆ :=
  (LieRinehartStructure.ofLieRinehartAlgebra R A L).schoutenRinehartBracket_algebraMap_ι a x

@[simp, grind =]
theorem schoutenRinehartBracket_ι_ι (x y : L) :
    schoutenRinehartBracket R A L (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y) =
      ExteriorAlgebra.ι A ⁅x, y⁆ :=
  (LieRinehartStructure.ofLieRinehartAlgebra R A L).schoutenRinehartBracket_ι_ι x y

/-- Self-bracket vanishing `[ι A x, ι A x]_SR = 0` in every characteristic. -/
@[grind =]
theorem schoutenRinehartBracket_ι_self (x : L) :
    schoutenRinehartBracket R A L (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0 :=
  (LieRinehartStructure.ofLieRinehartAlgebra R A L).schoutenRinehartBracket_ι_self x

/-- `LieRinehartAlgebra.schoutenRinehartBracket R A L` is a Gerstenhaber bracket on
`(ExteriorAlgebra A L, exteriorIntGradingR R A L)`. -/
theorem isGerstenhaberAlgebra_schoutenRinehartBracket :
    TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L)
      (schoutenRinehartBracket R A L) :=
  (LieRinehartStructure.ofLieRinehartAlgebra R A L).isGerstenhaberAlgebra_schoutenRinehartBracket

end SchoutenRinehartAPI

section Uniqueness

/-- **Uniqueness of Gerstenhaber brackets on `ExteriorAlgebra A L`**: any two Gerstenhaber brackets
on `ExteriorAlgebra A L` that agree on `(ι A x, algebraMap A _ a)` and `(ι A x, ι A y)` are
identically equal. -/
theorem gerstenhaber_exterior_ext {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    {B₁ B₂ : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L}
    (h₁ : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B₁)
    (h₂ : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B₂)
    (hLA : ∀ (x : L) (a : A),
      B₁ (ExteriorAlgebra.ι A x) (algebraMap A _ a) =
        B₂ (ExteriorAlgebra.ι A x) (algebraMap A _ a))
    (hLL : ∀ x y : L,
      B₁ (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y) =
        B₂ (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y)) :
    B₁ = B₂ := by
  have hAA : ∀ a b : A,
      B₁ (algebraMap A _ a) (algebraMap A _ b) = B₂ (algebraMap A _ a) (algebraMap A _ b) := by
    intro a b
    have hm1 : B₁ (algebraMap A _ a) (algebraMap A _ b) ∈
        TauCeti.exteriorIntGradingR R A L (-1) := by
      simpa using h₁.bracket_mem (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
        (TauCeti.algebraMap_mem_exteriorIntGradingR_zero b)
    have hm2 : B₂ (algebraMap A _ a) (algebraMap A _ b) ∈
        TauCeti.exteriorIntGradingR R A L (-1) := by
      simpa using h₂.bracket_mem (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
        (TauCeti.algebraMap_mem_exteriorIntGradingR_zero b)
    rw [TauCeti.exteriorIntGradingR_of_neg (by omega), Submodule.mem_bot] at hm1 hm2
    rw [hm1, hm2]
  have hAL : ∀ (a : A) (x : L),
      B₁ (algebraMap A _ a) (ExteriorAlgebra.ι A x) =
        B₂ (algebraMap A _ a) (ExteriorAlgebra.ι A x) := fun a x ↦ by
    rw [h₁.skew (TauCeti.ι_mem_exteriorIntGradingR_one x)
        (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a),
      h₂.skew (TauCeti.ι_mem_exteriorIntGradingR_one x)
        (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a),
      hLA x a]
  have hright : ∀ ⦃p : ℤ⦄ ⦃u : ExteriorAlgebra A L⦄,
      u ∈ TauCeti.exteriorIntGradingR R A L p →
      (∀ a : A, B₁ u (algebraMap A _ a) = B₂ u (algebraMap A _ a)) →
      (∀ y : L, B₁ u (ExteriorAlgebra.ι A y) = B₂ u (ExteriorAlgebra.ι A y)) →
      B₁ u = B₂ u := by
    intro p u hu hA hL
    have hD1 : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A L) (p - 1) (B₁ u) :=
      ⟨fun {q v} hv ↦ by
          have h := h₁.bracket_mem hu hv; rwa [show p + q + -1 = q + (p - 1) by ring] at h,
       fun {q v} hv w ↦ by simpa only [← sub_eq_add_neg] using h₁.leibniz_right w hu hv⟩
    have hD2 : TauCeti.IsGradedDerivation (TauCeti.exteriorIntGradingR R A L) (p - 1) (B₂ u) :=
      ⟨fun {q v} hv ↦ by
          have h := h₂.bracket_mem hu hv; rwa [show p + q + -1 = q + (p - 1) by ring] at h,
       fun {q v} hv w ↦ by simpa only [← sub_eq_add_neg] using h₂.leibniz_right w hu hv⟩
    ext v
    induction v using ExteriorAlgebra.induction with
    | algebraMap a => exact hA a
    | ι y => exact hL y
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul _ _ ih₁ ih₂ => rw [hD1.leibniz_koszulTwist, hD2.leibniz_koszulTwist, ih₁, ih₂]
  have h1_eq : ∀ a : A, B₁ (algebraMap A _ a) = B₂ (algebraMap A _ a) := fun a ↦
    hright (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a) (hAA a) (hAL a)
  have h2_eq : ∀ x : L, B₁ (ExteriorAlgebra.ι A x) = B₂ (ExteriorAlgebra.ι A x) := fun x ↦
    hright (TauCeti.ι_mem_exteriorIntGradingR_one x) (hLA x) (hLL x)
  refine (TauCeti.InternalGrading.ofDecomposition
    (TauCeti.exteriorIntGradingR R A L)).linearMap_ext fun p u hu ↦ ?_
  rw [TauCeti.InternalGrading.ofDecomposition_piece] at hu
  refine hright hu (fun a ↦ ?_) (fun y ↦ ?_)
  · rw [h₁.skew (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a) hu,
      h₂.skew (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a) hu,
      LinearMap.congr_fun (h1_eq a) u]
  · rw [h₁.skew (TauCeti.ι_mem_exteriorIntGradingR_one y) hu,
      h₂.skew (TauCeti.ι_mem_exteriorIntGradingR_one y) hu, LinearMap.congr_fun (h2_eq y) u]

/-- **Uniqueness of `schoutenRinehartBracket`**: any Gerstenhaber bracket `B` on
`ExteriorAlgebra A L` satisfying `B (ι A x) (algebraMap A _ a) = algebraMap A _ ⁅x, a⁆` and
`B (ι A x) (ι A y) = ι A ⁅x, y⁆` coincides with `schoutenRinehartBracket R A L`. -/
theorem eq_schoutenRinehartBracket {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieAlgebra R L] [LieRinehartAlgebra R A L]
    {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L}
    (hG : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B)
    (hLA : ∀ (x : L) (a : A),
      B (ExteriorAlgebra.ι A x) (algebraMap A _ a) = algebraMap A _ ⁅x, a⁆)
    (hLL : ∀ x y : L,
      B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y) = ExteriorAlgebra.ι A ⁅x, y⁆) :
    B = schoutenRinehartBracket R A L :=
  gerstenhaber_exterior_ext hG (isGerstenhaberAlgebra_schoutenRinehartBracket R A L)
    (fun x a ↦ by rw [hLA, schoutenRinehartBracket_ι_algebraMap])
    (fun x y ↦ by rw [hLL, schoutenRinehartBracket_ι_ι])

end Uniqueness

end LieRinehartAlgebra

namespace LieRinehartStructure

/-- The trivial `LieRinehartStructure` induces the zero Schouten–Rinehart bracket. -/
@[simp, grind =]
theorem schoutenRinehartBracket_trivial (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L] :
    (trivial R A L).schoutenRinehartBracket = 0 :=
  LieRinehartAlgebra.gerstenhaber_exterior_ext
    (trivial R A L).isGerstenhaberAlgebra_schoutenRinehartBracket
    (TauCeti.isGerstenhaberAlgebra_zero _) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

end LieRinehartStructure

namespace LieRinehartAlgebra

section SeparationWitnesses

/-- **Zero/trivial witness**: for an abelian Lie `R`-algebra `g` with trivial anchor `Trivial R g`,
`schoutenRinehartBracket R R (Trivial R g) = 0`. -/
theorem schoutenRinehartBracket_trivial_eq_zero (R g : Type*) [CommRing R] [LieRing g]
    [IsLieAbelian g] [LieAlgebra R g] :
    schoutenRinehartBracket R R (Trivial R g) = 0 := by
  refine (eq_schoutenRinehartBracket (TauCeti.isGerstenhaberAlgebra_zero _)
    (fun x r ↦ by simp) (fun x y ↦ ?_)).symm
  have hxy : ⁅x, y⁆ = (0 : Trivial R g) := Trivial.ext (trivial_lie_zero g g x.ofLie y.ofLie)
  simp [hxy]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Nontrivial separation witness**: over any nontrivial commutative ring `R`, the polynomial
derivative transformation Lie–Rinehart algebra
`Action (Polynomial R) (polynomialDerivativeAction R)` has nonzero Schouten–Rinehart bracket on
its exterior algebra. -/
theorem schoutenRinehartBracket_polynomialDerivativeAction_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    schoutenRinehartBracket R (Polynomial R)
      (Action (Polynomial R) (polynomialDerivativeAction R)) ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun
    (LinearMap.congr_fun h0
      (ExteriorAlgebra.ι (Polynomial R)
        (Action.tmul (α := polynomialDerivativeAction R) 1 (1 : R))))
    (ExteriorAlgebra.ι (Polynomial R)
      (Action.tmul (α := polynomialDerivativeAction R) Polynomial.X (1 : R)))
  rw [schoutenRinehartBracket_ι_ι] at h1
  simp only [LinearMap.zero_apply] at h1
  exact lie_polynomialDerivativeAction_ne_zero R
    ((ExteriorAlgebra.ι_eq_zero_iff (R := Polynomial R) _).mp h1)

end SeparationWitnesses

end LieRinehartAlgebra
