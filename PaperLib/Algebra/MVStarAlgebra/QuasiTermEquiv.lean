module

public import PaperLib.Algebra.MVStarAlgebra.QuasiMVStar
public import PaperLib.Algebra.MVStarAlgebra.QuasiWajsbergStar
public import PaperLib.Algebra.MVStarAlgebra.TermEquiv

/-!
# Mutual Term Equivalence Between Quasi-MV* Algebras and Quasi-Wajsberg* Algebras

Formalizes Cai–Jiang–Chen's two-sided term equivalence between the varieties `QMV*`
(`QuasiMVStarAlgebra`) and `QW*` (`QuasiWajsbergStarAlgebra`), together with the induced functorial
bijections on homomorphisms, isomorphisms, subalgebras, and congruences, compatibility with the
regular `MVStarAlgebra` ↔ `WajsbergStarAlgebra` equivalence and canonical `μ`/`τ` congruences, and
coincidence on the standard real interval model `Set.Icc (-1 : ℝ) 1` and flat integer models.

## Main declarations

- `QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra`: forward translation `f(A)` turning
  `(A, ⊕, -, ⁺, ⁻, 0, 1)` into `(A, →, ¬, ⁺, ⁻, 1)` via `x → y := (-x) ⊕ y` and `¬x := -x`,
  retaining `⁺`, `⁻`, `1`, with `@[simp, grind =]` coordinate and preservation lemmas (`qwsImp`,
  `qwsNeg`, `qwsPos`, `qwsNegPart`, `qwsOne`, `qwsZero`, `qwsSup`, `qwsInf`, `IsRegular`, `qwsLe`,
  `IsRegularAlgebra`, `IsFlat`).
- `QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra`: backward translation `g(W)` turning
  `(W, →, ¬, ⁺, ⁻, 1)` into `(W, ⊕, -, ⁺, ⁻, 0, 1)` via `0 := 1 → 1` (`= x → x`),
  `x ⊕ y := (¬x) → y`, and `-x := ¬x`, retaining `⁺`, `⁻`, `1`, with `@[simp, grind =]` coordinate
  and preservation lemmas (`qmvAdd`, `qmvNeg`, `qmvPos`, `qmvNegPart`, `qmvZero`, `qmvOne`,
  `qmvSup`, `qmvInf`, `IsRegular`, `qmvLe`, `IsRegularAlgebra`, `IsFlat`).
- `QuasiMVStarAlgebra.toQuasiMVStarAlgebra_toQuasiWajsbergStarAlgebra`,
  `QuasiWajsbergStarAlgebra.toQuasiWajsbergStarAlgebra_toQuasiMVStarAlgebra`,
  `quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra`: mutually inverse round-trip identities
  `gf(A) = A` and `fg(W) = W` and bundled equivalence `QuasiMVStarAlgebra A ≃
  QuasiWajsbergStarAlgebra A`.
- `MVStarAlgebra.toQuasiWajsbergStarAlgebra_eq`, `WajsbergStarAlgebra.toQuasiMVStarAlgebra_eq`:
  commutation of the quasi-level and regular-level term equivalences.
- `QuasiMVStarHom.equivQuasiWajsbergStarHom`, `QuasiWajsbergStarHom.equivQuasiMVStarHom`,
  `QuasiMVStarEquiv.equivQuasiWajsbergStarEquiv`, `QuasiWajsbergStarEquiv.equivQuasiMVStarEquiv`,
  `QuasiMVStarSubalgebra.equivQuasiWajsbergStarSubalgebra`,
  `QuasiWajsbergStarCon.equivQuasiMVStarCon`: canonical bijections on homomorphisms, isomorphisms,
  subalgebras, and congruences, preserving `muCon` and `tauCon`.
- `StandardMVStar.toQuasiWajsbergStarAlgebra_eq`, `StandardWajsbergStar.toQuasiMVStarAlgebra_eq`,
  `FlatStrongInt.equivFlatStrongWSInt`, `FlatNonStrongInt.equivFlatNonStrongWSInt`:
  exact instance and isomorphism agreement on `[Nontrivial]` regular and flat models.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Forward Translation `QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra` -/

namespace QuasiMVStarAlgebra
section Forward
variable {A : Type*} [QuasiMVStarAlgebra A]

private lemma qmvNeg_np_neg_zero (x : A) :
    qmvNeg (qmvNegPart (qmvNeg (qmvAdd x qmvZero))) = qmvPos (qmvAdd x qmvZero) := by
  rw [qmvNegPart_of_isRegular (isRegular_neg (isRegular_qmvAdd _ _)), qmvPos_add_zero_eq,
    qmvNeg_qmvAdd, qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvNeg_qmvNeg, qmvAdd_zero_right]

private lemma toQWS_sup_aux (x y : A) :
    qmvAdd (qmvNeg (qmvAdd (qmvNeg (qmvPos (qmvAdd (qmvNeg (qmvPos x)) (qmvPos y))))
      (qmvNegPart (qmvNeg x))))
      (qmvAdd (qmvNeg (qmvNegPart (qmvAdd (qmvNeg (qmvNegPart y)) (qmvNegPart x))))
        (qmvNegPart x)) = qmvSup x y := by
  have hL : qmvNeg (qmvAdd (qmvNeg (qmvPos (qmvAdd (qmvNeg (qmvPos x)) (qmvPos y))))
      (qmvNegPart (qmvNeg x))) =
      qmvAdd (qmvPos x) (qmvPos (qmvAdd (qmvNeg (qmvPos x)) (qmvPos y))) := by
    rw [← qmvAdd_zero_right _ (qmvNegPart (qmvNeg x)), qmvNegPart_add_zero, qmvNeg_qmvAdd_qmvZero,
      qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvNeg_np_neg_zero, ← qmvPos_add_zero, qmvAdd_zero_right,
      qmvAdd_comm]
  have h2 : qmvAdd (qmvNeg (qmvNegPart y)) (qmvNegPart x) =
      qmvNeg (qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y)) := by
    rw [qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvAdd_comm]
  have hR : qmvAdd (qmvNeg (qmvNegPart (qmvAdd (qmvNeg (qmvNegPart y)) (qmvNegPart x))))
      (qmvNegPart x) =
      qmvAdd (qmvNegPart x) (qmvPos (qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y))) := by
    rw [h2, qmvNegPart_of_isRegular (isRegular_neg (isRegular_qmvAdd _ _)),
      qmvPos_of_isRegular (isRegular_qmvAdd _ _), qmvNeg_qmvAdd, qmvNeg_qmvAdd, qmvNeg_qmvNeg,
      qmvNeg_qmvNeg, qmvAdd_comm]
  rw [hL, hR, qmvSup_def]

variable (A) in
/-- Forward translation `f(A)` turning a `QuasiMVStarAlgebra A` into a `QuasiWajsbergStarAlgebra A`
via `x → y := (-x) ⊕ y` and `¬x := -x`, retaining `⁺`, `⁻`, `1`. Kept as an explicit
`@[instance_reducible]` definition rather than a global instance to avoid typeclass loops. -/
@[instance_reducible]
def toQuasiWajsbergStarAlgebra : QuasiWajsbergStarAlgebra A where
  qwsImp x y := qmvAdd (qmvNeg x) y
  qwsNeg := qmvNeg
  qwsPos := qmvPos
  qwsNegPart := qmvNegPart
  qwsOne := qmvOne
  qwsImp_contrapose x y := by rw [qmvNeg_qmvNeg, qmvAdd_comm]
  qwsImp_qwsOne_swap x y z := by
    have hneg : qmvNeg (qmvAdd (qmvNeg (qmvAdd (qmvNeg x) qmvOne))
        (qmvAdd (qmvNeg (qmvAdd (qmvNeg y) qmvOne)) z)) =
        qmvNeg (qmvAdd (qmvNeg (qmvAdd (qmvNeg y) qmvOne))
          (qmvAdd (qmvNeg (qmvAdd (qmvNeg x) qmvOne)) z)) := by
      simp only [qmvNeg_qmvAdd, qmvNeg_qmvNeg]
      rw [qmvAdd_comm (qmvNeg x) qmvOne, qmvAdd_comm (qmvNeg y) qmvOne,
        qmvAdd_comm (qmvAdd qmvOne (qmvNeg y)) (qmvNeg z),
        qmvAdd_assoc_one (qmvNeg x) (qmvNeg z) (qmvNeg y),
        qmvAdd_comm (qmvAdd (qmvAdd qmvOne (qmvNeg x)) (qmvNeg z)) (qmvAdd qmvOne (qmvNeg y))]
    simpa only [qmvNeg_qmvNeg] using congrArg qmvNeg hneg
  qwsImp_qwsOne_left x := by
    rw [qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvAdd_comm qmvOne (qmvNeg x), qmvAdd_one_one]
  qwsImp_self_qwsImp _ _ _ := by
    rw [qmvNeg_qmvAdd_self, qmvNeg_qmvZero, qmvZero_qmvAdd, qmvAdd_add_zero]
  qwsZero_qwsImp_qwsPos _ := by
    rw [qmvNeg_qmvAdd_self, qmvNeg_qmvZero, qmvZero_qmvAdd, qmvZero_qmvAdd, qmvPos_add_zero]
  qwsPos_qwsZero_qwsImp_eq x := by
    rw [qmvNeg_qmvAdd_self, qmvNeg_qmvZero, qmvZero_qmvAdd, qmvPos_add_zero_eq, qmvNeg_qmvAdd,
      qmvNeg_qmvNeg, qmvAdd_comm x (qmvNeg qmvOne), qmvAdd_comm _ qmvOne]
  qwsZero_qwsImp_qwsNegPart _ := by
    rw [qmvNeg_qmvAdd_self, qmvNeg_qmvZero, qmvZero_qmvAdd, qmvZero_qmvAdd, qmvNegPart_add_zero]
  qwsNegPart_qwsZero_qwsImp_eq x := by
    rw [qmvNeg_qmvAdd_self, qmvNeg_qmvZero, qmvZero_qmvAdd, qmvNegPart_add_zero_eq, qmvNeg_qmvAdd,
      qmvNeg_qmvNeg, qmvNeg_qmvNeg, qmvAdd_comm x qmvOne, qmvAdd_comm _ (qmvNeg qmvOne)]
  qwsImp_decomp x y := by
    have hL : qmvNeg (qmvAdd (qmvNeg (qmvPos y)) (qmvNegPart x)) =
        qmvAdd (qmvPos (qmvNeg x)) (qmvPos y) := by
      have h0 : qmvAdd (qmvNeg (qmvPos y)) (qmvNegPart x) =
          qmvAdd (qmvNeg (qmvPos y)) (qmvNegPart (qmvNeg (qmvAdd (qmvNeg x) qmvZero))) := by
        rw [← qmvAdd_zero_right _ (qmvNegPart x), qmvNegPart_add_zero, ← qmvNeg_qmvAdd_qmvZero,
          qmvNeg_qmvNeg]
      rw [h0, qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvNeg_np_neg_zero, ← qmvPos_add_zero,
        qmvAdd_zero_right, qmvAdd_comm]
    have hR : qmvAdd (qmvNeg (qmvPos x)) (qmvNegPart y) =
        qmvAdd (qmvNegPart (qmvNeg x)) (qmvNegPart y) := by
      rw [← qmvAdd_zero_left (qmvNeg (qmvPos x)), ← qmvAdd_zero_left (qmvNegPart (qmvNeg x)),
        qmvNeg_qmvAdd_qmvZero, qmvPos_add_zero, qmvPos_add_zero_eq, qmvNegPart_add_zero,
        qmvNegPart_add_zero_eq, qmvNeg_qmvAdd, qmvNeg_qmvAdd, qmvNeg_qmvNeg]
    rw [hL, hR, ← qmvAdd_eq_pos_neg (qmvNeg x) y]
  qwsNeg_qwsImp x y := by rw [qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvAdd_comm]
  qwsNeg_qwsNeg := qmvNeg_qmvNeg
  qwsPos_qwsImp_qwsNeg x y := by simp only [qmvNeg_qmvNeg]; exact qmvPos_neg_add_add x y
  qwsSup_comm' x y := by dsimp only; simp only [toQWS_sup_aux]; exact qmvSup_comm x y
  qwsSup_assoc' x y z := by dsimp only; simp only [toQWS_sup_aux]; exact qmvSup_assoc x y z
  qwsImp_qwsSup' x y z := by
    dsimp only; simp only [toQWS_sup_aux]; exact qmvAdd_qmvSup (qmvNeg x) y z

section CoordLemmas
variable (x y : A)
@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsImp :
    @QuasiWajsbergStarAlgebra.qwsImp A (toQuasiWajsbergStarAlgebra A) x y =
      qmvAdd (qmvNeg x) y := rfl

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsNeg :
    @QuasiWajsbergStarAlgebra.qwsNeg A (toQuasiWajsbergStarAlgebra A) x = qmvNeg x := rfl

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsPos :
    @QuasiWajsbergStarAlgebra.qwsPos A (toQuasiWajsbergStarAlgebra A) x = qmvPos x := rfl

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsNegPart :
    @QuasiWajsbergStarAlgebra.qwsNegPart A (toQuasiWajsbergStarAlgebra A) x = qmvNegPart x := rfl

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsOne :
    @QuasiWajsbergStarAlgebra.qwsOne A (toQuasiWajsbergStarAlgebra A) = qmvOne := rfl

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsZero :
    @QuasiWajsbergStarAlgebra.qwsZero A (toQuasiWajsbergStarAlgebra A) = qmvZero :=
  qmvNeg_qmvAdd_self qmvOne

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsSup :
    @QuasiWajsbergStarAlgebra.qwsSup A (toQuasiWajsbergStarAlgebra A) x y = qmvSup x y :=
  toQWS_sup_aux x y

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsInf :
    @QuasiWajsbergStarAlgebra.qwsInf A (toQuasiWajsbergStarAlgebra A) x y = qmvInf x y :=
  congrArg qmvNeg (toQWS_sup_aux (qmvNeg x) (qmvNeg y))

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_isRegular_iff :
    @QuasiWajsbergStarAlgebra.IsRegular A (toQuasiWajsbergStarAlgebra A) x ↔ IsRegular x := by
  let _ := toQuasiWajsbergStarAlgebra A
  simp only [QuasiWajsbergStarAlgebra.isRegular_def, isRegular_def,
    toQuasiWajsbergStarAlgebra_qwsImp, toQuasiWajsbergStarAlgebra_qwsZero, qmvNeg_qmvZero,
    qmvZero_qmvAdd]

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_qwsLe_iff :
    @QuasiWajsbergStarAlgebra.qwsLe A (toQuasiWajsbergStarAlgebra A) x y ↔ qmvLe x y := by
  let _ := toQuasiWajsbergStarAlgebra A
  simp only [QuasiWajsbergStarAlgebra.qwsLe_def, qmvLe_def, toQuasiWajsbergStarAlgebra_qwsSup,
    toQuasiWajsbergStarAlgebra_qwsImp, toQuasiWajsbergStarAlgebra_qwsZero, qmvNeg_qmvZero,
    qmvZero_qmvAdd]

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_isRegularAlgebra_iff :
    @QuasiWajsbergStarAlgebra.IsRegularAlgebra A (toQuasiWajsbergStarAlgebra A) ↔
      IsRegularAlgebra A := forall_congr' toQuasiWajsbergStarAlgebra_isRegular_iff

@[simp, grind =] theorem toQuasiWajsbergStarAlgebra_isFlat_iff :
    @QuasiWajsbergStarAlgebra.IsFlat A (toQuasiWajsbergStarAlgebra A) ↔ IsFlat A := by
  let _ := toQuasiWajsbergStarAlgebra A
  simp only [QuasiWajsbergStarAlgebra.isFlat_def, isFlat_def, toQuasiWajsbergStarAlgebra_qwsZero,
    toQuasiWajsbergStarAlgebra_qwsOne]
end CoordLemmas
end Forward
end QuasiMVStarAlgebra

/-! ### Section 2: Backward Translation `QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra` -/

namespace QuasiWajsbergStarAlgebra
section Backward
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

private lemma toQMV_neg_add (x y : W) : qwsNeg (qwsImp (qwsNeg x) y) = qwsImp x (qwsNeg y) := by
  rw [qwsNeg_qwsImp, qwsImp_contrapose y (qwsNeg x), qwsNeg_qwsNeg]

private lemma qwsZero_qwsImp_neg_pos (x : W) :
    qwsImp qwsZero (qwsNeg (qwsPos x)) = qwsImp qwsZero (qwsNegPart (qwsNeg x)) := by
  rw [qwsZero_qwsImp_qwsNeg, qwsZero_qwsImp_qwsPos',
    qwsNeg_qwsPos_of_isRegular (isRegular_qwsImp _ _), ← qwsZero_qwsImp_qwsNeg,
    ← qwsZero_qwsImp_qwsNegPart']

private lemma toQMV_sup_aux (x y : W) :
    qwsImp (qwsNeg (qwsImp (qwsNeg (qwsPos x)) (qwsPos (qwsImp (qwsPos x) (qwsPos y)))))
      (qwsImp (qwsNeg (qwsNegPart x)) (qwsPos (qwsImp (qwsNegPart x) (qwsNegPart y)))) =
      qwsSup x y := by
  have hq := qwsNeg_qwsPos_of_isRegular (isRegular_qwsImp (qwsNegPart x) (qwsNegPart y))
  rw [qwsNeg_qwsImp] at hq
  rw [qwsNeg_qwsImp, ← qwsImp_zero_right _ (qwsNeg (qwsPos x)), qwsZero_qwsImp_neg_pos,
    qwsImp_zero_right, qwsNeg_qwsImp_comm (qwsNegPart x), hq, qwsSup_def]

variable (W) in
/-- Backward translation `g(W)` turning a `QuasiWajsbergStarAlgebra W` into a `QuasiMVStarAlgebra W`
via `0 := 1 → 1` (`= x → x`), `x ⊕ y := (¬x) → y`, and `-x := ¬x`, retaining `⁺`, `⁻`, `1`. Kept as
an explicit `@[instance_reducible]` definition rather than a global instance to avoid loops. -/
@[instance_reducible]
def toQuasiMVStarAlgebra : QuasiMVStarAlgebra W where
  qmvAdd x y := qwsImp (qwsNeg x) y
  qmvNeg := qwsNeg
  qmvPos := qwsPos
  qmvNegPart := qwsNegPart
  qmvZero := qwsZero
  qmvOne := qwsOne
  qmvAdd_comm := qwsNeg_qwsImp_comm
  qmvAdd_assoc_one x y z := by
    have hswap := qwsImp_qwsOne_swap (qwsNeg x) (qwsNeg z) (qwsNeg y)
    have hr (w : W) : qwsImp (qwsNeg w) qwsOne = qwsImp (qwsNeg qwsOne) w := by
      rw [qwsImp_contrapose (qwsNeg qwsOne) w, qwsNeg_qwsNeg]
    rw [hr x, hr z, ← toQMV_neg_add _ y, qwsNeg_qwsImp_comm _ y, ← toQMV_neg_add _ (qwsImp _ _),
      ← toQMV_neg_add _ y, ← toQMV_neg_add _ (qwsImp _ y),
      qwsNeg_qwsImp_comm (qwsImp (qwsNeg qwsOne) z)] at hswap
    simpa only [qwsNeg_qwsNeg] using congrArg qwsNeg hswap
  qmvAdd_one_one _ := by rw [qwsNeg_qwsImp, qwsImp_qwsOne_left]
  qmvAdd_add_zero _ _ := by rw [qwsNeg_qwsImp_comm _ qwsZero, qwsNeg_qwsZero, qwsZero_qwsImp_qwsImp]
  qmvPos_add_zero x := by
    rw [qwsNeg_qwsImp_comm _ qwsZero, qwsNeg_qwsZero, qwsNeg_qwsImp_comm x qwsZero, qwsNeg_qwsZero,
      qwsZero_qwsImp_qwsPos']
  qmvPos_add_zero_eq x := by
    rw [qwsNeg_qwsImp_comm x qwsZero, qwsNeg_qwsZero, qwsZero_def, qwsPos_qwsZero_qwsImp_eq,
      qwsNeg_qwsNeg, qwsImp_contrapose (qwsNeg qwsOne) (qwsImp qwsOne x), qwsNeg_qwsImp,
      qwsNeg_qwsNeg]
  qmvNegPart_add_zero x := by
    rw [qwsNeg_qwsImp_comm _ qwsZero, qwsNeg_qwsZero, qwsNeg_qwsImp_comm x qwsZero, qwsNeg_qwsZero,
      qwsZero_qwsImp_qwsNegPart']
  qmvNegPart_add_zero_eq x := by
    rw [qwsNeg_qwsImp_comm x qwsZero, qwsNeg_qwsZero, qwsZero_def, qwsNegPart_qwsZero_qwsImp_eq,
      qwsNeg_qwsNeg, qwsImp_contrapose qwsOne (qwsImp (qwsNeg qwsOne) x), qwsNeg_qwsImp]
  qmvAdd_eq_pos_neg x y := by
    have hnp := congrArg qwsNeg (qwsZero_qwsImp_neg_pos (qwsNeg x))
    rw [qwsNeg_qwsNeg, ← qwsZero_qwsImp_qwsNeg, ← qwsZero_qwsImp_qwsNeg, qwsNeg_qwsNeg] at hnp
    rw [qwsImp_decomp (qwsNeg x) y, ← qwsImp_zero_right _ (qwsNegPart (qwsNeg x)),
      ← qwsZero_qwsImp_neg_pos, qwsImp_zero_right, ← qwsNeg_qwsImp (qwsNeg (qwsPos x)),
      ← qwsImp_zero_left (qwsPos (qwsNeg x)), hnp, qwsImp_zero_left]
  qmvZero_eq_neg := qwsNeg_qwsZero.symm
  qmvAdd_neg_self x := qwsImp_self (qwsNeg x)
  qmvNeg_qmvAdd x y := by rw [toQMV_neg_add, qwsNeg_qwsNeg]
  qmvNeg_qmvNeg := qwsNeg_qwsNeg
  qmvPos_neg_add_add x y := by simp only [qwsNeg_qwsNeg]; exact qwsPos_qwsImp_qwsNeg x y
  qmvSup_comm' x y := by dsimp only; simp only [qwsNeg_qwsNeg, toQMV_sup_aux]; exact qwsSup_comm x y
  qmvSup_assoc' x y z := by
    dsimp only; simp only [qwsNeg_qwsNeg, toQMV_sup_aux]; exact qwsSup_assoc x y z
  qmvAdd_qmvSup' x y z := by
    dsimp only; simp only [qwsNeg_qwsNeg, toQMV_sup_aux]; exact qwsImp_qwsSup (qwsNeg x) y z

section CoordLemmas
variable (x y : W)
@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvAdd :
    @QuasiMVStarAlgebra.qmvAdd W (toQuasiMVStarAlgebra W) x y = qwsImp (qwsNeg x) y := rfl

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvNeg :
    @QuasiMVStarAlgebra.qmvNeg W (toQuasiMVStarAlgebra W) x = qwsNeg x := rfl

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvPos :
    @QuasiMVStarAlgebra.qmvPos W (toQuasiMVStarAlgebra W) x = qwsPos x := rfl

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvNegPart :
    @QuasiMVStarAlgebra.qmvNegPart W (toQuasiMVStarAlgebra W) x = qwsNegPart x := rfl

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvZero :
    @QuasiMVStarAlgebra.qmvZero W (toQuasiMVStarAlgebra W) = qwsZero := rfl

/-- Neutral constant characterization: the zero `0` of `toQuasiMVStarAlgebra W` equals `x → x`. -/
theorem toQuasiMVStarAlgebra_qmvZero_eq_qwsImp_self :
    @QuasiMVStarAlgebra.qmvZero W (toQuasiMVStarAlgebra W) = qwsImp x x := (qwsImp_self x).symm

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvOne :
    @QuasiMVStarAlgebra.qmvOne W (toQuasiMVStarAlgebra W) = qwsOne := rfl

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvSup :
    @QuasiMVStarAlgebra.qmvSup W (toQuasiMVStarAlgebra W) x y = qwsSup x y := by
  let _ := toQuasiMVStarAlgebra W; rw [QuasiMVStarAlgebra.qmvSup_def]
  simp only [toQuasiMVStarAlgebra_qmvAdd, toQuasiMVStarAlgebra_qmvNeg, toQuasiMVStarAlgebra_qmvPos,
    toQuasiMVStarAlgebra_qmvNegPart, qwsNeg_qwsNeg, toQMV_sup_aux]

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvInf :
    @QuasiMVStarAlgebra.qmvInf W (toQuasiMVStarAlgebra W) x y = qwsInf x y := by
  let _ := toQuasiMVStarAlgebra W; simp only [QuasiMVStarAlgebra.qmvInf_def, qwsInf_def,
    toQuasiMVStarAlgebra_qmvSup, toQuasiMVStarAlgebra_qmvNeg]

@[simp, grind =] theorem toQuasiMVStarAlgebra_isRegular_iff :
    @QuasiMVStarAlgebra.IsRegular W (toQuasiMVStarAlgebra W) x ↔ IsRegular x := by
  let _ := toQuasiMVStarAlgebra W; rw [QuasiMVStarAlgebra.isRegular_def, isRegular_def,
    toQuasiMVStarAlgebra_qmvAdd, toQuasiMVStarAlgebra_qmvZero, qwsNeg_qwsImp_comm, qwsNeg_qwsZero]

@[simp, grind =] theorem toQuasiMVStarAlgebra_qmvLe_iff :
    @QuasiMVStarAlgebra.qmvLe W (toQuasiMVStarAlgebra W) x y ↔ qwsLe x y := by
  let _ := toQuasiMVStarAlgebra W; rw [QuasiMVStarAlgebra.qmvLe_def, qwsLe_def,
    toQuasiMVStarAlgebra_qmvSup, toQuasiMVStarAlgebra_qmvAdd, toQuasiMVStarAlgebra_qmvZero,
    qwsNeg_qwsImp_comm, qwsNeg_qwsZero]

@[simp, grind =] theorem toQuasiMVStarAlgebra_isRegularAlgebra_iff :
    @QuasiMVStarAlgebra.IsRegularAlgebra W (toQuasiMVStarAlgebra W) ↔ IsRegularAlgebra W :=
  forall_congr' toQuasiMVStarAlgebra_isRegular_iff

@[simp, grind =] theorem toQuasiMVStarAlgebra_isFlat_iff :
    @QuasiMVStarAlgebra.IsFlat W (toQuasiMVStarAlgebra W) ↔ IsFlat W := by
  let _ := toQuasiMVStarAlgebra W; rw [QuasiMVStarAlgebra.isFlat_def, isFlat_def,
    toQuasiMVStarAlgebra_qmvZero, toQuasiMVStarAlgebra_qmvOne]
end CoordLemmas
end Backward
end QuasiWajsbergStarAlgebra

/-! ### Section 3: Round-Trip Equivalences, Morphism Bijections, and Model Coincidence -/

section RoundTripAndMorphisms
open QuasiMVStarAlgebra (toQuasiWajsbergStarAlgebra qmvAdd qmvNeg qmvOne qmvNeg_qmvAdd_self
  qmvNeg_qmvNeg)
open QuasiWajsbergStarAlgebra (toQuasiMVStarAlgebra qwsImp qwsNeg qwsNeg_qwsNeg)

/-- Round-trip identity `gf(A) = A` on `QuasiMVStarAlgebra` instances. -/
@[simp, grind =]
theorem QuasiMVStarAlgebra.toQuasiMVStarAlgebra_toQuasiWajsbergStarAlgebra (A : Type*)
    [inst : QuasiMVStarAlgebra A] : @toQuasiMVStarAlgebra A (toQuasiWajsbergStarAlgebra A) = inst :=
  ext_inst (fun x y ↦ congrArg (qmvAdd · y) (qmvNeg_qmvNeg x)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) toQuasiWajsbergStarAlgebra_qwsZero rfl

/-- Round-trip identity `fg(W) = W` on `QuasiWajsbergStarAlgebra` instances. -/
@[simp, grind =]
theorem QuasiWajsbergStarAlgebra.toQuasiWajsbergStarAlgebra_toQuasiMVStarAlgebra (W : Type*)
    [inst : QuasiWajsbergStarAlgebra W] :
    @toQuasiWajsbergStarAlgebra W (toQuasiMVStarAlgebra W) = inst :=
  ext_inst (fun x y ↦ congrArg (qwsImp · y) (qwsNeg_qwsNeg x)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) rfl

/-- Compatibility of `toQuasiWajsbergStarAlgebra` with `MVStarAlgebra.toWajsbergStarAlgebra`. -/
theorem MVStarAlgebra.toQuasiWajsbergStarAlgebra_eq (B : Type*) [MVStarAlgebra B] :
    toQuasiWajsbergStarAlgebra B =
      @WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra B (toWajsbergStarAlgebra B) :=
  QuasiWajsbergStarAlgebra.ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun x ↦ (toWajsbergStarAlgebra_posPart x).symm)
    (fun x ↦ (toWajsbergStarAlgebra_negPart x).symm) rfl

/-- Compatibility of `toQuasiMVStarAlgebra` with `WajsbergStarAlgebra.toMVStarAlgebra`. -/
theorem WajsbergStarAlgebra.toQuasiMVStarAlgebra_eq (M : Type*) [WajsbergStarAlgebra M] :
    toQuasiMVStarAlgebra M = @MVStarAlgebra.toQuasiMVStarAlgebra M (toMVStarAlgebra M) :=
  QuasiMVStarAlgebra.ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun x ↦ (toMVStarAlgebra_posPart x).symm) (fun x ↦ (toMVStarAlgebra_negPart x).symm) rfl rfl

/-- Canonical equivalence `QuasiMVStarAlgebra A ≃ QuasiWajsbergStarAlgebra A` witnessing the mutual
term equivalence between the varieties `QMV*` and `QW*`. -/
def quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra (A : Type*) :
    QuasiMVStarAlgebra A ≃ QuasiWajsbergStarAlgebra A :=
  ⟨fun i ↦ @toQuasiWajsbergStarAlgebra A i, fun i ↦ @toQuasiMVStarAlgebra A i,
    fun i ↦ @QuasiMVStarAlgebra.toQuasiMVStarAlgebra_toQuasiWajsbergStarAlgebra A i,
    fun i ↦ @QuasiWajsbergStarAlgebra.toQuasiWajsbergStarAlgebra_toQuasiMVStarAlgebra A i⟩

@[simp, grind =] theorem quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra_apply {A : Type*}
    (i : QuasiMVStarAlgebra A) :
    quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A i = @toQuasiWajsbergStarAlgebra A i := rfl

@[simp, grind =] theorem quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra_symm_apply {A : Type*}
    (i : QuasiWajsbergStarAlgebra A) :
    (quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A).symm i = @toQuasiMVStarAlgebra A i := rfl

/-- Canonical bijection `QuasiMVStarHom A₁ A₂ ≃ QuasiWajsbergStarHom A₁ A₂` under `f`. -/
def QuasiMVStarHom.equivQuasiWajsbergStarHom (A₁ A₂ : Type*) [QuasiMVStarAlgebra A₁]
    [QuasiMVStarAlgebra A₂] : QuasiMVStarHom A₁ A₂ ≃
      @QuasiWajsbergStarHom A₁ A₂ (toQuasiWajsbergStarAlgebra A₁)
        (toQuasiWajsbergStarAlgebra A₂) :=
  let w₁ := toQuasiWajsbergStarAlgebra A₁; let w₂ := toQuasiWajsbergStarAlgebra A₂
  { toFun f := @QuasiWajsbergStarHom.mk A₁ A₂ w₁ w₂ f f.map_qmvOne f.map_qmvNeg f.map_qmvPos
      f.map_qmvNegPart fun x y ↦
        (f.map_qmvAdd _ y).trans (congrArg (qmvAdd · (f y)) (f.map_qmvNeg x))
    invFun g := ⟨g.toFun, by
        have h0 : g.toFun (qmvAdd (qmvNeg qmvOne) qmvOne) =
            qmvAdd (qmvNeg (g.toFun qmvOne)) (g.toFun qmvOne) := g.map_qwsImp' qmvOne qmvOne
        have h1 : g.toFun qmvOne = qmvOne := g.map_qwsOne'
        rwa [qmvNeg_qmvAdd_self, h1, qmvNeg_qmvAdd_self] at h0,
        g.map_qwsOne', g.map_qwsNeg', g.map_qwsPos', g.map_qwsNegPart', fun x y ↦ by
        have hi : g.toFun (qmvAdd (qmvNeg (qmvNeg x)) y) =
            qmvAdd (qmvNeg (g.toFun (qmvNeg x))) (g.toFun y) := g.map_qwsImp' (qmvNeg x) y
        have hn : g.toFun (qmvNeg x) = qmvNeg (g.toFun x) := g.map_qwsNeg' x
        rwa [qmvNeg_qmvNeg, hn, qmvNeg_qmvNeg] at hi⟩
    left_inv _ := QuasiMVStarHom.ext fun _ ↦ rfl
    right_inv _ := @QuasiWajsbergStarHom.ext A₁ A₂ w₁ w₂ _ _ fun _ ↦ rfl }

/-- Canonical bijection `QuasiWajsbergStarHom W₁ W₂ ≃ QuasiMVStarHom W₁ W₂` under `g`. -/
def QuasiWajsbergStarHom.equivQuasiMVStarHom (W₁ W₂ : Type*) [QuasiWajsbergStarAlgebra W₁]
    [QuasiWajsbergStarAlgebra W₂] : QuasiWajsbergStarHom W₁ W₂ ≃
      @QuasiMVStarHom W₁ W₂ (toQuasiMVStarAlgebra W₁) (toQuasiMVStarAlgebra W₂) :=
  let m₁ := toQuasiMVStarAlgebra W₁; let m₂ := toQuasiMVStarAlgebra W₂
  { toFun f := @QuasiMVStarHom.mk W₁ W₂ m₁ m₂ f f.map_qwsZero f.map_qwsOne f.map_qwsNeg
      f.map_qwsPos f.map_qwsNegPart fun x y ↦
        (f.map_qwsImp _ y).trans (congrArg (qwsImp · (f y)) (f.map_qwsNeg x))
    invFun g := ⟨g.toFun, g.map_qmvOne', g.map_qmvNeg', g.map_qmvPos', g.map_qmvNegPart',
      fun x y ↦ by
        have ha : g.toFun (qwsImp (qwsNeg (qwsNeg x)) y) =
            qwsImp (qwsNeg (g.toFun (qwsNeg x))) (g.toFun y) := g.map_qmvAdd' (qwsNeg x) y
        have hn : g.toFun (qwsNeg x) = qwsNeg (g.toFun x) := g.map_qmvNeg' x
        rwa [qwsNeg_qwsNeg, hn, qwsNeg_qwsNeg] at ha⟩
    left_inv _ := QuasiWajsbergStarHom.ext fun _ ↦ rfl
    right_inv _ := @QuasiMVStarHom.ext W₁ W₂ m₁ m₂ _ _ fun _ ↦ rfl }

/-- Canonical bijection `QuasiMVStarEquiv A₁ A₂ ≃ QuasiWajsbergStarEquiv A₁ A₂` under `f`. -/
def QuasiMVStarEquiv.equivQuasiWajsbergStarEquiv (A₁ A₂ : Type*) [QuasiMVStarAlgebra A₁]
    [QuasiMVStarAlgebra A₂] : QuasiMVStarEquiv A₁ A₂ ≃
      @QuasiWajsbergStarEquiv A₁ A₂ (toQuasiWajsbergStarAlgebra A₁)
        (toQuasiWajsbergStarAlgebra A₂) :=
  let w₁ := toQuasiWajsbergStarAlgebra A₁; let w₂ := toQuasiWajsbergStarAlgebra A₂
  { toFun e :=
      let h := QuasiMVStarHom.equivQuasiWajsbergStarHom A₁ A₂ e.toQuasiMVStarHom
      @QuasiWajsbergStarEquiv.mk A₁ A₂ w₁ w₂ e.toEquiv h.map_qwsOne' h.map_qwsNeg' h.map_qwsPos'
        h.map_qwsNegPart' h.map_qwsImp'
    invFun e :=
      let h := (QuasiMVStarHom.equivQuasiWajsbergStarHom A₁ A₂).symm
        (@QuasiWajsbergStarEquiv.toQuasiWajsbergStarHom A₁ A₂ w₁ w₂ e)
      ⟨e.toEquiv, h.map_qmvZero', h.map_qmvOne', h.map_qmvNeg', h.map_qmvPos', h.map_qmvNegPart',
        h.map_qmvAdd'⟩
    left_inv _ := QuasiMVStarEquiv.ext fun _ ↦ rfl
    right_inv _ := @QuasiWajsbergStarEquiv.ext A₁ A₂ w₁ w₂ _ _ fun _ ↦ rfl }

/-- Canonical bijection `QuasiWajsbergStarEquiv W₁ W₂ ≃ QuasiMVStarEquiv W₁ W₂` under `g`. -/
def QuasiWajsbergStarEquiv.equivQuasiMVStarEquiv (W₁ W₂ : Type*) [QuasiWajsbergStarAlgebra W₁]
    [QuasiWajsbergStarAlgebra W₂] : QuasiWajsbergStarEquiv W₁ W₂ ≃
      @QuasiMVStarEquiv W₁ W₂ (toQuasiMVStarAlgebra W₁) (toQuasiMVStarAlgebra W₂) :=
  let m₁ := toQuasiMVStarAlgebra W₁; let m₂ := toQuasiMVStarAlgebra W₂
  { toFun e :=
      let h := QuasiWajsbergStarHom.equivQuasiMVStarHom W₁ W₂ e.toQuasiWajsbergStarHom
      @QuasiMVStarEquiv.mk W₁ W₂ m₁ m₂ e.toEquiv h.map_qmvZero' h.map_qmvOne' h.map_qmvNeg'
        h.map_qmvPos' h.map_qmvNegPart' h.map_qmvAdd'
    invFun e :=
      let h := (QuasiWajsbergStarHom.equivQuasiMVStarHom W₁ W₂).symm
        (@QuasiMVStarEquiv.toQuasiMVStarHom W₁ W₂ m₁ m₂ e)
      ⟨e.toEquiv, h.map_qwsOne', h.map_qwsNeg', h.map_qwsPos', h.map_qwsNegPart', h.map_qwsImp'⟩
    left_inv _ := QuasiWajsbergStarEquiv.ext fun _ ↦ rfl
    right_inv _ := @QuasiMVStarEquiv.ext W₁ W₂ m₁ m₂ _ _ fun _ ↦ rfl }

/-- Canonical bijection between subalgebras of `A` and of `toQuasiWajsbergStarAlgebra A`. -/
def QuasiMVStarSubalgebra.equivQuasiWajsbergStarSubalgebra (A : Type*) [QuasiMVStarAlgebra A] :
    QuasiMVStarSubalgebra A ≃
      @QuasiWajsbergStarSubalgebra A (toQuasiWajsbergStarAlgebra A) :=
  let w := toQuasiWajsbergStarAlgebra A
  { toFun S := @QuasiWajsbergStarSubalgebra.mk A w S.carrier S.qmvOne_mem' S.qmvNeg_mem'
      S.qmvPos_mem' S.qmvNegPart_mem' fun hx hy ↦ S.qmvAdd_mem' (S.qmvNeg_mem' hx) hy
    invFun S := ⟨S.carrier, by
        have h : qmvAdd (qmvNeg qmvOne) qmvOne ∈ S.carrier :=
          S.qwsImp_mem' S.qwsOne_mem' S.qwsOne_mem'
        rwa [qmvNeg_qmvAdd_self] at h,
        S.qwsOne_mem', S.qwsNeg_mem', S.qwsPos_mem', S.qwsNegPart_mem', fun {x y} hx hy ↦ by
        have h : qmvAdd (qmvNeg (qmvNeg x)) y ∈ S.carrier := S.qwsImp_mem' (S.qwsNeg_mem' hx) hy
        rwa [qmvNeg_qmvNeg] at h⟩
    left_inv _ := QuasiMVStarSubalgebra.ext fun _ ↦ Iff.rfl
    right_inv _ := @QuasiWajsbergStarSubalgebra.ext A w _ _ fun _ ↦ Iff.rfl }

/-- Canonical bijection between congruences on `W` and congruences on `toQuasiMVStarAlgebra W`. -/
def QuasiWajsbergStarCon.equivQuasiMVStarCon (W : Type*) [QuasiWajsbergStarAlgebra W] :
    QuasiWajsbergStarCon W ≃ @QuasiMVStarCon W (toQuasiMVStarAlgebra W) :=
  let m := toQuasiMVStarAlgebra W
  { toFun θ := @QuasiMVStarCon.mk W m ⟨θ.r, ⟨θ.refl', θ.symm', θ.trans'⟩⟩
      (fun h₁ h₂ ↦ θ.imp_compat' (θ.neg_compat' h₁) h₂) θ.neg_compat' θ.pos_compat'
      θ.negPart_compat'
    invFun θ := ⟨θ.r, θ.refl, θ.symm, θ.trans, fun {x₁ y₁ x₂ y₂} h₁ h₂ ↦ by
        have ha : θ.r (qwsImp (qwsNeg (qwsNeg x₁)) x₂) (qwsImp (qwsNeg (qwsNeg y₁)) y₂) :=
          θ.add_compat' (θ.neg_compat' h₁) h₂
        rwa [qwsNeg_qwsNeg, qwsNeg_qwsNeg] at ha,
        θ.neg_compat', θ.pos_compat', θ.negPart_compat'⟩
    left_inv _ := QuasiWajsbergStarCon.ext fun _ _ ↦ Iff.rfl
    right_inv _ := @QuasiMVStarCon.ext W m _ _ fun _ _ ↦ Iff.rfl }

section MorphismAndConSimp
variable {A₁ A₂ W₁ W₂ W : Type*} [QuasiMVStarAlgebra A₁] [QuasiMVStarAlgebra A₂]
  [QuasiWajsbergStarAlgebra W₁] [QuasiWajsbergStarAlgebra W₂] [QuasiWajsbergStarAlgebra W]
@[simp, grind =] theorem QuasiMVStarHom.equivQuasiWajsbergStarHom_apply
    (f : QuasiMVStarHom A₁ A₂) (x : A₁) : (@QuasiWajsbergStarHom.toFun A₁ A₂
      (toQuasiWajsbergStarAlgebra A₁) (toQuasiWajsbergStarAlgebra A₂)
      (equivQuasiWajsbergStarHom A₁ A₂ f)) x = f x := rfl

@[simp, grind =] theorem QuasiWajsbergStarHom.equivQuasiMVStarHom_apply
    (f : QuasiWajsbergStarHom W₁ W₂) (x : W₁) : (@QuasiMVStarHom.toFun W₁ W₂
      (toQuasiMVStarAlgebra W₁) (toQuasiMVStarAlgebra W₂) (equivQuasiMVStarHom W₁ W₂ f)) x =
      f x := rfl

@[simp, grind =] theorem QuasiMVStarEquiv.equivQuasiWajsbergStarEquiv_apply
    (e : QuasiMVStarEquiv A₁ A₂) (x : A₁) : (@QuasiWajsbergStarEquiv.toEquiv A₁ A₂
      (toQuasiWajsbergStarAlgebra A₁) (toQuasiWajsbergStarAlgebra A₂)
      (equivQuasiWajsbergStarEquiv A₁ A₂ e)) x = e x := rfl

@[simp, grind =] theorem QuasiWajsbergStarEquiv.equivQuasiMVStarEquiv_apply
    (e : QuasiWajsbergStarEquiv W₁ W₂) (x : W₁) : (@QuasiMVStarEquiv.toEquiv W₁ W₂
      (toQuasiMVStarAlgebra W₁) (toQuasiMVStarAlgebra W₂) (equivQuasiMVStarEquiv W₁ W₂ e)) x =
      e x := rfl

/-- `equivQuasiMVStarCon` maps `QuasiWajsbergStarAlgebra.muCon` to `QuasiMVStarAlgebra.muCon`. -/
@[simp, grind =] theorem QuasiWajsbergStarCon.equivQuasiMVStarCon_muCon :
    QuasiWajsbergStarCon.equivQuasiMVStarCon W (QuasiWajsbergStarAlgebra.muCon W) =
      @QuasiMVStarAlgebra.muCon W (toQuasiMVStarAlgebra W) :=
  @QuasiMVStarCon.ext W (toQuasiMVStarAlgebra W) _ _ fun x y ↦ by
    change (QuasiWajsbergStarAlgebra.qwsLe x y ∧ QuasiWajsbergStarAlgebra.qwsLe y x) ↔
      @QuasiMVStarAlgebra.qmvLe W (toQuasiMVStarAlgebra W) x y ∧ _
    simp only [QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra_qmvLe_iff]

/-- `equivQuasiMVStarCon` maps `QuasiWajsbergStarAlgebra.tauCon` to `QuasiMVStarAlgebra.tauCon`. -/
@[simp, grind =] theorem QuasiWajsbergStarCon.equivQuasiMVStarCon_tauCon :
    QuasiWajsbergStarCon.equivQuasiMVStarCon W (QuasiWajsbergStarAlgebra.tauCon W) =
      @QuasiMVStarAlgebra.tauCon W (toQuasiMVStarAlgebra W) :=
  @QuasiMVStarCon.ext W (toQuasiMVStarAlgebra W) _ _ fun x y ↦ by
    change (x = y ∨ (QuasiWajsbergStarAlgebra.IsRegular x ∧
      QuasiWajsbergStarAlgebra.IsRegular y)) ↔
      x = y ∨ (@QuasiMVStarAlgebra.IsRegular W (toQuasiMVStarAlgebra W) x ∧ _)
    simp only [QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra_isRegular_iff]
end MorphismAndConSimp

/-- Exact agreement on `Set.Icc (-1 : ℝ) 1`: `toQuasiWajsbergStarAlgebra` of `StandardMVStar`
coincides with `StandardWajsbergStar`'s `QuasiWajsbergStarAlgebra` instance. -/
theorem StandardMVStar.toQuasiWajsbergStarAlgebra_eq :
    toQuasiWajsbergStarAlgebra (Set.Icc (-1 : ℝ) 1) =
      WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra (Set.Icc (-1 : ℝ) 1) := by
  rw [MVStarAlgebra.toQuasiWajsbergStarAlgebra_eq, StandardMVStar.toWajsbergStarAlgebra_eq]

/-- Exact agreement on `Set.Icc (-1 : ℝ) 1`: `toQuasiMVStarAlgebra` of `StandardWajsbergStar`
coincides with `StandardMVStar`'s `QuasiMVStarAlgebra` instance. -/
theorem StandardWajsbergStar.toQuasiMVStarAlgebra_eq :
    toQuasiMVStarAlgebra (Set.Icc (-1 : ℝ) 1) =
      MVStarAlgebra.toQuasiMVStarAlgebra (Set.Icc (-1 : ℝ) 1) := by
  rw [WajsbergStarAlgebra.toQuasiMVStarAlgebra_eq, StandardWajsbergStar.toMVStarAlgebra_eq]

/-- Exact isomorphism between `toQuasiWajsbergStarAlgebra FlatStrongInt` and `FlatStrongWSInt`. -/
def FlatStrongInt.equivFlatStrongWSInt :
    @QuasiWajsbergStarEquiv FlatStrongInt FlatStrongWSInt
      (toQuasiWajsbergStarAlgebra FlatStrongInt) FlatStrongWSInt.instQuasiWajsbergStarAlgebra :=
  @QuasiWajsbergStarEquiv.mk FlatStrongInt FlatStrongWSInt
    (toQuasiWajsbergStarAlgebra FlatStrongInt) FlatStrongWSInt.instQuasiWajsbergStarAlgebra
    (Equiv.refl ℤ) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Exact isomorphism between `toQuasiWajsbergStarAlgebra FlatNonStrongInt` and
`FlatNonStrongWSInt`. -/
def FlatNonStrongInt.equivFlatNonStrongWSInt :
    @QuasiWajsbergStarEquiv FlatNonStrongInt FlatNonStrongWSInt
      (toQuasiWajsbergStarAlgebra FlatNonStrongInt)
      FlatNonStrongWSInt.instQuasiWajsbergStarAlgebra :=
  @QuasiWajsbergStarEquiv.mk FlatNonStrongInt FlatNonStrongWSInt
    (toQuasiWajsbergStarAlgebra FlatNonStrongInt) FlatNonStrongWSInt.instQuasiWajsbergStarAlgebra
    (Equiv.refl ℤ) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

end RoundTripAndMorphisms
