module

public import PaperLib.Algebra.MVStarAlgebra.Basic
public import PaperLib.Algebra.MVStarAlgebra.WajsbergStar

/-!
# Term Equivalence Between MV*-Algebras and Wajsberg* Algebras

This module establishes the exact mutually inverse term equivalence between
Lewin–Sagastume–Mikenberg's MV*-algebras (`MVStarAlgebra`) and Wajsberg* algebras
(`WajsbergStarAlgebra`), together with the induced bijections on homomorphisms (`MVStarHom` ↔
`WajsbergStarHom`) and isomorphisms (`MVStarEquiv` ↔ `WajsbergStarEquiv`), coincidence on the
standard real interval model `Set.Icc (-1 : ℝ) 1`, and complementary transported order and
designation lemmas for arbitrary `WajsbergStarAlgebra` instances.

## Main declarations

- `MVStarAlgebra.toWajsbergStarAlgebra`: forward translation `(B, ⊕, -, 0, 1) ↦ (B, →, ¬, 1)`
  with `x → y := (-x) ⊕ y`, plus `@[simp, grind =]` coordinate formulas for `wsImp`, `wsNeg`,
  `wsOne`, `wsZero`, `posPart`, `negPart`, `wsSup`, `wsLe`, and `IsDesignated`.
- `WajsbergStarAlgebra.toMVStarAlgebra`: backward translation `(M, →, ¬, 1) ↦ (M, ⊕, -, 0, 1)`
  with `x ⊕ y := (¬x) → y` and `0 := 1 → 1`, plus `@[simp, grind =]` coordinate formulas for
  `msAdd`, `msNeg`, `msZero`, `msOne`, `posPart`, `negPart`, `msSup`, and `msLe`.
- `MVStarAlgebra.toMVStarAlgebra_toWajsbergStarAlgebra`,
  `WajsbergStarAlgebra.toWajsbergStarAlgebra_toMVStarAlgebra`,
  `mvStarAlgebraEquivWajsbergStarAlgebra`: mutually inverse round-trip identities and bundled
  instance equivalence `MVStarAlgebra A ≃ WajsbergStarAlgebra A`.
- `MVStarHom.equivWajsbergStarHom`, `WajsbergStarHom.equivMVStarHom`,
  `MVStarEquiv.equivWajsbergStarEquiv`, `WajsbergStarEquiv.equivMVStarEquiv`: canonical
  functorial bijections on homomorphisms and isomorphisms.
- `StandardMVStar.toWajsbergStarAlgebra_eq`, `StandardWajsbergStar.toMVStarAlgebra_eq`: exact
  instance agreement on `Set.Icc (-1 : ℝ) 1`.
- Complementary transported `WajsbergStarAlgebra` lemmas (disjoint from `ChangStarLogic`):
  `posPart_idem`, `negPart_idem`, `isDesignated_iff_negPart_eq_zero`, `wsLe_zero_iff_negPart_eq`,
  `wsImp_mono`, `wsImp_self_posPart`, `wsImp_negPart_self`, `wsImp_self_negPart`,
  `not_isDesignated_wsNeg_one_of_nontrivial`, `wsOne_ne_wsZero_of_nontrivial`.
- Positive and negative `[Nontrivial]` witnesses on `Set.Icc (-1 : ℝ) 1`.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Forward Translation `MVStarAlgebra.toWajsbergStarAlgebra` -/

namespace MVStarAlgebra
section Forward
variable {B : Type*} [MVStarAlgebra B]

/-- Subtracting the positive part recovers the negative part: `(-x⁺) ⊕ x = x⁻`. -/
theorem msAdd_neg_posPart_self (x : B) : msAdd (msNeg (posPart x)) x = negPart x := by
  calc msAdd (msNeg (posPart x)) x
      = msAdd (negPart (msNeg x)) (msAdd (posPart x) (negPart x)) := by
          rw [msNeg_posPart, posPart_add_negPart]
    _ = msAdd (msAdd (negPart (msNeg x)) (posPart x)) (negPart x) :=
          msAdd_assoc_negPart (msNeg x) (posPart x) x
    _ = negPart x := by rw [← msNeg_posPart, msNeg_msAdd_self, msZero_msAdd]

/-- Subtracting the negative part recovers the positive part: `(-x⁻) ⊕ x = x⁺`. -/
theorem msAdd_neg_negPart_self (x : B) : msAdd (msNeg (negPart x)) x = posPart x := by
  calc msAdd (msNeg (negPart x)) x
      = msAdd (posPart (msNeg x)) (msAdd (negPart x) (posPart x)) := by
          rw [msNeg_negPart, msAdd_comm (negPart x), posPart_add_negPart]
    _ = msAdd (msAdd (posPart (msNeg x)) (negPart x)) (posPart x) :=
          msAdd_assoc_posPart (msNeg x) (negPart x) x
    _ = posPart x := by rw [← msNeg_negPart, msNeg_msAdd_self, msZero_msAdd]

private lemma toWS_pos (x : B) : msAdd (msNeg (msAdd (msNeg x) msOne)) msOne = posPart x := by
  rw [msNeg_msAdd, msNeg_msNeg, msAdd_comm x (msNeg msOne), msAdd_comm _ msOne, ← posPart_def]

private lemma toWS_neg (x : B) :
    msAdd (msNeg (msAdd (msNeg x) (msNeg msOne))) (msNeg msOne) = negPart x := by
  rw [msNeg_msAdd, msNeg_msNeg, msNeg_msNeg, msAdd_comm x msOne, msAdd_comm _ (msNeg msOne),
    ← negPart_def]

private lemma toWS_sup_aux (x y : B) :
    msAdd (msNeg (msAdd (msNeg (posPart (msAdd (msNeg (posPart x)) (posPart y))))
      (negPart (msNeg x))))
      (msAdd (msNeg (negPart (msAdd (msNeg (negPart y)) (negPart x)))) (negPart x)) =
      msSup x y := by
  have hL : msNeg (msAdd (msNeg (posPart (msAdd (msNeg (posPart x)) (posPart y))))
      (negPart (msNeg x))) =
      msAdd (posPart x) (posPart (msAdd (msNeg (posPart x)) (posPart y))) := by
    rw [msNeg_msAdd, msNeg_msNeg, msNeg_negPart, msNeg_msNeg, msAdd_comm]
  have hneg : msAdd (msNeg (negPart y)) (negPart x) =
      msNeg (msAdd (msNeg (negPart x)) (negPart y)) := by
    rw [msNeg_msAdd, msNeg_msNeg, msAdd_comm]
  have hR : msAdd (msNeg (negPart (msAdd (msNeg (negPart y)) (negPart x)))) (negPart x) =
      msAdd (negPart x) (posPart (msAdd (msNeg (negPart x)) (negPart y))) := by
    rw [hneg, msNeg_negPart, msNeg_msNeg, msAdd_comm]
  rw [hL, hR, msSup_def]

variable (B) in
/-- Every `MVStarAlgebra B` induces a `WajsbergStarAlgebra B` via `x → y := (-x) ⊕ y`,
`¬x := -x`, and `1 := 1`. -/
@[instance_reducible]
def toWajsbergStarAlgebra : WajsbergStarAlgebra B where
  wsImp x y := msAdd (msNeg x) y
  wsNeg := msNeg
  wsOne := msOne
  wsImp_contrapose x y := by rw [msNeg_msNeg, msAdd_comm]
  wsImp_wsOne_swap x y z := by
    have hneg : msNeg (msAdd (msNeg (msAdd (msNeg x) msOne))
        (msAdd (msNeg (msAdd (msNeg y) msOne)) z)) =
        msNeg (msAdd (msNeg (msAdd (msNeg y) msOne))
          (msAdd (msNeg (msAdd (msNeg x) msOne)) z)) := by
      simp only [msNeg_msAdd, msNeg_msNeg]
      rw [msAdd_comm (msNeg x) msOne, msAdd_comm (msNeg y) msOne,
        msAdd_comm (msAdd msOne (msNeg y)) (msNeg z),
        msAdd_assoc_one (msNeg x) (msNeg z) (msNeg y),
        msAdd_comm (msAdd (msAdd msOne (msNeg x)) (msNeg z)) (msAdd msOne (msNeg y))]
    simpa only [msNeg_msNeg] using congrArg msNeg hneg
  wsImp_wsOne_left x := by rw [msNeg_msAdd, msNeg_msNeg, msAdd_comm msOne (msNeg x), msAdd_one_one]
  wsImp_self_wsImp x y := by rw [msNeg_msAdd_self, msNeg_msZero, msZero_msAdd]
  wsImp_decomp' x y := by
    dsimp only; simp only [toWS_pos, toWS_neg]
    rw [msNeg_msAdd, msNeg_msNeg, msNeg_negPart, msNeg_posPart,
      msAdd_comm (posPart y) (posPart (msNeg x)), ← msAdd_eq_posPart_add_negPart]
  wsNeg_wsImp x y := by rw [msNeg_msAdd, msNeg_msNeg, msAdd_comm]
  wsNeg_wsNeg := msNeg_msNeg
  posPart_wsImp_wsNeg' x y := by
    dsimp only; simp only [toWS_pos, msNeg_msNeg]; exact posPart_neg_add_add x y
  wsSup_comm' x y := by
    dsimp only; simp only [toWS_pos, toWS_neg, toWS_sup_aux]; exact msSup_comm x y
  wsSup_assoc' x y z := by
    dsimp only; simp only [toWS_pos, toWS_neg, toWS_sup_aux]; exact msSup_assoc x y z
  wsImp_wsSup' x y z := by
    dsimp only; simp only [toWS_pos, toWS_neg, toWS_sup_aux]; exact msAdd_msSup (msNeg x) y z

section CoordLemmas
variable (x y : B)
@[simp, grind =] theorem toWajsbergStarAlgebra_wsImp :
    @WajsbergStarAlgebra.wsImp B (toWajsbergStarAlgebra B) x y = msAdd (msNeg x) y := rfl

@[simp, grind =] theorem toWajsbergStarAlgebra_wsNeg :
    @WajsbergStarAlgebra.wsNeg B (toWajsbergStarAlgebra B) x = msNeg x := rfl

@[simp, grind =] theorem toWajsbergStarAlgebra_wsOne :
    @WajsbergStarAlgebra.wsOne B (toWajsbergStarAlgebra B) = msOne := rfl

@[simp, grind =] theorem toWajsbergStarAlgebra_wsZero :
    @WajsbergStarAlgebra.wsZero B (toWajsbergStarAlgebra B) = msZero := by
  let _ := toWajsbergStarAlgebra B
  rw [WajsbergStarAlgebra.wsZero_def, toWajsbergStarAlgebra_wsImp, toWajsbergStarAlgebra_wsOne,
    msNeg_msAdd_self]

@[simp, grind =] theorem toWajsbergStarAlgebra_posPart :
    @WajsbergStarAlgebra.posPart B (toWajsbergStarAlgebra B) x = posPart x := by
  let _ := toWajsbergStarAlgebra B; rw [WajsbergStarAlgebra.posPart_def]; exact toWS_pos x

@[simp, grind =] theorem toWajsbergStarAlgebra_negPart :
    @WajsbergStarAlgebra.negPart B (toWajsbergStarAlgebra B) x = negPart x := by
  let _ := toWajsbergStarAlgebra B; rw [WajsbergStarAlgebra.negPart_def]; exact toWS_neg x

@[simp, grind =] theorem toWajsbergStarAlgebra_wsSup :
    @WajsbergStarAlgebra.wsSup B (toWajsbergStarAlgebra B) x y = msSup x y := by
  let _ := toWajsbergStarAlgebra B; rw [WajsbergStarAlgebra.wsSup_def]
  simp only [toWajsbergStarAlgebra_posPart, toWajsbergStarAlgebra_negPart,
    toWajsbergStarAlgebra_wsImp, toWajsbergStarAlgebra_wsNeg]
  exact toWS_sup_aux x y

@[simp, grind =] theorem toWajsbergStarAlgebra_wsLe_iff :
    @WajsbergStarAlgebra.wsLe B (toWajsbergStarAlgebra B) x y ↔ msLe x y := by
  let _ := toWajsbergStarAlgebra B
  rw [WajsbergStarAlgebra.wsLe_def, msLe_def, toWajsbergStarAlgebra_wsSup]

theorem toWajsbergStarAlgebra_wsLe :
    @WajsbergStarAlgebra.wsLe B (toWajsbergStarAlgebra B) = msLe :=
  funext fun x ↦ funext fun y ↦ propext (toWajsbergStarAlgebra_wsLe_iff x y)

@[simp, grind =] theorem toWajsbergStarAlgebra_isDesignated_iff :
    @WajsbergStarAlgebra.IsDesignated B (toWajsbergStarAlgebra B) x ↔ msLe msZero x := by
  let _ := toWajsbergStarAlgebra B
  rw [WajsbergStarAlgebra.isDesignated_iff, zero_msLe_iff_posPart_eq]
  simp only [toWajsbergStarAlgebra_posPart]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ posPart_idem c, fun h ↦ ⟨x, h.symm⟩⟩
end CoordLemmas
end Forward
end MVStarAlgebra

/-! ### Section 2: Backward Translation `WajsbergStarAlgebra.toMVStarAlgebra` -/

namespace WajsbergStarAlgebra
section Backward
variable {M : Type*} [WajsbergStarAlgebra M]

private lemma toMS_pos (x : M) : wsImp (wsNeg wsOne) (wsImp wsOne x) = posPart x := by
  rw [wsImp_contrapose (wsNeg wsOne) (wsImp wsOne x), wsNeg_wsImp, wsNeg_wsNeg, ← posPart_def]

private lemma toMS_neg (x : M) : wsImp wsOne (wsImp (wsNeg wsOne) x) = negPart x := by
  rw [wsImp_contrapose wsOne (wsImp (wsNeg wsOne) x), wsNeg_wsImp, ← negPart_def]

private lemma toMS_neg_add (x y : M) : wsNeg (wsImp (wsNeg x) y) = wsImp x (wsNeg y) := by
  rw [wsNeg_wsImp, wsImp_contrapose y (wsNeg x), wsNeg_wsNeg]

private lemma toMS_sup_aux (x y : M) :
    wsImp (wsNeg (wsImp (wsNeg (posPart x)) (posPart (wsImp (posPart x) (posPart y)))))
      (wsImp (wsNeg (negPart x)) (posPart (wsImp (negPart x) (negPart y)))) = wsSup x y := by
  have hL : wsNeg (wsImp (wsNeg (posPart x)) (posPart (wsImp (posPart x) (posPart y)))) =
      wsImp (posPart (wsImp (posPart x) (posPart y))) (negPart (wsNeg x)) := by
    rw [wsNeg_wsImp, ← wsNeg_posPart]
  have hR : wsImp (wsNeg (negPart x)) (posPart (wsImp (negPart x) (negPart y))) =
      wsImp (negPart (wsImp (negPart y) (negPart x))) (negPart x) := by
    rw [wsNeg_wsImp_comm, ← wsNeg_wsImp (negPart y) (negPart x), ← wsNeg_negPart, wsNeg_wsNeg]
  rw [hL, hR, wsSup_def]

variable (M) in
/-- Every `WajsbergStarAlgebra M` induces an `MVStarAlgebra M` via `x ⊕ y := (¬x) → y`,
`-x := ¬x`, `0 := 1 → 1`, and `1 := 1`. -/
@[instance_reducible]
def toMVStarAlgebra : MVStarAlgebra M where
  msAdd x y := wsImp (wsNeg x) y
  msNeg := wsNeg
  msZero := wsZero
  msOne := wsOne
  msAdd_comm := wsNeg_wsImp_comm
  msAdd_assoc_one x y z := by
    let u := wsImp (wsNeg wsOne) x; let v := wsImp (wsNeg wsOne) z
    have hu : u = wsImp (wsNeg x) wsOne := by
      dsimp only [u]; rw [wsImp_contrapose (wsNeg wsOne) x, wsNeg_wsNeg]
    have hv : v = wsImp (wsNeg z) wsOne := by
      dsimp only [v]; rw [wsImp_contrapose (wsNeg wsOne) z, wsNeg_wsNeg]
    have hswap := wsImp_wsOne_swap (wsNeg x) (wsNeg z) (wsNeg y)
    rw [← hu, ← hv] at hswap
    have h1 : wsImp u (wsImp v (wsNeg y)) = wsNeg (wsImp (wsNeg u) (wsImp (wsNeg y) v)) := by
      rw [← toMS_neg_add v y, wsNeg_wsImp_comm v y, ← toMS_neg_add u (wsImp (wsNeg y) v)]
    have h2 : wsImp v (wsImp u (wsNeg y)) = wsNeg (wsImp (wsNeg (wsImp (wsNeg u) y)) v) := by
      rw [← toMS_neg_add u y, ← toMS_neg_add v (wsImp (wsNeg u) y), wsNeg_wsImp_comm]
    rw [h1, h2] at hswap; simpa only [wsNeg_wsNeg] using congrArg wsNeg hswap
  msAdd_neg_self x := wsImp_self (wsNeg x)
  msAdd_one_one x := by rw [wsNeg_wsImp, wsImp_wsOne_left]
  msAdd_zero x := by rw [wsImp_wsZero, wsNeg_wsNeg]
  msNeg_msAdd x y := by rw [toMS_neg_add, wsNeg_wsNeg]
  msNeg_msNeg := wsNeg_wsNeg
  msAdd_eq_pos_neg x y := by
    dsimp only; simp only [wsNeg_wsNeg, toMS_pos, toMS_neg]
    calc wsImp (wsNeg x) y
        = wsImp (wsImp (posPart y) (negPart (wsNeg x)))
            (wsImp (posPart (wsNeg x)) (negPart y)) := wsImp_decomp (wsNeg x) y
      _ = wsImp (wsNeg (wsImp (wsNeg (posPart x)) (posPart y)))
            (wsImp (wsNeg (negPart x)) (negPart y)) := by
          rw [← wsNeg_posPart, ← wsNeg_wsImp (wsNeg (posPart x)) (posPart y), ← wsNeg_negPart]
  pos_neg_add_add x y := by
    dsimp only; simp only [wsNeg_wsNeg, toMS_pos]; exact posPart_wsImp_wsNeg x y
  msSup_comm' x y := by
    dsimp only; simp only [wsNeg_wsNeg, toMS_pos, toMS_neg, toMS_sup_aux]; exact wsSup_comm x y
  msSup_assoc' x y z := by
    dsimp only; simp only [wsNeg_wsNeg, toMS_pos, toMS_neg, toMS_sup_aux]; exact wsSup_assoc x y z
  msAdd_msSup' x y z := by
    dsimp only; simp only [wsNeg_wsNeg, toMS_pos, toMS_neg, toMS_sup_aux]
    exact wsImp_wsSup (wsNeg x) y z

section CoordLemmas
variable (x y : M)
@[simp, grind =] theorem toMVStarAlgebra_msAdd :
    @MVStarAlgebra.msAdd M (toMVStarAlgebra M) x y = wsImp (wsNeg x) y := rfl

@[simp, grind =] theorem toMVStarAlgebra_msNeg :
    @MVStarAlgebra.msNeg M (toMVStarAlgebra M) x = wsNeg x := rfl

@[simp, grind =] theorem toMVStarAlgebra_msZero :
    @MVStarAlgebra.msZero M (toMVStarAlgebra M) = wsZero := rfl

@[simp, grind =] theorem toMVStarAlgebra_msOne :
    @MVStarAlgebra.msOne M (toMVStarAlgebra M) = wsOne := rfl

@[simp, grind =] theorem toMVStarAlgebra_posPart :
    @MVStarAlgebra.posPart M (toMVStarAlgebra M) x = posPart x := by
  let _ := toMVStarAlgebra M
  rw [MVStarAlgebra.posPart_def, toMVStarAlgebra_msAdd, toMVStarAlgebra_msAdd,
    toMVStarAlgebra_msNeg, toMVStarAlgebra_msOne, wsNeg_wsNeg]
  exact toMS_pos x

@[simp, grind =] theorem toMVStarAlgebra_negPart :
    @MVStarAlgebra.negPart M (toMVStarAlgebra M) x = negPart x := by
  let _ := toMVStarAlgebra M
  rw [MVStarAlgebra.negPart_def, toMVStarAlgebra_msAdd, toMVStarAlgebra_msAdd,
    toMVStarAlgebra_msNeg, toMVStarAlgebra_msOne, wsNeg_wsNeg]
  exact toMS_neg x

@[simp, grind =] theorem toMVStarAlgebra_msSup :
    @MVStarAlgebra.msSup M (toMVStarAlgebra M) x y = wsSup x y := by
  let _ := toMVStarAlgebra M; rw [MVStarAlgebra.msSup_def]
  simp only [toMVStarAlgebra_posPart, toMVStarAlgebra_negPart, toMVStarAlgebra_msAdd,
    toMVStarAlgebra_msNeg, wsNeg_wsNeg]
  exact toMS_sup_aux x y

@[simp, grind =] theorem toMVStarAlgebra_msLe_iff :
    @MVStarAlgebra.msLe M (toMVStarAlgebra M) x y ↔ wsLe x y := by
  let _ := toMVStarAlgebra M; rw [MVStarAlgebra.msLe_def, wsLe_def, toMVStarAlgebra_msSup]

theorem toMVStarAlgebra_msLe : @MVStarAlgebra.msLe M (toMVStarAlgebra M) = wsLe :=
  funext fun x ↦ funext fun y ↦ propext (toMVStarAlgebra_msLe_iff x y)
end CoordLemmas
end Backward
end WajsbergStarAlgebra

/-! ### Section 3: Mutually Inverse Term Equivalence, Morphisms, and Standard Real Agreement -/

section RoundTrip
open MVStarAlgebra (toWajsbergStarAlgebra)
open WajsbergStarAlgebra (toMVStarAlgebra)

/-- Round-trip identity: passing from `MVStarAlgebra B` to `WajsbergStarAlgebra B` and back
recovers the original `MVStarAlgebra` instance. -/
@[simp, grind =]
theorem MVStarAlgebra.toMVStarAlgebra_toWajsbergStarAlgebra (B : Type*) [inst : MVStarAlgebra B] :
    @toMVStarAlgebra B (toWajsbergStarAlgebra B) = inst :=
  MVStarAlgebra.ext_inst (fun x y ↦ congrArg (msAdd · y) (msNeg_msNeg x)) (fun _ ↦ rfl)
    toWajsbergStarAlgebra_wsZero rfl

/-- Round-trip identity: passing from `WajsbergStarAlgebra M` to `MVStarAlgebra M` and back
recovers the original `WajsbergStarAlgebra` instance. -/
@[simp, grind =]
theorem WajsbergStarAlgebra.toWajsbergStarAlgebra_toMVStarAlgebra (M : Type*)
    [inst : WajsbergStarAlgebra M] :
    @toWajsbergStarAlgebra M (toMVStarAlgebra M) = inst :=
  WajsbergStarAlgebra.ext_inst (fun x y ↦ congrArg (wsImp · y) (wsNeg_wsNeg x)) (fun _ ↦ rfl) rfl

/-- Canonical equivalence of typeclass structures `MVStarAlgebra A ≃ WajsbergStarAlgebra A`
witnessing the term equivalence of the varieties `𝕄𝕍*` and `𝕎*`. -/
def mvStarAlgebraEquivWajsbergStarAlgebra (A : Type*) :
    MVStarAlgebra A ≃ WajsbergStarAlgebra A where
  toFun inst := @toWajsbergStarAlgebra A inst
  invFun inst := @toMVStarAlgebra A inst
  left_inv inst := @MVStarAlgebra.toMVStarAlgebra_toWajsbergStarAlgebra A inst
  right_inv inst := @WajsbergStarAlgebra.toWajsbergStarAlgebra_toMVStarAlgebra A inst

@[simp, grind =] theorem mvStarAlgebraEquivWajsbergStarAlgebra_apply {A : Type*}
    (inst : MVStarAlgebra A) :
    mvStarAlgebraEquivWajsbergStarAlgebra A inst = @toWajsbergStarAlgebra A inst := rfl

@[simp, grind =] theorem mvStarAlgebraEquivWajsbergStarAlgebra_symm_apply {A : Type*}
    (inst : WajsbergStarAlgebra A) :
    (mvStarAlgebraEquivWajsbergStarAlgebra A).symm inst = @toMVStarAlgebra A inst := rfl
end RoundTrip

section MorphismBijections
open MVStarAlgebra (toWajsbergStarAlgebra msAdd msNeg msOne msNeg_msAdd_self msNeg_msNeg)
open WajsbergStarAlgebra (toMVStarAlgebra wsImp wsNeg wsNeg_wsNeg)

/-- Canonical bijection between `MVStarHom B₁ B₂` and `WajsbergStarHom B₁ B₂` under
`MVStarAlgebra.toWajsbergStarAlgebra`. -/
def MVStarHom.equivWajsbergStarHom (B₁ B₂ : Type*) [MVStarAlgebra B₁] [MVStarAlgebra B₂] :
    MVStarHom B₁ B₂ ≃
      @WajsbergStarHom B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂) :=
  let w₁ := toWajsbergStarAlgebra B₁; let w₂ := toWajsbergStarAlgebra B₂
  { toFun f := @WajsbergStarHom.mk B₁ B₂ w₁ w₂ f
      (fun x y ↦ by
        change f (msAdd (msNeg x) y) = msAdd (msNeg (f x)) (f y); rw [f.map_msAdd, f.map_msNeg])
      f.map_msNeg f.map_msOne
    invFun g :=
      { toFun := g.toFun
        map_msZero' := by
          have h1 : g.toFun msOne = msOne := g.map_wsOne'
          have h0 := g.map_wsImp' msOne msOne
          change g.toFun (msAdd (msNeg msOne) msOne) =
            msAdd (msNeg (g.toFun msOne)) (g.toFun msOne) at h0
          rwa [msNeg_msAdd_self, h1, msNeg_msAdd_self] at h0
        map_msOne' := g.map_wsOne', map_msNeg' := g.map_wsNeg'
        map_msAdd' := fun x y ↦ by
          have hi := g.map_wsImp' (msNeg x) y
          have hn : g.toFun (msNeg x) = msNeg (g.toFun x) := g.map_wsNeg' x
          change g.toFun (msAdd (msNeg (msNeg x)) y) =
            msAdd (msNeg (g.toFun (msNeg x))) (g.toFun y) at hi
          rwa [msNeg_msNeg, hn, msNeg_msNeg] at hi }
    left_inv _ := MVStarHom.ext fun _ ↦ rfl
    right_inv _ := @WajsbergStarHom.ext B₁ B₂ w₁ w₂ _ _ fun _ ↦ rfl }

section MVHomSimp
variable {B₁ B₂ B₃ : Type*} [MVStarAlgebra B₁] [MVStarAlgebra B₂] [MVStarAlgebra B₃]
@[simp, grind =] theorem MVStarHom.toFun_equivWajsbergStarHom_apply (f : MVStarHom B₁ B₂)
    (x : B₁) : (@WajsbergStarHom.toFun B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂)
      (MVStarHom.equivWajsbergStarHom B₁ B₂ f)) x = f x := rfl

@[simp, grind =] theorem MVStarHom.equivWajsbergStarHom_symm_apply
    (g : @WajsbergStarHom B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂)) (x : B₁) :
    (MVStarHom.equivWajsbergStarHom B₁ B₂).symm g x =
      @WajsbergStarHom.toFun B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂) g x := rfl

@[simp] theorem MVStarHom.equivWajsbergStarHom_id :
    MVStarHom.equivWajsbergStarHom B₁ B₁ (MVStarHom.id B₁) =
      @WajsbergStarHom.id B₁ (toWajsbergStarAlgebra B₁) :=
  @WajsbergStarHom.ext B₁ B₁ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₁) _ _ fun _ ↦ rfl

@[simp] theorem MVStarHom.equivWajsbergStarHom_comp (g : MVStarHom B₂ B₃) (f : MVStarHom B₁ B₂) :
    MVStarHom.equivWajsbergStarHom B₁ B₃ (g.comp f) =
      @WajsbergStarHom.comp B₁ B₂ B₃ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂)
        (toWajsbergStarAlgebra B₃) (MVStarHom.equivWajsbergStarHom B₂ B₃ g)
        (MVStarHom.equivWajsbergStarHom B₁ B₂ f) :=
  @WajsbergStarHom.ext B₁ B₃ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₃) _ _ fun _ ↦ rfl
end MVHomSimp

/-- Canonical bijection between `WajsbergStarHom M₁ M₂` and `MVStarHom M₁ M₂` under
`WajsbergStarAlgebra.toMVStarAlgebra`. -/
def WajsbergStarHom.equivMVStarHom (M₁ M₂ : Type*) [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] :
    WajsbergStarHom M₁ M₂ ≃ @MVStarHom M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂) :=
  let m₁ := toMVStarAlgebra M₁; let m₂ := toMVStarAlgebra M₂
  { toFun f := @MVStarHom.mk M₁ M₂ m₁ m₂ f f.map_wsZero f.map_wsOne f.map_wsNeg
      (fun x y ↦ by
        change f (wsImp (wsNeg x) y) = wsImp (wsNeg (f x)) (f y); rw [f.map_wsImp, f.map_wsNeg])
    invFun g :=
      { toFun := g.toFun
        map_wsImp' := fun x y ↦ by
          have ha := g.map_msAdd' (wsNeg x) y
          have hn : g.toFun (wsNeg x) = wsNeg (g.toFun x) := g.map_msNeg' x
          change g.toFun (wsImp (wsNeg (wsNeg x)) y) =
            wsImp (wsNeg (g.toFun (wsNeg x))) (g.toFun y) at ha
          rwa [wsNeg_wsNeg, hn, wsNeg_wsNeg] at ha
        map_wsNeg' := g.map_msNeg', map_wsOne' := g.map_msOne' }
    left_inv _ := WajsbergStarHom.ext fun _ ↦ rfl
    right_inv _ := @MVStarHom.ext M₁ M₂ m₁ m₂ _ _ fun _ ↦ rfl }

section WSHomSimp
variable {M₁ M₂ M₃ : Type*} [WajsbergStarAlgebra M₁] [WajsbergStarAlgebra M₂]
  [WajsbergStarAlgebra M₃]
@[simp, grind =] theorem WajsbergStarHom.equivMVStarHom_apply (f : WajsbergStarHom M₁ M₂)
    (x : M₁) :
    @DFunLike.coe _ _ _ (@MVStarHom.instFunLike M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂))
      (WajsbergStarHom.equivMVStarHom M₁ M₂ f) x = f x := rfl

@[simp, grind =] theorem WajsbergStarHom.equivMVStarHom_symm_apply
    (g : @MVStarHom M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂)) (x : M₁) :
    (WajsbergStarHom.equivMVStarHom M₁ M₂).symm g x =
      @DFunLike.coe _ _ _
        (@MVStarHom.instFunLike M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂)) g x := rfl

@[simp] theorem WajsbergStarHom.equivMVStarHom_id :
    WajsbergStarHom.equivMVStarHom M₁ M₁ (WajsbergStarHom.id M₁) =
      @MVStarHom.id M₁ (toMVStarAlgebra M₁) :=
  @MVStarHom.ext M₁ M₁ (toMVStarAlgebra M₁) (toMVStarAlgebra M₁) _ _ fun _ ↦ rfl

@[simp] theorem WajsbergStarHom.equivMVStarHom_comp (g : WajsbergStarHom M₂ M₃)
    (f : WajsbergStarHom M₁ M₂) :
    WajsbergStarHom.equivMVStarHom M₁ M₃ (g.comp f) =
      @MVStarHom.comp M₁ M₂ M₃ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂) (toMVStarAlgebra M₃)
        (WajsbergStarHom.equivMVStarHom M₂ M₃ g) (WajsbergStarHom.equivMVStarHom M₁ M₂ f) :=
  @MVStarHom.ext M₁ M₃ (toMVStarAlgebra M₁) (toMVStarAlgebra M₃) _ _ fun _ ↦ rfl
end WSHomSimp

/-- Canonical bijection between `MVStarEquiv B₁ B₂` and `WajsbergStarEquiv B₁ B₂` under
`MVStarAlgebra.toWajsbergStarAlgebra`. -/
def MVStarEquiv.equivWajsbergStarEquiv (B₁ B₂ : Type*) [MVStarAlgebra B₁] [MVStarAlgebra B₂] :
    MVStarEquiv B₁ B₂ ≃
      @WajsbergStarEquiv B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂) :=
  let w₁ := toWajsbergStarAlgebra B₁; let w₂ := toWajsbergStarAlgebra B₂
  { toFun e :=
      let h := MVStarHom.equivWajsbergStarHom B₁ B₂ e.toMVStarHom
      @WajsbergStarEquiv.mk B₁ B₂ w₁ w₂ e.toEquiv h.map_wsImp' h.map_wsNeg' h.map_wsOne'
    invFun e :=
      let h := (MVStarHom.equivWajsbergStarHom B₁ B₂).symm
        (@WajsbergStarEquiv.toWajsbergStarHom B₁ B₂ w₁ w₂ e)
      ⟨e.toEquiv, h.map_msZero', h.map_msOne', h.map_msNeg', h.map_msAdd'⟩
    left_inv _ := MVStarEquiv.ext fun _ ↦ rfl
    right_inv _ := @WajsbergStarEquiv.ext B₁ B₂ w₁ w₂ _ _ fun _ ↦ rfl }

section MVEquivSimp
variable {B₁ B₂ B₃ : Type*} [MVStarAlgebra B₁] [MVStarAlgebra B₂] [MVStarAlgebra B₃]
@[simp, grind =] theorem MVStarEquiv.equivWajsbergStarEquiv_apply (e : MVStarEquiv B₁ B₂)
    (x : B₁) :
    (@WajsbergStarEquiv.toEquiv B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂)
      (MVStarEquiv.equivWajsbergStarEquiv B₁ B₂ e)) x = e x := rfl

@[simp, grind =] theorem MVStarEquiv.equivWajsbergStarEquiv_symm_apply
    (e : @WajsbergStarEquiv B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂)) (x : B₁) :
    (MVStarEquiv.equivWajsbergStarEquiv B₁ B₂).symm e x =
      @WajsbergStarEquiv.toEquiv B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂) e x :=
  rfl

@[simp] theorem MVStarEquiv.equivWajsbergStarEquiv_refl :
    MVStarEquiv.equivWajsbergStarEquiv B₁ B₁ (MVStarEquiv.refl B₁) =
      @WajsbergStarEquiv.refl B₁ (toWajsbergStarAlgebra B₁) :=
  @WajsbergStarEquiv.ext B₁ B₁ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₁) _ _ fun _ ↦ rfl

@[simp] theorem MVStarEquiv.equivWajsbergStarEquiv_symm (e : MVStarEquiv B₁ B₂) :
    MVStarEquiv.equivWajsbergStarEquiv B₂ B₁ e.symm =
      @WajsbergStarEquiv.symm B₁ B₂ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂)
        (MVStarEquiv.equivWajsbergStarEquiv B₁ B₂ e) :=
  @WajsbergStarEquiv.ext B₂ B₁ (toWajsbergStarAlgebra B₂) (toWajsbergStarAlgebra B₁) _ _ fun _ ↦ rfl

@[simp] theorem MVStarEquiv.equivWajsbergStarEquiv_trans (e₁ : MVStarEquiv B₁ B₂)
    (e₂ : MVStarEquiv B₂ B₃) :
    MVStarEquiv.equivWajsbergStarEquiv B₁ B₃ (e₁.trans e₂) =
      @WajsbergStarEquiv.trans B₁ B₂ B₃ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₂)
        (toWajsbergStarAlgebra B₃) (MVStarEquiv.equivWajsbergStarEquiv B₁ B₂ e₁)
        (MVStarEquiv.equivWajsbergStarEquiv B₂ B₃ e₂) :=
  @WajsbergStarEquiv.ext B₁ B₃ (toWajsbergStarAlgebra B₁) (toWajsbergStarAlgebra B₃) _ _ fun _ ↦ rfl
end MVEquivSimp

/-- Canonical bijection between `WajsbergStarEquiv M₁ M₂` and `MVStarEquiv M₁ M₂` under
`WajsbergStarAlgebra.toMVStarAlgebra`. -/
def WajsbergStarEquiv.equivMVStarEquiv (M₁ M₂ : Type*) [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] :
    WajsbergStarEquiv M₁ M₂ ≃ @MVStarEquiv M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂) :=
  let m₁ := toMVStarAlgebra M₁; let m₂ := toMVStarAlgebra M₂
  { toFun e :=
      let h := WajsbergStarHom.equivMVStarHom M₁ M₂ e.toWajsbergStarHom
      @MVStarEquiv.mk M₁ M₂ m₁ m₂ e.toEquiv h.map_msZero' h.map_msOne' h.map_msNeg' h.map_msAdd'
    invFun e :=
      let h := (WajsbergStarHom.equivMVStarHom M₁ M₂).symm
        (@MVStarEquiv.toMVStarHom M₁ M₂ m₁ m₂ e)
      ⟨e.toEquiv, h.map_wsImp', h.map_wsNeg', h.map_wsOne'⟩
    left_inv _ := WajsbergStarEquiv.ext fun _ ↦ rfl
    right_inv _ := @MVStarEquiv.ext M₁ M₂ m₁ m₂ _ _ fun _ ↦ rfl }

section WSEquivSimp
variable {M₁ M₂ : Type*} [WajsbergStarAlgebra M₁] [WajsbergStarAlgebra M₂]
@[simp, grind =] theorem WajsbergStarEquiv.equivMVStarEquiv_apply (e : WajsbergStarEquiv M₁ M₂)
    (x : M₁) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _
      (@MVStarEquiv.instEquivLike M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂)))
      (WajsbergStarEquiv.equivMVStarEquiv M₁ M₂ e) x = e x := rfl

@[simp, grind =] theorem WajsbergStarEquiv.equivMVStarEquiv_symm_apply
    (e : @MVStarEquiv M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂)) (x : M₁) :
    (WajsbergStarEquiv.equivMVStarEquiv M₁ M₂).symm e x =
      @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _
        (@MVStarEquiv.instEquivLike M₁ M₂ (toMVStarAlgebra M₁) (toMVStarAlgebra M₂))) e x := rfl
end WSEquivSimp
end MorphismBijections

section StandardRealAgreement

/-- On `Set.Icc (-1 : ℝ) 1`, translating `StandardMVStar` yields `StandardWajsbergStar`. -/
theorem StandardMVStar.toWajsbergStarAlgebra_eq :
    MVStarAlgebra.toWajsbergStarAlgebra (Set.Icc (-1 : ℝ) 1) =
      StandardWajsbergStar.instWajsbergStarAlgebra := by
  refine WajsbergStarAlgebra.ext_inst (fun x y ↦ Subtype.ext ?_) (fun _ ↦ Subtype.ext rfl)
    (Subtype.ext rfl)
  change max (-1 : ℝ) (min 1 (-(x : ℝ) + y)) = max (-1 : ℝ) (min 1 ((y : ℝ) - x))
  rw [sub_eq_neg_add]

/-- On `Set.Icc (-1 : ℝ) 1`, translating `StandardWajsbergStar` recovers `StandardMVStar`. -/
theorem StandardWajsbergStar.toMVStarAlgebra_eq :
    @WajsbergStarAlgebra.toMVStarAlgebra (Set.Icc (-1 : ℝ) 1)
        StandardWajsbergStar.instWajsbergStarAlgebra =
      MVStarAlgebra.instMVStarAlgebraSymmIcc (1 : ℝ) := by
  rw [← StandardMVStar.toWajsbergStarAlgebra_eq,
    MVStarAlgebra.toMVStarAlgebra_toWajsbergStarAlgebra]

end StandardRealAgreement

/-! ### Section 4: Complementary Transported `WajsbergStarAlgebra` Lemmas -/

namespace WajsbergStarAlgebra
section TransportedCalculus
variable {M : Type*} [WajsbergStarAlgebra M]

/-- Positive part is idempotent: `(x⁺)⁺ = x⁺`. -/
theorem posPart_idem (x : M) : posPart (posPart x) = posPart x := by
  let _ := toMVStarAlgebra M
  simpa only [toMVStarAlgebra_posPart] using MVStarAlgebra.posPart_idem x

/-- Negative part is idempotent: `(x⁻)⁻ = x⁻`. -/
theorem negPart_idem (x : M) : negPart (negPart x) = negPart x := by
  let _ := toMVStarAlgebra M
  simpa only [toMVStarAlgebra_negPart] using MVStarAlgebra.negPart_idem x

private lemma isDesignated_iff_posPart_eq_aux {x : M} : IsDesignated x ↔ posPart x = x :=
  ⟨fun ⟨c, hc⟩ ↦ hc ▸ posPart_idem c, fun h ↦ ⟨x, h.symm⟩⟩

private lemma isDesignated_iff_wsLe_zero_aux {x : M} : IsDesignated x ↔ wsLe wsZero x := by
  let _ := toMVStarAlgebra M
  rw [isDesignated_iff_posPart_eq_aux, ← toMVStarAlgebra_msLe_iff, ← toMVStarAlgebra_msZero,
    MVStarAlgebra.zero_msLe_iff_posPart_eq, toMVStarAlgebra_posPart]

/-- Designation characterized by vanishing negative part: `IsDesignated x ↔ x⁻ = 0`. -/
theorem isDesignated_iff_negPart_eq_zero {x : M} : IsDesignated x ↔ negPart x = wsZero := by
  let _ := toMVStarAlgebra M
  rw [isDesignated_iff_wsLe_zero_aux, ← toMVStarAlgebra_msLe_iff, ← toMVStarAlgebra_msZero,
    MVStarAlgebra.zero_msLe_iff_negPart_eq_zero, toMVStarAlgebra_negPart, toMVStarAlgebra_msZero]

/-- Non-positivity characterized as a fixed point of `negPart`: `x ≤ 0 ↔ x⁻ = x`. -/
theorem wsLe_zero_iff_negPart_eq {x : M} : wsLe x wsZero ↔ negPart x = x := by
  let _ := toMVStarAlgebra M
  rw [← toMVStarAlgebra_msLe_iff, ← toMVStarAlgebra_msZero, MVStarAlgebra.msLe_zero_iff_negPart_eq,
    toMVStarAlgebra_negPart]

/-- Antitonicity in the first argument and monotonicity in the second argument of `wsImp`. -/
theorem wsImp_mono {w x y z : M} (hxw : wsLe x w) (hyz : wsLe y z) :
    wsLe (wsImp w y) (wsImp x z) := by
  let _ := toMVStarAlgebra M
  have h1 : @MVStarAlgebra.msLe M (toMVStarAlgebra M) (wsNeg w) (wsNeg x) := by
    change @MVStarAlgebra.msLe M (toMVStarAlgebra M)
      (@MVStarAlgebra.msNeg M (toMVStarAlgebra M) w) (@MVStarAlgebra.msNeg M (toMVStarAlgebra M) x)
    rw [MVStarAlgebra.msNeg_msLe_msNeg_iff]; exact (toMVStarAlgebra_msLe_iff x w).mpr hxw
  have h2 : @MVStarAlgebra.msLe M (toMVStarAlgebra M) y z := (toMVStarAlgebra_msLe_iff y z).mpr hyz
  simpa only [toMVStarAlgebra_msLe_iff, toMVStarAlgebra_msAdd, wsNeg_wsNeg] using
    MVStarAlgebra.msAdd_mono h1 h2

private lemma wsImp_posPart_self_aux (x : M) : wsImp (posPart x) x = negPart x := by
  let _ := toMVStarAlgebra M
  simpa only [toMVStarAlgebra_msAdd, toMVStarAlgebra_msNeg, toMVStarAlgebra_posPart,
    toMVStarAlgebra_negPart, wsNeg_wsNeg] using MVStarAlgebra.msAdd_neg_posPart_self (B := M) x

/-- Implication from self to positive part yields `(¬x)⁺`: `x → x⁺ = (¬x)⁺`. -/
@[simp, grind =] theorem wsImp_self_posPart (x : M) :
    wsImp x (posPart x) = posPart (wsNeg x) := by
  rw [← wsNeg_wsImp (posPart x) x, wsImp_posPart_self_aux, wsNeg_negPart]

/-- Implication from negative part to self yields positive part: `x⁻ → x = x⁺`. -/
@[simp, grind =] theorem wsImp_negPart_self (x : M) : wsImp (negPart x) x = posPart x := by
  let _ := toMVStarAlgebra M
  simpa only [toMVStarAlgebra_msAdd, toMVStarAlgebra_msNeg, toMVStarAlgebra_posPart,
    toMVStarAlgebra_negPart, wsNeg_wsNeg] using MVStarAlgebra.msAdd_neg_negPart_self (B := M) x

/-- Implication from self to negative part yields `(¬x)⁻`: `x → x⁻ = (¬x)⁻`. -/
@[simp, grind =] theorem wsImp_self_negPart (x : M) :
    wsImp x (negPart x) = negPart (wsNeg x) := by
  rw [← wsNeg_wsImp (negPart x) x, wsImp_negPart_self, wsNeg_posPart]

/-- In any nontrivial Wajsberg* algebra, the bottom element `¬1` is not designated. -/
theorem not_isDesignated_wsNeg_one_of_nontrivial [Nontrivial M] :
    ¬ IsDesignated (wsNeg (wsOne : M)) := by
  intro h
  have h0 : wsNeg (wsOne : M) = wsZero :=
    (isDesignated_iff_posPart_eq_aux.mp h).symm.trans posPart_neg_one
  have h1 : (wsOne : M) = wsZero := by
    have := congrArg wsNeg h0; rwa [wsNeg_wsNeg, wsNeg_wsZero] at this
  let _ := toMVStarAlgebra M
  have htop (z : M) : wsLe z wsOne :=
    (toMVStarAlgebra_msLe_iff z wsOne).mp (MVStarAlgebra.msLe_one z)
  have hbot (z : M) : wsLe (wsNeg wsOne) z :=
    (toMVStarAlgebra_msLe_iff (wsNeg wsOne) z).mp (MVStarAlgebra.neg_one_msLe z)
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  have hall (z : M) : z = wsZero := wsLe_antisymm (h1 ▸ htop z) (h0 ▸ hbot z)
  exact hab ((hall a).trans (hall b).symm)

/-- In any nontrivial Wajsberg* algebra, `1 ≠ 0`. -/
theorem wsOne_ne_wsZero_of_nontrivial [Nontrivial M] : (wsOne : M) ≠ wsZero := fun h ↦
  not_isDesignated_wsNeg_one_of_nontrivial (M := M) <| by
    rw [h, wsNeg_wsZero]; exact isDesignated_zero

end TransportedCalculus
end WajsbergStarAlgebra

/-! ### Section 5: Positive and Negative `[Nontrivial]` Witnesses on `Set.Icc (-1 : ℝ) 1` -/

section Witnesses

/-- Negative witness on `Set.Icc (-1 : ℝ) 1`: `1 → 0` is not designated. -/
theorem StandardWajsbergStar.not_isDesignated_wsImp_one_zero :
    ¬ WajsbergStarAlgebra.IsDesignated
        (WajsbergStarAlgebra.wsImp (WajsbergStarAlgebra.wsOne : Set.Icc (-1 : ℝ) 1)
          WajsbergStarAlgebra.wsZero) := by
  rw [WajsbergStarAlgebra.wsImp_wsZero]
  exact WajsbergStarAlgebra.not_isDesignated_wsNeg_one_of_nontrivial

/-- Combined positive and negative `[Nontrivial]` witness for the term equivalence on
`Set.Icc (-1 : ℝ) 1`: `mvStarAlgebraEquivWajsbergStarAlgebra` maps `StandardMVStar` to
`StandardWajsbergStar`, where `1` is designated (`0 ≤ 1`), `¬1` is not designated, and `¬ (1 ≤ 0)`.
-/
theorem exists_nontrivial_termEquiv :
    ∃ (A : Type) (m : MVStarAlgebra A) (w : WajsbergStarAlgebra A) (_ : Nontrivial A),
      mvStarAlgebraEquivWajsbergStarAlgebra A m = w ∧
      (mvStarAlgebraEquivWajsbergStarAlgebra A).symm w = m ∧
      @WajsbergStarAlgebra.IsDesignated A w (@WajsbergStarAlgebra.wsOne A w) ∧
      ¬ @WajsbergStarAlgebra.IsDesignated A w
          (@WajsbergStarAlgebra.wsNeg A w (@WajsbergStarAlgebra.wsOne A w)) ∧
      @MVStarAlgebra.msLe A m (@MVStarAlgebra.msZero A m) (@MVStarAlgebra.msOne A m) ∧
      ¬ @WajsbergStarAlgebra.wsLe A w
          (@WajsbergStarAlgebra.wsOne A w) (@WajsbergStarAlgebra.wsZero A w) := by
  refine ⟨Set.Icc (-1 : ℝ) 1, MVStarAlgebra.instMVStarAlgebraSymmIcc (1 : ℝ),
    StandardWajsbergStar.instWajsbergStarAlgebra, StandardMVStar.instNontrivial,
    StandardMVStar.toWajsbergStarAlgebra_eq, StandardWajsbergStar.toMVStarAlgebra_eq,
    WajsbergStarAlgebra.isDesignated_one,
    WajsbergStarAlgebra.not_isDesignated_wsNeg_one_of_nontrivial,
    MVStarAlgebra.msLe_one MVStarAlgebra.msZero, ?_⟩
  intro hle
  have h10 : (1 : ℝ) ≤ 0 := by
    simpa only [StandardWajsbergStar.wsLe_iff_le, StandardWajsbergStar.val_wsOne,
      StandardWajsbergStar.val_wsZero] using hle
  exact (zero_lt_one' ℝ).not_ge h10

end Witnesses
