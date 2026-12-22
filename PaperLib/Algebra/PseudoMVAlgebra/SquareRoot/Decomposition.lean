module

public import PaperLib.Algebra.PseudoMVAlgebra.Divisibility
public import PaperLib.Algebra.PseudoMVAlgebra.Interval
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic

/-!
# Boolean/Strict Square Root Decomposition, Symmetry, and Chain Dichotomy

This module establishes the intrinsic decomposition and chain structure theory of
Georgescu–Iorgulescu pseudo MV-algebras equipped with square roots
(`PseudoMVAlgebra.IsSquareRoot`, `PseudoMVAlgebra.IsStrictSquareRoot`), including the canonical
direct-product decomposition into a Boolean algebra and a strict square-root factor, the
equivalence between strictness and $2$-divisibility, universal symmetry and multiplicative
centrality of $r(0)$ on every pseudo MV-algebra admitting a square root, the dichotomy of linearly
ordered pseudo MV-chains with square roots, non-existence of weak square roots on finite
Łukasiewicz chains of cardinality $\ge 3$, and separation of weak square roots from square roots
on the positive affine group $\Gamma(\mathrm{PosAff2}, (4, 0))$.

## Main declarations

- `PseudoMVAlgebra.booleanSquareRootPart`, `PseudoMVAlgebra.IsSquareRoot.boolean_tfae`,
  `PseudoMVAlgebra.IsSquareRoot.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero`,
  `BooleanAlgebra.isSquareRoot_id`, `BooleanAlgebra.not_hasStrictSquareRoot`: the Boolean idempotent
  $v = r(0)^- \odot r(0)^- \in \mathcal{B}(M)$, characterizations of the purely Boolean
  ($r(0) = 0 \iff r = \mathrm{id} \iff M = \mathcal{B}(M) \iff v = 1$) and purely strict ($v = 0$)
  regimes, and Boolean algebra witnesses.
- `PseudoMVAlgebra.strictSquareRootIntervalMap`,
  `PseudoMVAlgebra.IsSquareRoot.isStrictSquareRoot_strictSquareRootIntervalMap`,
  `PseudoMVAlgebra.IsSquareRoot.apply_eq_sup_booleanSquareRootPart`: induced strict square root on
  $[0, v^-]$ and direct-product decomposition formula along $M \simeq [0, v] \times [0, v^-]$.
- `PseudoMVAlgebra.IsSquareRoot.isStrictSquareRoot_iff_isNDivisible_two`,
  `PseudoMVAlgebra.IsSquareRoot.isSymmetricPseudoMV`,
  `PseudoMVAlgebra.HasSquareRoot.isSymmetricPseudoMV`,
  `PseudoMVAlgebra.IsSquareRoot.pMul_apply_zero_comm`: equivalence of strictness with
  $2$-divisibility, universal symmetry ($x^- = x^\sim$), and multiplicative centrality
  $r(0) \odot x = x \odot r(0)$.
- `PseudoMVAlgebra.IsPseudoMVChain.apply_zero_eq_zero_or_isStrictSquareRoot`,
  `PseudoMVAlgebra.IsPseudoMVChain.isStrictSquareRoot_of_exists_ne`,
  `PseudoMVAlgebra.not_hasWeakSquareRoot_threeChain`,
  `UnitIntervalPseudoMV.not_hasWeakSquareRoot_int_of_two_le`: chain dichotomy ($M = \{0, 1\}$ or
  strict and $2$-divisible) and non-existence of weak square roots on `PseudoMVAlgebra.ThreeChain`
  and $\Gamma(\mathbb{Z}, n)$ for $n \ge 2$.
- `PosAff2`, `PosAff2.unit`, `PosAff2.isStrongOrderUnit_unit`,
  `PosAff2.isPseudoMVChain_unitInterval`, `PosAff2.weakRoot`,
  `PosAff2.isWeakSquareRoot_weakRoot`, `PosAff2.not_isSymmetricPseudoMV_unitInterval`,
  `PosAff2.not_hasSquareRoot_unitInterval`, `PosAff2.not_isSquareRoot_weakRoot`,
  `PseudoMVAlgebra.exists_nontrivial_isWeakSquareRoot_not_isSquareRoot`,
  `PseudoMVAlgebra.exists_nontrivial_hasWeakSquareRoot_not_hasSquareRoot`: the lexicographically
  linearly ordered positive affine group $\mathbb{R}_{>0} \ltimes \mathbb{R}$ (`PosAff2`), strong
  unit $(4, 0)$, and explicit weak square root on $\Gamma(\mathrm{PosAff2}, (4, 0))$ separating
  `PseudoMVAlgebra.IsWeakSquareRoot` / `PseudoMVAlgebra.HasWeakSquareRoot` from
  `PseudoMVAlgebra.IsSquareRoot` / `PseudoMVAlgebra.HasSquareRoot`.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section BooleanAndStrictCriteria

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Canonical Boolean idempotent $v = r(0)^- \odot r(0)^-$ associated with a unary map
`r : M → M` on a pseudo MV-algebra `M`, measuring the Boolean component of `M` when `r` is a square
root. -/
def booleanSquareRootPart (r : M → M) : M :=
  pMul (pNegL (r 0)) (pNegL (r 0))

/-- Definitional equality for `booleanSquareRootPart r`. -/
lemma booleanSquareRootPart_def (r : M → M) :
    booleanSquareRootPart r = pMul (pNegL (r 0)) (pNegL (r 0)) :=
  rfl

/-- The Boolean square root part of `id` equals `1`. -/
@[simp, grind =]
lemma booleanSquareRootPart_id : booleanSquareRootPart (id : M → M) = 1 := by
  rw [booleanSquareRootPart_def, id_eq, pNegL_zero, pMul_one]

/-- When `IsSquareRoot r` holds, `booleanSquareRootPart r` is a Boolean element of `M`. -/
theorem IsSquareRoot.isBooleanElement_booleanSquareRootPart {r : M → M} (hr : IsSquareRoot r) :
    IsBooleanElement (booleanSquareRootPart r) :=
  hr.isBooleanElement_pMul_pNegL_apply_zero

/-- Right negation of `booleanSquareRootPart r` equals `r 0 + r 0` for any `r : M → M`. -/
theorem pNegR_booleanSquareRootPart (r : M → M) :
    pNegR (booleanSquareRootPart r) = r 0 + r 0 := by
  rw [booleanSquareRootPart_def, pNegR_pMul, pNegR_pNegL_eq]

/-- For any square root `r`, the left negation `(booleanSquareRootPart r)^-` equals `r 0 + r 0`. -/
theorem IsSquareRoot.pNegL_booleanSquareRootPart {r : M → M} (hr : IsSquareRoot r) :
    pNegL (booleanSquareRootPart r) = r 0 + r 0 := by
  rw [hr.isBooleanElement_booleanSquareRootPart.pNegL_eq_pNegR, pNegR_booleanSquareRootPart r]

/-- For any square root `r`, `r 0 ≤ (booleanSquareRootPart r)^-`. -/
theorem IsSquareRoot.apply_zero_le_pNegL_booleanSquareRootPart {r : M → M} (hr : IsSquareRoot r) :
    r 0 ≤ pNegL (booleanSquareRootPart r) := by
  rw [hr.pNegL_booleanSquareRootPart]
  exact le_add_right (r 0) (r 0)

/-- For any square root `r`, `booleanSquareRootPart r + r 0 = (r 0)^-`. -/
theorem IsSquareRoot.booleanSquareRootPart_add_apply_zero {r : M → M} (hr : IsSquareRoot r) :
    booleanSquareRootPart r + r 0 = pNegL (r 0) := by
  rw [booleanSquareRootPart_def, ← sup_eq_pMul_pNegL_add,
    sup_eq_left.mpr hr.isWeakSquareRoot.apply_zero_le_pNegL]

/-- Every square root `r` maps `booleanSquareRootPart r` to `(r 0)^-`. -/
theorem IsSquareRoot.apply_booleanSquareRootPart {r : M → M} (hr : IsSquareRoot r) :
    r (booleanSquareRootPart r) = pNegL (r 0) :=
  hr.apply_pMul_self_of_apply_zero_le hr.isWeakSquareRoot.apply_zero_le_pNegL

/-- The identity map `id : M → M` is a weak square root on `M` if and only if every element of `M`
is Boolean. -/
theorem isWeakSquareRoot_id_iff_forall_isBooleanElement :
    IsWeakSquareRoot (id : M → M) ↔ ∀ x : M, IsBooleanElement x := by
  rw [isWeakSquareRoot_iff]
  refine ⟨fun ⟨h1, _⟩ x ↦ (isBooleanElement_iff_pMul_self x).mpr (h1 x),
    fun h ↦ ⟨fun x ↦ (isBooleanElement_iff_pMul_self x).mp (h x), fun {x y} hxy ↦ ?_⟩⟩
  rwa [(isBooleanElement_iff_pMul_self y).mp (h y)] at hxy

/-- The identity map `id : M → M` is a square root on `M` if and only if every element of `M` is
Boolean. -/
theorem isSquareRoot_id_iff_forall_isBooleanElement :
    IsSquareRoot (id : M → M) ↔ ∀ x : M, IsBooleanElement x := by
  rw [isSquareRoot_iff, isWeakSquareRoot_id_iff_forall_isBooleanElement]
  refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun x ↦ ?_⟩⟩
  simp [pImpL_def, pImpR_def]

/-- Four-way `List.TFAE` characterizing when a pseudo MV-algebra with square root `r` is purely
Boolean:
1. `r 0 = 0`,
2. `r = id`,
3. `∀ x : M, IsBooleanElement x`,
4. `booleanSquareRootPart r = 1`. -/
theorem IsSquareRoot.boolean_tfae {r : M → M} (hr : IsSquareRoot r) :
    List.TFAE [r 0 = 0, r = id, ∀ x : M, IsBooleanElement x, booleanSquareRootPart r = 1] := by
  tfae_have 1 → 2 := fun h0 ↦ by
    ext x
    refine le_antisymm ?_ (hr.isWeakSquareRoot.le_apply x)
    have hneg : pNegL x ≤ pNegL (r x) := by
      have h1 := hr.isWeakSquareRoot.le_apply (pNegL x)
      rwa [hr.apply_pNegL, pImpL_def, h0, add_zero] at h1
    exact (pNegL_le_pNegL_iff _ _).mp hneg
  tfae_have 2 → 3 := fun hid ↦ isSquareRoot_id_iff_forall_isBooleanElement.mp (hid ▸ hr)
  tfae_have 3 → 4 := fun hbool ↦ by
    have hr_id : r = id :=
      hr.eq_of_isSquareRoot (isSquareRoot_id_iff_forall_isBooleanElement.mpr hbool)
    rw [hr_id, booleanSquareRootPart_id]
  tfae_have 4 → 1 := fun hv1 ↦ by
    have hle := hr.apply_zero_le_pNegL_booleanSquareRootPart
    rw [hv1, pNegL_one_eq_zero, le_zero_iff] at hle
    exact hle
  tfae_finish

/-- For any square root `r` on `M`, `r 0 = 0` holds if and only if every element of `M` is
Boolean. -/
theorem IsSquareRoot.apply_zero_eq_zero_iff_forall_isBooleanElement {r : M → M}
    (hr : IsSquareRoot r) : r 0 = 0 ↔ ∀ x : M, IsBooleanElement x :=
  hr.boolean_tfae.out 1 3

/-- Strictness criterion via `booleanSquareRootPart`: a square root `r` is strict if and only if
`booleanSquareRootPart r = 0`. -/
theorem IsSquareRoot.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero {r : M → M}
    (hr : IsSquareRoot r) : IsStrictSquareRoot r ↔ booleanSquareRootPart r = 0 := by
  rw [isStrictSquareRoot_iff, and_iff_right hr, booleanSquareRootPart_def]
  refine ⟨fun h0 ↦ ?_, fun hv0 ↦ ?_⟩
  · rw [← h0, hr.isWeakSquareRoot.pMul_apply_zero_self]
  · have h := hr.booleanSquareRootPart_add_apply_zero
    rw [booleanSquareRootPart_def, hv0, zero_add] at h
    exact h

/-- For every strict square root `r`, `booleanSquareRootPart r = 0`. -/
@[grind =]
lemma IsStrictSquareRoot.booleanSquareRootPart_eq_zero {r : M → M} (hr : IsStrictSquareRoot r) :
    booleanSquareRootPart r = 0 :=
  (hr.isSquareRoot.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero).mp hr

end PseudoMVAlgebra

/-- On any `BooleanAlgebra B` (equipped with `BooleanAlgebra.toPseudoMVAlgebra B`), the identity
map is the unique square root. -/
theorem BooleanAlgebra.isSquareRoot_id {B : Type*} [BooleanAlgebra B] :
    @IsSquareRoot B (BooleanAlgebra.toPseudoMVAlgebra B) (id : B → B) := by
  let _ : PseudoMVAlgebra B := BooleanAlgebra.toPseudoMVAlgebra B
  rw [PseudoMVAlgebra.isSquareRoot_id_iff_forall_isBooleanElement]
  intro x
  rw [PseudoMVAlgebra.isBooleanElement_iff]
  exact sup_idem x

/-- Every `BooleanAlgebra B` has square roots under `BooleanAlgebra.toPseudoMVAlgebra B`. -/
theorem BooleanAlgebra.hasSquareRoot (B : Type*) [BooleanAlgebra B] :
    @HasSquareRoot B (BooleanAlgebra.toPseudoMVAlgebra B) :=
  ⟨id, BooleanAlgebra.isSquareRoot_id⟩

/-- No nontrivial `BooleanAlgebra B` admits a strict square root under
`BooleanAlgebra.toPseudoMVAlgebra B`. -/
theorem BooleanAlgebra.not_hasStrictSquareRoot (B : Type*) [BooleanAlgebra B] [Nontrivial B] :
    ¬ @HasStrictSquareRoot B (BooleanAlgebra.toPseudoMVAlgebra B) := by
  let _ : PseudoMVAlgebra B := BooleanAlgebra.toPseudoMVAlgebra B
  rintro ⟨r, hr⟩
  have hid : r = id := hr.isSquareRoot.eq_of_isSquareRoot BooleanAlgebra.isSquareRoot_id
  have h01 : (0 : B) = 1 := by
    have h := hr.apply_zero_eq_pNegL
    rwa [hid, id_eq, PseudoMVAlgebra.pNegL_zero] at h
  exact (PseudoMVAlgebra.nontrivial_iff_one_ne_zero.mp inferInstance) h01.symm

/-- Negative `[Nontrivial]` witness for `IsStrictSquareRoot`: on any nontrivial `BooleanAlgebra B`,
the identity map is a square root (`BooleanAlgebra.isSquareRoot_id`) but not a strict square
root. -/
theorem BooleanAlgebra.not_isStrictSquareRoot_id (B : Type*) [BooleanAlgebra B] [Nontrivial B] :
    ¬ @IsStrictSquareRoot B (BooleanAlgebra.toPseudoMVAlgebra B) (id : B → B) :=
  fun h ↦ BooleanAlgebra.not_hasStrictSquareRoot B ⟨id, h⟩

end BooleanAndStrictCriteria

section BooleanStrictDecompositionAndSymmetry

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Every element bounded above by `booleanSquareRootPart r` is Boolean. -/
theorem IsSquareRoot.isBooleanElement_of_le_booleanSquareRootPart {r : M → M} (hr : IsSquareRoot r)
    {x : M} (hx : x ≤ booleanSquareRootPart r) : IsBooleanElement x := by
  have hv := hr.isBooleanElement_booleanSquareRootPart
  have hinf : x ⊓ r 0 = 0 := by
    refine le_antisymm ?_ (zero_le _)
    calc
      x ⊓ r 0 ≤ booleanSquareRootPart r ⊓ pNegL (booleanSquareRootPart r) :=
        inf_le_inf hx hr.apply_zero_le_pNegL_booleanSquareRootPart
      _ = 0 := (isBooleanElement_iff_inf_pNegL_eq_zero _).mp hv
  have hadd_le : x + r 0 ≤ r x := by
    rw [add_eq_sup_of_inf_eq_zero hinf]
    exact hr.isWeakSquareRoot.sup_apply_zero_le x
  exact (hr.isBooleanElement_iff_eq_add_apply_zero x).mpr
    (le_antisymm (hr.apply_le_add_apply_zero x) hadd_le)

/-- Every element of the lower interval `[0, booleanSquareRootPart r]` is Boolean. -/
theorem IsSquareRoot.isBooleanElement_intervalZero_booleanSquareRootPart {r : M → M}
    (hr : IsSquareRoot r) (x : IntervalZero M (booleanSquareRootPart r)) :
    IsBooleanElement x := by
  rw [isBooleanElement_iff]
  apply IntervalZero.ext
  rw [IntervalZero.val_add_of_isBooleanElement hr.isBooleanElement_booleanSquareRootPart]
  exact (isBooleanElement_iff x.val).mp (hr.isBooleanElement_of_le_booleanSquareRootPart x.val_le)

/-- The identity map is the unique square root on `[0, booleanSquareRootPart r]`. -/
theorem IsSquareRoot.isSquareRoot_id_intervalZero_booleanSquareRootPart {r : M → M}
    (hr : IsSquareRoot r) :
    IsSquareRoot (id : IntervalZero M (booleanSquareRootPart r) →
      IntervalZero M (booleanSquareRootPart r)) :=
  isSquareRoot_id_iff_forall_isBooleanElement.mpr
    hr.isBooleanElement_intervalZero_booleanSquareRootPart

/-- Induced unary operation on the strict complement interval
`[0, (booleanSquareRootPart r)^-]` sending `x` to `⟨r x.val ⊓ (booleanSquareRootPart r)^-, _⟩`. -/
def strictSquareRootIntervalMap (r : M → M)
    (x : IntervalZero M (pNegL (booleanSquareRootPart r))) :
    IntervalZero M (pNegL (booleanSquareRootPart r)) :=
  ⟨r x.val ⊓ pNegL (booleanSquareRootPart r), inf_le_right⟩

/-- Underlying value of `strictSquareRootIntervalMap r x`. -/
@[simp, grind =]
lemma val_strictSquareRootIntervalMap (r : M → M)
    (x : IntervalZero M (pNegL (booleanSquareRootPart r))) :
    (strictSquareRootIntervalMap r x).val = r x.val ⊓ pNegL (booleanSquareRootPart r) :=
  rfl

/-- Definitional equality for `strictSquareRootIntervalMap r x`. -/
lemma strictSquareRootIntervalMap_def (r : M → M)
    (x : IntervalZero M (pNegL (booleanSquareRootPart r))) :
    strictSquareRootIntervalMap r x = ⟨r x.val ⊓ pNegL (booleanSquareRootPart r), inf_le_right⟩ :=
  rfl

/-- For any square root `r` on `M`, `strictSquareRootIntervalMap r` is a *strict* square root on
`[0, (booleanSquareRootPart r)^-]`. -/
theorem IsSquareRoot.isStrictSquareRoot_strictSquareRootIntervalMap {r : M → M}
    (hr : IsSquareRoot r) : IsStrictSquareRoot (strictSquareRootIntervalMap r) := by
  have hv := hr.isBooleanElement_booleanSquareRootPart
  let π : PseudoMVHom M (IntervalZero M (pNegL (booleanSquareRootPart r))) :=
    (PseudoMVHom.snd _ _).comp hv.prodIntervalZeroEquiv.toPseudoMVHom
  have hπ_val (z : M) : (π z).val = z ⊓ pNegL (booleanSquareRootPart r) := rfl
  have hπ_surj : Function.Surjective π := fun y ↦
    ⟨y.val, IntervalZero.ext (inf_eq_left.mpr y.val_le)⟩
  have hdesc_eq : descendSquareRootMap r hπ_surj = strictSquareRootIntervalMap r := by
    ext y
    have hy : π y.val = y := IntervalZero.ext (inf_eq_left.mpr y.val_le)
    rw [← hy, hr.descendSquareRootMap_apply_map hπ_surj, hy]
    rfl
  have hsq : IsSquareRoot (strictSquareRootIntervalMap r) :=
    hdesc_eq ▸ hr.isSquareRoot_descendSquareRootMap hπ_surj
  rw [isStrictSquareRoot_iff]
  refine ⟨hsq, IntervalZero.ext ?_⟩
  rw [val_strictSquareRootIntervalMap, IntervalZero.val_zero,
    inf_eq_left.mpr hr.apply_zero_le_pNegL_booleanSquareRootPart, IntervalZero.val_pNegL,
    val_strictSquareRootIntervalMap, IntervalZero.val_zero,
    inf_eq_left.mpr hr.apply_zero_le_pNegL_booleanSquareRootPart, hv.pNegL.pMul_eq_inf_left,
    ← hr.booleanSquareRootPart_add_apply_zero, hv.add_eq_sup_left, inf_sup_left,
    inf_comm (pNegL (booleanSquareRootPart r)) (booleanSquareRootPart r),
    (isBooleanElement_iff_inf_pNegL_eq_zero _).mp hv, sup_eq_right.mpr (zero_le _),
    inf_eq_right.mpr hr.apply_zero_le_pNegL_booleanSquareRootPart]

/-- Canonical Boolean/strict decomposition formula for a square root `r`:
`r x = (x ⊓ v) ⊔ (r (x ⊓ v^-) ⊓ v^-)` where `v = booleanSquareRootPart r`. -/
theorem IsSquareRoot.apply_eq_sup_booleanSquareRootPart {r : M → M} (hr : IsSquareRoot r)
    (x : M) :
    r x = (x ⊓ booleanSquareRootPart r) ⊔
      (r (x ⊓ pNegL (booleanSquareRootPart r)) ⊓ pNegL (booleanSquareRootPart r)) := by
  have hv := hr.isBooleanElement_booleanSquareRootPart
  let sProd : SquareRoot
      (IntervalZero M (booleanSquareRootPart r) ×
        IntervalZero M (pNegL (booleanSquareRootPart r))) :=
    SquareRoot.prod hr.isSquareRoot_id_intervalZero_booleanSquareRootPart.toSquareRoot
      hr.isStrictSquareRoot_strictSquareRootIntervalMap.isSquareRoot.toSquareRoot
  let sM : SquareRoot M := hv.prodIntervalZeroEquiv.symm.conjSquareRoot sProd
  have heq : hr.toSquareRoot = sM := Subsingleton.elim _ _
  have hx := DFunLike.congr_fun heq x
  dsimp only [sM, sProd] at hx
  simpa only [IsSquareRoot.toSquareRoot_apply, PseudoMVEquiv.conjSquareRoot_apply,
    PseudoMVEquiv.symm_symm, IsBooleanElement.prodIntervalZeroEquiv_symm_apply,
    SquareRoot.fst_prod_apply, SquareRoot.snd_prod_apply, id_eq,
    IsBooleanElement.fst_val_prodIntervalZeroEquiv,
    IsBooleanElement.snd_val_prodIntervalZeroEquiv, val_strictSquareRootIntervalMap,
    add_eq_sup_of_inf_eq_zero
      (le_antisymm ((inf_le_inf inf_le_right inf_le_right).trans_eq
        ((isBooleanElement_iff_inf_pNegL_eq_zero _).mp hv)) (zero_le _))] using hx

/-- A square root `r` on an arbitrary pseudo MV-algebra `M` is strict if and only if `M` is
$2$-divisible (`IsNDivisible 2 M`). -/
theorem IsSquareRoot.isStrictSquareRoot_iff_isNDivisible_two {r : M → M} (hr : IsSquareRoot r) :
    IsStrictSquareRoot r ↔ IsNDivisible 2 M := by
  refine ⟨fun hstrict x ↦ ?_, fun hdiv ↦ ?_⟩
  · let y := pNegL (r (pNegR x))
    have hyc : y ≤ r 0 :=
      (hr.pNegL_apply_pNegR_le_pNegL_apply_zero x).trans_eq hstrict.apply_zero_eq_pNegL.symm
    have hy0 : pMul y y = 0 := (hr.isWeakSquareRoot.le_apply_zero_iff y).mp hyc
    have hdef : IsPartialNSMulDefined 2 y := by
      rw [isPartialNSMulDefined_two, isPartialAddDefined_iff]
      exact hy0
    refine ⟨y, hdef, ?_⟩
    rw [two_nsmul]
    exact hr.add_self_pNegL_apply_pNegR x
  · obtain ⟨y, hydef, hyeq⟩ := (isNDivisible_iff 2).mp hdiv (booleanSquareRootPart r)
    rw [isPartialNSMulDefined_two, isPartialAddDefined_iff] at hydef
    rw [two_nsmul] at hyeq
    have hy_bool : IsBooleanElement y :=
      hr.isBooleanElement_of_le_booleanSquareRootPart ((le_add_right y y).trans_eq hyeq)
    have hy0 : y = 0 := ((isBooleanElement_iff_pMul_self y).mp hy_bool).symm.trans hydef
    have hv0 : booleanSquareRootPart r = 0 := by rw [← hyeq, hy0, add_zero]
    exact hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr hv0

/-- Multiplicative centrality of `r 0` for any strict square root `r`:
`r(0) ⊙ x = x ⊙ r(0)`. -/
theorem IsStrictSquareRoot.pMul_apply_zero_comm {r : M → M} (hr : IsStrictSquareRoot r) (x : M) :
    pMul (r 0) x = pMul x (r 0) := by
  have hc := hr.isSquareRoot.pMul_pNegL_apply_zero_comm x
  rwa [← hr.apply_zero_eq_pNegL] at hc

/-- Every pseudo MV-algebra admitting a strict square root is symmetric (`pNegL x = pNegR x`). -/
theorem IsStrictSquareRoot.isSymmetricPseudoMV {r : M → M} (hr : IsStrictSquareRoot r) :
    IsSymmetricPseudoMV M := by
  rw [isSymmetricPseudoMV_iff]
  let c := r 0
  have hcL : pNegL c = c := hr.apply_zero_eq_pNegL.symm
  have hcR : pNegR c = c := hr.apply_zero_eq_pNegR.symm
  have hsym_le (y : M) (hy : y ≤ c) : pNegL y = pNegR y := by
    let d := pMul c (pNegL y)
    have hdy : d + y = c := pMul_pNegL_add_of_le hy
    have hdef_yc : IsPartialAddDefined y c :=
      (isPartialAddDefined_iff_le_pNegL y c).mpr (hy.trans_eq hcL.symm)
    have hdef_cy : IsPartialAddDefined c y :=
      (isPartialAddDefined_iff_le_pNegR c y).mpr (hy.trans_eq hcR.symm)
    have hdef_dy : IsPartialAddDefined d y :=
      (isPartialAddDefined_iff_le_pNegL d y).mpr (pMul_le_right c (pNegL y))
    have hdef_ydy : IsPartialAddDefined (y + d) y :=
      ((isPartialAddDefined_assoc y d y).mpr ⟨hdef_dy, hdy.symm ▸ hdef_yc⟩).2
    have hyd : y + d = c := by
      calc
        y + d = pMul ((y + d) + y) (pNegL y) :=
          (pMul_add_pNegL_of_isPartialAddDefined hdef_ydy).symm
        _ = pMul (y + c) (pNegL y) := by rw [add_assoc, hdy]
        _ = pMul (c + y) (pNegL y) := by rw [hr.isSquareRoot.add_apply_zero_comm y]
        _ = c := pMul_add_pNegL_of_isPartialAddDefined hdef_cy
    have hdef_yd : IsPartialAddDefined y d :=
      ((isPartialAddDefined_assoc y d y).mpr ⟨hdef_dy, hdy.symm ▸ hdef_yc⟩).1
    have hdef_ye : IsPartialAddDefined y (pMul (pNegR y) c) :=
      (isPartialAddDefined_iff_le_pNegR y _).mpr (pMul_le_left _ c)
    have hde : d = pMul (pNegR y) c :=
      partialAdd_left_cancel hdef_yd hdef_ye (hyd.trans (add_pMul_pNegR_of_le hy).symm)
    calc
      pNegL y = pNegL c + d := (pNegL_add_pMul_pNegL_of_le hy).symm
      _ = c + pMul (pNegR y) c := by rw [hcL, hde]
      _ = pMul (pNegR y) c + c := (hr.isSquareRoot.add_apply_zero_comm _).symm
      _ = pMul (pNegR y) c + pNegR c := by rw [hcR]
      _ = pNegR y := pMul_pNegR_add_pNegR_of_le hy
  intro x
  let y := pNegL (r (pNegR x))
  have hyc : y ≤ c := (hr.isSquareRoot.pNegL_apply_pNegR_le_pNegL_apply_zero x).trans_eq hcL
  rw [← hr.isSquareRoot.add_self_pNegL_apply_pNegR x, pNegL_add, pNegR_add, hsym_le y hyc]

/-- Every pseudo MV-algebra admitting a square root is symmetric (`pNegL x = pNegR x`). -/
theorem IsSquareRoot.isSymmetricPseudoMV {r : M → M} (hr : IsSquareRoot r) :
    IsSymmetricPseudoMV M := by
  have hv := hr.isBooleanElement_booleanSquareRootPart
  have hsymB : IsSymmetricPseudoMV (IntervalZero M (booleanSquareRootPart r)) := by
    rw [isSymmetricPseudoMV_iff]
    exact fun x ↦ (hr.isBooleanElement_intervalZero_booleanSquareRootPart x).pNegL_eq_pNegR
  have hsymS : IsSymmetricPseudoMV (IntervalZero M (pNegL (booleanSquareRootPart r))) :=
    hr.isStrictSquareRoot_strictSquareRootIntervalMap.isSymmetricPseudoMV
  exact hv.prodIntervalZeroEquiv.isSymmetricPseudoMV_iff.mpr
    (Prod.isSymmetricPseudoMV_prod_iff.mpr ⟨hsymB, hsymS⟩)

/-- Every pseudo MV-algebra `M` satisfying `HasSquareRoot M` is symmetric
(`IsSymmetricPseudoMV M`). -/
theorem HasSquareRoot.isSymmetricPseudoMV (h : HasSquareRoot M) : IsSymmetricPseudoMV M :=
  let ⟨_, hr⟩ := h
  hr.isSymmetricPseudoMV

/-- Multiplicative centrality of `r 0`: for any square root `r` on `M` and all `x : M`,
`r(0) ⊙ x = x ⊙ r(0)`. -/
theorem IsSquareRoot.pMul_apply_zero_comm {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pMul (r 0) x = pMul x (r 0) := by
  have hv := hr.isBooleanElement_booleanSquareRootPart
  let e := hv.prodIntervalZeroEquiv
  apply (EquivLike.injective e)
  rw [map_pMul, map_pMul]
  apply Prod.ext
  · apply IntervalZero.ext
    have hr0v : (e (r 0)).1 = 0 := by
      apply IntervalZero.ext
      rw [IsBooleanElement.fst_val_prodIntervalZeroEquiv, IntervalZero.val_zero]
      refine le_antisymm ?_ (zero_le _)
      calc
        r 0 ⊓ booleanSquareRootPart r
          ≤ pNegL (booleanSquareRootPart r) ⊓ booleanSquareRootPart r :=
            inf_le_inf_right _ hr.apply_zero_le_pNegL_booleanSquareRootPart
        _ = 0 := by
            rw [inf_comm]
            exact (isBooleanElement_iff_inf_pNegL_eq_zero _).mp hv
    rw [Prod.fst_pMul, Prod.fst_pMul, hr0v, zero_pMul, pMul_zero]
  · have hstrict := hr.isStrictSquareRoot_strictSquareRootIntervalMap
    have hr0S : (e (r 0)).2 = strictSquareRootIntervalMap r 0 := by
      apply IntervalZero.ext
      rw [IsBooleanElement.snd_val_prodIntervalZeroEquiv, val_strictSquareRootIntervalMap,
        IntervalZero.val_zero]
    rw [Prod.snd_pMul, Prod.snd_pMul, hr0S]
    exact hstrict.pMul_apply_zero_comm (e x).2

end PseudoMVAlgebra

end BooleanStrictDecompositionAndSymmetry

section ChainDichotomy

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Chain dichotomy for square roots: on any linearly ordered pseudo MV-chain `M` with square
root `r`, either `r 0 = 0` (in which case `r = id` and every element of `M` is `0` or `1`) or `r`
is a strict square root (in which case `M` is $2$-divisible). -/
theorem IsPseudoMVChain.apply_zero_eq_zero_or_isStrictSquareRoot (hchain : IsPseudoMVChain M)
    {r : M → M} (hr : IsSquareRoot r) :
    r 0 = 0 ∨ IsStrictSquareRoot r := by
  rcases hchain.eq_zero_or_eq_one_of_isBooleanElement hr.isBooleanElement_booleanSquareRootPart
    with hv0 | hv1
  · exact Or.inr (hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr hv0)
  · have hout : booleanSquareRootPart r = 1 ↔ r 0 = 0 := hr.boolean_tfae.out 4 1
    exact Or.inl (hout.mp hv1)

/-- On any pseudo MV-chain `M` with square root `r` satisfying `r 0 = 0`, every element of `M` is
either `0` or `1`. -/
theorem IsPseudoMVChain.eq_zero_or_eq_one_of_apply_zero_eq_zero (hchain : IsPseudoMVChain M)
    {r : M → M} (hr : IsSquareRoot r) (h0 : r 0 = 0) (x : M) :
    x = 0 ∨ x = 1 :=
  hchain.eq_zero_or_eq_one_of_isBooleanElement
    ((hr.apply_zero_eq_zero_iff_forall_isBooleanElement.mp h0) x)

/-- On any pseudo MV-chain `M` admitting an element distinct from `0` and `1`, every square root
`r` is strict (`IsStrictSquareRoot r`). -/
theorem IsPseudoMVChain.isStrictSquareRoot_of_exists_ne (hchain : IsPseudoMVChain M)
    {r : M → M} (hr : IsSquareRoot r) {x : M} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    IsStrictSquareRoot r := by
  rcases hchain.apply_zero_eq_zero_or_isStrictSquareRoot hr with h0 | hstrict
  · rcases hchain.eq_zero_or_eq_one_of_apply_zero_eq_zero hr h0 x with rfl | rfl
    · exact absurd rfl hx0
    · exact absurd rfl hx1
  · exact hstrict

/-- Any pseudo MV-chain `M` admitting an element distinct from `0` and `1` and satisfying
`HasSquareRoot M` is $2$-divisible (`IsNDivisible 2 M`). -/
theorem IsPseudoMVChain.isNDivisible_two_of_exists_ne (hchain : IsPseudoMVChain M)
    (hsq : HasSquareRoot M) {x : M} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    IsNDivisible 2 M := by
  obtain ⟨r, hr⟩ := hsq
  exact hr.isStrictSquareRoot_iff_isNDivisible_two.mp
    (hchain.isStrictSquareRoot_of_exists_ne hr hx0 hx1)

/-- `PseudoMVAlgebra.ThreeChain` admits no weak square root (and hence no square root or strict
square root). -/
theorem not_hasWeakSquareRoot_threeChain : ¬ HasWeakSquareRoot ThreeChain := by
  rintro ⟨r, hr⟩
  have h := hr.pMul_self ThreeChain.half
  cases hr0 : r ThreeChain.half <;> rw [hr0] at h <;> exact absurd h (by decide)

/-- `PseudoMVAlgebra.ThreeChain` admits no square root (`¬ HasSquareRoot ThreeChain`). -/
theorem not_hasSquareRoot_threeChain : ¬ HasSquareRoot ThreeChain :=
  fun h ↦ not_hasWeakSquareRoot_threeChain h.hasWeakSquareRoot

/-- `PseudoMVAlgebra.ThreeChain` admits no strict square root
(`¬ HasStrictSquareRoot ThreeChain`). -/
theorem not_hasStrictSquareRoot_threeChain : ¬ HasStrictSquareRoot ThreeChain :=
  fun h ↦ not_hasSquareRoot_threeChain h.hasSquareRoot

/-- Negative `[Nontrivial]` witness for `IsWeakSquareRoot`: the identity map on `ThreeChain` is
not a weak square root. -/
theorem not_isWeakSquareRoot_id_threeChain : ¬ IsWeakSquareRoot (id : ThreeChain → ThreeChain) :=
  fun h ↦ not_hasWeakSquareRoot_threeChain ⟨id, h⟩

end PseudoMVAlgebra

/-- For every integer `n ≥ 2` (in particular `n = 2` giving the $3$-chain and `n = 3` giving the
$4$-element Łukasiewicz chain), the finite Łukasiewicz chain $\Gamma(\mathbb{Z}, n)$ admits no weak
square root. -/
theorem UnitIntervalPseudoMV.not_hasWeakSquareRoot_int_of_two_le {n : ℤ} [Fact (0 ≤ n)]
    (hn : 2 ≤ n) : ¬ HasWeakSquareRoot (UnitIntervalPseudoMV ℤ n) := by
  rintro ⟨r, hr⟩
  let x : UnitIntervalPseudoMV ℤ n := ⟨n - 1, by omega, by omega⟩
  have hx := congr_arg UnitIntervalPseudoMV.val (hr.pMul_self x)
  rw [UnitIntervalPseudoMV.val_pMul] at hx
  have hy : (r x).val - n + (r x).val = n - 1 := by
    have hmax : max ((r x).val - n + (r x).val) 0 = n - 1 := hx
    omega
  omega

end ChainDichotomy

section PositiveAffineOrderedGroup

/-- Positive affine group $P = \mathbb{R}_{>0} \times \mathbb{R}$ equipped with group operation
$(x_1, b_1) + (x_2, b_2) = (x_1 x_2, b_1 + x_1 b_2)$, neutral element $(1, 0)$, and strict
lexicographic linear order. -/
structure PosAff2 : Type where
  /-- Positive multiplicative scaling coordinate $x > 0$. -/
  x : ℝ
  /-- Strict positivity $0 < x$ of the scaling coordinate. -/
  hx : 0 < x
  /-- Additive translation coordinate $b \in \mathbb{R}$. -/
  b : ℝ

namespace PosAff2

/-- Extensionality for `PosAff2`. -/
@[ext]
lemma ext {p q : PosAff2} (hx : p.x = q.x) (hb : p.b = q.b) : p = q := by
  cases p; cases q; subst hx hb; rfl

/-- Neutral element `(1, 0)` of `PosAff2`. -/
instance : Zero PosAff2 := ⟨⟨1, one_pos, 0⟩⟩

/-- Semidirect affine group operation `(x₁, b₁) + (x₂, b₂) = (x₁ * x₂, b₁ + x₁ * b₂)` on
`PosAff2`. -/
instance : Add PosAff2 := ⟨fun p q ↦ ⟨p.x * q.x, mul_pos p.hx q.hx, p.b + p.x * q.b⟩⟩

/-- Group inverse `-(x, b) = (x⁻¹, -x⁻¹ * b)` on `PosAff2`. -/
noncomputable instance : Neg PosAff2 :=
  ⟨fun p ↦ ⟨p.x⁻¹, inv_pos.mpr p.hx, -p.x⁻¹ * p.b⟩⟩

/-- Scaling coordinate of `0 : PosAff2` is `1`. -/
@[simp, grind =] lemma zero_x : (0 : PosAff2).x = 1 := rfl

/-- Translation coordinate of `0 : PosAff2` is `0`. -/
@[simp, grind =] lemma zero_b : (0 : PosAff2).b = 0 := rfl

/-- Scaling coordinate of `p + q` in `PosAff2`. -/
@[simp, grind =] lemma add_x (p q : PosAff2) : (p + q).x = p.x * q.x := rfl

/-- Translation coordinate of `p + q` in `PosAff2`. -/
@[simp, grind =] lemma add_b (p q : PosAff2) : (p + q).b = p.b + p.x * q.b := rfl

/-- Scaling coordinate of `-p` in `PosAff2`. -/
@[simp, grind =] lemma neg_x (p : PosAff2) : (-p).x = p.x⁻¹ := rfl

/-- Translation coordinate of `-p` in `PosAff2`. -/
@[simp, grind =] lemma neg_b (p : PosAff2) : (-p).b = -p.x⁻¹ * p.b := rfl

/-- Non-abelian additive group structure on `PosAff2`. -/
noncomputable instance : AddGroup PosAff2 where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc p q r := ext (mul_assoc p.x q.x r.x) (by simp only [add_b, add_x]; ring)
  zero_add p := ext (one_mul p.x) (by simp only [add_b, zero_b, zero_x]; ring)
  add_zero p := ext (mul_one p.x) (by simp only [add_b, zero_b]; ring)
  neg_add_cancel p := ext (inv_mul_cancel₀ p.hx.ne') <| by
    change -p.x⁻¹ * p.b + p.x⁻¹ * p.b = 0; ring
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

/-- Lexicographic order `(x₁, b₁) ≤ (x₂, b₂) ↔ x₁ < x₂ ∨ (x₁ = x₂ ∧ b₁ ≤ b₂)` on `PosAff2`. -/
instance : LE PosAff2 where
  le p q := p.x < q.x ∨ (p.x = q.x ∧ p.b ≤ q.b)

/-- Unfolding characterization of the lexicographic order on `PosAff2`. -/
@[grind =]
lemma le_def (p q : PosAff2) :
    p ≤ q ↔ p.x < q.x ∨ (p.x = q.x ∧ p.b ≤ q.b) := Iff.rfl

/-- Lexicographic linear order on `PosAff2`. -/
noncomputable instance : LinearOrder PosAff2 where
  le_refl p := Or.inr ⟨rfl, le_rfl⟩
  le_trans p q r hpq hqr := by
    rcases hpq with h1 | ⟨h1, hb1⟩ <;> rcases hqr with h2 | ⟨h2, hb2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, hb1.trans hb2⟩
  le_antisymm p q hpq hqp := by
    rcases hpq with h1 | ⟨h1, hb1⟩ <;> rcases hqp with h2 | ⟨h2, hb2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (h2 ▸ h1) (lt_irrefl _)
    · exact absurd (h1 ▸ h2) (lt_irrefl _)
    · exact ext h1 (le_antisymm hb1 hb2)
  le_total p q := by
    rcases lt_trichotomy p.x q.x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact (le_total p.b q.b).imp (fun hb ↦ Or.inr ⟨h, hb⟩) (fun hb ↦ Or.inr ⟨h.symm, hb⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

/-- Left translation invariance of the lexicographic order on `PosAff2`. -/
instance : AddLeftMono PosAff2 where
  elim p q r hqr := by
    rcases hqr with hlt | ⟨heq, hle⟩
    · exact Or.inl (mul_lt_mul_of_pos_left hlt p.hx)
    · refine Or.inr ⟨congr_arg (p.x * ·) heq, ?_⟩
      change p.b + p.x * q.b ≤ p.b + p.x * r.b
      linarith [mul_le_mul_of_nonneg_left hle p.hx.le]

/-- Right translation invariance of the lexicographic order on `PosAff2`. -/
instance : AddRightMono PosAff2 where
  elim p q r hqr := by
    rcases hqr with hlt | ⟨heq, hle⟩
    · exact Or.inl (mul_lt_mul_of_pos_right hlt p.hx)
    · refine Or.inr ⟨congr_arg (· * p.x) heq, ?_⟩
      change q.b + q.x * p.b ≤ r.b + r.x * p.b
      rw [heq]; linarith

end PosAff2

end PositiveAffineOrderedGroup

section WeakSquareRootSeparationWitness

namespace PosAff2

/-- Canonical strong order unit `u = (4, 0)` of `PosAff2`. -/
def unit : PosAff2 := ⟨4, by norm_num, 0⟩

/-- Scaling coordinate of `PosAff2.unit` is `4`. -/
@[simp, grind =] lemma unit_x : unit.x = 4 := rfl

/-- Translation coordinate of `PosAff2.unit` is `0`. -/
@[simp, grind =] lemma unit_b : unit.b = 0 := rfl

/-- Definitional equality for `PosAff2.unit`. -/
lemma unit_def : unit = ⟨4, by norm_num, 0⟩ := rfl

/-- Nonnegativity fact `0 ≤ unit` in `PosAff2`. -/
instance instFactZeroLeUnit : Fact ((0 : PosAff2) ≤ unit) :=
  ⟨Or.inl (by change (1 : ℝ) < 4; norm_num)⟩

private lemma nsmul_unit (n : ℕ) : (n • unit).x = (4 : ℝ) ^ n ∧ (n • unit).b = 0 := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [succ_nsmul]
    exact ⟨by simp [ih.1, pow_succ], by simp [ih.2]⟩

private lemma natCast_lt_four_pow {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) < (4 : ℝ) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · norm_num
    · have ih' := ih hk
      push_cast
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k)]

/-- `PosAff2.unit = (4, 0)` is a strong order unit of `PosAff2`. -/
theorem isStrongOrderUnit_unit : Order.IsStrongOrderUnit PosAff2.unit := by
  rw [Order.isStrongOrderUnit_iff_nonneg]
  refine ⟨Fact.out, fun g _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt g.x
  refine ⟨n + 1, Or.inl ?_⟩
  rw [(nsmul_unit (n + 1)).1]
  have h1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  exact hn.trans (h1.trans (natCast_lt_four_pow (Nat.succ_pos n)))

/-- `UnitIntervalPseudoMV PosAff2 unit` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialUnitInterval : Nontrivial (UnitIntervalPseudoMV PosAff2 unit) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have hx := congr_arg (fun z ↦ z.val.x) h
  exact absurd hx (by change (1 : ℝ) ≠ 4; norm_num)

/-- `UnitIntervalPseudoMV PosAff2 unit` is a linearly ordered pseudo MV-chain. -/
theorem isPseudoMVChain_unitInterval :
    IsPseudoMVChain (UnitIntervalPseudoMV PosAff2 unit) :=
  PseudoMVAlgebra.isPseudoMVChain_iff_nontrivial_and_le_total.mpr
    ⟨inferInstance, fun p q ↦ le_total p.val q.val⟩

private lemma sub_unit_add_self (y : PosAff2) :
    y - unit + y = ⟨y.x * 4⁻¹ * y.x, mul_pos (mul_pos y.hx (by norm_num)) y.hx,
      y.b * (1 + y.x * 4⁻¹)⟩ := by
  rw [sub_eq_add_neg]
  refine ext rfl ?_
  change (y.b + y.x * (-(4 : ℝ)⁻¹ * 0)) + (y.x * 4⁻¹) * y.b = y.b * (1 + y.x * 4⁻¹)
  ring

/-- Explicit weak square root $r_P$ on $\Gamma(\mathrm{PosAff2}, u)$ mapping $(1, 0)$ to $(2, 0)$
and $(y, b) \ne (1, 0)$ to $(2\sqrt{y},\, b / (1 + \sqrt{y}/2))$. -/
noncomputable def weakRoot (z : UnitIntervalPseudoMV PosAff2 unit) :
    UnitIntervalPseudoMV PosAff2 unit :=
  let _ : Decidable (z = 0) := Classical.dec _
  if z = 0 then
    ⟨⟨2, by norm_num, 0⟩, Or.inl (by change (1 : ℝ) < 2; norm_num),
      Or.inl (by change (2 : ℝ) < 4; norm_num)⟩
  else
    ⟨⟨2 * Real.sqrt z.val.x, mul_pos (by norm_num) (Real.sqrt_pos.mpr z.val.hx),
      z.val.b / (1 + Real.sqrt z.val.x / 2)⟩, by
      have h1le : 1 ≤ z.val.x := by
        rcases z.val_nonneg with hlt | ⟨heq, _⟩
        · exact (zero_x ▸ hlt).le
        · exact (zero_x ▸ heq).le
      have hs1 : 1 ≤ Real.sqrt z.val.x :=
        by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1le
      exact Or.inl (by change (1 : ℝ) < 2 * Real.sqrt z.val.x; linarith), by
      have hxle4 : z.val.x ≤ 4 := by
        rcases z.val_le_unit with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have hs2 : Real.sqrt z.val.x ≤ 2 := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num]
          exact Real.sqrt_mul_self (by norm_num)
        simpa only [h4] using Real.sqrt_le_sqrt hxle4
      have hs0 : 0 ≤ Real.sqrt z.val.x := Real.sqrt_nonneg z.val.x
      rcases lt_or_eq_of_le hs2 with hlt | heq
      · exact Or.inl (by change 2 * Real.sqrt z.val.x < 4; linarith)
      · refine Or.inr ⟨by change 2 * Real.sqrt z.val.x = 4; linarith, ?_⟩
        rcases z.val_le_unit with hlt4 | ⟨_, hb0⟩
        · have hsq : z.val.x = 4 := by
            have h := congr_arg (fun t : ℝ ↦ t * t) heq
            rw [Real.mul_self_sqrt z.val.hx.le] at h
            linarith
          exact absurd hlt4 (by change ¬ z.val.x < 4; linarith)
        · exact div_nonpos_of_nonpos_of_nonneg hb0 (by linarith)⟩

/-- Definitional formula for the underlying `PosAff2` value of `PosAff2.weakRoot z`. -/
lemma weakRoot_def (z : UnitIntervalPseudoMV PosAff2 unit) :
    (weakRoot z).val =
      @ite PosAff2 (z = 0) (Classical.dec _) ⟨2, by norm_num, 0⟩
        ⟨2 * Real.sqrt z.val.x, mul_pos (by norm_num) (Real.sqrt_pos.mpr z.val.hx),
          z.val.b / (1 + Real.sqrt z.val.x / 2)⟩ := by
  dsimp only [weakRoot]
  split_ifs <;> rfl

/-- Underlying value of `PosAff2.weakRoot` at `0` is `(2, 0)`. -/
@[simp, grind =]
lemma val_weakRoot_zero :
    (weakRoot 0).val = ⟨2, by norm_num, 0⟩ := by
  rw [weakRoot_def]
  simp

/-- Underlying value of `PosAff2.weakRoot` at a nonzero element `z`. -/
@[simp, grind =]
lemma val_weakRoot_of_ne_zero {z : UnitIntervalPseudoMV PosAff2 unit} (hz : z ≠ 0) :
    (weakRoot z).val =
      ⟨2 * Real.sqrt z.val.x, mul_pos (by norm_num) (Real.sqrt_pos.mpr z.val.hx),
        z.val.b / (1 + Real.sqrt z.val.x / 2)⟩ := by
  rw [weakRoot_def]
  simp [hz]

/-- `PosAff2.weakRoot` is a weak square root on `UnitIntervalPseudoMV PosAff2 unit`. -/
theorem isWeakSquareRoot_weakRoot : IsWeakSquareRoot weakRoot := by
  rw [PseudoMVAlgebra.isWeakSquareRoot_iff]
  refine ⟨fun z ↦ UnitIntervalPseudoMV.ext ?_, fun {z y} hzy ↦ ?_⟩
  · rw [UnitIntervalPseudoMV.val_pMul, sub_unit_add_self]
    by_cases hz : z = 0
    · subst hz
      rw [val_weakRoot_zero]
      have h0 : (⟨(2 : ℝ) * 4⁻¹ * 2, mul_pos (mul_pos (by norm_num) (by norm_num)) (by norm_num),
          0 * (1 + 2 * 4⁻¹)⟩ : PosAff2) = 0 :=
        ext (by rw [zero_x]; norm_num) (by rw [zero_b]; norm_num)
      rw [h0, sup_idem]
      rfl
    · rw [val_weakRoot_of_ne_zero hz]
      have hsq : Real.sqrt z.val.x * Real.sqrt z.val.x = z.val.x :=
        Real.mul_self_sqrt z.val.hx.le
      have hs_pos : 0 < 1 + Real.sqrt z.val.x / 2 := by
        have := Real.sqrt_nonneg z.val.x; linarith
      have hval : (⟨(2 * Real.sqrt z.val.x) * 4⁻¹ * (2 * Real.sqrt z.val.x),
          mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr z.val.hx)) (by norm_num))
            (mul_pos (by norm_num) (Real.sqrt_pos.mpr z.val.hx)),
          (z.val.b / (1 + Real.sqrt z.val.x / 2)) *
            (1 + (2 * Real.sqrt z.val.x) * 4⁻¹)⟩ : PosAff2) = z.val := by
        refine ext ?_ ?_
        · calc
            2 * Real.sqrt z.val.x * 4⁻¹ * (2 * Real.sqrt z.val.x) =
              Real.sqrt z.val.x * Real.sqrt z.val.x := by ring
            _ = z.val.x := hsq
        · change (z.val.b / (1 + Real.sqrt z.val.x / 2)) *
              (1 + 2 * Real.sqrt z.val.x * 4⁻¹) = z.val.b
          have hd : 1 + 2 * Real.sqrt z.val.x * 4⁻¹ = 1 + Real.sqrt z.val.x / 2 := by ring
          rw [hd, div_mul_cancel₀ _ hs_pos.ne']
      exact (congr_arg (· ⊔ 0) hval).trans (sup_eq_left.mpr z.val_nonneg)
  · rw [UnitIntervalPseudoMV.le_def, UnitIntervalPseudoMV.val_pMul, sub_unit_add_self] at hzy
    have hyz : (⟨y.val.x * 4⁻¹ * y.val.x,
        mul_pos (mul_pos y.val.hx (by norm_num)) y.val.hx,
        y.val.b * (1 + y.val.x * 4⁻¹)⟩ : PosAff2) ≤ z.val := le_sup_left.trans hzy
    rw [UnitIntervalPseudoMV.le_def]
    have hhalf_lt {t r₀ : ℝ} (hr₀ : 0 ≤ r₀) (ht : t * 4⁻¹ * t < r₀ * r₀) : t < 2 * r₀ := by
      by_contra hge
      have hm := mul_self_le_mul_self hr₀ (by linarith : r₀ ≤ t / 2)
      linarith [show (t / 2) * (t / 2) = t * 4⁻¹ * t by ring]
    have hhalf_eq {t r₀ : ℝ} (ht0 : 0 ≤ t) (hr₀ : 0 ≤ r₀) (ht : t * 4⁻¹ * t = r₀ * r₀) :
        t = 2 * r₀ := by
      refine le_antisymm (by
        by_contra hgt
        have hm := mul_self_lt_mul_self hr₀ (by linarith : r₀ < t / 2)
        linarith [show (t / 2) * (t / 2) = t * 4⁻¹ * t by ring]) (by
        by_contra hlt
        have hm := mul_self_lt_mul_self (by linarith) (by linarith : t / 2 < r₀)
        linarith [show (t / 2) * (t / 2) = t * 4⁻¹ * t by ring])
    by_cases hz : z = 0
    · subst hz
      rw [val_weakRoot_zero]
      rcases hyz with hlt | ⟨heq, hble⟩
      · exact Or.inl (by
          change y.val.x < 2
          have hlt' : y.val.x * 4⁻¹ * y.val.x < 1 * 1 := by simpa [zero_x] using hlt
          linarith [hhalf_lt zero_le_one hlt'])
      · have hy2 : y.val.x = 2 := by
          have heq' : y.val.x * 4⁻¹ * y.val.x = 1 * 1 := by simpa [zero_x] using heq
          linarith [hhalf_eq y.val.hx.le zero_le_one heq']
        refine Or.inr ⟨hy2, ?_⟩
        have hble' : y.val.b * (1 + y.val.x * 4⁻¹) ≤ 0 := by simpa [zero_b] using hble
        rw [hy2] at hble'
        change y.val.b ≤ 0; linarith
    · rw [val_weakRoot_of_ne_zero hz]
      have hsq : Real.sqrt z.val.x * Real.sqrt z.val.x = z.val.x :=
        Real.mul_self_sqrt z.val.hx.le
      have hs0 : 0 ≤ Real.sqrt z.val.x := Real.sqrt_nonneg z.val.x
      rcases hyz with hlt | ⟨heq, hble⟩
      · exact Or.inl (hhalf_lt hs0 (by dsimp only at hlt; linarith))
      · have hy_eq : y.val.x = 2 * Real.sqrt z.val.x :=
          hhalf_eq y.val.hx.le hs0 (by dsimp only at heq; linarith)
        refine Or.inr ⟨hy_eq, ?_⟩
        change y.val.b ≤ z.val.b / (1 + Real.sqrt z.val.x / 2)
        rw [le_div_iff₀ (by linarith)]
        have hble' : y.val.b * (1 + y.val.x * 4⁻¹) ≤ z.val.b := hble
        have hd : 1 + y.val.x * 4⁻¹ = 1 + Real.sqrt z.val.x / 2 := by rw [hy_eq]; ring
        rwa [hd] at hble'

/-- `UnitIntervalPseudoMV PosAff2 unit` is not symmetric (`pNegL w ≠ pNegR w` at `w = (1, 1)`). -/
theorem not_isSymmetricPseudoMV_unitInterval :
    ¬ IsSymmetricPseudoMV (UnitIntervalPseudoMV PosAff2 unit) := by
  intro hsym
  let w : UnitIntervalPseudoMV PosAff2 unit :=
    ⟨⟨1, one_pos, 1⟩, Or.inr ⟨rfl, by rw [zero_b]; norm_num⟩,
      Or.inl (by change (1 : ℝ) < 4; norm_num)⟩
  have hw := congr_arg (fun z ↦ z.val.b) (PseudoMVAlgebra.isSymmetricPseudoMV_iff.mp hsym w)
  rw [UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_pNegR, sub_eq_add_neg] at hw
  change ((0 : ℝ) + 4 * (-1⁻¹ * 1)) = (-1⁻¹ * 1 + 1⁻¹ * 0) at hw
  norm_num at hw

/-- `UnitIntervalPseudoMV PosAff2 unit` admits no square root (`¬ HasSquareRoot`). -/
theorem not_hasSquareRoot_unitInterval :
    ¬ HasSquareRoot (UnitIntervalPseudoMV PosAff2 unit) :=
  fun h ↦ not_isSymmetricPseudoMV_unitInterval (PseudoMVAlgebra.HasSquareRoot.isSymmetricPseudoMV h)

/-- `PosAff2.weakRoot` is a weak square root that is not a square root (`¬ IsSquareRoot`). -/
theorem not_isSquareRoot_weakRoot : ¬ IsSquareRoot weakRoot :=
  fun hr ↦ not_hasSquareRoot_unitInterval ⟨weakRoot, hr⟩

end PosAff2

/-- Separation witness: there exists a nontrivial pseudo MV-algebra `M` and a map `r : M → M`
satisfying `IsWeakSquareRoot r` but `¬ IsSquareRoot r`. -/
theorem PseudoMVAlgebra.exists_nontrivial_isWeakSquareRoot_not_isSquareRoot :
    ∃ (M : Type) (_ : PseudoMVAlgebra M) (_ : Nontrivial M) (r : M → M)
      (_ : IsWeakSquareRoot r), ¬ IsSquareRoot r :=
  ⟨UnitIntervalPseudoMV PosAff2 PosAff2.unit, inferInstance, inferInstance, PosAff2.weakRoot,
    PosAff2.isWeakSquareRoot_weakRoot, PosAff2.not_isSquareRoot_weakRoot⟩

/-- Separation witness: there exists a nontrivial pseudo MV-algebra `M` satisfying
`HasWeakSquareRoot M` that fails `HasSquareRoot M`. -/
theorem PseudoMVAlgebra.exists_nontrivial_hasWeakSquareRoot_not_hasSquareRoot :
    ∃ (M : Type) (_ : PseudoMVAlgebra M) (_ : Nontrivial M) (_ : HasWeakSquareRoot M),
      ¬ HasSquareRoot M :=
  ⟨UnitIntervalPseudoMV PosAff2 PosAff2.unit, inferInstance, inferInstance,
    ⟨PosAff2.weakRoot, PosAff2.isWeakSquareRoot_weakRoot⟩, PosAff2.not_hasSquareRoot_unitInterval⟩

end WeakSquareRootSeparationWitness
