module

public import PaperLib.RingTheory.Jacobson.Quotient
public import PaperLib.RingTheory.Nilpotent.Levitzki
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Pi.Units

/-!
# Nil Ideals, Unit Reflection, and Product Quotient Isomorphisms

This module develops basic theory for nil ideals `Ideal.IsNil N`: inclusion of two-sided nil
ideals in the Jacobson radical `Ring.jacobson R`, unit reflection across `R ⧸ N`, explicit
unit-group decomposition `Rˣ ≃ (R ⧸ N)ˣ × N`, unit cardinality identities, finite-product nil
ideals `Ideal.pi N`, and the canonical quotient isomorphism
`((∀ i, R i) ⧸ Ideal.pi N) ≃+* ∀ i, R i ⧸ N i`, together with a concrete `[Nontrivial]` witness
on `ZMod 27`.

## Main declarations

* `Ideal.IsNil`, `Ideal.isNil_def`, `Ideal.isNil_iff`, `Ideal.isNil_bot`, `Ideal.IsNil.mono`,
  `Ideal.IsNil.of_isNilpotent`: nil ideals in unital semirings.
* `Ideal.IsNil.le_jacobson`, `Ideal.IsNil.isUnit_quotient_mk_iff`, `Ideal.IsNil.isUnit_coset_iff`,
  `Ideal.IsNil.unitsEquivProd`, `Ideal.IsNil.unitsEquivProd_apply`,
  `Ideal.IsNil.coe_unitsEquivProd_symm_apply`, `Ideal.IsNil.card_units_eq_mul_card_quotient`:
  Jacobson inclusion, unit lifting/reflection, unit-group decomposition, and unit cardinality
  modulo two-sided nil ideals over associative rings.
* `Pi.isNil_pi`, `Pi.quotientPiRingEquiv`, `Pi.quotientPiRingEquiv_apply`,
  `Pi.isUnit_quotient_pi_iff`, `Pi.card_units_of_isNil`: finite direct products of rings modulo
  nil ideals.
* `Ideal.span_three_zmod_27_sq_ne_bot`, `Ideal.span_three_zmod_27_cube_eq_bot`,
  `Ideal.isNil_span_three_zmod_27`, `Ideal.zmod_27_nil_units_witness`:
  concrete `[Nontrivial]` nil-ideal and unit-count witnesses on `ZMod 27`.

## References

* Fernanda D. de Melo Hernández, Cesar A. Hernández Melo, Horacio Tapia-Recillas, *About
  quadratic residues in a class of rings*, arXiv:2207.04002 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Ideal

/-! ### Nil ideals in semirings -/

section Semiring

variable {R : Type*} [Semiring R]

/-- A left (or two-sided) ideal `N` of a semiring `R` is nil (`Ideal.IsNil N`) if every element
of `N` is nilpotent. -/
def IsNil (N : Ideal R) : Prop :=
  ∀ x ∈ N, IsNilpotent x

/-- Definitional expansion of `Ideal.IsNil N`. -/
theorem isNil_def (N : Ideal R) : N.IsNil = (∀ x ∈ N, IsNilpotent x) := by
  rfl

/-- Membership characterization of `Ideal.IsNil N`. -/
@[simp, grind =]
theorem isNil_iff {N : Ideal R} : N.IsNil ↔ ∀ x ∈ N, IsNilpotent x := by
  rfl

/-- The zero ideal `⊥` is nil. -/
theorem isNil_bot : (⊥ : Ideal R).IsNil := fun _ hx ↦
  mem_bot.mp hx ▸ IsNilpotent.zero

/-- Monotonicity of `Ideal.IsNil` under ideal inclusion: every subideal of a nil ideal is nil. -/
theorem IsNil.mono {M N : Ideal R} (hMN : M ≤ N) (hN : N.IsNil) : M.IsNil := fun x hx ↦
  hN x (hMN hx)

/-- Every nilpotent ideal is nil. -/
theorem IsNil.of_isNilpotent {N : Ideal R} (hN : IsNilpotent N) : N.IsNil :=
  fun _ hx ↦ (IsLocallyNilpotent.of_isNilpotent hN).isNilpotent_of_mem hx

end Semiring

/-! ### Jacobson inclusion and unit lifting over associative rings -/

section RingUnits

variable {R : Type*} [Ring R] {N : Ideal R} [N.IsTwoSided]

/-- Every two-sided nil ideal `N` of an associative ring `R` is contained in the Jacobson radical
`Ring.jacobson R`. -/
theorem IsNil.le_jacobson (hN : N.IsNil) : N ≤ Ring.jacobson R :=
  (Ring.le_upperNilradical_iff.mpr hN).trans (Ring.upperNilradical_le_jacobson R)

/-- Over an associative ring `R`, for any two-sided nil ideal `N`, the residue class
`Ideal.Quotient.mk N x` is a unit in `R ⧸ N` if and only if `x` is a unit in `R`. -/
theorem IsNil.isUnit_quotient_mk_iff (hN : N.IsNil) {x : R} :
    IsUnit (Ideal.Quotient.mk N x) ↔ IsUnit x :=
  Ring.isUnit_quotient_mk_iff_of_le_jacobson hN.le_jacobson

/-- Over an associative ring `R`, for any two-sided nil ideal `N`, the residue class
`Ideal.Quotient.mk N f` is a unit in `R ⧸ N` if and only if every element `g` in the coset of `f`
modulo `N` is a unit in `R`. -/
theorem IsNil.isUnit_coset_iff (hN : N.IsNil) {f : R} :
    IsUnit (Ideal.Quotient.mk N f) ↔
      ∀ g : R, Ideal.Quotient.mk N g = Ideal.Quotient.mk N f → IsUnit g :=
  ⟨fun hf _ hg ↦ hN.isUnit_quotient_mk_iff.mp (hg ▸ hf),
   fun h ↦ hN.isUnit_quotient_mk_iff.mpr (h f rfl)⟩

/-- Explicit equivalence `Rˣ ≃ (R ⧸ N)ˣ × N` decomposing units of an associative ring `R` modulo
a two-sided nil ideal `N` via `Ideal.Quotient.mk N` and `Quotient.out`. -/
noncomputable def IsNil.unitsEquivProd (hN : N.IsNil) : Rˣ ≃ (R ⧸ N)ˣ × N where
  toFun u :=
    (Units.map (Ideal.Quotient.mk N : R →+* R ⧸ N) u,
      ⟨(u : R) - (Ideal.Quotient.mk N (u : R)).out,
        Ideal.Quotient.eq.mp (Quotient.out_eq' _).symm⟩)
  invFun p :=
    have hu : IsUnit ((p.1 : R ⧸ N).out + (p.2 : R)) := by
      have hp : Ideal.Quotient.mk N (p.1 : R ⧸ N).out = (p.1 : R ⧸ N) := Quotient.out_eq' _
      rw [← hN.isUnit_quotient_mk_iff, map_add, hp,
        Ideal.Quotient.eq_zero_iff_mem.mpr p.2.property, add_zero]
      exact p.1.isUnit
    hu.unit
  left_inv u := Units.ext (add_sub_cancel _ _)
  right_inv p := by
    have hp : Ideal.Quotient.mk N (p.1 : R ⧸ N).out = (p.1 : R ⧸ N) := Quotient.out_eq' _
    ext
    · simp [hp, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.property]
    · simp [hp, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.property]

/-- Evaluation of `Ideal.IsNil.unitsEquivProd` on a unit `u : Rˣ`. -/
@[simp]
theorem IsNil.unitsEquivProd_apply (hN : N.IsNil) (u : Rˣ) :
    hN.unitsEquivProd u =
      (Units.map (Ideal.Quotient.mk N : R →+* R ⧸ N) u,
        ⟨(u : R) - (Ideal.Quotient.mk N (u : R)).out,
          Ideal.Quotient.eq.mp (Quotient.out_eq' _).symm⟩) := by
  rfl

/-- Underlying ring element of the inverse of `Ideal.IsNil.unitsEquivProd`. -/
@[simp]
theorem IsNil.coe_unitsEquivProd_symm_apply (hN : N.IsNil) (q : (R ⧸ N)ˣ) (n : N) :
    ((hN.unitsEquivProd.symm (q, n) : Rˣ) : R) = (q : R ⧸ N).out + (n : R) := by
  rfl

/-- For any two-sided nil ideal `N` of an associative ring `R`,
`Nat.card Rˣ = Nat.card N * Nat.card (R ⧸ N)ˣ`. -/
theorem IsNil.card_units_eq_mul_card_quotient (hN : N.IsNil) :
    Nat.card Rˣ = Nat.card N * Nat.card (R ⧸ N)ˣ := by
  rw [Nat.card_congr hN.unitsEquivProd, Nat.card_prod, mul_comm]

end RingUnits

end Ideal

/-! ### Direct products modulo nil ideals -/

namespace Pi

/-- For a finite family of ideals `N : ∀ i, Ideal (R i)`, the product ideal `Ideal.pi N` is nil
if and only if each `N i` is nil. -/
theorem isNil_pi {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Semiring (R i)]
    {N : ∀ i, Ideal (R i)} :
    (Ideal.pi N).IsNil ↔ ∀ i, (N i).IsNil := by
  classical
  refine ⟨fun h i x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hs : Pi.single i x ∈ Ideal.pi N := by
      intro j
      by_cases hij : j = i
      · subst hij
        simpa using hx
      · simp [hij]
    obtain ⟨m, hm⟩ := h (Pi.single i x) hs
    refine ⟨m, ?_⟩
    simpa using congr_fun hm i
  · let _ := Fintype.ofFinite ι
    let f : ι → ℕ := fun i ↦ (h i (x i) (hx i)).choose
    let M : ℕ := Finset.univ.sup f
    refine ⟨M, funext fun i ↦ ?_⟩
    have hle : f i ≤ M := Finset.le_sup (Finset.mem_univ i)
    rw [Pi.pow_apply, Pi.zero_apply, ← Nat.add_sub_of_le hle, pow_add,
      (h i (x i) (hx i)).choose_spec, zero_mul]

/-- Canonical ring isomorphism `((∀ i, R i) ⧸ Ideal.pi N) ≃+* ∀ i, R i ⧸ N i` for a family of
two-sided ideals `N i`. -/
noncomputable def quotientPiRingEquiv {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    (N : ∀ i, Ideal (R i)) [∀ i, (N i).IsTwoSided] :
    ((∀ i, R i) ⧸ Ideal.pi N) ≃+* ∀ i, R i ⧸ N i :=
  let φ : (∀ i, R i) ⧸ Ideal.pi N →+* ∀ i, R i ⧸ N i :=
    Ideal.Quotient.lift (Ideal.pi N)
      (RingHom.pi fun i ↦ (Ideal.Quotient.mk (N i)).comp (Pi.evalRingHom R i))
      fun _ hx ↦ funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hx i)
  { toFun := φ
    invFun := fun q ↦ Ideal.Quotient.mk (Ideal.pi N) (fun i ↦ (q i).out)
    left_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        apply Ideal.Quotient.eq.2
        intro i
        exact Ideal.Quotient.eq.mp (Quotient.out_eq' _)
    right_inv := fun q ↦ funext fun i ↦ Quotient.out_eq' (q i)
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

/-- Evaluation of `Pi.quotientPiRingEquiv` on a quotient residue class. -/
@[simp]
theorem quotientPiRingEquiv_apply {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    (N : ∀ i, Ideal (R i)) [∀ i, (N i).IsTwoSided] (x : ∀ i, R i) :
    Pi.quotientPiRingEquiv N (Ideal.Quotient.mk (Ideal.pi N) x) =
      fun i ↦ Ideal.Quotient.mk (N i) (x i) := by
  rfl

/-- Over a finite family of associative rings `R i` with two-sided nil ideals `N i`, an element
`x` has invertible residue class modulo `Ideal.pi N` if and only if each `x i` is a unit. -/
theorem isUnit_quotient_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Ring (R i)]
    {N : ∀ i, Ideal (R i)} [∀ i, (N i).IsTwoSided] (hN : ∀ i, (N i).IsNil)
    {x : ∀ i, R i} :
    IsUnit (Ideal.Quotient.mk (Ideal.pi N) x) ↔ ∀ i, IsUnit (x i) := by
  rw [(isNil_pi.mpr hN).isUnit_quotient_mk_iff, Pi.isUnit_iff]

/-- Multiplicativity of unit cardinalities over a finite product of associative rings modulo
two-sided nil ideals `N i`. -/
theorem card_units_of_isNil {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, Ring (R i)]
    {N : ∀ i, Ideal (R i)} [∀ i, (N i).IsTwoSided] (hN : ∀ i, (N i).IsNil) :
    Nat.card (∀ i, R i)ˣ = ∏ i, Nat.card (N i) * Nat.card (R i ⧸ N i)ˣ := by
  rw [Nat.card_congr (MulEquiv.piUnits : (∀ i, R i)ˣ ≃* ∀ i, (R i)ˣ).toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ (hN i).card_units_eq_mul_card_quotient

end Pi

/-! ### Concrete `[Nontrivial]` witness on `ZMod 27` -/

namespace Ideal

/-- In `ZMod 27`, the square of `N = Ideal.span {(3 : ZMod 27)}` is nonzero (`N ^ 2 ≠ ⊥`). -/
theorem span_three_zmod_27_sq_ne_bot :
    Ideal.span {(3 : ZMod 27)} ^ 2 ≠ ⊥ := by
  intro hbot
  have hmem : (9 : ZMod 27) ∈ Ideal.span {(3 : ZMod 27)} ^ 2 := by
    have h3 : (3 : ZMod 27) ∈ Ideal.span {(3 : ZMod 27)} := Ideal.mem_span_singleton_self _
    have h9 : (9 : ZMod 27) = 3 * 3 := by decide
    rw [h9, sq]
    exact Ideal.mul_mem_mul h3 h3
  rw [hbot, Ideal.mem_bot] at hmem
  exact (by decide : (9 : ZMod 27) ≠ 0) hmem

/-- In `ZMod 27`, the cube of `N = Ideal.span {(3 : ZMod 27)}` is zero (`N ^ 3 = ⊥`). -/
theorem span_three_zmod_27_cube_eq_bot :
    Ideal.span {(3 : ZMod 27)} ^ 3 = ⊥ := by
  rw [Ideal.span_singleton_pow, (by decide : (3 : ZMod 27) ^ 3 = 0),
    Ideal.span_singleton_eq_bot.mpr rfl]

/-- In `ZMod 27`, `Ideal.span {(3 : ZMod 27)}` is a nil ideal. -/
theorem isNil_span_three_zmod_27 :
    (Ideal.span {(3 : ZMod 27)}).IsNil :=
  Ideal.IsNil.of_isNilpotent
    ⟨3, by rw [Ideal.zero_eq_bot]; exact Ideal.span_three_zmod_27_cube_eq_bot⟩

/-- Concrete `[Nontrivial]` nil-ideal witness on `ZMod 27`: `N = Ideal.span {(3 : ZMod 27)}`
satisfies `N.IsNil`, `N ^ 2 ≠ ⊥`, `N ^ 3 = ⊥`, `Nat.card N = 9`, `Nat.card (ZMod 27)ˣ = 18`, and
`Nat.card (ZMod 27 ⧸ N)ˣ = 2`. -/
theorem zmod_27_nil_units_witness :
    let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
    Nontrivial (ZMod 27) ∧
    N.IsNil ∧
    N ^ 2 ≠ ⊥ ∧
    N ^ 3 = ⊥ ∧
    Nat.card N = 9 ∧
    Nat.card (ZMod 27)ˣ = 18 ∧
    Nat.card (ZMod 27 ⧸ N)ˣ = 2 := by
  dsimp only
  let N : Ideal (ZMod 27) := Ideal.span {(3 : ZMod 27)}
  have hN_card : Nat.card N = 9 := by
    rw [Nat.subtype_card
      (Finset.univ.filter (fun x : ZMod 27 ↦ ∃ k : ZMod 27, k * 3 = x))
      (fun x ↦ by simp [N, Ideal.mem_span_singleton'])]
    decide
  have hU_card : Nat.card (ZMod 27)ˣ = 18 := by
    let e : (ZMod 27)ˣ ≃ {x : ZMod 27 // IsUnit x} :=
      { toFun := fun u ↦ ⟨u, u.isUnit⟩
        invFun := fun x ↦ x.property.unit
        left_inv := fun u ↦ Units.ext rfl
        right_inv := fun x ↦ Subtype.ext rfl }
    rw [Nat.card_congr e,
      Nat.subtype_card (Finset.univ.filter (fun x : ZMod 27 ↦ IsUnit x)) (by simp)]
    decide
  have hQ_card : Nat.card (ZMod 27 ⧸ N)ˣ = 2 := by
    have hmul := isNil_span_three_zmod_27.card_units_eq_mul_card_quotient
    change Nat.card (ZMod 27)ˣ = Nat.card N * Nat.card (ZMod 27 ⧸ N)ˣ at hmul
    rw [hN_card, hU_card] at hmul
    omega
  exact ⟨⟨⟨0, 1, by decide⟩⟩, isNil_span_three_zmod_27, span_three_zmod_27_sq_ne_bot,
    span_three_zmod_27_cube_eq_bot, hN_card, hU_card, hQ_card⟩

end Ideal
