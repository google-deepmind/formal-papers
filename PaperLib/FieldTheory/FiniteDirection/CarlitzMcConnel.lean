module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.FiniteDirection.Defs

import PaperLib.FieldTheory.FiniteDirection.Theorem

/-!
# Yip's Permutation Rigidity and the Carlitz--McConnel Theorem

This module builds on the BBBSSz (1999) and Ball (2003) Direction Theorem and Ore's
$p$-linearized polynomial theory to establish Yip's (2024) permutation rigidity theorem and the
classical Carlitz (1960) and McConnel (1963) theorem on functions over finite fields whose
determined directions lie in a multiplicative subgroup of $d$-th powers:

1. **Nonzero-inversion set and multiplicative power subgroup (`FiniteField.nonzeroInvSet`,
   `FiniteField.powSet`)**: for any field `F` and `A : Set F`, `nonzeroInvSet A` is the set
   `{x : F | x ≠ 0 ∧ x⁻¹ ∈ A}` (faithfully excluding `0⁻¹ = 0`), and `powSet F d` is the
   multiplicative subgroup `{x ^ d | x ≠ 0}` of nonzero `d`-th powers, with basic algebraic,
   pointwise-product, and finite-field cardinality APIs.
2. **Additive maps and $p$-linearized polynomials
   (`FiniteField.exists_pLinearized_poly_of_addMonoidHom`)**: over a finite field `F` of
   characteristic `p` and cardinality `q`, every additive map `L : F →+ F` is represented by a
   $p$-linearized polynomial `P : Polynomial F` of degree at most `q / p`.
3. **BBBSSz--Ball affine-polynomial direction theorem
   (`FiniteField.exists_addMonoidHom_add_const_of_ncard_directionSet_le`,
   `FiniteField.exists_addMonoidHom_add_const_of_ncard_directionSet_le_div`,
   `FiniteField.exists_linearized_poly_add_const_of_ncard_directionSet_le`)**: any function
   `f : F → F` determining at most `(q + 1) / 2` directions is an affine translate `L x + b` of an
   additive map (equivalently, of a $p$-linearized polynomial of degree at most `q / p`).
4. **Yip's permutation rigidity theorem
   (`FiniteField.exists_const_add_mul_pow_char_of_bijective`)**: any bijection `f : F → F` with
   `|(directionSet f)⁻¹ ∪ (directionSet f)⁻¹ * (directionSet f) * (directionSet f)⁻¹| ≤ (q + 1) / 2`
   has the form `f x = a * x ^ (p ^ k) + b`.
5. **The Carlitz--McConnel theorem
   (`FiniteField.exists_const_add_mul_pow_char_of_directionSet_subset_powSet`)**: if `1 < d` divides
   `q - 1` and `directionSet f ⊆ powSet F d`, then `f x = a + b * x ^ (p ^ k)`.
6. **Concrete non-vacuity and sharpness witnesses
   (`FiniteField.witness_carlitzMcConnel_galoisField_three_two`,
   `FiniteField.witness_cube_zmod_five`)**: positive witness `x ↦ x ^ 3` on `GaloisField 3 2`
   with `d = 2`, and sharpness counterexample `x ↦ x ^ 3` on `ZMod 5` where the direction set has
   cardinality `4 = (5 + 1) / 2 + 1`.

## Main declarations

* `FiniteField.nonzeroInvSet`: nonzero multiplicative inverses of elements of `A : Set F`.
* `FiniteField.powSet`: nonzero `d`-th powers `{x ^ d | x ≠ 0}` in a field `F`.
* `FiniteField.exists_pLinearized_poly_of_addMonoidHom`: representation of `L : F →+ F` by a
  `ringChar F`-linearized polynomial of degree at most `Nat.card F / ringChar F`.
* `FiniteField.exists_addMonoidHom_add_const_of_ncard_directionSet_le`,
  `FiniteField.exists_addMonoidHom_add_const_of_ncard_directionSet_le_div`,
  `FiniteField.exists_linearized_poly_add_const_of_ncard_directionSet_le`: BBBSSz + Ball
  affine-additive and linearized-polynomial characterizations for
  `(directionSet f).ncard ≤ (Nat.card F + 1) / 2`.
* `FiniteField.exists_const_add_mul_pow_char_of_bijective`: Yip's (2024) Theorem 1.2 on
  permutations with small `(D_f)⁻¹ ∪ (D_f)⁻¹ D_f (D_f)⁻¹`.
* `FiniteField.exists_const_add_mul_pow_char_of_directionSet_subset_powSet`: Carlitz (1960) and
  McConnel (1963) theorem.
* `FiniteField.witness_carlitzMcConnel_galoisField_three_two`,
  `FiniteField.witness_cube_zmod_five`: non-vacuity and sharpness witnesses.

## References

* Bence Csajbók, *Extending a result of Carlitz and McConnel to polynomials which are not
  permutations*, arXiv:2409.04045 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace FiniteField

/-! ### 1. Nonzero-Inversion Set and Multiplicative Power Subgroup -/

section NonzeroInvSet

variable {F : Type*} [Field F]

/-- The set of nonzero multiplicative inverses of nonzero elements of `A : Set F`, faithfully
excluding `0⁻¹ = 0`. -/
@[expose]
def nonzeroInvSet (A : Set F) : Set F :=
  {x : F | x ≠ 0 ∧ x⁻¹ ∈ A}

/-- Definitional unfolding of `FiniteField.nonzeroInvSet`. -/
theorem nonzeroInvSet_def (A : Set F) :
    nonzeroInvSet A = {x : F | x ≠ 0 ∧ x⁻¹ ∈ A} := rfl

/-- Membership in `FiniteField.nonzeroInvSet A`. -/
@[simp, grind =]
theorem mem_nonzeroInvSet {A : Set F} {x : F} :
    x ∈ nonzeroInvSet A ↔ x ≠ 0 ∧ x⁻¹ ∈ A := Iff.rfl

/-- `FiniteField.nonzeroInvSet A` is the image of `A \ {0}` under multiplicative inversion. -/
theorem nonzeroInvSet_eq_image (A : Set F) :
    nonzeroInvSet A = Inv.inv '' (A \ {0}) := by
  ext x
  simp only [mem_nonzeroInvSet, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx0, hxA⟩
    exact ⟨x⁻¹, ⟨hxA, inv_ne_zero hx0⟩, inv_inv x⟩
  · rintro ⟨y, ⟨hyA, hy0⟩, rfl⟩
    exact ⟨inv_ne_zero hy0, by simpa using hyA⟩

/-- `0` never belongs to `FiniteField.nonzeroInvSet A`. -/
theorem zero_notMem_nonzeroInvSet (A : Set F) : (0 : F) ∉ nonzeroInvSet A :=
  fun h ↦ h.1 rfl

/-- Monotonicity of `FiniteField.nonzeroInvSet`. -/
theorem nonzeroInvSet_mono {A B : Set F} (h : A ⊆ B) :
    nonzeroInvSet A ⊆ nonzeroInvSet B :=
  fun _ hx ↦ ⟨hx.1, h hx.2⟩

/-- Inserting `0` into `A` does not change `FiniteField.nonzeroInvSet A`. -/
@[simp]
theorem nonzeroInvSet_insert_zero (A : Set F) :
    nonzeroInvSet (insert 0 A) = nonzeroInvSet A := by
  ext x
  simp only [mem_nonzeroInvSet, Set.mem_insert_iff]
  constructor
  · rintro ⟨hx0, h0 | hxA⟩
    · exact absurd h0 (inv_ne_zero hx0)
    · exact ⟨hx0, hxA⟩
  · rintro ⟨hx0, hxA⟩
    exact ⟨hx0, Or.inr hxA⟩

/-- Applying `FiniteField.nonzeroInvSet` twice recovers `A \ {0}`. -/
theorem nonzeroInvSet_nonzeroInvSet (A : Set F) :
    nonzeroInvSet (nonzeroInvSet A) = A \ {0} := by
  ext x
  simp only [mem_nonzeroInvSet, Set.mem_sdiff, Set.mem_singleton_iff, inv_inv]
  exact ⟨fun ⟨hx0, _, hxA⟩ ↦ ⟨hxA, hx0⟩, fun ⟨hxA, hx0⟩ ↦ ⟨hx0, inv_ne_zero hx0, hxA⟩⟩

/-- For `x ≠ 0`, `x⁻¹ ∈ nonzeroInvSet A` holds iff `x ∈ A`. -/
theorem inv_mem_nonzeroInvSet_iff {A : Set F} {x : F} (hx : x ≠ 0) :
    x⁻¹ ∈ nonzeroInvSet A ↔ x ∈ A := by
  simp [inv_ne_zero hx]

/-- The cardinality of `nonzeroInvSet A` equals `(A \ {0}).ncard`. -/
theorem ncard_nonzeroInvSet (A : Set F) :
    (nonzeroInvSet A).ncard = (A \ {0}).ncard := by
  rw [nonzeroInvSet_eq_image]
  exact Set.ncard_image_of_injective (A \ {0}) inv_injective

/-- When `0 ∉ A`, `(nonzeroInvSet A).ncard = A.ncard`. -/
theorem ncard_nonzeroInvSet_of_zero_notMem {A : Set F} (h0 : (0 : F) ∉ A) :
    (nonzeroInvSet A).ncard = A.ncard := by
  rw [ncard_nonzeroInvSet, Set.sdiff_singleton_eq_self h0]

/-- If `A` contains a nonzero element, then `1 ∈ nonzeroInvSet A * A`. -/
theorem one_mem_nonzeroInvSet_mul {A : Set F} (hA : ∃ a ∈ A, a ≠ 0) :
    (1 : F) ∈ nonzeroInvSet A * A := by
  obtain ⟨a, haA, ha0⟩ := hA
  refine Set.mem_mul.mpr ⟨a⁻¹, ?_, a, haA, inv_mul_cancel₀ ha0⟩
  exact (inv_mem_nonzeroInvSet_iff ha0).mpr haA

/-- Every element of `nonzeroInvSet A` lies in `nonzeroInvSet A * A * nonzeroInvSet A`. -/
theorem nonzeroInvSet_subset_nonzeroInvSet_mul_self (A : Set F) :
    nonzeroInvSet A ⊆ nonzeroInvSet A * A * nonzeroInvSet A := by
  intro x hx
  refine Set.mem_mul.mpr ⟨x * x⁻¹, ?_, x, hx, ?_⟩
  · exact Set.mem_mul.mpr ⟨x, hx, x⁻¹, hx.2, rfl⟩
  · rw [mul_inv_cancel₀ hx.1, one_mul]

section Finite

variable [Finite F]

/-- If `A` contains a nonzero element, then `A.ncard ≤ (nonzeroInvSet A * A).ncard`. -/
theorem ncard_le_ncard_nonzeroInvSet_mul {A : Set F} (hA : ∃ a ∈ A, a ≠ 0) :
    A.ncard ≤ (nonzeroInvSet A * A).ncard := by
  obtain ⟨a, haA, ha0⟩ := hA
  have hinv : a⁻¹ ∈ nonzeroInvSet A := (inv_mem_nonzeroInvSet_iff ha0).mpr haA
  have hle : ((fun x : F ↦ a⁻¹ * x) '' A).ncard ≤ (nonzeroInvSet A * A).ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨x, hxA, rfl⟩
    exact Set.mem_mul.mpr ⟨a⁻¹, hinv, x, hxA, rfl⟩
  rwa [Set.ncard_image_of_injective A (mul_right_injective₀ (inv_ne_zero ha0))] at hle

/-- `(nonzeroInvSet A * A).ncard ≤ (nonzeroInvSet A * A * nonzeroInvSet A).ncard`. -/
theorem ncard_mul_le_ncard_mul_nonzeroInvSet (A : Set F) :
    (nonzeroInvSet A * A).ncard ≤ (nonzeroInvSet A * A * nonzeroInvSet A).ncard := by
  by_cases hne : (nonzeroInvSet A).Nonempty
  · obtain ⟨c, hc⟩ := hne
    have hle : ((fun x : F ↦ x * c) '' (nonzeroInvSet A * A)).ncard ≤
        (nonzeroInvSet A * A * nonzeroInvSet A).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨x, hx, rfl⟩
      exact Set.mem_mul.mpr ⟨x, hx, c, hc, rfl⟩
    rwa [Set.ncard_image_of_injective _ (mul_left_injective₀ hc.1)] at hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_mul, Set.ncard_empty]
    exact Nat.zero_le _

end Finite

end NonzeroInvSet

section PowSet

/-- The set `{x ^ d | x : F, x ≠ 0}` of nonzero `d`-th powers in a field `F`. -/
@[expose]
def powSet (F : Type*) [Field F] (d : ℕ) : Set F :=
  {y : F | ∃ x : F, x ≠ 0 ∧ x ^ d = y}

/-- Definitional unfolding of `FiniteField.powSet`. -/
theorem powSet_def (F : Type*) [Field F] (d : ℕ) :
    powSet F d = {y : F | ∃ x : F, x ≠ 0 ∧ x ^ d = y} := rfl

/-- Membership in `FiniteField.powSet F d`. -/
@[simp, grind =]
theorem mem_powSet {F : Type*} [Field F] {d : ℕ} {y : F} :
    y ∈ powSet F d ↔ ∃ x : F, x ≠ 0 ∧ x ^ d = y := Iff.rfl

/-- `0` never belongs to `FiniteField.powSet F d`. -/
theorem zero_notMem_powSet {F : Type*} [Field F] {d : ℕ} :
    (0 : F) ∉ powSet F d := by
  rintro ⟨x, hx0, hx⟩
  exact pow_ne_zero d hx0 hx

/-- `1` always belongs to `FiniteField.powSet F d`. -/
theorem one_mem_powSet {F : Type*} [Field F] {d : ℕ} :
    (1 : F) ∈ powSet F d :=
  ⟨1, one_ne_zero, one_pow d⟩

/-- `FiniteField.powSet F d` is closed under multiplicative inversion. -/
theorem inv_mem_powSet {F : Type*} [Field F] {d : ℕ} {y : F}
    (hy : y ∈ powSet F d) : y⁻¹ ∈ powSet F d := by
  obtain ⟨x, hx0, rfl⟩ := hy
  exact ⟨x⁻¹, inv_ne_zero hx0, inv_pow x d⟩

/-- `FiniteField.powSet F d` is closed under multiplication. -/
theorem mul_mem_powSet {F : Type*} [Field F] {d : ℕ} {x y : F}
    (hx : x ∈ powSet F d) (hy : y ∈ powSet F d) : x * y ∈ powSet F d := by
  obtain ⟨u, hu0, rfl⟩ := hx
  obtain ⟨v, hv0, rfl⟩ := hy
  exact ⟨u * v, mul_ne_zero hu0 hv0, mul_pow u v d⟩

/-- `FiniteField.powSet F d` is invariant under `FiniteField.nonzeroInvSet`. -/
@[simp]
theorem nonzeroInvSet_powSet (F : Type*) [Field F] (d : ℕ) :
    nonzeroInvSet (powSet F d) = powSet F d := by
  ext y
  simp only [mem_nonzeroInvSet]
  refine ⟨fun ⟨_, hy⟩ ↦ ?_, fun hy ↦ ⟨fun hy0 ↦ zero_notMem_powSet (hy0 ▸ hy), inv_mem_powSet hy⟩⟩
  simpa using inv_mem_powSet hy

/-- `powSet F d * powSet F d = powSet F d`. -/
theorem powSet_mul_powSet (F : Type*) [Field F] (d : ℕ) :
    powSet F d * powSet F d = powSet F d := by
  ext z
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_powSet hx hy
  · intro hz
    exact ⟨1, one_mem_powSet, z, hz, one_mul z⟩

/-- `powSet F d * insert 0 (powSet F d) = insert 0 (powSet F d)`. -/
theorem powSet_mul_insert_zero (F : Type*) [Field F] (d : ℕ) :
    powSet F d * insert 0 (powSet F d) = insert 0 (powSet F d) := by
  ext z
  simp only [Set.mem_mul, Set.mem_insert_iff]
  constructor
  · rintro ⟨x, _, y, rfl | hy, rfl⟩
    · exact Or.inl (mul_zero x)
    · exact Or.inr (mul_mem_powSet ‹_› hy)
  · rintro (rfl | hz)
    · exact ⟨1, one_mem_powSet, 0, Or.inl rfl, mul_zero 1⟩
    · exact ⟨1, one_mem_powSet, z, Or.inr hz, one_mul z⟩

/-- `nonzeroInvSet (insert 0 (powSet F d)) * insert 0 (powSet F d) = insert 0 (powSet F d)`. -/
theorem nonzeroInvSet_insert_zero_powSet_mul (F : Type*) [Field F] (d : ℕ) :
    nonzeroInvSet (insert 0 (powSet F d)) * insert 0 (powSet F d) = insert 0 (powSet F d) := by
  rw [nonzeroInvSet_insert_zero, nonzeroInvSet_powSet, powSet_mul_insert_zero]

/-- Over a finite field `F` and for `0 < d` dividing `Nat.card F - 1`,
`(powSet F d).ncard = (Nat.card F - 1) / d`. -/
theorem ncard_powSet {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd0 : 0 < d) (hdvd : d ∣ Nat.card F - 1) :
    (powSet F d).ncard = (Nat.card F - 1) / d := by
  let φ : Fˣ →* Fˣ := powMonoidHom d
  have himg : Units.val '' (φ.range : Set Fˣ) = powSet F d := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, MonoidHom.mem_range, mem_powSet, φ,
      powMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨(u : F), u.ne_zero, by simp⟩
    · rintro ⟨x, hx0, rfl⟩
      exact ⟨Units.mk0 x hx0 ^ d, ⟨Units.mk0 x hx0, rfl⟩, by simp⟩
  refine Nat.eq_div_of_mul_eq_left hd0.ne' ?_
  rw [← himg, Set.ncard_image_of_injective _ Units.val_injective,
    ← Nat.card_coe_set_eq (φ.range : Set Fˣ)]
  rw [show Nat.card (φ.range : Set Fˣ) = Nat.card (powMonoidHom d : Fˣ →* Fˣ).range from rfl]
  rw [IsCyclic.card_powMonoidHom_range Fˣ d, Nat.card_units, Nat.gcd_eq_right hdvd,
    Nat.div_mul_cancel hdvd]

/-- Over a finite field `F` and for `1 < d` dividing `Nat.card F - 1`,
`2 * (insert 0 (powSet F d)).ncard ≤ Nat.card F + 1`. -/
theorem ncard_insert_zero_powSet_le {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd1 : 1 < d) (hdvd : d ∣ Nat.card F - 1) :
    2 * (insert 0 (powSet F d)).ncard ≤ Nat.card F + 1 := by
  rw [Set.ncard_insert_of_notMem zero_notMem_powSet (Set.toFinite _),
    ncard_powSet (by omega) hdvd]
  have hdiv : (Nat.card F - 1) / d ≤ (Nat.card F - 1) / 2 :=
    Nat.div_le_div_left (by omega) (by omega)
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega

end PowSet

/-! ### 2. Additive Maps as $p$-Linearized Polynomials over Finite Fields -/

section AdditiveLinearized

/-- Over a finite field `F` of characteristic `p = ringChar F`, every additive map `L : F →+ F`
is induced by evaluation of a `p`-linearized polynomial `P : Polynomial F` of degree at most
`Nat.card F / p`. -/
theorem exists_pLinearized_poly_of_addMonoidHom {F : Type*} [Field F] [Finite F] (L : F →+ F) :
    ∃ P : Polynomial F, P.IsQLinearized (ringChar F) ∧ P.natDegree ≤ Nat.card F / ringChar F ∧
      ∀ x : F, P.eval x = L x := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := ZMod.algebra F p
  set n := Module.finrank (ZMod p) F
  have hn_pos : 0 < n := Module.finrank_pos
  have hcard : Nat.card F = p ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hcard_div : Nat.card F / p = p ^ (n - 1) := by
    rw [hcard, ← Nat.pow_div hn_pos hp.pos, pow_one]
  have hp_lt_card : p ^ (n - 1) < Nat.card F := by
    rw [hcard]
    exact Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hn_pos Nat.one_pos)
  let toZModLin : (F →+ F) → (F →ₗ[ZMod p] F) := fun g ↦
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have h1 : c • x = c.val • x := by
          calc c • x = ((c.val : ℕ) : ZMod p) • x := by rw [ZMod.natCast_zmod_val]
            _ = c.val • x := Nat.cast_smul_eq_nsmul (ZMod p) c.val x
        have h2 : c • g x = c.val • g x := by
          calc c • g x = ((c.val : ℕ) : ZMod p) • g x := by rw [ZMod.natCast_zmod_val]
            _ = c.val • g x := Nat.cast_smul_eq_nsmul (ZMod p) c.val (g x)
        rw [h1, h2, map_nsmul] }
  let polyOf : (Fin n → F) → Polynomial F := fun a ↦
    ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (p ^ (i : ℕ))
  have hpolyOf_lin : ∀ a : Fin n → F, (polyOf a).IsQLinearized p := fun a ↦ by
    refine Finset.sum_induction _ (fun Q : Polynomial F ↦ Q.IsQLinearized p)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) (Polynomial.IsQLinearized.zero p) fun i _ ↦ ?_
    exact Polynomial.IsQLinearized.C_mul_X_pow p (i : ℕ) (a i)
  have hpolyOf_deg : ∀ a : Fin n → F, (polyOf a).natDegree ≤ p ^ (n - 1) := fun a ↦ by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le (a i) (p ^ (i : ℕ))).trans ?_
    exact Nat.pow_le_pow_right hp.pos (Nat.le_pred_of_lt i.isLt)
  let evalAdd : (Fin n → F) → (F →+ F) := fun a ↦
    { toFun := fun x ↦ (polyOf a).eval x
      map_zero' := (hpolyOf_lin a).eval_zero hp.one_lt
      map_add' := fun x y ↦ by
        dsimp only [polyOf]
        have hev : ∀ z : F,
            (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (p ^ (i : ℕ))).eval z =
              ∑ i : Fin n, a i * z ^ (p ^ (i : ℕ)) := fun z ↦ by
          rw [← Polynomial.coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
        rw [hev (x + y), hev x, hev y, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_pow_char_pow, mul_add] }
  let Φ : (Fin n → F) → (F →ₗ[ZMod p] F) := fun a ↦ toZModLin (evalAdd a)
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have heval : ∀ x : F, (polyOf a - polyOf b).eval x = 0 := fun x ↦ by
      have h1 := LinearMap.congr_fun hab x
      change (polyOf a).eval x = (polyOf b).eval x at h1
      rw [Polynomial.eval_sub, h1, sub_self]
    have hQ_zero : polyOf a - polyOf b = 0 := by
      by_contra hne
      have hsub : (Finset.univ : Finset F).val ⊆ (polyOf a - polyOf b).roots := fun x _ ↦
        (Polynomial.mem_roots hne).mpr (heval x)
      have hle : Nat.card F ≤ (polyOf a - polyOf b).roots.card := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        exact Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
      have hdeg_le : (polyOf a - polyOf b).natDegree ≤ p ^ (n - 1) :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hpolyOf_deg a) (hpolyOf_deg b))
      have hroots_le := Polynomial.card_roots' (polyOf a - polyOf b)
      omega
    have hpoly_eq : polyOf a = polyOf b := sub_eq_zero.mp hQ_zero
    ext i
    have hcoeff_eq : ∀ c : Fin n → F, (polyOf c).coeff (p ^ (i : ℕ)) = c i := fun c ↦ by
      dsimp only [polyOf]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : p ^ (j : ℕ) ≠ p ^ (i : ℕ) :=
          fun h ↦ hji (Fin.ext (Nat.pow_right_injective hp.one_lt h))
        simp [hne.symm]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    rw [← hcoeff_eq a, hpoly_eq, hcoeff_eq b]
  let b := Module.finBasis (ZMod p) F
  let e : (Fin n → F) ≃ (F →ₗ[ZMod p] F) := (b.constr (ZMod p)).toEquiv
  let ψ : (Fin n → F) → (Fin n → F) := e.symm ∘ Φ
  have hψ_inj : Function.Injective ψ := e.symm.injective.comp hΦ_inj
  have hψ_surj : Function.Surjective ψ := (Finite.injective_iff_bijective.mp hψ_inj).2
  obtain ⟨a, ha⟩ := hψ_surj (e.symm (toZModLin L))
  have hΦ_eq : Φ a = toZModLin L := e.symm.injective ha
  refine ⟨polyOf a, hpolyOf_lin a, hcard_div ▸ hpolyOf_deg a, fun x ↦ ?_⟩
  exact LinearMap.congr_fun hΦ_eq x

end AdditiveLinearized

/-! ### 3. The BBBSSz (1999) + Ball (2003) Affine-Polynomial Direction Theorem -/

section BBBSSzBall

/-- **BBBSSz (1999) + Ball (2003) Affine Direction Theorem**: over a finite field `F`, any
function `f : F → F` satisfying `2 * (directionSet f).ncard ≤ Nat.card F + 1` is an affine
translate `x ↦ L x + b` of an additive homomorphism `L : F →+ F`. -/
theorem exists_addMonoidHom_add_const_of_ncard_directionSet_le {F : Type*} [Field F] [Finite F]
    {f : F → F} (hle : 2 * (directionSet f).ncard ≤ Nat.card F + 1) :
    ∃ (L : F →+ F) (b : F), ∀ x : F, f x = L x + b := by
  classical
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let _ := ZMod.algebra F p
  obtain ⟨e, he_max, _⟩ := existsUnique_isMaxDirectionPrimePow f
  rcases directionSet_trichotomy (e := e) (f := f) he_max with h1 | h2 | h3
  · omega
  · rcases h2 with ⟨_, hs_gt1, _, hlow, _⟩
    by_cases hs2 : 2 < p ^ e
    · let g : F → F := fun x ↦ f x - f 0
      have hmax_g : IsMaxDirectionPrimePow e g := by
        have haff := (isMaxDirectionPrimePow_affine (a := (1 : F)) one_ne_zero 0 (-f 0)
          (e := e) (f := f)).mpr he_max
        simpa [g, sub_eq_add_neg] using haff
      obtain ⟨K, _, hKlin⟩ :=
        isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow hmax_g hs2 (sub_self (f 0))
      let L : F →+ F :=
        { toFun := g
          map_zero' := sub_self (f 0)
          map_add' := hKlin.1 }
      exact ⟨L, f 0, fun x ↦ by simp [L, g]⟩
    · have hs_le2 : ringChar F ^ e ≤ 2 := not_lt.mp hs2
      have hs_eq2 : ringChar F ^ e = 2 := by omega
      have hs_dvd : ringChar F ^ e ∣ Nat.card F :=
        hasLineMultiplicityDvd_dvd_natCard (isMaxDirectionPrimePow_iff.mp he_max).1
      rw [hs_eq2] at hs_dvd hlow
      rcases hs_dvd with ⟨m, hm⟩
      have hdiv : Nat.card F / 2 = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv] at hlow
      rw [hm] at hle
      omega
  · have hq_dvd : HasLineMultiplicityDvd (Nat.card F) f :=
      (hasLineMultiplicityDvd_natCard_iff_ncard_eq_one f).mpr h3.2
    obtain ⟨d, b, hf⟩ := (hasLineMultiplicityDvd_natCard_iff_exists_affine f).mp hq_dvd
    exact ⟨AddMonoidHom.mulLeft d, b, fun x ↦ by simpa using hf x⟩

/-- Division-form variant of `FiniteField.exists_addMonoidHom_add_const_of_ncard_directionSet_le`
assuming `(directionSet f).ncard ≤ (Nat.card F + 1) / 2`. -/
theorem exists_addMonoidHom_add_const_of_ncard_directionSet_le_div {F : Type*} [Field F] [Finite F]
    {f : F → F} (hle : (directionSet f).ncard ≤ (Nat.card F + 1) / 2) :
    ∃ (L : F →+ F) (b : F), ∀ x : F, f x = L x + b :=
  exists_addMonoidHom_add_const_of_ncard_directionSet_le (by omega)

/-- **BBBSSz (1999) + Ball (2003) Linearized-Polynomial Direction Theorem**: over a finite field
`F` of characteristic `p`, any function `f : F → F` satisfying
`2 * (directionSet f).ncard ≤ Nat.card F + 1` has the form `f x = P.eval x + b` for a constant
`b : F` and a `p`-linearized polynomial `P : Polynomial F` of degree at most `Nat.card F / p`. -/
theorem exists_linearized_poly_add_const_of_ncard_directionSet_le {F : Type*} [Field F] [Finite F]
    {f : F → F} (hle : 2 * (directionSet f).ncard ≤ Nat.card F + 1) :
    ∃ (P : Polynomial F) (b : F), P.IsQLinearized (ringChar F) ∧
      P.natDegree ≤ Nat.card F / ringChar F ∧ ∀ x : F, f x = P.eval x + b := by
  obtain ⟨L, b, hf⟩ := exists_addMonoidHom_add_const_of_ncard_directionSet_le hle
  obtain ⟨P, hPlin, hPdeg, hPeval⟩ := exists_pLinearized_poly_of_addMonoidHom L
  exact ⟨P, b, hPlin, hPdeg, fun x ↦ by rw [hPeval x, hf x]⟩

end BBBSSzBall

/-! ### 4. Yip's Theorem 1.2 (2024): Permutation Rigidity -/

section YipPermutationRigidity

/-- **Yip's Permutation Rigidity Theorem (2024, Theorem 1.2)**: over a finite field `F` of
characteristic `p = ringChar F` and cardinality `q = Nat.card F`, if `f : F → F` is a bijection
whose direction set `D = directionSet f` satisfies
`(nonzeroInvSet D ∪ nonzeroInvSet D * D * nonzeroInvSet D).ncard ≤ (q + 1) / 2`, then
`f x = a * x ^ (p ^ k) + b` for some `k : ℕ` and `a, b : F`. -/
theorem exists_const_add_mul_pow_char_of_bijective {F : Type*} [Field F] [Finite F] {f : F → F}
    (hf : Function.Bijective f)
    (hle : (nonzeroInvSet (directionSet f) ∪
        nonzeroInvSet (directionSet f) * directionSet f * nonzeroInvSet (directionSet f)).ncard ≤
      (Nat.card F + 1) / 2) :
    ∃ (k : ℕ) (a b : F), ∀ x : F, f x = a * x ^ (ringChar F ^ k) + b := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F
  set q := Nat.card F
  have hp : p.Prime := CharP.char_is_prime F p
  have h0_notMem : (0 : F) ∉ directionSet f := by
    rw [notMem_directionSet_iff_injective]
    simpa only [zero_mul, sub_zero] using hf.1
  have hD_ne_zero : ∃ d ∈ directionSet f, d ≠ 0 := by
    obtain ⟨d, hd⟩ := directionSet_nonempty f
    exact ⟨d, hd, fun h0 ↦ h0_notMem (h0 ▸ hd)⟩
  have hD_le : (directionSet f).ncard ≤ (q + 1) / 2 := by
    calc (directionSet f).ncard
        ≤ (nonzeroInvSet (directionSet f) * directionSet f).ncard :=
          ncard_le_ncard_nonzeroInvSet_mul hD_ne_zero
      _ ≤ (nonzeroInvSet (directionSet f) * directionSet f *
            nonzeroInvSet (directionSet f)).ncard :=
          ncard_mul_le_ncard_mul_nonzeroInvSet (directionSet f)
      _ ≤ (nonzeroInvSet (directionSet f) ∪
            nonzeroInvSet (directionSet f) * directionSet f *
              nonzeroInvSet (directionSet f)).ncard :=
          Set.ncard_le_ncard Set.subset_union_right (Set.toFinite _)
      _ ≤ (q + 1) / 2 := hle
  obtain ⟨L, b, hf_eq⟩ := exists_addMonoidHom_add_const_of_ncard_directionSet_le_div hD_le
  have hL_inj : Function.Injective L := by
    intro x y hxy
    apply hf.1
    rw [hf_eq x, hf_eq y, hxy]
  have hL_eq_zero : ∀ x : F, L x = 0 → x = 0 :=
    fun x hx ↦ hL_inj (hx.trans L.map_zero.symm)
  have hD_eq : directionSet L = directionSet f := by
    have hf_fun : f = fun x ↦ 1 * L x + 0 * x + b := funext fun x ↦ by
      rw [one_mul, zero_mul, add_zero, hf_eq x]
    rw [hf_fun, directionSet_affine 1 0 b L]
    ext d
    simp
  let g : F → F := fun x ↦ if x = 0 then 0 else (L x⁻¹)⁻¹
  have hg_sub : directionSet g ⊆
      nonzeroInvSet (directionSet L) ∪
        nonzeroInvSet (directionSet L) * directionSet L * nonzeroInvSet (directionSet L) := by
    have hmem_inv : ∀ z : F, z ≠ 0 → (z * L z⁻¹)⁻¹ ∈ nonzeroInvSet (directionSet L) := by
      intro z hz
      have hLz : L z⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hz (hL_eq_zero z⁻¹ h)
      rw [inv_mem_nonzeroInvSet_iff (mul_ne_zero hz hLz), mem_directionSet]
      exact ⟨z⁻¹, 0, inv_ne_zero hz, by
        rw [L.map_zero, sub_zero, sub_zero, div_inv_eq_mul, mul_comm]⟩
    intro d hd
    rw [mem_directionSet] at hd
    obtain ⟨x, y, hxy, rfl⟩ := hd
    by_cases hx : x = 0
    · subst hx
      have hy0 : y ≠ 0 := hxy.symm
      have hslope : (g 0 - g y) / (0 - y) = (y * L y⁻¹)⁻¹ := by
        dsimp only [g]
        rw [ite_eq_left rfl, ite_eq_right hy0, zero_sub, zero_sub, div_eq_mul_inv, inv_neg,
          neg_mul_neg, mul_comm, mul_inv]
      rw [hslope]
      exact Or.inl (hmem_inv y hy0)
    · by_cases hy : y = 0
      · subst hy
        have hslope : (g x - g 0) / (x - 0) = (x * L x⁻¹)⁻¹ := by
          dsimp only [g]
          rw [ite_eq_right hx, ite_eq_left rfl, sub_zero, sub_zero, div_eq_mul_inv, mul_inv,
            mul_comm]
        rw [hslope]
        exact Or.inl (hmem_inv x hx)
      · right
        have hLx : L x⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hx (hL_eq_zero x⁻¹ h)
        have hLy : L y⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hy (hL_eq_zero y⁻¹ h)
        have hinv_ne : y⁻¹ ≠ x⁻¹ := fun h ↦ hxy (inv_injective h).symm
        have hmem_mid : (L y⁻¹ - L x⁻¹) / (y⁻¹ - x⁻¹) ∈ directionSet L := by
          rw [mem_directionSet]
          exact ⟨y⁻¹, x⁻¹, hinv_ne, rfl⟩
        have hsplit : (g x - g y) / (x - y) =
            (x * L x⁻¹)⁻¹ * ((L y⁻¹ - L x⁻¹) / (y⁻¹ - x⁻¹)) * (y * L y⁻¹)⁻¹ := by
          dsimp only [g]
          rw [ite_eq_right hx, ite_eq_right hy]
          have hxy_sub : x - y ≠ 0 := sub_ne_zero.mpr hxy
          have hinv_diff : y⁻¹ - x⁻¹ = (x - y) / (x * y) := by
            field_simp [hx, hy]
          rw [hinv_diff]
          field_simp [hx, hy, hLx, hLy, hxy_sub]
        rw [hsplit]
        exact Set.mem_mul.mpr
          ⟨_, Set.mem_mul.mpr ⟨_, hmem_inv x hx, _, hmem_mid, rfl⟩, _, hmem_inv y hy, rfl⟩
  have hg_le : (directionSet g).ncard ≤ (q + 1) / 2 := by
    calc (directionSet g).ncard
        ≤ (nonzeroInvSet (directionSet L) ∪
            nonzeroInvSet (directionSet L) * directionSet L *
              nonzeroInvSet (directionSet L)).ncard :=
          Set.ncard_le_ncard hg_sub (Set.toFinite _)
      _ ≤ (q + 1) / 2 := by simpa [hD_eq] using hle
  obtain ⟨L', c, hg_eq⟩ := exists_addMonoidHom_add_const_of_ncard_directionSet_le_div hg_le
  have hc0 : c = 0 := by
    have h0 := hg_eq 0
    have hg0 : g 0 = 0 := ite_eq_left rfl
    rw [hg0, L'.map_zero, zero_add] at h0
    exact h0.symm
  let gHom : F →+ F :=
    { toFun := g
      map_zero' := ite_eq_left rfl
      map_add' := fun x y ↦ by
        rw [hg_eq (x + y), hg_eq x, hg_eq y, hc0, add_zero, add_zero, add_zero, L'.map_add] }
  obtain ⟨A₀, hA₀_lin, hA₀_deg, hA₀_eval⟩ := exists_pLinearized_poly_of_addMonoidHom L
  obtain ⟨B₀, _, hB₀_deg, hB₀_eval⟩ := exists_pLinearized_poly_of_addMonoidHom gHom
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by
    have h1 := hA₀_eval 1
    rw [h0, Polynomial.eval_zero] at h1
    exact one_ne_zero (hL_eq_zero 1 h1.symm)
  obtain ⟨k, hk⟩ := hA₀_lin A₀.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hA₀_ne)
  let A : Polynomial F :=
    ∑ m ∈ A₀.support, Polynomial.C (A₀.coeff m) * Polynomial.X ^ (p ^ k - m)
  let P : Polynomial F := A * B₀ - Polynomial.X ^ (p ^ k)
  have hA₀_c0 : A₀.coeff 0 = 0 := hA₀_lin.coeff_zero hp.one_lt
  have hA_deg : A.natDegree ≤ q / p - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    have hm0 : m ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.mem_support_iff] at hm
      exact hm hA₀_c0
    have hm_le : m ≤ p ^ k := hk ▸ Polynomial.le_natDegree_of_mem_supp _ hm
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hpk_le : p ^ k ≤ q / p := hk ▸ hA₀_deg
    omega
  have hp_dvd_q : p ∣ q := by
    let _ := ZMod.algebra F p
    have _ : Fact p.Prime := ⟨hp⟩
    have hcard : q = p ^ Module.finrank (ZMod p) F := by
      change Nat.card F = _
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
    have hn_pos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
    rw [hcard]
    exact dvd_pow_self p hn_pos.ne'
  have hqp_pos : 0 < q / p := by
    rcases hp_dvd_q with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      have hq_pos : 0 < q := Nat.card_pos
      nlinarith
    rw [hr, Nat.mul_div_cancel_left _ hp.pos]
    exact hr_pos
  have h2qp_le : 2 * (q / p) ≤ q := by
    have h1 : 2 * (q / p) ≤ p * (q / p) := Nat.mul_le_mul_right _ hp.two_le
    rwa [Nat.mul_div_cancel' hp_dvd_q] at h1
  have hA₀_deg' : A₀.natDegree ≤ q / p := hA₀_deg
  have hB₀_deg' : B₀.natDegree ≤ q / p := hB₀_deg
  have hpk_le : p ^ k ≤ q / p := by
    change A₀.natDegree = p ^ k at hk
    omega
  have hP_deg : P.natDegree < q := by
    dsimp only [P]
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans_lt ?_
      omega
    · rw [Polynomial.natDegree_X_pow]
      omega
  have hP_eval : ∀ x : F, P.eval x = 0 := fun x ↦ by
    dsimp only [P]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero]
    by_cases hx : x = 0
    · subst hx
      rw [hB₀_eval 0]
      change A.eval 0 * g 0 = 0 ^ (p ^ k)
      have hg0 : g 0 = 0 := ite_eq_left rfl
      rw [hg0, mul_zero, zero_pow (pow_ne_zero k hp.ne_zero)]
    · have hA_eval : A.eval x = x ^ (p ^ k) * A₀.eval x⁻¹ := by
        dsimp only [A]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        have hsum_A₀ : A₀.eval x⁻¹ =
            ∑ m ∈ A₀.support, A₀.coeff m * (x⁻¹) ^ m := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self A₀.natDegree)]
          symm
          refine Finset.sum_subset ?_ fun m _ hm ↦ ?_
          · intro m hm
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hm)
          · rw [Polynomial.notMem_support_iff.mp hm, zero_mul]
        rw [hsum_A₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ p ^ k := hk ▸ Polynomial.le_natDegree_of_mem_supp _ hm
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hxpow : x ^ (p ^ k - m) = x ^ (p ^ k) * (x⁻¹) ^ m := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero m hx), ← pow_add,
            Nat.sub_add_cancel hm_le]
        rw [hxpow]
        ring
      have hLx : L x⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hx (hL_eq_zero x⁻¹ h)
      have hB_eval : B₀.eval x = (L x⁻¹)⁻¹ := by
        rw [hB₀_eval x]
        change g x = (L x⁻¹)⁻¹
        dsimp only [g]
        exact ite_eq_right hx
      rw [hA_eval, hA₀_eval x⁻¹, hB_eval, mul_assoc, mul_inv_cancel₀ hLx, mul_one]
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : (Finset.univ : Finset F).val ⊆ P.roots := fun x _ ↦
      (Polynomial.mem_roots hne).mpr (hP_eval x)
    have hle_roots : q ≤ P.roots.card := by
      change Nat.card F ≤ P.roots.card
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
    have hcard_le := Polynomial.card_roots' P
    omega
  have hAB : A * B₀ = Polynomial.X ^ (p ^ k) := sub_eq_zero.mp hP_zero
  have hA_c0 : A.coeff 0 ≠ 0 := by
    have hpk_mem : p ^ k ∈ A₀.support := by
      rw [Polynomial.mem_support_iff, ← hk]
      exact Polynomial.leadingCoeff_ne_zero.mpr hA₀_ne
    have hc0_eq : A.coeff 0 = A₀.coeff (p ^ k) := by
      dsimp only [A]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (p ^ k)]
      · simp
      · intro m hm hm_ne
        have hm_lt : m < p ^ k := lt_of_le_of_ne
          (hk ▸ Polynomial.le_natDegree_of_mem_supp _ hm) hm_ne
        have hpos : 0 < p ^ k - m := Nat.sub_pos_of_lt hm_lt
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hpos.ne]
      · intro hnot
        exact absurd hpk_mem hnot
    rw [hc0_eq, ← hk]
    exact Polynomial.leadingCoeff_ne_zero.mpr hA₀_ne
  have hcop : IsCoprime A (Polynomial.X ^ (p ^ k)) := by
    refine IsCoprime.symm (IsCoprime.pow_left ?_)
    refine ⟨-Polynomial.C (A.coeff 0)⁻¹ * A.divX, Polynomial.C (A.coeff 0)⁻¹, ?_⟩
    have hdiv : A - Polynomial.X * A.divX = Polynomial.C (A.coeff 0) :=
      sub_eq_iff_eq_add'.mpr A.X_mul_divX_add.symm
    calc (-Polynomial.C (A.coeff 0)⁻¹ * A.divX) * Polynomial.X + Polynomial.C (A.coeff 0)⁻¹ * A
        = Polynomial.C (A.coeff 0)⁻¹ * (A - Polynomial.X * A.divX) := by ring
      _ = Polynomial.C (A.coeff 0)⁻¹ * Polynomial.C (A.coeff 0) := by rw [hdiv]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hA_c0, map_one]
  have hA_unit : IsUnit A := hcop.isUnit_of_dvd ⟨B₀, hAB.symm⟩
  obtain ⟨a, _, ha_eq⟩ := Polynomial.isUnit_iff.mp hA_unit
  have hA_deg0 : A.natDegree = 0 := by
    rw [← ha_eq, Polynomial.natDegree_C]
  have hsupp_eq : ∀ m ∈ A₀.support, m = p ^ k := by
    intro m hm
    by_contra hm_ne
    have hm_le : m ≤ p ^ k := hk ▸ Polynomial.le_natDegree_of_mem_supp _ hm
    have hpos : 0 < p ^ k - m := Nat.sub_pos_of_lt (lt_of_le_of_ne hm_le hm_ne)
    have hcoeff : A.coeff (p ^ k - m) = A₀.coeff m := by
      dsimp only [A]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · simp
      · intro m' hm' hm'_ne
        have hm'_le : m' ≤ p ^ k := hk ▸ Polynomial.le_natDegree_of_mem_supp _ hm'
        have hne_sub : p ^ k - m' ≠ p ^ k - m := fun h ↦ hm'_ne (by omega)
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne_sub.symm]
      · intro hnot
        exact absurd hm hnot
    have hne0 : A.coeff (p ^ k - m) ≠ 0 := by
      rw [hcoeff]
      exact Polynomial.mem_support_iff.mp hm
    have hle0 : p ^ k - m ≤ A.natDegree := Polynomial.le_natDegree_of_ne_zero hne0
    omega
  refine ⟨k, A₀.coeff (p ^ k), b, fun x ↦ ?_⟩
  rw [hf_eq x, ← hA₀_eval x]
  have hA₀_eval_eq : A₀.eval x = A₀.coeff (p ^ k) * x ^ (p ^ k) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self A₀.natDegree)]
    have hpk_mem : p ^ k ∈ Finset.range (A₀.natDegree + 1) := by
      rw [Finset.mem_range, hk]
      exact Nat.lt_succ_self (ringChar F ^ k)
    rw [Finset.sum_eq_single_of_mem (p ^ k) hpk_mem]
    intro m _ hm_ne
    by_cases hm_supp : m ∈ A₀.support
    · exact absurd (hsupp_eq m hm_supp) hm_ne
    · rw [Polynomial.notMem_support_iff.mp hm_supp, zero_mul]
  rw [hA₀_eval_eq]

end YipPermutationRigidity

/-! ### 5. The Carlitz (1960) and McConnel (1963) Theorem -/

section CarlitzMcConnel

/-- **Carlitz (1960) and McConnel (1963) Theorem**: let `F` be a finite field of characteristic
`p = ringChar F` and cardinality `q = Nat.card F`, and let `d > 1` divide `q - 1`. If a function
`f : F → F` satisfies `directionSet f ⊆ powSet F d`, then
`f x = a + b * x ^ (p ^ k)` for some `k : ℕ` and `a, b : F`. -/
theorem exists_const_add_mul_pow_char_of_directionSet_subset_powSet {F : Type*} [Field F]
    [Finite F] {d : ℕ} (hd1 : 1 < d) (hdvd : d ∣ Nat.card F - 1) {f : F → F}
    (hsub : directionSet f ⊆ powSet F d) :
    ∃ (k : ℕ) (a b : F), ∀ x : F, f x = a + b * x ^ (ringChar F ^ k) := by
  have h0_notMem : (0 : F) ∉ directionSet f := fun h ↦ zero_notMem_powSet (hsub h)
  have hinj : Function.Injective f := by
    rw [notMem_directionSet_iff_injective] at h0_notMem
    simpa only [zero_mul, sub_zero] using h0_notMem
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  have hcomb_sub : nonzeroInvSet (directionSet f) ∪
      nonzeroInvSet (directionSet f) * directionSet f * nonzeroInvSet (directionSet f) ⊆
        powSet F d := by
    refine Set.union_subset ?_ ?_
    · rw [← nonzeroInvSet_powSet F d]
      exact nonzeroInvSet_mono hsub
    · have hinv_sub : nonzeroInvSet (directionSet f) ⊆ powSet F d := by
        rw [← nonzeroInvSet_powSet F d]
        exact nonzeroInvSet_mono hsub
      have hmul : nonzeroInvSet (directionSet f) * directionSet f *
          nonzeroInvSet (directionSet f) ⊆ powSet F d * powSet F d * powSet F d :=
        Set.mul_subset_mul (Set.mul_subset_mul hinv_sub hsub) hinv_sub
      simpa only [powSet_mul_powSet] using hmul
  have hle : (nonzeroInvSet (directionSet f) ∪
      nonzeroInvSet (directionSet f) * directionSet f * nonzeroInvSet (directionSet f)).ncard ≤
      (Nat.card F + 1) / 2 := by
    calc (nonzeroInvSet (directionSet f) ∪
          nonzeroInvSet (directionSet f) * directionSet f * nonzeroInvSet (directionSet f)).ncard
        ≤ (powSet F d).ncard := Set.ncard_le_ncard hcomb_sub (Set.toFinite _)
      _ = (Nat.card F - 1) / d := ncard_powSet (by omega) hdvd
      _ ≤ (Nat.card F - 1) / 2 := Nat.div_le_div_left (by omega) (by omega)
      _ ≤ (Nat.card F + 1) / 2 := by omega
  obtain ⟨k, b, a, hf⟩ := exists_const_add_mul_pow_char_of_bijective hbij hle
  exact ⟨k, a, b, fun x ↦ by rw [hf x, add_comm]⟩

end CarlitzMcConnel

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `GaloisField 3 2`: `f x = x ^ 3` satisfies `2 ∣ 9 - 1`,
determines only nonzero squares (`directionSet f ⊆ powSet (GaloisField 3 2) 2`), and satisfies the
Carlitz--McConnel form `f x = 0 + 1 * x ^ (ringChar (GaloisField 3 2) ^ 1)`. -/
theorem witness_carlitzMcConnel_galoisField_three_two :
    2 ∣ Nat.card (GaloisField 3 2) - 1 ∧
      directionSet (fun x : GaloisField 3 2 ↦ x ^ 3) ⊆ powSet (GaloisField 3 2) 2 ∧
      ∀ x : GaloisField 3 2,
        x ^ 3 = 0 + 1 * x ^ (ringChar (GaloisField 3 2) ^ 1) := by
  have hchar : ringChar (GaloisField 3 2) = 3 := ringChar.eq (GaloisField 3 2) 3
  have hcard : Nat.card (GaloisField 3 2) = 9 := by
    simpa using GaloisField.card 3 2 two_ne_zero
  refine ⟨?_, ?_, fun x ↦ by rw [hchar, pow_one, one_mul, zero_add]⟩
  · rw [hcard]
    norm_num
  · intro d hd
    rw [mem_directionSet] at hd
    obtain ⟨x, y, hxy, rfl⟩ := hd
    rw [mem_powSet]
    refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
    have hsub3 : (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
      rw [sub_eq_add_neg, add_pow_char x (-y) 3]
      ring
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    rw [← hsub3, pow_succ (x - y) 2, mul_div_cancel_right₀ _ hne]

/-- Local primality witness `Fact (Nat.Prime 5)` for the `ZMod 5` field instance. -/
local instance instFactPrimeFiveCarlitzMcConnel : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Sharpness / negative witness on `ZMod 5`: the cubing map `x ↦ x ^ 3` is a permutation,
is not of the form `a * x ^ (5 ^ k) + b`, and has
`(nonzeroInvSet D ∪ nonzeroInvSet D * D * nonzeroInvSet D).ncard = 4 > (5 + 1) / 2`. -/
theorem witness_cube_zmod_five :
    Function.Bijective (fun x : ZMod 5 ↦ x ^ 3) ∧
      ¬ (∃ (k : ℕ) (a b : ZMod 5), ∀ x : ZMod 5, x ^ 3 = a * x ^ (ringChar (ZMod 5) ^ k) + b) ∧
      (nonzeroInvSet (directionSet (fun x : ZMod 5 ↦ x ^ 3)) ∪
        nonzeroInvSet (directionSet (fun x : ZMod 5 ↦ x ^ 3)) *
          directionSet (fun x : ZMod 5 ↦ x ^ 3) *
          nonzeroInvSet (directionSet (fun x : ZMod 5 ↦ x ^ 3))).ncard = 4 ∧
      (Nat.card (ZMod 5) + 1) / 2 < 4 := by
  have hbij : Function.Bijective (fun x : ZMod 5 ↦ x ^ 3) :=
    Finite.injective_iff_bijective.mp (by decide)
  have hnot : ¬ (∃ (k : ℕ) (a b : ZMod 5),
      ∀ x : ZMod 5, x ^ 3 = a * x ^ (ringChar (ZMod 5) ^ k) + b) := by
    rintro ⟨k, a, b, hk⟩
    have hchar : ringChar (ZMod 5) = 5 := ZMod.ringChar_zmod_n 5
    have hpow : ∀ (m : ℕ) (x : ZMod 5), x ^ (5 ^ m) = x := fun m x ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    have hlin : ∀ x : ZMod 5, x ^ 3 = a * x + b := fun x ↦ by
      simpa [hchar, hpow k x] using hk x
    have h0 := hlin 0
    have h1 := hlin 1
    have h2 := hlin 2
    have hb : b = 0 := by simpa using h0.symm
    have ha : a = 1 := by simpa [hb] using h1.symm
    rw [ha, hb] at h2
    revert h2
    decide
  have hdir_eq : directionSet (fun x : ZMod 5 ↦ x ^ 3) = {d : ZMod 5 | d ≠ 0} := by
    ext d
    simp only [mem_directionSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      refine div_ne_zero ?_ (sub_ne_zero.mpr hxy)
      exact sub_ne_zero.mpr fun h ↦ hxy (hbij.1 h)
    · intro hd
      have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
        revert d hd
        decide
      rcases hd_cases with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, by decide, by rw [div_eq_iff (by decide)]; decide⟩
      · exact ⟨2, 1, by decide, by rw [div_eq_iff (by decide)]; decide⟩
      · exact ⟨3, 1, by decide, by rw [div_eq_iff (by decide)]; decide⟩
      · exact ⟨2, 0, by decide, by rw [div_eq_iff (by decide)]; decide⟩
  have hinv_eq : nonzeroInvSet {d : ZMod 5 | d ≠ 0} = {d : ZMod 5 | d ≠ 0} := by
    ext d
    simp
  have hmul_eq : {d : ZMod 5 | d ≠ 0} * {d : ZMod 5 | d ≠ 0} = {d : ZMod 5 | d ≠ 0} := by
    ext d
    simp only [Set.mem_mul, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ h ▸ mul_ne_zero hu hv,
      fun hd ↦ ⟨d, hd, 1, one_ne_zero, mul_one d⟩⟩
  have hcomb_eq : nonzeroInvSet (directionSet (fun x : ZMod 5 ↦ x ^ 3)) ∪
      nonzeroInvSet (directionSet (fun x : ZMod 5 ↦ x ^ 3)) *
        directionSet (fun x : ZMod 5 ↦ x ^ 3) *
        nonzeroInvSet (directionSet (fun x : ZMod 5 ↦ x ^ 3)) = {d : ZMod 5 | d ≠ 0} := by
    rw [hdir_eq, hinv_eq, hmul_eq, hmul_eq, Set.union_self]
  have hcard : ({d : ZMod 5 | d ≠ 0} : Set (ZMod 5)).ncard = 4 := by
    have hset : ({d : ZMod 5 | d ≠ 0} : Set (ZMod 5)) = Set.univ \ {(0 : ZMod 5)} := by
      ext d; simp
    rw [hset, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, Nat.card_zmod]
  have hcard5 : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  exact ⟨hbij, hnot, by rw [hcomb_eq, hcard], by rw [hcard5]; norm_num⟩

end Witnesses

end FiniteField
