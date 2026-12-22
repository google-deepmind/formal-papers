module

public import PaperLib.Algebra.Lie.Generation
public import Mathlib.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Sandwich Elements and Squared Adjoint Operators in Lie Algebras

This module develops the foundational calculus of square-zero adjoint elements and sandwich
elements in Lie algebras over arbitrary commutative rings, together with Kostrikin's characteristic
`≠ 2` equivalence, the characteristic-`2` derivation property of `(ad c) ^ 2`, the generalized
Jacobi binomial formula for iterated right-adjoint commutators, nonexistence of nonzero square-zero
adjoint elements in classical `sl` and `psl`, and concrete positive and negative witnesses.

## Main declarations

* `LieAlgebra.IsAdSquareZero`, `LieAlgebra.isAdSquareZero_def`, `LieAlgebra.isAdSquareZero_iff`,
  `LieAlgebra.isAdSquareZero_iff_forall_lie_lie_right`,
  `LieAlgebra.isAdSquareZero_iff_forall_lie_lie_left`, `LieAlgebra.IsAdSquareZero.zero`,
  `LieAlgebra.IsAdSquareZero.neg`, `LieAlgebra.IsAdSquareZero.smul`,
  `LieAlgebra.IsAdSquareZero.of_surjective`, `LieEquiv.isAdSquareZero_iff`:
  elements `c : L` with `(ad R L c) ^ 2 = 0`.
* `LieAlgebra.IsSandwich`, `LieAlgebra.isSandwich_def`, `LieAlgebra.isSandwich_iff`,
  `LieAlgebra.isSandwich_iff_forall_lie`, `LieAlgebra.IsSandwich.ne_zero`,
  `LieAlgebra.IsSandwich.isAdSquareZero`, `LieAlgebra.IsSandwich.smul_of_isUnit`,
  `LieAlgebra.IsSandwich.smul`, `LieEquiv.isSandwich_iff`:
  sandwich elements (`c ≠ 0`, `(ad R L c) ^ 2 = 0`, and `ad c ∘ ad z ∘ ad c = 0`).
* `LieAlgebra.lie_lie_right_double_sub`,
  `LieAlgebra.two_nsmul_lie_lie_lie_eq_zero_of_isAdSquareZero`,
  `LieAlgebra.isSandwich_iff_ne_zero_and_isAdSquareZero_of_two_nsmul_injective`,
  `LieAlgebra.isSandwich_iff_ne_zero_and_isAdSquareZero`:
  Kostrikin's identity and equivalence between sandwich elements and nonzero square-zero adjoint
  elements when multiplication by `2` is injective (in particular over fields of characteristic
  `≠ 2`).
* `LieAlgebra.ad_sq_map_lie`, `LieAlgebra.adSqDerivation`, `LieAlgebra.adSqDerivation_apply`,
  `LieAlgebra.isAdSquareZero_of_lieSpan_eq_top`:
  the characteristic-`2` derivation `(ad c) ^ 2` and Lie-span criterion for `IsAdSquareZero`.
* `LieAlgebra.lie_iteratedComm_eq_sum`, `LieAlgebra.lie_iteratedComm_two`,
  `LieAlgebra.lie_iteratedComm_three`, `LieAlgebra.lie_iteratedComm_four`:
  generalized Jacobi binomial expansion of `⁅t, iteratedComm y x n⁆` and explicit `n = 2, 3, 4`
  specializations.
* `LieAlgebra.SpecialLinear.not_isAdSquareZero_psl`,
  `LieAlgebra.SpecialLinear.not_isSandwich_psl`,
  `LieAlgebra.SpecialLinear.not_isAdSquareZero_sl`,
  `LieAlgebra.SpecialLinear.not_isSandwich_sl`:
  absence of nonzero square-zero adjoint and sandwich elements in `psl n F` and `sl n F` when
  `(2 : F) ≠ 0`.
* `LieAlgebra.isAdSquareZero_heisenbergZ`, `LieAlgebra.isSandwich_heisenbergZ`,
  `LieAlgebra.SpecialLinear.not_isAdSquareZero_sl_fin_two_rat`,
  `LieAlgebra.SpecialLinear.not_isSandwich_sl_fin_two_rat`,
  `LieAlgebra.SpecialLinear.not_isAdSquareZero_psl_fin_two_rat`,
  `LieAlgebra.SpecialLinear.not_isSandwich_psl_fin_two_rat`:
  positive and negative witnesses on `TauCeti.heisenberg`, `sl (Fin 2) ℚ`, and `psl (Fin 2) ℚ`.

## References

* Sandro Mattarei, *A sandwich in thin Lie algebras*, arXiv:2102.12662 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. Square-zero adjoint elements -/

section AdSquareZero

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An element `c` of an `R`-Lie algebra `L` has square-zero adjoint action if
`(ad R L c) ^ 2 = 0`. -/
def IsAdSquareZero (c : L) : Prop :=
  ad R L c ^ 2 = 0

/-- Definitional equality for `LieAlgebra.IsAdSquareZero`. -/
theorem isAdSquareZero_def (c : L) :
    IsAdSquareZero R L c = (ad R L c ^ 2 = 0) :=
  rfl

variable {R L}

/-- Characterization of `LieAlgebra.IsAdSquareZero`. -/
@[simp, grind =]
theorem isAdSquareZero_iff {c : L} :
    IsAdSquareZero R L c ↔ ad R L c ^ 2 = 0 :=
  Iff.rfl

/-- An element `c : L` has square-zero adjoint action if and only if `⁅c, ⁅c, x⁆⁆ = 0` for all
`x : L`. -/
theorem isAdSquareZero_iff_forall_lie_lie_left {c : L} :
    IsAdSquareZero R L c ↔ ∀ x : L, ⁅c, ⁅c, x⁆⁆ = 0 := by
  simp only [isAdSquareZero_iff, LinearMap.ext_iff, LinearMap.zero_apply, pow_two,
    mul_apply_eq_comp, ad_apply]

/-- An element `c : L` has square-zero adjoint action if and only if `⁅⁅x, c⁆, c⁆ = 0` for all
`x : L`. -/
theorem isAdSquareZero_iff_forall_lie_lie_right {c : L} :
    IsAdSquareZero R L c ↔ ∀ x : L, ⁅⁅x, c⁆, c⁆ = 0 := by
  rw [isAdSquareZero_iff_forall_lie_lie_left]
  refine forall_congr' fun x ↦ ?_
  have h : ⁅⁅x, c⁆, c⁆ = ⁅c, ⁅c, x⁆⁆ := by
    rw [← lie_skew x c, neg_lie, lie_skew]
  rw [h]

/-- The zero element has square-zero adjoint action. -/
theorem IsAdSquareZero.zero : IsAdSquareZero R L (0 : L) := by
  simp

/-- Negation preserves the square-zero adjoint property. -/
theorem IsAdSquareZero.neg {c : L} (hc : IsAdSquareZero R L c) :
    IsAdSquareZero R L (-c) := by
  rw [isAdSquareZero_iff, map_neg, neg_sq]
  exact hc

/-- Scalar multiplication preserves the square-zero adjoint property. -/
theorem IsAdSquareZero.smul (r : R) {c : L} (hc : IsAdSquareZero R L c) :
    IsAdSquareZero R L (r • c) := by
  rw [isAdSquareZero_iff, map_smul, smul_pow, hc, smul_zero]

/-- Surjective Lie algebra homomorphisms preserve the square-zero adjoint property. -/
theorem IsAdSquareZero.of_surjective {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f) {c : L} (hc : IsAdSquareZero R L c) :
    IsAdSquareZero R L' (f c) := by
  rw [isAdSquareZero_iff_forall_lie_lie_left] at hc ⊢
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← f.map_lie, ← f.map_lie, hc x, map_zero]

end AdSquareZero

end LieAlgebra

namespace LieEquiv

/-- Lie algebra equivalences preserve and reflect `LieAlgebra.IsAdSquareZero`. -/
@[simp high]
theorem isAdSquareZero_iff {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (c : L) :
    LieAlgebra.IsAdSquareZero R L' (e c) ↔ LieAlgebra.IsAdSquareZero R L c :=
  ⟨fun h ↦ by
    simpa only [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply] using
      h.of_surjective (e.symm : L' →ₗ⁅R⁆ L) e.symm.surjective,
   fun h ↦ h.of_surjective (e : L →ₗ⁅R⁆ L') e.surjective⟩

end LieEquiv

namespace LieAlgebra

/-! ### 2. Sandwich elements -/

section Sandwich

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An element `c` of an `R`-Lie algebra `L` is a *sandwich element* if `c ≠ 0`,
`(ad R L c) ^ 2 = 0`, and `ad R L c ∘ ad R L z ∘ ad R L c = 0` for all `z : L`. -/
def IsSandwich (c : L) : Prop :=
  c ≠ 0 ∧ IsAdSquareZero R L c ∧ ∀ z : L, (ad R L c).comp ((ad R L z).comp (ad R L c)) = 0

/-- Definitional equality for `LieAlgebra.IsSandwich`. -/
theorem isSandwich_def (c : L) :
    IsSandwich R L c =
      (c ≠ 0 ∧ IsAdSquareZero R L c ∧
        ∀ z : L, (ad R L c).comp ((ad R L z).comp (ad R L c)) = 0) :=
  rfl

variable {R L}

/-- Characterization of `LieAlgebra.IsSandwich`. -/
@[simp, grind =]
theorem isSandwich_iff {c : L} :
    IsSandwich R L c ↔
      c ≠ 0 ∧ IsAdSquareZero R L c ∧
        ∀ z : L, (ad R L c).comp ((ad R L z).comp (ad R L c)) = 0 :=
  Iff.rfl

/-- An element `c : L` is a sandwich element if and only if `c ≠ 0`, `⁅⁅x, c⁆, c⁆ = 0` for all
`x : L`, and `⁅⁅⁅u, c⁆, z⁆, c⁆ = 0` for all `u, z : L`. -/
theorem isSandwich_iff_forall_lie {c : L} :
    IsSandwich R L c ↔
      c ≠ 0 ∧ (∀ x : L, ⁅⁅x, c⁆, c⁆ = 0) ∧ ∀ u z : L, ⁅⁅⁅u, c⁆, z⁆, c⁆ = 0 := by
  rw [isSandwich_iff, isAdSquareZero_iff_forall_lie_lie_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcomp : ∀ z u : L, ⁅⁅⁅u, c⁆, z⁆, c⁆ = -⁅c, ⁅z, ⁅c, u⁆⁆⁆ := fun z u ↦ by
    rw [← lie_skew u c, neg_lie, ← lie_skew ⁅c, u⁆ z, neg_neg, ← lie_skew]
  constructor
  · intro h u z
    rw [hcomp]
    have h0 := LinearMap.congr_fun (h z) u
    simp only [LinearMap.comp_apply, ad_apply, LinearMap.zero_apply] at h0
    simp [h0]
  · intro h z
    ext u
    have h0 := h u z
    rw [hcomp, neg_eq_zero] at h0
    simpa only [LinearMap.comp_apply, ad_apply, LinearMap.zero_apply] using h0

/-- A sandwich element is nonzero. -/
theorem IsSandwich.ne_zero {c : L} (hc : IsSandwich R L c) : c ≠ 0 :=
  hc.1

/-- Every sandwich element has square-zero adjoint action. -/
theorem IsSandwich.isAdSquareZero {c : L} (hc : IsSandwich R L c) : IsAdSquareZero R L c :=
  hc.2.1

/-- Scaling a sandwich element by a unit of `R` yields a sandwich element. -/
theorem IsSandwich.smul_of_isUnit {r : R} (hr : IsUnit r) {c : L} (hc : IsSandwich R L c) :
    IsSandwich R L (r • c) := by
  refine ⟨fun h0 ↦ hc.ne_zero ?_, hc.isAdSquareZero.smul r, fun z ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hr
    calc
      c = ((u⁻¹ : Rˣ) : R) • ((u : R) • c) := by rw [smul_smul, Units.inv_mul, one_smul]
      _ = 0 := by rw [h0, smul_zero]
  · ext u
    have h0 := LinearMap.congr_fun (hc.2.2 z) u
    simp only [LinearMap.comp_apply, ad_apply, LinearMap.zero_apply] at h0 ⊢
    rw [smul_lie, smul_lie, lie_smul, lie_smul, h0, smul_zero, smul_zero]

/-- Over a field, scaling a sandwich element by a nonzero scalar yields a sandwich element. -/
theorem IsSandwich.smul {F M : Type*} [Field F] [LieRing M] [LieAlgebra F M]
    {r : F} (hr : r ≠ 0) {c : M} (hc : IsSandwich F M c) :
    IsSandwich F M (r • c) :=
  hc.smul_of_isUnit hr.isUnit

private lemma isSandwich_map {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') {c : L} (hc : IsSandwich R L c) :
    IsSandwich R L' (e c) := by
  rw [isSandwich_iff_forall_lie] at hc ⊢
  refine ⟨fun h ↦ hc.1 (e.injective (h.trans (map_zero e).symm)), fun y ↦ ?_, fun u' z' ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    simp only [LieEquiv.coe_toLieHom]
    rw [← e.map_lie, ← e.map_lie, hc.2.1 x, map_zero]
  · obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨z, rfl⟩ := e.surjective z'
    simp only [LieEquiv.coe_toLieHom]
    rw [← e.map_lie, ← e.map_lie, ← e.map_lie, hc.2.2 u z, map_zero]

end Sandwich

end LieAlgebra

namespace LieEquiv

/-- Lie algebra equivalences preserve and reflect `LieAlgebra.IsSandwich`. -/
@[simp high]
theorem isSandwich_iff {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (c : L) :
    LieAlgebra.IsSandwich R L' (e c) ↔ LieAlgebra.IsSandwich R L c :=
  ⟨fun h ↦ by
    simpa only [LieEquiv.symm_apply_apply] using LieAlgebra.isSandwich_map e.symm h,
   fun h ↦ LieAlgebra.isSandwich_map e h⟩

end LieEquiv

namespace LieAlgebra

/-! ### 3. Kostrikin's identity and characteristic `≠ 2` equivalence -/

section KostrikinIdentity

private lemma lie_bracket_right {L : Type*} [LieRing L] (a b x : L) :
    ⁅⁅a, b⁆, x⁆ = ⁅⁅a, x⁆, b⁆ + ⁅a, ⁅b, x⁆⁆ := by
  rw [← lie_skew ⁅a, b⁆ x, leibniz_lie, ← lie_skew x a, ← lie_skew x b]
  simp only [neg_lie, lie_neg]
  abel

/-- **Kostrikin's double-bracket identity**: for any `u, z, c` in a Lie ring `L`,
`⁅u, ⁅⁅z, c⁆, c⁆⁆ = ⁅⁅⁅u, z⁆, c⁆, c⁆ - 2 • ⁅⁅⁅u, c⁆, z⁆, c⁆ + ⁅⁅⁅u, c⁆, c⁆, z⁆`. -/
theorem lie_lie_right_double_sub {L : Type*} [LieRing L] (u z c : L) :
    ⁅u, ⁅⁅z, c⁆, c⁆⁆ =
      ⁅⁅⁅u, z⁆, c⁆, c⁆ - (2 : ℕ) • ⁅⁅⁅u, c⁆, z⁆, c⁆ + ⁅⁅⁅u, c⁆, c⁆, z⁆ := by
  have h1 : ⁅⁅⁅u, z⁆, c⁆, c⁆ =
      ⁅⁅⁅u, c⁆, z⁆, c⁆ + ⁅⁅u, c⁆, ⁅z, c⁆⁆ + ⁅u, ⁅⁅z, c⁆, c⁆⁆ := by
    calc
      ⁅⁅⁅u, z⁆, c⁆, c⁆ = ⁅⁅⁅u, c⁆, z⁆ + ⁅u, ⁅z, c⁆⁆, c⁆ := by rw [lie_bracket_right u z c]
      _ = ⁅⁅⁅u, c⁆, z⁆, c⁆ + ⁅⁅u, ⁅z, c⁆⁆, c⁆ := add_lie _ _ _
      _ = ⁅⁅⁅u, c⁆, z⁆, c⁆ + (⁅⁅u, c⁆, ⁅z, c⁆⁆ + ⁅u, ⁅⁅z, c⁆, c⁆⁆) := by
        rw [lie_bracket_right u ⁅z, c⁆ c]
      _ = ⁅⁅⁅u, c⁆, z⁆, c⁆ + ⁅⁅u, c⁆, ⁅z, c⁆⁆ + ⁅u, ⁅⁅z, c⁆, c⁆⁆ := by abel
  have h2 : ⁅⁅⁅u, c⁆, z⁆, c⁆ = ⁅⁅⁅u, c⁆, c⁆, z⁆ + ⁅⁅u, c⁆, ⁅z, c⁆⁆ :=
    lie_bracket_right ⁅u, c⁆ z c
  have h3 : ⁅⁅u, c⁆, ⁅z, c⁆⁆ = ⁅⁅⁅u, c⁆, z⁆, c⁆ - ⁅⁅⁅u, c⁆, c⁆, z⁆ :=
    eq_sub_of_add_eq' h2.symm
  rw [h3] at h1
  have h4 : ⁅u, ⁅⁅z, c⁆, c⁆⁆ =
      ⁅⁅⁅u, z⁆, c⁆, c⁆ - (⁅⁅⁅u, c⁆, z⁆, c⁆ + (⁅⁅⁅u, c⁆, z⁆, c⁆ - ⁅⁅⁅u, c⁆, c⁆, z⁆)) :=
    eq_sub_of_add_eq' h1.symm
  rw [h4, two_nsmul]
  abel

/-- If `c : L` has square-zero adjoint action, then `2 • ⁅⁅⁅u, c⁆, z⁆, c⁆ = 0` for all
`u, z : L`. -/
theorem two_nsmul_lie_lie_lie_eq_zero_of_isAdSquareZero {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {c : L} (hc : IsAdSquareZero R L c) (u z : L) :
    (2 : ℕ) • ⁅⁅⁅u, c⁆, z⁆, c⁆ = 0 := by
  have hsq := isAdSquareZero_iff_forall_lie_lie_right.mp hc
  have hid := lie_lie_right_double_sub u z c
  rw [hsq z, hsq ⁅u, z⁆, hsq u, lie_zero, zero_lie, zero_sub, add_zero] at hid
  exact neg_eq_zero.mp hid.symm

/-- When multiplication by `2` on `L` is injective, `c : L` is a sandwich element if and only if
`c ≠ 0` and `(ad R L c) ^ 2 = 0`. -/
theorem isSandwich_iff_ne_zero_and_isAdSquareZero_of_two_nsmul_injective
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h2 : ∀ x : L, (2 : ℕ) • x = 0 → x = 0) (c : L) :
    IsSandwich R L c ↔ c ≠ 0 ∧ IsAdSquareZero R L c := by
  refine ⟨fun hc ↦ ⟨hc.ne_zero, hc.isAdSquareZero⟩, fun ⟨hne, hsq⟩ ↦ ?_⟩
  rw [isSandwich_iff_forall_lie]
  exact ⟨hne, isAdSquareZero_iff_forall_lie_lie_right.mp hsq, fun u z ↦
    h2 _ (two_nsmul_lie_lie_lie_eq_zero_of_isAdSquareZero hsq u z)⟩

/-- Over a field `F` with `(2 : F) ≠ 0`, an element `c : L` is a sandwich element if and only if
`c ≠ 0` and `(ad F L c) ^ 2 = 0`. -/
theorem isSandwich_iff_ne_zero_and_isAdSquareZero
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (h2 : (2 : F) ≠ 0) (c : L) :
    IsSandwich F L c ↔ c ≠ 0 ∧ IsAdSquareZero F L c :=
  isSandwich_iff_ne_zero_and_isAdSquareZero_of_two_nsmul_injective (fun x hx ↦ by
    rw [← Nat.cast_smul_eq_nsmul F 2 x, Nat.cast_ofNat] at hx
    exact (smul_eq_zero.mp hx).resolve_left h2) c

end KostrikinIdentity

/-! ### 4. Characteristic-`2` derivation property -/

section CharTwoDerivation

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Leibniz-type identity for `(ad R L c) ^ 2`:
`(ad R L c ^ 2) ⁅x, y⁆ = ⁅(ad R L c ^ 2) x, y⁆ + 2 • ⁅⁅c, x⁆, ⁅c, y⁆⁆ + ⁅x, (ad R L c ^ 2) y⁆`. -/
theorem ad_sq_map_lie (c x y : L) :
    (ad R L c ^ 2) ⁅x, y⁆ =
      ⁅(ad R L c ^ 2) x, y⁆ + (2 : ℕ) • ⁅⁅c, x⁆, ⁅c, y⁆⁆ + ⁅x, (ad R L c ^ 2) y⁆ := by
  simp only [pow_two, mul_apply_eq_comp, ad_apply]
  rw [leibniz_lie c x y, lie_add, leibniz_lie c ⁅c, x⁆ y, leibniz_lie c x ⁅c, y⁆, two_nsmul]
  abel

/-- When `2 • x = 0` for all `x : L`, `(ad R L c) ^ 2` is a `LieDerivation R L L`. -/
def adSqDerivation (h2 : ∀ x : L, (2 : ℕ) • x = 0) (c : L) : LieDerivation R L L where
  toLinearMap := ad R L c ^ 2
  leibniz' x y := by
    have h := ad_sq_map_lie (R := R) c x y
    rw [h2, add_zero, ← lie_skew ((ad R L c ^ 2) x) y] at h
    rw [h]
    abel

/-- Evaluation of `LieAlgebra.adSqDerivation`. -/
@[simp]
theorem adSqDerivation_apply (h2 : ∀ x : L, (2 : ℕ) • x = 0) (c x : L) :
    adSqDerivation (R := R) h2 c x = (ad R L c ^ 2) x :=
  rfl

/-- In characteristic `2` (`∀ x : L, 2 • x = 0`), if `c : L` satisfies `⁅⁅x, c⁆, c⁆ = 0` on a
Lie-algebra generating set `s`, then `IsAdSquareZero R L c`. -/
theorem isAdSquareZero_of_lieSpan_eq_top (h2 : ∀ x : L, (2 : ℕ) • x = 0)
    {s : Set L} (hs : LieSubalgebra.lieSpan R L s = ⊤)
    {c : L} (hc : ∀ x ∈ s, ⁅⁅x, c⁆, c⁆ = 0) :
    IsAdSquareZero R L c := by
  have heq : adSqDerivation (R := R) h2 c = 0 := by
    refine LieDerivation.ext_of_lieSpan_eq_top s hs fun x hx ↦ ?_
    rw [adSqDerivation_apply, LieDerivation.zero_apply, pow_two, mul_apply_eq_comp, ad_apply,
      ad_apply]
    have hcomm : ⁅c, ⁅c, x⁆⁆ = ⁅⁅x, c⁆, c⁆ := by
      rw [← lie_skew x c, neg_lie, lie_skew]
    rw [hcomm, hc x hx]
  rw [isAdSquareZero_iff]
  ext x
  have hx := LieDerivation.congr_fun heq x
  simpa only [adSqDerivation_apply, LieDerivation.zero_apply, LinearMap.zero_apply] using hx

end CharTwoDerivation

/-! ### 5. Generalized Jacobi binomial expansion -/

section IteratedCommJacobi

variable {L : Type*} [LieRing L]

private lemma iteratedComm_bracket_right (a x : L) (k : ℕ) :
    iteratedComm ⁅a, x⁆ x k = iteratedComm a x (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedComm_succ ⁅a, x⁆ x k, ih]
    rfl

/-- **Generalized Jacobi binomial expansion**: for any `t, y, x` in a Lie ring `L` and `n : ℕ`,
`⁅t, iteratedComm y x n⁆` equals the alternating binomial sum
`∑ k ∈ Finset.range (n + 1), ((-1) ^ k * n.choose k) •`
`iteratedComm ⁅iteratedComm t x k, y⁆ x (n - k)`. -/
theorem lie_iteratedComm_eq_sum (t y x : L) (n : ℕ) :
    ⁅t, iteratedComm y x n⁆ =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • iteratedComm ⁅iteratedComm t x k, y⁆ x (n - k) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    let g : ℕ → L := fun k ↦ (-1 : ℤ) ^ k • iteratedComm ⁅iteratedComm t x k, y⁆ x (n + 1 - k)
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ⁅((-1 : ℤ) ^ k * (n.choose k : ℤ)) • iteratedComm ⁅iteratedComm t x k, y⁆ x (n - k), x⁆ =
          (n.choose k : ℤ) • g k := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [zsmul_lie, ← iteratedComm_succ, hsub]
      simp only [g, smul_smul, mul_comm]
    have hterm_neg : ∀ k ∈ Finset.range (n + 1),
        -(((-1 : ℤ) ^ k * (n.choose k : ℤ)) •
            iteratedComm ⁅iteratedComm ⁅t, x⁆ x k, y⁆ x (n - k)) =
          (n.choose k : ℤ) • g (k + 1) := by
      intro k _
      have hsub : n - k = n + 1 - (k + 1) := by omega
      rw [iteratedComm_bracket_right, hsub, ← neg_smul]
      simp only [g, smul_smul, pow_succ']
      congr 1
      ring
    have hsplit :
        ⁅t, iteratedComm y x (n + 1)⁆ =
          ⁅⁅t, iteratedComm y x n⁆, x⁆ - ⁅⁅t, x⁆, iteratedComm y x n⁆ := by
      rw [iteratedComm_succ, lie_bracket_right t (iteratedComm y x n) x]
      abel
    rw [hsplit, ih t, ih ⁅t, x⁆, sum_lie, Finset.sum_congr rfl hterm, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, Finset.sum_congr rfl hterm_neg]
    have hcomb :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) • g k) +
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) • g (k + 1) =
          ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) • g k := by
      rw [Finset.sum_range_succ' (fun k ↦ (n.choose k : ℤ) • g k) n,
        Finset.sum_range_succ (fun k ↦ (n.choose k : ℤ) • g (k + 1)) n]
      calc
        ((∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) • g (k + 1)) +
              (n.choose 0 : ℤ) • g 0) +
            ((∑ k ∈ Finset.range n, (n.choose k : ℤ) • g (k + 1)) +
              (n.choose n : ℤ) • g (n + 1))
          = (n.choose 0 : ℤ) • g 0 +
              ∑ k ∈ Finset.range n,
                ((n.choose (k + 1) : ℤ) + (n.choose k : ℤ)) • g (k + 1) +
              (n.choose n : ℤ) • g (n + 1) := by
            simp only [add_smul, Finset.sum_add_distrib]
            abel
        _ = ((n + 1).choose 0 : ℤ) • g 0 +
              ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℤ) • g (k + 1) +
              ((n + 1).choose (n + 1) : ℤ) • g (n + 1) := by
            simp only [Nat.choose_zero_right, Nat.choose_self]
            congr 2
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
        _ = ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) • g k := by
            rw [Finset.sum_range_succ (fun k ↦ ((n + 1).choose k : ℤ) • g k) (n + 1),
              Finset.sum_range_succ' (fun k ↦ ((n + 1).choose k : ℤ) • g k) n]
            abel
    rw [hcomb]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g, smul_smul, mul_comm]

/-- Explicit `n = 2` specialization of `LieAlgebra.lie_iteratedComm_eq_sum`. -/
theorem lie_iteratedComm_two (t y x : L) :
    ⁅t, iteratedComm y x 2⁆ =
      iteratedComm ⁅t, y⁆ x 2 - (2 : ℕ) • ⁅⁅⁅t, x⁆, y⁆, x⁆ + ⁅iteratedComm t x 2, y⁆ := by
  have h := lie_iteratedComm_eq_sum t y x 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [show (-1 : ℤ) ^ 0 * (Nat.choose 2 0 : ℤ) = 1 by decide,
    show (-1 : ℤ) ^ 1 * (Nat.choose 2 1 : ℤ) = -2 by decide,
    show (-1 : ℤ) ^ 2 * (Nat.choose 2 2 : ℤ) = 1 by decide,
    show (2 - 0 : ℕ) = 2 by decide, show (2 - 1 : ℕ) = 1 by decide,
    show (2 - 2 : ℕ) = 0 by decide,
    iteratedComm_zero, iteratedComm_one, neg_smul, ofNat_zsmul] at h
  rw [h]
  abel

/-- Explicit `n = 3` specialization of `LieAlgebra.lie_iteratedComm_eq_sum`. -/
theorem lie_iteratedComm_three (t y x : L) :
    ⁅t, iteratedComm y x 3⁆ =
      iteratedComm ⁅t, y⁆ x 3 - (3 : ℕ) • iteratedComm ⁅⁅t, x⁆, y⁆ x 2 +
        (3 : ℕ) • ⁅⁅iteratedComm t x 2, y⁆, x⁆ - ⁅iteratedComm t x 3, y⁆ := by
  have h := lie_iteratedComm_eq_sum t y x 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [show (-1 : ℤ) ^ 0 * (Nat.choose 3 0 : ℤ) = 1 by decide,
    show (-1 : ℤ) ^ 1 * (Nat.choose 3 1 : ℤ) = -3 by decide,
    show (-1 : ℤ) ^ 2 * (Nat.choose 3 2 : ℤ) = 3 by decide,
    show (-1 : ℤ) ^ 3 * (Nat.choose 3 3 : ℤ) = -1 by decide,
    show (3 - 0 : ℕ) = 3 by decide, show (3 - 1 : ℕ) = 2 by decide,
    show (3 - 2 : ℕ) = 1 by decide, show (3 - 3 : ℕ) = 0 by decide,
    iteratedComm_zero, iteratedComm_one, neg_smul, ofNat_zsmul] at h
  rw [h]
  abel

/-- Explicit `n = 4` specialization of `LieAlgebra.lie_iteratedComm_eq_sum`. -/
theorem lie_iteratedComm_four (t y x : L) :
    ⁅t, iteratedComm y x 4⁆ =
      iteratedComm ⁅t, y⁆ x 4 - (4 : ℕ) • iteratedComm ⁅⁅t, x⁆, y⁆ x 3 +
        (6 : ℕ) • iteratedComm ⁅iteratedComm t x 2, y⁆ x 2 -
        (4 : ℕ) • ⁅⁅iteratedComm t x 3, y⁆, x⁆ + ⁅iteratedComm t x 4, y⁆ := by
  have h := lie_iteratedComm_eq_sum t y x 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [show (-1 : ℤ) ^ 0 * (Nat.choose 4 0 : ℤ) = 1 by decide,
    show (-1 : ℤ) ^ 1 * (Nat.choose 4 1 : ℤ) = -4 by decide,
    show (-1 : ℤ) ^ 2 * (Nat.choose 4 2 : ℤ) = 6 by decide,
    show (-1 : ℤ) ^ 3 * (Nat.choose 4 3 : ℤ) = -4 by decide,
    show (-1 : ℤ) ^ 4 * (Nat.choose 4 4 : ℤ) = 1 by decide,
    show (4 - 0 : ℕ) = 4 by decide, show (4 - 1 : ℕ) = 3 by decide,
    show (4 - 2 : ℕ) = 2 by decide, show (4 - 3 : ℕ) = 1 by decide,
    show (4 - 4 : ℕ) = 0 by decide,
    iteratedComm_zero, iteratedComm_one, neg_smul, ofNat_zsmul] at h
  rw [h]
  abel

end IteratedCommJacobi

/-! ### 6. Nonexistence of square-zero adjoint and sandwich elements in `sl` and `psl` -/

namespace SpecialLinear

section NoSandwich

private lemma double_lie_single_apply {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (A : sl n F) {i j : n} (hij : i ≠ j) (p q : n) :
    (⁅A, ⁅A, single i j hij (1 : F)⁆⁆ : sl n F).val p q =
      (A.val * A.val) p i * (if q = j then 1 else 0) -
        (2 : F) * (A.val p i * A.val j q) +
        (if p = i then 1 else 0) * (A.val * A.val) j q := by
  rw [sl_bracket, sl_bracket, val_single]
  set M := A.val
  set E := Matrix.single i j (1 : F)
  have hM : M * (M * E - E * M) - (M * E - E * M) * M =
      (M * M) * E - (2 : F) • (M * E * M) + E * (M * M) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc M M E,
      ← Matrix.mul_assoc M E M, Matrix.mul_assoc E M M, two_smul]
    ext r s
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hM]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ((M * M) * E) p q = (M * M) p i * (if q = j then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [E, hki.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    by_cases hqj : q = j
    · simp [E, hqj]
    · simp [E, hqj, Ne.symm hqj]
  have h2 : (M * E * M) p q = M p i * M j q := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [E, Matrix.mul_apply, hki.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun l _ hlj ↦ by simp [E, hlj.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp [E]
  have h3 : (E * (M * M)) p q = (if p = i then 1 else 0) * (M * M) j q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp [E, hkj.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    by_cases hpi : p = i
    · simp [E, hpi]
    · simp [E, hpi, Ne.symm hpi]
  rw [h1, h2, h3]

/-- Over any field `F` with `(2 : F) ≠ 0`, `psl n F` has no nonzero square-zero adjoint
elements. -/
theorem not_isAdSquareZero_psl {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) {c : psl n F} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (psl n F) c := by
  intro had
  obtain ⟨A, rfl⟩ := mkPsl_surjective n F c
  have hne : A ∉ scalarCenter n F := by simpa [mkPsl_eq_zero_iff] using hc
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · apply hne
    refine mem_scalarCenter_iff.mpr ⟨0, ?_⟩
    ext i
    exact hn.elim i
  have hsq : ∀ {i j : n} (hij : i ≠ j),
      ∃ lam : F, (⁅A, ⁅A, single i j hij (1 : F)⁆⁆ : sl n F).val = lam • (1 : Matrix n n F) := by
    intro i j hij
    have h0 : ⁅mkPsl n F A, ⁅mkPsl n F A, mkPsl n F (single i j hij (1 : F))⁆⁆ = 0 :=
      (isAdSquareZero_iff_forall_lie_lie_left.mp had) _
    rw [← LieHom.map_lie, ← LieHom.map_lie, mkPsl_eq_zero_iff, mem_scalarCenter_iff] at h0
    exact h0
  have hoff : ∀ {i j : n}, i ≠ j → A.val j i = 0 := by
    intro i j hij
    obtain ⟨lam, hlam⟩ := hsq hij
    have hent := congrFun (congrFun hlam j) i
    rw [double_lie_single_apply A hij j i] at hent
    simp only [hij.symm, hij, ↓reduceIte, mul_zero, zero_mul, Matrix.smul_apply,
      Matrix.one_apply_ne hij.symm, smul_zero] at hent
    have hent' : 2 * (A.val j i * A.val j i) = 0 := by
      calc
        2 * (A.val j i * A.val j i) = -(0 - 2 * (A.val j i * A.val j i) + 0) := by ring
        _ = 0 := by rw [hent, neg_zero]
    have hmul : A.val j i * A.val j i = 0 := (mul_eq_zero.mp hent').resolve_left h2
    exact mul_self_eq_zero.mp hmul
  have hdiag : ∀ {i j : n}, i ≠ j → A.val i i = A.val j j := by
    intro i j hij
    obtain ⟨lam, hlam⟩ := hsq hij
    have hent := congrFun (congrFun hlam i) j
    rw [double_lie_single_apply A hij i j] at hent
    simp only [↓reduceIte, mul_one, one_mul, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_zero] at hent
    have hii : (A.val * A.val) i i = A.val i i * A.val i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rw [hoff hki.symm, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ i)).elim
    have hjj : (A.val * A.val) j j = A.val j j * A.val j j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro k _ hkj
        rw [hoff hkj.symm, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    rw [hii, hjj] at hent
    have hsub : (A.val i i - A.val j j) * (A.val i i - A.val j j) = 0 := by
      calc
        (A.val i i - A.val j j) * (A.val i i - A.val j j) =
            A.val i i * A.val i i - 2 * (A.val i i * A.val j j) + A.val j j * A.val j j := by
          ring
        _ = 0 := hent
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hsub)
  apply hne
  refine mem_scalarCenter_iff.mpr ⟨A.val i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hdiag hi]
  · simp [hij, hoff (Ne.symm hij)]

/-- Over any field `F` with `(2 : F) ≠ 0`, `psl n F` has no sandwich elements. -/
theorem not_isSandwich_psl {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) (c : psl n F) :
    ¬ IsSandwich F (psl n F) c :=
  fun h ↦ not_isAdSquareZero_psl h2 h.ne_zero h.isAdSquareZero

/-- Over any field `F` with `(2 : F) ≠ 0` and `(Fintype.card n : F) ≠ 0`, `sl n F` has no nonzero
square-zero adjoint elements. -/
theorem not_isAdSquareZero_sl {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) (hn : (Fintype.card n : F) ≠ 0) {c : sl n F} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (sl n F) c := by
  intro had
  have hmk : mkPsl n F c ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := mem_scalarCenter_iff.mp (mkPsl_eq_zero_iff.mp h0)
    have htr : a * (Fintype.card n : F) = 0 := by
      have hct := mem_sl_iff.mp c.property
      rwa [ha, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at hct
    have ha0 : a = 0 := (mul_eq_zero.mp htr).resolve_right hn
    exact hc (Subtype.ext (by simpa [ha0] using ha))
  exact not_isAdSquareZero_psl h2 hmk (had.of_surjective (mkPsl n F) (mkPsl_surjective n F))

/-- Over any field `F` with `(2 : F) ≠ 0` and `(Fintype.card n : F) ≠ 0`, `sl n F` has no
sandwich elements. -/
theorem not_isSandwich_sl {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) (hn : (Fintype.card n : F) ≠ 0) (c : sl n F) :
    ¬ IsSandwich F (sl n F) c :=
  fun h ↦ not_isAdSquareZero_sl h2 hn h.ne_zero h.isAdSquareZero

end NoSandwich

end SpecialLinear

end LieAlgebra

/-! ### 7. Positive and negative witnesses -/

namespace LieAlgebra

section HeisenbergWitness

open TauCeti

/-- Over any commutative ring `R`, the central generator `TauCeti.heisenbergZ R` has square-zero
adjoint action in `TauCeti.heisenberg R`. -/
theorem isAdSquareZero_heisenbergZ (R : Type*) [CommRing R] :
    IsAdSquareZero R (heisenberg R) (heisenbergZ R) :=
  isAdSquareZero_iff_forall_lie_lie_left.mpr fun x ↦ by simp

/-- Over any nontrivial commutative ring `R`, the central generator `TauCeti.heisenbergZ R` is a
sandwich element of `TauCeti.heisenberg R`. -/
theorem isSandwich_heisenbergZ (R : Type*) [CommRing R] [Nontrivial R] :
    IsSandwich R (heisenberg R) (heisenbergZ R) :=
  isSandwich_iff_forall_lie.mpr
    ⟨heisenbergZ_ne_zero, fun x ↦ by simp, fun u z ↦ by simp⟩

end HeisenbergWitness

end LieAlgebra

namespace LieAlgebra.SpecialLinear

/-- In `sl (Fin 2) ℚ`, no nonzero element has square-zero adjoint action. -/
theorem not_isAdSquareZero_sl_fin_two_rat {c : sl (Fin 2) ℚ} (hc : c ≠ 0) :
    ¬ LieAlgebra.IsAdSquareZero ℚ (sl (Fin 2) ℚ) c :=
  not_isAdSquareZero_sl (by norm_num) (by norm_num) hc

/-- In `sl (Fin 2) ℚ`, no element is a sandwich element. -/
theorem not_isSandwich_sl_fin_two_rat (c : sl (Fin 2) ℚ) :
    ¬ LieAlgebra.IsSandwich ℚ (sl (Fin 2) ℚ) c :=
  not_isSandwich_sl (by norm_num) (by norm_num) c

/-- In `psl (Fin 2) ℚ`, no nonzero element has square-zero adjoint action. -/
theorem not_isAdSquareZero_psl_fin_two_rat {c : psl (Fin 2) ℚ} (hc : c ≠ 0) :
    ¬ LieAlgebra.IsAdSquareZero ℚ (psl (Fin 2) ℚ) c :=
  not_isAdSquareZero_psl (by norm_num) hc

/-- In `psl (Fin 2) ℚ`, no element is a sandwich element. -/
theorem not_isSandwich_psl_fin_two_rat (c : psl (Fin 2) ℚ) :
    ¬ LieAlgebra.IsSandwich ℚ (psl (Fin 2) ℚ) c :=
  not_isSandwich_psl (by norm_num) c

end LieAlgebra.SpecialLinear
