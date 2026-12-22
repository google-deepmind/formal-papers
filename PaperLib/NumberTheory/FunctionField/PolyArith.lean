module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Polynomial Norm, Euler Totient, Divisor Sums, and Degree-Slice Averages over Finite Fields

Arithmetic functions and degree-slice summation identities on `F[X]` over a field `F`
(specializing to a finite field of cardinality `q = Nat.card F`):

1. **Polynomial norm (`Polynomial.polyNorm`)**: `q ^ f.natDegree` for `f ≠ 0` and `0` at `0`,
   complete multiplicativity, scalar invariance, positivity, and `|F[X] ⧸ (f)| = polyNorm f`.
2. **Polynomial Euler totient (`Polynomial.polyTotient`)**: `|(F[X] ⧸ (f))ˣ|` for `f ≠ 0` and `0`
   at `0`, reduced-residue characterizations, coprime multiplicativity, and prime-power formula.
3. **Monic divisors, divisor sum, and divisor count (`monicDivisors`, `polyDivisorSum`,
   `polyDivisorCount`)**: coprime multiplicativity, prime-power evaluations, Gauss divisor-sum
   identity `∑ g ∈ monicDivisors f, polyTotient g = polyNorm f`, and pointwise bound
   `polyTotient f * polyDivisorSum f ≤ polyNorm f ^ 2`.
4. **Degree-slice sets and averages (`polysOfNatDegree`, `monicPolysOfNatDegree`)**: exact
   cardinalities, exact `polyTotient` sums (`ℕ` and `ℝ`), weighted `polyDivisorSum` bounds (`ℕ`
   and `ℝ`), exact and weighted `polyDivisorCount` sums, and `ZMod 2` witnesses.

## Main declarations

* `Polynomial.polyNorm`, `Polynomial.polyNorm_mul`, `Polynomial.polyNorm_pow`,
  `Polynomial.polyNorm_pos_iff`, `Polynomial.natCard_quotient_span_eq_polyNorm`.
* `Polynomial.polyTotient`, `Polynomial.polyTotient_eq_card_degree_lt_coprime`,
  `Polynomial.polyTotient_eq_card_natDegree_lt_coprime`, `Polynomial.polyTotient_C_mul`,
  `Polynomial.polyTotient_mul_of_isCoprime`, `Polynomial.polyTotient_prime_pow`.
* `Polynomial.monicDivisors`, `Polynomial.sum_monicDivisors_polyTotient`,
  `Polynomial.polyDivisorSum`, `Polynomial.polyDivisorCount`,
  `Polynomial.polyTotient_mul_polyDivisorSum_le`.
* `Polynomial.polysOfNatDegree`, `Polynomial.monicPolysOfNatDegree`,
  `Polynomial.sum_monicPolysOfNatDegree_polyTotient`,
  `Polynomial.sum_polysOfNatDegree_polyTotient`,
  `Polynomial.sum_polysOfNatDegree_polyTotient_mul_polyDivisorSum_le`,
  `Polynomial.sum_polysOfNatDegree_polyDivisorCount`,
  `Polynomial.sum_polysOfNatDegree_polyTotient_mul_polyDivisorCount_le`.

## References

* Noy Soffer Aranov, Taehyeong Kim, *Hausdorff dimension of singular vectors in function
  fields*, arXiv:2405.11274 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### 1. Polynomial Norm -/

section PolyNormField

variable {F : Type*} [Field F]

/-- Polynomial norm `|f| = |F| ^ deg(f)` for `f ≠ 0`, and `0` at `f = 0`. -/
noncomputable def polyNorm (f : F[X]) : ℕ := by
  classical exact if f = 0 then 0 else Nat.card F ^ f.natDegree

/-- Definitional unfolding of `polyNorm`. -/
theorem polyNorm_def (f : F[X]) [Decidable (f = 0)] :
    polyNorm f = if f = 0 then 0 else Nat.card F ^ f.natDegree := by
  unfold polyNorm; split_ifs <;> rfl

@[simp, grind =] theorem polyNorm_zero : polyNorm (0 : F[X]) = 0 := by classical simp [polyNorm_def]

/-- For nonzero `f : F[X]`, `polyNorm f = Nat.card F ^ f.natDegree`. -/
theorem polyNorm_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    polyNorm f = Nat.card F ^ f.natDegree := by classical simp [polyNorm_def, hf]

@[simp, grind =] theorem polyNorm_one : polyNorm (1 : F[X]) = 1 := by
  rw [polyNorm_of_ne_zero one_ne_zero, natDegree_one, pow_zero]

@[simp, grind =] theorem polyNorm_C (c : F) [Decidable (c = 0)] :
    polyNorm (C c) = if c = 0 then 0 else 1 := by
  split_ifs with hc
  · simp [hc]
  · rw [polyNorm_of_ne_zero (C_ne_zero.mpr hc), natDegree_C, pow_zero]

/-- Nonzero constant polynomials have norm `1`. -/
theorem polyNorm_C_of_ne_zero {c : F} (hc : c ≠ 0) : polyNorm (C c) = 1 := by classical simp [hc]

@[simp, grind =] theorem polyNorm_X : polyNorm (X : F[X]) = Nat.card F := by
  rw [polyNorm_of_ne_zero X_ne_zero, natDegree_X, pow_one]

/-- Complete multiplicativity of `polyNorm` on `F[X]`. -/
@[simp, grind =] theorem polyNorm_mul (f g : F[X]) :
    polyNorm (f * g) = polyNorm f * polyNorm g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  rw [polyNorm_of_ne_zero (mul_ne_zero hf hg), polyNorm_of_ne_zero hf, polyNorm_of_ne_zero hg,
    Polynomial.natDegree_mul hf hg, pow_add]

/-- Power law `polyNorm (f ^ n) = polyNorm f ^ n` on `F[X]`. -/
@[simp, grind =] theorem polyNorm_pow (f : F[X]) (n : ℕ) : polyNorm (f ^ n) = polyNorm f ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, polyNorm_mul, ih, pow_succ]

/-- Scaling by a nonzero constant preserves `polyNorm`. -/
theorem polyNorm_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) : polyNorm (C c * f) = polyNorm f := by
  rw [polyNorm_mul, polyNorm_C_of_ne_zero hc, one_mul]

/-- Associated polynomials have equal `polyNorm`. -/
theorem polyNorm_associated {f g : F[X]} (h : Associated f g) : polyNorm f = polyNorm g := by
  by_cases hf : f = 0
  · rw [hf, h.eq_zero_iff.mp hf]
  · have hg : g ≠ 0 := fun hg0 ↦ hf (h.eq_zero_iff.mpr hg0)
    rw [polyNorm_of_ne_zero hf, polyNorm_of_ne_zero hg,
      Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated h)]

/-- For monic `f : F[X]`, `polyNorm f = Nat.card F ^ f.natDegree`. -/
theorem Monic.polyNorm {f : F[X]} (hf : f.Monic) : polyNorm f = Nat.card F ^ f.natDegree :=
  polyNorm_of_ne_zero hf.ne_zero

private theorem monicAssociate_spec {f : F[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).Monic ∧ Associated f (C f.leadingCoeff⁻¹ * f) := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  refine ⟨?_, (associated_unit_mul_left f _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm⟩
  rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]

private noncomputable def quotientSpanEquivDegreeLt {f : F[X]} (hf : f ≠ 0) :
    {g : F[X] // g.degree < f.degree} ≃ (F[X] ⧸ Ideal.span {f}) := by
  let m : F[X] := C f.leadingCoeff⁻¹ * f
  have ⟨hm, hassoc⟩ := monicAssociate_spec hf
  have hdeg : m.degree = f.degree := (Polynomial.degree_eq_degree_of_associated hassoc).symm
  have hspan : Ideal.span {f} = Ideal.span {m} := Ideal.span_singleton_eq_span_singleton.mpr hassoc
  refine Equiv.ofBijective (fun g ↦ Ideal.Quotient.mk (Ideal.span {f}) g.val)
    ⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq ↦ ?_, fun x ↦ ?_⟩
  · rw [hspan, Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
    apply Subtype.ext; by_contra hne
    have hlt : (g₁ - g₂).degree < m.degree := by
      rw [hdeg]; exact (degree_sub_le g₁ g₂).trans_lt (max_lt hg₁ hg₂)
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd heq (sub_ne_zero.mpr hne)) hlt
  · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨⟨h %ₘ m, hdeg ▸ Polynomial.degree_modByMonic_lt h hm⟩, ?_⟩
    rw [hspan, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdiv := Polynomial.modByMonic_add_div h m
    exact ⟨-(h /ₘ m), by
      calc h %ₘ m - h = (h %ₘ m + m * (h /ₘ m)) - h - m * (h /ₘ m) := by ring
        _ = m * -(h /ₘ m) := by rw [hdiv]; ring⟩

private noncomputable def degreeLtEquivFun {f : F[X]} (hf : f ≠ 0) :
    {g : F[X] // g.degree < f.degree} ≃ (Fin f.natDegree → F) where
  toFun g := Polynomial.degreeLTEquiv F f.natDegree
    ⟨g.val, Polynomial.mem_degreeLT.mpr (Polynomial.degree_eq_natDegree hf ▸ g.property)⟩
  invFun v := ⟨((Polynomial.degreeLTEquiv F f.natDegree).symm v).val, by
    rw [Polynomial.degree_eq_natDegree hf]
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F f.natDegree).symm v).property⟩
  left_inv g := Subtype.ext <| by
    change (((Polynomial.degreeLTEquiv F f.natDegree).symm
      ((Polynomial.degreeLTEquiv F f.natDegree) ⟨g.val, _⟩)).val) = g.val
    rw [LinearEquiv.symm_apply_apply]
  right_inv v := (Polynomial.degreeLTEquiv F f.natDegree).apply_symm_apply v

/-- For nonzero `f : F[X]`, the quotient ring `F[X] ⧸ (f)` has cardinality `polyNorm f`. -/
theorem natCard_quotient_span_eq_polyNorm {f : F[X]} (hf : f ≠ 0) :
    Nat.card (F[X] ⧸ Ideal.span {f}) = polyNorm f := by
  rw [← Nat.card_congr (quotientSpanEquivDegreeLt hf), Nat.card_congr (degreeLtEquivFun hf),
    Nat.card_fun, Nat.card_fin, polyNorm_of_ne_zero hf]

end PolyNormField

section PolyNormFinite

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F`, `polyNorm f` is strictly positive if and only if `f ≠ 0`. -/
@[simp, grind =] theorem polyNorm_pos_iff {f : F[X]} : 0 < polyNorm f ↔ f ≠ 0 := by
  by_cases hf : f = 0; · simp [hf]
  exact ⟨fun _ ↦ hf, fun _ ↦ polyNorm_of_ne_zero hf ▸ pow_pos Nat.card_pos _⟩

@[simp, grind =] theorem polyNorm_eq_zero_iff {f : F[X]} : polyNorm f = 0 ↔ f = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  · simp [hf, (polyNorm_pos_iff.mpr hf).ne']

/-- Every nonzero polynomial over a finite field has `1 ≤ polyNorm f`. -/
theorem one_le_polyNorm {f : F[X]} (hf : f ≠ 0) : 1 ≤ polyNorm f := polyNorm_pos_iff.mpr hf

/-- Every polynomial of positive degree over a finite field has `2 ≤ polyNorm f`. -/
theorem two_le_polyNorm_of_natDegree_pos {f : F[X]} (hd : 1 ≤ f.natDegree) :
    2 ≤ polyNorm f := by
  have hf : f ≠ 0 := by intro h; simp [h] at hd
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [polyNorm_of_ne_zero hf]
  exact hq.trans (by simpa using Nat.pow_le_pow_right (by omega) hd)

end PolyNormFinite

/-! ### 2. Polynomial Euler Totient -/

section PolyTotientField

variable {F : Type*} [Field F]

/-- Polynomial Euler totient `|(F[X] ⧸ (f))ˣ|` for `f ≠ 0`, and `0` at `f = 0`. -/
noncomputable def polyTotient (f : F[X]) : ℕ := by
  classical exact if f = 0 then 0 else Nat.card (F[X] ⧸ Ideal.span {f})ˣ

/-- Definitional unfolding of `polyTotient`. -/
theorem polyTotient_def (f : F[X]) [Decidable (f = 0)] :
    polyTotient f = if f = 0 then 0 else Nat.card (F[X] ⧸ Ideal.span {f})ˣ := by
  unfold polyTotient; split_ifs <;> rfl

@[simp, grind =] theorem polyTotient_zero : polyTotient (0 : F[X]) = 0 := by
  classical simp [polyTotient_def]

/-- For nonzero `f : F[X]`, `polyTotient f` is the order of `(F[X] ⧸ (f))ˣ`. -/
theorem polyTotient_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    polyTotient f = Nat.card (F[X] ⧸ Ideal.span {f})ˣ := by classical simp [polyTotient_def, hf]

@[simp, grind =] theorem polyTotient_one : polyTotient (1 : F[X]) = 1 := by
  rw [polyTotient_of_ne_zero one_ne_zero, Ideal.span_singleton_one]
  have : Subsingleton (F[X] ⧸ (⊤ : Ideal F[X])) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

/-- Associated polynomials have equal `polyTotient`. -/
theorem polyTotient_associated {f g : F[X]} (h : Associated f g) :
    polyTotient f = polyTotient g := by
  by_cases hf : f = 0; · rw [hf, h.eq_zero_iff.mp hf]
  have hg : g ≠ 0 := fun hg0 ↦ hf (h.eq_zero_iff.mpr hg0)
  rw [polyTotient_of_ne_zero hf, polyTotient_of_ne_zero hg,
    Ideal.span_singleton_eq_span_singleton.mpr h]

/-- Scaling by a nonzero constant preserves `polyTotient`. -/
theorem polyTotient_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyTotient (C c * f) = polyTotient f :=
  polyTotient_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))

/-- Nonzero constant polynomials have Euler totient `1`. -/
theorem polyTotient_C_of_ne_zero {c : F} (hc : c ≠ 0) : polyTotient (C c) = 1 := by
  simpa using polyTotient_C_mul hc (1 : F[X])

/-- Multiplicativity of `polyTotient` on coprime polynomials via the Chinese Remainder Theorem. -/
theorem polyTotient_mul_of_isCoprime {f g : F[X]} (hfg : IsCoprime f g) :
    polyTotient (f * g) = polyTotient f * polyTotient g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  obtain ⟨u, v, huv⟩ := hfg
  have hcop : IsCoprime (Ideal.span {f}) (Ideal.span {g}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨u * f, Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩,
      v * g, Ideal.mem_span_singleton.mpr ⟨v, mul_comm _ _⟩, huv⟩
  rw [polyTotient_of_ne_zero (mul_ne_zero hf hg), polyTotient_of_ne_zero hf,
    polyTotient_of_ne_zero hg, ← Ideal.span_singleton_mul_span_singleton]
  exact (Nat.card_congr ((Units.mapEquiv
    (Ideal.quotientMulEquivQuotientProd _ _ hcop).toMulEquiv).trans
    MulEquiv.prodUnits).toEquiv).trans (Nat.card_prod _ _)

private theorem isUnit_quotient_mk_iff_isCoprime (f g : F[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f}) g) ↔ IsCoprime f g := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (F[X] ⧸ Ideal.span {f})ˣ).val
    have hmem : g * v - 1 ∈ Ideal.span {f} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hv,
        Units.mul_inv, sub_self]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨-a, v, by calc -a * f + v * g = (g * v - 1) - f * a + 1 := by ring
      _ = 1 := by rw [ha]; ring⟩
  · refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {f}) b, ?_⟩
    have hz : Ideal.Quotient.mk (Ideal.span {f}) (a * f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩)
    rw [← map_mul, mul_comm, ← zero_add (Ideal.Quotient.mk _ (b * g)), ← hz, ← map_add, hab,
      map_one]

private theorem degree_lt_iff_natDegree_lt {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.degree < q.degree ↔ p.natDegree < q.natDegree := by
  rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq, Nat.cast_lt]

/-- Reduced-residue characterization of `polyTotient`: for nonzero `f : F[X]`, `polyTotient f`
counts polynomials `g` of degree strictly below `f.degree` coprime to `f`. -/
theorem polyTotient_eq_card_degree_lt_coprime {f : F[X]} (hf : f ≠ 0) :
    polyTotient f = Nat.card {g : F[X] | g.degree < f.degree ∧ IsCoprime f g} := by
  rw [polyTotient_of_ne_zero hf]
  let e := (quotientSpanEquivDegreeLt hf).symm
  have he_mk : ∀ g : {g : F[X] // g.degree < f.degree},
      Ideal.Quotient.mk (Ideal.span {f}) g.val = e.symm g := fun _ ↦ rfl
  refine (Nat.card_congr (Equiv.ofBijective
    (fun g : {g : F[X] | g.degree < f.degree ∧ IsCoprime f g} ↦
      ((isUnit_quotient_mk_iff_isCoprime f g.val).mpr g.property.2).unit)
    ⟨fun ⟨g₁, hg₁, _⟩ ⟨g₂, hg₂, _⟩ h ↦ ?_, fun u ↦ ?_⟩)).symm
  · have hsub : (⟨g₁, hg₁⟩ : {g : F[X] // g.degree < f.degree}) = ⟨g₂, hg₂⟩ :=
      e.symm.injective (congrArg Units.val h)
    exact Subtype.ext (congrArg (fun x : {g : F[X] // g.degree < f.degree} ↦ x.val) hsub)
  refine ⟨⟨(e u.val).val, (e u.val).property, ?_⟩, ?_⟩
  · rw [← isUnit_quotient_mk_iff_isCoprime, he_mk, e.symm_apply_apply]; exact u.isUnit
  · apply Units.ext; change Ideal.Quotient.mk _ _ = _; rw [he_mk, e.symm_apply_apply]

/-- When `1 ≤ f.natDegree`, every polynomial coprime to `f` is nonzero, so `polyTotient f` counts
nonzero polynomials `g` with `g.natDegree < f.natDegree` and `IsCoprime f g`. -/
theorem polyTotient_eq_card_natDegree_lt_coprime {f : F[X]} (hd : 1 ≤ f.natDegree) :
    polyTotient f = Nat.card {g : F[X] | g ≠ 0 ∧ g.natDegree < f.natDegree ∧ IsCoprime f g} := by
  have hf : f ≠ 0 := by intro h; simp [h] at hd
  have hset : {g : F[X] | g.degree < f.degree ∧ IsCoprime f g} =
      {g : F[X] | g ≠ 0 ∧ g.natDegree < f.natDegree ∧ IsCoprime f g} := by
    ext g; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hdeg, hcop⟩ ↦ ?_, fun ⟨hg0, hnat, hcop⟩ ↦
      ⟨(degree_lt_iff_natDegree_lt hg0 hf).mpr hnat, hcop⟩⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      have := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hcop); omega
    exact ⟨hg0, (degree_lt_iff_natDegree_lt hg0 hf).mp hdeg, hcop⟩
  rw [polyTotient_eq_card_degree_lt_coprime hf, hset]

end PolyTotientField

section PolyTotientFinite

variable {F : Type*} [Field F] [Finite F]

/-- For every `f : F[X]`, `polyTotient f ≤ polyNorm f`. -/
theorem polyTotient_le_polyNorm (f : F[X]) : polyTotient f ≤ polyNorm f := by
  by_cases hf : f = 0; · simp [hf]
  have : Finite (F[X] ⧸ Ideal.span {f}) :=
    Finite.of_equiv _ ((quotientSpanEquivDegreeLt hf).symm.trans (degreeLtEquivFun hf)).symm
  rw [polyTotient_of_ne_zero hf, ← natCard_quotient_span_eq_polyNorm hf]
  exact Nat.card_le_card_of_injective Units.val Units.val_injective

/-- Prime-power formula for `polyTotient`: for irreducible `P : F[X]` and `1 ≤ k`,
`polyTotient (P ^ k) = polyNorm P ^ k - polyNorm P ^ (k - 1)`. -/
theorem polyTotient_prime_pow {P : F[X]} (hP : Irreducible P) {k : ℕ} (hk : 1 ≤ k) :
    polyTotient (P ^ k) = polyNorm P ^ k - polyNorm P ^ (k - 1) := by
  classical
  have hP0 : P ≠ 0 := hP.ne_zero
  have hPk0 : P ^ k ≠ 0 := pow_ne_zero k hP0
  have hPk1 : P ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hP0
  have hPk_deg : (P ^ k).natDegree = P.natDegree + (P ^ (k - 1)).natDegree := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', Polynomial.natDegree_mul hP0 hPk1]
  have : Finite {g : F[X] // g.degree < (P ^ k).degree} :=
    Finite.of_equiv _ (degreeLtEquivFun hPk0).symm
  have hcard_lt : ∀ {q : F[X]} (hq : q ≠ 0),
      Nat.card {g : F[X] // g.degree < q.degree} = polyNorm q := fun hq ↦ by
    rw [Nat.card_congr (degreeLtEquivFun hq), Nat.card_fun, Nat.card_fin, polyNorm_of_ne_zero hq]
  have hcop_iff : ∀ g : F[X], IsCoprime (P ^ k) g ↔ ¬ P ∣ g := fun g ↦ by
    rw [IsCoprime.pow_left_iff (by omega), ← isRelPrime_iff_isCoprime]
    refine ⟨fun hrel hdvd ↦ hP.not_isUnit (hrel dvd_rfl hdvd), fun hndvd d hdP hdg ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hdP
    exact (hP.isUnit_or_isUnit rfl).resolve_right fun ⟨u, hu⟩ ↦
      hndvd (dvd_trans ⟨↑u⁻¹, by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hdg)
  let S_dvd := {g : {g : F[X] // g.degree < (P ^ k).degree} // P ∣ g.val}
  let S_cop := {g : {g : F[X] // g.degree < (P ^ k).degree} // ¬ P ∣ g.val}
  have htot_eq : polyTotient (P ^ k) = Nat.card S_cop := by
    rw [polyTotient_eq_card_degree_lt_coprime hPk0]
    exact Nat.card_congr (Equiv.ofBijective
      (fun x ↦ (⟨⟨x.val, x.property.1⟩, (hcop_iff x.val).mp x.property.2⟩ : S_cop))
      ⟨fun x₁ x₂ h ↦ Subtype.ext (congrArg (fun z : S_cop ↦ z.val.val) h),
        fun ⟨⟨g, hdeg⟩, hndvd⟩ ↦ ⟨⟨g, hdeg, (hcop_iff g).mpr hndvd⟩, rfl⟩⟩)
  have hdvd_eq : Nat.card S_dvd = polyNorm P ^ (k - 1) := by
    rw [← polyNorm_pow, ← hcard_lt hPk1]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun h : {h : F[X] // h.degree < (P ^ (k - 1)).degree} ↦
        (⟨⟨P * h.val, ?_⟩, dvd_mul_right P h.val⟩ : S_dvd))
      ⟨fun h₁ h₂ heq ↦
        Subtype.ext (mul_right_injective₀ hP0 (congrArg (fun z : S_dvd ↦ z.val.val) heq)),
        fun ⟨⟨g, hdeg⟩, ⟨h, hg⟩⟩ ↦ ⟨⟨h, ?_⟩, Subtype.ext (Subtype.ext hg.symm)⟩⟩)).symm
    · by_cases hh0 : h.val = 0
      · rw [hh0, mul_zero, degree_zero, Polynomial.degree_eq_natDegree hPk0]
        exact WithBot.bot_lt_coe _
      · rw [degree_lt_iff_natDegree_lt (mul_ne_zero hP0 hh0) hPk0,
          Polynomial.natDegree_mul hP0 hh0, hPk_deg]
        have := (degree_lt_iff_natDegree_lt hh0 hPk1).mp h.property; omega
    · by_cases hh0 : h = 0
      · rw [hh0, degree_zero, Polynomial.degree_eq_natDegree hPk1]; exact WithBot.bot_lt_coe _
      · rw [degree_lt_iff_natDegree_lt hh0 hPk1]
        have hm := (degree_lt_iff_natDegree_lt (mul_ne_zero hP0 hh0) hPk0).mp (hg ▸ hdeg)
        rw [Polynomial.natDegree_mul hP0 hh0, hPk_deg] at hm; omega
  have hsum : Nat.card S_dvd + Nat.card S_cop = polyNorm P ^ k := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun x : {g : F[X] //
      g.degree < (P ^ k).degree} ↦ P ∣ x.val)), hcard_lt hPk0, polyNorm_pow]
  rw [htot_eq]; omega

/-- For irreducible `P : F[X]`, `polyTotient P = polyNorm P - 1`. -/
theorem polyTotient_irreducible {P : F[X]} (hP : Irreducible P) :
    polyTotient P = polyNorm P - 1 := by simpa using polyTotient_prime_pow hP le_rfl

end PolyTotientFinite

/-! ### 3. Monic Divisors, Divisor Sum, and Divisor Count -/

section MonicDivisorsField

variable {F : Type*} [Field F]

/-- Finite set of monic divisors of `f : F[X]` (`∅` at `f = 0`). -/
noncomputable def monicDivisors (f : F[X]) : Finset F[X] := by
  classical
  exact if f = 0 then ∅ else
    (UniqueFactorizationMonoid.normalizedFactors f).powerset.toFinset.image Multiset.prod

@[simp, grind =] theorem monicDivisors_zero : monicDivisors (0 : F[X]) = ∅ := by
  classical simp [monicDivisors]

/-- Membership characterization: `g ∈ monicDivisors f ↔ f ≠ 0 ∧ g.Monic ∧ g ∣ f`. -/
@[simp, grind =] theorem mem_monicDivisors_iff {f g : F[X]} :
    g ∈ monicDivisors f ↔ f ≠ 0 ∧ g.Monic ∧ g ∣ f := by
  classical
  by_cases hf : f = 0; · simp [hf]
  simp only [monicDivisors, hf, ↓reduceIte, Finset.mem_image, Multiset.mem_toFinset,
    Multiset.mem_powerset, ne_eq, not_false_eq_true, true_and]
  have hassoc_f := UniqueFactorizationMonoid.prod_normalizedFactors hf
  refine ⟨?_, fun ⟨hgm, hdvd⟩ ↦ ?_⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨by simpa using Polynomial.monic_multiset_prod_of_monic t id fun P hP ↦
      ((Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_of_le ht hP)).2.1,
      hassoc_f.dvd_iff_dvd_right.mp (Multiset.prod_dvd_prod_of_le ht)⟩
  · refine ⟨UniqueFactorizationMonoid.normalizedFactors g,
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hgm.ne_zero hf).mp hdvd, Polynomial.eq_of_monic_of_associated
      (by simpa using Polynomial.monic_multiset_prod_of_monic _ id fun P hP ↦
        ((Polynomial.mem_normalizedFactors_iff hgm.ne_zero).mp hP).2.1) hgm
      (UniqueFactorizationMonoid.prod_normalizedFactors hgm.ne_zero)⟩

/-- For nonzero `f : F[X]`, `g ∈ monicDivisors f ↔ g.Monic ∧ g ∣ f`. -/
theorem mem_monicDivisors_of_ne_zero {f g : F[X]} (hf : f ≠ 0) :
    g ∈ monicDivisors f ↔ g.Monic ∧ g ∣ f := by rw [mem_monicDivisors_iff, and_iff_right hf]

@[simp, grind =] theorem monicDivisors_one : monicDivisors (1 : F[X]) = {1} := by
  ext g; rw [mem_monicDivisors_of_ne_zero one_ne_zero, Finset.mem_singleton]
  refine ⟨fun ⟨hgm, hdvd⟩ ↦ ?_, ?_⟩
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hc] at hgm ⊢; rw [Monic.def, leadingCoeff_C] at hgm; rw [hgm, C_1]
  · rintro rfl; exact ⟨monic_one, dvd_rfl⟩

/-- Associated polynomials have identical `monicDivisors`. -/
theorem monicDivisors_associated {f g : F[X]} (h : Associated f g) :
    monicDivisors f = monicDivisors g := by
  ext d; simp only [mem_monicDivisors_iff, h.dvd_iff_dvd_right]
  exact and_congr_left fun _ ↦ not_congr h.eq_zero_iff

/-- Every unit polynomial `u : F[X]` has `monicDivisors u = {1}`. -/
theorem monicDivisors_of_isUnit {u : F[X]} (hu : IsUnit u) : monicDivisors u = {1} :=
  (monicDivisors_associated (associated_one_iff_isUnit.mpr hu)).trans monicDivisors_one

/-- Scaling by a nonzero constant preserves `monicDivisors`. -/
theorem monicDivisors_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    monicDivisors (C c * f) = monicDivisors f :=
  monicDivisors_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))

/-- Sum of polynomial norms over monic divisors: `D_1(f) = ∑ g ∈ monicDivisors f, polyNorm g`. -/
noncomputable def polyDivisorSum (f : F[X]) : ℕ := ∑ g ∈ monicDivisors f, polyNorm g

/-- Definitional unfolding of `polyDivisorSum`. -/
theorem polyDivisorSum_def (f : F[X]) :
    polyDivisorSum f = ∑ g ∈ monicDivisors f, polyNorm g := by unfold polyDivisorSum; rfl

@[simp, grind =] theorem polyDivisorSum_zero : polyDivisorSum (0 : F[X]) = 0 := by
  simp [polyDivisorSum_def]

@[simp, grind =] theorem polyDivisorSum_one : polyDivisorSum (1 : F[X]) = 1 := by
  simp [polyDivisorSum_def]

/-- Associated polynomials have equal `polyDivisorSum`. -/
theorem polyDivisorSum_associated {f g : F[X]} (h : Associated f g) :
    polyDivisorSum f = polyDivisorSum g := by
  rw [polyDivisorSum_def, polyDivisorSum_def, monicDivisors_associated h]

/-- Scaling by a nonzero constant preserves `polyDivisorSum`. -/
theorem polyDivisorSum_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyDivisorSum (C c * f) = polyDivisorSum f := by
  rw [polyDivisorSum_def, polyDivisorSum_def, monicDivisors_C_mul hc]

/-- Number of monic divisors: `τ(f) = (monicDivisors f).card`. -/
noncomputable def polyDivisorCount (f : F[X]) : ℕ := (monicDivisors f).card

/-- Definitional unfolding of `polyDivisorCount`. -/
theorem polyDivisorCount_def (f : F[X]) :
    polyDivisorCount f = (monicDivisors f).card := by unfold polyDivisorCount; rfl

@[simp, grind =] theorem polyDivisorCount_zero : polyDivisorCount (0 : F[X]) = 0 := by
  simp [polyDivisorCount_def]

@[simp, grind =] theorem polyDivisorCount_one : polyDivisorCount (1 : F[X]) = 1 := by
  simp [polyDivisorCount_def]

/-- Associated polynomials have equal `polyDivisorCount`. -/
theorem polyDivisorCount_associated {f g : F[X]} (h : Associated f g) :
    polyDivisorCount f = polyDivisorCount g := by
  rw [polyDivisorCount_def, polyDivisorCount_def, monicDivisors_associated h]

/-- Scaling by a nonzero constant preserves `polyDivisorCount`. -/
theorem polyDivisorCount_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyDivisorCount (C c * f) = polyDivisorCount f := by
  rw [polyDivisorCount_def, polyDivisorCount_def, monicDivisors_C_mul hc]

private theorem isCoprime_of_dvd_of_dvd {f g a b : F[X]} (hfg : IsCoprime f g)
    (ha : a ∣ f) (hb : b ∣ g) : IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := hfg; obtain ⟨f', rfl⟩ := ha; obtain ⟨g', rfl⟩ := hb
  exact ⟨u * f', v * g', by calc u * f' * a + v * g' * b = u * (a * f') + v * (b * g') := by ring
    _ = 1 := huv⟩

private theorem injOn_mul_monicDivisors {f g : F[X]} (hfg : IsCoprime f g) :
    Set.InjOn (fun p : F[X] × F[X] ↦ p.1 * p.2) ↑(monicDivisors f ×ˢ monicDivisors g) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁ * b₁ = a₂ * b₂)
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_monicDivisors_iff] at h₁ h₂
  have ha₁₂ := (isCoprime_of_dvd_of_dvd hfg h₁.1.2.2 h₂.2.2.2).dvd_of_dvd_mul_right
    (heq ▸ dvd_mul_right a₁ b₁)
  have ha₂₁ := (isCoprime_of_dvd_of_dvd hfg h₂.1.2.2 h₁.2.2.2).dvd_of_dvd_mul_right
    (heq.symm ▸ dvd_mul_right a₂ b₂)
  obtain rfl : a₁ = a₂ :=
    Polynomial.eq_of_monic_of_associated h₁.1.2.1 h₂.1.2.1 (associated_of_dvd_dvd ha₁₂ ha₂₁)
  exact Prod.ext rfl (mul_left_cancel₀ h₁.1.2.1.ne_zero heq)

private theorem monicDivisors_mul_eq_image [DecidableEq F] {f g : F[X]} (hfg : IsCoprime f g) :
    monicDivisors (f * g) = (monicDivisors f ×ˢ monicDivisors g).image (fun p ↦ p.1 * p.2) := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  ext d
  simp only [mem_monicDivisors_of_ne_zero (mul_ne_zero hf hg), Finset.mem_image,
    Finset.mem_product, mem_monicDivisors_of_ne_zero hf, mem_monicDivisors_of_ne_zero hg,
    Prod.exists]
  refine ⟨fun ⟨hdm, q, hq⟩ ↦ ?_, fun ⟨a, b, ⟨⟨ham, ha⟩, ⟨hbm, hb⟩⟩, heq⟩ ↦
    heq ▸ ⟨ham.mul hbm, mul_dvd_mul ha hb⟩⟩
  let a₀ := EuclideanDomain.gcd d f
  let b₀ := EuclideanDomain.gcd d g
  have ⟨ham, ha_assoc⟩ := monicAssociate_spec
    (f := a₀) (fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  have ⟨hbm, hb_assoc⟩ := monicAssociate_spec
    (f := b₀) (fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  have ha_d := ha_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d f)
  have ha_f := ha_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d f)
  have hb_d := hb_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d g)
  have hb_g := hb_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d g)
  have hab_d := (isCoprime_of_dvd_of_dvd hfg ha_f hb_g).mul_dvd ha_d hb_d
  have hd_a₀b₀ : d ∣ a₀ * b₀ := by
    have hab₁ : a₀ = d * EuclideanDomain.gcdA d f + f * EuclideanDomain.gcdB d f :=
      EuclideanDomain.gcd_eq_gcd_ab d f
    have hab₂ : b₀ = d * EuclideanDomain.gcdA d g + g * EuclideanDomain.gcdB d g :=
      EuclideanDomain.gcd_eq_gcd_ab d g
    refine ⟨d * EuclideanDomain.gcdA d f * EuclideanDomain.gcdA d g +
      EuclideanDomain.gcdA d f * g * EuclideanDomain.gcdB d g +
      f * EuclideanDomain.gcdB d f * EuclideanDomain.gcdA d g +
      q * EuclideanDomain.gcdB d f * EuclideanDomain.gcdB d g, ?_⟩
    calc a₀ * b₀ = d * (d * EuclideanDomain.gcdA d f * EuclideanDomain.gcdA d g +
        EuclideanDomain.gcdA d f * g * EuclideanDomain.gcdB d g +
        f * EuclideanDomain.gcdB d f * EuclideanDomain.gcdA d g) +
        (f * g) * (EuclideanDomain.gcdB d f * EuclideanDomain.gcdB d g) := by rw [hab₁, hab₂]; ring
      _ = _ := by rw [hq]; ring
  exact ⟨_, _, ⟨⟨ham, ha_f⟩, ⟨hbm, hb_g⟩⟩, Polynomial.eq_of_monic_of_associated (ham.mul hbm) hdm
    (associated_of_dvd_dvd hab_d ((ha_assoc.mul_mul hb_assoc).dvd_iff_dvd_right.mp hd_a₀b₀))⟩

/-- Multiplicativity of `polyDivisorSum` (`D_1`) on coprime polynomials. -/
theorem polyDivisorSum_mul_of_isCoprime {f g : F[X]} (hfg : IsCoprime f g) :
    polyDivisorSum (f * g) = polyDivisorSum f * polyDivisorSum g := by
  classical
  rw [polyDivisorSum_def, polyDivisorSum_def, polyDivisorSum_def, monicDivisors_mul_eq_image hfg,
    Finset.sum_image (injOn_mul_monicDivisors hfg), Finset.sum_product]
  simp_rw [polyNorm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Multiplicativity of `polyDivisorCount` (`τ`) on coprime polynomials. -/
theorem polyDivisorCount_mul_of_isCoprime {f g : F[X]} (hfg : IsCoprime f g) :
    polyDivisorCount (f * g) = polyDivisorCount f * polyDivisorCount g := by
  classical
  rw [polyDivisorCount_def, polyDivisorCount_def, polyDivisorCount_def,
    monicDivisors_mul_eq_image hfg, Finset.card_image_of_injOn (injOn_mul_monicDivisors hfg),
    Finset.card_product]

private theorem monic_of_mul_monic_left {a b : F[X]} (ha : a.Monic) (hab : (a * b).Monic) :
    b.Monic := by
  rw [Monic.def] at ha hab ⊢
  have hlc := leadingCoeff_mul a b; rwa [hab, ha, one_mul, eq_comm] at hlc

private theorem pow_injective_of_monic_irreducible {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) : Function.Injective (fun j : ℕ ↦ P ^ j) := fun i j hij ↦ by
  have hdeg : (P ^ i).natDegree = (P ^ j).natDegree := congrArg natDegree hij
  rw [hPm.natDegree_pow, hPm.natDegree_pow] at hdeg
  exact Nat.eq_of_mul_eq_mul_right hPi.natDegree_pos hdeg

private theorem monicDivisors_monic_irreducible_pow [DecidableEq F] {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (k : ℕ) :
    monicDivisors (P ^ k) = (Finset.range (k + 1)).image (fun j ↦ P ^ j) := by
  ext g; rw [mem_monicDivisors_of_ne_zero (pow_ne_zero k hPm.ne_zero), Finset.mem_image]
  refine ⟨fun ⟨hgm, hdvd⟩ ↦ ?_, fun ⟨j, hj, heq⟩ ↦
    heq ▸ ⟨hPm.pow j, pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩⟩
  obtain ⟨j, _, hassoc⟩ := (dvd_prime_pow hPi.prime k).mp hdvd
  exact ⟨j, Finset.mem_range.mpr (by omega),
    Polynomial.eq_of_monic_of_associated (hPm.pow j) hgm hassoc.symm⟩

private theorem associated_pow {a b : F[X]} (h : Associated a b) (k : ℕ) :
    Associated (a ^ k) (b ^ k) := by
  obtain ⟨u, rfl⟩ := h; exact ⟨u ^ k, by rw [Units.val_pow_eq_pow_val, ← mul_pow]⟩

/-- Prime-power evaluation of `polyDivisorSum`: for irreducible `P : F[X]` and any `k : ℕ`,
`polyDivisorSum (P ^ k) = ∑ j ∈ Finset.range (k + 1), polyNorm P ^ j`. -/
theorem polyDivisorSum_prime_pow {P : F[X]} (hP : Irreducible P) (k : ℕ) :
    polyDivisorSum (P ^ k) = ∑ j ∈ Finset.range (k + 1), polyNorm P ^ j := by
  classical
  have ⟨hP₀m, hassoc⟩ := monicAssociate_spec hP.ne_zero
  have hP₀i : Irreducible (C P.leadingCoeff⁻¹ * P) := hassoc.irreducible_iff.mp hP
  rw [polyDivisorSum_associated (associated_pow hassoc k), polyDivisorSum_def,
    monicDivisors_monic_irreducible_pow hP₀m hP₀i k,
    Finset.sum_image (pow_injective_of_monic_irreducible hP₀m hP₀i).injOn]
  simp_rw [polyNorm_pow, ← polyNorm_associated hassoc]

/-- Prime-power evaluation of `polyDivisorCount`: for irreducible `P : F[X]` and any `k : ℕ`,
`polyDivisorCount (P ^ k) = k + 1`. -/
theorem polyDivisorCount_prime_pow {P : F[X]} (hP : Irreducible P) (k : ℕ) :
    polyDivisorCount (P ^ k) = k + 1 := by
  classical
  have ⟨hP₀m, hassoc⟩ := monicAssociate_spec hP.ne_zero
  have hP₀i : Irreducible (C P.leadingCoeff⁻¹ * P) := hassoc.irreducible_iff.mp hP
  rw [polyDivisorCount_associated (associated_pow hassoc k), polyDivisorCount_def,
    monicDivisors_monic_irreducible_pow hP₀m hP₀i k,
    Finset.card_image_of_injective _ (pow_injective_of_monic_irreducible hP₀m hP₀i),
    Finset.card_range]

end MonicDivisorsField

section MonicDivisorsFinite

variable {F : Type*} [Field F] [Finite F]

private theorem geomSum_mul_sub_one {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), N ^ j) * (N - 1) = N ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hle : 1 ≤ N ^ (m + 1) := Nat.one_le_pow _ _ hN
    have hstep : N ^ (m + 1) * (N - 1) = N ^ (m + 1 + 1) - N ^ (m + 1) := by
      rw [Nat.mul_sub_one, ← pow_succ]
    have hmle : N ^ (m + 1) ≤ N ^ (m + 1 + 1) := Nat.pow_le_pow_right hN (Nat.le_succ _)
    omega

/-- Closed-form prime-power evaluation of `polyDivisorSum`: for irreducible `P : F[X]` and `k : ℕ`,
`polyDivisorSum (P ^ k) = (polyNorm P ^ (k + 1) - 1) / (polyNorm P - 1)`. -/
theorem polyDivisorSum_prime_pow_eq_div {P : F[X]} (hP : Irreducible P) (k : ℕ) :
    polyDivisorSum (P ^ k) = (polyNorm P ^ (k + 1) - 1) / (polyNorm P - 1) := by
  have hN2 : 2 ≤ polyNorm P := two_le_polyNorm_of_natDegree_pos hP.natDegree_pos
  rw [polyDivisorSum_prime_pow hP k]
  exact (Nat.div_eq_of_eq_mul_left (by omega) (geomSum_mul_sub_one (by omega) k).symm).symm

/-- Gauss divisor-sum identity for `polyTotient`: for every nonzero `f : F[X]`,
`∑ g ∈ monicDivisors f, polyTotient g = polyNorm f`. -/
theorem sum_monicDivisors_polyTotient {f : F[X]} (hf : f ≠ 0) :
    ∑ g ∈ monicDivisors f, polyTotient g = polyNorm f := by
  classical
  refine UniqueFactorizationMonoid.induction_on_coprime (P := fun q ↦
    q ≠ 0 → ∑ g ∈ monicDivisors q, polyTotient g = polyNorm q) f
    (fun h0 ↦ (h0 rfl).elim) ?_ ?_ ?_ hf
  · intro u hu _
    rw [monicDivisors_of_isUnit hu, Finset.sum_singleton, polyTotient_one,
      polyNorm_associated (associated_one_iff_isUnit.mpr hu), polyNorm_one]
  · intro P k hPp _
    have hPi : Irreducible P := hPp.irreducible
    have ⟨hP₀m, hassoc⟩ := monicAssociate_spec hPi.ne_zero
    have hP₀i : Irreducible (C P.leadingCoeff⁻¹ * P) := hassoc.irreducible_iff.mp hPi
    rw [monicDivisors_associated (associated_pow hassoc k),
      monicDivisors_monic_irreducible_pow hP₀m hP₀i k,
      Finset.sum_image (pow_injective_of_monic_irreducible hP₀m hP₀i).injOn, polyNorm_pow]
    clear hf
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (pow_ne_zero m hPi.ne_zero),
        polyTotient_prime_pow hP₀i (Nat.succ_pos m), Nat.succ_eq_add_one, Nat.add_sub_cancel,
        ← polyNorm_associated hassoc]
      have hle : polyNorm P ^ m ≤ polyNorm P ^ (m + 1) :=
        Nat.pow_le_pow_right (one_le_polyNorm hPi.ne_zero) (Nat.le_succ m)
      omega
  · intro a b hrel ha hb hab0
    have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    rw [monicDivisors_mul_eq_image hcop, Finset.sum_image (injOn_mul_monicDivisors hcop),
      Finset.sum_product, polyNorm_mul, ← ha (left_ne_zero_of_mul hab0),
      ← hb (right_ne_zero_of_mul hab0), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    exact polyTotient_mul_of_isCoprime (isCoprime_of_dvd_of_dvd hcop
      (mem_monicDivisors_iff.mp hd₁).2.2 (mem_monicDivisors_iff.mp hd₂).2.2)

/-- Universal pointwise inequality between `polyTotient`, `polyDivisorSum`, and `polyNorm`:
for every `f : F[X]`, `polyTotient f * polyDivisorSum f ≤ polyNorm f ^ 2`. -/
theorem polyTotient_mul_polyDivisorSum_le (f : F[X]) :
    polyTotient f * polyDivisorSum f ≤ polyNorm f ^ 2 := by
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun q ↦ polyTotient q * polyDivisorSum q ≤ polyNorm q ^ 2) f (by simp) ?_ ?_ ?_
  · intro u hu
    have hassoc : Associated u 1 := associated_one_iff_isUnit.mpr hu
    rw [polyTotient_associated hassoc, polyDivisorSum_associated hassoc,
      polyNorm_associated hassoc]; simp
  · intro P k hPp
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    have hPi : Irreducible P := hPp.irreducible
    rw [polyTotient_prime_pow hPi hk, polyDivisorSum_prime_pow hPi k, polyNorm_pow]
    have hpow : polyNorm P ^ k = polyNorm P ^ (k - 1) * polyNorm P := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hfactor : polyNorm P ^ k - polyNorm P ^ (k - 1) =
        polyNorm P ^ (k - 1) * (polyNorm P - 1) := by rw [hpow, Nat.mul_sub_one]
    calc (polyNorm P ^ k - polyNorm P ^ (k - 1)) * ∑ j ∈ Finset.range (k + 1), polyNorm P ^ j
      _ = polyNorm P ^ (k - 1) *
          ((∑ j ∈ Finset.range (k + 1), polyNorm P ^ j) * (polyNorm P - 1)) := by rw [hfactor]; ring
      _ = polyNorm P ^ (k - 1) * (polyNorm P ^ (k + 1) - 1) := by
          rw [geomSum_mul_sub_one (one_le_polyNorm hPi.ne_zero) k]
      _ ≤ polyNorm P ^ (k - 1) * polyNorm P ^ (k + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (polyNorm P ^ k) ^ 2 := by
          rw [← pow_add, ← pow_mul, show k - 1 + (k + 1) = k * 2 by omega]
  · intro a b hrel ha hb
    have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    rw [polyTotient_mul_of_isCoprime hcop, polyDivisorSum_mul_of_isCoprime hcop, polyNorm_mul,
      mul_pow]
    calc (polyTotient a * polyTotient b) * (polyDivisorSum a * polyDivisorSum b)
      _ = (polyTotient a * polyDivisorSum a) * (polyTotient b * polyDivisorSum b) := by ring
      _ ≤ polyNorm a ^ 2 * polyNorm b ^ 2 := Nat.mul_le_mul ha hb

end MonicDivisorsFinite

/-! ### 4. Degree-Slice Polynomial Sets and Exact Sums -/

section DegreeSlices

private noncomputable def monicOfTuple {F : Type*} [Field F] (ℓ : ℕ) (v : Fin ℓ → F) : F[X] :=
  X ^ ℓ + ((Polynomial.degreeLTEquiv F ℓ).symm v).val

private theorem monicOfTuple_spec {F : Type*} [Field F] (ℓ : ℕ) (v : Fin ℓ → F) :
    (monicOfTuple ℓ v).Monic ∧ (monicOfTuple ℓ v).natDegree = ℓ := by
  dsimp only [monicOfTuple]
  have hg_lt : (((Polynomial.degreeLTEquiv F ℓ).symm v).val).degree < (X ^ ℓ : F[X]).degree := by
    rw [degree_X_pow]; exact Polynomial.mem_degreeLT.mp
      ((Polynomial.degreeLTEquiv F ℓ).symm v).property
  exact ⟨(monic_X_pow ℓ).add_of_left hg_lt, by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hg_lt),
      natDegree_X_pow]⟩

private theorem degLtSubXPow {F : Type*} [Field F] {ℓ : ℕ} {f : F[X]}
    (hfm : f.Monic) (hdeg : f.natDegree = ℓ) : (f - X ^ ℓ).degree < (ℓ : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_sub, coeff_X_pow]
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp [← hdeg, hfm.leadingCoeff]
  · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]

private theorem monicOfTuple_degreeLTEquiv {F : Type*} [Field F] {ℓ : ℕ} {f : F[X]}
    (hfm : f.Monic) (hdeg : f.natDegree = ℓ) :
    monicOfTuple ℓ (Polynomial.degreeLTEquiv F ℓ
      ⟨f - X ^ ℓ, Polynomial.mem_degreeLT.mpr (degLtSubXPow hfm hdeg)⟩) = f := by
  dsimp only [monicOfTuple]; rw [LinearEquiv.symm_apply_apply, add_sub_cancel]

private theorem finite_monic_natDegree_eq (F : Type*) [Field F] [Finite F] (ℓ : ℕ) :
    {f : F[X] | f.Monic ∧ f.natDegree = ℓ}.Finite :=
  (Set.finite_univ.image (monicOfTuple (F := F) ℓ)).subset fun _ ⟨hfm, hdeg⟩ ↦
    ⟨_, trivial, monicOfTuple_degreeLTEquiv hfm hdeg⟩

private theorem finite_ne_zero_natDegree_eq (F : Type*) [Field F] [Finite F] (ℓ : ℕ) :
    {f : F[X] | f ≠ 0 ∧ f.natDegree = ℓ}.Finite := by
  refine ((Set.finite_univ.prod (finite_monic_natDegree_eq F ℓ)).image
    (fun p : Fˣ × F[X] ↦ C (p.1 : F) * p.2)).subset fun f ⟨hf0, hdeg⟩ ↦ ?_
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  exact ⟨(Units.mk0 f.leadingCoeff hlc, C f.leadingCoeff⁻¹ * f),
    ⟨trivial, (monicAssociate_spec hf0).1,
      by rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), hdeg]⟩,
    by simp [← mul_assoc, ← C.map_mul, mul_inv_cancel₀ hlc]⟩

/-- Finite set of monic polynomials in `F[X]` of exact `natDegree` equal to `ℓ`. -/
noncomputable def monicPolysOfNatDegree (F : Type*) [Field F] [Finite F] (ℓ : ℕ) : Finset F[X] :=
  (finite_monic_natDegree_eq F ℓ).toFinset

/-- Finite set of all nonzero polynomials in `F[X]` of exact `natDegree` equal to `ℓ`. -/
noncomputable def polysOfNatDegree (F : Type*) [Field F] [Finite F] (ℓ : ℕ) : Finset F[X] :=
  (finite_ne_zero_natDegree_eq F ℓ).toFinset

variable {F : Type*} [Field F] [Finite F]

/-- Membership in `monicPolysOfNatDegree F ℓ`: monic polynomials of `natDegree` equal to `ℓ`. -/
@[simp, grind =] theorem mem_monicPolysOfNatDegree (ℓ : ℕ) {f : F[X]} :
    f ∈ monicPolysOfNatDegree F ℓ ↔ f.Monic ∧ f.natDegree = ℓ := by
  simp [monicPolysOfNatDegree]

/-- Membership in `polysOfNatDegree F ℓ`: nonzero polynomials of `natDegree` equal to `ℓ`. -/
@[simp, grind =] theorem mem_polysOfNatDegree (ℓ : ℕ) {f : F[X]} :
    f ∈ polysOfNatDegree F ℓ ↔ f ≠ 0 ∧ f.natDegree = ℓ := by
  simp [polysOfNatDegree]

/-- There are `|F| ^ ℓ` monic polynomials of degree `ℓ` over `F`. -/
@[simp, grind =] theorem card_monicPolysOfNatDegree (ℓ : ℕ) :
    (monicPolysOfNatDegree F ℓ).card = Nat.card F ^ ℓ := by
  have heq : {f : F[X] // f ∈ monicPolysOfNatDegree F ℓ} ≃ (Fin ℓ → F) :=
    { toFun := fun f ↦ Polynomial.degreeLTEquiv F ℓ ⟨f.val - X ^ ℓ, Polynomial.mem_degreeLT.mpr
        (degLtSubXPow ((mem_monicPolysOfNatDegree ℓ).mp f.property).1
          ((mem_monicPolysOfNatDegree ℓ).mp f.property).2)⟩
      invFun := fun v ↦
        ⟨monicOfTuple ℓ v, (mem_monicPolysOfNatDegree ℓ).mpr (monicOfTuple_spec ℓ v)⟩
      left_inv := fun f ↦ Subtype.ext (monicOfTuple_degreeLTEquiv
        ((mem_monicPolysOfNatDegree ℓ).mp f.property).1
          ((mem_monicPolysOfNatDegree ℓ).mp f.property).2)
      right_inv := fun v ↦ by
        apply (Polynomial.degreeLTEquiv F ℓ).symm.injective
        rw [LinearEquiv.symm_apply_apply]; ext1; dsimp only [monicOfTuple]
        exact add_sub_cancel_left _ _ }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq, Nat.card_fun,
    Nat.card_fin]

private theorem sum_polysOfNatDegree_eq_mul_sum_monicPolysOfNatDegree (ℓ : ℕ) (Φ : F[X] → ℕ)
    (hΦ : ∀ {c : F}, c ≠ 0 → ∀ g : F[X], Φ (C c * g) = Φ g) :
    ∑ f ∈ polysOfNatDegree F ℓ, Φ f =
      (Nat.card F - 1) * ∑ g ∈ monicPolysOfNatDegree F ℓ, Φ g := by
  classical
  let U : Finset Fˣ := (Set.finite_univ : (Set.univ : Set Fˣ).Finite).toFinset
  have hU_card : U.card = Nat.card F - 1 := by
    have hcardU : U.card = Nat.card Fˣ := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by simp [U])
    have hsum : Nat.card {x : F // x = 0} + Nat.card {x : F // ¬ x = 0} = Nat.card F := by
      rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (· = (0 : F)))]
    have hzero : Nat.card {x : F // x = 0} = 1 := Nat.card_unique
    have hunits : Nat.card Fˣ = Nat.card {x : F // ¬ x = 0} := Nat.card_congr unitsEquivNeZero
    omega
  have hbij : ∑ p ∈ U ×ˢ monicPolysOfNatDegree F ℓ, Φ (C (p.1 : F) * p.2) =
      ∑ f ∈ polysOfNatDegree F ℓ, Φ f := by
    refine Finset.sum_bij (fun p _ ↦ C (p.1 : F) * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨u, g⟩ hp
      obtain ⟨hgm, hdeg⟩ := (mem_monicPolysOfNatDegree ℓ).mp (Finset.mem_product.mp hp).2
      exact (mem_polysOfNatDegree ℓ).mpr ⟨mul_ne_zero (C_ne_zero.mpr u.ne_zero) hgm.ne_zero,
        by rw [Polynomial.natDegree_C_mul u.ne_zero, hdeg]⟩
    · rintro ⟨u₁, g₁⟩ hp₁ ⟨u₂, g₂⟩ hp₂ (heq : C (u₁ : F) * g₁ = C (u₂ : F) * g₂)
      have hg₁ := ((mem_monicPolysOfNatDegree ℓ).mp (Finset.mem_product.mp hp₁).2).1
      have hg₂ := ((mem_monicPolysOfNatDegree ℓ).mp (Finset.mem_product.mp hp₂).2).1
      have hlc := congrArg leadingCoeff heq
      rw [leadingCoeff_mul, leadingCoeff_C, hg₁.leadingCoeff, mul_one,
        leadingCoeff_mul, leadingCoeff_C, hg₂.leadingCoeff, mul_one] at hlc
      obtain rfl : u₁ = u₂ := Units.ext hlc
      exact Prod.ext rfl (mul_left_cancel₀ (C_ne_zero.mpr u₁.ne_zero) heq)
    · intro f hf
      obtain ⟨hf0, hdeg⟩ := (mem_polysOfNatDegree ℓ).mp hf
      have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
      refine ⟨(Units.mk0 f.leadingCoeff hlc, C f.leadingCoeff⁻¹ * f), Finset.mem_product.mpr
        ⟨by simp [U], (mem_monicPolysOfNatDegree ℓ).mpr ⟨(monicAssociate_spec hf0).1,
          by rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), hdeg]⟩⟩,
        by simp [← mul_assoc, ← C.map_mul, mul_inv_cancel₀ hlc]⟩
  rw [← hbij, Finset.sum_product]
  have hinner : ∀ u : Fˣ, ∑ g ∈ monicPolysOfNatDegree F ℓ, Φ (C (u : F) * g) =
      ∑ g ∈ monicPolysOfNatDegree F ℓ, Φ g :=
    fun u ↦ Finset.sum_congr rfl fun g _ ↦ hΦ u.ne_zero g
  simp_rw [hinner, Finset.sum_const, hU_card, smul_eq_mul]

/-- There are `(|F| - 1) * |F| ^ ℓ` nonzero polynomials of degree `ℓ` over `F`. -/
@[simp, grind =] theorem card_polysOfNatDegree (ℓ : ℕ) :
    (polysOfNatDegree F ℓ).card = (Nat.card F - 1) * Nat.card F ^ ℓ := by
  simpa [card_monicPolysOfNatDegree] using
    sum_polysOfNatDegree_eq_mul_sum_monicPolysOfNatDegree (F := F) ℓ (fun _ ↦ 1) (fun _ _ ↦ rfl)

private theorem sum_monicPolysOfNatDegree_sum_monicDivisors (n : ℕ) (Ψ : F[X] → ℕ) :
    ∑ f ∈ monicPolysOfNatDegree F n, ∑ g ∈ monicDivisors f, Ψ g =
      ∑ j ∈ Finset.range (n + 1),
        Nat.card F ^ (n - j) * ∑ g ∈ monicPolysOfNatDegree F j, Ψ g := by
  classical
  have hrhs : ∑ j ∈ Finset.range (n + 1),
      Nat.card F ^ (n - j) * ∑ g ∈ monicPolysOfNatDegree F j, Ψ g =
      ∑ p ∈ (Finset.range (n + 1)).sigma
        (fun j ↦ monicPolysOfNatDegree F j ×ˢ monicPolysOfNatDegree F (n - j)), Ψ p.2.1 := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_product]; simp_rw [Finset.sum_const, card_monicPolysOfNatDegree, smul_eq_mul]
    rw [← Finset.mul_sum]
  rw [hrhs, ← Finset.sum_sigma (monicPolysOfNatDegree F n) monicDivisors (fun p ↦ Ψ p.2)]
  symm
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2.1 * p.2.2, p.2.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨j, g, h⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      mem_monicPolysOfNatDegree] at hp ⊢
    have hghm : (g * h).Monic := hp.2.1.1.mul hp.2.2.1
    refine ⟨⟨hghm, ?_⟩,
      (mem_monicDivisors_of_ne_zero hghm.ne_zero).mpr ⟨hp.2.1.1, dvd_mul_right g h⟩⟩
    rw [hp.2.1.1.natDegree_mul hp.2.2.1, hp.2.1.2, hp.2.2.2]; omega
  · rintro ⟨j₁, g₁, h₁⟩ hp₁ ⟨j₂, g₂, h₂⟩ hp₂ heq
    obtain ⟨hmul, rfl⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq
    simp only [Finset.mem_sigma, Finset.mem_product, mem_monicPolysOfNatDegree] at hp₁ hp₂
    obtain rfl : j₁ = j₂ := hp₁.2.1.2.symm.trans hp₂.2.1.2
    obtain rfl : h₁ = h₂ := mul_left_cancel₀ hp₁.2.1.1.ne_zero hmul; rfl
  · rintro ⟨f, g⟩ hfg
    simp only [Finset.mem_sigma, mem_monicPolysOfNatDegree] at hfg
    obtain ⟨hgm, ⟨h, rfl⟩⟩ := (mem_monicDivisors_of_ne_zero hfg.1.1.ne_zero).mp hfg.2
    have hhm : h.Monic := monic_of_mul_monic_left hgm hfg.1.1
    have hdeg_add : g.natDegree + h.natDegree = n := by rw [← hgm.natDegree_mul hhm, hfg.1.2]
    refine ⟨⟨g.natDegree, g, h⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_monicPolysOfNatDegree]
    exact ⟨by omega, ⟨hgm, trivial⟩, ⟨hhm, by omega⟩⟩

/-- Exact sum of `polyTotient` over monic polynomials of positive degree `ℓ`:
`∑ f ∈ monicPolysOfNatDegree F ℓ, polyTotient f = (Nat.card F - 1) * Nat.card F ^ (2 * ℓ - 1)`. -/
theorem sum_monicPolysOfNatDegree_polyTotient {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ f ∈ monicPolysOfNatDegree F ℓ, polyTotient f =
      (Nat.card F - 1) * Nat.card F ^ (2 * ℓ - 1) := by
  have hconv : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1),
      Nat.card F ^ (n - j) * ∑ g ∈ monicPolysOfNatDegree F j, polyTotient g =
      Nat.card F ^ (2 * n) := fun n ↦ by
    rw [← sum_monicPolysOfNatDegree_sum_monicDivisors n polyTotient]
    have hterm : ∀ f ∈ monicPolysOfNatDegree F n,
        ∑ g ∈ monicDivisors f, polyTotient g = Nat.card F ^ n := fun f hf ↦ by
      obtain ⟨hfm, hdeg⟩ := (mem_monicPolysOfNatDegree n).mp hf
      rw [sum_monicDivisors_polyTotient hfm.ne_zero, hfm.polyNorm, hdeg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicPolysOfNatDegree, smul_eq_mul,
      ← pow_add, two_mul]
  set m := ℓ - 1
  have hm : ℓ = m + 1 := (Nat.sub_add_cancel hℓ).symm
  have h1 := hconv (m + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h1
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      Nat.card F ^ (m + 1 - j) * ∑ g ∈ monicPolysOfNatDegree F j, polyTotient g =
      Nat.card F * Nat.card F ^ (2 * m) := by
    rw [← hconv m, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ', mul_assoc]
  rw [hsplit, ← pow_succ'] at h1
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hpow : Nat.card F ^ (2 * (m + 1)) =
      Nat.card F ^ (2 * m + 1) + (Nat.card F - 1) * Nat.card F ^ (2 * m + 1) := by
    calc Nat.card F ^ (2 * (m + 1))
      _ = (1 + (Nat.card F - 1)) * Nat.card F ^ (2 * m + 1) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ']; congr 1; omega
      _ = _ := by ring
  rw [hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; omega

/-- Real-valued exact sum of `polyTotient` over monic polynomials of positive degree `ℓ`. -/
theorem sum_monicPolysOfNatDegree_polyTotient_real {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ f ∈ monicPolysOfNatDegree F ℓ, (polyTotient f : ℝ) =
      ((Nat.card F - 1 : ℝ) / (Nat.card F : ℝ)) * (Nat.card F : ℝ) ^ (2 * ℓ) := by
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (sum_monicPolysOfNatDegree_polyTotient (F := F) hℓ)
  push_cast at hnat
  have hq0 : (Nat.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpow : (Nat.card F : ℝ) ^ (2 * ℓ) = (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ (2 * ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hnat, Nat.cast_sub Nat.card_pos, Nat.cast_one, hpow, ← mul_assoc, div_mul_cancel₀ _ hq0]

/-- Exact sum of `polyTotient` over all nonzero polynomials of positive degree `ℓ`:
`∑ f ∈ polysOfNatDegree F ℓ, polyTotient f = (Nat.card F - 1) ^ 2 * Nat.card F ^ (2 * ℓ - 1)`. -/
theorem sum_polysOfNatDegree_polyTotient {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ f ∈ polysOfNatDegree F ℓ, polyTotient f =
      (Nat.card F - 1) ^ 2 * Nat.card F ^ (2 * ℓ - 1) := by
  rw [sum_polysOfNatDegree_eq_mul_sum_monicPolysOfNatDegree ℓ polyTotient
    (fun hc g ↦ polyTotient_C_mul hc g), sum_monicPolysOfNatDegree_polyTotient hℓ]; ring

/-- Real-valued exact sum of `polyTotient` over all nonzero polynomials of positive degree `ℓ`. -/
theorem sum_polysOfNatDegree_polyTotient_real {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ f ∈ polysOfNatDegree F ℓ, (polyTotient f : ℝ) =
      (((Nat.card F - 1 : ℝ) ^ 2) / (Nat.card F : ℝ)) * (Nat.card F : ℝ) ^ (2 * ℓ) := by
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (sum_polysOfNatDegree_polyTotient (F := F) hℓ)
  push_cast at hnat
  have hq0 : (Nat.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpow : (Nat.card F : ℝ) ^ (2 * ℓ) = (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ (2 * ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hnat, Nat.cast_sub Nat.card_pos, Nat.cast_one, hpow, ← mul_assoc, div_mul_cancel₀ _ hq0]

/-- Degree-slice bound on `polyTotient f * polyDivisorSum f` over all polynomials of degree `ℓ`:
`∑ f ∈ polysOfNatDegree F ℓ, polyTotient f * polyDivisorSum f ≤ (q - 1) * q ^ (3 * ℓ)`. -/
theorem sum_polysOfNatDegree_polyTotient_mul_polyDivisorSum_le (ℓ : ℕ) :
    ∑ f ∈ polysOfNatDegree F ℓ, polyTotient f * polyDivisorSum f ≤
      (Nat.card F - 1) * Nat.card F ^ (3 * ℓ) := by
  refine (Finset.sum_le_card_nsmul _ _ ((Nat.card F ^ ℓ) ^ 2) fun f hf ↦ ?_).trans_eq ?_
  · obtain ⟨hf0, hdeg⟩ := (mem_polysOfNatDegree ℓ).mp hf
    simpa [polyNorm_of_ne_zero hf0, hdeg] using polyTotient_mul_polyDivisorSum_le f
  · rw [smul_eq_mul, card_polysOfNatDegree, ← pow_mul, mul_assoc, ← pow_add,
      show ℓ + ℓ * 2 = 3 * ℓ by omega]

/-- Real-valued degree-slice bound on `polyTotient f * polyDivisorSum f` over degree `ℓ`. -/
theorem sum_polysOfNatDegree_polyTotient_mul_polyDivisorSum_le_real (ℓ : ℕ) :
    ∑ f ∈ polysOfNatDegree F ℓ, (polyTotient f : ℝ) * (polyDivisorSum f : ℝ) ≤
      (Nat.card F - 1 : ℝ) * (Nat.card F : ℝ) ^ (3 * ℓ) := by
  have hle : ((∑ f ∈ polysOfNatDegree F ℓ, polyTotient f * polyDivisorSum f : ℕ) : ℝ) ≤
      (((Nat.card F - 1) * Nat.card F ^ (3 * ℓ) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (sum_polysOfNatDegree_polyTotient_mul_polyDivisorSum_le (F := F) ℓ)
  push_cast at hle; rwa [Nat.cast_sub Nat.card_pos, Nat.cast_one] at hle

/-- Exact sum of `polyDivisorCount` (`τ`) over monic polynomials of degree `ℓ`. -/
theorem sum_monicPolysOfNatDegree_polyDivisorCount (ℓ : ℕ) :
    ∑ f ∈ monicPolysOfNatDegree F ℓ, polyDivisorCount f = (ℓ + 1) * Nat.card F ^ ℓ := by
  have h := sum_monicPolysOfNatDegree_sum_monicDivisors (F := F) ℓ (Function.const F[X] 1)
  simp only [Function.const_apply, Finset.sum_const, smul_eq_mul, mul_one,
    card_monicPolysOfNatDegree, ← polyDivisorCount_def] at h
  rw [h, Finset.sum_congr rfl fun j hj ↦ by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))],
    Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact sum of `polyDivisorCount` (`τ`) over all nonzero polynomials of degree `ℓ`:
`∑ f ∈ polysOfNatDegree F ℓ, polyDivisorCount f = (Nat.card F - 1) * (ℓ + 1) * Nat.card F ^ ℓ`. -/
theorem sum_polysOfNatDegree_polyDivisorCount (ℓ : ℕ) :
    ∑ f ∈ polysOfNatDegree F ℓ, polyDivisorCount f =
      (Nat.card F - 1) * (ℓ + 1) * Nat.card F ^ ℓ := by
  rw [sum_polysOfNatDegree_eq_mul_sum_monicPolysOfNatDegree ℓ polyDivisorCount
    (fun hc g ↦ polyDivisorCount_C_mul hc g), sum_monicPolysOfNatDegree_polyDivisorCount,
    mul_assoc]

/-- Real-valued exact sum of `polyDivisorCount` over all nonzero polynomials of degree `ℓ`. -/
theorem sum_polysOfNatDegree_polyDivisorCount_real (ℓ : ℕ) :
    ∑ f ∈ polysOfNatDegree F ℓ, (polyDivisorCount f : ℝ) =
      (Nat.card F - 1 : ℝ) * ((ℓ : ℝ) + 1) * (Nat.card F : ℝ) ^ ℓ := by
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (sum_polysOfNatDegree_polyDivisorCount (F := F) ℓ)
  push_cast at hnat; rwa [Nat.cast_sub Nat.card_pos, Nat.cast_one] at hnat

/-- Degree-slice bound on `polyTotient f * polyDivisorCount f` over all polynomials of degree `ℓ`:
`∑ f ∈ polysOfNatDegree F ℓ, polyTotient f * polyDivisorCount f ≤`
`(Nat.card F - 1) * (ℓ + 1) * Nat.card F ^ (2 * ℓ)`. -/
theorem sum_polysOfNatDegree_polyTotient_mul_polyDivisorCount_le (ℓ : ℕ) :
    ∑ f ∈ polysOfNatDegree F ℓ, polyTotient f * polyDivisorCount f ≤
      (Nat.card F - 1) * (ℓ + 1) * Nat.card F ^ (2 * ℓ) := by
  calc ∑ f ∈ polysOfNatDegree F ℓ, polyTotient f * polyDivisorCount f
    _ ≤ ∑ f ∈ polysOfNatDegree F ℓ, Nat.card F ^ ℓ * polyDivisorCount f :=
        Finset.sum_le_sum fun f hf ↦ by
          obtain ⟨hf0, hdeg⟩ := (mem_polysOfNatDegree ℓ).mp hf
          exact Nat.mul_le_mul_right _
            (by simpa [polyNorm_of_ne_zero hf0, hdeg] using polyTotient_le_polyNorm f)
    _ = (Nat.card F - 1) * (ℓ + 1) * Nat.card F ^ (2 * ℓ) := by
        rw [← Finset.mul_sum, sum_polysOfNatDegree_polyDivisorCount, two_mul, pow_add]; ring

/-- Real-valued degree-slice bound on `polyTotient f * polyDivisorCount f` over degree `ℓ`. -/
theorem sum_polysOfNatDegree_polyTotient_mul_polyDivisorCount_le_real (ℓ : ℕ) :
    ∑ f ∈ polysOfNatDegree F ℓ, (polyTotient f : ℝ) * (polyDivisorCount f : ℝ) ≤
      (Nat.card F - 1 : ℝ) * ((ℓ : ℝ) + 1) * (Nat.card F : ℝ) ^ (2 * ℓ) := by
  have hle : ((∑ f ∈ polysOfNatDegree F ℓ, polyTotient f * polyDivisorCount f : ℕ) : ℝ) ≤
      (((Nat.card F - 1) * (ℓ + 1) * Nat.card F ^ (2 * ℓ) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (sum_polysOfNatDegree_polyTotient_mul_polyDivisorCount_le (F := F) ℓ)
  push_cast at hle; rwa [Nat.cast_sub Nat.card_pos, Nat.cast_one] at hle

end DegreeSlices

/-! ### 5. Concrete Non-Vacuity Witnesses over `ZMod 2` -/

section Witnesses

/-- Over `ZMod 2`, `polyTotient X = 1`. -/
theorem polyTotient_X_zmod_two : polyTotient (X : (ZMod 2)[X]) = 1 := by
  rw [polyTotient_irreducible Polynomial.irreducible_X, polyNorm_X, Nat.card_zmod]

/-- Over `ZMod 2`, `polyDivisorSum X = 3`. -/
theorem polyDivisorSum_X_zmod_two : polyDivisorSum (X : (ZMod 2)[X]) = 3 := by
  simpa [polyNorm_X, Finset.sum_range_succ] using
    polyDivisorSum_prime_pow (Polynomial.irreducible_X (R := ZMod 2)) 1

/-- Over `ZMod 2`, `polyDivisorCount X = 2`. -/
theorem polyDivisorCount_X_zmod_two : polyDivisorCount (X : (ZMod 2)[X]) = 2 := by
  simpa using polyDivisorCount_prime_pow (Polynomial.irreducible_X (R := ZMod 2)) 1

/-- Over `ZMod 2`, the sum of `polyTotient` over all degree-`1` polynomials equals `2`. -/
theorem sum_polysOfNatDegree_one_polyTotient_zmod_two :
    ∑ f ∈ polysOfNatDegree (ZMod 2) 1, polyTotient f = 2 := by
  rw [sum_polysOfNatDegree_polyTotient le_rfl, Nat.card_zmod]; rfl

end Witnesses

end Polynomial
