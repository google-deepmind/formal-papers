module

public import PaperLib.NumberTheory.Cyclotomic.PrimaryPart
public import PaperLib.RingTheory.RootsOfUnity.MinimalVanishingSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.RingTheory.RootsOfUnity.VanishingSum

/-!
# Minimal Vanishing Sums of Roots of Unity, Mann's Theorem, and Rational Angles

This module builds on the canonical minimal vanishing sum carrier
`rootsOfUnity.IsMinimalVanishingSum` and Mann's order bound
`rootsOfUnity.mann_minimalVanishingSum_pow_eq_one`
(`PaperLib.RingTheory.RootsOfUnity.MinimalVanishingSum`) under standard Lean axioms to provide
unit-coefficient `Fin n` conveniences and bridge multiplicative vanishing sums on `Circle` / `ℂ`
with additive rational angles in `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` (`ℚ/ℤ`).

1. **Multiplicative primary parts of commuting products (`Monoid.pPart_mul`,
   `Monoid.pComplPart_mul`)**: canonical `p`-part and `p'`-part multiplicativity for finite-order
   elements in arbitrary commutative monoids.
2. **Vanishing and minimal vanishing sums (`rootsOfUnity.IsVanishingRootSum`,
   `rootsOfUnity.IsMinimalVanishingRootSum`, `rootsOfUnity.isMinimalVanishingSum_unit_iff`)**:
   unit-coefficient `Fin n` specialization factored onto `rootsOfUnity.IsMinimalVanishingSum`,
   rotation invariance by finite-order multipliers, reindexing and ring-homomorphism transport,
   prime geometric-sum minimality, and equivalence between vanishing sums and partitions of
   `Fin n` into minimal vanishing subsums.
3. **Mann's theorem corollaries (H. B. Mann, *Mathematika* 12 (1965), 107–117; cf. J. H. Conway
   and A. J. Jones, *Acta Arith.* 30 (1976), 229–240)**: for every minimal vanishing sum
   `ζ : Fin n → K` in a characteristic-zero integral domain `K`, derived directly from
   `rootsOfUnity.mann_minimalVanishingSum_pow_eq_one`, there exists a nonzero root of unity
   `ρ : K` such that `(ρ * ζ i) ^ primorial n = 1` for all `i : Fin n`
   (`exists_rotation_pow_primorial_eq_one`, `exists_squarefree_rotation_pow_eq_one`), together
   with unrotated primorial annihilation whenever one entry already has order dividing
   `primorial n` and equality of `Monoid.pPart p (ζ i)` at all primes `p > n`.
4. **Additive circle of rational angles (`AddCircle.RatModInt.toCircle`,
   `rootsOfUnity.IsRatAngleVanishingSum`, `rootsOfUnity.IsMinimalRatAngleVanishingSum`)**: the
   injective character `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) → Circle` sending `q mod ℤ` to
   `exp(2πiq)`, order and torsion bridges, surjectivity onto complex roots of unity, Mann's
   primorial shift theorem in `ℚ/ℤ` (`exists_shift_nsmul_primorial_eq_zero`), and positive,
   non-minimal, and shift-necessity witnesses.

## Main declarations

- `Monoid.pPart_mul`, `Monoid.pComplPart_mul`: multiplicativity of `Monoid.pPart` and
  `Monoid.pComplPart` on finite-order elements of commutative monoids.
- `rootsOfUnity.IsVanishingRootSum`, `rootsOfUnity.IsMinimalVanishingRootSum`,
  `rootsOfUnity.isMinimalVanishingSum_unit_iff`,
  `rootsOfUnity.isVanishingRootSum_mul_left_iff`,
  `rootsOfUnity.isMinimalVanishingRootSum_mul_left_iff`,
  `rootsOfUnity.isVanishingRootSum_iff_exists_partition`,
  `IsPrimitiveRoot.isMinimalVanishingRootSum_pow_prime`.
- `rootsOfUnity.exists_rotation_pow_primorial_eq_one`,
  `rootsOfUnity.exists_squarefree_rotation_pow_eq_one`,
  `rootsOfUnity.IsMinimalVanishingRootSum.pow_primorial_eq_one_of_exists`,
  `rootsOfUnity.IsMinimalVanishingRootSum.pow_primorial_eq_one_of_exists_eq_one`,
  `rootsOfUnity.IsMinimalVanishingRootSum.pPart_eq_of_gt`.
- `AddCircle.RatModInt.toUnitAddCircle`, `AddCircle.RatModInt.toCircle`,
  `AddCircle.RatModInt.injective_toCircle`, `AddCircle.RatModInt.orderOf_toCircle`,
  `AddCircle.RatModInt.nsmul_eq_zero_iff_toCircle_pow_eq_one`,
  `AddCircle.RatModInt.exists_coe_toCircle_eq_of_isOfFinOrder`.
- `rootsOfUnity.IsRatAngleVanishingSum`, `rootsOfUnity.IsMinimalRatAngleVanishingSum`,
  `rootsOfUnity.isRatAngleVanishingSum_iff_exists_partition`,
  `rootsOfUnity.exists_shift_nsmul_primorial_eq_zero`,
  `rootsOfUnity.exists_squarefree_shift_nsmul_eq_zero`,
  `rootsOfUnity.isMinimalRatAngleVanishingSum_fin_three`,
  `rootsOfUnity.isRatAngleVanishingSum_fin_four_not_minimal`,
  `rootsOfUnity.exists_minimalRatAngleVanishingSum_not_nsmul_primorial_eq_zero`.

## Formalization notes

None.

## References

* Rachel Greenfeld, Terence Tao, *Some variants of the periodic tiling conjecture*,
  arXiv:2505.06757 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

section PrimaryPartMul

namespace Monoid

private lemma units_isOfFinOrder_iff {M : Type*} [Monoid M] (u : Mˣ) :
    IsOfFinOrder u ↔ IsOfFinOrder (u : M) := by
  simp only [isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n ↦ and_congr_right' ?_
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]

private lemma units_val_pPart (p : ℕ) {M : Type*} [Monoid M] (u : Mˣ) :
    ((pPart p u : Mˣ) : M) = pPart p (u : M) := by
  rw [pPart_def, pPart_def, Units.val_pow_eq_pow_val, orderOf_units]

private lemma units_val_pComplPart (p : ℕ) {M : Type*} [Monoid M] (u : Mˣ) :
    ((pComplPart p u : Mˣ) : M) = pComplPart p (u : M) := by
  rw [pComplPart_def, pComplPart_def, Units.val_pow_eq_pow_val, orderOf_units]

private lemma units_pComplPart_and_pPart_mul {p : ℕ} (hp : p.Prime) {M : Type*} [CommMonoid M]
    {ux uy : Mˣ} (hux : IsOfFinOrder ux) (huy : IsOfFinOrder uy) :
    pComplPart p ux * pComplPart p uy = pComplPart p (ux * uy) ∧
      pPart p ux * pPart p uy = pPart p (ux * uy) := by
  set s : Mˣ := pComplPart p ux * pComplPart p uy
  set u : Mˣ := pPart p ux * pPart p uy
  have hmul : s * u = ux * uy := by
    calc s * u = (pComplPart p ux * pPart p ux) * (pComplPart p uy * pPart p uy) := by
          simp only [s, u]; ac_rfl
      _ = ux * uy := by
          rw [pComplPart_mul_pPart_eq_self hp hux, pComplPart_mul_pPart_eq_self hp huy]
  have hs_cop : ¬ p ∣ orderOf s := by
    have hdvd : orderOf s ∣ orderOf (pComplPart p ux) * orderOf (pComplPart p uy) :=
      (Commute.all _ _).orderOf_mul_dvd_mul_orderOf
    have hcop : p.Coprime (orderOf (pComplPart p ux) * orderOf (pComplPart p uy)) :=
      (coprime_orderOf_pComplPart hp hux).mul_right (coprime_orderOf_pComplPart hp huy)
    exact hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hdvd)
  have hu_pow : ∃ k : ℕ, orderOf u = p ^ k := by
    have hdvd : orderOf u ∣ ordProj[p] (orderOf ux) * ordProj[p] (orderOf uy) := by
      refine (Commute.all _ _).orderOf_mul_dvd_mul_orderOf.trans ?_
      rw [orderOf_pPart hp hux, orderOf_pPart hp huy]
    rw [← pow_add] at hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hu_pow
  have huxy : IsOfFinOrder (ux * uy) := (Commute.all ux uy).isOfFinOrder_mul hux huy
  refine ⟨?_, ?_⟩
  · rw [pComplPart_eq_pFreePart hp huxy]
    exact TauCeti.eq_pFreePart hp (Commute.all s u) hmul hs_cop hk
  · rw [pPart_eq_tauCeti_pPart hp huxy]
    exact TauCeti.eq_pPart hp (Commute.all s u) hmul hs_cop hk

/-- In a commutative monoid `M`, `Monoid.pComplPart p` is multiplicative on finite-order elements
at any prime `p`. -/
theorem pComplPart_mul {p : ℕ} (hp : p.Prime) {M : Type*} [CommMonoid M] {x y : M}
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    pComplPart p (x * y) = pComplPart p x * pComplPart p y := by
  let ux : Mˣ := hx.isUnit.unit
  let uy : Mˣ := hy.isUnit.unit
  have hux : IsOfFinOrder ux := (units_isOfFinOrder_iff ux).mpr (by simpa [ux] using hx)
  have huy : IsOfFinOrder uy := (units_isOfFinOrder_iff uy).mpr (by simpa [uy] using hy)
  have heq := (units_pComplPart_and_pPart_mul hp hux huy).1
  calc pComplPart p (x * y)
      = pComplPart p (((ux * uy : Mˣ) : M)) := by simp [ux, uy]
    _ = ((pComplPart p (ux * uy) : Mˣ) : M) := (units_val_pComplPart p (ux * uy)).symm
    _ = ((pComplPart p ux * pComplPart p uy : Mˣ) : M) := by rw [← heq]
    _ = pComplPart p x * pComplPart p y := by simp [units_val_pComplPart, ux, uy]

/-- In a commutative monoid `M`, `Monoid.pPart p` is multiplicative on finite-order elements at any
prime `p`. -/
theorem pPart_mul {p : ℕ} (hp : p.Prime) {M : Type*} [CommMonoid M] {x y : M}
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    pPart p (x * y) = pPart p x * pPart p y := by
  let ux : Mˣ := hx.isUnit.unit
  let uy : Mˣ := hy.isUnit.unit
  have hux : IsOfFinOrder ux := (units_isOfFinOrder_iff ux).mpr (by simpa [ux] using hx)
  have huy : IsOfFinOrder uy := (units_isOfFinOrder_iff uy).mpr (by simpa [uy] using hy)
  have heq := (units_pComplPart_and_pPart_mul hp hux huy).2
  calc pPart p (x * y)
      = pPart p (((ux * uy : Mˣ) : M)) := by simp [ux, uy]
    _ = ((pPart p (ux * uy) : Mˣ) : M) := (units_val_pPart p (ux * uy)).symm
    _ = ((pPart p ux * pPart p uy : Mˣ) : M) := by rw [← heq]
    _ = pPart p x * pPart p y := by simp [units_val_pPart, ux, uy]

end Monoid

end PrimaryPartMul

section VanishingRootSums

namespace rootsOfUnity

/-- A tuple `ζ : Fin n → K` in a commutative ring `K` is a **vanishing sum of roots of unity** if
every entry has finite multiplicative order and the sum of all entries equals `0`. -/
def IsVanishingRootSum {K : Type*} [CommRing K] {n : ℕ} (ζ : Fin n → K) : Prop :=
  (∀ i, IsOfFinOrder (ζ i)) ∧ ∑ i, ζ i = 0

/-- Definitional unfolding of `rootsOfUnity.IsVanishingRootSum`. -/
theorem isVanishingRootSum_def {K : Type*} [CommRing K] {n : ℕ} :
    IsVanishingRootSum (K := K) (n := n) =
      fun ζ ↦ (∀ i, IsOfFinOrder (ζ i)) ∧ ∑ i, ζ i = 0 := by rfl

@[simp, grind =]
theorem isVanishingRootSum_iff {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K} :
    IsVanishingRootSum ζ ↔ (∀ i, IsOfFinOrder (ζ i)) ∧ ∑ i, ζ i = 0 := by rfl

/-- Every entry of a vanishing sum of roots of unity has finite multiplicative order. -/
theorem IsVanishingRootSum.isOfFinOrder {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K}
    (h : IsVanishingRootSum ζ) (i : Fin n) : IsOfFinOrder (ζ i) :=
  h.1 i

/-- The entries of a vanishing sum of roots of unity sum to `0`. -/
theorem IsVanishingRootSum.sum_eq_zero {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K}
    (h : IsVanishingRootSum ζ) : ∑ i, ζ i = 0 :=
  h.2

/-- The empty tuple `Fin 0 → K` is vacuously a vanishing sum of roots of unity. -/
theorem isVanishingRootSum_fin_zero {K : Type*} [CommRing K] (ζ : Fin 0 → K) :
    IsVanishingRootSum ζ :=
  ⟨fun i ↦ i.elim0, by simp⟩

/-- Over a nontrivial commutative ring `K`, no singleton tuple `Fin 1 → K` is a vanishing sum of
roots of unity. -/
theorem not_isVanishingRootSum_fin_one {K : Type*} [CommRing K] [Nontrivial K] (ζ : Fin 1 → K) :
    ¬ IsVanishingRootSum ζ := by
  rintro ⟨hfin, hsum⟩
  rw [Fin.sum_univ_one] at hsum
  exact (hfin 0).isUnit.ne_zero hsum

/-- Multiplying every entry of `ζ` on the left by a finite-order element `u` preserves
`rootsOfUnity.IsVanishingRootSum`. -/
theorem IsVanishingRootSum.mul_left {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K}
    (h : IsVanishingRootSum ζ) {u : K} (hu : IsOfFinOrder u) :
    IsVanishingRootSum (fun i ↦ u * ζ i) :=
  ⟨fun i ↦ (Commute.all u (ζ i)).isOfFinOrder_mul hu (h.1 i),
    by rw [← Finset.mul_sum, h.2, mul_zero]⟩

private lemma isOfFinOrder_inv_unit_val {K : Type*} [Monoid K] {u : K} (hu : IsOfFinOrder u) :
    IsOfFinOrder ((hu.isUnit.unit⁻¹ : Kˣ) : K) := by
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  have hum : hu.isUnit.unit ^ m = 1 :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow)
  rw [← Units.val_pow_eq_pow_val, inv_pow, hum, inv_one, Units.val_one]

/-- Rotation invariance of `rootsOfUnity.IsVanishingRootSum` under left multiplication by any
finite-order element `u`. -/
theorem isVanishingRootSum_mul_left_iff {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K} {u : K}
    (hu : IsOfFinOrder u) :
    IsVanishingRootSum (fun i ↦ u * ζ i) ↔ IsVanishingRootSum ζ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left hu⟩
  let uinv : K := (hu.isUnit.unit⁻¹ : Kˣ)
  have huinv : IsOfFinOrder uinv := isOfFinOrder_inv_unit_val hu
  have h' := h.mul_left huinv
  have heq : (fun i ↦ uinv * (u * ζ i)) = ζ := by
    funext i
    rw [← mul_assoc]
    change ((hu.isUnit.unit⁻¹ : Kˣ) : K) * (hu.isUnit.unit : K) * ζ i = ζ i
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rwa [heq] at h'

/-- Reindexing `ζ` along an equivalence `Fin m ≃ Fin n` preserves
`rootsOfUnity.IsVanishingRootSum`. -/
theorem IsVanishingRootSum.comp_equiv {K : Type*} [CommRing K] {m n : ℕ} (e : Fin m ≃ Fin n)
    {ζ : Fin n → K} (h : IsVanishingRootSum ζ) : IsVanishingRootSum (ζ ∘ e) :=
  ⟨fun i ↦ h.1 (e i), by rw [Function.comp_def, Equiv.sum_comp e, h.2]⟩

/-- Reindexing equivalence for `rootsOfUnity.IsVanishingRootSum`. -/
theorem isVanishingRootSum_comp_equiv_iff {K : Type*} [CommRing K] {m n : ℕ} (e : Fin m ≃ Fin n)
    {ζ : Fin n → K} : IsVanishingRootSum (ζ ∘ e) ↔ IsVanishingRootSum ζ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Any ring homomorphism preserves `rootsOfUnity.IsVanishingRootSum`. -/
theorem IsVanishingRootSum.map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) {n : ℕ}
    {ζ : Fin n → K} (h : IsVanishingRootSum ζ) : IsVanishingRootSum (fun i ↦ f (ζ i)) := by
  refine ⟨fun i ↦ ?_, by rw [← map_sum, h.2, map_zero]⟩
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.1 i)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, hpow, map_one]⟩

/-- Injective ring homomorphisms reflect and preserve `rootsOfUnity.IsVanishingRootSum`. -/
theorem isVanishingRootSum_map_iff {K L : Type*} [CommRing K] [CommRing L] {f : K →+* L}
    (hf : Function.Injective f) {n : ℕ} {ζ : Fin n → K} :
    IsVanishingRootSum (fun i ↦ f (ζ i)) ↔ IsVanishingRootSum ζ := by
  refine ⟨fun ⟨hfin, hsum⟩ ↦ ⟨fun i ↦ ?_, ?_⟩, fun h ↦ h.map f⟩
  · obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hfin i)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hf (by rw [map_pow, hpow, map_one])⟩
  · exact hf (by rw [map_sum, hsum, map_zero])

/-- A tuple `ζ : Fin n → K` in a commutative ring `K` is a **minimal vanishing sum of roots of
unity** if (whenever `n > 0`) it satisfies the canonical unit-coefficient predicate
`rootsOfUnity.IsMinimalVanishingSum K (fun _ ↦ 1) ζ`. Equivalently, it is a vanishing sum of
roots of unity and no nonempty proper subset of indices has vanishing subsum. -/
def IsMinimalVanishingRootSum {K : Type*} [CommRing K] {n : ℕ} (ζ : Fin n → K) : Prop :=
  Nonempty (Fin n) → IsMinimalVanishingSum K (fun _ : Fin n ↦ (1 : ℤ)) ζ

/-- Bridge between the canonical predicate `rootsOfUnity.IsMinimalVanishingSum` with unit
coefficients on `Fin n` and `rootsOfUnity.IsMinimalVanishingRootSum`. -/
theorem isMinimalVanishingSum_unit_iff {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K} :
    IsMinimalVanishingSum K (fun _ : Fin n ↦ (1 : ℤ)) ζ ↔
      Nonempty (Fin n) ∧ IsMinimalVanishingRootSum ζ :=
  ⟨fun h ↦ ⟨((isMinimalVanishingSum_iff K _ ζ).mp h).1, fun _ ↦ h⟩, fun ⟨hne, h⟩ ↦ h hne⟩

@[simp, grind =]
theorem isMinimalVanishingRootSum_iff {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K} :
    IsMinimalVanishingRootSum ζ ↔
      IsVanishingRootSum ζ ∧
        ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, ζ i ≠ 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨isVanishingRootSum_fin_zero ζ, fun _ ⟨i, _⟩ _ ↦ i.elim0⟩
    · obtain ⟨_, _, hord, hsum, hsub⟩ := (isMinimalVanishingSum_iff K _ ζ).mp (h ⟨⟨0, hn⟩⟩)
      refine ⟨⟨fun i ↦ isOfFinOrder_iff_pow_eq_one.mpr (hord i), ?_⟩, fun s hs hne ↦ ?_⟩
      · simpa only [Int.cast_one, one_mul] using hsum
      · simpa only [Int.cast_one, one_mul] using hsub s hs hne
  · rintro ⟨⟨hfin, hsum⟩, hsub⟩ hne
    refine (isMinimalVanishingSum_iff K _ ζ).mpr
      ⟨hne, fun _ ↦ one_ne_zero, fun i ↦ isOfFinOrder_iff_pow_eq_one.mp (hfin i), ?_, ?_⟩
    · simpa only [Int.cast_one, one_mul] using hsum
    · intro s hs hsuniv
      simpa only [Int.cast_one, one_mul] using hsub s hs hsuniv

/-- Definitional unfolding of `rootsOfUnity.IsMinimalVanishingRootSum`. -/
theorem isMinimalVanishingRootSum_def {K : Type*} [CommRing K] {n : ℕ} :
    IsMinimalVanishingRootSum (K := K) (n := n) =
      fun ζ ↦ IsVanishingRootSum ζ ∧
        ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, ζ i ≠ 0 := by
  funext ζ
  exact propext isMinimalVanishingRootSum_iff

/-- Every minimal vanishing sum of roots of unity is a vanishing sum of roots of unity. -/
theorem IsMinimalVanishingRootSum.isVanishingRootSum {K : Type*} [CommRing K] {n : ℕ}
    {ζ : Fin n → K} (h : IsMinimalVanishingRootSum ζ) : IsVanishingRootSum ζ :=
  (isMinimalVanishingRootSum_iff.mp h).1

/-- In a minimal vanishing sum of roots of unity, every nonempty proper subset has nonzero sum. -/
theorem IsMinimalVanishingRootSum.sum_ne_zero {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K}
    (h : IsMinimalVanishingRootSum ζ) {s : Finset (Fin n)} (hs : s.Nonempty)
    (hne : s ≠ Finset.univ) : ∑ i ∈ s, ζ i ≠ 0 :=
  (isMinimalVanishingRootSum_iff.mp h).2 s hs hne

/-- If a nonempty subset of a minimal vanishing sum has zero sum, it is all of `Finset.univ`. -/
theorem IsMinimalVanishingRootSum.eq_univ_of_sum_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    {ζ : Fin n → K} (h : IsMinimalVanishingRootSum ζ) {s : Finset (Fin n)} (hs : s.Nonempty)
    (hsum : ∑ i ∈ s, ζ i = 0) : s = Finset.univ := by
  by_contra hne
  exact h.sum_ne_zero hs hne hsum

/-- The empty tuple `Fin 0 → K` is vacuously a minimal vanishing sum of roots of unity. -/
theorem isMinimalVanishingRootSum_fin_zero {K : Type*} [CommRing K] (ζ : Fin 0 → K) :
    IsMinimalVanishingRootSum ζ :=
  fun ⟨i⟩ ↦ i.elim0

/-- Over a nontrivial commutative ring `K`, no singleton tuple `Fin 1 → K` is a minimal vanishing
sum of roots of unity. -/
theorem not_isMinimalVanishingRootSum_fin_one {K : Type*} [CommRing K] [Nontrivial K]
    (ζ : Fin 1 → K) : ¬ IsMinimalVanishingRootSum ζ :=
  fun h ↦ not_isVanishingRootSum_fin_one ζ h.isVanishingRootSum

/-- Multiplying every entry of `ζ` on the left by a finite-order element `u` preserves
`rootsOfUnity.IsMinimalVanishingRootSum`. -/
theorem IsMinimalVanishingRootSum.mul_left {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K}
    (h : IsMinimalVanishingRootSum ζ) {u : K} (hu : IsOfFinOrder u) :
    IsMinimalVanishingRootSum (fun i ↦ u * ζ i) := by
  refine isMinimalVanishingRootSum_iff.mpr ⟨h.isVanishingRootSum.mul_left hu, fun s hs hne hsum ↦
    h.sum_ne_zero hs hne ?_⟩
  rw [← Finset.mul_sum] at hsum
  exact hu.isUnit.mul_right_eq_zero.mp hsum

/-- Rotation invariance of `rootsOfUnity.IsMinimalVanishingRootSum` under left multiplication by
any finite-order element `u`. -/
theorem isMinimalVanishingRootSum_mul_left_iff {K : Type*} [CommRing K] {n : ℕ} {ζ : Fin n → K}
    {u : K} (hu : IsOfFinOrder u) :
    IsMinimalVanishingRootSum (fun i ↦ u * ζ i) ↔ IsMinimalVanishingRootSum ζ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left hu⟩
  let uinv : K := (hu.isUnit.unit⁻¹ : Kˣ)
  have huinv : IsOfFinOrder uinv := isOfFinOrder_inv_unit_val hu
  have h' := h.mul_left huinv
  have heq : (fun i ↦ uinv * (u * ζ i)) = ζ := by
    funext i
    rw [← mul_assoc]
    change ((hu.isUnit.unit⁻¹ : Kˣ) : K) * (hu.isUnit.unit : K) * ζ i = ζ i
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rwa [heq] at h'

/-- Reindexing `ζ` along an equivalence `Fin m ≃ Fin n` preserves
`rootsOfUnity.IsMinimalVanishingRootSum`. -/
theorem IsMinimalVanishingRootSum.comp_equiv {K : Type*} [CommRing K] {m n : ℕ}
    (e : Fin m ≃ Fin n) {ζ : Fin n → K} (h : IsMinimalVanishingRootSum ζ) :
    IsMinimalVanishingRootSum (ζ ∘ e) := by
  refine isMinimalVanishingRootSum_iff.mpr
    ⟨h.isVanishingRootSum.comp_equiv e, fun s hs hne hsum ↦ ?_⟩
  have hs' : (s.map e.toEmbedding).Nonempty := hs.map
  have hne' : s.map e.toEmbedding ≠ Finset.univ := fun heq ↦ hne <| by
    ext i
    simp only [Finset.mem_univ, iff_true]
    have hi : e i ∈ s.map e.toEmbedding := heq ▸ Finset.mem_univ (e i)
    simpa using Finset.mem_map_equiv.mp hi
  have hsum' : ∑ j ∈ s.map e.toEmbedding, ζ j = 0 := by
    rwa [Finset.sum_map]
  exact h.sum_ne_zero hs' hne' hsum'

/-- Reindexing equivalence for `rootsOfUnity.IsMinimalVanishingRootSum`. -/
theorem isMinimalVanishingRootSum_comp_equiv_iff {K : Type*} [CommRing K] {m n : ℕ}
    (e : Fin m ≃ Fin n) {ζ : Fin n → K} :
    IsMinimalVanishingRootSum (ζ ∘ e) ↔ IsMinimalVanishingRootSum ζ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Injective ring homomorphisms reflect and preserve `rootsOfUnity.IsMinimalVanishingRootSum`. -/
theorem isMinimalVanishingRootSum_map_iff {K L : Type*} [CommRing K] [CommRing L] {f : K →+* L}
    (hf : Function.Injective f) {n : ℕ} {ζ : Fin n → K} :
    IsMinimalVanishingRootSum (fun i ↦ f (ζ i)) ↔ IsMinimalVanishingRootSum ζ := by
  rw [isMinimalVanishingRootSum_iff, isMinimalVanishingRootSum_iff, isVanishingRootSum_map_iff hf]
  refine and_congr_right' (forall_congr' fun s ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
  rw [← map_sum, ← map_zero f, hf.ne_iff]

private lemma orderEmbOfFin_symm_orderIsoOfFin {n : ℕ} (S : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ S) : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) = x :=
  congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

private lemma sum_comp_orderEmbOfFin {K : Type*} [AddCommMonoid K] {n : ℕ} (S : Finset (Fin n))
    (f : Fin n → K) : ∑ j : Fin #S, f (S.orderEmbOfFin rfl j) = ∑ i ∈ S, f i := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ S.orderEmbOfFin_mem rfl j,
      fun hx ↦ ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩, orderEmbOfFin_symm_orderIsoOfFin S hx⟩⟩
  conv_rhs => rw [← hmap, Finset.sum_map]
  rfl

/-- **Minimal-subsum partition theorem**: a tuple `ζ : Fin n → K` in a commutative ring `K` is a
vanishing sum of roots of unity if and only if `Finset.univ : Finset (Fin n)` admits a partition
into pairwise disjoint nonempty subsets each of whose restricted tuples is a minimal vanishing sum
of roots of unity. -/
theorem isVanishingRootSum_iff_exists_partition {K : Type*} [CommRing K] {n : ℕ}
    {ζ : Fin n → K} :
    IsVanishingRootSum ζ ↔
      ∃ P : Finset (Finset (Fin n)),
        (∀ S ∈ P, S.Nonempty) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ ∧
        ∀ S ∈ P, IsMinimalVanishingRootSum (ζ ∘ S.orderEmbOfFin rfl) := by
  refine ⟨?_, ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hζ
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨∅, by simp, by simp, ?_, by simp⟩
        ext i; exact i.elim0
      · by_cases hmin : IsMinimalVanishingRootSum ζ
        · refine ⟨{Finset.univ}, ?_, by simp, by simp, ?_⟩
          · intro S hS
            rw [Finset.mem_singleton.mp hS]
            exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          · intro S hS
            rcases Finset.mem_singleton.mp hS with rfl
            let e : Fin #(Finset.univ : Finset (Fin n)) ≃o Fin n :=
              Fin.castOrderIso (Finset.card_fin n)
            have he : ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl : _ → Fin n) =
                e.toEquiv := by
              have hu := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin n))) rfl
                (f := e.toOrderEmbedding) (fun _ ↦ Finset.mem_univ _)
              exact (congrArg DFunLike.coe hu).symm
            rw [he]
            exact hmin.comp_equiv e.toEquiv
        · have hex : ∃ s : Finset (Fin n), s.Nonempty ∧ s ≠ Finset.univ ∧ ∑ i ∈ s, ζ i = 0 := by
            rw [isMinimalVanishingRootSum_iff, not_and] at hmin
            have hnot := hmin hζ
            push Not at hnot
            exact hnot
          obtain ⟨s, hs_ne, hs_univ, hs_sum⟩ := hex
          set t : Finset (Fin n) := sᶜ
          have ht_ne : t.Nonempty := by
            rw [← Finset.ne_empty_iff_nonempty]
            intro ht0
            apply hs_univ
            ext i
            simp only [Finset.mem_univ, iff_true]
            by_contra his
            have hit : i ∈ t := Finset.mem_compl.mpr his
            rw [ht0] at hit
            exact Finset.notMem_empty i hit
          have hs_lt : #s < n := by
            have hlt : #s < #(Finset.univ : Finset (Fin n)) :=
              Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, hs_univ⟩)
            simpa using hlt
          have ht_lt : #t < n := by
            have hcard : #s + #t = n := by
              simp [t]
            have hs_pos : 0 < #s := Finset.card_pos.mpr hs_ne
            omega
          have ht_sum : ∑ i ∈ t, ζ i = 0 := by
            have htot : ∑ i ∈ s, ζ i + ∑ i ∈ t, ζ i = ∑ i : Fin n, ζ i :=
              Finset.sum_add_sum_compl s ζ
            rw [hs_sum, zero_add, hζ.2] at htot
            exact htot
          have hζs : IsVanishingRootSum (ζ ∘ s.orderEmbOfFin rfl) :=
            ⟨fun j ↦ hζ.1 _, by rw [Function.comp_def, sum_comp_orderEmbOfFin, hs_sum]⟩
          have hζt : IsVanishingRootSum (ζ ∘ t.orderEmbOfFin rfl) :=
            ⟨fun j ↦ hζ.1 _, by rw [Function.comp_def, sum_comp_orderEmbOfFin, ht_sum]⟩
          obtain ⟨Ps, hPs_ne, hPs_disj, hPs_union, hPs_min⟩ := ih #s hs_lt hζs
          obtain ⟨Pt, hPt_ne, hPt_disj, hPt_union, hPt_min⟩ := ih #t ht_lt hζt
          let fs : Finset (Fin #s) ↪ Finset (Fin n) :=
            (Finset.mapEmbedding (s.orderEmbOfFin rfl).toEmbedding).toEmbedding
          let ft : Finset (Fin #t) ↪ Finset (Fin n) :=
            (Finset.mapEmbedding (t.orderEmbOfFin rfl).toEmbedding).toEmbedding
          have hfs_eq : ∀ A : Finset (Fin #s), fs A = A.map (s.orderEmbOfFin rfl).toEmbedding :=
            fun _ ↦ rfl
          have hft_eq : ∀ B : Finset (Fin #t), ft B = B.map (t.orderEmbOfFin rfl).toEmbedding :=
            fun _ ↦ rfl
          have hsub_s : ∀ A : Finset (Fin #s), fs A ⊆ s := fun A x hx ↦ by
            rw [hfs_eq] at hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
            exact s.orderEmbOfFin_mem rfl j
          have hsub_t : ∀ B : Finset (Fin #t), ft B ⊆ t := fun B x hx ↦ by
            rw [hft_eq] at hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
            exact t.orderEmbOfFin_mem rfl j
          refine ⟨Ps.map fs ∪ Pt.map ft, ?_, ?_, ?_, ?_⟩
          · intro S hS
            rcases Finset.mem_union.mp hS with hSs | hSt
            · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hSs
              rw [hfs_eq]
              exact (hPs_ne A hA).map
            · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hSt
              rw [hft_eq]
              exact (hPt_ne B hB).map
          · intro S₁ hS₁ S₂ hS₂ hne
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hS₁) with h1s | h1t <;>
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hS₂) with h2s | h2t
            · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp h1s
              obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_map.mp h2s
              have hAne : A₁ ≠ A₂ := fun h ↦ hne (congrArg fs h)
              change Disjoint (fs A₁) (fs A₂)
              rw [hfs_eq, hfs_eq]
              exact (Finset.disjoint_map _).mpr (hPs_disj hA₁ hA₂ hAne)
            · obtain ⟨A₁, _, rfl⟩ := Finset.mem_map.mp h1s
              obtain ⟨B₂, _, rfl⟩ := Finset.mem_map.mp h2t
              exact Disjoint.mono (hsub_s A₁) (hsub_t B₂) disjoint_compl_right
            · obtain ⟨B₁, _, rfl⟩ := Finset.mem_map.mp h1t
              obtain ⟨A₂, _, rfl⟩ := Finset.mem_map.mp h2s
              exact Disjoint.mono (hsub_t B₁) (hsub_s A₂) disjoint_compl_left
            · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_map.mp h1t
              obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_map.mp h2t
              have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg ft h)
              change Disjoint (ft B₁) (ft B₂)
              rw [hft_eq, hft_eq]
              exact (Finset.disjoint_map _).mpr (hPt_disj hB₁ hB₂ hBne)
          · ext x
            simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, id_eq,
              Finset.mem_univ, iff_true]
            by_cases hxs : x ∈ s
            · let jx : Fin #s := (s.orderIsoOfFin rfl).symm ⟨x, hxs⟩
              have hjx : jx ∈ Ps.biUnion id := hPs_union ▸ Finset.mem_univ jx
              obtain ⟨A, hA, hjA⟩ := Finset.mem_biUnion.mp hjx
              refine ⟨fs A, Or.inl ⟨A, hA, rfl⟩, ?_⟩
              rw [hfs_eq]
              exact Finset.mem_map.mpr ⟨jx, hjA, orderEmbOfFin_symm_orderIsoOfFin s hxs⟩
            · have hxt : x ∈ t := Finset.mem_compl.mpr hxs
              let jx : Fin #t := (t.orderIsoOfFin rfl).symm ⟨x, hxt⟩
              have hjx : jx ∈ Pt.biUnion id := hPt_union ▸ Finset.mem_univ jx
              obtain ⟨B, hB, hjB⟩ := Finset.mem_biUnion.mp hjx
              refine ⟨ft B, Or.inr ⟨B, hB, rfl⟩, ?_⟩
              rw [hft_eq]
              exact Finset.mem_map.mpr ⟨jx, hjB, orderEmbOfFin_symm_orderIsoOfFin t hxt⟩
          · intro S hS
            rcases Finset.mem_union.mp hS with hSs | hSt
            · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hSs
              have hcard : #(fs A) = #A := by rw [hfs_eq]; exact Finset.card_map _
              let g : Fin #(fs A) ↪o Fin n :=
                ((Fin.castOrderIso hcard).toOrderEmbedding.trans
                  (A.orderEmbOfFin rfl)).trans (s.orderEmbOfFin rfl)
              have hg_mem : ∀ k, g k ∈ fs A := fun k ↦ by
                change g k ∈ A.map (s.orderEmbOfFin rfl).toEmbedding
                exact Finset.mem_map.mpr ⟨A.orderEmbOfFin rfl (Fin.cast hcard k),
                  A.orderEmbOfFin_mem rfl _, rfl⟩
              have hg_eq : (g : Fin #(fs A) → Fin n) = (fs A).orderEmbOfFin rfl :=
                congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' rfl hg_mem)
              rw [← hg_eq]
              exact (hPs_min A hA).comp_equiv (Fin.castOrderIso hcard).toEquiv
            · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hSt
              have hcard : #(ft B) = #B := by rw [hft_eq]; exact Finset.card_map _
              let g : Fin #(ft B) ↪o Fin n :=
                ((Fin.castOrderIso hcard).toOrderEmbedding.trans
                  (B.orderEmbOfFin rfl)).trans (t.orderEmbOfFin rfl)
              have hg_mem : ∀ k, g k ∈ ft B := fun k ↦ by
                change g k ∈ B.map (t.orderEmbOfFin rfl).toEmbedding
                exact Finset.mem_map.mpr ⟨B.orderEmbOfFin rfl (Fin.cast hcard k),
                  B.orderEmbOfFin_mem rfl _, rfl⟩
              have hg_eq : (g : Fin #(ft B) → Fin n) = (ft B).orderEmbOfFin rfl :=
                congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' rfl hg_mem)
              rw [← hg_eq]
              exact (hPt_min B hB).comp_equiv (Fin.castOrderIso hcard).toEquiv
  · rintro ⟨P, _, hP_disj, hP_union, hP_min⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi : i ∈ P.biUnion id := hP_union ▸ Finset.mem_univ i
      obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi
      let j : Fin #S := (S.orderIsoOfFin rfl).symm ⟨i, hiS⟩
      have hj : S.orderEmbOfFin rfl j = i := orderEmbOfFin_symm_orderIsoOfFin S hiS
      simpa [Function.comp_def, hj] using (hP_min S hS).isVanishingRootSum.1 j
    · calc ∑ i : Fin n, ζ i
          = ∑ i ∈ P.biUnion id, ζ i := by rw [hP_union]
        _ = ∑ S ∈ P, ∑ i ∈ S, ζ i := Finset.sum_biUnion hP_disj
        _ = ∑ S ∈ P, 0 := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [← sum_comp_orderEmbOfFin]
            exact (hP_min S hS).isVanishingRootSum.2
        _ = 0 := Finset.sum_const_zero

end rootsOfUnity

namespace IsPrimitiveRoot

/-- For a prime `p` and a primitive `p`-th root of unity `ω` in a characteristic-zero integral
domain `K`, the tuple `(1, ω, …, ω ^ (p - 1))` is a minimal vanishing sum of roots of unity. -/
theorem isMinimalVanishingRootSum_pow_prime {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {p : ℕ} (hp : p.Prime) {ω : K} (hω : IsPrimitiveRoot ω p) :
    rootsOfUnity.IsMinimalVanishingRootSum (fun j : Fin p ↦ ω ^ j.val) := by
  have hω_fin : IsOfFinOrder ω := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hω.pow_eq_one⟩
  refine rootsOfUnity.isMinimalVanishingRootSum_iff.mpr
    ⟨⟨fun j ↦ hω_fin.pow, ?_⟩, fun s hs hne ↦ ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) p]
    exact hω.geom_sum_eq_zero hp.one_lt
  · have hs_pos : 0 < #s := Finset.card_pos.mpr hs
    have hs_lt : #s < p := by
      have hlt : #s < #(Finset.univ : Finset (Fin p)) :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, hne⟩)
      simpa using hlt
    have hs_lt_minFac : #s < p.minFac := hs_lt.trans_eq hp.minFac_eq.symm
    rw [← rootsOfUnity.sum_comp_orderEmbOfFin s (fun j : Fin p ↦ ω ^ j.val)]
    exact hω.sum_pow_ne_zero_of_lt_minFac hp.one_lt hs_pos hs_lt_minFac
      (fun k ↦ (s.orderEmbOfFin rfl k).val)

end IsPrimitiveRoot

end VanishingRootSums

section MannTheorem

namespace rootsOfUnity

/-- **Mann's theorem (1965)**: for any minimal vanishing sum of roots of unity `ζ : Fin n → K` in a
characteristic-zero integral domain `K`, there exists a nonzero finite-order root of unity `ρ : K`
such that `(ρ * ζ i) ^ primorial n = 1` for every `i : Fin n`, where `primorial n` is the product
of all primes at most `n`. -/
theorem exists_rotation_pow_primorial_eq_one {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {n : ℕ} {ζ : Fin n → K} (hζ : IsMinimalVanishingRootSum ζ) :
    ∃ ρ : K, IsOfFinOrder ρ ∧ ρ ≠ 0 ∧ ∀ i : Fin n, (ρ * ζ i) ^ primorial n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, IsOfFinOrder.one, one_ne_zero, fun i ↦ i.elim0⟩
  · let i₀ : Fin n := ⟨0, hn⟩
    have hmin : IsMinimalVanishingSum K (fun _ : Fin n ↦ (1 : ℤ)) ζ := hζ ⟨i₀⟩
    obtain ⟨m, hm_pos, hm_pow⟩ := ((isMinimalVanishingSum_iff K _ ζ).mp hmin).2.2.1 i₀
    let ρ : K := ζ i₀ ^ (m - 1)
    have hρ_mul : ρ * ζ i₀ = 1 := by
      calc ρ * ζ i₀ = ζ i₀ ^ ((m - 1) + 1) := by rw [pow_add, pow_one]
        _ = ζ i₀ ^ m := by congr 1; omega
        _ = 1 := hm_pow
    have hρ_fin : IsOfFinOrder ρ :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨m, hm_pos, by rw [← pow_mul, mul_comm, pow_mul, hm_pow, one_pow]⟩
    refine ⟨ρ, hρ_fin, hρ_fin.isUnit.ne_zero, fun i ↦ ?_⟩
    have hpow : ζ i ^ primorial n = ζ i₀ ^ primorial n := by
      simpa only [Fintype.card_fin] using mann_minimalVanishingSum_pow_eq_one hmin i₀ i
    rw [mul_pow, hpow, ← mul_pow, hρ_mul, one_pow]

/-- **Mann's squarefree exponent theorem**: for any minimal vanishing sum of roots of unity
`ζ : Fin n → K` in a characteristic-zero integral domain `K`, there exist a squarefree natural
number `m` and a nonzero finite-order root of unity `ρ : K` such that `(ρ * ζ i) ^ m = 1` for
every `i : Fin n`. -/
theorem exists_squarefree_rotation_pow_eq_one {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {n : ℕ} {ζ : Fin n → K} (hζ : IsMinimalVanishingRootSum ζ) :
    ∃ m : ℕ, Squarefree m ∧ ∃ ρ : K, IsOfFinOrder ρ ∧ ρ ≠ 0 ∧ ∀ i : Fin n, (ρ * ζ i) ^ m = 1 :=
  ⟨primorial n, squarefree_primorial n, exists_rotation_pow_primorial_eq_one hζ⟩

/-- If a minimal vanishing sum of roots of unity `ζ : Fin n → K` in a characteristic-zero integral
domain contains at least one entry annihilated by `primorial n`, then every entry satisfies
`ζ i ^ primorial n = 1` without rotation. -/
theorem IsMinimalVanishingRootSum.pow_primorial_eq_one_of_exists {K : Type*} [CommRing K]
    [IsDomain K] [CharZero K] {n : ℕ} {ζ : Fin n → K} (hζ : IsMinimalVanishingRootSum ζ)
    (hex : ∃ i₀ : Fin n, ζ i₀ ^ primorial n = 1) (i : Fin n) : ζ i ^ primorial n = 1 := by
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨ρ, _, _, hpow⟩ := exists_rotation_pow_primorial_eq_one hζ
  have hρ_prim : ρ ^ primorial n = 1 := by
    have h0 := hpow i₀
    rwa [mul_pow, hi₀, mul_one] at h0
  have hi := hpow i
  rw [mul_pow, hρ_prim, one_mul] at hi
  exact hi

/-- Normalized corollary of Mann's theorem: if `1` occurs among the entries of a minimal vanishing
sum `ζ : Fin n → K` in a characteristic-zero integral domain, then `ζ i ^ primorial n = 1` for
every `i`. -/
theorem IsMinimalVanishingRootSum.pow_primorial_eq_one_of_exists_eq_one {K : Type*} [CommRing K]
    [IsDomain K] [CharZero K] {n : ℕ} {ζ : Fin n → K} (hζ : IsMinimalVanishingRootSum ζ)
    (hex : ∃ i₀ : Fin n, ζ i₀ = 1) (i : Fin n) : ζ i ^ primorial n = 1 := by
  obtain ⟨i₀, hi₀⟩ := hex
  exact hζ.pow_primorial_eq_one_of_exists ⟨i₀, by rw [hi₀, one_pow]⟩ i

/-- Local primary rigidity in Mann's theorem: for any minimal vanishing sum `ζ : Fin n → K` in a
characteristic-zero integral domain and any prime `p > n`, all entries have identical `p`-primary
parts `Monoid.pPart p (ζ i) = Monoid.pPart p (ζ j)`. -/
theorem IsMinimalVanishingRootSum.pPart_eq_of_gt {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {n p : ℕ} {ζ : Fin n → K} (hζ : IsMinimalVanishingRootSum ζ) (hp : p.Prime) (hgt : n < p)
    (i j : Fin n) : Monoid.pPart p (ζ i) = Monoid.pPart p (ζ j) := by
  obtain ⟨ρ, hρ, _, hpow⟩ := exists_rotation_pow_primorial_eq_one hζ
  have hnot_dvd : ¬ p ∣ primorial n := fun hdvd ↦ not_le.mpr hgt (hp.dvd_primorial_iff.mp hdvd)
  have hordProj : ordProj[p] (primorial n) = 1 := by
    simp [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
  have hpPart_mul_one : ∀ k : Fin n, Monoid.pPart p ρ * Monoid.pPart p (ζ k) = 1 := fun k ↦ by
    have h1 := Monoid.pPart_pow_ordProj_eq_one hp (primorial_ne_zero n) (hpow k)
    rwa [hordProj, pow_one, Monoid.pPart_mul hp hρ (hζ.isVanishingRootSum.1 k)] at h1
  have hne : Monoid.pPart p ρ ≠ 0 := Monoid.pPart_ne_zero p hρ
  exact mul_left_cancel₀ hne ((hpPart_mul_one i).trans (hpPart_mul_one j).symm)

end rootsOfUnity

end MannTheorem

section RatModIntBridge

namespace AddCircle.RatModInt

private def ratToUnitAddCircleHom : ℚ →+ UnitAddCircle where
  toFun q := ((q : ℝ) : UnitAddCircle)
  map_zero' := by simp
  map_add' x y := by push_cast; rw [_root_.AddCircle.coe_add]

private lemma zmultiples_one_le_ker :
    AddSubgroup.zmultiples (1 : ℚ) ≤ ratToUnitAddCircleHom.ker := by
  rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
  simp [ratToUnitAddCircleHom, _root_.AddCircle.coe_period]

/-- Canonical injective additive homomorphism embedding `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` into
`UnitAddCircle = AddCircle (1 : ℝ)`. -/
def toUnitAddCircle : (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) →+ UnitAddCircle :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) ratToUnitAddCircleHom zmultiples_one_le_ker

@[simp, grind =]
theorem toUnitAddCircle_mk (q : ℚ) :
    toUnitAddCircle (QuotientAddGroup.mk q) = ((q : ℝ) : UnitAddCircle) := by rfl

/-- Evaluation of `AddCircle.RatModInt.toUnitAddCircle` on rational casts. -/
theorem toUnitAddCircle_coe (q : ℚ) :
    toUnitAddCircle (q : _root_.AddCircle (1 : ℚ)) = ((q : ℝ) : UnitAddCircle) := by rfl

/-- `AddCircle.RatModInt.toUnitAddCircle` is injective. -/
theorem injective_toUnitAddCircle : Function.Injective toUnitAddCircle := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [toUnitAddCircle_mk, _root_.AddCircle.coe_eq_zero_iff] at hξ
  obtain ⟨z, hz⟩ := hξ
  rw [zsmul_eq_mul, mul_one] at hz
  have hq : (z : ℚ) = q := by exact_mod_cast hz
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp [hq]⟩

/-- The canonical root-of-unity additive character from `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` into
`Circle`, sending `q mod ℤ` to `Circle.exp (2 * π * q)`. -/
noncomputable def toCircle : AddChar (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) Circle :=
  _root_.AddCircle.toCircle_addChar.compAddMonoidHom toUnitAddCircle

/-- Definitional unfolding of `AddCircle.RatModInt.toCircle`. -/
theorem toCircle_def :
    toCircle = _root_.AddCircle.toCircle_addChar.compAddMonoidHom toUnitAddCircle := by rfl

@[simp, grind =]
theorem toCircle_mk (q : ℚ) :
    toCircle (QuotientAddGroup.mk q) = Circle.exp (2 * Real.pi * (q : ℝ)) := by
  rw [toCircle_def, AddChar.compAddMonoidHom_apply, _root_.AddCircle.toCircle_addChar,
    AddChar.coe_mk, toUnitAddCircle_mk, _root_.AddCircle.toCircle_apply_mk, div_one]

/-- Evaluation of `AddCircle.RatModInt.toCircle` on rational casts. -/
theorem toCircle_coe (q : ℚ) :
    toCircle (q : _root_.AddCircle (1 : ℚ)) = Circle.exp (2 * Real.pi * (q : ℝ)) :=
  toCircle_mk q

/-- `AddCircle.RatModInt.toCircle` maps `0` to `1`. -/
theorem toCircle_zero : toCircle 0 = 1 :=
  toCircle.map_zero_eq_one

/-- `AddCircle.RatModInt.toCircle` converts addition in `ℚ/ℤ` to multiplication in `Circle`. -/
theorem toCircle_add (ξ η : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    toCircle (ξ + η) = toCircle ξ * toCircle η :=
  toCircle.map_add_eq_mul ξ η

/-- `AddCircle.RatModInt.toCircle` converts negation in `ℚ/ℤ` to inversion in `Circle`. -/
theorem toCircle_neg (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    toCircle (-ξ) = (toCircle ξ)⁻¹ :=
  toCircle.map_neg_eq_inv ξ

/-- `AddCircle.RatModInt.toCircle` converts subtraction in `ℚ/ℤ` to division in `Circle`. -/
theorem toCircle_sub (ξ η : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    toCircle (ξ - η) = toCircle ξ / toCircle η := by
  rw [sub_eq_add_neg, toCircle_add, toCircle_neg, div_eq_mul_inv]

/-- `AddCircle.RatModInt.toCircle` converts natural scalar multiplication in `ℚ/ℤ` to powers in
`Circle`. -/
theorem toCircle_nsmul (m : ℕ) (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    toCircle (m • ξ) = toCircle ξ ^ m :=
  toCircle.map_nsmul_eq_pow m ξ

/-- `AddCircle.RatModInt.toCircle` converts integer scalar multiplication in `ℚ/ℤ` to `ℤ`-powers in
`Circle`. -/
theorem toCircle_zsmul (z : ℤ) (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    toCircle (z • ξ) = toCircle ξ ^ z :=
  toCircle.map_zsmul_eq_zpow z ξ

/-- The character `AddCircle.RatModInt.toCircle` is injective. -/
theorem injective_toCircle : Function.Injective toCircle :=
  (_root_.AddCircle.injective_toCircle one_ne_zero).comp injective_toUnitAddCircle

@[simp, grind =]
theorem toCircle_eq_one_iff {ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    toCircle ξ = 1 ↔ ξ = 0 := by
  rw [← toCircle_zero, injective_toCircle.eq_iff]

@[simp, grind =]
theorem coe_toCircle_eq_one_iff {ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    (toCircle ξ : ℂ) = 1 ↔ ξ = 0 := by
  rw [Circle.coe_eq_one, toCircle_eq_one_iff]

/-- Every rational angle `ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` has finite additive order. -/
theorem isOfFinAddOrder (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) : IsOfFinAddOrder ξ := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨q.num, ?_⟩
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm]
  exact (Rat.mul_den_eq_num q).symm

/-- For every `ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` and `m : ℕ`, `toCircle ξ ^ m = 1` iff
`m • ξ = 0`. -/
theorem toCircle_pow_eq_one_iff {m : ℕ} {ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    toCircle ξ ^ m = 1 ↔ m • ξ = 0 := by
  rw [← toCircle_nsmul, toCircle_eq_one_iff]

/-- For every `ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` and `m : ℕ`, `m • ξ = 0` iff
`(toCircle ξ : ℂ) ^ m = 1`. -/
theorem nsmul_eq_zero_iff_toCircle_pow_eq_one {m : ℕ} {ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    m • ξ = 0 ↔ (toCircle ξ : ℂ) ^ m = 1 := by
  rw [← Circle.coe_pow, Circle.coe_eq_one, toCircle_pow_eq_one_iff]

/-- Every image `AddCircle.RatModInt.toCircle ξ` has finite multiplicative order in `Circle`. -/
theorem isOfFinOrder_toCircle (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    IsOfFinOrder (toCircle ξ) := by
  obtain ⟨m, hm, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder ξ)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, toCircle_pow_eq_one_iff.mpr h0⟩

/-- Every image `(AddCircle.RatModInt.toCircle ξ : ℂ)` has finite multiplicative order in `ℂ`. -/
theorem isOfFinOrder_coe_toCircle (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    IsOfFinOrder (toCircle ξ : ℂ) := by
  obtain ⟨m, hm, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder ξ)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, nsmul_eq_zero_iff_toCircle_pow_eq_one.mp h0⟩

/-- `AddCircle.RatModInt.toCircle` preserves exact element orders:
`orderOf (toCircle ξ) = addOrderOf ξ`. -/
@[simp, grind =]
theorem orderOf_toCircle (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    orderOf (toCircle ξ) = addOrderOf ξ := by
  have hpos : 0 < addOrderOf ξ := (isOfFinAddOrder ξ).addOrderOf_pos
  refine (orderOf_eq_iff hpos).mpr ⟨toCircle_pow_eq_one_iff.mpr (addOrderOf_nsmul_eq_zero ξ), ?_⟩
  intro m hm_lt hm_pos hpow
  exact not_le.mpr hm_lt (addOrderOf_le_of_nsmul_eq_zero hm_pos (toCircle_pow_eq_one_iff.mp hpow))

/-- Coercing `AddCircle.RatModInt.toCircle ξ` to `ℂ` preserves exact element orders:
`orderOf (toCircle ξ : ℂ) = addOrderOf ξ`. -/
@[simp, grind =]
theorem orderOf_coe_toCircle (ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    orderOf (toCircle ξ : ℂ) = addOrderOf ξ :=
  (orderOf_injective Circle.coeHom Circle.coe_injective (toCircle ξ)).trans (orderOf_toCircle ξ)

/-- Every complex root of unity `z : ℂ` (`IsOfFinOrder z`) lies in the image of
`ξ ↦ (AddCircle.RatModInt.toCircle ξ : ℂ)` on `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`. -/
theorem exists_coe_toCircle_eq_of_isOfFinOrder {z : ℂ} (hz : IsOfFinOrder z) :
    ∃ ξ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), (toCircle ξ : ℂ) = z := by
  let m : ℕ := orderOf z
  have hm_pos : 0 < m := hz.orderOf_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  let u : ℂˣ := hz.isUnit.unit
  have hu_mem : u ∈ rootsOfUnity m ℂ := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simp [u, m, pow_orderOf_eq_one])
  obtain ⟨j, _, hj⟩ := (Complex.mem_rootsOfUnity m u).mp hu_mem
  refine ⟨QuotientAddGroup.mk ((j : ℚ) / (m : ℚ)), ?_⟩
  rw [toCircle_mk, Circle.coe_exp]
  have hcast : ((2 * Real.pi * (((j : ℚ) / (m : ℚ) : ℚ) : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (m : ℂ)) := by
    push_cast
    ring
  rw [hcast, hj]
  exact hz.isUnit.unit_spec

end AddCircle.RatModInt

namespace rootsOfUnity

/-- A tuple `ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` of rational angles is a **vanishing
sum** if the corresponding complex roots of unity `exp(2πi ξ_k)` sum to `0`. -/
def IsRatAngleVanishingSum {n : ℕ}
    (ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) : Prop :=
  ∑ i, (AddCircle.RatModInt.toCircle (ξ i) : ℂ) = 0

/-- Definitional unfolding of `rootsOfUnity.IsRatAngleVanishingSum`. -/
theorem isRatAngleVanishingSum_def {n : ℕ} :
    IsRatAngleVanishingSum (n := n) =
      fun ξ ↦ ∑ i, (AddCircle.RatModInt.toCircle (ξ i) : ℂ) = 0 := by rfl

@[simp, grind =]
theorem isRatAngleVanishingSum_iff {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    IsRatAngleVanishingSum ξ ↔ ∑ i, (AddCircle.RatModInt.toCircle (ξ i) : ℂ) = 0 := by rfl

/-- `rootsOfUnity.IsRatAngleVanishingSum` is equivalent to `rootsOfUnity.IsVanishingRootSum` of the
associated tuple in `ℂ`. -/
theorem isRatAngleVanishingSum_iff_isVanishingRootSum {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    IsRatAngleVanishingSum ξ ↔
      IsVanishingRootSum (fun i ↦ (AddCircle.RatModInt.toCircle (ξ i) : ℂ)) := by
  rw [isVanishingRootSum_iff, isRatAngleVanishingSum_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ AddCircle.RatModInt.isOfFinOrder_coe_toCircle (ξ i), h⟩, fun h ↦ h.2⟩

/-- A tuple `ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` of rational angles is a **minimal
vanishing sum** if it is a vanishing sum and no nonempty proper subset of indices has vanishing
subsum in `ℂ`. -/
def IsMinimalRatAngleVanishingSum {n : ℕ}
    (ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) : Prop :=
  IsRatAngleVanishingSum ξ ∧
    ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
      ∑ i ∈ s, (AddCircle.RatModInt.toCircle (ξ i) : ℂ) ≠ 0

/-- Definitional unfolding of `rootsOfUnity.IsMinimalRatAngleVanishingSum`. -/
theorem isMinimalRatAngleVanishingSum_def {n : ℕ} :
    IsMinimalRatAngleVanishingSum (n := n) =
      fun ξ ↦ IsRatAngleVanishingSum ξ ∧
        ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
          ∑ i ∈ s, (AddCircle.RatModInt.toCircle (ξ i) : ℂ) ≠ 0 := by rfl

@[simp, grind =]
theorem isMinimalRatAngleVanishingSum_iff {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    IsMinimalRatAngleVanishingSum ξ ↔
      IsRatAngleVanishingSum ξ ∧
        ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
          ∑ i ∈ s, (AddCircle.RatModInt.toCircle (ξ i) : ℂ) ≠ 0 := by rfl

/-- Every minimal rational-angle vanishing sum is a rational-angle vanishing sum. -/
theorem IsMinimalRatAngleVanishingSum.isRatAngleVanishingSum {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} (h : IsMinimalRatAngleVanishingSum ξ) :
    IsRatAngleVanishingSum ξ :=
  h.1

/-- `rootsOfUnity.IsMinimalRatAngleVanishingSum` is equivalent to
`rootsOfUnity.IsMinimalVanishingRootSum` of the associated tuple in `ℂ`. -/
theorem isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    IsMinimalRatAngleVanishingSum ξ ↔
      IsMinimalVanishingRootSum (fun i ↦ (AddCircle.RatModInt.toCircle (ξ i) : ℂ)) := by
  rw [isMinimalRatAngleVanishingSum_iff, isMinimalVanishingRootSum_iff,
    isRatAngleVanishingSum_iff_isVanishingRootSum]

/-- Translation invariance of `rootsOfUnity.IsRatAngleVanishingSum` under adding any rational angle
`ρ`. -/
theorem isRatAngleVanishingSum_add_right_iff {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)}
    (ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    IsRatAngleVanishingSum (fun i ↦ ξ i + ρ) ↔ IsRatAngleVanishingSum ξ := by
  rw [isRatAngleVanishingSum_iff_isVanishingRootSum, isRatAngleVanishingSum_iff_isVanishingRootSum]
  have hmul : (fun i ↦ (AddCircle.RatModInt.toCircle (ξ i + ρ) : ℂ)) =
      fun i ↦ (AddCircle.RatModInt.toCircle ρ : ℂ) *
        (AddCircle.RatModInt.toCircle (ξ i) : ℂ) := by
    funext i
    rw [AddCircle.RatModInt.toCircle_add, Circle.coe_mul, mul_comm]
  rw [hmul]
  exact isVanishingRootSum_mul_left_iff (AddCircle.RatModInt.isOfFinOrder_coe_toCircle ρ)

/-- Shifting every entry of `ξ` by `ρ` preserves `rootsOfUnity.IsRatAngleVanishingSum`. -/
theorem IsRatAngleVanishingSum.add_right {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} (h : IsRatAngleVanishingSum ξ)
    (ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    IsRatAngleVanishingSum (fun i ↦ ξ i + ρ) :=
  (isRatAngleVanishingSum_add_right_iff ρ).mpr h

/-- Reindexing equivalence for `rootsOfUnity.IsRatAngleVanishingSum`. -/
theorem isRatAngleVanishingSum_comp_equiv_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    IsRatAngleVanishingSum (ξ ∘ e) ↔ IsRatAngleVanishingSum ξ := by
  rw [isRatAngleVanishingSum_iff_isVanishingRootSum, isRatAngleVanishingSum_iff_isVanishingRootSum]
  exact isVanishingRootSum_comp_equiv_iff e
    (ζ := fun i ↦ (AddCircle.RatModInt.toCircle (ξ i) : ℂ))

/-- Translation invariance of `rootsOfUnity.IsMinimalRatAngleVanishingSum` under adding any
rational angle `ρ`. -/
theorem isMinimalRatAngleVanishingSum_add_right_iff {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)}
    (ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    IsMinimalRatAngleVanishingSum (fun i ↦ ξ i + ρ) ↔ IsMinimalRatAngleVanishingSum ξ := by
  rw [isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum,
    isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum]
  have hmul : (fun i ↦ (AddCircle.RatModInt.toCircle (ξ i + ρ) : ℂ)) =
      fun i ↦ (AddCircle.RatModInt.toCircle ρ : ℂ) *
        (AddCircle.RatModInt.toCircle (ξ i) : ℂ) := by
    funext i
    rw [AddCircle.RatModInt.toCircle_add, Circle.coe_mul, mul_comm]
  rw [hmul]
  exact isMinimalVanishingRootSum_mul_left_iff (AddCircle.RatModInt.isOfFinOrder_coe_toCircle ρ)

/-- Shifting every entry of `ξ` by `ρ` preserves `rootsOfUnity.IsMinimalRatAngleVanishingSum`. -/
theorem IsMinimalRatAngleVanishingSum.add_right {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} (h : IsMinimalRatAngleVanishingSum ξ)
    (ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    IsMinimalRatAngleVanishingSum (fun i ↦ ξ i + ρ) :=
  (isMinimalRatAngleVanishingSum_add_right_iff ρ).mpr h

/-- Reindexing equivalence for `rootsOfUnity.IsMinimalRatAngleVanishingSum`. -/
theorem isMinimalRatAngleVanishingSum_comp_equiv_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    IsMinimalRatAngleVanishingSum (ξ ∘ e) ↔ IsMinimalRatAngleVanishingSum ξ := by
  rw [isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum,
    isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum]
  exact isMinimalVanishingRootSum_comp_equiv_iff e
    (ζ := fun i ↦ (AddCircle.RatModInt.toCircle (ξ i) : ℂ))

/-- Partition theorem for rational-angle vanishing sums in `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`. -/
theorem isRatAngleVanishingSum_iff_exists_partition {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} :
    IsRatAngleVanishingSum ξ ↔
      ∃ P : Finset (Finset (Fin n)),
        (∀ S ∈ P, S.Nonempty) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ ∧
        ∀ S ∈ P, IsMinimalRatAngleVanishingSum (ξ ∘ S.orderEmbOfFin rfl) := by
  rw [isRatAngleVanishingSum_iff_isVanishingRootSum, isVanishingRootSum_iff_exists_partition]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun S ↦ forall_congr' fun _ ↦ ?_
  rw [isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum]
  rfl

/-- **Mann's theorem for rational angles in `ℚ/ℤ`**: if
`ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` is a minimal vanishing sum, there exists a shift
`ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` such that `primorial n • (ξ i + ρ) = 0` for all
`i : Fin n`. -/
theorem exists_shift_nsmul_primorial_eq_zero {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} (hξ : IsMinimalRatAngleVanishingSum ξ) :
    ∃ ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), ∀ i : Fin n, primorial n • (ξ i + ρ) = 0 := by
  have hmin : IsMinimalVanishingRootSum (fun i ↦ (AddCircle.RatModInt.toCircle (ξ i) : ℂ)) :=
    isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum.mp hξ
  obtain ⟨u, hu_fin, _, hu_pow⟩ := exists_rotation_pow_primorial_eq_one hmin
  obtain ⟨ρ, hρ⟩ := AddCircle.RatModInt.exists_coe_toCircle_eq_of_isOfFinOrder hu_fin
  refine ⟨ρ, fun i ↦ AddCircle.RatModInt.nsmul_eq_zero_iff_toCircle_pow_eq_one.mpr ?_⟩
  rw [AddCircle.RatModInt.toCircle_add, Circle.coe_mul, mul_comm, hρ]
  exact hu_pow i

/-- **Mann's squarefree shift theorem in `ℚ/ℤ`**: every minimal rational-angle vanishing sum can be
translated into the `m`-torsion of `ℚ/ℤ` for a squarefree positive integer `m`. -/
theorem exists_squarefree_shift_nsmul_eq_zero {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} (hξ : IsMinimalRatAngleVanishingSum ξ) :
    ∃ m : ℕ, Squarefree m ∧
      ∃ ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), ∀ i : Fin n, m • (ξ i + ρ) = 0 :=
  ⟨primorial n, squarefree_primorial n, exists_shift_nsmul_primorial_eq_zero hξ⟩

/-- If at least one entry of a minimal rational-angle vanishing sum `ξ` is annihilated by
`primorial n`, then `primorial n • ξ i = 0` holds for every entry `i` without shift. -/
theorem IsMinimalRatAngleVanishingSum.nsmul_primorial_eq_zero_of_exists {n : ℕ}
    {ξ : Fin n → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} (hξ : IsMinimalRatAngleVanishingSum ξ)
    (hex : ∃ i₀ : Fin n, primorial n • ξ i₀ = 0) (i : Fin n) :
    primorial n • ξ i = 0 := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hmin : IsMinimalVanishingRootSum (fun i ↦ (AddCircle.RatModInt.toCircle (ξ i) : ℂ)) :=
    isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum.mp hξ
  exact AddCircle.RatModInt.nsmul_eq_zero_iff_toCircle_pow_eq_one.mpr
    (hmin.pow_primorial_eq_one_of_exists
      ⟨i₀, AddCircle.RatModInt.nsmul_eq_zero_iff_toCircle_pow_eq_one.mp hi₀⟩ i)

end rootsOfUnity

end RatModIntBridge

section Benchmarks

namespace rootsOfUnity

private lemma mk_rat_ne_zero_of_not_int {q : ℚ} (hq : ∀ z : ℤ, (z : ℚ) ≠ q) :
    (QuotientAddGroup.mk q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 := by
  intro h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨z, hz⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hz
  exact hq z hz

private lemma not_int_of_lt {q : ℚ} {a : ℤ} (h1 : (a : ℚ) < q) (h2 : q < ((a + 1 : ℤ) : ℚ))
    (z : ℤ) : (z : ℚ) ≠ q := by
  intro hz
  have hlt1 : a < z := by exact_mod_cast (hz ▸ h1)
  have hlt2 : z < a + 1 := by exact_mod_cast (hz ▸ h2)
  omega

private lemma coe_toCircle_half :
    (AddCircle.RatModInt.toCircle (QuotientAddGroup.mk (1 / 2 : ℚ)) : ℂ) = -1 := by
  set z : ℂ := (AddCircle.RatModInt.toCircle (QuotientAddGroup.mk (1 / 2 : ℚ)) : ℂ)
  have hz_sq : z ^ 2 = 1 := by
    apply AddCircle.RatModInt.nsmul_eq_zero_iff_toCircle_pow_eq_one.mp
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, by norm_num⟩
  have hz_ne_one : z ≠ 1 := by
    rw [ne_eq, AddCircle.RatModInt.coe_toCircle_eq_one_iff]
    exact mk_rat_ne_zero_of_not_int (not_int_of_lt (a := 0) (by norm_num) (by norm_num))
  exact (sq_eq_one_iff.mp hz_sq).resolve_left hz_ne_one

/-- Positive witness: the `3`-tuple `(0, 1/3, 2/3)` in `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` is a
minimal vanishing sum of rational angles. -/
theorem isMinimalRatAngleVanishingSum_fin_three :
    IsMinimalRatAngleVanishingSum
      (![QuotientAddGroup.mk (0 : ℚ),
         QuotientAddGroup.mk (1 / 3 : ℚ),
         QuotientAddGroup.mk (2 / 3 : ℚ)] :
        Fin 3 → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  let ξ₁ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk (1 / 3 : ℚ)
  set ω : ℂ := (AddCircle.RatModInt.toCircle ξ₁ : ℂ)
  have hω_pow : ω ^ 3 = 1 := by
    apply AddCircle.RatModInt.nsmul_eq_zero_iff_toCircle_pow_eq_one.mp
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, by norm_num⟩
  have hω_ne_one : ω ≠ 1 := by
    rw [ne_eq, AddCircle.RatModInt.coe_toCircle_eq_one_iff]
    exact mk_rat_ne_zero_of_not_int (not_int_of_lt (a := 0) (by norm_num) (by norm_num))
  have hω_prim : IsPrimitiveRoot ω 3 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hω_pow) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hω_ne_one
    · exact h3
  have hmin := hω_prim.isMinimalVanishingRootSum_pow_prime Nat.prime_three
  rw [isMinimalRatAngleVanishingSum_iff_isMinimalVanishingRootSum]
  convert hmin using 1
  funext i
  fin_cases i
  · simp [ω]
  · simp [ω, ξ₁]
  · change (AddCircle.RatModInt.toCircle (QuotientAddGroup.mk (2 / 3 : ℚ)) : ℂ) = ω ^ 2
    have h2 : (QuotientAddGroup.mk (2 / 3 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
        (2 : ℕ) • ξ₁ := by
      rw [← QuotientAddGroup.mk_nsmul]
      congr 1; norm_num
    rw [h2, AddCircle.RatModInt.toCircle_nsmul, Circle.coe_pow]

/-- Negative witness: the `4`-tuple `(0, 1/2, 1/4, 3/4)` in `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` is
a vanishing sum of rational angles, because `1 + (-1) + i + (-i) = 0`, but is **not** minimal since
the proper nonempty subsum on `{0, 1}` already vanishes. -/
theorem isRatAngleVanishingSum_fin_four_not_minimal :
    let ξ : Fin 4 → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
      ![QuotientAddGroup.mk (0 : ℚ),
        QuotientAddGroup.mk (1 / 2 : ℚ),
        QuotientAddGroup.mk (1 / 4 : ℚ),
        QuotientAddGroup.mk (3 / 4 : ℚ)]
    IsRatAngleVanishingSum ξ ∧ ¬ IsMinimalRatAngleVanishingSum ξ := by
  intro ξ
  have h0 : (AddCircle.RatModInt.toCircle (ξ 0) : ℂ) = 1 := by simp [ξ]
  have h1 : (AddCircle.RatModInt.toCircle (ξ 1) : ℂ) = -1 := coe_toCircle_half
  have h3 : (AddCircle.RatModInt.toCircle (ξ 3) : ℂ) =
      -(AddCircle.RatModInt.toCircle (ξ 2) : ℂ) := by
    have hadd : ξ 3 = ξ 2 + ξ 1 := by
      simp only [ξ, Matrix.cons_val]
      rw [← QuotientAddGroup.mk_add]
      congr 1; norm_num
    rw [hadd, AddCircle.RatModInt.toCircle_add, Circle.coe_mul, h1, mul_neg, mul_one]
  have hvan : IsRatAngleVanishingSum ξ := by
    rw [isRatAngleVanishingSum_iff, Fin.sum_univ_four, h0, h1, h3]
    ring
  refine ⟨hvan, fun hmin ↦ ?_⟩
  let s : Finset (Fin 4) := {0, 1}
  have hs_ne : s.Nonempty := ⟨0, by simp [s]⟩
  have hs_univ : s ≠ Finset.univ := fun heq ↦ by
    have hmem : (2 : Fin 4) ∈ s := heq ▸ Finset.mem_univ 2
    simp [s] at hmem
  have hs_sum : ∑ i ∈ s, (AddCircle.RatModInt.toCircle (ξ i) : ℂ) = 0 := by
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    rw [Finset.sum_pair h01, h0, h1, add_neg_cancel]
  exact hmin.2 s hs_ne hs_univ hs_sum

/-- Sharpness witness for the shift `ρ` in `exists_shift_nsmul_primorial_eq_zero`: the shifted
`3`-tuple `(1/4, 7/12, 11/12)` in `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` is a minimal vanishing sum,
yet `primorial 3 • (1/4) = 6 • (1/4) = 3/2 ≠ 0` in `ℚ/ℤ`, so the shift `ρ` cannot be omitted. -/
theorem exists_minimalRatAngleVanishingSum_not_nsmul_primorial_eq_zero :
    ∃ ξ : Fin 3 → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ),
      IsMinimalRatAngleVanishingSum ξ ∧ primorial 3 • ξ 0 ≠ 0 := by
  let ρ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk (1 / 4 : ℚ)
  let ξ₀ : Fin 3 → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
    ![QuotientAddGroup.mk (0 : ℚ),
      QuotientAddGroup.mk (1 / 3 : ℚ),
      QuotientAddGroup.mk (2 / 3 : ℚ)]
  refine ⟨fun i ↦ ξ₀ i + ρ, ?_, ?_⟩
  · exact (isMinimalRatAngleVanishingSum_add_right_iff ρ).mpr
      isMinimalRatAngleVanishingSum_fin_three
  · dsimp only
    have hprim3 : primorial 3 = 6 := by
      rw [primorial_eq_prod_primesLE]
      decide
    have hzero : ξ₀ 0 + ρ = QuotientAddGroup.mk (1 / 4 : ℚ) := by
      simp [ξ₀, ρ]
    rw [hprim3, hzero, ← QuotientAddGroup.mk_nsmul]
    have h6 : (6 : ℕ) • (1 / 4 : ℚ) = (3 / 2 : ℚ) := by norm_num
    rw [h6]
    exact mk_rat_ne_zero_of_not_int (not_int_of_lt (a := 1) (by norm_num) (by norm_num))

end rootsOfUnity

end Benchmarks

end
