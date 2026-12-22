module

public import TauCeti.Combinatorics.NoncrossingPartition.BoxedConvolution

import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Associative

/-!
# Scaling, Invertibility, Iterated Powers, and Fuss–Catalan Enumeration for Boxed Convolution

This module develops the algebraic and enumerative theory of scalar boxed convolution
`PowerSeries.boxedConvolution` on `R⟦X⟧` and connects iterated boxed powers of the zeta series to
Fuss–Catalan generating functions and Edelman's enumeration of multichains in `NC(s)`:

* **Scaling and weighted zeta series**: two-sided annihilation by `0`, equivariance of
  `PowerSeries.rescale r` (`f.boxedConvolution (1 + C r * X) = rescale r f`), and Kreweras /
  Catalan block-count identities for `PaperLib.PowerSeries.weightedZeta r`.
* **Boxed-convolution units and inverses**: `PaperLib.PowerSeries.IsBoxedUnit f` characterizes
  invertibility under `boxedConvolution` over any commutative ring via the triangular decomposition
  at `⊥ ∈ NC(n)` (`2 ≤ n`), yielding `PaperLib.PowerSeries.boxedInv` and evaluating
  `boxedInv (mk 1)` as the signed Catalan Möbius series.
* **Iterated boxed powers and Fuss–Catalan series**: `PaperLib.PowerSeries.boxedPow`,
  `PaperLib.Nat.fussCatalan`, `PaperLib.PowerSeries.fussCatalanSeries`, the Raney–Lagrange identity
  on `ℚ⟦X⟧`, exact divisibility
  `(k * n + 1) * PaperLib.Nat.fussCatalan k n = ((k + 1) * n).choose n`, and the universal
  functional equation `fussCatalanSeries k = 1 + X * (fussCatalanSeries k) ^ (k + 1)`.
* **Zeta boxed powers and Edelman's theorem**: formal substitution `F_k(X F_{k + 1}) = F_{k + 1}`
  over commutative rings, `boxedPow (mk 1) (k + 1) = fussCatalanSeries k` over commutative
  semirings, `PaperLib.NoncrossingPartition.multichainSuccEquiv`, and
  `Fintype.card (Fin k →o NoncrossingPartition s) = PaperLib.Nat.fussCatalan k #s`.

## Main declarations

* `PaperLib.PowerSeries.weightedZeta`, `PaperLib.PowerSeries.IsBoxedUnit`,
  `PaperLib.PowerSeries.boxedInv`, `PaperLib.PowerSeries.boxedPow`, `PaperLib.Nat.fussCatalan`,
  `PaperLib.PowerSeries.fussCatalanSeries`, `PaperLib.OrderHom.instFintype`,
  `PaperLib.NoncrossingPartition.multichainSuccEquiv`,
  `PaperLib.PowerSeries.exists_boxedConvolution_eq_one_add_X_iff`,
  `PaperLib.PowerSeries.boxedInv_mk_one`,
  `PaperLib.PowerSeries.mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow`,
  `PaperLib.Nat.mul_fussCatalan_eq_choose`,
  `PaperLib.PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow`,
  `PaperLib.PowerSeries.fussCatalanSeries_subst`, `PaperLib.PowerSeries.boxedPow_mk_one_succ`,
  `PaperLib.NoncrossingPartition.card_orderHom_fin_eq_fussCatalan`.

## References

* Christian Krattenthaler, Thomas W. Müller, *A method for determining the mod-$p^k$ behaviour
  of recursive sequences*, arXiv:1508.02580 (2015) (source licensed under CC BY 4.0).
-/

public section

open Finset PowerSeries TauCeti TauCeti.NoncrossingPartition

namespace PaperLib.PowerSeries
section Contraction
variable {R : Type*} [Semiring R]

private noncomputable def contractionFixedPoint (Φ : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n (Φ^[n + 1] 0)

private lemma coeff_iterate_eq_succ_of_congr {Φ : R⟦X⟧ → R⟦X⟧}
    (hΦ : ∀ g₁ g₂ n, (∀ m < n, coeff m g₁ = coeff m g₂) →
      ∀ m < n + 1, coeff m (Φ g₁) = coeff m (Φ g₂)) :
    ∀ k m, m < k → coeff m (Φ^[k] 0) = coeff m (Φ^[k + 1] 0)
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, hm => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hΦ _ _ k (coeff_iterate_eq_succ_of_congr hΦ k) m hm

private lemma coeff_iterate_add_of_congr {Φ : R⟦X⟧ → R⟦X⟧}
    (hΦ : ∀ g₁ g₂ n, (∀ m < n, coeff m g₁ = coeff m g₂) →
      ∀ m < n + 1, coeff m (Φ g₁) = coeff m (Φ g₂)) {k m : ℕ} (hm : m < k) :
    ∀ d, coeff m (Φ^[k + d] 0) = coeff m (Φ^[k] 0)
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, ← coeff_iterate_eq_succ_of_congr hΦ (k + d) m (by omega),
      coeff_iterate_add_of_congr hΦ hm d]

private lemma apply_contractionFixedPoint {Φ : R⟦X⟧ → R⟦X⟧}
    (hΦ : ∀ g₁ g₂ n, (∀ m < n, coeff m g₁ = coeff m g₂) →
      ∀ m < n + 1, coeff m (Φ g₁) = coeff m (Φ g₂)) :
    Φ (contractionFixedPoint Φ) = contractionFixedPoint Φ := by
  ext n
  have hagree : ∀ m < n, coeff m (contractionFixedPoint Φ) = coeff m (Φ^[n] 0) := fun m hm ↦ by
    rw [contractionFixedPoint, coeff_mk]
    have hd : n = (m + 1) + (n - (m + 1)) := by omega
    conv_rhs => rw [hd]
    exact (coeff_iterate_add_of_congr hΦ (Nat.lt_succ_self m) (n - (m + 1))).symm
  rw [hΦ _ _ n hagree n (Nat.lt_succ_self n), ← Function.iterate_succ_apply' Φ n 0,
    contractionFixedPoint, coeff_mk]

private lemma coeff_pow_congr_le {f g : R⟦X⟧} {n : ℕ} (h : ∀ m ≤ n, coeff m f = coeff m g) :
    ∀ p m, m ≤ n → coeff m (f ^ p) = coeff m (g ^ p)
  | 0, _, _ => rfl
  | p + 1, m, hm => by
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hij' := mem_antidiagonal.1 hij
    rw [coeff_pow_congr_le h p ij.1 (by omega), h ij.2 (by omega)]

end Contraction

/-! ### Annihilation, radial dilation, and weighted zeta series -/

section Scaling
variable {R : Type*} [CommSemiring R]

private lemma constantCoeff_rescale_eq (r : R) (f : R⟦X⟧) :
    constantCoeff (rescale r f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

/-- Zero is a right annihilator for boxed convolution on `R⟦X⟧`. -/
@[simp] theorem boxedConvolution_zero (f : R⟦X⟧) : f.boxedConvolution 0 = 0 := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [coeff_boxedConvolution hn, map_zero]
    have hne : (univ : Finset (Fin n)).Nonempty :=
      univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    refine sum_eq_zero fun π _ ↦ ?_
    obtain ⟨C, hC⟩ := (kreweras π).val.parts_nonempty hne.ne_empty
    rw [prod_eq_zero hC (by simp), mul_zero]

/-- Zero is a left annihilator for boxed convolution on `R⟦X⟧`. -/
@[simp] theorem zero_boxedConvolution (f : R⟦X⟧) : (0 : R⟦X⟧).boxedConvolution f = 0 := by
  rw [boxedConvolution_comm, boxedConvolution_zero]

/-- Radial dilation `PowerSeries.rescale r` in the left factor pulls out of boxed convolution. -/
theorem rescale_boxedConvolution_left (r : R) (f g : R⟦X⟧) :
    (rescale r f).boxedConvolution g = rescale r (f.boxedConvolution g) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp [constantCoeff_rescale_eq]
  · rw [coeff_boxedConvolution hn, coeff_rescale, coeff_boxedConvolution hn, mul_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    have hprod : ∏ B ∈ π.val.parts, coeff #B (rescale r f) =
        r ^ n * ∏ B ∈ π.val.parts, coeff #B f := by
      simp_rw [coeff_rescale]
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, π.val.sum_card_parts, card_univ, Fintype.card_fin]
    rw [hprod, mul_assoc]

/-- Radial dilation `PowerSeries.rescale r` in the right factor pulls out of boxed convolution. -/
theorem rescale_boxedConvolution_right (r : R) (f g : R⟦X⟧) :
    f.boxedConvolution (rescale r g) = rescale r (f.boxedConvolution g) := by
  rw [boxedConvolution_comm, rescale_boxedConvolution_left, boxedConvolution_comm]

/-- Boxed convolution on the right with `1 + C r * X` realizes radial dilation `rescale r`. -/
@[simp] theorem boxedConvolution_one_add_C_mul_X (r : R) (f : R⟦X⟧) :
    f.boxedConvolution (1 + C r * X) = rescale r f := by
  have hr : rescale r (1 + X : R⟦X⟧) = 1 + C r * X := by
    ext n; rcases eq_or_ne n 1 with rfl | hn1 <;> simp [coeff_rescale, coeff_one, coeff_X, *]
  rw [← hr, rescale_boxedConvolution_right, boxedConvolution_one_add_X]

/-- Boxed convolution on the left with `1 + C r * X` realizes radial dilation `rescale r`. -/
@[simp] theorem one_add_C_mul_X_boxedConvolution (r : R) (f : R⟦X⟧) :
    (1 + C r * X).boxedConvolution f = rescale r f := by
  rw [boxedConvolution_comm, boxedConvolution_one_add_C_mul_X]

/-- The boxed square of `mk 1` is the Catalan generating series `∑_{n ≥ 0} C_n X^n`. -/
theorem boxedConvolution_mk_one_self :
    (mk 1 : R⟦X⟧).boxedConvolution (mk 1) = mk fun n ↦ (catalan n : R) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [coeff_boxedConvolution hn, coeff_mk, Pi.one_apply, prod_const_one, mul_one,
      sum_const, card_univ, nsmul_eq_mul, card_fin_eq_catalan]

/-- The `r`-weighted zeta series `1 + ∑_{n ≥ 1} r X^n ∈ R⟦X⟧`. -/
def weightedZeta (r : R) : R⟦X⟧ := mk fun n ↦ if n = 0 then 1 else r

/-- Definitional power-series formula for `weightedZeta r`. -/
theorem weightedZeta_def (r : R) : weightedZeta r = mk fun n ↦ if n = 0 then 1 else r := (rfl)

/-- The constant coefficient of `weightedZeta r` is `1`. -/
@[simp, grind =]
theorem constantCoeff_weightedZeta (r : R) : constantCoeff (weightedZeta r) = 1 := (rfl)

/-- Coefficient formula for `weightedZeta r` at arbitrary degree `n`. -/
theorem coeff_weightedZeta (r : R) (n : ℕ) :
    coeff n (weightedZeta r) = if n = 0 then 1 else r := by rw [weightedZeta_def, coeff_mk]

/-- Every positive-degree coefficient of `weightedZeta r` equals `r`. -/
theorem coeff_weightedZeta_of_ne_zero (r : R) {n : ℕ} (hn : n ≠ 0) :
    coeff n (weightedZeta r) = r := by rw [coeff_weightedZeta, ite_eq_right hn]

/-- Every successor-degree coefficient of `weightedZeta r` equals `r`. -/
@[simp, grind =]
theorem coeff_succ_weightedZeta (r : R) (n : ℕ) : coeff (n + 1) (weightedZeta r) = r :=
  coeff_weightedZeta_of_ne_zero r (Nat.succ_ne_zero n)

/-- The `0`-weighted zeta series equals `1`. -/
@[simp]
theorem weightedZeta_zero : weightedZeta (0 : R) = 1 := by ext n; rw [coeff_weightedZeta, coeff_one]

/-- The `1`-weighted zeta series equals the zeta series `mk 1`. -/
@[simp]
theorem weightedZeta_one : weightedZeta (1 : R) = mk 1 := by ext n; simp [coeff_weightedZeta]

/-- Ring homomorphisms commute with `weightedZeta`. -/
@[simp] theorem map_weightedZeta {S : Type*} [CommSemiring S] (φ : R →+* S) (r : R) :
    map φ (weightedZeta r) = weightedZeta (φ r) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · rw [coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_weightedZeta, constantCoeff_weightedZeta, map_one]
  · simp [coeff_weightedZeta_of_ne_zero _ hn]

/-- For `n ≠ 0`, `[X^n]((weightedZeta r).boxedConvolution (weightedZeta s))` equals `∑_{π ∈ NC(n)}
r^{|π|} s^{|K(π)|}`. -/
theorem coeff_boxedConvolution_weightedZeta {n : ℕ} (hn : n ≠ 0) (r s : R) :
    coeff n ((weightedZeta r).boxedConvolution (weightedZeta s)) =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        r ^ #π.val.parts * s ^ #(kreweras π).val.parts := by
  rw [coeff_boxedConvolution hn]
  refine sum_congr rfl fun π _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [prod_congr rfl fun B hB ↦ coeff_weightedZeta_of_ne_zero r
      (π.val.nonempty_of_mem_parts hB).card_pos.ne', prod_const]
  · rw [prod_congr rfl fun C hC ↦ coeff_weightedZeta_of_ne_zero s
      ((kreweras π).val.nonempty_of_mem_parts hC).card_pos.ne', prod_const]

/-- For `n ≠ 0`, `[X^n]((weightedZeta r).boxedConvolution (weightedZeta r)) = C_n r^{n + 1}`. -/
theorem coeff_boxedConvolution_weightedZeta_self {n : ℕ} (hn : n ≠ 0) (r : R) :
    coeff n ((weightedZeta r).boxedConvolution (weightedZeta r)) =
      (catalan n : R) * r ^ (n + 1) := by
  have hne : (univ : Finset (Fin n)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [coeff_boxedConvolution_weightedZeta hn]
  have hterm (π : NoncrossingPartition (univ : Finset (Fin n))) :
      r ^ #π.val.parts * r ^ #(kreweras π).val.parts = r ^ (n + 1) := by
    rw [← pow_add, π.card_parts_add_card_parts_kreweras hne, card_univ, Fintype.card_fin]
  simp only [hterm, sum_const, card_univ, card_fin_eq_catalan, nsmul_eq_mul]

end Scaling

/-! ### Boxed-convolution units and triangular decomposition -/

/-- Every block of `kreweras π` for `π ≠ ⊥` in `NC(n)` has cardinality strictly less than `n`. -/
theorem card_mem_parts_kreweras_lt_of_ne_bot {n : ℕ}
    {π : NoncrossingPartition (univ : Finset (Fin n))} (hπ : π ≠ ⊥)
    {C : Finset (Fin n)} (hC : C ∈ (kreweras π).val.parts) : #C < n := by
  by_contra! hle
  have hCu : C = univ := eq_of_subset_of_card_le ((kreweras π).val.le hC) (by simpa using hle)
  have htop : kreweras π = ⊤ := Subtype.ext (Finpartition.eq_top_of_mem_parts (hCu ▸ hC))
  rw [← kreweras_bot, kreweras_inj] at htop; exact hπ htop

section UnitsSemiring
variable {R : Type*} [CommSemiring R]

/-- A power series `f ∈ R⟦X⟧` is a *boxed-convolution unit* if `constantCoeff f` and `coeff 1 f`
are both units in `R`. -/
def IsBoxedUnit (f : R⟦X⟧) : Prop := IsUnit (constantCoeff f) ∧ IsUnit (coeff 1 f)

/-- Definitional equation for `PaperLib.PowerSeries.IsBoxedUnit`. -/
theorem isBoxedUnit_def (f : R⟦X⟧) :
    IsBoxedUnit f = (IsUnit (constantCoeff f) ∧ IsUnit (coeff 1 f)) := (rfl)

/-- Characterization of `IsBoxedUnit f` via invertibility of `constantCoeff f` and `coeff 1 f`. -/
@[simp, grind =] theorem isBoxedUnit_iff {f : R⟦X⟧} :
    IsBoxedUnit f ↔ IsUnit (constantCoeff f) ∧ IsUnit (coeff 1 f) := Iff.rfl

/-- The constant coefficient of a boxed-convolution unit is invertible in `R`. -/
theorem IsBoxedUnit.isUnit_constantCoeff {f : R⟦X⟧} (hf : IsBoxedUnit f) :
    IsUnit (constantCoeff f) := hf.1

/-- The linear coefficient of a boxed-convolution unit is invertible in `R`. -/
theorem IsBoxedUnit.isUnit_coeff_one {f : R⟦X⟧} (hf : IsBoxedUnit f) : IsUnit (coeff 1 f) := hf.2

/-- `1 + X` is a boxed-convolution unit over every commutative semiring. -/
theorem isBoxedUnit_one_add_X : IsBoxedUnit (1 + X : R⟦X⟧) := by simp [coeff_one]

/-- The zeta series `mk 1` is a boxed-convolution unit over every commutative semiring. -/
theorem isBoxedUnit_mk_one : IsBoxedUnit (mk 1 : R⟦X⟧) := by simp

/-- Boxed-convolution units are closed under `boxedConvolution`. -/
theorem IsBoxedUnit.boxedConvolution {f g : R⟦X⟧} (hf : IsBoxedUnit f) (hg : IsBoxedUnit g) :
    IsBoxedUnit (f.boxedConvolution g) :=
  ⟨by rw [constantCoeff_boxedConvolution]; exact hf.1.mul hg.1,
    by rw [coeff_one_boxedConvolution]; exact hf.2.mul hg.2⟩

/-- Ring homomorphisms push boxed-convolution units forward. -/
theorem IsBoxedUnit.map {S : Type*} [CommSemiring S] (φ : R →+* S) {f : R⟦X⟧}
    (hf : IsBoxedUnit f) : IsBoxedUnit (map φ f) :=
  ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
      exact hf.1.map φ,
    by rw [coeff_map]; exact hf.2.map φ⟩

/-- Radial dilation by a unit `r ∈ Rˣ` preserves boxed-convolution units. -/
theorem IsBoxedUnit.rescale {r : R} (hr : IsUnit r) {f : R⟦X⟧} (hf : IsBoxedUnit f) :
    IsBoxedUnit (rescale r f) :=
  ⟨by rw [constantCoeff_rescale_eq]; exact hf.1,
    by rw [coeff_rescale, pow_one]; exact hr.mul hf.2⟩

/-- **Triangular decomposition of boxed convolution**: for `2 ≤ n`, isolating `⊥ ∈ NC(n)`
separates `(coeff 1 f) ^ n * coeff n g` from a sum whose Kreweras blocks all have size `< n`. -/
theorem coeff_boxedConvolution_eq_add_sum_erase_bot {n : ℕ} (hn : 2 ≤ n) (f g : R⟦X⟧) :
    coeff n (f.boxedConvolution g) =
      coeff 1 f ^ n * coeff n g +
        ∑ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin n)))).erase ⊥,
          (∏ B ∈ π.val.parts, coeff #B f) * ∏ C ∈ (kreweras π).val.parts, coeff #C g := by
  have hn0 : n ≠ 0 := by omega
  have hne : (univ : Finset (Fin n)) ≠ ∅ := (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩).ne_empty
  rw [coeff_boxedConvolution hn0, ← add_sum_erase _ _ (mem_univ (⊥ : NoncrossingPartition _))]
  congr 1
  have hbot : ∏ B ∈ (⊥ : NoncrossingPartition (univ : Finset (Fin n))).val.parts, coeff #B f =
      coeff 1 f ^ n := by
    have hcard : ∀ B ∈ (⊥ : Finpartition (univ : Finset (Fin n))).parts, #B = 1 := fun B hB ↦ by
      obtain ⟨i, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB; exact card_singleton i
    rw [coe_bot, prod_congr rfl fun B hB ↦ by rw [hcard B hB], prod_const,
      Finpartition.card_bot, card_univ, Fintype.card_fin]
  have htop : ∏ C ∈ (kreweras (⊥ : NoncrossingPartition (univ : Finset (Fin n)))).val.parts,
      coeff #C g = coeff n g := by
    rw [kreweras_bot, coe_top, Finpartition.parts_top hne, prod_singleton, card_univ,
      Fintype.card_fin]
  rw [hbot, htop]

private lemma eq_of_boxedConvolution_eq_one_add_X {f g h : R⟦X⟧}
    (hg : f.boxedConvolution g = 1 + X) (hh : f.boxedConvolution h = 1 + X) : g = h := by
  rw [← boxedConvolution_one_add_X g, ← hh, ← boxedConvolution_assoc, boxedConvolution_comm g f,
    hg, one_add_X_boxedConvolution]

end UnitsSemiring

/-- Over `ℤ`, `1 + 2 X` fails to be a boxed-convolution unit because `2 ∉ ℤˣ`. -/
theorem not_isBoxedUnit_one_add_C_two_mul_X : ¬ IsBoxedUnit (1 + C 2 * X : ℤ⟦X⟧) := by
  rw [isBoxedUnit_iff]; rintro ⟨-, h1⟩
  have hcoeff : coeff 1 (1 + C 2 * X : ℤ⟦X⟧) = 2 := by simp [coeff_one, coeff_X]
  rw [hcoeff, Int.isUnit_iff] at h1; omega

/-- Non-vacuity witness: `ℤ⟦X⟧` contains a boxed-convolution unit (`1 + X`). -/
theorem exists_isBoxedUnit_int : ∃ f : ℤ⟦X⟧, IsBoxedUnit f := ⟨1 + X, isBoxedUnit_one_add_X⟩

/-- Non-tautology witness: `ℤ⟦X⟧` contains a series that is not a boxed-convolution unit. -/
theorem exists_not_isBoxedUnit_int : ∃ f : ℤ⟦X⟧, ¬ IsBoxedUnit f :=
  ⟨1 + C 2 * X, not_isBoxedUnit_one_add_C_two_mul_X⟩

/-! ### Characterization and group structure of boxed-convolution inverses -/

section BoxedInv
variable {R : Type*} [CommRing R]

private noncomputable def boxedInvStep (f : R⟦X⟧) (u₀ u₁ : R) (g : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ if n = 0 then u₀ else if n = 1 then u₁ else
    -u₁ ^ n * ∑ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin n)))).erase ⊥,
      (∏ B ∈ π.val.parts, coeff #B f) * ∏ C ∈ (kreweras π).val.parts, coeff #C g

private lemma coeff_boxedInvStep_congr (f : R⟦X⟧) (u₀ u₁ : R) :
    ∀ g₁ g₂ n, (∀ m < n, coeff m g₁ = coeff m g₂) →
      ∀ m < n + 1, coeff m (boxedInvStep f u₀ u₁ g₁) = coeff m (boxedInvStep f u₀ u₁ g₂) := by
  intro g₁ g₂ n h m hm; simp only [boxedInvStep, coeff_mk]; split_ifs <;> try rfl
  refine congrArg _ (sum_congr rfl fun π hπ ↦ congrArg _ (prod_congr rfl fun C hC ↦ ?_))
  exact h #C ((card_mem_parts_kreweras_lt_of_ne_bot (mem_erase.1 hπ).1 hC).trans_le (by omega))

private noncomputable def boxedInvOfUnits (f : R⟦X⟧) (u₀ u₁ : Rˣ) : R⟦X⟧ :=
  contractionFixedPoint (boxedInvStep f ↑u₀⁻¹ ↑u₁⁻¹)

private lemma boxedConvolution_boxedInvOfUnits {f : R⟦X⟧} {u₀ u₁ : Rˣ}
    (hu₀ : constantCoeff f = u₀) (hu₁ : coeff 1 f = u₁) :
    f.boxedConvolution (boxedInvOfUnits f u₀ u₁) = 1 + X := by
  have hfp : boxedInvStep f ↑u₀⁻¹ ↑u₁⁻¹ (boxedInvOfUnits f u₀ u₁) = boxedInvOfUnits f u₀ u₁ :=
    apply_contractionFixedPoint (coeff_boxedInvStep_congr f ↑u₀⁻¹ ↑u₁⁻¹)
  ext n; rcases n with _ | _ | m
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_boxedConvolution, ← hfp, hu₀]
    simp [boxedInvStep]
  · rw [coeff_one_boxedConvolution, ← hfp, hu₁]; simp [boxedInvStep, coeff_one]
  · rw [coeff_boxedConvolution_eq_add_sum_erase_bot (by omega)]
    have hgn : coeff (m + 2) (boxedInvOfUnits f u₀ u₁) =
        -(↑u₁⁻¹ : R) ^ (m + 2) *
          ∑ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin (m + 2))))).erase ⊥,
            (∏ B ∈ π.val.parts, coeff #B f) *
              ∏ C ∈ (kreweras π).val.parts, coeff #C (boxedInvOfUnits f u₀ u₁) := by
      conv_lhs => rw [← hfp]
      simp [boxedInvStep]
    have hmul : coeff 1 f ^ (m + 2) * -(↑u₁⁻¹ : R) ^ (m + 2) = -1 := by
      rw [hu₁, mul_neg, ← mul_pow, Units.mul_inv, one_pow]
    rw [hgn, ← mul_assoc, hmul, neg_one_mul, neg_add_cancel]; simp [coeff_one, coeff_X]

/-- **Characterization of boxed-convolution invertibility**: over a commutative ring `R`, `f ∈
R⟦X⟧` admits `g` with `f.boxedConvolution g = 1 + X` if and only if `f` is a boxed-convolution
unit. -/
theorem exists_boxedConvolution_eq_one_add_X_iff {f : R⟦X⟧} :
    (∃ g : R⟦X⟧, f.boxedConvolution g = 1 + X) ↔ IsBoxedUnit f := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hf ↦ ⟨boxedInvOfUnits f hf.1.unit hf.2.unit,
    boxedConvolution_boxedInvOfUnits hf.1.unit_spec.symm hf.2.unit_spec.symm⟩⟩
  have h0 : constantCoeff f * constantCoeff g = 1 := by simpa using congrArg constantCoeff hg
  have h1 : coeff 1 f * coeff 1 g = 1 := by simpa [coeff_one] using congrArg (coeff 1) hg
  exact ⟨IsUnit.of_mul_eq_one _ h0, IsUnit.of_mul_eq_one _ h1⟩

/-- Every boxed-convolution unit `f ∈ R⟦X⟧` over a commutative ring admits a unique inverse `g`
satisfying `f.boxedConvolution g = 1 + X`. -/
theorem existsUnique_boxedConvolution_eq_one_add_X {f : R⟦X⟧} (hf : IsBoxedUnit f) :
    ∃! g : R⟦X⟧, f.boxedConvolution g = 1 + X := by
  obtain ⟨g, hg⟩ := exists_boxedConvolution_eq_one_add_X_iff.2 hf
  exact ⟨g, hg, fun h hh ↦ eq_of_boxedConvolution_eq_one_add_X hh hg⟩

/-- The boxed-convolution inverse `f^{\boxtimes -1}` of `f ∈ R⟦X⟧`, returning the unique solution
of `f.boxedConvolution g = 1 + X` when `IsBoxedUnit f` holds and `0` otherwise. -/
noncomputable def boxedInv (f : R⟦X⟧) : R⟦X⟧ := by
  classical
  exact if hf : IsBoxedUnit f then (exists_boxedConvolution_eq_one_add_X_iff.2 hf).choose else 0

/-- When `f` is not a boxed-convolution unit, `boxedInv f` defaults to `0`. -/
theorem boxedInv_of_not_isBoxedUnit {f : R⟦X⟧} (hf : ¬ IsBoxedUnit f) : boxedInv f = 0 := by
  classical rw [boxedInv, dite_eq_right hf]

/-- Right inverse law for `boxedInv`: `f.boxedConvolution (boxedInv f) = 1 + X` for boxed units. -/
theorem boxedConvolution_boxedInv {f : R⟦X⟧} (hf : IsBoxedUnit f) :
    f.boxedConvolution (boxedInv f) = 1 + X := by
  classical rw [boxedInv, dite_eq_left hf]
  exact (exists_boxedConvolution_eq_one_add_X_iff.2 hf).choose_spec

/-- Left inverse law for `boxedInv`: `(boxedInv f).boxedConvolution f = 1 + X` for boxed units. -/
theorem boxedInv_boxedConvolution {f : R⟦X⟧} (hf : IsBoxedUnit f) :
    (boxedInv f).boxedConvolution f = 1 + X := by
  rw [boxedConvolution_comm, boxedConvolution_boxedInv hf]

/-- Any `g` satisfying `f.boxedConvolution g = 1 + X` equals `boxedInv f`. -/
theorem eq_boxedInv_of_boxedConvolution_eq_one_add_X {f g : R⟦X⟧}
    (h : f.boxedConvolution g = 1 + X) : g = boxedInv f :=
  eq_of_boxedConvolution_eq_one_add_X h
    (boxedConvolution_boxedInv (exists_boxedConvolution_eq_one_add_X_iff.1 ⟨g, h⟩))

/-- The constant coefficient of `boxedInv f` is `(constantCoeff f)⁻¹`. -/
theorem constantCoeff_boxedInv {f : R⟦X⟧} (hf : IsBoxedUnit f) :
    constantCoeff (boxedInv f) = ↑hf.isUnit_constantCoeff.unit⁻¹ := by
  have h0 : constantCoeff f * constantCoeff (boxedInv f) = 1 := by
    simpa using congrArg constantCoeff (boxedConvolution_boxedInv hf)
  exact hf.isUnit_constantCoeff.mul_left_cancel
    (h0.trans hf.isUnit_constantCoeff.mul_val_inv.symm)

/-- The linear coefficient of `boxedInv f` is `(coeff 1 f)⁻¹`. -/
theorem coeff_one_boxedInv {f : R⟦X⟧} (hf : IsBoxedUnit f) :
    coeff 1 (boxedInv f) = ↑hf.isUnit_coeff_one.unit⁻¹ := by
  have h1 : coeff 1 f * coeff 1 (boxedInv f) = 1 := by
    simpa [coeff_one] using congrArg (coeff 1) (boxedConvolution_boxedInv hf)
  exact hf.isUnit_coeff_one.mul_left_cancel (h1.trans hf.isUnit_coeff_one.mul_val_inv.symm)

/-- Explicit recursive formula for the degree-`n` coefficient (`2 ≤ n`) of `boxedInv f`. -/
theorem coeff_boxedInv_of_two_le {f : R⟦X⟧} (hf : IsBoxedUnit f) {n : ℕ} (hn : 2 ≤ n) :
    coeff n (boxedInv f) =
      -(↑hf.isUnit_coeff_one.unit⁻¹ : R) ^ n *
        ∑ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin n)))).erase ⊥,
          (∏ B ∈ π.val.parts, coeff #B f) *
            ∏ C ∈ (kreweras π).val.parts, coeff #C (boxedInv f) := by
  have h := congrArg (coeff n) (boxedConvolution_boxedInv hf)
  have hrhs : coeff n (1 + X : R⟦X⟧) = 0 := by
    simp [coeff_one, coeff_X, show n ≠ 0 by omega, show n ≠ 1 by omega]
  rw [coeff_boxedConvolution_eq_add_sum_erase_bot hn, hrhs] at h
  have hsum := eq_neg_of_add_eq_zero_left h
  calc
    coeff n (boxedInv f) =
        (↑hf.isUnit_coeff_one.unit⁻¹ : R) ^ n * (coeff 1 f ^ n * coeff n (boxedInv f)) := by
      rw [← mul_assoc, ← mul_pow, hf.isUnit_coeff_one.val_inv_mul, one_pow, one_mul]
    _ = -(↑hf.isUnit_coeff_one.unit⁻¹ : R) ^ n *
          ∑ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin n)))).erase ⊥,
            (∏ B ∈ π.val.parts, coeff #B f) *
              ∏ C ∈ (kreweras π).val.parts, coeff #C (boxedInv f) := by
      rw [hsum, mul_neg, neg_mul]

/-- The boxed-convolution inverse of a boxed-convolution unit is itself a boxed-convolution unit. -/
theorem isBoxedUnit_boxedInv {f : R⟦X⟧} (hf : IsBoxedUnit f) : IsBoxedUnit (boxedInv f) :=
  exists_boxedConvolution_eq_one_add_X_iff.1 ⟨f, boxedInv_boxedConvolution hf⟩

/-- Boxed-convolution inversion is an involution on boxed-convolution units. -/
theorem boxedInv_boxedInv {f : R⟦X⟧} (hf : IsBoxedUnit f) : boxedInv (boxedInv f) = f :=
  (eq_boxedInv_of_boxedConvolution_eq_one_add_X (boxedInv_boxedConvolution hf)).symm

/-- The boxed-convolution inverse of `1 + X` is `1 + X`. -/
@[simp] theorem boxedInv_one_add_X : boxedInv (1 + X : R⟦X⟧) = 1 + X :=
  (eq_boxedInv_of_boxedConvolution_eq_one_add_X (boxedConvolution_one_add_X (1 + X))).symm

/-- Boxed-convolution inversion distributes across `boxedConvolution` of boxed-convolution units:
`(f boxtimes g)^{\boxtimes -1} = g^{\boxtimes -1} boxtimes f^{\boxtimes -1}`. -/
theorem boxedInv_boxedConvolution_distrib {f g : R⟦X⟧} (hf : IsBoxedUnit f) (hg : IsBoxedUnit g) :
    boxedInv (f.boxedConvolution g) = (boxedInv g).boxedConvolution (boxedInv f) := by
  symm; refine eq_boxedInv_of_boxedConvolution_eq_one_add_X ?_
  rw [boxedConvolution_assoc, ← boxedConvolution_assoc g, boxedConvolution_boxedInv hg,
    one_add_X_boxedConvolution, boxedConvolution_boxedInv hf]

/-- **Boxed inverse of the zeta series**: `boxedInv (mk 1)` is the signed Catalan Möbius series
`∑_{n ≥ 0} (-1)^{n - 1} C_{n - 1} X^n`. -/
theorem boxedInv_mk_one :
    boxedInv (mk 1 : R⟦X⟧) = mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R) :=
  (eq_boxedInv_of_boxedConvolution_eq_one_add_X boxedConvolution_mk_one_mobius).symm

end BoxedInv

/-! ### Iterated boxed powers -/

section BoxedPow
variable {R : Type*} [CommSemiring R]

/-- The `k`-th iterated boxed-convolution power `f^{\boxtimes k}` of `f ∈ R⟦X⟧`, defined by
`f^{\boxtimes 0} = 1 + X` and `f^{\boxtimes (k + 1)} = f^{\boxtimes k} boxtimes f`. -/
noncomputable def boxedPow (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1 + X
  | k + 1 => (boxedPow f k).boxedConvolution f

/-- The `0`-th boxed-convolution power of any series is the identity `1 + X`. -/
@[simp, grind =] theorem boxedPow_zero (f : R⟦X⟧) : boxedPow f 0 = 1 + X := (rfl)

/-- Recursive step for `boxedPow`: `boxedPow f (k + 1) = (boxedPow f k).boxedConvolution f`. -/
theorem boxedPow_succ (f : R⟦X⟧) (k : ℕ) :
    boxedPow f (k + 1) = (boxedPow f k).boxedConvolution f := (rfl)

/-- Left-factor recursive step: `boxedPow f (k + 1) = f.boxedConvolution (boxedPow f k)`. -/
theorem boxedPow_succ' (f : R⟦X⟧) (k : ℕ) :
    boxedPow f (k + 1) = f.boxedConvolution (boxedPow f k) := by
  rw [boxedPow_succ, boxedConvolution_comm]

/-- The first boxed-convolution power of `f` is `f`. -/
@[simp] theorem boxedPow_one (f : R⟦X⟧) : boxedPow f 1 = f := by
  rw [boxedPow_succ, boxedPow_zero, one_add_X_boxedConvolution]

/-- Every iterated boxed-convolution power of `1 + X` is `1 + X`. -/
@[simp] theorem one_add_X_boxedPow (k : ℕ) : boxedPow (1 + X : R⟦X⟧) k = 1 + X := by
  induction k <;> simp [boxedPow_succ, *]

/-- Addition of exponents in `boxedPow` corresponds to `boxedConvolution`. -/
theorem boxedPow_add (f : R⟦X⟧) (j k : ℕ) :
    boxedPow f (j + k) = (boxedPow f j).boxedConvolution (boxedPow f k) := by
  induction k <;> simp [← add_assoc, boxedPow_succ, boxedConvolution_assoc, *]

/-- Multiplication of exponents in `boxedPow` corresponds to iterated `boxedPow`. -/
theorem boxedPow_mul (f : R⟦X⟧) (j k : ℕ) : boxedPow f (j * k) = boxedPow (boxedPow f j) k := by
  induction k <;> simp [Nat.mul_succ, boxedPow_add, boxedPow_succ, *]

/-- The constant coefficient of `boxedPow f k` is `constantCoeff f ^ k`. -/
@[simp, grind =] theorem constantCoeff_boxedPow (f : R⟦X⟧) (k : ℕ) :
    constantCoeff (boxedPow f k) = constantCoeff f ^ k := by
  induction k <;> simp [boxedPow_succ, pow_succ, *]

/-- The linear coefficient of `boxedPow f k` is `coeff 1 f ^ k`. -/
@[simp, grind =]
theorem coeff_one_boxedPow (f : R⟦X⟧) (k : ℕ) : coeff 1 (boxedPow f k) = coeff 1 f ^ k := by
  induction k <;> simp [coeff_one, boxedPow_succ, pow_succ, *]

/-- Ring homomorphisms commute with `boxedPow`. -/
@[simp] theorem map_boxedPow {S : Type*} [CommSemiring S] (φ : R →+* S) (f : R⟦X⟧) (k : ℕ) :
    map φ (boxedPow f k) = boxedPow (map φ f) k := by induction k <;> simp [boxedPow_succ, *]

/-- Iterated boxed powers of a radially rescaled series satisfy `(rescale r f)^{\boxtimes k} =
rescale (r ^ k) (f^{\boxtimes k})`. -/
theorem rescale_boxedPow (r : R) (f : R⟦X⟧) (k : ℕ) :
    boxedPow (rescale r f) k = rescale (r ^ k) (boxedPow f k) := by
  induction k <;> simp [boxedPow_succ, rescale_boxedConvolution_right,
    rescale_boxedConvolution_left, rescale_rescale, ← pow_succ, *]

/-- Boxed-convolution units are closed under `boxedPow`. -/
theorem IsBoxedUnit.boxedPow {f : R⟦X⟧} (hf : IsBoxedUnit f) (k : ℕ) :
    IsBoxedUnit (boxedPow f k) := by
  induction k with
  | zero => exact isBoxedUnit_one_add_X | succ k ih => exact ih.boxedConvolution hf

end BoxedPow

section BoxedPowRing
variable {R : Type*} [CommRing R]

/-- Boxed inversion commutes with `boxedPow` on boxed-convolution units. -/
theorem boxedInv_boxedPow {f : R⟦X⟧} (hf : IsBoxedUnit f) (k : ℕ) :
    boxedInv (boxedPow f k) = boxedPow (boxedInv f) k := by
  induction k with
  | zero => simp | succ k ih =>
    rw [boxedPow_succ, boxedInv_boxedConvolution_distrib (hf.boxedPow k) hf, ih, boxedPow_succ']

end BoxedPowRing
end PaperLib.PowerSeries

/-! ### Fuss–Catalan numbers, Raney–Lagrange identity, and functional equation -/

namespace PaperLib.Nat

/-- The *Fuss–Catalan number* `C_n^{(k)} = \frac{1}{k n + 1} \binom{(k + 1) n}{n}` of parameter
`k` and index `n`. Here `k * n + 1 ≥ 1` for all `k, n ∈ ℕ`, and
`PaperLib.Nat.mul_fussCatalan_eq_choose` proves that `k * n + 1` divides `((k + 1) * n).choose n`
exactly. -/
def fussCatalan (k n : ℕ) : ℕ := ((k + 1) * n).choose n / (k * n + 1)

/-- Definitional formula for `PaperLib.Nat.fussCatalan k n`. -/
theorem fussCatalan_def (k n : ℕ) :
    fussCatalan k n = ((k + 1) * n).choose n / (k * n + 1) := (rfl)

/-- Every parameter-`0` Fuss–Catalan number `PaperLib.Nat.fussCatalan 0 n` equals `1`. -/
@[simp, grind =]
theorem fussCatalan_zero_left (n : ℕ) : fussCatalan 0 n = 1 := by simp [fussCatalan_def]

/-- Parameter-`1` Fuss–Catalan numbers coincide with the Catalan numbers. -/
@[simp, grind =] theorem fussCatalan_one_left (n : ℕ) : fussCatalan 1 n = catalan n := by
  rw [fussCatalan_def, show (1 + 1) * n = 2 * n by ring, one_mul, catalan_eq_centralBinom_div,
    _root_.Nat.centralBinom]

/-- The `0`-th Fuss–Catalan number `PaperLib.Nat.fussCatalan k 0` equals `1`. -/
@[simp, grind =]
theorem fussCatalan_zero_right (k : ℕ) : fussCatalan k 0 = 1 := by simp [fussCatalan_def]

/-- The first Fuss–Catalan number `PaperLib.Nat.fussCatalan k 1` equals `1`. -/
@[simp, grind =] theorem fussCatalan_one_right (k : ℕ) : fussCatalan k 1 = 1 := by
  rw [fussCatalan_def, mul_one, mul_one, _root_.Nat.choose_one_right,
    _root_.Nat.div_self (_root_.Nat.succ_pos k)]

end PaperLib.Nat

namespace PaperLib.PowerSeries
section FussCatalanSeries
variable {R : Type*} [CommSemiring R]

/-- The *Fuss–Catalan generating series* `F_k(X) = ∑_{n ≥ 0} C_n^{(k)} X^n ∈ R⟦X⟧`. -/
def fussCatalanSeries (k : ℕ) : R⟦X⟧ := mk fun n ↦ (PaperLib.Nat.fussCatalan k n : R)

/-- Definitional power-series formula for `fussCatalanSeries k`. -/
theorem fussCatalanSeries_def (k : ℕ) :
    (fussCatalanSeries k : R⟦X⟧) = mk fun n ↦ (PaperLib.Nat.fussCatalan k n : R) := (rfl)

/-- The `n`-th coefficient of `fussCatalanSeries k` is `PaperLib.Nat.fussCatalan k n`. -/
@[simp, grind =] theorem coeff_fussCatalanSeries (k n : ℕ) :
    coeff n (fussCatalanSeries k : R⟦X⟧) = (PaperLib.Nat.fussCatalan k n : R) := by
  rw [fussCatalanSeries_def, coeff_mk]

/-- The constant coefficient of `fussCatalanSeries k` is `1`. -/
@[simp, grind =] theorem constantCoeff_fussCatalanSeries (k : ℕ) :
    constantCoeff (fussCatalanSeries k : R⟦X⟧) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fussCatalanSeries,
    PaperLib.Nat.fussCatalan_zero_right, _root_.Nat.cast_one]

/-- The parameter-`0` Fuss–Catalan series equals the zeta series `mk 1`. -/
@[simp] theorem fussCatalanSeries_zero : (fussCatalanSeries 0 : R⟦X⟧) = mk 1 := by ext n; simp

/-- The parameter-`1` Fuss–Catalan series is the Catalan generating series. -/
theorem fussCatalanSeries_one :
    (fussCatalanSeries 1 : R⟦X⟧) = mk fun n ↦ (catalan n : R) := by ext n; simp

/-- Ring homomorphisms preserve `fussCatalanSeries k`. -/
@[simp] theorem map_fussCatalanSeries {S : Type*} [CommSemiring S] (φ : R →+* S) (k : ℕ) :
    map φ (fussCatalanSeries k) = fussCatalanSeries k := by ext n; simp

end FussCatalanSeries

/-- **Raney–Lagrange coefficient identity** for `F = 1 + X * F ^ p`: for every `p ≥ 1`, every `F ∈
ℚ⟦X⟧` satisfying `F = 1 + X * F ^ p`, and all `n, r ∈ ℕ`, one has `(p * n + r) * [X^n](F^r) = r *
\binom{p * n + r}{n}`. -/
theorem mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow {p : ℕ} (hp : 1 ≤ p)
    {F : ℚ⟦X⟧} (hF : F = 1 + X * F ^ p) (n r : ℕ) :
    ((p * n + r : ℕ) : ℚ) * coeff n (F ^ r) = (r : ℚ) * ((p * n + r).choose n : ℚ) := by
  have hpow (m : ℕ) : F ^ (m + 1) = F ^ m + X * F ^ (m + p) := by
    calc
      F ^ (m + 1) = F ^ m * (1 + X * F ^ p) := by rw [pow_succ, ← hF]
      _ = F ^ m + X * F ^ (m + p) := by rw [pow_add]; ring
  have hconst : constantCoeff F = 1 := by simpa using congrArg constantCoeff hF
  induction n generalizing r with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, hconst]
  | succ n ihn =>
    induction r with
    | zero => simp
    | succ r ihr =>
      set N : ℕ := p * (n + 1) + r with hN_def
      have hN_ne : (N : ℚ) ≠ 0 := _root_.Nat.cast_ne_zero.2 (by rw [hN_def]; nlinarith)
      have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := _root_.Nat.cast_ne_zero.2 (_root_.Nat.succ_ne_zero n)
      have hNp : p * n + (r + p) = N := by rw [hN_def]; ring
      have hc : coeff (n + 1) (F ^ (r + 1)) =
          coeff (n + 1) (F ^ r) + coeff n (F ^ (r + p)) := by
        rw [hpow r, map_add, coeff_succ_X_mul]
      have habs1 : ((n + 1 : ℕ) : ℚ) * (N.choose (n + 1) : ℚ) =
          ((N : ℚ) - (n : ℚ)) * (N.choose n : ℚ) := by
        have hq : (N.choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) =
            (N.choose n : ℚ) * ((N - n : ℕ) : ℚ) := by
          exact_mod_cast _root_.Nat.choose_succ_right_eq N n
        rw [_root_.Nat.cast_sub (by rw [hN_def]; nlinarith)] at hq; linarith
      have habs2 : ((N + 1 : ℕ) : ℚ) * (N.choose n : ℚ) =
          ((n + 1 : ℕ) : ℚ) * ((N + 1).choose (n + 1) : ℚ) := by
        have hq : ((N + 1 : ℕ) : ℚ) * (N.choose n : ℚ) =
            ((N + 1).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) := by
          exact_mod_cast _root_.Nat.add_one_mul_choose_eq N n
        linarith
      have step1 : (N : ℚ) * (((n + 1 : ℕ) : ℚ) * coeff (n + 1) (F ^ (r + 1))) =
          (N : ℚ) * (((r + 1 : ℕ) : ℚ) * (N.choose n : ℚ)) := by
        have ihr' : (N : ℚ) * coeff (n + 1) (F ^ r) = (r : ℚ) * (N.choose (n + 1) : ℚ) := ihr
        have ihn' : (N : ℚ) * coeff n (F ^ (r + p)) =
            ((r + p : ℕ) : ℚ) * (N.choose n : ℚ) := by simpa [hNp] using ihn (r + p)
        calc
          (N : ℚ) * (((n + 1 : ℕ) : ℚ) * coeff (n + 1) (F ^ (r + 1))) =
              (r : ℚ) * (((n + 1 : ℕ) : ℚ) * (N.choose (n + 1) : ℚ)) +
                ((n + 1 : ℕ) : ℚ) * ((r + p : ℕ) : ℚ) * (N.choose n : ℚ) := by
            rw [hc]; linear_combination ((n + 1 : ℕ) : ℚ) * (ihr' + ihn')
          _ = ((r : ℚ) * ((N : ℚ) - (n : ℚ)) +
                ((n + 1 : ℕ) : ℚ) * ((r + p : ℕ) : ℚ)) * (N.choose n : ℚ) := by rw [habs1]; ring
          _ = (N : ℚ) * (((r + 1 : ℕ) : ℚ) * (N.choose n : ℚ)) := by
            simp only [N, _root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_one]; ring
      have step2 := mul_left_cancel₀ hN_ne step1
      have step3 : ((n + 1 : ℕ) : ℚ) * (((N + 1 : ℕ) : ℚ) * coeff (n + 1) (F ^ (r + 1))) =
          ((n + 1 : ℕ) : ℚ) * (((r + 1 : ℕ) : ℚ) * ((N + 1).choose (n + 1) : ℚ)) := by
        linear_combination ((N + 1 : ℕ) : ℚ) * step2 + ((r + 1 : ℕ) : ℚ) * habs2
      simpa [N, _root_.Nat.add_assoc] using mul_left_cancel₀ hn1_ne step3

private noncomputable def natRaneySeries (p : ℕ) : ℕ⟦X⟧ :=
  contractionFixedPoint fun S : ℕ⟦X⟧ ↦ 1 + X * S ^ p

private lemma natRaneySeries_eq (p : ℕ) : natRaneySeries p = 1 + X * (natRaneySeries p) ^ p := by
  rw [natRaneySeries]; symm
  refine apply_contractionFixedPoint (Φ := fun S : ℕ⟦X⟧ ↦ 1 + X * S ^ p) fun g₁ g₂ n h m hm ↦ ?_
  rcases m with _ | d
  · simp
  · simp only [map_add, coeff_one, _root_.Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_succ_X_mul]
    exact coeff_pow_congr_le (fun j hj ↦ h j (by omega)) p d le_rfl

private lemma mul_coeff_natRaneySeries (k n : ℕ) :
    (k * n + 1) * coeff n (natRaneySeries (k + 1)) = ((k + 1) * n).choose n := by
  let F : ℚ⟦X⟧ := map (_root_.Nat.castRingHom ℚ) (natRaneySeries (k + 1))
  have hF : F = 1 + X * F ^ (k + 1) := by
    simpa [F, map_add, map_mul, map_pow] using
      congrArg (map (_root_.Nat.castRingHom ℚ)) (natRaneySeries_eq (k + 1))
  have hq := mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow (_root_.Nat.succ_pos k) hF n 1
  simp only [pow_one, one_mul, _root_.Nat.cast_one, F, coeff_map, eq_natCast] at hq
  have hnat : ((k + 1) * n + 1) * coeff n (natRaneySeries (k + 1)) =
      ((k + 1) * n + 1).choose n := by exact_mod_cast hq
  have hbinom := _root_.Nat.choose_mul_succ_eq ((k + 1) * n) n
  have hsub : (k + 1) * n + 1 - n = k * n + 1 := by rw [_root_.Nat.succ_mul]; omega
  rw [hsub, ← hnat] at hbinom
  exact _root_.Nat.mul_left_cancel (_root_.Nat.succ_pos ((k + 1) * n)) (by linarith)

private lemma natRaneySeries_eq_fussCatalanSeries (k : ℕ) :
    natRaneySeries (k + 1) = (fussCatalanSeries k : ℕ⟦X⟧) := by
  ext n; rw [coeff_fussCatalanSeries, _root_.Nat.cast_id, PaperLib.Nat.fussCatalan_def,
    ← mul_coeff_natRaneySeries k n, _root_.Nat.mul_div_right _ (_root_.Nat.succ_pos (k * n))]

end PaperLib.PowerSeries

namespace PaperLib.Nat

/-- **Exact divisibility for Fuss–Catalan numbers**: `(k * n + 1) * C_n^{(k)} = \binom{(k + 1)
n}{n}` for all `k, n ∈ ℕ`. -/
theorem mul_fussCatalan_eq_choose (k n : ℕ) :
    (k * n + 1) * fussCatalan k n = ((k + 1) * n).choose n := by
  have h := PaperLib.PowerSeries.natRaneySeries_eq_fussCatalanSeries k
  have hm := PaperLib.PowerSeries.mul_coeff_natRaneySeries k n
  rwa [h, PaperLib.PowerSeries.coeff_fussCatalanSeries, _root_.Nat.cast_id] at hm

/-- The integer `k * n + 1` divides `((k + 1) * n).choose n` for all `k, n ∈ ℕ`. -/
theorem dvd_choose_succ_mul (k n : ℕ) : (k * n + 1) ∣ ((k + 1) * n).choose n :=
  ⟨fussCatalan k n, (mul_fussCatalan_eq_choose k n).symm⟩

/-- Every Fuss–Catalan number `PaperLib.Nat.fussCatalan k n` is strictly positive. -/
theorem fussCatalan_pos (k n : ℕ) : 0 < fussCatalan k n := by
  by_contra! h0; rw [_root_.Nat.le_zero] at h0
  have hm := mul_fussCatalan_eq_choose k n; rw [h0, mul_zero] at hm
  exact (_root_.Nat.choose_pos (_root_.Nat.le_mul_of_pos_left n (_root_.Nat.succ_pos k))).ne hm

end PaperLib.Nat

namespace PaperLib.PowerSeries

/-- **Fuss–Catalan functional equation**: over any commutative semiring `R`, the Fuss–Catalan
generating series satisfies `F_k = 1 + X * F_k ^ (k + 1)`. -/
theorem fussCatalanSeries_eq_one_add_X_mul_pow {R : Type*} [CommSemiring R] (k : ℕ) :
    (fussCatalanSeries k : R⟦X⟧) = 1 + X * (fussCatalanSeries k : R⟦X⟧) ^ (k + 1) := by
  have hnat : (fussCatalanSeries k : ℕ⟦X⟧) = 1 + X * (fussCatalanSeries k : ℕ⟦X⟧) ^ (k + 1) := by
    rw [← natRaneySeries_eq_fussCatalanSeries]; exact natRaneySeries_eq (k + 1)
  simpa [map_add, map_mul, map_pow] using congrArg (map (_root_.Nat.castRingHom R)) hnat

/-! ### Formal substitution and iterated boxed powers of the zeta series -/

private lemma eq_of_eq_one_add_X_mul_pow {R : Type*} [Semiring R] {A S₁ S₂ : R⟦X⟧} {p : ℕ}
    (h₁ : S₁ = 1 + X * A * S₁ ^ p) (h₂ : S₂ = 1 + X * A * S₂ ^ p) : S₁ = S₂ := by
  ext n
  induction n using _root_.Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | d
    · have c₁ := congrArg constantCoeff h₁; have c₂ := congrArg constantCoeff h₂
      simp only [mul_assoc, map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero] at c₁ c₂
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, c₁, c₂]
    · have c₁ := congrArg (coeff (d + 1)) h₁; have c₂ := congrArg (coeff (d + 1)) h₂
      simp only [mul_assoc, map_add, coeff_one, _root_.Nat.succ_ne_zero, ↓reduceIte, zero_add,
        coeff_succ_X_mul] at c₁ c₂
      rw [c₁, c₂, coeff_mul, coeff_mul]
      refine sum_congr rfl fun ij hij ↦ congrArg (coeff ij.1 A * ·) ?_
      have hij' := mem_antidiagonal.1 hij
      exact coeff_pow_congr_le (fun m hm ↦ ih m (_root_.Nat.lt_succ_of_le hm)) p ij.2 (by omega)

/-- **Substitution identity for Fuss–Catalan generating series**: over any commutative ring `R`,
`F_k(X * F_{k + 1}(X)) = F_{k + 1}(X)`. -/
theorem fussCatalanSeries_subst {R : Type*} [CommRing R] (k : ℕ) :
    (fussCatalanSeries k : R⟦X⟧).subst (X * (fussCatalanSeries (k + 1) : R⟦X⟧)) =
      fussCatalanSeries (k + 1) := by
  let a : R⟦X⟧ := X * fussCatalanSeries (k + 1)
  have ha : HasSubst a :=
    HasSubst.of_constantCoeff_zero' (by rw [map_mul, constantCoeff_X, zero_mul])
  have hH : ((fussCatalanSeries k : R⟦X⟧).subst a) =
      1 + X * fussCatalanSeries (k + 1) * ((fussCatalanSeries k : R⟦X⟧).subst a) ^ (k + 1) := by
    let φ : R⟦X⟧ →ₐ[R] R⟦X⟧ := substAlgHom (R := R) ha
    have hfk := congrArg (⇑φ) (fussCatalanSeries_eq_one_add_X_mul_pow (R := R) k)
    simp only [φ, map_add, map_one, map_mul, map_pow, substAlgHom_X (R := R) ha,
      coe_substAlgHom (R := R) ha] at hfk
    exact hfk
  have hF : (fussCatalanSeries (k + 1) : R⟦X⟧) =
      1 + X * fussCatalanSeries (k + 1) * (fussCatalanSeries (k + 1) : R⟦X⟧) ^ (k + 1) := by
    conv_lhs => rw [fussCatalanSeries_eq_one_add_X_mul_pow (R := R) (k + 1)]
    rw [pow_succ', ← mul_assoc]
  exact eq_of_eq_one_add_X_mul_pow hH hF

/-- Boxed convolution of `fussCatalanSeries k` with `mk 1` shifts the parameter by `1` over any
commutative semiring `R`. -/
theorem boxedConvolution_fussCatalanSeries_mk_one {R : Type*} [CommSemiring R] (k : ℕ) :
    (fussCatalanSeries k : R⟦X⟧).boxedConvolution (mk 1) = fussCatalanSeries (k + 1) := by
  have hint : (fussCatalanSeries k : ℤ⟦X⟧).boxedConvolution (mk 1) = fussCatalanSeries (k + 1) :=
    boxedConvolution_mk_one_eq_of_subst_eq (constantCoeff_fussCatalanSeries k)
      (fussCatalanSeries_subst k)
  have hmkZ : map (_root_.Nat.castRingHom ℤ) (mk 1 : ℕ⟦X⟧) = (mk 1 : ℤ⟦X⟧) := by ext n; simp
  have hnat : (fussCatalanSeries k : ℕ⟦X⟧).boxedConvolution (mk 1) = fussCatalanSeries (k + 1) := by
    refine map_injective (_root_.Nat.castRingHom ℤ) _root_.Nat.cast_injective ?_
    simpa [map_boxedConvolution, hmkZ] using hint
  have hmkR : map (_root_.Nat.castRingHom R) (mk 1 : ℕ⟦X⟧) = (mk 1 : R⟦X⟧) := by ext n; simp
  simpa [map_boxedConvolution, hmkR] using congrArg (map (_root_.Nat.castRingHom R)) hnat

/-- **Iterated boxed powers of the zeta series**: over any commutative semiring `R`, the `(k +
1)`-st boxed power of `mk 1 = ∑_{n ≥ 0} X^n` equals `fussCatalanSeries k`. -/
theorem boxedPow_mk_one_succ {R : Type*} [CommSemiring R] (k : ℕ) :
    boxedPow (mk 1 : R⟦X⟧) (k + 1) = fussCatalanSeries k := by
  induction k with
  | zero => simp | succ _ ih => rw [boxedPow_succ, ih, boxedConvolution_fussCatalanSeries_mk_one]

/-- The `n`-th coefficient of `(mk 1)^{\boxtimes (k + 1)}` is `PaperLib.Nat.fussCatalan k n`. -/
theorem coeff_boxedPow_mk_one_succ {R : Type*} [CommSemiring R] (k n : ℕ) :
    coeff n (boxedPow (mk 1 : R⟦X⟧) (k + 1)) = (PaperLib.Nat.fussCatalan k n : R) := by
  rw [boxedPow_mk_one_succ, coeff_fussCatalanSeries]

end PaperLib.PowerSeries

/-! ### Finite monotone maps and Edelman's multichain enumeration -/

namespace PaperLib.OrderHom

/-- Monotone maps between finite preorders with decidable order relations form a `Fintype`. -/
scoped instance instFintype {α β : Type*} [Preorder α] [Preorder β] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableRel (α := α) (· ≤ ·)] [DecidableRel (α := β) (· ≤ ·)] :
    Fintype (α →o β) := Fintype.ofEquiv _ (_root_.OrderHom.equivRelHom α β).symm

end PaperLib.OrderHom

namespace PaperLib.NoncrossingPartition
variable {α : Type*} [LinearOrder α]

private def orderHomFinSuccFiberEquiv {β : Type*} [PartialOrder β] (k : ℕ) (π : β) :
    {c : Fin (k + 1) →o β // c (Fin.last k) = π} ≃ (Fin k →o Set.Iic π) where
  toFun c :=
    { toFun := fun i ↦ ⟨c.val i.castSucc,
      (c.val.monotone (Fin.le_last i.castSucc)).trans_eq c.property⟩
      monotone' := fun _ _ hij ↦
        Subtype.mk_le_mk.2 (c.val.monotone (Fin.castSucc_le_castSucc_iff.2 hij)) }
  invFun g :=
    ⟨{ toFun := Fin.lastCases π fun i ↦ (g i).val
       monotone' := fun x y hxy ↦ by
         induction x using Fin.lastCases with
         | last =>
           induction y using Fin.lastCases with
           | last => exact le_rfl
           | cast j => exact absurd hxy (Fin.castSucc_lt_last j).not_ge
         | cast i =>
           induction y using Fin.lastCases with
           | last => simpa [Fin.lastCases_last,
             Fin.lastCases_castSucc] using Set.mem_Iic.1 (g i).property
           | cast j =>
             simpa [Fin.lastCases_castSucc] using
               Subtype.mk_le_mk.1 (g.monotone (Fin.castSucc_le_castSucc_iff.1 hxy)) },
     by change Fin.lastCases π (fun i ↦ (g i).val) (Fin.last k) = π; exact Fin.lastCases_last⟩
  left_inv c := Subtype.ext <| DFunLike.ext _ _ fun x ↦ by
    induction x using Fin.lastCases with
    | last =>
      change Fin.lastCases π (fun i ↦ c.val i.castSucc) (Fin.last k) = c.val (Fin.last k)
      exact Fin.lastCases_last.trans c.property.symm
    | cast i =>
      change Fin.lastCases π (fun j ↦ c.val j.castSucc) i.castSucc = c.val i.castSucc
      exact Fin.lastCases_castSucc i
  right_inv g := DFunLike.ext _ _ fun i ↦ Subtype.ext <| by
    change Fin.lastCases π (fun j ↦ (g j).val) i.castSucc =
      (g i).val; exact Fin.lastCases_castSucc i

/-- **Top-element decomposition of multichains in `NC(s)`**: a monotone `(k + 1)`-tuple `c : Fin
(k + 1) →o NoncrossingPartition s` corresponds bijectively to its top element `π = c (Fin.last k)`
paired with a family of `k`-element multichains in `NC(B)` over the blocks `B ∈ π.1.parts`,
obtained by restricting `c ∘ Fin.castSucc` along `π.iicOrderIso`. -/
noncomputable def multichainSuccEquiv (k : ℕ) (s : Finset α) :
    (Fin (k + 1) →o NoncrossingPartition s) ≃
      Σ π : NoncrossingPartition s, ((B : π.val.parts) → (Fin k →o NoncrossingPartition B.val)) :=
  (Equiv.sigmaFiberEquiv fun c : Fin (k + 1) →o NoncrossingPartition s ↦ c (Fin.last k)).symm.trans
    (Equiv.sigmaCongrRight fun π ↦
      (orderHomFinSuccFiberEquiv k π).trans
        ((OrderIso.arrowCongr (OrderIso.refl (Fin k)) π.iicOrderIso).toEquiv.trans
          _root_.OrderHom.piIso.toEquiv))

/-- The first component of `multichainSuccEquiv k s c` is the top element `c (Fin.last k)`. -/
@[simp] theorem multichainSuccEquiv_apply_fst (k : ℕ) (s : Finset α)
    (c : Fin (k + 1) →o NoncrossingPartition s) :
    (multichainSuccEquiv k s c).1 = c (Fin.last k) := (rfl)

/-- Blockwise restriction formula for the second component of `multichainSuccEquiv k s c`. -/
@[simp] theorem coe_multichainSuccEquiv_apply_snd (k : ℕ) (s : Finset α)
    (c : Fin (k + 1) →o NoncrossingPartition s)
    (B : (multichainSuccEquiv k s c).1.val.parts) (i : Fin k) :
    (((multichainSuccEquiv k s c).2 B i : NoncrossingPartition B.val) : Finpartition B.val) =
      (c i.castSucc : Finpartition s).restrict ((multichainSuccEquiv k s c).1.val.le B.property) :=
  coe_iicOrderIso_apply (c (Fin.last k)) ⟨c i.castSucc, c.monotone (Fin.le_last i.castSucc)⟩ B

/-- Evaluating `(multichainSuccEquiv k s).symm ⟨π, f⟩` at `Fin.last k` recovers `π`. -/
@[simp]
theorem multichainSuccEquiv_symm_apply_last (k : ℕ) (s : Finset α) (π : NoncrossingPartition s)
    (f : (B : π.val.parts) → (Fin k →o NoncrossingPartition B.val)) :
    (multichainSuccEquiv k s).symm ⟨π, f⟩ (Fin.last k) = π := by
  change Fin.lastCases π (fun i ↦ (π.iicOrderIso.symm fun B ↦ f B i).val) (Fin.last k) = π
  exact Fin.lastCases_last

/-- Evaluating `(multichainSuccEquiv k s).symm ⟨π, f⟩` at `i.castSucc` reassembles `f · i`. -/
@[simp]
theorem multichainSuccEquiv_symm_apply_castSucc (k : ℕ) (s : Finset α) (π : NoncrossingPartition s)
    (f : (B : π.val.parts) → (Fin k →o NoncrossingPartition B.val)) (i : Fin k) :
    (multichainSuccEquiv k s).symm ⟨π, f⟩ i.castSucc =
      (π.iicOrderIso.symm fun B ↦ f B i).val := by
  change Fin.lastCases π (fun j ↦ (π.iicOrderIso.symm fun B ↦ f B j).val) i.castSucc =
    (π.iicOrderIso.symm fun B ↦ f B i).val
  exact Fin.lastCases_castSucc i

open scoped PaperLib.OrderHom in
/-- **Edelman's multichain enumeration theorem**: for any finite subset `s` of a linear order and
any `k ∈ ℕ`, the number of `k`-element multichains `Fin k →o NoncrossingPartition s` in `NC(s)`
equals the Fuss–Catalan number `PaperLib.Nat.fussCatalan k #s`. -/
theorem card_orderHom_fin_eq_fussCatalan (k : ℕ) (s : Finset α) :
    Fintype.card (Fin k →o NoncrossingPartition s) = PaperLib.Nat.fussCatalan k #s := by
  induction k generalizing s with
  | zero =>
    rw [PaperLib.Nat.fussCatalan_zero_left, Fintype.card_eq_one_iff]
    exact ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun c ↦ DFunLike.ext _ _ fun i ↦ i.elim0⟩
  | succ k ih =>
    rw [Fintype.card_congr (multichainSuccEquiv k s), Fintype.card_sigma]
    have hprod (π : NoncrossingPartition s) :
        Fintype.card ((B : π.val.parts) → (Fin k →o NoncrossingPartition B.val)) =
          ∏ B ∈ π.val.parts, PaperLib.Nat.fussCatalan k #B := by
      rw [Fintype.card_pi]; simp_rw [ih]
      exact prod_coe_sort π.val.parts fun B ↦ PaperLib.Nat.fussCatalan k #B
    simp_rw [hprod]
    have hZ := sum_prod_coeff_eq_coeff_of_subst_eq
      (C := (PaperLib.PowerSeries.fussCatalanSeries k : ℤ⟦X⟧))
      (M := (PaperLib.PowerSeries.fussCatalanSeries (k + 1) : ℤ⟦X⟧))
      (PaperLib.PowerSeries.constantCoeff_fussCatalanSeries k)
      (PaperLib.PowerSeries.fussCatalanSeries_subst k) s
    simp only [PaperLib.PowerSeries.coeff_fussCatalanSeries] at hZ
    exact_mod_cast hZ

open scoped PaperLib.OrderHom in
/-- Binomial form of Edelman's multichain count: `(k * #s + 1) * |Fin k →o NC(s)| = \binom{(k + 1)
* #s}{#s}`. -/
theorem mul_card_orderHom_fin_eq_choose (k : ℕ) (s : Finset α) :
    (k * #s + 1) * Fintype.card (Fin k →o NoncrossingPartition s) =
      ((k + 1) * #s).choose #s := by
  rw [card_orderHom_fin_eq_fussCatalan, PaperLib.Nat.mul_fussCatalan_eq_choose]

end PaperLib.NoncrossingPartition

