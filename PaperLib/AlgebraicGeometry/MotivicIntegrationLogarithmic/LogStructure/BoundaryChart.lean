module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogStructure.KatoLog
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Map

/-!
# Boundary Pre-Logarithmic Charts of Relative Normal Crossings Pairs

This module equips every relative algebraic normal crossings chart
`c : TauCeti.SmoothPair.AlgebraicChart K σ I` with its canonical boundary pre-logarithmic chart
`c.boundaryPreLog : Multiplicative (Fin c.r → ℕ) →* R`, sending an exponent tuple `m` to the
boundary monomial `∏ i : Fin c.r, c.coord (X i) ^ m i`.

1. **Boundary pre-logarithmic charts and functoriality**
   (`TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog`,
   `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_ones_eq_generator`,
   `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_ones_mem_nonZeroDivisors`,
   `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_map`,
   `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_localize`):
   evaluating at `(1, …, 1)` recovers the regular Cartier generator
   `c.generator ∈ nonZeroDivisors R`, and `boundaryPreLog` commutes with étale base change `c.map`
   and principal-open localization `c.localize`.
2. **Neatness on the model chart and interior log-triviality**
   (`TauCeti.SmoothPair.AlgebraicChart.isUnit_boundaryPreLog_modelAlgebraicChart_iff`,
   `TauCeti.SmoothPair.AlgebraicChart.isNeatChart_boundaryPreLog_modelAlgebraicChart`,
   `TauCeti.SmoothPair.AlgebraicChart.modelAlgebraicChartCharacteristicEquiv`,
   `TauCeti.SmoothPair.AlgebraicChart.isUnit_boundaryPreLog_localize_generator`,
   `TauCeti.SmoothPair.AlgebraicChart.subsingleton_characteristicMonoid_localize_generator`):
   on the model coordinate-hyperplane chart `modelAlgebraicChart K n r hr`, `boundaryPreLog` is
   neat with additive characteristic monoid canonically isomorphic to `Fin r → ℕ`, whereas after
   localizing away from `c.generator` every boundary monomial becomes a unit and the characteristic
   monoid collapses to a subsingleton.

## Main declarations

- `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog`,
  `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_ones_eq_generator`,
  `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_ones_mem_nonZeroDivisors`,
  `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_map`,
  `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog_localize`: boundary pre-logarithmic charts of
  normal crossings pairs and their étale/localization functoriality.
- `TauCeti.SmoothPair.AlgebraicChart.isUnit_boundaryPreLog_modelAlgebraicChart_iff`,
  `TauCeti.SmoothPair.AlgebraicChart.isNeatChart_boundaryPreLog_modelAlgebraicChart`,
  `TauCeti.SmoothPair.AlgebraicChart.modelAlgebraicChartCharacteristicEquiv`: neatness and
  characteristic monoid computation on `modelAlgebraicChart K n r hr`.
- `TauCeti.SmoothPair.AlgebraicChart.isUnit_boundaryPreLog_localize_generator`,
  `TauCeti.SmoothPair.AlgebraicChart.not_isNeatChart_boundaryPreLog_localize_generator`,
  `TauCeti.SmoothPair.AlgebraicChart.subsingleton_characteristicMonoid_localize_generator`,
  `TauCeti.SmoothPair.AlgebraicChart.instSubsingletonCharacteristicMonoidLocalizeGenerator`:
  interior unit criterion, non-neatness witness for `0 < c.r`, and log-triviality on
  `Localization.Away c.generator`.
-/

@[expose] public section

namespace TauCeti.SmoothPair.AlgebraicChart

open _root_.MvPolynomial

section BoundaryChart

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]
  {σ : K →+* R} {I : Ideal R} {J : Ideal S}

/-- **Boundary pre-logarithmic chart of a relative algebraic normal crossings pair**: given an
algebraic normal crossings chart `c : AlgebraicChart K σ I` with `c.r ≤ c.n` boundary coordinates
inside `K[X_0, …, X_{n-1}]`, `c.boundaryPreLog : Multiplicative (Fin c.r → ℕ) →* R` evaluates each
exponent tuple `m` to the boundary monomial `∏ i : Fin c.r, c.coord (X i) ^ m_i`. -/
noncomputable def boundaryPreLog (c : AlgebraicChart K σ I) :
    Multiplicative (Fin c.r → ℕ) →* R where
  toFun m := ∏ i : Fin c.r, c.coord (X (Fin.castLE c.le i)) ^ (Multiplicative.toAdd m i)
  map_one' := by simp
  map_mul' m₁ m₂ := by
    simp only [toAdd_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Definitional formula for `TauCeti.SmoothPair.AlgebraicChart.boundaryPreLog`. -/
theorem boundaryPreLog_def (c : AlgebraicChart K σ I) (m : Multiplicative (Fin c.r → ℕ)) :
    c.boundaryPreLog m =
      ∏ i : Fin c.r, c.coord (X (Fin.castLE c.le i)) ^ (Multiplicative.toAdd m i) :=
  rfl

/-- Evaluating `c.boundaryPreLog` on `Multiplicative.ofAdd m` produces the boundary coordinate
monomial `∏ i : Fin c.r, c.coord (X i) ^ m i`. -/
@[simp 900, grind =]
theorem boundaryPreLog_ofAdd (c : AlgebraicChart K σ I) (m : Fin c.r → ℕ) :
    c.boundaryPreLog (Multiplicative.ofAdd m) =
      ∏ i : Fin c.r, c.coord (X (Fin.castLE c.le i)) ^ (m i) :=
  rfl

/-- Evaluating `c.boundaryPreLog` on a single coordinate multiple `Pi.single i k` selects the `k`-th
power of the `i`-th boundary coordinate `c.coord (X (Fin.castLE c.le i))`. -/
@[simp, grind =]
theorem boundaryPreLog_single (c : AlgebraicChart K σ I) (i : Fin c.r) (k : ℕ) :
    c.boundaryPreLog (Multiplicative.ofAdd (Pi.single i k)) =
      c.coord (X (Fin.castLE c.le i)) ^ k := by
  rw [boundaryPreLog_ofAdd, Finset.prod_eq_single i
    (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, pow_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

/-- At the all-ones exponent vector `(1, …, 1) : Fin c.r → ℕ`, `c.boundaryPreLog` equals the local
Cartier generator `c.generator` of the boundary ideal `I`. -/
theorem boundaryPreLog_ones_eq_generator (c : AlgebraicChart K σ I) :
    c.boundaryPreLog (Multiplicative.ofAdd fun _ ↦ 1) = c.generator := by
  rw [boundaryPreLog_ofAdd, c.generator_eq_prod]
  simp only [pow_one, boundaryCoord_def]

/-- **Regularity of the all-ones boundary monomial**: `c.boundaryPreLog` evaluated at `(1, …, 1)` is
always a non-zero-divisor of `R` (`∈ nonZeroDivisors R`). -/
theorem boundaryPreLog_ones_mem_nonZeroDivisors (c : AlgebraicChart K σ I) :
    c.boundaryPreLog (Multiplicative.ofAdd fun _ ↦ 1) ∈ nonZeroDivisors R := by
  rw [c.boundaryPreLog_ones_eq_generator]
  exact c.generator_mem_nonZeroDivisors

/-- **Étale base-change functoriality**: pulling back an algebraic normal crossings chart `c` along
an étale ring homomorphism `f : R →+* S` commutes with `boundaryPreLog`. -/
@[simp, grind =]
theorem boundaryPreLog_map (c : AlgebraicChart K σ I) (f : R →+* S) (hf : f.Etale)
    (hJ : I.map f = J) (m : Multiplicative (Fin c.r → ℕ)) :
    (c.map f hf hJ).boundaryPreLog m = f (c.boundaryPreLog m) := by
  change (∏ i : Fin c.r, f (c.coord (X (Fin.castLE c.le i))) ^ (Multiplicative.toAdd m i)) =
    f (∏ i : Fin c.r, c.coord (X (Fin.castLE c.le i)) ^ (Multiplicative.toAdd m i))
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ (map_pow f _ _).symm

/-- Composing `f.toMonoidHom` with `c.boundaryPreLog` yields `(c.map f hf hJ).boundaryPreLog`. -/
theorem boundaryPreLog_map_eq_comp (c : AlgebraicChart K σ I) (f : R →+* S) (hf : f.Etale)
    (hJ : I.map f = J) :
    (c.map f hf hJ).boundaryPreLog = f.toMonoidHom.comp c.boundaryPreLog :=
  MonoidHom.ext (c.boundaryPreLog_map f hf hJ)

/-- **Principal-open localization functoriality**: restricting `c` to the principal open `D(s)` via
`c.localize s` commutes with `boundaryPreLog` along `algebraMap R (Localization.Away s)`. -/
@[simp, grind =]
theorem boundaryPreLog_localize (c : AlgebraicChart K σ I) (s : R)
    (m : Multiplicative (Fin c.r → ℕ)) :
    (c.localize s).boundaryPreLog m =
      algebraMap R (Localization.Away s) (c.boundaryPreLog m) :=
  c.boundaryPreLog_map (algebraMap R (Localization.Away s))
    (RingHom.etale_algebraMap.mpr inferInstance) rfl m

end BoundaryChart

section ModelAndInterior

/-- **Unit criterion on the model coordinate-hyperplane chart**: on `K[X_0, …, X_{n-1}]` (`r ≤ n`),
the boundary monomial `(modelAlgebraicChart K n r hr).boundaryPreLog (Multiplicative.ofAdd m)` is a
unit if and only if `m = 0`. -/
@[simp, grind =]
theorem isUnit_boundaryPreLog_modelAlgebraicChart_iff (K : Type*) [Field K] (n r : ℕ)
    (hr : r ≤ n) (m : Fin r → ℕ) :
    IsUnit ((modelAlgebraicChart K n r hr).boundaryPreLog (Multiplicative.ofAdd m)) ↔ m = 0 := by
  refine ⟨fun hu ↦ by_contra fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
    classical
    let ev : MvPolynomial (Fin n) K →+* K :=
      (MvPolynomial.aeval (fun j : Fin n ↦ if j = Fin.castLE hr i₀ then (0 : K) else 1)).toRingHom
    have hev_unit :
        IsUnit (ev ((modelAlgebraicChart K n r hr).boundaryPreLog (Multiplicative.ofAdd m))) :=
      hu.map ev
    have hev_zero :
        ev ((modelAlgebraicChart K n r hr).boundaryPreLog (Multiplicative.ofAdd m)) = 0 := by
      change ev (∏ i : Fin r, X (Fin.castLE hr i) ^ m i) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [map_pow]
      have hX : ev (X (Fin.castLE hr i₀)) = 0 := by simp [ev]
      rw [hX, zero_pow hi₀]
    rw [hev_zero] at hev_unit
    exact not_isUnit_zero hev_unit
  · subst hm
    change IsUnit ((modelAlgebraicChart K n r hr).boundaryPreLog 1)
    rw [map_one]
    exact isUnit_one

/-- **Neatness of the model normal crossings chart**: the boundary pre-logarithmic chart of
`modelAlgebraicChart K n r hr` is neat (`MonoidHom.IsNeatChart`). -/
theorem isNeatChart_boundaryPreLog_modelAlgebraicChart (K : Type*) [Field K] (n r : ℕ)
    (hr : r ≤ n) :
    (modelAlgebraicChart K n r hr).boundaryPreLog.IsNeatChart :=
  MonoidHom.isNeatChart_iff.mpr fun {m} hm ↦
    (isUnit_boundaryPreLog_modelAlgebraicChart_iff K n r hr m).mp hm

/-- **Characteristic monoid of the model normal crossings chart**: the additive characteristic
monoid of the Kato logification of `(modelAlgebraicChart K n r hr).boundaryPreLog` is canonically
isomorphic to `Fin r → ℕ`. -/
noncomputable def modelAlgebraicChartCharacteristicEquiv (K : Type*) [Field K] (n r : ℕ)
    (hr : r ≤ n) :
    (Fin r → ℕ) ≃+
      AddCommMonoid.CharacteristicMonoid
        (Additive (modelAlgebraicChart K n r hr).boundaryPreLog.Logification) :=
  (isNeatChart_boundaryPreLog_modelAlgebraicChart K n r hr).characteristicEquiv

/-- Forward evaluation of `modelAlgebraicChartCharacteristicEquiv` sends `m : Fin r → ℕ` to the
sharpening class of `Additive.ofMul (toLogification (Multiplicative.ofAdd m))`. -/
@[simp, grind =]
theorem modelAlgebraicChartCharacteristicEquiv_apply (K : Type*) [Field K] (n r : ℕ)
    (hr : r ≤ n) (m : Fin r → ℕ) :
    modelAlgebraicChartCharacteristicEquiv K n r hr m =
      AddCommMonoid.toCharacteristic
        (Additive (modelAlgebraicChart K n r hr).boundaryPreLog.Logification)
        (Additive.ofMul
          ((modelAlgebraicChart K n r hr).boundaryPreLog.toLogification
            (Multiplicative.ofAdd m))) :=
  (isNeatChart_boundaryPreLog_modelAlgebraicChart K n r hr).characteristicEquiv_apply m

/-- Inverse evaluation of `modelAlgebraicChartCharacteristicEquiv` on the sharpening class of
`Additive.ofMul (toLogification (Multiplicative.ofAdd m))` recovers `m`. -/
@[simp, grind =]
theorem modelAlgebraicChartCharacteristicEquiv_symm_toCharacteristic (K : Type*) [Field K]
    (n r : ℕ) (hr : r ≤ n) (m : Fin r → ℕ) :
    (modelAlgebraicChartCharacteristicEquiv K n r hr).symm
      (AddCommMonoid.toCharacteristic
        (Additive (modelAlgebraicChart K n r hr).boundaryPreLog.Logification)
        (Additive.ofMul
          ((modelAlgebraicChart K n r hr).boundaryPreLog.toLogification
            (Multiplicative.ofAdd m)))) = m :=
  MonoidHom.IsNeatChart.characteristicEquiv_symm_toCharacteristic
    (isNeatChart_boundaryPreLog_modelAlgebraicChart K n r hr) m

variable {K R : Type*} [Field K] [CommRing R] {σ : K →+* R} {I : Ideal R}

/-- **Interior unit property on `R[g_c⁻¹]`**: after localizing `c` away from its boundary generator
`c.generator`, every boundary monomial `(c.localize c.generator).boundaryPreLog m` is a unit in
`Localization.Away c.generator`. -/
theorem isUnit_boundaryPreLog_localize_generator (c : AlgebraicChart K σ I)
    (m : Multiplicative (Fin c.r → ℕ)) :
    IsUnit ((c.localize c.generator).boundaryPreLog m) := by
  rw [c.boundaryPreLog_localize c.generator m, c.boundaryPreLog_def m, map_prod]
  refine IsUnit.prod_univ_iff.mpr fun i ↦ ?_
  rw [map_pow]
  refine IsUnit.pow _ (IsLocalization.Away.isUnit_of_dvd c.generator ?_)
  rw [c.generator_eq_prod, ← c.boundaryCoord_def i]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- **Non-neatness witness on the open interior `R[g_c⁻¹]`**: whenever `0 < c.r`, the localized
boundary pre-logarithmic chart `(c.localize c.generator).boundaryPreLog` is **not** neat because
every nonzero boundary exponent vector maps to a unit in `Localization.Away c.generator`. -/
theorem not_isNeatChart_boundaryPreLog_localize_generator (c : AlgebraicChart K σ I)
    (hr : 0 < c.r) :
    ¬ (c.localize c.generator).boundaryPreLog.IsNeatChart := by
  intro h
  have h0 : Pi.single (M := fun _ : Fin c.r ↦ ℕ) ⟨0, hr⟩ 1 = 0 :=
    h (c.isUnit_boundaryPreLog_localize_generator (Multiplicative.ofAdd (Pi.single ⟨0, hr⟩ 1)))
  exact Nat.one_ne_zero (by simpa using congrFun h0 ⟨0, hr⟩)

/-- **Log-triviality on the open interior `R[g_c⁻¹]`**: localizing a normal crossings chart `c` away
from its boundary generator collapses the characteristic monoid of the Kato logification of
`(c.localize c.generator).boundaryPreLog` to a subsingleton. -/
theorem subsingleton_characteristicMonoid_localize_generator (c : AlgebraicChart K σ I) :
    Subsingleton
      (AddCommMonoid.CharacteristicMonoid
        (Additive (c.localize c.generator).boundaryPreLog.Logification)) :=
  MonoidHom.subsingleton_characteristicMonoid_logification_of_forall_isUnit
    c.isUnit_boundaryPreLog_localize_generator

/-- Instance form of `subsingleton_characteristicMonoid_localize_generator`. -/
instance instSubsingletonCharacteristicMonoidLocalizeGenerator (c : AlgebraicChart K σ I) :
    Subsingleton
      (AddCommMonoid.CharacteristicMonoid
        (Additive (c.localize c.generator).boundaryPreLog.Logification)) :=
  c.subsingleton_characteristicMonoid_localize_generator

end ModelAndInterior

end TauCeti.SmoothPair.AlgebraicChart
