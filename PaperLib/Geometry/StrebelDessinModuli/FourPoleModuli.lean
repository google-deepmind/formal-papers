module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalMetric
public import PaperLib.Geometry.StrebelDessinModuli.FourPoleStrebel

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Strebel Strata, Conical Divisors, Harmonic Witness, and Four-Pole Moduli Space

Foundations for general Jenkins--Strebel strata and conical divisors on compact Riemann surfaces,
the unit-circumference four-pole Strebel regimes and moduli space on `OnePoint ℂ`, and an explicit
harmonic witness separating the two-double-zero and four-simple-zero regimes:

## Main declarations

* `strebelConeDivisorOf`, `strebelConeDivisorOf_def`,
  `strebelConeDivisorOf_eq_strebelConeDivisor`, `strebelConeDivisorOf_eq_of_isStrebelOn`.
* `IsStrebelStratum`, `IsConstStrebelStratum`, `IsConstSimpleZeroStrebel`,
  `IsConstUniformZeroStrebel`, `IsUnitFourSimpleZeroStrebel`, `IsUnitTwoDoubleZeroStrebel`,
  `strebelConeDivisorOf_eq_fourThreePiDivisor`.
* `isStrebelOn_fourPoleQuadDiff_neg_one_zero`, `isUnitTwoDoubleZeroStrebel_neg_one_zero`,
  `not_isUnitTwoDoubleZeroStrebel_sphereUnitStrebelOneForm_sq`,
  `not_isUnitFourSimpleZeroStrebel_neg_one_zero`.
* `LegendreFourSimpleZeroStrebel`, `exists_legendre_of_isUnitFourSimpleZeroStrebel`,
  `legendreFourSimpleZeroSetoid`, `StrebelFourSimpleZeroModuli`,
  `StrebelFourSimpleZeroModuli.ofQuadDiff`.
-/

public section
noncomputable section

open Filter Function IsManifold OnePoint Polynomial Set Topology
open TauCeti TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace PaperLib.Geometry.StrebelDessinModuli

open AlgebraicGeometry WeilDivisor

/-! ### 1. Conical divisor of a quadratic differential -/

section ConeDivisor

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]

/-- The conical divisor
`∑ p ∈ q.poleFinset, (q.strebelCircumference p - 1)[p] + ∑ z ∈ q.zeroFinset, (ord_z q / 2)[z]`
associated to a quadratic differential `q` on a compact Riemann surface `X`. -/
@[expose] def strebelConeDivisorOf (q : QuadraticDifferential X) : X →₀ ℝ :=
  ∑ p ∈ q.poleFinset, Finsupp.single p (q.strebelCircumference p - 1) +
    ∑ z ∈ q.zeroFinset, Finsupp.single z (((WeilDivisor.coeff q.divisor z).toNat : ℝ) / 2)

/-- Definitional expansion of `strebelConeDivisorOf`. -/
lemma strebelConeDivisorOf_def (q : QuadraticDifferential X) :
    strebelConeDivisorOf q =
      ∑ p ∈ q.poleFinset, Finsupp.single p (q.strebelCircumference p - 1) +
        ∑ z ∈ q.zeroFinset, Finsupp.single z (((WeilDivisor.coeff q.divisor z).toNat : ℝ) / 2) :=
  rfl

/-- Specialization of `strebelConeDivisorOf` on `OnePoint ℂ` to `strebelConeDivisor`. -/
lemma strebelConeDivisorOf_eq_strebelConeDivisor (q : QuadraticDifferential (OnePoint ℂ)) :
    strebelConeDivisorOf q =
      strebelConeDivisor q.poleFinset q.strebelCircumference q.zeroFinset
        fun z ↦ (WeilDivisor.coeff q.divisor z).toNat := rfl

/-- On any Strebel differential `(P, L)`, `strebelConeDivisorOf q` uses `P` and `L`. -/
theorem strebelConeDivisorOf_eq_of_isStrebelOn {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (hq : q.IsStrebelOn P L) :
    strebelConeDivisorOf q =
      ∑ p ∈ P, Finsupp.single p (L p - 1) +
        ∑ z ∈ q.zeroFinset, Finsupp.single z (((WeilDivisor.coeff q.divisor z).toNat : ℝ) / 2) := by
  rw [strebelConeDivisorOf_def, hq.poleFinset_eq]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [QuadraticDifferential.strebelCircumference_eq_of_isStrebelRingPole (hq.isStrebelRingPole hp)]

/-- On any unit-circumference Strebel differential on `X`, the pole contribution to
`strebelConeDivisorOf q` vanishes. -/
theorem strebelConeDivisorOf_eq_of_const_one {q : QuadraticDifferential X} {P : Finset X}
    (hq : q.IsStrebelOn P (fun _ ↦ 1)) :
    strebelConeDivisorOf q =
      ∑ z ∈ q.zeroFinset, Finsupp.single z (((WeilDivisor.coeff q.divisor z).toNat : ℝ) / 2) := by
  rw [strebelConeDivisorOf_eq_of_isStrebelOn hq]
  simp

end ConeDivisor

/-! ### 2. General Jenkins--Strebel strata and unit-circumference four-pole regimes -/

section GeneralStrata

/-- A quadratic differential `q` on a compact Riemann surface `X` lies in the
**Jenkins--Strebel stratum** with `n` poles, circumference profile `L : X → ℝ`, and
zero-multiplicity multiset `μ : Multiset ℕ` when `q` is Strebel on some `n`-element pole set `P`
with circumference profile `L` and zero-order multiset `q.zeroOrders = μ`. -/
@[expose] def IsStrebelStratum {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    (q : QuadraticDifferential X) (n : ℕ) (L : X → ℝ) (μ : Multiset ℕ) : Prop :=
  ∃ P : Finset X, P.card = n ∧ q.IsStrebelOn P L ∧ q.zeroOrders = μ

/-- Characterization of `IsStrebelStratum`. -/
theorem isStrebelStratum_iff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    {q : QuadraticDifferential X} {n : ℕ} {L : X → ℝ} {μ : Multiset ℕ} :
    IsStrebelStratum q n L μ ↔
      ∃ P : Finset X, P.card = n ∧ q.IsStrebelOn P L ∧ q.zeroOrders = μ := Iff.rfl

/-- Every differential in a nonempty-pole Strebel stratum (`0 < n`) is a Strebel differential. -/
theorem IsStrebelStratum.isStrebel {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    {q : QuadraticDifferential X} {n : ℕ} {L : X → ℝ} {μ : Multiset ℕ}
    (hn : 0 < n) (hq : IsStrebelStratum q n L μ) : q.IsStrebel := by
  obtain ⟨P, hcard, hst, -⟩ := hq
  exact ⟨P, L, Finset.card_pos.mp (hcard ▸ hn), hst⟩

/-- A quadratic differential `q` lies in the **constant-circumference Strebel stratum** with `n`
poles, constant circumference `L`, and zero-multiplicity multiset `μ`. -/
@[expose] def IsConstStrebelStratum {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    (q : QuadraticDifferential X) (n : ℕ) (L : ℝ) (μ : Multiset ℕ) : Prop :=
  IsStrebelStratum q n (fun _ ↦ L) μ

/-- Every differential in a nonempty-pole constant-circumference Strebel stratum has `0 < L`. -/
theorem IsConstStrebelStratum.pos_circumference {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    {q : QuadraticDifferential X} {n : ℕ} {L : ℝ} {μ : Multiset ℕ}
    (hn : 0 < n) (hq : IsConstStrebelStratum q n L μ) : 0 < L := by
  obtain ⟨P, hcard, hst, -⟩ := hq
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (hcard ▸ hn)
  exact (hst.isStrebelRingPole hp).1

/-- Biholomorphic pullback preserves `IsStrebelStratum` (pulling back `L` along `e`). -/
theorem IsStrebelStratum.pullback_diffeomorph {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [CompactSpace X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] [CompactSpace Y]
    {q : QuadraticDifferential X} {n : ℕ} {L : X → ℝ} {μ : Multiset ℕ}
    (hq : IsStrebelStratum q n L μ) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    IsStrebelStratum (q.pullback e) n (L ∘ e) μ := by
  classical
  obtain ⟨P, hPcard, hst, hμ⟩ := hq
  have hst' := hst.pullback_diffeomorph e
  refine ⟨P.map e.symm.toEquiv.toEmbedding, by simp [hPcard], hst', ?_⟩
  have hZeq : (q.pullback e).zeroFinset = q.zeroFinset.map e.symm.toEquiv.toEmbedding := by
    ext y
    rw [QuadraticDifferential.mem_zeroFinset_iff hst'.meromorphicAt hst'.order_ne_top,
      Finset.mem_map]
    have hord : (q.pullback e).order y = q.order (e y) := by
      rw [QuadraticDifferential.order_pullback (hst.meromorphicAt _)
        (Eventually.of_forall fun u ↦ e.contMDiff.mdifferentiable (by simp) u)
        (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
        QuadraticDifferential.localMultiplicity_diffeomorph]; simp
    constructor
    · intro hy
      exact ⟨e y, (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt
        hst.order_ne_top).mpr (hord ▸ hy), e.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      rw [hord]
      simpa using (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt
        hst.order_ne_top).mp hz
  have hcoeff : ∀ z : X,
      WeilDivisor.coeff (q.pullback e).divisor (e.symm z) = WeilDivisor.coeff q.divisor z := by
    intro z
    have hord : (q.pullback e).order (e.symm z) = q.order z := by
      rw [QuadraticDifferential.order_pullback (hst.meromorphicAt _)
        (Eventually.of_forall fun u ↦ e.contMDiff.mdifferentiable (by simp) u)
        (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
        QuadraticDifferential.localMultiplicity_diffeomorph]; simp
    rw [QuadraticDifferential.coeff_divisor hst'.meromorphicAt,
      QuadraticDifferential.coeff_divisor hst.meromorphicAt, hord]
  rw [← hμ, QuadraticDifferential.zeroOrders_def, QuadraticDifferential.zeroOrders_def, hZeq,
    Finset.map_val, Multiset.map_map]
  congr 1
  ext z
  simp [hcoeff z]

/-- Biholomorphic pullback preserves `IsConstStrebelStratum`. -/
theorem IsConstStrebelStratum.pullback_diffeomorph {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [CompactSpace X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] [CompactSpace Y]
    {q : QuadraticDifferential X} {n : ℕ} {L : ℝ} {μ : Multiset ℕ}
    (hq : IsConstStrebelStratum q n L μ) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    IsConstStrebelStratum (q.pullback e) n L μ :=
  IsStrebelStratum.pullback_diffeomorph hq e

end GeneralStrata

/-- A quadratic differential `q` on `OnePoint ℂ` is a **constant-circumference simple-zero
Strebel differential** with `n` poles and circumference `L` when it is Strebel on an `n`-element
pole set with constant circumference `L` and has `2 * n - 4` distinct zeros (all necessarily
simple when `2 ≤ n`). -/
@[expose] def IsConstSimpleZeroStrebel (q : QuadraticDifferential (OnePoint ℂ)) (n : ℕ) (L : ℝ) :
    Prop :=
  ∃ P : Finset (OnePoint ℂ), P.card = n ∧ q.IsStrebelOn P (fun _ ↦ L) ∧
    {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z}.ncard = 2 * n - 4

/-- Definitional characterization of `IsConstSimpleZeroStrebel`. -/
theorem isConstSimpleZeroStrebel_iff {q : QuadraticDifferential (OnePoint ℂ)} {n : ℕ} {L : ℝ} :
    IsConstSimpleZeroStrebel q n L ↔
      ∃ P : Finset (OnePoint ℂ), P.card = n ∧ q.IsStrebelOn P (fun _ ↦ L) ∧
        {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z}.ncard = 2 * n - 4 := Iff.rfl

/-- A quadratic differential `q` on `OnePoint ℂ` is a **constant-circumference uniform-zero
Strebel differential** with `n` poles, circumference `L`, and `k` zeros each of order `m`. -/
@[expose] def IsConstUniformZeroStrebel (q : QuadraticDifferential (OnePoint ℂ))
    (n : ℕ) (L : ℝ) (k m : ℕ) : Prop :=
  ∃ P : Finset (OnePoint ℂ), P.card = n ∧ q.IsStrebelOn P (fun _ ↦ L) ∧
    {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z}.ncard = k ∧
    ∀ z : OnePoint ℂ, (0 : WithTop ℤ) < q.order z → q.order z = (m : ℤ)

/-- Definitional characterization of `IsConstUniformZeroStrebel`. -/
theorem isConstUniformZeroStrebel_iff {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} {k m : ℕ} :
    IsConstUniformZeroStrebel q n L k m ↔
      ∃ P : Finset (OnePoint ℂ), P.card = n ∧ q.IsStrebelOn P (fun _ ↦ L) ∧
        {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z}.ncard = k ∧
        ∀ z : OnePoint ℂ, (0 : WithTop ℤ) < q.order z → q.order z = (m : ℤ) := Iff.rfl

/-- Every constant-circumference simple-zero Strebel differential (`0 < n`) is Strebel. -/
theorem IsConstSimpleZeroStrebel.isStrebel {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} (hn : 0 < n) (hq : IsConstSimpleZeroStrebel q n L) : q.IsStrebel := by
  obtain ⟨P, hcard, hst, -⟩ := hq
  exact ⟨P, fun _ ↦ L, Finset.card_pos.mp (hcard ▸ hn), hst⟩

/-- Every constant-circumference uniform-zero Strebel differential (`0 < n`) is Strebel. -/
theorem IsConstUniformZeroStrebel.isStrebel {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} {k m : ℕ} (hn : 0 < n) (hq : IsConstUniformZeroStrebel q n L k m) :
    q.IsStrebel := by
  obtain ⟨P, hcard, hst, -, -⟩ := hq
  exact ⟨P, fun _ ↦ L, Finset.card_pos.mp (hcard ▸ hn), hst⟩

/-- Every zero of a constant-circumference simple-zero Strebel differential (`2 ≤ n`) has order
`1`. -/
theorem IsConstSimpleZeroStrebel.order_eq_one {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} (hn : 2 ≤ n) (hq : IsConstSimpleZeroStrebel q n L)
    {z : OnePoint ℂ} (hz : (0 : WithTop ℤ) < q.order z) : q.order z = (1 : ℤ) := by
  classical
  obtain ⟨P, hPcard, hst, hZcard⟩ := hq
  have hm := hst.meromorphicAt
  have hnt := hst.order_ne_top
  have hPeq : q.poleFinset = P := hst.poleFinset_eq
  have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
      {x : OnePoint ℂ | (0 : WithTop ℤ) < q.order x} := by
    ext x; simp [QuadraticDifferential.mem_zeroFinset_iff hm hnt]
  have hZfin : q.zeroFinset.card = 2 * n - 4 := by
    rw [← ncard_coe_finset, hZset]; exact hZcard
  have hdeg := QuadraticDifferential.degree_divisor_sphere hm hnt
  have hdeg_sum : WeilDivisor.degree q.divisor =
      ∑ x ∈ q.divisor.support, WeilDivisor.coeff q.divisor x := rfl
  rw [hdeg_sum, q.support_divisor_eq_poleFinset_union_zeroFinset,
    Finset.sum_union q.disjoint_poleFinset_zeroFinset] at hdeg
  have hsumP : ∑ p ∈ q.poleFinset, WeilDivisor.coeff q.divisor p = -2 * (n : ℤ) := by
    have h2 : ∀ p ∈ q.poleFinset, WeilDivisor.coeff q.divisor p = -2 := fun p hp ↦ by
      rw [QuadraticDifferential.coeff_divisor hm,
        (hst.isStrebelRingPole (hPeq ▸ hp)).2.2.1]; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hPeq, hPcard, nsmul_eq_mul]; ring
  have hsumZ : ∑ x ∈ q.zeroFinset, WeilDivisor.coeff q.divisor x = (2 * n - 4 : ℕ) := by
    omega
  have hz_mem : z ∈ q.zeroFinset := (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mpr hz
  have hz_pos : 0 < WeilDivisor.coeff q.divisor z := by
    rw [QuadraticDifferential.coeff_divisor hm]
    exact WithTop.coe_lt_coe.mp (WithTop.coe_untop₀_of_ne_top (hnt z) ▸ hz)
  have hcoeff1 : WeilDivisor.coeff q.divisor z = 1 := by
    by_contra hne1
    have hlt : ((2 * n - 4 : ℕ) : ℤ) < ∑ x ∈ q.zeroFinset, WeilDivisor.coeff q.divisor x := by
      calc ((2 * n - 4 : ℕ) : ℤ) = ∑ _x ∈ q.zeroFinset, (1 : ℤ) := by
            rw [Finset.sum_const, hZfin, nsmul_eq_mul, mul_one]
        _ < ∑ x ∈ q.zeroFinset, WeilDivisor.coeff q.divisor x := Finset.sum_lt_sum
            (fun x hx ↦ by
              have hxpos : 0 < WeilDivisor.coeff q.divisor x := by
                rw [QuadraticDifferential.coeff_divisor hm]
                exact WithTop.coe_lt_coe.mp (WithTop.coe_untop₀_of_ne_top (hnt x) ▸
                  (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hx)
              omega)
            ⟨z, hz_mem, by omega⟩
    omega
  rw [← QuadraticDifferential.coe_coeff_divisor hm (hnt z), hcoeff1]

/-- Any `IsConstSimpleZeroStrebel q n L` (`2 ≤ n`) lies in `IsConstStrebelStratum q n L
(Multiset.replicate (2 * n - 4) 1)`. -/
theorem IsConstSimpleZeroStrebel.isConstStrebelStratum {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} (hn : 2 ≤ n) (hq : IsConstSimpleZeroStrebel q n L) :
    IsConstStrebelStratum q n L (Multiset.replicate (2 * n - 4) 1) := by
  obtain ⟨P, hPcard, hst, hZcard⟩ := hq
  have hm := hst.meromorphicAt
  have hnt := hst.order_ne_top
  refine ⟨P, hPcard, hst, ?_⟩
  have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
      {x : OnePoint ℂ | (0 : WithTop ℤ) < q.order x} := by
    ext x; simp [QuadraticDifferential.mem_zeroFinset_iff hm hnt]
  have hZfin : q.zeroFinset.card = 2 * n - 4 := by
    rw [← ncard_coe_finset, hZset]; exact hZcard
  rw [QuadraticDifferential.zeroOrders_def]
  have hmap : q.zeroFinset.val.map (fun z ↦ (WeilDivisor.coeff q.divisor z).toNat) =
      q.zeroFinset.val.map (fun _ ↦ 1) := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    have hzpos : (0 : WithTop ℤ) < q.order z :=
      (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hz
    have h1 := IsConstSimpleZeroStrebel.order_eq_one hn ⟨P, hPcard, hst, hZcard⟩ hzpos
    rw [QuadraticDifferential.coeff_divisor hm, h1]; rfl
  rw [hmap, Multiset.map_const', Finset.card_val, hZfin]

/-- Any `IsConstUniformZeroStrebel q n L k m` lies in `IsConstStrebelStratum q n L
(Multiset.replicate k m)`. -/
theorem IsConstUniformZeroStrebel.isConstStrebelStratum {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} {k m : ℕ} (hq : IsConstUniformZeroStrebel q n L k m) :
    IsConstStrebelStratum q n L (Multiset.replicate k m) := by
  obtain ⟨P, hPcard, hst, hZcard, hordm⟩ := hq
  have hm := hst.meromorphicAt
  have hnt := hst.order_ne_top
  refine ⟨P, hPcard, hst, ?_⟩
  have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
      {x : OnePoint ℂ | (0 : WithTop ℤ) < q.order x} := by
    ext x; simp [QuadraticDifferential.mem_zeroFinset_iff hm hnt]
  have hZfin : q.zeroFinset.card = k := by
    rw [← ncard_coe_finset, hZset]; exact hZcard
  rw [QuadraticDifferential.zeroOrders_def]
  have hmap : q.zeroFinset.val.map (fun z ↦ (WeilDivisor.coeff q.divisor z).toNat) =
      q.zeroFinset.val.map (fun _ ↦ m) := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    have hzpos : (0 : WithTop ℤ) < q.order z :=
      (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hz
    have hm_z := hordm z hzpos
    rw [QuadraticDifferential.coeff_divisor hm, hm_z]; rfl
  rw [hmap, Multiset.map_const', Finset.card_val, hZfin]

/-- On any unit-circumference simple-zero Strebel differential (`2 ≤ n`),
`strebelConeDivisorOf q` simplifies to `fourThreePiDivisor q.zeroFinset`. -/
theorem IsConstSimpleZeroStrebel.strebelConeDivisorOf_eq_fourThreePiDivisor
    {q : QuadraticDifferential (OnePoint ℂ)} {n : ℕ} (hn : 2 ≤ n)
    (hq : IsConstSimpleZeroStrebel q n 1) :
    strebelConeDivisorOf q = fourThreePiDivisor q.zeroFinset := by
  have ⟨P, _, hst, _⟩ := hq
  have hm := hst.meromorphicAt
  have hnt := hst.order_ne_top
  rw [strebelConeDivisorOf_eq_strebelConeDivisor]
  refine strebelConeDivisor_eq_fourThreePiDivisor (fun p hp ↦ ?_) (fun z hz ↦ ?_)
  · exact QuadraticDifferential.strebelCircumference_eq_of_isStrebelRingPole
      (hst.isStrebelRingPole (hst.poleFinset_eq ▸ hp))
  · have h1 := hq.order_eq_one hn ((QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hz)
    rw [QuadraticDifferential.coeff_divisor hm, h1]; rfl

/-- Biholomorphic pullback preserves `IsConstSimpleZeroStrebel`. -/
theorem IsConstSimpleZeroStrebel.pullback_diffeomorph {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} (hq : IsConstSimpleZeroStrebel q n L)
    (e : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    IsConstSimpleZeroStrebel (q.pullback e) n L := by
  obtain ⟨P, hPcard, hst, hZcard⟩ := hq
  refine ⟨P.map e.symm.toEquiv.toEmbedding, by simp [hPcard],
    hst.pullback_diffeomorph e, ?_⟩
  have hset : {z : OnePoint ℂ | (0 : WithTop ℤ) < (q.pullback e).order z} =
      e.toEquiv ⁻¹' {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z} := by
    ext z; simp only [mem_ofPred_eq, mem_preimage, Diffeomorph.coe_toEquiv]
    rw [QuadraticDifferential.order_pullback (hst.meromorphicAt _)
      (Eventually.of_forall fun u ↦ e.contMDiff.mdifferentiable (by simp) u)
      (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
      QuadraticDifferential.localMultiplicity_diffeomorph]; simp
  rw [hset, ← ncard_image_of_injective _ e.injective, image_preimage_eq _ e.surjective]
  exact hZcard

/-- Möbius pullback preserves `IsConstSimpleZeroStrebel`. -/
theorem IsConstSimpleZeroStrebel.pullback_mobiusDiffeomorph
    {q : QuadraticDifferential (OnePoint ℂ)} {n : ℕ} {L : ℝ} (hq : IsConstSimpleZeroStrebel q n L)
    (g : GL (Fin 2) ℂ) : IsConstSimpleZeroStrebel (q.pullback (mobiusDiffeomorph g)) n L :=
  hq.pullback_diffeomorph (mobiusDiffeomorph g)

/-- Biholomorphic pullback preserves `IsConstUniformZeroStrebel`. -/
theorem IsConstUniformZeroStrebel.pullback_diffeomorph {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} {k m : ℕ} (hq : IsConstUniformZeroStrebel q n L k m)
    (e : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    IsConstUniformZeroStrebel (q.pullback e) n L k m := by
  obtain ⟨P, hPcard, hst, hZcard, hordm⟩ := hq
  have hord_pb : ∀ z : OnePoint ℂ, (q.pullback e).order z = q.order (e z) := fun z ↦ by
    rw [QuadraticDifferential.order_pullback (hst.meromorphicAt _)
      (Eventually.of_forall fun u ↦ e.contMDiff.mdifferentiable (by simp) u)
      (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
      QuadraticDifferential.localMultiplicity_diffeomorph]; simp
  refine ⟨P.map e.symm.toEquiv.toEmbedding, by simp [hPcard],
    hst.pullback_diffeomorph e, ?_, fun z hz ↦ ?_⟩
  · have hset : {z : OnePoint ℂ | (0 : WithTop ℤ) < (q.pullback e).order z} =
        e.toEquiv ⁻¹' {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z} := by
      ext z; simp [hord_pb]
    rw [hset, ← ncard_image_of_injective _ e.injective, image_preimage_eq _ e.surjective]
    exact hZcard
  · rw [hord_pb] at hz ⊢; exact hordm _ hz

/-- Möbius pullback preserves `IsConstUniformZeroStrebel`. -/
theorem IsConstUniformZeroStrebel.pullback_mobiusDiffeomorph
    {q : QuadraticDifferential (OnePoint ℂ)} {n : ℕ} {L : ℝ} {k m : ℕ}
    (hq : IsConstUniformZeroStrebel q n L k m) (g : GL (Fin 2) ℂ) :
    IsConstUniformZeroStrebel (q.pullback (mobiusDiffeomorph g)) n L k m :=
  hq.pullback_diffeomorph (mobiusDiffeomorph g)

/-- Nonpositive circumference obstruction for `IsConstSimpleZeroStrebel`. -/
theorem not_isConstSimpleZeroStrebel_of_nonpos {q : QuadraticDifferential (OnePoint ℂ)}
    {n : ℕ} {L : ℝ} (hn : 0 < n) (hL : L ≤ 0) : ¬ IsConstSimpleZeroStrebel q n L := by
  rintro ⟨P, hcard, hst, -⟩
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (hcard ▸ hn)
  exact not_lt_of_ge hL (hst.isStrebelRingPole hp).1

/-- A quadratic differential `q` on `OnePoint ℂ` is a **unit-circumference four-simple-zero
Strebel differential** when it is Strebel on a `4`-element pole set with constant unit
circumference `1` and has `4` distinct zeros (necessarily all simple by `deg div(q) = -4`). -/
abbrev IsUnitFourSimpleZeroStrebel (q : QuadraticDifferential (OnePoint ℂ)) : Prop :=
  IsConstSimpleZeroStrebel q 4 1

/-- Definitional characterization of `IsUnitFourSimpleZeroStrebel`. -/
@[grind =]
theorem isUnitFourSimpleZeroStrebel_iff {q : QuadraticDifferential (OnePoint ℂ)} :
    IsUnitFourSimpleZeroStrebel q ↔
      ∃ P : Finset (OnePoint ℂ), P.card = 4 ∧ q.IsStrebelOn P (fun _ ↦ 1) ∧
        {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z}.ncard = 4 := Iff.rfl

/-- A quadratic differential `q` on `OnePoint ℂ` is a **unit-circumference two-double-zero
Strebel differential** when it is Strebel on a `4`-element pole set with constant unit
circumference `1` and has `2` distinct zeros, each of order `2`. -/
abbrev IsUnitTwoDoubleZeroStrebel (q : QuadraticDifferential (OnePoint ℂ)) : Prop :=
  IsConstUniformZeroStrebel q 4 1 2 2

/-- Definitional characterization of `IsUnitTwoDoubleZeroStrebel`. -/
@[grind =]
theorem isUnitTwoDoubleZeroStrebel_iff {q : QuadraticDifferential (OnePoint ℂ)} :
    IsUnitTwoDoubleZeroStrebel q ↔
      ∃ P : Finset (OnePoint ℂ), P.card = 4 ∧ q.IsStrebelOn P (fun _ ↦ 1) ∧
        {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z}.ncard = 2 ∧
        ∀ z : OnePoint ℂ, (0 : WithTop ℤ) < q.order z → q.order z = (2 : ℤ) := Iff.rfl

/-- Every unit-circumference four-simple-zero Strebel differential is a Strebel differential. -/
theorem IsUnitFourSimpleZeroStrebel.isStrebel {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : IsUnitFourSimpleZeroStrebel q) : q.IsStrebel :=
  IsConstSimpleZeroStrebel.isStrebel (by norm_num) hq

/-- Every unit-circumference two-double-zero Strebel differential is a Strebel differential. -/
theorem IsUnitTwoDoubleZeroStrebel.isStrebel {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : IsUnitTwoDoubleZeroStrebel q) : q.IsStrebel :=
  IsConstUniformZeroStrebel.isStrebel (by norm_num) hq

/-- Every zero of a unit-circumference four-simple-zero Strebel differential has order `1`. -/
theorem IsUnitFourSimpleZeroStrebel.order_eq_one {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : IsUnitFourSimpleZeroStrebel q) {z : OnePoint ℂ} (hz : (0 : WithTop ℤ) < q.order z) :
    q.order z = (1 : ℤ) :=
  IsConstSimpleZeroStrebel.order_eq_one (by norm_num) hq hz

/-- On any unit-circumference four-simple-zero Strebel differential, `strebelConeDivisorOf q`
simplifies to `fourThreePiDivisor q.zeroFinset`. -/
theorem strebelConeDivisorOf_eq_fourThreePiDivisor {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : IsUnitFourSimpleZeroStrebel q) :
    strebelConeDivisorOf q = fourThreePiDivisor q.zeroFinset :=
  IsConstSimpleZeroStrebel.strebelConeDivisorOf_eq_fourThreePiDivisor (by norm_num) hq

/-- Möbius pullback preserves `IsUnitFourSimpleZeroStrebel`. -/
theorem IsUnitFourSimpleZeroStrebel.pullback_mobiusDiffeomorph
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q)
    (g : GL (Fin 2) ℂ) : IsUnitFourSimpleZeroStrebel (q.pullback (mobiusDiffeomorph g)) :=
  IsConstSimpleZeroStrebel.pullback_mobiusDiffeomorph hq g

/-- Möbius pullback preserves `IsUnitTwoDoubleZeroStrebel`. -/
theorem IsUnitTwoDoubleZeroStrebel.pullback_mobiusDiffeomorph
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitTwoDoubleZeroStrebel q)
    (g : GL (Fin 2) ℂ) : IsUnitTwoDoubleZeroStrebel (q.pullback (mobiusDiffeomorph g)) :=
  IsConstUniformZeroStrebel.pullback_mobiusDiffeomorph hq g

/-! ### 3. Four-pole harmonic Strebel witness `fourPoleQuadDiff (-1) 0` -/

private lemma re_one_add_div_one_sub_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hden : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := (sub_eq_zero.mp h).symm
    subst this; norm_num at hw
  rw [Complex.div_re, ← add_div]
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hnum]
  exact div_pos (by nlinarith [norm_nonneg w]) (Complex.normSq_pos.mpr hden)

private lemma mem_slitPlane_one_add_div_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    (1 + w) / (1 - w) ∈ Complex.slitPlane :=
  Or.inl (re_one_add_div_one_sub_pos hw)

private def harmonicSqrt (w : ℂ) : ℂ :=
  Complex.exp (Complex.log ((1 + w) / (1 - w)) / 2)

private lemma harmonicSqrt_sq {w : ℂ} (hw : ‖w‖ < 1) :
    (harmonicSqrt w) ^ 2 = (1 + w) / (1 - w) := by
  rw [harmonicSqrt, ← Complex.exp_natCast_mul]
  have h2 : (2 : ℕ) * (Complex.log ((1 + w) / (1 - w)) / 2) = Complex.log ((1 + w) / (1 - w)) := by
    push_cast; ring
  rw [h2, Complex.exp_log (Complex.slitPlane_ne_zero (mem_slitPlane_one_add_div_one_sub hw))]

private lemma harmonicSqrt_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (harmonicSqrt w).re := by
  rw [harmonicSqrt, Complex.exp_re]
  set v := (1 + w) / (1 - w)
  have hre : 0 < v.re := re_one_add_div_one_sub_pos hw
  have hneg : -Real.pi < v.arg := Complex.neg_pi_lt_arg v
  have hle : v.arg ≤ Real.pi := Complex.arg_le_pi v
  have hne : v.arg ≠ Real.pi := fun h ↦ by
    have := (Complex.arg_eq_pi_iff.mp h).1; linarith
  have hlt : v.arg < Real.pi := lt_of_le_of_ne hle hne
  have hhalf : (Complex.log v / 2).im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Complex.div_ofNat_im, Complex.log_im]; exact ⟨by linarith, by linarith⟩
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hhalf)

private lemma harmonicSqrt_sq_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < ((harmonicSqrt w) ^ 2).re := by
  rw [harmonicSqrt_sq hw]; exact re_one_add_div_one_sub_pos hw

private lemma hasDerivAt_harmonicSqrt {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt harmonicSqrt (harmonicSqrt w / (1 - w ^ 2)) w := by
  have h1m : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hw
  have h1p : 1 + w ≠ 0 := fun h ↦ by
    have : w = -1 := by linear_combination h
    subst this; norm_num at hw
  have hq : HasDerivAt (fun z : ℂ ↦ (1 + z) / (1 - z)) (2 / (1 - w) ^ 2) w := by
    refine (((hasDerivAt_id' w).const_add 1).div
      ((hasDerivAt_id' w).const_sub 1) h1m).congr_deriv ?_
    field_simp [h1m]; ring
  have hlog := hq.clog (mem_slitPlane_one_add_div_one_sub hw)
  have hexp := (hlog.div_const 2).cexp
  refine hexp.congr_deriv ?_
  change harmonicSqrt w * (2 / (1 - w) ^ 2 / ((1 + w) / (1 - w)) / 2) = harmonicSqrt w / (1 - w ^ 2)
  have hfac : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
  rw [hfac]; field_simp [h1m, h1p]

private lemma harmonicSqrt_zero : harmonicSqrt 0 = 1 := by
  simp [harmonicSqrt]

private def harmonicGL : GL (Fin 2) ℂ :=
  mkGL2 Complex.I Complex.I 1 (-1) (by
    intro h
    have him := congrArg Complex.im h
    simp at him; norm_num at him)

private lemma harmonicGL_smul_coe {u : ℂ} (hu : u ≠ 1) :
    harmonicGL • (u : OnePoint ℂ) = (((Complex.I * (u + 1) / (u - 1)) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  have hden : (harmonicGL : GL (Fin 2) ℂ) 1 0 * u + (harmonicGL : GL (Fin 2) ℂ) 1 1 ≠ 0 := by
    simpa [harmonicGL, ← sub_eq_add_neg] using sub_ne_zero.mpr hu
  rw [ite_eq_right hden]; congr 1
  change (Complex.I * u + Complex.I) / (1 * u + -1) = Complex.I * (u + 1) / (u - 1)
  rw [← sub_eq_add_neg]; ring

private lemma harmonicGL_smul_one : harmonicGL • ((1 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [OnePoint.smul_some_eq_ite]
  have hden : (harmonicGL : GL (Fin 2) ℂ) 1 0 * 1 + (harmonicGL : GL (Fin 2) ℂ) 1 1 = 0 := by
    simp [harmonicGL]
  rw [ite_eq_left hden]

private lemma harmonicGL_smul_neg_one :
    harmonicGL • ((-1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [harmonicGL_smul_coe (by norm_num)]; congr 1; ring

private lemma harmonicGL_smul_I :
    harmonicGL • ((Complex.I : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  rw [harmonicGL_smul_coe (by intro h; have := congrArg Complex.im h; simp at this)]
  congr 1
  have hne : Complex.I - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  rw [div_eq_iff hne, mul_add, Complex.I_mul_I]; ring

private lemma harmonicGL_smul_neg_I :
    harmonicGL • ((-Complex.I : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
  rw [harmonicGL_smul_coe (by intro h; have := congrArg Complex.im h; simp at this)]
  congr 1
  have hne : -Complex.I - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  rw [div_eq_iff hne, mul_add, mul_neg, Complex.I_mul_I]; ring

private lemma coeff_pullback_harmonicGL {u : ℂ} (hu1 : u ≠ 1) (hum1 : u ≠ -1)
    (huI : u ≠ Complex.I) (hunI : u ≠ -Complex.I) :
    ((fourPoleQuadDiff (-1) 0).pullback (mobiusDiffeomorph harmonicGL)).coeff affineChart u =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) * (4 * u / (u ^ 4 - 1)) ^ 2 := by
  have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hu_add : u + 1 ≠ 0 := fun h ↦ hum1 (by linear_combination h)
  have hu_sI : u - Complex.I ≠ 0 := sub_ne_zero.mpr huI
  have hu_aI : u + Complex.I ≠ 0 := fun h ↦ hunI (by linear_combination h)
  have hpb := (fourPoleQuadDiff (-1) 0).coeff_pullback (φ := mobiusDiffeomorph harmonicGL)
    (x := (u : OnePoint ℂ)) affineChart_mem_maxAtlas affineChart_mem_maxAtlas (by simp)
    (by rw [mobiusDiffeomorph_apply, harmonicGL_smul_coe hu1]; simp)
    ((mobiusDiffeomorph harmonicGL).contMDiff.mdifferentiable (by simp) _)
  rw [OnePoint.affineChart_coe, mobiusDiffeomorph_apply, harmonicGL_smul_coe hu1,
    OnePoint.affineChart_coe] at hpb
  have hev : ((affineChart ∘ mobiusDiffeomorph harmonicGL) ∘ affineChart.symm) =ᶠ[𝓝 u]
      fun t : ℂ ↦ Complex.I * (t + 1) / (t - 1) := by
    filter_upwards [isOpen_ne.mem_nhds hu1] with t ht
    simp only [Function.comp_apply, OnePoint.affineChart_symm_apply, mobiusDiffeomorph_apply,
      harmonicGL_smul_coe ht, OnePoint.affineChart_coe]
  have hd : HasDerivAt (fun t : ℂ ↦ Complex.I * (t + 1) / (t - 1))
      ((-2 * Complex.I) / (u - 1) ^ 2) u := by
    refine ((((hasDerivAt_id' u).add_const 1).const_mul Complex.I).div
      ((hasDerivAt_id' u).sub_const 1) hu_sub).congr_deriv ?_
    field_simp [hu_sub]; ring
  rw [hpb, hev.deriv_eq, hd.deriv]
  set z := Complex.I * (u + 1) / (u - 1)
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hu_add) hu_sub
  have hz1 : z - 1 ≠ 0 := by
    have : z - 1 = (Complex.I - 1) * (u - Complex.I) / (u - 1) := by
      dsimp only [z]; field_simp [hu_sub]; linear_combination (-u + 1 + u) * Complex.I_sq
    rw [this]; exact div_ne_zero (mul_ne_zero (fun h ↦ by
      have := congrArg Complex.im h; simp at this) hu_sI) hu_sub
  have hzm1 : z + 1 ≠ 0 := by
    have : z + 1 = (Complex.I + 1) * (u + Complex.I) / (u - 1) := by
      dsimp only [z]; field_simp [hu_sub]; linear_combination (-1) * Complex.I_sq
    rw [this]; exact div_ne_zero (mul_ne_zero (fun h ↦ by
      have := congrArg Complex.im h; simp at this) hu_aI) hu_sub
  have hnot : (z : OnePoint ℂ) ∉ fourPoleSet (-1) := by
    rw [mem_fourPoleSet]; simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false, not_or]
    exact ⟨hz0, sub_ne_zero.mp hz1, fun h ↦ hzm1 (by linear_combination h)⟩
  rw [coeff_fourPoleQuadDiff_affineChart]
  have hnum_z : (fourPoleNumerator (-1) 0).eval z = (z ^ 2 + 1) ^ 2 := by
    rw [fourPoleNumerator_def]; simp; ring
  have h4 : u ^ 4 - 1 = (u - 1) * (u + 1) * (u - Complex.I) * (u + Complex.I) := by
    linear_combination (u ^ 2 - 1) * Complex.I_sq
  have h4ne : u ^ 4 - 1 ≠ 0 := by
    rw [h4]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu_sub hu_add) hu_sI) hu_aI
  rw [hnum_z, show z - (-1 : ℂ) = z + 1 by ring]
  have hzsq : z ^ 2 + 1 = -4 * u / (u - 1) ^ 2 := by
    dsimp only [z]; field_simp [hu_sub]; linear_combination (u + 1) ^ 2 * Complex.I_sq
  have hzz : z * (z - 1) * (z + 1) = -2 * Complex.I * (u ^ 4 - 1) / (u - 1) ^ 4 := by
    have hzsub : z ^ 2 - 1 = -2 * (u ^ 2 + 1) / (u - 1) ^ 2 := by
      dsimp only [z]; field_simp [hu_sub]; linear_combination (u + 1) ^ 2 * Complex.I_sq
    rw [show z * (z - 1) * (z + 1) = z * (z ^ 2 - 1) by ring, hzsub]
    dsimp only [z]; field_simp [hu_sub]; ring
  have hsq : (z ^ 2 + 1) ^ 2 / (z ^ 2 * (z - 1) ^ 2 * (z + 1) ^ 2) *
      ((-2 * Complex.I) / (u - 1) ^ 2) ^ 2 = (4 * u / (u ^ 4 - 1)) ^ 2 := by
    rw [show z ^ 2 * (z - 1) ^ 2 * (z + 1) ^ 2 = (z * (z - 1) * (z + 1)) ^ 2 by ring, hzsq, hzz]
    field_simp [hu_sub, h4ne, Complex.I_ne_zero]
  rw [show -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (z ^ 2 + 1) ^ 2 / (z ^ 2 * (z - 1) ^ 2 * (z + 1) ^ 2) *
      ((-2 * Complex.I) / (u - 1) ^ 2) ^ 2 =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) *
      ((z ^ 2 + 1) ^ 2 / (z ^ 2 * (z - 1) ^ 2 * (z + 1) ^ 2) *
        ((-2 * Complex.I) / (u - 1) ^ 2) ^ 2) by ring, hsq]

private def harmonicSectorSet (c : ℂ) : Set ℂ :=
  if c = 1 then {u : ℂ | 0 < (u ^ 2).re ∧ 0 < u.re}
  else if c = -1 then {u : ℂ | 0 < (u ^ 2).re ∧ u.re < 0}
  else if c = Complex.I then {u : ℂ | (u ^ 2).re < 0 ∧ 0 < u.im}
  else {u : ℂ | (u ^ 2).re < 0 ∧ u.im < 0}

private theorem isOpen_harmonicSectorSet (c : ℂ) : IsOpen (harmonicSectorSet c) := by
  dsimp only [harmonicSectorSet]; split_ifs
  · exact (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2))).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  · exact (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2))).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  · exact (isOpen_lt (Complex.continuous_re.comp (continuous_pow 2)) continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  · exact (isOpen_lt (Complex.continuous_re.comp (continuous_pow 2)) continuous_const).inter
      (isOpen_lt Complex.continuous_im continuous_const)

private theorem dense_of_mem_harmonic_sq_re_ne_zero {S : Set (OnePoint ℂ)}
    (hmem : ∀ u : ℂ, (u ^ 2).re ≠ 0 → (u : OnePoint ℂ) ∈ S) : Dense S := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]; intro x
  induction x using OnePoint.rec with
  | infty =>
    have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞) :=
      OnePoint.tendsto_coe_infty.comp <| by
        rw [coclosedCompact_eq_cocompact, Filter.hasBasis_cocompact.tendsto_right_iff]
        intro K hK
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
        obtain ⟨N, hN⟩ := exists_nat_gt R
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn hmemK ↦ ?_⟩
        have hle : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmemK
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ hmem _ ?_)
    rw [show (((n : ℝ) + 1 : ℂ) ^ 2).re = ((n : ℝ) + 1) ^ 2 by
      rw [sq, Complex.mul_re]; simp; ring]
    positivity
  | coe u =>
    let dir : ℂ := if u.re < 0 then -1 else 1
    let seq : ℕ → ℂ := fun n ↦ u + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * dir
    have ht_c : Tendsto seq atTop (𝓝 u) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * dir) atTop (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul_const dir
      simpa [seq] using tendsto_const_nhds.add h0
    refine mem_closure_of_tendsto (OnePoint.continuous_coe.continuousAt.tendsto.comp ht_c) ?_
    by_cases hu : (u ^ 2).re ≠ 0
    · filter_upwards [ht_c.eventually ((by fun_prop :
        ContinuousAt (fun z : ℂ ↦ (z ^ 2).re) u).eventually_ne hu)] with n hn
      exact hmem _ hn
    · push Not at hu
      have hsq : u.re ^ 2 = u.im ^ 2 := by rw [sq, Complex.mul_re] at hu; linarith
      refine Eventually.of_forall fun n ↦ hmem _ ?_
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hre_sq : ((seq n) ^ 2).re = (seq n).re ^ 2 - (seq n).im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      rw [hre_sq]; dsimp only [seq, dir]
      split_ifs with hneg
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.neg_re,
          Complex.one_re, Complex.ofReal_im, Complex.neg_im, Complex.one_im,
          Complex.add_im, Complex.mul_im]
        nlinarith
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.one_re,
          Complex.ofReal_im, Complex.one_im, Complex.add_im, Complex.mul_im]
        nlinarith [not_lt.mp hneg]

private theorem harmonicSector_sq (c : ℂ)
    (hc : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) {w : ℂ} (hw : ‖w‖ < 1) :
    (c * harmonicSqrt w) ^ 2 =
      if c = 1 ∨ c = -1 then (1 + w) / (1 - w) else -((1 + w) / (1 - w)) := by
  have hI_ne1 : (Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hI_nem1 : (Complex.I : ℂ) ≠ -1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hnI_ne1 : (-Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hnI_nem1 : (-Complex.I : ℂ) ≠ -1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  rw [mul_pow, harmonicSqrt_sq hw]
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [hI_ne1, hI_nem1, hnI_ne1, hnI_nem1, Complex.I_sq]

private theorem harmonicSector_chart_biholomorph (c : ℂ)
    (hc : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) :
    let U : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' harmonicSectorSet c
    let φ : ℂ → OnePoint ℂ := fun w ↦ ((c * harmonicSqrt w : ℂ) : OnePoint ℂ)
    let ψ : OnePoint ℂ → ℂ := fun x ↦
      match x with
      | ∞ => 0
      | (u : ℂ) =>
        if c = 1 ∨ c = -1 then (u ^ 2 - 1) / (u ^ 2 + 1) else (u ^ 2 + 1) / (u ^ 2 - 1)
    Set.MapsTo φ (Metric.ball 0 1) U ∧ Set.MapsTo ψ U (Metric.ball 0 1) ∧
      Set.LeftInvOn ψ φ (Metric.ball 0 1) ∧ Set.RightInvOn ψ φ U ∧
      φ 0 = (c : OnePoint ℂ) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ U := by
  intro U φ ψ
  have hI_ne1 : (Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hI_nem1 : (Complex.I : ℂ) ≠ -1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hnI_ne1 : (-Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hnI_nem1 : (-Complex.I : ℂ) ≠ -1 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hI_nenI : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp at this; norm_num at this
  have hm1_ne1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hden_ne : ∀ u ∈ harmonicSectorSet c,
      (c = 1 ∨ c = -1 → u ^ 2 + 1 ≠ 0) ∧ (¬ (c = 1 ∨ c = -1) → u ^ 2 - 1 ≠ 0) := by
    intro u hu
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [harmonicSectorSet, hm1_ne1, hI_ne1, hI_nem1, hnI_ne1, hnI_nem1,
        hI_nenI.symm, ↓reduceIte, mem_ofPred_eq] at hu
    · exact ⟨fun _ h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [hu.1],
        fun h ↦ absurd (Or.inl rfl) h⟩
    · exact ⟨fun _ h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [hu.1],
        fun h ↦ absurd (Or.inr rfl) h⟩
    · exact ⟨fun h ↦ (h.elim hI_ne1 hI_nem1).elim,
        fun _ h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [hu.1]⟩
    · exact ⟨fun h ↦ (h.elim hnI_ne1 hnI_nem1).elim,
        fun _ h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [hu.1]⟩
  have hmaps_φ : Set.MapsTo φ (Metric.ball 0 1) U := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    refine ⟨c * harmonicSqrt w, ?_, rfl⟩
    have hre := harmonicSqrt_re_pos hw
    have hsq := harmonicSqrt_sq_re_pos hw
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [harmonicSectorSet, hm1_ne1, hI_ne1, hI_nem1, hnI_ne1, hnI_nem1, hI_nenI.symm,
        mul_pow, Complex.I_sq, hre, hsq]
  have hmaps_ψ : Set.MapsTo ψ U (Metric.ball 0 1) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_ball_zero_iff]; dsimp only [ψ]
    have hdist : ∀ a : ℂ, 0 < a.re → ‖(a - 1) / (a + 1)‖ < 1 := fun a ha ↦ by
      have ha1 : a + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha1)]
      have hsq : ‖a - 1‖ ^ 2 < ‖a + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; linarith
      nlinarith [norm_nonneg (a - 1), norm_nonneg (a + 1)]
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [harmonicSectorSet, hm1_ne1, hI_ne1, hI_nem1, hnI_ne1, hnI_nem1,
        hI_nenI.symm, true_or, or_true, or_self, ↓reduceIte, mem_ofPred_eq] at hu ⊢
    · exact hdist (u ^ 2) hu.1
    · exact hdist (u ^ 2) hu.1
    · have hne : u ^ 2 - 1 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [hu.1]
      rw [show (u ^ 2 + 1) / (u ^ 2 - 1) = (-u ^ 2 - 1) / (-u ^ 2 + 1) by
        field_simp [hne, show -u ^ 2 + 1 ≠ 0 by intro h0; exact hne (by linear_combination -h0)]
        ring]
      exact hdist (-u ^ 2) (by simp [hu.1])
    · have hne : u ^ 2 - 1 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [hu.1]
      rw [show (u ^ 2 + 1) / (u ^ 2 - 1) = (-u ^ 2 - 1) / (-u ^ 2 + 1) by
        field_simp [hne, show -u ^ 2 + 1 ≠ 0 by intro h0; exact hne (by linear_combination -h0)]
        ring]
      exact hdist (-u ^ 2) (by simp [hu.1])
  have hleft : Set.LeftInvOn ψ φ (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    have h1m : 1 - w ≠ 0 := fun h ↦ by
      have : w = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hw
    dsimp only [ψ, φ]; rw [harmonicSector_sq c hc hw]
    split_ifs <;> (field_simp [h1m]; ring)
  have hright : Set.RightInvOn ψ φ U := by
    rintro _ ⟨u, hu, rfl⟩
    have hψb : ‖ψ (u : OnePoint ℂ)‖ < 1 := mem_ball_zero_iff.mp (hmaps_ψ ⟨u, hu, rfl⟩)
    have hs_re : 0 < (harmonicSqrt (ψ (u : OnePoint ℂ))).re := harmonicSqrt_re_pos hψb
    have hsq_eq : (c * harmonicSqrt (ψ (u : OnePoint ℂ))) ^ 2 = u ^ 2 := by
      rw [harmonicSector_sq c hc hψb]; dsimp only [ψ]
      split_ifs with h12
      · have hden := (hden_ne u hu).1 h12; field_simp [hden]; ring
      · have hden := (hden_ne u hu).2 h12; field_simp [hden]; ring
    refine congrArg OnePoint.some
      ((sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq).resolve_right fun hneg ↦ ?_)
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [harmonicSectorSet, hm1_ne1, hI_ne1, hI_nem1, hnI_ne1, hnI_nem1, hI_nenI.symm,
        ↓reduceIte, mem_ofPred_eq] at hu hneg
    · have := congrArg Complex.re hneg; simp at this; linarith
    · have := congrArg Complex.re hneg; simp at this; linarith
    · have := congrArg Complex.im hneg; simp at this; linarith
    · have := congrArg Complex.im hneg; simp at this; linarith
  have hφ0 : φ 0 = (c : OnePoint ℂ) := by dsimp only [φ]; rw [harmonicSqrt_zero, mul_one]
  have hφd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    have hhd : HasDerivAt (fun z : ℂ ↦ c * harmonicSqrt z)
        (c * (harmonicSqrt w / (1 - w ^ 2))) w :=
      (hasDerivAt_harmonicSqrt hw).const_mul _
    exact ((OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp w
      hhd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  have hψd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ U := by
    rintro _ ⟨u, hu, rfl⟩
    let gψ : ℂ → ℂ := fun t ↦ if c = 1 ∨ c = -1 then
      (t ^ 2 - 1) / (t ^ 2 + 1) else (t ^ 2 + 1) / (t ^ 2 - 1)
    have hev : ψ =ᶠ[𝓝 (u : OnePoint ℂ)] gψ ∘ affineChart := by
      filter_upwards [OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨u, rfl⟩] with x hx
      rcases hx with ⟨v, rfl⟩; simp [ψ, gψ]
    have hdiff_c : DifferentiableAt ℂ gψ u := by
      dsimp only [gψ]; split_ifs with h12
      · have hden := (hden_ne u hu).1 h12; fun_prop (disch := exact hden)
      · have hden := (hden_ne u hu).2 h12; fun_prop (disch := exact hden)
    have hmd_af : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart : OnePoint ℂ → ℂ) (u : OnePoint ℂ) :=
      mdifferentiableAt_atlas (Or.inl rfl) (by simp)
    have hdiff_c' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) gψ (affineChart (u : OnePoint ℂ)) := by
      simpa using hdiff_c.mdifferentiableAt
    exact ((hdiff_c'.comp (u : OnePoint ℂ) hmd_af).congr_of_eventuallyEq
      hev).mdifferentiableWithinAt
  exact ⟨hmaps_φ, hmaps_ψ, hleft, hright, hφ0, hφd, hψd⟩

private theorem harmonicSector_chart_pullback (c : ℂ)
    (hc : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    let qH := (fourPoleQuadDiff (-1) 0).pullback (mobiusDiffeomorph harmonicGL)
    let φ : ℂ → OnePoint ℂ := fun z ↦ ((c * harmonicSqrt z : ℂ) : OnePoint ℂ)
    (qH.pullback φ).coeff (OpenPartialHomeomorph.refl ℂ) w =
      -(((1 : ℝ) : ℂ) / (2 * Real.pi)) ^ 2 / w ^ 2 := by
  intro qH φ
  have hwb : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hw0' : w ≠ 0 := hw.2
  have h1m : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hwb
  have h1p : 1 + w ≠ 0 := fun h ↦ by
    have : w = -1 := by linear_combination h
    subst this; norm_num at hwb
  set u := c * harmonicSqrt w
  have hu4 : u ^ 4 - 1 = 4 * w / (1 - w) ^ 2 := by
    have hsq : (u ^ 2) ^ 2 = ((1 + w) / (1 - w)) ^ 2 := by
      dsimp only [u]; rw [harmonicSector_sq c hc hwb]; split_ifs <;> ring
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hsq]; field_simp [h1m]; ring
  have hu4_ne : u ^ 4 - 1 ≠ 0 := by
    rw [hu4]; exact div_ne_zero (mul_ne_zero (by norm_num) hw0') (pow_ne_zero 2 h1m)
  have hu_ne1 : u ≠ 1 := fun h ↦ hu4_ne (by rw [h]; ring)
  have hu_nem1 : u ≠ -1 := fun h ↦ hu4_ne (by rw [h]; ring)
  have hu_neI : u ≠ Complex.I := fun h ↦ hu4_ne (by rw [h]; simp)
  have hu_nenI : u ≠ -Complex.I := fun h ↦ hu4_ne (by
    rw [h]; linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq)
  have hφd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ w :=
    (harmonicSector_chart_biholomorph c hc).2.2.2.2.2.1.mdifferentiableAt
      (Metric.isOpen_ball.mem_nhds hw.1)
  have hpb := qH.coeff_pullback (φ := φ) (x := w) (e := OpenPartialHomeomorph.refl ℂ)
    (d := affineChart) (chart_mem_maximalAtlas w) affineChart_mem_maxAtlas (mem_univ w)
    (by simp [φ]) hφd
  rw [OpenPartialHomeomorph.refl_apply, id_eq] at hpb
  have hcomp_eq : (affineChart ∘ φ) ∘ (OpenPartialHomeomorph.refl ℂ).symm =
      fun z : ℂ ↦ c * harmonicSqrt z := funext fun z ↦ by simp [φ]
  rw [hpb, hcomp_eq, ((hasDerivAt_harmonicSqrt hwb).const_mul c).deriv,
    show affineChart (φ w) = u by simp [φ, u],
    coeff_pullback_harmonicGL hu_ne1 hu_nem1 hu_neI hu_nenI, hu4]
  have hprod : (4 * u / (4 * w / (1 - w) ^ 2)) ^ 2 *
      (c * (harmonicSqrt w / (1 - w ^ 2))) ^ 2 = 1 / w ^ 2 := by
    have h4s : u ^ 4 = ((1 + w) / (1 - w)) ^ 2 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, harmonicSector_sq c hc hwb]; split_ifs <;> ring
    have hmul : (u * (c * harmonicSqrt w)) ^ 2 = ((1 + w) / (1 - w)) ^ 2 := by
      dsimp only [u]; rw [← sq, ← pow_mul]; exact h4s
    have hfac : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
    rw [show (4 * u / (4 * w / (1 - w) ^ 2)) ^ 2 *
        (c * (harmonicSqrt w / (1 - w ^ 2))) ^ 2 =
        (u * (c * harmonicSqrt w)) ^ 2 * ((1 - w) ^ 2) ^ 2 /
          (w ^ 2 * (1 - w ^ 2) ^ 2) by
          field_simp [hw0', h1m, h1p, hfac], hmul, hfac]
    field_simp [hw0', h1m, h1p]
  rw [mul_assoc, hprod]; simp only [Complex.ofReal_one]; ring

private theorem isStrebelOn_pullback_harmonicGL :
    let qH := (fourPoleQuadDiff (-1) 0).pullback (mobiusDiffeomorph harmonicGL)
    let PH : Finset (OnePoint ℂ) := by
      classical exact {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ),
        ((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)}
    qH.IsStrebelOn PH (fun _ ↦ 1) := by
  classical
  intro qH PH
  have hw0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hw1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hmap_iff : ∀ x : OnePoint ℂ, harmonicGL • x ∈ fourPoleSet (-1) ↔ x ∈ PH := fun x ↦ by
    have heq : ∀ y : OnePoint ℂ, harmonicGL • x = harmonicGL • y ↔ x = y := fun y ↦
      (mobiusDiffeomorph harmonicGL).injective.eq_iff
    simp only [PH, Finset.mem_insert, Finset.mem_singleton, mem_fourPoleSet]
    constructor
    · rintro (h | h | h | h)
      · right; left; exact (heq _).mp (h.trans harmonicGL_smul_neg_one.symm)
      · right; right; left; exact (heq _).mp (h.trans harmonicGL_smul_I.symm)
      · right; right; right; exact (heq _).mp (h.trans harmonicGL_smul_neg_I.symm)
      · left; exact (heq _).mp (h.trans harmonicGL_smul_one.symm)
    · rintro (rfl | rfl | rfl | rfl)
      · right; right; right; exact harmonicGL_smul_one
      · left; exact harmonicGL_smul_neg_one
      · right; left; exact harmonicGL_smul_I
      · right; right; left; exact harmonicGL_smul_neg_I
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (mobiusDiffeomorph harmonicGL) :=
    (mobiusDiffeomorph harmonicGL).contMDiff.mdifferentiable (by simp)
  refine ⟨fun x ↦ (meromorphicAt_fourPoleQuadDiff (-1) 0 _).pullback
      (Eventually.of_forall fun u ↦ hmd u), fun x hx ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · have hnot : mobiusDiffeomorph harmonicGL x ∉ fourPoleSet (-1) := fun hm ↦
      hx ((hmap_iff x).mp hm)
    have hf : ∀ᶠ u in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (mobiusDiffeomorph harmonicGL) u :=
      Eventually.of_forall fun u ↦ hmd u
    have hg := analyticAt_chartAt_comp_comp_chartAt_symm hf
    have hq' : AnalyticAt ℂ ((fourPoleQuadDiff (-1) 0).coeff
        (chartAt ℂ (mobiusDiffeomorph harmonicGL x)))
        (((chartAt ℂ (mobiusDiffeomorph harmonicGL x) ∘ mobiusDiffeomorph harmonicGL) ∘
          (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
      simpa only [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using
        (QuadraticDifferential.holomorphicAt_def _ _).mp
          (holomorphicAt_fourPoleQuadDiff_of_notMem (-1) 0 hnot)
    rw [QuadraticDifferential.holomorphicAt_def]
    exact ((hq'.comp hg).mul (hg.deriv.pow 2)).congr
      ((fourPoleQuadDiff (-1) 0).coeff_pullback_eventuallyEq hf).symm
  · have hpb := (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 0
      ((hmap_iff p).mpr hp)).pullback (φ := mobiusDiffeomorph harmonicGL)
      (Eventually.of_forall fun u ↦ hmd u)
      (QuadraticDifferential.not_eventuallyConst_diffeomorph (mobiusDiffeomorph harmonicGL) p)
    rwa [QuadraticDifferential.localMultiplicity_diffeomorph (mobiusDiffeomorph harmonicGL) p,
      Nat.cast_one, one_mul] at hpb
  · exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp only [qH, QuadraticDifferential.pullback_apply, mobiusDiffeomorph_apply,
        fourPoleQuadDiff_apply_eq_zero ((hmap_iff p).mpr hp)]; rfl
  · let rotFactor (p : PH) : ℂ :=
      if p.val = ((1 : ℂ) : OnePoint ℂ) then 1
      else if p.val = ((-1 : ℂ) : OnePoint ℂ) then -1
      else if p.val = ((Complex.I : ℂ) : OnePoint ℂ) then Complex.I
      else -Complex.I
    let U : PH → Set (OnePoint ℂ) := fun p ↦
      ((↑) : ℂ → OnePoint ℂ) '' harmonicSectorSet (rotFactor p)
    let φ : PH → ℂ → OnePoint ℂ := fun p w ↦ ((rotFactor p * harmonicSqrt w : ℂ) : OnePoint ℂ)
    let ψ : PH → OnePoint ℂ → ℂ := fun p x ↦
      match x with
      | ∞ => 0
      | (u : ℂ) =>
        if rotFactor p = 1 ∨ rotFactor p = -1 then (u ^ 2 - 1) / (u ^ 2 + 1)
        else (u ^ 2 + 1) / (u ^ 2 - 1)
    have hI_ne1 : (Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
    have hI_nem1 : (Complex.I : ℂ) ≠ -1 := fun h ↦ by have := congrArg Complex.im h; simp at this
    have hnI_ne1 : (-Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
    have hnI_nem1 : (-Complex.I : ℂ) ≠ -1 := fun h ↦ by have := congrArg Complex.im h; simp at this
    have hI_nenI : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
      have := congrArg Complex.im h; simp at this; norm_num at this
    have hm1_ne1 : (-1 : ℂ) ≠ 1 := by norm_num
    have hp_cases : ∀ p : PH, p.val = ((1 : ℂ) : OnePoint ℂ) ∨ p.val = ((-1 : ℂ) : OnePoint ℂ) ∨
        p.val = ((Complex.I : ℂ) : OnePoint ℂ) ∨ p.val = ((-Complex.I : ℂ) : OnePoint ℂ) :=
            fun p ↦ by
      simpa only [PH, Finset.mem_insert, Finset.mem_singleton] using p.property
    have hp_val : ∀ p : PH, (rotFactor p : OnePoint ℂ) = p.val := fun p ↦ by
      dsimp only [rotFactor]
      rcases hp_cases p with h | h | h | h <;>
        simp [h, hm1_ne1, hI_ne1, hI_nem1, hnI_ne1, hnI_nem1, hI_nenI.symm]
    have hrot_cases : ∀ p : PH,
        rotFactor p = 1 ∨ rotFactor p = -1 ∨ rotFactor p = Complex.I ∨ rotFactor p = -Complex.I :=
      fun p ↦ by
        have hval := hp_val p
        rcases hp_cases p with h | h | h | h <;> rw [h] at hval <;>
          simp [OnePoint.coe_injective hval]
    refine ⟨U, φ, ψ, fun p ↦ ?_, fun p₁ p₂ hne ↦ ?_, ?_, fun p ↦ ?_⟩
    · refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_harmonicSectorSet (rotFactor p)),
        ⟨rotFactor p, ?_, hp_val p⟩⟩
      rcases hrot_cases p with h | h | h | h <;>
        simp [harmonicSectorSet, h, hm1_ne1, hI_ne1, hI_nem1, hnI_ne1, hnI_nem1,
          hI_nenI.symm, sq]
    · change Disjoint (U p₁) (U p₂)
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu₁, rfl⟩ ⟨v, hv₂, huv⟩
      obtain rfl := OnePoint.coe_injective huv
      have hne_c : rotFactor p₁ ≠ rotFactor p₂ := fun heq ↦ hne <| Subtype.ext <| by
        rw [← hp_val p₁, ← hp_val p₂, heq]
      rcases hrot_cases p₁ with h1 | h1 | h1 | h1 <;>
        rcases hrot_cases p₂ with h2 | h2 | h2 | h2 <;>
        try exact hne_c (h1.trans h2.symm)
      all_goals
        simp only [harmonicSectorSet, h1, h2, hm1_ne1, hI_ne1, hI_nem1, hnI_ne1, hnI_nem1,
          hI_nenI.symm, ↓reduceIte, mem_ofPred_eq] at hu₁ hv₂
        linarith
    · refine dense_of_mem_harmonic_sq_re_ne_zero fun u hu ↦ ?_
      have hsq_re : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · have him_ne : u.im ≠ 0 := fun h0 ↦ by rw [h0] at hsq_re; nlinarith
        rcases lt_or_gt_of_ne him_ne with him_lt | him_gt
        · refine mem_iUnion.mpr ⟨⟨((-Complex.I : ℂ) : OnePoint ℂ), by simp [PH]⟩, u, ?_, rfl⟩
          have hr : rotFactor ⟨((-Complex.I : ℂ) : OnePoint ℂ), by simp [PH]⟩ = -Complex.I := by
            simp [rotFactor, hnI_ne1, hnI_nem1, hI_nenI.symm]
          simp [harmonicSectorSet, hr, hnI_ne1, hnI_nem1, hI_nenI.symm, hlt, him_lt]
        · refine mem_iUnion.mpr ⟨⟨((Complex.I : ℂ) : OnePoint ℂ), by simp [PH]⟩, u, ?_, rfl⟩
          have hr : rotFactor ⟨((Complex.I : ℂ) : OnePoint ℂ), by simp [PH]⟩ = Complex.I := by
            simp [rotFactor, hI_ne1, hI_nem1]
          simp [harmonicSectorSet, hr, hI_ne1, hI_nem1, hlt, him_gt]
      · have hre_ne : u.re ≠ 0 := fun h0 ↦ by rw [h0] at hsq_re; nlinarith
        rcases lt_or_gt_of_ne hre_ne with hre_lt | hre_gt
        · refine mem_iUnion.mpr ⟨⟨((-1 : ℂ) : OnePoint ℂ), by simp [PH]⟩, u, ?_, rfl⟩
          have hr : rotFactor ⟨((-1 : ℂ) : OnePoint ℂ), by simp [PH]⟩ = -1 := by
            simp [rotFactor, hm1_ne1]
          simp [harmonicSectorSet, hr, hm1_ne1, hgt, hre_lt]
        · refine mem_iUnion.mpr ⟨⟨((1 : ℂ) : OnePoint ℂ), by simp [PH]⟩, u, ?_, rfl⟩
          have hr : rotFactor ⟨((1 : ℂ) : OnePoint ℂ), by simp [PH]⟩ = 1 := by simp [rotFactor]
          simp [harmonicSectorSet, hr, hgt, hre_gt]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := harmonicSector_chart_biholomorph (rotFactor p)
        (hrot_cases p)
      exact ⟨h1, h2, h3, h4, h5.trans (hp_val p), h6, h7, fun w hw ↦
        harmonicSector_chart_pullback (rotFactor p) (hrot_cases p) hw⟩

/-- **Four-pole harmonic Strebel witness**: `fourPoleQuadDiff (-1) 0` is a Strebel differential
on `{0, 1, -1, ∞}` with constant unit circumference `1`. -/
theorem isStrebelOn_fourPoleQuadDiff_neg_one_zero :
    (fourPoleQuadDiff (-1) 0).IsStrebelOn (fourPoleSet (-1)) (fun _ ↦ 1) := by
  classical
  have hst := isStrebelOn_pullback_harmonicGL.pullback_diffeomorph
    (mobiusDiffeomorph harmonicGL).symm
  have hqeq : ((fourPoleQuadDiff (-1) 0).pullback (mobiusDiffeomorph harmonicGL)).pullback
      (mobiusDiffeomorph harmonicGL).symm = fourPoleQuadDiff (-1) 0 := by
    rw [← QuadraticDifferential.pullback_comp _
      ((mobiusDiffeomorph harmonicGL).symm.contMDiff.mdifferentiable (by simp))
      ((mobiusDiffeomorph harmonicGL).contMDiff.mdifferentiable (by simp)),
      show (mobiusDiffeomorph harmonicGL : OnePoint ℂ → OnePoint ℂ) ∘
        (mobiusDiffeomorph harmonicGL).symm = id from funext fun x ↦ by simp,
      QuadraticDifferential.pullback_id]
  have hPeq : ({((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ),
      ((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
      Finset (OnePoint ℂ)).map (mobiusDiffeomorph harmonicGL).symm.symm.toEquiv.toEmbedding =
      fourPoleSet (-1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
      Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk, mem_fourPoleSet]
    have hss : ∀ y : OnePoint ℂ, (mobiusDiffeomorph harmonicGL).symm.symm y = harmonicGL • y :=
      fun _ ↦ rfl
    simp_rw [hss]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;>
        simp [harmonicGL_smul_one, harmonicGL_smul_neg_one, harmonicGL_smul_I,
          harmonicGL_smul_neg_I]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨((-1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), harmonicGL_smul_neg_one⟩
      · exact ⟨((Complex.I : ℂ) : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), harmonicGL_smul_I⟩
      · exact ⟨((-Complex.I : ℂ) : OnePoint ℂ), Or.inr (Or.inr (Or.inr rfl)),
          harmonicGL_smul_neg_I⟩
      · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inl rfl, harmonicGL_smul_one⟩
  rwa [hqeq, hPeq] at hst

/-- Witness for `IsUnitTwoDoubleZeroStrebel` via `fourPoleQuadDiff (-1) 0`. -/
theorem isUnitTwoDoubleZeroStrebel_neg_one_zero :
    IsUnitTwoDoubleZeroStrebel (fourPoleQuadDiff (-1) 0) := by
  have hw0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hw1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hnum : fourPoleNumerator (-1) 0 = (X ^ 2 + 1) ^ 2 := by
    rw [fourPoleNumerator_def]; simp; ring
  have hfac : (X ^ 2 + 1 : Polynomial ℂ) = (X - C Complex.I) * (X - C (-Complex.I)) := by
    simp only [map_neg]
    calc (X ^ 2 + 1 : Polynomial ℂ) = X ^ 2 - C (Complex.I ^ 2) := by
          rw [Complex.I_sq, map_neg, map_one, sub_neg_eq_add]
      _ = (X - C Complex.I) * (X + C Complex.I) := by rw [map_pow]; ring
      _ = (X - C Complex.I) * (X - -C Complex.I) := by ring
  have hI_ne : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp at this; norm_num at this
  have hrm_lin : ∀ a z : ℂ, ((X - C a) ^ 2).rootMultiplicity z = if z = a then 2 else 0 :=
    fun a z ↦ by
      by_cases hza : z = a
      · subst hza; simp [Polynomial.rootMultiplicity_X_sub_C_pow]
      · simp only [hza, ↓reduceIte, Polynomial.rootMultiplicity_eq_zero_iff]
        intro hroot; exact absurd hroot (by simp [Polynomial.IsRoot, sub_ne_zero.mpr hza])
  have hrm : ∀ z : ℂ, (fourPoleNumerator (-1) 0).rootMultiplicity z =
      if z = Complex.I ∨ z = -Complex.I then 2 else 0 := fun z ↦ by
    rw [hnum, hfac, mul_pow]
    have hne : (X - C Complex.I) ^ 2 * (X - C (-Complex.I)) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero _)) (pow_ne_zero 2 (X_sub_C_ne_zero _))
    rw [Polynomial.rootMultiplicity_mul hne, hrm_lin Complex.I z, hrm_lin (-Complex.I) z]
    by_cases h1 : z = Complex.I
    · simp [h1, hI_ne]
    · by_cases h2 : z = -Complex.I
      · simp [h2, hI_ne.symm]
      · simp [h1, h2]
  have hzero_set : {z : OnePoint ℂ | (0 : WithTop ℤ) < (fourPoleQuadDiff (-1) 0).order z} =
      {((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} := by
    ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    by_cases hx : x ∈ fourPoleSet (-1)
    · have hord := (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 0 hx).2.2.1
      rw [hord]; constructor
      · intro h; exact absurd h (by decide)
      · rintro (rfl | rfl) <;>
          (rw [mem_fourPoleSet] at hx
           exfalso; rcases hx with h | h | h | h
           · have := congrArg Complex.im (OnePoint.coe_injective h); simp at this
           · have := congrArg Complex.im (OnePoint.coe_injective h); simp at this
           · have := congrArg Complex.im (OnePoint.coe_injective h); simp at this
           · exact OnePoint.coe_ne_infty _ h)
    · induction x using OnePoint.rec with
      | infty => exact (hx (by simp)).elim
      | coe z =>
        rw [order_fourPoleQuadDiff_coe_of_notMem (-1) 0 hx, hrm z]
        split_ifs with hz
        · simp only [OnePoint.coe_eq_coe, hz, iff_true]; decide
        · simp only [OnePoint.coe_eq_coe, hz, iff_false]; decide
  refine ⟨fourPoleSet (-1), card_fourPoleSet hw0 hw1, isStrebelOn_fourPoleQuadDiff_neg_one_zero, ?_,
    fun x hx ↦ ?_⟩
  · rw [hzero_set, ncard_pair (fun h ↦ hI_ne (OnePoint.coe_injective h))]
  · have hx' : x = ((Complex.I : ℂ) : OnePoint ℂ) ∨ x = ((-Complex.I : ℂ) : OnePoint ℂ) := by
      have hm : x ∈ ({((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
          Set (OnePoint ℂ)) := hzero_set ▸ hx
      exact hm
    have hnot : x ∉ fourPoleSet (-1) := fun hm ↦ by
      rw [(isStrebelRingPole_fourPoleQuadDiff hw0 hw1 0 hm).2.2.1] at hx
      exact (by decide : ¬ ((0 : WithTop ℤ) < ((-2 : ℤ) : WithTop ℤ))) hx
    rcases hx' with rfl | rfl <;>
      rw [order_fourPoleQuadDiff_coe_of_notMem (-1) 0 hnot, hrm] <;> simp

/-- Negative sharpness witness: the two-pole Strebel differential `sphereUnitStrebelOneForm.sq` is
not `IsUnitTwoDoubleZeroStrebel`. -/
theorem not_isUnitTwoDoubleZeroStrebel_sphereUnitStrebelOneForm_sq :
    ¬ IsUnitTwoDoubleZeroStrebel sphereUnitStrebelOneForm.sq := by
  classical
  rintro ⟨P, hcard, hst, -, -⟩
  have h1 := hst.poleSet_eq
  have h2 := isStrebelOn_sphereUnitStrebelOneForm_sq.poleSet_eq
  have heq : (P : Set (OnePoint ℂ)) =
      (({((0 : ℂ) : OnePoint ℂ), ∞} : Finset (OnePoint ℂ)) : Set (OnePoint ℂ)) := h1.symm.trans h2
  have hP2 : P = {((0 : ℂ) : OnePoint ℂ), ∞} := Finset.coe_injective heq
  rw [hP2, Finset.card_pair (OnePoint.coe_ne_infty 0)] at hcard
  omega

/-- Negative sharpness witness: `fourPoleQuadDiff (-1) 0` is not `IsUnitFourSimpleZeroStrebel` (it
has `2` double zeros rather than `4` simple zeros). -/
theorem not_isUnitFourSimpleZeroStrebel_neg_one_zero :
    ¬ IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff (-1) 0) := by
  rintro ⟨_, _, _, hz4⟩
  obtain ⟨_, _, _, hz2, _⟩ := isUnitTwoDoubleZeroStrebel_neg_one_zero
  omega

/-! ### 4. Legendre parameter space and `StrebelFourSimpleZeroModuli` -/

/-- The Legendre-normalized parameter space of pairs `(w, μ)` (`w ∉ {0, 1}`) for which
`fourPoleQuadDiff w μ` is a unit-circumference four-simple-zero Strebel differential. -/
@[ext] structure LegendreFourSimpleZeroStrebel : Type where
  /-- The fourth Legendre pole `w ∈ ℂ \ {0, 1}`. -/
  w : ℂ
  /-- The accessory parameter `μ ∈ ℂ`. -/
  μ : ℂ
  /-- Nondegeneracy condition `w ≠ 0`. -/
  w_ne_zero : w ≠ 0
  /-- Nondegeneracy condition `w ≠ 1`. -/
  w_ne_one : w ≠ 1
  /-- Unit-circumference four-simple-zero Strebel property of `fourPoleQuadDiff w μ`. -/
  isUnitFourSimpleZero : IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ)

/-- Coordinate pair projection `(p.w, p.μ) : ℂ × ℂ`. -/
@[expose] def LegendreFourSimpleZeroStrebel.toProd
    (p : LegendreFourSimpleZeroStrebel) : ℂ × ℂ := (p.w, p.μ)

/-- Euclidean subspace topology on `LegendreFourSimpleZeroStrebel` inherited from `ℂ × ℂ`. -/
instance instTopologicalSpaceLegendreFourSimpleZeroStrebel :
    TopologicalSpace LegendreFourSimpleZeroStrebel :=
  TopologicalSpace.induced LegendreFourSimpleZeroStrebel.toProd inferInstance

/-- The coordinate projection `LegendreFourSimpleZeroStrebel.toProd` is a topological embedding /
inducing map. -/
lemma isInducing_toProd_legendre :
    Topology.IsInducing LegendreFourSimpleZeroStrebel.toProd := ⟨rfl⟩

/-- `LegendreFourSimpleZeroStrebel` is first-countable (hence sequential). -/
instance instFirstCountableTopologyLegendreFourSimpleZeroStrebel :
    FirstCountableTopology LegendreFourSimpleZeroStrebel :=
  isInducing_toProd_legendre.firstCountableTopology

/-- Convergence characterization in `LegendreFourSimpleZeroStrebel`. -/
lemma tendsto_legendreFourSimpleZeroStrebel_iff
    {α : Type*} {l : Filter α} {f : α → LegendreFourSimpleZeroStrebel}
    {p : LegendreFourSimpleZeroStrebel} :
    Tendsto f l (𝓝 p) ↔ Tendsto (fun x ↦ (f x).toProd) l (𝓝 p.toProd) :=
  isInducing_toProd_legendre.tendsto_nhds_iff

private def sphereHom (p : OnePoint ℂ) : ℂ × ℂ :=
  match p with
  | ∞ => (1, 0)
  | (z : ℂ) => (z, 1)

private lemma sphereHom_eq_point {v : ℂ × ℂ} {p : OnePoint ℂ}
    (hv : v = sphereHom p) :
    (if v.2 = 0 then (∞ : OnePoint ℂ) else ((v.1 / v.2 : ℂ) : OnePoint ℂ)) = p := by
  subst hv
  induction p using OnePoint.rec
  · simp [sphereHom]
  · simp [sphereHom]

private lemma sphereHom_det_ne_zero {p₁ p₂ : OnePoint ℂ} (hne : p₁ ≠ p₂) :
    (sphereHom p₁).1 * (sphereHom p₂).2 - (sphereHom p₁).2 * (sphereHom p₂).1 ≠ 0 := by
  induction p₁ using OnePoint.rec with
  | infty =>
    induction p₂ using OnePoint.rec with
    | infty => exact (hne rfl).elim
    | coe z₂ => simp [sphereHom]
  | coe z₁ =>
    induction p₂ using OnePoint.rec with
    | infty => simp [sphereHom]
    | coe z₂ =>
      simp only [sphereHom, mul_one, one_mul]
      exact fun h ↦ hne (congrArg ((↑) : ℂ → OnePoint ℂ) (sub_eq_zero.mp h))

private lemma exists_gl_smul_zero_one_infty_eq {x y z : OnePoint ℂ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ g : GL (Fin 2) ℂ, g • ((0 : ℂ) : OnePoint ℂ) = x ∧
      g • ((1 : ℂ) : OnePoint ℂ) = y ∧ g • (∞ : OnePoint ℂ) = z := by
  set vx := sphereHom x
  set vy := sphereHom y
  set vz := sphereHom z
  set dxy := vx.1 * vy.2 - vx.2 * vy.1
  set dyz := vy.1 * vz.2 - vy.2 * vz.1
  set dxz := vx.1 * vz.2 - vx.2 * vz.1
  have hdxy : dxy ≠ 0 := sphereHom_det_ne_zero hxy
  have hdyz : dyz ≠ 0 := sphereHom_det_ne_zero hyz
  have hdxz : dxz ≠ 0 := sphereHom_det_ne_zero hxz
  have hdet : dxy * vz.1 * (dyz * vx.2) - dyz * vx.1 * (dxy * vz.2) ≠ 0 := by
    have hfac : dxy * vz.1 * (dyz * vx.2) - dyz * vx.1 * (dxy * vz.2) =
        -(dxy * dyz * dxz) := by dsimp [dxy, dyz, dxz]; ring
    rw [hfac]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hdxy hdyz) hdxz)
  refine ⟨mkGL2 (dxy * vz.1) (dyz * vx.1) (dxy * vz.2) (dyz * vx.2) hdet, ?_, ?_, ?_⟩
  · rw [OnePoint.smul_some_eq_ite]
    simp only [mkGL2_val, Matrix.of_apply, mul_zero, zero_add]
    by_cases hv2 : vx.2 = 0
    · simp only [hv2, mul_zero, ↓reduceIte]
      exact (sphereHom_eq_point (v := vx) rfl).symm.trans (by simp [hv2]) |>.symm
    · have hne : dyz * vx.2 ≠ 0 := mul_ne_zero hdyz hv2
      simp only [hne, ↓reduceIte]
      rw [show dyz * vx.1 / (dyz * vx.2) = vx.1 / vx.2 by field_simp [hdyz, hv2]]
      simpa [hv2] using sphereHom_eq_point (v := vx) rfl
  · rw [OnePoint.smul_some_eq_ite]
    simp only [mkGL2_val, Matrix.of_apply, mul_one]
    have hnum : dxy * vz.1 + dyz * vx.1 = dxz * vy.1 := by dsimp [dxy, dyz, dxz]; ring
    have hden : dxy * vz.2 + dyz * vx.2 = dxz * vy.2 := by dsimp [dxy, dyz, dxz]; ring
    rw [hnum, hden]
    by_cases hv2 : vy.2 = 0
    · simp only [hv2, mul_zero, ↓reduceIte]
      simpa [hv2] using sphereHom_eq_point (v := vy) rfl
    · have hne : dxz * vy.2 ≠ 0 := mul_ne_zero hdxz hv2
      simp only [hne, ↓reduceIte]
      rw [show dxz * vy.1 / (dxz * vy.2) = vy.1 / vy.2 by field_simp [hdxz, hv2]]
      simpa [hv2] using sphereHom_eq_point (v := vy) rfl
  · rw [OnePoint.smul_infty_eq_ite]
    simp only [mkGL2_val, Matrix.of_apply]
    by_cases hv2 : vz.2 = 0
    · simp only [hv2, mul_zero, ↓reduceIte]
      simpa [hv2] using sphereHom_eq_point (v := vz) rfl
    · have hne : dxy * vz.2 ≠ 0 := mul_ne_zero hdxy hv2
      simp only [hne, ↓reduceIte]
      rw [show dxy * vz.1 / (dxy * vz.2) = vz.1 / vz.2 by field_simp [hdxy, hv2]]
      simpa [hv2] using sphereHom_eq_point (v := vz) rfl

/-- Every unit-circumference four-simple-zero Strebel differential on `OnePoint ℂ` is
Möbius-equivalent to a Legendre-normalized `fourPoleQuadDiff w μ`. -/
theorem exists_legendre_of_isUnitFourSimpleZeroStrebel {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : IsUnitFourSimpleZeroStrebel q) :
    ∃ p : LegendreFourSimpleZeroStrebel, q.IsMobiusEquiv (fourPoleQuadDiff p.w p.μ) := by
  classical
  have ⟨P, hPcard, hst, _⟩ := hq
  obtain ⟨p₀, hp₀, hcard3⟩ : ∃ p₀ ∈ P, (P.erase p₀).card = 3 := by
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    exact ⟨p₀, hp₀, by rw [Finset.card_erase_of_mem hp₀, hPcard]⟩
  obtain ⟨p₁, hp₁, hcard2⟩ : ∃ p₁ ∈ P.erase p₀, ((P.erase p₀).erase p₁).card = 2 := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (P.erase p₀).card)
    exact ⟨p₁, hp₁, by rw [Finset.card_erase_of_mem hp₁, hcard3]⟩
  obtain ⟨p₂, hp₂, hcard1⟩ :
      ∃ p₂ ∈ (P.erase p₀).erase p₁, (((P.erase p₀).erase p₁).erase p₂).card = 1 := by
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < ((P.erase p₀).erase p₁).card)
    exact ⟨p₂, hp₂, by rw [Finset.card_erase_of_mem hp₂, hcard2]⟩
  obtain ⟨p₃, hp₃_eq⟩ := Finset.card_eq_one.mp hcard1
  have hp₃_mem : p₃ ∈ ((P.erase p₀).erase p₁).erase p₂ := hp₃_eq ▸ Finset.mem_singleton_self p₃
  have hp₁₀ : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁).1
  have hp₂₁ : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂).1
  have hp₂₀ : p₂ ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂).2).1
  have hp₃₂ : p₃ ≠ p₂ := (Finset.mem_erase.mp hp₃_mem).1
  have hp₃₁ : p₃ ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃_mem).2).1
  have hp₃₀ : p₃ ≠ p₀ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃_mem).2).2).1
  have hP_eq : P = {p₀, p₁, p₂, p₃} := by
    ext x; constructor
    · intro hx
      by_cases h0 : x = p₀
      · simp [h0]
      · by_cases h1 : x = p₁
        · simp [h1]
        · by_cases h2 : x = p₂
          · simp [h2]
          · have : x ∈ ({p₃} : Finset (OnePoint ℂ)) := by
              rw [← hp₃_eq]; simp [Finset.mem_erase, h2, h1, h0, hx]
            simp [Finset.mem_singleton.mp this]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hp₀
      · exact (Finset.mem_erase.mp hp₁).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂).2).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃_mem).2).2).2
  obtain ⟨g, hg0, hg1, hginf⟩ :=
    exists_gl_smul_zero_one_infty_eq hp₁₀.symm hp₂₀.symm hp₂₁.symm
  have hgp3_ne_inf : g⁻¹ • p₃ ≠ ∞ := fun h ↦ hp₃₂ (by
    have := congrArg (g • ·) h; simpa [hginf] using this)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, (w : OnePoint ℂ) = g⁻¹ • p₃ := by
    induction h : g⁻¹ • p₃ using OnePoint.rec with
    | infty => exact (hgp3_ne_inf h).elim
    | coe w => exact ⟨w, rfl⟩
  have hw0 : w ≠ 0 := fun h0 ↦ hp₃₀ (by
    have := congrArg (g • ·) hw.symm; simpa [h0, hg0] using this)
  have hw1 : w ≠ 1 := fun h1 ↦ hp₃₁ (by
    have := congrArg (g • ·) hw.symm; simpa [h1, hg1] using this)
  let q' := q.pullback (mobiusDiffeomorph g)
  have hq'_st : IsUnitFourSimpleZeroStrebel q' := hq.pullback_mobiusDiffeomorph g
  have hPmap : P.map (mobiusDiffeomorph g).symm.toEquiv.toEmbedding = fourPoleSet w := by
    ext x
    simp only [Finset.mem_map, hP_eq, Finset.mem_insert, Finset.mem_singleton,
      Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk, mobiusDiffeomorph_symm,
      mobiusDiffeomorph_apply, mem_fourPoleSet]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · left; exact (inv_smul_eq_iff.mpr hg0.symm)
      · right; left; exact (inv_smul_eq_iff.mpr hg1.symm)
      · right; right; right; exact (inv_smul_eq_iff.mpr hginf.symm)
      · right; right; left; exact hw.symm
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨p₀, Or.inl rfl, inv_smul_eq_iff.mpr hg0.symm⟩
      · exact ⟨p₁, Or.inr (Or.inl rfl), inv_smul_eq_iff.mpr hg1.symm⟩
      · exact ⟨p₃, Or.inr (Or.inr (Or.inr rfl)), hw.symm⟩
      · exact ⟨p₂, Or.inr (Or.inr (Or.inl rfl)), inv_smul_eq_iff.mpr hginf.symm⟩
  have hst' : q'.IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) := by
    rw [← hPmap]; exact hst.pullback_diffeomorph (mobiusDiffeomorph g)
  obtain ⟨μ, hμ_eq, _⟩ := existsUnique_fourPoleQuadDiff hw0 hw1 hst'.meromorphicAt
    (fun x hx ↦ hst'.holomorphicAt_of_notMem hx) (fun p hp ↦ hst'.isStrebelRingPole hp)
    (fun p hp ↦ hst'.apply_eq_zero hp)
  exact ⟨⟨w, μ, hw0, hw1, hμ_eq ▸ hq'_st⟩, ⟨g, hμ_eq.symm⟩⟩

/-- Equivalence relation on `LegendreFourSimpleZeroStrebel` identifying Möbius-equivalent
differentials. -/
@[expose] def legendreFourSimpleZeroSetoid : Setoid LegendreFourSimpleZeroStrebel where
  r p₁ p₂ := (fourPoleQuadDiff p₁.w p₁.μ).IsMobiusEquiv (fourPoleQuadDiff p₂.w p₂.μ)
  iseqv := ⟨fun _ ↦ QuadraticDifferential.IsMobiusEquiv.refl _, fun h ↦ h.symm,
    fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Characterization of the equivalence relation on `LegendreFourSimpleZeroStrebel`. -/
@[simp, grind =]
lemma legendreFourSimpleZeroSetoid_r_iff (p₁ p₂ : LegendreFourSimpleZeroStrebel) :
    legendreFourSimpleZeroSetoid.r p₁ p₂ ↔
      (fourPoleQuadDiff p₁.w p₁.μ).IsMobiusEquiv (fourPoleQuadDiff p₂.w p₂.μ) := Iff.rfl

/-- The topological moduli space of unit-circumference four-simple-zero Strebel differentials on
`OnePoint ℂ` modulo Möbius pullback. -/
abbrev StrebelFourSimpleZeroModuli : Type := Quotient legendreFourSimpleZeroSetoid

/-- Canonical quotient projection `LegendreFourSimpleZeroStrebel → StrebelFourSimpleZeroModuli`. -/
@[expose] def StrebelFourSimpleZeroModuli.mk (p : LegendreFourSimpleZeroStrebel) :
    StrebelFourSimpleZeroModuli :=
  Quotient.mk legendreFourSimpleZeroSetoid p

/-- Definitional formula for `StrebelFourSimpleZeroModuli.mk`. -/
lemma StrebelFourSimpleZeroModuli.mk_def (p : LegendreFourSimpleZeroStrebel) :
    StrebelFourSimpleZeroModuli.mk p = Quotient.mk legendreFourSimpleZeroSetoid p := rfl

/-- Two Legendre parameters define the same point of `StrebelFourSimpleZeroModuli` iff their
differentials are Möbius-equivalent. -/
@[simp, grind =]
theorem StrebelFourSimpleZeroModuli.mk_eq_mk {p₁ p₂ : LegendreFourSimpleZeroStrebel} :
    StrebelFourSimpleZeroModuli.mk p₁ = StrebelFourSimpleZeroModuli.mk p₂ ↔
      (fourPoleQuadDiff p₁.w p₁.μ).IsMobiusEquiv (fourPoleQuadDiff p₂.w p₂.μ) :=
  Quotient.eq

/-- Universal moduli projection sending any unit-circumference four-simple-zero Strebel differential
on `OnePoint ℂ` to its Möbius class in `StrebelFourSimpleZeroModuli`. -/
@[expose] def StrebelFourSimpleZeroModuli.ofQuadDiff
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    StrebelFourSimpleZeroModuli :=
  StrebelFourSimpleZeroModuli.mk
    (Classical.choose (exists_legendre_of_isUnitFourSimpleZeroStrebel q.property))

/-- Definitional formula for `StrebelFourSimpleZeroModuli.ofQuadDiff`. -/
lemma StrebelFourSimpleZeroModuli.ofQuadDiff_def
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    StrebelFourSimpleZeroModuli.ofQuadDiff q =
      StrebelFourSimpleZeroModuli.mk
        (Classical.choose (exists_legendre_of_isUnitFourSimpleZeroStrebel q.property)) := rfl

/-- Two unit-circumference four-simple-zero Strebel differentials define the same point in
`StrebelFourSimpleZeroModuli` iff they are Möbius-equivalent. -/
@[simp, grind =]
theorem StrebelFourSimpleZeroModuli.ofQuadDiff_eq_iff
    {q₁ q₂ : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}} :
    StrebelFourSimpleZeroModuli.ofQuadDiff q₁ = StrebelFourSimpleZeroModuli.ofQuadDiff q₂ ↔
      q₁.val.IsMobiusEquiv q₂.val := by
  rw [ofQuadDiff_def, ofQuadDiff_def, mk_eq_mk]
  have h1 := Classical.choose_spec (exists_legendre_of_isUnitFourSimpleZeroStrebel q₁.property)
  have h2 := Classical.choose_spec (exists_legendre_of_isUnitFourSimpleZeroStrebel q₂.property)
  exact ⟨fun h ↦ (h1.trans h).trans h2.symm, fun h ↦ (h1.symm.trans h).trans h2⟩

/-- On a Legendre-normalized four-pole differential, `ofQuadDiff` agrees with `mk`. -/
@[simp, grind =]
theorem StrebelFourSimpleZeroModuli.ofQuadDiff_fourPoleQuadDiff
    (p : LegendreFourSimpleZeroStrebel) :
    StrebelFourSimpleZeroModuli.ofQuadDiff ⟨fourPoleQuadDiff p.w p.μ, p.isUnitFourSimpleZero⟩ =
      StrebelFourSimpleZeroModuli.mk p := by
  rw [ofQuadDiff_def, mk_eq_mk]
  exact (Classical.choose_spec
    (exists_legendre_of_isUnitFourSimpleZeroStrebel p.isUnitFourSimpleZero)).symm

/-- `StrebelFourSimpleZeroModuli.ofQuadDiff` is surjective onto `StrebelFourSimpleZeroModuli`. -/
theorem StrebelFourSimpleZeroModuli.surjective_ofQuadDiff :
    Function.Surjective StrebelFourSimpleZeroModuli.ofQuadDiff := fun m ↦ by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep m
  exact ⟨⟨fourPoleQuadDiff p.w p.μ, p.isUnitFourSimpleZero⟩, ofQuadDiff_fourPoleQuadDiff p⟩

end PaperLib.Geometry.StrebelDessinModuli
