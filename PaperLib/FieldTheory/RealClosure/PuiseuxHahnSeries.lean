module

public import PaperLib.FieldTheory.IsRealClosed.RealClosure
public import PaperLib.RingTheory.HahnSeries.SlopeNormalization
public import Mathlib.RingTheory.HahnSeries.Lex
public import TauCeti.Algebra.Ring.Semireal
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic

import PaperLib.RingTheory.HahnSeries.Closure
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.FieldTheory.RealClosure.QuadraticExtension
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure

/-!
# Real Puiseux Series, Hahn Valuation Henselianity, and Real Hahn Series Fields

Real Puiseux series fields, Henselianity of Hahn valuation rings, and the Mac Lane–Krull–Ribemboim
theorem on real closed Hahn series fields over a real closed field `R`, a strictly ordered field
`K`, and a linearly ordered abelian group `Γ`.

## Main declarations

- `Lex.instAlgebraLeft`, `Lex.instAlgebraRight`, `Lex.instIsRealClosed`, `Lex.isAlgebraic_left_iff`
- `TauCeti.puiseuxField.mapRingHom`, `TauCeti.puiseuxField.quadraticAlgebraEquiv`,
  `TauCeti.puiseuxField.instIsRealClosed`, `TauCeti.puiseuxField.instLinearOrder`,
  `TauCeti.puiseuxField.instIsStrictOrderedRing`,
  `TauCeti.puiseuxField.isRealClosed_le_iff_toLex_le`
- `TauCeti.puiseuxField.instIsRealClosureLexLaurentSeries`,
  `TauCeti.puiseuxField.instIsRealClosureAlgebraicClosureLaurentSeries`,
  `TauCeti.puiseuxField.isRealClosure_lex_laurentSeries_iff`
- `HahnSeries.valuationSubring`, `HahnSeries.constantCoeffHom`, `HahnSeries.residueFieldEquiv`,
  `HahnSeries.instHenselianLocalRing`, `HahnSeries.valueGroup_rootable_iff_divisible`,
  `HahnSeries.isAlgClosed_of_divisible`, `HahnSeries.isRealClosed_iff_divisible`,
  `HahnSeries.isOrderConvex_valuationSubring_lex`, `HahnSeries.archimedean_lex_iff`,
  `HahnSeries.archimedeanSet_eq_valuationSubring_iff`,
  `TauCeti.puiseuxField_proper_isRealClosed_hahnSeries`,
  `LaurentSeries.isSemireal_and_not_isRealClosed_real`

## References

* Manuel Bodirsky, Mario Kummer, Andreas Thom, *Spectrahedral Shadows and Completely Positive
  Maps on Real Closed Fields*, arXiv:2206.06312 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LaurentSeries Polynomial TauCeti.RealClosure
open HahnSeries IntermediateField Polynomial WithZero

namespace Lex
/-- Transfer an `R`-algebra structure on `A` to a `Lex R`-algebra structure on `A`. -/
instance instAlgebraLeft {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    Algebra (Lex R) A where
  toSMul := inferInstance
  algebraMap := (algebraMap R A).comp
    { toFun := ofLex
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  commutes' r x := Algebra.commutes (ofLex r) x
  smul_def' r x := Algebra.smul_def (ofLex r) x

/-- Transfer an `R`-algebra structure on `A` to an `R`-algebra structure on `Lex A`. -/
instance instAlgebraRight {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    Algebra R (Lex A) where
  toSMul := inferInstance
  algebraMap := RingHom.comp
    { toFun := toLex
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl } (algebraMap R A)
  commutes' r x := Algebra.commutes r (ofLex x)
  smul_def' r x := Algebra.smul_def r (ofLex x)

/-- Evaluation formula for `algebraMap (Lex R) A`. -/
@[simp] theorem algebraMap_left_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : Lex R) : algebraMap (Lex R) A r = algebraMap R A (ofLex r) := rfl

/-- Evaluation formula for `algebraMap R (Lex A)`. -/
@[simp] theorem algebraMap_right_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : R) : algebraMap R (Lex A) r = toLex (algebraMap R A r) := rfl

/-- The order type synonym `Lex R` of a real closed field `R` is real closed. -/
instance instIsRealClosed {R : Type*} [Field R] [IsRealClosed R] : IsRealClosed (Lex R) :=
  (RingEquiv.mk toLex (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) : R ≃+* Lex R).isRealClosed

/-- Scalar towers transport across `Lex` on the base ring. -/
instance instIsScalarTowerLeft {R S A : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A] : IsScalarTower (Lex R) S A :=
  IsScalarTower.of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply R S A (ofLex r)

/-- Algebraicity is invariant under passing to `Lex` on the base ring. -/
theorem isAlgebraic_left_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    Algebra.IsAlgebraic (Lex R) A ↔ Algebra.IsAlgebraic R A := by
  let e : Lex R ≃+* R := RingEquiv.mk ofLex (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨fun ⟨h⟩ ↦ ⟨fun x ↦ let ⟨p, hp0, hpx⟩ := h x
      ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).mpr hp0,
        by rwa [aeval_def, eval₂_map]⟩⟩,
    fun ⟨h⟩ ↦ ⟨fun x ↦ let ⟨p, hp0, hpx⟩ := h x
      ⟨p.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).mpr hp0,
        by rwa [aeval_def, eval₂_map]⟩⟩⟩
end Lex

namespace TauCeti.puiseuxField
/-- Coefficientwise ring homomorphism `TauCeti.puiseuxField K →+* TauCeti.puiseuxField L`. -/
noncomputable def mapRingHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    puiseuxField K →+* puiseuxField L where
  toFun x := ⟨HahnSeries.mapRingHom f (x : HahnSeries ℚ K), by
    obtain ⟨n, hn⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp x.property
    exact TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr ⟨n, fun q hq ↦ hn q (by
      rwa [HahnSeries.mapRingHom_apply, HahnSeries.support_map_of_injective _ f.injective] at hq)⟩⟩
  map_one' := Subtype.ext (map_one (HahnSeries.mapRingHom f))
  map_mul' x y := Subtype.ext (map_mul (HahnSeries.mapRingHom f) (x : HahnSeries ℚ K) y)
  map_zero' := Subtype.ext (map_zero (HahnSeries.mapRingHom f))
  map_add' x y := Subtype.ext (map_add (HahnSeries.mapRingHom f) (x : HahnSeries ℚ K) y)

/-- Coercion of `TauCeti.puiseuxField.mapRingHom f x` to `HahnSeries ℚ L`. -/
@[simp, grind =] theorem coe_mapRingHom {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (x : puiseuxField K) :
    (mapRingHom f x : HahnSeries ℚ L) = HahnSeries.mapRingHom f (x : HahnSeries ℚ K) := rfl

/-- `TauCeti.puiseuxField.mapRingHom` preserves the identity ring homomorphism. -/
@[simp] theorem mapRingHom_id (K : Type*) [Field K] :
    mapRingHom (RingHom.id K) = RingHom.id (puiseuxField K) :=
  RingHom.ext fun _ ↦ Subtype.ext <| by rw [coe_mapRingHom, HahnSeries.mapRingHom_id]; rfl

/-- Functoriality of `TauCeti.puiseuxField.mapRingHom` under ring homomorphism composition. -/
theorem mapRingHom_comp {K L M : Type*} [Field K] [Field L] [Field M]
    (f : K →+* L) (g : L →+* M) : mapRingHom (g.comp f) = (mapRingHom g).comp (mapRingHom f) :=
  RingHom.ext fun _ ↦ Subtype.ext <| by
    rw [RingHom.comp_apply, coe_mapRingHom, coe_mapRingHom, coe_mapRingHom,
      HahnSeries.mapRingHom_comp]; rfl

/-- Action of `TauCeti.puiseuxField.mapRingHom f` on a single monomial `single K q a`. -/
@[simp] theorem mapRingHom_single {K L : Type*} [Field K] [Field L] (f : K →+* L) (q : ℚ) (a : K) :
    mapRingHom f (single K q a) = single L q (f a) := Subtype.ext <| by
  rw [coe_mapRingHom, coe_single, coe_single, HahnSeries.mapRingHom_apply]
  exact HahnSeries.map_single f.toZeroHom

section Complexification
variable (R : Type*) [Field R] [IsSemireal R]
/-- The `puiseuxField R`-algebra structure on `puiseuxField (QuadraticAlgebra R (-1) 0)`. -/
@[instance_reducible] noncomputable def algebraQuadraticAlgebra :
    Algebra (puiseuxField R) (puiseuxField (QuadraticAlgebra R (-1) 0)) :=
  (mapRingHom (algebraMap R (QuadraticAlgebra R (-1) 0))).toAlgebra

/-- Definitional unfolding of `TauCeti.puiseuxField.algebraQuadraticAlgebra`. -/
theorem algebraQuadraticAlgebra_def : algebraQuadraticAlgebra R =
    (mapRingHom (algebraMap R (QuadraticAlgebra R (-1) 0))).toAlgebra := rfl

attribute [local instance] algebraQuadraticAlgebra in
/-- Explicit `puiseuxField R`-algebra equivalence between `QuadraticAlgebra (puiseuxField R) (-1) 0`
and `puiseuxField (QuadraticAlgebra R (-1) 0)`. -/
noncomputable def quadraticAlgebraEquiv :
    QuadraticAlgebra (puiseuxField R) (-1) 0 ≃ₐ[puiseuxField R]
      puiseuxField (QuadraticAlgebra R (-1) 0) :=
  let C := QuadraticAlgebra R (-1) 0; let eH := HahnSeries.quadraticAlgebraNegOneZeroAlgEquiv ℚ R
  let toF (z : QuadraticAlgebra (puiseuxField R) (-1) 0) : puiseuxField C :=
    mapRingHom (algebraMap R C) z.re +
      mapRingHom (algebraMap R C) z.im * single C 0 QuadraticAlgebra.omega
  have hcoe (z) : (toF z : HahnSeries ℚ C) = eH ⟨z.re, z.im⟩ := by
    apply HahnSeries.ext; funext q
    rw [HahnSeries.quadraticAlgebraNegOneZeroAlgEquiv_def]
    apply QuadraticAlgebra.ext <;>
      simp [toF, C, coeff_mul_single_zero, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hmem (f : puiseuxField C) (g : HahnSeries ℚ R)
      (hg : ∀ q, (f : HahnSeries ℚ C).coeff q = 0 → g.coeff q = 0) : g ∈ puiseuxField R :=
    let ⟨n, hn⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp f.property
    TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr ⟨n, fun q hq ↦ hn q (mt (hg q) hq)⟩
  AlgEquiv.ofCommutes
    { toFun := toF, invFun := fun f ↦ ⟨⟨(eH.symm f).re, hmem f _ fun q h ↦ by simp [eH, h]⟩,
        ⟨(eH.symm f).im, hmem f _ fun q h ↦ by simp [eH, h]⟩⟩
      left_inv := fun z ↦ let h := eH.symm_apply_apply ⟨z.re, z.im⟩; QuadraticAlgebra.ext
          (Subtype.ext <| by change (eH.symm (toF z)).re = _; rw [hcoe]; exact congrArg _ h)
          (Subtype.ext <| by change (eH.symm (toF z)).im = _; rw [hcoe]; exact congrArg _ h)
      right_inv := fun f ↦ Subtype.ext <| by rw [hcoe]; exact eH.apply_symm_apply _
      map_mul' := fun z w ↦ Subtype.ext <| by
        rw [hcoe, IntermediateField.coe_mul, hcoe, hcoe, ← map_mul eH]
        exact congrArg _ (by apply QuadraticAlgebra.ext <;> simp)
      map_add' := fun z w ↦ Subtype.ext <| by
        rw [hcoe, IntermediateField.coe_add, hcoe, hcoe, ← map_add eH]
        exact congrArg _ (by apply QuadraticAlgebra.ext <;> simp) }
    (fun x ↦ Subtype.ext <| by change (toF _ : HahnSeries ℚ C) = _; rw [hcoe]; exact eH.commutes x)

attribute [local instance] algebraQuadraticAlgebra in
/-- Explicit evaluation formula for `TauCeti.puiseuxField.quadraticAlgebraEquiv R`. -/
theorem quadraticAlgebraEquiv_def (z : QuadraticAlgebra (puiseuxField R) (-1) 0) :
    puiseuxField.quadraticAlgebraEquiv R z =
      mapRingHom (algebraMap R (QuadraticAlgebra R (-1) 0)) z.re +
        mapRingHom (algebraMap R (QuadraticAlgebra R (-1) 0)) z.im *
          single (QuadraticAlgebra R (-1) 0) 0 QuadraticAlgebra.omega := rfl

attribute [local instance] algebraQuadraticAlgebra in
/-- Coefficientwise evaluation of `TauCeti.puiseuxField.quadraticAlgebraEquiv R`. -/
@[simp, grind =] theorem coe_quadraticAlgebraEquiv_coeff
    (z : QuadraticAlgebra (puiseuxField R) (-1) 0) (q : ℚ) :
    ((puiseuxField.quadraticAlgebraEquiv R z : puiseuxField (QuadraticAlgebra R (-1) 0)) :
        HahnSeries ℚ (QuadraticAlgebra R (-1) 0)).coeff q =
      ⟨(z.re : HahnSeries ℚ R).coeff q, (z.im : HahnSeries ℚ R).coeff q⟩ := by
  rw [quadraticAlgebraEquiv_def]; apply QuadraticAlgebra.ext <;>
    simp [coeff_mul_single_zero, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

attribute [local instance] algebraQuadraticAlgebra in
/-- Real-part coefficient formula for `(TauCeti.puiseuxField.quadraticAlgebraEquiv R).symm`. -/
@[simp] theorem re_quadraticAlgebraEquiv_symm_coeff
    (f : puiseuxField (QuadraticAlgebra R (-1) 0)) (q : ℚ) :
    (((puiseuxField.quadraticAlgebraEquiv R).symm f).re : HahnSeries ℚ R).coeff q =
      ((f : HahnSeries ℚ (QuadraticAlgebra R (-1) 0)).coeff q).re := rfl

attribute [local instance] algebraQuadraticAlgebra in
/-- Imaginary-part coefficient formula for `(TauCeti.puiseuxField.quadraticAlgebraEquiv R).symm`. -/
@[simp] theorem im_quadraticAlgebraEquiv_symm_coeff
    (f : puiseuxField (QuadraticAlgebra R (-1) 0)) (q : ℚ) :
    (((puiseuxField.quadraticAlgebraEquiv R).symm f).im : HahnSeries ℚ R).coeff q =
      ((f : HahnSeries ℚ (QuadraticAlgebra R (-1) 0)).coeff q).im := rfl
end Complexification

attribute [local instance] algebraQuadraticAlgebra in
/-- Over any real closed field `R`, the Puiseux series field `TauCeti.puiseuxField R` is real
closed. -/
instance instIsRealClosed {R : Type*} [Field R] [IsRealClosed R] : IsRealClosed (puiseuxField R) :=
  have : Fact (¬ IsSquare (-1 : puiseuxField R)) := ⟨fun ⟨x, hx⟩ ↦
    HahnSeries.not_isSquare_neg_one_hahnSeries_iff.mpr IsRealClosed.not_isSquare_neg_one
      ⟨(x : HahnSeries ℚ R), congrArg Subtype.val hx⟩⟩
  have : IsAlgClosed (QuadraticAlgebra (puiseuxField R) (-1) 0) :=
    IsAlgClosed.of_ringEquiv _ _ (puiseuxField.quadraticAlgebraEquiv R).symm.toRingEquiv
  TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension
    (R := puiseuxField R) (K := QuadraticAlgebra (puiseuxField R) (-1) 0)

/-- The lexicographic linear order on `TauCeti.puiseuxField K` from `Lex (HahnSeries ℚ K)`. -/
noncomputable instance instLinearOrder {K : Type*} [Field K] [LinearOrder K] :
    LinearOrder (puiseuxField K) :=
  LinearOrder.lift' (fun x : puiseuxField K ↦ toLex (x : HahnSeries ℚ K))
    (toLex.injective.comp Subtype.val_injective)

/-- Non-strict order comparison on `TauCeti.puiseuxField K` via `Lex (HahnSeries ℚ K)`. -/
@[simp, grind =] theorem le_iff_toLex_le {K : Type*} [Field K] [LinearOrder K]
    {x y : puiseuxField K} : x ≤ y ↔ toLex (x : HahnSeries ℚ K) ≤ toLex (y : HahnSeries ℚ K) := .rfl

/-- Strict order comparison on `TauCeti.puiseuxField K` via `Lex (HahnSeries ℚ K)`. -/
@[simp, grind =] theorem lt_iff_toLex_lt {K : Type*} [Field K] [LinearOrder K]
    {x y : puiseuxField K} : x < y ↔ toLex (x : HahnSeries ℚ K) < toLex (y : HahnSeries ℚ K) := .rfl

/-- `TauCeti.puiseuxField K` is a strictly ordered ring under the lexicographic order. -/
instance instIsStrictOrderedRing {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsStrictOrderedRing (puiseuxField K) :=
  Function.Injective.isStrictOrderedRing (fun x : puiseuxField K ↦ toLex (x : HahnSeries ℚ K))
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl)

/-- Over an ordered real closed field `R`, the lexicographic linear order on
`TauCeti.puiseuxField R` coincides with `IsRealClosed.linearOrder (TauCeti.puiseuxField R)`. -/
theorem linearOrder_eq_isRealClosedLinearOrder (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] :
    (inferInstance : LinearOrder (puiseuxField R)) = IsRealClosed.linearOrder (puiseuxField R) :=
  IsRealClosed.linearOrder_unique inferInstance inferInstance

/-- Over any real closed field `R` (equipped with `IsRealClosed.linearOrder R`),
`IsRealClosed.linearOrder (TauCeti.puiseuxField R)` coincides with the lexicographic order. -/
theorem isRealClosed_le_iff_toLex_le {R : Type*} [Field R] [IsRealClosed R]
    (x y : puiseuxField R) : let := IsRealClosed.linearOrder R
    (IsRealClosed.linearOrder (puiseuxField R)).le x y ↔
      toLex (x : HahnSeries ℚ R) ≤ toLex (y : HahnSeries ℚ R) := by
  let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
  rw [← linearOrder_eq_isRealClosedLinearOrder R]; rfl

/-- For any strictly ordered field `K`, the level-`n` embedding `Lex K⸨X⸩ → TauCeti.puiseuxField K`
is strictly monotone for the lexicographic orders. -/
theorem levelEmbedding_strictMono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ+) : StrictMono (fun f : Lex K⸨X⸩ ↦ levelEmbedding K n (ofLex f)) := by
  let φ : Lex K⸨X⸩ →+* puiseuxField K := (levelEmbedding K n).toRingHom.comp
    { toFun := ofLex, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine ((monotone_iff_map_nonneg φ).mpr fun f hf ↦ ?_).strictMono_of_injective φ.injective
  rw [← HahnSeries.leadingCoeff_nonneg_iff] at hf
  rwa [le_iff_toLex_le, ZeroMemClass.coe_zero, toLex_zero, ← HahnSeries.leadingCoeff_nonneg_iff,
    ofLex_toLex, show (φ f : HahnSeries ℚ K) = LaurentSeries.ramifiedEmbedding K n (ofLex f) from
      coe_levelEmbedding n (ofLex f), HahnSeries.leadingCoeff_eq,
    LaurentSeries.order_ramifiedEmbedding, LaurentSeries.coeff_ramifiedEmbedding_intCast_div,
    ← HahnSeries.leadingCoeff_eq]

/-- In particular, `algebraMap (Lex K⸨X⸩) (TauCeti.puiseuxField K)` is strictly monotone. -/
theorem levelEmbedding_one_strictMono {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : StrictMono (algebraMap (Lex K⸨X⸩) (puiseuxField K)) :=
  fun _ _ h ↦ by
    simpa only [Lex.algebraMap_left_apply, algebraMap_laurentSeries_apply] using
      levelEmbedding_strictMono 1 h

/-- **Real closure of `R⸨X⸩`**: for any ordered real closed field `R`, `TauCeti.puiseuxField R` is a
real closure of lexicographically ordered `Lex R⸨X⸩` along the level-`1` embedding. -/
instance instIsRealClosureLexLaurentSeries (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] : IsRealClosure (Lex R⸨X⸩) (puiseuxField R) :=
  (isRealClosure_iff_strictMono (K := Lex R⸨X⸩) (R := puiseuxField R)).mpr
    ⟨inferInstance, (Lex.isAlgebraic_left_iff (R := R⸨X⸩) (A := puiseuxField R)).mpr
      (isAlgebraic_laurentSeries R), levelEmbedding_one_strictMono⟩
end TauCeti.puiseuxField

namespace LaurentSeries
/-- Coefficientwise `K⸨X⸩`-algebra structure on `R⸨X⸩` induced by `[Algebra K R]`. -/
noncomputable instance (priority := 900) instAlgebraOfAlgebra {K R : Type*}
    [CommSemiring K] [CommSemiring R] [Algebra K R] : Algebra K⸨X⸩ R⸨X⸩ :=
  (HahnSeries.mapRingHom (algebraMap K R)).toAlgebra

/-- Evaluation formula for `algebraMap K⸨X⸩ R⸨X⸩` induced by `LaurentSeries.instAlgebraOfAlgebra`.
-/
@[simp] theorem algebraMap_of_algebra_apply {K R : Type*} [CommSemiring K]
    [CommSemiring R] [Algebra K R] (f : K⸨X⸩) :
    algebraMap K⸨X⸩ R⸨X⸩ f = HahnSeries.mapRingHom (algebraMap K R) f := rfl

/-- If `algebraMap K R` is strictly monotone, `Lex K⸨X⸩ → Lex R⸨X⸩` is strictly monotone. -/
theorem map_strictMono {K R : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Algebra K R] (hι : StrictMono (algebraMap K R)) :
    StrictMono (algebraMap (Lex K⸨X⸩) (Lex R⸨X⸩)) := by
  refine ((monotone_iff_map_nonneg (algebraMap (Lex K⸨X⸩) (Lex R⸨X⸩))).mpr
      fun f hf ↦ ?_).strictMono_of_injective (algebraMap (Lex K⸨X⸩) (Lex R⸨X⸩)).injective
  rw [← HahnSeries.leadingCoeff_nonneg_iff] at hf ⊢
  change 0 ≤ (HahnSeries.mapRingHom (algebraMap K R) (ofLex f)).leadingCoeff
  rw [HahnSeries.mapRingHom_apply, HahnSeries.leadingCoeff_eq,
    HahnSeries.order_map_of_injective _ (algebraMap K R).injective, HahnSeries.map_coeff,
    ← HahnSeries.leadingCoeff_eq]
  exact (monotone_iff_map_nonneg (algebraMap K R)).mp hι.monotone _ hf
end LaurentSeries

namespace TauCeti.puiseuxField
/-- Coefficientwise followed by level-`1` `K⸨X⸩`-algebra structure on `TauCeti.puiseuxField R`. -/
noncomputable instance (priority := 900) instAlgebraOfAlgebraLaurentSeries {K R : Type*}
    [Field K] [Field R] [Algebra K R] : Algebra K⸨X⸩ (puiseuxField R) :=
  ((algebraMap R⸨X⸩ (puiseuxField R)).comp (HahnSeries.mapRingHom (algebraMap K R))).toAlgebra

/-- `K⸨X⸩`, `R⸨X⸩`, and `TauCeti.puiseuxField R` form a scalar tower. -/
instance instIsScalarTowerLaurentSeries {K R : Type*} [Field K] [Field R] [Algebra K R] :
    IsScalarTower K⸨X⸩ R⸨X⸩ (puiseuxField R) := IsScalarTower.of_algebraMap_eq' rfl

/-- Evaluation formula for `algebraMap K⸨X⸩ (TauCeti.puiseuxField R)`. -/
@[simp] theorem algebraMap_laurentSeries_of_algebra_apply {K R : Type*} [Field K] [Field R]
    [Algebra K R] (f : K⸨X⸩) : algebraMap K⸨X⸩ (puiseuxField R) f =
      levelEmbedding R 1 (HahnSeries.mapRingHom (algebraMap K R) f) :=
  algebraMap_laurentSeries_apply _

/-- If `algebraMap K R` is strictly monotone, `Lex K⸨X⸩ → puiseuxField R` is strictly monotone. -/
theorem mapLaurentSeries_strictMono {K R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
    (hι : StrictMono (algebraMap K R)) : StrictMono (algebraMap (Lex K⸨X⸩) (puiseuxField R)) :=
  fun f g hfg ↦ by
    have hstep := levelEmbedding_one_strictMono (LaurentSeries.map_strictMono hι hfg)
    simpa only [Lex.algebraMap_left_apply, Lex.algebraMap_right_apply, ofLex_toLex,
      LaurentSeries.algebraMap_of_algebra_apply, algebraMap_laurentSeries_of_algebra_apply,
      algebraMap_laurentSeries_apply] using hstep

/-- **Real closure of `K⸨X⸩` inside `TauCeti.puiseuxField R`**: when `R` is a real closure of `K`,
`algebraicClosure (Lex K⸨X⸩) (TauCeti.puiseuxField R)` is a real closure of `Lex K⸨X⸩`. -/
instance instIsRealClosureAlgebraicClosureLaurentSeries {K R : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R] [Algebra K R] [IsRealClosure K R] :
    IsRealClosure (Lex K⸨X⸩) (algebraicClosure (Lex K⸨X⸩) (puiseuxField R)) := by
  have : IsRealClosed R := IsRealClosure.toIsRealClosed K
  let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
  have hsm := mapLaurentSeries_strictMono (IsRealClosure.algebraMap_strictMono (K := K) (R := R))
  exact algebraicClosure.isRealClosure fun _ hf ↦
    IsSquare.of_nonneg (by simpa using hsm.monotone hf)

/-- When `R` is a real closure of `K`, `TauCeti.puiseuxField R` is a real closure of `Lex K⸨X⸩` iff
`R⸨X⸩` is algebraic over `K⸨X⸩`. -/
theorem isRealClosure_lex_laurentSeries_iff (K R : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R] [Algebra K R] [IsRealClosure K R] :
    IsRealClosure (Lex K⸨X⸩) (puiseuxField R) ↔ Algebra.IsAlgebraic K⸨X⸩ R⸨X⸩ := by
  have : IsRealClosed R := IsRealClosure.toIsRealClosed K
  let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
  have : Algebra.IsAlgebraic R⸨X⸩ (puiseuxField R) := isAlgebraic_laurentSeries R
  have hsm := mapLaurentSeries_strictMono (IsRealClosure.algebraMap_strictMono (K := K) (R := R))
  rw [isRealClosure_iff_strictMono, Lex.isAlgebraic_left_iff]
  exact ⟨fun ⟨_, _, _⟩ ↦ Algebra.IsAlgebraic.tower_bot K⸨X⸩ R⸨X⸩ (puiseuxField R),
    fun _ ↦ ⟨inferInstance, Algebra.IsAlgebraic.trans K⸨X⸩ R⸨X⸩ (puiseuxField R), hsm⟩⟩
end TauCeti.puiseuxField

namespace HahnSeries
section ValuationSubring
variable (Γ K : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]
/-- The canonical valuation subring `𝒪_Γ(K) = {f ∈ K⟦Γ⟧ | 0 ≤ f.orderTop}` of `HahnSeries Γ K`. -/
noncomputable def valuationSubring : ValuationSubring (HahnSeries Γ K) :=
  (HahnSeries.valuation Γ K).valuationSubring
variable {Γ K}
/-- Definitional unfolding of `HahnSeries.valuationSubring Γ K`. -/
theorem valuationSubring_def :
    valuationSubring Γ K = (HahnSeries.valuation Γ K).valuationSubring := rfl

/-- Membership criterion for `HahnSeries.valuationSubring Γ K`: `0 ≤ f.orderTop`. -/
@[simp, grind =] theorem mem_valuationSubring_iff {f : HahnSeries Γ K} :
    f ∈ valuationSubring Γ K ↔ 0 ≤ f.orderTop :=
  HahnSeries.mem_valuation_valuationSubring_iff f

/-- Membership in the maximal ideal of `HahnSeries.valuationSubring Γ K` holds iff
`0 < f.orderTop`. -/
theorem mem_maximalIdeal_valuationSubring_iff {f : valuationSubring Γ K} :
    f ∈ IsLocalRing.maximalIdeal (valuationSubring Γ K) ↔ 0 < (f : HahnSeries Γ K).orderTop := by
  change (⟨(f : HahnSeries Γ K), f.property⟩ : (HahnSeries.valuation Γ K).valuationSubring) ∈
    IsLocalRing.maximalIdeal (HahnSeries.valuation Γ K).valuationSubring ↔ _
  rw [Valuation.mem_maximalIdeal_iff, ← exp_zero, ← neg_zero, HahnSeries.valuation_lt_exp_neg_iff]
  rfl

/-- An element of `HahnSeries.valuationSubring Γ K` is a unit iff its `orderTop` equals `0`. -/
@[simp, grind =] theorem isUnit_valuationSubring_iff {f : valuationSubring Γ K} :
    IsUnit f ↔ (f : HahnSeries Γ K).orderTop = 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, mem_maximalIdeal_valuationSubring_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h (mem_valuationSubring_iff.mp f.property), fun h ↦ h.le⟩

variable (Γ K) in
/-- Constant-coefficient projection `f ↦ f.coeff 0` on `HahnSeries.valuationSubring Γ K`. -/
def constantCoeffHom : valuationSubring Γ K →+* K where
  toFun f := (f : HahnSeries Γ K).coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' f g := by
    exact coeff_zero_mul_of_nonneg (mem_valuationSubring_iff.mp f.property)
      (mem_valuationSubring_iff.mp g.property)

/-- Evaluation formula for `HahnSeries.constantCoeffHom Γ K`. -/
@[simp, grind =] theorem constantCoeffHom_apply (f : valuationSubring Γ K) :
    constantCoeffHom Γ K f = (f : HahnSeries Γ K).coeff 0 := rfl

/-- The kernel of `HahnSeries.constantCoeffHom Γ K` is the maximal ideal. -/
theorem ker_constantCoeffHom :
    RingHom.ker (constantCoeffHom Γ K) = IsLocalRing.maximalIdeal (valuationSubring Γ K) := by
  ext f
  rw [RingHom.mem_ker, constantCoeffHom_apply, mem_maximalIdeal_valuationSubring_iff,
    orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg (mem_valuationSubring_iff.mp f.property)]

/-- `HahnSeries.constantCoeffHom Γ K` is surjective, split by `single 0 c`. -/
theorem constantCoeffHom_surjective : Function.Surjective (constantCoeffHom Γ K) := fun c ↦
  ⟨⟨single 0 c, mem_valuationSubring_iff.mpr (zero_le_orderTop_single le_rfl c)⟩, by simp⟩

variable (Γ K) in
/-- Canonical ring isomorphism identifying the residue field of `HahnSeries.valuationSubring Γ K`
with `K` via constant-coefficient projection `f ↦ f.coeff 0`. -/
noncomputable def residueFieldEquiv : IsLocalRing.ResidueField (valuationSubring Γ K) ≃+* K :=
  (Ideal.quotEquivOfEq (ker_constantCoeffHom (Γ := Γ) (K := K)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (constantCoeffHom_surjective (Γ := Γ) (K := K)))

/-- Definitional unfolding of `HahnSeries.residueFieldEquiv Γ K`. -/
theorem residueFieldEquiv_def : residueFieldEquiv Γ K =
    (Ideal.quotEquivOfEq (ker_constantCoeffHom (Γ := Γ) (K := K)).symm).trans
      (RingHom.quotientKerEquivOfSurjective (constantCoeffHom_surjective (Γ := Γ) (K := K))) := rfl

/-- Evaluating `HahnSeries.residueFieldEquiv Γ K` on `IsLocalRing.residue _ f` extracts
`f.coeff 0`. -/
@[simp, grind =] theorem residueFieldEquiv_residue (f : valuationSubring Γ K) :
    residueFieldEquiv Γ K (IsLocalRing.residue _ f) = (f : HahnSeries Γ K).coeff 0 := rfl

/-- The inverse of `HahnSeries.residueFieldEquiv Γ K` sends `c : K` to the residue class of the
constant monomial `single 0 c`. -/
theorem residueFieldEquiv_symm_eq_residue (c : K) :
    ∃ f : valuationSubring Γ K, (f : HahnSeries Γ K) = single 0 c ∧
      (residueFieldEquiv Γ K).symm c = IsLocalRing.residue _ f :=
  ⟨⟨single 0 c, mem_valuationSubring_iff.mpr (zero_le_orderTop_single le_rfl c)⟩, rfl,
    (residueFieldEquiv Γ K).injective (by simp)⟩

/-- **Henselianity of Hahn series valuation rings**: for any field `K` and any linearly ordered
abelian group `Γ`, `HahnSeries.valuationSubring Γ K` is a Henselian local ring. -/
instance instHenselianLocalRing : HenselianLocalRing (valuationSubring Γ K) :=
  have : HenselianLocalRing (nonnegSubring Γ K) := henselianLocalRing_nonnegSubring_of_field
  (nonnegSubringRingEquivValuationSubring Γ K).toRingHom.henselianLocalRing_of_surjective
    (nonnegSubringRingEquivValuationSubring Γ K).surjective

variable (Γ K) in
/-- For any field `K`, linearly ordered abelian group `Γ`, and natural number `n`, the value group
`(HahnSeries.valuationSubring Γ K).ValueGroupˣ` is `n`-rootable if and only if `Γ` is
`n`-divisible. -/
theorem valueGroup_rootable_iff_divisible (n : ℕ) :
    (∀ u : (valuationSubring Γ K).ValueGroupˣ, ∃ v, v ^ n = u) ↔
      ∀ g : Γ, ∃ d : Γ, n • d = g := by
  set A := valuationSubring Γ K
  have hval_eq {x y : HahnSeries Γ K} (hx : x ≠ 0) (hy : y ≠ 0) :
      A.valuation x = A.valuation y ↔ x.order = y.order := by
    rw [ValuationSubring.valuation_eq_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hord ↦ ?_⟩
    · have ha0 : ((a : A) : HahnSeries Γ K).orderTop = 0 :=
        isUnit_valuationSubring_iff.mp a.isUnit
      have hmul : (((a : A) : HahnSeries Γ K) * y).orderTop = y.orderTop := by
        rw [orderTop_mul, ha0, zero_add]
      rw [show ((a : A) : HahnSeries Γ K) * y = x from ha] at hmul
      rwa [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hy,
        WithTop.coe_eq_coe] at hmul
    · have hu_ne : x * y⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hy)
      have hu_ord : (x * y⁻¹).order = 0 := by
        have hmul := order_mul_of_ne_zero
          (mul_ne_zero (leadingCoeff_ne_zero.mpr hu_ne) (leadingCoeff_ne_zero.mpr hy))
        rw [inv_mul_cancel_right₀ hy, hord] at hmul
        exact add_right_cancel (hmul.symm.trans (zero_add y.order).symm)
      have hu_ot : (x * y⁻¹).orderTop = 0 := by
        rw [← order_eq_orderTop_of_ne_zero hu_ne, hu_ord]; rfl
      have hu_mem : x * y⁻¹ ∈ A := mem_valuationSubring_iff.mpr hu_ot.ge
      have hu_unit : IsUnit (⟨x * y⁻¹, hu_mem⟩ : A) := isUnit_valuationSubring_iff.mpr hu_ot
      exact ⟨hu_unit.unit, inv_mul_cancel_right₀ hy x⟩
  have hval_single_ne (g : Γ) : A.valuation (single g (1 : K)) ≠ 0 :=
    (Valuation.zero_iff _).not.mpr (single_ne_zero one_ne_zero)
  refine ⟨fun hroot g ↦ ?_, fun hdiv u ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hroot (Units.mk0 (A.valuation (single g (1 : K))) (hval_single_ne g))
    obtain ⟨y, hy⟩ := A.valuation_surjective (v : A.ValueGroup)
    have hy0 : y ≠ 0 := fun h0 ↦ v.ne_zero (by rw [← hy, h0, map_zero])
    have heq : A.valuation (y ^ n) = A.valuation (single g (1 : K)) := by
      rw [map_pow, hy, ← Units.val_pow_eq_pow_val, hv]; rfl
    refine ⟨y.order, ?_⟩
    simpa [order_pow, order_single (one_ne_zero (α := K))] using
      (hval_eq (pow_ne_zero n hy0) (single_ne_zero one_ne_zero)).mp heq
  · obtain ⟨x, hx⟩ := A.valuation_surjective (u : A.ValueGroup)
    have hx0 : x ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hx, h0, map_zero])
    obtain ⟨d, hd⟩ := hdiv x.order
    refine ⟨Units.mk0 (A.valuation (single d (1 : K))) (hval_single_ne d), Units.ext ?_⟩
    change A.valuation (single d (1 : K)) ^ n = (u : A.ValueGroup)
    rw [← map_pow, single_pow, one_pow, hd, ← hx]
    exact (hval_eq (single_ne_zero one_ne_zero) hx0).mpr (order_single one_ne_zero)
end ValuationSubring

section MacLaneKrullRibemboim
/-- **Mac Lane–Krull–Ribemboim algebraic closedness theorem**: if `C` is an algebraically closed
field of characteristic zero and `Γ` is a divisible linearly ordered abelian group, then
`HahnSeries Γ C` is algebraically closed. -/
theorem isAlgClosed_of_divisible {Γ C : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field C] [IsAlgClosed C] [CharZero C]
    (hdiv : ∀ (g : Γ) (n : ℕ), 0 < n → ∃ d : Γ, n • d = g) : IsAlgClosed (HahnSeries Γ C) := by
  have : IsDivisibleBy Γ ℕ := ⟨fun g n hn ↦ hdiv g n (Nat.pos_of_ne_zero hn)⟩
  exact instIsAlgClosedHahnSeries

/-- Over any real closed field `R` and divisible linearly ordered abelian group `Γ`, the Hahn series
field `HahnSeries Γ R` is real closed. -/
theorem isRealClosed_of_divisible {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] [IsRealClosed R]
    (hdiv : ∀ (g : Γ) (n : ℕ), 0 < n → ∃ d : Γ, n • d = g) : IsRealClosed (HahnSeries Γ R) := by
  have : IsDivisibleBy Γ ℕ := ⟨fun g n hn ↦ hdiv g n (Nat.pos_of_ne_zero hn)⟩
  exact instIsRealClosedHahnSeries

/-- Conversely, if `HahnSeries Γ R` is real closed (for any field `R`), then `Γ` is divisible. -/
theorem divisible_of_isRealClosed (R : Type*) {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] [IsRealClosed (HahnSeries Γ R)]
    (g : Γ) (n : ℕ) (hn : 0 < n) : ∃ d : Γ, n • d = g :=
  (isDivisibleBy_of_isRealClosed_hahnSeries (Γ := Γ) (R := R)).exists_div g hn.ne'

/-- **Mac Lane–Krull–Ribemboim real-closedness characterization**: for any field `R` and
linearly ordered abelian group `Γ`, `HahnSeries Γ R` is real closed if and only if `R` is real
closed and `Γ` is divisible. -/
theorem isRealClosed_iff_divisible {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] :
    IsRealClosed (HahnSeries Γ R) ↔
      IsRealClosed R ∧ ∀ (g : Γ) (n : ℕ), 0 < n → ∃ d : Γ, n • d = g := by
  rw [isRealClosed_hahnSeries_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h g _ hn ↦ h.exists_div g hn.ne',
      fun h ↦ ⟨fun g n hn ↦ h g n (Nat.pos_of_ne_zero hn)⟩⟩

/-- When `R` is a strictly ordered field and `HahnSeries Γ R` is real closed, the lexicographic
linear order on `Lex (HahnSeries Γ R)` coincides with `IsRealClosed.linearOrder`. -/
theorem lexLinearOrder_eq_isRealClosedLinearOrder (Γ R : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed (HahnSeries Γ R)] : (inferInstance : LinearOrder (Lex (HahnSeries Γ R))) =
      IsRealClosed.linearOrder (Lex (HahnSeries Γ R)) :=
  IsRealClosed.linearOrder_unique inferInstance inferInstance

/-- For any strictly ordered field `R` and linearly ordered abelian group `Γ`,
`HahnSeries.valuationSubring Γ R` is order-convex for the lexicographic linear order on
`Lex (HahnSeries Γ R)`. -/
theorem isOrderConvex_valuationSubring_lex (Γ R : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Set.OrdConnected (toLex '' (valuationSubring Γ R : Set (HahnSeries Γ R))) := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x ⟨hax, hxb⟩
  refine ⟨ofLex x, ?_, toLex_ofLex x⟩
  change ofLex x ∈ valuationSubring Γ R
  rw [mem_valuationSubring_iff]
  by_contra! hlt
  have habs_le : |x| ≤ |toLex a| ∨ |x| ≤ |toLex b| := le_max_iff.mp <| abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (toLex a)).trans hax),
      hxb.trans ((le_abs_self (toLex b)).trans (le_max_right _ _))⟩
  rcases habs_le with hxa | hxb'
  · exact (HahnSeries.abs_lt_abs_of_orderTop_ofLex
      (hlt.trans_le (mem_valuationSubring_iff.mp ha))).not_ge hxa
  · exact (HahnSeries.abs_lt_abs_of_orderTop_ofLex
      (hlt.trans_le (mem_valuationSubring_iff.mp hb))).not_ge hxb'

/-- Whenever `Γ` is nontrivial, `Lex (HahnSeries Γ R)` over any strictly ordered field `R` is
non-Archimedean. -/
theorem not_archimedean_lex (Γ R : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Nontrivial Γ] [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ Archimedean (Lex (HahnSeries Γ R)) := by
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : Γ); have hg_pos : 0 < |g₀| := abs_pos.mpr hg₀; intro harch
  obtain ⟨n, hn⟩ := (archimedean_iff_nat_le (K := Lex (HahnSeries Γ R))).mp harch
    (toLex (single (-|g₀|) 1))
  have hsub := (HahnSeries.leadingCoeff_nonneg_iff).mpr (sub_nonneg.mpr hn)
  have hdiff : ofLex ((n : Lex (HahnSeries Γ R)) - toLex (single (-|g₀|) (1 : R))) =
      single (-|g₀|) (-1 : R) + single 0 (n : R) := by
    change single 0 (n : R) - single (-|g₀|) 1 = _; rw [sub_eq_add_neg, ← single_neg, add_comm]
  have hord_lt : (single (-|g₀|) (-1 : R)).orderTop < (single 0 (n : R)).orderTop := by
    rw [orderTop_single (neg_ne_zero.mpr (one_ne_zero (α := R)))]
    exact (WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr hg_pos)).trans_le
      (zero_le_orderTop_single le_rfl (n : R))
  rw [hdiff, leadingCoeff_add_eq_left hord_lt, leadingCoeff_of_single] at hsub; linarith

/-- For any strictly ordered field `R` and linearly ordered abelian group `Γ`, the
lexicographically ordered Hahn series field `Lex (HahnSeries Γ R)` is Archimedean if and only
if `Γ` is trivial (`Subsingleton Γ`) and `R` is Archimedean. -/
theorem archimedean_lex_iff (Γ R : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Archimedean (Lex (HahnSeries Γ R)) ↔ Subsingleton Γ ∧ Archimedean R := by
  refine ⟨fun harch ↦ ⟨?_, ?_⟩, fun ⟨hsub, harch⟩ ↦ ?_⟩
  · by_contra hns
    have : Nontrivial Γ := not_subsingleton_iff_nontrivial.mp hns
    exact not_archimedean_lex Γ R harch
  · refine (archimedean_iff_nat_le (K := R)).mpr fun r ↦ ?_
    obtain ⟨n, hn⟩ := (archimedean_iff_nat_le (K := Lex (HahnSeries Γ R))).mp harch
      (toLex (single (0 : Γ) r))
    refine ⟨n, ?_⟩
    have hnonneg := (HahnSeries.leadingCoeff_nonneg_iff).mpr (sub_nonneg.mpr hn)
    have hdiff : ofLex ((n : Lex (HahnSeries Γ R)) - toLex (single (0 : Γ) r)) =
        single 0 ((n : R) - r) := by
      change single (0 : Γ) (n : R) - single 0 r = _
      rw [sub_eq_add_neg, sub_eq_add_neg, ← single_neg, single_add]
    rw [hdiff, leadingCoeff_of_single] at hnonneg; linarith
  · refine (archimedean_iff_nat_le (K := Lex (HahnSeries Γ R))).mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := (archimedean_iff_nat_le (K := R)).mp harch ((ofLex x).coeff 0)
    refine ⟨n, sub_nonneg.mp <| (HahnSeries.leadingCoeff_nonneg_iff).mp ?_⟩
    have hdiff : ofLex ((n : Lex (HahnSeries Γ R)) - x) =
        single (0 : Γ) ((n : R) - (ofLex x).coeff 0) := by
      apply HahnSeries.ext; funext g; rw [Subsingleton.elim g 0]
      change (single (0 : Γ) (n : R) - ofLex x).coeff 0 = _
      simp
    rw [hdiff, leadingCoeff_of_single]; linarith

/-- Every Archimedean-bounded element `|toLex f| ≤ n` (`n : ℕ`) of `HahnSeries Γ R` belongs to
`HahnSeries.valuationSubring Γ R`. -/
theorem archimedeanSet_subset_valuationSubring (Γ R : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    {f : HahnSeries Γ R | ∃ n : ℕ, |toLex f| ≤ (n : Lex (HahnSeries Γ R))} ⊆
      (valuationSubring Γ R : Set (HahnSeries Γ R)) := by
  rintro f ⟨n, hn⟩; change f ∈ valuationSubring Γ R; rw [mem_valuationSubring_iff]; by_contra! hlt
  have hgt := HahnSeries.abs_lt_abs_of_orderTop_ofLex
    (show (ofLex |toLex f|).orderTop < (ofLex ((n : ℕ) : Lex (HahnSeries Γ R))).orderTop by
      rw [HahnSeries.orderTop_abs, ofLex_toLex]
      exact hlt.trans_le (zero_le_orderTop_single le_rfl (n : R)))
  rw [abs_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hgt; exact hgt.not_ge hn

/-- The set `{f : HahnSeries Γ R | ∃ n : ℕ, |toLex f| ≤ n}` coincides with
`HahnSeries.valuationSubring Γ R` if and only if `R` is Archimedean. -/
theorem archimedeanSet_eq_valuationSubring_iff (Γ R : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ({f : HahnSeries Γ R | ∃ n : ℕ, |toLex f| ≤ (n : Lex (HahnSeries Γ R))} =
      (valuationSubring Γ R : Set (HahnSeries Γ R))) ↔ Archimedean R := by
  refine ⟨fun heq ↦ (archimedean_iff_nat_le (K := R)).mpr fun r ↦ ?_, fun harch ↦ ?_⟩
  · have hmem : single (0 : Γ) r ∈ (valuationSubring Γ R : Set (HahnSeries Γ R)) :=
      mem_valuationSubring_iff.mpr (zero_le_orderTop_single le_rfl r)
    rw [← heq] at hmem; obtain ⟨n, hn⟩ := hmem; refine ⟨n, ?_⟩
    have hnonneg := (HahnSeries.leadingCoeff_nonneg_iff).mpr
      (sub_nonneg.mpr ((le_abs_self _).trans hn))
    have hdiff : ofLex ((n : Lex (HahnSeries Γ R)) - toLex (single (0 : Γ) r)) =
        single 0 ((n : R) - r) := by
      change single (0 : Γ) (n : R) - single 0 r = _; rw [sub_eq_add_neg, sub_eq_add_neg,
        ← single_neg, single_add]
    rw [hdiff, leadingCoeff_of_single] at hnonneg; linarith
  · refine Set.Subset.antisymm (archimedeanSet_subset_valuationSubring Γ R) fun f hf ↦ ?_
    change f ∈ valuationSubring Γ R at hf; rw [mem_valuationSubring_iff] at hf
    obtain ⟨n, hn⟩ := (archimedean_iff_nat_lt (K := R)).mp harch |(f.coeff 0)|; refine ⟨n + 1, ?_⟩
    set b := (((n + 1 : ℕ) : Lex (HahnSeries Γ R)) - |toLex f|)
    have habs_c : (ofLex |toLex f|).coeff 0 ≤ |f.coeff 0| := by
      rcases le_total (toLex f) 0 with hle | hge
      · rw [abs_of_nonpos hle, ofLex_neg, ofLex_toLex, HahnSeries.coeff_neg]; exact neg_le_abs _
      · rw [abs_of_nonneg hge, ofLex_toLex]; exact le_abs_self _
    have hc_pos : 0 < (ofLex b).coeff 0 := by
      have hc_diff : (ofLex b).coeff 0 = ((n : R) + 1) - (ofLex |toLex f|).coeff 0 := by
        change (single (0 : Γ) ((n + 1 : ℕ) : R) - ofLex |toLex f|).coeff 0 = _
        rw [HahnSeries.coeff_sub, coeff_single_same, Nat.cast_add, Nat.cast_one]
      rw [hc_diff]; linarith
    have hord0 : (ofLex b).order = 0 := by
      refine le_antisymm (order_le_of_coeff_ne_zero hc_pos.ne') ?_
      have hmin : (0 : WithTop Γ) ≤ (ofLex b).orderTop := by
        rw [ofLex_sub, sub_eq_add_neg]; exact (le_min (zero_le_orderTop_single le_rfl _)
          (by rwa [orderTop_neg, HahnSeries.orderTop_abs, ofLex_toLex])).trans
          min_orderTop_le_orderTop_add
      rwa [← order_eq_orderTop_of_ne_zero (ne_zero_of_coeff_ne_zero hc_pos.ne'),
        WithTop.coe_nonneg] at hmin
    exact (sub_pos.mp ((HahnSeries.leadingCoeff_pos_iff).mp
      (by rw [leadingCoeff_eq, hord0]; exact hc_pos))).le
end MacLaneKrullRibemboim

/-- Level-`1` `R⸨X⸩`-algebra structure on `HahnSeries ℚ R` via
`LaurentSeries.ramifiedEmbedding R 1`. -/
noncomputable instance instAlgebraLaurentSeriesRat (R : Type*) [Field R] :
    Algebra R⸨X⸩ (HahnSeries ℚ R) := (LaurentSeries.ramifiedEmbedding R 1).toRingHom.toAlgebra

/-- `R`, `R⸨X⸩`, and `HahnSeries ℚ R` form a scalar tower. -/
instance instIsScalarTowerLaurentSeriesRat (R : Type*) [Field R] :
    IsScalarTower R R⸨X⸩ (HahnSeries ℚ R) where
  smul_assoc r f g := by
    change LaurentSeries.ramifiedEmbedding R 1 (r • f) * g =
      r • (LaurentSeries.ramifiedEmbedding R 1 f * g)
    rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul, AlgHom.commutes]
    change HahnSeries.ofPowerSeries ℚ R (algebraMap R (PowerSeries R) r) *
        LaurentSeries.ramifiedEmbedding R 1 f * g = _
    rw [PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, C_mul_eq_smul, smul_mul_assoc]

/-- `R⸨X⸩`, `TauCeti.puiseuxField R`, and `HahnSeries ℚ R` form a scalar tower. -/
instance instIsScalarTowerPuiseuxHahnRat (R : Type*) [Field R] :
    IsScalarTower R⸨X⸩ (TauCeti.puiseuxField R) (HahnSeries ℚ R) where
  smul_assoc f x y := by
    change ((algebraMap R⸨X⸩ (TauCeti.puiseuxField R) f * x : TauCeti.puiseuxField R) :
        HahnSeries ℚ R) * y = LaurentSeries.ramifiedEmbedding R 1 f * ((x : HahnSeries ℚ R) * y)
    rw [IntermediateField.coe_mul, TauCeti.puiseuxField.coe_algebraMap_laurentSeries, mul_assoc]

/-- Rational Hahn series over a real closed field `R` form a real closed field. -/
instance instIsRealClosedRat {R : Type*} [Field R] [IsRealClosed R] :
    IsRealClosed (HahnSeries ℚ R) := isRealClosed_of_divisible fun q n hn ↦
  ⟨q / n, by rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]⟩
end HahnSeries

namespace TauCeti
/-- Over any real closed field `R`, `TauCeti.puiseuxField R` inside `HahnSeries ℚ R` coincides with
the relative algebraic closure of `R⸨X⸩` inside `HahnSeries ℚ R`. -/
theorem puiseuxField_eq_algebraicClosure_laurentSeries (R : Type*) [Field R] [IsRealClosed R] :
    puiseuxField R = (algebraicClosure R⸨X⸩ (HahnSeries ℚ R)).restrictScalars R := by
  ext x; rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp0, hpx⟩ ↦ ?_⟩
  · obtain ⟨p, hp0, hpx⟩ := (puiseuxField.isAlgebraic_laurentSeries R).isAlgebraic ⟨x, hx⟩
    have hv := congrArg (IsScalarTower.toAlgHom R⸨X⸩ (puiseuxField R) (HahnSeries ℚ R)) hpx
    rw [← aeval_algHom_apply, map_zero] at hv; exact ⟨p, hp0, hv⟩
  · have hx_over_P : IsAlgebraic (puiseuxField R) x :=
      ⟨p.map (algebraMap R⸨X⸩ (puiseuxField R)), Polynomial.map_ne_zero hp0,
        by rwa [aeval_map_algebraMap]⟩
    have hbot : algebraicClosure (puiseuxField R) (HahnSeries ℚ R) = ⊥ := by
      let := IsRealClosed.linearOrder (HahnSeries ℚ R)
      have := IsRealClosed.isStrictOrderedRing (HahnSeries ℚ R)
      exact IsRealClosed.algebraicClosure_eq_bot
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp (hbot ▸ mem_algebraicClosure_iff.mpr hx_over_P)
    exact y.property

/-- Over any real closed field `R`, `TauCeti.puiseuxField R` is a proper real closed subfield of
`HahnSeries ℚ R` coinciding with the relative algebraic closure of `R⸨X⸩`. -/
theorem puiseuxField_proper_isRealClosed_hahnSeries (R : Type*) [Field R] [IsRealClosed R] :
    IsRealClosed (puiseuxField R) ∧ IsRealClosed (HahnSeries ℚ R) ∧ puiseuxField R < ⊤ ∧
      puiseuxField R = (algebraicClosure R⸨X⸩ (HahnSeries ℚ R)).restrictScalars R :=
  ⟨inferInstance, inferInstance, puiseuxField_lt_top R,
    puiseuxField_eq_algebraicClosure_laurentSeries R⟩
end TauCeti

namespace LaurentSeries
/-- Separating witness: the formal Laurent series field `ℝ⸨X⸩` is semireal and strictly ordered via
`Lex ℝ⸨X⸩`, yet `¬ IsRealClosed ℝ⸨X⸩` because `ℤ` is not divisible (`X` has no square root). -/
theorem isSemireal_and_not_isRealClosed_real :
    IsSemireal ℝ⸨X⸩ ∧ IsStrictOrderedRing (Lex ℝ⸨X⸩) ∧ ¬ IsRealClosed ℝ⸨X⸩ :=
  ⟨inferInstanceAs (IsSemireal (Lex ℝ⸨X⸩)), inferInstance,
    HahnSeries.not_isRealClosed_hahnSeries_int_real⟩
end LaurentSeries

end
