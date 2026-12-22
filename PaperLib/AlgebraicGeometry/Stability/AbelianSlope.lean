module

public import PaperLib.AlgebraicGeometry.Stability.CentralCharge
public import Mathlib.CategoryTheory.Simple
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Rudakov Abelian Slope Stability, Schur's Lemma, and Bridgeland Pre-Stability Conditions

Additive rank-degree pairs `(rk, deg)` over linearly ordered commutative rings, stability functions
`Z : TauCeti.AbelianK0 C →+ ℂ` mapping nonzero objects into `Complex.MemSemiClosedUpperHalfPlane`,
and Bridgeland pre-stability conditions `(Z, P)` on pretriangulated and triangulated categories.

## Main declarations

- `CategoryTheory.IsAdditiveRankDegree`, `CategoryTheory.IsRudakovSemistable`,
  `CategoryTheory.IsRudakovStable`, `CategoryTheory.AbelianStabilityFunction`,
  `CategoryTheory.IsZSemistable`, `CategoryTheory.IsZStable`,
  `CategoryTheory.AbelianStabilityFunction.ofRankDegree`.
- `CategoryTheory.isRudakovSemistable_iff_epi`, `CategoryTheory.isRudakovStable_iff_epi`,
  `CategoryTheory.IsRudakovSemistable.hom_eq_zero`,
  `CategoryTheory.IsRudakovStable.isIso_of_ne_zero`,
  `CategoryTheory.IsRudakovStable.endDivisionRing`, `CategoryTheory.IsRudakovStable.endAlgEquiv`.
- `CategoryTheory.Triangulated.BridgelandPreStability`,
  `CategoryTheory.Triangulated.BridgelandPreStability.HasSupportProperty`,
  `CategoryTheory.Triangulated.BridgelandPreStability.slice_iff_of_sliceIoc`,
  `CategoryTheory.Triangulated.BridgelandPreStability.shiftScale`.

## References

* Pierre Colmez, Wiesława Nizioł, *On the cohomology of p-adic analytic spaces, II: The $C_{\rm
  st}$-conjecture*, arXiv:2108.12785 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory
open Category Limits Preadditive ZeroObject
universe w v u

/-! ### Additive rank-degree pairs and Rudakov slope stability -/

section RankDegreeDefs
variable {C : Type u} [Category.{v} C] [Abelian C] {G : Type*} [AddCommMonoid G] [PartialOrder G]
/-- An additive rank-degree pair `(rk, deg)` on an abelian category `C`: isomorphism-invariant,
short-exact-additive maps into `ℕ` and `G` with `rk X = 0 → ¬ IsZero X → 0 < deg X`. -/
class IsAdditiveRankDegree (rk : C → ℕ) (deg : C → G) : Prop where
  /-- Rank is invariant under isomorphisms in `C`. -/
  rk_congr ⦃X Y : C⦄ (e : X ≅ Y) : rk X = rk Y
  /-- Degree is invariant under isomorphisms in `C`. -/
  deg_congr ⦃X Y : C⦄ (e : X ≅ Y) : deg X = deg Y
  /-- Rank is additive on short exact sequences in `C`. -/
  rk_shortExact ⦃S : ShortComplex C⦄ (hS : S.ShortExact) : rk S.X₂ = rk S.X₁ + rk S.X₃
  /-- Degree is additive on short exact sequences in `C`. -/
  deg_shortExact ⦃S : ShortComplex C⦄ (hS : S.ShortExact) : deg S.X₂ = deg S.X₁ + deg S.X₃
  /-- Every nonzero object of rank zero has strictly positive degree. -/
  deg_pos_of_rk_eq_zero ⦃X : C⦄ : rk X = 0 → ¬ IsZero X → 0 < deg X
end RankDegreeDefs

section RudakovSlopeDefs
variable {C : Type u} [Category.{v} C] {G : Type*} [Semiring G] [Preorder G]
/-- An object `X` is Rudakov slope-semistable if `¬ IsZero X` and `deg Y * rk X ≤ deg X * rk Y`
for every monomorphism `i : Y ⟶ X`. -/
def IsRudakovSemistable (rk : C → ℕ) (deg : C → G) (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i], deg Y * (rk X : G) ≤ deg X * (rk Y : G)

/-- Definitional expansion of `CategoryTheory.IsRudakovSemistable`. -/
theorem isRudakovSemistable_def (rk : C → ℕ) (deg : C → G) (X : C) :
    IsRudakovSemistable rk deg X = (¬ IsZero X ∧
      ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i], deg Y * (rk X : G) ≤ deg X * (rk Y : G)) := (rfl)

/-- Characterization of Rudakov slope-semistability. -/
@[grind =] theorem isRudakovSemistable_iff {rk : C → ℕ} {deg : C → G} {X : C} :
    IsRudakovSemistable rk deg X ↔ ¬ IsZero X ∧
      ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i], deg Y * (rk X : G) ≤ deg X * (rk Y : G) := Iff.rfl

/-- An object `X` is Rudakov slope-stable if `¬ IsZero X` and `deg Y * rk X < deg X * rk Y` for
every non-isomorphic monomorphism `i : Y ⟶ X` with `¬ IsZero Y`. -/
def IsRudakovStable (rk : C → ℕ) (deg : C → G) (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i],
    ¬ IsZero Y → ¬ IsIso i → deg Y * (rk X : G) < deg X * (rk Y : G)

/-- Definitional expansion of `CategoryTheory.IsRudakovStable`. -/
theorem isRudakovStable_def (rk : C → ℕ) (deg : C → G) (X : C) :
    IsRudakovStable rk deg X = (¬ IsZero X ∧ ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i],
      ¬ IsZero Y → ¬ IsIso i → deg Y * (rk X : G) < deg X * (rk Y : G)) := (rfl)

/-- Characterization of Rudakov slope-stability. -/
@[grind =] theorem isRudakovStable_iff {rk : C → ℕ} {deg : C → G} {X : C} :
    IsRudakovStable rk deg X ↔ ¬ IsZero X ∧ ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i],
      ¬ IsZero Y → ¬ IsIso i → deg Y * (rk X : G) < deg X * (rk Y : G) := Iff.rfl

/-- Every simple object is Rudakov slope-stable for any `(rk, deg)`. -/
theorem IsRudakovStable.of_simple [HasZeroMorphisms C] (rk : C → ℕ) (deg : C → G) (X : C)
    [Simple X] : IsRudakovStable rk deg X :=
  ⟨Simple.not_isZero X, fun Y i _ hY hi ↦ (hY ((IsZero.iff_id_eq_zero Y).mpr
    ((cancel_mono i).mp (by simp [mono_to_simple_zero_of_not_iso hi])))).elim⟩
end RudakovSlopeDefs

/-! ### Quotient duality, Hom-vanishing, and Schur's lemma for Rudakov stability -/

section RudakovExactHelpers
variable {C : Type u} [Category.{v} C] [Abelian C] {G : Type*} [AddCommGroup G] [PartialOrder G]
private lemma shortExact_of_isZero {X : C} (hX : IsZero X) :
    (ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) comp_zero).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ hX)
    ⟨fun _ _ _ ↦ hX.eq_of_tgt _ _⟩ ⟨fun _ _ _ ↦ hX.eq_of_src _ _⟩

/-- Any zero object has rank `0` under an additive rank-degree pair. -/
theorem IsAdditiveRankDegree.rk_eq_zero_of_isZero (rk : C → ℕ) (deg : C → G)
    [IsAdditiveRankDegree rk deg] {X : C} (hX : IsZero X) : rk X = 0 := by
  have h := IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg) (shortExact_of_isZero hX)
  dsimp at h; omega

/-- Any zero object has degree `0` under an additive rank-degree pair. -/
theorem IsAdditiveRankDegree.deg_eq_zero_of_isZero (rk : C → ℕ) (deg : C → G)
    [IsAdditiveRankDegree rk deg] {X : C} (hX : IsZero X) : deg X = 0 := by
  have h := IsAdditiveRankDegree.deg_shortExact (rk := rk) (deg := deg) (shortExact_of_isZero hX)
  dsimp at h; exact left_eq_add.mp h

private lemma shortExact_cokernel {Y X : C} (i : Y ⟶ X) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

private lemma shortExact_kernel {X Q : C} (p : X ⟶ Q) [Epi p] :
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
end RudakovExactHelpers

section RudakovIsoInvariance
variable {C : Type u} [Category.{v} C] [Abelian C] {G : Type*} [Ring G] [PartialOrder G]
  {rk : C → ℕ} {deg : C → G} [IsAdditiveRankDegree rk deg]
/-- Every Rudakov slope-stable object is Rudakov slope-semistable. -/
theorem IsRudakovStable.isRudakovSemistable {X : C} (hX : IsRudakovStable rk deg X) :
    IsRudakovSemistable rk deg X := by
  refine ⟨hX.1, fun Y i _ ↦ ?_⟩
  by_cases hY : IsZero Y
  · rw [IsAdditiveRankDegree.rk_eq_zero_of_isZero rk deg hY,
      IsAdditiveRankDegree.deg_eq_zero_of_isZero rk deg hY]; simp
  · by_cases hi : IsIso i
    · rw [IsAdditiveRankDegree.rk_congr (rk := rk) (deg := deg) (asIso i),
        IsAdditiveRankDegree.deg_congr (rk := rk) (deg := deg) (asIso i)]
    · exact (hX.2 i hY hi).le

/-- Rudakov slope-semistability is invariant under isomorphism. -/
theorem IsRudakovSemistable.of_iso {X X' : C} (hX : IsRudakovSemistable rk deg X) (e : X ≅ X') :
    IsRudakovSemistable rk deg X' :=
  ⟨fun h0 ↦ hX.1 (h0.of_iso e), fun _ i _ ↦ by
    rw [← IsAdditiveRankDegree.rk_congr (rk := rk) (deg := deg) e,
      ← IsAdditiveRankDegree.deg_congr (rk := rk) (deg := deg) e]; exact hX.2 (i ≫ e.inv)⟩

/-- Isomorphic objects have equivalent Rudakov slope-semistability. -/
theorem isRudakovSemistable_congr {X X' : C} (e : X ≅ X') :
    IsRudakovSemistable rk deg X ↔ IsRudakovSemistable rk deg X' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Rudakov slope-stability is invariant under isomorphism. -/
theorem IsRudakovStable.of_iso {X X' : C} (hX : IsRudakovStable rk deg X) (e : X ≅ X') :
    IsRudakovStable rk deg X' := by
  refine ⟨fun h0 ↦ hX.1 (h0.of_iso e), fun Y i _ hY hi ↦ ?_⟩
  rw [← IsAdditiveRankDegree.rk_congr (rk := rk) (deg := deg) e,
    ← IsAdditiveRankDegree.deg_congr (rk := rk) (deg := deg) e]
  refine hX.2 (i ≫ e.inv) hY fun hIso ↦ hi ?_
  simpa using (inferInstance : IsIso ((i ≫ e.inv) ≫ e.hom))

/-- Isomorphic objects have equivalent Rudakov slope-stability. -/
theorem isRudakovStable_congr {X X' : C} (e : X ≅ X') :
    IsRudakovStable rk deg X ↔ IsRudakovStable rk deg X' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩
end RudakovIsoInvariance

private lemma cross_sub_eq_of_add {G : Type*} [CommRing G] {rX r₁ r₂ : ℕ} {dX d₁ d₂ : G}
    (hr : rX = r₁ + r₂) (hd : dX = d₁ + d₂) :
    dX * (r₂ : G) - d₂ * (rX : G) = d₁ * (rX : G) - dX * (r₁ : G) := by
  rw [hr, hd]; push_cast; ring

section RudakovTheory
variable {C : Type u} [Category.{v} C] [Abelian C]
  {G : Type*} [CommRing G] [LinearOrder G] [IsStrictOrderedRing G]
  {rk : C → ℕ} {deg : C → G} [IsAdditiveRankDegree rk deg]
/-- Epimorphism characterization of Rudakov slope-semistability. -/
theorem isRudakovSemistable_iff_epi {X : C} :
    IsRudakovSemistable rk deg X ↔
      ¬ IsZero X ∧ ∀ ⦃Q : C⦄ (p : X ⟶ Q) [Epi p], deg X * (rk Q : G) ≤ deg Q * (rk X : G) := by
  refine and_congr_right fun _ ↦ ⟨fun hsub _ p _ ↦ ?_, fun hquot _ i _ ↦ ?_⟩
  · linarith [hsub (kernel.ι p), cross_sub_eq_of_add
      (IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg) (shortExact_kernel p))
      (IsAdditiveRankDegree.deg_shortExact (rk := rk) (deg := deg) (shortExact_kernel p))]
  · linarith [hquot (cokernel.π i), cross_sub_eq_of_add
      (IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg) (shortExact_cokernel i))
      (IsAdditiveRankDegree.deg_shortExact (rk := rk) (deg := deg) (shortExact_cokernel i))]

/-- Epimorphism characterization of Rudakov slope-stability. -/
theorem isRudakovStable_iff_epi {X : C} :
    IsRudakovStable rk deg X ↔ ¬ IsZero X ∧ ∀ ⦃Q : C⦄ (p : X ⟶ Q) [Epi p],
      ¬ IsZero Q → ¬ IsIso p → deg X * (rk Q : G) < deg Q * (rk X : G) := by
  refine and_congr_right fun _ ↦ ⟨fun hsub Q p _ hQ hp ↦ ?_, fun hquot Y i _ hY hi ↦ ?_⟩
  · have hK0 : ¬ IsZero (kernel p) := fun hZ ↦ hp (@isIso_of_mono_of_epi _ _ _ _ _ p
      (Preadditive.mono_of_kernel_zero (hZ.eq_of_src (kernel.ι p) 0)) inferInstance)
    have hKiso : ¬ IsIso (kernel.ι p) := fun _ ↦
      hQ ((IsZero.iff_id_eq_zero Q).mpr ((cancel_epi p).mp (by simp [eq_zero_of_epi_kernel p])))
    linarith [hsub (kernel.ι p) hK0 hKiso, cross_sub_eq_of_add
      (IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg) (shortExact_kernel p))
      (IsAdditiveRankDegree.deg_shortExact (rk := rk) (deg := deg) (shortExact_kernel p))]
  · have hQ0 : ¬ IsZero (cokernel i) := fun hZ ↦ hi (@isIso_of_mono_of_epi _ _ _ _ _ i inferInstance
      (Preadditive.epi_of_cokernel_zero (hZ.eq_of_tgt (cokernel.π i) 0)))
    have hQiso : ¬ IsIso (cokernel.π i) := fun _ ↦
      hY ((IsZero.iff_id_eq_zero Y).mpr ((cancel_mono i).mp (by simp [eq_zero_of_mono_cokernel i])))
    linarith [hquot (cokernel.π i) hQ0 hQiso, cross_sub_eq_of_add
      (IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg) (shortExact_cokernel i))
      (IsAdditiveRankDegree.deg_shortExact (rk := rk) (deg := deg) (shortExact_cokernel i))]

/-- Torsion-freeness of positive-rank Rudakov slope-semistable objects. -/
theorem IsRudakovSemistable.rk_pos_of_mono {X : C} (hX : IsRudakovSemistable rk deg X)
    (hrkX : 0 < rk X) ⦃Y : C⦄ (i : Y ⟶ X) [Mono i] (hY : ¬ IsZero Y) : 0 < rk Y := by
  refine Nat.pos_of_ne_zero fun hrkY ↦ ?_
  have hdegY := IsAdditiveRankDegree.deg_pos_of_rk_eq_zero (rk := rk) (deg := deg) hrkY hY
  have hle := hX.2 i; rw [hrkY, Nat.cast_zero, mul_zero] at hle
  exact (mul_pos hdegY (Nat.cast_pos.mpr hrkX)).not_ge hle

/-- A rank-zero object `X` is Rudakov slope-semistable if and only if `¬ IsZero X`. -/
theorem isRudakovSemistable_iff_of_rk_eq_zero {X : C} (hrkX : rk X = 0) :
    IsRudakovSemistable rk deg X ↔ ¬ IsZero X :=
  ⟨fun h ↦ h.1, fun hX ↦ ⟨hX, fun Y i _ ↦ by
    have hrk := IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg)
      (shortExact_cokernel i); dsimp at hrk; simp [hrkX, show rk Y = 0 by omega]⟩⟩

/-- A rank-zero object `X` is Rudakov slope-stable if and only if `X` is simple. -/
theorem isRudakovStable_iff_simple_of_rk_eq_zero {X : C} (hrkX : rk X = 0) :
    IsRudakovStable rk deg X ↔ Simple X := by
  refine ⟨fun hX ↦ ⟨fun {Y} i _ ↦ ⟨fun hIso hi0 ↦ ?_, fun hi0 ↦ ?_⟩⟩,
    fun _ ↦ IsRudakovStable.of_simple rk deg X⟩
  · let e : Y ≅ X := asIso i
    exact hX.1 ((IsZero.iff_id_eq_zero X).mpr
      (by rw [← e.inv_hom_id, show e.hom = i from rfl, hi0, comp_zero]))
  · by_contra hnotIso
    have hlt := hX.2 i (fun hZ ↦ hi0 (hZ.eq_of_src i 0)) hnotIso
    have hrk := IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg)
      (shortExact_cokernel i); dsimp at hrk; simp [hrkX, show rk Y = 0 by omega] at hlt

/-- Hom-vanishing for Rudakov slope-semistable objects: if `deg Y * rk X < deg X * rk Y`, every
morphism `f : X ⟶ Y` vanishes. -/
theorem IsRudakovSemistable.hom_eq_zero {X Y : C} (hX : IsRudakovSemistable rk deg X)
    (hY : IsRudakovSemistable rk deg Y) (hslope : deg Y * (rk X : G) < deg X * (rk Y : G))
    (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  have hI : ¬ IsZero (Limits.image f) := fun hZ ↦
    hf (by rw [← Limits.image.fac f, hZ.eq_of_src (Limits.image.ι f) 0, comp_zero])
  have hXI := (isRudakovSemistable_iff_epi.mp hX).2 (Limits.factorThruImage f)
  have hIY := hY.2 (Limits.image.ι f)
  rcases Nat.eq_zero_or_pos (rk (Limits.image f)) with hrkI | hrkI
  · have hrkY : rk Y = 0 := Nat.eq_zero_of_not_pos fun hrkY ↦
      (hY.rk_pos_of_mono hrkY (Limits.image.ι f) hI).ne' hrkI
    have hdegY := IsAdditiveRankDegree.deg_pos_of_rk_eq_zero (rk := rk) (deg := deg) hrkY hY.1
    rw [hrkY, Nat.cast_zero, mul_zero] at hslope
    exact (mul_nonneg hdegY.le (Nat.cast_nonneg (rk X))).not_gt hslope
  · linarith [mul_lt_mul_of_pos_right hslope (Nat.cast_pos.mpr hrkI),
      mul_le_mul_of_nonneg_right hXI (Nat.cast_nonneg (rk Y)),
      mul_le_mul_of_nonneg_right hIY (Nat.cast_nonneg (rk X))]

/-- Equal-slope rigidity for Rudakov slope-stable objects: if `deg X * rk Y = deg Y * rk X`, every
nonzero morphism `f : X ⟶ Y` is an isomorphism. -/
theorem IsRudakovStable.isIso_of_ne_zero {X Y : C} (hX : IsRudakovStable rk deg X)
    (hY : IsRudakovStable rk deg Y) (hslope : deg X * (rk Y : G) = deg Y * (rk X : G))
    {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  rcases Nat.eq_zero_or_pos (rk X) with hrkX | hrkX <;>
    rcases Nat.eq_zero_or_pos (rk Y) with hrkY | hrkY
  · have : Simple X := (isRudakovStable_iff_simple_of_rk_eq_zero (rk := rk) (deg := deg) hrkX).mp hX
    have : Simple Y := (isRudakovStable_iff_simple_of_rk_eq_zero (rk := rk) (deg := deg) hrkY).mp hY
    exact isIso_of_hom_simple hf
  · have hdegX := IsAdditiveRankDegree.deg_pos_of_rk_eq_zero (rk := rk) (deg := deg) hrkX hX.1
    rw [hrkX, Nat.cast_zero, mul_zero] at hslope
    exact ((mul_pos hdegX (Nat.cast_pos.mpr hrkY)).ne' hslope).elim
  · have hdegY := IsAdditiveRankDegree.deg_pos_of_rk_eq_zero (rk := rk) (deg := deg) hrkY hY.1
    rw [hrkY, Nat.cast_zero, mul_zero] at hslope
    exact ((mul_pos hdegY (Nat.cast_pos.mpr hrkX)).ne hslope).elim
  · have hI : ¬ IsZero (Limits.image f) := fun hZ ↦
      hf (by rw [← Limits.image.fac f, hZ.eq_of_src (Limits.image.ι f) 0, comp_zero])
    have hXI := (isRudakovSemistable_iff_epi.mp hX.isRudakovSemistable).2 (Limits.factorThruImage f)
    have hIY := hY.isRudakovSemistable.2 (Limits.image.ι f)
    have h₃ := congr_arg (· * (rk (Limits.image f) : G)) hslope
    have heIso : IsIso (Limits.factorThruImage f) := by
      by_contra hne
      linarith [mul_lt_mul_of_pos_right
        ((isRudakovStable_iff_epi.mp hX).2 (Limits.factorThruImage f) hI hne)
        (Nat.cast_pos.mpr hrkY), mul_le_mul_of_nonneg_right hIY (Nat.cast_nonneg (rk X)), h₃]
    have hmIso : IsIso (Limits.image.ι f) := by
      by_contra hnm
      linarith [mul_lt_mul_of_pos_right (hY.2 (Limits.image.ι f) hI hnm) (Nat.cast_pos.mpr hrkX),
        mul_le_mul_of_nonneg_right hXI (Nat.cast_nonneg (rk Y)), h₃]
    rw [← Limits.image.fac f]; exact IsIso.comp_isIso

/-- Every nonzero endomorphism of a Rudakov slope-stable object is an isomorphism. -/
theorem IsRudakovStable.isIso_end_of_ne_zero {X : C} (hX : IsRudakovStable rk deg X)
    {f : X ⟶ X} (hf : f ≠ 0) : IsIso f := hX.isIso_of_ne_zero hX rfl hf

/-- An endomorphism of a Rudakov slope-stable object is an isomorphism iff it is nonzero. -/
theorem IsRudakovStable.isIso_end_iff_ne_zero {X : C} (hX : IsRudakovStable rk deg X)
    (f : X ⟶ X) : IsIso f ↔ f ≠ 0 := by
  refine ⟨fun hIso hf0 ↦ ?_, hX.isIso_end_of_ne_zero⟩
  let e : X ≅ X := asIso f
  exact hX.1 ((IsZero.iff_id_eq_zero X).mpr
    (by rw [← e.hom_inv_id, show e.hom = f from rfl, hf0, zero_comp]))

/-- The endomorphism ring `End X` of a Rudakov slope-stable object `X` is a division ring. -/
@[instance_reducible]
noncomputable def IsRudakovStable.endDivisionRing {X : C} (hX : IsRudakovStable rk deg X) :
    DivisionRing (End X) :=
  have : Nontrivial (End X) := ⟨⟨1, 0, fun h10 ↦
    hX.1 ((IsZero.iff_id_eq_zero X).mpr (by simpa using congr_arg End.asHom h10))⟩⟩
  DivisionRing.ofIsUnitOrEqZero fun f ↦ or_iff_not_imp_right.mpr fun hf ↦
    (isUnit_iff_isIso f).mpr (hX.isIso_end_of_ne_zero fun h0 ↦ hf (End.ext (by simpa using h0)))
end RudakovTheory

section SchurAlgClosed
variable {C : Type u} [Category.{v} C] [Abelian C]
  {G : Type*} [CommRing G] [LinearOrder G] [IsStrictOrderedRing G]
  {rk : C → ℕ} {deg : C → G} [IsAdditiveRankDegree rk deg]
  (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
/-- Over an algebraically closed field `k`, a Rudakov slope-stable `X` with finite-dimensional
`End X` satisfies `Module.finrank k (End X) = 1`. -/
theorem IsRudakovStable.finrank_end_eq_one {X : C} [FiniteDimensional k (End X)]
    (hX : IsRudakovStable rk deg X) : Module.finrank k (End X) = 1 :=
  have := End.linearEquiv (R := k) (X := X) |>.finiteDimensional
  (End.linearEquiv (R := k) (X := X)).finrank_eq.trans
    (finrank_endomorphism_eq_one k hX.isIso_end_iff_ne_zero)

/-- Over an algebraically closed field `k`, `algebraMap k (End X)` is bijective for any Rudakov
slope-stable `X` with `FiniteDimensional k (End X)`. -/
theorem IsRudakovStable.bijective_algebraMap_end {X : C} [FiniteDimensional k (End X)]
    (hX : IsRudakovStable rk deg X) : Function.Bijective (algebraMap k (End X)) := by
  have hid : (𝟙 X : X ⟶ X) ≠ 0 := (hX.isIso_end_iff_ne_zero (𝟙 X)).mp inferInstance
  have : Nontrivial (End X) := ⟨⟨1, 0, fun h10 ↦ hid (by simpa using congr_arg End.asHom h10)⟩⟩
  have hinj : Function.Injective (Algebra.ofId k (End X)).toLinearMap :=
    RingHom.injective (algebraMap k (End X))
  have hfin := (Module.finrank_self k).trans (hX.finrank_end_eq_one k).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Scalar `k`-algebra isomorphism `k ≃ₐ[k] End X` sending `c ↦ c • 𝟙 X` for Rudakov slope-stable
`X` over algebraically closed `k`. -/
noncomputable def IsRudakovStable.scalarEndAlgEquiv {X : C} (hX : IsRudakovStable rk deg X)
    [FiniteDimensional k (End X)] : k ≃ₐ[k] End X :=
  AlgEquiv.ofBijective (Algebra.ofId k (End X)) <| by
    rw [show ⇑(Algebra.ofId k (End X)) = algebraMap k (End X) from funext (Algebra.ofId_apply _)]
    exact hX.bijective_algebraMap_end k

/-- `k`-algebra isomorphism `End X ≃ₐ[k] k` inverse to `algebraMap k (End X)` for Rudakov
slope-stable `X` over algebraically closed `k`. -/
noncomputable def IsRudakovStable.endAlgEquiv {X : C} (hX : IsRudakovStable rk deg X)
    [FiniteDimensional k (End X)] : End X ≃ₐ[k] k := (hX.scalarEndAlgEquiv k).symm
variable {k}
/-- Evaluation of `scalarEndAlgEquiv` at `c : k` equals `algebraMap k (End X) c`. -/
@[simp, grind =] theorem IsRudakovStable.scalarEndAlgEquiv_apply {X : C}
    (hX : IsRudakovStable rk deg X) [FiniteDimensional k (End X)] (c : k) :
    hX.scalarEndAlgEquiv k c = algebraMap k (End X) c := by
  rw [scalarEndAlgEquiv, AlgEquiv.ofBijective_apply, Algebra.ofId_apply]

/-- The inverse of `endAlgEquiv` sends `c : k` to `algebraMap k (End X) c`. -/
@[simp, grind =] theorem IsRudakovStable.endAlgEquiv_symm_apply {X : C}
    (hX : IsRudakovStable rk deg X) [FiniteDimensional k (End X)] (c : k) :
    (hX.endAlgEquiv k).symm c = algebraMap k (End X) c := hX.scalarEndAlgEquiv_apply c

/-- Scaling `𝟙 X` by `hX.endAlgEquiv k f` recovers the underlying morphism `f.asHom`. -/
@[simp, grind =] theorem IsRudakovStable.endAlgEquiv_smul_id {X : C}
    (hX : IsRudakovStable rk deg X) [FiniteDimensional k (End X)] (f : End X) :
    hX.endAlgEquiv k f • 𝟙 X = f.asHom := by
  have h := (hX.endAlgEquiv k).symm_apply_apply f
  rw [endAlgEquiv_symm_apply, Algebra.algebraMap_eq_smul_one] at h
  simpa using congr_arg End.asHom h

/-- Characterization of `hX.endAlgEquiv k f = c` in terms of `f.asHom = c • 𝟙 X`. -/
theorem IsRudakovStable.endAlgEquiv_apply_eq_iff {X : C} (hX : IsRudakovStable rk deg X)
    [FiniteDimensional k (End X)] (f : End X) (c : k) :
    hX.endAlgEquiv k f = c ↔ f.asHom = c • 𝟙 X := by
  rw [← AlgEquiv.eq_symm_apply, End.ext_iff, endAlgEquiv_symm_apply,
    Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom]
end SchurAlgClosed

/-! ### Stability functions on `TauCeti.AbelianK0` and rank-degree descent -/

section AbelianStabilityFunction
variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
variable (C) in
/-- A Bridgeland stability function `Z` on an essentially small abelian category `C`: an additive
map `charge : TauCeti.AbelianK0 C →+ ℂ` sending `[E]` into `ℍ` for every nonzero `E : C`. -/
@[ext]
structure AbelianStabilityFunction where
  /-- Underlying central charge homomorphism `K₀(C) →+ ℂ`. -/
  charge : TauCeti.AbelianK0 C →+ ℂ
  /-- Every nonzero object of `C` maps into the semi-closed upper half-plane `ℍ`. -/
  charge_mem_upperHalfPlane ⦃E : C⦄ :
    ¬ IsZero E → (charge (TauCeti.AbelianK0.of E)).MemSemiClosedUpperHalfPlane

namespace AbelianStabilityFunction
/-- Two stability functions on `C` agree when their charges agree on all object classes `[X]`. -/
theorem ext_of {Z₁ Z₂ : AbelianStabilityFunction C}
    (h : ∀ X : C, Z₁.charge (TauCeti.AbelianK0.of X) = Z₂.charge (TauCeti.AbelianK0.of X)) :
    Z₁ = Z₂ := AbelianStabilityFunction.ext (TauCeti.AbelianK0.hom_ext h)

/-- Canonical stability function `Z_{rk, deg} : K₀(C) →+ ℂ` attached to `(rk, deg : C → ℤ)`,
sending `[E] ↦ -deg(E) + i rk(E)`. -/
noncomputable def ofRankDegree (rk : C → ℕ) (deg : C → ℤ) [IsAdditiveRankDegree rk deg] :
    AbelianStabilityFunction C where
  charge := TauCeti.AbelianK0.lift
    { obj := fun E ↦ Complex.mumfordCharge (rk E) (deg E)
      map_shortExact := fun S hS ↦ by
        rw [IsAdditiveRankDegree.rk_shortExact (rk := rk) (deg := deg) hS,
          IsAdditiveRankDegree.deg_shortExact (rk := rk) (deg := deg) hS,
          Complex.mumfordCharge_def, Complex.mumfordCharge_def, Complex.mumfordCharge_def]
        push_cast; ring }
  charge_mem_upperHalfPlane E hE := by
    rw [TauCeti.AbelianK0.lift_of, Complex.memSemiClosedUpperHalfPlane_mumfordCharge_iff]
    exact (Nat.eq_zero_or_pos (rk E)).elim
      (fun hrk ↦ Or.inr ⟨hrk,
        IsAdditiveRankDegree.deg_pos_of_rk_eq_zero (rk := rk) (deg := deg) hrk hE⟩) Or.inl

/-- On `[E]`, the charge of `ofRankDegree rk deg` is `Complex.mumfordCharge (rk E) (deg E)`. -/
@[simp, grind =] theorem ofRankDegree_charge_of (rk : C → ℕ) (deg : C → ℤ)
    [IsAdditiveRankDegree rk deg] (E : C) :
    (ofRankDegree rk deg).charge (TauCeti.AbelianK0.of E) = Complex.mumfordCharge (rk E) (deg E) :=
  TauCeti.AbelianK0.lift_of _ E

/-- Explicit formula `(ofRankDegree rk deg).charge [E] = -deg E + rk E * I`. -/
theorem ofRankDegree_charge_of_eq (rk : C → ℕ) (deg : C → ℤ) [IsAdditiveRankDegree rk deg]
    (E : C) : (ofRankDegree rk deg).charge (TauCeti.AbelianK0.of E) =
      -(deg E : ℂ) + (rk E : ℂ) * Complex.I := by
  rw [ofRankDegree_charge_of, Complex.mumfordCharge_def]
end AbelianStabilityFunction
/-- An object `E` is `Z`-semistable if `¬ IsZero E` and `φ(Z([F])) ≤ φ(Z([E]))` for every nonzero
subobject `i : F ⟶ E`. -/
def IsZSemistable (Z : AbelianStabilityFunction C) (E : C) : Prop :=
  ¬ IsZero E ∧ ∀ ⦃F : C⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F →
    (Z.charge (TauCeti.AbelianK0.of F)).bridgelandPhase ≤
      (Z.charge (TauCeti.AbelianK0.of E)).bridgelandPhase

/-- Definitional expansion of `CategoryTheory.IsZSemistable`. -/
theorem isZSemistable_def (Z : AbelianStabilityFunction C) (E : C) :
    IsZSemistable Z E = (¬ IsZero E ∧ ∀ ⦃F : C⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F →
      (Z.charge (TauCeti.AbelianK0.of F)).bridgelandPhase ≤
        (Z.charge (TauCeti.AbelianK0.of E)).bridgelandPhase) := (rfl)

/-- Characterization of `Z`-semistability. -/
@[grind =] theorem isZSemistable_iff {Z : AbelianStabilityFunction C} {E : C} :
    IsZSemistable Z E ↔ ¬ IsZero E ∧ ∀ ⦃F : C⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F →
      (Z.charge (TauCeti.AbelianK0.of F)).bridgelandPhase ≤
        (Z.charge (TauCeti.AbelianK0.of E)).bridgelandPhase := Iff.rfl

/-- An object `E` is `Z`-stable if `¬ IsZero E` and `φ(Z([F])) < φ(Z([E]))` for every proper
nonzero subobject `i : F ⟶ E`. -/
def IsZStable (Z : AbelianStabilityFunction C) (E : C) : Prop :=
  ¬ IsZero E ∧ ∀ ⦃F : C⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F → ¬ IsIso i →
    (Z.charge (TauCeti.AbelianK0.of F)).bridgelandPhase <
      (Z.charge (TauCeti.AbelianK0.of E)).bridgelandPhase

/-- Definitional expansion of `CategoryTheory.IsZStable`. -/
theorem isZStable_def (Z : AbelianStabilityFunction C) (E : C) :
    IsZStable Z E = (¬ IsZero E ∧ ∀ ⦃F : C⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F → ¬ IsIso i →
      (Z.charge (TauCeti.AbelianK0.of F)).bridgelandPhase <
        (Z.charge (TauCeti.AbelianK0.of E)).bridgelandPhase) := (rfl)

/-- Characterization of `Z`-stability. -/
@[grind =] theorem isZStable_iff {Z : AbelianStabilityFunction C} {E : C} :
    IsZStable Z E ↔ ¬ IsZero E ∧ ∀ ⦃F : C⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F → ¬ IsIso i →
      (Z.charge (TauCeti.AbelianK0.of F)).bridgelandPhase <
        (Z.charge (TauCeti.AbelianK0.of E)).bridgelandPhase := Iff.rfl

/-- Every `Z`-stable object is `Z`-semistable. -/
theorem IsZStable.isZSemistable {Z : AbelianStabilityFunction C} {E : C} (hE : IsZStable Z E) :
    IsZSemistable Z E := by
  refine ⟨hE.1, fun F i _ hF ↦ ?_⟩
  by_cases hi : IsIso i
  · rw [TauCeti.AbelianK0.of_congr (asIso i)]
  · exact (hE.2 i hF hi).le

/-- `Z`-semistability is invariant under isomorphism. -/
theorem IsZSemistable.of_iso {Z : AbelianStabilityFunction C} {E E' : C}
    (hE : IsZSemistable Z E) (e : E ≅ E') : IsZSemistable Z E' :=
  ⟨fun h0 ↦ hE.1 (h0.of_iso e), fun _ i _ hF ↦ by
    rw [← TauCeti.AbelianK0.of_congr e]; exact hE.2 (i ≫ e.inv) hF⟩

/-- Isomorphic objects have equivalent `Z`-semistability. -/
theorem isZSemistable_congr {Z : AbelianStabilityFunction C} {E E' : C} (e : E ≅ E') :
    IsZSemistable Z E ↔ IsZSemistable Z E' := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `Z`-stability is invariant under isomorphism. -/
theorem IsZStable.of_iso {Z : AbelianStabilityFunction C} {E E' : C}
    (hE : IsZStable Z E) (e : E ≅ E') : IsZStable Z E' := by
  refine ⟨fun h0 ↦ hE.1 (h0.of_iso e), fun F i _ hF hi ↦ ?_⟩
  rw [← TauCeti.AbelianK0.of_congr e]
  refine hE.2 (i ≫ e.inv) hF fun hIso ↦ hi ?_
  simpa using (inferInstance : IsIso ((i ≫ e.inv) ≫ e.hom))

/-- Isomorphic objects have equivalent `Z`-stability. -/
theorem isZStable_congr {Z : AbelianStabilityFunction C} {E E' : C} (e : E ≅ E') :
    IsZStable Z E ↔ IsZStable Z E' := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private lemma mumfordCharge_mem_of_not_isZero (rk : C → ℕ) (deg : C → ℤ)
    [IsAdditiveRankDegree rk deg] {X : C} (hX : ¬ IsZero X) :
    (Complex.mumfordCharge (rk X) (deg X)).MemSemiClosedUpperHalfPlane := by
  have h := (AbelianStabilityFunction.ofRankDegree rk deg).charge_mem_upperHalfPlane hX
  rwa [AbelianStabilityFunction.ofRankDegree_charge_of] at h

/-- `Z_{rk, deg}`-semistability coincides with Rudakov slope-semistability. -/
theorem isZSemistable_ofRankDegree_iff (rk : C → ℕ) (deg : C → ℤ)
    [IsAdditiveRankDegree rk deg] (E : C) :
    IsZSemistable (AbelianStabilityFunction.ofRankDegree rk deg) E ↔
      IsRudakovSemistable rk deg E := by
  refine and_congr_right fun hE ↦ ⟨fun hZ F i _ ↦ ?_, fun hR F i _ hF ↦ ?_⟩
  · by_cases hF : IsZero F
    · simp [IsAdditiveRankDegree.rk_eq_zero_of_isZero rk deg hF,
        IsAdditiveRankDegree.deg_eq_zero_of_isZero rk deg hF]
    · simpa [Complex.bridgelandPhase_mumfordCharge_le_iff
        (mumfordCharge_mem_of_not_isZero rk deg hF)
        (mumfordCharge_mem_of_not_isZero rk deg hE)] using hZ i hF
  · simpa [Complex.bridgelandPhase_mumfordCharge_le_iff (mumfordCharge_mem_of_not_isZero rk deg hF)
      (mumfordCharge_mem_of_not_isZero rk deg hE)] using hR i

/-- `Z_{rk, deg}`-stability coincides with Rudakov slope-stability. -/
theorem isZStable_ofRankDegree_iff (rk : C → ℕ) (deg : C → ℤ)
    [IsAdditiveRankDegree rk deg] (E : C) :
    IsZStable (AbelianStabilityFunction.ofRankDegree rk deg) E ↔ IsRudakovStable rk deg E :=
  and_congr_right fun hE ↦ ⟨fun hZ _ i _ hF hi ↦ by
      simpa [Complex.bridgelandPhase_mumfordCharge_lt_iff
        (mumfordCharge_mem_of_not_isZero rk deg hF)
        (mumfordCharge_mem_of_not_isZero rk deg hE)] using hZ i hF hi,
    fun hR _ i _ hF hi ↦ by
      simpa [Complex.bridgelandPhase_mumfordCharge_lt_iff
        (mumfordCharge_mem_of_not_isZero rk deg hF)
        (mumfordCharge_mem_of_not_isZero rk deg hE)] using hR i hF hi⟩
end AbelianStabilityFunction

namespace Triangulated
open Pretriangulated
open _root_.DerivedCategory (homologyFunctor)

/-! ### Bridgeland pre-stability conditions, heart phase restriction, and shift-scale symmetry -/

section PreStabilityDefs
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]
variable (D) in
/-- A Bridgeland pre-stability condition `σ = (charge, slicing)` on an essentially small
pretriangulated category `D`: a homomorphism `charge : TauCeti.TriangulatedK0 D →+ ℂ` and a slicing
`slicing : Slicing D` with `charge [E] = m * exp(π * φ * I)` (`m > 0`) on nonzero `E ∈ slice φ`. -/
@[ext]
structure BridgelandPreStability where
  /-- Underlying central charge homomorphism `K₀(D) →+ ℂ`. -/
  charge : TauCeti.TriangulatedK0 D →+ ℂ
  /-- Underlying Bridgeland slicing of `D`. -/
  slicing : Slicing D
  /-- Polar phase compatibility on nonzero semistable objects of phase `φ`. -/
  exists_pos_charge_eq (φ : ℝ) ⦃E : D⦄ :
    slicing.slice φ E → ¬ IsZero E → ∃ m : ℝ, 0 < m ∧
      charge (TauCeti.TriangulatedK0.of E) = (m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)

namespace BridgelandPreStability
/-- `σ` satisfies the support property with respect to `v : TauCeti.TriangulatedK0 D →+ V` if some
`C > 0` bounds `‖v [E]‖ ≤ C * ‖σ.charge [E]‖` on all nonzero `E ∈ σ.slicing.slice φ`. -/
def HasSupportProperty (σ : BridgelandPreStability D) {V : Type*} [SeminormedAddCommGroup V]
    (v : TauCeti.TriangulatedK0 D →+ V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ) ⦃E : D⦄, σ.slicing.slice φ E → ¬ IsZero E →
    ‖v (TauCeti.TriangulatedK0.of E)‖ ≤ C * ‖σ.charge (TauCeti.TriangulatedK0.of E)‖

/-- Definitional expansion of `BridgelandPreStability.HasSupportProperty`. -/
theorem hasSupportProperty_def (σ : BridgelandPreStability D) {V : Type*}
    [SeminormedAddCommGroup V] (v : TauCeti.TriangulatedK0 D →+ V) :
    σ.HasSupportProperty v =
      (∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ) ⦃E : D⦄, σ.slicing.slice φ E → ¬ IsZero E →
        ‖v (TauCeti.TriangulatedK0.of E)‖ ≤ C * ‖σ.charge (TauCeti.TriangulatedK0.of E)‖) := (rfl)

/-- Characterization of `BridgelandPreStability.HasSupportProperty`. -/
@[grind =] theorem hasSupportProperty_iff {σ : BridgelandPreStability D} {V : Type*}
    [SeminormedAddCommGroup V] {v : TauCeti.TriangulatedK0 D →+ V} :
    σ.HasSupportProperty v ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ) ⦃E : D⦄, σ.slicing.slice φ E → ¬ IsZero E →
        ‖v (TauCeti.TriangulatedK0.of E)‖ ≤ C * ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ :=
  Iff.rfl

/-- For `φ ∈ (0, 1]` and nonzero `E ∈ σ.slicing.slice φ`, `σ.charge [E]` lies in `ℍ`. -/
theorem charge_mem_upperHalfPlane_of_slice (σ : BridgelandPreStability D) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 1) {E : D} (hslice : σ.slicing.slice φ E) (hE : ¬ IsZero E) :
    (σ.charge (TauCeti.TriangulatedK0.of E)).MemSemiClosedUpperHalfPlane := by
  obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hE
  rw [hZ, show (Real.pi * φ : ℂ) * Complex.I = ((φ * Real.pi : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.memSemiClosedUpperHalfPlane_mul_exp_pi_mul_I hm hφ

/-- For `φ ∈ (0, 1]` and nonzero `E ∈ σ.slicing.slice φ`, `φ(σ.charge [E]) = φ`. -/
theorem bridgelandPhase_charge_of_slice (σ : BridgelandPreStability D) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 1) {E : D} (hslice : σ.slicing.slice φ E) (hE : ¬ IsZero E) :
    (σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase = φ := by
  obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hE
  rw [hZ, show (Real.pi * φ : ℂ) * Complex.I = ((φ * Real.pi : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.bridgelandPhase_mul_exp_pi_mul_I hm hφ

/-- In the triangulated Grothendieck group `K₀(D)`, the class of `E` equals the sum of the
classes of the graded pieces of any Harder–Narasimhan tower for `E`. -/
theorem triangulatedK0_of_tower {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) :
    TauCeti.TriangulatedK0.of E = ∑ i : Fin T.length, TauCeti.TriangulatedK0.of (T.grade i) := by
  suffices ∀ (k : ℕ) (hk : k ≤ T.length), TauCeti.TriangulatedK0.of (T.obj ⟨k, by omega⟩) =
      ∑ i : Fin k, TauCeti.TriangulatedK0.of (T.grade (Fin.castLE hk i)) by
    rw [← TauCeti.TriangulatedK0.of_congr T.isoLast,
      congr_arg T.obj (Fin.ext rfl : Fin.last T.length = ⟨T.length, by omega⟩)]
    simpa using this T.length le_rfl
  intro k; induction k with
  | zero => intro hk; simpa using TauCeti.TriangulatedK0.of_eq_zero_of_isZero T.isZero_zero
  | succ k ih =>
    intro hk; have hΔ := TauCeti.TriangulatedK0.of_distTriang (T.distinguished ⟨k, hk⟩)
    dsimp at hΔ; rw [hΔ, ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]; rfl

private lemma exists_tower_phase_mem_Ioc (σ : BridgelandPreStability D) {E : D}
    (hIoc : σ.slicing.sliceIoc 0 1 E) (hE : ¬ IsZero E) :
    ∃ T : HarderNarasimhanTower σ.slicing.slice E,
      0 < T.length ∧ ∀ i : Fin T.length, T.phase i ∈ Set.Ioc 0 1 := by
  rw [Slicing.mem_sliceIoc_iff, Slicing.mem_sliceIoi_iff, Slicing.mem_sliceIic_iff] at hIoc
  rcases hIoc with ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
  have hm₁ : 0 < T₁.length := (σ.slicing.tower_length_pos_iff T₁).mpr hE
  have hm₂ : 0 < T₂.length := (σ.slicing.tower_length_pos_iff T₂).mpr hE
  have htop : T₁.phase ⟨0, hm₁⟩ = T₂.phase ⟨0, hm₂⟩ := σ.slicing.topPhase_eq T₁ T₂ hE
  exact ⟨T₁, hm₁, fun i ↦ ⟨hT₁ i,
    (T₁.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))).trans
      (htop.le.trans (hT₂ ⟨0, hm₂⟩))⟩⟩

private lemma sum_mem_upperHalfPlane_and_phase_le :
    ∀ (m : ℕ) (z : Fin m → ℂ), (∀ i, (z i).MemSemiClosedUpperHalfPlane) →
      (StrictAnti fun i ↦ (z i).bridgelandPhase) → ∀ (hm : 0 < m),
        (∑ i, z i).MemSemiClosedUpperHalfPlane ∧
          (∑ i, z i).bridgelandPhase ≤ (z ⟨0, hm⟩).bridgelandPhase ∧
          (1 < m → (∑ i, z i).bridgelandPhase < (z ⟨0, hm⟩).bridgelandPhase) := by
  intro m; induction m with
  | zero => intro _ _ _ hm; omega
  | succ n ih =>
    intro z hz hanti hm; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨by simpa using hz 0, by simp, fun h1 ↦ by omega⟩
    · obtain ⟨hsum', hle', _⟩ := ih (fun j ↦ z j.succ) (fun j ↦ hz j.succ)
        (fun i j hij ↦ hanti (Fin.succ_lt_succ_iff.mpr hij)) hn
      have hlt_sum : (z 0 + ∑ j : Fin n, z j.succ).bridgelandPhase < (z 0).bridgelandPhase := by
        rw [add_comm]; exact (Complex.bridgelandPhase_add_lt_iff hsum' (hz 0)).mpr
          (hle'.trans_lt (hanti (Fin.mk_lt_mk.mpr zero_lt_one)))
      rw [Fin.sum_univ_succ]; exact ⟨(hz 0).add hsum', hlt_sum.le, fun _ ↦ hlt_sum⟩

private lemma tower_charge_sum_spec (σ : BridgelandPreStability D) {E : D}
    (T : HarderNarasimhanTower σ.slicing.slice E) (hm : 0 < T.length)
    (hT : ∀ i : Fin T.length, T.phase i ∈ Set.Ioc 0 1) :
    (σ.charge (TauCeti.TriangulatedK0.of E)).MemSemiClosedUpperHalfPlane ∧
      (σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase ≤ T.phase ⟨0, hm⟩ ∧
      (1 < T.length →
        (σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase < T.phase ⟨0, hm⟩) := by
  have hspec := sum_mem_upperHalfPlane_and_phase_le T.length
    (fun i ↦ σ.charge (TauCeti.TriangulatedK0.of (T.grade i)))
    (fun i ↦ σ.charge_mem_upperHalfPlane_of_slice (hT i) (T.grade_mem i) (T.not_isZero_grade i))
    (fun i j hij ↦ by
      dsimp only
      rw [σ.bridgelandPhase_charge_of_slice (hT i) (T.grade_mem i) (T.not_isZero_grade i),
        σ.bridgelandPhase_charge_of_slice (hT j) (T.grade_mem j) (T.not_isZero_grade j)]
      exact T.phase_strictAnti hij) hm
  rwa [← map_sum, ← triangulatedK0_of_tower T,
    σ.bridgelandPhase_charge_of_slice (hT ⟨0, hm⟩) (T.grade_mem ⟨0, hm⟩)
      (T.not_isZero_grade ⟨0, hm⟩)] at hspec

/-- Every nonzero object `E` in `σ.slicing.sliceIoc 0 1` has `σ.charge [E] ∈ ℍ`. -/
theorem charge_mem_upperHalfPlane_of_sliceIoc (σ : BridgelandPreStability D) {E : D}
    (hIoc : σ.slicing.sliceIoc 0 1 E) (hE : ¬ IsZero E) :
    (σ.charge (TauCeti.TriangulatedK0.of E)).MemSemiClosedUpperHalfPlane := by
  obtain ⟨T, hm, hT⟩ := σ.exists_tower_phase_mem_Ioc hIoc hE
  exact (σ.tower_charge_sum_spec T hm hT).1

private lemma bridgelandPhase_le_topPhase_of_sliceIoc (σ : BridgelandPreStability D) {E : D}
    (hIoc : σ.slicing.sliceIoc 0 1 E) (hE : ¬ IsZero E) :
    (σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase ≤ σ.slicing.topPhase E hE := by
  obtain ⟨T, hm, hT⟩ := σ.exists_tower_phase_mem_Ioc hIoc hE
  rw [σ.slicing.topPhase_eq_tower_phase hE T]; exact (σ.tower_charge_sum_spec T hm hT).2.1

/-- Shift-and-scale symmetry `(c (-1)^n Z, P.translate n)` of `σ` for `n : ℤ` and `0 < c`. -/
noncomputable def shiftScale (σ : BridgelandPreStability D) (n : ℤ) (c : ℝ) (hc : 0 < c) :
    BridgelandPreStability D where
  charge :=
    { toFun := fun x ↦ (c : ℂ) * (-1 : ℂ) ^ n * σ.charge x
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add, mul_add] }
  slicing := σ.slicing.translate n
  exists_pos_charge_eq φ E hslice hE := by
    rw [Slicing.translate_slice] at hslice
    obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq (φ - n) hslice hE
    refine ⟨c * m, mul_pos hc hm, ?_⟩
    have hexp : (-1 : ℂ) ^ n * Complex.exp (Real.pi * ((φ - n : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Real.pi * φ * Complex.I) := by
      have hsub : (Real.pi * ((φ - n : ℝ) : ℂ) * Complex.I : ℂ) =
          Real.pi * φ * Complex.I - n * (Real.pi * Complex.I) := by push_cast; ring
      rw [hsub, Complex.exp_sub, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
        mul_div_cancel₀ _ (zpow_ne_zero n (by norm_num))]
    dsimp; rw [hZ, Complex.ofReal_mul, ← hexp]; ring

/-- Evaluation formula for the central charge of `σ.shiftScale n c hc`. -/
@[simp, grind =] theorem shiftScale_charge_apply (σ : BridgelandPreStability D) (n : ℤ) {c : ℝ}
    (hc : 0 < c) (x : TauCeti.TriangulatedK0 D) :
    (σ.shiftScale n c hc).charge x = (c : ℂ) * (-1 : ℂ) ^ n * σ.charge x := (rfl)

/-- The underlying slicing of `σ.shiftScale n c hc` is `σ.slicing.translate n`. -/
@[simp, grind =] theorem shiftScale_slicing (σ : BridgelandPreStability D) (n : ℤ) {c : ℝ}
    (hc : 0 < c) : (σ.shiftScale n c hc).slicing = σ.slicing.translate n := (rfl)

/-- Shifting by `0` and scaling by `1` leaves a Bridgeland pre-stability condition unchanged. -/
@[simp, grind =] theorem shiftScale_zero_one (σ : BridgelandPreStability D) :
    σ.shiftScale 0 1 zero_lt_one = σ :=
  BridgelandPreStability.ext (AddMonoidHom.ext fun _ ↦ by simp) (by simp)

/-- Composition law for shift-and-scale symmetries of Bridgeland pre-stability conditions. -/
theorem shiftScale_shiftScale (σ : BridgelandPreStability D) (n₁ n₂ : ℤ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (σ.shiftScale n₁ c₁ hc₁).shiftScale n₂ c₂ hc₂ =
      σ.shiftScale (n₁ + n₂) (c₁ * c₂) (mul_pos hc₁ hc₂) := by
  refine BridgelandPreStability.ext (AddMonoidHom.ext fun x ↦ ?_) (by simp [Int.cast_add])
  simp only [shiftScale_charge_apply, Complex.ofReal_mul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  ring

/-- Shift-and-scale symmetry preserves `HasSupportProperty`. -/
theorem HasSupportProperty.shiftScale {σ : BridgelandPreStability D} {V : Type*}
    [SeminormedAddCommGroup V] {v : TauCeti.TriangulatedK0 D →+ V}
    (hsupp : σ.HasSupportProperty v) (n : ℤ) {c : ℝ} (hc : 0 < c) :
    (σ.shiftScale n c hc).HasSupportProperty v := by
  obtain ⟨B, hB, hbound⟩ := hsupp
  refine ⟨B / c, div_pos hB hc, fun φ E hslice hE ↦ ?_⟩
  rw [shiftScale_slicing, Slicing.translate_slice] at hslice
  have hnorm : ‖(σ.shiftScale n c hc).charge (TauCeti.TriangulatedK0.of E)‖ =
      c * ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ := by
    rw [shiftScale_charge_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  have hcancel : B / c * (c * ‖σ.charge (TauCeti.TriangulatedK0.of E)‖) =
      B * ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ := by field_simp
  rw [hnorm, hcancel]; exact hbound (φ - n) hslice hE

/-- Exact invariance of `HasSupportProperty` under shift-and-scale symmetries. -/
theorem hasSupportProperty_shiftScale_iff (σ : BridgelandPreStability D) (n : ℤ)
    {c : ℝ} (hc : 0 < c) {V : Type*} [SeminormedAddCommGroup V]
    (v : TauCeti.TriangulatedK0 D →+ V) :
    (σ.shiftScale n c hc).HasSupportProperty v ↔ σ.HasSupportProperty v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shiftScale n hc⟩
  have h' := h.shiftScale (-n) (c := c⁻¹) (inv_pos.mpr hc)
  have heq : (σ.shiftScale n c hc).shiftScale (-n) c⁻¹ (inv_pos.mpr hc) = σ := by
    rw [shiftScale_shiftScale]
    exact BridgelandPreStability.ext (AddMonoidHom.ext fun _ ↦ by simp [hc.ne']) (by simp)
  rwa [heq] at h'
end BridgelandPreStability
end PreStabilityDefs

section HeartCharacterization
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [EssentiallySmall.{w} D]
namespace BridgelandPreStability
private lemma tower_first_step (σ : BridgelandPreStability D) {A : D}
    (T : HarderNarasimhanTower σ.slicing.slice A) (hm : 0 < T.length) :
    let X₁ := T.obj ⟨1, Nat.lt_succ_of_le hm⟩
    σ.slicing.slice (T.phase ⟨0, hm⟩) X₁ ∧ ¬ IsZero X₁ ∧
      ∃ (Q : D) (f : X₁ ⟶ A) (g : A ⟶ Q) (h : Q ⟶ X₁⟦(1 : ℤ)⟧)
        (TQ : HarderNarasimhanTower σ.slicing.slice Q) (hlen : TQ.length = T.length - 1),
        Triangle.mk f g h ∈ distTriang D ∧
          (∀ r : Fin TQ.length, TQ.phase r = T.phase ⟨1 + r.val, by omega⟩) ∧ f ≠ 0 := by
  let X₁ := T.obj ⟨1, Nat.lt_succ_of_le hm⟩
  have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
    (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
  have hX₁_slice : σ.slicing.slice (T.phase ⟨0, hm⟩) X₁ :=
    (σ.slicing.slice (T.phase ⟨0, hm⟩)).prop_of_iso (asIso (T.mor₂ ⟨0, hm⟩)).symm
      (T.grade_mem ⟨0, hm⟩)
  have hX₁_nz : ¬ IsZero X₁ := fun hZ ↦
    T.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso (asIso (T.mor₂ ⟨0, hm⟩)).symm)
  obtain ⟨Q, f, g, h, TQ, hlen, hΔ, hphQ⟩ := T.exists_split_triangle 1 hm
  refine ⟨hX₁_slice, hX₁_nz, Q, f, g, h, TQ, hlen, hΔ, hphQ, fun hf0 ↦ ?_⟩
  obtain ⟨liftQ, hliftQ⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hΔ)
    (𝟙 X₁) (show (𝟙 X₁ : X₁ ⟶ X₁) ≫ f = 0 by rw [hf0, comp_zero])
  have hQ_Iic : σ.slicing.sliceIic (T.phase ⟨0, hm⟩) Q := ⟨TQ, fun r ↦ by
    rw [hphQ r]; exact T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩
  have hQ_shift : σ.slicing.sliceIic (T.phase ⟨0, hm⟩ - 1) (Q⟦(-1 : ℤ)⟧) := by
    simpa [sub_eq_add_neg] using
      (σ.slicing.sliceIic_shift_iff (-1 : ℤ) (T.phase ⟨0, hm⟩) Q).mpr hQ_Iic
  have hlift0 : liftQ = 0 := σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
    (σ.slicing.slice_le_sliceIoi (by linarith) X₁ hX₁_slice) hQ_shift liftQ
  have h0c : (liftQ ≫ (Triangle.mk f g h).invRotate.mor₁ : X₁ ⟶ X₁) = 0 := by
    rw [hlift0]; exact zero_comp
  exact hX₁_nz ((IsZero.iff_id_eq_zero X₁).mpr (hliftQ.trans h0c))

/-- Heart stability characterization of semistable slices: in a triangulated category `D`, for
`φ ∈ (0, 1]` and `E ∈ σ.slicing.sliceIoc 0 1`, `E` lies in `σ.slicing.slice φ` iff either
`IsZero E`, or `φ(σ.charge [E]) = φ` and `φ(σ.charge [F]) ≤ φ(σ.charge [E])` for every
distinguished triangle `F ⟶ E ⟶ G ⟶ F⟦1⟧` with `F, G ∈ σ.slicing.sliceIoc 0 1` and `¬ IsZero F`. -/
theorem slice_iff_of_sliceIoc (σ : BridgelandPreStability D) {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 1)
    {E : D} (hEIoc : σ.slicing.sliceIoc 0 1 E) :
    σ.slicing.slice φ E ↔ IsZero E ∨
      ((σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase = φ ∧
        ∀ (F G : D) (f : F ⟶ E) (g : E ⟶ G) (h : G ⟶ F⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang D →
          σ.slicing.sliceIoc 0 1 F → σ.slicing.sliceIoc 0 1 G → ¬ IsZero F →
            (σ.charge (TauCeti.TriangulatedK0.of F)).bridgelandPhase ≤
              (σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase) := by
  refine ⟨fun hslice ↦ ?_, fun hrhs ↦ ?_⟩
  · by_cases hE0 : IsZero E
    · exact Or.inl hE0
    · refine Or.inr ⟨σ.bridgelandPhase_charge_of_slice hφ hslice hE0,
        fun F G f g h hΔ hFIoc hGIoc hF0 ↦ ?_⟩
      rw [σ.bridgelandPhase_charge_of_slice hφ hslice hE0]
      refine (σ.bridgelandPhase_le_topPhase_of_sliceIoc hFIoc hF0).trans ?_
      by_contra hgt; push Not at hgt
      obtain ⟨TF, hmF, _⟩ := σ.exists_tower_phase_mem_Ioc hFIoc hF0
      rw [σ.slicing.topPhase_eq_tower_phase hF0 TF] at hgt
      obtain ⟨hX₁_slice, _, _, u, _, _, _, _, _, _, hu_nz⟩ := σ.tower_first_step TF hmF
      obtain ⟨liftG, hliftG⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hΔ) u
        (σ.slicing.hom_eq_zero hgt hX₁_slice hslice (u ≫ f))
      have hG_shift : σ.slicing.sliceIic 0 (G⟦(-1 : ℤ)⟧) := by
        simpa using (σ.slicing.sliceIic_shift_iff (-1 : ℤ) 1 G).mpr hGIoc.2
      have hliftG0 : liftG = 0 := σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
        (σ.slicing.slice_le_sliceIoi (hφ.1.trans hgt) _ hX₁_slice) hG_shift liftG
      have h0c : (liftG ≫ (Triangle.mk f g h).invRotate.mor₁ : _ ⟶ F) = 0 := by
        rw [hliftG0]; exact zero_comp
      exact hu_nz (hliftG.trans h0c)
  · rcases hrhs with hE0 | ⟨hphE, htri⟩
    · exact (σ.slicing.slice φ).prop_of_isZero hE0
    · by_cases hE0 : IsZero E
      · exact (σ.slicing.slice φ).prop_of_isZero hE0
      · obtain ⟨T, hm, hT⟩ := σ.exists_tower_phase_mem_Ioc hEIoc hE0
        obtain ⟨hX₁_slice, hX₁_nz, Q, f₁, g₁, h₁, TQ, hlen, hΔ₁, hphQ, _⟩ :=
          σ.tower_first_step T hm
        have hX₁_Ioc : σ.slicing.sliceIoc 0 1 _ :=
          ⟨σ.slicing.slice_le_sliceIoi (hT ⟨0, hm⟩).1 _ hX₁_slice,
            σ.slicing.slice_le_sliceIic (hT ⟨0, hm⟩).2 _ hX₁_slice⟩
        have hQ_Ioc : σ.slicing.sliceIoc 0 1 Q :=
          ⟨⟨TQ, fun r ↦ by rw [hphQ r]; exact (hT ⟨1 + r.val, by omega⟩).1⟩,
            ⟨TQ, fun r ↦ by rw [hphQ r]; exact (hT ⟨1 + r.val, by omega⟩).2⟩⟩
        have hle := htri _ Q f₁ g₁ h₁ hΔ₁ hX₁_Ioc hQ_Ioc hX₁_nz
        rw [σ.bridgelandPhase_charge_of_slice (hT ⟨0, hm⟩) hX₁_slice hX₁_nz, hphE] at hle
        have hsum := σ.tower_charge_sum_spec T hm hT
        have hlen1 : T.length = 1 := by
          by_contra hne1; have hlt := hsum.2.2 (by omega); rw [hphE] at hlt; linarith
        have hph0 : T.phase ⟨0, hm⟩ = φ := by
          have heq := hsum.2.1; rw [hphE] at heq; exact le_antisymm hle heq
        let eLast : T.obj ⟨1, Nat.lt_succ_of_le hm⟩ ≅ E :=
          eqToIso (congr_arg T.obj (Fin.ext hlen1.symm : ⟨1, _⟩ = Fin.last T.length)) ≪≫ T.isoLast
        exact (σ.slicing.slice φ).prop_of_iso eLast (hph0 ▸ hX₁_slice)
end BridgelandPreStability
end HeartCharacterization

/-! ### Authentic abelian and Bridgeland witnesses -/

section ConcreteWitnesses
attribute [local instance] HasDerivedCategory.standard
/-- Canonical `EssentiallySmall` instance on `FGModuleCat.{0} (AlgebraicClosure ℚ)`. -/
local instance instEssentiallySmallFGAlgClosQ :
    EssentiallySmall.{1} (FGModuleCat.{0} (AlgebraicClosure ℚ)) := essentiallySmallSelf.{0} _

/-- Canonical `EssentiallySmall` instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRat :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

private abbrev AlgQ := AlgebraicClosure ℚ

private lemma isZero_fg_iff {k : Type} [Field k] {V : FGModuleCat.{0} k} :
    IsZero V ↔ Module.finrank k V = 0 :=
  ⟨fun hV ↦ by
      have : Subsingleton V := ModuleCat.subsingleton_of_isZero
        ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).map_isZero hV)
      exact Module.finrank_zero_of_subsingleton,
    fun h0 ↦ by
      have : Subsingleton V := Module.finrank_zero_iff.mp h0
      rw [IsZero.iff_id_eq_zero]; ext x; exact Subsingleton.elim _ _⟩

/-- Constant-zero rank map on `FGModuleCat.{0} (AlgebraicClosure ℚ)`. -/
def fgAlgClosZeroRank : FGModuleCat.{0} (AlgebraicClosure ℚ) → ℕ := fun _ ↦ 0

/-- Dimension degree `(dim V : ℤ)` on `FGModuleCat.{0} (AlgebraicClosure ℚ)`. -/
noncomputable def fgAlgClosDimDegree (V : FGModuleCat.{0} (AlgebraicClosure ℚ)) : ℤ :=
  Module.finrank (AlgebraicClosure ℚ) V

/-- `(fgAlgClosZeroRank, fgAlgClosDimDegree)` is an additive rank-degree pair. -/
scoped instance instIsAdditiveRankDegreeFGAlgClos :
    IsAdditiveRankDegree fgAlgClosZeroRank fgAlgClosDimDegree where
  rk_congr _ _ _ := rfl
  deg_congr _ _ e := congr_arg Int.ofNat (FGModuleCat.isoToLinearEquiv e).finrank_eq
  rk_shortExact _ _ := rfl
  deg_shortExact _ hS := by
    have hK0 := congr_arg (TauCeti.AbelianK0.finrank AlgQ) (TauCeti.AbelianK0.of_shortExact hS)
    rw [map_add, TauCeti.AbelianK0.finrank_of, TauCeti.AbelianK0.finrank_of,
      TauCeti.AbelianK0.finrank_of] at hK0
    simpa [fgAlgClosDimDegree] using hK0
  deg_pos_of_rk_eq_zero _ _ hV :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero (mt isZero_fg_iff.mpr hV))

/-- Positive, strict-separation, and negative Rudakov/`Z`-stability witnesses. -/
theorem rudakov_and_zStability_witnesses :
    let L := FGModuleCat.of (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)
    IsRudakovStable fgAlgClosZeroRank fgAlgClosDimDegree L ∧
      IsZStable (AbelianStabilityFunction.ofRankDegree fgAlgClosZeroRank fgAlgClosDimDegree) L ∧
      (IsRudakovSemistable fgAlgClosZeroRank fgAlgClosDimDegree (L ⊞ L) ∧
        ¬ IsRudakovStable fgAlgClosZeroRank fgAlgClosDimDegree (L ⊞ L)) ∧
      ∃ X : GradedObject Bool (FGModuleCat.{0} (AlgebraicClosure ℚ)), ¬ IsZero X ∧
        ¬ IsRudakovSemistable (fun Y ↦ Module.finrank (AlgebraicClosure ℚ) (Y false))
          (fun Y ↦ (Module.finrank (AlgebraicClosure ℚ) (Y true) : ℤ)) X := by
  let L := FGModuleCat.of AlgQ AlgQ
  have hnz1 : ¬ IsZero L := fun hZ ↦
    one_ne_zero (ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 L) 0) 1)
  have hst1 : IsRudakovStable fgAlgClosZeroRank fgAlgClosDimDegree L := by
    refine ⟨hnz1, fun Y i _ hY hi ↦ (hi ?_).elim⟩
    have hm : Mono ((forget₂ (FGModuleCat.{0} AlgQ) (ModuleCat.{0} AlgQ)).map i) := inferInstance
    have hinj := (ModuleCat.mono_iff_injective i.hom).mp hm
    have hle : Module.finrank AlgQ Y ≤ 1 :=
      (LinearMap.finrank_le_finrank_of_injective hinj).trans (Module.finrank_self AlgQ).le
    have hpos : 0 < Module.finrank AlgQ Y := Nat.pos_of_ne_zero (mt isZero_fg_iff.mpr hY)
    have hfin : Module.finrank AlgQ Y = Module.finrank AlgQ L :=
      (show Module.finrank AlgQ Y = 1 by omega).trans (Module.finrank_self AlgQ).symm
    exact inferInstanceAs (IsIso (LinearEquiv.ofBijective i.hom.hom
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
        hinj⟩).toFGModuleCatIso.hom)
  have hss2 : IsRudakovSemistable fgAlgClosZeroRank fgAlgClosDimDegree (L ⊞ L) :=
    (isRudakovSemistable_iff_of_rk_eq_zero (rk := fgAlgClosZeroRank) (deg := fgAlgClosDimDegree)
      rfl).mpr fun hZ ↦ hnz1 (IsZero.of_mono (biprod.inl : L ⟶ L ⊞ L) hZ)
  have hnotSt2 : ¬ IsRudakovStable fgAlgClosZeroRank fgAlgClosDimDegree (L ⊞ L) := fun hst ↦ by
    have hlt := hst.2 (biprod.inl : L ⟶ L ⊞ L) hnz1
      (fun hIso ↦ hnz1 ((Biprod.isIso_inl_iff_isZero L L).mp hIso))
    simp [fgAlgClosZeroRank] at hlt
  refine ⟨hst1, (isZStable_ofRankDegree_iff _ _ _).mpr hst1, ⟨hss2, hnotSt2⟩, fun _ ↦ L,
    fun hZ ↦ hnz1 ((GradedObject.eval false).map_isZero hZ), fun hss ↦ ?_⟩
  let T : GradedObject Bool (FGModuleCat.{0} AlgQ) := fun b ↦
    match b with | true => FGModuleCat.of AlgQ AlgQ | false => 0
  let inc : T ⟶ fun _ ↦ FGModuleCat.of AlgQ AlgQ := fun b ↦ match b with | true => 𝟙 _ | false => 0
  have : Mono inc := GradedObject.mono_of_mono_apply inc fun b ↦ by
    cases b <;> [exact ⟨fun _ _ _ ↦ (Limits.isZero_zero _).eq_of_tgt _ _⟩;
      exact inferInstanceAs (Mono (𝟙 _))]
  have hle := hss.2 inc; dsimp only at hle
  have hrT : Module.finrank AlgQ (T false) = 0 := isZero_fg_iff.mp (Limits.isZero_zero _)
  have hdT : Module.finrank AlgQ (T true) = 1 := Module.finrank_self AlgQ
  rw [hrT, hdT] at hle
  norm_num at hle

/-- Euler-characteristic dimension homomorphism `K₀(Dᵇ(FGModuleCat.{0} ℚ)) →+ ℤ`. -/
noncomputable def boundedDerivedRatRankHom :
    TauCeti.TriangulatedK0 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) →+ ℤ :=
  (TauCeti.AbelianK0.finrank ℚ).comp
    (TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ)).symm.toAddMonoidHom

/-- Real-valued normed lattice map `K₀(Dᵇ(FGModuleCat.{0} ℚ)) →+ ℝ`. -/
noncomputable def boundedDerivedRatNormMap :
    TauCeti.TriangulatedK0 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) →+ ℝ :=
  (Int.castAddHom ℝ).comp boundedDerivedRatRankHom

/-- Canonical integral Bridgeland pre-stability condition on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
noncomputable def boundedDerivedRatPreStability :
    BridgelandPreStability (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) where
  charge :=
    { toFun := fun x ↦ -(boundedDerivedRatRankHom x : ℂ)
      map_zero' := by rw [map_zero, Int.cast_zero, neg_zero]
      map_add' := fun x y ↦ by rw [map_add, Int.cast_add, neg_add] }
  slicing := (DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).boundedSlicing
  exists_pos_charge_eq φ E hslice hE := by
    change (DerivedCategory.TStructure.t
      (C := FGModuleCat.{0} ℚ)).onBounded.heartShiftSlice φ E at hslice
    rw [TStructure.heartShiftSlice_def] at hslice
    rcases hslice with h0 | ⟨n, rfl, hle, hge⟩
    · exact (hE h0).elim
    let t := DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)
    have hle' : t.IsLE E.obj n := (t.bounded.tStructure_isLE_iff t E n).mp ⟨hle⟩
    have hge' : t.IsGE E.obj n := (t.bounded.tStructure_isGE_iff t E n).mp ⟨hge⟩
    have hs : ∀ k ∉ ({n} : Finset ℤ),
        IsZero ((homologyFunctor (FGModuleCat.{0} ℚ) k).obj E.obj) := fun k hk ↦ by
      rw [Finset.mem_singleton] at hk
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact E.obj.isZero_of_isGE n k hlt
      · exact E.obj.isZero_of_isLE n k hgt
    let Hn := (homologyFunctor (FGModuleCat.{0} ℚ) n).obj E.obj
    have hHn : ¬ IsZero Hn := fun hZ ↦ by
      have : t.IsLE E.obj (n - 1) := (E.obj.isLE_iff (n - 1)).mpr fun i hi ↦ by
        rcases eq_or_lt_of_le (Int.lt_iff_add_one_le.mp hi) with _ | _
        · exact (show i = n by omega) ▸ hZ
        · exact E.obj.isZero_of_isLE n i (by omega)
      exact hE (IsZero.of_full_of_faithful_of_isZero DerivedCategory.Bounded.ι E
        (t.isZero E.obj (n - 1) n (by omega)))
    have hpos := Nat.pos_of_ne_zero (mt isZero_fg_iff.mpr hHn)
    have hsymm := TauCeti.AbelianK0.boundedDerivedK0Equiv_symm_of E hs
    rw [Finset.sum_singleton] at hsymm
    have hrk : boundedDerivedRatRankHom (TauCeti.TriangulatedK0.of E) =
        (n.negOnePow : ℤ) * (Module.finrank ℚ Hn : ℤ) := by
      change (TauCeti.AbelianK0.finrank ℚ)
        ((TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ)).symm
          (TauCeti.TriangulatedK0.of E)) = _
      rw [hsymm, map_zsmul, TauCeti.AbelianK0.finrank_of, smul_eq_mul]
    have hexp : Complex.exp (Real.pi * ((1 - (n : ℝ) : ℝ) : ℂ) * Complex.I) = -((-1 : ℂ) ^ n) := by
      have hsub : (Real.pi * ((1 - (n : ℝ) : ℝ) : ℂ) * Complex.I : ℂ) =
          Real.pi * Complex.I - n * (Real.pi * Complex.I) := by push_cast; ring
      have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow]
      rw [hsub, Complex.exp_sub, Complex.exp_intCast_mul, Complex.exp_pi_mul_I, neg_div, neg_inj,
        div_eq_iff (zpow_ne_zero n (by norm_num))]; exact hsq.symm
    have hpow : ((n.negOnePow : ℤ) : ℂ) = (-1 : ℂ) ^ n := Int.cast_negOnePow ℂ n
    refine ⟨(Module.finrank ℚ Hn : ℝ), Nat.cast_pos.mpr hpos, ?_⟩
    change -(boundedDerivedRatRankHom (TauCeti.TriangulatedK0.of E) : ℂ) =
      ((Module.finrank ℚ Hn : ℝ) : ℂ) *
        Complex.exp (Real.pi * ((1 - (n : ℝ) : ℝ) : ℂ) * Complex.I)
    rw [hrk, Int.cast_mul, Int.cast_natCast, hpow, hexp, Complex.ofReal_natCast]; ring

/-- The space `ℚ` in degree `0` of `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
noncomputable def boundedDerivedRatLineObj : DerivedCategory.Bounded (FGModuleCat.{0} ℚ) :=
  ⟨(DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ),
    ⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩

/-- Positive and negative Bridgeland pre-stability witnesses on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
theorem hasSupportProperty_boundedDerivedRatPreStability :
    ¬ IsZero boundedDerivedRatLineObj ∧
      boundedDerivedRatPreStability.slicing.slice 1 boundedDerivedRatLineObj ∧
      ¬ boundedDerivedRatPreStability.slicing.slice 0 boundedDerivedRatLineObj ∧
      boundedDerivedRatPreStability.HasSupportProperty boundedDerivedRatNormMap := by
  have hnz : ¬ IsZero boundedDerivedRatLineObj := fun hZ ↦
    one_ne_zero (ConcreteCategory.congr_hom ((IsZero.of_full_of_faithful_of_isZero
      (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0) (FGModuleCat.of ℚ ℚ)
      (DerivedCategory.Bounded.ι.map_isZero hZ)).eq_of_src (𝟙 (FGModuleCat.of ℚ ℚ)) 0) 1)
  have hslice1 : boundedDerivedRatPreStability.slicing.slice 1 boundedDerivedRatLineObj :=
    Or.inr ⟨0, by norm_num,
      ((DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).le_iff_isLE
        ((DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ)) 0).mpr
        inferInstance,
      ((DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).ge_iff_isGE
        ((DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ)) 0).mpr
        inferInstance⟩
  have hnot0 : ¬ boundedDerivedRatPreStability.slicing.slice 0 boundedDerivedRatLineObj :=
    fun h0 ↦ by
      have h1 := boundedDerivedRatPreStability.slicing.topPhase_eq_of_slice hnz hslice1
      have h2 := boundedDerivedRatPreStability.slicing.topPhase_eq_of_slice hnz h0
      linarith
  refine ⟨hnz, hslice1, hnot0, ⟨1, zero_lt_one, fun _ E _ _ ↦ ?_⟩⟩
  rw [one_mul]
  change ‖((boundedDerivedRatRankHom (TauCeti.TriangulatedK0.of E) : ℤ) : ℝ)‖ ≤
    ‖-(boundedDerivedRatRankHom (TauCeti.TriangulatedK0.of E) : ℂ)‖
  exact ((norm_neg _).trans (by rw [← Complex.ofReal_intCast, Complex.norm_real])).symm.le
end ConcreteWitnesses

end Triangulated
end CategoryTheory
