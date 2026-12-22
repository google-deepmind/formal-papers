module

public import PaperLib.Combinatorics.Design.Resolvable
public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Enumerative.QAnalogue.IdentitiesSubspaces
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

/-!
# Resolvable Affine Geometry Designs $\mathrm{AG}_m(d, q)$

Combinatorial design theory of $m$-dimensional affine subspaces ($m$-flats) in a finite
$d$-dimensional affine space over $\mathbb{F}_q$: the carrier `Configuration.AffineSubspaceDim`,
point counts $q^m$, replication numbers $\binom{d}{m}_q$, pair-balance counts
$\binom{d - 1}{m - 1}_q$, total block counts $q^{d - m} \binom{d}{m}_q$, the parallelism
$1$-resolution by direction fibers `Configuration.affineGeometryResolution`, rational/real
$q$-binomial product formulas, prime-power existence via Galois fields, and concrete witnesses on
$\mathrm{AG}_1(2, 2)$, $\mathrm{AG}_2(3, 2)$, and $\mathrm{AG}_3(2, 2)$.

## Main declarations

- `Configuration.AffineSubspaceDim`, `Configuration.mem_affineSubspaceDim_iff`,
  `Configuration.isEmpty_affineSubspaceDim_of_lt`: nonempty $m$-dimensional affine subspaces with
  `SetLike`, `Finite`, `Fintype`, and `DecidableEq` instances.
- `Configuration.natCard_points_eq_pow`, `Configuration.pointCount_affineSubspaceDim`,
  `Configuration.isLineRegular_affineSubspaceDim`, `Configuration.linesThroughEquivSubmodule`,
  `Configuration.lineCount_affineSubspaceDim`, `Configuration.isPointRegular_affineSubspaceDim`,
  `Configuration.isTactical_affineSubspaceDim`, `Configuration.pairLinesEquivQuotientSubmodule`,
  `Configuration.pairLineCount_affineSubspaceDim`,
  `Configuration.isPairwiseBalanced_affineSubspaceDim`,
  `Configuration.isBlockDesign_affineSubspaceDim`, `Configuration.affineSubspaceDimEquivSigma`,
  `Configuration.natCard_affineSubspaceDim`: tactical and block-design parameters of
  $\mathrm{AG}_m(d, q)$.
- `Configuration.parallelClass_affineSubspaceDim`,
  `Configuration.parallelClass_affineSubspaceDim_isResolutionClass`,
  `Configuration.card_parallelClass_affineSubspaceDim`,
  `Configuration.affineGeometryResolution`,
  `Configuration.isAlphaResolution_affineGeometryResolution`,
  `Configuration.card_parts_affineGeometryResolution`,
  `Configuration.isResolvable_affineGeometry`: direction-fiber $1$-resolution of
  $\mathrm{AG}_m(d, q)$.
- `Configuration.qChoose_cast_eq_prod_div`, `Configuration.affineGeometry_strict_ineq`,
  `Configuration.exists_affineGeometry_of_isPrimePow`: characteristic-zero product formula,
  strict design inequalities, and prime-power existence.
- `Configuration.ag_one_two_two_witness`, `Configuration.ag_two_three_two_witness`,
  `Configuration.ag_three_two_two_isEmpty`, `Configuration.ag_zero_two_two_not_isBlockDesign`:
  concrete positive and negative witnesses.

## References

* Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, *Achieving the Exactly Optimal Privacy-Utility
  Trade-Off With Low Communication Cost via Shared Randomness*, arXiv:2307.03962 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Configuration

open Combinatorics.QAnalogue

section Carrier

/-- Nonempty `m`-dimensional affine subspaces (`m`-flats) of an affine space `(P, V)` over a
field `F`. -/
@[expose]
def AffineSubspaceDim (F P : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] (m : ℕ) : Type _ :=
  {s : AffineSubspace F P // (s : Set P).Nonempty ∧ Module.finrank F s.direction = m}

instance instSetLikeAffineSubspaceDim (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] (m : ℕ) : SetLike (AffineSubspaceDim F P m) P where
  coe s := (s.val : Set P)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Membership in `AffineSubspaceDim F P m` reduces to membership in the underlying affine
subspace. -/
@[simp, grind =]
lemma mem_affineSubspaceDim_iff {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] {m : ℕ} {p : P} {s : AffineSubspaceDim F P m} : p ∈ s ↔ p ∈ s.val :=
  Iff.rfl

/-- Set coercion of `s : AffineSubspaceDim F P m` coincides with `(s.1 : Set P)`. -/
@[simp, grind =]
lemma coe_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] {m : ℕ} (s : AffineSubspaceDim F P m) : (s : Set P) = (s.val : Set P) :=
  rfl

namespace AffineSubspaceDim

variable {F P V : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P] {m : ℕ}

/-- Extensionality for `AffineSubspaceDim` via underlying affine subspaces. -/
lemma ext {s₁ s₂ : AffineSubspaceDim F P m} (h : s₁.val = s₂.val) : s₁ = s₂ :=
  Subtype.ext h

/-- Extensionality characterization for `AffineSubspaceDim`. -/
lemma ext_iff {s₁ s₂ : AffineSubspaceDim F P m} : s₁ = s₂ ↔ s₁.val = s₂.val :=
  Subtype.ext_iff

/-- Every `m`-flat is nonempty as a set of points. -/
lemma nonempty (s : AffineSubspaceDim F P m) : (s.val : Set P).Nonempty :=
  s.property.1

/-- The direction of an `m`-flat has `F`-dimension `m`. -/
lemma finrank_direction (s : AffineSubspaceDim F P m) : Module.finrank F s.val.direction = m :=
  s.property.2

/-- Every `m`-flat is distinct from `⊥`. -/
lemma ne_bot (s : AffineSubspaceDim F P m) : s.val ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot s.val).mp s.property.1

end AffineSubspaceDim

/-- Classical decidable equality on `AffineSubspaceDim F P m`. -/
noncomputable instance instDecidableEqAffineSubspaceDim (F P : Type*) {V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddTorsor V P] (m : ℕ) :
    DecidableEq (AffineSubspaceDim F P m) :=
  Classical.decEq _

/-- `AffineSubspaceDim F P m` is finite whenever the ambient point type `P` is finite. -/
instance instFiniteAffineSubspaceDim (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite P] (m : ℕ) :
    Finite (AffineSubspaceDim F P m) :=
  Finite.of_injective (fun s : AffineSubspaceDim F P m ↦ (s : Set P)) SetLike.coe_injective

/-- `Fintype` instance on `AffineSubspaceDim F P m` over a finite field and finite-dimensional
direction space. -/
noncomputable instance instFintypeAffineSubspaceDim (F P : Type*) {V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ) :
    Fintype (AffineSubspaceDim F P m) := by
  classical
  by_cases hP : Nonempty P
  · let p₀ : P := Classical.choice hP
    have : Finite V := Module.finite_of_finite F
    have : Finite P := Finite.of_equiv V (Equiv.vaddConst p₀)
    have : Finite (AffineSubspaceDim F P m) := instFiniteAffineSubspaceDim F P m
    exact Fintype.ofFinite _
  · have : IsEmpty (AffineSubspaceDim F P m) :=
      ⟨fun s ↦ let ⟨p, _⟩ := s.property.1; hP ⟨p⟩⟩
    exact Fintype.ofIsEmpty

/-- There are no `m`-flats when `Module.finrank F V < m`. -/
theorem isEmpty_affineSubspaceDim_of_lt (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [FiniteDimensional F V] {m : ℕ}
    (hm : Module.finrank F V < m) :
    IsEmpty (AffineSubspaceDim F P m) := by
  refine ⟨fun s ↦ ?_⟩
  have hle : Module.finrank F s.val.direction ≤ Module.finrank F V :=
    Submodule.finrank_le s.val.direction
  rw [s.finrank_direction] at hle
  omega

end Carrier

section IncidenceAndDesignParameters

private lemma card_points_of_affineSpace (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Fintype F] [FiniteDimensional F V] [Nonempty P] :
    Nat.card P = Fintype.card F ^ Module.finrank F V := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_congr (Equiv.vaddConst p₀).symm, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := V)]

/-- A finite-dimensional affine space over `F` has `Fintype.card F ^ Module.finrank F V`
points. -/
theorem natCard_points_eq_pow (F P : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] [Nonempty P] :
    Nat.card P = Fintype.card F ^ Module.finrank F V :=
  card_points_of_affineSpace F P

private def flatPointsEquivDirection {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] {m : ℕ} (s : AffineSubspaceDim F P m) {p₀ : P} (hp₀ : p₀ ∈ s.val) :
    {p : P // p ∈ s} ≃ s.val.direction where
  toFun p := ⟨p.val -ᵥ p₀, AffineSubspace.vsub_mem_direction p.property hp₀⟩
  invFun v := ⟨v.val +ᵥ p₀, AffineSubspace.vadd_mem_of_mem_direction v.property hp₀⟩
  left_inv p := Subtype.ext (vsub_vadd p.val p₀)
  right_inv v := Subtype.ext (vadd_vsub v.val p₀)

/-- Every `m`-flat has `Fintype.card F ^ m` points. -/
theorem pointCount_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] {m : ℕ}
    (s : AffineSubspaceDim F P m) :
    pointCount P s = Fintype.card F ^ m := by
  obtain ⟨p₀, hp₀⟩ := s.nonempty
  have : Finite s.val.direction := Module.finite_of_finite F
  let _ : Fintype s.val.direction := Fintype.ofFinite _
  rw [pointCount, Nat.card_congr (flatPointsEquivDirection s hp₀), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := s.val.direction), s.finrank_direction]

/-- The configuration `(P, AffineSubspaceDim F P m)` is `(Fintype.card F ^ m)`-line-regular. -/
theorem isLineRegular_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] (m : ℕ) :
    IsLineRegular P (AffineSubspaceDim F P m) (Fintype.card F ^ m) where
  finite_pointsOn s := by
    obtain ⟨p₀, hp₀⟩ := s.nonempty
    have : Finite s.val.direction := Module.finite_of_finite F
    exact Finite.of_equiv s.val.direction (flatPointsEquivDirection s hp₀).symm
  pointCount_eq := pointCount_affineSubspaceDim

/-- Bijection between `m`-flats passing through `p` and `m`-dimensional subspaces of `V`. -/
noncomputable def linesThroughEquivSubmodule {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] (p : P) (m : ℕ) :
    {s : AffineSubspaceDim F P m // p ∈ s} ≃ {W : Submodule F V // Module.finrank F W = m} where
  toFun s := ⟨s.val.val.direction, s.val.finrank_direction⟩
  invFun W := ⟨⟨AffineSubspace.mk' p W.val,
    ⟨⟨p, AffineSubspace.self_mem_mk' p W.val⟩,
      by rw [AffineSubspace.direction_mk']; exact W.property⟩⟩,
    AffineSubspace.self_mem_mk' p W.val⟩
  left_inv s := Subtype.ext (AffineSubspaceDim.ext (AffineSubspace.mk'_eq s.property))
  right_inv W := Subtype.ext (AffineSubspace.direction_mk' p W.val)

/-- Direction component of `linesThroughEquivSubmodule`. -/
@[simp, grind =]
lemma linesThroughEquivSubmodule_apply {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] (p : P) (m : ℕ) (s : {s : AffineSubspaceDim F P m // p ∈ s}) :
    (linesThroughEquivSubmodule p m s).val = s.val.val.direction := by
  rfl

/-- Underlying affine subspace of `(linesThroughEquivSubmodule p m).symm W`. -/
@[simp, grind =]
lemma linesThroughEquivSubmodule_symm_apply {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] (p : P) (m : ℕ)
    (W : {W : Submodule F V // Module.finrank F W = m}) :
    ((linesThroughEquivSubmodule p m).symm W).val.val = AffineSubspace.mk' p W.val := by
  rfl

/-- Number of `m`-flats passing through any point `p : P` is `qChoose q d m`. -/
theorem lineCount_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] (p : P) (m : ℕ) :
    lineCount (AffineSubspaceDim F P m) p =
      qChoose (Fintype.card F) (Module.finrank F V) m := by
  rw [lineCount, Nat.card_congr (linesThroughEquivSubmodule p m),
    card_submodule_finrank_eq_qChoose]

/-- The configuration `(P, AffineSubspaceDim F P m)` is `qChoose q d m`-point-regular. -/
theorem isPointRegular_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] (m : ℕ) :
    IsPointRegular P (AffineSubspaceDim F P m)
      (qChoose (Fintype.card F) (Module.finrank F V) m) where
  finite_linesThrough p := by
    have : Finite V := Module.finite_of_finite F
    have : Finite (Submodule F V) :=
      Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
    exact Finite.of_equiv {W : Submodule F V // Module.finrank F W = m}
      (linesThroughEquivSubmodule p m).symm
  lineCount_eq p := lineCount_affineSubspaceDim p m

/-- The configuration `(P, AffineSubspaceDim F P m)` is tactical with parameters
`(qChoose q d m, q ^ m)`. -/
theorem isTactical_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] (m : ℕ) :
    IsTactical P (AffineSubspaceDim F P m)
      (qChoose (Fintype.card F) (Module.finrank F V) m) (Fintype.card F ^ m) where
  toIsPointRegular := isPointRegular_affineSubspaceDim m
  toIsLineRegular := isLineRegular_affineSubspaceDim m

private lemma finrank_comap_subtype_eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {L₀ W : Submodule F V} (hL₀ : Module.finrank F L₀ = 1) (hle : L₀ ≤ W) :
    Module.finrank F (L₀.comap W.subtype) = 1 := by
  let e : L₀.comap W.subtype ≃ₗ[F] L₀ :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.val, hle y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, hL₀]

private lemma finrank_map_mkQ_add_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {L₀ W : Submodule F V} (hL₀ : Module.finrank F L₀ = 1)
    (hle : L₀ ≤ W) :
    Module.finrank F (Submodule.map L₀.mkQ W) + 1 = Module.finrank F W := by
  let f : W →ₗ[F] V ⧸ L₀ := L₀.mkQ.domRestrict W
  have hker : LinearMap.ker f = L₀.comap W.subtype := by
    ext ⟨w, hw⟩
    simp [f, Submodule.mem_comap, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range f = Submodule.map L₀.mkQ W := by
    ext q
    simp [f, Submodule.mem_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_comap_subtype_eq_one hL₀ hle] at hrn
  exact hrn

/-- Bijection between `m`-flats (`1 ≤ m`) through distinct points `p₁ ≠ p₂` and
`(m - 1)`-dimensional subspaces of `V ⧸ (F ∙ (p₂ -ᵥ p₁))`. -/
noncomputable def pairLinesEquivQuotientSubmodule {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) {p₁ p₂ : P}
    (hne : p₁ ≠ p₂) :
    {s : AffineSubspaceDim F P m // p₁ ∈ s ∧ p₂ ∈ s} ≃
      {W' : Submodule F (V ⧸ (F ∙ (p₂ -ᵥ p₁))) // Module.finrank F W' = m - 1} where
  toFun s := ⟨Submodule.map (F ∙ (p₂ -ᵥ p₁)).mkQ s.val.val.direction, by
    have hv : p₂ -ᵥ p₁ ≠ 0 := vsub_ne_zero.mpr hne.symm
    have hL₀ : Module.finrank F (F ∙ (p₂ -ᵥ p₁)) = 1 := finrank_span_singleton hv
    have hle : F ∙ (p₂ -ᵥ p₁) ≤ s.val.val.direction :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (AffineSubspace.vsub_mem_direction s.property.2 s.property.1))
    have hadd := finrank_map_mkQ_add_one hL₀ hle
    rw [s.val.finrank_direction] at hadd
    omega⟩
  invFun W' := ⟨⟨AffineSubspace.mk' p₁ (Submodule.comap (F ∙ (p₂ -ᵥ p₁)).mkQ W'.val),
    ⟨⟨p₁, AffineSubspace.self_mem_mk' p₁ _⟩, by
      have hv : p₂ -ᵥ p₁ ≠ 0 := vsub_ne_zero.mpr hne.symm
      have hL₀ : Module.finrank F (F ∙ (p₂ -ᵥ p₁)) = 1 := finrank_span_singleton hv
      have hle : F ∙ (p₂ -ᵥ p₁) ≤ Submodule.comap (F ∙ (p₂ -ᵥ p₁)).mkQ W'.val :=
        Submodule.le_comap_mkQ _ W'.val
      have hadd := finrank_map_mkQ_add_one hL₀ hle
      rw [Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ]), W'.property] at hadd
      rw [AffineSubspace.direction_mk']
      omega⟩⟩,
    ⟨AffineSubspace.self_mem_mk' p₁ _, by
      change p₂ ∈ AffineSubspace.mk' p₁ (Submodule.comap (F ∙ (p₂ -ᵥ p₁)).mkQ W'.val)
      rw [AffineSubspace.mem_mk']
      exact Submodule.le_comap_mkQ _ W'.val (Submodule.mem_span_singleton_self _)⟩⟩
  left_inv s := by
    apply Subtype.ext
    apply AffineSubspaceDim.ext
    have hle : F ∙ (p₂ -ᵥ p₁) ≤ s.val.val.direction :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (AffineSubspace.vsub_mem_direction s.property.2 s.property.1))
    change AffineSubspace.mk' p₁
      (Submodule.comap (F ∙ (p₂ -ᵥ p₁)).mkQ
        (Submodule.map (F ∙ (p₂ -ᵥ p₁)).mkQ s.val.val.direction)) = s.val.val
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hle, AffineSubspace.mk'_eq s.property.1]
  right_inv W' := by
    apply Subtype.ext
    change Submodule.map (F ∙ (p₂ -ᵥ p₁)).mkQ
      (AffineSubspace.mk' p₁ (Submodule.comap (F ∙ (p₂ -ᵥ p₁)).mkQ W'.val)).direction = W'.val
    rw [AffineSubspace.direction_mk',
      Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])]

/-- Quotient submodule of `pairLinesEquivQuotientSubmodule hm hne s`. -/
@[simp, grind =]
lemma pairLinesEquivQuotientSubmodule_apply {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) {p₁ p₂ : P}
    (hne : p₁ ≠ p₂) (s : {s : AffineSubspaceDim F P m // p₁ ∈ s ∧ p₂ ∈ s}) :
    (pairLinesEquivQuotientSubmodule hm hne s).val =
      Submodule.map (F ∙ (p₂ -ᵥ p₁)).mkQ s.val.val.direction := by
  rfl

/-- Underlying affine subspace of `(pairLinesEquivQuotientSubmodule hm hne).symm W'`. -/
@[simp, grind =]
lemma pairLinesEquivQuotientSubmodule_symm_apply {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) {p₁ p₂ : P}
    (hne : p₁ ≠ p₂)
    (W' : {W' : Submodule F (V ⧸ (F ∙ (p₂ -ᵥ p₁))) // Module.finrank F W' = m - 1}) :
    ((pairLinesEquivQuotientSubmodule hm hne).symm W').val.val =
      AffineSubspace.mk' p₁ (Submodule.comap (F ∙ (p₂ -ᵥ p₁)).mkQ W'.val) := by
  rfl

/-- For `1 ≤ m` and distinct points `p₁ ≠ p₂`, the number of `m`-flats containing both `p₁` and
`p₂` equals `qChoose q (d - 1) (m - 1)`. -/
theorem pairLineCount_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) {p₁ p₂ : P}
    (hne : p₁ ≠ p₂) :
    pairLineCount (AffineSubspaceDim F P m) p₁ p₂ =
      qChoose (Fintype.card F) (Module.finrank F V - 1) (m - 1) := by
  have hv : p₂ -ᵥ p₁ ≠ 0 := vsub_ne_zero.mpr hne.symm
  have hL₀ : Module.finrank F (F ∙ (p₂ -ᵥ p₁)) = 1 := finrank_span_singleton hv
  have hqdim : Module.finrank F (V ⧸ (F ∙ (p₂ -ᵥ p₁))) = Module.finrank F V - 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank (F ∙ (p₂ -ᵥ p₁))
    omega
  rw [pairLineCount_def, Nat.card_congr (pairLinesEquivQuotientSubmodule hm hne),
    card_submodule_finrank_eq_qChoose, hqdim]

/-- For `1 ≤ m`, `(P, AffineSubspaceDim F P m)` is `qChoose q (d - 1) (m - 1)`-pairwise
balanced. -/
theorem isPairwiseBalanced_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Fintype F] [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) :
    IsPairwiseBalanced P (AffineSubspaceDim F P m)
      (qChoose (Fintype.card F) (Module.finrank F V - 1) (m - 1)) where
  finite_pairLines {p₁ p₂} hne := by
    have : Finite V := Module.finite_of_finite F
    have : Finite (V ⧸ (F ∙ (p₂ -ᵥ p₁))) :=
      Finite.of_surjective _ (F ∙ (p₂ -ᵥ p₁)).mkQ_surjective
    let f : Submodule F (V ⧸ (F ∙ (p₂ -ᵥ p₁))) → Set (V ⧸ (F ∙ (p₂ -ᵥ p₁))) := SetLike.coe
    have hfin : Finite (Submodule F (V ⧸ (F ∙ (p₂ -ᵥ p₁)))) :=
      Finite.of_injective f SetLike.coe_injective
    exact Finite.of_equiv _ (pairLinesEquivQuotientSubmodule hm hne).symm
  pairLineCount_eq hne := pairLineCount_affineSubspaceDim hm hne

/-- For `1 ≤ m`, `(P, AffineSubspaceDim F P m)` is a
`(q ^ m, qChoose q (d - 1) (m - 1))`-block design. -/
theorem isBlockDesign_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Fintype F] [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m) :
    IsBlockDesign P (AffineSubspaceDim F P m) (Fintype.card F ^ m)
      (qChoose (Fintype.card F) (Module.finrank F V - 1) (m - 1)) where
  toIsLineRegular := isLineRegular_affineSubspaceDim m
  toIsPairwiseBalanced := isPairwiseBalanced_affineSubspaceDim hm

private lemma mkQ_vsub_eq_of_mem_direction {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] {s : AffineSubspace F P} {p₀ p q : P} (hp : p ∈ s) (hq : q ∈ s) :
    s.direction.mkQ (p -ᵥ p₀) = s.direction.mkQ (q -ᵥ p₀) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hsub : (p -ᵥ p₀) - (q -ᵥ p₀) = p -ᵥ q := vsub_sub_vsub_cancel_right p q p₀
  rw [hsub]
  exact AffineSubspace.vsub_mem_direction hp hq

private lemma mk'_vadd_eq_mk'_of_mkQ_eq {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] {W : Submodule F V} {p₀ : P} {v₁ v₂ : V} (h : W.mkQ v₁ = W.mkQ v₂) :
    AffineSubspace.mk' (v₁ +ᵥ p₀) W = AffineSubspace.mk' (v₂ +ᵥ p₀) W := by
  rw [AffineSubspace.mk'_eq_mk'_iff, vadd_vsub_vadd_cancel_right]
  rwa [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h

private lemma sigma_mk_eq_of_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    {W₁ W₂ : {W : Submodule F V // Module.finrank F W = m}} (hW : W₁.val = W₂.val) {v₁ v₂ : V}
    (hv : W₁.val.mkQ v₁ = W₁.val.mkQ v₂) :
    (⟨W₁, W₁.val.mkQ v₁⟩ : Σ W : {W : Submodule F V // Module.finrank F W = m}, V ⧸ W.val) =
      ⟨W₂, W₂.val.mkQ v₂⟩ := by
  obtain ⟨W₁, h₁⟩ := W₁
  obtain ⟨W₂, h₂⟩ := W₂
  dsimp only at hW hv
  subst hW
  rw [hv]

/-- Sigma decomposition of `AffineSubspaceDim F P m` over direction subspaces `W` of dimension `m`
and cosets in `V ⧸ W` relative to a base point `p₀ : P`. -/
noncomputable def affineSubspaceDimEquivSigma {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] (p₀ : P) (m : ℕ) :
    AffineSubspaceDim F P m ≃
      Σ W : {W : Submodule F V // Module.finrank F W = m}, V ⧸ W.val where
  toFun s := ⟨⟨s.val.direction, s.finrank_direction⟩, s.val.direction.mkQ (s.nonempty.some -ᵥ p₀)⟩
  invFun x := Quotient.liftOn x.2
    (fun v ↦ ⟨AffineSubspace.mk' (v +ᵥ p₀) x.1.val,
      ⟨⟨v +ᵥ p₀, AffineSubspace.self_mem_mk' _ _⟩,
        by rw [AffineSubspace.direction_mk']; exact x.1.property⟩⟩)
    (fun _ _ h ↦ AffineSubspaceDim.ext (mk'_vadd_eq_mk'_of_mkQ_eq (Quotient.sound h)))
  left_inv s := by
    apply AffineSubspaceDim.ext
    change AffineSubspace.mk' ((s.nonempty.some -ᵥ p₀) +ᵥ p₀) s.val.direction = s.val
    rw [vsub_vadd, AffineSubspace.mk'_eq s.nonempty.some_mem]
  right_inv x := by
    rcases x with ⟨W, q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      let s : AffineSubspaceDim F P m :=
        ⟨AffineSubspace.mk' (v +ᵥ p₀) W.val,
          ⟨⟨v +ᵥ p₀, AffineSubspace.self_mem_mk' _ _⟩,
            by rw [AffineSubspace.direction_mk']; exact W.property⟩⟩
      have hdir : s.val.direction = W.val := AffineSubspace.direction_mk' (v +ᵥ p₀) W.val
      have hs_mem : s.nonempty.some ∈ AffineSubspace.mk' (v +ᵥ p₀) W.val := s.nonempty.some_mem
      have hv_mem : v +ᵥ p₀ ∈ AffineSubspace.mk' (v +ᵥ p₀) W.val :=
        AffineSubspace.self_mem_mk' _ _
      have hmkq : s.val.direction.mkQ (s.nonempty.some -ᵥ p₀) = s.val.direction.mkQ v := by
        simpa [vadd_vsub] using mkQ_vsub_eq_of_mem_direction (p₀ := p₀) hs_mem hv_mem
      change (⟨⟨s.val.direction, s.finrank_direction⟩,
        s.val.direction.mkQ (s.nonempty.some -ᵥ p₀)⟩ :
          Σ W : {W : Submodule F V // Module.finrank F W = m}, V ⧸ W.val) = ⟨W, W.val.mkQ v⟩
      exact sigma_mk_eq_of_eq hdir hmkq

/-- First Sigma coordinate of `affineSubspaceDimEquivSigma p₀ m s` is the direction of `s`. -/
@[simp, grind =]
lemma affineSubspaceDimEquivSigma_fst {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] (p₀ : P) (m : ℕ) (s : AffineSubspaceDim F P m) :
    (affineSubspaceDimEquivSigma p₀ m s).1.val = s.val.direction := by
  rfl

/-- Inverse evaluation of `affineSubspaceDimEquivSigma p₀ m` on a coset
`Submodule.Quotient.mk v`. -/
@[simp, grind =]
lemma affineSubspaceDimEquivSigma_symm_mk {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] (p₀ : P) (m : ℕ) (W : {W : Submodule F V // Module.finrank F W = m})
    (v : V) :
    ((affineSubspaceDimEquivSigma p₀ m).symm ⟨W, Submodule.Quotient.mk v⟩).val =
      AffineSubspace.mk' (v +ᵥ p₀) W.val := by
  rfl

/-- Total number of `m`-flats in a finite `d`-dimensional affine space over `𝔽_q` equals
`q ^ (d - m) * qChoose q d m`. -/
theorem natCard_affineSubspaceDim (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Fintype F] [FiniteDimensional F V] [Nonempty P] (m : ℕ) :
    Nat.card (AffineSubspaceDim F P m) =
      Fintype.card F ^ (Module.finrank F V - m) *
        qChoose (Fintype.card F) (Module.finrank F V) m := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have : Finite V := Module.finite_of_finite F
  have hfinW : Finite {W : Submodule F V // Module.finrank F W = m} := by
    have : Finite (Submodule F V) :=
      Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
    exact Subtype.finite
  let _ : Fintype {W : Submodule F V // Module.finrank F W = m} := Fintype.ofFinite _
  have : ∀ W : {W : Submodule F V // Module.finrank F W = m}, Finite (V ⧸ W.val) :=
    fun W ↦ Finite.of_surjective _ W.val.mkQ_surjective
  have hfib : ∀ W : {W : Submodule F V // Module.finrank F W = m},
      Nat.card (V ⧸ W.val) = Fintype.card F ^ (Module.finrank F V - m) := fun W ↦ by
    let _ : Fintype (V ⧸ W.val) := Fintype.ofFinite _
    have hadd := Submodule.finrank_quotient_add_finrank W.val
    rw [W.property] at hadd
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := V ⧸ W.val),
      show Module.finrank F (V ⧸ W.val) = Module.finrank F V - m by omega]
  rw [Nat.card_congr (affineSubspaceDimEquivSigma p₀ m), Nat.card_sigma]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_submodule_finrank_eq_qChoose, mul_comm]

end IncidenceAndDesignParameters

section Resolution

/-- The parallel class of all `m`-flats in `P` whose direction subspace equals `W`. -/
@[nolint defsWithUnderscore]
noncomputable def parallelClass_affineSubspaceDim (F P : Type*) {V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ)
    (W : Submodule F V) : Finset (AffineSubspaceDim F P m) := by
  classical exact Finset.univ.filter fun s ↦ s.val.direction = W

/-- Definitional unfolding of `Configuration.parallelClass_affineSubspaceDim`. -/
lemma parallelClass_affineSubspaceDim_def (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ)
    (W : Submodule F V) :
    parallelClass_affineSubspaceDim F P m W =
      @Finset.filter (AffineSubspaceDim F P m) (fun s ↦ s.val.direction = W)
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership in `parallelClass_affineSubspaceDim F P m W` holds iff `s.1.direction = W`. -/
@[simp, grind =]
lemma mem_parallelClass_affineSubspaceDim_iff {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] {m : ℕ} {W : Submodule F V}
    {s : AffineSubspaceDim F P m} :
    s ∈ parallelClass_affineSubspaceDim F P m W ↔ s.val.direction = W := by
  classical
  simp [parallelClass_affineSubspaceDim_def]

/-- When `Nonempty P` and `Module.finrank F W = m`, `parallelClass_affineSubspaceDim F P m W` is
a `1`-resolution class on `P`. -/
theorem parallelClass_affineSubspaceDim_isResolutionClass {F P V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] [Nonempty P]
    {m : ℕ} {W : Submodule F V} (hW : Module.finrank F W = m) :
    IsResolutionClass P (parallelClass_affineSubspaceDim F P m W) 1 := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let s₀ : AffineSubspaceDim F P m :=
    ⟨AffineSubspace.mk' p₀ W,
      ⟨⟨p₀, AffineSubspace.self_mem_mk' p₀ W⟩, by rw [AffineSubspace.direction_mk']; exact hW⟩⟩
  let sp : ∀ p : P, AffineSubspaceDim F P m := fun p ↦
    ⟨AffineSubspace.mk' p W,
      ⟨⟨p, AffineSubspace.self_mem_mk' p W⟩, by rw [AffineSubspace.direction_mk']; exact hW⟩⟩
  refine isResolutionClass_iff.mpr ⟨⟨s₀, mem_parallelClass_affineSubspaceDim_iff.mpr
    (AffineSubspace.direction_mk' p₀ W)⟩, Nat.one_pos, fun p ↦ ?_⟩
  have hsp : sp p ∈ parallelClass_affineSubspaceDim F P m W :=
    mem_parallelClass_affineSubspaceDim_iff.mpr (AffineSubspace.direction_mk' p W)
  refine Nat.card_eq_one_iff_exists.mpr
    ⟨⟨⟨sp p, hsp⟩, AffineSubspace.self_mem_mk' p W⟩, fun ⟨⟨s, hs⟩, hps⟩ ↦ ?_⟩
  apply Subtype.ext; apply Subtype.ext; apply AffineSubspaceDim.ext
  have hdir : s.val.direction = W := mem_parallelClass_affineSubspaceDim_iff.mp hs
  exact (AffineSubspace.mk'_eq hps).symm.trans (congrArg (AffineSubspace.mk' p) hdir)

/-- Every parallel class `parallelClass_affineSubspaceDim F P m W` with `Module.finrank F W = m`
has cardinality `Fintype.card F ^ (Module.finrank F V - m)`. -/
theorem card_parallelClass_affineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Fintype F] [FiniteDimensional F V] [Nonempty P] {m : ℕ}
    {W : Submodule F V} (hW : Module.finrank F W = m) :
    (parallelClass_affineSubspaceDim F P m W).card =
      Fintype.card F ^ (Module.finrank F V - m) := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have : Finite V := Module.finite_of_finite F
  have : Finite P := Finite.of_equiv V (Equiv.vaddConst p₀)
  let _ : Fintype P := Fintype.ofFinite P
  have hres := parallelClass_affineSubspaceDim_isResolutionClass (P := P) hW
  have := isLineRegular_affineSubspaceDim (F := F) (P := P) (V := V) m
  have hmul := hres.card_mul_eq_card_mul_alpha (k := Fintype.card F ^ m)
  rw [mul_one, ← Nat.card_eq_fintype_card (α := P), natCard_points_eq_pow F P] at hmul
  have hm_le : m ≤ Module.finrank F V := by
    rw [← hW]
    exact Submodule.finrank_le W
  have hpow : Fintype.card F ^ m * (parallelClass_affineSubspaceDim F P m W).card =
      Fintype.card F ^ m * Fintype.card F ^ (Module.finrank F V - m) := by
    rw [hmul, ← pow_add, Nat.add_sub_of_le hm_le]
  have hpos : 0 < Fintype.card F ^ m := pow_pos Fintype.card_pos m
  exact Nat.eq_of_mul_eq_mul_left hpos hpow

/-- Partition of `Finset.univ : Finset (AffineSubspaceDim F P m)` into parallel classes by
direction fibers `s ↦ s.1.direction`. -/
noncomputable def affineGeometryResolution (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ) :
    Finpartition (Finset.univ : Finset (AffineSubspaceDim F P m)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun s : AffineSubspaceDim F P m ↦ s.val.direction)

/-- Definitional unfolding of `Configuration.affineGeometryResolution`. -/
lemma affineGeometryResolution_def (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ) :
    affineGeometryResolution F P m =
      @Finpartition.ofSetoid (AffineSubspaceDim F P m) _ _
        (Setoid.ker fun s : AffineSubspaceDim F P m ↦ s.val.direction) (Classical.decRel _) := by
  rfl

/-- The part of `affineGeometryResolution F P m` containing `s` is
`parallelClass_affineSubspaceDim F P m s.1.direction`. -/
@[simp, grind =]
lemma part_affineGeometryResolution_eq (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ)
    (s : AffineSubspaceDim F P m) :
    (affineGeometryResolution F P m).part s =
      parallelClass_affineSubspaceDim F P m s.val.direction := by
  classical
  ext l
  rw [affineGeometryResolution_def, Finpartition.mem_part_ofSetoid_iff_rel,
    mem_parallelClass_affineSubspaceDim_iff, Setoid.ker_def, eq_comm]

/-- Over `[Nonempty P]`, the parts of `affineGeometryResolution F P m` are precisely the
`m`-dimensional parallel classes `parallelClass_affineSubspaceDim F P m W`. -/
lemma mem_parts_affineGeometryResolution_iff {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] [Nonempty P] {m : ℕ}
    {C : Finset (AffineSubspaceDim F P m)} :
    C ∈ (affineGeometryResolution F P m).parts ↔
      ∃ W : Submodule F V, Module.finrank F W = m ∧
        parallelClass_affineSubspaceDim F P m W = C := by
  constructor
  · intro hC
    obtain ⟨s, hs⟩ := (affineGeometryResolution F P m).nonempty_of_mem_parts hC
    refine ⟨s.val.direction, s.finrank_direction, ?_⟩
    rw [← part_affineGeometryResolution_eq, (affineGeometryResolution F P m).part_eq_of_mem hC hs]
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨p₀⟩ := ‹Nonempty P›
    let s₀ : AffineSubspaceDim F P m :=
      ⟨AffineSubspace.mk' p₀ W,
        ⟨⟨p₀, AffineSubspace.self_mem_mk' p₀ W⟩, by rw [AffineSubspace.direction_mk']; exact hW⟩⟩
    have hdir : s₀.val.direction = W := AffineSubspace.direction_mk' p₀ W
    rw [← hdir, ← part_affineGeometryResolution_eq]
    exact (affineGeometryResolution F P m).part_mem.mpr (Finset.mem_univ s₀)

/-- `affineGeometryResolution F P m` is a `1`-resolution of `(P, AffineSubspaceDim F P m)`. -/
theorem isAlphaResolution_affineGeometryResolution (F P : Type*) {V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] [Nonempty P]
    (m : ℕ) :
    IsAlphaResolution P (affineGeometryResolution F P m) 1 := by
  rw [isAlphaResolution_iff]
  intro C hC
  obtain ⟨W, hW, rfl⟩ := mem_parts_affineGeometryResolution_iff.mp hC
  exact parallelClass_affineSubspaceDim_isResolutionClass hW

/-- Number of parallel classes in `affineGeometryResolution F P m` equals `qChoose q d m`. -/
theorem card_parts_affineGeometryResolution (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Fintype F] [FiniteDimensional F V] [Nonempty P] (m : ℕ) :
    (affineGeometryResolution F P m).parts.card =
      qChoose (Fintype.card F) (Module.finrank F V) m := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hline := (isAlphaResolution_affineGeometryResolution F P m).lineCount_eq p₀
  rw [mul_one, lineCount_affineSubspaceDim p₀ m] at hline
  exact hline.symm

/-- For every `m : ℕ`, the affine geometry configuration `(P, AffineSubspaceDim F P m)` is
resolvable (`1`-resolvable). -/
theorem isResolvable_affineGeometry (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Finite F] [FiniteDimensional F V] [Nonempty P] (m : ℕ) :
    IsResolvable P (AffineSubspaceDim F P m) :=
  (isResolvable_iff P (AffineSubspaceDim F P m)).mpr
    ((isAlphaResolvable_iff P (AffineSubspaceDim F P m) 1).mpr
      ⟨affineGeometryResolution F P m, isAlphaResolution_affineGeometryResolution F P m⟩)

end Resolution

section PrimePowerExistence

private lemma prod_pow_sub_pow_eq_pow_mul {q n k : ℕ} (hq : 0 < q) (hk : k ≤ n) :
    ∏ i ∈ Finset.range k, (q ^ n - q ^ i) =
      (∏ i ∈ Finset.range k, q ^ i) * ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hk
  have h1 : 1 ≤ q ^ (n - i) := Nat.one_le_pow _ _ hq
  calc
    q ^ n - q ^ i = q ^ (i + (n - i)) - q ^ i * 1 := by rw [Nat.add_sub_of_le hin, mul_one]
    _ = q ^ i * q ^ (n - i) - q ^ i * 1 := by rw [pow_add]
    _ = q ^ i * (q ^ (n - i) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm

/-- Exact rational/real product formula for Gaussian binomial coefficients: over any field `R` of
characteristic zero, for `1 < q` and `m ≤ d`,
`(qChoose q d m : R) = (∏ i < m, (q ^ (d - i) - 1)) / (∏ i < m, (q ^ (m - i) - 1))`. -/
theorem qChoose_cast_eq_prod_div {R : Type*} [Field R] [CharZero R] (q : ℕ) (hq : 1 < q)
    {d m : ℕ} (hm : m ≤ d) :
    (qChoose q d m : R) =
      (∏ i ∈ Finset.range m, ((q : R) ^ (d - i) - 1)) /
        (∏ i ∈ Finset.range m, ((q : R) ^ (m - i) - 1)) := by
  have hq0 : 0 < q := by omega
  have hmul : qChoose q d m * ∏ i ∈ Finset.range m, (q ^ (m - i) - 1) =
      ∏ i ∈ Finset.range m, (q ^ (d - i) - 1) := by
    have hid := qChoose_mul_prod_pow_sub q hm
    rw [prod_pow_sub_pow_eq_pow_mul hq0 hm, prod_pow_sub_pow_eq_pow_mul hq0 (le_refl m)] at hid
    have hpow_pos : 0 < ∏ i ∈ Finset.range m, q ^ i :=
      Finset.prod_pos fun i _ ↦ pow_pos hq0 i
    have hid' : (∏ i ∈ Finset.range m, q ^ i) *
        (qChoose q d m * ∏ i ∈ Finset.range m, (q ^ (m - i) - 1)) =
        (∏ i ∈ Finset.range m, q ^ i) * ∏ i ∈ Finset.range m, (q ^ (d - i) - 1) := by
      calc
        (∏ i ∈ Finset.range m, q ^ i) *
            (qChoose q d m * ∏ i ∈ Finset.range m, (q ^ (m - i) - 1)) =
            qChoose q d m * ((∏ i ∈ Finset.range m, q ^ i) *
              ∏ i ∈ Finset.range m, (q ^ (m - i) - 1)) := by ring
        _ = (∏ i ∈ Finset.range m, q ^ i) * ∏ i ∈ Finset.range m, (q ^ (d - i) - 1) := hid
    exact Nat.eq_of_mul_eq_mul_left hpow_pos hid'
  have hcast : (qChoose q d m : R) * (∏ i ∈ Finset.range m, ((q : R) ^ (m - i) - 1)) =
      ∏ i ∈ Finset.range m, ((q : R) ^ (d - i) - 1) := by
    have h1 : (↑(∏ i ∈ Finset.range m, (q ^ (m - i) - 1)) : R) =
        ∏ i ∈ Finset.range m, ((q : R) ^ (m - i) - 1) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpow : 1 ≤ q ^ (m - i) := Nat.one_le_pow _ _ hq0
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
    have h2 : (↑(∏ i ∈ Finset.range m, (q ^ (d - i) - 1)) : R) =
        ∏ i ∈ Finset.range m, ((q : R) ^ (d - i) - 1) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpow : 1 ≤ q ^ (d - i) := Nat.one_le_pow _ _ hq0
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
    have hmulR : (↑(qChoose q d m) : R) * (↑(∏ i ∈ Finset.range m, (q ^ (m - i) - 1)) : R) =
        (↑(∏ i ∈ Finset.range m, (q ^ (d - i) - 1)) : R) := by
      have hc := congrArg (Nat.cast : ℕ → R) hmul
      simpa only [Nat.cast_mul] using hc
    have hmq : ((qChoose q d m : ℕ) : R) = qChoose (q : R) d m :=
      map_qChoose (Nat.castRingHom R) q d m
    rw [h1, h2, hmq] at hmulR
    exact hmulR
  have hden_ne : (∏ i ∈ Finset.range m, ((q : R) ^ (m - i) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hpow1 : 1 < q ^ (m - i) := one_lt_pow₀ hq (by omega)
    have hneNat : q ^ (m - i) - 1 ≠ 0 := by omega
    have hneR : ((q ^ (m - i) - 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr hneNat
    rwa [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at hneR
  exact eq_div_iff hden_ne |>.mpr hcast

/-- Strict design parameter inequalities for `AG_m(d, q)` when `1 < q` and `1 ≤ m < d`:
`q ^ m < q ^ d`, `qChoose q (d - 1) (m - 1) < qChoose q d m`, and
`qChoose q d m < q ^ (d - m) * qChoose q d m`. -/
theorem affineGeometry_strict_ineq {q m d : ℕ} (hq : 1 < q) (hm : 1 ≤ m) (hmd : m < d) :
    q ^ m < q ^ d ∧
      qChoose q (d - 1) (m - 1) < qChoose q d m ∧
      qChoose q d m < q ^ (d - m) * qChoose q d m := by
  refine ⟨Nat.pow_lt_pow_right hq hmd, ?_, ?_⟩
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [qChoose_succ_succ]
    have hpos_q : 0 < q ^ (m' + 1) := pow_pos (by omega) _
    have hpos_c : 0 < qChoose q d' (m' + 1) := qChoose_pos q (by omega)
    have hterm : 0 < q ^ (m' + 1) * qChoose q d' (m' + 1) := Nat.mul_pos hpos_q hpos_c
    omega
  · have hpos_c : 0 < qChoose q d m := qChoose_pos q hmd.le
    have hpow_gt : 1 < q ^ (d - m) := one_lt_pow₀ hq (by omega)
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hpow_gt hpos_c

private noncomputable def finIsoOfAffineSubspaceDim {F P V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Fintype F] [FiniteDimensional F V] {n m : ℕ}
    (e : P ≃ Fin n) :
    let B : Finset (Finset (Fin n)) := by
      classical
      exact Finset.univ.image fun s : AffineSubspaceDim F P m ↦
        Finset.univ.filter fun x : Fin n ↦ e.symm x ∈ s
    Iso P (AffineSubspaceDim F P m) (Fin n) ↥B := by
  classical
  let B : Finset (Finset (Fin n)) :=
    Finset.univ.image fun s : AffineSubspaceDim F P m ↦
      Finset.univ.filter fun x : Fin n ↦ e.symm x ∈ s
  have hinj : Function.Injective fun s : AffineSubspaceDim F P m ↦
      Finset.univ.filter fun x : Fin n ↦ e.symm x ∈ s := by
    intro s₁ s₂ h
    apply SetLike.coe_injective
    ext p
    have hp := Finset.ext_iff.mp h (e p)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      SetLike.mem_coe] using hp
  let lineEq : AffineSubspaceDim F P m ≃ ↥B :=
    { toFun := fun s ↦ ⟨Finset.univ.filter fun x : Fin n ↦ e.symm x ∈ s,
        Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
      invFun := fun b ↦ (Finset.mem_image.mp b.property).choose
      left_inv := fun s ↦ hinj (Finset.mem_image.mp
        (Finset.mem_image_of_mem (fun s : AffineSubspaceDim F P m ↦
          Finset.univ.filter fun x : Fin n ↦ e.symm x ∈ s) (Finset.mem_univ s))).choose_spec.2
      right_inv := fun b ↦
        Subtype.ext (Finset.mem_image.mp b.property).choose_spec.2 }
  exact
    { pointEquiv := e
      lineEquiv := lineEq
      mem_iff' := fun {p s} ↦ by
        change e p ∈ (lineEq s).val ↔ p ∈ s
        simp [lineEq] }

/-- For every prime power `q` and integers `1 ≤ m < d`, there exists a resolvable block design
`(Fin (q ^ d), L)` realizing `AG_m(d, q)` with parameters
`(q ^ d, q ^ (d - m) * qChoose q d m, qChoose q d m, q ^ m, qChoose q (d - 1) (m - 1))`
together with the strict parameter inequalities. -/
theorem exists_affineGeometry_of_isPrimePow {q m d : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m)
    (hmd : m < d) :
    ∃ (L : Type) (_ : Membership (Fin (q ^ d)) L) (_ : Fintype L) (_ : DecidableEq L),
      Nat.card L = q ^ (d - m) * qChoose q d m ∧
        IsTactical (Fin (q ^ d)) L (qChoose q d m) (q ^ m) ∧
          IsBlockDesign (Fin (q ^ d)) L (q ^ m) (qChoose q (d - 1) (m - 1)) ∧
            IsResolvable (Fin (q ^ d)) L ∧
              q ^ m < q ^ d ∧
                qChoose q (d - 1) (m - 1) < qChoose q d m ∧
                  qChoose q d m < q ^ (d - m) * qChoose q d m := by
  classical
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let E := GaloisField p k
  let _ : Fintype E := Fintype.ofFinite E
  have hEcard : Fintype.card E = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  have hdim : Module.finrank E (Fin d → E) = d := Module.finrank_fin_fun E
  have hPcard : Fintype.card (Fin d → E) = q ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, hEcard]
  let e : (Fin d → E) ≃ Fin (q ^ d) :=
    Fintype.equivOfCardEq (hPcard.trans (Fintype.card_fin (q ^ d)).symm)
  let B : Finset (Finset (Fin (q ^ d))) :=
    Finset.univ.image fun s : AffineSubspaceDim E (Fin d → E) m ↦
      Finset.univ.filter fun x : Fin (q ^ d) ↦ e.symm x ∈ s
  let iso : Iso (Fin d → E) (AffineSubspaceDim E (Fin d → E) m) (Fin (q ^ d)) ↥B :=
    finIsoOfAffineSubspaceDim e
  have hnat : Nat.card ↥B = q ^ (d - m) * qChoose q d m := by
    rw [← Nat.card_congr iso.lineEquiv,
      natCard_affineSubspaceDim E (Fin d → E) m, hEcard, hdim]
  have htac : IsTactical (Fin (q ^ d)) ↥B (qChoose q d m) (q ^ m) := by
    have h0 := isTactical_affineSubspaceDim (F := E) (P := Fin d → E) m
    rw [hEcard, hdim] at h0
    exact (iso.isTactical_iff).mp h0
  have hbd : IsBlockDesign (Fin (q ^ d)) ↥B (q ^ m) (qChoose q (d - 1) (m - 1)) := by
    have h0 := isBlockDesign_affineSubspaceDim (F := E) (P := Fin d → E) hm
    rw [hEcard, hdim] at h0
    exact (iso.isBlockDesign_iff).mp h0
  have hres : IsResolvable (Fin (q ^ d)) ↥B :=
    (iso.isResolvable_iff).mp (isResolvable_affineGeometry E (Fin d → E) m)
  obtain ⟨hineq1, hineq2, hineq3⟩ := affineGeometry_strict_ineq hq.one_lt hm hmd
  exact ⟨↥B, inferInstance, inferInstance, inferInstance, hnat, htac, hbd, hres,
    hineq1, hineq2, hineq3⟩

end PrimePowerExistence

section Witnesses

private lemma zmodTwo_card : Fintype.card (ZMod 2) = 2 := by simp

private lemma qChoose_two_two_one : qChoose 2 2 1 = 3 := by
  rw [qChoose_one_right, qNat_def]
  decide

private lemma qChoose_two_three_two : qChoose 2 3 2 = 7 := by
  rw [show (2 : ℕ) = 3 - 1 by decide, qChoose_symm 2 (by decide : 1 ≤ 3)]
  rw [qChoose_one_right, qNat_def]
  decide

private lemma qChoose_two_one_zero : qChoose 2 1 0 = 1 := by
  simp

/-- Positive concrete witness `AG_1(2, 2)`: the `4`-point affine plane over `𝔽₂` with `6` lines of
size `2`, replication number `3`, pair balance `1`, and `3` parallel classes of size `2`. -/
theorem ag_one_two_two_witness :
    Nat.card (Fin 2 → ZMod 2) = 4 ∧
      Nat.card (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 1) = 6 ∧
      IsTactical (Fin 2 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 1) 3 2 ∧
      IsBlockDesign (Fin 2 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 1) 2 1 ∧
      IsResolvable (Fin 2 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 1) ∧
      (affineGeometryResolution (ZMod 2) (Fin 2 → ZMod 2) 1).parts.card = 3 ∧
      ∀ C ∈ (affineGeometryResolution (ZMod 2) (Fin 2 → ZMod 2) 1).parts, C.card = 2 := by
  have hp := natCard_points_eq_pow (ZMod 2) (Fin 2 → ZMod 2)
  have hnb := natCard_affineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 1
  have htac := isTactical_affineSubspaceDim (F := ZMod 2) (P := Fin 2 → ZMod 2) 1
  have hbd := isBlockDesign_affineSubspaceDim (F := ZMod 2) (P := Fin 2 → ZMod 2) (m := 1) le_rfl
  have hres := isResolvable_affineGeometry (ZMod 2) (Fin 2 → ZMod 2) 1
  have hparts := card_parts_affineGeometryResolution (ZMod 2) (Fin 2 → ZMod 2) 1
  rw [zmodTwo_card, Module.finrank_fin_fun] at hp hnb htac hbd hparts
  rw [show (2 : ℕ) - 1 = 1 by rfl] at hnb hbd
  rw [show (1 : ℕ) - 1 = 0 by rfl] at hbd
  rw [qChoose_two_two_one] at hnb htac hparts
  rw [qChoose_two_one_zero] at hbd
  rw [show (2 : ℕ) ^ 1 = 2 by rfl] at hnb htac hbd
  rw [show (2 : ℕ) ^ 2 = 4 by rfl] at hp
  rw [show 2 * 3 = 6 by rfl] at hnb
  refine ⟨hp, hnb, htac, hbd, hres, hparts, fun C hC ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := mem_parts_affineGeometryResolution_iff.mp hC
  rw [card_parallelClass_affineSubspaceDim hW, zmodTwo_card, Module.finrank_fin_fun]
  decide

/-- Positive concrete witness `AG_2(3, 2)`: the `8`-point affine `3`-space over `𝔽₂` with `14`
planes of size `4`, replication number `7`, pair balance `3`, and `7` parallel classes of
size `2`. -/
theorem ag_two_three_two_witness :
    Nat.card (Fin 3 → ZMod 2) = 8 ∧
      Nat.card (AffineSubspaceDim (ZMod 2) (Fin 3 → ZMod 2) 2) = 14 ∧
      IsTactical (Fin 3 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 3 → ZMod 2) 2) 7 4 ∧
      IsBlockDesign (Fin 3 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 3 → ZMod 2) 2) 4 3 ∧
      IsResolvable (Fin 3 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 3 → ZMod 2) 2) ∧
      (affineGeometryResolution (ZMod 2) (Fin 3 → ZMod 2) 2).parts.card = 7 ∧
      ∀ C ∈ (affineGeometryResolution (ZMod 2) (Fin 3 → ZMod 2) 2).parts, C.card = 2 := by
  have hp := natCard_points_eq_pow (ZMod 2) (Fin 3 → ZMod 2)
  have hnb := natCard_affineSubspaceDim (ZMod 2) (Fin 3 → ZMod 2) 2
  have htac := isTactical_affineSubspaceDim (F := ZMod 2) (P := Fin 3 → ZMod 2) 2
  have hbd :=
    isBlockDesign_affineSubspaceDim (F := ZMod 2) (P := Fin 3 → ZMod 2) (m := 2) (by decide)
  have hres := isResolvable_affineGeometry (ZMod 2) (Fin 3 → ZMod 2) 2
  have hparts := card_parts_affineGeometryResolution (ZMod 2) (Fin 3 → ZMod 2) 2
  rw [zmodTwo_card, Module.finrank_fin_fun] at hp hnb htac hbd hparts
  rw [show (3 : ℕ) - 2 = 1 by rfl] at hnb
  rw [show (3 : ℕ) - 1 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl] at hbd
  rw [qChoose_two_three_two] at hnb htac hparts
  rw [qChoose_two_two_one] at hbd
  rw [show (2 : ℕ) ^ 2 = 4 by rfl] at htac hbd
  rw [show (2 : ℕ) ^ 3 = 8 by rfl] at hp
  rw [show (2 : ℕ) ^ 1 * 7 = 14 by rfl] at hnb
  refine ⟨hp, hnb, htac, hbd, hres, hparts, fun C hC ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := mem_parts_affineGeometryResolution_iff.mp hC
  rw [card_parallelClass_affineSubspaceDim hW, zmodTwo_card, Module.finrank_fin_fun]
  decide

/-- Negative witness when `m > d`: `AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 3` is empty,
has cardinality `0`, and is not `(1, 1)`-tactical. -/
theorem ag_three_two_two_isEmpty :
    IsEmpty (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 3) ∧
      Nat.card (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 3) = 0 ∧
      ¬ IsTactical (Fin 2 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 3) 1 1 := by
  have hemp := isEmpty_affineSubspaceDim_of_lt (ZMod 2) (Fin 2 → ZMod 2)
    (by rw [Module.finrank_fin_fun]; decide : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) < 3)
  refine ⟨hemp, Nat.card_of_isEmpty, fun htac ↦ ?_⟩
  have h0 : lineCount (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 3) 0 = 1 :=
    htac.lineCount_eq 0
  have hzero : lineCount (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 3) 0 = 0 := by
    rw [lineCount]
    exact Nat.card_of_isEmpty
  omega

/-- Boundary negative witness at `m = 0`: the `0`-flats in `(Fin 2 → ZMod 2)` do not form a
`(1, 1)`-block design. -/
theorem ag_zero_two_two_not_isBlockDesign :
    ¬ IsBlockDesign (Fin 2 → ZMod 2) (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 0) 1 1 := by
  intro hbd
  have hp := hbd.pairLineCount_eq (p₁ := fun _ ↦ 0) (p₂ := fun _ ↦ 1) (by decide)
  have hzero : pairLineCount (AffineSubspaceDim (ZMod 2) (Fin 2 → ZMod 2) 0)
      (fun _ ↦ 0) (fun _ ↦ 1) = 0 := by
    rw [pairLineCount_def, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨s, h0, h1⟩ ↦ ?_⟩
    have hdir : s.val.direction = ⊥ :=
      Submodule.finrank_eq_zero.mp s.finrank_direction
    have hv : (fun _ : Fin 2 ↦ (1 : ZMod 2)) -ᵥ (fun _ : Fin 2 ↦ (0 : ZMod 2)) ∈
        (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
      hdir ▸ AffineSubspace.vsub_mem_direction h1 h0
    rw [Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
    exact absurd hv (by decide)
  omega

end Witnesses

end Configuration
