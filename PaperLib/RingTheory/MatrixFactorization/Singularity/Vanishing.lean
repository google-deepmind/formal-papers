module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
public import TauCeti.RingTheory.GlobalDimension

import PaperLib.RingTheory.MatrixFactorization.Basic
import Mathlib.Data.Nat.Prime.Int
import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.FullyFaithful
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Smooth-Hypersurface Vanishing and Singular Separation for Matrix Factorizations

For a commutative ring $S$ and potential $w \in S$, this module establishes the contractibility and
homotopy-category vanishing dichotomy for finite-projective matrix factorizations
$\mathrm{MF}(S, w)$ and their homotopy category $\mathrm{HMF}(S, w)$:

- **Unit potential vanishing**: if $w \in S^\times$, every $X \in \mathrm{MF}(S, w)$ is contractible
  and every object of $\mathrm{HMF}(S, w)$ is zero.
- **Smooth / finite-global-dimension hypersurface vanishing**: if
  $w \in \mathrm{nonZeroDivisors}(S)$ and $S / (w)$ has uniformly bounded projective dimension or
  finite global dimension (in particular, when $S / (w)$ is a regular local ring, without any
  regularity or Noetherian assumption on $S$), every $X \in \mathrm{MF}(S, w)$ is contractible and
  every object of $\mathrm{HMF}(S, w)$ is zero.
- **Discrete valuation ring separation witness**: over $\mathbb{Z}_{(2)}$, every matrix
  factorization at the uniformizer $w = 2$ vanishes in $\mathrm{HMF}(\mathbb{Z}_{(2)}, 2)$, whereas
  the rank-one factorization $M(2, 2)$ at the singular potential $w = 4$ is non-contractible and
  nonzero in $\mathrm{HMF}(\mathbb{Z}_{(2)}, 4)$.

## Main declarations

- `TauCeti.MatrixFactorization.id_mem_nullHomotopic_of_isUnit`,
  `HomotopyCategory.isZero_of_isUnit`: unit potential vanishing.
- `TauCeti.MatrixFactorization.id_mem_nullHomotopic_of_hasProjectiveDimensionLE_quotient`,
  `HomotopyCategory.isZero_of_hasProjectiveDimensionLE_quotient`,
  `id_mem_nullHomotopic_of_globalDimension_quotient_le`,
  `HomotopyCategory.isZero_of_globalDimension_quotient_le`,
  `id_mem_nullHomotopic_of_isRegularLocalRing_quotient`,
  `HomotopyCategory.isZero_of_isRegularLocalRing_quotient`: hypersurface vanishing under finite
  quotient global dimension and regular local quotient specializations.
- `TauCeti.MatrixFactorization.isRegularLocalRing_localization_atPrime_span_two_int`,
  `isRegularLocalRing_quotient_two_loc_atPrime_span_two_int`,
  `id_mem_nullHomotopic_two_localization_atPrime_span_two_int`,
  `HomotopyCategory.isZero_two_localization_atPrime_span_two_int`,
  `not_id_rankOne_two_mem_nullHomotopic_loc_atPrime_span_two_int`,
  `HomotopyCategory.not_isZero_rankOne_two_loc_atPrime_span_two_int`: smooth vanishing versus
  singular non-vanishing on $\mathbb{Z}_{(2)}$ at $w = 2$ and $w = 4$.
-/

public section
noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits _root_.IsLocalRing

namespace TauCeti.MatrixFactorization

/-! ### 1. Unit and smooth-hypersurface vanishing -/

section SmoothVanishing

variable {S : Type u} [CommRing S] {w : S}

/-- **Unit potential vanishing (`MF`).** Over any commutative ring `S`, if the potential `w : S`
is a unit, then every finite-projective matrix factorization `X : MatrixFactorization S w` is
contractible (`𝟙 X ∈ nullHomotopic`). -/
theorem id_mem_nullHomotopic_of_isUnit (hw : IsUnit w) (X : MatrixFactorization S w) :
    𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X :=
  (homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic X).mp
    (Ideal.eq_top_of_isUnit_mem _ (potential_mem_homotopyAnnihilator X) hw)

/-- **Unit potential vanishing (`HMF`).** Over any commutative ring `S`, if the potential `w : S`
is a unit, then every object `Z` of `HomotopyCategory (S := S) (w := w)` is a zero object. -/
theorem HomotopyCategory.isZero_of_isUnit (hw : IsUnit w)
    (Z : HomotopyCategory (S := S) (w := w)) : IsZero Z := by
  change IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj Z.as)
  exact (MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    (id_mem_nullHomotopic_of_isUnit hw Z.as)

private theorem isProjective_of_isGorensteinProjective_of_hasProjectiveDimensionLE
    {A : Type u} [Ring A] (n : ℕ) (hn : ∀ N : ModuleCat.{u} A, HasProjectiveDimensionLE N n)
    {M : ModuleCat.{u} A} (hM : IsGorensteinProjective A M) : Projective M := by
  have lower : ∀ k : ℕ,
      (∀ N : ModuleCat.{u} A, IsGorensteinProjective A N → HasProjectiveDimensionLE N k) →
      ∀ N : ModuleCat.{u} A, IsGorensteinProjective A N → Projective N := by
    intro k
    induction k with
    | zero => exact fun h N hN ↦ (projective_iff_hasProjectiveDimensionLE_zero N).2 (h N hN)
    | succ k ih =>
      refine fun h ↦ ih fun N hN ↦ ?_
      obtain ⟨T, hT, ⟨e⟩, _, hP, hQ⟩ := hN.exists_projectiveCopresentation
      have : Projective T.X₂ := hP
      have hX₁ := hT.hasProjectiveDimensionLT_X₁ (k + 1)
        (hasProjectiveDimensionLT_of_ge T.X₂ 1 (k + 1) (by omega)) (h T.X₃ hQ)
      exact hasProjectiveDimensionLT_of_iso e (k + 1)
  exact lower n (fun N _ ↦ hn N) M hM

/-- **Hypersurface vanishing (`HasProjectiveDimensionLE` form).** Over any commutative ring `S`,
if `w ∈ nonZeroDivisors S` and every `S ⧸ Ideal.span {w}`-module has projective dimension at
most `n`, then every `X : MatrixFactorization S w` is contractible (`𝟙 X ∈ nullHomotopic`). -/
theorem id_mem_nullHomotopic_of_hasProjectiveDimensionLE_quotient
    (hw : w ∈ nonZeroDivisors S) (n : ℕ)
    (hn : ∀ N : ModuleCat.{u} (S ⧸ Ideal.span {w}), HasProjectiveDimensionLE N n)
    (X : MatrixFactorization S w) :
    𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by
  rw [← quotientGorensteinProjectiveCokernel_map_mem_projectiveStableIdeal_iff hw,
    CategoryTheory.Functor.map_id, ExactStructure.mem_projectiveStableIdeal_iff,
    ObjectProperty.factorsThrough_id_iff,
    GorensteinProjectiveModuleCat.exactStructure_isProjective_iff]
  exact isProjective_of_isGorensteinProjective_of_hasProjectiveDimensionLE n hn
    ((quotientGorensteinProjectiveCokernel hw).obj X).property

/-- **Hypersurface vanishing (`HomotopyCategory`, `HasProjectiveDimensionLE` form).** Over any
commutative ring `S`, if `w ∈ nonZeroDivisors S` and every `S ⧸ Ideal.span {w}`-module has
projective dimension at most `n`, then every object `Z` of `HomotopyCategory (S := S) (w := w)`
is a zero object. -/
theorem HomotopyCategory.isZero_of_hasProjectiveDimensionLE_quotient
    (hw : w ∈ nonZeroDivisors S) (n : ℕ)
    (hn : ∀ N : ModuleCat.{u} (S ⧸ Ideal.span {w}), HasProjectiveDimensionLE N n)
    (Z : HomotopyCategory (S := S) (w := w)) : IsZero Z := by
  change IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj Z.as)
  exact (MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    (id_mem_nullHomotopic_of_hasProjectiveDimensionLE_quotient hw n hn Z.as)

/-- **Hypersurface vanishing (`globalDimension` form).** Over any commutative ring `S`, if
`w ∈ nonZeroDivisors S` and `globalDimension (S ⧸ Ideal.span {w}) ≤ n`, then every
`X : MatrixFactorization S w` is contractible (`𝟙 X ∈ nullHomotopic`). -/
theorem id_mem_nullHomotopic_of_globalDimension_quotient_le
    (hw : w ∈ nonZeroDivisors S) (n : ℕ) (hn : globalDimension.{u} (S ⧸ Ideal.span {w}) ≤ n)
    (X : MatrixFactorization S w) :
    𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X :=
  id_mem_nullHomotopic_of_hasProjectiveDimensionLE_quotient hw n
    ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).1 hn) X

/-- **Hypersurface vanishing (`HomotopyCategory`, `globalDimension` form).** Over any commutative
ring `S`, if `w ∈ nonZeroDivisors S` and `globalDimension (S ⧸ Ideal.span {w}) ≤ n`, then every
object `Z` of `HomotopyCategory (S := S) (w := w)` is a zero object. -/
theorem HomotopyCategory.isZero_of_globalDimension_quotient_le
    (hw : w ∈ nonZeroDivisors S) (n : ℕ) (hn : globalDimension.{u} (S ⧸ Ideal.span {w}) ≤ n)
    (Z : HomotopyCategory (S := S) (w := w)) : IsZero Z :=
  HomotopyCategory.isZero_of_hasProjectiveDimensionLE_quotient hw n
    ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).1 hn) Z

/-- **Regular-local hypersurface vanishing (contractibility).** Over any commutative ring `S`
(without any Noetherian or regularity assumption on `S`), if `w ∈ nonZeroDivisors S` and the
quotient `S ⧸ Ideal.span {w}` is a regular local ring, then every `X : MatrixFactorization S w`
is contractible (`𝟙 X ∈ nullHomotopic`). -/
theorem id_mem_nullHomotopic_of_isRegularLocalRing_quotient
    (hw : w ∈ nonZeroDivisors S) [IsRegularLocalRing (S ⧸ Ideal.span {w})]
    (X : MatrixFactorization S w) :
    𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X :=
  id_mem_nullHomotopic_of_globalDimension_quotient_le hw
    (maximalIdeal (S ⧸ Ideal.span {w})).spanFinrank
    (TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u}.trans
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S ⧸ Ideal.span {w})).symm).le X

/-- **Regular-local hypersurface vanishing (`HomotopyCategory`).** Over any commutative ring `S`
(without any Noetherian or regularity assumption on `S`), if `w ∈ nonZeroDivisors S` and the
quotient `S ⧸ Ideal.span {w}` is a regular local ring, then every object `Z` of
`HomotopyCategory (S := S) (w := w)` is a zero object. -/
theorem HomotopyCategory.isZero_of_isRegularLocalRing_quotient
    (hw : w ∈ nonZeroDivisors S) [IsRegularLocalRing (S ⧸ Ideal.span {w})]
    (Z : HomotopyCategory (S := S) (w := w)) : IsZero Z :=
  HomotopyCategory.isZero_of_globalDimension_quotient_le hw
    (maximalIdeal (S ⧸ Ideal.span {w})).spanFinrank
    (TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u}.trans
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S ⧸ Ideal.span {w})).symm).le Z

end SmoothVanishing

/-! ### 2. Discrete valuation ring separation witness -/

section DVRWitness

/-- Local primality instance for the principal ideal `(2)` in `ℤ`, scoped to `DVRWitness`. -/
local instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two

private lemma isDomain_localization_atPrime_span_two_int :
    IsDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors

private lemma two_ne_zero_localization_atPrime_span_two_int :
    (2 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) ≠ 0 := by
  intro h0
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) :=
    IsLocalization.injective _ (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  exact (by decide : (2 : ℤ) ≠ 0) (hinj (by simpa using h0))

private lemma two_mem_nonZeroDivisors_localization_atPrime_span_two_int :
    (2 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∈
      nonZeroDivisors (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  have := isDomain_localization_atPrime_span_two_int
  mem_nonZeroDivisors_of_ne_zero two_ne_zero_localization_atPrime_span_two_int

private lemma maximalIdeal_localization_atPrime_span_two_int :
    maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) =
      Ideal.span {(2 : Localization.AtPrime (Ideal.span {(2 : ℤ)}))} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, map_ofNat]

/-- The localization `ℤ_{(2)}` (`Localization.AtPrime (Ideal.span {(2 : ℤ)})`) is a regular
local ring (a discrete valuation ring with uniformizer `2`). -/
theorem isRegularLocalRing_localization_atPrime_span_two_int :
    IsRegularLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
    two_mem_nonZeroDivisors_localization_atPrime_span_two_int
    maximalIdeal_localization_atPrime_span_two_int

/-- At the uniformizer `w = 2`, the quotient `ℤ_{(2)} ⧸ Ideal.span {2}` of
`Localization.AtPrime (Ideal.span {(2 : ℤ)})` is a regular local ring. -/
theorem isRegularLocalRing_quotient_two_loc_atPrime_span_two_int :
    IsRegularLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
      Ideal.span {(2 : Localization.AtPrime (Ideal.span {(2 : ℤ)}))}) := by
  let S₀ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have : IsRegularLocalRing S₀ := isRegularLocalRing_localization_atPrime_span_two_int
  have hmax := maximalIdeal_localization_atPrime_span_two_int
  have h2_mem : (2 : S₀) ∈ maximalIdeal S₀ := hmax ▸ Ideal.mem_span_singleton_self _
  have h2_not_sq : (2 : S₀) ∉ maximalIdeal S₀ ^ 2 := fun hsq ↦ by
    rw [hmax, sq, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hsq
    obtain ⟨c, hc⟩ := hsq
    have := isDomain_localization_atPrime_span_two_int
    have h2c : (2 : S₀) * c = 1 :=
      mul_left_cancel₀ two_ne_zero_localization_atPrime_span_two_int (by linear_combination -hc)
    exact (mem_maximalIdeal _).mp h2_mem (IsUnit.of_mul_eq_one c h2c)
  exact TauCeti.IsRegularLocalRing.quotient_span_singleton h2_mem h2_not_sq

/-- **Smooth DVR vanishing witness (`MF`).** Over `ℤ_{(2)}` at the uniformizer `w = 2`, every
matrix factorization `X : MatrixFactorization (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2` is
contractible (`𝟙 X ∈ nullHomotopic`). -/
theorem id_mem_nullHomotopic_two_localization_atPrime_span_two_int
    (X : MatrixFactorization (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2) :
    𝟙 X ∈ (nullHomotopic (S := Localization.AtPrime (Ideal.span {(2 : ℤ)})) (w := 2)).hom X X :=
  have := isRegularLocalRing_quotient_two_loc_atPrime_span_two_int
  id_mem_nullHomotopic_of_isRegularLocalRing_quotient
    two_mem_nonZeroDivisors_localization_atPrime_span_two_int X

/-- **Smooth DVR vanishing witness (`HMF`).** Over `ℤ_{(2)}` at the uniformizer `w = 2`, every
object `Z` of `HomotopyCategory (S := Localization.AtPrime (Ideal.span {(2 : ℤ)})) (w := 2)` is
a zero object. -/
theorem HomotopyCategory.isZero_two_localization_atPrime_span_two_int
    (Z : HomotopyCategory (S := Localization.AtPrime (Ideal.span {(2 : ℤ)})) (w := 2)) :
    IsZero Z :=
  have := isRegularLocalRing_quotient_two_loc_atPrime_span_two_int
  HomotopyCategory.isZero_of_isRegularLocalRing_quotient
    two_mem_nonZeroDivisors_localization_atPrime_span_two_int Z

/-- **Singular DVR separation witness (`MF`).** Over `ℤ_{(2)}` at the singular potential
`w = 4 = 2 * 2`, the rank-one matrix factorization `rankOne 2 2` is not contractible
(`𝟙 _ ∉ nullHomotopic`). -/
theorem not_id_rankOne_two_mem_nullHomotopic_loc_atPrime_span_two_int :
    𝟙 (rankOne (2 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2 (by norm_num)) ∉
      (nullHomotopic (S := Localization.AtPrime (Ideal.span {(2 : ℤ)})) (w := 4)).hom _ _ := by
  rw [id_rankOne_mem_nullHomotopic_iff, Set.pair_eq_singleton,
    ← maximalIdeal_localization_atPrime_span_two_int]
  exact fun h1 ↦ (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- **Singular DVR separation witness (`HMF`).** Over `ℤ_{(2)}` at the singular potential
`w = 4 = 2 * 2`, the image of `rankOne 2 2` in
`HomotopyCategory (S := Localization.AtPrime (Ideal.span {(2 : ℤ)})) (w := 4)` is not a zero
object. -/
theorem HomotopyCategory.not_isZero_rankOne_two_loc_atPrime_span_two_int :
    ¬ IsZero ((nullHomotopic (S := Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (w := 4)).quotientFunctor.obj
      (rankOne (2 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2 (by norm_num))) := by
  rw [MorphismIdeal.isZero_quotientFunctor_obj_iff]
  exact not_id_rankOne_two_mem_nullHomotopic_loc_atPrime_span_two_int

end DVRWitness

end TauCeti.MatrixFactorization
