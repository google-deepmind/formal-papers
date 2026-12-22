module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Quotients, Localizations, and Chinese Remainder Decompositions of `AdjoinRoot`

Canonical algebra equivalences for extended-ideal quotients, submonoid and principal localizations,
and coprime Chinese Remainder and Lagrange decompositions of `AdjoinRoot f = R[X] / (f)` over an
arbitrary commutative ring `R`:

1. **Extended-ideal quotients**: `AdjoinRoot.quotMapAlgEquiv` (over `R`) and
   `AdjoinRoot.quotMapQuotientAlgEquiv` (over `R ⧸ I`), upgrading `AdjoinRoot.quotEquivQuotMap` to
   `AdjoinRoot`-typed codomains and residue-ring scalars.
2. **Submonoid and principal localizations**: `AdjoinRoot.localizationAlgEquivR` (without requiring
   `[Algebra S C]`), `AdjoinRoot.localizationAlgEquiv` (over `S`), `AdjoinRoot.isLocalization_map`,
   and `IsLocalization.Away` specializations `AdjoinRoot.localizationAwayAlgEquivR` and
   `AdjoinRoot.localizationAwayAlgEquiv`.
3. **Chinese Remainder, orthogonal idempotents, and Lagrange split decompositions**:
   `AdjoinRoot.mulCoprimeAlgEquiv`, `AdjoinRoot.finsetProdCoprimeAlgEquiv`,
   `AdjoinRoot.piCoprimeAlgEquiv`, orthogonal idempotents `AdjoinRoot.coprimeFactorIdempotent`,
   `AdjoinRoot.quotXSubCAlgEquiv`, and `AdjoinRoot.prodXSubCAlgEquiv`.
4. **Domain-authentic witnesses over `ℤ`**: positive splitting and nontrivial idempotent for
   `X * (X - 1)`, contrasted with non-coprimality, absence of nontrivial idempotents, and
   non-isomorphism to `ℤ × ℤ` for `X * (X - 2)`.

## Main declarations

* `AdjoinRoot.algEquivOfEq_mk`: evaluation lemma on `AdjoinRoot.mk` for `AdjoinRoot.algEquivOfEq`
  (complementing `AdjoinRoot.algHomOfDvd_mk` from `TauCeti.RingTheory.AdjoinRoot.Basic`).
* `AdjoinRoot.quotMapAlgEquiv`, `AdjoinRoot.quotMapQuotientAlgEquiv`: extended-ideal quotient
  equivalences over `R` and `R ⧸ I`.
* `AdjoinRoot.localizationAlgEquivR`, `AdjoinRoot.localizationAlgEquiv`,
  `AdjoinRoot.isLocalization_map`, `AdjoinRoot.localizationAwayAlgEquivR`,
  `AdjoinRoot.localizationAwayAlgEquiv`: submonoid and principal localizations of `AdjoinRoot`.
* `AdjoinRoot.span_finsetProd_eq_iInf_of_pairwise_isCoprime`,
  `AdjoinRoot.span_prod_eq_iInf_of_pairwise_isCoprime`: principal product-ideal infimum
  identities for pairwise coprime polynomial families.
* `AdjoinRoot.mulCoprimeAlgEquiv`, `AdjoinRoot.finsetProdCoprimeAlgEquiv`,
  `AdjoinRoot.piCoprimeAlgEquiv`, `AdjoinRoot.coprimeFactorIdempotent`,
  `AdjoinRoot.quotXSubCAlgEquiv`, `AdjoinRoot.prodXSubCAlgEquiv`: coprime CRT, orthogonal
  idempotents, and Lagrange evaluation decompositions.
* `AdjoinRoot.adjoinRootXXSubOneIntEquiv`,
  `AdjoinRoot.exists_nontrivial_idempotent_X_mul_X_sub_one_int`,
  `AdjoinRoot.not_isCoprime_X_X_sub_two_int`,
  `AdjoinRoot.eq_zero_or_eq_one_of_isIdempotentElem_X_mul_X_sub_two_int`,
  `AdjoinRoot.isEmpty_ringEquiv_X_mul_X_sub_two_int_prod`: positive and sharpness witnesses over
  `ℤ`.
-/

public section

open Function Polynomial

namespace AdjoinRoot

section Basic

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- `algEquivOfEq R f g hfg` maps the residue class `mk f p` to `mk g p`. -/
@[simp, grind =]
theorem algEquivOfEq_mk {f g : S[X]} (hfg : f = g) (p : S[X]) :
    algEquivOfEq R f g hfg (mk f p) = mk g p := by
  rw [coe_algEquivOfEq, algHomOfDvd_mk]

end Basic

/-! ### 1. Extended-ideal quotient algebra equivalences -/

section Quotient

variable {R : Type*} [CommRing R] (f : R[X]) (I : Ideal R)

/-- The canonical `R`-algebra isomorphism between `(AdjoinRoot f) ⧸ I · (AdjoinRoot f)` and
`AdjoinRoot (f.map (Ideal.Quotient.mk I))` for `f : R[X]` and `I : Ideal R`, with codomain typed
directly in `AdjoinRoot`. -/
noncomputable def quotMapAlgEquiv :
    ((AdjoinRoot f) ⧸ Ideal.map (of f) I) ≃ₐ[R]
      AdjoinRoot (f.map (Ideal.Quotient.mk I)) :=
  quotEquivQuotMap f I

/-- Explicit definition of `AdjoinRoot.quotMapAlgEquiv` via `AdjoinRoot.quotEquivQuotMap`. -/
theorem quotMapAlgEquiv_def : quotMapAlgEquiv f I = quotEquivQuotMap f I := (rfl)

/-- Underlying `RingEquiv` bridge for `AdjoinRoot.quotMapAlgEquiv`. -/
theorem quotMapAlgEquiv_toRingEquiv :
    (quotMapAlgEquiv f I).toRingEquiv = quotAdjoinRootEquivQuotPolynomialQuot I f := (rfl)

/-- `quotMapAlgEquiv f I` sends the residue of `mk f g` modulo `I · AdjoinRoot f` to
`mk (f.map (Ideal.Quotient.mk I)) (g.map (Ideal.Quotient.mk I))`. -/
@[simp, grind =]
theorem quotMapAlgEquiv_mk (g : R[X]) :
    quotMapAlgEquiv f I (Ideal.Quotient.mk (Ideal.map (of f) I) (mk f g)) =
      mk (f.map (Ideal.Quotient.mk I)) (g.map (Ideal.Quotient.mk I)) :=
  quotEquivQuotMap_apply_mk f g I

/-- `quotMapAlgEquiv f I` sends the residue of `root f` to the adjoined root of
`f.map (Ideal.Quotient.mk I)`. -/
@[simp, grind =]
theorem quotMapAlgEquiv_root :
    quotMapAlgEquiv f I (Ideal.Quotient.mk (Ideal.map (of f) I) (root f)) =
      root (f.map (Ideal.Quotient.mk I)) := by
  rw [← mk_X, quotMapAlgEquiv_mk, Polynomial.map_X, mk_X]

/-- `quotMapAlgEquiv f I` sends the residue of `of f r` to
`of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r)`. -/
@[simp, grind =]
theorem quotMapAlgEquiv_of (r : R) :
    quotMapAlgEquiv f I (Ideal.Quotient.mk (Ideal.map (of f) I) (of f r)) =
      of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r) := by
  rw [← mk_C, quotMapAlgEquiv_mk, Polynomial.map_C, mk_C]

/-- `(quotMapAlgEquiv f I).symm` sends `mk (f.map (Ideal.Quotient.mk I)) (g.map ...)` back to
the residue of `mk f g` modulo `I · AdjoinRoot f`. -/
@[simp, grind =]
theorem quotMapAlgEquiv_symm_mk_map (g : R[X]) :
    (quotMapAlgEquiv f I).symm (mk (f.map (Ideal.Quotient.mk I)) (g.map (Ideal.Quotient.mk I))) =
      Ideal.Quotient.mk (Ideal.map (of f) I) (mk f g) :=
  quotEquivQuotMap_symm_apply_mk f g I

/-- `(quotMapAlgEquiv f I).symm` sends `root (f.map (Ideal.Quotient.mk I))` to the residue of
`root f` modulo `I · AdjoinRoot f`. -/
@[simp, grind =]
theorem quotMapAlgEquiv_symm_root :
    (quotMapAlgEquiv f I).symm (root (f.map (Ideal.Quotient.mk I))) =
      Ideal.Quotient.mk (Ideal.map (of f) I) (root f) := by
  rw [AlgEquiv.symm_apply_eq, quotMapAlgEquiv_root]

/-- `(quotMapAlgEquiv f I).symm` sends `of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r)`
to the residue of `of f r` modulo `I · AdjoinRoot f`. -/
@[simp, grind =]
theorem quotMapAlgEquiv_symm_of (r : R) :
    (quotMapAlgEquiv f I).symm (of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r)) =
      Ideal.Quotient.mk (Ideal.map (of f) I) (of f r) := by
  rw [AlgEquiv.symm_apply_eq, quotMapAlgEquiv_of]

/-- Canonical `(R ⧸ I)`-algebra structure on `(AdjoinRoot f) ⧸ Ideal.map (of f) I`, definitionally
equal to `Ideal.Quotient.algebraQuotientMapQuotient`. -/
noncomputable instance instAlgebraQuotientMapOf {f : R[X]} {I : Ideal R} :
    Algebra (R ⧸ I) ((AdjoinRoot f) ⧸ Ideal.map (of f) I) :=
  Ideal.Quotient.algebraQuotientMapQuotient

/-- Canonical scalar tower `R → R ⧸ I → (AdjoinRoot f) ⧸ Ideal.map (of f) I`, definitionally
equal to `Ideal.Quotient.tower_quotient_map_quotient`. -/
instance instIsScalarTowerQuotientMapOf {f : R[X]} {I : Ideal R} :
    IsScalarTower R (R ⧸ I) ((AdjoinRoot f) ⧸ Ideal.map (of f) I) :=
  Ideal.Quotient.tower_quotient_map_quotient

/-- Upgrade of `AdjoinRoot.quotMapAlgEquiv` to a canonical `(R ⧸ I)`-algebra isomorphism, using the
canonical `Ideal.Quotient.algebraQuotientMapQuotient` instance on the left-hand quotient. -/
noncomputable def quotMapQuotientAlgEquiv :
    ((AdjoinRoot f) ⧸ Ideal.map (of f) I) ≃ₐ[R ⧸ I]
      AdjoinRoot (f.map (Ideal.Quotient.mk I)) :=
  AlgEquiv.ofCommutes (e := (quotMapAlgEquiv f I).toRingEquiv) fun x ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change quotEquivQuotMap f I (Ideal.Quotient.mk (Ideal.map (of f) I) (mk f (C r))) =
      mk (f.map (Ideal.Quotient.mk I)) (C (Ideal.Quotient.mk I r))
    rw [quotEquivQuotMap_apply_mk, Polynomial.map_C]
    rfl

/-- Underlying `RingEquiv` bridge for `AdjoinRoot.quotMapQuotientAlgEquiv`. -/
theorem quotMapQuotientAlgEquiv_toRingEquiv :
    (quotMapQuotientAlgEquiv f I).toRingEquiv = (quotMapAlgEquiv f I).toRingEquiv := (rfl)

/-- Restricting scalars of `AdjoinRoot.quotMapQuotientAlgEquiv` from `R ⧸ I` to `R` recovers
`AdjoinRoot.quotMapAlgEquiv`. -/
@[simp]
theorem quotMapQuotientAlgEquiv_restrictScalars :
    (quotMapQuotientAlgEquiv f I).restrictScalars R = quotMapAlgEquiv f I := by ext; rfl

/-- `quotMapQuotientAlgEquiv f I` sends the residue of `mk f g` modulo `I · AdjoinRoot f` to
`mk (f.map (Ideal.Quotient.mk I)) (g.map (Ideal.Quotient.mk I))`. -/
@[simp, grind =]
theorem quotMapQuotientAlgEquiv_mk (g : R[X]) :
    quotMapQuotientAlgEquiv f I (Ideal.Quotient.mk (Ideal.map (of f) I) (mk f g)) =
      mk (f.map (Ideal.Quotient.mk I)) (g.map (Ideal.Quotient.mk I)) :=
  quotMapAlgEquiv_mk f I g

/-- `quotMapQuotientAlgEquiv f I` sends the residue of `root f` to the adjoined root of
`f.map (Ideal.Quotient.mk I)`. -/
@[simp, grind =]
theorem quotMapQuotientAlgEquiv_root :
    quotMapQuotientAlgEquiv f I (Ideal.Quotient.mk (Ideal.map (of f) I) (root f)) =
      root (f.map (Ideal.Quotient.mk I)) :=
  quotMapAlgEquiv_root f I

/-- `quotMapQuotientAlgEquiv f I` sends the residue of `of f r` to
`of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r)`. -/
@[simp, grind =]
theorem quotMapQuotientAlgEquiv_of (r : R) :
    quotMapQuotientAlgEquiv f I (Ideal.Quotient.mk (Ideal.map (of f) I) (of f r)) =
      of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r) :=
  quotMapAlgEquiv_of f I r

/-- `(quotMapQuotientAlgEquiv f I).symm` sends `mk (f.map (Ideal.Quotient.mk I)) (g.map ...)`
back to the residue of `mk f g` modulo `I · AdjoinRoot f`. -/
@[simp, grind =]
theorem quotMapQuotientAlgEquiv_symm_mk_map (g : R[X]) :
    (quotMapQuotientAlgEquiv f I).symm
        (mk (f.map (Ideal.Quotient.mk I)) (g.map (Ideal.Quotient.mk I))) =
      Ideal.Quotient.mk (Ideal.map (of f) I) (mk f g) :=
  quotMapAlgEquiv_symm_mk_map f I g

/-- `(quotMapQuotientAlgEquiv f I).symm` sends `root (f.map (Ideal.Quotient.mk I))` to the residue
of `root f` modulo `I · AdjoinRoot f`. -/
@[simp, grind =]
theorem quotMapQuotientAlgEquiv_symm_root :
    (quotMapQuotientAlgEquiv f I).symm (root (f.map (Ideal.Quotient.mk I))) =
      Ideal.Quotient.mk (Ideal.map (of f) I) (root f) :=
  quotMapAlgEquiv_symm_root f I

/-- `(quotMapQuotientAlgEquiv f I).symm` sends
`of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r)` to the residue of `of f r` modulo
`I · AdjoinRoot f`. -/
@[simp, grind =]
theorem quotMapQuotientAlgEquiv_symm_of (r : R) :
    (quotMapQuotientAlgEquiv f I).symm
        (of (f.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I r)) =
      Ideal.Quotient.mk (Ideal.map (of f) I) (of f r) :=
  quotMapAlgEquiv_symm_of f I r

end Quotient

/-! ### 2. Submonoid and principal localization of `AdjoinRoot` -/

section Localization

variable {R : Type*} [CommRing R]

section Submonoid

variable (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] (f : R[X])

private lemma isUnit_map_algebraMapSubmonoid (y : Algebra.algebraMapSubmonoid (AdjoinRoot f) M) :
    IsUnit (map (algebraMap R S) f (f.map (algebraMap R S)) dvd_rfl y.val) := by
  rcases y with ⟨_, m, hm, rfl⟩
  change IsUnit (map (algebraMap R S) f (f.map (algebraMap R S)) dvd_rfl (of f m))
  rw [map_of]
  exact (IsLocalization.map_units S ⟨m, hm⟩).map (of (f.map (algebraMap R S)))

private lemma isUnit_algebraMap_localization
    (C : Type*) [CommRing C] [Algebra R C] [Algebra (AdjoinRoot f) C]
    [IsScalarTower R (AdjoinRoot f) C]
    [IsLocalization (Algebra.algebraMapSubmonoid (AdjoinRoot f) M) C] (m : M) :
    IsUnit (algebraMap R C m.val) := by
  rw [IsScalarTower.algebraMap_apply R (AdjoinRoot f) C]
  exact IsLocalization.map_units C
    (⟨algebraMap R (AdjoinRoot f) m.val, Algebra.mem_algebraMapSubmonoid_of_mem m⟩ :
      Algebra.algebraMapSubmonoid (AdjoinRoot f) M)

private noncomputable def baseLocalizationAlgHom
    (C : Type*) [CommRing C] [Algebra R C] [Algebra (AdjoinRoot f) C]
    [IsScalarTower R (AdjoinRoot f) C]
    [IsLocalization (Algebra.algebraMapSubmonoid (AdjoinRoot f) M) C] : S →ₐ[R] C where
  toRingHom := IsLocalization.lift (M := M) (S := S) (isUnit_algebraMap_localization M f C)
  commutes' r := IsLocalization.lift_eq (S := S) (isUnit_algebraMap_localization M f C) r

private lemma eval₂_baseLocalizationAlgHom_root
    (C : Type*) [CommRing C] [Algebra R C] [Algebra (AdjoinRoot f) C]
    [IsScalarTower R (AdjoinRoot f) C]
    [IsLocalization (Algebra.algebraMapSubmonoid (AdjoinRoot f) M) C] :
    (f.map (algebraMap R S)).eval₂ (baseLocalizationAlgHom M S f C)
      (algebraMap (AdjoinRoot f) C (root f)) = 0 := by
  rw [eval₂_map]
  have hcomp :
      (baseLocalizationAlgHom M S f C).toRingHom.comp (algebraMap R S) =
        (algebraMap (AdjoinRoot f) C).comp (of f) := by
    ext r
    change IsLocalization.lift (S := S) (isUnit_algebraMap_localization M f C) (algebraMap R S r) =
      algebraMap (AdjoinRoot f) C (of f r)
    rw [IsLocalization.lift_eq, IsScalarTower.algebraMap_apply R (AdjoinRoot f) C, algebraMap_eq]
  change eval₂ ((baseLocalizationAlgHom M S f C).toRingHom.comp (algebraMap R S))
    (algebraMap (AdjoinRoot f) C (root f)) f = 0
  rw [hcomp, ← hom_eval₂, eval₂_root, map_zero]

section OverR

variable (C : Type*) [CommRing C] [Algebra R C] [Algebra (AdjoinRoot f) C]
  [IsScalarTower R (AdjoinRoot f) C]
  [IsLocalization (Algebra.algebraMapSubmonoid (AdjoinRoot f) M) C]

/-- For a localization `S` of `R` at `M` and any localization `C` of `AdjoinRoot f` at the image
submonoid `Algebra.algebraMapSubmonoid (AdjoinRoot f) M`, `C` is canonically `R`-algebra isomorphic
to `AdjoinRoot (f.map (algebraMap R S))` without requiring a prior `Algebra S C` structure. -/
noncomputable def localizationAlgEquivR : C ≃ₐ[R] AdjoinRoot (f.map (algebraMap R S)) :=
  AlgEquiv.ofAlgHom
    { toRingHom := IsLocalization.lift (M := Algebra.algebraMapSubmonoid (AdjoinRoot f) M)
        (S := C) (isUnit_map_algebraMapSubmonoid M S f)
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R (AdjoinRoot f) C]
        change IsLocalization.lift (S := C) (isUnit_map_algebraMapSubmonoid M S f)
          (algebraMap (AdjoinRoot f) C (algebraMap R (AdjoinRoot f) r)) =
          algebraMap R (AdjoinRoot (f.map (algebraMap R S))) r
        rw [IsLocalization.lift_eq, algebraMap_eq, map_of, algebraMap_eq', RingHom.comp_apply] }
    (liftAlgHom (f.map (algebraMap R S)) (baseLocalizationAlgHom M S f C)
      (algebraMap (AdjoinRoot f) C (root f)) (eval₂_baseLocalizationAlgHom_root M S f C))
    (by
      refine algHom_ext' ?_ ?_
      · apply AlgHom.toRingHom_injective
        apply IsLocalization.ringHom_ext M
        ext r
        simp only [AlgHom.comp_toRingHom, RingHom.comp_assoc, toRingHom_ofAlgHom]
        change IsLocalization.lift (S := C) (isUnit_map_algebraMapSubmonoid M S f)
          (liftAlgHom (f.map (algebraMap R S)) (baseLocalizationAlgHom M S f C)
            (algebraMap (AdjoinRoot f) C (root f)) (eval₂_baseLocalizationAlgHom_root M S f C)
            (of (f.map (algebraMap R S)) (algebraMap R S r))) =
          of (f.map (algebraMap R S)) (algebraMap R S r)
        rw [liftAlgHom_of]
        change IsLocalization.lift (S := C) (isUnit_map_algebraMapSubmonoid M S f)
          (IsLocalization.lift (S := S)
            (isUnit_algebraMap_localization M f C) (algebraMap R S r)) = _
        rw [IsLocalization.lift_eq, IsScalarTower.algebraMap_apply R (AdjoinRoot f) C,
          IsLocalization.lift_eq, algebraMap_eq, map_of]
      · simp only [AlgHom.comp_apply, liftAlgHom_root, AlgHom.id_apply]
        change IsLocalization.lift (S := C) (isUnit_map_algebraMapSubmonoid M S f)
          (algebraMap (AdjoinRoot f) C (root f)) = root (f.map (algebraMap R S))
        rw [IsLocalization.lift_eq, map_root])
    (by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (AdjoinRoot f) M)
      refine ringHom_ext ?_ ?_
      · ext r
        simp only [AlgHom.comp_toRingHom, RingHom.comp_apply, AlgHom.id_toRingHom]
        change liftAlgHom (f.map (algebraMap R S)) (baseLocalizationAlgHom M S f C)
          (algebraMap (AdjoinRoot f) C (root f)) (eval₂_baseLocalizationAlgHom_root M S f C)
          (IsLocalization.lift (S := C) (isUnit_map_algebraMapSubmonoid M S f)
            (algebraMap (AdjoinRoot f) C (of f r))) = algebraMap (AdjoinRoot f) C (of f r)
        rw [IsLocalization.lift_eq, map_of, liftAlgHom_of]
        change IsLocalization.lift (S := S)
          (isUnit_algebraMap_localization M f C) (algebraMap R S r) = _
        rw [IsLocalization.lift_eq, IsScalarTower.algebraMap_apply R (AdjoinRoot f) C,
          algebraMap_eq]
      · simp only [AlgHom.comp_toRingHom, RingHom.comp_apply, AlgHom.id_toRingHom]
        change liftAlgHom (f.map (algebraMap R S)) (baseLocalizationAlgHom M S f C)
          (algebraMap (AdjoinRoot f) C (root f)) (eval₂_baseLocalizationAlgHom_root M S f C)
          (IsLocalization.lift (S := C) (isUnit_map_algebraMapSubmonoid M S f)
            (algebraMap (AdjoinRoot f) C (root f))) = algebraMap (AdjoinRoot f) C (root f)
        rw [IsLocalization.lift_eq, map_root, liftAlgHom_root])

/-- `localizationAlgEquivR M S f C` sends the localized image of `mk f g` to
`mk (f.map (algebraMap R S)) (g.map (algebraMap R S))`. -/
@[simp, grind =]
theorem localizationAlgEquivR_algebraMap_mk (g : R[X]) :
    localizationAlgEquivR M S f C (algebraMap (AdjoinRoot f) C (mk f g)) =
      mk (f.map (algebraMap R S)) (g.map (algebraMap R S)) := by
  change IsLocalization.lift (S := C) (isUnit_map_algebraMapSubmonoid M S f)
    (algebraMap (AdjoinRoot f) C (mk f g)) = _
  rw [IsLocalization.lift_eq, map_mk]

/-- `localizationAlgEquivR M S f C` sends the localized image of `root f` to the adjoined root of
`f.map (algebraMap R S)`. -/
@[simp, grind =]
theorem localizationAlgEquivR_algebraMap_root :
    localizationAlgEquivR M S f C (algebraMap (AdjoinRoot f) C (root f)) =
      root (f.map (algebraMap R S)) := by
  rw [← mk_X, localizationAlgEquivR_algebraMap_mk, Polynomial.map_X, mk_X]

/-- `localizationAlgEquivR M S f C` sends the localized image of `of f r` to
`of (f.map (algebraMap R S)) (algebraMap R S r)`. -/
@[simp, grind =]
theorem localizationAlgEquivR_algebraMap_of (r : R) :
    localizationAlgEquivR M S f C (algebraMap (AdjoinRoot f) C (of f r)) =
      of (f.map (algebraMap R S)) (algebraMap R S r) := by
  rw [← mk_C, localizationAlgEquivR_algebraMap_mk, Polynomial.map_C, mk_C]

/-- `(localizationAlgEquivR M S f C).symm` sends `root (f.map (algebraMap R S))` to the localized
image of `root f`. -/
@[simp, grind =]
theorem localizationAlgEquivR_symm_root :
    (localizationAlgEquivR M S f C).symm (root (f.map (algebraMap R S))) =
      algebraMap (AdjoinRoot f) C (root f) := by
  rw [AlgEquiv.symm_apply_eq, localizationAlgEquivR_algebraMap_root]

/-- `(localizationAlgEquivR M S f C).symm` sends
`mk (f.map (algebraMap R S)) (g.map (algebraMap R S))` to the localized image of `mk f g`. -/
@[simp, grind =]
theorem localizationAlgEquivR_symm_mk_map (g : R[X]) :
    (localizationAlgEquivR M S f C).symm (mk (f.map (algebraMap R S)) (g.map (algebraMap R S))) =
      algebraMap (AdjoinRoot f) C (mk f g) := by
  rw [AlgEquiv.symm_apply_eq, localizationAlgEquivR_algebraMap_mk]

section OverS

variable [Algebra S C] [IsScalarTower R S C]

/-- Upgrade of `AdjoinRoot.localizationAlgEquivR` to an `S`-algebra equivalence when `C` carries a
compatible `S`-algebra structure (`[Algebra S C] [IsScalarTower R S C]`). -/
noncomputable def localizationAlgEquiv : C ≃ₐ[S] AdjoinRoot (f.map (algebraMap R S)) :=
  AlgEquiv.ofCommutes (e := (localizationAlgEquivR M S f C).toRingEquiv) fun s ↦ by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M s
    have hu : IsUnit (algebraMap S (AdjoinRoot (f.map (algebraMap R S)))
        (algebraMap R S m.val)) :=
      (IsLocalization.map_units S m).map _
    apply hu.mul_left_injective
    change (localizationAlgEquivR M S f C) (algebraMap S C s) *
        algebraMap R (AdjoinRoot (f.map (algebraMap R S))) m.val =
      algebraMap S (AdjoinRoot (f.map (algebraMap R S))) s *
        algebraMap S (AdjoinRoot (f.map (algebraMap R S))) (algebraMap R S m.val)
    rw [← (localizationAlgEquivR M S f C).commutes m.val, ← map_mul,
      IsScalarTower.algebraMap_apply R S C m.val, ← map_mul, hrm,
      ← IsScalarTower.algebraMap_apply R S C r, (localizationAlgEquivR M S f C).commutes,
      ← map_mul, hrm, IsScalarTower.algebraMap_apply R S (AdjoinRoot (f.map (algebraMap R S)))]

/-- Underlying `RingEquiv` bridge between `AdjoinRoot.localizationAlgEquiv` and
`AdjoinRoot.localizationAlgEquivR`. -/
theorem localizationAlgEquiv_toRingEquiv :
    (localizationAlgEquiv M S f C).toRingEquiv = (localizationAlgEquivR M S f C).toRingEquiv :=
  (rfl)

/-- Restricting scalars of `AdjoinRoot.localizationAlgEquiv` from `S` to `R` recovers
`AdjoinRoot.localizationAlgEquivR`. -/
@[simp]
theorem localizationAlgEquiv_restrictScalars :
    (localizationAlgEquiv M S f C).restrictScalars R = localizationAlgEquivR M S f C := by
  ext; rfl

/-- `localizationAlgEquiv M S f C` sends the localized image of `mk f g` to
`mk (f.map (algebraMap R S)) (g.map (algebraMap R S))`. -/
@[simp, grind =]
theorem localizationAlgEquiv_algebraMap_mk (g : R[X]) :
    localizationAlgEquiv M S f C (algebraMap (AdjoinRoot f) C (mk f g)) =
      mk (f.map (algebraMap R S)) (g.map (algebraMap R S)) :=
  localizationAlgEquivR_algebraMap_mk M S f C g

/-- `localizationAlgEquiv M S f C` sends the localized image of `root f` to the adjoined root of
`f.map (algebraMap R S)`. -/
@[simp, grind =]
theorem localizationAlgEquiv_algebraMap_root :
    localizationAlgEquiv M S f C (algebraMap (AdjoinRoot f) C (root f)) =
      root (f.map (algebraMap R S)) :=
  localizationAlgEquivR_algebraMap_root M S f C

/-- `(localizationAlgEquiv M S f C).symm` sends `root (f.map (algebraMap R S))` to the localized
image of `root f`. -/
@[simp, grind =]
theorem localizationAlgEquiv_symm_root :
    (localizationAlgEquiv M S f C).symm (root (f.map (algebraMap R S))) =
      algebraMap (AdjoinRoot f) C (root f) :=
  localizationAlgEquivR_symm_root M S f C

/-- `(localizationAlgEquiv M S f C).symm` sends
`mk (f.map (algebraMap R S)) (g.map (algebraMap R S))` to the localized image of `mk f g`. -/
@[simp, grind =]
theorem localizationAlgEquiv_symm_mk_map (g : R[X]) :
    (localizationAlgEquiv M S f C).symm (mk (f.map (algebraMap R S)) (g.map (algebraMap R S))) =
      algebraMap (AdjoinRoot f) C (mk f g) :=
  localizationAlgEquivR_symm_mk_map M S f C g

/-- `(localizationAlgEquiv M S f C).symm` sends `of (f.map (algebraMap R S)) s` to
`algebraMap S C s`. -/
@[simp, grind =]
theorem localizationAlgEquiv_symm_of (s : S) :
    (localizationAlgEquiv M S f C).symm (of (f.map (algebraMap R S)) s) = algebraMap S C s := by
  rw [AlgEquiv.symm_apply_eq, ← algebraMap_eq]
  exact ((localizationAlgEquiv M S f C).commutes s).symm

end OverS

end OverR

/-- Equipped with the `(AdjoinRoot f)`-algebra structure induced by `AdjoinRoot.map`,
`AdjoinRoot (f.map (algebraMap R S))` is a localization of `AdjoinRoot f` at the image submonoid
`Algebra.algebraMapSubmonoid (AdjoinRoot f) M`. -/
theorem isLocalization_map :
    let _ := (map (algebraMap R S) f (f.map (algebraMap R S)) dvd_rfl).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (AdjoinRoot f) M)
      (AdjoinRoot (f.map (algebraMap R S))) := by
  let _ := (map (algebraMap R S) f (f.map (algebraMap R S)) dvd_rfl).toAlgebra
  let C := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot f) M)
  let e : C ≃ₐ[AdjoinRoot f] AdjoinRoot (f.map (algebraMap R S)) :=
    AlgEquiv.ofCommutes (e := (localizationAlgEquivR M S f C).toRingEquiv) fun x ↦ by
      obtain ⟨g, rfl⟩ := mk_surjective x
      change localizationAlgEquivR M S f C (algebraMap (AdjoinRoot f) C (mk f g)) =
        map (algebraMap R S) f (f.map (algebraMap R S)) dvd_rfl (mk f g)
      rw [localizationAlgEquivR_algebraMap_mk, map_mk]
  exact IsLocalization.isLocalization_of_algEquiv
    (Algebra.algebraMapSubmonoid (AdjoinRoot f) M) e

end Submonoid

section Away

variable (r : R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away r S] (f : R[X])
  (C : Type*) [CommRing C] [Algebra R C] [Algebra (AdjoinRoot f) C]
  [IsScalarTower R (AdjoinRoot f) C] [IsLocalization.Away (algebraMap R (AdjoinRoot f) r) C]

/-- Principal-localization specialization of `AdjoinRoot.localizationAlgEquivR`: if `S` is a
localization of `R` away from `r` and `C` is a localization of `AdjoinRoot f` away from
`algebraMap R (AdjoinRoot f) r`, then `C ≃ₐ[R] AdjoinRoot (f.map (algebraMap R S))`. -/
noncomputable abbrev localizationAwayAlgEquivR : C ≃ₐ[R] AdjoinRoot (f.map (algebraMap R S)) :=
  localizationAlgEquivR (Submonoid.powers r) S f C

include S in
/-- Explicit definition of `AdjoinRoot.localizationAwayAlgEquivR` as
`AdjoinRoot.localizationAlgEquivR` at `Submonoid.powers r`. -/
theorem localizationAwayAlgEquivR_def :
    localizationAwayAlgEquivR r S f C = localizationAlgEquivR (Submonoid.powers r) S f C := (rfl)

section AwayOverS

variable [Algebra S C] [IsScalarTower R S C]

/-- Principal-localization specialization of `AdjoinRoot.localizationAlgEquiv` over `S` when `C`
carries a compatible `S`-algebra structure (`[Algebra S C] [IsScalarTower R S C]`). -/
noncomputable abbrev localizationAwayAlgEquiv : C ≃ₐ[S] AdjoinRoot (f.map (algebraMap R S)) :=
  localizationAlgEquiv (Submonoid.powers r) S f C

/-- Explicit definition of `AdjoinRoot.localizationAwayAlgEquiv` as
`AdjoinRoot.localizationAlgEquiv` at `Submonoid.powers r`. -/
theorem localizationAwayAlgEquiv_def :
    localizationAwayAlgEquiv r S f C = localizationAlgEquiv (Submonoid.powers r) S f C := (rfl)

end AwayOverS

end Away

end Localization

/-! ### 3. Chinese Remainder, orthogonal idempotents, and Lagrange decompositions -/

section CRT

variable {R : Type*} [CommRing R]

/-- **Binary Chinese Remainder Theorem for `AdjoinRoot`**: for coprime polynomials `f, g : R[X]`
over any commutative ring `R`, `AdjoinRoot (f * g)` splits canonically as the `R`-algebra product
`AdjoinRoot f × AdjoinRoot g`. -/
noncomputable def mulCoprimeAlgEquiv {f g : R[X]} (h : IsCoprime f g) :
    AdjoinRoot (f * g) ≃ₐ[R] AdjoinRoot f × AdjoinRoot g :=
  AlgEquiv.ofCommutes
    (e := (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton f g).symm).trans <|
      Ideal.quotientMulEquivQuotientProd (Ideal.span {f}) (Ideal.span {g})
        ((Ideal.isCoprime_span_singleton_iff f g).mpr h))
    fun _ ↦ by ext <;> rfl

/-- `mulCoprimeAlgEquiv h` sends `mk (f * g) p` to `(mk f p, mk g p)`. -/
@[simp, grind =]
theorem mulCoprimeAlgEquiv_mk {f g : R[X]} (h : IsCoprime f g) (p : R[X]) :
    mulCoprimeAlgEquiv h (mk (f * g) p) = (mk f p, mk g p) := (rfl)

/-- `mulCoprimeAlgEquiv h` sends `root (f * g)` to `(root f, root g)`. -/
@[simp, grind =]
theorem mulCoprimeAlgEquiv_root {f g : R[X]} (h : IsCoprime f g) :
    mulCoprimeAlgEquiv h (root (f * g)) = (root f, root g) := (rfl)

/-- `mulCoprimeAlgEquiv h` sends `of (f * g) r` to `(of f r, of g r)`. -/
@[simp, grind =]
theorem mulCoprimeAlgEquiv_of {f g : R[X]} (h : IsCoprime f g) (r : R) :
    mulCoprimeAlgEquiv h (of (f * g) r) = (of f r, of g r) := (rfl)

/-- The first component of `mulCoprimeAlgEquiv h x` is the canonical divisibility projection
`algHomOfDvd R (f * g) f (dvd_mul_right f g) x`. -/
@[simp, grind =]
theorem fst_mulCoprimeAlgEquiv {f g : R[X]} (h : IsCoprime f g) (x : AdjoinRoot (f * g)) :
    (mulCoprimeAlgEquiv h x).1 = algHomOfDvd R (f * g) f (dvd_mul_right f g) x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [mulCoprimeAlgEquiv_mk, algHomOfDvd_mk]

/-- The second component of `mulCoprimeAlgEquiv h x` is the canonical divisibility projection
`algHomOfDvd R (f * g) g (dvd_mul_left g f) x`. -/
@[simp, grind =]
theorem snd_mulCoprimeAlgEquiv {f g : R[X]} (h : IsCoprime f g) (x : AdjoinRoot (f * g)) :
    (mulCoprimeAlgEquiv h x).2 = algHomOfDvd R (f * g) g (dvd_mul_left g f) x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [mulCoprimeAlgEquiv_mk, algHomOfDvd_mk]

/-- Projection characterization of `(mulCoprimeAlgEquiv h).symm (mk f p, mk g q)`. -/
theorem mulCoprimeAlgEquiv_symm_mk_eq_iff {f g : R[X]} (h : IsCoprime f g) (p q : R[X])
    (x : AdjoinRoot (f * g)) :
    (mulCoprimeAlgEquiv h).symm (mk f p, mk g q) = x ↔
      algHomOfDvd R (f * g) f (dvd_mul_right f g) x = mk f p ∧
        algHomOfDvd R (f * g) g (dvd_mul_left g f) x = mk g q := by
  rw [AlgEquiv.symm_apply_eq, Prod.ext_iff, fst_mulCoprimeAlgEquiv, snd_mulCoprimeAlgEquiv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

/-- Explicit Bézout formula for `(mulCoprimeAlgEquiv h).symm (mk f p, mk g q)` given polynomials
`u, v : R[X]` satisfying `u * f + v * g = 1`. -/
theorem mulCoprimeAlgEquiv_symm_mk_of_bezout {f g u v : R[X]} (h : IsCoprime f g)
    (huv : u * f + v * g = 1) (p q : R[X]) :
    (mulCoprimeAlgEquiv h).symm (mk f p, mk g q) = mk (f * g) (v * g * p + u * f * q) := by
  rw [AlgEquiv.symm_apply_eq, mulCoprimeAlgEquiv_mk, Prod.mk.injEq]
  refine ⟨mk_eq_mk.mpr ⟨u * (p - q), ?_⟩, mk_eq_mk.mpr ⟨v * (q - p), ?_⟩⟩
  · calc p - (v * g * p + u * f * q)
        = (1 - v * g) * p - u * f * q := by ring
      _ = (u * f) * p - u * f * q := by rw [← huv]; ring
      _ = f * (u * (p - q)) := by ring
  · calc q - (v * g * p + u * f * q)
        = (1 - u * f) * q - v * g * p := by ring
      _ = (v * g) * q - v * g * p := by rw [← huv]; ring
      _ = g * (v * (q - p)) := by ring

/-- For a finite set `s : Finset ι` and pairwise coprime polynomials `f : ι → R[X]` on `s`, the
principal ideal generated by `∏ i ∈ s, f i` equals the infimum `⨅ i : s, Ideal.span {f i.1}`. -/
theorem span_finsetProd_eq_iInf_of_pairwise_isCoprime {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (h : (s : Set ι).Pairwise (IsCoprime on f)) :
    Ideal.span {∏ i ∈ s, f i} = ⨅ i : s, Ideal.span {f i.val} := by
  rw [← Ideal.prod_span_singleton s f, Ideal.prod_eq_iInf_of_pairwise_isCoprime, iInf_subtype']
  exact fun _ hi _ hj hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (h hi hj hij)

/-- For pairwise coprime polynomials `f : ι → R[X]` over `[Fintype ι]`, the principal ideal
generated by `∏ i, f i` equals `⨅ i, Ideal.span {f i}`. -/
theorem span_prod_eq_iInf_of_pairwise_isCoprime {ι : Type*} [Fintype ι] (f : ι → R[X])
    (hf : Pairwise (IsCoprime on f)) :
    Ideal.span {∏ i, f i} = ⨅ i, Ideal.span {f i} := by
  rw [span_finsetProd_eq_iInf_of_pairwise_isCoprime Finset.univ f fun _ _ _ _ hij ↦ hf hij,
    iInf_subtype]
  simp

/-- **Finite-set Chinese Remainder Theorem for `AdjoinRoot`**: for a finite set `s : Finset ι` and
family `f : ι → R[X]` pairwise coprime on `s`, `AdjoinRoot (∏ i ∈ s, f i)` is canonically
`R`-algebra isomorphic to `((i : s) → AdjoinRoot (f i))`. -/
noncomputable def finsetProdCoprimeAlgEquiv {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (h : (s : Set ι).Pairwise (IsCoprime on f)) :
    AdjoinRoot (∏ i ∈ s, f i) ≃ₐ[R] ((i : s) → AdjoinRoot (f i)) :=
  AlgEquiv.ofCommutes
    (e := (Ideal.quotEquivOfEq (span_finsetProd_eq_iInf_of_pairwise_isCoprime s f h)).trans <|
      Ideal.quotientInfRingEquivPiQuotient (fun i : s ↦ Ideal.span {f i.val})
        fun i j hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
          h i.property j.property (Subtype.coe_ne_coe.mpr hij))
    fun _ ↦ rfl

/-- The `i`-th coordinate of `finsetProdCoprimeAlgEquiv s f h (mk (∏ j ∈ s, f j) p)` is
`mk (f i) p`. -/
@[simp, grind =]
theorem finsetProdCoprimeAlgEquiv_mk {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (h : (s : Set ι).Pairwise (IsCoprime on f)) (p : R[X]) (i : s) :
    finsetProdCoprimeAlgEquiv s f h (mk (∏ j ∈ s, f j) p) i = mk (f i) p := (rfl)

/-- The `i`-th coordinate of `finsetProdCoprimeAlgEquiv s f h (root (∏ j ∈ s, f j))` is
`root (f i)`. -/
@[simp, grind =]
theorem finsetProdCoprimeAlgEquiv_root {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (h : (s : Set ι).Pairwise (IsCoprime on f)) (i : s) :
    finsetProdCoprimeAlgEquiv s f h (root (∏ j ∈ s, f j)) i = root (f i) := (rfl)

/-- The `i`-th coordinate of `finsetProdCoprimeAlgEquiv s f h (of (∏ j ∈ s, f j) r)` is
`of (f i) r`. -/
@[simp, grind =]
theorem finsetProdCoprimeAlgEquiv_of {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (h : (s : Set ι).Pairwise (IsCoprime on f)) (r : R) (i : s) :
    finsetProdCoprimeAlgEquiv s f h (of (∏ j ∈ s, f j) r) i = of (f i) r := (rfl)

/-- **Finite-type Chinese Remainder Theorem for `AdjoinRoot`**: for `[Fintype ι]` and a pairwise
coprime family `f : ι → R[X]`, `AdjoinRoot (∏ i, f i)` is canonically `R`-algebra isomorphic to
`∀ i, AdjoinRoot (f i)`. -/
noncomputable def piCoprimeAlgEquiv {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) :
    AdjoinRoot (∏ i, f i) ≃ₐ[R] (∀ i, AdjoinRoot (f i)) :=
  AlgEquiv.ofCommutes
    (e := (Ideal.quotEquivOfEq (span_prod_eq_iInf_of_pairwise_isCoprime f h)).trans <|
      Ideal.quotientInfRingEquivPiQuotient (fun i ↦ Ideal.span {f i})
        fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (h hij))
    fun _ ↦ rfl

/-- The `i`-th coordinate of `piCoprimeAlgEquiv h (mk (∏ j, f j) p)` is `mk (f i) p`. -/
@[simp, grind =]
theorem piCoprimeAlgEquiv_mk {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) (p : R[X]) (i : ι) :
    piCoprimeAlgEquiv h (mk (∏ j, f j) p) i = mk (f i) p := (rfl)

/-- The `i`-th coordinate of `piCoprimeAlgEquiv h (root (∏ j, f j))` is `root (f i)`. -/
@[simp, grind =]
theorem piCoprimeAlgEquiv_root {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) (i : ι) :
    piCoprimeAlgEquiv h (root (∏ j, f j)) i = root (f i) := (rfl)

/-- The `i`-th coordinate of `piCoprimeAlgEquiv h (of (∏ j, f j) r)` is `of (f i) r`. -/
@[simp, grind =]
theorem piCoprimeAlgEquiv_of {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) (r : R) (i : ι) :
    piCoprimeAlgEquiv h (of (∏ j, f j) r) i = of (f i) r := (rfl)

/-- The `i`-th orthogonal CRT idempotent in `AdjoinRoot (∏ j, f j)` associated to a pairwise
coprime family `f : ι → R[X]`, projecting to `1` in `AdjoinRoot (f i)` and `0` in
`AdjoinRoot (f j)` for `j ≠ i`. -/
noncomputable def coprimeFactorIdempotent {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) (i : ι) : AdjoinRoot (∏ j, f j) := by
  classical
  exact (piCoprimeAlgEquiv h).symm (Pi.single i 1)

/-- Under `piCoprimeAlgEquiv h`, `coprimeFactorIdempotent h i` has `i`-th coordinate `1`. -/
@[simp, grind =]
theorem piCoprimeAlgEquiv_coprimeFactorIdempotent_self {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) (i : ι) :
    piCoprimeAlgEquiv h (coprimeFactorIdempotent h i) i = 1 := by
  classical
  change piCoprimeAlgEquiv h ((piCoprimeAlgEquiv h).symm (Pi.single i 1)) i = 1
  simp

/-- Under `piCoprimeAlgEquiv h`, `coprimeFactorIdempotent h i` has `j`-th coordinate `0` for
`j ≠ i`. -/
@[simp, grind =]
theorem piCoprimeAlgEquiv_coprimeFactorIdempotent_of_ne {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) {i j : ι} (hij : j ≠ i) :
    piCoprimeAlgEquiv h (coprimeFactorIdempotent h i) j = 0 := by
  classical
  change piCoprimeAlgEquiv h ((piCoprimeAlgEquiv h).symm (Pi.single i 1)) j = 0
  simp [hij]

/-- On the `i`-th factor `f i`, the canonical divisibility projection maps
`AdjoinRoot.coprimeFactorIdempotent h i` to `1`. -/
@[simp, grind =]
theorem algHomOfDvd_coprimeFactorIdempotent_self {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) (i : ι) :
    algHomOfDvd R (∏ j, f j) (f i) (Finset.dvd_prod_of_mem f (Finset.mem_univ i))
        (coprimeFactorIdempotent h i) = 1 := by
  have heq :
      algHomOfDvd R (∏ j, f j) (f i) (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) =
        (Pi.evalAlgHom R (fun j ↦ AdjoinRoot (f j)) i).comp (piCoprimeAlgEquiv h).toAlgHom := by
    ext; simp
  rw [heq, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Pi.evalAlgHom_apply,
    piCoprimeAlgEquiv_coprimeFactorIdempotent_self]

/-- On any factor `f j` with `j ≠ i`, the canonical divisibility projection maps
`AdjoinRoot.coprimeFactorIdempotent h i` to `0`. -/
theorem algHomOfDvd_coprimeFactorIdempotent_of_ne {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) {i j : ι} (hij : j ≠ i) :
    algHomOfDvd R (∏ k, f k) (f j) (Finset.dvd_prod_of_mem f (Finset.mem_univ j))
        (coprimeFactorIdempotent h i) = 0 := by
  have heq :
      algHomOfDvd R (∏ k, f k) (f j) (Finset.dvd_prod_of_mem f (Finset.mem_univ j)) =
        (Pi.evalAlgHom R (fun k ↦ AdjoinRoot (f k)) j).comp (piCoprimeAlgEquiv h).toAlgHom := by
    ext; simp
  rw [heq, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Pi.evalAlgHom_apply,
    piCoprimeAlgEquiv_coprimeFactorIdempotent_of_ne h hij]

/-- Each CRT factor element `AdjoinRoot.coprimeFactorIdempotent h i` is idempotent. -/
theorem isIdempotentElem_coprimeFactorIdempotent {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) (i : ι) :
    IsIdempotentElem (coprimeFactorIdempotent h i) := by
  apply (piCoprimeAlgEquiv h).injective
  ext j
  rw [map_mul, Pi.mul_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

/-- Distinct CRT factor idempotents `coprimeFactorIdempotent h i` and
`coprimeFactorIdempotent h j` (`i ≠ j`) are mutually orthogonal. -/
theorem coprimeFactorIdempotent_mul_of_ne {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) {i j : ι} (hij : i ≠ j) :
    coprimeFactorIdempotent h i * coprimeFactorIdempotent h j = 0 := by
  apply (piCoprimeAlgEquiv h).injective
  ext k
  rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply]
  by_cases hki : k = i
  · subst hki
    rw [piCoprimeAlgEquiv_coprimeFactorIdempotent_self,
      piCoprimeAlgEquiv_coprimeFactorIdempotent_of_ne h hij, mul_zero]
  · rw [piCoprimeAlgEquiv_coprimeFactorIdempotent_of_ne h hki, zero_mul]

/-- The CRT factor idempotents form a complete partition of unity in `AdjoinRoot (∏ i, f i)`. -/
@[simp, grind =]
theorem sum_coprimeFactorIdempotent_eq_one {ι : Type*} [Fintype ι] {f : ι → R[X]}
    (h : Pairwise (IsCoprime on f)) :
    ∑ i, coprimeFactorIdempotent h i = 1 := by
  apply (piCoprimeAlgEquiv h).injective
  ext j
  rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single j]
  · exact piCoprimeAlgEquiv_coprimeFactorIdempotent_self h j
  · intro i _ hij
    exact piCoprimeAlgEquiv_coprimeFactorIdempotent_of_ne h hij.symm
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The canonical `R`-algebra isomorphism `AdjoinRoot (X - C a) ≃ₐ[R] R` given by evaluation at
`a : R`. -/
noncomputable def quotXSubCAlgEquiv (a : R) : AdjoinRoot (X - C a) ≃ₐ[R] R :=
  Polynomial.quotientSpanXSubCAlgEquiv a

/-- `quotXSubCAlgEquiv a` sends `mk (X - C a) p` to `p.eval a`. -/
@[simp, grind =]
theorem quotXSubCAlgEquiv_mk (a : R) (p : R[X]) :
    quotXSubCAlgEquiv a (mk (X - C a) p) = p.eval a :=
  Polynomial.quotientSpanXSubCAlgEquiv_mk a p

/-- `quotXSubCAlgEquiv a` sends the adjoined root `root (X - C a)` to `a`. -/
@[simp, grind =]
theorem quotXSubCAlgEquiv_root (a : R) :
    quotXSubCAlgEquiv a (root (X - C a)) = a := by
  rw [← mk_X, quotXSubCAlgEquiv_mk, eval_X]

/-- `(quotXSubCAlgEquiv a).symm` sends `r` to the scalar image `of (X - C a) r`. -/
@[simp, grind =]
theorem quotXSubCAlgEquiv_symm_apply (a r : R) :
    (quotXSubCAlgEquiv a).symm r = of (X - C a) r :=
  Polynomial.quotientSpanXSubCAlgEquiv_symm_apply a r

/-- **Lagrange split decomposition**: for a finite family `r : ι → R` with pairwise unit
differences `IsUnit (r i - r j)` (`i ≠ j`), `AdjoinRoot (∏ i, (X - C (r i)))` is canonically
`R`-algebra isomorphic to the product `ι → R` via simultaneous polynomial evaluation at `r`. -/
noncomputable def prodXSubCAlgEquiv {ι : Type*} [Fintype ι] {r : ι → R}
    (hr : Pairwise fun i j ↦ IsUnit (r i - r j)) :
    AdjoinRoot (∏ i, (X - C (r i))) ≃ₐ[R] (ι → R) :=
  (piCoprimeAlgEquiv fun _ _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hr hij)).trans
    (AlgEquiv.piCongrRight fun i ↦ quotXSubCAlgEquiv (r i))

/-- `prodXSubCAlgEquiv hr` evaluates the class of `p` simultaneously at `(r i)_{i : ι}`. -/
@[simp, grind =]
theorem prodXSubCAlgEquiv_mk {ι : Type*} [Fintype ι] {r : ι → R}
    (hr : Pairwise fun i j ↦ IsUnit (r i - r j)) (p : R[X]) :
    prodXSubCAlgEquiv hr (mk (∏ i, (X - C (r i))) p) = fun i ↦ p.eval (r i) := by
  ext i
  exact quotXSubCAlgEquiv_mk (r i) p

/-- `prodXSubCAlgEquiv hr` maps the adjoined root `root (∏ i, (X - C (r i)))` to the evaluation
tuple `r`. -/
@[simp, grind =]
theorem prodXSubCAlgEquiv_root {ι : Type*} [Fintype ι] {r : ι → R}
    (hr : Pairwise fun i j ↦ IsUnit (r i - r j)) :
    prodXSubCAlgEquiv hr (root (∏ i, (X - C (r i)))) = r := by
  rw [← mk_X, prodXSubCAlgEquiv_mk]
  ext i
  exact eval_X

end CRT

/-! ### 4. Domain-authentic witnesses over `ℤ` -/

section Witnesses

/-- Over `ℤ`, the linear factors `X` and `X - 1` are coprime since `1 * X + (-1) * (X - 1) = 1`. -/
theorem isCoprime_X_X_sub_one_int : IsCoprime (X : ℤ[X]) (X - 1) := ⟨1, -1, by ring⟩

/-- Positive CRT witness over `ℤ`: `AdjoinRoot (X * (X - 1) : ℤ[X])` is canonically `ℤ`-algebra
isomorphic to `ℤ × ℤ` via evaluation at `0` and `1`. -/
noncomputable def adjoinRootXXSubOneIntEquiv :
    AdjoinRoot (X * (X - 1) : ℤ[X]) ≃ₐ[ℤ] ℤ × ℤ :=
  (mulCoprimeAlgEquiv isCoprime_X_X_sub_one_int).trans
    (AlgEquiv.prodCongr
      ((algEquivOfEq ℤ (X : ℤ[X]) (X - C 0) (by simp)).trans (quotXSubCAlgEquiv 0))
      ((algEquivOfEq ℤ (X - 1 : ℤ[X]) (X - C 1) (by simp)).trans (quotXSubCAlgEquiv 1)))

/-- `adjoinRootXXSubOneIntEquiv` sends the class of `p : ℤ[X]` to `(p.eval 0, p.eval 1)`. -/
@[simp, grind =]
theorem adjoinRootXXSubOneIntEquiv_mk (p : ℤ[X]) :
    adjoinRootXXSubOneIntEquiv (mk (X * (X - 1) : ℤ[X]) p) = (p.eval 0, p.eval 1) := by
  ext
  · change quotXSubCAlgEquiv 0
      (algEquivOfEq ℤ (X : ℤ[X]) (X - C 0) (by simp) (mk (X : ℤ[X]) p)) = p.eval 0
    rw [algEquivOfEq_mk, quotXSubCAlgEquiv_mk]
  · change quotXSubCAlgEquiv 1
      (algEquivOfEq ℤ (X - 1 : ℤ[X]) (X - C 1) (by simp) (mk (X - 1 : ℤ[X]) p)) = p.eval 1
    rw [algEquivOfEq_mk, quotXSubCAlgEquiv_mk]

/-- `adjoinRootXXSubOneIntEquiv` sends the adjoined root `root (X * (X - 1))` to `(0, 1)`. -/
@[simp, grind =]
theorem adjoinRootXXSubOneIntEquiv_root :
    adjoinRootXXSubOneIntEquiv (root (X * (X - 1) : ℤ[X])) = (0, 1) := by
  rw [← mk_X, adjoinRootXXSubOneIntEquiv_mk, eval_X, eval_X]

/-- Positive idempotent witness over `ℤ`: `AdjoinRoot (X * (X - 1) : ℤ[X])` contains a nontrivial
idempotent element (`e ≠ 0` and `e ≠ 1`). -/
theorem exists_nontrivial_idempotent_X_mul_X_sub_one_int :
    ∃ e : AdjoinRoot (X * (X - 1) : ℤ[X]), IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  let e := adjoinRootXXSubOneIntEquiv.symm (1, 0)
  refine ⟨e, adjoinRootXXSubOneIntEquiv.injective (by simp [e]), fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have h := congrArg (Prod.fst ∘ adjoinRootXXSubOneIntEquiv) h0
    simp [e] at h
  · have h := congrArg (Prod.snd ∘ adjoinRootXXSubOneIntEquiv) h1
    simp [e] at h

/-- Sharpness witness over `ℤ`: `X` and `X - 2` are not coprime in `ℤ[X]`, since their difference
`2` is not a unit in `ℤ` (evaluating any Bézout relation at `0` yields `-2 * v(0) = 1`). -/
theorem not_isCoprime_X_X_sub_two_int : ¬ IsCoprime (X : ℤ[X]) (X - 2) := by
  rintro ⟨u, v, huv⟩
  have h := congrArg (Polynomial.eval 0) huv
  simp only [eval_add, eval_mul, eval_X, mul_zero, zero_add, eval_sub, zero_sub, eval_ofNat,
    eval_one] at h
  omega

/-- Sharpness witness over `ℤ`: every idempotent in `AdjoinRoot (X * (X - 2) : ℤ[X])` is trivial
(`0` or `1`), because `(a + b x)^2 = a^2 + (2 a b + 2 b^2) x` forces `b (2 (a + b) - 1) = 0` in
`ℤ`, hence `b = 0`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem_X_mul_X_sub_two_int
    (e : AdjoinRoot (X * (X - 2) : ℤ[X])) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  let g : ℤ[X] := X * (X - 2)
  have hg_monic : g.Monic := (monic_X).mul (monic_X_sub_C 2)
  have hg_deg : g.natDegree = 2 := by
    change (X * (X - C (2 : ℤ))).natDegree = 2
    rw [(monic_X).natDegree_mul (monic_X_sub_C 2), natDegree_X, natDegree_X_sub_C]
  obtain ⟨r, hr_deg_g, rfl⟩ := exists_degree_lt_mk_eq hg_monic e
  have hr_deg : r.degree < (2 : WithBot ℕ) := by
    rwa [degree_eq_natDegree hg_monic.ne_zero, hg_deg] at hr_deg_g
  have hr_le : r.degree ≤ 1 := by
    rcases hr : r.degree with _ | d
    · exact bot_le
    · rw [hr] at hr_deg
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hr_deg))
  let a : ℤ := r.coeff 0
  let b : ℤ := r.coeff 1
  have hr_eq : r = C a + C b * X := by
    simpa [a, b, add_comm] using eq_X_add_C_of_degree_le_one hr_le
  have hsq : mk g (C (a * a) + C (2 * a * b + 2 * b * b) * X) = mk g (C a + C b * X) := by
    have h1 : mk g (C (a * a) + C (2 * a * b + 2 * b * b) * X) =
        mk g ((C a + C b * X) * (C a + C b * X)) := by
      refine mk_eq_mk.mpr ⟨-C (b * b), ?_⟩
      simp only [g, map_add, map_mul, map_ofNat]
      ring
    exact h1.trans (by rw [map_mul, ← hr_eq]; exact he)
  have hd1 : (C (a * a) + C (2 * a * b + 2 * b * b) * X).degree < g.degree := by
    rw [degree_eq_natDegree hg_monic.ne_zero, hg_deg]
    exact (degree_add_le _ _).trans_lt
      (max_lt (degree_C_le.trans_lt (by decide)) ((degree_C_mul_X_le _).trans_lt (by decide)))
  have hpoly_eq := (mk_eq_mk_iff_of_degree_lt hg_monic hd1 (hr_eq ▸ hr_deg_g)).mp hsq
  have ha_eq : a * a = a := by
    simpa only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero] using
      congrArg (fun p ↦ p.coeff 0) hpoly_eq
  have hb_eq : 2 * a * b + 2 * b * b = b := by
    simpa only [coeff_add, coeff_C_of_ne_zero one_ne_zero, zero_add, coeff_C_mul, coeff_X_one,
      mul_one] using congrArg (fun p ↦ p.coeff 1) hpoly_eq
  have hb0 : b = 0 := by
    have hmul : b * (2 * (a + b) - 1) = 0 := by linear_combination hb_eq
    rcases mul_eq_zero.mp hmul with hb | hodd
    · exact hb
    · omega
  have ha01 : a = 0 ∨ a = 1 := by
    have hmul : a * (a - 1) = 0 := by linear_combination ha_eq
    rcases mul_eq_zero.mp hmul with ha | ha1
    · exact Or.inl ha
    · exact Or.inr (by omega)
  rcases ha01 with ha | ha
  · exact Or.inl (by rw [hr_eq, ha, hb0]; simp)
  · exact Or.inr (by rw [hr_eq, ha, hb0]; simp)

/-- Sharpness witness over `ℤ`: `AdjoinRoot (X * (X - 2) : ℤ[X])` is not isomorphic as a ring to
`ℤ × ℤ`, showing that coprimality `IsCoprime f g` cannot be weakened to distinct roots over the
fraction field `ℚ` in `AdjoinRoot.mulCoprimeAlgEquiv`. -/
theorem isEmpty_ringEquiv_X_mul_X_sub_two_int_prod :
    IsEmpty (AdjoinRoot (X * (X - 2) : ℤ[X]) ≃+* ℤ × ℤ) := by
  refine ⟨fun φ ↦ ?_⟩
  let e := φ.symm (1, 0)
  have he : IsIdempotentElem e := φ.injective (by simp [e])
  rcases eq_zero_or_eq_one_of_isIdempotentElem_X_mul_X_sub_two_int e he with h0 | h1
  · have h := congrArg (Prod.fst ∘ φ) h0
    simp [e] at h
  · have h := congrArg (Prod.snd ∘ φ) h1
    simp [e] at h

end Witnesses

end AdjoinRoot
