module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

/-!
# Product Inclusions, Automorphism Representation, and Central Inversion on Abelian Varieties

Built on top of `TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace` (which provides the
canonical identity-point tangent differential `tangentSpaceMap`, product splitting
`tangentSpaceProdEquiv`, additivity `tangentSpaceMap_mul`, and endomorphism ring map
`End.tangentSpaceRingHom`), this module develops:

* Binary product factor inclusions `prod.inl` and `prod.inr` together with the group multiplication
  homomorphism `mulHom : prod B B ⟶ B` and their tangent differentials.
* The automorphism tangent representation `autTangentRepresentation : Representation K (Aut A)
  A.TangentSpace`.
* The central inversion automorphism `negOneAut A : Aut A`, its action by `-id` on
  `A.TangentSpace`, membership in the kernel of the degree-two symmetric-power representation, and
  nontriviality of order `2` in characteristic different from `2` whenever
  `1 ≤ Module.finrank K A.TangentSpace` (in particular on the abelian variety of any elliptic
  Weierstrass curve over `K`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.zeroSection_comp_toSchemeHom` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.zariskiCotangentSpace_smul_eq`: preservation of the
  zero section on underlying schemes and compatibility of ground-field scalar multiplication on the
  Zariski cotangent space with `zeroResidueFieldRingEquiv`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.prod.inl`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.prod.inr`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.tangentSpaceMap_lift`: binary product factor inclusions
  and decomposition of the differential of `prod.lift`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mulHom` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.tangentSpaceMap_mulHom`: the group multiplication
  homomorphism and its tangent differential.
* `TauCeti.AlgebraicGeometry.AbelianVariety.autTangentRepresentation`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut_mem_ker_symmetricAlgebraHomogeneous_two`:
  the automorphism representation on `A.TangentSpace` and central inversion in the kernel of the
  degree-two symmetric power.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_neg_one_ne_id`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut_ne_one`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_toAbelianVariety`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut_toAbelianVariety_ne_one`: nontriviality of
  central inversion in positive dimension away from characteristic `2`, instantiated on elliptic
  curves.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Zero-section compatibility and tangent-space helpers -/

section Helpers

variable {A B : AbelianVariety K}

/-- A homomorphism of abelian varieties preserves the zero section on underlying schemes. -/
@[reassoc]
theorem Hom.zeroSection_comp_toSchemeHom (f : A ⟶ B) :
    A.zeroSection ≫ Hom.toSchemeHom f = B.zeroSection :=
  congrArg Over.Hom.left (Hom.one_hom f)

private lemma descResidueField_zeroSection_algebraMap (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (s : Spec (.of K) ⟶ X) (hs : s ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) (k : K) :
    X.descResidueField (Scheme.stalkClosedPointTo s)
        (algebraMap K (X.residueField (s (IsLocalRing.closedPoint K))) k) = k := by
  have hspec :
      Spec.map (CommRingCat.ofHom
          (algebraMap K (X.residueField (s (IsLocalRing.closedPoint K)))) ≫
        X.descResidueField (Scheme.stalkClosedPointTo s)) =
      Spec.map (𝟙 (CommRingCat.of K)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over,
      reassoc_of% (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X s),
      hs, Spec.map_id]
  exact congr($(Spec.map_injective hspec) k)

private lemma residue_algebraMap_stalk_zeroPoint (A : AbelianVariety K) (k : K) :
    IsLocalRing.residue _ (algebraMap K (A.toScheme.presheaf.stalk A.zeroPoint) k) =
      A.zeroResidueFieldRingEquiv.symm k := by
  apply A.zeroResidueFieldRingEquiv.injective
  rw [RingEquiv.apply_symm_apply, zeroResidueFieldRingEquiv_apply]
  have key : ∀ (x : A.toScheme) (hx : x = A.zeroSection (IsLocalRing.closedPoint K)),
      A.toScheme.descResidueField (Scheme.stalkClosedPointTo A.zeroSection)
        (hx ▸ IsLocalRing.residue _ (algebraMap K (A.toScheme.presheaf.stalk x) k)) = k := by
    rintro _ rfl
    exact descResidueField_zeroSection_algebraMap A.toScheme A.zeroSection
      A.zeroSection_comp_toOver_hom k
  exact key A.zeroPoint A.zeroPoint_def

/-- Ground-field scalar multiplication on the Zariski cotangent space at the identity agrees with
the residue-field action transported along `zeroResidueFieldRingEquiv.symm`. -/
theorem zariskiCotangentSpace_smul_eq (A : AbelianVariety K) (k : K)
    (ω : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    k • ω = A.zeroResidueFieldRingEquiv.symm k • ω := by
  rw [← residue_algebraMap_stalk_zeroPoint, ← IsLocalRing.ResidueField.algebraMap_eq,
    IsScalarTower.algebraMap_smul,
    IsScalarTower.algebraMap_smul (↑(A.toScheme.presheaf.stalk A.zeroPoint)) k ω]

/-- Two tangent vectors at the identity of an abelian variety are equal if their `K`-valued
pairings with every Zariski cotangent vector agree. -/
theorem tangentSpace_ext {v₁ v₂ : A.TangentSpace}
    (h : ∀ ω, A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v₁ ω) =
      A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v₂ ω)) :
    v₁ = v₂ := by
  apply A.tangentSpaceLinearEquiv.injective
  ext ω
  exact A.zeroResidueFieldRingEquiv.injective (by simpa only [tangentSpaceEval_apply] using h ω)

end Helpers

/-! ### Binary product inclusions -/

namespace prod

/-- The first factor inclusion `(𝟙 A, 1) : A ⟶ prod A B` into a product of abelian varieties. -/
def inl (A B : AbelianVariety K) : A ⟶ prod A B :=
  lift (𝟙 A) 1

/-- Unfolded formula for `prod.inl` as `prod.lift (𝟙 A) 1`. -/
theorem inl_def (A B : AbelianVariety K) :
    inl A B = lift (𝟙 A) 1 := by
  rfl

/-- The second factor inclusion `(1, 𝟙 B) : B ⟶ prod A B` into a product of abelian varieties. -/
def inr (A B : AbelianVariety K) : B ⟶ prod A B :=
  lift 1 (𝟙 B)

/-- Unfolded formula for `prod.inr` as `prod.lift 1 (𝟙 B)`. -/
theorem inr_def (A B : AbelianVariety K) :
    inr A B = lift 1 (𝟙 B) := by
  rfl

/-- Composing the first factor inclusion with the first projection gives the identity. -/
@[simp]
theorem inl_fst (A B : AbelianVariety K) :
    inl A B ≫ fst A B = 𝟙 A :=
  lift_fst (𝟙 A) 1

/-- Composing the first factor inclusion with the second projection gives the zero homomorphism. -/
@[simp]
theorem inl_snd (A B : AbelianVariety K) :
    inl A B ≫ snd A B = 1 :=
  lift_snd (𝟙 A) 1

/-- Composing the second factor inclusion with the first projection gives the zero homomorphism. -/
@[simp]
theorem inr_fst (A B : AbelianVariety K) :
    inr A B ≫ fst A B = 1 :=
  lift_fst 1 (𝟙 B)

/-- Composing the second factor inclusion with the second projection gives the identity. -/
@[simp]
theorem inr_snd (A B : AbelianVariety K) :
    inr A B ≫ snd A B = 𝟙 B :=
  lift_snd 1 (𝟙 B)

end prod

section ProductAndMultiplication

variable {A B C : AbelianVariety K}

/-- The tangent differential of a product pairing `prod.lift f g` decomposes along the factor
inclusions `prod.inl` and `prod.inr`. -/
theorem tangentSpaceMap_lift (f : C ⟶ A) (g : C ⟶ B) (w : C.TangentSpace) :
    tangentSpaceMap (prod.lift f g) w =
      tangentSpaceMap (prod.inl A B) (tangentSpaceMap f w) +
        tangentSpaceMap (prod.inr A B) (tangentSpaceMap g w) := by
  conv_lhs =>
    rw [← (tangentSpaceProdEquiv A B).symm_apply_apply (tangentSpaceMap (prod.lift f g) w)]
  simp [prod.inl_def, prod.inr_def]

/-- The group multiplication morphism `prod B B ⟶ B` of an abelian variety `B`, packaged as a
homomorphism of abelian varieties. -/
def mulHom (B : AbelianVariety K) : prod B B ⟶ B :=
  prod.fst B B * prod.snd B B

/-- Unfolded formula for `mulHom` as the pointwise product of the two projections. -/
theorem mulHom_def (B : AbelianVariety K) :
    mulHom B = prod.fst B B * prod.snd B B := by
  rfl

/-- The morphism over `Spec K` underlying `mulHom B` is the group-object multiplication `μ[B]`. -/
@[simp]
theorem toOverHom_mulHom (B : AbelianVariety K) :
    Hom.toOverHom (mulHom B) = eqToHom (prod_toOver B B) ≫ μ[B.toOver] := by
  rw [mulHom_def, Hom.toOverHom_mul, prod.toOverHom_fst, prod.toOverHom_snd,
    CategoryTheory.Hom.mul_def, ← CartesianMonoidalCategory.comp_lift_assoc,
    CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]

/-- Restricting group multiplication to the first factor inclusion gives the identity. -/
@[simp]
theorem inl_mulHom (B : AbelianVariety K) :
    prod.inl B B ≫ mulHom B = 𝟙 B := by
  simp [mulHom_def]

/-- Restricting group multiplication to the second factor inclusion gives the identity. -/
@[simp]
theorem inr_mulHom (B : AbelianVariety K) :
    prod.inr B B ≫ mulHom B = 𝟙 B := by
  simp [mulHom_def]

/-- Composing a product pairing `prod.lift f g` with `mulHom B` computes `f * g`. -/
@[simp]
theorem lift_mulHom (f g : A ⟶ B) :
    prod.lift f g ≫ mulHom B = f * g := by
  simp [mulHom_def]

/-- The tangent differential of the group multiplication `mulHom B : prod B B ⟶ B` adds the two
projection differentials. -/
theorem tangentSpaceMap_mulHom (w : (prod B B).TangentSpace) :
    tangentSpaceMap (mulHom B) w =
      tangentSpaceMap (prod.fst B B) w + tangentSpaceMap (prod.snd B B) w := by
  simp [mulHom_def]

/-- The tangent differential takes `n`-th natural powers for the pointwise group law to `n`-fold
scalar multiples. -/
@[simp]
theorem tangentSpaceMap_npow (f : A ⟶ B) (n : ℕ) :
    tangentSpaceMap (f ^ n) = n • tangentSpaceMap f := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, tangentSpaceMap_mul, ih, succ_nsmul]

/-- Central inversion `mulBy A (-1)` acts on `A.TangentSpace` as `-LinearMap.id`. -/
-- Deliberately not `@[simp]`: `mulBy_neg` and `mulBy_one` already rewrite `mulBy A (-1)` to
-- `(𝟙 A)⁻¹`, which `tangentSpaceMap_inv` and `tangentSpaceMap_id` simplify to `-LinearMap.id`.
theorem tangentSpaceMap_mulBy_neg_one (A : AbelianVariety K) :
    tangentSpaceMap (mulBy A (-1)) = -LinearMap.id := by
  simp

end ProductAndMultiplication

/-! ### Automorphism tangent representation and central inversion -/

/-- The group representation of `Aut A` on `A.TangentSpace` assigning to each automorphism `g` its
tangent differential `tangentSpaceMap g.asIso.hom`. -/
def autTangentRepresentation (A : AbelianVariety K) :
    Representation K (Aut A) A.TangentSpace where
  toFun g := tangentSpaceMap g.asIso.hom
  map_one' := by
    change tangentSpaceMap (𝟙 A) = LinearMap.id
    exact tangentSpaceMap_id A
  map_mul' g h := by
    change tangentSpaceMap (h.asIso.hom ≫ g.asIso.hom) =
      (tangentSpaceMap g.asIso.hom).comp (tangentSpaceMap h.asIso.hom)
    exact tangentSpaceMap_comp h.asIso.hom g.asIso.hom

/-- Evaluating `autTangentRepresentation A` on `g` returns `tangentSpaceMap g.asIso.hom`. -/
@[simp]
theorem autTangentRepresentation_apply (A : AbelianVariety K) (g : Aut A) :
    autTangentRepresentation A g = tangentSpaceMap g.asIso.hom := by
  rfl

/-- The central inversion automorphism `[-1]_A : Aut A` of an abelian variety `A`. -/
def negOneAut (A : AbelianVariety K) : Aut A :=
  Aut.of
    { hom := mulBy A (-1)
      inv := mulBy A (-1)
      hom_inv_id := by simp
      inv_hom_id := by simp }

/-- Unfolded formula for `negOneAut A`. -/
theorem negOneAut_def (A : AbelianVariety K) :
    negOneAut A = Aut.of
      { hom := mulBy A (-1)
        inv := mulBy A (-1)
        hom_inv_id := by simp
        inv_hom_id := by simp } := by
  rfl

/-- The forward homomorphism of `negOneAut A` is `mulBy A (-1)`. -/
@[simp]
theorem negOneAut_asIso_hom (A : AbelianVariety K) :
    (negOneAut A).asIso.hom = mulBy A (-1) := by
  rfl

/-- The inverse homomorphism of `negOneAut A` is `mulBy A (-1)`. -/
@[simp]
theorem negOneAut_asIso_inv (A : AbelianVariety K) :
    (negOneAut A).asIso.inv = mulBy A (-1) := by
  rfl

/-- Central inversion `negOneAut A` is an involution in `Aut A`. -/
@[simp]
theorem negOneAut_mul_self (A : AbelianVariety K) :
    negOneAut A * negOneAut A = 1 := by
  ext
  simp

/-- Central inversion `negOneAut A` acts on `A.TangentSpace` as `-LinearMap.id`. -/
-- Deliberately not `@[simp]`: `autTangentRepresentation_apply` and `negOneAut_asIso_hom` already
-- simplify the left-hand side to `-LinearMap.id`.
theorem autTangentRepresentation_negOneAut (A : AbelianVariety K) :
    autTangentRepresentation A (negOneAut A) = -LinearMap.id := by
  simp

/-- Central inversion `negOneAut A` lies in the kernel of the degree-two symmetric-power
representation `((autTangentRepresentation A).symmetricAlgebraHomogeneous 2)` over any field `K`. -/
theorem negOneAut_mem_ker_symmetricAlgebraHomogeneous_two (A : AbelianVariety K) :
    negOneAut A ∈ ((autTangentRepresentation A).symmetricAlgebraHomogeneous 2).ker := by
  rw [MonoidHom.mem_ker]
  ext p
  rw [Representation.coe_symmetricAlgebraHomogeneous_apply, Representation.symmetricAlgebra_apply,
    autTangentRepresentation_negOneAut, Module.End.one_eq_id, LinearMap.id_apply]
  have hpow := AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    (AlgHom.id K (SymmetricAlgebra K A.TangentSpace))
    (SymmetricAlgebra.map K (-LinearMap.id : A.TangentSpace →ₗ[K] A.TangentSpace))
    (-1 : SymmetricAlgebra K A.TangentSpace)
    (fun m ↦ by simp) p.property
  simpa using hpow

/-! ### Nontriviality of central inversion in positive dimension -/

section NontrivialInversion

/-- In characteristic different from `2`, central inversion `mulBy A (-1)` is distinct from the
identity endomorphism whenever `1 ≤ Module.finrank K A.TangentSpace`. -/
theorem mulBy_neg_one_ne_id {A : AbelianVariety K} [NeZero (2 : K)]
    (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    mulBy A (-1) ≠ 𝟙 A := by
  intro heq
  have : Nontrivial A.TangentSpace := Module.finrank_pos_iff.mp hA
  obtain ⟨v, hv⟩ := exists_ne (0 : A.TangentSpace)
  have hv_eq : -v = v := by
    simpa only [tangentSpaceMap_mulBy_neg_one, tangentSpaceMap_id, LinearMap.neg_apply,
      LinearMap.id_apply] using LinearMap.congr_fun (congrArg tangentSpaceMap heq) v
  have htwo : (2 : K) • v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr hv_eq
  exact (smul_eq_zero.mp htwo).elim (NeZero.ne (2 : K)) hv

/-- In characteristic different from `2`, the central inversion automorphism `negOneAut A` is
distinct from `1 : Aut A` whenever `1 ≤ Module.finrank K A.TangentSpace`. -/
theorem negOneAut_ne_one {A : AbelianVariety K} [NeZero (2 : K)]
    (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    negOneAut A ≠ 1 := by
  intro heq
  exact mulBy_neg_one_ne_id hA (congrArg (fun g : Aut A ↦ g.asIso.hom) heq)

/-- In characteristic different from `2`, the central inversion automorphism `negOneAut A` has exact
order `2` in `Aut A` whenever `1 ≤ Module.finrank K A.TangentSpace`. -/
theorem orderOf_negOneAut {A : AbelianVariety K} [NeZero (2 : K)]
    (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    orderOf (negOneAut A) = 2 :=
  orderOf_eq_prime (by rw [sq, negOneAut_mul_self]) (negOneAut_ne_one hA)

/-- The tangent space of the abelian variety attached to any elliptic Weierstrass curve over `K` has
dimension `1` over `K`. -/
@[simp]
theorem finrank_tangentSpace_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    Module.finrank K W.toAbelianVariety.TangentSpace = 1 := by
  have h : (Module.finrank K W.toAbelianVariety.TangentSpace : WithBot ℕ∞) =
      (1 : WithBot ℕ∞) := by
    rw [finrank_tangentSpace_eq_dim, W.dim_toAbelianVariety]
  exact_mod_cast h

/-- On the abelian variety attached to any elliptic Weierstrass curve over a field of characteristic
different from `2`, the central inversion automorphism is nontrivial. -/
theorem negOneAut_toAbelianVariety_ne_one (W : WeierstrassCurve K) [W.IsElliptic]
    [NeZero (2 : K)] :
    negOneAut W.toAbelianVariety ≠ 1 :=
  negOneAut_ne_one (by rw [finrank_tangentSpace_toAbelianVariety])

variable (K) in
/-- On the zero-dimensional trivial abelian variety, central inversion coincides with the identity
automorphism, showing that the positive-dimension hypothesis in `negOneAut_ne_one` is sharp. -/
@[simp]
theorem negOneAut_trivial :
    negOneAut (trivial K) = 1 :=
  Aut.ext (Iso.ext (Subsingleton.elim _ _))

/-- Domain-authentic non-vacuity witness: the elliptic curve $Y^2 = X^3 - X$ over `ℚ` yields a
`1`-dimensional abelian variety whose central inversion automorphism has order `2` and is nontrivial
while lying in the kernel of the degree-two symmetric-power representation. -/
theorem exists_elliptic_rat_negOneAut_ne_one :
    ∃ W : WeierstrassCurve ℚ, ∃ hW : W.IsElliptic,
      @negOneAut ℚ _ (@WeierstrassCurve.toAbelianVariety ℚ _ W hW) ≠ 1 ∧
        @negOneAut ℚ _ (@WeierstrassCurve.toAbelianVariety ℚ _ W hW) ∈
          ((@autTangentRepresentation ℚ _
            (@WeierstrassCurve.toAbelianVariety ℚ _ W hW)).symmetricAlgebraHomogeneous 2).ker := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  exact ⟨W, hW, @negOneAut_toAbelianVariety_ne_one ℚ _ W hW _,
    negOneAut_mem_ker_symmetricAlgebraHomogeneous_two _⟩

end NontrivialInversion

end

end TauCeti.AlgebraicGeometry.AbelianVariety
