module

public import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.CoordinateSubspace
public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Diagonal Torus Symmetry, Minimal Primes, and Irreducible Components of Stanley–Reisner Schemes

Diagonal torus rescaling invariance for monomial ideals and affine Stanley–Reisner schemes,
choice-free facet bijections onto minimal primes and irreducible components over integral domains,
and the four-way `List.TFAE` integrality and irreducibility characterization, continuing
`PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.CoordinateSubspace`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MvPolynomial.stanleyReisnerRescaleAlgEquiv`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerTorusIso`: diagonal torus automorphisms of
  Stanley–Reisner face rings and affine schemes.
- `PaperLib.MvPolynomial.facetsEquivMinimalPrimesOver`,
  `PaperLib.MvPolynomial.facetsEquivMinimalPrimes`: choice-free bijections from facets to minimal
  primes over `stanleyReisnerIdeal R F` and in `StanleyReisnerRing R F`.
- `PaperLib.AlgebraicGeometry.facetsEquivIrreducibleComponentsZeroLocus`,
  `PaperLib.AlgebraicGeometry.facetsEquivIrreducibleComponents`: choice-free bijections from facets
  to irreducible components of `PrimeSpectrum.zeroLocus (stanleyReisnerIdeal R F)` and
  `stanleyReisnerScheme R F`.

## Main results

- `PaperLib.MvPolynomial.IsMonomialIdeal.rescale_mem`,
  `PaperLib.MvPolynomial.IsMonomialIdeal.comap_rescale`,
  `PaperLib.MvPolynomial.IsMonomialIdeal.map_rescale`,
  `PaperLib.AlgebraicGeometry.preimage_stanleyReisnerTorusIso_hom_range_faceι`,
  `PaperLib.AlgebraicGeometry.image_stanleyReisnerTorusIso_hom_range_faceι`: diagonal torus
  invariance of monomial ideals and face coordinate subspaces.
- `PaperLib.LowerSet.ncard_facets_eq_one_iff_exists_eq_Iic`,
  `PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal`,
  `PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerRing`,
  `PaperLib.MvPolynomial.isDomain_stanleyReisnerRing_iff_exists_eq_Iic`: facet classifications of
  minimal primes and domain criterion.
- `PaperLib.AlgebraicGeometry.irreducibleComponents_zeroLocus_stanleyReisnerIdeal`,
  `PaperLib.AlgebraicGeometry.irreducibleComponents_stanleyReisnerScheme`,
  `PaperLib.AlgebraicGeometry.isIntegral_stanleyReisnerScheme_tfae`,
  `PaperLib.AlgebraicGeometry.isIntegral_stanleyReisnerScheme_iff_ncard_facets_eq_one`: facet
  decomposition of irreducible components and four-way integrality equivalence.

## References

- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, rev. ed., Cambridge Studies in Advanced
  Mathematics, Vol. 39, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`.
- E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics,
  Vol. 227, Springer, New York, 2005, `doi:10.1007/b138602`.
- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics, Vol. 260, Springer,
  London, 2011, `doi:10.1007/978-0-85729-106-6`.
- R. Fröberg, *On Stanley–Reisner rings*, Banach Center Publications 26 (1990), no. 2, 57–70,
  `MR1171260`, `Zbl 0724.13012` (`https://eudml.org/doc/262598`; DOI suffix `-26-2-57-70` under
  prefix `10.4064`).

## Tags

Stanley–Reisner ring, Stanley–Reisner scheme, minimal primes, irreducible components, diagonal torus
action, integral scheme
-/

public section

open CategoryTheory Topology

namespace PaperLib

/-! ### 1. Diagonal Torus Rescaling on Monomial Ideals, Algebras, and Schemes -/

namespace MvPolynomial

open _root_.MvPolynomial

section MonomialRescale
variable {R : Type*} [CommSemiring R] {ι : Type*}

/-- Every monomial ideal `I` is closed under arbitrary diagonal variable rescaling `rescale a`. -/
theorem IsMonomialIdeal.rescale_mem {I : Ideal (_root_.MvPolynomial ι R)} (hI : IsMonomialIdeal I)
    (a : ι → R) {f : _root_.MvPolynomial ι R} (hf : f ∈ I) : rescale a f ∈ I := by
  rw [hI.mem_iff] at hf ⊢
  exact fun m hm ↦ hf m (support_rescale_subset a f hm)

/-- Contracting a monomial ideal `I` along diagonal unit rescaling `u : ι → Rˣ` fixes `I`. -/
theorem IsMonomialIdeal.comap_rescale {I : Ideal (_root_.MvPolynomial ι R)} (hI : IsMonomialIdeal I)
    (u : ι → Rˣ) : I.comap (rescale fun i ↦ (u i : R)) = I := by
  refine le_antisymm (fun f hf ↦ ?_) fun _ hf ↦ IsMonomialIdeal.rescale_mem hI _ hf
  change (rescale fun i ↦ (u i : R)) f ∈ I at hf
  have hinv := IsMonomialIdeal.rescale_mem hI (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) hf
  rwa [rescale_rescale_of_mul_eq_one (fun i ↦ (u i).mul_inv)] at hinv

/-- Extending a monomial ideal `I` along diagonal unit rescaling `u : ι → Rˣ` fixes `I`. -/
theorem IsMonomialIdeal.map_rescale {I : Ideal (_root_.MvPolynomial ι R)} (hI : IsMonomialIdeal I)
    (u : ι → Rˣ) : I.map (rescale fun i ↦ (u i : R)) = I := by
  rw [← _root_.MvPolynomial.comap_rescale (a := fun i ↦ (((u i)⁻¹ : Rˣ) : R))
    (b := fun i ↦ (u i : R)) (fun i ↦ (u i).inv_mul)]
  exact IsMonomialIdeal.comap_rescale hI u⁻¹

variable (R) in
/-- Extending `stanleyReisnerIdeal R F` along diagonal unit rescaling `u` fixes it. -/
@[simp] theorem map_rescale_stanleyReisnerIdeal (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerIdeal R F).map (rescale fun i ↦ (u i : R)) = stanleyReisnerIdeal R F :=
  IsMonomialIdeal.map_rescale (isMonomialIdeal_stanleyReisnerIdeal R F) u

variable (R) in
/-- Contracting `stanleyReisnerIdeal R F` along diagonal unit rescaling `u` fixes it. -/
@[simp] theorem comap_rescale_stanleyReisnerIdeal (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerIdeal R F).comap (rescale fun i ↦ (u i : R)) = stanleyReisnerIdeal R F :=
  IsMonomialIdeal.comap_rescale (isMonomialIdeal_stanleyReisnerIdeal R F) u

variable (R) in
/-- Extending `coordVarIdeal R S` along diagonal unit rescaling `u` fixes it. -/
@[simp] theorem map_rescale_coordVarIdeal (S : Set ι) (u : ι → Rˣ) :
    (coordVarIdeal R S).map (rescale fun i ↦ (u i : R)) = coordVarIdeal R S :=
  IsMonomialIdeal.map_rescale (isMonomialIdeal_coordVarIdeal R S) u

variable (R) in
/-- Contracting `coordVarIdeal R S` along diagonal unit rescaling `u` fixes it. -/
@[simp] theorem comap_rescale_coordVarIdeal (S : Set ι) (u : ι → Rˣ) :
    (coordVarIdeal R S).comap (rescale fun i ↦ (u i : R)) = coordVarIdeal R S :=
  IsMonomialIdeal.comap_rescale (isMonomialIdeal_coordVarIdeal R S) u

end MonomialRescale

section RescaleAlgEquiv
variable (R : Type*) [CommRing R] {ι : Type*}

private lemma stanleyReisnerMk_rescale_eq_zero_of_mem {F : _root_.LowerSet (Set ι)} (a : ι → R)
    {p : _root_.MvPolynomial ι R} (hp : p ∈ stanleyReisnerIdeal R F) :
    stanleyReisnerMk R F (rescale a p) = 0 :=
  (stanleyReisnerMk_eq_zero_iff R).mpr
    (IsMonomialIdeal.rescale_mem (isMonomialIdeal_stanleyReisnerIdeal R F) a hp)

private lemma liftₐ_comp_mk_apply (F : _root_.LowerSet (Set ι)) (a : ι → R)
    (p : _root_.MvPolynomial ι R) :
    Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F) ((stanleyReisnerMk R F).comp (rescale a))
      (fun _ hp ↦ stanleyReisnerMk_rescale_eq_zero_of_mem R a hp) (stanleyReisnerMk R F p) =
      stanleyReisnerMk R F (rescale a p) := by
  conv_lhs => arg 2; rw [stanleyReisnerMk_def]
  exact AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (stanleyReisnerIdeal R F)
      ((stanleyReisnerMk R F).comp (rescale a))
      fun _ hp ↦ stanleyReisnerMk_rescale_eq_zero_of_mem R a hp) p

/-- Diagonal torus `R`-algebra automorphism of `StanleyReisnerRing R F` descending
`rescaleEquiv u` via `Ideal.Quotient.liftₐ`. -/
noncomputable def stanleyReisnerRescaleAlgEquiv (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    StanleyReisnerRing R F ≃ₐ[R] StanleyReisnerRing R F :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F) ((stanleyReisnerMk R F).comp
      (rescale fun i ↦ (u i : R))) fun _ hp ↦ stanleyReisnerMk_rescale_eq_zero_of_mem R _ hp)
    (Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F) ((stanleyReisnerMk R F).comp
      (rescale fun i ↦ ((u⁻¹ i : Rˣ) : R)))
      fun _ hp ↦ stanleyReisnerMk_rescale_eq_zero_of_mem R _ hp)
    (Ideal.Quotient.algHom_ext R <| algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← stanleyReisnerMk_def]
      rw [liftₐ_comp_mk_apply, liftₐ_comp_mk_apply, rescale_rescale_of_mul_eq_one
        (a := fun j ↦ ((u⁻¹ j : Rˣ) : R)) (b := fun j ↦ (u j : R)) (fun j ↦ (u j).inv_mul)])
    (Ideal.Quotient.algHom_ext R <| algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← stanleyReisnerMk_def]
      rw [liftₐ_comp_mk_apply, liftₐ_comp_mk_apply, rescale_rescale_of_mul_eq_one
        (a := fun j ↦ (u j : R)) (b := fun j ↦ ((u⁻¹ j : Rˣ) : R)) (fun j ↦ (u j).mul_inv)])

/-- Unfolding formula for `(stanleyReisnerRescaleAlgEquiv R F u).toAlgHom` via
`Ideal.Quotient.liftₐ`. -/
lemma stanleyReisnerRescaleAlgEquiv_def (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerRescaleAlgEquiv R F u).toAlgHom = Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F)
      ((stanleyReisnerMk R F).comp (rescale fun i ↦ (u i : R))) fun _ hp ↦
        (stanleyReisnerMk_eq_zero_iff R).mpr
          (IsMonomialIdeal.rescale_mem (isMonomialIdeal_stanleyReisnerIdeal R F) _ hp) := (rfl)

/-- Action of `stanleyReisnerRescaleAlgEquiv R F u` on quotient classes `stanleyReisnerMk R F p`:
it rescales the representative polynomial `p` by `fun i ↦ (u i : R)`. -/
@[simp, grind =] lemma stanleyReisnerRescaleAlgEquiv_mk (F : _root_.LowerSet (Set ι))
    (u : ι → Rˣ) (p : _root_.MvPolynomial ι R) :
    stanleyReisnerRescaleAlgEquiv R F u (stanleyReisnerMk R F p) =
      stanleyReisnerMk R F (rescale (fun i ↦ (u i : R)) p) :=
  liftₐ_comp_mk_apply R F _ p

/-- Action of `stanleyReisnerRescaleAlgEquiv R F u` on a residue generator
`stanleyReisnerVar R F i`: it scales by `(u i : R)`. -/
@[simp, grind =] lemma stanleyReisnerRescaleAlgEquiv_var (F : _root_.LowerSet (Set ι))
    (u : ι → Rˣ) (i : ι) :
    stanleyReisnerRescaleAlgEquiv R F u (stanleyReisnerVar R F i) =
      (u i : R) • stanleyReisnerVar R F i := by
  rw [stanleyReisnerVar_def, stanleyReisnerRescaleAlgEquiv_mk, rescale_X, ← smul_eq_C_mul,
    map_smul, stanleyReisnerMk_X]

/-- Diagonal rescaling on `StanleyReisnerRing R F` by the identity family `1 : ι → Rˣ` is
`AlgEquiv.refl`. -/
@[simp] theorem stanleyReisnerRescaleAlgEquiv_one (F : _root_.LowerSet (Set ι)) :
    stanleyReisnerRescaleAlgEquiv R F (1 : ι → Rˣ) = AlgEquiv.refl := by
  ext x; obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R F x
  rw [stanleyReisnerRescaleAlgEquiv_mk, show (fun i : ι ↦ ((1 : ι → Rˣ) i : R)) = 1 from rfl,
    rescale_one, AlgHom.id_apply]; rfl

/-- Diagonal rescaling on `StanleyReisnerRing R F` by `u * v` factors as
`stanleyReisnerRescaleAlgEquiv R F u` followed by `stanleyReisnerRescaleAlgEquiv R F v`. -/
theorem stanleyReisnerRescaleAlgEquiv_mul (F : _root_.LowerSet (Set ι)) (u v : ι → Rˣ) :
    stanleyReisnerRescaleAlgEquiv R F (u * v) =
      (stanleyReisnerRescaleAlgEquiv R F u).trans (stanleyReisnerRescaleAlgEquiv R F v) := by
  ext x; obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R F x
  simp only [AlgEquiv.trans_apply, stanleyReisnerRescaleAlgEquiv_mk, rescale_rescale]; rfl

/-- The inverse of `stanleyReisnerRescaleAlgEquiv R F u` is diagonal rescaling by `u⁻¹`. -/
@[simp] theorem stanleyReisnerRescaleAlgEquiv_symm (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerRescaleAlgEquiv R F u).symm = stanleyReisnerRescaleAlgEquiv R F u⁻¹ := (rfl)

private lemma map_stanleyReisnerRescaleAlgEquiv_coordVarIdeal (F : _root_.LowerSet (Set ι))
    (S : Set ι) (u : ι → Rˣ) :
    (Ideal.map (stanleyReisnerMk R F).toRingHom (coordVarIdeal R S)).map
        (stanleyReisnerRescaleAlgEquiv R F u).toRingHom =
      Ideal.map (stanleyReisnerMk R F).toRingHom (coordVarIdeal R S) := by
  rw [Ideal.map_map, show ((stanleyReisnerRescaleAlgEquiv R F u).toRingHom.comp
    (stanleyReisnerMk R F).toRingHom) = (stanleyReisnerMk R F).toRingHom.comp
      (rescale fun i ↦ (u i : R)).toRingHom from
      RingHom.ext (stanleyReisnerRescaleAlgEquiv_mk R F u), ← Ideal.map_map]
  exact congrArg (Ideal.map (stanleyReisnerMk R F).toRingHom) (map_rescale_coordVarIdeal R S u)

end RescaleAlgEquiv

end MvPolynomial

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

section AmbientRescaleZeroLocus
variable (R : Type*) [CommSemiring R] {ι : Type*}

/-- Preimage of `zeroLocus (coordVarIdeal R S)` under `PrimeSpectrum.comap (rescale u)`. -/
theorem preimage_comap_rescale_zeroLocus_coordVarIdeal (S : Set ι) (u : ι → Rˣ) :
    PrimeSpectrum.comap (_root_.MvPolynomial.rescale fun i ↦ (u i : R)) ⁻¹'
        PrimeSpectrum.zeroLocus
          (_root_.MvPolynomial.coordVarIdeal R S : Set (_root_.MvPolynomial ι R)) =
      PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R S : Set (_root_.MvPolynomial ι R)) := by
  rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span]
  change PrimeSpectrum.zeroLocus (((_root_.MvPolynomial.coordVarIdeal R S).map
    (_root_.MvPolynomial.rescale fun i ↦ (u i : R)) : Ideal (_root_.MvPolynomial ι R)) :
      Set (_root_.MvPolynomial ι R)) = _
  rw [MvPolynomial.map_rescale_coordVarIdeal]

/-- Image of `zeroLocus (coordVarIdeal R S)` under `PrimeSpectrum.comap (rescale u)`. -/
@[simp] theorem image_comap_rescale_zeroLocus_coordVarIdeal (S : Set ι) (u : ι → Rˣ) :
    PrimeSpectrum.comap (_root_.MvPolynomial.rescale fun i ↦ (u i : R)) ''
        PrimeSpectrum.zeroLocus
          (_root_.MvPolynomial.coordVarIdeal R S : Set (_root_.MvPolynomial ι R)) =
      PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R S : Set (_root_.MvPolynomial ι R)) := by
  have heq : PrimeSpectrum.comap (_root_.MvPolynomial.rescale fun i ↦ (u i : R)) =
      (PrimeSpectrum.comapEquiv (_root_.MvPolynomial.rescaleEquiv u).symm.toRingEquiv :
        _ → _) := by
    ext x p
    change (_root_.MvPolynomial.rescale fun i ↦ (u i : R)) p ∈ x.asIdeal ↔
      (_root_.MvPolynomial.rescaleEquiv u) p ∈ x.asIdeal
    rw [_root_.MvPolynomial.rescaleEquiv_apply]
  have hsymm :
      ((PrimeSpectrum.comapEquiv (_root_.MvPolynomial.rescaleEquiv u).symm.toRingEquiv).symm :
        _ → _) =
      PrimeSpectrum.comap
        (_root_.MvPolynomial.rescale fun i ↦ ((u⁻¹ i : Rˣ) : R)).toRingHom := by
    ext x p
    change (_root_.MvPolynomial.rescaleEquiv u).symm p ∈ x.asIdeal ↔
      (_root_.MvPolynomial.rescale fun i ↦ ((u⁻¹ i : Rˣ) : R)) p ∈ x.asIdeal
    rw [_root_.MvPolynomial.rescaleEquiv_symm, _root_.MvPolynomial.rescaleEquiv_apply]
  rw [heq, OrderIso.image_eq_preimage_symm, hsymm]
  exact preimage_comap_rescale_zeroLocus_coordVarIdeal R S u⁻¹

end AmbientRescaleZeroLocus

section TorusSchemeIso
variable (R : Type (max u v)) [CommRing R] {ι : Type v}

/-- Diagonal torus scheme automorphism `stanleyReisnerScheme R F ≅ stanleyReisnerScheme R F` over
`Spec (.of R)` whose forward morphism is `Spec.map` of
`PaperLib.MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u`. -/
noncomputable def stanleyReisnerTorusIso (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    stanleyReisnerScheme R F ≅ stanleyReisnerScheme R F :=
  (specIsoOfAlgEquiv (MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u)).symm

/-- Unfolding formula expressing `stanleyReisnerTorusIso R F u` via `specIsoOfAlgEquiv`. -/
lemma stanleyReisnerTorusIso_def (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    stanleyReisnerTorusIso R F u =
      (specIsoOfAlgEquiv (MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u)).symm := (rfl)

/-- Forward morphism of `stanleyReisnerTorusIso R F u` as `Spec.map` of
`PaperLib.MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u`. -/
lemma stanleyReisnerTorusIso_hom (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerTorusIso R F u).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u).toRingHom) :=
  (stanleyReisnerTorusIso_def R F u).symm ▸ specIsoOfAlgEquiv_inv _

/-- Inverse morphism of `stanleyReisnerTorusIso R F u` as `Spec.map` of
`(PaperLib.MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u).symm`. -/
lemma stanleyReisnerTorusIso_inv (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerTorusIso R F u).inv =
      Spec.map
        (CommRingCat.ofHom (MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u).symm.toRingHom) :=
  (stanleyReisnerTorusIso_def R F u).symm ▸ specIsoOfAlgEquiv_hom _

/-- The torus scheme automorphism for `1 : ι → Rˣ` is the identity isomorphism on
`stanleyReisnerScheme R F`. -/
@[simp] theorem stanleyReisnerTorusIso_one (F : _root_.LowerSet (Set ι)) :
    stanleyReisnerTorusIso R F (1 : ι → Rˣ) = Iso.refl (stanleyReisnerScheme R F) := by
  ext1; rw [stanleyReisnerTorusIso_hom, MvPolynomial.stanleyReisnerRescaleAlgEquiv_one]
  change Spec.map (CommRingCat.ofHom (RingHom.id _)) = 𝟙 _
  rw [CommRingCat.ofHom_id, Spec.map_id]

/-- Contravariant multiplicativity of `stanleyReisnerTorusIso`: rescaling by `u * v` equals
`stanleyReisnerTorusIso R F v ≪≫ stanleyReisnerTorusIso R F u`. -/
theorem stanleyReisnerTorusIso_mul (F : _root_.LowerSet (Set ι)) (u v : ι → Rˣ) :
    stanleyReisnerTorusIso R F (u * v) =
      stanleyReisnerTorusIso R F v ≪≫ stanleyReisnerTorusIso R F u := by
  ext1; rw [Iso.trans_hom, stanleyReisnerTorusIso_hom, stanleyReisnerTorusIso_hom,
    stanleyReisnerTorusIso_hom, MvPolynomial.stanleyReisnerRescaleAlgEquiv_mul, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

/-- The inverse isomorphism of `stanleyReisnerTorusIso R F u` is
`stanleyReisnerTorusIso R F u⁻¹`. -/
@[simp] theorem stanleyReisnerTorusIso_symm (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerTorusIso R F u).symm = stanleyReisnerTorusIso R F u⁻¹ := by
  ext1; rw [Iso.symm_hom, stanleyReisnerTorusIso_inv, stanleyReisnerTorusIso_hom,
    MvPolynomial.stanleyReisnerRescaleAlgEquiv_symm]

/-- `stanleyReisnerTorusIso R F u` commutes with the structural morphism
`stanleyReisnerToSpec R F` to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerTorusIso_hom_toSpec
    (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerTorusIso R F u).hom ≫ stanleyReisnerToSpec R F = stanleyReisnerToSpec R F := by
  rw [stanleyReisnerTorusIso_hom, stanleyReisnerToSpec_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext ((MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u).commutes)

/-- Equivariance of the closed immersion `stanleyReisnerι R F` with respect to
`stanleyReisnerTorusIso R F u` and ambient diagonal rescaling. -/
@[reassoc (attr := simp)] theorem stanleyReisnerTorusIso_hom_ι
    (F : _root_.LowerSet (Set ι)) (u : ι → Rˣ) :
    (stanleyReisnerTorusIso R F u).hom ≫ stanleyReisnerι R F =
      stanleyReisnerι R F ≫ (specIsoOfAlgEquiv (_root_.MvPolynomial.rescaleEquiv u)).inv := by
  rw [stanleyReisnerTorusIso_hom, stanleyReisnerι_def, specIsoOfAlgEquiv_inv,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; refine RingHom.ext fun p ↦ ?_
  change MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u
      (_root_.MvPolynomial.stanleyReisnerMk R F p) =
    _root_.MvPolynomial.stanleyReisnerMk R F (_root_.MvPolynomial.rescaleEquiv u p)
  rw [MvPolynomial.stanleyReisnerRescaleAlgEquiv_mk, _root_.MvPolynomial.rescaleEquiv_apply]

/-- Preimage of `Set.range (stanleyReisnerFaceι R hS)` under
`(stanleyReisnerTorusIso R F u).hom`. -/
@[simp] theorem preimage_stanleyReisnerTorusIso_hom_range_faceι {F : _root_.LowerSet (Set ι)}
    {S : Set ι} (hS : S ∈ F) (u : ι → Rˣ) :
    (stanleyReisnerTorusIso R F u).hom ⁻¹' Set.range (stanleyReisnerFaceι R hS) =
      Set.range (stanleyReisnerFaceι R hS) := by
  rw [range_stanleyReisnerFaceι, stanleyReisnerTorusIso_hom]
  change PrimeSpectrum.comap (MvPolynomial.stanleyReisnerRescaleAlgEquiv R F u).toRingHom ⁻¹'
    PrimeSpectrum.zeroLocus _ = _
  rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span]
  exact congrArg PrimeSpectrum.zeroLocus (congrArg SetLike.coe
    (MvPolynomial.map_stanleyReisnerRescaleAlgEquiv_coordVarIdeal R F Sᶜ u))

/-- Componentwise torus invariance: `(stanleyReisnerTorusIso R F u).hom` stabilizes every face
coordinate subspace `Set.range (stanleyReisnerFaceι R hS)`. -/
@[simp] theorem image_stanleyReisnerTorusIso_hom_range_faceι {F : _root_.LowerSet (Set ι)}
    {S : Set ι} (hS : S ∈ F) (u : ι → Rˣ) :
    (stanleyReisnerTorusIso R F u).hom '' Set.range (stanleyReisnerFaceι R hS) =
      Set.range (stanleyReisnerFaceι R hS) := by
  let e := (stanleyReisnerTorusIso R F u).schemeIsoToHomeo
  have hsymm : (e.symm : stanleyReisnerScheme R F → _) = (stanleyReisnerTorusIso R F u⁻¹).hom := by
    rw [← stanleyReisnerTorusIso_symm]; rfl
  exact (e.image_eq_preimage_symm _).trans
    (hsymm ▸ preimage_stanleyReisnerTorusIso_hom_range_faceι R hS u⁻¹)

end TorusSchemeIso

end AlgebraicGeometry

/-! ### 2. Minimal Primes, Facet Irreducible Components, and Integrality -/

namespace LowerSet

open _root_.LowerSet

section PrincipalFacets
variable {ι : Type*}

/-- A subset `S : Set ι` is a facet of the principal lower set `LowerSet.Iic S₀` iff `S = S₀`. -/
theorem isFacet_Iic_iff {S₀ S : Set ι} : (_root_.LowerSet.Iic S₀).IsFacet S ↔ S = S₀ := by
  rw [isFacet_iff_eq, mem_Iic_iff]
  exact ⟨fun ⟨hSS₀, hmax⟩ ↦ (hmax Set.Subset.rfl hSS₀).symm,
    fun h ↦ h ▸ ⟨Set.Subset.rfl, fun _ hT hS₀T ↦ Set.Subset.antisymm hT hS₀T⟩⟩

/-- The unique facet of `LowerSet.Iic S₀` is `S₀`. -/
@[simp] theorem facets_Iic (S₀ : Set ι) : (_root_.LowerSet.Iic S₀).facets = {S₀} := by
  ext S; rw [mem_facets_iff, isFacet_Iic_iff, Set.mem_singleton_iff]

/-- Over `[Finite ι]`, `F.facets` is a nonempty subsingleton iff `F = LowerSet.Iic S₀`. -/
theorem subsingleton_and_nonempty_facets_iff_exists_eq_Iic [Finite ι]
    {F : _root_.LowerSet (Set ι)} :
    F.facets.Subsingleton ∧ F.facets.Nonempty ↔ ∃ S₀ : Set ι, F = _root_.LowerSet.Iic S₀ := by
  refine ⟨fun ⟨hsub, S₀, hS₀⟩ ↦ ⟨S₀, le_antisymm (fun T hT ↦ ?_)
    (fun T hT ↦ F.lower hT (isFacet_iff.mp (mem_facets_iff.mp hS₀)).1)⟩,
    fun ⟨S₀, hF⟩ ↦ by subst hF; simp⟩
  obtain ⟨M, hTM, hM⟩ := exists_subset_isFacet hT
  exact mem_Iic_iff.mpr (hsub (mem_facets_iff.mpr hM) hS₀ ▸ hTM)

/-- Over `[Finite ι]`, `F.facets.ncard = 1` iff `F = LowerSet.Iic S₀` for some `S₀ : Set ι`. -/
theorem ncard_facets_eq_one_iff_exists_eq_Iic [Finite ι] {F : _root_.LowerSet (Set ι)} :
    F.facets.ncard = 1 ↔ ∃ S₀ : Set ι, F = _root_.LowerSet.Iic S₀ := by
  rw [Set.ncard_eq_one, ← subsingleton_and_nonempty_facets_iff_exists_eq_Iic]
  exact ⟨fun ⟨S₀, h⟩ ↦ ⟨h ▸ Set.subsingleton_singleton, S₀, h ▸ Set.mem_singleton S₀⟩,
    fun ⟨hsub, S₀, hS₀⟩ ↦ ⟨S₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hS₀, fun _ hT ↦ hsub hT hS₀⟩⟩⟩

end PrincipalFacets

end LowerSet

namespace MvPolynomial

open _root_.MvPolynomial

section MinimalPrimesOver
variable (R : Type*) [CommSemiring R] {ι : Type*}

/-- Over any commutative semiring `R`, the Stanley–Reisner ideal of the principal lower set
`LowerSet.Iic S₀` equals `coordVarIdeal R S₀ᶜ`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_Iic (S₀ : Set ι) :
    stanleyReisnerIdeal R (_root_.LowerSet.Iic S₀) = coordVarIdeal R S₀ᶜ := by
  refine le_antisymm
    (stanleyReisnerIdeal_le_coordVarIdeal_compl R (_root_.LowerSet.mem_Iic_iff.mpr Set.Subset.rfl))
    ?_
  rw [stanleyReisnerIdeal_eq_iInf_coordVarIdeal_compl]
  exact le_iInf₂ fun _ hS ↦
    coordVarIdeal_mono R (Set.compl_subset_compl.mpr (_root_.LowerSet.mem_Iic_iff.mp hS))

section Nontrivial
variable [Nontrivial R]

/-- Over a nontrivial commutative semiring `R`, the indeterminate `X i` belongs to
`coordVarIdeal R S` iff `i ∈ S`. -/
@[grind =] theorem X_mem_coordVarIdeal_iff {S : Set ι} {i : ι} :
    (X i : _root_.MvPolynomial ι R) ∈ coordVarIdeal R S ↔ i ∈ S := by
  refine ⟨fun h ↦ ?_, fun hi ↦ by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i, hi, rfl⟩⟩
  rw [mem_coordVarIdeal_iff, support_X] at h
  obtain ⟨j, hjS, hne⟩ := h (Finsupp.single i 1) (Finset.mem_singleton_self _)
  exact (Finsupp.single_apply_ne_zero.mp hne).1.symm ▸ hjS

/-- Over `[Nontrivial R]`, `coordVarIdeal R S ≤ coordVarIdeal R T` iff `S ⊆ T`. -/
@[simp, grind =] theorem coordVarIdeal_le_coordVarIdeal_iff {S T : Set ι} :
    coordVarIdeal R S ≤ coordVarIdeal R T ↔ S ⊆ T :=
  ⟨fun h _ hi ↦ (X_mem_coordVarIdeal_iff R).mp (h ((X_mem_coordVarIdeal_iff R).mpr hi)),
    fun h ↦ coordVarIdeal_mono R h⟩

/-- Over a nontrivial commutative semiring `R`, `coordVarIdeal R S = coordVarIdeal R T` iff
`S = T`. -/
@[simp, grind =] theorem coordVarIdeal_inj {S T : Set ι} :
    coordVarIdeal R S = coordVarIdeal R T ↔ S = T :=
  ⟨fun h ↦ Set.Subset.antisymm ((coordVarIdeal_le_coordVarIdeal_iff R).mp h.le)
    ((coordVarIdeal_le_coordVarIdeal_iff R).mp h.ge), fun h ↦ h ▸ rfl⟩

/-- Over `[Nontrivial R]`, `coordVarIdeal R Sᶜ ≤ coordVarIdeal R Tᶜ` iff `T ⊆ S`. -/
@[grind =] theorem coordVarIdeal_compl_le_iff {S T : Set ι} :
    coordVarIdeal R Sᶜ ≤ coordVarIdeal R Tᶜ ↔ T ⊆ S := by
  rw [coordVarIdeal_le_coordVarIdeal_iff, Set.compl_subset_compl]

/-- Over a nontrivial commutative semiring `R`, `coordVarIdeal R Sᶜ = coordVarIdeal R Tᶜ` iff
`S = T`. -/
@[grind =] theorem coordVarIdeal_compl_inj {S T : Set ι} :
    coordVarIdeal R Sᶜ = coordVarIdeal R Tᶜ ↔ S = T := by
  rw [coordVarIdeal_inj, compl_inj_iff]

/-- The assignment `S ↦ coordVarIdeal R Sᶜ` is injective over `[Nontrivial R]`. -/
theorem coordVarIdeal_compl_injective :
    Function.Injective (fun S : Set ι ↦ coordVarIdeal R Sᶜ) :=
  fun _ _ h ↦ (coordVarIdeal_compl_inj R).mp h

end Nontrivial

private lemma prod_X_notMem_of_isPrime {q : Ideal (_root_.MvPolynomial ι R)} [hq : q.IsPrime]
    {σ : Finset ι} (hσ : ∀ i ∈ σ, (X i : _root_.MvPolynomial ι R) ∉ q) :
    squarefreeMonomial R σ ∉ q := by
  classical induction σ using Finset.induction with
  | empty =>
    rw [squarefreeMonomial_empty]; exact fun h1 ↦ hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)
  | insert a s ha ih =>
    rw [squarefreeMonomial_insert R ha]
    exact fun hmul ↦ (hq.mem_or_mem hmul).elim (hσ a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))

section DomainPrimes
variable [Nontrivial R] [Finite ι]

private lemma exists_isFacet_coordVarIdeal_compl_le_of_isPrime {F : _root_.LowerSet (Set ι)}
    {q : Ideal (_root_.MvPolynomial ι R)} [q.IsPrime] (hq : stanleyReisnerIdeal R F ≤ q) :
    ∃ M, F.IsFacet M ∧ coordVarIdeal R Mᶜ ≤ q := by
  let Sq : Set ι := {i : ι | (X i : _root_.MvPolynomial ι R) ∉ q}
  have hnotq : squarefreeMonomial R Sq.toFinite.toFinset ∉ q :=
    prod_X_notMem_of_isPrime R fun i hi ↦ by simpa [Sq] using hi
  have hSqF : Sq ∈ F := by
    simpa using (squarefreeMonomial_notMem_stanleyReisnerIdeal_iff R).mp fun hm ↦ hnotq (hq hm)
  have hSqle : coordVarIdeal R Sqᶜ ≤ q := by
    rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; exact not_not.mp hi
  obtain ⟨M, hSqM, hM⟩ := _root_.LowerSet.exists_subset_isFacet hSqF
  exact ⟨M, hM, ((coordVarIdeal_compl_le_iff R).mpr hSqM).trans hSqle⟩

variable [NoZeroDivisors R]

/-- Facet classification of minimal primes over `stanleyReisnerIdeal R F`. -/
theorem minimalPrimes_stanleyReisnerIdeal (F : _root_.LowerSet (Set ι)) :
    (stanleyReisnerIdeal R F).minimalPrimes = (fun S : Set ι ↦ coordVarIdeal R Sᶜ) '' F.facets := by
  ext p; refine ⟨fun hp ↦ ?_, ?_⟩
  · have : p.IsPrime := hp.isPrime
    obtain ⟨M, hM, hMp⟩ := exists_isFacet_coordVarIdeal_compl_le_of_isPrime R hp.le
    exact ⟨M, _root_.LowerSet.mem_facets_iff.mpr hM, le_antisymm hMp (hp.2
      ⟨isPrime_coordVarIdeal R Mᶜ,
        stanleyReisnerIdeal_le_coordVarIdeal_compl R (_root_.LowerSet.isFacet_iff.mp hM).1⟩ hMp)⟩
  · rintro ⟨S, hS, rfl⟩; have hSfac := _root_.LowerSet.mem_facets_iff.mp hS
    refine ⟨⟨isPrime_coordVarIdeal R Sᶜ,
      stanleyReisnerIdeal_le_coordVarIdeal_compl R (_root_.LowerSet.isFacet_iff.mp hSfac).1⟩,
      fun q ⟨hqPrime, hIq⟩ hqS ↦ ?_⟩
    obtain ⟨M, hM, hMq⟩ := exists_isFacet_coordVarIdeal_compl_le_of_isPrime R (q := q) hIq
    rwa [(_root_.LowerSet.isFacet_iff_eq.mp hSfac).2 (_root_.LowerSet.isFacet_iff.mp hM).1
      ((coordVarIdeal_compl_le_iff R).mp (hMq.trans hqS))] at hMq

/-- Over a nontrivial commutative semiring `R` with `[NoZeroDivisors R]` and `[Finite ι]`,
`coordVarIdeal R Sᶜ` is a minimal prime over `stanleyReisnerIdeal R F` iff `F.IsFacet S`. -/
@[grind =] theorem coordVarIdeal_compl_mem_minimalPrimes_iff {F : _root_.LowerSet (Set ι)}
    {S : Set ι} :
    coordVarIdeal R Sᶜ ∈ (stanleyReisnerIdeal R F).minimalPrimes ↔ F.IsFacet S := by
  rw [minimalPrimes_stanleyReisnerIdeal,
    (coordVarIdeal_compl_injective R).mem_set_image, _root_.LowerSet.mem_facets_iff]

/-- Choice-free bijection `F.facets ≃ (stanleyReisnerIdeal R F).minimalPrimes`. -/
noncomputable def facetsEquivMinimalPrimesOver (F : _root_.LowerSet (Set ι)) :
    F.facets ≃ (stanleyReisnerIdeal R F).minimalPrimes where
  toFun S := ⟨coordVarIdeal R S.valᶜ,
    (coordVarIdeal_compl_mem_minimalPrimes_iff R).mpr
        (_root_.LowerSet.mem_facets_iff.mp S.property)⟩
  invFun P := ⟨{i : ι | (X i : _root_.MvPolynomial ι R) ∉ P.val}, by
    obtain ⟨S, hS, hSP⟩ : P.val ∈ (fun S : Set ι ↦ coordVarIdeal R Sᶜ) '' F.facets :=
      minimalPrimes_stanleyReisnerIdeal R F ▸ P.property
    dsimp only at hSP; have hset : {i : ι | (X i : _root_.MvPolynomial ι R) ∉ P.val} = S := by
      ext i; rw [Set.mem_ofPred_eq, ← hSP, X_mem_coordVarIdeal_iff, Set.mem_compl_iff, not_not]
    exact hset ▸ hS⟩
  left_inv S := Subtype.ext <| Set.ext fun i ↦ by
    rw [Set.mem_ofPred_eq, X_mem_coordVarIdeal_iff, Set.mem_compl_iff, not_not]
  right_inv P := Subtype.ext <| by
    obtain ⟨S, -, hSP⟩ : P.val ∈ (fun S : Set ι ↦ coordVarIdeal R Sᶜ) '' F.facets :=
      minimalPrimes_stanleyReisnerIdeal R F ▸ P.property
    dsimp only at hSP; have hset : {i : ι | (X i : _root_.MvPolynomial ι R) ∉ P.val} = S := by
      ext i; rw [Set.mem_ofPred_eq, ← hSP, X_mem_coordVarIdeal_iff, Set.mem_compl_iff, not_not]
    change coordVarIdeal R {i : ι | (X i : _root_.MvPolynomial ι R) ∉ P.val}ᶜ = P.val
    rw [hset, hSP]

/-- Unfolding formula for `facetsEquivMinimalPrimesOver R F S`. -/
lemma facetsEquivMinimalPrimesOver_def (F : _root_.LowerSet (Set ι)) (S : F.facets) :
    facetsEquivMinimalPrimesOver R F S = ⟨coordVarIdeal R S.valᶜ,
      (coordVarIdeal_compl_mem_minimalPrimes_iff R).mpr
          (_root_.LowerSet.mem_facets_iff.mp S.property)⟩ :=
  (rfl)

/-- Underlying ideal of `facetsEquivMinimalPrimesOver R F S` is `coordVarIdeal R S.1ᶜ`. -/
@[simp, grind =] lemma coe_facetsEquivMinimalPrimesOver_apply (F : _root_.LowerSet (Set ι))
    (S : F.facets) :
    (facetsEquivMinimalPrimesOver R F S : Ideal (_root_.MvPolynomial ι R)) =
      coordVarIdeal R S.valᶜ := (rfl)

/-- Underlying facet of `(facetsEquivMinimalPrimesOver R F).symm P` consists of the indices `i`
with `X i ∉ P.1`. -/
@[simp, grind =] lemma coe_facetsEquivMinimalPrimesOver_symm_apply (F : _root_.LowerSet (Set ι))
    (P : (stanleyReisnerIdeal R F).minimalPrimes) :
    ((facetsEquivMinimalPrimesOver R F).symm P : Set ι) = {i : ι | (X i : _) ∉ P.val} := (rfl)

end DomainPrimes

end MinimalPrimesOver

section MinimalPrimesFaceRing
variable (R : Type*) [CommRing R] {ι : Type*}

private lemma setOf_var_notMem_map_coordVarIdeal_compl [Nontrivial R]
    {F : _root_.LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    {i : ι | stanleyReisnerVar R F i ∉ Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R Sᶜ)} =
      S := by
  ext i; rw [Set.mem_ofPred_eq, ← ker_stanleyReisnerToFace R hS, RingHom.mem_ker]
  by_cases hi : i ∈ S <;> simp [hi, stanleyReisnerToFace_var_mem, stanleyReisnerToFace_var_notMem]

section IsDomain
variable [IsDomain R] [Finite ι]

/-- Over `[Finite ι]` and `[IsDomain R]`, the minimal primes of `StanleyReisnerRing R F` are the
images of `coordVarIdeal R Sᶜ` for `S ∈ F.facets`. -/
theorem minimalPrimes_stanleyReisnerRing (F : _root_.LowerSet (Set ι)) :
    minimalPrimes (StanleyReisnerRing R F) =
      (fun S : Set ι ↦ Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R Sᶜ)) '' F.facets := by
  have hbot : (⊥ : Ideal (StanleyReisnerRing R F)) =
      (⊥ : Ideal (_root_.MvPolynomial ι R)).map (stanleyReisnerMk R F).toRingHom := by simp
  change (⊥ : Ideal (StanleyReisnerRing R F)).minimalPrimes = _
  rw [hbot, Ideal.minimalPrimes_map_of_surjective (stanleyReisnerMk_surjective R F), bot_sup_eq,
    show RingHom.ker (stanleyReisnerMk R F).toRingHom = stanleyReisnerIdeal R F from
      Ideal.ext fun _ ↦ stanleyReisnerMk_eq_zero_iff R,
    minimalPrimes_stanleyReisnerIdeal, Set.image_image]; rfl

/-- Choice-free bijection `F.facets ≃ minimalPrimes (StanleyReisnerRing R F)`. -/
noncomputable def facetsEquivMinimalPrimes (F : _root_.LowerSet (Set ι)) :
    F.facets ≃ minimalPrimes (StanleyReisnerRing R F) where
  toFun S := ⟨Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R S.valᶜ),
    minimalPrimes_stanleyReisnerRing R F ▸ ⟨S.val, S.property, rfl⟩⟩
  invFun Q := ⟨{i : ι | stanleyReisnerVar R F i ∉ Q.val}, by
    obtain ⟨S, hS, hSQ⟩ : Q.val ∈ (fun S : Set ι ↦
        Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R Sᶜ)) '' F.facets :=
      minimalPrimes_stanleyReisnerRing R F ▸ Q.property
    dsimp only at hSQ
    rwa [← hSQ, setOf_var_notMem_map_coordVarIdeal_compl R
      (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp hS)).1]⟩
  left_inv S := Subtype.ext <| by
    exact setOf_var_notMem_map_coordVarIdeal_compl R (S := S.val)
      (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1
  right_inv Q := Subtype.ext <| by
    obtain ⟨S, hS, hSQ⟩ : Q.val ∈ (fun S : Set ι ↦
        Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R Sᶜ)) '' F.facets :=
      minimalPrimes_stanleyReisnerRing R F ▸ Q.property
    dsimp only at hSQ; change Ideal.map (stanleyReisnerMk R F)
      (coordVarIdeal R {i : ι | stanleyReisnerVar R F i ∉ Q.val}ᶜ) = Q.val
    rw [← hSQ, setOf_var_notMem_map_coordVarIdeal_compl R
      (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp hS)).1]

/-- Unfolding formula for `facetsEquivMinimalPrimes R F S`. -/
lemma facetsEquivMinimalPrimes_def (F : _root_.LowerSet (Set ι)) (S : F.facets) :
    facetsEquivMinimalPrimes R F S = ⟨Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R S.valᶜ),
      minimalPrimes_stanleyReisnerRing R F ▸ ⟨S.val, S.property, rfl⟩⟩ := (rfl)

/-- Underlying ideal of `facetsEquivMinimalPrimes R F S` is
`Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R S.1ᶜ)`. -/
@[simp, grind =] lemma coe_facetsEquivMinimalPrimes_apply (F : _root_.LowerSet (Set ι))
    (S : F.facets) :
    (facetsEquivMinimalPrimes R F S : Ideal (StanleyReisnerRing R F)) =
      Ideal.map (stanleyReisnerMk R F) (coordVarIdeal R S.valᶜ) := (rfl)

/-- Underlying facet of `(facetsEquivMinimalPrimes R F).symm Q` consists of the indices `i` with
`stanleyReisnerVar R F i ∉ Q.1`. -/
@[simp, grind =] lemma coe_facetsEquivMinimalPrimes_symm_apply (F : _root_.LowerSet (Set ι))
    (Q : minimalPrimes (StanleyReisnerRing R F)) :
    ((facetsEquivMinimalPrimes R F).symm Q : Set ι) =
      {i : ι | stanleyReisnerVar R F i ∉ Q.val} := (rfl)

/-- Over `[Finite ι]` and `[IsDomain R]`, `StanleyReisnerRing R F` is an integral domain iff `F`
is a principal lower set `LowerSet.Iic S₀`. -/
theorem isDomain_stanleyReisnerRing_iff_exists_eq_Iic {F : _root_.LowerSet (Set ι)} :
    IsDomain (StanleyReisnerRing R F) ↔ ∃ S₀ : Set ι, F = _root_.LowerSet.Iic S₀ := by
  refine ⟨fun _ ↦ ?_, fun ⟨S₀, hF⟩ ↦ ?_⟩
  · rw [← LowerSet.ncard_facets_eq_one_iff_exists_eq_Iic, ← Nat.card_coe_set_eq,
      Nat.card_congr (facetsEquivMinimalPrimes R F), Nat.card_coe_set_eq,
      IsDomain.minimalPrimes_eq_singleton_bot (StanleyReisnerRing R F), Set.ncard_singleton]
  · subst hF; exact ((Ideal.quotientEquivAlgOfEq R (stanleyReisnerIdeal_Iic R S₀)).trans
      (quotientCoordVarIdealComplAlgEquiv R S₀)).toRingEquiv.toMulEquiv.isDomain
      (_root_.MvPolynomial ↥S₀ R)

end IsDomain

end MinimalPrimesFaceRing

end MvPolynomial

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

private noncomputable def minimalPrimesZeroLocusEquiv (A : Type*) [CommSemiring A] :
    minimalPrimes A ≃ irreducibleComponents (PrimeSpectrum A) where
  toFun Q := ⟨PrimeSpectrum.zeroLocus (Q.val : Set A),
    PrimeSpectrum.zeroLocus_minimalPrimes A ▸ ⟨Q.val, Q.property, rfl⟩⟩
  invFun Z := ⟨PrimeSpectrum.vanishingIdeal Z.val,
    PrimeSpectrum.vanishingIdeal_irreducibleComponents A ▸ ⟨Z.val, Z.property, rfl⟩⟩
  left_inv Q := Subtype.ext <| (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _).trans
    (have := Q.property.isPrime; this.radical)
  right_inv Z := Subtype.ext <| (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z.val).trans
    (isClosed_of_mem_irreducibleComponents Z.val Z.property).closure_eq

section IrreducibleComponentsZeroLocus

private noncomputable def homeomorphIrreducibleComponentsEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : irreducibleComponents X ≃ irreducibleComponents Y where
  toFun W := ⟨e '' W.val, by
    have hpre := preimage_mem_irreducibleComponents W.property e.symm.isOpenEmbedding
      (by simpa using W.property.1.nonempty)
    rwa [e.preimage_symm] at hpre⟩
  invFun Z := ⟨e ⁻¹' Z.val, preimage_mem_irreducibleComponents Z.property e.isOpenEmbedding
    (by simpa using Z.property.1.nonempty)⟩
  left_inv W := Subtype.ext (e.preimage_image W.val)
  right_inv Z := Subtype.ext (e.image_preimage Z.val)

private lemma image_preimage_zeroLocus_coordVarIdeal_compl (R : Type*) [CommSemiring R] {ι : Type*}
    {F : _root_.LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    Subtype.val '' (Subtype.val ⁻¹' PrimeSpectrum.zeroLocus
          (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R)) :
        Set (PrimeSpectrum.zeroLocus
          (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R)))) =
      PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R)) := by
  rw [Subtype.image_preimage_coe, Set.inter_eq_right]
  exact PrimeSpectrum.zeroLocus_anti_mono
    (MvPolynomial.stanleyReisnerIdeal_le_coordVarIdeal_compl R hS)

/-- Irreducible components of `PrimeSpectrum.zeroLocus (stanleyReisnerIdeal R F)`. -/
theorem irreducibleComponents_zeroLocus_stanleyReisnerIdeal (R : Type*) [CommRing R] [IsDomain R]
    {ι : Type*} [Finite ι] (F : _root_.LowerSet (Set ι)) :
    irreducibleComponents (PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R))) =
      (fun S : Set ι ↦ Subtype.val ⁻¹' PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R))) '' F.facets := by
  let φ := (_root_.MvPolynomial.stanleyReisnerMk R F).toRingHom
  have hsurj := _root_.MvPolynomial.stanleyReisnerMk_surjective R F
  have hrange : Set.range (PrimeSpectrum.comap φ) =
      PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R)) := by
    rw [range_comap_of_surjective _ φ hsurj]; congr 1; ext
    exact _root_.MvPolynomial.stanleyReisnerMk_eq_zero_iff R
  let e := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ φ
    hsurj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have heq : irreducibleComponents (PrimeSpectrum.zeroLocus
      (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R))) =
      Set.image e ''
        irreducibleComponents (PrimeSpectrum (_root_.MvPolynomial.StanleyReisnerRing R F)) := by
    ext Z; exact ⟨fun hZ ↦ ⟨_, ((homeomorphIrreducibleComponentsEquiv e).symm ⟨Z, hZ⟩).property,
      e.image_preimage Z⟩,
      fun ⟨W, hW, hWZ⟩ ↦ hWZ ▸ (homeomorphIrreducibleComponentsEquiv e ⟨W, hW⟩).property⟩
  rw [heq, ← PrimeSpectrum.zeroLocus_minimalPrimes, MvPolynomial.minimalPrimes_stanleyReisnerRing,
    Set.image_image, Set.image_image]
  refine Set.image_congr fun S _ ↦ Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    have hq' : Ideal.map (_root_.MvPolynomial.stanleyReisnerMk R F)
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ) ≤ q.asIdeal := by
      simpa [PrimeSpectrum.mem_zeroLocus] using hq
    exact Ideal.map_le_iff_le_comap.mp hq'
  · obtain ⟨q, rfl⟩ := e.surjective x; refine ⟨q, ?_, rfl⟩
    have hx' : _root_.MvPolynomial.coordVarIdeal R Sᶜ ≤
        Ideal.comap (_root_.MvPolynomial.stanleyReisnerMk R F) q.asIdeal := hx
    simpa [PrimeSpectrum.mem_zeroLocus] using Ideal.map_le_iff_le_comap.mpr hx'

/-- Choice-free bijection between `F.facets` and the irreducible components of
`PrimeSpectrum.zeroLocus (MvPolynomial.stanleyReisnerIdeal R F)`. -/
noncomputable def facetsEquivIrreducibleComponentsZeroLocus (R : Type*) [CommRing R] [IsDomain R]
    {ι : Type*} [Finite ι] (F : _root_.LowerSet (Set ι)) :
    F.facets ≃ irreducibleComponents (PrimeSpectrum.zeroLocus
      (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R))) where
  toFun S := ⟨Subtype.val ⁻¹' PrimeSpectrum.zeroLocus
      (_root_.MvPolynomial.coordVarIdeal R S.valᶜ : Set (_root_.MvPolynomial ι R)),
    irreducibleComponents_zeroLocus_stanleyReisnerIdeal R F ▸ ⟨S.val, S.property, rfl⟩⟩
  invFun Z := (MvPolynomial.facetsEquivMinimalPrimesOver R F).symm
    ⟨PrimeSpectrum.vanishingIdeal (Subtype.val '' Z.val), by
      have hZmem : Z.val ∈ (fun S : Set ι ↦ Subtype.val ⁻¹' PrimeSpectrum.zeroLocus
          (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R))) ''
          F.facets :=
        irreducibleComponents_zeroLocus_stanleyReisnerIdeal R F ▸ Z.property
      obtain ⟨S, hS, hSZ⟩ := hZmem
      dsimp only at hSZ
      rw [← hSZ, image_preimage_zeroLocus_coordVarIdeal_compl R
        (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp hS)).1,
        PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        (_root_.MvPolynomial.isPrime_coordVarIdeal R Sᶜ).radical]
      exact (MvPolynomial.coordVarIdeal_compl_mem_minimalPrimes_iff R).mpr
        (_root_.LowerSet.mem_facets_iff.mp hS)⟩
  left_inv S := (Equiv.symm_apply_eq (MvPolynomial.facetsEquivMinimalPrimesOver R F)).mpr <|
    Subtype.ext <| by
      change PrimeSpectrum.vanishingIdeal _ = _root_.MvPolynomial.coordVarIdeal R S.valᶜ
      rw [image_preimage_zeroLocus_coordVarIdeal_compl R
        (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1,
        PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        (_root_.MvPolynomial.isPrime_coordVarIdeal R S.valᶜ).radical]
  right_inv Z := Subtype.ext <| by
    have hZmem : Z.val ∈ (fun S : Set ι ↦ Subtype.val ⁻¹' PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R))) ''
        F.facets :=
      irreducibleComponents_zeroLocus_stanleyReisnerIdeal R F ▸ Z.property
    obtain ⟨S, hS, hSZ⟩ := hZmem
    dsimp only at hSZ
    have hv : PrimeSpectrum.vanishingIdeal (Subtype.val '' Z.val) =
        _root_.MvPolynomial.coordVarIdeal R Sᶜ := by
      rw [← hSZ, image_preimage_zeroLocus_coordVarIdeal_compl R
        (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp hS)).1,
        PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        (_root_.MvPolynomial.isPrime_coordVarIdeal R Sᶜ).radical]
    let P : (_root_.MvPolynomial.stanleyReisnerIdeal R F).minimalPrimes :=
      ⟨_, hv ▸ (MvPolynomial.coordVarIdeal_compl_mem_minimalPrimes_iff R).mpr
        (_root_.LowerSet.mem_facets_iff.mp hS)⟩
    have hcoe := congrArg Subtype.val
      ((MvPolynomial.facetsEquivMinimalPrimesOver R F).apply_symm_apply P)
    change Subtype.val ⁻¹' PrimeSpectrum.zeroLocus (_root_.MvPolynomial.coordVarIdeal R
      ((MvPolynomial.facetsEquivMinimalPrimesOver R F).symm P : Set ι)ᶜ : Set _) = Z.val
    rw [show _root_.MvPolynomial.coordVarIdeal R
      ((MvPolynomial.facetsEquivMinimalPrimesOver R F).symm P : Set ι)ᶜ = P.val from hcoe,
      show P.val = _root_.MvPolynomial.coordVarIdeal R Sᶜ from hv, hSZ]

/-- Unfolding formula for `facetsEquivIrreducibleComponentsZeroLocus R F S`. -/
lemma facetsEquivIrreducibleComponentsZeroLocus_def (R : Type*) [CommRing R] [IsDomain R]
    {ι : Type*} [Finite ι] (F : _root_.LowerSet (Set ι)) (S : F.facets) :
    facetsEquivIrreducibleComponentsZeroLocus R F S = ⟨Subtype.val ⁻¹' PrimeSpectrum.zeroLocus
      (_root_.MvPolynomial.coordVarIdeal R S.valᶜ : Set (_root_.MvPolynomial ι R)),
      irreducibleComponents_zeroLocus_stanleyReisnerIdeal R F ▸ ⟨S.val, S.property, rfl⟩⟩ := (rfl)

/-- Underlying set of `facetsEquivIrreducibleComponentsZeroLocus R F S` is the subtype preimage
of `PrimeSpectrum.zeroLocus (MvPolynomial.coordVarIdeal R S.1ᶜ)`. -/
@[simp, grind =] lemma coe_facetsEquivIrreducibleComponentsZeroLocus_apply (R : Type*) [CommRing R]
    [IsDomain R] {ι : Type*} [Finite ι] (F : _root_.LowerSet (Set ι)) (S : F.facets) :
    (facetsEquivIrreducibleComponentsZeroLocus R F S : Set (PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R)))) =
      Subtype.val ⁻¹' PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R S.valᶜ : Set (_root_.MvPolynomial ι R)) := (rfl)

/-- Underlying facet of `(facetsEquivIrreducibleComponentsZeroLocus R F).symm Z` consists of
indices `i` with `MvPolynomial.X i ∉ PrimeSpectrum.vanishingIdeal (Subtype.val '' Z.1)`. -/
@[simp, grind =] lemma coe_facetsEquivIrreducibleComponentsZeroLocus_symm_apply (R : Type*)
    [CommRing R] [IsDomain R] {ι : Type*} [Finite ι] (F : _root_.LowerSet (Set ι))
    (Z : irreducibleComponents (PrimeSpectrum.zeroLocus
      (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R)))) :
    ((facetsEquivIrreducibleComponentsZeroLocus R F).symm Z : Set ι) =
      {i : ι | (_root_.MvPolynomial.X i : _) ∉ PrimeSpectrum.vanishingIdeal
          (Subtype.val '' Z.val)} :=
  MvPolynomial.coe_facetsEquivMinimalPrimesOver_symm_apply R F _

end IrreducibleComponentsZeroLocus

section IrreducibleComponentsScheme
variable (R : Type (max u v)) [CommRing R] [IsDomain R] {ι : Type v}

/-- Over `[IsDomain R]`, `stanleyReisnerScheme R F` is irreducible iff it is integral. -/
theorem irreducibleSpace_stanleyReisnerScheme_iff_isIntegral {F : _root_.LowerSet (Set ι)} :
    IrreducibleSpace (stanleyReisnerScheme R F) ↔ IsIntegral (stanleyReisnerScheme R F) :=
  ⟨fun _ ↦ isIntegral_of_irreducibleSpace_of_isReduced (stanleyReisnerScheme R F),
    fun _ ↦ irreducibleSpace_of_isIntegral (stanleyReisnerScheme R F)⟩

variable [Finite ι]

/-- Over `[Finite ι]` and `[IsDomain R]`, the irreducible components of `stanleyReisnerScheme R F`
are the face coordinate subspaces indexed by `S : F.facets`. -/
theorem irreducibleComponents_stanleyReisnerScheme (F : _root_.LowerSet (Set ι)) :
    irreducibleComponents (stanleyReisnerScheme R F) = Set.range fun S : F.facets ↦
      Set.range (stanleyReisnerFaceι R
        (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1) := by
  change irreducibleComponents (PrimeSpectrum (_root_.MvPolynomial.StanleyReisnerRing R F)) = _
  rw [← PrimeSpectrum.zeroLocus_minimalPrimes, MvPolynomial.minimalPrimes_stanleyReisnerRing,
    Set.image_image]
  ext Z; exact ⟨fun ⟨S, hS, hZ⟩ ↦ ⟨⟨S, hS⟩, (range_stanleyReisnerFaceι R
    (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp hS)).1).trans hZ⟩,
    fun ⟨S, hZ⟩ ↦ ⟨S.val, S.property, (range_stanleyReisnerFaceι R
      (_root_.LowerSet.isFacet_iff.mp
          (_root_.LowerSet.mem_facets_iff.mp S.property)).1).symm.trans hZ⟩⟩

/-- For every facet `S` of `F`, `Set.range (stanleyReisnerFaceι R _)` is an irreducible
component. -/
theorem range_stanleyReisnerFaceι_mem_irreducibleComponents {F : _root_.LowerSet (Set ι)}
    {S : Set ι} (hS : F.IsFacet S) :
    Set.range (stanleyReisnerFaceι R (_root_.LowerSet.isFacet_iff.mp hS).1) ∈
      irreducibleComponents (stanleyReisnerScheme R F) := by
  rw [irreducibleComponents_stanleyReisnerScheme]
  exact ⟨⟨S, _root_.LowerSet.mem_facets_iff.mpr hS⟩, rfl⟩

/-- Choice-free bijection `F.facets ≃ irreducibleComponents (stanleyReisnerScheme R F)`. -/
noncomputable def facetsEquivIrreducibleComponents (F : _root_.LowerSet (Set ι)) :
    F.facets ≃ irreducibleComponents (stanleyReisnerScheme R F) where
  toFun S := ⟨Set.range (stanleyReisnerFaceι R
      (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1),
    range_stanleyReisnerFaceι_mem_irreducibleComponents R
        (_root_.LowerSet.mem_facets_iff.mp S.property)⟩
  invFun Z := (MvPolynomial.facetsEquivMinimalPrimes R F).symm
    ((minimalPrimesZeroLocusEquiv (_root_.MvPolynomial.StanleyReisnerRing R F)).symm Z)
  left_inv S := (Equiv.symm_apply_eq (MvPolynomial.facetsEquivMinimalPrimes R F)).mpr <|
    (Equiv.symm_apply_eq (minimalPrimesZeroLocusEquiv _)).mpr <| Subtype.ext <|
      range_stanleyReisnerFaceι R
        (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1
  right_inv Z := Subtype.ext <| by
    let Z' := (minimalPrimesZeroLocusEquiv (_root_.MvPolynomial.StanleyReisnerRing R F)).symm Z
    let S := (MvPolynomial.facetsEquivMinimalPrimes R F).symm Z'
    have hr := range_stanleyReisnerFaceι R
      (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1
    have hcoe : Ideal.map (_root_.MvPolynomial.stanleyReisnerMk R F)
        (_root_.MvPolynomial.coordVarIdeal R S.valᶜ) = Z'.val :=
      congrArg Subtype.val ((MvPolynomial.facetsEquivMinimalPrimes R F).apply_symm_apply _)
    have hz : PrimeSpectrum.zeroLocus
        (Z'.val : Set (_root_.MvPolynomial.StanleyReisnerRing R F)) = Z.val :=
      congrArg Subtype.val ((minimalPrimesZeroLocusEquiv _).apply_symm_apply Z)
    rw [hcoe] at hr; exact hr.trans hz

/-- Unfolding formula for `facetsEquivIrreducibleComponents R F S`. -/
lemma facetsEquivIrreducibleComponents_def (F : _root_.LowerSet (Set ι)) (S : F.facets) :
    facetsEquivIrreducibleComponents R F S = ⟨Set.range (stanleyReisnerFaceι R
      (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1),
      range_stanleyReisnerFaceι_mem_irreducibleComponents R
        (_root_.LowerSet.mem_facets_iff.mp S.property)⟩ := (rfl)

/-- Underlying set of `facetsEquivIrreducibleComponents R F S` is the image of
`stanleyReisnerFaceι` for the facet `S`. -/
@[simp, grind =] lemma coe_facetsEquivIrreducibleComponents_apply (F : _root_.LowerSet (Set ι))
    (S : F.facets) :
    (facetsEquivIrreducibleComponents R F S : Set (stanleyReisnerScheme R F)) =
      Set.range (stanleyReisnerFaceι R
        (_root_.LowerSet.isFacet_iff.mp (_root_.LowerSet.mem_facets_iff.mp S.property)).1) := (rfl)

/-- Underlying facet of `(facetsEquivIrreducibleComponents R F).symm Z` consists of the indices
`i` with `stanleyReisnerVar R F i` outside `PrimeSpectrum.vanishingIdeal Z.1`. -/
@[simp, grind =] lemma coe_facetsEquivIrreducibleComponents_symm_apply
    (F : _root_.LowerSet (Set ι)) (Z : irreducibleComponents (stanleyReisnerScheme R F)) :
    ((facetsEquivIrreducibleComponents R F).symm Z : Set ι) = {i : ι |
      _root_.MvPolynomial.stanleyReisnerVar R F i ∉ PrimeSpectrum.vanishingIdeal
        (Z.val : Set (PrimeSpectrum (_root_.MvPolynomial.StanleyReisnerRing R F)))} :=
  MvPolynomial.coe_facetsEquivMinimalPrimes_symm_apply R F _

/-- Four-way equivalence for integrality and irreducibility of `stanleyReisnerScheme R F` over an
integral domain `R` and `[Finite ι]`. -/
theorem isIntegral_stanleyReisnerScheme_tfae (F : _root_.LowerSet (Set ι)) :
    List.TFAE [IrreducibleSpace (stanleyReisnerScheme R F), IsIntegral (stanleyReisnerScheme R F),
      IsDomain (_root_.MvPolynomial.StanleyReisnerRing R F),
      ∃ S₀ : Set ι, F = _root_.LowerSet.Iic S₀] := by
  tfae_have 1 → 2 := fun _ ↦ isIntegral_of_irreducibleSpace_of_isReduced (stanleyReisnerScheme R F)
  tfae_have 2 → 1 := fun _ ↦ irreducibleSpace_of_isIntegral (stanleyReisnerScheme R F)
  tfae_have 2 ↔ 3 := by rw [stanleyReisnerScheme_def, affine_isIntegral_iff]
  tfae_have 3 ↔ 4 := MvPolynomial.isDomain_stanleyReisnerRing_iff_exists_eq_Iic R
  tfae_finish

/-- Over `[Finite ι]` and `[IsDomain R]`, `stanleyReisnerScheme R F` is integral iff
`F = LowerSet.Iic S₀`. -/
theorem isIntegral_stanleyReisnerScheme_iff_exists_eq_Iic {F : _root_.LowerSet (Set ι)} :
    IsIntegral (stanleyReisnerScheme R F) ↔ ∃ S₀ : Set ι, F = _root_.LowerSet.Iic S₀ := by
  rw [stanleyReisnerScheme_def, affine_isIntegral_iff,
    MvPolynomial.isDomain_stanleyReisnerRing_iff_exists_eq_Iic]

/-- Over `[Finite ι]` and `[IsDomain R]`, `stanleyReisnerScheme R F` is integral iff `F` has one
facet. -/
theorem isIntegral_stanleyReisnerScheme_iff_ncard_facets_eq_one {F : _root_.LowerSet (Set ι)} :
    IsIntegral (stanleyReisnerScheme R F) ↔ F.facets.ncard = 1 := by
  rw [isIntegral_stanleyReisnerScheme_iff_exists_eq_Iic,
    LowerSet.ncard_facets_eq_one_iff_exists_eq_Iic]

end IrreducibleComponentsScheme

end AlgebraicGeometry

end PaperLib

end
