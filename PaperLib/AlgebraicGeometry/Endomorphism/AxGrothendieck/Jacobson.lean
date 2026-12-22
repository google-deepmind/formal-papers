module

public import PaperLib.RingTheory.Spectrum.Maximal
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.Int
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Affine
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.DominantPart
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.Jacobson.FiniteType
import TauCeti.Topology.Constructible.Jacobson

/-!
# Ax–Grothendieck Theorem over Noetherian Jacobson Rings with Finite Residue Fields

This module proves Jacobson permanence and residue-field finiteness for maximal ideals of `ℤ` and
finite-type algebras over Jacobson rings with finite residue fields, together with the
scheme-theoretic Ax–Grothendieck theorem over Noetherian Jacobson base rings whose maximal ideals
have finite residue fields (in particular `ℤ`, `ULift ℤ`, and any finite-type `ℤ`-algebra): any
`R`-endomorphism of a finite-type `R`-scheme injective on `closedPoints X` is surjective on all
scheme points and bijective on `closedPoints X`.

## Main declarations

- `Int.finite_quotient_of_isMaximal`, `Ideal.finite_quotient_of_finiteType` (building on
  `Int.instIsJacobsonRing` from `PaperLib.RingTheory.Spectrum.Maximal`)
- `AlgebraicGeometry.surjective_and_bijOn_closedPoints_of_injOn_closedPoints`
- `AlgebraicGeometry.surjective_of_injOn_closedPoints_over_int`
- `AlgebraicGeometry.surjective_of_injOn_closedPoints_over_uliftInt`
- `AlgebraicGeometry.surjective_of_injOn_closedPoints_of_finiteType_int`

## References

* Nicholas Touikan, Ashot Minasyan, *On the proofs of Leighton's Graph Covering Theorem, a
  notion dual to commensurability, and normal virtual retracts*, arXiv:2507.01839 (2025) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped Polynomial

universe u

/-! ### 1. Jacobson Permanence and Finite Residue Fields over `ℤ` -/

namespace Int
/-- Every maximal ideal $\mathfrak{m} \subseteq \mathbb{Z}$ has a finite residue field
$\mathbb{Z} / \mathfrak{m}$. -/
theorem finite_quotient_of_isMaximal (𝔪 : Ideal ℤ) [h𝔪 : 𝔪.IsMaximal] : Finite (ℤ ⧸ 𝔪) := by
  have hne : 𝔪 ≠ ⊥ := by
    rintro rfl
    let _ : Field (ℤ ⧸ (⊥ : Ideal ℤ)) := Ideal.Quotient.field ⊥
    have hbij : Function.Bijective (Ideal.Quotient.mk (⊥ : Ideal ℤ)) :=
      ⟨fun a b h ↦ sub_eq_zero.mp <| Ideal.mem_bot.mp <|
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, h, sub_self]),
        Ideal.Quotient.mk_surjective⟩
    obtain ⟨u, hu⟩ : IsUnit (Ideal.Quotient.mk (⊥ : Ideal ℤ) 2) :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ absurd (hbij.1 (h0.trans (map_zero _).symm)) (by omega)
    obtain ⟨z, hz⟩ := hbij.2 ↑u⁻¹
    have hmul : (2 : ℤ) * z = 1 := hbij.1 (by rw [map_mul, hz, ← hu, Units.mul_inv, map_one])
    omega
  obtain ⟨x, hx𝔪, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : NeZero x.natAbs := ⟨Int.natAbs_ne_zero.mpr hx0⟩
  have : Finite (ℤ ⧸ Ideal.span {x}) :=
    Finite.of_equiv _ (Int.quotientSpanEquivZMod x).symm.toEquiv
  exact Finite.of_surjective
    (Ideal.quotientMap 𝔪 (.id ℤ) ((Ideal.span_singleton_le_iff_mem 𝔪).mpr hx𝔪))
    (Ideal.quotientMap_surjective Function.surjective_id)
end Int

namespace Ideal
/-- If $R$ is a Jacobson commutative ring whose maximal ideals all have finite residue fields and
$A$ is a commutative $R$-algebra of finite type, then $A$ is Jacobson
(`isJacobsonRing_of_finiteType`) and every maximal ideal $\mathfrak{q} \subseteq A$ has a finite
residue field $A / \mathfrak{q}$. -/
theorem finite_quotient_of_finiteType {R A : Type*} [CommRing R] [IsJacobsonRing R]
    (hfin : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Finite (R ⧸ 𝔪))
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (𝔮 : Ideal A) [𝔮.IsMaximal] :
    Finite (A ⧸ 𝔮) := by
  let 𝔪 : Ideal R := 𝔮.under R
  have : 𝔪.IsMaximal := Ideal.isMaximal_under_of_finiteType R 𝔮
  have : Finite (R ⧸ 𝔪) := hfin 𝔪
  let _ : Field (A ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  have : Module.Finite R (A ⧸ 𝔮) := finite_of_finite_type_of_isJacobsonRing R (A ⧸ 𝔮)
  let φ : R ⧸ 𝔪 →+* A ⧸ 𝔮 := Ideal.Quotient.lift 𝔪 (algebraMap R (A ⧸ 𝔮)) fun r hr ↦ by
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ 𝔮), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]; exact hr
  let _ : Algebra (R ⧸ 𝔪) (A ⧸ 𝔮) := φ.toAlgebra
  have : IsScalarTower R (R ⧸ 𝔪) (A ⧸ 𝔮) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (R ⧸ 𝔪) (A ⧸ 𝔮) := .of_restrictScalars_finite R (R ⧸ 𝔪) (A ⧸ 𝔮)
  exact Module.finite_of_finite (R ⧸ 𝔪)
end Ideal

namespace AlgebraicGeometry

/-! ### 2. Noetherian Jacobson Base Rings with Finite Residue Fields -/

section JacobsonFiniteResidueFields
private lemma finite_primeSpectrum_of_finiteType_field_natCard_le
    {F B : Type u} [Field F] [Finite F] [CommRing B] [Algebra F B] [Algebra.FiniteType F B]
    (M : ℕ) :
    {q : PrimeSpectrum B | q.asIdeal.IsMaximal ∧ Nat.card (B ⧸ q.asIdeal) ≤ M}.Finite := by
  classical
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType F B›
  let PF : F[X] := ∏ c ∈ Finset.Icc 2 M, (Polynomial.X ^ c - Polynomial.X : F[X])
  have hPF_monic : PF.Monic := Polynomial.monic_prod_of_monic _ _ fun c hc ↦
    Polynomial.monic_X_pow_sub
      (by rw [Polynomial.degree_X]; exact Nat.one_lt_cast.mpr (Finset.mem_Icc.mp hc).1)
  let J : Ideal B :=
    Ideal.span (Set.range fun i : Fin n ↦ Polynomial.aeval (φ (MvPolynomial.X i)) PF)
  have hgen_int (i : Fin n) : _root_.IsIntegral F (Ideal.Quotient.mk J (φ (MvPolynomial.X i))) := by
    refine ⟨PF, hPF_monic, ?_⟩
    change Polynomial.aeval (Ideal.Quotient.mkₐ F J (φ (MvPolynomial.X i))) PF = 0
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hadj_top : Algebra.adjoin F
      (Set.range fun i : Fin n ↦ Ideal.Quotient.mk J (φ (MvPolynomial.X i))) = ⊤ := by
    rw [eq_top_iff]; rintro x -
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨Q, rfl⟩ := hφ b
    induction Q using MvPolynomial.induction_on with
    | C r =>
      change Ideal.Quotient.mk J (φ (algebraMap F _ r)) ∈ _
      rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add, map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have : Module.Finite F (B ⧸ J) := by
    have hfg := fg_adjoin_of_finite (Set.finite_range _) (by rintro _ ⟨i, rfl⟩; exact hgen_int i)
    rw [hadj_top, Algebra.top_toSubmodule] at hfg; exact ⟨hfg⟩
  have : Finite (B ⧸ J) := Module.finite_of_finite F
  have : Finite (PrimeSpectrum (B ⧸ J)) :=
    Finite.of_injective (fun q : PrimeSpectrum (B ⧸ J) ↦ (q.asIdeal : Set (B ⧸ J)))
      fun _ _ h ↦ PrimeSpectrum.ext (SetLike.coe_injective h)
  refine (Set.finite_range (PrimeSpectrum.comap (Ideal.Quotient.mk J))).subset ?_
  rintro q ⟨hq_max, hq_card⟩
  let _ : Field (B ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  have : Module.Finite F (B ⧸ q.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing F (B ⧸ q.asIdeal)
  have : Finite (B ⧸ q.asIdeal) := Module.finite_of_finite F
  cases nonempty_fintype (B ⧸ q.asIdeal)
  have hJq : J ≤ q.asIdeal := Ideal.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; dsimp only
    change Polynomial.aeval (φ (MvPolynomial.X i)) PF ∈ q.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk F,
      ← Polynomial.aeval_algHom_apply]
    have heq : Polynomial.aeval (Ideal.Quotient.mkₐ F q.asIdeal (φ (MvPolynomial.X i))) PF =
        Polynomial.eval (Ideal.Quotient.mkₐ F q.asIdeal (φ (MvPolynomial.X i)))
          (∏ c ∈ Finset.Icc 2 M, (Polynomial.X ^ c - Polynomial.X : (B ⧸ q.asIdeal)[X])) := by
      simp [PF, Polynomial.eval_prod]
    rw [heq, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨Fintype.one_lt_card (α := B ⧸ q.asIdeal),
      by rwa [← Nat.card_eq_fintype_card]⟩) ?_
    simp [FiniteField.pow_card]
  exact ⟨⟨q.asIdeal.map (Ideal.Quotient.mk J), Ideal.isPrime_map_quotientMk_of_isPrime hJq⟩,
    PrimeSpectrum.ext (Ideal.comap_map_mk hJq)⟩

private lemma residueField_open_chart_equiv {A : Type u} [CommRing A] {X : Scheme.{u}}
    (g : Spec (.of A) ⟶ X) [IsOpenImmersion g] (u : Spec (.of A)) [u.asIdeal.IsMaximal] :
    Nonempty ((A ⧸ u.asIdeal) ≃ X.residueField (g u)) :=
  ⟨((Equiv.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField u.asIdeal)).trans
    (Scheme.Spec.residueFieldIso (.of A) u).commRingCatIsoToRingEquiv.toEquiv.symm).trans
    (Equiv.ofBijective (g.residueFieldMap u).hom
      ((g.residueDegree_eq_one_iff u).mp
        (g.residueDegree_eq_one_of_surjectiveOnStalks u))).symm⟩

private lemma isMaximal_of_openImmersion_closedPoint {A : Type u} [CommRing A] {X : Scheme.{u}}
    (g : Spec (.of A) ⟶ X) [IsOpenImmersion g] {u : Spec (.of A)} (hx : g u ∈ closedPoints X) :
    u.asIdeal.IsMaximal := by
  have hcl : IsClosed ({u} : Set (Spec (.of A))) := by
    have hpre : g ⁻¹' {g u} = {u} := Set.ext fun z ↦
      ⟨fun hz ↦ g.isOpenEmbedding.injective hz, fun hz ↦ congrArg g hz⟩
    rw [← hpre]; exact (mem_closedPoints_iff.mp hx).preimage g.continuous
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal u).mp hcl

private lemma finite_residueField_of_closedPoint_over_jacobson
    {R : Type u} [CommRing R] [IsJacobsonRing R]
    (hfin : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Finite (R ⧸ 𝔪))
    {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [LocallyOfFiniteType π]
    {x : X} (hx : x ∈ closedPoints X) : Finite (X.residueField x) := by
  obtain ⟨RC, g, _, u, φ, _, rfl, hft⟩ := π.exists_isOpenImmersion_finiteType x
  let A : Type u := RC; let _ : CommRing A := inferInstanceAs (CommRing RC)
  let _ : Algebra R A := φ.hom.toAlgebra; have : Algebra.FiniteType R A := hft
  have : u.asIdeal.IsMaximal := isMaximal_of_openImmersion_closedPoint g hx
  have : Finite (A ⧸ u.asIdeal) := Ideal.finite_quotient_of_finiteType hfin u.asIdeal
  obtain ⟨e⟩ := residueField_open_chart_equiv g u
  exact Finite.of_equiv (A ⧸ u.asIdeal) e

private lemma finite_fiber_closedPoints_natCard_le
    {R : Type u} [CommRing R]
    (hfin : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Finite (R ⧸ 𝔪))
    {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [LocallyOfFiniteType π] [CompactSpace X]
    (s : Spec (.of R)) (hs : s ∈ closedPoints (Spec (.of R))) (M : ℕ) :
    {x : X | x ∈ closedPoints X ∧ π x = s ∧ Nat.card (X.residueField x) ≤ M}.Finite := by
  classical
  have : s.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mp (mem_closedPoints_iff.mp hs)
  have : Finite (R ⧸ s.asIdeal) := hfin s.asIdeal
  let _ : Field (R ⧸ s.asIdeal) := Ideal.Quotient.field s.asIdeal
  choose RC g _ y φ hφ hgy hft using π.exists_isOpenImmersion_finiteType
  obtain ⟨t_cov, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Set.range (g x)) (fun x ↦ (g x).isOpenEmbedding.isOpen_range)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, y x, hgy x⟩)
  let E : Set X := {x : X | x ∈ closedPoints X ∧ π x = s ∧ Nat.card (X.residueField x) ≤ M}
  have hpiece (z : X) : (Set.range (g z) ∩ E).Finite := by
    let A : Type u := RC z; let _ : CommRing A := inferInstanceAs (CommRing (RC z))
    let _ : Algebra R A := (φ z).hom.toAlgebra; have : Algebra.FiniteType R A := hft z
    let B := A ⧸ Ideal.map (algebraMap R A) s.asIdeal
    let bAlg : R ⧸ s.asIdeal →+* B :=
      Ideal.Quotient.lift s.asIdeal (algebraMap R B) fun r hr ↦ by
        rw [IsScalarTower.algebraMap_apply R A B, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem (algebraMap R A) hr
    let _ : Algebra (R ⧸ s.asIdeal) B := bAlg.toAlgebra
    have : IsScalarTower R (R ⧸ s.asIdeal) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.FiniteType (R ⧸ s.asIdeal) B := .of_restrictScalars_finiteType R _ _
    let mkB : A →+* B := Ideal.Quotient.mk (Ideal.map (algebraMap R A) s.asIdeal)
    refine (((finite_primeSpectrum_of_finiteType_field_natCard_le
      (F := R ⧸ s.asIdeal) (B := B) M).image (PrimeSpectrum.comap mkB)).image (g z)).subset ?_
    rintro x ⟨⟨u, rfl⟩, hx_cl, hx_s, hx_card⟩
    have hu_max : u.asIdeal.IsMaximal := isMaximal_of_openImmersion_closedPoint (g z) hx_cl
    have hmap_le : Ideal.map (algebraMap R A) s.asIdeal ≤ u.asIdeal :=
      Ideal.map_le_iff_le_comap.mpr
        (congrArg PrimeSpectrum.asIdeal
          (by rw [hφ z, Scheme.Hom.comp_apply, hx_s] : Spec.map (φ z) u = s)).ge
    let q : PrimeSpectrum B :=
      ⟨u.asIdeal.map mkB, Ideal.isPrime_map_quotientMk_of_isPrime hmap_le⟩
    have hq_max : q.asIdeal.IsMaximal :=
      (Ideal.map_eq_top_or_isMaximal_of_surjective mkB Ideal.Quotient.mk_surjective
        hu_max).resolve_left q.isPrime.ne_top
    obtain ⟨e⟩ := residueField_open_chart_equiv (g z) u
    have hcard_eq : Nat.card (B ⧸ q.asIdeal) = Nat.card (X.residueField (g z u)) :=
      (Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hmap_le).toEquiv).trans (Nat.card_congr e)
    exact ⟨u, ⟨q, ⟨hq_max, hcard_eq.trans_le hx_card⟩,
      PrimeSpectrum.ext (Ideal.comap_map_mk hmap_le)⟩, rfl⟩
  refine (t_cov.finite_toSet.biUnion fun z _ ↦ hpiece z).subset fun x hx ↦ ?_
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (ht_cov (Set.mem_univ x))
  obtain ⟨hz_t, hxz⟩ := Set.mem_iUnion.mp hz; exact Set.mem_biUnion hz_t ⟨hxz, hx⟩

/-- **Scheme-theoretic Ax–Grothendieck theorem over Noetherian Jacobson rings**: let $R$ be a
Noetherian Jacobson commutative ring whose maximal ideals all have finite residue fields, let
$\pi : X \to \mathrm{Spec}(R)$ be a quasi-compact morphism locally of finite type
(`[LocallyOfFiniteType π] [CompactSpace X]`), and let $f : X \to X$ be an $R$-endomorphism
($f \gg \pi = \pi$). If $f$ is injective on $\mathrm{closedPoints}(X)$, then $f$ is surjective on
all scheme points of $X$ and restricts to a bijection from $\mathrm{closedPoints}(X)$ onto
itself. -/
theorem surjective_and_bijOn_closedPoints_of_injOn_closedPoints
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsJacobsonRing R]
    (hfin : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Finite (R ⧸ 𝔪))
    {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [LocallyOfFiniteType π] [CompactSpace X]
    {f : X ⟶ X} (hf : f ≫ π = π) (hinj : (closedPoints X).InjOn f) :
    Function.Surjective f ∧ Set.BijOn f (closedPoints X) (closedPoints X) := by
  let _ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace π
  let _ : IsLocallyNoetherian (Spec (.of R)) :=
    (isLocallyNoetherian_Spec (R := .of R)).mpr inferInstance
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsNoetherian X := {}
  have : LocallyOfFiniteType (f ≫ π) := hf.symm ▸ inferInstance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  have hmaps_cl : Set.MapsTo f (closedPoints X) (closedPoints X) :=
    fun _ hx ↦ f.closedPoints_subset_preimage_closedPoints hx
  have hsurj_cl : Set.SurjOn f (closedPoints X) (closedPoints X) := by
    intro x₀ hx₀
    let E : Set X := {x : X | x ∈ closedPoints X ∧ π x = π x₀ ∧
      Nat.card (X.residueField x) ≤ Nat.card (X.residueField x₀)}
    have hE_fin : E.Finite := finite_fiber_closedPoints_natCard_le hfin π (π x₀)
      (π.closedPoints_subset_preimage_closedPoints hx₀) _
    have hE_maps : Set.MapsTo f E E := fun x ⟨hx_cl, hx_s, hx_card⟩ ↦ by
      have : Finite (X.residueField x) :=
        finite_residueField_of_closedPoint_over_jacobson hfin π hx_cl
      exact ⟨hmaps_cl hx_cl, by rw [← Scheme.Hom.comp_apply, hf, hx_s],
        (Nat.card_le_card_of_injective (f.residueFieldMap x).hom
          (RingHom.injective _)).trans hx_card⟩
    let _ : Fintype E := hE_fin.fintype
    have hfE_surj : Function.Surjective (hE_maps.restrict f E E) :=
      Finite.injective_iff_surjective.mp fun a b hab ↦
        Subtype.ext (hinj a.property.1 b.property.1 (congrArg Subtype.val hab))
    obtain ⟨⟨w, hwE⟩, hw_eq⟩ := hfE_surj ⟨x₀, hx₀, rfl, le_rfl⟩
    exact ⟨w, hwE.1, congrArg Subtype.val hw_eq⟩
  have hrange_constr : IsConstructible (Set.range f) := by
    simpa using f.isConstructible_image IsConstructible.univ
  have huniv_sub : (Set.univ : Set X) ⊆ Set.range f := by
    rw [IsConstructible.univ.subset_iff_inter_closedPoints_subset hrange_constr]
    rintro x ⟨-, hx_cl⟩; obtain ⟨w, -, rfl⟩ := hsurj_cl hx_cl; exact ⟨⟨w, rfl⟩, hx_cl⟩
  exact ⟨fun x ↦ huniv_sub (Set.mem_univ x), ⟨hmaps_cl, hinj, hsurj_cl⟩⟩

/-- For any finite-type scheme $\pi : X \to \mathrm{Spec}(\mathbb{Z})$ in `Scheme.{0}`, any
$\mathbb{Z}$-endomorphism injective on closed points is surjective on all scheme points and
bijective on closed points. -/
theorem surjective_of_injOn_closedPoints_over_int
    {X : Scheme.{0}} (π : X ⟶ Spec (.of ℤ)) [LocallyOfFiniteType π] [CompactSpace X]
    {f : X ⟶ X} (hf : f ≫ π = π) (hinj : (closedPoints X).InjOn f) :
    Function.Surjective f ∧ Set.BijOn f (closedPoints X) (closedPoints X) :=
  surjective_and_bijOn_closedPoints_of_injOn_closedPoints
    Int.finite_quotient_of_isMaximal π hf hinj

/-- Universe-polymorphic Ax–Grothendieck over $\mathrm{Spec}(\mathrm{ULift}(\mathbb{Z}))$ in
`Scheme.{u}`: any $\mathrm{ULift}(\mathbb{Z})$-endomorphism of a finite-type scheme injective on
closed points is surjective on all scheme points and bijective on closed points. -/
theorem surjective_of_injOn_closedPoints_over_uliftInt
    {X : Scheme.{u}} (π : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType π] [CompactSpace X]
    {f : X ⟶ X} (hf : f ≫ π = π) (hinj : (closedPoints X).InjOn f) :
    Function.Surjective f ∧ Set.BijOn f (closedPoints X) (closedPoints X) := by
  let e : ULift.{u} ℤ ≃+* ℤ := Equiv.ulift.{u, 0}.ringEquiv
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ e.symm
  have : IsJacobsonRing (ULift.{u} ℤ) := (isJacobsonRing_iso e.symm).mp inferInstance
  have hfin : ∀ (𝔪 : Ideal (ULift.{u} ℤ)) [𝔪.IsMaximal], Finite (ULift.{u} ℤ ⧸ 𝔪) := fun 𝔪 _ ↦ by
    let 𝔪₀ : Ideal ℤ := 𝔪.comap e.symm.toRingHom
    have : 𝔪₀.IsMaximal := Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective
    have : Finite (ℤ ⧸ 𝔪₀) := Int.finite_quotient_of_isMaximal 𝔪₀
    exact Finite.of_equiv (ℤ ⧸ 𝔪₀)
      (Ideal.quotientEquiv 𝔪₀ 𝔪 e.symm
        (Ideal.map_comap_of_surjective e.symm.toRingHom e.symm.surjective 𝔪).symm).toEquiv
  exact surjective_and_bijOn_closedPoints_of_injOn_closedPoints hfin π hf hinj

/-- Over $\mathrm{Spec}(A)$ for any finitely generated $\mathbb{Z}$-algebra $A$
(`[CommRing A] [Algebra ℤ A] [Algebra.FiniteType ℤ A]`), any $A$-endomorphism of a finite-type
$A$-scheme injective on closed points is surjective on all scheme points and bijective on closed
points. -/
theorem surjective_of_injOn_closedPoints_of_finiteType_int
    {A : Type u} [CommRing A] [Algebra ℤ A] [Algebra.FiniteType ℤ A]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) [LocallyOfFiniteType π] [CompactSpace X]
    {f : X ⟶ X} (hf : f ≫ π = π) (hinj : (closedPoints X).InjOn f) :
    Function.Surjective f ∧ Set.BijOn f (closedPoints X) (closedPoints X) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ) (B := A)
  exact surjective_and_bijOn_closedPoints_of_injOn_closedPoints
    (fun 𝔪 _ ↦ Ideal.finite_quotient_of_finiteType Int.finite_quotient_of_isMaximal 𝔪) π hf hinj
end JacobsonFiniteResidueFields
end AlgebraicGeometry
