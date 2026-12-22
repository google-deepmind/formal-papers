module

public import PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.PermGroup
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Field-Coefficient Multivariable Resolvent Polynomial and Soicher's Orbit Theorem

For a separable polynomial `f : K[X]` of degree `n` over a field `K` and a multivariable invariant
`Φ : MvPolynomial (Fin n) K` with permutation stabilizer `H := MvPolynomial.renameStabilizer Φ`,
`Polynomial.galoisResolvent f Φ` is the monic polynomial of degree `[S_n : H]` over `K` constructed
by Galois descent, whose roots in any splitting extension `E` of `f` are the coset evaluations
`Polynomial.galoisResolventCosetVal e Φ c`.

Soicher's multiplicity-one resolvent theorem establishes that every monic separable irreducible
factor `q` of multiplicity one in `f.galoisResolvent Φ` (`Polynomial.GaloisResolventSimpleFactor`)
corresponds injectively to a unique Galois orbit `𝒪` on `S_n / H` of cardinality `q.natDegree`, that
coset evaluation restricts to a `G`-equivariant bijection `𝒪 ≃ q.rootSet E`, and that `q` realizes
the permutation image of `G` on `𝒪` via `Polynomial.HasPermGaloisGroup`.

## Main declarations

- `Polynomial.galoisResolventCosetVal`, `Polynomial.galoisResolventCosetVal_def`,
  `Polynomial.galoisResolventCosetVal_mk`, `Polynomial.galoisResolvent`,
  `Polynomial.galoisResolvent_of_not`, `Polynomial.map_galoisResolvent_eq_prod`,
  `Polynomial.galoisResolvent_def`, `Polynomial.monic_galoisResolvent`,
  `Polynomial.natDegree_galoisResolvent`, `Polynomial.galoisResolvent_ne_zero`,
  `Polynomial.splits_galoisResolvent`, `Polynomial.galoisResolvent_rename`,
  `Polynomial.galoisResolvent_map_spec_of_renameStabilizer_eq`,
  `Polynomial.renameStabilizer_map_intCastRingHom`, `Polynomial.galoisResolvent_map_spec`.
- `Polynomial.GaloisResolventSimpleFactor`, `Polynomial.mem_galoisResolventSimpleFactor_iff`,
  `Polynomial.GaloisResolventSimpleFactor.ofCharZero`,
  `Polynomial.galoisResolventSimpleFactorOrbit`,
  `Polynomial.orbit_galoisResolventSimpleFactorOrbit_eq`,
  `Polynomial.mem_orbit_galoisResolventSimpleFactorOrbit_iff`,
  `Polynomial.eq_galoisResolventSimpleFactorOrbit_iff`,
  `Polynomial.galoisResolventSimpleFactorOrbit_injective`,
  `Polynomial.galoisResolventSimpleFactorOrbit_bijective_of_separable`,
  `Polynomial.galoisResolventSimpleOrbitEquiv`,
  `Polynomial.coe_galoisResolventSimpleOrbitEquiv_apply`,
  `Polynomial.natCard_orbit_galoisResolventSimpleFactor`,
  `Polynomial.range_galActionHom_galoisResolventSimpleFactor`,
  `Polynomial.hasPermGaloisGroup_galoisResolventSimpleFactor`,
  `Polynomial.splits_galoisResolventSimpleFactor`.

## References

* Malcolm Hoong Wai Chen, *Elementary characterization of the Galois groups of $x^{12}+ax^6+b$*,
  arXiv:2410.00870 (2026) (source licensed under CC BY 4.0).
-/

public section

open Equiv MulAction

namespace Polynomial

section GaloisResolvent

section CosetVal

variable {K : Type*} [CommRing K] {f : K[X]} {n : ℕ}

/-- Evaluation of the multivariable invariant `Φ` renamed along a representative of a left coset of
`MvPolynomial.renameStabilizer Φ` at the roots of `f` in `E` numbered by `e`. -/
@[expose] noncomputable def galoisResolventCosetVal {E : Type*} [CommRing E] [IsDomain E]
    [Algebra K E] (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K) :
    Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ → E :=
  Quotient.lift
    (fun τ : Equiv.Perm (Fin n) ↦
      MvPolynomial.aeval (fun i ↦ ((e.symm i : f.rootSet E) : E))
        (MvPolynomial.rename (⇑τ) Φ))
    fun a b hab ↦ by
      apply congrArg
      exact (MvPolynomial.rename_eq_rename_iff Φ a b).mpr (QuotientGroup.leftRel_apply.mp hab)

/-- Unfolding characterization of `Polynomial.galoisResolventCosetVal`. -/
theorem galoisResolventCosetVal_def {E : Type*} [CommRing E] [IsDomain E] [Algebra K E]
    (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K) :
    galoisResolventCosetVal e Φ =
      Quotient.lift
        (fun τ : Equiv.Perm (Fin n) ↦
          MvPolynomial.aeval (fun i ↦ ((e.symm i : f.rootSet E) : E))
            (MvPolynomial.rename (⇑τ) Φ))
        (fun a b hab ↦ congrArg _
          ((MvPolynomial.rename_eq_rename_iff Φ a b).mpr (QuotientGroup.leftRel_apply.mp hab))) :=
  rfl

@[simp]
theorem galoisResolventCosetVal_mk {E : Type*} [CommRing E] [IsDomain E] [Algebra K E]
    (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K) (τ : Equiv.Perm (Fin n)) :
    galoisResolventCosetVal e Φ (τ : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ) =
      MvPolynomial.aeval (fun i ↦ ((e.symm i : f.rootSet E) : E)) (MvPolynomial.rename (⇑τ) Φ) :=
  rfl

end CosetVal

variable {K : Type*} [Field K] {f : K[X]} {n : ℕ}

-- Local `Fintype` instance on left coset quotients of subgroups of `Equiv.Perm (Fin n)`.
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- When `ψ : E →ₐ[K] E'` relates two root numberings by `ψ (e.symm i) = e'.symm (σ i)`, it
intertwines `galoisResolventCosetVal` with left multiplication by `σ` on cosets. -/
private theorem algHom_galoisResolventCosetVal {E E' : Type*} [CommRing E] [IsDomain E]
    [Algebra K E] [CommRing E'] [IsDomain E'] [Algebra K E'] (ψ : E →ₐ[K] E')
    (e : f.rootSet E ≃ Fin n) (e' : f.rootSet E' ≃ Fin n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, ψ ((e.symm i : f.rootSet E) : E) = ((e'.symm (σ i) : f.rootSet E') : E'))
    (Φ : MvPolynomial (Fin n) K)
    (c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ) :
    ψ (galoisResolventCosetVal e Φ c) = galoisResolventCosetVal e' Φ (σ • c) := by
  induction c using QuotientGroup.induction_on with | H τ => ?_
  have hfun : (fun i ↦ ψ ((e.symm i : f.rootSet E) : E)) =
      (fun i ↦ ((e'.symm i : f.rootSet E') : E')) ∘ ⇑σ := _root_.funext fun i ↦ hσ i
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, galoisResolventCosetVal_mk,
    galoisResolventCosetVal_mk, ← AlgHom.comp_apply ψ, MvPolynomial.comp_aeval, hfun,
    ← MvPolynomial.aeval_rename (⇑σ), MvPolynomial.rename_rename, ← Equiv.Perm.coe_mul]

/-- The linear coset-product in `E[X]` is mapped by an injective `K`-algebra homomorphism
`ψ : E →ₐ[K] E'` to the linear coset-product in `E'[X]` for any root numbering `e'`. -/
private theorem map_prod_galoisResolventCosetVal {E E' : Type*} [Field E] [Algebra K E]
    [Field E'] [Algebra K E'] (ψ : E →ₐ[K] E') (e : f.rootSet E ≃ Fin n)
    (e' : f.rootSet E' ≃ Fin n) (Φ : MvPolynomial (Fin n) K) :
    (∏ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
        (X - C (galoisResolventCosetVal e Φ c))).map (ψ : E →+* E') =
      ∏ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
        (X - C (galoisResolventCosetVal e' Φ c)) := by
  have hmem : ∀ z : f.rootSet E, ψ (z : E) ∈ f.rootSet E' := by
    intro z
    rw [mem_rootSet]
    refine ⟨ne_zero_of_mem_rootSet z.property, ?_⟩
    rw [aeval_algHom_apply, aeval_eq_zero_of_mem_rootSet z.property, map_zero]
  let rMap : f.rootSet E → f.rootSet E' := fun z ↦ ⟨ψ z.val, hmem z⟩
  have hrInj : Function.Injective rMap := fun z₁ z₂ h ↦
    Subtype.ext (ψ.injective (congrArg Subtype.val h))
  have hrCard : Fintype.card (f.rootSet E) = Fintype.card (f.rootSet E') :=
    (Fintype.card_congr e).trans (Fintype.card_congr e').symm
  let rEquiv : f.rootSet E ≃ f.rootSet E' :=
    Equiv.ofBijective rMap ((Fintype.bijective_iff_injective_and_card rMap).mpr ⟨hrInj, hrCard⟩)
  let σ : Equiv.Perm (Fin n) := e.symm.trans (rEquiv.trans e')
  have hσ : ∀ i : Fin n,
      ψ ((e.symm i : f.rootSet E) : E) = ((e'.symm (σ i) : f.rootSet E') : E') := by
    intro i
    change (rEquiv (e.symm i) : E') = _
    simp [σ]
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, RingHom.coe_coe,
    algHom_galoisResolventCosetVal ψ e e' σ hσ Φ]
  exact Equiv.prod_comp (MulAction.toPerm σ) fun c ↦ X - C (galoisResolventCosetVal e' Φ c)

/-- Galois-descent existence of the resolvent polynomial over `K` when `f` is separable of degree
`n`. -/
private theorem exists_map_eq_prod_galoisResolventCosetVal (hsep : f.Separable)
    (Φ : MvPolynomial (Fin n) K) (e₀ : f.rootSet f.SplittingField ≃ Fin n) :
    ∃ R : K[X], R.map (algebraMap K f.SplittingField) =
      ∏ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
        (X - C (galoisResolventCosetVal e₀ Φ c)) := by
  let L := f.SplittingField
  have : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  set P : L[X] :=
    ∏ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
      (X - C (galoisResolventCosetVal e₀ Φ c))
  have hP_mem : P ∈ lifts (algebraMap K L) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro ϕ
    have hmap : P.map (ϕ.toAlgHom : L →+* L) = P :=
      map_prod_galoisResolventCosetVal ϕ.toAlgHom e₀ e₀ Φ
    simpa only [coeff_map, RingHom.coe_coe, AlgEquiv.coe_toAlgHom] using
      congrArg (fun q : L[X] ↦ q.coeff k) hmap
  exact (mem_lifts P).mp hP_mem

/-- The field-coefficient multivariable resolvent polynomial of `f : K[X]` with respect to
`Φ : MvPolynomial (Fin n) K`. When `f` is separable of degree `n`, it is the unique polynomial in
`K[X]` factoring over `f.SplittingField` into `∏ c, (X - C (galoisResolventCosetVal e₀ Φ c))`;
otherwise it defaults to `X ^ (MvPolynomial.renameStabilizer Φ).index`, preserving monicity and
degree unconditionally. -/
noncomputable def galoisResolvent (f : K[X]) {n : ℕ} (Φ : MvPolynomial (Fin n) K) : K[X] := by
  classical
  exact if h : f.Separable ∧ f.natDegree = n then
    let e₀ : f.rootSet f.SplittingField ≃ Fin n :=
      (nonempty_rootSet_equiv_fin h.1 (SplittingField.splits f)).some.trans (finCongr h.2)
    (exists_map_eq_prod_galoisResolventCosetVal h.1 Φ e₀).choose
  else
    X ^ (MvPolynomial.renameStabilizer Φ).index

/-- Unfolding characterization of `Polynomial.galoisResolvent` outside the separable degree-`n`
regime. -/
theorem galoisResolvent_of_not (Φ : MvPolynomial (Fin n) K)
    (h : ¬ (f.Separable ∧ f.natDegree = n)) :
    f.galoisResolvent Φ = X ^ (MvPolynomial.renameStabilizer Φ).index := by
  classical
  simp [galoisResolvent, h]

/-- Over any field extension `E / K` in which `f.rootSet E ≃ Fin n`, `f.galoisResolvent Φ` splits as
the linear product over `Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ`. -/
theorem map_galoisResolvent_eq_prod {E : Type*} [Field E] [Algebra K E]
    (hsep : f.Separable) (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n)
    (Φ : MvPolynomial (Fin n) K) :
    (f.galoisResolvent Φ).map (algebraMap K E) =
      ∏ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
        (X - C (galoisResolventCosetVal e Φ c)) := by
  classical
  have hcond : f.Separable ∧ f.natDegree = n := ⟨hsep, hdeg⟩
  let e₀ : f.rootSet f.SplittingField ≃ Fin n :=
    (nonempty_rootSet_equiv_fin hcond.1 (SplittingField.splits f)).some.trans (finCongr hcond.2)
  have hchoose : (f.galoisResolvent Φ).map (algebraMap K f.SplittingField) =
      ∏ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
        (X - C (galoisResolventCosetVal e₀ Φ c)) := by
    have hdef : f.galoisResolvent Φ =
        (exists_map_eq_prod_galoisResolventCosetVal hcond.1 Φ e₀).choose := by
      simp [galoisResolvent, hcond]
    rw [hdef]
    exact (exists_map_eq_prod_galoisResolventCosetVal hcond.1 Φ e₀).choose_spec
  have hsplitsE : (f.map (algebraMap K E)).Splits := by
    have henum := isRootEnumeration_numbering (e.trans (finCongr hdeg.symm)).symm
    exact henum.splits (by simp)
  let ι : f.SplittingField →ₐ[K] E := IsSplittingField.lift f.SplittingField f hsplitsE
  have hcomp : (ι : f.SplittingField →+* E).comp (algebraMap K f.SplittingField) =
      algebraMap K E := ι.comp_algebraMap
  rw [← hcomp, ← Polynomial.map_map, hchoose]
  exact map_prod_galoisResolventCosetVal ι e₀ e Φ

/-- Unfolding specification of `Polynomial.galoisResolvent`: it is characterized by linear
coset-factorization over `f.SplittingField` when `f.Separable ∧ f.natDegree = n` and equals
`X ^ (MvPolynomial.renameStabilizer Φ).index` otherwise. -/
theorem galoisResolvent_def (f : K[X]) (Φ : MvPolynomial (Fin n) K) :
    (f.Separable ∧ f.natDegree = n →
      ∀ e : f.rootSet f.SplittingField ≃ Fin n,
        (f.galoisResolvent Φ).map (algebraMap K f.SplittingField) =
          ∏ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
            (X - C (galoisResolventCosetVal e Φ c))) ∧
      (¬ (f.Separable ∧ f.natDegree = n) →
        f.galoisResolvent Φ = X ^ (MvPolynomial.renameStabilizer Φ).index) :=
  ⟨fun ⟨hsep, hdeg⟩ e ↦ map_galoisResolvent_eq_prod hsep hdeg e Φ, galoisResolvent_of_not Φ⟩

/-- `f.galoisResolvent Φ` is unconditionally monic. -/
theorem monic_galoisResolvent (f : K[X]) (Φ : MvPolynomial (Fin n) K) :
    (f.galoisResolvent Φ).Monic := by
  by_cases h : f.Separable ∧ f.natDegree = n
  · obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin h.1 (SplittingField.splits f)
    refine monic_of_injective (algebraMap K f.SplittingField).injective ?_
    rw [map_galoisResolvent_eq_prod h.1 h.2 (e₀.trans (finCongr h.2)) Φ]
    exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  · rw [galoisResolvent_of_not Φ h]
    exact monic_X_pow _

/-- `f.galoisResolvent Φ` has degree `(MvPolynomial.renameStabilizer Φ).index` unconditionally. -/
@[simp]
theorem natDegree_galoisResolvent (f : K[X]) (Φ : MvPolynomial (Fin n) K) :
    (f.galoisResolvent Φ).natDegree = (MvPolynomial.renameStabilizer Φ).index := by
  by_cases h : f.Separable ∧ f.natDegree = n
  · obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin h.1 (SplittingField.splits f)
    rw [← natDegree_map_eq_of_injective (algebraMap K f.SplittingField).injective
      (f.galoisResolvent Φ), map_galoisResolvent_eq_prod h.1 h.2 (e₀.trans (finCongr h.2)) Φ,
      natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Subgroup.index]
  · rw [galoisResolvent_of_not Φ h, natDegree_X_pow]

/-- `f.galoisResolvent Φ` is unconditionally nonzero. -/
theorem galoisResolvent_ne_zero (f : K[X]) (Φ : MvPolynomial (Fin n) K) :
    f.galoisResolvent Φ ≠ 0 :=
  (monic_galoisResolvent f Φ).ne_zero

/-- Over any field extension `E / K` admitting `e : f.rootSet E ≃ Fin n`, `f.galoisResolvent Φ`
splits completely. -/
theorem splits_galoisResolvent {E : Type*} [Field E] [Algebra K E]
    (hsep : f.Separable) (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n)
    (Φ : MvPolynomial (Fin n) K) :
    ((f.galoisResolvent Φ).map (algebraMap K E)).Splits := by
  rw [map_galoisResolvent_eq_prod hsep hdeg e Φ]
  exact Splits.prod fun _ _ ↦ Splits.X_sub_C _

/-- Renaming the variables of `Φ` by any permutation `σ : Equiv.Perm (Fin n)` leaves
`f.galoisResolvent` unchanged. -/
@[simp]
theorem galoisResolvent_rename (f : K[X]) (σ : Equiv.Perm (Fin n)) (Φ : MvPolynomial (Fin n) K) :
    f.galoisResolvent (MvPolynomial.rename (⇑σ) Φ) = f.galoisResolvent Φ := by
  have hidx : (MvPolynomial.renameStabilizer (MvPolynomial.rename (⇑σ) Φ)).index =
      (MvPolynomial.renameStabilizer Φ).index := by
    rw [MvPolynomial.renameStabilizer_rename, MulEquiv.toMonoidHom_eq_coe]
    exact Subgroup.index_map_equiv _ (MulAut.conj σ)
  by_cases h : f.Separable ∧ f.natDegree = n
  · classical
    obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin h.1 (SplittingField.splits f)
    let e := e₀.trans (finCongr h.2)
    apply Polynomial.map_injective _ (algebraMap K f.SplittingField).injective
    rw [map_galoisResolvent_eq_prod h.1 h.2 e, map_galoisResolvent_eq_prod h.1 h.2 e]
    let eqv : (Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer (MvPolynomial.rename (⇑σ) Φ)) ≃
        Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ :=
      { toFun := Quotient.lift (fun τ ↦ (τ * σ : Equiv.Perm (Fin n))) fun a b hab ↦ by
          apply QuotientGroup.eq.mpr
          have hab' : a⁻¹ * b ∈ MvPolynomial.renameStabilizer (MvPolynomial.rename (⇑σ) Φ) :=
            QuotientGroup.leftRel_apply.mp hab
          rw [MvPolynomial.renameStabilizer_rename, Subgroup.mem_map_equiv,
            MulAut.conj_symm_apply] at hab'
          simpa [mul_assoc] using hab'
        invFun := Quotient.lift (fun τ ↦ (τ * σ⁻¹ : Equiv.Perm (Fin n))) fun a b hab ↦ by
          apply QuotientGroup.eq.mpr
          have hab' : a⁻¹ * b ∈ MvPolynomial.renameStabilizer Φ :=
            QuotientGroup.leftRel_apply.mp hab
          rw [MvPolynomial.renameStabilizer_rename, Subgroup.mem_map_equiv,
            MulAut.conj_symm_apply]
          simpa [mul_assoc] using hab'
        left_inv := fun c ↦ by
          induction c using QuotientGroup.induction_on with | H τ =>
            simp [mul_assoc]
        right_inv := fun c ↦ by
          induction c using QuotientGroup.induction_on with | H τ =>
            simp [mul_assoc] }
    rw [← Fintype.prod_equiv eqv _ (fun c ↦ X - C (galoisResolventCosetVal e Φ c)) ?_]
    intro c
    induction c using QuotientGroup.induction_on with | H τ =>
      simp [eqv, MvPolynomial.rename_rename, Equiv.Perm.coe_mul]
  · rw [galoisResolvent_of_not _ h, galoisResolvent_of_not _ h, hidx]

/-- When mapping an integral specification `spec : TauCeti.ResolventSpec n` to `K` preserves its
exact stabilizer `spec.H`, `f.galoisResolvent` agrees with `spec.specialize K f` for monic separable
`f` of degree `n`. -/
theorem galoisResolvent_map_spec_of_renameStabilizer_eq (spec : TauCeti.ResolventSpec n)
    (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree = n)
    (hstab : MvPolynomial.renameStabilizer (MvPolynomial.map (Int.castRingHom K) spec.Φ) =
      spec.H) :
    f.galoisResolvent (MvPolynomial.map (Int.castRingHom K) spec.Φ) = spec.specialize K f := by
  classical
  obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  let e := e₀.trans (finCongr hdeg)
  apply Polynomial.map_injective _ (algebraMap K f.SplittingField).injective
  rw [map_galoisResolvent_eq_prod hsep hdeg e,
    spec.map_specialize_eq_galResolvent_numbering hf hdeg e, MvPolynomial.galResolvent_def]
  let ΦK := MvPolynomial.map (Int.castRingHom K) spec.Φ
  let toOrbit : (Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer ΦK) →
      MvPolynomial.renameOrbit spec.Φ :=
    Quotient.lift
      (fun τ ↦ ⟨MvPolynomial.rename (⇑τ) spec.Φ,
        (MvPolynomial.mem_renameOrbit _ _).mpr ⟨τ, rfl⟩⟩)
      fun a b hab ↦ Subtype.ext <| (MvPolynomial.rename_eq_rename_iff spec.Φ a b).mpr <| by
        rw [spec.renameStabilizer_eq, ← hstab]
        exact QuotientGroup.leftRel_apply.mp hab
  have hbij : Function.Bijective toOrbit := by
    refine ⟨fun c₁ c₂ hc ↦ ?_, fun ⟨Ψ, hΨ⟩ ↦ ?_⟩
    · induction c₁ using QuotientGroup.induction_on with | H a => ?_
      induction c₂ using QuotientGroup.induction_on with | H b => ?_
      apply QuotientGroup.eq.mpr
      rw [hstab, ← spec.renameStabilizer_eq]
      exact (MvPolynomial.rename_eq_rename_iff spec.Φ a b).mp (congrArg Subtype.val hc)
    · obtain ⟨τ, rfl⟩ := (MvPolynomial.mem_renameOrbit _ _).mp hΨ
      exact ⟨τ, rfl⟩
  rw [← Finset.prod_coe_sort (MvPolynomial.renameOrbit spec.Φ)]
  refine Fintype.prod_equiv (Equiv.ofBijective toOrbit hbij) _ _ fun c ↦ ?_
  induction c using QuotientGroup.induction_on with | H τ => ?_
  congr 2
  change MvPolynomial.aeval (fun i ↦ ((e.symm i : f.rootSet f.SplittingField) : f.SplittingField))
      (MvPolynomial.rename (⇑τ) (MvPolynomial.map (Int.castRingHom K) spec.Φ)) =
    MvPolynomial.eval₂ (Int.castRingHom f.SplittingField)
      (fun i ↦ ((e.symm i : f.rootSet f.SplittingField) : f.SplittingField))
      (MvPolynomial.rename (⇑τ) spec.Φ)
  rw [← MvPolynomial.map_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    RingHom.ext_int ((algebraMap K f.SplittingField).comp (Int.castRingHom K))
      (Int.castRingHom f.SplittingField)]

/-- Over a ring of characteristic zero, `MvPolynomial.map (Int.castRingHom R)` preserves
`MvPolynomial.renameStabilizer`. -/
@[simp]
theorem renameStabilizer_map_intCastRingHom (R : Type*) [CommRing R] [CharZero R]
    {σ : Type*} (Ψ : MvPolynomial σ ℤ) :
    MvPolynomial.renameStabilizer (MvPolynomial.map (Int.castRingHom R) Ψ) =
      MvPolynomial.renameStabilizer Ψ := by
  ext π
  simp only [MvPolynomial.mem_renameStabilizer, ← MvPolynomial.map_rename]
  exact (MvPolynomial.map_injective (Int.castRingHom R) Int.cast_injective).eq_iff

/-- Over a field `K` of characteristic zero, `f.galoisResolvent` of the base-changed invariant of a
`TauCeti.ResolventSpec` equals `spec.specialize K f` for every monic separable `f` of degree `n`. -/
theorem galoisResolvent_map_spec [CharZero K] (spec : TauCeti.ResolventSpec n)
    (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree = n) :
    f.galoisResolvent (MvPolynomial.map (Int.castRingHom K) spec.Φ) = spec.specialize K f :=
  galoisResolvent_map_spec_of_renameStabilizer_eq spec hf hsep hdeg
    ((renameStabilizer_map_intCastRingHom K spec.Φ).trans spec.renameStabilizer_eq)

end GaloisResolvent

section SoicherSimpleFactor

variable {K : Type*} [Field K] {f : K[X]} {n : ℕ}

/-- Monic separable irreducible factors of `f.galoisResolvent Φ` occurring with multiplicity one
(i.e. not divisible by their square). -/
abbrev GaloisResolventSimpleFactor (f : K[X]) {n : ℕ} (Φ : MvPolynomial (Fin n) K) : Type _ :=
  {q : K[X] // q.Monic ∧ Irreducible q ∧ q.Separable ∧
    q ∣ f.galoisResolvent Φ ∧ ¬ q ^ 2 ∣ f.galoisResolvent Φ}

/-- Membership characterization of `Polynomial.GaloisResolventSimpleFactor`. -/
theorem mem_galoisResolventSimpleFactor_iff {Φ : MvPolynomial (Fin n) K} {q : K[X]} :
    (q.Monic ∧ Irreducible q ∧ q.Separable ∧
        q ∣ f.galoisResolvent Φ ∧ ¬ q ^ 2 ∣ f.galoisResolvent Φ) ↔
      ∃ q' : GaloisResolventSimpleFactor f Φ, (q' : K[X]) = q :=
  ⟨fun h ↦ ⟨⟨q, h⟩, rfl⟩, fun ⟨q', hq'⟩ ↦ hq' ▸ q'.property⟩

/-- Over a field of characteristic zero, any monic irreducible multiplicity-one factor of
`f.galoisResolvent Φ` is automatically separable and hence defines an element of
`Polynomial.GaloisResolventSimpleFactor`. -/
@[expose] def GaloisResolventSimpleFactor.ofCharZero [CharZero K] {Φ : MvPolynomial (Fin n) K}
    {q : K[X]} (hm : q.Monic) (hirr : Irreducible q) (hdvd : q ∣ f.galoisResolvent Φ)
    (hnsq : ¬ q ^ 2 ∣ f.galoisResolvent Φ) :
    GaloisResolventSimpleFactor f Φ :=
  ⟨q, hm, hirr, hirr.separable, hdvd, hnsq⟩

@[simp]
theorem GaloisResolventSimpleFactor.coe_ofCharZero [CharZero K] {Φ : MvPolynomial (Fin n) K}
    {q : K[X]} (hm : q.Monic) (hirr : Irreducible q) (hdvd : q ∣ f.galoisResolvent Φ)
    (hnsq : ¬ q ^ 2 ∣ f.galoisResolvent Φ) :
    (GaloisResolventSimpleFactor.ofCharZero hm hirr hdvd hnsq : K[X]) = q :=
  rfl

theorem GaloisResolventSimpleFactor.monic {Φ : MvPolynomial (Fin n) K}
    (q : GaloisResolventSimpleFactor f Φ) : (q : K[X]).Monic := q.property.1

theorem GaloisResolventSimpleFactor.irreducible {Φ : MvPolynomial (Fin n) K}
    (q : GaloisResolventSimpleFactor f Φ) : Irreducible (q : K[X]) := q.property.2.1

theorem GaloisResolventSimpleFactor.separable {Φ : MvPolynomial (Fin n) K}
    (q : GaloisResolventSimpleFactor f Φ) : (q : K[X]).Separable := q.property.2.2.1

theorem GaloisResolventSimpleFactor.dvd {Φ : MvPolynomial (Fin n) K}
    (q : GaloisResolventSimpleFactor f Φ) : (q : K[X]) ∣ f.galoisResolvent Φ := q.property.2.2.2.1

theorem GaloisResolventSimpleFactor.not_sq_dvd {Φ : MvPolynomial (Fin n) K}
    (q : GaloisResolventSimpleFactor f Φ) : ¬ (q : K[X]) ^ 2 ∣ f.galoisResolvent Φ :=
      q.property.2.2.2.2

theorem GaloisResolventSimpleFactor.ne_zero {Φ : MvPolynomial (Fin n) K}
    (q : GaloisResolventSimpleFactor f Φ) : (q : K[X]) ≠ 0 := q.monic.ne_zero

theorem GaloisResolventSimpleFactor.natDegree_pos {Φ : MvPolynomial (Fin n) K}
    (q : GaloisResolventSimpleFactor f Φ) : 0 < (q : K[X]).natDegree :=
  q.irreducible.natDegree_pos

section Action

variable {E : Type*} [Field E] [Algebra K E]

-- Local `Fintype` instance on left coset quotients of subgroups of `Equiv.Perm (Fin n)`.
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Helpers

variable [Fact ((f.map (algebraMap K E)).Splits)]

private lemma exists_algEquiv_of_mem_galImage [Normal K E] (e : f.rootSet E ≃ Fin n)
    {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ (Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom) :
    ∃ ϕ : E ≃ₐ[K] E,
      π = e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)) := by
  simp only [Subgroup.mem_map, MonoidHom.mem_range] at hπ
  obtain ⟨σ, ⟨g, rfl⟩, rfl⟩ := hπ
  obtain ⟨ϕ, rfl⟩ := Gal.restrict_surjective f E g
  exact ⟨ϕ, rfl⟩

private lemma algEquiv_galoisResolventCosetVal (e : f.rootSet E ≃ Fin n)
    (Φ : MvPolynomial (Fin n) K) (ϕ : E ≃ₐ[K] E)
    (c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ) :
    ϕ (galoisResolventCosetVal e Φ c) =
      galoisResolventCosetVal e Φ
        (e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)) • c) :=
  algHom_galoisResolventCosetVal ϕ.toAlgHom e e
    (e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)))
    (fun i ↦ by
      simp only [AlgEquiv.coe_toAlgHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, Gal.galActionHom_restrict])
    Φ c

end Helpers

/-- Every root `α ∈ q.rootSet E` of a factor `q` dividing `f.galoisResolvent Φ` is the coset
evaluation `galoisResolventCosetVal e Φ c` of some coset `c`. -/
private theorem exists_coset_eq_of_mem_rootSet (hsep : f.Separable) (hdeg : f.natDegree = n)
    (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K) {q : K[X]} (hq : q ∣ f.galoisResolvent Φ)
    {z : E} (hz : z ∈ q.rootSet E) :
    ∃ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
      galoisResolventCosetVal e Φ c = z := by
  classical
  have hzR : ((f.galoisResolvent Φ).map (algebraMap K E)).IsRoot z := by
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hq (aeval_eq_zero_of_mem_rootSet hz)
  rw [map_galoisResolvent_eq_prod hsep hdeg e Φ, IsRoot.def, eval_prod,
    Finset.prod_eq_zero_iff] at hzR
  obtain ⟨c, -, hc⟩ := hzR
  exact ⟨c, (sub_eq_zero.mp (by simpa only [eval_sub, eval_X, eval_C] using hc)).symm⟩

/-- If a coset `c` satisfies `galoisResolventCosetVal e Φ c = z` for some root `z` of a
multiplicity-one monic separable irreducible factor `q` of `f.galoisResolvent Φ`, then every coset
`d` with `galoisResolventCosetVal e Φ d = z` equals `c`. -/
private theorem eq_of_galoisResolventCosetVal_eq_of_not_sq_dvd (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    {q : K[X]} (hm : q.Monic) (hq : Irreducible q) (hqsep : q.Separable)
    (hdvd : q ∣ f.galoisResolvent Φ) (hnsq : ¬ q ^ 2 ∣ f.galoisResolvent Φ)
    {c d : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ}
    (hc : aeval (galoisResolventCosetVal e Φ c) q = 0)
    (hcd : galoisResolventCosetVal e Φ d = galoisResolventCosetVal e Φ c) :
    d = c := by
  classical
  by_contra hne
  let z : E := galoisResolventCosetVal e Φ c
  have hprod_dvd : (X - C z) ^ 2 ∣ (f.galoisResolvent Φ).map (algebraMap K E) := by
    rw [map_galoisResolvent_eq_prod hsep hdeg e Φ, sq]
    have hsplit : (Finset.univ : Finset (Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ)) =
        insert d (Finset.univ.erase d) := (Finset.insert_erase (Finset.mem_univ d)).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase d _), hcd]
    exact mul_dvd_mul_left _
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ c⟩))
  have hrem0 : f.galoisResolvent Φ %ₘ q = 0 := (modByMonic_eq_zero_iff_dvd hm).mpr hdvd
  have hfac : f.galoisResolvent Φ = q * (f.galoisResolvent Φ /ₘ q) := by
    have h := (modByMonic_add_div (f.galoisResolvent Φ) q).symm
    rwa [hrem0, zero_add] at h
  have hq_not_dvd : ¬ q ∣ f.galoisResolvent Φ /ₘ q := fun hqq ↦ hnsq <| by
    rw [hfac, sq]
    exact mul_dvd_mul_left q hqq
  have hcop : IsCoprime q (f.galoisResolvent Φ /ₘ q) := hq.coprime_iff_not_dvd.mpr hq_not_dvd
  have hcopE :
      IsCoprime (q.map (algebraMap K E)) ((f.galoisResolvent Φ /ₘ q).map (algebraMap K E)) :=
    hcop.map (mapRingHom (algebraMap K E))
  have hXz_dvd_q : X - C z ∣ q.map (algebraMap K E) := dvd_iff_isRoot.mpr <| by
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact hc
  have hXz_not_dvd_quot : ¬ X - C z ∣ (f.galoisResolvent Φ /ₘ q).map (algebraMap K E) := by
    intro hquot
    have hunit : IsUnit (X - C z) := hcopE.isUnit_of_dvd' hXz_dvd_q hquot
    exact (irreducible_X_sub_C z).not_isUnit hunit
  have hprod_map : (f.galoisResolvent Φ).map (algebraMap K E) =
      q.map (algebraMap K E) * (f.galoisResolvent Φ /ₘ q).map (algebraMap K E) := by
    rw [← Polynomial.map_mul, ← hfac]
  rw [hprod_map] at hprod_dvd
  have hXz_prime : Prime (X - C z) := (irreducible_X_sub_C z).prime
  have hqfac : q.map (algebraMap K E) = (X - C z) * (q.map (algebraMap K E) /ₘ (X - C z)) := by
    have h := (modByMonic_add_div (q.map (algebraMap K E)) (X - C z)).symm
    rwa [(modByMonic_eq_zero_iff_dvd (monic_X_sub_C z)).mpr hXz_dvd_q, zero_add] at h
  have hXz_dvd_cancel : X - C z ∣ (q.map (algebraMap K E) /ₘ (X - C z)) *
      (f.galoisResolvent Φ /ₘ q).map (algebraMap K E) := by
    rw [hqfac, mul_assoc, sq] at hprod_dvd
    exact (mul_dvd_mul_iff_left (monic_X_sub_C z).ne_zero).mp hprod_dvd
  rcases hXz_prime.dvd_or_dvd hXz_dvd_cancel with hq2 | hquot
  · have hXz_sq_q : (X - C z) ^ 2 ∣ q.map (algebraMap K E) := by
      rw [sq, hqfac]
      exact mul_dvd_mul_left _ hq2
    have hmult : 2 ≤ (q.map (algebraMap K E)).rootMultiplicity z :=
      (le_rootMultiplicity_iff (map_ne_zero hm.ne_zero)).mpr hXz_sq_q
    have hmult1 : (q.map (algebraMap K E)).rootMultiplicity z ≤ 1 :=
      rootMultiplicity_le_one_of_separable (hqsep.map) z
    omega
  · exact hXz_not_dvd_quot hquot

/-- If `c` evaluates to a root of a simple factor `q`, then `q` is the minimal polynomial over `K`
of `galoisResolventCosetVal e Φ c`. -/
private theorem minpoly_eq_of_aeval_simple (e : f.rootSet E ≃ Fin n)
    (Φ : MvPolynomial (Fin n) K) (q : GaloisResolventSimpleFactor f Φ)
    {c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ}
    (hc : aeval (galoisResolventCosetVal e Φ c) (q : K[X]) = 0) :
    minpoly K (galoisResolventCosetVal e Φ c) = (q : K[X]) :=
  (minpoly.eq_of_irreducible_of_monic q.irreducible hc q.monic).symm

/-- For a simple factor `q : GaloisResolventSimpleFactor f Φ`, there exists a coset `c` such that
`galoisResolventCosetVal e Φ c` is a root of `q` in `E`. -/
private theorem exists_coset_isRoot_simple (hsep : f.Separable) (hdeg : f.natDegree = n)
    (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ) :
    ∃ c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
      aeval (galoisResolventCosetVal e Φ c) (q : K[X]) = 0 := by
  have hsplits_q : ((q : K[X]).map (algebraMap K E)).Splits :=
    (splits_galoisResolvent hsep hdeg e Φ).of_dvd
      (map_ne_zero (galoisResolvent_ne_zero f Φ)) (Polynomial.map_dvd _ q.dvd)
  obtain ⟨z, hz⟩ := hsplits_q.exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible q.irreducible).ne')
  have hzmem : z ∈ (q : K[X]).rootSet E :=
    mem_rootSet.mpr ⟨q.ne_zero, by rwa [aeval_def, ← eval_map]⟩
  obtain ⟨c, rfl⟩ := exists_coset_eq_of_mem_rootSet hsep hdeg e Φ q.dvd hzmem
  exact ⟨c, aeval_eq_zero_of_mem_rootSet hzmem⟩

variable [Fact ((f.map (algebraMap K E)).Splits)]

/-- If `c` evaluates to a root of `q`, then every `π ∈ G` sends `c` to a coset also evaluating to
a root of `q`, and conversely any two cosets evaluating to roots of `q` lie in the same `G`-orbit.
-/
private theorem mem_orbit_iff_aeval_simple_eq_zero [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ)
    {c d : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ}
    (hc : aeval (galoisResolventCosetVal e Φ c) (q : K[X]) = 0) :
    d ∈ MulAction.orbit ((Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom) c ↔
      aeval (galoisResolventCosetVal e Φ d) (q : K[X]) = 0 := by
  constructor
  · rintro ⟨⟨π, hπ⟩, rfl⟩
    obtain ⟨ϕ, rfl⟩ := exists_algEquiv_of_mem_galImage e hπ
    change aeval (galoisResolventCosetVal e Φ
      (e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)) • c)) (q : K[X]) = 0
    rw [← algEquiv_galoisResolventCosetVal e Φ ϕ c, aeval_algHom_apply, hc, map_zero]
  · intro hd
    have hmin : minpoly K (galoisResolventCosetVal e Φ d) =
        minpoly K (galoisResolventCosetVal e Φ c) := by
      rw [minpoly_eq_of_aeval_simple e Φ q hd, minpoly_eq_of_aeval_simple e Φ q hc]
    obtain ⟨ϕ, hϕ⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp hmin
    refine MulAction.mem_orbit_iff.mpr
      ⟨⟨_, Subgroup.mem_map_of_mem _ (MonoidHom.mem_range.mpr ⟨Gal.restrict f E ϕ, rfl⟩)⟩, ?_⟩
    change e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)) • c = d
    have hval : galoisResolventCosetVal e Φ
        (e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)) • c) =
        galoisResolventCosetVal e Φ d :=
      (algEquiv_galoisResolventCosetVal e Φ ϕ c).symm.trans hϕ
    exact eq_of_galoisResolventCosetVal_eq_of_not_sq_dvd hsep hdeg e Φ q.monic q.irreducible
      q.separable q.dvd q.not_sq_dvd hd hval

/-- **Soicher's orbit assignment**: assigns to each multiplicity-one monic separable irreducible
factor `q` of `f.galoisResolvent Φ` the unique `G`-orbit on `S_n / H` whose coset evaluations are
the roots of `q` in `E`. -/
noncomputable def galoisResolventSimpleFactorOrbit (hsep : f.Separable) (hdeg : f.natDegree = n)
    (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ) :
    MulAction.orbitRel.Quotient ((Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom)
      (Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ) :=
  Quotient.mk _ (exists_coset_isRoot_simple hsep hdeg e Φ q).choose

/-- Explicit characterization of Soicher's orbit `galoisResolventSimpleFactorOrbit hsep hdeg e Φ q`:
it consists precisely of the cosets `c` in `S_n / H` whose evaluation
`galoisResolventCosetVal e Φ c` is a root of `q`. -/
theorem orbit_galoisResolventSimpleFactorOrbit_eq [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ) :
    MulAction.orbitRel.Quotient.orbit (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q) =
      {c | aeval (galoisResolventCosetVal e Φ c) (q : K[X]) = 0} := by
  ext c
  rw [galoisResolventSimpleFactorOrbit, MulAction.orbitRel.Quotient.orbit_mk, Set.mem_ofPred_eq]
  exact mem_orbit_iff_aeval_simple_eq_zero hsep hdeg e Φ q
    (exists_coset_isRoot_simple hsep hdeg e Φ q).choose_spec

/-- Membership characterization of `orbit (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q)`. -/
@[simp]
theorem mem_orbit_galoisResolventSimpleFactorOrbit_iff [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ)
    {c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ} :
    c ∈ MulAction.orbitRel.Quotient.orbit (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q) ↔
      aeval (galoisResolventCosetVal e Φ c) (q : K[X]) = 0 := by
  rw [orbit_galoisResolventSimpleFactorOrbit_eq, Set.mem_ofPred_eq]

/-- Uniqueness of Soicher's orbit: a `G`-orbit `ω` on `S_n / H` contains a coset evaluating to a
root of `q` if and only if `ω = galoisResolventSimpleFactorOrbit hsep hdeg e Φ q`. -/
theorem eq_galoisResolventSimpleFactorOrbit_iff [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ)
    (ω : MulAction.orbitRel.Quotient
      ((Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom)
      (Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ)) :
    (∃ c ∈ MulAction.orbitRel.Quotient.orbit ω,
        aeval (galoisResolventCosetVal e Φ c) (q : K[X]) = 0) ↔
      ω = galoisResolventSimpleFactorOrbit hsep hdeg e Φ q := by
  constructor
  · rintro ⟨c, hcω, hc⟩
    have hcq : c ∈ MulAction.orbitRel.Quotient.orbit
        (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q) :=
      (mem_orbit_galoisResolventSimpleFactorOrbit_iff hsep hdeg e Φ q).mpr hc
    exact (MulAction.orbitRel.Quotient.mem_orbit.mp hcω).symm.trans
      (MulAction.orbitRel.Quotient.mem_orbit.mp hcq)
  · rintro rfl
    obtain ⟨c, hc⟩ := exists_coset_isRoot_simple hsep hdeg e Φ q
    exact ⟨c, (mem_orbit_galoisResolventSimpleFactorOrbit_iff hsep hdeg e Φ q).mpr hc, hc⟩

/-- **Soicher's orbit assignment is injective**: distinct multiplicity-one monic separable
irreducible factors of `f.galoisResolvent Φ` correspond to distinct `G`-orbits on `S_n / H`. -/
theorem galoisResolventSimpleFactorOrbit_injective [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K) :
    Function.Injective (galoisResolventSimpleFactorOrbit hsep hdeg e Φ) := by
  intro q₁ q₂ hq
  have horb := congrArg MulAction.orbitRel.Quotient.orbit hq
  rw [orbit_galoisResolventSimpleFactorOrbit_eq, orbit_galoisResolventSimpleFactorOrbit_eq] at horb
  let c₁ := (exists_coset_isRoot_simple hsep hdeg e Φ q₁).choose
  have hc₁ : aeval (galoisResolventCosetVal e Φ c₁) (q₁ : K[X]) = 0 :=
    (exists_coset_isRoot_simple hsep hdeg e Φ q₁).choose_spec
  have hc₂ : aeval (galoisResolventCosetVal e Φ c₁) (q₂ : K[X]) = 0 := by
    have hmem : c₁ ∈ {c | aeval (galoisResolventCosetVal e Φ c) (q₂ : K[X]) = 0} := by
      rw [← horb]
      exact hc₁
    exact hmem
  exact Subtype.ext <| (minpoly_eq_of_aeval_simple e Φ q₁ hc₁).symm.trans
    (minpoly_eq_of_aeval_simple e Φ q₂ hc₂)

/-- When `f.galoisResolvent Φ` is separable, every monic irreducible factor has multiplicity one
and separability, and `galoisResolventSimpleFactorOrbit` is a bijection onto all `G`-orbits on
`S_n / H`. -/
theorem galoisResolventSimpleFactorOrbit_bijective_of_separable [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (hres : (f.galoisResolvent Φ).Separable) :
    Function.Bijective (galoisResolventSimpleFactorOrbit hsep hdeg e Φ) := by
  refine ⟨galoisResolventSimpleFactorOrbit_injective hsep hdeg e Φ, fun ω ↦ ?_⟩
  induction ω using Quotient.inductionOn with | h c => ?_
  let qPoly : K[X] := minpoly K (galoisResolventCosetVal e Φ c)
  have hrootR : aeval (galoisResolventCosetVal e Φ c) (f.galoisResolvent Φ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_galoisResolvent_eq_prod hsep hdeg e Φ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp)
  have hint : IsIntegral K (galoisResolventCosetVal e Φ c) :=
    ⟨f.galoisResolvent Φ, monic_galoisResolvent f Φ, hrootR⟩
  have hq_monic : qPoly.Monic := minpoly.monic hint
  have hq_irr : Irreducible qPoly := minpoly.irreducible hint
  have hq_dvd : qPoly ∣ f.galoisResolvent Φ := minpoly.dvd K _ hrootR
  have hq_sep : qPoly.Separable := hres.of_dvd hq_dvd
  have hq_nsq : ¬ qPoly ^ 2 ∣ f.galoisResolvent Φ := fun hsq ↦
    hq_irr.not_isUnit (hres.squarefree qPoly (sq qPoly ▸ hsq))
  let q : GaloisResolventSimpleFactor f Φ := ⟨qPoly, hq_monic, hq_irr, hq_sep, hq_dvd, hq_nsq⟩
  refine ⟨q, ?_⟩
  apply MulAction.orbitRel.Quotient.orbit_injective
  rw [orbit_galoisResolventSimpleFactorOrbit_eq, MulAction.orbitRel.Quotient.orbit_mk]
  ext d
  rw [Set.mem_ofPred_eq]
  exact (mem_orbit_iff_aeval_simple_eq_zero hsep hdeg e Φ q
    (minpoly.aeval K (galoisResolventCosetVal e Φ c))).symm

/-- For each simple factor `q : GaloisResolventSimpleFactor f Φ`, `galoisResolventCosetVal e Φ`
restricts to a bijection from the `G`-orbit of `q` onto `(q : K[X]).rootSet E`. -/
@[expose] noncomputable def galoisResolventSimpleOrbitEquiv [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ) :
    MulAction.orbitRel.Quotient.orbit (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q) ≃
      (q : K[X]).rootSet E :=
  Equiv.ofBijective
    (fun c ↦ ⟨galoisResolventCosetVal e Φ c.val, mem_rootSet.mpr ⟨q.ne_zero, by
      have hc : c.val ∈ {d | aeval (galoisResolventCosetVal e Φ d) (q : K[X]) = 0} := by
        rw [← orbit_galoisResolventSimpleFactorOrbit_eq hsep hdeg e Φ q]
        exact c.property
      exact hc⟩⟩)
    ⟨by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h
      have hc₁' : c₁ ∈ {c | aeval (galoisResolventCosetVal e Φ c) (q : K[X]) = 0} := by
        rwa [← orbit_galoisResolventSimpleFactorOrbit_eq hsep hdeg e Φ q]
      exact Subtype.ext (eq_of_galoisResolventCosetVal_eq_of_not_sq_dvd hsep hdeg e Φ q.monic
        q.irreducible q.separable q.dvd q.not_sq_dvd hc₁' (congrArg Subtype.val h).symm).symm,
     by
      rintro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := exists_coset_eq_of_mem_rootSet hsep hdeg e Φ q.dvd hz
      have hc : c ∈ MulAction.orbitRel.Quotient.orbit
          (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q) := by
        rw [orbit_galoisResolventSimpleFactorOrbit_eq, Set.mem_ofPred_eq]
        exact aeval_eq_zero_of_mem_rootSet hz
      exact ⟨⟨c, hc⟩, rfl⟩⟩

@[simp]
theorem coe_galoisResolventSimpleOrbitEquiv_apply [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ)
    (c : MulAction.orbitRel.Quotient.orbit (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q)) :
    ((galoisResolventSimpleOrbitEquiv hsep hdeg e Φ q c : (q : K[X]).rootSet E) : E) =
      galoisResolventCosetVal e Φ c.val :=
  rfl

/-- **Soicher's orbit degree equality**: the cardinality of the `G`-orbit attached to a simple
factor `q` equals `(q : K[X]).natDegree`. -/
theorem natCard_orbit_galoisResolventSimpleFactor [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ) :
    Nat.card (MulAction.orbitRel.Quotient.orbit
        (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q)) =
      (q : K[X]).natDegree := by
  have hsplits : ((q : K[X]).map (algebraMap K E)).Splits :=
    (splits_galoisResolvent hsep hdeg e Φ).of_dvd
      (map_ne_zero (galoisResolvent_ne_zero f Φ)) (Polynomial.map_dvd _ q.dvd)
  rw [Nat.card_congr (galoisResolventSimpleOrbitEquiv hsep hdeg e Φ q), Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree q.separable hsplits]

/-- **Galois group identification in Soicher's theorem (root-set form)**: the Galois permutation
image `(Gal.galActionHom (q : K[X]) E).range` on `(q : K[X]).rootSet E` is the image of
`G := (Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom` acting on the orbit `𝒪`,
transported along `galoisResolventSimpleOrbitEquiv`. -/
theorem range_galActionHom_galoisResolventSimpleFactor [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ)
    [Fact (((q : K[X]).map (algebraMap K E)).Splits)] :
    (Gal.galActionHom (q : K[X]) E).range =
      (MulAction.toPermHom ((Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom)
        (MulAction.orbitRel.Quotient.orbit
          (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q))).range.map
        (galoisResolventSimpleOrbitEquiv hsep hdeg e Φ q).permCongrHom.toMonoidHom := by
  let eqv := galoisResolventSimpleOrbitEquiv hsep hdeg e Φ q
  let G := (Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom
  let 𝒪 := MulAction.orbitRel.Quotient.orbit (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q)
  have heqv (ϕ : E ≃ₐ[K] E) :
      Gal.galActionHom (q : K[X]) E (Gal.restrict (q : K[X]) E ϕ) =
        eqv.permCongrHom (MulAction.toPermHom G 𝒪
          ⟨e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)),
            Subgroup.mem_map_of_mem _ (MonoidHom.mem_range.mpr ⟨Gal.restrict f E ϕ, rfl⟩)⟩) := by
    ext x
    obtain ⟨c, rfl⟩ := eqv.surjective x
    change ((Gal.galActionHom (q : K[X]) E (Gal.restrict (q : K[X]) E ϕ) (eqv c) :
        (q : K[X]).rootSet E) : E) =
      ((eqv.permCongrHom (MulAction.toPermHom G 𝒪
        ⟨e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)),
          Subgroup.mem_map_of_mem _ (MonoidHom.mem_range.mpr ⟨Gal.restrict f E ϕ, rfl⟩)⟩)
        (eqv c) : (q : K[X]).rootSet E) : E)
    simp only [Gal.galActionHom_restrict, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply]
    change ϕ (galoisResolventCosetVal e Φ c.val) =
      galoisResolventCosetVal e Φ
        (e.permCongrHom (Gal.galActionHom f E (Gal.restrict f E ϕ)) • c.val)
    exact algEquiv_galoisResolventCosetVal e Φ ϕ c.val
  ext σ
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨ϕ, rfl⟩ := Gal.restrict_surjective (q : K[X]) E g
    refine ⟨_, ⟨⟨_, Subgroup.mem_map_of_mem _
      (MonoidHom.mem_range.mpr ⟨Gal.restrict f E ϕ, rfl⟩)⟩, rfl⟩, (heqv ϕ).symm⟩
  · rintro ⟨_, ⟨⟨π, hπ⟩, rfl⟩, rfl⟩
    obtain ⟨ϕ, rfl⟩ := exists_algEquiv_of_mem_galImage e hπ
    exact ⟨Gal.restrict (q : K[X]) E ϕ, heqv ϕ⟩

private theorem permCongrHom_trans_eq {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (e₁.trans e₂).permCongrHom.toMonoidHom =
      e₂.permCongrHom.toMonoidHom.comp e₁.permCongrHom.toMonoidHom :=
  rfl

/-- **Galois group identification in Soicher's theorem (`HasPermGaloisGroup` form)**: for any
enumeration `eqvFin : 𝒪 ≃ Fin m` of the `G`-orbit `𝒪` attached to `q`, the simple factor `q`
realizes the permutation image of `G` on `𝒪` (transferred via `eqvFin`) as its degree-`m`
permutation Galois group. -/
theorem hasPermGaloisGroup_galoisResolventSimpleFactor [IsGalois K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ) {m : ℕ}
    (eqvFin : MulAction.orbitRel.Quotient.orbit
      (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q) ≃ Fin m) :
    (q : K[X]).HasPermGaloisGroup
      ((MulAction.toPermHom ((Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom)
        (MulAction.orbitRel.Quotient.orbit
          (galoisResolventSimpleFactorOrbit hsep hdeg e Φ q))).range.map
          eqvFin.permCongrHom.toMonoidHom) := by
  have hsplits : ((q : K[X]).map (algebraMap K E)).Splits :=
    (splits_galoisResolvent hsep hdeg e Φ).of_dvd
      (map_ne_zero (galoisResolvent_ne_zero f Φ)) (Polynomial.map_dvd _ q.dvd)
  have hsplit : Fact (((q : K[X]).map (algebraMap K E)).Splits) := ⟨hsplits⟩
  rw [hasPermGaloisGroup_iff_splittingExtension E]
  have hqm : (q : K[X]).natDegree = m := by
    rw [← natCard_orbit_galoisResolventSimpleFactor hsep hdeg e Φ q, Nat.card_congr eqvFin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨q.separable, hqm, (galoisResolventSimpleOrbitEquiv hsep hdeg e Φ q).symm.trans eqvFin, ?_⟩
  rw [range_galActionHom_galoisResolventSimpleFactor hsep hdeg e Φ q, permCongrHom_trans_eq,
    Subgroup.map_map]
  congr 1
  ext π x
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

end Action

/-- Every multiplicity-one monic separable irreducible factor `q` of `f.galoisResolvent Φ` splits
in any extension `E / K` admitting a root numbering `e : f.rootSet E ≃ Fin n`. -/
theorem splits_galoisResolventSimpleFactor {E : Type*} [Field E] [Algebra K E] (hsep : f.Separable)
    (hdeg : f.natDegree = n) (e : f.rootSet E ≃ Fin n) (Φ : MvPolynomial (Fin n) K)
    (q : GaloisResolventSimpleFactor f Φ) :
    ((q : K[X]).map (algebraMap K E)).Splits :=
  (splits_galoisResolvent hsep hdeg e Φ).of_dvd
    (map_ne_zero (galoisResolvent_ne_zero f Φ)) (Polynomial.map_dvd _ q.dvd)

end SoicherSimpleFactor

end Polynomial
