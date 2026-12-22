module

public import PaperLib.Algebra.Bialgebra.Coendomorphism.Adjunction
public import PaperLib.Algebra.Bialgebra.ComoduleAlgebra

/-!
# Universal Coacting Bialgebra Structure on $a(A)$

For any finite-dimensional associative unital $k$-algebra $A$ over a field $k$, this module equips
Tambara's coendomorphism algebra `Algebra.CoendAlg k A A` ($a(A)$) with its canonical bialgebra
structure (`instBialgebra`), proves uniqueness of this bialgebra structure among those making
`Algebra.CoendAlg.unit k A A` ($\eta_A : A \to A \otimes a(A)$) a right comodule coaction on $A$,
establishes the explicit basis and generator formulas for $\Delta$ and $\varepsilon$, equips $A$
with its canonical right $a(A)$-comodule algebra structure (`instComoduleAlgebra`), proves the
universal initial-object property of $(a(A), \eta_A)$ in the category of bialgebras coacting on
$A$, and establishes bialgebra isomorphism invariance `selfCongrBialg` under $k$-algebra
equivalences $A \simeq_{\mathrm{Alg}_k} B$.

All declarations are proved over standard Lean axioms.

## Main declarations

- `Algebra.CoendAlg.comulAlgHom`, `Algebra.CoendAlg.counitAlgHom`: canonical comultiplication and
  counit algebra homomorphisms on `CoendAlg k A A`.
- `Algebra.CoendAlg.instCoalgebraStruct`, `Algebra.CoendAlg.instCoalgebra`,
  `Algebra.CoendAlg.instBialgebra`: canonical `Bialgebra k (CoendAlg k A A)` instance.
- `Algebra.CoendAlg.comul_def`, `Algebra.CoendAlg.counit_def`,
  `Algebra.CoendAlg.bialgebra_comulAlgHom_eq`, `Algebra.CoendAlg.bialgebra_counitAlgHom_eq`:
  definitional and `Bialgebra` homomorphism identifications for comultiplication and counit.
- `Algebra.CoendAlg.comul_basisGen`, `Algebra.CoendAlg.comul_gen`,
  `Algebra.CoendAlg.counit_basisGen`, `Algebra.CoendAlg.counit_gen`: coordinate and generator
  formulas for comultiplication and counit.
- `Algebra.CoendAlg.instComoduleAlgebra`: canonical right `CoendAlg k A A`-comodule algebra
  structure on `A` with coaction `unit k A A`.
- `Algebra.CoendAlg.eq_instCoalgebra_of_comodule`, `Algebra.CoendAlg.eq_instBialgebra_of_comodule`:
  uniqueness of the coalgebra and bialgebra structures making `(A, unit k A A)` a right comodule.
- `Algebra.CoendAlg.liftBialg`, `Algebra.CoendAlg.existsUnique_bialgHom_of_comodule`,
  `Algebra.CoendAlg.equivBialgHomOfComoduleAlgebra`: universal property of $(a(A), \eta_A)$.
- `Algebra.CoendAlg.selfCongrBialg`: bialgebra equivalence `CoendAlg k A A ≃ₐc[k] CoendAlg k B B`
  induced by a `k`-algebra equivalence `e : A ≃ₐ[k] B`.

## References

* G. Militaru, *The automorphisms group and the classification of gradings of finite dimensional
  associative algebras*, arXiv:2105.12669 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace Algebra.CoendAlg

universe u v w

section CoalgebraOps

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Canonical comultiplication algebra homomorphism
`Δ : CoendAlg k A A →ₐ[k] CoendAlg k A A ⊗[k] CoendAlg k A A`. -/
noncomputable def comulAlgHom : CoendAlg k A A →ₐ[k] CoendAlg k A A ⊗[k] CoendAlg k A A :=
  lift ((Algebra.TensorProduct.assoc k k k A (CoendAlg k A A) (CoendAlg k A A)).toAlgHom.comp
    ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A))).comp (unit k A A)))

/-- Canonical counit algebra homomorphism `ε : CoendAlg k A A →ₐ[k] k`. -/
noncomputable def counitAlgHom : CoendAlg k A A →ₐ[k] k :=
  lift ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)

variable {k A}

/-- Coassociativity compatibility diagram `(Id_A ⊗ Δ) ∘ η_A = (η_A ⊗ Id) ∘ η_A` for
`comulAlgHom`. -/
@[simp]
theorem map_comulAlgHom_comp_unit :
    (Algebra.TensorProduct.map (AlgHom.id k A) (comulAlgHom k A)).comp (unit k A A) =
      (Algebra.TensorProduct.assoc k k k A (CoendAlg k A A) (CoendAlg k A A)).toAlgHom.comp
        ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A))).comp
          (unit k A A)) :=
  map_lift_comp_unit _

/-- Counitality compatibility diagram `(Id_A ⊗ ε) ∘ η_A = r_A⁻¹` for `counitAlgHom`. -/
@[simp]
theorem map_counitAlgHom_comp_unit :
    (Algebra.TensorProduct.map (AlgHom.id k A) (counitAlgHom k A)).comp (unit k A A) =
      ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k) :=
  map_lift_comp_unit ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)

/-- Evaluating `counitAlgHom` on a canonical generator `gen k A A φ a` gives `φ a`. -/
@[simp, grind =]
theorem counitAlgHom_gen (φ : Module.Dual k A) (a : A) :
    counitAlgHom k A (gen k A A φ a) = φ a := by
  rw [counitAlgHom, lift_gen]
  simp

/-- Evaluating `counitAlgHom` on a coordinate generator `basisGen k bA bA i j` gives
`δ_{i, j}`. -/
@[simp, grind =]
theorem counitAlgHom_basisGen {ι : Type*} [DecidableEq ι] (bA : Module.Basis ι k A) (i j : ι) :
    counitAlgHom k A (basisGen k bA bA i j) = if i = j then 1 else 0 := by
  rw [basisGen_def, counitAlgHom_gen, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- Evaluating `comulAlgHom` on a canonical generator `gen k A A φ a` over any finite basis `bA`
of `A`. -/
theorem comulAlgHom_gen {ι : Type*} [Fintype ι] (bA : Module.Basis ι k A)
    (φ : Module.Dual k A) (a : A) :
    comulAlgHom k A (gen k A A φ a) =
      ∑ s : ι, gen k A A φ (bA s) ⊗ₜ[k] gen k A A (bA.coord s) a := by
  classical
  rw [comulAlgHom, lift_gen]
  have h1 :
      (Algebra.TensorProduct.assoc k k k A (CoendAlg k A A) (CoendAlg k A A))
          ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A)))
            (unit k A A a)) =
        ∑ s : ι, ∑ t : ι,
          bA t ⊗ₜ[k] (gen k A A (bA.coord t) (bA s) ⊗ₜ[k] gen k A A (bA.coord s) a) := by
    rw [unit_apply_eq_sum k A A bA a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, unit_apply_eq_sum k A A bA (bA s),
      TensorProduct.sum_tmul, map_sum]
    rfl
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  change (CoendAlg.dualEvalEquiv k A (CoendAlg k A A ⊗[k] CoendAlg k A A)
    ((Algebra.TensorProduct.assoc k k k A (CoendAlg k A A) (CoendAlg k A A))
      ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A)))
        (unit k A A a)))) φ = _
  rw [h1]
  simp_rw [map_sum, LinearMap.sum_apply, dualEvalEquiv_tmul_apply, TensorProduct.smul_tmul',
    ← TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hsum_gen : (∑ t : ι, φ (bA t) • gen k A A (bA.coord t) (bA s)) =
      gen k A A (∑ t : ι, φ (bA t) • bA.coord t) (bA s) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert t S ht ih => simp only [Finset.sum_insert ht, ih, gen_add_left, gen_smul_left]
  rw [hsum_gen]
  congr 1
  apply bA.ext
  intro r
  simp

/-- Matrix-coalgebra formula for comultiplication on coordinate basis generators:
`comulAlgHom (basisGen k bA bA i j) = ∑ s, basisGen k bA bA i s ⊗ₜ basisGen k bA bA s j`. -/
@[simp, grind =]
theorem comulAlgHom_basisGen {ι : Type*} [Fintype ι] (bA : Module.Basis ι k A) (i j : ι) :
    comulAlgHom k A (basisGen k bA bA i j) =
      ∑ s : ι, basisGen k bA bA i s ⊗ₜ[k] basisGen k bA bA s j := by
  simpa [basisGen_def] using comulAlgHom_gen bA (bA.coord i) (bA j)

end CoalgebraOps

section BialgebraInstance

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Coalgebra operations on `CoendAlg k A A`. -/
@[instance_reducible]
noncomputable instance instCoalgebraStruct : CoalgebraStruct k (CoendAlg k A A) where
  comul := (comulAlgHom k A).toLinearMap
  counit := (counitAlgHom k A).toLinearMap

/-- Coalgebra structure on `CoendAlg k A A`. -/
@[instance_reducible]
noncomputable instance instCoalgebra : Coalgebra k (CoendAlg k A A) where
  toCoalgebraStruct := instCoalgebraStruct k A
  coassoc := by
    have hAlg :
        (Algebra.TensorProduct.assoc k k k (CoendAlg k A A) (CoendAlg k A A)
            (CoendAlg k A A)).toAlgHom.comp
          ((Algebra.TensorProduct.map (comulAlgHom k A) (AlgHom.id k (CoendAlg k A A))).comp
            (comulAlgHom k A)) =
          (Algebra.TensorProduct.map (AlgHom.id k (CoendAlg k A A)) (comulAlgHom k A)).comp
            (comulAlgHom k A) := by
      let bA := Module.finBasis k A
      apply hom_ext_basis bA bA
      intro i j
      simp only [AlgHom.comp_apply, comulAlgHom_basisGen, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      exact Finset.sum_comm
    exact congrArg AlgHom.toLinearMap hAlg
  rTensor_counit_comp_comul := by
    have hAlg :
        (Algebra.TensorProduct.map (counitAlgHom k A) (AlgHom.id k (CoendAlg k A A))).comp
            (comulAlgHom k A) =
          ((Algebra.TensorProduct.lid k (CoendAlg k A A)).symm :
            CoendAlg k A A →ₐ[k] k ⊗[k] CoendAlg k A A) := by
      classical
      let bA := Module.finBasis k A
      apply hom_ext_basis bA bA
      intro i j
      simp only [AlgHom.comp_apply, comulAlgHom_basisGen, map_sum, Algebra.TensorProduct.map_tmul,
        counitAlgHom_basisGen, AlgHom.id_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact congrArg AlgHom.toLinearMap hAlg
  lTensor_counit_comp_comul := by
    have hAlg :
        (Algebra.TensorProduct.map (AlgHom.id k (CoendAlg k A A)) (counitAlgHom k A)).comp
            (comulAlgHom k A) =
          ((Algebra.TensorProduct.rid k k (CoendAlg k A A)).symm :
            CoendAlg k A A →ₐ[k] CoendAlg k A A ⊗[k] k) := by
      classical
      let bA := Module.finBasis k A
      apply hom_ext_basis bA bA
      intro i j
      simp only [AlgHom.comp_apply, comulAlgHom_basisGen, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, counitAlgHom_basisGen]
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs
        simp [hs]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    exact congrArg AlgHom.toLinearMap hAlg

/-- Canonical bialgebra structure on `CoendAlg k A A`. -/
noncomputable instance instBialgebra : Bialgebra k (CoendAlg k A A) :=
  @Bialgebra.mk' k (CoendAlg k A A) _ _ _ (instCoalgebra k A)
    (by exact map_one (counitAlgHom k A))
    (fun {x y} ↦ by exact map_mul (counitAlgHom k A) x y)
    (by exact map_one (comulAlgHom k A))
    (fun {x y} ↦ by exact map_mul (comulAlgHom k A) x y)

/-- Definitional identification of `Coalgebra.comul` on `CoendAlg k A A`. -/
@[simp]
theorem comul_def :
    Coalgebra.comul (R := k) (A := CoendAlg k A A) = (comulAlgHom k A).toLinearMap :=
  rfl

/-- Definitional identification of `Coalgebra.counit` on `CoendAlg k A A`. -/
@[simp]
theorem counit_def :
    Coalgebra.counit (R := k) (A := CoendAlg k A A) = (counitAlgHom k A).toLinearMap :=
  rfl

/-- `Bialgebra.comulAlgHom` on `CoendAlg k A A` coincides with `comulAlgHom k A`. -/
@[simp]
theorem bialgebra_comulAlgHom_eq :
    Bialgebra.comulAlgHom k (CoendAlg k A A) = comulAlgHom k A := by
  apply AlgHom.ext
  intro x
  rfl

/-- `Bialgebra.counitAlgHom` on `CoendAlg k A A` coincides with `counitAlgHom k A`. -/
@[simp]
theorem bialgebra_counitAlgHom_eq :
    Bialgebra.counitAlgHom k (CoendAlg k A A) = counitAlgHom k A := by
  apply AlgHom.ext
  intro x
  rfl

variable {k A}

/-- Coordinate formula for `Coalgebra.comul` on `CoendAlg k A A`. -/
@[grind =]
theorem comul_basisGen {ι : Type*} [Fintype ι] (bA : Module.Basis ι k A) (i j : ι) :
    Coalgebra.comul (R := k) (basisGen k bA bA i j) =
      ∑ s : ι, basisGen k bA bA i s ⊗ₜ[k] basisGen k bA bA s j := by
  exact comulAlgHom_basisGen bA i j

/-- Generator formula for `Coalgebra.comul` on `CoendAlg k A A`. -/
theorem comul_gen {ι : Type*} [Fintype ι] (bA : Module.Basis ι k A)
    (φ : Module.Dual k A) (a : A) :
    Coalgebra.comul (R := k) (gen k A A φ a) =
      ∑ s : ι, gen k A A φ (bA s) ⊗ₜ[k] gen k A A (bA.coord s) a := by
  exact comulAlgHom_gen bA φ a

/-- Coordinate formula for `Coalgebra.counit` on `CoendAlg k A A`. -/
@[grind =]
theorem counit_basisGen {ι : Type*} [DecidableEq ι] (bA : Module.Basis ι k A) (i j : ι) :
    Coalgebra.counit (R := k) (basisGen k bA bA i j) = if i = j then 1 else 0 := by
  exact counitAlgHom_basisGen bA i j

/-- Generator formula for `Coalgebra.counit` on `CoendAlg k A A`. -/
@[grind =]
theorem counit_gen (φ : Module.Dual k A) (a : A) :
    Coalgebra.counit (R := k) (gen k A A φ a) = φ a := by
  exact counitAlgHom_gen φ a

end BialgebraInstance

section ComoduleAndUniqueness

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Canonical right `CoendAlg k A A`-comodule algebra structure on `A` with coaction
`unit k A A : A →ₐ[k] A ⊗[k] CoendAlg k A A`. -/
@[instance_reducible]
noncomputable instance instComoduleAlgebra :
    TauCeti.ComoduleAlgebra k (CoendAlg k A A) A where
  coact := (unit k A A).toLinearMap
  coassoc := by
    have h := congrArg AlgHom.toLinearMap (map_comulAlgHom_comp_unit (k := k) (A := A))
    ext a
    exact (LinearMap.congr_fun h a).symm
  lTensor_counit_comp_coact := by
    have h := congrArg AlgHom.toLinearMap (map_counitAlgHom_comp_unit (k := k) (A := A))
    ext a
    exact LinearMap.congr_fun h a
  coact_one := map_one (unit k A A)
  coact_mul := map_mul (unit k A A)

/-- The comodule algebra coaction on `A` over `CoendAlg k A A` is `CoendAlg.unit k A A`. -/
@[simp, grind =]
theorem coactAlgHom_self_eq_unit :
    TauCeti.ComoduleAlgebra.coactAlgHom k (CoendAlg k A A) A = unit k A A := by
  ext a
  rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  rfl

/-- Pointwise evaluation of the universal coaction on `A` over `CoendAlg k A A`. -/
@[simp, grind =]
theorem coact_self_apply (a : A) :
    TauCeti.Comodule.coact (R := k) (C := CoendAlg k A A) a = unit k A A a := by
  rfl

private theorem coalgebraStruct_ext {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    {S₁ S₂ : CoalgebraStruct R C} (hcomul : S₁.comul = S₂.comul) (hcounit : S₁.counit = S₂.counit) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  cases hcomul
  cases hcounit
  rfl

private theorem coalgebra_ext {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    {C₁ C₂ : Coalgebra R C} (hcomul : C₁.comul = C₂.comul) (hcounit : C₁.counit = C₂.counit) :
    C₁ = C₂ := by
  have hcs : C₁.toCoalgebraStruct = C₂.toCoalgebraStruct := coalgebraStruct_ext hcomul hcounit
  cases C₁
  cases C₂
  cases hcs
  rfl

/-- Uniqueness of the coalgebra operations on `CoendAlg k A A`: any coalgebra structure `B'` whose
comultiplication and counit preserve `1` and multiplication and make `unit k A A` a right comodule
coaction on `A` coincides with `instCoalgebra k A`. -/
theorem eq_instCoalgebra_of_comodule
    (B' : Coalgebra k (CoendAlg k A A))
    (hcounit_one : B'.counit 1 = 1)
    (hcounit_mul : ∀ x y, B'.counit (x * y) = B'.counit x * B'.counit y)
    (hcomul_one : B'.comul 1 = 1)
    (hcomul_mul : ∀ x y, B'.comul (x * y) = B'.comul x * B'.comul y)
    (C' : @TauCeti.Comodule k (CoendAlg k A A) A _ _ _ B' _ _)
    (hcoact : C'.coact = (unit k A A).toLinearMap) :
    B' = instCoalgebra k A := by
  let Δ' : CoendAlg k A A →ₐ[k] CoendAlg k A A ⊗[k] CoendAlg k A A :=
    AlgHom.ofLinearMap B'.comul hcomul_one hcomul_mul
  let ε' : CoendAlg k A A →ₐ[k] k :=
    AlgHom.ofLinearMap B'.counit hcounit_one hcounit_mul
  have hΔ' : Δ' = comulAlgHom k A := by
    rw [comulAlgHom]
    apply lift_unique
    apply AlgHom.toLinearMap_injective
    have h1 := C'.coassoc
    rw [hcoact] at h1
    exact h1.symm
  have hε' : ε' = counitAlgHom k A := by
    rw [counitAlgHom]
    apply lift_unique ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)
    apply AlgHom.toLinearMap_injective
    have h1 := C'.lTensor_counit_comp_coact
    rw [hcoact] at h1
    exact h1
  exact coalgebra_ext (congrArg AlgHom.toLinearMap hΔ') (congrArg AlgHom.toLinearMap hε')

private theorem bialgebra_ext {R H : Type*} [CommSemiring R] [Semiring H]
    {B₁ B₂ : Bialgebra R H} (halg : B₁.toAlgebra = B₂.toAlgebra)
    (hcoalg : B₁.toCoalgebra ≍ B₂.toCoalgebra) : B₁ = B₂ := by
  cases B₁
  cases B₂
  cases halg
  cases hcoalg
  rfl

/-- Uniqueness of the bialgebra structure on `CoendAlg k A A`: any `Bialgebra k (CoendAlg k A A)`
instance extending the canonical `k`-algebra structure and making `unit k A A` a right comodule
coaction on `A` coincides with `instBialgebra k A`. -/
theorem eq_instBialgebra_of_comodule
    (B' : Bialgebra k (CoendAlg k A A))
    (halg : B'.toAlgebra = (inferInstance : Algebra k (CoendAlg k A A)))
    (C' : @TauCeti.Comodule k (CoendAlg k A A) A _ _ B'.toAlgebra.toModule B'.toCoalgebra _ _)
    (hcoact : C'.coact = halg.symm ▸ (unit k A A).toLinearMap) :
    B' = instBialgebra k A := by
  refine bialgebra_ext halg ?_
  cases B' with
  | @mk algB' coalgB' hc1' hcm' hd1' hdm' =>
    dsimp only at halg hc1' hcm' hd1' hdm' C' hcoact ⊢
    obtain ⟨ha⟩ : Nonempty (algB' = (instBialgebra k A).toAlgebra) := ⟨halg⟩
    revert coalgB' hc1' hcm' hd1' hdm' C' hcoact halg
    rw [ha]
    intro coalgB' hc1' hcm' hd1' hdm' halg C' hcoact
    exact heq_of_eq (eq_instCoalgebra_of_comodule k A coalgB' hc1'
      (fun x y ↦ congr($hcm' x y)) hd1' (fun x y ↦ congr($hdm' x y)) C' hcoact)

end ComoduleAndUniqueness

private theorem assoc_map_id_right {k A B C D : Type*} [Field k]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C] [Ring D] [Algebra k D]
    (g : B →ₐ[k] C) (h : B →ₐ[k] D) :
    (Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.TensorProduct.map g h)).comp
        (Algebra.TensorProduct.assoc k k k A B B).toAlgHom =
      (Algebra.TensorProduct.assoc k k k A C D).toAlgHom.comp
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) g) h) := by
  apply AlgHom.toLinearMap_injective
  apply _root_.TensorProduct.ext'
  intro u b₂
  induction u using _root_.TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  | tmul a b₁ => rfl

private theorem comoduleAlgebra_ext {R H A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Semiring A] [Algebra R A] {c₁ c₂ : TauCeti.ComoduleAlgebra R H A}
    (h : c₁.toComodule.coact = c₂.toComodule.coact) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  exact TauCeti.Comodule.ext h

section UniversalBialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Universal bialgebra homomorphism induced by a right `H`-comodule algebra structure on `A`. -/
noncomputable def liftBialg {H : Type*} [Ring H] [Bialgebra k H]
    (c : TauCeti.ComoduleAlgebra k H A) : CoendAlg k A A →ₐc[k] H :=
  let f : A →ₐ[k] A ⊗[k] H := @TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ c
  let θ : CoendAlg k A A →ₐ[k] H := lift f
  have hcomul :
      (Algebra.TensorProduct.map θ θ).comp (comulAlgHom k A) =
        (Bialgebra.comulAlgHom k H).comp θ := by
    let g : A →ₐ[k] A ⊗[k] (H ⊗[k] H) :=
      (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k H)).comp f
    have hLHS :
        (Algebra.TensorProduct.map (AlgHom.id k A)
            ((Algebra.TensorProduct.map θ θ).comp (comulAlgHom k A))).comp (unit k A A) = g := by
      rw [← AlgHom.comp_id (AlgHom.id k A), Algebra.TensorProduct.map_comp, AlgHom.comp_assoc,
        map_comulAlgHom_comp_unit, ← AlgHom.comp_assoc, assoc_map_id_right]
      have hf : (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A A) = f :=
        map_lift_comp_unit f
      have hmid :
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) θ) θ).comp
              ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A))).comp
                (unit k A A)) =
            (Algebra.TensorProduct.map f (AlgHom.id k H)).comp f := by
        calc
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) θ) θ).comp
              ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A))).comp
                (unit k A A))
              = (Algebra.TensorProduct.map
                  ((Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A A))
                  (θ.comp (AlgHom.id k (CoendAlg k A A)))).comp
                  (unit k A A) := by
                rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp]
          _ = (Algebra.TensorProduct.map f θ).comp (unit k A A) := by
                rw [hf, AlgHom.comp_id]
          _ = (Algebra.TensorProduct.map f (AlgHom.id k H)).comp
                ((Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A A)) := by
                rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
                  AlgHom.id_comp]
          _ = (Algebra.TensorProduct.map f (AlgHom.id k H)).comp f := by rw [hf]
      rw [AlgHom.comp_assoc, hmid]
      apply AlgHom.toLinearMap_injective
      have hassoc :
          ((Algebra.TensorProduct.assoc k k k A H H).toAlgHom :
              (A ⊗[k] H) ⊗[k] H →ₐ[k] A ⊗[k] (H ⊗[k] H)).toLinearMap =
            (_root_.TensorProduct.assoc k A H H).toLinearMap := by
        apply _root_.TensorProduct.ext'
        intro u h₂
        induction u using _root_.TensorProduct.inductionOn with
        | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
        | tmul a h₁ => rfl
      have hco := c.coassoc
      rw [LinearMap.rTensor_def, LinearMap.lTensor_def,
        ← TauCeti.ComoduleAlgebra.toLinearMap_coactAlgHom, ← Bialgebra.toLinearMap_comulAlgHom]
        at hco
      rw [AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap, hassoc,
        Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
        TensorProduct.AlgebraTensorModule.map_eq]
      rw [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
        TensorProduct.AlgebraTensorModule.map_eq]
      exact hco
    have hRHS :
        (Algebra.TensorProduct.map (AlgHom.id k A)
            ((Bialgebra.comulAlgHom k H).comp θ)).comp (unit k A A) = g := by
      rw [← AlgHom.comp_id (AlgHom.id k A), Algebra.TensorProduct.map_comp, AlgHom.comp_assoc,
        map_lift_comp_unit]
    exact (lift_unique g hLHS).trans (lift_unique g hRHS).symm
  have hcounit : (Bialgebra.counitAlgHom k H).comp θ = counitAlgHom k A := by
    apply lift_unique ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)
    rw [← AlgHom.comp_id (AlgHom.id k A), Algebra.TensorProduct.map_comp, AlgHom.comp_assoc,
      map_lift_comp_unit]
    apply AlgHom.toLinearMap_injective
    have hrid :
        (((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)).toLinearMap =
          (_root_.TensorProduct.mk k A k).flip 1 := by
      ext a
      simp
    have hco := c.lTensor_counit_comp_coact
    rw [LinearMap.lTensor_def, ← TauCeti.ComoduleAlgebra.toLinearMap_coactAlgHom,
      ← Bialgebra.toLinearMap_counitAlgHom] at hco
    rw [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
      TensorProduct.AlgebraTensorModule.map_eq, hrid]
    exact hco
  { toLinearMap := θ.toLinearMap
    counit_comp := by
      rw [← Bialgebra.toLinearMap_counitAlgHom (R := k) (A := CoendAlg k A A),
        bialgebra_counitAlgHom_eq k A]
      exact congrArg AlgHom.toLinearMap hcounit
    map_comp_comul := by
      rw [← Bialgebra.toLinearMap_comulAlgHom (R := k) (A := CoendAlg k A A),
        ← Bialgebra.toLinearMap_comulAlgHom (R := k) (A := H),
        bialgebra_comulAlgHom_eq k A]
      have hlin := congrArg AlgHom.toLinearMap hcomul
      simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
        TensorProduct.AlgebraTensorModule.map_eq] using hlin
    map_one' := map_one θ
    map_mul' := map_mul θ }

/-- Underlying `k`-algebra homomorphism of `liftBialg c` equals `CoendAlg.lift` applied to
`TauCeti.ComoduleAlgebra.coactAlgHom`. -/
@[simp]
theorem liftBialg_toAlgHom {H : Type*} [Ring H] [Bialgebra k H]
    (c : TauCeti.ComoduleAlgebra k H A) :
    ((liftBialg c : CoendAlg k A A →ₐc[k] H) : CoendAlg k A A →ₐ[k] H) =
      lift (@TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ c) := by
  ext x
  rfl

/-- Evaluation of `liftBialg` on `CoendAlg k A A` coincides with `CoendAlg.lift`. -/
@[simp, grind =]
theorem liftBialg_apply {H : Type*} [Ring H] [Bialgebra k H]
    (c : TauCeti.ComoduleAlgebra k H A) (x : CoendAlg k A A) :
    liftBialg c x = lift (@TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ c) x := by
  rfl

/-- Right `H`-comodule algebra structure on `A` induced by a bialgebra homomorphism
`θ : CoendAlg k A A →ₐc[k] H` via `(Id_A ⊗ θ) ∘ η_A`. -/
@[instance_reducible]
noncomputable def toComoduleAlgebraOfBialgHom {H : Type*} [Ring H] [Bialgebra k H]
    (θ : CoendAlg k A A →ₐc[k] H) : TauCeti.ComoduleAlgebra k H A :=
  let θ' : CoendAlg k A A →ₐ[k] H := (θ : CoendAlg k A A →ₐ[k] H)
  let f : A →ₐ[k] A ⊗[k] H := (Algebra.TensorProduct.map (AlgHom.id k A) θ').comp (unit k A A)
  { coact := f.toLinearMap
    coassoc := by
      have hc : (Bialgebra.comulAlgHom k H).comp θ' =
          (Algebra.TensorProduct.map θ' θ').comp (comulAlgHom k A) := by
        rw [← bialgebra_comulAlgHom_eq k A]
        exact (BialgHomClass.map_comp_comulAlgHom θ).symm
      have hAlg :
          (Algebra.TensorProduct.assoc k k k A H H).toAlgHom.comp
              ((Algebra.TensorProduct.map f (AlgHom.id k H)).comp f) =
            (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k H)).comp f := by
        calc
          (Algebra.TensorProduct.assoc k k k A H H).toAlgHom.comp
              ((Algebra.TensorProduct.map f (AlgHom.id k H)).comp f)
              = (Algebra.TensorProduct.assoc k k k A H H).toAlgHom.comp
                  ((Algebra.TensorProduct.map
                      (Algebra.TensorProduct.map (AlgHom.id k A) θ') θ').comp
                    ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A))).comp
                      (unit k A A))) := by
                conv_lhs =>
                  arg 2; arg 2
                  dsimp only [f]
                conv_lhs =>
                  arg 2
                  rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
                    AlgHom.id_comp]
                conv_lhs =>
                  arg 2; arg 1; arg 1
                  dsimp only [f]
                conv_lhs =>
                  arg 2; arg 1; arg 2
                  rw [← AlgHom.comp_id θ']
                conv_lhs =>
                  arg 2
                  rw [Algebra.TensorProduct.map_comp, AlgHom.comp_assoc]
          _ = (Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.TensorProduct.map θ' θ')).comp
                ((Algebra.TensorProduct.assoc k k k A (CoendAlg k A A)
                    (CoendAlg k A A)).toAlgHom.comp
                  ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A))).comp
                    (unit k A A))) := by
                rw [← AlgHom.comp_assoc, ← assoc_map_id_right, AlgHom.comp_assoc]
          _ = (Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.TensorProduct.map θ' θ')).comp
                ((Algebra.TensorProduct.map (AlgHom.id k A) (comulAlgHom k A)).comp
                  (unit k A A)) := by
                rw [map_comulAlgHom_comp_unit]
          _ = (Algebra.TensorProduct.map (AlgHom.id k A)
                  ((Algebra.TensorProduct.map θ' θ').comp (comulAlgHom k A))).comp
                (unit k A A) := by
                rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
          _ = (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k H)).comp f := by
                dsimp only [f]
                rw [← hc, ← AlgHom.comp_id (AlgHom.id k A), Algebra.TensorProduct.map_comp,
                  AlgHom.comp_id, AlgHom.comp_assoc]
      exact congrArg AlgHom.toLinearMap hAlg
    lTensor_counit_comp_coact := by
      have hε : (Bialgebra.counitAlgHom k H).comp θ' = counitAlgHom k A := by
        rw [← bialgebra_counitAlgHom_eq k A]
        exact BialgHomClass.counitAlgHom_comp θ
      have hcomp :
          (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k H)).comp f =
            ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k) := by
        dsimp only [f]
        rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hε,
          map_counitAlgHom_comp_unit]
      exact congrArg AlgHom.toLinearMap hcomp
    coact_one := map_one f
    coact_mul := map_mul f }

/-- The coaction algebra homomorphism of `toComoduleAlgebraOfBialgHom θ` equals
`(Id_A ⊗ θ) ∘ η_A`. -/
theorem coactAlgHom_toComoduleAlgebraOfBialgHom {H : Type*} [Ring H] [Bialgebra k H]
    (θ : CoendAlg k A A →ₐc[k] H) :
    @TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ (toComoduleAlgebraOfBialgHom θ) =
      (Algebra.TensorProduct.map (AlgHom.id k A) (θ : CoendAlg k A A →ₐ[k] H)).comp
        (unit k A A) := by
  ext a
  rw [@TauCeti.ComoduleAlgebra.coactAlgHom_apply k H A _ _ _ _ _ (toComoduleAlgebraOfBialgHom θ) a]
  rfl

variable (k A) in
/-- Universal bijection between bialgebra homomorphisms `CoendAlg k A A →ₐc[k] H` and right
`H`-comodule algebra structures on `A`. -/
noncomputable def equivBialgHomOfComoduleAlgebra (H : Type*) [Ring H] [Bialgebra k H] :
    (CoendAlg k A A →ₐc[k] H) ≃ TauCeti.ComoduleAlgebra k H A where
  toFun θ := toComoduleAlgebraOfBialgHom θ
  invFun c := liftBialg c
  left_inv θ := by
    apply BialgHom.coe_toAlgHom_injective
    dsimp only
    rw [liftBialg_toAlgHom, coactAlgHom_toComoduleAlgebraOfBialgHom]
    exact (lift_unique _ rfl).symm
  right_inv c := by
    apply comoduleAlgebra_ext
    rw [← @TauCeti.ComoduleAlgebra.toLinearMap_coactAlgHom k H A _ _ _ _ _
        (toComoduleAlgebraOfBialgHom (liftBialg c)),
      ← @TauCeti.ComoduleAlgebra.toLinearMap_coactAlgHom k H A _ _ _ _ _ c]
    congr 1
    rw [coactAlgHom_toComoduleAlgebraOfBialgHom, liftBialg_toAlgHom, map_lift_comp_unit]

/-- Definitional forward map of `equivBialgHomOfComoduleAlgebra`. -/
theorem equivBialgHomOfComoduleAlgebra_def {H : Type*} [Ring H] [Bialgebra k H]
    (θ : CoendAlg k A A →ₐc[k] H) :
    equivBialgHomOfComoduleAlgebra k A H θ = toComoduleAlgebraOfBialgHom θ := by
  rfl

@[simp, grind =]
theorem equivBialgHomOfComoduleAlgebra_apply {H : Type*} [Ring H] [Bialgebra k H]
    (θ : CoendAlg k A A →ₐc[k] H) :
    equivBialgHomOfComoduleAlgebra k A H θ = toComoduleAlgebraOfBialgHom θ := by
  rfl

@[simp, grind =]
theorem equivBialgHomOfComoduleAlgebra_symm_apply {H : Type*} [Ring H] [Bialgebra k H]
    (c : TauCeti.ComoduleAlgebra k H A) :
    (equivBialgHomOfComoduleAlgebra k A H).symm c = liftBialg c := by
  rfl

/-- Universal initial-object property of `(CoendAlg k A A, unit k A A)`: for any `k`-bialgebra `H`
and any algebra homomorphism `f : A →ₐ[k] A ⊗[k] H` making `A` a right `H`-comodule, there exists a
unique bialgebra homomorphism `θ : CoendAlg k A A →ₐc[k] H` such that `(Id_A ⊗ θ) ∘ η_A = f`. -/
theorem existsUnique_bialgHom_of_comodule {H : Type*} [Ring H] [Bialgebra k H]
    (f : A →ₐ[k] A ⊗[k] H)
    (hcoassoc : _root_.TensorProduct.assoc k A H H ∘ₗ f.toLinearMap.rTensor H ∘ₗ f.toLinearMap =
      Coalgebra.comul.lTensor A ∘ₗ f.toLinearMap)
    (hcounit :
      Coalgebra.counit.lTensor A ∘ₗ f.toLinearMap = (_root_.TensorProduct.mk k A k).flip 1) :
    ∃! θ : CoendAlg k A A →ₐc[k] H,
      (Algebra.TensorProduct.map (AlgHom.id k A) (θ : CoendAlg k A A →ₐ[k] H)).comp
        (unit k A A) = f := by
  let c : TauCeti.ComoduleAlgebra k H A :=
    { coact := f.toLinearMap
      coassoc := hcoassoc
      lTensor_counit_comp_coact := hcounit
      coact_one := map_one f
      coact_mul := map_mul f }
  have hcf : @TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ c = f := by
    ext a
    rw [@TauCeti.ComoduleAlgebra.coactAlgHom_apply k H A _ _ _ _ _ c a]
    rfl
  refine ⟨liftBialg c, ?_, fun θ hθ ↦ ?_⟩
  · dsimp only
    rw [liftBialg_toAlgHom, hcf, map_lift_comp_unit]
  · apply BialgHom.coe_toAlgHom_injective
    rw [liftBialg_toAlgHom, hcf]
    exact lift_unique f hθ

end UniversalBialgebra

section IsomorphismInvariance

variable {k : Type u} {A : Type v} {B : Type w}
  [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [Ring B] [Algebra k B] [FiniteDimensional k B]

/-- Bialgebra equivalence `CoendAlg k A A ≃ₐc[k] CoendAlg k B B` induced by a `k`-algebra
equivalence `e : A ≃ₐ[k] B`. -/
noncomputable def selfCongrBialg (e : A ≃ₐ[k] B) : CoendAlg k A A ≃ₐc[k] CoendAlg k B B :=
  BialgEquiv.ofAlgEquiv (congr e e)
    (by
      apply hom_ext
      intro φ a
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, congr_gen,
        bialgebra_counitAlgHom_eq, counitAlgHom_gen, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgEquiv.symm_apply_apply])
    (by
      let bA := Module.finBasis k A
      let bB := bA.map e.toLinearEquiv
      have hcoord : ∀ s, bB.coord s = (bA.coord s).comp (e.symm : B →ₐ[k] A).toLinearMap := by
        intro s
        apply bB.ext
        intro r
        simp [bB, Module.Basis.coord_apply]
      apply hom_ext
      intro φ a
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        bialgebra_comulAlgHom_eq, comulAlgHom_gen bA φ a, comulAlgHom_gen bB _ (e a),
        congr_gen, map_sum, Algebra.TensorProduct.map_tmul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [bB, hcoord s])

/-- Underlying `k`-algebra equivalence of `selfCongrBialg e`. -/
@[simp]
theorem selfCongrBialg_toAlgEquiv (e : A ≃ₐ[k] B) :
    (selfCongrBialg e).toAlgEquiv = congr e e := by
  ext x
  rfl

/-- Action of `selfCongrBialg e` on canonical generators. -/
@[simp, grind =]
theorem selfCongrBialg_gen (e : A ≃ₐ[k] B) (φ : Module.Dual k A) (a : A) :
    selfCongrBialg e (gen k A A φ a) =
      gen k B B (φ.comp (e.symm : B →ₐ[k] A).toLinearMap) (e a) :=
  congr_gen e e φ a

/-- Inverse of `selfCongrBialg e` is `selfCongrBialg e.symm`. -/
@[simp]
theorem selfCongrBialg_symm (e : A ≃ₐ[k] B) :
    (selfCongrBialg e).symm = selfCongrBialg e.symm := by
  apply BialgEquiv.ext
  intro x
  exact AlgEquiv.congr_fun (congr_symm e e) x

end IsomorphismInvariance

end Algebra.CoendAlg
