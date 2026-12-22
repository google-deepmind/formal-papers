module

public import PaperLib.CategoryTheory.DG.PretriangulatedInvariance
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory
public import TauCeti.CategoryTheory.DG.ShiftClosure.CochainComplex
public import TauCeti.CategoryTheory.DG.Twisted.Pretriangulated

/-!
# Totalization of Twisted Complexes over Cochain Complexes

For an `R`-linear preadditive category `V` with finite biproducts, we construct the totalization
DG functor

`dgTwistedComplexToCochainComplex R V` from
`DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))` to
`CochainComplex V ℤ`

by composing `DGShiftClosure.toCochainComplex R` with the finite-biproduct evaluation functor
`dgAdditiveClosureToCochainComplex R V` and the differential-perturbation functor
`dgTwistedToCochainComplex R V`. Each factor is an isomorphism on Hom complexes, so totalization
induces a fully faithful `R`-linear functor `totHomotopyFunctor R V` on homotopy categories.

## Main declarations

* `TauCeti.dgAdditiveClosureToCochainComplex`: DG functor evaluating formal finite direct sums of
  cochain complexes as degreewise biproducts.
* `TauCeti.dgTwistedToCochainComplex`: DG functor perturbing the differential of a cochain complex
  by a Maurer–Cartan degree-one cochain.
* `TauCeti.dgTwistedComplexToCochainComplex`: totalization DG functor from twisted complexes of
  cochain complexes to cochain complexes.
* `TauCeti.dgHomotopyToHomotopyCategory`: explicit quasi-inverse `H⁰(Ch(V)) ⥤ K(V)` to
  `TauCeti.homotopyCategoryToDGHomotopyCategory`.
* `TauCeti.totHomotopyFunctor`: fully faithful `R`-linear totalization functor on homotopy
  categories.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
  HomologicalComplex

namespace TauCeti

universe v u uC

/-! ### 1. Additive Closure Evaluation on Cochain Complexes -/

section AdditiveClosureEvaluation

variable (R : Type v) [CommRing R]
variable {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V] [HasFiniteBiproducts V]

/-- Degreewise finite biproduct of a formal finite direct sum of cochain complexes. -/
@[expose]
noncomputable def biproductComplex (M : DGAdditiveClosure (CochainComplex V ℤ)) :
    CochainComplex V ℤ where
  X p := ⨁ fun i : M.ι ↦ (M.X i).X p
  d p q := biproduct.map fun i ↦ (M.X i).d p q
  shape p q hpq := by
    apply biproduct.hom_ext'
    intro i
    simp [(M.X i).shape p q hpq]
  d_comp_d' p q r _ _ := by
    apply biproduct.hom_ext'
    intro i
    simp

/-- Degree-`p` object of `biproductComplex M`. -/
theorem biproductComplex_X (M : DGAdditiveClosure (CochainComplex V ℤ)) (p : ℤ) :
    (biproductComplex M).X p = ⨁ fun i : M.ι ↦ (M.X i).X p :=
  rfl

/-- Differential `(biproductComplex M).d p q` acting diagonally on each summand. -/
theorem biproductComplex_d (M : DGAdditiveClosure (CochainComplex V ℤ)) (p q : ℤ) :
    (biproductComplex M).d p q = biproduct.map fun i ↦ (M.X i).d p q :=
  rfl

/-- Inclusion of the `i`-th summand into `(biproductComplex M).X p`. -/
noncomputable def biproductComplexι (M : DGAdditiveClosure (CochainComplex V ℤ))
    (p : ℤ) (i : M.ι) : (M.X i).X p ⟶ (biproductComplex M).X p :=
  biproduct.ι (fun k : M.ι ↦ (M.X k).X p) i

/-- Projection from `(biproductComplex M).X p` onto its `i`-th summand. -/
noncomputable def biproductComplexπ (M : DGAdditiveClosure (CochainComplex V ℤ))
    (p : ℤ) (i : M.ι) : (biproductComplex M).X p ⟶ (M.X i).X p :=
  biproduct.π (fun k : M.ι ↦ (M.X k).X p) i

@[reassoc (attr := simp)]
theorem biproductComplexι_π_self (M : DGAdditiveClosure (CochainComplex V ℤ))
    (p : ℤ) (i : M.ι) :
    biproductComplexι M p i ≫ biproductComplexπ M p i = 𝟙 _ :=
  biproduct.ι_π_self _ i

@[reassoc (attr := simp)]
theorem biproductComplexι_π_ne (M : DGAdditiveClosure (CochainComplex V ℤ))
    (p : ℤ) {i j : M.ι} (h : i ≠ j) :
    biproductComplexι M p i ≫ biproductComplexπ M p j = 0 :=
  biproduct.ι_π_ne _ h

/-- Morphisms out of `(biproductComplex M).X p` are determined by precomposition with the summand
inclusions `biproductComplexι`. -/
theorem biproductComplex_hom_ext' {M : DGAdditiveClosure (CochainComplex V ℤ)} {p : ℤ} {Z : V}
    {f g : (biproductComplex M).X p ⟶ Z}
    (h : ∀ i : M.ι, biproductComplexι M p i ≫ f = biproductComplexι M p i ≫ g) : f = g :=
  biproduct.hom_ext' f g h

/-- Morphisms into `(biproductComplex M).X p` are determined by postcomposition with the summand
projections `biproductComplexπ`. -/
theorem biproductComplex_hom_ext {M : DGAdditiveClosure (CochainComplex V ℤ)} {p : ℤ} {Z : V}
    {f g : Z ⟶ (biproductComplex M).X p}
    (h : ∀ j : M.ι, f ≫ biproductComplexπ M p j = g ≫ biproductComplexπ M p j) : f = g :=
  biproduct.hom_ext f g h

/-- The biproduct idempotents `biproductComplexπ M p i ≫ biproductComplexι M p i` sum to the
identity on `(biproductComplex M).X p`. -/
theorem biproductComplex_total (M : DGAdditiveClosure (CochainComplex V ℤ)) (p : ℤ) :
    ∑ i : M.ι, biproductComplexπ M p i ≫ biproductComplexι M p i =
      𝟙 ((biproductComplex M).X p) :=
  biproduct.total

@[reassoc (attr := simp)]
theorem biproductComplexι_d (M : DGAdditiveClosure (CochainComplex V ℤ))
    (p q : ℤ) (i : M.ι) :
    biproductComplexι M p i ≫ (biproductComplex M).d p q =
      (M.X i).d p q ≫ biproductComplexι M q i :=
  biproduct.ι_map (fun k ↦ (M.X k).d p q) i

@[reassoc (attr := simp)]
theorem biproductComplex_d_π (M : DGAdditiveClosure (CochainComplex V ℤ))
    (p q : ℤ) (j : M.ι) :
    (biproductComplex M).d p q ≫ biproductComplexπ M q j =
      biproductComplexπ M p j ≫ (M.X j).d p q :=
  biproduct.map_π (fun k ↦ (M.X k).d p q) j

/-- Degree-`n` matrix morphisms `M ⟶ N` correspond `R`-linearly to degree-`n` cochains between
their degreewise biproduct complexes. -/
noncomputable def additiveClosureCochainEquiv (M N : DGAdditiveClosure (CochainComplex V ℤ))
    (n : ℤ) : DGHom R n M N ≃ₗ[R] DGHom R n (biproductComplex M) (biproductComplex N) where
  toFun f :=
    (Cochain.mk fun p q hpq ↦
      ∑ i : M.ι, ∑ j : N.ι,
        biproductComplexπ M p i ≫
          ((DGAdditiveClosure.dgHomEquiv R M N n f i j :
              Cochain (M.X i) (N.X j) n).v p q hpq) ≫
            biproductComplexι N q j :
      ModuleCat.of R (Cochain (biproductComplex M) (biproductComplex N) n))
  invFun z :=
    (DGAdditiveClosure.dgHomEquiv R M N n).symm fun i j ↦
      (Cochain.mk fun p q hpq ↦
        biproductComplexι M p i ≫
          (z : Cochain (biproductComplex M) (biproductComplex N) n).v p q hpq ≫
            biproductComplexπ N q j :
        ModuleCat.of R (Cochain (M.X i) (N.X j) n))
  left_inv f := by
    apply (DGAdditiveClosure.dgHomEquiv R M N n).injective
    funext i₀ j₀
    rw [LinearEquiv.apply_symm_apply]
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    simp only [Cochain.mk_v, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [biproductComplexι_π_ne N q hj]
      · simp
    · intro i _ hi
      rw [Finset.sum_eq_zero]
      intro j _
      simp [biproductComplexι_π_ne_assoc M p (Ne.symm hi)]
    · simp
  right_inv z := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    dsimp only
    rw [Cochain.mk_v]
    simp only [LinearEquiv.apply_symm_apply, Cochain.mk_v]
    apply biproductComplex_hom_ext'
    intro i₀
    apply biproductComplex_hom_ext
    intro j₀
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [biproductComplexι_π_ne N q hj]
      · simp
    · intro i _ hi
      rw [Finset.sum_eq_zero]
      intro j _
      simp [biproductComplexι_π_ne_assoc M p (Ne.symm hi)]
    · simp
  map_add' f g := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    have hadd : ∀ (i : M.ι) (j : N.ι) (u v : DGHom R n (M.X i) (N.X j)),
        ((u + v : Cochain (M.X i) (N.X j) n).v p q hpq) =
          (u : Cochain (M.X i) (N.X j) n).v p q hpq +
          (v : Cochain (M.X i) (N.X j) n).v p q hpq :=
      fun _ _ u v ↦ Cochain.add_v u v p q hpq
    rw [Cochain.add_v, Cochain.mk_v, Cochain.mk_v, Cochain.mk_v]
    simp only [map_add, Pi.add_apply, hadd, Preadditive.comp_add, Preadditive.add_comp,
      Finset.sum_add_distrib]
  map_smul' r f := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    have hsmul : ∀ (i : M.ι) (j : N.ι) (u : DGHom R n (M.X i) (N.X j)),
        ((r • u : Cochain (M.X i) (N.X j) n).v p q hpq) =
          r • (u : Cochain (M.X i) (N.X j) n).v p q hpq :=
      fun _ _ u ↦ Cochain.smul_v r u p q hpq
    rw [Cochain.smul_v, Cochain.mk_v, Cochain.mk_v]
    simp only [map_smul, Pi.smul_apply, hsmul, Linear.comp_smul, Linear.smul_comp, Finset.smul_sum,
      RingHom.id_apply]

/-- Component formula for `additiveClosureCochainEquiv R M N n f` in degrees `(p, q)`. -/
theorem additiveClosureCochainEquiv_v {M N : DGAdditiveClosure (CochainComplex V ℤ)} {n : ℤ}
    (f : DGHom R n M N) (p q : ℤ) (hpq : p + n = q) :
    (additiveClosureCochainEquiv R M N n f :
        Cochain (biproductComplex M) (biproductComplex N) n).v p q hpq =
      ∑ i : M.ι, ∑ j : N.ι,
        biproductComplexπ M p i ≫
          ((DGAdditiveClosure.dgHomEquiv R M N n f i j :
              Cochain (M.X i) (N.X j) n).v p q hpq) ≫
            biproductComplexι N q j := by
  dsimp only [additiveClosureCochainEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact Cochain.mk_v _ p q hpq

@[reassoc (attr := simp)]
theorem ι_additiveClosureCochainEquiv_v_π {M N : DGAdditiveClosure (CochainComplex V ℤ)} {n : ℤ}
    (f : DGHom R n M N) (p q : ℤ) (hpq : p + n = q) (i₀ : M.ι) (j₀ : N.ι) :
    biproductComplexι M p i₀ ≫
      (additiveClosureCochainEquiv R M N n f :
        Cochain (biproductComplex M) (biproductComplex N) n).v p q hpq ≫
      biproductComplexπ N q j₀ =
      ((DGAdditiveClosure.dgHomEquiv R M N n f i₀ j₀ :
          Cochain (M.X i₀) (N.X j₀) n).v p q hpq) := by
  rw [additiveClosureCochainEquiv_v]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      simp [biproductComplexι_π_ne N q hj]
    · simp
  · intro i _ hi
    rw [Finset.sum_eq_zero]
    intro j _
    simp [biproductComplexι_π_ne_assoc M p (Ne.symm hi)]
  · simp

/-- `additiveClosureCochainEquiv` commutes with the DG differentials. -/
theorem additiveClosureCochainEquiv_dgDifferential
    {M N : DGAdditiveClosure (CochainComplex V ℤ)} (n : ℤ) (f : DGHom R n M N) :
    additiveClosureCochainEquiv R M N (n + 1) (dgDifferential R n f) =
      dgDifferential R n (additiveClosureCochainEquiv R M N n f) := by
  rw [dgDifferential_linearHomComplex]
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  apply biproductComplex_hom_ext'
  intro i₀
  apply biproductComplex_hom_ext
  intro j₀
  rw [Category.assoc, ι_additiveClosureCochainEquiv_v_π,
    DGAdditiveClosure.dgHomEquiv_dgDifferential, dgDifferential_linearHomComplex]
  rw [δ_v n (n + 1) rfl _ p q hpq (p + n) (p + 1) (by omega) rfl,
    δ_v n (n + 1) rfl _ p q hpq (p + n) (p + 1) (by omega) rfl]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc, biproductComplex_d_π, biproductComplexι_d_assoc,
    ι_additiveClosureCochainEquiv_v_π_assoc, ι_additiveClosureCochainEquiv_v_π]

/-- `additiveClosureCochainEquiv` sends the DG identity of `M` to the DG identity of
`biproductComplex M`. -/
theorem additiveClosureCochainEquiv_dgId (M : DGAdditiveClosure (CochainComplex V ℤ)) :
    additiveClosureCochainEquiv R M M 0 (dgId R M) = dgId R (biproductComplex M) := by
  rw [dgId_linearHomComplex]
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain rfl : q = p := by omega
  apply biproductComplex_hom_ext'
  intro i₀
  apply biproductComplex_hom_ext
  intro j₀
  classical
  rw [Category.assoc, ι_additiveClosureCochainEquiv_v_π, DGAdditiveClosure.dgHomEquiv_dgId]
  rcases eq_or_ne i₀ j₀ with rfl | hne
  · simp [dgId_linearHomComplex]
  · simp [Pi.single_eq_of_ne (Ne.symm hne), biproductComplexι_π_ne M q hne]

/-- `additiveClosureCochainEquiv` preserves DG composition. -/
theorem additiveClosureCochainEquiv_dgComp
    {L M N : DGAdditiveClosure (CochainComplex V ℤ)} {p q n : ℤ}
    (f : DGHom R p L M) (g : DGHom R q M N) (h : p + q = n) :
    additiveClosureCochainEquiv R L N n (dgComp R f g h) =
      dgComp R (additiveClosureCochainEquiv R L M p f)
        (additiveClosureCochainEquiv R M N q g) h := by
  refine Cochain.ext _ _ fun x w hxw ↦ ?_
  apply biproductComplex_hom_ext'
  intro i₀
  apply biproductComplex_hom_ext
  intro k₀
  rw [Category.assoc, ι_additiveClosureCochainEquiv_v_π, DGAdditiveClosure.dgHomEquiv_dgComp,
    dgComp_v R _ _ h x (x + p) w rfl (by omega)]
  have hsum :
      ((∑ j : M.ι, dgComp R (DGAdditiveClosure.dgHomEquiv R L M p f i₀ j)
          (DGAdditiveClosure.dgHomEquiv R M N q g j k₀) h :
          Cochain (L.X i₀) (N.X k₀) n).v x w hxw) =
        ∑ j : M.ι,
          (dgComp R (DGAdditiveClosure.dgHomEquiv R L M p f i₀ j)
            (DGAdditiveClosure.dgHomEquiv R M N q g j k₀) h :
            Cochain (L.X i₀) (N.X k₀) n).v x w hxw := by
    classical
    induction (Finset.univ : Finset M.ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Cochain.add_v _ _ x w hxw).trans (congrArg _ ih)
  rw [hsum]
  simp only [dgComp_v R _ _ h x (x + p) w rfl (by omega), ← Finset.smul_sum,
    Linear.comp_units_smul, Linear.units_smul_comp]
  congr 1
  calc
    ∑ j : M.ι,
        (DGAdditiveClosure.dgHomEquiv R L M p f i₀ j :
            Cochain (L.X i₀) (M.X j) p).v x (x + p) rfl ≫
          (DGAdditiveClosure.dgHomEquiv R M N q g j k₀ :
              Cochain (M.X j) (N.X k₀) q).v (x + p) w (by omega)
      = ∑ j : M.ι,
          (biproductComplexι L x i₀ ≫
            (additiveClosureCochainEquiv R L M p f :
              Cochain (biproductComplex L) (biproductComplex M) p).v x (x + p) rfl ≫
            biproductComplexπ M (x + p) j) ≫
          (biproductComplexι M (x + p) j ≫
            (additiveClosureCochainEquiv R M N q g :
              Cochain (biproductComplex M) (biproductComplex N) q).v (x + p) w (by omega) ≫
            biproductComplexπ N w k₀) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ι_additiveClosureCochainEquiv_v_π, ι_additiveClosureCochainEquiv_v_π]
    _ = biproductComplexι L x i₀ ≫
          (additiveClosureCochainEquiv R L M p f :
            Cochain (biproductComplex L) (biproductComplex M) p).v x (x + p) rfl ≫
          (∑ j : M.ι, biproductComplexπ M (x + p) j ≫
            biproductComplexι M (x + p) j) ≫
          (additiveClosureCochainEquiv R M N q g :
            Cochain (biproductComplex M) (biproductComplex N) q).v (x + p) w (by omega) ≫
          biproductComplexπ N w k₀ := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = _ := by
          simp only [biproductComplex_total, Category.id_comp, Category.assoc]

variable (V) in
/-- The DG functor evaluating formal finite direct sums of cochain complexes as degreewise
biproducts. -/
@[expose]
noncomputable def dgAdditiveClosureToCochainComplex :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGAdditiveClosure (CochainComplex V ℤ)) (CochainComplex V ℤ) :=
  EnrichedFunctor.ofDGMap biproductComplex
    (fun {M N} n ↦ (additiveClosureCochainEquiv R M N n).toLinearMap)
    (fun n f ↦ additiveClosureCochainEquiv_dgDifferential R n f)
    (fun M ↦ additiveClosureCochainEquiv_dgId R M)
    (fun f g h ↦ additiveClosureCochainEquiv_dgComp R f g h)

@[simp]
theorem dgAdditiveClosureToCochainComplex_obj (M : DGAdditiveClosure (CochainComplex V ℤ)) :
    (dgAdditiveClosureToCochainComplex R V).obj M = biproductComplex M :=
  rfl

/-- Action of `dgAdditiveClosureToCochainComplex R V` on homogeneous morphisms is given by
`additiveClosureCochainEquiv`. -/
theorem dgMap_dgAdditiveClosureToCochainComplex
    {M N : DGAdditiveClosure (CochainComplex V ℤ)} {n : ℤ} (f : DGHom R n M N) :
    (dgAdditiveClosureToCochainComplex R V).dgMap n f = additiveClosureCochainEquiv R M N n f :=
  (EnrichedFunctor.dgMap_apply _ f).trans rfl

/-- `dgAdditiveClosureToCochainComplex R V` induces an isomorphism on Hom cochain complexes. -/
instance isIso_dgAdditiveClosureToCochainComplex_map
    (M N : DGAdditiveClosure (CochainComplex V ℤ)) :
    IsIso ((dgAdditiveClosureToCochainComplex R V).map M N) :=
  have (n : ℤ) : IsIso (((dgAdditiveClosureToCochainComplex R V).map M N).f n) :=
    (additiveClosureCochainEquiv R M N n).toModuleIso.isIso_hom
  HomologicalComplex.Hom.isIso_of_components _

end AdditiveClosureEvaluation

/-! ### 2. Perturbing a Cochain Complex by a Maurer–Cartan Twist -/

section TwistedEvaluation

variable (R : Type v) [CommRing R]
variable {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]

/-- The cochain complex obtained by adding a Maurer–Cartan degree-one cochain `T.twist` to the
differential of `T.obj`. -/
@[expose]
noncomputable def twistComplex (T : DGTwistedObject R (CochainComplex V ℤ)) :
    CochainComplex V ℤ where
  X p := T.obj.X p
  d p q := if h : p + 1 = q then T.obj.d p q + (T.twist : Cochain T.obj T.obj 1).v p q h else 0
  shape p q hpq := by
    simp only [ComplexShape.up_Rel] at hpq
    simp [hpq]
  d_comp_d' p q r hpq hqr := by
    simp only [ComplexShape.up_Rel] at hpq hqr
    rw [dite_eq_left hpq, dite_eq_left hqr]
    have hmc := Cochain.congr_v
      ((dgDifferential_linearHomComplex R 1 T.twist).symm.trans T.dgDifferential_twist) p r
      (by omega)
    rw [δ_v 1 (1 + 1) rfl (T.twist : Cochain T.obj T.obj 1) p r (by omega) q q (by omega) hpq,
      dgComp_v R T.twist T.twist rfl p q r hpq hqr] at hmc
    have h2 : ((1 + 1 : ℤ)).negOnePow = 1 := rfl
    have h1 : (1 * 1 : ℤ).negOnePow = -1 := rfl
    rw [h2, one_smul, h1, Units.neg_smul, one_smul] at hmc
    calc
      (T.obj.d p q + (T.twist : Cochain T.obj T.obj 1).v p q hpq) ≫
          (T.obj.d q r + (T.twist : Cochain T.obj T.obj 1).v q r hqr)
        = T.obj.d p q ≫ T.obj.d q r +
            ((T.twist : Cochain T.obj T.obj 1).v p q hpq ≫ T.obj.d q r +
              T.obj.d p q ≫ (T.twist : Cochain T.obj T.obj 1).v q r hqr) +
            (T.twist : Cochain T.obj T.obj 1).v p q hpq ≫
              (T.twist : Cochain T.obj T.obj 1).v q r hqr := by
            simp only [Preadditive.add_comp, Preadditive.comp_add]
            abel
      _ = 0 := by
            rw [T.obj.d_comp_d p q r, zero_add, hmc, neg_add_cancel]

/-- Degree-`p` object of `twistComplex R T` agrees with `T.obj.X p`. -/
theorem twistComplex_X (T : DGTwistedObject R (CochainComplex V ℤ)) (p : ℤ) :
    (twistComplex R T).X p = T.obj.X p :=
  rfl

/-- Differential `(twistComplex R T).d p q` is the sum of `T.obj.d p q` and the twist component. -/
theorem twistComplex_d (T : DGTwistedObject R (CochainComplex V ℤ)) (p q : ℤ) (hpq : p + 1 = q) :
    (twistComplex R T).d p q =
      T.obj.d p q + (T.twist : Cochain T.obj T.obj 1).v p q hpq :=
  dite_eq_left hpq

/-- A degree-`n` morphism of twisted cochain complexes has the exact same components as a
degree-`n` cochain between the perturbed complexes. -/
noncomputable def twistCochainEquiv (T U : DGTwistedObject R (CochainComplex V ℤ)) (n : ℤ) :
    DGHom R n T U ≃ₗ[R] DGHom R n (twistComplex R T) (twistComplex R U) where
  toFun f :=
    (Cochain.mk fun p q hpq ↦
      ((DGTwistedObject.dgHomEquiv R T U n f : Cochain T.obj U.obj n).v p q hpq) :
      ModuleCat.of R (Cochain (twistComplex R T) (twistComplex R U) n))
  invFun z :=
    (DGTwistedObject.dgHomEquiv R T U n).symm
      (Cochain.mk fun p q hpq ↦
        (z : Cochain (twistComplex R T) (twistComplex R U) n).v p q hpq :
        ModuleCat.of R (Cochain T.obj U.obj n))
  left_inv f := by
    apply (DGTwistedObject.dgHomEquiv R T U n).injective
    rw [LinearEquiv.apply_symm_apply]
    refine Cochain.ext _ _ fun _ _ _ ↦ rfl
  right_inv z := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    change ((DGTwistedObject.dgHomEquiv R T U n)
      ((DGTwistedObject.dgHomEquiv R T U n).symm
        (Cochain.mk fun p q hpq ↦
          (z : Cochain (twistComplex R T) (twistComplex R U) n).v p q hpq :
          ModuleCat.of R (Cochain T.obj U.obj n))) :
      Cochain T.obj U.obj n).v p q hpq = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  map_add' f g := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    change (DGTwistedObject.dgHomEquiv R T U n (f + g) : Cochain T.obj U.obj n).v p q hpq =
      (DGTwistedObject.dgHomEquiv R T U n f : Cochain T.obj U.obj n).v p q hpq +
      (DGTwistedObject.dgHomEquiv R T U n g : Cochain T.obj U.obj n).v p q hpq
    rw [map_add, Cochain.add_v]
  map_smul' r f := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    change (DGTwistedObject.dgHomEquiv R T U n (r • f) : Cochain T.obj U.obj n).v p q hpq =
      r • (DGTwistedObject.dgHomEquiv R T U n f : Cochain T.obj U.obj n).v p q hpq
    rw [map_smul, Cochain.smul_v]

@[simp]
theorem twistCochainEquiv_v {T U : DGTwistedObject R (CochainComplex V ℤ)} {n : ℤ}
    (f : DGHom R n T U) (p q : ℤ) (hpq : p + n = q) :
    (twistCochainEquiv R T U n f : Cochain (twistComplex R T) (twistComplex R U) n).v p q hpq =
      (DGTwistedObject.dgHomEquiv R T U n f : Cochain T.obj U.obj n).v p q hpq := by
  dsimp only [twistCochainEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact Cochain.mk_v _ p q hpq

/-- `twistCochainEquiv` commutes with the DG differentials. -/
theorem twistCochainEquiv_dgDifferential
    {T U : DGTwistedObject R (CochainComplex V ℤ)} (n : ℤ) (f : DGHom R n T U) :
    twistCochainEquiv R T U (n + 1) (dgDifferential R n f) =
      dgDifferential R n (twistCochainEquiv R T U n f) := by
  rw [dgDifferential_linearHomComplex]
  refine Cochain.ext _ _ fun p r hpr ↦ ?_
  rw [twistCochainEquiv_v, DGTwistedObject.dgHomEquiv_dgDifferential]
  let a : Cochain T.obj U.obj (n + 1) :=
    dgDifferential R n (DGTwistedObject.dgHomEquiv R T U n f)
  let b : Cochain T.obj U.obj (n + 1) :=
    dgComp R (DGTwistedObject.dgHomEquiv R T U n f) U.twist rfl
  let c : Cochain T.obj U.obj (n + 1) :=
    dgComp R T.twist (DGTwistedObject.dgHomEquiv R T U n f) (add_comm 1 n)
  have hsub : (a + n.negOnePow • b - c).v p r hpr =
      a.v p r hpr + n.negOnePow • b.v p r hpr - c.v p r hpr := by
    rw [Cochain.sub_v, Cochain.add_v, Cochain.units_smul_v]
  change (a + n.negOnePow • b - c).v p r hpr = _
  rw [hsub]
  dsimp only [a, b, c]
  rw [dgDifferential_linearHomComplex,
    δ_v n (n + 1) rfl _ p r hpr (p + n) (p + 1) (by omega) rfl,
    δ_v n (n + 1) rfl _ p r hpr (p + n) (p + 1) (by omega) rfl,
    dgComp_v R _ _ rfl p (p + n) r rfl (by omega),
    dgComp_v R _ _ (add_comm 1 n) p (p + 1) r rfl (by omega),
    twistComplex_d R U (p + n) r (by omega),
    twistComplex_d R T p (p + 1) rfl]
  change _ =
    (DGTwistedObject.dgHomEquiv R T U n f : Cochain T.obj U.obj n).v p (p + n) rfl ≫
      (U.obj.d (p + n) r + (U.twist : Cochain U.obj U.obj 1).v (p + n) r (by omega)) +
    (n + 1).negOnePow •
      ((T.obj.d p (p + 1) + (T.twist : Cochain T.obj T.obj 1).v p (p + 1) rfl) ≫
        (DGTwistedObject.dgHomEquiv R T U n f : Cochain T.obj U.obj n).v (p + 1) r (by omega))
  simp only [Preadditive.comp_add, Preadditive.add_comp, smul_add, smul_smul, mul_one, one_mul,
    Int.units_mul_self, one_smul, Int.negOnePow_succ, Units.neg_smul, sub_eq_add_neg]
  abel

variable (V) in
/-- The DG functor sending a twisted cochain complex `(K, δ)` to the perturbed complex
`(K, d + δ)`. -/
@[expose]
noncomputable def dgTwistedToCochainComplex :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGTwistedObject R (CochainComplex V ℤ)) (CochainComplex V ℤ) :=
  EnrichedFunctor.ofDGMap (twistComplex R)
    (fun {T U} n ↦ (twistCochainEquiv R T U n).toLinearMap)
    (fun n f ↦ twistCochainEquiv_dgDifferential R n f)
    (fun T ↦ by
      rw [LinearEquiv.coe_toLinearMap, dgId_linearHomComplex]
      refine Cochain.ext _ _ fun p q hpq ↦ ?_
      obtain rfl : q = p := by omega
      rw [twistCochainEquiv_v, DGTwistedObject.dgHomEquiv_dgId, dgId_linearHomComplex]
      change (Cochain.ofHom (𝟙 T.obj)).v q q hpq = (Cochain.ofHom (𝟙 (twistComplex R T))).v q q hpq
      rw [Cochain.ofHom_v, Cochain.ofHom_v]
      rfl)
    (fun f g h ↦ by
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
      refine Cochain.ext _ _ fun x w hxw ↦ ?_
      rw [twistCochainEquiv_v, DGTwistedObject.dgHomEquiv_dgComp,
        dgComp_v R _ _ h x (x + _) w rfl (by omega),
        dgComp_v R _ _ h x (x + _) w rfl (by omega),
        twistCochainEquiv_v, twistCochainEquiv_v]
      rfl)

@[simp]
theorem dgTwistedToCochainComplex_obj (T : DGTwistedObject R (CochainComplex V ℤ)) :
    (dgTwistedToCochainComplex R V).obj T = twistComplex R T :=
  rfl

/-- Action of `dgTwistedToCochainComplex R V` on homogeneous morphisms is given by
`twistCochainEquiv`. -/
theorem dgMap_dgTwistedToCochainComplex {T U : DGTwistedObject R (CochainComplex V ℤ)} {n : ℤ}
    (f : DGHom R n T U) :
    (dgTwistedToCochainComplex R V).dgMap n f = twistCochainEquiv R T U n f :=
  (EnrichedFunctor.dgMap_apply _ f).trans rfl

/-- `dgTwistedToCochainComplex R V` induces an isomorphism on Hom cochain complexes. -/
instance isIso_dgTwistedToCochainComplex_map (T U : DGTwistedObject R (CochainComplex V ℤ)) :
    IsIso ((dgTwistedToCochainComplex R V).map T U) :=
  have (n : ℤ) : IsIso (((dgTwistedToCochainComplex R V).map T U).f n) :=
    (twistCochainEquiv R T U n).toModuleIso.isIso_hom
  HomologicalComplex.Hom.isIso_of_components _

end TwistedEvaluation

/-! ### 3. Totalization DG Functor and Explicit Quasi-Inverse on `H⁰` -/

section IsIsoFunctoriality

variable {R : Type v} [CommRing R]

/-- Action of a composition of DG functors on homogeneous morphisms. -/
theorem dgMap_comp {C D E : Type*} [DGCategory R C] [DGCategory R D] [DGCategory R E]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D E)
    {X Y : C} (n : ℤ) (f : DGHom R n X Y) :
    (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).dgMap n f = G.dgMap n (F.dgMap n f) := by
  rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.comp_map]
  change ((G.map (F.obj X) (F.obj Y)).f n).hom (((F.map X Y).f n).hom f) = _
  rw [← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply]

/-- Passing to `DGAdditiveClosure` preserves the property of being an isomorphism on Hom
complexes. -/
theorem isIso_mapDGAdditiveClosure_map {C D : Type*} [DGCategory R C] [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : ∀ X Y : C, IsIso (F.map X Y)) (M N : DGAdditiveClosure C) :
    IsIso (F.mapDGAdditiveClosure.map M N) := by
  have (n : ℤ) : IsIso ((F.mapDGAdditiveClosure.map M N).f n) := by
    have hcomp : ∀ (i : M.ι) (j : N.ι), IsIso ((F.map (M.X i) (N.X j)).f n) :=
      fun i j ↦ have := hF (M.X i) (N.X j); inferInstance
    let eij (i : M.ι) (j : N.ι) :
        DGHom R n (M.X i) (N.X j) ≃ₗ[R] DGHom R n (F.obj (M.X i)) (F.obj (N.X j)) :=
      have := hcomp i j
      (asIso ((F.map (M.X i) (N.X j)).f n)).toLinearEquiv
    let e : DGHom R n M N ≃ₗ[R]
        DGHom R n (F.mapDGAdditiveClosure.obj M) (F.mapDGAdditiveClosure.obj N) :=
      (DGAdditiveClosure.dgHomEquiv R M N n).trans <|
        (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun j ↦ eij i j).trans
          (DGAdditiveClosure.dgHomEquiv R
            (F.mapDGAdditiveClosure.obj M) (F.mapDGAdditiveClosure.obj N) n).symm
    have he : (F.mapDGAdditiveClosure.map M N).f n = e.toModuleIso.hom := by
      ext f
      apply (DGAdditiveClosure.dgHomEquiv R
        (F.mapDGAdditiveClosure.obj M) (F.mapDGAdditiveClosure.obj N) n).injective
      funext i j
      rw [← EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_mapDGAdditiveClosure,
        EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom]
      simp only [e, eij, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
          LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.piCongrRight_apply,
        Iso.toLinearEquiv_apply, asIso_hom, ← EnrichedFunctor.dgMap_apply]
    rw [he]
    exact e.toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Passing to `DGTwistedObject` preserves the property of being an isomorphism on Hom
complexes. -/
theorem isIso_mapDGTwistedObject_map {C D : Type*} [DGCategory R C] [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : ∀ X Y : C, IsIso (F.map X Y)) (T U : DGTwistedObject R C) :
    IsIso (F.mapDGTwistedObject.map T U) := by
  have (n : ℤ) : IsIso ((F.mapDGTwistedObject.map T U).f n) := by
    have := hF T.obj U.obj
    let e0 : DGHom R n T.obj U.obj ≃ₗ[R] DGHom R n (F.obj T.obj) (F.obj U.obj) :=
      (asIso ((F.map T.obj U.obj).f n)).toLinearEquiv
    let e : DGHom R n T U ≃ₗ[R]
        DGHom R n (F.mapDGTwistedObject.obj T) (F.mapDGTwistedObject.obj U) :=
      (DGTwistedObject.dgHomEquiv R T U n).trans <|
        e0.trans (DGTwistedObject.dgHomEquiv R
          (F.mapDGTwistedObject.obj T) (F.mapDGTwistedObject.obj U) n).symm
    have he : (F.mapDGTwistedObject.map T U).f n = e.toModuleIso.hom := by
      ext f
      apply (DGTwistedObject.dgHomEquiv R
        (F.mapDGTwistedObject.obj T) (F.mapDGTwistedObject.obj U) n).injective
      rw [← EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_mapDGTwistedObject,
        EnrichedFunctor.dgHomEquiv_mapDGTwistedObjectHom]
      simp only [e, e0, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
          LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Iso.toLinearEquiv_apply, asIso_hom,
        ← EnrichedFunctor.dgMap_apply]
    rw [he]
    exact e.toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

end IsIsoFunctoriality

section HomotopyQuasiInverse

variable (R : Type v) [CommRing R]
variable (V : Type u) [Category.{v} V] [Preadditive V] [Linear R V]

/-- Evaluating `homotopyCategoryToDGHomotopyCategory` on `quotient.obj (underlying R X)` recovers
`X`. -/
theorem homotopyCategoryToDGHomotopyCategory_obj_underlying
    (X : DGHomotopyCategory R (CochainComplex V ℤ)) :
    (homotopyCategoryToDGHomotopyCategory R V).obj
        ((HomotopyCategory.quotient V (.up ℤ)).obj (DGHomotopyCategory.underlying R X)) = X :=
  DGHomotopyCategory.of_underlying R X

/-- `homotopyCategoryToDGHomotopyCategory R V` is an additive functor. -/
instance instAdditiveHomotopyCategoryToDGHomotopyCategory :
    (homotopyCategoryToDGHomotopyCategory R V).Additive where
  map_add {X Y} f g := by
    obtain ⟨F, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    obtain ⟨G, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient V _).map_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient V _).map_surjective g
    rw [← Functor.map_add]
    refine (homotopyCategoryToDGHomotopyCategory_map_quotient_map R (f + g)).trans ?_
    refine Eq.trans ?_
      (congrArg₂ (· + ·)
        (homotopyCategoryToDGHomotopyCategory_map_quotient_map R f)
        (homotopyCategoryToDGHomotopyCategory_map_quotient_map R g)).symm
    simp only [map_add, Submodule.coe_add]
    exact DGHomotopyCategory.homOf_add R _ _ _ _

/-- Explicit quasi-inverse `H⁰(Ch(V)) ⥤ K(V)` to `homotopyCategoryToDGHomotopyCategory R V`,
acting strictly on objects (`of R K ↦ quotient.obj K`). -/
@[expose]
noncomputable def dgHomotopyToHomotopyCategory :
    DGHomotopyCategory R (CochainComplex V ℤ) ⥤ HomotopyCategory V (.up ℤ) where
  obj X := (HomotopyCategory.quotient V (.up ℤ)).obj (DGHomotopyCategory.underlying R X)
  map {X Y} f :=
    (homotopyCategoryToDGHomotopyCategory R V).preimage
      (eqToHom (homotopyCategoryToDGHomotopyCategory_obj_underlying R V X) ≫ f ≫
        eqToHom (homotopyCategoryToDGHomotopyCategory_obj_underlying R V Y).symm)
  map_id X := by
    apply (homotopyCategoryToDGHomotopyCategory R V).map_injective
    simp only [Functor.map_preimage, Category.id_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id]
  map_comp {X Y Z} f g := by
    apply (homotopyCategoryToDGHomotopyCategory R V).map_injective
    simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

@[simp]
theorem dgHomotopyToHomotopyCategory_obj_of (K : CochainComplex V ℤ) :
    (dgHomotopyToHomotopyCategory R V).obj (DGHomotopyCategory.of R K) =
      (HomotopyCategory.quotient V (.up ℤ)).obj K :=
  rfl

@[simp]
theorem dgHomotopyToHomotopyCategory_map_homOf {F G : CochainComplex V ℤ}
    (z : DGHom R 0 F G) (hz : z ∈ dgCycles R F G) :
    (dgHomotopyToHomotopyCategory R V).map (DGHomotopyCategory.homOf R z hz) =
      (HomotopyCategory.quotient V (.up ℤ)).map
        ((cochainHomLinearEquivDGCycles R F G).symm ⟨z, hz⟩) := by
  apply (homotopyCategoryToDGHomotopyCategory R V).map_injective
  dsimp only [dgHomotopyToHomotopyCategory]
  rw [Functor.map_preimage]
  change 𝟙 _ ≫ DGHomotopyCategory.homOf R z hz ≫ 𝟙 _ =
    (homotopyCategoryToDGHomotopyCategory R V).map
      ((HomotopyCategory.quotient V (.up ℤ)).map
        ((cochainHomLinearEquivDGCycles R F G).symm ⟨z, hz⟩))
  rw [Category.id_comp, Category.comp_id, homotopyCategoryToDGHomotopyCategory_map_quotient_map]
  simp only [LinearEquiv.apply_symm_apply]

/-- `dgHomotopyToHomotopyCategory` followed by `homotopyCategoryToDGHomotopyCategory` is
naturally isomorphic to the identity. -/
noncomputable def dgHomotopyToHomotopyCategoryCompIso :
    dgHomotopyToHomotopyCategory R V ⋙ homotopyCategoryToDGHomotopyCategory R V ≅
      𝟭 (DGHomotopyCategory R (CochainComplex V ℤ)) :=
  NatIso.ofComponents
    (fun X ↦ eqToIso (homotopyCategoryToDGHomotopyCategory_obj_underlying R V X))
    fun {X Y} f ↦ by
      dsimp only [Functor.comp_map, Functor.id_map, dgHomotopyToHomotopyCategory, eqToIso.hom]
      rw [Functor.map_preimage, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]

/-- `dgHomotopyToHomotopyCategory R V` is a full functor. -/
instance instFullDGHomotopyToHomotopyCategory :
    (dgHomotopyToHomotopyCategory R V).Full where
  map_surjective {X Y} g := by
    refine ⟨eqToHom (homotopyCategoryToDGHomotopyCategory_obj_underlying R V X).symm ≫
      (homotopyCategoryToDGHomotopyCategory R V).map g ≫
      eqToHom (homotopyCategoryToDGHomotopyCategory_obj_underlying R V Y), ?_⟩
    apply (homotopyCategoryToDGHomotopyCategory R V).map_injective
    dsimp only [dgHomotopyToHomotopyCategory]
    simp only [Functor.map_preimage, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `dgHomotopyToHomotopyCategory R V` is a faithful functor. -/
instance instFaithfulDGHomotopyToHomotopyCategory :
    (dgHomotopyToHomotopyCategory R V).Faithful where
  map_injective {X Y} f g h := by
    have h' := congrArg (homotopyCategoryToDGHomotopyCategory R V).map h
    dsimp only [dgHomotopyToHomotopyCategory] at h'
    rw [Functor.map_preimage, Functor.map_preimage] at h'
    have h'' := congrArg
      (fun u ↦ eqToHom (homotopyCategoryToDGHomotopyCategory_obj_underlying R V X).symm ≫
        u ≫ eqToHom (homotopyCategoryToDGHomotopyCategory_obj_underlying R V Y)) h'
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h''

/-- `dgHomotopyToHomotopyCategory R V` is an additive functor. -/
instance instAdditiveDGHomotopyToHomotopyCategory :
    (dgHomotopyToHomotopyCategory R V).Additive where
  map_add {X Y} f g := by
    apply (homotopyCategoryToDGHomotopyCategory R V).map_injective
    rw [(homotopyCategoryToDGHomotopyCategory R V).map_add]
    dsimp only [dgHomotopyToHomotopyCategory]
    simp only [Functor.map_preimage, Preadditive.comp_add, Preadditive.add_comp]
    rfl

/-- `dgHomotopyToHomotopyCategory R V` is an `R`-linear functor. -/
instance instLinearDGHomotopyToHomotopyCategory :
    (dgHomotopyToHomotopyCategory R V).Linear R where
  map_smul {X Y} f r := by
    apply (homotopyCategoryToDGHomotopyCategory R V).map_injective
    rw [Functor.Linear.map_smul (F := homotopyCategoryToDGHomotopyCategory R V)]
    dsimp only [dgHomotopyToHomotopyCategory]
    simp only [Functor.map_preimage, Linear.comp_smul, Linear.smul_comp]
    rfl

end HomotopyQuasiInverse

section TotalizationFunctor

variable (R : Type v) [CommRing R]
variable (V : Type u) [Category.{v} V] [Preadditive V] [Linear R V] [HasFiniteBiproducts V]

/-- The **totalization DG functor** from twisted complexes of cochain complexes in `V` to
cochain complexes in `V`, obtained by evaluating formal shifts, formal finite direct sums, and
Maurer–Cartan twists. -/
@[expose]
noncomputable def dgTwistedComplexToCochainComplex :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
      (CochainComplex V ℤ) :=
  ((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject.comp _
      (dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).comp _
    (dgTwistedToCochainComplex R V)

/-- Underlying cochain complex of a twisted complex over `CochainComplex V ℤ`. -/
noncomputable abbrev totObj
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) :
    CochainComplex V ℤ :=
  (dgTwistedComplexToCochainComplex R V).obj P

/-- `dgTwistedComplexToCochainComplex R V` induces an isomorphism on Hom cochain complexes. -/
instance isIso_dgTwistedComplexToCochainComplex_map
    (P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) :
    IsIso ((dgTwistedComplexToCochainComplex R V).map P Q) := by
  have h1 :
      IsIso (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).map
        P Q) :=
    isIso_mapDGTwistedObject_map _ (fun M N ↦ isIso_mapDGAdditiveClosure_map _
      (fun X Y ↦ inferInstance) M N) P Q
  have h2 :
      IsIso (((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).map
        (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).obj P)
        (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).obj Q)) :=
    isIso_mapDGTwistedObject_map _ (fun M N ↦ inferInstance) _ _
  change IsIso ((((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).map
      P Q ≫
    ((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).map _ _) ≫
    (dgTwistedToCochainComplex R V).map _ _)
  infer_instance

/-- Degree-`p` object of `totObj R V P` as a finite biproduct of shifted summands. -/
theorem totObj_X
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) (p : ℤ) :
    (totObj R V P).X p = ⨁ fun i : P.obj.ι ↦ ((P.obj.X i).obj⟦(P.obj.X i).shift⟧).X p :=
  rfl

/-- Canonical inclusion of the `i`-th summand into `(totObj R V P).X p`. -/
noncomputable def totι
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p : ℤ) (i : P.obj.ι) :
    ((P.obj.X i).obj⟦(P.obj.X i).shift⟧).X p ⟶ (totObj R V P).X p :=
  biproduct.ι (fun k : P.obj.ι ↦ ((P.obj.X k).obj⟦(P.obj.X k).shift⟧).X p) i

/-- Canonical projection from `(totObj R V P).X p` onto its `i`-th summand. -/
noncomputable def totπ
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p : ℤ) (i : P.obj.ι) :
    (totObj R V P).X p ⟶ ((P.obj.X i).obj⟦(P.obj.X i).shift⟧).X p :=
  biproduct.π (fun k : P.obj.ι ↦ ((P.obj.X k).obj⟦(P.obj.X k).shift⟧).X p) i

/-- Universal morphism out of `(totObj R V P).X p` specified on summands. -/
noncomputable def totDesc
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p : ℤ) {Z : V}
    (f : ∀ i : P.obj.ι, ((P.obj.X i).obj⟦(P.obj.X i).shift⟧).X p ⟶ Z) :
    (totObj R V P).X p ⟶ Z :=
  biproduct.desc f

@[reassoc (attr := simp)]
theorem totι_totπ_self
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p : ℤ) (i : P.obj.ι) :
    totι R V P p i ≫ totπ R V P p i = 𝟙 _ :=
  biproduct.ι_π_self _ i

@[reassoc (attr := simp)]
theorem totι_totπ_ne
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p : ℤ) {i j : P.obj.ι} (h : i ≠ j) :
    totι R V P p i ≫ totπ R V P p j = 0 :=
  biproduct.ι_π_ne _ h

@[reassoc (attr := simp)]
theorem totι_totDesc
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p : ℤ) {Z : V}
    (f : ∀ i : P.obj.ι, ((P.obj.X i).obj⟦(P.obj.X i).shift⟧).X p ⟶ Z) (i : P.obj.ι) :
    totι R V P p i ≫ totDesc R V P p f = f i :=
  biproduct.ι_desc f i

/-- Morphisms out of `(totObj R V P).X p` are determined by precomposition with `totι`. -/
theorem tot_hom_ext'
    {P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    {p : ℤ} {Z : V} {f g : (totObj R V P).X p ⟶ Z}
    (h : ∀ i : P.obj.ι, totι R V P p i ≫ f = totι R V P p i ≫ g) : f = g :=
  biproduct.hom_ext' f g h

/-- Morphisms into `(totObj R V P).X p` are determined by postcomposition with `totπ`. -/
theorem tot_hom_ext
    {P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    {p : ℤ} {Z : V} {f g : Z ⟶ (totObj R V P).X p}
    (h : ∀ j : P.obj.ι, f ≫ totπ R V P p j = g ≫ totπ R V P p j) : f = g :=
  biproduct.hom_ext f g h

/-- The biproduct idempotents `totπ R V P p i ≫ totι R V P p i` sum to the identity on
`(totObj R V P).X p`. -/
theorem tot_total
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p : ℤ) :
    ∑ i : P.obj.ι, totπ R V P p i ≫ totι R V P p i = 𝟙 ((totObj R V P).X p) :=
  biproduct.total

/-- `totπ` commutes with the degree-equality isomorphism `XIsoOfEq` on `totObj R V P`. -/
theorem totObj_XIsoOfEq_hom_totπ
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    {p q : ℤ} (hpq : p = q) (j₀ : P.obj.ι) :
    ((totObj R V P).XIsoOfEq hpq).hom ≫ totπ R V P q j₀ =
      totπ R V P p j₀ ≫ (((P.obj.X j₀).obj⟦(P.obj.X j₀).shift⟧).XIsoOfEq hpq).hom := by
  subst hpq
  simp

/-- Explicit component formula for `dgTwistedComplexToCochainComplex` on a degree-`n` morphism. -/
theorem ι_dgMap_tot_v_π
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    {n : ℤ} (f : DGHom R n P Q) (p q : ℤ) (hpq : p + n = q) (i₀ : P.obj.ι) (j₀ : Q.obj.ι) :
    totι R V P p i₀ ≫
      ((dgTwistedComplexToCochainComplex R V).dgMap n f :
        Cochain (totObj R V P) (totObj R V Q) n).v p q hpq ≫
      totπ R V Q q j₀ =
      ((P.obj.X i₀).shift * n).negOnePow •
        (DGShiftClosure.dgHomEquiv R (P.obj.X i₀) (Q.obj.X j₀) n
          (DGAdditiveClosure.dgHomEquiv R P.obj Q.obj n
            (DGTwistedObject.dgHomEquiv R P Q n f) i₀ j₀) :
          Cochain (P.obj.X i₀).obj (Q.obj.X j₀).obj
            (n + ((Q.obj.X j₀).shift - (P.obj.X i₀).shift))).v
          (p + (P.obj.X i₀).shift) (q + (Q.obj.X j₀).shift) (by omega) := by
  let MP := ((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure).obj P.obj
  let MQ := ((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure).obj Q.obj
  let TP := ((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).obj
    (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).obj P)
  let TQ := ((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).obj
    (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).obj Q)
  have h1 :
      ((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject.comp _
          (dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).dgMap n f =
        ((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).dgMap n
          (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).dgMap
            n f) :=
    dgMap_comp _ _ n f
  have hmap :
      (dgTwistedComplexToCochainComplex R V).dgMap n f =
        twistCochainEquiv R TP TQ n
          (((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).dgMap n
            (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).dgMap
              n f)) := by
    unfold dgTwistedComplexToCochainComplex
    rw [dgMap_comp, dgMap_dgTwistedToCochainComplex]
    exact congrArg (twistCochainEquiv R TP TQ n) h1
  rw [hmap]
  change biproductComplexι MP p i₀ ≫
    (twistCochainEquiv R TP TQ n _ :
      Cochain (twistComplex R TP) (twistComplex R TQ) n).v p q hpq ≫
    biproductComplexπ MQ q j₀ = _
  rw [twistCochainEquiv_v]
  change biproductComplexι MP p i₀ ≫
    (DGTwistedObject.dgHomEquiv R TP TQ n _ :
      Cochain (biproductComplex MP) (biproductComplex MQ) n).v p q hpq ≫
    biproductComplexπ MQ q j₀ = _
  rw [EnrichedFunctor.dgMap_mapDGTwistedObject, EnrichedFunctor.dgHomEquiv_mapDGTwistedObjectHom,
    dgMap_dgAdditiveClosureToCochainComplex]
  change biproductComplexι MP p i₀ ≫
    (additiveClosureCochainEquiv R MP MQ n _ :
      Cochain (biproductComplex MP) (biproductComplex MQ) n).v p q hpq ≫
    biproductComplexπ MQ q j₀ = _
  rw [ι_additiveClosureCochainEquiv_v_π, EnrichedFunctor.dgMap_mapDGTwistedObject,
    EnrichedFunctor.dgHomEquiv_mapDGTwistedObjectHom, EnrichedFunctor.dgMap_mapDGAdditiveClosure,
    EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom, DGShiftClosure.dgMap_toCochainComplex]
  exact DGShiftClosure.shiftCochainEquiv_v R _ p q hpq

/-- Diagonal component formula for the differential of `totObj R V P`. -/
theorem ι_totObj_d_π_self
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p q : ℤ) (hpq : p + 1 = q) (i₀ : P.obj.ι) :
    totι R V P p i₀ ≫ (totObj R V P).d p q ≫ totπ R V P q i₀ =
      (P.obj.X i₀).shift.negOnePow •
        (P.obj.X i₀).obj.d (p + (P.obj.X i₀).shift) (q + (P.obj.X i₀).shift) +
      ((P.obj.X i₀).shift * 1).negOnePow •
        (DGShiftClosure.dgHomEquiv R (P.obj.X i₀) (P.obj.X i₀) 1
          (DGAdditiveClosure.dgHomEquiv R P.obj P.obj 1 P.twist i₀ i₀) :
          Cochain (P.obj.X i₀).obj (P.obj.X i₀).obj
            (1 + ((P.obj.X i₀).shift - (P.obj.X i₀).shift))).v
          (p + (P.obj.X i₀).shift) (q + (P.obj.X i₀).shift) (by omega) := by
  let MP := ((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure).obj P.obj
  let TP := ((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).obj
    (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).obj P)
  let δP : Cochain (biproductComplex MP) (biproductComplex MP) 1 :=
    (dgAdditiveClosureToCochainComplex R V).dgMap 1
      (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure).dgMap 1 P.twist)
  change biproductComplexι MP p i₀ ≫ (twistComplex R TP).d p q ≫ biproductComplexπ MP q i₀ = _
  rw [twistComplex_d R TP p q hpq]
  change biproductComplexι MP p i₀ ≫ ((biproductComplex MP).d p q + δP.v p q hpq) ≫
    biproductComplexπ MP q i₀ = _
  rw [Preadditive.add_comp, Preadditive.comp_add]
  congr 1
  · rw [biproductComplexι_d_assoc, biproductComplexι_π_self, Category.comp_id]
    exact CochainComplex.shiftFunctor_obj_d' (P.obj.X i₀).obj (P.obj.X i₀).shift p q
  · dsimp only [δP]
    rw [dgMap_dgAdditiveClosureToCochainComplex, ι_additiveClosureCochainEquiv_v_π,
      EnrichedFunctor.dgMap_mapDGAdditiveClosure,
      EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom, DGShiftClosure.dgMap_toCochainComplex]
    exact DGShiftClosure.shiftCochainEquiv_v R _ p q hpq

/-- Off-diagonal component formula for the differential of `totObj R V P`. -/
theorem ι_totObj_d_π_ne
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (p q : ℤ) (hpq : p + 1 = q) {i₀ j₀ : P.obj.ι} (h : i₀ ≠ j₀) :
    totι R V P p i₀ ≫ (totObj R V P).d p q ≫ totπ R V P q j₀ =
      ((P.obj.X i₀).shift * 1).negOnePow •
        (DGShiftClosure.dgHomEquiv R (P.obj.X i₀) (P.obj.X j₀) 1
          (DGAdditiveClosure.dgHomEquiv R P.obj P.obj 1 P.twist i₀ j₀) :
          Cochain (P.obj.X i₀).obj (P.obj.X j₀).obj
            (1 + ((P.obj.X j₀).shift - (P.obj.X i₀).shift))).v
          (p + (P.obj.X i₀).shift) (q + (P.obj.X j₀).shift) (by omega) := by
  let MP := ((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure).obj P.obj
  let TP := ((dgAdditiveClosureToCochainComplex R V).mapDGTwistedObject).obj
    (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure.mapDGTwistedObject).obj P)
  let δP : Cochain (biproductComplex MP) (biproductComplex MP) 1 :=
    (dgAdditiveClosureToCochainComplex R V).dgMap 1
      (((DGShiftClosure.toCochainComplex R).mapDGAdditiveClosure).dgMap 1 P.twist)
  change biproductComplexι MP p i₀ ≫ (twistComplex R TP).d p q ≫ biproductComplexπ MP q j₀ = _
  rw [twistComplex_d R TP p q hpq]
  change biproductComplexι MP p i₀ ≫ ((biproductComplex MP).d p q + δP.v p q hpq) ≫
    biproductComplexπ MP q j₀ = _
  rw [Preadditive.add_comp, Preadditive.comp_add,
    biproductComplexι_d_assoc, biproductComplexι_π_ne MP q h, comp_zero, zero_add]
  dsimp only [δP]
  rw [dgMap_dgAdditiveClosureToCochainComplex, ι_additiveClosureCochainEquiv_v_π,
    EnrichedFunctor.dgMap_mapDGAdditiveClosure,
    EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom, DGShiftClosure.dgMap_toCochainComplex]
  exact DGShiftClosure.shiftCochainEquiv_v R _ p q hpq

/-- Cochain map `totObj R V P ⟶ totObj R V Q` induced by a closed degree-zero morphism `u`. -/
noncomputable def totMap
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    totObj R V P ⟶ totObj R V Q :=
  (cochainHomLinearEquivDGCycles R (totObj R V P) (totObj R V Q)).symm
    ⟨(dgTwistedComplexToCochainComplex R V).dgMap 0 u,
      (dgTwistedComplexToCochainComplex R V).dgMap_mem_dgCycles ((mem_dgCycles R).mpr hu)⟩

/-- Degree-`p` component of `totMap R V u hu` agrees with the degree-zero cochain evaluation of
`dgTwistedComplexToCochainComplex R V` on `u`. -/
theorem totMap_f
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) (p : ℤ) :
    (totMap R V u hu).f p =
      ((dgTwistedComplexToCochainComplex R V).dgMap 0 u :
        Cochain (totObj R V P) (totObj R V Q) 0).v p p (add_zero p) :=
  cochainHomLinearEquivDGCycles_symm_apply_f R _ p

@[simp]
theorem ι_totMap_f_π
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) (p : ℤ) (i₀ : P.obj.ι) (j₀ : Q.obj.ι) :
    totι R V P p i₀ ≫ (totMap R V u hu).f p ≫ totπ R V Q p j₀ =
      (DGShiftClosure.dgHomEquiv R (P.obj.X i₀) (Q.obj.X j₀) 0
        (DGAdditiveClosure.dgHomEquiv R P.obj Q.obj 0
          (DGTwistedObject.dgHomEquiv R P Q 0 u) i₀ j₀) :
        Cochain (P.obj.X i₀).obj (Q.obj.X j₀).obj
          (0 + ((Q.obj.X j₀).shift - (P.obj.X i₀).shift))).v
        (p + (P.obj.X i₀).shift) (p + (Q.obj.X j₀).shift) (by omega) := by
  rw [totMap_f, ι_dgMap_tot_v_π R V u p p (add_zero p) i₀ j₀, mul_zero, Int.negOnePow_zero,
    one_smul]

/-- The **totalization functor on homotopy categories** `H⁰(Tw(Ch(V))) ⥤ K(V)`. -/
@[expose]
noncomputable def totHomotopyFunctor :
    DGHomotopyCategory R
        (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) ⥤
      HomotopyCategory V (.up ℤ) :=
  (dgTwistedComplexToCochainComplex R V).mapDGHomotopyCategory ⋙
    dgHomotopyToHomotopyCategory R V

@[simp]
theorem totHomotopyFunctor_obj_of
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) :
    (totHomotopyFunctor R V).obj (DGHomotopyCategory.of R P) =
      (HomotopyCategory.quotient V (.up ℤ)).obj (totObj R V P) :=
  rfl

@[simp]
theorem totHomotopyFunctor_map_homOf
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    (totHomotopyFunctor R V).map (DGHomotopyCategory.homOf R u ((mem_dgCycles R).mpr hu)) =
      (HomotopyCategory.quotient V (.up ℤ)).map (totMap R V u hu) := by
  dsimp only [totHomotopyFunctor]
  rw [Functor.comp_map, EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  exact dgHomotopyToHomotopyCategory_map_homOf R V _ _

/-- `totHomotopyFunctor R V` is an additive functor. -/
instance instAdditiveTotHomotopyFunctor : (totHomotopyFunctor R V).Additive := by
  dsimp only [totHomotopyFunctor]
  infer_instance

/-- `totHomotopyFunctor R V` is an `R`-linear functor. -/
instance instLinearTotHomotopyFunctor : (totHomotopyFunctor R V).Linear R := by
  dsimp only [totHomotopyFunctor]
  infer_instance

/-- `totHomotopyFunctor R V` is a full functor. -/
instance instFullTotHomotopyFunctor : (totHomotopyFunctor R V).Full := by
  have hQFF : (dgTwistedComplexToCochainComplex R V).IsQuasiFullyFaithful :=
    EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ inferInstance
  have : (dgTwistedComplexToCochainComplex R V).mapDGHomotopyCategory.Full :=
    hQFF.full_mapDGHomotopyCategory
  dsimp only [totHomotopyFunctor]
  infer_instance

/-- `totHomotopyFunctor R V` is a faithful functor. -/
instance instFaithfulTotHomotopyFunctor : (totHomotopyFunctor R V).Faithful := by
  have hQFF : (dgTwistedComplexToCochainComplex R V).IsQuasiFullyFaithful :=
    EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ inferInstance
  have : (dgTwistedComplexToCochainComplex R V).mapDGHomotopyCategory.Faithful :=
    hQFF.faithful_mapDGHomotopyCategory
  dsimp only [totHomotopyFunctor]
  infer_instance

end TotalizationFunctor

end TauCeti
