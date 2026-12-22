module

public import PaperLib.Algebra.Lie.Homology.PairSplitting
public import PaperLib.Algebra.Lie.Homology.TripleExactSequence

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Triple Schur Multiplier: Complement Splitting, Künneth Formula, and Examples

This module develops splitting and Künneth decompositions for complemented Lie algebra triples
`(L, I, J)` (where `I, J : LieIdeal R L` satisfy `IsCompl I.toSubmodule J.toSubmodule`), proving
`PairMultiplier R L J ≃ₗ[R] TripleMultiplier R L I J × SecondHomology R J` and the Künneth
isomorphism `TripleMultiplier R L I J ≃ₗ[R] Abelianization R I ⊗[R] Abelianization R J`, together
with finite-dimensional dimension identities and concrete abelian and Heisenberg triple examples.

## Main declarations

* `LieAlgebra.tripleSection`, `LieAlgebra.mkQ_comp_tripleSection`,
  `LieAlgebra.tripleSection_mem`, `LieAlgebra.tripleChainSection`,
  `LieAlgebra.tripleShortComplexSplitting`, `LieAlgebra.tripleHomologySplitEquivOfIsCompl`,
  `LieAlgebra.map_mkQ_eq_top_of_isCompl`, `LieAlgebra.pairMultiplierSplitEquivOfIsCompl`:
  Lie section, chain-complex and homology splittings, and complement decomposition of
  `PairMultiplier R L J`.
* `LieAlgebra.tripleMultiplierEquivAbelianizationTensorOfIsCompl`: Künneth isomorphism
  `TripleMultiplier R L I J ≃ₗ[R] Abelianization R I ⊗[R] Abelianization R J` for complemented
  ideals `L = I ⊕ J`.
* `LieAlgebra.finrank_pairMultiplier_eq_add_of_isCompl`,
  `LieAlgebra.finrank_tripleMultiplier_eq_sub`,
  `LieAlgebra.finrank_tripleMultiplier_eq_mul_of_isCompl`: finite-dimensional dimension identities
  over a field `k`.
* `LieAlgebra.finAddLeftIdeal`, `LieAlgebra.finAddRightIdeal`,
  `LieAlgebra.finrank_tripleMultiplier_finAdd`, `LieAlgebra.prodHeisenbergLeftIdeal`,
  `LieAlgebra.prodHeisenbergRightIdeal`, `LieAlgebra.finrank_tripleMultiplier_prod_heisenberg`,
  `LieAlgebra.heisenbergXZIdeal`, `LieAlgebra.heisenbergYZIdeal`,
  `LieAlgebra.subsingleton_tripleHomology_one_heisenberg_nonSplit`,
  `LieAlgebra.finrank_tripleMultiplier_heisenberg_nonSplit`: concrete examples for split abelian,
  split Heisenberg product, and non-split Heisenberg triples.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL

open CategoryTheory TensorProduct

namespace LieAlgebra

section ComplementedTriple

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (I J : LieIdeal R L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)

/-- The Lie algebra section `(L ⧸ I) →ₗ⁅R⁆ L` associated to complementary ideals `L = I ⊕ J`,
taking values in `J`. -/
noncomputable def tripleSection : (L ⧸ I) →ₗ⁅R⁆ L :=
  pairSection R L I J.toLieSubalgebra hIJ

/-- `tripleSection` followed by `I.mkQ` is the identity on `L ⧸ I`. -/
@[simp]
theorem mkQ_comp_tripleSection :
    I.mkQ.comp (tripleSection R L I J hIJ) = LieHom.id :=
  mkQ_comp_pairSection R L I J.toLieSubalgebra hIJ

/-- `tripleSection` maps `L ⧸ I` into `J`. -/
theorem tripleSection_mem (q : L ⧸ I) : tripleSection R L I J hIJ q ∈ J := by
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q
  have hx : x ∈ I.toSubmodule ⊔ J.toSubmodule :=
    hIJ.codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have hq : I.mkQ (a + b) = I.mkQ b := by rw [map_add, I.mkQ_eq_zero.mpr ha, zero_add]
  rw [tripleSection, hq]
  have hsec : pairSection R L I J.toLieSubalgebra hIJ (I.mkQ b) =
      (⟨b, hb⟩ : J.toLieSubalgebra).val :=
    pairSection_mkQ R L I J.toLieSubalgebra hIJ ⟨b, hb⟩
  rw [hsec]
  exact hb

/-- Chain-map section `K_•(L ⧸ I, (I + J)/I) ⟶ K_•(L, J)` induced by `tripleSection` when
`L = I ⊕ J`. -/
noncomputable def tripleChainSection :
    pairChainComplex R (L ⧸ I) (J.map I.mkQ) ⟶ pairChainComplex R L J :=
  pairChainComplexMap (tripleSection R L I J hIJ) (by
    rw [LieIdeal.map_le_iff_le_comap]
    intro q _
    exact tripleSection_mem R L I J hIJ q)

/-- Splitting of the short exact sequence `tripleShortComplex R L I J` when `L = I ⊕ J`. -/
noncomputable def tripleShortComplexSplitting : (tripleShortComplex R L I J).Splitting :=
  ShortComplex.Splitting.ofExactOfSection (tripleShortComplex R L I J)
    (tripleShortComplex_shortExact R L I J).exact
    (tripleChainSection R L I J hIJ)
    (by
      change pairChainComplexMap (tripleSection R L I J hIJ) _ ≫
          pairChainComplexMap I.mkQ (le_refl (J.map I.mkQ)) = 𝟙 _
      rw [← pairChainComplexMap_comp _ _ _ _ (by
        rw [LieIdeal.map_le_iff_le_comap]
        intro q hq
        rw [LieIdeal.mem_comap, mkQ_comp_tripleSection, LieHom.id_apply]
        exact hq)]
      ext n : 1
      rw [pairChainComplexMap_f, HomologicalComplex.id_f]
      refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ Subtype.ext ?_
      change (pairChainSubmoduleMap (I.mkQ.comp (tripleSection R L I J hIJ)) _ n w).val = w.val
      rw [coe_pairChainSubmoduleMap, mkQ_comp_tripleSection,
        show (LieHom.id : (L ⧸ I) →ₗ⁅R⁆ (L ⧸ I)).toLinearMap = LinearMap.id from rfl,
        exteriorPower.map_id, LinearMap.id_apply])
    (tripleShortComplex_shortExact R L I J).mono_f

/-- Degreewise homology splitting of `tripleShortComplex R L I J` when `L = I ⊕ J`. -/
noncomputable def tripleHomologySplitEquivOfIsCompl (n : ℕ) :
    pairHomology R L J n ≃ₗ[R]
      tripleHomology R L I J n × pairHomology R (L ⧸ I) (J.map I.mkQ) n :=
  let sp := (tripleShortComplexSplitting R L I J hIJ).map
    (HomologicalComplex.homologyFunctor _ _ n)
  let rMap : pairHomology R L J n →ₗ[R] tripleHomology R L I J n := sp.r.hom
  let gMap : pairHomology R L J n →ₗ[R] pairHomology R (L ⧸ I) (J.map I.mkQ) n :=
    (HomologicalComplex.homologyMap (tripleQuotMap R L I J) n).hom
  let fMap : tripleHomology R L I J n →ₗ[R] pairHomology R L J n :=
    (HomologicalComplex.homologyMap (tripleChainComplexIncl R L I J) n).hom
  let sMap : pairHomology R (L ⧸ I) (J.map I.mkQ) n →ₗ[R] pairHomology R L J n := sp.s.hom
  { toFun := fun b ↦ (rMap b, gMap b)
    map_add' := fun x y ↦ Prod.ext (map_add rMap x y) (map_add gMap x y)
    map_smul' := fun r x ↦ Prod.ext (map_smul rMap r x) (map_smul gMap r x)
    invFun := fun p ↦ fMap p.1 + sMap p.2
    left_inv := fun b ↦ by
      have hid := congrArg (fun φ ↦ φ.hom b) sp.id
      rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_id] at hid
      exact hid
    right_inv := fun ⟨a, c⟩ ↦ by
      have hfr : rMap (fMap a) = a := by
        have h := congrArg (fun φ ↦ φ.hom a) sp.f_r
        rw [ModuleCat.hom_comp, ModuleCat.hom_id] at h
        exact h
      have hsr : rMap (sMap c) = 0 := by
        have h := congrArg (fun φ ↦ φ.hom c) sp.s_r
        rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
        exact h
      have hfg : gMap (fMap a) = 0 := by
        have h := congrArg (fun φ ↦ φ.hom a)
          ((tripleShortComplex R L I J).map (HomologicalComplex.homologyFunctor _ _ n)).zero
        rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
        exact h
      have hsg : gMap (sMap c) = c := by
        have h := congrArg (fun φ ↦ φ.hom c) sp.s_g
        rw [ModuleCat.hom_comp, ModuleCat.hom_id] at h
        exact h
      exact Prod.ext
        (by change rMap (fMap a + sMap c) = a; rw [map_add, hfr, hsr, add_zero])
        (by change gMap (fMap a + sMap c) = c; rw [map_add, hfg, hsg, zero_add]) }

include hIJ in
/-- When `L = I ⊕ J` as Lie ideals, `J.map I.mkQ = ⊤`. -/
theorem map_mkQ_eq_top_of_isCompl :
    J.map I.mkQ = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q
  have hx : x ∈ I.toSubmodule ⊔ J.toSubmodule :=
    hIJ.codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, I.mkQ_eq_zero.mpr ha, zero_add]
  exact LieIdeal.mem_map hb

private noncomputable def pairMultiplierCongrOfEq {N N' : LieIdeal R L} (h : N = N') :
    PairMultiplier R L N ≃ₗ[R] PairMultiplier R L N' :=
  by subst h; exact LinearEquiv.refl R _

/-- **Complement splitting for pair and triple Schur multipliers**: when `L = I ⊕ J` as Lie ideals,
`PairMultiplier R L J ≃ₗ[R] TripleMultiplier R L I J × SecondHomology R J`. -/
noncomputable def pairMultiplierSplitEquivOfIsCompl :
    PairMultiplier R L J ≃ₗ[R] TripleMultiplier R L I J × SecondHomology R J :=
  let htop : J.map I.mkQ = ⊤ := map_mkQ_eq_top_of_isCompl R L I J hIJ
  let e1 : pairHomology R (L ⧸ I) (J.map I.mkQ) 2 ≃ₗ[R] SecondHomology R (L ⧸ I) :=
    (pairMultiplierCongrOfEq R (L ⧸ I) htop).trans (pairMultiplierTopEquiv R (L ⧸ I))
  let e2 : SecondHomology R (L ⧸ I) ≃ₗ[R] SecondHomology R J :=
    secondHomologyCongr (I.quotientEquivOfIsCompl J.toLieSubalgebra hIJ)
  (tripleHomologySplitEquivOfIsCompl R L I J hIJ 2).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R _) (e1.trans e2))

private lemma ιMulti_two_add_left_compl {A : Type*} [AddCommGroup A] [Module R A] (a b c : A) :
    exteriorPower.ιMulti R 2 ![a + b, c] =
      exteriorPower.ιMulti R 2 ![a, c] + exteriorPower.ιMulti R 2 ![b, c] := by
  have hu0 : ![a + b, c] = Function.update ![a, c] 0 (a + b) := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![a, c] 0 a = ![a, c] := by ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![a, c] 0 b = ![b, c] := by ext i; fin_cases i <;> rfl
  rw [hu0, AlternatingMap.map_update_add, hu1, hu2]

private lemma ιMulti_two_swap_compl {A : Type*} [AddCommGroup A] [Module R A] (x y : A) :
    exteriorPower.ιMulti R 2 ![y, x] = -exteriorPower.ιMulti R 2 ![x, y] := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [h, AlternatingMap.map_swap _ _ (by decide)]

private lemma tripleTwoSpan_mem_right (a : I) (b : J) :
    exteriorPower.ιMulti R 2 ![a.val, b.val] ∈ tripleChainSubmodule R L I J 2 := by
  rw [mem_tripleChainSubmodule_iff, exteriorPower.map_apply_ιMulti,
    exteriorPower.map_apply_ιMulti]
  have hI : I.mkQ.toLinearMap ∘ ![a.val, b.val] = ![0, I.mkQ b.val] := by
    ext i; fin_cases i <;> simp [I.mkQ_eq_zero.mpr a.property]
  have hJ : J.mkQ.toLinearMap ∘ ![a.val, b.val] = ![J.mkQ a.val, 0] := by
    ext i; fin_cases i <;> simp [J.mkQ_eq_zero.mpr b.property]
  rw [hI, hJ]
  exact ⟨(exteriorPower.ιMulti R 2).map_coord_zero 0 rfl,
    (exteriorPower.ιMulti R 2).map_coord_zero 1 rfl⟩

include hIJ in
private theorem lie_mem_bot_of_mem_left_right {a b : L} (ha : a ∈ I) (hb : b ∈ J) :
    ⁅a, b⁆ = 0 := by
  have h1 : ⁅a, b⁆ ∈ I := by
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem ha)
  have h2 : ⁅a, b⁆ ∈ J := J.lie_mem hb
  exact (Submodule.disjoint_def.mp hIJ.disjoint) _ h1 h2

private noncomputable def projLeftOfIsCompl : L →ₗ⁅R⁆ I :=
  (J.quotientEquivOfIsCompl I.toLieSubalgebra hIJ.symm).toLieHom.comp J.mkQ

private noncomputable def projRightOfIsCompl : L →ₗ⁅R⁆ J :=
  (I.quotientEquivOfIsCompl J.toLieSubalgebra hIJ).toLieHom.comp I.mkQ

private theorem projLeftOfIsCompl_of_mem_left {a : L} (ha : a ∈ I) :
    projLeftOfIsCompl R L I J hIJ a = ⟨a, ha⟩ :=
  LieIdeal.quotientEquivOfIsCompl_apply_mk_coe (I := J) (S := I.toLieSubalgebra) (h := hIJ.symm)
    ⟨a, ha⟩

private theorem projLeftOfIsCompl_of_mem_right {b : L} (hb : b ∈ J) :
    projLeftOfIsCompl R L I J hIJ b = 0 := by
  change (J.quotientEquivOfIsCompl I.toLieSubalgebra hIJ.symm) (J.mkQ b) = 0
  rw [J.mkQ_eq_zero.mpr hb, map_zero]

private theorem projRightOfIsCompl_of_mem_right {b : L} (hb : b ∈ J) :
    projRightOfIsCompl R L I J hIJ b = ⟨b, hb⟩ :=
  LieIdeal.quotientEquivOfIsCompl_apply_mk_coe (I := I) (S := J.toLieSubalgebra) (h := hIJ)
    ⟨b, hb⟩

private theorem projRightOfIsCompl_of_mem_left {a : L} (ha : a ∈ I) :
    projRightOfIsCompl R L I J hIJ a = 0 := by
  change (I.quotientEquivOfIsCompl J.toLieSubalgebra hIJ) (I.mkQ a) = 0
  rw [I.mkQ_eq_zero.mpr ha, map_zero]

private noncomputable def tripleMixAlt :
    L [⋀^Fin 2]→ₗ[R] (Abelianization R I ⊗[R] Abelianization R J) where
  toFun v :=
    Abelianization.mk R I (projLeftOfIsCompl R L I J hIJ (v 0)) ⊗ₜ[R]
        Abelianization.mk R J (projRightOfIsCompl R L I J hIJ (v 1)) -
      Abelianization.mk R I (projLeftOfIsCompl R L I J hIJ (v 1)) ⊗ₜ[R]
        Abelianization.mk R J (projRightOfIsCompl R L I J hIJ (v 0))
  map_update_add' v i a b := by
    fin_cases i <;> simp [map_add, add_tmul, tmul_add] <;> abel
  map_update_smul' v i r a := by
    fin_cases i <;> simp [map_smul, smul_tmul, tmul_smul, smul_sub]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv; rw [hv, sub_self]
    · dsimp at hv; rw [hv, sub_self]
    · exact absurd rfl hij

private noncomputable def tripleMixMap :
    ⋀[R]^2 L →ₗ[R] (Abelianization R I ⊗[R] Abelianization R J) :=
  exteriorPower.alternatingMapLinearEquiv (tripleMixAlt R L I J hIJ)

@[simp]
private theorem tripleMixMap_ιMulti (v : Fin 2 → L) :
    tripleMixMap R L I J hIJ (exteriorPower.ιMulti R 2 v) =
      Abelianization.mk R I (projLeftOfIsCompl R L I J hIJ (v 0)) ⊗ₜ[R]
          Abelianization.mk R J (projRightOfIsCompl R L I J hIJ (v 1)) -
        Abelianization.mk R I (projLeftOfIsCompl R L I J hIJ (v 1)) ⊗ₜ[R]
          Abelianization.mk R J (projRightOfIsCompl R L I J hIJ (v 0)) := by
  simp [tripleMixMap, tripleMixAlt]

private theorem tripleMixMap_ceChainDiff_two (w : ⋀[R]^3 L) :
    tripleMixMap R L I J hIJ (ceChainDiff R L 2 w) = 0 := by
  have hle : Submodule.map ((tripleMixMap R L I J hIJ).comp (ceChainDiff R L 2)) ⊤ = ⊥ := by
    rw [← exteriorPower.ιMulti_span, Submodule.map_span, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot, LinearMap.comp_apply, ceChainDiff_two_ιMulti,
      jacobiRelator_def, map_add, map_add]
    have hkill : ∀ a b c : L,
        tripleMixMap R L I J hIJ (exteriorPower.ιMulti R 2 ![⁅a, b⁆, c]) = 0 := by
      intro a b c
      have hL (u v : L) : Abelianization.mk R I (projLeftOfIsCompl R L I J hIJ ⁅u, v⁆) = 0 := by
        rw [LieHom.map_lie, Abelianization.mk_lie]
      have hR (u v : L) : Abelianization.mk R J (projRightOfIsCompl R L I J hIJ ⁅u, v⁆) = 0 := by
        rw [LieHom.map_lie, Abelianization.mk_lie]
      rw [tripleMixMap_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hL, hR, zero_tmul, tmul_zero, sub_self]
    rw [hkill, hkill, hkill, add_zero, add_zero]
  have hmem : (tripleMixMap R L I J hIJ) (ceChainDiff R L 2 w) ∈
      Submodule.map ((tripleMixMap R L I J hIJ).comp (ceChainDiff R L 2)) ⊤ :=
    Submodule.mem_map_of_mem Submodule.mem_top
  rw [hle, Submodule.mem_bot] at hmem
  exact hmem

private noncomputable def tripleAbelianBilin :
    I →ₗ[R] J →ₗ[R] TripleMultiplier R L I J where
  toFun a :=
    { toFun := fun b ↦
        let w : tripleChainSubmodule R L I J 2 :=
          ⟨exteriorPower.ιMulti R 2 ![a.val, b.val], tripleTwoSpan_mem_right R L I J a b⟩
        have hw : tripleChainDiff R L I J 1 w = 0 := Subtype.ext <| by
          change ceChainDiff R L 1 (exteriorPower.ιMulti R 2 ![a.val, b.val]) = 0
          rw [ceChainDiff_one_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, lie_mem_bot_of_mem_left_right R L I J hIJ a.property
                b.property]
          exact (exteriorPower.ιMulti R 1).map_coord_zero 0 rfl
        tripleMultiplierMk R L I J w hw
      map_add' := fun b₁ b₂ ↦ by
        simp only [tripleMultiplierMk_add]
        congr 1
        refine Subtype.ext ?_
        change exteriorPower.ιMulti R 2 ![a.val, b₁.val + b₂.val] =
          exteriorPower.ιMulti R 2 ![a.val, b₁.val] + exteriorPower.ιMulti R 2 ![a.val, b₂.val]
        exact exteriorPower.ιMulti_two_add_right a.val b₁.val b₂.val
      map_smul' := fun r b ↦ by
        simp only [RingHom.id_apply, tripleMultiplierMk_smul]
        congr 1
        refine Subtype.ext ?_
        change exteriorPower.ιMulti R 2 ![a.val, r • b.val] =
          r • exteriorPower.ιMulti R 2 ![a.val, b.val]
        exact exteriorPower.ιMulti_two_smul_right a.val b.val r }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, tripleMultiplierMk_add]
    congr 1
    refine Subtype.ext ?_
    change exteriorPower.ιMulti R 2 ![a₁.val + a₂.val, b.val] =
      exteriorPower.ιMulti R 2 ![a₁.val, b.val] + exteriorPower.ιMulti R 2 ![a₂.val, b.val]
    exact ιMulti_two_add_left_compl R a₁.val a₂.val b.val
  map_smul' r a := LinearMap.ext fun b ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      tripleMultiplierMk_smul]
    congr 1
    refine Subtype.ext ?_
    change exteriorPower.ιMulti R 2 ![r • a.val, b.val] =
      r • exteriorPower.ιMulti R 2 ![a.val, b.val]
    exact exteriorPower.ιMulti_two_smul_left a.val b.val r

private noncomputable def tripleMultiplierFwdQuot :
    (LinearMap.ker (tripleChainDiff R L I J 1) ⧸
      (LinearMap.range (tripleChainDiff R L I J 2)).comap
        (LinearMap.ker (tripleChainDiff R L I J 1)).subtype) →ₗ[R]
      (Abelianization R I ⊗[R] Abelianization R J) :=
  Submodule.liftQ _
    { toFun := fun w ↦ tripleMixMap R L I J hIJ w.val.val
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
    (by
      rintro ⟨w, _⟩ ⟨z, hz⟩
      rw [LinearMap.mem_ker]
      have hz1 : w.val = ceChainDiff R L 2 z.val := congrArg Subtype.val hz.symm
      change tripleMixMap R L I J hIJ w.val = 0
      rw [hz1]
      exact tripleMixMap_ceChainDiff_two R L I J hIJ z.val)

private noncomputable def tripleMultiplierFwd :
    TripleMultiplier R L I J →ₗ[R] (Abelianization R I ⊗[R] Abelianization R J) :=
  (tripleMultiplierFwdQuot R L I J hIJ).comp
    (tripleMultiplierQuotEquiv R L I J).symm.toLinearMap

private theorem tripleMultiplierFwd_mk
    (w : tripleChainSubmodule R L I J 2) (hw : tripleChainDiff R L I J 1 w = 0) :
    tripleMultiplierFwd R L I J hIJ (tripleMultiplierMk R L I J w hw) =
      tripleMixMap R L I J hIJ w.val := by
  dsimp only [tripleMultiplierFwd]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tripleMultiplierQuotEquiv_symm_mk,
    tripleMultiplierFwdQuot, Submodule.liftQ_apply]
  rfl

private theorem tripleAbelianBilin_ker_left (a₁ a₂ : I) (b : J) :
    tripleAbelianBilin R L I J hIJ ⁅a₁, a₂⁆ b = 0 := by
  let z3 : tripleChainSubmodule R L I J 3 :=
    ⟨exteriorPower.ιMulti R 3 ![a₁.val, a₂.val, b.val], by
      rw [mem_tripleChainSubmodule_iff, exteriorPower.map_apply_ιMulti,
        exteriorPower.map_apply_ιMulti]
      exact ⟨(exteriorPower.ιMulti R 3).map_coord_zero 0 (I.mkQ_eq_zero.mpr a₁.property),
        (exteriorPower.ιMulti R 3).map_coord_zero 2 (J.mkQ_eq_zero.mpr b.property)⟩⟩
  have hdiff : tripleChainDiff R L I J 2 z3 =
      ⟨exteriorPower.ιMulti R 2 ![⁅a₁.val, a₂.val⁆, b.val],
        tripleTwoSpan_mem_right R L I J ⁅a₁, a₂⁆ b⟩ := by
    apply Subtype.ext
    rw [coe_tripleChainDiff, ceChainDiff_two_ιMulti, jacobiRelator_def]
    have h0 : ![a₁.val, a₂.val, b.val] 0 = a₁.val := rfl
    have h1 : ![a₁.val, a₂.val, b.val] 1 = a₂.val := rfl
    have h2 : ![a₁.val, a₂.val, b.val] 2 = b.val := rfl
    have hb1 : ⁅a₂.val, b.val⁆ = 0 :=
        lie_mem_bot_of_mem_left_right R L I J hIJ a₂.property b.property
    have hb2 : ⁅b.val, a₁.val⁆ = 0 := by
      rw [← lie_skew, lie_mem_bot_of_mem_left_right R L I J hIJ a₁.property b.property, neg_zero]
    rw [h0, h1, h2, hb1, hb2,
      show exteriorPower.ιMulti R 2 ![0, a₁.val] = 0 from
        (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl,
      show exteriorPower.ιMulti R 2 ![0, a₂.val] = 0 from
        (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl,
      add_zero, add_zero]
  exact tripleMultiplierMk_eq_zero_of_mem_range ⟨z3, hdiff⟩

private theorem tripleAbelianBilin_ker_right (a : I) (b₁ b₂ : J) :
    tripleAbelianBilin R L I J hIJ a ⁅b₁, b₂⁆ = 0 := by
  let z3 : tripleChainSubmodule R L I J 3 :=
    ⟨-exteriorPower.ιMulti R 3 ![b₁.val, b₂.val, a.val], Submodule.neg_mem _ <| by
      rw [mem_tripleChainSubmodule_iff, exteriorPower.map_apply_ιMulti,
        exteriorPower.map_apply_ιMulti]
      exact ⟨(exteriorPower.ιMulti R 3).map_coord_zero 2 (I.mkQ_eq_zero.mpr a.property),
        (exteriorPower.ιMulti R 3).map_coord_zero 0 (J.mkQ_eq_zero.mpr b₁.property)⟩⟩
  have hdiff : tripleChainDiff R L I J 2 z3 =
      ⟨exteriorPower.ιMulti R 2 ![a.val, ⁅b₁.val, b₂.val⁆],
        tripleTwoSpan_mem_right R L I J a ⁅b₁, b₂⁆⟩ := by
    apply Subtype.ext
    rw [coe_tripleChainDiff]
    change ceChainDiff R L 2 (-exteriorPower.ιMulti R 3 ![b₁.val, b₂.val, a.val]) = _
    rw [map_neg, ceChainDiff_two_ιMulti, jacobiRelator_def]
    have h0 : ![b₁.val, b₂.val, a.val] 0 = b₁.val := rfl
    have h1 : ![b₁.val, b₂.val, a.val] 1 = b₂.val := rfl
    have h2 : ![b₁.val, b₂.val, a.val] 2 = a.val := rfl
    have hb1 : ⁅b₂.val, a.val⁆ = 0 := by
      rw [← lie_skew, lie_mem_bot_of_mem_left_right R L I J hIJ a.property b₂.property, neg_zero]
    have hb2 : ⁅a.val, b₁.val⁆ = 0 :=
        lie_mem_bot_of_mem_left_right R L I J hIJ a.property b₁.property
    rw [h0, h1, h2, hb1, hb2,
      show exteriorPower.ιMulti R 2 ![0, b₁.val] = 0 from
        (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl,
      show exteriorPower.ιMulti R 2 ![0, b₂.val] = 0 from
        (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl,
      add_zero, add_zero, ιMulti_two_swap_compl, neg_neg]
  exact tripleMultiplierMk_eq_zero_of_mem_range ⟨z3, hdiff⟩

private noncomputable def tripleAbelianBwdLeft (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    I →ₗ[R] Abelianization R J →ₗ[R] TripleMultiplier R L I J where
  toFun a := (derivedSeries R J 1).toSubmodule.liftQ (tripleAbelianBilin R L I J hIJ a)
    (by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨b₁, b₂, rfl⟩
      exact LinearMap.mem_ker.mpr (tripleAbelianBilin_ker_right R L I J hIJ a b₁ b₂))
  map_add' a₁ a₂ := Submodule.linearMap_qext _ <| LinearMap.ext fun b ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.add_apply, map_add]
  map_smul' r a := Submodule.linearMap_qext _ <| LinearMap.ext fun b ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.smul_apply, RingHom.id_apply, map_smul]

private noncomputable def tripleAbelianBwdBilin (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    Abelianization R I →ₗ[R] Abelianization R J →ₗ[R] TripleMultiplier R L I J :=
  (derivedSeries R I 1).toSubmodule.liftQ (tripleAbelianBwdLeft R L I J hIJ) <| by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a₁, a₂, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact Submodule.linearMap_qext _ <| LinearMap.ext fun b ↦
      tripleAbelianBilin_ker_left R L I J hIJ a₁ a₂ b

private noncomputable def tripleMultiplierBwd (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    (Abelianization R I ⊗[R] Abelianization R J) →ₗ[R] TripleMultiplier R L I J :=
  TensorProduct.lift (tripleAbelianBwdBilin R L I J hIJ)

private theorem tripleMultiplierBwd_tmul (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (a : I) (b : J) :
    tripleMultiplierBwd R L I J hIJ (Abelianization.mk R I a ⊗ₜ[R] Abelianization.mk R J b) =
      tripleAbelianBilin R L I J hIJ a b := by
  rw [tripleMultiplierBwd, TensorProduct.lift.tmul, Abelianization.mk_def,
    Abelianization.mk_def,
    tripleAbelianBwdBilin, LieIdeal.mkQ_apply, LieIdeal.mkQ_apply, Submodule.liftQ_apply]
  change tripleAbelianBwdLeft R L I J hIJ a ((derivedSeries R J 1).toSubmodule.mkQ b) = _
  rw [tripleAbelianBwdLeft]
  exact Submodule.liftQ_apply _ _ _

private theorem tripleChainSubmodule_two_compl_eq_span
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    tripleChainSubmodule R L I J 2 =
      Submodule.span R {w | ∃ (a : I) (b : J), w = exteriorPower.ιMulti R 2 ![a.val, b.val]} := by
  have hbot_IJ : (I ⊓ J).toSubmodule = ⊥ := by
    rw [LieSubmodule.inf_toSubmodule]
    exact hIJ.disjoint.eq_bot
  have hI_sup : (I ⊓ J).toSubmodule ⊔ I.toSubmodule = I.toSubmodule := by rw [hbot_IJ, bot_sup_eq]
  have hI_disj : Disjoint (I ⊓ J).toSubmodule I.toSubmodule := by
    rw [hbot_IJ]; exact disjoint_bot_left
  have hJ_sup : (I ⊓ J).toSubmodule ⊔ J.toSubmodule = J.toSubmodule := by rw [hbot_IJ, bot_sup_eq]
  have hJ_disj : Disjoint (I ⊓ J).toSubmodule J.toSubmodule := by
    rw [hbot_IJ]; exact disjoint_bot_left
  have hL_compl : IsCompl (I.toSubmodule ⊔ J.toSubmodule) (⊥ : Submodule R L) := by
    rw [hIJ.codisjoint.eq_top]; exact isCompl_top_bot
  rw [tripleChainSubmodule_two_eq_span R L I J hI_sup hI_disj hJ_sup hJ_disj hL_compl]
  have hleft_bot :
      Submodule.span R {w | ∃ (z : ↥(I ⊓ J)) (x : L), w = exteriorPower.ιMulti R 2 ![z.val, x]} =
        ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨z, x, rfl⟩
    have hz0 : z.val = 0 := by
      have : z.val ∈ (⊥ : Submodule R L) := hbot_IJ ▸ z.property
      simpa using this
    rw [SetLike.mem_coe, Submodule.mem_bot, hz0]
    exact (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl
  rw [hleft_bot, bot_sup_eq]

private theorem tripleChainDiff_one_compl_eq_zero
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    tripleChainDiff R L I J 1 = 0 := by
  have hspan2 := tripleChainSubmodule_two_compl_eq_span R L I J hIJ
  refine LinearMap.ext fun w ↦ Subtype.ext ?_
  have hw_span : w.val ∈ Submodule.span R
      {t | ∃ (a : I) (b : J), t = exteriorPower.ιMulti R 2 ![a.val, b.val]} := by
    rw [← hspan2]; exact w.property
  rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, coe_tripleChainDiff]
  have hsub : Submodule.span R
        {t | ∃ (a : I) (b : J), t = exteriorPower.ιMulti R 2 ![a.val, b.val]} ≤
      LinearMap.ker (ceChainDiff R L 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ceChainDiff_one_ιMulti, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one,
      lie_mem_bot_of_mem_left_right R L I J hIJ a.property b.property]
    exact (exteriorPower.ιMulti R 1).map_coord_zero 0 rfl
  exact LinearMap.mem_ker.mp (hsub hw_span)

private theorem tripleMultiplierFwd_comp_bwd (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    (tripleMultiplierFwd R L I J hIJ).comp (tripleMultiplierBwd R L I J hIJ) = LinearMap.id := by
  refine TensorProduct.ext' fun x y ↦ ?_
  obtain ⟨a, rfl⟩ := Abelianization.mk_surjective R I x
  obtain ⟨b, rfl⟩ := Abelianization.mk_surjective R J y
  rw [LinearMap.comp_apply, LinearMap.id_apply, tripleMultiplierBwd_tmul]
  change tripleMultiplierFwd R L I J hIJ (tripleMultiplierMk R L I J _ _) = _
  rw [tripleMultiplierFwd_mk]
  change tripleMixMap R L I J hIJ (exteriorPower.ιMulti R 2 ![a.val, b.val]) = _
  rw [tripleMixMap_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    projLeftOfIsCompl_of_mem_left R L I J hIJ a.property,
    projRightOfIsCompl_of_mem_right R L I J hIJ b.property,
    projLeftOfIsCompl_of_mem_right R L I J hIJ b.property,
    projRightOfIsCompl_of_mem_left R L I J hIJ a.property,
    map_zero, map_zero, zero_tmul, sub_zero, Subtype.coe_eta, Subtype.coe_eta]

private noncomputable def tripleComplMk (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    tripleChainSubmodule R L I J 2 →ₗ[R] TripleMultiplier R L I J where
  toFun w := tripleMultiplierMk R L I J w
    (by rw [tripleChainDiff_one_compl_eq_zero R L I J hIJ, LinearMap.zero_apply])
  map_add' x y := (tripleMultiplierMk_add x y _ _).symm
  map_smul' r x := (tripleMultiplierMk_smul r x _).symm

private theorem tripleComplMk_apply (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (w : tripleChainSubmodule R L I J 2)
    (hw : tripleChainDiff R L I J 1 w = 0) :
    tripleComplMk R L I J hIJ w = tripleMultiplierMk R L I J w hw := by
  apply (tripleMultiplierQuotEquiv R L I J).symm.injective
  change (tripleMultiplierQuotEquiv R L I J).symm (tripleMultiplierMk R L I J w _) =
    (tripleMultiplierQuotEquiv R L I J).symm (tripleMultiplierMk R L I J w hw)
  rw [tripleMultiplierQuotEquiv_symm_mk]

private noncomputable def tripleMixToMultiplier (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    tripleChainSubmodule R L I J 2 →ₗ[R] TripleMultiplier R L I J :=
  (tripleMultiplierBwd R L I J hIJ).comp
    ((tripleMixMap R L I J hIJ).comp (tripleChainSubmodule R L I J 2).subtype)

private theorem tripleMultiplierBwd_mixMap_eq (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    ∀ x : ⋀[R]^2 L,
      x ∈ Submodule.span R {t | ∃ (a : I) (b : J), t = exteriorPower.ιMulti R 2 ![a.val, b.val]} →
      ∀ hx : x ∈ tripleChainSubmodule R L I J 2,
        tripleMixToMultiplier R L I J hIJ ⟨x, hx⟩ = tripleComplMk R L I J hIJ ⟨x, hx⟩ := by
  have hspan2 := tripleChainSubmodule_two_compl_eq_span R L I J hIJ
  intro x hx
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, b, rfl⟩ := ht
    intro hx_sub
    change (tripleMultiplierBwd R L I J hIJ)
        (tripleMixMap R L I J hIJ (exteriorPower.ιMulti R 2 ![a.val, b.val])) =
      tripleComplMk R L I J hIJ ⟨exteriorPower.ιMulti R 2 ![a.val, b.val], hx_sub⟩
    rw [tripleMixMap_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      projLeftOfIsCompl_of_mem_left R L I J hIJ a.property,
      projRightOfIsCompl_of_mem_right R L I J hIJ b.property,
      projLeftOfIsCompl_of_mem_right R L I J hIJ b.property,
      projRightOfIsCompl_of_mem_left R L I J hIJ a.property,
      map_zero, map_zero, zero_tmul, sub_zero, Subtype.coe_eta, Subtype.coe_eta,
      tripleMultiplierBwd_tmul]
    apply (tripleMultiplierQuotEquiv R L I J).symm.injective
    change (tripleMultiplierQuotEquiv R L I J).symm
        (tripleMultiplierMk R L I J
          ⟨exteriorPower.ιMulti R 2 ![a.val, b.val], tripleTwoSpan_mem_right R L I J a b⟩ _) =
      (tripleMultiplierQuotEquiv R L I J).symm
        (tripleMultiplierMk R L I J ⟨exteriorPower.ιMulti R 2 ![a.val, b.val], hx_sub⟩ _)
    rw [tripleMultiplierQuotEquiv_symm_mk]
  | zero =>
    intro hx0
    change tripleMixToMultiplier R L I J hIJ 0 = tripleComplMk R L I J hIJ 0
    rw [map_zero, map_zero]
  | add x y hx hy ihx ihy =>
    intro hxy
    have hx_sub : x ∈ tripleChainSubmodule R L I J 2 := hspan2.symm ▸ hx
    have hy_sub : y ∈ tripleChainSubmodule R L I J 2 := hspan2.symm ▸ hy
    change tripleMixToMultiplier R L I J hIJ (⟨x, hx_sub⟩ + ⟨y, hy_sub⟩) =
      tripleComplMk R L I J hIJ (⟨x, hx_sub⟩ + ⟨y, hy_sub⟩)
    rw [map_add, map_add, ihx hx_sub, ihy hy_sub]
  | smul r x hx ihx =>
    intro hrx
    have hx_sub : x ∈ tripleChainSubmodule R L I J 2 := hspan2.symm ▸ hx
    change tripleMixToMultiplier R L I J hIJ (r • ⟨x, hx_sub⟩) =
      tripleComplMk R L I J hIJ (r • ⟨x, hx_sub⟩)
    rw [map_smul, map_smul, ihx hx_sub]

private theorem tripleMixToMultiplier_apply (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (w : tripleChainSubmodule R L I J 2) :
    tripleMixToMultiplier R L I J hIJ w =
      tripleMultiplierBwd R L I J hIJ (tripleMixMap R L I J hIJ w.val) := rfl

private theorem tripleMultiplierBwd_mixMap_apply (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (w : tripleChainSubmodule R L I J 2) :
    tripleMultiplierBwd R L I J hIJ (tripleMixMap R L I J hIJ w.val) =
      tripleComplMk R L I J hIJ w := by
  have hspan2 := tripleChainSubmodule_two_compl_eq_span R L I J hIJ
  have hw_span : w.val ∈ Submodule.span R
      {t | ∃ (a : I) (b : J), t = exteriorPower.ιMulti R 2 ![a.val, b.val]} := by
    rw [← hspan2]; exact w.property
  rcases w with ⟨x, hx⟩
  rw [← tripleMixToMultiplier_apply]
  exact tripleMultiplierBwd_mixMap_eq R L I J hIJ x hw_span hx

private theorem tripleMultiplierBwd_comp_fwd (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    (tripleMultiplierBwd R L I J hIJ).comp (tripleMultiplierFwd R L I J hIJ) = LinearMap.id := by
  refine LinearMap.ext fun m ↦ ?_
  obtain ⟨q, rfl⟩ := (tripleMultiplierQuotEquiv R L I J).surjective m
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.comp_apply, LinearMap.id_apply, tripleMultiplierQuotEquiv_mk,
    tripleMultiplierFwd_mk, tripleMultiplierBwd_mixMap_apply, tripleComplMk_apply]

/-- **Künneth isomorphism for complemented triples**: when `L = I ⊕ J` as Lie ideals over any
commutative ring `R`, `TripleMultiplier R L I J ≃ₗ[R] Abelianization R I ⊗[R] Abelianization R J`.
-/
noncomputable def tripleMultiplierEquivAbelianizationTensorOfIsCompl
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    TripleMultiplier R L I J ≃ₗ[R] Abelianization R I ⊗[R] Abelianization R J :=
  LinearEquiv.ofLinearMap (tripleMultiplierFwd R L I J hIJ) (tripleMultiplierBwd R L I J hIJ)
    (tripleMultiplierFwd_comp_bwd R L I J hIJ) (tripleMultiplierBwd_comp_fwd R L I J hIJ)

end ComplementedTriple

section ComplementedTripleField

variable {k : Type uR} [Field k] {L : Type uL} [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] (I J : LieIdeal k L) (hIJ : IsCompl I.toSubmodule J.toSubmodule)

private instance instFiniteTripleChainX (n : ℕ) :
    Module.Finite k ((tripleChainComplex k L I J).X n) :=
  inferInstanceAs (Module.Finite k (tripleChainSubmodule k L I J n))

private instance instFiniteTripleHomology (n : ℕ) :
    Module.Finite k (tripleHomology k L I J n) :=
  let C := tripleChainComplex k L I J
  let _ : Module.Finite k (C.cycles n) :=
    Module.Finite.of_injective (C.iCycles n).hom
      ((ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance)
  Module.Finite.of_surjective (C.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance)

private instance instFinitePairHomologyX (n : ℕ) :
    Module.Finite k ((pairChainComplex k L J).X n) :=
  inferInstanceAs (Module.Finite k (pairChainSubmodule k L J n))

private instance instFinitePairHomology (n : ℕ) :
    Module.Finite k (pairHomology k L J n) :=
  let C := pairChainComplex k L J
  let _ : Module.Finite k (C.cycles n) :=
    Module.Finite.of_injective (C.iCycles n).hom
      ((ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance)
  Module.Finite.of_surjective (C.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance)

/-- **Additive dimension splitting for complemented triples**: when `L = I ⊕ J` as Lie ideals over
a field `k`, `dim M(L, J) = dim M(L, I, J) + dim M(J)`. -/
theorem finrank_pairMultiplier_eq_add_of_isCompl (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    Module.finrank k (PairMultiplier k L J) =
      Module.finrank k (TripleMultiplier k L I J) + Module.finrank k (SecondHomology k J) := by
  let _ : Module.Finite k (GarlandCover k J) :=
    Module.Finite.of_surjective (GarlandCover.mkQ k J) (GarlandCover.mkQ_surjective k J)
  rw [(pairMultiplierSplitEquivOfIsCompl k L I J hIJ).finrank_eq, Module.finrank_prod]

/-- **Subtractive dimension identity for complemented triples**: when `L = I ⊕ J` as Lie ideals
over a field `k`, `dim M(L, I, J) = dim M(L, J) - dim M(J)`. -/
theorem finrank_tripleMultiplier_eq_sub (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    Module.finrank k (TripleMultiplier k L I J) =
      Module.finrank k (PairMultiplier k L J) - Module.finrank k (SecondHomology k J) := by
  have hadd := finrank_pairMultiplier_eq_add_of_isCompl I J hIJ
  omega

/-- Dimension of `TripleMultiplier k L I J` when `L = I ⊕ J` over a field `k`:
`dim M(L, I, J) = dim I^ab * dim J^ab`. -/
theorem finrank_tripleMultiplier_eq_mul_of_isCompl (hIJ : IsCompl I.toSubmodule J.toSubmodule) :
    Module.finrank k (TripleMultiplier k L I J) =
      Module.finrank k (Abelianization k I) * Module.finrank k (Abelianization k J)
        := by
  rw [(tripleMultiplierEquivAbelianizationTensorOfIsCompl k L I J hIJ).finrank_eq,
    Module.finrank_tensorProduct]

end ComplementedTripleField

section TripleWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Left block ideal `{(x, 0)}` inside `Fin (a + b) → R`. -/
def finAddLeftIdeal (R : Type uR) [CommRing R] (a b : ℕ) : LieIdeal R (Fin (a + b) → R) where
  __ := Submodule.span R {v | ∀ j : Fin b, v (Fin.natAdd a j) = 0}
  lie_mem {x _} _ := by rw [trivial_lie_zero]; exact Submodule.zero_mem _

/-- Right block ideal `{(0, y)}` inside `Fin (a + b) → R`. -/
def finAddRightIdeal (R : Type uR) [CommRing R] (a b : ℕ) : LieIdeal R (Fin (a + b) → R) where
  __ := Submodule.span R {v | ∀ i : Fin a, v (Fin.castAdd b i) = 0}
  lie_mem {x _} _ := by rw [trivial_lie_zero]; exact Submodule.zero_mem _

private lemma mem_finAddLeftIdeal_iff (R : Type uR) [CommRing R] (a b : ℕ)
    (v : Fin (a + b) → R) :
    v ∈ finAddLeftIdeal R a b ↔ ∀ j : Fin b, v (Fin.natAdd a j) = 0 := by
  change v ∈ Submodule.span R {w : Fin (a + b) → R | ∀ j : Fin b, w (Fin.natAdd a j) = 0} ↔ _
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem _ h => exact h
    | zero => intro j; simp
    | add _ _ _ _ hx hy => intro j; simp [hx j, hy j]
    | smul r _ _ hx => intro j; simp [hx j]
  · intro hv
    exact Submodule.subset_span hv

private lemma mem_finAddRightIdeal_iff (R : Type uR) [CommRing R] (a b : ℕ)
    (v : Fin (a + b) → R) :
    v ∈ finAddRightIdeal R a b ↔ ∀ i : Fin a, v (Fin.castAdd b i) = 0 := by
  change v ∈ Submodule.span R {w : Fin (a + b) → R | ∀ i : Fin a, w (Fin.castAdd b i) = 0} ↔ _
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem _ h => exact h
    | zero => intro i; simp
    | add _ _ _ _ hx hy => intro i; simp [hx i, hy i]
    | smul r _ _ hx => intro i; simp [hx i]
  · intro hv
    exact Submodule.subset_span hv

private lemma isCompl_finAddLeftIdeal_finAddRightIdeal (R : Type uR) [CommRing R] (a b : ℕ) :
    IsCompl (finAddLeftIdeal R a b).toSubmodule (finAddRightIdeal R a b).toSubmodule := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hvL, hvR⟩
    change v ∈ finAddLeftIdeal R a b at hvL
    change v ∈ finAddRightIdeal R a b at hvR
    rw [mem_finAddLeftIdeal_iff] at hvL
    rw [mem_finAddRightIdeal_iff] at hvR
    rw [Submodule.mem_bot]
    funext k
    refine Fin.addCases (fun i ↦ hvR i) (fun j ↦ hvL j) k
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let vL : Fin (a + b) → R := Fin.addCases (fun i ↦ v (Fin.castAdd b i)) (fun _ ↦ 0)
    let vR : Fin (a + b) → R := Fin.addCases (fun _ ↦ 0) (fun j ↦ v (Fin.natAdd a j))
    have hvL : vL ∈ finAddLeftIdeal R a b := by
      rw [mem_finAddLeftIdeal_iff]
      intro j; simp [vL]
    have hvR : vR ∈ finAddRightIdeal R a b := by
      rw [mem_finAddRightIdeal_iff]
      intro i; simp [vR]
    have hsum : vL + vR = v := by
      funext k
      refine Fin.addCases (fun i ↦ by simp [vL, vR]) (fun j ↦ by simp [vL, vR]) k
    rw [← hsum]
    exact Submodule.add_mem_sup hvL hvR

private noncomputable def finAddLeftEquiv (k : Type uR) [Field k] (a b : ℕ) :
    ↥(finAddLeftIdeal k a b) ≃ₗ[k] (Fin a → k) where
  toFun v i := v.val (Fin.castAdd b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨Fin.addCases u (fun _ ↦ 0), (mem_finAddLeftIdeal_iff k a b _).mpr fun j ↦ by simp⟩
  left_inv v := by
    apply Subtype.ext
    ext k_idx
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k_idx
    simp [(mem_finAddLeftIdeal_iff k a b v.val).mp v.property j]
  right_inv u := funext fun i ↦ by simp

private noncomputable def finAddRightEquiv (k : Type uR) [Field k] (a b : ℕ) :
    ↥(finAddRightIdeal k a b) ≃ₗ[k] (Fin b → k) where
  toFun v j := v.val (Fin.natAdd a j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨Fin.addCases (fun _ ↦ 0) u, (mem_finAddRightIdeal_iff k a b _).mpr fun i ↦ by simp⟩
  left_inv v := by
    apply Subtype.ext
    ext k_idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ by simp) k_idx
    simp [(mem_finAddRightIdeal_iff k a b v.val).mp v.property i]
  right_inv u := funext fun j ↦ by simp

/-- Over any field `k`, the abelian split triple `(k^(a + b), k^a × 0, 0 × k^b)` has
`dim M(k^(a + b), k^a × 0, 0 × k^b) = a * b`. -/
theorem finrank_tripleMultiplier_finAdd (k : Type uR) [Field k] (a b : ℕ) :
    Module.finrank k
        (TripleMultiplier k (Fin (a + b) → k) (finAddLeftIdeal k a b) (finAddRightIdeal k a b)) =
      a * b := by
  have : IsLieAbelian (Fin (a + b) → k) := Ring.instIsLieAbelian
  have : IsLieAbelian (finAddLeftIdeal k a b) :=
    ⟨fun x y ↦ Subtype.ext (trivial_lie_zero _ _ x.val y.val)⟩
  have : IsLieAbelian (finAddRightIdeal k a b) :=
    ⟨fun x y ↦ Subtype.ext (trivial_lie_zero _ _ x.val y.val)⟩
  rw [finrank_tripleMultiplier_eq_mul_of_isCompl (finAddLeftIdeal k a b) (finAddRightIdeal k a b)
    (isCompl_finAddLeftIdeal_finAddRightIdeal k a b)]
  have h1 : Module.finrank k (Abelianization k (finAddLeftIdeal k a b)) = a := by
    rw [← (Abelianization.equivOfIsLieAbelian k (finAddLeftIdeal k a b)).toLinearEquiv.finrank_eq,
      (finAddLeftEquiv k a b).finrank_eq, Module.finrank_fin_fun]
  have h2 : Module.finrank k (Abelianization k (finAddRightIdeal k a b)) = b := by
    rw [← (Abelianization.equivOfIsLieAbelian k (finAddRightIdeal k a b)).toLinearEquiv.finrank_eq,
      (finAddRightEquiv k a b).finrank_eq, Module.finrank_fin_fun]
  rw [h1, h2]

/-- Left factor ideal `k × 0` inside `k × TauCeti.heisenberg R`. -/
def prodHeisenbergLeftIdeal (R : Type uR) [CommRing R] :
    LieIdeal R (R × TauCeti.heisenberg R) where
  __ := (LinearMap.inl R R (TauCeti.heisenberg R)).range
  lie_mem {x _} h := by
    obtain ⟨a, rfl⟩ := h
    refine ⟨0, ?_⟩
    ext
    · change 0 = x.1 * a - a * x.1; rw [mul_comm, sub_self]
    · simp

/-- Right factor ideal `0 × TauCeti.heisenberg R` inside `k × TauCeti.heisenberg R`. -/
def prodHeisenbergRightIdeal (R : Type uR) [CommRing R] :
    LieIdeal R (R × TauCeti.heisenberg R) where
  __ := (LinearMap.inr R R (TauCeti.heisenberg R)).range
  lie_mem {x y} h := by
    obtain ⟨b, rfl⟩ := h
    refine ⟨⁅x.2, b⁆, ?_⟩
    ext <;> simp

private lemma isCompl_prodHeisenberg (R : Type uR) [CommRing R] :
    IsCompl (prodHeisenbergLeftIdeal R).toSubmodule
      (prodHeisenbergRightIdeal R).toSubmodule := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro ⟨a, b⟩ ⟨⟨a', ha⟩, ⟨b', hb⟩⟩
    have ha' : b = 0 := congrArg Prod.snd ha.symm
    have hb' : a = 0 := congrArg Prod.fst hb.symm
    simp [ha', hb']
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨a, b⟩ _
    rw [show (a, b) = (a, 0) + (0, b) from by ext <;> simp]
    exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩

/-- Over any field `k`, the split triple `(k × heisenberg k, k × 0, 0 × heisenberg k)` has
`dim M(k × heisenberg k, k × 0, 0 × heisenberg k) = 2`. -/
theorem finrank_tripleMultiplier_prod_heisenberg (k : Type uR) [Field k] :
    Module.finrank k
        (TripleMultiplier k (k × TauCeti.heisenberg k) (prodHeisenbergLeftIdeal k)
          (prodHeisenbergRightIdeal k)) = 2 := by
  rw [finrank_tripleMultiplier_eq_mul_of_isCompl (prodHeisenbergLeftIdeal k)
    (prodHeisenbergRightIdeal k) (isCompl_prodHeisenberg k)]
  let eL : ↥(prodHeisenbergLeftIdeal k) ≃ₗ⁅k⁆ k :=
    { toFun := fun x ↦ x.val.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {x y} ↦ by
        obtain ⟨a, ha⟩ := x.property
        obtain ⟨b, hb⟩ := y.property
        have h1 : x.val = (a, 0) := ha.symm
        have h2 : y.val = (b, 0) := hb.symm
        change ⁅x.val, y.val⁆.1 = ⁅x.val.1, y.val.1⁆
        simp [h1, h2]
      invFun := fun a ↦ ⟨(a, 0), ⟨a, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨a, ha⟩ := x.property
        change (x.val.1, 0) = x.val
        rw [← ha]
        rfl
      right_inv := fun _ ↦ rfl }
  let eR : ↥(prodHeisenbergRightIdeal k) ≃ₗ⁅k⁆ TauCeti.heisenberg k :=
    { toFun := fun x ↦ x.val.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {x y} ↦ rfl
      invFun := fun b ↦ ⟨(0, b), ⟨b, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨b, hb⟩ := x.property
        change (0, x.val.2) = x.val
        rw [← hb]
        rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Module.finrank k (Abelianization k (prodHeisenbergLeftIdeal k)) = 1 := by
    rw [(LieEquiv.abelianizationCongr eL).toLinearEquiv.finrank_eq,
      ← (Abelianization.equivOfIsLieAbelian k k).toLinearEquiv.finrank_eq,
        Module.finrank_self]
  have h2 : Module.finrank k (Abelianization k (prodHeisenbergRightIdeal k)) = 2 := by
    rw [(LieEquiv.abelianizationCongr eR).toLinearEquiv.finrank_eq]
    have hq := Submodule.finrank_quotient_add_finrank
      (derivedSeries k (TauCeti.heisenberg k) 1).toSubmodule
    have hder : Module.finrank k (derivedSeries k (TauCeti.heisenberg k) 1).toSubmodule = 1 := by
      rw [TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
        finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]
    rw [hder, TauCeti.finrank_heisenberg] at hq
    change Module.finrank k
      ((TauCeti.heisenberg k) ⧸ (derivedSeries k (TauCeti.heisenberg k) 1).toSubmodule) = 2
    omega
  rw [h1, h2]

end TripleWitnesses

section HeisenbergWitnesses

/-- The non-split ideal `k X ⊕ k Z` inside `TauCeti.heisenberg R`. -/
def heisenbergXZIdeal (R : Type uR) [CommRing R] : LieIdeal R (TauCeti.heisenberg R) where
  __ := Submodule.span R {TauCeti.heisenbergX R, TauCeti.heisenbergZ R}
  lie_mem {x y} hy := by
    rw [TauCeti.lie_eq_smul_heisenbergZ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))

/-- The non-split ideal `k Y ⊕ k Z` inside `TauCeti.heisenberg R`. -/
def heisenbergYZIdeal (R : Type uR) [CommRing R] : LieIdeal R (TauCeti.heisenberg R) where
  __ := Submodule.span R {TauCeti.heisenbergY R, TauCeti.heisenbergZ R}
  lie_mem {x y} hy := by
    rw [TauCeti.lie_eq_smul_heisenbergZ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))

private lemma inf_heisenbergXZ_YZ (k : Type uR) [Field k] :
    (heisenbergXZIdeal k ⊓ heisenbergYZIdeal k).toSubmodule = k ∙ TauCeti.heisenbergZ k := by
  apply le_antisymm
  · intro A ⟨hX, hY⟩
    change A ∈ Submodule.span k {TauCeti.heisenbergX k, TauCeti.heisenbergZ k} at hX
    change A ∈ Submodule.span k {TauCeti.heisenbergY k, TauCeti.heisenbergZ k} at hY
    have hX' : (A : Matrix (Fin 3) (Fin 3) k) 1 2 = 0 := by
      clear hY
      induction hX using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with rfl | rfl <;> simp
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul r _ _ ha => simp [ha]
    have hY' : (A : Matrix (Fin 3) (Fin 3) k) 0 1 = 0 := by
      clear hX hX'
      induction hY using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with rfl | rfl <;> simp
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul r _ _ ha => simp [ha]
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A, hX', hY',
      zero_smul, zero_smul, zero_add, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    change TauCeti.heisenbergZ k ∈ heisenbergXZIdeal k ∧
      TauCeti.heisenbergZ k ∈ heisenbergYZIdeal k
    exact ⟨Submodule.subset_span (Or.inr rfl), Submodule.subset_span (Or.inr rfl)⟩

/-- For the non-split Heisenberg triple `(heisenberg k, k X ⊕ k Z, k Y ⊕ k Z)`, the first triple
homology `H₁(K_•)` vanishes. -/
theorem subsingleton_tripleHomology_one_heisenberg_nonSplit (k : Type uR) [Field k] :
    Subsingleton (tripleHomology k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
      (heisenbergYZIdeal k) 1) := by
  let _ : Subsingleton
      (↥(heisenbergXZIdeal k ⊓ heisenbergYZIdeal k) ⧸
        ((⁅(⊤ : LieIdeal k (TauCeti.heisenberg k)),
            heisenbergXZIdeal k ⊓ heisenbergYZIdeal k⁆ ⊔
          ⁅heisenbergXZIdeal k, heisenbergYZIdeal k⁆).toSubmodule.comap
          (heisenbergXZIdeal k ⊓ heisenbergYZIdeal k).toSubmodule.subtype)) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hz' : z ∈ k ∙ TauCeti.heisenbergZ k := by
      rw [← inf_heisenbergXZ_YZ k]; exact hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    rw [Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule]
    change c • TauCeti.heisenbergZ k ∈ _
    refine LieSubmodule.mem_sup_right ?_
    rw [← TauCeti.lie_heisenbergX_heisenbergY, ← smul_lie]
    exact LieSubmodule.lie_mem_lie (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.subset_span (Or.inl rfl))
  exact (tripleHomologyOneEquivOfField k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
    (heisenbergYZIdeal k)).injective.subsingleton

private lemma heisenberg_nonSplit_chainTwo_eq_top (k : Type uR) [Field k] :
    tripleChainSubmodule k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
      (heisenbergYZIdeal k) 2 = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [mem_tripleChainSubmodule_iff]
  have hsub1 : Subsingleton (⋀[k]^2 (TauCeti.heisenberg k ⧸ heisenbergXZIdeal k)) := by
    have hdim : Module.finrank k (TauCeti.heisenberg k ⧸ heisenbergXZIdeal k) < 2 := by
      have hq := Submodule.finrank_quotient_add_finrank (heisenbergXZIdeal k).toSubmodule
      change Module.finrank k (TauCeti.heisenberg k ⧸ heisenbergXZIdeal k) +
        Module.finrank k (heisenbergXZIdeal k).toSubmodule =
        Module.finrank k (TauCeti.heisenberg k) at hq
      have hxz : Module.finrank k (heisenbergXZIdeal k).toSubmodule = 2 := by
        have hli : LinearIndependent k ![TauCeti.heisenbergX k, TauCeti.heisenbergZ k] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hg' := congrArg (fun A : TauCeti.heisenberg k ↦
            ((A : Matrix (Fin 3) (Fin 3) k) 0 1, (A : Matrix (Fin 3) (Fin 3) k) 0 2)) hg
          fin_cases i
          · simpa [Fin.sum_univ_two] using congrArg Prod.fst hg'
          · simpa [Fin.sum_univ_two] using congrArg Prod.snd hg'
        have hsp : (heisenbergXZIdeal k).toSubmodule =
            Submodule.span k (Set.range ![TauCeti.heisenbergX k, TauCeti.heisenbergZ k]) := by
          change Submodule.span k {TauCeti.heisenbergX k, TauCeti.heisenbergZ k} = _
          rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
          rfl
        rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
      rw [hxz, TauCeti.finrank_heisenberg] at hq
      omega
    exact ⟨fun a b ↦ by
      rw [exteriorPower.eq_zero_of_finrank_lt 2 hdim a,
        exteriorPower.eq_zero_of_finrank_lt 2 hdim b]⟩
  have hsub2 : Subsingleton (⋀[k]^2 (TauCeti.heisenberg k ⧸ heisenbergYZIdeal k)) := by
    have hdim : Module.finrank k (TauCeti.heisenberg k ⧸ heisenbergYZIdeal k) < 2 := by
      have hq := Submodule.finrank_quotient_add_finrank (heisenbergYZIdeal k).toSubmodule
      change Module.finrank k (TauCeti.heisenberg k ⧸ heisenbergYZIdeal k) +
        Module.finrank k (heisenbergYZIdeal k).toSubmodule =
        Module.finrank k (TauCeti.heisenberg k) at hq
      have hyz : Module.finrank k (heisenbergYZIdeal k).toSubmodule = 2 := by
        have hli : LinearIndependent k ![TauCeti.heisenbergY k, TauCeti.heisenbergZ k] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hg' := congrArg (fun A : TauCeti.heisenberg k ↦
            ((A : Matrix (Fin 3) (Fin 3) k) 1 2, (A : Matrix (Fin 3) (Fin 3) k) 0 2)) hg
          fin_cases i
          · simpa [Fin.sum_univ_two] using congrArg Prod.fst hg'
          · simpa [Fin.sum_univ_two] using congrArg Prod.snd hg'
        have hsp : (heisenbergYZIdeal k).toSubmodule =
            Submodule.span k (Set.range ![TauCeti.heisenbergY k, TauCeti.heisenbergZ k]) := by
          change Submodule.span k {TauCeti.heisenbergY k, TauCeti.heisenbergZ k} = _
          rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
          rfl
        rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
      rw [hyz, TauCeti.finrank_heisenberg] at hq
      omega
    exact ⟨fun a b ↦ by
      rw [exteriorPower.eq_zero_of_finrank_lt 2 hdim a,
        exteriorPower.eq_zero_of_finrank_lt 2 hdim b]⟩
  exact ⟨Subsingleton.elim _ 0, Subsingleton.elim _ 0⟩

private lemma heisenberg_nonSplit_chainDiffOne_range (k : Type uR) [Field k] :
    LinearMap.range
        (tripleChainDiff k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
          (heisenbergYZIdeal k) 1) = ⊤ := by
  have hbot := heisenberg_nonSplit_chainTwo_eq_top k
  rw [eq_top_iff]
  intro x _
  let xv : ⋀[k]^1 (TauCeti.heisenberg k) := x.val
  have hxv : xv ∈ (heisenbergXZIdeal k ⊓ heisenbergYZIdeal k).toSubmodule.comap
      (exteriorPower.oneEquiv k (TauCeti.heisenberg k)).toLinearMap := by
    rw [← tripleChainSubmodule_one_eq_comap]
    exact x.property
  have hx1 : (exteriorPower.oneEquiv k (TauCeti.heisenberg k)) xv ∈
      k ∙ TauCeti.heisenbergZ k := by
    rw [← inf_heisenbergXZ_YZ k]
    exact hxv
  have hx_mem : ∃ c : k, c • TauCeti.heisenbergZ k =
      (exteriorPower.oneEquiv k (TauCeti.heisenberg k)) xv :=
    Submodule.mem_span_singleton.mp hx1
  rcases hx_mem with ⟨c, hc⟩
  refine ⟨⟨c • exteriorPower.ιMulti k 2 ![TauCeti.heisenbergX k, TauCeti.heisenbergY k],
    hbot.symm ▸ Submodule.mem_top⟩, Subtype.ext ?_⟩
  change ceChainDiff k (TauCeti.heisenberg k) 1
      (c • exteriorPower.ιMulti k 2 ![TauCeti.heisenbergX k, TauCeti.heisenbergY k]) = xv
  rw [map_smul, ceChainDiff_one_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, TauCeti.lie_heisenbergX_heisenbergY]
  apply (exteriorPower.oneEquiv k (TauCeti.heisenberg k)).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, Matrix.cons_val_fin_one, hc]

private lemma heisenberg_ceChainDiff_two_eq_zero (k : Type uR) [Field k] :
    ceChainDiff k (TauCeti.heisenberg k) 2 = 0 := by
  refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
  rw [LinearMap.compAlternatingMap_apply, LinearMap.zero_compAlternatingMap,
    zero_apply, ceChainDiff_two_ιMulti]
  have hmem : jacobiRelator k (v 0) (v 1) (v 2) ∈
      jacobiSubmodule k (TauCeti.heisenberg k) := by
    rw [jacobiSubmodule_def]; exact Submodule.subset_span ⟨v 0, v 1, v 2, rfl⟩
  rw [jacobiSubmodule_heisenberg_eq_bot, Submodule.mem_bot] at hmem
  exact hmem

private lemma heisenberg_nonSplit_finrank_one (k : Type uR) [Field k] :
    Module.finrank k (tripleChainSubmodule k (TauCeti.heisenberg k)
      (heisenbergXZIdeal k) (heisenbergYZIdeal k) 1) = 1 := by
  have heq : tripleChainSubmodule k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
      (heisenbergYZIdeal k) 1 ≃ₗ[k]
      (heisenbergXZIdeal k ⊓ heisenbergYZIdeal k).toSubmodule :=
    ((exteriorPower.oneEquiv k (TauCeti.heisenberg k)).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ <| by
        rw [tripleChainSubmodule_one_eq_comap]
        exact Submodule.map_comap_eq_of_surjective
          (exteriorPower.oneEquiv k (TauCeti.heisenberg k)).surjective _)
  rw [heq.finrank_eq, inf_heisenbergXZ_YZ k,
    finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]

private lemma heisenberg_nonSplit_finrank_two (k : Type uR) [Field k] :
    Module.finrank k (tripleChainSubmodule k (TauCeti.heisenberg k)
      (heisenbergXZIdeal k) (heisenbergYZIdeal k) 2) = 3 := by
  have heq2 : tripleChainSubmodule k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
        (heisenbergYZIdeal k) 2 ≃ₗ[k]
      ⋀[k]^2 (TauCeti.heisenberg k) :=
    (LinearEquiv.ofEq _ _ (heisenberg_nonSplit_chainTwo_eq_top k)).trans Submodule.topEquiv
  rw [heq2.finrank_eq, exteriorPower.finrank_eq, TauCeti.finrank_heisenberg]
  decide

/-- Over any field `k`, the non-split Heisenberg triple `(heisenberg k, k X ⊕ k Z, k Y ⊕ k Z)` has
`dim M(heisenberg k, k X ⊕ k Z, k Y ⊕ k Z) = 2`. -/
theorem finrank_tripleMultiplier_heisenberg_nonSplit (k : Type uR) [Field k] :
    Module.finrank k
        (TripleMultiplier k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
          (heisenbergYZIdeal k)) = 2 := by
  have hce2 := heisenberg_ceChainDiff_two_eq_zero k
  have hdim1 := heisenberg_nonSplit_finrank_one k
  have hdim2 : Module.finrank k (tripleChainSubmodule k (TauCeti.heisenberg k)
      (heisenbergXZIdeal k) (heisenbergYZIdeal k) (1 + 1)) = 3 :=
    heisenberg_nonSplit_finrank_two k
  have hrange := heisenberg_nonSplit_chainDiffOne_range k
  have hker_dim : Module.finrank k (LinearMap.ker
      (tripleChainDiff k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
        (heisenbergYZIdeal k) 1)) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (tripleChainDiff k (TauCeti.heisenberg k) (heisenbergXZIdeal k) (heisenbergYZIdeal k) 1)
    have htop_dim : Module.finrank k (LinearMap.range
        (tripleChainDiff k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
          (heisenbergYZIdeal k) 1)) = 1 :=
      (LinearEquiv.ofTop (LinearMap.range _) hrange).finrank_eq.trans hdim1
    omega
  have hrange0 : (LinearMap.range (tripleChainDiff k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
      (heisenbergYZIdeal k) 2)).comap (LinearMap.ker
        (tripleChainDiff k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
          (heisenbergYZIdeal k) 1)).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    rw [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
    have hw0 : u.val = (tripleChainDiff k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
        (heisenbergYZIdeal k) 2 w).val := congrArg Subtype.val hw.symm
    rw [coe_tripleChainDiff, DFunLike.congr_fun hce2 w.val, LinearMap.zero_apply] at hw0
    exact Subtype.ext hw0
  exact (tripleMultiplierQuotEquiv k (TauCeti.heisenberg k) (heisenbergXZIdeal k)
    (heisenbergYZIdeal k)).symm.finrank_eq.trans
      ((Submodule.quotEquivOfEqBot _ hrange0).finrank_eq.trans hker_dim)

end HeisenbergWitnesses

end LieAlgebra
