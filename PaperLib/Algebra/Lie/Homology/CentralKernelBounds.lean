module

public import PaperLib.Algebra.Lie.Homology.Capability
public import PaperLib.Algebra.Lie.Homology.PairGaneaStallings
public import PaperLib.Algebra.Lie.Homology.PairSplitting

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Central Ganea--Stallings Sequence, Epicenter Characterization, and Kernel Bounds

This module develops the central 5-term and 6-term Ganea--Stallings exact sequences for a Lie
algebra `L` and a central Lie ideal `Z ≤ center R L`, characterizes `Z ≤ epicenter k L` by
injectivity of `secondHomologyMap Z.mkQ` and by the quotient/dimension splitting of `M(L ⧸ Z)`,
establishes the sharp dimension bound
`dim ker(M(L) → M(L ⧸ Z)) ≤ dim M(Z) + dim(L ⧸ (L^2 + Z)) * dim Z`, and deduces the
corresponding central kernel bounds and equalities for complemented pair multipliers
`PairMultiplier k L N`.

## Main declarations

* `LieAlgebra.centralPairTensorToSecondHomology`,
  `LieAlgebra.coe_centralPairTensorToSecondHomology_tmul`,
  `LieAlgebra.secondHomologyToCenter`, `LieAlgebra.centerToAbelianization`,
  `LieAlgebra.secondHomologyQuotMapToDerivedInfCenter`: canonical maps in the central
  Ganea--Stallings sequences.
* `LieAlgebra.exact_centralPairTensorToSecondHomology_secondHomologyMap`,
  `LieAlgebra.exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter`,
  `LieAlgebra.secondHomologyQuotMapToDerivedInfCenter_surjective`,
  `LieAlgebra.exact_secondHomologyMap_secondHomologyToCenter`,
  `LieAlgebra.exact_secondHomologyToCenter_centerToAbelianization`,
  `LieAlgebra.exact_centerToAbelianization_abelianizationMap`,
  `LieAlgebra.abelianizationMap_mkQ_surjective`: exactness of the central 5-term and 6-term
  Ganea--Stallings sequences over any commutative ring `R`.
* `LieAlgebra.secondHomologyMap_injective_iff_le_epicenter`,
  `LieAlgebra.secondHomology_epicenter_tfae`: equivalence between `Z ≤ epicenter k L`,
  injectivity of `secondHomologyMap Z.mkQ`, and the exactness/dimension identity
  `M(L) ≃ M(L ⧸ Z) ⧸ W` with `W ≃ L^2 ∩ Z`.
* `LieAlgebra.finrank_secondHomology_quot_le_add`,
  `LieAlgebra.finrank_secondHomology_add_inf_le_quot_add_mul`,
  `LieAlgebra.finrank_secondHomology_add_inf_eq_quot_of_le_epicenter`,
  `LieAlgebra.finrank_ker_secondHomologyMap_le_of_le_center`,
  `LieAlgebra.finrank_secondHomology_add_inf_le_quot_sharp`: central Schur multiplier kernel
  inequalities and sharp bounds.
* `LieAlgebra.derivedSeries_one_inf_eq_bracket_of_isCompl`,
  `LieAlgebra.isCompl_map_mkQ_of_isCompl`,
  `LieAlgebra.finrank_pairMultiplier_add_inf_le_of_isCompl`,
  `LieAlgebra.finrank_pairMultiplier_add_inf_eq_of_isCompl_of_le_epicenter`: central kernel
  bounds and epicenter equalities for complemented pair multipliers.
* `LieAlgebra.not_center_le_epicenter_heisenberg`,
  `LieAlgebra.finrank_secondHomology_heisenberg_sharp`: Heisenberg sharpness witness.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL

open TensorProduct

namespace LieAlgebra

section CentralExactSequences

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

private lemma garlandCover_pair_add_left (a₁ a₂ b : L) :
    GarlandCover.pair R L ![a₁ + a₂, b] =
      GarlandCover.pair R L ![a₁, b] + GarlandCover.pair R L ![a₂, b] := by
  have h0 : ![a₁ + a₂, b] = Function.update ![a₁, b] 0 (a₁ + a₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![a₁, b] 0 a₁ = ![a₁, b] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![a₁, b] 0 a₂ = ![a₂, b] := by ext i; fin_cases i <;> rfl
  rw [h0, (GarlandCover.pair R L).map_update_add, h1, h2]

private lemma garlandCover_pair_smul_left (r : R) (a b : L) :
    GarlandCover.pair R L ![r • a, b] = r • GarlandCover.pair R L ![a, b] := by
  have h0 : ![r • a, b] = Function.update ![a, b] 0 (r • a) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![a, b] 0 a = ![a, b] := by ext i; fin_cases i <;> rfl
  rw [h0, (GarlandCover.pair R L).map_update_smul, h1]

private lemma garlandCover_pair_add_right (a b₁ b₂ : L) :
    GarlandCover.pair R L ![a, b₁ + b₂] =
      GarlandCover.pair R L ![a, b₁] + GarlandCover.pair R L ![a, b₂] := by
  have h0 : ![a, b₁ + b₂] = Function.update ![a, b₁] 1 (b₁ + b₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![a, b₁] 1 b₁ = ![a, b₁] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![a, b₁] 1 b₂ = ![a, b₂] := by ext i; fin_cases i <;> rfl
  rw [h0, (GarlandCover.pair R L).map_update_add, h1, h2]

private lemma garlandCover_pair_smul_right (r : R) (a b : L) :
    GarlandCover.pair R L ![a, r • b] = r • GarlandCover.pair R L ![a, b] := by
  have h0 : ![a, r • b] = Function.update ![a, b] 1 (r • b) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![a, b] 1 b = ![a, b] := by ext i; fin_cases i <;> rfl
  rw [h0, (GarlandCover.pair R L).map_update_smul, h1]

variable (Z : LieIdeal R L) (hZ : Z ≤ center R L)
include hZ

private lemma bracket_top_central_eq_bot : ⁅(⊤ : LieIdeal R L), Z⁆ = ⊥ := by
  rw [LieSubmodule.lie_eq_bot_iff]
  intro x _ z hz
  exact (LieModule.mem_maxTrivSubmodule R L L _).mp (hZ hz) x

private lemma garlandCover_pair_central_mem (z : Z) (x : L) :
    GarlandCover.pair R L ![z.val, x] ∈ SecondHomology R L := by
  change GarlandCover.pair R L ![z.val, x] ∈ (GarlandCover.proj R L).ker
  rw [LieHom.mem_ker, GarlandCover.proj_pair]
  change ⁅z.val, x⁆ = 0
  rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).mp (hZ z.property) x, neg_zero]

private lemma garlandCover_pair_central_lie_eq_zero (z : Z) (a b : L) :
    GarlandCover.pair R L ![z.val, ⁅a, b⁆] = 0 := by
  have hjac := GarlandCover.pair_jacobi R L a b z.val
  have hbz : ⁅b, z.val⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L L _).mp (hZ z.property) b
  have hza : ⁅z.val, a⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).mp (hZ z.property) a, neg_zero]
  have hz1 : GarlandCover.pair R L ![0, a] = 0 :=
    (GarlandCover.pair R L).map_coord_zero 0 rfl
  have hz2 : GarlandCover.pair R L ![0, b] = 0 :=
    (GarlandCover.pair R L).map_coord_zero 0 rfl
  rw [hbz, hza, hz1, hz2, add_zero, add_zero] at hjac
  have hskew : GarlandCover.pair R L ![z.val, ⁅a, b⁆] =
      -GarlandCover.pair R L ![⁅a, b⁆, z.val] := by
    have hp : ![z.val, ⁅a, b⁆] = ![⁅a, b⁆, z.val] ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> rfl
    rw [hp, (GarlandCover.pair R L).map_swap _ (by decide)]
  rw [hskew, hjac, neg_zero]

private noncomputable def centralPairBilin :
    Z →ₗ[R] L →ₗ[R] SecondHomology R L where
  toFun z :=
    { toFun := fun x ↦ ⟨GarlandCover.pair R L ![z.val, x],
        garlandCover_pair_central_mem R L Z hZ z x⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (garlandCover_pair_add_right R L z.val x₁ x₂)
      map_smul' := fun r x ↦ Subtype.ext (garlandCover_pair_smul_right R L r z.val x) }
  map_add' z₁ z₂ := LinearMap.ext fun x ↦ Subtype.ext
    (garlandCover_pair_add_left R L z₁.val z₂.val x)
  map_smul' r z := LinearMap.ext fun x ↦ Subtype.ext
    (garlandCover_pair_smul_left R L r z.val x)

private noncomputable def centralPairBilinAbelian :
    Z →ₗ[R] Abelianization R L →ₗ[R] SecondHomology R L where
  toFun z := (derivedSeries R L 1).toSubmodule.liftQ (centralPairBilin R L Z hZ z) <| by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact Subtype.ext (garlandCover_pair_central_lie_eq_zero R L Z hZ z a b)
  map_add' z₁ z₂ := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      map_add, LinearMap.add_apply]
  map_smul' r z := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Canonical Ganea--Stallings map `Z ⊗[R] Abelianization R L →ₗ[R] SecondHomology R L` for a
central ideal `Z ≤ center R L`, sending `z ⊗ x̄` to `GarlandCover.pair R L ![z, x]`. -/
noncomputable def centralPairTensorToSecondHomology :
    Z ⊗[R] Abelianization R L →ₗ[R] SecondHomology R L :=
  TensorProduct.lift (centralPairBilinAbelian R L Z hZ)

/-- Underlying `GarlandCover R L` representative of `centralPairTensorToSecondHomology` on pure
tensors `z ⊗ₜ Abelianization.mk R L x`. -/
@[simp]
theorem coe_centralPairTensorToSecondHomology_tmul (z : Z) (x : L) :
    (centralPairTensorToSecondHomology R L Z hZ (z ⊗ₜ[R] Abelianization.mk R L x) :
        GarlandCover R L) =
      GarlandCover.pair R L ![z.val, x] := by
  rw [centralPairTensorToSecondHomology, TensorProduct.lift.tmul]
  change (((derivedSeries R L 1).toSubmodule.liftQ (centralPairBilin R L Z hZ z) _)
    (Abelianization.mk R L x) : GarlandCover R L) = _
  rw [Abelianization.mk_def, LieIdeal.mkQ_apply, Submodule.liftQ_apply]
  rfl

private theorem ker_secondHomologyMap_eq_range_centralPairTensor :
    LinearMap.ker (secondHomologyMap Z.mkQ) =
      LinearMap.range (centralPairTensorToSecondHomology R L Z hZ) := by
  refine le_antisymm ?_ ?_
  · rintro u hu
    rw [LinearMap.mem_ker] at hu
    obtain ⟨w, hw_eq⟩ := GarlandCover.mkQ_surjective R L u.val
    have hmap0 : GarlandCover.mkQ R (L ⧸ Z)
        (exteriorPower.map 2 Z.mkQ.toLinearMap w) = 0 := by
      have h1 : garlandCoverMap Z.mkQ u.val = 0 := by
        simpa [coe_secondHomologyMap] using congrArg Subtype.val hu
      rw [← hw_eq, garlandCoverMap_mkQ] at h1
      exact h1
    have hw_jac : exteriorPower.map 2 Z.mkQ.toLinearMap w ∈ jacobiSubmodule R (L ⧸ Z) := by
      rwa [← GarlandCover.ker_mkQ R (L ⧸ Z), LinearMap.mem_ker]
    have hjac_surj : jacobiSubmodule R (L ⧸ Z) ≤
        Submodule.map (exteriorPower.map 2 Z.mkQ.toLinearMap) (jacobiSubmodule R L) := by
      rw [jacobiSubmodule_le_iff]
      intro q₁ q₂ q₃
      obtain ⟨x, rfl⟩ := Z.surjective_mkQ q₁
      obtain ⟨y, rfl⟩ := Z.surjective_mkQ q₂
      obtain ⟨z, rfl⟩ := Z.surjective_mkQ q₃
      refine ⟨jacobiRelator R x y z, ?_, jacobiRelator_map Z.mkQ x y z⟩
      rw [jacobiSubmodule_def]
      exact Submodule.subset_span ⟨x, y, z, rfl⟩
    obtain ⟨j, hj, hj_eq⟩ := Submodule.mem_map.mp (hjac_surj hw_jac)
    let w' : ⋀[R]^2 L := w - j
    have hw'_mem : w' ∈ pairChainSubmodule R L Z 2 := by
      rw [mem_pairChainSubmodule_iff, map_sub, hj_eq, sub_self]
    have hj0 : GarlandCover.mkQ R L j = 0 :=
      LinearMap.mem_ker.mp ((GarlandCover.ker_mkQ R L).symm ▸ hj)
    have hw'_eq : GarlandCover.mkQ R L w' = u.val := by
      rw [map_sub, hj0, sub_zero, hw_eq]
    rw [pairChainSubmodule_two_eq_span] at hw'_mem
    have hgen : ∀ t ∈ ({v | ∃ (z : Z) (x : L), v = exteriorPower.ιMulti R 2 ![z.val, x]} :
        Set (⋀[R]^2 L)),
        t ∈ Submodule.comap (GarlandCover.mkQ R L)
          (Submodule.map (SecondHomology R L).toSubmodule.subtype
            (LinearMap.range (centralPairTensorToSecondHomology R L Z hZ))) := by
      rintro _ ⟨z, x, rfl⟩
      rw [Submodule.mem_comap, Submodule.mem_map]
      refine ⟨centralPairTensorToSecondHomology R L Z hZ (z ⊗ₜ[R] Abelianization.mk R L x),
        LinearMap.mem_range_self _ _, ?_⟩
      change (centralPairTensorToSecondHomology R L Z hZ
        (z ⊗ₜ[R] Abelianization.mk R L x) : GarlandCover R L) =
        GarlandCover.mkQ R L (exteriorPower.ιMulti R 2 ![z.val, x])
      rw [coe_centralPairTensorToSecondHomology_tmul, GarlandCover.mkQ_ιMulti]
    have hw'_comap := (Submodule.span_le.mpr hgen) hw'_mem
    rw [Submodule.mem_comap, Submodule.mem_map] at hw'_comap
    obtain ⟨v, hv, hv_eq⟩ := hw'_comap
    have hv_eq' : v = u := Subtype.ext (hv_eq.trans hw'_eq)
    exact hv_eq' ▸ hv
  · rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    induction t using TensorProduct.inductionOn with
    | tmul z q =>
      obtain ⟨x, rfl⟩ := Abelianization.mk_surjective R L q
      apply Subtype.ext
      rw [coe_secondHomologyMap, coe_centralPairTensorToSecondHomology_tmul,
        garlandCoverMap_pair, ZeroMemClass.coe_zero]
      have hfun : Z.mkQ ∘ ![z.val, x] = ![0, Z.mkQ x] := by
        ext i; fin_cases i <;> simp [Z.mkQ_eq_zero.mpr z.property]
      rw [hfun]
      exact (GarlandCover.pair R (L ⧸ Z)).map_coord_zero 0 rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- Exactness at `SecondHomology R L` in the central Ganea--Stallings sequence:
`Z ⊗[R] Abelianization R L ⟶ SecondHomology R L ⟶ SecondHomology R (L ⧸ Z)`. -/
theorem exact_centralPairTensorToSecondHomology_secondHomologyMap :
    Function.Exact (centralPairTensorToSecondHomology R L Z hZ)
      (secondHomologyMap Z.mkQ) := by
  intro u
  rw [← LinearMap.mem_ker, ker_secondHomologyMap_eq_range_centralPairTensor R L Z hZ,
    LinearMap.mem_range, Set.mem_range]

private noncomputable def centralToPairBracketEquiv :
    ↥Z ≃ₗ[R] (↥Z ⧸ (⁅(⊤ : LieIdeal R L), Z⁆.toSubmodule.comap Z.toSubmodule.subtype)) :=
  (Submodule.quotEquivOfEqBot _ <| by
    rw [bracket_top_central_eq_bot R L Z hZ, LieSubmodule.bot_toSubmodule, Submodule.comap_bot,
      Submodule.ker_subtype]).symm

/-- Canonical homomorphism `SecondHomology R (L ⧸ Z) →ₗ[R] Z` in the 6-term central
Ganea--Stallings sequence. -/
noncomputable def secondHomologyToCenter :
    SecondHomology R (L ⧸ Z) →ₗ[R] Z :=
  (centralToPairBracketEquiv R L Z hZ).symm.toLinearMap.comp (secondHomologyToPairBracketQuot R L Z)

omit hZ in
/-- Canonical inclusion map `Z →ₗ[R] Abelianization R L` in the 6-term central Ganea--Stallings
sequence. -/
noncomputable def centerToAbelianization :
    Z →ₗ[R] Abelianization R L :=
  (Abelianization.mk R L).toLinearMap.comp Z.toSubmodule.subtype

/-- Canonical homomorphism `SecondHomology R (L ⧸ Z) →ₗ[R] ↥(derivedSeries R L 1 ⊓ Z)` in the
central Ganea--Stallings exact sequence. -/
noncomputable def secondHomologyQuotMapToDerivedInfCenter :
    SecondHomology R (L ⧸ Z) →ₗ[R] ↥(derivedSeries R L 1 ⊓ Z) :=
  (Z.toSubmodule.subtype.comp (secondHomologyToCenter R L Z hZ)).codRestrict
    (derivedSeries R L 1 ⊓ Z).toSubmodule fun q ↦ by
    have hex := exact_secondHomologyToPairBracketQuot_pairBracketQuotToAbelianization R L Z
      (secondHomologyToPairBracketQuot R L Z q)
    have hzero : pairBracketQuotToAbelianization R L Z
        (secondHomologyToPairBracketQuot R L Z q) = 0 :=
      hex.mpr ⟨q, rfl⟩
    have hmk : Abelianization.mk R L (secondHomologyToCenter R L Z hZ q).val = 0 := by
      let z := secondHomologyToCenter R L Z hZ q
      have hz_eq : centralToPairBracketEquiv R L Z hZ z =
          secondHomologyToPairBracketQuot R L Z q :=
        (centralToPairBracketEquiv R L Z hZ).apply_symm_apply _
      have hz_mk : (centralToPairBracketEquiv R L Z hZ z) = Submodule.Quotient.mk z := rfl
      rw [← hz_eq, hz_mk, pairBracketQuotToAbelianization_mk] at hzero
      exact hzero
    exact ⟨Abelianization.mk_eq_zero_iff.mp hmk, (secondHomologyToCenter R L Z hZ q).property⟩

/-- Exactness at `SecondHomology R (L ⧸ Z)` for `secondHomologyQuotMapToDerivedInfCenter`:
`SecondHomology R L ⟶ SecondHomology R (L ⧸ Z) ⟶ ↥(derivedSeries R L 1 ⊓ Z)`. -/
theorem exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter :
    Function.Exact (secondHomologyMap Z.mkQ)
      (secondHomologyQuotMapToDerivedInfCenter R L Z hZ) := by
  have hex := exact_secondHomologyMap_secondHomologyToPairBracketQuot R L Z
  intro q
  constructor
  · intro hq
    have hval : secondHomologyToCenter R L Z hZ q = 0 :=
      Subtype.ext (congrArg (Subtype.val : ↥(derivedSeries R L 1 ⊓ Z) → L) hq)
    have hp : secondHomologyToPairBracketQuot R L Z q = 0 :=
      (centralToPairBracketEquiv R L Z hZ).symm.injective (hval.trans (map_zero _).symm)
    exact (hex q).mp hp
  · rintro ⟨u, hu⟩
    have hp : secondHomologyToPairBracketQuot R L Z q = 0 := (hex q).mpr ⟨u, hu⟩
    exact Subtype.ext <| by
      change (secondHomologyToCenter R L Z hZ q).val = 0
      simp [secondHomologyToCenter, hp]

/-- Surjectivity of `secondHomologyQuotMapToDerivedInfCenter` onto `↥(derivedSeries R L 1 ⊓ Z)`. -/
theorem secondHomologyQuotMapToDerivedInfCenter_surjective :
    Function.Surjective (secondHomologyQuotMapToDerivedInfCenter R L Z hZ) := by
  rintro ⟨z, hz_der, hz_Z⟩
  have hex := exact_secondHomologyToPairBracketQuot_pairBracketQuotToAbelianization R L Z
    (Submodule.Quotient.mk ⟨z, hz_Z⟩)
  have hzero : pairBracketQuotToAbelianization R L Z
      (Submodule.Quotient.mk (⟨z, hz_Z⟩ : Z)) = 0 := by
    rw [pairBracketQuotToAbelianization_mk, Abelianization.mk_eq_zero_iff]
    exact hz_der
  obtain ⟨q, hq⟩ := hex.mp hzero
  refine ⟨q, Subtype.ext ?_⟩
  change (secondHomologyToCenter R L Z hZ q).val = z
  have hz_eq : (centralToPairBracketEquiv R L Z hZ).symm
      (Submodule.Quotient.mk ⟨z, hz_Z⟩) = ⟨z, hz_Z⟩ := rfl
  have hq' := congrArg (centralToPairBracketEquiv R L Z hZ).symm hq
  exact congrArg Subtype.val (hq'.trans hz_eq)

/-- Exactness at `SecondHomology R (L ⧸ Z)` in the 6-term central Ganea--Stallings sequence:
`SecondHomology R L ⟶ SecondHomology R (L ⧸ Z) ⟶ Z`. -/
theorem exact_secondHomologyMap_secondHomologyToCenter :
    Function.Exact (secondHomologyMap Z.mkQ) (secondHomologyToCenter R L Z hZ) := by
  intro q
  constructor
  · intro hq
    exact (exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter R L Z hZ q).mp
      (Subtype.ext (congrArg (Subtype.val : ↥Z → L) hq))
  · rintro ⟨u, hu⟩
    have hq := (exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter R L Z hZ q).mpr
      ⟨u, hu⟩
    exact Subtype.ext (congrArg (Subtype.val : ↥(derivedSeries R L 1 ⊓ Z) → L) hq)

/-- Exactness at `Z` in the 6-term central Ganea--Stallings sequence:
`SecondHomology R (L ⧸ Z) ⟶ Z ⟶ Abelianization R L`. -/
theorem exact_secondHomologyToCenter_centerToAbelianization :
    Function.Exact (secondHomologyToCenter R L Z hZ) (centerToAbelianization R L Z) := by
  intro z
  have hex := exact_secondHomologyToPairBracketQuot_pairBracketQuotToAbelianization R L Z
    (centralToPairBracketEquiv R L Z hZ z)
  have hmk : pairBracketQuotToAbelianization R L Z (centralToPairBracketEquiv R L Z hZ z) =
      centerToAbelianization R L Z z := by
    change pairBracketQuotToAbelianization R L Z (Submodule.Quotient.mk z) = _
    rw [pairBracketQuotToAbelianization_mk]
    rfl
  rw [hmk] at hex
  constructor
  · intro hz0
    obtain ⟨q, hq⟩ := hex.mp hz0
    refine ⟨q, (centralToPairBracketEquiv R L Z hZ).injective ?_⟩
    exact ((centralToPairBracketEquiv R L Z hZ).apply_symm_apply
      (secondHomologyToPairBracketQuot R L Z q)).trans hq
  · rintro ⟨q, rfl⟩
    exact hex.mpr ⟨q, ((centralToPairBracketEquiv R L Z hZ).apply_symm_apply _).symm⟩

omit hZ in
/-- Exactness at `Abelianization R L` in the 6-term central Ganea--Stallings sequence:
`Z ⟶ Abelianization R L ⟶ Abelianization R (L ⧸ Z)`. -/
theorem exact_centerToAbelianization_abelianizationMap :
    Function.Exact (centerToAbelianization R L Z) Z.mkQ.abelianizationMap.toLinearMap := by
  have hex := exact_pairBracketQuotToAbelianization_abelianizationMap R L Z
  intro q
  rw [hex q]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    refine ⟨z, ?_⟩
    change Abelianization.mk R L z.val = q
    simpa [pairBracketQuotToAbelianization_mk] using hu
  · rintro ⟨z, hz⟩
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    change Abelianization.mk R L z.val = q at hz
    simpa [pairBracketQuotToAbelianization_mk] using hz

omit hZ in
/-- Surjectivity of `Z.mkQ.abelianizationMap` at the terminal term of the central sequence. -/
theorem abelianizationMap_mkQ_surjective :
    Function.Surjective Z.mkQ.abelianizationMap :=
  LieHom.abelianizationMap_surjective Z.surjective_mkQ

end CentralExactSequences

section CentralEpicenter

private instance instFiniteSecondHomology {k : Type uR} [Field k] {L : Type uL}
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] :
    Module.Finite k (SecondHomology k L) :=
  let _ : Module.Finite k (GarlandCover k L) :=
    Module.Finite.of_surjective (GarlandCover.mkQ k L) (GarlandCover.mkQ_surjective k L)
  inferInstanceAs (Module.Finite k (GarlandCover.proj k L).ker.toSubmodule)

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]

private lemma garlandCover_pair_eq_zero_of_mem_epicenter {z : L} (hz : z ∈ epicenter k L)
    (y : L) :
    GarlandCover.pair k L ![z, y] = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ ↦ ?_
  let α : LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k) :=
    (twoCocycleEquivGarlandHom k L (TrivialLieModule k L k)).symm
      ((TrivialLieModule.equiv k L k).symm.toLinearMap.comp φ)
  have hzero := congrArg (TrivialLieModule.equiv k L k)
    (((mem_epicenter_iff k L).mp hz).2 α y)
  have happ : twoCocycleEquivGarlandHom k L (TrivialLieModule k L k) α
      (GarlandCover.pair k L ![z, y]) = α.val z y :=
    twoCocycleEquivGarlandHom_apply_pair k L (TrivialLieModule k L k) α z y
  have hid : twoCocycleEquivGarlandHom k L (TrivialLieModule k L k) α =
      (TrivialLieModule.equiv k L k).symm.toLinearMap.comp φ :=
    (twoCocycleEquivGarlandHom k L (TrivialLieModule k L k)).apply_symm_apply _
  rw [hid, LinearMap.comp_apply] at happ
  rw [← happ, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_zero] at hzero
  exact hzero

variable (Z : LieIdeal k L) (hZ : Z ≤ center k L)
include hZ

/-- **Central kernel-epicenter characterization**: for any central ideal `Z ≤ center k L`, the
map `secondHomologyMap Z.mkQ : M(L) → M(L ⧸ Z)` is injective iff `Z ≤ epicenter k L`. -/
theorem secondHomologyMap_injective_iff_le_epicenter :
    Function.Injective (secondHomologyMap Z.mkQ) ↔ Z ≤ epicenter k L := by
  constructor
  · intro hinj z hz
    refine (mem_epicenter_iff k L).mpr ⟨hZ hz, fun α y ↦ ?_⟩
    let u : SecondHomology k L :=
      ⟨GarlandCover.pair k L ![z, y], garlandCover_pair_central_mem k L Z hZ ⟨z, hz⟩ y⟩
    have hmap : secondHomologyMap Z.mkQ u = 0 := Subtype.ext <| by
      rw [coe_secondHomologyMap, ZeroMemClass.coe_zero]
      change garlandCoverMap Z.mkQ (GarlandCover.pair k L ![z, y]) = 0
      rw [garlandCoverMap_pair]
      have hfun : Z.mkQ ∘ ![z, y] = ![0, Z.mkQ y] := by
        ext i; fin_cases i <;> simp [Z.mkQ_eq_zero.mpr hz]
      rw [hfun]
      exact (GarlandCover.pair k (L ⧸ Z)).map_coord_zero 0 rfl
    have hu0 : u = 0 := hinj (hmap.trans (map_zero _).symm)
    have hpair0 : GarlandCover.pair k L ![z, y] = 0 := congrArg Subtype.val hu0
    have happ := twoCocycleEquivGarlandHom_apply_pair k L (TrivialLieModule k L k) α z y
    rw [hpair0, map_zero] at happ
    exact happ.symm
  · intro hepi
    rw [← LinearMap.ker_eq_bot,
      (exact_centralPairTensorToSecondHomology_secondHomologyMap k L Z hZ).linearMap_ker_eq,
      LinearMap.range_eq_bot]
    refine TensorProduct.ext' fun z q ↦ ?_
    obtain ⟨x, rfl⟩ := Abelianization.mk_surjective k L q
    apply Subtype.ext
    rw [coe_centralPairTensorToSecondHomology_tmul, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    exact garlandCover_pair_eq_zero_of_mem_epicenter k L (hepi z.property) x

private lemma finrank_range_secondHomologyMap_add_inf [FiniteDimensional k L] :
    Module.finrank k (LinearMap.range (secondHomologyMap Z.mkQ)) +
        Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) =
      Module.finrank k (SecondHomology k (L ⧸ Z)) := by
  have hrn_γ := LinearMap.finrank_range_add_finrank_ker
    (secondHomologyQuotMapToDerivedInfCenter k L Z hZ)
  have hex_βγ := exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter k L Z hZ
  rw [LinearMap.range_eq_top.mpr (secondHomologyQuotMapToDerivedInfCenter_surjective k L Z hZ),
    finrank_top, hex_βγ.linearMap_ker_eq] at hrn_γ
  rw [add_comm] at hrn_γ
  exact hrn_γ

/-- Over a finite-dimensional Lie algebra `L` with central ideal `Z ≤ center k L`, the four
conditions describing central capability reduction are equivalent:
(i) `∃ W ≤ M(L ⧸ Z)` with `W ≃ L^2 ∩ Z` and `M(L) ≃ M(L ⧸ Z) ⧸ W`,
(ii) `dim M(L) + dim(L^2 ∩ Z) = dim M(L ⧸ Z)`,
(iii) `secondHomologyMap Z.mkQ` is injective,
(iv) `Z ≤ epicenter k L`. -/
theorem secondHomology_epicenter_tfae [FiniteDimensional k L] :
    List.TFAE
      [ ∃ W : Submodule k (SecondHomology k (L ⧸ Z)),
          Nonempty (W ≃ₗ[k] ↥(derivedSeries k L 1 ⊓ Z)) ∧
            Nonempty (SecondHomology k L ≃ₗ[k] SecondHomology k (L ⧸ Z) ⧸ W),
        Module.finrank k (SecondHomology k L) +
            Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) =
          Module.finrank k (SecondHomology k (L ⧸ Z)),
        Function.Injective (secondHomologyMap Z.mkQ),
        Z ≤ epicenter k L ] := by
  let β := secondHomologyMap Z.mkQ
  let γ := secondHomologyQuotMapToDerivedInfCenter k L Z hZ
  have hsurj_γ : Function.Surjective γ :=
    secondHomologyQuotMapToDerivedInfCenter_surjective k L Z hZ
  have hker_γ_range : LinearMap.ker γ = LinearMap.range β :=
    (exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter k L Z hZ).linearMap_ker_eq
  have hrn_γ : Module.finrank k (LinearMap.range β) +
      Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) =
      Module.finrank k (SecondHomology k (L ⧸ Z)) :=
    finrank_range_secondHomologyMap_add_inf k L Z hZ
  tfae_have 1 → 2 := by
    rintro ⟨W, ⟨eW⟩, ⟨eQ⟩⟩
    have hq := Submodule.finrank_quotient_add_finrank W
    rw [← eQ.finrank_eq, eW.finrank_eq] at hq
    exact hq
  tfae_have 2 → 3 := by
    intro hdim
    have hrn_β := LinearMap.finrank_range_add_finrank_ker β
    have hker0 : Module.finrank k (LinearMap.ker β) = 0 := by omega
    rw [← LinearMap.ker_eq_bot, Submodule.finrank_eq_zero.mp hker0]
  tfae_have 3 → 1 := by
    intro hinj
    have he1 : SecondHomology k L ≃ₗ[k] LinearMap.range β :=
      LinearEquiv.ofInjective β hinj
    have he2 : SecondHomology k L ≃ₗ[k] LinearMap.ker γ :=
      he1.trans (LinearEquiv.ofEq _ _ hker_γ_range.symm)
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker γ)
    have hq1 : (SecondHomology k (L ⧸ Z) ⧸ LinearMap.ker γ) ≃ₗ[k]
        ↥(derivedSeries k L 1 ⊓ Z) :=
      γ.quotKerEquivOfSurjective hsurj_γ
    have hq2 : W ≃ₗ[k] (SecondHomology k (L ⧸ Z) ⧸ LinearMap.ker γ) :=
      (Submodule.quotientEquivOfIsCompl (LinearMap.ker γ) W hW).symm
    have hq3 : (SecondHomology k (L ⧸ Z) ⧸ W) ≃ₗ[k] LinearMap.ker γ :=
      Submodule.quotientEquivOfIsCompl W (LinearMap.ker γ) hW.symm
    exact ⟨W, ⟨hq2.trans hq1⟩, ⟨he2.trans hq3.symm⟩⟩
  tfae_have 3 ↔ 4 := secondHomologyMap_injective_iff_le_epicenter k L Z hZ
  tfae_finish

/-- Dimension inequality `dim M(L ⧸ Z) ≤ dim M(L) + dim (L^2 ∩ Z)` for `Z ≤ center k L`. -/
theorem finrank_secondHomology_quot_le_add [FiniteDimensional k L] :
    Module.finrank k (SecondHomology k (L ⧸ Z)) ≤
      Module.finrank k (SecondHomology k L) +
        Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) := by
  have hrn_γ := finrank_range_secondHomologyMap_add_inf k L Z hZ
  have hle : Module.finrank k (LinearMap.range (secondHomologyMap Z.mkQ)) ≤
      Module.finrank k (SecondHomology k L) :=
    LinearMap.finrank_range_le _
  omega

/-- Dimension inequality
`dim M(L) + dim (L^2 ∩ Z) ≤ dim M(L ⧸ Z) + dim Z * dim (L ⧸ L^2)` for `Z ≤ center k L`. -/
theorem finrank_secondHomology_add_inf_le_quot_add_mul [FiniteDimensional k L] :
    Module.finrank k (SecondHomology k L) +
        Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) ≤
      Module.finrank k (SecondHomology k (L ⧸ Z)) +
        Module.finrank k Z * Module.finrank k (Abelianization k L) := by
  have hrn_β := LinearMap.finrank_range_add_finrank_ker (secondHomologyMap Z.mkQ)
  have hrn_γ := finrank_range_secondHomologyMap_add_inf k L Z hZ
  rw [(exact_centralPairTensorToSecondHomology_secondHomologyMap k L Z hZ).linearMap_ker_eq]
    at hrn_β
  have hle : Module.finrank k
        (LinearMap.range (centralPairTensorToSecondHomology k L Z hZ)) ≤
      Module.finrank k Z * Module.finrank k (Abelianization k L) := by
    calc Module.finrank k (LinearMap.range (centralPairTensorToSecondHomology k L Z hZ))
        ≤ Module.finrank k (Z ⊗[k] Abelianization k L) := LinearMap.finrank_range_le _
      _ = Module.finrank k Z * Module.finrank k (Abelianization k L) :=
          Module.finrank_tensorProduct
  omega

/-- Dimension equality `dim M(L) + dim (L^2 ∩ Z) = dim M(L ⧸ Z)` when `Z ≤ epicenter k L`. -/
theorem finrank_secondHomology_add_inf_eq_quot_of_le_epicenter [FiniteDimensional k L]
    (hepi : Z ≤ epicenter k L) :
    Module.finrank k (SecondHomology k L) +
        Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) =
      Module.finrank k (SecondHomology k (L ⧸ Z)) :=
  (secondHomology_epicenter_tfae k L Z hZ).out 4 2 |>.mp hepi

end CentralEpicenter

section SharpCentralKernelBounds

variable {k : Type uR} [Field k] {L : Type uL} [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

/-- **Sharp central kernel bound**: for any central ideal `Z ≤ center k L`,
`dim ker(M(L) → M(L ⧸ Z)) ≤ dim M(Z) + dim (L ⧸ (L^2 + Z)) * dim Z`. -/
theorem finrank_ker_secondHomologyMap_le_of_le_center (Z : LieIdeal k L)
    (hZ : Z ≤ center k L) :
    Module.finrank k (LinearMap.ker (secondHomologyMap Z.mkQ)) ≤
      Module.finrank k (SecondHomology k Z) +
        Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ Z).toSubmodule) * Module.finrank k Z := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (derivedSeries k L 1 ⊔ Z).toSubmodule
  let ψZ : Z ⊗[k] W →ₗ[k] SecondHomology k L :=
    TensorProduct.lift
      { toFun := fun z ↦ (centralPairBilin k L Z hZ z).comp W.subtype
        map_add' := fun z₁ z₂ ↦ LinearMap.ext fun w ↦
          congrArg (fun φ : L →ₗ[k] SecondHomology k L ↦ φ w.val)
            (map_add (centralPairBilin k L Z hZ) z₁ z₂)
        map_smul' := fun r z ↦ LinearMap.ext fun w ↦
          congrArg (fun φ : L →ₗ[k] SecondHomology k L ↦ φ w.val)
            (map_smul (centralPairBilin k L Z hZ) r z) }
  let Ψ : SecondHomology k Z × (Z ⊗[k] W) →ₗ[k] SecondHomology k L :=
    (secondHomologyMap Z.toLieSubalgebra.incl).coprod ψZ
  have hle : LinearMap.ker (secondHomologyMap Z.mkQ) ≤ LinearMap.range Ψ := by
    rw [(exact_centralPairTensorToSecondHomology_secondHomologyMap k L Z hZ).linearMap_ker_eq,
      LinearMap.range_le_iff_comap, eq_top_iff]
    suffices h_all : ∀ t : Z ⊗[k] Abelianization k L,
        centralPairTensorToSecondHomology k L Z hZ t ∈ LinearMap.range Ψ from fun t _ ↦ h_all t
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul z q =>
      obtain ⟨x, rfl⟩ := Abelianization.mk_surjective k L q
      obtain ⟨u, hu, w, hw, huxw⟩ := Submodule.mem_sup.mp
        (hW.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
      rw [LieSubmodule.mem_toSubmodule, LieSubmodule.mem_sup] at hu
      obtain ⟨d, hd, z', hz', rfl⟩ := hu
      have hd0 : Abelianization.mk k L d = 0 := Abelianization.mk_eq_zero_iff.mpr hd
      have hx_ab : Abelianization.mk k L x =
          Abelianization.mk k L z' + Abelianization.mk k L w := by
        rw [← huxw, map_add, map_add, hd0, zero_add]
      rw [hx_ab, tmul_add, map_add]
      refine Submodule.add_mem _ ?_ ?_
      · let uz : SecondHomology k Z.toLieSubalgebra :=
          ⟨GarlandCover.pair k Z.toLieSubalgebra ![⟨z.val, z.property⟩, ⟨z', hz'⟩], by
            change GarlandCover.pair k Z.toLieSubalgebra ![⟨z.val, z.property⟩, ⟨z', hz'⟩] ∈
              (GarlandCover.proj k Z.toLieSubalgebra).ker
            rw [LieHom.mem_ker, GarlandCover.proj_pair]
            apply Subtype.ext
            rw [LieSubalgebra.coe_bracket]
            change ⁅z.val, z'⁆ = 0
            rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L _).mp
                (hZ z.property) z', neg_zero]⟩
        refine ⟨(uz, 0), Subtype.ext ?_⟩
        change ((secondHomologyMap Z.toLieSubalgebra.incl uz + ψZ 0 : SecondHomology k L) :
            GarlandCover k L) =
          (centralPairTensorToSecondHomology k L Z hZ
            (z ⊗ₜ[k] Abelianization.mk k L z') : GarlandCover k L)
        rw [map_zero, add_zero, coe_secondHomologyMap, coe_centralPairTensorToSecondHomology_tmul,
          garlandCoverMap_pair]
        congr 1; ext i; fin_cases i <;> rfl
      · refine ⟨(0, z ⊗ₜ[k] ⟨w, hw⟩), Subtype.ext ?_⟩
        change ((secondHomologyMap Z.toLieSubalgebra.incl 0 +
            ψZ (z ⊗ₜ[k] ⟨w, hw⟩) : SecondHomology k L) : GarlandCover k L) =
          (centralPairTensorToSecondHomology k L Z hZ
            (z ⊗ₜ[k] Abelianization.mk k L w) : GarlandCover k L)
        rw [map_zero, zero_add, coe_centralPairTensorToSecondHomology_tmul]
        rfl
    | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  have hW_dim : Module.finrank k W =
      Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ Z).toSubmodule) :=
    (Submodule.quotientEquivOfIsCompl (derivedSeries k L 1 ⊔ Z).toSubmodule W hW).symm.finrank_eq
  calc Module.finrank k (LinearMap.ker (secondHomologyMap Z.mkQ))
      ≤ Module.finrank k (LinearMap.range Ψ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k (SecondHomology k Z × (Z ⊗[k] W)) := LinearMap.finrank_range_le Ψ
    _ = Module.finrank k (SecondHomology k Z) + Module.finrank k Z * Module.finrank k W := by
        rw [Module.finrank_prod, Module.finrank_tensorProduct]
    _ = Module.finrank k (SecondHomology k Z) +
          Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ Z).toSubmodule) * Module.finrank k Z := by
        rw [hW_dim, mul_comm]

/-- **Sharp central extension bound**: for any central ideal `Z ≤ center k L`,
`dim M(L) + dim (L^2 ∩ Z) ≤ dim M(L ⧸ Z) + dim M(Z) + dim (L ⧸ (L^2 + Z)) * dim Z`. -/
theorem finrank_secondHomology_add_inf_le_quot_sharp (Z : LieIdeal k L)
    (hZ : Z ≤ center k L) :
    Module.finrank k (SecondHomology k L) +
        Module.finrank k ↥(derivedSeries k L 1 ⊓ Z) ≤
      Module.finrank k (SecondHomology k (L ⧸ Z)) +
        Module.finrank k (SecondHomology k Z) +
        Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ Z).toSubmodule) * Module.finrank k Z := by
  have hrn_β := LinearMap.finrank_range_add_finrank_ker (secondHomologyMap Z.mkQ)
  have hrn_γ := finrank_range_secondHomologyMap_add_inf k L Z hZ
  have hker := finrank_ker_secondHomologyMap_le_of_le_center Z hZ
  omega

omit [FiniteDimensional k L] in
/-- When an ideal `N` admits a Lie subalgebra complement `S` (`L = N ⊕ S`),
`L^2 ∩ N = [L, N]`. -/
theorem derivedSeries_one_inf_eq_bracket_of_isCompl (N : LieIdeal k L) (S : LieSubalgebra k L)
    (hNS : IsCompl N.toSubmodule S.toSubmodule) :
    derivedSeries k L 1 ⊓ N = ⁅(⊤ : LieIdeal k L), N⁆ := by
  refine le_antisymm ?_ ?_
  · intro x ⟨hx_der, hxN⟩
    have hx_span : x ∈ Submodule.span k {t | ∃ a b : L, ⁅a, b⁆ = t} := by
      rw [← coe_derivedSeries_one_eq]
      exact hx_der
    have hmem_sup : x ∈ ⁅(⊤ : LieIdeal k L), N⁆.toSubmodule ⊔ S.toSubmodule := by
      refine (Submodule.span_le.mpr ?_) hx_span
      rintro _ ⟨a, b, rfl⟩
      obtain ⟨n₁, hn₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp
        (hNS.codisjoint.eq_top ▸ Submodule.mem_top (x := a))
      obtain ⟨n₂, hn₂, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp
        (hNS.codisjoint.eq_top ▸ Submodule.mem_top (x := b))
      rw [add_lie, lie_add, lie_add]
      have h12 : ⁅n₁, n₂⁆ ∈ ⁅(⊤ : LieIdeal k L), N⁆ :=
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hn₂
      have h1s : ⁅n₁, s₂⁆ ∈ ⁅(⊤ : LieIdeal k L), N⁆ := by
        rw [← lie_skew]; exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top s₂) hn₁)
      have hs2 : ⁅s₁, n₂⁆ ∈ ⁅(⊤ : LieIdeal k L), N⁆ :=
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hn₂
      have hss : ⁅s₁, s₂⁆ ∈ S := S.lie_mem hs₁ hs₂
      refine Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left h12) (Submodule.mem_sup_left h1s))
        (Submodule.add_mem _ (Submodule.mem_sup_left hs2) (Submodule.mem_sup_right hss))
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hmem_sup
    have huN : u ∈ N := LieSubmodule.lie_le_right _ _ hu
    have hvN : v ∈ N := by
      have hdiff : u + v - u ∈ N := N.sub_mem hxN huN
      simpa using hdiff
    have hv0 : v = 0 := (Submodule.disjoint_def.mp hNS.disjoint) v hvN hv
    simpa [hv0] using hu
  · refine le_inf ?_ (LieSubmodule.lie_le_right _ _)
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.mono_lie_right _ le_top

omit [FiniteDimensional k L] in
/-- When `L = N ⊕ S` as `N : LieIdeal` and `S : LieSubalgebra`, and `K ≤ N` is an ideal of `L`,
the images `N.map K.mkQ` and `S.map K.mkQ` form complementary ideal and subalgebra in `L ⧸ K`. -/
theorem isCompl_map_mkQ_of_isCompl (N : LieIdeal k L) (S : LieSubalgebra k L)
    (hNS : IsCompl N.toSubmodule S.toSubmodule) {K : LieIdeal k L} (hKN : K ≤ N) :
    IsCompl (N.map K.mkQ).toSubmodule (S.map K.mkQ).toSubmodule := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro q ⟨hqN, hqS⟩
    have hqN' : q ∈ ((N.map K.mkQ).toSubmodule : Submodule k (L ⧸ K)) := hqN
    have hqS' : q ∈ ((S.map K.mkQ).toSubmodule : Submodule k (L ⧸ K)) := hqS
    rw [LieIdeal.coe_map_of_surjective K.surjective_mkQ, Submodule.mem_map] at hqN'
    rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map] at hqS'
    obtain ⟨n, hn, hnq⟩ := hqN'
    obtain ⟨s, hs, hsq⟩ := hqS'
    have hdiff : n - s ∈ K := by
      rw [← K.mkQ_eq_zero, map_sub]
      change (K.mkQ : L →ₗ[k] L ⧸ K) n - K.mkQ s = 0
      rw [hnq, hsq, sub_self]
    have hsN : s ∈ N := by
      have hsub : n - (n - s) ∈ N := N.sub_mem hn (hKN hdiff)
      simpa using hsub
    have hs0 : s = 0 := (Submodule.disjoint_def.mp hNS.disjoint) s hsN hs
    rw [← hsq, hs0, map_zero, Submodule.mem_bot]
  · rw [codisjoint_iff, eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := K.surjective_mkQ q
    obtain ⟨n, hn, s, hs, rfl⟩ := Submodule.mem_sup.mp
      (hNS.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add]
    refine Submodule.add_mem_sup (LieIdeal.mem_map hn) ?_
    rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
    exact ⟨s, hs, rfl⟩

omit [FiniteDimensional k L] in
private noncomputable def quotMapQuotEquivOfLe {N K : LieIdeal k L} (hKN : K ≤ N) :
    ((L ⧸ K) ⧸ N.map K.mkQ) ≃ₗ⁅k⁆ (L ⧸ N) := by
  let f : (L ⧸ K) →ₗ⁅k⁆ (L ⧸ N) :=
    K.liftQ N.mkQ fun x hx ↦ by
      rw [LieHom.mem_ker, LieIdeal.mkQ_eq_zero]
      exact hKN hx
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := N.surjective_mkQ y
    refine ⟨K.mkQ x, ?_⟩
    change K.liftQ N.mkQ _ (K.mkQ x) = N.mkQ x
    rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
  have hf_ker : f.ker = N.map K.mkQ := by
    ext q
    obtain ⟨x, rfl⟩ := K.surjective_mkQ q
    rw [LieHom.mem_ker]
    change K.liftQ N.mkQ _ (K.mkQ x) = 0 ↔ K.mkQ x ∈ N.map K.mkQ
    conv_lhs => rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
    conv_rhs =>
      rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective K.surjective_mkQ,
        Submodule.mem_map]
    rw [LieIdeal.mkQ_eq_zero]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨n, hn, hnx⟩
      have hdiff : x - n ∈ K := by
        rw [← K.mkQ_eq_zero, map_sub]
        change K.mkQ x - (K.mkQ : L →ₗ[k] L ⧸ K) n = 0
        rw [hnx, sub_self]
      simpa using N.add_mem (hKN hdiff) hn
  let g : ((L ⧸ K) ⧸ N.map K.mkQ) →ₗ⁅k⁆ (L ⧸ N) :=
    (N.map K.mkQ).liftQ f fun _ hq ↦ hf_ker.symm ▸ hq
  refine LieEquiv.ofBijective g ⟨?_, ?_⟩
  · rw [← LieHom.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨u, rfl⟩ := (N.map K.mkQ).surjective_mkQ q
    rw [LieHom.mem_ker] at hq
    change (N.map K.mkQ).liftQ f _ ((N.map K.mkQ).mkQ u) = 0 at hq
    rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply] at hq
    rw [LieSubmodule.mem_bot, LieIdeal.mkQ_eq_zero, ← hf_ker]
    exact hq
  · intro y
    obtain ⟨u, rfl⟩ := hf_surj y
    refine ⟨(N.map K.mkQ).mkQ u, ?_⟩
    change (N.map K.mkQ).liftQ f _ ((N.map K.mkQ).mkQ u) = f u
    rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]

omit [FiniteDimensional k L] in
private lemma derivedSeries_one_inf_eq_inf_bracket_of_le (N : LieIdeal k L)
    (S : LieSubalgebra k L) (hNS : IsCompl N.toSubmodule S.toSubmodule) {K : LieIdeal k L}
    (hKN : K ≤ N) :
    derivedSeries k L 1 ⊓ K = K ⊓ ⁅(⊤ : LieIdeal k L), N⁆ := by
  have hinf : K ⊓ (derivedSeries k L 1 ⊓ N) = K ⊓ ⁅(⊤ : LieIdeal k L), N⁆ := by
    rw [derivedSeries_one_inf_eq_bracket_of_isCompl N S hNS]
  calc derivedSeries k L 1 ⊓ K
      = K ⊓ derivedSeries k L 1 := inf_comm _ _
    _ = (K ⊓ N) ⊓ derivedSeries k L 1 := by rw [inf_eq_left.mpr hKN]
    _ = K ⊓ (derivedSeries k L 1 ⊓ N) := by rw [inf_assoc, inf_comm N _]
    _ = K ⊓ ⁅(⊤ : LieIdeal k L), N⁆ := hinf

/-- **Complemented pair central kernel bound**: if an ideal `N` admits a Lie subalgebra
complement `S` in `L` and `K ≤ N ∩ center k L`, then
`dim M(L, N) + dim (K ∩ [L, N]) ≤ dim M(L ⧸ K, N ⧸ K) + dim M(K) + dim (L ⧸ (L^2 + K)) * dim K`.
-/
theorem finrank_pairMultiplier_add_inf_le_of_isCompl (N : LieIdeal k L) (S : LieSubalgebra k L)
    (hNS : IsCompl N.toSubmodule S.toSubmodule) (K : LieIdeal k L) (hKN : K ≤ N)
    (hKZ : K ≤ center k L) :
    Module.finrank k (PairMultiplier k L N) +
        Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), N⁆) ≤
      Module.finrank k (PairMultiplier k (L ⧸ K) (N.map K.mkQ)) +
        Module.finrank k (SecondHomology k K) +
        Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ K).toSubmodule) * Module.finrank k K := by
  have h1 := finrank_secondHomology_eq_add_of_isCompl N S hNS
  have h2 := finrank_secondHomology_eq_add_of_isCompl (N.map K.mkQ) (S.map K.mkQ)
    (isCompl_map_mkQ_of_isCompl N S hNS hKN)
  have h3 : Module.finrank k (SecondHomology k ((L ⧸ K) ⧸ N.map K.mkQ)) =
      Module.finrank k (SecondHomology k (L ⧸ N)) :=
    (secondHomologyCongr (quotMapQuotEquivOfLe hKN)).finrank_eq
  have h4 := finrank_secondHomology_add_inf_le_quot_sharp K hKZ
  rw [derivedSeries_one_inf_eq_inf_bracket_of_le N S hNS hKN] at h4
  omega

/-- **Complemented pair central epicenter equality**: if an ideal `N` admits a Lie subalgebra
complement `S` in `L` and `K ≤ N ∩ epicenter k L`, then
`dim M(L, N) + dim (K ∩ [L, N]) = dim M(L ⧸ K, N ⧸ K)`. -/
theorem finrank_pairMultiplier_add_inf_eq_of_isCompl_of_le_epicenter (N : LieIdeal k L)
    (S : LieSubalgebra k L) (hNS : IsCompl N.toSubmodule S.toSubmodule) (K : LieIdeal k L)
    (hKN : K ≤ N) (hKepi : K ≤ epicenter k L) :
    Module.finrank k (PairMultiplier k L N) +
        Module.finrank k ↥(K ⊓ ⁅(⊤ : LieIdeal k L), N⁆) =
      Module.finrank k (PairMultiplier k (L ⧸ K) (N.map K.mkQ)) := by
  have h1 := finrank_secondHomology_eq_add_of_isCompl N S hNS
  have h2 := finrank_secondHomology_eq_add_of_isCompl (N.map K.mkQ) (S.map K.mkQ)
    (isCompl_map_mkQ_of_isCompl N S hNS hKN)
  have h3 : Module.finrank k (SecondHomology k ((L ⧸ K) ⧸ N.map K.mkQ)) =
      Module.finrank k (SecondHomology k (L ⧸ N)) :=
    (secondHomologyCongr (quotMapQuotEquivOfLe hKN)).finrank_eq
  have h4 := finrank_secondHomology_add_inf_eq_quot_of_le_epicenter k L K
    (hKepi.trans (epicenter_le_center k L)) hKepi
  rw [derivedSeries_one_inf_eq_inf_bracket_of_le N S hNS hKN] at h4
  omega

end SharpCentralKernelBounds

section HeisenbergSharpness

/-- For the `3`-dimensional Heisenberg Lie algebra `TauCeti.heisenberg k`, the center is not
contained in the epicenter (`Z(H) ≰ Z*(H)`). -/
theorem not_center_le_epicenter_heisenberg (k : Type uR) [Field k] :
    ¬ center k (TauCeti.heisenberg k) ≤ epicenter k (TauCeti.heisenberg k) := by
  let L := TauCeti.heisenberg k
  let Z := center k L
  have hdim_q : Module.finrank k (SecondHomology k (L ⧸ Z)) = 1 := by
    have hq_ab : IsLieAbelian (L ⧸ Z) := by
      have hbot : derivedSeries k (L ⧸ Z) 1 = ⊥ := by
        have htop : (⊤ : LieIdeal k L).map Z.mkQ = ⊤ :=
          eq_top_iff.mpr fun y _ ↦
            let ⟨a, ha⟩ := Z.surjective_mkQ y; ha ▸ LieIdeal.mem_map trivial
        rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
          ← htop, ← LieIdeal.map_bracket_eq Z.mkQ Z.surjective_mkQ, eq_bot_iff]
        intro q hq
        rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective Z.surjective_mkQ,
          Submodule.mem_map] at hq
        obtain ⟨a, ha, rfl⟩ := hq
        rw [LieSubmodule.mem_bot]
        change Z.mkQ a = 0
        rw [LieIdeal.mkQ_eq_zero, LieModule.mem_maxTrivSubmodule]
        intro b
        have ha' : a ∈ (derivedSeries k L 1).toLieSubalgebra.toSubmodule := by
          rw [LieIdeal.toLieSubalgebra_toSubmodule, derivedSeries_def,
            derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
          exact ha
        clear ha
        rw [coe_derivedSeries_one_eq] at ha'
        induction ha' using Submodule.span_induction with
        | mem _ hm =>
          rcases hm with ⟨u, v, rfl⟩
          exact (TauCeti.lie_lie_heisenberg_eq_zero' b u v).trans (by simp)
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
        | smul r _ _ h1 => rw [lie_smul, h1, smul_zero]
      rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
        lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv] at hbot
      exact hbot
    rw [(finrank_secondHomology_eq_iff_isLieAbelian k (L ⧸ Z)).mpr hq_ab]
    have hq := Submodule.finrank_quotient_add_finrank Z.toSubmodule
    have hZ_dim : Module.finrank k Z.toSubmodule = 1 := by
      change Module.finrank k (center k (TauCeti.heisenberg k)).toSubmodule = 1
      rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
        finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]
    change Module.finrank k (L ⧸ Z.toSubmodule) * (Module.finrank k (L ⧸ Z.toSubmodule) - 1) / 2 =
      1
    rw [hZ_dim, TauCeti.finrank_heisenberg] at hq
    have hq2 : Module.finrank k (L ⧸ Z.toSubmodule) = 2 := by omega
    rw [hq2]
  intro hepi
  have heq := finrank_secondHomology_add_inf_eq_quot_of_le_epicenter k L Z le_rfl hepi
  rw [finrank_secondHomology_heisenberg, hdim_q] at heq
  omega

/-- Over any field `k`, the central quotient inequality for `L = TauCeti.heisenberg k` and
`Z = center k L` is tight (`2 + 1 = 1 + 0 + 2 * 1`). -/
theorem finrank_secondHomology_heisenberg_sharp (k : Type uR) [Field k] :
    Module.finrank k (SecondHomology k (TauCeti.heisenberg k)) +
        Module.finrank k ↥(derivedSeries k (TauCeti.heisenberg k) 1 ⊓
          center k (TauCeti.heisenberg k)) = 3 := by
  have hder : derivedSeries k (TauCeti.heisenberg k) 1 = center k (TauCeti.heisenberg k) := by
    apply LieSubmodule.toSubmodule_injective
    rw [TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
      TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
  rw [hder, inf_idem, finrank_secondHomology_heisenberg]
  have hZ_dim : Module.finrank k ↥(center k (TauCeti.heisenberg k)) = 1 := by
    change Module.finrank k (center k (TauCeti.heisenberg k)).toSubmodule = 1
    rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]
  rw [hZ_dim]

end HeisenbergSharpness

end LieAlgebra
