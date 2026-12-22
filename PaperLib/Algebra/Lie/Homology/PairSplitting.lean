module

public import PaperLib.Algebra.Lie.Homology.PairComplex

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Pair Schur Multiplier: Central Surjection, Complement Splitting, and Witnesses

This module develops structural decompositions and concrete witnesses for the pair Schur multiplier
`LieAlgebra.PairMultiplier R L N` defined in `PaperLib.Algebra.Lie.Homology.PairComplex`:
it establishes the exterior-quotient identification `PairMultiplier R L C ≃ₗ[R] pairExterior R L C`
for any central ideal `C ≤ center R L`, constructs the `1`-dimensional central tensor surjection
`C ⊗[k] (L ⧸ ([L, L] ⊔ C)) →ₗ[k] PairMultiplier k L C` together with the canonical equivalence
`PairMultiplier k L C ≃ₗ[k] L ⧸ (derivedSeries k L 1 ⊔ C)` over a field `k`, proves the
complement splitting `SecondHomology R L ≃ₗ[R] PairMultiplier R L N × SecondHomology R (L ⧸ N)`
and dimension additivity, and verifies concrete witnesses on `Fin 2 → k` and `TauCeti.heisenberg`.

## Main declarations

* `LieAlgebra.pairMultiplierEquivPairExteriorOfLeCenter`: canonical equivalence
  `PairMultiplier R L C ≃ₗ[R] pairExterior R L C` for any central ideal `C ≤ center R L`.
* `LieAlgebra.centerTensorToPairMultiplier`, `LieAlgebra.centerTensorToPairMultiplier_tmul`,
  `LieAlgebra.centerTensorToPairMultiplier_surjective`,
  `LieAlgebra.pairMultiplierEquivQuotOfFinrankCenterOne`,
  `LieAlgebra.finrank_pairMultiplier_eq_quot_sup_of_center`,
  `LieAlgebra.finrank_pairMultiplier_le_quot_sup_of_center`,
  `LieAlgebra.finrank_pairMultiplier_le_quot_of_center`: central tensor surjection, exact
  quotient isomorphism `PairMultiplier k L C ≃ₗ[k] L ⧸ (derivedSeries k L 1 ⊔ C)`, and
  dimension bounds for `1`-dimensional central ideals over a field.
* `LieAlgebra.pairSection`, `LieAlgebra.mkQ_comp_pairSection`, `LieAlgebra.mkQ_pairSection`,
  `LieAlgebra.pairSection_mkQ`, `LieAlgebra.pairShortComplexSplitting`,
  `LieAlgebra.pairShortComplexDegreewiseSplitting`,
  `LieAlgebra.pairShortComplexDegreewiseSplitting_s`,
  `LieAlgebra.pairHomologyShortComplexSplitting`, `LieAlgebra.pairHomologySplitEquivOfIsCompl`,
  `LieAlgebra.secondHomologySplitEquivOfIsCompl`,
  `LieAlgebra.finrank_secondHomology_eq_add_of_isCompl`: Lie section, chain-complex and homology
  splittings, and dimension additivity for complemented pairs `(L, N)`.
* `LieAlgebra.finTwoAxisIdeal`, `LieAlgebra.finTwoAxisIdeal_toSubmodule`,
  `LieAlgebra.finrank_finTwoAxisIdeal`, `LieAlgebra.finrank_pairMultiplier_finTwoAxisIdeal`,
  `LieAlgebra.finrank_pairHomology_one_finTwoAxisIdeal`,
  `LieAlgebra.finrank_quot_bracket_finTwoAxisIdeal`, `LieAlgebra.lie_top_center_heisenberg_eq_bot`,
  `LieAlgebra.finrank_pairMultiplier_heisenberg`: concrete dimension and commutator witnesses on
  `Fin 2 → k` and `TauCeti.heisenberg`.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL

open CategoryTheory TensorProduct

namespace LieAlgebra

section CentralSurjection

section CommRingCentral

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (C : LieIdeal R L)

/-- For any central Lie ideal `C ≤ center R L`, `PairMultiplier R L C` is canonically equivalent
to `pairExterior R L C`. -/
noncomputable def pairMultiplierEquivPairExteriorOfLeCenter (hC : C ≤ center R L) :
    PairMultiplier R L C ≃ₗ[R] pairExterior R L C := by
  have hbr : ⁅(⊤ : LieIdeal R L), C⁆ = ⊥ := by
    rw [LieSubmodule.lie_eq_bot_iff]
    intro x _ c hc
    have hc' : c ∈ center R L := hC hc
    rw [LieModule.mem_maxTrivSubmodule] at hc'
    exact hc' x
  have hsub : Subsingleton ↥⁅(⊤ : LieIdeal R L), C⁆ := by
    change Subsingleton ↥(⁅(⊤ : LieIdeal R L), C⁆.toSubmodule)
    rw [hbr, LieSubmodule.bot_toSubmodule]
    infer_instance
  have hker : LinearMap.ker (pairExteriorToBracket R L C) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ LinearMap.mem_ker.mpr (Subsingleton.elim _ 0)
  exact (pairExteriorKerEquivPairMultiplier R L C).symm.trans
    (LinearEquiv.ofTop (LinearMap.ker (pairExteriorToBracket R L C)) hker)

end CommRingCentral

section FieldCentralOne

private lemma perm_three_sign_120 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).sign = 1 := by
  decide

private lemma swap_three_ne_12 : (1 : Fin 3) ≠ 2 := by decide

private lemma swap_two_ne_01 : (0 : Fin 2) ≠ 1 := by decide

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]
  (C : LieIdeal k L)

private lemma exists_basis_of_finrank_eq_one (hdim : Module.finrank k C = 1) :
    ∃ c₀ : C, c₀ ≠ 0 ∧ ∀ w : C, ∃ a : k, a • c₀ = w :=
  finrank_eq_one_iff'.mp hdim

private lemma exists_dual_eq_one {x : L} (hx : x ≠ 0) :
    ∃ f : Module.Dual k L, f x = 1 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hx
  exact ⟨(φ x)⁻¹ • φ, by simp [inv_mul_cancel₀ hφ]⟩

private lemma exteriorPower_three_sub_map_proj_mem (c₀ : L) (f : Module.Dual k L)
    (u : ⋀[k]^3 L) :
    let p : L →ₗ[k] L := LinearMap.id - (LinearMap.toSpanSingleton k L c₀).comp f
    u - exteriorPower.map 3 p u ∈
      Submodule.span k {t | ∃ a b : L, t = exteriorPower.ιMulti k 3 ![a, b, c₀]} := by
  intro p
  set T : Submodule k (⋀[k]^3 L) :=
    Submodule.span k {t | ∃ a b : L, t = exteriorPower.ιMulti k 3 ![a, b, c₀]}
  have hmem_at : ∀ (w : Fin 3 → L) (i : Fin 3),
      exteriorPower.ιMulti k 3 (Function.update w i c₀) ∈ T := by
    intro w i
    fin_cases i
    · have hp : Function.update w 0 c₀ =
          ![w 1, w 2, c₀] ∘
            (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) := by
        ext j; fin_cases j <;> rfl
      change exteriorPower.ιMulti k 3 (Function.update w 0 c₀) ∈ T
      rw [hp, AlternatingMap.map_perm, perm_three_sign_120, one_smul]
      exact Submodule.subset_span ⟨w 1, w 2, rfl⟩
    · have hp : Function.update w 1 c₀ = ![w 0, w 2, c₀] ∘ Equiv.swap 1 2 := by
        ext j; fin_cases j <;> rfl
      change exteriorPower.ιMulti k 3 (Function.update w 1 c₀) ∈ T
      rw [hp, AlternatingMap.map_swap _ _ swap_three_ne_12]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨w 0, w 2, rfl⟩)
    · have hp : Function.update w 2 c₀ = ![w 0, w 1, c₀] := by
        ext j; fin_cases j <;> rfl
      change exteriorPower.ιMulti k 3 (Function.update w 2 c₀) ∈ T
      rw [hp]
      exact Submodule.subset_span ⟨w 0, w 1, rfl⟩
  have hstep : ∀ (w : Fin 3 → L) (i : Fin 3),
      exteriorPower.ιMulti k 3 w -
        exteriorPower.ιMulti k 3 (Function.update w i (p (w i))) ∈ T := by
    intro w i
    have hsplit : exteriorPower.ιMulti k 3 w =
        exteriorPower.ιMulti k 3 (Function.update w i (p (w i) + f (w i) • c₀)) := by
      congr 1; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [p]
    rw [hsplit, AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (hmem_at w i)
  have hmem : ∀ v : Fin 3 → L,
      exteriorPower.ιMulti k 3 v - exteriorPower.ιMulti k 3 (p ∘ v) ∈ T := by
    intro v
    set v₁ := Function.update v 0 (p (v 0))
    set v₂ := Function.update v₁ 1 (p (v₁ 1))
    set v₃ := Function.update v₂ 2 (p (v₂ 2))
    have hv₃ : v₃ = p ∘ v := by
      ext j; fin_cases j <;> simp [v₃, v₂, v₁]
    have h01 := hstep v 0
    have h12 := hstep v₁ 1
    have h23 : exteriorPower.ιMulti k 3 v₂ - exteriorPower.ιMulti k 3 (p ∘ v) ∈ T := by
      rw [← hv₃]; exact hstep v₂ 2
    have hsum : exteriorPower.ιMulti k 3 v - exteriorPower.ιMulti k 3 (p ∘ v) =
        (exteriorPower.ιMulti k 3 v - exteriorPower.ιMulti k 3 v₁) +
        (exteriorPower.ιMulti k 3 v₁ - exteriorPower.ιMulti k 3 v₂) +
        (exteriorPower.ιMulti k 3 v₂ - exteriorPower.ιMulti k 3 (p ∘ v)) := by abel
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.add_mem _ h01 h12) h23
  have hle : Submodule.map (LinearMap.id - exteriorPower.map 3 p) ⊤ ≤ T := by
    rw [← exteriorPower.ιMulti_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.sub_apply, LinearMap.id_apply, exteriorPower.map_apply_ιMulti]
    exact hmem v
  exact hle (Submodule.mem_map_of_mem Submodule.mem_top)

private noncomputable def centerPairExt (c : C) : L →ₗ[k] pairExterior k L C where
  toFun x := Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c.val, x], by
    rw [pairChainSubmodule_two_eq_span]; exact Submodule.subset_span ⟨c, x, rfl⟩⟩
  map_add' x₁ x₂ := by
    rw [← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (exteriorPower.ιMulti_two_add_right c.val x₁ x₂))
  map_smul' r x := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (exteriorPower.ιMulti_two_smul_right c.val x r))

private lemma centerPairExt_add (c₁ c₂ : C) (x : L) :
    centerPairExt k L C (c₁ + c₂) x = centerPairExt k L C c₁ x + centerPairExt k L C c₂ x := by
  dsimp only [centerPairExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Submodule.Quotient.mk_add]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  have h : ![(c₁ + c₂).val, x] = Function.update ![c₁.val, x] 0 (c₁.val + c₂.val) := by
    ext i; fin_cases i <;> simp
  have h1 : Function.update ![c₁.val, x] 0 c₁.val = ![c₁.val, x] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![c₁.val, x] 0 c₂.val = ![c₂.val, x] := by ext i; fin_cases i <;> rfl
  change exteriorPower.ιMulti k 2 ![(c₁ + c₂).val, x] =
    exteriorPower.ιMulti k 2 ![c₁.val, x] + exteriorPower.ιMulti k 2 ![c₂.val, x]
  rw [h, AlternatingMap.map_update_add, h1, h2]

private lemma centerPairExt_smul (r : k) (c : C) (x : L) :
    centerPairExt k L C (r • c) x = r • centerPairExt k L C c x := by
  dsimp only [centerPairExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (exteriorPower.ιMulti_two_smul_left c.val x r))

private noncomputable def centerToPairExteriorBilin (hC : C ≤ center k L)
    (hdim : Module.finrank k C = 1) :
    C →ₗ[k] (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) →ₗ[k] pairExterior k L C := by
  let c₀ : C := (exists_basis_of_finrank_eq_one k L C hdim).choose
  have hc₀_span : ∀ w : C, ∃ a : k, a • c₀ = w :=
    (exists_basis_of_finrank_eq_one k L C hdim).choose_spec.2
  let I : Submodule k L := (derivedSeries k L 1 ⊔ C).toSubmodule
  have hker : ∀ c : C, I ≤ LinearMap.ker (centerPairExt k L C c) := by
    intro c
    change (derivedSeries k L 1).toSubmodule ⊔ C.toSubmodule ≤
      LinearMap.ker (centerPairExt k L C c)
    refine sup_le ?_ ?_
    · rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only [centerPairExt, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.Quotient.mk_eq_zero]
      have hz : -exteriorPower.ιMulti k 3 ![a, b, c.val] ∈ pairChainSubmodule k L C 3 := by
        refine Submodule.neg_mem _ ?_
        rw [mem_pairChainSubmodule_iff, exteriorPower.map_apply_ιMulti]
        have hmk : C.mkQ.toLinearMap ∘ ![a, b, c.val] = ![C.mkQ a, C.mkQ b, 0] := by
          ext i; fin_cases i <;> simp [C.mkQ_eq_zero.mpr c.property]
        rw [hmk]
        exact (exteriorPower.ιMulti k 3).map_coord_zero 2 rfl
      refine ⟨⟨-exteriorPower.ιMulti k 3 ![a, b, c.val], hz⟩, Subtype.ext ?_⟩
      have hjac : ceChainDiff k L 2 (exteriorPower.ιMulti k 3 ![a, b, c.val]) =
          jacobiRelator k a b c.val := ceChainDiff_two_ιMulti ![a, b, c.val]
      rw [coe_pairChainDiff, map_neg, hjac, jacobiRelator_def]
      have hc' : c.val ∈ center k L := hC c.property
      rw [LieModule.mem_maxTrivSubmodule] at hc'
      have hbc : ⁅b, c.val⁆ = 0 := hc' b
      have hca : ⁅c.val, a⁆ = 0 := by rw [← lie_skew, hc' a, neg_zero]
      have hz1 : exteriorPower.ιMulti k 2 ![0, a] = 0 :=
        (exteriorPower.ιMulti k 2).map_coord_zero 0 rfl
      have hz2 : exteriorPower.ιMulti k 2 ![0, b] = 0 :=
        (exteriorPower.ιMulti k 2).map_coord_zero 0 rfl
      rw [hbc, hca, hz1, hz2, add_zero, add_zero]
      have hswap : exteriorPower.ιMulti k 2 ![⁅a, b⁆, c.val] =
          -exteriorPower.ιMulti k 2 ![c.val, ⁅a, b⁆] := by
        have hp : ![⁅a, b⁆, c.val] = ![c.val, ⁅a, b⁆] ∘ Equiv.swap 0 1 := by
          ext i; fin_cases i <;> rfl
        rw [hp, AlternatingMap.map_swap _ _ swap_two_ne_01]
      rw [hswap, neg_neg]
    · intro x hx
      rw [LinearMap.mem_ker]
      dsimp only [centerPairExt, LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨a, ha⟩ := hc₀_span c
      obtain ⟨b, hb⟩ := hc₀_span ⟨x, hx⟩
      have hc1 : c.val = a • c₀.val := by rw [← ha]; rfl
      have hx1 : x = b • c₀.val := congrArg Subtype.val hb.symm
      have hzero : exteriorPower.ιMulti k 2 ![c.val, x] = 0 := by
        rw [hc1, hx1, exteriorPower.ιMulti_two_smul_left, exteriorPower.ιMulti_two_smul_right,
          (exteriorPower.ιMulti k 2).map_eq_zero_of_eq _
            (i := 0) (j := 1) rfl swap_two_ne_01,
          smul_zero, smul_zero]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hzero)
  exact
    { toFun := fun c ↦ I.liftQ (centerPairExt k L C c) (hker c)
      map_add' := fun c₁ c₂ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
        centerPairExt_add k L C c₁ c₂ x
      map_smul' := fun r c ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
        centerPairExt_smul k L C r c x }

@[simp]
private theorem centerToPairExteriorBilin_apply_mk (hC : C ≤ center k L)
    (hdim : Module.finrank k C = 1) (c : C) (x : L) :
    centerToPairExteriorBilin k L C hC hdim c (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c.val, x], by
        rw [pairChainSubmodule_two_eq_span]; exact Submodule.subset_span ⟨c, x, rfl⟩⟩ :=
  rfl

/-- Direct surjection `C ⊗[k] (L ⧸ (derivedSeries k L 1 ⊔ C)) →ₗ[k] PairMultiplier k L C`
for any `1`-dimensional central ideal `C ≤ center k L`. -/
noncomputable def centerTensorToPairMultiplier (hC : C ≤ center k L)
    (hdim : Module.finrank k C = 1) :
    C ⊗[k] (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) →ₗ[k] PairMultiplier k L C :=
  (pairMultiplierEquivPairExteriorOfLeCenter k L C hC).symm.toLinearMap.comp
    (TensorProduct.lift (centerToPairExteriorBilin k L C hC hdim))

/-- Evaluation of `centerTensorToPairMultiplier` on a pure tensor `c ⊗ₜ [x]` after
identifying `PairMultiplier k L C` with `pairExterior k L C`. -/
@[simp]
theorem centerTensorToPairMultiplier_tmul (hC : C ≤ center k L) (hdim : Module.finrank k C = 1)
    (c : C) (x : L) :
    pairMultiplierEquivPairExteriorOfLeCenter k L C hC
        (centerTensorToPairMultiplier k L C hC hdim (c ⊗ₜ[k] Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c.val, x], by
        rw [pairChainSubmodule_two_eq_span]; exact Submodule.subset_span ⟨c, x, rfl⟩⟩ := by
  change (pairMultiplierEquivPairExteriorOfLeCenter k L C hC)
    ((pairMultiplierEquivPairExteriorOfLeCenter k L C hC).symm
      (TensorProduct.lift (centerToPairExteriorBilin k L C hC hdim)
        (c ⊗ₜ[k] Submodule.Quotient.mk x))) = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul,
    centerToPairExteriorBilin_apply_mk]

/-- The canonical tensor map `centerTensorToPairMultiplier` is surjective. -/
theorem centerTensorToPairMultiplier_surjective (hC : C ≤ center k L)
    (hdim : Module.finrank k C = 1) :
    Function.Surjective (centerTensorToPairMultiplier k L C hC hdim) := by
  have heq :
      LinearMap.range (TensorProduct.lift (centerToPairExteriorBilin k L C hC hdim)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [pairChainSubmodule_two_eq_span] at hw
    have hgen : ∀ u ∈ ({w | ∃ (c : C) (x : L), w = exteriorPower.ιMulti k 2 ![c.val, x]} :
        Set (⋀[k]^2 L)),
        u ∈ Submodule.map (pairChainSubmodule k L C 2).subtype
          (Submodule.comap (LinearMap.range (pairChainDiff k L C 2)).mkQ
            (LinearMap.range
              (TensorProduct.lift (centerToPairExteriorBilin k L C hC hdim)))) := by
      rintro _ ⟨c, x, rfl⟩
      have hmem : exteriorPower.ιMulti k 2 ![c.val, x] ∈ pairChainSubmodule k L C 2 := by
        rw [pairChainSubmodule_two_eq_span]
        exact Submodule.subset_span ⟨c, x, rfl⟩
      refine ⟨⟨exteriorPower.ιMulti k 2 ![c.val, x], hmem⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mkQ_apply]
      exact ⟨c ⊗ₜ[k] Submodule.Quotient.mk x, by
        rw [TensorProduct.lift.tmul, centerToPairExteriorBilin_apply_mk]⟩
    obtain ⟨w', hw', hw_eq⟩ := (Submodule.span_le.mpr hgen) hw
    have hw_sub : w' = ⟨w, pairChainSubmodule_two_eq_span k L C ▸ hw⟩ := Subtype.ext hw_eq
    rw [hw_sub] at hw'
    exact hw'
  intro z
  obtain ⟨t, ht⟩ := (LinearMap.range_eq_top.mp heq)
    (pairMultiplierEquivPairExteriorOfLeCenter k L C hC z)
  refine ⟨t, (pairMultiplierEquivPairExteriorOfLeCenter k L C hC).injective ?_⟩
  change pairMultiplierEquivPairExteriorOfLeCenter k L C hC
    ((pairMultiplierEquivPairExteriorOfLeCenter k L C hC).symm
      (TensorProduct.lift (centerToPairExteriorBilin k L C hC hdim) t)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact ht

/-- For a `1`-dimensional central ideal `C ≤ center k L` over a field `k`, `PairMultiplier k L C`
is canonically `k`-linearly isomorphic to `L ⧸ (derivedSeries k L 1 ⊔ C)`. -/
noncomputable def pairMultiplierEquivQuotOfFinrankCenterOne (hC : C ≤ center k L)
    (hdim : Module.finrank k C = 1) :
    PairMultiplier k L C ≃ₗ[k] L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule := by
  let c₀ : C := (exists_basis_of_finrank_eq_one k L C hdim).choose
  have hc₀_ne : (c₀ : L) ≠ 0 := by
    intro h0
    exact (exists_basis_of_finrank_eq_one k L C hdim).choose_spec.1 (Subtype.ext h0)
  have hc₀_span : ∀ w : C, ∃ a : k, a • c₀ = w :=
    (exists_basis_of_finrank_eq_one k L C hdim).choose_spec.2
  let f : Module.Dual k L := (exists_dual_eq_one k L hc₀_ne).choose
  have hf : f c₀.val = 1 := (exists_dual_eq_one k L hc₀_ne).choose_spec
  let I : Submodule k L := (derivedSeries k L 1 ⊔ C).toSubmodule
  let qmk : L →ₗ[k] L ⧸ I := I.mkQ
  let ω : L [⋀^Fin 2]→ₗ[k] (L ⧸ I) :=
    { toFun := fun v ↦ f (v 0) • qmk (v 1) - f (v 1) • qmk (v 0)
      map_update_add' := fun v i a b ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, map_add, add_smul, ne_eq,
            one_ne_zero, not_false_eq_true, Function.update_of_ne, smul_add]
          abel
        · simp only [Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
            Function.update_of_ne, Function.update_self, map_add, smul_add, add_smul]
          abel
      map_update_smul' := fun v i r a ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, map_smul, smul_eq_mul,
            mul_smul, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, smul_sub,
            RingHom.id_apply]
          rw [smul_comm (f (v 1)) r]
        · simp [mul_smul, smul_sub, smul_comm r]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · dsimp at hv; rw [hv, sub_self]
        · dsimp at hv; rw [hv, sub_self]
        · exact absurd rfl hij }
  let Ω : ⋀[k]^2 L →ₗ[k] (L ⧸ I) := exteriorPower.alternatingMapLinearEquiv ω
  have hΩ_ιMulti : ∀ x y : L, Ω (exteriorPower.ιMulti k 2 ![x, y]) =
      f x • qmk y - f y • qmk x := fun x y ↦ by
    simp [Ω, ω]
  let p : L →ₗ[k] L := LinearMap.id - (LinearMap.toSpanSingleton k L c₀.val).comp f
  have hp_ker : ∀ c : C, p c.val = 0 := by
    intro c
    obtain ⟨a, ha⟩ := hc₀_span c
    have hc1 : c.val = a • c₀.val := by rw [← ha]; rfl
    simp [p, hc1, hf]
  have hp_map : ∀ w ∈ pairChainSubmodule k L C 3, exteriorPower.map 3 p w = 0 := by
    intro w hw
    let pBar : (L ⧸ C) →ₗ[k] L := C.toSubmodule.liftQ p fun x hx ↦ LinearMap.mem_ker.mpr
      (hp_ker ⟨x, hx⟩)
    have hpcomp : exteriorPower.map 3 p =
        (exteriorPower.map 3 pBar).comp (exteriorPower.map 3 C.mkQ.toLinearMap) := by
      rw [← exteriorPower.map_comp]
      congr 1
    rw [mem_pairChainSubmodule_iff] at hw
    rw [hpcomp, LinearMap.comp_apply, hw, map_zero]
  have hΩ_range : LinearMap.range (pairChainDiff k L C 2) ≤
      LinearMap.ker (Ω.comp (pairChainSubmodule k L C 2).subtype) := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, coe_pairChainDiff]
    have hz_span : z.val ∈ Submodule.span k
        {t | ∃ a b : L, t = exteriorPower.ιMulti k 3 ![a, b, c₀.val]} := by
      have hsub := exteriorPower_three_sub_map_proj_mem k L c₀.val f z.val
      dsimp at hsub
      change z.val - exteriorPower.map 3 p z.val ∈ _ at hsub
      rw [hp_map z.val z.property, sub_zero] at hsub
      exact hsub
    have hgen : ∀ t ∈ ({t | ∃ a b : L, t = exteriorPower.ιMulti k 3 ![a, b, c₀.val]} :
        Set (⋀[k]^3 L)), t ∈ LinearMap.ker (Ω.comp (ceChainDiff k L 2)) := by
      rintro _ ⟨a, b, rfl⟩
      change Ω (ceChainDiff k L 2 (exteriorPower.ιMulti k 3 ![a, b, c₀.val])) = 0
      have hjac : ceChainDiff k L 2 (exteriorPower.ιMulti k 3 ![a, b, c₀.val]) =
          jacobiRelator k a b c₀.val := ceChainDiff_two_ιMulti ![a, b, c₀.val]
      rw [hjac, jacobiRelator_def]
      have hc' : c₀.val ∈ center k L := hC c₀.property
      rw [LieModule.mem_maxTrivSubmodule] at hc'
      have hbc : ⁅b, c₀.val⁆ = 0 := hc' b
      have hca : ⁅c₀.val, a⁆ = 0 := by rw [← lie_skew, hc' a, neg_zero]
      have hz1 : exteriorPower.ιMulti k 2 ![0, a] = 0 :=
        (exteriorPower.ιMulti k 2).map_coord_zero 0 rfl
      have hz2 : exteriorPower.ιMulti k 2 ![0, b] = 0 :=
        (exteriorPower.ιMulti k 2).map_coord_zero 0 rfl
      rw [hbc, hca, hz1, hz2, add_zero, add_zero, hΩ_ιMulti]
      have hq1 : qmk c₀.val = 0 :=
        (Submodule.Quotient.mk_eq_zero I).mpr (Submodule.mem_sup_right c₀.property)
      have hq2 : qmk ⁅a, b⁆ = 0 := by
        refine (Submodule.Quotient.mk_eq_zero I).mpr (Submodule.mem_sup_left ?_)
        rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq]
        exact Submodule.subset_span ⟨a, b, rfl⟩
      rw [hq1, hq2, smul_zero, smul_zero, sub_zero]
    exact LinearMap.mem_ker.mp ((Submodule.span_le.mpr hgen) hz_span)
  let fwd : pairExterior k L C →ₗ[k] (L ⧸ I) :=
    (LinearMap.range (pairChainDiff k L C 2)).liftQ
      (Ω.comp (pairChainSubmodule k L C 2).subtype) hΩ_range
  let bwd : (L ⧸ I) →ₗ[k] pairExterior k L C := centerToPairExteriorBilin k L C hC hdim c₀
  have hleft : ∀ q : pairExterior k L C, bwd (fwd q) = q := by
    intro q
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [pairChainSubmodule_two_eq_span] at hw
    have hgen : ∀ u ∈ ({w | ∃ (c : C) (x : L), w = exteriorPower.ιMulti k 2 ![c.val, x]} :
        Set (⋀[k]^2 L)),
        u ∈ Submodule.map (pairChainSubmodule k L C 2).subtype
          (LinearMap.eqLocus (bwd.comp (fwd.comp
            (LinearMap.range (pairChainDiff k L C 2)).mkQ))
            (LinearMap.range (pairChainDiff k L C 2)).mkQ) := by
      rintro _ ⟨c, x, rfl⟩
      have hmem : exteriorPower.ιMulti k 2 ![c.val, x] ∈ pairChainSubmodule k L C 2 := by
        rw [pairChainSubmodule_two_eq_span]
        exact Submodule.subset_span ⟨c, x, rfl⟩
      refine ⟨⟨exteriorPower.ιMulti k 2 ![c.val, x], hmem⟩, ?_, rfl⟩
      change bwd (fwd (Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c.val, x], hmem⟩)) =
        Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c.val, x], hmem⟩
      obtain ⟨a, ha⟩ := hc₀_span c
      have hc1 : c.val = a • c₀.val := by rw [← ha]; rfl
      have hqmk_c : qmk c.val = 0 :=
        (Submodule.Quotient.mk_eq_zero I).mpr (Submodule.mem_sup_right c.property)
      have hfwd : fwd (Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c.val, x], hmem⟩) =
          a • qmk x := by
        change Ω (exteriorPower.ιMulti k 2 ![c.val, x]) = a • qmk x
        rw [hΩ_ιMulti, hqmk_c, smul_zero, sub_zero, hc1, map_smul, smul_eq_mul, hf, mul_one]
      have hbw : bwd (qmk x) = Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c₀.val, x], by
          rw [pairChainSubmodule_two_eq_span]; exact Submodule.subset_span ⟨c₀, x, rfl⟩⟩ :=
        centerToPairExteriorBilin_apply_mk k L C hC hdim c₀ x
      rw [hfwd, map_smul, hbw, ← Submodule.Quotient.mk_smul]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      rw [Submodule.coe_smul]
      change a • exteriorPower.ιMulti k 2 ![c₀.val, x] = exteriorPower.ιMulti k 2 ![c.val, x]
      rw [hc1, exteriorPower.ιMulti_two_smul_left]
    obtain ⟨w', hw', hw_eq⟩ := (Submodule.span_le.mpr hgen) hw
    have hw_sub : w' = ⟨w, pairChainSubmodule_two_eq_span k L C ▸ hw⟩ := Subtype.ext hw_eq
    rw [hw_sub] at hw'
    exact hw'
  have hright : ∀ y : L ⧸ I, fwd (bwd y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hbw : bwd (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨exteriorPower.ιMulti k 2 ![c₀.val, x], by
          rw [pairChainSubmodule_two_eq_span]; exact Submodule.subset_span ⟨c₀, x, rfl⟩⟩ :=
      centerToPairExteriorBilin_apply_mk k L C hC hdim c₀ x
    rw [hbw]
    change Ω (exteriorPower.ιMulti k 2 ![c₀.val, x]) = qmk x
    have hqmk_c₀ : qmk c₀.val = 0 :=
      (Submodule.Quotient.mk_eq_zero I).mpr (Submodule.mem_sup_right c₀.property)
    rw [hΩ_ιMulti, hf, one_smul, hqmk_c₀, smul_zero, sub_zero]
  let eExt : pairExterior k L C ≃ₗ[k] (L ⧸ I) :=
    { fwd with
      invFun := bwd
      left_inv := hleft
      right_inv := hright }
  exact (pairMultiplierEquivPairExteriorOfLeCenter k L C hC).trans eExt

/-- Exact dimension identity for `PairMultiplier k L C` when `C ≤ center k L` is `1`-dimensional
over a field `k`. -/
theorem finrank_pairMultiplier_eq_quot_sup_of_center (hC : C ≤ center k L)
    (hdim : Module.finrank k C = 1) :
    Module.finrank k (PairMultiplier k L C) =
      Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) :=
  (pairMultiplierEquivQuotOfFinrankCenterOne k L C hC hdim).finrank_eq

/-- Upper bound `finrank k (PairMultiplier k L C) ≤ finrank k (L ⧸ (derivedSeries k L 1 ⊔ C))`
for any `1`-dimensional central ideal `C ≤ center k L` over a field `k`. -/
theorem finrank_pairMultiplier_le_quot_sup_of_center (hC : C ≤ center k L)
    (hdim : Module.finrank k C = 1) :
    Module.finrank k (PairMultiplier k L C) ≤
      Module.finrank k (L ⧸ (derivedSeries k L 1 ⊔ C).toSubmodule) :=
  (finrank_pairMultiplier_eq_quot_sup_of_center k L C hC hdim).le

/-- Upper bound `finrank k (PairMultiplier k L C) ≤ finrank k (L ⧸ C)` for a `1`-dimensional
central ideal `C ≤ center k L` when `L ⧸ C` is finite-dimensional over `k`. -/
theorem finrank_pairMultiplier_le_quot_of_center [FiniteDimensional k (L ⧸ C)]
    (hC : C ≤ center k L) (hdim : Module.finrank k C = 1) :
    Module.finrank k (PairMultiplier k L C) ≤ Module.finrank k (L ⧸ C) := by
  rw [finrank_pairMultiplier_eq_quot_sup_of_center k L C hC hdim]
  have hle : C.toSubmodule ≤ (derivedSeries k L 1 ⊔ C).toSubmodule := le_sup_right
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)

end FieldCentralOne

end CentralSurjection

section ComplementSplitting

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (N : LieIdeal R L) (S : LieSubalgebra R L) (hNS : IsCompl N.toSubmodule S.toSubmodule)

/-- The Lie algebra section `(L ⧸ N) →ₗ⁅R⁆ L` associated to a Lie subalgebra complement `S` of
`N`. -/
noncomputable def pairSection : (L ⧸ N) →ₗ⁅R⁆ L :=
  S.incl.comp (N.quotientEquivOfIsCompl S hNS).toLieHom

/-- `N.mkQ` composed with `pairSection` is the identity on `L ⧸ N`. -/
@[simp]
theorem mkQ_comp_pairSection : N.mkQ.comp (pairSection R L N S hNS) = LieHom.id := by
  refine N.lieHom_qext fun x ↦ ?_
  obtain ⟨n, hn, s, hs, rfl⟩ := Submodule.mem_sup.mp
    (hNS.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  have hq : N.mkQ (n + s) = LieSubmodule.Quotient.mk (⟨s, hs⟩ : S).val := by
    rw [map_add, N.mkQ_eq_zero.mpr hn, zero_add, LieIdeal.mkQ_apply]
  rw [LieHom.comp_apply, pairSection, LieHom.comp_apply, LieHom.id_apply, hq,
    LieEquiv.coe_toLieHom, LieIdeal.quotientEquivOfIsCompl_apply_mk_coe]
  rfl

/-- Evaluating `N.mkQ` on `pairSection R L N S hNS q` recovers `q`. -/
theorem mkQ_pairSection (q : L ⧸ N) : N.mkQ (pairSection R L N S hNS q) = q :=
  DFunLike.congr_fun (mkQ_comp_pairSection R L N S hNS) q

/-- Evaluating `pairSection` on the quotient class of `s : S` recovers `s.1`. -/
theorem pairSection_mkQ (s : S) : pairSection R L N S hNS (N.mkQ (s : L)) = s := by
  change S.incl ((N.quotientEquivOfIsCompl S hNS) (LieSubmodule.Quotient.mk (s : L))) = s
  rw [LieIdeal.quotientEquivOfIsCompl_apply_mk_coe]
  rfl

/-- Splitting of the short exact sequence `pairShortComplex R L N` in `ChainComplex (ModuleCat R) ℕ`
induced by a complementary Lie subalgebra `S`. -/
noncomputable def pairShortComplexSplitting : (pairShortComplex R L N).Splitting :=
  ShortComplex.Splitting.ofExactOfSection (pairShortComplex R L N)
    (pairShortComplex_shortExact R L N).exact
    (ceChainComplexMap (pairSection R L N S hNS))
    (by
      change ceChainComplexMap (pairSection R L N S hNS) ≫ ceChainComplexMap N.mkQ =
        𝟙 (ceChainComplex R (L ⧸ N))
      rw [← ceChainComplexMap_comp, mkQ_comp_pairSection, ceChainComplexMap_id])
    (pairShortComplex_shortExact R L N).mono_f

/-- Degreewise splitting of `(pairShortComplex R L N)` in every degree `n : ℕ`. -/
noncomputable def pairShortComplexDegreewiseSplitting (n : ℕ) :
    ((pairShortComplex R L N).map (HomologicalComplex.eval _ _ n)).Splitting :=
  (pairShortComplexSplitting R L N S hNS).map (HomologicalComplex.eval _ _ n)

/-- The section of `pairShortComplexDegreewiseSplitting` in degree `n` is
`exteriorPower.map n (pairSection R L N S hNS).toLinearMap`. -/
@[simp]
theorem pairShortComplexDegreewiseSplitting_s (n : ℕ) :
    (pairShortComplexDegreewiseSplitting R L N S hNS n).s =
      ModuleCat.ofHom (exteriorPower.map n (pairSection R L N S hNS).toLinearMap) := by
  dsimp [pairShortComplexDegreewiseSplitting, pairShortComplexSplitting]
  exact ceChainComplexMap_f (pairSection R L N S hNS) n

/-- Degreewise homology splitting of `(pairShortComplex R L N)` in every degree `n : ℕ`. -/
noncomputable def pairHomologyShortComplexSplitting (n : ℕ) :
    ((pairShortComplex R L N).map (HomologicalComplex.homologyFunctor _ _ n)).Splitting :=
  (pairShortComplexSplitting R L N S hNS).map (HomologicalComplex.homologyFunctor _ _ n)

/-- Canonical `R`-linear splitting of Chevalley--Eilenberg homology in degree `n`:
`homology R L n ≃ₗ[R] pairHomology R L N n × homology R (L ⧸ N) n`. -/
noncomputable def pairHomologySplitEquivOfIsCompl (n : ℕ) :
    homology R L n ≃ₗ[R] pairHomology R L N n × homology R (L ⧸ N) n :=
  let sp := pairHomologyShortComplexSplitting R L N S hNS n
  let rMap : homology R L n →ₗ[R] pairHomology R L N n := sp.r.hom
  let gMap : homology R L n →ₗ[R] homology R (L ⧸ N) n :=
    (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) n).hom
  let fMap : pairHomology R L N n →ₗ[R] homology R L n :=
    (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) n).hom
  let sMap : homology R (L ⧸ N) n →ₗ[R] homology R L n := sp.s.hom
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
          ((pairShortComplex R L N).map (HomologicalComplex.homologyFunctor _ _ n)).zero
        rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
        exact h
      have hsg : gMap (sMap c) = c := by
        have h := congrArg (fun φ ↦ φ.hom c) sp.s_g
        rw [ModuleCat.hom_comp, ModuleCat.hom_id] at h
        exact h
      exact Prod.ext
        (by change rMap (fMap a + sMap c) = a; rw [map_add, hfr, hsr, add_zero])
        (by change gMap (fMap a + sMap c) = c; rw [map_add, hfg, hsg, zero_add]) }

/-- **Complement splitting for second Lie algebra homology**: when `S : LieSubalgebra R L` is
complementary to the ideal `N`,
`SecondHomology R L ≃ₗ[R] PairMultiplier R L N × SecondHomology R (L ⧸ N)`. -/
noncomputable def secondHomologySplitEquivOfIsCompl :
    SecondHomology R L ≃ₗ[R] PairMultiplier R L N × SecondHomology R (L ⧸ N) :=
  ((homologyTwoEquivSecondHomology R L).symm.trans
    (pairHomologySplitEquivOfIsCompl R L N S hNS 2)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R _) (homologyTwoEquivSecondHomology R (L ⧸ N)))

end ComplementSplitting

section ComplementSplittingField

private instance instFinitePairMultiplier {k : Type uR} [Field k] {L : Type uL}
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (N : LieIdeal k L) :
    Module.Finite k (PairMultiplier k L N) :=
  let _ : Module.Finite k ((pairChainComplex k L N).X 2) :=
    inferInstanceAs (Module.Finite k (pairChainSubmodule k L N 2))
  let _ : Module.Finite k ((pairChainComplex k L N).cycles 2) :=
    Module.Finite.of_injective ((pairChainComplex k L N).iCycles 2).hom
      ((ModuleCat.mono_iff_injective ((pairChainComplex k L N).iCycles 2)).mp inferInstance)
  Module.Finite.of_surjective ((pairChainComplex k L N).homologyπ 2).hom
    ((ModuleCat.epi_iff_surjective ((pairChainComplex k L N).homologyπ 2)).mp inferInstance)

/-- **Dimension splitting for second Lie algebra homology** under a complementary Lie subalgebra
`S`: `dim H₂(L) = dim M(L, N) + dim H₂(L ⧸ N)`. -/
theorem finrank_secondHomology_eq_add_of_isCompl {k : Type uR} [Field k] {L : Type uL}
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (N : LieIdeal k L)
    (S : LieSubalgebra k L) (hNS : IsCompl N.toSubmodule S.toSubmodule) :
    Module.finrank k (SecondHomology k L) =
      Module.finrank k (PairMultiplier k L N) + Module.finrank k (SecondHomology k (L ⧸ N)) := by
  let _ : Module.Finite k (GarlandCover k (L ⧸ N)) :=
    Module.Finite.of_surjective (GarlandCover.mkQ k (L ⧸ N))
      (GarlandCover.mkQ_surjective k (L ⧸ N))
  rw [(secondHomologySplitEquivOfIsCompl k L N S hNS).finrank_eq, Module.finrank_prod]

end ComplementSplittingField

section ConcreteWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `1`-dimensional coordinate ideal `span {(1, 0)}` inside the abelian Lie algebra
`Fin 2 → R`. -/
def finTwoAxisIdeal (R : Type uR) [CommRing R] : LieIdeal R (Fin 2 → R) where
  __ := Submodule.span R {![(1 : R), 0]}
  lie_mem {x _} _ := by rw [trivial_lie_zero]; exact Submodule.zero_mem _

/-- Underlying submodule of `LieAlgebra.finTwoAxisIdeal`. -/
theorem finTwoAxisIdeal_toSubmodule (R : Type uR) [CommRing R] :
    (finTwoAxisIdeal R).toSubmodule = R ∙ ![(1 : R), 0] := by
  rfl

/-- Over any field `k`, `LieAlgebra.finTwoAxisIdeal k` has dimension `1`. -/
theorem finrank_finTwoAxisIdeal (k : Type uR) [Field k] :
    Module.finrank k (finTwoAxisIdeal k) = 1 := by
  have hne : (![(1 : k), 0] : Fin 2 → k) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  change Module.finrank k (finTwoAxisIdeal k).toSubmodule = 1
  rw [finTwoAxisIdeal_toSubmodule, finrank_span_singleton hne]

/-- Over any field `k`, the pair Schur multiplier of `(Fin 2 → k, span {(1, 0)})` has dimension
`1`. -/
theorem finrank_pairMultiplier_finTwoAxisIdeal (k : Type uR) [Field k] :
    Module.finrank k (PairMultiplier k (Fin 2 → k) (finTwoAxisIdeal k)) = 1 := by
  have : IsLieAbelian (Fin 2 → k) := Ring.instIsLieAbelian
  have hC : finTwoAxisIdeal k ≤ center k (Fin 2 → k) := by
    intro x _
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    exact trivial_lie_zero _ _ y x
  rw [finrank_pairMultiplier_eq_quot_sup_of_center k (Fin 2 → k) (finTwoAxisIdeal k) hC
    (finrank_finTwoAxisIdeal k)]
  have hder : derivedSeries k (Fin 2 → k) 1 = ⊥ := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_eq_bot_iff]
    intro x _ y _
    exact trivial_lie_zero _ _ x y
  rw [hder, bot_sup_eq]
  have hq := Submodule.finrank_quotient_add_finrank (finTwoAxisIdeal k).toSubmodule
  have hdim_I : Module.finrank k (finTwoAxisIdeal k).toSubmodule = 1 :=
    finrank_finTwoAxisIdeal k
  rw [hdim_I, Module.finrank_fin_fun] at hq
  omega

/-- Over any field `k`, `pairHomology k (Fin 2 → k) (finTwoAxisIdeal k) 1` has dimension `1`,
confirming `N ⧸ [L, N]` has dimension `1` rather than `L ⧸ [L, N]` which has dimension `2`. -/
theorem finrank_pairHomology_one_finTwoAxisIdeal (k : Type uR) [Field k] :
    Module.finrank k (pairHomology k (Fin 2 → k) (finTwoAxisIdeal k) 1) = 1 := by
  have : IsLieAbelian (Fin 2 → k) := Ring.instIsLieAbelian
  rw [(pairHomologyOneEquiv k (Fin 2 → k) (finTwoAxisIdeal k)).finrank_eq]
  have hbr : ⁅(⊤ : LieIdeal k (Fin 2 → k)), finTwoAxisIdeal k⁆ = ⊥ := by
    rw [LieSubmodule.lie_eq_bot_iff]
    intro x _ y _
    exact trivial_lie_zero _ _ x y
  have hcomap : ⁅(⊤ : LieIdeal k (Fin 2 → k)), finTwoAxisIdeal k⁆.toSubmodule.comap
      (finTwoAxisIdeal k).toSubmodule.subtype = ⊥ := by
    rw [hbr, LieSubmodule.bot_toSubmodule, Submodule.comap_bot, Submodule.ker_subtype]
  rw [hcomap, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq]
  exact finrank_finTwoAxisIdeal k

/-- Over any field `k`, `(Fin 2 → k) ⧸ [⊤, finTwoAxisIdeal k]` has dimension `2`, contrasting
with `finrank (pairHomology k (Fin 2 → k) (finTwoAxisIdeal k) 1) = 1`. -/
theorem finrank_quot_bracket_finTwoAxisIdeal (k : Type uR) [Field k] :
    Module.finrank k
      ((Fin 2 → k) ⧸ ⁅(⊤ : LieIdeal k (Fin 2 → k)), finTwoAxisIdeal k⁆.toSubmodule) = 2 := by
  have : IsLieAbelian (Fin 2 → k) := Ring.instIsLieAbelian
  have hbr : ⁅(⊤ : LieIdeal k (Fin 2 → k)), finTwoAxisIdeal k⁆ = ⊥ := by
    rw [LieSubmodule.lie_eq_bot_iff]
    intro x _ y _
    exact trivial_lie_zero _ _ x y
  rw [hbr, LieSubmodule.bot_toSubmodule, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq,
    Module.finrank_fin_fun]

/-- For the Heisenberg Lie algebra `TauCeti.heisenberg R` and its center `N = center R _`,
the commutator ideal `⁅⊤, N⁆` vanishes. -/
theorem lie_top_center_heisenberg_eq_bot (R : Type uR) [CommRing R] :
    ⁅(⊤ : LieIdeal R (TauCeti.heisenberg R)), center R (TauCeti.heisenberg R)⁆ = ⊥ := by
  rw [LieSubmodule.lie_eq_bot_iff]
  intro x _ z hz
  rw [LieModule.mem_maxTrivSubmodule] at hz
  exact hz x

/-- Over any field `k`, the pair Schur multiplier of `TauCeti.heisenberg k` relative to its
`1`-dimensional center has dimension `2`. -/
theorem finrank_pairMultiplier_heisenberg (k : Type uR) [Field k] :
    Module.finrank k
      (PairMultiplier k (TauCeti.heisenberg k) (center k (TauCeti.heisenberg k))) = 2 := by
  have hC_dim : Module.finrank k (center k (TauCeti.heisenberg k)) = 1 := by
    change Module.finrank k (center k (TauCeti.heisenberg k)).toSubmodule = 1
    rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]
  rw [finrank_pairMultiplier_eq_quot_sup_of_center k (TauCeti.heisenberg k)
    (center k (TauCeti.heisenberg k)) le_rfl hC_dim]
  have hder : derivedSeries k (TauCeti.heisenberg k) 1 = center k (TauCeti.heisenberg k) := by
    apply LieSubmodule.toSubmodule_injective
    rw [TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
      TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
  rw [hder, sup_idem]
  have hq := Submodule.finrank_quotient_add_finrank
    (center k (TauCeti.heisenberg k)).toSubmodule
  have hC_dim' : Module.finrank k (center k (TauCeti.heisenberg k)).toSubmodule = 1 := hC_dim
  rw [hC_dim', TauCeti.finrank_heisenberg] at hq
  omega

end ConcreteWitnesses

end LieAlgebra
