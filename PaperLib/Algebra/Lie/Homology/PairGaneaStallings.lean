module

public import PaperLib.Algebra.Lie.Homology.PairComplex

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Pair Schur Multiplier: Functoriality, Extreme Ideals, and the Ganea--Stallings Sequence

This module develops functoriality, quotient dimension bounds, extreme-ideal specializations, and
the 8-term Ganea--Stallings exact sequence for the relative Chevalley--Eilenberg pair chain complex
`LieAlgebra.pairChainComplex R L N`, exterior pair quotient `LieAlgebra.pairExterior R L N`, and
pair Schur multiplier `LieAlgebra.PairMultiplier R L N` constructed in
`PaperLib.Algebra.Lie.Homology.PairComplex`.

## Main declarations

* `LieAlgebra.pairChainSubmoduleMap`, `LieAlgebra.pairExteriorMap`,
  `LieAlgebra.pairExteriorMap_surjective`, `LieAlgebra.pairExteriorMap_mkQ_surjective`,
  `LieAlgebra.pairChainComplexMap`, `LieAlgebra.pairHomologyMap`, `LieAlgebra.pairMultiplierMap`:
  functorial maps on `K_•(L, N)`, `L ∧ N`, `Hₙ(K_•(L, N))`, and `M(L, N)` for pair morphisms
  `(L, N) → (L', N')`, together with surjectivity on `L ∧ N` for surjective pair morphisms.
* `LieAlgebra.finrank_pairExterior_map_le`, `LieAlgebra.finrank_pairExterior_quotient_le`,
  `LieAlgebra.finrank_pairChainSubmodule_two_add`,
  `LieAlgebra.finrank_pairExterior_add_le_dim_diff`,
  `LieAlgebra.finrank_pairExterior_le_dim_diff`: quotient monotonicity and dimension bounds on
  `K₂(L, N)` and `L ∧ N` over fields.
* `LieAlgebra.pairMultiplierTopEquiv`, `LieAlgebra.finrank_pairMultiplier_top`,
  `LieAlgebra.subsingleton_pairMultiplier_bot`, `LieAlgebra.isZero_pairMultiplier_bot`:
  extreme-ideal identifications `PairMultiplier R L ⊤ ≃ₗ[R] SecondHomology R L` and
  `PairMultiplier R L ⊥ = 0`.
* `LieAlgebra.pairDelta`, `LieAlgebra.pairLongExactSequence`,
  `LieAlgebra.pairLongExactSequence_exact`, `LieAlgebra.pairMultiplierToSecondHomology`,
  `LieAlgebra.secondHomologyToPairBracketQuot`, `LieAlgebra.pairBracketQuotToAbelianization`,
  `LieAlgebra.exact_homologyMap_pairDelta_three`,
  `LieAlgebra.exact_pairDelta_pairMultiplierToSecondHomology`,
  `LieAlgebra.exact_pairMultiplierToSecondHomology_secondHomologyMap`,
  `LieAlgebra.exact_secondHomologyMap_secondHomologyToPairBracketQuot`,
  `LieAlgebra.exact_secondHomologyToPairBracketQuot_pairBracketQuotToAbelianization`,
  `LieAlgebra.exact_pairBracketQuotToAbelianization_abelianizationMap`: the 8-term Ganea--Stallings
  exact sequence and its step-by-step exactness in concrete form.
* `LieAlgebra.finrank_secondHomology_le_pairMultiplier_add`,
  `LieAlgebra.finrank_pairMultiplier_le_secondHomology_add`: dimension inequalities deduced from
  exactness of the Ganea--Stallings sequence.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL uL' uL''

open CategoryTheory Limits ZeroObject

namespace LieAlgebra

section FunctorialityAndQuotient

section ArbitraryUniverses

variable {R : Type uR} [CommRing R] {L : Type uL} [LieRing L] [LieAlgebra R L]
  {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
  {L'' : Type uL''} [LieRing L''] [LieAlgebra R L'']

/-- Induced linear map `pairChainSubmodule R L N n →ₗ[R] pairChainSubmodule R L' N' n` for a
Lie homomorphism `f : L →ₗ⁅R⁆ L'` with `N.map f ≤ N'`. -/
noncomputable def pairChainSubmoduleMap (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L}
    {N' : LieIdeal R L'} (hN : N.map f ≤ N') (n : ℕ) :
    pairChainSubmodule R L N n →ₗ[R] pairChainSubmodule R L' N' n :=
  (exteriorPower.map n f.toLinearMap).restrict fun w hw ↦ by
    let fbar : (L ⧸ N) →ₗ⁅R⁆ (L' ⧸ N') :=
      N.liftQ (N'.mkQ.comp f) fun x hx ↦ by
        rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero]
        exact hN (LieIdeal.mem_map hx)
    have hcomp :
        (exteriorPower.map n N'.mkQ.toLinearMap).comp (exteriorPower.map n f.toLinearMap) =
          (exteriorPower.map n fbar.toLinearMap).comp
            (exteriorPower.map n N.mkQ.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1
      ext x
      simp [fbar]
    rw [mem_pairChainSubmodule_iff] at hw ⊢
    calc exteriorPower.map n N'.mkQ.toLinearMap (exteriorPower.map n f.toLinearMap w)
        = exteriorPower.map n fbar.toLinearMap (exteriorPower.map n N.mkQ.toLinearMap w) :=
          LinearMap.congr_fun hcomp w
      _ = 0 := by rw [hw, map_zero]

/-- Coercion of `pairChainSubmoduleMap` to `⋀[R]^n L'`. -/
@[simp, grind =]
theorem coe_pairChainSubmoduleMap (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') (n : ℕ) (w : pairChainSubmodule R L N n) :
    (pairChainSubmoduleMap f hN n w : ⋀[R]^n L') = exteriorPower.map n f.toLinearMap w.val := by
  rfl

/-- Induced `R`-linear map `pairExterior R L N →ₗ[R] pairExterior R L' N'` on relative exterior
quotients. -/
noncomputable def pairExteriorMap (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') : pairExterior R L N →ₗ[R] pairExterior R L' N' :=
  Submodule.mapQ _ _ (pairChainSubmoduleMap f hN 2) <| by
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    refine ⟨pairChainSubmoduleMap f hN 3 z, Subtype.ext ?_⟩
    simp [ceChainDiff_map f 2 z.val]

/-- Evaluation of `pairExteriorMap` on a quotient class in `pairExterior R L N`. -/
@[simp, grind =]
theorem pairExteriorMap_mk (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') (w : pairChainSubmodule R L N 2) :
    pairExteriorMap f hN (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (pairChainSubmoduleMap f hN 2 w) := by
  rfl

/-- Identity functoriality law for `LieAlgebra.pairExteriorMap`. -/
@[simp]
theorem pairExteriorMap_id (N : LieIdeal R L) :
    pairExteriorMap (LieHom.id : L →ₗ⁅R⁆ L)
        (show N.map (LieHom.id : L →ₗ⁅R⁆ L) ≤ N from
          LieIdeal.map_le_iff_le_comap.mpr fun _ h ↦ h) =
      LinearMap.id (R := R) (M := pairExterior R L N) := by
  refine Submodule.linearMap_qext _ <| LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, pairExteriorMap_mk]
  congr 1
  ext1
  change exteriorPower.map 2 (LinearMap.id : L →ₗ[R] L) w.val = w.val
  rw [exteriorPower.map_id, LinearMap.id_apply]

/-- Composition functoriality law for `LieAlgebra.pairExteriorMap`. -/
theorem pairExteriorMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    {N : LieIdeal R L} {N' : LieIdeal R L'} {N'' : LieIdeal R L''}
    (hN : N.map f ≤ N') (hN' : N'.map g ≤ N'')
    (hcomp : N.map (g.comp f) ≤ N'') :
    pairExteriorMap (g.comp f) hcomp =
      (pairExteriorMap g hN').comp (pairExteriorMap f hN) := by
  refine Submodule.linearMap_qext _ <| LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, pairExteriorMap_mk]
  congr 1
  ext1
  change exteriorPower.map 2 (g.comp f).toLinearMap w.val =
    exteriorPower.map 2 g.toLinearMap (exteriorPower.map 2 f.toLinearMap w.val)
  rw [show (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap from rfl,
    exteriorPower.map_comp, LinearMap.comp_apply]

/-- When `f : L →ₗ⁅R⁆ L'` is surjective and `N.map f = N'`, the induced map
`pairExteriorMap f hN.le` is surjective. -/
theorem pairExteriorMap_surjective {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f)
    {N : LieIdeal R L} {N' : LieIdeal R L'} (hN : N.map f = N') :
    Function.Surjective (pairExteriorMap f hN.le) := by
  have hsub : Function.Surjective (pairChainSubmoduleMap f hN.le 2) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨w', hw'⟩ _
    rw [pairChainSubmodule_two_eq_span] at hw'
    have hgen :
        ∀ u ∈ ({w | ∃ (n' : N') (x' : L'), w = exteriorPower.ιMulti R 2 ![n'.val, x']} :
          Set (⋀[R]^2 L')),
        u ∈ Submodule.map (pairChainSubmodule R L' N' 2).subtype
          (LinearMap.range (pairChainSubmoduleMap f hN.le 2)) := by
      rintro _ ⟨⟨n', hn'⟩, x', rfl⟩
      rw [← hN, ← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective hf,
        Submodule.mem_map] at hn'
      obtain ⟨n, hn, rfl⟩ := hn'
      obtain ⟨x, rfl⟩ := hf x'
      have hmem : exteriorPower.ιMulti R 2 ![n, x] ∈ pairChainSubmodule R L N 2 := by
        rw [pairChainSubmodule_two_eq_span]
        exact Submodule.subset_span ⟨⟨n, hn⟩, x, rfl⟩
      have hmem' : exteriorPower.ιMulti R 2 ![f n, f x] ∈ pairChainSubmodule R L' N' 2 := by
        rw [pairChainSubmodule_two_eq_span]
        exact Submodule.subset_span ⟨⟨f n, hN ▸ LieIdeal.mem_map hn⟩, f x, rfl⟩
      refine ⟨⟨exteriorPower.ιMulti R 2 ![f n, f x], hmem'⟩,
        ⟨⟨exteriorPower.ιMulti R 2 ![n, x], hmem⟩, Subtype.ext ?_⟩, rfl⟩
      change exteriorPower.map 2 f.toLinearMap (exteriorPower.ιMulti R 2 ![n, x]) =
        exteriorPower.ιMulti R 2 ![f n, f x]
      rw [exteriorPower.map_apply_ιMulti]
      congr 1; ext i; fin_cases i <;> rfl
    obtain ⟨u, hu, hu_eq⟩ := (Submodule.span_le.mpr hgen) hw'
    obtain ⟨w, hw, rfl⟩ := hu
    exact ⟨w, Subtype.ext hu_eq⟩
  intro q'
  obtain ⟨w', rfl⟩ := Submodule.mkQ_surjective _ q'
  obtain ⟨w, rfl⟩ := hsub w'
  exact ⟨Submodule.Quotient.mk w, rfl⟩

/-- Specialization of `pairExteriorMap_surjective` to a canonical quotient `I.mkQ`. -/
theorem pairExteriorMap_mkQ_surjective (N I : LieIdeal R L) :
    Function.Surjective (pairExteriorMap I.mkQ (le_refl (N.map I.mkQ))) :=
  pairExteriorMap_surjective I.surjective_mkQ rfl

end ArbitraryUniverses

section SameUniverseFunctoriality

variable {R : Type uR} [CommRing R] {L L' L'' : Type uL}
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']

/-- Induced chain map `pairChainComplex R L N ⟶ pairChainComplex R L' N'` for a Lie homomorphism
`f : L →ₗ⁅R⁆ L'` satisfying `N.map f ≤ N'`. -/
noncomputable def pairChainComplexMap (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') : pairChainComplex R L N ⟶ pairChainComplex R L' N' :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (pairChainSubmoduleMap f hN n)) fun n ↦ by
    rw [pairChainComplex_d R L' N' n, pairChainComplex_d R L N n]
    refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ Subtype.ext ?_
    change ceChainDiff R L' n (exteriorPower.map (n + 1) f.toLinearMap w.val) =
      exteriorPower.map n f.toLinearMap (ceChainDiff R L n w.val)
    exact ceChainDiff_map f n w.val

/-- In degree `n`, `pairChainComplexMap f hN` is `pairChainSubmoduleMap f hN n`. -/
@[simp]
theorem pairChainComplexMap_f (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') (n : ℕ) :
    (pairChainComplexMap f hN).f n = ModuleCat.ofHom (pairChainSubmoduleMap f hN n) := by
  rfl

/-- Identity functoriality law for `LieAlgebra.pairChainComplexMap`. -/
@[simp]
theorem pairChainComplexMap_id (N : LieIdeal R L) :
    pairChainComplexMap (LieHom.id : L →ₗ⁅R⁆ L)
        (show N.map (LieHom.id : L →ₗ⁅R⁆ L) ≤ N from
          LieIdeal.map_le_iff_le_comap.mpr fun _ h ↦ h) =
      𝟙 (pairChainComplex R L N) := by
  ext n : 1
  rw [pairChainComplexMap_f, HomologicalComplex.id_f]
  refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ Subtype.ext ?_
  change exteriorPower.map n (LinearMap.id : L →ₗ[R] L) w.val = w.val
  rw [exteriorPower.map_id, LinearMap.id_apply]

/-- Composition functoriality law for `LieAlgebra.pairChainComplexMap`. -/
@[reassoc]
theorem pairChainComplexMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    {N : LieIdeal R L} {N' : LieIdeal R L'} {N'' : LieIdeal R L''}
    (hN : N.map f ≤ N') (hN' : N'.map g ≤ N'')
    (hcomp : N.map (g.comp f) ≤ N'') :
    pairChainComplexMap (g.comp f) hcomp =
      pairChainComplexMap f hN ≫ pairChainComplexMap g hN' := by
  ext n : 1
  rw [pairChainComplexMap_f, HomologicalComplex.comp_f, pairChainComplexMap_f,
    pairChainComplexMap_f]
  refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ Subtype.ext ?_
  change exteriorPower.map n (g.comp f).toLinearMap w.val =
    exteriorPower.map n g.toLinearMap (exteriorPower.map n f.toLinearMap w.val)
  rw [show (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap from rfl,
    exteriorPower.map_comp, LinearMap.comp_apply]

/-- Naturality of `pairChainComplexIncl` with respect to `pairChainComplexMap` and
`ceChainComplexMap`. -/
@[reassoc]
theorem pairChainComplexMap_comp_incl (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') :
    pairChainComplexMap f hN ≫ pairChainComplexIncl R L' N' =
      pairChainComplexIncl R L N ≫ ceChainComplexMap f := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, pairChainComplexMap_f, pairChainComplexIncl_f,
    ceChainComplexMap_f]
  exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- Induced morphism `pairHomology R L N n ⟶ pairHomology R L' N' n` on relative pair homology. -/
noncomputable def pairHomologyMap (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') (n : ℕ) : pairHomology R L N n ⟶ pairHomology R L' N' n :=
  HomologicalComplex.homologyMap (pairChainComplexMap f hN) n

/-- Identity functoriality law for `LieAlgebra.pairHomologyMap`. -/
@[simp]
theorem pairHomologyMap_id (N : LieIdeal R L) (n : ℕ) :
    pairHomologyMap (LieHom.id : L →ₗ⁅R⁆ L)
        (show N.map (LieHom.id : L →ₗ⁅R⁆ L) ≤ N from
          LieIdeal.map_le_iff_le_comap.mpr fun _ h ↦ h) n =
      𝟙 (pairHomology R L N n) := by
  rw [pairHomologyMap, pairChainComplexMap_id, HomologicalComplex.homologyMap_id]

/-- Composition functoriality law for `LieAlgebra.pairHomologyMap`. -/
@[reassoc]
theorem pairHomologyMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    {N : LieIdeal R L} {N' : LieIdeal R L'} {N'' : LieIdeal R L''}
    (hN : N.map f ≤ N') (hN' : N'.map g ≤ N'')
    (hcomp : N.map (g.comp f) ≤ N'') (n : ℕ) :
    pairHomologyMap (g.comp f) hcomp n =
      pairHomologyMap f hN n ≫ pairHomologyMap g hN' n := by
  rw [pairHomologyMap, pairChainComplexMap_comp f g hN hN' hcomp,
    HomologicalComplex.homologyMap_comp, pairHomologyMap, pairHomologyMap]

/-- Functorial morphism `PairMultiplier R L N ⟶ PairMultiplier R L' N'` on pair Schur multipliers.
-/
noncomputable def pairMultiplierMap (f : L →ₗ⁅R⁆ L') {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f ≤ N') : PairMultiplier R L N ⟶ PairMultiplier R L' N' :=
  pairHomologyMap f hN 2

/-- Identity functoriality law for `LieAlgebra.pairMultiplierMap`. -/
@[simp]
theorem pairMultiplierMap_id (N : LieIdeal R L) :
    pairMultiplierMap (LieHom.id : L →ₗ⁅R⁆ L)
        (show N.map (LieHom.id : L →ₗ⁅R⁆ L) ≤ N from
          LieIdeal.map_le_iff_le_comap.mpr fun _ h ↦ h) =
      𝟙 (PairMultiplier R L N) :=
  pairHomologyMap_id N 2

/-- Composition functoriality law for `LieAlgebra.pairMultiplierMap`. -/
@[reassoc]
theorem pairMultiplierMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    {N : LieIdeal R L} {N' : LieIdeal R L'} {N'' : LieIdeal R L''}
    (hN : N.map f ≤ N') (hN' : N'.map g ≤ N'')
    (hcomp : N.map (g.comp f) ≤ N'') :
    pairMultiplierMap (g.comp f) hcomp =
      pairMultiplierMap f hN ≫ pairMultiplierMap g hN' :=
  pairHomologyMap_comp f g hN hN' hcomp 2

end SameUniverseFunctoriality

section QuotientBounds

variable {k : Type uR} [Field k] {L : Type uL} [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

/-- Under a surjective Lie homomorphism `f : L →ₗ⁅k⁆ L'` with `N.map f = N'`, the dimension of
`PairMultiplier + [⊤, N]` is non-increasing. -/
theorem finrank_pairExterior_map_le {L' : Type uL'} [LieRing L'] [LieAlgebra k L']
    [FiniteDimensional k L'] {f : L →ₗ⁅k⁆ L'} (hf : Function.Surjective f)
    {N : LieIdeal k L} {N' : LieIdeal k L'} (hN : N.map f = N') :
    Module.finrank k (PairMultiplier k L' N') + Module.finrank k ↥⁅(⊤ : LieIdeal k L'), N'⁆ ≤
      Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ := by
  rw [← finrank_pairExterior_eq k L' N', ← finrank_pairExterior_eq k L N]
  exact LinearMap.finrank_le_finrank_of_surjective (pairExteriorMap_surjective hf hN)

/-- Passing to the quotient by any Lie ideal `I` does not increase
`finrank k (PairMultiplier k L N) + finrank k ⁅⊤, N⁆`. -/
theorem finrank_pairExterior_quotient_le (N I : LieIdeal k L) :
    Module.finrank k (PairMultiplier k (L ⧸ I) (N.map I.mkQ)) +
        Module.finrank k ↥⁅(⊤ : LieIdeal k (L ⧸ I)), N.map I.mkQ⁆ ≤
      Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ :=
  finrank_pairExterior_map_le I.surjective_mkQ rfl

/-- Rank-nullity identity for the degree-`2` pair chain submodule over a finite-dimensional field
Lie algebra: `dim K₂(L, N) + u(u - 1)/2 = n(n - 1)/2`, where `n = dim L` and `u = dim (L ⧸ N)`. -/
theorem finrank_pairChainSubmodule_two_add (N : LieIdeal k L) :
    Module.finrank k (pairChainSubmodule k L N 2) +
        Module.finrank k (L ⧸ N) * (Module.finrank k (L ⧸ N) - 1) / 2 =
      Module.finrank k L * (Module.finrank k L - 1) / 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (exteriorPower.map 2 N.mkQ.toLinearMap)
  have hrange : LinearMap.range (exteriorPower.map 2 N.mkQ.toLinearMap) = ⊤ :=
    LinearMap.range_eq_top.mpr (exteriorPower.map_surjective N.surjective_mkQ)
  change Module.finrank k (LinearMap.range (exteriorPower.map 2 N.mkQ.toLinearMap)) +
      Module.finrank k (LinearMap.ker (exteriorPower.map 2 N.mkQ.toLinearMap)) =
    Module.finrank k (⋀[k]^2 L) at hrn
  rw [hrange, finrank_top, ← pairChainSubmodule_def, exteriorPower.finrank_eq,
    exteriorPower.finrank_eq, Nat.choose_two_right, Nat.choose_two_right, add_comm] at hrn
  exact hrn

/-- Additive dimension bound `dim (L ∧ N) + u(u - 1)/2 ≤ n(n - 1)/2` for `pairExterior`. -/
theorem finrank_pairExterior_add_le_dim_diff (N : LieIdeal k L) :
    Module.finrank k (pairExterior k L N) +
        Module.finrank k (L ⧸ N) * (Module.finrank k (L ⧸ N) - 1) / 2 ≤
      Module.finrank k L * (Module.finrank k L - 1) / 2 := by
  have hle : Module.finrank k (pairExterior k L N) ≤
      Module.finrank k (pairChainSubmodule k L N 2) :=
    Submodule.finrank_quotient_le (LinearMap.range (pairChainDiff k L N 2))
  calc Module.finrank k (pairExterior k L N) +
        Module.finrank k (L ⧸ N) * (Module.finrank k (L ⧸ N) - 1) / 2
      ≤ Module.finrank k (pairChainSubmodule k L N 2) +
          Module.finrank k (L ⧸ N) * (Module.finrank k (L ⧸ N) - 1) / 2 := by omega
    _ = Module.finrank k L * (Module.finrank k L - 1) / 2 :=
      finrank_pairChainSubmodule_two_add N

/-- Dimension-difference upper bound `dim (L ∧ N) ≤ n(n - 1)/2 - u(u - 1)/2`, where `n = dim L`
and `u = dim (L ⧸ N)`. -/
theorem finrank_pairExterior_le_dim_diff (N : LieIdeal k L) :
    Module.finrank k (pairExterior k L N) ≤
      Module.finrank k L * (Module.finrank k L - 1) / 2 -
        Module.finrank k (L ⧸ N) * (Module.finrank k (L ⧸ N) - 1) / 2 := by
  have hadd := finrank_pairExterior_add_le_dim_diff N
  omega

end QuotientBounds

end FunctorialityAndQuotient

section ExtremeIdeals

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- For the top ideal `⊤`, `PairMultiplier R L ⊤` is canonically `R`-linearly equivalent to
`SecondHomology R L`. -/
noncomputable def pairMultiplierTopEquiv :
    PairMultiplier R L (⊤ : LieIdeal R L) ≃ₗ[R] SecondHomology R L := by
  have hzero : ∀ m : ℕ, IsZero (homology R (L ⧸ (⊤ : LieIdeal R L)) (m + 1)) := by
    intro m
    have hsubQ : Subsingleton (L ⧸ (⊤ : LieIdeal R L)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have hsubX : Subsingleton (⋀[R]^(m + 1) (L ⧸ (⊤ : LieIdeal R L))) := by
      rw [subsingleton_iff_forall_eq 0]
      intro w
      have hw : w ∈ (⊤ : Submodule R (⋀[R]^(m + 1) (L ⧸ (⊤ : LieIdeal R L)))) :=
        Submodule.mem_top
      rw [← exteriorPower.ιMulti_span] at hw
      induction hw using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨v, rfl⟩ := hx
        exact (exteriorPower.ιMulti R (m + 1)).map_coord_zero 0 (Subsingleton.elim (v 0) 0)
      | zero => rfl
      | add _ _ _ _ ha hb => rw [ha, hb, add_zero]
      | smul r _ _ ha => rw [ha, smul_zero]
    have hsubC : Subsingleton ((ceChainComplex R (L ⧸ (⊤ : LieIdeal R L))).cycles (m + 1)) :=
      ⟨fun a b ↦ ((ModuleCat.mono_iff_injective
        ((ceChainComplex R (L ⧸ (⊤ : LieIdeal R L))).iCycles (m + 1))).mp
        inferInstance) (hsubX.elim _ _)⟩
    have hsubH : Subsingleton (homology R (L ⧸ (⊤ : LieIdeal R L)) (m + 1)) :=
      ((ModuleCat.epi_iff_surjective
        ((ceChainComplex R (L ⧸ (⊤ : LieIdeal R L))).homologyπ (m + 1))).mp
        inferInstance).subsingleton
    rw [IsZero.iff_id_eq_zero]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  have hS := pairShortComplex_shortExact R L (⊤ : LieIdeal R L)
  have hex3 := hS.homology_exact₁ 3 2 (by simp)
  have hex2 := hS.homology_exact₂ 2
  have hmono : Mono (HomologicalComplex.homologyMap (pairChainComplexIncl R L ⊤) 2) :=
    hex3.mono_g ((hzero 2).eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap (pairChainComplexIncl R L ⊤) 2) :=
    hex2.epi_f ((hzero 1).eq_of_tgt _ _)
  have hiso : IsIso (HomologicalComplex.homologyMap (pairChainComplexIncl R L ⊤) 2) :=
    isIso_of_mono_of_epi _
  exact (asIso
      (HomologicalComplex.homologyMap (pairChainComplexIncl R L ⊤) 2)).toLinearEquiv.trans
    (homologyTwoEquivSecondHomology R L)

/-- For the top ideal `⊤`, `finrank` of `PairMultiplier R L ⊤` equals `finrank` of
`SecondHomology R L`. -/
@[simp]
theorem finrank_pairMultiplier_top :
    Module.finrank R (PairMultiplier R L (⊤ : LieIdeal R L)) =
      Module.finrank R (SecondHomology R L) :=
  (pairMultiplierTopEquiv R L).finrank_eq

/-- For the zero ideal `⊥`, `PairMultiplier R L ⊥` is subsingleton (`0`). -/
theorem subsingleton_pairMultiplier_bot :
    Subsingleton (PairMultiplier R L (⊥ : LieIdeal R L)) := by
  have hsubX : Subsingleton (pairChainSubmodule R L (⊥ : LieIdeal R L) 2) := by
    rw [pairChainSubmodule_bot]; infer_instance
  have hsubC : Subsingleton ((pairChainComplex R L (⊥ : LieIdeal R L)).cycles 2) :=
    ⟨fun a b ↦ ((ModuleCat.mono_iff_injective
      ((pairChainComplex R L (⊥ : LieIdeal R L)).iCycles 2)).mp
      inferInstance) (hsubX.elim _ _)⟩
  exact ((ModuleCat.epi_iff_surjective
    ((pairChainComplex R L (⊥ : LieIdeal R L)).homologyπ 2)).mp inferInstance).subsingleton

/-- For the zero ideal `⊥`, `PairMultiplier R L ⊥` is a zero object in `ModuleCat R`. -/
theorem isZero_pairMultiplier_bot :
    IsZero (PairMultiplier R L (⊥ : LieIdeal R L)) := by
  have hsub := subsingleton_pairMultiplier_bot R L
  rw [IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _

end ExtremeIdeals

section GaneaStallings

section LongExactSequence

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (N : LieIdeal R L)

/-- The connecting morphism `Hₙ₊₁(L ⧸ N) ⟶ Hₙ(K_•(L, N))` of the short exact sequence
`pairShortComplex R L N`. -/
noncomputable def pairDelta (n : ℕ) :
    homology R (L ⧸ N) (n + 1) ⟶ pairHomology R L N n :=
  (pairShortComplex_shortExact R L N).δ (n + 1) n (by simp)

/-- Definitional expansion of `LieAlgebra.pairDelta`. -/
theorem pairDelta_def (n : ℕ) :
    pairDelta R L N n = (pairShortComplex_shortExact R L N).δ (n + 1) n (by simp) := by
  rfl

/-- The 8-term Ganea--Stallings long exact sequence of a Lie algebra pair `(L, N)`:
`H₃(L) → H₃(L ⧸ N) → M(L, N) → H₂(L) → H₂(L ⧸ N) → H₁(K_•(L, N)) → H₁(L) → H₁(L ⧸ N) → 0`. -/
noncomputable def pairLongExactSequence :
    ComposableArrows (ModuleCat.{max uR uL} R) 8 :=
  ComposableArrows.precomp
    (ComposableArrows.precomp
      (ComposableArrows.precomp
        (ComposableArrows.precomp
          (ComposableArrows.precomp
            (ComposableArrows.precomp
              (ComposableArrows.precomp
                (ComposableArrows.mk₁ (0 : homology R (L ⧸ N) 1 ⟶ 0))
                (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 1))
              (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 1))
            (pairDelta R L N 1))
          (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 2))
        (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 2))
      (pairDelta R L N 2))
    (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 3)

/-- Exactness of the 8-term Ganea--Stallings sequence `LieAlgebra.pairLongExactSequence`. -/
theorem pairLongExactSequence_exact : (pairLongExactSequence R L N).Exact := by
  have hS := pairShortComplex_shortExact R L N
  have h3 := (hS.homology_exact₃ 3 2 (by simp)).exact_toComposableArrows
  have h1_32 := (hS.homology_exact₁ 3 2 (by simp)).exact_toComposableArrows
  have h2_2 := (hS.homology_exact₂ 2).exact_toComposableArrows
  have h3_21 := (hS.homology_exact₃ 2 1 (by simp)).exact_toComposableArrows
  have h1_21 := (hS.homology_exact₁ 2 1 (by simp)).exact_toComposableArrows
  have h2_1 := (hS.homology_exact₂ 1).exact_toComposableArrows
  have hepi : Epi (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 1) :=
    (hS.homology_exact₃ 1 0 (by simp)).epi_f ((isZero_pairHomology_zero R L N).eq_of_tgt _ _)
  have h0 : (ComposableArrows.mk₂ (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 1)
      (0 : homology R (L ⧸ N) 1 ⟶ 0)).Exact :=
    ((ShortComplex.mk _ (0 : homology R (L ⧸ N) 1 ⟶ 0) comp_zero).exact_iff_epi rfl).mpr
      hepi |>.exact_toComposableArrows
  exact ComposableArrows.exact_of_δ₀ h3
    (ComposableArrows.exact_of_δ₀ h1_32
      (ComposableArrows.exact_of_δ₀ h2_2
        (ComposableArrows.exact_of_δ₀ h3_21
          (ComposableArrows.exact_of_δ₀ h1_21
            (ComposableArrows.exact_of_δ₀ h2_1 h0)))))

private theorem homologyTwoEquivSecondHomology_naturality_homological
    {L' : Type uL} [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    (homologyTwoEquivSecondHomology R L').toLinearMap.comp
        (HomologicalComplex.homologyMap (ceChainComplexMap f) 2).hom =
      (secondHomologyMap f).comp (homologyTwoEquivSecondHomology R L).toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨c, rfl⟩ := ((ModuleCat.epi_iff_surjective ((ceChainComplex R L).homologyπ 2)).mp
    inferInstance) z
  apply Subtype.ext
  have hnat := congrArg (· c) (ModuleCat.hom_ext_iff.mp
    ((ceChainComplex R L).homologyπ_naturality (ceChainComplexMap f) 2))
  change (HomologicalComplex.homologyMap (ceChainComplexMap f) 2)
      ((ceChainComplex R L).homologyπ 2 c) =
    (ceChainComplex R L').homologyπ 2
      ((HomologicalComplex.cyclesMap (ceChainComplexMap f) 2) c) at hnat
  have hcyc : ((ceChainComplex R L').iCycles 2)
        ((HomologicalComplex.cyclesMap (ceChainComplexMap f) 2) c) =
      exteriorPower.map 2 f.toLinearMap (((ceChainComplex R L).iCycles 2) c) := by
    have hc := congrArg (· c) (ModuleCat.hom_ext_iff.mp
      (HomologicalComplex.cyclesMap_i (ceChainComplexMap f) 2))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ceChainComplexMap_f] at hc
    exact hc
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hnat, homologyTwoEquivSecondHomology_homologyπ, coe_secondHomologyMap,
    homologyTwoEquivSecondHomology_homologyπ, hcyc]
  let w : ⋀[R]^2 L := ((ceChainComplex R L).iCycles 2) c
  change (GarlandCover.mkQ R L') (exteriorPower.map 2 f.toLinearMap w) =
    (garlandCoverMap f) (GarlandCover.mkQ R L w)
  rw [garlandCoverMap_mkQ]

private noncomputable abbrev ceScConcrete0 : ShortComplex (ModuleCat.{max uR uL} R) :=
  ShortComplex.moduleCatMk (ceChainDiff R L 1) (ceChainDiff R L 0)
    (ceChainDiff_comp_ceChainDiff 0)

private noncomputable def ceShortComplexIso0 :
    (ceChainComplex R L).sc' 2 1 0 ≅ ceScConcrete0 R L :=
  ShortComplex.isoMk
    (eqToIso (rfl : (ceChainComplex R L).X 2 = ModuleCat.of R (⋀[R]^2 L)))
    (eqToIso (rfl : (ceChainComplex R L).X 1 = ModuleCat.of R (⋀[R]^1 L)))
    (eqToIso (rfl : (ceChainComplex R L).X 0 = ModuleCat.of R (⋀[R]^0 L)))
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change ceChainDiff R L 1 x = ((ceChainComplex R L).d 2 1).hom x
      rw [ceChainComplex_d R L 1]; rfl)
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change ceChainDiff R L 0 x = ((ceChainComplex R L).d 1 0).hom x
      rw [ceChainComplex_d R L 0]; rfl)

private theorem ceChainComplex_d_one_zero' : (ceChainComplex R L).d 1 0 = 0 := by
  rw [ceChainComplex_d R L 0, ceChainDiff_zero]
  exact ModuleCat.ofHom_zero

private theorem range_oneEquiv_comp_ceChainDiff_one :
    Submodule.map (exteriorPower.oneEquiv R L).toLinearMap (LinearMap.range (ceChainDiff R L 1)) =
      (derivedSeries R L 1).toSubmodule := by
  rw [← LinearMap.range_comp]
  have hcomp : (exteriorPower.oneEquiv R L).toLinearMap.comp (ceChainDiff R L 1) =
      exteriorBracket R L :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by simp
  rw [hcomp]
  have hr : (GarlandCover.proj R L).range.toSubmodule = (derivedSeries R L 1).toSubmodule := by
    rw [GarlandCover.range_proj, LieIdeal.toLieSubalgebra_toSubmodule]
  rw [LieHom.range_toSubmodule, GarlandCover.toLinearMap_proj] at hr
  rw [← hr]
  have hmk : (GarlandCover.projLinear R L).comp (GarlandCover.mkQ R L) = exteriorBracket R L :=
    LinearMap.ext (GarlandCover.projLinear_mkQ R L)
  rw [← hmk, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (GarlandCover.mkQ_surjective R L))]

private noncomputable def ceHomologyOneEquiv : homology R L 1 ≃ₗ[R] Abelianization R L :=
  ((ceChainComplex R L).isoHomologyι 1 0 (by simp) (ceChainComplex_d_one_zero' R L) ≪≫
    (ceChainComplex R L).opcyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.opcyclesMapIso (ceShortComplexIso0 R L) ≪≫
    (ceScConcrete0 R L).moduleCatOpcyclesIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (exteriorPower.oneEquiv R L)
      (range_oneEquiv_comp_ceChainDiff_one R L))

private theorem ceHomologyOneEquiv_homologyπ (c : (ceChainComplex R L).cycles 1) :
    ceHomologyOneEquiv R L ((ceChainComplex R L).homologyπ 1 c) =
      Abelianization.mk R L (exteriorPower.oneEquiv R L ((ceChainComplex R L).iCycles 1 c))
        := by
  let S := ceScConcrete0 R L
  have h1 : ((ceChainComplex R L).isoHomologyι 1 0 (by simp)
        (ceChainComplex_d_one_zero' R L)).hom ((ceChainComplex R L).homologyπ 1 c) =
      (ceChainComplex R L).pOpcycles 1 ((ceChainComplex R L).iCycles 1 c) :=
    congrArg (· c) (ModuleCat.hom_ext_iff.mp ((ceChainComplex R L).homology_π_ι 1))
  have h2 : ((ceChainComplex R L).opcyclesIsoSc' 2 1 0 (by simp) (by simp)).hom
        ((ceChainComplex R L).pOpcycles 1 ((ceChainComplex R L).iCycles 1 c)) =
      ((ceChainComplex R L).sc' 2 1 0).pOpcycles ((ceChainComplex R L).iCycles 1 c) :=
    congrArg (· ((ceChainComplex R L).iCycles 1 c))
      (ModuleCat.hom_ext_iff.mp
        ((ceChainComplex R L).pOpcycles_opcyclesIsoSc'_hom 2 1 0 (by simp) (by simp)))
  have h3 : (ShortComplex.opcyclesMapIso (ceShortComplexIso0 R L)).hom
        (((ceChainComplex R L).sc' 2 1 0).pOpcycles ((ceChainComplex R L).iCycles 1 c)) =
      S.pOpcycles ((ceChainComplex R L).iCycles 1 c) :=
    congrArg (· ((ceChainComplex R L).iCycles 1 c)) (ModuleCat.hom_ext_iff.mp
      (ShortComplex.p_opcyclesMap (ceShortComplexIso0 R L).hom))
  have h4 : S.moduleCatOpcyclesIso.hom (S.pOpcycles ((ceChainComplex R L).iCycles 1 c)) =
      Submodule.Quotient.mk ((ceChainComplex R L).iCycles 1 c) :=
    congrArg (· ((ceChainComplex R L).iCycles 1 c))
      (ModuleCat.hom_ext_iff.mp S.pOpcycles_comp_moduleCatOpcyclesIso_hom)
  change (Submodule.Quotient.equiv _ _ (exteriorPower.oneEquiv R L)
      (range_oneEquiv_comp_ceChainDiff_one R L))
    (S.moduleCatOpcyclesIso.hom
      ((ShortComplex.opcyclesMapIso (ceShortComplexIso0 R L)).hom
        (((ceChainComplex R L).opcyclesIsoSc' 2 1 0 (by simp) (by simp)).hom
          (((ceChainComplex R L).isoHomologyι 1 0 (by simp)
            (ceChainComplex_d_one_zero' R L)).hom ((ceChainComplex R L).homologyπ 1 c))))) = _
  rw [h1, h2, h3, h4, Abelianization.mk_def]
  rfl

/-- Natural map `PairMultiplier R L N →ₗ[R] SecondHomology R L` induced by `pairChainComplexIncl`.
-/
noncomputable def pairMultiplierToSecondHomology :
    PairMultiplier R L N →ₗ[R] SecondHomology R L :=
  (homologyTwoEquivSecondHomology R L).toLinearMap.comp
    (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 2).hom

/-- Connecting homomorphism `SecondHomology R (L ⧸ N) →ₗ[R] N ⧸ [L, N]` in the Ganea--Stallings
sequence. -/
noncomputable def secondHomologyToPairBracketQuot :
    SecondHomology R (L ⧸ N) →ₗ[R]
      ↥N ⧸ (⁅(⊤ : LieIdeal R L), N⁆.toSubmodule.comap N.toSubmodule.subtype) :=
  (pairHomologyOneEquiv R L N).toLinearMap.comp
    ((pairDelta R L N 1).hom.comp (homologyTwoEquivSecondHomology R (L ⧸ N)).symm.toLinearMap)

/-- Natural map `N ⧸ [L, N] →ₗ[R] Abelianization R L` induced by inclusion `N ↪ L`. -/
noncomputable def pairBracketQuotToAbelianization :
    ↥N ⧸ (⁅(⊤ : LieIdeal R L), N⁆.toSubmodule.comap N.toSubmodule.subtype) →ₗ[R]
      Abelianization R L :=
  Submodule.mapQ _ _ N.toSubmodule.subtype <| by
    intro n hn
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hn ⊢
    have hle : ⁅(⊤ : LieIdeal R L), N⁆ ≤ derivedSeries R L 1 := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      exact LieSubmodule.mono_lie_right (⊤ : LieIdeal R L) (le_top : N ≤ ⊤)
    exact hle hn

/-- Evaluation of `pairBracketQuotToAbelianization` on a quotient class in `N ⧸ [L, N]`. -/
@[simp]
theorem pairBracketQuotToAbelianization_mk (n : N) :
    pairBracketQuotToAbelianization R L N (Submodule.Quotient.mk n) =
      Abelianization.mk R L n.val := by
  rw [Abelianization.mk_def]
  rfl

/-- Exactness at `H₃(L ⧸ N)` in the Ganea--Stallings sequence:
`H₃(L) ⟶ H₃(L ⧸ N) ⟶ PairMultiplier R L N`. -/
theorem exact_homologyMap_pairDelta_three :
    Function.Exact (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 3).hom
      (pairDelta R L N 2).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((pairShortComplex_shortExact R L N).homology_exact₃ 3 2 (by simp))

/-- Exactness at `PairMultiplier R L N` in the Ganea--Stallings sequence:
`H₃(L ⧸ N) ⟶ PairMultiplier R L N ⟶ SecondHomology R L`. -/
theorem exact_pairDelta_pairMultiplierToSecondHomology :
    Function.Exact (pairDelta R L N 2).hom (pairMultiplierToSecondHomology R L N) := by
  have hex : Function.Exact (pairDelta R L N 2).hom
      (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 2).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((pairShortComplex_shortExact R L N).homology_exact₁ 3 2 (by simp))
  exact (homologyTwoEquivSecondHomology R L).injective.comp_exact_iff_exact.mpr hex

/-- Exactness at `SecondHomology R L` in the Ganea--Stallings sequence:
`PairMultiplier R L N ⟶ SecondHomology R L ⟶ SecondHomology R (L ⧸ N)`. -/
theorem exact_pairMultiplierToSecondHomology_secondHomologyMap :
    Function.Exact (pairMultiplierToSecondHomology R L N) (secondHomologyMap N.mkQ) := by
  have hex : Function.Exact (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 2).hom
      (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 2).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((pairShortComplex_shortExact R L N).homology_exact₂ 2)
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := LinearEquiv.refl R _) (e₂ := homologyTwoEquivSecondHomology R L)
    (e₃ := homologyTwoEquivSecondHomology R (L ⧸ N)) ?_ ?_ hex
  · rfl
  · exact (homologyTwoEquivSecondHomology_naturality_homological R L N.mkQ).symm

/-- Exactness at `SecondHomology R (L ⧸ N)` in the Ganea--Stallings sequence:
`SecondHomology R L ⟶ SecondHomology R (L ⧸ N) ⟶ N ⧸ [L, N]`. -/
theorem exact_secondHomologyMap_secondHomologyToPairBracketQuot :
    Function.Exact (secondHomologyMap N.mkQ) (secondHomologyToPairBracketQuot R L N) := by
  have hex : Function.Exact (HomologicalComplex.homologyMap (ceChainComplexMap N.mkQ) 2).hom
      (pairDelta R L N 1).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((pairShortComplex_shortExact R L N).homology_exact₃ 2 1 (by simp))
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := homologyTwoEquivSecondHomology R L) (e₂ := homologyTwoEquivSecondHomology R (L ⧸ N))
    (e₃ := pairHomologyOneEquiv R L N) ?_ ?_ hex
  · exact (homologyTwoEquivSecondHomology_naturality_homological R L N.mkQ).symm
  · ext z
    simp [secondHomologyToPairBracketQuot]

/-- Exactness at `N ⧸ [L, N]` in the Ganea--Stallings sequence:
`SecondHomology R (L ⧸ N) ⟶ N ⧸ [L, N] ⟶ Abelianization R L`. -/
theorem exact_secondHomologyToPairBracketQuot_pairBracketQuotToAbelianization :
    Function.Exact (secondHomologyToPairBracketQuot R L N)
      (pairBracketQuotToAbelianization R L N) := by
  have hex : Function.Exact (pairDelta R L N 1).hom
      (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 1).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((pairShortComplex_shortExact R L N).homology_exact₁ 2 1 (by simp))
  have hsq :
      (pairBracketQuotToAbelianization R L N).comp (pairHomologyOneEquiv R L N).toLinearMap =
        (ceHomologyOneEquiv R L).toLinearMap.comp
          (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 1).hom := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c, rfl⟩ := ((ModuleCat.epi_iff_surjective
      ((pairChainComplex R L N).homologyπ 1)).mp inferInstance) x
    have hnat := congrArg (· c) (ModuleCat.hom_ext_iff.mp
      ((pairChainComplex R L N).homologyπ_naturality (pairChainComplexIncl R L N) 1))
    change (HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 1)
        ((pairChainComplex R L N).homologyπ 1 c) =
      (ceChainComplex R L).homologyπ 1
        ((HomologicalComplex.cyclesMap (pairChainComplexIncl R L N) 1) c) at hnat
    have hcyc : ((ceChainComplex R L).iCycles 1)
          ((HomologicalComplex.cyclesMap (pairChainComplexIncl R L N) 1) c) =
        ((pairChainComplex R L N).iCycles 1 c).val := by
      have hc := congrArg (· c) (ModuleCat.hom_ext_iff.mp
        (HomologicalComplex.cyclesMap_i (pairChainComplexIncl R L N) 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, pairChainComplexIncl_f] at hc
      exact hc
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, pairHomologyOneEquiv_homologyπ,
      pairBracketQuotToAbelianization_mk]
    change Abelianization.mk R L (exteriorPower.oneEquiv R L
        ((pairChainComplex R L N).iCycles 1 c).val) =
      ceHomologyOneEquiv R L
        ((HomologicalComplex.homologyMap (pairChainComplexIncl R L N) 1)
          ((pairChainComplex R L N).homologyπ 1 c))
    rw [hnat, ceHomologyOneEquiv_homologyπ, hcyc]
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := homologyTwoEquivSecondHomology R (L ⧸ N))
    (e₂ := pairHomologyOneEquiv R L N) (e₃ := ceHomologyOneEquiv R L) ?_ hsq hex
  ext z
  simp [secondHomologyToPairBracketQuot]

/-- Exactness at `Abelianization R L` in the Ganea--Stallings sequence:
`N ⧸ [L, N] ⟶ Abelianization R L ⟶ Abelianization R (L ⧸ N)`. -/
theorem exact_pairBracketQuotToAbelianization_abelianizationMap :
    Function.Exact (pairBracketQuotToAbelianization R L N)
      N.mkQ.abelianizationMap.toLinearMap := by
  intro q
  obtain ⟨x, rfl⟩ := Abelianization.mk_surjective R L q
  constructor
  · intro hq
    change N.mkQ.abelianizationMap (Abelianization.mk R L x) = 0 at hq
    rw [LieHom.abelianizationMap_mk, Abelianization.mk_eq_zero_iff] at hq
    have htop : (⊤ : LieIdeal R L).map N.mkQ = ⊤ :=
      eq_top_iff.mpr fun y _ ↦
        let ⟨a, ha⟩ := N.surjective_mkQ y
        ha ▸ LieIdeal.mem_map trivial
    have hder : derivedSeries R (L ⧸ N) 1 = (derivedSeries R L 1).map N.mkQ := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
        derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
        LieIdeal.map_bracket_eq N.mkQ N.surjective_mkQ, htop]
    rw [hder, ← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective N.surjective_mkQ,
      Submodule.mem_map] at hq
    obtain ⟨d, hd, hdx⟩ := hq
    change N.mkQ d = N.mkQ x at hdx
    have hmem : x - d ∈ N := by
      rw [← N.mkQ_eq_zero, map_sub, hdx, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨x - d, hmem⟩, ?_⟩
    rw [pairBracketQuotToAbelianization_mk, Abelianization.mk_eq_mk_iff]
    simpa [sub_sub_cancel] using (derivedSeries R L 1).neg_mem hd
  · rintro ⟨u, hu⟩
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [pairBracketQuotToAbelianization_mk] at hu
    rw [← hu]
    change N.mkQ.abelianizationMap (Abelianization.mk R L n.val) = 0
    rw [LieHom.abelianizationMap_mk, N.mkQ_eq_zero.mpr n.property, map_zero]

end LongExactSequence

section DimensionBounds

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] (N : LieIdeal k L)

private instance instFinitePairChainX (n : ℕ) :
    Module.Finite k ((pairChainComplex k L N).X n) :=
  inferInstanceAs (Module.Finite k (pairChainSubmodule k L N n))

private instance instFiniteCeChainX (M : Type uL) [LieRing M] [LieAlgebra k M]
    [FiniteDimensional k M] (n : ℕ) : Module.Finite k ((ceChainComplex k M).X n) :=
  inferInstanceAs (Module.Finite k (⋀[k]^n M))

private instance instFiniteHomology {C : ChainComplex (ModuleCat.{max uR uL} k) ℕ}
    (n : ℕ) [Module.Finite k (C.X n)] : Module.Finite k (C.homology n) :=
  let _ : Module.Finite k (C.cycles n) :=
    Module.Finite.of_injective (C.iCycles n).hom
      ((ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance)
  Module.Finite.of_surjective (C.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance)

private lemma finrank_le_add_of_exact {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [Module.Finite k A] [Module.Finite k B] [Module.Finite k C]
    {f : A →ₗ[k] B} {g : B →ₗ[k] C} (hex : Function.Exact f g) :
    Module.finrank k B ≤ Module.finrank k A + Module.finrank k C := by
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hex.linearMap_ker_eq] at hrn
  have h1 : Module.finrank k (LinearMap.range g) ≤ Module.finrank k C := Submodule.finrank_le _
  have h2 : Module.finrank k (LinearMap.range f) ≤ Module.finrank k A :=
    LinearMap.finrank_range_le f
  omega

/-- Exact-sequence bound on the Schur multiplier of `L`:
`finrank k (SecondHomology k L) ≤ finrank k (PairMultiplier k L N) +
finrank k (SecondHomology k (L ⧸ N))`. -/
theorem finrank_secondHomology_le_pairMultiplier_add :
    Module.finrank k (SecondHomology k L) ≤
      Module.finrank k (PairMultiplier k L N) + Module.finrank k (SecondHomology k (L ⧸ N)) := by
  let _ : Module.Finite k (SecondHomology k L) :=
    Module.Finite.equiv (homologyTwoEquivSecondHomology k L)
  let _ : Module.Finite k (SecondHomology k (L ⧸ N)) :=
    Module.Finite.equiv (homologyTwoEquivSecondHomology k (L ⧸ N))
  exact finrank_le_add_of_exact k (exact_pairMultiplierToSecondHomology_secondHomologyMap k L N)

/-- Exact-sequence 3-step bound on `PairMultiplier`:
`finrank k (PairMultiplier k L N) ≤ finrank k (SecondHomology k L) +
finrank k (homology k (L ⧸ N) 3)`. -/
theorem finrank_pairMultiplier_le_secondHomology_add :
    Module.finrank k (PairMultiplier k L N) ≤
      Module.finrank k (SecondHomology k L) + Module.finrank k (homology k (L ⧸ N) 3) := by
  let _ : Module.Finite k (SecondHomology k L) :=
    Module.Finite.equiv (homologyTwoEquivSecondHomology k L)
  rw [add_comm]
  exact finrank_le_add_of_exact k (exact_pairDelta_pairMultiplierToSecondHomology k L N)

end DimensionBounds

end GaneaStallings

end LieAlgebra
