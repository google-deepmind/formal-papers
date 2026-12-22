module

public import PaperLib.Algebra.Lie.Homology.PairGaneaStallings
public import PaperLib.Algebra.Lie.Homology.TripleComplex

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Triple Schur Multiplier: Exact Sequence and Concrete Quotient Maps

This module establishes the 8-term homological and concrete Ganea--Stallings-style exact sequence
for the relative triple chain complex `LieAlgebra.tripleChainComplex R L I J` constructed in
`PaperLib.Algebra.Lie.Homology.TripleComplex`, together with degreewise surjectivity of pair
chain maps and the concrete bracket-quotient identifications connecting `TripleMultiplier R L I J`,
`PairMultiplier R L J`, and `PairMultiplier R (L ⧸ I) (J.map I.mkQ)`.

## Main declarations

* `LieAlgebra.pairChainSubmodule_succ_eq_span`, `LieAlgebra.pairChainSubmoduleMap_surjective`:
  explicit spanning generators for `pairChainSubmodule R L N (m + 1)` and degreewise surjectivity
  of `pairChainSubmoduleMap` for surjective pair morphisms.
* `LieAlgebra.tripleQuotMap`, `LieAlgebra.tripleQuotMap_def`, `LieAlgebra.tripleShortComplex`,
  `LieAlgebra.tripleShortComplex_X₁`, `LieAlgebra.tripleShortComplex_X₂`,
  `LieAlgebra.tripleShortComplex_X₃`, `LieAlgebra.tripleShortComplex_f`,
  `LieAlgebra.tripleShortComplex_g`, `LieAlgebra.tripleShortComplex_shortExact`: the short exact
  sequence of chain complexes
  `0 ⟶ K_•(L, I, J) ⟶ K_•(L, J) ⟶ K_•(L ⧸ I, (I + J)/I) ⟶ 0`.
* `LieAlgebra.tripleDelta`, `LieAlgebra.tripleDelta_def`, `LieAlgebra.tripleLongExactSequence`,
  `LieAlgebra.tripleLongExactSequence_exact`: connecting morphisms and the 8-term triple long
  exact sequence.
* `LieAlgebra.quotMapBracketEquiv`, `LieAlgebra.tripleMultiplierToPairMultiplier`,
  `LieAlgebra.tripleQuotMultiplierMap`, `LieAlgebra.triplePairMultiplierToBracketQuot`,
  `LieAlgebra.tripleBracketQuotToPairBracketQuot`,
  `LieAlgebra.pairBracketQuotToTripleQuotBracket`: concrete linear maps in the 8-term triple
  exact sequence.
* `LieAlgebra.exact_tripleQuotMap_tripleDelta_three`,
  `LieAlgebra.exact_tripleDelta_tripleMultiplierToPairMultiplier`,
  `LieAlgebra.exact_tripleMultiplierToPairMultiplier_tripleQuotMultiplierMap`,
  `LieAlgebra.exact_tripleQuotMultiplierMap_triplePairMultiplierToBracketQuot`,
  `LieAlgebra.exact_triplePairMultiplierToBracketQuot_tripleBracketQuotToPairBracketQuot`,
  `LieAlgebra.exact_tripleBracketQuotToPairBracketQuot_pairBracketQuotToTripleQuotBracket`,
  `LieAlgebra.pairBracketQuotToTripleQuotBracket_surjective`: step-by-step exactness of the
  concrete 8-term triple sequence.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL uL'

open CategoryTheory Limits ZeroObject

namespace LieAlgebra

section Surjectivity

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- For every `m : ℕ`, `pairChainSubmodule R L N (m + 1)` is spanned by decomposable
`(m + 1)`-wedges whose leading entry lies in `N`. -/
theorem pairChainSubmodule_succ_eq_span (N : LieIdeal R L) (m : ℕ) :
    pairChainSubmodule R L N (m + 1) =
      Submodule.span R
        {w | ∃ (y : N) (v : Fin m → L),
          w = exteriorPower.ιMulti R (m + 1) (Fin.cons y.val v)} := by
  set S : Submodule R (⋀[R]^(m + 1) L) :=
    Submodule.span R
      {w | ∃ (y : N) (v : Fin m → L), w = exteriorPower.ιMulti R (m + 1) (Fin.cons y.val v)}
  refine le_antisymm ?_ ?_
  · set Q := (⋀[R]^(m + 1) L) ⧸ S
    have hkill_coord : ∀ (v : Fin (m + 1) → L) (i : Fin (m + 1)) (z : L), z ∈ N →
        S.mkQ (exteriorPower.ιMulti R (m + 1) (Function.update v i z)) = 0 := by
      intro v i z hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      by_cases hi : i = 0
      · subst hi
        have hcons : Function.update v 0 z = Fin.cons z (Fin.tail v) := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp
          · intro k; rfl
        rw [hcons]
        exact Submodule.subset_span ⟨⟨z, hz⟩, Fin.tail v, rfl⟩
      · have hswap : Function.update v i z =
            (Function.update v i z ∘ Equiv.swap 0 i) ∘ Equiv.swap 0 i := by
          ext j; simp
        rw [hswap, AlternatingMap.map_swap _ _ (Ne.symm hi)]
        refine S.neg_mem ?_
        have hcons : (Function.update v i z ∘ Equiv.swap 0 i) =
            Fin.cons z (Fin.tail (Function.update v i z ∘ Equiv.swap 0 i)) := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp
          · intro k; rfl
        rw [hcons]
        exact Submodule.subset_span ⟨⟨z, hz⟩, _, rfl⟩
    have hcongr_fin : ∀ (n : ℕ) (hn : n ≤ m + 1) (u v : Fin (m + 1) → L),
        (∀ i : Fin (m + 1), i.val < n → N.mkQ (u i) = N.mkQ (v i)) →
        (∀ i : Fin (m + 1), n ≤ i.val → u i = v i) →
        S.mkQ (exteriorPower.ιMulti R (m + 1) u) = S.mkQ (exteriorPower.ιMulti R (m + 1) v) := by
      intro n
      induction n with
      | zero =>
        intro _ u v _ hge
        have huv : u = v := funext fun i ↦ hge i (Nat.zero_le _)
        rw [huv]
      | succ k ih =>
        intro hk u v hlt hge
        let ik : Fin (m + 1) := ⟨k, hk⟩
        let u' : Fin (m + 1) → L := Function.update u ik (v ik)
        have h1 : S.mkQ (exteriorPower.ιMulti R (m + 1) u') =
            S.mkQ (exteriorPower.ιMulti R (m + 1) v) := by
          refine ih (Nat.le_of_lt hk) u' v ?_ ?_
          · intro i hi
            have hne : i ≠ ik := Fin.ne_of_val_ne (Nat.ne_of_lt hi)
            simpa [u', hne] using hlt i (Nat.lt_trans hi (Nat.lt_succ_self k))
          · intro i hi
            rcases eq_or_lt_of_le hi with hEq | hGt
            · have hik : i = ik := Fin.ext hEq.symm
              subst hik
              simp [u']
            · have hne : i ≠ ik := Fin.ne_of_val_ne (Nat.ne_of_gt hGt)
              simpa [u', hne] using hge i hGt
        have hmem : u ik - v ik ∈ N := by
          rw [← N.mkQ_eq_zero, map_sub, sub_eq_zero]
          exact hlt ik (Nat.lt_succ_self k)
        have hu_split : u = Function.update u' ik (v ik + (u ik - v ik)) := by
          ext j
          rcases eq_or_ne j ik with rfl | hj
          · simp [add_sub_cancel]
          · simp [u', hj]
        have hadd : exteriorPower.ιMulti R (m + 1) u =
            exteriorPower.ιMulti R (m + 1) u' +
              exteriorPower.ιMulti R (m + 1) (Function.update u' ik (u ik - v ik)) := by
          conv_lhs => rw [hu_split, AlternatingMap.map_update_add]
          congr 2
          ext j
          rcases eq_or_ne j ik with rfl | hj
          · simp [u']
          · simp [u', hj]
        rw [hadd, map_add, hkill_coord u' ik (u ik - v ik) hmem, add_zero, h1]
    have hcongr : ∀ u v : Fin (m + 1) → L, (∀ i, N.mkQ (u i) = N.mkQ (v i)) →
        S.mkQ (exteriorPower.ιMulti R (m + 1) u) = S.mkQ (exteriorPower.ιMulti R (m + 1) v) :=
      fun u v h ↦ hcongr_fin (m + 1) le_rfl u v
        (fun i _ ↦ h i) (fun i hi ↦ absurd i.isLt (Nat.not_lt.mpr hi))
    let s : (L ⧸ N) → L := Function.surjInv N.surjective_mkQ
    have hs : ∀ q, N.mkQ (s q) = q := Function.surjInv_eq N.surjective_mkQ
    let altBar : (L ⧸ N) [⋀^Fin (m + 1)]→ₗ[R] Q :=
      { toFun := fun v ↦ S.mkQ (exteriorPower.ιMulti R (m + 1) (s ∘ v))
        map_update_add' := fun v i a b ↦ by
          have h1 : S.mkQ (exteriorPower.ιMulti R (m + 1) (s ∘ Function.update v i (a + b))) =
              S.mkQ (exteriorPower.ιMulti R (m + 1) (Function.update (s ∘ v) i (s a + s b))) := by
            refine hcongr _ _ fun j ↦ ?_
            rcases eq_or_ne j i with rfl | hj
            · simp [hs, map_add]
            · simp [hj]
          have h2 : S.mkQ (exteriorPower.ιMulti R (m + 1) (Function.update (s ∘ v) i (s a))) =
              S.mkQ (exteriorPower.ιMulti R (m + 1) (s ∘ Function.update v i a)) := by
            refine hcongr _ _ fun j ↦ ?_
            rcases eq_or_ne j i with rfl | hj
            · simp [hs]
            · simp [hj]
          have h3 : S.mkQ (exteriorPower.ιMulti R (m + 1) (Function.update (s ∘ v) i (s b))) =
              S.mkQ (exteriorPower.ιMulti R (m + 1) (s ∘ Function.update v i b)) := by
            refine hcongr _ _ fun j ↦ ?_
            rcases eq_or_ne j i with rfl | hj
            · simp [hs]
            · simp [hj]
          rw [h1, AlternatingMap.map_update_add, map_add, h2, h3]
        map_update_smul' := fun v i r a ↦ by
          have h1 : S.mkQ (exteriorPower.ιMulti R (m + 1) (s ∘ Function.update v i (r • a))) =
              S.mkQ (exteriorPower.ιMulti R (m + 1) (Function.update (s ∘ v) i (r • s a))) := by
            refine hcongr _ _ fun j ↦ ?_
            rcases eq_or_ne j i with rfl | hj
            · simp [hs, map_smul]
            · simp [hj]
          have h2 : S.mkQ (exteriorPower.ιMulti R (m + 1) (Function.update (s ∘ v) i (s a))) =
              S.mkQ (exteriorPower.ιMulti R (m + 1) (s ∘ Function.update v i a)) := by
            refine hcongr _ _ fun j ↦ ?_
            rcases eq_or_ne j i with rfl | hj
            · simp [hs]
            · simp [hj]
          rw [h1, AlternatingMap.map_update_smul, map_smul, h2]; rfl
        map_eq_zero_of_eq' := fun v i j hv hij ↦ by
          have hsv : (s ∘ v) i = (s ∘ v) j := congrArg s hv
          rw [(exteriorPower.ιMulti R (m + 1)).map_eq_zero_of_eq _ hsv hij, map_zero] }
    let ψ : ⋀[R]^(m + 1) (L ⧸ N) →ₗ[R] Q := exteriorPower.alternatingMapLinearEquiv altBar
    have hcomp : ψ.comp (exteriorPower.map (m + 1) N.mkQ.toLinearMap) = S.mkQ := by
      refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.map_apply_ιMulti, ψ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        altBar, AlternatingMap.coe_mk, LieHom.coe_toLinearMap]
      exact hcongr _ _ fun i ↦ hs _
    intro w hw
    rw [mem_pairChainSubmodule_iff] at hw
    exact (Submodule.Quotient.mk_eq_zero S).mp <| by
      change S.mkQ w = 0
      rw [← hcomp, LinearMap.comp_apply, hw, map_zero]
  · rw [Submodule.span_le]
    rintro _ ⟨y, v, rfl⟩
    rw [SetLike.mem_coe, mem_pairChainSubmodule_iff, exteriorPower.map_apply_ιMulti]
    have h0 : (N.mkQ.toLinearMap ∘ Fin.cons y.val v) 0 = 0 := by simp [N.mkQ_eq_zero.mpr y.property]
    exact (exteriorPower.ιMulti R (m + 1)).map_coord_zero 0 h0

/-- For any surjective Lie homomorphism `f : L →ₗ⁅R⁆ L'` and ideal `N' = N.map f`,
`pairChainSubmoduleMap f hN.le n` is surjective in every degree `n : ℕ`. -/
theorem pairChainSubmoduleMap_surjective {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f) {N : LieIdeal R L} {N' : LieIdeal R L'}
    (hN : N.map f = N') (n : ℕ) :
    Function.Surjective (pairChainSubmoduleMap f hN.le n) := by
  classical
  cases n with
  | zero =>
    intro w'
    have hsub : Subsingleton (pairChainSubmodule R L' N' 0) := by
      rw [pairChainSubmodule_zero_eq_bot]; infer_instance
    refine ⟨0, hsub.elim _ _⟩
  | succ m =>
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨w', hw'⟩ _
    rw [pairChainSubmodule_succ_eq_span R L' N' m] at hw'
    have hgen : ∀ u ∈
        ({w | ∃ (y' : N') (v' : Fin m → L'),
          w = exteriorPower.ιMulti R (m + 1) (Fin.cons y'.val v')} : Set (⋀[R]^(m + 1) L')),
        u ∈ Submodule.map (pairChainSubmodule R L' N' (m + 1)).subtype
          (LinearMap.range (pairChainSubmoduleMap f hN.le (m + 1))) := by
      rintro _ ⟨⟨y', hy'⟩, v', rfl⟩
      rw [← hN, ← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective hf,
        Submodule.mem_map] at hy'
      obtain ⟨y, hy, rfl⟩ := hy'
      let v : Fin m → L := fun i ↦ (hf (v' i)).choose
      have hv : ∀ i, f (v i) = v' i := fun i ↦ (hf (v' i)).choose_spec
      have hmem : exteriorPower.ιMulti R (m + 1) (Fin.cons y v) ∈
          pairChainSubmodule R L N (m + 1) := by
        rw [pairChainSubmodule_succ_eq_span R L N m]
        exact Submodule.subset_span ⟨⟨y, hy⟩, v, rfl⟩
      have hmem' : exteriorPower.ιMulti R (m + 1) (Fin.cons (f y) v') ∈
          pairChainSubmodule R L' N' (m + 1) := by
        rw [pairChainSubmodule_succ_eq_span R L' N' m]
        exact Submodule.subset_span ⟨⟨f y, hN ▸ LieIdeal.mem_map hy⟩, v', rfl⟩
      refine ⟨⟨exteriorPower.ιMulti R (m + 1) (Fin.cons (f y) v'), hmem'⟩,
        ⟨⟨exteriorPower.ιMulti R (m + 1) (Fin.cons y v), hmem⟩, Subtype.ext ?_⟩, rfl⟩
      rw [coe_pairChainSubmoduleMap, exteriorPower.map_apply_ιMulti]
      dsimp only
      congr 1
      ext i
      refine Fin.cases rfl (fun k ↦ by simp [hv k]) i
    obtain ⟨u, hu, hu_eq⟩ := (Submodule.span_le.mpr hgen) hw'
    obtain ⟨w, hw, rfl⟩ := hu
    exact ⟨w, Subtype.ext hu_eq⟩

end Surjectivity

section TripleExactSequence

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (I J : LieIdeal R L)

/-- The canonical quotient chain map `K_•(L, J) ⟶ K_•(L ⧸ I, (I + J)/I)`. -/
@[expose] noncomputable def tripleQuotMap :
    pairChainComplex R L J ⟶ pairChainComplex R (L ⧸ I) (J.map I.mkQ) :=
  pairChainComplexMap I.mkQ (le_refl (J.map I.mkQ))

/-- Definitional unfolding of `tripleQuotMap`. -/
theorem tripleQuotMap_def :
    tripleQuotMap R L I J = pairChainComplexMap I.mkQ (le_refl (J.map I.mkQ)) := by
  rfl

/-- The short complex of chain complexes
`K_•(L, I, J) ⟶ K_•(L, J) ⟶ K_•(L ⧸ I, (I + J)/I)`. -/
@[expose] noncomputable def tripleShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max uR uL} R) ℕ) :=
  ShortComplex.mk (tripleChainComplexIncl R L I J) (tripleQuotMap R L I J) <| by
    ext n : 1
    rw [HomologicalComplex.comp_f, tripleChainComplexIncl_f, tripleQuotMap, pairChainComplexMap_f,
      HomologicalComplex.zero_f]
    refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ ?_
    change pairChainSubmoduleMap I.mkQ (le_refl (J.map I.mkQ)) n
      (Submodule.inclusion (inf_le_right :
        tripleChainSubmodule R L I J n ≤ pairChainSubmodule R L J n) w) = 0
    apply Subtype.ext
    rw [coe_pairChainSubmoduleMap, ZeroMemClass.coe_zero]
    change exteriorPower.map n I.mkQ.toLinearMap w.val = 0
    exact (mem_tripleChainSubmodule_iff.mp w.property).1

/-- First object of `tripleShortComplex R L I J`. -/
@[simp]
theorem tripleShortComplex_X₁ :
    (tripleShortComplex R L I J).X₁ = tripleChainComplex R L I J := by
  rfl

/-- Second object of `tripleShortComplex R L I J`. -/
@[simp]
theorem tripleShortComplex_X₂ :
    (tripleShortComplex R L I J).X₂ = pairChainComplex R L J := by
  rfl

/-- Third object of `tripleShortComplex R L I J`. -/
@[simp]
theorem tripleShortComplex_X₃ :
    (tripleShortComplex R L I J).X₃ = pairChainComplex R (L ⧸ I) (J.map I.mkQ) := by
  rfl

/-- Left morphism of `tripleShortComplex R L I J`. -/
@[simp]
theorem tripleShortComplex_f :
    (tripleShortComplex R L I J).f = tripleChainComplexIncl R L I J := by
  rfl

/-- Right morphism of `tripleShortComplex R L I J`. -/
@[simp]
theorem tripleShortComplex_g :
    (tripleShortComplex R L I J).g = tripleQuotMap R L I J := by
  rfl

/-- The short complex `0 ⟶ K_•(L, I, J) ⟶ K_•(L, J) ⟶ K_•(L ⧸ I, (I + J)/I) ⟶ 0` is short
exact over any commutative ring `R`. -/
theorem tripleShortComplex_shortExact : (tripleShortComplex R L I J).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · rw [ShortComplex.map_g, ShortComplex.map_f, HomologicalComplex.eval_map,
      HomologicalComplex.eval_map, tripleShortComplex_f, tripleShortComplex_g,
      tripleChainComplexIncl_f, tripleQuotMap, pairChainComplexMap_f]
    change Function.Exact
      (Submodule.inclusion (inf_le_right :
        tripleChainSubmodule R L I J n ≤ pairChainSubmodule R L J n))
      (pairChainSubmoduleMap I.mkQ (le_refl (J.map I.mkQ)) n)
    intro ⟨w, hw⟩
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero, coe_pairChainSubmoduleMap]
    constructor
    · intro hwI
      exact ⟨⟨w, mem_tripleChainSubmodule_iff.mpr ⟨hwI, mem_pairChainSubmodule_iff.mp hw⟩⟩, rfl⟩
    · rintro ⟨x, hx⟩
      have hxw : x.val = w := congrArg Subtype.val hx
      dsimp only
      rw [← hxw]
      exact (mem_tripleChainSubmodule_iff.mp x.property).1
  · rw [ShortComplex.map_f, HomologicalComplex.eval_map, tripleShortComplex_f,
      tripleChainComplexIncl_f]
    change Function.Injective (Submodule.inclusion (inf_le_right :
      tripleChainSubmodule R L I J n ≤ pairChainSubmodule R L J n))
    exact Submodule.inclusion_injective _
  · rw [ShortComplex.map_g, HomologicalComplex.eval_map, tripleShortComplex_g,
      tripleQuotMap, pairChainComplexMap_f]
    change Function.Surjective (pairChainSubmoduleMap I.mkQ (le_refl (J.map I.mkQ)) n)
    exact pairChainSubmoduleMap_surjective R L I.surjective_mkQ rfl n

/-- Connecting morphism `Hₙ₊₁(L ⧸ I, (I + J)/I) ⟶ Hₙ(K_•(L, I, J))` of
`tripleShortComplex R L I J`. -/
noncomputable def tripleDelta (n : ℕ) :
    pairHomology R (L ⧸ I) (J.map I.mkQ) (n + 1) ⟶ tripleHomology R L I J n :=
  (tripleShortComplex_shortExact R L I J).δ (n + 1) n (by simp)

/-- Definitional unfolding of `tripleDelta`. -/
theorem tripleDelta_def (n : ℕ) :
    tripleDelta R L I J n = (tripleShortComplex_shortExact R L I J).δ (n + 1) n (by simp) := by
  rfl

/-- The 8-term long exact sequence of a triple `(L, I, J)`:
`H₃(L, J) → H₃(L ⧸ I, (I + J)/I) → M(L, I, J) → M(L, J) → M(L ⧸ I, (I + J)/I) →`
`H₁(K_•(L, I, J)) → H₁(K_•(L, J)) → H₁(K_•(L ⧸ I, (I + J)/I)) → 0`. -/
noncomputable def tripleLongExactSequence :
    ComposableArrows (ModuleCat.{max uR uL} R) 8 :=
  ComposableArrows.precomp
    (ComposableArrows.precomp
      (ComposableArrows.precomp
        (ComposableArrows.precomp
          (ComposableArrows.precomp
            (ComposableArrows.precomp
              (ComposableArrows.precomp
                (ComposableArrows.mk₁ (0 : pairHomology R (L ⧸ I) (J.map I.mkQ) 1 ⟶ 0))
                (HomologicalComplex.homologyMap (tripleQuotMap R L I J) 1))
              (HomologicalComplex.homologyMap (tripleChainComplexIncl R L I J) 1))
            (tripleDelta R L I J 1))
          (HomologicalComplex.homologyMap (tripleQuotMap R L I J) 2))
        (HomologicalComplex.homologyMap (tripleChainComplexIncl R L I J) 2))
      (tripleDelta R L I J 2))
    (HomologicalComplex.homologyMap (tripleQuotMap R L I J) 3)

/-- Exactness of `LieAlgebra.tripleLongExactSequence`. -/
theorem tripleLongExactSequence_exact : (tripleLongExactSequence R L I J).Exact := by
  have hS := tripleShortComplex_shortExact R L I J
  have h3 := (hS.homology_exact₃ 3 2 (by simp)).exact_toComposableArrows
  have h1_32 := (hS.homology_exact₁ 3 2 (by simp)).exact_toComposableArrows
  have h2_2 := (hS.homology_exact₂ 2).exact_toComposableArrows
  have h3_21 := (hS.homology_exact₃ 2 1 (by simp)).exact_toComposableArrows
  have h1_21 := (hS.homology_exact₁ 2 1 (by simp)).exact_toComposableArrows
  have h2_1 := (hS.homology_exact₂ 1).exact_toComposableArrows
  have hepi : Epi (HomologicalComplex.homologyMap (tripleQuotMap R L I J) 1) :=
    (hS.homology_exact₃ 1 0 (by simp)).epi_f ((isZero_tripleHomology_zero R L I J).eq_of_tgt _ _)
  have h0 : (ComposableArrows.mk₂ (HomologicalComplex.homologyMap (tripleQuotMap R L I J) 1)
      (0 : pairHomology R (L ⧸ I) (J.map I.mkQ) 1 ⟶ 0)).Exact :=
    ((ShortComplex.mk _ (0 : pairHomology R (L ⧸ I) (J.map I.mkQ) 1 ⟶ 0) comp_zero).exact_iff_epi
      rfl).mpr hepi |>.exact_toComposableArrows
  exact ComposableArrows.exact_of_δ₀ h3
    (ComposableArrows.exact_of_δ₀ h1_32
      (ComposableArrows.exact_of_δ₀ h2_2
        (ComposableArrows.exact_of_δ₀ h3_21
          (ComposableArrows.exact_of_δ₀ h1_21
            (ComposableArrows.exact_of_δ₀ h2_1 h0)))))

/-- Canonical third-isomorphism identification
`(J.map I.mkQ) ⧸ [L ⧸ I, J.map I.mkQ] ≃ₗ[R] (I ⊔ J) ⧸ (I ⊔ ⁅⊤, J⁆)`. -/
noncomputable def quotMapBracketEquiv :
    (↥(J.map I.mkQ).toSubmodule ⧸
        (⁅(⊤ : LieIdeal R (L ⧸ I)), J.map I.mkQ⁆.toSubmodule.comap
          (J.map I.mkQ).toSubmodule.subtype)) ≃ₗ[R]
      (↥(I ⊔ J).toSubmodule ⧸
        ((I ⊔ ⁅(⊤ : LieIdeal R L), J⁆).toSubmodule.comap (I ⊔ J).toSubmodule.subtype)) := by
  let f : (I ⊔ J).toSubmodule →ₗ[R] (J.map I.mkQ).toSubmodule :=
    (I.mkQ.toLinearMap.comp (I ⊔ J).toSubmodule.subtype).codRestrict
      (J.map I.mkQ).toSubmodule fun ⟨x, hx⟩ ↦ by
        rw [LinearMap.comp_apply, Submodule.coe_subtype, LieHom.coe_toLinearMap]
        rw [LieSubmodule.mem_toSubmodule, LieSubmodule.mem_sup] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        rw [map_add, I.mkQ_eq_zero.mpr ha, zero_add]
        exact LieIdeal.mem_map hb
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [LieSubmodule.mem_toSubmodule, ← LieSubmodule.mem_toSubmodule,
      LieIdeal.coe_map_of_surjective I.surjective_mkQ, Submodule.mem_map] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨⟨b, LieSubmodule.mem_sup_right hb⟩, Subtype.ext rfl⟩
  let S₁ : Submodule R (I ⊔ J).toSubmodule :=
    (I ⊔ ⁅(⊤ : LieIdeal R L), J⁆).toSubmodule.comap (I ⊔ J).toSubmodule.subtype
  let S₂ : Submodule R (J.map I.mkQ).toSubmodule :=
    ⁅(⊤ : LieIdeal R (L ⧸ I)), J.map I.mkQ⁆.toSubmodule.comap (J.map I.mkQ).toSubmodule.subtype
  have hcomap : S₂.comap f = S₁ := by
    ext ⟨x, hx⟩
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_subtype, LieSubmodule.mem_toSubmodule, LieSubmodule.mem_toSubmodule]
    have htop : (⊤ : LieIdeal R L).map I.mkQ = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ let ⟨a, ha⟩ := I.surjective_mkQ y; ha ▸ LieIdeal.mem_map trivial
    have hbr : ⁅(⊤ : LieIdeal R (L ⧸ I)), J.map I.mkQ⁆ =
        (⁅(⊤ : LieIdeal R L), J⁆).map I.mkQ := by
      rw [← htop, ← LieIdeal.map_bracket_eq I.mkQ I.surjective_mkQ]
    change I.mkQ x ∈ ⁅(⊤ : LieIdeal R (L ⧸ I)), J.map I.mkQ⁆ ↔
      x ∈ I ⊔ ⁅(⊤ : LieIdeal R L), J⁆
    rw [hbr, ← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective I.surjective_mkQ,
      Submodule.mem_map]
    constructor
    · rintro ⟨d, hd, hdx⟩
      have hdiff : x - d ∈ I := by
        change I.mkQ d = I.mkQ x at hdx
        rw [← I.mkQ_eq_zero, map_sub, hdx, sub_self]
      simpa [sub_add_cancel] using add_mem (LieSubmodule.mem_sup_left hdiff)
        (LieSubmodule.mem_sup_right hd)
    · intro hx'
      rw [LieSubmodule.mem_sup] at hx'
      obtain ⟨a, ha, b, hb, rfl⟩ := hx'
      exact ⟨b, hb, by rw [map_add, I.mkQ_eq_zero.mpr ha, zero_add]; rfl⟩
  let g : ↥(I ⊔ J).toSubmodule →ₗ[R] (↥(J.map I.mkQ).toSubmodule ⧸ S₂) := S₂.mkQ.comp f
  have hg_surj : Function.Surjective g := (Submodule.mkQ_surjective S₂).comp hf_surj
  have hker_g : LinearMap.ker g = S₁ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← Submodule.mem_comap, hcomap]
  exact ((Submodule.quotEquivOfEq _ _ hker_g.symm).trans
    (g.quotKerEquivOfSurjective hg_surj)).symm

end TripleExactSequence

section ConcreteTripleSequence

section CommRingConcrete

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (I J : LieIdeal R L)

/-- Natural linear map `TripleMultiplier R L I J →ₗ[R] PairMultiplier R L J` induced by
`tripleChainComplexIncl`. -/
noncomputable def tripleMultiplierToPairMultiplier :
    TripleMultiplier R L I J →ₗ[R] PairMultiplier R L J :=
  (HomologicalComplex.homologyMap (tripleChainComplexIncl R L I J) 2).hom

/-- Natural linear map `PairMultiplier R L J →ₗ[R] PairMultiplier R (L ⧸ I) (J.map I.mkQ)`
induced by `tripleQuotMap`. -/
noncomputable def tripleQuotMultiplierMap :
    PairMultiplier R L J →ₗ[R] PairMultiplier R (L ⧸ I) (J.map I.mkQ) :=
  (HomologicalComplex.homologyMap (tripleQuotMap R L I J) 2).hom

/-- Natural linear map
`(I ∩ J) ⧸ ([L, I ∩ J] + [I, J]) →ₗ[R] J ⧸ [L, J]` induced by the inclusion `I ∩ J ↪ J`. -/
noncomputable def tripleBracketQuotToPairBracketQuot :
    ↥(I ⊓ J) ⧸
        ((⁅(⊤ : LieIdeal R L), I ⊓ J⁆ ⊔ ⁅I, J⁆).toSubmodule.comap
          (I ⊓ J).toSubmodule.subtype) →ₗ[R]
      ↥J ⧸ (⁅(⊤ : LieIdeal R L), J⁆.toSubmodule.comap J.toSubmodule.subtype) :=
  Submodule.mapQ _ _ (Submodule.inclusion (inf_le_right : (I ⊓ J).toSubmodule ≤ J.toSubmodule)) <|
    fun z hz ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule] at hz
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion,
        LieSubmodule.mem_toSubmodule]
      have hsup : ⁅(⊤ : LieIdeal R L), I ⊓ J⁆ ⊔ ⁅I, J⁆ ≤ ⁅(⊤ : LieIdeal R L), J⁆ :=
        sup_le (LieSubmodule.mono_lie_right _ inf_le_right) (LieSubmodule.mono_lie_left _ le_top)
      exact hsup hz

/-- Evaluation of `tripleBracketQuotToPairBracketQuot` on a quotient class in
`(I ∩ J) ⧸ ([L, I ∩ J] + [I, J])`. -/
theorem tripleBracketQuotToPairBracketQuot_mk (z : ↥(I ⊓ J)) :
    tripleBracketQuotToPairBracketQuot R L I J (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.val, z.property.2⟩ := by
  rfl

/-- Natural linear map `J ⧸ [L, J] →ₗ[R] (I + J) ⧸ (I + [L, J])` induced by inclusion
`J ↪ I + J`. -/
noncomputable def pairBracketQuotToTripleQuotBracket :
    ↥J ⧸ (⁅(⊤ : LieIdeal R L), J⁆.toSubmodule.comap J.toSubmodule.subtype) →ₗ[R]
      ↥(I ⊔ J).toSubmodule ⧸
        ((I ⊔ ⁅(⊤ : LieIdeal R L), J⁆).toSubmodule.comap (I ⊔ J).toSubmodule.subtype) :=
  Submodule.mapQ _ _ (Submodule.inclusion (le_sup_right : J.toSubmodule ≤ (I ⊔ J).toSubmodule)) <|
    fun j hj ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule] at hj
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion,
        LieSubmodule.mem_toSubmodule]
      exact LieSubmodule.mem_sup_right hj

/-- Evaluation of `pairBracketQuotToTripleQuotBracket` on a quotient class in `J ⧸ [L, J]`. -/
@[simp]
theorem pairBracketQuotToTripleQuotBracket_mk (j : J) :
    pairBracketQuotToTripleQuotBracket R L I J (Submodule.Quotient.mk j) =
      Submodule.Quotient.mk ⟨j.val, LieSubmodule.mem_sup_right j.property⟩ := by
  rfl

/-- Exactness at `H₃(L ⧸ I, (I + J)/I)` in the concrete triple exact sequence. -/
theorem exact_tripleQuotMap_tripleDelta_three :
    Function.Exact (HomologicalComplex.homologyMap (tripleQuotMap R L I J) 3).hom
      (tripleDelta R L I J 2).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortComplex_shortExact R L I J).homology_exact₃ 3 2 (by simp))

/-- Exactness at `TripleMultiplier R L I J` in the concrete triple exact sequence. -/
theorem exact_tripleDelta_tripleMultiplierToPairMultiplier :
    Function.Exact (tripleDelta R L I J 2).hom
      (tripleMultiplierToPairMultiplier R L I J) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortComplex_shortExact R L I J).homology_exact₁ 3 2 (by simp))

/-- Exactness at `PairMultiplier R L J` in the concrete triple exact sequence. -/
theorem exact_tripleMultiplierToPairMultiplier_tripleQuotMultiplierMap :
    Function.Exact (tripleMultiplierToPairMultiplier R L I J)
      (tripleQuotMultiplierMap R L I J) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortComplex_shortExact R L I J).homology_exact₂ 2)

/-- Exactness at `J ⧸ [L, J]` in the concrete triple exact sequence:
`(I ∩ J) ⧸ ([L, I ∩ J] + [I, J]) ⟶ J ⧸ [L, J] ⟶ (I + J) ⧸ (I + [L, J])`. -/
theorem exact_tripleBracketQuotToPairBracketQuot_pairBracketQuotToTripleQuotBracket :
    Function.Exact (tripleBracketQuotToPairBracketQuot R L I J)
      (pairBracketQuotToTripleQuotBracket R L I J) := by
  intro q
  obtain ⟨j, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [pairBracketQuotToTripleQuotBracket_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule,
    LieSubmodule.mem_sup]
  constructor
  · rintro ⟨a, ha, d, hd, had⟩
    have hdJ : d ∈ J := by
      have hle : ⁅(⊤ : LieIdeal R L), J⁆ ≤ J := LieSubmodule.lie_le_right _ _
      exact hle hd
    have ha_eq : a = j.val - d := eq_sub_of_add_eq had
    have haJ : a ∈ J := ha_eq ▸ J.sub_mem j.property hdJ
    refine ⟨Submodule.Quotient.mk ⟨a, ⟨ha, haJ⟩⟩, ?_⟩
    rw [tripleBracketQuotToPairBracketQuot_mk, Submodule.Quotient.eq,
      Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule]
    have hdiff : (⟨a, haJ⟩ : J) - j = ⟨-d, J.neg_mem hdJ⟩ := Subtype.ext (by
      change a - j.val = -d; rw [ha_eq]; abel)
    rw [hdiff]
    exact ⁅(⊤ : LieIdeal R L), J⁆.neg_mem hd
  · rintro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [tripleBracketQuotToPairBracketQuot_mk, Submodule.Quotient.eq,
      Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule] at hu
    refine ⟨z.val, z.property.1, j.val - z.val, ?_, by abel⟩
    have hneg : -(z.val - j.val) = j.val - z.val := by abel
    rw [← hneg]
    exact ⁅(⊤ : LieIdeal R L), J⁆.neg_mem hu

/-- `pairBracketQuotToTripleQuotBracket` is surjective onto `(I + J) ⧸ (I + [L, J])`. -/
theorem pairBracketQuotToTripleQuotBracket_surjective :
    Function.Surjective (pairBracketQuotToTripleQuotBracket R L I J) := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LieSubmodule.mem_toSubmodule, LieSubmodule.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  refine ⟨Submodule.Quotient.mk ⟨b, hb⟩, ?_⟩
  rw [pairBracketQuotToTripleQuotBracket_mk, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule]
  have hdiff : (⟨b, LieSubmodule.mem_sup_right hb⟩ : ↥(I ⊔ J).toSubmodule) -
      ⟨a + b, Submodule.add_mem _ (LieSubmodule.mem_sup_left ha)
        (LieSubmodule.mem_sup_right hb)⟩ =
      ⟨-a, LieSubmodule.mem_sup_left (I.neg_mem ha)⟩ :=
    Subtype.ext (by change b - (a + b) = -a; abel)
  rw [hdiff]
  exact LieSubmodule.mem_sup_left (I.neg_mem ha)

end CommRingConcrete

section FieldConcrete

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]
  (I J : LieIdeal k L)

/-- Concrete connecting homomorphism
`PairMultiplier k (L ⧸ I) (J.map I.mkQ) →ₗ[k] (I ∩ J) ⧸ ([L, I ∩ J] + [I, J])` in the 8-term
triple exact sequence over a field `k`. -/
noncomputable def triplePairMultiplierToBracketQuot :
    PairMultiplier k (L ⧸ I) (J.map I.mkQ) →ₗ[k]
      ↥(I ⊓ J) ⧸
        ((⁅(⊤ : LieIdeal k L), I ⊓ J⁆ ⊔ ⁅I, J⁆).toSubmodule.comap
          (I ⊓ J).toSubmodule.subtype) :=
  (tripleHomologyOneEquivOfField k L I J).toLinearMap.comp (tripleDelta k L I J 1).hom

/-- Exactness at `PairMultiplier k (L ⧸ I) (J.map I.mkQ)` in the concrete triple exact sequence:
`PairMultiplier k L J ⟶ PairMultiplier k (L ⧸ I) (J.map I.mkQ) ⟶ (I ∩ J) ⧸ ([L, I ∩ J] + [I, J])`.
-/
theorem exact_tripleQuotMultiplierMap_triplePairMultiplierToBracketQuot :
    Function.Exact (tripleQuotMultiplierMap k L I J)
      (triplePairMultiplierToBracketQuot k L I J) := by
  have hex : Function.Exact (tripleQuotMultiplierMap k L I J) (tripleDelta k L I J 1).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((tripleShortComplex_shortExact k L I J).homology_exact₃ 2 1 (by simp))
  exact (Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := LinearEquiv.refl k _) (e₂ := LinearEquiv.refl k _)
    (e₃ := tripleHomologyOneEquivOfField k L I J) rfl
    (by ext x; simp [triplePairMultiplierToBracketQuot]) hex)

/-- Exactness at `(I ∩ J) ⧸ ([L, I ∩ J] + [I, J])` in the concrete triple exact sequence:
`PairMultiplier k (L ⧸ I) (J.map I.mkQ) ⟶ (I ∩ J) ⧸ ([L, I ∩ J] + [I, J]) ⟶ J ⧸ [L, J]`. -/
theorem exact_triplePairMultiplierToBracketQuot_tripleBracketQuotToPairBracketQuot :
    Function.Exact (triplePairMultiplierToBracketQuot k L I J)
      (tripleBracketQuotToPairBracketQuot k L I J) := by
  have hex : Function.Exact (tripleDelta k L I J 1).hom
      (HomologicalComplex.homologyMap (tripleChainComplexIncl k L I J) 1).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((tripleShortComplex_shortExact k L I J).homology_exact₁ 2 1 (by simp))
  have hsq :
      (tripleBracketQuotToPairBracketQuot k L I J).comp
          (tripleHomologyOneEquivOfField k L I J).toLinearMap =
        (pairHomologyOneEquiv k L J).toLinearMap.comp
          (HomologicalComplex.homologyMap (tripleChainComplexIncl k L I J) 1).hom := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c, rfl⟩ := ((ModuleCat.epi_iff_surjective
      ((tripleChainComplex k L I J).homologyπ 1)).mp inferInstance) x
    have hnat := congrArg (· c) (ModuleCat.hom_ext_iff.mp
      ((tripleChainComplex k L I J).homologyπ_naturality (tripleChainComplexIncl k L I J) 1))
    change (HomologicalComplex.homologyMap (tripleChainComplexIncl k L I J) 1)
        ((tripleChainComplex k L I J).homologyπ 1 c) =
      (pairChainComplex k L J).homologyπ 1
        ((HomologicalComplex.cyclesMap (tripleChainComplexIncl k L I J) 1) c) at hnat
    have hcyc : ((pairChainComplex k L J).iCycles 1
          ((HomologicalComplex.cyclesMap (tripleChainComplexIncl k L I J) 1) c)).val =
        ((tripleChainComplex k L I J).iCycles 1 c).val := by
      have hc := congrArg (· c) (ModuleCat.hom_ext_iff.mp
        (HomologicalComplex.cyclesMap_i (tripleChainComplexIncl k L I J) 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, tripleChainComplexIncl_f] at hc
      exact congrArg Subtype.val hc
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      tripleHomologyOneEquivOfField_homologyπ, tripleBracketQuotToPairBracketQuot_mk]
    rw [hnat, pairHomologyOneEquiv_homologyπ]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (congrArg (exteriorPower.oneEquiv k L) hcyc.symm))
  exact Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := LinearEquiv.refl k _) (e₂ := tripleHomologyOneEquivOfField k L I J)
    (e₃ := pairHomologyOneEquiv k L J)
    (by ext z; simp [triplePairMultiplierToBracketQuot]) hsq hex

end FieldConcrete

end ConcreteTripleSequence

end LieAlgebra
