/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.OuterAction
public import PaperLib.Algebra.Lie.SchurMultiplier.Heisenberg

import PaperLib.Algebra.Lie.NilpotentGeneration

/-!
# Stem Lie Algebras, Stem--Abelian Decomposition, and One-Dimensional Derived Ideals

This module develops the direct-sum structure of Lie algebras modulo central abelian summands and
classifies finite-dimensional nilpotent Lie algebras with one-dimensional derived ideal over an
arbitrary field `K`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LieAlgebra.IsStem`: predicate class asserting `center R L ≤ derivedSeries R L 1`.

## Main results

* `PaperLib.LieAlgebra.isStem_iff`: unfolding characterization of `IsStem`.
* `PaperLib.LieAlgebra.isStem_congr`: invariance of stemness under Lie algebra equivalences.
* `PaperLib.LieAlgebra.subsingleton_of_isStem_of_isLieAbelian`: every stem abelian Lie algebra is
  a subsingleton.
* `PaperLib.LieAlgebra.exists_isStem_prod_abelian`: every Lie algebra `L` over a field `K`
  decomposes as `L ≃ₗ⁅K⁆ T × A` into complementary Lie ideals `T` (stem) and `A` (abelian) with
  `center K T` matching `derivedSeries K L 1 ⊓ center K L` and `derivedSeries K T 1` matching
  `derivedSeries K L 1`.
* `PaperLib.LieAlgebra.exists_heisenberg_prod_abelian_of_finrank_derived_eq_one`: every
  `n`-dimensional nilpotent Lie algebra over any field `K` with one-dimensional derived ideal is
  isomorphic to `SymplecticHeisenbergLie K m × AbelianLie (Fin (n - 2 * m - 1) → K)` for some
  `1 ≤ m` with `2 * m + 1 ≤ n`.

## References

* R. K. Amayo and I. Stewart, *Infinite-dimensional Lie algebras*, Noordhoff International
  Publishing, Leyden, 1974. `doi:10.1007/978-94-010-2305-4`
* R. Baer, *Groups with Abelian Central Quotient Group*, Trans. Amer. Math. Soc. 44 (1938),
  no. 3, 357–386. `doi:10.1090/s0002-9947-1938-1501972-1`
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Elements of Mathematics,
  Springer-Verlag, Berlin, 1998. `ISBN 3-540-64242-0`
* J. Patera, R. T. Sharp, P. Winternitz, and H. Zassenhaus, *Invariants of real low dimension
  Lie algebras*, J. Math. Phys. 17 (1976), no. 6, 986–994. `doi:10.1063/1.522992`
-/

public section

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

private lemma derivedSeries_one_eq_lcs_one {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    derivedSeries R L 1 = LieModule.lowerCentralSeries R L L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]

section StemDecomposition

/-- A Lie algebra `L` over `R` is a **stem Lie algebra** if its center is contained in its derived
ideal `derivedSeries R L 1`. -/
class IsStem (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop where
  /-- The center of `L` lies inside the derived ideal `[L, L]`. -/
  center_le_derived : center R L ≤ derivedSeries R L 1

/-- Unfolding equivalence for `PaperLib.LieAlgebra.IsStem`. -/
theorem isStem_iff (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsStem R L ↔ center R L ≤ derivedSeries R L 1 :=
  ⟨fun h ↦ h.center_le_derived, fun h ↦ ⟨h⟩⟩

private lemma map_mem_lcs_one {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') {u : L}
    (hd : u ∈ (LieModule.lowerCentralSeries R L L 1).toSubmodule) :
    e u ∈ (LieModule.lowerCentralSeries R L' L' 1).toSubmodule := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hd ⊢
  induction hd using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, -, b, -, rfl⟩
    rw [e.map_lie]
    exact Submodule.subset_span ⟨e a, LieSubmodule.mem_top _, e b, LieSubmodule.mem_top _, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

private theorem isStem_of_lieEquiv {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (hL : IsStem R L) : IsStem R L' := by
  rw [isStem_iff] at hL ⊢
  intro y hy
  have huZ : e.symm y ∈ center R L := by
    intro x
    apply e.injective
    change e ⁅x, e.symm y⁆ = e 0
    rw [map_zero, e.map_lie, e.apply_symm_apply]
    exact hy (e x)
  have hd : e.symm y ∈ derivedSeries R L 1 := hL huZ
  rw [derivedSeries_one_eq_lcs_one] at hd ⊢
  have hm := map_mem_lcs_one e hd
  rwa [e.apply_symm_apply] at hm

/-- Stemness is preserved by Lie algebra equivalences. -/
theorem isStem_congr {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    IsStem R L ↔ IsStem R L' :=
  ⟨isStem_of_lieEquiv e, isStem_of_lieEquiv e.symm⟩

/-- Every stem abelian Lie algebra is a subsingleton (`0`-dimensional over fields). -/
theorem subsingleton_of_isStem_of_isLieAbelian (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsStem R L] [IsLieAbelian L] :
    Subsingleton L := by
  refine ⟨fun x y ↦ ?_⟩
  have h1 : x - y ∈ center R L := fun z ↦ LieModule.IsTrivial.trivial z (x - y)
  have h2 : x - y ∈ derivedSeries R L 1 := IsStem.center_le_derived h1
  have hbot : derivedSeries R L 1 = ⊥ := by
    rw [derivedSeries_one_eq_lcs_one, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero, LieSubmodule.lie_eq_bot_iff]
    intro a _ b _
    exact LieModule.IsTrivial.trivial a b
  rw [hbot, LieSubmodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

/-- **Stem--abelian direct-sum decomposition**: every Lie algebra `L` over a field `K` decomposes
into complementary Lie ideals `T, A : LieIdeal K L` (`IsCompl T A`, `L ≃ₗ⁅K⁆ T × A`) such that
`T` is a stem Lie algebra, `A` is abelian, `(center K T).toSubmodule.map T.toSubmodule.subtype =
(derivedSeries K L 1 ⊓ center K L).toSubmodule`, `finrank K (center K T) =
finrank K ↥(derivedSeries K L 1 ⊓ center K L)`, and `finrank K (derivedSeries K T 1) =
finrank K (derivedSeries K L 1)`. -/
theorem exists_isStem_prod_abelian (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    ∃ (T A : LieIdeal K L),
      IsCompl T A ∧ IsStem K T ∧ IsLieAbelian A ∧
      Nonempty (L ≃ₗ⁅K⁆ T × A) ∧
      (center K T).toSubmodule.map T.toSubmodule.subtype =
        (derivedSeries K L 1 ⊓ center K L).toSubmodule ∧
      Module.finrank K (center K T) =
        Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) ∧
      Module.finrank K (derivedSeries K T 1) =
        Module.finrank K (derivedSeries K L 1) := by
  -- Step 1: Split `Z(L) = ([L, L] ∩ Z(L)) ⊕ A₀` and extend `[L, L]` to a complement `T` of `A`.
  let Zsub : Submodule K L := (center K L).toSubmodule
  let Dsub : Submodule K L := (derivedSeries K L 1).toSubmodule
  let W₀ : Submodule K Zsub := Dsub.comap Zsub.subtype
  obtain ⟨A₀, hA₀⟩ := Submodule.exists_isCompl W₀
  let Asub : Submodule K L := A₀.map Zsub.subtype
  have hA_le_Z : Asub ≤ Zsub := Submodule.map_subtype_le Zsub A₀
  have hdisj_DA : Disjoint Dsub Asub := by
    rw [Submodule.disjoint_def]
    rintro x hxD ⟨z, hzA, rfl⟩
    have hzW : z ∈ W₀ := hxD
    have hz0 : z = 0 := Submodule.disjoint_def.mp hA₀.disjoint z hzW hzA
    simp [hz0]
  obtain ⟨Tsub, hD_le_T, hCompl⟩ := hdisj_DA.exists_isCompl
  -- Step 2: Upgrade `A` and `T` to Lie ideals and build the direct-product Lie equivalence.
  let A : LieIdeal K L :=
    { toSubmodule := Asub
      lie_mem := fun {x a} ha ↦ by
        have haZ : a ∈ center K L := hA_le_Z ha
        rw [haZ x]
        exact Asub.zero_mem }
  let T : LieIdeal K L :=
    { toSubmodule := Tsub
      lie_mem := fun {x t} _ ↦ by
        refine hD_le_T ?_
        change ⁅x, t⁆ ∈ (derivedSeries K L 1).toSubmodule
        rw [derivedSeries_one_eq_lcs_one, LieSubmodule.mem_toSubmodule,
          LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top t) }
  have hComplLie : IsCompl T A := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxT, hxA⟩ ↦ ?_),
      codisjoint_iff.mpr (top_le_iff.mp fun x _ ↦ ?_)⟩
    · exact Submodule.disjoint_def.mp hCompl.disjoint x hxT hxA
    · have hxSup : x ∈ Tsub ⊔ Asub := hCompl.sup_eq_top ▸ trivial
      rcases Submodule.mem_sup.mp hxSup with ⟨t, ht, a, ha, rfl⟩
      exact add_mem (LieSubmodule.mem_sup_left ht) (LieSubmodule.mem_sup_right ha)
  let prodSub := Tsub.prodEquivOfIsCompl Asub hCompl
  let lieEquiv : (T × A) ≃ₗ⁅K⁆ L :=
    { toFun := fun p ↦ (p.1 : L) + (p.2 : L)
      invFun := fun x ↦
        let q := prodSub.symm x
        (⟨q.1.val, q.1.property⟩, ⟨q.2.val, q.2.property⟩)
      map_add' := fun p q ↦ by
        change ((p.1 : L) + (q.1 : L)) + ((p.2 : L) + (q.2 : L)) =
          ((p.1 : L) + (p.2 : L)) + ((q.1 : L) + (q.2 : L))
        abel
      map_smul' := fun r p ↦ by
        change r • (p.1 : L) + r • (p.2 : L) = r • ((p.1 : L) + (p.2 : L))
        rw [smul_add]
      map_lie' := fun {p q} ↦ by
        change (⁅p.1, q.1⁆ : T).val + (⁅p.2, q.2⁆ : A).val =
          ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆
        have hp2 : (p.2 : L) ∈ center K L := hA_le_Z p.2.property
        have hq2 : (q.2 : L) ∈ center K L := hA_le_Z q.2.property
        have ha_br : (⁅p.2, q.2⁆ : A).val = 0 := hq2 p.2.val
        rw [ha_br, add_zero, add_lie, lie_add, lie_add, hq2 p.1.val, hq2 p.2.val,
          ← lie_skew (p.2 : L), hp2 q.1.val, neg_zero, add_zero, add_zero, add_zero]
        rfl
      left_inv := fun ⟨⟨t, ht⟩, ⟨a, ha⟩⟩ ↦ by
        have h := prodSub.left_inv (⟨t, ht⟩, ⟨a, ha⟩)
        have h1 : (prodSub.symm (t + a)).1.val = t := congrArg (fun z ↦ z.1.val) h
        have h2 : (prodSub.symm (t + a)).2.val = a := congrArg (fun z ↦ z.2.val) h
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      right_inv := fun x ↦ prodSub.right_inv x }
  have hAb : IsLieAbelian A :=
    ⟨fun a b ↦ Subtype.ext ((hA_le_Z b.property) a.val)⟩
  -- Step 3: Identify `[T, T]`, `Z(T)`, stemness of `T`, and the corresponding `finrank`s.
  have hDerived_eq : (derivedSeries K T 1).toSubmodule.map T.toSubmodule.subtype = Dsub := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      rw [derivedSeries_one_eq_lcs_one] at hu
      change u ∈ (LieModule.lowerCentralSeries K T T 1).toSubmodule at hu
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, -, b, -, rfl⟩
        change ⁅(a : L), (b : L)⁆ ∈ (derivedSeries K L 1).toSubmodule
        rw [derivedSeries_one_eq_lcs_one, LieSubmodule.mem_toSubmodule,
          LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | smul r _ _ ha => exact Submodule.smul_mem _ r ha
    · change (derivedSeries K L 1).toSubmodule ≤
        (derivedSeries K T 1).toSubmodule.map T.toSubmodule.subtype
      rw [derivedSeries_one_eq_lcs_one, LieModule.lowerCentralSeries_succ,
        LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x, -, y, -, rfl⟩
      obtain ⟨⟨tx, ax⟩, rfl⟩ := lieEquiv.surjective x
      obtain ⟨⟨ty, ay⟩, rfl⟩ := lieEquiv.surjective y
      have hbr : ⁅lieEquiv (tx, ax), lieEquiv (ty, ay)⁆ = (⁅tx, ty⁆ : T).val := by
        rw [← lieEquiv.map_lie]
        have hay : (ay : L) ∈ center K L := hA_le_Z ay.property
        have ha0 : ⁅ax, ay⁆ = 0 := Subtype.ext (hay ax.val)
        change (⁅tx, ty⁆ : T).val + (⁅ax, ay⁆ : A).val = (⁅tx, ty⁆ : T).val
        rw [ha0]
        simp
      change ⁅lieEquiv (tx, ax), lieEquiv (ty, ay)⁆ ∈
        (derivedSeries K T 1).toSubmodule.map T.toSubmodule.subtype
      rw [hbr]
      refine ⟨⁅tx, ty⁆, ?_, rfl⟩
      change ⁅tx, ty⁆ ∈ LieModule.lowerCentralSeries K T T 1
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top tx) (LieSubmodule.mem_top ty)
  have hCenter_eq : (center K T).toSubmodule.map T.toSubmodule.subtype =
      (derivedSeries K L 1 ⊓ center K L).toSubmodule := by
    apply le_antisymm
    · rintro _ ⟨t, htZ, rfl⟩
      have htZL : (t : L) ∈ center K L := by
        intro x
        obtain ⟨⟨tx, ax⟩, rfl⟩ := lieEquiv.surjective x
        change ⁅(tx : L) + (ax : L), (t : L)⁆ = 0
        have hax : (ax : L) ∈ center K L := hA_le_Z ax.property
        have h1 : ⁅(tx : L), (t : L)⁆ = (⁅tx, t⁆ : T).val := rfl
        have h2 : ⁅(ax : L), (t : L)⁆ = 0 := by rw [← lie_skew, hax t.val, neg_zero]
        rw [add_lie, h1, htZ tx, ZeroMemClass.coe_zero, zero_add, h2]
      have hz_sup : (⟨(t : L), htZL⟩ : Zsub) ∈ W₀ ⊔ A₀ := by
        rw [hA₀.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hz_sup with ⟨w, hw, a, ha, hwa⟩
      have hval : w.val + a.val = (t : L) := congrArg Subtype.val hwa
      have haT : a.val ∈ Tsub := by
        have hwT : w.val ∈ Tsub := hD_le_T hw
        have hsub_mem : (t : L) - w.val ∈ Tsub := sub_mem t.property hwT
        rwa [← hval, add_sub_cancel_left] at hsub_mem
      have haA : a.val ∈ Asub := ⟨a, ha, rfl⟩
      have ha0 : a.val = 0 := Submodule.disjoint_def.mp hCompl.disjoint a.val haT haA
      have htD : (t : L) ∈ Dsub := by
        rw [← hval, ha0, add_zero]
        exact hw
      exact ⟨htD, htZL⟩
    · rintro x ⟨hxD, hxZ⟩
      refine ⟨⟨x, hD_le_T hxD⟩, ?_, rfl⟩
      intro s
      ext
      exact hxZ s.val
  have hStem : IsStem K T := by
    rw [isStem_iff]
    intro t ht
    have ht_map : (t : L) ∈ (center K T).toSubmodule.map T.toSubmodule.subtype := ⟨t, ht, rfl⟩
    rw [hCenter_eq] at ht_map
    have htD : (t : L) ∈ (derivedSeries K T 1).toSubmodule.map T.toSubmodule.subtype :=
      hDerived_eq.symm ▸ ht_map.1
    rcases htD with ⟨u, hu, hut⟩
    have hueq : u = t := Subtype.ext hut
    exact hueq ▸ hu
  have hfrZ : Module.finrank K (center K T) =
      Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) := by
    have h := Submodule.finrank_map_subtype_eq T.toSubmodule (center K T).toSubmodule
    rw [hCenter_eq] at h
    exact h.symm
  have hfrD : Module.finrank K (derivedSeries K T 1) =
      Module.finrank K (derivedSeries K L 1) := by
    have h := Submodule.finrank_map_subtype_eq T.toSubmodule (derivedSeries K T 1).toSubmodule
    rw [hDerived_eq] at h
    exact h.symm
  exact ⟨T, A, hComplLie, hStem, hAb, ⟨lieEquiv.symm⟩, hCenter_eq, hfrZ, hfrD⟩

/-! ### Alternating bilinear forms and one-dimensional derived subalgebras -/

private lemma alternating_symplectic_split {K : Type*} [Field K] :
    ∀ (d : ℕ) (W : Type*) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = d →
      ∀ (ω : W →ₗ[K] W →ₗ[K] K), (∀ w : W, ω w w = 0) →
        ∃ (m r : ℕ), 2 * m + r = d ∧ ∃ (e : W ≃ₗ[K] (Fin (2 * m) → K) × (Fin r → K)),
          ∀ u v : W, ω u v = SymplecticHeisenbergLie.sympForm (e u).1 (e v).1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ _ _ hd ω halt
    have hskew : ∀ u v : W, ω v u = -ω u v := by
      intro u v
      have h0 : ω (u + v) (u + v) = 0 := halt (u + v)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    by_cases hω : ω = 0
    · -- Base case: `ω = 0` is handled by any basis of `W` with `m = 0` and `r = d`.
      refine ⟨0, d, by simp, ?_, ?_⟩
      · let b : Module.Basis (Fin d) K W := Module.finBasisOfFinrankEq K W hd
        exact b.equivFun.trans
          { toFun := fun f ↦ (0, f)
            invFun := fun p ↦ p.2
            map_add' := fun _ _ ↦ by
              ext i
              · exact Fin.elim0 i
              · rfl
            map_smul' := fun _ _ ↦ by
              ext i
              · exact Fin.elim0 i
              · rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun p ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl }
      · intro u v
        simp [hω]
    · -- Step 1: Extract a hyperbolic pair `(x, y)` with `ω x y = 1` and split off its orthogonal.
      have hex : ∃ x y₀ : W, ω x y₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hω
        ext x y₀
        exact hall x y₀
      obtain ⟨x, y₀, hxy₀⟩ := hex
      let y : W := (ω x y₀)⁻¹ • y₀
      have hxy : ω x y = 1 := by
        simp [y, inv_mul_cancel₀ hxy₀]
      have hyx : ω y x = -1 := by rw [hskew, hxy]
      let π₁ : W →ₗ[K] (Fin 2 → K) :=
        { toFun := fun w ↦ ![ω w y, -ω w x]
          map_add' := fun a b ↦ by
            ext i
            fin_cases i
            · simp
            · simp [add_comm]
          map_smul' := fun c a ↦ by
            ext i
            fin_cases i <;> simp }
      let ι₁ : (Fin 2 → K) →ₗ[K] W :=
        { toFun := fun c ↦ c 0 • x + c 1 • y
          map_add' := fun c₁ c₂ ↦ by
            simp only [Pi.add_apply, add_smul]
            abel
          map_smul' := fun r c ↦ by simp [smul_add, mul_smul] }
      have hret : ∀ c : Fin 2 → K, π₁ (ι₁ c) = c := by
        intro c
        ext i
        fin_cases i
        · simp [π₁, ι₁, halt, hxy]
        · simp [π₁, ι₁, halt, hyx]
      let W' := LinearMap.ker π₁
      let splitEquiv : W ≃ₗ[K] (Fin 2 → K) × W' :=
        { toFun := fun w ↦ (π₁ w, ⟨w - ι₁ (π₁ w), by
            rw [LinearMap.mem_ker, map_sub, hret, sub_self]⟩)
          invFun := fun p ↦ ι₁ p.1 + p.2.val
          map_add' := fun a b ↦ by
            ext
            · simp
            · simp only [Submodule.coe_add, map_add, Prod.snd_add]
              abel
          map_smul' := fun r a ↦ by
            ext
            · simp
            · simp [smul_sub]
          left_inv := fun w ↦ by simp
          right_inv := fun ⟨c, w', hw'⟩ ↦ by
            have hw'0 : π₁ w' = 0 := hw'
            ext
            · simp [hret, hw'0]
            · simp [hret, hw'0] }
      -- Step 2: Apply the induction hypothesis to the restriction `ω'` on `W' = ker π₁`.
      have hd_eq : d = 2 + Module.finrank K W' := by
        have hfr := splitEquiv.finrank_eq
        rw [hd, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hfr
        exact hfr
      have hd' : Module.finrank K W' < d := by omega
      let ω' : W' →ₗ[K] W' →ₗ[K] K :=
        (ω.comp W'.subtype).flip.comp W'.subtype |>.flip
      have halt' : ∀ w' : W', ω' w' w' = 0 := fun w' ↦ halt w'.val
      obtain ⟨m', r, hm'r, e', he'⟩ := ih (Module.finrank K W') hd' W' rfl ω' halt'
      have horth : ∀ (w' : W') (c : Fin 2 → K), ω (ι₁ c) w'.val = 0 ∧ ω w'.val (ι₁ c) = 0 := by
        intro w' c
        have hw' : π₁ w'.val = 0 := w'.property
        have hwy : ω w'.val y = 0 := congrFun hw' 0
        have hwx : ω w'.val x = 0 := neg_eq_zero.mp (congrFun hw' 1)
        have h1 : ω w'.val (ι₁ c) = 0 := by
          simp [ι₁, hwx, hwy]
        refine ⟨?_, h1⟩
        rw [hskew, h1, neg_zero]
      -- Step 3: Concatenate the hyperbolic plane `(Fin 2 → K)` with `Fin (2 * m') → K`.
      let stitchVec : ((Fin 2 → K) × (Fin (2 * m') → K)) ≃ₗ[K] (Fin (2 * (m' + 1)) → K) :=
        { toFun := fun p i ↦
            if hi : i.val < 2 then p.1 ⟨i.val, hi⟩
            else p.2 ⟨i.val - 2, by omega⟩
          invFun := fun f ↦
            (fun j : Fin 2 ↦ f ⟨j.val, by omega⟩,
             fun j : Fin (2 * m') ↦ f ⟨j.val + 2, by omega⟩)
          map_add' := fun a b ↦ by
            ext i
            by_cases hi : i.val < 2 <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
              split_ifs <;> rfl
          map_smul' := fun s a ↦ by
            ext i
            by_cases hi : i.val < 2 <;>
              simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply] <;> split_ifs <;> rfl
          left_inv := fun ⟨a, b⟩ ↦ by
            ext j
            · simp [j.isLt]
            · have hlt : ¬ j.val + 2 < 2 := by omega
              simp [hlt]
          right_inv := fun f ↦ by
            ext ⟨i, hi⟩
            by_cases h2 : i < 2
            · simp [h2]
            · simp [h2, Nat.sub_add_cancel (Nat.le_of_not_lt h2)] }
      let eTotal : W ≃ₗ[K] (Fin (2 * (m' + 1)) → K) × (Fin r → K) :=
        splitEquiv.trans
          ((LinearEquiv.prodCongr (LinearEquiv.refl K (Fin 2 → K)) e').trans
            { toFun := fun q ↦ (stitchVec (q.1, q.2.1), q.2.2)
              invFun := fun q ↦ ((stitchVec.symm q.1).1, ((stitchVec.symm q.1).2, q.2))
              map_add' := fun a b ↦ by
                have hst : stitchVec (a.1 + b.1, a.2.1 + b.2.1) =
                    stitchVec (a.1, a.2.1) + stitchVec (b.1, b.2.1) :=
                  stitchVec.map_add (a.1, a.2.1) (b.1, b.2.1)
                exact Prod.ext hst rfl
              map_smul' := fun s a ↦ by
                have hst : stitchVec (s • a.1, s • a.2.1) = s • stitchVec (a.1, a.2.1) :=
                  stitchVec.map_smul s (a.1, a.2.1)
                exact Prod.ext hst rfl
              left_inv := fun q ↦ by
                dsimp only
                have hst : stitchVec.symm (stitchVec (q.1, q.2.1)) = (q.1, q.2.1) :=
                  stitchVec.symm_apply_apply (q.1, q.2.1)
                rw [hst]
              right_inv := fun q ↦ by
                have hst : stitchVec (stitchVec.symm q.1) = q.1 :=
                  stitchVec.apply_symm_apply q.1
                exact Prod.ext hst rfl })
      refine ⟨m' + 1, r, by omega, eTotal, ?_⟩
      intro u v
      let cu := π₁ u
      let cv := π₁ v
      let wu : W' := ⟨u - ι₁ cu, by rw [LinearMap.mem_ker, map_sub, hret, sub_self]⟩
      let wv : W' := ⟨v - ι₁ cv, by rw [LinearMap.mem_ker, map_sub, hret, sub_self]⟩
      have hu_eq : u = ι₁ cu + wu.val := by simp [wu, cu]
      have hv_eq : v = ι₁ cv + wv.val := by simp [wv, cv]
      have hω_uv : ω u v = (cu 0 * cv 1 - cu 1 * cv 0) + ω' wu wv := by
        conv_lhs => rw [hu_eq, hv_eq]
        simp only [map_add, LinearMap.add_apply, (horth wv cu).1, (horth wu cv).2, add_zero,
          zero_add]
        have hplane : ω (ι₁ cu) (ι₁ cv) = cu 0 * cv 1 - cu 1 * cv 0 := by
          simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
            map_smul, LinearMap.smul_apply, smul_eq_mul, halt, mul_zero, add_zero, zero_add,
            hxy, mul_one, hyx, mul_neg]
          ring
        rw [hplane]
        rfl
      rw [hω_uv, he' wu wv]
      have heTotal_fst : ∀ w : W, (eTotal w).1 =
          stitchVec (π₁ w, (e' ⟨w - ι₁ (π₁ w), by
            rw [LinearMap.mem_ker, map_sub, hret, sub_self]⟩).1) := fun _ ↦ rfl
      rw [heTotal_fst u, heTotal_fst v]
      conv_rhs => rw [SymplecticHeisenbergLie.sympForm_def, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, mul_zero, zero_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · change cu 0 * cv 1 - cu 1 * cv 0 =
          stitchVec (cu, (e' wu).1) ⟨0, by omega⟩ * stitchVec (cv, (e' wv).1) ⟨1, by omega⟩ -
            stitchVec (cu, (e' wu).1) ⟨1, by omega⟩ * stitchVec (cv, (e' wv).1) ⟨0, by omega⟩
        dsimp only [stitchVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs
        any_goals omega
        rfl
      · rw [SymplecticHeisenbergLie.sympForm_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have he1 : (⟨2 * (j.val + 1) - 2, by omega⟩ : Fin (2 * m')) = ⟨2 * j.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have ho1 :
            (⟨2 * (j.val + 1) + 1 - 2, by omega⟩ : Fin (2 * m')) = ⟨2 * j.val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        change _ =
          stitchVec (cu, (e' wu).1) ⟨2 * (j.val + 1), by omega⟩ *
            stitchVec (cv, (e' wv).1) ⟨2 * (j.val + 1) + 1, by omega⟩ -
          stitchVec (cu, (e' wu).1) ⟨2 * (j.val + 1) + 1, by omega⟩ *
            stitchVec (cv, (e' wv).1) ⟨2 * (j.val + 1), by omega⟩
        dsimp only [stitchVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs
        any_goals omega
        rw [he1, ho1]

/-- **Structure of nilpotent Lie algebras with one-dimensional derived ideal**: every
`n`-dimensional nilpotent Lie algebra `L` over any field `K` with
`Module.finrank K (derivedSeries K L 1) = 1` is isomorphic to
`SymplecticHeisenbergLie K m × AbelianLie (Fin (n - 2 * m - 1) → K)` for some `1 ≤ m` with
`2 * m + 1 ≤ n`. -/
theorem exists_heisenberg_prod_abelian_of_finrank_derived_eq_one
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieRing.IsNilpotent L] {n : ℕ} (hn : Module.finrank K L = n)
    (hL2 : Module.finrank K (derivedSeries K L 1) = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧
      Nonempty (L ≃ₗ⁅K⁆
        SymplecticHeisenbergLie K m × AbelianLie (Fin (n - 2 * m - 1) → K)) := by
  have hbr_mem : ∀ x y : L, ⁅x, y⁆ ∈ derivedSeries K L 1 := by
    intro x y
    rw [derivedSeries_one_eq_lcs_one, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  -- Step 1: Show `lowerCentralSeries K L L 2 = ⊥`, whence `[L, L] ≤ Z(L)`.
  have hlcs2_bot : LieModule.lowerCentralSeries K L L 2 = ⊥ := by
    by_contra hne
    have hle : (LieModule.lowerCentralSeries K L L 2).toSubmodule ≤
        (derivedSeries K L 1).toSubmodule := by
      rw [derivedSeries_one_eq_lcs_one]
      exact LieModule.antitone_lowerCentralSeries K L L (by omega)
    have hpos : 0 < Module.finrank K (LieModule.lowerCentralSeries K L L 2) := by
      by_contra h0
      have hz : Module.finrank K (LieModule.lowerCentralSeries K L L 2).toSubmodule = 0 := by
        change Module.finrank K (LieModule.lowerCentralSeries K L L 2) = 0
        omega
      exact hne (LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp hz))
    have hle_fr : Module.finrank K (LieModule.lowerCentralSeries K L L 2) ≤ 1 :=
      hL2 ▸ Submodule.finrank_mono hle
    have heq_fr : Module.finrank K (LieModule.lowerCentralSeries K L L 2).toSubmodule =
        Module.finrank K (derivedSeries K L 1).toSubmodule := by
      change Module.finrank K (LieModule.lowerCentralSeries K L L 2) =
        Module.finrank K (derivedSeries K L 1)
      omega
    have heq12 : LieModule.lowerCentralSeries K L L 2 = LieModule.lowerCentralSeries K L L 1 := by
      rw [← derivedSeries_one_eq_lcs_one]
      exact LieSubmodule.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle heq_fr)
    have hconst : ∀ k : ℕ,
        LieModule.lowerCentralSeries K L L (k + 1) = LieModule.lowerCentralSeries K L L 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [LieModule.lowerCentralSeries_succ, ihk, ← LieModule.lowerCentralSeries_succ, heq12]
    obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent (R := K) (L := L) (M := L)
    have hlcs1_bot : LieModule.lowerCentralSeries K L L 1 = ⊥ := by
      rw [← hconst k]
      exact le_bot_iff.mp
        (hk ▸ LieModule.antitone_lowerCentralSeries K L L (Nat.le_succ k))
    have hD_bot : (derivedSeries K L 1).toSubmodule = ⊥ := by
      rw [derivedSeries_one_eq_lcs_one, hlcs1_bot]
      rfl
    have hfr0 : Module.finrank K ↥(derivedSeries K L 1).toSubmodule = 0 :=
      Submodule.finrank_eq_zero.mpr hD_bot
    change Module.finrank K (derivedSeries K L 1) = 0 at hfr0
    omega
  have hD_le_Z : derivedSeries K L 1 ≤ center K L := by
    rw [derivedSeries_one_eq_lcs_one]
    exact LieModule.lowerCentralSeries_le_center_of_succ_eq_bot hlcs2_bot
  -- Step 2: Split `L = [L, L] ⊕ V` and extract the alternating bracket form `ω` on `V`.
  let bZ : Module.Basis (Fin 1) K (derivedSeries K L 1) :=
    Module.finBasisOfFinrankEq K (derivedSeries K L 1) hL2
  let z₀ : L := (bZ 0).val
  have hbZ_eq : ∀ d : derivedSeries K L 1, (d : L) = bZ.repr d 0 • z₀ := by
    intro d
    have h := congrArg Subtype.val (bZ.sum_repr d)
    simpa [z₀] using h.symm
  obtain ⟨V, hCompl⟩ := Submodule.exists_isCompl (derivedSeries K L 1).toSubmodule
  let splitL : ((derivedSeries K L 1).toSubmodule × V) ≃ₗ[K] L :=
    Submodule.prodEquivOfIsCompl (derivedSeries K L 1).toSubmodule V hCompl
  have hfrV : 1 + Module.finrank K V = n := by
    have h := splitL.finrank_eq
    rw [Module.finrank_prod, hn] at h
    change Module.finrank K (derivedSeries K L 1) + Module.finrank K V = n at h
    omega
  let coordD : derivedSeries K L 1 →ₗ[K] K := bZ.coord 0
  let brSub : V →ₗ[K] V →ₗ[K] derivedSeries K L 1 :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨⁅(u : L), (v : L)⁆, hbr_mem u.val v.val⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext (by simp [lie_add])
          map_smul' := fun c v ↦ Subtype.ext (by simp [lie_smul]) }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        exact add_lie u₁.val u₂.val v.val
      map_smul' := fun c u ↦ by
        ext v
        exact smul_lie c u.val v.val }
  let ω : V →ₗ[K] V →ₗ[K] K := (LinearMap.compr₂ brSub coordD)
  have hbrV : ∀ u v : V, ⁅(u : L), (v : L)⁆ = ω u v • z₀ := fun u v ↦
    hbZ_eq ⟨⁅(u : L), (v : L)⁆, hbr_mem u.val v.val⟩
  have halt : ∀ u : V, ω u u = 0 := by
    intro u
    change coordD ⟨⁅(u : L), (u : L)⁆, hbr_mem u.val u.val⟩ = 0
    have h0 : (⟨⁅(u : L), (u : L)⁆, hbr_mem u.val u.val⟩ : derivedSeries K L 1) = 0 :=
      Subtype.ext (lie_self u.val)
    rw [h0, map_zero]
  -- Step 3: Split `(V, ω)` symplectically and rule out `m = 0` since `finrank K [L, L] = 1`.
  obtain ⟨m, r, hmr, eV, heV⟩ := alternating_symplectic_split (Module.finrank K V) V rfl ω halt
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have hω0 : ∀ u v : V, ⁅(u : L), (v : L)⁆ = 0 := by
      intro u v
      rw [hbrV, heV, SymplecticHeisenbergLie.sympForm_def]
      simp
    have hAbL : ∀ x y : L, ⁅x, y⁆ = 0 := by
      intro x y
      obtain ⟨⟨dx, vx⟩, rfl⟩ := splitL.surjective x
      obtain ⟨⟨dy, vy⟩, rfl⟩ := splitL.surjective y
      change ⁅(dx : L) + (vx : L), (dy : L) + (vy : L)⁆ = 0
      have hdx : (dx : L) ∈ center K L := hD_le_Z dx.property
      have hdy : (dy : L) ∈ center K L := hD_le_Z dy.property
      rw [add_lie, lie_add, lie_add, hdy _, hdy _, ← lie_skew (dx : L), hdx _, neg_zero, hω0]
      simp
    have hbot : (derivedSeries K L 1).toSubmodule = ⊥ := by
      rw [derivedSeries_one_eq_lcs_one, LieModule.lowerCentralSeries_succ,
        LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_eq_bot]
      rintro _ ⟨x, -, y, -, rfl⟩
      exact hAbL x y
    have hfr0 : Module.finrank K ↥(derivedSeries K L 1).toSubmodule = 0 :=
      Submodule.finrank_eq_zero.mpr hbot
    change Module.finrank K (derivedSeries K L 1) = 0 at hfr0
    omega
  -- Step 4: Assemble the Lie algebra isomorphism onto `SymplecticHeisenbergLie × AbelianLie`.
  have h2m_le : 2 * m + 1 ≤ n := by omega
  have hr_eq : r = n - 2 * m - 1 := by omega
  subst hr_eq
  let castEquiv : ((derivedSeries K L 1).toSubmodule × V) ≃ₗ[K]
      SymplecticHeisenbergLie K m × AbelianLie (Fin (n - 2 * m - 1) → K) :=
    { toFun := fun ⟨d, v⟩ ↦ (⟨(eV v).1, bZ.repr d 0⟩, ⟨(eV v).2⟩)
      invFun := fun ⟨h, a⟩ ↦ (h.centerCoord • bZ 0, eV.symm (h.vec, a.val))
      map_add' := fun ⟨d₁, v₁⟩ ⟨d₂, v₂⟩ ↦ by ext <;> simp
      map_smul' := fun c ⟨d, v⟩ ↦ by ext <;> simp
      left_inv := fun ⟨d, v⟩ ↦ by
        ext
        · change (bZ.repr d 0 • (bZ 0 : L)) = (d : L)
          exact (hbZ_eq d).symm
        · simp
      right_inv := fun ⟨⟨u, c⟩, ⟨a⟩⟩ ↦ by ext <;> simp }
  let totalLin : L ≃ₗ[K]
      SymplecticHeisenbergLie K m × AbelianLie (Fin (n - 2 * m - 1) → K) :=
    splitL.symm.trans castEquiv
  refine ⟨m, hm_pos, h2m_le, ⟨{
    toFun := totalLin
    invFun := totalLin.symm
    map_add' := totalLin.map_add
    map_smul' := totalLin.map_smul
    left_inv := totalLin.left_inv
    right_inv := totalLin.right_inv
    map_lie' := fun {x y} ↦ ?_ }⟩⟩
  obtain ⟨⟨dx, vx⟩, rfl⟩ := splitL.surjective x
  obtain ⟨⟨dy, vy⟩, rfl⟩ := splitL.surjective y
  have hdx : (dx : L) ∈ center K L := hD_le_Z dx.property
  have hdy : (dy : L) ∈ center K L := hD_le_Z dy.property
  have hbr_xy : ⁅splitL (dx, vx), splitL (dy, vy)⁆ = splitL (ω vx vy • bZ 0, 0) := by
    change ⁅(dx : L) + (vx : L), (dy : L) + (vy : L)⁆ = ω vx vy • z₀ + 0
    rw [add_lie, lie_add, lie_add, hdy _, hdy _, ← lie_skew (dx : L), hdx _, neg_zero, hbrV]
    simp
  rw [hbr_xy]
  have hlin_app : ∀ p, totalLin (splitL p) = castEquiv p := fun p ↦ by
    simp [totalLin]
  rw [hlin_app, hlin_app, hlin_app]
  ext
  · simp [castEquiv]
  · simp [castEquiv, heV]
  · simp [castEquiv]

example (K : Type*) [Field K] : IsStem K (SymplecticHeisenbergLie K 1) :=
  ⟨le_of_eq (SymplecticHeisenbergLie.center_eq_derivedSeries_one (R := K) (n := 1) Nat.one_pos)⟩

end StemDecomposition

end PaperLib.LieAlgebra
