/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.TitsCone
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.GroupTheory.Pushout.Amalgamated
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import PaperLib.GroupTheory.Geometric.RightAngledArtin.InversionMedian
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Parabolic Amalgams, Torsion Conjugation, and Cyclically Reduced Involutions in RACGs

This module establishes five structural results for arbitrary Coxeter systems
`cs : CoxeterSystem M W` and Right-Angled Coxeter Groups `Γ.RightAngledCoxeterGroup` (`W(Γ)`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parabolic amalgamated free product**: whenever `X ∪ Y = Set.univ` and `M i j = 0` (`∞`) for
   all `i ∈ X \ Y` and `j ∈ Y \ X`, `W` is the universal pushout (amalgamated free product) of
   `cs.parabolic X` and `cs.parabolic Y` over `cs.parabolic (X ∩ Y)`.
2. **Tits-cone conjugation of torsion & RACG exponent-2 theorem**: for any Coxeter system `(W, B)`
   (with no finiteness assumptions), every finite-order element conjugates into a finite standard
   parabolic subgroup `cs.parabolic J`. Specializing to `W(Γ)`, finite standard parabolic
   subgroups come from cliques of `Γ`, so every torsion element satisfies `w ^ 2 = 1`.
3. **Simple-reflection centralizers in RACGs**: the centralizer of `Γ.racgSimple a` in `W(Γ)`
   equals `Γ.rightAngledCoxeterSystem.parabolic ({a} ∪ {b | Γ.Adj a b})`.
4. **Cyclically reduced words and involutions**: `PaperLib.CoxeterSystem.IsCyclicallyReduced`,
   conjugation to a cyclically reduced word, and the characterization of cyclically reduced
   involutions in `W(Γ)` as reduced words on pairwise commuting (hence distinct) generators.
5. **Two-generator infinite dihedral bridge and sharpness**: canonical isomorphism between
   `(⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup` and `CoxeterMatrix.infiniteDihedral.Group`,
   characterization of elements inverted by the generator-swap automorphism, and concrete
   sharpness examples on `TauCeti.permCoxeterSystem 3` and `CoxeterMatrix.infiniteDihedral`.

## Main definitions

* `PaperLib.CoxeterSystem.parabolicPushoutEquiv`: canonical isomorphism identifying `W` with the
  indexed amalgamated pushout of `cs.parabolic X` and `cs.parabolic Y` over `cs.parabolic (X ∩ Y)`.
* `PaperLib.CoxeterSystem.IsCyclicallyReduced`: predicate that every cyclic rotation of a word is
  reduced in `cs`.
* `PaperLib.SimpleGraph.botFinTwoEquivInfiniteDihedral`: canonical isomorphism between
  `(⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup` and `CoxeterMatrix.infiniteDihedral.Group`.
* `PaperLib.SimpleGraph.botFinTwoSwap`: involutive generator-swap automorphism exchanging
  `racgSimple 0` and `racgSimple 1`.

## Main results

* `PaperLib.CoxeterSystem.isPushoutSquare_parabolic`: universal pushout square of standard
  parabolic subgroups when cross-relations have infinite label.
* `PaperLib.CoxeterSystem.finite_parabolic_of_setOf_isReflection_finite`,
  `PaperLib.CoxeterSystem.exists_conj_mem_parabolic_finite_of_isOfFinOrder`: Tits-cone
  conjugation of arbitrary finite-order elements into finite standard parabolic subgroups.
* `PaperLib.SimpleGraph.RightAngledCoxeterGroup.isClique_of_finite_parabolic`,
  `PaperLib.SimpleGraph.RightAngledCoxeterGroup.sq_eq_one_of_isOfFinOrder`,
  `PaperLib.SimpleGraph.RightAngledCoxeterGroup.orderOf_eq_two_of_isOfFinOrder_ne_one`:
  clique characterization of finite RACG parabolics and the RACG exponent-2 torsion theorem.
* `PaperLib.SimpleGraph.RightAngledCoxeterGroup.centralizer_racgSimple`: centralizer of a simple
  reflection in a RACG.
* `PaperLib.CoxeterSystem.exists_isCyclicallyReduced_conj`: conjugation to a cyclically reduced
  word in arbitrary Coxeter systems.
* `PaperLib.SimpleGraph.RightAngledCoxeterGroup`:
  `sq_eq_one_iff_pairwise_commute_of_isCyclicallyReduced`,
  `orderOf_eq_two_iff_of_isCyclicallyReduced`, `nodup_of_isCyclicallyReduced_of_sq_eq_one` —
  characterization and distinct-letter property of cyclically reduced involutions in RACGs.
* `PaperLib.SimpleGraph.botFinTwoSwap_eq_inv_iff`: elements inverted by `botFinTwoSwap` are
  precisely integer powers `(racgSimple 0 * racgSimple 1) ^ m`.
* `PaperLib.CoxeterSystem.not_sq_eq_one_permCoxeterSystem_three`,
  `PaperLib.CoxeterSystem.not_isCyclicallyReduced_involution_infiniteDihedral`: sharpness of the
  right-angled and cyclic-reducedness hypotheses.

## References

* M. W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society
  Monographs Series **32**, Princeton University Press / Springer, 2008 (reissued 2025),
  §8.7–8.8 and Chapter 12, doi:10.1007/978-3-031-91303-7.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Elements of Mathematics,
  Springer-Verlag, Berlin, 2002, ISBN 3-540-42650-7.
* Tushar Kanta Naik, Neha Nanda, Mahender Singh, *Virtual planar braid groups and permutations*,
  arXiv:2109.13035 (2021) (source licensed under CC BY 4.0).
-/

public section

open CoxeterSystem

namespace PaperLib.CoxeterSystem

/-! ### 1. Parabolic Amalgamated Free Products -/

section ParabolicAmalgam

universe w u

variable {B : Type*} {W : Type u} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma parabolic_hom_ext {J : Set B} {K : Type*} [Monoid K]
    {Φ Ψ : cs.parabolic J →* K}
    (h : ∀ i (hi : i ∈ J), Φ ⟨cs.simple i, cs.simple_mem_parabolic hi⟩ =
      Ψ ⟨cs.simple i, cs.simple_mem_parabolic hi⟩) :
    Φ = Ψ := by
  ext ⟨x, hx⟩
  obtain ⟨ω, hωJ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hx
  suffices H : ∀ (σ : List B), (∀ i ∈ σ, i ∈ J) →
      ∀ (hσ : cs.wordProd σ ∈ cs.parabolic J),
      Φ ⟨cs.wordProd σ, hσ⟩ = Ψ ⟨cs.wordProd σ, hσ⟩ from H ω hωJ hx
  intro σ
  induction σ with
  | nil =>
    intro _ hσ
    have h1 : (⟨cs.wordProd [], hσ⟩ : cs.parabolic J) = 1 := Subtype.ext cs.wordProd_nil
    rw [h1, map_one, map_one]
  | cons i σ ih =>
    intro hσJ hσ
    have hmem_tail : cs.wordProd σ ∈ cs.parabolic J :=
      cs.wordProd_mem_parabolic fun j hj ↦ hσJ j (List.mem_cons_of_mem i hj)
    have hmem_head : cs.simple i ∈ cs.parabolic J :=
      cs.simple_mem_parabolic (hσJ i List.mem_cons_self)
    have hsplit : (⟨cs.wordProd (i :: σ), hσ⟩ : cs.parabolic J) =
        ⟨cs.simple i, hmem_head⟩ * ⟨cs.wordProd σ, hmem_tail⟩ := by
      ext1
      exact cs.wordProd_cons i σ
    rw [hsplit, map_mul, map_mul, h i (hσJ i List.mem_cons_self),
      ih (fun j hj ↦ hσJ j (List.mem_cons_of_mem i hj)) hmem_tail]

/-- **Parabolic Amalgamated Free Product (Pushout Square)**: if `X, Y : Set B` cover `B`
(`X ∪ Y = Set.univ`) and every `i ∈ X \ Y` and `j ∈ Y \ X` have `M i j = 0` (`∞`), then the
standard parabolic subgroups `cs.parabolic X` and `cs.parabolic Y` form a universal pushout square
of groups over `cs.parabolic (X ∩ Y)` with apex `W`. -/
theorem isPushoutSquare_parabolic {X Y : Set B} (hXY : X ∪ Y = Set.univ)
    (hM : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, M i j = 0) :
    Group.IsPushoutSquare.{w}
      (Subgroup.inclusion (cs.parabolic_mono (Set.inter_subset_left : X ∩ Y ⊆ X)))
      (Subgroup.inclusion (cs.parabolic_mono (Set.inter_subset_right : X ∩ Y ⊆ Y)))
      (cs.parabolic X).subtype (cs.parabolic Y).subtype := by
  classical
  rw [Group.isPushoutSquare_iff]
  refine ⟨MonoidHom.ext fun x ↦ rfl, fun {K} _ f₁ f₂ hcomm ↦ ?_⟩
  have hcover : ∀ i : B, i ∈ X ∨ i ∈ Y := fun i ↦ Set.eq_univ_iff_forall.mp hXY i
  let g : B → K := fun i ↦
    if hiX : i ∈ X then f₁ ⟨cs.simple i, cs.simple_mem_parabolic hiX⟩
    else f₂ ⟨cs.simple i, cs.simple_mem_parabolic ((hcover i).resolve_left hiX)⟩
  have hgX : ∀ {i : B} (hiX : i ∈ X),
      g i = f₁ ⟨cs.simple i, cs.simple_mem_parabolic hiX⟩ := fun hiX ↦ dite_eq_left hiX
  have hgY : ∀ {i : B} (hiY : i ∈ Y),
      g i = f₂ ⟨cs.simple i, cs.simple_mem_parabolic hiY⟩ := by
    intro i hiY
    by_cases hiX : i ∈ X
    · rw [hgX hiX]
      exact hcomm.apply_eq ⟨cs.simple i, cs.simple_mem_parabolic ⟨hiX, hiY⟩⟩
    · exact dite_eq_right hiX
  have hrel_on : ∀ {S : Set B} (f : cs.parabolic S →* K),
      (∀ {k : B} (hk : k ∈ S), g k = f ⟨cs.simple k, cs.simple_mem_parabolic hk⟩) →
      ∀ {i j : B}, i ∈ S → j ∈ S → (g i * g j) ^ M i j = 1 := by
    intro S f hf i j hi hj
    rw [hf hi, hf hj, ← map_mul, ← map_pow]
    have hone : (⟨cs.simple i, cs.simple_mem_parabolic hi⟩ *
        ⟨cs.simple j, cs.simple_mem_parabolic hj⟩ : cs.parabolic S) ^ M i j = 1 :=
      Subtype.ext (cs.simple_mul_simple_pow i j)
    rw [hone, map_one]
  have hlift : M.IsLiftable g := by
    intro i j
    by_cases hiX : i ∈ X <;> by_cases hjX : j ∈ X
    · exact hrel_on f₁ hgX hiX hjX
    · have hjY : j ∈ Y := (hcover j).resolve_left hjX
      by_cases hiY : i ∈ Y
      · exact hrel_on f₂ hgY hiY hjY
      · rw [hM i ⟨hiX, hiY⟩ j ⟨hjY, hjX⟩, pow_zero]
    · have hiY : i ∈ Y := (hcover i).resolve_left hiX
      by_cases hjY : j ∈ Y
      · exact hrel_on f₂ hgY hiY hjY
      · rw [M.symmetric i j, hM j ⟨hjX, hjY⟩ i ⟨hiY, hiX⟩, pow_zero]
    · exact hrel_on f₂ hgY ((hcover i).resolve_left hiX) ((hcover j).resolve_left hjX)
  refine ⟨cs.lift ⟨g, hlift⟩, ⟨?_, ?_⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ cs.ext_simple fun i ↦ ?_⟩
  · refine parabolic_hom_ext cs fun i hiX ↦ ?_
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, cs.lift_apply_simple, hgX hiX]
  · refine parabolic_hom_ext cs fun i hiY ↦ ?_
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, cs.lift_apply_simple, hgY hiY]
  · rw [cs.lift_apply_simple]
    rcases hcover i with hiX | hiY
    · rw [hgX hiX]
      exact DFunLike.congr_fun hΨ₁ ⟨cs.simple i, cs.simple_mem_parabolic hiX⟩
    · rw [hgY hiY]
      exact DFunLike.congr_fun hΨ₂ ⟨cs.simple i, cs.simple_mem_parabolic hiY⟩

/-- Canonical group isomorphism identifying `W` with the amalgamated free product
`cs.parabolic X *_{cs.parabolic (X ∩ Y)} cs.parabolic Y` realized via `Monoid.PushoutI`
whenever `X ∪ Y = Set.univ` and `M i j = 0` (`∞`) for all `i ∈ X \ Y` and `j ∈ Y \ X`. -/
noncomputable def parabolicPushoutEquiv {X Y : Set B} (hXY : X ∪ Y = Set.univ)
    (hM : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, M i j = 0) :
    W ≃* Monoid.PushoutI
      (Bool.rec
        (motive := fun b ↦ ↥(cs.parabolic (X ∩ Y)) →*
          Bool.rec (motive := fun _ ↦ Type u) ↥(cs.parabolic X) ↥(cs.parabolic Y) b)
        (Subgroup.inclusion (cs.parabolic_mono (Set.inter_subset_left : X ∩ Y ⊆ X)))
        (Subgroup.inclusion (cs.parabolic_mono (Set.inter_subset_right : X ∩ Y ⊆ Y)))) :=
  (isPushoutSquare_parabolic cs hXY hM).mulEquiv
    (Group.isPushoutSquare_pushoutI.{u}
      (G := Bool.rec (motive := fun _ ↦ Type u) ↥(cs.parabolic X) ↥(cs.parabolic Y))
      (Bool.rec
        (motive := fun b ↦ ↥(cs.parabolic (X ∩ Y)) →*
          Bool.rec (motive := fun _ ↦ Type u) ↥(cs.parabolic X) ↥(cs.parabolic Y) b)
        (Subgroup.inclusion (cs.parabolic_mono (Set.inter_subset_left : X ∩ Y ⊆ X)))
        (Subgroup.inclusion (cs.parabolic_mono (Set.inter_subset_right : X ∩ Y ⊆ Y)))))

/-- Applying `parabolicPushoutEquiv cs` to an element of `cs.parabolic X` lands in the left
pushout factor `Monoid.PushoutI.of false`. -/
@[simp, grind =]
theorem parabolicPushoutEquiv_apply_mem_left {X Y : Set B} (hXY : X ∪ Y = Set.univ)
    (hM : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, M i j = 0) (x : cs.parabolic X) :
    parabolicPushoutEquiv cs hXY hM x.val = Monoid.PushoutI.of false x :=
  (isPushoutSquare_parabolic cs hXY hM).mulEquiv_apply_left _ x

/-- Applying `parabolicPushoutEquiv cs` to an element of `cs.parabolic Y` lands in the right
pushout factor `Monoid.PushoutI.of true`. -/
@[simp, grind =]
theorem parabolicPushoutEquiv_apply_mem_right {X Y : Set B} (hXY : X ∪ Y = Set.univ)
    (hM : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, M i j = 0) (y : cs.parabolic Y) :
    parabolicPushoutEquiv cs hXY hM y.val = Monoid.PushoutI.of true y :=
  (isPushoutSquare_parabolic cs hXY hM).mulEquiv_apply_right _ y

/-- Applying `(parabolicPushoutEquiv cs).symm` to `Monoid.PushoutI.of false x` recovers `x.1`. -/
@[simp, grind =]
theorem parabolicPushoutEquiv_symm_of_false {X Y : Set B} (hXY : X ∪ Y = Set.univ)
    (hM : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, M i j = 0) (x : cs.parabolic X) :
    (parabolicPushoutEquiv cs hXY hM).symm (Monoid.PushoutI.of false x) = x.val :=
  (isPushoutSquare_parabolic cs hXY hM).mulEquiv_symm_apply_left _ x

/-- Applying `(parabolicPushoutEquiv cs).symm` to `Monoid.PushoutI.of true y` recovers `y.1`. -/
@[simp, grind =]
theorem parabolicPushoutEquiv_symm_of_true {X Y : Set B} (hXY : X ∪ Y = Set.univ)
    (hM : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, M i j = 0) (y : cs.parabolic Y) :
    (parabolicPushoutEquiv cs hXY hM).symm (Monoid.PushoutI.of true y) = y.val :=
  (isPushoutSquare_parabolic cs hXY hM).mulEquiv_symm_apply_right _ y

/-- Applying `(parabolicPushoutEquiv cs).symm` to a base element `Monoid.PushoutI.base _ z`
recovers `z.1`. -/
@[simp, grind =]
theorem parabolicPushoutEquiv_symm_base {X Y : Set B} (hXY : X ∪ Y = Set.univ)
    (hM : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, M i j = 0) (z : cs.parabolic (X ∩ Y)) :
    (parabolicPushoutEquiv cs hXY hM).symm (Monoid.PushoutI.base _ z) = z.val := by
  rw [← Monoid.PushoutI.of_apply_eq_base _ false z, parabolicPushoutEquiv_symm_of_false]
  rfl

end ParabolicAmalgam

/-! ### 2. Tits-Cone Conjugation of Finite-Order Elements -/

section TorsionParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A standard parabolic subgroup `cs.parabolic J` containing only finitely many reflections of `cs`
is finite. -/
theorem finite_parabolic_of_setOf_isReflection_finite {J : Set B}
    (hT : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J}.Finite) :
    Finite (cs.parabolic J) := by
  have hpow : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J}.powerset.Finite := hT.powerset
  have hfin : Finite ({t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J}.powerset) :=
    hpow.to_subtype
  let f : cs.parabolic J → {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J}.powerset :=
    fun v ↦ ⟨cs.leftInversions v.val, fun t ht ↦
      ⟨cs.isReflection_of_mem_leftInversions ht, cs.leftInversions_subset_parabolic v.property ht⟩⟩
  refine Finite.of_injective f fun u v huv ↦ Subtype.ext ?_
  exact cs.leftInversions_injective (congrArg Subtype.val huv)

/-- **Tits-Cone Torsion Conjugation Theorem**: for any Coxeter system `cs : CoxeterSystem M W` (with
no finiteness assumption on `B` or `W`) and any finite-order element `w : W`, there exist `u : W`
and `J : Set B` such that `cs.parabolic J` is finite and `u⁻¹ * w * u ∈ cs.parabolic J`. -/
theorem exists_conj_mem_parabolic_finite_of_isOfFinOrder {w : W} (hw : IsOfFinOrder w) :
    ∃ (u : W) (J : Set B), Finite (cs.parabolic J) ∧ u⁻¹ * w * u ∈ cs.parabolic J := by
  let n : ℕ := orderOf w
  have hn_pos : 0 < n := orderOf_pos_iff.mpr hw
  have hw_pow : w ^ n = 1 := pow_orderOf_eq_one w
  let φ₀ : Module.Dual ℝ (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))
  have hφ₀_open : φ₀ ∈ cs.openFundamentalChamber :=
    cs.mem_openFundamentalChamber.mpr fun i ↦ by simp [φ₀]
  have hφ₀_tits : φ₀ ∈ cs.titsCone :=
    cs.fundamentalChamber_subset_titsCone
      (cs.openFundamentalChamber_subset_fundamentalChamber hφ₀_open)
  let ψ : Module.Dual ℝ (B →₀ ℝ) := ∑ k ∈ Finset.range n, cs.dualRepresentation (w ^ k) φ₀
  have hψ_tits : ψ ∈ cs.titsCone := by
    refine Finset.sum_induction (fun k ↦ cs.dualRepresentation (w ^ k) φ₀)
      (fun χ ↦ χ ∈ cs.titsCone) (fun _ _ ↦ cs.add_mem_titsCone) cs.zero_mem_titsCone fun k _ ↦ ?_
    exact cs.dualRepresentation_mem_titsCone hφ₀_tits
  have hw_stab : w ∈ cs.dualStabilizer ψ := by
    rw [cs.mem_dualStabilizer_iff]
    dsimp only [ψ]
    rw [map_sum]
    have hstep : ∀ k : ℕ,
        cs.dualRepresentation w (cs.dualRepresentation (w ^ k) φ₀) =
          cs.dualRepresentation (w ^ (k + 1)) φ₀ := fun k ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, pow_succ']
    simp_rw [hstep]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : cs.dualRepresentation (w ^ (m + 1)) φ₀ =
        cs.dualRepresentation (w ^ 0) φ₀ := by
      rw [← Nat.succ_eq_add_one, ← hm, hw_pow, pow_zero]
    rw [hlast, add_comm]
  obtain ⟨u, hψu⟩ := cs.mem_titsCone.mp hψ_tits
  obtain ⟨φ, hφ, hψ_eq⟩ := (cs.chamber_def u).symm ▸ hψu
  let J : Set B := cs.wallStabilizerSet φ
  have hstab_eq : cs.dualStabilizer ψ =
      Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J) := by
    rw [← hψ_eq, cs.dualStabilizer_dualRepresentation_eq_map_parabolic hφ u]
  have hw_conj : u⁻¹ * w * u ∈ cs.parabolic J := by
    have hmem : w ∈ Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J) :=
      hstab_eq ▸ hw_stab
    obtain ⟨v, hv, hv_eq⟩ := Subgroup.mem_map.mp hmem
    have hv_eq' : u * v * u⁻¹ = w := hv_eq
    have : v = u⁻¹ * w * u := by rw [← hv_eq']; group
    exact this ▸ hv
  have hzero_fin : {β ∈ cs.posGeometricRoots | ψ β = 0}.Finite := by
    have hsub : {β ∈ cs.posGeometricRoots | ψ β = 0} ⊆
        ⋃ k ∈ Finset.range n, cs.rootInversions (w ^ k) := by
      intro β ⟨hβpos, hψβ⟩
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hnot
      have hpos_term : ∀ k ∈ Finset.range n,
          0 < (cs.dualRepresentation (w ^ k) φ₀) β := fun k hk ↦ by
        have hmem_open : cs.dualRepresentation (w ^ k) φ₀ ∈ cs.openChamber (w ^ k) := by
          rw [cs.openChamber_def]
          exact ⟨φ₀, hφ₀_open, rfl⟩
        exact cs.apply_pos_of_mem_openChamber_of_notMem_rootInversions
          hmem_open hβpos (hnot k (Finset.mem_range.mp hk))
      have hpos_sum : 0 < ψ β := by
        dsimp only [ψ]
        rw [LinearMap.sum_apply]
        exact Finset.sum_pos (fun k hk ↦ hpos_term k hk) ⟨0, Finset.mem_range.mpr hn_pos⟩
      exact hpos_sum.ne' hψβ
    have hunion_fin : (⋃ k ∈ Finset.range n, cs.rootInversions (w ^ k)).Finite :=
      (Finset.finite_toSet (Finset.range n)).biUnion fun k _ ↦ cs.finite_rootInversions (w ^ k)
    exact hunion_fin.subset hsub
  have hrefl_fin : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J}.Finite := by
    let g : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J} → B →₀ ℝ := fun t ↦
      (cs.reflectionOfPosRoot.symm ⟨u * t.val * u⁻¹, t.property.1.conj u⟩).val
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ h
      have hsub : cs.reflectionOfPosRoot.symm ⟨u * t₁.val * u⁻¹, t₁.property.1.conj u⟩ =
          cs.reflectionOfPosRoot.symm ⟨u * t₂.val * u⁻¹, t₂.property.1.conj u⟩ := Subtype.ext h
      have hval := congrArg Subtype.val (cs.reflectionOfPosRoot.symm.injective hsub)
      dsimp only at hval
      have hconj : t₁.val = t₂.val := by
        have h1 := congrArg (fun x ↦ u⁻¹ * x * u) hval
        simpa [mul_assoc] using h1
      exact Subtype.ext hconj
    have hg_maps : ∀ t : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J},
        g t ∈ {β ∈ cs.posGeometricRoots | ψ β = 0} := by
      intro ⟨t, ht_refl, ht_mem⟩
      let β : cs.posGeometricRoots :=
        cs.reflectionOfPosRoot.symm ⟨u * t * u⁻¹, ht_refl.conj u⟩
      refine ⟨β.property, ?_⟩
      have hβ_eq : (cs.reflectionOfPosRoot β : W) = u * t * u⁻¹ :=
        congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨u * t * u⁻¹, ht_refl.conj u⟩)
      have hfix : cs.dualRepresentation (u * t * u⁻¹) ψ = ψ :=
        cs.mem_dualStabilizer_iff.mp (hstab_eq ▸ Subgroup.mem_map.mpr ⟨t, ht_mem, rfl⟩)
      have hstab_eval : cs.dualRepresentation (u * t * u⁻¹) ψ β.val = ψ β.val :=
        LinearMap.congr_fun hfix β.val
      have hβ_root : β.val ∈ cs.geometricRoots :=
          cs.posGeometricRoots_subset_geometricRoots β.property
      rw [cs.dualRepresentation_apply, (ht_refl.conj u).inv, ← hβ_eq,
        cs.geometricRepresentation_reflectionOfPosRoot_apply,
        cs.geometricForm_self_of_mem_geometricRoots hβ_root, mul_one,
        show β.val - (2 : ℝ) • β.val = -β.val by module, map_neg] at hstab_eval
      linarith
    have hsub_fin : Finite {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic J} :=
      have : Finite {β ∈ cs.posGeometricRoots | ψ β = 0} := hzero_fin.to_subtype
      Finite.of_injective (fun t ↦ (⟨g t, hg_maps t⟩ : {β ∈ cs.posGeometricRoots | ψ β = 0}))
        fun t₁ t₂ h ↦ hg_inj (congrArg
          (Subtype.val : {β ∈ cs.posGeometricRoots | ψ β = 0} → B →₀ ℝ) h)
    exact Set.toFinite _
  exact ⟨u, J, finite_parabolic_of_setOf_isReflection_finite cs hrefl_fin, hw_conj⟩

end TorsionParabolic

end PaperLib.CoxeterSystem

/-! ### 3. RACG Exponent-2 Torsion, Simple Centralizers, and Cyclically Reduced Involutions -/

namespace PaperLib.SimpleGraph.RightAngledCoxeterGroup

section Torsion

variable {V : Type*}

private lemma commute_racgSimple_wordProd {Γ : SimpleGraph V} {a : V} {τ : List V}
    (hτ : ∀ j ∈ τ, j = a ∨ Γ.Adj a j) :
    Commute (Γ.racgSimple a) (Γ.rightAngledCoxeterSystem.wordProd τ) := by
  rw [CoxeterSystem.wordProd]
  refine Commute.list_prod_right _ _ fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  rw [← Γ.racgSimple_def]
  rcases hτ j hj with rfl | hadj
  · exact Commute.refl _
  · exact Γ.commute_racgSimple_of_adj hadj

/-- In a Right-Angled Coxeter Group `W(Γ)`, any index set `J : Set V` whose standard parabolic
subgroup `Γ.rightAngledCoxeterSystem.parabolic J` is finite must be a clique in `Γ`. -/
theorem isClique_of_finite_parabolic (Γ : SimpleGraph V) {J : Set V}
    (hfin : Finite (Γ.rightAngledCoxeterSystem.parabolic J)) : Γ.IsClique J := by
  intro i hi j hj hne
  by_contra hnot
  let x : Γ.rightAngledCoxeterSystem.parabolic J :=
    ⟨Γ.racgSimple i * Γ.racgSimple j, by
      rw [Γ.racgSimple_def, Γ.racgSimple_def]
      exact mul_mem (Γ.rightAngledCoxeterSystem.simple_mem_parabolic hi)
        (Γ.rightAngledCoxeterSystem.simple_mem_parabolic hj)⟩
  have hx_fin : IsOfFinOrder x := isOfFinOrder_of_finite x
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr hx_fin
  rw [← Subgroup.orderOf_coe] at hpos
  change 0 < orderOf (Γ.racgSimple i * Γ.racgSimple j) at hpos
  rw [Γ.racgSimple_def, Γ.racgSimple_def,
    Γ.rightAngledCoxeterSystem.orderOf_simple_mul_simple i j,
    Γ.rightAngledCoxeterMatrix_apply_of_not_adj hne hnot] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma pow_two_eq_one_of_mem_parabolic_clique {Γ : SimpleGraph V} {J : Set V}
    (hJ : Γ.IsClique J) {v : Γ.RightAngledCoxeterGroup}
    (hv : v ∈ Γ.rightAngledCoxeterSystem.parabolic J) : v ^ 2 = 1 := by
  obtain ⟨ω, hωJ, rfl⟩ := Γ.rightAngledCoxeterSystem.exists_wordProd_eq_of_mem_parabolic hv
  clear hv
  induction ω with
  | nil => simp
  | cons i σ ih =>
    have hiJ : i ∈ J := hωJ i List.mem_cons_self
    have hσJ : ∀ j ∈ σ, j ∈ J := fun j hj ↦ hωJ j (List.mem_cons_of_mem i hj)
    have hcomm : Commute (Γ.racgSimple i) (Γ.rightAngledCoxeterSystem.wordProd σ) :=
      commute_racgSimple_wordProd fun j hj ↦ by
        rcases eq_or_ne i j with rfl | hij
        · exact Or.inl rfl
        · exact Or.inr (hJ hiJ (hσJ j hj) hij)
    rw [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, Commute.mul_pow hcomm,
      Γ.racgSimple_sq, one_mul, ih hσJ]

/-- **RACG Exponent-2 Torsion Theorem**: every finite-order element `w` of a Right-Angled Coxeter
Group `W(Γ)` satisfies `w ^ 2 = 1`. -/
theorem sq_eq_one_of_isOfFinOrder {Γ : SimpleGraph V} {w : Γ.RightAngledCoxeterGroup}
    (hw : IsOfFinOrder w) : w ^ 2 = 1 := by
  obtain ⟨u, J, hfin, hmem⟩ :=
    PaperLib.CoxeterSystem.exists_conj_mem_parabolic_finite_of_isOfFinOrder
      Γ.rightAngledCoxeterSystem hw
  have hJ : Γ.IsClique J := isClique_of_finite_parabolic Γ hfin
  have hsq : (u⁻¹ * w * u) ^ 2 = 1 := pow_two_eq_one_of_mem_parabolic_clique hJ hmem
  have hconj_sq : u⁻¹ * w ^ 2 * u = 1 := by
    simpa only [sq, mul_assoc, mul_inv_cancel_left] using hsq
  have h1 := congrArg (fun x ↦ u * x * u⁻¹) hconj_sq
  simpa [mul_assoc] using h1

/-- Every nontrivial finite-order element of a Right-Angled Coxeter Group `W(Γ)` has order `2`. -/
theorem orderOf_eq_two_of_isOfFinOrder_ne_one {Γ : SimpleGraph V}
    {w : Γ.RightAngledCoxeterGroup} (hw : IsOfFinOrder w) (hne : w ≠ 1) :
    orderOf w = 2 :=
  orderOf_eq_prime (sq_eq_one_of_isOfFinOrder hw) hne

end Torsion

section SimpleCentralizer

variable {V : Type*}

/-- **Simple-Reflection Centralizer Theorem in RACGs**: in `W(Γ)`, the centralizer of a simple
reflection `Γ.racgSimple a` is the standard parabolic subgroup generated by `a` and its neighbors
`{b | Γ.Adj a b}`. -/
theorem centralizer_racgSimple (Γ : SimpleGraph V) (a : V) :
    Subgroup.centralizer {Γ.racgSimple a} =
      Γ.rightAngledCoxeterSystem.parabolic ({a} ∪ {b : V | Γ.Adj a b}) := by
  let cs := Γ.rightAngledCoxeterSystem
  let S : Set V := {a} ∪ {b : V | Γ.Adj a b}
  refine le_antisymm ?_ (cs.parabolic_le_iff.mpr fun b hb ↦ ?_)
  · intro w hw
    induction hn : cs.length w using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      have hcomm_a : Γ.racgSimple a * w = w * Γ.racgSimple a :=
        Subgroup.mem_centralizer_iff.mp hw (Γ.racgSimple a) rfl
      have hstep : ∀ c : V, c ∈ S → cs.IsLeftDescent w c →
          Γ.racgSimple a * Γ.racgSimple c = Γ.racgSimple c * Γ.racgSimple a →
          w ∈ cs.parabolic S := by
        intro c hcS hdc hcomm_ac
        set w' := Γ.racgSimple c * w
        have hw'_len : cs.length w' < n := by
          have hlt : cs.length (cs.simple c * w) < cs.length w := by
            have hlen := cs.isLeftDescent_iff.mp hdc
            omega
          simpa only [w', Γ.racgSimple_def, hn] using hlt
        have hw'_comm : Γ.racgSimple a * w' = w' * Γ.racgSimple a := by
          calc Γ.racgSimple a * (Γ.racgSimple c * w)
              = (Γ.racgSimple a * Γ.racgSimple c) * w := by rw [mul_assoc]
            _ = (Γ.racgSimple c * Γ.racgSimple a) * w := by rw [hcomm_ac]
            _ = Γ.racgSimple c * (Γ.racgSimple a * w) := by rw [mul_assoc]
            _ = Γ.racgSimple c * (w * Γ.racgSimple a) := by rw [hcomm_a]
            _ = (Γ.racgSimple c * w) * Γ.racgSimple a := by rw [mul_assoc]
        have hw'_cent : w' ∈ Subgroup.centralizer {Γ.racgSimple a} :=
          Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
            rcases Set.mem_singleton_iff.mp hx with rfl
            exact hw'_comm
        have hw'_mem : w' ∈ cs.parabolic S := ih _ hw'_len hw'_cent rfl
        have hw_eq : w = Γ.racgSimple c * w' := by
          rw [show w' = Γ.racgSimple c * w from rfl, ← mul_assoc, Γ.racgSimple_mul_self, one_mul]
        rw [hw_eq, Γ.racgSimple_def]
        exact mul_mem (cs.simple_mem_parabolic hcS) hw'_mem
      rcases eq_or_ne w 1 with rfl | hw1
      · exact one_mem _
      · by_cases hda : cs.IsLeftDescent w a
        · exact hstep a (Set.mem_union_left _ rfl) hda rfl
        · obtain ⟨b, hdb⟩ := cs.exists_leftDescent_of_ne_one hw1
          have hba : b ≠ a := fun h ↦ hda (h ▸ hdb)
          have hlen_wa : cs.length (w * Γ.racgSimple a) = cs.length w + 1 := by
            rw [← hcomm_a, Γ.racgSimple_def]
            exact cs.not_isLeftDescent_iff.mp hda
          have hld_a : cs.IsLeftDescent (w * Γ.racgSimple a) a := by
            rw [cs.isLeftDescent_iff, ← Γ.racgSimple_def, hlen_wa, ← hcomm_a, ← mul_assoc,
              Γ.racgSimple_mul_self, one_mul]
          have hld_b : cs.IsLeftDescent (w * Γ.racgSimple a) b := by
            have hle := cs.length_mul_le (cs.simple b * w) (Γ.racgSimple a)
            have hsb_len : cs.length (cs.simple b * w) + 1 = cs.length w :=
              cs.isLeftDescent_iff.mp hdb
            have hlen_a1 : cs.length (Γ.racgSimple a) = 1 := by
              rw [Γ.racgSimple_def, cs.length_simple]
            rw [cs.isLeftDescent_iff]
            have hlt : cs.length (cs.simple b * (w * Γ.racgSimple a)) <
                cs.length (w * Γ.racgSimple a) := by
              rw [← mul_assoc]
              omega
            have hpar := cs.length_simple_mul (w * Γ.racgSimple a) b
            omega
          have hadj : Γ.Adj a b :=
            Γ.isClique_leftDescentSet (w * Γ.racgSimple a) hld_a hld_b hba.symm
          exact hstep b (Set.mem_union_right _ hadj) hdb (Γ.commute_racgSimple_of_adj hadj).eq
  · refine Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_
    rcases Set.mem_singleton_iff.mp hx with rfl
    rw [← Γ.racgSimple_def]
    rcases hb with rfl | hadj
    · rfl
    · exact (Γ.commute_racgSimple_of_adj hadj).eq

end SimpleCentralizer

end PaperLib.SimpleGraph.RightAngledCoxeterGroup

/-! ### 4. Cyclically Reduced Words in Coxeter Systems -/

namespace PaperLib.CoxeterSystem

section CyclicallyReduced

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A word `ω : List B` is **cyclically reduced** in `cs` if every cyclic rotation `ω.rotate t`
is reduced in `cs`. -/
@[expose] def IsCyclicallyReduced (ω : List B) : Prop :=
  ∀ t : ℕ, cs.IsReduced (ω.rotate t)

/-- Characterization of `PaperLib.CoxeterSystem.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_iff (ω : List B) :
    IsCyclicallyReduced cs ω ↔ ∀ t : ℕ, cs.IsReduced (ω.rotate t) :=
  Iff.rfl

variable {cs}

/-- Every cyclically reduced word is reduced. -/
theorem IsCyclicallyReduced.isReduced {ω : List B} (h : IsCyclicallyReduced cs ω) :
    cs.IsReduced ω := by
  simpa using h 0

/-- Cyclic reducedness is preserved by all cyclic rotations. -/
theorem IsCyclicallyReduced.rotate {ω : List B} (h : IsCyclicallyReduced cs ω) (t : ℕ) :
    IsCyclicallyReduced cs (ω.rotate t) := fun k ↦ by
  rw [List.rotate_rotate]
  exact h (t + k)

/-- Cyclic reducedness is preserved by word reversal. -/
theorem IsCyclicallyReduced.reverse {ω : List B} (h : IsCyclicallyReduced cs ω) :
    IsCyclicallyReduced cs ω.reverse := fun t ↦ by
  rw [List.rotate_reverse, cs.isReduced_reverse_iff]
  exact h (ω.length - t % ω.length)

variable (cs)

/-- Every element `w : W` of a Coxeter system is conjugate to `cs.wordProd ω` for some
cyclically reduced word `ω : List B`. -/
theorem exists_isCyclicallyReduced_conj (w : W) :
    ∃ ω : List B, IsCyclicallyReduced cs ω ∧ IsConj w (cs.wordProd ω) := by
  classical
  have hex : ∃ n : ℕ, ∃ u : W, cs.length (u⁻¹ * w * u) = n :=
    ⟨cs.length (1⁻¹ * w * 1), 1, rfl⟩
  let u₀ : W := (Nat.find_spec hex).choose
  have hu₀_len : cs.length (u₀⁻¹ * w * u₀) = Nat.find hex := (Nat.find_spec hex).choose_spec
  let w₀ : W := u₀⁻¹ * w * u₀
  have hmin : ∀ x : W, cs.length w₀ ≤ cs.length (x⁻¹ * w₀ * x) := fun x ↦ by
    have hx : (u₀ * x)⁻¹ * w * (u₀ * x) = x⁻¹ * w₀ * x := by
      dsimp only [w₀]
      group
    rw [← hx, hu₀_len]
    exact Nat.find_le ⟨u₀ * x, rfl⟩
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced w₀
  refine ⟨ω, fun t ↦ ?_, isConj_iff.mpr ⟨u₀⁻¹, by simp [w₀, ← hprod, mul_assoc]⟩⟩
  let k : ℕ := t % ω.length
  let x : W := cs.wordProd (ω.take k)
  have hrot : ω.rotate t = ω.drop k ++ ω.take k := List.rotate_eq_drop_append_take_mod
  have hw₀_split : w₀ = x * cs.wordProd (ω.drop k) := by
    rw [hprod, ← cs.wordProd_append, List.take_append_drop]
  have hconj_rot : cs.wordProd (ω.rotate t) = x⁻¹ * w₀ * x := by
    rw [hrot, cs.wordProd_append, hw₀_split]
    dsimp only [x]
    group
  have hle_min : (ω.rotate t).length ≤ cs.length (cs.wordProd (ω.rotate t)) := by
    rw [List.length_rotate, ← hω.eq, ← hprod, hconj_rot]
    exact hmin x
  exact le_antisymm (cs.length_wordProd_le (ω.rotate t)) hle_min

end CyclicallyReduced

end PaperLib.CoxeterSystem

/-! ### 5. Cyclically Reduced Involutions in RACGs -/

namespace PaperLib.SimpleGraph.RightAngledCoxeterGroup

section CyclicallyReducedInvolutions

open PaperLib.CoxeterSystem

variable {V : Type*}

private lemma nodup_of_isReduced_of_pairwise_commute {Γ : SimpleGraph V} {ω : List V}
    (hred : Γ.rightAngledCoxeterSystem.IsReduced ω)
    (hcomm : ∀ i ∈ ω, ∀ j ∈ ω, i = j ∨ Γ.Adj i j) : ω.Nodup := by
  induction ω with
  | nil => exact List.nodup_nil
  | cons a σ ih =>
    have hred_σ : Γ.rightAngledCoxeterSystem.IsReduced σ := by simpa using hred.drop 1
    have hcomm_σ : ∀ i ∈ σ, ∀ j ∈ σ, i = j ∨ Γ.Adj i j := fun i hi j hj ↦
      hcomm i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj)
    refine List.nodup_cons.mpr ⟨fun haσ ↦ ?_, ih hred_σ hcomm_σ⟩
    obtain ⟨σ₁, σ₂, rfl⟩ := List.append_of_mem haσ
    have hcomm_a : Commute (Γ.racgSimple a) (Γ.rightAngledCoxeterSystem.wordProd σ₁) :=
      commute_racgSimple_wordProd fun b hb ↦
        (hcomm a List.mem_cons_self b (List.mem_cons_of_mem a (by simp [hb]))).imp Eq.symm id
    have hprod_eq : Γ.rightAngledCoxeterSystem.wordProd (a :: (σ₁ ++ a :: σ₂)) =
        Γ.rightAngledCoxeterSystem.wordProd (σ₁ ++ σ₂) := by
      rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_append,
        CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_append, ← Γ.racgSimple_def,
        ← mul_assoc, hcomm_a.eq, mul_assoc, ← mul_assoc (Γ.racgSimple a),
        Γ.racgSimple_mul_self, one_mul]
    have hlen := Γ.rightAngledCoxeterSystem.length_wordProd_le (σ₁ ++ σ₂)
    rw [← hprod_eq, hred.eq] at hlen
    simp only [List.length_cons, List.length_append] at hlen
    omega

private lemma pairwise_commute_of_isCyclicallyReduced_sq_eq_one {Γ : SimpleGraph V} :
    ∀ n : ℕ, ∀ ω : List V, ω.length = n →
      IsCyclicallyReduced Γ.rightAngledCoxeterSystem ω →
      (Γ.rightAngledCoxeterSystem.wordProd ω) ^ 2 = 1 →
      ∀ i ∈ ω, ∀ j ∈ ω, i = j ∨ Γ.Adj i j := by
  intro n
  induction n with
  | zero =>
    intro ω hlen _ _ i hi
    obtain rfl : ω = [] := List.length_eq_zero_iff.mp hlen
    simp at hi
  | succ n ih =>
    intro ω hlen hcyc hsq
    rcases ω with _ | ⟨a, σ⟩
    · simp at hlen
    · let cs := Γ.rightAngledCoxeterSystem
      let w : Γ.RightAngledCoxeterGroup := cs.wordProd (a :: σ)
      have hred : cs.IsReduced (a :: σ) := hcyc.isReduced
      have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
      have hlen_eq : cs.length (cs.simple a * w) = cs.length (w * cs.simple a) := by
        rw [← cs.length_inv (w * cs.simple a), mul_inv_rev, cs.inv_simple, hw_inv]
      have hrot1_prod : cs.wordProd ((a :: σ).rotate 1) = cs.simple a * w * cs.simple a := by
        rw [List.rotate_cons_succ, List.rotate_zero, cs.wordProd_append, cs.wordProd_singleton]
        dsimp only [w]
        rw [cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
      have hlen_conj : cs.length (cs.simple a * w * cs.simple a) = cs.length w := by
        rw [← hrot1_prod, (hcyc 1).eq, List.length_rotate, hred.eq]
      have hcomm_s : cs.simple a * w = w * cs.simple a :=
        cs.simple_mul_eq_mul_simple_of_length_eq hlen_conj hlen_eq
      have hcomm_a : Γ.racgSimple a * w = w * Γ.racgSimple a := by
        simpa only [Γ.racgSimple_def] using hcomm_s
      have hw_cent : w ∈ Subgroup.centralizer {Γ.racgSimple a} :=
        Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
          rcases Set.mem_singleton_iff.mp hx with rfl
          exact hcomm_a
      rw [centralizer_racgSimple] at hw_cent
      have hmem_a : ∀ j ∈ a :: σ, j = a ∨ Γ.Adj a j := by
        intro j hj
        have hsimple_mem := cs.simple_mem_parabolic_of_isReduced (a :: σ) hred hw_cent j hj
        exact cs.simple_mem_parabolic_iff.mp hsimple_mem
      have hcomm_with_a : ∀ τ : List V, (∀ j ∈ τ, j ∈ σ) →
          Commute (cs.simple a) (cs.wordProd τ) := fun τ hτ ↦ by
        rw [← Γ.racgSimple_def]
        exact commute_racgSimple_wordProd fun j hj ↦
          hmem_a j (List.mem_cons_of_mem a (hτ j hj))
      have hσ_cyc : IsCyclicallyReduced cs σ := by
        intro t
        rcases eq_or_ne σ [] with rfl | hσ_ne
        · simp [CoxeterSystem.IsReduced]
        · let k : ℕ := t % σ.length
          have hk_lt : k < σ.length := Nat.mod_lt t (List.length_pos_of_ne_nil hσ_ne)
          have hk_le : k + 1 ≤ (a :: σ).length := by
            rw [List.length_cons]
            exact Nat.le_succ_of_le (Nat.succ_le_of_lt hk_lt)
          have hrot_ω : (a :: σ).rotate (k + 1) = σ.drop k ++ (a :: σ.take k) := by
            rw [List.rotate_eq_drop_append_take hk_le]
            rfl
          have hrot_σ : σ.rotate t = σ.drop k ++ σ.take k := List.rotate_eq_drop_append_take_mod
          have hcomm_drop : Commute (cs.simple a) (cs.wordProd (σ.drop k)) :=
            hcomm_with_a (σ.drop k) fun j hj ↦ List.mem_of_mem_drop hj
          have hprod_rot : cs.wordProd ((a :: σ).rotate (k + 1)) =
              cs.simple a * cs.wordProd (σ.rotate t) := by
            rw [hrot_ω, cs.wordProd_append, cs.wordProd_cons, ← mul_assoc, ← hcomm_drop.eq,
              mul_assoc, ← cs.wordProd_append, ← hrot_σ]
          have hlen_rot : cs.length (cs.simple a * cs.wordProd (σ.rotate t)) =
              (σ.rotate t).length + 1 := by
            rw [← hprod_rot, (hcyc (k + 1)).eq, List.length_rotate, List.length_cons,
              List.length_rotate]
          have hle_mul := cs.length_mul_le (cs.simple a) (cs.wordProd (σ.rotate t))
          rw [cs.length_simple, hlen_rot] at hle_mul
          exact le_antisymm (cs.length_wordProd_le (σ.rotate t)) (by omega)
      have hσ_sq : (cs.wordProd σ) ^ 2 = 1 := by
        have hσ_eq : cs.wordProd σ = cs.simple a * w := by
          dsimp only [w]
          rw [cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
        rw [hσ_eq, sq, ← mul_assoc, mul_assoc (cs.simple a) w, ← hcomm_s,
          ← mul_assoc (cs.simple a), cs.simple_mul_simple_self, one_mul]
        simpa [sq] using hsq
      have hσ_len : σ.length = n := by simpa using hlen
      have hσ_pair := ih σ hσ_len hσ_cyc hσ_sq
      intro i hi j hj
      rcases List.mem_cons.mp hi with rfl | hiσ <;> rcases List.mem_cons.mp hj with rfl | hjσ
      · exact Or.inl rfl
      · exact (hmem_a j (List.mem_cons_of_mem _ hjσ)).imp Eq.symm id
      · exact (hmem_a i (List.mem_cons_of_mem _ hiσ)).imp id fun h ↦ h.symm
      · exact hσ_pair i hiσ j hjσ

/-- **Cyclically Reduced Involutions in RACGs**: for any cyclically reduced word `ω : List V` in
`W(Γ)`, `(wordProd ω) ^ 2 = 1` if and only if the letters of `ω` pairwise commute in `Γ` (i.e.,
for all `i, j ∈ ω`, `i = j ∨ Γ.Adj i j`). -/
theorem sq_eq_one_iff_pairwise_commute_of_isCyclicallyReduced {Γ : SimpleGraph V} {ω : List V}
    (hω : IsCyclicallyReduced Γ.rightAngledCoxeterSystem ω) :
    (Γ.rightAngledCoxeterSystem.wordProd ω) ^ 2 = 1 ↔
      ∀ i ∈ ω, ∀ j ∈ ω, i = j ∨ Γ.Adj i j := by
  refine ⟨fun hsq ↦ pairwise_commute_of_isCyclicallyReduced_sq_eq_one ω.length ω rfl hω hsq,
    fun hcomm ↦ ?_⟩
  let J : Set V := {i : V | i ∈ ω}
  have hJ : Γ.IsClique J := fun i hi j hj hij ↦ (hcomm i hi j hj).resolve_left hij
  exact pow_two_eq_one_of_mem_parabolic_clique hJ
    (Γ.rightAngledCoxeterSystem.wordProd_mem_parabolic fun _ hi ↦ hi)

/-- For any cyclically reduced word `ω : List V` in `W(Γ)`, `orderOf (wordProd ω) = 2` if and only
if `ω ≠ []` and the letters of `ω` pairwise commute in `Γ`. -/
theorem orderOf_eq_two_iff_of_isCyclicallyReduced {Γ : SimpleGraph V} {ω : List V}
    (hω : IsCyclicallyReduced Γ.rightAngledCoxeterSystem ω) :
    orderOf (Γ.rightAngledCoxeterSystem.wordProd ω) = 2 ↔
      ω ≠ [] ∧ ∀ i ∈ ω, ∀ j ∈ ω, i = j ∨ Γ.Adj i j := by
  refine ⟨fun hord ↦ ⟨?_, ?_⟩, fun ⟨hne, hcomm⟩ ↦ ?_⟩
  · rintro rfl
    simp at hord
  · exact (sq_eq_one_iff_pairwise_commute_of_isCyclicallyReduced hω).mp
      (hord ▸ pow_orderOf_eq_one _)
  · refine orderOf_eq_prime ((sq_eq_one_iff_pairwise_commute_of_isCyclicallyReduced hω).mpr hcomm)
      fun h1 ↦ ?_
    have hlen : ω.length = 0 := by
      rw [← hω.isReduced.eq, h1, Γ.rightAngledCoxeterSystem.length_one]
    exact hne (List.length_eq_zero_iff.mp hlen)

/-- Every cyclically reduced word `ω : List V` in `W(Γ)` whose product satisfies
`(wordProd ω) ^ 2 = 1` has pairwise distinct letters (`ω.Nodup`). -/
theorem nodup_of_isCyclicallyReduced_of_sq_eq_one {Γ : SimpleGraph V} {ω : List V}
    (hω : IsCyclicallyReduced Γ.rightAngledCoxeterSystem ω)
    (hsq : (Γ.rightAngledCoxeterSystem.wordProd ω) ^ 2 = 1) : ω.Nodup :=
  nodup_of_isReduced_of_pairwise_commute hω.isReduced
    ((sq_eq_one_iff_pairwise_commute_of_isCyclicallyReduced hω).mp hsq)

end CyclicallyReducedInvolutions

end PaperLib.SimpleGraph.RightAngledCoxeterGroup

/-! ### 6. Two-Generator Infinite Dihedral Bridge -/

open SimpleGraph

namespace PaperLib.SimpleGraph

section InfiniteDihedralBridge

/-- Canonical group isomorphism between the Right-Angled Coxeter Group on the edgeless graph on
`Fin 2` and `CoxeterMatrix.infiniteDihedral.Group`. -/
noncomputable def botFinTwoEquivInfiniteDihedral :
    (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup ≃* CoxeterMatrix.infiniteDihedral.Group :=
  let hl : CoxeterMatrix.infiniteDihedral.IsLiftable (⊥ : SimpleGraph (Fin 2)).racgSimple :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.infiniteDihedral_apply]
  let fwd : (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup →*
      CoxeterMatrix.infiniteDihedral.Group :=
    (⊥ : SimpleGraph (Fin 2)).racgLift CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple
      (fun i ↦ CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_mul_simple_self i)
      (fun h ↦ False.elim h)
  let bwd : CoxeterMatrix.infiniteDihedral.Group →*
      (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup :=
    CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift
      ⟨(⊥ : SimpleGraph (Fin 2)).racgSimple, hl⟩
  MonoidHom.toMulEquiv fwd bwd
    ((⊥ : SimpleGraph (Fin 2)).racg_hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      dsimp only [fwd, bwd]
      rw [racgLift_racgSimple]
      exact CoxeterSystem.lift_apply_simple CoxeterMatrix.infiniteDihedral.toCoxeterSystem hl i)
    (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.ext_simple fun i ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      dsimp only [fwd, bwd]
      rw [CoxeterSystem.lift_apply_simple CoxeterMatrix.infiniteDihedral.toCoxeterSystem hl i]
      exact (⊥ : SimpleGraph (Fin 2)).racgLift_racgSimple _ _ _ i)

/-- Evaluation of `PaperLib.SimpleGraph.botFinTwoEquivInfiniteDihedral` on a simple reflection. -/
@[simp, grind =]
theorem botFinTwoEquivInfiniteDihedral_racgSimple (i : Fin 2) :
    botFinTwoEquivInfiniteDihedral ((⊥ : SimpleGraph (Fin 2)).racgSimple i) =
      CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i := by
  exact (⊥ : SimpleGraph (Fin 2)).racgLift_racgSimple
    CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple
    (fun j ↦ CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_mul_simple_self j)
    (fun h ↦ False.elim h) i

/-- Evaluation of `PaperLib.SimpleGraph.botFinTwoEquivInfiniteDihedral.symm` on a simple
reflection. -/
@[simp, grind =]
theorem botFinTwoEquivInfiniteDihedral_symm_simple (i : Fin 2) :
    botFinTwoEquivInfiniteDihedral.symm (CoxeterMatrix.infiniteDihedral.simple i) =
      (⊥ : SimpleGraph (Fin 2)).racgSimple i := by
  change botFinTwoEquivInfiniteDihedral.symm
      (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i) = _
  dsimp only [botFinTwoEquivInfiniteDihedral, MonoidHom.toMulEquiv_symm_apply]
  exact CoxeterSystem.lift_apply_simple CoxeterMatrix.infiniteDihedral.toCoxeterSystem _ i

/-- The involutive generator-swap automorphism of
`(⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup` exchanging `racgSimple 0` and `racgSimple 1`. -/
noncomputable def botFinTwoSwap :
    MulAut ((⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup) :=
  let φ : (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup →*
      (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup :=
    (⊥ : SimpleGraph (Fin 2)).racgLift
      (fun i ↦ (⊥ : SimpleGraph (Fin 2)).racgSimple (Equiv.swap (0 : Fin 2) 1 i))
      (fun i ↦ (⊥ : SimpleGraph (Fin 2)).racgSimple_mul_self _)
      (fun h ↦ False.elim h)
  have hcomp : φ.comp φ = MonoidHom.id _ :=
    (⊥ : SimpleGraph (Fin 2)).racg_hom_ext fun i ↦ by
      simp [φ, Equiv.swap_apply_self]
  MonoidHom.toMulEquiv φ φ hcomp hcomp

/-- Evaluation of `PaperLib.SimpleGraph.botFinTwoSwap` on a simple reflection. -/
@[simp, grind =]
theorem botFinTwoSwap_racgSimple (i : Fin 2) :
    botFinTwoSwap ((⊥ : SimpleGraph (Fin 2)).racgSimple i) =
      (⊥ : SimpleGraph (Fin 2)).racgSimple (Equiv.swap (0 : Fin 2) 1 i) := by
  simp [botFinTwoSwap]

/-- `PaperLib.SimpleGraph.botFinTwoSwap` is an involution
(`botFinTwoSwap.symm = botFinTwoSwap`). -/
@[simp, grind =]
theorem botFinTwoSwap_symm : botFinTwoSwap.symm = botFinTwoSwap := by
  dsimp [botFinTwoSwap]
  rfl

private lemma ofSignedLength_two_mul (m : ℤ) :
    CoxeterMatrix.infiniteDihedral.toCoxeterSystem.ofSignedLength (2 * m) =
      (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 0 *
        CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 1) ^ m := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have htwo : cs.ofSignedLength 2 = cs.simple 0 * cs.simple 1 := by
    apply cs.signedLengthEquiv.injective
    rw [cs.signedLengthEquiv_apply, cs.signedLengthEquiv_apply, cs.signedLength_ofSignedLength,
      cs.signedLength_mul, cs.signedLength_simple_zero, cs.signedLength_simple_one]
    norm_num
  have hnat : ∀ k : ℕ, cs.ofSignedLength (2 * (k : ℤ)) = (cs.simple 0 * cs.simple 1) ^ k := by
    intro k
    induction k with
    | zero => simp [cs]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, pow_succ, ← ih, ← htwo,
        cs.ofSignedLength_mul]
      simp only [show (2 * (k : ℤ)) % 2 = 0 by omega, ↓reduceIte]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa only [zpow_natCast] using hnat k
  · rw [mul_neg, zpow_neg, zpow_natCast, ← hnat k]
    change cs.ofSignedLength (-(2 * (k : ℤ))) = (cs.ofSignedLength (2 * (k : ℤ)))⁻¹
    rw [cs.ofSignedLength_inv]
    simp [show (2 * (k : ℤ)) % 2 = 0 by omega]

/-- An element `x : (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup` is inverted by the
generator-swap automorphism `PaperLib.SimpleGraph.botFinTwoSwap` if and only if `x` is an integer
power `(racgSimple 0 * racgSimple 1) ^ m` of the infinite-order translation
`racgSimple 0 * racgSimple 1`. -/
theorem botFinTwoSwap_eq_inv_iff (x : (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup) :
    botFinTwoSwap x = x⁻¹ ↔
      ∃ m : ℤ, x =
        ((⊥ : SimpleGraph (Fin 2)).racgSimple 0 * (⊥ : SimpleGraph (Fin 2)).racgSimple 1) ^ m := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  let e := botFinTwoEquivInfiniteDihedral
  have he_swap : ∀ z : (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup,
      e (botFinTwoSwap z) = cs.infiniteDihedralOpposite (e z) := fun z ↦ by
    induction z using (⊥ : SimpleGraph (Fin 2)).rightAngledCoxeterSystem.simple_induction with
    | one => simp [cs]
    | simple i =>
      rw [← (⊥ : SimpleGraph (Fin 2)).racgSimple_def]
      fin_cases i
      · dsimp
        rw [botFinTwoSwap_racgSimple, Equiv.swap_apply_left,
          botFinTwoEquivInfiniteDihedral_racgSimple, botFinTwoEquivInfiniteDihedral_racgSimple,
          cs.infiniteDihedralOpposite_simple_zero]
      · dsimp
        rw [botFinTwoSwap_racgSimple, Equiv.swap_apply_right,
          botFinTwoEquivInfiniteDihedral_racgSimple, botFinTwoEquivInfiniteDihedral_racgSimple,
          cs.infiniteDihedralOpposite_simple_one]
    | mul z₁ z₂ ih₁ ih₂ =>
      rw [map_mul, map_mul, ih₁, ih₂]
      apply cs.signedLengthEquiv.injective
      rw [cs.signedLengthEquiv_apply, cs.signedLengthEquiv_apply, map_mul e z₁ z₂,
        cs.signedLength_infiniteDihedralOpposite, cs.signedLength_mul, cs.signedLength_mul,
        cs.signedLength_infiniteDihedralOpposite, cs.signedLength_infiniteDihedralOpposite]
      split_ifs at * <;> omega
  have heq_iff : botFinTwoSwap x = x⁻¹ ↔
      cs.infiniteDihedralOpposite (e x) = (e x)⁻¹ := by
    rw [← e.injective.eq_iff, he_swap, map_inv]
  rw [heq_iff, ← cs.signedLength_eq_iff, cs.signedLength_infiniteDihedralOpposite,
    cs.signedLength_inv]
  have hpow_eq : ∀ m : ℤ,
      e (((⊥ : SimpleGraph (Fin 2)).racgSimple 0 * (⊥ : SimpleGraph (Fin 2)).racgSimple 1) ^ m) =
        (cs.simple 0 * cs.simple 1) ^ m := fun m ↦ by
    rw [map_zpow, map_mul, botFinTwoEquivInfiniteDihedral_racgSimple,
      botFinTwoEquivInfiniteDihedral_racgSimple]
  constructor
  · intro hlen
    have heven : cs.signedLength (e x) % 2 = 0 := by
      by_contra hodd
      rw [ite_eq_right hodd] at hlen
      have h0 : cs.signedLength (e x) = 0 := by omega
      exact hodd (by simp [h0])
    refine ⟨cs.signedLength (e x) / 2, e.injective ?_⟩
    rw [hpow_eq, ← ofSignedLength_two_mul,
      show 2 * (cs.signedLength (e x) / 2) = cs.signedLength (e x) by omega,
      cs.ofSignedLength_signedLength]
  · rintro ⟨m, rfl⟩
    have hx_len : cs.signedLength
        (e (((⊥ : SimpleGraph (Fin 2)).racgSimple 0 *
          (⊥ : SimpleGraph (Fin 2)).racgSimple 1) ^ m)) = 2 * m := by
      rw [hpow_eq, ← ofSignedLength_two_mul, cs.signedLength_ofSignedLength]
    rw [hx_len]
    simp [show (2 * m) % 2 = 0 by omega]

end InfiniteDihedralBridge

end PaperLib.SimpleGraph

/-! ### 7. Concrete Non-RACG and Non-Cyclically-Reduced Sharpness Examples -/

namespace PaperLib.CoxeterSystem

/-- **Non-RACG sharpness theorem**: on `TauCeti.permCoxeterSystem 3` (`S₃`, type `A₂`), the
element `s 0 * s 1` has finite order `3` (so `IsOfFinOrder` holds yet `(s 0 * s 1) ^ 2 ≠ 1`), and
`[0, 1]` is cyclically reduced of length `2` without satisfying `(wordProd [0, 1]) ^ 2 = 1`. -/
theorem not_sq_eq_one_permCoxeterSystem_three :
    let cs := TauCeti.permCoxeterSystem 3
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsOfFinOrder (cs.simple 0 * cs.simple 1) ∧
      orderOf (cs.simple 0 * cs.simple 1) = 3 ∧
      (cs.simple 0 * cs.simple 1) ^ 2 ≠ 1 ∧
      IsCyclicallyReduced cs [0, 1] := by
  let cs := TauCeti.permCoxeterSystem 3
  have hord : orderOf (cs.simple 0 * cs.simple 1) = 3 := by
    rw [cs.orderOf_simple_mul_simple 0 1]
    exact TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)
  have hfin : IsOfFinOrder (cs.simple 0 * cs.simple 1) :=
    orderOf_pos_iff.mp (by omega)
  have hne : (cs.simple 0 * cs.simple 1) ^ 2 ≠ 1 := fun hsq ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one hsq
    rw [hord] at hdvd
    omega
  have hred01 : cs.IsReduced [0, 1] := by
    simpa [CoxeterSystem.alternatingWord] using
      cs.isReduced_alternatingWord (M := CoxeterMatrix.A 2) (i := (0 : Fin 2)) (i' := 1) (m := 2)
        (.inl (by rw [TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)]; decide))
  have hred10 : cs.IsReduced [1, 0] := by
    simpa [CoxeterSystem.alternatingWord] using
      cs.isReduced_alternatingWord (M := CoxeterMatrix.A 2) (i := (1 : Fin 2)) (i' := 0) (m := 2)
        (.inl (by rw [TauCeti.coxeterMatrixA_eq_three (Or.inr rfl)]; decide))
  have hcyc : IsCyclicallyReduced cs [0, 1] := fun t ↦ by
    rw [← List.rotate_mod [0, 1] t]
    have hlen2 : ([0, 1] : List (Fin 2)).length = 2 := rfl
    have hlt := Nat.mod_lt t (show 0 < ([0, 1] : List (Fin 2)).length by decide)
    rw [hlen2] at hlt
    have hmod : t % ([0, 1] : List (Fin 2)).length = 0 ∨
        t % ([0, 1] : List (Fin 2)).length = 1 := by
      rw [hlen2]
      omega
    rcases hmod with h | h <;> rw [h]
    · simpa using hred01
    · simpa using hred10
  exact ⟨inferInstance, hfin, hord, hne, hcyc⟩

/-- **Non-cyclically-reduced involution sharpness theorem**: in `CoxeterMatrix.infiniteDihedral`,
the word `[0, 1, 0]` is reduced and spells an involution of order `2`, yet `[0, 1, 0]` is not
cyclically reduced (its rotation `[1, 0, 0]` fails reducedness), whereas its conjugate `[1]` is
cyclically reduced of order `2`. -/
theorem not_isCyclicallyReduced_involution_infiniteDihedral :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    cs.IsReduced [0, 1, 0] ∧
      (cs.wordProd [0, 1, 0]) ^ 2 = 1 ∧
      orderOf (cs.wordProd [0, 1, 0]) = 2 ∧
      ¬ IsCyclicallyReduced cs [0, 1, 0] ∧
      IsCyclicallyReduced cs [1] ∧
      IsConj (cs.wordProd [0, 1, 0]) (cs.wordProd [1]) ∧
      orderOf (cs.wordProd [1]) = 2 := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hred : cs.IsReduced [0, 1, 0] := by
    simpa [CoxeterSystem.dihedralAltWord_zero, CoxeterSystem.alternatingWord] using
      cs.isReduced_infiniteDihedral_dihedralAltWord 0 3
  have hconj : IsConj (cs.wordProd [0, 1, 0]) (cs.wordProd [1]) := by
    rw [isConj_iff]
    refine ⟨cs.simple 0, ?_⟩
    simp [CoxeterSystem.wordProd, mul_assoc]
  have hsq : (cs.wordProd [0, 1, 0]) ^ 2 = 1 := by
    rw [sq, CoxeterSystem.wordProd, List.map_cons, List.map_cons, List.map_singleton,
      List.prod_cons, List.prod_cons, List.prod_singleton]
    calc cs.simple 0 * (cs.simple 1 * cs.simple 0) * (cs.simple 0 * (cs.simple 1 * cs.simple 0))
        = cs.simple 0 * cs.simple 1 * (cs.simple 0 * cs.simple 0) * cs.simple 1 * cs.simple 0 := by
          simp only [mul_assoc]
      _ = cs.simple 0 * (cs.simple 1 * cs.simple 1) * cs.simple 0 := by
          simp [cs.simple_mul_simple_self, mul_assoc]
      _ = 1 := by simp [cs.simple_mul_simple_self]
  have hne : cs.wordProd [0, 1, 0] ≠ 1 := fun h1 ↦ by
    have hlen := hred.eq
    rw [h1, cs.length_one] at hlen
    simp at hlen
  have hord : orderOf (cs.wordProd [0, 1, 0]) = 2 := orderOf_eq_prime hsq hne
  have hnot_cyc : ¬ IsCyclicallyReduced cs [0, 1, 0] := by
    intro hcyc
    have hrot := (hcyc 1).eq
    have hprod_rot : cs.wordProd (([0, 1, 0] : List (Fin 2)).rotate 1) = cs.simple 1 := by
      simp [CoxeterSystem.wordProd, cs.simple_mul_simple_self]
    rw [hprod_rot, cs.length_simple, List.length_rotate] at hrot
    simp at hrot
  have hcyc1 : IsCyclicallyReduced cs [1] := fun t ↦ by
    rw [List.rotate_singleton, CoxeterSystem.IsReduced, cs.wordProd_singleton, cs.length_simple,
      List.length_singleton]
  have hord1 : orderOf (cs.wordProd [1]) = 2 := by
    rw [cs.wordProd_singleton]
    exact cs.orderOf_simple 1
  exact ⟨hred, hsq, hord, hnot_cyc, hcyc1, hconj, hord1⟩

end PaperLib.CoxeterSystem

end
