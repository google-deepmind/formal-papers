/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.UpperLower.Antichain
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.StanleyDepth.MonomialCone

import Mathlib.Data.Finsupp.PWO

/-!
# Riquier–Janet–Thomas Cone Partitions and Monomial Bounding Boxes

Order-theoretic and combinatorial decomposition of upper and lower sets in `σ →₀ ℕ` into disjoint
affine variable cones (`MvPolynomial.MemExponentCone`) via Riquier–Janet–Thomas clamping. All
results are proved under standard Lean axioms.

1. **Minimal exponents** — `UpperSet.minimalExponents` extracts minimal elements of
   `U : UpperSet (σ →₀ ℕ)`, coincides with `(U.minimalAntichain : Set (σ →₀ ℕ))`, is finite under
   `[Finite σ]` (Dickson's lemma), and is uniquely characterized as the antichain generating `U`.
2. **Riquier cone partitions** — Under `[Fintype σ]`, clamping onto the coordinatewise supremum `b`
   of `U.minimalExponents` partitions a nonempty `U` (`UpperSet.exists_riquier_conePartition`) with
   a unique `Finset.univ` cone (`UpperSet.unique_univ_of_isExponentConePartition`), and similarly
   for nonzero monomial ideals (`MvPolynomial.IsMonomialIdeal.exists_riquier_conePartition`).
3. **Bounding boxes and complement partitions** — `LowerSet.extremeCorner` and
   `LowerSet.boundingBox` give the least box containing a finite lower set `O`
   (`LowerSet.isLeast_boundingBox`). Under `[Fintype σ]`, `LowerSet.expandedBoundingBox` and
   `LowerSet.freeDirections` partition `Set.univ`
   (`LowerSet.exists_conePartition_univ_expandedBoundingBox`) and `(O : Set (σ →₀ ℕ))ᶜ`
   (`LowerSet.exists_conePartition_compl_expandedBoundingBox`).
4. **Concrete `Fin 2` witnesses** — `MvPolynomial.exists_riquier_conePartition_monomialWitnessIdeal`
   and `LowerSet.exists_boundingBox_expandedBoundingBox_separation` give explicit `Fin 2` cone
   partitions and strict box separations.

## Main definitions

- `UpperSet.minimalExponents`: minimal exponent set of an upper set in `σ →₀ ℕ`.
- `LowerSet.extremeCorner`, `LowerSet.boundingBox`: coordinatewise supremum and principal bounding
  box of a lower set.
- `LowerSet.expandedBoundingBox`, `LowerSet.freeDirections`: expanded bounding box and
  Riquier–Janet free coordinate directions.

## Main results

- `UpperSet.finite_minimalExponents`, `UpperSet.eq_minimalExponents_iff`: Dickson finiteness and
  antichain characterization of minimal exponents.
- `UpperSet.unique_univ_of_isExponentConePartition`, `UpperSet.exists_riquier_conePartition`,
  `MvPolynomial.minimalExponents_monomialUpperSet`,
  `MvPolynomial.IsMonomialIdeal.exists_riquier_conePartition`: Riquier–Janet–Thomas cone partitions
  for nonempty upper sets and nonzero monomial ideals.
- `LowerSet.extremeCorner_apply_of_finite`, `LowerSet.le_boundingBox_of_finite`,
  `LowerSet.isLeast_boundingBox`, `LowerSet.mem_freeDirections_expandedBoundingBox_iff`,
  `LowerSet.freeDirections_expandedBoundingBox_eq_empty_of_mem_boundingBox`: bounding box and
  free-direction face characterizations.
- `LowerSet.exists_conePartition_univ_expandedBoundingBox`,
  `LowerSet.exists_conePartition_compl_expandedBoundingBox`: cone partitions of `Set.univ` and of
  the complement of a finite lower set.
- `MvPolynomial.exists_riquier_conePartition_monomialWitnessIdeal`,
  `LowerSet.exists_boundingBox_expandedBoundingBox_separation`: explicit `Fin 2` separation
  witnesses.

## References

- Werner M. Seiler, *Involution: The Formal Theory of Differential Equations and its Applications
  in Computer Algebra*, Springer-Verlag, Berlin, 2010, doi:10.1007/978-3-642-01287-7.
- Werner M. Seiler, *A combinatorial approach to involution and δ-regularity II: structure analysis
  of polynomial modules with Pommaret bases*, Applicable Algebra in Engineering, Communication and
  Computing, 2009, doi:10.1007/s00200-009-0101-9.
- Bernd Sturmfels, *Gröbner Bases and Convex Polytopes*, American Mathematical Society, Providence,
  RI, 1995, doi:10.1090/ulect/008.
* Jan Snellman, *Generating functions for borders*, arXiv:0710.5415 (2007) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### 1. Shared clamping partition lemma for box-closed upper sets -/

section ClampingPartition

private lemma finite_Iic_finsupp {σ : Type*} (c : σ →₀ ℕ) : (Set.Iic c).Finite := by
  classical
  let φ : (σ →₀ ℕ) → (↥c.support → ℕ) := fun α i ↦ α i.val
  have hpi : (Set.pi Set.univ fun i : c.support ↦ {n : ℕ | n ≤ c i.val}).Finite :=
    Set.Finite.pi fun i ↦ Set.finite_le_nat (c i.val)
  have himg : (φ '' Set.Iic c).Finite := by
    refine hpi.subset ?_; rintro _ ⟨α, hα, rfl⟩ i _; exact hα i.val
  refine himg.of_finite_image fun α hα β hβ heq ↦ ?_
  ext j
  by_cases hj : j ∈ c.support
  · exact congr_fun heq ⟨j, hj⟩
  · have hcj : c j = 0 := Finsupp.notMem_support_iff.mp hj
    have hαj : α j ≤ 0 := hcj ▸ hα j
    have hβj : β j ≤ 0 := hcj ▸ hβ j
    omega

private lemma exists_clamped_conePartition {σ : Type*} [Fintype σ]
    {E : Set (σ →₀ ℕ)} (hE_upper : IsUpperSet E) (c : σ →₀ ℕ)
    (hclamp : ∀ γ ∈ E, γ ⊓ c ∈ E) :
    ∃ (m : ℕ) (u : Fin m → (σ →₀ ℕ)),
      Function.Injective u ∧ Set.range u = Set.Iic c ∩ E ∧
      MvPolynomial.IsExponentConePartition E u (fun j ↦ by
        classical
        exact Finset.univ.filter fun i : σ ↦ u j i = c i) := by
  classical
  have hB_fin : (Set.Iic c ∩ E).Finite := (finite_Iic_finsupp c).subset Set.inter_subset_left
  let B : Finset (σ →₀ ℕ) := hB_fin.toFinset
  let e : Fin B.card ≃ ↥B := B.equivFin.symm
  let u : Fin B.card → (σ →₀ ℕ) := fun j ↦ (e j).val
  refine ⟨B.card, u, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · ext α; refine ⟨?_, fun hα ↦ ⟨e.symm ⟨α, hB_fin.mem_toFinset.mpr hα⟩, ?_⟩⟩
    · rintro ⟨j, rfl⟩; exact hB_fin.mem_toFinset.mp (e j).property
    · change (e (e.symm ⟨α, _⟩)).val = α; simp
  · refine MvPolynomial.isExponentConePartition_iff.mpr ⟨?_, ?_⟩
    · intro j γ hγ
      exact hE_upper (MvPolynomial.memExponentCone_iff.mp hγ).1
        (hB_fin.mem_toFinset.mp (e j).property).2
    · intro γ hγ
      have hu₀B : γ ⊓ c ∈ B :=
        hB_fin.mem_toFinset.mpr ⟨Set.mem_Iic.mpr inf_le_right, hclamp γ hγ⟩
      let j₀ : Fin B.card := e.symm ⟨γ ⊓ c, hu₀B⟩
      have hj₀_eq : u j₀ = γ ⊓ c := by
        change (e (e.symm ⟨γ ⊓ c, hu₀B⟩)).val = γ ⊓ c; simp
      refine ⟨j₀, MvPolynomial.memExponentCone_iff.mpr ⟨hj₀_eq ▸ inf_le_left, fun k hk ↦ ?_⟩, ?_⟩
      · rw [hj₀_eq, Finsupp.inf_apply] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        rw [hj₀_eq, Finsupp.inf_apply]; omega
      · intro j hj
        obtain ⟨hj_le, hj_dir⟩ := MvPolynomial.memExponentCone_iff.mp hj
        have hj_le_c : u j ≤ c := (hB_fin.mem_toFinset.mp (e j).property).1
        have huj_eq : u j = γ ⊓ c := by
          ext i; rw [Finsupp.inf_apply]
          refine le_antisymm (le_min (hj_le i) (hj_le_c i)) ?_
          by_cases hi : u j i < γ i
          · rw [(Finset.mem_filter.mp (hj_dir i hi)).2]; exact min_le_right _ _
          · exact (min_le_left _ _).trans (not_lt.mp hi)
        exact Subtype.val_injective.comp e.injective (huj_eq.trans hj₀_eq.symm)

end ClampingPartition

/-! ### 2. Minimal exponents and Riquier cone partitions for upper sets -/

namespace UpperSet

section MinimalExponents
variable {σ : Type*}

/-- The set `{α : σ →₀ ℕ | Minimal (· ∈ U) α}` of coordinatewise minimal exponents of an upper
set `U : UpperSet (σ →₀ ℕ)`. -/
@[expose] def minimalExponents (U : UpperSet (σ →₀ ℕ)) : Set (σ →₀ ℕ) :=
  {α : σ →₀ ℕ | Minimal (· ∈ U) α}

/-- Definitional unfolding of `UpperSet.minimalExponents`. -/
lemma minimalExponents_def (U : UpperSet (σ →₀ ℕ)) :
    U.minimalExponents = {α : σ →₀ ℕ | Minimal (· ∈ U) α} := by rfl

/-- Membership criterion for `UpperSet.minimalExponents`. -/
@[simp, grind =] lemma mem_minimalExponents_iff {U : UpperSet (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ U.minimalExponents ↔ Minimal (· ∈ U) α := by rfl

/-- `U.minimalExponents` coincides with the underlying set of `U.minimalAntichain`. -/
theorem minimalExponents_eq_coe_minimalAntichain (U : UpperSet (σ →₀ ℕ)) :
    U.minimalExponents = (U.minimalAntichain : Set (σ →₀ ℕ)) := by
  rw [minimalExponents_def, coe_minimalAntichain]

/-- Every minimal exponent of `U` belongs to `U`. -/
theorem minimalExponents_subset (U : UpperSet (σ →₀ ℕ)) :
    U.minimalExponents ⊆ (U : Set (σ →₀ ℕ)) := fun _ hα ↦ hα.prop

/-- `U.minimalExponents` is an antichain under coordinatewise domination `≤`. -/
theorem isAntichain_minimalExponents (U : UpperSet (σ →₀ ℕ)) :
    IsAntichain (· ≤ ·) U.minimalExponents := by
  rw [minimalExponents_eq_coe_minimalAntichain]; exact U.minimalAntichain.isAntichain

/-- Every element of `U : UpperSet (σ →₀ ℕ)` lies above at least one minimal exponent of `U`. -/
theorem exists_minimalExponents_le {U : UpperSet (σ →₀ ℕ)} {α : σ →₀ ℕ} (hα : α ∈ U) :
    ∃ g ∈ U.minimalExponents, g ≤ α := by
  obtain ⟨g, hgα, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) α hα
  exact ⟨g, hmin, hgα⟩

/-- Every upper set `U : UpperSet (σ →₀ ℕ)` equals the upper closure of `U.minimalExponents`. -/
theorem upperClosure_minimalExponents (U : UpperSet (σ →₀ ℕ)) :
    upperClosure U.minimalExponents = U := by
  rw [minimalExponents_eq_coe_minimalAntichain]; exact U.upperClosure_minimalAntichain

/-- `U.minimalExponents` is nonempty if and only if `U` is nonempty. -/
theorem minimalExponents_nonempty_iff {U : UpperSet (σ →₀ ℕ)} :
    U.minimalExponents.Nonempty ↔ (U : Set (σ →₀ ℕ)).Nonempty :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.prop⟩, fun ⟨_, hα⟩ ↦
    let ⟨g, hg, _⟩ := exists_minimalExponents_le hα; ⟨g, hg⟩⟩

/-- The empty upper set `⊤` has empty minimal exponent set. -/
@[simp] theorem minimalExponents_top : (⊤ : UpperSet (σ →₀ ℕ)).minimalExponents = ∅ := by
  ext; simp

/-- The universal upper set `⊥` has `{0}` as its minimal exponent set. -/
@[simp] theorem minimalExponents_bot : (⊥ : UpperSet (σ →₀ ℕ)).minimalExponents = {0} := by
  ext α; rw [mem_minimalExponents_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ le_antisymm (h.le_of_le (mem_bot : (0 : σ →₀ ℕ) ∈ (⊥ : UpperSet _))
    zero_le) zero_le, ?_⟩
  rintro rfl; exact ⟨mem_bot, fun _ _ _ ↦ zero_le⟩

/-- **Dickson's lemma for exponent upper sets.** When `[Finite σ]`, `U.minimalExponents` is
finite. -/
theorem finite_minimalExponents [Finite σ] (U : UpperSet (σ →₀ ℕ)) :
    U.minimalExponents.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain U.isAntichain_minimalExponents

/-- Characterization of `U.minimalExponents`: a subset `G ⊆ U` equals `U.minimalExponents` iff
`G` is an antichain such that every element of `U` lies above some element of `G`. -/
theorem eq_minimalExponents_iff (U : UpperSet (σ →₀ ℕ)) {G : Set (σ →₀ ℕ)} :
    (G ⊆ (U : Set (σ →₀ ℕ)) ∧ IsAntichain (· ≤ ·) G ∧ ∀ α ∈ U, ∃ g ∈ G, g ≤ α) ↔
      G = U.minimalExponents := by
  refine ⟨fun ⟨hsub, hanti, hcov⟩ ↦ Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro g hg; refine mem_minimalExponents_iff.mpr ⟨hsub hg, fun α hα hαg ↦ ?_⟩
    obtain ⟨g', hg', hg'α⟩ := hcov α hα
    obtain rfl : g' = g := hanti.eq hg' hg (hg'α.trans hαg)
    exact hg'α
  · intro α hα; obtain ⟨g, hg, hgα⟩ := hcov α hα.prop
    obtain rfl : g = α := le_antisymm hgα (hα.le_of_le (hsub hg) hgα); exact hg
  · rintro rfl; exact ⟨U.minimalExponents_subset, U.isAntichain_minimalExponents,
      fun _ hα ↦ U.exists_minimalExponents_le hα⟩

end MinimalExponents

section RiquierPartition
variable {σ : Type*}

/-- Any exponent cone partition of an upper set `U : UpperSet (σ →₀ ℕ)` in finitely many variables
contains at most one cone whose free-variable set is all of `Finset.univ`. -/
theorem unique_univ_of_isExponentConePartition [Fintype σ] {U : UpperSet (σ →₀ ℕ)}
    {m : ℕ} {u : Fin m → (σ →₀ ℕ)} {S : Fin m → Finset σ}
    (hP : MvPolynomial.IsExponentConePartition (U : Set (σ →₀ ℕ)) u S)
    {j₁ j₂ : Fin m} (h₁ : S j₁ = Finset.univ) (h₂ : S j₂ = Finset.univ) : j₁ = j₂ := by
  have hmem₁ : MvPolynomial.MemExponentCone (u j₁) (S j₁) (u j₁ + u j₂) :=
    MvPolynomial.memExponentCone_iff.mpr ⟨le_self_add, fun k _ ↦ h₁ ▸ Finset.mem_univ k⟩
  have hmem₂ : MvPolynomial.MemExponentCone (u j₂) (S j₂) (u j₁ + u j₂) :=
    MvPolynomial.memExponentCone_iff.mpr ⟨le_add_self, fun k _ ↦ h₂ ▸ Finset.mem_univ k⟩
  obtain ⟨_, _, hj_uniq⟩ := hP.2 (u j₁ + u j₂) (hP.1 j₁ (u j₁ + u j₂) hmem₁)
  exact (hj_uniq j₁ hmem₁).trans (hj_uniq j₂ hmem₂).symm

/-- **Riquier–Janet–Thomas cone partition for nonempty exponent upper sets.** Every nonempty upper
set `U : UpperSet (σ →₀ ℕ)` in finitely many variables admits a disjoint exponent cone partition
with a unique full-dimensional cone `S j = Finset.univ`. -/
theorem exists_riquier_conePartition [Fintype σ] {U : UpperSet (σ →₀ ℕ)}
    (hU : (U : Set (σ →₀ ℕ)).Nonempty) :
    ∃ (m : ℕ) (u : Fin m → (σ →₀ ℕ)) (S : Fin m → Finset σ),
      MvPolynomial.IsExponentConePartition (U : Set (σ →₀ ℕ)) u S ∧
        ∃! j : Fin m, S j = Finset.univ := by
  classical
  let b : σ →₀ ℕ := U.finite_minimalExponents.toFinset.sup id
  have hg_le_b : ∀ g ∈ U.minimalExponents, g ≤ b :=
    fun _ hg ↦ Finset.le_sup (f := id) (U.finite_minimalExponents.mem_toFinset.mpr hg)
  have hb_mem : b ∈ (U : Set (σ →₀ ℕ)) := by
    obtain ⟨_, hα₀⟩ := hU; obtain ⟨g₀, hg₀, _⟩ := U.exists_minimalExponents_le hα₀
    exact U.upper (hg_le_b g₀ hg₀) hg₀.prop
  have hclamp : ∀ γ ∈ (U : Set (σ →₀ ℕ)), γ ⊓ b ∈ (U : Set (σ →₀ ℕ)) := by
    intro γ hγ; obtain ⟨g, hg, hgγ⟩ := U.exists_minimalExponents_le hγ
    exact U.upper (le_inf hgγ (hg_le_b g hg)) hg.prop
  obtain ⟨m, u, _, hu_range, hP⟩ := exists_clamped_conePartition U.upper' b hclamp
  let S : Fin m → Finset σ := fun j ↦ Finset.univ.filter fun i : σ ↦ u j i = b i
  obtain ⟨j₀, hj₀⟩ : b ∈ Set.range u := hu_range ▸ ⟨Set.mem_Iic.mpr le_rfl, hb_mem⟩
  have hj₀_univ : S j₀ = Finset.univ := by ext i; simp [S, hj₀]
  exact ⟨m, u, S, hP, j₀, hj₀_univ, fun j hj ↦
    unique_univ_of_isExponentConePartition hP hj hj₀_univ⟩

end RiquierPartition

end UpperSet

/-! ### 3. Riquier cone partitions for nonzero monomial ideals -/

namespace MvPolynomial

/-- `UpperSet.minimalExponents (monomialUpperSet I)` coincides with
`MvPolynomial.minimalMonomialExponents I`. -/
lemma minimalExponents_monomialUpperSet {σ R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) :
    (monomialUpperSet I).minimalExponents = minimalMonomialExponents I := by
  rw [UpperSet.minimalExponents_def, minimalMonomialExponents_def]

/-- **Riquier cone partition for nonzero monomial ideals.** Every nonzero monomial ideal `I` in
finitely many variables over a nontrivial commutative semiring admits a disjoint exponent cone
partition of `monomialUpperSet I` with a unique full-variable cone `S j = Finset.univ`. -/
theorem IsMonomialIdeal.exists_riquier_conePartition {σ R : Type*} [Fintype σ] [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    ∃ (m : ℕ) (u : Fin m → (σ →₀ ℕ)) (S : Fin m → Finset σ),
      IsExponentConePartition (monomialUpperSet I : Set (σ →₀ ℕ)) u S ∧
        ∃! j : Fin m, S j = Finset.univ := by
  have hneU : (monomialUpperSet I : Set (σ →₀ ℕ)).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have htop : monomialUpperSet I = monomialUpperSet (⊥ : Ideal (MvPolynomial σ R)) := by
      rw [monomialUpperSet_bot]; exact UpperSet.ext hempty
    have hbot : IsMonomialIdeal (⊥ : Ideal (MvPolynomial σ R)) := isMonomialIdeal_bot
    apply hne
    rw [← hI.idealOfUpperSet_monomialUpperSet, htop, hbot.idealOfUpperSet_monomialUpperSet]
  exact UpperSet.exists_riquier_conePartition hneU

end MvPolynomial

/-! ### 4. Extreme corners, bounding boxes, and complement cone partitions for lower sets -/

namespace LowerSet

section ExtremeCorner
variable {σ : Type*}

/-- The coordinatewise extreme corner of a lower set `O : LowerSet (σ →₀ ℕ)`: when `O` is
finite, the pointwise supremum `hO.toFinset.sup id`; otherwise `0`. -/
@[expose] noncomputable def extremeCorner (O : LowerSet (σ →₀ ℕ)) : σ →₀ ℕ := by
  classical exact if hO : (O : Set (σ →₀ ℕ)).Finite then hO.toFinset.sup id else 0

/-- Definitional unfolding of `LowerSet.extremeCorner`. -/
lemma extremeCorner_def (O : LowerSet (σ →₀ ℕ)) :
    O.extremeCorner = (by
      classical exact if hO : (O : Set (σ →₀ ℕ)).Finite then hO.toFinset.sup id else 0) := by
  rfl

/-- On a finite lower set `O`, `O.extremeCorner` equals `hO.toFinset.sup id`. -/
lemma extremeCorner_eq_sup_of_finite {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Finite) :
    O.extremeCorner = hO.toFinset.sup id := by
  classical rw [extremeCorner_def]; split_ifs; rfl

/-- On an infinite lower set `O`, `O.extremeCorner` defaults to `0`. -/
lemma extremeCorner_of_not_finite {O : LowerSet (σ →₀ ℕ)} (hO : ¬ (O : Set (σ →₀ ℕ)).Finite) :
    O.extremeCorner = 0 := by
  classical rw [extremeCorner_def]; split_ifs; rfl

private lemma finset_sup_id_apply (F : Finset (σ →₀ ℕ)) (i : σ) :
    (F.sup id) i = F.sup (fun α : σ →₀ ℕ ↦ α i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; rfl
  | @insert α F hα ih =>
      rw [Finset.sup_insert, Finset.sup_insert, id_eq, Finsupp.sup_apply, ih]

/-- For a finite lower set `O` and every `i : σ`, `O.extremeCorner i` equals
`sSup ((fun α : σ →₀ ℕ ↦ α i) '' (O : Set (σ →₀ ℕ)))`. -/
theorem extremeCorner_apply_of_finite {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Finite)
    (i : σ) :
    O.extremeCorner i = sSup ((fun α : σ →₀ ℕ ↦ α i) '' (O : Set (σ →₀ ℕ))) := by
  rw [extremeCorner_eq_sup_of_finite hO, finset_sup_id_apply]
  rcases hO.toFinset.eq_empty_or_nonempty with hFe | hFne
  · have hOe : (O : Set (σ →₀ ℕ)) = ∅ := by rw [← hO.coe_toFinset, hFe, Finset.coe_empty]
    rw [hFe, hOe, Set.image_empty, Finset.sup_empty, bot_eq_zero]; simp
  · obtain ⟨α₀, hα₀F, hα₀⟩ := Finset.exists_mem_eq_sup _ hFne (fun α : σ →₀ ℕ ↦ α i)
    have hα₀O : α₀ ∈ O := hO.mem_toFinset.mp hα₀F
    have hS_bdd : BddAbove ((fun α : σ →₀ ℕ ↦ α i) '' (O : Set (σ →₀ ℕ))) :=
      (hO.image (fun α : σ →₀ ℕ ↦ α i)).bddAbove
    rw [hα₀]
    refine le_antisymm (le_csSup hS_bdd ⟨α₀, hα₀O, rfl⟩) (csSup_le ⟨α₀ i, ⟨α₀, hα₀O, rfl⟩⟩ ?_)
    rintro _ ⟨α, hαO, rfl⟩; rw [← hα₀]
    exact Finset.le_sup (f := fun β : σ →₀ ℕ ↦ β i) (hO.mem_toFinset.mpr hαO)

/-- The extreme corner of the empty lower set `⊥` is `0`. -/
@[simp] theorem extremeCorner_bot : (⊥ : LowerSet (σ →₀ ℕ)).extremeCorner = 0 := by
  rw [extremeCorner_eq_sup_of_finite (by simp)]
  simp only [coe_bot, Set.Finite.toFinset_empty, Finset.sup_empty]; rfl

/-- Every element `α` of a finite lower set `O` satisfies `α i ≤ O.extremeCorner i`. -/
theorem le_extremeCorner_of_mem {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Finite)
    {α : σ →₀ ℕ} (hα : α ∈ O) (i : σ) : α i ≤ O.extremeCorner i := by
  rw [extremeCorner_eq_sup_of_finite hO]
  exact Finset.le_sup (f := id) (hO.mem_toFinset.mpr hα) i

/-- Every nonempty finite lower set `O` attains its extreme corner in each coordinate `i : σ`. -/
theorem exists_mem_eq_extremeCorner_apply {O : LowerSet (σ →₀ ℕ)}
    (hO_ne : (O : Set (σ →₀ ℕ)).Nonempty) (hO_fin : (O : Set (σ →₀ ℕ)).Finite) (i : σ) :
    ∃ α ∈ O, α i = O.extremeCorner i := by
  obtain ⟨α₀, hα₀⟩ := hO_ne
  obtain ⟨α, hαF, hα⟩ := Finset.exists_mem_eq_sup _
    ⟨α₀, hO_fin.mem_toFinset.mpr hα₀⟩ (fun β : σ →₀ ℕ ↦ β i)
  exact ⟨α, hO_fin.mem_toFinset.mp hαF,
    by rw [extremeCorner_eq_sup_of_finite hO_fin, finset_sup_id_apply, hα]⟩

/-- The principal bounding box `LowerSet.Iic O.extremeCorner` of a lower set `O`. -/
@[expose] noncomputable def boundingBox (O : LowerSet (σ →₀ ℕ)) : LowerSet (σ →₀ ℕ) :=
  LowerSet.Iic O.extremeCorner

/-- Definitional unfolding of `LowerSet.boundingBox`. -/
lemma boundingBox_def (O : LowerSet (σ →₀ ℕ)) :
    O.boundingBox = LowerSet.Iic O.extremeCorner := by rfl

/-- Underlying set of `LowerSet.boundingBox O`. -/
@[simp, norm_cast, grind =] lemma coe_boundingBox (O : LowerSet (σ →₀ ℕ)) :
    (O.boundingBox : Set (σ →₀ ℕ)) = Set.Iic O.extremeCorner := by rfl

/-- Every bounding box `O.boundingBox` is finite. -/
theorem finite_boundingBox (O : LowerSet (σ →₀ ℕ)) : (O.boundingBox : Set (σ →₀ ℕ)).Finite := by
  rw [coe_boundingBox]; exact finite_Iic_finsupp O.extremeCorner

/-- Membership in `O.boundingBox` is coordinatewise boundedness by `O.extremeCorner`. -/
@[simp, grind =] lemma mem_boundingBox_iff_le_extremeCorner {O : LowerSet (σ →₀ ℕ)}
    {α : σ →₀ ℕ} : α ∈ O.boundingBox ↔ α ≤ O.extremeCorner := by
  rw [boundingBox_def, LowerSet.mem_Iic_iff]

/-- Coordinatewise membership characterization of `O.boundingBox`. -/
theorem mem_boundingBox_iff {O : LowerSet (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ O.boundingBox ↔ ∀ i : σ, α i ≤ O.extremeCorner i :=
  mem_boundingBox_iff_le_extremeCorner.trans Finsupp.le_def

/-- Every finite lower set `O` is contained in its bounding box `O.boundingBox`. -/
theorem le_boundingBox_of_finite {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Finite) :
    O ≤ O.boundingBox :=
  fun _ hα ↦ mem_boundingBox_iff.mpr fun i ↦ le_extremeCorner_of_mem hO hα i

/-- For a nonempty finite lower set `O`, `O.extremeCorner` is the least exponent `u` such that
`(O : Set (σ →₀ ℕ)) ⊆ Set.Iic u`. -/
theorem isLeast_boundingBox {O : LowerSet (σ →₀ ℕ)} (hO_ne : (O : Set (σ →₀ ℕ)).Nonempty)
    (hO_fin : (O : Set (σ →₀ ℕ)).Finite) :
    IsLeast {u : σ →₀ ℕ | (O : Set (σ →₀ ℕ)) ⊆ Set.Iic u} O.extremeCorner := by
  refine ⟨fun _ hα ↦ mem_boundingBox_iff_le_extremeCorner.mp
    (le_boundingBox_of_finite hO_fin hα), fun u hu i ↦ ?_⟩
  obtain ⟨α, hα, hαi⟩ := exists_mem_eq_extremeCorner_apply hO_ne hO_fin i
  exact hαi ▸ hu hα i

end ExtremeCorner

section ExpandedBoundingBox
variable {σ : Type*} [Fintype σ]

/-- The expanded bounding box `LowerSet.Iic (O.extremeCorner + 1)` obtained by shifting
`O.extremeCorner` by `1` in every coordinate. -/
@[expose] noncomputable def expandedBoundingBox (O : LowerSet (σ →₀ ℕ)) : LowerSet (σ →₀ ℕ) :=
  LowerSet.Iic (O.extremeCorner + Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))

/-- Definitional unfolding of `LowerSet.expandedBoundingBox`. -/
lemma expandedBoundingBox_def (O : LowerSet (σ →₀ ℕ)) :
    O.expandedBoundingBox =
      LowerSet.Iic (O.extremeCorner + Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) := by rfl

/-- Underlying set of `LowerSet.expandedBoundingBox O`. -/
@[simp, norm_cast, grind =] lemma coe_expandedBoundingBox (O : LowerSet (σ →₀ ℕ)) :
    (O.expandedBoundingBox : Set (σ →₀ ℕ)) =
      Set.Iic (O.extremeCorner + Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) := by rfl

/-- Every expanded bounding box `O.expandedBoundingBox` is finite. -/
theorem finite_expandedBoundingBox (O : LowerSet (σ →₀ ℕ)) :
    (O.expandedBoundingBox : Set (σ →₀ ℕ)).Finite := by
  rw [coe_expandedBoundingBox]; exact finite_Iic_finsupp _

/-- `O.boundingBox` is contained in `O.expandedBoundingBox`. -/
theorem boundingBox_le_expandedBoundingBox (O : LowerSet (σ →₀ ℕ)) :
    O.boundingBox ≤ O.expandedBoundingBox := by
  intro α hα
  change α ∈ O.boundingBox at hα; rw [mem_boundingBox_iff_le_extremeCorner] at hα
  change α ∈ O.expandedBoundingBox; rw [expandedBoundingBox_def, LowerSet.mem_Iic_iff]
  exact hα.trans le_self_add

/-- Coordinatewise membership characterization of `O.expandedBoundingBox`. -/
@[simp, grind =] theorem mem_expandedBoundingBox_iff {O : LowerSet (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ O.expandedBoundingBox ↔ ∀ i : σ, α i ≤ O.extremeCorner i + 1 := by
  rw [expandedBoundingBox_def, LowerSet.mem_Iic_iff, Finsupp.le_def]
  simp [add_apply]

/-- Every finite lower set `O` is contained in `O.expandedBoundingBox`. -/
theorem le_expandedBoundingBox_of_finite {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Finite) : O ≤ O.expandedBoundingBox :=
  (le_boundingBox_of_finite hO).trans (boundingBox_le_expandedBoundingBox O)

/-- The set of free (Riquier–Janet) coordinate directions at `u` relative to a lower set
`C : LowerSet (σ →₀ ℕ)`: those variables `i : σ` for which `u + single i 1 ∉ C`. -/
@[expose] noncomputable def freeDirections (C : LowerSet (σ →₀ ℕ)) (u : σ →₀ ℕ) : Finset σ := by
  classical exact Finset.univ.filter fun i : σ ↦ u + Finsupp.single i 1 ∉ C

/-- Definitional unfolding of `LowerSet.freeDirections`. -/
lemma freeDirections_def (C : LowerSet (σ →₀ ℕ)) (u : σ →₀ ℕ) :
    C.freeDirections u = (by
      classical exact Finset.univ.filter fun i : σ ↦ u + Finsupp.single i 1 ∉ C) := by rfl

/-- Membership characterization for `LowerSet.freeDirections`. -/
@[simp, grind =] theorem mem_freeDirections_iff {C : LowerSet (σ →₀ ℕ)} {u : σ →₀ ℕ} {i : σ} :
    i ∈ C.freeDirections u ↔ u + Finsupp.single i 1 ∉ C := by
  classical rw [freeDirections_def, Finset.mem_filter]; simp

/-- Inside `O.expandedBoundingBox`, a direction `i` is free at `u` iff
`u i = O.extremeCorner i + 1`, i.e., `u` lies on the upper face of the expanded box. -/
theorem mem_freeDirections_expandedBoundingBox_iff {O : LowerSet (σ →₀ ℕ)} {u : σ →₀ ℕ}
    (hu : u ∈ O.expandedBoundingBox) {i : σ} :
    i ∈ O.expandedBoundingBox.freeDirections u ↔ u i = O.extremeCorner i + 1 := by
  have hu' := mem_expandedBoundingBox_iff.mp hu
  rw [mem_freeDirections_iff, mem_expandedBoundingBox_iff]
  refine ⟨fun hnot ↦ ?_, fun heq hmem ↦ ?_⟩
  · by_contra hne
    apply hnot; intro k
    by_cases hk : k = i
    · subst hk; rw [add_apply, Finsupp.single_eq_same]; have := hu' k; omega
    · rw [add_apply, Finsupp.single_eq_of_ne hk, add_zero]; exact hu' k
  · have := hmem i; rw [add_apply, Finsupp.single_eq_same, heq] at this; omega

/-- At every point `u ∈ O.boundingBox`, `O.expandedBoundingBox.freeDirections u` is empty. -/
theorem freeDirections_expandedBoundingBox_eq_empty_of_mem_boundingBox {O : LowerSet (σ →₀ ℕ)}
    {u : σ →₀ ℕ} (hu : u ∈ O.boundingBox) :
    O.expandedBoundingBox.freeDirections u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_freeDirections_expandedBoundingBox_iff (boundingBox_le_expandedBoundingBox O hu)] at hi
  have := mem_boundingBox_iff.mp hu i
  omega

private lemma freeDirections_expandedBoundingBox_eq_filter {O : LowerSet (σ →₀ ℕ)}
    {u : σ →₀ ℕ} (hu : u ∈ O.expandedBoundingBox) :
    O.expandedBoundingBox.freeDirections u = (by
      classical
      exact Finset.univ.filter fun i : σ ↦
        u i = (O.extremeCorner + (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) : σ →₀ ℕ)) i) := by
  classical
  ext i
  rw [mem_freeDirections_expandedBoundingBox_iff hu, Finset.mem_filter]
  simp

private lemma isExponentConePartition_freeDirections
    {O : LowerSet (σ →₀ ℕ)} {E : Set (σ →₀ ℕ)} {m : ℕ} {u : Fin m → (σ →₀ ℕ)}
    (hbox : ∀ j : Fin m, u j ∈ O.expandedBoundingBox)
    (hP : MvPolynomial.IsExponentConePartition E u (fun j ↦ by
      classical
      exact Finset.univ.filter fun i : σ ↦
        u j i = (O.extremeCorner + (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) : σ →₀ ℕ)) i)) :
    MvPolynomial.IsExponentConePartition E u
      (fun j ↦ O.expandedBoundingBox.freeDirections (u j)) := by
  have hS_pt : ∀ j : Fin m, O.expandedBoundingBox.freeDirections (u j) = (by
      classical
      exact Finset.univ.filter fun i : σ ↦
        u j i = (O.extremeCorner + (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) : σ →₀ ℕ)) i) :=
    fun j ↦ freeDirections_expandedBoundingBox_eq_filter (hbox j)
  refine MvPolynomial.isExponentConePartition_iff.mpr ⟨fun j γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [hS_pt j] at hγ; exact hP.1 j γ hγ
  · obtain ⟨j, hj, hj_uniq⟩ := hP.2 γ hγ
    exact ⟨j, by dsimp only; rw [hS_pt j]; exact hj,
      fun k hk ↦ hj_uniq k (by dsimp only at hk ⊢; rwa [← hS_pt k])⟩

/-- The expanded bounding box `O.expandedBoundingBox` together with
`O.expandedBoundingBox.freeDirections` gives a finite disjoint exponent cone partition of
`Set.univ` with a unique full-variable cone. -/
theorem exists_conePartition_univ_expandedBoundingBox (O : LowerSet (σ →₀ ℕ)) :
    ∃ (m : ℕ) (u : Fin m → (σ →₀ ℕ)),
      Function.Injective u ∧
      Set.range u = (O.expandedBoundingBox : Set (σ →₀ ℕ)) ∧
      MvPolynomial.IsExponentConePartition Set.univ u
        (fun j ↦ O.expandedBoundingBox.freeDirections (u j)) ∧
      ∃! j : Fin m, O.expandedBoundingBox.freeDirections (u j) = Finset.univ := by
  classical
  let c : σ →₀ ℕ := O.extremeCorner + Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  obtain ⟨m, u, hu_inj, hu_range, hP⟩ :=
    exists_clamped_conePartition isUpperSet_univ c (fun _ _ ↦ Set.mem_univ _)
  have hu_box : ∀ j : Fin m, u j ∈ O.expandedBoundingBox := fun j ↦
    mem_expandedBoundingBox_iff.mpr fun i ↦ by
      have hmem : u j ∈ Set.Iic c ∩ Set.univ := hu_range ▸ ⟨j, rfl⟩
      simpa [c, add_apply] using hmem.1 i
  obtain ⟨j₀, hj₀⟩ : c ∈ Set.range u := hu_range ▸ ⟨Set.mem_Iic.mpr le_rfl, Set.mem_univ _⟩
  have hj₀_univ : O.expandedBoundingBox.freeDirections (u j₀) = Finset.univ := by
    rw [freeDirections_expandedBoundingBox_eq_filter (hu_box j₀)]; ext i; simp [hj₀, c]
  refine ⟨m, u, hu_inj, ?_, isExponentConePartition_freeDirections hu_box hP, j₀, hj₀_univ,
    fun j hj ↦ hu_inj ((Finsupp.ext fun i ↦ ?_).trans hj₀.symm)⟩
  · rw [hu_range, Set.inter_univ, coe_expandedBoundingBox]
  · have hi := (mem_freeDirections_expandedBoundingBox_iff (hu_box j)).mp
      (hj ▸ Finset.mem_univ i)
    simpa [c, add_apply] using hi

/-- **Riquier–Janet complement cone partition of a finite lower set.** If `O : LowerSet (σ →₀ ℕ)`
is finite in finitely many variables, then `(O.expandedBoundingBox : Set _) \ (O : Set _)` indexes
a disjoint exponent cone partition of `(O : Set (σ →₀ ℕ))ᶜ` using
`O.expandedBoundingBox.freeDirections`. -/
theorem exists_conePartition_compl_expandedBoundingBox {O : LowerSet (σ →₀ ℕ)}
    (hO_fin : (O : Set (σ →₀ ℕ)).Finite) :
    ∃ (m : ℕ) (u : Fin m → (σ →₀ ℕ)),
      Function.Injective u ∧
      Set.range u = (O.expandedBoundingBox : Set (σ →₀ ℕ)) \ (O : Set (σ →₀ ℕ)) ∧
      MvPolynomial.IsExponentConePartition ((O : Set (σ →₀ ℕ))ᶜ) u
        (fun j ↦ O.expandedBoundingBox.freeDirections (u j)) := by
  classical
  let c : σ →₀ ℕ := O.extremeCorner + Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hclamp : ∀ γ ∈ (O : Set (σ →₀ ℕ))ᶜ, γ ⊓ c ∈ (O : Set (σ →₀ ℕ))ᶜ := by
    intro γ hγ hmem; apply hγ
    have hle : γ ⊓ c ≤ O.extremeCorner := le_boundingBox_of_finite hO_fin hmem
    have hEq : γ ⊓ c = γ := by
      ext i; have hi := hle i; rw [Finsupp.inf_apply] at hi ⊢
      have hci : c i = O.extremeCorner i + 1 := by simp [c, add_apply]
      rw [hci] at hi ⊢; omega
    rwa [← hEq]
  obtain ⟨m, u, hu_inj, hu_range, hP⟩ := exists_clamped_conePartition O.lower'.compl c hclamp
  have hu_box : ∀ j : Fin m, u j ∈ O.expandedBoundingBox := fun j ↦
    mem_expandedBoundingBox_iff.mpr fun i ↦ by
      have hmem : u j ∈ Set.Iic c ∩ (O : Set (σ →₀ ℕ))ᶜ := hu_range ▸ ⟨j, rfl⟩
      simpa [c, add_apply] using hmem.1 i
  refine ⟨m, u, hu_inj, ?_, isExponentConePartition_freeDirections hu_box hP⟩
  rw [Set.sdiff_eq, coe_expandedBoundingBox]
  exact hu_range

end ExpandedBoundingBox

end LowerSet

/-! ### 5. Concrete `Fin 2` non-vacuity and separation witnesses -/

section Witnesses

private lemma exists_mem_support_add_single_le_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (m : Fin 2 →₀ ℕ) :
    (∃ i ∈ (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b : Fin 2 →₀ ℕ).support,
        (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b : Fin 2 →₀ ℕ) i ≤ m i) ↔
      a ≤ m 0 ∨ b ≤ m 1 := by
  refine ⟨fun ⟨i, _, hle⟩ ↦ by fin_cases i <;> [left; right] <;> simpa using hle, ?_⟩
  rintro (h0 | h1)
  · exact ⟨0, by simp [ha], by simpa using h0⟩
  · exact ⟨1, by simp [hb], by simpa using h1⟩

private lemma mem_monomialUpperSet_witness_iff {m : Fin 2 →₀ ℕ} :
    m ∈ MvPolynomial.monomialUpperSet MvPolynomial.monomialWitnessIdeal ↔
      2 ≤ m 0 ∨ (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ 3 ≤ m 1 := by
  rw [MvPolynomial.monomialWitnessIdeal_eq_inf, MvPolynomial.monomialUpperSet_inf,
    UpperSet.mem_sup_iff, MvPolynomial.monomialWitnessPure₁_def,
    MvPolynomial.monomialWitnessPure₂_def,
    MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff,
    MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff,
    exists_mem_support_add_single_le_iff (by decide) (by decide),
    exists_mem_support_add_single_le_iff (by decide) (by decide)]
  omega

/-- Concrete `Fin 2` Riquier cone partition and separation witness on
`MvPolynomial.monomialWitnessIdeal = (X 0 ^ 2, X 0 * X 1, X 1 ^ 3)`: it admits an explicit 3-cone
partition with a unique `Finset.univ` cone, and no 2-cone partition can have two `Finset.univ`
cones. -/
theorem MvPolynomial.exists_riquier_conePartition_monomialWitnessIdeal :
    (∃ (u : Fin 3 → (Fin 2 →₀ ℕ)) (S : Fin 3 → Finset (Fin 2)),
      IsExponentConePartition
        (monomialUpperSet monomialWitnessIdeal : Set (Fin 2 →₀ ℕ)) u S ∧
        ∃! j : Fin 3, S j = Finset.univ) ∧
    (∀ (u : Fin 2 → (Fin 2 →₀ ℕ)) (S : Fin 2 → Finset (Fin 2)),
      S 0 = Finset.univ → S 1 = Finset.univ →
      ¬ IsExponentConePartition
        (monomialUpperSet monomialWitnessIdeal : Set (Fin 2 →₀ ℕ)) u S) := by
  refine ⟨⟨![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 3],
    ![{0}, Finset.univ, {1}], isExponentConePartition_iff.mpr ⟨?_, ?_⟩,
    ⟨1, rfl, fun j hj ↦ by fin_cases j <;> simp at hj ⊢⟩⟩,
    fun u S h0 h1 hP ↦
      absurd (UpperSet.unique_univ_of_isExponentConePartition hP h0 h1) (by decide)⟩
  · intro j γ hγ
    rw [SetLike.mem_coe, mem_monomialUpperSet_witness_iff]
    obtain ⟨hle, _⟩ := memExponentCone_iff.mp hγ
    fin_cases j
    · exact Or.inl (by simpa using hle 0)
    · exact Or.inr (Or.inl ⟨by simpa using hle 0, by simpa using hle 1⟩)
    · exact Or.inr (Or.inr (by simpa using hle 1))
  · intro γ hγ
    rw [SetLike.mem_coe, mem_monomialUpperSet_witness_iff] at hγ
    by_cases hγ1 : γ 1 = 0
    · refine ⟨0, memExponentCone_iff.mpr ⟨fun k ↦ by fin_cases k <;> simp; omega,
        fun k hk ↦ by fin_cases k <;> [exact Finset.mem_singleton_self 0; simp [hγ1] at hk]⟩, ?_⟩
      intro j hj; fin_cases j
      · rfl
      · exfalso; have := (memExponentCone_iff.mp hj).1 1; simp [hγ1] at this
      · exfalso; have := (memExponentCone_iff.mp hj).2 0 (by simp; omega); simp at this
    · by_cases hγ0 : γ 0 = 0
      · refine ⟨2, memExponentCone_iff.mpr ⟨fun k ↦ by fin_cases k <;> simp; omega,
          fun k hk ↦ by
            fin_cases k <;> [simp [hγ0] at hk; exact Finset.mem_singleton_self 1]⟩, ?_⟩
        intro j hj; fin_cases j
        · exfalso; have := (memExponentCone_iff.mp hj).2 1 (by simp; omega); simp at this
        · exfalso; have := (memExponentCone_iff.mp hj).1 0; simp [hγ0] at this
        · rfl
      · refine ⟨1, memExponentCone_iff.mpr ⟨fun k ↦ by fin_cases k <;> simp <;> omega,
          fun k _ ↦ by fin_cases k <;> simp⟩, ?_⟩
        intro j hj; fin_cases j
        · exfalso; have := (memExponentCone_iff.mp hj).2 1 (by simp; omega); simp at this
        · rfl
        · exfalso; have := (memExponentCone_iff.mp hj).2 0 (by simp; omega); simp at this

/-- Concrete `Fin 2` separation witness for `LowerSet.extremeCorner`, `LowerSet.boundingBox`,
`LowerSet.expandedBoundingBox`, and `LowerSet.freeDirections` on the finite lower set
`(MvPolynomial.monomialUpperSet MvPolynomial.monomialWitnessIdeal).compl`, separating
`O < O.boundingBox < O.expandedBoundingBox` and realizing all four free-direction subsets
`∅`, `{0}`, `{1}`, and `Finset.univ`. -/
theorem LowerSet.exists_boundingBox_expandedBoundingBox_separation :
    ∃ O : LowerSet (Fin 2 →₀ ℕ),
      (O : Set (Fin 2 →₀ ℕ)).Nonempty ∧ (O : Set (Fin 2 →₀ ℕ)).Finite ∧
      O.extremeCorner = Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ∧
      O < O.boundingBox ∧ O.boundingBox < O.expandedBoundingBox ∧
      O.expandedBoundingBox.freeDirections (Finsupp.single 0 1 + Finsupp.single 1 2) = ∅ ∧
      O.expandedBoundingBox.freeDirections (Finsupp.single 0 2) = {0} ∧
      O.expandedBoundingBox.freeDirections (Finsupp.single 1 3) = {1} ∧
      O.expandedBoundingBox.freeDirections (Finsupp.single 0 2 + Finsupp.single 1 3) =
        Finset.univ := by
  let O : LowerSet (Fin 2 →₀ ℕ) :=
    (MvPolynomial.monomialUpperSet MvPolynomial.monomialWitnessIdeal).compl
  have hO_iff : ∀ α : Fin 2 →₀ ℕ,
      α ∈ O ↔ ¬ (2 ≤ α 0 ∨ (1 ≤ α 0 ∧ 1 ≤ α 1) ∨ 3 ≤ α 1) :=
    fun _ ↦ not_congr mem_monomialUpperSet_witness_iff
  have hO_ne : (O : Set (Fin 2 →₀ ℕ)).Nonempty := ⟨0, (hO_iff 0).mpr (by simp)⟩
  have hO_sub : (O : Set (Fin 2 →₀ ℕ)) ⊆
      Set.Iic (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2) := fun α hα i ↦ by
    have := (hO_iff α).mp hα; fin_cases i <;> simp <;> omega
  have hO_fin : (O : Set (Fin 2 →₀ ℕ)).Finite :=
    (finite_Iic_finsupp (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2)).subset hO_sub
  have hc_eq : O.extremeCorner = Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 := by
    have hle_c := (isLeast_boundingBox hO_ne hO_fin).2 hO_sub
    have hc0 : 1 ≤ O.extremeCorner 0 := by
      simpa using le_extremeCorner_of_mem hO_fin ((hO_iff (Finsupp.single 0 1)).mpr (by simp)) 0
    have hc1 : 2 ≤ O.extremeCorner 1 := by
      simpa using le_extremeCorner_of_mem hO_fin ((hO_iff (Finsupp.single 1 2)).mpr (by simp)) 1
    ext i; fin_cases i
    · have := hle_c 0; simp at this ⊢; omega
    · have := hle_c 1; simp at this ⊢; omega
  have h12_box : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ∈ O.boundingBox :=
    mem_boundingBox_iff_le_extremeCorner.mpr hc_eq.symm.le
  have h23_exp : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 3 ∈ O.expandedBoundingBox := by
    rw [mem_expandedBoundingBox_iff, hc_eq]; intro i; fin_cases i <;> simp
  have h20_exp : Finsupp.single (0 : Fin 2) 2 ∈ O.expandedBoundingBox := by
    rw [mem_expandedBoundingBox_iff, hc_eq]; intro i; fin_cases i <;> simp
  have h03_exp : Finsupp.single (1 : Fin 2) 3 ∈ O.expandedBoundingBox := by
    rw [mem_expandedBoundingBox_iff, hc_eq]; intro i; fin_cases i <;> simp
  refine ⟨O, hO_ne, hO_fin, hc_eq,
    lt_of_le_not_ge (le_boundingBox_of_finite hO_fin) fun hge ↦ by
      have := (hO_iff _).mp (hge h12_box); simp at this,
    lt_of_le_not_ge (boundingBox_le_expandedBoundingBox O) fun hge ↦ by
      have := mem_boundingBox_iff.mp (hge h23_exp) 0; rw [hc_eq] at this; simp at this,
    freeDirections_expandedBoundingBox_eq_empty_of_mem_boundingBox h12_box, ?_, ?_, ?_⟩
  · ext i; rw [mem_freeDirections_expandedBoundingBox_iff h20_exp, hc_eq]; fin_cases i <;> simp
  · ext i; rw [mem_freeDirections_expandedBoundingBox_iff h03_exp, hc_eq]; fin_cases i <;> simp
  · ext i; rw [mem_freeDirections_expandedBoundingBox_iff h23_exp, hc_eq]; fin_cases i <;> simp

end Witnesses
