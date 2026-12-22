module

public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.Algebra
public import Mathlib.Algebra.DirectSum.Idempotents

import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Descent Intervals, Norton's Basis, and Projective Decompositions of 0-Hecke Algebras

For a finite Coxeter system `cs : CoxeterSystem M W` (`[Finite W]`) and commutative ring `R`, this
module constructs parabolic longest elements `PaperLib.CoxeterSystem.parabolicLongestElement cs J`,
proves each right-descent class `PaperLib.CoxeterSystem.rightDescentClass cs I` equals
`[α_I, β_I]_L` (matching `Composition n` in type `A`), develops Norton's basis
`PaperLib.ZeroHeckeAlgebra.nortonElem` and its left-action law, establishes the direct-sum
decomposition into projective left ideals `PaperLib.ZeroHeckeAlgebra.nortonIdeal` with complete
orthogonal idempotents `PaperLib.ZeroHeckeAlgebra.nortonIdempotent`, and computes all classes,
Norton elements, and idempotents on `Equiv.Perm (Fin 3)` (`CoxeterMatrix.A 2`).

## Main definitions

* `PaperLib.CoxeterSystem.parabolicLongestElement`, `PaperLib.CoxeterSystem.rightDescentClass`,
  `PaperLib.CoxeterSystem.descentMin`, `PaperLib.CoxeterSystem.descentMax`,
  `PaperLib.CoxeterSystem.sigmaRightDescentClassEquiv`,
  `PaperLib.CoxeterSystem.compositionSubsetEquiv`,
  `PaperLib.CoxeterSystem.compositionRightDescentClassEquiv`:
  parabolic longest elements, right-descent classes, extremal elements, and type-`A` composition
  bijections.
* `PaperLib.ZeroHeckeAlgebra.nortonElem`, `PaperLib.ZeroHeckeAlgebra.nortonCoeff`,
  `PaperLib.ZeroHeckeAlgebra.basisNorton`, `PaperLib.ZeroHeckeAlgebra.nortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.nortonIdealBasis`, `PaperLib.ZeroHeckeAlgebra.nortonDirectSumEquiv`,
  `PaperLib.ZeroHeckeAlgebra.nortonIdempotent`:
  Norton basis elements, projective left ideals, direct-sum decomposition, and Norton idempotents.

## Main results

* `PaperLib.CoxeterSystem.parabolicLongestElement_leftWeakLE_iff`,
  `PaperLib.CoxeterSystem.rightDescentSet_longestElement_mul`,
  `PaperLib.CoxeterSystem.leftWeakLE_longestElement_mul_parabolicLongestElement_iff`,
  `PaperLib.CoxeterSystem.mem_rightDescentClass_iff_leftWeakLE`,
  `PaperLib.CoxeterSystem.rightDescentClass_nonempty`,
  `PaperLib.CoxeterSystem.rightDescentClass_injective`:
  left-weak interval characterization of right-descent classes.
* `PaperLib.CoxeterSystem.natCard_composition`, `PaperLib.CoxeterSystem.natCard_set_fin`:
  type-`A` composition and boundary-subset cardinalities (`2 ^ (n - 1)`).
* `PaperLib.ZeroHeckeAlgebra.nortonElem_eq_piW_add_sum`,
  `PaperLib.ZeroHeckeAlgebra.linearIndependent_nortonElem`,
  `PaperLib.ZeroHeckeAlgebra.span_range_nortonElem`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_nortonElem_of_isLeftDescent`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_nortonElem_of_not_isLeftDescent_of_eq`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_nortonElem_of_not_isLeftDescent_of_ne`:
  length-unitriangularity, basis property, and Norton's left multiplication rule.
* `PaperLib.ZeroHeckeAlgebra.nortonElem_eq_piW_mul_descentMin`,
  `PaperLib.ZeroHeckeAlgebra.finrank_nortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.iSupIndep_nortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.iSup_nortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.isInternal_nortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.completeOrthogonalIdempotents_nortonIdempotent`,
  `PaperLib.ZeroHeckeAlgebra.span_singleton_nortonIdempotent`:
  free bases of Norton ideals, internal direct-sum decomposition, and complete orthogonal
  idempotents.
* `PaperLib.ZeroHeckeAlgebra.permThree_rightDescentClass_empty`,
  `PaperLib.ZeroHeckeAlgebra.permThree_nortonIdempotent_eq_nortonElem_descentMin`,
  `PaperLib.ZeroHeckeAlgebra.permThree_completeOrthogonalIdempotents_nortonElem_descentMin`:
  explicit type `A₂` right-descent classes, Norton elements, and extremal idempotent identity.

## References

* P. N. Norton, *0-Hecke algebras*, J. Austral. Math. Soc. Ser. A **27** (1979), 337–357,
  doi:10.1017/s1446788700012453.
* R. W. Carter, *Representation theory of the 0-Hecke algebra*, J. Algebra **104** (1986),
  89–103, doi:10.1016/0021-8693(86)90238-3.
* D. Krob and J.-Y. Thibon, *Noncommutative symmetric functions IV: quantum linear groups and Hecke
  algebras at q = 0*, J. Algebraic Combin. **6** (1997), 339–376, doi:10.1023/a:1008673127310.
* M. Fayers, *0-Hecke algebras of finite Coxeter groups*, J. Pure Appl. Algebra **199** (2005),
  27–41, doi:10.1016/j.jpaa.2004.12.001.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer, 2005, doi:10.1007/3-540-27596-7.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  Oxford University Press, 2000, doi:10.1093/oso/9780198502500.001.0001.
* Hasan Arslan, *A New Approach to a Theorem of Eng*, arXiv:2001.04022 (2020) (source licensed
  under CC BY 4.0).

## Tags

zero-Hecke algebra, Norton basis, right-descent class, projective ideal, orthogonal idempotent
-/

public section

namespace PaperLib

open scoped DirectSum
open _root_.CoxeterSystem

namespace CoxeterSystem
section ParabolicLongestElement
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]

/-- The **parabolic longest element** `w_{0, J}` of `cs.parabolic J` in a finite Coxeter system. -/
noncomputable def parabolicLongestElement (J : Set B) : W := ((cs.parabolicSystem J).longestElement)

/-- Definitional unfolding of `cs.parabolicLongestElement J` via `cs.parabolicSystem J`. -/
theorem parabolicLongestElement_def (J : Set B) :
    parabolicLongestElement cs J = (cs.parabolicSystem J).longestElement := (rfl)

/-- `cs.parabolicLongestElement J` lies in the standard parabolic subgroup `cs.parabolic J`. -/
theorem parabolicLongestElement_mem_parabolic (J : Set B) :
    parabolicLongestElement cs J ∈ cs.parabolic J :=
        ((cs.parabolicSystem J).longestElement).property

/-- The parabolic longest element of the empty subset is `1`. -/
@[simp, grind =] theorem parabolicLongestElement_empty : parabolicLongestElement cs ∅ = 1 :=
  Subgroup.mem_bot.mp (cs.parabolic_empty ▸ parabolicLongestElement_mem_parabolic cs ∅)

/-- The parabolic longest element of `Set.univ` is `cs.longestElement`. -/
@[simp, grind =] theorem parabolicLongestElement_univ :
    parabolicLongestElement cs Set.univ = cs.longestElement := by
  refine cs.eq_longestElement_of_isLongest (cs.isLongest_iff.mpr fun u ↦ ?_)
  have hu : u ∈ cs.parabolic Set.univ := by rw [cs.parabolic_univ]; exact Subgroup.mem_top u
  simpa [parabolicLongestElement_def] using
    (cs.parabolicSystem Set.univ).length_mul_longestElement_add_length ⟨u, hu⟩

/-- Every parabolic longest element `cs.parabolicLongestElement J` is an involution. -/
@[simp, grind =] theorem parabolicLongestElement_mul_self (J : Set B) :
    parabolicLongestElement cs J * parabolicLongestElement cs J = 1 := by
  rw [parabolicLongestElement_def, ← Subgroup.coe_mul,
    (cs.parabolicSystem J).longestElement_mul_self, OneMemClass.coe_one]

/-- Every parabolic longest element `cs.parabolicLongestElement J` equals its own inverse. -/
@[simp, grind =] theorem parabolicLongestElement_inv (J : Set B) :
    (parabolicLongestElement cs J)⁻¹ = parabolicLongestElement cs J :=
  (eq_inv_of_mul_eq_one_left (parabolicLongestElement_mul_self cs J)).symm

/-- Right multiplication by `cs.parabolicLongestElement J` complements lengths on `cs.parabolic`. -/
theorem length_mul_parabolicLongestElement_of_mem {J : Set B} {u : W} (hu : u ∈ cs.parabolic J) :
    cs.length (u * parabolicLongestElement cs J) + cs.length u =
      cs.length (parabolicLongestElement cs J) := by
  simpa [parabolicLongestElement_def] using
    (cs.parabolicSystem J).length_mul_longestElement_add_length ⟨u, hu⟩

/-- Left multiplication by `cs.parabolicLongestElement J` complements lengths on `cs.parabolic`. -/
theorem length_parabolicLongestElement_mul_of_mem {J : Set B} {u : W} (hu : u ∈ cs.parabolic J) :
    cs.length (parabolicLongestElement cs J * u) + cs.length u =
      cs.length (parabolicLongestElement cs J) := by
  simpa [parabolicLongestElement_def] using
    (cs.parabolicSystem J).length_longestElement_mul_add_length ⟨u, hu⟩

/-- Every element of `cs.parabolic J` precedes `cs.parabolicLongestElement J` in Bruhat order. -/
theorem bruhatLE_parabolicLongestElement_of_mem {J : Set B} {u : W} (hu : u ∈ cs.parabolic J) :
    cs.BruhatLE u (parabolicLongestElement cs J) := by
  obtain ⟨ω₀, hω₀, hprod₀⟩ :=
    (cs.parabolicSystem J).exists_isReduced (cs.parabolicSystem J).longestElement
  obtain ⟨σ, hσω₀, hσu⟩ := ((cs.parabolicSystem J).isLongest_longestElement.bruhatLE
    ⟨u, hu⟩).exists_sublist_wordProd_eq ω₀ hprod₀.symm
  rw [show u = cs.wordProd (σ.map Subtype.val) by rw [← cs.parabolicSystem_wordProd, hσu],
    show parabolicLongestElement cs J = cs.wordProd (ω₀.map Subtype.val) by
      rw [← cs.parabolicSystem_wordProd, ← hprod₀, parabolicLongestElement_def]]
  exact cs.bruhatLE_wordProd_of_sublist ((cs.parabolicSystem_isReduced_iff J ω₀).mp hω₀)
    (hσω₀.map Subtype.val)

/-- Any element Bruhat-below `cs.parabolicLongestElement J` belongs to `cs.parabolic J`. -/
theorem mem_parabolic_of_bruhatLE_parabolicLongestElement {J : Set B} {u : W}
    (hu : cs.BruhatLE u (parabolicLongestElement cs J)) : u ∈ cs.parabolic J := by
  obtain ⟨ω, _, hJ, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic
    (parabolicLongestElement_mem_parabolic cs J)
  obtain ⟨σ, hσω, rfl⟩ := hu.exists_sublist_wordProd_eq ω hprod
  exact cs.wordProd_mem_parabolic fun i hi ↦ hJ i (hσω.subset hi)

/-- The left descent set of `cs.parabolicLongestElement J` is `J`. -/
@[simp, grind =] theorem leftDescentSet_parabolicLongestElement (J : Set B) :
    leftDescentSet cs (parabolicLongestElement cs J) = J :=
  Set.Subset.antisymm ((leftDescentSet_subset_support cs _).trans
    (cs.mem_parabolic_iff_support_subset.mp (parabolicLongestElement_mem_parabolic cs J)))
    fun _ hi ↦ (mem_leftDescentSet cs).mpr <| cs.isLeftDescent_iff.mpr <| by
      simpa only [cs.length_simple] using
        length_mul_parabolicLongestElement_of_mem cs (cs.simple_mem_parabolic hi)

/-- The right descent set of `cs.parabolicLongestElement J` is `J`. -/
@[simp, grind =] theorem rightDescentSet_parabolicLongestElement (J : Set B) :
    rightDescentSet cs (parabolicLongestElement cs J) = J := by
  rw [← leftDescentSet_inv cs, parabolicLongestElement_inv,
    leftDescentSet_parabolicLongestElement]

/-- The Coxeter support of `cs.parabolicLongestElement J` is `J`. -/
@[simp, grind =] theorem support_parabolicLongestElement (J : Set B) :
    cs.support (parabolicLongestElement cs J) = J :=
  Set.Subset.antisymm
    (cs.mem_parabolic_iff_support_subset.mp (parabolicLongestElement_mem_parabolic cs J))
    (by simpa only [leftDescentSet_parabolicLongestElement] using
      leftDescentSet_subset_support cs (parabolicLongestElement cs J))

/-- The parabolic longest element of a singleton `{i}` is the simple reflection `cs.simple i`. -/
@[simp, grind =] theorem parabolicLongestElement_singleton (i : B) :
    parabolicLongestElement cs {i} = cs.simple i := by
  have hne : parabolicLongestElement cs {i} ≠ 1 := fun h1 ↦
    (Set.singleton_nonempty i).ne_empty <| by
      simpa [support_parabolicLongestElement] using congrArg cs.support h1
  obtain ⟨ω, hω, hJ, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic
    (parabolicLongestElement_mem_parabolic cs {i})
  rcases ω with _ | ⟨j, _ | ⟨k, ω⟩⟩
  · rw [cs.wordProd_nil] at hprod; exact absurd hprod.symm hne
  · rw [cs.wordProd_singleton, hJ j (by simp)] at hprod; exact hprod.symm
  · exfalso; rw [hJ j (by simp), hJ k (by simp)] at hω
    have h2 : cs.IsReduced [i, i] := by simpa using hω.take 2
    rw [_root_.CoxeterSystem.IsReduced, List.length_cons, List.length_singleton,
      cs.wordProd_cons, cs.wordProd_singleton, cs.simple_mul_simple_self, cs.length_one] at h2
    omega
end ParabolicLongestElement

section RightDescentClasses
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **right-descent class** `D_R⁻¹(I) = {w : W | cs.rightDescentSet w = I}` attached to `I`. -/
def rightDescentClass (I : Set B) : Set W := {w : W | rightDescentSet cs w = I}

/-- Definitional unfolding of `cs.rightDescentClass I` as `{w : W | cs.rightDescentSet w = I}`. -/
theorem rightDescentClass_def (I : Set B) :
    rightDescentClass cs I = {w : W | rightDescentSet cs w = I} := (rfl)

/-- An element `w` lies in `cs.rightDescentClass I` iff `cs.rightDescentSet w = I`. -/
@[simp, grind =] theorem mem_rightDescentClass {I : Set B} {w : W} :
    w ∈ rightDescentClass cs I ↔ rightDescentSet cs w = I := Iff.rfl

/-- Distinct subsets of `B` have disjoint right-descent classes. -/
theorem pairwise_disjoint_rightDescentClass : Pairwise
    (Function.onFun Disjoint (rightDescentClass cs)) :=
  fun _ _ hIJ ↦ Set.disjoint_left.mpr fun _ hwI hwJ ↦ hIJ (hwI.symm.trans hwJ)

/-- The right-descent classes partition `W`. -/
theorem iUnion_rightDescentClass : (⋃ I : Set B, rightDescentClass cs I) = Set.univ :=
  Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.mpr ⟨rightDescentSet cs w, rfl⟩

/-- Disjoint-union decomposition `W ≃ Σ I : Set B, cs.rightDescentClass I`. -/
def sigmaRightDescentClassEquiv : (Σ I : Set B, rightDescentClass cs I) ≃ W :=
  ⟨fun p ↦ p.2.val, fun w ↦ ⟨rightDescentSet cs w, w, rfl⟩,
   fun ⟨_, _, hw⟩ ↦ Sigma.ext hw (by subst hw; rfl), fun _ ↦ rfl⟩

/-- `cs.sigmaRightDescentClassEquiv` forgets the index `I` and returns the underlying element. -/
@[simp, grind =] theorem sigmaRightDescentClassEquiv_apply
    (p : Σ I : Set B, rightDescentClass cs I) : sigmaRightDescentClassEquiv cs p = p.2.val := (rfl)

/-- The first component of `cs.sigmaRightDescentClassEquiv.symm w` is `cs.rightDescentSet w`. -/
@[simp, grind =] theorem sigmaRightDescentClassEquiv_symm_fst (w : W) :
    ((sigmaRightDescentClassEquiv cs).symm w).1 = rightDescentSet cs w := (rfl)

/-- The underlying element of `(cs.sigmaRightDescentClassEquiv.symm w).2` is `w`. -/
@[simp, grind =] theorem sigmaRightDescentClassEquiv_symm_snd_coe (w : W) :
    (((sigmaRightDescentClassEquiv cs).symm w).2 : W) = w := (rfl)
end RightDescentClasses

section FiniteDescentIntervals
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]

/-- Minimal element `α_I := w_{0, I}` of the right-descent class `cs.rightDescentClass I`. -/
noncomputable def descentMin (I : Set B) : W := parabolicLongestElement cs I

/-- Definitional unfolding of `cs.descentMin I` as `cs.parabolicLongestElement I`. -/
theorem descentMin_def (I : Set B) : descentMin cs I = parabolicLongestElement cs I := (rfl)

/-- Maximal element `β_I := w_0 * w_{0, Iᶜ}` of `cs.rightDescentClass I`. -/
noncomputable def descentMax (I : Set B) : W :=
  cs.longestElement * parabolicLongestElement cs Iᶜ

/-- Definitional unfolding of `cs.descentMax I` as
`cs.longestElement * cs.parabolicLongestElement Iᶜ`. -/
theorem descentMax_def (I : Set B) :
    descentMax cs I = cs.longestElement * parabolicLongestElement cs Iᶜ := (rfl)

/-- The minimal element `cs.descentMin I` of a right-descent class equals its own inverse. -/
@[simp, grind =] theorem descentMin_inv (I : Set B) : (descentMin cs I)⁻¹ = descentMin cs I :=
  parabolicLongestElement_inv cs I

/-- Lower bound characterization: `w_{0, J} ≤_L w` if and only if `J ⊆ cs.rightDescentSet w`. -/
theorem parabolicLongestElement_leftWeakLE_iff {w : W} {J : Set B} :
    cs.LeftWeakLE (parabolicLongestElement cs J) w ↔ J ⊆ rightDescentSet cs w := by
  refine ⟨fun h i hi ↦ ?_, fun hsub ↦ ?_⟩
  · have hiw₀ : cs.IsRightDescent (parabolicLongestElement cs J) i := by
      rw [← mem_rightDescentSet cs, rightDescentSet_parabolicLongestElement]; exact hi
    exact (mem_rightDescentSet cs).mpr <| cs.simple_leftWeakLE_iff_isRightDescent.mp
      ((cs.simple_leftWeakLE_iff_isRightDescent.mpr hiw₀).trans h)
  · obtain ⟨⟨u, v⟩, ⟨hu, hv, rfl⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul J w
    dsimp only at hu hv hsub ⊢
    have hveq : v = parabolicLongestElement cs J := by
      by_contra hne
      have hx_mem := mul_mem (inv_mem hv) (parabolicLongestElement_mem_parabolic cs J)
      obtain ⟨j, hj, hdescR⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one
        (inv_mem hx_mem) (mt inv_eq_one.mp fun h1 ↦ hne (inv_mul_eq_one.mp h1))
      have h1 := length_mul_parabolicLongestElement_of_mem cs (inv_mem hv)
      have h2 := length_mul_parabolicLongestElement_of_mem cs
        (mul_mem (cs.simple_mem_parabolic hj) (inv_mem hv))
      rw [mul_assoc] at h2
      have h3 := cs.isLeftDescent_iff.mp (cs.isRightDescent_inv_iff.mp hdescR)
      have hnot_v : ¬ cs.IsRightDescent v j := by
        rw [cs.not_isRightDescent_iff, ← cs.length_inv (v * cs.simple j), mul_inv_rev,
          cs.inv_simple, ← cs.length_inv v]; omega
      exact cs.not_isRightDescent_mul_of_isMinimalCosetRep hu hv (cs.simple_mem_parabolic hj)
        hnot_v ((mem_rightDescentSet cs).mp (hsub hj))
    rw [hveq, cs.leftWeakLE_iff, mul_inv_cancel_right]
    exact (cs.length_mul_of_isMinimalCosetRep hu (parabolicLongestElement_mem_parabolic cs J)).symm

/-- Left multiplication by `cs.longestElement` complements right descent sets. -/
@[simp, grind =] theorem rightDescentSet_longestElement_mul (w : W) :
    rightDescentSet cs (cs.longestElement * w) = (rightDescentSet cs w)ᶜ := by
  ext i; rw [mem_rightDescentSet, Set.mem_compl_iff, mem_rightDescentSet,
    cs.isRightDescent_iff, cs.not_isRightDescent_iff]
  have h1 := cs.length_longestElement_mul_add_length w
  have h2 := cs.length_longestElement_mul_add_length (w * cs.simple i)
  rw [← mul_assoc] at h2; omega

/-- Upper bound: `w ≤_L w_0 * w_{0, J}` if and only if `Disjoint (cs.rightDescentSet w) J`. -/
theorem leftWeakLE_longestElement_mul_parabolicLongestElement_iff {w : W} {J : Set B} :
    cs.LeftWeakLE w (cs.longestElement * parabolicLongestElement cs J) ↔
      Disjoint (rightDescentSet cs w) J := by
  rw [← cs.leftWeakLE_longestElement_mul_iff, cs.longestElement_mul_cancel_left,
    parabolicLongestElement_leftWeakLE_iff, rightDescentSet_longestElement_mul,
    Set.subset_compl_iff_disjoint_left]

/-- **Left-weak interval characterization** of `cs.rightDescentClass I`. -/
theorem mem_rightDescentClass_iff_leftWeakLE {I : Set B} {w : W} :
    w ∈ rightDescentClass cs I ↔
      cs.LeftWeakLE (descentMin cs I) w ∧ cs.LeftWeakLE w (descentMax cs I) := by
  rw [mem_rightDescentClass, descentMin_def, descentMax_def,
    parabolicLongestElement_leftWeakLE_iff,
    leftWeakLE_longestElement_mul_parabolicLongestElement_iff,
    Set.disjoint_compl_right_iff_subset, Set.Subset.antisymm_iff, and_comm]

/-- Each right-descent class coincides with the left-weak interval `[α_I, β_I]_L`. -/
theorem rightDescentClass_eq_setOf_leftWeakLE (I : Set B) : rightDescentClass cs I =
    {w : W | cs.LeftWeakLE (descentMin cs I) w ∧ cs.LeftWeakLE w (descentMax cs I)} :=
  Set.ext fun _ ↦ mem_rightDescentClass_iff_leftWeakLE cs

/-- The right descent set of `cs.descentMin I` is `I`. -/
@[simp, grind =] theorem rightDescentSet_descentMin (I : Set B) :
    rightDescentSet cs (descentMin cs I) = I := rightDescentSet_parabolicLongestElement cs I

/-- The right descent set of `cs.descentMax I` is `I`. -/
@[simp, grind =] theorem rightDescentSet_descentMax (I : Set B) :
    rightDescentSet cs (descentMax cs I) = I := by
  rw [descentMax_def, rightDescentSet_longestElement_mul,
    rightDescentSet_parabolicLongestElement, compl_compl]

/-- `cs.descentMin I` belongs to `cs.rightDescentClass I`. -/
theorem descentMin_mem_rightDescentClass (I : Set B) :
    descentMin cs I ∈ rightDescentClass cs I :=
  rightDescentSet_descentMin cs I

/-- `cs.descentMax I` belongs to `cs.rightDescentClass I`. -/
theorem descentMax_mem_rightDescentClass (I : Set B) :
    descentMax cs I ∈ rightDescentClass cs I :=
  rightDescentSet_descentMax cs I

/-- Every right-descent class in a finite Coxeter system is nonempty. -/
theorem rightDescentClass_nonempty (I : Set B) : (rightDescentClass cs I).Nonempty :=
  ⟨descentMin cs I, descentMin_mem_rightDescentClass cs I⟩

/-- In a finite Coxeter system, `cs.rightDescentClass : Set B → Set W` is injective. -/
theorem rightDescentClass_injective : Function.Injective (rightDescentClass cs) :=
  fun I _ hIJ ↦ by
  have hm : descentMin cs I ∈ _ := hIJ ▸ descentMin_mem_rightDescentClass cs I
  rwa [mem_rightDescentClass, rightDescentSet_descentMin] at hm
end FiniteDescentIntervals

section TypeACompositions
/-- **Internal block-boundary bijection**: `Composition n ≃ Set (Fin (n - 1))` for `1 ≤ n`. -/
noncomputable def compositionSubsetEquiv (n : ℕ) (hn : 1 ≤ n) :
    Composition n ≃ Set (Fin (n - 1)) :=
  match n, hn with
  | m + 1, _ =>
    ((compositionEquiv (m + 1)).trans (compositionAsSetEquiv (m + 1))).trans Fintype.finsetEquivSet

/-- `i ∈ compositionSubsetEquiv n hn c` iff `(i : ℕ) + 1` is an internal boundary of `c`. -/
@[simp, grind =] theorem mem_compositionSubsetEquiv_iff {n : ℕ} (hn : 1 ≤ n)
    (c : Composition n) (i : Fin (n - 1)) :
    i ∈ compositionSubsetEquiv n hn c ↔ (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [compositionSubsetEquiv, Equiv.trans_apply, Fintype.finsetEquivSet_apply,
      Finset.mem_coe, compositionEquiv, compositionAsSetEquiv, Equiv.coe_fn_mk, Set.mem_toFinset,
      Set.mem_ofPred]
    simp only [Composition.toCompositionAsSet_boundaries, add_comm]

/-- The number of compositions of `n` is `2 ^ (n - 1)`. -/
theorem natCard_composition (n : ℕ) : Nat.card (Composition n) = 2 ^ (n - 1) := by
  rw [Nat.card_eq_fintype_card, composition_card]

/-- The number of subsets of `Fin (n - 1)` is `2 ^ (n - 1)`. -/
theorem natCard_set_fin (n : ℕ) : Nat.card (Set (Fin (n - 1))) = 2 ^ (n - 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

/-- Bijection from `Composition n` (`1 ≤ n`) to right-descent classes of `Equiv.Perm (Fin n)`. -/
noncomputable def compositionRightDescentClassEquiv (n : ℕ) (hn : 1 ≤ n) :
    Composition n ≃ {C : Set (Equiv.Perm (Fin n)) //
      ∃ I, C = rightDescentClass (TauCeti.permCoxeterSystem n) I} :=
  (compositionSubsetEquiv n hn).trans <| Equiv.ofBijective
    (fun I ↦ ⟨rightDescentClass (TauCeti.permCoxeterSystem n) I, I, rfl⟩)
    ⟨fun _ _ h ↦ rightDescentClass_injective (TauCeti.permCoxeterSystem n)
      (congrArg Subtype.val h),
     fun ⟨_, I, rfl⟩ ↦ ⟨I, rfl⟩⟩

/-- Coercing `compositionRightDescentClassEquiv n hn c` recovers the right-descent class of
`compositionSubsetEquiv n hn c`. -/
@[simp, grind =] theorem coe_compositionRightDescentClassEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (c : Composition n) : (compositionRightDescentClassEquiv n hn c : Set (Equiv.Perm (Fin n))) =
      rightDescentClass (TauCeti.permCoxeterSystem n) (compositionSubsetEquiv n hn c) := (rfl)
end TypeACompositions
end CoxeterSystem

namespace ZeroHeckeAlgebra
section NortonBasisAndLeftAction
variable {B W R : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [CommRing R]

/-- The **Norton element** `η_w := π_w * π̂_{w_{0, B \ Des_R(w)}}` in `ZeroHeckeAlgebra M R`. -/
noncomputable def nortonElem [Finite W] (w : W) : ZeroHeckeAlgebra M R :=
  piW cs w * hatPiW cs
    (CoxeterSystem.parabolicLongestElement cs (CoxeterSystem.rightDescentSet cs w)ᶜ)

/-- Definitional unfolding of `nortonElem cs w` as
`piW cs w * hatPiW cs (cs.parabolicLongestElement (cs.rightDescentSet w)ᶜ)`. -/
theorem nortonElem_def [Finite W] (w : W) : nortonElem (R := R) cs w =
    piW cs w * hatPiW cs
      (CoxeterSystem.parabolicLongestElement cs (CoxeterSystem.rightDescentSet cs w)ᶜ) := (rfl)

/-- At the longest element `cs.longestElement`, `nortonElem cs` agrees with `piW cs`. -/
@[simp, grind =] theorem nortonElem_longestElement [Finite W] :
    nortonElem (R := R) cs cs.longestElement = piW cs cs.longestElement := by
  have hdes : CoxeterSystem.rightDescentSet cs cs.longestElement = Set.univ := by
    rw [← CoxeterSystem.parabolicLongestElement_univ cs,
      CoxeterSystem.rightDescentSet_parabolicLongestElement]
  rw [nortonElem_def, hdes, Set.compl_univ, CoxeterSystem.parabolicLongestElement_empty,
    hatPiW_one, mul_one]

/-- At the identity `1`, `nortonElem cs 1` equals `hatPiW cs cs.longestElement`. -/
@[simp, grind =] theorem nortonElem_one [Finite W] :
    nortonElem (R := R) cs 1 = hatPiW cs cs.longestElement := by
  simp [nortonElem_def]

/-- Integer transition coefficient `c_{w, z} : ℤ` of `piW cs z` (`z ≠ w`) in `nortonElem cs w`. -/
noncomputable def nortonCoeff [Finite W] (w z : W) : ℤ :=
  ∑ u ∈ CoxeterSystem.bruhatIicFinset cs
      (CoxeterSystem.parabolicLongestElement cs (CoxeterSystem.rightDescentSet cs w)ᶜ),
    @ite ℤ (u ≠ 1 ∧ cs.demazureMul w u = z) (Classical.propDecidable _) ((-1 : ℤ) ^ cs.length u) 0

/-- Definitional unfolding of the integer transition coefficient `nortonCoeff cs w z`. -/
theorem nortonCoeff_def [Finite W] (w z : W) : nortonCoeff cs w z =
    ∑ u ∈ CoxeterSystem.bruhatIicFinset cs
        (CoxeterSystem.parabolicLongestElement cs (CoxeterSystem.rightDescentSet cs w)ᶜ),
      @ite ℤ (u ≠ 1 ∧ cs.demazureMul w u = z) (Classical.propDecidable _)
        ((-1 : ℤ) ^ cs.length u) 0 := (rfl)

private lemma length_lt_demazureMul_of_ne_one [Finite W] {w u : W}
    (hu : cs.BruhatLE u
      (CoxeterSystem.parabolicLongestElement cs (CoxeterSystem.rightDescentSet cs w)ᶜ))
    (hu1 : u ≠ 1) : cs.length w < cs.length (cs.demazureMul w u) := by
  have hu_supp : cs.support u ⊆ (CoxeterSystem.rightDescentSet cs w)ᶜ :=
    cs.mem_parabolic_iff_support_subset.mp
      (CoxeterSystem.mem_parabolic_of_bruhatLE_parabolicLongestElement cs hu)
  refine (CoxeterSystem.bruhatLE_demazureMul_left cs w u).length_lt_of_ne (Ne.symm fun heq ↦ ?_)
  obtain ⟨i, hi⟩ := cs.support_nonempty_iff.mpr hu1
  exact hu_supp hi ((CoxeterSystem.demazureMul_eq_left_iff cs).mp heq hi)

/-- `nortonCoeff cs w z = 0` whenever `cs.length z ≤ cs.length w`. -/
theorem nortonCoeff_eq_zero_of_length_le [Finite W] {w z : W}
    (hlen : cs.length z ≤ cs.length w) : nortonCoeff cs w z = 0 := by
  classical
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  by_cases h : u ≠ 1 ∧ cs.demazureMul w u = z
  · exfalso
    have hlt := length_lt_demazureMul_of_ne_one cs
      ((CoxeterSystem.mem_bruhatIicFinset cs).mp hu) h.1
    rw [h.2] at hlt; omega
  · simp [h]

/-- **Length-unitriangular expansion** of `nortonElem cs w` in the Demazure basis `piW cs`. -/
theorem nortonElem_eq_piW_add_sum [Fintype W] (w : W) :
    nortonElem (R := R) cs w =
      piW cs w + ∑ z : W with cs.length w < cs.length z, (nortonCoeff cs w z : R) • piW cs z := by
  classical
  set u₀ := CoxeterSystem.parabolicLongestElement cs (CoxeterSystem.rightDescentSet cs w)ᶜ
  rw [nortonElem_def, hatPiW_eq_sum_bruhatIic cs u₀, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (CoxeterSystem.one_mem_bruhatIicFinset cs u₀)]
  simp only [cs.length_one, pow_zero, one_smul, piW_one, mul_one, mul_smul_comm, piW_mul_piW]
  congr 1
  have hlt : ∀ u ∈ (CoxeterSystem.bruhatIicFinset cs u₀).erase 1,
      cs.demazureMul w u ∈ Finset.univ.filter (fun z : W ↦ cs.length w < cs.length z) :=
    fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, length_lt_demazureMul_of_ne_one cs
      ((CoxeterSystem.mem_bruhatIicFinset cs).mp (Finset.mem_erase.mp hu).2)
      (Finset.mem_erase.mp hu).1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hlt]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hc : ∀ u ∈ ((CoxeterSystem.bruhatIicFinset cs u₀).erase 1).filter
      (fun u ↦ cs.demazureMul w u = z),
      (-1 : R) ^ cs.length u • piW (R := R) cs (cs.demazureMul w u) =
        (((-1 : ℤ) ^ cs.length u : ℤ) : R) • piW (R := R) cs z := fun u hu ↦ by
    rw [(Finset.mem_filter.mp hu).2, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_smul, ← Int.cast_sum, nortonCoeff_def,
    Finset.sum_filter, ← Finset.add_sum_erase _ _ (CoxeterSystem.one_mem_bruhatIicFinset cs u₀)]
  congr 2; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun u hu ↦ by
    have hu1 := (Finset.mem_erase.mp hu).1; by_cases h2 : cs.demazureMul w u = z <;> simp [hu1, h2]

private lemma basisPiW_repr_nortonElem_of_length_le [Finite W] {w z : W}
    (hlen : cs.length z ≤ cs.length w) :
    (basisPiW (R := R) cs).repr (nortonElem cs w) z =
      @ite R (w = z) (Classical.propDecidable _) 1 0 := by
  classical
  let _ := Fintype.ofFinite W
  have hpi (x y : W) : (basisPiW (R := R) cs).repr (piW cs x) y = if x = y then 1 else 0 := by
    rw [← congrFun (coe_basisPiW cs) x, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  let ez := (basisPiW (R := R) cs).coord z
  change ez (nortonElem cs w) = if w = z then 1 else 0
  rw [nortonElem_eq_piW_add_sum, map_add, map_sum]
  have hsum : (∑ x : W with cs.length w < cs.length x,
      ez ((nortonCoeff cs w x : R) • piW cs x)) = 0 := Finset.sum_eq_zero fun x hx ↦ by
    have hlt := (Finset.mem_filter.mp hx).2; have hxz : x ≠ z := fun h ↦ by subst h; omega
    rw [map_smul]; simp [ez, hpi, hxz]
  rw [hsum, add_zero]; exact hpi w z

/-- The `w`-coordinate of `nortonElem cs w` in the Demazure basis `basisPiW cs` is `1`. -/
@[simp, grind =] theorem basisPiW_repr_nortonElem_self [Finite W] (w : W) :
    (basisPiW (R := R) cs).repr (nortonElem cs w) w = 1 := by
  classical simp [basisPiW_repr_nortonElem_of_length_le cs le_rfl]

/-- Coordinates of `nortonElem cs w` in `basisPiW cs` vanish at all `z ≠ w` with `ℓ(z) ≤ ℓ(w)`. -/
theorem basisPiW_repr_nortonElem_eq_zero_of_length_le_of_ne [Finite W] {w z : W}
    (hlen : cs.length z ≤ cs.length w) (hne : z ≠ w) :
    (basisPiW (R := R) cs).repr (nortonElem cs w) z = 0 := by
  classical simp [basisPiW_repr_nortonElem_of_length_le cs hlen, hne.symm]

/-- The Norton family `nortonElem cs : W → ZeroHeckeAlgebra M R` is `R`-linearly independent. -/
theorem linearIndependent_nortonElem [Finite W] :
    LinearIndependent R (nortonElem (R := R) cs) := by
  classical
  rw [linearIndependent_iff']; intro s g hg; by_contra! hnot; obtain ⟨w, hws, hgw⟩ := hnot
  obtain ⟨w₀, hw₀S, hw₀_min⟩ := (s.filter fun x ↦ g x ≠ 0).exists_min_image cs.length
    ⟨w, Finset.mem_filter.mpr ⟨hws, hgw⟩⟩
  obtain ⟨hw₀s, hgw₀⟩ := Finset.mem_filter.mp hw₀S
  let ew₀ := (basisPiW (R := R) cs).coord w₀
  have h0 := congrArg ew₀ hg; rw [map_zero, map_sum, ← Finset.add_sum_erase _ _ hw₀s] at h0
  have hself : ew₀ (g w₀ • nortonElem cs w₀) = g w₀ := by
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, basisPiW_repr_nortonElem_self, mul_one]
  have her : (∑ x ∈ s.erase w₀, ew₀ (g x • nortonElem cs x)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      obtain ⟨hx_ne, hxs⟩ := Finset.mem_erase.mp hx
      by_cases hgx : g x = 0
      · rw [hgx, zero_smul, map_zero]
      · have hle := hw₀_min x (Finset.mem_filter.mpr ⟨hxs, hgx⟩)
        rw [map_smul, smul_eq_mul, Module.Basis.coord_apply,
          basisPiW_repr_nortonElem_eq_zero_of_length_le_of_ne cs hle hx_ne.symm, mul_zero]
  rw [hself, her, add_zero] at h0; exact hgw₀ h0

/-- The Norton family `nortonElem cs : W → ZeroHeckeAlgebra M R` spans `ZeroHeckeAlgebra M R`. -/
@[simp] theorem span_range_nortonElem [Finite W] :
    Submodule.span R (Set.range (nortonElem (R := R) cs)) = ⊤ := by
  classical
  let _ := Fintype.ofFinite W
  rw [Submodule.eq_top_iff_forall_basis_mem (basisPiW (R := R) cs)]; intro w; rw [coe_basisPiW]
  suffices H : ∀ d : ℕ, ∀ x : W, cs.length cs.longestElement - cs.length x = d →
      piW (R := R) cs x ∈ Submodule.span R (Set.range (nortonElem (R := R) cs)) from H _ w rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hdx; rw [eq_sub_of_add_eq (nortonElem_eq_piW_add_sum (R := R) cs x).symm]
    refine sub_mem (Submodule.subset_span ⟨x, rfl⟩) (Submodule.sum_mem _ fun z hz ↦ ?_)
    have hlt := (Finset.mem_filter.mp hz).2; have hle := cs.length_le_length_longestElement z
    exact Submodule.smul_mem _ _ (ih _ (by omega) z rfl)

/-- **Norton's free `R`-module basis** of `ZeroHeckeAlgebra M R`. -/
noncomputable def basisNorton [Finite W] : Module.Basis W R (ZeroHeckeAlgebra M R) :=
  .mk (linearIndependent_nortonElem cs) (span_range_nortonElem cs).ge

/-- The underlying family of `basisNorton cs` is `nortonElem cs`. -/
@[simp, grind =] theorem coe_basisNorton [Finite W] :
    ⇑(basisNorton (R := R) cs) = nortonElem (R := R) cs := Module.Basis.coe_mk _ _

private lemma rightDescentSet_subset_simple_mul_of_not_isLeftDescent {i : B} {w : W}
    (h : ¬ cs.IsLeftDescent w i) :
    CoxeterSystem.rightDescentSet cs w ⊆ CoxeterSystem.rightDescentSet cs (cs.simple i * w) := by
  intro j hj; rw [CoxeterSystem.mem_rightDescentSet, cs.isRightDescent_iff] at hj ⊢
  have hw := cs.not_isLeftDescent_iff.mp h
  have hmul : cs.length (cs.simple i * w * cs.simple j) ≤ cs.length (w * cs.simple j) + 1 := by
    rw [mul_assoc]; have := cs.length_simple_mul (w * cs.simple j) i; omega
  rcases cs.length_mul_simple (cs.simple i * w) j with h1 | h1 <;> omega

/-- **Norton's left multiplication rule, descent branch**. -/
@[simp, grind =] theorem pi_mul_nortonElem_of_isLeftDescent [Finite W] {i : B} {w : W}
    (h : cs.IsLeftDescent w i) : pi M (R := R) i * nortonElem cs w = nortonElem cs w := by
  rw [nortonElem_def, ← mul_assoc, pi_mul_piW_of_isLeftDescent cs h]

/-- **Norton's left multiplication rule, class-preserving ascent branch**. -/
@[simp, grind =] theorem pi_mul_nortonElem_of_not_isLeftDescent_of_eq [Finite W] {i : B} {w : W}
    (h : ¬ cs.IsLeftDescent w i)
    (hdes : CoxeterSystem.rightDescentSet cs (cs.simple i * w) =
      CoxeterSystem.rightDescentSet cs w) :
    pi M (R := R) i * nortonElem cs w = nortonElem cs (cs.simple i * w) := by
  rw [nortonElem_def, ← mul_assoc, pi_mul_piW_of_not_isLeftDescent cs h, nortonElem_def, hdes]

/-- **Norton's left multiplication rule, class-leaving ascent branch**. -/
@[simp, grind =] theorem pi_mul_nortonElem_of_not_isLeftDescent_of_ne [Finite W] {i : B} {w : W}
    (h : ¬ cs.IsLeftDescent w i)
    (hdes : CoxeterSystem.rightDescentSet cs (cs.simple i * w) ≠
      CoxeterSystem.rightDescentSet cs w) :
    pi M (R := R) i * nortonElem cs w = 0 := by
  obtain ⟨j, hj_sw, hj_not_w⟩ := Set.exists_of_ssubset (ssubset_of_subset_of_ne
    (rightDescentSet_subset_simple_mul_of_not_isLeftDescent cs h) hdes.symm)
  have hj_u0 : cs.IsLeftDescent
      (CoxeterSystem.parabolicLongestElement cs (CoxeterSystem.rightDescentSet cs w)ᶜ) j := by
    rw [← CoxeterSystem.mem_leftDescentSet, CoxeterSystem.leftDescentSet_parabolicLongestElement]
    exact hj_not_w
  rw [nortonElem_def, ← mul_assoc, pi_mul_piW_of_not_isLeftDescent cs h,
    ← piW_mul_pi_of_isRightDescent cs ((CoxeterSystem.mem_rightDescentSet cs).mp hj_sw), mul_assoc,
    pi_mul_hatPiW_of_isLeftDescent cs hj_u0, mul_zero]
end NortonBasisAndLeftAction

section NortonDecomposition
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]

/-- The **Norton projective module** `P_I(R) := ℋ₀(M, R) * η_{α_I}` attached to `I : Set B`. -/
noncomputable def nortonIdeal (R : Type*) [CommRing R] (I : Set B) :
    Ideal (ZeroHeckeAlgebra M R) :=
  Ideal.span {nortonElem (R := R) cs (CoxeterSystem.descentMin cs I)}

/-- Definitional unfolding of `nortonIdeal cs R I` as the principal left ideal generated by
`nortonElem cs (cs.descentMin I)`. -/
theorem nortonIdeal_def (R : Type*) [CommRing R] (I : Set B) :
    nortonIdeal cs R I = Ideal.span {nortonElem (R := R) cs (CoxeterSystem.descentMin cs I)} :=
      (rfl)

/-- The generator `nortonElem cs (cs.descentMin I)` belongs to `nortonIdeal cs R I`. -/
theorem nortonElem_descentMin_mem_nortonIdeal {R : Type*} [CommRing R] (I : Set B) :
    nortonElem (R := R) cs (CoxeterSystem.descentMin cs I) ∈ nortonIdeal cs R I :=
  Ideal.mem_span_singleton_self _

/-- Every `η_w` in `cs.rightDescentClass I` satisfies `η_w = π_{w * α_I⁻¹} * η_{α_I}`. -/
theorem nortonElem_eq_piW_mul_descentMin {R : Type*} [CommRing R] {I : Set B} {w : W}
    (hw : w ∈ CoxeterSystem.rightDescentClass cs I) : nortonElem (R := R) cs w =
      piW cs (w * (CoxeterSystem.descentMin cs I)⁻¹) *
        nortonElem cs (CoxeterSystem.descentMin cs I) := by
  suffices H : ∀ k : ℕ, ∀ x ∈ CoxeterSystem.rightDescentClass cs I,
      cs.length (x * (CoxeterSystem.descentMin cs I)⁻¹) = k → nortonElem (R := R) cs x =
        piW cs (x * (CoxeterSystem.descentMin cs I)⁻¹) *
          nortonElem cs (CoxeterSystem.descentMin cs I) from H _ w hw rfl
  intro k; induction k with
  | zero =>
    intro x _ h0; have hu1 := cs.length_eq_zero_iff.mp h0
    rw [hu1, mul_inv_eq_one.mp hu1, piW_one, one_mul]
  | succ k ih =>
    intro x hx hk
    obtain ⟨hmin_x, hmax_x⟩ := (CoxeterSystem.mem_rightDescentClass_iff_leftWeakLE cs).mp hx
    have hlen_x := cs.leftWeakLE_iff.mp hmin_x
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (w := x * (CoxeterSystem.descentMin cs I)⁻¹)
      fun h1 ↦ by rw [h1, cs.length_one] at hk; omega
    have hlen_siu : cs.length (cs.simple i * (x * (CoxeterSystem.descentMin cs I)⁻¹)) = k := by
      have := cs.isLeftDescent_iff.mp hi; omega
    have hy_mul : cs.simple i * x * (CoxeterSystem.descentMin cs I)⁻¹ =
        cs.simple i * (x * (CoxeterSystem.descentMin cs I)⁻¹) := mul_assoc _ _ _
    have hlen_y :
        cs.length (cs.simple i * x) = k + cs.length (CoxeterSystem.descentMin cs I) := by
      have h1 := cs.length_mul_le (cs.simple i * x * (CoxeterSystem.descentMin cs I)⁻¹)
        (CoxeterSystem.descentMin cs I)
      rw [inv_mul_cancel_right, hy_mul, hlen_siu] at h1
      rcases cs.length_simple_mul x i with h2 | h2 <;> omega
    set y := cs.simple i * x
    have hy_le_x : cs.LeftWeakLE y x := cs.leftWeakLE_iff.mpr <| by
      have : x * y⁻¹ = cs.simple i := by simp [y, mul_inv_rev, ← mul_assoc]
      rw [this, cs.length_simple]; omega
    have hy_mem : y ∈ CoxeterSystem.rightDescentClass cs I :=
      (CoxeterSystem.mem_rightDescentClass_iff_leftWeakLE cs).mpr
        ⟨by rw [cs.leftWeakLE_iff, hy_mul, hlen_siu, hlen_y], hy_le_x.trans hmax_x⟩
    have hsy : cs.simple i * y = x := by simp [y, cs.simple_mul_simple_cancel_left]
    have hnot_i : ¬ cs.IsLeftDescent y i := by rw [cs.not_isLeftDescent_iff, hsy]; omega
    have hpi_u : pi M (R := R) i * piW cs (y * (CoxeterSystem.descentMin cs I)⁻¹) =
        piW cs (x * (CoxeterSystem.descentMin cs I)⁻¹) := by
      rw [pi_mul_piW_of_not_isLeftDescent cs
        (hy_mul ▸ cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi),
        hy_mul, cs.simple_mul_simple_cancel_left]
    have hdes_eq :
        CoxeterSystem.rightDescentSet cs (cs.simple i * y) =
          CoxeterSystem.rightDescentSet cs y := by
      rw [hsy, (CoxeterSystem.mem_rightDescentClass cs).mp hx,
        (CoxeterSystem.mem_rightDescentClass cs).mp hy_mem]
    calc nortonElem (R := R) cs x = nortonElem cs (cs.simple i * y) := by rw [hsy]
      _ = pi M i * nortonElem cs y :=
            (pi_mul_nortonElem_of_not_isLeftDescent_of_eq cs hnot_i hdes_eq).symm
      _ = pi M i *
            (piW cs (y * (CoxeterSystem.descentMin cs I)⁻¹) *
              nortonElem cs (CoxeterSystem.descentMin cs I)) := by
            rw [ih y hy_mem (hy_mul ▸ hlen_siu)]
      _ = piW cs (x * (CoxeterSystem.descentMin cs I)⁻¹) *
            nortonElem cs (CoxeterSystem.descentMin cs I) := by
            rw [← mul_assoc, hpi_u]

/-- Every `nortonElem cs w` with `w ∈ cs.rightDescentClass I` belongs to `nortonIdeal cs R I`. -/
theorem nortonElem_mem_nortonIdeal {R : Type*} [CommRing R] {I : Set B} {w : W}
    (hw : w ∈ CoxeterSystem.rightDescentClass cs I) :
    nortonElem (R := R) cs w ∈ nortonIdeal cs R I :=
  nortonElem_eq_piW_mul_descentMin (R := R) cs hw ▸
    Ideal.mul_mem_left _ _ (nortonElem_descentMin_mem_nortonIdeal cs I)

private lemma mul_mem_span_nortonElem_rightDescentClass {R : Type*} [CommRing R] (I : Set B)
    (a : ZeroHeckeAlgebra M R) {x : ZeroHeckeAlgebra M R}
    (hx : x ∈ Submodule.span R (nortonElem (R := R) cs '' CoxeterSystem.rightDescentClass cs I)) :
    a * x ∈ Submodule.span R (nortonElem (R := R) cs '' CoxeterSystem.rightDescentClass cs I) := by
  set N := Submodule.span R (nortonElem (R := R) cs '' CoxeterSystem.rightDescentClass cs I)
  have hpi : ∀ (i : B) {y : ZeroHeckeAlgebra M R}, y ∈ N → pi M (R := R) i * y ∈ N := by
    intro i y hy; induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hwI, rfl⟩ := hz
      by_cases hi : cs.IsLeftDescent w i
      · rw [pi_mul_nortonElem_of_isLeftDescent cs hi]; exact Submodule.subset_span ⟨w, hwI, rfl⟩
      · by_cases hdes :
            CoxeterSystem.rightDescentSet cs (cs.simple i * w) = CoxeterSystem.rightDescentSet cs w
        · rw [pi_mul_nortonElem_of_not_isLeftDescent_of_eq cs hi hdes]
          exact Submodule.subset_span ⟨cs.simple i * w, hdes.trans hwI, rfl⟩
        · rw [pi_mul_nortonElem_of_not_isLeftDescent_of_ne cs hi hdes]; exact zero_mem N
    | zero => rw [mul_zero]; exact zero_mem N
    | add _ _ _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul r _ _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem N r hu
  have hword : ∀ (ω : List B) {y : ZeroHeckeAlgebra M R}, y ∈ N →
      (ω.map (pi M (R := R))).prod * y ∈ N := fun ω ↦ by
    induction ω with
    | nil => intro y hy; simpa using hy
    | cons i ω ih => intro y hy; rw [List.map_cons, List.prod_cons, mul_assoc]; exact hpi i (ih hy)
  have ha : a ∈ Submodule.span R (Set.range (piW (R := R) cs)) := by rw [span_range_piW]; trivial
  induction ha using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨u, rfl⟩ := hb; obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
    rw [piW_wordProd cs hω]; exact hword ω hx
  | zero => rw [zero_mul]; exact zero_mem N
  | add _ _ _ _ hb hc => rw [add_mul]; exact add_mem hb hc
  | smul r _ _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem N r hb

/-- `nortonIdeal cs R I` over `R` equals `span R (nortonElem cs '' cs.rightDescentClass I)`. -/
theorem restrictScalars_nortonIdeal_eq_span (R : Type*) [CommRing R] (I : Set B) :
    (nortonIdeal cs R I).restrictScalars R =
      Submodule.span R (nortonElem (R := R) cs '' CoxeterSystem.rightDescentClass cs I) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · change x ∈ nortonIdeal cs R I at hx; rw [nortonIdeal_def, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, rfl⟩ := hx; exact mul_mem_span_nortonElem_rightDescentClass cs I a
      (Submodule.subset_span
        ⟨CoxeterSystem.descentMin cs I, CoxeterSystem.descentMin_mem_rightDescentClass cs I, rfl⟩)
  · rintro _ ⟨_, hw, rfl⟩; exact nortonElem_mem_nortonIdeal cs hw

private noncomputable def spanNortonIdealEquiv (R : Type*) [CommRing R] (I : Set B) :
    Submodule.span R
        (Set.range fun w : CoxeterSystem.rightDescentClass cs I ↦ nortonElem (R :=
            R) cs w.val) ≃ₗ[R]
      nortonIdeal cs R I :=
  LinearEquiv.ofEq _ ((nortonIdeal cs R I).restrictScalars R) <| by
    rw [restrictScalars_nortonIdeal_eq_span, ← Set.image_eq_range]

/-- **Free `R`-basis of `nortonIdeal cs R I`** indexed by `cs.rightDescentClass I`. -/
noncomputable def nortonIdealBasis (R : Type*) [CommRing R] (I : Set B) :
    Module.Basis (CoxeterSystem.rightDescentClass cs I) R (nortonIdeal cs R I) :=
  (Module.Basis.span
    ((linearIndependent_nortonElem (R := R) cs).comp Subtype.val Subtype.val_injective)).map
    (spanNortonIdealEquiv cs R I)

/-- Coercing `nortonIdealBasis cs R I w` into `ZeroHeckeAlgebra M R` gives `nortonElem cs w.1`. -/
@[simp, grind =] theorem coe_nortonIdealBasis_apply (R : Type*) [CommRing R] (I : Set B)
    (w : CoxeterSystem.rightDescentClass cs I) :
    ((nortonIdealBasis cs R I w : nortonIdeal cs R I) : ZeroHeckeAlgebra M R) =
      nortonElem cs w.val := by
  rw [nortonIdealBasis, Module.Basis.map_apply]; exact Module.Basis.coe_span_apply _ w

/-- `nortonIdeal cs R I` is a free `R`-module. -/
instance instModuleFreeNortonIdeal (R : Type*) [CommRing R] (I : Set B) :
    Module.Free R (nortonIdeal cs R I) := .of_basis (nortonIdealBasis cs R I)

/-- `nortonIdeal cs R I` is a finitely generated `R`-module. -/
instance instModuleFiniteRingNortonIdeal (R : Type*) [CommRing R] (I : Set B) :
    Module.Finite R (nortonIdeal cs R I) := by
  let _ := Fintype.ofFinite (CoxeterSystem.rightDescentClass cs I)
  exact .of_basis (nortonIdealBasis cs R I)

/-- Over `R` with `StrongRankCondition`, `finrank R (nortonIdeal cs R I)` is the class size. -/
theorem finrank_nortonIdeal (R : Type*) [CommRing R] [StrongRankCondition R] (I : Set B) :
    Module.finrank R (nortonIdeal cs R I) = Nat.card (CoxeterSystem.rightDescentClass cs I) :=
  Module.finrank_eq_nat_card_basis (nortonIdealBasis cs R I)

/-- The left ideals `nortonIdeal cs R` are independent (`iSupIndep`). -/
theorem iSupIndep_nortonIdeal (R : Type*) [CommRing R] : iSupIndep (nortonIdeal cs R) := by
  have hindR : iSupIndep (fun I : Set B ↦ (nortonIdeal cs R I).restrictScalars R) := fun I ↦ by
    rw [Submodule.disjoint_def]; intro x hxI hxo
    have hsub_I : (nortonIdeal cs R I).restrictScalars R ≤
        Submodule.span R ((basisNorton (R := R) cs) '' CoxeterSystem.rightDescentClass cs I) := by
      rw [coe_basisNorton, restrictScalars_nortonIdeal_eq_span]
    have hsub_o : (⨆ J, ⨆ (_ : J ≠ I), (nortonIdeal cs R J).restrictScalars R) ≤
        Submodule.span R
          ((basisNorton (R := R) cs) '' {w : W | CoxeterSystem.rightDescentSet cs w ≠ I}) :=
      iSup_le fun J ↦ iSup_le fun hJI ↦ by
        rw [restrictScalars_nortonIdeal_eq_span, coe_basisNorton]
        exact Submodule.span_mono (Set.image_mono fun _ hw hd ↦ hJI (hw.symm.trans hd))
    have hmem_I := (basisNorton (R := R) cs).mem_span_image.mp (hsub_I hxI)
    have hmem_o := (basisNorton (R := R) cs).mem_span_image.mp (hsub_o hxo)
    apply (basisNorton (R := R) cs).repr.injective; ext w
    rw [map_zero, zero_apply]; by_contra hnw
    exact hmem_o (Finsupp.mem_support_iff.mpr hnw) (hmem_I (Finsupp.mem_support_iff.mpr hnw))
  intro I; rw [Submodule.disjoint_def]; intro x hxI hxo
  exact Submodule.disjoint_def.mp (hindR I) x hxI
    ((by simp [Submodule.restrictScalars_iSup] :
      (⨆ J, ⨆ (_ : J ≠ I), nortonIdeal cs R J).restrictScalars R =
        ⨆ J, ⨆ (_ : J ≠ I), (nortonIdeal cs R J).restrictScalars R) ▸ hxo)

/-- The left ideals `nortonIdeal cs R` span `ZeroHeckeAlgebra M R`. -/
@[simp] theorem iSup_nortonIdeal (R : Type*) [CommRing R] :
    (⨆ I : Set B, nortonIdeal cs R I) = ⊤ := by
  rw [← Submodule.restrictScalars_eq_top_iff R (ZeroHeckeAlgebra M R) (ZeroHeckeAlgebra M R),
    Submodule.restrictScalars_iSup,
    Submodule.eq_top_iff_forall_basis_mem (basisNorton (R := R) cs)]
  intro w; refine Submodule.mem_iSup_of_mem (CoxeterSystem.rightDescentSet cs w) ?_
  rw [restrictScalars_nortonIdeal_eq_span, coe_basisNorton]
  exact Submodule.subset_span ⟨w, rfl, rfl⟩

/-- **Internal direct-sum decomposition** of `ZeroHeckeAlgebra M R` into `nortonIdeal cs R`. -/
theorem isInternal_nortonIdeal (R : Type*) [CommRing R] [DecidableEq (Set B)] :
    DirectSum.IsInternal (nortonIdeal cs R) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_nortonIdeal cs R) (iSup_nortonIdeal cs R)

/-- Left-module isomorphism `(⨁ I, nortonIdeal cs R I) ≃ₗ ZeroHeckeAlgebra M R`. -/
noncomputable def nortonDirectSumEquiv (R : Type*) [CommRing R] [DecidableEq (Set B)] :
    (⨁ I : Set B, nortonIdeal cs R I) ≃ₗ[ZeroHeckeAlgebra M R] ZeroHeckeAlgebra M R :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (nortonIdeal cs R)) (isInternal_nortonIdeal cs R)

/-- On the `I`-th summand `DirectSum.lof`, `nortonDirectSumEquiv cs R` acts as the coercion. -/
@[simp, grind =] theorem nortonDirectSumEquiv_lof (R : Type*) [CommRing R] [DecidableEq (Set B)]
    (I : Set B) (x : nortonIdeal cs R I) :
    nortonDirectSumEquiv cs R
      (DirectSum.lof (ZeroHeckeAlgebra M R) (Set B) (fun J ↦ nortonIdeal cs R J) I x) = x :=
  DirectSum.coeLinearMap_lof (nortonIdeal cs R) I x

/-- The **Norton idempotent** `e_I ∈ P_I(R)` projecting `1` onto `nortonIdeal cs R I`. -/
noncomputable def nortonIdempotent (R : Type*) [CommRing R] (I : Set B) : ZeroHeckeAlgebra M R :=
  ∑ w ∈ (CoxeterSystem.rightDescentClass cs I).toFinite.toFinset,
    (basisNorton (R := R) cs).repr 1 w • nortonElem cs w

/-- Definitional unfolding of `nortonIdempotent cs R I` as a sum over `cs.rightDescentClass I`. -/
theorem nortonIdempotent_def (R : Type*) [CommRing R] (I : Set B) :
    nortonIdempotent cs R I = ∑ w ∈ (CoxeterSystem.rightDescentClass cs I).toFinite.toFinset,
      (basisNorton (R := R) cs).repr 1 w • nortonElem cs w := (rfl)

/-- Every Norton idempotent `nortonIdempotent cs R I` belongs to `nortonIdeal cs R I`. -/
theorem nortonIdempotent_mem_nortonIdeal (R : Type*) [CommRing R] (I : Set B) :
    nortonIdempotent cs R I ∈ nortonIdeal cs R I := by
  change _ ∈ (nortonIdeal cs R I).restrictScalars R
  rw [restrictScalars_nortonIdeal_eq_span, nortonIdempotent_def]
  exact Submodule.sum_mem _ fun w hw ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, (Set.Finite.mem_toFinset _).mp hw, rfl⟩)

/-- The Norton idempotents sum to `1` in `ZeroHeckeAlgebra M R`. -/
@[simp, grind =] theorem sum_nortonIdempotent_univ (R : Type*) [CommRing R] [Fintype (Set B)] :
    ∑ I : Set B, nortonIdempotent cs R I = 1 := by
  classical
  let _ := Fintype.ofFinite W; conv_rhs => rw [← (basisNorton (R := R) cs).sum_repr 1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := CoxeterSystem.rightDescentSet cs)
    (t := (Finset.univ : Finset (Set B))) fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [nortonIdempotent_def, coe_basisNorton]
  exact Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl

private lemma eq_directSum_idempotent_of_sum_eq_one {R : Type*} [CommRing R] [DecidableEq (Set B)]
    [Fintype (Set B)] [DirectSum.Decomposition (nortonIdeal cs R)]
    {f : Set B → ZeroHeckeAlgebra M R} (hmem : ∀ I, f I ∈ nortonIdeal cs R I)
    (hsum : ∑ I : Set B, f I = 1) (I : Set B) :
    f I = DirectSum.idempotent (nortonIdeal cs R) I := by
  have hdec := congrArg (fun x ↦ (DirectSum.decompose (nortonIdeal cs R) x I :
    ZeroHeckeAlgebra M R)) hsum.symm
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
    Finset.sum_eq_single I] at hdec
  · rw [DirectSum.idempotent, hdec]
    exact (DirectSum.decompose_of_mem_same (nortonIdeal cs R) (hmem I)).symm
  · intro J _ hJI; exact DirectSum.decompose_of_mem_ne (nortonIdeal cs R) (hmem J) hJI
  · intro h; exact absurd (Finset.mem_univ I) h

private lemma nortonIdempotent_eq_directSum_idempotent (R : Type*) [CommRing R]
    [DecidableEq (Set B)] [DirectSum.Decomposition (nortonIdeal cs R)] (I : Set B) :
    nortonIdempotent cs R I = DirectSum.idempotent (nortonIdeal cs R) I := by
  have : Finite B := CoxeterSystem.finite_index cs; let _ := Fintype.ofFinite (Set B)
  exact eq_directSum_idempotent_of_sum_eq_one cs (nortonIdempotent_mem_nortonIdeal cs R)
    (sum_nortonIdempotent_univ cs R) I

/-- Right multiplication by `nortonIdempotent cs R I` fixes `nortonIdeal cs R I` pointwise. -/
theorem mul_nortonIdempotent_self_of_mem {R : Type*} [CommRing R] {I : Set B}
    {x : ZeroHeckeAlgebra M R} (hx : x ∈ nortonIdeal cs R I) :
    x * nortonIdempotent cs R I = x := by
  classical let _ := (isInternal_nortonIdeal cs R).chooseDecomposition
  rw [nortonIdempotent_eq_directSum_idempotent cs R I, ← DirectSum.decompose_eq_mul_idempotent,
    DirectSum.decompose_of_mem_same (nortonIdeal cs R) hx]

/-- Right multiplication by `nortonIdempotent cs R J` (`I ≠ J`) annihilates `nortonIdeal cs R I`. -/
theorem mul_nortonIdempotent_eq_zero_of_mem_of_ne {R : Type*} [CommRing R]
    {I J : Set B} {x : ZeroHeckeAlgebra M R} (hx : x ∈ nortonIdeal cs R I) (hIJ : I ≠ J) :
    x * nortonIdempotent cs R J = 0 := by
  classical let _ := (isInternal_nortonIdeal cs R).chooseDecomposition
  rw [nortonIdempotent_eq_directSum_idempotent cs R J, ← DirectSum.decompose_eq_mul_idempotent,
    DirectSum.decompose_of_mem_ne (nortonIdeal cs R) hx hIJ]

/-- Each Norton idempotent `nortonIdempotent cs R I` squares to itself. -/
@[simp, grind =] theorem nortonIdempotent_mul_self (R : Type*) [CommRing R] (I : Set B) :
    nortonIdempotent cs R I * nortonIdempotent cs R I = nortonIdempotent cs R I :=
  mul_nortonIdempotent_self_of_mem cs (nortonIdempotent_mem_nortonIdeal cs R I)

/-- `nortonIdempotent cs R I` is an idempotent element of `ZeroHeckeAlgebra M R`. -/
theorem isIdempotentElem_nortonIdempotent (R : Type*) [CommRing R] (I : Set B) :
    IsIdempotentElem (nortonIdempotent cs R I) := nortonIdempotent_mul_self cs R I

/-- Distinct Norton idempotents are orthogonal: `e_I * e_J = 0` for `I ≠ J`. -/
theorem nortonIdempotent_mul_of_ne (R : Type*) [CommRing R] {I J : Set B} (hIJ : I ≠ J) :
    nortonIdempotent cs R I * nortonIdempotent cs R J = 0 :=
  mul_nortonIdempotent_eq_zero_of_mem_of_ne cs (nortonIdempotent_mem_nortonIdeal cs R I) hIJ

/-- `nortonIdempotent cs R` is a family of pairwise orthogonal idempotents. -/
theorem orthogonalIdempotents_nortonIdempotent (R : Type*) [CommRing R] :
    OrthogonalIdempotents (nortonIdempotent cs R) :=
  ⟨isIdempotentElem_nortonIdempotent cs R, fun _ _ hIJ ↦ nortonIdempotent_mul_of_ne cs R hIJ⟩

/-- **Complete orthogonal idempotents**: `nortonIdempotent cs R` is complete and orthogonal. -/
theorem completeOrthogonalIdempotents_nortonIdempotent (R : Type*) [CommRing R] [Fintype (Set B)] :
    CompleteOrthogonalIdempotents (nortonIdempotent cs R) :=
  ⟨orthogonalIdempotents_nortonIdempotent cs R, sum_nortonIdempotent_univ cs R⟩

/-- Each Norton left ideal `P_I(R)` equals `Ideal.span {nortonIdempotent cs R I}`. -/
theorem span_singleton_nortonIdempotent (R : Type*) [CommRing R] (I : Set B) :
    Ideal.span {nortonIdempotent cs R I} = nortonIdeal cs R I := by
  classical let _ := (isInternal_nortonIdeal cs R).chooseDecomposition
  rw [nortonIdempotent_eq_directSum_idempotent cs R I,
    DirectSum.span_singleton_idempotent (nortonIdeal cs R) I]

/-- Uniqueness of `nortonIdempotent cs R` among `f I ∈ nortonIdeal cs R I` summing to `1`. -/
theorem eq_nortonIdempotent_of_mem_of_sum_eq_one {R : Type*} [CommRing R] [Fintype (Set B)]
    {f : Set B → ZeroHeckeAlgebra M R} (hmem : ∀ I, f I ∈ nortonIdeal cs R I)
    (hsum : ∑ I : Set B, f I = 1) (I : Set B) : f I = nortonIdempotent cs R I := by
  classical let _ := (isInternal_nortonIdeal cs R).chooseDecomposition
  exact (eq_directSum_idempotent_of_sum_eq_one cs hmem hsum I).trans
    (nortonIdempotent_eq_directSum_idempotent cs R I).symm

/-- Each `nortonIdeal cs R I` is a projective left `ZeroHeckeAlgebra M R`-module. -/
instance instModuleProjectiveNortonIdeal (R : Type*) [CommRing R] (I : Set B) :
    Module.Projective (ZeroHeckeAlgebra M R) (nortonIdeal cs R I) :=
  span_singleton_nortonIdempotent cs R I ▸
    (isIdempotentElem_nortonIdempotent cs R I).projective_span_singleton

/-- Each `nortonIdeal cs R I` is a finitely generated left `ZeroHeckeAlgebra M R`-module. -/
instance instModuleFiniteNortonIdeal (R : Type*) [CommRing R] (I : Set B) :
    Module.Finite (ZeroHeckeAlgebra M R) (nortonIdeal cs R I) :=
  Module.Finite.iff_fg.mpr
    ⟨{nortonElem cs (CoxeterSystem.descentMin cs I)}, by simp [nortonIdeal_def]⟩
end NortonDecomposition

section PermThreeWitness
variable {R : Type*} [CommRing R]

private lemma permThree_longest_eq : (TauCeti.permCoxeterSystem 3).longestElement =
    (TauCeti.permCoxeterSystem 3).simple 0 * (TauCeti.permCoxeterSystem 3).simple 1 *
      (TauCeti.permCoxeterSystem 3).simple 0 := by
  let cs := TauCeti.permCoxeterSystem 3
  symm; refine cs.eq_longestElement_of_isLongest (cs.isLongest_iff.mpr fun u ↦ ?_)
  simp only [cs, TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
  revert u; decide

private lemma permThree_mem_class_iff {I : Set (Fin 2)} {σ : Equiv.Perm (Fin 3)} :
    σ ∈ CoxeterSystem.rightDescentClass (TauCeti.permCoxeterSystem 3) I ↔
      ((0 : Fin 2) ∈ I ↔ σ 1 < σ 0) ∧ ((1 : Fin 2) ∈ I ↔ σ 2 < σ 1) := by
  have hs (i : Fin 2) : TauCeti.BraidGroup.strand (n := 3) i = i.castSucc := Fin.ext (by simp)
  have hss (i : Fin 2) : TauCeti.BraidGroup.strandSucc (n := 3) i = i.succ := Fin.ext (by simp)
  rw [CoxeterSystem.mem_rightDescentClass, Set.ext_iff, Fin.forall_fin_two,
    CoxeterSystem.mem_rightDescentSet, CoxeterSystem.mem_rightDescentSet,
    TauCeti.isRightDescent_permCoxeterSystem_iff,
    TauCeti.isRightDescent_permCoxeterSystem_iff, hs, hss, hs, hss]
  exact and_congr Iff.comm Iff.comm

private lemma permThree_des_all :
    let cs := TauCeti.permCoxeterSystem 3
    CoxeterSystem.rightDescentSet cs (cs.simple 0) = {0} ∧
      CoxeterSystem.rightDescentSet cs (cs.simple 1) = {1} ∧
      CoxeterSystem.rightDescentSet cs (cs.simple 0 * cs.simple 1) = {1} ∧
      CoxeterSystem.rightDescentSet cs (cs.simple 1 * cs.simple 0) = {0} := by
  refine ⟨permThree_mem_class_iff.mpr ?_, permThree_mem_class_iff.mpr ?_,
    permThree_mem_class_iff.mpr ?_, permThree_mem_class_iff.mpr ?_⟩ <;>
    simp only [TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ, Set.mem_singleton_iff] <;> decide

private lemma permThree_class_of_mem {I : Set (Fin 2)} {S : Set (Equiv.Perm (Fin 3))}
    (h : ∀ σ : Equiv.Perm (Fin 3),
      (((0 : Fin 2) ∈ I ↔ σ 1 < σ 0) ∧ ((1 : Fin 2) ∈ I ↔ σ 2 < σ 1)) ↔ σ ∈ S) :
    CoxeterSystem.rightDescentClass (TauCeti.permCoxeterSystem 3) I = S :=
  Set.ext fun σ ↦ permThree_mem_class_iff.trans (h σ)

/-- Right-descent class `D_R⁻¹(∅) = {1}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_rightDescentClass_empty :
    let cs := TauCeti.permCoxeterSystem 3; CoxeterSystem.rightDescentClass cs ∅ = {1} :=
  permThree_class_of_mem <| by simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff]; decide

/-- Right-descent class `D_R⁻¹({0}) = {s₀, s₁ * s₀}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_rightDescentClass_zero :
    let cs := TauCeti.permCoxeterSystem 3
    CoxeterSystem.rightDescentClass cs {0} = {cs.simple 0, cs.simple 1 * cs.simple 0} :=
  permThree_class_of_mem <| by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]; decide

/-- Right-descent class `D_R⁻¹({1}) = {s₁, s₀ * s₁}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_rightDescentClass_one :
    let cs := TauCeti.permCoxeterSystem 3
    CoxeterSystem.rightDescentClass cs {1} = {cs.simple 1, cs.simple 0 * cs.simple 1} :=
  permThree_class_of_mem <| by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]; decide

/-- Right-descent class `D_R⁻¹(Set.univ) = {w₀}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_rightDescentClass_univ :
    let cs := TauCeti.permCoxeterSystem 3
    CoxeterSystem.rightDescentClass cs Set.univ = {cs.longestElement} :=
  permThree_class_of_mem <| by
    simp only [Set.mem_univ, Set.mem_singleton_iff, permThree_longest_eq,
      TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    decide

private lemma permThree_isReduced_010 : (TauCeti.permCoxeterSystem 3).IsReduced [0, 1, 0] := by
  rw [_root_.CoxeterSystem.IsReduced, TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_wordProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]; decide

private lemma permThree_piW_eqs :
    let cs := TauCeti.permCoxeterSystem 3
    piW (R := R) cs (cs.simple 0 * cs.simple 1) = pi (CoxeterMatrix.A 2) 0 * pi _ 1 ∧
      piW (R := R) cs (cs.simple 1 * cs.simple 0) = pi (CoxeterMatrix.A 2) 1 * pi _ 0 ∧
      piW (R := R) cs cs.longestElement = pi (CoxeterMatrix.A 2) 0 * pi _ 1 * pi _ 0 := by
  let cs := TauCeti.permCoxeterSystem 3
  have hw : cs.wordProd [0, 1, 0] = cs.longestElement := by
    rw [permThree_longest_eq, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, mul_assoc]
  exact ⟨by rw [← piW_mul_pi_of_not_isRightDescent cs (by
              rw [← CoxeterSystem.mem_rightDescentSet, permThree_des_all.1]; decide), piW_simple],
    by rw [← piW_mul_pi_of_not_isRightDescent cs (by
          rw [← CoxeterSystem.mem_rightDescentSet, permThree_des_all.2.1]; decide), piW_simple],
    by rw [← hw, piW_wordProd cs permThree_isReduced_010]; simp [mul_assoc]⟩

private lemma set_fin_two_compl :
    ({0} : Set (Fin 2))ᶜ = {1} ∧ ({1} : Set (Fin 2))ᶜ = {0} :=
  ⟨by ext i; fin_cases i <;> decide, by ext i; fin_cases i <;> decide⟩

/-- Explicit formula for `η_{w₀}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_nortonElem_longestElement : let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs cs.longestElement = piW cs cs.longestElement :=
  nortonElem_longestElement _

private lemma nortonElem_of_compl_singleton {w : Equiv.Perm (Fin 3)} {j : Fin 2}
    (hc : (CoxeterSystem.rightDescentSet (TauCeti.permCoxeterSystem 3) w)ᶜ = {j}) :
    let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs w = piW cs w - piW cs w * pi (CoxeterMatrix.A 2) j := by
  intro cs; rw [nortonElem_def, hc, CoxeterSystem.parabolicLongestElement_singleton, hatPiW_simple,
    hatPi_def, mul_sub, mul_one]

/-- Explicit formula for `η_{s₀} = π₀ - π_{s₀ s₁}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_nortonElem_simple_zero : let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs (cs.simple 0) =
      pi (CoxeterMatrix.A 2) 0 - piW cs (cs.simple 0 * cs.simple 1) := by
  intro cs; rw [nortonElem_of_compl_singleton (permThree_des_all.1.symm ▸ set_fin_two_compl.1),
    piW_simple, (permThree_piW_eqs (R := R)).1]

/-- Explicit formula for `η_{s₁ s₀} = π_{s₁ s₀} - π_{w₀}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_nortonElem_simple_one_mul_zero : let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs (cs.simple 1 * cs.simple 0) =
      piW cs (cs.simple 1 * cs.simple 0) - piW cs cs.longestElement := by
  intro cs; have hm : CoxeterMatrix.A 2 0 1 = 3 := TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)
  rw [nortonElem_of_compl_singleton (permThree_des_all.2.2.2.symm ▸ set_fin_two_compl.1),
    (permThree_piW_eqs (R := R)).2.1, (permThree_piW_eqs (R := R)).2.2,
    (pi_braid_of_eq_three hm).symm]

/-- Explicit formula for `η_{s₁} = π₁ - π_{s₁ s₀}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_nortonElem_simple_one : let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs (cs.simple 1) =
      pi (CoxeterMatrix.A 2) 1 - piW cs (cs.simple 1 * cs.simple 0) := by
  intro cs; rw [nortonElem_of_compl_singleton (permThree_des_all.2.1.symm ▸ set_fin_two_compl.2),
    piW_simple, (permThree_piW_eqs (R := R)).2.1]

/-- Explicit formula for `η_{s₀ s₁} = π_{s₀ s₁} - π_{w₀}` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_nortonElem_simple_zero_mul_one : let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs (cs.simple 0 * cs.simple 1) =
      piW cs (cs.simple 0 * cs.simple 1) - piW cs cs.longestElement := by
  intro cs; rw [nortonElem_of_compl_singleton (permThree_des_all.2.2.1.symm ▸ set_fin_two_compl.2),
    (permThree_piW_eqs (R := R)).1, (permThree_piW_eqs (R := R)).2.2]

private lemma ring_hatPi_three {A : Type*} [Ring A] (x y : A) (hx : x * x = x) :
    (1 - x) * ((1 - y) * (1 - x)) = 1 - x - y + x * y + y * x - x * y * x := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, hx, ← mul_assoc]; abel

/-- Explicit formula for `η_1` on `Equiv.Perm (Fin 3)`. -/
theorem permThree_nortonElem_one : let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs 1 =
      1 - pi (CoxeterMatrix.A 2) 0 - pi (CoxeterMatrix.A 2) 1 +
        piW cs (cs.simple 0 * cs.simple 1) + piW cs (cs.simple 1 * cs.simple 0) -
        piW cs cs.longestElement := by
  intro cs
  have hw : cs.wordProd [0, 1, 0] = cs.longestElement := by
    rw [permThree_longest_eq, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, mul_assoc]
  rw [nortonElem_one, ← hw, hatPiW_wordProd cs permThree_isReduced_010]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hatPi_def]
  rw [(permThree_piW_eqs (R := R)).1, (permThree_piW_eqs (R := R)).2.1, hw,
    (permThree_piW_eqs (R := R)).2.2]
  exact ring_hatPi_three _ _ (pi_mul_self (CoxeterMatrix.A 2) 0)

/-- In `Equiv.Perm (Fin 3)`, the four extremal Norton elements `η_{α_I}` sum directly to `1`. -/
theorem permThree_sum_nortonElem_descentMin : let cs := TauCeti.permCoxeterSystem 3
    nortonElem (R := R) cs (CoxeterSystem.descentMin cs ∅) +
      nortonElem cs (CoxeterSystem.descentMin cs {0}) +
      nortonElem cs (CoxeterSystem.descentMin cs {1}) +
      nortonElem cs (CoxeterSystem.descentMin cs Set.univ) = 1 := by
  intro cs; rw [CoxeterSystem.descentMin_def, CoxeterSystem.parabolicLongestElement_empty,
    CoxeterSystem.descentMin_def, CoxeterSystem.parabolicLongestElement_singleton,
    CoxeterSystem.descentMin_def, CoxeterSystem.parabolicLongestElement_singleton,
    CoxeterSystem.descentMin_def, CoxeterSystem.parabolicLongestElement_univ,
    permThree_nortonElem_one, permThree_nortonElem_simple_zero, permThree_nortonElem_simple_one,
    permThree_nortonElem_longestElement]; abel

/-- **Identity `e_I = η_{α_I}` on `Equiv.Perm (Fin 3)`**: `nortonIdempotent cs₃ R I = η_{α_I}`. -/
theorem permThree_nortonIdempotent_eq_nortonElem_descentMin (I : Set (Fin 2)) :
    let cs := TauCeti.permCoxeterSystem 3
    nortonIdempotent cs R I = nortonElem cs (CoxeterSystem.descentMin cs I) := by
  classical intro cs; symm
  refine eq_nortonIdempotent_of_mem_of_sum_eq_one cs
    (fun J ↦ nortonElem_descentMin_mem_nortonIdeal cs J) ?_ I
  have huniv : (Finset.univ : Finset (Set (Fin 2))) = {∅, {0}, {1}, Set.univ} := by
    ext J; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Set.ext_iff, Fin.forall_fin_two, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_univ]
    have := Classical.em ((0 : Fin 2) ∈ J); have := Classical.em ((1 : Fin 2) ∈ J); tauto
  rw [huniv, Finset.sum_insert (by simp [Set.ext_iff]), Finset.sum_insert (by simp [Set.ext_iff]),
    Finset.sum_pair fun h ↦ absurd (Set.ext_iff.mp h 0) (by decide), ← add_assoc, ← add_assoc]
  exact permThree_sum_nortonElem_descentMin (R := R)

/-- On `Equiv.Perm (Fin 3)`, `I ↦ nortonElem cs₃ (cs₃.descentMin I)` is complete and orthogonal. -/
theorem permThree_completeOrthogonalIdempotents_nortonElem_descentMin :
    let cs := TauCeti.permCoxeterSystem 3
    CompleteOrthogonalIdempotents
      (fun I : Set (Fin 2) ↦ nortonElem (R := R) cs (CoxeterSystem.descentMin cs I)) := by
  intro cs
  rw [show (fun I : Set (Fin 2) ↦ nortonElem (R := R) cs (CoxeterSystem.descentMin cs I)) =
    nortonIdempotent cs R from funext fun I ↦
      (permThree_nortonIdempotent_eq_nortonElem_descentMin (R := R) I).symm]
  exact completeOrthogonalIdempotents_nortonIdempotent cs R
end PermThreeWitness
end ZeroHeckeAlgebra

end PaperLib
