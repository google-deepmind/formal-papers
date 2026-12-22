module

public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Classification
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Schläfli Double-Sixes, Weyl Reflections, and Cremona–Gale Duality

In the cubic-surface del Pezzo lattice $\mathbb{I}_{1, 6}$ ($r = 6$), a *skew six-tuple* (marking)
is a family of six pairwise orthogonal Castelnuovo $(-1)$-classes, and a *Schläfli double-six* is a
pair $(a, b)$ of skew six-tuples with $B_6(a_i, b_j) = 1 - \delta_{i, j}$. This module develops the
general $(-2)$-root Weyl reflection $s_\alpha$, proves that every skew six-tuple $a$ determines a
unique blowdown plane class $H_a$ satisfying $3 H_a = -K_6 + \sum_i a_i$, an $E_6$ double-six root
$r_a = 2 H_a - \sum_i a_i \in \Phi(6)$, and a unique complementary six-tuple $b_i = a_i + r_a$,
splits $\mathcal{E}(6)$ into $6 + 6 + 15$, establishes the exact bijection between the $36$
unordered double-sixes and the $36$ opposite-root pairs in $\Phi(6)$, and proves the projective
Cremona pullback identity and Coble–Cremona Gale duality over any field $K$.

## Main declarations

* `AlgebraicGeometry.delPezzoRootReflection`, `AlgebraicGeometry.delPezzoRootReflectionEquiv`,
  `AlgebraicGeometry.delPezzoRootReflectionIsometryEquiv`,
  `AlgebraicGeometry.IsDelPezzoSkewSixTuple`, `AlgebraicGeometry.IsSchlafliDoubleSix`,
  `AlgebraicGeometry.standardSixTupleA`, `AlgebraicGeometry.standardSixTupleB`,
  `AlgebraicGeometry.standardResidualLine`.
* `AlgebraicGeometry.doubleSixHyperplane`, `AlgebraicGeometry.three_smul_doubleSixHyperplane`,
  `AlgebraicGeometry.existsUnique_doubleSixHyperplane`, `AlgebraicGeometry.doubleSixMarkingEquiv`,
  `AlgebraicGeometry.doubleSixRoot`, `AlgebraicGeometry.isDelPezzoRoot_doubleSixRoot`,
  `AlgebraicGeometry.schlafliComplement`,
  `AlgebraicGeometry.isSchlafliDoubleSix_schlafliComplement`,
  `AlgebraicGeometry.existsUnique_schlafliComplement`,
  `AlgebraicGeometry.eq_schlafliComplement_of_isSchlafliDoubleSix`,
  `AlgebraicGeometry.schlafliComplement_involutive`,
  `AlgebraicGeometry.mem_delPezzoMinusOneSet_six_iff_doubleSix`.
* `AlgebraicGeometry.IsDelPezzoHalfDoubleSix`, `AlgebraicGeometry.halfDoubleSixRoot`,
  `AlgebraicGeometry.rootHalfDoubleSix`, `AlgebraicGeometry.delPezzoRootPairFinset`,
  `AlgebraicGeometry.delPezzoDoubleSixFinset`, `AlgebraicGeometry.card_delPezzoRootPairFinset`,
  `AlgebraicGeometry.card_delPezzoDoubleSixFinset`,
  `AlgebraicGeometry.delPezzoDoubleSixEquivRootPair`.
* `AlgebraicGeometry.cremonaSixPoints`, `AlgebraicGeometry.cremonaQuadMap`,
  `AlgebraicGeometry.cremonaSixPerm`, `AlgebraicGeometry.AreGaleDual`,
  `AlgebraicGeometry.cremonaSixPoints_dotProduct_cremonaQuadMap_eq_zero_iff`,
  `AlgebraicGeometry.areGaleDual_comm`, `AlgebraicGeometry.areGaleDual_mulVec_left`,
  `AlgebraicGeometry.areGaleDual_mulVec_right`, `AlgebraicGeometry.rank_cremonaSixPoints`,
  `AlgebraicGeometry.areGaleDual_cremonaSixPoints`.
* `AlgebraicGeometry.exists_isDelPezzoSkewSixTuple_and_not`,
  `AlgebraicGeometry.exists_isSchlafliDoubleSix_and_not`,
  `AlgebraicGeometry.exists_isDelPezzoHalfDoubleSix_and_not`,
  `AlgebraicGeometry.exists_areGaleDual_and_not_rat`.

## References

* Valentina Beorchia, Rosa M. Miró-Roig, *Configurations of eigenpoints*, arXiv:2205.05196
  (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace AlgebraicGeometry

section RootReflection

/-- Weyl linear reflection $s_\alpha(v) := v + B_r(v, \alpha)\,\alpha$ in $\mathbb{I}_{1, r}$. -/
def delPezzoRootReflection (r : ℕ) (α : ℤ × (Fin r → ℤ)) :
    (ℤ × (Fin r → ℤ)) →ₗ[ℤ] (ℤ × (Fin r → ℤ)) where
  toFun v := v + delPezzoForm r v α • α
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply, add_smul]; abel
  map_smul' _ _ := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]

@[simp, grind =] theorem delPezzoRootReflection_apply (r : ℕ) (α v : ℤ × (Fin r → ℤ)) :
    delPezzoRootReflection r α v = v + delPezzoForm r v α • α := rfl

/-- The reflection in `cremonaRoot r i j k` coincides with `cremonaReflection r i j k`. -/
theorem delPezzoRootReflection_cremonaRoot (r : ℕ) (i j k : Fin r) :
    delPezzoRootReflection r (cremonaRoot r i j k) = cremonaReflection r i j k :=
  LinearMap.ext fun _ ↦ rfl

variable {r : ℕ} {α : ℤ × (Fin r → ℤ)}

/-- For every primitive $(-2)$-root $\alpha \in \Phi(r)$, $s_\alpha$ is involutive. -/
theorem delPezzoRootReflection_involutive (hα : IsDelPezzoRoot r α) :
    Function.Involutive (delPezzoRootReflection r α) := fun v ↦ by
  simp only [delPezzoRootReflection_apply, map_add, map_smul, hα.1]; module

/-- For every primitive $(-2)$-root $\alpha \in \Phi(r)$, $s_\alpha(\alpha) = -\alpha$. -/
theorem delPezzoRootReflection_self (hα : IsDelPezzoRoot r α) :
    delPezzoRootReflection r α α = -α := by
  rw [delPezzoRootReflection_apply, hα.1]; module

/-- For every primitive $(-2)$-root $\alpha \in \Phi(r)$, $s_\alpha$ preserves $B_r$. -/
theorem delPezzoForm_delPezzoRootReflection (hα : IsDelPezzoRoot r α)
    (u v : ℤ × (Fin r → ℤ)) :
    delPezzoForm r (delPezzoRootReflection r α u) (delPezzoRootReflection r α v) =
      delPezzoForm r u v := by
  have hsymm : delPezzoForm r α v = delPezzoForm r v α := delPezzoForm_comm r _ _
  simp only [delPezzoRootReflection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hα.1, hsymm, smul_eq_mul]; ring

/-- For every primitive $(-2)$-root $\alpha \in \Phi(r)$, $s_\alpha$ fixes $K_r$. -/
theorem delPezzoRootReflection_canonical (hα : IsDelPezzoRoot r α) :
    delPezzoRootReflection r α (delPezzoCanonical r) = delPezzoCanonical r := by
  rw [delPezzoRootReflection_apply, hα.2, zero_smul, add_zero]

/-- Bundled $\mathbb{Z}$-linear equivalence induced by `delPezzoRootReflection r α`. -/
def delPezzoRootReflectionEquiv (hα : IsDelPezzoRoot r α) :
    (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) where
  toLinearMap := delPezzoRootReflection r α
  invFun := delPezzoRootReflection r α
  left_inv := delPezzoRootReflection_involutive hα
  right_inv := delPezzoRootReflection_involutive hα

@[simp, grind =] theorem delPezzoRootReflectionEquiv_apply (hα : IsDelPezzoRoot r α)
    (v : ℤ × (Fin r → ℤ)) :
    delPezzoRootReflectionEquiv hα v = delPezzoRootReflection r α v := rfl

@[simp, grind =] theorem delPezzoRootReflectionEquiv_symm (hα : IsDelPezzoRoot r α) :
    (delPezzoRootReflectionEquiv hα).symm = delPezzoRootReflectionEquiv hα :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Bundled bilinear-form isometry equivalence induced by `delPezzoRootReflection r α`. -/
def delPezzoRootReflectionIsometryEquiv (hα : IsDelPezzoRoot r α) :
    (delPezzoForm r).IsometryEquiv (delPezzoForm r) where
  toLinearEquiv := delPezzoRootReflectionEquiv hα
  map_app' := delPezzoForm_delPezzoRootReflection hα

@[simp, grind =] theorem delPezzoRootReflectionIsometryEquiv_apply (hα : IsDelPezzoRoot r α)
    (v : ℤ × (Fin r → ℤ)) :
    delPezzoRootReflectionIsometryEquiv hα v = delPezzoRootReflection r α v := rfl

@[grind =] theorem isDelPezzoMinusOne_delPezzoRootReflection_iff (hα : IsDelPezzoRoot r α)
    (v : ℤ × (Fin r → ℤ)) :
    IsDelPezzoMinusOne r (delPezzoRootReflection r α v) ↔ IsDelPezzoMinusOne r v := by
  have hiso := delPezzoForm_delPezzoRootReflection hα (delPezzoCanonical r) v
  rw [delPezzoRootReflection_canonical hα] at hiso
  rw [isDelPezzoMinusOne_iff, isDelPezzoMinusOne_iff,
    delPezzoForm_delPezzoRootReflection hα v v, hiso]

@[grind =] theorem isDelPezzoRoot_delPezzoRootReflection_iff (hα : IsDelPezzoRoot r α)
    (β : ℤ × (Fin r → ℤ)) :
    IsDelPezzoRoot r (delPezzoRootReflection r α β) ↔ IsDelPezzoRoot r β := by
  have hiso := delPezzoForm_delPezzoRootReflection hα (delPezzoCanonical r) β
  rw [delPezzoRootReflection_canonical hα] at hiso
  rw [isDelPezzoRoot_iff, isDelPezzoRoot_iff, delPezzoForm_delPezzoRootReflection hα β β, hiso]

@[grind =] theorem isDelPezzoRoot_neg_iff : IsDelPezzoRoot r (-α) ↔ IsDelPezzoRoot r α := by
  have h1 : delPezzoForm r (-α) (-α) = delPezzoForm r α α := by simp [sub_eq_add_neg, add_comm]
  rw [isDelPezzoRoot_iff, isDelPezzoRoot_iff, h1, map_neg, neg_eq_zero]

end RootReflection

section SkewSixTuplesAndDoubleSixes

/-- A *skew six-tuple* (marking) in $\mathcal{E}(6)$ is a $6$-tuple of pairwise orthogonal
Castelnuovo $(-1)$-classes in $\mathbb{I}_{1, 6}$. -/
def IsDelPezzoSkewSixTuple (a : Fin 6 → ℤ × (Fin 6 → ℤ)) : Prop :=
  (∀ i : Fin 6, IsDelPezzoMinusOne 6 (a i)) ∧
    ∀ i j : Fin 6, i ≠ j → delPezzoForm 6 (a i) (a j) = 0

theorem isDelPezzoSkewSixTuple_def (a : Fin 6 → ℤ × (Fin 6 → ℤ)) :
    IsDelPezzoSkewSixTuple a =
      ((∀ i : Fin 6, IsDelPezzoMinusOne 6 (a i)) ∧
        ∀ i j : Fin 6, i ≠ j → delPezzoForm 6 (a i) (a j) = 0) := rfl

/-- A *Schläfli double-six* is a pair $(a, b)$ of skew six-tuples in $\mathcal{E}(6)$ with
$B_6(a_i, b_j) = 1 - \delta_{i, j}$. -/
def IsSchlafliDoubleSix (a b : Fin 6 → ℤ × (Fin 6 → ℤ)) : Prop :=
  IsDelPezzoSkewSixTuple a ∧ IsDelPezzoSkewSixTuple b ∧
    ∀ i j : Fin 6, delPezzoForm 6 (a i) (b j) = if i = j then 0 else 1

theorem isSchlafliDoubleSix_def (a b : Fin 6 → ℤ × (Fin 6 → ℤ)) :
    IsSchlafliDoubleSix a b =
      (IsDelPezzoSkewSixTuple a ∧ IsDelPezzoSkewSixTuple b ∧
        ∀ i j : Fin 6, delPezzoForm 6 (a i) (b j) = if i = j then 0 else 1) := rfl

variable {a b : Fin 6 → ℤ × (Fin 6 → ℤ)}

@[grind =] theorem isDelPezzoSkewSixTuple_iff :
    IsDelPezzoSkewSixTuple a ↔
      (∀ i : Fin 6, IsDelPezzoMinusOne 6 (a i)) ∧
        ∀ i j : Fin 6, i ≠ j → delPezzoForm 6 (a i) (a j) = 0 := Iff.rfl

@[grind =] theorem isSchlafliDoubleSix_iff :
    IsSchlafliDoubleSix a b ↔
      IsDelPezzoSkewSixTuple a ∧ IsDelPezzoSkewSixTuple b ∧
        ∀ i j : Fin 6, delPezzoForm 6 (a i) (b j) = if i = j then 0 else 1 := Iff.rfl

/-- Gram pairing $B_6(a_i, a_j) = -\delta_{i, j}$ for any skew six-tuple $a$. -/
theorem delPezzoForm_of_isDelPezzoSkewSixTuple (ha : IsDelPezzoSkewSixTuple a) (i j : Fin 6) :
    delPezzoForm 6 (a i) (a j) = if i = j then -1 else 0 := by
  by_cases hij : i = j <;> [subst hij; simp [hij, ha.2 i j hij]]
  simp [(ha.1 i).1]

/-- Every skew six-tuple in $\mathcal{E}(6)$ is injective. -/
theorem injective_of_isDelPezzoSkewSixTuple (ha : IsDelPezzoSkewSixTuple a) :
    Function.Injective a := by
  intro i j hij; by_contra hne
  have h1 := (ha.1 i).1; have h0 := ha.2 i j hne; rw [hij] at h1 h0; omega

/-- Permuting indices preserves `IsDelPezzoSkewSixTuple`. -/
theorem isDelPezzoSkewSixTuple_comp_equiv (σ : Equiv.Perm (Fin 6)) :
    IsDelPezzoSkewSixTuple (a ∘ σ) ↔ IsDelPezzoSkewSixTuple a :=
  ⟨fun h ↦ ⟨fun i ↦ by simpa using h.1 (σ.symm i), fun i j hij ↦ by
      simpa using h.2 (σ.symm i) (σ.symm j) (by simp [hij])⟩,
    fun h ↦ ⟨fun i ↦ h.1 (σ i), fun i j hij ↦ h.2 (σ i) (σ j) (fun h' ↦ hij (σ.injective h'))⟩⟩

/-- Any $B_6$-isometry fixing $K_6$ preserves `IsDelPezzoSkewSixTuple`. -/
theorem isDelPezzoSkewSixTuple_comp_isometry (ha : IsDelPezzoSkewSixTuple a)
    (f : (ℤ × (Fin 6 → ℤ)) →ₗ[ℤ] (ℤ × (Fin 6 → ℤ)))
    (hiso : ∀ u v, delPezzoForm 6 (f u) (f v) = delPezzoForm 6 u v)
    (hK : f (delPezzoCanonical 6) = delPezzoCanonical 6) :
    IsDelPezzoSkewSixTuple (f ∘ a) :=
  ⟨fun i ↦ ⟨by rw [Function.comp_apply, hiso, (ha.1 i).1],
      by rw [Function.comp_apply, ← hK, hiso, (ha.1 i).2]⟩,
    fun i j hij ↦ by rw [Function.comp_apply, Function.comp_apply, hiso, ha.2 i j hij]⟩

/-- Symmetry of the Schläfli double-six relation: $(a, b)$ is a double-six iff $(b, a)$ is. -/
theorem isSchlafliDoubleSix_comm : IsSchlafliDoubleSix a b ↔ IsSchlafliDoubleSix b a := by
  constructor <;> intro ⟨ha, hb, hab⟩ <;> refine ⟨hb, ha, fun i j ↦ ?_⟩ <;>
    rw [delPezzoForm_comm, hab j i] <;> simp [eq_comm]

/-- The two halves of any Schläfli double-six have disjoint ranges. -/
theorem ne_of_isSchlafliDoubleSix (hab : IsSchlafliDoubleSix a b) (i j : Fin 6) : a i ≠ b j := by
  intro heq; have h1 := (hab.1.1 i).1; have h2 := hab.2.2 i j
  rw [← heq] at h2; split_ifs at h2 <;> omega

/-- Simultaneous permutation of indices preserves `IsSchlafliDoubleSix`. -/
theorem isSchlafliDoubleSix_comp_equiv (σ : Equiv.Perm (Fin 6)) :
    IsSchlafliDoubleSix (a ∘ σ) (b ∘ σ) ↔ IsSchlafliDoubleSix a b := by
  rw [isSchlafliDoubleSix_iff, isSchlafliDoubleSix_iff,
    isDelPezzoSkewSixTuple_comp_equiv, isDelPezzoSkewSixTuple_comp_equiv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · simpa [Equiv.apply_symm_apply] using h (σ.symm i) (σ.symm j)
  · simpa [σ.injective.eq_iff] using h (σ i) (σ j)

/-- First standard six-tuple $a_i = E_{6, i}$ in $\mathbb{I}_{1, 6}$. -/
def standardSixTupleA (i : Fin 6) : ℤ × (Fin 6 → ℤ) := delPezzoExceptional 6 i

theorem standardSixTupleA_def (i : Fin 6) : standardSixTupleA i = delPezzoExceptional 6 i := rfl

@[simp, grind =] theorem standardSixTupleA_fst (i : Fin 6) : (standardSixTupleA i).1 = 0 := rfl

@[simp, grind =] theorem standardSixTupleA_snd (i : Fin 6) :
    (standardSixTupleA i).2 = Pi.single i 1 := rfl

/-- Second standard six-tuple $b_i = 2 H_6 - \sum_{j \ne i} E_{6, j}$ in $\mathbb{I}_{1, 6}$. -/
def standardSixTupleB (i : Fin 6) : ℤ × (Fin 6 → ℤ) := (2, fun j ↦ if j = i then 0 else -1)

theorem standardSixTupleB_def (i : Fin 6) :
    standardSixTupleB i = (2, fun j ↦ if j = i then 0 else -1) := rfl

@[simp, grind =] theorem standardSixTupleB_fst (i : Fin 6) : (standardSixTupleB i).1 = 2 := rfl

@[simp, grind =] theorem standardSixTupleB_snd_apply (i j : Fin 6) :
    (standardSixTupleB i).2 j = if j = i then 0 else -1 := rfl

/-- Standard residual line class $H_6 - E_{6, i} - E_{6, j}$ in $\mathbb{I}_{1, 6}$. -/
def standardResidualLine (i j : Fin 6) : ℤ × (Fin 6 → ℤ) :=
  (1, fun k ↦ if k = i ∨ k = j then -1 else 0)

theorem standardResidualLine_def (i j : Fin 6) :
    standardResidualLine i j = (1, fun k ↦ if k = i ∨ k = j then -1 else 0) := rfl

@[simp, grind =] theorem standardResidualLine_fst (i j : Fin 6) :
    (standardResidualLine i j).1 = 1 := rfl

@[simp, grind =] theorem standardResidualLine_snd_apply (i j k : Fin 6) :
    (standardResidualLine i j).2 k = if k = i ∨ k = j then -1 else 0 := rfl

/-- The standard exceptional six-tuple `standardSixTupleA` is a skew six-tuple. -/
theorem isDelPezzoSkewSixTuple_standardSixTupleA :
    IsDelPezzoSkewSixTuple standardSixTupleA :=
  ⟨fun i ↦ isDelPezzoMinusOne_exceptional 6 i, fun i j hij ↦ by
    rw [standardSixTupleA_def, standardSixTupleA_def, delPezzoForm_exceptional_exceptional,
      ite_eq_right_iff]; exact fun h ↦ (hij h).elim⟩

/-- The standard conic six-tuple `standardSixTupleB` is a skew six-tuple. -/
theorem isDelPezzoSkewSixTuple_standardSixTupleB :
    IsDelPezzoSkewSixTuple standardSixTupleB := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩ <;>
    [revert i; revert i; revert i j hij] <;> decide

/-- `(standardSixTupleA, standardSixTupleB)` is a Schläfli double-six. -/
theorem isSchlafliDoubleSix_standard :
    IsSchlafliDoubleSix standardSixTupleA standardSixTupleB :=
  ⟨isDelPezzoSkewSixTuple_standardSixTupleA, isDelPezzoSkewSixTuple_standardSixTupleB, by decide⟩

/-- For distinct $i \ne j$, `standardResidualLine i j` is a Castelnuovo $(-1)$-class. -/
theorem isDelPezzoMinusOne_standardResidualLine {i j : Fin 6} (hij : i ≠ j) :
    IsDelPezzoMinusOne 6 (standardResidualLine i j) := by
  refine ⟨?_, ?_⟩ <;> revert hij <;> revert i j <;> decide

end SkewSixTuplesAndDoubleSixes

section CanonicalPlaneAndInvolution

/-- Canonical blowdown plane class $H_a$ associated to a six-tuple $a$, defined explicitly by
coordinatewise division of $-K_6 + \sum_i a_i$ by $3$. -/
def doubleSixHyperplane (a : Fin 6 → ℤ × (Fin 6 → ℤ)) : ℤ × (Fin 6 → ℤ) :=
  let w := delPezzoAnticanonical 6 + ∑ i : Fin 6, a i
  (w.1 / 3, fun k ↦ w.2 k / 3)

theorem doubleSixHyperplane_def (a : Fin 6 → ℤ × (Fin 6 → ℤ)) :
    doubleSixHyperplane a =
      ((delPezzoAnticanonical 6 + ∑ i : Fin 6, a i).1 / 3,
        fun k ↦ (delPezzoAnticanonical 6 + ∑ i : Fin 6, a i).2 k / 3) := rfl

@[simp, grind =] theorem doubleSixHyperplane_fst (a : Fin 6 → ℤ × (Fin 6 → ℤ)) :
    (doubleSixHyperplane a).1 = (delPezzoAnticanonical 6 + ∑ i : Fin 6, a i).1 / 3 := rfl

@[simp, grind =] theorem doubleSixHyperplane_snd_apply (a : Fin 6 → ℤ × (Fin 6 → ℤ)) (k : Fin 6) :
    (doubleSixHyperplane a).2 k = (delPezzoAnticanonical 6 + ∑ i : Fin 6, a i).2 k / 3 := rfl

variable {a b : Fin 6 → ℤ × (Fin 6 → ℤ)}

private lemma anticanonical_add_sum_pairings (ha : IsDelPezzoSkewSixTuple a) :
    let w := delPezzoAnticanonical 6 + ∑ i : Fin 6, a i
    (∀ i : Fin 6, delPezzoForm 6 w (a i) = 0) ∧ delPezzoForm 6 w w = 9 := by
  intro w
  have hanti : ∀ i : Fin 6, delPezzoForm 6 (delPezzoAnticanonical 6) (a i) = 1 := fun i ↦ by
    rw [delPezzoAnticanonical_eq_neg_canonical, map_neg, LinearMap.neg_apply, (ha.1 i).2]; ring
  have hwa : ∀ i : Fin 6, delPezzoForm 6 w (a i) = 0 := fun i ↦ by
    simp only [w, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, hanti i]
    rw [Finset.sum_congr rfl fun j _ ↦ delPezzoForm_of_isDelPezzoSkewSixTuple ha j i]; simp
  refine ⟨hwa, ?_⟩
  have hwK : delPezzoForm 6 w (delPezzoAnticanonical 6) = 9 := by
    rw [delPezzoForm_comm]
    simp only [w, map_add, map_sum, delPezzoForm_anticanonical_self, hanti, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; norm_num
  have hww : delPezzoForm 6 w w =
      delPezzoForm 6 w (delPezzoAnticanonical 6) + ∑ i : Fin 6, delPezzoForm 6 w (a i) := by
    simp only [w, map_add, map_sum]
  rw [hww, hwK]; simp [hwa]

private lemma eq_zero_of_orth_skewSixTuple_and_w (ha : IsDelPezzoSkewSixTuple a)
    {y : ℤ × (Fin 6 → ℤ)}
    (hyw : delPezzoForm 6 (delPezzoAnticanonical 6 + ∑ i : Fin 6, a i) y = 0)
    (hya : ∀ i : Fin 6, delPezzoForm 6 (a i) y = 0) : y = 0 := by
  by_contra hne
  let w := delPezzoAnticanonical 6 + ∑ i : Fin 6, a i
  obtain ⟨hwa, hww⟩ := anticanonical_add_sum_pairings ha
  have hKeq : delPezzoCanonical 6 = -w + ∑ i : Fin 6, a i := by
    simp [w, delPezzoAnticanonical_eq_neg_canonical]
  have hyK : y ∈ (delPezzoForm 6).orthogonal (ℤ ∙ delPezzoCanonical 6) := by
    rw [mem_orthogonal_span_canonical_iff, hKeq, map_add, map_neg, map_sum,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, hyw]; simp [hya]
  have hyy_ne : delPezzoForm 6 y y ≠ 0 := by
    have hle := delPezzoForm_self_le_neg_two_of_mem_orthogonal (by decide) hyK hne; omega
  let f : Fin 6 ⊕ Bool → ℤ × (Fin 6 → ℤ) := Sum.elim a (fun c ↦ if c then w else y)
  have hf_orth : ∀ i j, i ≠ j → delPezzoForm 6 (f i) (f j) = 0 := by
    rintro (i | false | true) (j | false | true) hij
    · exact ha.2 i j fun h ↦ hij (congrArg Sum.inl h)
    · exact hya i
    · rw [delPezzoForm_comm]; exact hwa i
    · rw [delPezzoForm_comm]; exact hya j
    · exact (hij rfl).elim
    · rw [delPezzoForm_comm]; exact hyw
    · exact hwa j
    · exact hyw
    · exact (hij rfl).elim
  have hf_self : ∀ i, delPezzoForm 6 (f i) (f i) ≠ 0 := by
    rintro (i | false | true)
    · rw [show f (Sum.inl i) = a i from rfl, (ha.1 i).1]; decide
    · exact hyy_ne
    · rw [show f (Sum.inr true) = w from rfl, hww]; decide
  have hli : LinearIndependent ℤ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hpair : delPezzoForm 6 (∑ j, c j • f j) (f i) = 0 := by rw [hc, map_zero]; rfl
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hpair
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hf_orth j i hji, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (hf_self i)
  have hcard := hli.fintype_card_le_finrank
  have hfin : Module.finrank ℤ (ℤ × (Fin 6 → ℤ)) = 7 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi]; decide
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, hfin] at hcard; omega

private lemma nine_smul_proj_eq (ha : IsDelPezzoSkewSixTuple a) (x : ℤ × (Fin 6 → ℤ))
    (hx : ∀ i : Fin 6, delPezzoForm 6 (a i) x = 0) :
    let w := delPezzoAnticanonical 6 + ∑ i : Fin 6, a i
    (9 : ℤ) • x = delPezzoForm 6 w x • w := by
  intro w; obtain ⟨hwa, hww⟩ := anticanonical_add_sum_pairings ha
  refine sub_eq_zero.mp (eq_zero_of_orth_skewSixTuple_and_w ha
    (y := (9 : ℤ) • x - delPezzoForm 6 w x • w) ?_ fun i ↦ ?_)
  · rw [map_sub, map_smul, map_smul, hww, smul_eq_mul, smul_eq_mul]; ring
  · rw [map_sub, map_smul, map_smul, hx i, delPezzoForm_comm 6 (a i) w, hwa i]; simp

/-- For every skew six-tuple $a$, $3 H_a = -K_6 + \sum_{i} a_i$. -/
theorem three_smul_doubleSixHyperplane (ha : IsDelPezzoSkewSixTuple a) :
    (3 : ℤ) • doubleSixHyperplane a = delPezzoAnticanonical 6 + ∑ i : Fin 6, a i := by
  let w := delPezzoAnticanonical 6 + ∑ i : Fin 6, a i
  obtain ⟨hwa, hww⟩ := anticanonical_add_sum_pairings ha
  have hdvd : ∀ v : ℤ × (Fin 6 → ℤ), (3 : ℤ) ∣ delPezzoForm 6 w v := fun v ↦ by
    let x := v + ∑ i : Fin 6, delPezzoForm 6 v (a i) • a i
    have hx : ∀ j : Fin 6, delPezzoForm 6 (a j) x = 0 := fun j ↦ by
      simp only [x, map_add, map_sum, map_smul, delPezzoForm_comm 6 (a j) v]
      rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [delPezzoForm_comm 6 (a j) (a i), delPezzoForm_of_isDelPezzoSkewSixTuple ha i j]]; simp
    have hwx : delPezzoForm 6 w x = delPezzoForm 6 w v := by
      rw [show x = v + ∑ i : Fin 6, delPezzoForm 6 v (a i) • a i from rfl, map_add, map_sum,
        Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hwa i, smul_zero], add_zero]
    have hsq := congrArg (fun u ↦ delPezzoForm 6 u u) (nine_smul_proj_eq ha x hx)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hww] at hsq
    have hsq0 : ((delPezzoForm 6 w x % 3) ^ 2) % 3 = 0 := by
      have h1 : (delPezzoForm 6 w x) ^ 2 % 3 = 0 := by
        have : (delPezzoForm 6 w x) ^ 2 = 9 * delPezzoForm 6 x x := by linarith
        rw [this]; omega
      simpa [sq, Int.mul_emod] using h1
    rw [← hwx]; set m := delPezzoForm 6 w x % 3
    have hm_lo : 0 ≤ m := Int.emod_nonneg _ (by decide)
    have hm_hi : m < 3 := Int.emod_lt_of_pos _ (by decide)
    have hm0 : m = 0 := by interval_cases m <;> simp at hsq0 ⊢
    exact Int.dvd_of_emod_eq_zero hm0
  have hdvd1 : (3 : ℤ) ∣ w.1 := by simpa [delPezzoHyperplane_def] using hdvd (delPezzoHyperplane 6)
  have hdvd2 : ∀ k : Fin 6, (3 : ℤ) ∣ w.2 k := fun k ↦ by
    have h := hdvd (delPezzoExceptional 6 k)
    have hev : delPezzoForm 6 w (delPezzoExceptional 6 k) = -w.2 k := by
      simp [delPezzoForm_apply, delPezzoExceptional_def, Pi.single_apply]
    rw [hev] at h; exact dvd_neg.mp h
  ext
  · simp only [Prod.smul_fst, doubleSixHyperplane_fst, smul_eq_mul]
    exact Int.mul_ediv_cancel' hdvd1
  · rename_i k; simp only [Prod.smul_snd, Pi.smul_apply, doubleSixHyperplane_snd_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hdvd2 k)

/-- Orthogonality $B_6(H_a, a_i) = 0$ for every skew six-tuple $a$. -/
theorem delPezzoForm_doubleSixHyperplane_apply (ha : IsDelPezzoSkewSixTuple a) (i : Fin 6) :
    delPezzoForm 6 (doubleSixHyperplane a) (a i) = 0 := by
  have h := (anticanonical_add_sum_pairings ha).1 i
  rw [← three_smul_doubleSixHyperplane ha, map_smul, LinearMap.smul_apply, smul_eq_mul] at h; omega

/-- Self-intersection $B_6(H_a, H_a) = 1$ for every skew six-tuple $a$. -/
theorem delPezzoForm_doubleSixHyperplane_self (ha : IsDelPezzoSkewSixTuple a) :
    delPezzoForm 6 (doubleSixHyperplane a) (doubleSixHyperplane a) = 1 := by
  have h := (anticanonical_add_sum_pairings ha).2
  rw [← three_smul_doubleSixHyperplane ha] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h; omega

/-- Canonical pairing $B_6(K_6, H_a) = -3$ for every skew six-tuple $a$. -/
theorem delPezzoForm_canonical_doubleSixHyperplane (ha : IsDelPezzoSkewSixTuple a) :
    delPezzoForm 6 (delPezzoCanonical 6) (doubleSixHyperplane a) = -3 := by
  have h : (3 : ℤ) * delPezzoForm 6 (delPezzoCanonical 6) (doubleSixHyperplane a) = -9 := by
    rw [← smul_eq_mul, ← map_smul, three_smul_doubleSixHyperplane ha, map_add, map_sum,
      delPezzoAnticanonical_eq_neg_canonical, map_neg, delPezzoForm_canonical_self]
    simp only [(ha.1 _).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  omega

/-- Canonical class decomposition $K_6 = -3 H_a + \sum_i a_i$ relative to any skew six-tuple $a$. -/
theorem delPezzoCanonical_eq_doubleSixHyperplane (ha : IsDelPezzoSkewSixTuple a) :
    delPezzoCanonical 6 = (-3 : ℤ) • doubleSixHyperplane a + ∑ i : Fin 6, a i := by
  have h := three_smul_doubleSixHyperplane ha; rw [delPezzoAnticanonical_eq_neg_canonical] at h
  have h2 : (3 : ℤ) • doubleSixHyperplane a + delPezzoCanonical 6 = ∑ i : Fin 6, a i := by
    rw [h]; abel
  calc delPezzoCanonical 6
      = (3 : ℤ) • doubleSixHyperplane a + delPezzoCanonical 6 -
          (3 : ℤ) • doubleSixHyperplane a := by abel
    _ = ∑ i : Fin 6, a i - (3 : ℤ) • doubleSixHyperplane a := by rw [h2]
    _ = (-3 : ℤ) • doubleSixHyperplane a + ∑ i : Fin 6, a i := by module

/-- Orthonormal basis expansion $v = B_6(H_a, v) H_a - \sum_i B_6(a_i, v) a_i$ for every
$v \in \mathbb{I}_{1, 6}$ and skew six-tuple $a$. -/
theorem eq_doubleSixHyperplane_expansion (ha : IsDelPezzoSkewSixTuple a)
    (v : ℤ × (Fin 6 → ℤ)) :
    v = delPezzoForm 6 (doubleSixHyperplane a) v • doubleSixHyperplane a -
      ∑ i : Fin 6, delPezzoForm 6 (a i) v • a i := by
  let x := v + ∑ i : Fin 6, delPezzoForm 6 (a i) v • a i
  have hx : ∀ j : Fin 6, delPezzoForm 6 (a j) x = 0 := fun j ↦ by
    simp only [x, map_add, map_sum, map_smul]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [delPezzoForm_of_isDelPezzoSkewSixTuple ha j i]]; simp
  have hHx : delPezzoForm 6 (doubleSixHyperplane a) x =
      delPezzoForm 6 (doubleSixHyperplane a) v := by
    rw [show x = v + ∑ i : Fin 6, delPezzoForm 6 (a i) v • a i from rfl, map_add, map_sum,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, delPezzoForm_doubleSixHyperplane_apply ha i, smul_zero], add_zero]
  have h9x := nine_smul_proj_eq ha x hx; dsimp only at h9x
  rw [← three_smul_doubleSixHyperplane ha, map_smul, LinearMap.smul_apply, smul_eq_mul, hHx,
    smul_smul] at h9x
  have h9x' : (9 : ℤ) • x =
      (9 : ℤ) • (delPezzoForm 6 (doubleSixHyperplane a) v • doubleSixHyperplane a) := by
    rw [h9x, smul_smul]; congr 1; ring
  have h0 : (9 : ℤ) • (x - delPezzoForm 6 (doubleSixHyperplane a) v • doubleSixHyperplane a) = 0 :=
    by rw [smul_sub, h9x', sub_self]
  have hx_eq := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by decide))
  calc v = x - ∑ i : Fin 6, delPezzoForm 6 (a i) v • a i := by simp [x]
    _ = _ := by rw [hx_eq]

/-- Existence and uniqueness of the blowdown plane class $H_a$ for any skew six-tuple $a$. -/
theorem existsUnique_doubleSixHyperplane (ha : IsDelPezzoSkewSixTuple a) :
    ∃! H : ℤ × (Fin 6 → ℤ),
      delPezzoForm 6 H H = 1 ∧
        delPezzoForm 6 (delPezzoCanonical 6) H = -3 ∧
        ∀ i : Fin 6, delPezzoForm 6 H (a i) = 0 := by
  refine ⟨doubleSixHyperplane a,
    ⟨delPezzoForm_doubleSixHyperplane_self ha, delPezzoForm_canonical_doubleSixHyperplane ha,
      delPezzoForm_doubleSixHyperplane_apply ha⟩, ?_⟩
  rintro H ⟨_, hKH, hHa⟩
  have hexp := eq_doubleSixHyperplane_expansion ha H
  have haH : ∀ i : Fin 6, delPezzoForm 6 (a i) H = 0 := fun i ↦ by
    rw [delPezzoForm_comm]; exact hHa i
  simp only [haH, zero_smul, Finset.sum_const_zero, sub_zero] at hexp
  have hc : delPezzoForm 6 (doubleSixHyperplane a) H = 1 := by
    rw [hexp, map_smul, delPezzoForm_canonical_doubleSixHyperplane ha, smul_eq_mul] at hKH; omega
  rw [hexp, hc, one_smul]

/-- Isometry marking equivalence sending $H_6 \mapsto H_a$ and $E_{6, i} \mapsto a_i$ for any skew
six-tuple $a$. -/
def doubleSixMarkingEquiv (ha : IsDelPezzoSkewSixTuple a) :
    (ℤ × (Fin 6 → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin 6 → ℤ)) where
  toFun v := v.1 • doubleSixHyperplane a + ∑ i : Fin 6, v.2 i • a i
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_add,
      Finset.smul_sum, smul_smul, smul_eq_mul]
  invFun v := (delPezzoForm 6 (doubleSixHyperplane a) v, fun i ↦ -delPezzoForm 6 (a i) v)
  left_inv v := by
    ext
    · dsimp only
      rw [map_add, map_smul, smul_eq_mul, delPezzoForm_doubleSixHyperplane_self ha, mul_one,
        map_sum, Finset.sum_eq_zero fun i _ ↦ by
          rw [map_smul, delPezzoForm_doubleSixHyperplane_apply ha i, smul_zero], add_zero]
    · rename_i i; dsimp only
      simp only [map_add, map_sum, map_smul, delPezzoForm_comm 6 (a i) (doubleSixHyperplane a),
        delPezzoForm_doubleSixHyperplane_apply ha, smul_zero, zero_add]
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [delPezzoForm_of_isDelPezzoSkewSixTuple ha i j]]
      simp
  right_inv v := by
    dsimp only; simp only [neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact (eq_doubleSixHyperplane_expansion ha v).symm

@[simp, grind =] theorem doubleSixMarkingEquiv_apply (ha : IsDelPezzoSkewSixTuple a)
    (v : ℤ × (Fin 6 → ℤ)) :
    doubleSixMarkingEquiv ha v = v.1 • doubleSixHyperplane a + ∑ i : Fin 6, v.2 i • a i := rfl

@[simp, grind =] theorem doubleSixMarkingEquiv_symm_apply (ha : IsDelPezzoSkewSixTuple a)
    (v : ℤ × (Fin 6 → ℤ)) :
    (doubleSixMarkingEquiv ha).symm v =
      (delPezzoForm 6 (doubleSixHyperplane a) v, fun i ↦ -delPezzoForm 6 (a i) v) := rfl

/-- `doubleSixMarkingEquiv ha` sends $H_6$ to $H_a$. -/
theorem doubleSixMarkingEquiv_hyperplane (ha : IsDelPezzoSkewSixTuple a) :
    doubleSixMarkingEquiv ha (delPezzoHyperplane 6) = doubleSixHyperplane a := by simp

/-- `doubleSixMarkingEquiv ha` sends $E_{6, i}$ to $a_i$. -/
theorem doubleSixMarkingEquiv_exceptional (ha : IsDelPezzoSkewSixTuple a) (i : Fin 6) :
    doubleSixMarkingEquiv ha (delPezzoExceptional 6 i) = a i := by simp [Pi.single_apply]

/-- `doubleSixMarkingEquiv ha` fixes $K_6$. -/
theorem doubleSixMarkingEquiv_canonical (ha : IsDelPezzoSkewSixTuple a) :
    doubleSixMarkingEquiv ha (delPezzoCanonical 6) = delPezzoCanonical 6 := by
  simp only [doubleSixMarkingEquiv_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply,
    one_smul]
  exact (delPezzoCanonical_eq_doubleSixHyperplane ha).symm

/-- `doubleSixMarkingEquiv ha` is a $B_6$-isometry. -/
theorem delPezzoForm_doubleSixMarkingEquiv (ha : IsDelPezzoSkewSixTuple a)
    (u v : ℤ × (Fin 6 → ℤ)) :
    delPezzoForm 6 (doubleSixMarkingEquiv ha u) (doubleSixMarkingEquiv ha v) =
      delPezzoForm 6 u v := by
  have haH : ∀ i : Fin 6, delPezzoForm 6 (a i) (doubleSixHyperplane a) = 0 := fun i ↦ by
    rw [delPezzoForm_comm]; exact delPezzoForm_doubleSixHyperplane_apply ha i
  have hHv : delPezzoForm 6 (doubleSixHyperplane a) (doubleSixMarkingEquiv ha v) = v.1 := by
    rw [doubleSixMarkingEquiv_apply, map_add, map_smul, smul_eq_mul,
      delPezzoForm_doubleSixHyperplane_self ha, mul_one, map_sum,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, delPezzoForm_doubleSixHyperplane_apply ha i, smul_zero], add_zero]
  have hav : ∀ i : Fin 6, delPezzoForm 6 (a i) (doubleSixMarkingEquiv ha v) = -v.2 i := fun i ↦ by
    simp only [doubleSixMarkingEquiv_apply, map_add, map_sum, map_smul, haH, smul_zero, zero_add]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [delPezzoForm_of_isDelPezzoSkewSixTuple ha i j]]; simp
  rw [doubleSixMarkingEquiv_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hHv, map_sum, LinearMap.sum_apply, delPezzoForm_apply]
  have hsum : ∑ i : Fin 6, delPezzoForm 6 (u.2 i • a i) (doubleSixMarkingEquiv ha v) =
      -∑ i : Fin 6, u.2 i * v.2 i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hav i, mul_neg]
  rw [hsum]; ring

@[grind =] theorem isDelPezzoMinusOne_doubleSixMarkingEquiv_iff (ha : IsDelPezzoSkewSixTuple a)
    (v : ℤ × (Fin 6 → ℤ)) :
    IsDelPezzoMinusOne 6 (doubleSixMarkingEquiv ha v) ↔ IsDelPezzoMinusOne 6 v := by
  have hiso := delPezzoForm_doubleSixMarkingEquiv ha (delPezzoCanonical 6) v
  rw [doubleSixMarkingEquiv_canonical ha] at hiso
  rw [isDelPezzoMinusOne_iff, isDelPezzoMinusOne_iff, delPezzoForm_doubleSixMarkingEquiv ha v v,
    hiso]

/-- Double-six $E_6$ root $r_a := 2 H_a - \sum_{i} a_i$ associated to a six-tuple $a$. -/
def doubleSixRoot (a : Fin 6 → ℤ × (Fin 6 → ℤ)) : ℤ × (Fin 6 → ℤ) :=
  (2 : ℤ) • doubleSixHyperplane a - ∑ i : Fin 6, a i

theorem doubleSixRoot_def (a : Fin 6 → ℤ × (Fin 6 → ℤ)) :
    doubleSixRoot a = (2 : ℤ) • doubleSixHyperplane a - ∑ i : Fin 6, a i := rfl

/-- Pairing $B_6(a_i, r_a) = 1$ for every skew six-tuple $a$. -/
theorem delPezzoForm_apply_doubleSixRoot (ha : IsDelPezzoSkewSixTuple a) (i : Fin 6) :
    delPezzoForm 6 (a i) (doubleSixRoot a) = 1 := by
  simp only [doubleSixRoot_def, map_sub, map_smul, map_sum,
    delPezzoForm_comm 6 (a i) (doubleSixHyperplane a),
    delPezzoForm_doubleSixHyperplane_apply ha, smul_zero, zero_sub]
  rw [Finset.sum_congr rfl fun j _ ↦ delPezzoForm_of_isDelPezzoSkewSixTuple ha i j]; simp

/-- Pairing $B_6(H_a, r_a) = 2$ for every skew six-tuple $a$. -/
theorem delPezzoForm_doubleSixHyperplane_doubleSixRoot (ha : IsDelPezzoSkewSixTuple a) :
    delPezzoForm 6 (doubleSixHyperplane a) (doubleSixRoot a) = 2 := by
  rw [doubleSixRoot_def, map_sub, map_smul, map_sum, smul_eq_mul,
    delPezzoForm_doubleSixHyperplane_self ha]
  simp [delPezzoForm_doubleSixHyperplane_apply ha]

/-- For any skew six-tuple $a$, `doubleSixRoot a` is a primitive $(-2)$-root in $\Phi(6)$. -/
theorem isDelPezzoRoot_doubleSixRoot (ha : IsDelPezzoSkewSixTuple a) :
    IsDelPezzoRoot 6 (doubleSixRoot a) := by
  refine ⟨?_, ?_⟩
  · conv_lhs => arg 1; arg 2; rw [doubleSixRoot_def]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum,
      LinearMap.sum_apply, delPezzoForm_doubleSixHyperplane_doubleSixRoot ha]
    simp [delPezzoForm_apply_doubleSixRoot ha]
  · simp only [doubleSixRoot_def, map_sub, map_smul, map_sum,
      delPezzoForm_canonical_doubleSixHyperplane ha, (ha.1 _).2, smul_eq_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num

/-- Complementary six-tuple $b_i := a_i + r_a = 2 H_a - \sum_{j \ne i} a_j$. -/
def schlafliComplement (a : Fin 6 → ℤ × (Fin 6 → ℤ)) (i : Fin 6) : ℤ × (Fin 6 → ℤ) :=
  a i + doubleSixRoot a

theorem schlafliComplement_def (a : Fin 6 → ℤ × (Fin 6 → ℤ)) (i : Fin 6) :
    schlafliComplement a i = a i + doubleSixRoot a := rfl

/-- On a skew six-tuple $a$, `schlafliComplement a i` equals the Weyl reflection $s_{r_a}(a_i)$. -/
theorem schlafliComplement_eq_reflection (ha : IsDelPezzoSkewSixTuple a) (i : Fin 6) :
    schlafliComplement a i = delPezzoRootReflection 6 (doubleSixRoot a) (a i) := by
  rw [schlafliComplement_def, delPezzoRootReflection_apply,
    delPezzoForm_apply_doubleSixRoot ha i, one_smul]

/-- Explicit conic-transform formula $b_i = 2 H_a - \sum_{j \ne i} a_j$. -/
theorem schlafliComplement_eq_sub_sum_erase (a : Fin 6 → ℤ × (Fin 6 → ℤ)) (i : Fin 6) :
    schlafliComplement a i =
      (2 : ℤ) • doubleSixHyperplane a - ∑ j ∈ Finset.univ.erase i, a j := by
  rw [schlafliComplement_def, doubleSixRoot_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  abel

/-- Every skew six-tuple $a$ forms a Schläfli double-six with `schlafliComplement a`. -/
theorem isSchlafliDoubleSix_schlafliComplement (ha : IsDelPezzoSkewSixTuple a) :
    IsSchlafliDoubleSix a (schlafliComplement a) := by
  have hr := isDelPezzoRoot_doubleSixRoot ha
  refine ⟨ha, ?_, fun i j ↦ ?_⟩
  · rw [show schlafliComplement a = delPezzoRootReflection 6 (doubleSixRoot a) ∘ a from
      funext (schlafliComplement_eq_reflection ha)]
    exact isDelPezzoSkewSixTuple_comp_isometry ha _
      (delPezzoForm_delPezzoRootReflection hr) (delPezzoRootReflection_canonical hr)
  · rw [schlafliComplement_def, map_add, delPezzoForm_of_isDelPezzoSkewSixTuple ha i j,
      delPezzoForm_apply_doubleSixRoot ha i]
    split_ifs <;> norm_num

/-- Uniqueness of each complementary line: `schlafliComplement a i` is the unique $(-1)$-class
skew to $a_i$ and meeting every $a_j$ ($j \ne i$) with intersection number $1$. -/
theorem existsUnique_schlafliComplement (ha : IsDelPezzoSkewSixTuple a) (i : Fin 6) :
    ∃! v : ℤ × (Fin 6 → ℤ),
      IsDelPezzoMinusOne 6 v ∧ delPezzoForm 6 (a i) v = 0 ∧
        ∀ j : Fin 6, j ≠ i → delPezzoForm 6 (a j) v = 1 := by
  have hds := isSchlafliDoubleSix_schlafliComplement ha
  refine ⟨schlafliComplement a i,
    ⟨hds.2.1.1 i, by simpa using hds.2.2 i i, fun j hji ↦ by simpa [hji] using hds.2.2 j i⟩, ?_⟩
  rintro v ⟨hv, hvi, hvj⟩
  have hpair : ∀ k : Fin 6, delPezzoForm 6 (a k) v = if k = i then 0 else 1 := fun k ↦ by
    by_cases hki : k = i <;> [subst hki; simp [hki, hvj k hki]]; simp [hvi]
  have hK := hv.2
  rw [delPezzoCanonical_eq_doubleSixHyperplane ha, map_add, map_smul, map_sum,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at hK
  have hsum_pair : ∑ k : Fin 6, delPezzoForm 6 (a k) v = 5 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hpair k, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
      ((Finset.mem_erase.mp hk).1 h).elim, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; norm_num
  have hd : delPezzoForm 6 (doubleSixHyperplane a) v = 2 := by omega
  have hsum_vec : ∑ k : Fin 6, delPezzoForm 6 (a k) v • a k = ∑ k ∈ Finset.univ.erase i, a k := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hpair k],
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  rw [eq_doubleSixHyperplane_expansion ha v, hd, hsum_vec, schlafliComplement_eq_sub_sum_erase]

/-- In any Schläfli double-six `(a, b)`, the second six-tuple `b` is uniquely forced to equal
`schlafliComplement a`. -/
theorem eq_schlafliComplement_of_isSchlafliDoubleSix (hab : IsSchlafliDoubleSix a b) :
    b = schlafliComplement a := funext fun i ↦ by
  have hds := isSchlafliDoubleSix_schlafliComplement hab.1
  exact (existsUnique_schlafliComplement hab.1 i).unique
    ⟨hab.2.1.1 i, by simpa using hab.2.2 i i, fun j hji ↦ by simpa [hji] using hab.2.2 j i⟩
    ⟨hds.2.1.1 i, by simpa using hds.2.2 i i, fun j hji ↦ by simpa [hji] using hds.2.2 j i⟩

/-- Action of the double-six Weyl reflection on the blowdown plane class:
$s_{r_a}(H_a) = 5 H_a - 2 \sum_j a_j$. -/
theorem delPezzoRootReflection_doubleSixHyperplane (ha : IsDelPezzoSkewSixTuple a) :
    delPezzoRootReflection 6 (doubleSixRoot a) (doubleSixHyperplane a) =
      (5 : ℤ) • doubleSixHyperplane a - (2 : ℤ) • ∑ j : Fin 6, a j := by
  rw [delPezzoRootReflection_apply, delPezzoForm_doubleSixHyperplane_doubleSixRoot ha,
    doubleSixRoot_def]; module

/-- The blowdown plane class of `schlafliComplement a` equals $s_{r_a}(H_a)$. -/
theorem doubleSixHyperplane_schlafliComplement (ha : IsDelPezzoSkewSixTuple a) :
    doubleSixHyperplane (schlafliComplement a) =
      delPezzoRootReflection 6 (doubleSixRoot a) (doubleSixHyperplane a) := by
  have hb := (isSchlafliDoubleSix_schlafliComplement ha).2.1
  have h3 : (3 : ℤ) • doubleSixHyperplane (schlafliComplement a) =
      (3 : ℤ) • delPezzoRootReflection 6 (doubleSixRoot a) (doubleSixHyperplane a) := by
    rw [three_smul_doubleSixHyperplane hb, delPezzoRootReflection_doubleSixHyperplane ha]
    have hsum : ∑ i : Fin 6, schlafliComplement a i =
        (∑ i : Fin 6, a i) + (6 : ℤ) • doubleSixRoot a := by
      simp [schlafliComplement_def, Finset.sum_add_distrib]
    have hK : delPezzoAnticanonical 6 = (3 : ℤ) • doubleSixHyperplane a - ∑ i : Fin 6, a i := by
      rw [three_smul_doubleSixHyperplane ha]; abel
    rw [hsum, hK, doubleSixRoot_def]; module
  have h0 : (3 : ℤ) • (doubleSixHyperplane (schlafliComplement a) -
      delPezzoRootReflection 6 (doubleSixRoot a) (doubleSixHyperplane a)) = 0 := by
    rw [smul_sub, h3, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by decide))

/-- Passing to the complementary six-tuple negates the double-six root: $r_b = -r_a$. -/
theorem doubleSixRoot_schlafliComplement (ha : IsDelPezzoSkewSixTuple a) :
    doubleSixRoot (schlafliComplement a) = -doubleSixRoot a := by
  rw [doubleSixRoot_def, doubleSixHyperplane_schlafliComplement ha,
    delPezzoRootReflection_doubleSixHyperplane ha]
  have hsum : ∑ i : Fin 6, schlafliComplement a i =
      (∑ i : Fin 6, a i) + (6 : ℤ) • doubleSixRoot a := by
    simp [schlafliComplement_def, Finset.sum_add_distrib]
  rw [hsum, doubleSixRoot_def]; module

/-- Double-six complementation is involutive on skew six-tuples. -/
theorem schlafliComplement_involutive (ha : IsDelPezzoSkewSixTuple a) :
    schlafliComplement (schlafliComplement a) = a := funext fun i ↦ by
  rw [schlafliComplement_def, doubleSixRoot_schlafliComplement ha, schlafliComplement_def]; abel

/-- The double-six Weyl reflection $s_{r_a}$ fixes every residual line $H_a - a_i - a_j$. -/
theorem delPezzoRootReflection_residual (ha : IsDelPezzoSkewSixTuple a) {i j : Fin 6} :
    delPezzoRootReflection 6 (doubleSixRoot a) (doubleSixHyperplane a - a i - a j) =
      doubleSixHyperplane a - a i - a j := by
  rw [delPezzoRootReflection_apply, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    delPezzoForm_doubleSixHyperplane_doubleSixRoot ha,
    delPezzoForm_apply_doubleSixRoot ha i, delPezzoForm_apply_doubleSixRoot ha j]; norm_num

private lemma doubleSixMarkingEquiv_neg_indicator (ha : IsDelPezzoSkewSixTuple a) (d : ℤ)
    (s : Finset (Fin 6)) :
    doubleSixMarkingEquiv ha (d, fun k ↦ if k ∈ s then -1 else 0) =
      d • doubleSixHyperplane a - ∑ k ∈ s, a k := by
  rw [doubleSixMarkingEquiv_apply, sub_eq_add_neg]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk ↦ by simp [hk]),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]

/-- Every Castelnuovo $(-1)$-class in $\mathcal{E}(6)$ decomposes relative to any skew six-tuple
$a$ into one of the $6$ classes $a_i$, the $6$ complementary classes $b_i$, or the $15$ residual
classes $H_a - a_i - a_j$ ($i < j$). -/
theorem mem_delPezzoMinusOneSet_six_iff_doubleSix (ha : IsDelPezzoSkewSixTuple a)
    {v : ℤ × (Fin 6 → ℤ)} :
    IsDelPezzoMinusOne 6 v ↔
      (∃ i : Fin 6, v = a i) ∨ (∃ i : Fin 6, v = schlafliComplement a i) ∨
        ∃ i j : Fin 6, i < j ∧ v = doubleSixHyperplane a - a i - a j := by
  constructor
  · intro hv
    let u := (doubleSixMarkingEquiv ha).symm v
    have huv : doubleSixMarkingEquiv ha u = v := (doubleSixMarkingEquiv ha).apply_symm_apply v
    have hu_mem : u ∈ delPezzoMinusOneFinset 6 := by
      rw [mem_delPezzoMinusOneFinset_iff (by decide),
        ← isDelPezzoMinusOne_doubleSixMarkingEquiv_iff ha u, huv]; exact hv
    rw [delPezzoMinusOneFinset_six_decomp.1, Finset.mem_union, Finset.mem_union] at hu_mem
    rcases hu_mem with (h0 | h1) | h2
    · left; rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
      exact ⟨i, by rw [← huv, ← hi, doubleSixMarkingEquiv_exceptional]⟩
    · right; right; rcases Finset.mem_image.mp h1 with ⟨s, hs, hs_eq⟩
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨i, j, hij, rfl⟩
      have heq : v = doubleSixHyperplane a - a i - a j := by
        rw [← huv, ← hs_eq]; simp only [zero_add]
        rw [doubleSixMarkingEquiv_neg_indicator ha 1 {i, j}, one_smul, Finset.sum_pair hij]; abel
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i, j, hlt, heq⟩
      · exact ⟨j, i, hgt, by rw [heq]; abel⟩
    · right; left; rcases Finset.mem_image.mp h2 with ⟨s, hs, hs_eq⟩
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin,
          (Finset.mem_powersetCard.mp hs).2] : (Finset.univ \ s).card = 1)
      have hs_eq' : s = Finset.univ.erase i := by
        ext k; have hk : k ∈ Finset.univ \ s ↔ k = i := by rw [hi_eq, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      refine ⟨i, ?_⟩; rw [← huv, ← hs_eq, hs_eq', schlafliComplement_eq_sub_sum_erase]
      simp only [zero_add]; exact doubleSixMarkingEquiv_neg_indicator ha 2 (Finset.univ.erase i)
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact ha.1 i
    · exact (isSchlafliDoubleSix_schlafliComplement ha).2.1.1 i
    · have hres := isDelPezzoMinusOne_standardResidualLine hij.ne
      rw [← isDelPezzoMinusOne_doubleSixMarkingEquiv_iff ha] at hres
      convert hres using 1
      have hst : standardResidualLine i j =
          (1, fun k ↦ if k ∈ ({i, j} : Finset (Fin 6)) then -1 else 0) := by
        ext <;> [rfl; simp]
      rw [hst, doubleSixMarkingEquiv_neg_indicator ha 1 {i, j}, one_smul, Finset.sum_pair hij.ne]
      abel

end CanonicalPlaneAndInvolution

section DoubleSixCount

/-- An unordered *half double-six* is a $6$-element subset of pairwise skew $(-1)$-classes in
$\mathcal{E}(6)$. -/
def IsDelPezzoHalfDoubleSix (A : Finset (ℤ × (Fin 6 → ℤ))) : Prop :=
  A.card = 6 ∧ (∀ v ∈ A, IsDelPezzoMinusOne 6 v) ∧
    ∀ u ∈ A, ∀ v ∈ A, u ≠ v → delPezzoForm 6 u v = 0

theorem isDelPezzoHalfDoubleSix_def (A : Finset (ℤ × (Fin 6 → ℤ))) :
    IsDelPezzoHalfDoubleSix A =
      (A.card = 6 ∧ (∀ v ∈ A, IsDelPezzoMinusOne 6 v) ∧
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → delPezzoForm 6 u v = 0) := rfl

@[grind =] theorem isDelPezzoHalfDoubleSix_iff {A : Finset (ℤ × (Fin 6 → ℤ))} :
    IsDelPezzoHalfDoubleSix A ↔
      A.card = 6 ∧ (∀ v ∈ A, IsDelPezzoMinusOne 6 v) ∧
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → delPezzoForm 6 u v = 0 := Iff.rfl

/-- $E_6$ double-six root associated to an unordered half double-six `A`. -/
def halfDoubleSixRoot (A : Finset (ℤ × (Fin 6 → ℤ))) : ℤ × (Fin 6 → ℤ) :=
  let w := delPezzoAnticanonical 6 + ∑ v ∈ A, v
  (2 : ℤ) • (w.1 / 3, fun k ↦ w.2 k / 3) - ∑ v ∈ A, v

theorem halfDoubleSixRoot_def (A : Finset (ℤ × (Fin 6 → ℤ))) :
    halfDoubleSixRoot A =
      (2 : ℤ) • ((delPezzoAnticanonical 6 + ∑ v ∈ A, v).1 / 3,
        fun k ↦ (delPezzoAnticanonical 6 + ∑ v ∈ A, v).2 k / 3) - ∑ v ∈ A, v := rfl

/-- The half double-six cut out by a root $\alpha \in \Phi(6)$:
$\{v \in \mathcal{E}(6) : B_6(v, \alpha) = 1\}$. -/
def rootHalfDoubleSix (α : ℤ × (Fin 6 → ℤ)) : Finset (ℤ × (Fin 6 → ℤ)) :=
  (delPezzoMinusOneFinset 6).filter fun v ↦ delPezzoForm 6 v α = 1

theorem rootHalfDoubleSix_def (α : ℤ × (Fin 6 → ℤ)) :
    rootHalfDoubleSix α =
      (delPezzoMinusOneFinset 6).filter fun v ↦ delPezzoForm 6 v α = 1 := rfl

@[simp, grind =] theorem mem_rootHalfDoubleSix_iff {α v : ℤ × (Fin 6 → ℤ)} :
    v ∈ rootHalfDoubleSix α ↔ IsDelPezzoMinusOne 6 v ∧ delPezzoForm 6 v α = 1 := by
  rw [rootHalfDoubleSix_def, Finset.mem_filter, mem_delPezzoMinusOneFinset_iff (by decide)]

/-- `halfDoubleSixRoot` on `Finset.univ.image a` agrees with `doubleSixRoot a`. -/
theorem halfDoubleSixRoot_image {a : Fin 6 → ℤ × (Fin 6 → ℤ)} (ha : IsDelPezzoSkewSixTuple a) :
    halfDoubleSixRoot (Finset.univ.image a) = doubleSixRoot a := by
  have hsum : ∑ v ∈ Finset.univ.image a, v = ∑ i : Fin 6, a i :=
    Finset.sum_image fun _ _ _ _ h ↦ injective_of_isDelPezzoSkewSixTuple ha h
  rw [halfDoubleSixRoot_def, doubleSixRoot_def, doubleSixHyperplane_def, hsum]

/-- The image of any skew six-tuple `a` is recovered from its root by `rootHalfDoubleSix`. -/
theorem rootHalfDoubleSix_doubleSixRoot {a : Fin 6 → ℤ × (Fin 6 → ℤ)}
    (ha : IsDelPezzoSkewSixTuple a) :
    rootHalfDoubleSix (doubleSixRoot a) = Finset.univ.image a := by
  ext v; rw [mem_rootHalfDoubleSix_iff, Finset.mem_image]
  refine ⟨fun ⟨hv, hpair⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦
    hi ▸ ⟨ha.1 i, delPezzoForm_apply_doubleSixRoot ha i⟩⟩
  rcases (mem_delPezzoMinusOneSet_six_iff_doubleSix ha).mp hv with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩
  · exact ⟨i, Finset.mem_univ i, rfl⟩
  · exfalso; rw [schlafliComplement_def, map_add, LinearMap.add_apply,
      delPezzoForm_apply_doubleSixRoot ha i, (isDelPezzoRoot_doubleSixRoot ha).1] at hpair; omega
  · exfalso; rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      delPezzoForm_doubleSixHyperplane_doubleSixRoot ha,
      delPezzoForm_apply_doubleSixRoot ha i, delPezzoForm_apply_doubleSixRoot ha j] at hpair; omega

private lemma doubleSixRoot_comp_isometry {a : Fin 6 → ℤ × (Fin 6 → ℤ)}
    (ha : IsDelPezzoSkewSixTuple a) (f : (ℤ × (Fin 6 → ℤ)) →ₗ[ℤ] (ℤ × (Fin 6 → ℤ)))
    (hiso : ∀ u v, delPezzoForm 6 (f u) (f v) = delPezzoForm 6 u v)
    (hK : f (delPezzoCanonical 6) = delPezzoCanonical 6) :
    doubleSixRoot (f ∘ a) = f (doubleSixRoot a) := by
  have hfa := isDelPezzoSkewSixTuple_comp_isometry ha f hiso hK
  have h3 : (3 : ℤ) • doubleSixHyperplane (f ∘ a) = (3 : ℤ) • f (doubleSixHyperplane a) := by
    rw [three_smul_doubleSixHyperplane hfa, ← map_smul, three_smul_doubleSixHyperplane ha,
      map_add, delPezzoAnticanonical_eq_neg_canonical, map_neg, hK, map_sum]; rfl
  have h0 : (3 : ℤ) • (doubleSixHyperplane (f ∘ a) - f (doubleSixHyperplane a)) = 0 := by
    rw [smul_sub, h3, sub_self]
  have hH : doubleSixHyperplane (f ∘ a) = f (doubleSixHyperplane a) :=
    sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by decide))
  rw [doubleSixRoot_def, doubleSixRoot_def, hH, map_sub, map_smul, map_sum]; rfl

private lemma doubleSixRoot_standardSixTupleA :
    doubleSixRoot standardSixTupleA = (2, fun _ ↦ -1) := by decide

private lemma exists_skewSixTuple_of_cremonaRoot_three {s : Finset (Fin 6)} (hs : s.card = 3) :
    ∃ a : Fin 6 → ℤ × (Fin 6 → ℤ),
      IsDelPezzoSkewSixTuple a ∧ doubleSixRoot a = (1, fun i ↦ if i ∈ s then -1 else 0) := by
  have hsc : (Finset.univ \ s).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin, hs]
  rcases Finset.card_eq_three.mp hsc with ⟨p, q, r, hpq, hpr, hqr, hcomp⟩
  refine ⟨cremonaReflection 6 p q r ∘ standardSixTupleA,
    isDelPezzoSkewSixTuple_comp_isometry isDelPezzoSkewSixTuple_standardSixTupleA _
      (delPezzoForm_cremonaReflection hpq hpr hqr) (cremonaReflection_canonical hpq hpr hqr), ?_⟩
  rw [doubleSixRoot_comp_isometry isDelPezzoSkewSixTuple_standardSixTupleA _
    (delPezzoForm_cremonaReflection hpq hpr hqr) (cremonaReflection_canonical hpq hpr hqr),
    doubleSixRoot_standardSixTupleA]
  have hpair : delPezzoForm 6 ((2 : ℤ), fun _ ↦ (-1 : ℤ)) (cremonaRoot 6 p q r) = -1 := by
    rw [delPezzoForm_apply, cremonaRoot_fst, cremonaRoot_snd]
    simp [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [cremonaReflection_apply, hpair]; ext
  · simp [cremonaRoot_fst]
  · rename_i i
    have hi_iff : i ∈ s ↔ i ≠ p ∧ i ≠ q ∧ i ≠ r := by
      have : i ∈ Finset.univ \ s ↔ i = p ∨ i = q ∨ i = r := by rw [hcomp]; simp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this; tauto
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, cremonaRoot_snd,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul, hi_iff]
    by_cases h1 : i = p <;> by_cases h2 : i = q <;> by_cases h3 : i = r <;> simp_all

/-- Every primitive $(-2)$-root $\alpha \in \Phi(6)$ arises as `doubleSixRoot a` for some skew
six-tuple $a$. -/
theorem exists_skewSixTuple_doubleSixRoot_eq {α : ℤ × (Fin 6 → ℤ)}
    (hα : IsDelPezzoRoot 6 α) :
    ∃ a : Fin 6 → ℤ × (Fin 6 → ℤ), IsDelPezzoSkewSixTuple a ∧ doubleSixRoot a = α := by
  have hmem : α ∈ delPezzoRootFinset 6 := (mem_delPezzoRootFinset_iff (by decide)).mpr hα
  have hpt1 : delPezzoPointedSlice 6 8 (-3) 1 = ∅ := by decide
  have hpt2 : delPezzoPointedSlice 6 8 3 (-1) = ∅ := by decide
  rw [delPezzoRootFinset_def, hpt1, hpt2] at hmem
  simp only [Finset.empty_union, Finset.union_empty, Finset.mem_union] at hmem
  rcases hmem with (((hm2 | hm1) | h0) | hp1) | hp2
  · rcases Finset.mem_image.mp hm2 with ⟨s, hs, rfl⟩
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by
      simpa using (Finset.mem_powersetCard.mp hs).2)
    refine ⟨schlafliComplement standardSixTupleA,
      (isSchlafliDoubleSix_schlafliComplement isDelPezzoSkewSixTuple_standardSixTupleA).2.1, ?_⟩
    rw [doubleSixRoot_schlafliComplement isDelPezzoSkewSixTuple_standardSixTupleA,
      doubleSixRoot_standardSixTupleA, hs_univ]; ext <;> simp
  · rcases Finset.mem_image.mp hm1 with ⟨s, hs, rfl⟩
    obtain ⟨a, ha, hroot⟩ :=
      exists_skewSixTuple_of_cremonaRoot_three (Finset.mem_powersetCard.mp hs).2
    refine ⟨schlafliComplement a, (isSchlafliDoubleSix_schlafliComplement ha).2.1, ?_⟩
    rw [doubleSixRoot_schlafliComplement ha, hroot]
    ext <;> [simp; (rename_i i; by_cases hi : i ∈ s <;> simp [hi])]
  · rcases Finset.mem_biUnion.mp h0 with ⟨i, _, hj_img⟩
    rcases Finset.mem_image.mp hj_img with ⟨j, hjmem, rfl⟩
    have hij : i ≠ j := (Finset.mem_erase.mp hjmem).1.symm
    have hcard_rest : ((Finset.univ.erase i).erase j).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp (by omega :
      1 < ((Finset.univ.erase i).erase j).card)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    let s : Finset (Fin 6) := {j, k, l}
    obtain ⟨a, ha, hroot⟩ := exists_skewSixTuple_of_cremonaRoot_three (s := s)
      (Finset.card_eq_three.mpr ⟨j, k, l, hkj.symm, hlj.symm, hkl, rfl⟩)
    refine ⟨cremonaReflection 6 i k l ∘ a,
      isDelPezzoSkewSixTuple_comp_isometry ha _
        (delPezzoForm_cremonaReflection hki.symm hli.symm hkl)
        (cremonaReflection_canonical hki.symm hli.symm hkl), ?_⟩
    rw [doubleSixRoot_comp_isometry ha _
      (delPezzoForm_cremonaReflection hki.symm hli.symm hkl)
      (cremonaReflection_canonical hki.symm hli.symm hkl), hroot]
    have hpair : delPezzoForm 6 (1, fun x ↦ if x ∈ s then (-1 : ℤ) else 0)
        (cremonaRoot 6 i k l) = -1 := by
      rw [delPezzoForm_apply, cremonaRoot_fst, cremonaRoot_snd]
      have hterm : ∀ x : Fin 6, (if x ∈ s then (-1 : ℤ) else 0) *
          (-Pi.single i 1 - Pi.single k 1 - Pi.single l 1 : Fin 6 → ℤ) x =
          (if x = k then 1 else 0) + if x = l then 1 else 0 := fun x ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, Pi.sub_apply, Pi.neg_apply]
        by_cases hxi : x = i <;> by_cases hxk : x = k <;> by_cases hxl : x = l <;> simp_all
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib]; simp
    rw [cremonaReflection_apply, hpair]; ext
    · simp [cremonaRoot_fst]
    · rename_i x
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, cremonaRoot_snd,
        Pi.sub_apply, Pi.neg_apply, smul_eq_mul, s, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hxk : x = k <;>
        by_cases hxl : x = l <;> simp_all
  · rcases Finset.mem_image.mp hp1 with ⟨s, hs, rfl⟩
    obtain ⟨a, ha, hroot⟩ :=
      exists_skewSixTuple_of_cremonaRoot_three (Finset.mem_powersetCard.mp hs).2
    exact ⟨a, ha, by simpa using hroot⟩
  · rcases Finset.mem_image.mp hp2 with ⟨s, hs, rfl⟩
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by
      simpa using (Finset.mem_powersetCard.mp hs).2)
    refine ⟨standardSixTupleA, isDelPezzoSkewSixTuple_standardSixTupleA, ?_⟩
    rw [doubleSixRoot_standardSixTupleA, hs_univ]; ext <;> simp

/-- For every $\alpha \in \Phi(6)$, `rootHalfDoubleSix α` is an unordered half double-six. -/
theorem isDelPezzoHalfDoubleSix_rootHalfDoubleSix {α : ℤ × (Fin 6 → ℤ)}
    (hα : IsDelPezzoRoot 6 α) : IsDelPezzoHalfDoubleSix (rootHalfDoubleSix α) := by
  obtain ⟨a, ha, rfl⟩ := exists_skewSixTuple_doubleSixRoot_eq hα
  rw [rootHalfDoubleSix_doubleSixRoot ha]
  refine ⟨by rw [Finset.card_image_of_injective _ (injective_of_isDelPezzoSkewSixTuple ha),
      Finset.card_fin],
    fun v hv ↦ by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact ha.1 i,
    fun u hu v hv huv ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      exact ha.2 i j fun hij ↦ huv (congrArg a hij)⟩

/-- `halfDoubleSixRoot` is a left inverse to `rootHalfDoubleSix` on $\Phi(6)$. -/
theorem halfDoubleSixRoot_rootHalfDoubleSix {α : ℤ × (Fin 6 → ℤ)} (hα : IsDelPezzoRoot 6 α) :
    halfDoubleSixRoot (rootHalfDoubleSix α) = α := by
  obtain ⟨a, ha, rfl⟩ := exists_skewSixTuple_doubleSixRoot_eq hα
  rw [rootHalfDoubleSix_doubleSixRoot ha, halfDoubleSixRoot_image ha]

/-- Every half double-six `A` is the range of some skew six-tuple `a`. -/
theorem exists_skewSixTuple_image_eq {A : Finset (ℤ × (Fin 6 → ℤ))}
    (hA : IsDelPezzoHalfDoubleSix A) :
    ∃ a : Fin 6 → ℤ × (Fin 6 → ℤ), IsDelPezzoSkewSixTuple a ∧ Finset.univ.image a = A := by
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simpa [Fintype.card_coe] using hA.1 :
    Fintype.card A = 6)
  refine ⟨fun i ↦ (e.symm i).val, ⟨fun i ↦ hA.2.1 _ (e.symm i).property, fun i j hij ↦
    hA.2.2 _ (e.symm i).property _ (e.symm j).property fun heq ↦
      hij (e.symm.injective (Subtype.ext heq))⟩, ?_⟩
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).property, fun hv ↦ ⟨e ⟨v, hv⟩, by simp⟩⟩

/-- `rootHalfDoubleSix` is a left inverse to `halfDoubleSixRoot` on half double-sixes. -/
theorem rootHalfDoubleSix_halfDoubleSixRoot {A : Finset (ℤ × (Fin 6 → ℤ))}
    (hA : IsDelPezzoHalfDoubleSix A) : rootHalfDoubleSix (halfDoubleSixRoot A) = A := by
  obtain ⟨a, ha, rfl⟩ := exists_skewSixTuple_image_eq hA
  rw [halfDoubleSixRoot_image ha, rootHalfDoubleSix_doubleSixRoot ha]

/-- The finite set of unordered opposite-root pairs $\{\alpha, -\alpha\}$ in $\Phi(6)$. -/
def delPezzoRootPairFinset : Finset (Finset (ℤ × (Fin 6 → ℤ))) :=
  (delPezzoRootFinset 6).image fun α ↦ ({α, -α} : Finset (ℤ × (Fin 6 → ℤ)))

theorem delPezzoRootPairFinset_def :
    delPezzoRootPairFinset =
      (delPezzoRootFinset 6).image fun α ↦ ({α, -α} : Finset (ℤ × (Fin 6 → ℤ))) := rfl

/-- The finite set of unordered Schläfli double-sixes $\{A, B\}$ on the $27$ lines. -/
def delPezzoDoubleSixFinset : Finset (Finset (Finset (ℤ × (Fin 6 → ℤ)))) :=
  (delPezzoRootFinset 6).image fun α ↦
    ({rootHalfDoubleSix α, rootHalfDoubleSix (-α)} : Finset (Finset (ℤ × (Fin 6 → ℤ))))

theorem delPezzoDoubleSixFinset_def :
    delPezzoDoubleSixFinset =
      (delPezzoRootFinset 6).image fun α ↦
        ({rootHalfDoubleSix α, rootHalfDoubleSix (-α)} :
          Finset (Finset (ℤ × (Fin 6 → ℤ)))) := rfl

/-- Membership in `delPezzoDoubleSixFinset` characterizes unordered Schläfli double-sixes. -/
theorem mem_delPezzoDoubleSixFinset_iff {D : Finset (Finset (ℤ × (Fin 6 → ℤ)))} :
    D ∈ delPezzoDoubleSixFinset ↔
      ∃ a b : Fin 6 → ℤ × (Fin 6 → ℤ),
        IsSchlafliDoubleSix a b ∧ D = {Finset.univ.image a, Finset.univ.image b} := by
  rw [delPezzoDoubleSixFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨a, ha, rfl⟩ := exists_skewSixTuple_doubleSixRoot_eq
      ((mem_delPezzoRootFinset_iff (by decide)).mp hα)
    refine ⟨a, schlafliComplement a, isSchlafliDoubleSix_schlafliComplement ha, ?_⟩
    rw [rootHalfDoubleSix_doubleSixRoot ha, ← doubleSixRoot_schlafliComplement ha,
      rootHalfDoubleSix_doubleSixRoot (isSchlafliDoubleSix_schlafliComplement ha).2.1]
  · rintro ⟨a, b, hab, rfl⟩
    obtain rfl := eq_schlafliComplement_of_isSchlafliDoubleSix hab
    refine ⟨doubleSixRoot a,
      (mem_delPezzoRootFinset_iff (by decide)).mpr (isDelPezzoRoot_doubleSixRoot hab.1), ?_⟩
    rw [rootHalfDoubleSix_doubleSixRoot hab.1, ← doubleSixRoot_schlafliComplement hab.1,
      rootHalfDoubleSix_doubleSixRoot hab.2.1]

/-- There are exactly $36 = 72 / 2$ opposite-root pairs in $\Phi(6)$. -/
theorem card_delPezzoRootPairFinset : delPezzoRootPairFinset.card = 36 := by
  have hfib : ∀ P ∈ delPezzoRootPairFinset,
      ((delPezzoRootFinset 6).filter fun α ↦ ({α, -α} : Finset _) = P).card = 2 := by
    intro P hP; rcases Finset.mem_image.mp hP with ⟨α, hα, rfl⟩
    have hαr := (mem_delPezzoRootFinset_iff (by decide)).mp hα
    have hne : α ≠ -α := fun heq ↦ by
      have := congrArg (fun v ↦ delPezzoForm 6 α v) heq
      simp only [map_neg, hαr.1] at this; omega
    have hneg : -α ∈ delPezzoRootFinset 6 :=
      (mem_delPezzoRootFinset_iff (by decide)).mpr (isDelPezzoRoot_neg_iff.mpr hαr)
    have hfilt : ((delPezzoRootFinset 6).filter fun β ↦ ({β, -β} : Finset _) = {α, -α}) =
        {α, -α} := by
      ext β; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, heq⟩ ↦ by
        have : β ∈ ({α, -α} : Finset _) := heq ▸ Finset.mem_insert_self β _; simpa using this, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨hα, rfl⟩
      · exact ⟨hneg, by ext x; simp [or_comm]⟩
    rw [hfilt, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun α ↦ ({α, -α} : Finset _))
    (s := delPezzoRootFinset 6) (t := delPezzoRootPairFinset)
    (fun α hα ↦ Finset.mem_image.mpr ⟨α, hα, rfl⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  have h72 : (delPezzoRootFinset 6).card = 72 := by
    rw [← Set.ncard_coe_finset, coe_delPezzoRootFinset (by decide)]
    exact ncard_delPezzoRootSet_table.2.2.2.2.2.2.1
  omega

private lemma image_pair_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (x y : α) : ({x, y} : Finset α).image f = {f x, f y} := by ext z; simp

private lemma halfDoubleSix_image_root_pair {α : ℤ × (Fin 6 → ℤ)}
    (hα : α ∈ delPezzoRootFinset 6) :
    ({rootHalfDoubleSix α, rootHalfDoubleSix (-α)} : Finset _).image halfDoubleSixRoot =
      {α, -α} := by
  have hαr := (mem_delPezzoRootFinset_iff (by decide)).mp hα
  rw [image_pair_eq, halfDoubleSixRoot_rootHalfDoubleSix hαr,
    halfDoubleSixRoot_rootHalfDoubleSix (isDelPezzoRoot_neg_iff.mpr hαr)]

/-- Explicit bijection between the $36$ unordered Schläfli double-sixes and the $36$ opposite-root
pairs in $\Phi(6)$. -/
def delPezzoDoubleSixEquivRootPair :
    {D // D ∈ delPezzoDoubleSixFinset} ≃ {P // P ∈ delPezzoRootPairFinset} where
  toFun D := ⟨D.val.image halfDoubleSixRoot, by
    rcases Finset.mem_image.mp D.property with ⟨α, hα, hD⟩
    rw [← hD, halfDoubleSix_image_root_pair hα]; exact Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
  invFun P := ⟨P.val.image rootHalfDoubleSix, by
    rcases Finset.mem_image.mp P.property with ⟨α, hα, hP⟩
    rw [← hP, image_pair_eq]; exact Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
  left_inv D := by
    ext A; rcases Finset.mem_image.mp D.property with ⟨α, hα, hD⟩
    change A ∈ (Finset.image halfDoubleSixRoot D.val).image rootHalfDoubleSix ↔ A ∈ D.val
    rw [← hD, halfDoubleSix_image_root_pair hα, image_pair_eq]
  right_inv P := by
    ext β; rcases Finset.mem_image.mp P.property with ⟨α, hα, hP⟩
    change β ∈ (Finset.image rootHalfDoubleSix P.val).image halfDoubleSixRoot ↔ β ∈ P.val
    rw [← hP, image_pair_eq, halfDoubleSix_image_root_pair hα]

@[simp, grind =] theorem delPezzoDoubleSixEquivRootPair_apply
    (D : {D // D ∈ delPezzoDoubleSixFinset}) :
    (delPezzoDoubleSixEquivRootPair D).val = D.val.image halfDoubleSixRoot := rfl

@[simp, grind =] theorem delPezzoDoubleSixEquivRootPair_symm_apply
    (P : {P // P ∈ delPezzoRootPairFinset}) :
    (delPezzoDoubleSixEquivRootPair.symm P).val = P.val.image rootHalfDoubleSix := rfl

/-- There are exactly $36$ unordered Schläfli double-sixes on the $27$ lines of a smooth cubic
surface. -/
theorem card_delPezzoDoubleSixFinset : delPezzoDoubleSixFinset.card = 36 := by
  have hcard := Fintype.card_congr delPezzoDoubleSixEquivRootPair
  simpa [Fintype.card_coe, card_delPezzoRootPairFinset] using hcard

end DoubleSixCount

section CremonaGaleDuality

/-- Standard quadratic Cremona map $(X, Y, Z) \mapsto (Y Z, X Z, X Y)$ on $K^3$. -/
def cremonaQuadMap {K : Type*} [CommSemiring K] (p : Fin 3 → K) : Fin 3 → K :=
  ![p 1 * p 2, p 0 * p 2, p 0 * p 1]

theorem cremonaQuadMap_def {K : Type*} [CommSemiring K] (p : Fin 3 → K) :
    cremonaQuadMap p = ![p 1 * p 2, p 0 * p 2, p 0 * p 1] := rfl

@[simp, grind =] theorem cremonaQuadMap_zero {K : Type*} [CommSemiring K] (p : Fin 3 → K) :
    cremonaQuadMap p 0 = p 1 * p 2 := rfl

@[simp, grind =] theorem cremonaQuadMap_one {K : Type*} [CommSemiring K] (p : Fin 3 → K) :
    cremonaQuadMap p 1 = p 0 * p 2 := rfl

@[simp, grind =] theorem cremonaQuadMap_two {K : Type*} [CommSemiring K] (p : Fin 3 → K) :
    cremonaQuadMap p 2 = p 0 * p 1 := rfl

/-- Projective involutivity: $\mathrm{Cr}(\mathrm{Cr}(X, Y, Z)) = (X Y Z)\cdot(X, Y, Z)$. -/
theorem cremonaQuadMap_cremonaQuadMap {K : Type*} [CommSemiring K] (p : Fin 3 → K) :
    cremonaQuadMap (cremonaQuadMap p) = (p 0 * p 1 * p 2) • p := by
  ext r; fin_cases r <;> simp [cremonaQuadMap_def] <;> ring

/-- Pair-swapping involution `(0 1)(2 3)(4 5)` on `Fin 6`. -/
def cremonaSixPerm : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 3, 2, 5, 4]
  invFun := ![1, 0, 3, 2, 5, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] theorem cremonaSixPerm_zero : cremonaSixPerm 0 = 1 := rfl

@[simp, grind =] theorem cremonaSixPerm_one : cremonaSixPerm 1 = 0 := rfl

@[simp, grind =] theorem cremonaSixPerm_two : cremonaSixPerm 2 = 3 := rfl

@[simp, grind =] theorem cremonaSixPerm_three : cremonaSixPerm 3 = 2 := rfl

@[simp, grind =] theorem cremonaSixPerm_four : cremonaSixPerm 4 = 5 := rfl

@[simp, grind =] theorem cremonaSixPerm_five : cremonaSixPerm 5 = 4 := rfl

/-- `cremonaSixPerm` is involutive. -/
theorem cremonaSixPerm_involutive : Function.Involutive cremonaSixPerm := fun i ↦ by
  fin_cases i <;> rfl

variable {K : Type*} [Field K]

/-- Six dual line-coordinate vectors in $K^3$ corresponding to the six lines
$y/x = a, b$, $x/z = c, d$, $y/z = e, f$ passing in pairs through the coordinate vertices. -/
def cremonaSixPoints (a b c d e f : Kˣ) : Fin 6 → Fin 3 → K :=
  ![![-(a : K), 1, 0], ![-(b : K), 1, 0], ![1, 0, -(c : K)],
    ![1, 0, -(d : K)], ![0, 1, -(e : K)], ![0, 1, -(f : K)]]

theorem cremonaSixPoints_def (a b c d e f : Kˣ) :
    cremonaSixPoints a b c d e f =
      ![![-(a : K), 1, 0], ![-(b : K), 1, 0], ![1, 0, -(c : K)],
        ![1, 0, -(d : K)], ![0, 1, -(e : K)], ![0, 1, -(f : K)]] := rfl

@[simp, grind =] theorem cremonaSixPoints_zero (a b c d e f : Kˣ) :
    cremonaSixPoints a b c d e f 0 = ![-(a : K), 1, 0] := rfl

@[simp, grind =] theorem cremonaSixPoints_one (a b c d e f : Kˣ) :
    cremonaSixPoints a b c d e f 1 = ![-(b : K), 1, 0] := rfl

@[simp, grind =] theorem cremonaSixPoints_two (a b c d e f : Kˣ) :
    cremonaSixPoints a b c d e f 2 = ![1, 0, -(c : K)] := rfl

@[simp, grind =] theorem cremonaSixPoints_three (a b c d e f : Kˣ) :
    cremonaSixPoints a b c d e f 3 = ![1, 0, -(d : K)] := rfl

@[simp, grind =] theorem cremonaSixPoints_four (a b c d e f : Kˣ) :
    cremonaSixPoints a b c d e f 4 = ![0, 1, -(e : K)] := rfl

@[simp, grind =] theorem cremonaSixPoints_five (a b c d e f : Kˣ) :
    cremonaSixPoints a b c d e f 5 = ![0, 1, -(f : K)] := rfl

/-- Exact Cremona pullback identity on the torus: each line $L_i(a, b, c, d, e, f)$ pulls back
under `(X, Y, Z) ↦ (Y Z, X Z, X Y)` to a scalar multiple of $L_i(a^{-1}, \dots, f^{-1})$. -/
theorem cremonaSixPoints_dotProduct_cremonaQuadMap (a b c d e f : Kˣ) (i : Fin 6)
    (p : Fin 3 → K) :
    dotProduct (cremonaSixPoints a b c d e f i) (cremonaQuadMap p) =
      (![-(a : K) * p 2, -(b : K) * p 2, -(c : K) * p 1,
        -(d : K) * p 1, -(e : K) * p 0, -(f : K) * p 0] i) *
      dotProduct (cremonaSixPoints a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ i) p := by
  fin_cases i <;>
    simp [Fin.sum_univ_three, dotProduct, cremonaQuadMap_def, Units.val_inv_eq_inv_val] <;>
    field_simp <;> ring

/-- On the torus $p_0 p_1 p_2 \ne 0$, the quadratic Cremona map pulls back the zero locus of
$L_i(a, b, c, d, e, f)$ precisely onto the zero locus of $L_i(a^{-1}, \dots, f^{-1})$. -/
theorem cremonaSixPoints_dotProduct_cremonaQuadMap_eq_zero_iff (a b c d e f : Kˣ) (i : Fin 6)
    {p : Fin 3 → K} (hp : p 0 * p 1 * p 2 ≠ 0) :
    dotProduct (cremonaSixPoints a b c d e f i) (cremonaQuadMap p) = 0 ↔
      dotProduct (cremonaSixPoints a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ i) p = 0 := by
  have hp0 : p 0 ≠ 0 := fun h ↦ hp (by simp [h])
  have hp1 : p 1 ≠ 0 := fun h ↦ hp (by simp [h])
  have hp2 : p 2 ≠ 0 := fun h ↦ hp (by simp [h])
  rw [cremonaSixPoints_dotProduct_cremonaQuadMap, mul_eq_zero]
  have hsc : (![-(a : K) * p 2, -(b : K) * p 2, -(c : K) * p 1,
      -(d : K) * p 1, -(e : K) * p 0, -(f : K) * p 0] i) ≠ 0 := by
    fin_cases i <;> simp [hp0, hp1, hp2]
  exact ⟨fun h ↦ h.resolve_left hsc, Or.inr⟩

/-- Two six-point configurations $P, Q \colon \mathrm{Fin}\,6 \to K^3$ are *Gale dual* if both have
rank $3$ and there exist nonzero weights $w \in (K^\times)^6$ with
$\sum_{i=0}^5 w_i P_{i, r} Q_{i, s} = 0$ for all $r, s \in \mathrm{Fin}\,3$. -/
def AreGaleDual (P Q : Fin 6 → Fin 3 → K) : Prop :=
  Matrix.rank (Matrix.of P) = 3 ∧ Matrix.rank (Matrix.of Q) = 3 ∧
    ∃ w : Fin 6 → Kˣ, ∀ r s : Fin 3, ∑ i : Fin 6, (w i : K) * P i r * Q i s = 0

theorem areGaleDual_def (P Q : Fin 6 → Fin 3 → K) :
    AreGaleDual P Q =
      (Matrix.rank (Matrix.of P) = 3 ∧ Matrix.rank (Matrix.of Q) = 3 ∧
        ∃ w : Fin 6 → Kˣ, ∀ r s : Fin 3, ∑ i : Fin 6, (w i : K) * P i r * Q i s = 0) := rfl

@[grind =] theorem areGaleDual_iff {P Q : Fin 6 → Fin 3 → K} :
    AreGaleDual P Q ↔
      Matrix.rank (Matrix.of P) = 3 ∧ Matrix.rank (Matrix.of Q) = 3 ∧
        ∃ w : Fin 6 → Kˣ, ∀ r s : Fin 3, ∑ i : Fin 6, (w i : K) * P i r * Q i s = 0 := Iff.rfl

/-- Symmetry of Gale duality: `AreGaleDual P Q ↔ AreGaleDual Q P`. -/
theorem areGaleDual_comm {P Q : Fin 6 → Fin 3 → K} : AreGaleDual P Q ↔ AreGaleDual Q P := by
  constructor <;> rintro ⟨hP, hQ, w, hw⟩ <;> refine ⟨hQ, hP, w, fun r s ↦ ?_⟩ <;>
    simpa [mul_right_comm] using hw s r

private lemma rank_mulVec_gl (g : Matrix.GeneralLinearGroup (Fin 3) K) (P : Fin 6 → Fin 3 → K) :
    Matrix.rank (Matrix.of fun i ↦ g.val.mulVec (P i)) = Matrix.rank (Matrix.of P) := by
  have hmat : (Matrix.of fun i ↦ g.val.mulVec (P i)) = Matrix.of P * g.val.transpose := by
    ext i r; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  rw [hmat]; apply le_antisymm (Matrix.rank_mul_le_left _ _)
  have hinv : Matrix.of P = Matrix.of P * g.val.transpose * (g⁻¹).val.transpose := by
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.transpose_one, Matrix.mul_one]
  conv_lhs => rw [hinv]
  exact Matrix.rank_mul_le_left _ _

/-- Left $\mathrm{GL}_3(K)$-invariance of Gale duality. -/
theorem areGaleDual_mulVec_left (g : Matrix.GeneralLinearGroup (Fin 3) K)
    (P Q : Fin 6 → Fin 3 → K) :
    AreGaleDual (fun i ↦ g.val.mulVec (P i)) Q ↔ AreGaleDual P Q := by
  have hfwd : ∀ (h : Matrix.GeneralLinearGroup (Fin 3) K) (A : Fin 6 → Fin 3 → K),
      AreGaleDual A Q → AreGaleDual (fun i ↦ h.val.mulVec (A i)) Q := by
    intro h A ⟨hA, hQ, w, hw⟩
    refine ⟨by rw [rank_mulVec_gl]; exact hA, hQ, w, fun r s ↦ ?_⟩
    calc ∑ i : Fin 6, (w i : K) * h.val.mulVec (A i) r * Q i s
        = ∑ i : Fin 6, ∑ t : Fin 3, h.val r t * ((w i : K) * A i t * Q i s) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = ∑ t : Fin 3, h.val r t * ∑ i : Fin 6, (w i : K) * A i t * Q i s := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := by simp [hw]
  refine ⟨fun h ↦ ?_, hfwd g P⟩
  convert hfwd g⁻¹ (fun i ↦ g.val.mulVec (P i)) h using 1; funext i
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- Right $\mathrm{GL}_3(K)$-invariance of Gale duality. -/
theorem areGaleDual_mulVec_right (g : Matrix.GeneralLinearGroup (Fin 3) K)
    (P Q : Fin 6 → Fin 3 → K) :
    AreGaleDual P (fun i ↦ g.val.mulVec (Q i)) ↔ AreGaleDual P Q := by
  rw [areGaleDual_comm, areGaleDual_mulVec_left, areGaleDual_comm]

private lemma rank_smul_rows (c : Fin 6 → Kˣ) (P : Fin 6 → Fin 3 → K) :
    Matrix.rank (Matrix.of fun i ↦ (c i : K) • P i) = Matrix.rank (Matrix.of P) := by
  have hmat : (Matrix.of fun i ↦ (c i : K) • P i) =
      Matrix.diagonal (fun i ↦ (c i : K)) * Matrix.of P := by ext i r; simp [Matrix.diagonal_mul]
  rw [hmat]; apply le_antisymm (Matrix.rank_mul_le_right _ _)
  have hinv : Matrix.of P = Matrix.diagonal (fun i ↦ ((c i)⁻¹ : K)) *
      (Matrix.diagonal (fun i ↦ (c i : K)) * Matrix.of P) := by
    ext i r; simp [Matrix.diagonal_mul]
  conv_lhs => rw [hinv]
  exact Matrix.rank_mul_le_right _ _

/-- Projective rescaling invariance of Gale duality on the left configuration. -/
theorem areGaleDual_smul_left (c : Fin 6 → Kˣ) (P Q : Fin 6 → Fin 3 → K) :
    AreGaleDual (fun i ↦ (c i : K) • P i) Q ↔ AreGaleDual P Q := by
  rw [areGaleDual_iff, areGaleDual_iff, rank_smul_rows]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨w, hw⟩ ↦ ⟨fun i ↦ w i * c i, fun r s ↦ by simpa [mul_assoc] using hw r s⟩,
      fun ⟨w, hw⟩ ↦ ⟨fun i ↦ w i * (c i)⁻¹, fun r s ↦ by simpa [mul_assoc] using hw r s⟩⟩

/-- Projective rescaling invariance of Gale duality on the right configuration. -/
theorem areGaleDual_smul_right (c : Fin 6 → Kˣ) (P Q : Fin 6 → Fin 3 → K) :
    AreGaleDual P (fun i ↦ (c i : K) • Q i) ↔ AreGaleDual P Q := by
  rw [areGaleDual_comm, areGaleDual_smul_left, areGaleDual_comm]

private lemma rank_comp_equiv (σ : Equiv.Perm (Fin 6)) (P : Fin 6 → Fin 3 → K) :
    Matrix.rank (Matrix.of (P ∘ σ)) = Matrix.rank (Matrix.of P) := by
  have hle : ∀ (τ : Equiv.Perm (Fin 6)) (A : Fin 6 → Fin 3 → K),
      Matrix.rank (Matrix.of (A ∘ τ)) ≤ Matrix.rank (Matrix.of A) := fun τ A ↦ by
    have hmul : Matrix.of (A ∘ τ) =
        Matrix.of (fun i j : Fin 6 ↦ if j = τ i then (1 : K) else 0) * Matrix.of A := by
      ext i r; simp [Matrix.mul_apply]
    rw [hmul]; exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (hle σ P) ?_
  have hback : P = (P ∘ σ) ∘ σ.symm := by funext i; simp
  conv_lhs => rw [hback]
  exact hle σ.symm (P ∘ σ)

/-- Simultaneous permutation invariance of Gale duality. -/
theorem areGaleDual_comp_equiv (σ : Equiv.Perm (Fin 6)) (P Q : Fin 6 → Fin 3 → K) :
    AreGaleDual (P ∘ σ) (Q ∘ σ) ↔ AreGaleDual P Q := by
  rw [areGaleDual_iff, areGaleDual_iff, rank_comp_equiv, rank_comp_equiv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩; refine ⟨w ∘ σ.symm, fun r s ↦ ?_⟩; rw [← Equiv.sum_comp σ]; simpa using hw r s
  · rintro ⟨w, hw⟩; refine ⟨w ∘ σ, fun r s ↦ ?_⟩
    simpa using (Equiv.sum_comp σ fun i ↦ (w i : K) * P i r * Q i s).trans (hw r s)

/-- Whenever $a \ne b$, the six-point configuration `cremonaSixPoints a b c d e f` has rank $3$. -/
theorem rank_cremonaSixPoints {a b c d e f : Kˣ} (hab : a ≠ b) :
    Matrix.rank (Matrix.of (cremonaSixPoints a b c d e f)) = 3 := by
  let S : Matrix (Fin 3) (Fin 6) K := Matrix.of fun r i ↦ if r.castAdd 3 = i then 1 else 0
  let M : Matrix (Fin 3) (Fin 3) K := S * Matrix.of (cremonaSixPoints a b c d e f)
  have hM : ∀ r s : Fin 3, M r s = cremonaSixPoints a b c d e f (r.castAdd 3) s := fun r s ↦ by
    simp [M, S, Matrix.mul_apply]
  have hdet : M.det ≠ 0 := by
    have : M.det = ((a : K) - (b : K)) * (c : K) := by
      rw [Matrix.det_fin_three]; simp only [hM]; simp; ring
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr (Units.ext_iff.not.mp hab)) c.ne_zero
  have hMrank : M.rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hdet
  exact le_antisymm (Matrix.rank_le_width _)
    (hMrank.symm.trans_le (Matrix.rank_mul_le_right S (Matrix.of (cremonaSixPoints a b c d e f))))

/-- Coble–Cremona Gale duality theorem: over any field $K$, whenever $a \ne b$, $c \ne d$, and
$e \ne f$, `cremonaSixPoints a b c d e f` is Gale dual to the pair-swapped reciprocal configuration
`fun i ↦ cremonaSixPoints a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ (cremonaSixPerm i)`. -/
theorem areGaleDual_cremonaSixPoints {a b c d e f : Kˣ} (hab : a ≠ b) (hcd : c ≠ d)
    (hef : e ≠ f) :
    AreGaleDual (cremonaSixPoints a b c d e f)
      (fun i ↦ cremonaSixPoints a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ (cremonaSixPerm i)) := by
  have hab' : (a : K) - (b : K) ≠ 0 := sub_ne_zero.mpr (Units.ext_iff.not.mp hab)
  have hcd' : (c : K) - (d : K) ≠ 0 := sub_ne_zero.mpr (Units.ext_iff.not.mp hcd)
  have hef' : (e : K) - (f : K) ≠ 0 := sub_ne_zero.mpr (Units.ext_iff.not.mp hef)
  have hrankQ : Matrix.rank
      (Matrix.of fun i ↦ cremonaSixPoints a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ (cremonaSixPerm i)) = 3 := by
    change Matrix.rank (Matrix.of (cremonaSixPoints a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ ∘ cremonaSixPerm)) = 3
    rw [rank_comp_equiv]; exact rank_cremonaSixPoints (fun h ↦ hab (inv_injective h))
  refine ⟨rank_cremonaSixPoints hab, hrankQ, ?_⟩
  let w0 : Kˣ := Units.mk0 (-(b : K) / ((a : K) - (b : K)))
    (div_ne_zero (neg_ne_zero.mpr b.ne_zero) hab')
  let w1 : Kˣ := Units.mk0 ((a : K) / ((a : K) - (b : K))) (div_ne_zero a.ne_zero hab')
  let w2 : Kˣ := Units.mk0 (-(d : K) / ((c : K) - (d : K)))
    (div_ne_zero (neg_ne_zero.mpr d.ne_zero) hcd')
  let w3 : Kˣ := Units.mk0 ((c : K) / ((c : K) - (d : K))) (div_ne_zero c.ne_zero hcd')
  let w4 : Kˣ := Units.mk0 ((f : K) / ((e : K) - (f : K))) (div_ne_zero f.ne_zero hef')
  let w5 : Kˣ := Units.mk0 (-(e : K) / ((e : K) - (f : K)))
    (div_ne_zero (neg_ne_zero.mpr e.ne_zero) hef')
  refine ⟨![w0, w1, w2, w3, w4, w5], fun r s ↦ ?_⟩
  fin_cases r <;> fin_cases s <;>
    simp [Fin.sum_univ_six, cremonaSixPoints_def, cremonaSixPerm, w0, w1, w2, w3, w4, w5,
      Units.val_inv_eq_inv_val] <;>
    field_simp <;> ring

end CremonaGaleDuality

section Witnesses

/-- Positive and negative witnesses for `IsDelPezzoSkewSixTuple`. -/
theorem exists_isDelPezzoSkewSixTuple_and_not :
    (∃ a : Fin 6 → ℤ × (Fin 6 → ℤ), IsDelPezzoSkewSixTuple a) ∧
      (∃ a : Fin 6 → ℤ × (Fin 6 → ℤ), ¬ IsDelPezzoSkewSixTuple a) :=
  ⟨⟨standardSixTupleA, isDelPezzoSkewSixTuple_standardSixTupleA⟩,
    ⟨fun _ ↦ delPezzoExceptional 6 0, fun h ↦ by
      have h01 := h.2 0 1 (by decide)
      rw [delPezzoForm_exceptional_exceptional] at h01; simp at h01⟩⟩

/-- Positive and negative witnesses for `IsSchlafliDoubleSix`. -/
theorem exists_isSchlafliDoubleSix_and_not :
    (∃ a b : Fin 6 → ℤ × (Fin 6 → ℤ), IsSchlafliDoubleSix a b) ∧
      (∃ a b : Fin 6 → ℤ × (Fin 6 → ℤ), ¬ IsSchlafliDoubleSix a b) :=
  ⟨⟨standardSixTupleA, standardSixTupleB, isSchlafliDoubleSix_standard⟩,
    ⟨standardSixTupleA, standardSixTupleA, fun h ↦ ne_of_isSchlafliDoubleSix h 0 0 rfl⟩⟩

/-- Positive and negative witnesses for `IsDelPezzoHalfDoubleSix`. -/
theorem exists_isDelPezzoHalfDoubleSix_and_not :
    (∃ A : Finset (ℤ × (Fin 6 → ℤ)), IsDelPezzoHalfDoubleSix A) ∧
      (∃ A : Finset (ℤ × (Fin 6 → ℤ)), ¬ IsDelPezzoHalfDoubleSix A) :=
  ⟨⟨rootHalfDoubleSix (doubleSixRoot standardSixTupleA),
      isDelPezzoHalfDoubleSix_rootHalfDoubleSix
        (isDelPezzoRoot_doubleSixRoot isDelPezzoSkewSixTuple_standardSixTupleA)⟩,
    ⟨∅, fun h ↦ by simpa using h.1⟩⟩

/-- Positive and negative witnesses for `AreGaleDual` over $\mathbb{Q}$, both on rank-$3$
configurations. -/
theorem exists_areGaleDual_and_not_rat :
    (∃ P Q : Fin 6 → Fin 3 → ℚ, AreGaleDual P Q) ∧
      (∃ P Q : Fin 6 → Fin 3 → ℚ,
        Matrix.rank (Matrix.of P) = 3 ∧ Matrix.rank (Matrix.of Q) = 3 ∧ ¬ AreGaleDual P Q) := by
  let u1 : ℚˣ := Units.mk0 1 (by norm_num)
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  have h12 : u1 ≠ u2 := fun h ↦ by
    have := congrArg (fun u : ℚˣ ↦ (u : ℚ)) h; norm_num [u1, u2] at this
  let P := cremonaSixPoints u1 u2 u1 u2 u1 u2
  have hrank : Matrix.rank (Matrix.of P) = 3 := rank_cremonaSixPoints h12
  refine ⟨⟨P, fun i ↦ cremonaSixPoints u1⁻¹ u2⁻¹ u1⁻¹ u2⁻¹ u1⁻¹ u2⁻¹ (cremonaSixPerm i),
    areGaleDual_cremonaSixPoints h12 h12 h12⟩, ⟨P, P, hrank, hrank, fun h ↦ ?_⟩⟩
  rcases h with ⟨_, _, w, hw⟩
  have h00 := hw 0 0; have h01 := hw 0 1; have h02 := hw 0 2
  have h11 := hw 1 1; have h12' := hw 1 2; have h22 := hw 2 2
  simp only [Fin.sum_univ_six, P, cremonaSixPoints_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, u1, u2, Units.val_mk0] at h00 h01 h02 h11 h12' h22
  exact (w 1).ne_zero (by linarith)

end Witnesses

end AlgebraicGeometry
