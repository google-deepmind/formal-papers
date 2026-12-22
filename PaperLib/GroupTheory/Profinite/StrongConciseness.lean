module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Profinite.FCGenerated

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Abelianization.Defs
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Strong Conciseness modulo the Second Verbal Subgroup

This module develops closed verbal and power subgroups in topological groups, variable exponent
sums and commutator words over arbitrary alphabets, and Pavel Shumyatsky's theorem that every
group-word is strongly concise in FC-generated profinite groups, together with its corollary that
for any profinite group `G` admitting strictly fewer than `𝔠` values of a word `w`, the second
closed verbal subgroup `w(w(G))` (and, in particular, `(G^n)^n` and `G^(n^2)` for power words)
is finite:

1. **Closed verbal and power subgroups** (`Group.closedVerbalSubgroup`,
   `Group.closedPowerSubgroup`): continuity of `FreeGroup.evalWord`
   (`FreeGroup.continuous_evalWord`), normality, closedness, monotonicity, universal quotient
   property (`Group.satisfiesIdentitySet_quotient_iff_closedVerbalSubgroup_le`), functoriality
   under continuous homomorphisms (`Group.map_closedVerbalSubgroup_le`,
   `Group.map_closedVerbalSubgroup_of_surjective`), identification `G^n = {x₀^n}(G)`, and
   `G^(n^2) ≤ (G^n)^n`.
2. **Variable exponent sums and commutator words** (`FreeGroup.varExponentHom`,
   `FreeGroup.varExponent`, `FreeGroup.IsCommutatorWord`): characterization via the derived subgroup
   `[F(α), F(α)]` (`FreeGroup.isCommutatorWord_iff_mem_commutator`), power-value containment for
   non-commutator words (`FreeGroup.zpow_varExponent_mem_range_evalWord`), vanishing on
   commutative groups (`FreeGroup.evalWord_eq_one_of_isCommutatorWord`), and central-translation
   invariance (`FreeGroup.evalWord_center_mul_eq`, `FreeGroup.evalWord_mul_center_eq`).
3. **Strong conciseness in FC-generated profinite groups**
   (`ProfiniteGrp.IsFCGenerated.finite_closedVerbalSubgroup_of_lt_continuum`): every word over an
   arbitrary alphabet with fewer than `𝔠` values in an FC-generated profinite group has finite
   closed verbal subgroup.
4. **Finiteness of the second closed verbal subgroup and power subgroups**
   (`ProfiniteGrp.finite_second_closedVerbalSubgroup_of_lt_continuum`,
   `ProfiniteGrp.finite_map_second_closedVerbalSubgroup_of_lt_continuum`,
   `ProfiniteGrp.finite_second_closedPowerSubgroup_of_lt_continuum`,
   `ProfiniteGrp.finite_closedPowerSubgroup_sq_of_lt_continuum`).
5. **Non-degenerate positive and sharpness witnesses**: infinite non-abelian positive witnesses
   for both commutator words (`(ℕ → Multiplicative (ZMod 3)) × S₅`) and non-commutator power
   words (`(ℕ → Multiplicative (ZMod 3)) × S₃`), and an infinite non-abelian sharpness witness
   (`ℕ → S₃` with `x₀^3`) showing `< 𝔠` cannot be dropped.

## Main declarations

* `FreeGroup.continuous_evalWord`
* `Group.closedVerbalSubgroup`, `Group.closedVerbalSubgroup_def`,
  `Group.closedPowerSubgroup`, `Group.closedPowerSubgroup_def`,
  `Group.closedPowerSubgroup_eq_closedVerbalSubgroup`,
  `Group.satisfiesIdentitySet_quotient_iff_closedVerbalSubgroup_le`,
  `Group.map_closedVerbalSubgroup_le`, `Group.map_closedVerbalSubgroup_of_surjective`,
  `Group.closedPowerSubgroup_sq_le_map_closedPowerSubgroup`
* `FreeGroup.varExponentHom`, `FreeGroup.varExponent`, `FreeGroup.IsCommutatorWord`,
  `FreeGroup.isCommutatorWord_iff_mem_commutator`,
  `FreeGroup.zpow_varExponent_mem_range_evalWord`,
  `FreeGroup.evalWord_eq_one_of_isCommutatorWord`,
  `FreeGroup.evalWord_center_mul_eq`, `FreeGroup.evalWord_mul_center_eq`
* `ProfiniteGrp.evalWord_mem_fcCenter_of_mk_range_lt_continuum`,
  `ProfiniteGrp.IsFCGenerated.finite_closedVerbalSubgroup_of_lt_continuum`,
  `ProfiniteGrp.finite_second_closedVerbalSubgroup_of_lt_continuum`,
  `ProfiniteGrp.finite_map_second_closedVerbalSubgroup_of_lt_continuum`,
  `ProfiniteGrp.finite_second_closedPowerSubgroup_of_lt_continuum`,
  `ProfiniteGrp.finite_closedPowerSubgroup_sq_of_lt_continuum`
* `ProfiniteGrp.strongConciseness_nat_fun_zmodThree_prod_perm_fin_five`,
  `ProfiniteGrp.strongConciseness_nat_fun_zmodThree_prod_perm_fin_three_power`,
  `ProfiniteGrp.infinite_closedVerbalSubgroup_nat_fun_perm_fin_three`

## References

* Pavel Shumyatsky, *On profinite groups admitting a word with only few values*,
  arXiv:2401.15707 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Topology
open scoped Pointwise commutatorElement

/-! ### 1. Closed Verbal and Power Subgroups -/

namespace FreeGroup

/-- Evaluation of a word `w : FreeGroup α` is continuous as a map `(α → G) → G` for any
topological group `G`. -/
@[continuity, fun_prop]
theorem continuous_evalWord {α G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (w : FreeGroup α) :
    Continuous (fun g : α → G ↦ evalWord w g) := by
  induction w using FreeGroup.induction_on with
  | one =>
    simpa only [evalWord_one] using continuous_const
  | of a =>
    simpa only [evalWord_of] using continuous_apply a
  | inv_of a _ =>
    simp only [evalWord_inv, evalWord_of]
    exact (continuous_apply a).inv
  | mul _ _ ha hb =>
    simp only [evalWord_mul]
    exact ha.mul hb

end FreeGroup

namespace Group

section ClosedVerbal

variable {α : Type*}

/-- The **closed verbal subgroup** of a topological group `G` associated to a word set
`W : Set (FreeGroup α)`, defined as the topological closure of `Group.verbalSubgroup G W`. -/
def closedVerbalSubgroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (W : Set (FreeGroup α)) : Subgroup G :=
  (verbalSubgroup G W).topologicalClosure

section ClosedVerbalAPI

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Definitional unfolding of `Group.closedVerbalSubgroup`. -/
theorem closedVerbalSubgroup_def (W : Set (FreeGroup α)) :
    closedVerbalSubgroup G W = (verbalSubgroup G W).topologicalClosure :=
  rfl

/-- Every closed verbal subgroup is closed. -/
instance instIsClosedClosedVerbalSubgroup (W : Set (FreeGroup α)) :
    IsClosed (closedVerbalSubgroup G W : Set G) := by
  rw [closedVerbalSubgroup_def]
  exact Subgroup.isClosed_topologicalClosure _

/-- Every closed verbal subgroup is normal. -/
instance instNormalClosedVerbalSubgroup (W : Set (FreeGroup α)) :
    (closedVerbalSubgroup G W).Normal := by
  rw [closedVerbalSubgroup_def]
  exact Subgroup.is_normal_topologicalClosure (verbalSubgroup G W)

/-- The abstract verbal subgroup `Group.verbalSubgroup G W` is contained in
`Group.closedVerbalSubgroup G W`. -/
theorem verbalSubgroup_le_closedVerbalSubgroup (W : Set (FreeGroup α)) :
    verbalSubgroup G W ≤ closedVerbalSubgroup G W := by
  rw [closedVerbalSubgroup_def]
  exact Subgroup.le_topologicalClosure _

/-- Every evaluation of a word `w ∈ W` on `G` belongs to `Group.closedVerbalSubgroup G W`. -/
theorem evalWord_mem_closedVerbalSubgroup {W : Set (FreeGroup α)} {w : FreeGroup α}
    (hw : w ∈ W) (g : α → G) : FreeGroup.evalWord w g ∈ closedVerbalSubgroup G W :=
  verbalSubgroup_le_closedVerbalSubgroup W (evalWord_mem_verbalSubgroup hw g)

/-- Monotonicity of `Group.closedVerbalSubgroup G` in the defining word set `W`. -/
theorem closedVerbalSubgroup_mono {W₁ W₂ : Set (FreeGroup α)} (hW : W₁ ⊆ W₂) :
    closedVerbalSubgroup G W₁ ≤ closedVerbalSubgroup G W₂ := by
  rw [closedVerbalSubgroup_def, closedVerbalSubgroup_def]
  exact Subgroup.topologicalClosure_mono (verbalSubgroup_mono hW)

/-- Any closed subgroup containing `Group.verbalSubgroup G W` contains
`Group.closedVerbalSubgroup G W`. -/
theorem closedVerbalSubgroup_minimal {W : Set (FreeGroup α)} {N : Subgroup G}
    (hW : verbalSubgroup G W ≤ N) (hN : IsClosed (N : Set G)) :
    closedVerbalSubgroup G W ≤ N := by
  rw [closedVerbalSubgroup_def]
  exact Subgroup.topologicalClosure_minimal _ hW hN

/-- A closed normal subgroup `N` has quotient `G ⧸ N` satisfying `W` if and only if
`Group.closedVerbalSubgroup G W ≤ N`. -/
theorem satisfiesIdentitySet_quotient_iff_closedVerbalSubgroup_le
    {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) (W : Set (FreeGroup α)) :
    SatisfiesIdentitySet (G ⧸ N) W ↔ closedVerbalSubgroup G W ≤ N := by
  rw [satisfiesIdentitySet_quotient_iff W]
  exact ⟨fun h ↦ closedVerbalSubgroup_minimal h hN,
    fun h ↦ (verbalSubgroup_le_closedVerbalSubgroup W).trans h⟩

/-- In a `T₁` topological group `G`, `Group.closedVerbalSubgroup G W` is trivial if and only if
`G` satisfies every identity in `W`. -/
theorem closedVerbalSubgroup_eq_bot_iff_satisfiesIdentitySet [T1Space G]
    (W : Set (FreeGroup α)) :
    closedVerbalSubgroup G W = ⊥ ↔ SatisfiesIdentitySet G W := by
  rw [← verbalSubgroup_eq_bot_iff_satisfiesIdentitySet W]
  constructor
  · intro h
    exact le_bot_iff.mp ((verbalSubgroup_le_closedVerbalSubgroup W).trans h.le)
  · intro h
    rw [closedVerbalSubgroup_def, h, isClosed_singleton.subgroup_topologicalClosure_eq]

/-- Every continuous homomorphism maps `closedVerbalSubgroup G W` into
`closedVerbalSubgroup H W`. -/
theorem map_closedVerbalSubgroup_le {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : G →* H) (hφ : Continuous φ) (W : Set (FreeGroup α)) :
    (closedVerbalSubgroup G W).map φ ≤ closedVerbalSubgroup H W := by
  rw [closedVerbalSubgroup_def, closedVerbalSubgroup_def]
  exact (φ.map_topologicalClosure_le hφ _).trans
    (Subgroup.topologicalClosure_mono (map_verbalSubgroup_le φ W))

/-- A continuous surjective homomorphism from a compact topological group to a Hausdorff
topological group maps `closedVerbalSubgroup G W` onto `closedVerbalSubgroup H W`. -/
theorem map_closedVerbalSubgroup_of_surjective {H : Type*} [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (φ : G →* H) (hφ : Continuous φ) (hsurj : Function.Surjective φ) (W : Set (FreeGroup α)) :
    (closedVerbalSubgroup G W).map φ = closedVerbalSubgroup H W := by
  have hcompact : IsCompact (closedVerbalSubgroup G W : Set G) :=
    (instIsClosedClosedVerbalSubgroup W).isCompact
  rw [closedVerbalSubgroup_def, closedVerbalSubgroup_def]
  rw [closedVerbalSubgroup_def] at hcompact
  rw [φ.map_topologicalClosure hφ _ hcompact, map_verbalSubgroup_of_surjective φ hsurj W]

/-- The closed verbal subgroup associated to `∅` is trivial in any `T₁` topological group. -/
@[simp]
theorem closedVerbalSubgroup_empty [T1Space G] :
    closedVerbalSubgroup G (∅ : Set (FreeGroup α)) = ⊥ := by
  rw [closedVerbalSubgroup_eq_bot_iff_satisfiesIdentitySet, satisfiesIdentitySet_iff]
  intro _ hw
  exact False.elim hw

end ClosedVerbalAPI

/-- The `n`-th **closed power subgroup** of a topological group `G`, defined as the topological
closure of `Subgroup.closure (Set.range (fun g : G ↦ g ^ n))`. -/
def closedPowerSubgroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : Subgroup G :=
  (Subgroup.closure (Set.range (fun g : G ↦ g ^ n))).topologicalClosure

/-- Definitional unfolding of `Group.closedPowerSubgroup`. -/
theorem closedPowerSubgroup_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) :
    closedPowerSubgroup G n =
      (Subgroup.closure (Set.range (fun g : G ↦ g ^ n))).topologicalClosure :=
  rfl

section ClosedPowerClosed

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every closed power subgroup is closed. -/
instance instIsClosedClosedPowerSubgroup (n : ℕ) :
    IsClosed (closedPowerSubgroup G n : Set G) := by
  rw [closedPowerSubgroup_def]
  exact Subgroup.isClosed_topologicalClosure _

end ClosedPowerClosed

/-- The `n`-th closed power subgroup coincides with the closed verbal subgroup of
`FreeGroup.exponentWord n`. -/
theorem closedPowerSubgroup_eq_closedVerbalSubgroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) :
    closedPowerSubgroup G n = closedVerbalSubgroup G {FreeGroup.exponentWord n} := by
  rw [closedPowerSubgroup_def, closedVerbalSubgroup_def]
  congr 1
  rw [verbalSubgroup_eq_closure]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨FreeGroup.exponentWord n, rfl, fun _ ↦ g, FreeGroup.evalWord_exponentWord n _⟩
  · rintro ⟨w, rfl, g, rfl⟩
    exact ⟨g 0, (FreeGroup.evalWord_exponentWord n g).symm⟩

section ClosedPowerAPI

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every closed power subgroup is normal. -/
instance instNormalClosedPowerSubgroup (n : ℕ) :
    (closedPowerSubgroup G n).Normal := by
  rw [closedPowerSubgroup_eq_closedVerbalSubgroup G n]
  infer_instance

/-- Every `n`-th power `g ^ n` belongs to `Group.closedPowerSubgroup G n`. -/
theorem pow_mem_closedPowerSubgroup (g : G) (n : ℕ) :
    g ^ n ∈ closedPowerSubgroup G n := by
  rw [closedPowerSubgroup_def]
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨g, rfl⟩)

/-- For `n = 1`, the first closed power subgroup of `G` is all of `G`. -/
@[simp]
theorem closedPowerSubgroup_one : closedPowerSubgroup G 1 = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  simpa using pow_mem_closedPowerSubgroup g 1

end ClosedPowerAPI

/-- The `n ^ 2`-th closed power subgroup of `G` is contained in `(G^n)^n` viewed inside `G` via
the closed inclusion `(closedPowerSubgroup G n).subtype`. -/
theorem closedPowerSubgroup_sq_le_map_closedPowerSubgroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) :
    closedPowerSubgroup G (n ^ 2) ≤
      (closedPowerSubgroup (closedPowerSubgroup G n) n).map (closedPowerSubgroup G n).subtype := by
  let K : Subgroup G := closedPowerSubgroup G n
  let L : Subgroup G := (closedPowerSubgroup K n).map K.subtype
  have hKclosed : IsClosed (K : Set G) := instIsClosedClosedPowerSubgroup n
  have hLclosed : IsClosed (L : Set G) := by
    change IsClosed (Subtype.val '' (closedPowerSubgroup K n : Set K))
    exact hKclosed.isClosedEmbedding_subtypeVal.isClosedMap _
      (instIsClosedClosedPowerSubgroup (G := K) n)
  rw [closedPowerSubgroup_def]
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_) hLclosed
  rintro _ ⟨g, rfl⟩
  let x : K := ⟨g ^ n, pow_mem_closedPowerSubgroup g n⟩
  refine ⟨x ^ n, pow_mem_closedPowerSubgroup x n, ?_⟩
  change (g ^ n) ^ n = g ^ (n ^ 2)
  rw [← pow_mul, sq]

end ClosedVerbal

end Group

/-! ### 2. Variable Exponent Sums and Commutator Words -/

namespace FreeGroup

section CommutatorWord

/-- The exponent-sum homomorphism `FreeGroup α →* Multiplicative ℤ` at a variable `a : α`,
mapping `FreeGroup.of a` to `Multiplicative.ofAdd 1` and all other generators to `1`. -/
noncomputable def varExponentHom {α : Type*} (a : α) : FreeGroup α →* Multiplicative ℤ :=
  @FreeGroup.lift α (Multiplicative ℤ) _ fun b ↦
    @ite (Multiplicative ℤ) (b = a) (Classical.propDecidable _) (Multiplicative.ofAdd (1 : ℤ)) 1

/-- Definitional unfolding of `FreeGroup.varExponentHom`. -/
theorem varExponentHom_def {α : Type*} (a : α) :
    varExponentHom a =
      @FreeGroup.lift α (Multiplicative ℤ) _ fun b ↦
        @ite (Multiplicative ℤ) (b = a) (Classical.propDecidable _)
          (Multiplicative.ofAdd (1 : ℤ)) 1 :=
  rfl

/-- Evaluation of `varExponentHom a` on `FreeGroup.of a`. -/
@[simp, grind =]
theorem varExponentHom_of_self {α : Type*} (a : α) :
    varExponentHom a (FreeGroup.of a) = Multiplicative.ofAdd (1 : ℤ) := by
  rw [varExponentHom_def, FreeGroup.lift_apply_of]
  simp

/-- Evaluation of `varExponentHom a` on `FreeGroup.of b` for `b ≠ a`. -/
@[simp, grind =]
theorem varExponentHom_of_ne {α : Type*} {a b : α} (h : b ≠ a) :
    varExponentHom a (FreeGroup.of b) = 1 := by
  rw [varExponentHom_def, FreeGroup.lift_apply_of]
  simp [h]

/-- The integer exponent sum of variable `a : α` inside a word `w : FreeGroup α`. -/
noncomputable def varExponent {α : Type*} (w : FreeGroup α) (a : α) : ℤ :=
  Multiplicative.toAdd (varExponentHom a w)

/-- Definitional unfolding of `FreeGroup.varExponent`. -/
theorem varExponent_def {α : Type*} (w : FreeGroup α) (a : α) :
    varExponent w a = Multiplicative.toAdd (varExponentHom a w) :=
  rfl

/-- Exponent sum of the trivial word `1` is `0`. -/
@[simp, grind =]
theorem varExponent_one {α : Type*} (a : α) : varExponent (1 : FreeGroup α) a = 0 := by
  rw [varExponent_def, _root_.map_one, toAdd_one]

/-- Exponent sum is additive under word multiplication. -/
@[simp, grind =]
theorem varExponent_mul {α : Type*} (u v : FreeGroup α) (a : α) :
    varExponent (u * v) a = varExponent u a + varExponent v a := by
  rw [varExponent_def, _root_.map_mul, toAdd_mul, varExponent_def, varExponent_def]

/-- Exponent sum negates under word inversion. -/
@[simp, grind =]
theorem varExponent_inv {α : Type*} (w : FreeGroup α) (a : α) :
    varExponent w⁻¹ a = -varExponent w a := by
  rw [varExponent_def, _root_.map_inv, toAdd_inv, varExponent_def]

/-- Exponent sum scales under natural-number powers. -/
@[simp, grind =]
theorem varExponent_pow {α : Type*} (w : FreeGroup α) (n : ℕ) (a : α) :
    varExponent (w ^ n) a = (n : ℤ) * varExponent w a := by
  rw [varExponent_def, _root_.map_pow, toAdd_pow, nsmul_eq_mul, varExponent_def]

/-- Exponent sum scales under integer powers. -/
@[simp, grind =]
theorem varExponent_zpow {α : Type*} (w : FreeGroup α) (n : ℤ) (a : α) :
    varExponent (w ^ n) a = n * varExponent w a := by
  rw [varExponent_def, _root_.map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id,
    varExponent_def]

/-- Exponent sum of `FreeGroup.of a` at `a` is `1`. -/
@[simp, grind =]
theorem varExponent_of_self {α : Type*} (a : α) :
    varExponent (FreeGroup.of a) a = 1 := by
  rw [varExponent_def, varExponentHom_of_self, toAdd_ofAdd]

/-- Exponent sum of `FreeGroup.of b` at `a` vanishes for `b ≠ a`. -/
@[simp, grind =]
theorem varExponent_of_ne {α : Type*} {a b : α} (h : b ≠ a) :
    varExponent (FreeGroup.of b) a = 0 := by
  rw [varExponent_def, varExponentHom_of_ne h, toAdd_one]

/-- Exponent sum of any commutator `⁅u, v⁆` vanishes at every variable. -/
@[simp, grind =]
theorem varExponent_commutatorElement {α : Type*} (u v : FreeGroup α) (a : α) :
    varExponent ⁅u, v⁆ a = 0 := by
  simp [commutatorElement_def]

/-- A word `w : FreeGroup α` is a **commutator word** if every variable `a : α` has exponent sum
zero in `w`. -/
def IsCommutatorWord {α : Type*} (w : FreeGroup α) : Prop :=
  ∀ a : α, varExponent w a = 0

/-- Definitional unfolding of `FreeGroup.IsCommutatorWord`. -/
theorem isCommutatorWord_def {α : Type*} (w : FreeGroup α) :
    IsCommutatorWord w ↔ ∀ a : α, varExponent w a = 0 :=
  Iff.rfl

/-- Equivalence characterization of `FreeGroup.IsCommutatorWord`. -/
@[simp, grind =]
theorem isCommutatorWord_iff {α : Type*} {w : FreeGroup α} :
    IsCommutatorWord w ↔ ∀ a : α, varExponent w a = 0 :=
  Iff.rfl

/-- The identity word is a commutator word. -/
@[grind .]
theorem isCommutatorWord_one {α : Type*} : IsCommutatorWord (1 : FreeGroup α) := fun _ ↦
  varExponent_one _

/-- Every group commutator `⁅u, v⁆` in `FreeGroup α` is a commutator word. -/
@[grind .]
theorem isCommutatorWord_commutatorElement {α : Type*} (u v : FreeGroup α) :
    IsCommutatorWord ⁅u, v⁆ := fun _ ↦
  varExponent_commutatorElement u v _

/-- The canonical two-variable commutator word `FreeGroup.commutatorWord` is a commutator word. -/
@[grind .]
theorem isCommutatorWord_commutatorWord : IsCommutatorWord commutatorWord := by
  rw [commutatorWord_def]
  exact isCommutatorWord_commutatorElement _ _

/-- For `n ≠ 0`, `FreeGroup.exponentWord n` is not a commutator word. -/
theorem not_isCommutatorWord_exponentWord {n : ℕ} (hn : n ≠ 0) :
    ¬ IsCommutatorWord (exponentWord n) := by
  rw [isCommutatorWord_iff]
  intro h
  have h0 := h 0
  rw [exponentWord_def, varExponent_pow, varExponent_of_self, mul_one, Int.natCast_eq_zero] at h0
  exact hn h0

private lemma exists_finset_abelianization_eq {α : Type*} (w : FreeGroup α) :
    ∃ s : Finset α, (∀ a ∉ s, varExponent w a = 0) ∧
      Group.Abelianization.of w =
        ∏ a ∈ s, Group.Abelianization.of (FreeGroup.of a) ^ varExponent w a := by
  classical
  induction w using FreeGroup.induction_on with
  | one =>
    exact ⟨∅, by simp⟩
  | of x =>
    refine ⟨{x}, fun a ha ↦ varExponent_of_ne (Finset.notMem_singleton.mp ha).symm, ?_⟩
    simp
  | inv_of x _ =>
    refine ⟨{x}, fun a ha ↦ ?_, ?_⟩
    · rw [varExponent_inv, varExponent_of_ne (Finset.notMem_singleton.mp ha).symm, neg_zero]
    · simp
  | mul u v hu hv =>
    obtain ⟨s₁, hs₁, he₁⟩ := hu
    obtain ⟨s₂, hs₂, he₂⟩ := hv
    refine ⟨s₁ ∪ s₂, fun a ha ↦ ?_, ?_⟩
    · simp only [Finset.mem_union, not_or] at ha
      rw [varExponent_mul, hs₁ a ha.1, hs₂ a ha.2, add_zero]
    · rw [_root_.map_mul, he₁, he₂]
      have h1 : ∏ a ∈ s₁, Group.Abelianization.of (FreeGroup.of a) ^ varExponent u a =
          ∏ a ∈ s₁ ∪ s₂, Group.Abelianization.of (FreeGroup.of a) ^ varExponent u a :=
        Finset.prod_subset Finset.subset_union_left fun a _ ha ↦ by
          rw [hs₁ a ha, zpow_zero]
      have h2 : ∏ a ∈ s₂, Group.Abelianization.of (FreeGroup.of a) ^ varExponent v a =
          ∏ a ∈ s₁ ∪ s₂, Group.Abelianization.of (FreeGroup.of a) ^ varExponent v a :=
        Finset.prod_subset Finset.subset_union_right fun a _ ha ↦ by
          rw [hs₂ a ha, zpow_zero]
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [varExponent_mul, zpow_add]

/-- A word `w : FreeGroup α` is a commutator word if and only if it belongs to the derived
subgroup `_root_.commutator (FreeGroup α)`. -/
theorem isCommutatorWord_iff_mem_commutator {α : Type*} (w : FreeGroup α) :
    IsCommutatorWord w ↔ w ∈ _root_.commutator (FreeGroup α) := by
  constructor
  · intro hw
    rw [isCommutatorWord_iff] at hw
    obtain ⟨s, _, he⟩ := exists_finset_abelianization_eq w
    have htriv : Group.Abelianization.of w = 1 := by
      rw [he]
      exact Finset.prod_eq_one fun a _ ↦ by rw [hw a, zpow_zero]
    rw [← Group.Abelianization.ker_of (FreeGroup α)]
    exact MonoidHom.mem_ker.mpr htriv
  · intro hw
    rw [isCommutatorWord_iff]
    intro a
    rw [varExponent_def]
    have hker := Group.Abelianization.commutator_le_ker (varExponentHom a) hw
    rw [MonoidHom.mem_ker.mp hker, toAdd_one]

/-- Every non-commutator word has a variable with nonzero exponent sum. -/
theorem exists_varExponent_ne_zero_of_not_isCommutatorWord {α : Type*} {w : FreeGroup α}
    (hw : ¬ IsCommutatorWord w) : ∃ a : α, varExponent w a ≠ 0 := by
  rw [isCommutatorWord_iff] at hw
  push Not at hw
  exact hw

/-- For any variable `a : α` and element `x : G`, the power `x ^ varExponent w a` is attained as a
`w`-value in `G`. -/
theorem zpow_varExponent_mem_range_evalWord {α G : Type*} [Group G] (w : FreeGroup α)
    (a : α) (x : G) :
    x ^ varExponent w a ∈ Set.range (evalWord w : (α → G) → G) := by
  classical
  refine ⟨fun b ↦ if b = a then x else 1, ?_⟩
  induction w using FreeGroup.induction_on with
  | one =>
    simp
  | of b =>
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  | inv_of b _ =>
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  | mul u v hu hv =>
    rw [evalWord_mul, hu, hv, varExponent_mul, zpow_add]

/-- Every commutator word evaluates to `1` in every commutative group. -/
theorem evalWord_eq_one_of_isCommutatorWord {α G : Type*} [Group G] [IsMulCommutative G]
    {w : FreeGroup α} (hw : IsCommutatorWord w) (g : α → G) :
    evalWord w g = 1 := by
  rw [evalWord_def]
  exact MonoidHom.mem_ker.mp
    (Group.Abelianization.commutator_le_ker (FreeGroup.lift g)
      ((isCommutatorWord_iff_mem_commutator w).mp hw))

/-- Left translation of all variables by central elements does not change the value of a
commutator word. -/
theorem evalWord_center_mul_eq {α G : Type*} [Group G] {w : FreeGroup α}
    (hw : IsCommutatorWord w) (z h : α → G) (hz : ∀ a, z a ∈ Subgroup.center G) :
    evalWord w (fun a ↦ z a * h a) = evalWord w h := by
  let mulCenter : Subgroup.center G × G →* G :=
    { toFun := fun p ↦ (p.1 : G) * p.2
      map_one' := mul_one 1
      map_mul' := fun ⟨⟨z₁, hz₁⟩, g₁⟩ ⟨⟨z₂, hz₂⟩, g₂⟩ ↦ by
        simp only [Prod.mk_mul_mk, Subgroup.coe_mul]
        calc
          (z₁ * z₂) * (g₁ * g₂) = z₁ * (z₂ * g₁) * g₂ := by group
          _ = z₁ * (g₁ * z₂) * g₂ := by
            rw [← Subgroup.mem_center_iff.mp hz₂ g₁]
          _ = (z₁ * g₁) * (z₂ * g₂) := by group }
  let p : α → Subgroup.center G × G := fun a ↦ (⟨z a, hz a⟩, h a)
  have hcomp : (fun a ↦ z a * h a) = mulCenter ∘ p := rfl
  rw [hcomp, ← map_evalWord]
  have hfst : (evalWord w p).1 = 1 := by
    have hproj : Prod.fst (evalWord w p) = evalWord w (Prod.fst ∘ p) :=
      map_evalWord (MonoidHom.fst (Subgroup.center G) G) w p
    rw [hproj]
    exact evalWord_eq_one_of_isCommutatorWord hw (Prod.fst ∘ p)
  have hsnd : (evalWord w p).2 = evalWord w h :=
    map_evalWord (MonoidHom.snd (Subgroup.center G) G) w p
  change ((evalWord w p).1 : G) * (evalWord w p).2 = evalWord w h
  rw [hfst, hsnd, Subgroup.coe_one, one_mul]

/-- Right translation of all variables by central elements does not change the value of a
commutator word. -/
theorem evalWord_mul_center_eq {α G : Type*} [Group G] {w : FreeGroup α}
    (hw : IsCommutatorWord w) (h z : α → G) (hz : ∀ a, z a ∈ Subgroup.center G) :
    evalWord w (fun a ↦ h a * z a) = evalWord w h := by
  have hcomm : (fun a ↦ h a * z a) = (fun a ↦ z a * h a) :=
    funext fun a ↦ Subgroup.mem_center_iff.mp (hz a) (h a)
  rw [hcomm]
  exact evalWord_center_mul_eq hw z h hz

end CommutatorWord

end FreeGroup

/-! ### 3. Strong Conciseness in FC-Generated Profinite Groups -/

namespace ProfiniteGrp

section StrongConciseness

private lemma finite_sup_of_normal {ι G : Type*} [Group G]
    (s : Finset ι) (H : ι → Subgroup G) (hHnorm : ∀ i, (H i).Normal)
    (hHfin : ∀ i, Finite ↥(H i)) :
    (s.sup H).Normal ∧ Finite ↥(s.sup H) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨Subgroup.normal_bot, inferInstance⟩
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    have hnorm₁ : (H i).Normal := hHnorm i
    have hnorm₂ : (s.sup H).Normal := ih.1
    have hnorm_sup : (H i ⊔ s.sup H).Normal := Subgroup.sup_normal (H i) (s.sup H)
    have hfin₁ : (H i : Set G).Finite := Set.toFinite (H i : Set G)
    have hfin₂ : ((s.sup H : Subgroup G) : Set G).Finite := by
      have _ : Finite ↥(s.sup H) := ih.2
      exact Set.toFinite ((s.sup H : Subgroup G) : Set G)
    have hmul_eq :
        ((H i ⊔ s.sup H : Subgroup G) : Set G) =
          (H i : Set G) * ((s.sup H : Subgroup G) : Set G) :=
      Subgroup.mul_normal (H i) (s.sup H)
    have hfin_set : ((H i ⊔ s.sup H : Subgroup G) : Set G).Finite := by
      rw [hmul_eq]
      exact hfin₁.mul hfin₂
    exact ⟨hnorm_sup, hfin_set.to_subtype⟩

/-- If a word `w : FreeGroup α` takes strictly fewer than `𝔠` values in a profinite group `G`,
then every `w`-value lies in `Group.fcCenter G`. -/
theorem evalWord_mem_fcCenter_of_mk_range_lt_continuum
    {α G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {w : FreeGroup α}
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠) (g : α → G) :
    FreeGroup.evalWord w g ∈ Group.fcCenter G := by
  refine mem_fcCenter_of_mk_conjugatesOf_lt_continuum ?_
  have hsub : conjugatesOf (FreeGroup.evalWord w g) ⊆
      Set.range (FreeGroup.evalWord w : (α → G) → G) := by
    rintro y hy
    rcases isConj_iff.mp hy with ⟨c, rfl⟩
    refine ⟨(MulAut.conj c).toMonoidHom ∘ g, ?_⟩
    rw [← FreeGroup.map_evalWord (MulAut.conj c).toMonoidHom w g]
    rfl
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hlt

private lemma normal_commutator_zpowers {G : Type*} [Group G] (g : G) :
    (⁅(⊤ : Subgroup G), Subgroup.zpowers g⁆).Normal := by
  refine ⟨fun y hy c ↦ ?_⟩
  rw [← Subgroup.closure_commutatorElement_right_eq g] at hy ⊢
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩
    have heq : c * ⁅a, g⁆ * c⁻¹ = ⁅c * a, g⁆ * ⁅c, g⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨c * a, rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨c, rfl⟩))
  | one => simp
  | mul a b _ _ ha hb =>
    have heq : c * (a * b) * c⁻¹ = (c * a * c⁻¹) * (c * b * c⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ ha hb
  | inv a _ ha =>
    have heq : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
    rw [heq]
    exact Subgroup.inv_mem _ ha

private lemma finite_closedVerbalSubgroup_commutatorWord_of_local_const
    {α G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] (hG : IsFCGenerated G)
    {w : FreeGroup α} (hw : FreeGroup.IsCommutatorWord w)
    {S : Finset α} {a : α → G} (ha_fc : ∀ i, a i ∈ Group.fcCenter G)
    (ha_out : ∀ i, i ∉ S → a i = 1) {N : OpenNormalSubgroup G} {b₀ : G}
    (heval_aN : ∀ n : α → G, (∀ i, n i ∈ N.toSubgroup) →
      FreeGroup.evalWord w (fun i ↦ a i * n i) = b₀)
    (hb₀_eq : FreeGroup.evalWord w a = b₀)
    {T : Finset G} (hT_fc : ∀ t ∈ T, t ∈ Group.fcCenter G)
    (hsplit : ∀ g : G, ∃ t ∈ T, ∃ n ∈ N.toSubgroup, g = t * n) :
    Finite ↥(Group.closedVerbalSubgroup G {w}) := by
  classical
  let F : Finset G := S.image a ∪ T
  let HF : ↥F → Subgroup G := fun x ↦ ⁅(⊤ : Subgroup G), Subgroup.zpowers x.val⁆
  have hHFnorm : ∀ x : ↥F, (HF x).Normal := fun x ↦ normal_commutator_zpowers x.val
  have hHFfin : ∀ x : ↥F, Finite ↥(HF x) := fun x ↦ by
    apply hG.finite_commutator_zpowers
    rcases Finset.mem_union.mp x.property with hxS | hxT
    · obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp hxS
      rw [← hi_eq]
      exact ha_fc i
    · exact hT_fc x.val hxT
  let V : Subgroup G := (Finset.univ : Finset ↥F).sup HF
  have hVres := finite_sup_of_normal (Finset.univ : Finset ↥F) HF hHFnorm hHFfin
  have _ : V.Normal := hVres.1
  have _ : Finite ↥V := hVres.2
  have hVclosed : IsClosed (V : Set G) := (Set.toFinite (V : Set G)).isClosed
  have hcenter :
      ∀ x ∈ F, (QuotientGroup.mk (s := V) x : G ⧸ V) ∈ Subgroup.center (G ⧸ V) := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective V q
    change (QuotientGroup.mk (s := V) (y * x) : G ⧸ V) = QuotientGroup.mk (x * y)
    rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      QuotientGroup.eq_one_iff]
    have hcomm_mem : ⁅y, x⁆ ∈ HF ⟨x, hx⟩ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_zpowers x)
    have hle : HF ⟨x, hx⟩ ≤ V := Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : ↥F))
    have hmul_eq : y * x * (x * y)⁻¹ = ⁅y, x⁆ := by
      rw [commutatorElement_def]
      group
    rw [hmul_eq]
    exact hle hcomm_mem
  have ha_center :
      ∀ i : α, (QuotientGroup.mk (s := V) (a i) : G ⧸ V) ∈ Subgroup.center (G ⧸ V) :=
    fun i ↦ by
      by_cases hi : i ∈ S
      · exact hcenter (a i) (Finset.mem_union_left T (Finset.mem_image_of_mem a hi))
      · rw [ha_out i hi, QuotientGroup.mk_one]
        exact Subgroup.one_mem (Subgroup.center (G ⧸ V))
  have hsat : Group.SatisfiesIdentitySet (G ⧸ V) ({w} : Set (FreeGroup α)) := by
    rw [Group.satisfiesIdentitySet_iff, Set.forall_mem_singleton, Group.satisfiesIdentity_iff]
    intro hbar
    have hpick : ∀ i : α, ∃ g : G, QuotientGroup.mk (s := V) g = hbar i :=
      fun i ↦ QuotientGroup.mk'_surjective V (hbar i)
    choose g hg using hpick
    have htn : ∀ i : α, ∃ t ∈ T, ∃ n ∈ N.toSubgroup, g i = t * n := fun i ↦ hsplit (g i)
    choose t htT n hnN hgn using htn
    have hbar_eq : hbar = fun i ↦
        (QuotientGroup.mk (s := V) (t i) : G ⧸ V) * QuotientGroup.mk (n i) := by
      funext i
      rw [← hg i, hgn i, QuotientGroup.mk_mul]
    have ht_center : ∀ i : α,
        (QuotientGroup.mk (s := V) (t i) : G ⧸ V) ∈ Subgroup.center (G ⧸ V) :=
      fun i ↦ hcenter (t i) (Finset.mem_union_right (S.image a) (htT i))
    calc
      FreeGroup.evalWord w hbar
          = FreeGroup.evalWord w (fun i ↦
              (QuotientGroup.mk (s := V) (t i) : G ⧸ V) * QuotientGroup.mk (n i)) := by
            rw [hbar_eq]
      _ = FreeGroup.evalWord w (fun i ↦ (QuotientGroup.mk (s := V) (n i) : G ⧸ V)) :=
            FreeGroup.evalWord_center_mul_eq hw _ _ ht_center
      _ = FreeGroup.evalWord w (fun i ↦
            (QuotientGroup.mk (s := V) (a i) : G ⧸ V) * QuotientGroup.mk (n i)) :=
            (FreeGroup.evalWord_center_mul_eq hw _ _ ha_center).symm
      _ = FreeGroup.evalWord w (QuotientGroup.mk' V ∘ fun i ↦ a i * n i) := rfl
      _ = QuotientGroup.mk' V (FreeGroup.evalWord w (fun i ↦ a i * n i)) :=
            (FreeGroup.map_evalWord (QuotientGroup.mk' V) w _).symm
      _ = QuotientGroup.mk' V b₀ := by rw [heval_aN n hnN]
      _ = QuotientGroup.mk' V (FreeGroup.evalWord w a) := by rw [hb₀_eq]
      _ = FreeGroup.evalWord w (fun i ↦ (QuotientGroup.mk (s := V) (a i) : G ⧸ V)) :=
            FreeGroup.map_evalWord (QuotientGroup.mk' V) w a
      _ = 1 := by
            let ca : α → Subgroup.center (G ⧸ V) :=
              fun i ↦ ⟨QuotientGroup.mk (a i), ha_center i⟩
            have hcomp : (fun i ↦ (QuotientGroup.mk (s := V) (a i) : G ⧸ V)) =
                (Subgroup.center (G ⧸ V)).subtype ∘ ca := rfl
            rw [hcomp, ← FreeGroup.map_evalWord (Subgroup.center (G ⧸ V)).subtype w ca,
              FreeGroup.evalWord_eq_one_of_isCommutatorWord hw ca, map_one]
  have hle : Group.closedVerbalSubgroup G {w} ≤ V :=
    (Group.satisfiesIdentitySet_quotient_iff_closedVerbalSubgroup_le hVclosed {w}).mp hsat
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

private lemma finite_closedVerbalSubgroup_nonCommutatorWord_of_local_const
    {α G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG : IsFCGenerated G)
    {w : FreeGroup α} (hw : ¬ FreeGroup.IsCommutatorWord w)
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠)
    {S : Finset α} {a : α → G} (ha_fc : ∀ i, a i ∈ Group.fcCenter G)
    (ha_out : ∀ i, i ∉ S → a i = 1) {N : OpenNormalSubgroup G} {b₀ : G}
    (heval_aN : ∀ n : α → G, (∀ i, n i ∈ N.toSubgroup) →
      FreeGroup.evalWord w (fun i ↦ a i * n i) = b₀)
    (hb₀_eq : FreeGroup.evalWord w a = b₀)
    {T : Finset G} (hT_fc : ∀ t ∈ T, t ∈ Group.fcCenter G)
    (hsplit : ∀ g : G, ∃ t ∈ T, ∃ n ∈ N.toSubgroup, g = t * n) :
    Finite ↥(Group.closedVerbalSubgroup G {w}) := by
  classical
  obtain ⟨i₀, hi₀⟩ := FreeGroup.exists_varExponent_ne_zero_of_not_isCommutatorWord hw
  have hrpow_sub : Set.range (fun x : G ↦ x ^ FreeGroup.varExponent w i₀) ⊆
      Set.range (FreeGroup.evalWord w : (α → G) → G) := by
    rintro _ ⟨x, rfl⟩
    exact FreeGroup.zpow_varExponent_mem_range_evalWord w i₀ x
  have hrpow_lt : #(Set.range (fun x : G ↦ x ^ FreeGroup.varExponent w i₀)) < 𝔠 :=
    (Cardinal.mk_le_mk_of_subset hrpow_sub).trans_lt hlt
  have htor : IsMulTorsion G := isMulTorsion_of_mk_range_zpow_lt_continuum hi₀ hrpow_lt
  have hb₀_fc : b₀ ∈ Group.fcCenter G := by
    rw [← hb₀_eq]
    exact evalWord_mem_fcCenter_of_mk_range_lt_continuum hlt a
  let F : Finset G := insert b₀ (S.image a ∪ T)
  let HU : ↥F → Subgroup G := fun x ↦ Subgroup.normalClosure ({x.val} : Set G)
  have hHUnorm : ∀ x : ↥F, (HU x).Normal := fun _ ↦ inferInstance
  have hHUfin : ∀ x : ↥F, Finite ↥(HU x) := fun x ↦ by
    refine hG.finite_normalClosure_singleton ?_ (htor x.val)
    rcases Finset.mem_insert.mp x.property with hx0 | hxST
    · rw [hx0]; exact hb₀_fc
    · rcases Finset.mem_union.mp hxST with hxS | hxT
      · obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp hxS
        rw [← hi_eq]; exact ha_fc i
      · exact hT_fc x.val hxT
  let Usub : Subgroup G := (Finset.univ : Finset ↥F).sup HU
  have hUres := finite_sup_of_normal (Finset.univ : Finset ↥F) HU hHUnorm hHUfin
  have _ : Usub.Normal := hUres.1
  have _ : Finite ↥Usub := hUres.2
  have hUclosed : IsClosed (Usub : Set G) := (Set.toFinite (Usub : Set G)).isClosed
  have hmem_Usub : ∀ x ∈ F, x ∈ Usub := fun x hx ↦
    (Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : ↥F)) : HU ⟨x, hx⟩ ≤ Usub)
      (Subgroup.subset_normalClosure (Set.mem_singleton x))
  have hsat : Group.SatisfiesIdentitySet (G ⧸ Usub) ({w} : Set (FreeGroup α)) := by
    rw [Group.satisfiesIdentitySet_iff, Set.forall_mem_singleton, Group.satisfiesIdentity_iff]
    intro hbar
    have hpick : ∀ i : α, ∃ g : G, QuotientGroup.mk (s := Usub) g = hbar i :=
      fun i ↦ QuotientGroup.mk'_surjective Usub (hbar i)
    choose g hg using hpick
    have htn : ∀ i : α, ∃ t ∈ T, ∃ n ∈ N.toSubgroup, g i = t * n := fun i ↦ hsplit (g i)
    choose t htT n hnN hgn using htn
    have hmk_a : ∀ i : α, QuotientGroup.mk (s := Usub) (a i) = 1 := fun i ↦ by
      rw [QuotientGroup.eq_one_iff]
      by_cases hi : i ∈ S
      · exact hmem_Usub (a i)
          (Finset.mem_insert_of_mem (Finset.mem_union_left T (Finset.mem_image_of_mem a hi)))
      · rw [ha_out i hi]
        exact Usub.one_mem
    have hmk_t : ∀ i : α, QuotientGroup.mk (s := Usub) (t i) = 1 := fun i ↦
      (QuotientGroup.eq_one_iff _).mpr
        (hmem_Usub (t i) (Finset.mem_insert_of_mem (Finset.mem_union_right _ (htT i))))
    have hbar_eq : hbar = QuotientGroup.mk' Usub ∘ fun i ↦ a i * n i := by
      funext i
      change hbar i = QuotientGroup.mk (a i * n i)
      rw [← hg i, hgn i, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hmk_t i, hmk_a i, one_mul]
    calc
      FreeGroup.evalWord w hbar
          = FreeGroup.evalWord w (QuotientGroup.mk' Usub ∘ fun i ↦ a i * n i) := by
            rw [hbar_eq]
      _ = QuotientGroup.mk' Usub (FreeGroup.evalWord w (fun i ↦ a i * n i)) :=
            (FreeGroup.map_evalWord (QuotientGroup.mk' Usub) w _).symm
      _ = QuotientGroup.mk' Usub b₀ := by rw [heval_aN n hnN]
      _ = 1 := (QuotientGroup.eq_one_iff _).mpr (hmem_Usub b₀ (Finset.mem_insert_self _ _))
  have hle : Group.closedVerbalSubgroup G {w} ≤ Usub :=
    (Group.satisfiesIdentitySet_quotient_iff_closedVerbalSubgroup_le hUclosed {w}).mp hsat
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- **Strong conciseness in FC-generated profinite groups** (Shumyatsky): every group-word
`w : FreeGroup α` over an arbitrary variable alphabet taking strictly fewer than `𝔠` values in an
FC-generated profinite group `G` has finite closed verbal subgroup
`Group.closedVerbalSubgroup G {w}`. -/
theorem IsFCGenerated.finite_closedVerbalSubgroup_of_lt_continuum
    {α G : Type*} [Group G] [TopologicalSpace G] (hG : IsFCGenerated G) (w : FreeGroup α)
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠) :
    Finite ↥(@Group.closedVerbalSubgroup α G _ _ hG.isTopologicalGroup {w}) := by
  classical
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : CompactSpace G := hG.compactSpace
  have _ : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  have hcont : Continuous (FreeGroup.evalWord w : (α → G) → G) :=
    FreeGroup.continuous_evalWord w
  obtain ⟨U, hUo, hUne, b₀, hUconst⟩ :=
    TopologicalSpace.exists_isOpen_const_of_mk_range_lt_continuum_profinite hcont hlt
  obtain ⟨g₀, hg₀U⟩ := hUne
  obtain ⟨S, u, hu, huU⟩ := isOpen_pi_iff.mp hUo g₀ hg₀U
  have hexN : ∀ s : Finset α, (∀ i ∈ s, IsOpen (u i) ∧ g₀ i ∈ u i) →
      ∃ N : OpenNormalSubgroup G, ∀ i ∈ s, ∀ n ∈ N.toSubgroup, g₀ i * n ∈ u i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨⊤, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | @insert i s _ ih =>
      intro hiu
      obtain ⟨hi_open, hi_mem⟩ := hiu i (Finset.mem_insert_self i s)
      obtain ⟨N₁, hN₁⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (hi_open.preimage (continuous_const.mul continuous_id)) (by simpa using hi_mem)
      obtain ⟨N₂, hN₂⟩ := ih fun j hj ↦ hiu j (Finset.mem_insert_of_mem hj)
      refine ⟨N₁ ⊓ N₂, fun j hj n hn ↦ ?_⟩
      rw [OpenNormalSubgroup.toSubgroup_inf] at hn
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hN₁ hn.1
      · exact hN₂ j hjs n hn.2
  obtain ⟨N, hN⟩ := hexN S hu
  have ha_ex : ∀ i : α, ∃ x : G, x ∈ Group.fcCenter G ∧
      (i ∈ S → ∀ n ∈ N.toSubgroup, x * n ∈ u i) ∧ (i ∉ S → x = 1) := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨x, hxcoset, hxfc⟩ :=
        (dense_iff_inter_open.mp hG.dense_fcCenter) (g₀ i • (N.toSubgroup : Set G))
          (N.toOpenSubgroup.isOpen.smul (g₀ i))
          ⟨g₀ i, _root_.mem_own_leftCoset N.toSubgroup.toSubmonoid (g₀ i)⟩
      rw [_root_.mem_leftCoset_iff, SetLike.mem_coe] at hxcoset
      refine ⟨x, hxfc, fun _ n hn ↦ ?_, fun hnot ↦ absurd hi hnot⟩
      have hmul : x * n = g₀ i * ((g₀ i)⁻¹ * x * n) := by group
      rw [hmul]
      exact hN i hi _ (N.toSubgroup.mul_mem hxcoset hn)
    · exact ⟨1, (Group.fcCenter G).one_mem, fun h ↦ absurd h hi, fun _ ↦ rfl⟩
  choose a ha_fc ha_u ha_out using ha_ex
  have heval_aN : ∀ n : α → G, (∀ i, n i ∈ N.toSubgroup) →
      FreeGroup.evalWord w (fun i ↦ a i * n i) = b₀ := fun n hn ↦ by
    apply hUconst
    refine huU fun i hi ↦ ha_u i hi (n i) (hn i)
  have hb₀_eq : FreeGroup.evalWord w a = b₀ := by
    have h := heval_aN (fun _ ↦ 1) (fun _ ↦ N.toSubgroup.one_mem)
    simpa only [mul_one] using h
  have hrep_ex : ∀ q : G ⧸ N.toSubgroup, ∃ t : G,
      t ∈ Group.fcCenter G ∧ (QuotientGroup.mk t : G ⧸ N.toSubgroup) = q := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
    obtain ⟨t, htcoset, htfc⟩ :=
      (dense_iff_inter_open.mp hG.dense_fcCenter) (x • (N.toSubgroup : Set G))
        (N.toOpenSubgroup.isOpen.smul x)
        ⟨x, _root_.mem_own_leftCoset N.toSubgroup.toSubmonoid x⟩
    rw [_root_.mem_leftCoset_iff, SetLike.mem_coe] at htcoset
    refine ⟨t, htfc, ?_⟩
    change QuotientGroup.mk (s := N.toSubgroup) t = QuotientGroup.mk x
    symm
    exact QuotientGroup.eq.mpr htcoset
  choose rep hrep_fc hrep_mk using hrep_ex
  have _ : N.toSubgroup.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup N.toOpenSubgroup
  let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  let T : Finset G := Finset.univ.image rep
  have hT_fc : ∀ t ∈ T, t ∈ Group.fcCenter G := fun t ht ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp ht
    exact hrep_fc q
  have hsplit : ∀ g : G, ∃ t ∈ T, ∃ n ∈ N.toSubgroup, g = t * n := fun g ↦ by
    let q : G ⧸ N.toSubgroup := QuotientGroup.mk g
    refine ⟨rep q, Finset.mem_image_of_mem rep (Finset.mem_univ q), (rep q)⁻¹ * g, ?_, ?_⟩
    · exact QuotientGroup.eq.mp (hrep_mk q)
    · group
  by_cases hw : FreeGroup.IsCommutatorWord w
  · exact finite_closedVerbalSubgroup_commutatorWord_of_local_const hG hw ha_fc ha_out
      heval_aN hb₀_eq hT_fc hsplit
  · exact finite_closedVerbalSubgroup_nonCommutatorWord_of_local_const hG hw hlt ha_fc ha_out
      heval_aN hb₀_eq hT_fc hsplit

end StrongConciseness

/-! ### 4. Finiteness of the Second Closed Verbal Subgroup and Power Subgroups -/

section SecondVerbal

/-- If a word `w : FreeGroup α` takes strictly fewer than `𝔠` values in a profinite group `G`,
then its closed verbal subgroup `Group.closedVerbalSubgroup G {w}` is an FC-generated profinite
group. -/
theorem isFCGenerated_closedVerbalSubgroup_of_lt_continuum
    {α G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (w : FreeGroup α)
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠) :
    IsFCGenerated (Group.closedVerbalSubgroup G {w}) := by
  let K : Subgroup G := Group.closedVerbalSubgroup G {w}
  have _ : CompactSpace K := Subgroup.instCompactSpace_of_isClosed K
  have hsub_fc :
      (Subtype.val : K → G) ⁻¹' (Group.verbalSubgroup G {w} : Set G) ⊆
        (Group.fcCenter K : Set K) := by
    rintro ⟨k, hkK⟩ hkV
    have hk_fc : k ∈ Group.fcCenter G := by
      change k ∈ Group.verbalSubgroup G {w} at hkV
      have hle : Group.verbalSubgroup G {w} ≤ Group.fcCenter G := by
        rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
        rintro _ hx
        rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, g, rfl⟩
        rw [Set.mem_singleton_iff.mp hu]
        exact evalWord_mem_fcCenter_of_mk_range_lt_continuum hlt g
      exact hle hkV
    change (⟨k, hkK⟩ : K) ∈ Group.fcCenter K
    rw [Group.mem_fcCenter_iff]
    have hconj_sub : conjugatesOf (⟨k, hkK⟩ : K) ⊆ Subtype.val ⁻¹' conjugatesOf k := by
      rintro y hy
      rcases isConj_iff.mp hy with ⟨c, rfl⟩
      exact isConj_iff.mpr ⟨(c : G), rfl⟩
    exact ((Group.mem_fcCenter_iff.mp hk_fc).preimage Subtype.val_injective.injOn).subset
      hconj_sub
  have hdense_V :
      Dense ((Subtype.val : K → G) ⁻¹' (Group.verbalSubgroup G {w} : Set G)) :=
    (Subgroup.dense_preimage_val_iff_le_topologicalClosure
      (Group.verbalSubgroup_le_closedVerbalSubgroup {w})).mpr le_rfl
  exact ⟨inferInstance, inferInstance, inferInstance, hdense_V.mono hsub_fc⟩

/-- **Finiteness of the second closed verbal subgroup** (Shumyatsky): if a word `w : FreeGroup α`
takes strictly fewer than `𝔠` values in a profinite group `G`, then
`Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G {w}) {w}` is finite. -/
theorem finite_second_closedVerbalSubgroup_of_lt_continuum
    {α G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (w : FreeGroup α)
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠) :
    Finite ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G {w}) {w}) := by
  let K : Subgroup G := Group.closedVerbalSubgroup G {w}
  have hKfc : IsFCGenerated K := isFCGenerated_closedVerbalSubgroup_of_lt_continuum w hlt
  have hltK : #(Set.range (FreeGroup.evalWord w : (α → K) → K)) < 𝔠 := by
    let ι : Set.range (FreeGroup.evalWord w : (α → K) → K) →
        Set.range (FreeGroup.evalWord w : (α → G) → G) := fun y ↦
      ⟨(y.val : G), by
        obtain ⟨g, hg⟩ := y.property
        exact ⟨K.subtype ∘ g, by rw [← FreeGroup.map_evalWord K.subtype w g, hg]; rfl⟩⟩
    have hinj : Function.Injective ι := fun y₁ y₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun p ↦ (p.val : G)) h))
    exact (Cardinal.mk_le_of_injective hinj).trans_lt hlt
  exact hKfc.finite_closedVerbalSubgroup_of_lt_continuum w hltK

/-- Ambient-subgroup formulation of finiteness of the second closed verbal subgroup inside `G`. -/
theorem finite_map_second_closedVerbalSubgroup_of_lt_continuum
    {α G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (w : FreeGroup α)
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠) :
    Finite ↥((Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G {w}) {w}).map
      (Group.closedVerbalSubgroup G {w}).subtype) := by
  have _ : Finite ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G {w}) {w}) :=
    finite_second_closedVerbalSubgroup_of_lt_continuum w hlt
  exact Finite.of_equiv
    ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G {w}) {w})
    (Subgroup.equivMapOfInjective _ (Group.closedVerbalSubgroup G {w}).subtype
      Subtype.val_injective).toEquiv

/-- If `g ↦ g ^ n` takes strictly fewer than `𝔠` values in a profinite group `G`, then `(G^n)^n`
is finite. -/
theorem finite_second_closedPowerSubgroup_of_lt_continuum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ)
    (hlt : #(Set.range (fun g : G ↦ g ^ n)) < 𝔠) :
    Finite ↥(Group.closedPowerSubgroup (Group.closedPowerSubgroup G n) n) := by
  have hlt_word :
      #(Set.range (FreeGroup.evalWord (FreeGroup.exponentWord n) : (Fin 1 → G) → G)) < 𝔠 := by
    have hsub :
        Set.range (FreeGroup.evalWord (FreeGroup.exponentWord n) : (Fin 1 → G) → G) ⊆
          Set.range (fun g : G ↦ g ^ n) := by
      rintro _ ⟨g, rfl⟩
      exact ⟨g 0, (FreeGroup.evalWord_exponentWord n g).symm⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hlt
  let K₁ := Group.closedPowerSubgroup G n
  let K₂ := Group.closedVerbalSubgroup G {FreeGroup.exponentWord n}
  have hfin : Finite ↥(Group.closedVerbalSubgroup K₂ {FreeGroup.exponentWord n}) :=
    finite_second_closedVerbalSubgroup_of_lt_continuum (FreeGroup.exponentWord n) hlt_word
  let e : K₁ ≃* K₂ :=
    MulEquiv.subgroupCongr (Group.closedPowerSubgroup_eq_closedVerbalSubgroup G n)
  have he_cont : Continuous (e : K₁ →* K₂) :=
    Continuous.subtype_mk continuous_subtypeVal _
  have hmap_le :
      (Group.closedVerbalSubgroup K₁ {FreeGroup.exponentWord n}).map (e : K₁ →* K₂) ≤
        Group.closedVerbalSubgroup K₂ {FreeGroup.exponentWord n} :=
    Group.map_closedVerbalSubgroup_le (e : K₁ →* K₂) he_cont {FreeGroup.exponentWord n}
  have _ :
      Finite ↥((Group.closedVerbalSubgroup K₁ {FreeGroup.exponentWord n}).map (e : K₁ →* K₂)) :=
    Finite.of_injective (Subgroup.inclusion hmap_le) (Subgroup.inclusion_injective hmap_le)
  have hfinK₁ : Finite ↥(Group.closedVerbalSubgroup K₁ {FreeGroup.exponentWord n}) :=
    Finite.of_equiv _
      (Subgroup.equivMapOfInjective _ (e : K₁ →* K₂) e.injective).toEquiv.symm
  rw [Group.closedPowerSubgroup_eq_closedVerbalSubgroup K₁ n]
  exact hfinK₁

/-- If `g ↦ g ^ n` takes strictly fewer than `𝔠` values in a profinite group `G`, then
`G ^ (n ^ 2)` is finite. -/
theorem finite_closedPowerSubgroup_sq_of_lt_continuum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ)
    (hlt : #(Set.range (fun g : G ↦ g ^ n)) < 𝔠) :
    Finite ↥(Group.closedPowerSubgroup G (n ^ 2)) := by
  have _ : Finite ↥(Group.closedPowerSubgroup (Group.closedPowerSubgroup G n) n) :=
    finite_second_closedPowerSubgroup_of_lt_continuum n hlt
  have _ :
      Finite ↥((Group.closedPowerSubgroup (Group.closedPowerSubgroup G n) n).map
        (Group.closedPowerSubgroup G n).subtype) :=
    Finite.of_equiv _
      (Subgroup.equivMapOfInjective _ (Group.closedPowerSubgroup G n).subtype
        Subtype.val_injective).toEquiv
  have hle := Group.closedPowerSubgroup_sq_le_map_closedPowerSubgroup G n
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end SecondVerbal

/-! ### 5. Non-Degenerate Positive and Sharpness Witnesses -/

section Witnesses

private theorem infinite_nat_fun_prod_of_nontrivial {A B : Type*} [One A] [Nontrivial A]
    [One B] : Infinite ((ℕ → A) × B) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  refine Infinite.of_injective (fun (n : ℕ) ↦ ((fun k : ℕ ↦ if k = n then a else 1), (1 : B)))
    fun m n hmn ↦ ?_
  by_contra hne
  have hm := congrFun (congrArg Prod.fst hmn) m
  simp only [↓reduceIte, hne] at hm
  exact ha hm

private theorem isFCGenerated_nat_fun_zmod_three_prod_finite
    (H : FiniteGrp.{0}) :
    let G := (ℕ → Multiplicative (ZMod 3)) × ↥(ProfiniteGrp.ofFiniteGrp H)
    Infinite G ∧ IsFCGenerated G := by
  intro G
  let D := ℕ → Multiplicative (ZMod 3)
  let PH := ↥(ProfiniteGrp.ofFiniteGrp H)
  have _ : Nontrivial (Multiplicative (ZMod 3)) := ⟨⟨Multiplicative.ofAdd 1, 1, fun h ↦
    (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective h)⟩⟩
  have hinf : Infinite G := infinite_nat_fun_prod_of_nontrivial
  have hD_fc : Group.IsFCGroup D := inferInstance
  have _ : IsFCGenerated D := IsFCGenerated.of_isFCGroup D
  have _ : Finite PH := show Finite H from inferInstance
  have _ : Group.IsFCGroup PH := Group.instIsFCGroupOfFinite
  have _ : IsFCGenerated PH := IsFCGenerated.of_isFCGroup PH
  exact ⟨hinf, IsFCGenerated.prod⟩

private lemma double_commutator_swap_fin_five_ne_one :
    ⁅⁅(Equiv.swap 0 1 : Equiv.Perm (Fin 5)), (Equiv.swap 1 2 : Equiv.Perm (Fin 5))⁆,
      ⁅(Equiv.swap 2 3 : Equiv.Perm (Fin 5)), (Equiv.swap 3 4 : Equiv.Perm (Fin 5))⁆⁆ ≠ 1 := by
  intro h
  have h2 := Equiv.Perm.ext_iff.mp h 2
  revert h2
  decide

/-- Infinite, non-abelian positive witness for commutator words: on
`G₁ = (ℕ → Multiplicative (ZMod 3)) × S₅` with `w = FreeGroup.commutatorWord`, `G₁` is infinite,
non-abelian, and FC-generated, `w` takes fewer than `𝔠` values, and `w(w(G₁))` is finite and
nontrivial. -/
theorem strongConciseness_nat_fun_zmodThree_prod_perm_fin_five :
    let S5 := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin 5)))
    let G₁ := (ℕ → Multiplicative (ZMod 3)) × ↥S5
    Infinite G₁ ∧ (∃ x y : G₁, x * y ≠ y * x) ∧ IsFCGenerated G₁ ∧
      #(Set.range (FreeGroup.evalWord FreeGroup.commutatorWord : (Fin 2 → G₁) → G₁)) < 𝔠 ∧
      Finite ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G₁
        {FreeGroup.commutatorWord}) {FreeGroup.commutatorWord}) ∧
      Nontrivial ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G₁
        {FreeGroup.commutatorWord}) {FreeGroup.commutatorWord}) := by
  intro S5 G₁
  obtain ⟨hinf, hfc⟩ :=
    isFCGenerated_nat_fun_zmod_three_prod_finite (FiniteGrp.of (Equiv.Perm (Fin 5)))
  have hnc : ∃ x y : G₁, x * y ≠ y * x := by
    refine ⟨(1, Equiv.swap 0 1), (1, Equiv.swap 1 2), fun h ↦ ?_⟩
    have h0 := Equiv.Perm.ext_iff.mp (congrArg Prod.snd h) 0
    revert h0
    decide
  have hlt :
      #(Set.range (FreeGroup.evalWord FreeGroup.commutatorWord : (Fin 2 → G₁) → G₁)) < 𝔠 := by
    have hsub :
        Set.range (FreeGroup.evalWord FreeGroup.commutatorWord : (Fin 2 → G₁) → G₁) ⊆
          Set.range (fun σ : Equiv.Perm (Fin 5) ↦ ((1, σ) : G₁)) := by
      rintro _ ⟨g, rfl⟩
      let a₀ : Equiv.Perm (Fin 5) := (g 0).2
      let a₁ : Equiv.Perm (Fin 5) := (g 1).2
      refine ⟨⁅a₀, a₁⁆, ?_⟩
      rw [FreeGroup.evalWord_commutatorWord_eq_commutatorElement]
      refine Prod.ext (funext fun k ↦ ?_) rfl
      symm
      change ⁅(g 0).1 k, (g 1).1 k⁆ = 1
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    have hfin : (Set.range (fun σ : Equiv.Perm (Fin 5) ↦ ((1, σ) : G₁))).Finite :=
      Set.finite_range _
    exact (Cardinal.mk_lt_aleph0_iff.mpr (hfin.subset hsub).to_subtype).trans
      Cardinal.aleph0_lt_continuum
  have hfin : Finite ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G₁
      {FreeGroup.commutatorWord}) {FreeGroup.commutatorWord}) :=
    finite_second_closedVerbalSubgroup_of_lt_continuum FreeGroup.commutatorWord hlt
  have hnt : Nontrivial ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G₁
      {FreeGroup.commutatorWord}) {FreeGroup.commutatorWord}) := by
    let K := Group.closedVerbalSubgroup G₁ {FreeGroup.commutatorWord}
    let a : G₁ := (1, Equiv.swap (0 : Fin 5) 1)
    let b : G₁ := (1, Equiv.swap (1 : Fin 5) 2)
    let c : G₁ := (1, Equiv.swap (2 : Fin 5) 3)
    let d : G₁ := (1, Equiv.swap (3 : Fin 5) 4)
    have hab : ⁅a, b⁆ ∈ K := by
      rw [show ⁅a, b⁆ = FreeGroup.evalWord FreeGroup.commutatorWord ![a, b] from
        (FreeGroup.evalWord_commutatorWord_eq_commutatorElement ![a, b]).symm]
      exact Group.evalWord_mem_closedVerbalSubgroup (Set.mem_singleton _) ![a, b]
    have hcd : ⁅c, d⁆ ∈ K := by
      rw [show ⁅c, d⁆ = FreeGroup.evalWord FreeGroup.commutatorWord ![c, d] from
        (FreeGroup.evalWord_commutatorWord_eq_commutatorElement ![c, d]).symm]
      exact Group.evalWord_mem_closedVerbalSubgroup (Set.mem_singleton _) ![c, d]
    let z : K := ⁅(⟨⁅a, b⁆, hab⟩ : K), (⟨⁅c, d⁆, hcd⟩ : K)⁆
    have hz : z ∈ Group.closedVerbalSubgroup K {FreeGroup.commutatorWord} := by
      rw [show z = FreeGroup.evalWord FreeGroup.commutatorWord ![⟨⁅a, b⁆, hab⟩, ⟨⁅c, d⁆, hcd⟩]
        from (FreeGroup.evalWord_commutatorWord_eq_commutatorElement
          ![(⟨⁅a, b⁆, hab⟩ : K), (⟨⁅c, d⁆, hcd⟩ : K)]).symm]
      exact Group.evalWord_mem_closedVerbalSubgroup (Set.mem_singleton _)
        ![(⟨⁅a, b⁆, hab⟩ : K), (⟨⁅c, d⁆, hcd⟩ : K)]
    have hne : (⟨z, hz⟩ : Group.closedVerbalSubgroup K {FreeGroup.commutatorWord}) ≠ 1 := by
      intro h
      let sndPerm : G₁ →* Equiv.Perm (Fin 5) :=
        { toFun := fun p ↦ p.2
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hzK : z = 1 := congrArg Subtype.val h
      have hzG₁ : (z : G₁) = 1 := congrArg Subtype.val hzK
      have hcomm_eq : (z : G₁) = ⁅⁅a, b⁆, ⁅c, d⁆⁆ := by
        dsimp only [z]
        change K.subtype ⁅(⟨⁅a, b⁆, hab⟩ : K), (⟨⁅c, d⁆, hcd⟩ : K)⁆ = ⁅⁅a, b⁆, ⁅c, d⁆⁆
        rw [_root_.map_commutatorElement]
        rfl
      have hsnd : sndPerm (z : G₁) = 1 := by
        rw [hzG₁, _root_.map_one]
      rw [hcomm_eq, _root_.map_commutatorElement, _root_.map_commutatorElement,
        _root_.map_commutatorElement] at hsnd
      exact double_commutator_swap_fin_five_ne_one hsnd
    exact ⟨⟨⟨z, hz⟩, 1, hne⟩⟩
  exact ⟨hinf, hnc, hfc, hlt, hfin, hnt⟩

/-- Infinite, non-abelian positive witness for non-commutator power words: on
`G₂ = (ℕ → Multiplicative (ZMod 3)) × S₃` with exponent `n = 3`, `G₂` is infinite, non-abelian,
and FC-generated, `g ↦ g ^ 3` takes fewer than `𝔠` values, and both `(G₂^3)^3` and `G₂^(3^2)`
are finite and nontrivial. -/
theorem strongConciseness_nat_fun_zmodThree_prod_perm_fin_three_power :
    let S3 := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin 3)))
    let G₂ := (ℕ → Multiplicative (ZMod 3)) × ↥S3
    Infinite G₂ ∧ (∃ x y : G₂, x * y ≠ y * x) ∧ IsFCGenerated G₂ ∧
      #(Set.range (fun g : G₂ ↦ g ^ 3)) < 𝔠 ∧
      Finite ↥(Group.closedPowerSubgroup (Group.closedPowerSubgroup G₂ 3) 3) ∧
      Nontrivial ↥(Group.closedPowerSubgroup (Group.closedPowerSubgroup G₂ 3) 3) ∧
      Finite ↥(Group.closedPowerSubgroup G₂ (3 ^ 2)) ∧
      Nontrivial ↥(Group.closedPowerSubgroup G₂ (3 ^ 2)) := by
  intro S3 G₂
  obtain ⟨hinf, hfc⟩ :=
    isFCGenerated_nat_fun_zmod_three_prod_finite (FiniteGrp.of (Equiv.Perm (Fin 3)))
  have hnc : ∃ x y : G₂, x * y ≠ y * x := by
    refine ⟨(1, Equiv.swap 0 1), (1, Equiv.swap 1 2), fun h ↦ ?_⟩
    have h0 := Equiv.Perm.ext_iff.mp (congrArg Prod.snd h) 0
    revert h0
    decide
  have hlt : #(Set.range (fun g : G₂ ↦ g ^ 3)) < 𝔠 := by
    have hsub : Set.range (fun g : G₂ ↦ g ^ 3) ⊆
        Set.range (fun σ : Equiv.Perm (Fin 3) ↦ ((1, σ) : G₂)) := by
      rintro _ ⟨⟨f, σ⟩, rfl⟩
      refine ⟨σ ^ 3, Prod.ext (funext fun k ↦ ?_) rfl⟩
      have hzmod : ∀ z : ZMod 3, (3 : ℕ) • z = 0 := by decide
      have hk : (f k) ^ 3 = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one]
        exact hzmod (Multiplicative.toAdd (f k))
      exact hk.symm
    have hfin : (Set.range (fun σ : Equiv.Perm (Fin 3) ↦ ((1, σ) : G₂))).Finite :=
      Set.finite_range _
    exact (Cardinal.mk_lt_aleph0_iff.mpr (hfin.subset hsub).to_subtype).trans
      Cardinal.aleph0_lt_continuum
  have hfin1 : Finite ↥(Group.closedPowerSubgroup (Group.closedPowerSubgroup G₂ 3) 3) :=
    finite_second_closedPowerSubgroup_of_lt_continuum 3 hlt
  have hfin2 : Finite ↥(Group.closedPowerSubgroup G₂ (3 ^ 2)) :=
    finite_closedPowerSubgroup_sq_of_lt_continuum 3 hlt
  let x : G₂ := (1, Equiv.swap (0 : Fin 3) 1)
  have hx3 : x ^ 3 = x := by
    refine Prod.ext (funext fun _ ↦ ?_) ?_
    · change (1 : Multiplicative (ZMod 3)) ^ 3 = 1
      simp
    · change (Equiv.swap (0 : Fin 3) 1) ^ 3 = Equiv.swap 0 1
      decide
  have hx9 : x ^ (3 ^ 2) = x := by
    rw [sq, pow_mul, hx3, hx3]
  have hxne : x ≠ 1 := fun h ↦ by
    have h0 := Equiv.Perm.ext_iff.mp (congrArg Prod.snd h) 0
    revert h0
    decide
  have hxK : x ∈ Group.closedPowerSubgroup G₂ 3 :=
    hx3 ▸ Group.pow_mem_closedPowerSubgroup x 3
  let K₂ := Group.closedPowerSubgroup G₂ 3
  let xK : K₂ := ⟨x, hxK⟩
  have hxKK_eq : xK ^ 3 = xK := Subtype.ext hx3
  have hxKK : xK ∈ Group.closedPowerSubgroup K₂ 3 :=
    hxKK_eq ▸ Group.pow_mem_closedPowerSubgroup xK 3
  have hnt1 :
      Nontrivial ↥(Group.closedPowerSubgroup (Group.closedPowerSubgroup G₂ 3) 3) :=
    ⟨⟨⟨xK, hxKK⟩, 1, fun h ↦ hxne (congrArg Subtype.val (congrArg Subtype.val h))⟩⟩
  have hnt2 : Nontrivial ↥(Group.closedPowerSubgroup G₂ (3 ^ 2)) :=
    ⟨⟨⟨x, hx9 ▸ Group.pow_mem_closedPowerSubgroup x (3 ^ 2)⟩, 1, fun h ↦
      hxne (congrArg Subtype.val h)⟩⟩
  exact ⟨hinf, hnc, hfc, hlt, hfin1, hnt1, hfin2, hnt2⟩

/-- Sharpness witness showing the `< 𝔠` hypothesis cannot be dropped: on the infinite non-abelian
FC-generated profinite group `G₃ = ℕ → S₃` and `w = FreeGroup.exponentWord 3`, the value set has
cardinality `≥ 𝔠`, and both `w(G₃)` and `w(w(G₃))` are infinite. -/
theorem infinite_closedVerbalSubgroup_nat_fun_perm_fin_three :
    let S3 := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin 3)))
    let G₃ := ∀ _ : ℕ, ↥S3
    Infinite G₃ ∧ (∃ x y : G₃, x * y ≠ y * x) ∧ IsFCGenerated G₃ ∧
      𝔠 ≤ #(Set.range (FreeGroup.evalWord (FreeGroup.exponentWord 3) : (Fin 1 → G₃) → G₃)) ∧
      Infinite ↥(Group.closedVerbalSubgroup G₃ {FreeGroup.exponentWord 3}) ∧
      Infinite ↥(Group.closedVerbalSubgroup (Group.closedVerbalSubgroup G₃
        {FreeGroup.exponentWord 3}) {FreeGroup.exponentWord 3}) := by
  intro S3 G₃
  obtain ⟨hinf, hnc, hfc⟩ := isFCGenerated_nat_fun_perm_fin_three
  let s01 : ↥S3 := Equiv.swap (0 : Fin 3) 1
  let f : (ℕ → Bool) → G₃ := fun β k ↦ if β k then s01 else 1
  have hf_inj : Function.Injective f := fun β₁ β₂ h ↦ by
    funext k
    have hk := congrFun h k
    dsimp only [f] at hk
    by_cases h1 : β₁ k <;> by_cases h2 : β₂ k
    · exact h1.trans h2.symm
    · simp only [h1, ↓reduceIte, h2, Bool.false_eq_true] at hk
      exfalso
      have hk' : Equiv.swap (0 : Fin 3) 1 = 1 := hk
      have h0 := Equiv.Perm.ext_iff.mp hk' 0
      revert h0
      decide
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2] at hk
      exfalso
      have hk' : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := hk
      have h0 := Equiv.Perm.ext_iff.mp hk' 0
      revert h0
      decide
    · cases hb1 : β₁ k <;> cases hb2 : β₂ k <;> simp_all
  have hswap3 : s01 ^ 3 = s01 := by
    change (Equiv.swap (0 : Fin 3) 1) ^ 3 = Equiv.swap 0 1
    decide
  have hf_pow : ∀ β : ℕ → Bool, (f β) ^ 3 = f β := fun β ↦ by
    funext k
    change (f β k) ^ 3 = f β k
    dsimp only [f]
    split_ifs
    · exact hswap3
    · exact one_pow 3
  have hf_range :
      ∀ β : ℕ → Bool,
        f β ∈ Set.range (FreeGroup.evalWord (FreeGroup.exponentWord 3) : (Fin 1 → G₃) → G₃) :=
    fun β ↦ ⟨fun _ ↦ f β, by rw [FreeGroup.evalWord_exponentWord, hf_pow β]⟩
  have hcard :
      𝔠 ≤ #(Set.range (FreeGroup.evalWord (FreeGroup.exponentWord 3) : (Fin 1 → G₃) → G₃)) := by
    let emb : (ℕ → Bool) →
        Set.range (FreeGroup.evalWord (FreeGroup.exponentWord 3) : (Fin 1 → G₃) → G₃) :=
      fun β ↦ ⟨f β, hf_range β⟩
    have hemb : Function.Injective emb := fun β₁ β₂ h ↦ hf_inj (congrArg Subtype.val h)
    have hle : #(ℕ → Bool) ≤
        #(Set.range (FreeGroup.evalWord (FreeGroup.exponentWord 3) : (Fin 1 → G₃) → G₃)) :=
      Cardinal.mk_le_of_injective hemb
    have hmk : #(ℕ → Bool) = 𝔠 := by
      rw [← Cardinal.power_def Bool ℕ, Cardinal.mk_bool, Cardinal.mk_nat,
        Cardinal.two_power_aleph0]
    exact hmk ▸ hle
  have hf_mem :
      ∀ β : ℕ → Bool, f β ∈ Group.closedVerbalSubgroup G₃ {FreeGroup.exponentWord 3} := fun β ↦ by
    rw [← hf_pow β, ← FreeGroup.evalWord_exponentWord 3 (fun _ ↦ f β)]
    exact Group.evalWord_mem_closedVerbalSubgroup (Set.mem_singleton _) (fun _ ↦ f β)
  let K := Group.closedVerbalSubgroup G₃ {FreeGroup.exponentWord 3}
  have hKinf : Infinite ↥K :=
    Infinite.of_injective (fun β : ℕ → Bool ↦ (⟨f β, hf_mem β⟩ : K)) fun β₁ β₂ h ↦
      hf_inj (congrArg Subtype.val h)
  have hf_mem2 :
      ∀ β : ℕ → Bool,
        (⟨f β, hf_mem β⟩ : K) ∈ Group.closedVerbalSubgroup K {FreeGroup.exponentWord 3} :=
    fun β ↦ by
      have hpowK : (⟨f β, hf_mem β⟩ : K) ^ 3 = ⟨f β, hf_mem β⟩ := Subtype.ext (hf_pow β)
      rw [← hpowK, ← FreeGroup.evalWord_exponentWord 3 (fun _ ↦ (⟨f β, hf_mem β⟩ : K))]
      exact Group.evalWord_mem_closedVerbalSubgroup (Set.mem_singleton _) _
  have hKKinf : Infinite ↥(Group.closedVerbalSubgroup K {FreeGroup.exponentWord 3}) :=
    Infinite.of_injective (fun β : ℕ → Bool ↦ (⟨⟨f β, hf_mem β⟩, hf_mem2 β⟩ :
        Group.closedVerbalSubgroup K {FreeGroup.exponentWord 3})) fun β₁ β₂ h ↦
      hf_inj (congrArg Subtype.val (congrArg Subtype.val h))
  exact ⟨hinf, hnc, hfc, hcard, hKinf, hKKinf⟩

end Witnesses

end ProfiniteGrp
