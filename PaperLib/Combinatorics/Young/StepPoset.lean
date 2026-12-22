module

public import PaperLib.Combinatorics.Young.CorePartition
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Algebra.Group.Submonoid.Membership
import TauCeti.Data.Fin.StrictAnti

/-!
# Anderson's Step-Complement Poset and Multi-Core Divisor Reduction

This module develops the poset structure on Anderson's step-complement set $P_A$, additive-closure
and divisor-reduction invariance for simultaneous $A$-cores, exact row reconstruction from strictly
decreasing $\beta$-sets, and the graded equivalence between simultaneous $A$-core integer
partitions and Young diagrams:

1. **Anderson's step-complement poset `YoungDiagram.StepPoset`**: equips
   $P_A = \mathbb{N}_{>0} \setminus \langle A \rangle_+$ with the partial order
   $x \le_A y \iff x \le y \;\wedge\; y - x \in \langle A \rangle_+$, characterizes covering
   relations via single positive generator steps `YoungDiagram.StepPosetStep`, relates finite
   lower sets to `YoungDiagram.IsStepOrderIdeal` and (when $P_A$ is finite) to
   `LowerSet (StepPoset A)`, and exhibits separating witnesses.
2. **Additive closure, interval generators, and divisor reduction**: proves unconditional
   invariance of $P_A$, `IsStepOrderIdeal`, `YoungDiagram.IsMultiCore`, and
   `Nat.Partition.IsMultiCore` under passing to `AddSubmonoid.closure A`, establishes insertion
   reduction for multiples ($t \mid s$), and gives closed-form membership characterizations for
   interval step sets $\mathrm{Icc}\; a\; b$ (with finiteness for $1 \le a < b$) and pairs
   $\{s, t\}$.
3. **Exact decreasing $\beta$-set reconstruction and partition–diagram multi-core equivalence**:
   computes `YoungDiagram.betaDescElem`, row lengths, first-column length, $\beta$-set, and cell
   count of `YoungDiagram.ofBetaSet (Finset.univ.image f)` for any strictly antitone sequence
   $f : \mathrm{Fin}\; m \to \mathbb{N}$, constructs the graded equivalence
   `Nat.Partition.multiCoreEquiv`, and transfers the $\beta$-set size formula to `Nat.Partition`.

## Main declarations

- `YoungDiagram.StepPoset`, `YoungDiagram.StepPoset.instPartialOrderStepPoset`,
  `YoungDiagram.stepPoset_le_iff`, `YoungDiagram.stepPoset_lt_iff`,
  `YoungDiagram.stepPoset_le_iff_exists_add`: step-complement poset and order characterizations.
- `YoungDiagram.StepPosetStep`, `YoungDiagram.stepPoset_le_iff_reflTransGen`,
  `YoungDiagram.covBy_imp_stepPosetStep`, `YoungDiagram.exists_stepPosetStep_not_covBy`: generator
  steps, reflexive-transitive closure equivalence, and covering necessity.
- `YoungDiagram.isStepOrderIdeal_iff_isLowerSet`, `YoungDiagram.stepOrderIdealEquivLowerSet`,
  `YoungDiagram.nonempty_fintype_stepPoset`, `YoungDiagram.stepPosetEquivOfFinite`,
  `YoungDiagram.lowerSetEquivStepOrderIdeal`, `YoungDiagram.multiCoreEquivLowerSet`: lower-set
  correspondences and finite-$P_A$ equivalences.
- `YoungDiagram.stepComplementSet_closure`, `YoungDiagram.isStepOrderIdeal_closure_iff`,
  `YoungDiagram.isMultiCore_closure_iff`, `Nat.Partition.isMultiCore_closure_iff`,
  `YoungDiagram.isMultiCore_insert_iff_of_dvd`, `Nat.Partition.isMultiCore_insert_iff_of_dvd`:
  additive-closure invariance and multi-core divisor reduction.
- `YoungDiagram.mem_closure_Icc_iff`, `YoungDiagram.mem_stepComplementSet_Icc_iff`,
  `YoungDiagram.finite_stepComplementSet_Icc`, `YoungDiagram.mem_stepComplementSet_pair_iff`:
  interval and pair step-complement characterizations.
- `YoungDiagram.betaDescElem_image_univ`, `YoungDiagram.rowLen_ofBetaSet_image_univ`,
  `YoungDiagram.card_ofBetaSet_image_univ`, `Nat.Partition.multiCoreEquiv`,
  `Nat.Partition.card_eq_sum_betaSet_sub_choose_two`: decreasing $\beta$-set reconstruction and
  graded partition–diagram multi-core equivalence.
-/

@[expose] public section

open scoped BigOperators

namespace YoungDiagram

/-! ### Anderson's step-complement poset -/

/-- Elements of **Anderson's step-complement poset**
$P_A = \mathbb{N}_{>0} \setminus \langle A \rangle_+$ associated with a step set
$A \subseteq \mathbb{N}$. -/
@[ext]
structure StepPoset (A : Set ℕ) : Type where
  mk ::
  /-- Underlying positive natural number. -/
  val : ℕ
  /-- Membership proof in `YoungDiagram.stepComplementSet A`. -/
  mem : val ∈ stepComplementSet A

namespace StepPoset

/-- Extracting the underlying natural number from `StepPoset.mk`. -/
@[simp]
theorem val_mk (A : Set ℕ) (n : ℕ) (hn : n ∈ stepComplementSet A) :
    (StepPoset.mk n hn).val = n :=
  rfl

/-- Every element of `YoungDiagram.StepPoset` is strictly positive. -/
theorem pos {A : Set ℕ} (x : StepPoset A) : 0 < x.val :=
  pos_of_mem_stepComplementSet x.mem

/-- No element of `YoungDiagram.StepPoset` lies in the additive closure of $A$. -/
theorem notMem_closure {A : Set ℕ} (x : StepPoset A) : x.val ∉ AddSubmonoid.closure A :=
  (mem_stepComplementSet_iff.mp x.mem).2

/-- The projection `StepPoset.val` to $\mathbb{N}$ is injective. -/
theorem val_injective (A : Set ℕ) : Function.Injective (StepPoset.val : StepPoset A → ℕ) :=
  fun _ _ h ↦ StepPoset.ext h

/-- Equality on `YoungDiagram.StepPoset` is decidable via comparison in $\mathbb{N}$. -/
instance instDecidableEqStepPoset (A : Set ℕ) : DecidableEq (StepPoset A) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) StepPoset.ext_iff.symm

end StepPoset

private theorem sub_mem_stepComplementSet_of_mem_closure {A : Set ℕ} {y c : ℕ}
    (hy : y ∈ stepComplementSet A) (hc : c ∈ AddSubmonoid.closure A) (hlt : c < y) :
    y - c ∈ stepComplementSet A := by
  refine mem_stepComplementSet_iff.mpr ⟨by omega, fun hmem ↦ ?_⟩
  have hadd := add_mem hmem hc
  rw [Nat.sub_add_cancel hlt.le] at hadd
  exact (mem_stepComplementSet_iff.mp hy).2 hadd

/-- Anderson's partial order on `YoungDiagram.StepPoset`: $x \le_A y$ if and only if
$x \le y$ in $\mathbb{N}$ and $y - x \in \langle A \rangle_+$. -/
instance StepPoset.instPartialOrderStepPoset (A : Set ℕ) : PartialOrder (StepPoset A) where
  le x y := x.val ≤ y.val ∧ y.val - x.val ∈ AddSubmonoid.closure A
  lt x y := x.val < y.val ∧ y.val - x.val ∈ AddSubmonoid.closure A
  le_refl x := ⟨le_rfl, by simp⟩
  le_trans x y z hxy hyz := by
    refine ⟨hxy.1.trans hyz.1, ?_⟩
    have hsplit : z.val - x.val = (z.val - y.val) + (y.val - x.val) := by omega
    rw [hsplit]
    exact add_mem hyz.2 hxy.2
  lt_iff_le_not_ge x y := by
    refine ⟨fun h ↦ ⟨⟨h.1.le, h.2⟩, fun hyx ↦ h.1.not_ge hyx.1⟩, fun ⟨hxy, hyx⟩ ↦ ?_⟩
    exact ⟨lt_of_le_of_ne hxy.1 fun heq ↦ hyx ⟨heq.ge, by simp [heq]⟩, hxy.2⟩
  le_antisymm x y hxy hyx := StepPoset.ext (le_antisymm hxy.1 hyx.1)

/-- Order characterization for `YoungDiagram.StepPoset`. -/
@[simp, grind =]
theorem stepPoset_le_iff {A : Set ℕ} {x y : StepPoset A} :
    x ≤ y ↔ x.val ≤ y.val ∧ y.val - x.val ∈ AddSubmonoid.closure A :=
  Iff.rfl

/-- Strict order characterization for `YoungDiagram.StepPoset`. -/
@[simp, grind =]
theorem stepPoset_lt_iff {A : Set ℕ} {x y : StepPoset A} :
    x < y ↔ x.val < y.val ∧ y.val - x.val ∈ AddSubmonoid.closure A :=
  Iff.rfl

/-- Additive characterization of `≤` in `YoungDiagram.StepPoset`: $x \le y$ iff
$y.\mathrm{val} = x.\mathrm{val} + c$ for some $c \in \langle A \rangle_+$. -/
theorem stepPoset_le_iff_exists_add {A : Set ℕ} {x y : StepPoset A} :
    x ≤ y ↔ ∃ c ∈ AddSubmonoid.closure A, y.val = x.val + c := by
  refine ⟨fun h ↦ ⟨y.val - x.val, h.2, (Nat.add_sub_cancel' h.1).symm⟩, ?_⟩
  rintro ⟨c, hc, hval⟩
  exact stepPoset_le_iff.mpr ⟨by omega, by simpa [hval] using hc⟩

/-- Monotonicity of `StepPoset.val` with respect to `≤`. -/
theorem val_le_of_le {A : Set ℕ} {x y : StepPoset A} (h : x ≤ y) : x.val ≤ y.val :=
  h.1

/-- Strict monotonicity of `StepPoset.val` with respect to `<`. -/
theorem val_lt_of_lt {A : Set ℕ} {x y : StepPoset A} (h : x < y) : x.val < y.val :=
  h.1

/-- A **single positive generator step** in `YoungDiagram.StepPoset` at $A$: $y$ is obtained from
$x$ by adding a positive generator $a \in A$. -/
def StepPosetStep (A : Set ℕ) (x y : StepPoset A) : Prop :=
  ∃ a ∈ A, 0 < a ∧ y.val = x.val + a

/-- Definitional characterization of `YoungDiagram.StepPosetStep`. -/
theorem stepPosetStep_def (A : Set ℕ) (x y : StepPoset A) :
    StepPosetStep A x y ↔ ∃ a ∈ A, 0 < a ∧ y.val = x.val + a :=
  Iff.rfl

/-- Characterization of `YoungDiagram.StepPosetStep` as adding a positive generator $a \in A$. -/
@[simp, grind =]
theorem stepPosetStep_iff {A : Set ℕ} {x y : StepPoset A} :
    StepPosetStep A x y ↔ ∃ a ∈ A, 0 < a ∧ y.val = x.val + a :=
  Iff.rfl

/-- Every single positive generator step yields a strict inequality `x < y`. -/
theorem StepPosetStep.lt {A : Set ℕ} {x y : StepPoset A} (h : StepPosetStep A x y) : x < y := by
  rcases h with ⟨a, ha, hapos, hy⟩
  exact stepPoset_lt_iff.mpr ⟨by omega, by simpa [hy] using AddSubmonoid.subset_closure ha⟩

private theorem reflTransGen_stepPosetStep_of_closure {A : Set ℕ} :
    ∀ c ∈ AddSubmonoid.closure A, ∀ x y : StepPoset A, y.val = x.val + c →
      Relation.ReflTransGen (StepPosetStep A) x y := by
  intro c hc
  induction hc using AddSubmonoid.closure_induction with
  | mem a ha =>
    intro x y hy
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · exact (StepPoset.ext (by omega) : x = y) ▸ Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨a, ha, hapos, hy⟩
  | zero => intro x y hy; exact (StepPoset.ext (by omega) : x = y) ▸ Relation.ReflTransGen.refl
  | add c₁ c₂ _ hc₂ ih₁ ih₂ =>
    intro x y hy
    have hzmem : x.val + c₁ ∈ stepComplementSet A := by
      have hsub := sub_mem_stepComplementSet_of_mem_closure y.mem hc₂ (by have := x.pos; omega)
      have heq : y.val - c₂ = x.val + c₁ := by omega
      rwa [heq] at hsub
    let z : StepPoset A := ⟨x.val + c₁, hzmem⟩
    exact (ih₁ x z rfl).trans (ih₂ z y (by dsimp [z]; omega))

/-- The partial order on `YoungDiagram.StepPoset` coincides with the reflexive-transitive closure
of `YoungDiagram.StepPosetStep`. -/
theorem stepPoset_le_iff_reflTransGen {A : Set ℕ} {x y : StepPoset A} :
    x ≤ y ↔ Relation.ReflTransGen (StepPosetStep A) x y := by
  refine ⟨fun h ↦ reflTransGen_stepPosetStep_of_closure (y.val - x.val) h.2 x y
      (by have := h.1; omega), fun h ↦ ?_⟩
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.lt.le

private theorem covBy_imp_stepPosetStep_aux {A : Set ℕ} :
    ∀ c ∈ AddSubmonoid.closure A, ∀ x y : StepPoset A, 0 < c → y.val = x.val + c → x ⋖ y →
      StepPosetStep A x y := by
  intro c hc
  induction hc using AddSubmonoid.closure_induction with
  | mem a ha => intro _ _ hcpos hy _; exact ⟨a, ha, hcpos, hy⟩
  | zero => intro _ _ hcpos _ _; omega
  | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
    intro x y hcpos hy hcov
    rcases Nat.eq_zero_or_pos c₁ with rfl | hc₁pos
    · exact ih₂ x y (by omega) (by omega) hcov
    · rcases Nat.eq_zero_or_pos c₂ with rfl | hc₂pos
      · exact ih₁ x y hc₁pos (by omega) hcov
      · have hzmem : x.val + c₁ ∈ stepComplementSet A := by
          have hsub := sub_mem_stepComplementSet_of_mem_closure y.mem hc₂ (by have := x.pos; omega)
          have heq : y.val - c₂ = x.val + c₁ := by omega
          rwa [heq] at hsub
        let z : StepPoset A := ⟨x.val + c₁, hzmem⟩
        have hxz : x < z :=
          stepPoset_lt_iff.mpr ⟨by dsimp [z]; omega, by simpa [z] using hc₁⟩
        have hzy : z < y := stepPoset_lt_iff.mpr ⟨by dsimp [z]; omega, by
          have heq : y.val - z.val = c₂ := by dsimp [z]; omega
          rwa [heq]⟩
        exact False.elim (hcov.2 hxz hzy)

/-- Every covering relation $x \lessdot y$ in `YoungDiagram.StepPoset` is given by a single
positive generator step `YoungDiagram.StepPosetStep`. -/
theorem covBy_imp_stepPosetStep {A : Set ℕ} {x y : StepPoset A} (hcov : x ⋖ y) :
    StepPosetStep A x y :=
  covBy_imp_stepPosetStep_aux (y.val - x.val) hcov.lt.2 x y (by have := hcov.lt.1; omega)
    (by have := hcov.lt.1; omega) hcov

/-- A finite set $B \subset \mathbb{N}$ is a step order ideal of $P_A$ if and only if
$B \subseteq P_A$ and its pullback to `YoungDiagram.StepPoset` is a lower set. -/
theorem isStepOrderIdeal_iff_isLowerSet {A : Set ℕ} {B : Finset ℕ} :
    IsStepOrderIdeal A B ↔
      (↑B : Set ℕ) ⊆ stepComplementSet A ∧
        IsLowerSet (StepPoset.val (A := A) ⁻¹' (B : Set ℕ)) := by
  rw [isStepOrderIdeal_iff]
  refine and_congr_right fun hsub ↦ ⟨fun hclosed y x hle hy ↦ ?_, fun hlow y hy a ha hlt ↦ ?_⟩
  · have hrt := stepPoset_le_iff_reflTransGen.mp hle
    clear hle
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact hy
    | @head u v huv _ ih =>
      rcases huv with ⟨a, ha, _, hv⟩
      have hupos := u.pos
      have hau : u.val = v.val - a := by omega
      have ha_lt : a < v.val := by omega
      rw [Set.mem_preimage, Finset.mem_coe, hau]
      exact hclosed v.val ih a ha ha_lt
  · have hymem := hsub hy
    let x : StepPoset A := ⟨y - a, sub_mem_stepComplementSet hymem ha hlt⟩
    let y' : StepPoset A := ⟨y, hymem⟩
    have hxy : x ≤ y' := stepPoset_le_iff.mpr ⟨by dsimp [x, y']; omega, by
      have heq : y'.val - x.val = a := by dsimp [x, y']; omega
      rw [heq]
      exact AddSubmonoid.subset_closure ha⟩
    exact hlow hxy hy

/-- A finite subset $I \subseteq \mathrm{StepPoset}\; A$ is a lower set if and only if its
$\mathbb{N}$-image is a step order ideal of $P_A$. -/
theorem isLowerSet_coe_iff_isStepOrderIdeal_image {A : Set ℕ} {I : Finset (StepPoset A)} :
    IsLowerSet (I : Set (StepPoset A)) ↔ IsStepOrderIdeal A (I.image StepPoset.val) := by
  rw [isStepOrderIdeal_iff_isLowerSet]
  have himg_pre :
      StepPoset.val (A := A) ⁻¹' (↑(I.image StepPoset.val) : Set ℕ) = (I : Set (StepPoset A)) := by
    ext x
    simp [(StepPoset.val_injective A).eq_iff]
  have hsub : (↑(I.image StepPoset.val) : Set ℕ) ⊆ stepComplementSet A := by
    intro n hn
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hn) with ⟨x, _, rfl⟩
    exact x.mem
  rw [himg_pre]
  exact ⟨fun h ↦ ⟨hsub, h⟩, fun h ↦ h.2⟩

/-- Canonical bijection between finite step order ideals of $P_A$ and finite lower sets of
`YoungDiagram.StepPoset` at $A$. -/
noncomputable def stepOrderIdealEquivLowerSet (A : Set ℕ) :
    {B : Finset ℕ // IsStepOrderIdeal A B} ≃
      {I : Finset (StepPoset A) // IsLowerSet (I : Set (StepPoset A))} where
  toFun B :=
    ⟨B.val.preimage StepPoset.val (StepPoset.val_injective A).injOn, by
      rw [Finset.coe_preimage]
      exact (isStepOrderIdeal_iff_isLowerSet.mp B.property).2⟩
  invFun I :=
    ⟨I.val.image StepPoset.val, isLowerSet_coe_iff_isStepOrderIdeal_image.mp I.property⟩
  left_inv B := Subtype.ext <| by
    ext n
    simp only [Finset.mem_image, Finset.mem_preimage]
    exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx,
      fun hn ↦ ⟨⟨n, (isStepOrderIdeal_iff.mp B.property).1 hn⟩, hn, rfl⟩⟩
  right_inv I := Subtype.ext <| by
    ext x
    simp [(StepPoset.val_injective A).eq_iff]

/-- Forward evaluation of `YoungDiagram.stepOrderIdealEquivLowerSet`. -/
@[simp, grind =]
theorem stepOrderIdealEquivLowerSet_apply (A : Set ℕ)
    (B : {B : Finset ℕ // IsStepOrderIdeal A B}) :
    (stepOrderIdealEquivLowerSet A B : Finset (StepPoset A)) =
      B.val.preimage StepPoset.val (StepPoset.val_injective A).injOn :=
  rfl

/-- Inverse evaluation of `YoungDiagram.stepOrderIdealEquivLowerSet`. -/
@[simp, grind =]
theorem stepOrderIdealEquivLowerSet_symm_apply (A : Set ℕ)
    (I : {I : Finset (StepPoset A) // IsLowerSet (I : Set (StepPoset A))}) :
    ((stepOrderIdealEquivLowerSet A).symm I : Finset ℕ) = I.val.image StepPoset.val :=
  rfl

/-- When $P_A$ is finite, `YoungDiagram.StepPoset` at $A$ is a finite type. -/
theorem finite_stepPoset {A : Set ℕ} (hfin : (stepComplementSet A).Finite) :
    Finite (StepPoset A) :=
  have := hfin.to_subtype
  Finite.of_injective (fun x : StepPoset A ↦ (⟨x.val, x.mem⟩ : stepComplementSet A))
    fun _ _ h ↦ StepPoset.ext (Subtype.ext_iff.mp h)

/-- When $P_A$ is finite, `YoungDiagram.StepPoset` at $A$ admits a `Fintype` structure. -/
theorem nonempty_fintype_stepPoset {A : Set ℕ} (hfin : (stepComplementSet A).Finite) :
    Nonempty (Fintype (StepPoset A)) :=
  let _ := finite_stepPoset hfin
  ⟨Fintype.ofFinite (StepPoset A)⟩

/-- When $P_A$ is finite, `YoungDiagram.StepPoset` at $A$ is equivalent to `hfin.toFinset`. -/
noncomputable def stepPosetEquivOfFinite {A : Set ℕ} (hfin : (stepComplementSet A).Finite) :
    StepPoset A ≃ hfin.toFinset where
  toFun x := ⟨x.val, hfin.mem_toFinset.mpr x.mem⟩
  invFun x := ⟨x.val, hfin.mem_toFinset.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `YoungDiagram.stepPosetEquivOfFinite`. -/
@[simp, grind =]
theorem stepPosetEquivOfFinite_apply {A : Set ℕ} (hfin : (stepComplementSet A).Finite)
    (x : StepPoset A) :
    (stepPosetEquivOfFinite hfin x : ℕ) = x.val :=
  rfl

/-- Inverse evaluation of `YoungDiagram.stepPosetEquivOfFinite`. -/
@[simp, grind =]
theorem stepPosetEquivOfFinite_symm_apply {A : Set ℕ} (hfin : (stepComplementSet A).Finite)
    (x : hfin.toFinset) :
    ((stepPosetEquivOfFinite hfin).symm x).val = x.val :=
  rfl

/-- When $P_A$ is finite, arbitrary lower sets in `YoungDiagram.StepPoset` at $A$ correspond
bijectively to finite step order ideals of $P_A$. -/
noncomputable def lowerSetEquivStepOrderIdeal {A : Set ℕ} (hfin : (stepComplementSet A).Finite) :
    LowerSet (StepPoset A) ≃ {B : Finset ℕ // IsStepOrderIdeal A B} where
  toFun L :=
    have := finite_stepPoset hfin
    (stepOrderIdealEquivLowerSet A).symm ⟨(Set.toFinite (L : Set (StepPoset A))).toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact L.lower⟩
  invFun B :=
    ⟨((stepOrderIdealEquivLowerSet A B).val : Set (StepPoset A)),
      (stepOrderIdealEquivLowerSet A B).property⟩
  left_inv L := by ext x; simp
  right_inv B := by
    ext n
    simp only [stepOrderIdealEquivLowerSet_symm_apply, stepOrderIdealEquivLowerSet_apply,
      Finset.mem_image, Set.Finite.mem_toFinset, SetLike.mem_coe, LowerSet.mem_mk,
      Finset.mem_preimage]
    exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx,
      fun hn ↦ ⟨⟨n, (isStepOrderIdeal_iff.mp B.property).1 hn⟩, hn, rfl⟩⟩

/-- Membership characterization for `YoungDiagram.lowerSetEquivStepOrderIdeal`. -/
@[simp, grind =]
theorem lowerSetEquivStepOrderIdeal_apply {A : Set ℕ} (hfin : (stepComplementSet A).Finite)
    (L : LowerSet (StepPoset A)) (n : ℕ) :
    n ∈ (lowerSetEquivStepOrderIdeal hfin L).val ↔ ∃ x ∈ L, x.val = n := by
  simp [lowerSetEquivStepOrderIdeal]

/-- Membership characterization for the inverse of `YoungDiagram.lowerSetEquivStepOrderIdeal`. -/
@[simp, grind =]
theorem lowerSetEquivStepOrderIdeal_symm_apply {A : Set ℕ} (hfin : (stepComplementSet A).Finite)
    (B : {B : Finset ℕ // IsStepOrderIdeal A B}) (x : StepPoset A) :
    x ∈ (lowerSetEquivStepOrderIdeal hfin).symm B ↔ x.val ∈ B.val := by
  simp [lowerSetEquivStepOrderIdeal]

/-- When $P_A$ is finite, simultaneous $A$-core Young diagrams correspond bijectively to
`LowerSet (StepPoset A)`. -/
noncomputable def multiCoreEquivLowerSet {A : Set ℕ} (hfin : (stepComplementSet A).Finite) :
    {μ : YoungDiagram // μ.IsMultiCore A} ≃ LowerSet (StepPoset A) :=
  (multiCoreEquivStepOrderIdeal A).trans (lowerSetEquivStepOrderIdeal hfin).symm

/-- Membership characterization for `YoungDiagram.multiCoreEquivLowerSet`:
$x \in \mathrm{multiCoreEquivLowerSet}\; h_{\mathrm{fin}}\; \mu$ iff $x.\mathrm{val} \in
\beta(\mu)$. -/
@[simp, grind =]
theorem multiCoreEquivLowerSet_apply {A : Set ℕ} (hfin : (stepComplementSet A).Finite)
    (μ : {μ : YoungDiagram // μ.IsMultiCore A}) (x : StepPoset A) :
    x ∈ multiCoreEquivLowerSet hfin μ ↔ x.val ∈ μ.val.betaSet := by
  simp [multiCoreEquivLowerSet]

/-- Inverse evaluation of `YoungDiagram.multiCoreEquivLowerSet` via `YoungDiagram.ofBetaSet`. -/
@[simp, grind =]
theorem multiCoreEquivLowerSet_symm_apply {A : Set ℕ} (hfin : (stepComplementSet A).Finite)
    (L : LowerSet (StepPoset A)) :
    ((multiCoreEquivLowerSet hfin).symm L : YoungDiagram) =
      ofBetaSet (lowerSetEquivStepOrderIdeal hfin L).val :=
  rfl

/-- When $P_A$ is finite, there are only finitely many simultaneous $A$-core Young diagrams. -/
theorem finite_isMultiCore_of_finite_stepComplementSet {A : Set ℕ}
    (hfin : (stepComplementSet A).Finite) :
    Finite {μ : YoungDiagram // μ.IsMultiCore A} :=
  have := finite_stepPoset hfin
  have : Finite (LowerSet (StepPoset A)) :=
    Finite.of_injective ((↑) : LowerSet (StepPoset A) → Set (StepPoset A)) SetLike.coe_injective
  Finite.of_equiv _ (multiCoreEquivLowerSet hfin).symm

/-! ### Positive, negative, and cover-sharpness witnesses for `StepPoset` -/

/-- For $A = \{2, 3\}$, the step-complement set $P_{\{2, 3\}}$ is the singleton $\{1\}$. -/
theorem mem_stepComplementSet_two_three_iff {m : ℕ} :
    m ∈ stepComplementSet ({2, 3} : Set ℕ) ↔ m = 1 := by
  rw [mem_stepComplementSet_iff, AddSubmonoid.mem_closure_pair]
  simp only [smul_eq_mul]
  refine ⟨fun ⟨hm, hnot⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by decide, fun ⟨a, b, hab⟩ ↦ by omega⟩⟩
  by_contra hne
  rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
  · exact hnot ⟨m / 2, 0, by omega⟩
  · exact hnot ⟨(m - 3) / 2, 1, by omega⟩

/-- Witness: `YoungDiagram.StepPoset` at $\{2, 3\}$ is a `Subsingleton`. -/
theorem subsingleton_stepPoset_two_three : Subsingleton (StepPoset ({2, 3} : Set ℕ)) :=
  ⟨fun x y ↦ StepPoset.ext (by
    rw [mem_stepComplementSet_two_three_iff.mp x.mem,
      mem_stepComplementSet_two_three_iff.mp y.mem])⟩

/-- Explicit characterization of $P_{\{3, 5\}}$: $P_{\{3, 5\}} = \{1, 2, 4, 7\}$. -/
theorem mem_stepComplementSet_three_five_iff {m : ℕ} :
    m ∈ stepComplementSet ({3, 5} : Set ℕ) ↔ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 := by
  rw [mem_stepComplementSet_iff, AddSubmonoid.mem_closure_pair]
  simp only [smul_eq_mul]
  refine ⟨fun ⟨hm, hnot⟩ ↦ ?_, fun h ↦ ⟨by omega, fun ⟨a, b, hab⟩ ↦ by omega⟩⟩
  by_contra hne
  rcases lt_trichotomy m 8 with hm8 | rfl | hm8
  · have hcases : m = 3 ∨ m = 5 ∨ m = 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hnot ⟨1, 0, rfl⟩
    · exact hnot ⟨0, 1, rfl⟩
    · exact hnot ⟨2, 0, rfl⟩
  · exact hnot ⟨1, 1, rfl⟩
  · have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact hnot ⟨m / 3, 0, by omega⟩
    · exact hnot ⟨(m - 10) / 3, 2, by omega⟩
    · exact hnot ⟨(m - 5) / 3, 1, by omega⟩

/-- Witness: `YoungDiagram.StepPoset` at $\{3, 5\}$ is `Nontrivial`. -/
theorem nontrivial_stepPoset_three_five : Nontrivial (StepPoset ({3, 5} : Set ℕ)) :=
  ⟨⟨⟨1, mem_stepComplementSet_three_five_iff.mpr (by omega)⟩,
    ⟨2, mem_stepComplementSet_three_five_iff.mpr (by omega)⟩,
    fun h ↦ by simp [StepPoset.ext_iff] at h⟩⟩

/-- Positive order witness in `StepPoset {3, 5}`: $\langle 1 \rangle \le \langle 4 \rangle$. -/
theorem one_le_four_stepPoset_three_five
    (h1 : (1 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ))
    (h4 : (4 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ)) :
    (⟨1, h1⟩ : StepPoset ({3, 5} : Set ℕ)) ≤ ⟨4, h4⟩ := by
  rw [stepPoset_le_iff]
  exact ⟨by dsimp; omega,
    by simpa using AddSubmonoid.subset_closure (by simp : (3 : ℕ) ∈ ({3, 5} : Set ℕ))⟩

/-- Negative order witness in `StepPoset {3, 5}`: $\neg (\langle 2 \rangle \le \langle 1 \rangle)$.
-/
theorem not_two_le_one_stepPoset_three_five
    (h2 : (2 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ))
    (h1 : (1 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ)) :
    ¬ ((⟨2, h2⟩ : StepPoset ({3, 5} : Set ℕ)) ≤ ⟨1, h1⟩) := by
  intro h
  have hle := val_le_of_le h
  dsimp only at hle
  omega

/-- Positive lower-set witness: $\{\langle 1 \rangle, \langle 4 \rangle\}$ is a lower set in
`StepPoset {3, 5}`. -/
theorem isLowerSet_three_five_pair_one_four
    (h1 : (1 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ))
    (h4 : (4 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ)) :
    IsLowerSet (({⟨1, h1⟩, ⟨4, h4⟩} : Finset (StepPoset ({3, 5} : Set ℕ))) :
      Set (StepPoset ({3, 5} : Set ℕ))) := by
  rw [isLowerSet_coe_iff_isStepOrderIdeal_image, isStepOrderIdeal_iff]
  simp only [Finset.image_insert, Finset.image_singleton]
  refine ⟨fun x hx ↦ ?_, fun y hy a ha hlt ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_stepComplementSet_three_five_iff]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    omega

/-- Negative lower-set witness: $\{\langle 4 \rangle\}$ is not a lower set in `StepPoset {3, 5}`. -/
theorem not_isLowerSet_three_five_singleton_four
    (h4 : (4 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ)) :
    ¬ IsLowerSet (({⟨4, h4⟩} : Finset (StepPoset ({3, 5} : Set ℕ))) :
      Set (StepPoset ({3, 5} : Set ℕ))) := by
  intro h
  have h1 : (1 : ℕ) ∈ stepComplementSet ({3, 5} : Set ℕ) :=
    mem_stepComplementSet_three_five_iff.mpr (by omega)
  have hmem := h (one_le_four_stepPoset_three_five h1 h4) (by simp)
  simp [StepPoset.ext_iff] at hmem

/-- Counterexample showing the converse to `YoungDiagram.covBy_imp_stepPosetStep` fails in general:
for $A = \{2, 4\}$, $\langle 1 \rangle \to \langle 5 \rangle$ is a generator step of size $4$,
yet $\langle 1 \rangle < \langle 3 \rangle < \langle 5 \rangle$. -/
theorem exists_stepPosetStep_not_covBy :
    ∃ (x y : StepPoset ({2, 4} : Set ℕ)), StepPosetStep ({2, 4} : Set ℕ) x y ∧ ¬ (x ⋖ y) := by
  have hnot : ∀ m : ℕ, m % 2 = 1 → m ∈ stepComplementSet ({2, 4} : Set ℕ) := by
    intro m hm
    refine mem_stepComplementSet_iff.mpr ⟨by omega, fun hcl ↦ ?_⟩
    rw [AddSubmonoid.mem_closure_pair] at hcl
    rcases hcl with ⟨a, b, hab⟩
    simp only [smul_eq_mul] at hab
    omega
  let x : StepPoset ({2, 4} : Set ℕ) := ⟨1, hnot 1 (by decide)⟩
  let z : StepPoset ({2, 4} : Set ℕ) := ⟨3, hnot 3 (by decide)⟩
  let y : StepPoset ({2, 4} : Set ℕ) := ⟨5, hnot 5 (by decide)⟩
  refine ⟨x, y, ⟨4, by simp, by decide, rfl⟩, fun hcov ↦ ?_⟩
  have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 4} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp : (2 : ℕ) ∈ ({2, 4} : Set ℕ))
  have hxz : x < z := stepPoset_lt_iff.mpr ⟨by dsimp [x, z]; omega, by simpa [x, z] using h2⟩
  have hzy : z < y := stepPoset_lt_iff.mpr ⟨by dsimp [z, y]; omega, by simpa [z, y] using h2⟩
  exact hcov.2 hxz hzy

/-! ### Additive closure, interval generators, and multi-core divisor reduction -/

/-- Antitonicity of `YoungDiagram.stepComplementSet`: enlarging $A$ shrinks $P_A$. -/
theorem stepComplementSet_anti {A₁ A₂ : Set ℕ} (h : A₁ ⊆ A₂) :
    stepComplementSet A₂ ⊆ stepComplementSet A₁ :=
  fun _ hm ↦ mem_stepComplementSet_iff.mpr
    ⟨(mem_stepComplementSet_iff.mp hm).1, fun hcl ↦
      (mem_stepComplementSet_iff.mp hm).2 (AddSubmonoid.closure_mono h hcl)⟩

/-- Subset monotonicity of `YoungDiagram.IsMultiCore`: if $A_1 \subseteq A_2$, every simultaneous
$A_2$-core is a simultaneous $A_1$-core. -/
theorem isMultiCore_of_subset {A₁ A₂ : Set ℕ} (h : A₁ ⊆ A₂) {μ : YoungDiagram}
    (hμ : μ.IsMultiCore A₂) : μ.IsMultiCore A₁ :=
  fun t ht ↦ hμ t (h ht)

/-- Replacing a step set $A \subseteq \mathbb{N}$ by $\langle A \rangle_+$ leaves
`YoungDiagram.stepComplementSet` unchanged. -/
@[simp, grind =]
theorem stepComplementSet_closure (A : Set ℕ) :
    stepComplementSet (AddSubmonoid.closure A : Set ℕ) = stepComplementSet A := by
  ext m; simp [mem_stepComplementSet_iff]

/-- Replacing a step set $A \subseteq \mathbb{N}$ by $\langle A \rangle_+$ leaves
`YoungDiagram.IsStepOrderIdeal` unchanged. -/
@[grind =]
theorem isStepOrderIdeal_closure_iff {A : Set ℕ} {B : Finset ℕ} :
    IsStepOrderIdeal (AddSubmonoid.closure A : Set ℕ) B ↔ IsStepOrderIdeal A B := by
  rw [isStepOrderIdeal_iff, isStepOrderIdeal_iff, stepComplementSet_closure]
  refine and_congr_right fun _ ↦ ⟨fun h y hy a ha hlt ↦
      h y hy a (AddSubmonoid.subset_closure ha) hlt, fun h y hy c hc hlt ↦ ?_⟩
  induction hc using AddSubmonoid.closure_induction generalizing y with
  | mem a ha => exact h y hy a ha hlt
  | zero => simpa using hy
  | add c₁ c₂ _ _ ih₁ ih₂ =>
    have h₁ : y - c₁ ∈ B := ih₁ y hy (by omega)
    have h₂ : y - c₁ - c₂ ∈ B := ih₂ (y - c₁) h₁ (by omega)
    rwa [← Nat.sub_add_eq] at h₂

/-- Unconditional additive-closure invariance for simultaneous $A$-core Young diagrams. -/
@[grind =]
theorem isMultiCore_closure_iff {A : Set ℕ} {μ : YoungDiagram} :
    μ.IsMultiCore (AddSubmonoid.closure A : Set ℕ) ↔ μ.IsMultiCore A := by
  rw [isMultiCore_iff_isStepOrderIdeal, isStepOrderIdeal_closure_iff,
    ← isMultiCore_iff_isStepOrderIdeal]

private theorem closure_insert_eq_of_mem_closure {A : Set ℕ} {s : ℕ}
    (hs : s ∈ AddSubmonoid.closure A) :
    AddSubmonoid.closure (insert s A) = AddSubmonoid.closure A :=
  le_antisymm (AddSubmonoid.closure_le.mpr (Set.insert_subset hs AddSubmonoid.subset_closure))
    (AddSubmonoid.closure_mono (Set.subset_insert s A))

/-- Inserting an element $s \in \langle A \rangle_+$ leaves `YoungDiagram.stepComplementSet`
unchanged. -/
theorem stepComplementSet_insert_of_mem_closure {A : Set ℕ} {s : ℕ}
    (hs : s ∈ AddSubmonoid.closure A) :
    stepComplementSet (insert s A) = stepComplementSet A := by
  ext m; simp only [mem_stepComplementSet_iff, closure_insert_eq_of_mem_closure hs]

/-- Inserting an element $s \in \langle A \rangle_+$ leaves `YoungDiagram.IsStepOrderIdeal`
unchanged. -/
theorem isStepOrderIdeal_insert_iff_of_mem_closure {A : Set ℕ} {s : ℕ}
    (hs : s ∈ AddSubmonoid.closure A) {B : Finset ℕ} :
    IsStepOrderIdeal (insert s A) B ↔ IsStepOrderIdeal A B := by
  rw [← isStepOrderIdeal_closure_iff, closure_insert_eq_of_mem_closure hs,
    isStepOrderIdeal_closure_iff]

/-- Inserting an element $s \in \langle A \rangle_+$ leaves `YoungDiagram.IsMultiCore` unchanged.
-/
theorem isMultiCore_insert_iff_of_mem_closure {A : Set ℕ} {s : ℕ}
    (hs : s ∈ AddSubmonoid.closure A) {μ : YoungDiagram} :
    μ.IsMultiCore (insert s A) ↔ μ.IsMultiCore A := by
  rw [← isMultiCore_closure_iff, closure_insert_eq_of_mem_closure hs, isMultiCore_closure_iff]

/-- Inserting a multiple $s$ of some $t \in A$ leaves `YoungDiagram.stepComplementSet` unchanged.
-/
theorem stepComplementSet_insert_of_dvd {A : Set ℕ} {t s : ℕ} (ht : t ∈ A) (hdvd : t ∣ s) :
    stepComplementSet (insert s A) = stepComplementSet A := by
  rcases hdvd with ⟨k, rfl⟩
  exact stepComplementSet_insert_of_mem_closure
    (by rw [mul_comm, ← smul_eq_mul]; exact nsmul_mem (AddSubmonoid.subset_closure ht) k)

/-- Inserting a multiple $s$ of some $t \in A$ leaves `YoungDiagram.IsStepOrderIdeal` unchanged.
-/
theorem isStepOrderIdeal_insert_iff_of_dvd {A : Set ℕ} {t s : ℕ} (ht : t ∈ A) (hdvd : t ∣ s)
    {B : Finset ℕ} :
    IsStepOrderIdeal (insert s A) B ↔ IsStepOrderIdeal A B := by
  rcases hdvd with ⟨k, rfl⟩
  exact isStepOrderIdeal_insert_iff_of_mem_closure
    (by rw [mul_comm, ← smul_eq_mul]; exact nsmul_mem (AddSubmonoid.subset_closure ht) k)

/-- **Multi-core divisor reduction**: if $t \in A$ and $t \mid s$, then a Young diagram `μ` is a
simultaneous $(A \cup \{s\})$-core if and only if `μ` is a simultaneous $A$-core. -/
theorem isMultiCore_insert_iff_of_dvd {A : Set ℕ} {t s : ℕ} (ht : t ∈ A) (hdvd : t ∣ s)
    {μ : YoungDiagram} :
    μ.IsMultiCore (insert s A) ↔ μ.IsMultiCore A := by
  rw [isMultiCore_insert_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h t ht).of_dvd hdvd, h⟩⟩

/-- **Interval additive closure**: for $a \le b$ in $\mathbb{N}$, $m \in \langle [a, b] \rangle_+$
if and only if $m = 0$ or $k a \le m \le k b$ for some $k \ge 1$. -/
theorem mem_closure_Icc_iff {a b m : ℕ} (hab : a ≤ b) :
    m ∈ AddSubmonoid.closure (Set.Icc a b) ↔
      m = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ k * a ≤ m ∧ m ≤ k * b := by
  constructor
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => exact Or.inr ⟨1, le_rfl, by simpa using hx.1, by simpa using hx.2⟩
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy =>
      rcases ihx with rfl | ⟨k₁, hk₁, hx₁, hx₂⟩
      · simpa using ihy
      · rcases ihy with rfl | ⟨k₂, hk₂, hy₁, hy₂⟩
        · exact Or.inr ⟨k₁, hk₁, by simpa using hx₁, by simpa using hx₂⟩
        · refine Or.inr ⟨k₁ + k₂, by omega, ?_, ?_⟩
          · rw [Nat.add_mul]; omega
          · rw [Nat.add_mul]; omega
  · rintro (rfl | ⟨k, hk, hka, hkb⟩)
    · exact zero_mem _
    · induction k, hk using Nat.le_induction generalizing m with
      | base => rw [one_mul] at hka hkb; exact AddSubmonoid.subset_closure ⟨hka, hkb⟩
      | succ k hk ih =>
        rw [Nat.add_mul, one_mul] at hka hkb
        by_cases hle : m ≤ k * b + a
        · have hm' := ih (m := m - a) (by omega) (by omega)
          have hadd := add_mem hm' (AddSubmonoid.subset_closure ⟨le_rfl, hab⟩)
          have hka' : a ≤ k * a + a := Nat.le_add_left a (k * a)
          rwa [Nat.sub_add_cancel (hka'.trans hka)] at hadd
        · have hkb_mem := ih (Nat.mul_le_mul_left k hab) le_rfl
          have hc_mem := AddSubmonoid.subset_closure
            (Set.mem_Icc.mpr ⟨by omega, by omega⟩ : m - k * b ∈ Set.Icc a b)
          have hadd := add_mem hkb_mem hc_mem
          rwa [Nat.add_sub_cancel' (by omega)] at hadd

/-- **Interval step-complement characterization**: for $a \le b$ in $\mathbb{N}$,
$m \in P_{[a, b]}$ if and only if $0 < m$ and for every $k \ge 1$ either $m < k a$ or $k b < m$. -/
theorem mem_stepComplementSet_Icc_iff {a b m : ℕ} (hab : a ≤ b) :
    m ∈ stepComplementSet (Set.Icc a b) ↔ 0 < m ∧ ∀ k : ℕ, 1 ≤ k → m < k * a ∨ k * b < m := by
  rw [mem_stepComplementSet_iff, mem_closure_Icc_iff hab]
  refine ⟨fun ⟨hm, hnot⟩ ↦ ⟨hm, fun k hk ↦ ?_⟩, fun ⟨hm, hfor⟩ ↦ ⟨hm, ?_⟩⟩
  · by_contra! hle
    exact hnot (Or.inr ⟨k, hk, hle.1, hle.2⟩)
  · rintro (rfl | ⟨k, hk, h1, h2⟩)
    · exact Nat.lt_irrefl 0 hm
    · rcases hfor k hk with hlt | hlt <;> omega

/-- Whenever $1 \le a < b$, the interval step-complement set $P_{[a, b]}$ is finite. -/
theorem finite_stepComplementSet_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (stepComplementSet (Set.Icc a b)).Finite := by
  refine (Set.finite_lt_nat (a * a)).subset fun m hm ↦ ?_
  by_contra hlt
  have hge : a * a ≤ m := not_lt.mp hlt
  have hm_cl : m ∈ AddSubmonoid.closure (Set.Icc a b) := by
    rw [mem_closure_Icc_iff hab.le]
    let k : ℕ := m / a
    have hk : a ≤ k := (Nat.le_div_iff_mul_le ha).mpr hge
    have hdiv := Nat.div_add_mod m a
    rw [mul_comm a k] at hdiv
    have hmod := Nat.mod_lt m ha
    have hmlt : m < (k + 1) * a := by rw [Nat.add_mul, one_mul]; omega
    have hkb : (k + 1) * a ≤ k * b := by
      rw [Nat.add_mul, one_mul]
      have hmul : a * 1 ≤ k * (b - a) := Nat.mul_le_mul hk (by omega)
      rw [mul_one, Nat.mul_sub] at hmul
      have hle : k * a ≤ k * b := Nat.mul_le_mul_left k hab.le
      omega
    exact Or.inr ⟨k, ha.trans hk, Nat.div_mul_le_self m a, hmlt.le.trans hkb⟩
  exact (mem_stepComplementSet_iff.mp hm).2 hm_cl

/-- Explicit characterization of the pair step-complement set $P_{\{s, t\}}$. -/
theorem mem_stepComplementSet_pair_iff {s t m : ℕ} :
    m ∈ stepComplementSet ({s, t} : Set ℕ) ↔ 0 < m ∧ ∀ a b : ℕ, a * s + b * t ≠ m := by
  rw [mem_stepComplementSet_iff, AddSubmonoid.mem_closure_pair]
  simp

/-! ### Exact decreasing $\beta$-set row reconstruction -/

private theorem card_image_univ_of_strictAnti {m : ℕ} {f : Fin m → ℕ} (hf : StrictAnti f) :
    (Finset.univ.image f).card = m := by
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]

/-- For any strictly antitone $f : \mathrm{Fin}\; m \to \mathbb{N}$, the $i$-th element of
`Finset.univ.image f` in decreasing order (`YoungDiagram.betaDescElem`) equals $f(i)$. -/
theorem betaDescElem_image_univ {m : ℕ} {f : Fin m → ℕ} (hf : StrictAnti f)
    {i : ℕ} (hi : i < m) {hi' : i < (Finset.univ.image f).card} :
    betaDescElem (Finset.univ.image f) ⟨i, hi'⟩ = f ⟨i, hi⟩ := by
  have hcard : (Finset.univ.image f).card = m := card_image_univ_of_strictAnti hf
  let g : Fin (Finset.univ.image f).card → ℕ :=
    fun k ↦ f ⟨(Fin.rev k : ℕ), (Fin.rev k).isLt.trans_eq hcard⟩
  have hfun : g = ⇑((Finset.univ.image f).orderEmbOfFin rfl) := by
    refine Finset.orderEmbOfFin_unique rfl (fun k ↦ Finset.mem_image_of_mem f (Finset.mem_univ _))
      (fun k₁ k₂ hlt ↦ hf (Fin.lt_def.mpr (Fin.rev_lt_rev.mpr hlt)))
  have hcongr := congrFun hfun (Fin.rev ⟨i, hi'⟩)
  rw [betaDescElem_apply, ← hcongr]
  dsimp only [g]
  rw [Fin.rev_rev]

/-- Exact row lengths of `YoungDiagram.ofBetaSet (Finset.univ.image f)` for any strictly antitone
$f : \mathrm{Fin}\; m \to \mathbb{N}$. -/
theorem rowLen_ofBetaSet_image_univ {m : ℕ} {f : Fin m → ℕ} (hf : StrictAnti f) (i : ℕ) :
    (ofBetaSet (Finset.univ.image f)).rowLen i =
      if hi : i < m then f ⟨i, hi⟩ - (m - 1 - i) else 0 := by
  have hcard : (Finset.univ.image f).card = m := card_image_univ_of_strictAnti hf
  split_ifs with hi
  · have hi' : i < (Finset.univ.image f).card := by rw [hcard]; exact hi
    rw [rowLen_ofBetaSet_lt _ hi', betaDescElem_image_univ hf hi, hcard]
  · exact rowLen_ofBetaSet_ge _ (by rw [hcard]; exact not_lt.mp hi)

/-- For any strictly antitone sequence of positive integers $f : \mathrm{Fin}\; m \to \mathbb{N}$,
the first-column length of `YoungDiagram.ofBetaSet (Finset.univ.image f)` equals $m$. -/
theorem colLen_zero_ofBetaSet_image_univ {m : ℕ} {f : Fin m → ℕ} (hf : StrictAnti f)
    (hfpos : ∀ i, 0 < f i) :
    (ofBetaSet (Finset.univ.image f)).colLen 0 = m := by
  have hpos : ∀ x ∈ Finset.univ.image f, 0 < x := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfpos i
  rw [colLen_zero_ofBetaSet hpos, card_image_univ_of_strictAnti hf]

/-- For any sequence of positive integers $f : \mathrm{Fin}\; m \to \mathbb{N}$, the $\beta$-set
of `YoungDiagram.ofBetaSet (Finset.univ.image f)` equals `Finset.univ.image f`. -/
theorem betaSet_ofBetaSet_image_univ {m : ℕ} {f : Fin m → ℕ} (hfpos : ∀ i, 0 < f i) :
    (ofBetaSet (Finset.univ.image f)).betaSet = Finset.univ.image f := by
  refine betaSet_ofBetaSet fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfpos i

/-- Exact row-sum formula for the cardinality of `YoungDiagram.ofBetaSet (Finset.univ.image f)`
for any strictly antitone $f : \mathrm{Fin}\; m \to \mathbb{N}$. -/
theorem card_ofBetaSet_image_univ_eq_sum {m : ℕ} {f : Fin m → ℕ} (hf : StrictAnti f) :
    (ofBetaSet (Finset.univ.image f)).card = ∑ i : Fin m, (f i - (m - 1 - (i : ℕ))) := by
  have hcard : (Finset.univ.image f).card = m := card_image_univ_of_strictAnti hf
  rw [ofBetaSet_def, card_ofRowLensFin]
  refine Fintype.sum_equiv (Fin.castOrderIso hcard).toEquiv _ _ fun r ↦ ?_
  have hr : (r : ℕ) < m := r.isLt.trans_eq hcard
  have hsub : (Finset.univ.image f).card - 1 - (r : ℕ) = m - 1 - (r : ℕ) :=
    congrArg (fun k ↦ k - 1 - (r : ℕ)) hcard
  change betaDescElem (Finset.univ.image f) r - ((Finset.univ.image f).card - 1 - (r : ℕ)) =
    f ⟨r, hr⟩ - (m - 1 - (r : ℕ))
  rw [betaDescElem_image_univ hf hr, hsub]

/-- Exact cardinality formula for `YoungDiagram.ofBetaSet (Finset.univ.image f)` for any strictly
antitone $f : \mathrm{Fin}\; m \to \mathbb{N}$:
$|\Phi(\mathrm{im}\; f)| = (\sum_i f(i)) - \binom{m}{2}$. -/
theorem card_ofBetaSet_image_univ {m : ℕ} {f : Fin m → ℕ} (hf : StrictAnti f) :
    (ofBetaSet (Finset.univ.image f)).card = (∑ i, f i) - m.choose 2 := by
  rw [card_ofBetaSet_image_univ_eq_sum hf]
  have hle : ∀ i : Fin m, m - 1 - (i : ℕ) ≤ f i := fun i ↦ by
    have hstep := hf.add_sub_le_nat (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt) :
      i ≤ ⟨m - 1, Nat.sub_lt i.pos Nat.one_pos⟩)
    dsimp only at hstep
    omega
  have hsum_add : (∑ i : Fin m, (f i - (m - 1 - (i : ℕ)))) + ∑ i : Fin m, (m - 1 - (i : ℕ)) =
      ∑ i : Fin m, f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
  have hstair : ∑ i : Fin m, (m - 1 - (i : ℕ)) = m.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ m - 1 - i) m, Finset.sum_range_reflect (fun i ↦ i),
      Finset.sum_range_id, Nat.choose_two_right]
  omega

end YoungDiagram

/-! ### Partition multi-core reduction, graded equivalence, and size formula -/

namespace Nat.Partition

/-- Unconditional additive-closure invariance for simultaneous $A$-core integer partitions. -/
@[grind =]
theorem isMultiCore_closure_iff {n : ℕ} {A : Set ℕ} {p : n.Partition} :
    p.IsMultiCore (AddSubmonoid.closure A : Set ℕ) ↔ p.IsMultiCore A := by
  rw [isMultiCore_iff, YoungDiagram.isMultiCore_closure_iff, ← isMultiCore_iff]

/-- Inserting an element $s \in \langle A \rangle_+$ leaves `Nat.Partition.IsMultiCore` unchanged.
-/
theorem isMultiCore_insert_iff_of_mem_closure {n : ℕ} {A : Set ℕ} {s : ℕ}
    (hs : s ∈ AddSubmonoid.closure A) {p : n.Partition} :
    p.IsMultiCore (insert s A) ↔ p.IsMultiCore A := by
  rw [isMultiCore_iff, YoungDiagram.isMultiCore_insert_iff_of_mem_closure hs, ← isMultiCore_iff]

/-- **Multi-core divisor reduction for integer partitions**: if $t \in A$ and $t \mid s$, then
$p \vdash n$ is a simultaneous $(A \cup \{s\})$-core iff $p$ is a simultaneous $A$-core. -/
theorem isMultiCore_insert_iff_of_dvd {n : ℕ} {A : Set ℕ} {t s : ℕ} (ht : t ∈ A) (hdvd : t ∣ s)
    {p : n.Partition} :
    p.IsMultiCore (insert s A) ↔ p.IsMultiCore A := by
  rw [isMultiCore_iff, YoungDiagram.isMultiCore_insert_iff_of_dvd ht hdvd, ← isMultiCore_iff]

/-- Canonical graded equivalence between simultaneous $A$-core integer partitions (across all
sizes $n \in \mathbb{N}$) and simultaneous $A$-core Young diagrams. -/
def multiCoreEquiv (A : Set ℕ) :
    (Σ n : ℕ, {p : n.Partition // p.IsMultiCore A}) ≃ {μ : YoungDiagram // μ.IsMultiCore A} where
  toFun x := ⟨YoungDiagram.ofPartition x.2.val, isMultiCore_iff.mp x.2.property⟩
  invFun μ := ⟨μ.val.card, ⟨TauCeti.shapePartition μ.val, by
    rw [isMultiCore_iff, TauCeti.ofPartition_shapePartition]
    exact μ.property⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨p, hp⟩⟩
    have key : ∀ {m : ℕ} (hm : m = n) (q : m.Partition) (hq : q.IsMultiCore A),
        q.parts = p.parts →
        (⟨m, ⟨q, hq⟩⟩ : Σ k : ℕ, {r : k.Partition // r.IsMultiCore A}) = ⟨n, ⟨p, hp⟩⟩ := by
      rintro m rfl q hq hparts
      exact congrArg (fun r ↦ (⟨m, r⟩ : Σ k : ℕ, {r : k.Partition // r.IsMultiCore A}))
        (Subtype.ext (Nat.Partition.ext hparts))
    exact key (YoungDiagram.card_ofPartition p) _ _ (by simp)
  right_inv μ := Subtype.ext (TauCeti.ofPartition_shapePartition μ.val)

/-- Forward evaluation of `Nat.Partition.multiCoreEquiv` via `YoungDiagram.ofPartition`. -/
@[simp, grind =]
theorem multiCoreEquiv_apply (A : Set ℕ)
    (x : Σ n : ℕ, {p : n.Partition // p.IsMultiCore A}) :
    (multiCoreEquiv A x).val = YoungDiagram.ofPartition x.2.val :=
  rfl

/-- First projection of the inverse of `Nat.Partition.multiCoreEquiv`: the size of the
reconstructed partition is `μ.1.card`. -/
@[simp, grind =]
theorem fst_multiCoreEquiv_symm (A : Set ℕ) (μ : {μ : YoungDiagram // μ.IsMultiCore A}) :
    ((multiCoreEquiv A).symm μ).1 = μ.val.card :=
  rfl

/-- Second projection of the inverse of `Nat.Partition.multiCoreEquiv` via
`TauCeti.shapePartition`. -/
@[simp, grind =]
theorem multiCoreEquiv_symm_apply (A : Set ℕ) (μ : {μ : YoungDiagram // μ.IsMultiCore A}) :
    ((multiCoreEquiv A).symm μ).2.val = TauCeti.shapePartition μ.val :=
  rfl

/-- When $P_A$ is finite, there are only finitely many simultaneous $A$-core integer partitions
across all sizes $n \in \mathbb{N}$. -/
theorem finite_isMultiCore_of_finite_stepComplementSet {A : Set ℕ}
    (hfin : (YoungDiagram.stepComplementSet A).Finite) :
    Finite (Σ n : ℕ, {p : n.Partition // p.IsMultiCore A}) :=
  have := YoungDiagram.finite_isMultiCore_of_finite_stepComplementSet hfin
  Finite.of_equiv _ (multiCoreEquiv A).symm

/-- **Size identity for `Nat.Partition.betaSet`**: for every $p \vdash n$,
$n + \binom{|\beta(p)|}{2} = \sum_{h \in \beta(p)} h$. -/
theorem card_add_choose_two_betaSet {n : ℕ} (p : n.Partition) :
    n + p.betaSet.card.choose 2 = ∑ h ∈ p.betaSet, h := by
  simpa [betaSet_def] using YoungDiagram.card_add_choose_two_betaSet (YoungDiagram.ofPartition p)

/-- The size $n$ of a partition $p \vdash n$ equals
$(\sum_{h \in \beta(p)} h) - \binom{|\beta(p)|}{2}$. -/
theorem card_eq_sum_betaSet_sub_choose_two {n : ℕ} (p : n.Partition) :
    n = (∑ h ∈ p.betaSet, h) - p.betaSet.card.choose 2 := by
  simpa [betaSet_def] using
    YoungDiagram.card_eq_sum_betaSet_sub_choose_two (YoungDiagram.ofPartition p)

end Nat.Partition

end
