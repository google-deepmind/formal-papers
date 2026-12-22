module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Directed
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.Pi
import Mathlib.Topology.Separation.Hausdorff

/-!
# Directed-Set Asymptotic Density

This module develops the order-theoretic foundation for asymptotic density on directed sets whose
principal downsets are finite and whose principal upsets are infinite, together with product
compatibility, coordinate-projection laws, and the positive upper upset density condition (*).

## Main definitions

- `PaperLib.Order.HasFiniteIic`, `PaperLib.Order.HasInfiniteIci`: preorders with finite principal
  downsets and infinite principal upsets, together with instances on `ℕ+`, `ℕ`, products, and
  finite dependent products (`PaperLib.Order.LocallyFiniteOrderBot.toHasFiniteIic`,
  `PaperLib.Order.PNat.instHasFiniteIic`, `PaperLib.Order.PNat.instHasInfiniteIci`,
  `PaperLib.Order.Nat.instHasInfiniteIci`, `PaperLib.Order.instIsDirectedOrderProd`,
  `PaperLib.Order.Prod.instHasFiniteIic`, `PaperLib.Order.Prod.instHasInfiniteIci`,
  `PaperLib.Order.instIsDirectedOrderPi`, `PaperLib.Order.Pi.instHasFiniteIic`,
  `PaperLib.Order.Pi.instHasInfiniteIci`).
- `PaperLib.Order.empiricalDensity`, `PaperLib.Order.lowerAsymptoticDensity`,
  `PaperLib.Order.upperAsymptoticDensity`, `PaperLib.Order.HasAsymptoticDensity`,
  `PaperLib.Order.asymptoticDensity`: empirical density ratios, lower and upper asymptotic
  densities, and asymptotic density convergence along `Filter.atTop`.
- `PaperLib.Order.HasPosUpperUpsetDensity`: positive upper upset density condition (*), with
  instances on `ℕ+`, `ℕ`, products, and finite dependent products
  (`PaperLib.Order.PNat.instHasPosUpperUpsetDensity`,
  `PaperLib.Order.Nat.instHasPosUpperUpsetDensity`,
  `PaperLib.Order.Prod.instHasPosUpperUpsetDensity`,
  `PaperLib.Order.Pi.instHasPosUpperUpsetDensity`).

## Main results

- `PaperLib.Order.lowerAsymptoticDensity_eq_sSup_sInf`,
  `PaperLib.Order.upperAsymptoticDensity_eq_sInf_sSup`,
  `PaperLib.Order.hasAsymptoticDensity_iff_lower_eq_upper`: `sSup`/`sInf` characterizations and
  convergence criterion for asymptotic density.
- `PaperLib.Order.hasAsymptoticDensity_empty`, `PaperLib.Order.hasAsymptoticDensity_univ`,
  `PaperLib.Order.HasAsymptoticDensity.compl`, `PaperLib.Order.HasAsymptoticDensity.compl_iff`,
  `PaperLib.Order.HasAsymptoticDensity.union_zero`,
  `PaperLib.Order.HasAsymptoticDensity.biUnion_zero`,
  `PaperLib.Order.HasAsymptoticDensity.mono_zero`,
  `PaperLib.Order.HasAsymptoticDensity.exists_not_mem_of_zero`,
  `PaperLib.Order.HasAsymptoticDensity.exists_not_mem_union_of_zero`,
  `PaperLib.Order.tendsto_ncard_Iic_atTop`, `PaperLib.Order.hasAsymptoticDensity_zero_of_finite`:
  Boolean, zero-density ideal, divergence of downset cardinalities, and finite-set vanishing.
- `PaperLib.Order.HasAsymptoticDensity.prod`, `PaperLib.Order.HasAsymptoticDensity.prod_univ`,
  `PaperLib.Order.HasAsymptoticDensity.of_prod_univ`,
  `PaperLib.Order.HasAsymptoticDensity.univ_prod`,
  `PaperLib.Order.HasAsymptoticDensity.of_univ_prod`,
  `PaperLib.Order.HasAsymptoticDensity.prod_zero_left`,
  `PaperLib.Order.HasAsymptoticDensity.prod_zero_right`,
  `PaperLib.Order.HasAsymptoticDensity.pi_preimage_eval`,
  `PaperLib.Order.HasAsymptoticDensity.of_pi_preimage_eval`: product and finite coordinate
  projection laws.
- `PaperLib.Order.HasAsymptoticDensity.of_prod_zero_of_pos_upperDensity_right`,
  `PaperLib.Order.HasAsymptoticDensity.of_prod_zero_of_pos_upperDensity_left`,
  `PaperLib.Order.HasAsymptoticDensity.of_prod_Ici_zero_right`,
  `PaperLib.Order.HasAsymptoticDensity.of_prod_Ici_zero_left`,
  `PaperLib.Order.hasAsymptoticDensity_Ici_one_of_linearOrder`,
  `PaperLib.Order.PNat.hasAsymptoticDensity_Ici`, `PaperLib.Order.Nat.hasAsymptoticDensity_Ici`,
  `PaperLib.Order.PNat.hasAsymptoticDensity_singleton`,
  `PaperLib.Order.PNat.hasAsymptoticDensity_of_finite`: product zero-cancellation under
  condition (*) and concrete `ℕ+`/`ℕ` asymptotic density theorems.

## References

- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann, Paris;
  Addison-Wesley, Reading, MA, 1966. DOI: 10.1007/978-3-642-61701-0.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989.
  ISBN: 3-88538-006-4.
- H. Fast, *Sur la convergence statistique*, Colloq. Math. 2 (1951), 241–244.
  DOI: 10.4064/cm-2-3-4-241-244.
- J. A. Fridy, *On statistical convergence*, Analysis 5 (1985), 301–313.
  DOI: 10.1524/anly.1985.5.4.301.
- T. Šalát, *On statistically convergent sequences of real numbers*, Math. Slovaca 30 (1980),
  139–150.
* AR. Murugan, J. Dianavinnarasi, C. Ganesa Moorthy, *Statistical convergence of nets through
  directed sets*, arXiv:1907.00777 (2019) (source licensed under CC BY 4.0).
-/

public section

open _root_.Filter Set
open scoped Topology

namespace PaperLib.Order

/-! ### Finite principal downsets and infinite principal upsets -/

/-- Typeclass asserting that every principal downset `Set.Iic β` in a preorder is finite. -/
class HasFiniteIic (D : Type*) [Preorder D] : Prop where
  /-- Every principal downset `Set.Iic β` is finite. -/
  finite_Iic : ∀ β : D, (Set.Iic β).Finite

/-- Typeclass asserting that every principal upset `Set.Ici β` in a preorder is infinite. -/
class HasInfiniteIci (D : Type*) [Preorder D] : Prop where
  /-- Every principal upset `Set.Ici β` is infinite. -/
  infinite_Ici : ∀ β : D, (Set.Ici β).Infinite

/-- Every preorder with locally finite principal downsets satisfies
`PaperLib.Order.HasFiniteIic`. -/
instance (priority := 100) LocallyFiniteOrderBot.toHasFiniteIic (D : Type*) [Preorder D]
    [LocallyFiniteOrderBot D] : HasFiniteIic D where
  finite_Iic β := Set.finite_Iic β

/-- The positive natural numbers `ℕ+` have finite principal downsets. -/
instance PNat.instHasFiniteIic : HasFiniteIic ℕ+ where
  finite_Iic β := (Set.finite_le_nat (β : ℕ)).preimage Subtype.coe_injective.injOn

/-- The positive natural numbers `ℕ+` have infinite principal upsets. -/
instance PNat.instHasInfiniteIci : HasInfiniteIci ℕ+ where
  infinite_Ici β := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ β + n.succPNat)
    (fun _ _ h ↦ Nat.succPNat_injective (add_left_cancel h))
    fun n ↦ (PNat.lt_add_right β n.succPNat).le

/-- The natural numbers `ℕ` have infinite principal upsets. -/
instance Nat.instHasInfiniteIci : HasInfiniteIci ℕ where
  infinite_Ici β := Set.Ici_infinite β

/-- The product of two upward-directed orders is upward-directed. -/
scoped instance instIsDirectedOrderProd (D₁ D₂ : Type*) [LE D₁] [LE D₂]
    [IsDirectedOrder D₁] [IsDirectedOrder D₂] : IsDirectedOrder (D₁ × D₂) where
  directed a b := by
    obtain ⟨c₁, ha₁, hb₁⟩ := exists_ge_ge a.1 b.1
    obtain ⟨c₂, ha₂, hb₂⟩ := exists_ge_ge a.2 b.2
    exact ⟨(c₁, c₂), ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩

/-- The product of two preorders with finite principal downsets has finite principal downsets. -/
instance Prod.instHasFiniteIic (D₁ D₂ : Type*) [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] : HasFiniteIic (D₁ × D₂) where
  finite_Iic p := by
    rw [Set.Iic_prod_eq]
    exact (HasFiniteIic.finite_Iic p.1).prod (HasFiniteIic.finite_Iic p.2)

/-- The product of two preorders, where the first has infinite principal upsets, has infinite
principal upsets. -/
instance Prod.instHasInfiniteIci (D₁ D₂ : Type*) [Preorder D₁] [Preorder D₂]
    [HasInfiniteIci D₁] : HasInfiniteIci (D₁ × D₂) where
  infinite_Ici p := by
    rw [Set.Ici_prod_eq]
    exact (HasInfiniteIci.infinite_Ici p.1).prod_left ⟨p.2, Set.mem_Ici.mpr le_rfl⟩

/-- The pointwise product of upward-directed orders is upward-directed. -/
scoped instance instIsDirectedOrderPi (ι : Type*) (D : ι → Type*) [∀ i, LE (D i)]
    [∀ i, IsDirectedOrder (D i)] : IsDirectedOrder (∀ i, D i) where
  directed f g := by
    choose h hfa hga using fun i ↦ exists_ge_ge (f i) (g i)
    exact ⟨h, hfa, hga⟩

/-- A finite dependent product of preorders with finite principal downsets has finite principal
downsets. -/
instance Pi.instHasFiniteIic (ι : Type*) (D : ι → Type*) [Finite ι] [∀ i, Preorder (D i)]
    [∀ i, HasFiniteIic (D i)] : HasFiniteIic (∀ i, D i) where
  finite_Iic f := by
    rw [← Set.pi_univ_Iic]
    exact Set.Finite.pi fun i ↦ HasFiniteIic.finite_Iic (f i)

/-- A nonempty dependent product of preorders with infinite principal upsets has infinite principal
upsets. -/
instance Pi.instHasInfiniteIci (ι : Type*) (D : ι → Type*) [Nonempty ι] [∀ i, Preorder (D i)]
    [∀ i, HasInfiniteIci (D i)] : HasInfiniteIci (∀ i, D i) where
  infinite_Ici f := by
    classical
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ((HasInfiniteIci.infinite_Ici (f i₀)).image
      (Function.update_injective f i₀).injOn).mono ?_
    rintro _ ⟨x, hx, rfl⟩ j
    rcases eq_or_ne j i₀ with rfl | hne
    · simpa using hx
    · simp [hne]

end PaperLib.Order

open scoped PaperLib.Order

namespace PaperLib.Order

section IicLemmas

variable {D : Type*} [Preorder D]

/-- In a preorder satisfying `HasFiniteIic D`, any intersection `A ∩ Set.Iic α` is finite. -/
lemma HasFiniteIic.finite_inter_Iic [HasFiniteIic D] (A : Set D) (α : D) :
    (A ∩ Set.Iic α).Finite :=
  (HasFiniteIic.finite_Iic α).subset Set.inter_subset_right

/-- Every principal downset `Set.Iic α` in a `HasFiniteIic` preorder has strictly positive
cardinality. -/
lemma ncard_Iic_pos [HasFiniteIic D] (α : D) : 0 < (Set.Iic α).ncard :=
  (Set.ncard_pos (HasFiniteIic.finite_Iic α)).mpr ⟨α, Set.mem_Iic.mpr le_rfl⟩

/-- Every principal downset `Set.Iic α` in a `HasFiniteIic` preorder has nonzero cardinality. -/
lemma ncard_Iic_ne_zero [HasFiniteIic D] (α : D) : (Set.Iic α).ncard ≠ 0 :=
  (ncard_Iic_pos α).ne'

/-- Cardinality of `A ∩ Set.Iic α` is at most that of `Set.Iic α`. -/
lemma ncard_inter_Iic_le [HasFiniteIic D] (A : Set D) (α : D) :
    (A ∩ Set.Iic α).ncard ≤ (Set.Iic α).ncard :=
  Set.ncard_inter_le_ncard_right A (Set.Iic α) (HasFiniteIic.finite_Iic α)

private lemma ncard_pi_univ_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {s : ∀ i, Set (E i)} (hs : ∀ i, (s i).Finite) :
    (Set.pi Set.univ s).ncard = ∏ i, (s i).ncard := by
  rw [← Nat.cast_inj (R := ℕ∞), (Set.Finite.pi hs).cast_ncard_eq,
    Set.encard_pi_eq_prod_encard, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (hs i).cast_ncard_eq.symm

/-- Cardinality of a principal downset in a finite dependent product equals the product of the
coordinate principal downset cardinalities. -/
lemma ncard_Iic_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Preorder (E i)]
    [∀ i, HasFiniteIic (E i)] (f : ∀ i, E i) :
    (Set.Iic f).ncard = ∏ i, (Set.Iic (f i)).ncard := by
  rw [← Set.pi_univ_Iic]
  exact ncard_pi_univ_eq_prod fun i ↦ HasFiniteIic.finite_Iic (f i)

end IicLemmas

/-! ### Empirical density and asymptotic densities on directed sets -/

/-- Empirical density $|A \cap D_\alpha| / |D_\alpha|$ of a subset $A \subseteq D$ at index
$\alpha \in D$, where $D_\alpha = \{ \beta \in D \mid \beta \le \alpha \}$. -/
@[expose] noncomputable def empiricalDensity (D : Type*) [Preorder D] [HasFiniteIic D]
    (A : Set D) (α : D) : ℝ :=
  (((HasFiniteIic.finite_inter_Iic A α).toFinset.card : ℕ) : ℝ) /
    (((HasFiniteIic.finite_Iic α).toFinset.card : ℕ) : ℝ)

/-- Unfolding formula for `PaperLib.Order.empiricalDensity` in terms of `Set.ncard`. -/
lemma empiricalDensity_def (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) (α : D) :
    empiricalDensity D A α = ((A ∩ Set.Iic α).ncard : ℝ) / ((Set.Iic α).ncard : ℝ) := by
  rw [empiricalDensity, Set.ncard_eq_toFinset_card _ (HasFiniteIic.finite_inter_Iic A α),
    Set.ncard_eq_toFinset_card _ (HasFiniteIic.finite_Iic α)]

/-- The empirical density of the empty set is `0`. -/
@[simp, grind =]
lemma empiricalDensity_empty (D : Type*) [Preorder D] [HasFiniteIic D] (α : D) :
    empiricalDensity D ∅ α = 0 := by
  rw [empiricalDensity_def]
  simp

/-- The empirical density of `Set.univ` is `1` when principal downsets are finite. -/
@[simp, grind =]
lemma empiricalDensity_univ (D : Type*) [Preorder D] [HasFiniteIic D] (α : D) :
    empiricalDensity D Set.univ α = 1 := by
  rw [empiricalDensity_def, Set.univ_inter]
  exact div_self (Nat.cast_ne_zero.mpr (ncard_Iic_ne_zero α))

/-- Empirical density is always nonnegative. -/
lemma empiricalDensity_nonneg (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) (α : D) :
    0 ≤ empiricalDensity D A α :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Empirical density is at most `1` when principal downsets are finite. -/
lemma empiricalDensity_le_one (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) (α : D) :
    empiricalDensity D A α ≤ 1 := by
  rw [empiricalDensity_def]
  have hpos : (0 : ℝ) < ((Set.Iic α).ncard : ℝ) := Nat.cast_pos.mpr (ncard_Iic_pos α)
  exact (div_le_one hpos).mpr (Nat.cast_le.mpr (ncard_inter_Iic_le A α))

/-- Monotonicity of empirical density under set inclusion. -/
lemma empiricalDensity_mono_set {D : Type*} [Preorder D] [HasFiniteIic D] {A B : Set D}
    (hAB : A ⊆ B) (α : D) : empiricalDensity D A α ≤ empiricalDensity D B α := by
  rw [empiricalDensity_def, empiricalDensity_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Iic α) hAB)
      (HasFiniteIic.finite_inter_Iic B α)))
    (Nat.cast_nonneg _)

/-- Complement partition identity for empirical density:
`empiricalDensity D A α + empiricalDensity D Aᶜ α = 1`. -/
lemma empiricalDensity_add_compl (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) (α : D) :
    empiricalDensity D A α + empiricalDensity D Aᶜ α = 1 := by
  have hne : ((Set.Iic α).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ncard_Iic_ne_zero α)
  have hdisj : Disjoint (A ∩ Set.Iic α) (Aᶜ ∩ Set.Iic α) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hunion : (A ∩ Set.Iic α) ∪ (Aᶜ ∩ Set.Iic α) = Set.Iic α := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hcard : (A ∩ Set.Iic α).ncard + (Aᶜ ∩ Set.Iic α).ncard = (Set.Iic α).ncard := by
    rw [← Set.ncard_union_eq hdisj (HasFiniteIic.finite_inter_Iic A α)
      (HasFiniteIic.finite_inter_Iic Aᶜ α), hunion]
  have hcast : ((A ∩ Set.Iic α).ncard : ℝ) + ((Aᶜ ∩ Set.Iic α).ncard : ℝ) =
      ((Set.Iic α).ncard : ℝ) := by exact_mod_cast hcard
  rw [empiricalDensity_def, empiricalDensity_def, ← add_div, hcast, div_self hne]

/-- Complement identity for empirical density:
`empiricalDensity D Aᶜ α = 1 - empiricalDensity D A α`. -/
lemma empiricalDensity_compl (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) (α : D) :
    empiricalDensity D Aᶜ α = 1 - empiricalDensity D A α :=
  eq_sub_of_add_eq' (empiricalDensity_add_compl D A α)

/-- Finite subadditivity of empirical density for binary unions. -/
lemma empiricalDensity_union_le (D : Type*) [Preorder D] [HasFiniteIic D]
    (A B : Set D) (α : D) :
    empiricalDensity D (A ∪ B) α ≤ empiricalDensity D A α + empiricalDensity D B α := by
  rw [empiricalDensity_def, empiricalDensity_def, empiricalDensity_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (A ∪ B) ∩ Set.Iic α = (A ∩ Set.Iic α) ∪ (B ∩ Set.Iic α) :=
    Set.union_inter_distrib_right A B (Set.Iic α)
  have hle : ((A ∪ B) ∩ Set.Iic α).ncard ≤ (A ∩ Set.Iic α).ncard + (B ∩ Set.Iic α).ncard := by
    rw [hsub]; exact Set.ncard_union_le _ _
  exact_mod_cast hle

/-- Exact product formula for empirical density on a product of preorders. -/
lemma empiricalDensity_prod {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂]
    (A : Set D₁) (B : Set D₂) (α : D₁) (β : D₂) :
    empiricalDensity (D₁ × D₂) (A ×ˢ B) (α, β) =
      empiricalDensity D₁ A α * empiricalDensity D₂ B β := by
  simp only [empiricalDensity_def, Set.Iic_prod_eq, Set.prod_inter_prod, Set.ncard_prod,
    Nat.cast_mul, div_mul_div_comm]

/-- Cylinder projection identity for empirical density on the left factor. -/
lemma empiricalDensity_prod_univ {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] (A : Set D₁) (α : D₁) (β : D₂) :
    empiricalDensity (D₁ × D₂) (A ×ˢ Set.univ) (α, β) = empiricalDensity D₁ A α := by
  rw [empiricalDensity_prod, empiricalDensity_univ, mul_one]

/-- Cylinder projection identity for empirical density on the right factor. -/
lemma empiricalDensity_univ_prod {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] (B : Set D₂) (α : D₁) (β : D₂) :
    empiricalDensity (D₁ × D₂) (Set.univ ×ˢ B) (α, β) = empiricalDensity D₂ B β := by
  rw [empiricalDensity_prod, empiricalDensity_univ, one_mul]

/-- Exact product formula for empirical density of a box `Set.pi Set.univ A` in a finite dependent
product. -/
lemma empiricalDensity_pi_univ {ι : Type*} [Fintype ι] {D : ι → Type*}
    [∀ j, Preorder (D j)] [∀ j, HasFiniteIic (D j)] (A : ∀ j, Set (D j)) (f : ∀ j, D j) :
    empiricalDensity (∀ j, D j) (Set.pi Set.univ A) f =
      ∏ j, empiricalDensity (D j) (A j) (f j) := by
  have hinter : Set.pi Set.univ A ∩ Set.Iic f = Set.pi Set.univ fun j ↦ A j ∩ Set.Iic (f j) := by
    ext g
    simp [Pi.le_def, forall_and]
  rw [empiricalDensity_def, hinter,
    ncard_pi_univ_eq_prod fun j ↦ HasFiniteIic.finite_inter_Iic (A j) (f j),
    ncard_Iic_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ (empiricalDensity_def (D j) (A j) (f j)).symm

/-- Coordinate preimage identity for empirical density on a finite dependent product. -/
lemma empiricalDensity_pi_preimage_eval {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ j, Preorder (D j)] [∀ j, HasFiniteIic (D j)] (i : ι) (A : Set (D i)) (f : ∀ j, D j) :
    empiricalDensity (∀ j, D j) {g | g i ∈ A} f = empiricalDensity (D i) A (f i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let s : ∀ j, Set (D j) := Function.update (fun _ ↦ Set.univ) i A
  have hset : {g : ∀ j, D j | g i ∈ A} = Set.pi Set.univ s := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, s]
    refine ⟨fun hg j ↦ ?_, fun hg ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hne
      · simpa only [Function.update_self] using hg
      · simp [hne]
    · simpa only [Function.update_self] using hg i
  rw [hset, empiricalDensity_pi_univ,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ empiricalDensity (D j) (s j) (f j))
      (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, empiricalDensity (D j) (s j) (f j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp [s, Finset.ne_of_mem_erase hj]
  rw [hprod, mul_one]
  simp [s]

/-- Lower asymptotic density $\underline{\delta}(A; D) = \liminf_{\alpha \in D}
|A \cap D_\alpha| / |D_\alpha|$. -/
@[expose] noncomputable def lowerAsymptoticDensity (D : Type*) [Preorder D] [HasFiniteIic D]
    (A : Set D) : ℝ :=
  Filter.liminf (empiricalDensity D A) Filter.atTop

/-- Upper asymptotic density $\overline{\delta}(A; D) = \limsup_{\alpha \in D}
|A \cap D_\alpha| / |D_\alpha|$. -/
@[expose] noncomputable def upperAsymptoticDensity (D : Type*) [Preorder D] [HasFiniteIic D]
    (A : Set D) : ℝ :=
  Filter.limsup (empiricalDensity D A) Filter.atTop

/-- Condition (*) on a directed preorder `D`: every principal upset `Set.Ici γ` has strictly
positive upper asymptotic density. -/
class HasPosUpperUpsetDensity (D : Type*) [Preorder D] [HasFiniteIic D] : Prop where
  /-- Every principal upset `Set.Ici γ` has strictly positive upper asymptotic density. -/
  pos_upperDensity_Ici : ∀ γ : D, 0 < upperAsymptoticDensity D (Set.Ici γ)

/-- Asymptotic density predicate: `HasAsymptoticDensity D A d` holds when the empirical densities
of `A` converge to `d` along `Filter.atTop` on `D`. -/
@[expose] def HasAsymptoticDensity (D : Type*) [Preorder D] [HasFiniteIic D]
    (A : Set D) (d : ℝ) : Prop :=
  Filter.Tendsto (empiricalDensity D A) Filter.atTop (𝓝 d)

/-- The totalized asymptotic density $\delta(A; D)$ of a subset $A \subseteq D$, defined via
`Filter.limUnder Filter.atTop (empiricalDensity D A)`. -/
@[expose] noncomputable def asymptoticDensity (D : Type*) [Preorder D] [HasFiniteIic D]
    (A : Set D) : ℝ :=
  Filter.limUnder Filter.atTop (empiricalDensity D A)

/-- Unfolding formula for `PaperLib.Order.lowerAsymptoticDensity`. -/
lemma lowerAsymptoticDensity_def (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) :
    lowerAsymptoticDensity D A = Filter.liminf (empiricalDensity D A) Filter.atTop :=
  rfl

/-- Unfolding formula for `PaperLib.Order.upperAsymptoticDensity`. -/
lemma upperAsymptoticDensity_def (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) :
    upperAsymptoticDensity D A = Filter.limsup (empiricalDensity D A) Filter.atTop :=
  rfl

/-- Unfolding characterization for `PaperLib.Order.HasAsymptoticDensity`. -/
@[simp, grind =]
lemma hasAsymptoticDensity_iff (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) (d : ℝ) :
    HasAsymptoticDensity D A d ↔ Filter.Tendsto (empiricalDensity D A) Filter.atTop (𝓝 d) :=
  Iff.rfl

/-- Unfolding formula for `PaperLib.Order.asymptoticDensity`. -/
lemma asymptoticDensity_def (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) :
    asymptoticDensity D A = Filter.limUnder Filter.atTop (empiricalDensity D A) :=
  rfl

/-! ### Boundedness guards and `sSup`/`sInf` characterizations -/

section DensityGuardsAndCharacterization

/-- Upper-boundedness guard for `Filter.limsup` of `empiricalDensity D A` on `ℝ`. -/
lemma isBoundedUnder_le_empiricalDensity (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (empiricalDensity D A) :=
  Filter.isBoundedUnder_of ⟨1, empiricalDensity_le_one D A⟩

/-- Upper-coboundedness guard for `Filter.limsup` of `empiricalDensity D A` on `ℝ`. -/
lemma isCoboundedUnder_le_empiricalDensity (D : Type*) [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] (A : Set D) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (empiricalDensity D A) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (empiricalDensity_nonneg D A)

/-- Lower-boundedness guard for `Filter.liminf` of `empiricalDensity D A` on `ℝ`. -/
lemma isBoundedUnder_ge_empiricalDensity (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (empiricalDensity D A) :=
  Filter.isBoundedUnder_of ⟨0, empiricalDensity_nonneg D A⟩

/-- Lower-coboundedness guard for `Filter.liminf` of `empiricalDensity D A` on `ℝ`. -/
lemma isCoboundedUnder_ge_empiricalDensity (D : Type*) [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] (A : Set D) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (empiricalDensity D A) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (empiricalDensity_le_one D A)

variable {D : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]

/-- Characterization of lower asymptotic density as
`sSup (Set.range fun β : D ↦ sInf (empiricalDensity D A '' Set.Ici β))`. -/
theorem lowerAsymptoticDensity_eq_sSup_sInf (A : Set D) :
    lowerAsymptoticDensity D A =
      sSup (Set.range fun β : D ↦ sInf (empiricalDensity D A '' Set.Ici β)) := by
  let f := empiricalDensity D A
  let g : D → ℝ := fun β ↦ sInf (f '' Set.Ici β)
  have hI_ne : ∀ β : D, (f '' Set.Ici β).Nonempty := fun β ↦ ⟨f β, β, le_rfl, rfl⟩
  have hI_bdd : ∀ β : D, BddBelow (f '' Set.Ici β) :=
    fun _ ↦ ⟨0, by rintro _ ⟨α, _, rfl⟩; exact empiricalDensity_nonneg D A α⟩
  have hg_le : ∀ β : D, g β ≤ 1 :=
    fun β ↦ (csInf_le (hI_bdd β) ⟨β, le_rfl, rfl⟩).trans (empiricalDensity_le_one D A β)
  have hrange_bdd : BddAbove (Set.range g) := ⟨1, by rintro _ ⟨β, rfl⟩; exact hg_le β⟩
  have hset_eq : {a | ∀ᶠ α in Filter.atTop, a ≤ f α} = {a | ∃ β : D, a ≤ g β} := by
    ext a; simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact exists_congr fun β ↦
      ⟨fun h ↦ le_csInf (hI_ne β) (by rintro _ ⟨α, hα, rfl⟩; exact h α hα),
        fun h α hα ↦ h.trans (csInf_le (hI_bdd β) ⟨α, hα, rfl⟩)⟩
  have hset_ne : {a | ∃ β : D, a ≤ g β}.Nonempty := ⟨g (Classical.arbitrary D), _, le_rfl⟩
  have hset_bdd : BddAbove {a | ∃ β : D, a ≤ g β} := ⟨1, fun _ ⟨β, ha⟩ ↦ ha.trans (hg_le β)⟩
  rw [lowerAsymptoticDensity, Filter.liminf_eq, hset_eq]
  exact le_antisymm
    (csSup_le hset_ne fun _ ⟨β, ha⟩ ↦ ha.trans (le_csSup hrange_bdd ⟨β, rfl⟩))
    (csSup_le (Set.range_nonempty g) (by rintro _ ⟨β, rfl⟩; exact le_csSup hset_bdd ⟨β, le_rfl⟩))

/-- Characterization of upper asymptotic density as
`sInf (Set.range fun β : D ↦ sSup (empiricalDensity D A '' Set.Ici β))`. -/
theorem upperAsymptoticDensity_eq_sInf_sSup (A : Set D) :
    upperAsymptoticDensity D A =
      sInf (Set.range fun β : D ↦ sSup (empiricalDensity D A '' Set.Ici β)) := by
  let f := empiricalDensity D A
  let g : D → ℝ := fun β ↦ sSup (f '' Set.Ici β)
  have hI_ne : ∀ β : D, (f '' Set.Ici β).Nonempty := fun β ↦ ⟨f β, β, le_rfl, rfl⟩
  have hI_bdd : ∀ β : D, BddAbove (f '' Set.Ici β) :=
    fun _ ↦ ⟨1, by rintro _ ⟨α, _, rfl⟩; exact empiricalDensity_le_one D A α⟩
  have hg_ge : ∀ β : D, 0 ≤ g β :=
    fun β ↦ (empiricalDensity_nonneg D A β).trans (le_csSup (hI_bdd β) ⟨β, le_rfl, rfl⟩)
  have hrange_bdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨β, rfl⟩; exact hg_ge β⟩
  have hset_eq : {a | ∀ᶠ α in Filter.atTop, f α ≤ a} = {a | ∃ β : D, g β ≤ a} := by
    ext a; simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact exists_congr fun β ↦
      ⟨fun h ↦ csSup_le (hI_ne β) (by rintro _ ⟨α, hα, rfl⟩; exact h α hα),
        fun h α hα ↦ (le_csSup (hI_bdd β) ⟨α, hα, rfl⟩).trans h⟩
  have hset_ne : {a | ∃ β : D, g β ≤ a}.Nonempty := ⟨g (Classical.arbitrary D), _, le_rfl⟩
  have hset_bdd : BddBelow {a | ∃ β : D, g β ≤ a} := ⟨0, fun _ ⟨β, ha⟩ ↦ (hg_ge β).trans ha⟩
  rw [upperAsymptoticDensity, Filter.limsup_eq, hset_eq]
  exact le_antisymm
    (le_csInf (Set.range_nonempty g) (by rintro _ ⟨β, rfl⟩; exact csInf_le hset_bdd ⟨β, le_rfl⟩))
    (le_csInf hset_ne fun _ ⟨β, ha⟩ ↦ (csInf_le hrange_bdd ⟨β, rfl⟩).trans ha)

/-- Lower asymptotic density is nonnegative. -/
theorem lowerAsymptoticDensity_nonneg (A : Set D) : 0 ≤ lowerAsymptoticDensity D A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_empiricalDensity D A)
    (Eventually.of_forall (empiricalDensity_nonneg D A))

/-- Upper asymptotic density is at most `1`. -/
theorem upperAsymptoticDensity_le_one (A : Set D) : upperAsymptoticDensity D A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_empiricalDensity D A)
    (Eventually.of_forall (empiricalDensity_le_one D A))

/-- Lower asymptotic density never exceeds upper asymptotic density. -/
theorem lowerAsymptoticDensity_le_upperAsymptoticDensity (A : Set D) :
    lowerAsymptoticDensity D A ≤ upperAsymptoticDensity D A :=
  Filter.liminf_le_limsup (isBoundedUnder_le_empiricalDensity D A)
    (isBoundedUnder_ge_empiricalDensity D A)

/-- Upper asymptotic density is nonnegative. -/
theorem upperAsymptoticDensity_nonneg (A : Set D) : 0 ≤ upperAsymptoticDensity D A :=
  (lowerAsymptoticDensity_nonneg A).trans (lowerAsymptoticDensity_le_upperAsymptoticDensity A)

/-- Lower asymptotic density is at most `1`. -/
theorem lowerAsymptoticDensity_le_one (A : Set D) : lowerAsymptoticDensity D A ≤ 1 :=
  (lowerAsymptoticDensity_le_upperAsymptoticDensity A).trans (upperAsymptoticDensity_le_one A)

/-- Monotonicity of lower asymptotic density with respect to set inclusion. -/
theorem lowerAsymptoticDensity_mono_set {A B : Set D} (hAB : A ⊆ B) :
    lowerAsymptoticDensity D A ≤ lowerAsymptoticDensity D B :=
  Filter.liminf_le_liminf (Eventually.of_forall (empiricalDensity_mono_set hAB))
    (isBoundedUnder_ge_empiricalDensity D A) (isCoboundedUnder_ge_empiricalDensity D B)

/-- Monotonicity of upper asymptotic density with respect to set inclusion. -/
theorem upperAsymptoticDensity_mono_set {A B : Set D} (hAB : A ⊆ B) :
    upperAsymptoticDensity D A ≤ upperAsymptoticDensity D B :=
  Filter.limsup_le_limsup (Eventually.of_forall (empiricalDensity_mono_set hAB))
    (isCoboundedUnder_le_empiricalDensity D A) (isBoundedUnder_le_empiricalDensity D B)

/-- `A` has asymptotic density `d` if and only if both its lower and upper asymptotic densities
equal `d`. -/
theorem hasAsymptoticDensity_iff_lower_eq_upper (A : Set D) (d : ℝ) :
    HasAsymptoticDensity D A d ↔
      lowerAsymptoticDensity D A = d ∧ upperAsymptoticDensity D A = d := by
  refine ⟨fun h ↦ ⟨h.liminf_eq, h.limsup_eq⟩, fun ⟨hl, hu⟩ ↦ ?_⟩
  rw [hasAsymptoticDensity_iff]
  exact tendsto_of_liminf_eq_limsup hl hu (isBoundedUnder_le_empiricalDensity D A)
    (isBoundedUnder_ge_empiricalDensity D A)

/-- `A` admits an asymptotic density if and only if its lower and upper asymptotic densities are
equal. -/
theorem exists_hasAsymptoticDensity_iff_lower_eq_upper (A : Set D) :
    (∃ d : ℝ, HasAsymptoticDensity D A d) ↔
      lowerAsymptoticDensity D A = upperAsymptoticDensity D A :=
  ⟨fun ⟨_, hd⟩ ↦ by
    have h := (hasAsymptoticDensity_iff_lower_eq_upper A _).mp hd
    exact h.1.trans h.2.symm,
   fun heq ↦ ⟨lowerAsymptoticDensity D A,
    (hasAsymptoticDensity_iff_lower_eq_upper A _).mpr ⟨rfl, heq.symm⟩⟩⟩

end DensityGuardsAndCharacterization

/-! ### Basic properties of asymptotic density -/

section BasicProperties

variable {D : Type*} [Preorder D] [HasFiniteIic D]

/-- If `A` has asymptotic density `d`, then `asymptoticDensity D A = d`. -/
theorem HasAsymptoticDensity.asymptoticDensity_eq [Nonempty D] [IsDirectedOrder D]
    {A : Set D} {d : ℝ} (h : HasAsymptoticDensity D A d) : asymptoticDensity D A = d :=
  ((hasAsymptoticDensity_iff D A d).mp h).limUnder_eq

/-- Uniqueness of asymptotic density. -/
theorem HasAsymptoticDensity.unique [Nonempty D] [IsDirectedOrder D] {A : Set D} {d₁ d₂ : ℝ}
    (h₁ : HasAsymptoticDensity D A d₁) (h₂ : HasAsymptoticDensity D A d₂) : d₁ = d₂ :=
  tendsto_nhds_unique ((hasAsymptoticDensity_iff D A d₁).mp h₁)
    ((hasAsymptoticDensity_iff D A d₂).mp h₂)

/-- Any asymptotic density is nonnegative. -/
theorem HasAsymptoticDensity.nonneg [Nonempty D] [IsDirectedOrder D] {A : Set D} {d : ℝ}
    (h : HasAsymptoticDensity D A d) : 0 ≤ d :=
  ge_of_tendsto' ((hasAsymptoticDensity_iff D A d).mp h) (empiricalDensity_nonneg D A)

/-- Any asymptotic density is at most `1`. -/
theorem HasAsymptoticDensity.le_one [Nonempty D] [IsDirectedOrder D]
    {A : Set D} {d : ℝ} (h : HasAsymptoticDensity D A d) : d ≤ 1 :=
  le_of_tendsto' ((hasAsymptoticDensity_iff D A d).mp h) (empiricalDensity_le_one D A)

/-- The empty set has asymptotic density `0`. -/
theorem hasAsymptoticDensity_empty : HasAsymptoticDensity D ∅ 0 := by
  rw [hasAsymptoticDensity_iff, funext (empiricalDensity_empty D)]
  exact tendsto_const_nhds

/-- The full set `Set.univ` has asymptotic density `1`. -/
theorem hasAsymptoticDensity_univ : HasAsymptoticDensity D Set.univ 1 := by
  rw [hasAsymptoticDensity_iff, funext (empiricalDensity_univ D)]
  exact tendsto_const_nhds

/-- Complement rule: if `A` has asymptotic density `d`, then `Aᶜ` has asymptotic density `1 - d`. -/
theorem HasAsymptoticDensity.compl {A : Set D} {d : ℝ}
    (h : HasAsymptoticDensity D A d) : HasAsymptoticDensity D Aᶜ (1 - d) := by
  rw [hasAsymptoticDensity_iff, funext (empiricalDensity_compl D A)]
  exact tendsto_const_nhds.sub ((hasAsymptoticDensity_iff D A d).mp h)

/-- Complement equivalence for asymptotic density. -/
theorem HasAsymptoticDensity.compl_iff {A : Set D} {d : ℝ} :
    HasAsymptoticDensity D Aᶜ (1 - d) ↔ HasAsymptoticDensity D A d :=
  ⟨fun h ↦ by simpa only [compl_compl, sub_sub_cancel] using h.compl, HasAsymptoticDensity.compl⟩

/-- Finite unions of density-zero sets have density `0`. -/
theorem HasAsymptoticDensity.union_zero {A B : Set D}
    (hA : HasAsymptoticDensity D A 0) (hB : HasAsymptoticDensity D B 0) :
    HasAsymptoticDensity D (A ∪ B) 0 := by
  rw [hasAsymptoticDensity_iff] at hA hB ⊢
  refine squeeze_zero (empiricalDensity_nonneg D (A ∪ B))
    (empiricalDensity_union_le D A B) ?_
  simpa using hA.add hB

/-- Finite indexed unions of density-zero sets have density `0`. -/
theorem HasAsymptoticDensity.biUnion_zero {ι : Type*} (s : Finset ι)
    {A : ι → Set D} (h : ∀ i ∈ s, HasAsymptoticDensity D (A i) 0) :
    HasAsymptoticDensity D (⋃ i ∈ s, A i) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasAsymptoticDensity_empty (D := D)
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union_zero
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Subsets of density-zero sets have density `0`. -/
theorem HasAsymptoticDensity.mono_zero {A B : Set D}
    (hA : HasAsymptoticDensity D A 0) (hBA : B ⊆ A) : HasAsymptoticDensity D B 0 := by
  rw [hasAsymptoticDensity_iff] at hA ⊢
  exact squeeze_zero (empiricalDensity_nonneg D B) (empiricalDensity_mono_set hBA) hA

/-- Any density-zero subset of a nonempty directed preorder with finite downsets omits at least
one element. -/
theorem HasAsymptoticDensity.exists_not_mem_of_zero [Nonempty D] [IsDirectedOrder D]
    {A : Set D} (hA : HasAsymptoticDensity D A 0) : ∃ α : D, α ∉ A := by
  by_contra! hmem
  have huniv : A = Set.univ := Set.eq_univ_iff_forall.mpr hmem
  have h01 : (0 : ℝ) = 1 := hA.unique (huniv ▸ hasAsymptoticDensity_univ)
  norm_num at h01

/-- Any two density-zero subsets omit a common element from their union. -/
theorem HasAsymptoticDensity.exists_not_mem_union_of_zero [Nonempty D] [IsDirectedOrder D]
    {A B : Set D} (hA : HasAsymptoticDensity D A 0)
    (hB : HasAsymptoticDensity D B 0) : ∃ α : D, α ∉ A ∪ B :=
  (hA.union_zero hB).exists_not_mem_of_zero

/-- The principal downset cardinality `(Set.Iic α).ncard` tends to `atTop` when principal
downsets are finite and principal upsets are infinite. -/
theorem tendsto_ncard_Iic_atTop [IsDirectedOrder D] [HasInfiniteIci D] :
    Filter.Tendsto (fun α : D ↦ (Set.Iic α).ncard) Filter.atTop Filter.atTop := by
  rcases isEmpty_or_nonempty D with hD | ⟨⟨β₀⟩⟩
  · rw [Filter.tendsto_def]
    exact fun _ _ ↦ Filter.mem_of_superset Filter.univ_mem fun x _ ↦ hD.elim x
  have : Nonempty D := ⟨β₀⟩
  rw [Filter.tendsto_atTop_atTop]
  intro n
  obtain ⟨S, -, hSfin, hScard⟩ := (HasInfiniteIci.infinite_Ici β₀).exists_subset_ncard_eq n
  obtain ⟨β, hβ⟩ := hSfin.exists_le
  refine ⟨β, fun α hα ↦ ?_⟩
  rw [← hScard]
  exact Set.ncard_le_ncard (fun x hx ↦ (hβ x hx).trans hα) (HasFiniteIic.finite_Iic α)

/-- Every finite subset of a directed preorder with finite principal downsets and infinite
principal upsets has asymptotic density `0`. -/
theorem hasAsymptoticDensity_zero_of_finite [IsDirectedOrder D]
    [HasInfiniteIci D] {A : Set D} (hA : A.Finite) : HasAsymptoticDensity D A 0 := by
  rw [hasAsymptoticDensity_iff]
  refine squeeze_zero (empiricalDensity_nonneg D A)
    (g := fun α : D ↦ (A.ncard : ℝ) / ((Set.Iic α).ncard : ℝ)) (fun α ↦ ?_) ?_
  · rw [empiricalDensity_def]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_inter_le_ncard_left A (Set.Iic α) hA)) (Nat.cast_nonneg _)
  · exact (tendsto_const_div_atTop_nhds_zero_nat (A.ncard : ℝ)).comp tendsto_ncard_Iic_atTop

end BasicProperties

/-! ### Product and projection laws -/

section ProductAndProjection

/-- Product rule for asymptotic densities on directed products. -/
theorem HasAsymptoticDensity.prod {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂]
    {A : Set D₁} {B : Set D₂} {d₁ d₂ : ℝ}
    (hA : HasAsymptoticDensity D₁ A d₁) (hB : HasAsymptoticDensity D₂ B d₂) :
    HasAsymptoticDensity (D₁ × D₂) (A ×ˢ B) (d₁ * d₂) := by
  have heq : empiricalDensity (D₁ × D₂) (A ×ˢ B) =
      fun p : D₁ × D₂ ↦ empiricalDensity D₁ A p.1 * empiricalDensity D₂ B p.2 := by
    ext ⟨α, β⟩; exact empiricalDensity_prod A B α β
  rw [hasAsymptoticDensity_iff] at hA hB ⊢
  rw [heq, ← Filter.prod_atTop_atTop_eq]
  exact (hA.comp Filter.tendsto_fst).mul (hB.comp Filter.tendsto_snd)

/-- Left cylinder pushforward preserves asymptotic density. -/
theorem HasAsymptoticDensity.prod_univ {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] {A : Set D₁} {d : ℝ}
    (hA : HasAsymptoticDensity D₁ A d) :
    HasAsymptoticDensity (D₁ × D₂) (A ×ˢ Set.univ) d := by
  simpa only [mul_one] using hA.prod (hasAsymptoticDensity_univ (D := D₂))

/-- Left cylinder pullback recovers asymptotic density when the right factor is nonempty and
upward-directed. -/
theorem HasAsymptoticDensity.of_prod_univ {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    {A : Set D₁} {d : ℝ} (h : HasAsymptoticDensity (D₁ × D₂) (A ×ˢ Set.univ) d) :
    HasAsymptoticDensity D₁ A d := by
  have heq : (fun p : D₁ × D₂ ↦ empiricalDensity D₁ A p.1) =
      empiricalDensity (D₁ × D₂) (A ×ˢ Set.univ) :=
    funext fun p ↦ (empiricalDensity_prod_univ A p.1 p.2).symm
  rw [hasAsymptoticDensity_iff, ← Filter.prod_atTop_atTop_eq, ← heq] at h
  rw [hasAsymptoticDensity_iff, ← Filter.map_fst_prod (f := (Filter.atTop : Filter D₁))
    (g := (Filter.atTop : Filter D₂))]
  exact h

/-- Right cylinder pushforward preserves asymptotic density. -/
theorem HasAsymptoticDensity.univ_prod {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] {B : Set D₂} {d : ℝ}
    (hB : HasAsymptoticDensity D₂ B d) :
    HasAsymptoticDensity (D₁ × D₂) (Set.univ ×ˢ B) d := by
  simpa only [one_mul] using (hasAsymptoticDensity_univ (D := D₁)).prod hB

/-- Right cylinder pullback recovers asymptotic density when the left factor is nonempty and
upward-directed. -/
theorem HasAsymptoticDensity.of_univ_prod {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁] [HasFiniteIic D₂]
    {B : Set D₂} {d : ℝ} (h : HasAsymptoticDensity (D₁ × D₂) (Set.univ ×ˢ B) d) :
    HasAsymptoticDensity D₂ B d := by
  have heq : (fun p : D₁ × D₂ ↦ empiricalDensity D₂ B p.2) =
      empiricalDensity (D₁ × D₂) (Set.univ ×ˢ B) :=
    funext fun p ↦ (empiricalDensity_univ_prod B p.1 p.2).symm
  rw [hasAsymptoticDensity_iff, ← Filter.prod_atTop_atTop_eq, ← heq] at h
  rw [hasAsymptoticDensity_iff, ← Filter.map_snd_prod (f := (Filter.atTop : Filter D₁))
    (g := (Filter.atTop : Filter D₂))]
  exact h

/-- Any product `A ×ˢ B` with density-zero left factor `A` has density `0`. -/
theorem HasAsymptoticDensity.prod_zero_left {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] {A : Set D₁} (B : Set D₂)
    (hA : HasAsymptoticDensity D₁ A 0) :
    HasAsymptoticDensity (D₁ × D₂) (A ×ˢ B) 0 :=
  hA.prod_univ.mono_zero (Set.prod_mono_right (Set.subset_univ B))

/-- Any product `A ×ˢ B` with density-zero right factor `B` has density `0`. -/
theorem HasAsymptoticDensity.prod_zero_right {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] (A : Set D₁) {B : Set D₂}
    (hB : HasAsymptoticDensity D₂ B 0) :
    HasAsymptoticDensity (D₁ × D₂) (A ×ˢ B) 0 :=
  hB.univ_prod.mono_zero (Set.prod_mono_left (Set.subset_univ A))

/-- Coordinate preimage pushforward preserves asymptotic density in finite dependent products. -/
theorem HasAsymptoticDensity.pi_preimage_eval {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ j, Preorder (D j)] [∀ j, HasFiniteIic (D j)] (i : ι) {A : Set (D i)} {d : ℝ}
    (hA : HasAsymptoticDensity (D i) A d) :
    HasAsymptoticDensity (∀ j, D j) {f | f i ∈ A} d := by
  classical
  have heval : Filter.Tendsto (Function.eval i : (∀ j, D j) → D i) Filter.atTop Filter.atTop := by
    rcases isEmpty_or_nonempty (∀ j, D j) with hE | ⟨⟨f₀⟩⟩
    · rw [Filter.tendsto_def]
      exact fun _ _ ↦ Filter.mem_of_superset Filter.univ_mem fun x _ ↦ hE.elim x
    · rw [Filter.tendsto_atTop]
      intro a
      refine Filter.eventually_of_mem (Filter.Ici_mem_atTop (Function.update f₀ i a)) fun g hg ↦ ?_
      simpa only [Function.eval, Function.update_self] using hg i
  have heq : empiricalDensity (∀ j, D j) {f | f i ∈ A} =
      fun f ↦ empiricalDensity (D i) A (f i) := by
    ext f; exact empiricalDensity_pi_preimage_eval i A f
  rw [hasAsymptoticDensity_iff] at hA ⊢
  rw [heq]
  exact hA.comp heval

/-- Coordinate preimage pullback recovers asymptotic density in finite dependent products of
nonempty upward-directed preorders. -/
theorem HasAsymptoticDensity.of_pi_preimage_eval {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ j, Preorder (D j)] [∀ j, Nonempty (D j)] [∀ j, IsDirectedOrder (D j)]
    [∀ j, HasFiniteIic (D j)] {i : ι} {A : Set (D i)} {d : ℝ}
    (h : HasAsymptoticDensity (∀ j, D j) {f | f i ∈ A} d) :
    HasAsymptoticDensity (D i) A d := by
  classical
  have heq : empiricalDensity (∀ j, D j) {f | f i ∈ A} =
      fun f ↦ empiricalDensity (D i) A (f i) := by
    ext f; exact empiricalDensity_pi_preimage_eval i A f
  rw [hasAsymptoticDensity_iff] at h ⊢
  rw [heq] at h
  rw [Filter.tendsto_iff_eventually]
  intro P hP
  obtain ⟨f₀, hf₀⟩ := Filter.eventually_atTop.mp (h.eventually hP)
  refine Filter.eventually_atTop.mpr ⟨f₀ i, fun x hx ↦ ?_⟩
  have hle : f₀ ≤ Function.update f₀ i x := fun j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [Function.update_self] using hx
    · simp [hne]
  simpa only [Function.update_self] using hf₀ (Function.update f₀ i x) hle

end ProductAndProjection

/-! ### Condition (*) (`HasPosUpperUpsetDensity`), cancellation, and concrete witnesses -/

section ConditionStar

private lemma tendsto_zero_of_mul_frequently_gt {D₁ D₂ : Type*}
    [Preorder D₁] [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂]
    {f : D₁ → ℝ} {g : D₂ → ℝ} (hf : ∀ α, 0 ≤ f α) (hg : ∀ β, 0 ≤ g β)
    (hg_pos : 0 < Filter.limsup g Filter.atTop)
    (hprod : Filter.Tendsto (fun p : D₁ × D₂ ↦ f p.1 * g p.2) Filter.atTop (𝓝 0)) :
    Filter.Tendsto f Filter.atTop (𝓝 0) := by
  rw [_root_.tendsto_order]
  refine ⟨fun b hb ↦ Filter.Eventually.of_forall fun α ↦ hb.trans_le (hf α), fun ε hε ↦ ?_⟩
  let u := Filter.limsup g Filter.atTop
  have hu2 : 0 < u / 2 := half_pos hg_pos
  have hfreq : ∃ᶠ β in Filter.atTop, u / 2 < g β :=
    Filter.frequently_lt_of_lt_limsup
      (Filter.isCoboundedUnder_le_of_le Filter.atTop hg) (half_lt_self hg_pos)
  have hδ : ∀ᶠ p : D₁ × D₂ in Filter.atTop, f p.1 * g p.2 < (u / 2) * ε :=
    hprod.eventually (gt_mem_nhds (mul_pos hu2 hε))
  rw [← Filter.prod_atTop_atTop_eq, Filter.eventually_prod_iff] at hδ
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := hδ
  obtain ⟨β₁, hβ₁_freq, hβ₁_ev⟩ := (hfreq.and_eventually hp₂).exists
  refine hp₁.mono fun α hα ↦ ?_
  have hmul_lt : f α * g β₁ < (u / 2) * ε := hp₁₂ hα hβ₁_ev
  have hmul_le : f α * (u / 2) ≤ f α * g β₁ := mul_le_mul_of_nonneg_left hβ₁_freq.le (hf α)
  exact lt_of_mul_lt_mul_right ((hmul_le.trans_lt hmul_lt).trans_eq (mul_comm _ _)) hu2.le

/-- Product zero-cancellation from positive upper asymptotic density on the right factor. -/
theorem HasAsymptoticDensity.of_prod_zero_of_pos_upperDensity_right {D₁ D₂ : Type*}
    [Preorder D₁] [Preorder D₂] [HasFiniteIic D₁] [Nonempty D₂] [IsDirectedOrder D₂]
    [HasFiniteIic D₂] {A : Set D₁} {B : Set D₂}
    (hB : 0 < upperAsymptoticDensity D₂ B)
    (hAB : HasAsymptoticDensity (D₁ × D₂) (A ×ˢ B) 0) :
    HasAsymptoticDensity D₁ A 0 := by
  rw [hasAsymptoticDensity_iff] at hAB ⊢
  have hprod : Filter.Tendsto
      (fun p : D₁ × D₂ ↦ empiricalDensity D₁ A p.1 * empiricalDensity D₂ B p.2)
      Filter.atTop (𝓝 0) :=
    hAB.congr' (Filter.Eventually.of_forall fun p ↦ empiricalDensity_prod A B p.1 p.2)
  exact tendsto_zero_of_mul_frequently_gt
    (empiricalDensity_nonneg D₁ A) (empiricalDensity_nonneg D₂ B) hB hprod

/-- Product zero-cancellation from positive upper asymptotic density on the left factor. -/
theorem HasAsymptoticDensity.of_prod_zero_of_pos_upperDensity_left {D₁ D₂ : Type*}
    [Preorder D₁] [Preorder D₂] [Nonempty D₁] [IsDirectedOrder D₁]
    [HasFiniteIic D₁] [HasFiniteIic D₂] {A : Set D₁} {B : Set D₂}
    (hA : 0 < upperAsymptoticDensity D₁ A)
    (hAB : HasAsymptoticDensity (D₁ × D₂) (A ×ˢ B) 0) :
    HasAsymptoticDensity D₂ B 0 := by
  rw [hasAsymptoticDensity_iff] at hAB ⊢
  have hswap : Filter.Tendsto (Prod.swap : D₂ × D₁ → D₁ × D₂) Filter.atTop Filter.atTop := by
    rw [← Filter.prod_atTop_atTop_eq, ← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd.prodMk Filter.tendsto_fst
  have hprod : Filter.Tendsto
      (fun p : D₂ × D₁ ↦ empiricalDensity D₂ B p.1 * empiricalDensity D₁ A p.2)
      Filter.atTop (𝓝 0) := by
    refine (hAB.comp hswap).congr' (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [empiricalDensity_prod, mul_comm]
  exact tendsto_zero_of_mul_frequently_gt
    (empiricalDensity_nonneg D₂ B) (empiricalDensity_nonneg D₁ A) hA hprod

/-- Cancellation of right principal upset factors under condition (*)
(`HasPosUpperUpsetDensity`). -/
theorem HasAsymptoticDensity.of_prod_Ici_zero_right {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [HasPosUpperUpsetDensity D₂] {A : Set D₁} {γ : D₂}
    (h : HasAsymptoticDensity (D₁ × D₂) (A ×ˢ Set.Ici γ) 0) :
    HasAsymptoticDensity D₁ A 0 :=
  h.of_prod_zero_of_pos_upperDensity_right (HasPosUpperUpsetDensity.pos_upperDensity_Ici γ)

/-- Cancellation of left principal upset factors under condition (*)
(`HasPosUpperUpsetDensity`). -/
theorem HasAsymptoticDensity.of_prod_Ici_zero_left {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁] [HasFiniteIic D₂]
    [HasPosUpperUpsetDensity D₁] {γ : D₁} {B : Set D₂}
    (h : HasAsymptoticDensity (D₁ × D₂) (Set.Ici γ ×ˢ B) 0) :
    HasAsymptoticDensity D₂ B 0 :=
  h.of_prod_zero_of_pos_upperDensity_left (HasPosUpperUpsetDensity.pos_upperDensity_Ici γ)

/-- The product of two directed preorders satisfying condition (*) again satisfies condition (*). -/
instance Prod.instHasPosUpperUpsetDensity (D₁ D₂ : Type*) [Preorder D₁] [Preorder D₂]
    [IsDirectedOrder D₁] [IsDirectedOrder D₂] [HasFiniteIic D₁] [HasFiniteIic D₂]
    [HasPosUpperUpsetDensity D₁] [HasPosUpperUpsetDensity D₂] :
    HasPosUpperUpsetDensity (D₁ × D₂) where
  pos_upperDensity_Ici γ := by
    have : Nonempty D₁ := ⟨γ.1⟩
    have : Nonempty D₂ := ⟨γ.2⟩
    let u₁ := upperAsymptoticDensity D₁ (Set.Ici γ.1)
    let u₂ := upperAsymptoticDensity D₂ (Set.Ici γ.2)
    have hu₁ : 0 < u₁ := HasPosUpperUpsetDensity.pos_upperDensity_Ici γ.1
    have hu₂ : 0 < u₂ := HasPosUpperUpsetDensity.pos_upperDensity_Ici γ.2
    have hf₁ : ∃ᶠ α in Filter.atTop, u₁ / 2 < empiricalDensity D₁ (Set.Ici γ.1) α :=
      Filter.frequently_lt_of_lt_limsup
        (isCoboundedUnder_le_empiricalDensity D₁ (Set.Ici γ.1)) (half_lt_self hu₁)
    have hf₂ : ∃ᶠ β in Filter.atTop, u₂ / 2 < empiricalDensity D₂ (Set.Ici γ.2) β :=
      Filter.frequently_lt_of_lt_limsup
        (isCoboundedUnder_le_empiricalDensity D₂ (Set.Ici γ.2)) (half_lt_self hu₂)
    have hfreq : ∃ᶠ p : D₁ × D₂ in Filter.atTop,
        (u₁ / 2) * (u₂ / 2) ≤ empiricalDensity (D₁ × D₂) (Set.Ici γ) p := by
      rw [Filter.frequently_atTop]
      intro p₀
      obtain ⟨α, hα, hαd⟩ := Filter.frequently_atTop.mp hf₁ p₀.1
      obtain ⟨β, hβ, hβd⟩ := Filter.frequently_atTop.mp hf₂ p₀.2
      refine ⟨(α, β), ⟨hα, hβ⟩, ?_⟩
      rw [Set.Ici_prod_eq, empiricalDensity_prod]
      exact mul_le_mul hαd.le hβd.le (half_pos hu₂).le (empiricalDensity_nonneg _ _ _)
    have hle : (u₁ / 2) * (u₂ / 2) ≤ upperAsymptoticDensity (D₁ × D₂) (Set.Ici γ) :=
      Filter.le_limsup_of_frequently_le hfreq
        (isBoundedUnder_le_empiricalDensity (D₁ × D₂) (Set.Ici γ))
    exact (mul_pos (half_pos hu₁) (half_pos hu₂)).trans_le hle

/-- A finite dependent product of directed preorders satisfying condition (*) again satisfies
condition (*). -/
instance Pi.instHasPosUpperUpsetDensity (ι : Type*) (D : ι → Type*) [Finite ι]
    [∀ i, Preorder (D i)] [∀ i, IsDirectedOrder (D i)] [∀ i, HasFiniteIic (D i)]
    [∀ i, HasPosUpperUpsetDensity (D i)] : HasPosUpperUpsetDensity (∀ i, D i) where
  pos_upperDensity_Ici γ := by
    classical
    have : Fintype ι := Fintype.ofFinite ι
    have : ∀ i, Nonempty (D i) := fun i ↦ ⟨γ i⟩
    let u : ι → ℝ := fun i ↦ upperAsymptoticDensity (D i) (Set.Ici (γ i))
    have hu : ∀ i, 0 < u i := fun i ↦ HasPosUpperUpsetDensity.pos_upperDensity_Ici (γ i)
    have hf : ∀ i, ∃ᶠ α in Filter.atTop, u i / 2 < empiricalDensity (D i) (Set.Ici (γ i)) α :=
      fun i ↦ Filter.frequently_lt_of_lt_limsup
        (isCoboundedUnder_le_empiricalDensity (D i) (Set.Ici (γ i))) (half_lt_self (hu i))
    have hfreq : ∃ᶠ f : ∀ i, D i in Filter.atTop,
        (∏ i, (u i / 2)) ≤ empiricalDensity (∀ i, D i) (Set.Ici γ) f := by
      rw [Filter.frequently_atTop]
      intro f₀
      choose α hα hαd using fun i ↦ Filter.frequently_atTop.mp (hf i) (f₀ i)
      refine ⟨α, hα, ?_⟩
      rw [← Set.pi_univ_Ici, empiricalDensity_pi_univ]
      exact Finset.prod_le_prod₀ (fun i _ ↦ (half_pos (hu i)).le) fun i _ ↦ (hαd i).le
    have hle : (∏ i, (u i / 2)) ≤ upperAsymptoticDensity (∀ i, D i) (Set.Ici γ) :=
      Filter.le_limsup_of_frequently_le hfreq
        (isBoundedUnder_le_empiricalDensity (∀ i, D i) (Set.Ici γ))
    exact (Finset.prod_pos fun i _ ↦ half_pos (hu i)).trans_le hle

/-- Any linear order with finite principal downsets and infinite principal upsets gives asymptotic
density `1` to every principal upset `Set.Ici γ`. -/
theorem hasAsymptoticDensity_Ici_one_of_linearOrder {D : Type*} [LinearOrder D]
    [HasFiniteIic D] [HasInfiniteIci D] (γ : D) :
    HasAsymptoticDensity D (Set.Ici γ) 1 := by
  have hcompl_fin : (Set.Ici γ)ᶜ.Finite := by
    rw [Set.compl_Ici]
    exact (HasFiniteIic.finite_Iic γ).subset Set.Iio_subset_Iic_self
  have hzero : HasAsymptoticDensity D (Set.Ici γ)ᶜ 0 :=
    hasAsymptoticDensity_zero_of_finite hcompl_fin
  simpa only [compl_compl, sub_zero] using hzero.compl

/-- Any linear order with finite principal downsets and infinite principal upsets satisfies
condition (*) (`HasPosUpperUpsetDensity`). -/
lemma hasPosUpperUpsetDensity_of_linearOrder {D : Type*} [LinearOrder D]
    [HasFiniteIic D] [HasInfiniteIci D] : HasPosUpperUpsetDensity D where
  pos_upperDensity_Ici γ := by
    have : Nonempty D := ⟨γ⟩
    have h1 := (hasAsymptoticDensity_iff D (Set.Ici γ) 1).mp
      (hasAsymptoticDensity_Ici_one_of_linearOrder γ)
    rw [upperAsymptoticDensity, h1.limsup_eq]
    exact zero_lt_one

/-- `ℕ+` satisfies condition (*) (`HasPosUpperUpsetDensity`). -/
instance PNat.instHasPosUpperUpsetDensity : HasPosUpperUpsetDensity ℕ+ :=
  hasPosUpperUpsetDensity_of_linearOrder

/-- `ℕ` satisfies condition (*) (`HasPosUpperUpsetDensity`). -/
instance Nat.instHasPosUpperUpsetDensity : HasPosUpperUpsetDensity ℕ :=
  hasPosUpperUpsetDensity_of_linearOrder

/-- Every principal upset `Set.Ici γ` in `ℕ+` has asymptotic density `1`. -/
theorem PNat.hasAsymptoticDensity_Ici (γ : ℕ+) : HasAsymptoticDensity ℕ+ (Set.Ici γ) 1 :=
  hasAsymptoticDensity_Ici_one_of_linearOrder γ

/-- Every principal upset `Set.Ici γ` in `ℕ` has asymptotic density `1`. -/
theorem Nat.hasAsymptoticDensity_Ici (γ : ℕ) : HasAsymptoticDensity ℕ (Set.Ici γ) 1 :=
  hasAsymptoticDensity_Ici_one_of_linearOrder γ

/-- Every singleton `{k}` in `ℕ+` has asymptotic density `0`. -/
theorem PNat.hasAsymptoticDensity_singleton (k : ℕ+) : HasAsymptoticDensity ℕ+ {k} 0 :=
  hasAsymptoticDensity_zero_of_finite (Set.finite_singleton k)

/-- Every finite subset of `ℕ+` has asymptotic density `0`. -/
theorem PNat.hasAsymptoticDensity_of_finite {A : Set ℕ+} (hA : A.Finite) :
    HasAsymptoticDensity ℕ+ A 0 :=
  hasAsymptoticDensity_zero_of_finite hA

/-- Non-vacuity and sharpness witness: `(1, 1)` in `ℕ+ × ℕ+` has asymptotic density `0`, whereas
principal upsets `Set.Ici (1, 1)` in `ℕ+ × ℕ+` have asymptotic density `1`. -/
private theorem pnat_prod_density_witnesses :
    HasAsymptoticDensity (ℕ+ × ℕ+) {(1, 1)} 0 ∧
      HasAsymptoticDensity (ℕ+ × ℕ+) (Set.Ici (1, 1)) 1 := by
  refine ⟨hasAsymptoticDensity_zero_of_finite (Set.finite_singleton ((1 : ℕ+), (1 : ℕ+))), ?_⟩
  rw [Set.Ici_prod_eq]
  simpa only [mul_one] using
    (PNat.hasAsymptoticDensity_Ici 1).prod (PNat.hasAsymptoticDensity_Ici 1)

/-- Concrete witness for finite dependent products (`Fin 3 → ℕ+`) and condition (*)
cancellation. -/
private theorem pnat_pi_density_witnesses :
    HasPosUpperUpsetDensity (Fin 3 → ℕ+) ∧
      HasAsymptoticDensity (Fin 3 → ℕ+) {fun _ ↦ (1 : ℕ+)} 0 ∧
      HasAsymptoticDensity (Fin 3 → ℕ+) {f : Fin 3 → ℕ+ | f 0 ∈ Set.Ici (2 : ℕ+)} 1 :=
  ⟨inferInstance,
    hasAsymptoticDensity_zero_of_finite (Set.finite_singleton (fun _ : Fin 3 ↦ (1 : ℕ+))),
    (PNat.hasAsymptoticDensity_Ici 2).pi_preimage_eval 0⟩

end ConditionStar

end PaperLib.Order
