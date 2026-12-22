module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Commensurating Actions, Symmetric-Difference Length, and Moved-Union Reduction

This module develops group actions that preserve subsets up to finite symmetric difference,
transfixed subsets, the commensurating symmetric-difference length function `ℓ_A`, proper
commensurated subsets, the `G`-invariant moved-union small-model reduction across universes, and the
non-negative integer half-line under translation by `Multiplicative ℤ`.

## Main declarations

* `MulAction.IsCommensurated`: a group `G` commensurates `A : Set S` if `((g • A) ∆ A).Finite`
  for every `g : G`.
* `MulAction.IsTransfixed`: a group `G` transfixes `A : Set S` if there exists a `G`-invariant
  subset `B : Set S` such that `(A ∆ B).Finite`.
* `MulAction.forall_smul_mem_iff_smul_set_eq`, `MulAction.isTransfixed_iff_exists_smul_eq`:
  setwise characterization `g • B = B` of `G`-invariance and transfixing.
* `MulAction.smul_symmDiff`, `MulAction.ncard_smul_set`, `MulAction.ncard_smul_symmDiff_smul`:
  action distributivity and `ncard` invariance on symmetric differences.
* `MulAction.commensuratingLength`: the symmetric-difference length function
  `ℓ_A(g) = ((g • A) ∆ A).ncard`, proved subadditive (`commensuratingLength_mul_le`),
  inversion-symmetric (`commensuratingLength_inv`), uniformly bounded on transfixed subsets
  (`commensuratingLength_le_two_mul_ncard_of_invariant`,
  `IsTransfixed.exists_commensuratingLength_le`), and sublinear along cyclic subgroups that
  transfix `A` (`tendsto_commensuratingLength_pow_div_atTop`).
* `MulAction.IsProperCommensurated`: proper commensurated subsets with finite length level sets.
* `MulAction.commensuratedMovedUnion`, `MulAction.exists_surjective_commensuratedMovedUnion`,
  `MulAction.card_commensuratedMovedUnion_le`,
  `MulAction.exists_small_equiv_commensuratedMovedUnion`,
  `MulAction.image_commensuratedMovedUnion_symmDiff`,
  `MulAction.symmDiff_sdiff_commensuratedMovedUnion_union_image`,
  `MulAction.uliftMulAction`: the `G`-invariant moved union `U_A = ⋃ h : G, ((h • A) ∆ A)`,
  its small-model equivariant bijection in the universe of `G`, and universe lifting.
* `MulAction.cosetTransversal`, `MulAction.cosetSchreierCocycle`,
  `MulAction.coinducedCosetAction`, `MulAction.IsTransfixed.of_finite_quotient`,
  `MulAction.IsTransfixed.of_coinducedCoset`: normalized left-coset transversal, Schreier cocycle,
  and finite-index ascent/descent of transfixed subsets.
* `MulAction.intHalfLine`, `MulAction.isCommensurated_intHalfLine`,
  `MulAction.commensuratingLength_intHalfLine`, `MulAction.isProperCommensurated_intHalfLine`,
  `MulAction.not_isTransfixed_intHalfLine`: the non-negative integer half-line `{x : ℤ | 0 ≤ x}`
  under translation by `Multiplicative ℤ`, satisfying `ℓ_ℕ(g) = |g.toAdd|`.
* `MulAction.exists_isCommensurated_and_not_isTransfixed`,
  `MulAction.exists_isProperCommensurated_and_not_isProperCommensurated`: non-vacuity and
  separation witnesses on nontrivial carriers.
-/

@[expose] public section

open Filter Topology
open scoped symmDiff Pointwise

universe u v w

namespace MulAction

/-! ### Commensurating actions, transfixing actions, and symmetric-difference length -/

section CommensuratingDefs

/-- A group `G` acting from the left on `S` commensurates `A : Set S` if `((g • A) ∆ A).Finite`
for every `g : G`. -/
def IsCommensurated (G : Type*) {S : Type*} [Group G] [MulAction G S] (A : Set S) : Prop :=
  ∀ g : G, ((g • A) ∆ A).Finite

/-- A group `G` acting from the left on `S` transfixes `A : Set S` if there exists a `G`-invariant
subset `B : Set S` (`g • b ∈ B` for all `g : G` and `b ∈ B`) such that `(A ∆ B).Finite`. -/
def IsTransfixed (G : Type*) {S : Type*} [Group G] [MulAction G S] (A : Set S) : Prop :=
  ∃ B : Set S, (∀ g : G, ∀ b ∈ B, g • b ∈ B) ∧ (A ∆ B).Finite

/-- The symmetric-difference commensurating length function `ℓ_A : G → ℕ` sending `g` to
`((g • A) ∆ A).ncard` (equal to `0` when `(g • A) ∆ A` is infinite and to its finite cardinality
when `G` commensurates `A`). -/
noncomputable def commensuratingLength {G S : Type*} [Group G] [MulAction G S]
    (A : Set S) (g : G) : ℕ :=
  ((g • A) ∆ A).ncard

end CommensuratingDefs

section Commensurating

variable {G S : Type*} [Group G] [MulAction G S]

/-- A subset `A` is `G`-commensurated iff `(g • A) ∆ A` is finite for all `g : G`. -/
@[grind =]
theorem isCommensurated_iff {A : Set S} :
    IsCommensurated G A ↔ ∀ g : G, ((g • A) ∆ A).Finite := Iff.rfl

/-- A subset `A` is `G`-transfixed iff `(A ∆ B).Finite` for some `G`-invariant `B`. -/
@[grind =]
theorem isTransfixed_iff {A : Set S} :
    IsTransfixed G A ↔ ∃ B : Set S, (∀ g : G, ∀ b ∈ B, g • b ∈ B) ∧ (A ∆ B).Finite := Iff.rfl

/-- Setwise characterization of `G`-invariance for a group action: closedness under `g • ·` is
equivalent to `g • B = B` for all `g : G`. -/
theorem forall_smul_mem_iff_smul_set_eq {B : Set S} :
    (∀ g : G, ∀ b ∈ B, g • b ∈ B) ↔ ∀ g : G, g • B = B := by
  refine ⟨fun hinv g ↦ Set.Subset.antisymm ?_ fun b hb ↦ ?_, fun heq g b hb ↦ ?_⟩
  · rintro _ ⟨b, hb, rfl⟩; exact hinv g b hb
  · exact ⟨g⁻¹ • b, hinv g⁻¹ b hb, smul_inv_smul g b⟩
  · rw [← heq g]; exact Set.smul_mem_smul_set hb

/-- Equivalence between `IsTransfixed G A` and the existence of `B : Set S` satisfying `g • B = B`
for all `g : G` with `(A ∆ B).Finite`. -/
theorem isTransfixed_iff_exists_smul_eq {A : Set S} :
    IsTransfixed G A ↔ ∃ B : Set S, (∀ g : G, g • B = B) ∧ (A ∆ B).Finite :=
  exists_congr fun _ ↦ and_congr_left' forall_smul_mem_iff_smul_set_eq

/-- Evaluation of `commensuratingLength A g` as `((g • A) ∆ A).ncard`. -/
@[grind =]
theorem commensuratingLength_apply (A : Set S) (g : G) :
    commensuratingLength A g = ((g • A) ∆ A).ncard := rfl

/-- Left translation by a group element distributes over set symmetric difference. -/
theorem smul_symmDiff (g : G) (A B : Set S) : g • (A ∆ B) = (g • A) ∆ (g • B) :=
  Set.smul_set_symmDiff

/-- Left translation by a group element preserves the `ncard` of any subset. -/
@[grind =]
theorem ncard_smul_set (g : G) (A : Set S) : (g • A).ncard = A.ncard :=
  Set.ncard_image_of_injective A (MulAction.injective g)

/-- Left translation by a group element preserves the `ncard` of symmetric differences. -/
@[simp, grind =]
theorem ncard_smul_symmDiff_smul (g : G) (A B : Set S) :
    ((g • A) ∆ (g • B)).ncard = (A ∆ B).ncard := by
  rw [← smul_symmDiff, ncard_smul_set]

/-- The empty set is commensurated by every group action. -/
@[simp]
theorem isCommensurated_empty : IsCommensurated G (∅ : Set S) := fun _ ↦ by simp

/-- The whole ambient set `Set.univ` is commensurated by every group action. -/
@[simp]
theorem isCommensurated_univ : IsCommensurated G (Set.univ : Set S) := fun _ ↦ by simp

/-- The empty set is transfixed by every group action. -/
@[simp]
theorem isTransfixed_empty : IsTransfixed G (∅ : Set S) :=
  ⟨∅, fun _ _ hb ↦ hb.elim, by simp⟩

/-- The whole ambient set `Set.univ` is transfixed by every group action. -/
@[simp]
theorem isTransfixed_univ : IsTransfixed G (Set.univ : Set S) :=
  ⟨Set.univ, fun _ _ _ ↦ Set.mem_univ _, by simp⟩

/-- Every `G`-invariant subset is transfixed by `G`. -/
theorem IsTransfixed.of_invariant {A : Set S} (hinv : ∀ g : G, ∀ a ∈ A, g • a ∈ A) :
    IsTransfixed G A :=
  ⟨A, hinv, by simp⟩

/-- Every finite subset of a `G`-set is transfixed by `G` (witnessed by `∅`). -/
theorem IsTransfixed.of_finite {A : Set S} (hA : A.Finite) : IsTransfixed G A :=
  ⟨∅, fun _ _ hb ↦ hb.elim, by rwa [← Set.bot_eq_empty, symmDiff_bot]⟩

/-- Every finite subset of a `G`-set is commensurated by `G`. -/
theorem IsCommensurated.of_finite {A : Set S} (hA : A.Finite) : IsCommensurated G A :=
  fun _ ↦ ((hA.map _).union hA).subset Set.symmDiff_subset_union

private theorem symmDiff_smul_subset_of_invariant {A B : Set S}
    (hinv : ∀ g : G, ∀ b ∈ B, g • b ∈ B) (g : G) :
    (g • A) ∆ A ⊆ g • (A ∆ B) ∪ (B ∆ A) := by
  have hgB : g • B = B := forall_smul_mem_iff_smul_set_eq.mp hinv g
  calc (g • A) ∆ A
      = ((g • A) ∆ (g • B)) ∆ ((g • B) ∆ A) := by
          rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    _ = (g • (A ∆ B)) ∆ (B ∆ A) := by rw [smul_symmDiff, hgB]
    _ ⊆ g • (A ∆ B) ∪ (B ∆ A) := Set.symmDiff_subset_union

/-- Every subset transfixed by `G` is commensurated by `G`. -/
theorem IsTransfixed.isCommensurated {A : Set S} (hA : IsTransfixed G A) :
    IsCommensurated G A := by
  obtain ⟨B, hinv, hfin⟩ := hA
  exact fun g ↦ ((hfin.image (g • ·)).union (symmDiff_comm A B ▸ hfin)).subset
    (symmDiff_smul_subset_of_invariant hinv g)

/-- Commensuration is invariant under finite symmetric perturbations of the subset. -/
theorem IsCommensurated.of_symmDiff_finite {A B : Set S} (hA : IsCommensurated G A)
    (hAB : (A ∆ B).Finite) : IsCommensurated G B := by
  intro g
  have h1 : (g • B) ∆ B = (g • (B ∆ A)) ∆ (((g • A) ∆ A) ∆ (A ∆ B)) := by
    rw [smul_symmDiff]
    grind
  refine (((symmDiff_comm A B ▸ hAB).image (g • ·)).union ((hA g).union hAB)).subset ?_
  rw [h1]
  exact Set.symmDiff_subset_union.trans (Set.union_subset_union_right _ Set.symmDiff_subset_union)

/-- Transfixing is invariant under finite symmetric perturbations of the subset. -/
theorem IsTransfixed.of_symmDiff_finite {A B : Set S} (hA : IsTransfixed G A)
    (hAB : (A ∆ B).Finite) : IsTransfixed G B := by
  obtain ⟨C, hinv, hAC⟩ := hA
  refine ⟨C, hinv, ((symmDiff_comm A B ▸ hAB).union hAC).subset ?_⟩
  rw [show B ∆ C = (B ∆ A) ∆ (A ∆ C) by rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]]
  exact Set.symmDiff_subset_union

/-- Commensuration pulls back along any group homomorphism via `MulAction.compHom`. -/
theorem IsCommensurated.compHom {G' : Type*} [Group G'] {A : Set S}
    (hA : IsCommensurated G A) (φ : G' →* G) :
    @IsCommensurated G' S _ (MulAction.compHom S φ) A :=
  fun g' ↦ hA (φ g')

/-- Transfixing pulls back along any group homomorphism via `MulAction.compHom`. -/
theorem IsTransfixed.compHom {G' : Type*} [Group G'] {A : Set S}
    (hA : IsTransfixed G A) (φ : G' →* G) :
    @IsTransfixed G' S _ (MulAction.compHom S φ) A := by
  obtain ⟨B, hinv, hfin⟩ := hA
  exact ⟨B, fun g' b hb ↦ hinv (φ g') b hb, hfin⟩

/-- Commensuration passes to subgroups `H ≤ G`. -/
theorem IsCommensurated.subgroup {A : Set S} (hA : IsCommensurated G A) (H : Subgroup G) :
    IsCommensurated H A :=
  fun h ↦ hA h.val

/-- Transfixing passes to subgroups `H ≤ G`. -/
theorem IsTransfixed.subgroup {A : Set S} (hA : IsTransfixed G A) (H : Subgroup G) :
    IsTransfixed H A := by
  obtain ⟨B, hinv, hfin⟩ := hA
  exact ⟨B, fun h b hb ↦ hinv h.val b hb, hfin⟩

/-- Monotonicity of commensuration along subgroup inclusions `H ≤ K`. -/
theorem IsCommensurated.of_le {H K : Subgroup G} (hHK : H ≤ K) {A : Set S}
    (hA : IsCommensurated K A) : IsCommensurated H A :=
  fun h ↦ hA ⟨h.val, hHK h.property⟩

/-- Monotonicity of transfixing along subgroup inclusions `H ≤ K`. -/
theorem IsTransfixed.of_le {H K : Subgroup G} (hHK : H ≤ K) {A : Set S}
    (hA : IsTransfixed K A) : IsTransfixed H A := by
  obtain ⟨B, hinv, hfin⟩ := hA
  exact ⟨B, fun h b hb ↦ hinv ⟨h.val, hHK h.property⟩ b hb, hfin⟩

/-! ### Subadditivity, symmetry, uniform boundedness, and asymptotics of `ℓ_A` -/

/-- The identity element has commensurating length zero. -/
@[simp, grind =]
theorem commensuratingLength_one (A : Set S) : commensuratingLength A (1 : G) = 0 := by
  simp [commensuratingLength_apply]

/-- The empty subset has commensurating length zero at every group element. -/
@[simp, grind =]
theorem commensuratingLength_empty (g : G) : commensuratingLength (∅ : Set S) g = 0 := by
  simp [commensuratingLength_apply]

/-- The whole carrier `Set.univ` has commensurating length zero at every group element. -/
@[simp, grind =]
theorem commensuratingLength_univ (g : G) : commensuratingLength (Set.univ : Set S) g = 0 := by
  simp [commensuratingLength_apply]

/-- Commensurating length pulls back unchanged along `MulAction.compHom`. -/
theorem commensuratingLength_compHom {G' : Type*} [Group G'] (φ : G' →* G) (A : Set S) (g' : G') :
    @commensuratingLength G' S _ (MulAction.compHom S φ) A g' = commensuratingLength A (φ g') :=
  rfl

/-- Commensurating length on a subgroup `H ≤ G` agrees with that on the ambient group `G`. -/
@[simp, grind =]
theorem commensuratingLength_subgroup (H : Subgroup G) (A : Set S) (h : H) :
    commensuratingLength A h = commensuratingLength A (h : G) :=
  rfl

/-- Commensurating length is symmetric under group inversion (`ℓ_A(g⁻¹) = ℓ_A(g)`). -/
@[simp, grind =]
theorem commensuratingLength_inv (A : Set S) (g : G) :
    commensuratingLength A g⁻¹ = commensuratingLength A g := by
  calc ((g⁻¹ • A) ∆ A).ncard
      = ((g • (g⁻¹ • A)) ∆ (g • A)).ncard := (ncard_smul_symmDiff_smul g (g⁻¹ • A) A).symm
    _ = (A ∆ (g • A)).ncard := by rw [smul_inv_smul]
    _ = ((g • A) ∆ A).ncard := by rw [symmDiff_comm]

/-- Triangle inequality (subadditivity) for commensurating length under `IsCommensurated G A`:
`ℓ_A(g * g') ≤ ℓ_A(g) + ℓ_A(g')`. -/
theorem commensuratingLength_mul_le {A : Set S} (hA : IsCommensurated G A) (g g' : G) :
    commensuratingLength A (g * g') ≤ commensuratingLength A g + commensuratingLength A g' := by
  have hsub : ((g * g') • A) ∆ A ⊆ g • ((g' • A) ∆ A) ∪ ((g • A) ∆ A) := by
    rw [show ((g * g') • A) ∆ A = (g • ((g' • A) ∆ A)) ∆ ((g • A) ∆ A) by
      rw [mul_smul, smul_symmDiff]; grind]
    exact Set.symmDiff_subset_union
  have hfin : (g • ((g' • A) ∆ A) ∪ ((g • A) ∆ A)).Finite :=
    ((hA g').image (g • ·)).union (hA g)
  calc commensuratingLength A (g * g')
      ≤ (g • ((g' • A) ∆ A) ∪ ((g • A) ∆ A)).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (g • ((g' • A) ∆ A)).ncard + ((g • A) ∆ A).ncard := Set.ncard_union_le _ _
    _ = commensuratingLength A g + commensuratingLength A g' := by
        rw [ncard_smul_set, add_comm]; rfl

/-- Natural-power submultiplicativity `ℓ_A(g ^ n) ≤ n * ℓ_A(g)` under `IsCommensurated G A`. -/
theorem commensuratingLength_pow_le {A : Set S} (hA : IsCommensurated G A) (g : G) (n : ℕ) :
    commensuratingLength A (g ^ n) ≤ n * commensuratingLength A g := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc commensuratingLength A (g ^ (n + 1))
        = commensuratingLength A (g ^ n * g) := by rw [pow_succ]
      _ ≤ commensuratingLength A (g ^ n) + commensuratingLength A g :=
          commensuratingLength_mul_le hA (g ^ n) g
      _ ≤ n * commensuratingLength A g + commensuratingLength A g := Nat.add_le_add_right ih _
      _ = (n + 1) * commensuratingLength A g := by rw [Nat.succ_mul]

/-- Integer-power submultiplicativity `ℓ_A(g ^ z) ≤ |z| * ℓ_A(g)` under `IsCommensurated G A`. -/
theorem commensuratingLength_zpow_le {A : Set S} (hA : IsCommensurated G A) (g : G) (z : ℤ) :
    commensuratingLength A (g ^ z) ≤ z.natAbs * commensuratingLength A g := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] using
      commensuratingLength_pow_le hA g n
  | negSucc n =>
    rw [zpow_negSucc, commensuratingLength_inv, Int.natAbs_negSucc]
    exact commensuratingLength_pow_le hA g (n + 1)

/-- Uniform upper bound `ℓ_A(g) ≤ 2 * (A ∆ B).ncard` whenever `B` is `G`-invariant and `A ∆ B` is
finite. -/
theorem commensuratingLength_le_two_mul_ncard_of_invariant {A B : Set S}
    (hinv : ∀ g : G, ∀ b ∈ B, g • b ∈ B) (hfin : (A ∆ B).Finite) (g : G) :
    commensuratingLength A g ≤ 2 * (A ∆ B).ncard := by
  have hufin : (g • (A ∆ B) ∪ (B ∆ A)).Finite :=
    (hfin.image (g • ·)).union (symmDiff_comm A B ▸ hfin)
  calc commensuratingLength A g
      ≤ (g • (A ∆ B) ∪ (B ∆ A)).ncard :=
          Set.ncard_le_ncard (symmDiff_smul_subset_of_invariant hinv g) hufin
    _ ≤ (g • (A ∆ B)).ncard + (B ∆ A).ncard := Set.ncard_union_le _ _
    _ = 2 * (A ∆ B).ncard := by rw [ncard_smul_set, symmDiff_comm B A, two_mul]

/-- Any subset transfixed by `G` has uniformly bounded commensurating length on `G`. -/
theorem IsTransfixed.exists_commensuratingLength_le {A : Set S} (hA : IsTransfixed G A) :
    ∃ M : ℕ, ∀ g : G, commensuratingLength A g ≤ M := by
  obtain ⟨B, hinv, hfin⟩ := hA
  exact ⟨2 * (A ∆ B).ncard, commensuratingLength_le_two_mul_ncard_of_invariant hinv hfin⟩

/-- Sublinear asymptotic vanishing: if the cyclic subgroup `Subgroup.zpowers g ≤ G` transfixes `A`,
then `(commensuratingLength A (g ^ n) : ℝ) / n → 0` as `n → ∞`. -/
theorem tendsto_commensuratingLength_pow_div_atTop {A : Set S} {g : G}
    (hg : IsTransfixed (Subgroup.zpowers g) A) :
    Tendsto (fun n : ℕ ↦ (commensuratingLength A (g ^ n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B, hinv, hfin⟩ := hg
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun n ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (A ∆ B).ncard : ℝ))
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle := commensuratingLength_le_two_mul_ncard_of_invariant hinv hfin
      (⟨g ^ n, Subgroup.npow_mem_zpowers g n⟩ : Subgroup.zpowers g)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hn_pos.le

end Commensurating

/-! ### Proper commensurated subsets and the moved-union small-model reduction -/

section MovedUnionDefs

/-- A subset `C : Set S` of a `K`-set is a *proper commensurated subset* if `K` commensurates `C`
and every level set `{k : K | commensuratingLength C k = n}` (`n : ℕ`) is finite. -/
def IsProperCommensurated (K : Type*) {S : Type*} [Group K] [MulAction K S] (C : Set S) : Prop :=
  IsCommensurated K C ∧ ∀ n : ℕ, {k : K | commensuratingLength C k = n}.Finite

/-- The union `U_A = ⋃ h : G, ((h • A) ∆ A)` of all symmetric-difference translates of `A`. -/
def commensuratedMovedUnion (G : Type*) {S : Type*} [Group G] [MulAction G S] (A : Set S) :
    Set S :=
  ⋃ h : G, ((h • A) ∆ A)

end MovedUnionDefs

section MovedUnion

variable {G : Type u} [Group G] {S : Type v} [MulAction G S]

/-- `C` is properly commensurated iff it is commensurated and each length fiber is finite. -/
@[grind =]
theorem isProperCommensurated_iff {K S : Type*} [Group K] [MulAction K S] {C : Set S} :
    IsProperCommensurated K C ↔
      IsCommensurated K C ∧ ∀ n : ℕ, {k : K | commensuratingLength C k = n}.Finite := Iff.rfl

/-- Definitional unfolding of `commensuratedMovedUnion G A`. -/
theorem commensuratedMovedUnion_def (A : Set S) :
    commensuratedMovedUnion G A = ⋃ h : G, ((h • A) ∆ A) := rfl

/-- Membership characterization for `commensuratedMovedUnion G A`. -/
@[simp, grind =]
theorem mem_commensuratedMovedUnion_iff {A : Set S} {x : S} :
    x ∈ commensuratedMovedUnion G A ↔ ∃ h : G, x ∈ (h • A) ∆ A :=
  Set.mem_iUnion

/-- The moved union `U_A = ⋃ h : G, ((h • A) ∆ A)` is `G`-invariant. -/
theorem smul_mem_commensuratedMovedUnion {A : Set S} (g : G) {x : S}
    (hx : x ∈ commensuratedMovedUnion G A) : g • x ∈ commensuratedMovedUnion G A := by
  obtain ⟨h, xh⟩ := Set.mem_iUnion.mp hx
  have hmem : g • x ∈ ((g * h) • A) ∆ (g • A) := by
    rw [mul_smul, ← smul_symmDiff]; exact Set.smul_mem_smul_set xh
  have hsub : ((g * h) • A) ∆ (g • A) ⊆ (((g * h) • A) ∆ A) ∪ ((g • A) ∆ A) := by
    rw [show ((g * h) • A) ∆ (g • A) = (((g * h) • A) ∆ A) ∆ ((g • A) ∆ A) by grind]
    exact Set.symmDiff_subset_union
  exact (hsub hmem).elim (fun h1 ↦ Set.mem_iUnion.mpr ⟨g * h, h1⟩)
    (fun h2 ↦ Set.mem_iUnion.mpr ⟨g, h2⟩)

/-- The unmoved core `A \ commensuratedMovedUnion G A` is `G`-invariant. -/
theorem smul_mem_sdiff_commensuratedMovedUnion {A : Set S} (g : G) {x : S}
    (hx : x ∈ A \ commensuratedMovedUnion G A) :
    g • x ∈ A \ commensuratedMovedUnion G A := by
  refine ⟨?_, fun hgx ↦ hx.2 (inv_smul_smul g x ▸ smul_mem_commensuratedMovedUnion g⁻¹ hgx)⟩
  by_contra hnotA
  exact hx.2 (Set.mem_iUnion.mpr ⟨g⁻¹, Or.inr ⟨hx.1, fun ha ↦ hnotA (by
    rcases Set.mem_smul_set.mp ha with ⟨a, haA, hga⟩
    rwa [← hga, smul_inv_smul])⟩⟩)

/-- When `G` commensurates `A`, `↥(commensuratedMovedUnion G A)` is the image of a subset of
`G × ULift.{u} ℕ`. -/
theorem exists_surjective_commensuratedMovedUnion {A : Set S} (hA : IsCommensurated G A) :
    ∃ (D : Set (G × ULift.{u} ℕ)) (π : D → ↥(commensuratedMovedUnion G A)),
      Function.Surjective π := by
  classical
  have hfin : ∀ h : G, ∃ (n : ℕ) (e : ↥((h • A) ∆ A) ≃ Fin n), True := fun h ↦ by
    have : Finite ↥((h • A) ∆ A) := (hA h).to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥((h • A) ∆ A)
    exact ⟨n, e, trivial⟩
  choose n fn _ using hfin
  let D : Set (G × ULift.{u} ℕ) := {p | p.2.down < n p.1}
  let π : D → ↥(commensuratedMovedUnion G A) := fun ⟨⟨h, ⟨k⟩⟩, hk⟩ ↦
    let x := (fn h).symm ⟨k, hk⟩
    ⟨x.val, Set.mem_iUnion.mpr ⟨h, x.property⟩⟩
  refine ⟨D, π, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨h, hyh⟩ := Set.mem_iUnion.mp hy
  let i := fn h ⟨y, hyh⟩
  refine ⟨⟨⟨h, ⟨i.val⟩⟩, i.isLt⟩, Subtype.ext ?_⟩
  change ((fn h).symm (fn h ⟨y, hyh⟩)).val = y
  rw [Equiv.symm_apply_apply]

/-- Cardinality bound `|U_A| ≤ |G × ℕ|` for the moved union of a commensurated subset. -/
theorem card_commensuratedMovedUnion_le {A : Set S} (hA : IsCommensurated G A) :
    Cardinal.lift.{u, v} (Cardinal.mk ↥(commensuratedMovedUnion G A)) ≤
      Cardinal.lift.{v, u} (Cardinal.mk (G × ULift.{u} ℕ)) := by
  obtain ⟨D, π, hπ⟩ := exists_surjective_commensuratedMovedUnion hA
  exact (Cardinal.lift_mk_le_lift_mk_of_surjective hπ).trans
    (Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective))

/-- Small-model realization of `commensuratedMovedUnion G A`: when `G : Type u` commensurates
`A : Set S` (`S : Type v`), there exist a `G`-set `Q : Type u` in the universe of `G` and a
`G`-equivariant bijection `e : Q ≃ ↥(commensuratedMovedUnion G A)`. -/
theorem exists_small_equiv_commensuratedMovedUnion {A : Set S} (hA : IsCommensurated G A) :
    ∃ (Q : Type u) (_ : MulAction G Q) (e : Q ≃ ↥(commensuratedMovedUnion G A)),
      ∀ (g : G) (q : Q), e (g • q) =
        ⟨g • (e q).val, smul_mem_commensuratedMovedUnion g (e q).property⟩ := by
  obtain ⟨D, π, hπ⟩ := exists_surjective_commensuratedMovedUnion hA
  let Q : Type u := Quotient (Setoid.ker π)
  let toU : Q → ↥(commensuratedMovedUnion G A) := Quotient.lift π fun _ _ h ↦ h
  have hbij : Function.Bijective toU :=
    ⟨Quotient.ind₂ fun _ _ h ↦ Quotient.sound h, fun y ↦
      let ⟨d, hd⟩ := hπ y; ⟨Quotient.mk _ d, hd⟩⟩
  let e : Q ≃ ↥(commensuratedMovedUnion G A) := Equiv.ofBijective toU hbij
  let smulQ : G → Q → Q := fun g q ↦
    e.symm ⟨g • (e q).val, smul_mem_commensuratedMovedUnion g (e q).property⟩
  let actG : MulAction G Q :=
    { smul := smulQ
      one_smul := fun q ↦ e.injective <| by
        change e (e.symm _) = e q
        rw [Equiv.apply_symm_apply]; exact Subtype.ext (one_smul G (e q).val)
      mul_smul := fun g₁ g₂ q ↦ e.injective <| by
        change e (e.symm ⟨(g₁ * g₂) • (e q).val, _⟩) = e (e.symm ⟨g₁ • (e (e.symm _)).val, _⟩)
        simp only [Equiv.apply_symm_apply]; exact Subtype.ext (mul_smul g₁ g₂ (e q).val) }
  exact ⟨Q, actG, e, fun _ _ ↦ Equiv.apply_symm_apply e _⟩

/-- Under any `G`-equivariant bijection `e : Q ≃ ↥(commensuratedMovedUnion G A)`, the symmetric
difference `(g • A_Q) ∆ A_Q` of the pulled-back subset `A_Q = {q : Q | (e q).1 ∈ A}` maps
bijectively onto `(g • A) ∆ A`. -/
theorem image_commensuratedMovedUnion_symmDiff {A : Set S} {Q : Type u} [MulAction G Q]
    (e : Q ≃ ↥(commensuratedMovedUnion G A))
    (he : ∀ (g : G) (q : Q),
      e (g • q) = ⟨g • (e q).val, smul_mem_commensuratedMovedUnion g (e q).property⟩)
    (g : G) :
    Subtype.val '' (e '' ((g • {q : Q | (e q).val ∈ A}) ∆ {q : Q | (e q).val ∈ A})) =
      (g • A) ∆ A := by
  let U := commensuratedMovedUnion G A
  ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rcases hq with ⟨⟨q', hq', rfl⟩, hnot⟩ | ⟨hq, hnot⟩
    · exact Or.inl ⟨⟨(e q').val, hq', by rw [he]⟩, hnot⟩
    · refine Or.inr ⟨hq, fun ⟨a, ha, hga⟩ ↦ hnot ?_⟩
      have hga_eq : g • a = (e q).val := hga
      have haU : a ∈ U := by
        rw [← inv_smul_smul g a, hga_eq]
        exact smul_mem_commensuratedMovedUnion g⁻¹ (e q).property
      refine ⟨e.symm ⟨a, haU⟩, ?_, e.injective ?_⟩
      · change (e (e.symm ⟨a, haU⟩)).val ∈ A; simpa [Equiv.apply_symm_apply] using ha
      · rw [he, Equiv.apply_symm_apply]; exact Subtype.ext hga
  · intro hx
    have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨g, hx⟩
    refine ⟨⟨x, hxU⟩, ⟨e.symm ⟨x, hxU⟩, ?_, Equiv.apply_symm_apply e _⟩, rfl⟩
    rcases hx with ⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨hxA, hnot⟩
    · have haU : a ∈ U := inv_smul_smul g a ▸ smul_mem_commensuratedMovedUnion g⁻¹ hxU
      refine Or.inl ⟨⟨e.symm ⟨a, haU⟩, ?_, e.injective ?_⟩, ?_⟩
      · change (e (e.symm ⟨a, haU⟩)).val ∈ A; simpa [Equiv.apply_symm_apply] using ha
      · rw [he]; simp only [Equiv.apply_symm_apply]
      · change (e (e.symm ⟨g • a, hxU⟩)).val ∉ A; simpa [Equiv.apply_symm_apply] using hnot
    · refine Or.inr ⟨?_, fun ⟨q', hq', hq'_eq⟩ ↦ hnot ⟨(e q').val, hq', ?_⟩⟩
      · change (e (e.symm ⟨x, hxU⟩)).val ∈ A; simpa [Equiv.apply_symm_apply] using hxA
      · have := congrArg (fun q ↦ (e q).val) hq'_eq
        simpa [he, Equiv.apply_symm_apply] using this

/-- Under any bijection `e : Q ≃ ↥(commensuratedMovedUnion G A)` and any `B_Q : Set Q`, extending
`B₀ = Subtype.val '' (e '' B_Q)` by the unmoved core `A \ commensuratedMovedUnion G A` preserves
symmetric difference with `A`:
`A ∆ ((A \ U_A) ∪ Subtype.val '' (e '' B_Q)) = Subtype.val '' (e '' ({q | (e q).1 ∈ A} ∆ B_Q))`. -/
theorem symmDiff_sdiff_commensuratedMovedUnion_union_image {A : Set S} {Q : Type u}
    (e : Q ≃ ↥(commensuratedMovedUnion G A)) (B_Q : Set Q) :
    A ∆ ((A \ commensuratedMovedUnion G A) ∪ Subtype.val '' (e '' B_Q)) =
      Subtype.val '' (e '' ({q : Q | (e q).val ∈ A} ∆ B_Q)) := by
  let U := commensuratedMovedUnion G A
  let A_Q : Set Q := {q : Q | (e q).val ∈ A}
  let B₀ : Set S := Subtype.val '' (e '' B_Q)
  let B : Set S := (A \ U) ∪ B₀
  change A ∆ B = Subtype.val '' (e '' (A_Q ∆ B_Q))
  ext x
  constructor
  · intro hx
    have hxU : x ∈ U := by
      by_contra hxnotU
      rcases hx with ⟨hxA, hxnotB⟩ | ⟨⟨hxA, _⟩ | ⟨w, _, rfl⟩, hxnotA⟩
      · exact hxnotB (Or.inl ⟨hxA, hxnotU⟩)
      · exact hxnotA hxA
      · exact hxnotU w.property
    refine ⟨⟨x, hxU⟩, ⟨e.symm ⟨x, hxU⟩, ?_, Equiv.apply_symm_apply e _⟩, rfl⟩
    have hAQ_iff : e.symm ⟨x, hxU⟩ ∈ A_Q ↔ x ∈ A := by
      change (e (e.symm ⟨x, hxU⟩)).val ∈ A ↔ x ∈ A; simp [Equiv.apply_symm_apply]
    have hBQ_iff : e.symm ⟨x, hxU⟩ ∈ B_Q ↔ x ∈ B₀ := by
      refine ⟨fun hm ↦ ⟨⟨x, hxU⟩, ⟨e.symm ⟨x, hxU⟩, hm, Equiv.apply_symm_apply e _⟩, rfl⟩, ?_⟩
      rintro ⟨w, ⟨q, hq, rfl⟩, hval⟩
      have hw : e q = ⟨x, hxU⟩ := Subtype.ext hval
      rw [← hw, Equiv.symm_apply_apply]
      exact hq
    rcases hx with ⟨hxA, hxnotB⟩ | ⟨⟨hxA, _⟩ | hxB0, hxnotA⟩
    · exact Or.inl ⟨hAQ_iff.mpr hxA, fun hm ↦ hxnotB (Or.inr (hBQ_iff.mp hm))⟩
    · exact absurd hxA hxnotA
    · exact Or.inr ⟨hBQ_iff.mpr hxB0, fun hm ↦ hxnotA (hAQ_iff.mp hm)⟩
  · rintro ⟨⟨x, hxU⟩, ⟨q, hq, hqe⟩, rfl⟩
    have hqx : (e q).val = x := congrArg Subtype.val hqe
    have hB0_iff : x ∈ B₀ ↔ q ∈ B_Q := by
      refine ⟨?_, fun hm ↦ ⟨e q, ⟨q, hm, rfl⟩, hqx⟩⟩
      rintro ⟨_, ⟨q', hq', rfl⟩, hval⟩
      exact e.injective (Subtype.ext (hval.trans hqx.symm)) ▸ hq'
    rcases hq with ⟨hqA, hqnotB⟩ | ⟨hqB, hqnotA⟩
    · refine Or.inl ⟨hqx ▸ hqA, ?_⟩
      rintro (⟨_, hnU⟩ | hxB0)
      · exact hnU hxU
      · exact hqnotB (hB0_iff.mp hxB0)
    · refine Or.inr ⟨Or.inr (hB0_iff.mpr hqB), fun hxA ↦ hqnotA ?_⟩
      change (e q).val ∈ A
      rwa [hqx]

/-- Under any `G`-equivariant bijection `e : Q ≃ ↥(commensuratedMovedUnion G A)`, the pulled-back
subset `A_Q = {q : Q | (e q).1 ∈ A}` has the exact same commensurating length function on `G` as
`A`. -/
theorem commensuratingLength_movedUnion_preimage {A : Set S} {Q : Type u} [MulAction G Q]
    (e : Q ≃ ↥(commensuratedMovedUnion G A))
    (he : ∀ (g : G) (q : Q),
      e (g • q) = ⟨g • (e q).val, smul_mem_commensuratedMovedUnion g (e q).property⟩)
    (g : G) :
    commensuratingLength {q : Q | (e q).val ∈ A} g = commensuratingLength A g := by
  rw [commensuratingLength_apply, commensuratingLength_apply,
    ← image_commensuratedMovedUnion_symmDiff e he g,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ e.injective]

/-- Under any `G`-equivariant bijection `e : Q ≃ ↥(commensuratedMovedUnion G A)`, `G` commensurates
`{q : Q | (e q).1 ∈ A}` whenever `G` commensurates `A`. -/
theorem IsCommensurated.movedUnion_preimage {A : Set S} (hA : IsCommensurated G A)
    {Q : Type u} [MulAction G Q] (e : Q ≃ ↥(commensuratedMovedUnion G A))
    (he : ∀ (g : G) (q : Q),
      e (g • q) = ⟨g • (e q).val, smul_mem_commensuratedMovedUnion g (e q).property⟩) :
    IsCommensurated G {q : Q | (e q).val ∈ A} := fun g ↦ by
  refine Set.Finite.of_finite_image ?_ (Subtype.val_injective.comp e.injective).injOn
  rw [Set.image_comp, image_commensuratedMovedUnion_symmDiff e he g]
  exact hA g

end MovedUnion

section ULiftAction

/-- Universe-lifted left `G`-action on `ULift.{w} S` induced by `MulAction G S`. -/
@[instance_reducible]
def uliftMulAction (G : Type*) [Group G] (S : Type*) [MulAction G S] :
    MulAction G (ULift.{w} S) where
  smul g x := ULift.up (g • x.down)
  one_smul x := congrArg ULift.up (one_smul G x.down)
  mul_smul g₁ g₂ x := congrArg ULift.up (mul_smul g₁ g₂ x.down)

/-- Under `uliftMulAction`, `ULift.up '' C` is proper commensurated whenever `C` is. -/
theorem IsProperCommensurated.ulift_image {K S : Type*} [Group K] [MulAction K S]
    {C : Set S} (hC : IsProperCommensurated K C) :
    @IsProperCommensurated K (ULift.{w} S) _ (uliftMulAction K S) (ULift.up '' C) := by
  let _ : MulAction K (ULift.{w} S) := uliftMulAction.{w} K S
  let C' : Set (ULift.{w} S) := ULift.up '' C
  have hsymm (k : K) : (k • C') ∆ C' = ULift.up '' ((k • C) ∆ C) := by
    have hsmul : k • C' = ULift.up '' (k • C) := by
      ext ⟨x⟩
      constructor
      · rintro ⟨⟨y⟩, ⟨z, hz, hzy⟩, hxy⟩
        obtain rfl : z = y := ULift.up.inj hzy
        exact ⟨k • z, ⟨z, hz, rfl⟩, hxy⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hxz⟩
        exact ⟨ULift.up z, ⟨z, hz, rfl⟩, hxz⟩
    rw [hsmul, ← Set.image_symmDiff ULift.up_injective]
  refine ⟨fun k ↦ by rw [hsymm k]; exact (hC.1 k).image _, fun n ↦ ?_⟩
  have hlen : ∀ k : K, @commensuratingLength K (ULift.{w} S) _ (uliftMulAction K S) C' k =
      commensuratingLength C k := fun k ↦ by
    change ((k • C') ∆ C').ncard = ((k • C) ∆ C).ncard
    rw [hsymm k, Set.ncard_image_of_injective _ ULift.up_injective]
  exact (hC.2 n).subset fun k hk ↦ (hlen k).symm.trans hk

end ULiftAction

/-! ### Normalized left-coset transversal, Schreier cocycle, and coinduced `G`-set -/

section CosetCoinduced

/-- Normalized left-coset representative sending the identity coset `(1 : G) : G ⧸ H` to `1 : G`. -/
noncomputable def cosetTransversal {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) : G := by
  classical
  exact if q = ((1 : G) : G ⧸ H) then 1 else Quotient.out q

/-- The coset transversal `cosetTransversal H` is a section of `G → G ⧸ H`. -/
@[simp, grind =]
theorem mk_cosetTransversal {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    ((cosetTransversal H q : G) : G ⧸ H) = q := by
  classical
  dsimp only [cosetTransversal]
  split_ifs with hq
  · exact hq.symm
  · exact Quotient.out_eq' q

/-- The normalized transversal representative of `1 : G ⧸ H` is `1`. -/
@[simp, grind =]
theorem cosetTransversal_one {G : Type u} [Group G] (H : Subgroup G) :
    cosetTransversal H ((1 : G) : G ⧸ H) = 1 := by
  classical
  simp [cosetTransversal]

/-- Coset representative membership law `r(g • q)⁻¹ * (g * r(q)) ∈ H`. -/
theorem inv_cosetTransversal_smul_mul_mem {G : Type u} [Group G] (H : Subgroup G)
    (g : G) (q : G ⧸ H) :
    (cosetTransversal H (g • q))⁻¹ * (g * cosetTransversal H q) ∈ H := by
  have h2 : ((g * cosetTransversal H q : G) : G ⧸ H) = g • q := by
    change g • ((cosetTransversal H q : G) : G ⧸ H) = g • q; rw [mk_cosetTransversal]
  exact QuotientGroup.eq.mp ((mk_cosetTransversal H (g • q)).trans h2.symm)

/-- The Schreier left-coset cocycle `h_{g, q} = r(g • q)⁻¹ * g * r(q) ∈ H` associated with
`cosetTransversal H`. -/
noncomputable def cosetSchreierCocycle {G : Type u} [Group G] (H : Subgroup G)
    (g : G) (q : G ⧸ H) : H :=
  ⟨(cosetTransversal H (g • q))⁻¹ * (g * cosetTransversal H q),
    inv_cosetTransversal_smul_mul_mem H g q⟩

/-- The coset Schreier cocycle vanishes (`= 1`) at `1 : G`. -/
@[simp, grind =]
theorem cosetSchreierCocycle_one {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    cosetSchreierCocycle H 1 q = 1 := by ext; simp [cosetSchreierCocycle]

/-- Multiplicative Schreier cocycle identity `h_{g₁ g₂, q} = h_{g₁, g₂ • q} * h_{g₂, q}`. -/
theorem cosetSchreierCocycle_mul {G : Type u} [Group G] (H : Subgroup G)
    (g₁ g₂ : G) (q : G ⧸ H) :
    cosetSchreierCocycle H (g₁ * g₂) q =
      cosetSchreierCocycle H g₁ (g₂ • q) * cosetSchreierCocycle H g₂ q := by
  apply Subtype.ext
  simp only [cosetSchreierCocycle, Subgroup.coe_mul, mul_smul, ← mul_assoc, mul_inv_cancel_right]

/-- On the identity coset, the coset Schreier cocycle of `h ∈ H` equals `h`. -/
@[simp, grind =]
theorem cosetSchreierCocycle_mem_one {G : Type u} [Group G] (H : Subgroup G) (h : H) :
    cosetSchreierCocycle H (h : G) ((1 : G) : G ⧸ H) = h := by
  have hsmul : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    QuotientGroup.eq.mpr (by simp)
  ext; simp [cosetSchreierCocycle, hsmul, cosetTransversal_one]

/-- The induced `G`-action on `(G ⧸ H) × S` twisted by `cosetSchreierCocycle H`. -/
@[instance_reducible]
noncomputable def coinducedCosetAction {G : Type u} [Group G] (H : Subgroup G)
    (S : Type*) [MulAction H S] : MulAction G ((G ⧸ H) × S) where
  smul g p := (g • p.1, cosetSchreierCocycle H g p.1 • p.2)
  one_smul := fun ⟨q, s⟩ ↦ Prod.ext (one_smul G q)
    (by change cosetSchreierCocycle H 1 q • s = s; rw [cosetSchreierCocycle_one, one_smul])
  mul_smul := fun g₁ g₂ ⟨q, s⟩ ↦ Prod.ext (mul_smul g₁ g₂ q)
    (by
      change cosetSchreierCocycle H (g₁ * g₂) q • s =
        cosetSchreierCocycle H g₁ (g₂ • q) • cosetSchreierCocycle H g₂ q • s
      rw [cosetSchreierCocycle_mul, mul_smul])

/-- When `G ⧸ H` is finite and `H` commensurates `A : Set S`, `G` commensurates `{p | p.2 ∈ A}`
under `coinducedCosetAction H S`. -/
theorem IsCommensurated.coinducedCoset {G : Type u} [Group G] {H : Subgroup G}
    [Finite (G ⧸ H)] {S : Type*} [MulAction H S] {A : Set S} (hA : IsCommensurated H A) :
    @IsCommensurated G ((G ⧸ H) × S) _ (coinducedCosetAction H S) {p | p.2 ∈ A} := by
  let _ : MulAction G ((G ⧸ H) × S) := coinducedCosetAction H S
  let A_tilde : Set ((G ⧸ H) × S) := {p | p.2 ∈ A}
  intro g
  refine (Set.finite_iUnion fun q' : G ⧸ H ↦ (Set.finite_singleton q').prod
    (hA (cosetSchreierCocycle H g (g⁻¹ • q')))).subset ?_
  rintro ⟨q', s⟩ hp
  refine Set.mem_iUnion.mpr ⟨q', rfl, ?_⟩
  change (⟨q', s⟩ ∈ g • A_tilde ∧ s ∉ A) ∨ (s ∈ A ∧ ⟨q', s⟩ ∉ g • A_tilde) at hp
  have hmem_iff : (⟨q', s⟩ : (G ⧸ H) × S) ∈ g • A_tilde ↔
      s ∈ cosetSchreierCocycle H g (g⁻¹ • q') • A :=
    ⟨fun ⟨⟨q, a⟩, ha, heq⟩ ↦ by
      have hfst : g • q = q' := congrArg Prod.fst heq
      have hsnd : cosetSchreierCocycle H g q • a = s := congrArg Prod.snd heq
      have hqq' : q = g⁻¹ • q' := by rw [← hfst, inv_smul_smul]
      subst hqq'; exact ⟨a, ha, hsnd⟩,
     fun ⟨a, ha, has⟩ ↦ ⟨(g⁻¹ • q', a), ha, Prod.ext (smul_inv_smul g q') has⟩⟩
  rwa [hmem_iff] at hp

/-- Finite-index coset ascent of transfixing: if `G ⧸ H` is finite, `G` commensurates `A`, and
`H` transfixes `A`, then `G` transfixes `A` (via `⋃ q : G ⧸ H, cosetTransversal H q • B₀`).
-/
theorem IsTransfixed.of_finite_quotient {G : Type u} [Group G] {H : Subgroup G}
    [Finite (G ⧸ H)] {S : Type*} [MulAction G S] {A : Set S}
    (hA : IsCommensurated G A) (hHA : IsTransfixed H A) : IsTransfixed G A := by
  obtain ⟨B₀, hB0_inv, hAB0⟩ := hHA
  have hB0_comm : IsCommensurated G B₀ := hA.of_symmDiff_finite hAB0
  let B : Set S := ⋃ q : G ⧸ H, cosetTransversal H q • B₀
  have hB_eq_iUnion : B = ⋃ g : G, g • B₀ := by
    ext x
    simp only [B, Set.mem_iUnion]
    refine ⟨fun ⟨q, hx⟩ ↦ ⟨cosetTransversal H q, hx⟩, fun ⟨g, hx⟩ ↦ ⟨(g : G ⧸ H), ?_⟩⟩
    let h : H := ⟨(cosetTransversal H (g : G ⧸ H))⁻¹ * g,
      QuotientGroup.eq.mp (mk_cosetTransversal H (g : G ⧸ H))⟩
    have hg_eq : g = cosetTransversal H (g : G ⧸ H) * (h : G) := by simp [h]
    have hhB0 : (h : G) • B₀ = B₀ := forall_smul_mem_iff_smul_set_eq.mp hB0_inv h
    rwa [hg_eq, mul_smul, hhB0] at hx
  have hB_inv : ∀ g : G, ∀ b ∈ B, g • b ∈ B := fun g b hb ↦ by
    rw [hB_eq_iUnion] at hb ⊢
    obtain ⟨g', hb'⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨g * g', by rw [mul_smul]; exact Set.smul_mem_smul_set hb'⟩
  have hB0B_fin : (B₀ ∆ B).Finite :=
    (Set.finite_iUnion fun q : G ⧸ H ↦ hB0_comm (cosetTransversal H q)).subset fun x hx ↦ by
      rcases hx with ⟨hxB0, hxnotB⟩ | ⟨hxB, hxnotB0⟩
      · exact absurd (Set.mem_iUnion.mpr ⟨((1 : G) : G ⧸ H), by simpa using hxB0⟩) hxnotB
      · obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hxB
        exact Set.mem_iUnion.mpr ⟨q, Or.inl ⟨hxq, hxnotB0⟩⟩
  refine ⟨B, hB_inv, (hAB0.union hB0B_fin).subset ?_⟩
  rw [show A ∆ B = (A ∆ B₀) ∆ (B₀ ∆ B) by rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]]
  exact Set.symmDiff_subset_union

/-- Finite-index coinduced descent of transfixing: if `G` transfixes `{p | p.2 ∈ A}` under
`coinducedCosetAction H S`, then `H` transfixes `A` (by pulling back along `s ↦ (1, s)`). -/
theorem IsTransfixed.of_coinducedCoset {G : Type u} [Group G] {H : Subgroup G}
    {S : Type*} [MulAction H S] {A : Set S}
    (hG : @IsTransfixed G ((G ⧸ H) × S) _ (coinducedCosetAction H S) {p | p.2 ∈ A}) :
    IsTransfixed H A := by
  let _ : MulAction G ((G ⧸ H) × S) := coinducedCosetAction H S
  obtain ⟨B_tilde, hBtilde_inv, hBtilde_fin⟩ := hG
  let ι : S → (G ⧸ H) × S := fun s ↦ (((1 : G) : G ⧸ H), s)
  have hι_inj : Function.Injective ι := fun _ _ h ↦ congrArg Prod.snd h
  have hι_equiv : ∀ (h : H) (s : S), ι (h • s) = (h : G) • ι s := fun h s ↦ by
    have hq : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
      QuotientGroup.eq.mpr (by simp)
    exact Prod.ext hq.symm
      (by change h • s = cosetSchreierCocycle H (h : G) ((1 : G) : G ⧸ H) • s; simp)
  refine ⟨ι ⁻¹' B_tilde, fun h b hb ↦ ?_, hBtilde_fin.preimage hι_inj.injOn⟩
  change ι (h • b) ∈ B_tilde
  rw [hι_equiv]; exact hBtilde_inv (h : G) (ι b) hb

end CosetCoinduced

/-! ### The `ℤ` half-line under integer translation and nontrivial separation witnesses -/

section IntHalfLineAndWitnesses

/-- The non-negative integer half-line `{x : ℤ | 0 ≤ x}`, acted upon by `Multiplicative ℤ` via
integer translation `g • x = g.toAdd + x`. -/
def intHalfLine : Set ℤ := {x : ℤ | 0 ≤ x}

/-- Definitional unfolding of `intHalfLine` as `{x : ℤ | 0 ≤ x}`. -/
theorem intHalfLine_def : intHalfLine = {x : ℤ | 0 ≤ x} := rfl

/-- An integer lies in `intHalfLine` iff `0 ≤ x`. -/
@[simp, grind =]
theorem mem_intHalfLine_iff {x : ℤ} : x ∈ intHalfLine ↔ 0 ≤ x := Iff.rfl

private theorem intHalfLine_symmDiff_finite_and_ncard (g : Multiplicative ℤ) :
    ((g • intHalfLine) ∆ intHalfLine).Finite ∧
      commensuratingLength intHalfLine g = g.toAdd.natAbs := by
  have hsmul : ∀ x : ℤ, g⁻¹ • x = -g.toAdd + x := fun _ ↦ rfl
  rcases le_or_gt 0 g.toAdd with hk | hk
  · let F : Finset ℤ :=
      (Finset.range g.toAdd.natAbs).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩
    have heq : (g • intHalfLine) ∆ intHalfLine = (F : Set ℤ) := by
      ext x
      simp only [Set.mem_symmDiff, mem_intHalfLine_iff, Set.mem_smul_set_iff_inv_smul_mem,
        hsmul, F, Finset.coe_map, Finset.coe_range, Set.mem_image]
      refine ⟨fun _ ↦ ⟨x.toNat, by change x.toNat < g.toAdd.natAbs; omega,
        Int.toNat_of_nonneg (by omega)⟩, ?_⟩
      rintro ⟨n, hn, rfl⟩
      simp only [Set.mem_Iio] at hn
      change (-g.toAdd + (n : ℤ) ≥ 0 ∧ ¬ (0 : ℤ) ≤ n) ∨
        ((0 : ℤ) ≤ n ∧ ¬ (0 : ℤ) ≤ -g.toAdd + n)
      omega
    exact ⟨heq ▸ Finset.finite_toSet F, by
      rw [commensuratingLength_apply, heq, Set.ncard_coe_finset]; simp [F]⟩
  · let F : Finset ℤ := (Finset.range g.toAdd.natAbs).map
      ⟨fun n : ℕ ↦ g.toAdd + (n : ℤ), fun _ _ hab ↦ Nat.cast_injective (add_left_cancel hab)⟩
    have heq : (g • intHalfLine) ∆ intHalfLine = (F : Set ℤ) := by
      ext x
      simp only [Set.mem_symmDiff, mem_intHalfLine_iff, Set.mem_smul_set_iff_inv_smul_mem,
        hsmul, F, Finset.coe_map, Finset.coe_range, Set.mem_image]
      refine ⟨fun _ ↦ ⟨(x - g.toAdd).toNat,
        by change (x - g.toAdd).toNat < g.toAdd.natAbs; omega,
        by change g.toAdd + ((x - g.toAdd).toNat : ℤ) = x; omega⟩, ?_⟩
      rintro ⟨n, hn, rfl⟩
      simp only [Set.mem_Iio] at hn
      change (-g.toAdd + (g.toAdd + (n : ℤ)) ≥ 0 ∧ ¬ (0 : ℤ) ≤ g.toAdd + n) ∨
        ((0 : ℤ) ≤ g.toAdd + n ∧ ¬ (0 : ℤ) ≤ -g.toAdd + (g.toAdd + n))
      omega
    exact ⟨heq ▸ Finset.finite_toSet F, by
      rw [commensuratingLength_apply, heq, Set.ncard_coe_finset]; simp [F]⟩

/-- Under integer translation on `ℤ`, `Multiplicative ℤ` commensurates `intHalfLine`. -/
theorem isCommensurated_intHalfLine :
    IsCommensurated (Multiplicative ℤ) intHalfLine :=
  fun g ↦ (intHalfLine_symmDiff_finite_and_ncard g).1

/-- Exact commensurating length on the integer half-line: `ℓ_ℕ(g) = |g.toAdd|` for every
`g : Multiplicative ℤ`. -/
@[simp, grind =]
theorem commensuratingLength_intHalfLine (g : Multiplicative ℤ) :
    commensuratingLength intHalfLine g = g.toAdd.natAbs :=
  (intHalfLine_symmDiff_finite_and_ncard g).2

/-- The half-line `intHalfLine : Set ℤ` is a proper commensurated subset for `Multiplicative ℤ`. -/
theorem isProperCommensurated_intHalfLine :
    IsProperCommensurated (Multiplicative ℤ) intHalfLine := by
  refine ⟨isCommensurated_intHalfLine, fun n ↦ ?_⟩
  refine ({Multiplicative.ofAdd (n : ℤ), Multiplicative.ofAdd (-(n : ℤ))} :
      Set (Multiplicative ℤ)).toFinite.subset fun g hg ↦ ?_
  simp only [Set.mem_ofPred_eq, commensuratingLength_intHalfLine] at hg
  rcases Int.natAbs_eq g.toAdd with hpos | hneg
  · exact Or.inl (Multiplicative.toAdd.injective (by rw [hpos, hg, toAdd_ofAdd]))
  · exact Or.inr (Multiplicative.toAdd.injective (by rw [hneg, hg, toAdd_ofAdd]))

/-- The infinite cyclic group `Multiplicative ℤ` fails to transfix `intHalfLine`. -/
theorem not_isTransfixed_intHalfLine :
    ¬ IsTransfixed (Multiplicative ℤ) intHalfLine := by
  intro htrans
  obtain ⟨M, hM⟩ := htrans.exists_commensuratingLength_le
  have h := hM (Multiplicative.ofAdd ((M : ℤ) + 1))
  rw [commensuratingLength_intHalfLine, toAdd_ofAdd] at h
  omega

/-- Nontrivial separation witness on `(Multiplicative ℤ, ℤ)` for `IsCommensurated` versus
`IsTransfixed`: `intHalfLine` is commensurated by `Multiplicative ℤ`, yet not transfixed by
`Multiplicative ℤ`. -/
theorem exists_isCommensurated_and_not_isTransfixed :
    ∃ A : Set ℤ, IsCommensurated (Multiplicative ℤ) A ∧
      ¬ IsTransfixed (Multiplicative ℤ) A :=
  ⟨intHalfLine, isCommensurated_intHalfLine, not_isTransfixed_intHalfLine⟩

/-- Nontrivial separation witness on `(Multiplicative ℤ, ℤ)` for `IsProperCommensurated`:
`intHalfLine` is a proper commensurated subset, whereas `∅ : Set ℤ` is commensurated but not proper
(its zero-length level set is the entire infinite group `Multiplicative ℤ`). -/
theorem exists_isProperCommensurated_and_not_isProperCommensurated :
    (∃ C : Set ℤ, IsProperCommensurated (Multiplicative ℤ) C) ∧
      ∃ C : Set ℤ, IsCommensurated (Multiplicative ℤ) C ∧
        ¬ IsProperCommensurated (Multiplicative ℤ) C := by
  refine ⟨⟨intHalfLine, isProperCommensurated_intHalfLine⟩, ⟨∅, isCommensurated_empty, ?_⟩⟩
  rw [isProperCommensurated_iff, not_and]
  intro _ hlev
  have huniv : {g : Multiplicative ℤ | commensuratingLength (∅ : Set ℤ) g = 0} = Set.univ := by
    ext g
    simp
  have hfin := hlev 0
  rw [huniv] at hfin
  have hinj : Function.Injective (fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (Multiplicative.ofAdd.injective h)
  exact hfin.not_infinite ((Set.infinite_range_of_injective hinj).mono (Set.subset_univ _))

end IntHalfLineAndWitnesses

end MulAction

end
