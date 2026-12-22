module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.DeltaProduct

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Schur-Ring Calculus, Supernormal Radicals, and Wielandt's Primitivity Theorem

This module develops the Schur-ring calculus over `MonoidAlgebra ℂ G` and `MonoidAlgebra ℤ G` for a
Diaconis--Isaacs supercharacter theory `𝒯` of a finite group `G`, culminating in Wielandt's
primitivity theorem for composite cyclic groups:

1. **Superclass unions and Schur--Wielandt level sets**: `IsSuperclassUnion 𝒯 A` characterizes
   subsets `A ⊆ G` whose subset sum `setSum ℂ A` lies in the central Schur subalgebra of `𝒯`, enjoys
   full Boolean, singleton-one, and elementwise-inversion closure, and contains every coefficient
   level set of any element in `Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses)`.
2. **Generated subgroups, period radicals, coset intersections, and supernormal lattice closure**:
   for every `𝒯`-superclass union `A`, both `Subgroup.closure A` (`isSupernormal_closure`) and the
   right period radical `radSubgroup A` (`isSupernormal_radSubgroup`) are `𝒯`-supernormal; coset
   intersection sizes `|K ∩ x H|` are constant across `x ∈ K`
   (`card_inter_coset_eq_of_isSupernormal`); and `𝒯`-supernormal subgroups form a bounded
   sublattice on commutative groups (`isSupernormal_inf`, `isSupernormal_sup_of_commGroup`),
   yielding the radical criterion `isNontrivialDeltaProduct_of_forall_le_radSubgroup`.
3. **Wielandt's prime-power congruence lemma and primitivity theorem**: on commutative `G`, the
   modulo-`p` `p`-th power flat support `pPowFlat p A` is a `𝒯`-superclass union
   (`isSuperclassUnion_pPowFlat`), and every non-maximal supercharacter theory of a composite cyclic
   group `Multiplicative (ZMod n)` (`4 ≤ n`, `¬ n.Prime`) admits a proper nontrivial
   `𝒯`-supernormal subgroup (`exists_proper_nontrivial_isSupernormal_of_composite`).

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `IsSuperclassUnion`, `isSuperclassUnion_iff_setSum_mem`, `isSuperclassUnion_levelSet`,
  `isSupernormal_iff_isSuperclassUnion`.
* `radSubgroup`, `isSupernormal_closure`, `isSupernormal_radSubgroup`,
  `card_inter_coset_eq_of_isSupernormal`, `isSupernormal_inf`, `isSupernormal_sup_of_commGroup`,
  `isNontrivialDeltaProduct_of_forall_le_radSubgroup`.
* `pPowFlat`, `isSuperclassUnion_pPowFlat`, `pPowFlat_subset_pow`,
  `mem_pPowFlat_iff_of_prime_subgroup`.
* `zmodSubgroup`, `card_zmodSubgroup`, `eq_zmodSubgroup_card`,
  `exists_proper_nontrivial_isSupernormal_of_composite`.

## References

* H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Chapter IV.
* K. H. Leung and S. H. Man, *On Schur rings over cyclic groups, II*, J. Algebra **183** (1996),
  273--285; *On Schur rings over cyclic groups*, Israel J. Math. **106** (1998), 251--267.
* A. O. F. Hendrickson, *Supercharacter theory constructions corresponding to Schur ring products*,
  Comm. Algebra **40** (2012), 4420--4438.
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Superclass Unions and Schur--Wielandt Level Sets -/

section SuperclassUnions

variable {G : Type*} [Group G] [Finite G]

/-- A subset `A ⊆ G` is a **`𝒯`-superclass union** if membership in `A` is constant on every
superclass `K ∈ 𝒯.superclasses`. -/
def IsSuperclassUnion (𝒯 : SupercharacterTheory G) (A : Set G) : Prop :=
  ∀ K ∈ 𝒯.superclasses, ∀ x ∈ K, ∀ y ∈ K, x ∈ A ↔ y ∈ A

/-- Subset-or-disjoint characterization of `IsSuperclassUnion`. -/
theorem isSuperclassUnion_iff_subset_or_disjoint {𝒯 : SupercharacterTheory G} {A : Set G} :
    IsSuperclassUnion 𝒯 A ↔ ∀ K ∈ 𝒯.superclasses, K ⊆ A ∨ Disjoint K A := by
  refine ⟨fun h K hK ↦ ?_, fun h K hK x hx y hy ↦ ?_⟩
  · by_cases hne : (K ∩ A).Nonempty
    · obtain ⟨x₀, hx₀K, hx₀A⟩ := hne
      exact Or.inl fun y hyK ↦ (h K hK x₀ hx₀K y hyK).mp hx₀A
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))
  · rcases h K hK with hsub | hdisj
    · exact ⟨fun _ ↦ hsub hy, fun _ ↦ hsub hx⟩
    · exact ⟨fun hxA ↦ False.elim (Set.disjoint_left.mp hdisj hx hxA),
        fun hyA ↦ False.elim (Set.disjoint_left.mp hdisj hy hyA)⟩

/-- If `A` is a `𝒯`-superclass union and `K ∈ 𝒯.superclasses` meets `A`, then `K ⊆ A`. -/
theorem IsSuperclassUnion.subset_of_inter_nonempty {𝒯 : SupercharacterTheory G} {A K : Set G}
    (hA : IsSuperclassUnion 𝒯 A) (hK : K ∈ 𝒯.superclasses) (hne : (K ∩ A).Nonempty) :
    K ⊆ A := by
  obtain ⟨x, hxK, hxA⟩ := hne
  exact fun y hyK ↦ (hA K hK x hxK y hyK).mp hxA

/-- Every superclass `K ∈ 𝒯.superclasses` is a `𝒯`-superclass union. -/
theorem isSuperclassUnion_of_mem_superclasses {𝒯 : SupercharacterTheory G} {K : Set G}
    (hK : K ∈ 𝒯.superclasses) : IsSuperclassUnion 𝒯 K := by
  rw [isSuperclassUnion_iff_subset_or_disjoint]
  intro C hC
  by_cases hCK : C = K
  · exact Or.inl (hCK ▸ Set.Subset.rfl)
  · right
    rw [Set.disjoint_left]
    intro x hxC hxK
    exact hCK (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hC hxC hK hxK)

/-- `A ⊆ G` is a `𝒯`-superclass union if and only if `setSum ℂ A` belongs to the central Schur
subspace `Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses)`. -/
theorem isSuperclassUnion_iff_setSum_mem {𝒯 : SupercharacterTheory G} {A : Set G} :
    IsSuperclassUnion 𝒯 A ↔ setSum ℂ A ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := by
  classical
  rw [mem_span_setSum_iff 𝒯.isPartition_superclasses]
  refine forall₂_congr fun K _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [coeff_setSum, coeff_setSum]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- **Schur--Wielandt level-set principle**: for any `z` in the central Schur subalgebra of `𝒯` and
any predicate `P : ℂ → Prop`, the coefficient level set `{g : G | P (z.coeff g)}` is a
`𝒯`-superclass union. -/
theorem isSuperclassUnion_levelSet {𝒯 : SupercharacterTheory G} {z : MonoidAlgebra ℂ G}
    (hz : z ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses)) (P : ℂ → Prop) :
    IsSuperclassUnion 𝒯 {g : G | P (z.coeff g)} := by
  have hconst := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hz
  intro K hK x hx y hy
  simp only [Set.mem_ofPred_eq, hconst K hK x hx y hy]

/-- A subgroup `H : Subgroup G` is `𝒯`-supernormal if and only if `(H : Set G)` is a `𝒯`-superclass
union. -/
theorem isSupernormal_iff_isSuperclassUnion {𝒯 : SupercharacterTheory G} {H : Subgroup G} :
    𝒯.IsSupernormal H ↔ IsSuperclassUnion 𝒯 (H : Set G) := by
  rw [SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset,
    isSuperclassUnion_iff_subset_or_disjoint]
  refine forall₂_congr fun K _ ↦ ?_
  exact ⟨fun h ↦ (em (Disjoint K (H : Set G))).symm.imp_left fun hd ↦
    h (Set.not_disjoint_iff_nonempty_inter.mp hd),
    fun h hne ↦ h.resolve_right (Set.not_disjoint_iff_nonempty_inter.mpr hne)⟩

@[simp]
theorem isSuperclassUnion_empty (𝒯 : SupercharacterTheory G) :
    IsSuperclassUnion 𝒯 (∅ : Set G) :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

@[simp]
theorem isSuperclassUnion_univ (𝒯 : SupercharacterTheory G) :
    IsSuperclassUnion 𝒯 (Set.univ : Set G) :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

@[simp]
theorem isSuperclassUnion_singleton_one (𝒯 : SupercharacterTheory G) :
    IsSuperclassUnion 𝒯 ({1} : Set G) :=
  isSuperclassUnion_of_mem_superclasses 𝒯.singleton_one_mem_superclasses

theorem IsSuperclassUnion.compl {𝒯 : SupercharacterTheory G} {A : Set G}
    (hA : IsSuperclassUnion 𝒯 A) : IsSuperclassUnion 𝒯 Aᶜ :=
  fun K hK x hx y hy ↦ not_iff_not.mpr (hA K hK x hx y hy)

theorem IsSuperclassUnion.union {𝒯 : SupercharacterTheory G} {A B : Set G}
    (hA : IsSuperclassUnion 𝒯 A) (hB : IsSuperclassUnion 𝒯 B) :
    IsSuperclassUnion 𝒯 (A ∪ B) :=
  fun K hK x hx y hy ↦ or_congr (hA K hK x hx y hy) (hB K hK x hx y hy)

theorem IsSuperclassUnion.inter {𝒯 : SupercharacterTheory G} {A B : Set G}
    (hA : IsSuperclassUnion 𝒯 A) (hB : IsSuperclassUnion 𝒯 B) :
    IsSuperclassUnion 𝒯 (A ∩ B) :=
  fun K hK x hx y hy ↦ and_congr (hA K hK x hx y hy) (hB K hK x hx y hy)

theorem IsSuperclassUnion.sdiff {𝒯 : SupercharacterTheory G} {A B : Set G}
    (hA : IsSuperclassUnion 𝒯 A) (hB : IsSuperclassUnion 𝒯 B) :
    IsSuperclassUnion 𝒯 (A \ B) :=
  hA.inter hB.compl

theorem isSuperclassUnion_iUnion {ι : Sort*} {𝒯 : SupercharacterTheory G} {f : ι → Set G}
    (hf : ∀ i, IsSuperclassUnion 𝒯 (f i)) :
    IsSuperclassUnion 𝒯 (⋃ i, f i) := by
  intro K hK x hx y hy
  simp only [Set.mem_iUnion]
  exact exists_congr fun i ↦ hf i K hK x hx y hy

theorem isSuperclassUnion_iInter {ι : Sort*} {𝒯 : SupercharacterTheory G} {f : ι → Set G}
    (hf : ∀ i, IsSuperclassUnion 𝒯 (f i)) :
    IsSuperclassUnion 𝒯 (⋂ i, f i) := by
  intro K hK x hx y hy
  simp only [Set.mem_iInter]
  exact forall_congr' fun i ↦ hf i K hK x hx y hy

/-- Elementwise inversion permutes `𝒯.superclasses`. -/
theorem inv_mem_superclasses {𝒯 : SupercharacterTheory G} {K : Set G}
    (hK : K ∈ 𝒯.superclasses) : K⁻¹ ∈ 𝒯.superclasses := by
  classical
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  have hsub : ∀ C ∈ 𝒯.superclasses, ∀ x₀ ∈ C, ∃ D ∈ 𝒯.superclasses, x₀⁻¹ ∈ D ∧ C⁻¹ ⊆ D := by
    intro C hC x₀ hx₀
    obtain ⟨D, ⟨hD, hx₀D⟩, -⟩ := 𝒯.isPartition_superclasses.2 x₀⁻¹
    refine ⟨D, hD, hx₀D, ?_⟩
    intro z hz
    have hyC : z⁻¹ ∈ C := Set.mem_inv.mp hz
    have hind : D.indicator (fun _ ↦ (1 : ℂ)) ∈ 𝒯.superclassFunctions := by
      rw [𝒯.mem_superclassFunctions_iff]
      intro E hE a ha b hb
      by_cases haD : a ∈ D
      · have hED := Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hE ha hD haD
        subst hED; simp [Set.indicator_of_mem, ha, hb]
      · have hbD : b ∉ D := fun hbD ↦ haD
          (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hD hbD hE hb ▸ ha)
        simp [Set.indicator_of_notMem, haD, hbD]
    obtain ⟨c, hc, -⟩ := 𝒯.existsUnique_supercharacter_expansion hind
    have hval_eq : ∀ X : 𝒯.supercharBlocks, supercharacter X.val z = supercharacter X.val x₀⁻¹ := by
      intro X
      calc
        supercharacter X.val z = supercharacter X.val (z⁻¹)⁻¹ := by rw [inv_inv]
        _ = starRingEnd ℂ (supercharacter X.val z⁻¹) := (conj_supercharacter X.val z⁻¹).symm
        _ = starRingEnd ℂ (supercharacter X.val x₀) := by
            rw [𝒯.constant_on_superclasses X.val X.property C hC z⁻¹ hyC x₀ hx₀]
        _ = supercharacter X.val x₀⁻¹ := conj_supercharacter X.val x₀
    have h1 : D.indicator (fun _ ↦ (1 : ℂ)) z = D.indicator (fun _ ↦ (1 : ℂ)) x₀⁻¹ := by
      rw [hc z, hc x₀⁻¹]
      exact Finset.sum_congr rfl fun X _ ↦ by rw [hval_eq X]
    rw [Set.indicator_of_mem hx₀D] at h1
    by_contra hzD
    rw [Set.indicator_of_notMem hzD] at h1
    exact zero_ne_one h1
  obtain ⟨x₀, hx₀⟩ := 𝒯.nonempty_of_mem_superclasses hK
  obtain ⟨D, hD, hx₀D, hKD⟩ := hsub K hK x₀ hx₀
  obtain ⟨E, hE, hx₀E, hDE⟩ := hsub D hD x₀⁻¹ hx₀D
  rw [inv_inv] at hx₀E
  have hEK : E = K := Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hE hx₀E hK hx₀
  rw [hEK] at hDE
  have hDK : D ⊆ K⁻¹ := by
    intro d hd
    have hd' : d⁻¹ ∈ K := hDE (Set.inv_mem_inv.mpr hd)
    simpa using Set.inv_mem_inv.mpr hd'
  exact Set.Subset.antisymm hKD hDK ▸ hD

/-- Elementwise inversion preserves `IsSuperclassUnion`. -/
theorem IsSuperclassUnion.inv {𝒯 : SupercharacterTheory G} {A : Set G}
    (hA : IsSuperclassUnion 𝒯 A) : IsSuperclassUnion 𝒯 A⁻¹ := by
  intro K hK x hx y hy
  rw [← Set.inv_mem_inv, inv_inv, ← Set.inv_mem_inv, inv_inv]
  exact hA K⁻¹ (inv_mem_superclasses hK) x⁻¹ (Set.inv_mem_inv.mpr hx) y⁻¹ (Set.inv_mem_inv.mpr hy)

end SuperclassUnions

/-! ### 2. Subgroup Closure, Period Radicals, Coset Intersections, and Lattice Closure -/

section RadicalsAndLattice

variable {G : Type*} [Group G] [Finite G]

private theorem coeff_setSum_mul_eq_ncard (A B : Set G) (g : G) :
    (setSum ℂ A * setSum ℂ B).coeff g =
      (Set.ncard {p : G × G | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = g} : ℂ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hmul : (setSum ℂ A * setSum ℂ B).coeff g =
      (((A.toFinset ×ˢ B.toFinset).filter fun p : G × G ↦ g = p.1 * p.2).card : ℂ) := by
    rw [setSum_def, setSum_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simpa only [Finset.sum_product] using
      (Finset.sum_boole (R := ℂ) (fun p : G × G ↦ g = p.1 * p.2) (A.toFinset ×ˢ B.toFinset))
  rw [hmul]
  congr 1
  have hset : ({p : G × G | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = g} : Set (G × G)) =
      (((A.toFinset ×ˢ B.toFinset).filter fun p : G × G ↦ g = p.1 * p.2) : Set (G × G)) := by
    ext ⟨x, y⟩; simp [and_assoc, eq_comm]
  rw [hset, Set.ncard_coe_finset]

private theorem coeff_setSum_mul_ne_zero_iff' (A B : Set G) (g : G) :
    (setSum ℂ A * setSum ℂ B).coeff g ≠ 0 ↔ ∃ x ∈ A, ∃ y ∈ B, x * y = g := by
  rw [coeff_setSum_mul_eq_ncard, ne_eq, Nat.cast_eq_zero,
    Set.ncard_eq_zero (s := {p : G × G | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = g}),
    Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, Prod.forall, not_forall, not_not]
  exact ⟨fun ⟨x, y, hx, hy, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, hx, hy, hxy⟩⟩

private noncomputable def iterSetProd (B₀ : Set G) : ℕ → Set G
  | 0 => B₀
  | m + 1 => {g : G | (setSum ℂ (iterSetProd B₀ m) * setSum ℂ B₀).coeff g ≠ 0}

private theorem mem_iterSetProd_succ (B₀ : Set G) (m : ℕ) (g : G) :
    g ∈ iterSetProd B₀ (m + 1) ↔ ∃ x ∈ iterSetProd B₀ m, ∃ y ∈ B₀, x * y = g :=
  coeff_setSum_mul_ne_zero_iff' (iterSetProd B₀ m) B₀ g

/-- The subgroup generated by any `𝒯`-superclass union `A ⊆ G` is `𝒯`-supernormal. -/
theorem isSupernormal_closure {𝒯 : SupercharacterTheory G} {A : Set G}
    (hA : IsSuperclassUnion 𝒯 A) : 𝒯.IsSupernormal (Subgroup.closure A) := by
  let B₀ : Set G := A ∪ A⁻¹ ∪ {1}
  have hB₀ : IsSuperclassUnion 𝒯 B₀ :=
    (hA.union hA.inv).union (isSuperclassUnion_singleton_one 𝒯)
  have h1_B₀ : (1 : G) ∈ B₀ := Or.inr (Set.mem_singleton 1)
  have hinv_B₀ : ∀ x ∈ B₀, x⁻¹ ∈ B₀ := by
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inr (Set.inv_mem_inv.mpr hx))
    · exact Or.inl (Or.inl (by simpa using Set.inv_mem_inv.mpr hx))
    · rw [Set.mem_singleton_iff.mp hx, inv_one]; exact h1_B₀
  have hiter_union : ∀ m, IsSuperclassUnion 𝒯 (iterSetProd B₀ m) := fun m ↦ by
    induction m with
    | zero => exact hB₀
    | succ m ih =>
      exact isSuperclassUnion_levelSet
        ((isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
          (isSuperclassUnion_iff_setSum_mem.mp ih) _
          (isSuperclassUnion_iff_setSum_mem.mp hB₀))
        (· ≠ 0)
  have hmul_iter : ∀ n {y}, y ∈ iterSetProd B₀ n → ∀ m {x}, x ∈ iterSetProd B₀ m →
      x * y ∈ iterSetProd B₀ (m + n + 1) := by
    intro n
    induction n with
    | zero =>
      intro y hy m x hx
      rw [Nat.add_zero]
      exact (mem_iterSetProd_succ B₀ m (x * y)).mpr ⟨x, hx, y, hy, rfl⟩
    | succ n ih =>
      intro y hy m x hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := (mem_iterSetProd_succ B₀ n y).mp hy
      have hxy₁ : x * y₁ ∈ iterSetProd B₀ (m + n + 1) := ih hy₁ m hx
      rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, ← mul_assoc]
      exact (mem_iterSetProd_succ B₀ (m + n + 1) _).mpr ⟨x * y₁, hxy₁, y₂, hy₂, rfl⟩
  have hinv_iter : ∀ m {x}, x ∈ iterSetProd B₀ m → ∃ k, x⁻¹ ∈ iterSetProd B₀ k := by
    intro m
    induction m with
    | zero => intro x hx; exact ⟨0, hinv_B₀ x hx⟩
    | succ m ih =>
      intro x hx
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := (mem_iterSetProd_succ B₀ m x).mp hx
      obtain ⟨k, hk⟩ := ih hx₁
      rw [mul_inv_rev]
      exact ⟨0 + k + 1, hmul_iter k hk 0 (hinv_B₀ x₂ hx₂)⟩
  let H : Subgroup G :=
    { carrier := ⋃ m : ℕ, iterSetProd B₀ m
      one_mem' := Set.mem_iUnion.mpr ⟨0, h1_B₀⟩
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨m + n + 1, hmul_iter n hn m hm⟩
      inv_mem' := by
        rintro x hx
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨k, hk⟩ := hinv_iter m hm
        exact Set.mem_iUnion.mpr ⟨k, hk⟩ }
  have hH_eq : Subgroup.closure A = H := by
    refine le_antisymm
      ((Subgroup.closure_le H).mpr fun a ha ↦ Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl ha)⟩)
      fun g hg ↦ ?_
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hg
    have hB₀_le : B₀ ⊆ (Subgroup.closure A : Set G) := by
      rintro x ((hx | hx) | hx)
      · exact Subgroup.subset_closure hx
      · simpa using (Subgroup.closure A).inv_mem (Subgroup.subset_closure (Set.mem_inv.mp hx))
      · rw [Set.mem_singleton_iff.mp hx]; exact (Subgroup.closure A).one_mem
    have hsub : ∀ k, iterSetProd B₀ k ⊆ (Subgroup.closure A : Set G) := fun k ↦ by
      induction k with
      | zero => exact hB₀_le
      | succ k ih =>
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := (mem_iterSetProd_succ B₀ k z).mp hz
        exact (Subgroup.closure A).mul_mem (ih hu) (hB₀_le hv)
    exact hsub m hm
  rw [hH_eq, isSupernormal_iff_isSuperclassUnion]
  exact isSuperclassUnion_iUnion hiter_union

/-- The **right period radical** `{g ∈ G | A * {g} = A}` of a subset `A ⊆ G`. -/
def radSubgroup {H : Type*} [Group H] (A : Set H) : Subgroup H where
  carrier := {g : H | ∀ x : H, x ∈ A ↔ x * g ∈ A}
  one_mem' x := by simp
  mul_mem' {g₁ g₂} h₁ h₂ x := (h₁ x).trans (by simpa [mul_assoc] using h₂ (x * g₁))
  inv_mem' {g} hg x := by
    constructor
    · intro hx; exact (hg (x * g⁻¹)).mpr (by simpa using hx)
    · intro hxg; simpa using (hg (x * g⁻¹)).mp hxg

/-- On a finite group `G`, `g ∈ radSubgroup A` holds if and only if `∀ x ∈ A, x * g ∈ A`. -/
theorem mem_radSubgroup_iff {A : Set G} {g : G} :
    g ∈ radSubgroup A ↔ ∀ x ∈ A, x * g ∈ A := by
  refine ⟨fun hg x hx ↦ (hg x).mp hx, fun h x ↦ ⟨h x, fun hxg ↦ ?_⟩⟩
  have hinj : Function.Injective (fun y : G ↦ y * g) := mul_left_injective g
  have hsub : (fun y : G ↦ y * g) '' A ⊆ A := by rintro _ ⟨y, hy, rfl⟩; exact h y hy
  have hcard : Set.ncard ((fun y : G ↦ y * g) '' A) = Set.ncard A :=
    Set.ncard_image_of_injective A hinj
  have hEq : (fun y : G ↦ y * g) '' A = A := Set.eq_of_subset_of_ncard_le hsub hcard.ge
  obtain ⟨y, hyA, hyg⟩ := hEq ▸ hxg
  exact hinj hyg ▸ hyA

/-- If `1 ∈ A` and `g ∈ radSubgroup A`, then `g ∈ A`; in particular, `(radSubgroup A : Set G) ⊆ A`
whenever `1 ∈ A`. -/
theorem radSubgroup_subset_of_one_mem {H : Type*} [Group H] {A : Set H} (h1 : (1 : H) ∈ A) :
    (radSubgroup A : Set H) ⊆ A :=
  fun g hg ↦ by simpa using (hg 1).mp h1

/-- If `A ≠ ∅` and `A ≠ Set.univ`, then `radSubgroup A ≠ ⊤`. -/
theorem radSubgroup_ne_top {H : Type*} [Group H] {A : Set H} (hne : A.Nonempty)
    (huniv : A ≠ Set.univ) : radSubgroup A ≠ ⊤ := by
  intro htop
  apply huniv
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨x₀, hx₀⟩ := hne
  have hg : x₀⁻¹ * y ∈ radSubgroup A := htop ▸ Subgroup.mem_top _
  simpa using (hg x₀).mp hx₀

/-- For every `𝒯`-superclass union `A ⊆ G`, its period radical `radSubgroup A` is
`𝒯`-supernormal. -/
theorem isSupernormal_radSubgroup {𝒯 : SupercharacterTheory G} {A : Set G}
    (hA : IsSuperclassUnion 𝒯 A) : 𝒯.IsSupernormal (radSubgroup A) := by
  rw [isSupernormal_iff_isSuperclassUnion]
  have hz : setSum ℂ A⁻¹ * setSum ℂ A ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
    (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
      (isSuperclassUnion_iff_setSum_mem.mp hA.inv) _
      (isSuperclassUnion_iff_setSum_mem.mp hA)
  have hEq : (radSubgroup A : Set G) =
      {g : G | (setSum ℂ A⁻¹ * setSum ℂ A).coeff g = (Set.ncard A : ℂ)} := by
    ext g
    simp only [SetLike.mem_coe, mem_radSubgroup_iff, Set.mem_ofPred_eq, coeff_setSum_mul_eq_ncard,
      Nat.cast_inj]
    have hbij : Set.ncard {p : G × G | p.1 ∈ A⁻¹ ∧ p.2 ∈ A ∧ p.1 * p.2 = g} =
        Set.ncard {x : G | x ∈ A ∧ x * g ∈ A} := by
      refine Set.ncard_congr (fun p _ ↦ p.1⁻¹) ?_ ?_ ?_
      · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
        have hv_eq : v = u⁻¹ * g := eq_inv_mul_of_mul_eq huv
        exact ⟨Set.mem_inv.mp hu, hv_eq ▸ hv⟩
      · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ hinv
        have hu : u₁ = u₂ := inv_injective hinv
        subst hu
        exact Prod.ext rfl (mul_left_cancel (h₁.trans h₂.symm))
      · rintro x ⟨hxA, hxgA⟩
        exact ⟨(x⁻¹, x * g), ⟨Set.inv_mem_inv.mpr hxA, hxgA, inv_mul_cancel_left x g⟩, inv_inv x⟩
    rw [hbij]
    refine ⟨fun h ↦ ?_, fun h x hxA ↦ ?_⟩
    · congr 1; ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, h x hx⟩⟩
    · have hsub : {y : G | y ∈ A ∧ y * g ∈ A} ⊆ A := fun _ hy ↦ hy.1
      have heq_set := Set.eq_of_subset_of_ncard_le hsub h.symm.le
      exact ((Set.ext_iff.mp heq_set x).mpr hxA).2
  rw [hEq]
  exact isSuperclassUnion_levelSet hz (· = (Set.ncard A : ℂ))

/-- **Constant coset-intersection lemma**: if `H` is `𝒯`-supernormal and `K ∈ 𝒯.superclasses`, then
`|K ∩ x H|` is constant across `x ∈ K`. -/
theorem card_inter_coset_eq_of_isSupernormal {𝒯 : SupercharacterTheory G} {H : Subgroup G}
    (hH : 𝒯.IsSupernormal H) {K : Set G} (hK : K ∈ 𝒯.superclasses) {x y : G}
    (hx : x ∈ K) (hy : y ∈ K) :
    Set.ncard (K ∩ (fun h : G ↦ x * h) '' (H : Set G)) =
      Set.ncard (K ∩ (fun h : G ↦ y * h) '' (H : Set G)) := by
  have hz : setSum ℂ K * setSum ℂ (H : Set G) ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
    (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
      (Submodule.subset_span ⟨K, hK, rfl⟩) _
      (isSuperclassUnion_iff_setSum_mem.mp (isSupernormal_iff_isSuperclassUnion.mp hH))
  have hcoeff := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hz K hK x hx y hy
  have hcard : ∀ z : G, (setSum ℂ K * setSum ℂ (H : Set G)).coeff z =
      (Set.ncard (K ∩ (fun h : G ↦ z * h) '' (H : Set G)) : ℂ) := fun z ↦ by
    rw [coeff_setSum_mul_eq_ncard]
    congr 1
    refine Set.ncard_congr (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ ⟨haK, hbH, hab⟩
      refine ⟨haK, b⁻¹, H.inv_mem hbH, ?_⟩
      dsimp only at hab ⊢
      rw [← hab, mul_inv_cancel_right]
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ (rfl : a₁ = a₂)
      exact Prod.ext rfl (mul_left_cancel (h₁.trans h₂.symm))
    · rintro a ⟨haK, h, hhH, rfl⟩
      exact ⟨(z * h, h⁻¹), ⟨haK, H.inv_mem hhH, mul_inv_cancel_right z h⟩, rfl⟩
  rw [hcard x, hcard y] at hcoeff
  exact Nat.cast_injective hcoeff

/-- For a `𝒯`-supernormal subgroup `H` and superclass `K ∈ 𝒯.superclasses`, `H ≤ radSubgroup K`
if and only if `|K ∩ x H| = |H|` for some `x ∈ K`. -/
theorem le_radSubgroup_iff_exists_ncard_inter_coset_eq {𝒯 : SupercharacterTheory G} {H : Subgroup G}
    (hH : 𝒯.IsSupernormal H) {K : Set G} (hK : K ∈ 𝒯.superclasses) :
    H ≤ radSubgroup K ↔
      ∃ x ∈ K, Set.ncard (K ∩ (fun h : G ↦ x * h) '' (H : Set G)) = Nat.card H := by
  have hcoset_card : ∀ x : G, Set.ncard ((fun h : G ↦ x * h) '' (H : Set G)) = Nat.card H :=
    fun x ↦ (Set.ncard_image_of_injective _ (mul_right_injective x)).trans (Nat.card_coe_set_eq _)
  constructor
  · intro hle
    obtain ⟨x₀, hx₀⟩ := 𝒯.nonempty_of_mem_superclasses hK
    refine ⟨x₀, hx₀, ?_⟩
    have hsub : (fun h : G ↦ x₀ * h) '' (H : Set G) ⊆ K := by
      rintro _ ⟨h, hhH, rfl⟩
      exact mem_radSubgroup_iff.mp (hle hhH) x₀ hx₀
    rw [Set.inter_eq_right.mpr hsub, hcoset_card]
  · rintro ⟨x₀, hx₀, hcard₀⟩ h hhH
    rw [mem_radSubgroup_iff]
    intro x hx
    have hcard_x : Set.ncard (K ∩ (fun k : G ↦ x * k) '' (H : Set G)) =
        Set.ncard ((fun k : G ↦ x * k) '' (H : Set G)) := by
      rw [card_inter_coset_eq_of_isSupernormal hH hK hx hx₀, hcard₀, hcoset_card]
    have hEq := Set.eq_of_subset_of_ncard_le Set.inter_subset_right hcard_x.symm.le
    have hmem : x * h ∈ (fun k : G ↦ x * k) '' (H : Set G) := ⟨h, hhH, rfl⟩
    rw [← hEq] at hmem
    exact hmem.1

/-- Binary intersection of `𝒯`-supernormal subgroups is `𝒯`-supernormal. -/
theorem isSupernormal_inf {𝒯 : SupercharacterTheory G} {H₁ H₂ : Subgroup G}
    (h₁ : 𝒯.IsSupernormal H₁) (h₂ : 𝒯.IsSupernormal H₂) :
    𝒯.IsSupernormal (H₁ ⊓ H₂) := by
  rw [isSupernormal_iff_isSuperclassUnion] at h₁ h₂ ⊢
  exact h₁.inter h₂

/-- Arbitrary intersection of `𝒯`-supernormal subgroups is `𝒯`-supernormal. -/
theorem isSupernormal_iInf {ι : Sort*} {𝒯 : SupercharacterTheory G} {f : ι → Subgroup G}
    (hf : ∀ i, 𝒯.IsSupernormal (f i)) :
    𝒯.IsSupernormal (⨅ i, f i) := by
  rw [isSupernormal_iff_isSuperclassUnion, Subgroup.coe_iInf]
  exact isSuperclassUnion_iInter fun i ↦ isSupernormal_iff_isSuperclassUnion.mp (hf i)

/-- On a finite commutative group, the join `H₁ ⊔ H₂` of two `𝒯`-supernormal subgroups is
`𝒯`-supernormal. -/
theorem isSupernormal_sup_of_commGroup {A : Type*} [CommGroup A] [Finite A]
    {𝒯 : SupercharacterTheory A} {H₁ H₂ : Subgroup A}
    (h₁ : 𝒯.IsSupernormal H₁) (h₂ : 𝒯.IsSupernormal H₂) :
    𝒯.IsSupernormal (H₁ ⊔ H₂) := by
  rw [Subgroup.sup_eq_closure]
  exact isSupernormal_closure
    ((isSupernormal_iff_isSuperclassUnion.mp h₁).union (isSupernormal_iff_isSuperclassUnion.mp h₂))

/-- On a finite commutative group, any supremum `⨆ i, f i` of `𝒯`-supernormal subgroups is
`𝒯`-supernormal. -/
theorem isSupernormal_iSup_of_commGroup {A : Type*} [CommGroup A] [Finite A] {ι : Sort*}
    {𝒯 : SupercharacterTheory A} {f : ι → Subgroup A}
    (hf : ∀ i, 𝒯.IsSupernormal (f i)) :
    𝒯.IsSupernormal (⨆ i, f i) := by
  rw [Subgroup.iSup_eq_closure]
  exact isSupernormal_closure (isSuperclassUnion_iUnion fun i ↦
    isSupernormal_iff_isSuperclassUnion.mp (hf i))

/-- **Radical criterion for nontrivial $\Delta$-products**: if `M < G` is `𝒯`-supernormal and some
nontrivial subgroup `H ≤ M` (`H ≠ ⊥`, not necessarily `𝒯`-supernormal itself) satisfies
`H ≤ radSubgroup K` for every superclass `K` outside `M`, then `𝒯` is a nontrivial
$\Delta$-product. -/
theorem isNontrivialDeltaProduct_of_forall_le_radSubgroup {𝒯 : SupercharacterTheory G}
    {H M : Subgroup G} (hM : 𝒯.IsSupernormal M) (hM_top : M ≠ ⊤) (hHM : H ≤ M) (hH_bot : H ≠ ⊥)
    (hrad : ∀ K ∈ 𝒯.superclasses, ¬ K ⊆ (M : Set G) → H ≤ radSubgroup K) :
    𝒯.IsNontrivialDeltaProduct := by
  let S := {K : Set G // K ∈ 𝒯.superclasses ∧ ¬ K ⊆ (M : Set G)}
  let N : Subgroup G := M ⊓ ⨅ K : S, radSubgroup K.val
  have hN_super : 𝒯.IsSupernormal N :=
    isSupernormal_inf hM (isSupernormal_iInf fun K ↦
      isSupernormal_radSubgroup (isSuperclassUnion_of_mem_superclasses K.property.1))
  have hHN : H ≤ N := le_inf hHM (le_iInf fun K ↦ hrad K.val K.property.1 K.property.2)
  have hN_bot : N ≠ ⊥ := fun hbot ↦ hH_bot (le_bot_iff.mp (hbot ▸ hHN))
  refine SupercharacterTheory.isNontrivialDeltaProduct_iff_supernormal.mpr
    ⟨N, M, inf_le_left, hN_bot, hM_top, hN_super, hM, fun K hK hKM x hx n hn ↦ ?_⟩
  have hn_rad : n ∈ radSubgroup K :=
    (iInf_le (fun C : S ↦ radSubgroup C.val) ⟨K, hK, hKM⟩) hn.2
  exact mem_radSubgroup_iff.mp hn_rad x hx

end RadicalsAndLattice

/-! ### 3. Wielandt's Prime-Power Congruence Lemma -/

private noncomputable def intCastMonoidAlgebraHom (R G : Type*) [CommRing R] [Group G] :
    MonoidAlgebra ℤ G →+* MonoidAlgebra R G :=
  have hnat : ∀ (k : ℕ) (y : MonoidAlgebra R G), Commute (k : MonoidAlgebra R G) y := fun k y ↦ by
    induction k with
    | zero => simp
    | succ k ih => push_cast; exact ih.add_left (Commute.one_left y)
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (MonoidAlgebra R G)) (MonoidAlgebra.of R G)
    fun n x ↦ by
      change Commute (n : MonoidAlgebra R G) _
      cases n with
      | ofNat k => rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hnat k _
      | negSucc k => rw [Int.cast_negSucc]; exact (hnat (k + 1) _).neg_left

private theorem coeff_intCastMonoidAlgebraHom (R G : Type*) [CommRing R] [Group G]
    (z : MonoidAlgebra ℤ G) (g : G) :
    (intCastMonoidAlgebraHom R G z).coeff g = ((z.coeff g : ℤ) : R) := by
  classical
  induction z using MonoidAlgebra.induction_on with
  | of a =>
    have hmap : intCastMonoidAlgebraHom R G (MonoidAlgebra.of ℤ G a) =
        MonoidAlgebra.of R G a := by
      simp [intCastMonoidAlgebraHom, MonoidAlgebra.of_apply]
    rw [hmap, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a = g <;> simp [h]
  | add u v hu hv =>
    rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, add_apply,
      add_apply, hu, hv, Int.cast_add]
  | smul k u hu =>
    rw [map_zsmul, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply,
      zsmul_eq_mul, zsmul_eq_mul, hu]
    simp [Int.cast_mul]

private theorem intCastMonoidAlgebraHom_setSum (R G : Type*) [CommRing R] [Group G] [Finite G]
    (A : Set G) :
    intCastMonoidAlgebraHom R G (setSum ℤ A) = setSum R A := by
  classical
  ext g
  rw [coeff_intCastMonoidAlgebraHom, coeff_setSum, coeff_setSum]
  by_cases hg : g ∈ A <;> simp [hg]

section PrimePowerFlat

/-- The **modulo-`p` `p`-th power flat support**
`{g ∈ G | ¬ p ∣ |{a ∈ A | a ^ p = g}|}` of `A ⊆ G`. -/
def pPowFlat {G : Type*} [Group G] (p : ℕ) (A : Set G) : Set G :=
  {g : G | ¬ p ∣ Set.ncard {a ∈ A | a ^ p = g}}

theorem mem_pPowFlat_iff {G : Type*} [Group G] {p : ℕ} {A : Set G} {g : G} :
    g ∈ pPowFlat p A ↔ ¬ p ∣ Set.ncard {a ∈ A | a ^ p = g} :=
  Iff.rfl

private theorem finset_sum_pow_char {α R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (s : Finset α) (f : α → R) :
    (∑ x ∈ s, f x) ^ p = ∑ x ∈ s, f x ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp [zero_pow hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- **Wielandt's prime-power congruence lemma**: on a finite commutative group `G`, for every prime
`p` and every `𝒯`-superclass union `A ⊆ G`, `pPowFlat p A` is a `𝒯`-superclass union. -/
theorem isSuperclassUnion_pPowFlat {G : Type*} [CommGroup G] [Finite G]
    {𝒯 : SupercharacterTheory G} {p : ℕ} (hp : p.Prime) {A : Set G}
    (hA : IsSuperclassUnion 𝒯 A) :
    IsSuperclassUnion 𝒯 (pPowFlat p A) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) G)) := by
    intro a b hab
    have hc := congrArg (fun z : MonoidAlgebra (ZMod p) G ↦ z.coeff 1) hab
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc
    simpa using hc
  have : CharP (MonoidAlgebra (ZMod p) G) p := charP_of_injective_algebraMap hinj p
  let _ : Fintype A := Fintype.ofFinite A
  let zℤ : MonoidAlgebra ℤ G := setSum ℤ A
  let φ_mod : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod p) G :=
    intCastMonoidAlgebraHom (ZMod p) G
  let φ_C : MonoidAlgebra ℤ G →+* MonoidAlgebra ℂ G :=
    intCastMonoidAlgebraHom ℂ G
  have halg := isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum
  have hpow_mem : ∀ k : ℕ, (setSum ℂ A) ^ k ∈
      Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := fun k ↦ by
    induction k with
    | zero => simpa using halg.2.1
    | succ k ih => rw [pow_succ]; exact halg.2.2 _ ih _ (isSuperclassUnion_iff_setSum_mem.mp hA)
  have hpow_C_mem : φ_C (zℤ ^ p) ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := by
    rw [map_pow, intCastMonoidAlgebraHom_setSum]
    exact hpow_mem p
  have hmod_coeff : ∀ g : G, (φ_mod (zℤ ^ p)).coeff g =
      (Set.ncard {a ∈ A | a ^ p = g} : ZMod p) := fun g ↦ by
    rw [map_pow, intCastMonoidAlgebraHom_setSum, setSum_def, finset_sum_pow_char p]
    simp_rw [← map_pow]
    simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_boole]
    congr 1
    have hset : ({a ∈ A | a ^ p = g} : Set G) =
        ((A.toFinset.filter fun a : G ↦ g = a ^ p) : Set G) := by ext a; simp [eq_comm]
    rw [hset, Set.ncard_coe_finset]
  have hEq : pPowFlat p A =
      {g : G | ∃ m : ℤ, (φ_C (zℤ ^ p)).coeff g = (m : ℂ) ∧ (m : ZMod p) ≠ 0} := by
    ext g
    have hcC : (φ_C (zℤ ^ p)).coeff g = (((zℤ ^ p).coeff g : ℤ) : ℂ) :=
      coeff_intCastMonoidAlgebraHom ℂ G (zℤ ^ p) g
    have hcM : (((zℤ ^ p).coeff g : ℤ) : ZMod p) = (φ_mod (zℤ ^ p)).coeff g :=
      (coeff_intCastMonoidAlgebraHom (ZMod p) G (zℤ ^ p) g).symm
    simp only [pPowFlat, Set.mem_ofPred_eq]
    constructor
    · intro hndvd
      refine ⟨(zℤ ^ p).coeff g, hcC, ?_⟩
      rw [hcM, hmod_coeff g, ne_eq, ZMod.natCast_eq_zero_iff]
      exact hndvd
    · rintro ⟨m, hmC, hm0⟩
      have hm_eq : m = (zℤ ^ p).coeff g := Int.cast_injective (hmC.symm.trans hcC)
      rw [hm_eq, hcM, hmod_coeff g, ne_eq, ZMod.natCast_eq_zero_iff] at hm0
      exact hm0
  rw [hEq]
  exact isSuperclassUnion_levelSet hpow_C_mem fun c ↦ ∃ m : ℤ, c = (m : ℂ) ∧ (m : ZMod p) ≠ 0

/-- Every element of `pPowFlat p A` is a `p`-th power of an element of `A`. -/
theorem pPowFlat_subset_pow {G : Type*} [Group G] (p : ℕ) (A : Set G) :
    pPowFlat p A ⊆ (fun a : G ↦ a ^ p) '' A := by
  intro g hg
  have hne : ({a ∈ A | a ^ p = g} : Set G).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hg (by simp [hempty])
  obtain ⟨a, haA, hap⟩ := hne
  exact ⟨a, haA, hap⟩

/-- Fiber characterization of `pPowFlat p A` when `ker (x ↦ x ^ p)` is a subgroup `P` of prime
cardinality `p`. -/
theorem mem_pPowFlat_iff_of_prime_subgroup {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (_hp : p.Prime) {P : Subgroup G} (hP_card : Nat.card P = p)
    (hker : ∀ y : G, y ^ p = 1 ↔ y ∈ P) (A : Set G) (x : G) :
    x ^ p ∈ pPowFlat p A ↔
      0 < Set.ncard (A ∩ (fun h : G ↦ x * h) '' (P : Set G)) ∧
        Set.ncard (A ∩ (fun h : G ↦ x * h) '' (P : Set G)) < p := by
  have hfib : {a ∈ A | a ^ p = x ^ p} = A ∩ (fun h : G ↦ x * h) '' (P : Set G) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro hap
      have h1 : (x⁻¹ * a) ^ p = 1 := by rw [mul_pow, inv_pow, hap, inv_mul_cancel]
      exact ⟨x⁻¹ * a, (hker _).mp h1, mul_inv_cancel_left x a⟩
    · rintro ⟨h, hhP, rfl⟩
      rw [mul_pow, (hker h).mpr hhP, mul_one]
  have hle : Set.ncard (A ∩ (fun h : G ↦ x * h) '' (P : Set G)) ≤ p := by
    calc
      Set.ncard (A ∩ (fun h : G ↦ x * h) '' (P : Set G))
        ≤ Set.ncard ((fun h : G ↦ x * h) '' (P : Set G)) :=
          Set.ncard_le_ncard Set.inter_subset_right
      _ = Set.ncard (P : Set G) := Set.ncard_image_of_injective _ (mul_right_injective x)
      _ = p := (Nat.card_coe_set_eq (P : Set G)).symm.trans hP_card
  simp only [pPowFlat, Set.mem_ofPred_eq, hfib]
  set c := Set.ncard (A ∩ (fun h : G ↦ x * h) '' (P : Set G))
  refine ⟨fun hndvd ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p),
    lt_of_le_of_ne hle fun hp_eq ↦ hndvd (hp_eq ▸ dvd_refl p)⟩,
    fun ⟨hc0, hcp⟩ hdvd ↦ not_le_of_gt hcp (Nat.le_of_dvd hc0 hdvd)⟩

/-- Under the hypotheses of `mem_pPowFlat_iff_of_prime_subgroup`, `pPowFlat p A = ∅` if and only if
`P ≤ radSubgroup A`. -/
theorem pPowFlat_eq_empty_iff_le_radSubgroup {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) {P : Subgroup G} (hP_card : Nat.card P = p)
    (hker : ∀ y : G, y ^ p = 1 ↔ y ∈ P) (A : Set G) :
    pPowFlat p A = ∅ ↔ P ≤ radSubgroup A := by
  have hcoset_card : ∀ x : G, Set.ncard ((fun h : G ↦ x * h) '' (P : Set G)) = p := fun x ↦
    (Set.ncard_image_of_injective _ (mul_right_injective x)).trans
      ((Nat.card_coe_set_eq (P : Set G)).symm.trans hP_card)
  constructor
  · intro hempty h hhP
    rw [mem_radSubgroup_iff]
    intro x hxA
    have hnot : x ^ p ∉ pPowFlat p A := by simp [hempty]
    rw [mem_pPowFlat_iff_of_prime_subgroup hp hP_card hker A x] at hnot
    have hpos : 0 < Set.ncard (A ∩ (fun k : G ↦ x * k) '' (P : Set G)) :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxA, 1, P.one_mem, mul_one x⟩
    have hge : p ≤ Set.ncard (A ∩ (fun k : G ↦ x * k) '' (P : Set G)) := by
      by_contra hlt; exact hnot ⟨hpos, not_le.mp hlt⟩
    have hEq := Set.eq_of_subset_of_ncard_le Set.inter_subset_right ((hcoset_card x).symm ▸ hge)
    have hmem : x * h ∈ (fun k : G ↦ x * k) '' (P : Set G) := ⟨h, hhP, rfl⟩
    rw [← hEq] at hmem
    exact hmem.1
  · intro hle
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg
    obtain ⟨x, hxA, rfl⟩ := pPowFlat_subset_pow p A hg
    obtain ⟨_, hlt⟩ := (mem_pPowFlat_iff_of_prime_subgroup hp hP_card hker A x).mp hg
    have hsub : (fun k : G ↦ x * k) '' (P : Set G) ⊆ A := by
      rintro _ ⟨k, hkP, rfl⟩
      exact mem_radSubgroup_iff.mp (hle hkP) x hxA
    rw [Set.inter_eq_right.mpr hsub, hcoset_card x] at hlt
    exact lt_irrefl p hlt

end PrimePowerFlat

/-! ### 4. Wielandt's Primitivity Theorem for Composite Cyclic Groups -/

section WielandtPrimitivity

/-- Canonical subgroup of `Multiplicative (ZMod n)` of cardinality `d` for `d ∣ n` (`n > 0`):
`zmodSubgroup n d = {x | x ^ d = 1}`. -/
def zmodSubgroup (n d : ℕ) : Subgroup (Multiplicative (ZMod n)) :=
  MonoidHom.ker (powMonoidHom d : Multiplicative (ZMod n) →* Multiplicative (ZMod n))

theorem mem_zmodSubgroup_iff (n d : ℕ) (x : Multiplicative (ZMod n)) :
    x ∈ zmodSubgroup n d ↔ x ^ d = 1 :=
  Iff.rfl

theorem mem_zmodSubgroup_ofAdd_iff {n d : ℕ} [NeZero n] (hd : d ∣ n) (a : ZMod n) :
    Multiplicative.ofAdd a ∈ zmodSubgroup n d ↔ (n / d) ∣ a.val := by
  have ⟨q, hq⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, zero_mul] at hq; exact hq)
  have hnd : n / d = q := by rw [hq, Nat.mul_div_cancel_left q hd0]
  rw [mem_zmodSubgroup_iff, hnd, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Nat.eq_of_mul_eq_mul_left hd0 (by rw [hk, hq]; ring)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, hq]; ring⟩⟩

/-- For `n > 0` and `d ∣ n`, `zmodSubgroup n d` has cardinality `d`. -/
theorem card_zmodSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card (zmodSubgroup n d) = d := by
  have ⟨q, hq⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, zero_mul] at hq; exact hq)
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
  have hnd : n / d = q := by rw [hq, Nat.mul_div_cancel_left q hd0]
  let e : Fin d ≃ zmodSubgroup n d :=
    { toFun := fun k ↦ ⟨Multiplicative.ofAdd ((k.val * q : ℕ) : ZMod n), by
        rw [mem_zmodSubgroup_ofAdd_iff hd, hnd,
          ZMod.val_natCast_of_lt (hq ▸ by nlinarith [k.isLt])]
        exact dvd_mul_left q k.val⟩
      invFun := fun x ↦ ⟨(Multiplicative.toAdd x.val).val / q, by
        have hlt : (Multiplicative.toAdd x.val).val < d * q := hq ▸ ZMod.val_lt _
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      left_inv := fun k ↦ by
        ext
        simp only [toAdd_ofAdd]
        rw [ZMod.val_natCast_of_lt (hq ▸ by nlinarith [k.isLt]), Nat.mul_div_cancel _ hq0]
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext
        have hdvd :=
          (mem_zmodSubgroup_ofAdd_iff hd (Multiplicative.toAdd x)).mp (by simpa using hx)
        rw [hnd] at hdvd
        change Multiplicative.ofAdd (((Multiplicative.toAdd x).val / q * q : ℕ) : ZMod n) = x
        rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val, ofAdd_toAdd] }
  simpa using (Nat.card_congr e).symm

/-- Every subgroup `H` of `Multiplicative (ZMod n)` (`n > 0`) has cardinality dividing `n` and
coincides with `zmodSubgroup n (Nat.card H)`. -/
theorem eq_zmodSubgroup_card {n : ℕ} [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n))) :
    Nat.card H ∣ n ∧ H = zmodSubgroup n (Nat.card H) := by
  have hC : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
  have hdvd : Nat.card H ∣ n := by
    have h := Subgroup.card_subgroup_dvd_card H
    rwa [hC] at h
  refine ⟨hdvd, ?_⟩
  have hle : H ≤ zmodSubgroup n (Nat.card H) := fun x hx ↦ by
    rw [mem_zmodSubgroup_iff]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))
  have hcard_eq : Set.ncard (H : Set (Multiplicative (ZMod n))) =
      Set.ncard (zmodSubgroup n (Nat.card H) : Set (Multiplicative (ZMod n))) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (card_zmodSubgroup hdvd).symm
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle hcard_eq.symm.le)

private theorem mul_setSum_subgroup_int {H : Type*} [CommGroup H] [Finite H]
    (P : Subgroup H) {B : Set H} (hBP : B ⊆ (P : Set H)) :
    setSum ℤ B * setSum ℤ (P : Set H) = (Set.ncard B : ℤ) • setSum ℤ (P : Set H) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype P := Fintype.ofFinite P
  rw [setSum_def ℤ B, Finset.sum_mul]
  have hterm : ∀ b ∈ B.toFinset,
      MonoidAlgebra.of ℤ H b * setSum ℤ (P : Set H) = setSum ℤ (P : Set H) := fun b hb ↦ by
    have hbP : b ∈ P := hBP (Set.mem_toFinset.mp hb)
    ext g
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_setSum,
      coeff_setSum]
    have hiff : b⁻¹ * g ∈ (P : Set H) ↔ g ∈ (P : Set H) :=
      ⟨fun hm ↦ by simpa using P.mul_mem hbP hm, fun hg ↦ P.mul_mem (P.inv_mem hbP) hg⟩
    by_cases hg : g ∈ (P : Set H)
    · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Set.toFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ← natCast_zsmul]

private theorem exists_mul_setSum_of_le_radSubgroup_int {H : Type*} [CommGroup H] [Finite H]
    {P : Subgroup H} {U : Set H} (h : P ≤ radSubgroup U) :
    ∃ q : MonoidAlgebra ℤ H, setSum ℤ U = q * setSum ℤ (P : Set H) := by
  classical
  let π := QuotientGroup.mk' P
  let Q : Set (H ⧸ P) := π '' U
  let rep : Q → H := fun c ↦ c.property.choose
  have hrep_U : ∀ c : Q, rep c ∈ U := fun c ↦ c.property.choose_spec.1
  have hrep_π : ∀ c : Q, π (rep c) = c.val := fun c ↦ c.property.choose_spec.2
  let R : Set H := Set.range rep
  refine ⟨setSum ℤ R, ?_⟩
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype P := Fintype.ofFinite P
  ext g
  rw [coeff_setSum, setSum_def ℤ R, setSum_def ℤ (P : Set H), Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g ∈ U
  · rw [ite_eq_left hg, eq_comm]
    let c₀ : Q := ⟨π g, g, hg, rfl⟩
    have hr₀ : rep c₀ ∈ R.toFinset := Set.mem_toFinset.mpr ⟨c₀, rfl⟩
    have hp₀ : (rep c₀)⁻¹ * g ∈ (P : Set H).toFinset := by
      rw [Set.mem_toFinset, SetLike.mem_coe, ← QuotientGroup.eq, ← QuotientGroup.mk'_apply,
        ← QuotientGroup.mk'_apply]
      exact hrep_π c₀
    rw [Finset.sum_eq_single (rep c₀)]
    · rw [Finset.sum_eq_single ((rep c₀)⁻¹ * g)]
      · simp
      · intro p _ hne
        exact ite_eq_right fun hmul ↦ hne (eq_inv_mul_of_mul_eq hmul.symm)
      · exact fun habs ↦ absurd hp₀ habs
    · intro r hr hne
      obtain ⟨c, rfl⟩ := Set.mem_toFinset.mp hr
      refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun hmul ↦ hne ?_
      have hp1 : π p = 1 := (QuotientGroup.eq_one_iff p).mpr (Set.mem_toFinset.mp hp)
      have hπ : π (rep c) = π g := by
        rw [hmul, map_mul, hp1, mul_one]
      have hc : c = c₀ := Subtype.ext ((hrep_π c).symm.trans hπ)
      exact congrArg rep hc
    · exact fun habs ↦ absurd hr₀ habs
  · rw [ite_eq_right hg, eq_comm]
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun p hp ↦
      ite_eq_right fun hmul ↦ hg ?_
    obtain ⟨c, rfl⟩ := Set.mem_toFinset.mp hr
    rw [hmul]
    exact mem_radSubgroup_iff.mp (h (Set.mem_toFinset.mp hp)) (rep c) (hrep_U c)

/-- **Wielandt's primitivity theorem for composite cyclic groups**: if `4 ≤ n` is composite and
`𝒯 ≠ maximal (Multiplicative (ZMod n))`, then `Multiplicative (ZMod n)` admits a proper nontrivial
`𝒯`-supernormal subgroup. -/
theorem exists_proper_nontrivial_isSupernormal_of_composite {n : ℕ} [NeZero n]
    [Nontrivial (Multiplicative (ZMod n))] (hn4 : 4 ≤ n) (hcomp : ¬ n.Prime)
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n)))
    (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n))) :
    ∃ H : Subgroup (Multiplicative (ZMod n)), H ≠ ⊥ ∧ H ≠ ⊤ ∧ 𝒯.IsSupernormal H := by
  classical
  let C_n := Multiplicative (ZMod n)
  by_contra hno
  push Not at hno
  have hbot_or_top : ∀ H : Subgroup C_n, 𝒯.IsSupernormal H → H = ⊥ ∨ H = ⊤ := fun H hH ↦ by
    by_cases hb : H = ⊥
    · exact Or.inl hb
    · exact Or.inr (by_contra fun ht ↦ hno H hb ht hH)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn_dvd : p ∣ n := Nat.minFac_dvd n
  have hpn_lt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpn_dvd)
    fun heq ↦ hcomp (heq ▸ hp)
  let P : Subgroup C_n := zmodSubgroup n p
  have hP_card : Nat.card P = p := card_zmodSubgroup hpn_dvd
  have hC_card : Nat.card C_n = n := by rw [Nat.card_eq_fintype_card]; simp [C_n, ZMod.card]
  have hP_ne_bot : P ≠ ⊥ := fun hb ↦ by
    have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) hb
    rw [hP_card, Subgroup.card_bot] at hc; exact hp.ne_one hc
  have hP_ne_top : P ≠ ⊤ := fun ht ↦ by
    have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) ht
    rw [hP_card, Subgroup.card_top, hC_card] at hc; omega
  let Ppow : Subgroup C_n := zmodSubgroup n (n / p)
  have hPpow_card : Nat.card Ppow = n / p :=
    card_zmodSubgroup (Nat.div_dvd_of_dvd hpn_dvd)
  have hPpow_ne_top : Ppow ≠ ⊤ := fun ht ↦ by
    have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) ht
    rw [hPpow_card, Subgroup.card_top, hC_card] at hc
    have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
    omega
  have hpth_mem_Ppow : ∀ x : C_n, x ^ p ∈ Ppow := fun x ↦ by
    rw [mem_zmodSubgroup_iff, ← pow_mul, Nat.mul_div_cancel' hpn_dvd]
    have hx : x ^ Nat.card C_n = 1 := pow_card_eq_one'
    rwa [hC_card] at hx
  have hU_rad : ∀ K ∈ 𝒯.superclasses, K ≠ {1} → P ≤ radSubgroup (K \ (P : Set C_n)) := by
    intro K hK _
    have hflat_le : Subgroup.closure (pPowFlat p K) ≤ Ppow :=
      (Subgroup.closure_le Ppow).mpr fun g hg ↦ by
        obtain ⟨x, _, rfl⟩ := pPowFlat_subset_pow p K hg
        exact hpth_mem_Ppow x
    have hflat_bot : Subgroup.closure (pPowFlat p K) = ⊥ :=
      (hbot_or_top _ (isSupernormal_closure
        (isSuperclassUnion_pPowFlat hp (isSuperclassUnion_of_mem_superclasses hK)))).resolve_right
        fun ht ↦ hPpow_ne_top (top_unique (ht ▸ hflat_le))
    have hflat_sub1 : pPowFlat p K ⊆ {1} := fun g hg ↦
      Subgroup.mem_bot.mp (hflat_bot ▸ Subgroup.subset_closure hg)
    intro h hhP
    rw [mem_radSubgroup_iff]
    rintro x ⟨hxK, hxP⟩
    have hxp1 : x ^ p ≠ 1 := hxP
    have hx_not_flat : x ^ p ∉ pPowFlat p K := fun hm ↦ hxp1 (hflat_sub1 hm)
    rw [mem_pPowFlat_iff_of_prime_subgroup hp hP_card (mem_zmodSubgroup_iff n p) K x]
      at hx_not_flat
    have hpos : 0 < Set.ncard (K ∩ (fun k : C_n ↦ x * k) '' (P : Set C_n)) :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxK, 1, P.one_mem, mul_one x⟩
    have hge : p ≤ Set.ncard (K ∩ (fun k : C_n ↦ x * k) '' (P : Set C_n)) := by
      by_contra hlt; exact hx_not_flat ⟨hpos, not_le.mp hlt⟩
    have hcoset_card : Set.ncard ((fun k : C_n ↦ x * k) '' (P : Set C_n)) = p :=
      (Set.ncard_image_of_injective _ (mul_right_injective x)).trans
        ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card)
    have hEq := Set.eq_of_subset_of_ncard_le Set.inter_subset_right (hcoset_card.symm ▸ hge)
    have hmem : x * h ∈ (fun k : C_n ↦ x * k) '' (P : Set C_n) := ⟨h, hhP, rfl⟩
    rw [← hEq] at hmem
    refine ⟨hmem.1, fun hxhP ↦ hxP ?_⟩
    simpa using P.mul_mem hxhP (P.inv_mem hhP)
  have hUK_ne : ∀ K ∈ 𝒯.superclasses, K ≠ {1} → (K \ (P : Set C_n)).Nonempty := by
    intro K hK hK1
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    obtain ⟨x₀, hx₀⟩ := 𝒯.nonempty_of_mem_superclasses hK
    have hx₀1 : x₀ ≠ 1 := fun h1 ↦ hK1 <|
      Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK (h1 ▸ hx₀)
        𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1)
    rcases hbot_or_top (Subgroup.closure K)
        (isSupernormal_closure (isSuperclassUnion_of_mem_superclasses hK)) with hb | ht
    · exact hx₀1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.subset_closure hx₀))
    · exact hP_ne_top (top_unique (ht ▸ (Subgroup.closure_le P).mpr hempty))
  have hBK_ne : ∀ K ∈ 𝒯.superclasses, K ≠ {1} → (K ∩ (P : Set C_n)).Nonempty := by
    intro K hK hK1
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdiff : K \ (P : Set C_n) = K := by
      ext x
      exact ⟨fun hx ↦ hx.1,
        fun hx ↦ ⟨hx, fun hxP ↦ Set.notMem_empty x (hempty ▸ ⟨hx, hxP⟩)⟩⟩
    have hP_le : P ≤ radSubgroup K := hdiff ▸ hU_rad K hK hK1
    have h1_not_K : (1 : C_n) ∉ K := fun h1K ↦ hK1 <|
      Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK h1K
        𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1)
    have hK_univ : K ≠ Set.univ := fun hu ↦ h1_not_K (hu ▸ Set.mem_univ 1)
    rcases hbot_or_top (radSubgroup K)
        (isSupernormal_radSubgroup (isSuperclassUnion_of_mem_superclasses hK)) with hb | ht
    · exact hP_ne_bot (le_bot_iff.mp (hb ▸ hP_le))
    · exact radSubgroup_ne_top (𝒯.nonempty_of_mem_superclasses hK) hK_univ ht
  have hex_two : ∃ K₁ ∈ 𝒯.superclasses, ∃ K₂ ∈ 𝒯.superclasses,
      K₁ ≠ {1} ∧ K₂ ≠ {1} ∧ K₁ ≠ K₂ := by
    by_contra h1cl
    push Not at h1cl
    apply h𝒯
    apply SupercharacterTheory.ext_superclasses
    rw [SupercharacterTheory.maximal_superclasses]
    obtain ⟨g₀, hg₀⟩ := exists_ne (1 : C_n)
    obtain ⟨K₀, ⟨hK₀, hg₀K₀⟩, -⟩ := 𝒯.isPartition_superclasses.2 g₀
    have hK₀1 : K₀ ≠ {1} := fun h ↦ hg₀ (Set.mem_singleton_iff.mp (h ▸ hg₀K₀))
    have hK₀_eq : K₀ = ({1} : Set C_n)ᶜ := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hxK₀ hx1 ↦ hK₀1 (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
        hK₀ (hx1 ▸ hxK₀) 𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1)), fun hx1 ↦ ?_⟩
      obtain ⟨C, ⟨hC, hxC⟩, -⟩ := 𝒯.isPartition_superclasses.2 x
      have hC1 : C ≠ {1} := fun h ↦ hx1 (Set.mem_singleton_iff.mp (h ▸ hxC))
      exact h1cl C hC K₀ hK₀ hC1 hK₀1 ▸ hxC
    ext C; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (· ▸ 𝒯.singleton_one_mem_superclasses)
      (· ▸ hK₀_eq ▸ hK₀)⟩
    by_cases hC1 : C = {1}
    · exact Or.inl hC1
    · exact Or.inr (hK₀_eq ▸ h1cl C hC K₀ hK₀ hC1 hK₀1)
  obtain ⟨K₁, hK₁, K₂, hK₂, hK₁1, hK₂1, hK₁₂⟩ := hex_two
  have hBK_lt : ∀ K ∈ 𝒯.superclasses, K ≠ {1} →
      1 ≤ Set.ncard (K ∩ (P : Set C_n)) ∧ Set.ncard (K ∩ (P : Set C_n)) ≤ p - 2 := by
    intro K hK hK1
    have h1_not_K : (1 : C_n) ∉ K := fun h1K ↦ hK1 <|
      Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK h1K
        𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1)
    let K' := if K = K₁ then K₂ else K₁
    have hK' : K' ∈ 𝒯.superclasses := by dsimp [K']; split_ifs <;> assumption
    have hK'1 : K' ≠ {1} := by dsimp [K']; split_ifs <;> assumption
    have hKK' : K ≠ K' := by
      dsimp [K']; split_ifs with h
      · exact h ▸ hK₁₂
      · exact h
    have h1_not_K' : (1 : C_n) ∉ K' := fun h1K' ↦ hK'1 <|
      Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK' h1K'
        𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1)
    have hdisj : Disjoint (K ∩ (P : Set C_n)) (K' ∩ (P : Set C_n)) := by
      rw [Set.disjoint_left]
      rintro x ⟨hxK, -⟩ ⟨hxK', -⟩
      exact hKK' (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK hxK hK' hxK')
    have hsub : (K ∩ (P : Set C_n)) ∪ (K' ∩ (P : Set C_n)) ⊆ (P : Set C_n) \ {1} := by
      rintro x (⟨hxK, hxP⟩ | ⟨hxK', hxP⟩)
      · exact ⟨hxP, fun h1 ↦ h1_not_K (h1 ▸ hxK)⟩
      · exact ⟨hxP, fun h1 ↦ h1_not_K' (h1 ▸ hxK')⟩
    have hcard_union :
        Set.ncard (K ∩ (P : Set C_n)) + Set.ncard (K' ∩ (P : Set C_n)) ≤ p - 1 := by
      calc
        Set.ncard (K ∩ (P : Set C_n)) + Set.ncard (K' ∩ (P : Set C_n))
          = Set.ncard ((K ∩ (P : Set C_n)) ∪ (K' ∩ (P : Set C_n))) :=
            (Set.ncard_union_eq hdisj).symm
        _ ≤ Set.ncard ((P : Set C_n) \ {1}) := Set.ncard_le_ncard hsub
        _ = p - 1 := by
            rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr P.one_mem), Set.ncard_singleton,
              ← Nat.card_coe_set_eq (P : Set C_n)]
            change Nat.card P - 1 = p - 1
            rw [hP_card]
    have hpos1 : 1 ≤ Set.ncard (K ∩ (P : Set C_n)) :=
      (Set.ncard_pos (Set.toFinite _)).mpr (hBK_ne K hK hK1)
    have hpos2 : 1 ≤ Set.ncard (K' ∩ (P : Set C_n)) :=
      (Set.ncard_pos (Set.toFinite _)).mpr (hBK_ne K' hK' hK'1)
    omega
  let K' : Set C_n := if K₁ ≠ K₁⁻¹ then K₁ else K₂
  have hK' : K' ∈ 𝒯.superclasses := by dsimp [K']; split_ifs <;> assumption
  have hK'1 : K' ≠ {1} := by dsimp [K']; split_ifs <;> assumption
  have hK₁_ne_K'inv : K₁ ≠ K'⁻¹ := by
    by_cases h : K₁ ≠ K₁⁻¹
    · simp [K', h]
    · have hEq1 : K₁ = K₁⁻¹ := not_ne_iff.mp h
      have hEq' : K' = K₂ := ite_eq_right h
      rw [hEq']
      intro heq
      have hK₂_eq : K₂ = K₁⁻¹ := by
        have hinv := congrArg Inv.inv heq
        simpa using hinv.symm
      exact hK₁₂ (hEq1.trans hK₂_eq.symm)
  let B₁ := K₁ ∩ (P : Set C_n)
  let U₁ := K₁ \ (P : Set C_n)
  let B₂ := K' ∩ (P : Set C_n)
  let U₂ := K' \ (P : Set C_n)
  let b₁ : ℤ := Set.ncard B₁
  let b₂ : ℤ := Set.ncard B₂
  let W : MonoidAlgebra ℤ C_n :=
    setSum ℤ K₁ * setSum ℤ K' - b₁ • setSum ℤ K' - b₂ • setSum ℤ K₁
  have hsplit : ∀ C : Set C_n, setSum ℤ C =
      setSum ℤ (C ∩ (P : Set C_n)) + setSum ℤ (C \ (P : Set C_n)) := fun C ↦ by
    ext g
    rw [MonoidAlgebra.coeff_add, add_apply, coeff_setSum, coeff_setSum, coeff_setSum]
    by_cases hgC : g ∈ C <;> by_cases hgP : g ∈ (P : Set C_n) <;> simp [hgC, hgP]
  obtain ⟨q₁, hq₁⟩ := exists_mul_setSum_of_le_radSubgroup_int (hU_rad K₁ hK₁ hK₁1)
  obtain ⟨q₂, hq₂⟩ := exists_mul_setSum_of_le_radSubgroup_int (hU_rad K' hK' hK'1)
  have hP_sq : setSum ℤ (P : Set C_n) * setSum ℤ (P : Set C_n) =
      (p : ℤ) • setSum ℤ (P : Set C_n) := by
    have hsq := mul_setSum_subgroup_int P Set.Subset.rfl
    have hcard_P : Set.ncard (P : Set C_n) = p :=
      (Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card
    rwa [hcard_P] at hsq
  have hB₁_P : setSum ℤ B₁ * setSum ℤ (P : Set C_n) = b₁ • setSum ℤ (P : Set C_n) :=
    mul_setSum_subgroup_int P Set.inter_subset_right
  have hB₂_P : setSum ℤ B₂ * setSum ℤ (P : Set C_n) = b₂ • setSum ℤ (P : Set C_n) :=
    mul_setSum_subgroup_int P Set.inter_subset_right
  let W_inner : MonoidAlgebra ℤ C_n :=
    setSum ℤ B₁ * setSum ℤ B₂ - b₁ • setSum ℤ B₂ - b₂ • setSum ℤ B₁
  have hW_mod_p : W - W_inner = (p : ℤ) • (q₁ * q₂ * setSum ℤ (P : Set C_n)) := by
    have hu₁ : setSum ℤ U₁ = q₁ * setSum ℤ (P : Set C_n) := hq₁
    have hu₂ : setSum ℤ U₂ = q₂ * setSum ℤ (P : Set C_n) := hq₂
    dsimp only [W, W_inner]
    rw [hsplit K₁, hsplit K']
    change (setSum ℤ B₁ + setSum ℤ U₁) * (setSum ℤ B₂ + setSum ℤ U₂) -
        b₁ • (setSum ℤ B₂ + setSum ℤ U₂) - b₂ • (setSum ℤ B₁ + setSum ℤ U₁) -
        (setSum ℤ B₁ * setSum ℤ B₂ - b₁ • setSum ℤ B₂ - b₂ • setSum ℤ B₁) = _
    rw [hu₁, hu₂]
    simp only [zsmul_eq_mul] at hP_sq hB₁_P hB₂_P ⊢
    calc
      (setSum ℤ B₁ + q₁ * setSum ℤ (P : Set C_n)) *
          (setSum ℤ B₂ + q₂ * setSum ℤ (P : Set C_n)) -
          (b₁ : MonoidAlgebra ℤ C_n) * (setSum ℤ B₂ + q₂ * setSum ℤ (P : Set C_n)) -
          (b₂ : MonoidAlgebra ℤ C_n) * (setSum ℤ B₁ + q₁ * setSum ℤ (P : Set C_n)) -
          (setSum ℤ B₁ * setSum ℤ B₂ - (b₁ : MonoidAlgebra ℤ C_n) * setSum ℤ B₂ -
            (b₂ : MonoidAlgebra ℤ C_n) * setSum ℤ B₁)
        = (setSum ℤ B₁ * setSum ℤ (P : Set C_n)) * q₂ -
            (b₁ : MonoidAlgebra ℤ C_n) * setSum ℤ (P : Set C_n) * q₂ +
            (setSum ℤ B₂ * setSum ℤ (P : Set C_n)) * q₁ -
            (b₂ : MonoidAlgebra ℤ C_n) * setSum ℤ (P : Set C_n) * q₁ +
            q₁ * q₂ * (setSum ℤ (P : Set C_n) * setSum ℤ (P : Set C_n)) := by ring
      _ = ((p : ℤ) : MonoidAlgebra ℤ C_n) * (q₁ * q₂ * setSum ℤ (P : Set C_n)) := by
          rw [hB₁_P, hB₂_P, hP_sq]; ring
  have hWinner_out : ∀ g ∉ (P : Set C_n), W_inner.coeff g = 0 := by
    intro g hgP
    have hmul0 : (setSum ℤ B₁ * setSum ℤ B₂).coeff g = 0 := by
      let _ : Fintype B₁ := Fintype.ofFinite B₁
      let _ : Fintype B₂ := Fintype.ofFinite B₂
      rw [setSum_def, setSum_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦
        ite_eq_right fun hxy ↦ hgP ?_
      rw [hxy]
      exact P.mul_mem (Set.mem_toFinset.mp hx).2 (Set.mem_toFinset.mp hy).2
    have h10 : (setSum ℤ B₁).coeff g = 0 := by
      rw [coeff_setSum, ite_eq_right fun hm ↦ hgP hm.2]
    have h20 : (setSum ℤ B₂).coeff g = 0 := by
      rw [coeff_setSum, ite_eq_right fun hm ↦ hgP hm.2]
    dsimp only [W_inner]
    rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub, sub_apply, sub_apply,
      MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply, hmul0, h10, h20]
    simp
  have hdvd_out : ∀ g ∉ (P : Set C_n), (p : ℤ) ∣ W.coeff g := by
    intro g hgP
    have hstep := congrArg (fun z : MonoidAlgebra ℤ C_n ↦ z.coeff g) hW_mod_p
    rw [MonoidAlgebra.coeff_sub, sub_apply, MonoidAlgebra.coeff_smul_apply,
      zsmul_eq_mul, hWinner_out g hgP, sub_zero] at hstep
    exact ⟨(q₁ * q₂ * setSum ℤ (P : Set C_n)).coeff g, hstep⟩
  let φ_C : MonoidAlgebra ℤ C_n →+* MonoidAlgebra ℂ C_n :=
    intCastMonoidAlgebraHom ℂ C_n
  have hWC_mem : φ_C W ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := by
    dsimp only [W]
    rw [map_sub, map_sub, map_mul, map_zsmul, map_zsmul, intCastMonoidAlgebraHom_setSum,
      intCastMonoidAlgebraHom_setSum]
    have halg := isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum
    have hK₁_mem : setSum ℂ K₁ ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
      Submodule.subset_span ⟨K₁, hK₁, rfl⟩
    have hK'_mem : setSum ℂ K' ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
      Submodule.subset_span ⟨K', hK', rfl⟩
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (halg.2.2 _ hK₁_mem _ hK'_mem) (zsmul_mem hK'_mem b₁))
      (zsmul_mem hK₁_mem b₂)
  have hW_const : ∀ C ∈ 𝒯.superclasses, ∀ x ∈ C, ∀ y ∈ C, W.coeff x = W.coeff y := by
    intro C hC x hx y hy
    have hc := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hWC_mem C hC x hx y hy
    rw [coeff_intCastMonoidAlgebraHom, coeff_intCastMonoidAlgebraHom] at hc
    exact Int.cast_injective hc
  have hW_one : W.coeff 1 = 0 := by
    have h1_not_K₁ : (1 : C_n) ∉ K₁ := fun h1K ↦ hK₁1 <|
      Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK₁ h1K
        𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1)
    have h1_not_K' : (1 : C_n) ∉ K' := fun h1K' ↦ hK'1 <|
      Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK' h1K'
        𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1)
    have hmul1 : (setSum ℤ K₁ * setSum ℤ K').coeff 1 = 0 := by
      let _ : Fintype K₁ := Fintype.ofFinite K₁
      let _ : Fintype K' := Fintype.ofFinite K'
      rw [setSum_def, setSum_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ite_eq_right fun hxy ↦ ?_
      have hx_inv : x = y⁻¹ := eq_inv_of_mul_eq_one_left hxy.symm
      exact hK₁_ne_K'inv (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
        hK₁ (Set.mem_toFinset.mp hx) (inv_mem_superclasses hK')
        (hx_inv ▸ Set.inv_mem_inv.mpr (Set.mem_toFinset.mp hy)))
    have hc1 : (setSum ℤ K₁).coeff 1 = 0 := by rw [coeff_setSum, ite_eq_right h1_not_K₁]
    have hc2 : (setSum ℤ K').coeff 1 = 0 := by rw [coeff_setSum, ite_eq_right h1_not_K']
    dsimp only [W]
    rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub, sub_apply, sub_apply,
      MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply, hmul1, hc1, hc2]
    simp
  have hdvd_all : ∀ g : C_n, (p : ℤ) ∣ W.coeff g := by
    intro g
    by_cases hg1 : g = 1
    · rw [hg1, hW_one]; exact dvd_zero _
    · obtain ⟨C, ⟨hC, hgC⟩, -⟩ := 𝒯.isPartition_superclasses.2 g
      have hC1 : C ≠ {1} := fun h ↦ hg1 (Set.mem_singleton_iff.mp (h ▸ hgC))
      obtain ⟨y, hyC, hyP⟩ := hUK_ne C hC hC1
      rw [hW_const C hC g hgC y hyC]
      exact hdvd_out y hyP
  let _ : Fintype P := Fintype.ofFinite P
  have hdvd_Winner : ∀ g ∈ (P : Set C_n), (p : ℤ) ∣ W_inner.coeff g := by
    intro g _hgP
    have hstep := congrArg (fun z : MonoidAlgebra ℤ C_n ↦ z.coeff g) hW_mod_p
    rw [MonoidAlgebra.coeff_sub, sub_apply, MonoidAlgebra.coeff_smul_apply,
      zsmul_eq_mul, Int.cast_id] at hstep
    have hEq : W_inner.coeff g =
        W.coeff g - (p : ℤ) * (q₁ * q₂ * setSum ℤ (P : Set C_n)).coeff g := by linarith
    rw [hEq]
    exact dvd_sub (hdvd_all g) (dvd_mul_right _ _)
  have hsum_P_dvd : (p : ℤ) ∣ ∑ g ∈ (P : Set C_n).toFinset, W_inner.coeff g :=
    Finset.dvd_sum fun g hg ↦ hdvd_Winner g (Set.mem_toFinset.mp hg)
  have hsum_setSum_P : ∀ B : Set C_n, B ⊆ (P : Set C_n) →
      ∑ g ∈ (P : Set C_n).toFinset, (setSum ℤ B).coeff g = (Set.ncard B : ℤ) := by
    intro B hBP
    let _ : Fintype B := Fintype.ofFinite B
    have hsub : B.toFinset ⊆ (P : Set C_n).toFinset := Set.toFinset_subset_toFinset.mpr hBP
    rw [← Finset.sum_subset hsub]
    · have h1 : ∀ g ∈ B.toFinset, (setSum ℤ B).coeff g = 1 := fun g hg ↦ by
        rw [coeff_setSum, ite_eq_left (Set.mem_toFinset.mp hg)]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Set.toFinset_card,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, nsmul_one]
    · intro g _ hgB
      rw [coeff_setSum, ite_eq_right (by simpa using hgB)]
  have hsum_mul_P :
      ∑ g ∈ (P : Set C_n).toFinset, (setSum ℤ B₁ * setSum ℤ B₂).coeff g = b₁ * b₂ := by
    let _ : Fintype B₁ := Fintype.ofFinite B₁
    let _ : Fintype B₂ := Fintype.ofFinite B₂
    rw [setSum_def, setSum_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.coeff_sum, sum_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ x ∈ B₁.toFinset, ∑ g ∈ (P : Set C_n).toFinset, ∑ y ∈ B₂.toFinset,
        (MonoidAlgebra.of ℤ C_n x * MonoidAlgebra.of ℤ C_n y).coeff g = b₂ := by
      intro x hx
      rw [Finset.sum_comm]
      have hy1 : ∀ y ∈ B₂.toFinset, ∑ g ∈ (P : Set C_n).toFinset,
          (MonoidAlgebra.of ℤ C_n x * MonoidAlgebra.of ℤ C_n y).coeff g = 1 := by
        intro y hy
        have hxyP : x * y ∈ (P : Set C_n).toFinset :=
          Set.mem_toFinset.mpr (P.mul_mem (Set.mem_toFinset.mp hx).2 (Set.mem_toFinset.mp hy).2)
        rw [Finset.sum_eq_single (x * y)]
        · simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.coeff_single]
        · intro g _ hne
          simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.coeff_single, hne.symm]
        · exact fun h ↦ absurd hxyP h
      rw [Finset.sum_congr rfl hy1, Finset.sum_const, Set.toFinset_card,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, nsmul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Set.toFinset_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← natCast_zsmul, zsmul_eq_mul, Int.cast_id]
  have hsum_Winner : ∑ g ∈ (P : Set C_n).toFinset, W_inner.coeff g = -(b₁ * b₂) := by
    have hterm : ∀ g : C_n, W_inner.coeff g = (setSum ℤ B₁ * setSum ℤ B₂).coeff g -
        b₁ * (setSum ℤ B₂).coeff g - b₂ * (setSum ℤ B₁).coeff g := fun g ↦ by
      dsimp only [W_inner]
      rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub, sub_apply, sub_apply,
        MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_mul_P, hsum_setSum_P B₂ Set.inter_subset_right,
      hsum_setSum_P B₁ Set.inter_subset_right]
    dsimp only [b₁, b₂]; ring
  rw [hsum_Winner, dvd_neg] at hsum_P_dvd
  dsimp only [b₁, b₂] at hsum_P_dvd
  have hnat_dvd : p ∣ Set.ncard B₁ * Set.ncard B₂ := by
    exact_mod_cast hsum_P_dvd
  obtain ⟨hb₁_lo, hb₁_hi⟩ := hBK_lt K₁ hK₁ hK₁1
  obtain ⟨hb₂_lo, hb₂_hi⟩ := hBK_lt K' hK' hK'1
  rcases hp.dvd_mul.mp hnat_dvd with hd1 | hd2
  · exact absurd (Nat.le_of_dvd hb₁_lo hd1) (by omega)
  · exact absurd (Nat.le_of_dvd hb₂_lo hd2) (by omega)

end WielandtPrimitivity

end PaperLib.RepresentationTheory.Rep.Supercharacter
