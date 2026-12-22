module

public import PaperLib.RingTheory.LocalRing.Domination
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.AdicCompletion.AlgHom

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Int.Basic
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Domination, Krull Subspaces, Chevalley's Theorem, and Cofinal Ideal-Chain Vanishing

This module develops domination and Krull subspace theory for local rings, Chevalley's theorem for
complete Noetherian local rings, the completion-injectivity criterion for Krull subspaces, and a
cofinal ideal-chain submodule vanishing principle:

1. **Domination of local rings (`IsLocalRing.Dominates`)**: a local algebra `R₁ → R₂` satisfies
   `Dominates R₁ R₂` when `algebraMap R₁ R₂` is both injective and a local ring homomorphism. We
   establish characterizations via contraction and extension of maximal ideals, reflexivity and
   transitivity along scalar towers, subring characterizations, and the bridge to the domination
   partial order on `LocalSubring R`.
2. **Krull subspaces (`IsLocalRing.IsKrullSubspace`)**: a local algebra `R₁ → R₂` is a Krull
   subspace when `algebraMap R₁ R₂` is injective and induces the `𝔪₁`-adic topology on `R₁` from
   the `𝔪₂`-adic topology on `R₂`. We show that every Krull subspace is dominated, characterize
   `IsKrullSubspace R₁ R₂` by cofinality of contracted maximal-ideal powers (both in quantifier
   form and via a divergent sequence `a : ℕ → ℕ`), deduce the subring intersection formulation, and
   prove reflexivity, transitivity, and right cancellation.
3. **Chevalley's theorem and the completion-injectivity criterion**: in a complete Noetherian local
   ring `(R, 𝔪)`, every descending chain of ideals `I : ℕ → Ideal R` with trivial intersection
   satisfies `∀ k, ∃ n, I n ≤ 𝔪 ^ k`. Defining the canonical completion ring homomorphism
   `IsLocalRing.adicCompletionMap R₁ R₂` for a local algebra `R₁ → R₂` between Noetherian local
   rings, we prove that `IsKrullSubspace R₁ R₂` holds if and only if `adicCompletionMap R₁ R₂` is
   injective.
4. **Cofinal ideal-chain submodule vanishing**: for an `A`-linear map `φ : A →ₗ[A] M` from a
   Noetherian local ring `A` to a finitely generated `A`-module `M`, if a family of ideals
   `I : ℕ → Ideal A` has constant image `N` from some index `k₀` onward and is cofinal in the
   powers of `maximalIdeal A`, then `N = ⊥`, together with a positive-indexed sequence corollary.
5. **Examples and counterexamples**: nontrivial examples of Krull subspaces and cofinal
   ideal-chain vanishing on `PowerSeries ℚ`, the non-dominated local subring `ℤ_(2) ⊆ ℚ`, and a
   counterexample on `PowerSeries (PowerSeries ℚ)` showing that cofinality cannot be dropped.

## Main declarations

- `IsLocalRing.Dominates`, `IsLocalRing.dominates_def`, `IsLocalRing.dominates_iff`,
  `IsLocalRing.dominates_iff_comap_maximalIdeal`, `IsLocalRing.dominates_iff_map_maximalIdeal_le`,
  `IsLocalRing.dominates_refl`, `IsLocalRing.dominates_trans`,
  `IsLocalRing.dominates_subring_iff`, `IsLocalRing.dominates_subring_iff_image_subset`,
  `IsLocalRing.dominates_subring_iff_image_eq_inter`
- `LocalSubring.le_iff_dominates_of_le`, `LocalSubring.le_iff_dominates`
- `IsLocalRing.IsKrullSubspace`, `IsLocalRing.isKrullSubspace_def`,
  `IsLocalRing.isKrullSubspace_iff`, `IsLocalRing.IsKrullSubspace.dominates`,
  `IsLocalRing.isKrullSubspace_iff_dominates_and_exists_le`,
  `IsLocalRing.isKrullSubspace_iff_dominates_and_tendsto`,
  `IsLocalRing.isKrullSubspace_subring_iff_inter_subset`,
  `IsLocalRing.isKrullSubspace_refl`, `IsLocalRing.isKrullSubspace_trans`,
  `IsLocalRing.isKrullSubspace_of_comp_right`
- `IsLocalRing.exists_le_maximalIdeal_pow_of_iInf_eq_bot`,
  `IsLocalRing.adicCompletionMap`, `IsLocalRing.adicCompletionMap_def`,
  `IsLocalRing.adicCompletionMap_of`, `IsLocalRing.adicCompletionMap_algebraMap`,
  `IsLocalRing.instIsLocalHomAdicCompletionMap`,
  `IsLocalRing.isKrullSubspace_of_injective_adicCompletionMap`,
  `IsLocalRing.injective_adicCompletionMap_of_isKrullSubspace`,
  `IsLocalRing.isKrullSubspace_iff_injective_adicCompletionMap`
- `IsLocalRing.eq_bot_of_map_eq_of_forall_exists_le_maximalIdeal_pow`,
  `IsLocalRing.eq_bot_of_forall_pos_map_eq_of_seq_le_maximalIdeal_pow`
- `IsLocalRing.exists_nontrivial_isKrullSubspace_powerSeries_rat`,
  `IsLocalRing.exists_cofinal_vanishing_witness_powerSeries_rat`,
  `IsLocalRing.exists_localSubring_not_dominates_and_not_isKrullSubspace_rat`,
  `IsLocalRing.exists_non_cofinal_ideal_chain_nonzero_map_powerSeries_rat`

## References

* Osamu Fujino, *Log canonical inversion of adjunction*, arXiv:2308.03498 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace IsLocalRing

/-! ### 1. Domination of local rings -/

section Domination

/-- A commutative ring `R₂` dominates a commutative ring `R₁` (equivalently, `R₁` is dominated by
`R₂`) along an algebra structure `Algebra R₁ R₂` if `algebraMap R₁ R₂` is both injective and a
local ring homomorphism. -/
@[expose]
def Dominates (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] : Prop :=
  Function.Injective (algebraMap R₁ R₂) ∧ IsLocalHom (algebraMap R₁ R₂)

variable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂]

/-- Definitional unfolding of `IsLocalRing.Dominates`. -/
lemma dominates_def :
    Dominates R₁ R₂ = (Function.Injective (algebraMap R₁ R₂) ∧ IsLocalHom (algebraMap R₁ R₂)) :=
  rfl

/-- Logical characterization of `IsLocalRing.Dominates`. -/
@[simp, grind =]
lemma dominates_iff :
    Dominates R₁ R₂ ↔ Function.Injective (algebraMap R₁ R₂) ∧ IsLocalHom (algebraMap R₁ R₂) :=
  Iff.rfl

variable {R₁ R₂}

/-- Domination implies injectivity of `algebraMap R₁ R₂`. -/
lemma Dominates.injective (h : Dominates R₁ R₂) : Function.Injective (algebraMap R₁ R₂) :=
  h.1

/-- Domination implies that `algebraMap R₁ R₂` is a local ring homomorphism. -/
lemma Dominates.isLocalHom (h : Dominates R₁ R₂) : IsLocalHom (algebraMap R₁ R₂) :=
  h.2

/-- Every commutative ring dominates itself along the identity algebra structure. -/
theorem dominates_refl (R : Type*) [CommRing R] : Dominates R R :=
  ⟨Function.injective_id, isLocalHom_id R⟩

/-- Domination is transitive along a scalar tower `R₁ → R₂ → R₃`. -/
theorem dominates_trans {R₃ : Type*} [CommRing R₃]
    [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    (h₁₂ : Dominates R₁ R₂) (h₂₃ : Dominates R₂ R₃) : Dominates R₁ R₃ := by
  have hcomp : algebraMap R₁ R₃ = (algebraMap R₂ R₃).comp (algebraMap R₁ R₂) :=
    IsScalarTower.algebraMap_eq R₁ R₂ R₃
  have := h₁₂.isLocalHom
  have := h₂₃.isLocalHom
  exact ⟨hcomp ▸ h₂₃.injective.comp h₁₂.injective,
    hcomp ▸ RingHom.isLocalHom_comp (algebraMap R₂ R₃) (algebraMap R₁ R₂)⟩

/-- Domination of local rings is equivalent to injectivity of `algebraMap R₁ R₂` together with the
contraction identity `𝔪₂ ∩ R₁ = 𝔪₁`. -/
theorem dominates_iff_comap_maximalIdeal [IsLocalRing R₁] [IsLocalRing R₂] :
    Dominates R₁ R₂ ↔
      Function.Injective (algebraMap R₁ R₂) ∧
        (maximalIdeal R₂).comap (algebraMap R₁ R₂) = maximalIdeal R₁ :=
  and_congr_right fun _ ↦ (local_hom_tfae (algebraMap R₁ R₂)).out 1 5

/-- Domination of local rings is equivalent to injectivity of `algebraMap R₁ R₂` together with the
extension inclusion `𝔪₁ R₂ ≤ 𝔪₂`. -/
theorem dominates_iff_map_maximalIdeal_le [IsLocalRing R₁] [IsLocalRing R₂] :
    Dominates R₁ R₂ ↔
      Function.Injective (algebraMap R₁ R₂) ∧
        (maximalIdeal R₁).map (algebraMap R₁ R₂) ≤ maximalIdeal R₂ :=
  and_congr_right fun _ ↦ (local_hom_tfae (algebraMap R₁ R₂)).out 1 3

end Domination

section DominationSubring

variable {R₂ : Type*} [CommRing R₂] [IsLocalRing R₂]

/-- For a local subring `R₁ : Subring R₂`, domination `Dominates R₁ R₂` is equivalent to the
maximal-ideal contraction identity `𝔪₂.comap R₁.subtype = 𝔪₁`. -/
theorem dominates_subring_iff (R₁ : Subring R₂) [IsLocalRing R₁] :
    Dominates R₁ R₂ ↔ (maximalIdeal R₂).comap R₁.subtype = maximalIdeal R₁ := by
  rw [dominates_iff_comap_maximalIdeal, Algebra.algebraMap_ofSubring]
  exact and_iff_right Subtype.val_injective

/-- For a local subring `R₁ : Subring R₂`, domination `Dominates R₁ R₂` holds if and only if
`𝔪₁ ⊆ 𝔪₂` as subsets of `R₂`. -/
theorem dominates_subring_iff_image_subset (R₁ : Subring R₂) [IsLocalRing R₁] :
    Dominates R₁ R₂ ↔
      (Subtype.val '' (maximalIdeal R₁ : Set R₁)) ⊆ (maximalIdeal R₂ : Set R₂) := by
  rw [dominates_iff, Algebra.algebraMap_ofSubring, and_iff_right R₁.subtype_injective]
  exact (local_hom_tfae R₁.subtype).out 1 2

/-- For a local subring `R₁ : Subring R₂`, domination `Dominates R₁ R₂` holds if and only if the
ambient image of `𝔪₁` equals `𝔪₂ ∩ R₁`. -/
theorem dominates_subring_iff_image_eq_inter (R₁ : Subring R₂) [IsLocalRing R₁] :
    Dominates R₁ R₂ ↔
      (Subtype.val '' (maximalIdeal R₁ : Set R₁)) =
        (maximalIdeal R₂ : Set R₂) ∩ (R₁ : Set R₂) := by
  rw [dominates_subring_iff]
  refine ⟨fun hcomap ↦ Set.ext fun r ↦ ⟨?_, ?_⟩, fun hset ↦ Ideal.ext fun a ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    have ha₂ : (a : R₂) ∈ maximalIdeal R₂ := by
      rw [SetLike.mem_coe, ← hcomap, Ideal.mem_comap] at ha
      exact ha
    exact ⟨ha₂, a.property⟩
  · rintro ⟨hr₂, hr₁⟩
    refine ⟨⟨r, hr₁⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, ← hcomap, Ideal.mem_comap]
    exact hr₂
  · rw [Ideal.mem_comap]
    refine ⟨fun ha₂ ↦ ?_, fun ha₁ ↦ ?_⟩
    · have hmem : (a : R₂) ∈ (maximalIdeal R₂ : Set R₂) ∩ (R₁ : Set R₂) := ⟨ha₂, a.property⟩
      rw [← hset] at hmem
      obtain ⟨a', ha', ha'r⟩ := hmem
      exact Subtype.ext ha'r ▸ ha'
    · have hmem : (a : R₂) ∈ Subtype.val '' (maximalIdeal R₁ : Set R₁) := ⟨a, ha₁, rfl⟩
      rw [hset] at hmem
      exact hmem.1

end DominationSubring

end IsLocalRing

namespace LocalSubring

section DominationBridge

variable {R : Type*} [CommRing R]

/-- Given `h : A.toSubring ≤ B.toSubring`, domination `A ≤ B` in `LocalSubring R` is equivalent to
`IsLocalRing.Dominates` along `Subring.inclusion h`. -/
theorem le_iff_dominates_of_le {A B : LocalSubring R} (h : A.toSubring ≤ B.toSubring) :
    A ≤ B ↔ @IsLocalRing.Dominates A.toSubring B.toSubring _ _
      (Subring.inclusion h).toAlgebra := by
  let _ := (Subring.inclusion h).toAlgebra
  rw [le_iff_isLocalHom_of_le h, IsLocalRing.dominates_iff]
  exact (and_iff_right (Subring.inclusion_injective h)).symm

/-- Domination `A ≤ B` in `LocalSubring R` holds if and only if `A.toSubring ≤ B.toSubring` and
`IsLocalRing.Dominates` holds along the resulting subring inclusion. -/
theorem le_iff_dominates {A B : LocalSubring R} :
    A ≤ B ↔ ∃ h : A.toSubring ≤ B.toSubring,
      @IsLocalRing.Dominates A.toSubring B.toSubring _ _ (Subring.inclusion h).toAlgebra :=
  ⟨fun hab ↦ ⟨hab.1, (le_iff_dominates_of_le hab.1).mp hab⟩,
   fun ⟨h, hdom⟩ ↦ (le_iff_dominates_of_le h).mpr hdom⟩

end DominationBridge

end LocalSubring

namespace IsLocalRing

/-! ### 2. Krull subspaces of local rings -/

section KrullSubspace

/-- A local ring `R₁` is a Krull subspace of a local ring `R₂` along `Algebra R₁ R₂` if
`algebraMap R₁ R₂` is injective and induces the `𝔪₁`-adic topology on `R₁` from the `𝔪₂`-adic
topology on `R₂`. -/
@[expose]
def IsKrullSubspace (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
    [Algebra R₁ R₂] : Prop :=
  Function.Injective (algebraMap R₁ R₂) ∧
    @Topology.IsInducing R₁ R₂ (Ideal.adicTopology (maximalIdeal R₁))
      (Ideal.adicTopology (maximalIdeal R₂)) (algebraMap R₁ R₂)

variable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
  [Algebra R₁ R₂]

/-- Definitional unfolding of `IsLocalRing.IsKrullSubspace`. -/
lemma isKrullSubspace_def :
    IsKrullSubspace R₁ R₂ =
      (Function.Injective (algebraMap R₁ R₂) ∧
        @Topology.IsInducing R₁ R₂ (Ideal.adicTopology (maximalIdeal R₁))
          (Ideal.adicTopology (maximalIdeal R₂)) (algebraMap R₁ R₂)) :=
  rfl

/-- Logical characterization of `IsLocalRing.IsKrullSubspace`. -/
@[simp, grind =]
lemma isKrullSubspace_iff :
    IsKrullSubspace R₁ R₂ ↔
      Function.Injective (algebraMap R₁ R₂) ∧
        @Topology.IsInducing R₁ R₂ (Ideal.adicTopology (maximalIdeal R₁))
          (Ideal.adicTopology (maximalIdeal R₂)) (algebraMap R₁ R₂) :=
  Iff.rfl

variable {R₁ R₂}

/-- A Krull subspace embedding has injective structure map `algebraMap R₁ R₂`. -/
lemma IsKrullSubspace.injective (h : IsKrullSubspace R₁ R₂) :
    Function.Injective (algebraMap R₁ R₂) :=
  h.1

/-- A Krull subspace embedding is topologically inducing for the maximal-ideal adic topologies. -/
lemma IsKrullSubspace.isInducing (h : IsKrullSubspace R₁ R₂) :
    @Topology.IsInducing R₁ R₂ (Ideal.adicTopology (maximalIdeal R₁))
      (Ideal.adicTopology (maximalIdeal R₂)) (algebraMap R₁ R₂) :=
  h.2

private lemma isInducing_adicTopology_iff :
    @Topology.IsInducing R₁ R₂ (Ideal.adicTopology (maximalIdeal R₁))
      (Ideal.adicTopology (maximalIdeal R₂)) (algebraMap R₁ R₂) ↔
      IsLocalHom (algebraMap R₁ R₂) ∧
        ∀ k : ℕ, ∃ n : ℕ,
          (maximalIdeal R₂ ^ n).comap (algebraMap R₁ R₂) ≤ maximalIdeal R₁ ^ k := by
  let _ : TopologicalSpace R₁ := Ideal.adicTopology (maximalIdeal R₁)
  let _ : TopologicalSpace R₂ := Ideal.adicTopology (maximalIdeal R₂)
  have _ : IsTopologicalRing R₁ := (maximalIdeal R₁).nonarchimedean.toIsTopologicalRing
  have _ : IsTopologicalRing R₂ := (maximalIdeal R₂).nonarchimedean.toIsTopologicalRing
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  have hB₁ : (@nhds R₁ (Ideal.adicTopology (maximalIdeal R₁)) 0).HasBasis
      (fun _ : ℕ ↦ True) (fun k ↦ ((maximalIdeal R₁ ^ k : Ideal R₁) : Set R₁)) :=
    Ideal.hasBasis_nhds_zero_adic (maximalIdeal R₁)
  have hB₂ : (Filter.comap (algebraMap R₁ R₂)
      (@nhds R₂ (Ideal.adicTopology (maximalIdeal R₂)) 0)).HasBasis
      (fun _ : ℕ ↦ True)
      (fun n ↦ (algebraMap R₁ R₂) ⁻¹' ((maximalIdeal R₂ ^ n : Ideal R₂) : Set R₂)) :=
    (Ideal.hasBasis_nhds_zero_adic (maximalIdeal R₂)).comap (algebraMap R₁ R₂)
  rw [le_antisymm_iff, hB₁.le_basis_iff hB₂, hB₂.le_basis_iff hB₁]
  constructor
  · rintro ⟨hle₁, hle₂⟩
    refine ⟨?_, fun k ↦ ?_⟩
    · obtain ⟨k, -, hk⟩ := hle₁ 1 trivial
      rw [pow_one] at hk
      refine ((local_hom_tfae (algebraMap R₁ R₂)).out 4 1).mp ?_
      have hprime : ((maximalIdeal R₂).comap (algebraMap R₁ R₂)).IsPrime :=
        Ideal.IsPrime.comap (algebraMap R₁ R₂)
      intro x hx
      have hxk : x ^ k ∈ (maximalIdeal R₂).comap (algebraMap R₁ R₂) :=
        Ideal.mem_comap.mpr (hk (Ideal.pow_mem_pow hx k))
      exact hprime.mem_of_pow_mem k hxk
    · obtain ⟨n, -, hn⟩ := hle₂ k trivial
      exact ⟨n, fun x hx ↦ hn hx⟩
  · rintro ⟨hloc, hcof⟩
    refine ⟨fun n _ ↦ ⟨n, trivial, fun x hx ↦ ?_⟩, fun k _ ↦ ?_⟩
    · have hle : maximalIdeal R₁ ≤ (maximalIdeal R₂).comap (algebraMap R₁ R₂) :=
        ((local_hom_tfae (algebraMap R₁ R₂)).out 1 4).mp hloc
      have hpow : maximalIdeal R₁ ^ n ≤ (maximalIdeal R₂ ^ n).comap (algebraMap R₁ R₂) :=
        (Ideal.pow_right_mono hle n).trans (Ideal.le_comap_pow (algebraMap R₁ R₂) n)
      exact hpow hx
    · obtain ⟨n, hn⟩ := hcof k
      exact ⟨n, trivial, fun x hx ↦ hn hx⟩

/-- Every Krull subspace `R₁ → R₂` is dominated (`Dominates R₁ R₂`). -/
theorem IsKrullSubspace.dominates (h : IsKrullSubspace R₁ R₂) : Dominates R₁ R₂ :=
  ⟨h.injective, (isInducing_adicTopology_iff.mp h.isInducing).1⟩

/-- A local algebra `R₁ → R₂` is a Krull subspace if and only if `R₂` dominates `R₁` and every
power of `maximalIdeal R₁` contains the contraction of some power of `maximalIdeal R₂`. -/
theorem isKrullSubspace_iff_dominates_and_exists_le :
    IsKrullSubspace R₁ R₂ ↔
      Dominates R₁ R₂ ∧
        ∀ k : ℕ, ∃ n : ℕ,
          (maximalIdeal R₂ ^ n).comap (algebraMap R₁ R₂) ≤ maximalIdeal R₁ ^ k := by
  rw [isKrullSubspace_iff, dominates_iff, isInducing_adicTopology_iff, and_assoc]

/-- A local algebra `R₁ → R₂` is a Krull subspace if and only if `R₂` dominates `R₁` and there
exists a divergent sequence `a : ℕ → ℕ` such that `(maximalIdeal R₂ ^ n).comap (algebraMap R₁ R₂)`
is contained in `maximalIdeal R₁ ^ a n` for every `n : ℕ`. -/
theorem isKrullSubspace_iff_dominates_and_tendsto :
    IsKrullSubspace R₁ R₂ ↔
      Dominates R₁ R₂ ∧
        ∃ a : ℕ → ℕ, Filter.Tendsto a Filter.atTop Filter.atTop ∧
          ∀ n : ℕ, (maximalIdeal R₂ ^ n).comap (algebraMap R₁ R₂) ≤ maximalIdeal R₁ ^ a n := by
  rw [isKrullSubspace_iff_dominates_and_exists_le]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨a, ha, hle⟩ k ↦ ?_⟩
  · choose g hg using h
    let G : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k prev ↦ max (prev + 1) (g (k + 1)))
    have hG_zero : G 0 = 0 := rfl
    have hG_succ : ∀ k, G (k + 1) = max (G k + 1) (g (k + 1)) := fun _ ↦ rfl
    have hG_strictMono : StrictMono G := strictMono_nat_of_lt_succ fun k ↦ by
      rw [hG_succ]
      exact (Nat.lt_succ_self (G k)).trans_le (le_max_left _ _)
    have hG_le : ∀ k, (maximalIdeal R₂ ^ G k).comap (algebraMap R₁ R₂) ≤ maximalIdeal R₁ ^ k := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        refine (Ideal.comap_mono (Ideal.pow_le_pow_right ?_)).trans (hg (k + 1))
        rw [hG_succ]
        exact le_max_right _ _
    let a : ℕ → ℕ :=
      Nat.rec (motive := fun _ ↦ ℕ) 0 (fun n prev ↦ if G (prev + 1) ≤ n + 1 then prev + 1 else prev)
    have ha_bounds : ∀ n, G (a n) ≤ n ∧ n < G (a n + 1) := by
      intro n
      induction n with
      | zero =>
        exact ⟨by simp [a, hG_zero], hG_zero ▸ hG_strictMono Nat.zero_lt_one⟩
      | succ n ih =>
        change G (if G (a n + 1) ≤ n + 1 then a n + 1 else a n) ≤ n + 1 ∧
          n + 1 < G ((if G (a n + 1) ≤ n + 1 then a n + 1 else a n) + 1)
        by_cases hle : G (a n + 1) ≤ n + 1
        · simp only [hle, ↓reduceIte, true_and]
          have heq : G (a n + 1) = n + 1 := le_antisymm hle ih.2
          rw [← heq]
          exact hG_strictMono (Nat.lt_succ_self (a n + 1))
        · simp only [hle, ↓reduceIte]
          exact ⟨ih.1.trans (Nat.le_succ n), Nat.lt_of_not_ge hle⟩
    refine ⟨a, Filter.tendsto_atTop_atTop.mpr fun k ↦ ⟨G k, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
    · have hlt : G k < G (a n + 1) := hn.trans_lt (ha_bounds n).2
      exact Nat.lt_succ_iff.mp (hG_strictMono.lt_iff_lt.mp hlt)
    · exact (Ideal.comap_mono (Ideal.pow_le_pow_right (ha_bounds n).1)).trans (hG_le (a n))
  · obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ha k
    exact ⟨N, (hle N).trans (Ideal.pow_le_pow_right (hN N le_rfl))⟩

/-- Every local ring is a Krull subspace of itself along the identity algebra structure. -/
theorem isKrullSubspace_refl (R : Type*) [CommRing R] [IsLocalRing R] : IsKrullSubspace R R := by
  let _ : TopologicalSpace R := Ideal.adicTopology (maximalIdeal R)
  exact ⟨Function.injective_id, Topology.IsInducing.id⟩

/-- The Krull subspace relation is transitive along a scalar tower `R₁ → R₂ → R₃`. -/
theorem isKrullSubspace_trans {R₃ : Type*} [CommRing R₃] [IsLocalRing R₃]
    [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    (h₁₂ : IsKrullSubspace R₁ R₂) (h₂₃ : IsKrullSubspace R₂ R₃) :
    IsKrullSubspace R₁ R₃ := by
  let _ : TopologicalSpace R₁ := Ideal.adicTopology (maximalIdeal R₁)
  let _ : TopologicalSpace R₂ := Ideal.adicTopology (maximalIdeal R₂)
  let _ : TopologicalSpace R₃ := Ideal.adicTopology (maximalIdeal R₃)
  have hcomp : algebraMap R₁ R₃ = (algebraMap R₂ R₃).comp (algebraMap R₁ R₂) :=
    IsScalarTower.algebraMap_eq R₁ R₂ R₃
  exact ⟨hcomp ▸ h₂₃.injective.comp h₁₂.injective, hcomp ▸ h₂₃.isInducing.comp h₁₂.isInducing⟩

/-- Right cancellation for Krull subspaces: if `R₁ → R₂ → R₃` is a scalar tower of local rings
with `Dominates R₁ R₂`, `Dominates R₂ R₃`, and `IsKrullSubspace R₁ R₃`, then
`IsKrullSubspace R₁ R₂`. -/
theorem isKrullSubspace_of_comp_right {R₃ : Type*} [CommRing R₃] [IsLocalRing R₃]
    [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    (h₁₂ : Dominates R₁ R₂) (h₂₃ : Dominates R₂ R₃) (h₁₃ : IsKrullSubspace R₁ R₃) :
    IsKrullSubspace R₁ R₂ := by
  rw [isKrullSubspace_iff_dominates_and_exists_le] at h₁₃ ⊢
  refine ⟨h₁₂, fun k ↦ ?_⟩
  obtain ⟨n, hn⟩ := h₁₃.2 k
  refine ⟨n, ?_⟩
  have hloc₂₃ : maximalIdeal R₂ ≤ (maximalIdeal R₃).comap (algebraMap R₂ R₃) :=
    ((local_hom_tfae (algebraMap R₂ R₃)).out 1 4).mp h₂₃.isLocalHom
  have hpow₂₃ : maximalIdeal R₂ ^ n ≤ (maximalIdeal R₃ ^ n).comap (algebraMap R₂ R₃) :=
    (Ideal.pow_right_mono hloc₂₃ n).trans (Ideal.le_comap_pow (algebraMap R₂ R₃) n)
  have hcomp : algebraMap R₁ R₃ = (algebraMap R₂ R₃).comp (algebraMap R₁ R₂) :=
    IsScalarTower.algebraMap_eq R₁ R₂ R₃
  refine (Ideal.comap_mono hpow₂₃).trans ?_
  rw [Ideal.comap_comap, ← hcomp]
  exact hn

end KrullSubspace

section KrullSubspaceSubring

variable {R₂ : Type*} [CommRing R₂] [IsLocalRing R₂]

/-- Set-intersection formulation of `IsKrullSubspace` for a local subring `R₁ : Subring R₂`:
`R₁` is a Krull subspace of `R₂` if and only if `R₂` dominates `R₁` and there exists a divergent
sequence `a : ℕ → ℕ` such that `R₁ ∩ 𝔪₂ ^ n ⊆ 𝔪₁ ^ a n` inside `R₂` for every `n : ℕ`. -/
theorem isKrullSubspace_subring_iff_inter_subset (R₁ : Subring R₂) [IsLocalRing R₁] :
    IsKrullSubspace R₁ R₂ ↔
      Dominates R₁ R₂ ∧
        ∃ a : ℕ → ℕ, Filter.Tendsto a Filter.atTop Filter.atTop ∧
          ∀ n : ℕ, (R₁ : Set R₂) ∩ ((maximalIdeal R₂ ^ n : Ideal R₂) : Set R₂) ⊆
            Subtype.val '' ((maximalIdeal R₁ ^ a n : Ideal R₁) : Set R₁) := by
  rw [isKrullSubspace_iff_dominates_and_tendsto]
  refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ ⟨fun hle x hx ↦ ?_, fun hsub y hy ↦ ?_⟩
  · have hy : (⟨x, hx.1⟩ : R₁) ∈ (maximalIdeal R₂ ^ n).comap (algebraMap R₁ R₂) := by
      rw [Ideal.mem_comap, Algebra.algebraMap_ofSubring]
      exact hx.2
    exact ⟨⟨x, hx.1⟩, hle hy, rfl⟩
  · have hx : (y : R₂) ∈ (R₁ : Set R₂) ∩ ((maximalIdeal R₂ ^ n : Ideal R₂) : Set R₂) := by
      rw [Ideal.mem_comap, Algebra.algebraMap_ofSubring] at hy
      exact ⟨y.property, hy⟩
    obtain ⟨y', hy', hy'eq⟩ := hsub hx
    exact Subtype.ext hy'eq ▸ hy'

end KrullSubspaceSubring

/-! ### 3. Chevalley's theorem and the completion-injectivity criterion -/

section Chevalley

private lemma isArtinianRing_quotient_maximalIdeal_pow {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (k : ℕ) : IsArtinianRing (R ⧸ maximalIdeal R ^ k) := by
  by_cases htop : maximalIdeal R ^ k = ⊤
  · have : Subsingleton (R ⧸ maximalIdeal R ^ k) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact Ring.isArtinian_of_zero_eq_one (Subsingleton.elim 0 1)
  · have : Nontrivial (R ⧸ maximalIdeal R ^ k) := Ideal.Quotient.nontrivial_iff.mpr htop
    have : IsLocalRing (R ⧸ maximalIdeal R ^ k) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    refine ⟨k, ?_⟩
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (maximalIdeal R ^ k))
      Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.zero_eq_bot,
      Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

private lemma iInf_sup_maximalIdeal_pow_eq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (J : Ideal R) :
    (⨅ s : ℕ, (J ⊔ maximalIdeal R ^ s)) = J := by
  refine le_antisymm ?_ (le_iInf fun _ ↦ le_sup_left)
  by_cases hJ : J = ⊤
  · simp [hJ]
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  intro x hx
  have hmk : Ideal.Quotient.mk J x ∈ ⨅ s : ℕ, maximalIdeal (R ⧸ J) ^ s := by
    refine Ideal.mem_iInf.mpr fun s ↦ ?_
    have hxs : x ∈ J ⊔ maximalIdeal R ^ s := Ideal.mem_iInf.mp hx s
    obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hxs
    rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hj, zero_add,
      ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hy
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ J))
    (maximalIdeal.isMaximal (R ⧸ J)).ne_top, Ideal.mem_bot] at hmk
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk

/-- **Chevalley's theorem** for complete Noetherian local rings: if `I : ℕ → Ideal R` is a
descending chain of ideals with trivial intersection `⨅ n, I n = ⊥`, then every power of
`maximalIdeal R` contains `I n` for some `n : ℕ`. -/
theorem exists_le_maximalIdeal_pow_of_iInf_eq_bot {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    {I : ℕ → Ideal R} (hanti : Antitone I) (hbot : ⨅ n, I n = ⊥) (k : ℕ) :
    ∃ n : ℕ, I n ≤ maximalIdeal R ^ k := by
  by_contra hnot
  push Not at hnot
  -- For each `s`, `I n ⊔ 𝔪 ^ s` stabilizes because `R ⧸ 𝔪 ^ s` is Artinian.
  have hstab : ∀ s : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      I n ⊔ maximalIdeal R ^ s = I N ⊔ maximalIdeal R ^ s := by
    intro s
    have : IsArtinianRing (R ⧸ maximalIdeal R ^ s) :=
      isArtinianRing_quotient_maximalIdeal_pow s
    let f : ℕ →o (Ideal (R ⧸ maximalIdeal R ^ s))ᵒᵈ :=
      ⟨fun n ↦ OrderDual.toDual ((I n).map (Ideal.Quotient.mk (maximalIdeal R ^ s))),
       fun _ _ hmn ↦ Ideal.map_mono (hanti hmn)⟩
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes f
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmap : (I N).map (Ideal.Quotient.mk (maximalIdeal R ^ s)) =
        (I n).map (Ideal.Quotient.mk (maximalIdeal R ^ s)) := hN n hn
    have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk (maximalIdeal R ^ s))) hmap
    simp only [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      show Ideal.comap (Ideal.Quotient.mk (maximalIdeal R ^ s)) ⊥ = maximalIdeal R ^ s from
        Ideal.mk_ker] at hcomap
    exact hcomap.symm
  classical
  choose N hN using hstab
  -- Construct an increasing cofinal index sequence `seq` with `N (k + j) ≤ seq j`.
  let seq : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) (N k) (fun j prev ↦ max (prev + 1) (N (k + j + 1)))
  have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun j ↦
    (Nat.le_succ (seq j)).trans (le_max_left _ _)
  have hseq_id : ∀ j, j ≤ seq j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (Nat.succ_le_succ ih).trans (le_max_left _ _)
  have hN_le_seq : ∀ j, N (k + j) ≤ seq j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hstep : ∀ j (y : I (seq j)),
      ∃ y' : I (seq (j + 1)), (y : R) - (y' : R) ∈ maximalIdeal R ^ (k + j) := by
    intro j y
    have hsup : I (seq j) ⊔ maximalIdeal R ^ (k + j) =
        I (seq (j + 1)) ⊔ maximalIdeal R ^ (k + j) := by
      rw [hN (k + j) (seq j) (hN_le_seq j),
        hN (k + j) (seq (j + 1)) ((hN_le_seq j).trans (hseq_mono (Nat.le_succ j)))]
    have hy_sup : (y : R) ∈ I (seq (j + 1)) ⊔ maximalIdeal R ^ (k + j) := by
      rw [← hsup]
      exact Ideal.mem_sup_left y.property
    obtain ⟨y', hy', z, hz, hadd⟩ := Submodule.mem_sup.mp hy_sup
    refine ⟨⟨y', hy'⟩, ?_⟩
    have hsub : (y : R) - y' = z := by rw [← hadd, add_sub_cancel_left]
    rwa [hsub]
  choose next hnext using hstep
  obtain ⟨x₀, hx₀I, hx₀m⟩ := not_le_iff_exists_mem_notMem.mp (hnot (seq 0))
  let x : ∀ j : ℕ, I (seq j) := fun j ↦ Nat.rec (motive := fun j ↦ I (seq j)) ⟨x₀, hx₀I⟩ next j
  have hx_step : ∀ j, (x j).val - (x (j + 1)).val ∈ maximalIdeal R ^ (k + j) :=
    fun j ↦ hnext j (x j)
  have hx_cauchy : ∀ {j n}, j ≤ n → (x j).val - (x n).val ∈ maximalIdeal R ^ (k + j) := by
    intro j n hjn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : (x j).val - (x (j + (d + 1))).val =
          ((x j).val - (x (j + d)).val) + ((x (j + d)).val - (x (j + d + 1)).val) := by
        rw [← Nat.add_assoc]; ring
      rw [hsplit]
      refine Ideal.add_mem _ (ih (Nat.le_add_right j d)) ?_
      exact Ideal.pow_le_pow_right (by omega) (hx_step (j + d))
  have hcauchy : ∀ {m n}, m ≤ n →
      (x m).val ≡ (x n).val [SMOD (maximalIdeal R ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_add_left m k) (hx_cauchy hmn)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal R) (M := R) inferInstance hcauchy
  have hL_diff : ∀ j, (x j).val - L ∈ maximalIdeal R ^ (k + j) := by
    intro j
    have hsplit : (x j).val - L =
        ((x j).val - (x (k + j)).val) + ((x (k + j)).val - L) := by ring
    rw [hsplit]
    refine Ideal.add_mem _ (hx_cauchy (Nat.le_add_left j k)) ?_
    simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL (k + j)
  have hL_mem_seq : ∀ r, L ∈ I (seq r) := by
    intro r
    rw [← iInf_sup_maximalIdeal_pow_eq (I (seq r))]
    refine Ideal.mem_iInf.mpr fun s ↦ ?_
    let j := max r s
    have hxj : (x j).val ∈ I (seq r) := hanti (hseq_mono (le_max_left r s)) (x j).property
    have hdiff : L - (x j).val ∈ maximalIdeal R ^ s := by
      have hneg : -((x j).val - L) ∈ maximalIdeal R ^ (k + j) :=
        Submodule.neg_mem _ (hL_diff j)
      rw [neg_sub] at hneg
      exact Ideal.pow_le_pow_right ((le_max_right r s).trans (Nat.le_add_left j k)) hneg
    have hL_eq : L = (x j).val + (L - (x j).val) := by ring
    rw [hL_eq]
    exact Submodule.add_mem_sup hxj hdiff
  have hL_zero : L = 0 := by
    have hL_iInf : L ∈ ⨅ n, I n := Ideal.mem_iInf.mpr fun n ↦ hanti (hseq_id n) (hL_mem_seq n)
    rwa [hbot, Ideal.mem_bot] at hL_iInf
  have hx₀_in : x₀ ∈ maximalIdeal R ^ k := by
    have h0 := hL_diff 0
    simpa [x, hL_zero] using h0
  exact hx₀m hx₀_in

end Chevalley

section CompletionMap

variable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
  [Algebra R₁ R₂] [IsLocalHom (algebraMap R₁ R₂)]

/-- The canonical ring homomorphism between maximal-ideal adic completions induced by a local
algebra `R₁ → R₂`. -/
@[expose]
noncomputable def adicCompletionMap :
    AdicCompletion (maximalIdeal R₁) R₁ →+* AdicCompletion (maximalIdeal R₂) R₂ :=
  (AdicCompletion.mapₐ (Algebra.ofId R₁ R₂) (maximalIdeal_comap (algebraMap R₁ R₂)).ge).toRingHom

/-- Definitional unfolding of `IsLocalRing.adicCompletionMap`. -/
lemma adicCompletionMap_def :
    adicCompletionMap R₁ R₂ =
      (AdicCompletion.mapₐ (Algebra.ofId R₁ R₂)
        (maximalIdeal_comap (algebraMap R₁ R₂)).ge).toRingHom :=
  rfl

/-- `adicCompletionMap R₁ R₂` extends `algebraMap R₁ R₂` on canonical completion images
`AdicCompletion.of`. -/
@[simp]
lemma adicCompletionMap_of (x : R₁) :
    adicCompletionMap R₁ R₂ (AdicCompletion.of (maximalIdeal R₁) R₁ x) =
      AdicCompletion.of (maximalIdeal R₂) R₂ (algebraMap R₁ R₂ x) :=
  AdicCompletion.mapₐ_of (Algebra.ofId R₁ R₂) (maximalIdeal_comap (algebraMap R₁ R₂)).ge x

/-- `adicCompletionMap R₁ R₂` commutes with the canonical algebra maps into the adic completions. -/
@[simp]
lemma adicCompletionMap_algebraMap (x : R₁) :
    adicCompletionMap R₁ R₂ (algebraMap R₁ (AdicCompletion (maximalIdeal R₁) R₁) x) =
      algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂) (algebraMap R₁ R₂ x) :=
  adicCompletionMap_of R₁ R₂ x

/-- Commutativity of `adicCompletionMap R₁ R₂` with the canonical completion algebra maps as ring
homomorphisms. -/
lemma adicCompletionMap_comp_algebraMap :
    (adicCompletionMap R₁ R₂).comp (algebraMap R₁ (AdicCompletion (maximalIdeal R₁) R₁)) =
      (algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂)).comp (algebraMap R₁ R₂) :=
  RingHom.ext (adicCompletionMap_algebraMap R₁ R₂)

/-- Reduction of `adicCompletionMap R₁ R₂` modulo `maximalIdeal R₂ ^ n`. -/
@[simp]
lemma evalₐ_adicCompletionMap (n : ℕ) (x : AdicCompletion (maximalIdeal R₁) R₁) :
    AdicCompletion.evalₐ (maximalIdeal R₂) n (adicCompletionMap R₁ R₂ x) =
      Ideal.quotientMap (maximalIdeal R₂ ^ n) (algebraMap R₁ R₂)
        ((Ideal.pow_right_mono (maximalIdeal_comap (algebraMap R₁ R₂)).ge n).trans
          (Ideal.le_comap_pow _ n))
        (AdicCompletion.evalₐ (maximalIdeal R₁) n x) :=
  AdicCompletion.evalₐ_mapₐ (Algebra.ofId R₁ R₂) (maximalIdeal_comap (algebraMap R₁ R₂)).ge n x

/-- The identity local algebra induces the identity homomorphism on completions. -/
@[simp]
lemma adicCompletionMap_id (R : Type*) [CommRing R] [IsLocalRing R]
    [IsLocalHom (algebraMap R R)] :
    adicCompletionMap R R = RingHom.id (AdicCompletion (maximalIdeal R) R) := by
  refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [evalₐ_adicCompletionMap, ← hy, Ideal.quotientMap_mk, Algebra.algebraMap_self,
    RingHom.id_apply, RingHom.id_apply, hy]

/-- Functoriality of `adicCompletionMap` along a scalar tower of local homomorphisms. -/
lemma adicCompletionMap_comp (R₃ : Type*) [CommRing R₃] [IsLocalRing R₃]
    [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    [IsLocalHom (algebraMap R₂ R₃)] [IsLocalHom (algebraMap R₁ R₃)] :
    (adicCompletionMap R₂ R₃).comp (adicCompletionMap R₁ R₂) = adicCompletionMap R₁ R₃ := by
  refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R₁) n x)
  rw [RingHom.comp_apply, evalₐ_adicCompletionMap, evalₐ_adicCompletionMap,
    evalₐ_adicCompletionMap, ← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, IsScalarTower.algebraMap_apply R₁ R₂ R₃]

/-- For Noetherian local rings `R₁` and `R₂`, `adicCompletionMap R₁ R₂` is a local ring
homomorphism. -/
instance instIsLocalHomAdicCompletionMap [IsNoetherianRing R₁] [IsNoetherianRing R₂] :
    IsLocalHom (adicCompletionMap R₁ R₂) := by
  refine ((local_hom_tfae (adicCompletionMap R₁ R₂)).out 4 1).mp ?_
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
    adicCompletionMap_comp_algebraMap]
  have : IsLocalHom
      ((algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂)).comp (algebraMap R₁ R₂)) :=
    RingHom.isLocalHom_comp _ _
  exact (maximalIdeal_comap
    ((algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂)).comp (algebraMap R₁ R₂))).ge

end CompletionMap

section CompletionCriterionGeneral

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
  [Algebra R₁ R₂]

/-- If `R₁ → R₂` is a Krull subspace of local rings, then `adicCompletionMap R₁ R₂` is injective. -/
theorem injective_adicCompletionMap_of_isKrullSubspace [IsLocalHom (algebraMap R₁ R₂)]
    (hkrull : IsKrullSubspace R₁ R₂) :
    Function.Injective (adicCompletionMap R₁ R₂) := by
  have hcof := (isKrullSubspace_iff_dominates_and_exists_le.mp hkrull).2
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  obtain ⟨n, hn⟩ := hcof k
  let m := max k n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R₁) m x)
  have hmk_eq : AdicCompletion.evalₐ (maximalIdeal R₁) k x =
      Ideal.Quotient.mk (maximalIdeal R₁ ^ k) a := by
    rw [← AdicCompletion.factor_evalₐ (le_max_left k n) x, ← ha]
    rfl
  have hm_zero : AdicCompletion.evalₐ (maximalIdeal R₂) m (adicCompletionMap R₁ R₂ x) = 0 := by
    rw [hx, map_zero]
  rw [evalₐ_adicCompletionMap, ← ha, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
    at hm_zero
  have ha_mem : a ∈ maximalIdeal R₁ ^ k :=
    hn (Ideal.pow_le_pow_right (le_max_right k n) hm_zero)
  rw [hmk_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact ha_mem

end CompletionCriterionGeneral

section CompletionCriterionNoetherian

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
  [IsNoetherianRing R₁] [IsNoetherianRing R₂] [Algebra R₁ R₂]

private lemma comap_maximalIdeal_pow_adicCompletion (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (k : ℕ) :
    (maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ k).comap
      (algebraMap R (AdicCompletion (maximalIdeal R) R)) = maximalIdeal R ^ k := by
  ext x
  rw [Ideal.mem_comap, AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow,
    ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal R).fg_of_isNoetherianRing,
    LinearMap.mem_ker]
  change (AdicCompletion.of (maximalIdeal R) R x).val k = 0 ↔ x ∈ maximalIdeal R ^ k
  simp [AdicCompletion.of_apply, Ideal.Quotient.eq_zero_iff_mem]

/-- **Completion-injectivity criterion for Krull subspaces**: for a local algebra `R₁ → R₂` of
Noetherian local rings, if `adicCompletionMap R₁ R₂` is injective, then `IsKrullSubspace R₁ R₂`. -/
theorem isKrullSubspace_of_injective_adicCompletionMap [IsLocalHom (algebraMap R₁ R₂)]
    (hinj : Function.Injective (adicCompletionMap R₁ R₂)) :
    IsKrullSubspace R₁ R₂ := by
  have hinj₁ : Function.Injective (algebraMap R₁ (AdicCompletion (maximalIdeal R₁) R₁)) :=
    AdicCompletion.of_injective (maximalIdeal R₁) R₁
  have hinj₁₂ : Function.Injective (algebraMap R₁ R₂) := by
    have hcomp : Function.Injective
        ((algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂)).comp (algebraMap R₁ R₂)) := by
      rw [← adicCompletionMap_comp_algebraMap R₁ R₂]
      exact hinj.comp hinj₁
    exact Function.Injective.of_comp
      (f := algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂)) hcomp
  rw [isKrullSubspace_iff_dominates_and_exists_le]
  refine ⟨⟨hinj₁₂, inferInstance⟩, fun k ↦ ?_⟩
  let φ := adicCompletionMap R₁ R₂
  let I : ℕ → Ideal (AdicCompletion (maximalIdeal R₁) R₁) :=
    fun n ↦ (maximalIdeal (AdicCompletion (maximalIdeal R₂) R₂) ^ n).comap φ
  have hanti : Antitone I := fun _ _ hmn ↦ Ideal.comap_mono (Ideal.pow_le_pow_right hmn)
  have hbot : ⨅ n, I n = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hφx : φ x ∈ ⨅ n : ℕ, maximalIdeal (AdicCompletion (maximalIdeal R₂) R₂) ^ n :=
      Ideal.mem_iInf.mpr fun n ↦ Ideal.mem_iInf.mp hx n
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
      Ideal.mem_bot] at hφx
    exact Ideal.mem_bot.mpr (hinj (hφx.trans (map_zero φ).symm))
  obtain ⟨n, hn⟩ := exists_le_maximalIdeal_pow_of_iInf_eq_bot hanti hbot k
  refine ⟨n, fun x hx ↦ ?_⟩
  have hx₂ : algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂) (algebraMap R₁ R₂ x) ∈
      maximalIdeal (AdicCompletion (maximalIdeal R₂) R₂) ^ n := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  have hx₁ : algebraMap R₁ (AdicCompletion (maximalIdeal R₁) R₁) x ∈ I n := by
    simpa [I, φ] using hx₂
  have hxk : algebraMap R₁ (AdicCompletion (maximalIdeal R₁) R₁) x ∈
      maximalIdeal (AdicCompletion (maximalIdeal R₁) R₁) ^ k := hn hx₁
  rw [← comap_maximalIdeal_pow_adicCompletion R₁ k]
  exact hxk

/-- For a local algebra `R₁ → R₂` of Noetherian local rings, `R₁` is a Krull subspace of `R₂` if
and only if the induced completion map `adicCompletionMap R₁ R₂` is injective. -/
theorem isKrullSubspace_iff_injective_adicCompletionMap [IsLocalHom (algebraMap R₁ R₂)] :
    IsKrullSubspace R₁ R₂ ↔ Function.Injective (adicCompletionMap R₁ R₂) :=
  ⟨injective_adicCompletionMap_of_isKrullSubspace, isKrullSubspace_of_injective_adicCompletionMap⟩

end CompletionCriterionNoetherian

/-! ### 4. Cofinal ideal-chain submodule vanishing -/

section CofinalVanishing

variable {A M : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **Cofinal ideal-chain submodule vanishing**: if `φ : A →ₗ[A] M` maps every ideal `I k`
(`k ≥ k₀`) onto the same submodule `N : Submodule A M` and `{I k}_{k ≥ k₀}` is cofinal in the
powers of `maximalIdeal A`, then `N = ⊥`. -/
theorem eq_bot_of_map_eq_of_forall_exists_le_maximalIdeal_pow
    (φ : A →ₗ[A] M) (I : ℕ → Ideal A) (N : Submodule A M) (k₀ : ℕ)
    (hmap : ∀ k ≥ k₀, Submodule.map φ (I k) = N)
    (hcof : ∀ n : ℕ, ∃ k ≥ k₀, I k ≤ maximalIdeal A ^ n) :
    N = ⊥ := by
  rw [eq_bot_iff, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) (maximalIdeal A)
    (maximalIdeal.isMaximal A).ne_top]
  refine le_iInf fun n ↦ ?_
  obtain ⟨k, hk, hIk⟩ := hcof n
  rw [← hmap k hk]
  rintro _ ⟨a, ha, rfl⟩
  have ha_pow : a ∈ maximalIdeal A ^ n := hIk ha
  have hφa : φ a = a • φ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hφa]
  exact Submodule.smul_mem_smul ha_pow Submodule.mem_top

/-- Positive-indexed sequence corollary of cofinal ideal-chain submodule vanishing: if
`Submodule.map φ (I k)` equals `N` for all `k > 0` and `I k ≤ maximalIdeal A ^ a k` for a
divergent sequence `a : ℕ → ℕ`, then `N = ⊥`. -/
theorem eq_bot_of_forall_pos_map_eq_of_seq_le_maximalIdeal_pow
    (φ : A →ₗ[A] M) (I : ℕ → Ideal A) (N : Submodule A M) (a : ℕ → ℕ)
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hmap : ∀ k : ℕ, 0 < k → Submodule.map φ (I k) = N)
    (hle : ∀ k : ℕ, 0 < k → I k ≤ maximalIdeal A ^ a k) :
    N = ⊥ := by
  refine eq_bot_of_map_eq_of_forall_exists_le_maximalIdeal_pow φ I N 1
    (fun k hk ↦ hmap k (Nat.succ_le_iff.mp hk)) (fun n ↦ ?_)
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp ha n
  refine ⟨max K 1, le_max_right K 1, ?_⟩
  exact (hle (max K 1) (Nat.succ_le_iff.mp (le_max_right K 1))).trans
    (Ideal.pow_le_pow_right (hK (max K 1) (le_max_left K 1)))

end CofinalVanishing

/-! ### 5. Examples and counterexamples -/

section Examples

/-- `PowerSeries ℚ` is nontrivial and is a Krull subspace of itself. -/
theorem exists_nontrivial_isKrullSubspace_powerSeries_rat :
    Nontrivial (PowerSeries ℚ) ∧ IsKrullSubspace (PowerSeries ℚ) (PowerSeries ℚ) :=
  ⟨inferInstance, isKrullSubspace_refl (PowerSeries ℚ)⟩

/-- On `PowerSeries ℚ`, the quotient projection onto the residue field
`PowerSeries ℚ ⧸ maximalIdeal (PowerSeries ℚ)` is a nonzero linear map onto a nontrivial finitely
generated module carrying every positive power `maximalIdeal (PowerSeries ℚ) ^ k` onto `⊥`. -/
theorem exists_cofinal_vanishing_witness_powerSeries_rat :
    Nontrivial (PowerSeries ℚ ⧸ maximalIdeal (PowerSeries ℚ)) ∧
      Module.Finite (PowerSeries ℚ) (PowerSeries ℚ ⧸ maximalIdeal (PowerSeries ℚ)) ∧
      ∃ (φ : PowerSeries ℚ →ₗ[PowerSeries ℚ] (PowerSeries ℚ ⧸ maximalIdeal (PowerSeries ℚ)))
        (I : ℕ → Ideal (PowerSeries ℚ))
        (N : Submodule (PowerSeries ℚ) (PowerSeries ℚ ⧸ maximalIdeal (PowerSeries ℚ))),
        φ ≠ 0 ∧ (∀ k : ℕ, 0 < k → Submodule.map φ (I k) = N) ∧
          (∀ n : ℕ, ∃ k ≥ 1, I k ≤ maximalIdeal (PowerSeries ℚ) ^ n) ∧ N = ⊥ := by
  let m := maximalIdeal (PowerSeries ℚ)
  have hM_nt : Nontrivial (PowerSeries ℚ ⧸ m) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal _).ne_top
  have hM_fin : Module.Finite (PowerSeries ℚ) (PowerSeries ℚ ⧸ m) :=
    Module.Finite.of_surjective m.mkQ m.mkQ_surjective
  have hmap : ∀ k : ℕ, 0 < k → Submodule.map m.mkQ (m ^ k) = (⊥ : Submodule (PowerSeries ℚ) _) := by
    intro k hk
    rw [eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.pow_le_self (Nat.ne_of_gt hk) ha
  have hcof : ∀ n : ℕ, ∃ k ≥ 1, m ^ k ≤ m ^ n :=
    fun n ↦ ⟨max n 1, le_max_right n 1, Ideal.pow_le_pow_right (le_max_left n 1)⟩
  refine ⟨hM_nt, hM_fin, m.mkQ, fun k ↦ m ^ k, ⊥, ?_, hmap, hcof,
    eq_bot_of_map_eq_of_forall_exists_le_maximalIdeal_pow m.mkQ (fun k ↦ m ^ k) ⊥ 1
      (fun k hk ↦ hmap k (Nat.succ_le_iff.mp hk)) hcof⟩
  intro h0
  have h1 : m.mkQ (1 : PowerSeries ℚ) = 0 := by rw [h0]; rfl
  have h1_mem : (1 : PowerSeries ℚ) ∈ m := (Submodule.Quotient.mk_eq_zero m).mp h1
  exact (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem m h1_mem isUnit_one)

/-- The prime localization `ℤ_(2)` inside `ℚ` is neither dominated by `ℚ` nor a Krull subspace
of `ℚ`. -/
theorem exists_localSubring_not_dominates_and_not_isKrullSubspace_rat :
    ∃ A : LocalSubring ℚ, ¬ Dominates A.toSubring ℚ ∧ ¬ IsKrullSubspace A.toSubring ℚ := by
  let S : Subring ℚ := (Int.castRingHom ℚ).range
  let e : ℤ ≃+* S := RingEquiv.ofBijective (Int.castRingHom ℚ).rangeRestrict
    ⟨fun a b h ↦ Int.cast_injective (congrArg Subtype.val h),
     (Int.castRingHom ℚ).rangeRestrict_surjective⟩
  have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  have hprime_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr hp2
  let P : Ideal S := (Ideal.span {(2 : ℤ)}).map e.toRingHom
  have : P.IsPrime := Ideal.map_isPrime_of_equiv e
  let A : LocalSubring ℚ := LocalSubring.ofPrime S P
  have hnot_dom : ¬ Dominates A.toSubring ℚ := by
    intro hdom
    have h2_mem_P : e 2 ∈ P := Ideal.mem_map_of_mem e.toRingHom (Ideal.subset_span rfl)
    have h2_mem_c : e 2 ∈ A.center (LocalSubring.le_ofPrime S P) := by
      rwa [LocalSubring.center_ofPrime]
    have h2_mem_mA : (⟨(e 2 : ℚ), LocalSubring.le_ofPrime S P (e 2).property⟩ : A.toSubring) ∈
        maximalIdeal A.toSubring := h2_mem_c
    have h2_mem_mQ : ((e 2 : S) : ℚ) ∈ maximalIdeal ℚ := by
      have hcomap := (dominates_subring_iff A.toSubring).mp hdom
      rw [← hcomap, Ideal.mem_comap] at h2_mem_mA
      exact h2_mem_mA
    have he2 : ((e 2 : S) : ℚ) = 2 := rfl
    rw [he2, mem_maximalIdeal, mem_nonunits_iff] at h2_mem_mQ
    exact h2_mem_mQ (isUnit_iff_ne_zero.mpr (by norm_num))
  exact ⟨A, hnot_dom, fun hkrull ↦ hnot_dom hkrull.dominates⟩

/-- Sharpness of cofinal ideal-chain vanishing on `PowerSeries (PowerSeries ℚ)`: the constant
ideal chain `I k = (X)` maps identically onto the nonzero ideal `(X)` under `LinearMap.id`,
showing that the cofinality hypothesis `∀ n, ∃ k, I k ≤ 𝔪 ^ n` cannot be dropped. -/
theorem exists_non_cofinal_ideal_chain_nonzero_map_powerSeries_rat :
    ∃ (I : ℕ → Ideal (PowerSeries (PowerSeries ℚ)))
      (N : Submodule (PowerSeries (PowerSeries ℚ)) (PowerSeries (PowerSeries ℚ))),
      (∀ k : ℕ,
        Submodule.map (LinearMap.id :
          PowerSeries (PowerSeries ℚ) →ₗ[PowerSeries (PowerSeries ℚ)]
            PowerSeries (PowerSeries ℚ)) (I k) = N) ∧
        ¬ (∀ n : ℕ, ∃ k : ℕ, I k ≤ maximalIdeal (PowerSeries (PowerSeries ℚ)) ^ n) ∧
        N ≠ ⊥ := by
  let A := PowerSeries (PowerSeries ℚ)
  let N : Ideal A := Ideal.span {(PowerSeries.X : A)}
  refine ⟨fun _ ↦ N, N, fun _ ↦ Submodule.map_id N, ?_, ?_⟩
  · intro hcof
    obtain ⟨_, hle⟩ := hcof 2
    have hX_mem : (PowerSeries.X : A) ∈ maximalIdeal A ^ 2 :=
      hle (Ideal.subset_span rfl)
    let ev : A →+* PowerSeries ℚ := PowerSeries.map PowerSeries.constantCoeff
    have hev_surj : Function.Surjective ev :=
      PowerSeries.map_surjective _ fun q ↦ ⟨PowerSeries.C q, PowerSeries.constantCoeff_C q⟩
    have : IsLocalHom ev := IsLocalHom.of_surjective ev hev_surj
    have hX_pow : (PowerSeries.X : PowerSeries ℚ) ∈ maximalIdeal (PowerSeries ℚ) ^ 2 := by
      have hmap : ev (PowerSeries.X : A) ∈ (maximalIdeal A ^ 2).map ev :=
        Ideal.mem_map_of_mem ev hX_mem
      rw [PowerSeries.map_X, Ideal.map_pow] at hmap
      exact Ideal.pow_right_mono (map_maximalIdeal_le ev) 2 hmap
    have hcoeff1_zero : ∀ f ∈ maximalIdeal (PowerSeries ℚ) ^ 2, PowerSeries.coeff 1 f = 0 := by
      intro f hf
      rw [pow_two] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
      · have ha0 : PowerSeries.coeff 0 a = 0 := by
          rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
            isUnit_iff_ne_zero, not_not] at ha
          simpa using ha
        have hb0 : PowerSeries.coeff 0 b = 0 := by
          rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
            isUnit_iff_ne_zero, not_not] at hb
          simpa using hb
        simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, ha0, hb0]
      · rw [map_add, hu, hv, add_zero]
    have h10 : (1 : ℚ) = 0 := by
      simpa using hcoeff1_zero (PowerSeries.X : PowerSeries ℚ) hX_pow
    exact one_ne_zero h10
  · intro hbot
    have hX : (PowerSeries.X : A) = 0 := by
      have : (PowerSeries.X : A) ∈ N := Ideal.subset_span rfl
      rwa [hbot, Submodule.mem_bot] at this
    have hcoeff : PowerSeries.coeff 1 (PowerSeries.X : A) = 0 := by rw [hX, map_zero]
    simp at hcoeff

end Examples

end IsLocalRing
