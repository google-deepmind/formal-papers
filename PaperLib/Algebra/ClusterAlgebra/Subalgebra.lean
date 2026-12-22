module

public import PaperLib.Algebra.ClusterAlgebra.Seed
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Cluster Subalgebras, Laurent Rings, and Upper Cluster Algebras

Formalizes polynomial and Laurent seed subalgebras, cluster variables, cluster algebras, one-step
adjacent upper bounds, upper cluster algebras, and Laurent phenomenon criteria on
`TauCeti.ClusterSeed`.

## Main declarations

- `TauCeti.seedPolySubalgebra`, `TauCeti.seedLaurentSubalgebra`,
  `TauCeti.mem_seedPolySubalgebra_self`, `TauCeti.pow_mem_seedPolySubalgebra`,
  `TauCeti.mem_seedLaurentSubalgebra_self`, `TauCeti.inv_mem_seedLaurentSubalgebra`,
  `TauCeti.seedPolySubalgebra_le_seedLaurentSubalgebra`,
  `TauCeti.clusterPosMonomial_mem_seedPolySubalgebra`,
  `TauCeti.clusterNegMonomial_mem_seedPolySubalgebra`,
  `TauCeti.clusterExchangeBinomial_mem_seedPolySubalgebra`
- `TauCeti.ClusterSeed.clusterVariables`, `TauCeti.ClusterSeed.clusterAlgebra`,
  `TauCeti.ClusterSeed.oneStepUpperBound`, `TauCeti.ClusterSeed.upperClusterAlgebra`,
  `TauCeti.ClusterSeed.SatisfiesLaurentPhenomenon`,
  `TauCeti.ClusterSeed.SatisfiesStrongLaurentPhenomenon`
- `TauCeti.ClusterSeed.mutate_vars_mem_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.seedPolySubalgebra_mutate_le_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.vars_mem_seedLaurentSubalgebra_initial`,
  `TauCeti.ClusterSeed.vars_mem_inf_mutate_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.mutate_vars_mem_inf_mutate_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.vars_mem_oneStepUpperBound`,
  `TauCeti.ClusterSeed.upperClusterAlgebra_le_oneStepUpperBound`,
  `TauCeti.ClusterSeed.oneStepUpperBound_le_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.seedPolySubalgebra_le_clusterAlgebra`,
  `TauCeti.ClusterSeed.satisfiesLaurentPhenomenon_iff_clusterAlgebra_le`,
  `TauCeti.ClusterSeed.satisfiesStrongLaurentPhenomenon_iff_clusterAlgebra_le`,
  `TauCeti.ClusterSeed.satisfiesStrongLaurentPhenomenon_iff_forall_word`
- `TauCeti.inv_two_mem_seedLaurentSubalgebra_finTwoPositiveRatSeed`,
  `TauCeti.inv_two_not_mem_seedPolySubalgebra_finTwoPositiveRatSeed`,
  `TauCeti.finTwoPositiveRatSeed_vars_mem_oneStepUpperBound`,
  `TauCeti.finTwoPositiveRatSeed_satisfiesStrongLaurentPhenomenon`,
  `TauCeti.not_satisfiesLaurentPhenomenon_finTwoDiagOneRatSeed`

## Source correspondence

- `subsec:ca-subalgebra-upper`, `def:ca-cluster-and-upper-algebra`: `TauCeti.seedPolySubalgebra`,
  `TauCeti.seedLaurentSubalgebra`, `TauCeti.ClusterSeed.clusterVariables`,
  `TauCeti.ClusterSeed.clusterAlgebra`, `TauCeti.ClusterSeed.oneStepUpperBound`,
  `TauCeti.ClusterSeed.upperClusterAlgebra`, `TauCeti.ClusterSeed.SatisfiesLaurentPhenomenon`,
  `TauCeti.ClusterSeed.SatisfiesStrongLaurentPhenomenon`.
- `thm:ca-adjacent-laurent-and-upper-bound`: `TauCeti.mem_seedLaurentSubalgebra_self`,
  `TauCeti.inv_mem_seedLaurentSubalgebra`, `TauCeti.pow_mem_seedPolySubalgebra`,
  `TauCeti.seedPolySubalgebra_le_seedLaurentSubalgebra`,
  `TauCeti.clusterPosMonomial_mem_seedPolySubalgebra`,
  `TauCeti.clusterNegMonomial_mem_seedPolySubalgebra`,
  `TauCeti.clusterExchangeBinomial_mem_seedPolySubalgebra`,
  `TauCeti.ClusterSeed.mutate_vars_mem_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.seedPolySubalgebra_mutate_le_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.vars_mem_seedLaurentSubalgebra_initial`,
  `TauCeti.ClusterSeed.vars_mem_inf_mutate_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.mutate_vars_mem_inf_mutate_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.vars_mem_oneStepUpperBound`,
  `TauCeti.ClusterSeed.upperClusterAlgebra_le_oneStepUpperBound`,
  `TauCeti.ClusterSeed.oneStepUpperBound_le_seedLaurentSubalgebra`,
  `TauCeti.ClusterSeed.seedPolySubalgebra_le_clusterAlgebra`,
  `TauCeti.ClusterSeed.satisfiesLaurentPhenomenon_iff_clusterAlgebra_le`,
  `TauCeti.ClusterSeed.satisfiesStrongLaurentPhenomenon_iff_clusterAlgebra_le`,
  `TauCeti.ClusterSeed.satisfiesStrongLaurentPhenomenon_iff_forall_word`.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Polynomial and Laurent Seed Subalgebras -/

section SeedSubalgebras

/-- Polynomial $R$-subalgebra $R[x] = \mathrm{Alg.adjoin}_R(\{x_i \mid i \in K\})$ in `F`. -/
def seedPolySubalgebra (R : Type*) [CommSemiring R] {K F : Type*} [Semiring F] [Algebra R F]
    (x : K → F) : Subalgebra R F := Algebra.adjoin R (Set.range x)

/-- Definitional unfolding of `seedPolySubalgebra`. -/
theorem seedPolySubalgebra_def (R : Type*) [CommSemiring R] {K F : Type*} [Semiring F]
    [Algebra R F] (x : K → F) : seedPolySubalgebra R x = Algebra.adjoin R (Set.range x) := rfl

/-- Seed Laurent $R$-subalgebra generated in `F` by `x : K → F` and `(x i)⁻¹`. -/
def seedLaurentSubalgebra (R : Type*) [CommSemiring R] {K F : Type*} [DivisionSemiring F]
    [Algebra R F] (x : K → F) : Subalgebra R F :=
  Algebra.adjoin R (Set.range x ∪ Set.range fun i ↦ (x i)⁻¹)

/-- Definitional unfolding of `seedLaurentSubalgebra`. -/
theorem seedLaurentSubalgebra_def (R : Type*) [CommSemiring R] {K F : Type*} [DivisionSemiring F]
    [Algebra R F] (x : K → F) :
    seedLaurentSubalgebra R x =
      Algebra.adjoin R (Set.range x ∪ Set.range fun i ↦ (x i)⁻¹) := rfl

variable {R K F : Type*} [CommSemiring R]

/-- Each coordinate `x k` belongs to `seedPolySubalgebra R x`. -/
@[simp] theorem mem_seedPolySubalgebra_self [Semiring F] [Algebra R F] (x : K → F) (k : K) :
    x k ∈ seedPolySubalgebra R x := Algebra.subset_adjoin ⟨k, rfl⟩

/-- Every natural power `(x k) ^ n` belongs to `seedPolySubalgebra R x`. -/
theorem pow_mem_seedPolySubalgebra [Semiring F] [Algebra R F] (x : K → F) (k : K) (n : ℕ) :
    x k ^ n ∈ seedPolySubalgebra R x := Subalgebra.pow_mem _ (mem_seedPolySubalgebra_self x k) n

/-- A subalgebra `S` contains `seedPolySubalgebra R x` iff it contains every `x i`. -/
theorem seedPolySubalgebra_le_iff [Semiring F] [Algebra R F] {x : K → F} {S : Subalgebra R F} :
    seedPolySubalgebra R x ≤ S ↔ ∀ i : K, x i ∈ S := by
  rw [seedPolySubalgebra_def, Algebra.adjoin_le_iff, Set.range_subset_iff]; rfl

/-- Each coordinate `x k` belongs to `seedLaurentSubalgebra R x`. -/
@[simp] theorem mem_seedLaurentSubalgebra_self [DivisionSemiring F] [Algebra R F]
    (x : K → F) (k : K) :
    x k ∈ seedLaurentSubalgebra R x := Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)

/-- Each inverse coordinate `(x k)⁻¹` belongs to `seedLaurentSubalgebra R x`. -/
@[simp] theorem inv_mem_seedLaurentSubalgebra [DivisionSemiring F] [Algebra R F]
    (x : K → F) (k : K) : (x k)⁻¹ ∈ seedLaurentSubalgebra R x :=
  Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)

/-- A subalgebra `S` contains `seedLaurentSubalgebra R x` iff it contains all `x i`,
`(x i)⁻¹`. -/
theorem seedLaurentSubalgebra_le_iff [DivisionSemiring F] [Algebra R F] {x : K → F}
    {S : Subalgebra R F} :
    seedLaurentSubalgebra R x ≤ S ↔ (∀ i : K, x i ∈ S) ∧ ∀ i : K, (x i)⁻¹ ∈ S := by
  rw [seedLaurentSubalgebra_def, Algebra.adjoin_le_iff, Set.union_subset_iff,
    Set.range_subset_iff, Set.range_subset_iff]; rfl

/-- `seedPolySubalgebra R x` is contained in `seedLaurentSubalgebra R x`. -/
theorem seedPolySubalgebra_le_seedLaurentSubalgebra [DivisionSemiring F] [Algebra R F]
    (x : K → F) : seedPolySubalgebra R x ≤ seedLaurentSubalgebra R x :=
  Algebra.adjoin_mono Set.subset_union_left

/-- `clusterPosMonomial x B k` belongs to `seedPolySubalgebra R x`. -/
theorem clusterPosMonomial_mem_seedPolySubalgebra [Fintype K] [CommSemiring F] [Algebra R F]
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterPosMonomial x B k ∈ seedPolySubalgebra R x := by
  rw [clusterPosMonomial_def]; exact prod_mem fun i _ ↦ pow_mem_seedPolySubalgebra x i _

/-- `clusterNegMonomial x B k` belongs to `seedPolySubalgebra R x`. -/
theorem clusterNegMonomial_mem_seedPolySubalgebra [Fintype K] [CommSemiring F] [Algebra R F]
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterNegMonomial x B k ∈ seedPolySubalgebra R x := by
  rw [clusterNegMonomial_def]; exact prod_mem fun i _ ↦ pow_mem_seedPolySubalgebra x i _

/-- `clusterExchangeBinomial x B k` belongs to `seedPolySubalgebra R x`. -/
theorem clusterExchangeBinomial_mem_seedPolySubalgebra [Fintype K] [CommSemiring F] [Algebra R F]
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterExchangeBinomial x B k ∈ seedPolySubalgebra R x :=
  add_mem (clusterPosMonomial_mem_seedPolySubalgebra x B k)
    (clusterNegMonomial_mem_seedPolySubalgebra x B k)

/-- `clusterPosMonomial x B k` belongs to `seedLaurentSubalgebra R x`. -/
theorem clusterPosMonomial_mem_seedLaurentSubalgebra [Fintype K] [Semifield F] [Algebra R F]
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterPosMonomial x B k ∈ seedLaurentSubalgebra R x :=
  seedPolySubalgebra_le_seedLaurentSubalgebra x (clusterPosMonomial_mem_seedPolySubalgebra x B k)

/-- `clusterNegMonomial x B k` belongs to `seedLaurentSubalgebra R x`. -/
theorem clusterNegMonomial_mem_seedLaurentSubalgebra [Fintype K] [Semifield F] [Algebra R F]
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterNegMonomial x B k ∈ seedLaurentSubalgebra R x :=
  seedPolySubalgebra_le_seedLaurentSubalgebra x (clusterNegMonomial_mem_seedPolySubalgebra x B k)

/-- `clusterExchangeBinomial x B k` belongs to `seedLaurentSubalgebra R x`. -/
theorem clusterExchangeBinomial_mem_seedLaurentSubalgebra [Fintype K] [Semifield F] [Algebra R F]
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterExchangeBinomial x B k ∈ seedLaurentSubalgebra R x :=
  seedPolySubalgebra_le_seedLaurentSubalgebra x
    (clusterExchangeBinomial_mem_seedPolySubalgebra x B k)

end SeedSubalgebras

/-! ### 2. Cluster Variables, Cluster Algebras, and Upper Cluster Algebras -/

namespace ClusterSeed

/-- Every initial cluster variable `s₀.x i` belongs to `seedLaurentSubalgebra R s₀.x`. -/
theorem vars_mem_seedLaurentSubalgebra_initial {R K F : Type*} [CommSemiring R] [DivisionSemiring F]
    [Algebra R F] (s₀ : ClusterSeed K F) (i : K) : s₀.x i ∈ seedLaurentSubalgebra R s₀.x :=
  mem_seedLaurentSubalgebra_self s₀.x i

section ClusterDefs

variable {K F : Type*} [Fintype K] [DecidableEq K] [Field F]

/-- All cluster variables `(s₀.mutateWord w).x i` reachable from `s₀`. -/
def clusterVariables (s₀ : ClusterSeed K F) : Set F :=
  { z | ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = z }

/-- Definitional unfolding of `ClusterSeed.clusterVariables`. -/
theorem clusterVariables_def (s₀ : ClusterSeed K F) :
    s₀.clusterVariables = { z | ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = z } := rfl

/-- Membership characterization for `ClusterSeed.clusterVariables`. -/
@[simp, grind =] theorem mem_clusterVariables {s₀ : ClusterSeed K F} {z : F} :
    z ∈ s₀.clusterVariables ↔ ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = z := Iff.rfl

variable (R : Type*) [CommSemiring R] [Algebra R F]

/-- Cluster $R$-algebra generated in `F` by `s₀.clusterVariables`. -/
def clusterAlgebra (s₀ : ClusterSeed K F) : Subalgebra R F :=
  Algebra.adjoin R s₀.clusterVariables

/-- Definitional unfolding of `ClusterSeed.clusterAlgebra`. -/
theorem clusterAlgebra_def (s₀ : ClusterSeed K F) :
    s₀.clusterAlgebra R = Algebra.adjoin R s₀.clusterVariables := rfl

/-- One-step adjacent upper bound $\mathcal{U}^{(1)}_R(s_0)$ of `s₀`. -/
def oneStepUpperBound (s₀ : ClusterSeed K F) : Subalgebra R F :=
  seedLaurentSubalgebra R s₀.x ⊓ ⨅ k : K, seedLaurentSubalgebra R (s₀.mutate k).x

/-- Definitional unfolding of `ClusterSeed.oneStepUpperBound`. -/
theorem oneStepUpperBound_def (s₀ : ClusterSeed K F) :
    s₀.oneStepUpperBound R =
      seedLaurentSubalgebra R s₀.x ⊓ ⨅ k : K, seedLaurentSubalgebra R (s₀.mutate k).x := rfl

/-- Upper cluster algebra $\mathcal{U}_R(s_0) = \bigcap_w \mathcal{L}_R(\mu_w(s_0)_x)$. -/
def upperClusterAlgebra (s₀ : ClusterSeed K F) : Subalgebra R F :=
  ⨅ w : List K, seedLaurentSubalgebra R (s₀.mutateWord w).x

/-- Definitional unfolding of `ClusterSeed.upperClusterAlgebra`. -/
theorem upperClusterAlgebra_def (s₀ : ClusterSeed K F) :
    s₀.upperClusterAlgebra R =
      ⨅ w : List K, seedLaurentSubalgebra R (s₀.mutateWord w).x := rfl

/-- `s₀` satisfies the Laurent phenomenon over `R` if
`s₀.clusterVariables ⊆ seedLaurentSubalgebra R s₀.x`. -/
def SatisfiesLaurentPhenomenon (s₀ : ClusterSeed K F) : Prop :=
  s₀.clusterVariables ⊆ seedLaurentSubalgebra R s₀.x

/-- `s₀` satisfies the strong Laurent phenomenon over `R` if
`s₀.clusterVariables ⊆ s₀.upperClusterAlgebra R`. -/
def SatisfiesStrongLaurentPhenomenon (s₀ : ClusterSeed K F) : Prop :=
  s₀.clusterVariables ⊆ s₀.upperClusterAlgebra R

end ClusterDefs

/-! ### 3. Adjacent Laurent Containment and Upper Bound Inclusions -/

section Containment

variable {R K F : Type*} [CommSemiring R] [Fintype K] [DecidableEq K] [Field F] [Algebra R F]

/-- A subalgebra `S` contains `s₀.clusterAlgebra R` iff it contains every cluster variable. -/
theorem clusterAlgebra_le_iff {s₀ : ClusterSeed K F} {S : Subalgebra R F} :
    s₀.clusterAlgebra R ≤ S ↔ s₀.clusterVariables ⊆ S := Algebra.adjoin_le_iff

/-- Membership characterization for `ClusterSeed.oneStepUpperBound`. -/
@[simp, grind =] theorem mem_oneStepUpperBound {s₀ : ClusterSeed K F} {z : F} :
    z ∈ s₀.oneStepUpperBound R ↔
      z ∈ seedLaurentSubalgebra R s₀.x ∧
        ∀ k : K, z ∈ seedLaurentSubalgebra R (s₀.mutate k).x := by
  simp [oneStepUpperBound_def]

/-- Membership characterization for `ClusterSeed.upperClusterAlgebra`. -/
@[simp, grind =] theorem mem_upperClusterAlgebra {s₀ : ClusterSeed K F} {z : F} :
    z ∈ s₀.upperClusterAlgebra R ↔
      ∀ w : List K, z ∈ seedLaurentSubalgebra R (s₀.mutateWord w).x := by
  simp [upperClusterAlgebra_def]

/-- Definitional unfolding of `ClusterSeed.SatisfiesLaurentPhenomenon`. -/
theorem satisfiesLaurentPhenomenon_def (s₀ : ClusterSeed K F) :
    s₀.SatisfiesLaurentPhenomenon R ↔ s₀.clusterVariables ⊆ seedLaurentSubalgebra R s₀.x :=
  Iff.rfl

/-- Word-level characterization of `ClusterSeed.SatisfiesLaurentPhenomenon`. -/
@[simp, grind =] theorem satisfiesLaurentPhenomenon_iff {s₀ : ClusterSeed K F} :
    s₀.SatisfiesLaurentPhenomenon R ↔
      ∀ (w : List K) (i : K), (s₀.mutateWord w).x i ∈ seedLaurentSubalgebra R s₀.x :=
  ⟨fun h w i ↦ h ⟨w, i, rfl⟩, fun h _ ⟨w, i, hz⟩ ↦ hz ▸ h w i⟩

/-- Definitional unfolding of `ClusterSeed.SatisfiesStrongLaurentPhenomenon`. -/
theorem satisfiesStrongLaurentPhenomenon_def (s₀ : ClusterSeed K F) :
    s₀.SatisfiesStrongLaurentPhenomenon R ↔
      s₀.clusterVariables ⊆ s₀.upperClusterAlgebra R := Iff.rfl

/-- Word-level characterization of `ClusterSeed.SatisfiesStrongLaurentPhenomenon`. -/
@[simp, grind =] theorem satisfiesStrongLaurentPhenomenon_iff {s₀ : ClusterSeed K F} :
    s₀.SatisfiesStrongLaurentPhenomenon R ↔
      ∀ (w u : List K) (i : K),
        (s₀.mutateWord w).x i ∈ seedLaurentSubalgebra R (s₀.mutateWord u).x :=
  ⟨fun h w u i ↦ mem_upperClusterAlgebra.mp (h ⟨w, i, rfl⟩) u,
    fun h _ ⟨w, i, hz⟩ ↦ hz ▸ mem_upperClusterAlgebra.mpr fun u ↦ h w u i⟩

/-- One-step Laurent containment: `(s.mutate k).x i ∈ seedLaurentSubalgebra R s.x`. -/
theorem mutate_vars_mem_seedLaurentSubalgebra (s : ClusterSeed K F) (k i : K) :
    (s.mutate k).x i ∈ seedLaurentSubalgebra R s.x := by
  by_cases hik : i = k
  · subst hik; rw [mutate_x_same]
    exact mul_mem (inv_mem_seedLaurentSubalgebra s.x i)
      (clusterExchangeBinomial_mem_seedLaurentSubalgebra s.x s.B i)
  · rw [mutate_x_of_ne s hik]; exact mem_seedLaurentSubalgebra_self s.x i

/-- `seedPolySubalgebra R (s.mutate k).x ≤ seedLaurentSubalgebra R s.x`. -/
theorem seedPolySubalgebra_mutate_le_seedLaurentSubalgebra (s : ClusterSeed K F) (k : K) :
    seedPolySubalgebra R (s.mutate k).x ≤ seedLaurentSubalgebra R s.x :=
  seedPolySubalgebra_le_iff.mpr fun i ↦ s.mutate_vars_mem_seedLaurentSubalgebra k i

/-- Mutual initial-adjacent Laurent membership for `s.x` under `s.B k k = 0`, `s.x k ≠ 0`, and
`clusterExchangeBinomial s.x s.B k ≠ 0`. -/
theorem vars_mem_inf_mutate_seedLaurentSubalgebra (s : ClusterSeed K F) {k : K}
    (hB : s.B k k = 0) (hx : s.x k ≠ 0) (hE : clusterExchangeBinomial s.x s.B k ≠ 0) (i : K) :
    s.x i ∈ seedLaurentSubalgebra R s.x ⊓ seedLaurentSubalgebra R (s.mutate k).x := by
  refine ⟨mem_seedLaurentSubalgebra_self s.x i, ?_⟩
  have hinv : ((s.mutate k).mutate k).x i = s.x i := by rw [s.mutate_mutate hB hx hE]
  rw [← hinv]; exact (s.mutate k).mutate_vars_mem_seedLaurentSubalgebra k i

/-- Mutual initial-adjacent Laurent membership for `(s.mutate k).x`. -/
theorem mutate_vars_mem_inf_mutate_seedLaurentSubalgebra (s : ClusterSeed K F) (k i : K) :
    (s.mutate k).x i ∈ seedLaurentSubalgebra R s.x ⊓ seedLaurentSubalgebra R (s.mutate k).x :=
  ⟨s.mutate_vars_mem_seedLaurentSubalgebra k i, mem_seedLaurentSubalgebra_self (s.mutate k).x i⟩

/-- If `s₀.B k k = 0`, `s₀.x k ≠ 0`, and `clusterExchangeBinomial s₀.x s₀.B k ≠ 0` for all
`k`, then every `s₀.x i` belongs to `s₀.oneStepUpperBound R`. -/
theorem vars_mem_oneStepUpperBound (s₀ : ClusterSeed K F) (hB : ∀ k, s₀.B k k = 0)
    (hx : ∀ k, s₀.x k ≠ 0) (hE : ∀ k, clusterExchangeBinomial s₀.x s₀.B k ≠ 0) (i : K) :
    s₀.x i ∈ s₀.oneStepUpperBound R :=
  mem_oneStepUpperBound.mpr ⟨mem_seedLaurentSubalgebra_self s₀.x i,
    fun k ↦ (s₀.vars_mem_inf_mutate_seedLaurentSubalgebra (hB k) (hx k) (hE k) i).2⟩

/-- The upper cluster algebra is contained in the one-step adjacent upper bound. -/
theorem upperClusterAlgebra_le_oneStepUpperBound (s₀ : ClusterSeed K F) :
    s₀.upperClusterAlgebra R ≤ s₀.oneStepUpperBound R :=
  le_inf (iInf_le_of_le [] (by rw [mutateWord_nil]))
    (le_iInf fun k ↦ iInf_le_of_le [k] (by rw [mutateWord_singleton]))

/-- The one-step adjacent upper bound is contained in `seedLaurentSubalgebra R s₀.x`. -/
theorem oneStepUpperBound_le_seedLaurentSubalgebra (s₀ : ClusterSeed K F) :
    s₀.oneStepUpperBound R ≤ seedLaurentSubalgebra R s₀.x := inf_le_left

/-- `seedPolySubalgebra R s₀.x` is contained in `s₀.clusterAlgebra R`. -/
theorem seedPolySubalgebra_le_clusterAlgebra (s₀ : ClusterSeed K F) :
    seedPolySubalgebra R s₀.x ≤ s₀.clusterAlgebra R :=
  seedPolySubalgebra_le_iff.mpr fun i ↦ Algebra.subset_adjoin ⟨[], i, rfl⟩

/-- `s₀.SatisfiesLaurentPhenomenon R` holds iff
`s₀.clusterAlgebra R ≤ seedLaurentSubalgebra R s₀.x`. -/
theorem satisfiesLaurentPhenomenon_iff_clusterAlgebra_le (s₀ : ClusterSeed K F) :
    s₀.SatisfiesLaurentPhenomenon R ↔ s₀.clusterAlgebra R ≤ seedLaurentSubalgebra R s₀.x :=
  clusterAlgebra_le_iff.symm

/-- `s₀.SatisfiesStrongLaurentPhenomenon R` holds iff
`s₀.clusterAlgebra R ≤ s₀.upperClusterAlgebra R`. -/
theorem satisfiesStrongLaurentPhenomenon_iff_clusterAlgebra_le (s₀ : ClusterSeed K F) :
    s₀.SatisfiesStrongLaurentPhenomenon R ↔ s₀.clusterAlgebra R ≤ s₀.upperClusterAlgebra R :=
  clusterAlgebra_le_iff.symm

/-- `s₀.SatisfiesStrongLaurentPhenomenon R` holds iff `s₀.clusterVariables` is contained in
`seedLaurentSubalgebra R (s₀.mutateWord w).x` for every `w : List K`. -/
theorem satisfiesStrongLaurentPhenomenon_iff_forall_word (s₀ : ClusterSeed K F) :
    s₀.SatisfiesStrongLaurentPhenomenon R ↔
      ∀ w : List K, s₀.clusterVariables ⊆ seedLaurentSubalgebra R (s₀.mutateWord w).x :=
  ⟨fun h w _ hz ↦ mem_upperClusterAlgebra.mp (h hz) w,
    fun h _ hz ↦ mem_upperClusterAlgebra.mpr fun w ↦ h w hz⟩

end Containment

end ClusterSeed

/-! ### 4. Rank-Two Witnesses over `ℚ` -/

section Witnesses

/-- Positive separation witness:
`(1 / 2 : ℚ) ∈ seedLaurentSubalgebra ℤ finTwoPositiveRatSeed.x`. -/
theorem inv_two_mem_seedLaurentSubalgebra_finTwoPositiveRatSeed :
    (1 / 2 : ℚ) ∈ seedLaurentSubalgebra ℤ finTwoPositiveRatSeed.x := by
  have hx0 : (finTwoPositiveRatSeed.x 0)⁻¹ = (1 / 2 : ℚ) := by
    rw [finTwoPositiveRatSeed_def]; norm_num
  rw [← hx0]; exact inv_mem_seedLaurentSubalgebra finTwoPositiveRatSeed.x 0

/-- Negative separation witness:
`(1 / 2 : ℚ) ∉ seedPolySubalgebra ℤ finTwoPositiveRatSeed.x`. -/
theorem inv_two_not_mem_seedPolySubalgebra_finTwoPositiveRatSeed :
    (1 / 2 : ℚ) ∉ seedPolySubalgebra ℤ finTwoPositiveRatSeed.x := by
  have hle : seedPolySubalgebra ℤ finTwoPositiveRatSeed.x ≤ (⊥ : Subalgebra ℤ ℚ) := by
    refine seedPolySubalgebra_le_iff.mpr fun i ↦ Algebra.mem_bot.mpr ?_
    fin_cases i <;> [exact ⟨2, by rw [finTwoPositiveRatSeed_def]; norm_num⟩;
      exact ⟨3, by rw [finTwoPositiveRatSeed_def]; norm_num⟩]
  intro hmem; obtain ⟨n, hn⟩ := Algebra.mem_bot.mp (hle hmem)
  have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast; rw [← eq_intCast (algebraMap ℤ ℚ) n, hn]; norm_num
  have hmul : 2 * n = 1 := Int.cast_injective h2
  omega

/-- Active positive witness for `ClusterSeed.vars_mem_oneStepUpperBound`. -/
theorem finTwoPositiveRatSeed_vars_mem_oneStepUpperBound {R : Type*} [CommSemiring R]
    [Algebra R ℚ] (i : Fin 2) :
    finTwoPositiveRatSeed.x i ∈ finTwoPositiveRatSeed.oneStepUpperBound R :=
  finTwoPositiveRatSeed.vars_mem_oneStepUpperBound isSkewSymmetrizer_a2ExchangeMatrix.apply_self
    (fun k ↦ (finTwoPositiveRatSeed_x_pos k).ne')
    (fun k ↦ clusterExchangeBinomial_ne_zero_of_pos _ k finTwoPositiveRatSeed_x_pos) i

private def IsA2Small (s : ClusterSeed (Fin 2) ℚ) : Prop :=
  (s.B = a2ExchangeMatrix ∨ s.B = -a2ExchangeMatrix) ∧
  ((s.x 0, s.x 1) = (2, 3) ∨ (s.x 0, s.x 1) = (2, 1) ∨ (s.x 0, s.x 1) = (1, 1) ∨
    (s.x 0, s.x 1) = (1, 2) ∨ (s.x 0, s.x 1) = (3, 2))

private lemma isA2Small_mutateWord (w : List (Fin 2)) :
    IsA2Small (finTwoPositiveRatSeed.mutateWord w) := by
  have hmut : ∀ k : Fin 2, matrixMutation (Function.Embedding.refl (Fin 2)) a2ExchangeMatrix k =
      -a2ExchangeMatrix := fun k ↦ by
    ext i j; rw [matrixMutation_apply]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [a2ExchangeMatrix_apply]
  induction w using List.reverseRecOn with
  | nil => refine ⟨Or.inl rfl, Or.inl ?_⟩; ext <;> simp [finTwoPositiveRatSeed_def]
  | append_singleton u k ih =>
    rw [ClusterSeed.mutateWord_concat]; rcases ih with ⟨hB, hx⟩; refine ⟨?_, ?_⟩
    · rw [ClusterSeed.mutate_B]; rcases hB with hB | hB
      · rw [hB]; exact Or.inr (hmut k)
      · rw [hB, matrixMutation_neg, hmut, neg_neg]; exact Or.inl rfl
    · rcases hB with hB | hB <;> fin_cases k <;>
        rcases hx with h | h | h | h | h <;> obtain ⟨h0, h1⟩ := Prod.mk.inj h <;>
        simp [ClusterSeed.mutate_x, clusterTupleMutation_apply, clusterExchangeBinomial_def,
          clusterPosMonomial_def, clusterNegMonomial_def, Fin.prod_univ_two, hB,
          a2ExchangeMatrix_apply, h0, h1] <;> norm_num

/-- Positive witness: `finTwoPositiveRatSeed` satisfies `SatisfiesStrongLaurentPhenomenon R`. -/
theorem finTwoPositiveRatSeed_satisfiesStrongLaurentPhenomenon {R : Type*} [CommSemiring R]
    [Algebra R ℚ] : finTwoPositiveRatSeed.SatisfiesStrongLaurentPhenomenon R := by
  rw [ClusterSeed.satisfiesStrongLaurentPhenomenon_iff]
  intro w u i; have hx := (isA2Small_mutateWord w).2
  fin_cases i <;> rcases hx with h | h | h | h | h <;> obtain ⟨h0, h1⟩ := Prod.mk.inj h <;>
    simp [h0, h1, ofNat_mem, one_mem]

private def threeCoprimeRatSubalgebra : Subalgebra ℤ ℚ where
  carrier := { q : ℚ | q.den.Coprime 3 }
  zero_mem' := Nat.coprime_one_left 3
  one_mem' := Nat.coprime_one_left 3
  add_mem' {a b} ha hb := (ha.mul_left hb).coprime_dvd_left (Rat.add_den_dvd a b)
  mul_mem' {a b} ha hb := (ha.mul_left hb).coprime_dvd_left (Rat.mul_den_dvd a b)
  algebraMap_mem' n := by simp

/-- Negative witness: `finTwoDiagOneRatSeed` does not satisfy `SatisfiesLaurentPhenomenon ℤ`. -/
theorem not_satisfiesLaurentPhenomenon_finTwoDiagOneRatSeed :
    ¬ finTwoDiagOneRatSeed.SatisfiesLaurentPhenomenon ℤ := by
  have hle : seedLaurentSubalgebra ℤ finTwoDiagOneRatSeed.x ≤ threeCoprimeRatSubalgebra := by
    refine seedLaurentSubalgebra_le_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · change (finTwoDiagOneRatSeed.x i).den.Coprime 3; rw [finTwoDiagOneRatSeed_def]; dsimp; decide
    · change (finTwoDiagOneRatSeed.x i)⁻¹.den.Coprime 3; rw [finTwoDiagOneRatSeed_def]; dsimp
      rw [show (2 : ℚ)⁻¹ = Rat.divInt 1 2 by rw [Rat.divInt_eq_div]; norm_num]
      exact (by decide : Nat.Coprime 2 3).coprime_dvd_left (Int.ofNat_dvd.mp (Rat.den_dvd 1 2))
  intro hsat
  have hmem : (finTwoDiagOneRatSeed.mutateWord [0, 0]).x 0 ∈ threeCoprimeRatSubalgebra :=
    hle (ClusterSeed.satisfiesLaurentPhenomenon_iff.mp hsat [0, 0] 0)
  have hval : (finTwoDiagOneRatSeed.mutateWord [0, 0]).x 0 = 5 / 3 := by
    simpa [ClusterSeed.mutateWord_cons, ClusterSeed.mutateWord_nil] using
      mutate_mutate_finTwoDiagOneRatSeed_x_zero
  rw [hval] at hmem; change (5 / 3 : ℚ).den.Coprime 3 at hmem
  obtain ⟨c, h5, h3⟩ := Rat.num_den_mk (by decide : (3 : ℤ) ≠ 0)
    (by rw [Rat.divInt_eq_div]; norm_num : (5 / 3 : ℚ) = Rat.divInt 5 3)
  have hd : (5 / 3 : ℚ).den ∣ 3 := Int.ofNat_dvd.mp ⟨c, by rw [mul_comm]; exact h3⟩
  have hd1 : (5 / 3 : ℚ).den = 1 := (Nat.gcd_eq_left hd).symm.trans hmem
  rw [hd1, Nat.cast_one, mul_one] at h3; rw [← h3] at h5; omega

end Witnesses

end TauCeti
