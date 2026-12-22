module

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Probability.Decision.Capacity.Basic

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Core of a Finite Capacity, Lower Envelope Duality, Mixture-Linearity, and Pushforwards

This module develops the credal core `PaperLib.ProbabilityTheory.capacityCore` of a finite
normalized capacity, its greedy marginal characterization and lower-envelope duality for convex
capacities, exact Minkowski mixture-linearity, pushforward compatibility, and the lower-probability
converse, proved under standard Lean axioms:

1. **Core definition and basic properties**: `PaperLib.ProbabilityTheory.capacityCore`, convexity
   (`PaperLib.ProbabilityTheory.convex_capacityCore`), compactness
   (`PaperLib.ProbabilityTheory.isCompact_capacityCore`), singleton core for additive probability
   distributions (`PaperLib.ProbabilityTheory.capacityCore_ofProbDist`), domain extension
   characterization (`PaperLib.ProbabilityTheory.mem_capacityCore_extend_iff`), equivalence pullback
   (`PaperLib.ProbabilityTheory.capacityCore_comap`), and weak superadditivity under binary and
   finite mixtures (`PaperLib.ProbabilityTheory.mix_mem_capacityCore_mix`,
   `PaperLib.ProbabilityTheory.finsetMix_mem_capacityCore_finsetMix`).
2. **Greedy core vectors and lower-envelope duality**: equivalence with the negated base polyhedron
   (`PaperLib.ProbabilityTheory.neg_mem_basePolyhedron_iff_mem_capacityCore`), greedy marginal
   vectors (`PaperLib.ProbabilityTheory.greedyCoreVec`), core membership
   (`PaperLib.ProbabilityTheory.IsConvexCapacity.greedyCoreVec_mem_capacityCore`), linear
   optimization over the core (`PaperLib.ProbabilityTheory.sum_mul_greedyCoreVec_le`,
   `PaperLib.ProbabilityTheory.le_sum_mul_greedyCoreVec`), nonemptiness
   (`PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_nonempty`), attainment and
   lower-envelope representation
   (`PaperLib.ProbabilityTheory.IsConvexCapacity.exists_mem_capacityCore_sum_eq`,
   `PaperLib.ProbabilityTheory.IsConvexCapacity.isLeast_capacityCore_sum`,
   `PaperLib.ProbabilityTheory.IsConvexCapacity.sInf_capacityCore_sum_eq`), and core extensionality
   (`PaperLib.ProbabilityTheory.IsConvexCapacity.ext_of_capacityCore_eq`).
3. **Exact mixture-linearity and pushforward compatibility**: Minkowski mixture-linearity of the
   core on convex capacities
   (`PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_finsetMix_eq`,
   `PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_mix_eq`) and pushforward compatibility
   along arbitrary maps (`PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_map_eq`).
4. **Lower-probability converse**: domination by lower-envelope capacities
   (`PaperLib.ProbabilityTheory.subset_capacityCore_of_forall_sInf_eq`) and uniqueness of the
   representing convex capacity
   (`PaperLib.ProbabilityTheory.exists_isConvexCapacity_capacityCore_eq_iff`).

## Main definitions

- `PaperLib.ProbabilityTheory.capacityCore`: the set of probability distributions dominating a
  capacity eventwise.
- `PaperLib.ProbabilityTheory.greedyCoreVec`: the greedy marginal core vector associated with a
  capacity and an enumeration via Edmonds' greedy vector of the negated capacity.

## Main results

- `PaperLib.ProbabilityTheory.convex_capacityCore`,
  `PaperLib.ProbabilityTheory.isCompact_capacityCore`,
  `PaperLib.ProbabilityTheory.capacityCore_ofProbDist`,
  `PaperLib.ProbabilityTheory.mem_capacityCore_extend_iff`,
  `PaperLib.ProbabilityTheory.capacityCore_comap`: structural and functorial properties of the
  core.
- `PaperLib.ProbabilityTheory.mix_mem_capacityCore_mix`,
  `PaperLib.ProbabilityTheory.finsetMix_mem_capacityCore_finsetMix`: weak superadditivity of cores
  under mixtures.
- `PaperLib.ProbabilityTheory.neg_mem_basePolyhedron_iff_mem_capacityCore`,
  `PaperLib.ProbabilityTheory.IsConvexCapacity.greedyCoreVec_mem_capacityCore`,
  `PaperLib.ProbabilityTheory.sum_mul_greedyCoreVec_le`,
  `PaperLib.ProbabilityTheory.le_sum_mul_greedyCoreVec`,
  `PaperLib.ProbabilityTheory.sum_greedyCoreVec_chainPrefix`,
  `PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_nonempty`,
  `PaperLib.ProbabilityTheory.IsConvexCapacity.exists_mem_capacityCore_sum_eq`,
  `PaperLib.ProbabilityTheory.IsConvexCapacity.isLeast_capacityCore_sum`,
  `PaperLib.ProbabilityTheory.IsConvexCapacity.sInf_capacityCore_sum_eq`,
  `PaperLib.ProbabilityTheory.IsConvexCapacity.ext_of_capacityCore_eq`: Edmonds greedy core
  vectors, linear optimization over the core, and lower-envelope duality.
- `PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_finsetMix_eq`,
  `PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_mix_eq`: exact mixture-linearity of
  the core for convex capacities.
- `PaperLib.ProbabilityTheory.IsConvexCapacity.capacityCore_map_eq`: exact pushforward commutation
  of the core for convex capacities.
- `PaperLib.ProbabilityTheory.subset_capacityCore_of_forall_sInf_eq`,
  `PaperLib.ProbabilityTheory.exists_isConvexCapacity_capacityCore_eq_iff`: lower-probability
  converse characterization.

## References

- Dieter Denneberg (1994), *Non-Additive Measure and Integral*, Springer,
  doi:10.1007/978-94-017-2434-0.
- Lloyd S. Shapley (1971), "Cores of convex games", *International Journal of Game Theory*,
  doi:10.1007/bf01753431.
- Peter J. Huber and Volker Strassen (1973), "Minimax Tests and the Neyman-Pearson Lemma for
  Capacities", *The Annals of Statistics*, doi:10.1214/aos/1176342363.
* Larry G Epstein, Kaushil Patel, *Identifying Heterogeneous Decision Rules From Choices When
  Menus Are Unobserved*, arXiv:2405.09500 (2024) (source licensed under CC BY 4.0).
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

private lemma continuous_sum_eval {E α : Type*} [TopologicalSpace E] (s : Finset α)
    (f : α → E → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun p : E ↦ ∑ a ∈ s, f a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### 1. Core of a finite capacity -/

section CoreBasic

variable {X : Type*} [Fintype X]

/-- The core of a finite capacity $\nu$, consisting of all probability distributions $p$ on $X$
that dominate $\nu$ eventwise: $\nu(K) \le \sum_{x \in K} p(x)$ for every $K \subseteq X$. -/
def capacityCore (ν : FiniteCapacity X) : Set (X → ℝ) :=
  {p | IsProbDist p ∧ ∀ K : Finset X, ν K ≤ ∑ x ∈ K, p x}

/-- Definitional equality for `PaperLib.ProbabilityTheory.capacityCore`. -/
theorem capacityCore_def (ν : FiniteCapacity X) :
    capacityCore ν = {p | IsProbDist p ∧ ∀ K : Finset X, ν K ≤ ∑ x ∈ K, p x} := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.capacityCore`. -/
@[grind =]
theorem mem_capacityCore_iff {ν : FiniteCapacity X} {p : X → ℝ} :
    p ∈ capacityCore ν ↔ IsProbDist p ∧ ∀ K : Finset X, ν K ≤ ∑ x ∈ K, p x := by
  exact Iff.rfl

/-- The core of any finite capacity is convex in `X → ℝ`. -/
theorem convex_capacityCore (ν : FiniteCapacity X) : Convex ℝ (capacityCore ν) := by
  rw [convex_iff_add_mem]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_capacityCore_iff] at hp₁ hp₂ ⊢
  refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun K ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp₁.1.nonneg x)) (mul_nonneg hb (hp₂.1.nonneg x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp₁.1.sum_eq_one, hp₂.1.sum_eq_one, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      ν K = (a + b) * ν K := by rw [hab, one_mul]
      _ = a * ν K + b * ν K := add_mul a b (ν K)
      _ ≤ a * ∑ x ∈ K, p₁ x + b * ∑ x ∈ K, p₂ x :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁.2 K) ha)
          (mul_le_mul_of_nonneg_left (hp₂.2 K) hb)

/-- The core of any finite capacity is compact in `X → ℝ`. -/
theorem isCompact_capacityCore (ν : FiniteCapacity X) : IsCompact (capacityCore ν) := by
  have heq : capacityCore ν =
      ((⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p : X → ℝ | ∑ x, p x = 1}) ∩
        ⋂ K : Finset X, {p : X → ℝ | ν K ≤ ∑ x ∈ K, p x} := by
    ext p
    simp only [mem_capacityCore_iff, isProbDist_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  have hclosed : IsClosed (capacityCore ν) := by
    rw [heq]
    refine ((isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_sum_eval Finset.univ (fun x (p : X → ℝ) ↦ p x)
        fun x _ ↦ continuous_apply x) continuous_const)).inter ?_
    exact isClosed_iInter fun K ↦
      isClosed_le continuous_const (continuous_sum_eval K (fun x (p : X → ℝ) ↦ p x)
        fun x _ ↦ continuous_apply x)
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)) hclosed ?_
  intro p hp x _
  exact (mem_capacityCore_iff.mp hp).1.mem_Icc x

/-- The core of the additive capacity induced by a probability distribution `p` is the singleton
`{p}`. -/
theorem capacityCore_ofProbDist {p : X → ℝ} (hp : IsProbDist p) :
    capacityCore (FiniteCapacity.ofProbDist hp) = {p} := by
  classical
  ext q
  rw [mem_capacityCore_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hq, hdom⟩ ↦ ?_, ?_⟩
  · ext x
    have hsingle : p x ≤ q x := by
      have h := hdom {x}
      simpa only [FiniteCapacity.ofProbDist_apply, Finset.sum_singleton] using h
    have herase : ∑ y ∈ Finset.univ.erase x, p y ≤ ∑ y ∈ Finset.univ.erase x, q y := by
      have h := hdom (Finset.univ.erase x)
      simpa only [FiniteCapacity.ofProbDist_apply] using h
    have hp_sum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ x)
    have hq_sum := Finset.add_sum_erase Finset.univ q (Finset.mem_univ x)
    rw [hp.sum_eq_one] at hp_sum
    rw [hq.sum_eq_one] at hq_sum
    linarith
  · rintro rfl
    exact ⟨hp, fun K ↦ by rw [FiniteCapacity.ofProbDist_apply]⟩

/-- A distribution `p : X → ℝ` belongs to the core of an extended capacity `ν.extend hC` if and
only if `p` vanishes outside `C` and its restriction to `C` belongs to `capacityCore ν`. -/
theorem mem_capacityCore_extend_iff [DecidableEq X] {C : Finset X} (hC : C.Nonempty)
    (ν : FiniteCapacity C) (p : X → ℝ) :
    p ∈ capacityCore (ν.extend hC) ↔
      (∀ x ∉ C, p x = 0) ∧ (fun c : C ↦ p c.val) ∈ capacityCore ν := by
  rw [mem_capacityCore_iff, mem_capacityCore_iff]
  refine ⟨fun ⟨hp, hdom⟩ ↦ ?_, fun ⟨hout, hpC⟩ ↦ ?_⟩
  · have hC_ge : 1 ≤ ∑ x ∈ C, p x := by
      have h := hdom C
      rwa [ν.extend_univ_subset hC] at h
    have hsplit : ∑ x ∈ Finset.univ \ C, p x + ∑ x ∈ C, p x = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ C), hp.sum_eq_one]
    have hsdiff_nonneg : 0 ≤ ∑ x ∈ Finset.univ \ C, p x :=
      Finset.sum_nonneg fun x _ ↦ hp.nonneg x
    have hsdiff_zero : ∑ x ∈ Finset.univ \ C, p x = 0 := by linarith
    have hout : ∀ x ∉ C, p x = 0 := by
      intro x hx
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hp.nonneg y).mp hsdiff_zero x
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hC_sum : ∑ c : C, p c.val = 1 := by
      rw [Finset.sum_coe_sort C p]
      linarith
    refine ⟨hout, isProbDist_iff.mpr ⟨fun c ↦ hp.nonneg c.val, hC_sum⟩, fun S ↦ ?_⟩
    let emb : C ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : ((S.map emb) ∩ C).subtype (fun x ↦ x ∈ C) = S := by
      ext ⟨x, hx⟩
      simp [emb, hx]
    have hle := hdom (S.map emb)
    rw [FiniteCapacity.extend_apply, hsub, Finset.sum_map] at hle
    exact hle
  · have hp_nonneg : ∀ x, 0 ≤ p x := by
      intro x
      by_cases hx : x ∈ C
      · exact hpC.1.nonneg ⟨x, hx⟩
      · rw [hout x hx]
    have hp_sum : ∑ x : X, p x = 1 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ C),
        Finset.sum_eq_zero fun x hx ↦ hout x (Finset.mem_sdiff.mp hx).2, zero_add,
        ← Finset.sum_coe_sort C p, hpC.1.sum_eq_one]
    refine ⟨isProbDist_iff.mpr ⟨hp_nonneg, hp_sum⟩, fun K ↦ ?_⟩
    rw [FiniteCapacity.extend_apply]
    have hdom := hpC.2 ((K ∩ C).subtype (fun x ↦ x ∈ C))
    let emb : C ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub_sum :
        (∑ c ∈ (K ∩ C).subtype (fun x ↦ x ∈ C), p c.val) = ∑ x ∈ K ∩ C, p x := by
      change (∑ c ∈ (K ∩ C).subtype (fun x ↦ x ∈ C), p (emb c)) = ∑ x ∈ K ∩ C, p x
      rw [← Finset.sum_map ((K ∩ C).subtype (fun x ↦ x ∈ C)) emb p]
      congr 1
      ext x
      simp [emb]
    rw [hsub_sum] at hdom
    exact hdom.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun x _ _ ↦ hp_nonneg x)

/-- Pulling back a finite capacity along an equivalence `e : X ≃ Y` pulls back its core via
precomposition with `e`. -/
theorem capacityCore_comap {Y : Type*} [Fintype Y] (e : X ≃ Y) (ν : FiniteCapacity Y) :
    capacityCore (ν.comap e) = {p | ∃ q ∈ capacityCore ν, p = q ∘ e} := by
  ext p
  rw [mem_capacityCore_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hp, hdom⟩ ↦ ?_, ?_⟩
  · refine ⟨p ∘ e.symm, ⟨(isProbDist_comp_equiv_iff e.symm).mpr hp, fun L ↦ ?_⟩, ?_⟩
    · have hmap : (L.map e.symm.toEmbedding).map e.toEmbedding = L := by
        ext y
        simp
      have hle := hdom (L.map e.symm.toEmbedding)
      rw [FiniteCapacity.comap_apply, hmap, Finset.sum_map] at hle
      exact hle
    · ext x
      simp
  · rintro ⟨q, hq, rfl⟩
    refine ⟨hq.1.comp_equiv e, fun K ↦ ?_⟩
    rw [FiniteCapacity.comap_apply]
    refine (hq.2 (K.map e.toEmbedding)).trans_eq ?_
    rw [Finset.sum_map]
    rfl

end CoreBasic

/-! ### 2. Weak superadditivity under mixtures -/

section WeakSuperadditivity

/-- Binary convex mixtures preserve core membership for arbitrary finite capacities. -/
theorem mix_mem_capacityCore_mix {X : Type*} [Fintype X]
    {ν₁ ν₂ : FiniteCapacity X} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p₁ p₂ : X → ℝ} (hp₁ : p₁ ∈ capacityCore ν₁) (hp₂ : p₂ ∈ capacityCore ν₂) :
    (fun x ↦ α * p₁ x + (1 - α) * p₂ x) ∈ capacityCore (ν₁.mix ν₂ h0 h1) := by
  rw [mem_capacityCore_iff] at hp₁ hp₂ ⊢
  have h0' : 0 ≤ 1 - α := sub_nonneg.mpr h1
  refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun K ↦ ?_⟩
  · exact add_nonneg (mul_nonneg h0 (hp₁.1.nonneg x)) (mul_nonneg h0' (hp₂.1.nonneg x))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp₁.1.sum_eq_one, hp₂.1.sum_eq_one,
      mul_one, add_sub_cancel]
  · rw [FiniteCapacity.mix_apply]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp₁.2 K) h0)
      (mul_le_mul_of_nonneg_left (hp₂.2 K) h0')

/-- Finite convex mixtures preserve core membership for arbitrary finite capacities. -/
theorem finsetMix_mem_capacityCore_finsetMix {I X : Type*} [Fintype I] [Fintype X]
    {q : I → ℝ} (hq : IsProbDist q) (ν : I → FiniteCapacity X)
    {ρ : I → X → ℝ} (hρ : ∀ i, ρ i ∈ capacityCore (ν i)) :
    (fun x ↦ ∑ i, q i * ρ i x) ∈ capacityCore (FiniteCapacity.finsetMix hq ν) := by
  rw [mem_capacityCore_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun K ↦ ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq.nonneg i) ((hρ i).1.nonneg x)
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun i ↦ (hρ i).1.sum_eq_one, mul_one, hq.sum_eq_one]
  · rw [FiniteCapacity.finsetMix_apply, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hρ i).2 K) (hq.nonneg i)

end WeakSuperadditivity

/-! ### 3. Greedy core vectors and lower-envelope duality -/

section GreedyCore

/-- A vector `p : X → ℝ` belongs to the core of `ν` if and only if `-p` belongs to the base
polyhedron of the negated set function `S ↦ -ν S`. -/
theorem neg_mem_basePolyhedron_iff_mem_capacityCore {X : Type*} [Fintype X]
    (ν : FiniteCapacity X) (p : X → ℝ) :
    (-p) ∈ basePolyhedron (fun S : Finset X ↦ -ν S) ↔ p ∈ capacityCore ν := by
  classical
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff, mem_capacityCore_iff, isProbDist_iff]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff, neg_inj, ν.map_univ]
  refine ⟨fun ⟨hdom, hsum⟩ ↦ ⟨⟨fun x ↦ ?_, hsum⟩, hdom⟩, fun ⟨⟨_, hsum⟩, hdom⟩ ↦ ⟨hdom, hsum⟩⟩
  have hx := hdom {x}
  rw [Finset.sum_singleton] at hx
  exact (ν.nonneg {x}).trans hx

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The greedy marginal core vector associated with a capacity `ν` and an enumeration
`τ : Fin n ≃ X`, defined via Edmonds' greedy vector of `S ↦ -ν S`. -/
def greedyCoreVec (ν : FiniteCapacity X) {n : ℕ} (τ : Fin n ≃ X) : X → ℝ :=
  fun x ↦ -greedyVec (fun S : Finset X ↦ -ν S) τ x

/-- Definitional formula for `PaperLib.ProbabilityTheory.greedyCoreVec`. -/
theorem greedyCoreVec_def (ν : FiniteCapacity X) {n : ℕ} (τ : Fin n ≃ X) :
    greedyCoreVec ν τ = fun x ↦ -greedyVec (fun S : Finset X ↦ -ν S) τ x := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.greedyCoreVec`. -/
@[grind =]
theorem greedyCoreVec_apply (ν : FiniteCapacity X) {n : ℕ} (τ : Fin n ≃ X) (x : X) :
    greedyCoreVec ν τ x = -greedyVec (fun S : Finset X ↦ -ν S) τ x := by
  rfl

/-- For every convex capacity `ν` and enumeration `τ : Fin n ≃ X`, `greedyCoreVec ν τ` belongs to
`capacityCore ν`. -/
theorem IsConvexCapacity.greedyCoreVec_mem_capacityCore {ν : FiniteCapacity X}
    (hν : IsConvexCapacity ν) {n : ℕ} (τ : Fin n ≃ X) :
    greedyCoreVec ν τ ∈ capacityCore ν := by
  rw [← neg_mem_basePolyhedron_iff_mem_capacityCore]
  have hneg : -greedyCoreVec ν τ = greedyVec (fun S : Finset X ↦ -ν S) τ := by
    ext x
    simp [greedyCoreVec_apply]
  rw [hneg]
  exact greedyVec_mem_basePolyhedron (by simp) (isConvexCapacity_iff_isSubmodular_neg.mp hν) τ

/-- If `τ : Fin n ≃ X` enumerates `X` in nonincreasing order of `w : X → ℝ`, then
`greedyCoreVec ν τ` minimizes `p ↦ ∑ x, w x * p x` over `capacityCore ν`. -/
theorem sum_mul_greedyCoreVec_le (ν : FiniteCapacity X)
    {n : ℕ} (τ : Fin n ≃ X) {w : X → ℝ} (hw : Antitone (w ∘ τ))
    {p : X → ℝ} (hp : p ∈ capacityCore ν) :
    ∑ x : X, w x * greedyCoreVec ν τ x ≤ ∑ x : X, w x * p x := by
  have hmem : (-p) ∈ basePolyhedron (fun S : Finset X ↦ -ν S) :=
    (neg_mem_basePolyhedron_iff_mem_capacityCore ν p).mpr hp
  have hle := sum_mul_le_sum_mul_greedyVec_of_mem_basePolyhedron
    (f := fun S : Finset X ↦ -ν S) (by simp) hw hmem
  have hlhs : (∑ x : X, w x * (-p) x) = -∑ x : X, w x * p x := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hrhs : (∑ x : X, w x * greedyVec (fun S : Finset X ↦ -ν S) τ x) =
      -∑ x : X, w x * greedyCoreVec ν τ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [greedyCoreVec_apply, mul_neg, neg_neg]
  rw [hlhs, hrhs] at hle
  linarith

/-- If `τ : Fin n ≃ X` enumerates `X` in nondecreasing order of `w : X → ℝ`, then
`greedyCoreVec ν τ` maximizes `p ↦ ∑ x, w x * p x` over `capacityCore ν`. -/
theorem le_sum_mul_greedyCoreVec (ν : FiniteCapacity X)
    {n : ℕ} (τ : Fin n ≃ X) {w : X → ℝ} (hw : Monotone (w ∘ τ))
    {p : X → ℝ} (hp : p ∈ capacityCore ν) :
    ∑ x : X, w x * p x ≤ ∑ x : X, w x * greedyCoreVec ν τ x := by
  have hanti : Antitone ((fun x ↦ -w x) ∘ τ) := fun i j hij ↦ neg_le_neg (hw hij)
  have hle := sum_mul_greedyCoreVec_le ν τ hanti hp
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hle
  exact hle

/-- Summing `greedyCoreVec ν τ` over any chain prefix `chainPrefix τ k` recovers
`ν (chainPrefix τ k)`. -/
theorem sum_greedyCoreVec_chainPrefix (ν : FiniteCapacity X) {n : ℕ} (τ : Fin n ≃ X)
    (k : Fin (n + 1)) :
    ∑ x ∈ chainPrefix τ k, greedyCoreVec ν τ x = ν (chainPrefix τ k) := by
  simp only [greedyCoreVec_apply, Finset.sum_neg_distrib]
  rw [sum_greedyVec_chainPrefix_of_map_empty (by simp), neg_neg]

/-- Every convex finite capacity has a nonempty core. -/
theorem IsConvexCapacity.capacityCore_nonempty {ν : FiniteCapacity X} (hν : IsConvexCapacity ν) :
    (capacityCore ν).Nonempty :=
  ⟨greedyCoreVec ν (Fintype.equivFin X).symm,
    hν.greedyCoreVec_mem_capacityCore (Fintype.equivFin X).symm⟩

/-- For every convex capacity `ν` and every subset `K : Finset X`, there exists a distribution
`p ∈ capacityCore ν` attaining `∑ x ∈ K, p x = ν K`. -/
theorem IsConvexCapacity.exists_mem_capacityCore_sum_eq {ν : FiniteCapacity X}
    (hν : IsConvexCapacity ν) (K : Finset X) :
    ∃ p ∈ capacityCore ν, ∑ x ∈ K, p x = ν K := by
  let w : X → ℝ := fun x ↦ if x ∈ K then 0 else 1
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone w
  have hanti : Antitone ((fun x ↦ -w x) ∘ τ) := fun i j hij ↦ neg_le_neg (hτ hij)
  have hgt : ∀ x ∈ K, ∀ y ∉ K, -w y < -w x := by
    intro x hx y hy
    simp [w, hx, hy]
  obtain ⟨hk, hpref⟩ := chainPrefix_eq_of_gt τ (fun x ↦ -w x) hanti K hgt
  refine ⟨greedyCoreVec ν τ, hν.greedyCoreVec_mem_capacityCore τ, ?_⟩
  rw [← hpref, sum_greedyCoreVec_chainPrefix]

/-- For every convex capacity `ν` and subset `K : Finset X`, `ν K` is the least value of
`∑ x ∈ K, p x` over `p ∈ capacityCore ν`. -/
theorem IsConvexCapacity.isLeast_capacityCore_sum {ν : FiniteCapacity X}
    (hν : IsConvexCapacity ν) (K : Finset X) :
    IsLeast {r : ℝ | ∃ p ∈ capacityCore ν, r = ∑ x ∈ K, p x} (ν K) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hsum⟩ := hν.exists_mem_capacityCore_sum_eq K
    exact ⟨p, hp, hsum.symm⟩
  · rintro r ⟨p, hp, rfl⟩
    exact (mem_capacityCore_iff.mp hp).2 K

/-- Lower-envelope representation: for every convex capacity `ν` and subset `K : Finset X`,
`ν K = sInf {r : ℝ | ∃ p ∈ capacityCore ν, r = ∑ x ∈ K, p x}`. -/
theorem IsConvexCapacity.sInf_capacityCore_sum_eq {ν : FiniteCapacity X}
    (hν : IsConvexCapacity ν) (K : Finset X) :
    sInf {r : ℝ | ∃ p ∈ capacityCore ν, r = ∑ x ∈ K, p x} = ν K :=
  (hν.isLeast_capacityCore_sum K).csInf_eq

/-- Two convex capacities on `X` with equal cores are equal. -/
theorem IsConvexCapacity.ext_of_capacityCore_eq {ν₁ ν₂ : FiniteCapacity X}
    (h₁ : IsConvexCapacity ν₁) (h₂ : IsConvexCapacity ν₂)
    (hcore : capacityCore ν₁ = capacityCore ν₂) :
    ν₁ = ν₂ := by
  refine DFunLike.ext ν₁ ν₂ fun K ↦ ?_
  rw [← h₁.sInf_capacityCore_sum_eq K, ← h₂.sInf_capacityCore_sum_eq K, hcore]

end GreedyCore

/-! ### 4. Exact mixture-linearity and pushforward compatibility -/

section MixtureAndPushforward

private lemma strongDual_pi_apply {X : Type*} [Fintype X] [DecidableEq X]
    (f : StrongDual ℝ (X → ℝ)) (p : X → ℝ) :
    f p = ∑ x : X, f (Pi.single x (1 : ℝ)) * p x := by
  have hp : p = ∑ x : X, p x • Pi.single x (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Exact Minkowski mixture-linearity of the core for finite convex mixtures of convex
capacities. -/
theorem IsConvexCapacity.capacityCore_finsetMix_eq {I X : Type*} [Fintype I] [Fintype X]
    [DecidableEq X] {q : I → ℝ} (hq : IsProbDist q) {ν : I → FiniteCapacity X}
    (hν : ∀ i, IsConvexCapacity (ν i)) :
    capacityCore (FiniteCapacity.finsetMix hq ν) =
      {p | ∃ ρ : I → X → ℝ, (∀ i, ρ i ∈ capacityCore (ν i)) ∧
        p = fun x ↦ ∑ i, q i * ρ i x} := by
  refine Set.Subset.antisymm (fun pStar hpStar ↦ ?_) ?_
  · let Φ : (I → X → ℝ) →ₗ[ℝ] (X → ℝ) :=
      { toFun := fun ρ x ↦ ∑ i, q i * ρ i x
        map_add' := fun ρ₁ ρ₂ ↦ by
          ext x
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c ρ ↦ by
          ext x
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    let S : Set (I → X → ℝ) := Set.pi Set.univ fun i ↦ capacityCore (ν i)
    have hS_conv : Convex ℝ S := convex_pi fun i _ ↦ convex_capacityCore (ν i)
    have hS_comp : IsCompact S := isCompact_univ_pi fun i ↦ isCompact_capacityCore (ν i)
    have hΦ_cont : Continuous Φ := continuous_pi fun x ↦
      continuous_sum_eval Finset.univ (fun i (ρ : I → X → ℝ) ↦ q i * ρ i x) fun i _ ↦
        continuous_const.mul ((continuous_apply x).comp (continuous_apply i))
    have hC_conv : Convex ℝ (Φ '' S) := hS_conv.linear_image Φ
    have hC_comp : IsCompact (Φ '' S) := hS_comp.image hΦ_cont
    have himg : Φ '' S = {p | ∃ ρ : I → X → ℝ, (∀ i, ρ i ∈ capacityCore (ν i)) ∧
        p = fun x ↦ ∑ i, q i * ρ i x} := by
      ext p
      simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, S, Φ,
        LinearMap.coe_mk, AddHom.coe_mk, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ρ, hρ, hp⟩ ↦ ⟨ρ, hρ, hp.symm⟩, fun ⟨ρ, hρ, hp⟩ ↦ ⟨ρ, hρ, hp.symm⟩⟩
    rw [← himg]
    by_contra hpNot
    obtain ⟨f, u, hf_lt, hf_gt⟩ :=
      geometric_hahn_banach_point_closed hC_conv hC_comp.isClosed hpNot
    let w : X → ℝ := fun x ↦ f (Pi.single x (1 : ℝ))
    obtain ⟨τ, hτ⟩ := exists_equiv_antitone w
    let ρ : I → X → ℝ := fun i ↦ greedyCoreVec (ν i) τ
    have hρ : ρ ∈ S := fun i _ ↦ (hν i).greedyCoreVec_mem_capacityCore τ
    have hlt : f pStar < f (Φ ρ) := hf_lt.trans (hf_gt (Φ ρ) ⟨ρ, hρ, rfl⟩)
    have hmix_eq : Φ ρ = greedyCoreVec (FiniteCapacity.finsetMix hq ν) τ := by
      ext x
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ρ, greedyCoreVec_apply, greedyVec_apply,
        marginalReturn_def, FiniteCapacity.finsetMix_apply]
      rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hle : f (Φ ρ) ≤ f pStar := by
      rw [strongDual_pi_apply f (Φ ρ), strongDual_pi_apply f pStar, hmix_eq]
      exact sum_mul_greedyCoreVec_le _ τ hτ hpStar
    exact hlt.not_ge hle
  · rintro p ⟨ρ, hρ, rfl⟩
    exact finsetMix_mem_capacityCore_finsetMix hq ν hρ

/-- Exact Minkowski mixture-linearity of the core for binary convex mixtures of convex
capacities. -/
theorem IsConvexCapacity.capacityCore_mix_eq {X : Type*} [Fintype X] [DecidableEq X]
    {ν₁ ν₂ : FiniteCapacity X} (h₁ : IsConvexCapacity ν₁) (h₂ : IsConvexCapacity ν₂)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    capacityCore (ν₁.mix ν₂ h0 h1) =
      {p | ∃ p₁ ∈ capacityCore ν₁, ∃ p₂ ∈ capacityCore ν₂,
        p = fun x ↦ α * p₁ x + (1 - α) * p₂ x} := by
  let q : Fin 2 → ℝ := binaryPrior α
  have hq : IsProbDist q := isProbDist_binaryPrior h0 h1
  let ν : Fin 2 → FiniteCapacity X := fun i ↦ if i = 0 then ν₁ else ν₂
  have hmix : ν₁.mix ν₂ h0 h1 = FiniteCapacity.finsetMix hq ν := by
    refine DFunLike.ext (ν₁.mix ν₂ h0 h1) (FiniteCapacity.finsetMix hq ν) fun K ↦ ?_
    rw [FiniteCapacity.mix_apply, FiniteCapacity.finsetMix_apply, Fin.sum_univ_two]
    simp [q, ν]
  have hν : ∀ i : Fin 2, IsConvexCapacity (ν i) := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  rw [hmix, IsConvexCapacity.capacityCore_finsetMix_eq hq hν]
  ext p
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ρ, hρ, hp⟩ ↦ ⟨ρ 0, hρ 0, ρ 1, hρ 1, ?_⟩,
    fun ⟨p₁, hp₁, p₂, hp₂, hp⟩ ↦ ⟨fun i ↦ if i = 0 then p₁ else p₂, fun i ↦ ?_, ?_⟩⟩
  · ext x
    rw [hp]
    dsimp only
    rw [Fin.sum_univ_two]
    simp [q]
  · fin_cases i
    · exact hp₁
    · exact hp₂
  · ext x
    rw [hp]
    dsimp only
    rw [Fin.sum_univ_two]
    simp [q]

private def pushDist {A X : Type*} [Fintype A] [DecidableEq X]
    (d : A → X) (π : A → ℝ) (x : X) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a ↦ d a = x), π a

private lemma sum_pushDist_eq {A X : Type*} [Fintype A] [DecidableEq X]
    (d : A → X) (π : A → ℝ) (K : Finset X) :
    ∑ x ∈ K, pushDist d π x = ∑ a ∈ Finset.univ.filter (fun a ↦ d a ∈ K), π a := by
  simp only [pushDist, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : d a ∈ K <;> simp [ha]

private lemma pushDist_mem_capacityCore_map {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (d : A → X) {ψ : FiniteCapacity A} {π : A → ℝ} (hπ : π ∈ capacityCore ψ) :
    pushDist d π ∈ capacityCore (ψ.map d) := by
  rw [mem_capacityCore_iff] at hπ ⊢
  refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun K ↦ ?_⟩
  · exact Finset.sum_nonneg fun a _ ↦ hπ.1.nonneg a
  · rw [sum_pushDist_eq]
    simpa using hπ.1.sum_eq_one
  · rw [FiniteCapacity.map_apply, sum_pushDist_eq]
    exact hπ.2 (Finset.univ.filter (fun a ↦ d a ∈ K))

private lemma sum_mul_le_of_sum_chainPrefix_le {X : Type*} [Fintype X]
    {M : ℕ} (σ : Fin M ≃ X) (g p q : X → ℝ)
    (hg : Antitone (g ∘ σ))
    (hpref : ∀ r : Fin (M + 1), ∑ x ∈ chainPrefix σ r, p x ≤ ∑ x ∈ chainPrefix σ r, q x)
    (htot : ∑ x : X, p x = ∑ x : X, q x) :
    ∑ x : X, g x * p x ≤ ∑ x : X, g x * q x := by
  cases M with
  | zero =>
    have : IsEmpty X := σ.symm.isEmpty
    simp
  | succ m =>
    rw [sum_mul_eq_sum_sub_mul_chainPrefix σ g p,
      sum_mul_eq_sum_sub_mul_chainPrefix σ g q, htot]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
    exact mul_le_mul_of_nonneg_left (hpref j.castSucc.succ)
      (sub_nonneg.mpr (hg (Fin.castSucc_le_succ j)))

/-- Pushforward compatibility of the core: for every convex capacity `ψ` on `A` and any map
`d : A → X`, `capacityCore (ψ.map d)` coincides with the pushforward image of `capacityCore ψ`. -/
theorem IsConvexCapacity.capacityCore_map_eq {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq A] [DecidableEq X] (d : A → X) {ψ : FiniteCapacity A}
    (hψ : IsConvexCapacity ψ) :
    capacityCore (ψ.map d) =
      {p : X → ℝ | ∃ π ∈ capacityCore ψ,
        ∀ x, p x = ∑ a ∈ Finset.univ.filter (fun a ↦ d a = x), π a} := by
  refine Set.Subset.antisymm (fun qStar hqStar ↦ ?_) ?_
  · let Φ : (A → ℝ) →ₗ[ℝ] (X → ℝ) :=
      { toFun := pushDist d
        map_add' := fun π₁ π₂ ↦ by
          ext x
          simp only [pushDist, Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun c π ↦ by
          ext x
          simp only [pushDist, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    have hΦ_cont : Continuous Φ := continuous_pi fun x ↦
      continuous_sum_eval _ (fun a (π : A → ℝ) ↦ π a) fun a _ ↦ continuous_apply a
    have hC_conv : Convex ℝ (Φ '' capacityCore ψ) := (convex_capacityCore ψ).linear_image Φ
    have hC_comp : IsCompact (Φ '' capacityCore ψ) :=
      (isCompact_capacityCore ψ).image hΦ_cont
    have himg : Φ '' capacityCore ψ =
        {p : X → ℝ | ∃ π ∈ capacityCore ψ,
          ∀ x, p x = ∑ a ∈ Finset.univ.filter (fun a ↦ d a = x), π a} := by
      ext p
      simp only [Set.mem_image, Φ, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_ofPred_eq]
      exact ⟨fun ⟨π, hπ, hp⟩ ↦ ⟨π, hπ, fun x ↦ (congrFun hp x).symm⟩,
        fun ⟨π, hπ, hp⟩ ↦ ⟨π, hπ, funext fun x ↦ (hp x).symm⟩⟩
    rw [← himg]
    by_contra hqNot
    obtain ⟨f, u, hf_lt, hf_gt⟩ :=
      geometric_hahn_banach_point_closed hC_conv hC_comp.isClosed hqNot
    let g : X → ℝ := fun x ↦ f (Pi.single x (1 : ℝ))
    obtain ⟨σ, hσ⟩ := exists_equiv_antitone g
    let key : A → ℕ := fun a ↦ (σ.symm (d a)).val
    obtain ⟨τ, hτ⟩ := exists_equiv_monotone key
    let πGreedy : A → ℝ := greedyCoreVec ψ τ
    have hπGreedy : πGreedy ∈ capacityCore ψ := hψ.greedyCoreVec_mem_capacityCore τ
    have hΦ_mem : Φ πGreedy ∈ capacityCore (ψ.map d) := pushDist_mem_capacityCore_map d hπGreedy
    have hlt : f qStar < f (Φ πGreedy) := hf_lt.trans (hf_gt (Φ πGreedy) ⟨πGreedy, hπGreedy, rfl⟩)
    have hpref_le : ∀ r : Fin (Fintype.card X + 1),
        ∑ x ∈ chainPrefix σ r, Φ πGreedy x ≤ ∑ x ∈ chainPrefix σ r, qStar x := by
      intro r
      let F : Finset A := Finset.univ.filter (fun a ↦ d a ∈ chainPrefix σ r)
      have hanti : Antitone ((fun a ↦ -(key a : ℤ)) ∘ τ) :=
        fun i j hij ↦ neg_le_neg (Int.ofNat_le.mpr (hτ hij))
      have hgt : ∀ a ∈ F, ∀ b ∉ F, -(key b : ℤ) < -(key a : ℤ) := by
        intro a ha b hb
        have ha' : key a < r.val := mem_chainPrefix_iff.mp (Finset.mem_filter.mp ha).2
        have hb' : ¬ key b < r.val :=
          fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, mem_chainPrefix_iff.mpr h⟩)
        omega
      obtain ⟨hk, hpref⟩ := chainPrefix_eq_of_gt τ (fun a ↦ -(key a : ℤ)) hanti F hgt
      have hsum_eq : ∑ x ∈ chainPrefix σ r, Φ πGreedy x = (ψ.map d) (chainPrefix σ r) := by
        calc
          ∑ x ∈ chainPrefix σ r, Φ πGreedy x
            = ∑ a ∈ F, πGreedy a := sum_pushDist_eq d πGreedy (chainPrefix σ r)
          _ = ∑ a ∈ chainPrefix τ ⟨F.card, hk⟩, greedyCoreVec ψ τ a := by rw [hpref]
          _ = ψ (chainPrefix τ ⟨F.card, hk⟩) := sum_greedyCoreVec_chainPrefix ψ τ ⟨F.card, hk⟩
          _ = ψ F := by rw [hpref]
          _ = (ψ.map d) (chainPrefix σ r) := (FiniteCapacity.map_apply d ψ (chainPrefix σ r)).symm
      rw [hsum_eq]
      exact (mem_capacityCore_iff.mp hqStar).2 (chainPrefix σ r)
    have hle : f (Φ πGreedy) ≤ f qStar := by
      rw [strongDual_pi_apply f (Φ πGreedy), strongDual_pi_apply f qStar]
      exact sum_mul_le_of_sum_chainPrefix_le σ g (Φ πGreedy) qStar hσ hpref_le
        ((mem_capacityCore_iff.mp hΦ_mem).1.sum_eq_one.trans
          (mem_capacityCore_iff.mp hqStar).1.sum_eq_one.symm)
    exact hlt.not_ge hle
  · rintro p ⟨π, hπ, hp⟩
    have hp_eq : p = pushDist d π := funext hp
    rw [hp_eq]
    exact pushDist_mem_capacityCore_map d hπ

end MixtureAndPushforward

/-! ### 5. Lower-probability converse -/

section LowerProbabilityConverse

/-- Any family `R` of probability distributions whose eventwise infimum equals `ν` is contained in
`capacityCore ν`. -/
theorem subset_capacityCore_of_forall_sInf_eq {X : Type*} [Fintype X]
    (ν : FiniteCapacity X) (R : Set (X → ℝ))
    (hR : ∀ p ∈ R, IsProbDist p)
    (hinf : ∀ K : Finset X, ν K = sInf {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ K, p x}) :
    R ⊆ capacityCore ν := by
  intro p hp
  rw [mem_capacityCore_iff]
  refine ⟨hR p hp, fun K ↦ ?_⟩
  rw [hinf K]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro r ⟨q, hq, rfl⟩
  exact Finset.sum_nonneg fun x _ ↦ (hR q hq).nonneg x

/-- If `ν` is the eventwise infimum of `R : Set (X → ℝ)`, then `R` is the core of some convex
capacity on `X` if and only if `ν` itself is convex and `R = capacityCore ν`. -/
theorem exists_isConvexCapacity_capacityCore_eq_iff {X : Type*} [Fintype X] [DecidableEq X]
    (R : Set (X → ℝ)) (ν : FiniteCapacity X)
    (hinf : ∀ K : Finset X, ν K = sInf {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ K, p x}) :
    (∃ ν' : FiniteCapacity X, IsConvexCapacity ν' ∧ R = capacityCore ν') ↔
      (IsConvexCapacity ν ∧ R = capacityCore ν) := by
  refine ⟨?_, fun ⟨hν, hR⟩ ↦ ⟨ν, hν, hR⟩⟩
  rintro ⟨ν', hν', rfl⟩
  have heq : ν = ν' := by
    refine DFunLike.ext ν ν' fun K ↦ ?_
    exact (hinf K).trans (hν'.sInf_capacityCore_sum_eq K)
  subst heq
  exact ⟨hν', rfl⟩

end LowerProbabilityConverse

/-! ### 6. Concrete nontrivial witness on `Fin 2` -/

section Witnesses

/-- Concrete nontrivial witness on $\mathrm{Fin}\,2$ verifying exact mixture-linearity
(`IsConvexCapacity.capacityCore_mix_eq`) and pushforward compatibility
(`IsConvexCapacity.capacityCore_map_eq`) of the core, together with explicit core membership and
non-membership witnesses. -/
private theorem exists_capacityCore_mix_map_witness_fin_two :
    ∃ (ν₁ ν₂ : FiniteCapacity (Fin 2)) (h₁ : IsConvexCapacity ν₁) (h₂ : IsConvexCapacity ν₂)
      (d : Fin 3 → Fin 2) (ψ : FiniteCapacity (Fin 3)) (hψ : IsConvexCapacity ψ),
      let h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      let h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      capacityCore (ν₁.mix ν₂ h0 h1) =
        {p | ∃ p₁ ∈ capacityCore ν₁, ∃ p₂ ∈ capacityCore ν₂,
          p = fun x ↦ (1 / 2 : ℝ) * p₁ x + (1 - 1 / 2) * p₂ x} ∧
      capacityCore (ψ.map d) =
        {p : Fin 2 → ℝ | ∃ π ∈ capacityCore ψ,
          ∀ x, p x = ∑ a ∈ Finset.univ.filter (fun a ↦ d a = x), π a} ∧
      binaryPrior (3 / 4) ∈ capacityCore (ν₁.mix ν₂ h0 h1) ∧
      binaryPrior (1 / 4) ∉ capacityCore (ν₁.mix ν₂ h0 h1) ∧
      binaryPrior (1 / 2) ∈ capacityCore (ψ.map d) ∧
      binaryPrior (3 / 4) ∉ capacityCore (ψ.map d) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let C₁ : Finset (Fin 2) := {0}
  let C₂ : Finset (Fin 2) := {0, 1}
  have hC₁ : C₁.Nonempty := ⟨0, by decide⟩
  have hC₂ : C₂.Nonempty := ⟨0, by decide⟩
  let ν₁ : FiniteCapacity (Fin 2) := FiniteCapacity.unanimity hC₁
  let ν₂ : FiniteCapacity (Fin 2) := FiniteCapacity.unanimity hC₂
  have h₁ : IsConvexCapacity ν₁ := isConvexCapacity_unanimity hC₁
  have h₂ : IsConvexCapacity ν₂ := isConvexCapacity_unanimity hC₂
  let d : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  let A₁ : Finset (Fin 3) := {0, 2}
  let A₂ : Finset (Fin 3) := {1, 2}
  have hA₁ : A₁.Nonempty := ⟨0, by decide⟩
  have hA₂ : A₂.Nonempty := ⟨1, by decide⟩
  let ψ : FiniteCapacity (Fin 3) :=
    (FiniteCapacity.unanimity hA₁).mix (FiniteCapacity.unanimity hA₂) h0 h1
  have hψ : IsConvexCapacity ψ :=
    isConvexCapacity_mix (isConvexCapacity_unanimity hA₁) (isConvexCapacity_unanimity hA₂) h0 h1
  refine ⟨ν₁, ν₂, h₁, h₂, d, ψ, hψ,
    h₁.capacityCore_mix_eq h₂ h0 h1, hψ.capacityCore_map_eq d, ?_, ?_, ?_, ?_⟩
  · rw [mem_capacityCore_iff]
    refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num), fun K ↦ ?_⟩
    rw [FiniteCapacity.mix_apply, FiniteCapacity.unanimity_apply, FiniteCapacity.unanimity_apply]
    have hK : K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {0, 1} := by
      revert K
      decide
    rcases hK with rfl | rfl | rfl | rfl
    · have hsub1 : ¬ C₁ ⊆ (∅ : Finset (Fin 2)) := by decide
      have hsub2 : ¬ C₂ ⊆ (∅ : Finset (Fin 2)) := by decide
      rw [ite_eq_right hsub1, ite_eq_right hsub2]
      simp
    · have hsub1 : C₁ ⊆ ({0} : Finset (Fin 2)) := by decide
      have hsub2 : ¬ C₂ ⊆ ({0} : Finset (Fin 2)) := by decide
      rw [ite_eq_left hsub1, ite_eq_right hsub2, Finset.sum_singleton, binaryPrior_zero]
      norm_num
    · have hsub1 : ¬ C₁ ⊆ ({1} : Finset (Fin 2)) := by decide
      have hsub2 : ¬ C₂ ⊆ ({1} : Finset (Fin 2)) := by decide
      rw [ite_eq_right hsub1, ite_eq_right hsub2, Finset.sum_singleton, binaryPrior_one]
      norm_num
    · have hsub1 : C₁ ⊆ ({0, 1} : Finset (Fin 2)) := by decide
      have hsub2 : C₂ ⊆ ({0, 1} : Finset (Fin 2)) := by decide
      have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
      rw [ite_eq_left hsub1, ite_eq_left hsub2, huniv, Fin.sum_univ_two,
        binaryPrior_zero, binaryPrior_one]
      norm_num
  · intro hmem
    have hdom := (mem_capacityCore_iff.mp hmem).2 {0}
    rw [FiniteCapacity.mix_apply, FiniteCapacity.unanimity_apply,
      FiniteCapacity.unanimity_apply] at hdom
    have hsub1 : C₁ ⊆ ({0} : Finset (Fin 2)) := by decide
    have hsub2 : ¬ C₂ ⊆ ({0} : Finset (Fin 2)) := by decide
    rw [ite_eq_left hsub1, ite_eq_right hsub2, Finset.sum_singleton, binaryPrior_zero] at hdom
    norm_num at hdom
  · rw [mem_capacityCore_iff]
    refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num), fun K ↦ ?_⟩
    rw [FiniteCapacity.map_apply, FiniteCapacity.mix_apply,
      FiniteCapacity.unanimity_apply, FiniteCapacity.unanimity_apply]
    have hK : K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {0, 1} := by
      revert K
      decide
    rcases hK with rfl | rfl | rfl | rfl
    · have hf : Finset.univ.filter (fun a : Fin 3 ↦ d a ∈ (∅ : Finset (Fin 2))) = ∅ := by decide
      have hsub1 : ¬ A₁ ⊆ (∅ : Finset (Fin 3)) := by decide
      have hsub2 : ¬ A₂ ⊆ (∅ : Finset (Fin 3)) := by decide
      rw [hf, ite_eq_right hsub1, ite_eq_right hsub2]
      simp
    · have hf : Finset.univ.filter (fun a : Fin 3 ↦ d a ∈ ({0} : Finset (Fin 2))) = {0} := by
        decide
      have hsub1 : ¬ A₁ ⊆ ({0} : Finset (Fin 3)) := by decide
      have hsub2 : ¬ A₂ ⊆ ({0} : Finset (Fin 3)) := by decide
      rw [hf, ite_eq_right hsub1, ite_eq_right hsub2, Finset.sum_singleton, binaryPrior_zero]
      norm_num
    · have hf : Finset.univ.filter (fun a : Fin 3 ↦ d a ∈ ({1} : Finset (Fin 2))) = {1, 2} := by
        decide
      have hsub1 : ¬ A₁ ⊆ ({1, 2} : Finset (Fin 3)) := by decide
      have hsub2 : A₂ ⊆ ({1, 2} : Finset (Fin 3)) := by decide
      rw [hf, ite_eq_right hsub1, ite_eq_left hsub2, Finset.sum_singleton, binaryPrior_one]
      norm_num
    · have hf :
          Finset.univ.filter (fun a : Fin 3 ↦ d a ∈ ({0, 1} : Finset (Fin 2))) = {0, 1, 2} := by
        decide
      have hsub1 : A₁ ⊆ ({0, 1, 2} : Finset (Fin 3)) := by decide
      have hsub2 : A₂ ⊆ ({0, 1, 2} : Finset (Fin 3)) := by decide
      have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
      rw [hf, ite_eq_left hsub1, ite_eq_left hsub2, huniv, Fin.sum_univ_two,
        binaryPrior_zero, binaryPrior_one]
      norm_num
  · intro hmem
    have hdom := (mem_capacityCore_iff.mp hmem).2 {1}
    rw [FiniteCapacity.map_apply, FiniteCapacity.mix_apply,
      FiniteCapacity.unanimity_apply, FiniteCapacity.unanimity_apply] at hdom
    have hf : Finset.univ.filter (fun a : Fin 3 ↦ d a ∈ ({1} : Finset (Fin 2))) = {1, 2} := by
      decide
    rw [hf] at hdom
    have hsub1 : ¬ A₁ ⊆ ({1, 2} : Finset (Fin 3)) := by decide
    have hsub2 : A₂ ⊆ ({1, 2} : Finset (Fin 3)) := by decide
    rw [ite_eq_right hsub1, ite_eq_left hsub2, Finset.sum_singleton, binaryPrior_one] at hdom
    norm_num at hdom

end Witnesses

end PaperLib.ProbabilityTheory
