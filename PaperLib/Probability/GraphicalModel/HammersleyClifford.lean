module

public import PaperLib.Probability.GraphicalModel.MarkovRandomField

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Data.Finset.Basic

/-!
# Gibbs Clique Potentials, Canonical Möbius Inversion, and the Hammersley–Clifford Theorem

Undirected clique factorizations, vacuum-gauge log-potential decompositions, subset Möbius
reconstruction and uniqueness, unconditional factorization-to-Markov soundness, the
Hammersley–Clifford equivalence theorem for strictly positive discrete distributions, and
Moussouris's four-cycle counterexample without strict positivity.

## Main declarations
- `HasNonnegCliqueFactorization`, `HasNonnegCliqueFactorization.of_prod_cliques`,
  `HasPosCliqueFactorization`, `IsVacuumPotentialFamily`, `canonicalMobiusPotential`
- `isVacuumPotentialFamily_canonicalMobiusPotential`,
  `sum_powerset_canonicalMobiusPotential_eq_log_patchConfig`, `sum_canonicalMobiusPotential_eq_log`,
  `prod_exp_canonicalMobiusPotential_eq`, `eq_canonicalMobiusPotential_of_isVacuumPotentialFamily`
- `HasNonnegCliqueFactorization.isGlobalMarkov`, `canonicalMobiusPotential_eq_zero_of_not_isClique`,
  `IsPairwiseMarkov.hasPosCliqueFactorization`, `tfae_hammersley_clifford`,
  `hasPosCliqueFactorization_iff_isGlobalMarkov`, `hasPosCliqueFactorization_iff_isPairwiseMarkov`
- `moussourisDist`, `isProbDist_moussourisDist`, `isGlobalMarkov_moussourisDist`,
  `not_hasNonnegCliqueFactorization_moussourisDist`,
  `exists_nontrivial_hammersleyClifford_witnesses`

## References

* Sagnik Bhattacharya, Prakash Narayan, *Shared Information for a Markov Chain on a Tree*,
  arXiv:2307.15844 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped BigOperators
namespace ProbabilityTheory
/-! ### 1. Clique Factorizations, Vacuum-Gauge Potentials, and Canonical Möbius Potentials -/
section CliqueFactorizationDefs
variable {V ι : Type*} {α : V → Type*}
/-- A function `p : (∀ v, α v) → ℝ` on a finite product space admits a *nonnegative clique
factorization* over `G : SimpleGraph V` if there exists nonnegative subset factors `ψ C` depending
only on `C` with `ψ C ≡ 1` on non-cliques and `p x = ∏ C ∈ Finset.univ.powerset, ψ C x`. -/
def HasNonnegCliqueFactorization [Fintype V] (G : SimpleGraph V) (p : (∀ v, α v) → ℝ) : Prop :=
  ∃ ψ : Finset V → (∀ v, α v) → ℝ, (∀ C x, 0 ≤ ψ C x) ∧ (∀ C, DependsOn (ψ C) (C : Set V)) ∧
    (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 1) ∧
    ∀ x, p x = ∏ C ∈ (Finset.univ : Finset V).powerset, ψ C x

/-- Definitional equality for `HasNonnegCliqueFactorization`. -/
lemma hasNonnegCliqueFactorization_def [Fintype V] (G : SimpleGraph V) (p : (∀ v, α v) → ℝ) :
    HasNonnegCliqueFactorization G p = (∃ ψ : Finset V → (∀ v, α v) → ℝ, (∀ C x, 0 ≤ ψ C x) ∧
      (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 1) ∧
      ∀ x, p x = ∏ C ∈ (Finset.univ : Finset V).powerset, ψ C x) := rfl

/-- Characterization of `HasNonnegCliqueFactorization G p` via nonnegative clique factors. -/
@[simp, grind =] lemma hasNonnegCliqueFactorization_iff [Fintype V] {G : SimpleGraph V}
    {p : (∀ v, α v) → ℝ} : HasNonnegCliqueFactorization G p ↔ ∃ ψ : Finset V → (∀ v, α v) → ℝ,
      (∀ C x, 0 ≤ ψ C x) ∧ (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 1) ∧
      ∀ x, p x = ∏ C ∈ (Finset.univ : Finset V).powerset, ψ C x := Iff.rfl

/-- Every function admitting a nonnegative clique factorization is pointwise nonnegative. -/
lemma HasNonnegCliqueFactorization.nonneg [Fintype V] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (h : HasNonnegCliqueFactorization G p) (x : ∀ v, α v) : 0 ≤ p x := by
  rcases h with ⟨ψ, hnn, -, -, hp⟩; rw [hp x]; exact Finset.prod_nonneg fun C _ ↦ hnn C x

/-- Spanning-supergraph monotonicity of `HasNonnegCliqueFactorization`. -/
theorem HasNonnegCliqueFactorization.mono [Fintype V] {G₁ G₂ : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hle : G₁ ≤ G₂) (h : HasNonnegCliqueFactorization G₁ p) : HasNonnegCliqueFactorization G₂ p :=
  let ⟨ψ, hnn, hdep, hcl, hp⟩ := h
  ⟨ψ, hnn, hdep, fun C hn₂ ↦ hcl C (mt (SimpleGraph.IsClique.mono hle) hn₂), hp⟩

/-- Finite indexed clique-factor constructor: if `p x = ∏ i : ι, f i x` where each `f i ≥ 0`
depends only on a clique `c i` of `G`, then `p` admits a nonnegative clique factorization over
`G` by grouping factors into fibers over `Finset V`. -/
theorem HasNonnegCliqueFactorization.of_prod_cliques [Fintype V] [Fintype ι] {G : SimpleGraph V}
    {p : (∀ v, α v) → ℝ} (c : ι → Finset V) (f : ι → (∀ v, α v) → ℝ)
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (hf_dep : ∀ i, DependsOn (f i) (c i : Set V))
    (hc_clique : ∀ i, G.IsClique (c i : Set V)) (hp : ∀ x, p x = ∏ i : ι, f i x) :
    HasNonnegCliqueFactorization G p := by
  classical
  exact ⟨fun C x ↦ ∏ i ∈ Finset.univ with c i = C, f i x,
    fun _ x ↦ Finset.prod_nonneg fun i _ ↦ hf_nonneg i x, fun _ _ _ hxy ↦
      Finset.prod_congr rfl fun i hi ↦ hf_dep i ((Finset.mem_filter.mp hi).2 ▸ hxy),
    fun _ hn _ ↦ Finset.prod_eq_one fun i hi ↦
      (hn ((Finset.mem_filter.mp hi).2 ▸ hc_clique i)).elim,
    fun x ↦ (hp x).trans (Finset.prod_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ (c i))) (fun i ↦ f i x)).symm⟩

/-- Direct specialization of `HasNonnegCliqueFactorization.of_prod_cliques` for `∏ i : ι, f i x`. -/
theorem hasNonnegCliqueFactorization_prod_cliques [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (c : ι → Finset V) (f : ι → (∀ v, α v) → ℝ) (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hf_dep : ∀ i, DependsOn (f i) (c i : Set V))
    (hc_clique : ∀ i, G.IsClique (c i : Set V)) :
    HasNonnegCliqueFactorization G (fun x ↦ ∏ i : ι, f i x) :=
  HasNonnegCliqueFactorization.of_prod_cliques c f hf_nonneg hf_dep hc_clique fun _ ↦ rfl

/-- Over the complete graph `⊤`, `p` admits a nonnegative clique factorization iff `p ≥ 0`. -/
theorem hasNonnegCliqueFactorization_top_iff [Fintype V] {p : (∀ v, α v) → ℝ} :
    HasNonnegCliqueFactorization (⊤ : SimpleGraph V) p ↔ ∀ x, 0 ≤ p x :=
  ⟨fun h ↦ h.nonneg, fun hp ↦ HasNonnegCliqueFactorization.of_prod_cliques (ι := Unit)
    (fun _ ↦ Finset.univ) (fun _ ↦ p) (fun _ ↦ hp)
    (fun _ _ _ hxy ↦ congrArg p (funext fun v ↦ hxy v (by simp)))
    (fun _ ↦ SimpleGraph.IsClique.top _) (fun _ ↦ by simp)⟩

/-- A function `p : (∀ v, α v) → ℝ` on a finite product space admits a *positive clique
factorization* over `G : SimpleGraph V` if there exists strictly positive subset factors `ψ C`
depending only on `C` with `ψ C ≡ 1` on non-cliques and `p x = ∏ C ∈ Finset.univ.powerset, ψ C x`.
-/
def HasPosCliqueFactorization [Fintype V] (G : SimpleGraph V) (p : (∀ v, α v) → ℝ) : Prop :=
  ∃ ψ : Finset V → (∀ v, α v) → ℝ, (∀ C x, 0 < ψ C x) ∧ (∀ C, DependsOn (ψ C) (C : Set V)) ∧
    (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 1) ∧
    ∀ x, p x = ∏ C ∈ (Finset.univ : Finset V).powerset, ψ C x

/-- Definitional equality for `HasPosCliqueFactorization`. -/
lemma hasPosCliqueFactorization_def [Fintype V] (G : SimpleGraph V) (p : (∀ v, α v) → ℝ) :
    HasPosCliqueFactorization G p = (∃ ψ : Finset V → (∀ v, α v) → ℝ, (∀ C x, 0 < ψ C x) ∧
      (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 1) ∧
      ∀ x, p x = ∏ C ∈ (Finset.univ : Finset V).powerset, ψ C x) := rfl

/-- Characterization of `HasPosCliqueFactorization G p` via strictly positive clique factors. -/
@[simp, grind =] lemma hasPosCliqueFactorization_iff [Fintype V] {G : SimpleGraph V}
    {p : (∀ v, α v) → ℝ} : HasPosCliqueFactorization G p ↔ ∃ ψ : Finset V → (∀ v, α v) → ℝ,
      (∀ C x, 0 < ψ C x) ∧ (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 1) ∧
      ∀ x, p x = ∏ C ∈ (Finset.univ : Finset V).powerset, ψ C x := Iff.rfl

/-- Every positive clique factorization is in particular a nonnegative clique factorization. -/
lemma HasPosCliqueFactorization.hasNonnegCliqueFactorization [Fintype V] {G : SimpleGraph V}
    {p : (∀ v, α v) → ℝ} (h : HasPosCliqueFactorization G p) : HasNonnegCliqueFactorization G p :=
  let ⟨ψ, hpos, hdep, hcl, hp⟩ := h; ⟨ψ, fun C x ↦ (hpos C x).le, hdep, hcl, hp⟩

/-- Every function admitting a positive clique factorization is strictly positive everywhere. -/
lemma HasPosCliqueFactorization.pos [Fintype V] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (h : HasPosCliqueFactorization G p) (x : ∀ v, α v) : 0 < p x := by
  rcases h with ⟨ψ, hpos, -, -, hp⟩; rw [hp x]; exact Finset.prod_pos fun C _ ↦ hpos C x

/-- Spanning-supergraph monotonicity of `HasPosCliqueFactorization`. -/
theorem HasPosCliqueFactorization.mono [Fintype V] {G₁ G₂ : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hle : G₁ ≤ G₂) (h : HasPosCliqueFactorization G₁ p) : HasPosCliqueFactorization G₂ p :=
  let ⟨ψ, hpos, hdep, hcl, hp⟩ := h
  ⟨ψ, hpos, hdep, fun C hn₂ ↦ hcl C (mt (SimpleGraph.IsClique.mono hle) hn₂), hp⟩

/-- Finite indexed clique-factor constructor for strictly positive factors. -/
theorem HasPosCliqueFactorization.of_prod_cliques [Fintype V] [Fintype ι] {G : SimpleGraph V}
    {p : (∀ v, α v) → ℝ} (c : ι → Finset V) (f : ι → (∀ v, α v) → ℝ)
    (hf_pos : ∀ i x, 0 < f i x) (hf_dep : ∀ i, DependsOn (f i) (c i : Set V))
    (hc_clique : ∀ i, G.IsClique (c i : Set V)) (hp : ∀ x, p x = ∏ i : ι, f i x) :
    HasPosCliqueFactorization G p := by
  classical
  exact ⟨fun C x ↦ ∏ i ∈ Finset.univ with c i = C, f i x,
    fun _ x ↦ Finset.prod_pos fun i _ ↦ hf_pos i x, fun _ _ _ hxy ↦
      Finset.prod_congr rfl fun i hi ↦ hf_dep i ((Finset.mem_filter.mp hi).2 ▸ hxy),
    fun _ hn _ ↦ Finset.prod_eq_one fun i hi ↦
      (hn ((Finset.mem_filter.mp hi).2 ▸ hc_clique i)).elim,
    fun x ↦ (hp x).trans (Finset.prod_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ (c i))) (fun i ↦ f i x)).symm⟩

/-- Direct specialization of `HasPosCliqueFactorization.of_prod_cliques` for `∏ i : ι, f i x`. -/
theorem hasPosCliqueFactorization_prod_cliques [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (c : ι → Finset V) (f : ι → (∀ v, α v) → ℝ) (hf_pos : ∀ i x, 0 < f i x)
    (hf_dep : ∀ i, DependsOn (f i) (c i : Set V))
    (hc_clique : ∀ i, G.IsClique (c i : Set V)) :
    HasPosCliqueFactorization G (fun x ↦ ∏ i : ι, f i x) :=
  HasPosCliqueFactorization.of_prod_cliques c f hf_pos hf_dep hc_clique fun _ ↦ rfl

/-- Over the complete graph `⊤`, `p` admits a positive clique factorization iff `p > 0`. -/
theorem hasPosCliqueFactorization_top_iff [Fintype V] {p : (∀ v, α v) → ℝ} :
    HasPosCliqueFactorization (⊤ : SimpleGraph V) p ↔ ∀ x, 0 < p x :=
  ⟨fun h ↦ h.pos, fun hp ↦ HasPosCliqueFactorization.of_prod_cliques (ι := Unit)
    (fun _ ↦ Finset.univ) (fun _ ↦ p) (fun _ ↦ hp)
    (fun _ _ _ hxy ↦ congrArg p (funext fun v ↦ hxy v (by simp)))
    (fun _ ↦ SimpleGraph.IsClique.top _) (fun _ ↦ by simp)⟩

/-- A family `φ : Finset V → (∀ v, α v) → ℝ` is a *vacuum-gauge potential family* relative to a
reference configuration `x₀` if each `φ C` depends only on `C` and vanishes whenever `x v = x₀ v`
for at least one coordinate `v ∈ C`. -/
def IsVacuumPotentialFamily (x₀ : ∀ v, α v) (φ : Finset V → (∀ v, α v) → ℝ) : Prop :=
  (∀ C, DependsOn (φ C) (C : Set V)) ∧ ∀ C x, (∃ v ∈ C, x v = x₀ v) → φ C x = 0

/-- Definitional equality for `IsVacuumPotentialFamily`. -/
lemma isVacuumPotentialFamily_def (x₀ : ∀ v, α v) (φ : Finset V → (∀ v, α v) → ℝ) :
    IsVacuumPotentialFamily x₀ φ =
      ((∀ C, DependsOn (φ C) (C : Set V)) ∧ ∀ C x, (∃ v ∈ C, x v = x₀ v) → φ C x = 0) := rfl

/-- Locality and vanishing characterization of `IsVacuumPotentialFamily x₀ φ`. -/
@[simp, grind =] lemma isVacuumPotentialFamily_iff {x₀ : ∀ v, α v}
    {φ : Finset V → (∀ v, α v) → ℝ} : IsVacuumPotentialFamily x₀ φ ↔
      (∀ C, DependsOn (φ C) (C : Set V)) ∧ ∀ C x, (∃ v ∈ C, x v = x₀ v) → φ C x = 0 := Iff.rfl

/-- In a vacuum-gauge potential family `φ`, each component `φ C` depends only on `C`. -/
lemma IsVacuumPotentialFamily.dependsOn {x₀ : ∀ v, α v} {φ : Finset V → (∀ v, α v) → ℝ}
    (h : IsVacuumPotentialFamily x₀ φ) (C : Finset V) : DependsOn (φ C) (C : Set V) := h.1 C

/-- A vacuum-gauge potential `φ C x` vanishes if `x v = x₀ v` for some `v ∈ C`. -/
lemma IsVacuumPotentialFamily.eq_zero_of_exists {x₀ : ∀ v, α v} {φ : Finset V → (∀ v, α v) → ℝ}
    (h : IsVacuumPotentialFamily x₀ φ) {C : Finset V} {x : ∀ v, α v}
    (hx : ∃ v ∈ C, x v = x₀ v) : φ C x = 0 := h.2 C x hx

/-- A vacuum-gauge potential `φ C x` vanishes whenever `v ∈ C` and `x v = x₀ v`. -/
lemma IsVacuumPotentialFamily.eq_zero_of_mem {x₀ : ∀ v, α v} {φ : Finset V → (∀ v, α v) → ℝ}
    (h : IsVacuumPotentialFamily x₀ φ) {C : Finset V} {x : ∀ v, α v} {v : V}
    (hv : v ∈ C) (hx : x v = x₀ v) : φ C x = 0 := h.2 C x ⟨v, hv, hx⟩

/-- The *canonical Möbius potential* of `p : (∀ v, α v) → ℝ` relative to `x₀`, defined by
`∑ A ∈ C.powerset, (-1) ^ (C.card - A.card) * Real.log (p (patchConfig A x x₀))`. -/
noncomputable def canonicalMobiusPotential (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    (C : Finset V) (x : ∀ v, α v) : ℝ :=
  ∑ A ∈ C.powerset, (-1 : ℝ) ^ (C.card - A.card) * Real.log (p (patchConfig (A : Set V) x x₀))

/-- Definitional equality for `canonicalMobiusPotential`. -/
lemma canonicalMobiusPotential_def (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v) (C : Finset V)
    (x : ∀ v, α v) : canonicalMobiusPotential p x₀ C x = ∑ A ∈ C.powerset,
      (-1 : ℝ) ^ (C.card - A.card) * Real.log (p (patchConfig (A : Set V) x x₀)) := rfl

/-- Exponentiating `canonicalMobiusPotential p x₀ ∅ x` when `0 < p x₀` recovers `p x₀`. -/
theorem exp_canonicalMobiusPotential_empty {p : (∀ v, α v) → ℝ} {x₀ : ∀ v, α v} (hx₀ : 0 < p x₀)
    (x : ∀ v, α v) : Real.exp (canonicalMobiusPotential p x₀ ∅ x) = p x₀ := by
  rw [canonicalMobiusPotential_def, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    tsub_self, pow_zero, one_mul, Finset.coe_empty, patchConfig_empty, Real.exp_log hx₀]

/-- At `C = ∅`, `canonicalMobiusPotential p x₀ ∅ x` equals `Real.log (p x₀)` whenever `0 < p x₀`. -/
theorem canonicalMobiusPotential_empty {p : (∀ v, α v) → ℝ} {x₀ : ∀ v, α v} (hx₀ : 0 < p x₀)
    (x : ∀ v, α v) : canonicalMobiusPotential p x₀ ∅ x = Real.log (p x₀) := by
  rw [← exp_canonicalMobiusPotential_empty hx₀ x, Real.log_exp]
end CliqueFactorizationDefs
/-! ### 2. Vacuum-Gauge Normalization, Subset Möbius Reconstruction, and Uniqueness -/
section CanonicalPotentialTheory
variable {V : Type*} {α : V → Type*}
private lemma sum_powerset_moebius (g : Finset V → ℝ) (S : Finset V) :
    (∑ C ∈ S.powerset, ∑ A ∈ C.powerset, (-1 : ℝ) ^ (C.card - A.card) * g A) = g S := by
  classical
  rw [Finset.sum_comm' (t' := S.powerset) (s' := fun A ↦ Finset.Icc A S)]
  · simp_rw [← Finset.sum_mul, Finset.sum_Icc_neg_one_pow_card_sub_card_left]; simp
  · intro C A; simp only [Finset.mem_powerset, Finset.mem_Icc]
    exact ⟨fun ⟨hCS, hAC⟩ ↦ ⟨⟨hAC, hCS⟩, hAC.trans hCS⟩, fun ⟨⟨hAC, hCS⟩, _⟩ ↦ ⟨hCS, hAC⟩⟩

private lemma moebius_of_sum_powerset (f g : Finset V → ℝ) (C : Finset V)
    (hg : ∀ A ∈ C.powerset, g A = ∑ B ∈ A.powerset, f B) :
    (∑ A ∈ C.powerset, (-1 : ℝ) ^ (C.card - A.card) * g A) = f C := by
  classical
  rw [Finset.sum_congr rfl fun A hA ↦ by rw [hg A hA, Finset.mul_sum]]
  rw [Finset.sum_comm' (t' := C.powerset) (s' := fun B ↦ Finset.Icc B C)]
  · simp_rw [← Finset.sum_mul, Finset.sum_Icc_neg_one_pow_card_sub_card_right]; simp
  · intro A B; simp only [Finset.mem_powerset, Finset.mem_Icc]
    exact ⟨fun ⟨hAC, hBA⟩ ↦ ⟨⟨hBA, hAC⟩, hBA.trans hAC⟩, fun ⟨⟨hBA, hAC⟩, _⟩ ↦ ⟨hAC, hBA⟩⟩

/-- For every subset `C : Finset V`, `canonicalMobiusPotential p x₀ C` depends only on `C`. -/
theorem dependsOn_canonicalMobiusPotential (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    (C : Finset V) : DependsOn (canonicalMobiusPotential p x₀ C) (C : Set V) := by
  intro x y hxy; rw [canonicalMobiusPotential_def, canonicalMobiusPotential_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hpatch : patchConfig (A : Set V) x x₀ = patchConfig (A : Set V) y x₀ := funext fun v ↦ by
    by_cases hvA : v ∈ (A : Set V)
    · rw [patchConfig_of_mem x x₀ hvA, patchConfig_of_mem y x₀ hvA]
      exact hxy v (Finset.mem_coe.mpr (Finset.mem_powerset.mp hA (Finset.mem_coe.mp hvA)))
    · rw [patchConfig_of_notMem x x₀ hvA, patchConfig_of_notMem y x₀ hvA]
  rw [hpatch]

/-- Vacuum-gauge vanishing: if `v ∈ C` and `x v = x₀ v`, then
`canonicalMobiusPotential p x₀ C x = 0` by pairing `B` and `insert v B` over `C.erase v`. -/
theorem canonicalMobiusPotential_eq_zero_of_eq_base (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    {C : Finset V} {x : ∀ v, α v} {v : V} (hv : v ∈ C) (hx : x v = x₀ v) :
    canonicalMobiusPotential p x₀ C x = 0 := by
  classical
  rw [canonicalMobiusPotential_def]
  have hins : insert v (C.erase v) = C := Finset.insert_erase hv
  have hv_not : v ∉ C.erase v := Finset.notMem_erase v C
  have hcardC : C.card = (C.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
  conv_lhs => rw [← hins]
  rw [Finset.sum_powerset_insert hv_not, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hB_sub : B ⊆ C.erase v := Finset.mem_powerset.mp hB
  have hvB : v ∉ B := fun hm ↦ hv_not (hB_sub hm)
  have hB_le : B.card ≤ (C.erase v).card := Finset.card_le_card hB_sub
  have hpatch : patchConfig ((insert v B : Finset V) : Set V) x x₀ =
      patchConfig (B : Set V) x x₀ := funext fun w ↦ by
    rcases eq_or_ne w v with rfl | hw
    · rw [patchConfig_of_mem x x₀ (by simp), patchConfig_of_notMem x x₀ (by simpa using hvB), hx]
    · by_cases hwB : w ∈ (B : Set V)
      · rw [patchConfig_of_mem x x₀ (by simp [Finset.mem_coe.mp hwB]), patchConfig_of_mem x x₀ hwB]
      · rw [patchConfig_of_notMem x x₀ (by simp [hw, Finset.mem_coe.not.mp hwB]),
          patchConfig_of_notMem x x₀ hwB]
  have hcard_ins : (insert v B).card = B.card + 1 := Finset.card_insert_of_notMem hvB
  have hsub₁ : (insert v (C.erase v)).card - B.card = ((C.erase v).card - B.card) + 1 := by
    rw [hins, hcardC]; omega
  have hsub₂ : (insert v (C.erase v)).card - (insert v B).card = (C.erase v).card - B.card := by
    rw [hins, hcardC, hcard_ins]; omega
  rw [hpatch, hsub₁, hsub₂, pow_succ]; ring

/-- At the reference configuration `x₀`, `canonicalMobiusPotential p x₀ C x₀` vanishes for every
nonempty subset `C : Finset V`. -/
@[simp, grind =] lemma canonicalMobiusPotential_self_of_nonempty (p : (∀ v, α v) → ℝ)
    (x₀ : ∀ v, α v) {C : Finset V} (hC : C.Nonempty) : canonicalMobiusPotential p x₀ C x₀ = 0 :=
  let ⟨_, hv⟩ := hC; canonicalMobiusPotential_eq_zero_of_eq_base p x₀ hv rfl

/-- For every `p` and reference configuration `x₀`, `canonicalMobiusPotential p x₀` forms a
vacuum-gauge potential family relative to `x₀`. -/
theorem isVacuumPotentialFamily_canonicalMobiusPotential (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v) :
    IsVacuumPotentialFamily x₀ (canonicalMobiusPotential p x₀) :=
  ⟨dependsOn_canonicalMobiusPotential p x₀,
    fun _ _ ⟨_, hv, hx⟩ ↦ canonicalMobiusPotential_eq_zero_of_eq_base p x₀ hv hx⟩

/-- Additive subset Möbius reconstruction on `S.powerset` for strictly positive `p`:
`∑ C ∈ S.powerset, canonicalMobiusPotential p x₀ C x = Real.log (p (patchConfig S x x₀))`. -/
theorem sum_powerset_canonicalMobiusPotential_eq_log_patchConfig {p : (∀ v, α v) → ℝ}
    (hpos : ∀ x, 0 < p x) (x₀ : ∀ v, α v) (S : Finset V) (x : ∀ v, α v) :
    (∑ C ∈ S.powerset, canonicalMobiusPotential p x₀ C x) =
      Real.log (p (patchConfig (S : Set V) x x₀)) := by
  have hsum : (∑ C ∈ S.powerset, canonicalMobiusPotential p x₀ C x) =
      Real.log (p (patchConfig (S : Set V) x x₀)) := by
    simp only [canonicalMobiusPotential_def]
    exact sum_powerset_moebius (fun A ↦ Real.log (p (patchConfig (A : Set V) x x₀))) S
  rw [← Real.log_exp (∑ C ∈ S.powerset, canonicalMobiusPotential p x₀ C x), hsum,
    Real.exp_log (hpos (patchConfig (S : Set V) x x₀))]

/-- Full additive log-potential reconstruction over `Finset.univ.powerset` for strictly positive
`p`: `∑ C ∈ Finset.univ.powerset, canonicalMobiusPotential p x₀ C x = Real.log (p x)`. -/
theorem sum_canonicalMobiusPotential_eq_log [Fintype V] {p : (∀ v, α v) → ℝ}
    (hpos : ∀ x, 0 < p x) (x₀ : ∀ v, α v) (x : ∀ v, α v) :
    (∑ C ∈ (Finset.univ : Finset V).powerset, canonicalMobiusPotential p x₀ C x) =
      Real.log (p x) := by
  simpa using sum_powerset_canonicalMobiusPotential_eq_log_patchConfig hpos x₀ Finset.univ x

/-- Multiplicative subset Möbius reconstruction on `S.powerset` for strictly positive `p`:
`∏ C ∈ S.powerset, exp(φ_C(x)) = p(patchConfig S x x₀)`. -/
theorem prod_powerset_exp_canonicalMobiusPotential_eq_patchConfig {p : (∀ v, α v) → ℝ}
    (hpos : ∀ x, 0 < p x) (x₀ : ∀ v, α v) (S : Finset V) (x : ∀ v, α v) :
    (∏ C ∈ S.powerset, Real.exp (canonicalMobiusPotential p x₀ C x)) =
      p (patchConfig (S : Set V) x x₀) := by
  rw [← Real.exp_sum, sum_powerset_canonicalMobiusPotential_eq_log_patchConfig hpos x₀ S x,
    Real.exp_log (hpos (patchConfig (S : Set V) x x₀))]

/-- Full multiplicative Gibbs reconstruction over `Finset.univ.powerset` for strictly positive
`p`: `∏ C ∈ Finset.univ.powerset, exp(φ_C(x)) = p x`. -/
theorem prod_exp_canonicalMobiusPotential_eq [Fintype V] {p : (∀ v, α v) → ℝ}
    (hpos : ∀ x, 0 < p x) (x₀ : ∀ v, α v) (x : ∀ v, α v) :
    (∏ C ∈ (Finset.univ : Finset V).powerset, Real.exp (canonicalMobiusPotential p x₀ C x)) =
      p x := by
  simpa using prod_powerset_exp_canonicalMobiusPotential_eq_patchConfig hpos x₀ Finset.univ x

/-- Multiplicative uniqueness of vacuum-gauge potentials: if `φ` is a vacuum-gauge potential
family relative to `x₀` satisfying `∏ C ∈ Finset.univ.powerset, exp(φ C x) = p x` for all `x`,
then `φ C = canonicalMobiusPotential p x₀ C` for every `C : Finset V`. -/
theorem eq_canonicalMobiusPotential_of_prod_exp [Fintype V] {p : (∀ v, α v) → ℝ}
    {x₀ : ∀ v, α v} {φ : Finset V → (∀ v, α v) → ℝ} (hvac : IsVacuumPotentialFamily x₀ φ)
    (hprod : ∀ x, (∏ C ∈ (Finset.univ : Finset V).powerset, Real.exp (φ C x)) = p x)
    (C : Finset V) : φ C = canonicalMobiusPotential p x₀ C := by
  classical
  funext x; symm; rw [canonicalMobiusPotential_def]
  refine moebius_of_sum_powerset (fun B ↦ φ B x)
    (fun A ↦ Real.log (p (patchConfig (A : Set V) x x₀))) C fun A _ ↦ ?_
  set y : ∀ v, α v := patchConfig (A : Set V) x x₀
  have hlog : Real.log (p y) = ∑ D ∈ (Finset.univ : Finset V).powerset, φ D y := by
    rw [← hprod y, Real.log_prod fun D _ ↦ (Real.exp_pos _).ne']; simp [Real.log_exp]
  rw [hlog, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V).powerset (· ⊆ A)]
  have hzero : (∑ D ∈ (Finset.univ : Finset V).powerset with ¬ D ⊆ A, φ D y) = 0 :=
    Finset.sum_eq_zero fun D hD ↦
      let ⟨_, hvD, hvA⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hD).2
      hvac.eq_zero_of_mem hvD (patchConfig_of_notMem x x₀ (Finset.mem_coe.not.mpr hvA))
  have hsub_eq : ((Finset.univ : Finset V).powerset.filter (· ⊆ A)) = A.powerset := by
    ext D; simp [Finset.mem_powerset]
  rw [hzero, add_zero, hsub_eq]
  exact Finset.sum_congr rfl fun D hD ↦ hvac.dependsOn D fun v hvD ↦
    patchConfig_of_mem x x₀ (Finset.mem_coe.mpr (Finset.mem_powerset.mp hD (Finset.mem_coe.mp hvD)))

/-- Uniqueness of vacuum-gauge potentials relative to `x₀` for strictly positive `p`: any
vacuum-gauge potential family `φ` summing to `Real.log (p x)` coincides with
`canonicalMobiusPotential p x₀`. -/
theorem eq_canonicalMobiusPotential_of_isVacuumPotentialFamily [Fintype V] {p : (∀ v, α v) → ℝ}
    (hpos : ∀ x, 0 < p x) {x₀ : ∀ v, α v} {φ : Finset V → (∀ v, α v) → ℝ}
    (hvac : IsVacuumPotentialFamily x₀ φ)
    (hsum : ∀ x, (∑ C ∈ (Finset.univ : Finset V).powerset, φ C x) = Real.log (p x))
    (C : Finset V) : φ C = canonicalMobiusPotential p x₀ C :=
  eq_canonicalMobiusPotential_of_prod_exp hvac
    (fun x ↦ by rw [← Real.exp_sum, hsum x, Real.exp_log (hpos x)]) C
end CanonicalPotentialTheory
/-! ### 3. Unconditional Factorization-to-Markov Soundness and the Hammersley–Clifford Theorem -/
section FactorizationImpliesMarkov
private lemma exists_reach_partition_of_separates {V : Type*} {G : SimpleGraph V} {A B C : Set V}
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hsep : G.SetSeparates A B C) :
    ∃ U_A U_B : Set V, A ⊆ U_A ∧ B ⊆ U_B ∧ Disjoint U_A U_B ∧ Disjoint U_A C ∧ Disjoint U_B C ∧
      U_A ∪ U_B ∪ C = Set.univ ∧ ∀ Q : Finset V, G.IsClique (Q : Set V) →
        (Q : Set V) ⊆ U_A ∪ C ∨ (Q : Set V) ⊆ U_B ∪ C := by
  let U_A : Set V := {w : V | w ∉ C ∧ ∃ a ∈ A, ∃ γ : G.Walk a w, ∀ z ∈ γ.support, z ∉ C}
  let U_B : Set V := (Set.univ \ C) \ U_A
  have hA_sub : A ⊆ U_A := fun a ha ↦ ⟨Set.disjoint_left.mp hAC ha, a, ha, .nil, fun z hz ↦ by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ Set.disjoint_left.mp hAC ha⟩
  have hB_sub : B ⊆ U_B := fun b hb ↦ ⟨⟨trivial, Set.disjoint_left.mp hBC hb⟩,
    fun ⟨_, _, ha, γ, hγ⟩ ↦ let ⟨z, hz, hzC⟩ := SimpleGraph.setSeparates_iff.mp hsep ha hb γ
      hγ z hz hzC⟩
  have hAB_disj : Disjoint U_A U_B := Set.disjoint_sdiff_right
  have hcov : U_A ∪ U_B ∪ C = Set.univ := by
    ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hwC : w ∈ C
    · exact Or.inr hwC
    · by_cases hwA : w ∈ U_A; exacts [Or.inl (Or.inl hwA), Or.inl (Or.inr ⟨⟨trivial, hwC⟩, hwA⟩)]
  have hno_edge : ∀ ⦃u v : V⦄, u ∈ U_A → v ∈ U_B → ¬ G.Adj u v := by
    rintro u v ⟨-, a, ha, γ, hγ⟩ ⟨⟨-, hvC⟩, hvA⟩ hadj
    refine hvA ⟨hvC, a, ha, γ.append hadj.toWalk, fun z hz ↦ ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hzγ | hzv
    · exact hγ z hzγ
    · simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hzv
      exact hzv.elim (fun hzu ↦ hγ z (hzu ▸ γ.end_mem_support)) (fun hzv' ↦ hzv' ▸ hvC)
  refine ⟨U_A, U_B, hA_sub, hB_sub, hAB_disj, Set.disjoint_left.mpr fun _ hw ↦ hw.1,
    Set.disjoint_left.mpr fun _ hw ↦ hw.1.2, hcov, fun Q hQ ↦ ?_⟩
  by_cases hQA : (Q : Set V) ⊆ U_A ∪ C
  · exact Or.inl hQA
  · refine Or.inr fun u huQ ↦ ?_
    obtain ⟨v, hvQ, hvAC⟩ := Set.not_subset.mp hQA
    have hvB : v ∈ U_B := by
      rcases (hcov.symm ▸ Set.mem_univ v : v ∈ U_A ∪ U_B ∪ C) with (hvA | hvB) | hvC
      exacts [(hvAC (Or.inl hvA)).elim, hvB, (hvAC (Or.inr hvC)).elim]
    rcases (hcov.symm ▸ Set.mem_univ u : u ∈ U_A ∪ U_B ∪ C) with (huA | huB) | huC
    · exact (hno_edge huA hvB
        (hQ huQ hvQ fun h ↦ Set.disjoint_left.mp hAB_disj huA (h ▸ hvB))).elim
    · exact Or.inl huB
    · exact Or.inr huC

private lemma cylinderMarginal_partition_factorization {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] {p F H : (∀ v, α v) → ℝ} {U_A U_B C : Set V}
    (hAB : Disjoint U_A U_B) (hAC : Disjoint U_A C) (hBC : Disjoint U_B C)
    (hcov : U_A ∪ U_B ∪ C = Set.univ) (hF : DependsOn F (U_A ∪ C))
    (hH : DependsOn H (U_B ∪ C)) (hp : ∀ y, p y = F y * H y) (x : ∀ v, α v) :
    cylinderMarginal p (U_A ∪ U_B ∪ C) x * cylinderMarginal p C x =
      cylinderMarginal p (U_A ∪ C) x * cylinderMarginal p (U_B ∪ C) x := by
  classical
  rw [hcov, cylinderMarginal_univ, hp x, cylinderMarginal_eq_sum, cylinderMarginal_eq_sum,
    cylinderMarginal_eq_sum]
  let S_C : Finset (∀ v, α v) := Finset.univ.filter fun w ↦ ∀ v ∈ C, w v = x v
  let S_A : Finset (∀ v, α v) := Finset.univ.filter fun z ↦ ∀ v ∈ U_B ∪ C, z v = x v
  let S_B : Finset (∀ v, α v) := Finset.univ.filter fun y ↦ ∀ v ∈ U_A ∪ C, y v = x v
  simp_rw [← Finset.sum_filter, hp]
  change (F x * H x) * ∑ w ∈ S_C, F w * H w = (∑ y ∈ S_B, F y * H y) * ∑ z ∈ S_A, F z * H z
  have hsum_B : (∑ y ∈ S_B, F y * H y) = F x * ∑ y ∈ S_B, H y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [hF (Finset.mem_filter.mp hy).2]
  have hsum_A : (∑ z ∈ S_A, F z * H z) = H x * ∑ z ∈ S_A, F z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [hH (Finset.mem_filter.mp hz).2, mul_comm]
  have hnotA_of_BC : ∀ ⦃v : V⦄, v ∈ U_B ∪ C → v ∉ U_A := fun _ hv ↦
    hv.elim (fun h ↦ Set.disjoint_right.mp hAB h) (fun h ↦ Set.disjoint_right.mp hAC h)
  have hnotB_of_AC : ∀ ⦃v : V⦄, v ∈ U_A ∪ C → v ∉ U_B := fun _ hv ↦
    hv.elim (fun h ↦ Set.disjoint_left.mp hAB h) (fun h ↦ Set.disjoint_right.mp hBC h)
  have hBC_of_notA : ∀ ⦃v : V⦄, v ∉ U_A → v ∈ U_B ∪ C := fun v hv ↦ by
    rcases (hcov.symm ▸ Set.mem_univ v : v ∈ U_A ∪ U_B ∪ C) with (hA | hB) | hC
    exacts [(hv hA).elim, Or.inl hB, Or.inr hC]
  have hAC_of_notB : ∀ ⦃v : V⦄, v ∉ U_B → v ∈ U_A ∪ C := fun v hv ↦ by
    rcases (hcov.symm ▸ Set.mem_univ v : v ∈ U_A ∪ U_B ∪ C) with (hA | hB) | hC
    exacts [Or.inl hA, (hv hB).elim, Or.inr hC]
  have hsum_C : (∑ w ∈ S_C, F w * H w) = (∑ z ∈ S_A, F z) * ∑ y ∈ S_B, H y := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun w _ ↦ (patchConfig U_A w x, patchConfig U_B w x))
      (fun q _ ↦ patchConfig U_A q.1 q.2) ?_ ?_ ?_ ?_ ?_
    · intro w _; rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦
          patchConfig_of_notMem w x (hnotA_of_BC hv)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦
          patchConfig_of_notMem w x (hnotB_of_AC hv)⟩⟩
    · intro q hq; rcases Finset.mem_product.mp hq with ⟨_, hq₂⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hvC ↦ ?_⟩
      rw [patchConfig_of_notMem q.1 q.2 (hnotA_of_BC (Or.inr hvC))]
      exact (Finset.mem_filter.mp hq₂).2 v (Or.inr hvC)
    · intro w hw; have hwC := (Finset.mem_filter.mp hw).2; funext v; dsimp only
      by_cases hvA : v ∈ U_A
      · rw [patchConfig_of_mem _ _ hvA, patchConfig_of_mem w x hvA]
      · rw [patchConfig_of_notMem _ _ hvA]
        rcases hBC_of_notA hvA with hvB | hvC
        exacts [patchConfig_of_mem w x hvB,
          by rw [patchConfig_of_notMem w x (hnotB_of_AC (Or.inr hvC)), hwC v hvC]]
    · intro q hq; rcases q with ⟨z, y⟩; rcases Finset.mem_product.mp hq with ⟨hz, hy⟩
      have hzBC := (Finset.mem_filter.mp hz).2; have hyAC := (Finset.mem_filter.mp hy).2
      ext v <;> dsimp only at hzBC hyAC ⊢
      · by_cases hvA : v ∈ U_A
        exacts [by rw [patchConfig_of_mem _ x hvA, patchConfig_of_mem z y hvA],
          by rw [patchConfig_of_notMem _ x hvA, hzBC v (hBC_of_notA hvA)]]
      · by_cases hvB : v ∈ U_B
        · rw [patchConfig_of_mem _ x hvB, patchConfig_of_notMem z y (hnotA_of_BC (.inl hvB))]
        · rw [patchConfig_of_notMem _ x hvB, hyAC v (hAC_of_notB hvB)]
    · intro w hw; have hwC := (Finset.mem_filter.mp hw).2
      have hFw : F w = F (patchConfig U_A w x) := hF fun v hv ↦ hv.elim
        (fun hvA ↦ (patchConfig_of_mem w x hvA).symm)
        (fun hvC ↦ by rw [patchConfig_of_notMem w x (hnotA_of_BC (Or.inr hvC)), hwC v hvC])
      have hHw : H w = H (patchConfig U_B w x) := hH fun v hv ↦ hv.elim
        (fun hvB ↦ (patchConfig_of_mem w x hvB).symm)
        (fun hvC ↦ by rw [patchConfig_of_notMem w x (hnotB_of_AC (Or.inr hvC)), hwC v hvC])
      rw [hFw, hHw]
  rw [hsum_B, hsum_A, hsum_C]; ring
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Finite (α v)] [Fintype (∀ v, α v)]
/-- **Factorization implies global Markov without positivity**: every discrete probability
distribution admitting a nonnegative clique factorization over `G` satisfies the global Markov
property with respect to `G`. -/
theorem HasNonnegCliqueFactorization.isGlobalMarkov {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hfac : HasNonnegCliqueFactorization G p) (hp : IsProbDist p) :
    IsGlobalMarkov G (configCondIndep hp) := by
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  rcases hfac with ⟨ψ, -, hdep, hcl, hprod⟩
  intro A B C _ hAC hBC hsep
  obtain ⟨U_A, U_B, hA_sub, hB_sub, hUAB, hUAC, hUBC, hcov, hQsplit⟩ :=
    exists_reach_partition_of_separates hAC hBC hsep
  classical
  let F : (∀ v, α v) → ℝ := fun x ↦
    ∏ Q ∈ (Finset.univ : Finset V).powerset.filter (fun Q : Finset V ↦ (Q : Set V) ⊆ U_A ∪ C),
      ψ Q x
  let H : (∀ v, α v) → ℝ := fun x ↦
    ∏ Q ∈ (Finset.univ : Finset V).powerset.filter (fun Q : Finset V ↦ ¬ ((Q : Set V) ⊆ U_A ∪ C)),
      ψ Q x
  have hF_dep : DependsOn F (U_A ∪ C) := fun _ _ hxy ↦
    Finset.prod_congr rfl fun Q hQ ↦ ((hdep Q).mono (Finset.mem_filter.mp hQ).2) hxy
  have hH_dep : DependsOn H (U_B ∪ C) := fun x y hxy ↦
    Finset.prod_congr rfl fun Q hQ ↦ by
      by_cases hQcl : G.IsClique (Q : Set V)
      · exact ((hdep Q).mono ((hQsplit Q hQcl).resolve_left (Finset.mem_filter.mp hQ).2)) hxy
      · rw [hcl Q hQcl x, hcl Q hQcl y]
  have hpFH : ∀ y, p y = F y * H y := fun y ↦
    (hprod y).trans (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset V).powerset
      (fun Q : Finset V ↦ (Q : Set V) ⊆ U_A ∪ C) (fun Q ↦ ψ Q y)).symm
  exact (isSemiGraphoid_configCondIndep hp).mono hA_sub hB_sub <|
    (configCondIndep_iff_cylinderMarginal_of_disjoint hp hUAB).mpr
      (cylinderMarginal_partition_factorization hUAB hUAC hUBC hcov hF_dep hH_dep hpFH)

/-- Nonnegative clique factorization over `G` implies the local Markov property over `G`. -/
theorem HasNonnegCliqueFactorization.isLocalMarkov {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hfac : HasNonnegCliqueFactorization G p) (hp : IsProbDist p) :
    IsLocalMarkov G (configCondIndep hp) := (hfac.isGlobalMarkov hp).isLocalMarkov

/-- Nonnegative clique factorization over `G` implies the pairwise Markov property over `G`. -/
theorem HasNonnegCliqueFactorization.isPairwiseMarkov {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hfac : HasNonnegCliqueFactorization G p) (hp : IsProbDist p) :
    IsPairwiseMarkov G (configCondIndep hp) :=
  (hfac.isGlobalMarkov hp).isPairwiseMarkov (isSemiGraphoid_configCondIndep hp)

/-- Positive clique factorization over `G` implies the global Markov property over `G`. -/
theorem HasPosCliqueFactorization.isGlobalMarkov {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hfac : HasPosCliqueFactorization G p) (hp : IsProbDist p) :
    IsGlobalMarkov G (configCondIndep hp) := hfac.hasNonnegCliqueFactorization.isGlobalMarkov hp

/-- Positive clique factorization over `G` implies the local Markov property over `G`. -/
theorem HasPosCliqueFactorization.isLocalMarkov {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hfac : HasPosCliqueFactorization G p) (hp : IsProbDist p) :
    IsLocalMarkov G (configCondIndep hp) := hfac.hasNonnegCliqueFactorization.isLocalMarkov hp

/-- Positive clique factorization over `G` implies the pairwise Markov property over `G`. -/
theorem HasPosCliqueFactorization.isPairwiseMarkov {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hfac : HasPosCliqueFactorization G p) (hp : IsProbDist p) :
    IsPairwiseMarkov G (configCondIndep hp) := hfac.hasNonnegCliqueFactorization.isPairwiseMarkov hp
end FactorizationImpliesMarkov
section HammersleyCliffordTheorem
/-- **Key Möbius vanishing lemma of Hammersley–Clifford**: if `p` is a strictly positive
probability distribution satisfying the pairwise Markov property over `G`, then for every `x₀` and
every non-clique `C : Finset V` of `G`, `canonicalMobiusPotential p x₀ C` vanishes identically. -/
theorem canonicalMobiusPotential_eq_zero_of_not_isClique {V : Type*} [Finite V] {α : V → Type*}
    [∀ v, Finite (α v)] [Fintype (∀ v, α v)] {G : SimpleGraph V}
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x)
    (hPM : IsPairwiseMarkov G (configCondIndep hp)) (x₀ : ∀ v, α v) {C : Finset V}
    (hnot : ¬ G.IsClique (C : Set V)) (x : ∀ v, α v) :
    canonicalMobiusPotential p x₀ C x = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  classical
  have ⟨u, huC_set, v, hvC_set, huv, hnadj⟩ :
      ∃ u ∈ (C : Set V), ∃ v ∈ (C : Set V), u ≠ v ∧ ¬ G.Adj u v := by
    rw [SimpleGraph.isClique_iff, Set.Pairwise] at hnot; push Not at hnot; exact hnot
  have huC : u ∈ C := Finset.mem_coe.mp huC_set
  have hvC : v ∈ C := Finset.mem_coe.mp hvC_set
  let R : Set V := Set.univ \ {u, v}
  have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint hp
    (Set.disjoint_singleton.mpr huv)).mp (hPM huv hnadj)
  have huniv_R : ({u} : Set V) ∪ {v} ∪ R = Set.univ := by
    ext w
    simp only [R, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_univ,
      Set.mem_insert_iff, true_and, iff_true]; tauto
  have hprod_eq : ∀ y : ∀ w, α w, p y * cylinderMarginal p R y =
      cylinderMarginal p ({u} ∪ R) y * cylinderMarginal p ({v} ∪ R) y := fun y ↦ by
    have hy := hmarg y; rwa [huniv_R, cylinderMarginal_univ] at hy
  let C'' : Finset V := (C.erase u).erase v
  have hv_er : v ∈ C.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvC⟩
  have hins_v : insert v C'' = C.erase u := Finset.insert_erase hv_er
  have hins_uv : insert u (insert v C'') = C := by rw [hins_v, Finset.insert_erase huC]
  have hu_not : u ∉ insert v C'' := hins_v ▸ Finset.notMem_erase u C
  have hv_not : v ∉ C'' := Finset.notMem_erase v (C.erase u)
  have hcardC : C.card = C''.card + 2 := by
    have h1 := Finset.card_erase_add_one hv_er
    have h2 := Finset.card_erase_add_one huC; dsimp only [C'']; omega
  rw [canonicalMobiusPotential_def]; conv_lhs => rw [← hins_uv]
  rw [Finset.sum_powerset_insert hu_not, Finset.sum_powerset_insert hv_not,
    Finset.sum_powerset_insert hv_not, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hB_sub : B ⊆ C'' := Finset.mem_powerset.mp hB
  have huB : u ∉ B := fun hm ↦ hu_not (Finset.mem_insert_of_mem (hB_sub hm))
  have hvB : v ∉ B := fun hm ↦ hv_not (hB_sub hm)
  have hB_le : B.card ≤ C''.card := Finset.card_le_card hB_sub
  let y₀₀ : ∀ w, α w := patchConfig (B : Set V) x x₀
  let y₀₁ : ∀ w, α w := patchConfig ((insert v B : Finset V) : Set V) x x₀
  let y₁₀ : ∀ w, α w := patchConfig ((insert u B : Finset V) : Set V) x x₀
  let y₁₁ : ∀ w, α w := patchConfig ((insert u (insert v B) : Finset V) : Set V) x x₀
  have hR_eq : ∀ {S₁ S₂ : Finset V}, (∀ w : V, w ≠ u → w ≠ v → (w ∈ S₁ ↔ w ∈ S₂)) →
      ∀ w ∈ R, patchConfig (S₁ : Set V) x x₀ w = patchConfig (S₂ : Set V) x x₀ w :=
    fun {S₁ S₂} hiff w hwR ↦ by
      have hwu : w ≠ u := fun h ↦ hwR.2 (Or.inl h)
      have hwv : w ≠ v := fun h ↦ hwR.2 (Or.inr h)
      by_cases hw₁ : w ∈ S₁
      · rw [patchConfig_of_mem x x₀ (Finset.mem_coe.mpr hw₁),
          patchConfig_of_mem x x₀ (Finset.mem_coe.mpr ((hiff w hwu hwv).mp hw₁))]
      · rw [patchConfig_of_notMem x x₀ (Finset.mem_coe.not.mpr hw₁),
          patchConfig_of_notMem x x₀ (Finset.mem_coe.not.mpr (mt (hiff w hwu hwv).mpr hw₁))]
  have hR_01 : cylinderMarginal p R y₀₁ = cylinderMarginal p R y₀₀ :=
    dependsOn_cylinderMarginal p R (hR_eq fun _ _ hwv ↦ by simp [hwv])
  have hR_10 : cylinderMarginal p R y₁₀ = cylinderMarginal p R y₀₀ :=
    dependsOn_cylinderMarginal p R (hR_eq fun _ hwu _ ↦ by simp [hwu])
  have hR_11 : cylinderMarginal p R y₁₁ = cylinderMarginal p R y₀₀ :=
    dependsOn_cylinderMarginal p R (hR_eq fun _ hwu hwv ↦ by simp [hwu, hwv])
  have huR_00_01 : cylinderMarginal p ({u} ∪ R) y₀₀ = cylinderMarginal p ({u} ∪ R) y₀₁ :=
    dependsOn_cylinderMarginal p ({u} ∪ R) fun w hw ↦ hw.elim
      (fun h ↦ by subst h; dsimp only [y₀₀, y₀₁]; rw [patchConfig_of_notMem x x₀
        (Finset.mem_coe.not.mpr huB), patchConfig_of_notMem x x₀ (by simp [huv, huB])])
      (fun hwR ↦ (hR_eq (fun _ _ hzv ↦ by simp [hzv]) w hwR).symm)
  have huR_10_11 : cylinderMarginal p ({u} ∪ R) y₁₀ = cylinderMarginal p ({u} ∪ R) y₁₁ :=
    dependsOn_cylinderMarginal p ({u} ∪ R) fun w hw ↦ hw.elim
      (fun h ↦ by subst h; dsimp only [y₁₀, y₁₁]; rw [patchConfig_of_mem x x₀ (by simp),
        patchConfig_of_mem x x₀ (by simp)])
      (fun hwR ↦ hR_eq (fun _ hzu hzv ↦ by simp [hzu, hzv]) w hwR)
  have hvR_00_10 : cylinderMarginal p ({v} ∪ R) y₀₀ = cylinderMarginal p ({v} ∪ R) y₁₀ :=
    dependsOn_cylinderMarginal p ({v} ∪ R) fun w hw ↦ hw.elim
      (fun h ↦ by subst h; dsimp only [y₀₀, y₁₀]; rw [patchConfig_of_notMem x x₀
        (Finset.mem_coe.not.mpr hvB), patchConfig_of_notMem x x₀ (by simp [huv.symm, hvB])])
      (fun hwR ↦ (hR_eq (fun _ hzu _ ↦ by simp [hzu]) w hwR).symm)
  have hvR_01_11 : cylinderMarginal p ({v} ∪ R) y₀₁ = cylinderMarginal p ({v} ∪ R) y₁₁ :=
    dependsOn_cylinderMarginal p ({v} ∪ R) fun w hw ↦ hw.elim
      (fun h ↦ by subst h; dsimp only [y₀₁, y₁₁]; rw [patchConfig_of_mem x x₀ (by simp),
        patchConfig_of_mem x x₀ (by simp)])
      (fun hwR ↦ hR_eq (fun _ hzu hzv ↦ by simp [hzu, hzv]) w hwR)
  have hmR_pos : 0 < cylinderMarginal p R y₀₀ := (hpos y₀₀).trans_le
    (cylinderMarginal_univ p y₀₀ ▸ cylinderMarginal_mono_subset hp.nonneg (Set.subset_univ R) y₀₀)
  have hcross : p y₀₀ * p y₁₁ = p y₁₀ * p y₀₁ := by
    have e00 := hprod_eq y₀₀; have e01 := hprod_eq y₀₁; rw [hR_01, ← huR_00_01, hvR_01_11] at e01
    have e10 := hprod_eq y₁₀; rw [hR_10, huR_10_11, ← hvR_00_10] at e10
    have e11 := hprod_eq y₁₁; rw [hR_11] at e11
    have hmul : (p y₀₀ * p y₁₁ - p y₁₀ * p y₀₁) *
        (cylinderMarginal p R y₀₀ * cylinderMarginal p R y₀₀) = 0 := by
      calc (p y₀₀ * p y₁₁ - p y₁₀ * p y₀₁) *
              (cylinderMarginal p R y₀₀ * cylinderMarginal p R y₀₀)
          = (p y₀₀ * cylinderMarginal p R y₀₀) * (p y₁₁ * cylinderMarginal p R y₀₀) -
              (p y₁₀ * cylinderMarginal p R y₀₀) * (p y₀₁ * cylinderMarginal p R y₀₀) := by ring
        _ = 0 := by rw [e00, e11, e10, e01]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
      (mul_ne_zero hmR_pos.ne' hmR_pos.ne'))
  have hlog_cross : Real.log (p y₀₀) + Real.log (p y₁₁) = Real.log (p y₁₀) + Real.log (p y₀₁) := by
    rw [← Real.log_mul (hpos y₀₀).ne' (hpos y₁₁).ne', hcross,
      Real.log_mul (hpos y₁₀).ne' (hpos y₀₁).ne']
  have hc01 : (insert v B).card = B.card + 1 := Finset.card_insert_of_notMem hvB
  have hc10 : (insert u B).card = B.card + 1 := Finset.card_insert_of_notMem huB
  have hc11 : (insert u (insert v B)).card = B.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huB]), hc01]
  have hs00 : (insert u (insert v C'')).card - B.card = (C''.card - B.card) + 2 := by
    rw [hins_uv, hcardC]; omega
  have hs01 : (insert u (insert v C'')).card - (insert v B).card = (C''.card - B.card) + 1 := by
    rw [hins_uv, hcardC, hc01]; omega
  have hs10 : (insert u (insert v C'')).card - (insert u B).card = (C''.card - B.card) + 1 := by
    rw [hins_uv, hcardC, hc10]; omega
  have hs11 : (insert u (insert v C'')).card - (insert u (insert v B)).card =
      C''.card - B.card := by rw [hins_uv, hcardC, hc11]; omega
  change (-1 : ℝ) ^ ((insert u (insert v C'')).card - B.card) * Real.log (p y₀₀) +
      (-1 : ℝ) ^ ((insert u (insert v C'')).card - (insert v B).card) * Real.log (p y₀₁) +
      ((-1 : ℝ) ^ ((insert u (insert v C'')).card - (insert u B).card) * Real.log (p y₁₀) +
        (-1 : ℝ) ^ ((insert u (insert v C'')).card - (insert u (insert v B)).card) *
          Real.log (p y₁₁)) = 0
  rw [hs00, hs01, hs10, hs11, pow_add, pow_succ]
  have hlin : Real.log (p y₀₀) - Real.log (p y₀₁) - Real.log (p y₁₀) + Real.log (p y₁₁) = 0 := by
    linarith [hlog_cross]
  linear_combination (-1 : ℝ) ^ (C''.card - B.card) * hlin
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Finite (α v)] [Fintype (∀ v, α v)]
/-- **Pairwise Markov to positive clique factorization**: every strictly positive discrete
probability distribution satisfying the pairwise Markov property over `G` admits an explicit
positive clique factorization `ψ_C(x) = exp(canonicalMobiusPotential p x₀ C x)` over `G`. -/
theorem IsPairwiseMarkov.hasPosCliqueFactorization {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hPM : IsPairwiseMarkov G (configCondIndep hp)) (hpos : ∀ x, 0 < p x) :
    HasPosCliqueFactorization G p := by
  let x₀ : ∀ v, α v := hp.nonempty.some
  refine ⟨fun C x ↦ Real.exp (canonicalMobiusPotential p x₀ C x), fun _ _ ↦ Real.exp_pos _,
    fun C _ _ hxy ↦ congrArg Real.exp (dependsOn_canonicalMobiusPotential p x₀ C hxy),
    fun C hnot x ↦ ?_, fun x ↦ (prod_exp_canonicalMobiusPotential_eq hpos x₀ x).symm⟩
  dsimp only
  rw [canonicalMobiusPotential_eq_zero_of_not_isClique hp hpos hPM x₀ hnot x, Real.exp_zero]

/-- **Hammersley–Clifford theorem (`List.TFAE` form)**: for any strictly positive probability
distribution `p` on a finite product configuration space `∏ v, α v` and any simple graph
`G : SimpleGraph V`, positive clique factorization over `G` is equivalent to the global, local,
and pairwise undirected Markov properties of `configCondIndep hp` with respect to `G`. -/
theorem tfae_hammersley_clifford (G : SimpleGraph V) {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    List.TFAE [HasPosCliqueFactorization G p, IsGlobalMarkov G (configCondIndep hp),
      IsLocalMarkov G (configCondIndep hp), IsPairwiseMarkov G (configCondIndep hp)] := by
  tfae_have 1 → 2 := fun h ↦ h.isGlobalMarkov hp
  tfae_have 2 → 3 := IsGlobalMarkov.isLocalMarkov
  tfae_have 3 → 4 := fun h ↦ h.isPairwiseMarkov (isSemiGraphoid_configCondIndep hp)
  tfae_have 4 → 1 := fun h ↦ IsPairwiseMarkov.hasPosCliqueFactorization hp h hpos
  tfae_finish

/-- **Hammersley–Clifford equivalence (positive clique factorization and global Markov)** for
strictly positive discrete probability distributions. -/
theorem hasPosCliqueFactorization_iff_isGlobalMarkov (G : SimpleGraph V) {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    HasPosCliqueFactorization G p ↔ IsGlobalMarkov G (configCondIndep hp) :=
  ⟨fun h ↦ h.isGlobalMarkov hp, fun h ↦
    IsPairwiseMarkov.hasPosCliqueFactorization hp
      (h.isPairwiseMarkov (isSemiGraphoid_configCondIndep hp)) hpos⟩

/-- **Hammersley–Clifford equivalence (positive clique factorization and local Markov)** for
strictly positive discrete probability distributions. -/
theorem hasPosCliqueFactorization_iff_isLocalMarkov (G : SimpleGraph V) {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    HasPosCliqueFactorization G p ↔ IsLocalMarkov G (configCondIndep hp) :=
  ⟨fun h ↦ h.isLocalMarkov hp, fun h ↦
    IsPairwiseMarkov.hasPosCliqueFactorization hp
      (h.isPairwiseMarkov (isSemiGraphoid_configCondIndep hp)) hpos⟩

/-- **Hammersley–Clifford equivalence (positive clique factorization and pairwise Markov)** for
strictly positive discrete probability distributions. -/
theorem hasPosCliqueFactorization_iff_isPairwiseMarkov (G : SimpleGraph V) {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    HasPosCliqueFactorization G p ↔ IsPairwiseMarkov G (configCondIndep hp) :=
  ⟨fun h ↦ h.isPairwiseMarkov hp, fun h ↦ IsPairwiseMarkov.hasPosCliqueFactorization hp h hpos⟩
end HammersleyCliffordTheorem
/-! ### 4. Moussouris's Four-Cycle Counterexample and Nontrivial Separation Witnesses -/
section MoussourisCounterexample
private def finFourBoolEquiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
  ⟨fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2,
    fun x ↦ (x 0, x 1, x 2, x 3), fun ⟨_, _, _, _⟩ ↦ rfl,
    fun x ↦ by funext i; fin_cases i <;> rfl⟩

private lemma sum_fin_four_bool (f : (Fin 4 → Bool) → ℝ) : (∑ x : Fin 4 → Bool, f x) =
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f (finFourBoolEquiv (a, b, c, d)) :=
  (finFourBoolEquiv.sum_comp f).symm.trans <|
    (Fintype.sum_prod_type _).trans <| Finset.sum_congr rfl fun _ _ ↦
      (Fintype.sum_prod_type _).trans <| Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma cylinderMarginal_fin_four_set (p : (Fin 4 → Bool) → ℝ) (S : Set (Fin 4))
    [DecidablePred (· ∈ S)] (x : Fin 4 → Bool) : cylinderMarginal p S x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        if ((0 : Fin 4) ∈ S → a = x 0) ∧ ((1 : Fin 4) ∈ S → b = x 1) ∧
            ((2 : Fin 4) ∈ S → c = x 2) ∧ ((3 : Fin 4) ∈ S → d = x 3) then
          p (finFourBoolEquiv (a, b, c, d)) else 0 := by
  rw [cylinderMarginal_eq_sum, sum_fin_four_bool]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp [finFourBoolEquiv]

/-- **Moussouris's four-cycle probability distribution** on `Fin 4 → Bool`, assigning mass `1 / 8`
to `(0,0,0,0)`, `(1,0,0,0)`, `(1,1,0,0)`, `(1,1,1,0)`, `(1,1,1,1)`, `(0,1,1,1)`, `(0,0,1,1)`,
`(0,0,0,1)` and `0` to the other eight configurations. -/
noncomputable def moussourisDist (x : Fin 4 → Bool) : ℝ :=
  if (x 0, x 1, x 2, x 3) ∈ ({(false, false, false, false), (true, false, false, false),
      (true, true, false, false), (true, true, true, false), (true, true, true, true),
      (false, true, true, true), (false, false, true, true), (false, false, false, true)} :
      Finset (Bool × Bool × Bool × Bool)) then 1 / 8 else 0

/-- Evaluation formula for `moussourisDist` at a four-bit configuration `x`. -/
@[simp, grind =] lemma moussourisDist_apply (x : Fin 4 → Bool) : moussourisDist x =
    if (x 0, x 1, x 2, x 3) ∈ ({(false, false, false, false), (true, false, false, false),
      (true, true, false, false), (true, true, true, false), (true, true, true, true),
      (false, true, true, true), (false, false, true, true), (false, false, false, true)} :
      Finset (Bool × Bool × Bool × Bool)) then 1 / 8 else 0 := rfl

/-- `moussourisDist` is a valid probability distribution on `Fin 4 → Bool`. -/
theorem isProbDist_moussourisDist : IsProbDist moussourisDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ by rw [moussourisDist_apply]; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin_four_bool]
  simp only [Fintype.sum_bool, moussourisDist_apply, finFourBoolEquiv, Equiv.coe_fn_mk,
    Finset.mem_insert, Finset.mem_singleton]; norm_num

private lemma configCondIndep_moussourisDist_zero_two :
    configCondIndep isProbDist_moussourisDist {0} {2} {1, 3} := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_moussourisDist (by simp)]
  intro x; classical
  simp only [cylinderMarginal_fin_four_set, Fintype.sum_bool, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, moussourisDist_apply, finFourBoolEquiv,
    Equiv.coe_fn_mk, Finset.mem_insert, Finset.mem_singleton]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num

private lemma configCondIndep_moussourisDist_one_three :
    configCondIndep isProbDist_moussourisDist {1} {3} {0, 2} := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_moussourisDist (by simp)]
  intro x; classical
  simp only [cylinderMarginal_fin_four_set, Fintype.sum_bool, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, moussourisDist_apply, finFourBoolEquiv,
    Equiv.coe_fn_mk, Finset.mem_insert, Finset.mem_singleton]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num

private lemma mem_sep_of_two_step_walk {a m b : Fin 4} {S : Set (Fin 4)}
    (haS : a ∉ S) (hbS : b ∉ S) (hadj₁ : (SimpleGraph.cycleGraph 4).Adj a m)
    (hadj₂ : (SimpleGraph.cycleGraph 4).Adj m b)
    (hsep : (SimpleGraph.cycleGraph 4).SetSeparates {a} {b} S) : m ∈ S := by
  obtain ⟨v, hv, hvS⟩ := SimpleGraph.setSeparates_iff.mp hsep (Set.mem_singleton a)
    (Set.mem_singleton b) (.cons hadj₁ (.cons hadj₂ .nil))
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl; exacts [(haS hvS).elim, hvS, (hbS hvS).elim]

private lemma eq_singletons_and_pair_of_fin4 {a b c d : Fin 4} {A B S : Set (Fin 4)}
    (hall : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ S) (hd : d ∈ S)
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) :
    A = {a} ∧ B = {b} ∧ S = {c, d} := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; simp only [Set.mem_singleton_iff]; refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ ha⟩
    rcases hall i with rfl | rfl | rfl | rfl
    exacts [rfl, (Set.disjoint_left.mp hAB hi hb).elim, (Set.disjoint_left.mp hAS hi hc).elim,
      (Set.disjoint_left.mp hAS hi hd).elim]
  · ext i; simp only [Set.mem_singleton_iff]; refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ hb⟩
    rcases hall i with rfl | rfl | rfl | rfl
    exacts [(Set.disjoint_left.mp hAB ha hi).elim, rfl, (Set.disjoint_left.mp hBS hi hc).elim,
      (Set.disjoint_left.mp hBS hi hd).elim]
  · ext i; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hi ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
    rcases hall i with rfl | rfl | rfl | rfl
    exacts [(Set.disjoint_left.mp hAS ha hi).elim, (Set.disjoint_left.mp hBS hb hi).elim,
      Or.inl rfl, Or.inr rfl]

/-- **Moussouris's global Markov property on `C₄`**: despite having zeros, `moussourisDist`
satisfies the global Markov property over `SimpleGraph.cycleGraph 4`. -/
theorem isGlobalMarkov_moussourisDist :
    IsGlobalMarkov (SimpleGraph.cycleGraph 4) (configCondIndep isProbDist_moussourisDist) := by
  have hsemi := isSemiGraphoid_configCondIndep isProbDist_moussourisDist
  intro A B S hAB hAS hBS hsep
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩; · exact hsemi.trivial_left B S
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩; · exact hsemi.trivial_right A S
  have haS : a ∉ S := Set.disjoint_left.mp hAS ha
  have hbS : b ∉ S := Set.disjoint_left.mp hBS hb
  have hsep_ab : (SimpleGraph.cycleGraph 4).SetSeparates {a} {b} S :=
    (hsep.mono_left (Set.singleton_subset_iff.mpr ha)).mono_right (Set.singleton_subset_iff.mpr hb)
  have hnadj : ¬ (SimpleGraph.cycleGraph 4).Adj a b :=
    SimpleGraph.not_adj_of_separates_singleton haS hbS hsep_ab
  have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hAB ha (h ▸ hb)
  have hadj01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have hadj12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
  have hadj23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
  have hadj30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
  have hall : ∀ (x y z w i : Fin 4),
      (x = 0 ∧ y = 2 ∧ z = 1 ∧ w = 3) ∨ (x = 2 ∧ y = 0 ∧ z = 1 ∧ w = 3) ∨
      (x = 1 ∧ y = 3 ∧ z = 0 ∧ w = 2) ∨ (x = 3 ∧ y = 1 ∧ z = 0 ∧ w = 2) →
      i = x ∨ i = y ∨ i = z ∨ i = w := by
    rintro x y z w i (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> (fin_cases i <;> decide)
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact (hnadj hadj01).elim
  · obtain ⟨rfl, rfl, rfl⟩ := eq_singletons_and_pair_of_fin4
      (fun i ↦ hall _ _ _ _ i (.inl ⟨rfl, rfl, rfl, rfl⟩)) ha hb
      (mem_sep_of_two_step_walk haS hbS hadj01 hadj12 hsep_ab)
      (mem_sep_of_two_step_walk haS hbS hadj30.symm hadj23.symm hsep_ab) hAB hAS hBS
    exact configCondIndep_moussourisDist_zero_two
  · exact (hnadj hadj30.symm).elim
  · exact (hnadj hadj01.symm).elim
  · exact (hab rfl).elim
  · exact (hnadj hadj12).elim
  · obtain ⟨rfl, rfl, rfl⟩ := eq_singletons_and_pair_of_fin4
      (fun i ↦ hall _ _ _ _ i (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))) ha hb
      (mem_sep_of_two_step_walk haS hbS hadj01.symm hadj30.symm hsep_ab)
      (mem_sep_of_two_step_walk haS hbS hadj12 hadj23 hsep_ab) hAB hAS hBS
    exact configCondIndep_moussourisDist_one_three
  · obtain ⟨rfl, rfl, rfl⟩ := eq_singletons_and_pair_of_fin4
      (fun i ↦ hall _ _ _ _ i (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))) ha hb
      (mem_sep_of_two_step_walk haS hbS hadj12.symm hadj01.symm hsep_ab)
      (mem_sep_of_two_step_walk haS hbS hadj23 hadj30 hsep_ab) hAB hAS hBS
    exact hsemi.symm configCondIndep_moussourisDist_zero_two
  · exact (hnadj hadj12.symm).elim
  · exact (hab rfl).elim
  · exact (hnadj hadj23).elim
  · exact (hnadj hadj30).elim
  · obtain ⟨rfl, rfl, rfl⟩ := eq_singletons_and_pair_of_fin4
      (fun i ↦ hall _ _ _ _ i (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)))) ha hb
      (mem_sep_of_two_step_walk haS hbS hadj30 hadj01 hsep_ab)
      (mem_sep_of_two_step_walk haS hbS hadj23.symm hadj12.symm hsep_ab) hAB hAS hBS
    exact hsemi.symm configCondIndep_moussourisDist_one_three
  · exact (hnadj hadj23.symm).elim
  · exact (hab rfl).elim

/-- `moussourisDist` satisfies the local Markov property over `SimpleGraph.cycleGraph 4`. -/
theorem isLocalMarkov_moussourisDist :
    IsLocalMarkov (SimpleGraph.cycleGraph 4) (configCondIndep isProbDist_moussourisDist) :=
  isGlobalMarkov_moussourisDist.isLocalMarkov

/-- `moussourisDist` satisfies the pairwise Markov property over `SimpleGraph.cycleGraph 4`. -/
theorem isPairwiseMarkov_moussourisDist :
    IsPairwiseMarkov (SimpleGraph.cycleGraph 4) (configCondIndep isProbDist_moussourisDist) :=
  isGlobalMarkov_moussourisDist.isPairwiseMarkov
    (isSemiGraphoid_configCondIndep isProbDist_moussourisDist)

/-- **Moussouris's counterexample to Hammersley–Clifford without strict positivity**:
`moussourisDist` admits no nonnegative clique factorization over `SimpleGraph.cycleGraph 4`. -/
theorem not_hasNonnegCliqueFactorization_moussourisDist :
    ¬ HasNonnegCliqueFactorization (SimpleGraph.cycleGraph 4) moussourisDist := by
  rintro ⟨ψ, hnn, hdep, hcl, hprod⟩
  let z : Fin 4 → Bool := finFourBoolEquiv (false, true, true, false)
  let w₁ : Fin 4 → Bool := finFourBoolEquiv (false, true, true, true)
  let w₂ : Fin 4 → Bool := finFourBoolEquiv (true, true, true, false)
  let w₃ : Fin 4 → Bool := finFourBoolEquiv (false, false, false, false)
  have hz_zero : moussourisDist z = 0 := by simp [z, finFourBoolEquiv, moussourisDist_apply]
  have hw₁_pos : 0 < moussourisDist w₁ := by simp [w₁, finFourBoolEquiv]
  have hw₂_pos : 0 < moussourisDist w₂ := by simp [w₂, finFourBoolEquiv]
  have hw₃_pos : 0 < moussourisDist w₃ := by simp [w₃, finFourBoolEquiv]
  have hfac_pos : ∀ {w : Fin 4 → Bool}, 0 < moussourisDist w → ∀ Q : Finset (Fin 4),
      0 < ψ Q w := fun hw Q ↦ lt_of_le_of_ne (hnn Q _) fun h0 ↦ hw.ne' <|
    (hprod _).trans (Finset.prod_eq_zero (Finset.mem_powerset.mpr (Finset.subset_univ Q)) h0.symm)
  have hzQ_pos : ∀ Q : Finset (Fin 4), 0 < ψ Q z := by
    intro Q
    by_cases hQ : (SimpleGraph.cycleGraph 4).IsClique (Q : Set (Fin 4))
    · have hn02 : ¬ ((0 : Fin 4) ∈ Q ∧ (2 : Fin 4) ∈ Q) := fun ⟨h0, h2⟩ ↦
        absurd (hQ (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr h2) (by decide)) (by decide)
      have hn13 : ¬ ((1 : Fin 4) ∈ Q ∧ (3 : Fin 4) ∈ Q) := fun ⟨h1, h3⟩ ↦
        absurd (hQ (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h3) (by decide)) (by decide)
      rcases not_and_or.mp hn02 with h0_out | h2_out <;>
        rcases not_and_or.mp hn13 with h1_out | h3_out
      · rw [hdep Q (y := w₂) fun v hv ↦ by
          fin_cases v <;> [exact (h0_out (Finset.mem_coe.mp hv)).elim;
            exact (h1_out (Finset.mem_coe.mp hv)).elim; rfl; rfl]]; exact hfac_pos hw₂_pos Q
      · rw [hdep Q (y := w₁) fun v hv ↦ by
          fin_cases v <;> [exact (h0_out (Finset.mem_coe.mp hv)).elim; rfl; rfl;
            exact (h3_out (Finset.mem_coe.mp hv)).elim]]; exact hfac_pos hw₁_pos Q
      · rw [hdep Q (y := w₃) fun v hv ↦ by
          fin_cases v <;> [rfl; exact (h1_out (Finset.mem_coe.mp hv)).elim;
            exact (h2_out (Finset.mem_coe.mp hv)).elim; rfl]]; exact hfac_pos hw₃_pos Q
      · rw [hdep Q (y := w₁) fun v hv ↦ by
          fin_cases v <;> [rfl; rfl; exact (h2_out (Finset.mem_coe.mp hv)).elim;
            exact (h3_out (Finset.mem_coe.mp hv)).elim]]; exact hfac_pos hw₁_pos Q
    · rw [hcl Q hQ z]; exact zero_lt_one
  have hz_pos : 0 < moussourisDist z := (hprod z).symm ▸ Finset.prod_pos fun Q _ ↦ hzQ_pos Q
  linarith

/-- `moussourisDist` admits no positive clique factorization over `SimpleGraph.cycleGraph 4`. -/
theorem not_hasPosCliqueFactorization_moussourisDist :
    ¬ HasPosCliqueFactorization (SimpleGraph.cycleGraph 4) moussourisDist :=
  fun h ↦ not_hasNonnegCliqueFactorization_moussourisDist h.hasNonnegCliqueFactorization
end MoussourisCounterexample
section NontrivialWitnesses
/-- `noisyXorTripleDist 0` admits a positive clique factorization over `diagTripleGraph`. -/
theorem hasPosCliqueFactorization_noisyXorTripleDist_zero :
    HasPosCliqueFactorization diagTripleGraph (noisyXorTripleDist 0) :=
  (hasPosCliqueFactorization_iff_isGlobalMarkov diagTripleGraph
    (isProbDist_noisyXorTripleDist (ε := 0) (by norm_num))
    (noisyXorTripleDist_pos (by norm_num))).mpr
    (isGlobalMarkov_noisyXorTripleDist_zero diagTripleGraph)

/-- For `0 < |ε| < 1`, `noisyXorTripleDist ε` admits no nonnegative clique factorization over
`diagTripleGraph`. -/
theorem not_hasNonnegCliqueFactorization_noisyXorTripleDist {ε : ℝ} (hε : |ε| < 1) (hne : ε ≠ 0) :
    ¬ HasNonnegCliqueFactorization diagTripleGraph (noisyXorTripleDist ε) :=
  fun hfac ↦ not_isPairwiseMarkov_noisyXorTripleDist hε hne
    (hfac.isPairwiseMarkov (isProbDist_noisyXorTripleDist hε.le))

/-- On `diagTripleGraph`, the Dirac point mass at `fun _ ↦ false` admits a nonnegative clique
factorization via singleton factors, yet fails `HasPosCliqueFactorization`. -/
theorem hasNonnegCliqueFactorization_ite_false_diagTripleGraph :
    HasNonnegCliqueFactorization diagTripleGraph
      (fun x : Fin 3 → Bool ↦ if x = (fun _ ↦ false) then (1 : ℝ) else 0) := by
  refine HasNonnegCliqueFactorization.of_prod_cliques (ι := Fin 3)
    (fun v ↦ {v}) (fun v x ↦ if x v = false then 1 else 0)
    (fun _ _ ↦ by split_ifs <;> norm_num) (fun v _ _ hxy ↦ by simp [hxy v (by simp)])
    (fun _ ↦ by simp) fun x ↦ ?_
  rw [Fin.prod_univ_three]
  by_cases h0 : x 0 = false <;> by_cases h1 : x 1 = false <;> by_cases h2 : x 2 = false
  · have hx : x = fun _ ↦ false := by funext i; fin_cases i <;> assumption
    simp [hx]
  all_goals
    have hne : x ≠ fun _ ↦ false := fun h ↦ by
      have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2; tauto
    simp [hne, h0, h1, h2]

/-- The Dirac point mass at `fun _ ↦ false` fails `HasPosCliqueFactorization` on
`diagTripleGraph`. -/
theorem not_hasPosCliqueFactorization_ite_false_diagTripleGraph :
    ¬ HasPosCliqueFactorization diagTripleGraph
      (fun x : Fin 3 → Bool ↦ if x = (fun _ ↦ false) then (1 : ℝ) else 0) := by
  intro hpos; have h := hpos.pos (fun _ ↦ true)
  have hne : (fun _ : Fin 3 ↦ true) ≠ (fun _ ↦ false) := fun heq ↦ by simpa using congrFun heq 0
  simp [hne] at h

/-- Positive and negative witnesses for `IsVacuumPotentialFamily` on `Fin 3 → Bool`. -/
theorem exists_nontrivial_isVacuumPotentialFamily :
    (∃ φ : Finset (Fin 3) → (Fin 3 → Bool) → ℝ,
      IsVacuumPotentialFamily (fun _ ↦ false) φ ∧ ∃ C x, φ C x ≠ 0) ∧
    (∃ φ : Finset (Fin 3) → (Fin 3 → Bool) → ℝ,
      ¬ IsVacuumPotentialFamily (fun _ ↦ false) φ) := by
  refine ⟨⟨canonicalMobiusPotential (noisyXorTripleDist 0) (fun _ ↦ false),
    isVacuumPotentialFamily_canonicalMobiusPotential _ _, ∅, fun _ ↦ false, ?_⟩,
    ⟨fun C _ ↦ if C.Nonempty then 1 else 0, fun hvac ↦ ?_⟩⟩
  · rw [canonicalMobiusPotential_empty (noisyXorTripleDist_pos (by norm_num) _),
      noisyXorTripleDist_apply, boolParitySign_apply]
    exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  · have h0 := hvac.eq_zero_of_mem (C := {0}) (x := fun _ ↦ false) (Finset.mem_singleton_self 0) rfl
    simp at h0

/-- Comprehensive non-vacuity and strict-separation witnesses on nontrivial carriers (`Fin 3 → Bool`
over `diagTripleGraph` and `Fin 4 → Bool` over `SimpleGraph.cycleGraph 4`). -/
theorem exists_nontrivial_hammersleyClifford_witnesses :
    (∃ (G : SimpleGraph (Fin 3)), G ≠ ⊥ ∧ G ≠ ⊤ ∧
      (∃ (p : (Fin 3 → Bool) → ℝ), IsProbDist p ∧ HasPosCliqueFactorization G p) ∧
      (∃ (p : (Fin 3 → Bool) → ℝ), IsProbDist p ∧
        HasNonnegCliqueFactorization G p ∧ ¬ HasPosCliqueFactorization G p) ∧
      (∃ (p : (Fin 3 → Bool) → ℝ), IsProbDist p ∧ (∀ x, 0 < p x) ∧
        ¬ HasNonnegCliqueFactorization G p)) ∧
    (∃ (G : SimpleGraph (Fin 4)), G ≠ ⊥ ∧ G ≠ ⊤ ∧
      ∃ (p : (Fin 4 → Bool) → ℝ) (hp : IsProbDist p),
        IsGlobalMarkov G (configCondIndep hp) ∧ ¬ HasNonnegCliqueFactorization G p) := by
  obtain ⟨h3_bot, h3_top⟩ := diagTripleGraph_ne_bot_and_ne_top
  have hc4_bot : SimpleGraph.cycleGraph 4 ≠ ⊥ := by
    intro h; have hadj : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hc4_top : SimpleGraph.cycleGraph 4 ≠ ⊤ := by
    rw [ne_eq, SimpleGraph.cycleGraph_eq_top_iff]; omega
  exact ⟨⟨diagTripleGraph, h3_bot, h3_top,
    ⟨noisyXorTripleDist 0, isProbDist_noisyXorTripleDist (by norm_num),
      hasPosCliqueFactorization_noisyXorTripleDist_zero⟩,
    ⟨fun x ↦ if x = (fun _ ↦ false) then 1 else 0, isProbDist_ite_eq (fun _ ↦ false),
      hasNonnegCliqueFactorization_ite_false_diagTripleGraph,
      not_hasPosCliqueFactorization_ite_false_diagTripleGraph⟩,
    ⟨noisyXorTripleDist (1 / 2), isProbDist_noisyXorTripleDist (by norm_num),
      noisyXorTripleDist_pos (by norm_num),
      not_hasNonnegCliqueFactorization_noisyXorTripleDist (by norm_num) (by norm_num)⟩⟩,
    ⟨SimpleGraph.cycleGraph 4, hc4_bot, hc4_top, moussourisDist, isProbDist_moussourisDist,
      isGlobalMarkov_moussourisDist, not_hasNonnegCliqueFactorization_moussourisDist⟩⟩
end NontrivialWitnesses
end ProbabilityTheory
