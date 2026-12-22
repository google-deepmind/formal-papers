module

public import PaperLib.Analysis.UnconditionalBasisRigidity.ClassicalTriad
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed
public import PaperLib.Analysis.UnconditionalBasisRigidity.Tsirelson

import PaperLib.Analysis.Normed.TsirelsonOne.UniqueBasis
import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonUniqueBasis

/-!
# Singer Subsymmetry, Reflexive Duality, Scalar-Field Descent, and BCLT Rigidity on Tsirelson Spaces

This module develops four interconnected layers of unconditional basis rigidity on reflexive Banach
spaces and the Figiel–Johnson Tsirelson spaces $\mathcal{T}$ (`TsirelsonSpace 𝕜`),
$\mathcal{T}^{(p)}$ (`TsirelsonConvexified 𝕜 p`), and $\mathcal{T}_*^{(s)}$ (`TsirelsonDual 𝕜 s`):

1. **Singer's subsymmetry theorem and reflexive duality transfer (under standard Lean axioms)**:
   `NormedSpace.IsSubsymmetricSeq`, `NormedSpace.HasUniqueUnconditionalBasis.isSubsymmetricSeq`
   (every normalized unconditional basis of a Banach space with permutation-free uniqueness is
   subsymmetric), `UnconditionalSchauderBasis.dualOfReflexive`, and the three reflexive duality
   biconditionals `NormedSpace.hasUniqueUnconditionalBasis_strongDual_iff`,
   `NormedSpace.hasPermutativelyUniqueUnconditionalBasis_strongDual_iff`, and
   `NormedSpace.hasUTAPQuasiUnconditionalBasis_strongDual_iff`.
2. **Real–imaginary decomposition and scalar-field descent on $\mathcal{T}^{(p)}$ (in Lean with
   standard axioms)**:
   `TsirelsonConvexified.ofRealLI`, `TsirelsonConvexified.reCLM`, `TsirelsonConvexified.imCLM`,
   `TsirelsonConvexified.complexifyDual`, `TsirelsonConvexified.complexifyBasis`, and downward
   transfer of permutative and UTAP uniqueness from $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
   to $\mathbb{R}$.
3. **Sharpness counterexamples, non-classicality, and base-case witnesses (in Lean with standard
   axioms)**:
   unconditional failure of permutation-free uniqueness on $\mathcal{T}^{(p)}$, $\mathcal{T}$,
   $\mathcal{T}^*$, and $\mathcal{T}_*^{(s)}$, topological non-isomorphism of $\mathcal{T}^{(p)}$
   with $\ell^2$, $\ell^1$, and $c_0$, unimodular diagonal-permutation base cases, and normalized
   unconditional basis existence witnesses.
4. **Bourgain–Casazza–Lindenstrauss–Tzafriri (BCLT) rigidity theorems and corollaries**:
   the two proved canonical pillars `TsirelsonSpace.bclt_hasPermutativelyUniqueUnconditionalBasis`
   and `TsirelsonConvexified.bclt_two_hasPermutativelyUniqueUnconditionalBasis` together with
   their consequences for UTAP uniqueness, dual Tsirelson spaces $\mathcal{T}^*$,
   $\mathcal{T}_*^{(\infty)}$, $(\mathcal{T}^{(2)})^*$, and $\mathcal{T}_*^{(2)}$, and
   canonical-basis characterizations.

## Main declarations

- `NormedSpace.IsSubsymmetricSeq`, `NormedSpace.isSubsymmetricSeq_iff`,
  `NormedSpace.HasUniqueUnconditionalBasis.isSubsymmetricSeq`
- `UnconditionalSchauderBasis.dualOfReflexive`,
  `UnconditionalSchauderBasis.isSeminormalized_dualOfReflexive`,
  `UnconditionalSchauderBasis.isEquivalent_dualOfReflexive_iff`,
  `UnconditionalSchauderBasis.isPermutativelyEquivalent_dualOfReflexive_iff`,
  `NormedSpace.hasUniqueUnconditionalBasis_strongDual_iff`,
  `NormedSpace.hasPermutativelyUniqueUnconditionalBasis_strongDual_iff`,
  `NormedSpace.hasUTAPQuasiUnconditionalBasis_strongDual_iff`
- `TsirelsonConvexified.ofRealLI`, `TsirelsonConvexified.reCLM`, `TsirelsonConvexified.imCLM`,
  `TsirelsonConvexified.ofRealLI_reCLM_add_imCLM`, `TsirelsonConvexified.complexifyDual`,
  `TsirelsonConvexified.complexifyBasis`, `TsirelsonConvexified.isQuasiEquivalentSeq_ofRealLI_iff`,
  `TsirelsonConvexified.isEquivalent_complexifyBasis_iff`,
  `TsirelsonConvexified.hasPermutativelyUniqueUnconditionalBasis_real_of_rclike`,
  `TsirelsonConvexified.hasUTAPQuasiUnconditionalBasis_real_of_rclike`,
  `TsirelsonSpace.hasPermutativelyUniqueUnconditionalBasis_real_of_rclike`,
  `TsirelsonSpace.hasUTAPQuasiUnconditionalBasis_real_of_rclike`
- `TsirelsonConvexified.not_hasUniqueUnconditionalBasis`,
  `TsirelsonSpace.not_hasUniqueUnconditionalBasis`,
  `TsirelsonSpace.not_hasUniqueUnconditionalBasis_strongDual`,
  `TsirelsonDual.not_hasUniqueUnconditionalBasis`,
  `TsirelsonConvexified.isEmpty_continuousLinearEquiv_lp_two`,
  `TsirelsonConvexified.isEmpty_continuousLinearEquiv_lp_one`,
  `TsirelsonConvexified.isEmpty_continuousLinearEquiv_zeroAtInfty`,
  `TsirelsonSpace.isEmpty_continuousLinearEquiv_strongDual_lp_two`,
  `TsirelsonSpace.isEmpty_continuousLinearEquiv_strongDual_lp_one`,
  `TsirelsonSpace.isEmpty_continuousLinearEquiv_strongDual_zeroAtInfty`,
  `TsirelsonDual.isEmpty_continuousLinearEquiv_lp_two`,
  `TsirelsonDual.isEmpty_continuousLinearEquiv_lp_one`,
  `TsirelsonDual.isEmpty_continuousLinearEquiv_zeroAtInfty`,
  `TsirelsonConvexified.isPermutativelyEquivalent_unconditionalBasis_reindex_scale`,
  `TsirelsonSpace.nonempty_normalized_unconditionalBasis`,
  `TsirelsonConvexified.nonempty_normalized_unconditionalBasis_two`,
  `TsirelsonDual.nonempty_normalized_unconditionalBasis_top`,
  `TsirelsonDual.nonempty_normalized_unconditionalBasis_two`
- `TsirelsonSpace.bclt_hasPermutativelyUniqueUnconditionalBasis`,
  `TsirelsonConvexified.bclt_two_hasPermutativelyUniqueUnconditionalBasis`, and their consequences
  for UTAP, strong duals, $\mathcal{T}_*^{(\infty)}$, $\mathcal{T}_*^{(2)}$, and canonical basis
  equivalences.
-/

public section

open Finset Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### Part 1 (under standard Lean axioms): Singer's Subsymmetry Theorem & Reflexive Duality
Transfer -/

namespace NormedSpace

section Subsymmetry

/-- A sequence `u : ℕ → X` is **subsymmetric** over `𝕜` if it is quasi-equivalent to every
strictly increasing subsequence `u ∘ φ`. -/
def IsSubsymmetricSeq (𝕜 : Type*) [NontriviallyNormedField 𝕜] {X : Type*}
    [AddCommGroup X] [Module 𝕜 X] [Norm X] (u : ℕ → X) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → IsQuasiEquivalentSeq 𝕜 u (u ∘ φ)

@[simp, grind =]
theorem isSubsymmetricSeq_iff (𝕜 : Type*) [NontriviallyNormedField 𝕜] {X : Type*}
    [AddCommGroup X] [Module 𝕜 X] [Norm X] {u : ℕ → X} :
    IsSubsymmetricSeq 𝕜 u ↔ ∀ φ : ℕ → ℕ, StrictMono φ → IsQuasiEquivalentSeq 𝕜 u (u ∘ φ) :=
  Iff.rfl

private lemma exists_equiv_even_eq_of_infinite_compl {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hcompl_inf : (Set.range ψ)ᶜ.Infinite) :
    ∃ π : ℕ ≃ ℕ, ∀ k : ℕ, π (2 * k) = ψ k := by
  classical
  have : Infinite ↑(Set.range ψ)ᶜ := hcompl_inf.to_subtype
  let eOdd : ℕ ≃ ↑(Set.range ψ)ᶜ := (Nat.Subtype.orderIsoOfNat (Set.range ψ)ᶜ).toEquiv
  let toFun : ℕ → ℕ := fun m ↦ if m % 2 = 0 then ψ (m / 2) else (eOdd (m / 2)).val
  have hbij : Function.Bijective toFun := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · dsimp only [toFun] at hab
      by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
      · rw [ite_eq_left ha, ite_eq_left hb] at hab; have hdiv := hψ.injective hab; omega
      · rw [ite_eq_left ha, ite_eq_right hb] at hab
        exact False.elim ((eOdd (b / 2)).property ⟨a / 2, hab⟩)
      · rw [ite_eq_right ha, ite_eq_left hb] at hab
        exact False.elim ((eOdd (a / 2)).property ⟨b / 2, hab.symm⟩)
      · rw [ite_eq_right ha, ite_eq_right hb] at hab
        have hdiv := eOdd.injective (Subtype.ext hab); omega
    · by_cases hy : y ∈ Set.range ψ
      · obtain ⟨k, rfl⟩ := hy; exact ⟨2 * k, by simp [toFun]⟩
      · obtain ⟨k, hk⟩ := eOdd.surjective ⟨y, hy⟩
        have hdiv : (2 * k + 1) / 2 = k := by omega
        exact ⟨2 * k + 1, by simp [toFun, hdiv, congrArg Subtype.val hk]⟩
  exact ⟨Equiv.ofBijective toFun hbij, fun k ↦ by simp [toFun]⟩

private lemma norm_sum_comp_subseq_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {β δ : ℕ → ℕ}
    (hβ : Injective β) (hδ : Injective δ) {μ σ : Finset ℕ} (hμ : ∀ k ∈ μ, δ k ∈ σ)
    (a : ℕ → 𝕜) :
    ‖∑ k ∈ μ, a (δ k) • b (β (δ k))‖ ≤
      (b.nnNormProjBound : ℝ) * ‖∑ n ∈ σ, a n • b (β n)‖ := by
  classical
  let y : X := ∑ n ∈ σ, a n • b (β n)
  let τ : Finset ℕ := μ.image (fun k ↦ β (δ k))
  have hrew : (∑ k ∈ μ, a (δ k) • b (β (δ k))) = b.proj τ y := by
    rw [GeneralSchauderBasis.proj_apply,
      Finset.sum_image (g := fun k ↦ β (δ k)) fun _ _ _ _ h ↦ hδ (hβ h)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have heval : b.coord (β (δ k)) y = a (δ k) := by
      dsimp only [y]; rw [map_sum, Finset.sum_eq_single (δ k)]
      · simp [b.ortho]
      · intro m _ hm; simp [b.ortho, (hβ.ne hm).symm]
      · intro hnot; exact False.elim (hnot (hμ k hk))
    rw [heval]
  rw [hrew]
  exact ((b.proj τ).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound τ) (norm_nonneg y))

private lemma isQuasiDominatedBy_of_even_odd {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {α β : ℕ → ℕ} (hβ : StrictMono β)
    (h0 : IsQuasiDominatedBy 𝕜 (b ∘ fun k ↦ α (2 * k)) (b ∘ fun k ↦ β (2 * k)))
    (h1 : IsQuasiDominatedBy 𝕜 (b ∘ fun k ↦ α (2 * k + 1)) (b ∘ fun k ↦ β (2 * k + 1))) :
    IsQuasiDominatedBy 𝕜 (b ∘ α) (b ∘ β) := by
  classical
  rw [isQuasiDominatedBy_iff] at h0 h1 ⊢
  obtain ⟨C₀, hC₀, hdom₀⟩ := h0
  obtain ⟨C₁, hC₁, hdom₁⟩ := h1
  let K : ℝ := (b.nnNormProjBound : ℝ)
  have hK : 0 < K :=
    lt_of_lt_of_le zero_lt_one ((b.one_le_norm_coord_mul_norm 0).trans
      (b.norm_coord_mul_norm_le_nnnormProjBound 0))
  refine ⟨(C₀ + C₁) * K, mul_pos (add_pos hC₀ hC₁) hK, fun σ a ↦ ?_⟩
  let y : X := ∑ n ∈ σ, a n • b (β n)
  let σ₀ : Finset ℕ := (σ.filter (fun n ↦ n % 2 = 0)).image (fun n ↦ n / 2)
  let σ₁ : Finset ℕ := (σ.filter (fun n ↦ n % 2 = 1)).image (fun n ↦ n / 2)
  have hsplit : (∑ n ∈ σ, a n • b (α n)) =
      (∑ k ∈ σ₀, a (2 * k) • b (α (2 * k))) +
        ∑ k ∈ σ₁, a (2 * k + 1) • b (α (2 * k + 1)) := by
    rw [← sum_filter_add_sum_filter_not σ (fun n ↦ n % 2 = 0)]
    congr 1
    · rw [sum_image]
      · refine sum_congr rfl fun n hn ↦ ?_
        have := (mem_filter.mp hn).2; rw [show 2 * (n / 2) = n by omega]
      · intro m₁ hm₁ m₂ hm₂ hdiv
        have h1' := (mem_filter.mp (Finset.mem_coe.mp hm₁)).2
        have h2' := (mem_filter.mp (Finset.mem_coe.mp hm₂)).2
        dsimp only at hdiv; omega
    · have hfilt : σ.filter (fun n ↦ ¬ n % 2 = 0) = σ.filter (fun n ↦ n % 2 = 1) :=
        filter_congr fun n _ ↦ by omega
      rw [hfilt, sum_image]
      · refine sum_congr rfl fun n hn ↦ ?_
        have := (mem_filter.mp hn).2; rw [show 2 * (n / 2) + 1 = n by omega]
      · intro m₁ hm₁ m₂ hm₂ hdiv
        have h1' := (mem_filter.mp (Finset.mem_coe.mp hm₁)).2
        have h2' := (mem_filter.mp (Finset.mem_coe.mp hm₂)).2
        dsimp only at hdiv; omega
  have hproj₀ : ‖∑ k ∈ σ₀, a (2 * k) • b (β (2 * k))‖ ≤ K * ‖y‖ :=
    norm_sum_comp_subseq_le b hβ.injective (fun _ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
        obtain ⟨hnσ, hmod⟩ := mem_filter.mp hn
        rwa [show 2 * (n / 2) = n by omega]) a
  have hproj₁ : ‖∑ k ∈ σ₁, a (2 * k + 1) • b (β (2 * k + 1))‖ ≤ K * ‖y‖ :=
    norm_sum_comp_subseq_le b hβ.injective (fun _ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
        obtain ⟨hnσ, hmod⟩ := mem_filter.mp hn
        rwa [show 2 * (n / 2) + 1 = n by omega]) a
  change ‖∑ n ∈ σ, a n • b (α n)‖ ≤ (C₀ + C₁) * K * ‖y‖
  rw [hsplit]
  have hb₀ : ‖∑ k ∈ σ₀, a (2 * k) • b (α (2 * k))‖ ≤ C₀ * (K * ‖y‖) :=
    (hdom₀ σ₀ (fun k ↦ a (2 * k))).trans (mul_le_mul_of_nonneg_left hproj₀ hC₀.le)
  have hb₁ : ‖∑ k ∈ σ₁, a (2 * k + 1) • b (α (2 * k + 1))‖ ≤ C₁ * (K * ‖y‖) :=
    (hdom₁ σ₁ (fun k ↦ a (2 * k + 1))).trans (mul_le_mul_of_nonneg_left hproj₁ hC₁.le)
  calc ‖(∑ k ∈ σ₀, a (2 * k) • b (α (2 * k))) + ∑ k ∈ σ₁, a (2 * k + 1) • b (α (2 * k + 1))‖
      ≤ ‖∑ k ∈ σ₀, a (2 * k) • b (α (2 * k))‖ +
          ‖∑ k ∈ σ₁, a (2 * k + 1) • b (α (2 * k + 1))‖ := norm_add_le _ _
    _ ≤ C₀ * (K * ‖y‖) + C₁ * (K * ‖y‖) := add_le_add hb₀ hb₁
    _ = (C₀ + C₁) * K * ‖y‖ := by ring

private lemma isQuasiEquivalentSeq_even_of_infinite_compl {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (huniq : HasUniqueUnconditionalBasis ℕ 𝕜 X) {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsNormalized) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hcompl_inf : (Set.range ψ)ᶜ.Infinite) :
    IsQuasiEquivalentSeq 𝕜 (b ∘ fun k ↦ 2 * k) (b ∘ ψ) := by
  obtain ⟨π, hπ⟩ := exists_equiv_even_eq_of_infinite_compl hψ hcompl_inf
  have hperm : IsQuasiEquivalentSeq 𝕜 b (b ∘ π) := by
    have heq : b.IsEquivalent (b.reindex π.symm) :=
      hasUniqueUnconditionalBasis_def.mp huniq b (b.reindex π.symm) hb
        (UnconditionalSchauderBasis.IsNormalized.reindex hb π.symm)
    simpa [UnconditionalSchauderBasis.coe_reindex] using
      (b.isEquivalent_iff_isQuasiEquivalentSeq (b.reindex π.symm)).mp heq
  have hev_inj : Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
  have hcomp : (⇑b ∘ π) ∘ (fun k ↦ 2 * k) = ⇑b ∘ ψ := by
    ext k; simp [Function.comp_apply, hπ k]
  simpa only [hcomp] using hperm.comp_injective hev_inj

/-- **Singer's Subsymmetry Theorem.** In any Banach space `X` over a nontrivially normed field `𝕜`
satisfying `HasUniqueUnconditionalBasis ℕ 𝕜 X`, every normalized unconditional Schauder basis `b`
of `X` is subsymmetric (`IsSubsymmetricSeq 𝕜 b`). -/
theorem HasUniqueUnconditionalBasis.isSubsymmetricSeq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (huniq : HasUniqueUnconditionalBasis ℕ 𝕜 X) {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsNormalized) : IsSubsymmetricSeq 𝕜 b := by
  intro φ hφ
  let δ₀ : ℕ → ℕ := fun k ↦ 2 * k
  let δ₁ : ℕ → ℕ := fun k ↦ 2 * k + 1
  let ψ₀ : ℕ → ℕ := fun k ↦ φ (2 * k)
  let ψ₁ : ℕ → ℕ := fun k ↦ φ (2 * k + 1)
  have hδ₀ : StrictMono δ₀ := fun _ _ hab ↦ by dsimp only [δ₀]; omega
  have hδ₁ : StrictMono δ₁ := fun _ _ hab ↦ by dsimp only [δ₁]; omega
  have hψ₀ : StrictMono ψ₀ := hφ.comp hδ₀
  have hψ₁ : StrictMono ψ₁ := hφ.comp hδ₁
  have hcompl_δ₁ : (Set.range δ₁)ᶜ.Infinite :=
    Set.infinite_of_injective_forall_mem hδ₀.injective fun k ⟨m, hm⟩ ↦ by
      dsimp only [δ₀, δ₁] at hm; omega
  have hcompl_ψ₀ : (Set.range ψ₀)ᶜ.Infinite :=
    Set.infinite_of_injective_forall_mem hψ₁.injective fun k ⟨m, hm⟩ ↦ by
      have := hφ.injective hm; omega
  have hcompl_ψ₁ : (Set.range ψ₁)ᶜ.Infinite :=
    Set.infinite_of_injective_forall_mem hψ₀.injective fun k ⟨m, hm⟩ ↦ by
      have := hφ.injective hm; omega
  have heq₀ : IsQuasiEquivalentSeq 𝕜 (b ∘ δ₀) (b ∘ ψ₀) :=
    isQuasiEquivalentSeq_even_of_infinite_compl huniq hb hψ₀ hcompl_ψ₀
  have heq₁ : IsQuasiEquivalentSeq 𝕜 (b ∘ δ₁) (b ∘ ψ₁) :=
    (isQuasiEquivalentSeq_even_of_infinite_compl huniq hb hδ₁ hcompl_δ₁).symm.trans
      (isQuasiEquivalentSeq_even_of_infinite_compl huniq hb hψ₁ hcompl_ψ₁)
  rw [isQuasiEquivalentSeq_iff] at heq₀ heq₁ ⊢
  exact ⟨isQuasiDominatedBy_of_even_odd b (α := id) (β := φ) hφ heq₀.1 heq₁.1,
    isQuasiDominatedBy_of_even_odd b (α := φ) (β := id) strictMono_id heq₀.2 heq₁.2⟩

end Subsymmetry

end NormedSpace

section ReflexiveDuality

namespace UnconditionalSchauderBasis

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_finset_comp_proj_eq_of_mem_span (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {g : StrongDual 𝕜 X} (hg : g ∈ Submodule.span 𝕜 (Set.range b.coord)) :
    ∃ A₀ : Finset ℕ, ∀ A : Finset ℕ, A₀ ⊆ A → g.comp (b.proj A) = g := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    refine ⟨{i}, fun A hA ↦ ?_⟩
    ext x
    simp [GeneralSchauderBasis.proj_apply, b.coord_sum _ (Finset.singleton_subset_iff.mp hA)]
  | zero => exact ⟨∅, fun _ _ ↦ by ext x; simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨A₁, hA₁⟩ := h₁; obtain ⟨A₂, hA₂⟩ := h₂
    refine ⟨A₁ ∪ A₂, fun A hA ↦ ?_⟩
    ext x
    have hf₁ := DFunLike.congr_fun (hA₁ A (Finset.subset_union_left.trans hA)) x
    have hf₂ := DFunLike.congr_fun (hA₂ A (Finset.subset_union_right.trans hA)) x
    simpa [ContinuousLinearMap.comp_apply] using congrArg₂ (· + ·) hf₁ hf₂
  | smul c f _ hf =>
    obtain ⟨A₀, hA₀⟩ := hf
    refine ⟨A₀, fun A hA ↦ ?_⟩
    ext x
    have hfx := DFunLike.congr_fun (hA₀ A hA) x
    simpa [ContinuousLinearMap.comp_apply] using congrArg (c • ·) hfx

variable [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- **Dual unconditional Schauder basis in a reflexive Banach space.** By James's theorem, every
unconditional Schauder basis `b` of a reflexive Banach space `X` is shrinking, so its coordinate
functionals `b.coord` form an unconditional Schauder basis of `StrongDual 𝕜 X` with biorthogonal
evaluation functionals `i ↦ ContinuousLinearMap.apply 𝕜 𝕜 (b i)`. -/
noncomputable def dualOfReflexive (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X)) :
    UnconditionalSchauderBasis ℕ 𝕜 (StrongDual 𝕜 X) where
  basis := b.coord
  coord i := ContinuousLinearMap.apply 𝕜 𝕜 (b i)
  ortho i j := by
    classical
    simp [b.ortho, Pi.single_apply, eq_comm]
  expansion f := by
    have hshrink : b.toSchauderBasis.IsShrinking :=
      b.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual hRefl
    have hdense : Dense (Submodule.span 𝕜 (Set.range b.coord) : Set (StrongDual 𝕜 X)) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      simpa [toSchauderBasis_coord] using b.toSchauderBasis.isShrinking_iff.mp hshrink
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    set C : ℝ := (b.nnNormProjBound : ℝ)
    have hC0 : 0 ≤ C := NNReal.coe_nonneg _
    have hden : 0 < C + 2 := by linarith
    obtain ⟨g, hg_ball, hg_mem⟩ :=
      Metric.dense_iff.mp hdense f (ε / (C + 2)) (div_pos hε hden)
    obtain ⟨A₀, hA₀⟩ := exists_finset_comp_proj_eq_of_mem_span b hg_mem
    refine ⟨A₀, fun A hA ↦ ?_⟩
    have hsum : (∑ i ∈ A, (ContinuousLinearMap.apply 𝕜 𝕜 (b i) f) • b.coord i) =
        f.comp (b.proj A) := (b.comp_proj_eq_sum f A).symm
    rw [hsum, dist_eq_norm]
    have hdiff : f.comp (b.proj A) - f = (f - g).comp (b.proj A) - (f - g) := by
      have hgA : g.comp (b.proj A) = g := hA₀ A hA
      ext x
      have hgx : g (b.proj A x) = g x := DFunLike.congr_fun hgA x
      simp only [sub_apply, ContinuousLinearMap.comp_apply, hgx]; ring
    have hcomp_le : ‖(f - g).comp (b.proj A)‖ ≤ C * ‖f - g‖ :=
      (ContinuousLinearMap.opNorm_comp_le (f - g) (b.proj A)).trans <|
        (mul_le_mul_of_nonneg_left (b.norm_proj_le_nnNormProjBound A) (norm_nonneg _)).trans_eq
          (mul_comm _ _)
    have hfg_lt : ‖f - g‖ < ε / (C + 2) := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hg_ball
    calc ‖f.comp (b.proj A) - f‖
        = ‖(f - g).comp (b.proj A) - (f - g)‖ := by rw [hdiff]
      _ ≤ ‖(f - g).comp (b.proj A)‖ + ‖f - g‖ := norm_sub_le _ _
      _ ≤ C * ‖f - g‖ + ‖f - g‖ := add_le_add_left hcomp_le _
      _ = (C + 1) * ‖f - g‖ := by ring
      _ < (C + 1) * (ε / (C + 2)) := mul_lt_mul_of_pos_left hfg_lt (by linarith)
      _ = ε * ((C + 1) / (C + 2)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hε
      _ = ε := mul_one ε

@[simp, grind =]
theorem dualOfReflexive_apply (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X)) (i : ℕ) :
    b.dualOfReflexive hRefl i = b.coord i := by rfl

@[simp, grind =]
theorem dualOfReflexive_coord_apply (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X)) (i : ℕ) (f : StrongDual 𝕜 X) :
    (b.dualOfReflexive hRefl).coord i f = f (b i) := by rfl

/-- The dual unconditional basis of a semi-normalized unconditional basis in a reflexive Banach
space is semi-normalized. -/
theorem isSeminormalized_dualOfReflexive {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X)) (hb : b.IsSeminormalized) :
    (b.dualOfReflexive hRefl).IsSeminormalized := by
  rw [GeneralSchauderBasis.isSeminormalized_iff] at hb ⊢
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ := hb
  have hM : 0 < M := lt_of_lt_of_le hδ ((hlow 0).trans (hupp 0))
  refine ⟨⟨M⁻¹, inv_pos.mpr hM, fun i ↦ ?_⟩, ⟨(b.nnNormProjBound : ℝ) / δ, fun i ↦ ?_⟩⟩
  · rw [dualOfReflexive_apply, inv_le_iff_one_le_mul₀' hM, mul_comm]
    exact (b.one_le_norm_coord_mul_norm i).trans
      (mul_le_mul_of_nonneg_left (hupp i) (norm_nonneg (b.coord i)))
  · rw [dualOfReflexive_apply, le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left (hlow i) (norm_nonneg (b.coord i))).trans
      (b.norm_coord_mul_norm_le_nnnormProjBound i)

/-- Two unconditional bases of reflexive Banach spaces are equivalent if and only if their dual
unconditional bases are equivalent. -/
theorem isEquivalent_dualOfReflexive_iff {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X}
    {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y}
    (hX : Surjective (inclusionInDoubleDual 𝕜 X))
    (hY : Surjective (inclusionInDoubleDual 𝕜 Y)) :
    b₁.IsEquivalent b₂ ↔
      (b₁.dualOfReflexive hX).IsEquivalent (b₂.dualOfReflexive hY) := by
  constructor
  · intro h
    rw [GeneralSchauderBasis.isEquivalent_def]
    refine ⟨h.equiv.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜), fun i ↦ ?_⟩
    ext y
    change b₁.coord i (h.equiv.symm y) = b₂.coord i y
    have hc := h.coord_equiv i (h.equiv.symm y)
    rw [h.equiv.apply_symm_apply] at hc
    exact hc.symm
  · intro h
    rw [GeneralSchauderBasis.isEquivalent_def] at h ⊢
    obtain ⟨e, he⟩ := h
    let JX : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
      LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hX
    let JY : Y ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
      LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hY
    let T : X ≃L[𝕜] Y :=
      JX.toContinuousLinearEquiv.trans
        ((e.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)).trans JY.symm.toContinuousLinearEquiv)
    refine ⟨T, fun i ↦ ?_⟩
    have hcoord : ∀ j : ℕ, b₂.coord j (T (b₁ i)) = b₂.coord j (b₂ i) := fun j ↦ by
      have hJY : JY (T (b₁ i)) (b₂.coord j) = b₂.coord j (T (b₁ i)) := rfl
      rw [← hJY]
      have hJT : JY (T (b₁ i)) = (e.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)) (JX (b₁ i)) := by
        simp [T]
      rw [hJT]
      change (JX (b₁ i)) (e.symm (b₂.coord j)) = b₂.coord j (b₂ i)
      have hsymm : e.symm (b₂.coord j) = b₁.coord j :=
        e.symm_apply_eq.mpr (by simpa [dualOfReflexive_apply] using (he j).symm)
      rw [hsymm]
      change b₁.coord j (b₁ i) = b₂.coord j (b₂ i)
      simp [b₁.ortho, b₂.ortho]
    have h1 := b₂.expansion (T (b₁ i))
    have h2 := b₂.expansion (b₂ i)
    simp_rw [hcoord] at h1
    exact h1.unique h2

private lemma dualOfReflexive_reindex (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hX : Surjective (inclusionInDoubleDual 𝕜 X)) (π : ℕ ≃ ℕ) :
    (b.reindex π).dualOfReflexive hX = (b.dualOfReflexive hX).reindex π := by
  ext i f <;> simp [dualOfReflexive_apply, dualOfReflexive_coord_apply]

/-- Two unconditional bases of reflexive Banach spaces are permutatively equivalent if and only if
their dual unconditional bases are permutatively equivalent. -/
theorem isPermutativelyEquivalent_dualOfReflexive_iff {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X}
    {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y}
    (hX : Surjective (inclusionInDoubleDual 𝕜 X))
    (hY : Surjective (inclusionInDoubleDual 𝕜 Y)) :
    b₁.IsPermutativelyEquivalent b₂ ↔
      (b₁.dualOfReflexive hX).IsPermutativelyEquivalent (b₂.dualOfReflexive hY) := by
  rw [isPermutativelyEquivalent_def, isPermutativelyEquivalent_def]
  refine exists_congr fun π ↦ ?_
  rw [← dualOfReflexive_reindex b₁ hX π]
  exact isEquivalent_dualOfReflexive_iff (b₁ := b₁.reindex π) (b₂ := b₂) hX hY

end UnconditionalSchauderBasis

namespace NormedSpace

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma hasUniqueUnconditionalBasis_of_strongDual
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X))
    (hDual : HasUniqueUnconditionalBasis ℕ 𝕜 (StrongDual 𝕜 X)) :
    HasUniqueUnconditionalBasis ℕ 𝕜 X :=
  hasUniqueUnconditionalBasis_def.mpr fun _ _ hb₁ hb₂ ↦
    (UnconditionalSchauderBasis.isEquivalent_dualOfReflexive_iff hRefl hRefl).mpr <|
      hDual.isEquivalent_of_isSeminormalized
        (UnconditionalSchauderBasis.isSeminormalized_dualOfReflexive hRefl hb₁.isSeminormalized)
        (UnconditionalSchauderBasis.isSeminormalized_dualOfReflexive hRefl hb₂.isSeminormalized)

/-- **Reflexive duality transfer for permutation-free uniqueness.** A reflexive Banach space `X`
over `ℝ` or `ℂ` has a unique normalized unconditional basis if and only if `StrongDual 𝕜 X` does.
-/
theorem hasUniqueUnconditionalBasis_strongDual_iff
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X)) :
    HasUniqueUnconditionalBasis ℕ 𝕜 (StrongDual 𝕜 X) ↔ HasUniqueUnconditionalBasis ℕ 𝕜 X := by
  refine ⟨hasUniqueUnconditionalBasis_of_strongDual hRefl, fun hX ↦ ?_⟩
  let JX : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hRefl
  exact hasUniqueUnconditionalBasis_of_strongDual
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl)
    ((hasUniqueUnconditionalBasis_congr JX.toContinuousLinearEquiv).mp hX)

private lemma hasPermutativelyUniqueUnconditionalBasis_of_strongDual
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X))
    (hDual : HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (StrongDual 𝕜 X)) :
    HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 X :=
  hasPermutativelyUniqueUnconditionalBasis_def.mpr fun _ _ hb₁ hb₂ ↦
    (UnconditionalSchauderBasis.isPermutativelyEquivalent_dualOfReflexive_iff hRefl hRefl).mpr <|
      hDual.isPermutativelyEquivalent_of_isSeminormalized
        (UnconditionalSchauderBasis.isSeminormalized_dualOfReflexive hRefl hb₁.isSeminormalized)
        (UnconditionalSchauderBasis.isSeminormalized_dualOfReflexive hRefl hb₂.isSeminormalized)

/-- **Reflexive duality transfer for permutative uniqueness.** A reflexive Banach space `X` over
`ℝ` or `ℂ` has a permutatively unique normalized unconditional basis if and only if
`StrongDual 𝕜 X` does. -/
theorem hasPermutativelyUniqueUnconditionalBasis_strongDual_iff
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X)) :
    HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (StrongDual 𝕜 X) ↔
      HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 X := by
  refine ⟨hasPermutativelyUniqueUnconditionalBasis_of_strongDual hRefl, fun hX ↦ ?_⟩
  let JX : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hRefl
  exact hasPermutativelyUniqueUnconditionalBasis_of_strongDual
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl)
    ((hasPermutativelyUniqueUnconditionalBasis_congr JX.toContinuousLinearEquiv).mp hX)

/-- **Reflexive duality transfer for UTAP uniqueness.** A reflexive Banach space `X` over `ℝ` or
`ℂ` satisfies `HasUTAPQuasiUnconditionalBasis` if and only if `StrongDual 𝕜 X` does. -/
theorem hasUTAPQuasiUnconditionalBasis_strongDual_iff
    (hRefl : Surjective (inclusionInDoubleDual 𝕜 X)) :
    HasUTAPQuasiUnconditionalBasis 𝕜 (StrongDual 𝕜 X) ↔ HasUTAPQuasiUnconditionalBasis 𝕜 X := by
  rw [hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique,
    hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique,
    hasPermutativelyUniqueUnconditionalBasis_strongDual_iff hRefl]
  refine and_congr ?_ Iff.rfl
  let JX : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hRefl
  exact ⟨fun ⟨b'⟩ ↦ ⟨(b'.dualOfReflexive
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl)).map
      JX.symm.toContinuousLinearEquiv⟩,
    fun ⟨b⟩ ↦ ⟨b.dualOfReflexive hRefl⟩⟩

end NormedSpace

end ReflexiveDuality

/-! ### Part 2 (under standard Lean axioms): Real–Imaginary Decomposition & Scalar-Field Descent
-/

namespace TsirelsonConvexified

section RealScalarAction

variable {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]

/-- Real scalar action on `TsirelsonConvexified 𝕜 p`, definitionally matching the `𝕜`-action
when `𝕜 = ℝ`. -/
instance (priority := 90) instSMulReal : SMul ℝ (TsirelsonConvexified 𝕜 p) :=
  ⟨fun r x ↦ ⟨r • ⇑x, by
    have hsmul : r • ⇑x = (r : 𝕜) • ⇑x := by ext _; simp [Algebra.smul_def]
    rw [hsmul, Tsirelson.convexENorm_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top x.mem_convex⟩⟩

/-- Real module structure on `TsirelsonConvexified 𝕜 p`. -/
instance (priority := 90) instModuleReal : Module ℝ (TsirelsonConvexified 𝕜 p) where
  one_smul x := ext fun n ↦ one_smul ℝ (x n)
  mul_smul a b x := ext fun n ↦ mul_smul a b (x n)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a x y := ext fun n ↦ smul_add a (x n) (y n)
  add_smul a b x := ext fun n ↦ add_smul a b (x n)
  zero_smul x := ext fun n ↦ zero_smul ℝ (x n)

/-- Compatibility of the real and `𝕜`-scalar actions on `TsirelsonConvexified 𝕜 p`. -/
instance (priority := 90) instIsScalarTowerReal :
    IsScalarTower ℝ 𝕜 (TsirelsonConvexified 𝕜 p) where
  smul_assoc r c x := ext fun n ↦ smul_assoc r c (x n)

/-- Real normed space structure on `TsirelsonConvexified 𝕜 p`. -/
noncomputable instance (priority := 90) instNormedSpaceReal :
    NormedSpace ℝ (TsirelsonConvexified 𝕜 p) where
  norm_smul_le r x := by
    have hsmul : r • x = (r : 𝕜) • x := ext fun n ↦ by
      change r • x n = (r : 𝕜) * x n; simp [Algebra.smul_def]
    rw [hsmul, norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

end RealScalarAction

section ScalarFieldDescent

private lemma toFun_eq_coe {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]
    (x : TsirelsonConvexified 𝕜 p) : x.toFun = ⇑x := by
  cases x; simp

private lemma convexENorm_mono_hetero {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    {p : ℝ} [Fact (1 ≤ p)] {x : ℕ → 𝕜₁} {y : ℕ → 𝕜₂} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) :
    Tsirelson.convexENorm p x ≤ Tsirelson.convexENorm p y := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  rw [← ENNReal.rpow_rpow_inv hp0.ne' (Tsirelson.convexENorm p x),
    ← ENNReal.rpow_rpow_inv hp0.ne' (Tsirelson.convexENorm p y),
    Tsirelson.convexENorm_rpow_eq_one, Tsirelson.convexENorm_rpow_eq_one]
  refine ENNReal.rpow_le_rpow (Tsirelson.convexENorm_mono fun n ↦ ?_) (by positivity)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (h n) hp0.le

private lemma norm_le_of_norm_coord_le_hetero {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    {p : ℝ} [Fact (1 ≤ p)] {x : TsirelsonConvexified 𝕜₁ p} {y : TsirelsonConvexified 𝕜₂ p}
    (h : ∀ n, ‖x n‖ ≤ ‖y n‖) : ‖x‖ ≤ ‖y‖ := by
  rw [norm_def, norm_def]
  exact ENNReal.toReal_mono y.mem_convex.ne (convexENorm_mono_hetero h)

private lemma norm_rclike_I_le_one (𝕜 : Type*) [RCLike 𝕜] : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]; split_ifs <;> norm_num

private lemma mul_ofReal_add_ofReal_mul_I {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (a b : ℝ) :
    c * ((a : 𝕜) + (b : 𝕜) * RCLike.I) =
      (RCLike.re c : 𝕜) * a - (RCLike.im c : 𝕜) * b +
        ((RCLike.re c : 𝕜) * b + (RCLike.im c : 𝕜) * a) * RCLike.I := by
  rcases RCLike.I_mul_I (K := 𝕜) with hI0 | hI2
  · have hcim : RCLike.im c = 0 := RCLike.im_eq_zero hI0 c
    have hc_eq : (RCLike.re c : 𝕜) = c := by simpa [hI0] using RCLike.re_add_im c
    simp [hI0, hcim, hc_eq]
  · conv_lhs => rw [← RCLike.re_add_im c]
    linear_combination (b : 𝕜) * (RCLike.im c : 𝕜) * hI2

/-- Coordinatewise `ℝ`-linear isometric embedding
`TsirelsonConvexified ℝ p →ₗᵢ[ℝ] TsirelsonConvexified 𝕜 p`. -/
noncomputable def ofRealLI (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)] :
    TsirelsonConvexified ℝ p →ₗᵢ[ℝ] TsirelsonConvexified 𝕜 p where
  toFun y := ⟨fun n ↦ (y n : 𝕜),
    lt_of_le_of_lt (convexENorm_mono_hetero fun n ↦ by simp [toFun_eq_coe]) y.mem_convex⟩
  map_add' x y := ext fun n ↦ RCLike.ofReal_add (x n) (y n)
  map_smul' r x := ext fun n ↦ by
    change ((r * x n : ℝ) : 𝕜) = r • (x n : 𝕜); simp [Algebra.smul_def]
  norm_map' y := le_antisymm
    (norm_le_of_norm_coord_le_hetero fun n ↦ by change ‖(y n : 𝕜)‖ ≤ ‖y n‖; simp)
    (norm_le_of_norm_coord_le_hetero fun n ↦ by change ‖y n‖ ≤ ‖(y n : 𝕜)‖; simp)

@[simp, grind =]
theorem ofRealLI_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (y : TsirelsonConvexified ℝ p) (n : ℕ) : ofRealLI 𝕜 p y n = (y n : 𝕜) := by
  simp [ofRealLI]

theorem ofRealLI_def {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (y : TsirelsonConvexified ℝ p) : ⇑(ofRealLI 𝕜 p y) = fun n ↦ (y n : 𝕜) :=
  funext (ofRealLI_apply y)

/-- Coordinatewise real-part continuous `ℝ`-linear operator
`TsirelsonConvexified 𝕜 p →L[ℝ] TsirelsonConvexified ℝ p`. -/
noncomputable def reCLM (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)] :
    TsirelsonConvexified 𝕜 p →L[ℝ] TsirelsonConvexified ℝ p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ RCLike.re (x n),
        lt_of_le_of_lt (convexENorm_mono_hetero fun n ↦ by
          simpa [toFun_eq_coe] using RCLike.abs_re_le_norm (x n)) x.mem_convex⟩
      map_add' := fun x y ↦ ext fun n ↦ map_add RCLike.re (x n) (y n)
      map_smul' := fun r x ↦ ext fun n ↦ RCLike.smul_re r (x n) }
    1 fun x ↦ by
      rw [one_mul]
      exact norm_le_of_norm_coord_le_hetero fun n ↦ by
        change ‖RCLike.re (x n)‖ ≤ ‖x n‖
        simpa using RCLike.abs_re_le_norm (x n)

@[simp, grind =]
theorem reCLM_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (x : TsirelsonConvexified 𝕜 p) (n : ℕ) : reCLM 𝕜 p x n = RCLike.re (x n) := by
  simp [reCLM]

theorem reCLM_def {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (x : TsirelsonConvexified 𝕜 p) : ⇑(reCLM 𝕜 p x) = fun n ↦ RCLike.re (x n) :=
  funext (reCLM_apply x)

/-- Coordinatewise imaginary-part continuous `ℝ`-linear operator
`TsirelsonConvexified 𝕜 p →L[ℝ] TsirelsonConvexified ℝ p`. -/
noncomputable def imCLM (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)] :
    TsirelsonConvexified 𝕜 p →L[ℝ] TsirelsonConvexified ℝ p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ RCLike.im (x n),
        lt_of_le_of_lt (convexENorm_mono_hetero fun n ↦ by
          simpa [toFun_eq_coe] using RCLike.abs_im_le_norm (x n)) x.mem_convex⟩
      map_add' := fun x y ↦ ext fun n ↦ map_add RCLike.im (x n) (y n)
      map_smul' := fun r x ↦ ext fun n ↦ RCLike.smul_im r (x n) }
    1 fun x ↦ by
      rw [one_mul]
      exact norm_le_of_norm_coord_le_hetero fun n ↦ by
        change ‖RCLike.im (x n)‖ ≤ ‖x n‖
        simpa using RCLike.abs_im_le_norm (x n)

@[simp, grind =]
theorem imCLM_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (x : TsirelsonConvexified 𝕜 p) (n : ℕ) : imCLM 𝕜 p x n = RCLike.im (x n) := by
  simp [imCLM]

theorem imCLM_def {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (x : TsirelsonConvexified 𝕜 p) : ⇑(imCLM 𝕜 p x) = fun n ↦ RCLike.im (x n) :=
  funext (imCLM_apply x)

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]

/-- Pointwise norm contraction `‖reCLM 𝕜 p x‖ ≤ ‖x‖`. -/
theorem norm_reCLM_apply_le (x : TsirelsonConvexified 𝕜 p) : ‖reCLM 𝕜 p x‖ ≤ ‖x‖ :=
  norm_le_of_norm_coord_le_hetero fun n ↦ by simpa using RCLike.abs_re_le_norm (x n)

/-- Pointwise norm contraction `‖imCLM 𝕜 p x‖ ≤ ‖x‖`. -/
theorem norm_imCLM_apply_le (x : TsirelsonConvexified 𝕜 p) : ‖imCLM 𝕜 p x‖ ≤ ‖x‖ :=
  norm_le_of_norm_coord_le_hetero fun n ↦ by simpa using RCLike.abs_im_le_norm (x n)

/-- `reCLM` is a left inverse of `ofRealLI`. -/
@[simp]
theorem reCLM_ofRealLI (y : TsirelsonConvexified ℝ p) : reCLM 𝕜 p (ofRealLI 𝕜 p y) = y :=
  ext fun n ↦ by simp

/-- `imCLM` vanishes on the image of `ofRealLI`. -/
@[simp]
theorem imCLM_ofRealLI (y : TsirelsonConvexified ℝ p) : imCLM 𝕜 p (ofRealLI 𝕜 p y) = 0 :=
  ext fun n ↦ by simp

/-- Real–imaginary decomposition `ofRealLI (reCLM x) + I • ofRealLI (imCLM x) = x`. -/
theorem ofRealLI_reCLM_add_imCLM (x : TsirelsonConvexified 𝕜 p) :
    ofRealLI 𝕜 p (reCLM 𝕜 p x) + (RCLike.I : 𝕜) • ofRealLI 𝕜 p (imCLM 𝕜 p x) = x :=
  ext fun n ↦ by
    simp only [add_apply, smul_apply, ofRealLI_apply, reCLM_apply, imCLM_apply,
      mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]

variable (𝕜) in
/-- Complexified continuous `𝕜`-linear functional `x ↦ g (reCLM x) + g (imCLM x) * I` on
`TsirelsonConvexified 𝕜 p` induced by `g : StrongDual ℝ (TsirelsonConvexified ℝ p)`. -/
noncomputable def complexifyDual (g : StrongDual ℝ (TsirelsonConvexified ℝ p)) :
    StrongDual 𝕜 (TsirelsonConvexified 𝕜 p) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (g (reCLM 𝕜 p x) : 𝕜) + (g (imCLM 𝕜 p x) : 𝕜) * RCLike.I
      map_add' := fun x y ↦ by simp [map_add]; ring
      map_smul' := fun c x ↦ by
        have hre : reCLM 𝕜 p (c • x) = RCLike.re c • reCLM 𝕜 p x - RCLike.im c • imCLM 𝕜 p x :=
          ext fun n ↦ by simp [RCLike.mul_re]
        have him : imCLM 𝕜 p (c • x) = RCLike.re c • imCLM 𝕜 p x + RCLike.im c • reCLM 𝕜 p x :=
          ext fun n ↦ by simp [RCLike.mul_im, add_comm]
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [RingHom.id_apply, smul_eq_mul, RCLike.ofReal_sub, RCLike.ofReal_add,
          RCLike.ofReal_mul]
        exact (mul_ofReal_add_ofReal_mul_I c (g (reCLM 𝕜 p x)) (g (imCLM 𝕜 p x))).symm }
    (2 * ‖g‖) fun x ↦ by
      calc ‖(g (reCLM 𝕜 p x) : 𝕜) + (g (imCLM 𝕜 p x) : 𝕜) * RCLike.I‖
          ≤ ‖(g (reCLM 𝕜 p x) : 𝕜)‖ + ‖(g (imCLM 𝕜 p x) : 𝕜) * RCLike.I‖ := norm_add_le _ _
        _ ≤ ‖g (reCLM 𝕜 p x)‖ + ‖g (imCLM 𝕜 p x)‖ * 1 := by
            rw [RCLike.norm_ofReal, Real.norm_eq_abs, norm_mul, RCLike.norm_ofReal,
              Real.norm_eq_abs]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left (norm_rclike_I_le_one 𝕜) (abs_nonneg _)) _
        _ ≤ ‖g‖ * ‖reCLM 𝕜 p x‖ + ‖g‖ * ‖imCLM 𝕜 p x‖ := by
            rw [mul_one]; exact add_le_add (g.le_opNorm _) (g.le_opNorm _)
        _ ≤ ‖g‖ * ‖x‖ + ‖g‖ * ‖x‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_reCLM_apply_le x) (norm_nonneg g))
              (mul_le_mul_of_nonneg_left (norm_imCLM_apply_le x) (norm_nonneg g))
        _ = 2 * ‖g‖ * ‖x‖ := by ring

@[simp, grind =]
theorem complexifyDual_apply (g : StrongDual ℝ (TsirelsonConvexified ℝ p))
    (x : TsirelsonConvexified 𝕜 p) :
    complexifyDual 𝕜 g x = (g (reCLM 𝕜 p x) : 𝕜) + (g (imCLM 𝕜 p x) : 𝕜) * RCLike.I := by rfl

theorem complexifyDual_def (g : StrongDual ℝ (TsirelsonConvexified ℝ p)) :
    ⇑(complexifyDual 𝕜 g) =
      fun x ↦ (g (reCLM 𝕜 p x) : 𝕜) + (g (imCLM 𝕜 p x) : 𝕜) * RCLike.I := by rfl

@[simp]
theorem complexifyDual_zero :
    complexifyDual 𝕜 (0 : StrongDual ℝ (TsirelsonConvexified ℝ p)) = 0 := by
  ext x; simp

@[simp]
theorem complexifyDual_add (g₁ g₂ : StrongDual ℝ (TsirelsonConvexified ℝ p)) :
    complexifyDual 𝕜 (g₁ + g₂) = complexifyDual 𝕜 g₁ + complexifyDual 𝕜 g₂ := by
  ext x; simp; ring

@[simp]
theorem complexifyDual_neg (g : StrongDual ℝ (TsirelsonConvexified ℝ p)) :
    complexifyDual 𝕜 (-g) = -complexifyDual 𝕜 g := by
  ext x; simp; ring

variable (𝕜) in
/-- Complexifying an unconditional Schauder basis `b` of `TsirelsonConvexified ℝ p` yields an
unconditional Schauder basis of `TsirelsonConvexified 𝕜 p`. -/
noncomputable def complexifyBasis
    (b : UnconditionalSchauderBasis ℕ ℝ (TsirelsonConvexified ℝ p)) :
    UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 p) where
  basis n := ofRealLI 𝕜 p (b n)
  coord n := complexifyDual 𝕜 (b.coord n)
  ortho i j := by
    classical
    simp only [complexifyDual_apply, reCLM_ofRealLI, imCLM_ofRealLI, map_zero,
      zero_mul, add_zero, b.ortho, Pi.single_apply]
    split_ifs <;> simp
  expansion x := by
    have hre := (ofRealLI 𝕜 p).toContinuousLinearMap.hasSum (b.expansion (reCLM 𝕜 p x))
    have him := ((ofRealLI 𝕜 p).toContinuousLinearMap.hasSum
      (b.expansion (imCLM 𝕜 p x))).const_smul (RCLike.I : 𝕜)
    have htot := hre.add him
    rw [show (ofRealLI 𝕜 p).toContinuousLinearMap (reCLM 𝕜 p x) +
        (RCLike.I : 𝕜) • (ofRealLI 𝕜 p).toContinuousLinearMap (imCLM 𝕜 p x) = x from
      ofRealLI_reCLM_add_imCLM x] at htot
    have hsmul_real : ∀ (r : ℝ) (y : TsirelsonConvexified 𝕜 p) (m : ℕ),
        (r • y) m = (r : 𝕜) * y m := fun r y m ↦ by
      change r • y m = (r : 𝕜) * y m; simp [Algebra.smul_def]
    refine htot.congr_fun fun n ↦ ?_
    ext m
    simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul, add_apply, smul_apply,
      hsmul_real, ofRealLI_apply, complexifyDual_apply]
    ring

@[simp, grind =]
theorem complexifyBasis_apply
    (b : UnconditionalSchauderBasis ℕ ℝ (TsirelsonConvexified ℝ p)) (n : ℕ) :
    complexifyBasis 𝕜 b n = ofRealLI 𝕜 p (b n) := by rfl

@[simp, grind =]
theorem complexifyBasis_coord
    (b : UnconditionalSchauderBasis ℕ ℝ (TsirelsonConvexified ℝ p)) (n : ℕ) :
    (complexifyBasis 𝕜 b).coord n = complexifyDual 𝕜 (b.coord n) := by rfl

/-- Complexifying a normalized unconditional Schauder basis preserves normalization. -/
theorem isNormalized_complexifyBasis
    {b : UnconditionalSchauderBasis ℕ ℝ (TsirelsonConvexified ℝ p)} (hb : b.IsNormalized) :
    (complexifyBasis 𝕜 b).IsNormalized :=
  GeneralSchauderBasis.isNormalized_iff.mpr fun n ↦ by
    simp [GeneralSchauderBasis.isNormalized_iff.mp hb n]

/-- Two sequences `v, w` in `TsirelsonConvexified ℝ p` are quasi-equivalent over `ℝ` if and only if
`ofRealLI 𝕜 p ∘ v` and `ofRealLI 𝕜 p ∘ w` are quasi-equivalent over `𝕜`. -/
theorem isQuasiEquivalentSeq_ofRealLI_iff {v w : ℕ → TsirelsonConvexified ℝ p} :
    IsQuasiEquivalentSeq 𝕜 (ofRealLI 𝕜 p ∘ v) (ofRealLI 𝕜 p ∘ w) ↔
      IsQuasiEquivalentSeq ℝ v w := by
  have hcast_sum : ∀ (u : ℕ → TsirelsonConvexified ℝ p) (σ : Finset ℕ) (a : ℕ → ℝ),
      (∑ n ∈ σ, (a n : 𝕜) • ofRealLI 𝕜 p (u n)) = ofRealLI 𝕜 p (∑ n ∈ σ, a n • u n) := by
    intro u σ a; ext m; simp
  have hdir : ∀ {u₁ u₂ : ℕ → TsirelsonConvexified ℝ p},
      IsQuasiDominatedBy 𝕜 (ofRealLI 𝕜 p ∘ u₁) (ofRealLI 𝕜 p ∘ u₂) ↔
        IsQuasiDominatedBy ℝ u₁ u₂ := by
    intro u₁ u₂
    rw [isQuasiDominatedBy_iff, isQuasiDominatedBy_iff]
    constructor
    · rintro ⟨C, hC, hdom⟩
      refine ⟨C, hC, fun σ a ↦ ?_⟩
      have h := hdom σ (fun n ↦ (a n : 𝕜))
      simpa only [Function.comp_apply, hcast_sum, (ofRealLI 𝕜 p).norm_map] using h
    · rintro ⟨C, hC, hdom⟩
      refine ⟨2 * C, by positivity, fun σ c ↦ ?_⟩
      let x₂ : TsirelsonConvexified 𝕜 p := ∑ n ∈ σ, c n • ofRealLI 𝕜 p (u₂ n)
      have hre_eq : reCLM 𝕜 p x₂ = ∑ n ∈ σ, RCLike.re (c n) • u₂ n := by
        ext m; simp [x₂]
      have him_eq : imCLM 𝕜 p x₂ = ∑ n ∈ σ, RCLike.im (c n) • u₂ n := by
        ext m; simp [x₂]
      let s₁ : TsirelsonConvexified 𝕜 p := ofRealLI 𝕜 p (∑ n ∈ σ, RCLike.re (c n) • u₁ n)
      let s₂ : TsirelsonConvexified 𝕜 p :=
        (RCLike.I : 𝕜) • ofRealLI 𝕜 p (∑ n ∈ σ, RCLike.im (c n) • u₁ n)
      have hsplit₁ : (∑ n ∈ σ, c n • ofRealLI 𝕜 p (u₁ n)) = s₁ + s₂ := by
        ext m
        simp only [s₁, s₂, finset_sum_apply, add_apply, smul_apply, ofRealLI_apply,
          RCLike.ofReal_sum, RCLike.ofReal_mul, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun n _ ↦ ?_
        conv_lhs => rw [← RCLike.re_add_im (c n)]
        ring
      change ‖∑ n ∈ σ, c n • ofRealLI 𝕜 p (u₁ n)‖ ≤ 2 * C * ‖x₂‖
      rw [hsplit₁]
      have hb_re : ‖s₁‖ ≤ C * ‖x₂‖ := by
        rw [(ofRealLI 𝕜 p).norm_map]
        exact (hdom σ (fun n ↦ RCLike.re (c n))).trans
          (hre_eq ▸ mul_le_mul_of_nonneg_left (norm_reCLM_apply_le x₂) hC.le)
      have hb_im : ‖s₂‖ ≤ C * ‖x₂‖ := by
        rw [norm_smul, (ofRealLI 𝕜 p).norm_map]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_rclike_I_le_one 𝕜)).trans
          ((hdom σ (fun n ↦ RCLike.im (c n))).trans
            (him_eq ▸ mul_le_mul_of_nonneg_left (norm_imCLM_apply_le x₂) hC.le))
      linarith [norm_add_le s₁ s₂]
  rw [isQuasiEquivalentSeq_iff, isQuasiEquivalentSeq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hdir.mp h1, hdir.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hdir.mpr h1, hdir.mpr h2⟩⟩

/-- Two unconditional Schauder bases of `TsirelsonConvexified ℝ p` are equivalent if and only if
their complexifications in `TsirelsonConvexified 𝕜 p` are equivalent. -/
theorem isEquivalent_complexifyBasis_iff
    {b₁ b₂ : UnconditionalSchauderBasis ℕ ℝ (TsirelsonConvexified ℝ p)} :
    (complexifyBasis 𝕜 b₁).IsEquivalent (complexifyBasis 𝕜 b₂) ↔ b₁.IsEquivalent b₂ := by
  rw [UnconditionalSchauderBasis.isEquivalent_iff_isQuasiEquivalentSeq,
    UnconditionalSchauderBasis.isEquivalent_iff_isQuasiEquivalentSeq]
  exact isQuasiEquivalentSeq_ofRealLI_iff (𝕜 := 𝕜) (v := b₁) (w := b₂)

private lemma complexifyBasis_reindex
    (b : UnconditionalSchauderBasis ℕ ℝ (TsirelsonConvexified ℝ p)) (π : ℕ ≃ ℕ) :
    (complexifyBasis 𝕜 b).reindex π = complexifyBasis 𝕜 (b.reindex π) := by
  ext i x <;> simp

/-- **Scalar-field descent of permutative uniqueness on `TsirelsonConvexified`.** If
`TsirelsonConvexified 𝕜 p` has a permutatively unique normalized unconditional basis over `𝕜`, then
`TsirelsonConvexified ℝ p` has one over `ℝ`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_real_of_rclike
    (hK : HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 p)) :
    HasPermutativelyUniqueUnconditionalBasis ℕ ℝ (TsirelsonConvexified ℝ p) := by
  rw [hasPermutativelyUniqueUnconditionalBasis_def] at hK ⊢
  intro b₁ b₂ hb₁ hb₂
  have hperm := hK (complexifyBasis 𝕜 b₁) (complexifyBasis 𝕜 b₂)
    (isNormalized_complexifyBasis hb₁) (isNormalized_complexifyBasis hb₂)
  rw [UnconditionalSchauderBasis.isPermutativelyEquivalent_def] at hperm ⊢
  obtain ⟨π, hπ⟩ := hperm
  rw [complexifyBasis_reindex] at hπ
  exact ⟨π, (isEquivalent_complexifyBasis_iff (𝕜 := 𝕜)).mp hπ⟩

/-- **Scalar-field descent of UTAP uniqueness on `TsirelsonConvexified`.** If
`TsirelsonConvexified 𝕜 p` satisfies `HasUTAPQuasiUnconditionalBasis` over `𝕜`, then
`TsirelsonConvexified ℝ p` satisfies it over `ℝ`. -/
theorem hasUTAPQuasiUnconditionalBasis_real_of_rclike
    (hK : HasUTAPQuasiUnconditionalBasis 𝕜 (TsirelsonConvexified 𝕜 p)) :
    HasUTAPQuasiUnconditionalBasis ℝ (TsirelsonConvexified ℝ p) := by
  rw [hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique] at hK ⊢
  exact ⟨⟨unconditionalBasis ℝ p⟩,
    hasPermutativelyUniqueUnconditionalBasis_real_of_rclike hK.2⟩

end ScalarFieldDescent

end TsirelsonConvexified

namespace TsirelsonSpace

/-- **Scalar-field descent of permutative uniqueness on `TsirelsonSpace`.** -/
theorem hasPermutativelyUniqueUnconditionalBasis_real_of_rclike {𝕜 : Type*} [RCLike 𝕜]
    (hK : HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) :
    HasPermutativelyUniqueUnconditionalBasis ℕ ℝ (TsirelsonSpace ℝ) :=
  TsirelsonConvexified.hasPermutativelyUniqueUnconditionalBasis_real_of_rclike hK

/-- **Scalar-field descent of UTAP uniqueness on `TsirelsonSpace`.** -/
theorem hasUTAPQuasiUnconditionalBasis_real_of_rclike {𝕜 : Type*} [RCLike 𝕜]
    (hK : HasUTAPQuasiUnconditionalBasis 𝕜 (TsirelsonSpace 𝕜)) :
    HasUTAPQuasiUnconditionalBasis ℝ (TsirelsonSpace ℝ) :=
  TsirelsonConvexified.hasUTAPQuasiUnconditionalBasis_real_of_rclike hK

end TsirelsonSpace

/-! ### Part 3 (under standard Lean axioms): Sharpness Counterexamples, Non-Classicality &
Base-Case Witnesses -/

/-- Canonical `Fact (1 ≤ (2 : ℝ))` instance supporting `TsirelsonConvexified 𝕜 2`. -/
instance instFactOneLeTwoReal : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

/-- Canonical `Fact (1 < (2 : ℝ≥0∞))` instance supporting `TsirelsonDual 𝕜 2`. -/
instance instFactOneLtTwoENNReal : Fact ((1 : ℝ≥0∞) < 2) := ⟨by norm_num⟩

/-- Canonical `Fact (1 < (⊤ : ℝ≥0∞))` instance supporting `TsirelsonDual 𝕜 ⊤`. -/
instance instFactOneLtTopENNReal : Fact ((1 : ℝ≥0∞) < ⊤) := ⟨by simp⟩

namespace TsirelsonConvexified

section SharpnessAndWitnesses

/-- **Sharpness counterexample (failure of permutation-free uniqueness on `TsirelsonConvexified`).**
For every `1 ≤ p < ∞` and `𝕜 ∈ {ℝ, ℂ}`, `TsirelsonConvexified 𝕜 p` fails
`HasUniqueUnconditionalBasis ℕ 𝕜`: permutation is strictly necessary in BCLT rigidity. -/
theorem not_hasUniqueUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ p)] :
    ¬ HasUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 p) := by
  intro huniq
  have hsub : IsSubsymmetricSeq 𝕜 (unconditionalBasis 𝕜 p) :=
    huniq.isSubsymmetricSeq (isNormalized_unconditionalBasis 𝕜 p)
  obtain ⟨φ, hφ, hnot⟩ := exists_strictMono_not_dominated 𝕜 p
  have hdom := (isQuasiEquivalentSeq_iff.mp (hsub φ hφ)).2
  have hcoe : (⇑(unconditionalBasis 𝕜 p) : ℕ → TsirelsonConvexified 𝕜 p) = basisVec 𝕜 p :=
    funext (unconditionalBasis_apply 𝕜 p)
  rw [hcoe] at hdom
  exact hnot (isQuasiDominatedBy_iff.mp hdom)

/-- **Non-classicality.** `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`) is not topologically linearly
isomorphic to `ℓ^2(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_lp_two (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ p)] :
    IsEmpty (TsirelsonConvexified 𝕜 p ≃L[𝕜] ℓ^2(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis 𝕜 p
    (lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_two e.symm)⟩

/-- **Non-classicality.** `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`) is not topologically linearly
isomorphic to `ℓ^1(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_lp_one (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ p)] :
    IsEmpty (TsirelsonConvexified 𝕜 p ≃L[𝕜] ℓ^1(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis 𝕜 p
    (lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one e.symm)⟩

/-- **Non-classicality.** `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`) is not topologically linearly
isomorphic to `C₀(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ p)] :
    IsEmpty (TsirelsonConvexified 𝕜 p ≃L[𝕜] C₀(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis 𝕜 p
    (ZeroAtInftyContinuousMap.hasUniqueUnconditionalBasis_of_continuousLinearEquiv e.symm)⟩

/-- **Nontrivial base-case witness.** Every permutation and unimodular diagonal rescaling of the
canonical basis of `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`, in particular `p = 1` and `p = 2`) is
a normalized unconditional Schauder basis permutatively equivalent to `unconditionalBasis 𝕜 p`. -/
theorem isPermutativelyEquivalent_unconditionalBasis_reindex_scale {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ} [Fact (1 ≤ p)] (π : ℕ ≃ ℕ) {c : ℕ → 𝕜} (hc : ∀ n, ‖c n‖ = 1) :
    let hc0 : ∀ n, c n ≠ 0 := fun n ↦ norm_ne_zero_iff.mp (by rw [hc n]; exact one_ne_zero)
    let b' : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 p) :=
      ((unconditionalBasis 𝕜 p).reindex π).scale hc0
    b'.IsNormalized ∧ b'.IsPermutativelyEquivalent (unconditionalBasis 𝕜 p) := by
  intro hc0 b'
  rw [GeneralSchauderBasis.isNormalized_iff,
    UnconditionalSchauderBasis.isPermutativelyEquivalent_def]
  refine ⟨fun n ↦ by simp [b', norm_smul, hc n], ⟨π.symm, ?_⟩⟩
  rw [GeneralSchauderBasis.isEquivalent_def]
  let diagFun (d : ℕ → 𝕜) (hd : ∀ n, ‖d n‖ = 1) (x : TsirelsonConvexified 𝕜 p) :
      TsirelsonConvexified 𝕜 p :=
    ⟨fun n ↦ d n * x n, lt_of_le_of_lt (Tsirelson.convexENorm_mono fun n ↦ by
      rw [norm_mul, hd n, one_mul]; exact le_rfl) x.mem_convex⟩
  let d : ℕ → 𝕜 := fun n ↦ (c (π n))⁻¹
  have hd : ∀ n, ‖d n‖ = 1 := fun n ↦ by simp [d, hc (π n)]
  have hcd : ∀ n, ‖c (π n)‖ = 1 := fun n ↦ hc (π n)
  let U : TsirelsonConvexified 𝕜 p ≃ₗᵢ[𝕜] TsirelsonConvexified 𝕜 p :=
    { toFun := diagFun d hd
      invFun := diagFun (fun n ↦ c (π n)) hcd
      left_inv := fun x ↦ ext fun n ↦ by
        change c (π n) * ((c (π n))⁻¹ * x n) = x n
        rw [← mul_assoc, mul_inv_cancel₀ (hc0 (π n)), one_mul]
      right_inv := fun x ↦ ext fun n ↦ by
        change (c (π n))⁻¹ * (c (π n) * x n) = x n
        rw [← mul_assoc, inv_mul_cancel₀ (hc0 (π n)), one_mul]
      map_add' := fun x y ↦ ext fun n ↦ mul_add _ _ _
      map_smul' := fun r x ↦ ext fun n ↦ by
        change d n * (r * x n) = r * (d n * x n); ring
      norm_map' := fun x ↦ le_antisymm
        (norm_le_of_norm_coord_le fun n ↦ by change ‖d n * x n‖ ≤ ‖x n‖; simp [hd n])
        (norm_le_of_norm_coord_le fun n ↦ by change ‖x n‖ ≤ ‖d n * x n‖; simp [hd n]) }
  refine ⟨U.toContinuousLinearEquiv, fun n ↦ ext fun m ↦ ?_⟩
  simp only [b', UnconditionalSchauderBasis.coe_reindex, Function.comp_apply,
    GeneralSchauderBasis.scale_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
    unconditionalBasis_apply]
  change (c (π m))⁻¹ * (c (π n) * basisVec 𝕜 p n m) = basisVec 𝕜 p n m
  by_cases hmn : m = n
  · subst hmn; rw [← mul_assoc, inv_mul_cancel₀ (hc0 (π m)), one_mul]
  · simp [basisVec_apply, Pi.single_eq_of_ne hmn]

/-- **Base-case existence witness for `TsirelsonConvexified 𝕜 2`.** `TsirelsonConvexified 𝕜 2`
admits a normalized unconditional Schauder basis over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem nonempty_normalized_unconditionalBasis_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2), b.IsNormalized :=
  ⟨unconditionalBasis 𝕜 2, isNormalized_unconditionalBasis 𝕜 2⟩

end SharpnessAndWitnesses

end TsirelsonConvexified

namespace TsirelsonSpace

/-- **Sharpness counterexample.** `TsirelsonSpace 𝕜` fails permutation-free uniqueness
`HasUniqueUnconditionalBasis ℕ 𝕜`. -/
theorem not_hasUniqueUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonSpace 𝕜) :=
  TsirelsonConvexified.not_hasUniqueUnconditionalBasis 𝕜 1

/-- **Sharpness counterexample.** `StrongDual 𝕜 (TsirelsonSpace 𝕜)` fails permutation-free
uniqueness `HasUniqueUnconditionalBasis ℕ 𝕜`. -/
theorem not_hasUniqueUnconditionalBasis_strongDual (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasUniqueUnconditionalBasis ℕ 𝕜 (StrongDual 𝕜 (TsirelsonSpace 𝕜)) := by
  rw [hasUniqueUnconditionalBasis_strongDual_iff
    (TsirelsonConvexified.surjective_inclusionInDoubleDual 𝕜 1)]
  exact not_hasUniqueUnconditionalBasis 𝕜

/-- **Non-classicality.** `StrongDual 𝕜 (TsirelsonSpace 𝕜)` is not topologically linearly
isomorphic to `ℓ^2(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_strongDual_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsEmpty (StrongDual 𝕜 (TsirelsonSpace 𝕜) ≃L[𝕜] ℓ^2(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis_strongDual 𝕜
    (lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_two e.symm)⟩

/-- **Non-classicality.** `StrongDual 𝕜 (TsirelsonSpace 𝕜)` is not topologically linearly
isomorphic to `ℓ^1(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_strongDual_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    IsEmpty (StrongDual 𝕜 (TsirelsonSpace 𝕜) ≃L[𝕜] ℓ^1(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis_strongDual 𝕜
    (lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one e.symm)⟩

/-- **Non-classicality.** `StrongDual 𝕜 (TsirelsonSpace 𝕜)` is not topologically linearly
isomorphic to `C₀(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_strongDual_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    IsEmpty (StrongDual 𝕜 (TsirelsonSpace 𝕜) ≃L[𝕜] C₀(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis_strongDual 𝕜
    (ZeroAtInftyContinuousMap.hasUniqueUnconditionalBasis_of_continuousLinearEquiv e.symm)⟩

/-- **Base-case existence witness for `TsirelsonSpace 𝕜`.** `TsirelsonSpace 𝕜` admits a normalized
unconditional Schauder basis over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem nonempty_normalized_unconditionalBasis (𝕜 : Type*) [RCLike 𝕜] :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜), b.IsNormalized :=
  ⟨TsirelsonConvexified.unconditionalBasis 𝕜 1,
    TsirelsonConvexified.isNormalized_unconditionalBasis 𝕜 1⟩

end TsirelsonSpace

namespace TsirelsonDual

/-- **Sharpness counterexample.** Every dual Tsirelson space `TsirelsonDual 𝕜 s` (`1 < s ≤ ∞`)
fails permutation-free uniqueness `HasUniqueUnconditionalBasis ℕ 𝕜`. -/
theorem not_hasUniqueUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜] (s : ℝ≥0∞) [Fact (1 < s)] :
    ¬ HasUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonDual 𝕜 s) := by
  rw [hasUniqueUnconditionalBasis_strongDual_iff
    (TsirelsonConvexified.surjective_inclusionInDoubleDual 𝕜 (conjExp s))]
  exact TsirelsonConvexified.not_hasUniqueUnconditionalBasis 𝕜 (conjExp s)

/-- **Non-classicality.** `TsirelsonDual 𝕜 s` (`1 < s ≤ ∞`) is not topologically linearly
isomorphic to `ℓ^2(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_lp_two (𝕜 : Type*) [RCLike 𝕜] (s : ℝ≥0∞) [Fact (1 < s)] :
    IsEmpty (TsirelsonDual 𝕜 s ≃L[𝕜] ℓ^2(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis 𝕜 s
    (lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_two e.symm)⟩

/-- **Non-classicality.** `TsirelsonDual 𝕜 s` (`1 < s ≤ ∞`) is not topologically linearly
isomorphic to `ℓ^1(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_lp_one (𝕜 : Type*) [RCLike 𝕜] (s : ℝ≥0∞) [Fact (1 < s)] :
    IsEmpty (TsirelsonDual 𝕜 s ≃L[𝕜] ℓ^1(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis 𝕜 s
    (lp.hasUniqueUnconditionalBasis_of_continuousLinearEquiv_one e.symm)⟩

/-- **Non-classicality.** `TsirelsonDual 𝕜 s` (`1 < s ≤ ∞`) is not topologically linearly
isomorphic to `C₀(ℕ, 𝕜)`. -/
theorem isEmpty_continuousLinearEquiv_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] (s : ℝ≥0∞)
    [Fact (1 < s)] :
    IsEmpty (TsirelsonDual 𝕜 s ≃L[𝕜] C₀(ℕ, 𝕜)) :=
  ⟨fun e ↦ not_hasUniqueUnconditionalBasis 𝕜 s
    (ZeroAtInftyContinuousMap.hasUniqueUnconditionalBasis_of_continuousLinearEquiv e.symm)⟩

/-- **Base-case existence witness for `TsirelsonDual 𝕜 ⊤`.** -/
theorem nonempty_normalized_unconditionalBasis_top (𝕜 : Type*) [RCLike 𝕜] :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonDual 𝕜 ⊤), b.IsNormalized :=
  ⟨unconditionalBasis 𝕜 ⊤, isNormalized_unconditionalBasis 𝕜 ⊤⟩

/-- **Base-case existence witness for `TsirelsonDual 𝕜 2`.** -/
theorem nonempty_normalized_unconditionalBasis_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonDual 𝕜 2), b.IsNormalized :=
  ⟨unconditionalBasis 𝕜 2, isNormalized_unconditionalBasis 𝕜 2⟩

end TsirelsonDual

/-! ### Part 4: Bourgain–Casazza–Lindenstrauss–Tzafriri Rigidity Theorems and Corollaries -/

section BCLT

/-- **Bourgain–Casazza–Lindenstrauss–Tzafriri UTAP Rigidity of Tsirelson Space $\mathcal{T}$.**
Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, any two normalized unconditional Schauder bases
of the Figiel–Johnson Tsirelson space `TsirelsonSpace 𝕜` are permutatively equivalent.

Reference: J. Bourgain, P. G. Casazza, J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a
unique unconditional basis, up to permutation*, Mem. Amer. Math. Soc. **54** (1985), No. 322,
Theorem 2.2. -/
theorem TsirelsonSpace.bclt_hasPermutativelyUniqueUnconditionalBasis.{u}
    (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonSpace 𝕜) :=
  PaperLib.TsirelsonOne.bclt_one_hasPermutativelyUniqueUnconditionalBasis_aux 𝕜

/-- **Bourgain–Casazza–Lindenstrauss–Tzafriri UTAP Rigidity of $2$-Convexified Tsirelson Space
$\mathcal{T}^{(2)}$.** Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, any two normalized
unconditional Schauder bases of `TsirelsonConvexified 𝕜 2` are permutatively equivalent.

Reference: J. Bourgain, P. G. Casazza, J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a
unique unconditional basis, up to permutation*, Mem. Amer. Math. Soc. **54** (1985), No. 322,
Theorem 3.1. -/
theorem TsirelsonConvexified.bclt_two_hasPermutativelyUniqueUnconditionalBasis.{u}
    (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2) :=
  Tsirelson.bclt_two_hasPermutativelyUniqueUnconditionalBasis_aux 𝕜

/-! #### Corollaries of BCLT rigidity for $\mathcal{T}$ -/

namespace TsirelsonSpace

/-- `TsirelsonSpace 𝕜` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (TsirelsonSpace 𝕜) :=
  (hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
    ⟨⟨TsirelsonConvexified.unconditionalBasis 𝕜 1⟩,
      bclt_hasPermutativelyUniqueUnconditionalBasis 𝕜⟩

/-- `StrongDual 𝕜 (TsirelsonSpace 𝕜)` has a permutatively unique normalized unconditional basis. -/
theorem hasPermutativelyUniqueUnconditionalBasis_strongDual (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (StrongDual 𝕜 (TsirelsonSpace 𝕜)) :=
  (hasPermutativelyUniqueUnconditionalBasis_strongDual_iff
    (TsirelsonConvexified.surjective_inclusionInDoubleDual 𝕜 1)).mpr
    (bclt_hasPermutativelyUniqueUnconditionalBasis 𝕜)

/-- `StrongDual 𝕜 (TsirelsonSpace 𝕜)` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_strongDual (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (StrongDual 𝕜 (TsirelsonSpace 𝕜)) :=
  (hasUTAPQuasiUnconditionalBasis_strongDual_iff
    (TsirelsonConvexified.surjective_inclusionInDoubleDual 𝕜 1)).mpr
    (hasUTAPQuasiUnconditionalBasis 𝕜)

/-- Every normalized unconditional Schauder basis of `TsirelsonSpace 𝕜` is permutatively equivalent
to the canonical basis `TsirelsonConvexified.unconditionalBasis 𝕜 1`. -/
theorem isPermutativelyEquivalent_unconditionalBasis {𝕜 : Type*} [RCLike 𝕜]
    (b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (hb : b.IsNormalized) :
    b.IsPermutativelyEquivalent (TsirelsonConvexified.unconditionalBasis 𝕜 1) :=
  hasPermutativelyUniqueUnconditionalBasis_def.mp
    (bclt_hasPermutativelyUniqueUnconditionalBasis 𝕜) b
    (TsirelsonConvexified.unconditionalBasis 𝕜 1) hb
    (TsirelsonConvexified.isNormalized_unconditionalBasis 𝕜 1)

/-- Every normalized quasi-normed unconditional basis of `TsirelsonSpace 𝕜` is quasi-equivalent to
a permutation of the canonical basis sequence `TsirelsonConvexified.basisVec 𝕜 1`. -/
theorem exists_isQuasiEquivalentSeq_basisVec {𝕜 : Type*} [RCLike 𝕜]
    {u : ℕ → TsirelsonSpace 𝕜} {e : ℕ → StrongDual 𝕜 (TsirelsonSpace 𝕜)}
    (hu : NormedSpace.IsNormalizedQuasiUnconditionalBasis u e) :
    ∃ π : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 u
      (TsirelsonConvexified.basisVec 𝕜 1 ∘ π) := by
  have h1 : (⇑(TsirelsonConvexified.unconditionalBasis 𝕜 1) : ℕ → TsirelsonSpace 𝕜) =
      TsirelsonConvexified.basisVec 𝕜 1 :=
    funext (TsirelsonConvexified.unconditionalBasis_apply 𝕜 1)
  rw [← h1]
  exact ((hasUTAPQuasiUnconditionalBasis_iff 𝕜 _).mp (hasUTAPQuasiUnconditionalBasis 𝕜)).2 u
    (TsirelsonConvexified.unconditionalBasis 𝕜 1) e
    (TsirelsonConvexified.unconditionalBasis 𝕜 1).coord hu
    ((TsirelsonConvexified.unconditionalBasis 𝕜 1).isNormalizedQuasiUnconditionalBasis_iff.mpr
      (TsirelsonConvexified.isNormalized_unconditionalBasis 𝕜 1))

end TsirelsonSpace

namespace TsirelsonConvexified

/-- `TsirelsonConvexified 𝕜 1` has a permutatively unique normalized unconditional basis. -/
theorem hasPermutativelyUniqueUnconditionalBasis_one (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 1) :=
  TsirelsonSpace.bclt_hasPermutativelyUniqueUnconditionalBasis 𝕜

/-- `TsirelsonConvexified 𝕜 1` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_one (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (TsirelsonConvexified 𝕜 1) :=
  TsirelsonSpace.hasUTAPQuasiUnconditionalBasis 𝕜

end TsirelsonConvexified

namespace TsirelsonDual

/-- The dual Tsirelson space `TsirelsonDual 𝕜 ⊤` ($\mathcal{T}_*^{(\infty)}$) has a permutatively
unique normalized unconditional basis. -/
theorem hasPermutativelyUniqueUnconditionalBasis_top (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonDual 𝕜 ⊤) := by
  have hpre : NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜
      (TsirelsonConvexified 𝕜 (conjExp ⊤)) :=
    (hasPermutativelyUniqueUnconditionalBasis_congr
      (TsirelsonConvexified.castExpEquiv (𝕜 := 𝕜) conjExp_top).toContinuousLinearEquiv).mpr
      (TsirelsonSpace.bclt_hasPermutativelyUniqueUnconditionalBasis 𝕜)
  exact (hasPermutativelyUniqueUnconditionalBasis_strongDual_iff
    (TsirelsonConvexified.surjective_inclusionInDoubleDual 𝕜 (conjExp ⊤))).mpr hpre

/-- The dual Tsirelson space `TsirelsonDual 𝕜 ⊤` ($\mathcal{T}_*^{(\infty)}$) satisfies
`HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_top (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (TsirelsonDual 𝕜 ⊤) :=
  (hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
    ⟨⟨unconditionalBasis 𝕜 ⊤⟩, hasPermutativelyUniqueUnconditionalBasis_top 𝕜⟩

/-- Every normalized unconditional Schauder basis of `TsirelsonDual 𝕜 ⊤` is permutatively
equivalent to `TsirelsonDual.unconditionalBasis 𝕜 ⊤`. -/
theorem isPermutativelyEquivalent_unconditionalBasis_top {𝕜 : Type*} [RCLike 𝕜]
    (b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonDual 𝕜 ⊤)) (hb : b.IsNormalized) :
    b.IsPermutativelyEquivalent (unconditionalBasis 𝕜 ⊤) :=
  hasPermutativelyUniqueUnconditionalBasis_def.mp
    (hasPermutativelyUniqueUnconditionalBasis_top 𝕜) b (unconditionalBasis 𝕜 ⊤) hb
    (isNormalized_unconditionalBasis 𝕜 ⊤)

/-- Every normalized quasi-normed unconditional basis of `TsirelsonDual 𝕜 ⊤` is quasi-equivalent to
a permutation of `TsirelsonDual.unconditionalBasis 𝕜 ⊤`. -/
theorem exists_isQuasiEquivalentSeq_basisVec_top {𝕜 : Type*} [RCLike 𝕜]
    {u : ℕ → TsirelsonDual 𝕜 ⊤} {e : ℕ → StrongDual 𝕜 (TsirelsonDual 𝕜 ⊤)}
    (hu : NormedSpace.IsNormalizedQuasiUnconditionalBasis u e) :
    ∃ π : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 u (unconditionalBasis 𝕜 ⊤ ∘ π) :=
  ((hasUTAPQuasiUnconditionalBasis_iff 𝕜 _).mp (hasUTAPQuasiUnconditionalBasis_top 𝕜)).2 u
    (unconditionalBasis 𝕜 ⊤) e (unconditionalBasis 𝕜 ⊤).coord hu
    ((unconditionalBasis 𝕜 ⊤).isNormalizedQuasiUnconditionalBasis_iff.mpr
      (isNormalized_unconditionalBasis 𝕜 ⊤))

end TsirelsonDual

/-! #### Corollaries of BCLT rigidity for $\mathcal{T}^{(2)}$ -/

namespace TsirelsonConvexified

/-- `TsirelsonConvexified 𝕜 2` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_two (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (TsirelsonConvexified 𝕜 2) :=
  (hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
    ⟨⟨unconditionalBasis 𝕜 2⟩, bclt_two_hasPermutativelyUniqueUnconditionalBasis 𝕜⟩

/-- `StrongDual 𝕜 (TsirelsonConvexified 𝕜 2)` has a permutatively unique normalized unconditional
basis. -/
theorem hasPermutativelyUniqueUnconditionalBasis_strongDual_two (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜
      (StrongDual 𝕜 (TsirelsonConvexified 𝕜 2)) :=
  (hasPermutativelyUniqueUnconditionalBasis_strongDual_iff
    (surjective_inclusionInDoubleDual 𝕜 2)).mpr
    (bclt_two_hasPermutativelyUniqueUnconditionalBasis 𝕜)

/-- `StrongDual 𝕜 (TsirelsonConvexified 𝕜 2)` satisfies `HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_strongDual_two (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (StrongDual 𝕜 (TsirelsonConvexified 𝕜 2)) :=
  (hasUTAPQuasiUnconditionalBasis_strongDual_iff
    (surjective_inclusionInDoubleDual 𝕜 2)).mpr
    (hasUTAPQuasiUnconditionalBasis_two 𝕜)

/-- Every normalized unconditional Schauder basis of `TsirelsonConvexified 𝕜 2` is permutatively
equivalent to the canonical basis `TsirelsonConvexified.unconditionalBasis 𝕜 2`. -/
theorem isPermutativelyEquivalent_unconditionalBasis_two {𝕜 : Type*} [RCLike 𝕜]
    (b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2)) (hb : b.IsNormalized) :
    b.IsPermutativelyEquivalent (unconditionalBasis 𝕜 2) :=
  hasPermutativelyUniqueUnconditionalBasis_def.mp
    (bclt_two_hasPermutativelyUniqueUnconditionalBasis 𝕜) b (unconditionalBasis 𝕜 2) hb
    (isNormalized_unconditionalBasis 𝕜 2)

/-- Every normalized quasi-normed unconditional basis of `TsirelsonConvexified 𝕜 2` is
quasi-equivalent to a permutation of `TsirelsonConvexified.basisVec 𝕜 2`. -/
theorem exists_isQuasiEquivalentSeq_basisVec_two {𝕜 : Type*} [RCLike 𝕜]
    {u : ℕ → TsirelsonConvexified 𝕜 2} {e : ℕ → StrongDual 𝕜 (TsirelsonConvexified 𝕜 2)}
    (hu : NormedSpace.IsNormalizedQuasiUnconditionalBasis u e) :
    ∃ π : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 u (basisVec 𝕜 2 ∘ π) := by
  have h1 : (⇑(unconditionalBasis 𝕜 2) : ℕ → TsirelsonConvexified 𝕜 2) = basisVec 𝕜 2 :=
    funext (unconditionalBasis_apply 𝕜 2)
  rw [← h1]
  exact ((hasUTAPQuasiUnconditionalBasis_iff 𝕜 _).mp (hasUTAPQuasiUnconditionalBasis_two 𝕜)).2 u
    (unconditionalBasis 𝕜 2) e (unconditionalBasis 𝕜 2).coord hu
    ((unconditionalBasis 𝕜 2).isNormalizedQuasiUnconditionalBasis_iff.mpr
      (isNormalized_unconditionalBasis 𝕜 2))

end TsirelsonConvexified

namespace TsirelsonDual

/-- The $2$-concave dual Tsirelson space `TsirelsonDual 𝕜 2` ($\mathcal{T}_*^{(2)}$) has a
permutatively unique normalized unconditional basis. -/
theorem hasPermutativelyUniqueUnconditionalBasis_two (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonDual 𝕜 2) := by
  have hpre : NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜
      (TsirelsonConvexified 𝕜 (conjExp 2)) :=
    (hasPermutativelyUniqueUnconditionalBasis_congr
      (TsirelsonConvexified.castExpEquiv (𝕜 := 𝕜) conjExp_two).toContinuousLinearEquiv).mpr
      (TsirelsonConvexified.bclt_two_hasPermutativelyUniqueUnconditionalBasis 𝕜)
  exact (hasPermutativelyUniqueUnconditionalBasis_strongDual_iff
    (TsirelsonConvexified.surjective_inclusionInDoubleDual 𝕜 (conjExp 2))).mpr hpre

/-- The $2$-concave dual Tsirelson space `TsirelsonDual 𝕜 2` ($\mathcal{T}_*^{(2)}$) satisfies
`HasUTAPQuasiUnconditionalBasis`. -/
theorem hasUTAPQuasiUnconditionalBasis_two (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (TsirelsonDual 𝕜 2) :=
  (hasUTAPQuasiUnconditionalBasis_iff_nonempty_and_hasPermutativelyUnique 𝕜 _).mpr
    ⟨⟨unconditionalBasis 𝕜 2⟩, hasPermutativelyUniqueUnconditionalBasis_two 𝕜⟩

/-- Every normalized unconditional Schauder basis of `TsirelsonDual 𝕜 2` is permutatively
equivalent to `TsirelsonDual.unconditionalBasis 𝕜 2`. -/
theorem isPermutativelyEquivalent_unconditionalBasis_two {𝕜 : Type*} [RCLike 𝕜]
    (b : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonDual 𝕜 2)) (hb : b.IsNormalized) :
    b.IsPermutativelyEquivalent (unconditionalBasis 𝕜 2) :=
  hasPermutativelyUniqueUnconditionalBasis_def.mp
    (hasPermutativelyUniqueUnconditionalBasis_two 𝕜) b (unconditionalBasis 𝕜 2) hb
    (isNormalized_unconditionalBasis 𝕜 2)

/-- Every normalized quasi-normed unconditional basis of `TsirelsonDual 𝕜 2` is quasi-equivalent to
a permutation of `TsirelsonDual.unconditionalBasis 𝕜 2`. -/
theorem exists_isQuasiEquivalentSeq_basisVec_two {𝕜 : Type*} [RCLike 𝕜]
    {u : ℕ → TsirelsonDual 𝕜 2} {e : ℕ → StrongDual 𝕜 (TsirelsonDual 𝕜 2)}
    (hu : NormedSpace.IsNormalizedQuasiUnconditionalBasis u e) :
    ∃ π : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 u (unconditionalBasis 𝕜 2 ∘ π) :=
  ((hasUTAPQuasiUnconditionalBasis_iff 𝕜 _).mp (hasUTAPQuasiUnconditionalBasis_two 𝕜)).2 u
    (unconditionalBasis 𝕜 2) e (unconditionalBasis 𝕜 2).coord hu
    ((unconditionalBasis 𝕜 2).isNormalizedQuasiUnconditionalBasis_iff.mpr
      (isNormalized_unconditionalBasis 𝕜 2))

end TsirelsonDual

end BCLT
