/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

import Mathlib.Data.Finset.Max

/-!
# Forman Discrete Morse Theory on Simplicial Precomplexes

Reusable Forman discrete Morse theory on `PreAbstractSimplicialComplex`, developed unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Working on
`PreAbstractSimplicialComplex` avoids requiring every ambient vertex of `V` to span a `0`-simplex
while retaining downward face closure, powering Forman's exclusion lemma, modified Hasse digraph
acyclicity, and discrete Morse realization of gradient vector fields on finite precomplexes.

## Main definitions

* `PreAbstractSimplicialComplex.upperViolations`, `PreAbstractSimplicialComplex.lowerViolations`:
  codimension-one upper and lower Morse violation sets of `f : Finset V → ℝ` at a simplex `α`.
* `PreAbstractSimplicialComplex.IsDiscreteMorse`, `PreAbstractSimplicialComplex.IsCriticalSimplex`,
  `PreAbstractSimplicialComplex.criticalSimplices`: cardinal-safe (`Set.encard`) discrete Morse
  functions, critical simplices, and the critical simplex set.
* `PreAbstractSimplicialComplex.cardMorseFun`: canonical cardinality Morse function `σ ↦ |σ|`.
* `PreAbstractSimplicialComplex.IsCodimOnePairing`,
  `PreAbstractSimplicialComplex.HasClosedFormanPath`,
  `PreAbstractSimplicialComplex.IsFormanGradientField`, `PreAbstractSimplicialComplex.gradField`,
  `PreAbstractSimplicialComplex.FormanStep`: codimension-one pairings, closed Forman paths, Forman
  discrete gradient vector fields, gradient fields, and modified Hasse step relations.
* `PreAbstractSimplicialComplex.hollowTriangle`,
  `PreAbstractSimplicialComplex.cyclicTrianglePairing`,
  `PreAbstractSimplicialComplex.acyclicTrianglePairing`: concrete cyclic and acyclic pairings on the
  hollow triangle precomplex over `Fin 3`.

## Main results

* `PreAbstractSimplicialComplex.IsDiscreteMorse.mono`,
  `PreAbstractSimplicialComplex.criticalSimplices_inter_subset`,
  `PreAbstractSimplicialComplex.isDiscreteMorse_cardMorseFun`,
  `PreAbstractSimplicialComplex.criticalSimplices_cardMorseFun`: subprecomplex restriction
  stability and criticality of `cardMorseFun`.
* `PreAbstractSimplicialComplex.not_upperViolations_and_lowerViolations_nonempty`: Forman's
  exclusion lemma preventing simultaneous upper and lower violations.
* `PreAbstractSimplicialComplex.IsDiscreteMorse.isCodimOnePairing_gradField`,
  `PreAbstractSimplicialComplex.IsDiscreteMorse.isFormanGradientField_gradField`: the discrete
  gradient field of a discrete Morse function is a Forman gradient vector field.
* `PreAbstractSimplicialComplex.isFormanGradientField_iff_irrefl_transGen_formanStep`,
  `PreAbstractSimplicialComplex.isFormanGradientField_iff_forall_not_transGen_formanStep_self`:
  Forman's modified Hasse digraph acyclicity characterization.
* `PreAbstractSimplicialComplex.exists_isDiscreteMorse_gradField_eq_iff_of_finite`,
  `PreAbstractSimplicialComplex.exists_isDiscreteMorse_gradField_eq_iff`: Forman's realization
  equivalence theorem on finite simplicial precomplexes.

## References

* R. Forman, *Morse theory for cell complexes*, Advances in Mathematics **134** (1998), no. 1,
  90–145, `doi:10.1006/aima.1997.1650`.
* R. Forman, *A user's guide to discrete Morse theory*, Séminaire Lotharingien de Combinatoire
  **48** (2002), Art. B48c.
* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Mathematics
  **217** (2000), no. 1–3, 101–113, `doi:10.1016/s0012-365x(99)00258-7`.
* Shiquan Ren, Chong Wang, Chengyuan Wu, Jie Wu, *On The Discrete Morse Functions for
  Hypergraphs*, arXiv:2108.02384 (2021) (source licensed under CC BY 4.0).

## Tags

simplicial complex, discrete Morse theory, discrete gradient field, Forman theorem
-/

public section

noncomputable section

namespace PreAbstractSimplicialComplex

section DiscreteMorseFunctions

variable {V : Type*}

/-- Codimension-one cofaces $\beta \in K$ of $\alpha$ (`\alpha \subseteq \beta`,
`|\beta| = |\alpha| + 1`) satisfying $f(\beta) \le f(\alpha)$. -/
@[expose] def upperViolations (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (α : Finset V) :
    Set (Finset V) := {β | β ∈ K ∧ α ⊆ β ∧ β.card = α.card + 1 ∧ f β ≤ f α}

/-- Definitional equation for `PreAbstractSimplicialComplex.upperViolations`. -/
theorem upperViolations_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (α : Finset V) :
    K.upperViolations f α = {β | β ∈ K ∧ α ⊆ β ∧ β.card = α.card + 1 ∧ f β ≤ f α} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.upperViolations`. -/
@[simp, grind =]
theorem mem_upperViolations_iff {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ}
    {α β : Finset V} :
    β ∈ K.upperViolations f α ↔ β ∈ K ∧ α ⊆ β ∧ β.card = α.card + 1 ∧ f β ≤ f α := Iff.rfl

/-- Monotonicity of `upperViolations` in the ambient simplicial precomplex. -/
theorem upperViolations_mono {K' K : PreAbstractSimplicialComplex V} (h : K' ≤ K)
    (f : Finset V → ℝ) (α : Finset V) :
    K'.upperViolations f α ⊆ K.upperViolations f α := fun _ hβ ↦ ⟨h hβ.1, hβ.2⟩

/-- Codimension-one faces $\gamma \in K$ of $\alpha$ (`\gamma \subseteq \alpha`,
`|\gamma| + 1 = |\alpha|`) satisfying $f(\alpha) \le f(\gamma)$. -/
@[expose] def lowerViolations (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (α : Finset V) :
    Set (Finset V) := {γ | γ ∈ K ∧ γ ⊆ α ∧ γ.card + 1 = α.card ∧ f α ≤ f γ}

/-- Definitional equation for `PreAbstractSimplicialComplex.lowerViolations`. -/
theorem lowerViolations_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (α : Finset V) :
    K.lowerViolations f α = {γ | γ ∈ K ∧ γ ⊆ α ∧ γ.card + 1 = α.card ∧ f α ≤ f γ} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.lowerViolations`. -/
@[simp, grind =]
theorem mem_lowerViolations_iff {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ}
    {α γ : Finset V} :
    γ ∈ K.lowerViolations f α ↔ γ ∈ K ∧ γ ⊆ α ∧ γ.card + 1 = α.card ∧ f α ≤ f γ := Iff.rfl

/-- Monotonicity of `lowerViolations` in the ambient simplicial precomplex. -/
theorem lowerViolations_mono {K' K : PreAbstractSimplicialComplex V} (h : K' ≤ K)
    (f : Finset V → ℝ) (α : Finset V) :
    K'.lowerViolations f α ⊆ K.lowerViolations f α := fun _ hγ ↦ ⟨h hγ.1, hγ.2⟩

/-- Forman's discrete Morse condition on a simplicial precomplex $K$: at every face $\alpha \in K$,
both `K.upperViolations f α` and `K.lowerViolations f α` have extended cardinality at most $1$. -/
@[expose] def IsDiscreteMorse (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) : Prop :=
  ∀ ⦃α : Finset V⦄, α ∈ K →
    (K.upperViolations f α).encard ≤ 1 ∧ (K.lowerViolations f α).encard ≤ 1

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsDiscreteMorse`. -/
theorem isDiscreteMorse_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    K.IsDiscreteMorse f ↔ ∀ ⦃α : Finset V⦄, α ∈ K →
      (K.upperViolations f α).encard ≤ 1 ∧ (K.lowerViolations f α).encard ≤ 1 := Iff.rfl

/-- Subsingleton characterization of `IsDiscreteMorse`, free of cardinality coercions. -/
theorem isDiscreteMorse_iff_subsingleton {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ} :
    K.IsDiscreteMorse f ↔ ∀ ⦃α : Finset V⦄, α ∈ K →
      (K.upperViolations f α).Subsingleton ∧ (K.lowerViolations f α).Subsingleton := by
  simp only [isDiscreteMorse_def, Set.encard_le_one_iff_subsingleton]

/-- On a simplicial precomplex with finitely many faces, `IsDiscreteMorse` is equivalent to
`ncard ≤ 1` violation bounds. -/
theorem isDiscreteMorse_iff_ncard_of_finite {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {f : Finset V → ℝ} :
    K.IsDiscreteMorse f ↔ ∀ ⦃α : Finset V⦄, α ∈ K →
      (K.upperViolations f α).ncard ≤ 1 ∧ (K.lowerViolations f α).ncard ≤ 1 := by
  refine forall₂_congr fun α _ ↦ ?_
  have hup : (K.upperViolations f α).Finite := hfin.subset fun _ hβ ↦ hβ.1
  have hlow : (K.lowerViolations f α).Finite := hfin.subset fun _ hγ ↦ hγ.1
  rw [← hup.cast_ncard_eq, ← hlow.cast_ncard_eq]
  norm_cast

/-- On a finite vertex type, `IsDiscreteMorse` is equivalent to `ncard ≤ 1` violation bounds. -/
theorem isDiscreteMorse_iff_ncard [Finite V] {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} :
    K.IsDiscreteMorse f ↔ ∀ ⦃α : Finset V⦄, α ∈ K →
      (K.upperViolations f α).ncard ≤ 1 ∧ (K.lowerViolations f α).ncard ≤ 1 := by
  cases nonempty_fintype V
  exact isDiscreteMorse_iff_ncard_of_finite (Set.toFinite K.faces)

/-- Congruence of `IsDiscreteMorse` for two functions taking equal values on all faces of $K$. -/
theorem IsDiscreteMorse.congr {K : PreAbstractSimplicialComplex V} {f g : Finset V → ℝ}
    (hf : K.IsDiscreteMorse f) (hfg : ∀ ⦃σ : Finset V⦄, σ ∈ K → f σ = g σ) :
    K.IsDiscreteMorse g := by
  rw [isDiscreteMorse_iff_subsingleton] at hf ⊢; intro α hα
  have hup : K.upperViolations g α = K.upperViolations f α := by
    ext β; simp only [mem_upperViolations_iff]
    exact and_congr_right fun hβ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      rw [hfg hβ, hfg hα]
  have hlow : K.lowerViolations g α = K.lowerViolations f α := by
    ext γ; simp only [mem_lowerViolations_iff]
    exact and_congr_right fun hγ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      rw [hfg hα, hfg hγ]
  rw [hup, hlow]; exact hf hα

/-- Restricting a discrete Morse function from $K$ to $K' \le K$ yields a discrete Morse function
on $K'$. -/
theorem IsDiscreteMorse.mono {K' K : PreAbstractSimplicialComplex V} (h : K' ≤ K)
    {f : Finset V → ℝ} (hf : K.IsDiscreteMorse f) : K'.IsDiscreteMorse f := fun α hα ↦
  ⟨(Set.encard_le_encard (upperViolations_mono h f α)).trans (hf (h hα)).1,
    (Set.encard_le_encard (lowerViolations_mono h f α)).trans (hf (h hα)).2⟩

/-- A face $\alpha \in K$ is critical for $f$ if both its upper and lower Morse violation sets have
extended cardinality $0$. -/
@[expose] def IsCriticalSimplex (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (α : Finset V) : Prop :=
  α ∈ K ∧ (K.upperViolations f α).encard = 0 ∧ (K.lowerViolations f α).encard = 0

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsCriticalSimplex`. -/
theorem isCriticalSimplex_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (α : Finset V) : K.IsCriticalSimplex f α ↔
      α ∈ K ∧ (K.upperViolations f α).encard = 0 ∧ (K.lowerViolations f α).encard = 0 := Iff.rfl

/-- Empty-violation characterization of `IsCriticalSimplex`. -/
@[simp, grind =]
theorem isCriticalSimplex_iff_empty {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ}
    {α : Finset V} : K.IsCriticalSimplex f α ↔
      α ∈ K ∧ K.upperViolations f α = ∅ ∧ K.lowerViolations f α = ∅ := by
  simp only [isCriticalSimplex_def, Set.encard_eq_zero]

/-- On a simplicial precomplex with finitely many faces, `IsCriticalSimplex` is equivalent to
vanishing `Set.ncard` violation counts. -/
theorem isCriticalSimplex_iff_ncard_of_finite {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {f : Finset V → ℝ} {α : Finset V} : K.IsCriticalSimplex f α ↔
      α ∈ K ∧ (K.upperViolations f α).ncard = 0 ∧ (K.lowerViolations f α).ncard = 0 := by
  have hup : (K.upperViolations f α).Finite := hfin.subset fun _ hβ ↦ hβ.1
  have hlow : (K.lowerViolations f α).Finite := hfin.subset fun _ hγ ↦ hγ.1
  simp only [isCriticalSimplex_iff_empty,
    Set.ncard_eq_zero (s := K.upperViolations f α) hup,
    Set.ncard_eq_zero (s := K.lowerViolations f α) hlow]

/-- On a finite vertex type, `IsCriticalSimplex` is equivalent to vanishing `Set.ncard`
violation counts. -/
theorem isCriticalSimplex_iff_ncard [Finite V] {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {α : Finset V} : K.IsCriticalSimplex f α ↔
      α ∈ K ∧ (K.upperViolations f α).ncard = 0 ∧ (K.lowerViolations f α).ncard = 0 := by
  cases nonempty_fintype V
  exact isCriticalSimplex_iff_ncard_of_finite (Set.toFinite K.faces)

/-- The set of critical simplices of $K$ with respect to $f$. -/
@[expose] def criticalSimplices (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    Set (Finset V) := {α | K.IsCriticalSimplex f α}

/-- Definitional equation for `PreAbstractSimplicialComplex.criticalSimplices`. -/
theorem criticalSimplices_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    K.criticalSimplices f = {α | K.IsCriticalSimplex f α} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.criticalSimplices`. -/
@[simp, grind =]
theorem mem_criticalSimplices_iff {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ}
    {α : Finset V} : α ∈ K.criticalSimplices f ↔ K.IsCriticalSimplex f α := Iff.rfl

/-- Every critical simplex of $K$ is a face of $K$. -/
theorem criticalSimplices_subset_faces (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    K.criticalSimplices f ⊆ (K : Set (Finset V)) := fun _ hα ↦ hα.1

/-- Every critical simplex of $K$ belonging to $K' \le K$ remains critical in $K'$. -/
theorem criticalSimplices_inter_subset {K' K : PreAbstractSimplicialComplex V} (h : K' ≤ K)
    (f : Finset V → ℝ) :
    K.criticalSimplices f ∩ (K' : Set (Finset V)) ⊆ K'.criticalSimplices f := by
  rintro α ⟨hcrit, hαK'⟩
  rw [mem_criticalSimplices_iff, isCriticalSimplex_iff_empty] at hcrit ⊢
  exact ⟨hαK', Set.eq_empty_of_subset (upperViolations_mono h f α) hcrit.2.1,
    Set.eq_empty_of_subset (lowerViolations_mono h f α) hcrit.2.2⟩

/-- The canonical cardinality discrete Morse function $\sigma \mapsto \lvert\sigma\rvert$ on finite
subsets of $V$. -/
@[expose] def cardMorseFun (V : Type*) (σ : Finset V) : ℝ := (σ.card : ℝ)

/-- Definitional equation for `PreAbstractSimplicialComplex.cardMorseFun`. -/
theorem cardMorseFun_def (V : Type*) (σ : Finset V) : cardMorseFun V σ = (σ.card : ℝ) := rfl

/-- Evaluation of `cardMorseFun` at a finite simplex `σ`. -/
@[simp, grind =]
theorem cardMorseFun_apply (σ : Finset V) : cardMorseFun V σ = (σ.card : ℝ) := rfl

/-- Every upper Morse violation set of `cardMorseFun V` is empty. -/
@[simp]
theorem upperViolations_cardMorseFun (K : PreAbstractSimplicialComplex V) (α : Finset V) :
    K.upperViolations (cardMorseFun V) α = ∅ := by
  ext β; simp only [mem_upperViolations_iff, cardMorseFun_apply, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, hcard, hle⟩
  exact not_lt_of_ge hle (by exact_mod_cast (by omega : α.card < β.card))

/-- Every lower Morse violation set of `cardMorseFun V` is empty. -/
@[simp]
theorem lowerViolations_cardMorseFun (K : PreAbstractSimplicialComplex V) (α : Finset V) :
    K.lowerViolations (cardMorseFun V) α = ∅ := by
  ext γ; simp only [mem_lowerViolations_iff, cardMorseFun_apply, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, hcard, hle⟩
  exact not_lt_of_ge hle (by exact_mod_cast (by omega : γ.card < α.card))

/-- The cardinality function $\sigma \mapsto \lvert\sigma\rvert$ is a discrete Morse function on
every simplicial precomplex $K$. -/
theorem isDiscreteMorse_cardMorseFun (K : PreAbstractSimplicialComplex V) :
    K.IsDiscreteMorse (cardMorseFun V) := fun _ _ ↦ by simp

/-- Every face of $K$ is critical with respect to `cardMorseFun V`. -/
@[simp]
theorem criticalSimplices_cardMorseFun (K : PreAbstractSimplicialComplex V) :
    K.criticalSimplices (cardMorseFun V) = (K : Set (Finset V)) := by
  ext α; simp [SetLike.mem_coe]

/-- Forman's exclusion lemma on a simplicial precomplex: for a discrete Morse function $f$ on $K$,
no face $\alpha \in K$ can simultaneously admit both an upper and a lower Morse violation. -/
theorem not_upperViolations_and_lowerViolations_nonempty {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} (hf : K.IsDiscreteMorse f) {α : Finset V} (hα : α ∈ K) :
    ¬ ((K.upperViolations f α).Nonempty ∧ (K.lowerViolations f α).Nonempty) := by
  classical
  rintro ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
  obtain ⟨hβK, hαβ, hβcard, hfβα⟩ := mem_upperViolations_iff.mp hβ
  obtain ⟨hγK, hγα, hγcard, hfαγ⟩ := mem_lowerViolations_iff.mp hγ
  have hsdiff_pos : 0 < (β \ α).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hαβ]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hyβ, hyα⟩ := Finset.mem_sdiff.mp hy
  have hyγ : y ∉ γ := fun h ↦ hyα (hγα h)
  let α' : Finset V := insert y γ
  have hα'β : α' ⊆ β := Finset.insert_subset_iff.mpr ⟨hyβ, hγα.trans hαβ⟩
  have hα'K : α' ∈ K := (K.isRelLowerSet_faces hβK).2 hα'β (Finset.insert_nonempty y γ)
  have hα'card : α'.card = α.card := by rw [Finset.card_insert_of_notMem hyγ, hγcard]
  have hα'ne : α' ≠ α := fun h ↦ hyα (h ▸ Finset.mem_insert_self y γ)
  have hsub := isDiscreteMorse_iff_subsingleton.mp hf
  have hf_γ_lt_α' : f γ < f α' := by
    by_contra hle
    exact hα'ne ((hsub hγK).1
      ⟨hα'K, Finset.subset_insert y γ, hα'card.trans hγcard.symm, not_lt.mp hle⟩
      ⟨hα, hγα, hγcard.symm, hfαγ⟩)
  have hf_α'_lt_β : f α' < f β := by
    by_contra hle
    exact hα'ne ((hsub hβK).2 ⟨hα'K, hα'β, by omega, not_lt.mp hle⟩ ⟨hα, hαβ, hβcard.symm, hfβα⟩)
  exact lt_irrefl (f α) ((hfαγ.trans_lt hf_γ_lt_α').trans (hf_α'_lt_β.trans_le hfβα))

end DiscreteMorseFunctions

section GradientVectorFields

variable {V : Type*}

/-- A codimension-one pairing on $K$ is a set $W$ of pairs $(\alpha, \beta)$ of faces of $K$ with
$\alpha \subseteq \beta$ and $\lvert\beta\rvert = \lvert\alpha\rvert + 1$ such that each face
appears in at most one pair of $W$. -/
@[expose] def IsCodimOnePairing (K : PreAbstractSimplicialComplex V)
    (W : Set (Finset V × Finset V)) : Prop :=
  (∀ p ∈ W, p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1) ∧
    (∀ p ∈ W, ∀ q ∈ W, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsCodimOnePairing`. -/
theorem isCodimOnePairing_def (K : PreAbstractSimplicialComplex V)
    (W : Set (Finset V × Finset V)) : K.IsCodimOnePairing W ↔
      (∀ p ∈ W, p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1) ∧
        (∀ p ∈ W, ∀ q ∈ W, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q) := Iff.rfl

/-- Subset stability of `IsCodimOnePairing` in the pairing set. -/
theorem IsCodimOnePairing.subset {K : PreAbstractSimplicialComplex V}
    {W' W : Set (Finset V × Finset V)} (hW : K.IsCodimOnePairing W) (hsub : W' ⊆ W) :
    K.IsCodimOnePairing W' :=
  ⟨fun p hp ↦ hW.1 p (hsub hp), fun p hp q hq hov ↦ hW.2 p (hsub hp) q (hsub hq) hov⟩

/-- Monotonicity of `IsCodimOnePairing` when enlarging the ambient precomplex $K' \le K$. -/
theorem IsCodimOnePairing.mono_complex {K' K : PreAbstractSimplicialComplex V} (h : K' ≤ K)
    {W : Set (Finset V × Finset V)} (hW : K'.IsCodimOnePairing W) : K.IsCodimOnePairing W :=
  ⟨fun p hp ↦ ⟨h (hW.1 p hp).1, h (hW.1 p hp).2.1, (hW.1 p hp).2.2⟩, hW.2⟩

/-- Existence of a nontrivial closed Forman $W$-path
$\alpha_0, \beta_0, \alpha_1, \dots, \beta_r, \alpha_{r+1} = \alpha_0$ in $K$, where each
$(\alpha_i, \beta_i) \in W$ and $\alpha_{i+1} \in K$ is a codimension-one face of $\beta_i$
distinct from $\alpha_i$. -/
@[expose] def HasClosedFormanPath (K : PreAbstractSimplicialComplex V)
    (W : Set (Finset V × Finset V)) : Prop :=
  ∃ (r : ℕ) (α : Fin (r + 2) → Finset V) (β : Fin (r + 1) → Finset V),
    α 0 = α (Fin.last (r + 1)) ∧ ∀ i : Fin (r + 1),
      (α i.castSucc, β i) ∈ W ∧ α i.succ ∈ K ∧ α i.succ ⊆ β i ∧
        (β i).card = (α i.succ).card + 1 ∧ α i.castSucc ≠ α i.succ

/-- Definitional characterization of `PreAbstractSimplicialComplex.HasClosedFormanPath`. -/
theorem hasClosedFormanPath_def (K : PreAbstractSimplicialComplex V)
    (W : Set (Finset V × Finset V)) : K.HasClosedFormanPath W ↔
      ∃ (r : ℕ) (α : Fin (r + 2) → Finset V) (β : Fin (r + 1) → Finset V),
        α 0 = α (Fin.last (r + 1)) ∧ ∀ i : Fin (r + 1),
          (α i.castSucc, β i) ∈ W ∧ α i.succ ∈ K ∧ α i.succ ⊆ β i ∧
            (β i).card = (α i.succ).card + 1 ∧ α i.castSucc ≠ α i.succ := Iff.rfl

/-- A Forman discrete gradient vector field on $K$ is a codimension-one pairing $W$ on $K$ admitting
no nontrivial closed Forman $W$-path. -/
@[expose] def IsFormanGradientField (K : PreAbstractSimplicialComplex V)
    (W : Set (Finset V × Finset V)) : Prop :=
  K.IsCodimOnePairing W ∧ ¬ K.HasClosedFormanPath W

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsFormanGradientField`. -/
theorem isFormanGradientField_def (K : PreAbstractSimplicialComplex V)
    (W : Set (Finset V × Finset V)) :
    K.IsFormanGradientField W ↔ K.IsCodimOnePairing W ∧ ¬ K.HasClosedFormanPath W := Iff.rfl

/-- The empty pairing is a Forman gradient vector field on every simplicial precomplex. -/
theorem isFormanGradientField_empty (K : PreAbstractSimplicialComplex V) :
    K.IsFormanGradientField ∅ :=
  ⟨⟨by simp, by simp⟩, fun ⟨_, _, _, _, hstep⟩ ↦ (hstep 0).1⟩

/-- Any subset of a Forman gradient vector field is again a Forman gradient vector field. -/
theorem IsFormanGradientField.subset {K : PreAbstractSimplicialComplex V}
    {W' W : Set (Finset V × Finset V)} (hW : K.IsFormanGradientField W) (hsub : W' ⊆ W) :
    K.IsFormanGradientField W' :=
  ⟨hW.1.subset hsub, fun ⟨r, α, β, hcl, hstep⟩ ↦
    hW.2 ⟨r, α, β, hcl, fun i ↦ ⟨hsub (hstep i).1, (hstep i).2⟩⟩⟩

/-- The discrete gradient vector field $\mathrm{grad}(f)$ of a real-valued function $f$ on $K$,
consisting of all codimension-one face pairs $(\alpha, \beta)$ in $K$ with
$f(\beta) \le f(\alpha)$. -/
@[expose] def gradField (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    Set (Finset V × Finset V) :=
  {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1}

/-- Definitional equation for `PreAbstractSimplicialComplex.gradField`. -/
theorem gradField_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    K.gradField f =
      {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.gradField`. -/
@[simp, grind =]
theorem mem_gradField_iff {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ}
    {p : Finset V × Finset V} : p ∈ K.gradField f ↔
      p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1 := Iff.rfl

/-- Restricting the discrete gradient field of $f$ on $K$ to pairs of faces of $K' \le K$ recovers
the discrete gradient field of $f$ on $K'$. -/
theorem gradField_inter_of_le {K' K : PreAbstractSimplicialComplex V} (h : K' ≤ K)
    (f : Finset V → ℝ) :
    K.gradField f ∩ ((K' : Set (Finset V)) ×ˢ (K' : Set (Finset V))) = K'.gradField f := by
  ext ⟨α, β⟩; simp only [Set.mem_inter_iff, mem_gradField_iff, Set.mem_prod, SetLike.mem_coe]
  exact ⟨fun ⟨⟨_, _, hsub, hcard, hle⟩, hα', hβ'⟩ ↦ ⟨hα', hβ', hsub, hcard, hle⟩,
    fun ⟨hα', hβ', hsub, hcard, hle⟩ ↦ ⟨⟨h hα', h hβ', hsub, hcard, hle⟩, hα', hβ'⟩⟩

/-- Monotonicity of `gradField` in the ambient simplicial precomplex. -/
theorem gradField_mono {K' K : PreAbstractSimplicialComplex V} (h : K' ≤ K) (f : Finset V → ℝ) :
    K'.gradField f ⊆ K.gradField f := by
  rw [← gradField_inter_of_le h f]; exact Set.inter_subset_left

/-- A face $\alpha \in K$ is critical for $f$ iff it belongs to no pair of `K.gradField f`. -/
theorem mem_criticalSimplices_iff_forall_notMem_gradField {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {α : Finset V} : α ∈ K.criticalSimplices f ↔
      α ∈ K ∧ (∀ β, (α, β) ∉ K.gradField f) ∧ (∀ γ, (γ, α) ∉ K.gradField f) := by
  rw [mem_criticalSimplices_iff, isCriticalSimplex_iff_empty]
  refine and_congr_right fun hα ↦ ?_
  simp only [Set.eq_empty_iff_forall_notMem, mem_upperViolations_iff, mem_lowerViolations_iff,
    mem_gradField_iff]
  exact ⟨fun ⟨hup, hlow⟩ ↦ ⟨fun β hβ ↦ hup β ⟨hβ.2.1, hβ.2.2⟩,
    fun γ hγ ↦ hlow γ ⟨hγ.1, hγ.2.2.1, hγ.2.2.2.1.symm, hγ.2.2.2.2⟩⟩,
    fun ⟨hup, hlow⟩ ↦ ⟨fun β hβ ↦ hup β ⟨hα, hβ.1, hβ.2⟩,
      fun γ hγ ↦ hlow γ ⟨hγ.1, hα, hγ.2.1, hγ.2.2.1.symm, hγ.2.2.2⟩⟩⟩

/-- The discrete gradient field of `cardMorseFun V` is empty. -/
@[simp]
theorem gradField_cardMorseFun (K : PreAbstractSimplicialComplex V) :
    K.gradField (cardMorseFun V) = ∅ := by
  ext ⟨α, β⟩; simp only [mem_gradField_iff, cardMorseFun_apply, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, -, hcard, hle⟩
  exact not_lt_of_ge hle (by exact_mod_cast (by omega : α.card < β.card))

/-- For any discrete Morse function $f$ on $K$, `K.gradField f` is a codimension-one pairing. -/
theorem IsDiscreteMorse.isCodimOnePairing_gradField {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} (hf : K.IsDiscreteMorse f) : K.IsCodimOnePairing (K.gradField f) := by
  have hsub := isDiscreteMorse_iff_subsingleton.mp hf
  refine ⟨fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩, ?_⟩
  rintro ⟨α₁, β₁⟩ hp ⟨α₂, β₂⟩ hq hov
  simp only [mem_gradField_iff] at hp hq
  rcases hov with h11 | h12 | h21 | h22
  · subst h11
    exact Prod.ext rfl ((hsub hp.1).1
      ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩ ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩)
  · subst h12
    exact (not_upperViolations_and_lowerViolations_nonempty hf hp.1
      ⟨⟨β₁, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩,
       ⟨α₂, hq.1, hq.2.2.1, hq.2.2.2.1.symm, hq.2.2.2.2⟩⟩).elim
  · subst h21
    exact (not_upperViolations_and_lowerViolations_nonempty hf hp.2.1
      ⟨⟨β₂, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩,
       ⟨α₁, hp.1, hp.2.2.1, hp.2.2.2.1.symm, hp.2.2.2.2⟩⟩).elim
  · subst h22
    exact Prod.ext ((hsub hp.2.1).2
      ⟨hp.1, hp.2.2.1, hp.2.2.2.1.symm, hp.2.2.2.2⟩
      ⟨hq.1, hq.2.2.1, hq.2.2.2.1.symm, hq.2.2.2.2⟩) rfl

/-- For any discrete Morse function $f$ on $K$, `K.gradField f` is a Forman discrete gradient
vector field on $K$: values of $f$ strictly decrease along every nontrivial Forman path. -/
theorem IsDiscreteMorse.isFormanGradientField_gradField {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} (hf : K.IsDiscreteMorse f) : K.IsFormanGradientField (K.gradField f) := by
  refine ⟨hf.isCodimOnePairing_gradField, fun ⟨r, α, β, hclosed, hstep⟩ ↦ ?_⟩
  have hsub := isDiscreteMorse_iff_subsingleton.mp hf
  have hdec : ∀ i : Fin (r + 1), f (α i.succ) < f (α i.castSucc) := fun i ↦ by
    obtain ⟨hw, hαsuccK, hsub_i, hcard_i, hne_i⟩ := hstep i
    rw [mem_gradField_iff] at hw
    have hlt : f (α i.succ) < f (β i) := by
      by_contra hle
      exact hne_i ((hsub hw.2.1).2 ⟨hw.1, hw.2.2.1, hw.2.2.2.1.symm, hw.2.2.2.2⟩
        ⟨hαsuccK, hsub_i, hcard_i.symm, not_lt.mp hle⟩)
    exact hlt.trans_le hw.2.2.2.2
  have hlt_zero : ∀ k : Fin (r + 2), k ≠ 0 → f (α k) < f (α 0) :=
    Fin.induction (fun h ↦ (h rfl).elim) fun i ih _ ↦ by
      by_cases hi : i = 0
      · exact hi ▸ hdec 0
      · exact (hdec i).trans (ih (Fin.castSucc_ne_zero_iff.mpr hi))
  exact lt_irrefl (f (α 0)) (hclosed ▸ hlt_zero (Fin.last (r + 1)) (Fin.last_pos.ne'))

end GradientVectorFields

section ModifiedHasseAndEquivalence

variable {V : Type*}

/-- Forman's modified Hasse digraph step relation on the bundled faces `TauCeti.SetLike.Face K`
with respect to a pairing $W$: either $(x, y) \in W$ is an upward reversed arrow, or $y$ is an
unpaired codimension-one face of $x$ (`(y, x) \notin W`) giving a downward Hasse arrow. -/
@[expose] def FormanStep (K : PreAbstractSimplicialComplex V) (W : Set (Finset V × Finset V))
    (x y : TauCeti.SetLike.Face K) : Prop :=
  (x.val, y.val) ∈ W ∨ (y.val ⊆ x.val ∧ x.val.card = y.val.card + 1 ∧ (y.val, x.val) ∉ W)

/-- Definitional characterization of `PreAbstractSimplicialComplex.FormanStep`. -/
theorem formanStep_def (K : PreAbstractSimplicialComplex V) (W : Set (Finset V × Finset V))
    (x y : TauCeti.SetLike.Face K) : K.FormanStep W x y ↔
      (x.val, y.val) ∈ W ∨ (y.val ⊆ x.val ∧ x.val.card = y.val.card + 1 ∧ (y.val, x.val) ∉ W) :=
        Iff.rfl

private lemma exists_fin_chain_of_transGen {X : Type*} {R : X → X → Prop} {x y : X}
    (h : Relation.TransGen R x y) : ∃ (m : ℕ) (g : Fin (m + 2) → X),
      g 0 = x ∧ g (Fin.last (m + 1)) = y ∧ ∀ i : Fin (m + 1), R (g i.castSucc) (g i.succ) := by
  induction h with
  | @single b hxy =>
    refine ⟨0, fun i ↦ if i.val = 0 then x else b, rfl, by simp, fun i ↦ ?_⟩
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    simpa only [Fin.val_castSucc, hi, ↓reduceIte, Fin.val_succ, zero_add, one_ne_zero] using hxy
  | @tail b c _ hbc ih =>
    obtain ⟨m, g, hg0, hglast, hstep⟩ := ih
    refine ⟨m + 1, fun k ↦ if hk : k.val < m + 2 then g ⟨k.val, hk⟩ else c,
      by simp [hg0], by simp, fun i ↦ ?_⟩
    by_cases hi : i.val < m + 1
    · have hi1 : i.val < m + 2 := by omega
      have hi2 : i.val + 1 < m + 2 := by omega
      simp only [Fin.val_castSucc, hi1, ↓reduceDIte, Fin.val_succ, hi2]
      exact hstep ⟨i.val, hi⟩
    · have hi_eq : i.val = m + 1 := by have := i.isLt; omega
      have hlast_eq : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
      simpa only [Fin.val_castSucc, hi_eq, Nat.lt_succ_self, ↓reduceDIte, Fin.val_succ,
        lt_self_iff_false, hlast_eq, hglast] using hbc

private lemma exists_periodic_walk_of_transGen_self {X : Type*} {R : X → X → Prop} {x : X}
    (h : Relation.TransGen R x x) : ∃ (m : ℕ) (c : ℕ → X),
      (∀ k, c (k + (m + 1)) = c k) ∧ (∀ k, R (c k) (c (k + 1))) := by
  obtain ⟨m, g, hg0, hglast, hstep⟩ := exists_fin_chain_of_transGen h
  let P : ℕ := m + 1
  have hP : 0 < P := Nat.succ_pos m
  let c : ℕ → X := fun k ↦ g (⟨k % P, Nat.mod_lt k hP⟩ : Fin P).castSucc
  refine ⟨m, c, fun k ↦ by dsimp only [c, P]; simp [Nat.add_mod_right], fun k ↦ ?_⟩
  dsimp only [c]
  let r : ℕ := k % P
  have hr : r < P := Nat.mod_lt k hP
  let i : Fin P := ⟨r, hr⟩
  have hk_div : k = P * (k / P) + r := (Nat.div_add_mod k P).symm
  by_cases hr1 : r + 1 < P
  · have hmod : (k + 1) % P = r + 1 := by
      have : k + 1 = (r + 1) + P * (k / P) := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
    have hsucc_eq : (⟨(k + 1) % P, Nat.mod_lt _ hP⟩ : Fin P).castSucc = i.succ := by
      ext; simp [i, hmod]
    rw [hsucc_eq]; exact hstep i
  · have hrP : r + 1 = P := by omega
    have hmod : (k + 1) % P = 0 := by
      have : k + 1 = P * (k / P + 1) := by rw [Nat.mul_succ]; omega
      rw [this, Nat.mul_mod_right]
    have hi_succ : i.succ = Fin.last P := by ext; simp [i, P] at hrP ⊢; omega
    have h0 : (⟨(k + 1) % P, Nat.mod_lt _ hP⟩ : Fin P).castSucc = 0 := by ext; simp [hmod]
    rw [h0, hg0, ← hglast, ← hi_succ]; exact hstep i

private lemma transGen_formanStep_self_of_hasClosedFormanPath
    {K : PreAbstractSimplicialComplex V} {W : Set (Finset V × Finset V)}
    (hW : K.IsCodimOnePairing W) (hpath : K.HasClosedFormanPath W) :
    ∃ x : TauCeti.SetLike.Face K, Relation.TransGen (K.FormanStep W) x x := by
  obtain ⟨r, α, β, hclosed, hstep⟩ := hpath
  have hα_mem : ∀ j : Fin (r + 2), α j ∈ K :=
    Fin.cases (hW.1 _ (hstep 0).1).1 (fun i ↦ (hstep i).2.1)
  let A : Fin (r + 2) → TauCeti.SetLike.Face K := fun j ↦ ⟨α j, hα_mem j⟩
  let B : Fin (r + 1) → TauCeti.SetLike.Face K := fun i ↦ ⟨β i, (hW.1 _ (hstep i).1).2.1⟩
  have htwo : ∀ i : Fin (r + 1),
      Relation.TransGen (K.FormanStep W) (A i.castSucc) (A i.succ) := fun i ↦ by
    obtain ⟨hw, -, hsub, hcard, hne⟩ := hstep i
    have hs1 : K.FormanStep W (A i.castSucc) (B i) := Or.inl hw
    have hnotW : ((A i.succ).val, (B i).val) ∉ W := fun hmem ↦
      hne (congrArg Prod.fst (hW.2 _ hw _ hmem (Or.inr (Or.inr (Or.inr rfl)))))
    exact Relation.TransGen.tail (Relation.TransGen.single hs1) (Or.inr ⟨hsub, hcard, hnotW⟩)
  have hreach : ∀ j : Fin (r + 2), j ≠ 0 → Relation.TransGen (K.FormanStep W) (A 0) (A j) :=
    Fin.induction (fun h ↦ (h rfl).elim) fun i ih _ ↦ by
      by_cases hi : i = 0
      · exact hi ▸ htwo 0
      · exact (ih (Fin.castSucc_ne_zero_iff.mpr hi)).trans (htwo i)
  have hAeq : A (Fin.last (r + 1)) = A 0 := Subtype.ext hclosed.symm
  exact ⟨A 0, hAeq ▸ hreach (Fin.last (r + 1)) (Fin.last_pos.ne')⟩

private lemma hasClosedFormanPath_of_transGen_formanStep_self
    {K : PreAbstractSimplicialComplex V} {W : Set (Finset V × Finset V)}
    (hW : K.IsCodimOnePairing W) {x : TauCeti.SetLike.Face K}
    (hcyc : Relation.TransGen (K.FormanStep W) x x) : K.HasClosedFormanPath W := by
  -- Step 1: Unfold the cycle to a periodic walk and shift to a minimum-cardinality start.
  obtain ⟨m, c, hc_per, hc_step⟩ := exists_periodic_walk_of_transGen_self hcyc
  let P : ℕ := m + 1
  have hP : 0 < P := Nat.succ_pos m
  obtain ⟨k₀, -, hk₀_min⟩ :=
    (Finset.range P).exists_min_image (fun k ↦ (c k).val.card) ⟨0, Finset.mem_range.mpr hP⟩
  have hc_mod : ∀ n : ℕ, c n = c (n % P) := fun n ↦ by
    have hdiv : ∀ q r : ℕ, c (r + P * q) = c r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        have : r + P * (q + 1) = (r + P * q) + P := by rw [Nat.mul_succ]; omega
        rw [this, hc_per, ih]
    conv_lhs => rw [← Nat.mod_add_div n P]
    exact hdiv (n / P) (n % P)
  let d : ℕ → TauCeti.SetLike.Face K := fun t ↦ c (k₀ + t)
  have hd_per : ∀ t : ℕ, d (t + P) = d t := fun t ↦ by dsimp only [d]; rw [← add_assoc, hc_per]
  have hd_step : ∀ t : ℕ, K.FormanStep W (d t) (d (t + 1)) := fun t ↦ by
    dsimp only [d]; rw [← add_assoc]; exact hc_step (k₀ + t)
  let L : ℕ := (d 0).val.card
  have hd_min : ∀ t : ℕ, L ≤ (d t).val.card := fun t ↦ by
    dsimp only [L, d]; rw [hc_mod (k₀ + t)]
    exact hk₀_min ((k₀ + t) % P) (Finset.mem_range.mpr (Nat.mod_lt _ hP))
  -- Step 2: Prove by induction that even-indexed steps strictly alternate up in `W` and down.
  have hpair_step : ∀ t : ℕ, (d (2 * t)).val.card = L →
      ((d (2 * t)).val, (d (2 * t + 1)).val) ∈ W ∧ (d (2 * t + 2)).val ⊆ (d (2 * t + 1)).val ∧
        (d (2 * t + 1)).val.card = (d (2 * t + 2)).val.card + 1 ∧
        (d (2 * t)).val ≠ (d (2 * t + 2)).val ∧ (d (2 * (t + 1))).val.card = L := by
    intro t ht
    have huv : ((d (2 * t)).val, (d (2 * t + 1)).val) ∈ W := by
      rcases hd_step (2 * t) with hup | ⟨_, hdown_card, _⟩
      · exact hup
      · have := hd_min (2 * t + 1); omega
    have hv_card : (d (2 * t + 1)).val.card = L + 1 := by rw [(hW.1 _ huv).2.2.2, ht]
    rcases hd_step (2 * t + 1) with hvwW | ⟨hsub, hcard, hnotW⟩
    · exfalso
      have heq_val : (d (2 * t)).val = (d (2 * t + 1)).val :=
        congrArg Prod.fst (hW.2 _ huv _ hvwW (Or.inr (Or.inr (Or.inl rfl))))
      have heq_card : (d (2 * t)).val.card = (d (2 * t + 1)).val.card :=
        congrArg Finset.card heq_val
      omega
    · change (d (2 * t + 1)).val.card = (d (2 * t + 2)).val.card + 1 at hcard
      refine ⟨huv, hsub, hcard, fun heq ↦ hnotW (heq ▸ huv), ?_⟩
      change (d (2 * t + 2)).val.card = L; omega
  have hd_even_card : ∀ t : ℕ, (d (2 * t)).val.card = L := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => exact (hpair_step t ih).2.2.2.2
  -- Step 3: Extract a closed Forman path of length `m` using `2 * P`-periodicity.
  refine ⟨m, fun j ↦ (d (2 * j.val)).val, fun i ↦ (d (2 * i.val + 1)).val, ?_, fun i ↦ ?_⟩
  · simp only [Fin.val_zero, mul_zero, Fin.val_last]
    have h2P : d (2 * P) = d 0 := by
      have : 2 * P = (0 + P) + P := by omega
      rw [this, hd_per, hd_per]
    exact congrArg Subtype.val h2P.symm
  · obtain ⟨huv, hsub, hcard, hne, -⟩ := hpair_step i.val (hd_even_card i.val)
    have hidx : 2 * (i.succ : ℕ) = 2 * i.val + 2 := by rw [Fin.val_succ]; omega
    simp only [Fin.val_castSucc, hidx]
    exact ⟨huv, (d (2 * i.val + 2)).property, hsub, hcard, hne⟩

/-- Forman's modified Hasse acyclicity characterization: a codimension-one pairing $W$ on $K$ is a
Forman discrete gradient vector field iff `Relation.TransGen (K.FormanStep W)` is irreflexive. -/
theorem isFormanGradientField_iff_irrefl_transGen_formanStep
    {K : PreAbstractSimplicialComplex V} {W : Set (Finset V × Finset V)}
    (hW : K.IsCodimOnePairing W) :
    K.IsFormanGradientField W ↔ Std.Irrefl (Relation.TransGen (K.FormanStep W)) := by
  rw [isFormanGradientField_def]
  refine ⟨fun ⟨_, hnopath⟩ ↦ ⟨fun x hxx ↦
      hnopath (hasClosedFormanPath_of_transGen_formanStep_self hW hxx)⟩,
    fun hirr ↦ ⟨hW, fun hpath ↦ ?_⟩⟩
  obtain ⟨x, hxx⟩ := transGen_formanStep_self_of_hasClosedFormanPath hW hpath
  exact hirr.irrefl x hxx

/-- Universal-quantifier form of Forman's modified Hasse acyclicity theorem. -/
theorem isFormanGradientField_iff_forall_not_transGen_formanStep_self
    {K : PreAbstractSimplicialComplex V} {W : Set (Finset V × Finset V)}
    (hW : K.IsCodimOnePairing W) : K.IsFormanGradientField W ↔
      ∀ x : TauCeti.SetLike.Face K, ¬ Relation.TransGen (K.FormanStep W) x x := by
  rw [isFormanGradientField_iff_irrefl_transGen_formanStep hW]
  exact ⟨fun h x ↦ h.irrefl x, fun h ↦ ⟨h⟩⟩

/-- Every Forman discrete gradient vector field on $K$ admits no directed cycle in the modified
Hasse digraph on `TauCeti.SetLike.Face K`. -/
theorem forall_not_transGen_formanStep_self {K : PreAbstractSimplicialComplex V}
    {W : Set (Finset V × Finset V)} (hW : K.IsFormanGradientField W)
    (x : TauCeti.SetLike.Face K) : ¬ Relation.TransGen (K.FormanStep W) x x :=
  (isFormanGradientField_iff_forall_not_transGen_formanStep_self hW.1).mp hW x

/-- Forman's equivalence theorem on finite simplicial precomplexes: $W$ is the discrete gradient
field of some discrete Morse function on $K$ iff $W$ is a Forman discrete gradient vector field. -/
theorem exists_isDiscreteMorse_gradField_eq_iff_of_finite
    {K : PreAbstractSimplicialComplex V} (hfin : K.faces.Finite)
    (W : Set (Finset V × Finset V)) :
    (∃ f : Finset V → ℝ, K.IsDiscreteMorse f ∧ K.gradField f = W) ↔
      K.IsFormanGradientField W := by
  refine ⟨fun ⟨f, hf, hgrad⟩ ↦ hgrad ▸ hf.isFormanGradientField_gradField, fun hgrad ↦ ?_⟩
  classical
  -- Step 1: Define `f` on `K` as the cardinality of the forward reachability set in `FormanStep`.
  have hW : K.IsCodimOnePairing W := hgrad.1
  have hirr := forall_not_transGen_formanStep_self hgrad
  have hXfin : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
  let reachSet (x : TauCeti.SetLike.Face K) : Set (TauCeti.SetLike.Face K) :=
    {y | y = x ∨ Relation.TransGen (K.FormanStep W) x y}
  let f : Finset V → ℝ := fun σ ↦ if h : σ ∈ K then ((reachSet ⟨σ, h⟩).ncard : ℝ) else 0
  have hf_face : ∀ x : TauCeti.SetLike.Face K, f x.val = ((reachSet x).ncard : ℝ) :=
    fun x ↦ by simp [f, x.property]
  -- Step 2: Acyclicity makes `f` strictly decrease along every modified Hasse step.
  have hf_step : ∀ {x y : TauCeti.SetLike.Face K}, K.FormanStep W x y → f y.val < f x.val := by
    intro x y hxy
    have hsub : reachSet y ⊆ reachSet x := by
      rintro z (rfl | hyz)
      · exact Or.inr (Relation.TransGen.single hxy)
      · exact Or.inr ((Relation.TransGen.single hxy).trans hyz)
    have hnotsub : ¬ reachSet x ⊆ reachSet y := fun hxy_sub ↦ by
      rcases hxy_sub (Or.inl rfl) with rfl | hyx
      · exact hirr x (Relation.TransGen.single hxy)
      · exact hirr x ((Relation.TransGen.single hxy).trans hyx)
    rw [hf_face x, hf_face y]
    exact_mod_cast Set.ncard_lt_ncard
      (ssubset_iff_subset_not_subset.mpr ⟨hsub, hnotsub⟩) (Set.toFinite (reachSet x))
  -- Step 3: Deduce `gradField f = W` and verify the subsingleton Morse bounds from `W`.
  have hgrad_eq : K.gradField f = W := by
    ext ⟨α, β⟩; simp only [mem_gradField_iff]
    refine ⟨fun ⟨hα, hβ, hsub, hcard, hle⟩ ↦ ?_, fun hp ↦ ?_⟩
    · by_contra hnotW
      exact not_lt_of_ge hle (hf_step (x := ⟨β, hβ⟩) (y := ⟨α, hα⟩) (Or.inr ⟨hsub, hcard, hnotW⟩))
    · obtain ⟨hα, hβ, hsub, hcard⟩ := hW.1 (α, β) hp
      exact ⟨hα, hβ, hsub, hcard, (hf_step (x := ⟨α, hα⟩) (y := ⟨β, hβ⟩) (Or.inl hp)).le⟩
  have hf_morse : K.IsDiscreteMorse f := by
    rw [isDiscreteMorse_iff_subsingleton]; intro α hα
    refine ⟨fun β₁ hβ₁ β₂ hβ₂ ↦ ?_, fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_⟩
    · have hp₁ : (α, β₁) ∈ W := hgrad_eq ▸ ⟨hα, hβ₁.1, hβ₁.2.1, hβ₁.2.2.1, hβ₁.2.2.2⟩
      have hp₂ : (α, β₂) ∈ W := hgrad_eq ▸ ⟨hα, hβ₂.1, hβ₂.2.1, hβ₂.2.2.1, hβ₂.2.2.2⟩
      exact congrArg Prod.snd (hW.2 _ hp₁ _ hp₂ (Or.inl rfl))
    · have hp₁ : (γ₁, α) ∈ W := hgrad_eq ▸ ⟨hγ₁.1, hα, hγ₁.2.1, hγ₁.2.2.1.symm, hγ₁.2.2.2⟩
      have hp₂ : (γ₂, α) ∈ W := hgrad_eq ▸ ⟨hγ₂.1, hα, hγ₂.2.1, hγ₂.2.2.1.symm, hγ₂.2.2.2⟩
      exact congrArg Prod.fst (hW.2 _ hp₁ _ hp₂ (Or.inr (Or.inr (Or.inr rfl))))
  exact ⟨f, hf_morse, hgrad_eq⟩

/-- Forman's equivalence theorem over a finite ambient vertex type. -/
theorem exists_isDiscreteMorse_gradField_eq_iff [Finite V]
    {K : PreAbstractSimplicialComplex V} (W : Set (Finset V × Finset V)) :
    (∃ f : Finset V → ℝ, K.IsDiscreteMorse f ∧ K.gradField f = W) ↔
      K.IsFormanGradientField W := by
  cases nonempty_fintype V
  exact exists_isDiscreteMorse_gradField_eq_iff_of_finite (Set.toFinite K.faces) W

end ModifiedHasseAndEquivalence

section HollowTriangleWitnesses

/-- The hollow triangle (boundary of the $2$-simplex) on `Fin 3`, consisting of all nonempty proper
subsets of `Finset.univ : Finset (Fin 3)`. -/
@[expose] def hollowTriangle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {σ : Finset (Fin 3) | σ.Nonempty ∧ σ ⊂ Finset.univ}
  isRelLowerSet_faces := fun {_} hσ ↦ ⟨hσ.1, fun _ hτσ hτ ↦ ⟨hτ, hτσ.trans_lt hσ.2⟩⟩

/-- Definitional equation for the face set of `hollowTriangle`. -/
theorem hollowTriangle_faces :
    hollowTriangle.faces = {σ : Finset (Fin 3) | σ.Nonempty ∧ σ ⊂ Finset.univ} := rfl

/-- Membership characterization for `hollowTriangle`. -/
@[simp, grind =]
theorem mem_hollowTriangle_iff {σ : Finset (Fin 3)} :
    σ ∈ hollowTriangle ↔ σ.Nonempty ∧ σ ⊂ Finset.univ := Iff.rfl

/-- Forman's cyclic $3$-pair matching on `hollowTriangle`, pairing each vertex with its clockwise
incident edge: `({0}, {0, 1})`, `({1}, {1, 2})`, and `({2}, {0, 2})`. -/
@[expose] def cyclicTrianglePairing : Set (Finset (Fin 3) × Finset (Fin 3)) :=
  {({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})}

/-- Definitional equation for `PreAbstractSimplicialComplex.cyclicTrianglePairing`. -/
theorem cyclicTrianglePairing_def :
    cyclicTrianglePairing = {({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})} := rfl

/-- Membership characterization for `cyclicTrianglePairing`. -/
@[simp, grind =]
theorem mem_cyclicTrianglePairing_iff {p : Finset (Fin 3) × Finset (Fin 3)} :
    p ∈ cyclicTrianglePairing ↔
      p = ({0}, {0, 1}) ∨ p = ({1}, {1, 2}) ∨ p = ({2}, {0, 2}) := Iff.rfl

/-- The cyclic $3$-pair matching on `hollowTriangle` is a valid codimension-one pairing. -/
theorem isCodimOnePairing_cyclicTrianglePairing :
    hollowTriangle.IsCodimOnePairing cyclicTrianglePairing := by
  rw [isCodimOnePairing_def]; constructor
  · rintro p (rfl | rfl | rfl) <;>
      simp only [mem_hollowTriangle_iff, ssubset_iff_subset_ne, Finset.subset_univ, true_and] <;>
      decide
  · rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) <;> decide

/-- The cyclic $3$-pair matching on `hollowTriangle` admits the closed Forman path
`{0} → {0, 1} → {1} → {1, 2} → {2} → {0, 2} → {0}`. -/
theorem hasClosedFormanPath_cyclicTrianglePairing :
    hollowTriangle.HasClosedFormanPath cyclicTrianglePairing := by
  refine ⟨2, fun j ↦ match j with | 0 => {0} | 1 => {1} | 2 => {2} | _ => {0},
    fun i ↦ match i with | 0 => {0, 1} | 1 => {1, 2} | _ => {0, 2}, rfl, ?_⟩
  simp only [mem_cyclicTrianglePairing_iff, mem_hollowTriangle_iff, ssubset_iff_subset_ne,
    Finset.subset_univ, true_and]
  decide

/-- `cyclicTrianglePairing` is not a Forman discrete gradient vector field on `hollowTriangle`. -/
theorem not_isFormanGradientField_cyclicTrianglePairing :
    ¬ hollowTriangle.IsFormanGradientField cyclicTrianglePairing :=
  fun h ↦ h.2 hasClosedFormanPath_cyclicTrianglePairing

/-- No discrete Morse function on `hollowTriangle` realizes `cyclicTrianglePairing`. -/
theorem not_exists_isDiscreteMorse_gradField_eq_cyclicTrianglePairing :
    ¬ ∃ f : Finset (Fin 3) → ℝ,
      hollowTriangle.IsDiscreteMorse f ∧ hollowTriangle.gradField f = cyclicTrianglePairing := by
  rw [exists_isDiscreteMorse_gradField_eq_iff]
  exact not_isFormanGradientField_cyclicTrianglePairing

/-- Acyclic $2$-pair matching on `hollowTriangle` obtained by deleting `({2}, {0, 2})`. -/
@[expose] def acyclicTrianglePairing : Set (Finset (Fin 3) × Finset (Fin 3)) :=
  {({0}, {0, 1}), ({1}, {1, 2})}

/-- Definitional equation for `PreAbstractSimplicialComplex.acyclicTrianglePairing`. -/
theorem acyclicTrianglePairing_def :
    acyclicTrianglePairing = {({0}, {0, 1}), ({1}, {1, 2})} := rfl

/-- Membership characterization for `acyclicTrianglePairing`. -/
@[simp, grind =]
theorem mem_acyclicTrianglePairing_iff {p : Finset (Fin 3) × Finset (Fin 3)} :
    p ∈ acyclicTrianglePairing ↔ p = ({0}, {0, 1}) ∨ p = ({1}, {1, 2}) := Iff.rfl

/-- `acyclicTrianglePairing` is a codimension-one pairing on `hollowTriangle`. -/
theorem isCodimOnePairing_acyclicTrianglePairing :
    hollowTriangle.IsCodimOnePairing acyclicTrianglePairing :=
  isCodimOnePairing_cyclicTrianglePairing.subset fun _ hp ↦
    hp.elim Or.inl (fun h ↦ Or.inr (Or.inl h))

private lemma rk_step_acyclic : ∀ τ : Finset (Fin 3),
    (τ ⊆ {0, 1} → ({0, 1} : Finset (Fin 3)).card = τ.card + 1 → {0} ≠ τ → τ.Nonempty →
      (if τ = {0} then 2 else if τ = {1} then 1 else 0) < 2) ∧
    (τ ⊆ {1, 2} → ({1, 2} : Finset (Fin 3)).card = τ.card + 1 → {1} ≠ τ → τ.Nonempty →
      (if τ = {0} then 2 else if τ = {1} then 1 else 0) < 1) := by decide

/-- `acyclicTrianglePairing` is a Forman discrete gradient vector field on `hollowTriangle`. -/
theorem isFormanGradientField_acyclicTrianglePairing :
    hollowTriangle.IsFormanGradientField acyclicTrianglePairing := by
  refine ⟨isCodimOnePairing_acyclicTrianglePairing, fun ⟨r, α, β, hclosed, hstep⟩ ↦ ?_⟩
  let rk (σ : Finset (Fin 3)) : ℕ := if σ = {0} then 2 else if σ = {1} then 1 else 0
  have hdec : ∀ i : Fin (r + 1), rk (α i.succ) < rk (α i.castSucc) := fun i ↦ by
    obtain ⟨hw, hmem, hsub, hcard, hne⟩ := hstep i
    rcases mem_acyclicTrianglePairing_iff.mp hw with h0 | h1
    · obtain ⟨hα, hβ⟩ := Prod.mk.inj h0; rw [hβ] at hsub hcard; rw [hα] at hne
      have hrk0 : rk (α i.castSucc) = 2 := by dsimp only [rk]; rw [hα]; decide
      rw [hrk0]; exact (rk_step_acyclic (α i.succ)).1 hsub hcard hne hmem.1
    · obtain ⟨hα, hβ⟩ := Prod.mk.inj h1; rw [hβ] at hsub hcard; rw [hα] at hne
      have hrk1 : rk (α i.castSucc) = 1 := by dsimp only [rk]; rw [hα]; decide
      rw [hrk1]; exact (rk_step_acyclic (α i.succ)).2 hsub hcard hne hmem.1
  have hlt_zero : ∀ k : Fin (r + 2), k ≠ 0 → rk (α k) < rk (α 0) :=
    Fin.induction (fun h ↦ (h rfl).elim) fun i ih _ ↦ by
      by_cases hi : i = 0
      · exact hi ▸ hdec 0
      · exact (hdec i).trans (ih (Fin.castSucc_ne_zero_iff.mpr hi))
  exact Nat.lt_irrefl (rk (α 0)) (hclosed ▸ hlt_zero (Fin.last (r + 1)) (Fin.last_pos.ne'))

/-- `acyclicTrianglePairing` is realized as the gradient field of a discrete Morse function on
`hollowTriangle`. -/
theorem exists_isDiscreteMorse_gradField_eq_acyclicTrianglePairing :
    ∃ f : Finset (Fin 3) → ℝ,
      hollowTriangle.IsDiscreteMorse f ∧ hollowTriangle.gradField f = acyclicTrianglePairing :=
  (exists_isDiscreteMorse_gradField_eq_iff acyclicTrianglePairing).mpr
    isFormanGradientField_acyclicTrianglePairing

end HollowTriangleWitnesses

end PreAbstractSimplicialComplex
