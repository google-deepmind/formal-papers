module

public import PaperLib.Logic.Modal.Bisimulation
public import PaperLib.Logic.Modal.StandardTranslation

/-!
# Modal Saturation, the Hennessy–Milner Theorem, and First-Order Saturation

This module develops converse bisimulation invariance and model-theoretic saturation bridges for
classical relational Kripke structures on `SetRel` and `Digraph` over an arbitrary variable type
$K$:
- Local satisfiability (`ModalFormula.SatisfiableIn`), finite satisfiability
  (`ModalFormula.FinitelySatisfiableIn`), image-finiteness (`SetRel.IsImageFinite`,
  `Digraph.IsImageFinite`), modal saturation (`SetRel.IsModallySaturated`,
  `Digraph.IsModallySaturated`), implication from image-finiteness to modal saturation, and closure
  under disjoint unions (`SetRel.IsImageFinite.disjUnion`, `SetRel.IsModallySaturated.disjUnion`).
- The Hennessy–Milner theorem across and within modally saturated and image-finite relational
  Kripke structures and directed graphs
  (`SetRel.IsModallySaturated.isBisimulationBetween_modalEquiv`,
  `SetRel.IsModallySaturated.bisimilarBetween_iff_modalEquiv`,
  `SetRel.IsModallySaturated.bisimilar_iff_modalEquiv`,
  `SetRel.IsImageFinite.bisimilar_iff_modalEquiv`,
  `Digraph.IsModallySaturated.bisimilar_iff_modalEquiv`,
  `Digraph.IsImageFinite.bisimilar_iff_modalEquiv`).
- Bounded $m$-step bisimilarity (`SetRel.BoundedBisimilar`), modal-depth invariance
  (`SetRel.BoundedBisimilar.satisfies_iff_of_modalDepth_le`), and the infinite-branching tree
  counterexample (`InfBranchWorld`, `InfBranchWorld.rel`, `SetRel.exists_modalEquiv_not_bisimilar`).
- First-order $\aleph_0$-saturation implies modal saturation via the standard translation
  (`SetRel.IsModallySaturated.of_isLambdaSaturated_aleph0`,
  `Digraph.IsModallySaturated.of_isLambdaSaturated_aleph0`), with finite-carrier consequences
  (`SetRel.IsModallySaturated.of_finite`, `Digraph.IsModallySaturated.of_finite`,
  `SetRel.bisimilar_iff_modalEquiv_of_finite`, `Digraph.bisimilar_iff_modalEquiv_of_finite`).

## Main declarations

- `ModalFormula.SatisfiableIn`, `ModalFormula.FinitelySatisfiableIn`, `SetRel.IsImageFinite`,
  `SetRel.IsModallySaturated`, `Digraph.IsImageFinite`, `Digraph.IsModallySaturated`: local and
  finite satisfiability, image-finiteness, and modal saturation on `SetRel` and `Digraph`.
- `SetRel.IsImageFinite.isModallySaturated`, `SetRel.IsImageFinite.disjUnion`,
  `SetRel.IsModallySaturated.disjUnion`, `Digraph.IsImageFinite.isModallySaturated`: image-finite
  structures are modally saturated and both properties are closed under disjoint unions.
- `SetRel.IsModallySaturated.isBisimulationBetween_modalEquiv`,
  `SetRel.IsModallySaturated.bisimilarBetween_iff_modalEquiv`,
  `SetRel.IsModallySaturated.bisimilar_iff_modalEquiv`,
  `SetRel.IsImageFinite.bisimilar_iff_modalEquiv`,
  `Digraph.IsModallySaturated.bisimilar_iff_modalEquiv`,
  `Digraph.IsImageFinite.bisimilar_iff_modalEquiv`: Hennessy–Milner theorems.
- `SetRel.BoundedBisimilar`, `SetRel.BoundedBisimilar.satisfies_iff_of_modalDepth_le`,
  `InfBranchWorld`, `InfBranchWorld.rel`, `InfBranchWorld.modalEquiv_leftRoot_rightRoot`,
  `InfBranchWorld.not_bisimilar_leftRoot_rightRoot`, `SetRel.exists_modalEquiv_not_bisimilar`:
  bounded $m$-bisimilarity and the infinite-branching counterexample.
- `SetRel.IsModallySaturated.of_isLambdaSaturated_aleph0`,
  `Digraph.IsModallySaturated.of_isLambdaSaturated_aleph0`, `SetRel.IsModallySaturated.of_finite`,
  `Digraph.IsModallySaturated.of_finite`, `SetRel.bisimilarBetween_iff_modalEquiv_of_finite`,
  `SetRel.bisimilar_iff_modalEquiv_of_finite`, `Digraph.bisimilar_iff_modalEquiv_of_finite`:
  first-order $\aleph_0$-saturation implies modal saturation and finite-carrier corollaries.

## References

* Xinyu Wang, *First-Order Modal $\xi$-Calculus: On the Aspects of Application and
  Bisimulation*, arXiv:2110.07689 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ModalSaturationAndHennessyMilner

/- Explicit universe variables keep `K : Type u` independent of `W : Type w` and `Wᵢ : Type wᵢ`. -/
universe u w w₁ w₂

namespace ModalFormula

variable {K : Type u} {W : Type w}

/-- A set of modal formulas $\Delta$ is *satisfiable in $U \subseteq W$* with respect to `(R, V)`
if some world $u \in U$ satisfies every $\varphi \in \Delta$. -/
def SatisfiableIn (R : SetRel W W) (V : K → Set W) (U : Set W) (Δ : Set (ModalFormula K)) : Prop :=
  ∃ u ∈ U, ∀ φ ∈ Δ, φ.Satisfies R V u

/-- Definitional expansion of `ModalFormula.SatisfiableIn`. -/
lemma satisfiableIn_def (R : SetRel W W) (V : K → Set W) (U : Set W) (Δ : Set (ModalFormula K)) :
    SatisfiableIn R V U Δ = (∃ u ∈ U, ∀ φ ∈ Δ, φ.Satisfies R V u) := rfl

/-- Unfolding characterization of `ModalFormula.SatisfiableIn`. -/
@[simp, grind =]
theorem satisfiableIn_iff {R : SetRel W W} {V : K → Set W} {U : Set W} {Δ : Set (ModalFormula K)} :
    SatisfiableIn R V U Δ ↔ ∃ u ∈ U, ∀ φ ∈ Δ, φ.Satisfies R V u := Iff.rfl

/-- A set of modal formulas $\Delta$ is *finitely satisfiable in $U \subseteq W$* with respect to
`(R, V)` if every finite subset $s \subseteq \Delta$ is satisfiable in $U$. -/
def FinitelySatisfiableIn (R : SetRel W W) (V : K → Set W) (U : Set W)
    (Δ : Set (ModalFormula K)) : Prop :=
  ∀ s : Finset (ModalFormula K), (s : Set (ModalFormula K)) ⊆ Δ →
    SatisfiableIn R V U (s : Set (ModalFormula K))

/-- Definitional expansion of `ModalFormula.FinitelySatisfiableIn`. -/
lemma finitelySatisfiableIn_def (R : SetRel W W) (V : K → Set W) (U : Set W)
    (Δ : Set (ModalFormula K)) :
    FinitelySatisfiableIn R V U Δ = (∀ s : Finset (ModalFormula K),
      (s : Set (ModalFormula K)) ⊆ Δ → SatisfiableIn R V U (s : Set (ModalFormula K))) := rfl

/-- Unfolding characterization of `ModalFormula.FinitelySatisfiableIn`. -/
@[simp, grind =]
theorem finitelySatisfiableIn_iff {R : SetRel W W} {V : K → Set W} {U : Set W}
    {Δ : Set (ModalFormula K)} :
    FinitelySatisfiableIn R V U Δ ↔ ∀ s : Finset (ModalFormula K),
      (s : Set (ModalFormula K)) ⊆ Δ → SatisfiableIn R V U (s : Set (ModalFormula K)) := Iff.rfl

/-- Characterization of `ModalFormula.FinitelySatisfiableIn` via `Set.Finite` subsets. -/
theorem finitelySatisfiableIn_iff_forall_finite {R : SetRel W W} {V : K → Set W} {U : Set W}
    {Δ : Set (ModalFormula K)} :
    FinitelySatisfiableIn R V U Δ ↔
      ∀ Δ₀ : Set (ModalFormula K), Δ₀ ⊆ Δ → Δ₀.Finite → SatisfiableIn R V U Δ₀ := by
  refine ⟨fun h Δ₀ hsub hfin ↦ ?_, fun h s hs ↦ h s hs s.finite_toSet⟩
  simpa only [Set.Finite.coe_toFinset] using h hfin.toFinset (by simpa using hsub)

/-- Every set of modal formulas satisfiable in $U$ is finitely satisfiable in $U$. -/
theorem SatisfiableIn.finitelySatisfiableIn {R : SetRel W W} {V : K → Set W} {U : Set W}
    {Δ : Set (ModalFormula K)} (h : SatisfiableIn R V U Δ) :
    FinitelySatisfiableIn R V U Δ := by
  obtain ⟨u, hu, hsat⟩ := h
  exact fun _ hs ↦ ⟨u, hu, fun φ hφ ↦ hsat φ (hs hφ)⟩

end ModalFormula

namespace SetRel

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- An accessibility relation `R : SetRel W W` is *image-finite* if `(R.succ w).Finite` for every
world $w \in W$. -/
def IsImageFinite (R : SetRel W W) : Prop := ∀ w : W, (R.succ w).Finite

/-- Definitional expansion of `SetRel.IsImageFinite`. -/
lemma isImageFinite_def (R : SetRel W W) : R.IsImageFinite = ∀ w : W, (R.succ w).Finite := rfl

/-- Unfolding characterization of `SetRel.IsImageFinite`. -/
@[simp, grind =]
theorem isImageFinite_iff {R : SetRel W W} : R.IsImageFinite ↔ ∀ w : W, (R.succ w).Finite :=
  Iff.rfl

/-- A relational Kripke structure $(W, R, V)$ is *modally saturated* if every set $\Delta$ of modal
formulas finitely satisfiable in `R.succ w` is satisfiable in `R.succ w`. -/
def IsModallySaturated (R : SetRel W W) (V : K → Set W) : Prop :=
  ∀ (w : W) (Δ : Set (ModalFormula K)),
    ModalFormula.FinitelySatisfiableIn R V (R.succ w) Δ →
      ModalFormula.SatisfiableIn R V (R.succ w) Δ

/-- Definitional expansion of `SetRel.IsModallySaturated`. -/
lemma isModallySaturated_def (R : SetRel W W) (V : K → Set W) :
    R.IsModallySaturated V = ∀ (w : W) (Δ : Set (ModalFormula K)),
      ModalFormula.FinitelySatisfiableIn R V (R.succ w) Δ →
        ModalFormula.SatisfiableIn R V (R.succ w) Δ := rfl

/-- Unfolding characterization of `SetRel.IsModallySaturated`. -/
@[simp, grind =]
theorem isModallySaturated_iff {R : SetRel W W} {V : K → Set W} :
    R.IsModallySaturated V ↔ ∀ (w : W) (Δ : Set (ModalFormula K)),
      ModalFormula.FinitelySatisfiableIn R V (R.succ w) Δ →
        ModalFormula.SatisfiableIn R V (R.succ w) Δ := Iff.rfl

/-- Every relational Kripke structure with image-finite accessibility relation is modally
saturated. -/
theorem IsImageFinite.isModallySaturated {R : SetRel W W} (hR : R.IsImageFinite)
    (V : K → Set W) : R.IsModallySaturated V := by
  classical
  intro w Δ hfin
  by_contra hnot
  simp only [ModalFormula.satisfiableIn_iff] at hnot
  push Not at hnot
  choose f hf_mem hf_not using fun u : R.succ w ↦ hnot u.val u.property
  let _ : Fintype (R.succ w) := (hR w).fintype
  let s : Finset (ModalFormula K) := Finset.univ.image f
  have hs : (s : Set (ModalFormula K)) ⊆ Δ := by
    intro φ hφ
    rcases Finset.mem_image.mp hφ with ⟨u, -, rfl⟩
    exact hf_mem u
  obtain ⟨u₀, hu₀, hsat⟩ := hfin s hs
  exact hf_not ⟨u₀, hu₀⟩ (hsat _ (Finset.mem_image.mpr ⟨⟨u₀, hu₀⟩, Finset.mem_univ _, rfl⟩))

/-- The disjoint union $R_1 \sqcup R_2$ of two image-finite relations is image-finite. -/
theorem IsImageFinite.disjUnion {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    (h₁ : R₁.IsImageFinite) (h₂ : R₂.IsImageFinite) : (R₁.disjUnion R₂).IsImageFinite := by
  rintro (w₁ | w₂)
  · rw [disjUnion_succ_inl]; exact (h₁ w₁).image Sum.inl
  · rw [disjUnion_succ_inr]; exact (h₂ w₂).image Sum.inr

/-- The disjoint union $(R_1 \sqcup R_2, V_1 \sqcup V_2)$ of two modally saturated structures is
modally saturated. -/
theorem IsModallySaturated.disjUnion {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
    (h₁ : R₁.IsModallySaturated V₁) (h₂ : R₂.IsModallySaturated V₂) :
    (R₁.disjUnion R₂).IsModallySaturated (disjUnionVal V₁ V₂) := by
  rintro (w₁ | w₂) Δ hfin
  · have hfin₁ : ModalFormula.FinitelySatisfiableIn R₁ V₁ (R₁.succ w₁) Δ := fun s hs ↦ by
      obtain ⟨u, hu, hsat⟩ := hfin s hs
      rw [disjUnion_succ_inl] at hu
      rcases hu with ⟨v, hv, rfl⟩
      exact ⟨v, hv,
        fun φ hφ ↦ (ModalFormula.satisfies_disjUnion_inl R₁ V₁ R₂ V₂ v φ).mp (hsat φ hφ)⟩
    obtain ⟨v, hv, hsat⟩ := h₁ w₁ Δ hfin₁
    refine ⟨Sum.inl v, ?_,
      fun φ hφ ↦ (ModalFormula.satisfies_disjUnion_inl R₁ V₁ R₂ V₂ v φ).mpr (hsat φ hφ)⟩
    rw [disjUnion_succ_inl]; exact ⟨v, hv, rfl⟩
  · have hfin₂ : ModalFormula.FinitelySatisfiableIn R₂ V₂ (R₂.succ w₂) Δ := fun s hs ↦ by
      obtain ⟨u, hu, hsat⟩ := hfin s hs
      rw [disjUnion_succ_inr] at hu
      rcases hu with ⟨v, hv, rfl⟩
      exact ⟨v, hv,
        fun φ hφ ↦ (ModalFormula.satisfies_disjUnion_inr R₁ V₁ R₂ V₂ v φ).mp (hsat φ hφ)⟩
    obtain ⟨v, hv, hsat⟩ := h₂ w₂ Δ hfin₂
    refine ⟨Sum.inr v, ?_,
      fun φ hφ ↦ (ModalFormula.satisfies_disjUnion_inr R₁ V₁ R₂ V₂ v φ).mpr (hsat φ hφ)⟩
    rw [disjUnion_succ_inr]; exact ⟨v, hv, rfl⟩

private lemma exists_succ_modalEquiv_of_isModallySaturated {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} (h₂ : R₂.IsModallySaturated V₂)
    {w₁ w₁' : W₁} {w₂ : W₂}
    (heq : ModalFormula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂) (hw₁' : (w₁, w₁') ∈ R₁) :
    ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ ∧ ModalFormula.ModalEquiv R₁ V₁ w₁' R₂ V₂ w₂' := by
  let Δ : Set (ModalFormula K) := {φ | φ.Satisfies R₁ V₁ w₁'}
  have hfin : ModalFormula.FinitelySatisfiableIn R₂ V₂ (R₂.succ w₂) Δ := fun s hs ↦ by
    have hconj₁ : (ModalFormula.conjList s.toList).Satisfies R₁ V₁ w₁' :=
      ModalFormula.satisfies_conjList.mpr fun φ hφ ↦ hs (Finset.mem_toList.mp hφ)
    have hdia₁ : (ModalFormula.dia (ModalFormula.conjList s.toList)).Satisfies R₁ V₁ w₁ :=
      ModalFormula.satisfies_dia.mpr ⟨w₁', hw₁', hconj₁⟩
    obtain ⟨w₂', hw₂', hconj₂⟩ :=
      ModalFormula.satisfies_dia.mp ((ModalFormula.modalEquiv_iff.mp heq _).mp hdia₁)
    exact ⟨w₂', mem_succ_iff.mpr hw₂',
      fun φ hφ ↦ ModalFormula.satisfies_conjList.mp hconj₂ φ (Finset.mem_toList.mpr hφ)⟩
  obtain ⟨w₂', hw₂'_succ, hsat⟩ := h₂ w₂ Δ hfin
  refine ⟨w₂', mem_succ_iff.mp hw₂'_succ, ModalFormula.modalEquiv_iff.mpr fun φ ↦
    ⟨fun hφ ↦ hsat φ hφ, fun hφ ↦ ?_⟩⟩
  by_contra hnot
  exact (ModalFormula.satisfies_neg.mp (hsat (.neg φ) (ModalFormula.satisfies_neg.mpr hnot))) hφ

/-- Hennessy–Milner theorem (cross-frame bisimulation form): between modally saturated relational
Kripke structures $(W_1, R_1, V_1)$ and $(W_2, R_2, V_2)$, modal equivalence is a cross-frame
Kripke bisimulation. -/
theorem IsModallySaturated.isBisimulationBetween_modalEquiv {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
    (h₁ : R₁.IsModallySaturated V₁) (h₂ : R₂.IsModallySaturated V₂) :
    R₁.IsBisimulationBetween V₁ R₂ V₂
      {p : W₁ × W₂ | ModalFormula.ModalEquiv R₁ V₁ p.1 R₂ V₂ p.2} := by
  rw [isBisimulationBetween_iff]
  intro w₁ w₂ heq
  have heq' : ModalFormula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ := heq
  refine ⟨fun k ↦ by
      simpa only [ModalFormula.satisfies_var] using ModalFormula.modalEquiv_iff.mp heq' (.var k),
    fun w₁' hw₁' ↦ exists_succ_modalEquiv_of_isModallySaturated h₂ heq' hw₁', fun w₂' hw₂' ↦ ?_⟩
  obtain ⟨w₁', hw₁', heq''⟩ := exists_succ_modalEquiv_of_isModallySaturated h₁ heq'.symm hw₂'
  exact ⟨w₁', hw₁', heq''.symm⟩

/-- Hennessy–Milner theorem (single-frame bisimulation form): on a modally saturated relational
Kripke structure $(W, R, V)$, modal equivalence is a Kripke bisimulation. -/
theorem IsModallySaturated.isBisimulation_modalEquiv {R : SetRel W W} {V : K → Set W}
    (hM : R.IsModallySaturated V) :
    R.IsBisimulation V {p : W × W | ModalFormula.ModalEquiv R V p.1 R V p.2} := by
  rw [isBisimulation_iff]
  exact isBisimulationBetween_iff.mp (hM.isBisimulationBetween_modalEquiv hM)

/-- Between modally saturated relational Kripke structures, cross-frame bisimilarity coincides with
modal equivalence. -/
theorem IsModallySaturated.bisimilarBetween_iff_modalEquiv {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
    (h₁ : R₁.IsModallySaturated V₁) (h₂ : R₂.IsModallySaturated V₂) {w₁ : W₁} {w₂ : W₂} :
    R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ ↔ ModalFormula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ :=
  ⟨BisimilarBetween.modalEquiv, fun heq ↦ bisimilarBetween_iff.mpr
    ⟨{p | ModalFormula.ModalEquiv R₁ V₁ p.1 R₂ V₂ p.2},
      h₁.isBisimulationBetween_modalEquiv h₂, heq⟩⟩

/-- On any modally saturated relational Kripke structure $(W, R, V)$, bisimilarity coincides with
modal equivalence. -/
theorem IsModallySaturated.bisimilar_iff_modalEquiv {R : SetRel W W} {V : K → Set W}
    (hM : R.IsModallySaturated V) {w v : W} :
    R.Bisimilar V w v ↔ ModalFormula.ModalEquiv R V w R V v :=
  ⟨Bisimilar.modalEquiv, fun heq ↦ bisimilar_iff.mpr
    ⟨{p | ModalFormula.ModalEquiv R V p.1 R V p.2}, hM.isBisimulation_modalEquiv, heq⟩⟩

/-- Between image-finite relational Kripke structures, cross-frame bisimilarity coincides with
modal equivalence. -/
theorem IsImageFinite.bisimilarBetween_iff_modalEquiv {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
    (h₁ : R₁.IsImageFinite) (h₂ : R₂.IsImageFinite) {w₁ : W₁} {w₂ : W₂} :
    R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ ↔ ModalFormula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ :=
  (h₁.isModallySaturated V₁).bisimilarBetween_iff_modalEquiv (h₂.isModallySaturated V₂)

/-- Classical Hennessy–Milner theorem: on any image-finite relational Kripke structure $(W, R, V)$,
two worlds are bisimilar if and only if they are modally equivalent. -/
theorem IsImageFinite.bisimilar_iff_modalEquiv {R : SetRel W W} {V : K → Set W}
    (hR : R.IsImageFinite) {w v : W} :
    R.Bisimilar V w v ↔ ModalFormula.ModalEquiv R V w R V v :=
  (hR.isModallySaturated V).bisimilar_iff_modalEquiv

end SetRel

namespace Digraph

variable {K : Type u} {W : Type w}

/-- A directed graph `G : Digraph W` is *image-finite* if every vertex $w \in W$ has finitely many
outgoing neighbors `{v : W | G.Adj w v}`. -/
def IsImageFinite (G : Digraph W) : Prop := G.toSetRel.IsImageFinite

/-- Definitional expansion of `Digraph.IsImageFinite` via `Digraph.toSetRel`. -/
lemma isImageFinite_def (G : Digraph W) : G.IsImageFinite = G.toSetRel.IsImageFinite := rfl

/-- Explicit characterization of `Digraph.IsImageFinite` in terms of `Digraph.Adj`. -/
@[simp, grind =]
theorem isImageFinite_iff {G : Digraph W} :
    G.IsImageFinite ↔ ∀ w : W, {v : W | G.Adj w v}.Finite := by
  simp only [isImageFinite_def, SetRel.isImageFinite_iff, SetRel.succ_def, mem_toSetRel_iff]

/-- A directed graph `G : Digraph W` with atomic valuation `V : K → Set W` is *modally saturated*
if `(G.toSetRel, V)` is modally saturated. -/
def IsModallySaturated (G : Digraph W) (V : K → Set W) : Prop := G.toSetRel.IsModallySaturated V

/-- Definitional expansion of `Digraph.IsModallySaturated` via `Digraph.toSetRel`. -/
lemma isModallySaturated_def (G : Digraph W) (V : K → Set W) :
    G.IsModallySaturated V = G.toSetRel.IsModallySaturated V := rfl

/-- Unfolding characterization of `Digraph.IsModallySaturated`. -/
@[simp, grind =]
theorem isModallySaturated_iff {G : Digraph W} {V : K → Set W} :
    G.IsModallySaturated V ↔ ∀ (w : W) (Δ : Set (ModalFormula K)),
      ModalFormula.FinitelySatisfiableIn G.toSetRel V (G.toSetRel.succ w) Δ →
        ModalFormula.SatisfiableIn G.toSetRel V (G.toSetRel.succ w) Δ := by
  rw [isModallySaturated_def, SetRel.isModallySaturated_iff]

/-- Every image-finite directed graph `G : Digraph W` is modally saturated for any valuation $V$. -/
theorem IsImageFinite.isModallySaturated {G : Digraph W} (hG : G.IsImageFinite)
    (V : K → Set W) : G.IsModallySaturated V := by
  rw [isModallySaturated_def]; rw [isImageFinite_def] at hG; exact hG.isModallySaturated V

/-- On any modally saturated directed graph `(G, V)`, bisimilarity coincides with modal
equivalence. -/
theorem IsModallySaturated.bisimilar_iff_modalEquiv {G : Digraph W} {V : K → Set W}
    (hG : G.IsModallySaturated V) {w v : W} :
    G.Bisimilar V w v ↔ ModalFormula.ModalEquiv G.toSetRel V w G.toSetRel V v := by
  rw [bisimilar_def]; rw [isModallySaturated_def] at hG; exact hG.bisimilar_iff_modalEquiv

/-- Hennessy–Milner theorem on directed graphs: on any image-finite directed graph `(G, V)`, two
vertices are bisimilar if and only if they are modally equivalent. -/
theorem IsImageFinite.bisimilar_iff_modalEquiv {G : Digraph W} {V : K → Set W}
    (hG : G.IsImageFinite) {w v : W} :
    G.Bisimilar V w v ↔ ModalFormula.ModalEquiv G.toSetRel V w G.toSetRel V v :=
  (hG.isModallySaturated V).bisimilar_iff_modalEquiv

end Digraph

end ModalSaturationAndHennessyMilner

section InfiniteBranchingCounterexample

/- Explicit universe variables keep `K : Type u` independent of `W : Type w`. -/
universe u w

/-- World carrier for the infinite-branching tree counterexample to converse bisimulation
invariance: roots `leftRoot` and `rightRoot`, finite-branch nodes `chain n k`
($n, k \in \mathbb{N}$),
and an infinite branch `omegaChain i` ($i \in \mathbb{N}$) from `rightRoot`. -/
inductive InfBranchWorld : Type
  /-- Root of the infinitely branching tree with only finite branches. -/
  | leftRoot : InfBranchWorld
  /-- Root of the infinitely branching tree with finite branches plus one infinite branch. -/
  | rightRoot : InfBranchWorld
  /-- Node at remaining height $k$ along the $n$-th finite branch ($n, k \in \mathbb{N}$). -/
  | chain (n k : ℕ) : InfBranchWorld
  /-- Node at depth $i$ along the infinite branch ($i \in \mathbb{N}$). -/
  | omegaChain (i : ℕ) : InfBranchWorld

namespace InfBranchWorld

/-- Default world `InfBranchWorld.leftRoot`. -/
instance instInhabited : Inhabited InfBranchWorld := ⟨.leftRoot⟩

/-- `InfBranchWorld` is nontrivial (`leftRoot ≠ rightRoot`). -/
instance instNontrivial : Nontrivial InfBranchWorld :=
  ⟨⟨.leftRoot, .rightRoot, by rintro ⟨⟩⟩⟩

/-- `InfBranchWorld` is infinite via `InfBranchWorld.omegaChain`. -/
instance instInfinite : Infinite InfBranchWorld :=
  Infinite.of_injective InfBranchWorld.omegaChain fun _ _ h ↦ by injection h

end InfBranchWorld

namespace SetRel

variable {K : Type u} {W : Type w}

/-- Bounded $m$-step bisimilarity ($m \in \mathbb{N}$) between worlds of $(W, R, V)$. -/
def BoundedBisimilar (R : SetRel W W) (V : K → Set W) : ℕ → W → W → Prop
  | 0, w, v => ∀ k : K, w ∈ V k ↔ v ∈ V k
  | m + 1, w, v =>
    (∀ k : K, w ∈ V k ↔ v ∈ V k) ∧
      (∀ w' : W, (w, w') ∈ R → ∃ v' : W, (v, v') ∈ R ∧ R.BoundedBisimilar V m w' v') ∧
      (∀ v' : W, (v, v') ∈ R → ∃ w' : W, (w, w') ∈ R ∧ R.BoundedBisimilar V m w' v')

/-- Structural match expansion of `SetRel.BoundedBisimilar`. -/
lemma boundedBisimilar_def (R : SetRel W W) (V : K → Set W) (m : ℕ) (w v : W) :
    R.BoundedBisimilar V m w v = match m with
      | 0 => ∀ k : K, w ∈ V k ↔ v ∈ V k
      | n + 1 =>
        (∀ k : K, w ∈ V k ↔ v ∈ V k) ∧
          (∀ w' : W, (w, w') ∈ R → ∃ v' : W, (v, v') ∈ R ∧ R.BoundedBisimilar V n w' v') ∧
          (∀ v' : W, (v, v') ∈ R → ∃ w' : W, (w, w') ∈ R ∧ R.BoundedBisimilar V n w' v') := by
  cases m <;> rfl

/-- Depth-$0$ bounded bisimilarity coincides with atomic valuation agreement. -/
@[simp, grind =]
theorem boundedBisimilar_zero {R : SetRel W W} {V : K → Set W} {w v : W} :
    R.BoundedBisimilar V 0 w v ↔ ∀ k : K, w ∈ V k ↔ v ∈ V k := Iff.rfl

/-- Successor-depth clause for `SetRel.BoundedBisimilar`. -/
@[simp, grind =]
theorem boundedBisimilar_succ {R : SetRel W W} {V : K → Set W} {m : ℕ} {w v : W} :
    R.BoundedBisimilar V (m + 1) w v ↔
      (∀ k : K, w ∈ V k ↔ v ∈ V k) ∧
        (∀ w' : W, (w, w') ∈ R → ∃ v' : W, (v, v') ∈ R ∧ R.BoundedBisimilar V m w' v') ∧
        (∀ v' : W, (v, v') ∈ R → ∃ w' : W, (w, w') ∈ R ∧ R.BoundedBisimilar V m w' v') := Iff.rfl

/-- Reflexivity of bounded $m$-bisimilarity at every depth $m \in \mathbb{N}$. -/
theorem BoundedBisimilar.refl (R : SetRel W W) (V : K → Set W) :
    ∀ (m : ℕ) (w : W), R.BoundedBisimilar V m w w
  | 0, _ => fun _ ↦ Iff.rfl
  | m + 1, _ =>
    ⟨fun _ ↦ Iff.rfl, fun w' hw ↦ ⟨w', hw, BoundedBisimilar.refl R V m w'⟩,
      fun v' hv ↦ ⟨v', hv, BoundedBisimilar.refl R V m v'⟩⟩

/-- Symmetry of bounded $m$-bisimilarity at every depth $m \in \mathbb{N}$. -/
theorem BoundedBisimilar.symm {R : SetRel W W} {V : K → Set W} :
    ∀ {m : ℕ} {w v : W}, R.BoundedBisimilar V m w v → R.BoundedBisimilar V m v w
  | 0, _, _, h => fun k ↦ (h k).symm
  | _ + 1, _, _, ⟨hval, hzig, hzag⟩ =>
    ⟨fun k ↦ (hval k).symm,
      fun v' hv ↦ let ⟨w', hw, hb⟩ := hzag v' hv; ⟨w', hw, hb.symm⟩,
      fun w' hw ↦ let ⟨v', hv, hb⟩ := hzig w' hw; ⟨v', hv, hb.symm⟩⟩

/-- Transitivity of bounded $m$-bisimilarity at every depth $m \in \mathbb{N}$. -/
theorem BoundedBisimilar.trans {R : SetRel W W} {V : K → Set W} :
    ∀ {m : ℕ} {w v u : W},
      R.BoundedBisimilar V m w v → R.BoundedBisimilar V m v u → R.BoundedBisimilar V m w u
  | 0, _, _, _, hwv, hvu => fun k ↦ (hwv k).trans (hvu k)
  | _ + 1, _, _, _, ⟨hval₁, hzig₁, hzag₁⟩, ⟨hval₂, hzig₂, hzag₂⟩ =>
    ⟨fun k ↦ (hval₁ k).trans (hval₂ k),
      fun w' hw ↦
        let ⟨v', hv, hb₁⟩ := hzig₁ w' hw
        let ⟨u', hu, hb₂⟩ := hzig₂ v' hv
        ⟨u', hu, hb₁.trans hb₂⟩,
      fun u' hu ↦
        let ⟨v', hv, hb₂⟩ := hzag₂ u' hu
        let ⟨w', hw, hb₁⟩ := hzag₁ v' hv
        ⟨w', hw, hb₁.trans hb₂⟩⟩

/-- Bounded $m$-bisimilarity preserves satisfaction of all modal formulas of modal depth $\le m$. -/
theorem BoundedBisimilar.satisfies_iff_of_modalDepth_le {R : SetRel W W} {V : K → Set W}
    {φ : ModalFormula K} :
    ∀ {m : ℕ} {w v : W}, φ.modalDepth ≤ m → R.BoundedBisimilar V m w v →
      (φ.Satisfies R V w ↔ φ.Satisfies R V v) := by
  induction φ with
  | var k =>
    rintro (_ | m) w v _ hb
    · simpa only [ModalFormula.satisfies_var] using hb k
    · simpa only [ModalFormula.satisfies_var] using hb.1 k
  | top => simp only [ModalFormula.satisfies_top, implies_true]
  | bot => simp only [ModalFormula.satisfies_bot, implies_true]
  | and φ ψ ihφ ihψ =>
    intro m w v hm hb
    simp only [ModalFormula.satisfies_and,
      ihφ (le_trans (le_max_left _ _) hm) hb, ihψ (le_trans (le_max_right _ _) hm) hb]
  | or φ ψ ihφ ihψ =>
    intro m w v hm hb
    simp only [ModalFormula.satisfies_or,
      ihφ (le_trans (le_max_left _ _) hm) hb, ihψ (le_trans (le_max_right _ _) hm) hb]
  | neg φ ih => intro m w v hm hb; simp only [ModalFormula.satisfies_neg, ih hm hb]
  | box φ ih =>
    rintro (_ | m) w v hm hb
    · exact False.elim (Nat.not_succ_le_zero _ hm)
    · have hm' : φ.modalDepth ≤ m := Nat.le_of_succ_le_succ hm
      simp only [ModalFormula.satisfies_box]
      refine ⟨fun h v' hv' ↦ ?_, fun h w' hw' ↦ ?_⟩
      · obtain ⟨w', hw', hb'⟩ := hb.2.2 v' hv'; exact (ih hm' hb').mp (h w' hw')
      · obtain ⟨v', hv', hb'⟩ := hb.2.1 w' hw'; exact (ih hm' hb').mpr (h v' hv')
  | dia φ ih =>
    rintro (_ | m) w v hm hb
    · exact False.elim (Nat.not_succ_le_zero _ hm)
    · have hm' : φ.modalDepth ≤ m := Nat.le_of_succ_le_succ hm
      simp only [ModalFormula.satisfies_dia]
      refine ⟨fun ⟨w', hw', hφ⟩ ↦ ?_, fun ⟨v', hv', hφ⟩ ↦ ?_⟩
      · obtain ⟨v', hv', hb'⟩ := hb.2.1 w' hw'; exact ⟨v', hv', (ih hm' hb').mp hφ⟩
      · obtain ⟨w', hw', hb'⟩ := hb.2.2 v' hv'; exact ⟨w', hw', (ih hm' hb').mpr hφ⟩

end SetRel

namespace InfBranchWorld

/-- Infinite-branching accessibility relation on `InfBranchWorld`: `leftRoot` accesses finite
chains of every length $n \in \mathbb{N}$, whereas `rightRoot` accesses those same finite chains
together with an infinite branch `omegaChain`. -/
def rel : SetRel InfBranchWorld InfBranchWorld :=
  {p | match p.1, p.2 with
    | .leftRoot, .chain n k => k = n | .rightRoot, .chain n k => k = n
    | .rightRoot, .omegaChain i => i = 0 | .chain n (k + 1), .chain n' k' => n' = n ∧ k' = k
    | .omegaChain i, .omegaChain j => j = i + 1 | _, _ => False}

/-- Definitional expansion of `InfBranchWorld.rel`. -/
lemma rel_def :
    rel = {p : InfBranchWorld × InfBranchWorld | match p.1, p.2 with
      | .leftRoot, .chain n k => k = n | .rightRoot, .chain n k => k = n
      | .rightRoot, .omegaChain i => i = 0 | .chain n (k + 1), .chain n' k' => n' = n ∧ k' = k
      | .omegaChain i, .omegaChain j => j = i + 1 | _, _ => False} := rfl

/-- `leftRoot` steps to `chain n k` in `InfBranchWorld.rel` iff $k = n$. -/
@[simp, grind =]
theorem leftRoot_chain_mem_rel {n k : ℕ} : (.leftRoot, .chain n k) ∈ rel ↔ k = n := Iff.rfl

/-- `rightRoot` steps to `chain n k` in `InfBranchWorld.rel` iff $k = n$. -/
@[simp, grind =]
theorem rightRoot_chain_mem_rel {n k : ℕ} : (.rightRoot, .chain n k) ∈ rel ↔ k = n := Iff.rfl

/-- `rightRoot` steps to `omegaChain i` in `InfBranchWorld.rel` iff $i = 0$. -/
@[simp, grind =]
theorem rightRoot_omegaChain_mem_rel {i : ℕ} : (.rightRoot, .omegaChain i) ∈ rel ↔ i = 0 := Iff.rfl

/-- `chain n (k + 1)` steps to `chain n' k'` in `InfBranchWorld.rel` iff $n' = n$ and $k' = k$. -/
@[simp, grind =]
theorem chain_succ_chain_mem_rel {n k n' k' : ℕ} :
    (.chain n (k + 1), .chain n' k') ∈ rel ↔ n' = n ∧ k' = k := Iff.rfl

/-- `omegaChain i` steps to `omegaChain j` in `InfBranchWorld.rel` iff $j = i + 1$. -/
@[simp, grind =]
theorem omegaChain_omegaChain_mem_rel {i j : ℕ} :
    (.omegaChain i, .omegaChain j) ∈ rel ↔ j = i + 1 := Iff.rfl

private lemma boundedBisimilar_chain_omegaChain (K : Type u) :
    ∀ (m n k i : ℕ), m ≤ k →
      rel.BoundedBisimilar (fun _ : K ↦ (∅ : Set InfBranchWorld)) m (.chain n k) (.omegaChain i)
  | 0, _, _, _, _ => fun _ ↦ Iff.rfl
  | m + 1, _, 0, _, hmk => False.elim (Nat.not_succ_le_zero m hmk)
  | m + 1, n, k + 1, i, hmk => by
    have hmk' : m ≤ k := Nat.le_of_succ_le_succ hmk
    refine ⟨fun _ ↦ Iff.rfl, fun w' hw' ↦ ?_, fun v' hv' ↦ ?_⟩
    · cases w' <;> first | exact False.elim hw' |
        (cases hw'.1; cases hw'.2
         exact ⟨.omegaChain (i + 1), rfl, boundedBisimilar_chain_omegaChain K m n k (i + 1) hmk'⟩)
    · cases v' <;> first | exact False.elim hv' |
        (cases hv'
         exact ⟨.chain n k, ⟨rfl, rfl⟩, boundedBisimilar_chain_omegaChain K m n k (i + 1) hmk'⟩)

/-- Under `(InfBranchWorld.rel, ∅)`, `leftRoot` and `rightRoot` are modally equivalent over any
propositional-variable type $K$. -/
theorem modalEquiv_leftRoot_rightRoot (K : Type u) :
    ModalFormula.ModalEquiv rel (fun _ : K ↦ ∅) .leftRoot rel (fun _ : K ↦ ∅) .rightRoot := by
  let V : K → Set InfBranchWorld := fun _ ↦ ∅
  have hb : ∀ m : ℕ, rel.BoundedBisimilar V m .leftRoot .rightRoot
  | 0 => fun _ ↦ Iff.rfl
  | m + 1 => by
    refine ⟨fun _ ↦ Iff.rfl, fun w' hw' ↦ ?_, fun v' hv' ↦ ?_⟩
    · rcases w' with _ | _ | ⟨n, k⟩ | _ <;> try exact False.elim hw'
      cases hw'; exact ⟨.chain n n, rfl, SetRel.BoundedBisimilar.refl rel V m (.chain n n)⟩
    · rcases v' with _ | _ | ⟨n, k⟩ | i
      · exact False.elim hv'
      · exact False.elim hv'
      · cases hv'; exact ⟨.chain n n, rfl, SetRel.BoundedBisimilar.refl rel V m (.chain n n)⟩
      · cases hv'; exact ⟨.chain m m, rfl, boundedBisimilar_chain_omegaChain K m m m 0 le_rfl⟩
  exact ModalFormula.modalEquiv_iff.mpr fun φ ↦
    SetRel.BoundedBisimilar.satisfies_iff_of_modalDepth_le le_rfl (hb φ.modalDepth)

/-- Under `(InfBranchWorld.rel, ∅)`, `leftRoot` and `rightRoot` are not bisimilar, because no
finite branch from `leftRoot` can match the infinite branch from `rightRoot`. -/
theorem not_bisimilar_leftRoot_rightRoot (K : Type u) :
    ¬ rel.Bisimilar (fun _ : K ↦ ∅) .leftRoot .rightRoot := by
  rw [SetRel.bisimilar_iff]
  rintro ⟨B, hB, hroot⟩
  have hno : ∀ (k n i : ℕ), (InfBranchWorld.chain n k, InfBranchWorld.omegaChain i) ∉ B := by
    intro k
    induction k with
    | zero =>
      intro n i hmem
      obtain ⟨w', hw', -⟩ := hB.zag hmem (v' := .omegaChain (i + 1)) rfl
      cases w' <;> exact hw'
    | succ k ih =>
      intro n i hmem
      obtain ⟨w', hw', hmem'⟩ := hB.zag hmem (v' := .omegaChain (i + 1)) rfl
      cases w' <;> first | exact hw' | (cases hw'.1; cases hw'.2; exact ih n (i + 1) hmem')
  obtain ⟨u, hu, hmem⟩ := hB.zag hroot (v' := .omegaChain 0) rfl
  cases u <;> first | exact hu | (cases hu; exact hno _ _ 0 hmem)

/-- `(InfBranchWorld.rel, ∅)` is not modally saturated over any propositional-variable type $K$. -/
theorem not_isModallySaturated (K : Type u) : ¬ rel.IsModallySaturated (fun _ : K ↦ ∅) :=
  fun hsat ↦ not_bisimilar_leftRoot_rightRoot K
    ((hsat.bisimilar_iff_modalEquiv).mpr (modalEquiv_leftRoot_rightRoot K))

/-- `InfBranchWorld.rel` is not image-finite. -/
theorem not_isImageFinite : ¬ rel.IsImageFinite :=
  fun hfin ↦ not_isModallySaturated Bool (hfin.isModallySaturated _)

end InfBranchWorld

namespace ModalFormula

/-- Strictness witness for `ModalFormula.SatisfiableIn.finitelySatisfiableIn`: on an infinite
nontrivial world carrier, some set of modal formulas is finitely satisfiable in $U$ yet not
satisfiable in $U$. -/
theorem exists_nontrivial_finitelySatisfiableIn_not_satisfiableIn :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Infinite W) (R : SetRel W W) (V : ℕ → Set W)
      (U : Set W) (Δ : Set (ModalFormula ℕ)),
      FinitelySatisfiableIn R V U Δ ∧ ¬ SatisfiableIn R V U Δ := by
  have h := InfBranchWorld.not_isModallySaturated ℕ
  rw [SetRel.isModallySaturated_iff] at h
  push Not at h
  obtain ⟨w, Δ, hfin, hnot⟩ := h
  exact ⟨InfBranchWorld, inferInstance, inferInstance, InfBranchWorld.rel, fun _ ↦ ∅,
    InfBranchWorld.rel.succ w, Δ, hfin, hnot⟩

end ModalFormula

namespace SetRel

/-- Converse bisimulation invariance fails without modal saturation: for any variable type $K$,
there exist a nontrivial world carrier, relation, valuation, and two modally equivalent worlds that
are not bisimilar. -/
theorem exists_modalEquiv_not_bisimilar (K : Type u) :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : K → Set W) (w v : W)
      (_ : ModalFormula.ModalEquiv R V w R V v), ¬ R.Bisimilar V w v :=
  ⟨InfBranchWorld, inferInstance, InfBranchWorld.rel, fun _ ↦ ∅, .leftRoot, .rightRoot,
    InfBranchWorld.modalEquiv_leftRoot_rightRoot K,
    InfBranchWorld.not_bisimilar_leftRoot_rightRoot K⟩

/-- Non-vacuity witness: an infinite nontrivial carrier $\mathbb{N}$ and a nonempty image-finite
accessibility relation. -/
theorem exists_nontrivial_isImageFinite :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Infinite W) (R : SetRel W W)
      (_ : R.Nonempty), R.IsImageFinite := by
  let R : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 = p.1 + 1}
  refine ⟨ℕ, inferInstance, inferInstance, R, ⟨(0, 1), rfl⟩, fun n ↦ ?_⟩
  have hsucc : R.succ n = {n + 1} := by
    ext m; simp only [mem_succ_iff, R, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [hsucc]; exact Set.finite_singleton (n + 1)

/-- Non-vacuity witness: an infinite nontrivial carrier $\mathbb{N}$ and a modally saturated Kripke
model with nonempty accessibility relation. -/
theorem exists_nontrivial_isModallySaturated :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Infinite W) (R : SetRel W W) (V : ℕ → Set W)
      (_ : R.Nonempty), R.IsModallySaturated V := by
  obtain ⟨W, hnt, hinf, R, hne, hfin⟩ := exists_nontrivial_isImageFinite
  exact ⟨W, hnt, hinf, R, fun _ ↦ ∅, hne, hfin.isModallySaturated _⟩

/-- Non-tautology witness for `SetRel.IsModallySaturated` on an infinite nontrivial carrier. -/
theorem exists_nontrivial_not_isModallySaturated :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W), ¬ R.IsModallySaturated V :=
  ⟨InfBranchWorld, inferInstance, InfBranchWorld.rel, fun _ ↦ ∅,
    InfBranchWorld.not_isModallySaturated ℕ⟩

/-- Non-tautology witness for `SetRel.IsImageFinite` on an infinite nontrivial carrier. -/
theorem exists_nontrivial_not_isImageFinite :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W), ¬ R.IsImageFinite :=
  ⟨InfBranchWorld, inferInstance, InfBranchWorld.rel, InfBranchWorld.not_isImageFinite⟩

end SetRel

namespace Digraph

/-- Non-vacuity witness for `Digraph.IsImageFinite` on an infinite nontrivial vertex carrier with
nonempty edge relation. -/
theorem exists_nontrivial_isImageFinite :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Infinite W) (G : Digraph W)
      (_ : ∃ u v, G.Adj u v), G.IsImageFinite := by
  obtain ⟨W, hnt, hinf, R, ⟨⟨u, v⟩, huv⟩, hfin⟩ := SetRel.exists_nontrivial_isImageFinite
  refine ⟨W, hnt, hinf, ofSetRel R, ⟨u, v, (ofSetRel_adj R u v).mpr huv⟩, ?_⟩
  rwa [isImageFinite_def, toSetRel_ofSetRel]

/-- Non-vacuity witness for `Digraph.IsModallySaturated` on an infinite nontrivial vertex carrier
with nonempty edge relation. -/
theorem exists_nontrivial_isModallySaturated :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Infinite W) (G : Digraph W) (V : ℕ → Set W)
      (_ : ∃ u v, G.Adj u v), G.IsModallySaturated V := by
  obtain ⟨W, hnt, hinf, R, V, ⟨⟨u, v⟩, huv⟩, hsat⟩ := SetRel.exists_nontrivial_isModallySaturated
  refine ⟨W, hnt, hinf, ofSetRel R, V, ⟨u, v, (ofSetRel_adj R u v).mpr huv⟩, ?_⟩
  rwa [isModallySaturated_def, toSetRel_ofSetRel]

/-- Non-tautology witness for `Digraph.IsModallySaturated` on an infinite nontrivial carrier. -/
theorem exists_nontrivial_not_isModallySaturated :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W), ¬ G.IsModallySaturated V := by
  obtain ⟨W, hnt, R, V, hnot⟩ := SetRel.exists_nontrivial_not_isModallySaturated
  refine ⟨W, hnt, ofSetRel R, V, ?_⟩
  rwa [isModallySaturated_def, toSetRel_ofSetRel]

/-- Non-tautology witness for `Digraph.IsImageFinite` on an infinite nontrivial vertex carrier. -/
theorem exists_nontrivial_not_isImageFinite :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W), ¬ G.IsImageFinite := by
  obtain ⟨W, hnt, R, hnot⟩ := SetRel.exists_nontrivial_not_isImageFinite
  refine ⟨W, hnt, ofSetRel R, ?_⟩
  rwa [isImageFinite_def, toSetRel_ofSetRel]

end Digraph

end InfiniteBranchingCounterexample

section FirstOrderSaturationBridge

open Cardinal FirstOrder FirstOrder.Language

/- Explicit universe variables keep `K : Type u` independent of `W : Type w` and `Wᵢ : Type wᵢ`. -/
universe u w w₁ w₂

namespace SetRel

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Every $\aleph_0$-saturated first-order Kripke correspondence structure $\mathbf{S}_{R, V}$ is
modally saturated over an arbitrary propositional-variable type $K$, with no countability
restriction on $K$ or $W$. -/
theorem IsModallySaturated.of_isLambdaSaturated_aleph0 {R : SetRel W W} {V : K → Set W}
    (hsat : @FirstOrder.Language.IsLambdaSaturated
      (PaperLib.FirstOrder.Language.kripkeLanguage K) W
      (PaperLib.SetRel.toKripkeStructure R V) ℵ₀) :
    R.IsModallySaturated V := by
  classical
  let _ : (PaperLib.FirstOrder.Language.kripkeLanguage K).Structure W :=
    PaperLib.SetRel.toKripkeStructure R V
  intro w Δ hfin
  let a : PUnit.{w + 1} → W := fun _ ↦ w
  have ha : #(PUnit.{w + 1}) < ℵ₀ := mk_lt_aleph0 _
  let p : Set ((PaperLib.FirstOrder.Language.kripkeLanguage K).Formula (PUnit.{w + 1} ⊕ Unit)) :=
    {θ | ∃ s : Finset (ModalFormula K), (s : Set (ModalFormula K)) ⊆ Δ ∧
      ∀ x : W, x ∈ R.succ w → (∀ φ ∈ s, φ.Satisfies R V x) →
        θ.Realize (Sum.elim a (fun _ : Unit ↦ x))}
  have h_top : ⊤ ∈ p :=
    ⟨∅, Finset.coe_empty ▸ Set.empty_subset Δ, fun _ _ _ ↦ Formula.realize_top.mpr trivial⟩
  have h_inf : ∀ θ₁ ∈ p, ∀ θ₂ ∈ p, θ₁ ⊓ θ₂ ∈ p := by
    rintro θ₁ ⟨s₁, hs₁, h₁⟩ θ₂ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ ∪ s₂, ?_, fun x hx hsatx ↦ Formula.realize_inf.mpr
      ⟨h₁ x hx fun φ hφ ↦ hsatx φ (Finset.mem_union_left _ hφ),
        h₂ x hx fun φ hφ ↦ hsatx φ (Finset.mem_union_right _ hφ)⟩⟩
    rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂
  have h_real : ∀ θ ∈ p, ∃ x : W, θ.Realize (Sum.elim a (fun _ : Unit ↦ x)) := by
    rintro θ ⟨s, hs, hθ⟩
    obtain ⟨x, hx, hsatx⟩ := hfin s hs
    exact ⟨x, hθ x hx hsatx⟩
  obtain ⟨c, hc⟩ := hsat.exists_realize_of_directed_one_type ha a p h_top h_inf h_real
  let edge : (PaperLib.FirstOrder.Language.kripkeLanguage K).Formula (PUnit.{w + 1} ⊕ Unit) :=
    (PaperLib.FirstOrder.Language.kripkeAccRel K).formula₂
      (.var (Sum.inl PUnit.unit)) (.var (Sum.inr ()))
  have hedge : edge ∈ p := by
    refine ⟨∅, Finset.coe_empty ▸ Set.empty_subset Δ, fun x hx _ ↦ ?_⟩
    simpa only [edge, a, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      PaperLib.SetRel.toKripkeStructure_relMap_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_succ_iff] using hx
  have hc_succ : c ∈ R.succ w := by
    simpa only [edge, a, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      PaperLib.SetRel.toKripkeStructure_relMap_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_succ_iff] using hc edge hedge
  refine ⟨c, hc_succ, fun φ hφ ↦ ?_⟩
  have hφ_mem :
      PaperLib.ModalFormula.standardTranslation (Sum.inr () : PUnit.{w + 1} ⊕ Unit) φ ∈ p := by
    refine ⟨{φ}, by simpa using hφ, fun x _ hsatx ↦ ?_⟩
    exact (PaperLib.SetRel.satisfies_iff_realize_standardTranslation R V φ (Sum.inr ())
      (Sum.elim a (fun _ : Unit ↦ x)) rfl).mp (hsatx φ (Finset.mem_singleton_self φ))
  exact (PaperLib.SetRel.satisfies_iff_realize_standardTranslation R V φ (Sum.inr ())
    (Sum.elim a (fun _ : Unit ↦ c)) rfl).mpr (hc _ hφ_mem)

/-- Every relational Kripke structure $(W, R, V)$ on a finite world carrier $W$ is modally
saturated, via first-order $\aleph_0$-saturation of finite structures. -/
theorem IsModallySaturated.of_finite [Finite W] (R : SetRel W W) (V : K → Set W) :
    R.IsModallySaturated V := by
  let _ : (PaperLib.FirstOrder.Language.kripkeLanguage K).Structure W :=
    PaperLib.SetRel.toKripkeStructure R V
  exact IsModallySaturated.of_isLambdaSaturated_aleph0
    (FirstOrder.Language.IsLambdaSaturated.of_finite
      (L := PaperLib.FirstOrder.Language.kripkeLanguage K) (M := W) ℵ₀)

/-- Between relational Kripke structures on finite world carriers $W_1$ and $W_2$, cross-frame
bisimilarity coincides with modal equivalence. -/
theorem bisimilarBetween_iff_modalEquiv_of_finite [Finite W₁] [Finite W₂]
    (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂)
    {w₁ : W₁} {w₂ : W₂} :
    R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ ↔ ModalFormula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ :=
  (IsModallySaturated.of_finite R₁ V₁).bisimilarBetween_iff_modalEquiv
    (IsModallySaturated.of_finite R₂ V₂)

/-- On any relational Kripke structure $(W, R, V)$ with finite world carrier $W$, two worlds are
bisimilar if and only if they are modally equivalent. -/
theorem bisimilar_iff_modalEquiv_of_finite [Finite W] (R : SetRel W W) (V : K → Set W)
    {w v : W} :
    R.Bisimilar V w v ↔ ModalFormula.ModalEquiv R V w R V v :=
  (IsModallySaturated.of_finite R V).bisimilar_iff_modalEquiv

end SetRel

namespace Digraph

variable {K : Type u} {W : Type w}

/-- Every directed graph `(G, V)` whose first-order Kripke correspondence structure
`equivKripkeStructure K W (G, V)` is $\aleph_0$-saturated is modally saturated. -/
theorem IsModallySaturated.of_isLambdaSaturated_aleph0 {G : Digraph W} {V : K → Set W}
    (hsat : @FirstOrder.Language.IsLambdaSaturated
      (PaperLib.FirstOrder.Language.kripkeLanguage K) W
      (PaperLib.Digraph.equivKripkeStructure K W (G, V)) ℵ₀) :
    G.IsModallySaturated V := by
  rw [isModallySaturated_def]; rw [PaperLib.Digraph.equivKripkeStructure_apply] at hsat
  exact SetRel.IsModallySaturated.of_isLambdaSaturated_aleph0 hsat

/-- Every directed graph `(G, V)` on a finite vertex carrier $W$ is modally saturated, via
first-order $\aleph_0$-saturation of finite structures. -/
theorem IsModallySaturated.of_finite [Finite W] (G : Digraph W) (V : K → Set W) :
    G.IsModallySaturated V := by
  rw [isModallySaturated_def]; exact SetRel.IsModallySaturated.of_finite G.toSetRel V

/-- On any directed graph `(G, V)` with finite vertex carrier $W$, two vertices are bisimilar if
and only if they are modally equivalent. -/
theorem bisimilar_iff_modalEquiv_of_finite [Finite W] (G : Digraph W) (V : K → Set W)
    {w v : W} :
    G.Bisimilar V w v ↔ ModalFormula.ModalEquiv G.toSetRel V w G.toSetRel V v :=
  (IsModallySaturated.of_finite G V).bisimilar_iff_modalEquiv

end Digraph

end FirstOrderSaturationBridge
