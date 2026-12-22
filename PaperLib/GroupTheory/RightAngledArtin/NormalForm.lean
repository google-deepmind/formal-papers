module

public import PaperLib.GroupTheory.Geometric.GraphProduct.Basic
public import PaperLib.GroupTheory.Geometric.GraphProduct.EquationsPillar
public import PaperLib.GroupTheory.Geometric.GraphProduct.NormalForm
public import PaperLib.GroupTheory.Geometric.GraphProduct.Parabolic
public import PaperLib.GroupTheory.Geometric.GraphProduct.Torsion
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCollapse
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisContractibility
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubeComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubes
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisJanuszkiewicz
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotient
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientCovering
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.GromovHyperbolic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.InversionMedian
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Linearity
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.VirtualFibering
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts

/-!
# Normal Form, Parabolic Splittings, Centralizers, and Centers of Right-Angled Artin Groups

For `Γ : SimpleGraph V` on any vertex type `V`, this module realizes `Γ.RightAngledArtinGroup`
canonically as `Γ.GraphProduct (fun _ : V ↦ Multiplicative ℤ)`, develops Green's reduced syllable
normal form with `syllableLength` and `support`, studies `parabolicSubgroup`, `closedStarEquivProd`,
`amalgamEquiv`, and unconditional torsion-freeness, and proves Servatius's generator-power
centralizer theorem together with the universal-vertex characterization of `Subgroup.center`.

## Main declarations
- `SimpleGraph.RightAngledArtinGroup.Syllable`, `SimpleGraph.RightAngledArtinGroup.pairProj`,
  `SimpleGraph.RightAngledArtinGroup.graphProductEquiv`,
  `SimpleGraph.RightAngledArtinGroup.evalSyllableWord`,
  `SimpleGraph.RightAngledArtinGroup.SyllableShuffleEquiv`,
  `SimpleGraph.RightAngledArtinGroup.IsReducedSyllableWord`,
  `SimpleGraph.RightAngledArtinGroup.syllableLength`, `SimpleGraph.RightAngledArtinGroup.support`,
  `SimpleGraph.RightAngledArtinGroup.parabolicSubgroup`,
  `SimpleGraph.RightAngledArtinGroup.closedStarEquivProd`,
  `SimpleGraph.RightAngledArtinGroup.vertexLinkDiagram`,
  `SimpleGraph.RightAngledArtinGroup.amalgamEquiv`,
  `SimpleGraph.RightAngledArtinGroup.instIsMulTorsionFree`,
  `SimpleGraph.RightAngledArtinGroup.commute_raagGen_zpow_iff`,
  `SimpleGraph.RightAngledArtinGroup.centralizer_raagGen_zpow`,
  `SimpleGraph.RightAngledArtinGroup.centralizerRaagGenZpowEquivProd`,
  `SimpleGraph.RightAngledArtinGroup.center_eq_parabolicSubgroup_universalVerts`,
  `SimpleGraph.RightAngledArtinGroup.centerEquivFinsupp`,
  `SimpleGraph.RightAngledArtinGroup.center_eq_bot_iff`
-/
public section
noncomputable section
namespace SimpleGraph
namespace RightAngledArtinGroup
section NormalForm
variable {V : Type*}
private lemma of_ofAdd_zpow (Γ : SimpleGraph V) (v : V) (n : ℤ) :
    GraphProduct.of Γ (fun _ : V ↦ Multiplicative ℤ) v (.ofAdd 1) ^ n =
      GraphProduct.of Γ (fun _ : V ↦ Multiplicative ℤ) v (.ofAdd n) :=
  (map_zpow _ _ n).symm.trans (congrArg _ (Multiplicative.toAdd.injective (by simp)))

/-- Canonical isomorphism `Γ.RightAngledArtinGroup ≃* Γ.GraphProduct (fun _ ↦ Multiplicative ℤ)`. -/
def graphProductEquiv (Γ : SimpleGraph V) :
    Γ.RightAngledArtinGroup ≃* Γ.GraphProduct (fun _ : V ↦ Multiplicative ℤ) :=
  MonoidHom.toMulEquiv
    (Γ.raagLift (fun v ↦ .of Γ _ v (.ofAdd 1)) fun h ↦ GraphProduct.commute_of_adj h _ _)
    (GraphProduct.lift (fun v ↦ ⟨⟨fun m ↦ Γ.raagGen v ^ m.toAdd, by simp⟩,
      fun a b ↦ by dsimp only; rw [toAdd_mul, zpow_add]⟩) fun _ _ h a b ↦
        (Γ.commute_raagGen_of_adj h).zpow_zpow a.toAdd b.toAdd)
    (Γ.raag_hom_ext fun _ ↦ by simp) (GraphProduct.hom_ext' fun _ _ ↦ by simp [of_ofAdd_zpow])

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.graphProductEquiv`. -/
theorem graphProductEquiv_def (Γ : SimpleGraph V) : graphProductEquiv Γ = MonoidHom.toMulEquiv
    (Γ.raagLift (fun v ↦ .of Γ _ v (.ofAdd 1)) fun h ↦ GraphProduct.commute_of_adj h _ _)
    (GraphProduct.lift (fun v ↦ ⟨⟨fun m ↦ Γ.raagGen v ^ m.toAdd, by simp⟩,
      fun a b ↦ by dsimp only; rw [toAdd_mul, zpow_add]⟩) fun _ _ h a b ↦
        (Γ.commute_raagGen_of_adj h).zpow_zpow a.toAdd b.toAdd)
    (Γ.raag_hom_ext fun _ ↦ by simp) (GraphProduct.hom_ext' fun _ _ ↦ by simp [of_ofAdd_zpow]) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.graphProductEquiv` on a generator `Γ.raagGen v`.
-/
@[simp, grind =] theorem graphProductEquiv_raagGen (Γ : SimpleGraph V) (v : V) :
    graphProductEquiv Γ (Γ.raagGen v) = GraphProduct.of Γ _ v (.ofAdd 1) := by
  simp [graphProductEquiv_def]

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.graphProductEquiv` on `Γ.raagGen v ^ n`. -/
@[simp, grind =] theorem graphProductEquiv_raagGen_zpow (Γ : SimpleGraph V) (v : V) (n : ℤ) :
    graphProductEquiv Γ (Γ.raagGen v ^ n) = GraphProduct.of Γ _ v (.ofAdd n) := by
  rw [map_zpow, graphProductEquiv_raagGen, of_ofAdd_zpow]

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.graphProductEquiv` on a
graph-product factor element. -/
@[simp, grind =] theorem graphProductEquiv_symm_of (Γ : SimpleGraph V) (v : V)
    (m : Multiplicative ℤ) : (graphProductEquiv Γ).symm (GraphProduct.of Γ _ v m) =
      Γ.raagGen v ^ m.toAdd := by simp [graphProductEquiv_def]

/-- The syllable alphabet `V × {m : ℤ // m ≠ 0}` of vertex--nonzero-exponent pairs over `V`. -/
abbrev Syllable (V : Type*) : Type _ := V × {m : ℤ // m ≠ 0}

/-- Evaluates a syllable word `W : List (Syllable V)` in `Γ.RightAngledArtinGroup`. -/
def evalSyllableWord (Γ : SimpleGraph V) : List (Syllable V) → Γ.RightAngledArtinGroup
  | [] => 1 | (v, m) :: W => Γ.raagGen v ^ m.val * evalSyllableWord Γ W

/-- The empty syllable word evaluates to `1`. -/
@[simp, grind =] theorem evalSyllableWord_nil (Γ : SimpleGraph V) :
    evalSyllableWord Γ ([] : List (Syllable V)) = 1 := by rfl

/-- Evaluating a cons syllable word `s :: W` multiplies `Γ.raagGen s.1 ^ s.2.1` on the left. -/
@[simp, grind =] theorem evalSyllableWord_cons (Γ : SimpleGraph V) (s : Syllable V)
    (W : List (Syllable V)) :
    evalSyllableWord Γ (s :: W) = Γ.raagGen s.1 ^ s.2.val * evalSyllableWord Γ W := by rfl

/-- Evaluation of a single-syllable word returns the corresponding generator power. -/
@[grind =] theorem evalSyllableWord_singleton (Γ : SimpleGraph V) (s : Syllable V) :
    evalSyllableWord Γ [s] = Γ.raagGen s.1 ^ s.2.val := mul_one _

/-- Evaluating a concatenation of syllable words multiplies their evaluations. -/
@[simp, grind =] theorem evalSyllableWord_append (Γ : SimpleGraph V) (W₁ W₂ : List (Syllable V)) :
    evalSyllableWord Γ (W₁ ++ W₂) = evalSyllableWord Γ W₁ * evalSyllableWord Γ W₂ := by
  induction W₁ with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]

/-- Elementary syllable shuffle swapping adjacent syllables across an edge of `Γ`. -/
inductive SyllableShuffleStep (Γ : SimpleGraph V) : List (Syllable V) → List (Syllable V) → Prop
  | swap (pre suf : List (Syllable V)) (s t : Syllable V) (h : Γ.Adj s.1 t.1) :
      SyllableShuffleStep Γ (pre ++ s :: t :: suf) (pre ++ t :: s :: suf)

/-- Shuffle equivalence `≡_sh` on syllable words generated by `SyllableShuffleStep Γ`. -/
def SyllableShuffleEquiv (Γ : SimpleGraph V) : List (Syllable V) → List (Syllable V) → Prop :=
  Relation.EqvGen (SyllableShuffleStep Γ)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.SyllableShuffleEquiv`. -/
theorem syllableShuffleEquiv_def (Γ : SimpleGraph V) (W₁ W₂ : List (Syllable V)) :
    SyllableShuffleEquiv Γ W₁ W₂ = Relation.EqvGen (SyllableShuffleStep Γ) W₁ W₂ := by rfl

/-- Syllable shuffle equivalence is reflexive. -/
@[refl] theorem SyllableShuffleEquiv.refl {Γ : SimpleGraph V} (W : List (Syllable V)) :
    SyllableShuffleEquiv Γ W W := Relation.EqvGen.refl W

/-- A single elementary shuffle step implies shuffle equivalence. -/
theorem SyllableShuffleEquiv.of_step {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (h : SyllableShuffleStep Γ W₁ W₂) : SyllableShuffleEquiv Γ W₁ W₂ := .rel _ _ h

/-- Syllable shuffle equivalence is symmetric. -/
@[symm] theorem SyllableShuffleEquiv.symm {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (h : SyllableShuffleEquiv Γ W₁ W₂) : SyllableShuffleEquiv Γ W₂ W₁ := Relation.EqvGen.symm _ _ h

/-- Syllable shuffle equivalence is transitive. -/
@[trans] theorem SyllableShuffleEquiv.trans {Γ : SimpleGraph V} {W₁ W₂ W₃ : List (Syllable V)}
    (h₁ : SyllableShuffleEquiv Γ W₁ W₂) (h₂ : SyllableShuffleEquiv Γ W₂ W₃) :
    SyllableShuffleEquiv Γ W₁ W₃ := Relation.EqvGen.trans _ _ _ h₁ h₂

/-- `W` is `Γ`-reduced if any `i < j` with equal vertex `v` have `i < k < j` non-adjacent to `v`. -/
def IsReducedSyllableWord (Γ : SimpleGraph V) (W : List (Syllable V)) : Prop :=
  ∀ i j : Fin W.length, i < j → (W[i]).1 = (W[j]).1 →
    ∃ k : Fin W.length, i < k ∧ k < j ∧ ¬ Γ.Adj (W[i]).1 (W[k]).1

/-- Characterization of `SimpleGraph.RightAngledArtinGroup.IsReducedSyllableWord`. -/
@[grind =] theorem isReducedSyllableWord_iff {Γ : SimpleGraph V} {W : List (Syllable V)} :
    IsReducedSyllableWord Γ W ↔ ∀ i j : Fin W.length, i < j → (W[i]).1 = (W[j]).1 →
      ∃ k : Fin W.length, i < k ∧ k < j ∧ ¬ Γ.Adj (W[i]).1 (W[k]).1 := Iff.rfl

/-- The empty syllable word is `Γ`-reduced. -/
@[simp] theorem isReducedSyllableWord_nil (Γ : SimpleGraph V) :
    IsReducedSyllableWord Γ ([] : List (Syllable V)) := fun i ↦ Fin.elim0 i

/-- Every single-syllable word is `Γ`-reduced. -/
@[simp] theorem isReducedSyllableWord_singleton (Γ : SimpleGraph V) (s : Syllable V) :
    IsReducedSyllableWord Γ [s] := by
  intro i j hij; have : i.val < 1 := i.isLt; have : j.val < 1 :=
      j.isLt; change i.val < j.val at hij; omega

private def toGraphSyllable (s : Syllable V) :
    GraphProduct.Syllable (fun _ : V ↦ Multiplicative ℤ) :=
  ⟨s.1, ⟨Multiplicative.ofAdd s.2.val, fun h ↦ s.2.property (Multiplicative.ofAdd.injective h)⟩⟩

private def fromGraphSyllable (s : GraphProduct.Syllable (fun _ : V ↦ Multiplicative ℤ)) :
    Syllable V := (s.1, ⟨s.2.val.toAdd, fun h ↦ s.2.property (Multiplicative.toAdd.injective h)⟩)

@[simp] private lemma toGraphSyllable_fst (s : Syllable V) : (toGraphSyllable s).1 = s.1 := rfl

private def toGraphWord (W : List (Syllable V)) :
    List (GraphProduct.Syllable (fun _ : V ↦ Multiplicative ℤ)) := W.map toGraphSyllable

private def fromGraphWord (W : List (GraphProduct.Syllable (fun _ : V ↦ Multiplicative ℤ))) :
    List (Syllable V) := W.map fromGraphSyllable

@[simp] private lemma fromGraphWord_toGraphWord (W : List (Syllable V)) :
    fromGraphWord (toGraphWord W) = W := by
  induction W with | nil => rfl | cons s _ ih =>
    rcases s with ⟨_, _, _⟩
    simpa [fromGraphWord, toGraphWord, fromGraphSyllable, toGraphSyllable] using ih

@[simp] private lemma toGraphWord_fromGraphWord
    (W : List (GraphProduct.Syllable (fun _ : V ↦ Multiplicative ℤ))) :
    toGraphWord (fromGraphWord W) = W := by
  induction W with | nil => rfl | cons s _ ih =>
    rcases s with ⟨_, _, _⟩
    simpa [fromGraphWord, toGraphWord, fromGraphSyllable, toGraphSyllable] using ih

private lemma graphProductEquiv_evalSyllableWord (Γ : SimpleGraph V) (W : List (Syllable V)) :
    graphProductEquiv Γ (evalSyllableWord Γ W) = GraphProduct.evalWord Γ (toGraphWord W) := by
  induction W with | nil => simp [toGraphWord] | cons _ _ ih =>
    simp [toGraphWord, toGraphSyllable, ih]

private lemma isReducedWord_toGraphWord_iff {Γ : SimpleGraph V} {W : List (Syllable V)} :
    GraphProduct.IsReducedWord Γ (toGraphWord W) ↔ IsReducedSyllableWord Γ W := by
  have hlen : (toGraphWord W).length = W.length := List.length_map _
  have hfst (idx : ℕ) (hidx : idx < W.length) :
      ((toGraphWord W)[idx]'(hlen.symm ▸ hidx)).1 = (W[idx]'hidx).1 := by simp [toGraphWord]
  rw [GraphProduct.isReducedWord_def, isReducedSyllableWord_iff]
  refine ⟨fun h i j hij hv ↦ ?_, fun h i j hij hv ↦ ?_⟩
  · obtain ⟨k', hik', hkj', hna⟩ := h ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩ hij
      ((hfst i.val i.isLt).trans (hv.trans (hfst j.val j.isLt).symm))
    refine ⟨⟨k'.val, hlen ▸ k'.isLt⟩, hik', hkj', ?_⟩
    change ¬ Γ.Adj (W[i.val]'i.isLt).1 (W[k'.val]'(hlen ▸ k'.isLt)).1
    rwa [← hfst i.val i.isLt, ← hfst k'.val (hlen ▸ k'.isLt)]
  · obtain ⟨k', hik', hkj', hna⟩ := h ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩ hij
      ((hfst i.val (hlen ▸ i.isLt)).symm.trans (hv.trans (hfst j.val (hlen ▸ j.isLt))))
    refine ⟨⟨k'.val, hlen.symm ▸ k'.isLt⟩, hik', hkj', ?_⟩
    change ¬ Γ.Adj ((toGraphWord W)[i.val]'i.isLt).1
        ((toGraphWord W)[k'.val]'(hlen.symm ▸ k'.isLt)).1
    rwa [hfst i.val (hlen ▸ i.isLt), hfst k'.val k'.isLt]

private lemma shuffleEquiv_toGraphWord_iff {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)} :
    GraphProduct.ShuffleEquiv Γ (toGraphWord W₁) (toGraphWord W₂) ↔
      SyllableShuffleEquiv Γ W₁ W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← fromGraphWord_toGraphWord W₁, ← fromGraphWord_toGraphWord W₂]
    rw [GraphProduct.shuffleEquiv_def] at h
    generalize toGraphWord W₁ = U₁, toGraphWord W₂ = U₂ at *
    exact h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦ .of_step (by simpa [fromGraphWord] using
      (SyllableShuffleStep.swap (fromGraphWord pre) (fromGraphWord suf) (fromGraphSyllable s)
        (fromGraphSyllable t) hadj))) (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm)
      fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
  · rw [syllableShuffleEquiv_def] at h
    exact h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦ .of_step (by simpa [toGraphWord] using
      (GraphProduct.ShuffleStep.swap (toGraphWord pre) (toGraphWord suf) (toGraphSyllable s)
        (toGraphSyllable t) hadj))) (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm)
      fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

/-- Shuffle-equivalent syllable words have the same evaluation in `Γ.RightAngledArtinGroup`. -/
theorem SyllableShuffleEquiv.evalSyllableWord_eq {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (h : SyllableShuffleEquiv Γ W₁ W₂) : evalSyllableWord Γ W₁ = evalSyllableWord Γ W₂ :=
  (graphProductEquiv Γ).injective <| by
    simpa only [graphProductEquiv_evalSyllableWord] using
      (shuffleEquiv_toGraphWord_iff.mpr h).evalWord_eq

/-- Shuffle-equivalent syllable words preserve reducedness. -/
theorem SyllableShuffleEquiv.isReducedSyllableWord_iff {Γ : SimpleGraph V}
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    IsReducedSyllableWord Γ W₁ ↔ IsReducedSyllableWord Γ W₂ := by
  rw [← isReducedWord_toGraphWord_iff, ← isReducedWord_toGraphWord_iff]
  exact (shuffleEquiv_toGraphWord_iff.mpr h).isReducedWord_iff

/-- **Green's Normal Form (Existence)**: every `g` is the evaluation of a `Γ`-reduced word. -/
theorem exists_isReducedSyllableWord_evalSyllableWord_eq {Γ : SimpleGraph V}
    (g : Γ.RightAngledArtinGroup) :
    ∃ W : List (Syllable V), IsReducedSyllableWord Γ W ∧ evalSyllableWord Γ W = g := by
  obtain ⟨U, hU, h⟩ := GraphProduct.exists_isReducedWord_evalWord_eq (graphProductEquiv Γ g)
  exact ⟨fromGraphWord U, by rwa [← isReducedWord_toGraphWord_iff, toGraphWord_fromGraphWord],
    (graphProductEquiv Γ).injective (by
      rw [graphProductEquiv_evalSyllableWord, toGraphWord_fromGraphWord, h])⟩

/-- **Green's Normal Form (Uniqueness)**: `Γ`-reduced words have equal evaluation iff shuffle-eq. -/
theorem evalSyllableWord_eq_evalSyllableWord_iff {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (h₁ : IsReducedSyllableWord Γ W₁) (h₂ : IsReducedSyllableWord Γ W₂) :
    evalSyllableWord Γ W₁ = evalSyllableWord Γ W₂ ↔ SyllableShuffleEquiv Γ W₁ W₂ := by
  rw [← (graphProductEquiv Γ).injective.eq_iff, graphProductEquiv_evalSyllableWord,
    graphProductEquiv_evalSyllableWord, GraphProduct.evalWord_eq_evalWord_iff
      (isReducedWord_toGraphWord_iff.mpr h₁) (isReducedWord_toGraphWord_iff.mpr h₂),
    shuffleEquiv_toGraphWord_iff]

/-- A `Γ`-reduced syllable word evaluates to `1` in `Γ.RightAngledArtinGroup` iff it is empty. -/
theorem evalSyllableWord_eq_one_iff {Γ : SimpleGraph V} {W : List (Syllable V)}
    (hW : IsReducedSyllableWord Γ W) : evalSyllableWord Γ W = 1 ↔ W = [] := by
  rw [← (graphProductEquiv Γ).injective.eq_iff, map_one, graphProductEquiv_evalSyllableWord,
    GraphProduct.evalWord_eq_one_iff (isReducedWord_toGraphWord_iff.mpr hW)]
  exact ⟨fun h ↦ Function.LeftInverse.injective fromGraphWord_toGraphWord (h.trans rfl),
    fun h ↦ h ▸ rfl⟩

/-- Well-defined syllable length `ℓ_syl(g)` of `g : Γ.RightAngledArtinGroup`. -/
def syllableLength {Γ : SimpleGraph V} (g : Γ.RightAngledArtinGroup) : ℕ :=
  GraphProduct.syllableLength (graphProductEquiv Γ g)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.syllableLength`. -/
theorem syllableLength_def {Γ : SimpleGraph V} (g : Γ.RightAngledArtinGroup) :
    syllableLength g = GraphProduct.syllableLength (graphProductEquiv Γ g) := by rfl

/-- The syllable length of a `Γ`-reduced syllable word equals its list length. -/
@[simp, grind =] theorem syllableLength_evalSyllableWord_of_isReducedSyllableWord
    {Γ : SimpleGraph V} {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ W) :
    syllableLength (evalSyllableWord Γ W) = W.length := by
  rw [syllableLength_def, graphProductEquiv_evalSyllableWord,
    GraphProduct.syllableLength_evalWord_of_isReducedWord (isReducedWord_toGraphWord_iff.mpr hW),
    toGraphWord, List.length_map]

/-- Syllable length of an evaluated syllable word is at most the word's length. -/
theorem syllableLength_evalSyllableWord_le {Γ : SimpleGraph V} (W : List (Syllable V)) :
    syllableLength (evalSyllableWord Γ W) ≤ W.length := by
  simpa [syllableLength_def, graphProductEquiv_evalSyllableWord, toGraphWord] using
    GraphProduct.syllableLength_evalWord_le (toGraphWord W)

/-- Well-defined finite vertex support `supp(g) : Finset V` of `g : Γ.RightAngledArtinGroup`. -/
def support {Γ : SimpleGraph V} (g : Γ.RightAngledArtinGroup) : Finset V :=
  GraphProduct.support (graphProductEquiv Γ g)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.support`. -/
theorem support_def {Γ : SimpleGraph V} (g : Γ.RightAngledArtinGroup) :
    support g = GraphProduct.support (graphProductEquiv Γ g) := by rfl

/-- Vertex support of a `Γ`-reduced syllable word consists of the vertices occurring in its
syllables. -/
@[simp, grind =] theorem mem_support_evalSyllableWord_of_isReducedSyllableWord {Γ : SimpleGraph V}
    {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ W) {v : V} :
    v ∈ support (evalSyllableWord Γ W) ↔ ∃ s ∈ W, s.1 = v := by
  rw [support_def, graphProductEquiv_evalSyllableWord,
    GraphProduct.support_evalWord_of_isReducedWord (isReducedWord_toGraphWord_iff.mpr hW),
    GraphProduct.mem_wordSupport_iff]
  refine ⟨fun ⟨s, hs, hv⟩ ↦ ?_, fun ⟨s, hs, hv⟩ ↦ ⟨toGraphSyllable s, List.mem_map_of_mem hs, hv⟩⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact ⟨t, ht, hv⟩

/-- The full parabolic subgroup `(induceHom Γ U).range ≤ Γ.RightAngledArtinGroup`. -/
def parabolicSubgroup (Γ : SimpleGraph V) (U : Set V) : Subgroup Γ.RightAngledArtinGroup :=
  (induceHom Γ U).range

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.parabolicSubgroup`. -/
theorem parabolicSubgroup_def (Γ : SimpleGraph V) (U : Set V) :
    parabolicSubgroup Γ U = (induceHom Γ U).range := by rfl

/-- Definitional membership characterization for
`SimpleGraph.RightAngledArtinGroup.parabolicSubgroup`. -/
theorem mem_parabolicSubgroup_def {Γ : SimpleGraph V} {U : Set V} {g : Γ.RightAngledArtinGroup} :
    g ∈ parabolicSubgroup Γ U ↔ ∃ x, induceHom Γ U x = g := Iff.rfl
end NormalForm
section ParabolicAndAmalgam
variable {V : Type*}
section LengthSupportParabolic
variable {Γ : SimpleGraph V}
/-- The identity element `1` has syllable length `0`. -/
@[simp, grind =] theorem syllableLength_one : syllableLength (1 : Γ.RightAngledArtinGroup) = 0 := by
  rw [syllableLength_def, map_one, GraphProduct.syllableLength_one]

/-- The syllable length of `g : Γ.RightAngledArtinGroup` is zero if and only if `g = 1`. -/
@[simp, grind =] theorem syllableLength_eq_zero_iff {g : Γ.RightAngledArtinGroup} :
    syllableLength g = 0 ↔ g = 1 := by
  rw [syllableLength_def, GraphProduct.syllableLength_eq_zero_iff, MulEquiv.map_eq_one_iff]

/-- The identity element `1` has empty vertex support. -/
@[simp, grind =] theorem support_one : support (1 : Γ.RightAngledArtinGroup) = ∅ := by
  rw [support_def, map_one, GraphProduct.support_one]

/-- The vertex support of `g : Γ.RightAngledArtinGroup` is empty if and only if `g = 1`. -/
@[simp, grind =] theorem support_eq_empty_iff {g : Γ.RightAngledArtinGroup} :
    support g = ∅ ↔ g = 1 := by
  rw [support_def, GraphProduct.support_eq_empty_iff, MulEquiv.map_eq_one_iff]

private def invSyllable (s : Syllable V) : Syllable V :=
    (s.1, ⟨-s.2.val, neg_ne_zero.mpr s.2.property⟩)

private lemma evalSyllableWord_reverse_map_invSyllable (W : List (Syllable V)) :
    evalSyllableWord Γ (W.reverse.map invSyllable) = (evalSyllableWord Γ W)⁻¹ := by
  induction W with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, List.map_append, evalSyllableWord_append, ih]
    simp [invSyllable, zpow_neg]

private lemma isReducedSyllableWord_reverse_map_invSyllable {W : List (Syllable V)}
    (hW : IsReducedSyllableWord Γ W) : IsReducedSyllableWord Γ (W.reverse.map invSyllable) := by
  have hlen : (W.reverse.map invSyllable).length = W.length := by simp
  have hfst (t : ℕ) (ht : t < W.length) : ((W.reverse.map invSyllable)[t]'(hlen.symm ▸ ht)).1 =
      (W[W.length - 1 - t]'(by omega)).1 := by simp [invSyllable]
  intro i j hij hv
  have hi_lt : i.val < W.length := hlen ▸ i.isLt; have hj_lt : j.val < W.length := hlen ▸ j.isLt
  have hij_nat : i.val < j.val := hij
  have hv' : (W[W.length - 1 - j.val]'(by omega)).1 = (W[W.length - 1 - i.val]'(by omega)).1 :=
    ((hfst j.val hj_lt).symm.trans hv.symm).trans (hfst i.val hi_lt)
  obtain ⟨k', hik', hkj', hna⟩ :=
      hW ⟨W.length - 1 - j.val, by omega⟩ ⟨W.length - 1 - i.val, by omega⟩
    (by change W.length - 1 - j.val < W.length - 1 - i.val; omega) hv'
  have hk'_lt : k'.val < W.length := k'.isLt
  let k : Fin (W.reverse.map invSyllable).length := ⟨W.length - 1 - k'.val, by omega⟩
  refine ⟨k, by change i.val < W.length - 1 - k'.val; change k'.val < W.length - 1 -
      i.val at hkj'; omega,
    by change W.length - 1 - k'.val < j.val; change W.length - 1 -
        j.val < k'.val at hik'; omega, ?_⟩
  have hk_eq : ((W.reverse.map invSyllable)[k]).1 = (W[k']).1 := by
    simpa [k, show W.length - 1 - (W.length - 1 - k'.val) = k'.val by omega] using
      hfst (W.length - 1 - k'.val) (by omega)
  rwa [show ((W.reverse.map invSyllable)[i]).1 = _ from hfst i.val hi_lt, hk_eq, ← hv']

/-- Inversion preserves syllable length in `Γ.RightAngledArtinGroup`. -/
@[simp, grind =] theorem syllableLength_inv (g : Γ.RightAngledArtinGroup) :
    syllableLength g⁻¹ = syllableLength g := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  rw [← evalSyllableWord_reverse_map_invSyllable,
    syllableLength_evalSyllableWord_of_isReducedSyllableWord
      (isReducedSyllableWord_reverse_map_invSyllable hW),
    syllableLength_evalSyllableWord_of_isReducedSyllableWord hW]; simp

/-- Syllable length is subadditive under multiplication in `Γ.RightAngledArtinGroup`. -/
theorem syllableLength_mul_le (g h : Γ.RightAngledArtinGroup) :
    syllableLength (g * h) ≤ syllableLength g + syllableLength h := by
  obtain ⟨Wg, hWg, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  obtain ⟨Wh, hWh, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq h
  rw [← evalSyllableWord_append, syllableLength_evalSyllableWord_of_isReducedSyllableWord hWg,
    syllableLength_evalSyllableWord_of_isReducedSyllableWord hWh, ← List.length_append]
  exact syllableLength_evalSyllableWord_le (Wg ++ Wh)

/-- Any nonzero power of `Γ.raagGen v` has syllable length `1`. -/
theorem syllableLength_raagGen_zpow {v : V} {n : ℤ} (hn : n ≠ 0) :
    syllableLength (Γ.raagGen v ^ n) = 1 := by
  rw [syllableLength_def, graphProductEquiv_raagGen_zpow]
  exact GraphProduct.syllableLength_of_ne_one fun h ↦ hn (Multiplicative.ofAdd.injective h)

/-- Every vertex generator `Γ.raagGen v` has syllable length `1`. -/
@[simp, grind =] theorem syllableLength_raagGen (v : V) : syllableLength (Γ.raagGen v) = 1 := by
  simpa using syllableLength_raagGen_zpow (Γ := Γ) (v := v) Int.one_ne_zero

/-- Any nonzero power of `Γ.raagGen v` has singleton vertex support `{v}`. -/
theorem support_raagGen_zpow {v : V} {n : ℤ} (hn : n ≠ 0) : support (Γ.raagGen v ^ n) = {v} := by
  rw [support_def, graphProductEquiv_raagGen_zpow]
  exact GraphProduct.support_of_ne_one fun h ↦ hn (Multiplicative.ofAdd.injective h)

/-- Every vertex generator `Γ.raagGen v` has singleton vertex support `{v}`. -/
@[simp, grind =] theorem support_raagGen (v : V) : support (Γ.raagGen v) = {v} := by
  simpa using support_raagGen_zpow (Γ := Γ) (v := v) Int.one_ne_zero

private lemma graphProductEquiv_induceHom_apply (U : Set V) (x : (Γ.induce U).RightAngledArtinGroup)
    : graphProductEquiv Γ (induceHom Γ U x) = GraphProduct.induceHom Γ (fun _ : V ↦ Multiplicative
      ℤ) U (graphProductEquiv (Γ.induce U) x) :=
  DFunLike.congr_fun (show (graphProductEquiv Γ).toMonoidHom.comp (induceHom Γ U) =
    (GraphProduct.induceHom Γ (fun _ : V ↦ Multiplicative ℤ) U).comp
      (graphProductEquiv (Γ.induce U)).toMonoidHom from
    (Γ.induce U).raag_hom_ext fun u ↦ by simp) x

/-- Support characterization: `g ∈ parabolicSubgroup Γ U ↔ (support g : Set V) ⊆ U`. -/
@[simp, grind =] theorem mem_parabolicSubgroup_iff_support_subset {U : Set V}
    {g : Γ.RightAngledArtinGroup} : g ∈ parabolicSubgroup Γ U ↔ (support g : Set V) ⊆ U := by
  rw [mem_parabolicSubgroup_def, support_def,
    ← GraphProduct.mem_parabolicSubgroup_iff_support_subset, GraphProduct.mem_parabolicSubgroup_def]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨graphProductEquiv (Γ.induce U) x, hx ▸
    (graphProductEquiv_induceHom_apply U x).symm⟩, fun ⟨y, hy⟩ ↦
    ⟨(graphProductEquiv (Γ.induce U)).symm y, (graphProductEquiv Γ).injective ?_⟩⟩
  rw [graphProductEquiv_induceHom_apply, MulEquiv.apply_symm_apply, hy]

/-- Inversion preserves vertex support in `Γ.RightAngledArtinGroup`. -/
@[simp, grind =] theorem support_inv (g : Γ.RightAngledArtinGroup) : support g⁻¹ = support g := by
  have hsub (x : Γ.RightAngledArtinGroup) : support x⁻¹ ⊆ support x := Finset.coe_subset.mp <|
    mem_parabolicSubgroup_iff_support_subset.mp <| Subgroup.inv_mem _
      (mem_parabolicSubgroup_iff_support_subset.mpr Set.Subset.rfl)
  exact Finset.Subset.antisymm (hsub g) (by simpa only [inv_inv] using hsub g⁻¹)

/-- Vertex support of a product is contained in the union of the supports of the factors. -/
theorem support_mul_subset (g h : Γ.RightAngledArtinGroup) :
    (support (g * h) : Set V) ⊆ support g ∪ support h :=
  mem_parabolicSubgroup_iff_support_subset.mp <| Subgroup.mul_mem _
    (mem_parabolicSubgroup_iff_support_subset.mpr Set.subset_union_left)
    (mem_parabolicSubgroup_iff_support_subset.mpr Set.subset_union_right)

/-- A vertex generator `Γ.raagGen v` belongs to `parabolicSubgroup Γ U` if and only if `v ∈ U`. -/
@[grind =] theorem raagGen_mem_parabolicSubgroup_iff {U : Set V} {v : V} :
    Γ.raagGen v ∈ parabolicSubgroup Γ U ↔ v ∈ U := by
  rw [mem_parabolicSubgroup_iff_support_subset, support_raagGen]; simp

/-- The full parabolic subgroup on the empty vertex set is trivial. -/
@[simp, grind =] theorem parabolicSubgroup_empty : parabolicSubgroup Γ ∅ = ⊥ := by
  ext g; simp [Set.subset_empty_iff]

/-- The full parabolic subgroup on `Set.univ` is the entire Right-Angled Artin Group. -/
@[simp, grind =] theorem parabolicSubgroup_univ : parabolicSubgroup Γ Set.univ = ⊤ := by ext g; simp

/-- Two full parabolic subgroups are equal if and only if their vertex subsets are equal. -/
@[simp, grind =] theorem parabolicSubgroup_eq_iff {U₁ U₂ : Set V} :
    parabolicSubgroup Γ U₁ = parabolicSubgroup Γ U₂ ↔ U₁ = U₂ :=
  ⟨fun h ↦ Set.ext fun v ↦ by
    rw [← raagGen_mem_parabolicSubgroup_iff (Γ := Γ), h, raagGen_mem_parabolicSubgroup_iff],
    fun h ↦ h ▸ rfl⟩

/-- Binary intersection of full parabolic subgroups: `A_Γ(U₁) ⊓ A_Γ(U₂) = A_Γ(U₁ ∩ U₂)`. -/
@[simp, grind =] theorem parabolicSubgroup_inf (U₁ U₂ : Set V) :
    parabolicSubgroup Γ U₁ ⊓ parabolicSubgroup Γ U₂ = parabolicSubgroup Γ (U₁ ∩ U₂) := by
  ext g; simp [Subgroup.mem_inf, Set.subset_inter_iff]
end LengthSupportParabolic
section SplittingAndTorsion
variable (Γ : SimpleGraph V)
/-- Canonical homomorphism between induced-subgraph Right-Angled Artin Groups for `U₁ ⊆ U₂`. -/
def induceHomOfSubset {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    (Γ.induce U₁).RightAngledArtinGroup →* (Γ.induce U₂).RightAngledArtinGroup :=
  (Γ.induce U₁).raagLift (fun u ↦ (Γ.induce U₂).raagGen ⟨u.val, h u.property⟩) fun hadj ↦
    (Γ.induce U₂).commute_raagGen_of_adj hadj

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.induceHomOfSubset`. -/
theorem induceHomOfSubset_def {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) : induceHomOfSubset Γ h =
    (Γ.induce U₁).raagLift (fun u ↦ (Γ.induce U₂).raagGen ⟨u.val, h u.property⟩) fun hadj ↦
      (Γ.induce U₂).commute_raagGen_of_adj hadj := by rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.induceHomOfSubset` on a generator. -/
@[simp, grind =] theorem induceHomOfSubset_raagGen {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) (u : U₁) :
    induceHomOfSubset Γ h ((Γ.induce U₁).raagGen u) =
        (Γ.induce U₂).raagGen ⟨u.val, h u.property⟩ := by
  rw [induceHomOfSubset_def, raagLift_raagGen]

/-- Composing `induceHom Γ U₂` with `induceHomOfSubset Γ h` recovers `induceHom Γ U₁`. -/
@[simp] theorem induceHom_comp_induceHomOfSubset {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    (induceHom Γ U₂).comp (induceHomOfSubset Γ h) = induceHom Γ U₁ := by
  apply (Γ.induce U₁).raag_hom_ext; intro u; simp

/-- Pointwise compatibility of `induceHom` with `induceHomOfSubset`. -/
@[simp, grind =] theorem induceHom_induceHomOfSubset {U₁ U₂ : Set V} (h : U₁ ⊆ U₂)
    (x : (Γ.induce U₁).RightAngledArtinGroup) :
    induceHom Γ U₂ (induceHomOfSubset Γ h x) = induceHom Γ U₁ x :=
  DFunLike.congr_fun (induceHom_comp_induceHomOfSubset Γ h) x

/-- For any inclusion `U₁ ⊆ U₂`, `induceHomOfSubset Γ h` is injective. -/
theorem induceHomOfSubset_injective {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    Function.Injective (induceHomOfSubset Γ h) :=
  .of_comp (f := induceHom Γ U₂) fun _ _ hxy ↦ induceHom_injective Γ U₁ (by simpa using hxy)

/-- **Closed-Star Product Decomposition**: for every vertex `w : V`,
`A(Γ[insert w (Γ.neighborSet w)]) ≃* Multiplicative ℤ × A(Γ[Γ.neighborSet w])`. -/
def closedStarEquivProd (w : V) : (Γ.induce (insert w (Γ.neighborSet w))).RightAngledArtinGroup ≃*
    Multiplicative ℤ × (Γ.induce (Γ.neighborSet w)).RightAngledArtinGroup :=
  (graphProductEquiv (Γ.induce (insert w (Γ.neighborSet w)))).trans <|
    (GraphProduct.closedStarEquivProd Γ (fun _ : V ↦ Multiplicative ℤ) w).trans <|
      MulEquiv.prodCongr (MulEquiv.refl _) (graphProductEquiv (Γ.induce (Γ.neighborSet w))).symm

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.closedStarEquivProd`. -/
theorem closedStarEquivProd_def (w : V) : closedStarEquivProd Γ w =
    ((graphProductEquiv (Γ.induce (insert w (Γ.neighborSet w)))).trans <|
      (GraphProduct.closedStarEquivProd Γ (fun _ : V ↦ Multiplicative ℤ) w).trans <|
        (MulEquiv.refl _).prodCongr (graphProductEquiv (Γ.induce (Γ.neighborSet w))).symm) := by rfl

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.closedStarEquivProd`. -/
@[simp, grind =] theorem closedStarEquivProd_symm_apply (w : V) (m : Multiplicative ℤ)
    (c : (Γ.induce (Γ.neighborSet w)).RightAngledArtinGroup) : (closedStarEquivProd Γ w).symm (m, c)
      = (Γ.induce (insert w (Γ.neighborSet w))).raagGen ⟨w, Set.mem_insert w _⟩ ^ m.toAdd *
        induceHomOfSubset Γ (Set.subset_insert w (Γ.neighborSet w)) c := by
  apply (graphProductEquiv (Γ.induce (insert w (Γ.neighborSet w)))).injective
  have hhom : (graphProductEquiv (Γ.induce (insert w (Γ.neighborSet w)))).toMonoidHom.comp
      (induceHomOfSubset Γ (Set.subset_insert w (Γ.neighborSet w))) =
      (GraphProduct.induceHomOfSubset Γ (fun _ : V ↦ Multiplicative ℤ)
        (Set.subset_insert w (Γ.neighborSet w))).comp
          (graphProductEquiv (Γ.induce (Γ.neighborSet w))).toMonoidHom :=
    (Γ.induce (Γ.neighborSet w)).raag_hom_ext fun u ↦ by simp
  have hcomm_ind := DFunLike.congr_fun hhom c
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hcomm_ind
  rw [closedStarEquivProd_def]
  simp [show ((MulEquiv.refl _).prodCongr (graphProductEquiv _).symm).symm (m, c) =
    (m, graphProductEquiv _ c) from rfl, hcomm_ind]

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.closedStarEquivProd` on the star center `w`. -/
@[simp, grind =] theorem closedStarEquivProd_raagGen_self (w : V) : closedStarEquivProd Γ w
    ((Γ.induce (insert w (Γ.neighborSet w))).raagGen ⟨w, Set.mem_insert w _⟩) = (.ofAdd 1, 1) :=
  (closedStarEquivProd Γ w).symm.injective (by simp)

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.closedStarEquivProd` on a neighbor `u` of `w`. -/
@[simp, grind =] theorem closedStarEquivProd_raagGen_neighbor (w : V) {u : V}
    (hu : u ∈ Γ.neighborSet w) : closedStarEquivProd Γ w
      ((Γ.induce (insert w (Γ.neighborSet w))).raagGen ⟨u, Set.mem_insert_of_mem w hu⟩) =
      (1, (Γ.induce (Γ.neighborSet w)).raagGen ⟨u, hu⟩) :=
  (closedStarEquivProd Γ w).symm.injective (by simp)

/-- Factor groups `A(Γ[{w}ᶜ])` (`false`) and `A(Γ[insert w (Γ.neighborSet w)])` (`true`) at `w`. -/
abbrev VertexLinkFactor (w : V) : Bool → Type _
  | false => (Γ.induce {w}ᶜ).RightAngledArtinGroup
  | true => (Γ.induce (insert w (Γ.neighborSet w))).RightAngledArtinGroup

/-- Group instance on each leg `VertexLinkFactor Γ w b`. -/
instance instGroupVertexLinkFactor (w : V) : ∀ b, Group (VertexLinkFactor Γ w b)
  | false | true => inferInstance

/-- Amalgamation diagram `A(Γ[lk_Γ(w)]) →* VertexLinkFactor Γ w b` over `Γ.neighborSet w`. -/
def vertexLinkDiagram (w : V) :
    ∀ b : Bool, (Γ.induce (Γ.neighborSet w)).RightAngledArtinGroup →* VertexLinkFactor Γ w b
  | false => induceHomOfSubset Γ fun u hu ↦ ((Γ.mem_neighborSet w u).mp hu).ne'
  | true => induceHomOfSubset Γ (Set.subset_insert w (Γ.neighborSet w))

/-- Both leg homomorphisms of `vertexLinkDiagram Γ w` are injective. -/
theorem vertexLinkDiagram_injective (w : V) : ∀ b, Function.Injective (vertexLinkDiagram Γ w b)
  | false => induceHomOfSubset_injective Γ fun u hu ↦ ((Γ.mem_neighborSet w u).mp hu).ne'
  | true => induceHomOfSubset_injective Γ (Set.subset_insert w (Γ.neighborSet w))

private def amalgamFromPushout (w : V) :
    Monoid.PushoutI (vertexLinkDiagram Γ w) →* Γ.RightAngledArtinGroup :=
  Monoid.PushoutI.lift (fun | false => induceHom Γ {w}ᶜ | true => induceHom Γ (insert w _))
    (induceHom Γ (Γ.neighborSet w)) fun
      | false => induceHom_comp_induceHomOfSubset Γ fun u hu ↦ ((Γ.mem_neighborSet w u).mp hu).ne'
      | true => induceHom_comp_induceHomOfSubset Γ (Set.subset_insert w (Γ.neighborSet w))

private lemma amalgamGen_link_eq (w : V) {u : V} (hadj : Γ.Adj w u) :
    Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) false ((Γ.induce {w}ᶜ).raagGen ⟨u, hadj.ne'⟩) =
      Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) true
        ((Γ.induce (insert w (Γ.neighborSet w))).raagGen ⟨u, Set.mem_insert_of_mem w hadj⟩) := by
  have h₁ := (induceHomOfSubset_raagGen Γ (U₁ := Γ.neighborSet w) (U₂ := {w}ᶜ)
    (fun z hz ↦ ((Γ.mem_neighborSet w z).mp hz).ne') ⟨u, hadj⟩).symm
  have h₂ := (induceHomOfSubset_raagGen Γ (Set.subset_insert w (Γ.neighborSet w)) ⟨u, hadj⟩).symm
  change _ = vertexLinkDiagram Γ w false _ at h₁; change _ = vertexLinkDiagram Γ w true _ at h₂
  rw [h₁, h₂, Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]

private def amalgamGenMap (w v : V) : Monoid.PushoutI (vertexLinkDiagram Γ w) := by
  classical exact if hv : v = w then (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) true
    ((Γ.induce (insert w (Γ.neighborSet w))).raagGen ⟨v, Set.mem_insert_iff.mpr (.inl hv)⟩))
  else Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) false ((Γ.induce {w}ᶜ).raagGen ⟨v, hv⟩)

private lemma amalgamGenMap_self (w : V) : amalgamGenMap Γ w w = Monoid.PushoutI.of
    (φ := vertexLinkDiagram Γ w) true ((Γ.induce _).raagGen ⟨w, Set.mem_insert w _⟩) := by
  dsimp only [amalgamGenMap]; classical simp

private lemma amalgamGenMap_of_ne (w : V) {v : V} (hv : v ≠ w) : amalgamGenMap Γ w v =
    Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) false ((Γ.induce {w}ᶜ).raagGen ⟨v, hv⟩) := by
  dsimp only [amalgamGenMap]; classical simp [hv]

private lemma commute_amalgamGenMap (w : V) {x y : V} (hadj : Γ.Adj x y) :
    Commute (amalgamGenMap Γ w x) (amalgamGenMap Γ w y) := by
  classical
  if hx : x = w then
    subst hx; rw [amalgamGenMap_self, amalgamGenMap_of_ne Γ x hadj.ne', amalgamGen_link_eq Γ x hadj]
    exact ((Γ.induce _).commute_raagGen_of_adj (u := ⟨x, Set.mem_insert x _⟩)
      (v := ⟨y, Set.mem_insert_of_mem x hadj⟩) hadj).map (Monoid.PushoutI.of true)
  else if hy : y = w then
    subst hy; rw [amalgamGenMap_of_ne Γ y hx, amalgamGenMap_self, amalgamGen_link_eq Γ y hadj.symm]
    exact ((Γ.induce _).commute_raagGen_of_adj (u := ⟨x, Set.mem_insert_of_mem y hadj.symm⟩)
      (v := ⟨y, Set.mem_insert y _⟩) hadj).map (Monoid.PushoutI.of true)
  else
    rw [amalgamGenMap_of_ne Γ w hx, amalgamGenMap_of_ne Γ w hy]
    exact ((Γ.induce {w}ᶜ).commute_raagGen_of_adj (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hadj).map
      (Monoid.PushoutI.of false)

private def amalgamToPushout (w : V) :
    Γ.RightAngledArtinGroup →* Monoid.PushoutI (vertexLinkDiagram Γ w) :=
  Γ.raagLift (amalgamGenMap Γ w) fun hadj ↦ commute_amalgamGenMap Γ w hadj

@[simp] private lemma amalgamToPushout_raagGen (w v : V) :
    amalgamToPushout Γ w (Γ.raagGen v) = amalgamGenMap Γ w v :=
  Γ.raagLift_raagGen (amalgamGenMap Γ w) (fun hadj ↦ commute_amalgamGenMap Γ w hadj) v

/-- **Vertex-Link Amalgamated Product Splitting**: for every vertex `w : V`,
`Γ.RightAngledArtinGroup` is canonically isomorphic to `Monoid.PushoutI (vertexLinkDiagram Γ w)`. -/
def amalgamEquiv (w : V) : Γ.RightAngledArtinGroup ≃* Monoid.PushoutI (vertexLinkDiagram Γ w) :=
  MonoidHom.toMulEquiv (amalgamToPushout Γ w) (amalgamFromPushout Γ w)
    (Γ.raag_hom_ext fun v ↦ by
      classical dsimp only [amalgamFromPushout, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [amalgamToPushout_raagGen]
      if hvw : v = w then subst hvw; rw [amalgamGenMap_self]; simp
      else rw [amalgamGenMap_of_ne Γ w hvw]; simp)
    (Monoid.PushoutI.hom_ext_nonempty fun
      | false => (Γ.induce {w}ᶜ).raag_hom_ext fun ⟨u, hu⟩ ↦ by
          dsimp only [amalgamFromPushout, MonoidHom.comp_apply, MonoidHom.id_apply]
          rw [Monoid.PushoutI.lift_of]
          change amalgamToPushout Γ w (induceHom Γ {w}ᶜ ((Γ.induce {w}ᶜ).raagGen ⟨u, hu⟩)) = _
          rw [induceHom_raagGen, amalgamToPushout_raagGen, amalgamGenMap_of_ne Γ w hu]
      | true => (Γ.induce (insert w (Γ.neighborSet w))).raag_hom_ext fun ⟨v, hv⟩ ↦ by
          classical dsimp only [amalgamFromPushout, MonoidHom.comp_apply, MonoidHom.id_apply]
          rw [Monoid.PushoutI.lift_of]
          change amalgamToPushout Γ w (induceHom Γ (insert w (Γ.neighborSet w))
            ((Γ.induce (insert w (Γ.neighborSet w))).raagGen ⟨v, hv⟩)) = _
          rw [induceHom_raagGen, amalgamToPushout_raagGen]
          if hvw : v = w then subst hvw; exact amalgamGenMap_self Γ v
          else
            rw [amalgamGenMap_of_ne Γ w hvw]
            exact amalgamGen_link_eq Γ w ((Set.mem_insert_iff.mp hv).resolve_left hvw))

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.amalgamEquiv` on the splitting vertex `w`. -/
@[simp, grind =] theorem amalgamEquiv_raagGen_self (w : V) : amalgamEquiv Γ w (Γ.raagGen w) =
    Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) true
      ((Γ.induce (insert w (Γ.neighborSet w))).raagGen ⟨w, Set.mem_insert w _⟩) :=
  (amalgamToPushout_raagGen Γ w w).trans (amalgamGenMap_self Γ w)

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.amalgamEquiv` on a vertex `v ≠ w`. -/
@[simp, grind =] theorem amalgamEquiv_raagGen_of_ne (w : V) {v : V} (hv : v ≠ w) :
    amalgamEquiv Γ w (Γ.raagGen v) =
      Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) false ((Γ.induce {w}ᶜ).raagGen ⟨v, hv⟩) :=
  (amalgamToPushout_raagGen Γ w v).trans (amalgamGenMap_of_ne Γ w hv)

/-- Action of `(amalgamEquiv Γ w).symm` on the complement-of-`w` factor (`false`). -/
@[grind =] theorem amalgamEquiv_symm_of_false (w : V)
    (x : (Γ.induce {w}ᶜ).RightAngledArtinGroup) : (amalgamEquiv Γ w).symm
      (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) false x) = induceHom Γ {w}ᶜ x := by
  change amalgamFromPushout Γ w (Monoid.PushoutI.of false x) = _; simp [amalgamFromPushout]

/-- Action of `(amalgamEquiv Γ w).symm` on the closed-star-of-`w` factor (`true`). -/
@[grind =] theorem amalgamEquiv_symm_of_true (w : V)
    (x : VertexLinkFactor Γ w true) : (amalgamEquiv Γ w).symm
      (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ w) true x) = induceHom Γ _ x := by
  change amalgamFromPushout Γ w (Monoid.PushoutI.of true x) = _; simp [amalgamFromPushout]

/-- Action of `(amalgamEquiv Γ w).symm` on the amalgamated link subgroup base. -/
@[simp, grind =] theorem amalgamEquiv_symm_base (w : V)
    (x : (Γ.induce (Γ.neighborSet w)).RightAngledArtinGroup) : (amalgamEquiv Γ w).symm
      (Monoid.PushoutI.base (vertexLinkDiagram Γ w) x) = induceHom Γ (Γ.neighborSet w) x := by
  change amalgamFromPushout Γ w (Monoid.PushoutI.base _ x) = _; simp [amalgamFromPushout]

/-- **Unconditional Torsion-Freeness**: `Γ.RightAngledArtinGroup` is torsion-free for every `Γ`. -/
instance instIsMulTorsionFree : IsMulTorsionFree Γ.RightAngledArtinGroup :=
  .of_not_isOfFinOrder fun _ hg hfin ↦
    not_isOfFinOrder_of_isMulTorsionFree (by simpa [MulEquiv.map_eq_one_iff] using hg)
      ((graphProductEquiv Γ).toMonoidHom.isOfFinOrder hfin)

/-- If `g ^ n = 1` in `Γ.RightAngledArtinGroup` for `1 ≤ n`, then `g = 1`. -/
theorem eq_one_of_pow_eq_one {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup} {n : ℕ}
    (hn : 1 ≤ n) (h : g ^ n = 1) : g = 1 := (pow_eq_one_iff.mp h).resolve_right (by omega)
end SplittingAndTorsion
end ParabolicAndAmalgam
section CentralizerAndCenter
variable {V : Type*}
/-- Ordered sublist `π_{v, w}(W)` retaining all syllables in `W` whose vertex equals `v` or `w`. -/
def pairProj (v w : V) (W : List (Syllable V)) : List (Syllable V) := by
  classical exact W.filter fun s ↦ decide (s.1 = v ∨ s.1 = w)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.pairProj`. -/
theorem pairProj_def (v w : V) (W : List (Syllable V)) :
    pairProj v w W = by classical exact W.filter fun s ↦ decide (s.1 = v ∨ s.1 = w) := by rfl

/-- `SimpleGraph.RightAngledArtinGroup.pairProj` maps the empty word to the empty word. -/
@[simp, grind =] theorem pairProj_nil (v w : V) : pairProj v w [] = [] := by
  classical simp [pairProj_def]

/-- `SimpleGraph.RightAngledArtinGroup.pairProj` retains a leading syllable whose vertex is `v`
or `w`. -/
@[simp, grind =] theorem pairProj_cons_of_mem (v w : V) {s : Syllable V} (hs : s.1 = v ∨ s.1 = w)
    (W : List (Syllable V)) : pairProj v w (s :: W) = s :: pairProj v w W := by
  classical simp [pairProj_def, hs]

/-- `SimpleGraph.RightAngledArtinGroup.pairProj` drops a leading syllable whose vertex is neither
`v` nor `w`. -/
@[simp, grind =] theorem pairProj_cons_of_not_mem (v w : V) {s : Syllable V}
    (hs : ¬ (s.1 = v ∨ s.1 = w)) (W : List (Syllable V)) :
    pairProj v w (s :: W) = pairProj v w W := by classical simp [pairProj_def, hs]

/-- `SimpleGraph.RightAngledArtinGroup.pairProj` distributes over list concatenation. -/
@[simp, grind =] theorem pairProj_append (v w : V) (W₁ W₂ : List (Syllable V)) :
    pairProj v w (W₁ ++ W₂) = pairProj v w W₁ ++ pairProj v w W₂ := by classical simp [pairProj_def]

/-- **Shuffle Invariance**: if `¬ Γ.Adj v w`, shuffle-equivalent words have equal `pairProj v w`. -/
theorem SyllableShuffleEquiv.pairProj_eq {Γ : SimpleGraph V} {v w : V} (hnadj : ¬ Γ.Adj v w)
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    pairProj v w W₁ = pairProj v w W₂ := by
  rw [syllableShuffleEquiv_def] at h
  refine h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦ ?_) (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm)
    fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
  classical
  by_cases hs_mem : s.1 = v ∨ s.1 = w <;> by_cases ht_mem : t.1 = v ∨ t.1 = w
  · rcases hs_mem with rfl | rfl <;> rcases ht_mem with htv | htw
    · exact (hadj.ne htv.symm).elim
    · exact (hnadj (htw ▸ hadj)).elim
    · exact (hnadj (htv ▸ hadj.symm)).elim
    · exact (hadj.ne htw.symm).elim
  all_goals simp [hs_mem, ht_mem]
section Servatius
variable {Γ : SimpleGraph V}
private lemma raag_induction_on {H : Subgroup Γ.RightAngledArtinGroup}
    (hgen : ∀ v : V, Γ.raagGen v ∈ H) (x : Γ.RightAngledArtinGroup) : x ∈ H := by
  obtain ⟨W, -, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq x
  induction W with
  | nil => exact H.one_mem
  | cons s _ ih => exact H.mul_mem (H.zpow_mem (hgen s.1) s.2.val) ih

private lemma isReducedSyllableWord_of_map_fst_eq {W₁ W₂ : List (Syllable V)}
    (hfst : W₁.map Prod.fst = W₂.map Prod.fst) (hW₁ : IsReducedSyllableWord Γ W₁) :
    IsReducedSyllableWord Γ W₂ := by
  rw [isReducedSyllableWord_iff] at hW₁ ⊢
  have hlen : W₁.length = W₂.length := by simpa using congrArg List.length hfst
  have hget (idx : ℕ) (hidx : idx < W₂.length) :
      (W₁[idx]'(hlen.symm ▸ hidx)).1 = (W₂[idx]'hidx).1 := by
    have h := congrArg (fun L : List V ↦ L[idx]?) hfst
    simpa [List.getElem?_eq_getElem (hlen.symm ▸ hidx), List.getElem?_eq_getElem hidx] using h
  intro i j hij hv
  obtain ⟨k₁, hik₁, hkj₁, hnotadj⟩ :=
      hW₁ ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩ hij
    ((hget i.val i.isLt).trans (hv.trans (hget j.val j.isLt).symm))
  refine ⟨⟨k₁.val, hlen ▸ k₁.isLt⟩, hik₁, hkj₁, ?_⟩
  change ¬ Γ.Adj (W₂[i.val]'i.isLt).1 (W₂[k₁.val]'(hlen ▸ k₁.isLt)).1
  rwa [← hget i.val i.isLt, ← hget k₁.val (hlen ▸ k₁.isLt)]

private def maxAbsExp : List (Syllable V) → ℕ
  | [] => 0 | s :: W => max s.2.val.natAbs (maxAbsExp W)

private lemma natAbs_le_maxAbsExp {s : Syllable V} {W : List (Syllable V)} (hs : s ∈ W) :
    s.2.val.natAbs ≤ maxAbsExp W := by
  induction W with | nil => cases hs | cons _ _ ih =>
    exact (List.mem_cons.mp hs).elim (fun h ↦ h ▸ Nat.le_max_left _ _)
      fun h ↦ (ih h).trans (Nat.le_max_right _ _)

private def countBefore (v : V) : List (Syllable V) → ℕ
  | [] => 0 | s :: L => by classical exact if s.1 = v then 0 else 1 + countBefore v L

private lemma countBefore_append_of_mem {v : V} {L₁ : List (Syllable V)}
    (hmem : ∃ s ∈ L₁, s.1 = v) (L₂ : List (Syllable V)) :
    countBefore v (L₁ ++ L₂) = countBefore v L₁ := by
  classical induction L₁ with
  | nil => rcases hmem with ⟨_, h, _⟩; cases h
  | cons s L₁ ih =>
    rcases hmem with ⟨t, ht, htv⟩
    if hsv : s.1 = v then simp [countBefore, hsv]
    else simp [countBefore, hsv, ih ⟨t, (List.mem_cons.mp ht).resolve_left (hsv <| · ▸ htv), htv⟩]

private lemma pairProj_reverse_map_invSyllable (v w : V) (W : List (Syllable V)) :
    pairProj v w (W.reverse.map invSyllable) = (pairProj v w W).reverse.map invSyllable := by
  classical induction W with
  | nil => simp
  | cons s W ih =>
    rw [List.reverse_cons, List.map_append, pairProj_append, ih, List.map_singleton]
    if hs : s.1 = v ∨ s.1 = w then
      rw [pairProj_cons_of_mem v w hs, List.reverse_cons, List.map_append, List.map_singleton,
        pairProj_cons_of_mem v w (s := invSyllable s) hs, pairProj_nil]
    else
      rw [pairProj_cons_of_not_mem v w hs, pairProj_cons_of_not_mem v w (s := invSyllable s) hs,
        pairProj_nil, List.append_nil]

private lemma exists_left_reduced_mul (w v : V) {M : ℤ} (hM_ne : M ≠ 0)
    {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ W)
    (hM_gt : ∀ s ∈ W, s.2.val.natAbs < M.natAbs) (hnadj : ¬ Γ.Adj w v) :
    ∃ W_left : List (Syllable V), IsReducedSyllableWord Γ W_left ∧
      evalSyllableWord Γ W_left = Γ.raagGen w ^ M * evalSyllableWord Γ W ∧
      ((pairProj v w W_left = (w, ⟨M, hM_ne⟩) :: pairProj v w W) ∨
        (∃ (a : ℤ) (tailProj : List (Syllable V)) (ha : a ≠ 0) (hMa : M + a ≠ 0),
          pairProj v w W = (w, ⟨a, ha⟩) :: tailProj ∧
          pairProj v w W_left = (w, ⟨M + a, hMa⟩) :: tailProj)) := by
  classical
  if hex : ∃ i : Fin W.length, (W[i]).1 = w ∧ ∀ t : Fin W.length, t < i → Γ.Adj w (W[t]).1 then
    obtain ⟨i, hiw, hi_adj⟩ := hex
    have hsplit : W = W.take i.val ++ W[i.val] :: W.drop (i.val + 1) := by
        simp [List.take_append_drop]
    let W' := W.take i.val ++ W.drop (i.val + 1)
    have hsh : SyllableShuffleEquiv Γ W (W[i.val] :: W') := by
      have h0 : SyllableShuffleEquiv Γ (W.take i.val ++ W[i.val] :: W.drop (i.val + 1))
          (W[i.val] :: W') := by
        rw [← shuffleEquiv_toGraphWord_iff]
        simpa only [W', toGraphWord, List.map_append, List.map_cons] using
          (GraphProduct.shuffleEquiv_cons_append_of_adj (Γ := Γ)
          (toGraphSyllable W[i.val]) (pre := toGraphWord (W.take i.val))
          (suf := toGraphWord (W.drop (i.val + 1))) fun a ha ↦ by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
            obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hb
            have hti : t < i.val := by simpa [List.length_take, Nat.min_eq_left i.isLt.le] using ht
            rw [List.getElem_take]; change Γ.Adj (W[i]).1 (W[t]).1; rw [hiw]
            exact hi_adj ⟨t, hti.trans i.isLt⟩ hti).symm
      rwa [← hsplit] at h0
    have hred_cons := hsh.isReducedSyllableWord_iff.mp hW
    rcases hWi : W[i.val] with ⟨wi, a, ha⟩; have hwi : wi = w := by simpa [hWi] using hiw
    subst wi; have ha_lt : a.natAbs < M.natAbs := hM_gt _ (hWi ▸ List.getElem_mem i.isLt)
    have hMa : M + a ≠ 0 := fun h0 ↦ (ne_of_lt ha_lt) (by omega)
    let W_left : List (Syllable V) := (w, ⟨M + a, hMa⟩) :: W'
    refine ⟨W_left,
      isReducedSyllableWord_of_map_fst_eq (W₁ := W[i.val] :: W') (by simp [W_left, hWi]) hred_cons,
      by rw [hsh.evalSyllableWord_eq, hWi]; simp [W_left, zpow_add, mul_assoc],
      Or.inr ⟨a, pairProj v w W', ha, hMa, ?_, by simp [W_left]⟩⟩
    simpa [hWi] using hsh.pairProj_eq fun hadj_vw ↦ hnadj hadj_vw.symm
  else
    push Not at hex; let W_left : List (Syllable V) := (w, ⟨M, hM_ne⟩) :: W
    have hred_left : IsReducedSyllableWord Γ W_left := by
      rw [isReducedSyllableWord_iff]; intro i j hij hv_eq
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (Nat.lt_irrefl 0 hij).elim
        | succ j' =>
          obtain ⟨t, htj, hnotadj⟩ := hex j' (by simpa [W_left] using hv_eq.symm)
          exact ⟨t.succ, Nat.succ_pos _, Fin.succ_lt_succ_iff.mpr htj,
            by simpa [W_left] using hnotadj⟩
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ j' =>
          obtain ⟨k', hik', hkj', hnotadj⟩ :=
            hW i' j' (Fin.succ_lt_succ_iff.mp hij) (by simpa [W_left] using hv_eq)
          exact ⟨k'.succ, Fin.succ_lt_succ_iff.mpr hik', Fin.succ_lt_succ_iff.mpr hkj',
            by simpa [W_left] using hnotadj⟩
    exact ⟨W_left, hred_left, by simp [W_left], Or.inl (by simp [W_left])⟩

/-- **Servatius Generator-Power Centralizer Theorem**: for every vertex `w : V`, nonzero exponent
`k ≠ 0`, and `g : Γ.RightAngledArtinGroup`, `g` commutes with `Γ.raagGen w ^ k` if and only if
`support g` is contained in the closed star `insert w (Γ.neighborSet w)`. -/
theorem commute_raagGen_zpow_iff {w : V} {k : ℤ} (hk : k ≠ 0) {g : Γ.RightAngledArtinGroup} :
    Commute g (Γ.raagGen w ^ k) ↔ (support g : Set V) ⊆ insert w (Γ.neighborSet w) := by
  refine ⟨fun hcomm ↦ ?_, fun hsub ↦ ?_⟩
  · classical by_contra hnot
    obtain ⟨v, hv_supp, hv_not_star⟩ := Set.not_subset.mp hnot
    have hv_ne : v ≠ w := fun hvw ↦ hv_not_star (Set.mem_insert_iff.mpr (.inl hvw))
    have hnadj : ¬ Γ.Adj w v := fun hadj ↦ hv_not_star (Set.mem_insert_of_mem w hadj)
    obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
    have hv_proj : ∃ s ∈ pairProj v w W, s.1 = v := by
      obtain ⟨s, hs, hsv⟩ :=
        (mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mp (Finset.mem_coe.mp hv_supp)
      refine ⟨s, ?_, hsv⟩
      rw [pairProj_def]; simp [hs, hsv]
    let m : ℕ := 1 + maxAbsExp W; let M : ℤ := k * (m : ℤ)
    have hM_ne : M ≠ 0 := mul_ne_zero hk (by positivity)
    have hM_gt : ∀ s ∈ W, s.2.val.natAbs < M.natAbs := fun s hs ↦ by
      have hlt_m : s.2.val.natAbs < m := Nat.lt_of_le_of_lt (natAbs_le_maxAbsExp hs) (by omega)
      refine lt_of_lt_of_le hlt_m ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left m (Int.natAbs_pos.mpr hk)
    have hgt_rev : ∀ s ∈ W.reverse.map invSyllable, s.2.val.natAbs < (-M).natAbs := fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      simpa [invSyllable] using hM_gt t (List.mem_reverse.mp ht)
    obtain ⟨W_left, hred_left, heval_left, hleft_case⟩ :=
      exists_left_reduced_mul w v hM_ne hW hM_gt hnadj
    obtain ⟨L, hred_L, heval_L, hproj_L_rev⟩ := exists_left_reduced_mul w v (neg_ne_zero.mpr hM_ne)
      (isReducedSyllableWord_reverse_map_invSyllable hW) hgt_rev hnadj
    let W_right := L.reverse.map invSyllable
    have heq_eval : evalSyllableWord Γ W_left = evalSyllableWord Γ W_right := by
      have hcomm_M : Commute (evalSyllableWord Γ W) (Γ.raagGen w ^ M) := by
        simpa [M, zpow_mul, zpow_natCast] using hcomm.pow_right m
      rw [heval_left, evalSyllableWord_reverse_map_invSyllable, heval_L, mul_inv_rev,
        evalSyllableWord_reverse_map_invSyllable, inv_inv, ← zpow_neg, neg_neg, hcomm_M.symm.eq]
    have hproj_lr : pairProj v w W_left = pairProj v w W_right :=
      ((evalSyllableWord_eq_evalSyllableWord_iff hred_left
        (isReducedSyllableWord_reverse_map_invSyllable hred_L)).mp heq_eval).pairProj_eq
          fun hadj_vw ↦ hnadj hadj_vw.symm
    have hrev_inv (P : List (Syllable V)) :
        ((P.reverse.map invSyllable).reverse.map invSyllable) = P := by
      rw [← List.map_reverse, List.reverse_reverse, List.map_map]
      exact List.map_id'' (fun ⟨_, _, _⟩ ↦ by ext <;> simp [invSyllable]) P
    have hright_props : countBefore v (pairProj v w W_right) = countBefore v (pairProj v w W) ∧
        ∀ (a : ℤ) (tailProj : List (Syllable V)) (ha : a ≠ 0),
          pairProj v w W = (w, ⟨a, ha⟩) :: tailProj →
          ∃ tailRight, pairProj v w W_right = (w, ⟨a, ha⟩) :: tailRight := by
      rcases hproj_L_rev with hL1 | ⟨c, tailRev, hc, hMc, hWrev_proj, hL_proj⟩
      · have hproj_R : pairProj v w W_right = pairProj v w W ++ [(w, ⟨M, hM_ne⟩)] := by
          rw [pairProj_reverse_map_invSyllable, hL1, List.reverse_cons, List.map_append,
            pairProj_reverse_map_invSyllable, hrev_inv]; simp [invSyllable]
        exact ⟨by rw [hproj_R, countBefore_append_of_mem hv_proj], fun a tailProj ha hhead ↦
          ⟨tailProj ++ [(w, ⟨M, hM_ne⟩)], by rw [hproj_R, hhead, List.cons_append]⟩⟩
      · let tailOrig := tailRev.reverse.map invSyllable
        have hproj_W : pairProj v w W = tailOrig ++ [(w, ⟨-c, neg_ne_zero.mpr hc⟩)] := by
          have h1 := congrArg (fun X ↦ X.reverse.map invSyllable) hWrev_proj
          rw [pairProj_reverse_map_invSyllable, hrev_inv] at h1
          simpa [tailOrig, invSyllable] using h1
        have hproj_R : pairProj v w W_right =
            tailOrig ++ [(w, ⟨-(-M + c), neg_ne_zero.mpr hMc⟩)] := by
          rw [pairProj_reverse_map_invSyllable, hL_proj]; simp [tailOrig, invSyllable]
        have hv_tail : ∃ s ∈ tailOrig, s.1 = v := by
          rcases hv_proj with ⟨s, hs, hsv⟩; rw [hproj_W, List.mem_append] at hs
          exact ⟨s, hs.resolve_right fun hsing ↦
            hv_ne (hsv.symm.trans (congrArg Prod.fst (List.mem_singleton.mp hsing))), hsv⟩
        refine ⟨by rw [hproj_W, hproj_R, countBefore_append_of_mem hv_tail,
            countBefore_append_of_mem hv_tail], fun a tailProj ha hhead ↦ ?_⟩
        rcases hto : tailOrig with _ | ⟨x, xs⟩
        · rcases hv_tail with ⟨_, hs, _⟩; rw [hto] at hs; cases hs
        · rw [hto, List.cons_append] at hproj_W hproj_R
          obtain ⟨rfl, _⟩ := List.cons.inj (hproj_W.symm.trans hhead)
          exact ⟨xs ++ [(w, ⟨-(-M + c), neg_ne_zero.mpr hMc⟩)], hproj_R⟩
    rcases hleft_case with hproj_L | ⟨a, tailProj, ha, hMa, hproj_W, hproj_L⟩
    · have hcb_eq := congrArg (countBefore v) hproj_lr
      rw [hproj_L, show countBefore v ((w, ⟨M, hM_ne⟩) :: pairProj v w W) =
        1 + countBefore v (pairProj v w W) by simp [countBefore, hv_ne.symm], hright_props.1]
        at hcb_eq
      omega
    · obtain ⟨tailRight, hproj_R⟩ := hright_props.2 a tailProj ha hproj_W
      rw [hproj_L, hproj_R] at hproj_lr
      have hexp_eq : M + a = a := congrArg (fun s : Syllable V ↦ s.2.val) (List.cons.inj hproj_lr).1
      exact hM_ne (by omega)
  · obtain ⟨x, rfl⟩ := mem_parabolicSubgroup_iff_support_subset.mpr hsub
    let Ck := Subgroup.centralizer ({Γ.raagGen w ^ k} : Set Γ.RightAngledArtinGroup)
    suffices hx : x ∈ Ck.comap (induceHom Γ (insert w (Γ.neighborSet w))) by
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff] at hx; rwa [commute_iff_eq]
    refine raag_induction_on (fun ⟨u, hu⟩ ↦ ?_) x
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, induceHom_raagGen]; dsimp only
    rcases Set.mem_insert_iff.mp hu with rfl | hadj
    · exact ((Commute.refl (Γ.raagGen u)).zpow_right k).eq
    · exact ((Γ.commute_raagGen_of_adj hadj).symm.zpow_right k).eq

/-- An element `g` commutes with `Γ.raagGen w` iff `support g ⊆ insert w (Γ.neighborSet w)`. -/
@[grind =] theorem commute_raagGen_right_iff {w : V} {g : Γ.RightAngledArtinGroup} :
    Commute g (Γ.raagGen w) ↔ (support g : Set V) ⊆ insert w (Γ.neighborSet w) := by
  simpa using commute_raagGen_zpow_iff (Γ := Γ) (w := w) Int.one_ne_zero (g := g)

/-- For `k ≠ 0`, `Subgroup.centralizer {Γ.raagGen w ^ k}` is the closed-star parabolic subgroup. -/
theorem centralizer_raagGen_zpow {w : V} {k : ℤ} (hk : k ≠ 0) :
    Subgroup.centralizer ({Γ.raagGen w ^ k} : Set Γ.RightAngledArtinGroup) =
      parabolicSubgroup Γ (insert w (Γ.neighborSet w)) := by
  ext g; rw [Subgroup.mem_centralizer_singleton_iff,
    commute_raagGen_zpow_iff hk, mem_parabolicSubgroup_iff_support_subset]

/-- The centralizer of `Γ.raagGen w` equals `parabolicSubgroup Γ (insert w (Γ.neighborSet w))`. -/
@[simp, grind =] theorem centralizer_raagGen (w : V) :
    Subgroup.centralizer ({Γ.raagGen w} : Set Γ.RightAngledArtinGroup) =
      parabolicSubgroup Γ (insert w (Γ.neighborSet w)) := by
  simpa using centralizer_raagGen_zpow (Γ := Γ) (w := w) Int.one_ne_zero

/-- **Centralizer Product Isomorphism**: for `k ≠ 0`, `Subgroup.centralizer {Γ.raagGen w ^ k} ≃*
Multiplicative ℤ × (Γ.induce (Γ.neighborSet w)).RightAngledArtinGroup`. -/
def centralizerRaagGenZpowEquivProd {w : V} {k : ℤ} (hk : k ≠ 0) :
    Subgroup.centralizer ({Γ.raagGen w ^ k} : Set Γ.RightAngledArtinGroup) ≃*
      Multiplicative ℤ × (Γ.induce (Γ.neighborSet w)).RightAngledArtinGroup :=
  (MulEquiv.subgroupCongr ((centralizer_raagGen_zpow (Γ := Γ) (w := w) hk).trans
      (parabolicSubgroup_def Γ (insert w (Γ.neighborSet w))))).trans <|
    (MonoidHom.ofLeftInverse
      (retractHom_induceHom_apply Γ (insert w (Γ.neighborSet w)))).symm.trans
      (closedStarEquivProd Γ w)

/-- Definitional unfolding of
`SimpleGraph.RightAngledArtinGroup.centralizerRaagGenZpowEquivProd`. -/
theorem centralizerRaagGenZpowEquivProd_def {w : V} {k : ℤ} (hk : k ≠ 0) :
    centralizerRaagGenZpowEquivProd (Γ := Γ) hk = (MulEquiv.subgroupCongr
      ((centralizer_raagGen_zpow (Γ := Γ) (w := w) hk).trans (parabolicSubgroup_def Γ _))).trans
        ((MonoidHom.ofLeftInverse (retractHom_induceHom_apply Γ _)).symm.trans
          (closedStarEquivProd Γ w)) := by rfl

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.centralizerRaagGenZpowEquivProd`
coerced into `Γ.RightAngledArtinGroup`. -/
@[simp, grind =] theorem coe_centralizerRaagGenZpowEquivProd_symm_apply {w : V} {k : ℤ}
    (hk : k ≠ 0) (m : Multiplicative ℤ) (c : (Γ.induce (Γ.neighborSet w)).RightAngledArtinGroup) :
    (((centralizerRaagGenZpowEquivProd (Γ := Γ) hk).symm (m, c)) : Γ.RightAngledArtinGroup) =
      Γ.raagGen w ^ m.toAdd * induceHom Γ (Γ.neighborSet w) c := by
  simp [centralizerRaagGenZpowEquivProd_def]

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.centralizerRaagGenZpowEquivProd` on `w`. -/
@[simp, grind =] theorem centralizerRaagGenZpowEquivProd_raagGen_self {w : V} {k : ℤ} (hk : k ≠ 0) :
    centralizerRaagGenZpowEquivProd (Γ := Γ) (w := w) hk ⟨Γ.raagGen w,
      Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl (Γ.raagGen w)).zpow_right k).eq⟩ =
      (.ofAdd 1, 1) :=
  (centralizerRaagGenZpowEquivProd (Γ := Γ) (w := w) hk).symm.injective (Subtype.ext (by simp))

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.centralizerRaagGenZpowEquivProd` on a neighbor
`u` of `w`. -/
@[simp, grind =] theorem centralizerRaagGenZpowEquivProd_raagGen_neighbor {w u : V} {k : ℤ}
    (hk : k ≠ 0) (hu : u ∈ Γ.neighborSet w) : centralizerRaagGenZpowEquivProd (Γ := Γ) (w := w) hk
      ⟨Γ.raagGen u, Subgroup.mem_centralizer_singleton_iff.mpr
        ((Γ.commute_raagGen_of_adj (u := w) (v := u) hu).symm.zpow_right k).eq⟩ =
      (1, (Γ.induce (Γ.neighborSet w)).raagGen ⟨u, hu⟩) :=
  (centralizerRaagGenZpowEquivProd (Γ := Γ) (w := w) hk).symm.injective (Subtype.ext (by simp))

private lemma mem_universalVerts_iff_forall_mem_closedStar {v : V} :
    v ∈ Γ.universalVerts ↔ ∀ w : V, v ∈ insert w (Γ.neighborSet w) :=
  ⟨fun hv w ↦ (eq_or_ne v w).elim (Set.mem_insert_iff.mpr ∘ .inl) fun h ↦
    Set.mem_insert_of_mem w (hv h).symm, fun h w hvw ↦
    ((Set.mem_insert_iff.mp (h w)).resolve_left hvw).symm⟩

/-- An element belongs to `Subgroup.center` iff its vertex support lies in `Γ.universalVerts`. -/
@[simp, grind =] theorem mem_center_iff_support_subset_universalVerts
    {g : Γ.RightAngledArtinGroup} :
    g ∈ Subgroup.center Γ.RightAngledArtinGroup ↔ (support g : Set V) ⊆ Γ.universalVerts := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hg v hv ↦ mem_universalVerts_iff_forall_mem_closedStar.mpr fun w ↦
    commute_raagGen_right_iff.mp (hg (Γ.raagGen w)).symm hv, fun hsub x ↦ ?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mp <| raag_induction_on (fun w ↦
    Subgroup.mem_centralizer_singleton_iff.mpr (commute_raagGen_right_iff.mpr fun v hv ↦
      mem_universalVerts_iff_forall_mem_closedStar.mp (hsub hv) w).symm.eq) x

/-- **Center of a RAAG**: `Subgroup.center Γ.RightAngledArtinGroup` is `A_Γ(Γ.universalVerts)`. -/
theorem center_eq_parabolicSubgroup_universalVerts :
    Subgroup.center Γ.RightAngledArtinGroup = parabolicSubgroup Γ Γ.universalVerts := by
  ext g; rw [mem_center_iff_support_subset_universalVerts, mem_parabolicSubgroup_iff_support_subset]

private lemma commute_top_raagGen_of_induce_adj {u v : Γ.universalVerts}
    (hadj : (Γ.induce Γ.universalVerts).Adj u v) :
    Commute ((⊤ : SimpleGraph _).raagGen u) ((⊤ : SimpleGraph _).raagGen v) :=
  (⊤ : SimpleGraph Γ.universalVerts).commute_raagGen_of_adj hadj.ne

private def induceUniversalVertsEquivTop : (Γ.induce Γ.universalVerts).RightAngledArtinGroup ≃*
    (⊤ : SimpleGraph Γ.universalVerts).RightAngledArtinGroup :=
  have htop : Γ.induce Γ.universalVerts = ⊤ := induce_eq_top.mpr Γ.isClique_universalVerts
  MonoidHom.toMulEquiv ((Γ.induce _).raagLift (⊤ : SimpleGraph _).raagGen
      commute_top_raagGen_of_induce_adj)
    ((⊤ : SimpleGraph _).raagLift (Γ.induce _).raagGen
      fun hne ↦ (Γ.induce _).commute_raagGen_of_adj (htop ▸ hne))
    ((Γ.induce _).raag_hom_ext fun _ ↦ by simp) ((⊤ : SimpleGraph _).raag_hom_ext fun _ ↦ by simp)

@[simp] private lemma induceUniversalVertsEquivTop_raagGen (u : Γ.universalVerts) :
    induceUniversalVertsEquivTop (Γ := Γ) ((Γ.induce Γ.universalVerts).raagGen u) =
      (⊤ : SimpleGraph Γ.universalVerts).raagGen u :=
  (Γ.induce Γ.universalVerts).raagLift_raagGen _ commute_top_raagGen_of_induce_adj u

/-- Canonical group isomorphism `Z(A(Γ)) ≃* Multiplicative (Γ.universalVerts →₀ ℤ)`. -/
def centerEquivFinsupp :
    Subgroup.center Γ.RightAngledArtinGroup ≃* Multiplicative (Γ.universalVerts →₀ ℤ) :=
  (MulEquiv.subgroupCongr ((center_eq_parabolicSubgroup_universalVerts (Γ := Γ)).trans
      (parabolicSubgroup_def Γ Γ.universalVerts))).trans <|
    (MonoidHom.ofLeftInverse (retractHom_induceHom_apply Γ Γ.universalVerts)).symm.trans <|
      (induceUniversalVertsEquivTop (Γ := Γ)).trans completeRightAngledArtinEquiv

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.centerEquivFinsupp` on a universal vertex
generator. -/
@[simp, grind =] theorem centerEquivFinsupp_raagGen {v : V} (hv : v ∈ Γ.universalVerts) :
    centerEquivFinsupp (Γ := Γ) ⟨Γ.raagGen v, mem_center_iff_support_subset_universalVerts.mpr
      (by rw [support_raagGen]; simpa using hv)⟩ =
      Multiplicative.ofAdd (Finsupp.single ⟨v, hv⟩ (1 : ℤ)) := by simp [centerEquivFinsupp, hv]

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.centerEquivFinsupp` on a single
basis element, coerced into `Γ.RightAngledArtinGroup`. -/
@[simp, grind =] theorem coe_centerEquivFinsupp_symm_single (u : Γ.universalVerts) (n : ℤ) :
    (((centerEquivFinsupp (Γ := Γ)).symm (.ofAdd (Finsupp.single u n))) : Γ.RightAngledArtinGroup) =
      Γ.raagGen u.val ^ n := by
  let g : Subgroup.center Γ.RightAngledArtinGroup := ⟨Γ.raagGen u.val,
    mem_center_iff_support_subset_universalVerts.mpr (by rw [support_raagGen]; simp [u.property])⟩
  have hs : Multiplicative.ofAdd (Finsupp.single u n) = centerEquivFinsupp (Γ := Γ) (g ^ n) := by
    rw [map_zpow, centerEquivFinsupp_raagGen u.property]; exact Multiplicative.toAdd.injective
        (by simp)
  rw [hs, MulEquiv.symm_apply_apply]; rfl

/-- The center of `Γ.RightAngledArtinGroup` is trivial iff `Γ` has no universal vertices. -/
@[simp] theorem center_eq_bot_iff :
    Subgroup.center Γ.RightAngledArtinGroup = ⊥ ↔ Γ.universalVerts = ∅ := by
  rw [center_eq_parabolicSubgroup_universalVerts, ← parabolicSubgroup_empty (Γ := Γ),
    parabolicSubgroup_eq_iff]
end Servatius
end CentralizerAndCenter
section Witnesses
/-- On `SimpleGraph.starGraph (1 : Fin 3)`, vertex `1` is the unique universal vertex. -/
theorem universalVerts_starGraph_fin3 :
    (SimpleGraph.starGraph (1 : Fin 3)).universalVerts = {1} := by
  ext v; simp only [universalVerts, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ isUniversal_starGraph_self⟩; fin_cases v
  · exact absurd (hv (by decide : (0 : Fin 3) ≠ 2)) (by decide)
  · rfl
  · exact absurd (hv (by decide : (2 : Fin 3) ≠ 0)) (by decide)

/-- The center of `A(starGraph (1 : Fin 3))` is `Subgroup.zpowers (raagGen 1)`. -/
theorem center_starGraph_fin3 :
    Subgroup.center (SimpleGraph.starGraph (1 : Fin 3)).RightAngledArtinGroup =
      Subgroup.zpowers ((SimpleGraph.starGraph (1 : Fin 3)).raagGen 1) := by
  let Γ₃ := SimpleGraph.starGraph (1 : Fin 3)
  rw [center_eq_parabolicSubgroup_universalVerts, universalVerts_starGraph_fin3]
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ ?_)
    (Subgroup.zpowers_le.mpr (raagGen_mem_parabolicSubgroup_iff.mpr (Set.mem_singleton 1)))
  change x ∈ (Subgroup.zpowers (Γ₃.raagGen 1)).comap (induceHom Γ₃ {1})
  exact raag_induction_on (fun ⟨u, hu⟩ ↦ by
    rcases Set.mem_singleton_iff.mp hu with rfl
    rw [Subgroup.mem_comap, induceHom_raagGen]; exact Subgroup.mem_zpowers _) x

/-- Positive witness: `A(starGraph (1 : Fin 3))` has nontrivial center. -/
theorem nontrivial_center_starGraph_fin3 :
    Nontrivial (Subgroup.center (SimpleGraph.starGraph (1 : Fin 3)).RightAngledArtinGroup) := by
  let Γ₃ := SimpleGraph.starGraph (1 : Fin 3)
  refine ⟨⟨1, ⟨Γ₃.raagGen 1, center_starGraph_fin3 ▸ Subgroup.mem_zpowers _⟩, fun heq ↦ ?_⟩⟩
  have hlen := congrArg
      (fun z : Subgroup.center Γ₃.RightAngledArtinGroup ↦ syllableLength z.val) heq
  simp [Γ₃] at hlen

/-- Non-abelian witness: `A(starGraph (1 : Fin 3))` is not commutative. -/
theorem not_isMulCommutative_starGraph_fin3 :
    ¬ IsMulCommutative (SimpleGraph.starGraph (1 : Fin 3)).RightAngledArtinGroup := fun _ ↦ by
  let Γ₃ := SimpleGraph.starGraph (1 : Fin 3)
  have hc : Commute (Γ₃.raagGen 0) (Γ₃.raagGen 2) := mul_comm' _ _
  rcases Set.mem_insert_iff.mp (commute_raagGen_right_iff.mp hc
    (Finset.mem_coe.mpr (by simp : (0 : Fin 3) ∈ support (Γ₃.raagGen 0)))) with h02 | hadj
  · exact (by decide : (0 : Fin 3) ≠ 2) h02
  · exact (by decide : ¬ (SimpleGraph.starGraph (1 : Fin 3)).Adj 2 0) hadj

/-- Negative witness: `(⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup` has trivial center. -/
theorem center_bot_fin2 : Subgroup.center (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup = ⊥ := by
  rw [center_eq_bot_iff]; ext v
  simp only [universalVerts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hv; fin_cases v <;> [exact hv (by decide : (0 : Fin 2) ≠ 1);
    exact hv (by decide : (1 : Fin 2) ≠ 0)]

private def fin2Syllable (i : Fin 2) : Syllable (Fin 2) := (i, ⟨1, Int.one_ne_zero⟩)

/-- Positive witness for `IsReducedSyllableWord` on `Fin 2` over `(⊥ : SimpleGraph (Fin 2))`. -/
theorem exists_isReducedSyllableWord_bot_fin2 : ∃ W : List (Syllable (Fin 2)), W.length = 3 ∧
    IsReducedSyllableWord (⊥ : SimpleGraph (Fin 2)) W ∧ evalSyllableWord ⊥ W ≠ 1 := by
  let W : List (Syllable (Fin 2)) := [fin2Syllable 0, fin2Syllable 1, fin2Syllable 0]
  have hred : IsReducedSyllableWord (⊥ : SimpleGraph (Fin 2)) W := by
    rw [← isReducedWord_toGraphWord_iff, GraphProduct.isReducedWord_bot_iff]
    exact .cons_cons (by decide) (.cons_cons (by decide) (.singleton _))
  exact ⟨W, rfl, hred, fun h1 ↦ by have := (evalSyllableWord_eq_one_iff hred).mp h1; simp [W] at *⟩

/-- Negative witness for `IsReducedSyllableWord` on `Fin 2` over `(⊤ : SimpleGraph (Fin 2))`. -/
theorem exists_not_isReducedSyllableWord_top_fin2 : ∃ W : List (Syllable (Fin 2)),
    W.IsChain (fun s t ↦ s.1 ≠ t.1) ∧ ¬ IsReducedSyllableWord (⊤ : SimpleGraph (Fin 2)) W := by
  refine ⟨[fin2Syllable 0, fin2Syllable 1, fin2Syllable 0],
    .cons_cons (by decide) (.cons_cons (by decide) (.singleton _)), fun hred ↦ ?_⟩
  obtain ⟨k, hk0, hk2, hna⟩ := hred ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) rfl
  fin_cases k <;>
    [exact absurd hk0 (by decide); exact hna (by decide); exact absurd hk2 (by decide)]
end Witnesses
end RightAngledArtinGroup
end SimpleGraph
end
