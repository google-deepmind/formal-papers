module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

/-!
# Discrete Morse Theory on Abstract Simplicial Complexes

Forman's combinatorial discrete Morse theory on abstract simplicial complexes over arbitrary vertex
types `ι : Type*`:

1. **Discrete Morse functions and critical simplices**:
   bad coface and face sets `cofaceBadSet` and `faceBadSet` via `Set.Subsingleton` (remaining
   faithful on infinite complexes), `IsDiscreteMorse` with `Set.encard` and finite `Set.ncard`
   characterizations, Forman's diamond exclusion `cofaceBadSet_eq_empty_or_faceBadSet_eq_empty`,
   `IsMorseCritical` and `criticalCells`, the canonical dimension Morse function `dimDiscreteMorse`,
   and a non-tautology counterexample on `Fin 3`.
2. **Primitive vector fields and discrete gradient vector fields**:
   codimension-one pairs `PrimitiveVectorField`, matchings `IsMatching`, the Hasse gradient digraph
   `hasseGradientDigraph`, acyclic matchings `DiscreteGradientField` with `PartialOrder`,
   `OrderBot`, `singleton`, `ofSubset`, `erase`, `SDiff`, `IsCriticalFace`, and the
   single-dimension cycle characterization `isAcyclic_hasseGradientDigraph_iff`.
3. **Forman's equivalence**:
   induced gradient pairs `gradientPairs` and `gradientFieldOfMorse`, critical-face agreement
   `isCriticalFace_gradientFieldOfMorse_iff`, triviality of `dimDiscreteMorse`, and Forman's
   realization theorem `exists_isDiscreteMorse_of_discreteGradientField` on finite complexes.

## Main declarations

- `AbstractSimplicialComplex.cofaceBadSet`, `AbstractSimplicialComplex.faceBadSet`,
  `AbstractSimplicialComplex.IsDiscreteMorse`,
  `AbstractSimplicialComplex.isDiscreteMorse_iff_ncard`,
  `AbstractSimplicialComplex.cofaceBadSet_eq_empty_or_faceBadSet_eq_empty`,
  `AbstractSimplicialComplex.IsMorseCritical`, `AbstractSimplicialComplex.criticalCells`,
  `AbstractSimplicialComplex.dimDiscreteMorse`,
  `AbstractSimplicialComplex.not_isDiscreteMorse_const_fin_three`.
- `AbstractSimplicialComplex.PrimitiveVectorField`, `AbstractSimplicialComplex.IsMatching`,
  `AbstractSimplicialComplex.hasseGradientDigraph`,
  `AbstractSimplicialComplex.DiscreteGradientField`,
  `AbstractSimplicialComplex.DiscreteGradientField.singleton`,
  `AbstractSimplicialComplex.DiscreteGradientField.ofSubset`,
  `AbstractSimplicialComplex.DiscreteGradientField.erase`,
  `AbstractSimplicialComplex.IsCriticalFace`,
  `AbstractSimplicialComplex.isAcyclic_hasseGradientDigraph_iff`.
- `AbstractSimplicialComplex.gradientPairs`, `AbstractSimplicialComplex.gradientFieldOfMorse`,
  `AbstractSimplicialComplex.isCriticalFace_gradientFieldOfMorse_iff`,
  `AbstractSimplicialComplex.gradientFieldOfMorse_dimDiscreteMorse`,
  `AbstractSimplicialComplex.exists_isDiscreteMorse_of_discreteGradientField`.

## References

* Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions*,
  arXiv:2508.15736 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Discrete Morse functions and critical simplices -/

section DiscreteMorse

variable {ι : Type*}

/-- The set of codimension-one cofaces `τ` of `σ` satisfying `f τ ≤ f σ`. -/
def cofaceBadSet (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ)
    (σ : TauCeti.SetLike.Face K) : Set (TauCeti.SetLike.Face K) :=
  {τ | σ.val ⊂ τ.val ∧ τ.val.card = σ.val.card + 1 ∧ f τ ≤ f σ}

/-- Definitional unfolding of `AbstractSimplicialComplex.cofaceBadSet`. -/
theorem cofaceBadSet_def (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ)
    (σ : TauCeti.SetLike.Face K) :
    K.cofaceBadSet f σ = {τ | σ.val ⊂ τ.val ∧ τ.val.card = σ.val.card + 1 ∧ f τ ≤ f σ} := by rfl

/-- Membership characterization for `AbstractSimplicialComplex.cofaceBadSet`. -/
@[simp, grind =]
theorem mem_cofaceBadSet_iff {K : AbstractSimplicialComplex ι} {f : TauCeti.SetLike.Face K → ℝ}
    {σ τ : TauCeti.SetLike.Face K} :
    τ ∈ K.cofaceBadSet f σ ↔ σ.val ⊂ τ.val ∧ τ.val.card = σ.val.card + 1 ∧ f τ ≤ f σ := Iff.rfl

/-- The set of codimension-one faces `ν` of `σ` satisfying `f σ ≤ f ν`. -/
def faceBadSet (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ)
    (σ : TauCeti.SetLike.Face K) : Set (TauCeti.SetLike.Face K) :=
  {ν | ν.val ⊂ σ.val ∧ σ.val.card = ν.val.card + 1 ∧ f σ ≤ f ν}

/-- Definitional unfolding of `AbstractSimplicialComplex.faceBadSet`. -/
theorem faceBadSet_def (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ)
    (σ : TauCeti.SetLike.Face K) :
    K.faceBadSet f σ = {ν | ν.val ⊂ σ.val ∧ σ.val.card = ν.val.card + 1 ∧ f σ ≤ f ν} := by rfl

/-- Membership characterization for `AbstractSimplicialComplex.faceBadSet`. -/
@[simp, grind =]
theorem mem_faceBadSet_iff {K : AbstractSimplicialComplex ι} {f : TauCeti.SetLike.Face K → ℝ}
    {σ ν : TauCeti.SetLike.Face K} :
    ν ∈ K.faceBadSet f σ ↔ ν.val ⊂ σ.val ∧ σ.val.card = ν.val.card + 1 ∧ f σ ≤ f ν := Iff.rfl

/-- `τ` is a bad coface of `σ` if and only if `σ` is a bad face of `τ`. -/
theorem mem_cofaceBadSet_iff_mem_faceBadSet {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} {σ τ : TauCeti.SetLike.Face K} :
    τ ∈ K.cofaceBadSet f σ ↔ σ ∈ K.faceBadSet f τ := Iff.rfl

/-- A real-valued function `f` on the faces of `K` is a **discrete Morse function** if for every
face `σ`, both `K.cofaceBadSet f σ` and `K.faceBadSet f σ` are subsingletons. -/
def IsDiscreteMorse (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ) : Prop :=
  ∀ σ, (K.cofaceBadSet f σ).Subsingleton ∧ (K.faceBadSet f σ).Subsingleton

/-- Definitional unfolding of `AbstractSimplicialComplex.IsDiscreteMorse`. -/
theorem isDiscreteMorse_def (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ) :
    K.IsDiscreteMorse f =
      ∀ σ, (K.cofaceBadSet f σ).Subsingleton ∧ (K.faceBadSet f σ).Subsingleton := by rfl

/-- Characterization of `AbstractSimplicialComplex.IsDiscreteMorse` via `Set.Subsingleton`. -/
@[simp, grind =]
theorem isDiscreteMorse_iff {K : AbstractSimplicialComplex ι} {f : TauCeti.SetLike.Face K → ℝ} :
    K.IsDiscreteMorse f ↔
      ∀ σ, (K.cofaceBadSet f σ).Subsingleton ∧ (K.faceBadSet f σ).Subsingleton := Iff.rfl

/-- Characterization of `IsDiscreteMorse` via `Set.encard ≤ 1` on arbitrary complexes. -/
theorem isDiscreteMorse_iff_encard {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} :
    K.IsDiscreteMorse f ↔
      ∀ σ, (K.cofaceBadSet f σ).encard ≤ 1 ∧ (K.faceBadSet f σ).encard ≤ 1 := by
  simp only [isDiscreteMorse_iff, Set.encard_le_one_iff_subsingleton]

/-- On a finite simplicial complex, `IsDiscreteMorse` is equivalent to `Set.ncard ≤ 1` for both
bad coface and bad face sets at every simplex. -/
theorem isDiscreteMorse_iff_ncard {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ} :
    K.IsDiscreteMorse f ↔
      ∀ σ, (K.cofaceBadSet f σ).ncard ≤ 1 ∧ (K.faceBadSet f σ).ncard ≤ 1 := by
  simp only [isDiscreteMorse_iff, Set.ncard_le_one_iff_subsingleton]

/-- **Forman's diamond exclusion lemma**: for any discrete Morse function `f`, no face `σ` can
simultaneously possess both a bad codimension-one coface and a bad codimension-one face. -/
theorem cofaceBadSet_eq_empty_or_faceBadSet_eq_empty {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (σ : TauCeti.SetLike.Face K) :
    K.cofaceBadSet f σ = ∅ ∨ K.faceBadSet f σ = ∅ := by
  classical
  by_contra hne
  rw [not_or, ← Ne, ← Ne, Set.ne_empty_iff_nonempty, Set.ne_empty_iff_nonempty] at hne
  obtain ⟨⟨τ, hτ⟩, ⟨ν, hν⟩⟩ := hne
  have hτ' := mem_cofaceBadSet_iff.mp hτ
  have hν' := mem_faceBadSet_iff.mp hν
  obtain ⟨b, hbτ, hbσ⟩ := Finset.exists_of_ssubset hτ'.1
  have hbν : b ∉ ν.val := fun h ↦ hbσ (hν'.1.subset h)
  let σ' : TauCeti.SetLike.Face K := ⟨insert b ν.val, K.isRelLowerSet_faces.mem_of_le τ.property
    (Finset.insert_subset_iff.mpr ⟨hbτ, hν'.1.subset.trans hτ'.1.subset⟩)
    (Finset.insert_nonempty b ν.val)⟩
  have hσ'ne : σ' ≠ σ := fun h ↦ hbσ (by
    have hmem : b ∈ σ'.val := Finset.mem_insert_self b ν.val
    rwa [congrArg Subtype.val h] at hmem)
  have hσ'card : σ'.val.card = ν.val.card + 1 := Finset.card_insert_of_notMem hbν
  have hνσ' : ν.val ⊂ σ'.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_insert b ν.val, fun h ↦ hbν (h ▸ Finset.mem_insert_self b ν.val)⟩
  have hσ'τ : σ'.val ⊂ τ.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.insert_subset_iff.mpr ⟨hbτ, hν'.1.subset.trans hτ'.1.subset⟩, fun h ↦ by
      have hcard := congrArg Finset.card h; omega⟩
  have hlt1 : f ν < f σ' := by
    by_contra hle
    exact hσ'ne ((hf ν).1 ⟨hνσ', hσ'card, not_lt.mp hle⟩
      (mem_cofaceBadSet_iff_mem_faceBadSet.mpr hν))
  have hlt2 : f σ' < f τ := by
    by_contra hle
    exact hσ'ne ((hf τ).2 ⟨hσ'τ, by omega, not_lt.mp hle⟩
      (mem_cofaceBadSet_iff_mem_faceBadSet.mp hτ))
  exact lt_irrefl (f τ) (lt_of_le_of_lt (hτ'.2.2.trans hν'.2.2) (hlt1.trans hlt2))

/-- A face `σ` is **critical** for `f` if both `K.cofaceBadSet f σ` and `K.faceBadSet f σ`
are empty. -/
def IsMorseCritical (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ)
    (σ : TauCeti.SetLike.Face K) : Prop :=
  K.cofaceBadSet f σ = ∅ ∧ K.faceBadSet f σ = ∅

/-- Definitional unfolding of `AbstractSimplicialComplex.IsMorseCritical`. -/
theorem isMorseCritical_def (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ)
    (σ : TauCeti.SetLike.Face K) :
    K.IsMorseCritical f σ = (K.cofaceBadSet f σ = ∅ ∧ K.faceBadSet f σ = ∅) := by rfl

/-- Characterization of `AbstractSimplicialComplex.IsMorseCritical`. -/
@[simp, grind =]
theorem isMorseCritical_iff {K : AbstractSimplicialComplex ι} {f : TauCeti.SetLike.Face K → ℝ}
    {σ : TauCeti.SetLike.Face K} :
    K.IsMorseCritical f σ ↔ K.cofaceBadSet f σ = ∅ ∧ K.faceBadSet f σ = ∅ := Iff.rfl

/-- Universal strict-monotonicity characterization of critical faces. -/
theorem isMorseCritical_iff_forall {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} {σ : TauCeti.SetLike.Face K} :
    K.IsMorseCritical f σ ↔
      (∀ τ, σ.val ⊂ τ.val → τ.val.card = σ.val.card + 1 → f σ < f τ) ∧
      (∀ ν, ν.val ⊂ σ.val → σ.val.card = ν.val.card + 1 → f ν < f σ) := by
  rw [isMorseCritical_iff, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  simp only [mem_cofaceBadSet_iff, mem_faceBadSet_iff, not_and, not_le]

/-- The `q`-dimensional critical cells of `K` with respect to `f`. -/
abbrev criticalCells (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ)
    (q : ℕ) :=
  {c : K.RealizationCell q // K.IsMorseCritical f c.val}

/-- The canonical dimension discrete Morse function `σ ↦ |σ| - 1` on `K`. -/
def dimDiscreteMorse (K : AbstractSimplicialComplex ι) : TauCeti.SetLike.Face K → ℝ :=
  fun σ ↦ (σ.val.card : ℝ) - 1

/-- Definitional unfolding of `AbstractSimplicialComplex.dimDiscreteMorse`. -/
theorem dimDiscreteMorse_def (K : AbstractSimplicialComplex ι) :
    K.dimDiscreteMorse = fun σ ↦ (σ.val.card : ℝ) - 1 := by rfl

/-- Evaluation of `AbstractSimplicialComplex.dimDiscreteMorse` on a face `σ`. -/
@[simp, grind =]
theorem dimDiscreteMorse_apply (K : AbstractSimplicialComplex ι) (σ : TauCeti.SetLike.Face K) :
    K.dimDiscreteMorse σ = (σ.val.card : ℝ) - 1 := by rfl

/-- Every face has empty bad coface set for `K.dimDiscreteMorse`. -/
theorem cofaceBadSet_dimDiscreteMorse (K : AbstractSimplicialComplex ι)
    (σ : TauCeti.SetLike.Face K) :
    K.cofaceBadSet K.dimDiscreteMorse σ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro τ hτ
  obtain ⟨-, hcard, hle⟩ := mem_cofaceBadSet_iff.mp hτ
  rw [dimDiscreteMorse_apply, dimDiscreteMorse_apply, sub_le_sub_iff_right] at hle
  have hnat : τ.val.card ≤ σ.val.card := Nat.cast_le.mp hle
  omega

/-- Every face has empty bad face set for `K.dimDiscreteMorse`. -/
theorem faceBadSet_dimDiscreteMorse (K : AbstractSimplicialComplex ι)
    (σ : TauCeti.SetLike.Face K) :
    K.faceBadSet K.dimDiscreteMorse σ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro ν hν
  obtain ⟨-, hcard, hle⟩ := mem_faceBadSet_iff.mp hν
  rw [dimDiscreteMorse_apply, dimDiscreteMorse_apply, sub_le_sub_iff_right] at hle
  have hnat : σ.val.card ≤ ν.val.card := Nat.cast_le.mp hle
  omega

/-- Every face of `K` is critical for `K.dimDiscreteMorse`. -/
theorem isMorseCritical_dimDiscreteMorse (K : AbstractSimplicialComplex ι)
    (σ : TauCeti.SetLike.Face K) : K.IsMorseCritical K.dimDiscreteMorse σ :=
  ⟨K.cofaceBadSet_dimDiscreteMorse σ, K.faceBadSet_dimDiscreteMorse σ⟩

/-- The canonical dimension function `K.dimDiscreteMorse` is a discrete Morse function on `K`. -/
theorem isDiscreteMorse_dimDiscreteMorse (K : AbstractSimplicialComplex ι) :
    K.IsDiscreteMorse K.dimDiscreteMorse := fun σ ↦ by
  rw [K.cofaceBadSet_dimDiscreteMorse σ, K.faceBadSet_dimDiscreteMorse σ]
  exact ⟨Set.subsingleton_empty, Set.subsingleton_empty⟩

/-- **Non-tautology witness on `Fin 3`**: no constant function is discrete Morse on the full
`2`-simplex `⊤ : AbstractSimplicialComplex (Fin 3)`. -/
theorem not_isDiscreteMorse_const_fin_three (c : ℝ) :
    ¬ (⊤ : AbstractSimplicialComplex (Fin 3)).IsDiscreteMorse (fun _ ↦ c) := by
  intro hm
  let σ : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 3)) :=
    ⟨{0}, (⊤ : AbstractSimplicialComplex (Fin 3)).singleton_mem 0⟩
  let τ₁ : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 3)) :=
    ⟨{0, 1}, Finset.insert_nonempty _ _⟩
  let τ₂ : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 3)) :=
    ⟨{0, 2}, Finset.insert_nonempty _ _⟩
  have h₁ : τ₁ ∈ (⊤ : AbstractSimplicialComplex (Fin 3)).cofaceBadSet (fun _ ↦ c) σ :=
    ⟨by decide, by decide, le_rfl⟩
  have h₂ : τ₂ ∈ (⊤ : AbstractSimplicialComplex (Fin 3)).cofaceBadSet (fun _ ↦ c) σ :=
    ⟨by decide, by decide, le_rfl⟩
  exact (by decide : τ₁ ≠ τ₂) ((hm σ).1 h₁ h₂)

end DiscreteMorse

/-! ### 2. Primitive vector fields and discrete gradient vector fields -/

section VectorFields

variable {ι : Type*}

/-- A **primitive discrete vector field** (face-coface pair) on `K`, consisting of faces
`lower ⊆ upper` with `|upper| = |lower| + 1`. -/
@[ext]
structure PrimitiveVectorField (K : AbstractSimplicialComplex ι) where
  /-- The lower-dimensional face in the paired codimension-one relation. -/
  lower : TauCeti.SetLike.Face K
  /-- The higher-dimensional face in the paired codimension-one relation. -/
  upper : TauCeti.SetLike.Face K
  /-- Inclusion of the lower face inside the upper face. -/
  subset : lower.val ⊆ upper.val
  /-- Codimension-one cardinality constraint `|upper| = |lower| + 1`. -/
  card_eq : upper.val.card = lower.val.card + 1

/-- The lower face of a primitive vector field is a proper subset of its upper face. -/
theorem PrimitiveVectorField.lower_ssubset_upper {K : AbstractSimplicialComplex ι}
    (p : K.PrimitiveVectorField) : p.lower.val ⊂ p.upper.val :=
  Finset.ssubset_iff_subset_ne.mpr ⟨p.subset, fun h ↦ by
    have hcard := congrArg Finset.card h; have := p.card_eq; omega⟩

/-- The lower and upper faces of a primitive vector field are distinct. -/
theorem PrimitiveVectorField.lower_ne_upper {K : AbstractSimplicialComplex ι}
    (p : K.PrimitiveVectorField) : p.lower ≠ p.upper :=
  fun h ↦ p.lower_ssubset_upper.ne (congrArg Subtype.val h)

/-- The cardinality of `p.lower` is strictly smaller than that of `p.upper`. -/
theorem PrimitiveVectorField.card_lt {K : AbstractSimplicialComplex ι}
    (p : K.PrimitiveVectorField) : p.lower.val.card < p.upper.val.card := by
  have := p.card_eq; omega

/-- A set `V` of primitive vector fields on `K` is a **matching** if distinct pairs in `V` are
pairwise vertex-face disjoint. -/
def IsMatching (K : AbstractSimplicialComplex ι) (V : Set K.PrimitiveVectorField) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
    p.lower ≠ q.lower ∧ p.lower ≠ q.upper ∧ p.upper ≠ q.lower ∧ p.upper ≠ q.upper

/-- Definitional unfolding of `AbstractSimplicialComplex.IsMatching`. -/
theorem isMatching_def (K : AbstractSimplicialComplex ι) (V : Set K.PrimitiveVectorField) :
    K.IsMatching V =
      ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
        p.lower ≠ q.lower ∧ p.lower ≠ q.upper ∧ p.upper ≠ q.lower ∧ p.upper ≠ q.upper := by rfl

/-- Characterization of `AbstractSimplicialComplex.IsMatching`. -/
@[simp, grind =]
theorem isMatching_iff {K : AbstractSimplicialComplex ι} {V : Set K.PrimitiveVectorField} :
    K.IsMatching V ↔
      ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
        p.lower ≠ q.lower ∧ p.lower ≠ q.upper ∧ p.upper ≠ q.lower ∧ p.upper ≠ q.upper := Iff.rfl

/-- Equivalence between `IsMatching` and pairwise disjointness of `{p.lower, p.upper}` pairs. -/
theorem isMatching_iff_disjoint {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} :
    K.IsMatching V ↔
      ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
        Disjoint ({p.lower, p.upper} : Set (TauCeti.SetLike.Face K)) {q.lower, q.upper} := by
  refine ⟨fun h p hp q hq hpq ↦ ?_, fun h p hp q hq hpq ↦ ?_⟩
  · obtain ⟨_, _, _, _⟩ := h p hp q hq hpq
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) (hx | hx) <;> contradiction
  · have hd := (Set.disjoint_left).mp (h p hp q hq hpq)
    have hp1 : p.lower ∈ ({p.lower, p.upper} : Set _) := Set.mem_insert _ _
    have hp2 : p.upper ∈ ({p.lower, p.upper} : Set _) := Set.mem_insert_of_mem _ rfl
    exact ⟨fun h1 ↦ hd hp1 (h1 ▸ Set.mem_insert _ _),
      fun h2 ↦ hd hp1 (h2 ▸ Set.mem_insert_of_mem _ rfl),
      fun h3 ↦ hd hp2 (h3 ▸ Set.mem_insert _ _),
      fun h4 ↦ hd hp2 (h4 ▸ Set.mem_insert_of_mem _ rfl)⟩

/-- Downward closure of `IsMatching` under subset inclusion. -/
theorem IsMatching.anti {K : AbstractSimplicialComplex ι} {V₁ V₂ : Set K.PrimitiveVectorField}
    (hsub : V₁ ⊆ V₂) (hV₂ : K.IsMatching V₂) : K.IsMatching V₁ :=
  fun _ hp _ hq hpq ↦ hV₂ _ (hsub hp) _ (hsub hq) hpq

/-- The empty set of primitive vector fields is a matching. -/
theorem isMatching_empty (K : AbstractSimplicialComplex ι) : K.IsMatching ∅ :=
  fun _ hp ↦ (Set.notMem_empty _ hp).elim

/-- Any singleton set `{p}` of a primitive vector field is a matching. -/
theorem isMatching_singleton (K : AbstractSimplicialComplex ι) (p : K.PrimitiveVectorField) :
    K.IsMatching {p} := by
  rintro a rfl b hb hab
  exact (hab (Set.mem_singleton_iff.mp hb).symm).elim

/-- In a matching `V`, pairs with equal lower faces are identical. -/
theorem IsMatching.eq_of_lower_eq {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} (hV : K.IsMatching V) {p q : K.PrimitiveVectorField}
    (hp : p ∈ V) (hq : q ∈ V) (h : p.lower = q.lower) : p = q := by
  by_contra hne; exact (hV p hp q hq hne).1 h

/-- In a matching `V`, pairs with equal upper faces are identical. -/
theorem IsMatching.eq_of_upper_eq {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} (hV : K.IsMatching V) {p q : K.PrimitiveVectorField}
    (hp : p ∈ V) (hq : q ∈ V) (h : p.upper = q.upper) : p = q := by
  by_contra hne; exact (hV p hp q hq hne).2.2.2 h

/-- In a matching `V`, no pair's lower face equals any pair's upper face. -/
theorem IsMatching.lower_ne_upper {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} (hV : K.IsMatching V) {p q : K.PrimitiveVectorField}
    (hp : p ∈ V) (hq : q ∈ V) : p.lower ≠ q.upper := by
  by_cases hpq : p = q
  · subst hpq; exact p.lower_ne_upper
  · exact (hV p hp q hq hpq).2.1

/-- The **Hasse gradient digraph** on faces of `K` induced by `V`: arcs go upward from `p.lower`
to `p.upper` for `p ∈ V`, and downward from `x` to every unpaired codimension-one face `y`. -/
def hasseGradientDigraph (K : AbstractSimplicialComplex ι) (V : Set K.PrimitiveVectorField) :
    Digraph (TauCeti.SetLike.Face K) where
  Adj x y :=
    (∃ p ∈ V, p.lower = x ∧ p.upper = y) ∨
    (y.val ⊆ x.val ∧ x.val.card = y.val.card + 1 ∧ ¬ (∃ p ∈ V, p.lower = y ∧ p.upper = x))

/-- Definitional unfolding of `AbstractSimplicialComplex.hasseGradientDigraph`. -/
theorem hasseGradientDigraph_def (K : AbstractSimplicialComplex ι)
    (V : Set K.PrimitiveVectorField) :
    K.hasseGradientDigraph V =
      ⟨fun x y ↦ (∃ p ∈ V, p.lower = x ∧ p.upper = y) ∨
        (y.val ⊆ x.val ∧ x.val.card = y.val.card + 1 ∧ ¬ (∃ p ∈ V, p.lower = y ∧
            p.upper = x))⟩ := by
  rfl

/-- Adjacency characterization for `AbstractSimplicialComplex.hasseGradientDigraph`. -/
@[simp, grind =]
theorem hasseGradientDigraph_adj {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} {x y : TauCeti.SetLike.Face K} :
    (K.hasseGradientDigraph V).Adj x y ↔
      (∃ p ∈ V, p.lower = x ∧ p.upper = y) ∨
      (y.val ⊆ x.val ∧ x.val.card = y.val.card + 1 ∧ ¬ (∃ p ∈ V, p.lower = y ∧ p.upper = x)) :=
  Iff.rfl

/-- Every pair `p ∈ V` contributes an upward arc `p.lower → p.upper`. -/
theorem hasseGradientDigraph_adj_of_mem {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} {p : K.PrimitiveVectorField} (hp : p ∈ V) :
    (K.hasseGradientDigraph V).Adj p.lower p.upper :=
  Or.inl ⟨p, hp, rfl, rfl⟩

/-- Every unpaired codimension-one inclusion contributes a downward arc. -/
theorem hasseGradientDigraph_adj_down {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} {x y : TauCeti.SetLike.Face K}
    (hsub : y.val ⊆ x.val) (hcard : x.val.card = y.val.card + 1)
    (hnot : ¬ ∃ p ∈ V, p.lower = y ∧ p.upper = x) :
    (K.hasseGradientDigraph V).Adj x y :=
  Or.inr ⟨hsub, hcard, hnot⟩

/-- The Hasse gradient digraph is loopless for every set of primitive vector fields. -/
theorem isLoopless_hasseGradientDigraph (K : AbstractSimplicialComplex ι)
    (V : Set K.PrimitiveVectorField) :
    (K.hasseGradientDigraph V).IsLoopless := by
  intro x hx
  rcases hx with ⟨p, -, rfl, hup⟩ | ⟨-, hcard, -⟩
  · exact p.lower_ne_upper hup.symm
  · omega

section WalkAlternation

private lemma countP_eq_card_filter_fin {α : Type*} :
    ∀ (l : List α) (p : α → Bool),
      l.countP p = (Finset.univ.filter fun i : Fin l.length ↦ p l[i.val] = true).card
  | [], _ => by simp
  | a :: as, p => by
    rw [Finset.card_filter, List.countP_cons]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have ih := countP_eq_card_filter_fin as p
    rw [Finset.card_filter] at ih
    rw [ih]
    by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]

private lemma arrowWalk_vertices_length {V : Type*} {D : Digraph V} {u v : V}
    (w : TauCeti.ArrowWalk D.AdjHom u v) :
    w.vertices.length = w.arrows.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map]

private lemma arrowWalk_arrows_getElem_vertices {V : Type*} {D : Digraph V} :
    ∀ {u v : V} (w : TauCeti.ArrowWalk D.AdjHom u v),
      w.vertices[0]'(by rw [arrowWalk_vertices_length]; omega) = u ∧
      w.vertices[w.arrows.length]'(by rw [arrowWalk_vertices_length]; omega) = v ∧
      ∀ (i : ℕ) (hi : i < w.arrows.length),
        w.arrows[i].1 = w.vertices[i]'(by rw [arrowWalk_vertices_length]; omega) ∧
        w.arrows[i].2.1 = w.vertices[i + 1]'(by rw [arrowWalk_vertices_length]; omega)
  | _, _, .nil _ => by simp [TauCeti.ArrowWalk.arrows_nil]
  | u, _, .cons (t := t) (x := x) q e => by
    have hlen := arrowWalk_vertices_length q
    obtain ⟨hv0, hvend, hget⟩ := arrowWalk_arrows_getElem_vertices q
    have hcons_a : (q.cons e).arrows = q.arrows ++ [⟨t, x, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons q e
    have hcons_v : (q.cons e).vertices = q.vertices ++ [x] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hcons_v]
      rw [List.getElem_append_left (by omega)]
      exact hv0
    · simp only [hcons_a, hcons_v, List.length_append, List.length_singleton]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    · intro i hi
      have hi' : i < q.arrows.length + 1 := by
        simpa [hcons_a, List.length_append] using hi
      by_cases hiq : i < q.arrows.length
      · have h1 : (q.cons e).arrows[i] = q.arrows[i] := by
          simp only [hcons_a]; exact List.getElem_append_left hiq
        have hv1 : (q.cons e).vertices[i]'(by rw [arrowWalk_vertices_length]; omega) =
            q.vertices[i]'(by omega) := by
          simp only [hcons_v]; exact List.getElem_append_left (by omega)
        have hv2 : (q.cons e).vertices[i + 1]'(by rw [arrowWalk_vertices_length]; omega) =
            q.vertices[i + 1]'(by omega) := by
          simp only [hcons_v]; exact List.getElem_append_left (by omega)
        rw [h1, hv1, hv2]
        exact hget i hiq
      · have hieq : i = q.arrows.length := by omega
        subst hieq
        have h1 : (q.cons e).arrows[q.arrows.length] = ⟨t, x, e⟩ := by
          simp only [hcons_a]
          rw [List.getElem_append_right (le_refl _)]
          simp
        have hv1 : (q.cons e).vertices[q.arrows.length]'(by
            rw [arrowWalk_vertices_length]; omega) = q.vertices[q.arrows.length]'(by omega) := by
          simp only [hcons_v]; exact List.getElem_append_left (by omega)
        have hv2 : (q.cons e).vertices[q.arrows.length + 1]'(by
            rw [arrowWalk_vertices_length]; omega) = x := by
          simp only [hcons_v]
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
        rw [h1, hv1, hv2]
        exact ⟨hvend.symm, rfl⟩

private lemma arrowWalk_hasse_card_balance {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} :
    ∀ {u v : TauCeti.SetLike.Face K}
      (w : TauCeti.ArrowWalk (K.hasseGradientDigraph V).AdjHom u v),
      v.val.card + w.arrows.countP (fun a ↦ !decide (a.1.val.card < a.2.1.val.card)) =
        u.val.card + w.arrows.countP (fun a ↦ decide (a.1.val.card < a.2.1.val.card))
  | _, _, .nil _ => by simp [TauCeti.ArrowWalk.arrows_nil]
  | _, _, .cons (t := t) (x := x) q e => by
    have ih := arrowWalk_hasse_card_balance q
    rw [TauCeti.ArrowWalk.arrows_cons, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    rcases e.down with ⟨p, -, rfl, rfl⟩ | ⟨-, hcard, -⟩
    · have := p.card_eq
      simp only [p.card_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hnot : ¬ (t.val.card < x.val.card) := by omega
      simp only [hnot, decide_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      omega

private def liftArrowWalk {α : Type*} {D₁ D₂ : Digraph α} :
    ∀ {u v : α} (w : TauCeti.ArrowWalk D₁.AdjHom u v),
      (∀ a ∈ w.arrows, D₂.Adj a.1 a.2.1) → TauCeti.ArrowWalk D₂.AdjHom u v
  | _, _, .nil s, _ => .nil s
  | _, _, .cons q e, h =>
    (liftArrowWalk q fun a ha ↦
      h a (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)).cons
      ⟨h ⟨_, _, e⟩ (by rw [TauCeti.ArrowWalk.arrows_cons]; simp)⟩

private lemma arrows_length_liftArrowWalk {α : Type*} {D₁ D₂ : Digraph α} :
    ∀ {u v : α} (w : TauCeti.ArrowWalk D₁.AdjHom u v)
      (h : ∀ a ∈ w.arrows, D₂.Adj a.1 a.2.1),
      (liftArrowWalk w h).arrows.length = w.arrows.length
  | _, _, .nil s, _ => by simp [liftArrowWalk, TauCeti.ArrowWalk.arrows_nil]
  | _, _, .cons q e, h => by
    simp only [liftArrowWalk, TauCeti.ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton]
    exact congrArg Nat.succ (arrows_length_liftArrowWalk q _)

private def cycNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split_ifs <;> omega⟩

private lemma cycNext_injective {n : ℕ} (hn : 0 < n) : Function.Injective (cycNext hn) := by
  intro i j hij
  have hval := congrArg Fin.val hij
  dsimp [cycNext] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

private lemma hasse_adj_up_or_down {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} {x y : TauCeti.SetLike.Face K}
    (h : (K.hasseGradientDigraph V).Adj x y) :
    (decide (x.val.card < y.val.card) = true ∧ y.val.card = x.val.card + 1 ∧
      ∃ p ∈ V, p.lower = x ∧ p.upper = y) ∨
    (decide (x.val.card < y.val.card) = false ∧ x.val.card = y.val.card + 1 ∧
      y.val ⊆ x.val ∧ ¬ ∃ p ∈ V, p.lower = y ∧ p.upper = x) := by
  rcases h with ⟨p, hp, rfl, rfl⟩ | ⟨hsub, hcard, hnot⟩
  · left
    exact ⟨decide_eq_true p.card_lt, p.card_eq, p, hp, rfl, rfl⟩
  · right
    exact ⟨decide_eq_false (by omega), hcard, hsub, hnot⟩

private lemma matching_closedWalk_alternates {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} (hV : K.IsMatching V)
    {s : TauCeti.SetLike.Face K}
    (c : TauCeti.ArrowWalk (K.hasseGradientDigraph V).AdjHom s s) (hn : 0 < c.arrows.length) :
    (∀ i : Fin c.arrows.length, c.arrows[i.val].2.1 = c.arrows[(cycNext hn i).val].1) ∧
    (∀ i : Fin c.arrows.length,
      decide (c.arrows[i.val].1.val.card < c.arrows[i.val].2.1.val.card) = false →
        ∃ j : Fin c.arrows.length, cycNext hn j = i ∧
          decide (c.arrows[j.val].1.val.card < c.arrows[j.val].2.1.val.card) = true) ∧
    (∀ i : Fin c.arrows.length,
      decide (c.arrows[(cycNext hn i).val].1.val.card < c.arrows[(cycNext hn i).val].2.1.val.card) =
        !decide (c.arrows[i.val].1.val.card < c.arrows[i.val].2.1.val.card)) := by
  obtain ⟨hv0, hvend, hget⟩ := arrowWalk_arrows_getElem_vertices c
  let isUp : Fin c.arrows.length → Bool :=
    fun i ↦ decide (c.arrows[i.val].1.val.card < c.arrows[i.val].2.1.val.card)
  have hnext_edge : ∀ i : Fin c.arrows.length,
      c.arrows[i.val].2.1 = c.arrows[(cycNext hn i).val].1 := by
    intro i
    obtain ⟨-, htgt⟩ := hget i.val i.isLt
    obtain ⟨hsrc, -⟩ := hget (cycNext hn i).val (cycNext hn i).isLt
    rw [htgt, hsrc]
    dsimp [cycNext]
    split_ifs with hlt
    · rfl
    · have hi : i.val + 1 = c.arrows.length := by omega
      simp only [hi]
      exact hvend.trans hv0.symm
  have hno_uu : ∀ i : Fin c.arrows.length, isUp i = true → isUp (cycNext hn i) = false := by
    intro i hi
    rcases hasse_adj_up_or_down c.arrows[i.val].2.2.down with
      ⟨_, _, p, hp, _, hpup⟩ | ⟨hfalse, _⟩
    · rcases hasse_adj_up_or_down c.arrows[(cycNext hn i).val].2.2.down with
        ⟨_, _, q, hq, hqlow, _⟩ | ⟨hfalse, _⟩
      · exfalso
        exact hV.lower_ne_upper hq hp (hqlow.trans ((hnext_edge i).symm.trans hpup.symm))
      · exact hfalse
    · exfalso; exact Bool.false_ne_true (hfalse.symm.trans hi)
  have hbal := arrowWalk_hasse_card_balance c
  have hcnt : c.arrows.countP (fun a ↦ !decide (a.1.val.card < a.2.1.val.card)) =
      c.arrows.countP (fun a ↦ decide (a.1.val.card < a.2.1.val.card)) := by omega
  have hcard_eq : (Finset.univ.filter fun i : Fin c.arrows.length ↦ isUp i = true).card =
      (Finset.univ.filter fun i : Fin c.arrows.length ↦ isUp i = false).card := by
    have h1 := countP_eq_card_filter_fin c.arrows (fun a ↦ decide (a.1.val.card < a.2.1.val.card))
    have h2 := countP_eq_card_filter_fin c.arrows (fun a ↦ !decide (a.1.val.card < a.2.1.val.card))
    simp only [Bool.not_eq_true'] at h2
    change c.arrows.countP (fun a ↦ decide (a.1.val.card < a.2.1.val.card)) = _ at h1
    rw [← h1, ← h2, hcnt]
  have hinj := cycNext_injective hn
  have himg : (Finset.univ.filter fun i : Fin c.arrows.length ↦ isUp i = true).image (cycNext hn) =
      Finset.univ.filter fun i : Fin c.arrows.length ↦ isUp i = false := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_uu i (Finset.mem_filter.mp hi).2⟩
    · rw [Finset.card_image_of_injective _ hinj, hcard_eq]
  have hpred : ∀ i : Fin c.arrows.length, isUp i = false →
      ∃ j : Fin c.arrows.length, cycNext hn j = i ∧ isUp j = true := by
    intro i hi
    have hmem : i ∈ (Finset.univ.filter fun j ↦ isUp j = true).image (cycNext hn) := by
      rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨j, rfl, (Finset.mem_filter.mp hj).2⟩
  refine ⟨hnext_edge, hpred, fun i ↦ ?_⟩
  change isUp (cycNext hn i) = !isUp i
  cases hi : isUp i
  · simp only [Bool.not_false]
    by_contra hne'
    obtain ⟨j, hj, hju⟩ := hpred (cycNext hn i) (Bool.eq_false_of_not_eq_true hne')
    have hji : j = i := hinj hj
    subst hji; exact Bool.false_ne_true (hi.symm.trans hju)
  · simp only [Bool.not_true]
    exact hno_uu i hi

/-- Acyclicity of `hasseGradientDigraph` is inherited by every subset of a discrete gradient
field's pairs (even though removing pairs reverses edges). -/
theorem isAcyclic_hasseGradientDigraph_of_subset {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : Set K.PrimitiveVectorField} (hsub : V₁ ⊆ V₂) (hV₂ : K.IsMatching V₂)
    (hacyc : (K.hasseGradientDigraph V₂).IsAcyclic) :
    (K.hasseGradientDigraph V₁).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro s c
  by_contra hnz
  have hn : 0 < c.arrows.length := by
    rw [TauCeti.ArrowWalk.length_arrows]; exact Nat.pos_of_ne_zero hnz
  obtain ⟨hnext_edge, hpred, -⟩ := matching_closedWalk_alternates (hV₂.anti hsub) c hn
  have hmem_arrows : ∀ a ∈ c.arrows, (K.hasseGradientDigraph V₂).Adj a.1 a.2.1 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    let idx : Fin c.arrows.length := ⟨i, hi⟩
    rcases hasse_adj_up_or_down c.arrows[idx.val].2.2.down with
      ⟨_, _, p, hp, hlow, hup⟩ | ⟨hfalse, hcard, hsub_f, hnot⟩
    · exact Or.inl ⟨p, hsub hp, hlow, hup⟩
    · obtain ⟨j, hj, hju⟩ := hpred idx hfalse
      have hj_eq : c.arrows[j.val].2.1 = c.arrows[idx.val].1 :=
        (hnext_edge j).trans (congrArg (fun x : Fin c.arrows.length ↦ c.arrows[x.val].1) hj)
      rcases hasse_adj_up_or_down c.arrows[j.val].2.2.down with
        ⟨_, _, p, hp, _, hpup⟩ | ⟨hjf, _⟩
      · refine Or.inr ⟨hsub_f, hcard, fun ⟨q, hq, hqlow, hqup⟩ ↦ ?_⟩
        have hqp : q = p := hV₂.eq_of_upper_eq hq (hsub hp)
          (hqup.trans (hj_eq.symm.trans hpup.symm))
        exact hnot ⟨p, hp, hqp ▸ hqlow, hqp ▸ hqup⟩
      · exfalso; exact Bool.false_ne_true (hjf.symm.trans hju)
  let hc₂ := liftArrowWalk c hmem_arrows
  have hlen₂ : hc₂.arrows.length = 0 := by
    rw [TauCeti.ArrowWalk.length_arrows]
    exact (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hacyc) s hc₂
  rw [arrows_length_liftArrowWalk] at hlen₂
  omega

/-- **Single-dimension cycle characterization**: for any matching `V`, `hasseGradientDigraph K V`
is acyclic if and only if it admits no closed directed cycle whose vertices all lie in two
adjacent dimensions `(d, d + 1)`. -/
theorem isAcyclic_hasseGradientDigraph_iff {K : AbstractSimplicialComplex ι}
    {V : Set K.PrimitiveVectorField} (hV : K.IsMatching V) :
    (K.hasseGradientDigraph V).IsAcyclic ↔
      ¬ ∃ (d : ℕ) (v : TauCeti.SetLike.Face K)
        (c : TauCeti.ArrowWalk (K.hasseGradientDigraph V).AdjHom v v),
        c.IsCycle ∧ ∀ u ∈ c.vertices, u.val.card = d ∨ u.val.card = d + 1 := by
  constructor
  · rintro h ⟨_, v, c, hc, -⟩
    have hpos := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
    exact hpos.ne' ((Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp h) v c)
  · intro h
    rw [Digraph.isAcyclic_iff_not_exists_isCycle]
    rintro ⟨v, c, hc⟩
    have hpos : 0 < c.length := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
    have hn : 0 < c.arrows.length := by rw [TauCeti.ArrowWalk.length_arrows]; exact hpos
    have hlen := arrowWalk_vertices_length c
    obtain ⟨hv0, -, hget⟩ := arrowWalk_arrows_getElem_vertices c
    obtain ⟨-, -, halt⟩ := matching_closedWalk_alternates hV c hn
    let isUp : Fin c.arrows.length → Bool :=
      fun i ↦ decide (c.arrows[i.val].1.val.card < c.arrows[i.val].2.1.val.card)
    let d : ℕ := if isUp ⟨0, hn⟩ then v.val.card else v.val.card - 1
    have hv0_src : c.arrows[0].1 = v := (hget 0 hn).1.trans hv0
    have hposv : isUp ⟨0, hn⟩ = false → 0 < v.val.card := fun h0 ↦ by
      rcases hasse_adj_up_or_down c.arrows[0].2.2.down with ⟨ht, _⟩ | ⟨_, hcard0, _⟩
      · exact False.elim (Bool.false_ne_true (h0.symm.trans ht))
      · have hc0 : c.arrows[0].1.val.card = v.val.card := congrArg (fun x ↦ x.val.card) hv0_src
        omega
    have hind : ∀ (k : ℕ) (hk : k < c.arrows.length),
        (c.arrows[k].1.val.card = d ∧ isUp ⟨k, hk⟩ = true) ∨
        (c.arrows[k].1.val.card = d + 1 ∧ isUp ⟨k, hk⟩ = false) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hc0 : c.arrows[0].1.val.card = v.val.card := congrArg (fun x ↦ x.val.card) hv0_src
        cases h0 : isUp ⟨0, hn⟩
        · right
          have hpv := hposv h0
          refine ⟨?_, rfl⟩
          dsimp only [d]; rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · left
          refine ⟨?_, rfl⟩
          dsimp only [d]; rw [h0]; simp only [↓reduceIte]; exact hc0
      | succ k ih =>
        intro hk
        have hk0 : k < c.arrows.length := Nat.lt_of_succ_lt hk
        have hcyc : cycNext hn ⟨k, hk0⟩ = ⟨k + 1, hk⟩ :=
          Fin.ext (ite_eq_left_iff.mpr fun hnot ↦ (hnot hk).elim)
        have hstep : isUp ⟨k + 1, hk⟩ = !isUp ⟨k, hk0⟩ := by
          have ha := halt ⟨k, hk0⟩
          change isUp (cycNext hn ⟨k, hk0⟩) = !isUp ⟨k, hk0⟩ at ha
          rwa [hcyc] at ha
        have hsrc_eq : c.arrows[k + 1].1 = c.arrows[k].2.1 := by
          rw [(hget (k + 1) hk).1, (hget k hk0).2]
        have hcard_eq : c.arrows[k + 1].1.val.card = c.arrows[k].2.1.val.card :=
          congrArg (fun x ↦ x.val.card) hsrc_eq
        rcases ih hk0 with ⟨hcd, hku⟩ | ⟨hcd1, hkd⟩
        · right
          rcases hasse_adj_up_or_down c.arrows[k].2.2.down with ⟨_, hup_c, _⟩ | ⟨hf, _⟩
          · exact ⟨by omega, by rw [hstep, hku]; rfl⟩
          · exact False.elim (Bool.false_ne_true (hf.symm.trans hku))
        · left
          rcases hasse_adj_up_or_down c.arrows[k].2.2.down with ⟨ht, _⟩ | ⟨_, hdn_c, _⟩
          · exact False.elim (Bool.false_ne_true (hkd.symm.trans ht))
          · exact ⟨by omega, by rw [hstep, hkd]; rfl⟩
    refine h ⟨d, v, c, hc, fun u hu ↦ ?_⟩
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons] at hu
    rcases hu with rfl | hu
    · rw [← hv0_src]
      rcases hind 0 hn with ⟨hcd, -⟩ | ⟨hcd1, -⟩
      · exact Or.inl hcd
      · exact Or.inr hcd1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      rcases hind i hi with ⟨hcd, hku⟩ | ⟨hcd1, hkd⟩
      · rcases hasse_adj_up_or_down c.arrows[i].2.2.down with ⟨_, hup_c, _⟩ | ⟨hf, _⟩
        · exact Or.inr (by omega)
        · exact False.elim (Bool.false_ne_true (hf.symm.trans hku))
      · rcases hasse_adj_up_or_down c.arrows[i].2.2.down with ⟨ht, _⟩ | ⟨_, hdn_c, _⟩
        · exact False.elim (Bool.false_ne_true (hkd.symm.trans ht))
        · exact Or.inl (by omega)

end WalkAlternation

/-- A **discrete gradient vector field** on `K`: a matching `pairs` whose induced Hasse gradient
digraph is acyclic. -/
@[ext]
structure DiscreteGradientField (K : AbstractSimplicialComplex ι) where
  /-- The underlying set of paired face-coface primitive vector fields. -/
  pairs : Set K.PrimitiveVectorField
  /-- No face belongs to more than one pair in `pairs`. -/
  isMatching : K.IsMatching pairs
  /-- The induced Hasse gradient digraph has no directed cycles. -/
  isAcyclic : (K.hasseGradientDigraph pairs).IsAcyclic

/-- Subset inclusion partial order on `K.DiscreteGradientField`. -/
instance instPartialOrderDiscreteGradientField (K : AbstractSimplicialComplex ι) :
    PartialOrder K.DiscreteGradientField where
  le V₁ V₂ := V₁.pairs ⊆ V₂.pairs
  lt V₁ V₂ := V₁.pairs ⊂ V₂.pairs
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := DiscreteGradientField.ext (Set.Subset.antisymm h1 h2)
  lt_iff_le_not_ge _ _ := _root_.lt_iff_le_not_ge

/-- Characterization of the partial order on `DiscreteGradientField`. -/
@[simp, grind =]
theorem discreteGradientField_le_iff {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} :
    V₁ ≤ V₂ ↔ V₁.pairs ⊆ V₂.pairs := Iff.rfl

/-- Strict order characterization on `DiscreteGradientField`. -/
theorem discreteGradientField_lt_iff {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} :
    V₁ < V₂ ↔ V₁.pairs ⊂ V₂.pairs := Iff.rfl

/-- The empty Hasse gradient digraph on `K` is acyclic because every arc drops cardinality. -/
theorem isAcyclic_hasseGradientDigraph_empty (K : AbstractSimplicialComplex ι) :
    (K.hasseGradientDigraph ∅).IsAcyclic := by
  have hdrop : ∀ {x y : TauCeti.SetLike.Face K},
      (K.hasseGradientDigraph ∅).Adj x y → y.val.card < x.val.card := fun {x y} hxy ↦ by
    rcases hxy with ⟨p, hp, -⟩ | ⟨-, hcard, -⟩
    · exact (Set.notMem_empty p hp).elim
    · omega
  have htrans : ∀ {x y : TauCeti.SetLike.Face K},
      Relation.TransGen (K.hasseGradientDigraph ∅).Adj x y → y.val.card < x.val.card := by
    intro x y hxy
    induction hxy with
    | single h => exact hdrop h
    | tail _ h ih => exact (hdrop h).trans ih
  exact fun v hv ↦ lt_irrefl v.val.card (htrans hv)

/-- Order-bottom instance on `K.DiscreteGradientField` given by the empty gradient field. -/
instance instOrderBotDiscreteGradientField (K : AbstractSimplicialComplex ι) :
    OrderBot K.DiscreteGradientField where
  bot := ⟨∅, K.isMatching_empty, K.isAcyclic_hasseGradientDigraph_empty⟩
  bot_le _ := Set.empty_subset _

/-- The underlying pair set of the bottom discrete gradient field is empty. -/
@[simp, grind =]
theorem bot_pairs (K : AbstractSimplicialComplex ι) :
    (⊥ : K.DiscreteGradientField).pairs = ∅ := by rfl

/-- The singleton Hasse gradient digraph of any primitive vector field `p` is acyclic. -/
theorem isAcyclic_hasseGradientDigraph_singleton (K : AbstractSimplicialComplex ι)
    (p : K.PrimitiveVectorField) :
    (K.hasseGradientDigraph {p}).IsAcyclic := by
  classical
  let rank : TauCeti.SetLike.Face K → ℕ := fun σ ↦
    if σ = p.upper then 2 * p.lower.val.card + 1
    else if σ = p.lower then 2 * p.lower.val.card + 2
    else if σ.val.card ≤ p.lower.val.card then 2 * σ.val.card
    else 2 * σ.val.card + 2
  have hr_up : rank p.upper = 2 * p.lower.val.card + 1 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hr_low : rank p.lower = 2 * p.lower.val.card + 2 := by
    dsimp only [rank]
    rw [ite_eq_right_iff.mpr fun h ↦ p.lower_ne_upper.elim h,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hr_other : ∀ {σ : TauCeti.SetLike.Face K}, σ ≠ p.upper → σ ≠ p.lower →
      rank σ = if σ.val.card ≤ p.lower.val.card then 2 * σ.val.card else 2 * σ.val.card + 2 := by
    intro σ h1 h2
    dsimp only [rank]
    rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
  have hdrop : ∀ {x y : TauCeti.SetLike.Face K},
      (K.hasseGradientDigraph {p}).Adj x y → rank y < rank x := by
    intro x y hxy
    have hcard_up : p.upper.val.card = p.lower.val.card + 1 := p.card_eq
    rcases hxy with ⟨q, hq, hlow, hup⟩ | ⟨-, hcard, hnot⟩
    · obtain rfl := Set.mem_singleton_iff.mp hq
      rw [← hlow, ← hup, hr_up, hr_low]; omega
    · have hnot' : ¬ (y = p.lower ∧ x = p.upper) := fun ⟨h1, h2⟩ ↦
        hnot ⟨p, Set.mem_singleton p, h1.symm, h2.symm⟩
      by_cases hyu : y = p.upper
      · have hxu : x ≠ p.upper := fun h ↦ by rw [hyu, h] at hcard; omega
        have hxl : x ≠ p.lower := fun h ↦ by rw [hyu, h, hcard_up] at hcard; omega
        rw [hyu, hr_up, hr_other hxu hxl]
        rw [hyu, hcard_up] at hcard
        split_ifs <;> omega
      · by_cases hyl : y = p.lower
        · have hxu : x ≠ p.upper := fun h ↦ hnot' ⟨hyl, h⟩
          have hxl : x ≠ p.lower := fun h ↦ by rw [hyl, h] at hcard; omega
          rw [hyl, hr_low, hr_other hxu hxl]
          rw [hyl] at hcard
          split_ifs <;> omega
        · rw [hr_other hyu hyl]
          by_cases hxu : x = p.upper
          · rw [hxu, hr_up]
            rw [hxu, hcard_up] at hcard
            split_ifs <;> omega
          · by_cases hxl : x = p.lower
            · rw [hxl, hr_low]
              rw [hxl] at hcard
              split_ifs <;> omega
            · rw [hr_other hxu hxl]
              split_ifs <;> omega
  have htrans : ∀ {x y : TauCeti.SetLike.Face K},
      Relation.TransGen (K.hasseGradientDigraph {p}).Adj x y → rank y < rank x := by
    intro x y hxy
    induction hxy with
    | single h => exact hdrop h
    | tail _ h ih => exact (hdrop h).trans ih
  exact fun v hv ↦ lt_irrefl (rank v) (htrans hv)

/-- The discrete gradient vector field consisting of a single primitive vector field `p`. -/
def DiscreteGradientField.singleton {K : AbstractSimplicialComplex ι}
    (p : K.PrimitiveVectorField) : K.DiscreteGradientField where
  pairs := {p}
  isMatching := K.isMatching_singleton p
  isAcyclic := K.isAcyclic_hasseGradientDigraph_singleton p

/-- The pair set of `DiscreteGradientField.singleton p` is `{p}`. -/
@[simp, grind =]
theorem DiscreteGradientField.singleton_pairs {K : AbstractSimplicialComplex ι}
    (p : K.PrimitiveVectorField) :
    (DiscreteGradientField.singleton p).pairs = {p} := by rfl

/-- Restrict a discrete gradient vector field `V` to any subset `S ⊆ V.pairs`. -/
def DiscreteGradientField.ofSubset {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) (S : Set K.PrimitiveVectorField) (hS : S ⊆ V.pairs) :
    K.DiscreteGradientField where
  pairs := S
  isMatching := V.isMatching.anti hS
  isAcyclic := isAcyclic_hasseGradientDigraph_of_subset hS V.isMatching V.isAcyclic

/-- The pair set of `V.ofSubset S hS` is `S`. -/
@[simp, grind =]
theorem DiscreteGradientField.ofSubset_pairs {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) (S : Set K.PrimitiveVectorField) (hS : S ⊆ V.pairs) :
    (V.ofSubset S hS).pairs = S := by rfl

/-- Any subset restriction `V.ofSubset S hS` is below `V`. -/
theorem DiscreteGradientField.ofSubset_le {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) (S : Set K.PrimitiveVectorField) (hS : S ⊆ V.pairs) :
    V.ofSubset S hS ≤ V := hS

/-- Monotonicity of `DiscreteGradientField.ofSubset` under subset inclusion. -/
theorem DiscreteGradientField.ofSubset_mono {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {S₁ S₂ : Set K.PrimitiveVectorField}
    (h1 : S₁ ⊆ V₁.pairs) (h2 : S₂ ⊆ V₂.pairs) (hS : S₁ ⊆ S₂) :
    V₁.ofSubset S₁ h1 ≤ V₂.ofSubset S₂ h2 := hS

/-- Erase a single primitive vector field `p` from `V`. -/
def DiscreteGradientField.erase {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) (p : K.PrimitiveVectorField) : K.DiscreteGradientField :=
  V.ofSubset (V.pairs \ {p}) Set.sdiff_subset

/-- The pair set of `V.erase p` is `V.pairs \ {p}`. -/
@[simp, grind =]
theorem DiscreteGradientField.erase_pairs {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) (p : K.PrimitiveVectorField) :
    (V.erase p).pairs = V.pairs \ {p} := by rfl

/-- Erasing a pair yields a smaller discrete gradient field. -/
theorem DiscreteGradientField.erase_le {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) (p : K.PrimitiveVectorField) :
    V.erase p ≤ V := Set.sdiff_subset

/-- Erasing a pair is monotone in the ambient discrete gradient field. -/
theorem DiscreteGradientField.erase_mono {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} (h : V₁ ≤ V₂) (p : K.PrimitiveVectorField) :
    V₁.erase p ≤ V₂.erase p :=
  Set.sdiff_subset_sdiff_left h

/-- Set difference `V₁ \ V₂` on `K.DiscreteGradientField`. -/
instance instSDiffDiscreteGradientField (K : AbstractSimplicialComplex ι) :
    SDiff K.DiscreteGradientField where
  sdiff V₁ V₂ := V₁.ofSubset (V₁.pairs \ V₂.pairs) Set.sdiff_subset

/-- The pair set of `V₁ \ V₂` is `V₁.pairs \ V₂.pairs`. -/
@[simp, grind =]
theorem DiscreteGradientField.sdiff_pairs {K : AbstractSimplicialComplex ι}
    (V₁ V₂ : K.DiscreteGradientField) :
    (V₁ \ V₂).pairs = V₁.pairs \ V₂.pairs := by rfl

/-- The difference `V₁ \ V₂` is below `V₁`. -/
theorem DiscreteGradientField.sdiff_le {K : AbstractSimplicialComplex ι}
    (V₁ V₂ : K.DiscreteGradientField) :
    V₁ \ V₂ ≤ V₁ := Set.sdiff_subset

/-- Monotonicity of set difference on `DiscreteGradientField`. -/
theorem DiscreteGradientField.sdiff_le_sdiff {K : AbstractSimplicialComplex ι}
    {V₁ V₂ W₁ W₂ : K.DiscreteGradientField} (h1 : V₁ ≤ W₁) (h2 : W₂ ≤ V₂) :
    V₁ \ V₂ ≤ W₁ \ W₂ :=
  Set.sdiff_subset_sdiff h1 h2

/-- A face `σ` is **critical** for `V` if it appears in no pair of `V.pairs`. -/
def IsCriticalFace (K : AbstractSimplicialComplex ι) (V : K.DiscreteGradientField)
    (σ : TauCeti.SetLike.Face K) : Prop :=
  ∀ p ∈ V.pairs, σ ≠ p.lower ∧ σ ≠ p.upper

/-- Definitional unfolding of `AbstractSimplicialComplex.IsCriticalFace`. -/
theorem isCriticalFace_def (K : AbstractSimplicialComplex ι) (V : K.DiscreteGradientField)
    (σ : TauCeti.SetLike.Face K) :
    K.IsCriticalFace V σ = ∀ p ∈ V.pairs, σ ≠ p.lower ∧ σ ≠ p.upper := by rfl

/-- Characterization of `AbstractSimplicialComplex.IsCriticalFace`. -/
@[simp, grind =]
theorem isCriticalFace_iff {K : AbstractSimplicialComplex ι} {V : K.DiscreteGradientField}
    {σ : TauCeti.SetLike.Face K} :
    K.IsCriticalFace V σ ↔ ∀ p ∈ V.pairs, σ ≠ p.lower ∧ σ ≠ p.upper := Iff.rfl

/-- Every face of `K` is critical for the empty gradient field `⊥`. -/
theorem isCriticalFace_bot (K : AbstractSimplicialComplex ι) (σ : TauCeti.SetLike.Face K) :
    K.IsCriticalFace ⊥ σ := fun _ hp ↦ (Set.notMem_empty _ hp).elim

/-- Any critical face of a larger discrete gradient field remains critical for a smaller one. -/
theorem isCriticalFace_anti {K : AbstractSimplicialComplex ι} {V₁ V₂ : K.DiscreteGradientField}
    (h : V₁ ≤ V₂) {σ : TauCeti.SetLike.Face K} (hσ : K.IsCriticalFace V₂ σ) :
    K.IsCriticalFace V₁ σ :=
  fun p hp ↦ hσ p (h hp)

end VectorFields

/-! ### 3. Forman's equivalence between discrete Morse functions and gradient fields -/

section FormanEquivalence

variable {ι : Type*}

/-- The set of gradient pairs induced by `f`, consisting of pairs `p` satisfying
`f p.upper ≤ f p.lower`. -/
def gradientPairs (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ) :
    Set K.PrimitiveVectorField :=
  {p | f p.upper ≤ f p.lower}

/-- Definitional unfolding of `AbstractSimplicialComplex.gradientPairs`. -/
theorem gradientPairs_def (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ) :
    K.gradientPairs f = {p | f p.upper ≤ f p.lower} := by rfl

/-- Membership characterization for `AbstractSimplicialComplex.gradientPairs`. -/
@[simp, grind =]
theorem mem_gradientPairs_iff {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} {p : K.PrimitiveVectorField} :
    p ∈ K.gradientPairs f ↔ f p.upper ≤ f p.lower := Iff.rfl

/-- For any discrete Morse function `f`, the set `K.gradientPairs f` is a matching. -/
theorem isMatching_gradientPairs {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) :
    K.IsMatching (K.gradientPairs f) := by
  intro p hp q hq hpq
  rw [mem_gradientPairs_iff] at hp hq
  refine ⟨fun hlow ↦ ?_, fun hlu ↦ ?_, fun hul ↦ ?_, fun hup ↦ ?_⟩
  · exact hpq (PrimitiveVectorField.ext hlow ((hf p.lower).1
      ⟨p.lower_ssubset_upper, p.card_eq, hp⟩
      (hlow ▸ ⟨q.lower_ssubset_upper, q.card_eq, hq⟩)))
  · have hc : p.upper ∈ K.cofaceBadSet f p.lower := ⟨p.lower_ssubset_upper, p.card_eq, hp⟩
    have hf' : q.lower ∈ K.faceBadSet f p.lower :=
      hlu ▸ ⟨q.lower_ssubset_upper, q.card_eq, hq⟩
    rcases cofaceBadSet_eq_empty_or_faceBadSet_eq_empty hf p.lower with he | he <;>
      simp [he] at hc hf'
  · have hc : q.upper ∈ K.cofaceBadSet f q.lower := ⟨q.lower_ssubset_upper, q.card_eq, hq⟩
    have hf' : p.lower ∈ K.faceBadSet f q.lower :=
      hul ▸ ⟨p.lower_ssubset_upper, p.card_eq, hp⟩
    rcases cofaceBadSet_eq_empty_or_faceBadSet_eq_empty hf q.lower with he | he <;>
      simp [he] at hc hf'
  · exact hpq (PrimitiveVectorField.ext ((hf p.upper).2
      ⟨p.lower_ssubset_upper, p.card_eq, hp⟩
      (hup ▸ ⟨q.lower_ssubset_upper, q.card_eq, hq⟩)) hup)

/-- For any `f : TauCeti.SetLike.Face K → ℝ`, `hasseGradientDigraph K (gradientPairs K f)` is
acyclic because every arc strictly decreases `(f x, -|x|)`. -/
theorem isAcyclic_hasseGradientDigraph_gradientPairs (K : AbstractSimplicialComplex ι)
    (f : TauCeti.SetLike.Face K → ℝ) :
    (K.hasseGradientDigraph (K.gradientPairs f)).IsAcyclic := by
  have hstep : ∀ {x y : TauCeti.SetLike.Face K},
      (K.hasseGradientDigraph (K.gradientPairs f)).Adj x y →
        f y < f x ∨ (f y = f x ∧ x.val.card < y.val.card) := by
    intro x y hxy
    rcases hxy with ⟨p, hp, rfl, rfl⟩ | ⟨hsub, hcard, hnot⟩
    · rw [mem_gradientPairs_iff] at hp
      exact (lt_or_eq_of_le hp).imp id fun heq ↦ ⟨heq, p.card_lt⟩
    · exact Or.inl (lt_of_not_ge fun hle ↦ hnot ⟨⟨y, x, hsub, hcard⟩, hle, rfl, rfl⟩)
  have htrans : ∀ {x y : TauCeti.SetLike.Face K},
      Relation.TransGen (K.hasseGradientDigraph (K.gradientPairs f)).Adj x y →
        f y < f x ∨ (f y = f x ∧ x.val.card < y.val.card) := by
    intro x y hxy
    induction hxy with
    | single h => exact hstep h
    | tail _ h ih =>
      rcases ih with hlt | ⟨heq, hcard⟩ <;> rcases hstep h with hlt' | ⟨heq', hcard'⟩
      · exact Or.inl (hlt'.trans hlt)
      · exact Or.inl (heq'.symm ▸ hlt)
      · exact Or.inl (heq ▸ hlt')
      · exact Or.inr ⟨heq'.trans heq, hcard.trans hcard'⟩
  intro v hv
  rcases htrans hv with hlt | ⟨-, hcard⟩
  · exact lt_irrefl (f v) hlt
  · exact lt_irrefl v.val.card hcard

/-- The discrete gradient vector field associated to a discrete Morse function `f`. -/
def gradientFieldOfMorse (K : AbstractSimplicialComplex ι) {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) : K.DiscreteGradientField where
  pairs := K.gradientPairs f
  isMatching := K.isMatching_gradientPairs hf
  isAcyclic := K.isAcyclic_hasseGradientDigraph_gradientPairs f

/-- The pair set of `K.gradientFieldOfMorse hf` equals `K.gradientPairs f`. -/
@[simp, grind =]
theorem gradientFieldOfMorse_pairs (K : AbstractSimplicialComplex ι)
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) :
    (K.gradientFieldOfMorse hf).pairs = K.gradientPairs f := by rfl

/-- A face is critical for `K.gradientFieldOfMorse hf` if and only if it is critical for `f`. -/
theorem isCriticalFace_gradientFieldOfMorse_iff {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (σ : TauCeti.SetLike.Face K) :
    K.IsCriticalFace (K.gradientFieldOfMorse hf) σ ↔ K.IsMorseCritical f σ := by
  constructor
  · intro h
    rw [isMorseCritical_iff, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
    refine ⟨fun τ hτ ↦ ?_, fun ν hν ↦ ?_⟩
    · rw [mem_cofaceBadSet_iff] at hτ
      exact (h ⟨σ, τ, hτ.1.subset, hτ.2.1⟩ hτ.2.2).1 rfl
    · rw [mem_faceBadSet_iff] at hν
      exact (h ⟨ν, σ, hν.1.subset, hν.2.1⟩ hν.2.2).2 rfl
  · intro h p hp
    rw [gradientFieldOfMorse_pairs, mem_gradientPairs_iff] at hp
    rw [isMorseCritical_iff, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem] at h
    exact ⟨fun hlow ↦ h.1 p.upper (hlow ▸ ⟨p.lower_ssubset_upper, p.card_eq, hp⟩),
      fun hup ↦ h.2 p.lower (hup ▸ ⟨p.lower_ssubset_upper, p.card_eq, hp⟩)⟩

/-- The canonical dimension Morse function induces the empty discrete gradient field `⊥`. -/
theorem gradientFieldOfMorse_dimDiscreteMorse (K : AbstractSimplicialComplex ι) :
    K.gradientFieldOfMorse K.isDiscreteMorse_dimDiscreteMorse = ⊥ := by
  ext p
  simp only [gradientFieldOfMorse_pairs, mem_gradientPairs_iff, dimDiscreteMorse_apply,
    bot_pairs, Set.mem_empty_iff_false, iff_false, not_le]
  have hlt : (p.lower.val.card : ℝ) < (p.upper.val.card : ℝ) := Nat.cast_lt.mpr p.card_lt
  linarith

/-- **Forman's realization theorem**: on any finite abstract simplicial complex `K`, every
discrete gradient vector field `V` is realized by a discrete Morse function `f`. -/
theorem exists_isDiscreteMorse_of_discreteGradientField {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (V : K.DiscreteGradientField) :
    ∃ (f : TauCeti.SetLike.Face K → ℝ) (hf : K.IsDiscreteMorse f),
      K.gradientFieldOfMorse hf = V := by
  classical
  have hfin : Fintype (TauCeti.SetLike.Face K) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := (@Digraph.isAcyclic_iff_exists_equiv_fin _ hfin
    (K.hasseGradientDigraph V.pairs)).mp V.isAcyclic
  let f : TauCeti.SetLike.Face K → ℝ := fun x ↦ -((σ x : ℕ) : ℝ)
  have hpairs : K.gradientPairs f = V.pairs := by
    ext p
    rw [mem_gradientPairs_iff]
    constructor
    · intro hle; by_contra hnot
      have hlt : ((σ p.upper : ℕ) : ℝ) < ((σ p.lower : ℕ) : ℝ) := Nat.cast_lt.mpr
        (hσ (hasseGradientDigraph_adj_down p.subset p.card_eq fun ⟨q, hq, hlow, hup⟩ ↦
          hnot ((PrimitiveVectorField.ext hlow hup) ▸ hq)))
      dsimp only [f] at hle; linarith
    · intro hp
      have hlt : ((σ p.lower : ℕ) : ℝ) < ((σ p.upper : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (hσ (hasseGradientDigraph_adj_of_mem hp))
      dsimp only [f]; linarith
  have hf : K.IsDiscreteMorse f := fun x ↦ by
    refine ⟨fun τ₁ h₁ τ₂ h₂ ↦ ?_, fun ν₁ h₁ ν₂ h₂ ↦ ?_⟩
    · rw [mem_cofaceBadSet_iff] at h₁ h₂
      have hp₁ : (⟨x, τ₁, h₁.1.subset, h₁.2.1⟩ : K.PrimitiveVectorField) ∈ V.pairs :=
        hpairs ▸ h₁.2.2
      have hp₂ : (⟨x, τ₂, h₂.1.subset, h₂.2.1⟩ : K.PrimitiveVectorField) ∈ V.pairs :=
        hpairs ▸ h₂.2.2
      exact congrArg PrimitiveVectorField.upper (V.isMatching.eq_of_lower_eq hp₁ hp₂ rfl)
    · rw [mem_faceBadSet_iff] at h₁ h₂
      have hq₁ : (⟨ν₁, x, h₁.1.subset, h₁.2.1⟩ : K.PrimitiveVectorField) ∈ V.pairs :=
        hpairs ▸ h₁.2.2
      have hq₂ : (⟨ν₂, x, h₂.1.subset, h₂.2.1⟩ : K.PrimitiveVectorField) ∈ V.pairs :=
        hpairs ▸ h₂.2.2
      exact congrArg PrimitiveVectorField.lower (V.isMatching.eq_of_upper_eq hq₁ hq₂ rfl)
  exact ⟨f, hf, DiscreteGradientField.ext (by rw [gradientFieldOfMorse_pairs, hpairs])⟩

/-- **Positive non-vacuity witness on `Fin 2`**: pairing `{0}` with `{0, 1}` on the `1`-simplex
yields a non-empty discrete gradient field realized by a discrete Morse function whose unique
critical face is `{1}`. -/
theorem exists_nontrivial_discreteMorse_fin_two :
    ∃ (f : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 2)) → ℝ)
      (hf : (⊤ : AbstractSimplicialComplex (Fin 2)).IsDiscreteMorse f),
      (⊤ : AbstractSimplicialComplex (Fin 2)).gradientFieldOfMorse hf ≠ ⊥ ∧
      (∀ σ : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 2)),
        (⊤ : AbstractSimplicialComplex (Fin 2)).IsMorseCritical f σ ↔ σ.val = {1}) := by
  let v₀ : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 2)) :=
    ⟨{0}, (⊤ : AbstractSimplicialComplex (Fin 2)).singleton_mem 0⟩
  let e₀₁ : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 2)) :=
    ⟨{0, 1}, Finset.insert_nonempty _ _⟩
  let p : (⊤ : AbstractSimplicialComplex (Fin 2)).PrimitiveVectorField :=
    ⟨v₀, e₀₁, by decide, by decide⟩
  obtain ⟨f, hf, hgf⟩ := exists_isDiscreteMorse_of_discreteGradientField
    (DiscreteGradientField.singleton p)
  refine ⟨f, hf, ?_, fun σ ↦ ?_⟩
  · rw [hgf]; intro hbot
    have hp_mem : p ∈ (DiscreteGradientField.singleton p).pairs := Set.mem_singleton p
    rw [hbot, bot_pairs] at hp_mem
    exact Set.notMem_empty p hp_mem
  · rw [← isCriticalFace_gradientFieldOfMorse_iff hf σ, hgf, isCriticalFace_iff]
    constructor
    · intro h
      have hp := h p (Set.mem_singleton p)
      have hne : σ.val.Nonempty :=
        ((⊤ : AbstractSimplicialComplex (Fin 2)).isRelLowerSet_faces σ.property).1
      by_cases h0 : (0 : Fin 2) ∈ σ.val <;> by_cases h1 : (1 : Fin 2) ∈ σ.val
      · exfalso; exact hp.2 (Subtype.ext (by
          change σ.val = ({0, 1} : Finset (Fin 2)); ext x; fin_cases x <;> simp [h0, h1]))
      · exfalso; exact hp.1 (Subtype.ext (by
          change σ.val = ({0} : Finset (Fin 2)); ext x; fin_cases x <;> simp [h0, h1]))
      · ext x; fin_cases x <;> simp [h0, h1]
      · exfalso; obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction
    · intro hσ1 q hq
      obtain rfl := Set.mem_singleton_iff.mp hq
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hval : σ.val = ({0} : Finset (Fin 2)) := congrArg Subtype.val h
        rw [hσ1] at hval
        exact (by decide : ({1} : Finset (Fin 2)) ≠ {0}) hval
      · have hval : σ.val = ({0, 1} : Finset (Fin 2)) := congrArg Subtype.val h
        rw [hσ1] at hval
        exact (by decide : ({1} : Finset (Fin 2)) ≠ {0, 1}) hval

end FormanEquivalence

end AbstractSimplicialComplex
