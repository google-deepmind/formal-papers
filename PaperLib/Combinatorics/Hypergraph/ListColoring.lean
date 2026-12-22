module

public import PaperLib.Combinatorics.Hypergraph.BrokenCycle

/-!
# List Colorings, Choosability, List Coloring Functions, and Component Factorizations

List assignments, proper list colorings, `listColoringCount`, `k`-choosability, `ℕ∞`-valued
`listChromaticNumber`, `listChromFunc`, common-color counts, inclusion–exclusion and Trinks `NBC`
expansions, component factorizations, and Erdős–Rubin–Taylor's `K_{2, 4}` witness (`Hypergraph V`).

## Main declarations

- `IsKListAssignment`, `IsConstantListAssignment`, `IsListColoring`, `listColoringCount`,
  `IsChoosable`, `listChromaticNumber`, `listChromFunc`, `commonColors`, `commonColorCount`.
- `listColoringCount_eq_sum_powerset`, `listColoringCount_eq_sum_nbcFamily`,
  `listColoringCount_eq_sum_nbcAll`, `listColoringCount_eq_prod_components_induce`,
  `chromaticCount_eq_prod_components_induce`, `completeBipartiteTwoFour`. -/

@[expose] public section

open scoped Finset

namespace Hypergraph

section ListAssignmentsAndColorings

variable {V γ : Type*}

/-- `#(L v) = k` for all `v ∈ V(H)`. -/
def IsKListAssignment (H : Hypergraph V) (k : ℕ) (L : V → Finset γ) : Prop :=
  ∀ v ∈ V(H), #(L v) = k

/-- Definitional unfolding of `Hypergraph.IsKListAssignment`. -/
lemma isKListAssignment_def (H : Hypergraph V) (k : ℕ) (L : V → Finset γ) :
    H.IsKListAssignment k L ↔ ∀ v ∈ V(H), #(L v) = k := Iff.rfl

/-- Every list assignment `L` is vacuously a `k`-list assignment on the empty hypergraph `⊥`. -/
@[simp] theorem bot_isKListAssignment (k : ℕ) (L : V → Finset γ) :
    (⊥ : Hypergraph V).IsKListAssignment k L := by simp [isKListAssignment_def]

/-- Characterization of `Hypergraph.IsKListAssignment` via per-vertex list cardinalities. -/
@[grind =] theorem isKListAssignment_iff {H : Hypergraph V} {k : ℕ} {L : V → Finset γ} :
    H.IsKListAssignment k L ↔ ∀ v ∈ V(H), #(L v) = k := Iff.rfl

/-- The constant assignment `fun _ ↦ Finset.range k` is a `k`-list assignment on `H`. -/
theorem isKListAssignment_const_range (H : Hypergraph V) (k : ℕ) :
    H.IsKListAssignment k (fun _ ↦ Finset.range k) := by simp [isKListAssignment_def]

/-- `L u = L v` for all `u, v ∈ V(H)`. -/
def IsConstantListAssignment (H : Hypergraph V) (L : V → Finset γ) : Prop :=
  ∀ u ∈ V(H), ∀ v ∈ V(H), L u = L v

/-- Definitional unfolding of `Hypergraph.IsConstantListAssignment`. -/
lemma isConstantListAssignment_def (H : Hypergraph V) (L : V → Finset γ) :
    H.IsConstantListAssignment L ↔ ∀ u ∈ V(H), ∀ v ∈ V(H), L u = L v := Iff.rfl

/-- Every list assignment `L` is vacuously constant on the empty hypergraph `⊥`. -/
@[simp] theorem bot_isConstantListAssignment (L : V → Finset γ) :
    (⊥ : Hypergraph V).IsConstantListAssignment L := by simp [isConstantListAssignment_def]

/-- Characterization of `Hypergraph.IsConstantListAssignment` via pairwise equality on `V(H)`. -/
@[grind =] theorem isConstantListAssignment_iff {H : Hypergraph V} {L : V → Finset γ} :
    H.IsConstantListAssignment L ↔ ∀ u ∈ V(H), ∀ v ∈ V(H), L u = L v := Iff.rfl

/-- Every globally constant assignment `fun _ ↦ s` is a constant list assignment on `H`. -/
theorem isConstantListAssignment_const (H : Hypergraph V) (s : Finset γ) :
    H.IsConstantListAssignment (fun _ ↦ s) := fun _ _ _ _ ↦ rfl

/-- Non-constant `L` on a connected `H` differs on some `e ∈ E(H)`. -/
theorem IsConnected.exists_mem_edgeSet_ne_of_not_isConstantListAssignment {H : Hypergraph V}
    {L : V → Finset γ} (hconn : H.IsConnected) (hnot : ¬ H.IsConstantListAssignment L) :
    ∃ e ∈ E(H), ∃ u ∈ e, ∃ v ∈ e, L u ≠ L v := by
  by_contra hall; push Not at hall; apply hnot; rw [isConstantListAssignment_def]; intro u hu v hv
  obtain ⟨-, -, hrel⟩ := (vertReachable_def H u v).mp (((isConnected_def H).mp hconn).2 hu hv)
  clear hu hv; induction hrel with
  | refl => rfl
  | @tail x y _ hadj ih =>
    rcases hadj with ⟨-, e, he, hx, hy⟩; exact ih.trans (hall e he x hx y hy)

/-- A map `c : V → γ` is an *`L`-coloring* of `H` if `c v ∈ L v` on `V(H)` and `c` is proper. -/
def IsListColoring (H : Hypergraph V) (L : V → Finset γ) (c : V → γ) : Prop :=
  (∀ v ∈ V(H), c v ∈ L v) ∧ H.IsProperColoring c

/-- Definitional unfolding of `Hypergraph.IsListColoring`. -/
lemma isListColoring_def (H : Hypergraph V) (L : V → Finset γ) (c : V → γ) :
    H.IsListColoring L c ↔ (∀ v ∈ V(H), c v ∈ L v) ∧ H.IsProperColoring c := Iff.rfl

/-- Every map `c` is vacuously an `L`-coloring of the empty hypergraph `⊥`. -/
@[simp] theorem bot_isListColoring (L : V → Finset γ) (c : V → γ) :
    (⊥ : Hypergraph V).IsListColoring L c := by simp [isListColoring_def]

/-- Characterization of `Hypergraph.IsListColoring` via list membership on `V(H)` and properness. -/
@[grind =] theorem isListColoring_iff {H : Hypergraph V} {L : V → Finset γ} {c : V → γ} :
    H.IsListColoring L c ↔ (∀ v ∈ V(H), c v ∈ L v) ∧ H.IsProperColoring c := Iff.rfl

/-- A total map `c' : V → γ` extending `c : V(H) → γ` on `V(H)` is an `L`-coloring of `H` iff `c`
respects `L` on `V(H)` and is non-monochromatic on every hyperedge `e ∈ E(H)`. -/
theorem isListColoring_iff_on_vertexSet {H : Hypergraph V} {L : V → Finset γ} {c' : V → γ}
    {c : V(H) → γ} (hc : ∀ u : V(H), c' u = c u) :
    H.IsListColoring L c' ↔ (∀ v : V(H), c v ∈ L v.val) ∧
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v := by
  rw [isListColoring_def, H.isProperColoring_iff_on_vertexSet hc]
  refine and_congr_left fun _ ↦ ⟨fun h v ↦ hc v ▸ h v.val v.property, fun h v hv ↦ ?_⟩
  have hv' := h ⟨v, hv⟩; rwa [← hc ⟨v, hv⟩] at hv'

private abbrev VertexListColoring (H : Hypergraph V) (L : V → Finset γ) : Type _ :=
  {c : V(H) → γ // (∀ v : V(H), c v ∈ L v.val) ∧
    ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v}

/-- Natural cardinality of `V(H)`-restricted proper `L`-colorings of `H`. -/
noncomputable def listColoringCount (H : Hypergraph V) (L : V → Finset γ) : ℕ :=
  Nat.card {c : V(H) → γ // (∀ v : V(H), c v ∈ L v.val) ∧
    ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v}

/-- Definitional unfolding of `Hypergraph.listColoringCount`. -/
lemma listColoringCount_def (H : Hypergraph V) (L : V → Finset γ) :
    H.listColoringCount L = Nat.card {c : V(H) → γ // (∀ v : V(H), c v ∈ L v.val) ∧
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v} := rfl

/-- The empty hypergraph `⊥` has list coloring count `1` for every list assignment `L`. -/
@[simp] theorem bot_listColoringCount (L : V → Finset γ) :
    (⊥ : Hypergraph V).listColoringCount L = 1 := by
  rw [listColoringCount_def]
  have : Unique (VertexListColoring (⊥ : Hypergraph V) L) :=
    { default := ⟨fun u ↦ (Set.notMem_empty _ u.property).elim,
        ⟨fun u ↦ (Set.notMem_empty _ u.property).elim, by simp⟩⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun u ↦ (Set.notMem_empty _ u.property).elim) }
  exact Nat.card_unique

/-- Bijection with `{c : V → γ // H.IsListColoring L c}` when `V(H) = Set.univ`. -/
def listColoringEquivOfVertexSetEqUniv {H : Hypergraph V} (hV : V(H) = Set.univ)
    (L : V → Finset γ) : {c : V(H) → γ // (∀ v : V(H), c v ∈ L v.val) ∧
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v} ≃
      {c : V → γ // H.IsListColoring L c} where
  toFun c := ⟨fun v ↦ c.val ⟨v, hV ▸ Set.mem_univ v⟩,
    (H.isListColoring_iff_on_vertexSet (fun _ ↦ rfl)).mpr c.property⟩
  invFun c := ⟨fun u ↦ c.val u.val, (H.isListColoring_iff_on_vertexSet (fun _ ↦ rfl)).mp c.property⟩
  left_inv _ := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
  right_inv _ := Subtype.ext rfl

/-- Evaluation of the forward map of `listColoringEquivOfVertexSetEqUniv` at a vertex `v`. -/
@[simp, grind =] theorem listColoringEquivOfVertexSetEqUniv_apply_coe {H : Hypergraph V}
    (hV : V(H) = Set.univ) (L : V → Finset γ)
    (c : {c : V(H) → γ // (∀ v : V(H), c v ∈ L v.val) ∧
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v}) (v : V) :
    (H.listColoringEquivOfVertexSetEqUniv hV L c : V → γ) v =
      c.val ⟨v, hV ▸ Set.mem_univ v⟩ := rfl

/-- Evaluation of the inverse map of `listColoringEquivOfVertexSetEqUniv` at `u : V(H)`. -/
@[simp, grind =] theorem listColoringEquivOfVertexSetEqUniv_symm_apply_coe {H : Hypergraph V}
    (hV : V(H) = Set.univ) (L : V → Finset γ) (c : {c : V → γ // H.IsListColoring L c}) (u : V(H)) :
    ((H.listColoringEquivOfVertexSetEqUniv hV L).symm c : V(H) → γ) u = c.val u.val := rfl

/-- Cardinality of `{c : V → γ // H.IsListColoring L c}` when `V(H) = Set.univ`. -/
theorem listColoringCount_eq_card_isListColoring {H : Hypergraph V} (hV : V(H) = Set.univ)
    (L : V → Finset γ) :
    H.listColoringCount L = Nat.card {c : V → γ // H.IsListColoring L c} := by
  rw [listColoringCount_def]; exact Nat.card_congr (H.listColoringEquivOfVertexSetEqUniv hV L)

private def listColoringPiEquiv (H : Hypergraph V) (L : V → Finset γ) :
    VertexListColoring H L ≃ {f : ∀ v : V(H), ↥(L v.val) //
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ (f u : γ) ≠ (f v : γ)} where
  toFun c := ⟨fun v ↦ ⟨c.val v, c.property.1 v⟩, c.property.2⟩
  invFun f := ⟨fun v ↦ (f.val v).val, fun v ↦ (f.val v).property, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma finite_vertexListColoring {H : Hypergraph V} (hV : V(H).Finite) (L : V → Finset γ) :
    Finite (VertexListColoring H L) := by
  have : Finite V(H) := hV.to_subtype; exact Finite.of_equiv _ (H.listColoringPiEquiv L).symm

/-- Constant `k`-list assignments have `H.listColoringCount L = H.chromaticCount k`. -/
theorem listColoringCount_eq_chromaticCount_of_isConstantListAssignment {H : Hypergraph V} {k : ℕ}
    {L : V → Finset γ} (hL : H.IsKListAssignment k L) (hconst : H.IsConstantListAssignment L) :
    H.listColoringCount L = H.chromaticCount k := by
  rw [listColoringCount_def, chromaticCount_def]
  rcases V(H).eq_empty_or_nonempty with hemp | ⟨v₀, hv₀⟩
  · have : IsEmpty V(H) := ⟨fun ⟨_, hu⟩ ↦ by rw [hemp] at hu; exact hu⟩
    exact Nat.card_congr
      { toFun := fun c ↦ ⟨isEmptyElim, fun e he ↦ let ⟨u, _⟩ := c.property.2 e he; isEmptyElim u⟩
        invFun := fun c ↦ ⟨isEmptyElim, isEmptyElim,
          fun e he ↦ let ⟨u, _⟩ := c.property e he; isEmptyElim u⟩
        left_inv := fun _ ↦ Subtype.ext (funext isEmptyElim)
        right_inv := fun _ ↦ Subtype.ext (funext isEmptyElim) }
  · let φ : ↥(L v₀) ≃ Fin k := Finset.equivFinOfCardEq (hL v₀ hv₀)
    have hLv : ∀ v : V(H), L v.val = L v₀ := fun v ↦ hconst v.val v.property v₀ hv₀
    refine Nat.card_congr
      { toFun := fun c ↦ ⟨fun v ↦ φ ⟨c.val v, hLv v ▸ c.property.1 v⟩, fun e he ↦ ?_⟩
        invFun := fun c ↦ ⟨fun v ↦ (φ.symm (c.val v)).val, fun v ↦ (hLv v).symm ▸ (φ.symm
            (c.val v)).property,
          fun e he ↦ ?_⟩
        left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp
        right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp }
    · obtain ⟨u, v, hu, hv, hne⟩ := c.property.2 e he
      exact ⟨u, v, hu, hv, fun h ↦ hne (congrArg Subtype.val (φ.injective h))⟩
    · obtain ⟨u, v, hu, hv, hne⟩ := c.property e he
      exact ⟨u, v, hu, hv, fun h ↦ hne (φ.symm.injective (Subtype.ext h))⟩

private lemma listColoringCount_const_range (H : Hypergraph V) (k : ℕ) :
    H.listColoringCount (fun _ ↦ Finset.range k) = H.chromaticCount k :=
  H.listColoringCount_eq_chromaticCount_of_isConstantListAssignment
    (H.isKListAssignment_const_range k) (H.isConstantListAssignment_const (Finset.range k))

/-- **Palette reduction to `ℕ`** preserving list sizes, constancy, and `listColoringCount`. -/
theorem exists_nat_listAssignment_eq_listColoringCount {H : Hypergraph V} (hV : V(H).Finite)
    (L : V → Finset γ) :
    ∃ L' : V → Finset ℕ, (∀ v ∈ V(H), #(L' v) = #(L v)) ∧
      (H.IsConstantListAssignment L' ↔ H.IsConstantListAssignment L) ∧
      H.listColoringCount L' = H.listColoringCount L := by
  classical
  let U : Finset γ := hV.toFinset.biUnion L
  let φ : ↥U ≃ Fin #U := U.equivFin
  let f : γ → ℕ := fun x ↦ if hx : x ∈ U then (φ ⟨x, hx⟩).val else 0
  have hsubU : ∀ {v : V}, v ∈ V(H) → L v ⊆ U := fun hv ↦
    Finset.subset_biUnion_of_mem L (hV.mem_toFinset.mpr hv)
  have hinjU : Set.InjOn f (U : Set γ) := fun x hx y hy hxy ↦ by
    dsimp only [f] at hxy
    rw [dite_eq_left (Finset.mem_coe.mp hx), dite_eq_left (Finset.mem_coe.mp hy)] at hxy
    exact congrArg Subtype.val (φ.injective (Fin.ext hxy))
  let ψ (v : V(H)) : ↥(L v.val) ≃ ↥((L v.val).image f) := Equiv.ofBijective
    (fun x ↦ ⟨f x.val, Finset.mem_image_of_mem f x.property⟩)
    ⟨fun x y h ↦ Subtype.ext (hinjU (hsubU v.property x.property) (hsubU v.property y.property)
        (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ ↦ let ⟨x, hx, hfx⟩ := Finset.mem_image.mp hy; ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  refine ⟨fun v ↦ (L v).image f, fun v hv ↦ Finset.card_image_of_injOn
    (hinjU.mono (Finset.coe_subset.mpr (hsubU hv))), ?_, ?_⟩
  · rw [isConstantListAssignment_iff, isConstantListAssignment_iff]
    refine ⟨fun h' u hu v hv ↦ Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_),
      fun h u hu v hv ↦ congrArg (Finset.image f) (h u hu v hv)⟩
    · obtain ⟨y, hyv, hyx⟩ := Finset.mem_image.mp
        (show f x ∈ (L v).image f from h' u hu v hv ▸ Finset.mem_image_of_mem f hx)
      exact hinjU (hsubU hv hyv) (hsubU hu hx) hyx ▸ hyv
    · obtain ⟨y, hyu, hyx⟩ := Finset.mem_image.mp
        (show f x ∈ (L u).image f from (h' u hu v hv).symm ▸ Finset.mem_image_of_mem f hx)
      exact hinjU (hsubU hu hyu) (hsubU hv hx) hyx ▸ hyu
  · rw [listColoringCount_def, listColoringCount_def,
      Nat.card_congr (H.listColoringPiEquiv (fun v ↦ (L v).image f)),
      Nat.card_congr (H.listColoringPiEquiv L)]
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨fun v ↦ (ψ v).symm (g.val v), fun e he ↦ ?_⟩
        invFun := fun g ↦ ⟨fun v ↦ ψ v (g.val v), fun e he ↦ ?_⟩
        left_inv := fun g ↦ Subtype.ext <| funext fun v ↦ (ψ v).apply_symm_apply (g.val v)
        right_inv := fun g ↦ Subtype.ext <| funext fun v ↦ (ψ v).symm_apply_apply (g.val v) }
    · obtain ⟨u, v, hu, hv, hne⟩ := g.property e he; refine ⟨u, v, hu, hv, fun h ↦ hne ?_⟩
      exact (congrArg Subtype.val ((ψ u).apply_symm_apply (g.val u))).symm.trans
        ((congrArg f h).trans (congrArg Subtype.val ((ψ v).apply_symm_apply (g.val v))))
    · obtain ⟨u, v, hu, hv, hne⟩ := g.property e he
      exact ⟨u, v, hu, hv, fun h ↦ hne (hinjU (hsubU u.property (g.val u).property)
          (hsubU v.property (g.val v).property) h)⟩

end ListAssignmentsAndColorings

section ChoosabilityAndListChromFunc

variable {V : Type*}

/-- Every `k`-list assignment `L : V → Finset ℕ` on `H` admits an `L`-coloring. -/
def IsChoosable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, H.IsKListAssignment k L → ∃ c : V → ℕ, H.IsListColoring L c

/-- Definitional unfolding of `Hypergraph.IsChoosable`. -/
lemma isChoosable_def (H : Hypergraph V) (k : ℕ) :
    H.IsChoosable k ↔
      ∀ L : V → Finset ℕ, H.IsKListAssignment k L → ∃ c : V → ℕ, H.IsListColoring L c := Iff.rfl

/-- The empty hypergraph `⊥` is `k`-choosable for every `k : ℕ`. -/
@[simp] theorem bot_isChoosable (k : ℕ) : (⊥ : Hypergraph V).IsChoosable k :=
  fun _ _ ↦ ⟨fun _ ↦ 0, bot_isListColoring _ _⟩

/-- Monotonicity of `IsChoosable` in the list size `k₁ ≤ k₂`. -/
theorem IsChoosable.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hc : H.IsChoosable k₁) :
    H.IsChoosable k₂ := by
  classical
  intro L hL
  have hex : ∀ v : V, ∃ s : Finset ℕ, v ∈ V(H) → s ⊆ L v ∧ #s = k₁ := fun v ↦ by
    by_cases hv : v ∈ V(H)
    · obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (h.trans_eq (hL v hv).symm)
      exact ⟨s, fun _ ↦ ⟨hs, hcard⟩⟩
    · exact ⟨∅, fun hv' ↦ (hv hv').elim⟩
  choose L₁ hL₁ using hex
  obtain ⟨c, hc₁⟩ := hc L₁ (fun v hv ↦ (hL₁ v hv).2)
  exact ⟨c, fun v hv ↦ (hL₁ v hv).1 (hc₁.1 v hv), hc₁.2⟩

/-- The *list chromatic number* `H.listChromaticNumber` in `ℕ∞` (`⊤` iff unchoosable). -/
noncomputable def listChromaticNumber (H : Hypergraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | H.IsChoosable k}, (k : ℕ∞)

/-- Definitional unfolding of `Hypergraph.listChromaticNumber`. -/
lemma listChromaticNumber_def (H : Hypergraph V) :
    H.listChromaticNumber = ⨅ k ∈ {k : ℕ | H.IsChoosable k}, (k : ℕ∞) := rfl

/-- Lower-bound characterization for `H.listChromaticNumber` in `ℕ∞`. -/
theorem le_listChromaticNumber_iff {H : Hypergraph V} {n : ℕ∞} :
    n ≤ H.listChromaticNumber ↔ ∀ k : ℕ, H.IsChoosable k → n ≤ (k : ℕ∞) := by
  simp [listChromaticNumber_def]

/-- If `H` is `k`-choosable, then `H.listChromaticNumber ≤ k`. -/
theorem IsChoosable.listChromaticNumber_le {H : Hypergraph V} {k : ℕ} (h : H.IsChoosable k) :
    H.listChromaticNumber ≤ (k : ℕ∞) := biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- The empty hypergraph `⊥` has list chromatic number `0`. -/
@[simp] theorem bot_listChromaticNumber : (⊥ : Hypergraph V).listChromaticNumber = 0 :=
  nonpos_iff_eq_zero.mp (bot_isChoosable 0).listChromaticNumber_le

/-- Unconditional Galois characterization: `H.listChromaticNumber ≤ k ↔ H.IsChoosable k`. -/
theorem listChromaticNumber_le_iff_isChoosable {H : Hypergraph V} {k : ℕ} :
    H.listChromaticNumber ≤ (k : ℕ∞) ↔ H.IsChoosable k := by
  refine ⟨fun hle ↦ ?_, IsChoosable.listChromaticNumber_le⟩
  by_cases hex : {m : ℕ | H.IsChoosable m}.Nonempty
  · have hm₀ : H.IsChoosable (sInf {m : ℕ | H.IsChoosable m}) := Nat.sInf_mem hex
    have hm₀_le : ((sInf {m : ℕ | H.IsChoosable m} : ℕ) : ℕ∞) ≤ H.listChromaticNumber :=
      le_listChromaticNumber_iff.mpr fun m hm ↦ Nat.cast_le.mpr (Nat.sInf_le hm)
    exact hm₀.mono (Nat.cast_le.mp (hm₀_le.trans hle))
  · have htop : ⊤ ≤ H.listChromaticNumber :=
      le_listChromaticNumber_iff.mpr fun m hm ↦ (hex ⟨m, hm⟩).elim
    exact (ENat.natCast_ne_top k (top_le_iff.mp (htop.trans hle))).elim

/-- `H.listChromaticNumber = ⊤` if and only if `H` is not `k`-choosable for any `k : ℕ`. -/
theorem listChromaticNumber_eq_top_iff {H : Hypergraph V} :
    H.listChromaticNumber = ⊤ ↔ ∀ k : ℕ, ¬ H.IsChoosable k := by
  rw [← top_le_iff, le_listChromaticNumber_iff]; simp [ENat.natCast_ne_top]

/-- Minimum of `H.listColoringCount L` over `k`-list assignments `L : V → Finset ℕ` on `H`. -/
noncomputable def listChromFunc (H : Hypergraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ L : V → Finset ℕ, H.IsKListAssignment k L ∧ H.listColoringCount L = m}

/-- Definitional unfolding of `Hypergraph.listChromFunc`. -/
lemma listChromFunc_def (H : Hypergraph V) (k : ℕ) :
    H.listChromFunc k =
      sInf {m : ℕ | ∃ L : V → Finset ℕ, H.IsKListAssignment k L ∧ H.listColoringCount L = m} :=
  rfl

/-- Attainment of `H.listChromFunc k` by some `k`-list assignment `L : V → Finset ℕ` on `H`. -/
theorem exists_isKListAssignment_listColoringCount_eq_listChromFunc (H : Hypergraph V) (k : ℕ) :
    ∃ L : V → Finset ℕ, H.IsKListAssignment k L ∧ H.listColoringCount L = H.listChromFunc k :=
  Nat.sInf_mem (s := {m : ℕ | ∃ L : V → Finset ℕ, H.IsKListAssignment k L ∧
    H.listColoringCount L = m}) ⟨_, _, H.isKListAssignment_const_range k, rfl⟩

/-- The empty hypergraph `⊥` has list coloring function value `1` for every `k : ℕ`. -/
@[simp] theorem bot_listChromFunc (k : ℕ) : (⊥ : Hypergraph V).listChromFunc k = 1 := by
  obtain ⟨L, -, hcount⟩ :=
    (⊥ : Hypergraph V).exists_isKListAssignment_listColoringCount_eq_listChromFunc k
  rw [← hcount, bot_listColoringCount]

/-- Lower bound `H.listChromFunc k ≤ H.listColoringCount L` over any palette `γ`. -/
theorem listChromFunc_le_listColoringCount {γ : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    {k : ℕ} {L : V → Finset γ} (hL : H.IsKListAssignment k L) :
    H.listChromFunc k ≤ H.listColoringCount L := by
  obtain ⟨L', hcard, -, hcount⟩ := H.exists_nat_listAssignment_eq_listColoringCount hV L
  rw [← hcount, listChromFunc_def]
  exact Nat.sInf_le ⟨L', fun v hv ↦ (hcard v hv).trans (hL v hv), rfl⟩

/-- Unconditional upper bound `H.listChromFunc k ≤ H.chromaticCount k`. -/
theorem listChromFunc_le_chromaticCount (H : Hypergraph V) (k : ℕ) :
    H.listChromFunc k ≤ H.chromaticCount k := by
  rw [← H.listColoringCount_const_range k, listChromFunc_def]
  exact Nat.sInf_le ⟨fun _ ↦ Finset.range k, H.isKListAssignment_const_range k, rfl⟩

/-- When `V(H)` is finite, `H` is `k`-choosable if and only if `0 < H.listChromFunc k`. -/
theorem isChoosable_iff_listChromFunc_pos {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ} :
    H.IsChoosable k ↔ 0 < H.listChromFunc k := by
  classical
  refine ⟨fun hc ↦ ?_, fun hpos L hL ↦ ?_⟩
  · obtain ⟨L₀, hL₀, hcount⟩ := H.exists_isKListAssignment_listColoringCount_eq_listChromFunc k
    obtain ⟨c, hc₀⟩ := hc L₀ hL₀; rw [← hcount, listColoringCount_def]
    have : Finite _ := H.finite_vertexListColoring hV L₀
    exact Nat.card_pos_iff.mpr
      ⟨⟨⟨fun u ↦ c u.val, (H.isListColoring_iff_on_vertexSet (fun _ ↦ rfl)).mp hc₀⟩⟩, ‹_›⟩
  · have hposL := lt_of_lt_of_le hpos (H.listChromFunc_le_listColoringCount hV hL)
    rw [listColoringCount_def] at hposL; obtain ⟨⟨c₀, hc₀⟩, -⟩ := Nat.card_pos_iff.mp hposL
    exact ⟨fun v ↦ if hv : v ∈ V(H) then c₀ ⟨v, hv⟩ else 0,
      (H.isListColoring_iff_on_vertexSet (fun u ↦ dite_eq_left u.property)).mpr hc₀⟩

/-- Universe-polymorphic palette equivalence for `IsChoosable` when `V(H)` is finite. -/
theorem isChoosable_iff_forall_type.{u} {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ) :
    H.IsChoosable k ↔ ∀ (γ : Type u) [Nonempty γ] (L : V → Finset γ),
      H.IsKListAssignment k L → ∃ c : V → γ, H.IsListColoring L c := by
  classical
  refine ⟨fun hc γ hne L hL ↦ ?_, fun hall L hL ↦ ?_⟩
  · have hpos := lt_of_lt_of_le ((H.isChoosable_iff_listChromFunc_pos hV).mp hc)
      (H.listChromFunc_le_listColoringCount hV hL)
    rw [listColoringCount_def] at hpos; obtain ⟨⟨c₀, hc₀⟩, -⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨fun v ↦ if hv : v ∈ V(H) then c₀ ⟨v, hv⟩ else Classical.choice hne,
      (H.isListColoring_iff_on_vertexSet (fun u ↦ dite_eq_left u.property)).mpr hc₀⟩
  · let emb : ℕ ↪ ULift.{u} ℕ := ⟨ULift.up, ULift.up_injective⟩
    obtain ⟨c, hc⟩ := hall (ULift.{u} ℕ) (fun v ↦ (L v).map emb) (fun v hv ↦ by simp [hL v hv])
    refine ⟨fun v ↦ (c v).down, fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · dsimp only; obtain ⟨n, hn, hup⟩ := Finset.mem_map.mp (hc.1 v hv); rw [← hup]; exact hn
    · obtain ⟨u, hu, v, hv, hne⟩ := (isProperColoring_def H c).mp hc.2 e he
      exact ⟨u, hu, v, hv, fun h ↦ hne (ULift.ext h)⟩

end ChoosabilityAndListChromFunc

section CommonColorsAndBrokenCycle

variable {V γ : Type*}

/-- The *common-color set* `commonColors W L` across `W : Set V`: `⋂ v ∈ W, (L v : Set γ)`. -/
def commonColors (W : Set V) (L : V → Finset γ) : Set γ := ⋂ v ∈ W, (L v : Set γ)

/-- Definitional unfolding of `Hypergraph.commonColors`. -/
lemma commonColors_def (W : Set V) (L : V → Finset γ) :
    commonColors W L = ⋂ v ∈ W, (L v : Set γ) := rfl

/-- Membership characterization for `commonColors W L`. -/
@[simp, grind =] theorem mem_commonColors_iff {W : Set V} {L : V → Finset γ} {x : γ} :
    x ∈ commonColors W L ↔ ∀ v ∈ W, x ∈ L v := by simp [commonColors_def]

private lemma commonColors_subset_of_mem {W : Set V} {v : V} (hv : v ∈ W) (L : V → Finset γ) :
    commonColors W L ⊆ (L v : Set γ) :=
  fun _ hx ↦ Finset.mem_coe.mpr (mem_commonColors_iff.mp hx v hv)

/-- Whenever `W` is nonempty, `commonColors W L` is finite. -/
theorem finite_commonColors_of_nonempty {W : Set V} (hW : W.Nonempty) (L : V → Finset γ) :
    (commonColors W L).Finite :=
  let ⟨v, hv⟩ := hW; (L v).finite_toSet.subset (commonColors_subset_of_mem hv L)

/-- The *common-color count* `commonColorCount W L` (`β(W, L)`): `(commonColors W L).ncard`. -/
noncomputable def commonColorCount (W : Set V) (L : V → Finset γ) : ℕ := (commonColors W L).ncard

/-- Definitional unfolding of `Hypergraph.commonColorCount`. -/
lemma commonColorCount_def (W : Set V) (L : V → Finset γ) :
    commonColorCount W L = (commonColors W L).ncard := rfl

/-- The common-color count on a singleton `{v}` equals `#(L v)`. -/
@[simp, grind =] theorem commonColorCount_singleton (v : V) (L : V → Finset γ) :
    commonColorCount ({v} : Set V) L = #(L v) := by simp [commonColorCount_def, commonColors_def]

/-- For every `v ∈ W`, `commonColorCount W L ≤ #(L v)`. -/
theorem commonColorCount_le_card_of_mem {W : Set V} {v : V} (hv : v ∈ W) (L : V → Finset γ) :
    commonColorCount W L ≤ #(L v) := by
  rw [commonColorCount_def, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (commonColors_subset_of_mem hv L) (L v).finite_toSet

/-- For any nonempty `W ⊆ V(H)` and `k`-list assignment `L` on `H`, `commonColorCount W L ≤ k`. -/
theorem commonColorCount_le_of_isKListAssignment {H : Hypergraph V} {k : ℕ} {W : Set V}
    {L : V → Finset γ} (hWV : W ⊆ V(H)) (hW : W.Nonempty) (hL : H.IsKListAssignment k L) :
    commonColorCount W L ≤ k :=
  let ⟨v, hv⟩ := hW; (commonColorCount_le_card_of_mem hv L).trans_eq (hL v (hWV hv))

/-- For any nonempty `W ⊆ V(H)` and constant `k`-list assignment `L`, `commonColorCount W L = k`. -/
theorem commonColorCount_eq_of_isConstantListAssignment {H : Hypergraph V} {k : ℕ} {W : Set V}
    {L : V → Finset γ} (hWV : W ⊆ V(H)) (hW : W.Nonempty) (hL : H.IsKListAssignment k L)
    (hconst : H.IsConstantListAssignment L) : commonColorCount W L = k := by
  obtain ⟨v₀, hv₀⟩ := hW
  have heq : commonColors W L = (L v₀ : Set γ) := by
    ext x; simp only [mem_commonColors_iff, Finset.mem_coe]
    exact ⟨fun hx ↦ hx v₀ hv₀, fun hx v hv ↦ hconst v (hWV hv) v₀ (hWV hv₀) ▸ hx⟩
  rw [commonColorCount_def, heq, Set.ncard_coe_finset, hL v₀ (hWV hv₀)]

/-- Strict upper bound `commonColorCount W L < k` when `u, v ∈ W` have `L u ≠ L v`. -/
theorem commonColorCount_lt_of_ne {H : Hypergraph V} {k : ℕ} {W : Set V} {u v : V}
    {L : V → Finset γ} (hWV : W ⊆ V(H)) (hu : u ∈ W) (hv : v ∈ W)
    (hL : H.IsKListAssignment k L) (hne : L u ≠ L v) : commonColorCount W L < k := by
  refine lt_of_le_of_ne (commonColorCount_le_of_isKListAssignment hWV ⟨u, hu⟩ hL) fun heq ↦ hne ?_
  have hcard_u : ((L u : Set γ)).ncard = commonColorCount W L := by
    rw [Set.ncard_coe_finset, hL u (hWV hu), heq]
  have heq_set : commonColors W L = (L u : Set γ) :=
    Set.eq_of_subset_of_ncard_le (commonColors_subset_of_mem hu L) hcard_u.le (L u).finite_toSet
  exact Finset.eq_of_subset_of_card_le
    (Finset.coe_subset.mp (heq_set ▸ commonColors_subset_of_mem hv L))
    (by rw [hL u (hWV hu), hL v (hWV hv)])

private lemma forall_mem_eq_iff_vertReachable_pi {H : Hypergraph V} {S : Set (Set V)}
    (hS : S ⊆ E(H)) {L : V → Finset γ} (f : ∀ v : V(H), ↥(L v.val)) :
    (∀ e ∈ S, ∀ u v : V(H), (u : V) ∈ e → (v : V) ∈ e → (f u : γ) = (f v : γ)) ↔
      ∀ u v : V(H), (H.spanningSub S).VertReachable (u : V) (v : V) → (f u : γ) = (f v : γ) := by
  refine ⟨fun hmono u v hreach ↦ ?_, fun hreach e he u v hu hv ↦
    hreach u v (VertReachable.of_mem_edgeSet (mem_spanningSub_edgeSet_iff.mpr ⟨he, hS he⟩) hu hv)⟩
  obtain ⟨-, -, hrel⟩ := (vertReachable_def (H.spanningSub S) u.val v.val).mp hreach
  have key : ∀ {x y : V} (hx : x ∈ V(H)) (hy : y ∈ V(H)),
      Relation.ReflTransGen (H.spanningSub S).Adj x y → (f ⟨x, hx⟩ : γ) = (f ⟨y, hy⟩ : γ) := by
    intro x y hx hy hr; induction hr with
    | refl => rfl
    | @tail z w _ hadj ih =>
      obtain ⟨-, e, he, hz, hw⟩ := hadj; obtain ⟨heS, heE⟩ := mem_spanningSub_edgeSet_iff.mp he
      have hzV : z ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet heE hz
      exact (ih hzV).trans (hmono e heS ⟨z, hzV⟩ ⟨w, hy⟩ hz hw)
  exact key u.property v.property hrel

private noncomputable def constOnComponentsListEquiv {H : Hypergraph V} (hV : V(H).Finite)
    (S : Set (Set V)) (L : V → Finset γ) :
    {f : ∀ v : V(H), ↥(L v.val) //
      ∀ u v : V(H), (H.spanningSub S).VertReachable (u : V) (v : V) → (f u : γ) = (f v : γ)} ≃
      ∀ C : ↥((H.spanningSub S).finite_components hV).toFinset, ↥(commonColors C.val L) :=
  let compOf (u : V(H)) : ↥((H.spanningSub S).finite_components hV).toFinset :=
    ⟨(H.spanningSub S).componentOf u.val, ((H.spanningSub S).finite_components hV).mem_toFinset.mpr
      ((H.spanningSub S).componentOf_mem_components u.property)⟩
  { toFun := fun f C ↦
      let hC := ((H.spanningSub S).finite_components hV).mem_toFinset.mp C.property
      let hne := (H.spanningSub S).nonempty_of_mem_components hC
      let w₀ : V(H) := ⟨hne.choose,
        (H.spanningSub S).subset_vertexSet_of_mem_components hC hne.choose_spec⟩
      ⟨(f.val w₀ : γ), mem_commonColors_iff.mpr fun x hxC ↦ by
        have hxV : x ∈ V(H) := (H.spanningSub S).subset_vertexSet_of_mem_components hC hxC
        have hCw₀ := (H.spanningSub S).componentOf_eq_of_mem_components hC hne.choose_spec
        rw [f.property w₀ ⟨x, hxV⟩ (mem_componentOf_iff.mp (hCw₀.symm ▸ hxC))]; exact
            (f.val ⟨x, hxV⟩).property⟩
    invFun := fun g ↦ ⟨fun u ↦ ⟨(g (compOf u)).val, mem_commonColors_iff.mp (g
        (compOf u)).property u.val
        ((H.spanningSub S).mem_componentOf_self u.property)⟩, fun u v huv ↦ by
      dsimp only
      have hcomp : compOf u = compOf v :=
        Subtype.ext (((H.spanningSub S).componentOf_eq_componentOf_iff u.property).mpr huv)
      exact congrArg (fun C ↦ (g C).val) hcomp⟩
    left_inv := fun f ↦ Subtype.ext <| funext fun u ↦ Subtype.ext <| by
      dsimp only; set hC := (H.spanningSub S).componentOf_mem_components u.property
      set hne := (H.spanningSub S).nonempty_of_mem_components hC
      exact (f.property u ⟨hne.choose, _⟩ (mem_componentOf_iff.mp hne.choose_spec)).symm
    right_inv := fun g ↦ funext fun C ↦ Subtype.ext <| by
      dsimp only; set hC := ((H.spanningSub S).finite_components hV).mem_toFinset.mp C.property
      set hne := (H.spanningSub S).nonempty_of_mem_components hC
      exact congrArg (fun D ↦ (g D).val)
        (Subtype.ext ((H.spanningSub S).componentOf_eq_of_mem_components hC hne.choose_spec)) }

/-- **Inclusion–exclusion powerset formula for `listColoringCount` (`Finset.sum`).** -/
theorem listColoringCount_eq_sum_powerset {H : Hypergraph V} (hV : V(H).Finite)
    (L : V → Finset γ) :
    (H.listColoringCount L : ℤ) =
      ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet hV).powerset.toFinset, (-1 : ℤ) ^ S.ncard *
        ∏ C ∈ ((H.spanningSub S).finite_components hV).toFinset, (commonColorCount C L : ℤ) := by
  classical
  have : Finite V(H) := hV.to_subtype
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV; set E₀ := hEfin.toFinset
  let isMono (e : Set V) (f : ∀ v : V(H), ↥(L v.val)) : Prop :=
    ∀ u v : V(H), (u : V) ∈ e → (v : V) ∈ e → (f u : γ) = (f v : γ)
  have hprod : ∀ f : ∀ v : V(H), ↥(L v.val),
      (∏ e ∈ E₀, (1 - (if isMono e f then (1 : ℤ) else 0))) =
        if ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)),
          (u : V) ∈ e ∧ (v : V) ∈ e ∧ (f u : γ) ≠ (f v : γ) then 1 else 0 := fun f ↦ by
    split_ifs with hprop
    · refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨u, v, hu, hv, hne⟩ := hprop e (hEfin.mem_toFinset.mp he)
      have hnm : ¬ isMono e f := fun hm ↦ hne (hm u v hu hv); simp [hnm]
    · push Not at hprop; obtain ⟨e, he, hm⟩ := hprop; have hm' : isMono e f := hm
      exact Finset.prod_eq_zero (hEfin.mem_toFinset.mpr he) (by rw [ite_eq_left hm', sub_self])
  have hlhs : (H.listColoringCount L : ℤ) =
      ∑ f : ∀ v : V(H), ↥(L v.val), ∏ e ∈ E₀, (1 - (if isMono e f then (1 : ℤ) else 0)) := by
    rw [Finset.sum_congr rfl fun f _ ↦ hprod f, Finset.sum_boole, listColoringCount_def,
      Nat.card_congr (H.listColoringPiEquiv L), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hexpand : ∀ f : ∀ v : V(H), ↥(L v.val),
      (∏ e ∈ E₀, (1 - (if isMono e f then (1 : ℤ) else 0))) =
        ∑ t ∈ E₀.powerset, (-1 : ℤ) ^ #t * (if ∀ e ∈ t, isMono e f then 1 else 0) := fun f ↦ by
    simp only [sub_eq_add_neg]; rw [Finset.prod_one_add]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hall : ∀ e ∈ t, isMono e f
    · rw [ite_eq_left hall, mul_one,
        Finset.prod_congr rfl (fun e he ↦ by simp [hall e he] : ∀ e ∈ t, _ = (-1 : ℤ)),
        Finset.prod_const]
    · push Not at hall; obtain ⟨e, het, hnm⟩ := hall
      rw [ite_eq_right (fun h ↦ hnm (h e het)), mul_zero]
      exact Finset.prod_eq_zero het (by simp [hnm])
  have hinter : ∀ t ∈ E₀.powerset,
      (∑ f : ∀ v : V(H), ↥(L v.val), if ∀ e ∈ t, isMono e f then (1 : ℤ) else 0) =
        ∏ C ∈ ((H.spanningSub (t : Set (Set V))).finite_components hV).toFinset,
          (commonColorCount C L : ℤ) := fun t ht ↦ by
    have htE : (t : Set (Set V)) ⊆ E(H) := fun e he ↦
      hEfin.mem_toFinset.mp (Finset.mem_powerset.mp ht (Finset.mem_coe.mp he))
    rw [Finset.sum_boole, ← Nat.cast_prod]; norm_cast
    have hcard_eq : #(Finset.univ.filter fun f : ∀ v : V(H), ↥(L v.val) ↦ ∀ e ∈ t, isMono e f) =
        Nat.card {f : ∀ v : V(H), ↥(L v.val) //
          ∀ u v : V(H), (H.spanningSub (t : Set (Set V))).VertReachable (u : V) (v : V) →
            (f u : γ) = (f v : γ)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_mem_eq_iff_vertReachable_pi htE f
    rw [hcard_eq, Nat.card_congr (constOnComponentsListEquiv hV (t : Set (Set V)) L), Nat.card_pi,
      Finset.prod_coe_sort ((H.spanningSub (t : Set (Set V))).finite_components hV).toFinset
        (fun C ↦ Nat.card ↥(commonColors C L))]
    exact Finset.prod_congr rfl fun C _ ↦
      (Nat.card_coe_set_eq (commonColors C L)).trans (commonColorCount_def C L).symm
  rw [hlhs, Finset.sum_congr rfl fun f _ ↦ hexpand f, Finset.sum_comm,
    Finset.sum_congr rfl (fun t ht ↦ by rw [← Finset.mul_sum, hinter t ht])]
  refine Finset.sum_nbij (fun t : Finset (Set V) ↦ (t : Set (Set V)))
    (fun t ht ↦ hEfin.powerset.mem_toFinset.mpr fun e he ↦
      hEfin.mem_toFinset.mp (Finset.mem_powerset.mp ht he))
    (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun S hS ↦ ?_)
    (fun t _ ↦ by rw [Set.ncard_coe_finset])
  have hSfin : S.Finite := hEfin.subset (hEfin.powerset.mem_toFinset.mp hS)
  exact ⟨hSfin.toFinset, Finset.mem_powerset.mpr fun e he ↦ hEfin.mem_toFinset.mpr
    (hEfin.powerset.mem_toFinset.mp hS (hSfin.mem_toFinset.mp he)), hSfin.coe_toFinset⟩

/-- **Inclusion–exclusion powerset formula for `listColoringCount` (`finsum`).** -/
theorem listColoringCount_eq_finsum_powerset {H : Hypergraph V} (hV : V(H).Finite)
    (L : V → Finset γ) :
    (H.listColoringCount L : ℤ) = ∑ᶠ S ∈ 𝒫 E(H), (-1 : ℤ) ^ S.ncard *
      ∏ C ∈ ((H.spanningSub S).finite_components hV).toFinset, (commonColorCount C L : ℤ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (H.finite_edgeSet_of_finite_vertexSet hV).powerset,
    H.listColoringCount_eq_sum_powerset hV L]

/-- Preserving `componentCount` under inserting `e ∈ E(H)` preserves `components`. -/
theorem components_spanningSub_union_singleton_eq_of_componentCount_eq {H : Hypergraph V}
    (hV : V(H).Finite) (S : Set (Set V)) {e : Set V} (he : e ∈ E(H))
    (hcomp : (H.spanningSub (S ∪ {e})).componentCount = (H.spanningSub S).componentCount) :
    (H.spanningSub (S ∪ {e})).components = (H.spanningSub S).components := by
  have hreach_eq : ∀ {u v : V},
      (H.spanningSub (S ∪ {e})).VertReachable u v ↔ (H.spanningSub S).VertReachable u v := by
    intro u v; refine ⟨fun huv ↦ ?_, fun huv ↦ huv.mono_edgeSet (by simp) fun _ hf ↦ by
      rw [mem_spanningSub_edgeSet_iff] at hf ⊢; exact ⟨Or.inl hf.1, hf.2⟩⟩
    obtain ⟨hu, -, hrel⟩ := (vertReachable_def (H.spanningSub (S ∪ {e})) u v).mp huv
    clear huv; rw [spanningSub_vertexSet] at hu
    have huS : u ∈ V(H.spanningSub S) := by simp [hu]
    induction hrel with
    | refl => exact VertReachable.refl huS
    | @tail x y _ hadj ih =>
      obtain ⟨-, f, hf, hx, hy⟩ := hadj; obtain ⟨hfU, hfE⟩ := mem_spanningSub_edgeSet_iff.mp hf
      rcases hfU with hfS | rfl
      · exact ih.trans (VertReachable.of_mem_edgeSet
          (mem_spanningSub_edgeSet_iff.mpr ⟨hfS, hfE⟩) hx hy)
      · obtain ⟨C₀, hC₀, heC₀⟩ :=
          (H.componentCount_spanningSub_union_singleton_eq_iff hV S he ⟨x, hx⟩).mp hcomp
        have hCx := (H.spanningSub S).componentOf_eq_of_mem_components hC₀ (heC₀ hx)
        exact ih.trans (mem_componentOf_iff.mp (hCx.symm ▸ heC₀ hy))
  have hcompOf_eq : ∀ u : V,
      (H.spanningSub (S ∪ {e})).componentOf u = (H.spanningSub S).componentOf u := fun u ↦ by
    ext v; simp only [mem_componentOf_iff, hreach_eq]
  ext C; simp only [mem_components_iff, spanningSub_vertexSet, hcompOf_eq]

/-- **Sign-negation under component-preserving single-edge insertion.** -/
theorem listColoringWeight_union_singleton {H : Hypergraph V} (hV : V(H).Finite)
    (L : V → Finset γ) {S : Set (Set V)} {e : Set V} (hS : S ⊆ E(H)) (he : e ∈ E(H)) (heS : e ∉ S)
    (hcomp : (H.spanningSub (S ∪ {e})).componentCount = (H.spanningSub S).componentCount) :
    (-1 : ℤ) ^ (S ∪ {e}).ncard *
        (∏ C ∈ ((H.spanningSub (S ∪ {e})).finite_components hV).toFinset,
          (commonColorCount C L : ℤ)) =
      -((-1 : ℤ) ^ S.ncard *
        ∏ C ∈ ((H.spanningSub S).finite_components hV).toFinset, (commonColorCount C L : ℤ)) := by
  have htoFin : ((H.spanningSub (S ∪ {e})).finite_components hV).toFinset =
      ((H.spanningSub S).finite_components hV).toFinset := by
    ext C; simp only [Set.Finite.mem_toFinset,
      H.components_spanningSub_union_singleton_eq_of_componentCount_eq hV S he hcomp]
  rw [htoFin, Set.union_singleton,
    Set.ncard_insert_of_notMem heS ((H.finite_edgeSet_of_finite_vertexSet hV).subset hS),
    pow_succ, mul_neg_one, neg_mul]

/-- **Trinks `𝒞`-avoiding list coloring expansion (`Finset.sum`).** -/
theorem listColoringCount_eq_sum_nbcFamily {H : Hypergraph V} (hV : V(H).Finite)
    {r : E(H) → E(H) → Prop} [IsStrictTotalOrder E(H) r] {𝒞 : Set (Set (Set V))}
    (h𝒞 : 𝒞 ⊆ {B | H.IsBrokenCycle r B}) (L : V → Finset γ) :
    (H.listColoringCount L : ℤ) = ∑ S ∈ (H.finite_nbcFamily hV 𝒞).toFinset, (-1 : ℤ) ^ S.ncard *
      ∏ C ∈ ((H.spanningSub S).finite_components hV).toFinset, (commonColorCount C L : ℤ) := by
  rw [H.listColoringCount_eq_sum_powerset hV L]
  exact H.sum_powerset_eq_sum_nbcFamily hV h𝒞
    fun _ _ hS he heS hcomp ↦ H.listColoringWeight_union_singleton hV L hS he heS hcomp

/-- **Trinks full `NBC` list coloring expansion (`Finset.sum`).** -/
theorem listColoringCount_eq_sum_nbcAll {H : Hypergraph V} (hV : V(H).Finite)
    (r : E(H) → E(H) → Prop) [IsStrictTotalOrder E(H) r] (L : V → Finset γ) :
    (H.listColoringCount L : ℤ) = ∑ S ∈ (H.finite_nbcAll hV r).toFinset, (-1 : ℤ) ^ S.ncard *
      ∏ C ∈ ((H.spanningSub S).finite_components hV).toFinset, (commonColorCount C L : ℤ) :=
  H.listColoringCount_eq_sum_nbcFamily (r := r) hV Set.Subset.rfl L

/-- **Trinks full `NBC` list coloring expansion (`finsum`).** -/
theorem listColoringCount_eq_finsum_nbcAll {H : Hypergraph V} (hV : V(H).Finite)
    (r : E(H) → E(H) → Prop) [IsStrictTotalOrder E(H) r] (L : V → Finset γ) :
    (H.listColoringCount L : ℤ) = ∑ᶠ S ∈ H.nbcAll r, (-1 : ℤ) ^ S.ncard *
      ∏ C ∈ ((H.spanningSub S).finite_components hV).toFinset, (commonColorCount C L : ℤ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (H.finite_nbcAll hV r),
    H.listColoringCount_eq_sum_nbcAll hV r L]

end CommonColorsAndBrokenCycle

section ComponentFactorizations

variable {V γ : Type*}

/-- For every connected component `C ∈ H.components`, `V(H.induce C) = C`. -/
theorem induce_vertexSet_of_mem_components {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components) :
    V(H.induce C) = C := by
  rw [induce_vertexSet, Set.inter_eq_self_of_subset_right (H.subset_vertexSet_of_mem_components hC)]

/-- For every connected component `C ∈ H.components`, `H.induce C` is connected. -/
theorem isConnected_induce_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) : (H.induce C).IsConnected := by
  rw [isConnected_def, H.induce_vertexSet_of_mem_components hC]
  refine ⟨H.nonempty_of_mem_components hC, fun u hu v hv ↦ ?_⟩
  have hCu : H.componentOf u = C := H.componentOf_eq_of_mem_components hC hu
  obtain ⟨-, -, hrel⟩ := (vertReachable_def H u v).mp (mem_componentOf_iff.mp (hCu.symm ▸ hv))
  clear hv hCu
  have huI : u ∈ V(H.induce C) := (H.induce_vertexSet_of_mem_components hC).symm ▸ hu
  induction hrel with
  | refl => exact VertReachable.refl huI
  | @tail x y _ hadj ih =>
    obtain ⟨-, e, he, hx, hy⟩ := hadj
    have hxC : x ∈ C := H.induce_vertexSet_of_mem_components hC ▸ ih.mem_right
    have heC : e ⊆ C := H.componentOf_eq_of_mem_components hC hxC ▸
      H.subset_componentOf_of_mem_edgeSet he hx
    exact ih.trans (VertReachable.of_mem_edgeSet (mem_induce_edgeSet_iff.mpr ⟨he, heC⟩) hx hy)

private lemma eq_of_mem_components_of_mem {H : Hypergraph V} {C₁ C₂ : Set V}
    (hC₁ : C₁ ∈ H.components) (hC₂ : C₂ ∈ H.components) {x : V} (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) :
    C₁ = C₂ :=
  (H.componentOf_eq_of_mem_components hC₁ hx₁).symm.trans
    (H.componentOf_eq_of_mem_components hC₂ hx₂)

/-- When `H` has nonempty hyperedges, every `e ∈ E(H)` lies in a unique `C ∈ H.components`. -/
theorem existsUnique_mem_components_of_mem_edgeSet {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    {e : Set V} (he : e ∈ E(H)) : ∃! C, C ∈ H.components ∧ e ⊆ C := by
  obtain ⟨u, hue⟩ := (hasNonemptyEdges_def H).mp hne e he
  exact ⟨H.componentOf u, ⟨H.componentOf_mem_components (H.mem_vertexSet_of_mem_edgeSet he hue),
      H.subset_componentOf_of_mem_edgeSet he hue⟩,
    fun D ⟨hD, heD⟩ ↦ (H.componentOf_eq_of_mem_components hD (heD hue)).symm⟩

/-- **Additive order decomposition across connected components.** -/
theorem order_eq_sum_ncard_components {H : Hypergraph V} (hV : V(H).Finite) :
    H.order = ∑ C ∈ (H.finite_components hV).toFinset, C.ncard := by
  classical
  set K := (H.finite_components hV).toFinset
  have hVeq : hV.toFinset = K.biUnion (fun C ↦ (hV.inter_of_left C).toFinset) := by
    ext v; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, K, Set.mem_inter_iff]
    exact ⟨fun hv ↦ ⟨H.componentOf v, H.componentOf_mem_components hv, hv,
        H.mem_componentOf_self hv⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
  have hdisj : (K : Set (Set V)).PairwiseDisjoint (fun C ↦ (hV.inter_of_left C).toFinset) :=
    fun C₁ hC₁ C₂ hC₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne
      (H.eq_of_mem_components_of_mem ((H.finite_components hV).mem_toFinset.mp hC₁)
        ((H.finite_components hV).mem_toFinset.mp hC₂)
        ((hV.inter_of_left C₁).mem_toFinset.mp hv₁).2
        ((hV.inter_of_left C₂).mem_toFinset.mp hv₂).2)
  rw [order_def, Set.ncard_eq_toFinset_card _ hV, hVeq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun C hCK ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hV.inter_of_left C), Set.inter_eq_self_of_subset_right
      (H.subset_vertexSet_of_mem_components ((H.finite_components hV).mem_toFinset.mp hCK))]

/-- **Additive size decomposition across connected components.** -/
theorem size_eq_sum_induce_components {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    H.size = ∑ C ∈ (H.finite_components hV).toFinset, (H.induce C).size := by
  classical
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV; set K := (H.finite_components hV).toFinset
  have hEeq : hEfin.toFinset = K.biUnion (fun C ↦ hEfin.toFinset.filter (· ⊆ C)) := by
    ext e; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter, K]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
    obtain ⟨C, ⟨hC, heC⟩, -⟩ := H.existsUnique_mem_components_of_mem_edgeSet hne he
    exact ⟨C, hC, he, heC⟩
  have hdisj : (K : Set (Set V)).PairwiseDisjoint (fun C ↦ hEfin.toFinset.filter (· ⊆ C)) := by
    intro C₁ hC₁ C₂ hC₂ hneC; refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨heE, heC₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨u, hue⟩ := (hasNonemptyEdges_def H).mp hne e (hEfin.mem_toFinset.mp heE)
    exact hneC (H.eq_of_mem_components_of_mem ((H.finite_components hV).mem_toFinset.mp hC₁)
      ((H.finite_components hV).mem_toFinset.mp hC₂) (heC₁ hue) ((Finset.mem_filter.mp he₂).2 hue))
  rw [size_def, Set.ncard_eq_toFinset_card _ hEfin, hEeq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun C hCK ↦ ?_
  have hVC : V(H.induce C).Finite := by
    rw [H.induce_vertexSet_of_mem_components ((H.finite_components hV).mem_toFinset.mp hCK)]
    exact hV.subset (H.subset_vertexSet_of_mem_components
      ((H.finite_components hV).mem_toFinset.mp hCK))
  rw [size_def, Set.ncard_eq_toFinset_card _ ((H.induce C).finite_edgeSet_of_finite_vertexSet hVC)]
  congr 1; ext e; simp [mem_induce_edgeSet_iff]

private lemma apply_compOf_eq {H : Hypergraph V} {K : Finset (Set V)}
    {f : ∀ C : ↥K, V(H.induce C.val) → γ} {D C : ↥K} (hDC : D = C) (x : V)
    (hxD : x ∈ V(H.induce D.val)) (hxC : x ∈ V(H.induce C.val)) :
    f D ⟨x, hxD⟩ = f C ⟨x, hxC⟩ := by subst hDC; rfl

private noncomputable def listColoringComponentEquiv {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (L : V → Finset γ) :
    VertexListColoring H L ≃
      ∀ C : ↥(H.finite_components hV).toFinset, VertexListColoring (H.induce C.val) L := by
  classical
  let K := (H.finite_components hV).toFinset
  have hsub : ∀ {X : Set V} (u : V(H.induce X)), u.val ∈ V(H) := fun ⟨_, hu⟩ ↦ by
    rw [induce_vertexSet] at hu; exact hu.1
  let compOf (v : V(H)) : ↥K := ⟨H.componentOf v.val,
    (H.finite_components hV).mem_toFinset.mpr (H.componentOf_mem_components v.property)⟩
  have hmem_compOf : ∀ v : V(H), v.val ∈ V(H.induce (compOf v).val) := fun v ↦ by
    rw [induce_vertexSet]; exact ⟨v.property, H.mem_componentOf_self v.property⟩
  have hcompOf_eq : ∀ (v : V(H)) (C : ↥K), v.val ∈ V(H.induce C.val) → compOf v = C :=
      fun v C hvC ↦ by
    apply Subtype.ext; rw [induce_vertexSet] at hvC
    exact H.componentOf_eq_of_mem_components
        ((H.finite_components hV).mem_toFinset.mp C.property) hvC.2
  refine
    { toFun := fun c C ↦ ⟨fun u ↦ c.val ⟨u.val, hsub u⟩, ⟨fun u ↦ c.property.1 ⟨u.val, hsub u⟩,
        fun e he ↦ by
          obtain ⟨heH, heC⟩ := mem_induce_edgeSet_iff.mp he
          obtain ⟨u, v, hue, hve, hne'⟩ := c.property.2 e heH
          exact ⟨⟨u.val, by rw [induce_vertexSet]; exact ⟨u.property, heC hue⟩⟩,
            ⟨v.val, by rw [induce_vertexSet]; exact ⟨v.property, heC hve⟩⟩, hue, hve, hne'⟩⟩⟩
      invFun := fun g ↦ ⟨fun v ↦ (g (compOf v)).val ⟨v.val, hmem_compOf v⟩,
        ⟨fun v ↦ (g (compOf v)).property.1 ⟨v.val, hmem_compOf v⟩, fun e heH ↦ by
          obtain ⟨C₀, ⟨hC₀, heC₀⟩, -⟩ := H.existsUnique_mem_components_of_mem_edgeSet hne heH
          let C' : ↥K := ⟨C₀, (H.finite_components hV).mem_toFinset.mpr hC₀⟩
          obtain ⟨u, v, hue, hve, hne'⟩ :=
              (g C').property.2 e (mem_induce_edgeSet_iff.mpr ⟨heH, heC₀⟩)
          refine ⟨⟨u.val, hsub u⟩, ⟨v.val, hsub v⟩, hue, hve, fun heq ↦ hne' ?_⟩
          have h1 := apply_compOf_eq (f := fun D ↦ (g D).val)
            (hcompOf_eq ⟨u.val, hsub u⟩ C' u.property) u.val
                (hmem_compOf ⟨u.val, hsub u⟩) u.property
          have h2 := apply_compOf_eq (f := fun D ↦ (g D).val)
            (hcompOf_eq ⟨v.val, hsub v⟩ C' v.property) v.val
                (hmem_compOf ⟨v.val, hsub v⟩) v.property
          exact h1.symm.trans (heq.trans h2)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ funext fun C ↦ Subtype.ext <| funext fun u ↦
        apply_compOf_eq (f := fun D ↦ (g D).val)
          (hcompOf_eq ⟨u.val, hsub u⟩ C u.property) u.val (hmem_compOf ⟨u.val, hsub u⟩) u.property }

/-- **Connected-component product factorization of `listColoringCount`.** -/
theorem listColoringCount_eq_prod_components_induce {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (L : V → Finset γ) :
    H.listColoringCount L =
      ∏ C ∈ (H.finite_components hV).toFinset, (H.induce C).listColoringCount L := by
  classical
  rw [listColoringCount_def, Nat.card_congr (H.listColoringComponentEquiv hV hne L), Nat.card_pi,
    Finset.prod_coe_sort (H.finite_components hV).toFinset
      (fun C ↦ Nat.card (VertexListColoring (H.induce C) L))]
  exact Finset.prod_congr rfl fun C _ ↦ ((H.induce C).listColoringCount_def L).symm

/-- **Connected-component product factorization of `chromaticCount`.** -/
theorem chromaticCount_eq_prod_components_induce {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (k : ℕ) :
    H.chromaticCount k =
      ∏ C ∈ (H.finite_components hV).toFinset, (H.induce C).chromaticCount k := by
  rw [← H.listColoringCount_const_range k, H.listColoringCount_eq_prod_components_induce hV hne]
  exact Finset.prod_congr rfl fun C _ ↦ (H.induce C).listColoringCount_const_range k

/-- Componentwise-constant `k`-list assignments satisfy `listColoringCount = chromaticCount`. -/
theorem listColoringCount_eq_chromaticCount_of_forall_components {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) {k : ℕ} {L : V → Finset γ}
    (hL : H.IsKListAssignment k L) (hconst : ∀ C ∈ H.components, ∀ u ∈ C, ∀ v ∈ C, L u = L v) :
    H.listColoringCount L = H.chromaticCount k := by
  rw [H.listColoringCount_eq_prod_components_induce hV hne L,
    H.chromaticCount_eq_prod_components_induce hV hne k]
  refine Finset.prod_congr rfl fun C hCK ↦ ?_
  have hC : C ∈ H.components := (H.finite_components hV).mem_toFinset.mp hCK
  refine (H.induce C).listColoringCount_eq_chromaticCount_of_isConstantListAssignment
    (fun v hv ↦ hL v ((isSubhypergraph_iff.mp (H.isSubhypergraph_induce C)).1 hv)) ?_
  rw [isConstantListAssignment_def, H.induce_vertexSet_of_mem_components hC]; exact hconst C hC

end ComponentFactorizations

section NonVacuityWitnesses

/-- Erdős–Rubin–Taylor's `K_{2, 4}` `2`-uniform hypergraph on `Fin 6`. -/
def completeBipartiteTwoFour : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ a ∈ ({0, 1} : Set (Fin 6)), ∃ b ∈ ({2, 3, 4, 5} : Set (Fin 6)), e = {a, b}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.completeBipartiteTwoFour`. -/
lemma completeBipartiteTwoFour_def :
    completeBipartiteTwoFour =
      { vertexSet := Set.univ
        edgeSet := {e | ∃ a ∈ ({0, 1} : Set (Fin 6)),
          ∃ b ∈ ({2, 3, 4, 5} : Set (Fin 6)), e = {a, b}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `completeBipartiteTwoFour` is `Set.univ`. -/
@[simp] theorem completeBipartiteTwoFour_vertexSet : V(completeBipartiteTwoFour) = Set.univ := rfl

/-- Hyperedge characterization for `completeBipartiteTwoFour`. -/
theorem completeBipartiteTwoFour_edgeSet :
    E(completeBipartiteTwoFour) =
      {e | ∃ a ∈ ({0, 1} : Set (Fin 6)), ∃ b ∈ ({2, 3, 4, 5} : Set (Fin 6)), e = {a, b}} := rfl

/-- `completeBipartiteTwoFour` is `2`-uniform. -/
theorem isUniform_completeBipartiteTwoFour : completeBipartiteTwoFour.IsUniform 2 := by
  rw [isUniform_def, completeBipartiteTwoFour_edgeSet]; rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨Set.toFinite _, Set.ncard_pair
    (by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide)⟩

private lemma isProperColoring_bipartition {γ : Type*} {x y : γ} (hxy : x ≠ y) :
    completeBipartiteTwoFour.IsProperColoring (fun i : Fin 6 ↦ if i.val < 2 then x else y) := by
  rw [isProperColoring_def, completeBipartiteTwoFour_edgeSet]
  rintro _ ⟨a, ha, b, hb, rfl⟩; refine ⟨a, by simp, b, by simp, ?_⟩
  have ha2 : a.val < 2 := by rcases ha with rfl | rfl <;> decide
  have hb2 : ¬ b.val < 2 := by rcases hb with rfl | rfl | rfl | rfl <;> decide
  simp [ha2, hb2, hxy]

/-- `completeBipartiteTwoFour` is properly `2`-colorable (`0 < chromaticCount 2`). -/
theorem chromaticCount_two_completeBipartiteTwoFour_pos :
    0 < completeBipartiteTwoFour.chromaticCount 2 := by
  rw [completeBipartiteTwoFour.chromaticCount_eq_card_isProperColoring
    completeBipartiteTwoFour_vertexSet 2]
  exact Nat.card_pos_iff.mpr
    ⟨⟨⟨_, isProperColoring_bipartition (by decide : (0 : Fin 2) ≠ 1)⟩⟩, inferInstance⟩

private lemma ne_of_mem_pair_proper {V γ : Type*} {H : Hypergraph V} {c : V → γ}
    (hc : H.IsProperColoring c) {a b : V} (he : ({a, b} : Set V) ∈ E(H)) : c a ≠ c b := by
  obtain ⟨u, hu, v, hv, hne⟩ := (isProperColoring_def H c).mp hc {a, b} he
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (hne rfl).elim
  · exact hne
  · exact hne.symm
  · exact (hne rfl).elim

/-- `completeBipartiteTwoFour` (`K_{2, 4}`) is not `2`-choosable. -/
theorem not_isChoosable_two_completeBipartiteTwoFour :
    ¬ completeBipartiteTwoFour.IsChoosable 2 := by
  intro hc
  let L : Fin 6 → Finset ℕ
    | 0 => {0, 1} | 1 => {2, 3} | 2 => {0, 2} | 3 => {0, 3} | 4 => {1, 2} | 5 => {1, 3}
  obtain ⟨c, hmem, hprop⟩ := hc L (fun v _ ↦ by fin_cases v <;> decide)
  have hbad (j : Fin 6) (hj : j ∈ ({2, 3, 4, 5} : Set (Fin 6))) (hm : c j = c 0 ∨ c j = c 1) :
      False := hm.elim
    (fun h ↦ ne_of_mem_pair_proper hprop ⟨0, by simp, j, hj, rfl⟩ h.symm)
    (fun h ↦ ne_of_mem_pair_proper hprop ⟨1, by simp, j, hj, rfl⟩ h.symm)
  rcases (by simpa [L] using hmem 0 trivial : c 0 = 0 ∨ c 0 = 1) with h0 | h0 <;>
    rcases (by simpa [L] using hmem 1 trivial : c 1 = 2 ∨ c 1 = 3) with h1 | h1
  · exact hbad 2 (by simp) (by simpa [L, h0, h1] using hmem 2 trivial)
  · exact hbad 3 (by simp) (by simpa [L, h0, h1] using hmem 3 trivial)
  · exact hbad 4 (by simp) (by simpa [L, h0, h1] using hmem 4 trivial)
  · exact hbad 5 (by simp) (by simpa [L, h0, h1] using hmem 5 trivial)

/-- `completeBipartiteTwoFour.listChromFunc 2 = 0`. -/
theorem listChromFunc_two_completeBipartiteTwoFour :
    completeBipartiteTwoFour.listChromFunc 2 = 0 := by
  by_contra hne; exact not_isChoosable_two_completeBipartiteTwoFour
    ((completeBipartiteTwoFour.isChoosable_iff_listChromFunc_pos (Set.toFinite _)).mpr
      (Nat.pos_of_ne_zero hne))

/-- `completeBipartiteTwoFour` (`K_{2, 4}`) is `3`-choosable. -/
theorem isChoosable_three_completeBipartiteTwoFour :
    completeBipartiteTwoFour.IsChoosable 3 := by
  classical
  intro L hL
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hL 0 trivial]; decide)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hL 1 trivial]; decide)
  have hne : ∀ j : Fin 6, (L j \ {a, b}).Nonempty := fun j ↦ Finset.card_pos.mp <| by
    have hcard_ab : #({a, b} : Finset ℕ) ≤ 2 := (Finset.card_insert_le a {b}).trans (by simp)
    have hsdiff := Finset.le_card_sdiff ({a, b} : Finset ℕ) (L j)
    have hLj := hL j trivial; omega
  let c : Fin 6 → ℕ := fun i ↦ if i = 0 then a else if i = 1 then b else (hne i).choose
  refine ⟨c, fun i _ ↦ ?_, ?_⟩
  · dsimp only [c]; split_ifs with h0 h1
    · exact h0 ▸ ha
    · exact h1 ▸ hb
    · exact (Finset.mem_sdiff.mp (hne i).choose_spec).1
  · rw [isProperColoring_def, completeBipartiteTwoFour_edgeSet]; rintro _ ⟨x, hx, y, hy, rfl⟩
    have hy0 : y ≠ 0 := by rcases hy with rfl | rfl | rfl | rfl <;> decide
    have hy1 : y ≠ 1 := by rcases hy with rfl | rfl | rfl | rfl <;> decide
    have hcy : c y ∈ L y \ {a, b} := by
      dsimp only [c]; rw [ite_eq_right hy0, ite_eq_right hy1]; exact (hne y).choose_spec
    have hcy_ne : c y ≠ a ∧ c y ≠ b := by simpa using (Finset.mem_sdiff.mp hcy).2
    refine ⟨x, by simp, y, by simp, ?_⟩; rcases hx with rfl | rfl
    · exact hcy_ne.1.symm
    · dsimp only [c]; rw [ite_eq_right (by decide : (1 : Fin 6) ≠ 0)]; exact hcy_ne.2.symm

/-- The list chromatic number of `completeBipartiteTwoFour` (`K_{2, 4}`) is `3`. -/
theorem listChromaticNumber_completeBipartiteTwoFour :
    completeBipartiteTwoFour.listChromaticNumber = 3 := by
  have hle : completeBipartiteTwoFour.listChromaticNumber ≤ (3 : ℕ) :=
    isChoosable_three_completeBipartiteTwoFour.listChromaticNumber_le
  have hnle : ¬ completeBipartiteTwoFour.listChromaticNumber ≤ (2 : ℕ) := fun h2 ↦
    not_isChoosable_two_completeBipartiteTwoFour (listChromaticNumber_le_iff_isChoosable.mp h2)
  rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hle) with ⟨m, hm⟩
  rw [← hm] at hle hnle ⊢
  have hm3 := Nat.cast_le.mp hle; have hm2 : ¬ m ≤ 2 := fun h ↦ hnle (Nat.cast_le.mpr h)
  exact congrArg Nat.cast (by omega : m = 3)

/-- **Erdős–Rubin–Taylor `2`-uniform separation witness on `Fin 6`.** -/
theorem exists_chromaticCount_pos_not_isChoosable_two :
    ∃ H : Hypergraph (Fin 6), H.IsUniform 2 ∧ 0 < H.chromaticCount 2 ∧ ¬ H.IsChoosable 2 ∧
      H.listChromFunc 2 = 0 ∧ H.IsChoosable 3 ∧ H.listChromaticNumber = 3 :=
  ⟨completeBipartiteTwoFour, isUniform_completeBipartiteTwoFour,
    chromaticCount_two_completeBipartiteTwoFour_pos, not_isChoosable_two_completeBipartiteTwoFour,
    listChromFunc_two_completeBipartiteTwoFour, isChoosable_three_completeBipartiteTwoFour,
    listChromaticNumber_completeBipartiteTwoFour⟩

/-- Positive and negative `[Nontrivial]` witnesses on `Fin 6` for list assignments and colorings. -/
theorem exists_listAssignment_and_listColoring_witnesses :
    ∃ (H : Hypergraph (Fin 6)) (L₁ L₂ : Fin 6 → Finset ℕ) (c₁ c₂ : Fin 6 → ℕ),
      H.IsUniform 2 ∧ H.IsKListAssignment 2 L₁ ∧ ¬ H.IsKListAssignment 2 L₂ ∧
        H.IsConstantListAssignment L₁ ∧ ¬ H.IsConstantListAssignment L₂ ∧
        H.IsListColoring L₁ c₁ ∧ ¬ H.IsListColoring L₁ c₂ := by
  let H := completeBipartiteTwoFour
  let L₁ : Fin 6 → Finset ℕ := fun _ ↦ Finset.range 2
  let L₂ : Fin 6 → Finset ℕ := fun i ↦ if i = 0 then {0} else {0, 1}
  let c₁ : Fin 6 → ℕ := fun i ↦ if i.val < 2 then 0 else 1
  refine ⟨H, L₁, L₂, c₁, fun _ ↦ 0, isUniform_completeBipartiteTwoFour,
    H.isKListAssignment_const_range 2, fun hL₂ ↦ by have h0 := hL₂ 0 trivial; simp [L₂] at h0,
    H.isConstantListAssignment_const _, ?_, ?_, fun h ↦
      ne_of_mem_pair_proper h.2 (a := 0) (b := 2) ⟨0, by simp, 2, by simp, rfl⟩ rfl⟩
  · intro hconst
    have hmem : (1 : ℕ) ∈ L₂ 0 := (hconst 0 trivial 1 trivial).symm ▸ (by simp [L₂] : 1 ∈ L₂ 1)
    simp [L₂] at hmem
  · exact ⟨fun i _ ↦ by dsimp only [c₁, L₁]; split_ifs <;> decide,
      isProperColoring_bipartition (by decide : (0 : ℕ) ≠ 1)⟩

end NonVacuityWitnesses

end Hypergraph
