module

public import PaperLib.Combinatorics.EdgeColoring.Factorization

/-!
# Parity Factors, Strong Parity Properties, and Deleted-Vertex Components

This module develops graph parity factors on `SimpleGraph V`: $(g, f)$-factors, $(g, f)$-parity
factors, $(0, h)$-parity factors, the strong parity property, the $k$-strong parity property, and
deleted-vertex component counts including $h$-odd components.

## Main declarations

- `SimpleGraph.IsGFFactor`, `SimpleGraph.HasGFFactor`, `SimpleGraph.IsGFParityFactor`,
  `SimpleGraph.HasGFParityFactor`, `SimpleGraph.IsZeroHParityFactor`,
  `SimpleGraph.HasZeroHParityFactor`: degree-bounded and parity-constrained spanning subgraphs,
  with `degree` characterizations under `SimpleGraph.LocallyFinite`, monotonicity, isomorphism
  invariance (`SimpleGraph.Iso.hasGFFactor_iff`, `SimpleGraph.Iso.hasGFParityFactor_iff`,
  `SimpleGraph.Iso.hasZeroHParityFactor_iff`), and bridges to `1`-factors and perfect matchings
  (`SimpleGraph.hasGFParityFactor_const_one_one_iff_exists_isOneFactor`,
  `SimpleGraph.hasGFParityFactor_const_one_one_iff_exists_isPerfectMatching`).
- `SimpleGraph.IsStrongParitySubgraph`, `SimpleGraph.HasStrongParityProperty`,
  `SimpleGraph.IsKStrongParitySubgraph`, `SimpleGraph.HasKStrongParityProperty`: strong parity
  and $k$-strong parity subgraphs and properties, arithmetic characterization
  (`SimpleGraph.le_and_modEq_zero_iff_exists_add_two_mul`,
  `SimpleGraph.isKStrongParitySubgraph_iff_exists_add_two_mul`), equivalence at `k = 2`
  (`SimpleGraph.isStrongParitySubgraph_iff_isKStrongParitySubgraph_two`,
  `SimpleGraph.hasStrongParityProperty_iff_hasKStrongParityProperty_two`), `Finset`
  characterizations under `Finite V`, monotonicity, isomorphism invariance, and minimum-degree
  lower bounds (`SimpleGraph.HasKStrongParityProperty.le_ncard_neighborSet`,
  `SimpleGraph.HasKStrongParityProperty.le_degree`,
  `SimpleGraph.HasKStrongParityProperty.le_minDegree`).
- `SimpleGraph.componentsCard`, `SimpleGraph.induceComplIsoDeleteVertsTop`,
  `SimpleGraph.componentsCard_eq_natCard_deleteVerts`, `SimpleGraph.card_add_componentsCard_le`,
  `SimpleGraph.Iso.componentsCard_preimage`: component counts after vertex deletion.
- `SimpleGraph.compHSum`, `SimpleGraph.oddHComponents`, `SimpleGraph.oddHComponentsCard`,
  `SimpleGraph.oddHComponentsCard_le_componentsCard`: vertex-weight sums and $h$-odd components
  of deleted-vertex subgraphs on finite vertex types.
- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 2` and `Fin 4`.
-/

@[expose] public section

namespace SimpleGraph

section Helpers

variable {V W : Type*}

private theorem map_le_of_le_iso {G : SimpleGraph V} {G' : SimpleGraph W} {F : SimpleGraph V}
    (hFG : F ≤ G) (e : G ≃g G') : F.map e.toEquiv.toEmbedding ≤ G' := by
  intro x y hxy
  obtain ⟨u, v, huv, rfl, rfl⟩ := (F.map_adj e.toEquiv.toEmbedding x y).mp hxy
  exact e.map_adj_iff.mpr (hFG huv)

private theorem ncard_neighborSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (F : SimpleGraph V) (e : G ≃g G') (w : W) :
    ((F.map e.toEquiv.toEmbedding).neighborSet w).ncard = (F.neighborSet (e.symm w)).ncard := by
  have hw : w = e.toEquiv.toEmbedding (e.symm w) := (e.apply_symm_apply w).symm
  conv_lhs => rw [hw]
  rw [F.neighborSet_map e.toEquiv.toEmbedding (e.symm w),
    Set.ncard_image_of_injective _ e.toEquiv.toEmbedding.injective]

end Helpers

section ParityFactors

variable {V W : Type*}

/-- A spanning subgraph `F` of `G` is a **`(g, f)`-factor** of `G` if `F ≤ G` and every vertex `v`
satisfies `g v ≤ (F.neighborSet v).ncard ≤ f v`. -/
def IsGFFactor (F : SimpleGraph V) (g f : V → ℕ) (G : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v, g v ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ f v

theorem isGFFactor_def (F : SimpleGraph V) (g f : V → ℕ) (G : SimpleGraph V) :
    F.IsGFFactor g f G =
      (F ≤ G ∧ ∀ v, g v ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ f v) := rfl

@[simp, grind =]
theorem isGFFactor_iff {F G : SimpleGraph V} {g f : V → ℕ} :
    F.IsGFFactor g f G ↔
      F ≤ G ∧ ∀ v, g v ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ f v := Iff.rfl

/-- Degree characterization of `SimpleGraph.IsGFFactor` for a locally finite subgraph `F`. -/
theorem isGFFactor_iff_degree {F G : SimpleGraph V} {g f : V → ℕ} [F.LocallyFinite] :
    F.IsGFFactor g f G ↔ F ≤ G ∧ ∀ v, g v ≤ F.degree v ∧ F.degree v ≤ f v := by
  simp_rw [isGFFactor_iff, F.ncard_neighborSet]

theorem IsGFFactor.le {F G : SimpleGraph V} {g f : V → ℕ} (h : F.IsGFFactor g f G) : F ≤ G := h.1

theorem IsGFFactor.le_ncard_neighborSet {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFFactor g f G) (v : V) : g v ≤ (F.neighborSet v).ncard := (h.2 v).1

theorem IsGFFactor.ncard_neighborSet_le {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFFactor g f G) (v : V) : (F.neighborSet v).ncard ≤ f v := (h.2 v).2

/-- Monotonicity of `SimpleGraph.IsGFFactor` in the ambient graph. -/
theorem IsGFFactor.mono {F G G' : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFFactor g f G) (hGG' : G ≤ G') : F.IsGFFactor g f G' := ⟨h.le.trans hGG', h.2⟩

/-- Transporting a `(g, f)`-factor along a graph isomorphism `e : G ≃g G'`. -/
theorem IsGFFactor.congr {F G : SimpleGraph V} {G' : SimpleGraph W} {g f : V → ℕ}
    (h : F.IsGFFactor g f G) (e : G ≃g G') :
    (F.map e.toEquiv.toEmbedding).IsGFFactor (g ∘ e.symm) (f ∘ e.symm) G' := by
  refine ⟨map_le_of_le_iso h.le e, fun w ↦ ?_⟩
  rw [ncard_neighborSet_map_iso F e w]
  exact h.2 (e.symm w)

/-- A graph `G` **has a `(g, f)`-factor** if there exists a spanning subgraph `F` satisfying
`F.IsGFFactor g f G`. -/
def HasGFFactor (G : SimpleGraph V) (g f : V → ℕ) : Prop :=
  ∃ F : SimpleGraph V, F.IsGFFactor g f G

theorem hasGFFactor_def (G : SimpleGraph V) (g f : V → ℕ) :
    G.HasGFFactor g f = ∃ F : SimpleGraph V, F.IsGFFactor g f G := rfl

@[simp, grind =]
theorem hasGFFactor_iff {G : SimpleGraph V} {g f : V → ℕ} :
    G.HasGFFactor g f ↔ ∃ F : SimpleGraph V, F.IsGFFactor g f G := Iff.rfl

/-- Monotonicity of `SimpleGraph.HasGFFactor` in the ambient graph. -/
theorem HasGFFactor.mono {G G' : SimpleGraph V} {g f : V → ℕ}
    (h : G.HasGFFactor g f) (hGG' : G ≤ G') : G'.HasGFFactor g f :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono hGG'⟩

/-- Graph isomorphisms preserve and reflect the existence of a `(g, f)`-factor. -/
theorem Iso.hasGFFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {g f : V → ℕ} :
    G.HasGFFactor g f ↔ G'.HasGFFactor (g ∘ e.symm) (f ∘ e.symm) := by
  constructor
  · rintro ⟨F, hF⟩; exact ⟨_, hF.congr e⟩
  · rintro ⟨F', hF'⟩
    refine ⟨F'.map e.symm.toEquiv.toEmbedding, ?_⟩
    simpa [Function.comp_def] using hF'.congr e.symm

/-- A spanning subgraph `F` of `G` is a **`(g, f)`-parity factor** of `G` if `F ≤ G` and every
vertex `v` satisfies `g v ≤ (F.neighborSet v).ncard ≤ f v`, `(F.neighborSet v).ncard ≡ g v [MOD 2]`,
and `g v ≡ f v [MOD 2]`. -/
def IsGFParityFactor (F : SimpleGraph V) (g f : V → ℕ) (G : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v, g v ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ f v ∧
    (F.neighborSet v).ncard ≡ g v [MOD 2] ∧ g v ≡ f v [MOD 2]

theorem isGFParityFactor_def (F : SimpleGraph V) (g f : V → ℕ) (G : SimpleGraph V) :
    F.IsGFParityFactor g f G = (F ≤ G ∧ ∀ v, g v ≤ (F.neighborSet v).ncard ∧
      (F.neighborSet v).ncard ≤ f v ∧ (F.neighborSet v).ncard ≡ g v [MOD 2] ∧
      g v ≡ f v [MOD 2]) := rfl

@[simp, grind =]
theorem isGFParityFactor_iff {F G : SimpleGraph V} {g f : V → ℕ} :
    F.IsGFParityFactor g f G ↔ F ≤ G ∧ ∀ v, g v ≤ (F.neighborSet v).ncard ∧
      (F.neighborSet v).ncard ≤ f v ∧ (F.neighborSet v).ncard ≡ g v [MOD 2] ∧
      g v ≡ f v [MOD 2] := Iff.rfl

/-- Degree characterization of `SimpleGraph.IsGFParityFactor` for a locally finite subgraph `F`. -/
theorem isGFParityFactor_iff_degree {F G : SimpleGraph V} {g f : V → ℕ} [F.LocallyFinite] :
    F.IsGFParityFactor g f G ↔ F ≤ G ∧ ∀ v, g v ≤ F.degree v ∧ F.degree v ≤ f v ∧
      F.degree v ≡ g v [MOD 2] ∧ g v ≡ f v [MOD 2] := by
  simp_rw [isGFParityFactor_iff, F.ncard_neighborSet]

theorem IsGFParityFactor.le {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) : F ≤ G := h.1

theorem IsGFParityFactor.le_ncard_neighborSet {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) (v : V) : g v ≤ (F.neighborSet v).ncard := (h.2 v).1

theorem IsGFParityFactor.ncard_neighborSet_le {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) (v : V) : (F.neighborSet v).ncard ≤ f v := (h.2 v).2.1

theorem IsGFParityFactor.ncard_neighborSet_modEq_two {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) (v : V) : (F.neighborSet v).ncard ≡ g v [MOD 2] := (h.2 v).2.2.1

theorem IsGFParityFactor.bounds_modEq_two {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) (v : V) : g v ≡ f v [MOD 2] := (h.2 v).2.2.2

/-- Every `(g, f)`-parity factor is in particular a `(g, f)`-factor. -/
theorem IsGFParityFactor.isGFFactor {F G : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) : F.IsGFFactor g f G :=
  ⟨h.le, fun v ↦ ⟨h.le_ncard_neighborSet v, h.ncard_neighborSet_le v⟩⟩

/-- Monotonicity of `SimpleGraph.IsGFParityFactor` in the ambient graph. -/
theorem IsGFParityFactor.mono {F G G' : SimpleGraph V} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) (hGG' : G ≤ G') : F.IsGFParityFactor g f G' :=
  ⟨h.le.trans hGG', h.2⟩

/-- Transporting a `(g, f)`-parity factor along a graph isomorphism `e : G ≃g G'`. -/
theorem IsGFParityFactor.congr {F G : SimpleGraph V} {G' : SimpleGraph W} {g f : V → ℕ}
    (h : F.IsGFParityFactor g f G) (e : G ≃g G') :
    (F.map e.toEquiv.toEmbedding).IsGFParityFactor (g ∘ e.symm) (f ∘ e.symm) G' := by
  refine ⟨map_le_of_le_iso h.le e, fun w ↦ ?_⟩
  rw [ncard_neighborSet_map_iso F e w]
  exact h.2 (e.symm w)

/-- A graph `G` **has a `(g, f)`-parity factor** if there exists a spanning subgraph `F`
satisfying `F.IsGFParityFactor g f G`. -/
def HasGFParityFactor (G : SimpleGraph V) (g f : V → ℕ) : Prop :=
  ∃ F : SimpleGraph V, F.IsGFParityFactor g f G

theorem hasGFParityFactor_def (G : SimpleGraph V) (g f : V → ℕ) :
    G.HasGFParityFactor g f = ∃ F : SimpleGraph V, F.IsGFParityFactor g f G := rfl

@[simp, grind =]
theorem hasGFParityFactor_iff {G : SimpleGraph V} {g f : V → ℕ} :
    G.HasGFParityFactor g f ↔ ∃ F : SimpleGraph V, F.IsGFParityFactor g f G := Iff.rfl

/-- A graph with a `(g, f)`-parity factor has a `(g, f)`-factor. -/
theorem HasGFParityFactor.hasGFFactor {G : SimpleGraph V} {g f : V → ℕ}
    (h : G.HasGFParityFactor g f) : G.HasGFFactor g f :=
  let ⟨F, hF⟩ := h; ⟨F, hF.isGFFactor⟩

/-- Monotonicity of `SimpleGraph.HasGFParityFactor` in the ambient graph. -/
theorem HasGFParityFactor.mono {G G' : SimpleGraph V} {g f : V → ℕ}
    (h : G.HasGFParityFactor g f) (hGG' : G ≤ G') : G'.HasGFParityFactor g f :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono hGG'⟩

/-- Graph isomorphisms preserve and reflect the existence of a `(g, f)`-parity factor. -/
theorem Iso.hasGFParityFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {g f : V → ℕ} :
    G.HasGFParityFactor g f ↔ G'.HasGFParityFactor (g ∘ e.symm) (f ∘ e.symm) := by
  constructor
  · rintro ⟨F, hF⟩; exact ⟨_, hF.congr e⟩
  · rintro ⟨F', hF'⟩
    refine ⟨F'.map e.symm.toEquiv.toEmbedding, ?_⟩
    simpa [Function.comp_def] using hF'.congr e.symm

/-- A spanning subgraph `J` of `G` is a **`(0, h)`-parity factor** of `G` if `J ≤ G` and every
vertex `v` satisfies `(J.neighborSet v).ncard ≤ h v` and `(J.neighborSet v).ncard ≡ h v [MOD 2]`.
Unlike `IsGFParityFactor (fun _ ↦ 0) h`, `h v` is permitted to be odd. -/
def IsZeroHParityFactor (J : SimpleGraph V) (h : V → ℕ) (G : SimpleGraph V) : Prop :=
  J ≤ G ∧ ∀ v, (J.neighborSet v).ncard ≤ h v ∧ (J.neighborSet v).ncard ≡ h v [MOD 2]

theorem isZeroHParityFactor_def (J : SimpleGraph V) (h : V → ℕ) (G : SimpleGraph V) :
    J.IsZeroHParityFactor h G =
      (J ≤ G ∧ ∀ v, (J.neighborSet v).ncard ≤ h v ∧ (J.neighborSet v).ncard ≡ h v [MOD 2]) := rfl

@[simp, grind =]
theorem isZeroHParityFactor_iff {J G : SimpleGraph V} {h : V → ℕ} :
    J.IsZeroHParityFactor h G ↔
      J ≤ G ∧ ∀ v, (J.neighborSet v).ncard ≤ h v ∧ (J.neighborSet v).ncard ≡ h v [MOD 2] := Iff.rfl

/-- Degree characterization of `SimpleGraph.IsZeroHParityFactor` for a locally finite subgraph
`J`. -/
theorem isZeroHParityFactor_iff_degree {J G : SimpleGraph V} {h : V → ℕ} [J.LocallyFinite] :
    J.IsZeroHParityFactor h G ↔ J ≤ G ∧ ∀ v, J.degree v ≤ h v ∧ J.degree v ≡ h v [MOD 2] := by
  simp_rw [isZeroHParityFactor_iff, J.ncard_neighborSet]

theorem IsZeroHParityFactor.le {J G : SimpleGraph V} {h : V → ℕ}
    (hJ : J.IsZeroHParityFactor h G) : J ≤ G := hJ.1

theorem IsZeroHParityFactor.ncard_neighborSet_le {J G : SimpleGraph V} {h : V → ℕ}
    (hJ : J.IsZeroHParityFactor h G) (v : V) : (J.neighborSet v).ncard ≤ h v := (hJ.2 v).1

theorem IsZeroHParityFactor.ncard_neighborSet_modEq_two {J G : SimpleGraph V} {h : V → ℕ}
    (hJ : J.IsZeroHParityFactor h G) (v : V) : (J.neighborSet v).ncard ≡ h v [MOD 2] := (hJ.2 v).2

/-- Every `(0, h)`-parity factor is a `(0, h)`-factor. -/
theorem IsZeroHParityFactor.isGFFactor {J G : SimpleGraph V} {h : V → ℕ}
    (hJ : J.IsZeroHParityFactor h G) : J.IsGFFactor (fun _ ↦ 0) h G :=
  ⟨hJ.le, fun v ↦ ⟨Nat.zero_le _, hJ.ncard_neighborSet_le v⟩⟩

/-- Monotonicity of `SimpleGraph.IsZeroHParityFactor` in the ambient graph. -/
theorem IsZeroHParityFactor.mono {J G G' : SimpleGraph V} {h : V → ℕ}
    (hJ : J.IsZeroHParityFactor h G) (hGG' : G ≤ G') : J.IsZeroHParityFactor h G' :=
  ⟨hJ.le.trans hGG', hJ.2⟩

/-- Transporting a `(0, h)`-parity factor along a graph isomorphism `e : G ≃g G'`. -/
theorem IsZeroHParityFactor.congr {J G : SimpleGraph V} {G' : SimpleGraph W} {h : V → ℕ}
    (hJ : J.IsZeroHParityFactor h G) (e : G ≃g G') :
    (J.map e.toEquiv.toEmbedding).IsZeroHParityFactor (h ∘ e.symm) G' := by
  refine ⟨map_le_of_le_iso hJ.le e, fun w ↦ ?_⟩
  rw [ncard_neighborSet_map_iso J e w]
  exact hJ.2 (e.symm w)

/-- A graph `G` **has a `(0, h)`-parity factor** if there exists a spanning subgraph `J`
satisfying `J.IsZeroHParityFactor h G`. -/
def HasZeroHParityFactor (G : SimpleGraph V) (h : V → ℕ) : Prop :=
  ∃ J : SimpleGraph V, J.IsZeroHParityFactor h G

theorem hasZeroHParityFactor_def (G : SimpleGraph V) (h : V → ℕ) :
    G.HasZeroHParityFactor h = ∃ J : SimpleGraph V, J.IsZeroHParityFactor h G := rfl

@[simp, grind =]
theorem hasZeroHParityFactor_iff {G : SimpleGraph V} {h : V → ℕ} :
    G.HasZeroHParityFactor h ↔ ∃ J : SimpleGraph V, J.IsZeroHParityFactor h G := Iff.rfl

/-- A graph with a `(0, h)`-parity factor has a `(0, h)`-factor. -/
theorem HasZeroHParityFactor.hasGFFactor {G : SimpleGraph V} {h : V → ℕ}
    (hG : G.HasZeroHParityFactor h) : G.HasGFFactor (fun _ ↦ 0) h :=
  let ⟨J, hJ⟩ := hG; ⟨J, hJ.isGFFactor⟩

/-- Monotonicity of `SimpleGraph.HasZeroHParityFactor` in the ambient graph. -/
theorem HasZeroHParityFactor.mono {G G' : SimpleGraph V} {h : V → ℕ}
    (hG : G.HasZeroHParityFactor h) (hGG' : G ≤ G') : G'.HasZeroHParityFactor h :=
  let ⟨J, hJ⟩ := hG; ⟨J, hJ.mono hGG'⟩

/-- Graph isomorphisms preserve and reflect the existence of a `(0, h)`-parity factor. -/
theorem Iso.hasZeroHParityFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {h : V → ℕ} : G.HasZeroHParityFactor h ↔ G'.HasZeroHParityFactor (h ∘ e.symm) := by
  constructor
  · rintro ⟨J, hJ⟩; exact ⟨_, hJ.congr e⟩
  · rintro ⟨J', hJ'⟩
    refine ⟨J'.map e.symm.toEquiv.toEmbedding, ?_⟩
    simpa [Function.comp_def] using hJ'.congr e.symm

/-- A `(1, 1)`-parity factor of `G` is equivalent to a `1`-factor (`SimpleGraph.IsKFactor G F 1`).
-/
theorem isGFParityFactor_const_one_one_iff_isKFactor_one {F G : SimpleGraph V} :
    F.IsGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) G ↔ G.IsKFactor F 1 := by
  rw [isGFParityFactor_iff, isKFactor_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  constructor
  · rintro ⟨h1, h2, -, -⟩
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (le_antisymm h2 h1)
    simp [hw]
  · intro henc
    obtain ⟨w, hw⟩ := Set.encard_eq_one.mp henc
    simp [hw, Nat.ModEq.refl]

/-- A graph `G` has a `(1, 1)`-parity factor if and only if it admits a `1`-factor involution. -/
theorem hasGFParityFactor_const_one_one_iff_exists_isOneFactor {G : SimpleGraph V} :
    G.HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) ↔ ∃ μ : V → V, G.IsOneFactor μ := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨μ, hμ, -⟩ := isKFactor_one_iff_exists_isOneFactor.mp
      (isGFParityFactor_const_one_one_iff_isKFactor_one.mp hF)
    exact ⟨μ, hμ⟩
  · rintro ⟨μ, hμ⟩
    exact ⟨hμ.toSimpleGraph,
      isGFParityFactor_const_one_one_iff_isKFactor_one.mpr hμ.isKFactor_toSimpleGraph⟩

/-- A graph `G` has a `(1, 1)`-parity factor if and only if it has a `Subgraph` perfect
matching. -/
theorem hasGFParityFactor_const_one_one_iff_exists_isPerfectMatching {G : SimpleGraph V} :
    G.HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching :=
  hasGFParityFactor_const_one_one_iff_exists_isOneFactor.trans
    exists_isOneFactor_iff_exists_isPerfectMatching

end ParityFactors

section StrongParity

variable {V W : Type*}

/-- A spanning subgraph `F` of `G` is a **strong parity subgraph** for `X : Set V` if `F ≤ G`,
every vertex has neighbor-set cardinality at least `1` in `F`, every `u ∈ X` has odd degree
`(F.neighborSet u).ncard ≡ 1 [MOD 2]`, and every `v ∉ X` has even degree
`(F.neighborSet v).ncard ≡ 0 [MOD 2]`. -/
def IsStrongParitySubgraph (F : SimpleGraph V) (X : Set V) (G : SimpleGraph V) : Prop :=
  F ≤ G ∧ (∀ w, 1 ≤ (F.neighborSet w).ncard) ∧
    (∀ u ∈ X, (F.neighborSet u).ncard ≡ 1 [MOD 2]) ∧
    (∀ v, v ∉ X → (F.neighborSet v).ncard ≡ 0 [MOD 2])

theorem isStrongParitySubgraph_def (F : SimpleGraph V) (X : Set V) (G : SimpleGraph V) :
    F.IsStrongParitySubgraph X G = (F ≤ G ∧ (∀ w, 1 ≤ (F.neighborSet w).ncard) ∧
      (∀ u ∈ X, (F.neighborSet u).ncard ≡ 1 [MOD 2]) ∧
      (∀ v, v ∉ X → (F.neighborSet v).ncard ≡ 0 [MOD 2])) := rfl

@[simp, grind =]
theorem isStrongParitySubgraph_iff {F G : SimpleGraph V} {X : Set V} :
    F.IsStrongParitySubgraph X G ↔ F ≤ G ∧ (∀ w, 1 ≤ (F.neighborSet w).ncard) ∧
      (∀ u ∈ X, (F.neighborSet u).ncard ≡ 1 [MOD 2]) ∧
      (∀ v, v ∉ X → (F.neighborSet v).ncard ≡ 0 [MOD 2]) := Iff.rfl

/-- Degree characterization of `SimpleGraph.IsStrongParitySubgraph` for a locally finite
subgraph `F`. -/
theorem isStrongParitySubgraph_iff_degree {F G : SimpleGraph V} {X : Set V} [F.LocallyFinite] :
    F.IsStrongParitySubgraph X G ↔ F ≤ G ∧ (∀ w, 1 ≤ F.degree w) ∧
      (∀ u ∈ X, F.degree u ≡ 1 [MOD 2]) ∧ (∀ v, v ∉ X → F.degree v ≡ 0 [MOD 2]) := by
  simp_rw [isStrongParitySubgraph_iff, F.ncard_neighborSet]

theorem IsStrongParitySubgraph.le {F G : SimpleGraph V} {X : Set V}
    (h : F.IsStrongParitySubgraph X G) : F ≤ G := h.1

theorem IsStrongParitySubgraph.one_le_ncard_neighborSet {F G : SimpleGraph V} {X : Set V}
    (h : F.IsStrongParitySubgraph X G) (w : V) : 1 ≤ (F.neighborSet w).ncard := h.2.1 w

theorem IsStrongParitySubgraph.ncard_neighborSet_modEq_one {F G : SimpleGraph V} {X : Set V}
    (h : F.IsStrongParitySubgraph X G) {u : V} (hu : u ∈ X) :
    (F.neighborSet u).ncard ≡ 1 [MOD 2] := h.2.2.1 u hu

theorem IsStrongParitySubgraph.ncard_neighborSet_modEq_zero {F G : SimpleGraph V} {X : Set V}
    (h : F.IsStrongParitySubgraph X G) {v : V} (hv : v ∉ X) :
    (F.neighborSet v).ncard ≡ 0 [MOD 2] := h.2.2.2 v hv

/-- Monotonicity of `SimpleGraph.IsStrongParitySubgraph` in the ambient graph. -/
theorem IsStrongParitySubgraph.mono {F G G' : SimpleGraph V} {X : Set V}
    (h : F.IsStrongParitySubgraph X G) (hGG' : G ≤ G') : F.IsStrongParitySubgraph X G' :=
  ⟨h.le.trans hGG', h.2⟩

/-- Transporting a strong parity subgraph along a graph isomorphism `e : G ≃g G'`. -/
theorem IsStrongParitySubgraph.congr {F G : SimpleGraph V} {G' : SimpleGraph W} {X : Set V}
    (h : F.IsStrongParitySubgraph X G) (e : G ≃g G') :
    (F.map e.toEquiv.toEmbedding).IsStrongParitySubgraph (e '' X) G' := by
  refine ⟨map_le_of_le_iso h.le e, fun w ↦ ?_, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [ncard_neighborSet_map_iso F e w]; exact h.one_le_ncard_neighborSet (e.symm w)
  · rw [ncard_neighborSet_map_iso F e u]; obtain ⟨x, hx, rfl⟩ := hu
    simpa using h.ncard_neighborSet_modEq_one hx
  · rw [ncard_neighborSet_map_iso F e v]
    exact h.ncard_neighborSet_modEq_zero fun hx ↦ hv ⟨e.symm v, hx, e.apply_symm_apply v⟩

/-- A graph `G` has the **strong parity property** if every vertex subset `X : Set V` of even
cardinality admits a strong parity subgraph of `G`. -/
def HasStrongParityProperty (G : SimpleGraph V) : Prop :=
  ∀ X : Set V, Even X.ncard → ∃ F : SimpleGraph V, F.IsStrongParitySubgraph X G

theorem hasStrongParityProperty_def (G : SimpleGraph V) :
    G.HasStrongParityProperty =
      ∀ X : Set V, Even X.ncard → ∃ F : SimpleGraph V, F.IsStrongParitySubgraph X G := rfl

@[simp, grind =]
theorem hasStrongParityProperty_iff {G : SimpleGraph V} :
    G.HasStrongParityProperty ↔
      ∀ X : Set V, Even X.ncard → ∃ F : SimpleGraph V, F.IsStrongParitySubgraph X G := Iff.rfl

/-- A spanning subgraph `F` of `G` is a **`k`-strong parity subgraph** for `X : Set V` if `F ≤ G`,
every `u ∈ X` satisfies `(F.neighborSet u).ncard ≡ 1 [MOD 2]`, and every `v ∉ X` satisfies
`k ≤ (F.neighborSet v).ncard` and `(F.neighborSet v).ncard ≡ 0 [MOD 2]`. -/
def IsKStrongParitySubgraph (F : SimpleGraph V) (k : ℕ) (X : Set V) (G : SimpleGraph V) : Prop :=
  F ≤ G ∧ (∀ u ∈ X, (F.neighborSet u).ncard ≡ 1 [MOD 2]) ∧
    (∀ v, v ∉ X → k ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≡ 0 [MOD 2])

theorem isKStrongParitySubgraph_def (F : SimpleGraph V) (k : ℕ) (X : Set V) (G : SimpleGraph V) :
    F.IsKStrongParitySubgraph k X G = (F ≤ G ∧ (∀ u ∈ X, (F.neighborSet u).ncard ≡ 1 [MOD 2]) ∧
      (∀ v, v ∉ X → k ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≡ 0 [MOD 2])) := rfl

@[simp, grind =]
theorem isKStrongParitySubgraph_iff {F G : SimpleGraph V} {k : ℕ} {X : Set V} :
    F.IsKStrongParitySubgraph k X G ↔ F ≤ G ∧ (∀ u ∈ X, (F.neighborSet u).ncard ≡ 1 [MOD 2]) ∧
      (∀ v, v ∉ X → k ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≡ 0 [MOD 2]) := Iff.rfl

/-- Degree characterization of `SimpleGraph.IsKStrongParitySubgraph` for a locally finite
subgraph `F`. -/
theorem isKStrongParitySubgraph_iff_degree {F G : SimpleGraph V} {k : ℕ} {X : Set V}
    [F.LocallyFinite] :
    F.IsKStrongParitySubgraph k X G ↔ F ≤ G ∧ (∀ u ∈ X, F.degree u ≡ 1 [MOD 2]) ∧
      (∀ v, v ∉ X → k ≤ F.degree v ∧ F.degree v ≡ 0 [MOD 2]) := by
  simp_rw [isKStrongParitySubgraph_iff, F.ncard_neighborSet]

theorem IsKStrongParitySubgraph.le {F G : SimpleGraph V} {k : ℕ} {X : Set V}
    (h : F.IsKStrongParitySubgraph k X G) : F ≤ G := h.1

theorem IsKStrongParitySubgraph.ncard_neighborSet_modEq_one {F G : SimpleGraph V} {k : ℕ}
    {X : Set V} (h : F.IsKStrongParitySubgraph k X G) {u : V} (hu : u ∈ X) :
    (F.neighborSet u).ncard ≡ 1 [MOD 2] := h.2.1 u hu

theorem IsKStrongParitySubgraph.le_ncard_neighborSet {F G : SimpleGraph V} {k : ℕ} {X : Set V}
    (h : F.IsKStrongParitySubgraph k X G) {v : V} (hv : v ∉ X) :
    k ≤ (F.neighborSet v).ncard := (h.2.2 v hv).1

theorem IsKStrongParitySubgraph.ncard_neighborSet_modEq_zero {F G : SimpleGraph V} {k : ℕ}
    {X : Set V} (h : F.IsKStrongParitySubgraph k X G) {v : V} (hv : v ∉ X) :
    (F.neighborSet v).ncard ≡ 0 [MOD 2] := (h.2.2 v hv).2

/-- Monotonicity of `SimpleGraph.IsKStrongParitySubgraph` in the ambient graph. -/
theorem IsKStrongParitySubgraph.mono {F G G' : SimpleGraph V} {k : ℕ} {X : Set V}
    (h : F.IsKStrongParitySubgraph k X G) (hGG' : G ≤ G') : F.IsKStrongParitySubgraph k X G' :=
  ⟨h.le.trans hGG', h.2⟩

/-- Antitonicity of `SimpleGraph.IsKStrongParitySubgraph` in the lower bound `k`. -/
theorem IsKStrongParitySubgraph.mono_k {F G : SimpleGraph V} {k k' : ℕ} {X : Set V}
    (h : F.IsKStrongParitySubgraph k X G) (hkk' : k' ≤ k) : F.IsKStrongParitySubgraph k' X G :=
  ⟨h.le, h.2.1, fun _ hv ↦ ⟨hkk'.trans (h.le_ncard_neighborSet hv),
    h.ncard_neighborSet_modEq_zero hv⟩⟩

/-- Transporting a `k`-strong parity subgraph along a graph isomorphism `e : G ≃g G'`. -/
theorem IsKStrongParitySubgraph.congr {F G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ}
    {X : Set V} (h : F.IsKStrongParitySubgraph k X G) (e : G ≃g G') :
    (F.map e.toEquiv.toEmbedding).IsKStrongParitySubgraph k (e '' X) G' := by
  refine ⟨map_le_of_le_iso h.le e, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [ncard_neighborSet_map_iso F e u]; obtain ⟨x, hx, rfl⟩ := hu
    simpa using h.ncard_neighborSet_modEq_one hx
  · rw [ncard_neighborSet_map_iso F e v]
    exact h.2.2 (e.symm v) fun hx ↦ hv ⟨e.symm v, hx, e.apply_symm_apply v⟩

/-- A graph `G` has the **`k`-strong parity property** if every vertex subset `X : Set V` of even
cardinality admits a `k`-strong parity subgraph of `G`. -/
def HasKStrongParityProperty (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ X : Set V, Even X.ncard → ∃ F : SimpleGraph V, F.IsKStrongParitySubgraph k X G

theorem hasKStrongParityProperty_def (G : SimpleGraph V) (k : ℕ) :
    G.HasKStrongParityProperty k =
      ∀ X : Set V, Even X.ncard → ∃ F : SimpleGraph V, F.IsKStrongParitySubgraph k X G := rfl

@[simp, grind =]
theorem hasKStrongParityProperty_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasKStrongParityProperty k ↔
      ∀ X : Set V, Even X.ncard → ∃ F : SimpleGraph V, F.IsKStrongParitySubgraph k X G := Iff.rfl

/-- For an even integer `k`, a natural number `n` is even and at least `k` if and only if
`n = k + 2 * m` for some `m : ℕ`. -/
theorem le_and_modEq_zero_iff_exists_add_two_mul {k n : ℕ} (hk : Even k) :
    k ≤ n ∧ n ≡ 0 [MOD 2] ↔ ∃ m : ℕ, n = k + 2 * m := by
  obtain ⟨r, rfl⟩ := hk
  constructor
  · intro ⟨hle, hmod⟩
    rw [Nat.ModEq, Nat.zero_mod] at hmod
    exact ⟨(n - (r + r)) / 2, by omega⟩
  · rintro ⟨m, rfl⟩
    exact ⟨by omega, by rw [Nat.ModEq, Nat.zero_mod]; omega⟩

/-- For even `k`, a spanning subgraph `F` is a `k`-strong parity subgraph for `X` if and only if
`F ≤ G`, every `u ∈ X` has degree `1 + 2 * m`, and every `v ∉ X` has degree `k + 2 * m`. -/
theorem isKStrongParitySubgraph_iff_exists_add_two_mul {F G : SimpleGraph V} {k : ℕ} {X : Set V}
    (hk : Even k) :
    F.IsKStrongParitySubgraph k X G ↔
      F ≤ G ∧ (∀ u ∈ X, ∃ m : ℕ, (F.neighborSet u).ncard = 1 + 2 * m) ∧
        (∀ v, v ∉ X → ∃ m : ℕ, (F.neighborSet v).ncard = k + 2 * m) := by
  rw [isKStrongParitySubgraph_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun u _ ↦ ?_
    constructor
    · intro hmod; rw [Nat.ModEq] at hmod; exact ⟨(F.neighborSet u).ncard / 2, by omega⟩
    · rintro ⟨m, hm⟩; rw [hm, Nat.ModEq]; omega
  · refine forall₂_congr fun _ _ ↦ le_and_modEq_zero_iff_exists_add_two_mul hk

/-- Being a strong parity subgraph is equivalent to being a `2`-strong parity subgraph. -/
theorem isStrongParitySubgraph_iff_isKStrongParitySubgraph_two {F G : SimpleGraph V} {X : Set V} :
    F.IsStrongParitySubgraph X G ↔ F.IsKStrongParitySubgraph 2 X G := by
  rw [isStrongParitySubgraph_iff, isKStrongParitySubgraph_iff]
  constructor
  · intro ⟨hFG, hpos, hodd, heven⟩
    refine ⟨hFG, hodd, fun v hv ↦ ⟨?_, heven v hv⟩⟩
    have h1 := hpos v; have h0 := heven v hv; rw [Nat.ModEq, Nat.zero_mod] at h0; omega
  · intro ⟨hFG, hodd, heven⟩
    refine ⟨hFG, fun w ↦ ?_, hodd, fun v hv ↦ (heven v hv).2⟩
    by_cases hw : w ∈ X
    · have h1 := hodd w hw; rw [Nat.ModEq] at h1; omega
    · exact le_trans (by decide : 1 ≤ 2) (heven w hw).1

/-- The strong parity property is equivalent to the `2`-strong parity property. -/
theorem hasStrongParityProperty_iff_hasKStrongParityProperty_two {G : SimpleGraph V} :
    G.HasStrongParityProperty ↔ G.HasKStrongParityProperty 2 := by
  simp_rw [hasStrongParityProperty_iff, hasKStrongParityProperty_iff,
    isStrongParitySubgraph_iff_isKStrongParitySubgraph_two]

/-- Monotonicity of `SimpleGraph.HasKStrongParityProperty` in the ambient graph. -/
theorem HasKStrongParityProperty.mono {G G' : SimpleGraph V} {k : ℕ}
    (h : G.HasKStrongParityProperty k) (hGG' : G ≤ G') : G'.HasKStrongParityProperty k :=
  fun X hX ↦ let ⟨F, hF⟩ := h X hX; ⟨F, hF.mono hGG'⟩

/-- Antitonicity of `SimpleGraph.HasKStrongParityProperty` in the lower bound `k`. -/
theorem HasKStrongParityProperty.mono_k {G : SimpleGraph V} {k k' : ℕ}
    (h : G.HasKStrongParityProperty k) (hkk' : k' ≤ k) : G.HasKStrongParityProperty k' :=
  fun X hX ↦ let ⟨F, hF⟩ := h X hX; ⟨F, hF.mono_k hkk'⟩

/-- Monotonicity of `SimpleGraph.HasStrongParityProperty` in the ambient graph. -/
theorem HasStrongParityProperty.mono {G G' : SimpleGraph V}
    (h : G.HasStrongParityProperty) (hGG' : G ≤ G') : G'.HasStrongParityProperty :=
  hasStrongParityProperty_iff_hasKStrongParityProperty_two.mpr
    ((hasStrongParityProperty_iff_hasKStrongParityProperty_two.mp h).mono hGG')

private theorem HasKStrongParityProperty.congr {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ}
    (hG : G.HasKStrongParityProperty k) (e : G ≃g G') : G'.HasKStrongParityProperty k := by
  intro X' hX'
  have himg : e '' (e ⁻¹' X') = X' := Set.image_preimage_eq X' e.surjective
  have hcard : (e ⁻¹' X').ncard = X'.ncard := by
    rw [← Set.ncard_image_of_injective (e ⁻¹' X') e.injective, himg]
  obtain ⟨F, hF⟩ := hG (e ⁻¹' X') (hcard ▸ hX')
  exact ⟨_, himg ▸ hF.congr e⟩

/-- Graph isomorphisms preserve and reflect the `k`-strong parity property. -/
theorem Iso.hasKStrongParityProperty_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {k : ℕ} : G.HasKStrongParityProperty k ↔ G'.HasKStrongParityProperty k :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Graph isomorphisms preserve and reflect the strong parity property. -/
theorem Iso.hasStrongParityProperty_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.HasStrongParityProperty ↔ G'.HasStrongParityProperty := by
  simp_rw [hasStrongParityProperty_iff_hasKStrongParityProperty_two]
  exact e.hasKStrongParityProperty_iff

/-- On a finite vertex type, `G.HasKStrongParityProperty k` is equivalent to quantifying over
even-cardinality `Finset V` subsets. -/
theorem hasKStrongParityProperty_iff_forall_finset [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.HasKStrongParityProperty k ↔
      ∀ X : Finset V, Even X.card →
        ∃ F : SimpleGraph V, F.IsKStrongParitySubgraph k (X : Set V) G := by
  constructor
  · intro hG X hX
    exact hG (X : Set V) (by simpa [Set.ncard_coe_finset] using hX)
  · intro hG X hX
    have hfin : X.Finite := Set.toFinite X
    have hcard : hfin.toFinset.card = X.ncard := (Set.ncard_eq_toFinset_card X hfin).symm
    simpa [Set.Finite.coe_toFinset] using hG hfin.toFinset (hcard ▸ hX)

/-- On a finite vertex type, `G.HasStrongParityProperty` is equivalent to quantifying over
even-cardinality `Finset V` subsets. -/
theorem hasStrongParityProperty_iff_forall_finset [Finite V] {G : SimpleGraph V} :
    G.HasStrongParityProperty ↔
      ∀ X : Finset V, Even X.card →
        ∃ F : SimpleGraph V, F.IsStrongParitySubgraph (X : Set V) G := by
  simp_rw [hasStrongParityProperty_iff_hasKStrongParityProperty_two,
    isStrongParitySubgraph_iff_isKStrongParitySubgraph_two]
  exact hasKStrongParityProperty_iff_forall_finset

/-- In a finite graph with the `k`-strong parity property, every vertex has neighbor-set
cardinality at least `k`. -/
theorem HasKStrongParityProperty.le_ncard_neighborSet [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasKStrongParityProperty k) (v : V) : k ≤ (G.neighborSet v).ncard := by
  obtain ⟨F, hF⟩ := hG ∅ (by simp)
  exact (hF.le_ncard_neighborSet (Set.notMem_empty v)).trans
    (Set.ncard_le_ncard (neighborSet_mono hF.le v) (Set.toFinite _))

/-- In a finite locally finite graph with the `k`-strong parity property, every vertex has degree
at least `k`. -/
theorem HasKStrongParityProperty.le_degree [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : G.HasKStrongParityProperty k) (v : V) : k ≤ G.degree v := by
  simpa [G.ncard_neighborSet] using hG.le_ncard_neighborSet v

/-- A nonempty finite graph with the `k`-strong parity property has minimum degree at least `k`. -/
theorem HasKStrongParityProperty.le_minDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {k : ℕ} (hG : G.HasKStrongParityProperty k) : k ≤ G.minDegree :=
  G.le_minDegree_of_forall_le_degree k fun v ↦ hG.le_degree v

end StrongParity

section DeletedComponents

variable {V W : Type*}

/-- The number of connected components of `G` after deleting the vertex set `S`, defined as
`Nat.card (G.induce Sᶜ).ConnectedComponent`. -/
noncomputable def componentsCard (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

theorem componentsCard_def (G : SimpleGraph V) (S : Set V) :
    G.componentsCard S = Nat.card (G.induce Sᶜ).ConnectedComponent := rfl

/-- When `(G.induce Sᶜ).ConnectedComponent` carries a `Fintype` instance, `G.componentsCard S`
equals its `Fintype.card`. -/
theorem componentsCard_eq_fintypeCard (G : SimpleGraph V) (S : Set V)
    [Fintype (G.induce Sᶜ).ConnectedComponent] :
    G.componentsCard S = Fintype.card (G.induce Sᶜ).ConnectedComponent :=
  Nat.card_eq_fintype_card

/-- Canonical graph isomorphism between `G.induce Sᶜ` and the graph underlying
`(⊤ : G.Subgraph).deleteVerts S`. -/
def induceComplIsoDeleteVertsTop (G : SimpleGraph V) (S : Set V) :
    G.induce Sᶜ ≃g ((⊤ : G.Subgraph).deleteVerts S).coe where
  toFun := fun ⟨v, hv⟩ ↦ ⟨v, ⟨Set.mem_univ v, hv⟩⟩
  invFun := fun ⟨v, hv⟩ ↦ ⟨v, hv.2⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    intro u v
    change ((⊤ : G.Subgraph).deleteVerts S).Adj u.val v.val ↔ G.Adj u.val v.val
    rw [Subgraph.deleteVerts_adj]
    exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨Set.mem_univ _, u.property, Set.mem_univ _,
        v.property, h⟩⟩

@[simp, grind =]
theorem induceComplIsoDeleteVertsTop_apply (G : SimpleGraph V) (S : Set V) (v : (Sᶜ : Set V)) :
    G.induceComplIsoDeleteVertsTop S v = ⟨v.val, ⟨Set.mem_univ v.val, v.property⟩⟩ := rfl

@[simp, grind =]
theorem induceComplIsoDeleteVertsTop_symm_apply (G : SimpleGraph V) (S : Set V)
    (v : ((⊤ : G.Subgraph).deleteVerts S).verts) :
    (G.induceComplIsoDeleteVertsTop S).symm v = ⟨v.val, v.property.2⟩ := rfl

/-- `G.componentsCard S` agrees with the component count of `((⊤ : G.Subgraph).deleteVerts S).coe`.
-/
theorem componentsCard_eq_natCard_deleteVerts (G : SimpleGraph V) (S : Set V) :
    G.componentsCard S = Nat.card ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent :=
  Nat.card_congr (G.induceComplIsoDeleteVertsTop S).connectedComponentEquiv

/-- Deleting all vertices leaves `0` connected components. -/
@[simp]
theorem componentsCard_univ (G : SimpleGraph V) : G.componentsCard Set.univ = 0 := by
  have : IsEmpty (G.induce (Set.univ : Set V)ᶜ).ConnectedComponent :=
    ⟨fun C ↦ C.inductionOn fun v ↦ v.property (Set.mem_univ v.val)⟩
  rw [componentsCard_def]
  exact Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty _›)

/-- Deleting no vertices from a connected graph leaves exactly `1` connected component. -/
theorem componentsCard_empty_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    G.componentsCard ∅ = 1 := by
  rw [componentsCard_def, Set.compl_empty,
    Nat.card_congr G.induceUnivIso.connectedComponentEquiv]
  have hsub : Subsingleton G.ConnectedComponent :=
    ⟨fun C D ↦ C.ind fun u ↦ D.ind fun v ↦ ConnectedComponent.sound (hG.preconnected u v)⟩
  have : Unique G.ConnectedComponent :=
    { default := G.connectedComponentMk hG.nonempty.some
      uniq := fun C ↦ hsub.elim C _ }
  exact Nat.card_unique

/-- On a finite vertex type, deleting a proper vertex subset leaves at least one connected
component. -/
theorem componentsCard_pos_of_ne_univ [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : S ≠ Set.univ) : 0 < G.componentsCard S := by
  have hne : (Sᶜ : Set V).Nonempty := Set.nonempty_compl.mpr hS
  have : Nonempty (G.induce Sᶜ).ConnectedComponent :=
    ⟨(G.induce Sᶜ).connectedComponentMk ⟨hne.some, hne.some_mem⟩⟩
  have : Finite (G.induce Sᶜ).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  exact Nat.card_pos

/-- For any vertex finset `S` of a finite graph `G`, the number of deleted vertices plus the
number of remaining connected components is at most `Fintype.card V`. -/
theorem card_add_componentsCard_le [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S.card + G.componentsCard (S : Set V) ≤ Fintype.card V := by
  classical
  have hcomp : G.componentsCard (S : Set V) ≤ Nat.card ((S : Set V)ᶜ : Set V) :=
    Nat.card_le_card_of_surjective (G.induce (S : Set V)ᶜ).connectedComponentMk Quot.mk_surjective
  have hcompl : Nat.card ((S : Set V)ᶜ : Set V) = Sᶜ.card := by
    rw [← Finset.coe_compl, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  calc
    S.card + G.componentsCard (S : Set V) ≤ S.card + Sᶜ.card := by omega
    _ = Fintype.card V := Finset.card_add_card_compl S

/-- Graph isomorphisms preserve deleted-vertex component counts via preimage. -/
theorem Iso.componentsCard_preimage {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (S : Set W) : G.componentsCard (e ⁻¹' S) = G'.componentsCard S := by
  let iso : G.induce (e ⁻¹' S)ᶜ ≃g G'.induce Sᶜ :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa using hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := fun {u v} ↦ e.map_adj_iff }
  exact Nat.card_congr iso.connectedComponentEquiv

section OddHComponents

variable [Fintype V]

/-- The sum of vertex weights `h : V → ℕ` over the vertices of a connected component `C` of
`((⊤ : G.Subgraph).deleteVerts S).coe`. -/
noncomputable def compHSum (G : SimpleGraph V) (h : V → ℕ) {S : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent) : ℕ := by
  classical exact ∑ v ∈ C.supp.toFinset, h v.val

/-- Expansion of `SimpleGraph.compHSum` for any `Fintype` instance on `C.supp`. -/
theorem compHSum_eq_sum (G : SimpleGraph V) (h : V → ℕ) {S : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent) [Fintype C.supp] :
    G.compHSum h C = ∑ v ∈ C.supp.toFinset, h v.val := by
  classical
  unfold compHSum
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp

/-- The weight sum of any connected component under the identically zero weight function is `0`. -/
@[simp]
theorem compHSum_zero (G : SimpleGraph V) {S : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent) :
    G.compHSum (fun _ ↦ 0) C = 0 := by
  classical
  simp [compHSum]

/-- The set of connected components of `((⊤ : G.Subgraph).deleteVerts S).coe` whose total
`h`-weight is odd. -/
def oddHComponents (G : SimpleGraph V) (h : V → ℕ) (S : Set V) :
    Set ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent :=
  {C | Odd (G.compHSum h C)}

theorem oddHComponents_def (G : SimpleGraph V) (h : V → ℕ) (S : Set V) :
    G.oddHComponents h S = {C | Odd (G.compHSum h C)} := rfl

@[simp, grind =]
theorem mem_oddHComponents_iff (G : SimpleGraph V) (h : V → ℕ) (S : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent) :
    C ∈ G.oddHComponents h S ↔ Odd (G.compHSum h C) := Iff.rfl

/-- The number of `h`-odd connected components of `G` after deleting `S`. -/
noncomputable def oddHComponentsCard (G : SimpleGraph V) (h : V → ℕ) (S : Set V) : ℕ :=
  (G.oddHComponents h S).ncard

theorem oddHComponentsCard_def (G : SimpleGraph V) (h : V → ℕ) (S : Set V) :
    G.oddHComponentsCard h S = (G.oddHComponents h S).ncard := rfl

/-- The number of `h`-odd components after deleting `S` is at most the total number of
components after deleting `S`. -/
theorem oddHComponentsCard_le_componentsCard (G : SimpleGraph V) (h : V → ℕ) (S : Set V) :
    G.oddHComponentsCard h S ≤ G.componentsCard S := by
  have : Finite ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  rw [oddHComponentsCard_def, componentsCard_eq_natCard_deleteVerts, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Deleting all vertices leaves `0` `h`-odd components. -/
@[simp]
theorem oddHComponentsCard_univ (G : SimpleGraph V) (h : V → ℕ) :
    G.oddHComponentsCard h Set.univ = 0 :=
  Nat.eq_zero_of_le_zero ((G.oddHComponentsCard_le_componentsCard h Set.univ).trans_eq
    G.componentsCard_univ)

/-- With identically zero vertex weights, there are no `h`-odd components. -/
@[simp]
theorem oddHComponentsCard_zero (G : SimpleGraph V) (S : Set V) :
    G.oddHComponentsCard (fun _ ↦ 0) S = 0 := by
  have hempty : G.oddHComponents (fun _ ↦ 0) S = ∅ := by
    ext C; simp
  rw [oddHComponentsCard_def, hempty, Set.ncard_empty]

end OddHComponents

end DeletedComponents

section Witnesses

/-- Positive witness: `K₂` has a `(1, 1)`-parity factor. -/
theorem hasGFParityFactor_const_one_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [hasGFParityFactor_const_one_one_iff_exists_isOneFactor]
  refine ⟨fun i ↦ i + 1, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> decide

/-- Negative witness: the edgeless graph on `Fin 2` has no `(1, 1)`-parity factor. -/
theorem not_hasGFParityFactor_const_one_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) := by
  rintro ⟨F, hF⟩
  have h1 := hF.le_ncard_neighborSet 0
  rw [le_bot_iff.mp hF.le] at h1
  simp at h1

/-- Positive witness: the edgeless graph on `Fin 2` is a `(0, 0)`-parity factor of `K₂`. -/
theorem isZeroHParityFactor_zero_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsZeroHParityFactor (fun _ ↦ 0) (⊤ : SimpleGraph (Fin 2)) :=
  ⟨bot_le, fun _ ↦ by simp [Nat.ModEq.refl]⟩

/-- Negative witness: `K₂` is not a `(0, 0)`-parity factor of itself. -/
theorem not_isZeroHParityFactor_zero_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsZeroHParityFactor (fun _ ↦ 0) (⊤ : SimpleGraph (Fin 2)) := by
  intro h
  have hle := h.ncard_neighborSet_le 0
  have hpos : 0 < ((⊤ : SimpleGraph (Fin 2)).neighborSet 0).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, by decide⟩
  omega

/-- Positive witness: `K₄` has the `2`-strong parity property. -/
theorem hasKStrongParityProperty_two_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).HasKStrongParityProperty 2 := by
  intro X hX
  have hle : X.ncard ≤ 4 :=
    (Set.ncard_le_ncard (Set.subset_univ X)).trans_eq (by simp)
  obtain ⟨r, hr⟩ := hX
  have hcases : X.ncard = 0 ∨ X.ncard = 2 ∨ X.ncard = 4 := by omega
  rcases hcases with h0 | h24
  · have hXempty : X = ∅ := (Set.ncard_eq_zero (Set.toFinite X)).mp h0
    subst hXempty
    let C4 : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ (i.val + j.val) % 2 = 1
        symm.symm := fun i j h ↦ by omega
        loopless.irrefl := fun i h ↦ by omega }
    refine ⟨C4, le_top, fun _ hu ↦ hu.elim, fun v _ ↦ ?_⟩
    have hdeg : (C4.neighborSet v).ncard = 2 := by
      have hset : C4.neighborSet v = if v.val % 2 = 0 then {1, 3} else {0, 2} := by
        ext w; fin_cases v <;> fin_cases w <;> simp [C4]
      rw [hset]; split_ifs <;> simp
    rw [hdeg]
    exact ⟨le_rfl, by decide⟩
  · let F : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ u ≠ v ∧ (u ∈ X ∨ v ∈ X)
        symm.symm := fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩
        loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }
    refine ⟨F, le_top, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hns : F.neighborSet u = ({u} : Set (Fin 4))ᶜ := by
        ext w; simp [F, hu, ne_comm]
      have hcard : (F.neighborSet u).ncard = 3 := by
        rw [hns]
        have htot := Set.ncard_add_ncard_compl ({u} : Set (Fin 4))
        rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at htot
        omega
      rw [hcard]; decide
    · have hns : F.neighborSet v = X := by
        ext w
        exact ⟨fun h ↦ h.2.resolve_left hv, fun hw ↦ ⟨fun heq ↦ hv (heq ▸ hw), Or.inr hw⟩⟩
      rw [hns]
      rcases h24 with h2 | h4
      · rw [h2]; exact ⟨le_rfl, by decide⟩
      · exfalso
        have huniv : X = Set.univ :=
          Set.eq_of_subset_of_ncard_le (Set.subset_univ X) (by simp [h4])
        exact hv (huniv ▸ Set.mem_univ v)

/-- Positive witness: `K₄` has the strong parity property. -/
theorem hasStrongParityProperty_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).HasStrongParityProperty :=
  hasStrongParityProperty_iff_hasKStrongParityProperty_two.mpr
    hasKStrongParityProperty_two_top_fin_four

/-- Negative witness: the edgeless graph on `Fin 4` does not have the `2`-strong parity property.
-/
theorem not_hasKStrongParityProperty_two_bot_fin_four :
    ¬ (⊥ : SimpleGraph (Fin 4)).HasKStrongParityProperty 2 := by
  intro h; have h2 := h.le_ncard_neighborSet 0; simp at h2

/-- Negative witness: the edgeless graph on `Fin 4` does not have the strong parity property. -/
theorem not_hasStrongParityProperty_bot_fin_four :
    ¬ (⊥ : SimpleGraph (Fin 4)).HasStrongParityProperty :=
  mt hasStrongParityProperty_iff_hasKStrongParityProperty_two.mp
    not_hasKStrongParityProperty_two_bot_fin_four

end Witnesses

end SimpleGraph
