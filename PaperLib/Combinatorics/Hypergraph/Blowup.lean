module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran

/-!
# Uniform Hypergraph Blow-Ups, Subhypergraph Copies, and Erdős's Partite Zero-Jump Theorem

Vertex blow-up constructions, unlabelled subhypergraph copy counting, `r`-partite uniform
hypergraphs, Erdős's 1964 zero-density characterization and `[0, r! / r ^ r)` jump theorem,
homomorphism-extremal densities, and the single-hypergraph Turán density spectrum over
`TauCeti.UniformHypergraph`:

1. **Uniform vertex blow-ups (`uniformBlowup`)**: `t`-clone blow-up `F.uniformBlowup t` on
   `U × Fin t`, exact edge count `#F.edges * t ^ r`, projection homomorphism
   `isHom_fst_uniformBlowup`, canonical embedding `embeds_uniformBlowup_of_pos` (`1 ≤ t`), and
   desingularization of homomorphisms `F → H` into embeddings into
   `H.uniformBlowup (Fintype.card U)` (`embeds_uniformBlowup_of_isHom`).
2. **Single-vertex blow-ups (`blowupVertexProj`, `blowupVertex`)**: `m`-clone blow-up of a single
   vertex `v : U` on `{u : U // u ≠ v} ⊕ Fin m`, `m = 1` isomorphism `blowupVertexOneIso`, clone
   monotonicity `blowupVertex_embeds_mono`, and the star-of-homomorphisms embedding characterization
   `embeds_blowupVertex_iff` (`1 ≤ m`).
3. **Unlabelled subhypergraph copies (`restrictSubhypergraph`, `copiesIn`)**: edge-subset subtype
   restriction `restrictSubhypergraph`, the finite set `F.copiesIn H` of unlabelled copies `(S, E')`
   of `F` in `H`, equivalence `(F.copiesIn H).Nonempty ↔ F.Embeds H`, and the two-sided counting
   sandwich `#(F.copiesIn H) ≤ F.injHomCount H ≤ (Fintype.card U).factorial * #(F.copiesIn H)`.
4. **`r`-partite uniform hypergraphs and Erdős's 1964 zero-jump theorem**: `IsPartite`,
   `balancedPartite`, `singleTuranDensity_eq_zero_of_isPartite` (across `r = 0`, `r = 1`, and
   `2 ≤ r`), `factorial_div_pow_le_singleTuranDensity_of_not_isPartite`,
   `singleTuranDensity_eq_zero_iff_isPartite`, and `not_mem_Ioo_zero_jump_singleTuranDensity`.
5. **Homomorphism-freeness, finite quotient family, and Turán density spectrum**: `IsHomFree`,
   `homQuotientFamily`, `finite_homQuotientFamily`, `isFree_homQuotientFamily_iff_isHomFree`,
   `homTuranNumber`, `homTuranDensity`, and `turanDensitySpectrum`.
6. **Non-vacuity and hypothesis-sharpness witnesses**: `isPartite_complete_three_fin3`,
   `not_isPartite_complete_three_fin4`, `singleTuranDensity_uniformBlowup_zero_ne`, and
   `not_embeds_blowupVertex_zero_witness`.

## Main declarations

- `TauCeti.UniformHypergraph.uniformBlowup`, `card_edges_uniformBlowup`,
  `isHom_fst_uniformBlowup`, `embeds_uniformBlowup_of_pos`, `embeds_uniformBlowup_of_isHom`
- `TauCeti.UniformHypergraph.blowupVertexProj`, `blowupVertex`, `blowupVertexOneIso`,
  `blowupVertex_embeds_mono`, `exists_of_embeds_blowupVertex`, `embeds_blowupVertex_iff`
- `TauCeti.UniformHypergraph.restrictSubhypergraph`, `copiesIn`, `copiesIn_nonempty_iff_embeds`,
  `card_copiesIn_le_injHomCount`, `injHomCount_le_factorial_mul_card_copiesIn`
- `TauCeti.UniformHypergraph.IsPartite`, `balancedPartite`, `card_edges_balancedPartite_mul`,
  `singleTuranDensity_eq_zero_of_isPartite`,
  `factorial_div_pow_le_singleTuranDensity_of_not_isPartite`,
  `singleTuranDensity_eq_zero_iff_isPartite`, `not_mem_Ioo_zero_jump_singleTuranDensity`
- `TauCeti.UniformHypergraph.IsHomFree`, `homQuotientFamily`, `mem_homQuotientFamily_iff_le`,
  `finite_homQuotientFamily`, `isFree_homQuotientFamily_iff_isHomFree`, `homTuranNumber`,
  `homTuranDensity`, `turanDensitySpectrum`, `zero_mem_turanDensitySpectrum`
- `TauCeti.UniformHypergraph.isPartite_complete_three_fin3`,
  `not_isPartite_complete_three_fin4`, `singleTuranDensity_uniformBlowup_zero_ne`,
  `not_embeds_blowupVertex_zero_witness`

## References

* David Conlon, Bjarne Schülke, *Hypergraphs accumulate*, arXiv:2405.08239 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Auxiliary composition lemmas -/

private lemma embeds_trans {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩; rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma isIso_embeds {r : ℕ} {U V W : Type*} [DecidableEq W]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} {H : UniformHypergraph r W}
    (hiso : F₁.IsIso F₂) (hemb : F₂.Embeds H) : F₁.Embeds H := by
  classical
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact embeds_trans φ.isInducedEmbed.isEmbed.embeds hemb

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {S f : Finset V} (hfS : f ⊆ S) :
    (f.subtype (· ∈ S)).image Subtype.val = f := by
  ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfS hx, hx⟩⟩

/-! ### 1. Uniform vertex blow-ups -/

section UniformBlowup

/-- The **uniform `t`-blow-up** of an `r`-uniform hypergraph `F` on a finite vertex type `U`,
replacing each vertex `u : U` by `t` clones `(u, i)` (`i : Fin t`) and retaining all `r`-element
subsets whose first-coordinate projection belongs to `F.edges`. -/
def uniformBlowup {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (t : ℕ) : UniformHypergraph r (U × Fin t) where
  edges := (univ : Finset (U × Fin t)).powersetCard r |>.filter
    fun e ↦ e.image Prod.fst ∈ F.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `F.uniformBlowup t`. -/
lemma uniformBlowup_def {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (t : ℕ) :
    F.uniformBlowup t =
      ⟨(univ : Finset (U × Fin t)).powersetCard r |>.filter
        fun e ↦ e.image Prod.fst ∈ F.edges,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for hyperedges of `F.uniformBlowup t`. -/
@[simp, grind =] lemma mem_edges_uniformBlowup_iff {r t : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] {F : UniformHypergraph r U} {e : Finset (U × Fin t)} :
    e ∈ (F.uniformBlowup t).edges ↔ #e = r ∧ e.image Prod.fst ∈ F.edges := by
  rw [uniformBlowup_def]; simp [mem_powersetCard]

/-- Each edge of `F` lifts to `t ^ r` edges of `F.uniformBlowup t`, so
`#(F.uniformBlowup t).edges = #F.edges * t ^ r`. -/
theorem card_edges_uniformBlowup {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (t : ℕ) :
    #(F.uniformBlowup t).edges = #F.edges * t ^ r := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun e : Finset (U × Fin t) ↦ e.image Prod.fst)
    (t := F.edges) fun e he ↦ (mem_edges_uniformBlowup_iff.mp he).2]
  have hfib : ∀ f ∈ F.edges,
      #{e ∈ (F.uniformBlowup t).edges | e.image Prod.fst = f} = t ^ r := fun f hf ↦ by
    have hfr : #f = r := F.edge_card f hf
    let lift (g : ↥f → Fin t) : Finset (U × Fin t) :=
      f.attach.map ⟨fun u ↦ (u.val, g u), fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1⟩
    have hlift_fst : ∀ g : ↥f → Fin t, (lift g).image Prod.fst = f := fun g ↦ by
      ext u; simp only [lift, mem_image, mem_map, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨_, hx, hax⟩, hau⟩ ↦ hau ▸ (Prod.mk.inj hax).1 ▸ hx,
        fun hu ↦ ⟨(u, g ⟨u, hu⟩), ⟨u, hu, rfl⟩, rfl⟩⟩
    have hbij : #{e ∈ (F.uniformBlowup t).edges | e.image Prod.fst = f} =
        #(univ : Finset (↥f → Fin t)) := by
      symm
      refine card_bij (fun g _ ↦ lift g) ?_ ?_ ?_
      · intro g _
        exact mem_filter.mpr ⟨mem_edges_uniformBlowup_iff.mpr
          ⟨by simp only [lift, card_map, card_attach, hfr], by rw [hlift_fst g]; exact hf⟩,
          hlift_fst g⟩
      · intro g₁ _ g₂ _ hEq; funext u
        have hmem : (u.val, g₁ u) ∈ lift g₂ := hEq ▸ mem_map.mpr ⟨u, mem_attach _ u, rfl⟩
        rcases mem_map.mp hmem with ⟨u', -, hu'⟩
        have hval : u' = u := Subtype.ext (Prod.mk.inj hu').1
        subst hval; exact (Prod.mk.inj hu').2.symm
      · intro e he
        rcases mem_filter.mp he with ⟨heB, heimg⟩
        have her : #e = r := (mem_edges_uniformBlowup_iff.mp heB).1
        have hex : ∀ u : ↥f, ∃ p ∈ e, p.1 = u.val := fun u ↦ mem_image.mp (heimg ▸ u.property)
        let g : ↥f → Fin t := fun u ↦ (hex u).choose.2
        refine ⟨g, mem_univ g, eq_of_subset_of_card_le (fun p hp ↦ ?_)
          (by simp only [lift, card_map, card_attach, hfr, her, le_rfl])⟩
        rcases mem_map.mp hp with ⟨u, -, rfl⟩
        change (u.val, g u) ∈ e
        have hp_eq : (u.val, g u) = (hex u).choose := Prod.ext (hex u).choose_spec.2.symm rfl
        rw [hp_eq]; exact (hex u).choose_spec.1
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hfr]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

/-- The first-coordinate projection `Prod.fst : U × Fin t → U` is a homomorphism from
`F.uniformBlowup t` to `F`. -/
theorem isHom_fst_uniformBlowup {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (t : ℕ) : (F.uniformBlowup t).IsHom F Prod.fst :=
  isHom_iff.mpr fun _ he ↦ (mem_edges_uniformBlowup_iff.mp he).2

/-- For every `1 ≤ t`, `F` embeds into `F.uniformBlowup t` via the `0`-th clone section. -/
theorem embeds_uniformBlowup_of_pos {r t : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (ht : 1 ≤ t) : F.Embeds (F.uniformBlowup t) := by
  let f : U → U × Fin t := fun u ↦ (u, ⟨0, ht⟩)
  have hfinj : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj h).1
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦
    mem_edges_uniformBlowup_iff.mpr ⟨by rw [card_image_of_injective e hfinj, F.edge_card e he],
      by rw [image_image]; change e.image id ∈ F.edges; rwa [image_id]⟩⟩⟩

/-- Every homomorphism `φ : U → V` from `F` to `H` lifts to an embedding from `F` into
`H.uniformBlowup (Fintype.card U)`. -/
theorem embeds_uniformBlowup_of_isHom {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {F : UniformHypergraph r U} {H : UniformHypergraph r V} {φ : U → V}
    (hφ : F.IsHom H φ) : F.Embeds (H.uniformBlowup (Fintype.card U)) := by
  classical
  let ψ : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let f : U → V × Fin (Fintype.card U) := fun u ↦ (φ u, ψ u)
  have hfinj : Function.Injective f := fun _ _ h ↦ ψ.injective (Prod.mk.inj h).2
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦
    mem_edges_uniformBlowup_iff.mpr ⟨by rw [card_image_of_injective e hfinj, F.edge_card e he],
      by rw [image_image]; exact (isHom_iff.mp hφ) e he⟩⟩⟩

end UniformBlowup

/-! ### 2. Single-vertex blow-ups -/

section SingleVertexBlowup

/-- Canonical vertex projection `({u : U // u ≠ v} ⊕ Fin m) → U` for the `m`-clone blow-up of a
single vertex `v : U`, sending untouched vertices `Sum.inl u` to `u.1` and clones `Sum.inr i` to
`v`. -/
def blowupVertexProj {U : Type*} (v : U) {m : ℕ} : ({u : U // u ≠ v} ⊕ Fin m) → U :=
  Sum.elim Subtype.val (fun _ ↦ v)

/-- Definitional unfolding of `blowupVertexProj v`. -/
lemma blowupVertexProj_def {U : Type*} (v : U) {m : ℕ} :
    blowupVertexProj v (m := m) = Sum.elim Subtype.val (fun _ ↦ v) := by rfl

@[simp, grind =] lemma blowupVertexProj_inl {U : Type*} (v : U) {m : ℕ} (u : {u : U // u ≠ v}) :
    blowupVertexProj v (Sum.inl u : {u : U // u ≠ v} ⊕ Fin m) = u.val := by rfl

@[simp, grind =] lemma blowupVertexProj_inr {U : Type*} (v : U) {m : ℕ} (i : Fin m) :
    blowupVertexProj v (Sum.inr i : {u : U // u ≠ v} ⊕ Fin m) = v := by rfl

/-- The **single-vertex blow-up** of an `r`-uniform hypergraph `F` at `v : U` into `m` clones,
carried on `{u : U // u ≠ v} ⊕ Fin m` and retaining all `r`-subsets whose image under
`blowupVertexProj v` belongs to `F.edges`. -/
def blowupVertex {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (v : U) (m : ℕ) :
    UniformHypergraph r ({u : U // u ≠ v} ⊕ Fin m) where
  edges := (univ : Finset ({u : U // u ≠ v} ⊕ Fin m)).powersetCard r |>.filter
    fun e ↦ e.image (blowupVertexProj v) ∈ F.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `F.blowupVertex v m`. -/
lemma blowupVertex_def {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (v : U) (m : ℕ) :
    F.blowupVertex v m =
      ⟨(univ : Finset ({u : U // u ≠ v} ⊕ Fin m)).powersetCard r |>.filter
        fun e ↦ e.image (blowupVertexProj v) ∈ F.edges,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for hyperedges of `F.blowupVertex v m`. -/
@[simp, grind =] lemma mem_edges_blowupVertex_iff {r m : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] {F : UniformHypergraph r U} {v : U}
    {e : Finset ({u : U // u ≠ v} ⊕ Fin m)} :
    e ∈ (F.blowupVertex v m).edges ↔ #e = r ∧ e.image (blowupVertexProj v) ∈ F.edges := by
  rw [blowupVertex_def]; simp [mem_powersetCard]

/-- Replacing a single vertex `v : U` by `1` clone produces a hypergraph canonically isomorphic to
`F` via `blowupVertexProj v`. -/
def blowupVertexOneIso {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (v : U) : (F.blowupVertex v 1).Iso F where
  toFun := blowupVertexProj v
  invFun u := if hu : u = v then Sum.inr 0 else Sum.inl ⟨u, hu⟩
  left_inv x := by
    cases x with
    | inl u => simp [u.property]
    | inr i => simp [Subsingleton.elim (0 : Fin 1) i]
  right_inv u := by by_cases hu : u = v <;> simp [hu]
  mem_edges_iff e her := by
    rw [mem_edges_blowupVertex_iff, map_eq_image]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨her, h⟩⟩

@[simp, grind =] lemma blowupVertexOneIso_apply {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (v : U) (x : {u : U // u ≠ v} ⊕ Fin 1) :
    F.blowupVertexOneIso v x = blowupVertexProj v x := by rfl

@[simp, grind =] lemma blowupVertexOneIso_symm_apply {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (v u : U) :
    (F.blowupVertexOneIso v).symm u = if hu : u = v then Sum.inr 0 else Sum.inl ⟨u, hu⟩ := by
  rw [← Iso.coe_toEquiv, Iso.symm_toEquiv, Equiv.symm_apply_eq, Iso.coe_toEquiv,
    blowupVertexOneIso_apply]
  by_cases hu : u = v <;> simp [hu]

/-- Monotonicity of single-vertex blow-ups in the clone count: if `m₁ ≤ m₂`, then
`F.blowupVertex v m₁` embeds into `F.blowupVertex v m₂`. -/
theorem blowupVertex_embeds_mono {r m₁ m₂ : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (v : U) (hm : m₁ ≤ m₂) :
    (F.blowupVertex v m₁).Embeds (F.blowupVertex v m₂) := by
  let f : ({u : U // u ≠ v} ⊕ Fin m₁) → ({u : U // u ≠ v} ⊕ Fin m₂) := Sum.map id (Fin.castLE hm)
  have hfinj : Function.Injective f :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective hm⟩
  have hproj : blowupVertexProj v ∘ f = blowupVertexProj v := by funext x; cases x <;> rfl
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases mem_edges_blowupVertex_iff.mp he with ⟨her, heF⟩
  exact mem_edges_blowupVertex_iff.mpr
    ⟨by rwa [card_image_of_injective e hfinj], by rwa [image_image, hproj]⟩

/-- Any embedding of `F.blowupVertex v m` into `H` decomposes into an injective base map
`f₀ : {u : U // u ≠ v} → V` and an `m`-element clone set `T ⊆ V` disjoint from `Set.range f₀`
each element of which extends `f₀` to a homomorphism `F → H`. -/
theorem exists_of_embeds_blowupVertex {r m : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {F : UniformHypergraph r U} {v : U} {H : UniformHypergraph r V}
    (hemb : (F.blowupVertex v m).Embeds H) :
    ∃ (f₀ : {u : U // u ≠ v} → V) (T : Finset V),
      Function.Injective f₀ ∧ #T = m ∧ (∀ u, f₀ u ∉ T) ∧
      ∀ t ∈ T, F.IsHom H (fun u ↦ if hu : u = v then t else f₀ ⟨u, hu⟩) := by
  rcases embeds_iff.mp hemb with ⟨g, hg⟩; rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  let f₀ : {u : U // u ≠ v} → V := fun u ↦ g (Sum.inl u)
  let T : Finset V := (univ : Finset (Fin m)).image fun i ↦ g (Sum.inr i)
  refine ⟨f₀, T, hginj.comp Sum.inl_injective, ?_, fun u huT ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [T]
    rw [card_image_of_injective _ (fun _ _ h ↦ Sum.inr_injective (hginj h)),
      card_univ, Fintype.card_fin]
  · rcases mem_image.mp huT with ⟨i, -, hi⟩; exact Sum.inr_ne_inl (hginj hi)
  · rcases mem_image.mp ht with ⟨i, -, rfl⟩
    let ι : U → {u : U // u ≠ v} ⊕ Fin m :=
      fun u ↦ if hu : u = v then Sum.inr i else Sum.inl ⟨u, hu⟩
    have hιinj : Function.Injective ι := fun u₁ u₂ hEq ↦ by
      dsimp only [ι] at hEq
      by_cases h₁ : u₁ = v <;> by_cases h₂ : u₂ = v <;> simp only [h₁, h₂, ↓reduceDIte] at hEq
      · rw [h₁, h₂]
      · exact absurd hEq Sum.inr_ne_inl
      · exact absurd hEq.symm Sum.inr_ne_inl
      · exact congrArg Subtype.val (Sum.inl.inj hEq)
    have hproj : blowupVertexProj v ∘ ι = id := by
      funext u; dsimp only [Function.comp_apply, ι]; by_cases hu : u = v <;> simp [hu]
    have hιhom : F.IsHom (F.blowupVertex v m) ι := isHom_iff.mpr fun e he ↦
      mem_edges_blowupVertex_iff.mpr
        ⟨by rw [card_image_of_injective e hιinj, F.edge_card e he],
         by rw [image_image, hproj, image_id]; exact he⟩
    refine isHom_iff.mpr fun e he ↦ ?_
    convert (isHom_iff.mp (hghom.comp hιhom)) e he using 2
    funext u; dsimp only [Function.comp_apply, ι, f₀]; split_ifs <;> rfl

/-- For `1 ≤ m`, `F.blowupVertex v m` embeds into `H` if and only if there exist an injective map
`f₀ : {u : U // u ≠ v} → V` and an `m`-element clone set `T ⊆ V` disjoint from `Set.range f₀` such
that extending `f₀` by `v ↦ t` gives a homomorphism `F → H` for every `t ∈ T`. -/
theorem embeds_blowupVertex_iff {r m : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {F : UniformHypergraph r U} {v : U} {H : UniformHypergraph r V}
    (hm : 1 ≤ m) :
    (F.blowupVertex v m).Embeds H ↔
      ∃ (f₀ : {u : U // u ≠ v} → V) (T : Finset V),
        Function.Injective f₀ ∧ #T = m ∧ (∀ u, f₀ u ∉ T) ∧
        ∀ t ∈ T, F.IsHom H (fun u ↦ if hu : u = v then t else f₀ ⟨u, hu⟩) := by
  refine ⟨exists_of_embeds_blowupVertex, fun ⟨f₀, T, hf₀, hTcard, hdisj, hhom⟩ ↦ ?_⟩
  let eT : Fin m ≃ ↥T := (T.equivFinOfCardEq hTcard).symm
  let g : ({u : U // u ≠ v} ⊕ Fin m) → V := Sum.elim f₀ (fun i ↦ (eT i).val)
  have hginj : Function.Injective g := by
    rintro (u₁ | i₁) (u₂ | i₂) hEq
    · exact congrArg Sum.inl (hf₀ hEq)
    · have hmem : f₀ u₁ ∈ T := by change g (Sum.inl u₁) ∈ T; rw [hEq]; exact (eT i₂).property
      exact absurd hmem (hdisj u₁)
    · have hmem : f₀ u₂ ∈ T := by change g (Sum.inl u₂) ∈ T; rw [← hEq]; exact (eT i₁).property
      exact absurd hmem (hdisj u₂)
    · exact congrArg Sum.inr (eT.injective (Subtype.ext hEq))
  refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases mem_edges_blowupVertex_iff.mp he with ⟨her, heF⟩
  have hinj_proj : Set.InjOn (blowupVertexProj v) (e : Set ({u : U // u ≠ v} ⊕ Fin m)) :=
    Finset.injOn_of_card_image_eq (by rw [F.edge_card _ heF, her])
  have hchoose : ∃ i : Fin m, ∀ j : Fin m, Sum.inr j ∈ e → j = i := by
    by_cases hex : ∃ i : Fin m, Sum.inr i ∈ e
    · rcases hex with ⟨i, hi⟩; exact ⟨i, fun j hj ↦ Sum.inr.inj (hinj_proj hj hi rfl)⟩
    · push Not at hex; exact ⟨⟨0, hm⟩, fun j hj ↦ absurd hj (hex j)⟩
  rcases hchoose with ⟨i, hi⟩
  let φ : U → V := fun u ↦ if hu : u = v then (eT i).val else f₀ ⟨u, hu⟩
  have heq_img : e.image g = (e.image (blowupVertexProj v)).image φ := by
    rw [image_image]
    refine image_congr fun x hx ↦ ?_
    cases x with
    | inl u => simp [g, φ, u.property]
    | inr j => have hji := hi j hx; subst hji; simp [g, φ]
  rw [heq_img]; exact (isHom_iff.mp (hhom (eT i).val (eT i).property)) _ heF

end SingleVertexBlowup

/-! ### 3. Unlabelled subhypergraph copies -/

section SubhypergraphCopies

/-- Restriction of an `r`-uniform hypergraph `H` to a vertex subset `S : Finset V` and a chosen
edge subset `E' ⊆ (H.induce S).edges`, carried on the vertex subtype `↥S`. -/
def restrictSubhypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) (E' : Finset (Finset V))
    (hE' : E' ⊆ (H.induce S).edges) : UniformHypergraph r ↥S where
  edges := E'.image (Finset.subtype (· ∈ S))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp (hE' hf) with ⟨hfH, hfS⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfS]
    exact H.edge_card f hfH

/-- Definitional unfolding of `H.restrictSubhypergraph S E' hE'`. -/
lemma restrictSubhypergraph_def {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) (E' : Finset (Finset V))
    (hE' : E' ⊆ (H.induce S).edges) :
    H.restrictSubhypergraph S E' hE' =
      ⟨E'.image (Finset.subtype (· ∈ S)), fun _ he ↦ by
        rcases mem_image.mp he with ⟨f, hf, rfl⟩
        rcases mem_induce_edges_iff.mp (hE' hf) with ⟨hfH, hfS⟩
        rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfS]
        exact H.edge_card f hfH⟩ := by rfl

/-- Membership characterization for hyperedges of `H.restrictSubhypergraph S E' hE'`. -/
@[simp, grind =] lemma mem_edges_restrictSubhypergraph_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} {E' : Finset (Finset V)}
    {hE' : E' ⊆ (H.induce S).edges} {e : Finset ↥S} :
    e ∈ (H.restrictSubhypergraph S E' hE').edges ↔ e.image Subtype.val ∈ E' := by
  rw [restrictSubhypergraph_def, mem_image]
  refine ⟨fun ⟨f, hf, hEq⟩ ↦ hEq ▸ by
      rwa [subtype_image_val_eq (mem_induce_edges_iff.mp (hE' hf)).2],
    fun he ↦ ⟨e.image Subtype.val, he, by
      ext ⟨x, hxS⟩; simp only [mem_subtype, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hxS, hx⟩⟩⟩⟩

/-- `H.restrictSubhypergraph S E' hE'` has `#E'` hyperedges. -/
@[simp, grind =] theorem card_edges_restrictSubhypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) (E' : Finset (Finset V))
    (hE' : E' ⊆ (H.induce S).edges) :
    #(H.restrictSubhypergraph S E' hE').edges = #E' := by
  rw [restrictSubhypergraph_def]
  refine card_image_of_injOn fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_
  rw [← subtype_image_val_eq (mem_induce_edges_iff.mp (hE' hf₁)).2,
    ← subtype_image_val_eq (mem_induce_edges_iff.mp (hE' hf₂)).2, hEq]

/-- Every restricted subhypergraph `H.restrictSubhypergraph S E' hE'` embeds canonically into `H`
via `Subtype.val`. -/
theorem restrictSubhypergraph_embeds {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) (E' : Finset (Finset V))
    (hE' : E' ⊆ (H.induce S).edges) :
    (H.restrictSubhypergraph S E' hE').Embeds H :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦
    (mem_induce_edges_iff.mp (hE' (mem_edges_restrictSubhypergraph_iff.mp he))).1⟩⟩

/-- The finite set of **unlabelled subhypergraph copies** `(S, E')` of `F` inside `H`, where
`S ⊆ V` has `#S = Fintype.card U`, `E' ⊆ (H.induce S).edges`, and `H.restrictSubhypergraph S E' hE'`
is isomorphic to `F`. -/
noncomputable def copiesIn {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    Finset (Finset V × Finset (Finset V)) := by
  classical
  exact (((univ : Finset V).powersetCard (Fintype.card U)) ×ˢ H.edges.powerset).filter fun p ↦
    ∃ hE' : p.2 ⊆ (H.induce p.1).edges, F.IsIso (H.restrictSubhypergraph p.1 p.2 hE')

/-- Definitional unfolding of `F.copiesIn H`. -/
lemma copiesIn_def {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    F.copiesIn H = by
      classical
      exact (((univ : Finset V).powersetCard (Fintype.card U)) ×ˢ H.edges.powerset).filter fun p ↦
        ∃ hE' : p.2 ⊆ (H.induce p.1).edges, F.IsIso (H.restrictSubhypergraph p.1 p.2 hE') := by
  rfl

/-- Membership characterization for unlabelled copies `p = (S, E') ∈ F.copiesIn H`. -/
@[simp, grind =] theorem mem_copiesIn_iff {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {p : Finset V × Finset (Finset V)} :
    p ∈ F.copiesIn H ↔
      #p.1 = Fintype.card U ∧
        ∃ hE' : p.2 ⊆ (H.induce p.1).edges, F.IsIso (H.restrictSubhypergraph p.1 p.2 hE') := by
  classical
  rw [copiesIn_def, mem_filter, mem_product, mem_powersetCard, mem_powerset]
  refine ⟨fun ⟨⟨⟨_, hcard⟩, _⟩, hex⟩ ↦ ⟨hcard, hex⟩, fun ⟨hcard, hE', hiso⟩ ↦
    ⟨⟨⟨subset_univ _, hcard⟩, fun e he ↦ (mem_induce_edges_iff.mp (hE' he)).1⟩, hE', hiso⟩⟩

private def copyOfEmb {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq V]
    (F : UniformHypergraph r U) (f : U ↪ V) : Finset V × Finset (Finset V) :=
  ((univ : Finset U).map f, F.edges.image fun e ↦ e.map f)

private lemma image_val_map_toEmbedding {U V : Type*} [DecidableEq V] {S : Finset V}
    (ψ : U ≃ ↥S) (e : Finset U) :
    (e.map ψ.toEmbedding).image Subtype.val =
      e.map (ψ.toEmbedding.trans (Function.Embedding.subtype _)) := by
  ext v; rw [mem_image, mem_map]
  refine ⟨?_, fun ⟨u, hu, hvu⟩ ↦ ⟨ψ u, mem_map.mpr ⟨u, hu, rfl⟩, hvu⟩⟩
  rintro ⟨_, hy, rfl⟩; rcases mem_map.mp hy with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

private lemma copyOfEmb_mem_copiesIn {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} {f : U ↪ V} (hf : F.IsHom H f) :
    copyOfEmb F f ∈ F.copiesIn H := by
  let S : Finset V := (univ : Finset U).map f
  let E' : Finset (Finset V) := F.edges.image fun e ↦ e.map f
  have hE' : E' ⊆ (H.induce S).edges := fun d hd ↦ by
    rcases mem_image.mp hd with ⟨e, heF, rfl⟩
    exact mem_induce_edges_iff.mpr
      ⟨by rw [map_eq_image]; exact (isHom_iff.mp hf) e heF, map_subset_map.mpr (subset_univ e)⟩
  let eS : U ≃ ↥S := Equiv.ofBijective (fun u : U ↦ (⟨f u, mem_map_of_mem f (mem_univ u)⟩ : ↥S))
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦ by
      rcases mem_map.mp hv with ⟨u, -, hu⟩; exact ⟨u, Subtype.ext hu⟩⟩
  have hiso : F.IsIso (H.restrictSubhypergraph S E' hE') := by
    refine isIso_iff.mpr ⟨⟨eS, fun e _ ↦ ?_⟩⟩
    rw [mem_edges_restrictSubhypergraph_iff, image_val_map_toEmbedding eS e,
      show eS.toEmbedding.trans (Function.Embedding.subtype _) = f from by ext u; rfl]
    simp only [E', mem_image]
    exact ⟨fun he ↦ ⟨e, he, rfl⟩, fun ⟨_, hd, hEq⟩ ↦ Finset.map_injective f hEq ▸ hd⟩
  exact mem_copiesIn_iff.mpr ⟨by change #S = _; rw [card_map, card_univ], hE', hiso⟩

private lemma exists_copyOfEmb_eq_of_mem_copiesIn {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {p : Finset V × Finset (Finset V)} (hp : p ∈ F.copiesIn H) :
    ∃ f : U ↪ V, F.IsHom H f ∧ copyOfEmb F f = p := by
  rcases p with ⟨S, E'⟩; rcases mem_copiesIn_iff.mp hp with ⟨_, hE', hiso⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  let f : U ↪ V := φ.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have himg_eq : ∀ e : Finset U, (e.map φ.toEquiv.toEmbedding).image Subtype.val = e.map f :=
    image_val_map_toEmbedding φ.toEquiv
  have hfhom : F.IsHom H f := isHom_iff.mpr fun e he ↦ by
    have heE' : e.map f ∈ E' :=
      himg_eq e ▸ mem_edges_restrictSubhypergraph_iff.mp (φ.map_mem_edges_iff.mpr he)
    rw [← map_eq_image]; exact (mem_induce_edges_iff.mp (hE' heE')).1
  refine ⟨f, hfhom, Prod.ext ?_ ?_⟩
  · ext v; rw [copyOfEmb, mem_map]
    exact ⟨fun ⟨u, _, h⟩ ↦ h ▸ (φ.toEquiv u).property, fun hvS ↦
      ⟨φ.toEquiv.symm ⟨v, hvS⟩, mem_univ _, congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)⟩⟩
  · ext d; simp only [copyOfEmb, mem_image]
    refine ⟨fun ⟨e, heF, hEq⟩ ↦ hEq ▸ by
        rw [← himg_eq e]
        exact mem_edges_restrictSubhypergraph_iff.mp (φ.map_mem_edges_iff.mpr heF),
      fun hdE' ↦ ?_⟩
    let dS : Finset ↥S := d.subtype (· ∈ S)
    let e : Finset U := dS.map φ.symm.toEquiv.toEmbedding
    have heF : e ∈ F.edges := φ.symm.map_mem_edges_iff.mpr
      (by rw [restrictSubhypergraph_def]; exact mem_image_of_mem _ hdE')
    refine ⟨e, heF, ?_⟩
    have he_map : e.map φ.toEquiv.toEmbedding = dS := by
      dsimp only [e]; rw [Iso.symm_toEquiv]; ext x; simp
    rw [← himg_eq e, he_map, subtype_image_val_eq (mem_induce_edges_iff.mp (hE' hdE')).2]

private lemma copiesIn_eq_image_copyOfEmb {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    F.copiesIn H = (univ.filter fun f : U ↪ V ↦ F.IsHom H f).image (copyOfEmb F) := by
  ext p; rw [mem_image]
  exact ⟨fun hp ↦ let ⟨f, hf, hfp⟩ := exists_copyOfEmb_eq_of_mem_copiesIn hp
      ⟨f, mem_filter.mpr ⟨mem_univ f, hf⟩, hfp⟩,
    fun ⟨_, hf, hEq⟩ ↦ hEq ▸ copyOfEmb_mem_copiesIn (mem_filter.mp hf).2⟩

/-- `H` contains at least one unlabelled copy of `F` if and only if `F` embeds into `H`. -/
@[simp, grind =] theorem copiesIn_nonempty_iff_embeds {r : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    (F.copiesIn H).Nonempty ↔ F.Embeds H := by
  rw [copiesIn_eq_image_copyOfEmb F H, image_nonempty, Finset.Nonempty, embeds_iff]
  simp only [mem_filter, mem_univ, true_and, isEmbed_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, f.injective, hf⟩, fun ⟨f, hfinj, hf⟩ ↦ ⟨⟨f, hfinj⟩, hf⟩⟩

/-- Each injective homomorphism `U ↪ V` induces an unlabelled copy in `F.copiesIn H`, so
`#(F.copiesIn H) ≤ F.injHomCount H`. -/
theorem card_copiesIn_le_injHomCount {r : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    #(F.copiesIn H) ≤ F.injHomCount H := by
  rw [injHomCount_def, copiesIn_eq_image_copyOfEmb F H]; exact card_image_le

/-- Every unlabelled copy `(S, E') ∈ F.copiesIn H` arises from at most `(Fintype.card U).factorial`
injective homomorphisms `U ↪ V`, so
`F.injHomCount H ≤ (Fintype.card U).factorial * #(F.copiesIn H)`. -/
theorem injHomCount_le_factorial_mul_card_copiesIn {r : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    F.injHomCount H ≤ (Fintype.card U).factorial * #(F.copiesIn H) := by
  classical
  let HomEmb : Finset (U ↪ V) := univ.filter fun f : U ↪ V ↦ F.IsHom H f
  have hdef : F.injHomCount H = #HomEmb := injHomCount_def F H
  rw [hdef, card_eq_sum_card_fiberwise (f := copyOfEmb F) (t := F.copiesIn H)
    fun f hf ↦ copyOfEmb_mem_copiesIn (mem_filter.mp hf).2]
  have hfib : ∀ p ∈ F.copiesIn H,
      #(HomEmb.filter fun f ↦ copyOfEmb F f = p) ≤ (Fintype.card U).factorial := by
    intro p hp
    let Fib : Finset (U ↪ V) := HomEmb.filter fun f ↦ copyOfEmb F f = p
    rcases exists_copyOfEmb_eq_of_mem_copiesIn hp with ⟨f₀, -, hf₀p⟩
    let S : Finset V := (univ : Finset U).map f₀
    let e₀ : U ≃ ↥S := Equiv.ofBijective (fun u : U ↦ (⟨f₀ u, mem_map_of_mem f₀ (mem_univ u)⟩ : ↥S))
      ⟨fun _ _ h ↦ f₀.injective (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦ by
        rcases mem_map.mp hv with ⟨u, -, hu⟩; exact ⟨u, Subtype.ext hu⟩⟩
    let toPerm (f : U ↪ V) : U → U := fun u ↦ if h : f u ∈ S then e₀.symm ⟨f u, h⟩ else u
    have hmemS : ∀ f ∈ Fib, ∀ u : U, f u ∈ S := fun f hf u ↦ by
      have hS_f : (univ : Finset U).map f = S :=
        (Prod.mk.inj ((mem_filter.mp hf).2.trans hf₀p.symm)).1
      exact hS_f ▸ mem_map_of_mem f (mem_univ u)
    have hmaps : ∀ f ∈ Fib, Function.Injective (toPerm f) := fun f hf u₁ u₂ hEq ↦ by
      simp only [toPerm, hmemS f hf u₁, hmemS f hf u₂, ↓reduceDIte] at hEq
      exact f.injective (congrArg Subtype.val (e₀.symm.injective hEq))
    let toEndEmb (f : U ↪ V) : U ↪ U :=
      if hinj : Function.Injective (toPerm f) then ⟨toPerm f, hinj⟩ else Function.Embedding.refl U
    have hinj_emb : Set.InjOn toEndEmb (Fib : Set (U ↪ V)) := fun f₁ hf₁ f₂ hf₂ hEq ↦ by
      have hf₁' := mem_coe.mp hf₁; have hf₂' := mem_coe.mp hf₂
      simp only [toEndEmb, hmaps f₁ hf₁', hmaps f₂ hf₂', ↓reduceDIte] at hEq
      ext u
      have hstep : toPerm f₁ u = toPerm f₂ u := DFunLike.congr_fun hEq u
      simp only [toPerm, hmemS f₁ hf₁' u, hmemS f₂ hf₂' u, ↓reduceDIte] at hstep
      exact congrArg Subtype.val (e₀.symm.injective hstep)
    rw [← Nat.descFactorial_self, ← Fintype.card_embedding_eq (α := U) (β := U), ← card_univ]
    exact card_le_card_of_injOn toEndEmb (fun _ _ ↦ mem_univ _) hinj_emb
  exact (sum_le_sum hfib).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])

end SubhypergraphCopies

/-! ### 4. `r`-partite uniform hypergraphs and Erdős's 1964 zero-density theorem -/

section PartiteAndErdos

open Filter

/-- An `r`-uniform hypergraph `F` on `U` is **`r`-partite** if there exists a coloring
`c : U → Fin r` that is injective on every hyperedge of `F`. -/
def IsPartite {r : ℕ} {U : Type*} (F : UniformHypergraph r U) : Prop :=
  ∃ c : U → Fin r, ∀ e ∈ F.edges, Set.InjOn c (e : Set U)

/-- Definitional unfolding of `F.IsPartite`. -/
lemma isPartite_def {r : ℕ} {U : Type*} (F : UniformHypergraph r U) :
    F.IsPartite = ∃ c : U → Fin r, ∀ e ∈ F.edges, Set.InjOn c (e : Set U) := by rfl

/-- Equivalence characterization of `F.IsPartite`. -/
@[simp, grind =] lemma isPartite_iff {r : ℕ} {U : Type*} {F : UniformHypergraph r U} :
    F.IsPartite ↔ ∃ c : U → Fin r, ∀ e ∈ F.edges, Set.InjOn c (e : Set U) := Iff.rfl

private lemma Iso.isPartite_imp {r : ℕ} {U V : Type*} {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (φ : F₁.Iso F₂) (h₁ : F₁.IsPartite) : F₂.IsPartite := by
  rcases h₁ with ⟨c, hc⟩
  refine ⟨c ∘ φ.symm, fun e he _ hv₁ _ hv₂ hEq ↦ EquivLike.injective φ.symm <|
    hc _ (φ.symm.map_mem_edges_iff.mpr he) (mem_map_of_mem _ hv₁) (mem_map_of_mem _ hv₂) hEq⟩

/-- Hypergraph isomorphisms preserve `IsPartite`. -/
theorem Iso.isPartite_iff {r : ℕ} {U V : Type*} {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (φ : F₁.Iso F₂) : F₁.IsPartite ↔ F₂.IsPartite :=
  ⟨φ.isPartite_imp, φ.symm.isPartite_imp⟩

/-- Any hypergraph embedding into an `r`-partite `r`-uniform hypergraph is itself `r`-partite. -/
theorem IsPartite.of_embeds {r : ℕ} {U V : Type*} [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V}
    (hemb : F₁.Embeds F₂) (h₂ : F₂.IsPartite) : F₁.IsPartite := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  rcases h₂ with ⟨c, hc⟩
  exact ⟨c ∘ f, fun e he _ hu₁ _ hu₂ hEq ↦
    hfinj (hc _ ((isHom_iff.mp hfhom) e he) (mem_image_of_mem f hu₁) (mem_image_of_mem f hu₂) hEq)⟩

/-- The **balanced `r`-partite `r`-uniform hypergraph** on `Fin n`, whose edges are all `r`-element
subsets on which the residue map `x ↦ x.val % r` is injective. -/
def balancedPartite (r n : ℕ) : UniformHypergraph r (Fin n) where
  edges := (univ : Finset (Fin n)).powersetCard r |>.filter
    fun e ↦ Set.InjOn (fun x : Fin n ↦ x.val % r) (e : Set (Fin n))
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `balancedPartite r n`. -/
lemma balancedPartite_def (r n : ℕ) :
    balancedPartite r n =
      ⟨(univ : Finset (Fin n)).powersetCard r |>.filter
        fun e ↦ Set.InjOn (fun x : Fin n ↦ x.val % r) (e : Set (Fin n)),
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for hyperedges of `balancedPartite r n`. -/
@[simp, grind =] lemma mem_edges_balancedPartite_iff {r n : ℕ} {e : Finset (Fin n)} :
    e ∈ (balancedPartite r n).edges ↔
      #e = r ∧ Set.InjOn (fun x : Fin n ↦ x.val % r) (e : Set (Fin n)) := by
  rw [balancedPartite_def]; simp [mem_powersetCard]

/-- For `1 ≤ r`, `balancedPartite r n` is `r`-partite. -/
theorem isPartite_balancedPartite {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (balancedPartite r n).IsPartite :=
  ⟨fun x ↦ ⟨x.val % r, Nat.mod_lt _ hr⟩, fun _ he _ hx _ hy hEq ↦
    (mem_edges_balancedPartite_iff.mp he).2 hx hy (congrArg Fin.val hEq)⟩

/-- For `1 ≤ r`, no non-`r`-partite hypergraph `F` embeds into `balancedPartite r n`. -/
theorem not_embeds_balancedPartite_of_not_isPartite {r n : ℕ} {U : Type*}
    {F : UniformHypergraph r U} (hr : 1 ≤ r) (hF : ¬ F.IsPartite) :
    ¬ F.Embeds (balancedPartite r n) :=
  fun hemb ↦ hF (IsPartite.of_embeds hemb (isPartite_balancedPartite hr n))

/-- On `r * t` vertices (`1 ≤ r`), `balancedPartite r (r * t)` has exactly `t ^ r` hyperedges. -/
theorem card_edges_balancedPartite_mul {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    #(balancedPartite r (r * t)).edges = t ^ r := by
  classical
  let vtx (g : Fin r → Fin t) (i : Fin r) : Fin (r * t) :=
    ⟨(g i).val * r + i.val, by
      calc (g i).val * r + i.val < (g i).val * r + r := Nat.add_lt_add_left i.isLt _
        _ = ((g i).val + 1) * r := by ring
        _ ≤ t * r := Nat.mul_le_mul_right r (g i).isLt
        _ = r * t := mul_comm t r⟩
  have hvtx_mod : ∀ (g : Fin r → Fin t) (i : Fin r), (vtx g i).val % r = i.val := fun g i ↦ by
    change ((g i).val * r + i.val) % r = i.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hvtx_div : ∀ (g : Fin r → Fin t) (i : Fin r), (vtx g i).val / r = (g i).val := fun g i ↦ by
    change ((g i).val * r + i.val) / r = (g i).val
    rw [mul_comm (g i).val r, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, add_zero]
  have hvtx_inj : ∀ g : Fin r → Fin t, Function.Injective (vtx g) := fun g _ _ hEq ↦ by
    have hmod := congrArg (fun x : Fin (r * t) ↦ x.val % r) hEq
    rw [hvtx_mod, hvtx_mod] at hmod; exact Fin.ext hmod
  let edgeOf (g : Fin r → Fin t) : Finset (Fin (r * t)) := (univ : Finset (Fin r)).image (vtx g)
  have hbij : #(balancedPartite r (r * t)).edges = #(univ : Finset (Fin r → Fin t)) := by
    symm
    refine card_bij (fun g _ ↦ edgeOf g) ?_ ?_ ?_
    · intro g _
      refine mem_edges_balancedPartite_iff.mpr
        ⟨by rw [card_image_of_injective _ (hvtx_inj g), card_univ, Fintype.card_fin],
         fun _ hx₁ _ hx₂ hmod ↦ ?_⟩
      rcases mem_image.mp (mem_coe.mp hx₁) with ⟨i₁, -, rfl⟩
      rcases mem_image.mp (mem_coe.mp hx₂) with ⟨i₂, -, rfl⟩
      dsimp only at hmod; rw [hvtx_mod, hvtx_mod] at hmod; rw [Fin.ext hmod]
    · intro g₁ _ g₂ _ hEq; funext i
      have hmem : vtx g₁ i ∈ edgeOf g₂ := hEq ▸ mem_image_of_mem (vtx g₁) (mem_univ i)
      rcases mem_image.mp hmem with ⟨j, -, hj⟩
      have hij : j = i := by
        have hmod := congrArg (fun x : Fin (r * t) ↦ x.val % r) hj
        rw [hvtx_mod, hvtx_mod] at hmod; exact Fin.ext hmod
      subst hij
      have hdiv := congrArg (fun x : Fin (r * t) ↦ x.val / r) hj
      rw [hvtx_div, hvtx_div] at hdiv; exact Fin.ext hdiv.symm
    · intro e he
      rcases mem_edges_balancedPartite_iff.mp he with ⟨her, hinj⟩
      let c : Fin (r * t) → Fin r := fun x ↦ ⟨x.val % r, Nat.mod_lt _ hr⟩
      have himg_c : e.image c = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_image_of_injOn (fun _ hx₁ _ hx₂ h ↦ hinj hx₁ hx₂ (congrArg Fin.val h)),
          her, card_univ, Fintype.card_fin])
      have hex : ∀ i : Fin r, ∃ x ∈ e, c x = i := fun i ↦ mem_image.mp (himg_c ▸ mem_univ i)
      let g : Fin r → Fin t := fun i ↦
        ⟨(hex i).choose.val / r, Nat.div_lt_of_lt_mul (hex i).choose.isLt⟩
      refine ⟨g, mem_univ g, eq_of_subset_of_card_le (fun y hy ↦ ?_)
        (by rw [her, card_image_of_injective _ (hvtx_inj g), card_univ, Fintype.card_fin])⟩
      rcases mem_image.mp hy with ⟨i, -, rfl⟩
      have hvtx_eq : vtx g i = (hex i).choose := Fin.ext (by
        change ((hex i).choose.val / r) * r + i.val = (hex i).choose.val
        rw [mul_comm _ r, ← congrArg Fin.val (hex i).choose_spec.2, Nat.div_add_mod])
      rw [hvtx_eq]; exact (hex i).choose_spec.1
  rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma singleTuranDensity_eq_zero_of_isPartite_zero {U : Type*} [Fintype U]
    {F : UniformHypergraph 0 U} (h : F.IsPartite) : singleTuranDensity F = 0 := by
  rcases h with ⟨c, -⟩
  have hempty_U : IsEmpty U := ⟨fun u ↦ Fin.elim0 (c u)⟩
  have hnum : ∀ n : ℕ, singleTuranNumber F n = 0 := fun n ↦ by
    rw [singleTuranNumber_def, turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
    suffices hH0 : H.edges = ∅ by simp [hH0]
    by_contra hne
    rcases ne_empty_iff_nonempty.mp hne with ⟨e, he⟩
    have he0 : e = ∅ := card_eq_zero.mp (H.edge_card e he); subst he0
    refine hH (embeds_iff.mpr ⟨isEmptyElim, isEmbed_iff.mpr ⟨fun u ↦ isEmptyElim u,
      isHom_iff.mpr fun d hd ↦ by
        have hd0 : d = ∅ := card_eq_zero.mp (F.edge_card d hd); subst hd0; simpa using he⟩⟩)
  exact tendsto_nhds_unique (tendsto_singleTuranNumber_div_choose F) (by simp [hnum])

private lemma singleTuranDensity_eq_zero_of_isPartite_one {U : Type*} [Fintype U]
    (F : UniformHypergraph 1 U) : singleTuranDensity F = 0 := by
  classical
  let k := Fintype.card U
  have hnum_le : ∀ n : ℕ, k ≤ n → singleTuranNumber F n ≤ k := fun n hkn ↦ by
    rw [singleTuranNumber_def, turanNumber_def]
    refine Finset.sup_le fun H hH ↦ ?_
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
    by_contra hlt; push Not at hlt
    let S : Finset (Fin n) := univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ H.edges
    have hScard : #S = #H.edges :=
      card_bij (fun v _ ↦ ({v} : Finset (Fin n))) (fun _ hv ↦ (mem_filter.mp hv).2)
        (fun _ _ _ _ hEq ↦ singleton_injective hEq) fun e he ↦
          let ⟨v, hv⟩ := card_eq_one.mp (H.edge_card e he)
          ⟨v, mem_filter.mpr ⟨mem_univ v, hv ▸ he⟩, hv.symm⟩
    rcases exists_subset_card_eq (show k ≤ #S by omega) with ⟨T, hTS, hTcard⟩
    let eU : U ≃ ↥T := (Fintype.equivFin U).trans (T.equivFinOfCardEq hTcard).symm
    refine hH (embeds_iff.mpr ⟨Subtype.val ∘ eU, isEmbed_iff.mpr
      ⟨Subtype.val_injective.comp eU.injective, isHom_iff.mpr fun e he ↦ by
        rcases card_eq_one.mp (F.edge_card e he) with ⟨u, rfl⟩
        rw [image_singleton]; exact (mem_filter.mp (hTS (eU u).property)).2⟩⟩)
  have hlim0 : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  refine le_antisymm (le_of_tendsto_of_tendsto (tendsto_singleTuranNumber_div_choose F) hlim0 ?_)
    (singleTuranDensity_nonneg F)
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  rw [Nat.choose_one_right]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast hnum_le n (le_trans (le_max_left _ _) hn)) (by positivity)

private lemma embeds_completeMultipartite_of_isPartite {r : ℕ} {U : Type*} [Fintype U]
    {F : UniformHypergraph r U} (h : F.IsPartite) :
    F.Embeds (completeMultipartite fun _ : Fin r ↦ max (Fintype.card U) 1) := by
  classical
  rcases h with ⟨c, hc⟩
  let s : Fin r → ℕ := fun _ ↦ max (Fintype.card U) 1
  let ψ : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let f : U → Σ i : Fin r, Fin (s i) := fun u ↦ ⟨c u, Fin.castLE (le_max_left _ _) (ψ u)⟩
  have hfinj : Function.Injective f := fun _ _ hEq ↦
    ψ.injective (Fin.castLE_injective _ (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2))
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have her : #e = r := F.edge_card e he
  have himg_c : e.image c = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn (hc e he), her, card_univ, Fintype.card_fin])
  have hex : ∀ i : Fin r, ∃ u ∈ e, c u = i := fun i ↦ mem_image.mp (himg_c ▸ mem_univ i)
  let g : (i : Fin r) → Fin (s i) := fun i ↦ Fin.castLE (le_max_left _ _) (ψ (hex i).choose)
  refine (mem_completeMultipartite_edges_iff s).mpr ⟨g, eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [card_image_of_injective e hfinj, her,
      card_image_of_injective _ (fun _ _ hEq ↦ congrArg Sigma.fst hEq), card_univ,
      Fintype.card_fin])⟩
  rcases mem_image.mp hx with ⟨i, -, rfl⟩
  rw [show (⟨i, g i⟩ : Σ j : Fin r, Fin (s j)) = f (hex i).choose from
    Sigma.ext (hex i).choose_spec.2.symm HEq.rfl]
  exact mem_image_of_mem f (hex i).choose_spec.1

/-- **Erdős's zero-density theorem (forward direction)**: every `r`-partite `r`-uniform hypergraph
has single-hypergraph Turán density `0`. -/
theorem singleTuranDensity_eq_zero_of_isPartite {r : ℕ} {U : Type*} [Fintype U]
    {F : UniformHypergraph r U} (h : F.IsPartite) : singleTuranDensity F = 0 := by
  rcases r with _ | _ | k
  · exact singleTuranDensity_eq_zero_of_isPartite_zero h
  · exact singleTuranDensity_eq_zero_of_isPartite_one F
  · let r := k + 2
    let s : Fin r → ℕ := fun _ ↦ max (Fintype.card U) 1
    have hs : ∀ i : Fin r, 0 < s i := fun _ ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    obtain ⟨C, hC, hbound⟩ :=
      exists_card_edges_le_of_not_embeds_completeMultipartite r (by omega) s hs
    let P_nat : ℕ := ∏ i : Fin (r - 1), s ⟨i.val, by omega⟩
    have hP_nat : 1 ≤ P_nat := one_le_prod fun i _ ↦ hs ⟨i.val, by omega⟩
    have hP_cast : (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ)) = (P_nat : ℝ) := by simp [P_nat]
    have hnot_empty : ∀ n : ℕ, ¬ (completeMultipartite s).Embeds (empty r (Fin n)) :=
      fun n hemb₀ ↦ by
      rcases card_pos.mp (by rw [card_completeMultipartite_edges]; exact prod_pos fun i _ ↦ hs i)
        with ⟨e, he⟩
      rcases embeds_iff.mp hemb₀ with ⟨_, hf⟩
      have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
      rw [edges_empty] at hedge; exact notMem_empty _ hedge
    have hpow_top : Tendsto (fun t : ℕ ↦ t ^ P_nat) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ ht.trans (Nat.le_self_pow (by omega) t)⟩
    have hlim0 : Tendsto (fun t : ℕ ↦ ((r.factorial : ℝ) * C) / (t : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (r.factorial : ℝ) * C)).div_atTop
        tendsto_natCast_atTop_atTop
    have hK_le : singleTuranDensity (completeMultipartite s) ≤ 0 := by
      refine le_of_tendsto_of_tendsto
        ((tendsto_factorial_mul_singleTuranNumber_div_pow (completeMultipartite s)).comp hpow_top)
        hlim0 ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hP_pos : (0 : ℝ) < (P_nat : ℝ) := by positivity
      rcases exists_not_embeds_card_edges_eq_singleTuranNumber (hnot_empty (t ^ P_nat)) with
        ⟨H, hHfree, hHcard⟩
      have hHle : (singleTuranNumber (completeMultipartite s) (t ^ P_nat) : ℝ) ≤
          C * ((t ^ P_nat : ℕ) : ℝ) ^ ((r : ℝ) - 1 / (P_nat : ℝ)) := by
        simpa [hHcard, hP_cast] using hbound H hHfree
      have h1 : 1 ≤ P_nat * r := Nat.mul_pos hP_nat (by omega)
      have hrpow_eq : ((t ^ P_nat : ℕ) : ℝ) ^ ((r : ℝ) - 1 / (P_nat : ℝ)) =
          (t : ℝ) ^ (P_nat * r - 1) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (t : ℝ) P_nat, ← Real.rpow_mul ht_pos.le,
          show (P_nat : ℝ) * ((r : ℝ) - 1 / (P_nat : ℝ)) = ((P_nat * r - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]; field_simp [hP_pos.ne'],
          Real.rpow_natCast]
      have hpow_den : ((t ^ P_nat : ℕ) : ℝ) ^ r = (t : ℝ) ^ (P_nat * r - 1) * (t : ℝ) := by
        rw [Nat.cast_pow, ← pow_mul, ← pow_succ]; congr 1; omega
      dsimp only [Function.comp_apply]
      calc (r.factorial : ℝ) * (singleTuranNumber (completeMultipartite s) (t ^ P_nat) : ℝ) /
              ((t ^ P_nat : ℕ) : ℝ) ^ r
          ≤ (r.factorial : ℝ) * (C * ((t ^ P_nat : ℕ) : ℝ) ^ ((r : ℝ) - 1 / (P_nat : ℝ))) /
              ((t ^ P_nat : ℕ) : ℝ) ^ r := by gcongr
        _ = ((r.factorial : ℝ) * C) / (t : ℝ) := by
              rw [hrpow_eq, hpow_den]
              field_simp [pow_ne_zero (P_nat * r - 1) ht_pos.ne', ht_pos.ne']
    exact le_antisymm
      ((singleTuranDensity_mono_of_embeds (embeds_completeMultipartite_of_isPartite h)).trans hK_le)
      (singleTuranDensity_nonneg F)

/-- **Balanced `r`-partite lower bound**: for `1 ≤ r`, every non-`r`-partite `r`-uniform hypergraph
`F` has single-hypergraph Turán density at least `r! / r ^ r`. -/
theorem factorial_div_pow_le_singleTuranDensity_of_not_isPartite {r : ℕ} (hr : 1 ≤ r)
    {U : Type*} [Fintype U] {F : UniformHypergraph r U} (h : ¬ F.IsPartite) :
    (r.factorial : ℝ) / (r : ℝ) ^ r ≤ singleTuranDensity F := by
  have hmul_top : Tendsto (fun t : ℕ ↦ r * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ le_trans ht (Nat.le_mul_of_pos_left t hr)⟩
  refine ge_of_tendsto ((tendsto_factorial_mul_singleTuranNumber_div_pow F).comp hmul_top) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hnum : t ^ r ≤ singleTuranNumber F (r * t) := by
    rw [← card_edges_balancedPartite_mul hr t]
    exact card_edges_le_singleTuranNumber (not_embeds_balancedPartite_of_not_isPartite hr h)
  dsimp only [Function.comp_apply]
  calc (r.factorial : ℝ) / (r : ℝ) ^ r
      = (r.factorial : ℝ) * ((t : ℝ) ^ r) / (((r * t : ℕ) : ℝ) ^ r) := by
          rw [Nat.cast_mul, mul_pow]; field_simp [hr0, ht0]
    _ ≤ (r.factorial : ℝ) * (singleTuranNumber F (r * t) : ℝ) / (((r * t : ℕ) : ℝ) ^ r) := by
          gcongr; exact_mod_cast hnum

/-- **Erdős's 1964 zero-density characterization**: for `1 ≤ r`, `singleTuranDensity F = 0` if and
only if `F` is `r`-partite. -/
theorem singleTuranDensity_eq_zero_iff_isPartite {r : ℕ} (hr : 1 ≤ r) {U : Type*} [Fintype U]
    {F : UniformHypergraph r U} : singleTuranDensity F = 0 ↔ F.IsPartite := by
  refine ⟨fun hzero ↦ ?_, singleTuranDensity_eq_zero_of_isPartite⟩
  by_contra hnot
  have hlo := factorial_div_pow_le_singleTuranDensity_of_not_isPartite hr hnot
  have hpos : (0 : ℝ) < (r.factorial : ℝ) / (r : ℝ) ^ r := by
    have : 0 < r.factorial := Nat.factorial_pos r; positivity
  linarith

/-- **Erdős's jump at `0`**: for `1 ≤ r`, no `r`-uniform hypergraph `F` has Turán density in the
open interval `(0, r! / r ^ r)`. -/
theorem not_mem_Ioo_zero_jump_singleTuranDensity {r : ℕ} (hr : 1 ≤ r) {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) :
    singleTuranDensity F ∉ Set.Ioo (0 : ℝ) ((r.factorial : ℝ) / (r : ℝ) ^ r) := by
  rintro ⟨hpos, hlt⟩
  by_cases h : F.IsPartite
  · linarith [singleTuranDensity_eq_zero_of_isPartite h]
  · linarith [factorial_div_pow_le_singleTuranDensity_of_not_isPartite hr h]

end PartiteAndErdos

/-! ### 5. Homomorphism-freeness, finite quotient family, and Turán density spectrum -/

section HomTuranAndSpectrum

open Filter

/-- An `r`-uniform hypergraph `H` is **`F`-homomorphism-free** (`F.IsHomFree H`) if there is no
homomorphism `φ : U → V` from `F` to `H`. -/
def IsHomFree {r : ℕ} {U V : Type*} [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) : Prop :=
  ∀ φ : U → V, ¬ F.IsHom H φ

/-- Definitional unfolding of `F.IsHomFree H`. -/
lemma isHomFree_def {r : ℕ} {U V : Type*} [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    F.IsHomFree H = ∀ φ : U → V, ¬ F.IsHom H φ := by rfl

/-- Equivalence characterization of `F.IsHomFree H`. -/
@[simp, grind =] lemma isHomFree_iff {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    F.IsHomFree H ↔ ∀ φ : U → V, ¬ F.IsHom H φ := Iff.rfl

/-- If `H` is `F`-homomorphism-free, then `F` does not embed into `H`. -/
theorem IsHomFree.not_embeds {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (h : F.IsHomFree H) :
    ¬ F.Embeds H := fun hemb ↦ let ⟨f, hf⟩ := embeds_iff.mp hemb; h f (isEmbed_iff.mp hf).2

/-- The family of canonical `Fin m` representatives of `r`-uniform hypergraphs `F'` carried on
finite subsets `S ⊆ U` into which `F` admits a homomorphism. -/
def homQuotientFamily {r : ℕ} {U : Type*} (F : UniformHypergraph r U) :
    Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  {G | ∃ (S : Finset U) (F' : UniformHypergraph r ↥S),
    (∃ φ : U → ↥S, @IsHom r ↥S U (Classical.decEq ↥S) F F' φ) ∧ G ∈ singletonFamily F'}

/-- Unfolding of `homQuotientFamily F` under `[DecidableEq U]`. -/
lemma homQuotientFamily_def {r : ℕ} {U : Type*} [DecidableEq U]
    (F : UniformHypergraph r U) :
    homQuotientFamily F =
      {G | ∃ (S : Finset U) (F' : UniformHypergraph r ↥S),
        (∃ φ : U → ↥S, F.IsHom F' φ) ∧ G ∈ singletonFamily F'} := by
  ext G; simp only [homQuotientFamily, Set.mem_ofPred_eq]
  refine exists_congr fun S ↦ ?_
  rw [Subsingleton.elim (Classical.decEq ↥S) (inferInstance : DecidableEq ↥S)]

/-- A pair `G = ⟨m, H₀⟩` belongs to `homQuotientFamily F` if and only if `m ≤ Fintype.card U` and
there exists a homomorphism `φ : U → Fin m` from `F` to `H₀`. -/
theorem mem_homQuotientFamily_iff_le {r : ℕ} {U : Type*} [Fintype U]
    {F : UniformHypergraph r U} {G : Σ m : ℕ, UniformHypergraph r (Fin m)} :
    G ∈ homQuotientFamily F ↔ G.1 ≤ Fintype.card U ∧ ∃ φ : U → Fin G.1, F.IsHom G.2 φ := by
  classical
  rw [homQuotientFamily_def]
  refine ⟨fun ⟨S, _, ⟨φ₀, hφ₀⟩, hG⟩ ↦ ?_, fun ⟨hm, φ, hφ⟩ ↦ ?_⟩
  · rw [singletonFamily_def] at hG; rcases hG with ⟨hm, hiso⟩; rcases isIso_iff.mp hiso with ⟨ψ⟩
    exact ⟨hm ▸ (Fintype.card_coe S).trans_le (card_le_univ S), ψ ∘ φ₀,
      (isEmbed_iff.mp ψ.isInducedEmbed.isEmbed).2.comp hφ₀⟩
  · rcases exists_subset_card_eq (show G.1 ≤ #(univ : Finset U) by simpa using hm) with
      ⟨S, -, hScard⟩
    let eS : ↥S ≃ Fin G.1 := S.equivFinOfCardEq hScard
    let F' : UniformHypergraph r ↥S := G.2.mapEquiv eS.symm
    have hiso : G.2.Iso F' := G.2.isoMapEquiv eS.symm
    refine ⟨S, F', ⟨hiso ∘ φ, (isEmbed_iff.mp hiso.isInducedEmbed.isEmbed).2.comp hφ⟩, ?_⟩
    rw [singletonFamily_def]
    exact ⟨(Fintype.card_coe S).trans hScard |>.symm, isIso_iff.mpr ⟨hiso.symm⟩⟩

/-- `singletonFamily F` is contained in `homQuotientFamily F`. -/
theorem singletonFamily_subset_homQuotientFamily {r : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) : singletonFamily F ⊆ homQuotientFamily F := fun _ hG ↦ by
  rw [singletonFamily_def] at hG; rcases hG with ⟨hm, hiso⟩; rcases isIso_iff.mp hiso with ⟨ψ⟩
  exact mem_homQuotientFamily_iff_le.mpr ⟨hm.le, ψ, (isEmbed_iff.mp ψ.isInducedEmbed.isEmbed).2⟩

/-- The homomorphism-image family `homQuotientFamily F` is finite. -/
theorem finite_homQuotientFamily {r : ℕ} {U : Type*} [Finite U]
    (F : UniformHypergraph r U) : (homQuotientFamily F).Finite := by
  let _ : Fintype U := Fintype.ofFinite U
  have hfin_m : ∀ m : ℕ, Finite (UniformHypergraph r (Fin m)) := fun m ↦
    Finite.of_injective UniformHypergraph.edges fun _ _ ↦ UniformHypergraph.ext
  have hsup : (⋃ m ∈ Set.Iic (Fintype.card U),
      (Sigma.mk m) '' (Set.univ : Set (UniformHypergraph r (Fin m)))).Finite :=
    (Set.finite_le_nat (Fintype.card U)).biUnion fun m _ ↦
      have := hfin_m m; Set.finite_univ.image (Sigma.mk m)
  exact hsup.subset fun G hG ↦
    Set.mem_biUnion (mem_homQuotientFamily_iff_le.mp hG).1 ⟨G.2, Set.mem_univ _, rfl⟩

/-- A host `H` is `(homQuotientFamily F)`-free if and only if `F.IsHomFree H`. -/
theorem isFree_homQuotientFamily_iff_isHomFree {r : ℕ} {U V : Type*} [Finite U] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    H.IsFree (homQuotientFamily F) ↔ F.IsHomFree H := by
  let _ : Fintype U := Fintype.ofFinite U
  rw [isFree_iff, isHomFree_iff]
  refine ⟨fun hfree φ hφ ↦ ?_, fun hhomfree _ hG hemb ↦ ?_⟩
  · let T : Finset V := (univ : Finset U).image φ
    let eT : ↥T ≃ Fin #T := T.equivFinOfCardEq rfl
    let H_T : UniformHypergraph r ↥T := H.restrictSubhypergraph T (H.induce T).edges Subset.rfl
    let G₀ : UniformHypergraph r (Fin #T) := H_T.mapEquiv eT
    let φ_T : U → ↥T := fun u ↦ ⟨φ u, mem_image_of_mem φ (mem_univ u)⟩
    have hφ_T : F.IsHom H_T φ_T := isHom_iff.mpr fun e he ↦ by
      rw [mem_edges_restrictSubhypergraph_iff, image_image]
      change e.image φ ∈ (H.induce T).edges
      exact mem_induce_edges_iff.mpr ⟨(isHom_iff.mp hφ) e he, image_subset_image (subset_univ e)⟩
    exact hfree ⟨#T, G₀⟩
      (mem_homQuotientFamily_iff_le.mpr ⟨card_image_le.trans_eq card_univ,
        H_T.isoMapEquiv eT ∘ φ_T,
        (isEmbed_iff.mp (H_T.isoMapEquiv eT).isInducedEmbed.isEmbed).2.comp hφ_T⟩)
      (isIso_embeds (isIso_iff.mpr ⟨(H_T.isoMapEquiv eT).symm⟩)
        (restrictSubhypergraph_embeds H T (H.induce T).edges Subset.rfl))
  · rcases mem_homQuotientFamily_iff_le.mp hG with ⟨_, φ, hφ⟩
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact hhomfree (f ∘ φ) ((isEmbed_iff.mp hf).2.comp hφ)

/-- The **homomorphism Turán number** `ex_hom(n, F)` of `F`, defined as
`turanNumber r (homQuotientFamily F) n`. -/
noncomputable def homTuranNumber {r : ℕ} {U : Type*}
    (F : UniformHypergraph r U) (n : ℕ) : ℕ :=
  turanNumber r (homQuotientFamily F) n

/-- Definitional unfolding of `homTuranNumber F n`. -/
lemma homTuranNumber_def {r : ℕ} {U : Type*} (F : UniformHypergraph r U) (n : ℕ) :
    homTuranNumber F n = turanNumber r (homQuotientFamily F) n := by rfl

/-- Any `F`-homomorphism-free `r`-uniform hypergraph on `Fin n` has at most `homTuranNumber F n`
hyperedges. -/
theorem card_edges_le_homTuranNumber {r n : ℕ} {U : Type*} [Finite U]
    {F : UniformHypergraph r U} {H : UniformHypergraph r (Fin n)} (hH : F.IsHomFree H) :
    #H.edges ≤ homTuranNumber F n := by
  rw [homTuranNumber_def]
  exact card_edges_le_turanNumber (isFree_homQuotientFamily_iff_isHomFree.mpr hH)

/-- Any `F`-homomorphism-free `r`-uniform hypergraph on a finite type `V` has at most
`homTuranNumber F (Fintype.card V)` hyperedges. -/
theorem card_edges_le_homTuranNumber_of_fintype {r : ℕ} {U V : Type*} [Finite U]
    [Fintype V] [DecidableEq V] {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hH : F.IsHomFree H) : #H.edges ≤ homTuranNumber F (Fintype.card V) := by
  rw [homTuranNumber_def]
  exact card_edges_le_turanNumber_of_fintype (isFree_homQuotientFamily_iff_isHomFree.mpr hH)

/-- If `empty r (Fin n)` is `F`-homomorphism-free, some `F`-homomorphism-free `H` on `Fin n`
attains `homTuranNumber F n`. -/
theorem exists_isHomFree_card_edges_eq_homTuranNumber {r n : ℕ} {U : Type*} [Finite U]
    {F : UniformHypergraph r U} (hempty : F.IsHomFree (empty r (Fin n))) :
    ∃ H : UniformHypergraph r (Fin n), F.IsHomFree H ∧ #H.edges = homTuranNumber F n := by
  rcases exists_isFree_card_edges_eq_turanNumber
    (isFree_homQuotientFamily_iff_isHomFree.mpr hempty) with ⟨H, hH, hcard⟩
  exact ⟨H, isFree_homQuotientFamily_iff_isHomFree.mp hH, hcard⟩

/-- The **homomorphism Turán density** `π_hom(F)` of `F`, defined as
`turanDensity r (homQuotientFamily F)`. -/
noncomputable def homTuranDensity {r : ℕ} {U : Type*}
    (F : UniformHypergraph r U) : ℝ :=
  turanDensity r (homQuotientFamily F)

/-- Definitional unfolding of `homTuranDensity F`. -/
lemma homTuranDensity_def {r : ℕ} {U : Type*} (F : UniformHypergraph r U) :
    homTuranDensity F = turanDensity r (homQuotientFamily F) := by rfl

/-- `homTuranDensity F` is nonnegative. -/
theorem homTuranDensity_nonneg {r : ℕ} {U : Type*} (F : UniformHypergraph r U) :
    0 ≤ homTuranDensity F := turanDensity_nonneg r (homQuotientFamily F)

/-- For every `r ≤ n`, `homTuranDensity F ≤ (homTuranNumber F n : ℝ) / (n.choose r : ℝ)`. -/
theorem homTuranDensity_le_homTuranNumber_div_choose {r n : ℕ} {U : Type*}
    (F : UniformHypergraph r U) (hrn : r ≤ n) :
    homTuranDensity F ≤ (homTuranNumber F n : ℝ) / (n.choose r : ℝ) :=
  turanDensity_le_turanNumber_div_choose (homQuotientFamily F) hrn

/-- Since every embedding is a homomorphism, `homTuranNumber F n ≤ singleTuranNumber F n`. -/
theorem homTuranNumber_le_singleTuranNumber {r : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) (n : ℕ) : homTuranNumber F n ≤ singleTuranNumber F n := by
  rw [homTuranNumber_def, singleTuranNumber_def]
  exact turanNumber_mono_family (singletonFamily_subset_homQuotientFamily F) n

/-- Since every embedding is a homomorphism, `homTuranDensity F ≤ singleTuranDensity F`. -/
theorem homTuranDensity_le_singleTuranDensity {r : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) : homTuranDensity F ≤ singleTuranDensity F := by
  rw [homTuranDensity_def, singleTuranDensity_def]
  exact turanDensity_mono_family (singletonFamily_subset_homQuotientFamily F)

/-- The normalized homomorphism Turán numbers `n ↦ (homTuranNumber F n : ℝ) / (n.choose r : ℝ)`
are antitone on `Set.Ici r`. -/
theorem antitoneOn_homTuranNumber_div_choose {r : ℕ} {U : Type*}
    (F : UniformHypergraph r U) :
    AntitoneOn (fun n : ℕ ↦ (homTuranNumber F n : ℝ) / (n.choose r : ℝ)) (Set.Ici r) := by
  simp_rw [homTuranNumber_def]
  exact antitoneOn_turanNumber_div_choose r (homQuotientFamily F)

/-- Convergence of `(homTuranNumber F n : ℝ) / (n.choose r : ℝ)` to `homTuranDensity F` as
`n → ∞`. -/
theorem tendsto_homTuranNumber_div_choose_homTuranDensity {r : ℕ} {U : Type*}
    (F : UniformHypergraph r U) :
    Tendsto (fun n : ℕ ↦ (homTuranNumber F n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (homTuranDensity F)) := by
  rw [homTuranDensity_def]; simp_rw [homTuranNumber_def]
  exact tendsto_turanNumber_div_choose_turanDensity r (homQuotientFamily F)

/-- The **Turán density spectrum** `Π^{(r)}` of single `r`-uniform hypergraphs: the set of all
values `singleTuranDensity F` as `F` ranges over finite `r`-uniform hypergraphs on `Fin m`. -/
noncomputable def turanDensitySpectrum (r : ℕ) : Set ℝ :=
  Set.range fun F : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ singleTuranDensity F.2

/-- Definitional unfolding of `turanDensitySpectrum r`. -/
lemma turanDensitySpectrum_def (r : ℕ) :
    turanDensitySpectrum r =
      Set.range fun F : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ singleTuranDensity F.2 := by rfl

/-- Membership characterization for `turanDensitySpectrum r`. -/
@[simp, grind =] lemma mem_turanDensitySpectrum_iff {r : ℕ} {x : ℝ} :
    x ∈ turanDensitySpectrum r ↔
      ∃ (m : ℕ) (F : UniformHypergraph r (Fin m)), singleTuranDensity F = x := by
  rw [turanDensitySpectrum_def, Set.mem_range, Sigma.exists]

/-- For every `r`-uniform hypergraph `F` on a finite vertex type `U`, `singleTuranDensity F` lies
in `turanDensitySpectrum r`. -/
theorem singleTuranDensity_mem_turanDensitySpectrum {r : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) : singleTuranDensity F ∈ turanDensitySpectrum r := by
  let φ : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  exact mem_turanDensitySpectrum_iff.mpr
    ⟨Fintype.card U, F.mapEquiv φ,
      (singleTuranDensity_congr (isIso_iff.mpr ⟨F.isoMapEquiv φ⟩)).symm⟩

/-- Every single-hypergraph Turán density in `turanDensitySpectrum r` belongs to `[0, 1]`. -/
theorem turanDensitySpectrum_subset_Icc (r : ℕ) : turanDensitySpectrum r ⊆ Set.Icc 0 1 := by
  rintro x ⟨⟨_, F⟩, rfl⟩; exact ⟨singleTuranDensity_nonneg F, singleTuranDensity_le_one F⟩

/-- For `1 ≤ r`, `0` belongs to `turanDensitySpectrum r` (witnessed by `balancedPartite r r`). -/
theorem zero_mem_turanDensitySpectrum {r : ℕ} (hr : 1 ≤ r) :
    (0 : ℝ) ∈ turanDensitySpectrum r :=
  mem_turanDensitySpectrum_iff.mpr
    ⟨r, balancedPartite r r,
      singleTuranDensity_eq_zero_of_isPartite (isPartite_balancedPartite hr r)⟩

end HomTuranAndSpectrum

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness for `IsPartite`: the single-edge `3`-uniform hypergraph `complete 3 (Fin 3)`
is `3`-partite. -/
theorem isPartite_complete_three_fin3 : (complete 3 (Fin 3)).IsPartite :=
  ⟨id, fun _ _ ↦ Function.injective_id.injOn⟩

/-- Negative witness for `IsPartite`: the complete `3`-uniform hypergraph `complete 3 (Fin 4)` is
not `3`-partite. -/
theorem not_isPartite_complete_three_fin4 : ¬ (complete 3 (Fin 4)).IsPartite := by
  rintro ⟨c, hc⟩
  obtain ⟨x, y, hxy, hcxy⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt c (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
  have hrem_pos : 0 < #((univ : Finset (Fin 4)) \ {x, y}) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]; decide
  rcases card_pos.mp hrem_pos with ⟨z, hz⟩
  rcases mem_sdiff.mp hz with ⟨-, hzxy⟩
  have hzx : z ≠ x := by rintro rfl; exact hzxy (mem_insert_self z {y})
  have hzy : z ≠ y := by rintro rfl; exact hzxy (mem_insert_of_mem (mem_singleton_self z))
  have hx_not_yz : x ∉ ({y, z} : Finset (Fin 4)) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxy, hzx.symm⟩
  have he : ({x, y, z} : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).edges :=
    mem_edges_complete.mpr (by rw [card_insert_of_notMem hx_not_yz, card_pair hzy.symm])
  exact hxy (hc _ he (mem_insert_self x _) (mem_insert_of_mem (mem_insert_self y _)) hcxy)

/-- Hypothesis sharpness for `t ≥ 1` in blow-up Turán invariance: at `t = 0`,
`singleTuranDensity ((complete 3 (Fin 4)).uniformBlowup 0) = 0`, which is strictly smaller than
`singleTuranDensity (complete 3 (Fin 4))`. -/
theorem singleTuranDensity_uniformBlowup_zero_ne :
    singleTuranDensity ((complete 3 (Fin 4)).uniformBlowup 0) ≠
      singleTuranDensity (complete 3 (Fin 4)) := by
  have hzero : singleTuranDensity ((complete 3 (Fin 4)).uniformBlowup 0) = 0 :=
    singleTuranDensity_eq_zero_of_isPartite
      ⟨fun p ↦ Fin.elim0 p.2, fun _ _ p _ ↦ Fin.elim0 p.2⟩
  have hlo := factorial_div_pow_le_singleTuranDensity_of_not_isPartite
    (by decide : 1 ≤ 3) not_isPartite_complete_three_fin4
  have hpos : (0 : ℝ) < (Nat.factorial 3 : ℝ) / (3 : ℝ) ^ 3 := by norm_num
  linarith

/-- Hypothesis sharpness for `1 ≤ m` in `embeds_blowupVertex_iff`: when `m = 0`, blowing up an
isolated vertex `2` of `(complete 2 (Fin 3)).induce {0, 1}` retains the edge `{0, 1}`, so the
`0`-blow-up does not embed into `empty 2 (Fin 2)` even though the `∀ t ∈ ∅` condition holds
vacuously. -/
theorem not_embeds_blowupVertex_zero_witness :
    ¬ (((complete 2 (Fin 3)).induce {0, 1}).blowupVertex 2 0).Embeds (empty 2 (Fin 2)) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨_, hg⟩
  let e : Finset ({u : Fin 3 // u ≠ 2} ⊕ Fin 0) := {Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩}
  have he : e ∈ (((complete 2 (Fin 3)).induce {0, 1}).blowupVertex 2 0).edges := by
    rw [mem_edges_blowupVertex_iff]
    refine ⟨card_pair (by decide), ?_⟩
    rw [mem_induce_edges_iff, mem_edges_complete]
    have himg : e.image (blowupVertexProj (2 : Fin 3)) = {0, 1} := by decide
    rw [himg]; exact ⟨by decide, Subset.rfl⟩
  have hedge := (isHom_iff.mp (isEmbed_iff.mp hg).2) e he
  rw [edges_empty] at hedge; exact notMem_empty _ hedge

end Witnesses

end TauCeti.UniformHypergraph
