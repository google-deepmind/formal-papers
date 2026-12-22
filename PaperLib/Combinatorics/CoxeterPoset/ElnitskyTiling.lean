module

public import PaperLib.Combinatorics.CoxeterPoset.ElnitskyBruhat
public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder

/-!
# Coxeter E-Embeddings and Elnitsky Polygon Tilings

Develops Elnitsky's E-embedding condition and word-indexed polygon tilings for general Coxeter
systems `cs : CoxeterSystem M W` (Elnitsky 1997; Björner–Brenti 2005):

* `CoxeterSystem.IsEEmbedding`: an injective homomorphism `φ : W →* Equiv.Perm (Fin n)` carrying
  `cs.RightWeakLE` into `(TauCeti.permCoxeterSystem n).BruhatLE`, equivalently characterized via
  strict weak comparisons or simple right-extension covers.
* `Elnitsky.embBorder`, `Elnitsky.embHorizCoord`, `Elnitsky.embPolygon`, `Elnitsky.embStdPolygon`,
  `Elnitsky.embPolygonInterior`, `Elnitsky.strictEmbPolygonInterior`, `Elnitsky.EmbBorderPrecedes`,
  and `Elnitsky.IsEmbTile`: pulled-back polygon geometry along `φ`.
* `Elnitsky.wordTiling`, `Elnitsky.tilingSet`, and `Elnitsky.IsWordTiling`: the tiling of
  `embStdPolygon φ α (cs.wordProd ω)` by consecutive prefix-product tiles of a reduced word `ω`,
  proved via `CoxeterSystem.IsEEmbedding.isWordTiling_of_isReduced`,
  `Elnitsky.wordTiling_mem_tilingSet`, `Elnitsky.sUnion_wordTiling_eq_embStdPolygon`,
  `Elnitsky.disjoint_strictEmbPolygonInterior_wordProd_take`, and
  `Elnitsky.biUnion_embPolygonInterior_eq`.
* Positive and negative witnesses on `TauCeti.permCoxeterSystem 3` at `α = π / 4`.

## References

* S. Elnitsky, *Rhombic tilings of polygons and classes of reduced words in Coxeter groups*,
  J. Combin. Theory Ser. A 77(2) (1997), 193–221.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005).
* Robert Nicolaides, Peter Rowley, *The Bruhat Order of a Finite Coxeter Group and Elnitsky
  Tilings*, arXiv:2407.07975 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti

/-! ### Section 1: E-Embeddings of Coxeter Systems -/

namespace CoxeterSystem

section EEmbedding

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An **E-embedding** of a Coxeter system `cs` into a symmetric group `Equiv.Perm (Fin n)` is
an injective group homomorphism `φ : W →* Equiv.Perm (Fin n)` carrying the right weak order on
`cs` into the strong Bruhat order on `TauCeti.permCoxeterSystem n` (Elnitsky 1997). -/
def IsEEmbedding {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) : Prop :=
  Function.Injective φ ∧
    ∀ u v : W, cs.RightWeakLE u v → (permCoxeterSystem n).BruhatLE (φ u) (φ v)

theorem isEEmbedding_def {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) :
    cs.IsEEmbedding φ = (Function.Injective φ ∧
      ∀ u v : W, cs.RightWeakLE u v → (permCoxeterSystem n).BruhatLE (φ u) (φ v)) :=
  rfl

/-- An E-embedding is equivalently an injective homomorphism carrying strict right weak order
comparisons to strong Bruhat comparisons. -/
theorem isEEmbedding_iff_strict {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) :
    cs.IsEEmbedding φ ↔ Function.Injective φ ∧
      ∀ u v : W, u ≠ v → cs.RightWeakLE u v →
        (permCoxeterSystem n).BruhatLE (φ u) (φ v) := by
  rw [isEEmbedding_def]
  refine ⟨fun ⟨hinj, hmono⟩ ↦ ⟨hinj, fun u v _ huv ↦ hmono u v huv⟩,
    fun ⟨hinj, hstrict⟩ ↦ ⟨hinj, fun u v huv ↦ ?_⟩⟩
  rcases eq_or_ne u v with rfl | hne
  · exact (permCoxeterSystem n).bruhatLE_refl (φ u)
  · exact hstrict u v hne huv

/-- An E-embedding is equivalently an injective homomorphism mapping every length-increasing simple
right-multiplication cover step to a strong Bruhat comparison. -/
theorem isEEmbedding_iff_length_mul_simple {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) :
    cs.IsEEmbedding φ ↔ Function.Injective φ ∧
      ∀ (w : W) (i : B), cs.length (w * cs.simple i) = cs.length w + 1 →
        (permCoxeterSystem n).BruhatLE (φ w) (φ (w * cs.simple i)) := by
  rw [isEEmbedding_def]
  refine ⟨fun ⟨hinj, hmono⟩ ↦ ⟨hinj, fun w i hlen ↦ hmono w (w * cs.simple i) ?_⟩,
    fun ⟨hinj, hstep⟩ ↦ ⟨hinj, fun u v huv ↦ ?_⟩⟩
  · rw [cs.rightWeakLE_iff, inv_mul_cancel_left, cs.length_simple]
    exact hlen.symm
  · obtain ⟨ω₁, ω₂, hred, rfl, rfl⟩ := cs.rightWeakLE_iff_exists_isReduced_append.mp huv
    suffices H : ∀ (ω₂ ω₁ : List B), cs.IsReduced (ω₁ ++ ω₂) →
        (permCoxeterSystem n).BruhatLE (φ (cs.wordProd ω₁)) (φ (cs.wordProd (ω₁ ++ ω₂))) from
      H ω₂ ω₁ hred
    intro ω₂
    induction ω₂ with
    | nil =>
      intro ω₁ _
      simpa using (permCoxeterSystem n).bruhatLE_refl _
    | cons i ω₂ ih =>
      intro ω₁ hred'
      have htake1 : (ω₁ ++ i :: ω₂).take (ω₁ ++ [i]).length = ω₁ ++ [i] := by
        simp [List.take_append]
      have hred1 : cs.IsReduced (ω₁ ++ [i]) := by
        rw [← htake1]
        exact hred'.take (ω₁ ++ [i]).length
      have htake0 : (ω₁ ++ i :: ω₂).take ω₁.length = ω₁ := List.take_left
      have hred0 : cs.IsReduced ω₁ := by
        rw [← htake0]
        exact hred'.take ω₁.length
      have hlen : cs.length (cs.wordProd ω₁ * cs.simple i) = cs.length (cs.wordProd ω₁) + 1 := by
        rw [← cs.wordProd_singleton i, ← cs.wordProd_append, hred1.eq, hred0.eq,
          List.length_append, List.length_singleton]
      have h1 := hstep (cs.wordProd ω₁) i hlen
      rw [← cs.wordProd_singleton i, ← cs.wordProd_append] at h1
      have h2 := ih (ω₁ ++ [i]) (by simpa [List.append_assoc] using hred')
      simpa [List.append_assoc] using h1.trans h2

namespace IsEEmbedding

variable {cs}

/-- Underlying homomorphism injectivity of an E-embedding. -/
theorem injective {n : ℕ} {φ : W →* Equiv.Perm (Fin n)} (hφ : cs.IsEEmbedding φ) :
    Function.Injective φ :=
  ((cs.isEEmbedding_def φ) ▸ hφ).1

/-- Monotonicity from `cs.RightWeakLE` to `(TauCeti.permCoxeterSystem n).BruhatLE`. -/
theorem bruhatLE_of_rightWeakLE {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {u v : W} (huv : cs.RightWeakLE u v) :
    (permCoxeterSystem n).BruhatLE (φ u) (φ v) :=
  ((cs.isEEmbedding_def φ) ▸ hφ).2 u v huv

end IsEEmbedding

end EEmbedding

end CoxeterSystem

/-! ### Section 2: Embedded Borders, Polygons, Tiles, and Word Tilings -/

namespace Elnitsky

section EmbeddedGeometry

variable {B W : Type*} [Group W] {n : ℕ}

/-- The Elnitsky border of `w : W` pulled back along `φ : W →* Equiv.Perm (Fin n)` at angle `α`.
-/
noncomputable def embBorder (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) : Set (ℝ × ℝ) :=
  border α (φ w)

theorem embBorder_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) :
    embBorder φ α w = border α (φ w) := rfl

/-- The horizontal coordinate on `embBorder φ α w` at height `y`. -/
noncomputable def embHorizCoord (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) (y : ℝ) : ℝ :=
  horizCoord α (φ w) y

theorem embHorizCoord_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) (y : ℝ) :
    embHorizCoord φ α w y = horizCoord α (φ w) y := rfl

/-- The closed Elnitsky polygon bounded on the left by `φ u` and on the right by `φ v`. -/
noncomputable def embPolygon (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) : Set (ℝ × ℝ) :=
  ePolygon α (φ u) (φ v)

theorem embPolygon_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    embPolygon φ α u v = ePolygon α (φ u) (φ v) := rfl

@[simp]
theorem mem_embPolygon_iff {φ : W →* Equiv.Perm (Fin n)} {α : ℝ} {u v : W} {p : ℝ × ℝ} :
    p ∈ embPolygon φ α u v ↔ p.2 ∈ Set.Icc 0 (maxHeight n α) ∧
      embHorizCoord φ α u p.2 ≤ p.1 ∧ p.1 ≤ embHorizCoord φ α v p.2 :=
  Iff.rfl

/-- The standard Elnitsky polygon `P(w)` bounded on the left by `φ 1 = 1` and on the right by
`φ w`. -/
noncomputable def embStdPolygon (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) : Set (ℝ × ℝ) :=
  embPolygon φ α 1 w

theorem embStdPolygon_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) :
    embStdPolygon φ α w = embPolygon φ α 1 w := rfl

theorem embStdPolygon_eq_ePolygonId (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) :
    embStdPolygon φ α w = ePolygonId α (φ w) := by
  rw [embStdPolygon_def, embPolygon_def, map_one, ePolygonId_def]

@[simp]
theorem mem_embStdPolygon_iff {φ : W →* Equiv.Perm (Fin n)} {α : ℝ} {w : W} {p : ℝ × ℝ} :
    p ∈ embStdPolygon φ α w ↔ p.2 ∈ Set.Icc 0 (maxHeight n α) ∧
      embHorizCoord φ α 1 p.2 ≤ p.1 ∧ p.1 ≤ embHorizCoord φ α w p.2 :=
  Iff.rfl

/-- The half-open tiling interior of `embPolygon φ α u v`. -/
noncomputable def embPolygonInterior (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    Set (ℝ × ℝ) :=
  ePolygonInterior α (φ u) (φ v)

theorem embPolygonInterior_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    embPolygonInterior φ α u v = ePolygonInterior α (φ u) (φ v) := rfl

@[simp]
theorem mem_embPolygonInterior_iff {φ : W →* Equiv.Perm (Fin n)} {α : ℝ} {u v : W} {p : ℝ × ℝ} :
    p ∈ embPolygonInterior φ α u v ↔ p.2 ∈ Set.Ioo 0 (maxHeight n α) ∧
      embHorizCoord φ α u p.2 ≤ p.1 ∧ p.1 < embHorizCoord φ α v p.2 :=
  Iff.rfl

@[simp]
theorem embPolygonInterior_self (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) :
    embPolygonInterior φ α w w = ∅ :=
  ePolygonInterior_self α (φ w)

theorem embPolygonInterior_subset_embPolygon (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    embPolygonInterior φ α u v ⊆ embPolygon φ α u v :=
  ePolygonInterior_subset_ePolygon α (φ u) (φ v)

/-- The strict open interior of `embPolygon φ α u v`. -/
noncomputable def strictEmbPolygonInterior (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    Set (ℝ × ℝ) :=
  strictEPolygonInterior α (φ u) (φ v)

theorem strictEmbPolygonInterior_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    strictEmbPolygonInterior φ α u v = strictEPolygonInterior α (φ u) (φ v) := rfl

@[simp]
theorem mem_strictEmbPolygonInterior_iff {φ : W →* Equiv.Perm (Fin n)} {α : ℝ} {u v : W}
    {p : ℝ × ℝ} : p ∈ strictEmbPolygonInterior φ α u v ↔ p.2 ∈ Set.Ioo 0 (maxHeight n α) ∧
      embHorizCoord φ α u p.2 < p.1 ∧ p.1 < embHorizCoord φ α v p.2 :=
  Iff.rfl

theorem strictEmbPolygonInterior_subset_embPolygonInterior (φ : W →* Equiv.Perm (Fin n)) (α : ℝ)
    (u v : W) : strictEmbPolygonInterior φ α u v ⊆ embPolygonInterior φ α u v :=
  strictEPolygonInterior_subset_ePolygonInterior α (φ u) (φ v)

/-- The topological interior of `embPolygon φ α u v` lies inside `strictEmbPolygonInterior`. -/
theorem interior_embPolygon_subset (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    interior (embPolygon φ α u v) ⊆ strictEmbPolygonInterior φ α u v :=
  interior_ePolygon_subset α (φ u) (φ v)

/-- Border precedence pulled back along `φ : W →* Equiv.Perm (Fin n)`. -/
def EmbBorderPrecedes (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) : Prop :=
  BorderPrecedes α (φ u) (φ v)

theorem embBorderPrecedes_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    EmbBorderPrecedes φ α u v = BorderPrecedes α (φ u) (φ v) := rfl

theorem embBorderPrecedes_iff (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    EmbBorderPrecedes φ α u v ↔
      ∀ y ∈ Set.Icc 0 (maxHeight n α), embHorizCoord φ α u y ≤ embHorizCoord φ α v y :=
  Iff.rfl

@[refl]
theorem EmbBorderPrecedes.refl (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) :
    EmbBorderPrecedes φ α w w :=
  BorderPrecedes.refl α (φ w)

@[trans]
theorem EmbBorderPrecedes.trans {φ : W →* Equiv.Perm (Fin n)} {α : ℝ} {u v w : W}
    (huv : EmbBorderPrecedes φ α u v) (hvw : EmbBorderPrecedes φ α v w) :
    EmbBorderPrecedes φ α u w :=
  BorderPrecedes.trans huv hvw

theorem EmbBorderPrecedes.antisymm {φ : W →* Equiv.Perm (Fin n)} (hφ : Function.Injective φ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) {u v : W}
    (huv : EmbBorderPrecedes φ α u v) (hvu : EmbBorderPrecedes φ α v u) : u = v :=
  hφ (BorderPrecedes.antisymm hα huv hvu)

/-- Pulled-back tile predicate: both borders `embBorder φ α u` and `embBorder φ α v` lie inside
`embPolygon φ α u v`. -/
def IsEmbTile (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) : Prop :=
  IsTile α (φ u) (φ v)

theorem isEmbTile_def (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (u v : W) :
    IsEmbTile φ α u v = IsTile α (φ u) (φ v) := rfl

theorem isEmbTile_iff {φ : W →* Equiv.Perm (Fin n)} {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (u v : W) : IsEmbTile φ α u v ↔ EmbBorderPrecedes φ α u v :=
  isTile_iff hα (φ u) (φ v)

@[refl]
theorem IsEmbTile.refl (φ : W →* Equiv.Perm (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (w : W) : IsEmbTile φ α w w :=
  IsTile.refl hα (φ w)

@[trans]
theorem IsEmbTile.trans {φ : W →* Equiv.Perm (Fin n)} {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    {u v w : W} (huv : IsEmbTile φ α u v) (hvw : IsEmbTile φ α v w) : IsEmbTile φ α u w :=
  IsTile.trans hα huv hvw

theorem IsEmbTile.antisymm {φ : W →* Equiv.Perm (Fin n)} (hφ : Function.Injective φ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) {u v : W}
    (huv : IsEmbTile φ α u v) (hvu : IsEmbTile φ α v u) : u = v :=
  hφ (IsTile.antisymm hα huv hvu)

/-- The finite collection of closed Elnitsky tiles along prefix products of `ω : List B`. -/
noncomputable def wordTiling {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (ω : List B) : Set (Set (ℝ × ℝ)) :=
  (fun k ↦ embPolygon φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) ''
    (Finset.range ω.length : Set ℕ)

theorem wordTiling_def {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (ω : List B) :
    wordTiling cs φ α ω =
      (fun k ↦ embPolygon φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) ''
        (Finset.range ω.length : Set ℕ) :=
  rfl

@[simp]
theorem mem_wordTiling_iff {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (ω : List B) (T : Set (ℝ × ℝ)) :
    T ∈ wordTiling cs φ α ω ↔
      ∃ k < ω.length,
        embPolygon φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1))) = T := by
  simp [wordTiling_def]

/-- The set of Elnitsky tilings of `embStdPolygon φ α w` by elementary weak-cover tiles
`embPolygon φ α u (u * cs.simple i)`: collections `S` of such tiles whose topological interiors
are pairwise disjoint and whose union equals `embStdPolygon φ α w` (`∅` when `w = 1`). -/
def tilingSet {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) : Set (Set (Set (ℝ × ℝ))) :=
  {S | (∀ T ∈ S, ∃ u : W, ∃ i : B,
          cs.length (u * cs.simple i) = cs.length u + 1 ∧
          IsEmbTile φ α u (u * cs.simple i) ∧
          T = embPolygon φ α u (u * cs.simple i)) ∧
        S.PairwiseDisjoint interior ∧
        (w = 1 → S = ∅) ∧
        (w ≠ 1 → ⋃₀ S = embStdPolygon φ α w)}

theorem tilingSet_def {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (w : W) :
    tilingSet cs φ α w =
      {S | (∀ T ∈ S, ∃ u : W, ∃ i : B,
              cs.length (u * cs.simple i) = cs.length u + 1 ∧
              IsEmbTile φ α u (u * cs.simple i) ∧
              T = embPolygon φ α u (u * cs.simple i)) ∧
            S.PairwiseDisjoint interior ∧
            (w = 1 → S = ∅) ∧
            (w ≠ 1 → ⋃₀ S = embStdPolygon φ α w)} :=
  rfl

/-- Summary predicate asserting that `ω : List B` gives a valid Elnitsky word tiling under `φ` at
angle `α`: prefix borders precede each other monotonically, consecutive prefix steps form tiles,
consecutive tiles have pairwise disjoint strict interiors, and their half-open interiors cover
`embPolygonInterior φ α 1 (cs.wordProd ω)`. -/
def IsWordTiling {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (ω : List B) : Prop :=
  (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → k₂ ≤ ω.length →
    EmbBorderPrecedes φ α (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take k₂))) ∧
  (∀ k < ω.length,
    IsEmbTile φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) ∧
  (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≠ k₂ → k₁ < ω.length → k₂ < ω.length →
    Disjoint
      (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take (k₁ + 1))))
      (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₂)) (cs.wordProd (ω.take (k₂ + 1))))) ∧
  ((⋃ k ∈ Finset.range ω.length,
      embPolygonInterior φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) =
    embPolygonInterior φ α 1 (cs.wordProd ω))

theorem isWordTiling_def {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (ω : List B) :
    IsWordTiling cs φ α ω =
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → k₂ ≤ ω.length →
          EmbBorderPrecedes φ α (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take k₂))) ∧
        (∀ k < ω.length,
          IsEmbTile φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) ∧
        (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≠ k₂ → k₁ < ω.length → k₂ < ω.length →
          Disjoint
            (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₁))
              (cs.wordProd (ω.take (k₁ + 1))))
            (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₂))
              (cs.wordProd (ω.take (k₂ + 1))))) ∧
        ((⋃ k ∈ Finset.range ω.length,
            embPolygonInterior φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) =
          embPolygonInterior φ α 1 (cs.wordProd ω))) :=
  rfl

theorem isWordTiling_iff {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (φ : W →* Equiv.Perm (Fin n)) (α : ℝ) (ω : List B) :
    IsWordTiling cs φ α ω ↔
      (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → k₂ ≤ ω.length →
        EmbBorderPrecedes φ α (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take k₂))) ∧
      (∀ k < ω.length,
        IsEmbTile φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) ∧
      (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≠ k₂ → k₁ < ω.length → k₂ < ω.length →
        Disjoint
          (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₁))
            (cs.wordProd (ω.take (k₁ + 1))))
          (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₂))
            (cs.wordProd (ω.take (k₂ + 1))))) ∧
      ((⋃ k ∈ Finset.range ω.length,
          embPolygonInterior φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) =
        embPolygonInterior φ α 1 (cs.wordProd ω)) :=
  Iff.rfl

end EmbeddedGeometry

end Elnitsky

/-! ### Section 3: Main E-Embedding Tiling Theorems -/

section TilingTheorems

open Elnitsky

private theorem take_add_one_eq_append {B : Type*} {ω : List B} {k : ℕ} (hk : k < ω.length) :
    ω.take (k + 1) = ω.take k ++ [ω[k]] := by
  induction ω generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact ih (Nat.lt_of_succ_lt_succ hk)

private theorem rightWeakLE_wordProd_take {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {ω : List B} (hω : cs.IsReduced ω) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cs.RightWeakLE (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take k₂)) := by
  have hsplit : ω.take k₁ ++ (ω.take k₂).drop k₁ = ω.take k₂ := by
    have hmin : (ω.take k₂).take k₁ = ω.take k₁ := by
      rw [List.take_take, Nat.min_eq_left hk]
    conv_rhs => rw [← (ω.take k₂).take_append_drop k₁, hmin]
  refine cs.rightWeakLE_iff_exists_isReduced_append.mpr
    ⟨ω.take k₁, (ω.take k₂).drop k₁, ?_, rfl, ?_⟩
  · rw [hsplit]
    exact hω.take k₂
  · rw [hsplit]

private theorem mem_Ico_iff_exists_mono {x : ℕ → ℝ} (hx : Monotone x) (m : ℕ) (a : ℝ) :
    (x 0 ≤ a ∧ a < x m) ↔ ∃ k < m, x k ≤ a ∧ a < x (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ⟨fun ⟨ha0, ham⟩ ↦ ?_, fun ⟨k, hk, hka, hak⟩ ↦
      ⟨(hx (Nat.zero_le k)).trans hka, hak.trans_le (hx (Nat.succ_le_of_lt hk))⟩⟩
    by_cases hm : a < x m
    · obtain ⟨k, hk, h1, h2⟩ := ih.mp ⟨ha0, hm⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hm, ham⟩

private theorem mem_Icc_iff_exists_mono {x : ℕ → ℝ} (hx : Monotone x) {m : ℕ} (hm : 0 < m)
    (a : ℝ) : (x 0 ≤ a ∧ a ≤ x m) ↔ ∃ k < m, x k ≤ a ∧ a ≤ x (k + 1) := by
  refine ⟨fun ⟨ha0, ham⟩ ↦ ?_, fun ⟨k, hk, hka, hak⟩ ↦
    ⟨(hx (Nat.zero_le k)).trans hka, hak.trans (hx (Nat.succ_le_of_lt hk))⟩⟩
  suffices H : ∀ k : ℕ, 0 < k → a ≤ x k → ∃ j < k, x j ≤ a ∧ a ≤ x (j + 1) from
    H m hm ham
  intro k hk hak
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨0, Nat.zero_lt_one, ha0, hak⟩
    · by_cases hle : a ≤ x k
      · obtain ⟨j, hj, h1, h2⟩ := ih hkpos hle
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact ⟨k, Nat.lt_succ_self k, (not_le.mp hle).le, hak⟩

namespace CoxeterSystem.IsEEmbedding

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Under an E-embedding `φ` and `α ∈ [π / 4, π / 2)`, right weak order `cs.RightWeakLE u v`
implies `EmbBorderPrecedes φ α u v`. -/
theorem embBorderPrecedes_of_rightWeakLE {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {u v : W} (huv : cs.RightWeakLE u v) : EmbBorderPrecedes φ α u v := by
  rw [embBorderPrecedes_def]
  exact borderPrecedes_of_bruhatLE hα (hφ.bruhatLE_of_rightWeakLE huv)

/-- Along any reduced word `ω`, prefix borders satisfy `EmbBorderPrecedes` monotonically. -/
theorem embBorderPrecedes_wordProd_take {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    EmbBorderPrecedes φ α (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take k₂)) :=
  hφ.embBorderPrecedes_of_rightWeakLE hα (rightWeakLE_wordProd_take cs hω hk)

/-- Consecutive prefix products of a reduced word `ω` form an Elnitsky tile `IsEmbTile`. -/
theorem isEmbTile_wordProd_take_succ {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) (k : ℕ) :
    IsEmbTile φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1))) := by
  have hIoo : α ∈ Set.Ioo 0 (Real.pi / 2) := ⟨lt_of_lt_of_le (by positivity) hα.1, hα.2⟩
  exact (isEmbTile_iff hIoo _ _).mpr
    (hφ.embBorderPrecedes_wordProd_take hα hω (Nat.le_succ k))

end CoxeterSystem.IsEEmbedding

namespace Elnitsky

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Distinct prefix tiles of a reduced word under an E-embedding have disjoint strict interiors.
-/
theorem disjoint_strictEmbPolygonInterior_wordProd_take {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint
      (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take (k₁ + 1))))
      (strictEmbPolygonInterior φ α (cs.wordProd (ω.take k₂)) (cs.wordProd (ω.take (k₂ + 1)))) := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hk.symm (lt_of_le_of_ne (not_lt.mp hlt) hk.symm)).symm
  rw [Set.disjoint_left]
  intro p hp1 hp2
  simp only [mem_strictEmbPolygonInterior_iff] at hp1 hp2
  have hprec := hφ.embBorderPrecedes_wordProd_take hα hω (Nat.succ_le_of_lt hlt)
  have hle := (embBorderPrecedes_iff φ α _ _).mp hprec p.2 (Set.Ioo_subset_Icc_self hp1.1)
  linarith [hp1.2.2, hp2.2.1, hle]

/-- **Half-open tiling cover theorem**: for any reduced word `ω`, the half-open interiors of the
tiles along `ω` partition `embPolygonInterior φ α 1 (cs.wordProd ω)`. -/
theorem biUnion_embPolygonInterior_eq {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) :
    (⋃ k ∈ Finset.range ω.length,
      embPolygonInterior φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1)))) =
      embPolygonInterior φ α 1 (cs.wordProd ω) := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_range, mem_embPolygonInterior_iff]
  constructor
  · rintro ⟨k, hk, hy, hlo, hhi⟩
    have hmono : Monotone fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2 :=
      fun j₁ j₂ hj ↦ (embBorderPrecedes_iff φ α _ _).mp
        (hφ.embBorderPrecedes_wordProd_take hα hω hj) p.2 (Set.Ioo_subset_Icc_self hy)
    have hpart := (mem_Ico_iff_exists_mono hmono ω.length p.1).mpr ⟨k, hk, hlo, hhi⟩
    rw [List.take_zero, cs.wordProd_nil, List.take_length] at hpart
    exact ⟨hy, hpart⟩
  · rintro ⟨hy, hlo, hhi⟩
    have hmono : Monotone fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2 :=
      fun j₁ j₂ hj ↦ (embBorderPrecedes_iff φ α _ _).mp
        (hφ.embBorderPrecedes_wordProd_take hα hω hj) p.2 (Set.Ioo_subset_Icc_self hy)
    have h0m : (fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2) 0 ≤ p.1 ∧
        p.1 < (fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2) ω.length := by
      simpa [List.take_zero, cs.wordProd_nil, List.take_length] using ⟨hlo, hhi⟩
    obtain ⟨k, hk, h1, h2⟩ := (mem_Ico_iff_exists_mono hmono ω.length p.1).mp h0m
    exact ⟨k, hk, hy, h1, h2⟩

/-- For any nonempty word `ω`, the standard polygon `embStdPolygon φ α (cs.wordProd ω)` is
covered by the union of tiles in `wordTiling cs φ α ω`. -/
theorem embStdPolygon_subset_wordTiling {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) (hne : ω ≠ []) :
    embStdPolygon φ α (cs.wordProd ω) ⊆ ⋃₀ wordTiling cs φ α ω := by
  intro p hp
  simp only [mem_embStdPolygon_iff] at hp
  have hmono : Monotone fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2 :=
    fun j₁ j₂ hj ↦ (embBorderPrecedes_iff φ α _ _).mp
      (hφ.embBorderPrecedes_wordProd_take hα hω hj) p.2 hp.1
  have hpos : 0 < ω.length := List.length_pos_of_ne_nil hne
  have h0m : (fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2) 0 ≤ p.1 ∧
      p.1 ≤ (fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2) ω.length := by
    simpa [List.take_zero, cs.wordProd_nil, List.take_length] using hp.2
  obtain ⟨k, hk, h1, h2⟩ := (mem_Icc_iff_exists_mono hmono hpos p.1).mp h0m
  refine ⟨embPolygon φ α (cs.wordProd (ω.take k)) (cs.wordProd (ω.take (k + 1))), ?_,
    ⟨hp.1, h1, h2⟩⟩
  exact (mem_wordTiling_iff cs φ α ω _).mpr ⟨k, hk, rfl⟩

/-- **Closed tiling cover theorem**: for any nonempty reduced word `ω`, the union of tiles in
`wordTiling cs φ α ω` equals `embStdPolygon φ α (cs.wordProd ω)`. -/
theorem sUnion_wordTiling_eq_embStdPolygon {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) (hne : ω ≠ []) :
    ⋃₀ wordTiling cs φ α ω = embStdPolygon φ α (cs.wordProd ω) := by
  refine Set.Subset.antisymm ?_ (embStdPolygon_subset_wordTiling hφ hα hω hne)
  rintro p ⟨T, hT, hpT⟩
  obtain ⟨k, hk, rfl⟩ := (mem_wordTiling_iff cs φ α ω T).mp hT
  simp only [mem_embPolygon_iff] at hpT
  have hmono : Monotone fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2 :=
    fun j₁ j₂ hj ↦ (embBorderPrecedes_iff φ α _ _).mp
      (hφ.embBorderPrecedes_wordProd_take hα hω hj) p.2 hpT.1
  have h0 : (fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2) 0 ≤ p.1 :=
    (hmono (Nat.zero_le k)).trans hpT.2.1
  have hm : p.1 ≤ (fun j ↦ embHorizCoord φ α (cs.wordProd (ω.take j)) p.2) ω.length :=
    hpT.2.2.trans (hmono (Nat.succ_le_of_lt hk))
  simp only [List.take_zero, cs.wordProd_nil, List.take_length] at h0 hm
  exact ⟨hpT.1, h0, hm⟩

/-- Every reduced word `ω` spelling `w` under an E-embedding produces a member
`wordTiling cs φ α ω ∈ tilingSet cs φ α w`. -/
theorem wordTiling_mem_tilingSet {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) {w : W} (hw : cs.wordProd ω = w) :
    wordTiling cs φ α ω ∈ tilingSet cs φ α w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨k, hk, rfl⟩ := (mem_wordTiling_iff cs φ α ω T).mp hT
    have htake := take_add_one_eq_append hk
    have hred_k : cs.IsReduced (ω.take k) := hω.take k
    have hred_k1 : cs.IsReduced (ω.take (k + 1)) := hω.take (k + 1)
    have hprod : cs.wordProd (ω.take (k + 1)) = cs.wordProd (ω.take k) * cs.simple ω[k] := by
      rw [htake, cs.wordProd_append, cs.wordProd_singleton]
    have hlen : cs.length (cs.wordProd (ω.take k) * cs.simple ω[k]) =
        cs.length (cs.wordProd (ω.take k)) + 1 := by
      rw [← hprod, hred_k1.eq, hred_k.eq, List.length_take_of_le (Nat.succ_le_of_lt hk),
        List.length_take_of_le hk.le]
    have htile : IsEmbTile φ α (cs.wordProd (ω.take k))
        (cs.wordProd (ω.take k) * cs.simple ω[k]) := by
      rw [← hprod]
      exact hφ.isEmbTile_wordProd_take_succ hα hω k
    exact ⟨cs.wordProd (ω.take k), ω[k], hlen, htile, by rw [hprod]⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨k₁, hk₁, rfl⟩ := (mem_wordTiling_iff cs φ α ω T₁).mp hT₁
    obtain ⟨k₂, hk₂, rfl⟩ := (mem_wordTiling_iff cs φ α ω T₂).mp hT₂
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    have hdisj := disjoint_strictEmbPolygonInterior_wordProd_take hφ hα hω hk_ne
    exact hdisj.mono (interior_embPolygon_subset φ α _ _) (interior_embPolygon_subset φ α _ _)
  · intro hw1
    have hnil : ω = [] := List.eq_nil_of_length_eq_zero (by
      rw [← hω.eq, hw, hw1, cs.length_one])
    simp [wordTiling_def, hnil]
  · intro hw_ne
    have hne : ω ≠ [] := fun hnil ↦ hw_ne (by rw [← hw, hnil, cs.wordProd_nil])
    rw [← hw]
    exact sUnion_wordTiling_eq_embStdPolygon hφ hα hω hne

end Elnitsky

namespace CoxeterSystem.IsEEmbedding

open Elnitsky

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **E-embedding word tiling theorem**: every reduced word `ω` of `cs` under an E-embedding `φ`
at angle `α ∈ [π / 4, π / 2)` satisfies `Elnitsky.IsWordTiling cs φ α ω` (Elnitsky 1997). -/
theorem isWordTiling_of_isReduced {n : ℕ} {φ : W →* Equiv.Perm (Fin n)}
    (hφ : cs.IsEEmbedding φ) {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {ω : List B} (hω : cs.IsReduced ω) : IsWordTiling cs φ α ω := by
  refine ⟨fun k₁ k₂ hk _ ↦ hφ.embBorderPrecedes_wordProd_take hα hω hk,
    fun k _ ↦ hφ.isEmbTile_wordProd_take_succ hα hω k,
    fun k₁ k₂ hk _ _ ↦ disjoint_strictEmbPolygonInterior_wordProd_take hφ hα hω hk,
    biUnion_embPolygonInterior_eq hφ hα hω⟩

end CoxeterSystem.IsEEmbedding

/-! ### Section 4: Positive and Negative Witnesses on `TauCeti.permCoxeterSystem 3` -/

namespace Elnitsky

section Witnesses

private theorem pi_div_four_mem_Ico' : Real.pi / 4 ∈ Set.Ico (Real.pi / 4) (Real.pi / 2) :=
  ⟨le_rfl, by linarith [Real.pi_pos]⟩

private theorem perm3_simple_zero :
    (permCoxeterSystem 3).simple (0 : Fin 2) = Equiv.swap (0 : Fin 3) 1 := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]; rfl

private theorem perm3_simple_one :
    (permCoxeterSystem 3).simple (1 : Fin 2) = Equiv.swap (1 : Fin 3) 2 := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]; rfl

/-- The identity homomorphism `MonoidHom.id (Equiv.Perm (Fin n))` is an E-embedding for
`TauCeti.permCoxeterSystem n`. -/
theorem permCoxeterSystem_id_isEEmbedding (n : ℕ) :
    (permCoxeterSystem n).IsEEmbedding (MonoidHom.id (Equiv.Perm (Fin n))) :=
  ⟨Function.injective_id, fun _ _ huv ↦ huv.bruhatLE⟩

/-- Positive word-tiling witness on `TauCeti.permCoxeterSystem 3` at `α = π / 4`: the reduced
longest word `[0, 1, 0]` of length `3` produces a valid 3-rhombus tiling in `tilingSet`. -/
theorem isWordTiling_permThree_longest_witness :
    IsWordTiling (permCoxeterSystem 3) (MonoidHom.id (Equiv.Perm (Fin 3)))
      (Real.pi / 4) ([0, 1, 0] : List (Fin 2)) ∧
    wordTiling (permCoxeterSystem 3) (MonoidHom.id (Equiv.Perm (Fin 3)))
      (Real.pi / 4) ([0, 1, 0] : List (Fin 2)) ∈
      tilingSet (permCoxeterSystem 3) (MonoidHom.id (Equiv.Perm (Fin 3)))
        (Real.pi / 4) ((permCoxeterSystem 3).wordProd ([0, 1, 0] : List (Fin 2))) := by
  have hred : (permCoxeterSystem 3).IsReduced ([0, 1, 0] : List (Fin 2)) := by
    rw [CoxeterSystem.IsReduced, permCoxeterSystem_length_eq_card_inversion,
      CoxeterSystem.wordProd, List.map_cons, List.map_cons, List.map_singleton, List.prod_cons,
      List.prod_cons, List.prod_singleton, perm3_simple_zero, perm3_simple_one]
    decide
  have hφ := permCoxeterSystem_id_isEEmbedding 3
  exact ⟨hφ.isWordTiling_of_isReduced pi_div_four_mem_Ico' hred,
    wordTiling_mem_tilingSet hφ pi_div_four_mem_Ico' hred rfl⟩

/-- Negative E-embedding witness on `TauCeti.permCoxeterSystem 3`: inner conjugation by
`Equiv.swap (0 : Fin 3) 1` is an injective group automorphism yet fails `IsEEmbedding` because
`s₁ ≤_R s₁ * s₀` maps to `(0 2) ≰_B s₀ * s₁` (lengths `3 > 2`). -/
theorem not_isEEmbedding_conj_finThree_witness :
    ¬ (permCoxeterSystem 3).IsEEmbedding
      ((MulAut.conj (Equiv.swap (0 : Fin 3) 1) :
        Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3)).toMonoidHom) := by
  let cs := permCoxeterSystem 3
  let φ := (MulAut.conj (Equiv.swap (0 : Fin 3) 1) :
    Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3)).toMonoidHom
  intro hφ
  let s0 := cs.simple (0 : Fin 2)
  let s1 := cs.simple (1 : Fin 2)
  have hs0_len : cs.length s0 = 1 := cs.length_simple 0
  have hs1_len : cs.length s1 = 1 := cs.length_simple 1
  have hw_len : cs.length (s1 * s0) = 2 := by
    rw [permCoxeterSystem_length_eq_card_inversion]
    simp only [s0, s1, cs, perm3_simple_zero, perm3_simple_one]
    decide
  have hweak : cs.RightWeakLE s1 (s1 * s0) := by
    rw [cs.rightWeakLE_iff, inv_mul_cancel_left, hs1_len, hs0_len, hw_len]
  have hlen_le := (hφ.bruhatLE_of_rightWeakLE hweak).length_le
  have hphi_u : cs.length (φ s1) = 3 := by
    rw [permCoxeterSystem_length_eq_card_inversion]
    simp only [φ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, s1, cs, perm3_simple_one,
      Equiv.swap_inv]
    decide
  have hphi_v : cs.length (φ (s1 * s0)) = 2 := by
    rw [permCoxeterSystem_length_eq_card_inversion]
    simp only [φ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, s0, s1, cs, perm3_simple_zero,
      perm3_simple_one, Equiv.swap_inv]
    decide
  change cs.length (φ s1) ≤ cs.length (φ (s1 * s0)) at hlen_le
  rw [hphi_u, hphi_v] at hlen_le
  omega

/-- Negative word-tiling witness on `TauCeti.permCoxeterSystem 3` at `α = π / 4`: the unreduced
word `[0, 0]` fails `IsWordTiling`. -/
theorem not_isWordTiling_permThree_unreduced_witness :
    ¬ IsWordTiling (permCoxeterSystem 3) (MonoidHom.id (Equiv.Perm (Fin 3)))
      (Real.pi / 4) ([0, 0] : List (Fin 2)) := by
  intro ht
  have hα : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hprec := ((isWordTiling_iff _ _ _ _).mp ht).1 (k₁ := 1) (k₂ := 2) (by decide) (by decide)
  change BorderPrecedes (Real.pi / 4)
    ((permCoxeterSystem 3).wordProd ([0] : List (Fin 2)))
    ((permCoxeterSystem 3).wordProd ([0, 0] : List (Fin 2))) at hprec
  have h0 : (permCoxeterSystem 3).wordProd ([0] : List (Fin 2)) = Equiv.swap 0 1 := by
    rw [CoxeterSystem.wordProd_singleton, perm3_simple_zero]
  have h00 : (permCoxeterSystem 3).wordProd ([0, 0] : List (Fin 2)) = 1 := by
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton, perm3_simple_zero,
      Equiv.swap_mul_self]
  rw [h0, h00] at hprec
  have h10 : BorderPrecedes (Real.pi / 4) (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) :=
    borderPrecedes_of_bruhatLE pi_div_four_mem_Ico' ((permCoxeterSystem 3).one_bruhatLE _)
  have heq : (Equiv.swap (0 : Fin 3) 1) = 1 := hprec.antisymm hα h10
  have hne : Equiv.swap (0 : Fin 3) 1 0 ≠ (1 : Equiv.Perm (Fin 3)) 0 := by decide
  exact hne (congrFun (congrArg DFunLike.coe heq) 0)

end Witnesses

end Elnitsky
