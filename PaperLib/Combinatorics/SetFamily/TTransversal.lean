module

public import PaperLib.Combinatorics.SetFamily.MaximalIntersecting

/-!
# Higher-Order Transversals, $t$-Critical Hypergraphs, and Johnson Distance

This module develops higher-order hitting sets (`t`-transversals), `t`-transversal numbers `τ_t`,
`t`-critical uniform families and hypergraphs, complete uniform `t`-intersecting critical examples,
and the Johnson distance and diameter on finite set families:

1. **Higher-order transversals on finite set families**: `Finset.IsTTransversal`,
   `Finset.tTransversalNum` (in `ℕ∞`), attainability by a finite `t`-transversal inside
   `ℱ.biUnion id`, finiteness characterization `tTransversalNum_eq_top_iff`, specialization
   `tTransversalNum_one_eq_transversalNum`, `t`-criticality `Finset.IsTCritical`, its
   universal-transversal characterization on `t`-intersecting families
   (`Finset.isTCritical_iff_forall_le_card`), and invariance under vertex embeddings.
2. **Extensions to `TauCeti.UniformHypergraph`**: `TauCeti.UniformHypergraph.IsTIntersecting`,
   `IsTTransversal`, `tTransversalNum`, `IsTCritical`, embedding invariance along
   `Finset.mapEmbedding`, and the complete `k`-uniform hypergraph
   `TauCeti.UniformHypergraph.completeOn` on a finite vertex block `Y`, proving both
   `t`-intersection (`t + #Y ≤ 2 * k`) and `t`-criticality (`1 ≤ t ≤ k` and `#Y = k + (k - t)`).
3. **Johnson distance and diameter**: `Finset.johnsonDist X Y = #(X \ Y)` and
   `Finset.johnsonDiam ℋ`, symmetry and definiteness on equicardinal sets, the triangle inequality,
   intersection-size characterization, and attainment on families of size at least `2`.
4. **Concrete `[Nontrivial]` witnesses**: attainment and separation witnesses on `Fin 4` for
   `completeOn`, `trivialIntersectingStar`, `IsTCritical`, `johnsonDist`, and `johnsonDiam`.

## Main declarations

- `Finset.IsTTransversal`, `Finset.isTTransversal_def`, `Finset.isTTransversal_iff`,
  `Finset.isTTransversal_empty`, `Finset.isTTransversal_zero`, `Finset.IsTTransversal.mono`,
  `Finset.IsTTransversal.anti_family`, `Finset.IsTTransversal.anti_left`,
  `Finset.isTTransversal_one_iff`, `Finset.isTTransversal_biUnion_id`: higher-order
  `t`-transversals on finite set families.
- `Finset.tTransversalNum`, `Finset.tTransversalNum_def`, `Finset.tTransversalNum_empty`,
  `Finset.tTransversalNum_zero`, `Finset.IsTTransversal.tTransversalNum_le`,
  `Finset.le_tTransversalNum_iff`, `Finset.exists_isTTransversal_card_eq_tTransversalNum`,
  `Finset.tTransversalNum_eq_top_iff`, `Finset.tTransversalNum_lt_top_iff`,
  `Finset.tTransversalNum_mono`, `Finset.tTransversalNum_anti_left`,
  `Finset.tTransversalNum_le_card_of_mem`, `Finset.tTransversalNum_one_eq_transversalNum`:
  the extended `t`-transversal number `τ_t(ℱ) : ℕ∞` and its API.
- `Finset.IsTCritical`, `Finset.isTCritical_def`, `Finset.isTCritical_iff`,
  `Finset.IsTCritical.sized`, `Finset.IsTCritical.tTransversalNum_eq`,
  `Finset.IsTCritical.nonempty`, `Finset.isTCritical_iff_forall_le_card`,
  `Finset.isTIntersecting_map_embedding_iff`, `Finset.isTTransversal_map_embedding_iff`,
  `Finset.tTransversalNum_map_embedding`, `Finset.isTCritical_map_embedding_iff`:
  `t`-critical families and vertex-embedding invariance.
- `TauCeti.UniformHypergraph.IsTIntersecting`, `IsTTransversal`, `tTransversalNum`, `IsTCritical`,
  `IsTCritical.nonempty_edges`, `IsTCritical.forall_le_card_of_isTTransversal`,
  `isTCritical_iff_forall_le_card`, `isTIntersecting_iff_of_edges_eq_map`,
  `tTransversalNum_eq_of_edges_eq_map`, `isTCritical_iff_of_edges_eq_map`, `completeOn`,
  `edges_completeOn`, `mem_edges_completeOn`, `card_edges_completeOn`,
  `completeOn_isTIntersecting`, `completeOn_isTCritical`: `t`-intersection, `t`-transversals,
  `t`-criticality, embedding invariance, and `completeOn` on `TauCeti.UniformHypergraph`.
- `Finset.johnsonDist`, `Finset.johnsonDist_eq_sub_card_inter`, `Finset.johnsonDist_comm`,
  `Finset.johnsonDist_self`, `Finset.johnsonDist_eq_zero_iff`, `Finset.johnsonDist_le_card`,
  `Finset.johnsonDist_triangle`, `Finset.johnsonDist_le_iff_le_card_inter`, `Finset.johnsonDiam`,
  `Finset.johnsonDiam_empty`, `Finset.johnsonDiam_singleton`, `Finset.johnsonDist_le_johnsonDiam`,
  `Finset.johnsonDiam_le_iff`, `Finset.exists_johnsonDist_eq_johnsonDiam`: Johnson distance and
  diameter.
- `Finset.exists_completeOn_isTIntersecting_isTCritical_fin_four`,
  `Finset.exists_trivialIntersectingStar_not_isTCritical_fin_four`,
  `Finset.exists_johnsonDist_johnsonDiam_fin_four`: concrete `[Nontrivial]` witnesses on `Fin 4`.

## References

* Lu Lu, Rongrong Lu, Qifan Wang, Tingzeng Wu, *An improved range for the maximum critically
  $t$-intersecting hypergraphs*, arXiv:2607.28253 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Higher-order transversals and `t`-criticality on finite set families -/

section TTransversal

variable {α : Type*} [DecidableEq α]

/-- A finite set `T : Finset α` is a *`t`-transversal* of `ℱ : Finset (Finset α)` if
`t ≤ #(T ∩ E)` for every member `E ∈ ℱ`. -/
def IsTTransversal (t : ℕ) (ℱ : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ ⦃E⦄, E ∈ ℱ → t ≤ #(T ∩ E)

/-- Definitional unfolding of `Finset.IsTTransversal`. -/
lemma isTTransversal_def (t : ℕ) (ℱ : Finset (Finset α)) (T : Finset α) :
    ℱ.IsTTransversal t T ↔ ∀ ⦃E⦄, E ∈ ℱ → t ≤ #(T ∩ E) := Iff.rfl

/-- Characterization of `Finset.IsTTransversal`. -/
@[grind =]
theorem isTTransversal_iff {t : ℕ} {ℱ : Finset (Finset α)} {T : Finset α} :
    ℱ.IsTTransversal t T ↔ ∀ ⦃E⦄, E ∈ ℱ → t ≤ #(T ∩ E) := Iff.rfl

/-- Any set `T` is vacuously a `t`-transversal of the empty family. -/
@[simp]
theorem isTTransversal_empty (t : ℕ) (T : Finset α) :
    (∅ : Finset (Finset α)).IsTTransversal t T := by simp [isTTransversal_iff]

/-- Any set `T` is a `0`-transversal of every family `ℱ`. -/
@[simp]
theorem isTTransversal_zero (ℱ : Finset (Finset α)) (T : Finset α) :
    ℱ.IsTTransversal 0 T := by simp [isTTransversal_iff]

/-- Upward monotonicity of `Finset.IsTTransversal` under enlarging the transversal `T`. -/
theorem IsTTransversal.mono {t : ℕ} {ℱ : Finset (Finset α)} {T T' : Finset α}
    (hsub : T ⊆ T') (hT : ℱ.IsTTransversal t T) : ℱ.IsTTransversal t T' :=
  fun _E hE ↦ (hT hE).trans (card_le_card (inter_subset_inter hsub Subset.rfl))

/-- Downward monotonicity of `Finset.IsTTransversal` under shrinking the family `ℱ`. -/
theorem IsTTransversal.anti_family {t : ℕ} {ℱ₁ ℱ₂ : Finset (Finset α)}
    (hsub : ℱ₁ ⊆ ℱ₂) {T : Finset α} (hT : ℱ₂.IsTTransversal t T) :
    ℱ₁.IsTTransversal t T :=
  fun _E hE ↦ hT (hsub hE)

/-- Downward monotonicity of `Finset.IsTTransversal` in the intersection threshold `t`. -/
theorem IsTTransversal.anti_left {t₁ t₂ : ℕ} {ℱ : Finset (Finset α)}
    (ht : t₁ ≤ t₂) {T : Finset α} (hT : ℱ.IsTTransversal t₂ T) :
    ℱ.IsTTransversal t₁ T :=
  fun _E hE ↦ ht.trans (hT hE)

/-- A `1`-transversal is the same as an ordinary transversal (`Finset.IsTransversal`). -/
@[simp]
theorem isTTransversal_one_iff {ℱ : Finset (Finset α)} {T : Finset α} :
    ℱ.IsTTransversal 1 T ↔ ℱ.IsTransversal T := by
  rw [isTTransversal_iff, isTransversal_iff]
  exact forall₂_congr fun _ _ ↦ Nat.one_le_iff_ne_zero.trans card_ne_zero

/-- Whenever every member `E ∈ ℱ` has size at least `t`, the ground union `ℱ.biUnion id` is a
`t`-transversal of `ℱ`. -/
theorem isTTransversal_biUnion_id {t : ℕ} {ℱ : Finset (Finset α)} (ht : ∀ E ∈ ℱ, t ≤ #E) :
    ℱ.IsTTransversal t (ℱ.biUnion id) := by
  intro E hE
  have hinter : ℱ.biUnion id ∩ E = E :=
    inter_eq_right.mpr (subset_biUnion_of_mem id hE)
  rw [hinter]
  exact ht E hE

/-- The *`t`-transversal number* `τ_t(ℱ) : ℕ∞` of a finite set family `ℱ : Finset (Finset α)`,
defined as the infimum of `(#T : ℕ∞)` over all finite `t`-transversals `T` of `ℱ` (equal to `⊤`
iff some `E ∈ ℱ` has `#E < t`). -/
noncomputable def tTransversalNum (t : ℕ) (ℱ : Finset (Finset α)) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ T : Finset α, ℱ.IsTTransversal t T ∧ (#T : ℕ∞) = n}

/-- Definitional unfolding of `Finset.tTransversalNum`. -/
lemma tTransversalNum_def (t : ℕ) (ℱ : Finset (Finset α)) :
    ℱ.tTransversalNum t =
      sInf {n : ℕ∞ | ∃ T : Finset α, ℱ.IsTTransversal t T ∧ (#T : ℕ∞) = n} := rfl

/-- The empty family has `t`-transversal number `0`. -/
@[simp]
theorem tTransversalNum_empty (t : ℕ) : (∅ : Finset (Finset α)).tTransversalNum t = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  rw [tTransversalNum_def]
  exact sInf_le ⟨∅, isTTransversal_empty t ∅, by simp⟩

/-- Every family has `0`-transversal number `0`. -/
@[simp]
theorem tTransversalNum_zero (ℱ : Finset (Finset α)) : ℱ.tTransversalNum 0 = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  rw [tTransversalNum_def]
  exact sInf_le ⟨∅, isTTransversal_zero ℱ ∅, by simp⟩

/-- Every finite `t`-transversal `T` of `ℱ` has cardinality at least `ℱ.tTransversalNum t`. -/
theorem IsTTransversal.tTransversalNum_le {t : ℕ} {ℱ : Finset (Finset α)} {T : Finset α}
    (hT : ℱ.IsTTransversal t T) : ℱ.tTransversalNum t ≤ (#T : ℕ∞) := by
  rw [tTransversalNum_def]; exact sInf_le ⟨T, hT, rfl⟩

/-- Lower bound characterization of `ℱ.tTransversalNum t` via all finite `t`-transversals of `ℱ`.
-/
theorem le_tTransversalNum_iff {t : ℕ} {ℱ : Finset (Finset α)} {n : ℕ∞} :
    n ≤ ℱ.tTransversalNum t ↔ ∀ T : Finset α, ℱ.IsTTransversal t T → n ≤ (#T : ℕ∞) := by
  refine ⟨fun h T hT ↦ h.trans hT.tTransversalNum_le, fun h ↦ ?_⟩
  rw [tTransversalNum_def]; refine le_sInf ?_; rintro _ ⟨T, hT, rfl⟩; exact h T hT

/-- When every `E ∈ ℱ` satisfies `t ≤ #E`, there exists a `t`-transversal `T ⊆ ℱ.biUnion id`
whose cardinality equals `ℱ.tTransversalNum t`. -/
theorem exists_isTTransversal_card_eq_tTransversalNum {t : ℕ} {ℱ : Finset (Finset α)}
    (ht : ∀ E ∈ ℱ, t ≤ #E) :
    ∃ T ⊆ ℱ.biUnion id, ℱ.IsTTransversal t T ∧ (#T : ℕ∞) = ℱ.tTransversalNum t := by
  classical
  let U : Finset α := ℱ.biUnion id
  let S : Finset (Finset α) := U.powerset.filter (ℱ.IsTTransversal t)
  have hU : ℱ.IsTTransversal t U := isTTransversal_biUnion_id ht
  have hSne : S.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hU⟩⟩
  obtain ⟨T, hTS, hTmin⟩ := S.exists_min_image Finset.card hSne
  rw [mem_filter, mem_powerset] at hTS
  refine ⟨T, hTS.1, hTS.2, le_antisymm ?_ hTS.2.tTransversalNum_le⟩
  rw [le_tTransversalNum_iff]
  intro T' hT'
  have hT'U : ℱ.IsTTransversal t (T' ∩ U) := fun E hE ↦ by
    have hEU : E ⊆ U := subset_biUnion_of_mem id hE
    have hinter : (T' ∩ U) ∩ E = T' ∩ E := by rw [inter_assoc, inter_eq_right.mpr hEU]
    rw [hinter]; exact hT' hE
  have hmem : T' ∩ U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hT'U⟩
  exact Nat.cast_le.mpr ((hTmin (T' ∩ U) hmem).trans (card_le_card inter_subset_left))

/-- The `t`-transversal number of `ℱ` is `⊤` if and only if some `E ∈ ℱ` has `#E < t`. -/
theorem tTransversalNum_eq_top_iff {t : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.tTransversalNum t = ⊤ ↔ ∃ E ∈ ℱ, #E < t := by
  constructor
  · intro htop
    by_contra! hall
    obtain ⟨T, -, -, hcard⟩ := exists_isTTransversal_card_eq_tTransversalNum hall
    rw [htop] at hcard
    exact ENat.natCast_ne_top #T hcard
  · rintro ⟨E, hE, hlt⟩
    refine eq_top_iff.mpr (le_tTransversalNum_iff.mpr fun T hT ↦ ?_)
    have hle : t ≤ #(T ∩ E) := hT hE
    have hcard : #(T ∩ E) ≤ #E := card_le_card inter_subset_right
    omega

/-- The `t`-transversal number of `ℱ` is finite (`< ⊤`) if and only if every `E ∈ ℱ` satisfies
`t ≤ #E`. -/
theorem tTransversalNum_lt_top_iff {t : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.tTransversalNum t < ⊤ ↔ ∀ E ∈ ℱ, t ≤ #E := by
  rw [lt_top_iff_ne_top, ne_eq, tTransversalNum_eq_top_iff]; push Not; rfl

/-- Monotonicity of `Finset.tTransversalNum` under inclusion of families. -/
theorem tTransversalNum_mono {t : ℕ} {ℱ₁ ℱ₂ : Finset (Finset α)} (hsub : ℱ₁ ⊆ ℱ₂) :
    ℱ₁.tTransversalNum t ≤ ℱ₂.tTransversalNum t :=
  le_tTransversalNum_iff.mpr fun _ hT ↦ (hT.anti_family hsub).tTransversalNum_le

/-- Monotonicity of `Finset.tTransversalNum` in the intersection threshold `t`. -/
theorem tTransversalNum_anti_left {t₁ t₂ : ℕ} {ℱ : Finset (Finset α)} (ht : t₁ ≤ t₂) :
    ℱ.tTransversalNum t₁ ≤ ℱ.tTransversalNum t₂ :=
  le_tTransversalNum_iff.mpr fun _ hT ↦ (hT.anti_left ht).tTransversalNum_le

/-- In any `t`-intersecting family `ℱ`, every member `E ∈ ℱ` is a `t`-transversal of `ℱ`, so
`ℱ.tTransversalNum t ≤ #E`. -/
theorem tTransversalNum_le_card_of_mem {t : ℕ} {ℱ : Finset (Finset α)}
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) {E : Finset α} (hE : E ∈ ℱ) :
    ℱ.tTransversalNum t ≤ (#E : ℕ∞) :=
  IsTTransversal.tTransversalNum_le fun _F hF ↦ hint hE hF

/-- For `t = 1`, `Finset.tTransversalNum` coincides with `Finset.transversalNum`. -/
@[simp]
theorem tTransversalNum_one_eq_transversalNum (ℱ : Finset (Finset α)) :
    ℱ.tTransversalNum 1 = ℱ.transversalNum := by
  refine le_antisymm ?_ ?_
  · rw [le_transversalNum_iff]; intro T hT; exact (isTTransversal_one_iff.mpr hT).tTransversalNum_le
  · rw [le_tTransversalNum_iff]; intro T hT; exact (isTTransversal_one_iff.mp hT).transversalNum_le

/-- A finite family `ℱ : Finset (Finset α)` is *`(k, t)`-critical* (written `ℱ.IsTCritical k t`)
if it is `k`-uniform and its `t`-transversal number equals `k`. -/
def IsTCritical (k t : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  (ℱ : Set (Finset α)).Sized k ∧ ℱ.tTransversalNum t = k

/-- Definitional unfolding of `Finset.IsTCritical`. -/
lemma isTCritical_def (k t : ℕ) (ℱ : Finset (Finset α)) :
    ℱ.IsTCritical k t ↔ (ℱ : Set (Finset α)).Sized k ∧ ℱ.tTransversalNum t = k := Iff.rfl

/-- Characterization of `Finset.IsTCritical`. -/
@[grind =]
theorem isTCritical_iff {k t : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.IsTCritical k t ↔ (ℱ : Set (Finset α)).Sized k ∧ ℱ.tTransversalNum t = k := Iff.rfl

/-- Every `(k, t)`-critical family is `k`-uniform. -/
theorem IsTCritical.sized {k t : ℕ} {ℱ : Finset (Finset α)} (h : ℱ.IsTCritical k t) :
    (ℱ : Set (Finset α)).Sized k := h.1

/-- Every `(k, t)`-critical family has `t`-transversal number `k`. -/
theorem IsTCritical.tTransversalNum_eq {k t : ℕ} {ℱ : Finset (Finset α)}
    (h : ℱ.IsTCritical k t) : ℱ.tTransversalNum t = k := h.2

/-- When `1 ≤ k`, every `(k, t)`-critical family is nonempty. -/
theorem IsTCritical.nonempty {k t : ℕ} {ℱ : Finset (Finset α)} (hk : 1 ≤ k)
    (h : ℱ.IsTCritical k t) : ℱ.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have h0 := h.tTransversalNum_eq
  rw [hemp, tTransversalNum_empty] at h0
  have hzero : k = 0 := Nat.cast_injective h0.symm
  omega

/-- A nonempty `k`-uniform `t`-intersecting family is `(k, t)`-critical if and only if every
`t`-transversal has cardinality at least `k`. -/
theorem isTCritical_iff_forall_le_card {k t : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hne : ℱ.Nonempty)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    ℱ.IsTCritical k t ↔ ∀ T : Finset α, ℱ.IsTTransversal t T → k ≤ #T := by
  rw [isTCritical_iff]
  constructor
  · rintro ⟨-, htau⟩ T hT
    have hle := hT.tTransversalNum_le
    rw [htau] at hle
    exact Nat.cast_le.mp hle
  · intro hall
    refine ⟨hsz, le_antisymm ?_ ?_⟩
    · obtain ⟨E, hE⟩ := hne
      simpa [hsz hE] using tTransversalNum_le_card_of_mem hint hE
    · rw [le_tTransversalNum_iff]
      intro T hT
      exact Nat.cast_le.mpr (hall T hT)

section MapEmbedding

variable {β : Type*} [DecidableEq β]

/-- Pushing a finite set family forward along an embedding `f : α ↪ β` preserves and reflects
`Set.IsTIntersecting t`. -/
theorem isTIntersecting_map_embedding_iff (f : α ↪ β) {t : ℕ} {ℱ : Finset (Finset α)} :
    ((ℱ.map (Finset.mapEmbedding f).toEmbedding : Finset (Finset β)) :
        Set (Finset β)).IsTIntersecting t ↔
      (ℱ : Set (Finset α)).IsTIntersecting t := by
  rw [Set.isTIntersecting_iff, Set.isTIntersecting_iff]
  simp only [mem_coe, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun A _ ↦ forall₂_congr fun B _ ↦ ?_
  rw [← map_inter, card_map]

/-- Pushing a family and a set forward along an embedding `f : α ↪ β` preserves and reflects
`Finset.IsTTransversal`. -/
theorem isTTransversal_map_embedding_iff (f : α ↪ β) {t : ℕ} {ℱ : Finset (Finset α)}
    {T : Finset α} :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsTTransversal t (T.map f) ↔
      ℱ.IsTTransversal t T := by
  rw [isTTransversal_iff, isTTransversal_iff]
  simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun E _ ↦ ?_
  rw [← map_inter, card_map]

/-- Pushing a finite set family forward along an embedding `f : α ↪ β` preserves
`Finset.tTransversalNum`. -/
@[simp]
theorem tTransversalNum_map_embedding (f : α ↪ β) (t : ℕ) (ℱ : Finset (Finset α)) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).tTransversalNum t = ℱ.tTransversalNum t := by
  refine le_antisymm ?_ ?_
  · rw [le_tTransversalNum_iff]
    intro T hT
    have hT' : (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsTTransversal t (T.map f) :=
      (isTTransversal_map_embedding_iff f).mpr hT
    simpa [card_map] using hT'.tTransversalNum_le
  · rw [le_tTransversalNum_iff]
    intro T' hT'
    let T : Finset α := T'.preimage f f.injective.injOn
    have hT : ℱ.IsTTransversal t T := by
      intro E hE
      have hEmem : E.map f ∈ ℱ.map (Finset.mapEmbedding f).toEmbedding :=
        mem_map_of_mem (Finset.mapEmbedding f).toEmbedding hE
      have hle : t ≤ #(T' ∩ E.map f) := hT' hEmem
      have hsub : T' ∩ E.map f ⊆ (T ∩ E).map f := by
        intro y hy
        obtain ⟨hyT', hyE⟩ := mem_inter.mp hy
        obtain ⟨x, hxE, rfl⟩ := mem_map.mp hyE
        exact mem_map.mpr ⟨x, mem_inter.mpr ⟨mem_preimage.mpr hyT', hxE⟩, rfl⟩
      exact hle.trans ((card_le_card hsub).trans_eq (card_map _))
    have hcard : #T ≤ #T' := by
      rw [← card_map f (s := T)]
      exact card_le_card fun y hy ↦ by
        obtain ⟨x, hxT, rfl⟩ := mem_map.mp hy
        exact mem_preimage.mp hxT
    exact hT.tTransversalNum_le.trans (Nat.cast_le.mpr hcard)

/-- Pushing a finite set family forward along an embedding `f : α ↪ β` preserves and reflects
`Finset.IsTCritical`. -/
theorem isTCritical_map_embedding_iff (f : α ↪ β) {k t : ℕ} {ℱ : Finset (Finset α)} :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsTCritical k t ↔ ℱ.IsTCritical k t := by
  rw [isTCritical_iff, isTCritical_iff, tTransversalNum_map_embedding]
  refine and_congr_left fun _ ↦ ?_
  simp only [Set.Sized, mem_coe, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, card_map]

end MapEmbedding

end TTransversal

end Finset

/-! ### 2. Extensions to `TauCeti.UniformHypergraph` -/

namespace TauCeti.UniformHypergraph

open Finset

section TTransversal

variable {k : ℕ} {α : Type*}

/-- A `k`-uniform hypergraph `H` is *`t`-intersecting* if every two hyperedges of `H` share at
least `t` vertices. -/
def IsTIntersecting [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) : Prop :=
  (H.edges : Set (Finset α)).IsTIntersecting t

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsTIntersecting`. -/
lemma isTIntersecting_def [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) :
    H.IsTIntersecting t ↔ (H.edges : Set (Finset α)).IsTIntersecting t := Iff.rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsTIntersecting`. -/
@[grind =]
theorem isTIntersecting_iff [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ} :
    H.IsTIntersecting t ↔ ∀ ⦃A⦄, A ∈ H.edges → ∀ ⦃B⦄, B ∈ H.edges → t ≤ #(A ∩ B) := by
  rw [isTIntersecting_def, Set.isTIntersecting_iff]
  rfl

/-- The empty uniform hypergraph is vacuously `t`-intersecting for every `t`. -/
@[simp]
theorem isTIntersecting_empty [DecidableEq α] (t : ℕ) : (empty k α).IsTIntersecting t := by
  rw [isTIntersecting_def, edges_empty, coe_empty]; exact Set.isTIntersecting_empty t

/-- Every uniform hypergraph is `0`-intersecting. -/
@[simp]
theorem isTIntersecting_zero [DecidableEq α] (H : UniformHypergraph k α) : H.IsTIntersecting 0 :=
  Set.isTIntersecting_zero _

/-- Downward monotonicity of `TauCeti.UniformHypergraph.IsTIntersecting` in `t`. -/
theorem IsTIntersecting.anti_left [DecidableEq α] {H : UniformHypergraph k α} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (hH : H.IsTIntersecting t₂) : H.IsTIntersecting t₁ :=
  Set.IsTIntersecting.anti_left ht hH

/-- Downward monotonicity of `TauCeti.UniformHypergraph.IsTIntersecting` under edge inclusion. -/
theorem IsTIntersecting.mono_edges [DecidableEq α] {H₁ H₂ : UniformHypergraph k α} {t : ℕ}
    (hsub : H₁.edges ⊆ H₂.edges) (hH₂ : H₂.IsTIntersecting t) : H₁.IsTIntersecting t :=
  Set.IsTIntersecting.mono_right (Finset.coe_subset.mpr hsub) hH₂

/-- A finite vertex set `T : Finset α` is a *`t`-transversal* of `H : UniformHypergraph k α` if
`t ≤ #(T ∩ E)` for every edge `E ∈ H.edges`. -/
def IsTTransversal [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) (T : Finset α) : Prop :=
  H.edges.IsTTransversal t T

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsTTransversal`. -/
lemma isTTransversal_def [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) (T : Finset α) :
    H.IsTTransversal t T ↔ H.edges.IsTTransversal t T := Iff.rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsTTransversal`. -/
@[grind =]
theorem isTTransversal_iff [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ} {T : Finset α} :
    H.IsTTransversal t T ↔ ∀ ⦃E⦄, E ∈ H.edges → t ≤ #(T ∩ E) := Iff.rfl

/-- Any set `T` is a `t`-transversal of the empty uniform hypergraph. -/
@[simp]
theorem isTTransversal_empty [DecidableEq α] (t : ℕ) (T : Finset α) :
    (empty k α).IsTTransversal t T := by
  rw [isTTransversal_def, edges_empty]; exact Finset.isTTransversal_empty t T

/-- Any set `T` is a `0`-transversal of any uniform hypergraph. -/
@[simp]
theorem isTTransversal_zero [DecidableEq α] (H : UniformHypergraph k α) (T : Finset α) :
    H.IsTTransversal 0 T := by
  rw [isTTransversal_def]; exact Finset.isTTransversal_zero H.edges T

/-- Upward monotonicity of `TauCeti.UniformHypergraph.IsTTransversal` in `T`. -/
theorem IsTTransversal.mono [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ}
    {T T' : Finset α} (hsub : T ⊆ T') (hT : H.IsTTransversal t T) : H.IsTTransversal t T' :=
  Finset.IsTTransversal.mono hsub hT

/-- Downward monotonicity of `TauCeti.UniformHypergraph.IsTTransversal` in `t`. -/
theorem IsTTransversal.anti_left [DecidableEq α] {H : UniformHypergraph k α} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {T : Finset α} (hT : H.IsTTransversal t₂ T) : H.IsTTransversal t₁ T :=
  Finset.IsTTransversal.anti_left ht hT

/-- The *`t`-transversal number* `τ_t(H) : ℕ∞` of `H : UniformHypergraph k α`. -/
noncomputable def tTransversalNum [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) : ℕ∞ :=
  H.edges.tTransversalNum t

/-- Definitional unfolding of `TauCeti.UniformHypergraph.tTransversalNum`. -/
lemma tTransversalNum_def [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) :
    H.tTransversalNum t = H.edges.tTransversalNum t := rfl

/-- The empty uniform hypergraph has `t`-transversal number `0`. -/
@[simp]
theorem tTransversalNum_empty [DecidableEq α] (t : ℕ) : (empty k α).tTransversalNum t = 0 := by
  rw [tTransversalNum_def, edges_empty, Finset.tTransversalNum_empty]

/-- Every uniform hypergraph has `0`-transversal number `0`. -/
@[simp]
theorem tTransversalNum_zero [DecidableEq α] (H : UniformHypergraph k α) :
    H.tTransversalNum 0 = 0 := by
  rw [tTransversalNum_def, Finset.tTransversalNum_zero]

/-- Every finite `t`-transversal `T` of `H` has cardinality at least `H.tTransversalNum t`. -/
theorem IsTTransversal.tTransversalNum_le [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ}
    {T : Finset α} (hT : H.IsTTransversal t T) : H.tTransversalNum t ≤ (#T : ℕ∞) :=
  Finset.IsTTransversal.tTransversalNum_le hT

/-- Lower bound characterization of `H.tTransversalNum t` via all finite `t`-transversals of `H`.
-/
theorem le_tTransversalNum_iff [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ} {n : ℕ∞} :
    n ≤ H.tTransversalNum t ↔ ∀ T : Finset α, H.IsTTransversal t T → n ≤ (#T : ℕ∞) :=
  Finset.le_tTransversalNum_iff

/-- Monotonicity of `TauCeti.UniformHypergraph.tTransversalNum` under edge inclusion. -/
theorem tTransversalNum_mono [DecidableEq α] {H₁ H₂ : UniformHypergraph k α} {t : ℕ}
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.tTransversalNum t ≤ H₂.tTransversalNum t :=
  Finset.tTransversalNum_mono hsub

/-- Monotonicity of `TauCeti.UniformHypergraph.tTransversalNum` in `t`. -/
theorem tTransversalNum_anti_left [DecidableEq α] (H : UniformHypergraph k α) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : H.tTransversalNum t₁ ≤ H.tTransversalNum t₂ :=
  Finset.tTransversalNum_anti_left ht

/-- A nonempty `t`-intersecting `k`-uniform hypergraph has `t`-transversal number at most `k`. -/
theorem tTransversalNum_le_of_isTIntersecting [DecidableEq α] {H : UniformHypergraph k α}
    {t : ℕ} (hne : H.edges.Nonempty) (hint : H.IsTIntersecting t) :
    H.tTransversalNum t ≤ (k : ℕ∞) := by
  obtain ⟨E, hE⟩ := hne
  rw [tTransversalNum_def]
  simpa [H.edge_card E hE] using Finset.tTransversalNum_le_card_of_mem hint hE

/-- A `k`-uniform hypergraph `H` is *`t`-critical* if its `t`-transversal number equals `k`. -/
def IsTCritical [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) : Prop :=
  H.tTransversalNum t = k

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsTCritical`. -/
lemma isTCritical_def [DecidableEq α] (H : UniformHypergraph k α) (t : ℕ) :
    H.IsTCritical t ↔ H.tTransversalNum t = k := Iff.rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsTCritical`. -/
@[grind =]
theorem isTCritical_iff [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ} :
    H.IsTCritical t ↔ H.tTransversalNum t = k := Iff.rfl

/-- Equivalence between `H.IsTCritical t` and `H.edges.IsTCritical k t`. -/
theorem isTCritical_iff_edges [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ} :
    H.IsTCritical t ↔ H.edges.IsTCritical k t := by
  rw [isTCritical_def, tTransversalNum_def, Finset.isTCritical_iff]
  exact ⟨fun h ↦ ⟨H.sized_edges, h⟩, And.right⟩

/-- When `1 ≤ k`, every `t`-critical `k`-uniform hypergraph has at least one edge. -/
theorem IsTCritical.nonempty_edges [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ}
    (hk : 1 ≤ k) (h : H.IsTCritical t) : H.edges.Nonempty :=
  (isTCritical_iff_edges.mp h).nonempty hk

/-- Every `t`-transversal of a `t`-critical `k`-uniform hypergraph has at least `k` vertices. -/
theorem IsTCritical.forall_le_card_of_isTTransversal [DecidableEq α] {H : UniformHypergraph k α}
    {t : ℕ} (h : H.IsTCritical t) {T : Finset α} (hT : H.IsTTransversal t T) : k ≤ #T := by
  have hle := hT.tTransversalNum_le
  rw [(isTCritical_def H t).mp h] at hle
  exact Nat.cast_le.mp hle

/-- A nonempty `t`-intersecting `k`-uniform hypergraph is `t`-critical if and only if every
`t`-transversal has at least `k` vertices. -/
theorem isTCritical_iff_forall_le_card [DecidableEq α] {H : UniformHypergraph k α} {t : ℕ}
    (hne : H.edges.Nonempty) (hint : H.IsTIntersecting t) :
    H.IsTCritical t ↔ ∀ T : Finset α, H.IsTTransversal t T → k ≤ #T :=
  isTCritical_iff_edges.trans (Finset.isTCritical_iff_forall_le_card H.sized_edges hne hint)

section MapEmbedding

variable {β : Type*} [DecidableEq α] [DecidableEq β]

/-- Pushing edges forward along an embedding `f : α ↪ β` preserves and reflects `IsTIntersecting`.
-/
theorem isTIntersecting_iff_of_edges_eq_map {H : UniformHypergraph k α}
    {H' : UniformHypergraph k β} {f : α ↪ β} {t : ℕ}
    (hH' : H'.edges = H.edges.map (Finset.mapEmbedding f).toEmbedding) :
    H'.IsTIntersecting t ↔ H.IsTIntersecting t := by
  rw [isTIntersecting_def, isTIntersecting_def, hH']
  exact Finset.isTIntersecting_map_embedding_iff f

/-- Pushing edges forward along an embedding `f : α ↪ β` preserves `tTransversalNum`. -/
theorem tTransversalNum_eq_of_edges_eq_map {H : UniformHypergraph k α}
    {H' : UniformHypergraph k β} {f : α ↪ β} (t : ℕ)
    (hH' : H'.edges = H.edges.map (Finset.mapEmbedding f).toEmbedding) :
    H'.tTransversalNum t = H.tTransversalNum t := by
  rw [tTransversalNum_def, tTransversalNum_def, hH']
  exact Finset.tTransversalNum_map_embedding f t H.edges

/-- Pushing edges forward along an embedding `f : α ↪ β` preserves and reflects `IsTCritical`. -/
theorem isTCritical_iff_of_edges_eq_map {H : UniformHypergraph k α}
    {H' : UniformHypergraph k β} {f : α ↪ β} {t : ℕ}
    (hH' : H'.edges = H.edges.map (Finset.mapEmbedding f).toEmbedding) :
    H'.IsTCritical t ↔ H.IsTCritical t := by
  rw [isTCritical_def, isTCritical_def, tTransversalNum_eq_of_edges_eq_map t hH']

end MapEmbedding

section CompleteOn

/-- The *complete `k`-uniform hypergraph on `Y`*, whose hyperedges are all `k`-element subsets of
`Y : Finset α`. -/
def completeOn (Y : Finset α) (k : ℕ) : UniformHypergraph k α where
  edges := Y.powersetCard k
  edge_card _ he := (Finset.mem_powersetCard.mp he).2

/-- Definitional unfolding of `TauCeti.UniformHypergraph.completeOn`. -/
lemma completeOn_def (Y : Finset α) (k : ℕ) :
    completeOn Y k = ⟨Y.powersetCard k, fun _ he ↦ (Finset.mem_powersetCard.mp he).2⟩ := rfl

/-- The edge finset of `completeOn Y k` is `Y.powersetCard k`. -/
@[simp, grind =]
theorem edges_completeOn (Y : Finset α) (k : ℕ) : (completeOn Y k).edges = Y.powersetCard k := rfl

/-- A finset `e` is an edge of `completeOn Y k` iff `e ⊆ Y` and `#e = k`. -/
@[grind =]
theorem mem_edges_completeOn {Y : Finset α} {k : ℕ} {e : Finset α} :
    e ∈ (completeOn Y k).edges ↔ e ⊆ Y ∧ #e = k := Finset.mem_powersetCard

/-- The number of edges of `completeOn Y k` is `(#Y).choose k`. -/
theorem card_edges_completeOn (Y : Finset α) (k : ℕ) :
    #(completeOn Y k).edges = (#Y).choose k :=
  Finset.card_powersetCard k Y

/-- Whenever `t + #Y ≤ 2 * k`, `completeOn Y k` is `t`-intersecting. -/
theorem completeOn_isTIntersecting [DecidableEq α] {Y : Finset α} {k t : ℕ}
    (h : t + #Y ≤ 2 * k) : (completeOn Y k).IsTIntersecting t := by
  rw [isTIntersecting_iff]
  intro A hA B hB
  rw [mem_edges_completeOn] at hA hB
  have hsub : A ∪ B ⊆ Y := Finset.union_subset hA.1 hB.1
  have hu : #(A ∪ B) ≤ #Y := Finset.card_le_card hsub
  have hcard := Finset.card_union_add_card_inter A B
  rw [hA.2, hB.2] at hcard
  omega

/-- For `1 ≤ t ≤ k` and `#Y = k + (k - t)`, `completeOn Y k` is `t`-critical. -/
theorem completeOn_isTCritical [DecidableEq α] {Y : Finset α} {k t : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hY : #Y = k + (k - t)) :
    (completeOn Y k).IsTCritical t := by
  have hkY : k ≤ #Y := by omega
  have hne : (completeOn Y k).edges.Nonempty := by
    rw [← Finset.card_pos, card_edges_completeOn]
    exact Nat.choose_pos hkY
  have hint : (completeOn Y k).IsTIntersecting t :=
    completeOn_isTIntersecting (by omega)
  rw [isTCritical_iff_forall_le_card hne hint]
  intro T hT
  by_contra! hTlt
  let s : ℕ := min k #(Y \ T)
  have hs_le_sdiff : s ≤ #(Y \ T) := min_le_right k #(Y \ T)
  have hs_le_k : s ≤ k := min_le_left k #(Y \ T)
  have hsum_Y : #(Y \ T) + #(Y ∩ T) = #Y := Finset.card_sdiff_add_card_inter Y T
  have hYT_le : #(Y ∩ T) ≤ #T := Finset.card_le_card Finset.inter_subset_right
  have hr_le : k - s ≤ #(Y ∩ T) := by
    rcases le_total k #(Y \ T) with hk_le | hlt_k
    · simp [s, min_eq_left hk_le]
    · simp only [s, min_eq_right hlt_k]
      omega
  obtain ⟨B, hBYT, hBcard⟩ := Finset.exists_subset_card_eq hs_le_sdiff
  obtain ⟨A, hAYT, hAcard⟩ := Finset.exists_subset_card_eq hr_le
  have hdisj : Disjoint B A := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    exact (Finset.mem_sdiff.mp (hBYT hxB)).2 (Finset.mem_inter.mp (hAYT hxA)).2
  let E : Finset α := B ∪ A
  have hEY : E ⊆ Y :=
    Finset.union_subset (hBYT.trans Finset.sdiff_subset) (hAYT.trans Finset.inter_subset_left)
  have hEcard : #E = k := by
    rw [Finset.card_union_of_disjoint hdisj, hBcard, hAcard]
    omega
  have hEmem : E ∈ (completeOn Y k).edges := mem_edges_completeOn.mpr ⟨hEY, hEcard⟩
  have hTE : T ∩ E = A := by
    ext x
    simp only [E, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxT, hxB | hxA⟩
      · exact absurd hxT (Finset.mem_sdiff.mp (hBYT hxB)).2
      · exact hxA
    · intro hxA
      exact ⟨(Finset.mem_inter.mp (hAYT hxA)).2, Or.inr hxA⟩
  have ht_le : t ≤ #(T ∩ E) := hT hEmem
  rw [hTE, hAcard] at ht_le
  rcases le_total k #(Y \ T) with hk_le | hlt_k
  · have hs_eq : s = k := min_eq_left hk_le
    omega
  · have hs_eq : s = #(Y \ T) := min_eq_right hlt_k
    omega

end CompleteOn

end TTransversal

end TauCeti.UniformHypergraph

/-! ### 3. Johnson distance and diameter on finite set families -/

namespace Finset

section JohnsonDistance

variable {α : Type*} [DecidableEq α]

/-- The *Johnson distance* `d_J(X, Y) = #(X \ Y)` between two finite sets `X, Y : Finset α`. -/
def johnsonDist (X Y : Finset α) : ℕ := #(X \ Y)

/-- Definitional unfolding of `Finset.johnsonDist`. -/
lemma johnsonDist_def (X Y : Finset α) : johnsonDist X Y = #(X \ Y) := rfl

/-- The Johnson distance from any finite set to itself is `0`. -/
@[simp, grind =]
theorem johnsonDist_self (X : Finset α) : johnsonDist X X = 0 := by simp [johnsonDist_def]

/-- Expression for `johnsonDist X Y` in terms of `#X` and `#(X ∩ Y)`. -/
theorem johnsonDist_eq_sub_card_inter (X Y : Finset α) : johnsonDist X Y = #X - #(X ∩ Y) := by
  rw [johnsonDist_def]; have h := card_sdiff_add_card_inter X Y; omega

/-- On equicardinal finite sets (`#X = #Y`), the Johnson distance is symmetric. -/
theorem johnsonDist_comm {X Y : Finset α} (h : #X = #Y) : johnsonDist X Y = johnsonDist Y X := by
  rw [johnsonDist_eq_sub_card_inter, johnsonDist_eq_sub_card_inter, inter_comm, h]

/-- On equicardinal finite sets (`#X = #Y`), `johnsonDist X Y = 0` iff `X = Y`. -/
theorem johnsonDist_eq_zero_iff {X Y : Finset α} (h : #X = #Y) : johnsonDist X Y = 0 ↔ X = Y := by
  rw [johnsonDist_def, card_eq_zero, sdiff_eq_empty_iff_subset]
  exact ⟨fun hsub ↦ eq_of_subset_of_card_le hsub h.symm.le, fun hEq ↦ hEq ▸ Subset.rfl⟩

/-- Distinct equicardinal finite sets have Johnson distance at least `1`. -/
theorem johnsonDist_pos_of_ne {X Y : Finset α} (h : #X = #Y) (hne : X ≠ Y) :
    1 ≤ johnsonDist X Y :=
  Nat.one_le_iff_ne_zero.mpr (mt (johnsonDist_eq_zero_iff h).mp hne)

/-- The Johnson distance `johnsonDist X Y` never exceeds `#X`. -/
theorem johnsonDist_le_card (X Y : Finset α) : johnsonDist X Y ≤ #X := card_le_card sdiff_subset

/-- Triangle inequality for Johnson distance: `johnsonDist X Z ≤ johnsonDist X Y + johnsonDist Y Z`.
-/
theorem johnsonDist_triangle (X Y Z : Finset α) :
    johnsonDist X Z ≤ johnsonDist X Y + johnsonDist Y Z := by
  rw [johnsonDist_def, johnsonDist_def, johnsonDist_def]
  have hsub : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
    intro x hx
    rw [mem_sdiff] at hx
    rw [mem_union, mem_sdiff, mem_sdiff]
    by_cases hxY : x ∈ Y
    · exact Or.inr ⟨hxY, hx.2⟩
    · exact Or.inl ⟨hx.1, hxY⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Intersection-size characterization of Johnson distance bounds: when `#X = ℓ`,
`johnsonDist X Y ≤ r ↔ ℓ - r ≤ #(X ∩ Y)`. -/
theorem johnsonDist_le_iff_le_card_inter {X Y : Finset α} {ℓ r : ℕ} (hX : #X = ℓ) :
    johnsonDist X Y ≤ r ↔ ℓ - r ≤ #(X ∩ Y) := by
  rw [johnsonDist_eq_sub_card_inter, hX, Nat.sub_le_iff_le_add, add_comm,
    ← Nat.sub_le_iff_le_add]

/-- Pushing two finite sets forward along an embedding `f : α ↪ β` preserves `johnsonDist`. -/
@[simp]
theorem johnsonDist_map_embedding {β : Type*} [DecidableEq β] (f : α ↪ β) (X Y : Finset α) :
    johnsonDist (X.map f) (Y.map f) = johnsonDist X Y := by
  rw [johnsonDist_def, johnsonDist_def, ← map_sdiff, card_map]

/-- The *Johnson diameter* of a finite set family `ℋ : Finset (Finset α)`, defined as the
maximum of `johnsonDist X Y` over all pairs `X, Y ∈ ℋ` (`0` if `ℋ` is empty). -/
def johnsonDiam (ℋ : Finset (Finset α)) : ℕ :=
  (ℋ ×ˢ ℋ).sup fun p ↦ johnsonDist p.1 p.2

/-- Definitional unfolding of `Finset.johnsonDiam`. -/
lemma johnsonDiam_def (ℋ : Finset (Finset α)) :
    ℋ.johnsonDiam = (ℋ ×ˢ ℋ).sup fun p ↦ johnsonDist p.1 p.2 := rfl

/-- The empty family has Johnson diameter `0`. -/
@[simp]
theorem johnsonDiam_empty : (∅ : Finset (Finset α)).johnsonDiam = 0 := by simp [johnsonDiam_def]

/-- Any singleton family `{X}` has Johnson diameter `0`. -/
@[simp]
theorem johnsonDiam_singleton (X : Finset α) : ({X} : Finset (Finset α)).johnsonDiam = 0 := by
  simp [johnsonDiam_def]

/-- Every pair `X, Y ∈ ℋ` has Johnson distance at most `ℋ.johnsonDiam`. -/
theorem johnsonDist_le_johnsonDiam {ℋ : Finset (Finset α)} {X Y : Finset α}
    (hX : X ∈ ℋ) (hY : Y ∈ ℋ) : johnsonDist X Y ≤ ℋ.johnsonDiam :=
  le_sup (f := fun p : Finset α × Finset α ↦ johnsonDist p.1 p.2) (b := (X, Y))
    (mem_product.mpr ⟨hX, hY⟩)

/-- Universal pairwise characterization of upper bounds on `ℋ.johnsonDiam`. -/
theorem johnsonDiam_le_iff {ℋ : Finset (Finset α)} {d : ℕ} :
    ℋ.johnsonDiam ≤ d ↔ ∀ X ∈ ℋ, ∀ Y ∈ ℋ, johnsonDist X Y ≤ d := by
  rw [johnsonDiam_def, Finset.sup_le_iff]
  simp only [mem_product, Prod.forall, and_imp]
  exact ⟨fun h X hX Y hY ↦ h X Y hX hY, fun h X Y hX hY ↦ h X hX Y hY⟩

/-- Every finite family `ℋ` with `#ℋ ≥ 2` contains distinct sets `X, Y ∈ ℋ` whose Johnson
distance is at least `1` and attains `ℋ.johnsonDiam`. -/
theorem exists_johnsonDist_eq_johnsonDiam {ℋ : Finset (Finset α)} (hcard : 2 ≤ #ℋ) :
    ∃ X ∈ ℋ, ∃ Y ∈ ℋ, X ≠ Y ∧ 1 ≤ johnsonDist X Y ∧ johnsonDist X Y = ℋ.johnsonDiam := by
  have h1lt : 1 < #ℋ := by omega
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp h1lt
  have hprod_ne : (ℋ ×ˢ ℋ).Nonempty := ⟨(A, B), mem_product.mpr ⟨hA, hB⟩⟩
  obtain ⟨⟨X, Y⟩, hXYmem, hXYmax⟩ :=
    exists_max_image (ℋ ×ˢ ℋ) (fun p : Finset α × Finset α ↦ johnsonDist p.1 p.2) hprod_ne
  obtain ⟨hX, hY⟩ := mem_product.mp hXYmem
  have hdiam_eq : johnsonDist X Y = ℋ.johnsonDiam := by
    refine le_antisymm (johnsonDist_le_johnsonDiam hX hY) ?_
    rw [johnsonDiam_le_iff]
    intro U hU V hV
    exact hXYmax (U, V) (mem_product.mpr ⟨hU, hV⟩)
  have hpos_pair : 1 ≤ johnsonDist A B ∨ 1 ≤ johnsonDist B A := by
    by_contra hnot
    push Not at hnot
    have hAB0 : A \ B = ∅ := card_eq_zero.mp (by rw [← johnsonDist_def]; omega)
    have hBA0 : B \ A = ∅ := card_eq_zero.mp (by rw [← johnsonDist_def]; omega)
    exact hAB (Subset.antisymm (sdiff_eq_empty_iff_subset.mp hAB0)
      (sdiff_eq_empty_iff_subset.mp hBA0))
  have hpos : 1 ≤ johnsonDist X Y := by
    rw [hdiam_eq]
    rcases hpos_pair with h | h
    · exact h.trans (johnsonDist_le_johnsonDiam hA hB)
    · exact h.trans (johnsonDist_le_johnsonDiam hB hA)
  have hne : X ≠ Y := by
    intro hEq
    subst hEq
    rw [johnsonDist_self] at hpos
    omega
  exact ⟨X, hX, Y, hY, hne, hpos, hdiam_eq⟩

end JohnsonDistance

/-! ### 4. Concrete `[Nontrivial]` non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 4` for
`TauCeti.UniformHypergraph.completeOn`: `completeOn {0, 1, 2, 3} 3` is `2`-intersecting and
`2`-critical with `4` edges, whereas `completeOn {0, 1, 2, 3} 2` is not `1`-intersecting and
`completeOn {0, 1, 2, 3} 3` is not `0`-critical. -/
theorem exists_completeOn_isTIntersecting_isTCritical_fin_four :
    let Y : Finset (Fin 4) := {0, 1, 2, 3}
    let H := TauCeti.UniformHypergraph.completeOn Y 3
    Nontrivial (Fin 4) ∧ H.IsTIntersecting 2 ∧ H.IsTCritical 2 ∧ #H.edges = 4 ∧
      ¬ (TauCeti.UniformHypergraph.completeOn Y 2).IsTIntersecting 1 ∧
      ¬ H.IsTCritical 0 := by
  intro Y H
  have hY : #Y = 4 := by decide
  refine ⟨inferInstance,
    TauCeti.UniformHypergraph.completeOn_isTIntersecting (by rw [hY]),
    TauCeti.UniformHypergraph.completeOn_isTCritical (by decide) (by decide) (by rw [hY]),
    by rw [TauCeti.UniformHypergraph.card_edges_completeOn, hY]; decide,
    fun hint ↦ ?_, fun hcrit0 ↦ ?_⟩
  · rw [TauCeti.UniformHypergraph.isTIntersecting_iff] at hint
    have h01 : ({0, 1} : Finset (Fin 4)) ∈ (TauCeti.UniformHypergraph.completeOn Y 2).edges := by
      rw [TauCeti.UniformHypergraph.mem_edges_completeOn]
      decide
    have h23 : ({2, 3} : Finset (Fin 4)) ∈ (TauCeti.UniformHypergraph.completeOn Y 2).edges := by
      rw [TauCeti.UniformHypergraph.mem_edges_completeOn]
      decide
    have hle := hint h01 h23
    revert hle
    decide
  · rw [TauCeti.UniformHypergraph.isTCritical_iff,
      TauCeti.UniformHypergraph.tTransversalNum_zero] at hcrit0
    exact absurd hcrit0 (by decide)

/-- Concrete `[Nontrivial]` separation witness on `Fin 4`: `trivialIntersectingStar {0, 1} 3` is
`3`-uniform and `2`-intersecting of cardinality `2`, yet has `2`-transversal number `2 < 3` and so
is not `(3, 2)`-critical. -/
theorem exists_trivialIntersectingStar_not_isTCritical_fin_four :
    let 𝒮 := trivialIntersectingStar ({0, 1} : Finset (Fin 4)) 3
    Nontrivial (Fin 4) ∧ (𝒮 : Set (Finset (Fin 4))).Sized 3 ∧
      (𝒮 : Set (Finset (Fin 4))).IsTIntersecting 2 ∧ 𝒮.tTransversalNum 2 = 2 ∧
      ¬ 𝒮.IsTCritical 3 2 ∧ #𝒮 = 2 := by
  dsimp only
  let 𝒮 := trivialIntersectingStar ({0, 1} : Finset (Fin 4)) 3
  have htau : 𝒮.tTransversalNum 2 = 2 := by
    refine le_antisymm ?_ ?_
    · have htr : 𝒮.IsTTransversal 2 ({0, 1} : Finset (Fin 4)) := by
        intro E hE
        rw [mem_trivialIntersectingStar] at hE
        rw [inter_eq_left.mpr hE.2]
        decide
      simpa using htr.tTransversalNum_le
    · rw [le_tTransversalNum_iff]
      intro T hT
      have h012 : ({0, 1, 2} : Finset (Fin 4)) ∈ 𝒮 := by
        rw [mem_trivialIntersectingStar]
        decide
      have hle : 2 ≤ #(T ∩ ({0, 1, 2} : Finset (Fin 4))) := hT h012
      exact Nat.cast_le.mpr (hle.trans (card_le_card inter_subset_left))
  refine ⟨inferInstance, sized_trivialIntersectingStar _ 3, ?_, htau, fun hcrit ↦ ?_, ?_⟩
  · simpa [show #({0, 1} : Finset (Fin 4)) = 2 by decide] using
      isTIntersecting_trivialIntersectingStar ({0, 1} : Finset (Fin 4)) 3
  · rw [hcrit.tTransversalNum_eq] at htau
    exact absurd htau (by decide)
  · rw [card_trivialIntersectingStar (by decide : #({0, 1} : Finset (Fin 4)) = 2) (by decide)]
    decide

/-- Concrete `[Nontrivial]` witnesses on `Fin 4` for `Finset.johnsonDist` and
`Finset.johnsonDiam`: positive distance, equality in the triangle inequality, diameters `1` and
`2`, and asymmetry when set cardinalities differ. -/
theorem exists_johnsonDist_johnsonDiam_fin_four :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {1, 2}
    let C : Finset (Fin 4) := {2, 3}
    Nontrivial (Fin 4) ∧ 1 ≤ johnsonDist A B ∧
      johnsonDist A C = johnsonDist A B + johnsonDist B C ∧
      ({A, B} : Finset (Finset (Fin 4))).johnsonDiam = 1 ∧
      ({A, B, C} : Finset (Finset (Fin 4))).johnsonDiam = 2 ∧
      johnsonDist ({0} : Finset (Fin 4)) {0, 1} ≠
        johnsonDist ({0, 1} : Finset (Fin 4)) {0} := by
  intro A B C
  have hAB : johnsonDist A B = 1 := by rw [johnsonDist_def]; decide
  have hBC : johnsonDist B C = 1 := by rw [johnsonDist_def]; decide
  have hAC : johnsonDist A C = 2 := by rw [johnsonDist_def]; decide
  have hdiam1 : ({A, B} : Finset (Finset (Fin 4))).johnsonDiam = 1 := by
    refine le_antisymm ?_ (hAB ▸ johnsonDist_le_johnsonDiam (by simp) (by simp))
    rw [johnsonDiam_le_iff]
    intro X hX Y hY
    simp only [mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · simp
    · omega
    · rw [johnsonDist_comm (by decide : #B = #A)]; omega
    · simp
  have hdiam2 : ({A, B, C} : Finset (Finset (Fin 4))).johnsonDiam = 2 := by
    refine le_antisymm ?_ (hAC ▸ johnsonDist_le_johnsonDiam (by simp) (by simp))
    rw [johnsonDiam_le_iff]
    intro X hX Y hY
    simp only [mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · simp
    · omega
    · omega
    · rw [johnsonDist_comm (by decide : #B = #A)]; omega
    · simp
    · omega
    · rw [johnsonDist_comm (by decide : #C = #A)]; omega
    · rw [johnsonDist_comm (by decide : #C = #B)]; omega
    · simp
  refine ⟨inferInstance, by omega, by omega, hdiam1, hdiam2, ?_⟩
  rw [johnsonDist_def, johnsonDist_def]
  decide

end Witnesses

end Finset
