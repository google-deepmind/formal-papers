module

public import PaperLib.Combinatorics.Hypergraph.PartBlowup
public import PaperLib.Combinatorics.Hypergraph.SparseAlteration

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Jumping Hypergraph Turán Densities, Frankl–Rödl Equivalence, and Erdős's Jump Range

Theory of jumping and non-jumping Turán densities for `r`-uniform hypergraphs over
`TauCeti.UniformHypergraph`, proved under standard Lean axioms:

1. **Jump and non-jump definitions and characterizations**: `IsJump`, induced-subhypergraph
   formulation `isJump_iff_induceFinset`, universe-polymorphic finite-type formulation
   `isJump_iff_forall_fintype`, and `IsNonJump`.
2. **Frankl–Rödl jump characterization theorem (1984)**: equivalence of `IsJump r α` for `2 ≤ r`
   and `α ∈ [0, 1)` with right-hand spectral gaps
   `Disjoint (turanSpectrumInf r) (Set.Ioo α (α + c))` (`isJump_iff_disjoint_turanSpectrumInf`)
   and with finite forbidden families whose members all have Lagrangian strictly exceeding
   `α / r!` (`isJump_iff_exists_finset_lagrangian`, `isNonJump_iff_forall_finset_lagrangian`).
3. **Erdős's `[0, r! / r^r)` jump theorem (1964)**: every `α ∈ [0, r! / r^r)` is a jump for
   `2 ≤ r` (`isJump_of_lt_factorial_div_pow`, `isJump_zero`), `turanSpectrumInf r` is disjoint from
   `(0, r! / r^r)` (`disjoint_turanSpectrumInf_Ioo_factorial_div_pow`), and uniformity-`3`
   specialization to `[0, 2 / 9)` (`isJump_three_of_lt_two_ninths`,
   `disjoint_turanSpectrumInf_three_Ioo_two_ninths`).

## Main declarations

- `TauCeti.UniformHypergraph.IsJump`, `isJump_iff_induceFinset`, `isJump_iff_forall_fintype`,
  `IsNonJump`
- `TauCeti.UniformHypergraph.isJump_iff_disjoint_turanSpectrumInf`,
  `isJump_iff_exists_finset_lagrangian`, `isNonJump_iff_forall_finset_lagrangian`
- `TauCeti.UniformHypergraph.isJump_of_lt_factorial_div_pow`, `isJump_zero`,
  `disjoint_turanSpectrumInf_Ioo_factorial_div_pow`, `isJump_three_of_lt_two_ninths`,
  `disjoint_turanSpectrumInf_three_Ioo_two_ninths`

## References

* Zilong Yan, Yuejian Peng, *Non-jumping Tur\'an densities of hypergraphs*, arXiv:2112.14943
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter Function

namespace TauCeti.UniformHypergraph

/-! ### 1. Definitions and induced-subhypergraph characterizations -/

section Defs

/-- A real number `α ∈ [0, 1)` is a **jump** for uniformity `r` (`IsJump r α`) if there exists a
positive gap `c > 0` such that for every `ε > 0` and every target order `m ≥ r`, every
sufficiently large `r`-uniform hypergraph `G` on `Fin n` with edge density at least `α + ε`
admits an `m`-vertex `r`-uniform hypergraph `H` embedding into `G` of edge density at least
`α + c`. -/
def IsJump (r : ℕ) (α : ℝ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∃ c > 0, ∀ ε > 0, ∀ m ≥ r, ∃ n₀ : ℕ,
    ∀ n > n₀, ∀ G : UniformHypergraph r (Fin n),
      α + ε ≤ (G.edgeDensity : ℝ) →
        ∃ H : UniformHypergraph r (Fin m), H.Embeds G ∧ α + c ≤ (H.edgeDensity : ℝ)

lemma isJump_def (r : ℕ) (α : ℝ) :
    IsJump r α = (0 ≤ α ∧ α < 1 ∧ ∃ c > 0, ∀ ε > 0, ∀ m ≥ r, ∃ n₀ : ℕ,
      ∀ n > n₀, ∀ G : UniformHypergraph r (Fin n),
        α + ε ≤ (G.edgeDensity : ℝ) →
          ∃ H : UniformHypergraph r (Fin m), H.Embeds G ∧ α + c ≤ (H.edgeDensity : ℝ)) := by rfl

@[simp, grind =] lemma isJump_iff {r : ℕ} {α : ℝ} :
    IsJump r α ↔ 0 ≤ α ∧ α < 1 ∧ ∃ c > 0, ∀ ε > 0, ∀ m ≥ r, ∃ n₀ : ℕ,
      ∀ n > n₀, ∀ G : UniformHypergraph r (Fin n),
        α + ε ≤ (G.edgeDensity : ℝ) →
          ∃ H : UniformHypergraph r (Fin m), H.Embeds G ∧ α + c ≤ (H.edgeDensity : ℝ) := Iff.rfl

/-- Every jumping threshold `α` is nonnegative. -/
lemma IsJump.nonneg {r : ℕ} {α : ℝ} (h : IsJump r α) : 0 ≤ α := h.1

/-- Every jumping threshold `α` is strictly less than `1`. -/
lemma IsJump.lt_one {r : ℕ} {α : ℝ} (h : IsJump r α) : α < 1 := h.2.1

private lemma embeds_trans_local {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩; rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma card_edges_induceFinset_eq_induce {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (U : Finset V) :
    #(G.induceFinset U).edges = #(G.induce U).edges := by
  refine card_bij (fun e _ ↦ e.map (Embedding.subtype _))
    (fun e he ↦ mem_induce_edges_iff.mpr ⟨mem_edges_induceFinset_iff.mp he, fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.property⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective (Embedding.subtype _) h) fun f hf ↦ ?_
  rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfU⟩
  have hmap : (f.subtype (· ∈ U)).map (Embedding.subtype _) = f := by
    ext v; simp only [Finset.mem_map, mem_subtype, Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]; exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hfU hv, hv⟩⟩
  exact ⟨f.subtype (· ∈ U), by rw [mem_edges_induceFinset_iff, hmap]; exact hfG, hmap⟩

private lemma induceFinset_embeds_self {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (U : Finset V) : (G.induceFinset U).Embeds G :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun e he ↦ by
    simpa only [Finset.map_eq_image, Embedding.coe_subtype] using mem_edges_induceFinset_iff.mp he⟩⟩

private lemma choose_mul_identity {r m M : ℕ} (hrm : r ≤ m) (hmM : m ≤ M) :
    M.choose m * m.choose r = M.choose r * (M - r).choose (m - r) := by
  have hsum := (complete r (Fin M)).sum_card_edges_induce_powersetCard univ hrm (by simp [hmM])
  have hind (U : Finset (Fin M)) : #((complete r (Fin M)).induce U).edges = (#U).choose r := by
    rw [← card_powersetCard]; congr 1; ext e
    simp only [mem_induce_edges_iff, mem_edges_complete, mem_powersetCard, and_comm]
  rw [sum_congr rfl fun U hU ↦ (hind U).trans (by rw [(mem_powersetCard.mp hU).2]),
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, induce_univ,
    card_edges_complete, Fintype.card_fin] at hsum; exact hsum

private lemma exists_induceFinset_edgeDensity_ge_of_embeds {r : ℕ} {W V : Type*} [Fintype W]
    [DecidableEq V] {G : UniformHypergraph r V} {B : UniformHypergraph r W} {m : ℕ} {γ : ℝ}
    (hrm : r ≤ m) (hmW : m ≤ Fintype.card W) (hemb : B.Embeds G)
    (hdens : γ ≤ (B.edgeDensity : ℝ)) :
    ∃ U : Finset V, #U = m ∧ γ ≤ ((G.induceFinset U).edgeDensity : ℝ) := by
  classical
  rcases embeds_iff.mp hemb with ⟨φ, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hφinj, hφhom⟩
  let M : ℕ := Fintype.card W; let S : Finset V := univ.image φ
  have hScard : #S = M := by simpa [S, M] using card_image_of_injective (univ : Finset W) hφinj
  by_contra! hlt
  have hUm : ∀ U ∈ S.powersetCard m, (#(G.induce U).edges : ℝ) < γ * (m.choose r : ℝ) := by
    intro U hU; have hUcard : #U = m := (mem_powersetCard.mp hU).2; have hltU := hlt U hUcard
    rw [edgeDensity_def, Fintype.card_coe, hUcard, G.card_edges_induceFinset_eq_induce U,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      div_lt_iff₀ (by exact_mod_cast Nat.choose_pos hrm)] at hltU; exact hltU
  have hsum_lt := sum_lt_sum_of_nonempty
    (card_pos.mp (by rw [card_powersetCard, hScard]; exact Nat.choose_pos hmW)) hUm
  rw [sum_const, card_powersetCard, hScard, nsmul_eq_mul, ← Nat.cast_sum,
    G.sum_card_edges_induce_powersetCard S hrm (hScard ▸ hmW), hScard, Nat.cast_mul] at hsum_lt
  have hid : (M.choose m : ℝ) * (γ * (m.choose r : ℝ)) =
      γ * (M.choose r : ℝ) * ((M - r).choose (m - r) : ℝ) := by
    have hc : (M.choose m : ℝ) * (m.choose r : ℝ) =
        (M.choose r : ℝ) * ((M - r).choose (m - r) : ℝ) := by
      exact_mod_cast choose_mul_identity hrm hmW
    linear_combination γ * hc
  have hB_le : #B.edges ≤ #(G.induce S).edges := by
    rw [← card_image_of_injective _ (Finset.image_injective hφinj)]
    refine card_le_card fun _ he' ↦ ?_; rcases mem_image.mp he' with ⟨e, he, rfl⟩
    exact mem_induce_edges_iff.mpr ⟨(isHom_iff.mp hφhom) e he, image_subset_image (subset_univ e)⟩
  have hB_ge : γ * (M.choose r : ℝ) ≤ (#(G.induce S).edges : ℝ) := by
    rw [edgeDensity_def, show Fintype.card W = M from rfl, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast, le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hrm.trans hmW))] at hdens
    exact hdens.trans (Nat.cast_le.mpr hB_le)
  have hpos : (0 : ℝ) < ((M - r).choose (m - r) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hmW r)
  linarith [mul_le_mul_of_nonneg_right hB_ge hpos.le]

private lemma edgeDensity_induceFinset_mapEquiv {r : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁]
    [DecidableEq V₂] (φ : V₁ ≃ V₂) (G : UniformHypergraph r V₁) (U : Finset V₁) :
    ((G.mapEquiv φ).induceFinset (U.map φ.toEmbedding)).edgeDensity =
      (G.induceFinset U).edgeDensity := by
  rw [edgeDensity_def, edgeDensity_def, Fintype.card_coe, Fintype.card_coe, card_map,
    card_edges_induceFinset_eq_induce, card_edges_induceFinset_eq_induce]; congr 2
  refine card_bij (fun e _ ↦ e.map φ.symm.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective φ.symm.toEmbedding h) ?_
  · intro e he; rcases mem_induce_edges_iff.mp he with ⟨heG, heU⟩
    refine mem_induce_edges_iff.mpr ⟨mem_mapEquiv_edges_iff.mp heG, fun v hv ↦ ?_⟩
    rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
    rcases Finset.mem_map.mp (heU hw) with ⟨u, hu, rfl⟩; simpa using hu
  · intro f hf; rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfU⟩
    refine ⟨f.map φ.toEmbedding, mem_induce_edges_iff.mpr
      ⟨map_mem_mapEquiv_edges_iff.mpr hfG, Finset.map_subset_map.mpr hfU⟩, by ext v; simp⟩

/-- Induced-subhypergraph characterization of `IsJump r α` on `Fin n`. -/
theorem isJump_iff_induceFinset {r : ℕ} {α : ℝ} :
    IsJump r α ↔
      0 ≤ α ∧ α < 1 ∧ ∃ c > 0, ∀ ε > 0, ∀ m ≥ r, ∃ N₀ : ℕ,
        ∀ n ≥ N₀, ∀ G : UniformHypergraph r (Fin n),
          α + ε ≤ (G.edgeDensity : ℝ) →
            ∃ U : Finset (Fin n), #U = m ∧ α + c ≤ ((G.induceFinset U).edgeDensity : ℝ) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun c ↦
    and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ forall₂_congr fun m hrm ↦ ⟨?_, ?_⟩
  · rintro ⟨n₀, hn₀⟩; refine ⟨n₀ + 1, fun n hn G hG ↦ ?_⟩
    rcases hn₀ n (by omega) G hG with ⟨H, hemb, hdens⟩
    exact exists_induceFinset_edgeDensity_ge_of_embeds hrm (by simp) hemb hdens
  · rintro ⟨N₀, hN₀⟩; refine ⟨N₀, fun n hn G hG ↦ ?_⟩
    rcases hN₀ n hn.le G hG with ⟨U, hUcard, hdens⟩
    let ψ : ↥U ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hUcard])
    refine ⟨(G.induceFinset U).mapEquiv ψ, embeds_iff.mpr ⟨Subtype.val ∘ ψ.symm,
      isEmbed_iff.mpr ⟨Subtype.val_injective.comp ψ.symm.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩,
      by rwa [← ((G.induceFinset U).isoMapEquiv ψ).edgeDensity_eq]⟩
    have he' := mem_edges_induceFinset_iff.mp (mem_mapEquiv_edges_iff.mp he)
    rwa [show e.image (Subtype.val ∘ ψ.symm) =
      (e.map ψ.symm.toEmbedding).map (Embedding.subtype _) by
      rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]; rfl]

private lemma pull_induceFinset_equiv {r m : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (φ : V₁ ≃ V₂) (G : UniformHypergraph r V₁) {γ : ℝ}
    (h : ∃ U' : Finset V₂, #U' = m ∧ γ ≤ (((G.mapEquiv φ).induceFinset U').edgeDensity : ℝ)) :
    ∃ U : Finset V₁, #U = m ∧ γ ≤ ((G.induceFinset U).edgeDensity : ℝ) := by
  rcases h with ⟨U', hU'card, hdens⟩
  refine ⟨U'.map φ.symm.toEmbedding, by simpa using hU'card, ?_⟩
  have hEq := edgeDensity_induceFinset_mapEquiv φ G (U'.map φ.symm.toEmbedding)
  rw [show (U'.map φ.symm.toEmbedding).map φ.toEmbedding = U' by ext x; simp] at hEq
  rwa [← hEq]

/-- Universe-polymorphic characterization of `IsJump r α` across all finite vertex types
`V : Type u`. -/
theorem isJump_iff_forall_fintype.{u} {r : ℕ} {α : ℝ} :
    IsJump r α ↔
      0 ≤ α ∧ α < 1 ∧ ∃ c > 0, ∀ ε > 0, ∀ m ≥ r, ∃ N₀ : ℕ,
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : UniformHypergraph r V),
          N₀ ≤ Fintype.card V → α + ε ≤ (G.edgeDensity : ℝ) →
            ∃ U : Finset V, #U = m ∧ α + c ≤ ((G.induceFinset U).edgeDensity : ℝ) := by
  rw [isJump_iff_induceFinset]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun c ↦
    and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ forall₂_congr fun m _ ↦ ⟨?_, ?_⟩
  · rintro ⟨N₀, hN₀⟩; refine ⟨N₀, fun {V} _ _ G hn hG ↦ ?_⟩
    let φ := Fintype.equivFin V
    exact pull_induceFinset_equiv φ G (hN₀ (Fintype.card V) hn (G.mapEquiv φ)
      (by rwa [← (G.isoMapEquiv φ).edgeDensity_eq]))
  · rintro ⟨N₀, hN₀⟩; refine ⟨N₀, fun n hn G hG ↦ ?_⟩
    let φ : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    exact pull_induceFinset_equiv φ G (hN₀ (G.mapEquiv φ) (by simpa using hn)
      (by rwa [← (G.isoMapEquiv φ).edgeDensity_eq]))

/-- A real number `α ∈ [0, 1)` is a **non-jump** for uniformity `r` (`IsNonJump r α`) if it is not
a jump for `r`. -/
def IsNonJump (r : ℕ) (α : ℝ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ¬ IsJump r α

lemma isNonJump_def (r : ℕ) (α : ℝ) :
    IsNonJump r α = (0 ≤ α ∧ α < 1 ∧ ¬ IsJump r α) := by rfl

@[simp, grind =] lemma isNonJump_iff {r : ℕ} {α : ℝ} :
    IsNonJump r α ↔ 0 ≤ α ∧ α < 1 ∧ ¬ IsJump r α := Iff.rfl

/-- Every non-jumping threshold `α` is nonnegative. -/
lemma IsNonJump.nonneg {r : ℕ} {α : ℝ} (h : IsNonJump r α) : 0 ≤ α := h.1

/-- Every non-jumping threshold `α` is strictly less than `1`. -/
lemma IsNonJump.lt_one {r : ℕ} {α : ℝ} (h : IsNonJump r α) : α < 1 := h.2.1

/-- A non-jumping threshold for `r` is not a jump for `r`. -/
lemma IsNonJump.not_isJump {r : ℕ} {α : ℝ} (h : IsNonJump r α) : ¬ IsJump r α := h.2.2

end Defs

/-! ### 2. Frankl–Rödl characterization of jumping Turán densities -/

section FranklRodl

private lemma isFree_empty_of_turanNumber_pos {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hpos : 0 < turanNumber r ℱ n) :
    (empty r (Fin n)).IsFree ℱ := by
  have hne : (freeHypergraphs r ℱ n).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
    rw [turanNumber_def, hemp, sup_empty] at hpos; exact Nat.not_lt_zero _ hpos
  rcases hne with ⟨G₀, hG₀⟩
  exact (mem_freeHypergraphs_iff.mp hG₀).mono_edges (by simp [edges_empty])

private lemma isFree_of_embeds_local {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {H₁ : UniformHypergraph r V} {H₂ : UniformHypergraph r W}
    (h : H₂.IsFree ℱ) (hemb : H₁.Embeds H₂) : H₁.IsFree ℱ :=
  isFree_iff.mpr fun F hF hF₁ ↦ (isFree_iff.mp h) F hF (embeds_trans_local hF₁ hemb)

private lemma turanDensity_empty_eq_one (r : ℕ) :
    turanDensity r (∅ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) = 1 := by
  refine tendsto_nhds_unique (tendsto_turanNumber_div_choose_turanDensity r ∅)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr' ?_)
  filter_upwards [eventually_ge_atTop r] with n hrn
  have hnum : turanNumber r ∅ n = n.choose r := le_antisymm (turanNumber_le_choose r ∅ n)
    ((card_edges_le_turanNumber (by simp [isFree_iff] :
      (complete r (Fin n)).IsFree ∅)).trans_eq' (by simp [card_edges_complete]))
  rw [hnum, div_self (by exact_mod_cast (Nat.choose_pos hrn).ne')]

private lemma isJump_imp_disjoint_turanSpectrumInf {r : ℕ} {α : ℝ} (h : IsJump r α) :
    ∃ c > 0, Disjoint (turanSpectrumInf r) (Set.Ioo α (α + c)) := by
  rcases isJump_iff_induceFinset.mp h with ⟨_, _, c, hc, hjump⟩
  refine ⟨c, hc, Set.disjoint_left.mpr fun β hβ hIoo ↦ ?_⟩
  rcases mem_turanSpectrumInf_iff.mp hβ with ⟨ℱ, rfl⟩
  rcases Set.mem_Ioo.mp hIoo with ⟨hgt, hlt⟩
  rcases (((tendsto_turanNumber_div_choose_turanDensity r ℱ).eventually
    (Iio_mem_nhds hlt)).and (eventually_ge_atTop r)).exists with ⟨m, hm_lt, hrm⟩
  rcases hjump (turanDensity r ℱ - α) (sub_pos.mpr hgt) m hrm with ⟨N₀, hN₀⟩
  let n : ℕ := max N₀ r
  have hn_ge : α + (turanDensity r ℱ - α) ≤ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ) := by
    simpa using turanDensity_le_turanNumber_div_choose ℱ (le_max_right N₀ r)
  have htpos : 0 < turanNumber r ℱ n := by
    by_contra! h0; rw [Nat.le_zero.mp h0, Nat.cast_zero, zero_div] at hn_ge; linarith
  rcases exists_isFree_card_edges_eq_turanNumber (isFree_empty_of_turanNumber_pos htpos) with
    ⟨G, hGfree, hGedges⟩
  rcases hN₀ n (le_max_left N₀ r) G (by simpa [edgeDensity_def, hGedges] using hn_ge) with
    ⟨U, hUcard, hUdens⟩
  have hUedges : #(G.induceFinset U).edges ≤ turanNumber r ℱ m := by
    simpa [hUcard] using card_edges_le_turanNumber_of_fintype
      (isFree_of_embeds_local hGfree (G.induceFinset_embeds_self U))
  have hUle :
      ((G.induceFinset U).edgeDensity : ℝ) ≤ (turanNumber r ℱ m : ℝ) / (m.choose r : ℝ) := by
    rw [edgeDensity_def, Fintype.card_coe, hUcard, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hUedges) (Nat.cast_nonneg _)
  linarith [Set.mem_Iio.mp hm_lt]

private lemma exists_finset_lagrangian_of_disjoint_turanSpectrumInf {r : ℕ} {α : ℝ} (hr : 2 ≤ r)
    (hα0 : 0 ≤ α) (h : ∃ c > 0, Disjoint (turanSpectrumInf r) (Set.Ioo α (α + c))) :
    ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
      turanDensity r (ℱ : Set _) ≤ α ∧ ∀ F ∈ ℱ, α / (r.factorial : ℝ) < F.2.lagrangian := by
  classical
  rcases h with ⟨c₀, hc₀, hdisj⟩; let c : ℝ := c₀ / 2; have hc : 0 < c := half_pos hc₀
  have hlim : Tendsto (fun m : ℕ ↦ (α + c) * ((r.factorial : ℝ) * (m.choose r : ℝ) / (m : ℝ) ^ r))
      atTop (nhds (α + c)) := by
    simpa using (tendsto_const_nhds (x := α + c)).mul (tendsto_factorial_mul_choose_div_pow r)
  rcases ((hlim.eventually (Ioi_mem_nhds (by linarith : α < α + c))).and
    (eventually_ge_atTop r)).exists with ⟨m, hm_gt, hrm⟩
  let ℱ : Finset (Σ k : ℕ, UniformHypergraph r (Fin k)) :=
    ((freeHypergraphs r ∅ m).filter fun F ↦ α + c ≤ (F.edgeDensity : ℝ)).image (fun F ↦ ⟨m, F⟩)
  refine ⟨ℱ, ?_, ?_⟩
  · have hemp : (empty r (Fin m)).IsFree (ℱ : Set _) := isFree_iff.mpr fun F hF hemb ↦ by
      rcases mem_image.mp hF with ⟨H, hH, rfl⟩
      have hHdens : 0 < (H.edgeDensity : ℝ) := lt_of_lt_of_le (by linarith) (mem_filter.mp hH).2
      have hne : H.edges.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ by
        rw [edgeDensity_def, h0, card_empty] at hHdens; norm_num at hHdens
      rcases hne with ⟨e, he⟩; rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
      have := (isHom_iff.mp (isEmbed_iff.mp hφ).2) e he; simp [edges_empty] at this
    rcases exists_isFree_card_edges_eq_turanNumber hemp with ⟨H, hHfree, hHedges⟩
    have hHlt : (H.edgeDensity : ℝ) < α + c := by
      by_contra! hge
      exact (isFree_iff.mp hHfree) ⟨m, H⟩ (mem_image.mpr ⟨H, mem_filter.mpr
        ⟨mem_freeHypergraphs_iff.mpr (by simp [isFree_iff]), hge⟩, rfl⟩)
        (embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨injective_id, isHom_id H⟩⟩)
    have hπ_lt : turanDensity r (ℱ : Set _) < α + c₀ := by
      have hle := turanDensity_le_turanNumber_div_choose (ℱ : Set _) hrm
      have hEq : (turanNumber r (ℱ : Set _) m : ℝ) / (m.choose r : ℝ) = (H.edgeDensity : ℝ) := by
        simp [edgeDensity_def, hHedges]
      dsimp [c] at hHlt; linarith
    by_contra! hπ_gt
    exact Set.disjoint_left.mp hdisj (mem_turanSpectrumInf_iff.mpr ⟨_, rfl⟩) ⟨hπ_gt, hπ_lt⟩
  · intro F hF; rcases mem_image.mp hF with ⟨H, hH, rfl⟩
    have hHdens : α + c ≤ (H.edgeDensity : ℝ) := (mem_filter.mp hH).2
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hedges_ge : (α + c) * (m.choose r : ℝ) ≤ (#H.edges : ℝ) := by
      rw [edgeDensity_def, Fintype.card_fin, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
        le_div_iff₀ (by exact_mod_cast Nat.choose_pos hrm)] at hHdens; exact hHdens
    have hpos_fac : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    rw [div_lt_iff₀ hpos_fac]
    calc α < (α + c) * ((r.factorial : ℝ) * (m.choose r : ℝ) / (m : ℝ) ^ r) := hm_gt
      _ = (r.factorial : ℝ) * (((α + c) * (m.choose r : ℝ)) / (m : ℝ) ^ r) := by ring
      _ ≤ (r.factorial : ℝ) * ((#H.edges : ℝ) / (m : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hedges_ge (by positivity))
            hpos_fac.le
      _ ≤ (r.factorial : ℝ) * H.lagrangian :=
          mul_le_mul_of_nonneg_left (by simpa using H.card_edges_div_pow_le_lagrangian) hpos_fac.le
      _ = H.lagrangian * (r.factorial : ℝ) := mul_comm _ _

private lemma partBlowup_embeds_uniformBlowup {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) {w : V → ℕ} {T : ℕ} (hw : ∀ v, w v ≤ T) :
    (G.partBlowup w).Embeds (G.uniformBlowup T) := by
  let ι : (Σ v : V, Fin (w v)) → V × Fin T := fun x ↦ (x.1, Fin.castLE (hw x.1) x.2)
  have hinj : Injective ι := fun ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ h ↦ by
    have hv : v₁ = v₂ := (Prod.mk.inj h).1; subst hv
    exact Sigma.ext rfl (heq_of_eq ((Fin.castLE_injective (hw v₁)) (Prod.mk.inj h).2))
  refine embeds_iff.mpr ⟨ι, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩
  rcases mem_edges_partBlowup_iff.mp he' with ⟨hc, _, hmem⟩
  have hfst : (e'.image ι).image Prod.fst = e'.image Sigma.fst := by rw [image_image]; rfl
  rw [mem_edges_uniformBlowup_iff]
  exact ⟨(card_image_of_injective _ hinj).trans hc, hfst ▸ hmem⟩

private lemma uniformBlowup_embeds_mapEquiv {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (φ : U ≃ V) (G : UniformHypergraph r U) (T : ℕ) :
    (G.uniformBlowup T).Embeds ((G.mapEquiv φ).uniformBlowup T) := by
  let ι : U × Fin T → V × Fin T := fun x ↦ (φ x.1, x.2)
  have hinj : Injective ι := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (φ.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  refine embeds_iff.mpr ⟨ι, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩
  rw [mem_edges_uniformBlowup_iff] at he' ⊢
  rcases he' with ⟨hc, hmem⟩
  have hfst : (e'.image ι).image Prod.fst = (e'.image Prod.fst).image φ := by
    rw [image_image, image_image]; rfl
  exact ⟨(card_image_of_injective _ hinj).trans hc, hfst ▸ image_mem_mapEquiv_edges_iff.mpr hmem⟩

private noncomputable def orderEmbedAux {r p n : ℕ} (F : UniformHypergraph r (Fin p))
    (G : UniformHypergraph r (Fin n)) : UniformHypergraph p (Fin n) := by
  classical
  exact ⟨((univ : Finset (Fin n)).powersetCard p).filter fun S ↦
    ∃ f : Fin p ↪o Fin n, univ.image f = S ∧ F.IsEmbed G f,
    fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

private lemma mem_edges_orderEmbedAux_iff {r p n : ℕ} {F : UniformHypergraph r (Fin p)}
    {G : UniformHypergraph r (Fin n)} {S : Finset (Fin n)} :
    S ∈ (orderEmbedAux F G).edges ↔
      #S = p ∧ ∃ f : Fin p ↪o Fin n, univ.image f = S ∧ F.IsEmbed G f := by
  simp only [orderEmbedAux, mem_filter, mem_powersetCard, subset_univ, true_and]

private lemma exists_perm_orderEmbedAux_of_embeds {r p n : ℕ} {F : UniformHypergraph r (Fin p)}
    {G : UniformHypergraph r (Fin n)} {K : Finset (Fin n)} (hemb : F.Embeds (G.induceFinset K)) :
    ∃ (σ : Equiv.Perm (Fin p)) (S : Finset (Fin n)),
      S ⊆ K ∧ S ∈ (orderEmbedAux (F.mapEquiv σ) G).edges := by
  rcases embeds_iff.mp hemb with ⟨ψ, hψ⟩
  let φ : Fin p → Fin n := Subtype.val ∘ ψ
  have hφ : F.IsEmbed G φ :=
    (isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun e he ↦ by
      simpa only [Finset.map_eq_image, Embedding.coe_subtype] using
        mem_edges_induceFinset_iff.mp he⟩ : (G.induceFinset K).IsEmbed G Subtype.val).comp hψ
  let S : Finset (Fin n) := univ.image φ
  have hScard : #S = p := by
    simpa [S] using card_image_of_injective (univ : Finset (Fin p)) (isEmbed_iff.mp hφ).1
  let f : Fin p ↪o Fin n := S.orderEmbOfFin hScard
  have hf_img : univ.image f = S := by simp [f]
  have hex : ∀ i : Fin p, ∃ j : Fin p, f j = φ i := fun i ↦ by
    simpa using (hf_img ▸ mem_image_of_mem φ (mem_univ i) : φ i ∈ univ.image f)
  let τ : Fin p → Fin p := fun i ↦ (hex i).choose
  have hτ_eq : ∀ i, f (τ i) = φ i := fun i ↦ (hex i).choose_spec
  have hτinj : Injective τ := fun i₁ i₂ h ↦
    (isEmbed_iff.mp hφ).1 (by rw [← hτ_eq i₁, ← hτ_eq i₂, h])
  let σ : Equiv.Perm (Fin p) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
  refine ⟨σ, S, fun x hx ↦ by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact (ψ i).property,
    mem_edges_orderEmbedAux_iff.mpr ⟨hScard, f, hf_img, isEmbed_iff.mpr ⟨f.injective,
      isHom_iff.mpr fun e he ↦ ?_⟩⟩⟩
  have himg : e.image f = (e.map σ.symm.toEmbedding).image φ := by
    ext x; simp only [mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨σ.symm j, ⟨j, hj, rfl⟩, ?_⟩,
      fun ⟨_, ⟨j, hj, rfl⟩, hxj⟩ ↦ ⟨j, hj, ?_⟩⟩ <;>
    · have h1 := hτ_eq (σ.symm j); change f (σ (σ.symm j)) = φ (σ.symm j) at h1
      rw [σ.apply_symm_apply] at h1; first | exact h1.symm.trans hxj | exact h1.trans hxj
  rw [himg]; exact (isHom_iff.mp (isEmbed_iff.mp hφ).2) _ (mem_mapEquiv_edges_iff.mp he)

private lemma uniformBlowup_embeds_of_hasCompleteMultipartite_orderEmbedAux {r p n T : ℕ}
    (hp : 1 ≤ p) (hT : 1 ≤ T) {F : UniformHypergraph r (Fin p)} {G : UniformHypergraph r (Fin n)}
    (hm : (orderEmbedAux F G).HasCompleteMultipartite (p * T)) :
    (F.uniformBlowup T).Embeds G := by
  refine embeds_trans_local (F.partBlowupConstIsoUniformBlowup T).symm.isInducedEmbed.isEmbed.embeds
    ?_
  rcases hasCompleteMultipartite_iff.mp hm with ⟨A, hAcard, hAdisj, hAedges⟩
  rcases exists_order_separated_subsets hp hT (fun i ↦ (hAcard i).ge) hAdisj with
    ⟨σ, B, hB, hBord⟩
  let eqv : ∀ j : Fin p, Fin T ≃ ↥(B j) := fun j ↦
    (Fintype.equivFinOfCardEq (by simp [(hB j).2])).symm
  let ψ : (Σ _ : Fin p, Fin T) → Fin n := fun x ↦ (eqv x.1 x.2).val
  have hψinj : Injective ψ := fun ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ hEq ↦ by
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact False.elim ((hBord hlt _ (eqv j₁ a₁).property _ (eqv j₂ a₂).property).ne hEq)
      · rfl
      · exact False.elim ((hBord hgt _ (eqv j₂ a₂).property _ (eqv j₁ a₁).property).ne hEq.symm)
    subst hj; exact Sigma.ext rfl (heq_of_eq ((eqv j₁).injective (Subtype.ext hEq)))
  refine embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψinj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩
  classical
  rcases mem_edges_partBlowup_iff.mp he' with ⟨hc, hc1, hmem⟩
  let g : Fin p → Fin n := fun j ↦
    if hj : ∃ x ∈ e', x.1 = j then ψ hj.choose else (eqv j ⟨0, hT⟩).val
  have hgB : ∀ j : Fin p, g j ∈ B j := fun j ↦ by
    dsimp only [g, ψ]; split_ifs with hj
    · exact (congrArg (fun k ↦ ↑(eqv hj.choose.1 hj.choose.2) ∈ B k) hj.choose_spec.2).mp
        (eqv hj.choose.1 hj.choose.2).property
    · exact (eqv j ⟨0, hT⟩).property
  have hg_strict : StrictMono g := fun i j hij ↦ hBord hij _ (hgB i) _ (hgB j)
  have hg_mem : univ.image g ∈ (orderEmbedAux F G).edges := by
    have himg : univ.image g = univ.image (g ∘ σ.symm) := by
      ext v; simp only [mem_image, mem_univ, true_and, comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, hi⟩⟩
    rw [himg]; exact hAedges (g ∘ σ.symm) fun i ↦ by
      simpa [comp_apply] using (hB (σ.symm i)).1 (hgB (σ.symm i))
  rcases (mem_edges_orderEmbedAux_iff.mp hg_mem).2 with ⟨f, hf_img, hf_emb⟩
  have hScard : #(univ.image g) = p := by
    simpa using card_image_of_injective (univ : Finset (Fin p)) hg_strict.injective
  have hf_eq_g : (f : Fin p → Fin n) = g :=
    (Finset.orderEmbOfFin_unique hScard (fun i ↦ hf_img ▸ mem_image_of_mem f (mem_univ i))
      f.strictMono).trans
      (Finset.orderEmbOfFin_unique hScard (fun i ↦ mem_image_of_mem g (mem_univ i)) hg_strict).symm
  have hinj_fst : Set.InjOn Sigma.fst (e' : Set (Σ _ : Fin p, Fin T)) :=
    card_image_iff.mp (by rw [hc1, hc])
  have himg_eq : e'.image ψ = (e'.image Sigma.fst).image g := by
    ext y; simp only [mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, ?_⟩,
      fun ⟨j, ⟨x, hx, hxj⟩, hy⟩ ↦ ?_⟩
    · dsimp only [g]; split_ifs with hj
      · rw [hinj_fst hj.choose_spec.1 hx hj.choose_spec.2, hxy]
      · exact False.elim (hj ⟨x, hx, rfl⟩)
    · subst hxj; dsimp only [g] at hy; split_ifs at hy with hj
      · exact ⟨hj.choose, hj.choose_spec.1, hy⟩
      · exact False.elim (hj ⟨x, hx, rfl⟩)
  rw [himg_eq]; exact (isHom_iff.mp (isEmbed_iff.mp (hf_eq_g ▸ hf_emb)).2) _ hmem

private lemma exists_blowup_family_of_lagrangian_gt {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hα0 : 0 ≤ α)
    {ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m))} (hℱne : ℱ.Nonempty)
    (hlam : ∀ F ∈ ℱ, α / (r.factorial : ℝ) < F.2.lagrangian) :
    ∃ c > 0, (∀ F ∈ ℱ, r ≤ F.1) ∧ ∀ m ≥ r, ∃ T ≥ 1, ∀ F ∈ ℱ,
      ∃ (W : Type) (_ : Fintype W) (B : UniformHypergraph r W),
        m ≤ Fintype.card W ∧ B.Embeds (F.2.uniformBlowup T) ∧ α + c ≤ (B.edgeDensity : ℝ) := by
  have hF_card : ∀ F ∈ ℱ, r ≤ F.1 := fun F hF ↦ by
    have hpos : 0 < F.2.lagrangian := lt_of_le_of_lt (by positivity) (hlam F hF)
    have hne : F.2.edges.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ by
      have : F.2 = empty r (Fin F.1) := UniformHypergraph.ext (by rwa [edges_empty])
      rw [this, lagrangian_empty] at hpos; exact lt_irrefl 0 hpos
    rcases hne with ⟨e, he⟩; have := card_le_univ e
    rwa [F.2.edge_card e he, Fintype.card_fin] at this
  let lamMin : ℝ := (ℱ.image fun F ↦ F.2.lagrangian).min' (hℱne.image _)
  rcases mem_image.mp (min'_mem (ℱ.image fun F ↦ F.2.lagrangian) (hℱne.image _)) with
    ⟨F₀, hF₀, hF₀eq⟩
  have hlamMin_gt : α < (r.factorial : ℝ) * lamMin := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp (hF₀eq ▸ hlam F₀ hF₀)]
  let c : ℝ := ((r.factorial : ℝ) * lamMin - α) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨c, hc, hF_card, fun m _ ↦ ?_⟩
  have hex : ∀ F : ↥ℱ, ∃ (n_F : ℕ) (y : Fin F.val.1 → ℝ),
      m ≤ n_F ∧ F.val.2.IsOptimalWeight y ∧
        α + c ≤ ((F.val.2.partBlowup (fun v ↦ ⌈(n_F : ℝ) * y v⌉₊)).edgeDensity : ℝ) := fun F ↦ by
    have : Nonempty (Fin F.val.1) := ⟨⟨0, by have := hF_card F.val F.property; omega⟩⟩
    rcases F.val.2.exists_isOptimalWeight with ⟨y, hy⟩
    rcases exists_nat_le_edgeDensity_partBlowup_ceil (by omega : 1 ≤ r) hy hc with ⟨N₁, hN₁⟩
    have hmin : (r.factorial : ℝ) * lamMin ≤ (r.factorial : ℝ) * F.val.2.lagrangian :=
      mul_le_mul_of_nonneg_left (min'_le _ _ (mem_image_of_mem _ F.property)) (by positivity)
    exact ⟨max N₁ m, y, le_max_right N₁ m, hy,
      (show α + c ≤ (r.factorial : ℝ) * F.val.2.lagrangian - c by dsimp [c]; linarith).trans
        (hN₁ (max N₁ m) (le_max_left N₁ m))⟩
  let nFn : ↥ℱ → ℕ := fun F ↦ (hex F).choose
  let T : ℕ := 1 + univ.sup nFn
  refine ⟨T, by omega, fun F hF ↦ ?_⟩
  let y : Fin F.1 → ℝ := (hex ⟨F, hF⟩).choose_spec.choose
  rcases (hex ⟨F, hF⟩).choose_spec.choose_spec with ⟨hm_le, hyOpt, hdens⟩
  rcases mem_simplexSet_iff.mp (isOptimalWeight_iff.mp hyOpt).1 with ⟨hyNN, hySum⟩
  let w : Fin F.1 → ℕ := fun v ↦ ⌈(nFn ⟨F, hF⟩ : ℝ) * y v⌉₊
  have hw_le (v : Fin F.1) : w v ≤ T := by
    have hyv : y v ≤ 1 := hySum ▸ single_le_sum (fun u _ ↦ hyNN u) (mem_univ v)
    have h1 : w v ≤ nFn ⟨F, hF⟩ := Nat.ceil_le.mpr
      (by simpa using mul_le_mul_of_nonneg_left hyv (Nat.cast_nonneg _))
    exact h1.trans ((Finset.le_sup (f := nFn) (mem_univ ⟨F, hF⟩)).trans (by dsimp [T]; omega))
  have hW_ge : m ≤ Fintype.card (Σ v : Fin F.1, Fin (w v)) := by
    have hreal : (nFn ⟨F, hF⟩ : ℝ) ≤ (Fintype.card (Σ v : Fin F.1, Fin (w v)) : ℝ) := by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Nat.cast_sum]
      calc (nFn ⟨F, hF⟩ : ℝ) = ∑ v : Fin F.1, (nFn ⟨F, hF⟩ : ℝ) * y v := by
            rw [← mul_sum, hySum, mul_one]
        _ ≤ ∑ v : Fin F.1, (w v : ℝ) := sum_le_sum fun v _ ↦ Nat.le_ceil _
    exact hm_le.trans (Nat.cast_le.mp hreal)
  exact ⟨Σ v : Fin F.1, Fin (w v), inferInstance, F.2.partBlowup w, hW_ge,
    F.2.partBlowup_embeds_uniformBlowup hw_le, hdens⟩

private lemma denseSubsets_card_ge {r k n : ℕ} {α ε : ℝ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {G : UniformHypergraph r (Fin n)}
    (hrk : r ≤ k) (hkn : k ≤ n)
    (hk_turan : (turanNumber r ℱ k : ℝ) / (k.choose r : ℝ) ≤ α + ε / 2)
    (hG : α + ε ≤ (G.edgeDensity : ℝ)) :
    (ε / 2) * (n.choose k : ℝ) ≤
      (#(((univ : Finset (Fin n)).powersetCard k).filter fun K ↦
        turanNumber r ℱ k < #(G.induce K).edges) : ℝ) := by
  let denseK := ((univ : Finset (Fin n)).powersetCard k).filter fun K ↦
    turanNumber r ℱ k < #(G.induce K).edges
  have hk_pos : (0 : ℝ) < (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrk
  have ht_le : (turanNumber r ℱ k : ℝ) ≤ (α + ε / 2) * (k.choose r : ℝ) :=
    (div_le_iff₀ hk_pos).mp hk_turan
  have hαε_nn : 0 ≤ α + ε / 2 := (div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans hk_turan
  have hpt : ∀ K ∈ (univ : Finset (Fin n)).powersetCard k,
      (#(G.induce K).edges : ℝ) ≤
        (if K ∈ denseK then (k.choose r : ℝ) else 0) + (α + ε / 2) * (k.choose r : ℝ) := by
    intro K hK; split_ifs with hKd
    · have hle : #(G.induce K).edges ≤ k.choose r := by
        rw [edges_induce, ← (mem_powersetCard.mp hK).2]; exact G.card_filter_edges_le K
      linarith [show (#(G.induce K).edges : ℝ) ≤ (k.choose r : ℝ) from Nat.cast_le.mpr hle,
        mul_nonneg hαε_nn hk_pos.le]
    · rw [zero_add]
      exact (Nat.cast_le.mpr (not_lt.mp fun hgt ↦ hKd (mem_filter.mpr ⟨hK, hgt⟩))).trans ht_le
  have hsum_le := sum_le_sum hpt
  have hif : ∑ K ∈ (univ : Finset (Fin n)).powersetCard k,
      (if K ∈ denseK then (k.choose r : ℝ) else 0) = (#denseK : ℝ) * (k.choose r : ℝ) := by
    rw [← sum_filter, show ((univ.powersetCard k).filter (· ∈ denseK)) = denseK by
      ext K; simp [denseK], sum_const, nsmul_eq_mul]
  rw [sum_add_distrib, hif, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Nat.cast_sum, G.sum_card_edges_induce_powersetCard univ hrk
    (by simp [hkn]), induce_univ, card_univ, Fintype.card_fin, Nat.cast_mul] at hsum_le
  have hGedges : (α + ε) * (n.choose r : ℝ) ≤ (#G.edges : ℝ) := by
    rw [edgeDensity_def, Fintype.card_fin, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hrk.trans hkn))] at hG; exact hG
  have hid : (n.choose r : ℝ) * ((n - r).choose (k - r) : ℝ) =
      (n.choose k : ℝ) * (k.choose r : ℝ) := by exact_mod_cast (choose_mul_identity hrk hkn).symm
  have hlow : (α + ε) * ((n.choose k : ℝ) * (k.choose r : ℝ)) ≤
      (#G.edges : ℝ) * ((n - r).choose (k - r) : ℝ) := by
    rw [← hid, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hGedges (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) hk_pos

private lemma exists_orderEmbedAux_edges_ge {r s k n : ℕ} {ε : ℝ}
    {ℱ ℐ : Finset (Σ p : ℕ, UniformHypergraph r (Fin p))} {G : UniformHypergraph r (Fin n)}
    (hε : 0 < ε) (hℐne : ℐ.Nonempty) (hsk : s ≤ k) (hkn : k ≤ n) (h2sn : 2 * s ≤ n)
    (hP_s : ∀ P ∈ ℐ, P.1 ≤ s)
    (hperm_mem : ∀ F ∈ ℱ, ∀ σ : Equiv.Perm (Fin F.1),
      (⟨F.1, F.2.mapEquiv σ⟩ : Σ p : ℕ, UniformHypergraph r (Fin p)) ∈ ℐ)
    (hdense_ge : (ε / 2) * (n.choose k : ℝ) ≤
      (#(((univ : Finset (Fin n)).powersetCard k).filter fun K ↦
        turanNumber r (ℱ : Set _) k < #(G.induce K).edges) : ℝ)) :
    ∃ P ∈ ℐ, (ε / (2 * (#ℐ : ℝ) * (k.choose P.1 : ℝ) * (2 : ℝ) ^ P.1 * (P.1.factorial : ℝ))) *
      (n : ℝ) ^ P.1 ≤ (#(orderEmbedAux P.2 G).edges : ℝ) := by
  let denseK := ((univ : Finset (Fin n)).powersetCard k).filter fun K ↦
    turanNumber r (ℱ : Set _) k < #(G.induce K).edges
  have hcover : ∀ K ∈ denseK, 1 ≤ ∑ P ∈ ℐ, #((orderEmbedAux P.2 G).induce K).edges := fun K hK ↦ by
    have hnot_free : ¬ (G.induceFinset K).IsFree (ℱ : Set _) := fun hfree ↦ by
      have h1 := card_edges_le_turanNumber_of_fintype hfree
      have h2 := (mem_filter.mp hK).2
      rw [Fintype.card_coe, (mem_powersetCard.mp (mem_filter.mp hK).1).2,
        G.card_edges_induceFinset_eq_induce K] at h1; omega
    rw [isFree_iff] at hnot_free; push Not at hnot_free
    rcases hnot_free with ⟨F, hF, hemb⟩
    rcases exists_perm_orderEmbedAux_of_embeds hemb with ⟨σ, S, hSK, hSmem⟩
    exact (Nat.succ_le_of_lt (card_pos.mpr ⟨S, mem_induce_edges_iff.mpr ⟨hSmem, hSK⟩⟩)).trans
      (single_le_sum (f := fun P : Σ p : ℕ, UniformHypergraph r (Fin p) ↦
        #((orderEmbedAux P.2 G).induce K).edges) (fun _ _ ↦ Nat.zero_le _) (hperm_mem F hF σ))
  have hsum_pigeon : #denseK ≤
      ∑ P ∈ ℐ, #(orderEmbedAux P.2 G).edges * (n - P.1).choose (k - P.1) :=
    calc #denseK = ∑ _K ∈ denseK, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ K ∈ denseK, ∑ P ∈ ℐ, #((orderEmbedAux P.2 G).induce K).edges := sum_le_sum hcover
      _ ≤ ∑ K ∈ (univ : Finset (Fin n)).powersetCard k,
            ∑ P ∈ ℐ, #((orderEmbedAux P.2 G).induce K).edges :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
      _ = ∑ P ∈ ℐ, ∑ K ∈ (univ : Finset (Fin n)).powersetCard k,
            #((orderEmbedAux P.2 G).induce K).edges := sum_comm
      _ = ∑ P ∈ ℐ, #(orderEmbedAux P.2 G).edges * (n - P.1).choose (k - P.1) :=
          sum_congr rfl fun P hP ↦ by
            simpa [induce_univ] using (orderEmbedAux P.2 G).sum_card_edges_induce_powersetCard univ
              ((hP_s P hP).trans hsk) (by simp [hkn])
  have hexP : ∃ P ∈ ℐ, (#denseK : ℝ) ≤
      (#ℐ : ℝ) * ((#(orderEmbedAux P.2 G).edges : ℝ) * ((n - P.1).choose (k - P.1) : ℝ)) := by
    by_contra! hlt
    have h1 := sum_lt_sum_of_nonempty hℐne fun P hP ↦
      (lt_div_iff₀' (Nat.cast_pos.mpr hℐne.card_pos : (0 : ℝ) < (#ℐ : ℝ))).mpr (hlt P hP)
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hℐne.card_pos.ne')] at h1
    linarith [show (#denseK : ℝ) ≤ ∑ P ∈ ℐ,
      (#(orderEmbedAux P.2 G).edges : ℝ) * ((n - P.1).choose (k - P.1) : ℝ) from
      by exact_mod_cast hsum_pigeon]
  rcases hexP with ⟨P, hP, hP_ge⟩; refine ⟨P, hP, ?_⟩
  let p : ℕ := P.1; have hpk : p ≤ k := (hP_s P hP).trans hsk
  have h2pn : 2 * p ≤ n := (Nat.mul_le_mul_left 2 (hP_s P hP)).trans h2sn
  have hn_half : (n : ℝ) / 2 ≤ ((n + 1 - p : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n + 1 - p : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n + 1 - p) by omega)
    linarith
  have hch_n : (n : ℝ) ^ p / ((2 : ℝ) ^ p * (p.factorial : ℝ)) ≤ (n.choose p : ℝ) := by
    rw [show (n : ℝ) ^ p / ((2 : ℝ) ^ p * (p.factorial : ℝ)) =
      ((n : ℝ) / 2) ^ p / (p.factorial : ℝ) by rw [div_pow]; ring]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn_half p)
      (by positivity)).trans (by simpa using (Nat.pow_le_choose p n : (_ : ℝ) ≤ _))
  have hid : (n.choose p : ℝ) * ((n - p).choose (k - p) : ℝ) =
      (n.choose k : ℝ) * (k.choose p : ℝ) := by exact_mod_cast (choose_mul_identity hpk hkn).symm
  have hstep1 : (ε / 2) * (n.choose p : ℝ) * (n.choose k : ℝ) ≤
      ((#ℐ : ℝ) * (k.choose p : ℝ) * (#(orderEmbedAux P.2 G).edges : ℝ)) * (n.choose k : ℝ) := by
    calc (ε / 2) * (n.choose p : ℝ) * (n.choose k : ℝ)
        = (n.choose p : ℝ) * ((ε / 2) * (n.choose k : ℝ)) := by ring
      _ ≤ (n.choose p : ℝ) * ((#ℐ : ℝ) * ((#(orderEmbedAux P.2 G).edges : ℝ) *
            ((n - p).choose (k - p) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdense_ge.trans hP_ge) (Nat.cast_nonneg _)
      _ = ((#ℐ : ℝ) * (k.choose p : ℝ) * (#(orderEmbedAux P.2 G).edges : ℝ)) *
            (n.choose k : ℝ) := by
          linear_combination (#ℐ : ℝ) * (#(orderEmbedAux P.2 G).edges : ℝ) * hid
  have hstep3 := (mul_le_mul_of_nonneg_left hch_n (by positivity)).trans
    (le_of_mul_le_mul_right hstep1 (by exact_mod_cast Nat.choose_pos hkn))
  have hden_pos : (0 : ℝ) < (#ℐ : ℝ) * (k.choose p : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hℐne.card_pos) (by exact_mod_cast Nat.choose_pos hpk)
  rw [show (ε / (2 * (#ℐ : ℝ) * (k.choose p : ℝ) * (2 : ℝ) ^ p * (p.factorial : ℝ))) *
      (n : ℝ) ^ p =
    ((ε / 2) * ((n : ℝ) ^ p / ((2 : ℝ) ^ p * (p.factorial : ℝ)))) /
      ((#ℐ : ℝ) * (k.choose p : ℝ)) by ring]
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

private lemma isJump_of_exists_finset_lagrangian {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hα1 : α < 1)
    (h : ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
      turanDensity r (ℱ : Set _) ≤ α ∧ ∀ F ∈ ℱ, α / (r.factorial : ℝ) < F.2.lagrangian) :
    IsJump r α := by
  classical
  rcases h with ⟨ℱ, hπ, hlam⟩
  have hα0 : 0 ≤ α := (turanDensity_nonneg r (ℱ : Set _)).trans hπ
  have hℱne : ℱ.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ by
    rw [h0, coe_empty, turanDensity_empty_eq_one] at hπ; linarith
  rcases exists_blowup_family_of_lagrangian_gt hr hα0 hℱne hlam with ⟨c, hc, hF_card, hblow⟩
  refine isJump_iff_induceFinset.mpr ⟨hα0, hα1, c, hc, fun ε hε m hrm ↦ ?_⟩
  rcases hblow m hrm with ⟨T, hT, hTB⟩
  let s : ℕ := ℱ.sup Sigma.fst
  have hrs : r ≤ s := let ⟨F₀, hF₀⟩ := hℱne
    (hF_card F₀ hF₀).trans (Finset.le_sup (f := Sigma.fst) hF₀)
  rcases (((tendsto_turanNumber_div_choose_turanDensity r (ℱ : Set _)).eventually
    (Iio_mem_nhds (by linarith : turanDensity r (ℱ : Set _) < α + ε / 2))).and
    (eventually_ge_atTop s)).exists with ⟨k, hk_lt, hsk⟩
  let ℐ : Finset (Σ p : ℕ, UniformHypergraph r (Fin p)) :=
    ℱ.biUnion fun F ↦ (univ : Finset (Equiv.Perm (Fin F.1))).image fun σ ↦ ⟨F.1, F.2.mapEquiv σ⟩
  have hℐne : ℐ.Nonempty := let ⟨F₀, hF₀⟩ := hℱne
    ⟨⟨F₀.1, F₀.2.mapEquiv (Equiv.refl _)⟩,
      mem_biUnion.mpr ⟨F₀, hF₀, mem_image_of_mem _ (mem_univ _)⟩⟩
  let η : (Σ p : ℕ, UniformHypergraph r (Fin p)) → ℝ := fun P ↦
    ε / (2 * (#ℐ : ℝ) * (k.choose P.1 : ℝ) * (2 : ℝ) ^ P.1 * (P.1.factorial : ℝ))
  have hP_bounds : ∀ P ∈ ℐ, r ≤ P.1 ∧ P.1 ≤ s ∧ 0 < η P := fun P hP ↦ by
    rcases mem_biUnion.mp hP with ⟨F, hF, himg⟩; rcases mem_image.mp himg with ⟨σ, _, rfl⟩
    have hps : F.1 ≤ s := Finset.le_sup (f := Sigma.fst) hF
    have hch : (0 : ℝ) < (k.choose F.1 : ℝ) := by exact_mod_cast Nat.choose_pos (hps.trans hsk)
    have hℐpos : (0 : ℝ) < (#ℐ : ℝ) := Nat.cast_pos.mpr hℐne.card_pos
    exact ⟨hF_card F hF, hps, by dsimp [η]; positivity⟩
  have hexN : ∀ P : ↥ℐ, ∃ N_P : ℕ, ∀ n ≥ N_P, ∀ H : UniformHypergraph P.val.1 (Fin n),
      η P.val * (n : ℝ) ^ P.val.1 ≤ (#H.edges : ℝ) → H.HasCompleteMultipartite (P.val.1 * T) :=
          fun P ↦ by
    rcases hP_bounds P.val P.property with ⟨hrp, _, hηP⟩
    rcases exists_hasCompleteMultipartite_of_edges_ge.{0} (p := P.val.1) (t := P.val.1 * T)
      (by omega) (Nat.mul_pos (by omega) hT) hηP with ⟨N_P, hN_P⟩
    exact ⟨N_P, fun n hn H hH ↦ hN_P H (by simpa using hn) (by simpa using hH)⟩
  refine ⟨max (max k (2 * s)) (univ.sup fun P : ↥ℐ ↦ (hexN P).choose), fun n hn G hG ↦ ?_⟩
  have hkn : k ≤ n := ((le_max_left k (2 * s)).trans (le_max_left _ _)).trans hn
  have h2sn : 2 * s ≤ n := ((le_max_right k (2 * s)).trans (le_max_left _ _)).trans hn
  rcases exists_orderEmbedAux_edges_ge hε hℐne hsk hkn h2sn (fun P hP ↦ (hP_bounds P hP).2.1)
    (fun F hF σ ↦ mem_biUnion.mpr ⟨F, hF, mem_image_of_mem _ (mem_univ σ)⟩)
    (denseSubsets_card_ge (hrs.trans hsk) hkn (Set.mem_Iio.mp hk_lt).le hG) with
    ⟨P, hP, hp_dense⟩
  have hn_NP : (hexN ⟨P, hP⟩).choose ≤ n :=
    (Finset.le_sup (f := fun Q : ↥ℐ ↦ (hexN Q).choose) (mem_univ ⟨P, hP⟩)).trans
      ((le_max_right _ _).trans hn)
  have hP_emb : (P.2.uniformBlowup T).Embeds G :=
    uniformBlowup_embeds_of_hasCompleteMultipartite_orderEmbedAux
      (by have := (hP_bounds P hP).1; omega) hT
      ((hexN ⟨P, hP⟩).choose_spec n hn_NP (orderEmbedAux P.2 G) hp_dense)
  rcases mem_biUnion.mp hP with ⟨F, hF, himg⟩; rcases mem_image.mp himg with ⟨σ, _, hPF⟩
  have hF_emb : (F.2.uniformBlowup T).Embeds G := embeds_trans_local
    (uniformBlowup_embeds_mapEquiv σ F.2 T) (by subst hPF; exact hP_emb)
  rcases hTB F hF with ⟨W, _, B, hmW, hBF, hBdens⟩
  exact exists_induceFinset_edgeDensity_ge_of_embeds hrm hmW (embeds_trans_local hBF hF_emb) hBdens

/-- **Frankl–Rödl spectral-gap characterization of jumps** (1984): for `2 ≤ r` and `α ∈ [0, 1)`,
`IsJump r α` holds if and only if `turanSpectrumInf r` is disjoint from `(α, α + c)` for some
`c > 0`. -/
theorem isJump_iff_disjoint_turanSpectrumInf {r : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsJump r α ↔ ∃ c > 0, Disjoint (turanSpectrumInf r) (Set.Ioo α (α + c)) :=
  ⟨isJump_imp_disjoint_turanSpectrumInf, fun h ↦
    isJump_of_exists_finset_lagrangian hr hα1
      (exists_finset_lagrangian_of_disjoint_turanSpectrumInf hr hα0 h)⟩

/-- **Frankl–Rödl Lagrangian characterization of jumps** (1984): for `2 ≤ r` and `α < 1`,
`IsJump r α` holds if and only if there exists a finite forbidden family `ℱ` with
`turanDensity r ℱ ≤ α` such that every member `F ∈ ℱ` satisfies `α / r! < F.2.lagrangian`. -/
theorem isJump_iff_exists_finset_lagrangian {r : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hα1 : α < 1) :
    IsJump r α ↔
      ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
        turanDensity r (ℱ : Set _) ≤ α ∧
          ∀ F ∈ ℱ, α / (r.factorial : ℝ) < F.2.lagrangian :=
  ⟨fun h ↦ exists_finset_lagrangian_of_disjoint_turanSpectrumInf hr h.nonneg
    (isJump_imp_disjoint_turanSpectrumInf h), isJump_of_exists_finset_lagrangian hr hα1⟩

/-- **Frankl–Rödl Lagrangian characterization of non-jumps** (1984): for `2 ≤ r` and `α ∈ [0, 1)`,
`IsNonJump r α` holds if and only if every finite family `ℱ` with `turanDensity r ℱ ≤ α` contains
some member `F ∈ ℱ` satisfying `F.2.lagrangian ≤ α / r!`. -/
theorem isNonJump_iff_forall_finset_lagrangian {r : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsNonJump r α ↔
      ∀ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
        turanDensity r (ℱ : Set _) ≤ α →
          ∃ F ∈ ℱ, F.2.lagrangian ≤ α / (r.factorial : ℝ) := by
  rw [isNonJump_iff, isJump_iff_exists_finset_lagrangian hr hα1]
  push Not; exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hα0, hα1, h⟩⟩

end FranklRodl

/-! ### 3. Erdős's `[0, r! / r^r)` jump theorem and benchmarks -/

section ErdosRange

private lemma complete_self_embeds_of_mem_edges {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) :
    (complete r (Fin r)).Embeds H := by
  let ψ : Fin r ≃ ↥e := (Fintype.equivFinOfCardEq (by simp [H.edge_card e he])).symm
  refine embeds_iff.mpr ⟨Subtype.val ∘ ψ, isEmbed_iff.mpr
    ⟨Subtype.val_injective.comp ψ.injective, isHom_iff.mpr fun f hf ↦ ?_⟩⟩
  have hfu : f = univ := eq_of_subset_of_card_le (subset_univ f)
    (by simp [(complete r (Fin r)).edge_card f hf])
  have himg : (univ : Finset (Fin r)).image (Subtype.val ∘ ψ) = e := by
    ext v; simp only [mem_image, mem_univ, true_and, comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (ψ i).property, fun hv ↦ ⟨ψ.symm ⟨v, hv⟩, by simp⟩⟩
  rwa [hfu, himg]

private lemma orderEmbedAux_complete_self_eq {r n : ℕ} (G : UniformHypergraph r (Fin n)) :
    orderEmbedAux (complete r (Fin r)) G = G := by
  ext S; rw [mem_edges_orderEmbedAux_iff]; refine ⟨fun ⟨_, f, hfS, hf⟩ ↦ ?_, fun hS ↦ ?_⟩
  · have hmem : univ ∈ (complete r (Fin r)).edges := by simp [mem_edges_complete]
    simpa [hfS] using (isHom_iff.mp (isEmbed_iff.mp hf).2) univ hmem
  · have hScard : #S = r := G.edge_card S hS
    let f : Fin r ↪o Fin n := S.orderEmbOfFin hScard
    have hfS : univ.image f = S := by simp [f]
    refine ⟨hScard, f, hfS, isEmbed_iff.mpr ⟨f.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    have heu : e = univ := eq_of_subset_of_card_le (subset_univ e)
      (by simp [(complete r (Fin r)).edge_card e he])
    rwa [heu, hfS]

/-- **Erdős's `[0, r! / r^r)` jump theorem** (1964): for every integer `2 ≤ r`, every
`α ∈ [0, r! / r^r)` is a jump for `r`. -/
theorem isJump_of_lt_factorial_div_pow {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hα0 : 0 ≤ α)
    (hα : α < (r.factorial : ℝ) / (r : ℝ) ^ r) : IsJump r α := by
  have hr1 : 1 ≤ r := by omega
  have hlt1 : (r.factorial : ℝ) / (r : ℝ) ^ r < 1 := by
    have h := (complete r (Fin r)).factorial_mul_lagrangian_lt_one hr
    rw [lagrangian_complete_self hr1] at h
    linarith [show (r.factorial : ℝ) * (1 / (r : ℝ) ^ r) = (r.factorial : ℝ) / (r : ℝ) ^ r by ring]
  refine (isJump_iff_exists_finset_lagrangian hr (hα.trans hlt1)).mpr
    ⟨{⟨r, complete r (Fin r)⟩}, ?_, fun F hF ↦ ?_⟩
  · have hturan_zero (n : ℕ) : turanNumber r ({⟨r, complete r (Fin r)⟩} : Set _) n = 0 := by
      rw [turanNumber_def]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ Nat.le_zero.mpr ?_)
      by_contra hne; rcases card_ne_zero.mp hne with ⟨e, he⟩
      exact (isFree_iff.mp (mem_freeHypergraphs_iff.mp hH)) ⟨r, complete r (Fin r)⟩
        (Set.mem_singleton _) (complete_self_embeds_of_mem_edges he)
    have hπ0 : turanDensity r ({⟨r, complete r (Fin r)⟩} : Set _) = 0 :=
      tendsto_nhds_unique (tendsto_turanNumber_div_choose_turanDensity r _) (by simp [hturan_zero])
    simpa [hπ0] using hα0
  · rw [mem_singleton.mp hF, lagrangian_complete_self hr1,
      div_lt_iff₀ (by positivity : (0 : ℝ) < r.factorial)]
    linarith [show (1 / (r : ℝ) ^ r) * (r.factorial : ℝ) = (r.factorial : ℝ) / (r : ℝ) ^ r by ring]

/-- Zero is a jump for every uniformity `2 ≤ r`. -/
theorem isJump_zero {r : ℕ} (hr : 2 ≤ r) : IsJump r 0 :=
  isJump_of_lt_factorial_div_pow hr le_rfl (by positivity)

/-- **Erdős's `(0, r! / r^r)` spectral gap** (1964): for every `2 ≤ r`, the unrestricted Turán
density spectrum `turanSpectrumInf r` has empty intersection with `(0, r! / r^r)`. -/
theorem disjoint_turanSpectrumInf_Ioo_factorial_div_pow {r : ℕ} (hr : 2 ≤ r) :
    Disjoint (turanSpectrumInf r) (Set.Ioo 0 ((r.factorial : ℝ) / (r : ℝ) ^ r)) := by
  refine Set.disjoint_left.mpr fun β hβ hIoo ↦ ?_
  rcases mem_turanSpectrumInf_iff.mp hβ with ⟨ℱ, rfl⟩
  rcases Set.mem_Ioo.mp hIoo with ⟨hβ0, hβlt⟩
  let η : ℝ := turanDensity r ℱ / (2 * (r.factorial : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  have ht_edges : ∀ t ≥ 1, t ^ r ≤ turanNumber r ℱ (r * t) := fun t ht ↦ by
    rcases exists_hasCompleteMultipartite_of_edges_ge.{0} (p := r) (t := r * t)
      (by omega) (Nat.mul_pos (by omega) ht) hη with ⟨N₀, hN₀⟩
    rcases (((tendsto_factorial_mul_turanNumber_div_pow_turanDensity r ℱ).eventually
      (Ioi_mem_nhds (half_lt_self hβ0))).and
      (eventually_ge_atTop (max N₀ 1))).exists with ⟨n, hn_gt, hn_ge⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ r := by
      have : 1 ≤ n := (le_max_right N₀ 1).trans hn_ge; positivity
    have htn_ge : η * (n : ℝ) ^ r ≤ (turanNumber r ℱ n : ℝ) := by
      have hgt : turanDensity r ℱ / 2 <
          (r.factorial : ℝ) * (turanNumber r ℱ n : ℝ) / (n : ℝ) ^ r := hn_gt
      rw [lt_div_iff₀ hn_pos] at hgt
      rw [show η * (n : ℝ) ^ r = (turanDensity r ℱ / 2 * (n : ℝ) ^ r) / (r.factorial : ℝ) by
        dsimp [η]; ring]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mpr (by linarith)
    have htpos : 0 < turanNumber r ℱ n := by
      by_contra! h0; rw [Nat.le_zero.mp h0, Nat.cast_zero] at htn_ge
      linarith [mul_pos hη hn_pos]
    rcases exists_isFree_card_edges_eq_turanNumber (isFree_empty_of_turanNumber_pos htpos) with
      ⟨G, hGfree, hGedges⟩
    have hmp : (orderEmbedAux (complete r (Fin r)) G).HasCompleteMultipartite (r * t) := by
      rw [orderEmbedAux_complete_self_eq]
      exact hN₀ G (by simpa using (le_max_left N₀ 1).trans hn_ge) (by simpa [hGedges] using htn_ge)
    have hKfree : ((complete r (Fin r)).uniformBlowup t).IsFree ℱ :=
      isFree_of_embeds_local hGfree
        (uniformBlowup_embeds_of_hasCompleteMultipartite_orderEmbedAux (by omega) ht hmp)
    have hcard_E : #((complete r (Fin r)).uniformBlowup t).edges = t ^ r := by
      rw [card_edges_uniformBlowup, card_edges_complete, Fintype.card_fin, Nat.choose_self, one_mul]
    simpa [hcard_E] using card_edges_le_turanNumber_of_fintype hKfree
  have hmul_top : Tendsto (fun t : ℕ ↦ r * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun t ht ↦ le_trans ht (Nat.le_mul_of_pos_left t (by omega))⟩
  have hlim := (tendsto_factorial_mul_turanNumber_div_pow_turanDensity r ℱ).comp hmul_top
  have hge : ∀ᶠ t : ℕ in atTop, (r.factorial : ℝ) / (r : ℝ) ^ r ≤
      (r.factorial : ℝ) * (turanNumber r ℱ (r * t) : ℝ) / ((r * t : ℕ) : ℝ) ^ r := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (t : ℝ) ^ r ≠ 0 := pow_ne_zero r (by positivity)
    calc (r.factorial : ℝ) / (r : ℝ) ^ r
        = (r.factorial : ℝ) * ((t : ℝ) ^ r) / (((r : ℝ) * (t : ℝ)) ^ r) := by
            rw [mul_pow]; field_simp [ht_pos]
      _ ≤ (r.factorial : ℝ) * (turanNumber r ℱ (r * t) : ℝ) / ((r * t : ℕ) : ℝ) ^ r := by
            rw [Nat.cast_mul]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast ht_edges t ht) (by positivity))
              (by positivity)
  linarith [ge_of_tendsto hlim hge]

/-- Uniformity-`3` benchmark: every `α ∈ [0, 2 / 9)` is a jump for `3`-uniform hypergraphs. -/
theorem isJump_three_of_lt_two_ninths {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 / 9) : IsJump 3 α :=
  isJump_of_lt_factorial_div_pow (by omega) hα0 (by convert hα using 1; norm_num [Nat.factorial])

/-- Uniformity-`3` spectral gap: `turanSpectrumInf 3` is disjoint from `(0, 2 / 9)`. -/
theorem disjoint_turanSpectrumInf_three_Ioo_two_ninths :
    Disjoint (turanSpectrumInf 3) (Set.Ioo 0 (2 / 9)) := by
  convert disjoint_turanSpectrumInf_Ioo_factorial_div_pow (r := 3) (by omega) using 2
  norm_num [Nat.factorial]

end ErdosRange

end TauCeti.UniformHypergraph
