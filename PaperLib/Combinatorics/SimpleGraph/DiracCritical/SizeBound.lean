module

public import PaperLib.Combinatorics.SmallUnitDistance.MoserSpindle
public import PaperLib.Combinatorics.SimpleGraph.DiracCritical.LeafBlock

import PaperLib.Combinatorics.SimpleGraph.DiracCritical.LeafClique
import PaperLib.Combinatorics.SimpleGraph.DiracCritical.MergeDelete
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Dirac's Edge-Density Theorem for Vertex-Critical Graphs

This module proves Dirac's theorem (1957) on the minimum number of edges in non-complete finite
`r`-vertex-critical simple graphs with `r ≥ 4`, together with `[Nontrivial]` sharpness witnesses.

## Main declarations

- `SimpleGraph.IsVertexCritical.add_sub_three_le_two_mul_card_edgeFinset`: Dirac's theorem (1957),
  proving `(r - 1) * |V| + (r - 3) ≤ 2 * |E(G)|` for every non-complete finite `r`-vertex-critical
  graph with `r ≥ 4`.
- `SimpleGraph.moserSpindle_isVertexCritical_and_dirac_eq`:
  `7`-vertex Moser spindle witness attaining equality in Dirac's theorem for `r = 4`.
- `SimpleGraph.cycleGraph_five_isVertexCritical_sharpness`: `C₅` witness at `r = 3`.
-/

public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph

section DiracCases

private lemma card_add_two_le_of_insert_insert_subset {α : Type*} [DecidableEq α]
    {x y : α} {S N : Finset α} (hxy : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S)
    (hsub : insert x (insert y S) ⊆ N) : S.card + 2 ≤ N.card := by
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxS]), Finset.card_insert_of_notMem hyS] at h1
  omega

private lemma card_add_card_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {B A K : Finset V}
    (hdisj : Disjoint K B) (hAK : A ⊆ K)
    (hB : ∀ b ∈ B, G.Adj v b) (hA : ∀ a ∈ A, G.Adj v a) :
    B.card + A.card ≤ G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint (hdisj.mono_left hAK).symm]
  exact Finset.card_le_card (Finset.union_subset
    (fun b hb ↦ (mem_neighborFinset G v b).mpr (hB b hb))
    (fun a ha ↦ (mem_neighborFinset G v a).mpr (hA a ha)))

private lemma card_add_card_add_le_degree {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {A K B : Finset V}
    {C : Finset α} {f : V → α} (hAK : A ⊆ K) (hdisj : Disjoint B K)
    (hA : ∀ a ∈ A, G.Adj v a) (hB : ∀ b ∈ B, G.Adj v b)
    (hwit : ∀ β ∈ C, ∃ z ∈ G.neighborFinset v \ K, f z = β) :
    A.card + B.card + (C \ B.image f).card ≤ G.degree v := by
  let E : Finset V := (G.neighborFinset v \ K) \ B
  have hsub : C \ B.image f ⊆ E.image f := fun β hβ ↦ by
    obtain ⟨hβC, hβB⟩ := Finset.mem_sdiff.mp hβ
    obtain ⟨z, hz, rfl⟩ := hwit β hβC
    exact Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr
      ⟨hz, fun hzB ↦ hβB (Finset.mem_image_of_mem f hzB)⟩)
  have hC_le : (C \ B.image f).card ≤ E.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hAB : Disjoint A B := (hdisj.mono_right hAK).symm
  have hABE : Disjoint (A ∪ B) E := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_sdiff.mono hAK Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  have hsubN : A ∪ B ∪ E ⊆ G.neighborFinset v := Finset.union_subset
    (Finset.union_subset (fun a ha ↦ (mem_neighborFinset G v a).mpr (hA a ha))
      (fun b hb ↦ (mem_neighborFinset G v b).mpr (hB b hb)))
    (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hcard := Finset.card_le_card hsubN
  rw [Finset.card_union_of_disjoint hABE, Finset.card_union_of_disjoint hAB,
    card_neighborFinset_eq_degree] at hcard
  omega

private lemma card_add_card_le_sdiff_sdiff {α : Type*} [DecidableEq α]
    {C₁ C₂ C₁₂ S : Finset α} (hdisj : Disjoint C₁ C₂) :
    C₁.card + C₂.card ≤ (C₂ \ S).card + ((C₁ \ C₁₂) \ S).card + S.card + C₁₂.card := by
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : C₁ ∪ C₂ ⊆ (C₂ \ S) ∪ ((C₁ \ C₁₂) \ S) ∪ S ∪ C₁₂ := fun c hc ↦ by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hc ⊢; tauto
  have hle := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((C₂ \ S) ∪ ((C₁ \ C₁₂) \ S) ∪ S) C₁₂
  have h2 := Finset.card_union_le ((C₂ \ S) ∪ ((C₁ \ C₁₂) \ S)) S
  have h3 := Finset.card_union_le (C₂ \ S) ((C₁ \ C₁₂) \ S)
  omega

private lemma common_nbrs_subset_clique_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {K' : Finset V}
    (hK'cl : G.IsClique (K' : Set V)) (hK'card : K'.card = m)
    {x y : V} (hxy : x ≠ y) (hxK' : x ∉ K') (hyK' : y ∉ K') :
    let K'_S : Finset V := K'.filter fun w ↦ G.degree w = m
    let K'_12 : Finset V := (K'.filter fun w ↦ G.Adj x w).filter fun w ↦ G.Adj y w
    K'_12 ⊆ K' \ K'_S := by
  intro K'_S K'_12 w hw
  obtain ⟨hw1, hyw⟩ := Finset.mem_filter.mp hw
  obtain ⟨hwK', hxw⟩ := Finset.mem_filter.mp hw1
  refine Finset.mem_sdiff.mpr ⟨hwK', fun hwS ↦ ?_⟩
  have hsub_nbr : insert x (insert y (K'.erase w)) ⊆ G.neighborFinset w := by
    intro z hz
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact hxw.symm
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact hyw.symm
      · exact hK'cl hwK' (Finset.mem_of_mem_erase hz2) (Finset.ne_of_mem_erase hz2).symm
  have hle := card_add_two_le_of_insert_insert_subset hxy
    (fun h ↦ hxK' (Finset.mem_of_mem_erase h)) (fun h ↦ hyK' (Finset.mem_of_mem_erase h)) hsub_nbr
  rw [Finset.card_erase_of_mem hwK', hK'card, card_neighborFinset_eq_degree,
    (Finset.mem_filter.mp hwS).right] at hle
  have hpos : 1 ≤ m := hK'card ▸ Finset.card_pos.mpr ⟨w, hwK'⟩
  omega

private lemma exists_adj_color_of_pair_recolor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hnc : ¬ G.Colorable m)
    {K' K'_S : Finset V} (hK'cl : G.IsClique (K' : Set V)) (hK'card : K'.card = m)
    (hsub : K'_S ⊆ K') (hdegS : ∀ w ∈ K'_S, G.degree w = m)
    {x y w₁ : V} (hxy : x ≠ y) (hxK' : x ∉ K') (hyK' : y ∉ K')
    (hw₁S : w₁ ∈ K'_S) (hxw₁ : G.Adj x w₁)
    (hcov : ∀ w ∈ K', G.Adj x w ∨ G.Adj y w) (hy_wit : ∃ w ∈ K'_S, G.Adj y w)
    (ψ : (G.induce ({w₁}ᶜ : Set V)).Coloring (Fin m))
    (hxne : x ≠ w₁) (hyne : y ≠ w₁) (hcol_xy : ψ ⟨x, hxne⟩ = ψ ⟨y, hyne⟩)
    {z₀ : V} (hz₀ : z₀ = x ∨ z₀ = y) {δ : Fin m} (hδα : δ ≠ ψ ⟨x, hxne⟩) :
    ∃ z : ({w₁}ᶜ : Set V), G.Adj z₀ z.val ∧ ψ z = δ := by
  classical
  let ψ'fun : ({w₁}ᶜ : Set V) → Fin m := fun z ↦ if z.val = z₀ then δ else ψ z
  have hnot_valid : ¬ ∀ {a b : ({w₁}ᶜ : Set V)},
      (G.induce ({w₁}ᶜ : Set V)).Adj a b → ψ'fun a ≠ ψ'fun b := fun hval ↦ by
    let ψ' : (G.induce ({w₁}ᶜ : Set V)).Coloring (Fin m) := Coloring.mk ψ'fun hval
    have hcab : ψ' ⟨x, hxne⟩ ≠ ψ' ⟨y, hyne⟩ := by
      change ψ'fun ⟨x, hxne⟩ ≠ ψ'fun ⟨y, hyne⟩
      rcases hz₀ with rfl | rfl
      · simpa only [ψ'fun, ↓reduceIte, hxy.symm] using hcol_xy ▸ hδα
      · simpa only [ψ'fun, hxy, ↓reduceIte] using hδα.symm
    exact hnc (colorable_of_clique_covered_by_pair (r := m + 1) hK'cl hK'card hsub hdegS
      hxy hxK' hyK' hw₁S hxw₁ ψ' hcab (fun w hw ↦ hcov w (hsub hw)) hy_wit)
  push Not at hnot_valid
  obtain ⟨a, b, hab, heq⟩ := hnot_valid
  by_cases ha : a.val = z₀ <;> by_cases hb : b.val = z₀ <;>
    simp only [ψ'fun, ha, hb, ↓reduceIte] at heq
  · exact False.elim (hab.ne (Subtype.ext (ha.trans hb.symm)))
  · exact ⟨b, ha ▸ hab, heq.symm⟩
  · exact ⟨a, hb ▸ hab.symm, heq⟩
  · exact False.elim (ψ.valid hab heq)

private lemma dirac_case3c {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsVertexCritical r) (hr : 4 ≤ r)
    {B₀ uB : Finset V} {x y : V} (d : IsLeafCliqueReduction G r B₀ uB x y)
    {K' : Finset V} (hK'cl : G.IsClique (K' : Set V)) (hK'card : K'.card = r - 1)
    (hxK' : x ∉ K') (hyK' : y ∉ K') (hdisj_K'B : Disjoint K' B₀)
    (hK'cov : ∀ w ∈ K', G.Adj x w ∨ G.Adj y w)
    (hw₁_ex : ∃ w₁ ∈ K', G.degree w₁ = r - 1 ∧ G.Adj x w₁ ∧ ¬ G.Adj y w₁)
    (hw₂_ex : ∃ w₂ ∈ K', G.degree w₂ = r - 1 ∧ G.Adj y w₂) :
    let degEx : V → ℕ := fun v ↦ G.degree v - (r - 1)
    let K'_S : Finset V := K'.filter fun w ↦ G.degree w = r - 1
    let U_sub : Finset V := (uB.erase x).erase y
    r - 3 ≤ degEx x + degEx y + U_sub.card + (K' \ K'_S).card := by
  classical
  intro degEx K'_S U_sub
  obtain ⟨w₁, hw₁K', hdeg_w₁, hxw₁, hnyw₁⟩ := hw₁_ex
  obtain ⟨w₂, hw₂K', hdeg_w₂, hyw₂⟩ := hw₂_ex
  have hw₁S : w₁ ∈ K'_S := Finset.mem_filter.mpr ⟨hw₁K', hdeg_w₁⟩
  have hw₂S : w₂ ∈ K'_S := Finset.mem_filter.mpr ⟨hw₂K', hdeg_w₂⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hK'card hdeg_w₁ hdeg_w₂ degEx K'_S ⊢
  obtain ⟨hnc, hdel⟩ := isVertexCritical_succ_iff_colorable.mp hG
  obtain ⟨ψ⟩ := hdel w₁
  have hxne : x ≠ w₁ := fun h ↦ hxK' (h ▸ hw₁K')
  have hyne : y ≠ w₁ := fun h ↦ hyK' (h ▸ hw₁K')
  have hsubKS : K'_S ⊆ K' := fun _ h ↦ (Finset.mem_filter.mp h).1
  have hdegKS : ∀ w ∈ K'_S, G.degree w = m := fun w hw ↦ (Finset.mem_filter.mp hw).2
  have hcol_xy : ψ ⟨x, hxne⟩ = ψ ⟨y, hyne⟩ := by
    by_contra hcab
    exact hnc (colorable_of_clique_covered_by_pair (r := m + 1) hK'cl hK'card
      hsubKS hdegKS d.ne hxK' hyK' hw₁S hxw₁ ψ hcab
      (fun w hw ↦ hK'cov w (hsubKS hw)) ⟨w₂, hw₂S, hyw₂⟩)
  let α : Fin m := ψ ⟨x, hxne⟩
  let f : V → Fin m := fun v ↦ if hv : v ≠ w₁ then ψ ⟨v, hv⟩ else ⟨0, by omega⟩
  have hf_eq : ∀ (v : V) (hv : v ≠ w₁), f v = ψ ⟨v, hv⟩ :=
    fun v hv ↦ by dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hf_inj : Set.InjOn f ((K'.erase w₁ : Finset V) : Set V) := fun u hu v hv heq ↦ by
    by_contra huv
    obtain ⟨hu_ne, huK'⟩ := Finset.mem_erase.mp hu
    obtain ⟨hv_ne, hvK'⟩ := Finset.mem_erase.mp hv
    rw [hf_eq u hu_ne, hf_eq v hv_ne] at heq
    exact ψ.valid (show (G.induce ({w₁}ᶜ : Set V)).Adj ⟨u, hu_ne⟩ ⟨v, hv_ne⟩ from
      hK'cl huK' hvK' huv) heq
  let K'_1 : Finset V := K'.filter fun w ↦ G.Adj x w
  let K'_2 : Finset V := (K' \ K'_1).filter fun w ↦ G.Adj y w
  let K'_12 : Finset V := K'_1.filter fun w ↦ G.Adj y w
  have hw₁_1 : w₁ ∈ K'_1 := Finset.mem_filter.mpr ⟨hw₁K', hxw₁⟩
  have hK'1_sub : K'_1.erase w₁ ⊆ K'.erase w₁ :=
    Finset.erase_subset_erase w₁ (Finset.filter_subset _ _)
  have hK'2_sub : K'_2 ⊆ K'.erase w₁ := fun w hw ↦ by
    obtain ⟨hwK', hnw1⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).left
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnw1 (h ▸ hw₁_1), hwK'⟩
  have hK'12_sub : K'_12 ⊆ K'_1.erase w₁ := fun w hw ↦ by
    obtain ⟨hw1, hyw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnyw₁ (h ▸ hyw), hw1⟩
  have hdisj_12_part : Disjoint (K'_1.erase w₁) K'_2 :=
    Finset.disjoint_sdiff.mono (Finset.erase_subset _ _) (Finset.filter_subset _ _)
  have hunion_12_part : K'_1.erase w₁ ∪ K'_2 = K'.erase w₁ := by
    ext w
    simp only [K'_1, K'_2, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff]
    have hcov := hK'cov w; grind
  let C₁ : Finset (Fin m) := (K'_1.erase w₁).image f
  let C₂ : Finset (Fin m) := K'_2.image f
  let C₁₂ : Finset (Fin m) := K'_12.image f
  have hdisj_C : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun _ hc1 hc2 ↦ by
    rcases Finset.mem_image.mp hc1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨v, hv, heq⟩
    exact Finset.disjoint_left.mp hdisj_12_part hu ((hf_inj (hK'2_sub hv) (hK'1_sub hu) heq) ▸ hv)
  have hunion_C : C₁ ∪ C₂ = Finset.univ.erase α := by
    have himg_er : (K'.erase w₁).image f = Finset.univ.erase α := by
      refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_
      · rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
        obtain ⟨hw_ne, hwK'⟩ := Finset.mem_erase.mp hw
        refine Finset.mem_erase.mpr ⟨fun hca ↦ ?_, Finset.mem_univ _⟩
        rw [hf_eq w hw_ne] at hca
        rcases hK'cov w hwK' with hxw | hyw
        · exact ψ.valid (show (G.induce ({w₁}ᶜ : Set V)).Adj ⟨x, hxne⟩ ⟨w, hw_ne⟩ from hxw)
            hca.symm
        · exact ψ.valid (show (G.induce ({w₁}ᶜ : Set V)).Adj ⟨y, hyne⟩ ⟨w, hw_ne⟩ from hyw)
            (hcol_xy.symm.trans hca.symm)
      · rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem hw₁K', hK'card,
          Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin]
    rw [← Finset.image_union, hunion_12_part, himg_er]
  have hC₁_card : C₁.card + 1 = K'_1.card := by
    rw [Finset.card_image_of_injOn (hf_inj.mono hK'1_sub), Finset.card_erase_add_one hw₁_1]
  have hC₂_card : C₂.card = K'_2.card := Finset.card_image_of_injOn (hf_inj.mono hK'2_sub)
  have hC₁₂_card : C₁₂.card = K'_12.card :=
    Finset.card_image_of_injOn (hf_inj.mono (hK'12_sub.trans hK'1_sub))
  have hC_sum : C₁.card + C₂.card = m - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_C, hunion_C,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hrecol : ∀ {z₀ : V}, z₀ = x ∨ z₀ = y → ∀ {δ : Fin m}, δ ≠ α →
      ∃ z : ({w₁}ᶜ : Set V), G.Adj z₀ z.val ∧ ψ z = δ := fun {_} hz₀ {_} hδα ↦
    exists_adj_color_of_pair_recolor hnc hK'cl hK'card hsubKS hdegKS
      d.ne hxK' hyK' hw₁S hxw₁ hK'cov ⟨w₂, hw₂S, hyw₂⟩ ψ hxne hyne hcol_xy hz₀ hδα
  have hx_wit : ∀ β ∈ C₂, ∃ z ∈ G.neighborFinset x \ K', f z = β := fun β hβ ↦ by
    obtain ⟨z, hxz, hzβ⟩ := hrecol (Or.inl rfl)
      (Finset.mem_erase.mp (hunion_C ▸ Finset.mem_union_right C₁ hβ)).left
    have hz_eq : f z.val = β := (hf_eq z.val z.property).trans hzβ
    refine ⟨z.val, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x z.val).mpr hxz, fun hzK' ↦ ?_⟩,
      hz_eq⟩
    rcases Finset.mem_image.mp hβ with ⟨u, hu2, rfl⟩
    have hz2 : z.val ∈ K'_2 :=
      (hf_inj (hK'2_sub hu2) (Finset.mem_erase.mpr ⟨z.property, hzK'⟩) hz_eq.symm) ▸ hu2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz2).left).right
      (Finset.mem_filter.mpr ⟨hzK', hxz⟩)
  have hy_wit : ∀ γ ∈ C₁ \ C₁₂, ∃ z ∈ G.neighborFinset y \ K', f z = γ := fun γ hγ ↦ by
    obtain ⟨hγC₁, hγ12⟩ := Finset.mem_sdiff.mp hγ
    obtain ⟨z, hyz, hzγ⟩ := hrecol (Or.inr rfl)
      (Finset.mem_erase.mp (hunion_C ▸ Finset.mem_union_left C₂ hγC₁)).left
    have hz_eq : f z.val = γ := (hf_eq z.val z.property).trans hzγ
    refine ⟨z.val, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G y z.val).mpr hyz, fun hzK' ↦ ?_⟩,
      hz_eq⟩
    rcases Finset.mem_image.mp hγC₁ with ⟨u, hu1, rfl⟩
    have hz1 : z.val ∈ K'_1 := Finset.mem_of_mem_erase
      ((hf_inj (hK'1_sub hu1) (Finset.mem_erase.mpr ⟨z.property, hzK'⟩) hz_eq.symm) ▸ hu1)
    exact hγ12 (hz_eq ▸ Finset.mem_image.mpr ⟨z.val, Finset.mem_filter.mpr ⟨hz1, hyz⟩, rfl⟩)
  have hK'12_sub_diff : K'_12 ⊆ K' \ K'_S :=
    common_nbrs_subset_clique_sdiff hK'cl hK'card d.ne hxK' hyK'
  have hBU : B₀.card + uB.card = m := by simpa using d.card_add_card_eq
  have hBext_ex : ∃ B_ext : Finset V,
      B_ext.card + U_sub.card = m - 1 ∧ Disjoint B_ext K' ∧
      (∀ b ∈ B_ext, G.Adj x b ∧ G.Adj y b) := by
    rcases d.mem_or_exists_common_vertex with ⟨hxU, hyU⟩ |
        ⟨c, hcB, _, hxU, hyU, hcx, hcy, hdeg_c, hB₀c⟩
    · refine ⟨B₀, ?_, hdisj_K'B.symm, fun b hb ↦ ⟨(d.adj_clique_fst b hb).symm,
        (d.adj_clique_snd b hb).symm⟩⟩
      have hU1 : U_sub.card + 1 = uB.card := by
        dsimp only [U_sub]; rw [Finset.erase_eq_of_notMem hxU, Finset.card_erase_add_one hyU]
      omega
    · refine ⟨insert c B₀, ?_, Finset.disjoint_insert_left.mpr ⟨fun hcK' ↦ ?_, hdisj_K'B.symm⟩,
        fun b hb ↦ (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ ⟨hcx.symm, hcy.symm⟩)
          fun hbB ↦ ⟨(d.adj_clique_fst b hbB).symm, (d.adj_clique_snd b hbB).symm⟩⟩
      · have hU2 : U_sub.card + 2 = uB.card := by
          dsimp only [U_sub]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨d.ne.symm, hyU⟩),
            Finset.card_erase_of_mem hxU]
          have h2 : 2 ≤ uB.card := Finset.one_lt_card.mpr ⟨x, hxU, y, hyU, d.ne⟩
          omega
        rw [Finset.card_insert_of_notMem hcB]; omega
      · have hsub_nbr : insert x (insert y (B₀ ∪ K'.erase c)) ⊆ G.neighborFinset c := fun z hz ↦ by
          rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact hcx
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact hcy
            · exact (Finset.mem_union.mp hz2).elim (fun hzB ↦ (hB₀c z hzB).symm)
                fun hzK ↦ hK'cl hcK' (Finset.mem_of_mem_erase hzK) (Finset.ne_of_mem_erase hzK).symm
        have hle := card_add_two_le_of_insert_insert_subset d.ne
          (by simp [d.fst_notMem, hxK']) (by simp [d.snd_notMem, hyK']) hsub_nbr
        rw [Finset.card_union_of_disjoint (hdisj_K'B.symm.mono_right (Finset.erase_subset c K')),
          Finset.card_erase_of_mem hcK', hK'card, card_neighborFinset_eq_degree] at hle
        have hdeg : G.degree c = m := by simpa using hdeg_c
        omega
  obtain ⟨B_ext, hBext_card, hdisj_Bext_K', hBext_adj⟩ := hBext_ex
  let S_B : Finset (Fin m) := B_ext.image f
  have hSB_card : S_B.card ≤ B_ext.card := Finset.card_image_le
  have hdeg_x_ge : K'_1.card + B_ext.card + (C₂ \ S_B).card ≤ G.degree x :=
    card_add_card_add_le_degree (Finset.filter_subset _ _) hdisj_Bext_K'
      (fun _ hw ↦ (Finset.mem_filter.mp hw).right) (fun b hb ↦ (hBext_adj b hb).left) hx_wit
  have hdeg_y_ge : K'_2.card + B_ext.card + ((C₁ \ C₁₂) \ S_B).card ≤ G.degree y :=
    card_add_card_add_le_degree ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      hdisj_Bext_K' (fun _ hw ↦ (Finset.mem_filter.mp hw).right)
      (fun b hb ↦ (hBext_adj b hb).right) hy_wit
  have hC_comb := card_add_card_le_sdiff_sdiff (C₁₂ := C₁₂) (S := S_B) hdisj_C
  have hC12_le_K' : C₁₂.card ≤ (K' \ K'_S).card := by
    rw [hC₁₂_card]; exact Finset.card_le_card hK'12_sub_diff
  have hdx_le : m ≤ G.degree x := hG.sub_one_le_degree x
  have hdy_le : m ≤ G.degree y := hG.sub_one_le_degree y
  dsimp only [degEx]
  omega

private lemma dirac_case3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsVertexCritical r) (hr : 4 ≤ r)
    {B₀ uB : Finset V} {x y : V} (d : IsLeafCliqueReduction G r B₀ uB x y)
    {K' : Finset V} (hK'cl : G.IsClique (K' : Set V)) (hK'card : K'.card = r - 1)
    (hxK' : x ∉ K') (hyK' : y ∉ K') (hdisj_K'B : Disjoint K' B₀)
    (hK'cov : ∀ w ∈ K', G.Adj x w ∨ G.Adj y w)
    (hbound : 2 * G.edgeFinset.card ≤ (r - 1) * Fintype.card V + (r - 4)) :
    False := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hK'card hbound ⊢
  let degEx : V → ℕ := fun v ↦ G.degree v - m
  have hdeg_ex_eq : ∀ v : V, m + degEx v = G.degree v := fun v ↦
    Nat.add_sub_of_le (by simpa using hG.sub_one_le_degree v)
  have hsum_ex : m * Fintype.card V + ∑ v : V, degEx v = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges,
      Finset.sum_congr rfl fun v _ ↦ (hdeg_ex_eq v).symm, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hEx_le : ∑ v : V, degEx v ≤ m - 3 := by omega
  let K'_S : Finset V := K'.filter fun w ↦ G.degree w = m
  let U_sub : Finset V := (uB.erase x).erase y
  have hxU_sub : x ∉ U_sub := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hyU_sub : y ∉ U_sub := Finset.notMem_erase y _
  have hEx_pt : ∀ v : V,
      (if v ∈ U_sub then 1 else 0) + (if v ∈ K' \ K'_S then 1 else 0) ≤ degEx v := fun v ↦ by
    have hdv := hdeg_ex_eq v
    by_cases hvU : v ∈ U_sub <;> by_cases hvK : v ∈ K' \ K'_S <;> simp only [hvU, hvK, ↓reduceIte]
    · have hvU' : v ∈ uB := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvU)
      have hvK' : v ∈ K' := (Finset.mem_sdiff.mp hvK).left
      obtain ⟨z₀, hvz₀, hz₀B, hz₀K'⟩ : ∃ z₀, G.Adj v z₀ ∧ z₀ ∉ B₀ ∧ z₀ ∉ K' :=
        (hK'cov v hvK').elim (fun h ↦ ⟨x, h.symm, d.fst_notMem, hxK'⟩)
          (fun h ↦ ⟨y, h.symm, d.snd_notMem, hyK'⟩)
      have hsub_nbr : insert z₀ (B₀ ∪ K'.erase v) ⊆ G.neighborFinset v := fun w hw ↦ by
        rw [mem_neighborFinset]
        exact (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hvz₀) fun hw1 ↦
          (Finset.mem_union.mp hw1).elim (fun hwB ↦ (d.adj_clique_high w hwB v hvU').symm)
            fun hwK ↦ hK'cl hvK' (Finset.mem_of_mem_erase hwK) (Finset.ne_of_mem_erase hwK).symm
      have hcard_le := Finset.card_le_card hsub_nbr
      rw [Finset.card_insert_of_notMem (by simp [hz₀B, hz₀K']),
        Finset.card_union_of_disjoint (hdisj_K'B.symm.mono_right (Finset.erase_subset v K')),
        Finset.card_erase_of_mem hvK', hK'card, card_neighborFinset_eq_degree] at hcard_le
      have hB₀3 := d.three_le_card_clique; omega
    · have hdeg := d.le_degree_high v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvU)); omega
    · obtain ⟨hvK', hvNS⟩ := Finset.mem_sdiff.mp hvK
      have hne_deg : G.degree v ≠ m := fun h ↦ hvNS (Finset.mem_filter.mpr ⟨hvK', h⟩)
      have hge : m ≤ G.degree v := by simpa using hG.sub_one_le_degree v
      omega
    · omega
  have hEx_total : degEx x + degEx y + U_sub.card + (K' \ K'_S).card ≤ ∑ v : V, degEx v := by
    let P : Finset V := {x, y}
    have hsum_split := Finset.sum_add_sum_compl P degEx
    have hP_sum : ∑ v ∈ P, degEx v = degEx x + degEx y := Finset.sum_pair d.ne
    have hU_sub_P : U_sub ⊆ Pᶜ := fun v hv ↦ by
      simp only [P, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hxU_sub (h ▸ hv), fun h ↦ hyU_sub (h ▸ hv)⟩
    have hK_sub_P : K' \ K'_S ⊆ Pᶜ := fun v hv ↦ by
      simp only [P, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      have hvK' := (Finset.mem_sdiff.mp hv).left
      exact ⟨fun h ↦ hxK' (h ▸ hvK'), fun h ↦ hyK' (h ▸ hvK')⟩
    have hcompl_ge : U_sub.card + (K' \ K'_S).card ≤ ∑ v ∈ Pᶜ, degEx v := by
      have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Pᶜ) ↦ hEx_pt v
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hU_sub_P, Finset.inter_eq_right.mpr hK_sub_P] at hsum_le
      simpa only [Nat.cast_id] using hsum_le
    omega
  let K'_1 : Finset V := K'.filter fun w ↦ G.Adj x w
  let K'_2 : Finset V := (K' \ K'_1).filter fun w ↦ G.Adj y w
  let K'_12 : Finset V := K'_1.filter fun w ↦ G.Adj y w
  have hdisj_12 : Disjoint K'_1 K'_2 := Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
  have hunion_12 : K'_1 ∪ K'_2 = K' := by
    ext w
    simp only [K'_1, K'_2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    have hcov := hK'cov w; grind
  have hK12_card : K'_1.card + K'_2.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj_12, hunion_12, hK'card]
  have hK'12_sub_diff : K'_12 ⊆ K' \ K'_S :=
    common_nbrs_subset_clique_sdiff hK'cl hK'card d.ne hxK' hyK'
  have hyU_B : y ∈ uB := by
    rcases d.mem_or_exists_common_vertex with ⟨_, hyU⟩ | ⟨_, _, _, _, hyU, _⟩ <;> exact hyU
  have hBU : B₀.card + uB.card = m := by simpa using d.card_add_card_eq
  have hU_B_le : uB.card ≤ U_sub.card + 2 := by
    have h1 := Finset.pred_card_le_card_erase (s := uB) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := uB.erase x) (a := y)
    dsimp only [U_sub]; omega
  have hdx_eq := hdeg_ex_eq x; have hdy_eq := hdeg_ex_eq y
  have hEx_ge : m - 2 ≤ degEx x + degEx y + U_sub.card + (K' \ K'_S).card := by
    by_cases h3a : Disjoint (K'_1 \ K'_12) K'_S
    · have hK'1_le : K'_1.card ≤ (K' \ K'_S).card := Finset.card_le_card fun w hw ↦
        Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ hw, fun hwS ↦
          if h12 : w ∈ K'_12 then (Finset.mem_sdiff.mp (hK'12_sub_diff h12)).right hwS
          else Finset.disjoint_left.mp h3a (Finset.mem_sdiff.mpr ⟨hw, h12⟩) hwS⟩
      have hdeg_y_ge : B₀.card + K'_2.card ≤ G.degree y :=
        card_add_card_le_degree hdisj_K'B ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
          (fun b hb ↦ (d.adj_clique_snd b hb).symm) (fun _ hw ↦ (Finset.mem_filter.mp hw).right)
      have hUB_le : uB.card ≤ degEx x + U_sub.card + 1 := by
        by_cases hxU : x ∈ uB
        · have hdx := d.le_degree_high x hxU; omega
        · have h2 : U_sub.card + 1 = uB.card := by
            dsimp only [U_sub]; rw [Finset.erase_eq_of_notMem hxU, Finset.card_erase_add_one hyU_B]
          omega
      omega
    · by_cases h3b : Disjoint K'_2 K'_S
      · have hK'2_le : K'_2.card ≤ (K' \ K'_S).card := Finset.card_le_card
          (Finset.subset_sdiff.mpr ⟨(Finset.filter_subset _ _).trans Finset.sdiff_subset, h3b⟩)
        have hdeg_x_ge : B₀.card + K'_1.card ≤ G.degree x :=
          card_add_card_le_degree hdisj_K'B (Finset.filter_subset _ _)
            (fun b hb ↦ (d.adj_clique_fst b hb).symm) (fun _ hw ↦ (Finset.mem_filter.mp hw).right)
        have hdy := d.le_degree_high y hyU_B; omega
      · obtain ⟨w₁, hw₁_1, hw₁_S⟩ := Finset.not_disjoint_iff.mp h3a
        obtain ⟨w₂, hw₂_2, hw₂_S⟩ := Finset.not_disjoint_iff.mp h3b
        obtain ⟨hw₁_mem, hw₁_n12⟩ := Finset.mem_sdiff.mp hw₁_1
        obtain ⟨hw₁_K', hxw₁⟩ := Finset.mem_filter.mp hw₁_mem
        obtain ⟨hw₂_s, hyw₂⟩ := Finset.mem_filter.mp hw₂_2
        exact dirac_case3c hG (by omega) d hK'cl (by simpa using hK'card) hxK' hyK' hdisj_K'B
          hK'cov ⟨w₁, hw₁_K', by simpa using (Finset.mem_filter.mp hw₁_S).right, hxw₁,
            fun hyw₁ ↦ hw₁_n12 (Finset.mem_filter.mpr ⟨hw₁_mem, hyw₁⟩)⟩
          ⟨w₂, (Finset.mem_sdiff.mp hw₂_s).left,
            by simpa using (Finset.mem_filter.mp hw₂_S).right, hyw₂⟩
  omega

private lemma mergeDelVert_image_notMem_and_disjoint {V : Type*} [DecidableEq V]
    {B₀ : Finset V} {y : V} {S_F : Set (MergeDelVert B₀ y)} [Fintype S_F] :
    y ∉ S_F.toFinset.image Subtype.val ∧ Disjoint (S_F.toFinset.image Subtype.val) B₀ :=
  ⟨fun hy ↦ by rcases Finset.mem_image.mp hy with ⟨w, _, hw⟩; exact w.property.right hw,
   Finset.disjoint_left.mpr fun _ hw hwB ↦ by
     rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩; exact u.property.left hwB⟩

private lemma univ_partition_of_mem_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {K U : Finset V} {x y : V} (hxK : x ∈ K) (hyK : y ∉ K) (hxy : x ≠ y) :
    (∀ f : V → ℕ, ∑ v : V, f v =
      f x + f y + ∑ w ∈ K.erase x, f w + ∑ w ∈ (Finset.univ \ K).erase y, f w) ∧
    Fintype.card V = K.card + ((Finset.univ \ K).erase y).card + 1 ∧
    (K.erase x ∩ (U.erase x).erase y).card +
      ((Finset.univ \ K).erase y ∩ (U.erase x).erase y).card = ((U.erase x).erase y).card ∧
    U.card ≤ ((U.erase x).erase y).card + 2 := by
  let K' := K.erase x; let R := (Finset.univ \ K).erase y; let U' := (U.erase x).erase y
  have hK'R : Disjoint K' R :=
    Finset.disjoint_sdiff.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hxyKR : Disjoint ({x, y} : Finset V) (K' ∪ R) := Finset.disjoint_left.mpr fun v hv ↦ by
    simp only [K', R, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with rfl | rfl <;> grind
  have hpart : {x, y} ∪ (K' ∪ R) = (Finset.univ : Finset V) := by
    ext v
    simp only [K', R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    grind
  refine ⟨fun f ↦ by
      conv_lhs => rw [← hpart]
      rw [Finset.sum_union hxyKR, Finset.sum_union hK'R, Finset.sum_pair hxy]
      dsimp only [K', R]; ring,
    by
      have hy : y ∈ Finset.univ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyK⟩
      have hpos := Finset.card_pos.mpr ⟨y, hy⟩
      rw [Finset.card_erase_of_mem hy]
      rw [Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ K), Finset.card_univ] at hpos ⊢
      have := Finset.card_le_univ K; omega, ?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint
      (hK'R.mono Finset.inter_subset_left Finset.inter_subset_left)]
    congr 1; ext v
    simp only [K', R, Finset.mem_union, Finset.mem_inter, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    grind
  · have h1 := Finset.pred_card_le_card_erase (s := U) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := U.erase x) (a := y)
    omega

private lemma dirac_case2 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsVertexCritical r) (hr : 4 ≤ r)
    {B₀ uB : Finset V} {x y : V} (d : IsLeafCliqueReduction G r B₀ uB x y)
    {S_F : Set (MergeDelVert B₀ y)} [Fintype S_F]
    [DecidableRel ((mergeDelGraph G B₀ x y).induce S_F).Adj]
    (hxK : x ∈ (S_F.toFinset.image Subtype.val : Finset V))
    (hIH : (r - 1) * (S_F.toFinset.image Subtype.val : Finset V).card + (r - 3) ≤
      2 * ((mergeDelGraph G B₀ x y).induce S_F).edgeFinset.card)
    (hbound : 2 * G.edgeFinset.card ≤ (r - 1) * Fintype.card V + (r - 4)) :
    False := by
  let H := mergeDelGraph G B₀ x y
  let F := H.induce S_F
  let K : Finset V := S_F.toFinset.image Subtype.val
  obtain ⟨x_F, hx_F_mem, hx_F_eq⟩ := Finset.mem_image.mp hxK
  let xF : S_F := ⟨x_F, Set.mem_toFinset.mp hx_F_mem⟩
  have hxF_val : xF.val.val = x := hx_F_eq
  let K' : Finset V := K.erase x
  obtain ⟨hyK, hdisj_KB⟩ :=
    mergeDelVert_image_notMem_and_disjoint (B₀ := B₀) (y := y) (S_F := S_F)
  have hdisj_K'B : Disjoint K' B₀ := hdisj_KB.mono_left (Finset.erase_subset x K)
  let N₁ : Finset V := K'.filter fun w ↦ G.Adj x w
  let N₂ : Finset V := (K' \ N₁).filter fun w ↦ G.Adj y w
  have hdisj_N12 : Disjoint N₁ N₂ := Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
  have hinj_SF : Function.Injective (fun u : S_F ↦ u.val.val) :=
    fun _ _ hab ↦ Subtype.ext (Subtype.ext hab)
  have hdeg_xF : F.degree xF ≤ N₁.card + N₂.card := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ hinj_SF,
      ← Finset.card_union_of_disjoint hdisj_N12]
    refine Finset.card_le_card fun w hw ↦ ?_
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    have hadj : H.Adj xF.val u.val := (mem_neighborFinset F xF u).mp hu
    have hu_ne : u.val.val ≠ x := fun h ↦
      ((mem_neighborFinset F xF u).mp hu).ne' (hinj_SF (h.trans hxF_val.symm))
    have huK' : u.val.val ∈ K' := Finset.mem_erase.mpr
      ⟨hu_ne, Finset.mem_image.mpr ⟨u.val, Set.mem_toFinset.mpr u.property, rfl⟩⟩
    rcases mergeDelGraph_adj.mp hadj with ⟨hx', _, _⟩ | ⟨_, _, hadjxy⟩ | ⟨_, hux', _⟩
    · exact False.elim (hx' hxF_val)
    · by_cases hxu : G.Adj x u.val.val
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huK', hxu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨huK', fun h ↦ hxu (Finset.mem_filter.mp h).right⟩, hadjxy.resolve_left hxu⟩)
    · exact False.elim (hu_ne hux')
  have hdeg_x_ge : B₀.card + N₁.card ≤ G.degree x :=
    card_add_card_le_degree hdisj_K'B (Finset.filter_subset _ _)
      (fun b hb ↦ (d.adj_clique_fst b hb).symm) (fun _ hw ↦ (Finset.mem_filter.mp hw).right)
  have hdeg_y_ge : B₀.card + N₂.card ≤ G.degree y :=
    card_add_card_le_degree hdisj_K'B ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      (fun b hb ↦ (d.adj_clique_snd b hb).symm) (fun _ hw ↦ (Finset.mem_filter.mp hw).right)
  let U_sub : Finset V := (uB.erase x).erase y
  have hK'_deg : ∀ u ∈ Finset.univ.erase xF,
      F.degree u + (if u.val.val ∈ U_sub then 1 else 0) ≤ G.degree u.val.val := fun u hu ↦ by
    obtain ⟨hle1, hleB⟩ := degree_induce_mergeDel_le (G := G) d.snd_notMem u
      fun h ↦ Finset.ne_of_mem_erase hu (hinj_SF (h.trans hxF_val.symm))
    by_cases huU : u.val.val ∈ U_sub
    · simp only [huU, ↓reduceIte]
      have huU' : u.val.val ∈ uB := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huU)
      have hleB' : F.degree u + B₀.card ≤ G.degree u.val.val :=
        hleB fun b hb ↦ (d.adj_clique_high b hb u.val.val huU').symm
      have hB3 := d.three_le_card_clique; omega
    · simp only [huU, ↓reduceIte]; exact hle1
  have hK'_bij : (Finset.univ.erase xF).image (fun u : S_F ↦ u.val.val) = K' := by
    rw [Finset.image_erase hinj_SF, hxF_val]
    congr 1; ext w; simp [K]
  have hK'_sum : ∑ u ∈ Finset.univ.erase xF, F.degree u + (K' ∩ U_sub).card ≤
      ∑ w ∈ K', G.degree w := by
    have hsum := Finset.sum_le_sum hK'_deg
    rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
    have hdeg_img : ∑ u ∈ Finset.univ.erase xF, G.degree u.val.val = ∑ w ∈ K', G.degree w := by
      rw [← hK'_bij, Finset.sum_image hinj_SF.injOn]
    have hcard_inter : ((Finset.univ.erase xF).filter fun u : S_F ↦ u.val.val ∈ U_sub).card =
        (K' ∩ U_sub).card := by
      rw [← Finset.filter_mem_eq_inter, ← hK'_bij, Finset.filter_image]
      exact (Finset.card_image_of_injective _ hinj_SF).symm
    simpa only [hdeg_img, hcard_inter, Nat.cast_id] using hsum
  let R : Finset V := (Finset.univ \ K).erase y
  have hR_sum : (r - 1) * R.card + (R ∩ U_sub).card ≤ ∑ w ∈ R, G.degree w := by
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ R) ↦ (by
      by_cases hwU : w ∈ U_sub
      · simp only [hwU, ↓reduceIte]
        have h := d.le_degree_high w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwU)); omega
      · simp only [hwU, ↓reduceIte]; exact hG.sub_one_le_degree w :
        (r - 1) + (if w ∈ U_sub then 1 else 0) ≤ G.degree w)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_boole,
      Finset.filter_mem_eq_inter] at hsum
    simpa only [Nat.cast_id] using hsum
  obtain ⟨hsum_part, hV_card, hU_split, hU_B_le⟩ :=
    univ_partition_of_mem_notMem (U := uB) hxK hyK d.ne
  have hG_deg_sum : 2 * G.edgeFinset.card =
      G.degree x + G.degree y + ∑ w ∈ K', G.degree w + ∑ w ∈ R, G.degree w := by
    rw [← G.sum_degrees_eq_twice_card_edges]; exact hsum_part fun v ↦ G.degree v
  have hF_deg_sum : 2 * F.edgeFinset.card =
      F.degree xF + ∑ u ∈ Finset.univ.erase xF, F.degree u := by
    rw [← F.sum_degrees_eq_twice_card_edges,
      ← Finset.add_sum_erase Finset.univ (fun v : S_F ↦ F.degree v) (Finset.mem_univ xF)]
  change (K' ∩ U_sub).card + (R ∩ U_sub).card = U_sub.card at hU_split
  change uB.card ≤ U_sub.card + 2 at hU_B_le
  have hIH' : (r - 1) * K.card + (r - 3) ≤ 2 * F.edgeFinset.card := by convert hIH using 2
  have hBU := d.card_add_card_eq
  have hB3 := d.three_le_card_clique
  have hmul_V : (r - 1) * Fintype.card V = (r - 1) * K.card + (r - 1) * R.card + (r - 1) := by
    rw [hV_card]; ring
  clear hG d hxK hIH hx_F_eq hxF_val hyK hdisj_KB hdisj_K'B hdisj_N12 hinj_SF
    hK'_deg hK'_bij hsum_part hV_card
  omega

private lemma isClique_of_induce_mergeDel_eq_top {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B₀ : Finset V} {x y : V} {S_F : Set (MergeDelVert B₀ y)} [Fintype S_F]
    (hFtop : (mergeDelGraph G B₀ x y).induce S_F = ⊤) {T : Finset V}
    (hTK : T ⊆ S_F.toFinset.image Subtype.val) (hxT : x ∉ T) :
    G.IsClique (T : Set V) := fun u hu v hv huv ↦ by
  rcases Finset.mem_image.mp (hTK hu) with ⟨u₁, hu₁, rfl⟩
  rcases Finset.mem_image.mp (hTK hv) with ⟨v₁, hv₁, rfl⟩
  have hadj : (mergeDelGraph G B₀ x y).Adj u₁ v₁ := by
    change ((mergeDelGraph G B₀ x y).induce S_F).Adj
      ⟨u₁, Set.mem_toFinset.mp hu₁⟩ ⟨v₁, Set.mem_toFinset.mp hv₁⟩
    rw [hFtop]
    exact fun h ↦ huv (congrArg (fun z : S_F ↦ z.val.val) h)
  rcases mergeDelGraph_adj.mp hadj with ⟨_, _, huv'⟩ | ⟨hux, _, _⟩ | ⟨_, hvx, _⟩
  · exact huv'
  · exact False.elim (hxT (hux ▸ hu))
  · exact False.elim (hxT (hvx ▸ hv))

end DiracCases

section DiracMain

/-- **Dirac's theorem (1957)**: every non-complete finite `r`-vertex-critical simple graph with
`4 ≤ r` satisfies `(r - 1) * Fintype.card V + (r - 3) ≤ 2 * G.edgeFinset.card`. -/
theorem IsVertexCritical.add_sub_three_le_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsVertexCritical r)
    (hr : 4 ≤ r) (hne : G ≠ ⊤) :
    (r - 1) * Fintype.card V + (r - 3) ≤ 2 * G.edgeFinset.card := by
  classical
  by_contra! hlt
  have hbound : 2 * G.edgeFinset.card ≤ (r - 1) * Fintype.card V + (r - 4) := by omega
  clear hlt
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    obtain ⟨B₀, uB, x, y, d⟩ := exists_leaf_clique_with_common_nbrs hG hr hne hbound
    let H := mergeDelGraph G B₀ x y
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    obtain ⟨hnc, _⟩ := isVertexCritical_succ_iff_colorable.mp hG
    have hH_nc : ¬ H.Colorable m := not_colorable_mergeDelGraph hnc d.fst_notMem d.snd_notMem
      d.ne d.not_adj (fun v hv ↦ (d.degree_clique_eq v hv).le) d.adj_clique_fst d.adj_clique_snd
    have hH_chi : ((m + 1 : ℕ) : ℕ∞) ≤ H.chromaticNumber := by
      by_contra! hlt_chi
      exact hH_nc (H.chromaticNumber_le_iff_colorable.mp
        (Order.le_of_lt_succ (by simpa using hlt_chi)))
    obtain ⟨S_F, hF⟩ := exists_induce_isVertexCritical_of_le_chromaticNumber hH_chi
    let F := H.induce S_F
    let K : Finset V := S_F.toFinset.image Subtype.val
    have hK_card : K.card = Fintype.card S_F := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.toFinset_card]
    obtain ⟨hyK, hdisj_KB⟩ :=
      mergeDelVert_image_notMem_and_disjoint (B₀ := B₀) (y := y) (S_F := S_F)
    have hK_lt : K.card < n := by
      have hsub_K : K ⊆ (Finset.univ \ B₀).erase y := fun v hv ↦ by
        change v ∈ S_F.toFinset.image Subtype.val at hv
        exact Finset.mem_erase.mpr ⟨fun h ↦ hyK (h ▸ hv),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj_KB hv⟩⟩
      have hB3 := d.three_le_card_clique
      have hyB := d.snd_notMem
      have hy : y ∈ Finset.univ \ B₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyB⟩
      have h1 := Finset.card_le_card hsub_K
      rw [Finset.card_erase_of_mem hy, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ B₀), Finset.card_univ, hn] at h1
      have hB_le : B₀.card ≤ n := hn ▸ Finset.card_le_univ B₀
      omega
    have hIH_of : F ≠ ⊤ → ((m + 1) - 1) * K.card + ((m + 1) - 3) ≤ 2 * F.edgeFinset.card := by
      intro hFne; by_contra! hlt_F
      have hbound_F : 2 * F.edgeFinset.card ≤
          ((m + 1) - 1) * Fintype.card S_F + ((m + 1) - 4) := by rw [← hK_card]; omega
      exact ih K.card hK_lt hF hFne hbound_F hK_card.symm
    have hKcard_of_top : F = ⊤ → K.card = m + 1 := fun hFtop ↦ by
      have hFchi : F.chromaticNumber = ((m + 1 : ℕ) : ℕ∞) := hF.chromaticNumber_eq
      rw [hFtop, chromaticNumber_top] at hFchi
      exact hK_card.trans (Nat.cast_injective hFchi)
    by_cases hxK : x ∈ K
    · by_cases hFtop : F = ⊤
      · let K' : Finset V := K.erase x
        have hK'card : K'.card = m := by
          rw [Finset.card_erase_of_mem hxK, hKcard_of_top hFtop]; omega
        have hxK' : x ∉ K' := Finset.notMem_erase x K
        have hK'cov : ∀ w ∈ K', G.Adj x w ∨ G.Adj y w := fun w hw ↦ by
          obtain ⟨hwx, hwK⟩ := Finset.mem_erase.mp hw
          rcases Finset.mem_image.mp hxK with ⟨x₁, hx₁, hx₁_eq⟩
          rcases Finset.mem_image.mp hwK with ⟨w₁, hw₁, rfl⟩
          have hadjF : F.Adj ⟨x₁, Set.mem_toFinset.mp hx₁⟩ ⟨w₁, Set.mem_toFinset.mp hw₁⟩ := by
            rw [hFtop]
            exact fun h ↦ hwx (congrArg (fun z : S_F ↦ z.val.val) h.symm |>.trans hx₁_eq)
          rcases mergeDelGraph_adj.mp hadjF with ⟨hx', _, _⟩ | ⟨_, _, hadj⟩ | ⟨_, hwx', _⟩
          · exact False.elim (hx' hx₁_eq)
          · exact hadj
          · exact False.elim (hwx hwx')
        exact dirac_case3 hG hr d
          (isClique_of_induce_mergeDel_eq_top hFtop (Finset.erase_subset x K) hxK')
          (by simpa using hK'card) hxK' (fun hy ↦ hyK (Finset.erase_subset x K hy))
          (hdisj_KB.mono_left (Finset.erase_subset x K)) hK'cov hbound
      · exact dirac_case2 hG hr d hxK (hIH_of hFtop) hbound
    · have hFne : F ≠ ⊤ := fun hFtop ↦ hG.cliqueFree_of_ne_top hne K
        ⟨isClique_of_induce_mergeDel_eq_top hFtop Finset.Subset.rfl hxK, hKcard_of_top hFtop⟩
      have hIH := hIH_of hFne
      have hK_deg : ∀ u : S_F, F.degree u ≤ G.degree u.val.val := fun u ↦
        (degree_induce_mergeDel_le d.snd_notMem u fun (h : u.val.val = x) ↦
          hxK (h ▸ Finset.mem_image.mpr ⟨u.val, Set.mem_toFinset.mpr u.property, rfl⟩)).left
      have hinj_K : Set.InjOn (fun u : S_F ↦ u.val.val) (Finset.univ : Finset S_F) :=
        fun _ _ _ _ hab ↦ Subtype.ext (Subtype.ext hab)
      have himg_K : (Finset.univ : Finset S_F).image (fun u : S_F ↦ u.val.val) = K := by
        ext w; simp [K]
      have hF_sum : 2 * F.edgeFinset.card ≤ ∑ w ∈ K, G.degree w := by
        rw [← F.sum_degrees_eq_twice_card_edges, ← himg_K, Finset.sum_image hinj_K]
        exact Finset.sum_le_sum fun u _ ↦ hK_deg u
      have hC_sum : m * (Finset.univ \ K).card ≤ ∑ w ∈ Finset.univ \ K, G.degree w := by
        have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ \ K) ↦
          (by simpa using hG.sub_one_le_degree w : m ≤ G.degree w)
        rwa [Finset.sum_const, smul_eq_mul, mul_comm] at hsum
      have hG_sum :
          2 * G.edgeFinset.card = ∑ w ∈ K, G.degree w + ∑ w ∈ Finset.univ \ K, G.degree w := by
        rw [← G.sum_degrees_eq_twice_card_edges,
          ← Finset.sum_sdiff (Finset.subset_univ K), add_comm]
      have hV_split : K.card + (Finset.univ \ K).card = Fintype.card V := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K), Finset.card_univ]
      have hmul_V : m * Fintype.card V = m * K.card + m * (Finset.univ \ K).card := by
        rw [← hV_split, mul_add]
      have hIH' : m * K.card + (m - 2) ≤ 2 * F.edgeFinset.card := by
        simpa only [Nat.add_sub_cancel, show m + 1 - 3 = m - 2 by omega] using hIH
      have hbound' : 2 * G.edgeFinset.card ≤ m * Fintype.card V + (m - 3) := by
        simpa only [Nat.add_sub_cancel, show m + 1 - 4 = m - 3 by omega] using hbound
      omega

end DiracMain

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private def moserDelFun (v x : Fin 7) : Fin 3 :=
  match v with
  | 0 => ![0, 1, 2, 0, 0, 2, 1] x
  | 1 => ![0, 0, 1, 2, 1, 2, 0] x
  | 2 => ![0, 1, 0, 2, 1, 2, 0] x
  | 3 => ![0, 1, 2, 0, 1, 2, 0] x
  | 4 => ![0, 1, 2, 0, 0, 1, 2] x
  | 5 => ![0, 1, 2, 0, 1, 0, 2] x
  | 6 => ![0, 1, 2, 0, 1, 2, 0] x

private def moserDelColoring (v : Fin 7) :
    (moserSpindle.induce ({v}ᶜ : Set (Fin 7))).Coloring (Fin 3) :=
  Coloring.mk (fun x ↦ moserDelFun v x.val) fun {a b} hab ↦
    (by fin_cases v <;> decide : ∀ x y : Fin 7, x ≠ v → y ≠ v → moserSpindle.Adj x y →
      moserDelFun v x ≠ moserDelFun v y) a.val b.val a.property b.property hab

/-- Positive `[Nontrivial]` witness: `moserSpindle` is non-complete, `4`-vertex-critical, and
attains exact equality `(4 - 1) * |V| + (4 - 3) = 22 = 2 * |E|` in Dirac's theorem. -/
theorem moserSpindle_isVertexCritical_and_dirac_eq :
    moserSpindle.IsVertexCritical 4 ∧ moserSpindle ≠ ⊤ ∧
      moserSpindle.edgeFinset.card = 11 ∧
      (4 - 1) * Fintype.card (Fin 7) + (4 - 3) = 2 * moserSpindle.edgeFinset.card := by
  have hvc : moserSpindle.IsVertexCritical 4 :=
    isVertexCritical_succ_iff_colorable.mpr
      ⟨not_colorable_three_moserSpindle, fun v ↦ ⟨moserDelColoring v⟩⟩
  have hne : moserSpindle ≠ ⊤ := fun htop ↦
    (by decide : ¬ moserSpindle.Adj 0 3) (htop ▸ (by decide : (0 : Fin 7) ≠ 3))
  have hedges : moserSpindle.edgeFinset.card = 11 := card_edgeFinset_moserSpindle
  have _hdirac := hvc.add_sub_three_le_two_mul_card_edgeFinset le_rfl hne
  exact ⟨hvc, hne, hedges, by simp [hedges]⟩

/-- Sharpness witness for `r = 3`: `cycleGraph 5` is non-complete and `3`-vertex-critical with
`5` vertices and `5` edges, attaining exact equality `(3 - 1) * 5 + (3 - 3) = 10 = 2 * 5` and
equality `3 + 2 = 5` in the order bound of `IsVertexCritical.add_two_le_card_of_ne_top`. -/
theorem cycleGraph_five_isVertexCritical_sharpness :
    (cycleGraph 5).IsVertexCritical 3 ∧ cycleGraph 5 ≠ ⊤ ∧
      3 + 2 = Fintype.card (Fin 5) ∧ (cycleGraph 5).edgeFinset.card = 5 ∧
      (3 - 1) * Fintype.card (Fin 5) + (3 - 3) = 2 * (cycleGraph 5).edgeFinset.card := by
  have hvc : (cycleGraph 5).IsVertexCritical 3 := by
    refine isVertexCritical_succ_iff_colorable.mpr ⟨fun ⟨c⟩ ↦ ?_, fun v ↦ ?_⟩
    · have := c.valid (by decide : (cycleGraph 5).Adj 0 1)
      have := c.valid (by decide : (cycleGraph 5).Adj 1 2)
      have := c.valid (by decide : (cycleGraph 5).Adj 2 3)
      have := c.valid (by decide : (cycleGraph 5).Adj 3 4)
      have := c.valid (by decide : (cycleGraph 5).Adj 4 0)
      omega
    · refine ⟨Coloring.mk (fun x ↦ if ((x.val.val + 5 - v.val) % 5) % 2 = 0 then 0 else 1)
        fun {a b} hab ↦ (by fin_cases v <;> decide : ∀ x y : Fin 5, x ≠ v → y ≠ v →
          (cycleGraph 5).Adj x y → (if ((x.val + 5 - v.val) % 5) % 2 = 0 then (0 : Fin 2) else 1) ≠
            (if ((y.val + 5 - v.val) % 5) % 2 = 0 then 0 else 1)) a.val b.val a.property b.property
        hab⟩
  have hne : cycleGraph 5 ≠ ⊤ := fun htop ↦
    (by decide : ¬ (cycleGraph 5).Adj 0 2) (htop ▸ (by decide : (0 : Fin 5) ≠ 2))
  have hord : 3 + 2 = Fintype.card (Fin 5) :=
    le_antisymm (hvc.add_two_le_card_of_ne_top le_rfl hne) (by decide)
  have hedges : (cycleGraph 5).edgeFinset.card = 5 := by
    have hsum := (cycleGraph 5).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 := fun v ↦
      cycleGraph_degree_three_le (n := 2) (v := v)
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  exact ⟨hvc, hne, hord, hedges, by simp [hedges]⟩

end Witnesses

end SimpleGraph
