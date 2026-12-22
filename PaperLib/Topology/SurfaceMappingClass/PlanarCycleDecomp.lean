module

public import PaperLib.Topology.SurfaceMappingClass.PlanarDomainSplit

import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.Path.Basic

/-!
# Cycle Decomposition of 2-Regular Planar Graphs

This module decomposes any 2-regular `PlanarGraph` into pairwise-disjoint Jordan curves and
provides the vertex-splitting lemma for cycles:

- `Homeomorph.MappingClassGroup.exists_cycle_decomposition_of_deg_two`: partitions the edges of
  a 2-regular `PlanarGraph` into pairwise-disjoint Jordan curves.
- `Homeomorph.MappingClassGroup.exists_two_arcs_of_cycle_verts`: splits a cycle of edges at any
  two distinct vertices into two injective paths meeting solely at those vertices.
-/

public section

open Function Set
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Cycle Decomposition of a 2-Regular Planar Graph -/

/-- Every edge of `G` has two distinct endpoints in `G.verts`, and given one endpoint `v`, there
is a unique other endpoint `w ≠ v` with an injective path from `v` to `w` whose range is `e`. -/
private theorem PlanarGraph.exists_oriented_edge (G : PlanarGraph) {e : Set ℂ} (he : e ∈ G.edges)
    {v : ℂ} (hv : v ∈ G.verts) (hve : v ∈ e) :
    ∃ w ∈ G.verts, v ≠ w ∧ ∃ γ : Path v w, Injective γ ∧ range γ = e ∧
      e ∩ (G.verts : Set ℂ) = {v, w} := by
  obtain ⟨a, haV, b, hbV, hab, γ, hγ, rfl, hinter⟩ := G.edge_arc e he
  have hvab : v ∈ ({a, b} : Set ℂ) := hinter.subset ⟨hve, hv⟩
  rcases hvab with rfl | rfl
  · exact ⟨b, hbV, hab, γ, hγ, rfl, hinter⟩
  · refine ⟨a, haV, hab.symm, γ.symm, Path.injective_symm_iff.mpr hγ, γ.symm_range,
      by rw [hinter, pair_comm]⟩

/-- In a 2-regular `PlanarGraph`, given a vertex `v` and an incident edge `e`, there is a unique
other incident edge `e' ≠ e` at `v`. -/
private theorem PlanarGraph.exists_unique_other_edge (G : PlanarGraph)
    (hdeg : ∀ v ∈ G.verts, G.degree v = 2) {v : ℂ} (hv : v ∈ G.verts)
    {e : Set ℂ} (he : e ∈ G.edges) (hve : v ∈ e) :
    ∃! e', e' ∈ G.edges ∧ v ∈ e' ∧ e' ≠ e := by
  classical
  have hcard : (G.incident v).card = 2 := by rw [← G.degree_def]; exact hdeg v hv
  have he_inc : e ∈ G.incident v := G.mem_incident_iff.mpr ⟨he, hve⟩
  have hcard1 : ((G.incident v).erase e).card = 1 := by
    rw [Finset.card_erase_of_mem he_inc, hcard]
  obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp hcard1
  refine ⟨e', ?_, ?_⟩
  · have hmem : e' ∈ (G.incident v).erase e := he'_eq.symm ▸ Finset.mem_singleton_self e'
    obtain ⟨hne, hinc⟩ := Finset.mem_erase.mp hmem
    obtain ⟨he'G, hve'⟩ := G.mem_incident_iff.mp hinc
    exact ⟨he'G, hve', hne⟩
  · intro e'' ⟨he''G, hve'', hne''⟩
    have hmem : e'' ∈ (G.incident v).erase e :=
      Finset.mem_erase.mpr ⟨hne'', G.mem_incident_iff.mpr ⟨he''G, hve''⟩⟩
    rw [he'_eq, Finset.mem_singleton] at hmem
    exact hmem

/-- Every nonempty 2-regular `PlanarGraph` contains a cycle of `≥ 2` edges whose union is a Jordan
curve disjoint from all remaining edges of `G`. -/
private theorem PlanarGraph.exists_one_cycle_of_deg_two (G : PlanarGraph)
    (hdeg : ∀ v ∈ G.verts, G.degree v = 2) (hne : G.edges.Nonempty) :
    ∃ E₀ : Finset (Set ℂ), E₀.Nonempty ∧ E₀ ⊆ G.edges ∧
      TauCeti.IsJordanCurve (⋃ e ∈ E₀, e) ∧
      (∃ v₁ ∈ G.verts, ∃ v₂ ∈ G.verts, v₁ ≠ v₂ ∧
        v₁ ∈ (⋃ e ∈ E₀, e) ∧ v₂ ∈ (⋃ e ∈ E₀, e)) ∧
      Disjoint (⋃ e ∈ E₀, e) (⋃ e ∈ G.edges \ E₀, e) := by
  classical
  -- Pick a starting edge `e₀` with distinct endpoints `v₀ ≠ v₁`.
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v₀, hv₀V, v₁, hv₁V, hv₀₁, γ₀, hγ₀, he₀_eq, he₀_V⟩ := G.edge_arc e₀ he₀
  -- Define a deterministic walk `(v n, e n)` starting from `(v₀, e₀)` where `e n` leads from `v n`
  -- to `v (n + 1)` and `e (n + 1)` is the unique other edge incident to `v (n + 1)`.
  have hstep : ∀ (p : {p : ℂ × Set ℂ // p.1 ∈ G.verts ∧ p.2 ∈ G.edges ∧ p.1 ∈ p.2}),
      ∃ q : {p : ℂ × Set ℂ // p.1 ∈ G.verts ∧ p.2 ∈ G.edges ∧ p.1 ∈ p.2},
        q.val.1 ≠ p.val.1 ∧ q.val.1 ∈ p.val.2 ∧ q.val.2 ≠ p.val.2 ∧
        p.val.2 ∩ (G.verts : Set ℂ) = {p.val.1, q.val.1} := fun ⟨⟨v, e⟩, hv, he, hve⟩ ↦ by
    obtain ⟨w, hwV, hvw, _, _, -, hinter⟩ := G.exists_oriented_edge he hv hve
    obtain ⟨e', ⟨he'G, hwe', hne'⟩, -⟩ := G.exists_unique_other_edge hdeg hwV he (by
      have : w ∈ ({v, w} : Set ℂ) := Or.inr rfl; exact (hinter.symm.subset this).1)
    exact ⟨⟨⟨w, e'⟩, hwV, he'G, hwe'⟩, hvw.symm, (hinter.symm.subset (Or.inr rfl)).1, hne', hinter⟩
  choose next hnext_ne hnext_mem hnext_edge hnext_inter using hstep
  let start : {p : ℂ × Set ℂ // p.1 ∈ G.verts ∧ p.2 ∈ G.edges ∧ p.1 ∈ p.2} :=
    ⟨⟨v₀, e₀⟩, hv₀V, he₀, he₀_eq ▸ γ₀.source_mem_range⟩
  let seq : ℕ → {p : ℂ × Set ℂ // p.1 ∈ G.verts ∧ p.2 ∈ G.edges ∧ p.1 ∈ p.2} :=
    fun n ↦ next^[n] start
  let vert : ℕ → ℂ := fun n ↦ (seq n).val.1
  let edge : ℕ → Set ℂ := fun n ↦ (seq n).val.2
  have hseq_succ : ∀ n, seq (n + 1) = next (seq n) := fun n ↦
    Function.iterate_succ_apply' next n start
  have hv_memV : ∀ n, vert n ∈ G.verts := fun n ↦ (seq n).property.1
  have he_memE : ∀ n, edge n ∈ G.edges := fun n ↦ (seq n).property.2.1
  have hv_on_e : ∀ n, vert n ∈ edge n := fun n ↦ (seq n).property.2.2
  have hnext_v_ne : ∀ n, vert (n + 1) ≠ vert n := fun n ↦ by
    simpa [vert, hseq_succ] using hnext_ne (seq n)
  have hnext_v_on_e : ∀ n, vert (n + 1) ∈ edge n := fun n ↦ by
    simpa [vert, edge, hseq_succ] using hnext_mem (seq n)
  have hnext_e_ne : ∀ n, edge (n + 1) ≠ edge n := fun n ↦ by
    simpa [edge, hseq_succ] using hnext_edge (seq n)
  have he_inter : ∀ n, edge n ∩ (G.verts : Set ℂ) = {vert n, vert (n + 1)} := fun n ↦ by
    simpa [vert, edge, hseq_succ] using hnext_inter (seq n)
  -- `vert` maps `ℕ` into the finite set `G.verts`, so there is a first repeat of a vertex!
  have hrepeat : ∃ n > 0, ∃ m < n, vert m = vert n := by
    by_contra hno; push Not at hno
    have hinj : Injective vert := fun a b hEq ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact (hno b (Nat.zero_lt_of_lt hlt) a hlt hEq).elim
      · rfl
      · exact (hno a (Nat.zero_lt_of_lt hgt) b hgt hEq.symm).elim
    have hinf : Set.Infinite (range vert) := Set.infinite_range_of_injective hinj
    exact hinf (G.verts.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hv_memV n))
  let L := Nat.find hrepeat
  have hL_spec : L > 0 ∧ ∃ m < L, vert m = vert L := Nat.find_spec hrepeat
  have hL_min : ∀ n < L, n > 0 → ∀ m < n, vert m ≠ vert n := fun n hn hpos m hm ↦ by
    intro hEq; exact Nat.find_min hrepeat hn ⟨hpos, m, hm, hEq⟩
  -- In fact, the unique `m < L` with `vert m = vert L` MUST be `m = 0`!
  -- Wait: if `m > 0`, then at `vert m = vert L`, the three edges `edge (m - 1)`, `edge m`,
  -- `edge (L - 1)` all meet `vert m`, and since `deg (vert m) = 2`, `edge (L - 1)` equals either
  -- `edge (m - 1)` or `edge m`, forcing `vert (L - 1) ∈ {vert (m - 1), vert (m + 1)}`.
  obtain ⟨m, hmL, hvmL⟩ := hL_spec.2
  have hm0 : m = 0 := by
    by_contra hm_pos
    have hm1 : 0 < m := Nat.pos_of_ne_zero hm_pos
    have hL1 : 0 < L := hL_spec.1
    have hLm1_lt : L - 1 < L := Nat.sub_lt hL1 one_pos
    have hLm1_pos : 0 < L - 1 := by
      have : m ≤ L - 1 := Nat.le_sub_one_of_lt hmL
      omega
    have heLm1_inc : edge (L - 1) ∈ G.incident (vert m) := by
      rw [G.mem_incident_iff]
      exact ⟨he_memE (L - 1),
        hvmL ▸ (by simpa [Nat.sub_add_cancel hL1] using hnext_v_on_e (L - 1))⟩
    have hem_inc : edge m ∈ G.incident (vert m) :=
      G.mem_incident_iff.mpr ⟨he_memE m, hv_on_e m⟩
    have hem1_inc : edge (m - 1) ∈ G.incident (vert m) :=
      G.mem_incident_iff.mpr ⟨he_memE (m - 1),
        by simpa [Nat.sub_add_cancel hm1] using hnext_v_on_e (m - 1)⟩
    have hne_mm1 : edge m ≠ edge (m - 1) := by
      simpa [Nat.sub_add_cancel hm1] using hnext_e_ne (m - 1)
    obtain ⟨e_u, -, huniq⟩ := G.exists_unique_other_edge hdeg (hv_memV m) (he_memE (m - 1))
      (by simpa [Nat.sub_add_cancel hm1] using hnext_v_on_e (m - 1))
    have hcases : edge (L - 1) = edge (m - 1) ∨ edge (L - 1) = edge m := by
      by_cases h1 : edge (L - 1) = edge (m - 1)
      · exact Or.inl h1
      · refine Or.inr
          ((huniq _ ⟨he_memE (L - 1), (G.mem_incident_iff.mp heLm1_inc).2, h1⟩).trans ?_)
        exact (huniq _ ⟨he_memE m, hv_on_e m, hne_mm1⟩).symm
    have hneL : vert L ≠ vert (L - 1) := by
      simpa [Nat.sub_add_cancel hL1] using hnext_v_ne (L - 1)
    have hm_lt_Lm1 : m < L - 1 := by
      have hm_le : m ≤ L - 1 := Nat.le_sub_one_of_lt hmL
      exact lt_of_le_of_ne hm_le fun hEq ↦ hneL (hvmL.symm.trans (congrArg vert hEq))
    rcases hcases with hEq | hEq
    · have hvLm1_mem : vert (L - 1) ∈ ({vert (m - 1), vert m} : Set ℂ) := by
        have h1 := he_inter (m - 1)
        rw [Nat.sub_add_cancel hm1, ← hEq] at h1
        exact h1.subset ⟨hv_on_e (L - 1), hv_memV (L - 1)⟩
      rcases hvLm1_mem with hvEq | hvEq
      · exact hL_min (L - 1) hLm1_lt hLm1_pos (m - 1) (by omega) hvEq.symm
      · exact hneL (hvmL.symm.trans hvEq.symm)
    · have hvLm1_mem : vert (L - 1) ∈ ({vert m, vert (m + 1)} : Set ℂ) := by
        have h1 := he_inter m
        rw [← hEq] at h1
        exact h1.subset ⟨hv_on_e (L - 1), hv_memV (L - 1)⟩
      rcases hvLm1_mem with hvEq | hvEq
      · exact hneL (hvmL.symm.trans hvEq.symm)
      · by_cases hEqIdx : m + 1 = L - 1
        · exact hnext_e_ne m (hEqIdx.symm ▸ hEq)
        · exact hL_min (L - 1) hLm1_lt hLm1_pos (m + 1) (by omega) hvEq.symm
  subst hm0
  -- Hence `vert 0 = vert L` with `L ≥ 2`, and `vert 0, ..., vert (L - 1)` are pairwise distinct!
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    exact (hnext_v_ne 0) (by rw [zero_add, ← hL1]; exact hvmL.symm)
  have hv_inj_lt : ∀ i < L, ∀ j < L, vert i = vert j → i = j := fun i hi j hj hEq ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hL_min j hj (Nat.zero_lt_of_lt hlt) i hlt hEq).elim
    · rfl
    · exact (hL_min i hi (Nat.zero_lt_of_lt hgt) j hgt hEq.symm).elim
  have he_inj_lt : ∀ i < L, ∀ j < L, edge i = edge j → i = j := fun i hi j hj hEq ↦ by
    have hpair : ({vert i, vert (i + 1)} : Set ℂ) = {vert j, vert (j + 1)} := by
      rw [← he_inter i, ← he_inter j, hEq]
    have hvi : vert i ∈ ({vert j, vert (j + 1)} : Set ℂ) := hpair.subset (Or.inl rfl)
    rcases hvi with h1 | h2
    · exact hv_inj_lt i hi j hj h1
    · by_cases hj1 : j + 1 = L
      · have hi0 : i = 0 := hv_inj_lt i hi 0 (by omega) (h2.trans (hj1 ▸ hvmL.symm))
        subst hi0
        have hv1 : vert 1 ∈ ({vert j, vert (j + 1)} : Set ℂ) := hpair.subset (Or.inr rfl)
        rcases hv1 with h3 | h4
        · have hj_eq : j = 1 := (hv_inj_lt 1 (by omega) j hj h3).symm
          exact (hnext_e_ne 0 (by rw [zero_add, ← hj_eq]; exact hEq.symm)).elim
        · exact (hnext_v_ne 0 (h4.trans (hj1 ▸ hvmL.symm))).elim
      · have hij : i = j + 1 := hv_inj_lt i hi (j + 1) (by omega) h2
        exact (hnext_e_ne j (hij ▸ hEq)).elim
  have hpath_build : ∀ k : ℕ, 1 ≤ k → k ≤ L - 1 →
      ∃ α : Path (vert 0) (vert k), Injective α ∧
        range α = ⋃ i : Fin k, edge i.val := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0' : m = 0
      · subst hm0'
        obtain ⟨w, _, hvw0, γ, hγ, hrange, hinter⟩ :=
          G.exists_oriented_edge (he_memE 0) (hv_memV 0) (hv_on_e 0)
        have hw1 : w = vert 1 := by
          have hpair := hinter.symm.trans (he_inter 0)
          exact (hpair.subset (Or.inr rfl)).resolve_left hvw0.symm
        refine ⟨γ.cast rfl hw1.symm, hγ, ?_⟩
        ext z; simp only [Path.cast_coe, hrange, mem_iUnion]
        constructor
        · intro hz; exact ⟨⟨0, Nat.zero_lt_one⟩, hz⟩
        · rintro ⟨⟨i, hi⟩, hz⟩
          have hi0 : i = 0 := by omega
          simpa [hi0] using hz
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0'
        obtain ⟨α, hα_inj, hα_range⟩ := ih hm1 (by omega)
        obtain ⟨w, _, hvw, γ, hγ, hrange, hinter⟩ :=
          G.exists_oriented_edge (he_memE m) (hv_memV m) (hv_on_e m)
        have hw_eq : w = vert (m + 1) := by
          have hpair := hinter.symm.trans (he_inter m)
          have hw_mem : w ∈ ({vert m, vert (m + 1)} : Set ℂ) := hpair.subset (Or.inr rfl)
          exact hw_mem.resolve_left hvw.symm
        let γ' : Path (vert m) (vert (m + 1)) := γ.cast rfl hw_eq.symm
        have hγ'_range : range γ' = edge m := hrange
        have hinter_single : range α ∩ range γ' = {vert m} := by
          refine Subset.antisymm ?_ (singleton_subset_iff.mpr
            ⟨α.target_mem_range, γ'.source_mem_range⟩)
          rintro z ⟨hzα, hzγ'⟩
          rw [hα_range] at hzα; rw [hγ'_range] at hzγ'
          obtain ⟨⟨i, hi⟩, hzi⟩ := mem_iUnion.mp hzα
          have hne_em : edge i ≠ edge m := fun h ↦
            hi.ne (he_inj_lt i (by omega) m (by omega) h)
          have hzV : z ∈ (G.verts : Set ℂ) := G.edge_disj (edge i) (he_memE i)
            (edge m) (he_memE m) hne_em ⟨hzi, hzγ'⟩
          have hz_i : z ∈ ({vert i, vert (i + 1)} : Set ℂ) := (he_inter i).subset ⟨hzi, hzV⟩
          have hz_m : z ∈ ({vert m, vert (m + 1)} : Set ℂ) := (he_inter m).subset ⟨hzγ', hzV⟩
          rcases hz_m with rfl | rfl
          · exact mem_singleton_iff.mpr rfl
          · exfalso
            rcases hz_i with hEq | hEq
            · exact (by omega : m + 1 ≠ i) (hv_inj_lt (m + 1) (by omega) i (by omega) hEq)
            · exact (by omega : m + 1 ≠ i + 1)
                (hv_inj_lt (m + 1) (by omega) (i + 1) (by omega) hEq)
        refine ⟨α.trans γ', Path.injective_trans hα_inj hγ hinter_single, ?_⟩
        rw [Path.trans_range, hα_range, hγ'_range]
        ext z; simp only [mem_union, mem_iUnion]
        constructor
        · rintro (⟨⟨i, hi⟩, hzi⟩ | hzm)
          · exact ⟨⟨i, Nat.lt_succ_of_lt hi⟩, hzi⟩
          · exact ⟨⟨m, Nat.lt_succ_self m⟩, hzm⟩
        · rintro ⟨⟨i, hi⟩, hzi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inl ⟨⟨i, hlt⟩, hzi⟩
          · exact Or.inr hzi
  obtain ⟨α, hα_inj, hα_range⟩ := hpath_build (L - 1) (by omega) le_rfl
  obtain ⟨w, _, hvw, γ_last, hγ_last, hlast_range, hlast_inter⟩ :=
    G.exists_oriented_edge (he_memE (L - 1)) (hv_memV (L - 1)) (hv_on_e (L - 1))
  have hw0 : w = vert 0 := by
    have hpair := hlast_inter.symm.trans (he_inter (L - 1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L), ← hvmL] at hpair
    exact (hpair.subset (Or.inr rfl)).resolve_left hvw.symm
  let β : Path (vert 0) (vert (L - 1)) := (γ_last.cast rfl hw0.symm).symm
  have hβ_inj : Injective β := Path.injective_symm_iff.mpr hγ_last
  have hβ_range : range β = edge (L - 1) := by
    simpa [β] using γ_last.symm_range.trans hlast_range
  have hmeet : range α ∩ range β = {vert 0, vert (L - 1)} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨α.source_mem_range, β.source_mem_range⟩
      · exact ⟨α.target_mem_range, β.target_mem_range⟩)
    rintro z ⟨hzα, hzβ⟩
    rw [hα_range] at hzα; rw [hβ_range] at hzβ
    obtain ⟨⟨i, hi⟩, hzi⟩ := mem_iUnion.mp hzα
    have hne_e : edge i ≠ edge (L - 1) := fun h ↦
      hi.ne (he_inj_lt i (by omega) (L - 1) (by omega) h)
    have hzV : z ∈ (G.verts : Set ℂ) := G.edge_disj (edge i) (he_memE i)
      (edge (L - 1)) (he_memE (L - 1)) hne_e ⟨hzi, hzβ⟩
    have hz_last : z ∈ ({vert (L - 1), vert 0} : Set ℂ) := by
      have h1 := he_inter (L - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L), ← hvmL] at h1
      exact h1.subset ⟨hzβ, hzV⟩
    exact hz_last.elim Or.inr Or.inl
  let E₀ : Finset (Set ℂ) := Finset.image (fun i : Fin L ↦ edge i.val) Finset.univ
  have hE₀_ne : E₀.Nonempty :=
    ⟨edge 0, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  have hE₀_sub : E₀ ⊆ G.edges := fun e he ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he; exact he_memE i.val
  have hE₀_union : (⋃ e ∈ E₀, e) = range α ∪ range β := by
    rw [hα_range, hβ_range]
    ext z; simp only [E₀, mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, hzi⟩
      by_cases hlast : i = L - 1
      · exact Or.inr (hlast ▸ hzi)
      · exact Or.inl ⟨⟨i, by omega⟩, hzi⟩
    · rintro (⟨⟨i, hi⟩, hzi⟩ | hzL)
      · exact ⟨edge i, ⟨⟨i, by omega⟩, rfl⟩, hzi⟩
      · exact ⟨edge (L - 1), ⟨⟨L - 1, by omega⟩, rfl⟩, hzL⟩
  have hC_jordan : TauCeti.IsJordanCurve (⋃ e ∈ E₀, e) :=
    hE₀_union ▸ TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα_inj hβ_inj hmeet
  -- Disjointness from all remaining edges `G.edges \ E₀`: every vertex `vert k` (`k < L`) already
  -- has BOTH its incident edges (`edge ((k + L - 1) % L)` and `edge k`) inside `E₀`!
  have hdisj : Disjoint (⋃ e ∈ E₀, e) (⋃ e ∈ G.edges \ E₀, e) := by
    rw [disjoint_left]
    intro z hz0 hzrest
    obtain ⟨e₁, he₁E₀, hze₁⟩ := mem_iUnion₂.mp hz0
    obtain ⟨e₂, he₂rest, hze₂⟩ := mem_iUnion₂.mp hzrest
    obtain ⟨he₂G, he₂not⟩ := Finset.mem_sdiff.mp he₂rest
    have hne12 : e₁ ≠ e₂ := fun h ↦ he₂not (h ▸ he₁E₀)
    have hzV : z ∈ (G.verts : Set ℂ) := G.edge_disj e₁ (hE₀_sub he₁E₀) e₂ he₂G hne12 ⟨hze₁, hze₂⟩
    obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp he₁E₀
    have hz_pair : z ∈ ({vert i, vert (i + 1)} : Set ℂ) := (he_inter i).subset ⟨hze₁, hzV⟩
    -- Either way `z = vert k` for some `k < L`.
    have hex_k : ∃ k : Fin L, z = vert k.val := by
      rcases hz_pair with rfl | rfl
      · exact ⟨⟨i, hi⟩, rfl⟩
      · by_cases hi1 : i + 1 = L
        · exact ⟨⟨0, by omega⟩, by rw [hi1, ← hvmL]⟩
        · exact ⟨⟨i + 1, by omega⟩, rfl⟩
    obtain ⟨⟨k, hk⟩, rfl⟩ := hex_k
    let k_prev : ℕ := if k = 0 then L - 1 else k - 1
    have hk_prev_lt : k_prev < L := by dsimp only [k_prev]; split_ifs <;> omega
    have hk_prev_on : vert k ∈ edge k_prev := by
      dsimp only [k_prev]; split_ifs with hk0
      · subst hk0; rw [hvmL]
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ L)] using hnext_v_on_e (L - 1)
      · simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using hnext_v_on_e (k - 1)
    have hk_prev_ne : edge k ≠ edge k_prev := by
      dsimp only [k_prev]; split_ifs with hk0
      · subst hk0
        exact fun h ↦ (by omega : 0 ≠ L - 1) (he_inj_lt 0 (by omega) (L - 1) (by omega) h)
      · simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using hnext_e_ne (k - 1)
    have he₂_ne_prev : e₂ ≠ edge k_prev := fun h ↦
      he₂not (h ▸ Finset.mem_image.mpr ⟨⟨k_prev, hk_prev_lt⟩, Finset.mem_univ _, rfl⟩)
    have he₂_ne_cur : e₂ ≠ edge k := fun h ↦
      he₂not (h ▸ Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨e_u, -, huniq⟩ :=
      G.exists_unique_other_edge hdeg (hv_memV k) (he_memE k_prev) hk_prev_on
    exact he₂_ne_cur ((huniq _ ⟨he₂G, hze₂, he₂_ne_prev⟩).trans
      (huniq _ ⟨he_memE k, hv_on_e k, hk_prev_ne⟩).symm)
  refine ⟨E₀, hE₀_ne, hE₀_sub, hC_jordan, ?_, hdisj⟩
  refine ⟨vert 0, hv_memV 0, vert (L - 1), hv_memV (L - 1), ?_, ?_, ?_⟩
  · exact fun h ↦ (by omega : 0 ≠ L - 1) (hv_inj_lt 0 (by omega) (L - 1) (by omega) h)
  · rw [hE₀_union]; exact Or.inl α.source_mem_range
  · rw [hE₀_union]; exact Or.inl α.target_mem_range

/-- Every 2-regular `PlanarGraph` partitions into a finite family of pairwise-disjoint Jordan
curves, each a union of edges of `G` containing at least two vertices. -/
theorem exists_cycle_decomposition_of_deg_two (G : PlanarGraph)
    (hdeg : ∀ v ∈ G.verts, G.degree v = 2) :
    ∃ (r : ℕ) (E : Fin r → Finset (Set ℂ)),
      (∀ i, (E i).Nonempty) ∧
      (∀ i, E i ⊆ G.edges) ∧
      (Pairwise fun i j ↦ Disjoint (⋃ e ∈ E i, e) (⋃ e ∈ E j, e)) ∧
      (∀ i, TauCeti.IsJordanCurve (⋃ e ∈ E i, e)) ∧
      (∀ i, ∃ v₁ ∈ G.verts, ∃ v₂ ∈ G.verts, v₁ ≠ v₂ ∧
        v₁ ∈ (⋃ e ∈ E i, e) ∧ v₂ ∈ (⋃ e ∈ E i, e)) ∧
      (∀ e ∈ G.edges, ∃ i, e ∈ E i) ∧
      (G.locus = ⋃ i : Fin r, ⋃ e ∈ E i, e) := by
  classical
  -- Strong induction on `G.edges.card`.
  have hmain : ∀ n : ℕ, ∀ H : PlanarGraph, H.edges.card = n →
      (∀ v ∈ H.verts, H.degree v = 2) →
      ∃ (r : ℕ) (E : Fin r → Finset (Set ℂ)),
        (∀ i, (E i).Nonempty) ∧
        (∀ i, E i ⊆ H.edges) ∧
        (Pairwise fun i j ↦ Disjoint (⋃ e ∈ E i, e) (⋃ e ∈ E j, e)) ∧
        (∀ i, TauCeti.IsJordanCurve (⋃ e ∈ E i, e)) ∧
        (∀ i, ∃ v₁ ∈ H.verts, ∃ v₂ ∈ H.verts, v₁ ≠ v₂ ∧
          v₁ ∈ (⋃ e ∈ E i, e) ∧ v₂ ∈ (⋃ e ∈ E i, e)) ∧
        (∀ e ∈ H.edges, ∃ i, e ∈ E i) ∧
        (H.locus = ⋃ i : Fin r, ⋃ e ∈ E i, e) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hcard hHdeg
      by_cases hemp : H.edges = ∅
      · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          fun i ↦ i.elim0, fun i ↦ i.elim0, fun e he ↦ by simp [hemp] at he, ?_⟩
        rw [PlanarGraph.locus_def, hemp]; simp
      · have hne : H.edges.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
        obtain ⟨E₀, hE₀_ne, hE₀_sub, hC₀, hverts₀, hdisj₀⟩ :=
          H.exists_one_cycle_of_deg_two hHdeg hne
        -- Build the residual 2-regular `PlanarGraph` on `H.edges \ E₀`.
        let E_rem : Finset (Set ℂ) := H.edges \ E₀
        let V_rem : Finset ℂ := H.verts.filter (fun v ↦ v ∉ (⋃ e ∈ E₀, e))
        have hE_rem_disj_C₀ : ∀ e ∈ E_rem, Disjoint e (⋃ e' ∈ E₀, e') := fun e he ↦
          (hdisj₀.mono_right (show e ⊆ ⋃ e' ∈ H.edges \ E₀, e' from
            fun z hz ↦ mem_iUnion₂.mpr ⟨e, he, hz⟩)).symm
        let H_rem : PlanarGraph :=
          { verts := V_rem
            edges := E_rem
            edge_arc := fun e he ↦ by
              have heH : e ∈ H.edges := (Finset.mem_sdiff.mp he).1
              obtain ⟨a, haV, b, hbV, hab, γ, hγ, rfl, hinter⟩ := H.edge_arc e heH
              have ha_rem : a ∈ V_rem := Finset.mem_filter.mpr ⟨haV, fun ha0 ↦
                disjoint_left.mp (hE_rem_disj_C₀ _ he) γ.source_mem_range ha0⟩
              have hb_rem : b ∈ V_rem := Finset.mem_filter.mpr ⟨hbV, fun hb0 ↦
                disjoint_left.mp (hE_rem_disj_C₀ _ he) γ.target_mem_range hb0⟩
              refine ⟨a, ha_rem, b, hb_rem, hab, γ, hγ, rfl, ?_⟩
              ext z; simp only [mem_inter_iff, Finset.mem_coe, V_rem, Finset.mem_filter]
              constructor
              · rintro ⟨hz, hzV, -⟩; exact hinter.subset ⟨hz, hzV⟩
              · intro hzab
                have ⟨hz, hzV⟩ := hinter.symm.subset hzab
                exact ⟨hz, hzV, fun hz0 ↦ disjoint_left.mp (hE_rem_disj_C₀ _ he) hz hz0⟩
            edge_disj := fun e₁ he₁ e₂ he₂ hne' z ⟨hz1, hz2⟩ ↦ by
              have hzV := H.edge_disj e₁ (Finset.mem_sdiff.mp he₁).1 e₂ (Finset.mem_sdiff.mp he₂).1
                hne' ⟨hz1, hz2⟩
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hzV, fun hz0 ↦
                disjoint_left.mp (hE_rem_disj_C₀ e₁ he₁) hz1 hz0⟩)
            vert_mem_edge := fun v hv ↦ by
              obtain ⟨hvV, hvnot0⟩ := Finset.mem_filter.mp hv
              obtain ⟨e, heH, hve⟩ := H.vert_mem_edge v hvV
              refine ⟨e, Finset.mem_sdiff.mpr ⟨heH, fun he0 ↦
                hvnot0 (mem_iUnion₂.mpr ⟨e, he0, hve⟩)⟩, hve⟩ }
        have hH_rem_deg : ∀ v ∈ H_rem.verts, H_rem.degree v = 2 := fun v hv ↦ by
          obtain ⟨hvV, hvnot0⟩ := Finset.mem_filter.mp hv
          have hinc_eq : H_rem.incident v = H.incident v := by
            ext e; simp only [PlanarGraph.mem_incident_iff, H_rem, E_rem, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
              ⟨⟨h1, fun he0 ↦ hvnot0 (mem_iUnion₂.mpr ⟨e, he0, h2⟩)⟩, h2⟩⟩
          rw [PlanarGraph.degree_def, hinc_eq, ← PlanarGraph.degree_def]
          exact hHdeg v hvV
        have hcard_lt : H_rem.edges.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hE₀_sub hE₀_ne)
        obtain ⟨r', E', hE'_ne, hE'_sub, hE'_disj, hE'_jord, hE'_verts, hE'_cov, hE'_loc⟩ :=
          ih H_rem.edges.card hcard_lt H_rem rfl hH_rem_deg
        let E_all : Fin (r' + 1) → Finset (Set ℂ) := Fin.cons E₀ E'
        have hE_all_sub : ∀ i, E_all i ⊆ H.edges := Fin.cases hE₀_sub fun j ↦
          (hE'_sub j).trans Finset.sdiff_subset
        refine ⟨r' + 1, E_all, Fin.cases hE₀_ne hE'_ne, hE_all_sub, ?_,
          Fin.cases hC₀ hE'_jord, ?_, ?_, ?_⟩
        · intro i j hij
          refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
          · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j hij
            exact hdisj₀.mono_right (fun z hz ↦ by
              obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
              exact mem_iUnion₂.mpr ⟨e, hE'_sub j' he, hze⟩)
          · refine Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij
            · exact (hdisj₀.mono_right (fun z hz ↦ by
                obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
                exact mem_iUnion₂.mpr ⟨e, hE'_sub i' he, hze⟩)).symm
            · exact hE'_disj (fun h ↦ hij' (congrArg Fin.succ h))
        · refine Fin.cases hverts₀ fun j ↦ ?_
          obtain ⟨v₁, hv₁, v₂, hv₂, hne12, h1, h2⟩ := hE'_verts j
          exact ⟨v₁, (Finset.mem_filter.mp hv₁).1, v₂, (Finset.mem_filter.mp hv₂).1, hne12, h1, h2⟩
        · intro e he
          by_cases he0 : e ∈ E₀
          · exact ⟨0, he0⟩
          · obtain ⟨j, hj⟩ := hE'_cov e (Finset.mem_sdiff.mpr ⟨he, he0⟩)
            exact ⟨j.succ, hj⟩
        · rw [PlanarGraph.locus_def]
          ext z; simp only [mem_iUnion, exists_prop]
          constructor
          · rintro ⟨e, heH, hze⟩
            by_cases he0 : e ∈ E₀
            · exact ⟨0, e, he0, hze⟩
            · obtain ⟨j, hj⟩ := hE'_cov e (Finset.mem_sdiff.mpr ⟨heH, he0⟩)
              exact ⟨j.succ, e, hj, hze⟩
          · rintro ⟨i, e, hei, hze⟩
            exact ⟨e, hE_all_sub i hei, hze⟩
  exact hmain G.edges.card G rfl hdeg

/-- Splitting a Jordan curve `C` composed of edges `E_c ⊆ G.edges` at two distinct vertices
`p, q ∈ G.verts ∩ C` decomposes `C` into two injective paths `α₁, α₂ : Path p q` meeting solely
at `{p, q}`, with each edge of `E_c` contained in `range α₁` or `range α₂`. -/
theorem exists_two_arcs_of_cycle_verts (G : PlanarGraph) {E_c : Finset (Set ℂ)}
    (hE_sub : E_c ⊆ G.edges) (hC : TauCeti.IsJordanCurve (⋃ e ∈ E_c, e))
    {p q : ℂ} (hpV : p ∈ G.verts) (hqV : q ∈ G.verts) (hpq : p ≠ q)
    (hpC : p ∈ (⋃ e ∈ E_c, e)) (hqC : q ∈ (⋃ e ∈ E_c, e)) :
    ∃ (α₁ α₂ : Path p q), Injective α₁ ∧ Injective α₂ ∧
      range α₁ ∪ range α₂ = (⋃ e ∈ E_c, e) ∧
      range α₁ ∩ range α₂ = {p, q} ∧
      ∀ e ∈ E_c, e ⊆ range α₁ ∨ e ⊆ range α₂ := by
  let C : Set ℂ := ⋃ e ∈ E_c, e
  obtain ⟨α₁, α₂, hα₁_inj, hα₂_inj, hunion, hinter⟩ :=
    hC.exists_injective_path_range_union_eq_and_inter_eq_pair hpC hqC hpq
  refine ⟨α₁, α₂, hα₁_inj, hα₂_inj, hunion, hinter, fun e he ↦ ?_⟩
  have he_sub_C : e ⊆ C := fun z hz ↦ mem_iUnion₂.mpr ⟨e, he, hz⟩
  have hopen_conn : IsConnected (e \ (G.verts : Set ℂ)) := by
    obtain ⟨a, -, b, -, -, γ, hγ, rfl, hγV⟩ := G.edge_arc e (hE_sub he)
    have hEq : range γ \ (G.verts : Set ℂ) = γ '' Ioo (0 : I) 1 := by
      rw [← sdiff_self_inter, hγV, Path.image_Ioo_eq_range_sdiff_endpoints hγ]
    rw [hEq]; exact (isConnected_Ioo zero_lt_one).image γ γ.continuous.continuousOn
  have hdisj_int : Disjoint (e \ (G.verts : Set ℂ)) (range α₁ ∩ range α₂) := by
    rw [hinter, disjoint_left]; rintro z ⟨-, hzV⟩ (rfl | rfl)
    · exact hzV hpV
    · exact hzV hqV
  have hsplit : e \ (G.verts : Set ℂ) ⊆ range α₁ ∨ e \ (G.verts : Set ℂ) ⊆ range α₂ := by
    by_contra hnot; push Not at hnot
    obtain ⟨z₁, hz₁, hz₁not⟩ := not_subset.mp hnot.1
    obtain ⟨z₂, hz₂, hz₂not⟩ := not_subset.mp hnot.2
    have hcov2 : e \ (G.verts : Set ℂ) ⊆ (range α₁)ᶜ ∪ (range α₂)ᶜ := fun z hz ↦ by
      by_contra hboth
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hboth
      exact disjoint_left.mp hdisj_int hz hboth
    obtain ⟨w, hw, hw1, hw2⟩ := hopen_conn.isPreconnected (range α₁)ᶜ (range α₂)ᶜ
      (isCompact_range α₁.continuous).isClosed.isOpen_compl
      (isCompact_range α₂.continuous).isClosed.isOpen_compl hcov2
      ⟨z₁, hz₁, hz₁not⟩ ⟨z₂, hz₂, hz₂not⟩
    exact (hunion.symm.subset (he_sub_C hw.1)).elim hw1 hw2
  rcases hsplit with h1 | h2
  · left; rw [← G.closure_edge_sdiff_verts (hE_sub he)]
    exact (isCompact_range α₁.continuous).isClosed.closure_subset_iff.mpr h1
  · right; rw [← G.closure_edge_sdiff_verts (hE_sub he)]
    exact (isCompact_range α₂.continuous).isClosed.closure_subset_iff.mpr h2

end Homeomorph.MappingClassGroup
