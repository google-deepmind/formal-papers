/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Geodesic Distance Sums, Barbell Graphs, and Normalized Distance Laplacian Lower Bounds

This module provides reusable connected-graph diameter and geodesic distance-sum infrastructure
together with canonical barbell graphs `SimpleGraph.barbellGraph` ($B(k_1, p, k_2)$) and
clique–path–clique graphs `SimpleGraph.cliquePathClique` ($KPK_{n_1,n_2,n_3}$), establishing exact
connectivity, isomorphism classification, metric lower/upper distance bounds, and the
$\Omega(1/\sqrt{n})$ spectral-radius lower bound `2 - 16 / √n ≤ ρ(G)`.

## Main declarations

- **Connected diameters & geodesic distance sums (`SimpleGraph`)**:
  `Connected.exists_walk_length_eq_diam`, `Connected.diam_le_card_sub_one`, `Connected.diam_pos`,
  `Connected.transmission_le_card_sub_one_mul_diam`, `Connected.transmission_le_card_mul_diam`,
  `dist_getVert_eq_sub_of_length_eq_dist`, `sum_dist_ge_of_subset_geodesic_support`,
  `sum_dist_ge_sq_div_eight_of_subset_geodesic_support`,
  `sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support`,
  `Connected.sum_dist_ge_sq_div_eight_of_subset_geodesic_support`,
  `Connected.sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support`.
- **Canonical barbell and clique–path–clique graphs (`SimpleGraph`)**:
  `barbellGraph`, `barbellGraph_def`, `barbellGraphSwapIso`, `connected_barbellGraph`,
  `barbellGraph_dist_inl_inr_inr_ge`, `two_sub_normDistLapSpectralRadius_barbellGraph_le`,
  `normDistLapSpectralRadius_barbellGraph_ge`, `cliquePathClique`, `cliquePathClique_def`,
  `connected_cliquePathClique`, `cliquePathCliqueIsoBarbellGraph`,
  `exists_connected_barbell_normDistLapSpectralRadius_ge`, and concrete benchmark witnesses.
- **Extremal spectral maximum & Reinhart's barbell conjecture (`SimpleGraph`)**:
  `connectedNormDistLapSpectralRadiusSet`, `maxNormDistLapSpectralRadius`,
  `two_sub_maxNormDistLapSpectralRadius_le`, `tendsto_maxNormDistLapSpectralRadius_atTop`,
  `maxNormDistLapSpectralRadius_two`, `exists_cliquePathClique_maxNormDistLapSpectralRadius_two`,
  `IsExtremalNormDistLap`, `exists_isExtremalNormDistLap`, `isExtremalNormDistLap_iff_forall`,
  `IsExtremalNormDistLap.iso_iff`, `ReinhartMaxBarbellConjecture`,
  `reinhartMaxBarbellConjecture_iff`.

## References

* Jacob Johnston, Michael Tait, *Extremal values for the spectral radius of the normalized
  distance Laplacian*, arXiv:2302.11459 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Connected Graph Diameters, Transmissions, and Geodesic Subset Distance Sums -/

section GeodesicAndDiam

variable {V : Type*}

/-- Every connected simple graph contains a shortest path realizing `G.diam` (defaulting to `0`
when infinite). -/
theorem Connected.exists_walk_length_eq_diam {G : SimpleGraph V} (hG : G.Connected) :
    ∃ u v : V, ∃ p : G.Walk u v, p.length = G.diam ∧ p.IsPath := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  exact ⟨u, v, p, hp.trans huv, p.isPath_of_length_eq_dist hp⟩

/-- The diameter of a finite connected simple graph is at most `|V| - 1`. -/
theorem Connected.diam_le_card_sub_one [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.diam ≤ Fintype.card V - 1 := by
  obtain ⟨_, _, p, hlen, hpath⟩ := hG.exists_walk_length_eq_diam
  have hlt := hpath.length_lt
  omega

/-- A finite connected graph on a nontrivial vertex type has strictly positive diameter. -/
theorem Connected.diam_pos [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < G.diam := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact lt_of_lt_of_le (hG.pos_dist_of_ne huv)
    (dist_le_diam (G.connected_iff_ediam_ne_top.mp hG))

/-- In a finite connected simple graph, every vertex transmission is at most `(|V| - 1) * diam`. -/
theorem Connected.transmission_le_card_sub_one_mul_diam [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    G.transmission u ≤ (Fintype.card V - 1) * G.diam := by
  classical
  have he : G.ediam ≠ ⊤ := have := hG.nonempty; G.connected_iff_ediam_ne_top.mp hG
  calc G.transmission u
      = ∑ v ∈ Finset.univ, G.dist u v := G.transmission_def u
    _ = ∑ v ∈ Finset.univ.erase u, G.dist u v + G.dist u u := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    _ = ∑ v ∈ Finset.univ.erase u, G.dist u v := by simp
    _ ≤ ∑ _v ∈ Finset.univ.erase u, G.diam :=
        Finset.sum_le_sum fun v _ ↦ dist_le_diam he
    _ = (Fintype.card V - 1) * G.diam := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          smul_eq_mul]

/-- In a finite connected simple graph, every vertex transmission is at most `|V| * diam`. -/
theorem Connected.transmission_le_card_mul_diam [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    G.transmission u ≤ Fintype.card V * G.diam :=
  (hG.transmission_le_card_sub_one_mul_diam u).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Along a shortest walk `p : G.Walk u₀ v₀`, distances between indexed vertices equal index
differences. -/
theorem dist_getVert_eq_sub_of_length_eq_dist {G : SimpleGraph V} {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have heq : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  have hsub : ((p.drop i).take (j - i)).IsSubwalk p :=
    ((p.drop i).isSubwalk_take (j - i)).trans (p.isSubwalk_drop i)
  have hlen := SimpleGraph.length_eq_dist_of_subwalk hp (hsub.copy rfl heq rfl rfl)
  rw [Walk.length_copy, Walk.take_length, Walk.drop_length, min_eq_left (by omega)] at hlen
  exact hlen.symm

private def natDist (a b : ℕ) : ℕ := a - b + (b - a)

private lemma nat_sq_sub_mod_two_eq_two_mul_sum_dist_rev (k : ℕ) :
    k ^ 2 - k % 2 = 2 * ∑ a : Fin k, natDist a.val (k - 1 - a.val) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [natDist]
  | more k ih _ =>
    have hsplit : ∑ a : Fin (k + 2), natDist a.val (k + 2 - 1 - a.val) =
        natDist 0 (k + 1) +
          (∑ i : Fin k, natDist (i.val + 1) (k - i.val)) + natDist (k + 1) 0 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]
      have hmid : ∑ i : Fin k, natDist (i.val + 1) (k + 2 - 1 - (i.val + 1)) =
          ∑ i : Fin k, natDist (i.val + 1) (k - i.val) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show k + 2 - 1 - (i.val + 1) = k - i.val by omega]
      have h0 : natDist 0 (k + 2 - 1 - 0) = natDist 0 (k + 1) := by
        rw [show k + 2 - 1 - 0 = k + 1 by omega]
      have hlast : natDist (k + 1) (k + 2 - 1 - (k + 1)) = natDist (k + 1) 0 := by
        rw [show k + 2 - 1 - (k + 1) = 0 by omega]
      rw [h0, hmid, hlast]
    have hshift : ∑ i : Fin k, natDist (i.val + 1) (k - i.val) =
        ∑ i : Fin k, natDist i.val (k - 1 - i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.val < k := i.isLt
      simp only [natDist]
      omega
    have h0 : natDist 0 (k + 1) = k + 1 := by simp [natDist]
    have h1 : natDist (k + 1) 0 = k + 1 := by simp [natDist]
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    have hsq_ge : k % 2 ≤ k ^ 2 := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hmod_le : k % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt k two_pos)
        have h1_le : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (Nat.pos_of_ne_zero hk)
        omega
    rw [hsplit, hshift, h0, h1, hmod]
    have hmul : 2 * (k + 1 + ∑ x : Fin k, natDist x.val (k - 1 - x.val) + (k + 1)) =
        4 * k + 4 + 2 * ∑ x : Fin k, natDist x.val (k - 1 - x.val) := by ring
    rw [hmul, ← ih]
    zify [hsq_ge, show k % 2 ≤ (k + 2) ^ 2 by nlinarith]
    ring

private lemma strictMono_sub_le_val {k : ℕ} {g : Fin k → ℕ} (hg : StrictMono g)
    {a b : Fin k} (hab : a ≤ b) : b.val - a.val ≤ g b - g a := by
  have hadd : ∀ d : ℕ, ∀ x : Fin k, (hx : x.val + d < k) →
      d ≤ g ⟨x.val + d, hx⟩ - g x := by
    intro d
    induction d with
    | zero => intro _ _; simp
    | succ d ih =>
      intro x hx
      have hx' : x.val + d < k := by omega
      have hlt : g ⟨x.val + d, hx'⟩ < g ⟨x.val + (d + 1), hx⟩ :=
        hg (Fin.lt_def.mpr (by dsimp; omega))
      have ihx := ih x hx'
      have hmono : g x ≤ g ⟨x.val + d, hx'⟩ :=
        hg.monotone (Fin.le_def.mpr (by dsimp; omega))
      omega
  have hex : ∃ d : ℕ, a.val + d = b.val := ⟨b.val - a.val, Nat.add_sub_of_le hab⟩
  obtain ⟨d, hd⟩ := hex
  have hbd : a.val + d < k := hd ▸ b.isLt
  have hres := hadd d a hbd
  have hb_eq : (⟨a.val + d, hbd⟩ : Fin k) = b := Fin.ext hd
  rw [hb_eq] at hres
  omega

/-- Lower bound on the sum of distances from any vertex `v` to a subset `S` of vertices lying on a
geodesic walk `p`: `|S| ^ 2 - |S| % 2 ≤ 4 * ∑ x ∈ S, G.dist v x`. -/
theorem sum_dist_ge_of_subset_geodesic_support {G : SimpleGraph V} {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {S : Finset V}
    (hS : ∀ x ∈ S, x ∈ p.support) (v : V) (hr : ∀ x ∈ S, G.Reachable v x) :
    S.card ^ 2 - S.card % 2 ≤ 4 * ∑ x ∈ S, G.dist v x := by
  classical
  let f : Fin (p.length + 1) → V := fun i ↦ p.getVert i.val
  have hfnodup := (p.isPath_of_length_eq_dist hp).support_nodup
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hi : i.val < p.support.length := by rw [Walk.length_support]; exact i.isLt
    have hj : j.val < p.support.length := by rw [Walk.length_support]; exact j.isLt
    have heq : p.support[i.val] = p.support[j.val] := by
      simpa only [Walk.support_getElem_eq_getVert] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hfnodup).mp heq)
  let I : Finset (Fin (p.length + 1)) := Finset.univ.filter fun i ↦ f i ∈ S
  have hImap : I.image f = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hS x hx)
      have hi' : i < p.length + 1 := by rw [← Walk.length_support]; exact hi
      exact ⟨⟨i, hi'⟩, by simpa [f, Walk.support_getElem_eq_getVert] using hx,
        by simp [f, Walk.support_getElem_eq_getVert]⟩
  have hIcard : I.card = S.card := by
    rw [← hImap, Finset.card_image_of_injective _ hf_inj]
  have hsum_eq : ∑ x ∈ S, G.dist v x = ∑ i ∈ I, G.dist v (f i) := by
    conv_lhs => rw [← hImap]
    exact Finset.sum_image fun a _ b _ hab ↦ hf_inj hab
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  have hg_mono : StrictMono (fun a : Fin I.card ↦ (e a).val.val) := fun a b hab ↦
    Fin.lt_def.mp (Subtype.coe_lt_coe.mpr (e.strictMono hab))
  have hpair_dist : ∀ a b : Fin I.card,
      natDist a.val b.val ≤ G.dist (f (e a).val) (f (e b).val) := by
    intro a b
    rcases le_total a b with hab | hba
    · have hle : b.val - a.val ≤ (e b).val.val - (e a).val.val := strictMono_sub_le_val hg_mono hab
      have hge := dist_getVert_eq_sub_of_length_eq_dist hp
        (Fin.le_def.mp (Subtype.coe_le_coe.mpr (e.monotone hab)))
        (Nat.le_of_lt_succ (e b).val.isLt)
      dsimp only [natDist, f]
      omega
    · have hle : a.val - b.val ≤ (e a).val.val - (e b).val.val := strictMono_sub_le_val hg_mono hba
      have hge := dist_getVert_eq_sub_of_length_eq_dist hp
        (Fin.le_def.mp (Subtype.coe_le_coe.mpr (e.monotone hba)))
        (Nat.le_of_lt_succ (e a).val.isLt)
      rw [G.dist_comm]
      dsimp only [natDist, f]
      omega
  have hmemS : ∀ a : Fin I.card, f (e a).val ∈ S := fun a ↦ (Finset.mem_filter.mp (e a).property).2
  have htri : ∀ a : Fin I.card,
      natDist a.val (I.card - 1 - a.val) ≤
        G.dist v (f (e a).val) + G.dist v (f (e a.rev).val) := by
    intro a
    have hrev_val : a.rev.val = I.card - 1 - a.val := by rw [Fin.val_rev]; omega
    calc natDist a.val (I.card - 1 - a.val)
        = natDist a.val a.rev.val := by rw [hrev_val]
      _ ≤ G.dist (f (e a).val) (f (e a.rev).val) := hpair_dist a a.rev
      _ ≤ G.dist (f (e a).val) v + G.dist v (f (e a.rev).val) :=
          (hr _ (hmemS a)).symm.dist_triangle_left _
      _ = G.dist v (f (e a).val) + G.dist v (f (e a.rev).val) := by
          rw [G.dist_comm (u := f (e a).val) (v := v)]
  have hsum_I : ∑ i ∈ I, G.dist v (f i) = ∑ a : Fin I.card, G.dist v (f (e a).val) := by
    symm; exact Finset.sum_bij (fun a _ ↦ (e a).val) (fun a _ ↦ (e a).property)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  have hrev_sum : ∑ a : Fin I.card, G.dist v (f (e a.rev).val) =
      ∑ a : Fin I.card, G.dist v (f (e a).val) :=
    Equiv.sum_comp Fin.revPerm fun a ↦ G.dist v (f (e a).val)
  have htotal : ∑ a : Fin I.card, natDist a.val (I.card - 1 - a.val) ≤
      2 * ∑ a : Fin I.card, G.dist v (f (e a).val) := by
    calc ∑ a : Fin I.card, natDist a.val (I.card - 1 - a.val)
        ≤ ∑ a : Fin I.card, (G.dist v (f (e a).val) + G.dist v (f (e a.rev).val)) :=
          Finset.sum_le_sum fun a _ ↦ htri a
      _ = (∑ a : Fin I.card, G.dist v (f (e a).val)) +
            ∑ a : Fin I.card, G.dist v (f (e a.rev).val) := Finset.sum_add_distrib
      _ = 2 * ∑ a : Fin I.card, G.dist v (f (e a).val) := by rw [hrev_sum, two_mul]
  rw [hsum_eq, hsum_I, ← hIcard, nat_sq_sub_mod_two_eq_two_mul_sum_dist_rev]
  omega

/-- Real-valued geodesic distance sum lower bound `(S.card : ℝ) ^ 2 / 8 ≤ ∑ x ∈ S, G.dist v x`
whenever `S.card ≠ 1`. -/
theorem sum_dist_ge_sq_div_eight_of_subset_geodesic_support {G : SimpleGraph V} {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {S : Finset V}
    (hS : ∀ x ∈ S, x ∈ p.support) (v : V) (hr : ∀ x ∈ S, G.Reachable v x)
    (hne : S.card ≠ 1) :
    (S.card : ℝ) ^ 2 / 8 ≤ ∑ x ∈ S, (G.dist v x : ℝ) := by
  rcases eq_or_ne S.card 0 with h0 | hpos
  · rw [h0]; norm_num
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · have hge2 : 2 ≤ S.card := by omega
    have hnat := sum_dist_ge_of_subset_geodesic_support hp hS v hr
    have hmod : S.card % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)
    have hstep : S.card ^ 2 ≤ 8 * ∑ x ∈ S, G.dist v x := by
      have h2_le : 2 ≤ S.card ^ 2 := by nlinarith
      omega
    have hcast : ((S.card : ℝ) ^ 2) ≤ 8 * ∑ x ∈ S, (G.dist v x : ℝ) := by exact_mod_cast hstep
    linarith

/-- Unconditional guarded real-valued geodesic distance sum lower bound handling `S.card = 1`. -/
theorem sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support {G : SimpleGraph V} {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {S : Finset V}
    (hS : ∀ x ∈ S, x ∈ p.support) (v : V) (hr : ∀ x ∈ S, G.Reachable v x) :
    (if S.card = 1 then (0 : ℝ) else (S.card : ℝ) ^ 2 / 8) ≤ ∑ x ∈ S, (G.dist v x : ℝ) := by
  split_ifs with h1
  · exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · exact sum_dist_ge_sq_div_eight_of_subset_geodesic_support hp hS v hr h1

/-- Connected-graph specialization of
`SimpleGraph.sum_dist_ge_sq_div_eight_of_subset_geodesic_support`. -/
theorem Connected.sum_dist_ge_sq_div_eight_of_subset_geodesic_support {G : SimpleGraph V}
    (hG : G.Connected) {u₀ v₀ : V} {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀)
    {S : Finset V} (hS : ∀ x ∈ S, x ∈ p.support) (v : V) (hne : S.card ≠ 1) :
    (S.card : ℝ) ^ 2 / 8 ≤ ∑ x ∈ S, (G.dist v x : ℝ) :=
  SimpleGraph.sum_dist_ge_sq_div_eight_of_subset_geodesic_support hp hS v
    (fun x _ ↦ hG v x) hne

/-- Connected-graph specialization of
`SimpleGraph.sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support`. -/
theorem Connected.sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support {G : SimpleGraph V}
    (hG : G.Connected) {u₀ v₀ : V} {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀)
    {S : Finset V} (hS : ∀ x ∈ S, x ∈ p.support) (v : V) :
    (if S.card = 1 then (0 : ℝ) else (S.card : ℝ) ^ 2 / 8) ≤ ∑ x ∈ S, (G.dist v x : ℝ) :=
  SimpleGraph.sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support hp hS v
    (fun x _ ↦ hG v x)

end GeodesicAndDiam

/-! ### 2. Canonical Barbell and Clique–Path–Clique Graphs -/

section BarbellGraph

/-- The canonical barbell graph `barbellGraph k₁ p k₂` on `Fin k₁ ⊕ Fin p ⊕ Fin k₂`, consisting
of cliques on `Fin k₁` and `Fin k₂` joined at `0` via an internal path `Fin p` (or a direct edge
when `p = 0`). -/
def barbellGraph (k₁ p k₂ : ℕ) : SimpleGraph (Fin k₁ ⊕ Fin p ⊕ Fin k₂) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => a ≠ b
    | .inr (.inl i), .inr (.inl j) => (pathGraph p).Adj i j
    | .inr (.inr a), .inr (.inr b) => a ≠ b
    | .inl a, .inr (.inl i) => a.val = 0 ∧ i.val = 0
    | .inr (.inl i), .inl a => a.val = 0 ∧ i.val = 0
    | .inr (.inl i), .inr (.inr b) => i.val + 1 = p ∧ b.val = 0
    | .inr (.inr b), .inr (.inl i) => i.val + 1 = p ∧ b.val = 0
    | .inl a, .inr (.inr b) => p = 0 ∧ a.val = 0 ∧ b.val = 0
    | .inr (.inr b), .inl a => p = 0 ∧ a.val = 0 ∧ b.val = 0
  symm := ⟨fun u v h ↦ by
    rcases u with a | (i | a) <;> rcases v with b | (j | b) <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | (i | a)
    · exact h rfl
    · exact (pathGraph p).loopless.irrefl i h
    · exact h rfl⟩

/-- Definitional unfolding of `SimpleGraph.barbellGraph`. -/
theorem barbellGraph_def (k₁ p k₂ : ℕ) :
    barbellGraph k₁ p k₂ =
      { Adj := fun u v ↦
          match u, v with
          | .inl a, .inl b => a ≠ b
          | .inr (.inl i), .inr (.inl j) => (pathGraph p).Adj i j
          | .inr (.inr a), .inr (.inr b) => a ≠ b
          | .inl a, .inr (.inl i) => a.val = 0 ∧ i.val = 0
          | .inr (.inl i), .inl a => a.val = 0 ∧ i.val = 0
          | .inr (.inl i), .inr (.inr b) => i.val + 1 = p ∧ b.val = 0
          | .inr (.inr b), .inr (.inl i) => i.val + 1 = p ∧ b.val = 0
          | .inl a, .inr (.inr b) => p = 0 ∧ a.val = 0 ∧ b.val = 0
          | .inr (.inr b), .inl a => p = 0 ∧ a.val = 0 ∧ b.val = 0
        symm := (barbellGraph k₁ p k₂).symm
        loopless := (barbellGraph k₁ p k₂).loopless } := rfl

@[simp, grind =] theorem barbellGraph_adj_inl_inl {k₁ p k₂ : ℕ} {a b : Fin k₁} :
    (barbellGraph k₁ p k₂).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inl_inr_inl {k₁ p k₂ : ℕ} {i j : Fin p} :
    (barbellGraph k₁ p k₂).Adj (.inr (.inl i)) (.inr (.inl j)) ↔ (pathGraph p).Adj i j := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inr_inr_inr {k₁ p k₂ : ℕ} {a b : Fin k₂} :
    (barbellGraph k₁ p k₂).Adj (.inr (.inr a)) (.inr (.inr b)) ↔ a ≠ b := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inl_inr_inl {k₁ p k₂ : ℕ} {a : Fin k₁} {i : Fin p} :
    (barbellGraph k₁ p k₂).Adj (.inl a) (.inr (.inl i)) ↔ a.val = 0 ∧ i.val = 0 := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inl_inl {k₁ p k₂ : ℕ} {i : Fin p} {a : Fin k₁} :
    (barbellGraph k₁ p k₂).Adj (.inr (.inl i)) (.inl a) ↔ a.val = 0 ∧ i.val = 0 := Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inl_inr_inr {k₁ p k₂ : ℕ} {i : Fin p}
    {b : Fin k₂} :
    (barbellGraph k₁ p k₂).Adj (.inr (.inl i)) (.inr (.inr b)) ↔ i.val + 1 = p ∧ b.val = 0 :=
  Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inr_inr_inl {k₁ p k₂ : ℕ} {b : Fin k₂}
    {i : Fin p} :
    (barbellGraph k₁ p k₂).Adj (.inr (.inr b)) (.inr (.inl i)) ↔ i.val + 1 = p ∧ b.val = 0 :=
  Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inl_inr_inr {k₁ p k₂ : ℕ} {a : Fin k₁}
    {b : Fin k₂} :
    (barbellGraph k₁ p k₂).Adj (.inl a) (.inr (.inr b)) ↔ p = 0 ∧ a.val = 0 ∧ b.val = 0 :=
  Iff.rfl

@[simp, grind =] theorem barbellGraph_adj_inr_inr_inl {k₁ p k₂ : ℕ} {b : Fin k₂}
    {a : Fin k₁} :
    (barbellGraph k₁ p k₂).Adj (.inr (.inr b)) (.inl a) ↔ p = 0 ∧ a.val = 0 ∧ b.val = 0 :=
  Iff.rfl

/-- Decidable adjacency for `SimpleGraph.barbellGraph`. -/
instance instDecidableRelBarbellGraphAdj (k₁ p k₂ : ℕ) :
    DecidableRel (barbellGraph k₁ p k₂).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inr (.inl i), .inr (.inl j) => inferInstanceAs (Decidable ((pathGraph p).Adj i j))
  | .inr (.inr a), .inr (.inr b) => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr (.inl i) => inferInstanceAs (Decidable (a.val = 0 ∧ i.val = 0))
  | .inr (.inl i), .inl a => inferInstanceAs (Decidable (a.val = 0 ∧ i.val = 0))
  | .inr (.inl i), .inr (.inr b) => inferInstanceAs (Decidable (i.val + 1 = p ∧ b.val = 0))
  | .inr (.inr b), .inr (.inl i) => inferInstanceAs (Decidable (i.val + 1 = p ∧ b.val = 0))
  | .inl a, .inr (.inr b) => inferInstanceAs (Decidable (p = 0 ∧ a.val = 0 ∧ b.val = 0))
  | .inr (.inr b), .inl a => inferInstanceAs (Decidable (p = 0 ∧ a.val = 0 ∧ b.val = 0))

/-- Canonical isomorphism swapping the two cliques and reversing the path of
`SimpleGraph.barbellGraph`. -/
def barbellGraphSwapIso (k₁ p k₂ : ℕ) : barbellGraph k₁ p k₂ ≃g barbellGraph k₂ p k₁ where
  toFun
    | .inl a => .inr (.inr a)
    | .inr (.inl i) => .inr (.inl i.rev)
    | .inr (.inr b) => .inl b
  invFun
    | .inl b => .inr (.inr b)
    | .inr (.inl i) => .inr (.inl i.rev)
    | .inr (.inr a) => .inl a
  left_inv u := by rcases u with a | (i | b) <;> simp
  right_inv v := by rcases v with b | (i | a) <;> simp
  map_rel_iff' {u v} := by
    rcases u with a | (i | a) <;> rcases v with b | (j | b) <;>
      dsimp only [Equiv.coe_fn_mk]
    · simp only [barbellGraph_adj_inl_inl, barbellGraph_adj_inr_inr_inr_inr]
    · simp only [barbellGraph_adj_inr_inr_inr_inl, barbellGraph_adj_inl_inr_inl, Fin.val_rev]
      have hj := j.isLt; omega
    · simp only [barbellGraph_adj_inr_inr_inl, barbellGraph_adj_inl_inr_inr]; tauto
    · simp only [barbellGraph_adj_inr_inl_inr_inr, barbellGraph_adj_inr_inl_inl, Fin.val_rev]
      have hi := i.isLt; omega
    · simp only [barbellGraph_adj_inr_inl_inr_inl, pathGraph_adj, Fin.val_rev]
      have hi := i.isLt; have hj := j.isLt; omega
    · simp only [barbellGraph_adj_inr_inl_inl, barbellGraph_adj_inr_inl_inr_inr, Fin.val_rev]
      have hi := i.isLt; omega
    · simp only [barbellGraph_adj_inl_inr_inr, barbellGraph_adj_inr_inr_inl]; tauto
    · simp only [barbellGraph_adj_inl_inr_inl, barbellGraph_adj_inr_inr_inr_inl, Fin.val_rev]
      have hj := j.isLt; omega
    · simp only [barbellGraph_adj_inr_inr_inr_inr, barbellGraph_adj_inl_inl]

@[simp, grind =] theorem barbellGraphSwapIso_apply_inl (k₁ p k₂ : ℕ) (a : Fin k₁) :
    barbellGraphSwapIso k₁ p k₂ (.inl a) = .inr (.inr a) := rfl

@[simp, grind =] theorem barbellGraphSwapIso_apply_inr_inl (k₁ p k₂ : ℕ) (i : Fin p) :
    barbellGraphSwapIso k₁ p k₂ (.inr (.inl i)) = .inr (.inl i.rev) := rfl

@[simp, grind =] theorem barbellGraphSwapIso_apply_inr_inr (k₁ p k₂ : ℕ) (b : Fin k₂) :
    barbellGraphSwapIso k₁ p k₂ (.inr (.inr b)) = .inl b := rfl

@[simp] theorem barbellGraphSwapIso_symm_apply (k₁ p k₂ : ℕ)
    (v : Fin k₂ ⊕ Fin p ⊕ Fin k₁) :
    (barbellGraphSwapIso k₁ p k₂).symm v = barbellGraphSwapIso k₂ p k₁ v := by
  rcases v with b | (i | a) <;> rfl

private lemma barbellGraph_walk_path_down {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁) :
    ∀ n : ℕ, ∀ (hn : n < p),
      ∃ q : (barbellGraph k₁ p k₂).Walk (.inl ⟨0, hk₁⟩) (.inr (.inl ⟨n, hn⟩)),
        q.length = n + 1
  | 0, hp0 =>
    ⟨Walk.cons (by simp : (barbellGraph k₁ p k₂).Adj (.inl ⟨0, hk₁⟩) (.inr (.inl ⟨0, hp0⟩)))
      Walk.nil, rfl⟩
  | n + 1, hn => by
    have hnp : n < p := Nat.lt_of_succ_lt hn
    obtain ⟨q, hq⟩ := barbellGraph_walk_path_down (p := p) (k₂ := k₂) hk₁ n hnp
    have hadj : (barbellGraph k₁ p k₂).Adj (.inr (.inl ⟨n, hnp⟩))
        (.inr (.inl ⟨n + 1, hn⟩)) := by
      simp [pathGraph_adj]
    exact ⟨q.concat hadj, by rw [Walk.length_concat, hq]⟩

private lemma barbellGraph_walk_inl_zero_inr_inr_zero {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) :
    ∃ q : (barbellGraph k₁ p k₂).Walk (.inl ⟨0, hk₁⟩) (.inr (.inr ⟨0, hk₂⟩)),
      q.length = p + 1 := by
  cases p with
  | zero =>
    exact ⟨Walk.cons (by simp : (barbellGraph k₁ 0 k₂).Adj (.inl ⟨0, hk₁⟩) (.inr (.inr ⟨0, hk₂⟩)))
      Walk.nil, rfl⟩
  | succ p =>
    have hp_lt : p < p + 1 := Nat.lt_succ_self p
    obtain ⟨q, hq⟩ := barbellGraph_walk_path_down (p := p + 1) (k₂ := k₂) hk₁ p hp_lt
    have hadj : (barbellGraph k₁ (p + 1) k₂).Adj (.inr (.inl ⟨p, hp_lt⟩))
        (.inr (.inr ⟨0, hk₂⟩)) := by
      simp
    exact ⟨q.concat hadj, by rw [Walk.length_concat, hq]⟩

private lemma barbellGraph_reachable_inl_zero {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (u : Fin k₁ ⊕ Fin p ⊕ Fin k₂) :
    (barbellGraph k₁ p k₂).Reachable (.inl ⟨0, hk₁⟩) u := by
  rcases u with a | (i | b)
  · by_cases ha : a = ⟨0, hk₁⟩
    · subst ha; exact Reachable.refl _
    · exact Adj.reachable (by simp [Ne.symm ha])
  · obtain ⟨q, _⟩ := barbellGraph_walk_path_down (p := p) (k₂ := k₂) hk₁ i.val i.isLt
    exact ⟨q.copy rfl (by simp)⟩
  · obtain ⟨q, _⟩ := barbellGraph_walk_inl_zero_inr_inr_zero (p := p) hk₁ hk₂
    by_cases hb : b = ⟨0, hk₂⟩
    · subst hb; exact ⟨q⟩
    · exact ⟨q.concat (by simp [Ne.symm hb])⟩

/-- `barbellGraph k₁ p k₂` is connected whenever both cliques are nonempty (`1 ≤ k₁`, `1 ≤ k₂`). -/
theorem connected_barbellGraph {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (barbellGraph k₁ p k₂).Connected :=
  { preconnected := fun u v ↦ (barbellGraph_reachable_inl_zero hk₁ hk₂ u).symm.trans
      (barbellGraph_reachable_inl_zero hk₁ hk₂ v)
    nonempty := ⟨.inl ⟨0, hk₁⟩⟩ }

private def barbellPotential (k₁ p k₂ : ℕ) : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℤ
  | .inl a => if a.val = 0 then 0 else -1
  | .inr (.inl i) => (i.val : ℤ) + 1
  | .inr (.inr b) => if b.val = 0 then (p : ℤ) + 1 else (p : ℤ) + 2

private lemma barbellPotential_adj_le_one {k₁ p k₂ : ℕ} {u v : Fin k₁ ⊕ Fin p ⊕ Fin k₂}
    (h : (barbellGraph k₁ p k₂).Adj u v) :
    (barbellPotential k₁ p k₂ u - barbellPotential k₁ p k₂ v).natAbs ≤ 1 := by
  rcases u with a | (i | a) <;> rcases v with b | (j | b) <;>
    simp only [barbellPotential, barbellGraph_adj_inl_inl, barbellGraph_adj_inr_inl_inr_inl,
      barbellGraph_adj_inr_inr_inr_inr, barbellGraph_adj_inl_inr_inl, barbellGraph_adj_inr_inl_inl,
      barbellGraph_adj_inr_inl_inr_inr, barbellGraph_adj_inr_inr_inr_inl,
      barbellGraph_adj_inl_inr_inr, barbellGraph_adj_inr_inr_inl, pathGraph_adj] at h ⊢
  · split_ifs <;> omega
  · rcases h with ⟨ha0, hi0⟩; rw [ha0, hi0]; norm_num
  · rcases h with ⟨rfl, ha0, hb0⟩; rw [ha0, hb0]; norm_num
  · rcases h with ⟨hb0, hi0⟩; rw [hb0, hi0]; norm_num
  · rcases h with h1 | h1 <;> omega
  · rcases h with ⟨hp, hb0⟩; simp only [hb0, ↓reduceIte]; omega
  · rcases h with ⟨rfl, ha0, hb0⟩; rw [ha0, hb0]; norm_num
  · rcases h with ⟨hp, ha0⟩; simp only [ha0, ↓reduceIte]; omega
  · split_ifs <;> omega

private lemma barbellPotential_natAbs_le_walk_length {k₁ p k₂ : ℕ}
    {u v : Fin k₁ ⊕ Fin p ⊕ Fin k₂} (w : (barbellGraph k₁ p k₂).Walk u v) :
    (barbellPotential k₁ p k₂ u - barbellPotential k₁ p k₂ v).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep := barbellPotential_adj_le_one hab
    simp only [Walk.length_cons]
    omega

/-- In `barbellGraph k₁ p k₂` with nonempty cliques, vertices in opposite cliques are at distance
at least `p + 1`. -/
theorem barbellGraph_dist_inl_inr_inr_ge {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (a : Fin k₁) (b : Fin k₂) :
    p + 1 ≤ (barbellGraph k₁ p k₂).dist (.inl a) (.inr (.inr b)) := by
  obtain ⟨w, hw⟩ := (connected_barbellGraph (p := p) hk₁ hk₂).exists_walk_length_eq_dist
    (.inl a) (.inr (.inr b))
  have hpot := barbellPotential_natAbs_le_walk_length w
  have hdiff : p + 1 ≤ (barbellPotential k₁ p k₂ (.inl a) -
      barbellPotential k₁ p k₂ (.inr (.inr b))).natAbs := by
    simp only [barbellPotential]
    split_ifs <;> omega
  omega

private lemma barbellGraph_dist_inl_inr_inl_le {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (a : Fin k₁) (i : Fin p) :
    (barbellGraph k₁ p k₂).dist (.inl a) (.inr (.inl i)) ≤ p + 1 := by
  obtain ⟨q, hq⟩ := barbellGraph_walk_path_down (p := p) (k₂ := k₂) hk₁ i.val i.isLt
  let q' : (barbellGraph k₁ p k₂).Walk (.inl ⟨0, hk₁⟩) (.inr (.inl i)) := q.copy rfl rfl
  have hq' : (barbellGraph k₁ p k₂).dist (.inl ⟨0, hk₁⟩) (.inr (.inl i)) ≤ i.val + 1 := by
    have hd := SimpleGraph.dist_le q'
    rwa [Walk.length_copy, hq] at hd
  have hi_le : i.val + 1 ≤ p := i.isLt
  by_cases ha : a = ⟨0, hk₁⟩
  · subst ha; omega
  · have hadj : (barbellGraph k₁ p k₂).Adj (.inl a) (.inl ⟨0, hk₁⟩) := by simp [ha]
    have h1 := SimpleGraph.dist_le (Walk.cons hadj q')
    rw [Walk.length_cons, Walk.length_copy, hq] at h1
    omega

private lemma barbellGraph_dist_inr_inr_inr_inl_le {k₁ p k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (b : Fin k₂) (i : Fin p) :
    (barbellGraph k₁ p k₂).dist (.inr (.inr b)) (.inr (.inl i)) ≤ p + 1 := by
  have he := (barbellGraphSwapIso k₁ p k₂).dist_eq (.inr (.inr b)) (.inr (.inl i))
  rw [barbellGraphSwapIso_apply_inr_inr, barbellGraphSwapIso_apply_inr_inl] at he
  rw [← he]
  exact barbellGraph_dist_inl_inr_inl_le hk₂ b i.rev

private lemma two_sub_barbellGraph_num_le {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    let G := barbellGraph k₁ p k₂
    let y : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℝ
      | .inl _ => 1
      | .inr (.inl _) => 0
      | .inr (.inr _) => -1
    ∑ u : Fin k₁ ⊕ Fin p ⊕ Fin k₂, ∑ v : Fin k₁ ⊕ Fin p ⊕ Fin k₂,
        (G.dist u v : ℝ) * (y u + y v) ^ 2 ≤
      4 * ((k₁ : ℝ) * ((k₁ : ℝ) - 1) + (k₂ : ℝ) * ((k₂ : ℝ) - 1)) +
        2 * ((k₁ : ℝ) + k₂) * (p : ℝ) * ((p : ℝ) + 1) := by
  intro G y
  have hsum_split : ∀ g : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℝ,
      ∑ u : Fin k₁ ⊕ Fin p ⊕ Fin k₂, g u =
        (∑ a : Fin k₁, g (.inl a)) +
          ((∑ i : Fin p, g (.inr (.inl i))) + ∑ b : Fin k₂, g (.inr (.inr b))) := by
    intro g; simp [Fintype.sum_sum_type]
  let f : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℝ :=
    fun u v ↦ (G.dist u v : ℝ) * (y u + y v) ^ 2
  have hL_row : ∀ a : Fin k₁, ∑ v, f (.inl a) v ≤
      4 * ((k₁ : ℝ) - 1) + (p : ℝ) * ((p : ℝ) + 1) := by
    intro a
    rw [hsum_split]
    have hLL : ∑ b : Fin k₁, f (.inl a) (.inl b) = 4 * ((k₁ : ℝ) - 1) := by
      have hterm : ∀ b : Fin k₁, f (.inl a) (.inl b) = if b = a then (0 : ℝ) else 4 := by
        intro b
        by_cases hba : b = a
        · subst hba; simp [f]
        · have hadj : G.Adj (.inl a) (.inl b) := by simp [G, Ne.symm hba]
          simp [f, y, dist_eq_one_iff_adj.mpr hadj, hba]; ring
      have hs : ∑ b ∈ Finset.univ.erase a, f (.inl a) (.inl b) =
          ∑ _b ∈ Finset.univ.erase a, (4 : ℝ) :=
        Finset.sum_congr rfl fun b hb ↦ by simp [hterm b, (Finset.mem_erase.mp hb).1]
      have hc : ∑ _b ∈ Finset.univ.erase a, (4 : ℝ) = 4 * ((k₁ : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk₁, Nat.cast_one]
        ring
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hterm a]
      simp only [↓reduceIte, zero_add, hs, hc]
    have hLP : ∑ i : Fin p, f (.inl a) (.inr (.inl i)) ≤ (p : ℝ) * ((p : ℝ) + 1) := by
      calc ∑ i : Fin p, f (.inl a) (.inr (.inl i))
          = ∑ i : Fin p, (G.dist (.inl a) (.inr (.inl i)) : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [f, y]
        _ ≤ ∑ _i : Fin p, ((p : ℝ) + 1) := Finset.sum_le_sum fun i _ ↦ by
            exact_mod_cast barbellGraph_dist_inl_inr_inl_le hk₁ a i
        _ = (p : ℝ) * ((p : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hLR : ∑ b : Fin k₂, f (.inl a) (.inr (.inr b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [f, y]
    linarith
  have hM_row : ∀ i : Fin p, ∑ v, f (.inr (.inl i)) v ≤
      ((k₁ : ℝ) + k₂) * ((p : ℝ) + 1) := by
    intro i
    rw [hsum_split]
    have hML : ∑ a : Fin k₁, f (.inr (.inl i)) (.inl a) ≤ (k₁ : ℝ) * ((p : ℝ) + 1) := by
      calc ∑ a : Fin k₁, f (.inr (.inl i)) (.inl a)
          = ∑ a : Fin k₁, (G.dist (.inl a) (.inr (.inl i)) : ℝ) :=
            Finset.sum_congr rfl fun a _ ↦ by simp [f, y, G.dist_comm]
        _ ≤ ∑ _a : Fin k₁, ((p : ℝ) + 1) := Finset.sum_le_sum fun a _ ↦ by
            exact_mod_cast barbellGraph_dist_inl_inr_inl_le hk₁ a i
        _ = (k₁ : ℝ) * ((p : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hMM : ∑ j : Fin p, f (.inr (.inl i)) (.inr (.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [f, y]
    have hMR : ∑ b : Fin k₂, f (.inr (.inl i)) (.inr (.inr b)) ≤
        (k₂ : ℝ) * ((p : ℝ) + 1) := by
      calc ∑ b : Fin k₂, f (.inr (.inl i)) (.inr (.inr b))
          = ∑ b : Fin k₂, (G.dist (.inr (.inr b)) (.inr (.inl i)) : ℝ) :=
            Finset.sum_congr rfl fun b _ ↦ by simp [f, y, G.dist_comm]
        _ ≤ ∑ _b : Fin k₂, ((p : ℝ) + 1) := Finset.sum_le_sum fun b _ ↦ by
            exact_mod_cast barbellGraph_dist_inr_inr_inr_inl_le hk₂ b i
        _ = (k₂ : ℝ) * ((p : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith
  have hR_row : ∀ b : Fin k₂, ∑ v, f (.inr (.inr b)) v ≤
      4 * ((k₂ : ℝ) - 1) + (p : ℝ) * ((p : ℝ) + 1) := by
    intro b
    rw [hsum_split]
    have hRL : ∑ a : Fin k₁, f (.inr (.inr b)) (.inl a) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [f, y]
    have hRP : ∑ i : Fin p, f (.inr (.inr b)) (.inr (.inl i)) ≤
        (p : ℝ) * ((p : ℝ) + 1) := by
      calc ∑ i : Fin p, f (.inr (.inr b)) (.inr (.inl i))
          = ∑ i : Fin p, (G.dist (.inr (.inr b)) (.inr (.inl i)) : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [f, y]
        _ ≤ ∑ _i : Fin p, ((p : ℝ) + 1) := Finset.sum_le_sum fun i _ ↦ by
            exact_mod_cast barbellGraph_dist_inr_inr_inr_inl_le hk₂ b i
        _ = (p : ℝ) * ((p : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hRR : ∑ a : Fin k₂, f (.inr (.inr b)) (.inr (.inr a)) = 4 * ((k₂ : ℝ) - 1) := by
      have hterm : ∀ a : Fin k₂, f (.inr (.inr b)) (.inr (.inr a)) =
          if a = b then (0 : ℝ) else 4 := by
        intro a
        by_cases hab : a = b
        · subst hab; simp [f]
        · have hadj : G.Adj (.inr (.inr b)) (.inr (.inr a)) := by simp [G, Ne.symm hab]
          simp [f, y, dist_eq_one_iff_adj.mpr hadj, hab]; ring
      have hs : ∑ a ∈ Finset.univ.erase b, f (.inr (.inr b)) (.inr (.inr a)) =
          ∑ _a ∈ Finset.univ.erase b, (4 : ℝ) :=
        Finset.sum_congr rfl fun a ha ↦ by simp [hterm a, (Finset.mem_erase.mp ha).1]
      have hc : ∑ _a ∈ Finset.univ.erase b, (4 : ℝ) = 4 * ((k₂ : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk₂, Nat.cast_one]
        ring
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), hterm b]
      simp only [↓reduceIte, zero_add, hs, hc]
    linarith
  rw [hsum_split]
  have h1 : ∑ a : Fin k₁, ∑ v, f (.inl a) v ≤
      (k₁ : ℝ) * (4 * ((k₁ : ℝ) - 1) + (p : ℝ) * ((p : ℝ) + 1)) :=
    (Finset.sum_le_sum fun a _ ↦ hL_row a).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have h2 : ∑ i : Fin p, ∑ v, f (.inr (.inl i)) v ≤
      (p : ℝ) * (((k₁ : ℝ) + k₂) * ((p : ℝ) + 1)) :=
    (Finset.sum_le_sum fun i _ ↦ hM_row i).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have h3 : ∑ b : Fin k₂, ∑ v, f (.inr (.inr b)) v ≤
      (k₂ : ℝ) * (4 * ((k₂ : ℝ) - 1) + (p : ℝ) * ((p : ℝ) + 1)) :=
    (Finset.sum_le_sum fun b _ ↦ hR_row b).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  change (∑ a : Fin k₁, ∑ v, f (.inl a) v) +
      ((∑ i : Fin p, ∑ v, f (.inr (.inl i)) v) +
        ∑ b : Fin k₂, ∑ v, f (.inr (.inr b)) v) ≤ _
  linarith

private lemma two_sub_barbellGraph_den_ge {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    let G := barbellGraph k₁ p k₂
    let y : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℝ
      | .inl _ => 1
      | .inr (.inl _) => 0
      | .inr (.inr _) => -1
    2 * (k₁ : ℝ) * (k₂ : ℝ) * ((p : ℝ) + 1) ≤
      ∑ v : Fin k₁ ⊕ Fin p ⊕ Fin k₂, y v ^ 2 * (G.transmission v : ℝ) := by
  intro G y
  have hsum_split : ∀ g : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℝ,
      ∑ u : Fin k₁ ⊕ Fin p ⊕ Fin k₂, g u =
        (∑ a : Fin k₁, g (.inl a)) +
          ((∑ i : Fin p, g (.inr (.inl i))) + ∑ b : Fin k₂, g (.inr (.inr b))) := by
    intro g; simp [Fintype.sum_sum_type]
  rw [hsum_split]
  have hL_tr : (k₁ : ℝ) * (k₂ : ℝ) * ((p : ℝ) + 1) ≤
      ∑ a : Fin k₁, y (.inl a) ^ 2 * (G.transmission (.inl a) : ℝ) := by
    have hpt : ∀ a : Fin k₁, (k₂ : ℝ) * ((p : ℝ) + 1) ≤
        y (.inl a) ^ 2 * (G.transmission (.inl a) : ℝ) := fun a ↦ by
      simp only [y, one_pow, one_mul, G.transmission_def, Nat.cast_sum]
      rw [hsum_split]
      have hsub : (k₂ : ℝ) * ((p : ℝ) + 1) ≤
          ∑ b : Fin k₂, (G.dist (.inl a) (.inr (.inr b)) : ℝ) := by
        calc (k₂ : ℝ) * ((p : ℝ) + 1) = ∑ _b : Fin k₂, ((p : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ ∑ b : Fin k₂, (G.dist (.inl a) (.inr (.inr b)) : ℝ) :=
            Finset.sum_le_sum fun b _ ↦ by
              exact_mod_cast barbellGraph_dist_inl_inr_inr_ge hk₁ hk₂ a b
      have hnn1 : 0 ≤ ∑ a' : Fin k₁, (G.dist (.inl a) (.inl a') : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin p, (G.dist (.inl a) (.inr (.inl i)) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    exact (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc] :
      (k₁ : ℝ) * (k₂ : ℝ) * ((p : ℝ) + 1) =
        ∑ _a : Fin k₁, (k₂ : ℝ) * ((p : ℝ) + 1)).symm ▸ Finset.sum_le_sum fun a _ ↦ hpt a
  have hR_tr : (k₁ : ℝ) * (k₂ : ℝ) * ((p : ℝ) + 1) ≤
      ∑ b : Fin k₂, y (.inr (.inr b)) ^ 2 * (G.transmission (.inr (.inr b)) : ℝ) := by
    have hpt : ∀ b : Fin k₂, (k₁ : ℝ) * ((p : ℝ) + 1) ≤
        y (.inr (.inr b)) ^ 2 * (G.transmission (.inr (.inr b)) : ℝ) := fun b ↦ by
      simp only [y, neg_one_sq, one_mul, G.transmission_def, Nat.cast_sum]
      rw [hsum_split]
      have hsub : (k₁ : ℝ) * ((p : ℝ) + 1) ≤
          ∑ a : Fin k₁, (G.dist (.inr (.inr b)) (.inl a) : ℝ) := by
        calc (k₁ : ℝ) * ((p : ℝ) + 1) = ∑ _a : Fin k₁, ((p : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ ∑ a : Fin k₁, (G.dist (.inr (.inr b)) (.inl a) : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ by
              rw [G.dist_comm]
              exact_mod_cast barbellGraph_dist_inl_inr_inr_ge hk₁ hk₂ a b
      have hnn1 : 0 ≤ ∑ i : Fin p, (G.dist (.inr (.inr b)) (.inr (.inl i)) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hnn2 : 0 ≤ ∑ b' : Fin k₂, (G.dist (.inr (.inr b)) (.inr (.inr b')) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    exact (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring :
      (k₁ : ℝ) * (k₂ : ℝ) * ((p : ℝ) + 1) =
        ∑ _b : Fin k₂, (k₁ : ℝ) * ((p : ℝ) + 1)).symm ▸ Finset.sum_le_sum fun b _ ↦ hpt b
  have hM_tr : ∑ i : Fin p, y (.inr (.inl i)) ^ 2 * (G.transmission (.inr (.inl i)) : ℝ) =
      0 := by simp [y]
  linarith

/-- Explicit dual-spectral gap upper bound for any `barbellGraph k₁ p k₂` with `1 ≤ k₁, 1 ≤ k₂`. -/
theorem two_sub_normDistLapSpectralRadius_barbellGraph_le {k₁ p k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    2 - (barbellGraph k₁ p k₂).normDistLapSpectralRadius ≤
      ((k₁ : ℝ) - 1) / ((k₂ : ℝ) * ((p : ℝ) + 1)) +
        ((k₂ : ℝ) - 1) / ((k₁ : ℝ) * ((p : ℝ) + 1)) +
        (p : ℝ) * ((k₁ : ℝ) + k₂) / (2 * (k₁ : ℝ) * k₂) := by
  classical
  let G := barbellGraph k₁ p k₂
  have hconn := connected_barbellGraph (p := p) hk₁ hk₂
  have hnt : Nontrivial (Fin k₁ ⊕ Fin p ⊕ Fin k₂) :=
    ⟨.inl ⟨0, hk₁⟩, .inr (.inr ⟨0, hk₂⟩), by simp⟩
  let y : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℝ
    | .inl _ => 1
    | .inr (.inl _) => 0
    | .inr (.inr _) => -1
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 := congrFun h (.inl ⟨0, hk₁⟩)
    simp [y] at h0
  have hnum_split := two_sub_barbellGraph_num_le (p := p) hk₁ hk₂
  have hden_ge := two_sub_barbellGraph_den_ge (p := p) hk₁ hk₂
  have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by omega)
  have hk₂_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hden_pos : 0 < 2 * (k₁ : ℝ) * k₂ * ((p : ℝ) + 1) := by positivity
  have hk₁_sub : 0 ≤ (k₁ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk₁)
  have hk₂_sub : 0 ≤ (k₂ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk₂)
  have hnum_rhs_nn : 0 ≤ 2⁻¹ * (4 * ((k₁ : ℝ) * ((k₁ : ℝ) - 1) + (k₂ : ℝ) * ((k₂ : ℝ) - 1)) +
      2 * ((k₁ : ℝ) + k₂) * (p : ℝ) * ((p : ℝ) + 1)) := by positivity
  have hnum_half : 2⁻¹ * (4 * ((k₁ : ℝ) * ((k₁ : ℝ) - 1) + (k₂ : ℝ) * ((k₂ : ℝ) - 1)) +
      2 * ((k₁ : ℝ) + k₂) * (p : ℝ) * ((p : ℝ) + 1)) =
      2 * (k₁ : ℝ) * ((k₁ : ℝ) - 1) + 2 * (k₂ : ℝ) * ((k₂ : ℝ) - 1) +
        ((k₁ : ℝ) + k₂) * (p : ℝ) * ((p : ℝ) + 1) := by ring
  have hrhs_eq :
      (2 * (k₁ : ℝ) * ((k₁ : ℝ) - 1) + 2 * (k₂ : ℝ) * ((k₂ : ℝ) - 1) +
          ((k₁ : ℝ) + k₂) * (p : ℝ) * ((p : ℝ) + 1)) /
        (2 * (k₁ : ℝ) * k₂ * ((p : ℝ) + 1)) =
        ((k₁ : ℝ) - 1) / ((k₂ : ℝ) * ((p : ℝ) + 1)) +
          ((k₂ : ℝ) - 1) / ((k₁ : ℝ) * ((p : ℝ) + 1)) +
          (p : ℝ) * ((k₁ : ℝ) + k₂) / (2 * (k₁ : ℝ) * k₂) := by
    field_simp [hk₁_pos.ne', hk₂_pos.ne', hp_pos.ne']
  have hdu_le : G.normDistLapDualRayleigh y ≤
      ((k₁ : ℝ) - 1) / ((k₂ : ℝ) * ((p : ℝ) + 1)) +
        ((k₂ : ℝ) - 1) / ((k₁ : ℝ) * ((p : ℝ) + 1)) +
        (p : ℝ) * ((k₁ : ℝ) + k₂) / (2 * (k₁ : ℝ) * k₂) := by
    rw [G.normDistLapDualRayleigh_def]
    calc (2⁻¹ * ∑ u, ∑ v, (G.dist u v : ℝ) * (y u + y v) ^ 2) /
            ∑ v, y v ^ 2 * (G.transmission v : ℝ)
        ≤ (2⁻¹ * (4 * ((k₁ : ℝ) * ((k₁ : ℝ) - 1) + (k₂ : ℝ) * ((k₂ : ℝ) - 1)) +
            2 * ((k₁ : ℝ) + k₂) * (p : ℝ) * ((p : ℝ) + 1))) /
            (2 * (k₁ : ℝ) * k₂ * ((p : ℝ) + 1)) := by
          refine div_le_div₀ hnum_rhs_nn ?_ hden_pos hden_ge
          exact mul_le_mul_of_nonneg_left hnum_split (by norm_num)
      _ = _ := by rw [hnum_half, hrhs_eq]
  have hsInf : 2 - G.normDistLapSpectralRadius ≤ G.normDistLapDualRayleigh y := by
    rw [hconn.two_sub_normDistLapSpectralRadius_eq_sInf_dualRayleigh]
    refine csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ G.normDistLapDualRayleigh_nonneg w⟩ ⟨y, hy_ne, rfl⟩
  exact hsInf.trans hdu_le

/-- Spectral-radius lower bound for `barbellGraph k₁ p k₂` with `1 ≤ k₁, 1 ≤ k₂`. -/
theorem normDistLapSpectralRadius_barbellGraph_ge {k₁ p k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    2 - (((k₁ : ℝ) - 1) / ((k₂ : ℝ) * ((p : ℝ) + 1)) +
        ((k₂ : ℝ) - 1) / ((k₁ : ℝ) * ((p : ℝ) + 1)) +
        (p : ℝ) * ((k₁ : ℝ) + k₂) / (2 * (k₁ : ℝ) * k₂)) ≤
      (barbellGraph k₁ p k₂).normDistLapSpectralRadius := by
  linarith [two_sub_normDistLapSpectralRadius_barbellGraph_le (p := p) hk₁ hk₂]

/-- The canonical clique–path–clique graph $KPK_{n_1,n_2,n_3}$ on
`Fin (n₁ - 1) ⊕ Fin n₂ ⊕ Fin (n₃ - 1)`, obtained by identifying the left and right endpoints of a
path on `n₂` vertices with one vertex of cliques on `n₁` and `n₃` vertices, respectively (when
`n₂ = 1`, both cliques share the unique path vertex). -/
def cliquePathClique (n₁ n₂ n₃ : ℕ) :
    SimpleGraph (Fin (n₁ - 1) ⊕ Fin n₂ ⊕ Fin (n₃ - 1)) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => a ≠ b
    | .inl _, .inr (.inl i) => i.val = 0
    | .inr (.inl i), .inl _ => i.val = 0
    | .inr (.inl i), .inr (.inl j) => (pathGraph n₂).Adj i j
    | .inr (.inl i), .inr (.inr _) => i.val + 1 = n₂
    | .inr (.inr _), .inr (.inl i) => i.val + 1 = n₂
    | .inr (.inr a), .inr (.inr b) => a ≠ b
    | .inl _, .inr (.inr _) => False
    | .inr (.inr _), .inl _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with a | (i | a) <;> rcases v with b | (j | b) <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | (i | a)
    · exact h rfl
    · exact (pathGraph n₂).loopless.irrefl i h
    · exact h rfl⟩

/-- Definitional unfolding of `SimpleGraph.cliquePathClique`. -/
theorem cliquePathClique_def (n₁ n₂ n₃ : ℕ) :
    cliquePathClique n₁ n₂ n₃ =
      { Adj := fun u v ↦
          match u, v with
          | .inl a, .inl b => a ≠ b
          | .inl _, .inr (.inl i) => i.val = 0
          | .inr (.inl i), .inl _ => i.val = 0
          | .inr (.inl i), .inr (.inl j) => (pathGraph n₂).Adj i j
          | .inr (.inl i), .inr (.inr _) => i.val + 1 = n₂
          | .inr (.inr _), .inr (.inl i) => i.val + 1 = n₂
          | .inr (.inr a), .inr (.inr b) => a ≠ b
          | .inl _, .inr (.inr _) => False
          | .inr (.inr _), .inl _ => False
        symm := (cliquePathClique n₁ n₂ n₃).symm
        loopless := (cliquePathClique n₁ n₂ n₃).loopless } := rfl

@[simp, grind =] theorem cliquePathClique_adj_inl_inl {n₁ n₂ n₃ : ℕ} {a b : Fin (n₁ - 1)} :
    (cliquePathClique n₁ n₂ n₃).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] theorem cliquePathClique_adj_inl_inr_inl {n₁ n₂ n₃ : ℕ}
    {a : Fin (n₁ - 1)} {i : Fin n₂} :
    (cliquePathClique n₁ n₂ n₃).Adj (.inl a) (.inr (.inl i)) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] theorem cliquePathClique_adj_inr_inl_inl {n₁ n₂ n₃ : ℕ}
    {i : Fin n₂} {a : Fin (n₁ - 1)} :
    (cliquePathClique n₁ n₂ n₃).Adj (.inr (.inl i)) (.inl a) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] theorem cliquePathClique_adj_inr_inl_inr_inl {n₁ n₂ n₃ : ℕ}
    {i j : Fin n₂} :
    (cliquePathClique n₁ n₂ n₃).Adj (.inr (.inl i)) (.inr (.inl j)) ↔
      (pathGraph n₂).Adj i j := Iff.rfl

@[simp, grind =] theorem cliquePathClique_adj_inr_inl_inr_inr {n₁ n₂ n₃ : ℕ}
    {i : Fin n₂} {b : Fin (n₃ - 1)} :
    (cliquePathClique n₁ n₂ n₃).Adj (.inr (.inl i)) (.inr (.inr b)) ↔ i.val + 1 = n₂ := Iff.rfl

@[simp, grind =] theorem cliquePathClique_adj_inr_inr_inr_inl {n₁ n₂ n₃ : ℕ}
    {b : Fin (n₃ - 1)} {i : Fin n₂} :
    (cliquePathClique n₁ n₂ n₃).Adj (.inr (.inr b)) (.inr (.inl i)) ↔ i.val + 1 = n₂ := Iff.rfl

@[simp, grind =] theorem cliquePathClique_adj_inr_inr_inr_inr {n₁ n₂ n₃ : ℕ}
    {a b : Fin (n₃ - 1)} :
    (cliquePathClique n₁ n₂ n₃).Adj (.inr (.inr a)) (.inr (.inr b)) ↔ a ≠ b := Iff.rfl

@[simp] theorem cliquePathClique_adj_inl_inr_inr {n₁ n₂ n₃ : ℕ}
    {a : Fin (n₁ - 1)} {b : Fin (n₃ - 1)} :
    ¬ (cliquePathClique n₁ n₂ n₃).Adj (.inl a) (.inr (.inr b)) := id

@[simp] theorem cliquePathClique_adj_inr_inr_inl {n₁ n₂ n₃ : ℕ}
    {b : Fin (n₃ - 1)} {a : Fin (n₁ - 1)} :
    ¬ (cliquePathClique n₁ n₂ n₃).Adj (.inr (.inr b)) (.inl a) := id

/-- Decidable adjacency for `SimpleGraph.cliquePathClique`. -/
instance instDecidableRelCliquePathCliqueAdj (n₁ n₂ n₃ : ℕ) :
    DecidableRel (cliquePathClique n₁ n₂ n₃).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl _, .inr (.inl i) => inferInstanceAs (Decidable (i.val = 0))
  | .inr (.inl i), .inl _ => inferInstanceAs (Decidable (i.val = 0))
  | .inr (.inl i), .inr (.inl j) => inferInstanceAs (Decidable ((pathGraph n₂).Adj i j))
  | .inr (.inl i), .inr (.inr _) => inferInstanceAs (Decidable (i.val + 1 = n₂))
  | .inr (.inr _), .inr (.inl i) => inferInstanceAs (Decidable (i.val + 1 = n₂))
  | .inr (.inr a), .inr (.inr b) => inferInstanceAs (Decidable (a ≠ b))
  | .inl _, .inr (.inr _) => isFalse id
  | .inr (.inr _), .inl _ => isFalse id

private lemma cliquePathClique_reachable_inr_inl_zero {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂)
    (u : Fin (n₁ - 1) ⊕ Fin n₂ ⊕ Fin (n₃ - 1)) :
    (cliquePathClique n₁ n₂ n₃).Reachable (.inr (.inl ⟨0, hn₂⟩)) u := by
  have hpath : ∀ k : Fin n₂,
      (cliquePathClique n₁ n₂ n₃).Reachable (.inr (.inl ⟨0, hn₂⟩)) (.inr (.inl k)) := by
    intro k
    have hp : (pathGraph n₂).Reachable ⟨0, hn₂⟩ k := (preconnected_pathGraph n₂) ⟨0, hn₂⟩ k
    obtain ⟨w⟩ := hp
    let fHom : pathGraph n₂ →g cliquePathClique n₁ n₂ n₃ :=
      { toFun := fun j ↦ .inr (.inl j)
        map_rel' := fun h ↦ by simpa using h }
    exact ⟨w.map fHom⟩
  rcases u with a | (i | b)
  · exact Adj.reachable (by simp)
  · exact hpath i
  · exact (hpath ⟨n₂ - 1, by omega⟩).trans (Adj.reachable (by simp; omega))

/-- `cliquePathClique n₁ n₂ n₃` is connected whenever `1 ≤ n₂`. -/
theorem connected_cliquePathClique {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) :
    (cliquePathClique n₁ n₂ n₃).Connected :=
  { preconnected := fun u v ↦ (cliquePathClique_reachable_inr_inl_zero hn₂ u).symm.trans
      (cliquePathClique_reachable_inr_inl_zero hn₂ v)
    nonempty := ⟨.inr (.inl ⟨0, hn₂⟩)⟩ }

/-- Canonical isomorphism `cliquePathClique k₁ (p + 2) k₂ ≃g barbellGraph k₁ p k₂` for
`1 ≤ k₁`, `1 ≤ k₂`. -/
def cliquePathCliqueIsoBarbellGraph {k₁ p k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    cliquePathClique k₁ (p + 2) k₂ ≃g barbellGraph k₁ p k₂ where
  toFun
    | .inl a => .inl ⟨a.val + 1, by omega⟩
    | .inr (.inl i) =>
      if h0 : i.val = 0 then .inl ⟨0, hk₁⟩
      else if hp : i.val = p + 1 then .inr (.inr ⟨0, hk₂⟩)
      else .inr (.inl ⟨i.val - 1, by omega⟩)
    | .inr (.inr b) => .inr (.inr ⟨b.val + 1, by omega⟩)
  invFun
    | .inl a => if h0 : a.val = 0 then .inr (.inl ⟨0, by omega⟩) else .inl ⟨a.val - 1, by omega⟩
    | .inr (.inl i) => .inr (.inl ⟨i.val + 1, by omega⟩)
    | .inr (.inr b) =>
      if h0 : b.val = 0 then .inr (.inl ⟨p + 1, by omega⟩) else .inr (.inr ⟨b.val - 1, by omega⟩)
  left_inv u := by
    rcases u with a | (i | b)
    · simp
    · dsimp
      split_ifs with h0 hp
      · simp [Fin.ext_iff, h0]
      · simp [Fin.ext_iff, hp]
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
    · simp
  right_inv v := by
    rcases v with a | (i | b)
    · dsimp
      split_ifs with h0
      · simp [Fin.ext_iff, h0]
      · simp only [Sum.inl.injEq, Fin.ext_iff]; omega
    · dsimp
      simp [Nat.ne_of_lt i.isLt]
    · dsimp
      split_ifs with h0
      · simp [Fin.ext_iff, h0]
      · simp only [Sum.inr.injEq, Fin.ext_iff]; omega
  map_rel_iff' {u v} := by
    have : NeZero k₁ := ⟨by omega⟩
    have : NeZero k₂ := ⟨by omega⟩
    rcases u with a | (i | a) <;> rcases v with b | (j | b) <;> dsimp only [Equiv.coe_fn_mk]
    · simp only [barbellGraph_adj_inl_inl, cliquePathClique_adj_inl_inl, ne_eq, Fin.ext_iff]
      omega
    · dsimp; split_ifs with h0 hp <;> simp [h0]
    · simp
    · dsimp; split_ifs with h0 hp <;> simp [h0]
    · dsimp; have hi := i.isLt; have hj := j.isLt
      split_ifs <;> simp [pathGraph_adj] <;> omega
    · dsimp; have hi := i.isLt
      split_ifs <;> simp <;> omega
    · simp
    · dsimp; have hj := j.isLt
      split_ifs <;> simp <;> omega
    · simp only [barbellGraph_adj_inr_inr_inr_inr, cliquePathClique_adj_inr_inr_inr_inr, ne_eq,
        Fin.ext_iff]
      omega

/-- On any vertex count `n ≥ 2`, there exists a connected barbell graph `G` on `Fin n`
(isomorphic to both `barbellGraph k₁ p k₂` and `cliquePathClique n₁ n₂ n₃` with
`n₁ + n₂ + n₃ = n + 2`) satisfying `2 - 16 / Real.sqrt n ≤ G.normDistLapSpectralRadius`. -/
theorem exists_connected_barbell_normDistLapSpectralRadius_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧
      (∃ k₁ p k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + p + k₂ = n ∧
        Nonempty (G ≃g barbellGraph k₁ p k₂)) ∧
      (∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = n + 2 ∧
        Nonempty (G ≃g cliquePathClique n₁ n₂ n₃)) ∧
      2 - 16 / Real.sqrt n ≤ G.normDistLapSpectralRadius := by
  rcases lt_or_ge n 64 with hn_lt | hn_ge
  · let B := barbellGraph (n - 1) 0 1
    have hcard : Fintype.card (Fin (n - 1) ⊕ Fin 0 ⊕ Fin 1) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let e : Fin n ≃ Fin (n - 1) ⊕ Fin 0 ⊕ Fin 1 := (Fintype.equivFinOfCardEq hcard).symm
    let G := B.comap e
    have hisoB : G ≃g B :=
      { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [G] }
    have hisoC : G ≃g cliquePathClique (n - 1) 2 1 :=
      hisoB.trans (cliquePathCliqueIsoBarbellGraph (k₁ := n - 1) (p := 0) (k₂ := 1)
        (by omega) le_rfl).symm
    have hconn : G.Connected := hisoB.connected_iff.mpr (connected_barbellGraph (by omega) le_rfl)
    have hrad : 2 - 16 / Real.sqrt n ≤ G.normDistLapSpectralRadius := by
      have hsq_le : Real.sqrt n ≤ 8 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
        exact_mod_cast (by omega : n ≤ 64)
      have hn_pos : (0 : ℝ) < Real.sqrt n :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      have h2_le : (2 : ℝ) ≤ 16 / Real.sqrt n := by
        rw [le_div_iff₀ hn_pos]; linarith
      exact (by linarith : 2 - 16 / Real.sqrt n ≤ 0).trans G.normDistLapSpectralRadius_nonneg
    exact ⟨G, hconn, ⟨n - 1, 0, 1, by omega, le_rfl, by omega, ⟨hisoB⟩⟩,
      ⟨n - 1, 2, 1, by omega, by omega, le_rfl, by omega, ⟨hisoC⟩⟩, hrad⟩
  · let p : ℕ := Nat.sqrt (2 * n)
    have hp_lo_sq : 2 * n < (p + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * n)
    have hp_hi_sq : p ^ 2 ≤ 2 * n := Nat.sqrt_le' (2 * n)
    have hp_le_quarter : 4 * p ≤ n := by nlinarith
    let rem : ℕ := n - p
    let k₁ : ℕ := rem / 2
    let k₂ : ℕ := rem - rem / 2
    have hk₁ : 1 ≤ k₁ := by omega
    have hk₂ : 1 ≤ k₂ := by omega
    have hsum : k₁ + p + k₂ = n := by omega
    let B := barbellGraph k₁ p k₂
    have hcard : Fintype.card (Fin k₁ ⊕ Fin p ⊕ Fin k₂) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let e : Fin n ≃ Fin k₁ ⊕ Fin p ⊕ Fin k₂ := (Fintype.equivFinOfCardEq hcard).symm
    let G := B.comap e
    have hisoB : G ≃g B :=
      { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [G] }
    have hisoC : G ≃g cliquePathClique k₁ (p + 2) k₂ :=
      hisoB.trans (cliquePathCliqueIsoBarbellGraph hk₁ hk₂).symm
    have hconn : G.Connected := hisoB.connected_iff.mpr (connected_barbellGraph hk₁ hk₂)
    have hgap := two_sub_normDistLapSpectralRadius_barbellGraph_le (p := p) hk₁ hk₂
    rw [← hisoB.normDistLapSpectralRadius_eq] at hgap
    have hn_r : (64 : ℝ) ≤ n := by exact_mod_cast hn_ge
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hp_r : Real.sqrt n ≤ (p : ℝ) + 1 := by
      have hp1 : (n : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by exact_mod_cast (by omega : n ≤ (p + 1) ^ 2)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hp1⟩
    have hp_up : (p : ℝ) ≤ Real.sqrt 2 * Real.sqrt n := by
      have hp2 : ((p : ℝ) ^ 2) ≤ (Real.sqrt 2 * Real.sqrt n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
        exact_mod_cast hp_hi_sq
      have hprod : 0 ≤ Real.sqrt 2 * Real.sqrt n := by positivity
      nlinarith
    have hk₁_ge : (n : ℝ) / 4 ≤ k₁ := by
      have hnat : n ≤ 4 * k₁ := by omega
      have hreal : (n : ℝ) ≤ 4 * (k₁ : ℝ) := by exact_mod_cast hnat
      linarith
    have hk₂_ge : (n : ℝ) / 4 ≤ k₂ := by
      have hnat : n ≤ 4 * k₂ := by omega
      have hreal : (n : ℝ) ≤ 4 * (k₂ : ℝ) := by exact_mod_cast hnat
      linarith
    have hk₁_le : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast (by omega : k₁ ≤ k₂)
    have hk₂_le : (k₂ : ℝ) ≤ k₁ + 1 := by exact_mod_cast (by omega : k₂ ≤ k₁ + 1)
    have hk₁_pos : (0 : ℝ) < k₁ := by linarith
    have hk₂_pos : (0 : ℝ) < k₂ := by linarith
    have ht1 : ((k₁ : ℝ) - 1) / ((k₂ : ℝ) * ((p : ℝ) + 1)) ≤ 1 / Real.sqrt n := by
      rw [div_le_div_iff₀ (mul_pos hk₂_pos (by positivity)) hsqrt_pos]
      nlinarith
    have ht2 : ((k₂ : ℝ) - 1) / ((k₁ : ℝ) * ((p : ℝ) + 1)) ≤ 1 / Real.sqrt n := by
      rw [div_le_div_iff₀ (mul_pos hk₁_pos (by positivity)) hsqrt_pos]
      nlinarith
    have ht3 : (p : ℝ) * ((k₁ : ℝ) + k₂) / (2 * (k₁ : ℝ) * k₂) ≤
        (14 : ℝ) / Real.sqrt n := by
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsum_k : (k₁ : ℝ) + k₂ ≤ n := by exact_mod_cast (by omega : k₁ + k₂ ≤ n)
      have hprod_k : (n : ℝ) ^ 2 / 16 ≤ (k₁ : ℝ) * k₂ := by nlinarith
      have hnum_le : (p : ℝ) * ((k₁ : ℝ) + k₂) * Real.sqrt n ≤
          (3 / 2) * (n : ℝ) * (n : ℝ) := by
        have h1 : (p : ℝ) * Real.sqrt n ≤ (3 / 2) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hp_up hsqrt_pos.le
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
          nlinarith
        have hnonneg : (0 : ℝ) ≤ (p : ℝ) * Real.sqrt n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum_k hnonneg]
      have hden_ge : 2 * ((n : ℝ) ^ 2 / 16) ≤ 2 * (k₁ : ℝ) * k₂ := by linarith
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      nlinarith
    have hsplit_16 : (1 : ℝ) / Real.sqrt n + 1 / Real.sqrt n + 14 / Real.sqrt n =
        16 / Real.sqrt n := by ring
    have hrad : 2 - 16 / Real.sqrt n ≤ G.normDistLapSpectralRadius := by linarith
    exact ⟨G, hconn, ⟨k₁, p, k₂, hk₁, hk₂, hsum, ⟨hisoB⟩⟩,
      ⟨k₁, p + 2, k₂, hk₁, by omega, hk₂, by omega, ⟨hisoC⟩⟩, hrad⟩

/-! ### 3. Concrete Barbell Benchmark Witnesses -/

/-- `barbellGraph 1 0 1` is isomorphic to `⊤ : SimpleGraph (Fin 2)` and has normalized distance
Laplacian spectral radius `2`. -/
theorem normDistLapSpectralRadius_barbellGraph_one_zero_one :
    (barbellGraph 1 0 1).normDistLapSpectralRadius = 2 := by
  let f : Fin 1 ⊕ Fin 0 ⊕ Fin 1 → Fin 2
    | .inl _ => 0
    | .inr (.inl i) => Fin.elim0 i
    | .inr (.inr _) => 1
  let e : Fin 1 ⊕ Fin 0 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := f
      invFun := fun i ↦ if i = 0 then .inl 0 else .inr (.inr 0)
      left_inv := fun u ↦ by
        rcases u with a | (i | b)
        · simp [f, Fin.eq_zero a]
        · exact Fin.elim0 i
        · simp [f, Fin.eq_zero b]
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have he : ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj (e u) (e v) ↔ (barbellGraph 1 0 1).Adj u v := by
    intro u v
    rcases u with a | (i | a) <;> rcases v with b | (j | b)
    · have ha : a = 0 := Fin.eq_zero a
      have hb : b = 0 := Fin.eq_zero b
      subst ha; subst hb; simp [e, f]
    · exact Fin.elim0 j
    · simp [e, f, Fin.eq_zero a, Fin.eq_zero b]
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · simp [e, f, Fin.eq_zero a, Fin.eq_zero b]
    · exact Fin.elim0 j
    · have ha : a = 0 := Fin.eq_zero a
      have hb : b = 0 := Fin.eq_zero b
      subst ha; subst hb; simp [e, f]
  let iso : barbellGraph 1 0 1 ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := e, map_rel_iff' := fun {u v} ↦ he u v }
  rw [iso.normDistLapSpectralRadius_eq, normDistLapSpectralRadius_top_fin_two]

/-- Connectedness fails for `cliquePathClique 2 0 2` (witnessing sharpness of `1 ≤ n₂`). -/
theorem not_connected_cliquePathClique_two_zero_two :
    ¬ (cliquePathClique 2 0 2).Connected := by
  intro hc
  obtain ⟨w⟩ := hc (.inl 0) (.inr (.inr 0))
  have hend : ∀ {a b : Fin (2 - 1) ⊕ Fin 0 ⊕ Fin (2 - 1)},
      (cliquePathClique 2 0 2).Walk a b →
        (∃ x, a = .inl x) → (∃ y, b = .inl y) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons u v _ huv _ ih =>
      intro hu
      rcases hu with ⟨x, rfl⟩
      rcases v with y | (i | y)
      · exact ih ⟨y, rfl⟩
      · exact Fin.elim0 i
      · exact absurd huv cliquePathClique_adj_inl_inr_inr
  obtain ⟨y, hy⟩ := hend w ⟨0, rfl⟩
  cases hy

end BarbellGraph

/-! ### 4. Extremal Spectral Maximum and Reinhart's Barbell Conjecture -/

section ExtremalAndConjecture

open Filter

open scoped Topology

/-- The set of normalized distance Laplacian spectral radii of connected simple graphs on
`Fin n`. -/
def connectedNormDistLapSpectralRadiusSet (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.normDistLapSpectralRadius = r}

theorem connectedNormDistLapSpectralRadiusSet_def (n : ℕ) :
    connectedNormDistLapSpectralRadiusSet n =
      {r : ℝ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.normDistLapSpectralRadius = r} := rfl

@[simp, grind =] theorem mem_connectedNormDistLapSpectralRadiusSet {n : ℕ} {r : ℝ} :
    r ∈ connectedNormDistLapSpectralRadiusSet n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.normDistLapSpectralRadius = r := Iff.rfl

theorem connectedNormDistLapSpectralRadiusSet_finite (n : ℕ) :
    (connectedNormDistLapSpectralRadiusSet n).Finite := by
  classical
  have hsub : connectedNormDistLapSpectralRadiusSet n ⊆
      Set.range (fun G : SimpleGraph (Fin n) ↦ G.normDistLapSpectralRadius) := by
    rintro r ⟨G, _, rfl⟩; exact ⟨G, rfl⟩
  exact (Set.finite_range _).subset hsub

theorem connectedNormDistLapSpectralRadiusSet_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (connectedNormDistLapSpectralRadiusSet n).Nonempty := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact ⟨(⊤ : SimpleGraph (Fin n)).normDistLapSpectralRadius, ⊤, connected_top, rfl⟩

/-- The maximum normalized distance Laplacian spectral radius over connected simple graphs on
`n` vertices (defaulting to `0` at `n = 0`). -/
noncomputable def maxNormDistLapSpectralRadius (n : ℕ) : ℝ :=
  sSup (connectedNormDistLapSpectralRadiusSet n)

theorem maxNormDistLapSpectralRadius_def (n : ℕ) :
    maxNormDistLapSpectralRadius n = sSup (connectedNormDistLapSpectralRadiusSet n) := rfl

@[simp] theorem maxNormDistLapSpectralRadius_zero : maxNormDistLapSpectralRadius 0 = 0 := by
  have hempty : connectedNormDistLapSpectralRadiusSet 0 = ∅ := by
    ext r; simp only [mem_connectedNormDistLapSpectralRadiusSet, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    intro G hG; exact absurd hG.nonempty (by simp)
  rw [maxNormDistLapSpectralRadius_def, hempty, Real.sSup_empty]

/-- On `1` vertex, the maximum normalized distance Laplacian spectral radius is `0`. -/
@[simp] theorem maxNormDistLapSpectralRadius_one : maxNormDistLapSpectralRadius 1 = 0 := by
  have hset : connectedNormDistLapSpectralRadiusSet 1 = {0} := by
    ext r; simp only [mem_connectedNormDistLapSpectralRadiusSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨G, _, rfl⟩; exact normDistLapSpectralRadius_subsingleton G
    · rintro rfl; exact ⟨⊤, connected_top, normDistLapSpectralRadius_top_fin_one⟩
  rw [maxNormDistLapSpectralRadius_def, hset, csSup_singleton]

/-- On `2` vertices, the maximum normalized distance Laplacian spectral radius is `2`. -/
theorem maxNormDistLapSpectralRadius_two : maxNormDistLapSpectralRadius 2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxNormDistLapSpectralRadius_def]
    refine csSup_le (connectedNormDistLapSpectralRadiusSet_nonempty (by omega)) ?_
    rintro _ ⟨G, _, rfl⟩; exact G.normDistLapSpectralRadius_le_two
  · rw [maxNormDistLapSpectralRadius_def, ← normDistLapSpectralRadius_top_fin_two]
    exact le_csSup (connectedNormDistLapSpectralRadiusSet_finite 2).bddAbove
      ⟨⊤, connected_top, rfl⟩

theorem maxNormDistLapSpectralRadius_le_two (n : ℕ) :
    maxNormDistLapSpectralRadius n ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [maxNormDistLapSpectralRadius_def]
    refine csSup_le (connectedNormDistLapSpectralRadiusSet_nonempty hn) ?_
    rintro _ ⟨G, _, rfl⟩; exact G.normDistLapSpectralRadius_le_two

theorem normDistLapSpectralRadius_le_maxNormDistLapSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.normDistLapSpectralRadius ≤ maxNormDistLapSpectralRadius (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hiso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [H] }
  have hHconn : H.Connected := hiso.connected_iff.mp hG
  rw [maxNormDistLapSpectralRadius_def, hiso.normDistLapSpectralRadius_eq]
  refine le_csSup (connectedNormDistLapSpectralRadiusSet_finite _).bddAbove ?_
  exact ⟨H, hHconn, rfl⟩

/-- Explicit barbell lower bound on `maxNormDistLapSpectralRadius n` for `n ≥ 2`:
`2 - 16 / √n ≤ maxNormDistLapSpectralRadius n`. -/
theorem two_sub_maxNormDistLapSpectralRadius_le {n : ℕ} (hn : 2 ≤ n) :
    2 - 16 / Real.sqrt n ≤ maxNormDistLapSpectralRadius n := by
  obtain ⟨G, hG, _, _, hrad⟩ := exists_connected_barbell_normDistLapSpectralRadius_ge hn
  exact hrad.trans (by simpa only [Fintype.card_fin] using
    normDistLapSpectralRadius_le_maxNormDistLapSpectralRadius hG)

/-- First half of Reinhart's second conjecture: as `n → ∞`, the maximum normalized distance
Laplacian spectral radius over connected `n`-vertex graphs tends to `2`. -/
theorem tendsto_maxNormDistLapSpectralRadius_atTop :
    Tendsto maxNormDistLapSpectralRadius atTop (𝓝 2) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ (16 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hlo : Tendsto (fun n : ℕ ↦ 2 - (16 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    exact two_sub_maxNormDistLapSpectralRadius_le hn
  · exact Eventually.of_forall maxNormDistLapSpectralRadius_le_two

/-- Base witness for the barbell realization half at `n = 2`: `cliquePathClique 1 2 1` attains
`maxNormDistLapSpectralRadius 2 = 2`. -/
theorem exists_cliquePathClique_maxNormDistLapSpectralRadius_two :
    ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = 2 + 2 ∧
      (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius =
        maxNormDistLapSpectralRadius 2 := by
  refine ⟨1, 2, 1, le_rfl, by omega, le_rfl, rfl, ?_⟩
  rw [(cliquePathCliqueIsoBarbellGraph le_rfl le_rfl).normDistLapSpectralRadius_eq,
    normDistLapSpectralRadius_barbellGraph_one_zero_one, maxNormDistLapSpectralRadius_two]

/-- A finite simple graph `G` is *extremal* if it is connected and maximizes the normalized
distance Laplacian spectral radius among all connected graphs on `Fintype.card V` vertices. -/
def IsExtremalNormDistLap {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.normDistLapSpectralRadius = maxNormDistLapSpectralRadius (Fintype.card V)

theorem isExtremalNormDistLap_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsExtremalNormDistLap =
      (G.Connected ∧
        G.normDistLapSpectralRadius = maxNormDistLapSpectralRadius (Fintype.card V)) := rfl

@[simp, grind =] theorem isExtremalNormDistLap_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsExtremalNormDistLap ↔
      G.Connected ∧
        G.normDistLapSpectralRadius = maxNormDistLapSpectralRadius (Fintype.card V) := Iff.rfl

/-- Every nonempty finite vertex type admits an extremal connected graph attaining
`maxNormDistLapSpectralRadius (Fintype.card V)`. -/
theorem exists_isExtremalNormDistLap (V : Type*) [Fintype V] [Nonempty V] :
    ∃ G : SimpleGraph V, G.IsExtremalNormDistLap := by
  have hfin := connectedNormDistLapSpectralRadiusSet_finite (Fintype.card V)
  have hne := connectedNormDistLapSpectralRadiusSet_nonempty (Fintype.card_pos (α := V))
  have hmem :
      maxNormDistLapSpectralRadius (Fintype.card V) ∈
        connectedNormDistLapSpectralRadiusSet (Fintype.card V) := by
    rw [maxNormDistLapSpectralRadius_def]
    exact hne.csSup_mem hfin
  obtain ⟨G₀, hG₀conn, hG₀eq⟩ := hmem
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G : SimpleGraph V := G₀.comap e.symm
  have hiso : G₀ ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [G] }
  exact ⟨G, hiso.connected_iff.mp hG₀conn,
    by rw [← hiso.normDistLapSpectralRadius_eq, hG₀eq]⟩

/-- Universal characterization of `IsExtremalNormDistLap` over all connected graphs on
`Fin (Fintype.card V)`. -/
theorem isExtremalNormDistLap_iff_forall {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsExtremalNormDistLap ↔
      G.Connected ∧
        ∀ H : SimpleGraph (Fin (Fintype.card V)), H.Connected →
          H.normDistLapSpectralRadius ≤ G.normDistLapSpectralRadius := by
  rw [isExtremalNormDistLap_iff]
  constructor
  · rintro ⟨hGconn, hGeq⟩
    refine ⟨hGconn, fun H hHconn ↦ ?_⟩
    have hHle := normDistLapSpectralRadius_le_maxNormDistLapSpectralRadius hHconn
    rw [Fintype.card_fin] at hHle
    exact hHle.trans_eq hGeq.symm
  · rintro ⟨hGconn, hmax⟩
    have : Nonempty V := hGconn.nonempty
    refine ⟨hGconn, le_antisymm
      (normDistLapSpectralRadius_le_maxNormDistLapSpectralRadius hGconn) ?_⟩
    rw [maxNormDistLapSpectralRadius_def]
    refine csSup_le (connectedNormDistLapSpectralRadiusSet_nonempty Fintype.card_pos) ?_
    rintro _ ⟨H, hHconn, rfl⟩
    exact hmax H hHconn

/-- Extremality of `normDistLapSpectralRadius` is invariant under graph isomorphism. -/
theorem IsExtremalNormDistLap.iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsExtremalNormDistLap ↔ H.IsExtremalNormDistLap := by
  rw [isExtremalNormDistLap_iff, isExtremalNormDistLap_iff, e.connected_iff,
    e.normDistLapSpectralRadius_eq, Fintype.card_congr e.toEquiv]

/-- Reinhart's second conjecture: as `n → ∞`, the maximum normalized distance Laplacian spectral
radius over connected `n`-vertex graphs tends to `2`, and for every `n ≥ 2` it is achieved by a
clique–path–clique graph `cliquePathClique n₁ n₂ n₃` with `n₁, n₂, n₃ ≥ 1` and
`n₁ + n₂ + n₃ = n + 2`. -/
def ReinhartMaxBarbellConjecture : Prop :=
  Tendsto maxNormDistLapSpectralRadius atTop (𝓝 2) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = n + 2 ∧
      (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius = maxNormDistLapSpectralRadius n

theorem reinhartMaxBarbellConjecture_def :
    ReinhartMaxBarbellConjecture =
      (Tendsto maxNormDistLapSpectralRadius atTop (𝓝 2) ∧
        ∀ n : ℕ, 2 ≤ n → ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = n + 2 ∧
          (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius =
            maxNormDistLapSpectralRadius n) := rfl

/-- Equivalence (under standard Lean axioms) reducing `ReinhartMaxBarbellConjecture` to its open
  clique–path–clique
realization clause. -/
theorem reinhartMaxBarbellConjecture_iff :
    ReinhartMaxBarbellConjecture ↔
      ∀ n : ℕ, 2 ≤ n → ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = n + 2 ∧
        (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius =
          maxNormDistLapSpectralRadius n :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨tendsto_maxNormDistLapSpectralRadius_atTop, h⟩⟩

/-- Conditional on `ReinhartMaxBarbellConjecture`, every `n ≥ 2` admits an extremal
`cliquePathClique` graph. -/
theorem ReinhartMaxBarbellConjecture.exists_isExtremalNormDistLap_cliquePathClique
    (h : ReinhartMaxBarbellConjecture) {n : ℕ} (hn : 2 ≤ n) :
    ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = n + 2 ∧
      (cliquePathClique n₁ n₂ n₃).IsExtremalNormDistLap := by
  obtain ⟨n₁, n₂, n₃, hn₁, hn₂, hn₃, hsum, hrad⟩ := h.2 n hn
  have hcard : Fintype.card (Fin (n₁ - 1) ⊕ Fin n₂ ⊕ Fin (n₃ - 1)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  exact ⟨n₁, n₂, n₃, hn₁, hn₂, hn₃, hsum, connected_cliquePathClique hn₂, by rwa [hcard]⟩

end ExtremalAndConjecture

end SimpleGraph
