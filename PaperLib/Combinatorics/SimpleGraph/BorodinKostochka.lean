module

public import PaperLib.Combinatorics.SimpleGraph.Brooks
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import Mathlib.Data.Finset.Max

/-!
# Borodin–Kostochka Clique Bound, Haxell's Theorem, and Catlin–Kostochka Reduction

Structural chromatic-degree infrastructure around the Borodin–Kostochka conjecture on finite
simple graphs:
1. Brooks' theorem in $\chi/\omega/\Delta$ form
   (`SimpleGraph.chromaticNumber_le_max_cliqueNum_maxDegree`).
2. Lovász's 1966 partition lemma (`SimpleGraph.exists_finset_degree_induce_le`) and the
   Borodin–Kostochka 1977 clique theorem (`SimpleGraph.half_maxDegree_add_one_le_cliqueNum`,
   `SimpleGraph.exists_isNClique_half_maxDegree_add_one`).
3. Haxell's independent transversal theorem
   (`SimpleGraph.exists_isIndepSet_inter_nonempty_of_two_mul_degree_le`).
4. Kostochka's clique-hitting independent set lemma for $k \ge 5$
   (`SimpleGraph.exists_isIndepSet_hits_isNClique`).
5. Hereditary graph classes (`SimpleGraph.IsHereditaryClass`), the canonical open
   `SimpleGraph.BorodinKostochkaConjecture`, and the Catlin–Kostochka reduction to $\Delta = 9$
   (`SimpleGraph.catlin_kostochka_step`,
   `SimpleGraph.satisfiesBorodinKostochka_of_no_nine_vertexCritical`,
   `SimpleGraph.satisfiesBorodinKostochka_of_maxDegree_eq_nine`), with sharpness witnesses.

## References

* Peter Bradshaw, *Cooperative colorings of forests*, arXiv:2204.10968 (2022) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Brooks' Theorem in $\chi/\omega/\Delta$ Form -/

section BrooksMaxForm

variable {V : Type*}

private lemma maxDegree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun v ↦
    (Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans (G.degree_le_maxDegree v.val)

private lemma chromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  G.chromaticNumber_le_degeneracy_add_one.trans
    (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)

/-- **Brooks' Theorem in $\chi/\omega/\Delta$ form**: every finite simple graph with
$\Delta(G) \ge 3$ satisfies $\chi(G) \le \max(\omega(G), \Delta(G))$. -/
theorem chromaticNumber_le_max_cliqueNum_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 3 ≤ G.maxDegree) :
    G.chromaticNumber ≤ (max G.cliqueNum G.maxDegree : ℕ) := by
  by_cases hcl : G.CliqueFree (G.maxDegree + 1)
  · exact (colorable_of_maxDegree_le_of_cliqueFree hΔ le_rfl hcl).chromaticNumber_le.trans
      (by exact_mod_cast le_max_right G.cliqueNum G.maxDegree)
  · have hω : G.maxDegree + 1 ≤ G.cliqueNum := by
      rw [CliqueFree] at hcl; push Not at hcl
      obtain ⟨s, hs⟩ := hcl; exact hs.card_eq ▸ hs.isClique.card_le_cliqueNum
    exact G.chromaticNumber_le_maxDegree_add_one.trans
      (by exact_mod_cast hω.trans (le_max_left G.cliqueNum G.maxDegree))

end BrooksMaxForm

/-! ### 2. Lovász's Partition Lemma and Borodin–Kostochka Clique Theorem -/

section LovaszBorodinKostochka

variable {V : Type*}

private lemma degree_induce_finset_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (v : (A : Set V)) :
    (G.induce (A : Set V)).degree v = #(G.neighborFinset v.val ∩ A) := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce
          (A : Set V)) v w).mp hw),
        w.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
    ⟨⟨w, (Finset.mem_inter.mp hw).2⟩, (mem_neighborFinset (G.induce (A : Set V)) v _).mpr
      ((mem_neighborFinset G v.val w).mp (Finset.mem_inter.mp hw).1), rfl⟩

private lemma sum_inter_insert_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∉ S) :
    ∑ v ∈ insert u S, #(G.neighborFinset v ∩ insert u S) =
      (∑ v ∈ S, #(G.neighborFinset v ∩ S)) + 2 * #(G.neighborFinset u ∩ S) := by
  have h1 : G.neighborFinset u ∩ insert u S = G.neighborFinset u ∩ S := by
    ext w; simp only [Finset.mem_inter, Finset.mem_insert, mem_neighborFinset]
    exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, h.resolve_left hw.ne'⟩, fun ⟨hw, h⟩ ↦ ⟨hw, Or.inr h⟩⟩
  rw [Finset.sum_insert hu, h1]
  have hterm : ∀ v ∈ S, #(G.neighborFinset v ∩ insert u S) =
      #(G.neighborFinset v ∩ S) + if G.Adj u v then 1 else 0 := fun v _ ↦ by
    by_cases hadj : G.Adj u v
    · have heq : G.neighborFinset v ∩ insert u S = insert u (G.neighborFinset v ∩ S) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, mem_neighborFinset]
        exact ⟨fun ⟨hw, h⟩ ↦ h.elim Or.inl fun hs ↦ Or.inr ⟨hw, hs⟩,
          fun h ↦ h.elim (fun hw ↦ ⟨hw ▸ hadj.symm, Or.inl hw⟩) fun ⟨hw, hs⟩ ↦ ⟨hw, Or.inr hs⟩⟩
      simp only [heq, Finset.card_insert_of_notMem (fun h ↦ hu (Finset.mem_inter.mp h).2),
        hadj, ↓reduceIte]
    · have heq : G.neighborFinset v ∩ insert u S = G.neighborFinset v ∩ S := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, mem_neighborFinset]
        exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, h.resolve_left fun heq ↦ hadj (heq ▸ hw).symm⟩,
          fun ⟨hw, h⟩ ↦ ⟨hw, Or.inr h⟩⟩
      simp only [heq, hadj, ↓reduceIte, add_zero]
  have h2 : ∑ v ∈ S, #(G.neighborFinset v ∩ insert u S) =
      (∑ v ∈ S, #(G.neighborFinset v ∩ S)) + #(G.neighborFinset u ∩ S) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, and_comm]
  omega

private lemma lovasz_part_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d₁ d₂ : ℕ} (hsum : G.maxDegree ≤ d₁ + d₂ + 1)
    {A : Finset V} {u : V} (huA : u ∈ A)
    (hmin : d₂ * (∑ v ∈ A, #(G.neighborFinset v ∩ A)) +
        d₁ * (∑ v ∈ Aᶜ, #(G.neighborFinset v ∩ Aᶜ)) ≤
      d₂ * (∑ v ∈ A.erase u, #(G.neighborFinset v ∩ A.erase u)) +
        d₁ * (∑ v ∈ (A.erase u)ᶜ, #(G.neighborFinset v ∩ (A.erase u)ᶜ)))
    (hd₂ : 1 ≤ d₂) : #(G.neighborFinset u ∩ A) ≤ d₁ := by
  by_contra hgt; push Not at hgt
  set a := #(G.neighborFinset u ∩ A); set b := #(G.neighborFinset u ∩ Aᶜ)
  have hdeg : a + b = G.degree u := by
    rw [← Finset.card_union_of_disjoint
        (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ,
      card_neighborFinset_eq_degree]
  have hle : a + b ≤ d₁ + d₂ + 1 := hdeg.le.trans ((G.degree_le_maxDegree u).trans hsum)
  have hS1 : ∑ v ∈ A, #(G.neighborFinset v ∩ A) =
      (∑ v ∈ A.erase u, #(G.neighborFinset v ∩ A.erase u)) + 2 * a := by
    have h := sum_inter_insert_eq G (S := A.erase u) (u := u) (Finset.notMem_erase u A)
    have ha_eq : #(G.neighborFinset u ∩ A.erase u) = a := by
      congr 1; ext w; simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.ne', h2⟩⟩
    rwa [Finset.insert_erase huA, ha_eq] at h
  have hS2 : ∑ v ∈ (A.erase u)ᶜ, #(G.neighborFinset v ∩ (A.erase u)ᶜ) =
      (∑ v ∈ Aᶜ, #(G.neighborFinset v ∩ Aᶜ)) + 2 * b := by
    rw [show (A.erase u)ᶜ = insert u Aᶜ by ext w; by_cases hw : w = u <;> simp [hw, huA]]
    exact sum_inter_insert_eq G (S := Aᶜ) (u := u) (by simp [huA])
  have hcmp : d₂ * a ≤ d₁ * b := by rw [hS1, hS2] at hmin; nlinarith
  have h1 : d₂ * (d₁ + 1) ≤ d₂ * a := Nat.mul_le_mul_left d₂ hgt
  have h2 : d₁ * b ≤ d₁ * d₂ := Nat.mul_le_mul_left d₁ (by omega)
  nlinarith

/-- **Lovász's Partition Lemma (1966)**: if `G` is a finite simple graph with
`G.maxDegree ≤ d₁ + d₂ + 1` and `1 ≤ d₁`, `1 ≤ d₂`, then `V` admits a partition into `A` and `Aᶜ`
such that `G[A]` has maximum degree at most `d₁` and `G[Aᶜ]` has maximum degree at most `d₂`. -/
theorem exists_finset_degree_induce_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hsum : G.maxDegree ≤ d₁ + d₂ + 1) :
    ∃ A : Finset V,
      (∀ v : (A : Set V), (G.induce (A : Set V)).degree v ≤ d₁) ∧
      (∀ v : ((Aᶜ : Finset V) : Set V), (G.induce ((Aᶜ : Finset V) : Set V)).degree v ≤ d₂) := by
  let Φ : Finset V → ℕ := fun A ↦
    d₂ * (∑ v ∈ A, #(G.neighborFinset v ∩ A)) + d₁ * (∑ v ∈ Aᶜ, #(G.neighborFinset v ∩ Aᶜ))
  obtain ⟨A, _, hmin⟩ := Finset.exists_min_image Finset.univ Φ ⟨∅, Finset.mem_univ _⟩
  refine ⟨A, fun ⟨u, huA⟩ ↦ ?_, fun ⟨u, huAc⟩ ↦ ?_⟩
  · rw [degree_induce_finset_eq]
    exact lovasz_part_bound hsum huA (hmin (A.erase u) (Finset.mem_univ _)) hd₂
  · rw [degree_induce_finset_eq]
    exact lovasz_part_bound (by omega) huAc (by
      simpa [Φ, compl_compl, add_comm] using hmin (Aᶜ.erase u)ᶜ (Finset.mem_univ _)) hd₁

private lemma colorable_add_of_partition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {d₁ d₂ : ℕ}
    (h₁ : (G.induce (A : Set V)).Colorable d₁)
    (h₂ : (G.induce ((Aᶜ : Finset V) : Set V)).Colorable d₂) : G.Colorable (d₁ + d₂) := by
  obtain ⟨c₁⟩ := h₁; obtain ⟨c₂⟩ := h₂
  refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ A then Fin.castAdd d₂ (c₁ ⟨v, hv⟩)
    else Fin.natAdd d₁ (c₂ ⟨v, Finset.mem_compl.mpr hv⟩)) fun {u v} huv ↦ ?_⟩
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp only [hu, hv, ↓reduceDIte]
  · exact fun h ↦ c₁.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Fin.castAdd_injective d₁ d₂ h)
  · exact fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  · exact fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  · exact fun h ↦ c₂.valid (v := ⟨u, Finset.mem_compl.mpr hu⟩) (w := ⟨v, Finset.mem_compl.mpr hv⟩)
      huv (Fin.natAdd_injective d₂ d₁ h)

private lemma cliqueFree_induce_set {G : SimpleGraph V} {m : ℕ} (h : G.CliqueFree m) (S : Set V) :
    (G.induce S).CliqueFree m := fun s hs ↦
  h (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨fun _ ha _ hb hab ↦ by
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha; obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
    exact hs.isClique ha' hb' (fun hEq ↦ hab (congrArg Subtype.val hEq)), by simpa using hs.card_eq⟩

/-- **Borodin–Kostochka Clique Theorem (1977)**: every finite simple graph with
$\chi(G) = \Delta(G) \ge 7$ satisfies $\omega(G) \ge \lfloor(\Delta(G) + 1) / 2\rfloor$. -/
theorem half_maxDegree_add_one_le_cliqueNum [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 7 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree) :
    (G.maxDegree + 1) / 2 ≤ G.cliqueNum := by
  classical
  set d₁ : ℕ := (G.maxDegree - 1) / 2; set d₂ : ℕ := G.maxDegree - 1 - d₁
  by_contra hlt; push Not at hlt
  have hcf : G.CliqueFree (d₁ + 1) := fun s hs ↦ by
    have := hs.isClique.card_le_cliqueNum; rw [hs.card_eq] at this; omega
  obtain ⟨A, hA₁, hA₂⟩ := exists_finset_degree_induce_le (G := G) (d₁ := d₁) (d₂ := d₂)
    (by omega) (by omega) (by omega)
  have hcol : G.Colorable (G.maxDegree - 1) := (by omega : d₁ + d₂ = G.maxDegree - 1) ▸
    colorable_add_of_partition
      (colorable_of_forall_degree_le_of_cliqueFree (by omega) hA₁ (cliqueFree_induce_set hcf _))
      (colorable_of_forall_degree_le_of_cliqueFree (by omega) hA₂
        ((cliqueFree_induce_set hcf _).mono (by omega : d₁ + 1 ≤ d₂ + 1)))
  have hle : G.chromaticNumber ≤ (G.maxDegree - 1 : ℕ) := hcol.chromaticNumber_le
  rw [hchi] at hle
  have : G.maxDegree ≤ G.maxDegree - 1 := by exact_mod_cast hle
  omega

/-- Clique-witness form of the **Borodin–Kostochka Clique Theorem (1977)**: every finite simple
graph with $\chi(G) = \Delta(G) \ge 7$ contains a clique of order
$\lfloor(\Delta(G) + 1) / 2\rfloor$. -/
theorem exists_isNClique_half_maxDegree_add_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 7 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree) :
    ∃ S : Finset V, G.IsNClique ((G.maxDegree + 1) / 2) S := by
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨S, hSQ, hScard⟩ := Finset.exists_subset_card_eq
    (hQ.card_eq.symm ▸ half_maxDegree_add_one_le_cliqueNum hΔ hchi)
  exact ⟨S, hQ.isClique.subset (Finset.coe_subset.mpr hSQ), hScard⟩

end LovaszBorodinKostochka

/-! ### 3. Haxell's Independent Transversal Theorem -/

section HaxellTheorem

variable {V : Type*}

private def IsPartialTrans [DecidableEq V] (H : SimpleGraph V) {ι : Type*}
    (P : ι → Finset V) (i₀ : ι) (T : Finset V) : Prop :=
  H.IsIndepSet (T : Set V) ∧ (∀ x ∈ T, ∃ i, i ≠ i₀ ∧ x ∈ P i) ∧
  T ∩ P i₀ = ∅ ∧ ∀ i, i ≠ i₀ → #(T ∩ P i) = 1

private def IsFullTrans [DecidableEq V] (H : SimpleGraph V) {ι : Type*}
    (P : ι → Finset V) (I : Finset V) : Prop :=
  H.IsIndepSet (I : Set V) ∧ (∀ x ∈ I, ∃ i, x ∈ P i) ∧ ∀ i, #(I ∩ P i) = 1

private def haxellClusters [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) : List V → Finset ι
  | [] => {i₀}
  | w :: ws =>
    haxellClusters H P i₀ T ws ∪ Finset.univ.filter (fun i ↦ ∃ x ∈ T ∩ P i, H.Adj w x)

private def haxellC [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) (k : ℕ) : Finset ι :=
  haxellClusters H P i₀ T (W.take k).reverse

private lemma haxellC_succ [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) {k : ℕ} (hk : k < W.length) :
    haxellC H P i₀ T W (k + 1) =
      haxellC H P i₀ T W k ∪ Finset.univ.filter (fun i ↦ ∃ x ∈ T ∩ P i, H.Adj W[k] x) := by
  simp only [haxellC, List.take_succ_eq_append_getElem hk, List.reverse_append,
    List.reverse_singleton, List.singleton_append, haxellClusters]

private lemma haxellC_mono [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ W.length) :
    haxellC H P i₀ T W j ⊆ haxellC H P i₀ T W k := by
  induction k with
  | zero => exact (by omega : j = 0) ▸ Finset.Subset.refl _
  | succ k ih =>
    by_cases hjeq : j = k + 1
    · exact hjeq ▸ Finset.Subset.refl _
    · rw [haxellC_succ H P i₀ T W (by omega)]
      exact (ih (by omega) (by omega)).trans Finset.subset_union_left

private def IsFeasibleSeq [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) : Prop :=
  W.Nodup ∧ (∀ a ∈ W, ∀ b ∈ W, ¬ H.Adj a b) ∧
  ∀ (k : ℕ) (hk : k < W.length),
    (∃ i ∈ haxellC H P i₀ T W k, W[k] ∈ P i) ∧
    (∀ i ∈ haxellC H P i₀ T W k, ∀ x ∈ T ∩ P i, ¬ H.Adj W[k] x) ∧
    (∃ i ∉ haxellC H P i₀ T W k, ∃ x ∈ T ∩ P i, H.Adj W[k] x)

private lemma haxellC_card_gt [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) (hfeas : IsFeasibleSeq H P i₀ T W) :
    ∀ k ≤ W.length, k + 1 ≤ #(haxellC H P i₀ T W k) := by
  intro k hk
  induction k with
  | zero => simp [haxellC, haxellClusters]
  | succ k ih =>
    have hlt : k < W.length := by omega
    rw [haxellC_succ H P i₀ T W hlt]
    obtain ⟨i, hi_nmem, x, hx, hadj⟩ := (hfeas.2.2 k hlt).2.2
    have hss : haxellC H P i₀ T W k ⊂ haxellC H P i₀ T W k ∪
        Finset.univ.filter (fun j ↦ ∃ y ∈ T ∩ P j, H.Adj W[k] y) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hi_nmem <|
        heq ▸ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hadj⟩)⟩
    have := Finset.card_lt_card hss; have := ih (by omega); omega

private def haxellDigit [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) (k : ℕ) : ℕ :=
  if k < W.length then #(haxellC H P i₀ T W (k + 1)) else Fintype.card ι + 1

private def haxellWeight [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card ι),
    haxellDigit H P i₀ T W k * (Fintype.card ι + 2) ^ (Fintype.card ι - 1 - k)

private lemma haxellWeight_lt_of_prefix_lt (m : ℕ) (f g : ℕ → ℕ) (j : ℕ)
    (hj : j < m) (hpre : ∀ k < j, f k = g k) (hgt : f j < g j)
    (hbound : ∀ k < m, f k ≤ m + 1) :
    ∑ k ∈ Finset.range m, f k * (m + 2) ^ (m - 1 - k) <
      ∑ k ∈ Finset.range m, g k * (m + 2) ^ (m - 1 - k) := by
  set B := m + 2; set L := m - 1 - j
  have hsplit : ∀ h : ℕ → ℕ, ∑ k ∈ Finset.range m, h k * B ^ (m - 1 - k) =
      (∑ k ∈ Finset.range j, h k * B ^ (m - 1 - k)) + h j * B ^ L +
      ∑ k ∈ Finset.Ico (j + 1) m, h k * B ^ (m - 1 - k) := fun h ↦ by
    rw [show Finset.range m = Finset.range (j + 1) ∪ Finset.Ico (j + 1) m by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), Finset.sum_range_succ]
  rw [hsplit f, hsplit g, Finset.sum_congr rfl fun k hk ↦ by rw [hpre k (Finset.mem_range.mp hk)]]
  have htail : ∑ k ∈ Finset.Ico (j + 1) m, f k * B ^ (m - 1 - k) ≤
      ∑ t ∈ Finset.range L, (B - 1) * B ^ t :=
    (Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _
      (by have := hbound k (Finset.mem_Ico.mp hk).2; omega)).trans_eq <|
      Finset.sum_bij (fun k _ ↦ m - 1 - k)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
        (fun _ h1 _ h2 _ ↦ by simp only [Finset.mem_Ico] at h1 h2; omega)
        (fun t ht ↦ by
          simp only [Finset.mem_range] at ht
          exact ⟨m - 1 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  have hgeom : ∑ t ∈ Finset.range L, (B - 1) * B ^ t = B ^ L - 1 := by
    clear htail hsplit
    induction L with
    | zero => simp
    | succ l ihl =>
      rw [Finset.sum_range_succ, ihl]
      have hpos : 1 ≤ B ^ l := Nat.one_le_pow l B (by omega)
      have hpow : B ^ (l + 1) = B ^ l + (B - 1) * B ^ l := by
        calc B ^ (l + 1) = (1 + (B - 1)) * B ^ l := by rw [pow_succ', show 1 + (B - 1) = B by omega]
          _ = B ^ l + (B - 1) * B ^ l := by rw [add_mul, one_mul]
      omega
  have hpos : 1 ≤ B ^ L := Nat.one_le_pow L B (by omega)
  have hstep : f j * B ^ L + B ^ L ≤ g j * B ^ L :=
    (show f j * B ^ L + B ^ L = (f j + 1) * B ^ L by ring).le.trans (Nat.mul_le_mul_right _ hgt)
  omega

private lemma haxell_first_step [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V) (W : List V)
    {i : ι} (hi_ne : i ≠ i₀) (hi_C : i ∈ haxellC H P i₀ T W W.length) :
    ∃ j < W.length, i ∉ haxellC H P i₀ T W j ∧ i ∈ haxellC H P i₀ T W (j + 1) := by
  classical
  have hex : ∃ n, n ≤ W.length ∧ i ∈ haxellC H P i₀ T W n := ⟨W.length, le_rfl, hi_C⟩
  have hn_spec := Nat.find_spec hex
  have hn_pos : 0 < Nat.find hex := by
    by_contra h0; have hmem0 := hn_spec.2; rw [show Nat.find hex = 0 by omega] at hmem0
    exact hi_ne (Finset.mem_singleton.mp (hmem0 : i ∈ ({i₀} : Finset ι)))
  refine ⟨Nat.find hex - 1, by omega, fun hm ↦ Nat.find_min hex (by omega) ⟨by omega, hm⟩,
    by rw [Nat.sub_add_cancel hn_pos]; exact hn_spec.2⟩

private lemma exists_next_vertex_of_feasible [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d) (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcard : ∀ i, 2 * d ≤ #(P i)) (i₀ : ι) (T : Finset V) (hT : IsPartialTrans H P i₀ T)
    (W : List V) (hfeas : IsFeasibleSeq H P i₀ T W) :
    ∃ v ∈ (haxellC H P i₀ T W W.length).biUnion P,
      v ∉ W ∧ (∀ w ∈ W, ¬ H.Adj v w) ∧
      (∀ i ∈ haxellC H P i₀ T W W.length, ∀ x ∈ T ∩ P i, ¬ H.Adj v x) := by
  classical
  set C := haxellC H P i₀ T W W.length; set U := C.biUnion P
  set Wset : Finset V := W.toFinset
  set NW : Finset V := Wset.biUnion (fun w ↦ H.neighborFinset w)
  set T_in : Finset V := (C.erase i₀).biUnion (fun i ↦ T ∩ P i)
  set NT_in : Finset V := T_in.biUnion (fun x ↦ H.neighborFinset x \ Wset)
  set Bad : Finset V := Wset ∪ NW ∪ NT_in
  have hU_card : 2 * d * #C ≤ #U := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    exact (show 2 * d * #C = ∑ _i ∈ C, 2 * d by simp [mul_comm]).le.trans
      (Finset.sum_le_sum fun i _ ↦ hcard i)
  have hC_ge : W.length + 1 ≤ #C := haxellC_card_gt H P i₀ T W hfeas W.length le_rfl
  have hWset_card : #Wset = W.length := List.toFinset_card_of_nodup hfeas.1
  have hNW_card : #NW ≤ d * W.length := calc
    #NW ≤ ∑ w ∈ Wset, #(H.neighborFinset w) := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ Wset, d := Finset.sum_le_sum fun w _ ↦ by
      rw [card_neighborFinset_eq_degree]; exact hdeg w
    _ = d * W.length := by rw [Finset.sum_const, smul_eq_mul, hWset_card, mul_comm]
  have hi₀_mem : i₀ ∈ C := haxellC_mono H P i₀ T W (Nat.zero_le _) le_rfl
    (by change i₀ ∈ ({i₀} : Finset ι); exact Finset.mem_singleton_self i₀)
  have hTin_card : #T_in = #C - 1 := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦
        (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right),
      Finset.sum_congr rfl fun i hi ↦ hT.2.2.2 i (Finset.mem_erase.mp hi).1,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi₀_mem]
  have hNTin_card : #NT_in ≤ (d - 1) * (#C - 1) := by
    refine Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (by rw [Finset.sum_const, smul_eq_mul, hTin_card, mul_comm])
    obtain ⟨i, hi_er, hxTP⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hi_ne, hi_C⟩ := Finset.mem_erase.mp hi_er
    obtain ⟨j, hj_lt, hj_not, hj_in⟩ := haxell_first_step P i₀ T W hi_ne hi_C
    rw [haxellC_succ H P i₀ T W hj_lt] at hj_in
    obtain ⟨y, hyTP, hadj_y⟩ :=
      (Finset.mem_filter.mp ((Finset.mem_union.mp hj_in).resolve_left hj_not)).2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hT.2.2.2 i hi_ne)
    have hy_eq : y = x :=
      (Finset.mem_singleton.mp (hz ▸ hyTP)).trans (Finset.mem_singleton.mp (hz ▸ hxTP)).symm
    have hwk_W : W[j] ∈ Wset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hwk_nbr : W[j] ∈ H.neighborFinset x := (mem_neighborFinset H x _).mpr (hy_eq ▸ hadj_y).symm
    calc #(H.neighborFinset x \ Wset) ≤ #((H.neighborFinset x).erase W[j]) :=
          Finset.card_le_card fun z hz ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_sdiff.mp hz).2 (heq ▸ hwk_W), (Finset.mem_sdiff.mp hz).1⟩
      _ = H.degree x - 1 := by rw [Finset.card_erase_of_mem hwk_nbr, card_neighborFinset_eq_degree]
      _ ≤ d - 1 := Nat.sub_le_sub_right (hdeg x) 1
  have hBad_card : #Bad < #U := by
    have h1 : #Bad ≤ #Wset + #NW + #NT_in :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : (d + 1) * W.length ≤ (d + 1) * (#C - 1) := Nat.mul_le_mul_left (d + 1) (by omega)
    have h3 : (d + 1) * (#C - 1) + (d - 1) * (#C - 1) = 2 * d * (#C - 1) := by
      rw [← add_mul, show (d + 1) + (d - 1) = 2 * d by omega]
    have h4 : 2 * d * (#C - 1) + 2 * d = 2 * d * #C := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith
  obtain ⟨v, hvU, hvBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_card
  have hv_nW : v ∉ Wset := fun h ↦ hvBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hv_nNW : v ∉ NW := fun h ↦ hvBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hv_nNT : v ∉ NT_in := fun h ↦ hvBad (Finset.mem_union_right _ h)
  refine ⟨v, hvU, fun h ↦ hv_nW (List.mem_toFinset.mpr h), fun w hw hadj ↦
    hv_nNW (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw,
      (mem_neighborFinset H w v).mpr hadj.symm⟩), fun i hi x hxTP hadj ↦ ?_⟩
  by_cases hii₀ : i = i₀
  · subst hii₀; rw [hT.2.2.1] at hxTP; exact (Finset.notMem_empty _ hxTP).elim
  · exact hv_nNT (Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hii₀, hi⟩, hxTP⟩,
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H x v).mpr hadj.symm, hv_nW⟩⟩)

private lemma haxell_insert_i0 [DecidableEq V] {H : SimpleGraph V} {ι : Type*}
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (i₀ : ι)
    {T : Finset V} (hT : IsPartialTrans H P i₀ T) {v : V} (hv_P₀ : v ∈ P i₀)
    (hv_nadjT : ∀ x ∈ T, ¬ H.Adj v x) : IsFullTrans H P (insert v T) := by
  refine ⟨fun a ha b hb hab hadj ↦ ?_, fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨i₀, h ▸ hv_P₀⟩)
        fun hxT ↦ let ⟨i, _, hxi⟩ := hT.2.1 x hxT; ⟨i, hxi⟩, fun i ↦ ?_⟩
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact hab rfl
    · exact hv_nadjT b hb' hadj
    · exact hv_nadjT a ha' hadj.symm
    · exact hT.1 ha' hb' hab hadj
  · by_cases hii : i = i₀
    · rw [hii, show insert v T ∩ P i₀ = {v} from by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨h, hxP⟩ ↦ h.resolve_right fun hxT ↦ ?_, fun h ↦ ⟨Or.inl h, h ▸ hv_P₀⟩⟩
        have : x ∈ T ∩ P i₀ := Finset.mem_inter.mpr ⟨hxT, hxP⟩
        rw [hT.2.2.1] at this; exact Finset.notMem_empty _ this, Finset.card_singleton]
    · have hv_nP : v ∉ P i := Finset.disjoint_left.mp (hdisj (Ne.symm hii)) hv_P₀
      rw [show insert v T ∩ P i = T ∩ P i from by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h, hxP⟩ ↦ ⟨h.resolve_left (fun heq ↦ hv_nP (heq ▸ hxP)), hxP⟩,
          fun ⟨hxT, hxP⟩ ↦ ⟨Or.inr hxT, hxP⟩⟩]
      exact hT.2.2.2 i hii

private lemma haxell_insert_free [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (i₀ : ι) :
    ∀ (r : ℕ) (T : Finset V) (W : List V) (v : V),
      W.length = r → IsPartialTrans H P i₀ T → IsFeasibleSeq H P i₀ T W →
      v ∈ (haxellC H P i₀ T W W.length).biUnion P →
      (∀ w ∈ W, ¬ H.Adj v w) → (∀ x ∈ T, ¬ H.Adj v x) →
      (∃ I : Finset V, IsFullTrans H P I) ∨
      (∃ (T' : Finset V) (W' : List V) (k₀ : ℕ),
        IsPartialTrans H P i₀ T' ∧ IsFeasibleSeq H P i₀ T' W' ∧ k₀ < r ∧
        (∀ k < k₀, haxellDigit H P i₀ T' W' k = haxellDigit H P i₀ T W k) ∧
        haxellDigit H P i₀ T' W' k₀ < haxellDigit H P i₀ T W k₀) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ihr =>
    intro T W v hlen hT hfeas hvU hv_nadjW hv_nadjT
    obtain ⟨i_v, hi_v_C, hv_P⟩ := Finset.mem_biUnion.mp hvU
    by_cases hi_v_eq : i_v = i₀
    · exact Or.inl ⟨insert v T, haxell_insert_i0 P hdisj i₀ hT (hi_v_eq ▸ hv_P) hv_nadjT⟩
    · obtain ⟨x_old, hx_old_eq⟩ := Finset.card_eq_one.mp (hT.2.2.2 i_v hi_v_eq)
      have hx_old_P : x_old ∈ P i_v :=
        (Finset.mem_inter.mp (hx_old_eq ▸ Finset.mem_singleton_self x_old)).2
      obtain ⟨j, hj_lt, hi_v_notCj, hmem_j1⟩ := haxell_first_step P i₀ T W hi_v_eq hi_v_C
      let T' : Finset V := insert v (T.erase x_old)
      have hT'_inter : ∀ i, i ≠ i_v → T' ∩ P i = T ∩ P i := fun i hii ↦ by
        have hv_nP : v ∉ P i := Finset.disjoint_left.mp (hdisj hii.symm) hv_P
        have hx_nP : x_old ∉ P i := Finset.disjoint_left.mp (hdisj hii.symm) hx_old_P
        ext y; simp only [T', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h, hyP⟩ ↦ h.elim (fun heq ↦ (hv_nP (heq ▸ hyP)).elim) fun ⟨_, hyT⟩ ↦ ⟨hyT, hyP⟩,
          fun ⟨hyT, hyP⟩ ↦ ⟨Or.inr ⟨fun heq ↦ hx_nP (heq ▸ hyP), hyT⟩, hyP⟩⟩
      have hT'_iv : T' ∩ P i_v = {v} := by
        ext y
        simp only [T', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun ⟨h, hyP⟩ ↦ h.resolve_right fun ⟨hne, hyT⟩ ↦
            hne (Finset.mem_singleton.mp (hx_old_eq ▸ Finset.mem_inter.mpr ⟨hyT, hyP⟩)),
          fun hy ↦ ⟨Or.inl hy, hy ▸ hv_P⟩⟩
      have hT' : IsPartialTrans H P i₀ T' :=
        ⟨fun a ha b hb hab hadj ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
            · exact hab rfl
            · exact hv_nadjT b (Finset.mem_of_mem_erase hb') hadj
            · exact hv_nadjT a (Finset.mem_of_mem_erase ha') hadj.symm
            · exact hT.1 (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab hadj,
          fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨i_v, hi_v_eq, h ▸ hv_P⟩)
            fun hx' ↦ hT.2.1 x (Finset.mem_of_mem_erase hx'),
          by rw [hT'_inter i₀ (Ne.symm hi_v_eq), hT.2.2.1],
          fun i hi ↦ by
            by_cases hii : i = i_v
            · rw [hii, hT'_iv, Finset.card_singleton]
            · rw [hT'_inter i hii]; exact hT.2.2.2 i hi⟩
      have hC_eq : ∀ k ≤ j, haxellC H P i₀ T' W k = haxellC H P i₀ T W k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [haxellC_succ H P i₀ T' W (by omega), haxellC_succ H P i₀ T W (by omega),
            ihk (by omega)]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hii : i = i_v
          · rw [hii]; refine ⟨fun ⟨x, hx, hadj⟩ ↦ ?_, fun ⟨x, hx, hadj⟩ ↦ ?_⟩
            · rw [hT'_iv, Finset.mem_singleton] at hx
              exact (hv_nadjW W[k] (List.getElem_mem _) (hx ▸ hadj.symm)).elim
            · exact (hi_v_notCj (haxellC_mono H P i₀ T W hk hj_lt.le <| by
                rw [haxellC_succ H P i₀ T W (by omega)]
                exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hadj⟩))).elim
          · rw [hT'_inter i hii]
      have hC_take : ∀ {L k : ℕ}, k ≤ L →
          haxellC H P i₀ T' (W.take L) k = haxellC H P i₀ T' W k := fun hkl ↦ by
        simp only [haxellC, List.take_take, Nat.min_eq_left hkl]
      have hfeas_take : ∀ (L : ℕ), L ≤ j + 1 →
          (L = j + 1 → ∃ i ∉ haxellC H P i₀ T' W j, ∃ x ∈ T' ∩ P i, H.Adj W[j] x) →
          IsFeasibleSeq H P i₀ T' (W.take L) := fun L hL htop ↦ by
        refine ⟨hfeas.1.sublist (List.take_sublist _ _),
          fun a ha b hb ↦ hfeas.2.1 a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb),
          fun k hk ↦ ?_⟩
        rw [List.length_take_of_le (by omega)] at hk
        have hkW : k < W.length := by omega
        rw [List.getElem_take, hC_take (by omega), hC_eq k (by omega)]
        have hfk := hfeas.2.2 k hkW
        refine ⟨hfk.1, fun i hi x hxTP ↦ hfk.2.1 i hi x (hT'_inter i (fun heq ↦
            hi_v_notCj (haxellC_mono H P i₀ T W (by omega : k ≤ j) hj_lt.le (heq ▸ hi))) ▸ hxTP),
          ?_⟩
        by_cases hkj : k = j
        · subst hkj; rw [← hC_eq k le_rfl]; exact htop (by omega)
        · obtain ⟨i, hi_notCk, x, hxTP, hadj⟩ := hfk.2.2
          have hii : i ≠ i_v := fun heq ↦ hi_v_notCj <|
            haxellC_mono H P i₀ T W (by omega : k + 1 ≤ j) hj_lt.le <| by
              rw [haxellC_succ H P i₀ T W hkW]
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, heq ▸ hxTP, hadj⟩)
          exact ⟨i, hi_notCk, x, (hT'_inter i hii).symm ▸ hxTP, hadj⟩
      by_cases hwj_has : ∃ i ∉ haxellC H P i₀ T' W j, ∃ x ∈ T' ∩ P i, H.Adj W[j] x
      · right
        let W' : List V := W.take (j + 1)
        have hW'_len : W'.length = j + 1 := List.length_take_of_le (by omega)
        refine ⟨T', W', j, hT', hfeas_take (j + 1) le_rfl (fun _ ↦ hwj_has), by omega,
          fun k hk ↦ ?_, ?_⟩
        · simp only [haxellDigit, show k < W.length by omega, show k < W'.length by omega,
            ↓reduceIte]
          rw [hC_take (by omega : k + 1 ≤ j + 1), hC_eq (k + 1) hk]
        · simp only [haxellDigit, hj_lt, show j < W'.length by omega, ↓reduceIte]
          rw [hC_take le_rfl, show haxellC H P i₀ T' W (j + 1) =
              (haxellC H P i₀ T W (j + 1)).erase i_v from by
            rw [haxellC_succ H P i₀ T' W hj_lt, haxellC_succ H P i₀ T W hj_lt, hC_eq j le_rfl]
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            by_cases hii : i = i_v
            · rw [hii]; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_or]
              refine ⟨hi_v_notCj, fun ⟨x, hx, hadj⟩ ↦ ?_⟩
              rw [hT'_iv, Finset.mem_singleton] at hx
              exact hv_nadjW W[j] (List.getElem_mem _) (hx ▸ hadj.symm)
            · simp only [hii, ne_eq, not_false_eq_true, true_and, hT'_inter i hii],
            Finset.card_erase_of_mem hmem_j1]
          have := Finset.card_pos.mpr ⟨i_v, hmem_j1⟩; omega
      · push Not at hwj_has
        let Wj : List V := W.take j
        have hWj_len : Wj.length = j := List.length_take_of_le hj_lt.le
        have hwj_U : W[j] ∈ (haxellC H P i₀ T' Wj Wj.length).biUnion P := by
          rw [hWj_len, hC_take le_rfl, hC_eq j le_rfl]
          obtain ⟨i_w, hi_w, hwP⟩ := (hfeas.2.2 j hj_lt).1
          exact Finset.mem_biUnion.mpr ⟨i_w, hi_w, hwP⟩
        have hwj_nT' : ∀ x ∈ T', ¬ H.Adj W[j] x := fun x hxT' ↦ by
          obtain ⟨i, _, hxP⟩ := hT'.2.1 x hxT'
          by_cases hiC : i ∈ haxellC H P i₀ T' W j
          · exact (hfeas.2.2 j hj_lt).2.1 i (hC_eq j le_rfl ▸ hiC) x
              (hT'_inter i (fun heq ↦ hi_v_notCj (hC_eq j le_rfl ▸ heq ▸ hiC)) ▸
                Finset.mem_inter.mpr ⟨hxT', hxP⟩)
          · exact hwj_has i hiC x (Finset.mem_inter.mpr ⟨hxT', hxP⟩)
        rcases ihr j (by omega) T' Wj W[j] hWj_len hT'
            (hfeas_take j (by omega) (fun h ↦ by omega)) hwj_U
            (fun w hw ↦ hfeas.2.1 W[j] (List.getElem_mem _) w (List.mem_of_mem_take hw))
            hwj_nT' with hdone | ⟨T'', W'', k₀, h1, h2, hk₀j, hpre, hlt⟩
        · exact Or.inl hdone
        · right
          have hdig : ∀ k < j, haxellDigit H P i₀ T' Wj k = haxellDigit H P i₀ T W k :=
            fun k hk ↦ by
              simp only [haxellDigit, show k < W.length by omega, show k < Wj.length by omega,
                ↓reduceIte]
              rw [hC_take (by omega : k + 1 ≤ j), hC_eq (k + 1) hk]
          exact ⟨T'', W'', k₀, h1, h2, by omega,
            fun k hk ↦ (hpre k hk).trans (hdig k (by omega)),
            lt_of_lt_of_eq hlt (hdig k₀ hk₀j)⟩

private lemma haxell_augment [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d) (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcard : ∀ i, 2 * d ≤ #(P i)) (i₀ : ι) :
    ∀ (w : ℕ) (T : Finset V) (W : List V),
      haxellWeight H P i₀ T W = w → IsPartialTrans H P i₀ T → IsFeasibleSeq H P i₀ T W →
      ∃ I : Finset V, IsFullTrans H P I := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro T W hw hT hfeas
    set m := Fintype.card ι
    have hlt_len : W.length < m := by
      have h1 := haxellC_card_gt H P i₀ T W hfeas W.length le_rfl
      have h2 : #(haxellC H P i₀ T W W.length) ≤ m := Finset.card_le_univ _
      omega
    obtain ⟨v, hvU, hv_notW, hv_nadjW, hv_nadjC⟩ :=
      exists_next_vertex_of_feasible hd hdeg P hdisj hcard i₀ T hT W hfeas
    obtain ⟨i_v, hi_v_C, hv_P⟩ := Finset.mem_biUnion.mp hvU
    have hdig_bound : ∀ (T' : Finset V) (W' : List V) (k : ℕ),
        haxellDigit H P i₀ T' W' k ≤ m + 1 := fun T' W' k ↦ by
      simp only [haxellDigit]; split_ifs
      · exact (Finset.card_le_univ _).trans (Nat.le_succ m)
      · exact le_rfl
    by_cases hnbrT : ∃ x ∈ T, H.Adj v x
    · obtain ⟨x₀, hx₀T, hvx₀⟩ := hnbrT
      obtain ⟨i_x, _, hx₀P⟩ := hT.2.1 x₀ hx₀T
      have hi_x_notC : i_x ∉ haxellC H P i₀ T W W.length := fun hmem ↦
        hv_nadjC i_x hmem x₀ (Finset.mem_inter.mpr ⟨hx₀T, hx₀P⟩) hvx₀
      let W' : List V := W ++ [v]
      have hW'_len : W'.length = W.length + 1 := by simp [W']
      have htake_eq : ∀ k ≤ W.length, haxellC H P i₀ T W' k = haxellC H P i₀ T W k :=
        fun k hk ↦ by simp only [haxellC, W', List.take_append_of_le_length hk]
      have hfeas' : IsFeasibleSeq H P i₀ T W' := by
        refine ⟨List.nodup_append.mpr ⟨hfeas.1, List.nodup_singleton v, fun a ha b hb heq ↦
            hv_notW (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩, fun a ha b hb hadj ↦ ?_, fun k hk ↦ ?_⟩
        · simp only [W', List.mem_append, List.mem_singleton] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hfeas.2.1 a ha b hb hadj
          · exact hv_nadjW a ha hadj.symm
          · exact hv_nadjW b hb hadj
          · exact H.loopless.irrefl _ hadj
        · rw [hW'_len] at hk
          by_cases hklt : k < W.length
          · rw [htake_eq k hklt.le, List.getElem_append_left hklt]; exact hfeas.2.2 k hklt
          · have hkeq : k = W.length := by omega
            subst hkeq; rw [htake_eq W.length le_rfl, show W'[W.length] = v by simp [W']]
            exact ⟨⟨i_v, hi_v_C, hv_P⟩, hv_nadjC,
              ⟨i_x, hi_x_notC, x₀, Finset.mem_inter.mpr ⟨hx₀T, hx₀P⟩, hvx₀⟩⟩
      have hwt_lt : haxellWeight H P i₀ T W' < w := by
        rw [← hw]
        refine haxellWeight_lt_of_prefix_lt m _ _ W.length hlt_len (fun k hk ↦ ?_) ?_
          (fun k _ ↦ hdig_bound T W' k)
        · simp only [haxellDigit, hk, show k < W'.length by omega, ↓reduceIte]
          rw [htake_eq (k + 1) hk]
        · simp only [haxellDigit, lt_irrefl, show W.length < W'.length by omega, ↓reduceIte]
          have : #(haxellC H P i₀ T W' (W.length + 1)) ≤ m := Finset.card_le_univ _
          omega
      exact ih _ hwt_lt T W' rfl hT hfeas'
    · push Not at hnbrT
      rcases haxell_insert_free P hdisj i₀ W.length T W v rfl hT hfeas hvU hv_nadjW hnbrT with
          hdone | ⟨T', W', k₀, hT', hfeas', hk₀, hpre, hlt⟩
      · exact hdone
      · exact ih _ (hw ▸ haxellWeight_lt_of_prefix_lt m _ _ k₀ (lt_trans hk₀ hlt_len) hpre hlt
          fun k _ ↦ hdig_bound T' W' k) T' W' rfl hT' hfeas'

private lemma haxell_fin [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d) :
    ∀ (n : ℕ) (P : Fin n → Finset V),
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) → (∀ i, 2 * d ≤ #(P i)) →
      ∃ I : Finset V, IsFullTrans H P I := by
  intro n
  induction n with
  | zero => intro P _ _; exact ⟨∅, by simp, by simp, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro P hdisj hcard
    obtain ⟨T, hT_ind, hT_sub, hT_card⟩ := ih (fun i ↦ P i.castSucc)
      (fun i j hij ↦ hdisj (fun h ↦ hij (Fin.castSucc_injective n h))) (fun i ↦ hcard i.castSucc)
    have hT_sub' : ∀ x ∈ T, ∃ i : Fin (n + 1), i ≠ Fin.last n ∧ x ∈ P i := fun x hx ↦
      let ⟨j, hj⟩ := hT_sub x hx; ⟨j.castSucc, Fin.castSucc_ne_last j, hj⟩
    refine haxell_augment hd hdeg P hdisj hcard (Fin.last n) _ T [] rfl
      ⟨hT_ind, hT_sub', Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          let ⟨_, hi_ne, hxi⟩ := hT_sub' x (Finset.mem_inter.mp hx).1
          Finset.disjoint_left.mp (hdisj hi_ne) hxi (Finset.mem_inter.mp hx).2,
        fun i hi ↦ let ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hi; hj ▸ hT_card j⟩
      ⟨List.nodup_nil, by simp, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩

/-- **Haxell's Independent Transversal Theorem (1995, 2001)**: let `H` be a finite simple graph
of maximum degree at most `d` and let `(P i)_{i : ι}` be pairwise disjoint nonempty vertex sets
satisfying `2 * d ≤ #(P i)` for every `i`. Then `H` admits an independent set meeting every
`P i`. -/
theorem exists_isIndepSet_inter_nonempty_of_two_mul_degree_le [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ι : Type*} [Finite ι] {d : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d) (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hne : ∀ i, (P i).Nonempty) (hcard : ∀ i, 2 * d ≤ #(P i)) :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧ ∀ i, (I ∩ P i).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨Finset.univ.image (fun i ↦ (hne i).choose), fun a _ b _ _ hadj ↦ ?_, fun i ↦
      ⟨(hne i).choose, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), (hne i).choose_spec⟩⟩⟩
    have hpos : 0 < H.degree a := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset H a b).mpr hadj⟩
    have := hdeg a; omega
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    obtain ⟨I, hI_ind, _, hI_card⟩ := haxell_fin (by omega) hdeg (Fintype.card ι) (P ∘ e)
      (fun a b hab ↦ hdisj (fun h ↦ hab (e.injective h))) (fun a ↦ hcard (e a))
    refine ⟨I, hI_ind, fun i ↦ ?_⟩
    have h1 := hI_card (e.symm i); simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
    exact Finset.card_pos.mp (by omega)

end HaxellTheorem

/-! ### 4. Kostochka's Clique-Hitting Independent Set Lemma -/

section KostochkaCliqueHitting

variable {V : Type*}

private lemma card_inter_ge_sub_two_of_isNClique [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : G.maxDegree ≤ k + 1) {C₁ C₂ : Finset V}
    (h₁ : G.IsNClique k C₁) (h₂ : G.IsNClique k C₂) (hne : (C₁ ∩ C₂).Nonempty) :
    k - 2 ≤ #(C₁ ∩ C₂) := by
  obtain ⟨v, hv⟩ := hne
  have hv₁ := (Finset.mem_inter.mp hv).1; have hv₂ := (Finset.mem_inter.mp hv).2
  have hcard_er : #((C₁ ∪ C₂).erase v) ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw ↦ by
      obtain ⟨hwv, hwu⟩ := Finset.mem_erase.mp hw; rw [mem_neighborFinset]
      exact (Finset.mem_union.mp hwu).elim (fun h ↦ h₁.isClique hv₁ h hwv.symm)
        (fun h ↦ h₂.isClique hv₂ h hwv.symm)
  have hv_u : v ∈ C₁ ∪ C₂ := Finset.mem_union_left C₂ hv₁
  rw [Finset.card_erase_of_mem hv_u] at hcard_er
  have hdv : G.degree v ≤ k + 1 := (G.degree_le_maxDegree v).trans hdeg
  have hpos : 1 ≤ #(C₁ ∪ C₂) := Finset.card_pos.mpr ⟨v, hv_u⟩
  have hu_eq := Finset.card_union_add_card_inter C₁ C₂; rw [h₁.card_eq, h₂.card_eq] at hu_eq; omega

private lemma inter_nonempty_trans_of_isNClique [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hdeg : G.maxDegree ≤ k + 1)
    {C₁ C₂ C₃ : Finset V} (h₁ : G.IsNClique k C₁) (h₂ : G.IsNClique k C₂) (h₃ : G.IsNClique k C₃)
    (h12 : (C₁ ∩ C₂).Nonempty) (h23 : (C₂ ∩ C₃).Nonempty) : (C₁ ∩ C₃).Nonempty := by
  have hc12 := card_inter_ge_sub_two_of_isNClique hdeg h₁ h₂ h12
  have hc23 := card_inter_ge_sub_two_of_isNClique hdeg h₂ h₃ h23
  have hu_le : #((C₁ ∩ C₂) ∪ (C₂ ∩ C₃)) ≤ k := h₂.card_eq ▸ Finset.card_le_card
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left)
  have hu_eq := Finset.card_union_add_card_inter (C₁ ∩ C₂) (C₂ ∩ C₃)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #((C₁ ∩ C₂) ∩ (C₂ ∩ C₃)))
  exact ⟨v, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2⟩⟩

private lemma card_sdiff_le_of_inter_ge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {U : Finset V} {m d : ℕ}
    (hdeg : G.degree v ≤ d) (hge : m ≤ #(G.neighborFinset v ∩ U)) :
    #(G.neighborFinset v \ U) ≤ d - m := by
  have h := Finset.card_sdiff_add_card_inter (G.neighborFinset v) U
  rw [card_neighborFinset_eq_degree] at h; omega

private lemma cluster_case_inter_sub_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hdeg : G.maxDegree ≤ k + 1)
    (hcl : G.CliqueFree (k + 1)) {𝒜 : Finset (Finset V)}
    (h𝒜_cl : ∀ C ∈ 𝒜, G.IsNClique k C) (h𝒜_inter : ∀ C ∈ 𝒜, ∀ D ∈ 𝒜, (C ∩ D).Nonempty)
    {D₁ D₂ : Finset V} (hD₁ : D₁ ∈ 𝒜) (hD₂ : D₂ ∈ 𝒜) (h12 : #(D₁ ∩ D₂) = k - 2) :
    (Finset.univ.filter (fun v ↦ ∀ C ∈ 𝒜, v ∈ C)).Nonempty ∧
      ∀ v ∈ Finset.univ.filter (fun v ↦ ∀ C ∈ 𝒜, v ∈ C), G.neighborFinset v \ 𝒜.biUnion id = ∅ := by
  have hD₁_cl := h𝒜_cl D₁ hD₁; have hD₂_cl := h𝒜_cl D₂ hD₂; set A := D₁ ∩ D₂
  have hU12_card : #(D₁ ∪ D₂) = k + 2 := by
    have := Finset.card_union_add_card_inter D₁ D₂
    rw [hD₁_cl.card_eq, hD₂_cl.card_eq, h12] at this; omega
  have hA_nbrs : ∀ u ∈ A, G.neighborFinset u = (D₁ ∪ D₂).erase u := fun u hu ↦ by
    have hu1 := (Finset.mem_inter.mp hu).1; have hu2 := (Finset.mem_inter.mp hu).2
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      obtain ⟨hwu, hwu'⟩ := Finset.mem_erase.mp hw; rw [mem_neighborFinset]
      exact (Finset.mem_union.mp hwu').elim (fun h ↦ hD₁_cl.isClique hu1 h hwu.symm)
        (fun h ↦ hD₂_cl.isClique hu2 h hwu.symm)) (by
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_union_left D₂ hu1),
        hU12_card]; have := (G.degree_le_maxDegree u).trans hdeg; omega)).symm
  have hD_sub : ∀ D ∈ 𝒜, D ⊆ D₁ ∪ D₂ := fun D hD ↦ by
    have hD_cl := h𝒜_cl D hD
    have hc1 := card_inter_ge_sub_two_of_isNClique hdeg hD_cl hD₁_cl (h𝒜_inter D hD D₁ hD₁)
    have hc2 := card_inter_ge_sub_two_of_isNClique hdeg hD_cl hD₂_cl (h𝒜_inter D hD D₂ hD₂)
    have hu_le : #((D ∩ D₁) ∪ (D ∩ D₂)) ≤ k := hD_cl.card_eq ▸ Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hu_eq := Finset.card_union_add_card_inter (D ∩ D₁) (D ∩ D₂)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #((D ∩ D₁) ∩ (D ∩ D₂)))
    have huD : u ∈ D := (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1
    have huA : u ∈ A := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2⟩
    intro w hw
    by_cases hwu : w = u
    · exact hwu ▸ Finset.mem_union_left D₂ (Finset.mem_inter.mp huA).1
    · exact Finset.mem_of_mem_erase
        (hA_nbrs u huA ▸ (mem_neighborFinset G u w).mpr (hD_cl.isClique huD hw (Ne.symm hwu)))
  have hA_sub_D : ∀ D ∈ 𝒜, A ⊆ D := fun D hD ↦ by
    have hD_cl := h𝒜_cl D hD
    have hle2 : #(D \ A) ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
      refine hcl (A ∪ T) ⟨fun x hx y hy hxy ↦ ?_, by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTsub), h12, hTcard]
        omega⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxA | hxT <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyA | hyT
      · exact hD₁_cl.isClique (Finset.mem_inter.mp hxA).1 (Finset.mem_inter.mp hyA).1 hxy
      · exact (mem_neighborFinset G x y).mp <| hA_nbrs x hxA ▸ Finset.mem_erase.mpr
          ⟨hxy.symm, hD_sub D hD (Finset.mem_sdiff.mp (hTsub hyT)).1⟩
      · exact ((mem_neighborFinset G y x).mp <| hA_nbrs y hyA ▸ Finset.mem_erase.mpr
          ⟨hxy, hD_sub D hD (Finset.mem_sdiff.mp (hTsub hxT)).1⟩).symm
      · exact hD_cl.isClique (Finset.mem_sdiff.mp (hTsub hxT)).1 (Finset.mem_sdiff.mp
          (hTsub hyT)).1 hxy
    have h1 := Finset.card_sdiff_add_card_inter D A; rw [hD_cl.card_eq] at h1
    have hDA_eq : D ∩ A = A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h12]; omega)
    exact hDA_eq ▸ Finset.inter_subset_left
  rw [show Finset.univ.filter (fun v ↦ ∀ C ∈ 𝒜, v ∈ C) = A from by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ Finset.mem_inter.mpr ⟨h D₁ hD₁, h D₂ hD₂⟩, fun hv D hD ↦ hA_sub_D D hD hv⟩,
    show 𝒜.biUnion id = D₁ ∪ D₂ from by
      ext v; simp only [Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨D, hD, hv⟩ ↦ hD_sub D hD hv,
        fun hv ↦ (Finset.mem_union.mp hv).elim (fun h ↦ ⟨D₁, hD₁, h⟩) (fun h ↦ ⟨D₂, hD₂, h⟩)⟩]
  refine ⟨Finset.card_pos.mp (by rw [h12]; omega), fun v hv ↦ ?_⟩
  rw [hA_nbrs v hv, Finset.sdiff_eq_empty_iff_subset]; exact Finset.erase_subset v (D₁ ∪ D₂)

private lemma cluster_case_inter_sub_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hdeg : G.maxDegree ≤ k + 1)
    (hcl : G.CliqueFree (k + 1)) {𝒜 : Finset (Finset V)}
    (h𝒜_cl : ∀ C ∈ 𝒜, G.IsNClique k C)
    (hpair_k1 : ∀ D₁ ∈ 𝒜, ∀ D₂ ∈ 𝒜, D₁ ≠ D₂ → #(D₁ ∩ D₂) = k - 1)
    {C₀ C₁ : Finset V} (hC₀ : C₀ ∈ 𝒜) (hC₁ : C₁ ∈ 𝒜) (hC₁_ne : C₁ ≠ C₀) :
    let core := Finset.univ.filter (fun v ↦ ∀ C ∈ 𝒜, v ∈ C)
    core.Nonempty ∧ 4 ≤ #core ∧ ∀ v ∈ core, #(G.neighborFinset v \ 𝒜.biUnion id) ≤ 2 := by
  intro core
  have hC₀_cl := h𝒜_cl C₀ hC₀; have hC₁_cl := h𝒜_cl C₁ hC₁; set A := C₀ ∩ C₁
  have hA_card : #A = k - 1 := hpair_k1 C₀ hC₀ C₁ hC₁ hC₁_ne.symm
  have hU01_card : #(C₀ ∪ C₁) = k + 1 := by
    have := Finset.card_union_add_card_inter C₀ C₁; rw [hC₀_cl.card_eq, hC₁_cl.card_eq, hA_card]
        at this; omega
  have hA_sub_D : ∀ D ∈ 𝒜, A ⊆ D := fun D hD ↦ by
    by_cases hD0 : D = C₀
    · exact hD0 ▸ Finset.inter_subset_left
    · by_cases hD1 : D = C₁
      · exact hD1 ▸ Finset.inter_subset_right
      · have hD_cl := h𝒜_cl D hD
        have hnsub : ¬ D ⊆ C₀ ∪ C₁ := fun hsub ↦ by
          obtain ⟨x, hxU, y, hyU, hxy, hnadj⟩ :
              ∃ x ∈ C₀ ∪ C₁, ∃ y ∈ C₀ ∪ C₁, x ≠ y ∧ ¬ G.Adj x y := by
            by_contra hall; push Not at hall; exact hcl (C₀ ∪ C₁) ⟨hall, hU01_card⟩
          have hnot_both : x ∉ D ∨ y ∉ D := by
            by_contra hboth; push Not at hboth; exact hnadj (hD_cl.isClique hboth.1 hboth.2 hxy)
          have hnotA : ∀ u v, u ∈ C₀ ∪ C₁ → v ∈ C₀ ∪ C₁ → u ≠ v → ¬ G.Adj u v → u ∉ A :=
            fun u v _ hvU huv hna huA ↦ (Finset.mem_union.mp hvU).elim
              (fun hv0 ↦ hna (hC₀_cl.isClique (Finset.mem_inter.mp huA).1 hv0 huv))
              (fun hv1 ↦ hna (hC₁_cl.isClique (Finset.mem_inter.mp huA).2 hv1 huv))
          have hkill : ∀ z ∈ C₀ ∪ C₁, z ∉ D → z ∉ A → False := fun z hzU hzD hzA ↦ by
            have hDeq : D = (C₀ ∪ C₁).erase z := Finset.eq_of_subset_of_card_le
              (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ hzD (h ▸ hw), hsub hw⟩)
              (by rw [Finset.card_erase_of_mem hzU, hU01_card, hD_cl.card_eq]; omega)
            rcases Finset.mem_union.mp hzU with hz0 | hz1
            · exact hD1 (Finset.eq_of_subset_of_card_le (hDeq ▸ fun w hw1 ↦
                Finset.mem_erase.mpr ⟨fun h ↦ hzA (Finset.mem_inter.mpr ⟨hz0, h ▸ hw1⟩),
                  Finset.mem_union_right C₀ hw1⟩) (by rw [hC₁_cl.card_eq, hD_cl.card_eq])).symm
            · exact hD0 (Finset.eq_of_subset_of_card_le (hDeq ▸ fun w hw0 ↦
                Finset.mem_erase.mpr ⟨fun h ↦ hzA (Finset.mem_inter.mpr ⟨h ▸ hw0, hz1⟩),
                  Finset.mem_union_left C₁ hw0⟩) (by rw [hC₀_cl.card_eq, hD_cl.card_eq])).symm
          exact hnot_both.elim (fun hxD ↦ hkill x hxU hxD (hnotA x y hxU hyU hxy hnadj))
            (fun hyD ↦ hkill y hyU hyD (hnotA y x hyU hxU hxy.symm (fun h ↦ hnadj h.symm)))
        obtain ⟨z, hzD, hzU⟩ := Finset.not_subset.mp hnsub
        have hD0_eq : D ∩ C₀ = D.erase z := Finset.eq_of_subset_of_card_le
          (fun w hw ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ hzU (Finset.mem_union_left C₁ (h ▸ (Finset.mem_inter.mp hw).2)),
              (Finset.mem_inter.mp hw).1⟩)
          (by rw [Finset.card_erase_of_mem hzD, hD_cl.card_eq, hpair_k1 D hD C₀ hC₀ hD0])
        have hD1_eq : D ∩ C₁ = D.erase z := Finset.eq_of_subset_of_card_le
          (fun w hw ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ hzU (Finset.mem_union_right C₀ (h ▸ (Finset.mem_inter.mp hw).2)),
              (Finset.mem_inter.mp hw).1⟩)
          (by rw [Finset.card_erase_of_mem hzD, hD_cl.card_eq, hpair_k1 D hD C₁ hC₁ hD1])
        have hEqA : D.erase z = A := Finset.eq_of_subset_of_card_le
          (fun w hw ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hD0_eq.symm ▸ hw)).2,
            (Finset.mem_inter.mp (hD1_eq.symm ▸ hw)).2⟩)
          (by rw [Finset.card_erase_of_mem hzD, hD_cl.card_eq, hA_card])
        exact hEqA ▸ Finset.erase_subset z D
  rw [show core = A from by
    ext v; simp only [core, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ Finset.mem_inter.mpr ⟨h C₀ hC₀, h C₁ hC₁⟩, fun hv D hD ↦ hA_sub_D D hD hv⟩]
  refine ⟨Finset.card_pos.mp (by rw [hA_card]; omega), by rw [hA_card]; omega, fun v hv ↦ ?_⟩
  have h1 := Finset.card_le_card (s := (C₀ ∪ C₁).erase v)
    (t := G.neighborFinset v ∩ 𝒜.biUnion id) fun w hw ↦ by
      obtain ⟨hwv, hwu⟩ := Finset.mem_erase.mp hw
      refine Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr ?_,
        Finset.union_subset (Finset.subset_biUnion_of_mem id hC₀)
          (Finset.subset_biUnion_of_mem id hC₁) hwu⟩
      exact (Finset.mem_union.mp hwu).elim (fun h ↦ hC₀_cl.isClique
          (Finset.mem_inter.mp hv).1 h hwv.symm)
        (fun h ↦ hC₁_cl.isClique (Finset.mem_inter.mp hv).2 h hwv.symm)
  rw [Finset.card_erase_of_mem (Finset.mem_union_left C₁ (Finset.mem_inter.mp hv).1),
    hU01_card] at h1
  exact (card_sdiff_le_of_inter_ge ((G.degree_le_maxDegree v).trans hdeg) h1).trans (by omega)

/-- **Kostochka's Clique-Hitting Independent Set Lemma**: for `k ≥ 5`, every finite `K_{k+1}`-free
simple graph with `G.maxDegree ≤ k + 1` admits an independent set meeting every `k`-clique. -/
theorem exists_isIndepSet_hits_isNClique [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hdeg : G.maxDegree ≤ k + 1)
    (hcl : G.CliqueFree (k + 1)) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∀ S : Finset V, G.IsNClique k S → (I ∩ S).Nonempty := by
  classical
  let 𝒞 : Finset (Finset V) := Finset.univ.filter (fun S ↦ G.IsNClique k S)
  let cl : Finset V → Finset (Finset V) := fun C ↦ 𝒞.filter (fun D ↦ (C ∩ D).Nonempty)
  let Ucl : Finset (Finset V) → Finset V := fun 𝒜 ↦ 𝒜.biUnion id
  let core : Finset (Finset V) → Finset V := fun 𝒜 ↦ Finset.univ.filter (fun v ↦ ∀ C ∈ 𝒜, v ∈ C)
  have hcl_equiv : ∀ {C D : Finset V}, C ∈ 𝒞 → D ∈ 𝒞 → (C ∩ D).Nonempty → cl C = cl D :=
    fun {C D} hC hD hCD ↦ by
      have hC' := (Finset.mem_filter.mp hC).2; have hD' := (Finset.mem_filter.mp hD).2
      ext E; simp only [cl, Finset.mem_filter]
      exact ⟨fun ⟨hE, hCE⟩ ↦ ⟨hE, inter_nonempty_trans_of_isNClique hk hdeg hD' hC'
          (Finset.mem_filter.mp hE).2 (by rwa [Finset.inter_comm]) hCE⟩,
        fun ⟨hE, hDE⟩ ↦ ⟨hE, inter_nonempty_trans_of_isNClique hk hdeg hC' hD'
          (Finset.mem_filter.mp hE).2 hCD hDE⟩⟩
  have hC_mem_cl : ∀ {C : Finset V}, C ∈ 𝒞 → C ∈ cl C := fun {C} hC ↦
    Finset.mem_filter.mpr ⟨hC, (Finset.inter_self C).symm ▸
      Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hC).2.card_eq]; omega)⟩
  let Clusters : Finset (Finset (Finset V)) := 𝒞.image cl
  have hUcl_disj : ∀ {𝒜 ℬ : Finset (Finset V)}, 𝒜 ∈ Clusters → ℬ ∈ Clusters → 𝒜 ≠ ℬ →
      Disjoint (Ucl 𝒜) (Ucl ℬ) := fun {𝒜 ℬ} h𝒜 hℬ hne ↦ by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h𝒜; obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hℬ
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨E, hE, hvE⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨F, hF, hvF⟩ := Finset.mem_biUnion.mp hv2
    have hE' := Finset.mem_filter.mp hE; have hF' := Finset.mem_filter.mp hF
    exact hne ((hcl_equiv hC hE'.1 hE'.2).trans
      ((hcl_equiv hE'.1 hF'.1 ⟨v, Finset.mem_inter.mpr ⟨hvE, hvF⟩⟩).trans
        (hcl_equiv hD hF'.1 hF'.2).symm))
  have hcore_sub_Ucl : ∀ {𝒜 : Finset (Finset V)}, 𝒜 ∈ Clusters → core 𝒜 ⊆ Ucl 𝒜 := fun {𝒜} h𝒜 ↦ by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h𝒜
    exact fun v hv ↦
      Finset.mem_biUnion.mpr ⟨C, hC_mem_cl hC, (Finset.mem_filter.mp hv).2 C (hC_mem_cl hC)⟩
  have hcluster_struct : ∀ 𝒜 ∈ Clusters, (core 𝒜).Nonempty ∧
      ((∀ v ∈ core 𝒜, G.neighborFinset v \ Ucl 𝒜 = ∅) ∨
        (4 ≤ #(core 𝒜) ∧ ∀ v ∈ core 𝒜, #(G.neighborFinset v \ Ucl 𝒜) ≤ 2)) := by
    intro 𝒜 h𝒜; obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp h𝒜
    have hC₀_cl := (Finset.mem_filter.mp hC₀).2
    have h𝒜_cl : ∀ C ∈ cl C₀, G.IsNClique k C := fun C hC ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
    have h𝒜_inter : ∀ C ∈ cl C₀, ∀ D ∈ cl C₀, (C ∩ D).Nonempty := fun C hC D hD ↦
      inter_nonempty_trans_of_isNClique hk hdeg (h𝒜_cl C hC) hC₀_cl (h𝒜_cl D hD)
        (Finset.inter_comm C C₀ ▸ (Finset.mem_filter.mp hC).2) (Finset.mem_filter.mp hD).2
    by_cases hsing : ∀ D ∈ cl C₀, D = C₀
    · rw [show core (cl C₀) = C₀ from by
        ext v; simp only [core, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h C₀ (hC_mem_cl hC₀), fun hv D hD ↦ (hsing D hD).symm ▸ hv⟩,
        show Ucl (cl C₀) = C₀ from by
        ext v; simp only [Ucl, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨D, hD, hv⟩ ↦ (hsing D hD) ▸ hv, fun hv ↦ ⟨C₀, hC_mem_cl hC₀, hv⟩⟩]
      refine ⟨Finset.card_pos.mp
          (by rw [hC₀_cl.card_eq]; omega), Or.inr ⟨by rw [hC₀_cl.card_eq]; omega, ?_⟩⟩
      intro v hv
      have h1 := Finset.card_le_card (s := C₀.erase v) (t := G.neighborFinset v ∩ C₀) fun w hw ↦
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr
          (hC₀_cl.isClique hv (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm),
          (Finset.mem_erase.mp hw).2⟩
      rw [Finset.card_erase_of_mem hv, hC₀_cl.card_eq] at h1
      exact (card_sdiff_le_of_inter_ge ((G.degree_le_maxDegree v).trans hdeg) h1).trans (by omega)
    · by_cases hpair2 : ∃ D₁ ∈ cl C₀, ∃ D₂ ∈ cl C₀, #(D₁ ∩ D₂) = k - 2
      · obtain ⟨D₁, hD₁, D₂, hD₂, h12⟩ := hpair2
        have hres := cluster_case_inter_sub_two hk hdeg hcl h𝒜_cl h𝒜_inter hD₁ hD₂ h12
        exact ⟨hres.1, Or.inl hres.2⟩
      · push Not at hsing hpair2; obtain ⟨C₁, hC₁, hC₁_ne⟩ := hsing
        have hpair_k1 : ∀ D₁ ∈ cl C₀, ∀ D₂ ∈ cl C₀, D₁ ≠ D₂ → #(D₁ ∩ D₂) = k - 1 := by
          intro D₁ hD₁ D₂ hD₂ hne
          have hD₁_cl := h𝒜_cl D₁ hD₁; have hD₂_cl := h𝒜_cl D₂ hD₂
          have hge := card_inter_ge_sub_two_of_isNClique hdeg hD₁_cl hD₂_cl (h𝒜_inter D₁ hD₁ D₂ hD₂)
          have hne2 := hpair2 D₁ hD₁ D₂ hD₂
          have hlt : #(D₁ ∩ D₂) < k := by_contra fun hge_k ↦ hne <|
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hD₁_cl.card_eq]; omega)).symm.trans (Finset.eq_of_subset_of_card_le
              Finset.inter_subset_right (by rw [hD₂_cl.card_eq]; omega))
          omega
        have hres := cluster_case_inter_sub_one hk hdeg hcl h𝒜_cl hpair_k1
          (hC_mem_cl hC₀) hC₁ hC₁_ne
        exact ⟨hres.1, Or.inr hres.2⟩
  let ClustersExt : Finset (Finset (Finset V)) :=
    Clusters.filter (fun 𝒜 ↦ ∃ v ∈ core 𝒜, (G.neighborFinset v \ Ucl 𝒜).Nonempty)
  have hExt_prop : ∀ 𝒜 ∈ ClustersExt,
      4 ≤ #(core 𝒜) ∧ ∀ v ∈ core 𝒜, #(G.neighborFinset v \ Ucl 𝒜) ≤ 2 := fun 𝒜 h𝒜 ↦
    let ⟨h𝒜C, v, hv, hne⟩ := Finset.mem_filter.mp h𝒜
    (hcluster_struct 𝒜 h𝒜C).2.resolve_left (fun h0 ↦ hne.ne_empty (h0 v hv))
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧
        ∃ 𝒜 ∈ ClustersExt, ∃ ℬ ∈ ClustersExt, 𝒜 ≠ ℬ ∧ u ∈ core 𝒜 ∧ v ∈ core ℬ
      symm := ⟨fun _ _ ⟨hadj, 𝒜, h𝒜, ℬ, hℬ, hne, hu, hv⟩ ↦
        ⟨hadj.symm, ℬ, hℬ, 𝒜, h𝒜, hne.symm, hv, hu⟩⟩
      loopless := ⟨fun v ⟨hadj, _⟩ ↦ G.loopless.irrefl v hadj⟩ }
  have hH_deg : ∀ v, H.degree v ≤ 2 := fun v ↦ by
    by_cases hv_in : ∃ 𝒜 ∈ ClustersExt, v ∈ core 𝒜
    · obtain ⟨𝒜, h𝒜, hv𝒜⟩ := hv_in; rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (t := G.neighborFinset v \ Ucl 𝒜) fun w hw ↦ ?_).trans
        ((hExt_prop 𝒜 h𝒜).2 v hv𝒜)
      obtain ⟨hadj, 𝒜', h𝒜', ℬ', hℬ', hne, hv𝒜', hwℬ'⟩ := (mem_neighborFinset H v w).mp hw
      have h𝒜eq : 𝒜' = 𝒜 := by_contra fun hneq ↦ Finset.disjoint_left.mp
        (hUcl_disj (Finset.mem_filter.mp h𝒜').1 (Finset.mem_filter.mp h𝒜).1 hneq)
        (hcore_sub_Ucl (Finset.mem_filter.mp h𝒜').1 hv𝒜')
        (hcore_sub_Ucl (Finset.mem_filter.mp h𝒜).1 hv𝒜)
      subst h𝒜eq
      exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G v w).mpr hadj, Finset.disjoint_left.mp
        (hUcl_disj (Finset.mem_filter.mp hℬ').1 (Finset.mem_filter.mp h𝒜').1 hne.symm)
        (hcore_sub_Ucl (Finset.mem_filter.mp hℬ').1 hwℬ')⟩
    · push Not at hv_in
      rw [← card_neighborFinset_eq_degree, Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        let ⟨_, 𝒜, h𝒜, _, _, _, hv𝒜, _⟩ := (mem_neighborFinset H v w).mp hw; hv_in 𝒜 h𝒜 hv𝒜,
        Finset.card_empty]
      exact Nat.zero_le 2
  obtain ⟨I₀, hI₀_ind, hI₀_hit⟩ := exists_isIndepSet_inter_nonempty_of_two_mul_degree_le
    (H := H) (d := 2) hH_deg (fun 𝒜 : {𝒜 // 𝒜 ∈ ClustersExt} ↦ core 𝒜.val)
    (fun a b hab ↦ (hUcl_disj (Finset.mem_filter.mp a.property).1
        (Finset.mem_filter.mp b.property).1
      (fun h ↦ hab (Subtype.ext h))).mono (hcore_sub_Ucl (Finset.mem_filter.mp a.property).1)
      (hcore_sub_Ucl (Finset.mem_filter.mp b.property).1))
    (fun a ↦ (hcluster_struct a.val (Finset.mem_filter.mp a.property).1).1) (fun a ↦
        (hExt_prop a.val a.property).1)
  let pick : {𝒜 // 𝒜 ∈ Clusters} → V := fun a ↦
    if hE : a.val ∈ ClustersExt then (hI₀_hit ⟨a.val, hE⟩).choose
    else (hcluster_struct a.val a.property).1.choose
  have hpick_core : ∀ a : {𝒜 // 𝒜 ∈ Clusters}, pick a ∈ core a.val := fun a ↦ by
    dsimp only [pick]; split_ifs with hE
    · exact (Finset.mem_inter.mp (hI₀_hit ⟨a.val, hE⟩).choose_spec).2
    · exact (hcluster_struct a.val a.property).1.choose_spec
  refine ⟨Clusters.attach.image pick, fun u hu v hv huv hadj ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hab : a.val ≠ b.val := fun h ↦ huv (congrArg pick (Subtype.ext h))
    by_cases haE : a.val ∈ ClustersExt
    · by_cases hbE : b.val ∈ ClustersExt
      · exact hI₀_ind
          (by simp only [pick, haE, ↓reduceDIte]
              exact (Finset.mem_inter.mp (hI₀_hit ⟨a.val, haE⟩).choose_spec).1)
          (by simp only [pick, hbE, ↓reduceDIte]
              exact (Finset.mem_inter.mp (hI₀_hit ⟨b.val, hbE⟩).choose_spec).1)
          huv ⟨hadj, a.val, haE, b.val, hbE, hab, hpick_core a, hpick_core b⟩
      · exact hbE (Finset.mem_filter.mpr ⟨b.property, pick b, hpick_core b, pick a,
          Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G _ _).mpr hadj.symm,
            Finset.disjoint_left.mp (hUcl_disj a.property b.property hab)
                (hcore_sub_Ucl a.property (hpick_core a))⟩⟩)
    · exact haE (Finset.mem_filter.mpr ⟨a.property, pick a, hpick_core a, pick b,
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G _ _).mpr hadj,
          Finset.disjoint_left.mp (hUcl_disj b.property a.property hab.symm)
            (hcore_sub_Ucl b.property (hpick_core b))⟩⟩)
  · have hSC : S ∈ 𝒞 := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
    exact ⟨pick ⟨cl S, Finset.mem_image_of_mem cl hSC⟩, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨⟨cl S, Finset.mem_image_of_mem cl hSC⟩, Finset.mem_attach _ _, rfl⟩,
        (Finset.mem_filter.mp (hpick_core ⟨cl S, Finset.mem_image_of_mem cl hSC⟩)).2 S
          (hC_mem_cl hSC)⟩⟩

end KostochkaCliqueHitting

/-! ### 5. Hereditary Graph Classes, Borodin–Kostochka Conjecture, and Catlin–Kostochka Reduction -/

section CatlinKostochka

universe u

/-- A graph class `ℋ` is **hereditary** if it is closed under induced subgraphs (equivalently,
under graph embeddings `H ↪g G`). -/
def IsHereditaryClass (ℋ : ∀ {V : Type u}, SimpleGraph V → Prop) : Prop :=
  ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, ℋ G → Nonempty (H ↪g G) → ℋ H

/-- Definitional expansion of `SimpleGraph.IsHereditaryClass`. -/
lemma isHereditaryClass_def (ℋ : ∀ {V : Type u}, SimpleGraph V → Prop) :
    IsHereditaryClass ℋ =
      ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, ℋ G → Nonempty (H ↪g G) → ℋ H :=
  rfl

/-- Logical characterization of `SimpleGraph.IsHereditaryClass`. -/
@[simp, grind =]
theorem isHereditaryClass_iff {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop} :
    IsHereditaryClass ℋ ↔
      ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, ℋ G → Nonempty (H ↪g G) → ℋ H :=
  Iff.rfl

/-- A hereditary graph class is closed under induced subgraphs `G.induce S`. -/
theorem IsHereditaryClass.induce {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop}
    (hℋ : IsHereditaryClass ℋ) {V : Type u} {G : SimpleGraph V} (hG : ℋ G) (S : Set V) :
    ℋ (G.induce S) :=
  hℋ hG ⟨Embedding.induce S⟩

/-- For any forbidden graph `F`, the class of induced-`F`-free graphs is hereditary. -/
theorem isHereditaryClass_isInducedSubgraphFree {W₀ : Type*} (F : SimpleGraph W₀) :
    IsHereditaryClass (fun {V : Type u} (G : SimpleGraph V) ↦ G.IsInducedSubgraphFree F) :=
  fun hG ⟨f⟩ ↦ hG.of_embedding f

/-- The intersection of two hereditary graph classes is hereditary. -/
theorem isHereditaryClass_and {ℋ₁ ℋ₂ : ∀ {V : Type u}, SimpleGraph V → Prop}
    (h₁ : IsHereditaryClass ℋ₁) (h₂ : IsHereditaryClass ℋ₂) :
    IsHereditaryClass (fun {V : Type u} (G : SimpleGraph V) ↦ ℋ₁ G ∧ ℋ₂ G) :=
  fun ⟨hG₁, hG₂⟩ hf ↦ ⟨h₁ hG₁ hf, h₂ hG₂ hf⟩

/-- A finite simple graph `G` **satisfies the Borodin–Kostochka bound** if `9 ≤ G.maxDegree`
implies `G.chromaticNumber ≤ max (G.maxDegree - 1) G.cliqueNum`. -/
def SatisfiesBorodinKostochka {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  9 ≤ G.maxDegree → G.chromaticNumber ≤ (max (G.maxDegree - 1) G.cliqueNum : ℕ)

/-- Definitional expansion of `SimpleGraph.SatisfiesBorodinKostochka`. -/
lemma satisfiesBorodinKostochka_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.SatisfiesBorodinKostochka =
      (9 ≤ G.maxDegree → G.chromaticNumber ≤ (max (G.maxDegree - 1) G.cliqueNum : ℕ)) :=
  rfl

/-- Logical characterization of `SimpleGraph.SatisfiesBorodinKostochka`. -/
@[grind =]
theorem satisfiesBorodinKostochka_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesBorodinKostochka ↔
      (9 ≤ G.maxDegree → G.chromaticNumber ≤ (max (G.maxDegree - 1) G.cliqueNum : ℕ)) :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesBorodinKostochka`. -/
theorem Iso.satisfiesBorodinKostochka_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.SatisfiesBorodinKostochka ↔ H.SatisfiesBorodinKostochka := by
  have hΔ : G.maxDegree = H.maxDegree := e.maxDegree_eq
  have hχ : G.chromaticNumber = H.chromaticNumber := chromaticNumber_congr e
  have hω : G.cliqueNum = H.cliqueNum := cliqueNum_congr e
  simp only [SatisfiesBorodinKostochka, hΔ, hχ, hω]

/-- **Borodin–Kostochka Conjecture (1977)** (open): every finite simple graph with maximum degree
at least `9` satisfies $\chi(G) \le \max(\Delta(G) - 1, \omega(G))$. -/
def BorodinKostochkaConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.SatisfiesBorodinKostochka

/-- Definitional expansion of `SimpleGraph.BorodinKostochkaConjecture`. -/
lemma borodinKostochkaConjecture_def :
    BorodinKostochkaConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.SatisfiesBorodinKostochka :=
  rfl

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

/-- `SimpleGraph.BorodinKostochkaConjecture` holds if and only if every finite simple graph on an
arbitrary `[Fintype V]` carrier satisfies `SimpleGraph.SatisfiesBorodinKostochka`. -/
theorem borodinKostochkaConjecture_iff_forall_fintype :
    BorodinKostochkaConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.SatisfiesBorodinKostochka :=
  ⟨fun h V _ G _ ↦ by
      classical
      exact ((isoMapEquiv G (Fintype.equivFin V)).satisfiesBorodinKostochka_iff).mpr
        (h (Fintype.card V) _),
    fun h n G _ ↦ by
      classical
      exact ((isoMapEquiv G (Equiv.ulift.{u}.symm)).satisfiesBorodinKostochka_iff).mpr (h _)⟩

private def isoInduceErase {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (v : (S : Set V)) :
    (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase v.val : Finset V) : Set V) :=
  ⟨⟨fun x ↦ ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩,
    fun y ↦ ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩, fun h ↦
      (Finset.mem_erase.mp y.property).1
          (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma exists_induce_isVertexCritical {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, (G.induce (S : Set V)).chromaticNumber = G.chromaticNumber ∧
      (G.induce (S : Set V)).IsVertexCritical G.chromaticNumber.toNat := by
  classical
  have := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hP : ∃ n : ℕ, ∃ S : Finset V, #S = n ∧
      (G.induce (S : Set V)).chromaticNumber = G.chromaticNumber :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by
      rw [Finset.coe_univ]; exact chromaticNumber_congr ⟨Equiv.Set.univ V, Iff.rfl⟩⟩
  obtain ⟨S, hScard, hSch⟩ := Nat.find_spec hP
  refine ⟨S, hSch, hSch.trans (ENat.natCast_toNat hne_top).symm, fun v ↦ ?_⟩
  rw [chromaticNumber_congr (isoInduceErase G S v), ENat.natCast_toNat hne_top]
  refine lt_of_le_of_ne (chromaticNumber_mono_of_hom (Embedding.induce _).toHom) fun heq ↦ ?_
  have hlt : #(S.erase v.val) < Nat.find hP := by
    rw [Finset.card_erase_of_mem v.property, hScard]; have :=
        Finset.card_pos.mpr ⟨v.val, v.property⟩; omega
  exact Nat.find_min hP hlt ⟨S.erase v.val, rfl, heq⟩

private lemma maxDegree_eq_of_chromaticNumber_eq_of_cliqueNum_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k)
    (hchi : G.chromaticNumber = k) (hΔle : G.maxDegree ≤ k) (hω : G.cliqueNum < k) :
    G.maxDegree = k := by
  by_contra hne
  by_cases h3 : 3 ≤ G.maxDegree
  · have hbr := chromaticNumber_le_max_cliqueNum_maxDegree h3; rw [hchi] at hbr
    have : k ≤ max G.cliqueNum G.maxDegree := by exact_mod_cast hbr
    omega
  · have hgr := G.chromaticNumber_le_maxDegree_add_one; rw [hchi] at hgr
    have : k ≤ G.maxDegree + 1 := by exact_mod_cast hgr
    omega

/-- **Catlin–Kostochka Induction Step**: if a hereditary graph class `ℋ` contains no
`k`-vertex-critical finite graph with `χ = Δ = k` and `ω < k` (`k ≥ 5`), then it also contains no
`(k + 1)`-vertex-critical finite graph with `χ = Δ = k + 1` and `ω < k + 1`. -/
theorem catlin_kostochka_step {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop}
    (hℋ : IsHereditaryClass ℋ) {k : ℕ} (hk : 5 ≤ k)
    (hno : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ℋ G → G.IsVertexCritical k → G.chromaticNumber = k → G.maxDegree = k →
      G.cliqueNum < k → False) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ℋ G → G.IsVertexCritical (k + 1) → G.chromaticNumber = k + 1 →
      G.maxDegree = k + 1 → G.cliqueNum < k + 1 → False := by
  intro V _ G _ hG hcrit hchi hΔ hω
  classical
  have hcf : G.CliqueFree (k + 1) := fun s hs ↦ by
    have := hs.isClique.card_le_cliqueNum; rw [hs.card_eq] at this; omega
  obtain ⟨I, hI_ind, hI_hit⟩ := exists_isIndepSet_hits_isNClique hk hΔ.le hcf
  let Inds : Finset (Finset V) :=
    Finset.univ.filter (fun J ↦ I ⊆ J ∧ G.IsIndepSet (J : Set V))
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Inds Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, Finset.Subset.refl I, hI_ind⟩⟩
  obtain ⟨_, hIM, hM_ind⟩ := Finset.mem_filter.mp hM_mem
  have hM_ne : M.Nonempty := by_contra fun hMe ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hMe
    have hVne : Nonempty V := by_contra fun he ↦ by
      rw [not_nonempty_iff] at he; rw [chromaticNumber_eq_zero_iff.mpr he] at hchi
      have : 0 = k + 1 := by exact_mod_cast hchi
      omega
    obtain ⟨v₀⟩ := hVne
    have := hM_max {v₀} (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.subset_empty.mp (hMe ▸ hIM)) ▸ Finset.empty_subset _, by simp⟩)
    simp [hMe] at this
  have hM_dom : ∀ v : V, v ∉ M → ∃ w ∈ M, G.Adj v w := fun v hvM ↦ by
    by_contra hnone; push Not at hnone
    have hins_ind : G.IsIndepSet ((insert v M : Finset V) : Set V) := fun a ha b hb hab hadj ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
      · exact hab rfl
      · exact hnone b hb' hadj
      · exact hnone a ha' hadj.symm
      · exact hM_ind ha' hb' hab hadj
    have := hM_max (insert v M) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hIM.trans (Finset.subset_insert v M), hins_ind⟩)
    rw [Finset.card_insert_of_notMem hvM] at this; omega
  let S : Set V := (M : Set V)ᶜ; let G' : SimpleGraph S := G.induce S
  have hG'_Δ : G'.maxDegree ≤ k := maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
    obtain ⟨w, hwM, hvw⟩ := hM_dom v.val v.property
    have hcard : G'.degree v ≤ #((G.neighborFinset v.val).erase w) := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨fun h ↦ u.property (h ▸ hwM),
          (mem_neighborFinset G v.val u.val).mpr ((mem_neighborFinset G' v u).mp hu)⟩))
        (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G v.val w).mpr hvw),
      card_neighborFinset_eq_degree] at hcard
    have := (G.degree_le_maxDegree v.val).trans hΔ.le; omega
  have hG'_ω : G'.cliqueNum < k := by
    obtain ⟨Q, hQ⟩ := G'.exists_isNClique_cliqueNum; by_contra hge; push Not at hge
    obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq (hQ.card_eq.symm ▸ hge)
    let Qv : Finset V := Q'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hQv_cl : G.IsNClique k Qv := ⟨fun a ha b hb hab ↦ by
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact hQ.isClique (hQ'Q ha') (hQ'Q hb') (fun h ↦ hab (congrArg Subtype.val h)),
      by rw [Finset.card_map, hQ'card]⟩
    obtain ⟨x, hx⟩ := hI_hit Qv hQv_cl
    obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).2
    have hyx' : y.val = x := hyx
    exact y.property (hyx'.symm ▸ hIM (Finset.mem_inter.mp hx).1)
  have hG'_chi : G'.chromaticNumber = k := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v₀, hv₀M⟩ := hM_ne
      let emb : G' ↪g G.induce ({v₀}ᶜ : Set V) :=
        ⟨⟨fun x ↦ ⟨x.val, fun h ↦ x.property (h ▸ hv₀M)⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ({v₀}ᶜ : Set V) → V) h)⟩, Iff.rfl⟩
      exact Order.le_of_lt_add_one (lt_of_le_of_lt (chromaticNumber_mono_of_hom emb.toHom)
        (by simpa using hcrit.chromaticNumber_induce_compl_singleton_lt v₀))
    · by_contra hlt; push Not at hlt
      obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp <| Order.le_of_lt_add_one <| by
        have : (k : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) + 1 := by norm_cast; omega
        rwa [← this]
      have hcolG : G.Colorable k := (by omega : 1 + (k - 1) = k) ▸ colorable_add_of_partition
        ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hab ↦ (hM_ind a.property b.property
            (G.ne_of_adj hab) hab).elim⟩
        ⟨Coloring.mk (fun x ↦ c ⟨x.val, Finset.mem_compl.mp x.property⟩) fun h ↦ c.valid h⟩
      have hle := hcolG.chromaticNumber_le; rw [hchi] at hle
      have : k + 1 ≤ k := by exact_mod_cast hle
      omega
  obtain ⟨T, hT_chi, hT_crit⟩ := exists_induce_isVertexCritical G'
  have hT_chi' : (G'.induce (T : Set S)).chromaticNumber = k := hT_chi.trans hG'_chi
  have hT_ω : (G'.induce (T : Set S)).cliqueNum < k :=
    lt_of_le_of_lt (G'.cliqueNum_induce_le _) hG'_ω
  exact hno (G'.induce (T : Set S)) (hℋ.induce (hℋ.induce hG S) (T : Set S))
    (by simpa [hG'_chi] using hT_crit) hT_chi'
    (maxDegree_eq_of_chromaticNumber_eq_of_cliqueNum_lt (by omega) hT_chi'
      (maxDegree_induce_le.trans hG'_Δ) hT_ω) hT_ω

/-- **Catlin–Kostochka Reduction to `9`-Vertex-Critical Graphs**: if a hereditary graph class `ℋ`
contains no `9`-vertex-critical finite graph with `χ = Δ = 9` and `ω < 9`, then every finite
graph in `ℋ` satisfies the Borodin–Kostochka bound. -/
theorem satisfiesBorodinKostochka_of_no_nine_vertexCritical
    {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop} (hℋ : IsHereditaryClass ℋ)
    (hno9 : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ℋ G → G.IsVertexCritical 9 → G.chromaticNumber = 9 → G.maxDegree = 9 →
      G.cliqueNum < 9 → False) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ℋ G → G.SatisfiesBorodinKostochka := by
  have hno_ge : ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ℋ G → G.IsVertexCritical (9 + n) → G.chromaticNumber = (9 + n : ℕ) →
      G.maxDegree = 9 + n → G.cliqueNum < 9 + n → False := fun n ↦ by
    induction n with
    | zero => intro V _ G _ hG hc hchi hΔ hω; exact hno9 G hG hc hchi hΔ hω
    | succ n ih => exact catlin_kostochka_step hℋ (by omega) ih
  intro V _ G _ hG hΔ
  classical
  by_contra hnot
  have hbr := chromaticNumber_le_max_cliqueNum_maxDegree (by omega : 3 ≤ G.maxDegree)
  have hlt_max : ((max (G.maxDegree - 1) G.cliqueNum : ℕ) : ℕ∞) < G.chromaticNumber :=
    lt_of_not_ge hnot
  have hc_eq : G.chromaticNumber = G.chromaticNumber.toNat := (ENat.natCast_toNat
    (chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩)).symm
  rw [hc_eq] at hbr hlt_max
  have hbr' : G.chromaticNumber.toNat ≤ max G.cliqueNum G.maxDegree := by exact_mod_cast hbr
  have hlt' : max (G.maxDegree - 1) G.cliqueNum < G.chromaticNumber.toNat := by
    exact_mod_cast hlt_max
  have hchi_eq : G.chromaticNumber = G.maxDegree :=
    hc_eq.trans (by rw [show G.chromaticNumber.toNat = G.maxDegree by omega])
  obtain ⟨S, hS_chi, hS_crit⟩ := exists_induce_isVertexCritical G
  have hS_chi' : (G.induce (S : Set V)).chromaticNumber = G.maxDegree := hS_chi.trans hchi_eq
  have hS_ω : (G.induce (S : Set V)).cliqueNum < G.maxDegree :=
    lt_of_le_of_lt (G.cliqueNum_induce_le _) (by omega)
  have hS_Δ : (G.induce (S : Set V)).maxDegree = G.maxDegree :=
    maxDegree_eq_of_chromaticNumber_eq_of_cliqueNum_lt (by omega) hS_chi' maxDegree_induce_le hS_ω
  have hadd : 9 + (G.maxDegree - 9) = G.maxDegree := by omega
  exact hno_ge (G.maxDegree - 9) (G.induce (S : Set V)) (hℋ.induce hG (S : Set V))
    (hadd.symm ▸ by simpa [hchi_eq] using hS_crit) (by rw [hadd]; exact hS_chi')
    (by rw [hadd]; exact hS_Δ) (by rw [hadd]; exact hS_ω)

/-- **Catlin–Kostochka Reduction to `Δ = 9`**: to prove the Borodin–Kostochka conjecture for a
hereditary graph class `ℋ`, it suffices to prove `χ(G) ≤ max(8, ω(G))` for every finite graph
`G ∈ ℋ` with `Δ(G) = 9`. -/
theorem satisfiesBorodinKostochka_of_maxDegree_eq_nine
    {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop} (hℋ : IsHereditaryClass ℋ)
    (h9 : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ℋ G → G.maxDegree = 9 → G.chromaticNumber ≤ (max 8 G.cliqueNum : ℕ)) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ℋ G → G.SatisfiesBorodinKostochka :=
  satisfiesBorodinKostochka_of_no_nine_vertexCritical hℋ fun G _ hG _ hchi hΔ hω ↦ by
    have hle := h9 G hG hΔ; rw [hchi] at hle
    have : 9 ≤ max 8 G.cliqueNum := by exact_mod_cast hle
    omega

end CatlinKostochka

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `SimpleGraph.IsHereditaryClass`: the class of triangle-free graphs
is hereditary and contains `⊥ : SimpleGraph (Fin 2)`. -/
theorem exists_nontrivial_isHereditaryClass :
    ∃ ℋ : ∀ {V : Type}, SimpleGraph V → Prop,
      IsHereditaryClass ℋ ∧ ℋ (⊥ : SimpleGraph (Fin 2)) :=
  ⟨fun G ↦ G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)),
    isHereditaryClass_isInducedSubgraphFree _,
    fun ⟨f⟩ ↦ by have := Fintype.card_le_of_injective f f.injective; simp at this⟩

/-- Non-tautology witness for `SimpleGraph.IsHereditaryClass`: the class of graphs having at
least one edge is not hereditary (`⊤` on `Fin 2` has an edge, while its induced subgraph on
`Fin 1` does not). -/
theorem exists_nontrivial_not_isHereditaryClass :
    ∃ ℋ : ∀ {V : Type}, SimpleGraph V → Prop, ¬ IsHereditaryClass ℋ := by
  refine ⟨fun G ↦ ∃ u v, G.Adj u v, fun h ↦ ?_⟩
  let f : (⊥ : SimpleGraph (Fin 1)) ↪g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩, fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
  obtain ⟨_, _, huv⟩ := h (⟨0, 1, by decide⟩ : ∃ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u v) ⟨f⟩
  exact huv

/-- Positive witness for `SimpleGraph.SatisfiesBorodinKostochka`: every complete graph
`⊤ : SimpleGraph (Fin n)` satisfies the Borodin–Kostochka bound (with equality `χ = ω = n`). -/
theorem satisfiesBorodinKostochka_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).SatisfiesBorodinKostochka := fun _ ↦ by
  rw [chromaticNumber_top, cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact_mod_cast le_max_right ((⊤ : SimpleGraph (Fin n)).maxDegree - 1) n

/-- Positive witness for `SimpleGraph.SatisfiesBorodinKostochka`: every edgeless graph
`⊥ : SimpleGraph (Fin n)` vacuously satisfies the Borodin–Kostochka bound (`maxDegree = 0`). -/
theorem satisfiesBorodinKostochka_bot_fin (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).SatisfiesBorodinKostochka := fun hΔ ↦ by
  have h0 : (⊥ : SimpleGraph (Fin n)).maxDegree = 0 := maxDegree_bot_eq_zero; omega

/-- Sharpness of `3 ≤ G.maxDegree` in `SimpleGraph.chromaticNumber_le_max_cliqueNum_maxDegree`:
the `5`-cycle `cycleGraph 5` has `maxDegree = 2`, `cliqueNum = 2`, and `chromaticNumber = 3 > 2`. -/
theorem not_chromaticNumber_le_max_cliqueNum_maxDegree_cycleGraph_five :
    ¬ ((cycleGraph 5).chromaticNumber ≤
      (max (cycleGraph 5).cliqueNum (cycleGraph 5).maxDegree : ℕ)) := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)
  have hΔ : (cycleGraph 5).maxDegree = 2 := hreg.maxDegree_eq
  have hω : (cycleGraph 5).cliqueNum ≤ 2 := by
    obtain ⟨Q, hQ⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
    by_contra hgt; push Not at hgt
    obtain ⟨T, hTQ, hTcard⟩ := Finset.exists_subset_card_eq (hQ.card_eq.symm ▸ hgt)
    have hcl : (cycleGraph 5).IsNClique 3 T :=
        ⟨hQ.isClique.subset (Finset.coe_subset.mpr hTQ), hTcard⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < #T)
    have hex : ∃ a b c : Fin 5, (cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b c ∧
        (cycleGraph 5).Adj c a :=
            ⟨a, b, c, hcl.isClique ha hb hab, hcl.isClique hb hc hbc, hcl.isClique hc ha hac.symm⟩
    revert hex; decide
  intro hle
  exact not_colorable_cycleGraph_five_two (chromaticNumber_le_iff_colorable.mp
    (hle.trans (by exact_mod_cast max_le hω hΔ.le)))

/-- Sharpness of `5 ≤ k` in `SimpleGraph.exists_isIndepSet_hits_isNClique`: the `7`-vertex
circulant graph $C_7^2$ (`(a - b) mod 7 ∈ {1, 2, 5, 6}`) is $4$-regular, $K_4$-free, and has
independence number $2$, whereas every vertex lies in only $3$ of its $7$ cyclic triangles, so no
independent set can intersect every triangle. -/
theorem not_exists_isIndepSet_hits_isNClique_three :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
      G.maxDegree ≤ 4 ∧ G.CliqueFree 4 ∧
      ¬ ∃ I : Finset (Fin 7), G.IsIndepSet (I : Set (Fin 7)) ∧
        ∀ S : Finset (Fin 7), G.IsNClique 3 S → (I ∩ S).Nonempty := by
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun a b ↦
        (let d := (a.val + 7 - b.val) % 7; d == 1 || d == 2 || d == 5 || d == 6) = true
      symm := ⟨fun a b ↦ by revert a b; decide⟩
      loopless := ⟨fun a ↦ by revert a; decide⟩ }
  refine ⟨G, inferInstance, maxDegree_le_of_forall_degree_le _ _ (by decide), ?_, ?_⟩
  · intro S hS
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hS.card_eq]; omega : 0 < #S)
    obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card.mp
      (by rw [Finset.card_erase_of_mem ha, hS.card_eq]; omega : 2 < #(S.erase a))
    have hb' := Finset.mem_erase.mp hb; have hc' := Finset.mem_erase.mp hc
    have hd' := Finset.mem_erase.mp hd
    have hex : ∃ a b c d : Fin 7, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧
        G.Adj b c ∧ G.Adj b d ∧ G.Adj c d :=
      ⟨a, b, c, d, hS.isClique ha hb'.2 hb'.1.symm, hS.isClique ha hc'.2 hc'.1.symm, hS.isClique
          ha hd'.2 hd'.1.symm,
        hS.isClique hb'.2 hc'.2 hbc, hS.isClique hb'.2 hd'.2 hbd, hS.isClique hc'.2 hd'.2 hcd⟩
    revert hex; decide
  · rintro ⟨I, hI_ind, hI_hit⟩
    have hcard : #I ≤ 2 := by_contra fun hgt ↦ by
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < #I)
      have hex : ∃ a b c : Fin 7, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c :=
        ⟨a, b, c, hab, hac, hbc, hI_ind ha hb hab, hI_ind ha hc hac, hI_ind hb hc hbc⟩
      revert hex; decide
    let T : Fin 7 → Finset (Fin 7) := fun i ↦ {i, i + 1, i + 2}
    have hT_cl : ∀ i : Fin 7, G.IsNClique 3 (T i) := fun i ↦ by
      fin_cases i <;> exact ⟨by decide, by decide⟩
    have hdeg3 : ∀ x : Fin 7, #(Finset.univ.filter fun i : Fin 7 ↦ x ∈ T i) = 3 :=
      fun x ↦ by fin_cases x <;> decide
    have hcov : 7 ≤ 3 * #I := calc
      7 = #(Finset.univ : Finset (Fin 7)) := by simp
      _ ≤ #(I.biUnion fun x ↦ Finset.univ.filter fun i : Fin 7 ↦ x ∈ T i) :=
        Finset.card_le_card fun i _ ↦ let ⟨x, hx⟩ := hI_hit (T i) (hT_cl i)
          Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_inter.mp hx).2⟩⟩
      _ ≤ ∑ x ∈ I, #(Finset.univ.filter fun i : Fin 7 ↦ x ∈ T i) := Finset.card_biUnion_le
      _ = 3 * #I := by simp [hdeg3, mul_comm]
    omega

end Witnesses

end SimpleGraph
