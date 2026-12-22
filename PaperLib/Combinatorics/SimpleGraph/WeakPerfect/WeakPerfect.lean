module

public import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication

/-!
# Lovász's Weak Perfect Graph Theorem

This module proves Lovász's Clique-Hitting Lemma, Lovász's Weak Perfect Graph Theorem, and
clique-cover duality for Berge-perfect simple graphs on arbitrary and finite vertex types, building
on Lovász's Clique Replication Theorem
(`PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication`):

1. **Lovász's Clique-Hitting Lemma (`lem:sg_wp_clique_hitting`)**:
   - `SimpleGraph.IsPerfect.exists_clique_hitting_maximumIndepSets`: every nonempty finite
     Berge-perfect simple graph `G` possesses a clique `K` that intersects every maximum
     independent set of `G` and whose vertices each belong to at least one maximum independent set
     of `G`.
2. **Lovász's Weak Perfect Graph Theorem and Clique-Cover Duality (`thm:sg_wp_weak_perfect`,
   `cor:sg_wp_clique_cover`)**:
   - `SimpleGraph.IsPerfect.colorable_compl_indepNum`: for every finite Berge-perfect simple graph
     `G`, the complement `Gᶜ` is `G.indepNum`-colorable.
   - `SimpleGraph.IsPerfect.chromaticNumber_compl_eq_indepNum`: for every finite Berge-perfect
     simple graph `G`, `Gᶜ.chromaticNumber = G.indepNum`.
   - `SimpleGraph.IsPerfect.compl_of_weakPerfect`: if `G` is Berge-perfect on an arbitrary
     (possibly infinite) vertex type `V`, then `Gᶜ` is Berge-perfect.
   - `SimpleGraph.isPerfect_compl_iff_of_weakPerfect`: `Gᶜ.IsPerfect ↔ G.IsPerfect` on arbitrary
     vertex types.
   - `SimpleGraph.IsPerfect.exists_clique_cover_indepNum`: every finite Berge-perfect simple graph
     `G` admits a partition of its vertex set into `G.indepNum` pairwise disjoint nonempty cliques.
3. **Concrete Witnesses (`prop:sg_wp_witnesses`)**:
   - `SimpleGraph.isPerfect_compl_addTrueTwin_cycleGraph_four`,
     `SimpleGraph.chromaticNumber_compl_cycleGraph_four`,
     `SimpleGraph.chromaticNumber_compl_cycleGraph_five`.

## Main declarations

- `SimpleGraph.IsPerfect.exists_clique_hitting_maximumIndepSets`
- `SimpleGraph.IsPerfect.colorable_compl_indepNum`
- `SimpleGraph.IsPerfect.chromaticNumber_compl_eq_indepNum`
- `SimpleGraph.IsPerfect.compl_of_weakPerfect`
- `SimpleGraph.isPerfect_compl_iff_of_weakPerfect`
- `SimpleGraph.IsPerfect.exists_clique_cover_indepNum`
- `SimpleGraph.isPerfect_compl_addTrueTwin_cycleGraph_four`,
  `SimpleGraph.chromaticNumber_compl_cycleGraph_four`,
  `SimpleGraph.chromaticNumber_compl_cycleGraph_five`

## References

* Veronica Phan, *Quasiperfect graph*, arXiv:2208.14894 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section CliqueHitting

private lemma chromaticNumber_eq_cliqueNum_of_isPerfect {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsPerfect) : H.chromaticNumber = H.cliqueNum := by
  rw [← chromaticNumber_congr (induceUnivIso (G := H)),
    ← cliqueNum_congr (induceUnivIso (G := H))]
  exact hH (Set.toFinite Set.univ)

private lemma exists_clique_inter_maximumIndepSet_nonempty {V : Type*} [Finite V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsPerfect) :
    ∃ K₀ : Finset V, G.IsClique (K₀ : Set V) ∧
      ∀ I : Finset V, G.IsMaximumIndepSet I → (K₀ ∩ I).Nonempty := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hcontra
  push Not at hcontra
  let I_of : Finset V → Finset V := fun K ↦
    if hK : G.IsClique (K : Set V) then Classical.choose (hcontra K hK) else ∅
  have hI_max : ∀ K : Finset V, G.IsClique (K : Set V) → G.IsMaximumIndepSet (I_of K) := by
    intro K hK
    simpa [I_of, hK] using (Classical.choose_spec (hcontra K hK)).1
  have hI_disj : ∀ K : Finset V, G.IsClique (K : Set V) → K ∩ I_of K = ∅ := by
    intro K hK
    exact Finset.not_nonempty_iff_eq_empty.mp
      (by simpa [I_of, hK] using (Classical.choose_spec (hcontra K hK)).2)
  let 𝒦 : Finset (Finset V) := Finset.univ.filter fun K : Finset V ↦ G.IsClique (K : Set V)
  have hmem_𝒦 : ∀ K : Finset V, K ∈ 𝒦 ↔ G.IsClique (K : Set V) := by
    intro K
    simp [𝒦]
  have h𝒦_pos : 1 ≤ 𝒦.card :=
    Finset.card_pos.mpr ⟨∅, (hmem_𝒦 ∅).mpr (by simp)⟩
  let w : V → ℕ := fun v ↦ (𝒦.filter fun K ↦ v ∈ I_of K).card
  let G' := G.cliqueReplication w
  have hG'perf : G'.chromaticNumber = G'.cliqueNum :=
    chromaticNumber_eq_cliqueNum_of_isPerfect (hG.cliqueReplication w)
  have hclique_le : G'.cliqueNum ≤ 𝒦.card - 1 := by
    obtain ⟨C', hC'⟩ := G'.exists_isNClique_cliqueNum
    let C : Finset V := C'.image Sigma.fst
    have hCcl : G.IsClique (C : Set V) := by
      rw [Finset.coe_image]
      rintro _ ⟨⟨u, i⟩, hp, rfl⟩ _ ⟨⟨v, j⟩, hq, rfl⟩ huv
      have hpq : (⟨u, i⟩ : (x : V) × Fin (w x)) ≠ ⟨v, j⟩ :=
        fun h ↦ huv (congrArg Sigma.fst h)
      rcases hC'.isClique hp hq hpq with ⟨rfl, _⟩ | hadj
      · exact (huv rfl).elim
      · exact hadj
    have hCmem : C ∈ 𝒦 := (hmem_𝒦 C).mpr hCcl
    have hC'_sub : C' ⊆ C.sigma fun v ↦ (Finset.univ : Finset (Fin (w v))) := by
      intro ⟨v, i⟩ hv
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hv, Finset.mem_univ i⟩
    have hsum_w : (∑ v ∈ C, w v) = ∑ K ∈ 𝒦, (C ∩ I_of K).card := by
      calc (∑ v ∈ C, w v)
          = ∑ v ∈ C, ∑ K ∈ 𝒦, (if v ∈ I_of K then 1 else 0) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              dsimp only [w]
              rw [Finset.card_filter]
        _ = ∑ K ∈ 𝒦, ∑ v ∈ C, (if v ∈ I_of K then 1 else 0) := Finset.sum_comm
        _ = ∑ K ∈ 𝒦, (C ∩ I_of K).card := by
              refine Finset.sum_congr rfl fun K _ ↦ ?_
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    have hinter_le : ∀ K ∈ 𝒦, (C ∩ I_of K).card ≤ 1 := by
      intro K hK
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      by_contra hxy
      rw [Finset.mem_inter] at hx hy
      exact (hI_max K ((hmem_𝒦 K).mp hK)).isIndepSet hx.2 hy.2 hxy (hCcl hx.1 hy.1 hxy)
    have hC_inter_zero : (C ∩ I_of C).card = 0 := by
      rw [hI_disj C hCcl, Finset.card_empty]
    calc G'.cliqueNum
        = C'.card := hC'.card_eq.symm
      _ ≤ (C.sigma fun v ↦ (Finset.univ : Finset (Fin (w v)))).card :=
          Finset.card_le_card hC'_sub
      _ = ∑ v ∈ C, w v := by simp [Finset.card_sigma]
      _ = ∑ K ∈ 𝒦, (C ∩ I_of K).card := hsum_w
      _ = (C ∩ I_of C).card + ∑ K ∈ 𝒦.erase C, (C ∩ I_of K).card :=
          (Finset.add_sum_erase 𝒦 (fun K ↦ (C ∩ I_of K).card) hCmem).symm
      _ ≤ 0 + ∑ _K ∈ 𝒦.erase C, 1 := by
          rw [hC_inter_zero]
          exact Nat.add_le_add_left
            (Finset.sum_le_sum fun K hK ↦ hinter_le K (Finset.erase_subset C 𝒦 hK)) 0
      _ = 𝒦.card - 1 := by simp [Finset.card_erase_of_mem hCmem]
  have hcard_V' : Fintype.card ((v : V) × Fin (w v)) = 𝒦.card * G.indepNum := by
    calc Fintype.card ((v : V) × Fin (w v))
        = ∑ v : V, w v := by simp
      _ = ∑ v ∈ Finset.univ, ∑ K ∈ 𝒦, (if v ∈ I_of K then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [w]
          rw [Finset.card_filter]
      _ = ∑ K ∈ 𝒦, ∑ v ∈ Finset.univ, (if v ∈ I_of K then 1 else 0) := Finset.sum_comm
      _ = ∑ K ∈ 𝒦, (I_of K).card := by
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [← Finset.card_filter]
          simp
      _ = ∑ _K ∈ 𝒦, G.indepNum := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          exact G.maximumIndepSet_card_eq_indepNum (I_of K) (hI_max K ((hmem_𝒦 K).mp hK))
      _ = 𝒦.card * G.indepNum := by simp
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hG'perf.le
  let J : Fin G'.cliqueNum → Finset ((v : V) × Fin (w v)) :=
    fun i ↦ Finset.univ.filter fun p ↦ c p = i
  have huniv_sub : Finset.univ ⊆ (Finset.univ : Finset (Fin G'.cliqueNum)).biUnion J := by
    intro p _
    exact Finset.mem_biUnion.mpr
      ⟨c p, Finset.mem_univ (c p), Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  have hJ_card : ∀ i : Fin G'.cliqueNum, (J i).card ≤ G.indepNum := by
    intro i
    have hind : G'.IsIndepSet ((J i : Finset ((v : V) × Fin (w v))) :
        Set ((v : V) × Fin (w v))) := by
      intro p hp q hq hpq hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact c.valid hadj (hp.2.trans hq.2.symm)
    exact hind.card_le_indepNum.trans (cliqueReplication_indepNum_le G w)
  have hmul_le : 𝒦.card * G.indepNum ≤ G'.cliqueNum * G.indepNum := by
    calc 𝒦.card * G.indepNum
        = Fintype.card ((v : V) × Fin (w v)) := hcard_V'.symm
      _ = (Finset.univ : Finset ((v : V) × Fin (w v))).card := Finset.card_univ.symm
      _ ≤ ((Finset.univ : Finset (Fin G'.cliqueNum)).biUnion J).card :=
          Finset.card_le_card huniv_sub
      _ ≤ ∑ i : Fin G'.cliqueNum, (J i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin G'.cliqueNum, G.indepNum := Finset.sum_le_sum fun i _ ↦ hJ_card i
      _ = G'.cliqueNum * G.indepNum := by simp
  have hind_pos : 0 < G.indepNum := by
    rw [← cliqueNum_compl]
    exact Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite
  have h𝒦_le : 𝒦.card ≤ G'.cliqueNum := Nat.le_of_mul_le_mul_right hmul_le hind_pos
  omega

/-- **Lovász's Clique-Hitting Lemma**: every nonempty finite Berge-perfect simple graph `G`
possesses a clique `K` that intersects every maximum independent set of `G` and whose vertices
each belong to at least one maximum independent set of `G`. -/
theorem IsPerfect.exists_clique_hitting_maximumIndepSets {V : Type*} [Finite V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsPerfect) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧
      (∀ I : Finset V, G.IsMaximumIndepSet I → (K ∩ I).Nonempty) ∧
      (∀ v ∈ K, ∃ I : Finset V, G.IsMaximumIndepSet I ∧ v ∈ I) := by
  classical
  obtain ⟨K₀, hK₀cl, hK₀hit⟩ := exists_clique_inter_maximumIndepSet_nonempty hG
  let K : Finset V := K₀.filter fun v ↦ ∃ I : Finset V, G.IsMaximumIndepSet I ∧ v ∈ I
  refine ⟨K, ?_, ?_, ?_⟩
  · exact hK₀cl.subset (Finset.coe_subset.mpr (Finset.filter_subset _ K₀))
  · intro I hI
    obtain ⟨v, hv⟩ := hK₀hit I hI
    rw [Finset.mem_inter] at hv
    exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hv.1, ⟨I, hI, hv.2⟩⟩, hv.2⟩⟩
  · intro v hv
    exact (Finset.mem_filter.mp hv).2

end CliqueHitting

section WeakPerfectTheorem

private lemma colorable_compl_indepNum_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsPerfect → Hᶜ.Colorable H.indepNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hn hH
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      exact (colorable_zero_iff.mpr this).mono (Nat.zero_le _)
    · have : Nonempty W := Fintype.card_pos_iff.mp (hn ▸ hn_pos)
      obtain ⟨K, hKcl, hKhit, hKmem⟩ := hH.exists_clique_hitting_maximumIndepSets
      obtain ⟨I₀, hI₀⟩ := H.maximumIndepSet_exists
      obtain ⟨v₀, hv₀⟩ := hKhit I₀ hI₀
      have hv₀K : v₀ ∈ K := (Finset.mem_inter.mp hv₀).1
      have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨v₀, hv₀K⟩
      let U : Set W := (K : Set W)ᶜ
      let H' := H.induce U
      have hcardU : Fintype.card U < n := by
        have h1 : Fintype.card U = Fintype.card W - K.card := by
          simpa [U] using Fintype.card_compl_set (K : Set W)
        omega
      obtain ⟨c'⟩ := ih (Fintype.card U) hcardU H' rfl (hH.induce U)
      have hα_eq : H'.indepNum + 1 = H.indepNum := by
        have hle1 : H'.indepNum + 1 ≤ H.indepNum := by
          obtain ⟨I', hI'⟩ := H'.maximumIndepSet_exists
          let I : Finset W := I'.map ⟨Subtype.val, Subtype.val_injective⟩
          have hI_ind : H.IsIndepSet (I : Set W) := by
            rw [Finset.coe_map]
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
            exact hI'.isIndepSet hx hy (fun h ↦ hxy (congrArg Subtype.val h))
          have hI_card : I.card = H'.indepNum := by
            rw [Finset.card_map, H'.maximumIndepSet_card_eq_indepNum I' hI']
          have hle0 : H'.indepNum ≤ H.indepNum := hI_card ▸ hI_ind.card_le_indepNum
          have hne : H'.indepNum ≠ H.indepNum := by
            intro heq
            have hI_max : H.IsMaximumIndepSet I :=
              ⟨hI_ind, fun J hJ ↦ hJ.card_le_indepNum.trans_eq (hI_card.trans heq).symm⟩
            obtain ⟨x, hx⟩ := hKhit I hI_max
            rw [Finset.mem_inter, Finset.mem_map] at hx
            obtain ⟨hxK, y, _, rfl⟩ := hx
            exact y.property hxK
          omega
        have hle2 : H.indepNum ≤ H'.indepNum + 1 := by
          obtain ⟨I, hI_max, hv₀I⟩ := hKmem v₀ hv₀K
          have hsubU : ∀ u ∈ I.erase v₀, u ∈ U := by
            intro u hu huK
            rw [Finset.mem_erase] at hu
            exact hI_max.isIndepSet hv₀I hu.2 hu.1.symm (hKcl hv₀K huK hu.1.symm)
          let I' : Finset U := (I.erase v₀).subtype (· ∈ U)
          have hI'_ind : H'.IsIndepSet (I' : Set U) := by
            intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at hx hy
            exact hI_max.isIndepSet hx.2 hy.2 (fun h ↦ hxy (Subtype.ext h))
          have hI'_card : I'.card = H.indepNum - 1 := by
            rw [Finset.card_subtype, Finset.filter_true_of_mem hsubU,
              Finset.card_erase_of_mem hv₀I, H.maximumIndepSet_card_eq_indepNum I hI_max]
          have hle_sub : H.indepNum - 1 ≤ H'.indepNum := hI'_card ▸ hI'_ind.card_le_indepNum
          omega
        omega
      let c : Hᶜ.Coloring (Fin (H'.indepNum + 1)) := Coloring.mk
        (fun w ↦ if hw : w ∈ K then Fin.last H'.indepNum else (c' ⟨w, hw⟩).castSucc)
        (fun {x y} hxy ↦ by
          rw [compl_adj] at hxy
          rcases hxy with ⟨hne, hnadj⟩
          by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
          · exact (hnadj (hKcl hx hy hne)).elim
          · simp only [hx, hy, ↓reduceDIte]
            exact (Fin.castSucc_ne_last _).symm
          · simp only [hx, hy, ↓reduceDIte]
            exact Fin.castSucc_ne_last _
          · simp only [hx, hy, ↓reduceDIte]
            have hadj' : (H')ᶜ.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
              rw [compl_adj]
              exact ⟨fun h ↦ hne (congrArg Subtype.val h), hnadj⟩
            exact (Fin.castSucc_injective _).ne (c'.valid hadj'))
      exact hα_eq ▸ ⟨c⟩

/-- For every finite Berge-perfect simple graph `G`, the complement graph `Gᶜ` is
`G.indepNum`-colorable. -/
theorem IsPerfect.colorable_compl_indepNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : Gᶜ.Colorable G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact colorable_compl_indepNum_aux (Fintype.card V) G rfl hG

/-- **Clique-Cover Chromatic Duality**: for every finite Berge-perfect simple graph `G`,
the chromatic number of the complement `Gᶜ` equals the independence number `G.indepNum`. -/
theorem IsPerfect.chromaticNumber_compl_eq_indepNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : Gᶜ.chromaticNumber = G.indepNum :=
  le_antisymm hG.colorable_compl_indepNum.chromaticNumber_le
    (G.cliqueNum_compl ▸ Gᶜ.cliqueNum_le_chromaticNumber)

/-- **Lovász's Weak Perfect Graph Theorem**: the complement `Gᶜ` of any Berge-perfect simple
graph `G` on an arbitrary (possibly infinite) vertex type `V` is Berge-perfect. -/
theorem IsPerfect.compl_of_weakPerfect {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) :
    Gᶜ.IsPerfect := by
  intro S hS
  have : Finite S := hS.to_subtype
  have hind : Gᶜ.induce S = (G.induce S)ᶜ := by
    ext x y
    simp
  rw [hind, (hG.induce S).chromaticNumber_compl_eq_indepNum, cliqueNum_compl]

/-- **Lovász's Weak Perfect Graph Theorem (Biconditional)**: a simple graph `G` on an arbitrary
vertex type `V` is Berge-perfect if and only if its complement `Gᶜ` is Berge-perfect. -/
theorem isPerfect_compl_iff_of_weakPerfect {V : Type*} {G : SimpleGraph V} :
    Gᶜ.IsPerfect ↔ G.IsPerfect :=
  ⟨fun h ↦ compl_compl G ▸ h.compl_of_weakPerfect, IsPerfect.compl_of_weakPerfect⟩

/-- **Clique-Cover Duality (Partition Form)**: for every finite Berge-perfect simple graph `G`,
the vertex set `Finset.univ` can be partitioned into `G.indepNum` pairwise disjoint nonempty cliques
of `G`. -/
theorem IsPerfect.exists_clique_cover_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPerfect) :
    ∃ K : Fin G.indepNum → Finset V,
      (∀ i, (K i).Nonempty ∧ G.IsClique (K i : Set V)) ∧
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      Finset.univ.biUnion K = Finset.univ := by
  classical
  obtain ⟨c⟩ := hG.colorable_compl_indepNum
  let K : Fin G.indepNum → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  refine ⟨K, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩
  · by_contra hne
    have hne_all : ∀ v : V, c v ≠ i := fun v hv ↦
      hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    let i' : Fin (m + 1) := Fin.cast hm i
    have hex : ∀ v : V, ∃ j : Fin m, i'.succAbove j = (c v).cast hm := by
      intro v
      refine Fin.exists_succAbove_eq fun heq ↦ hne_all v ?_
      exact Fin.ext (by simpa [i'] using congrArg Fin.val heq)
    let c' : Gᶜ.Coloring (Fin m) := Coloring.mk
      (fun v ↦ Classical.choose (hex v))
      (fun {u v} huv heq ↦ by
        have huvc : c u ≠ c v := c.valid huv
        have h1 := Classical.choose_spec (hex u)
        have h2 := Classical.choose_spec (hex v)
        rw [heq, h2] at h1
        have hval : (c u).val = (c v).val := by simpa using congrArg Fin.val h1.symm
        exact huvc (Fin.ext hval))
    have hle : Gᶜ.chromaticNumber ≤ (m : ℕ∞) := ⟨c'⟩ |> Colorable.chromaticNumber_le
    rw [hG.chromaticNumber_compl_eq_indepNum, hm, Nat.cast_le] at hle
    omega
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    by_contra hnadj
    exact c.valid ((compl_adj G u v).mpr ⟨huv, hnadj⟩) (hu.2.trans hv.2.symm)
  · dsimp only
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [K, Finset.mem_filter] at hvi hvj
    exact hij (hvi.2.symm.trans hvj.2)
  · ext v
    simp [K]

end WeakPerfectTheorem

section Witnesses

private lemma cycleGraph_four_indepNum_eq_two : (cycleGraph 4).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
    have hle : ∀ J : Finset (Fin 4),
        (cycleGraph 4).IsIndepSet (J : Set (Fin 4)) → J.card ≤ 2 := by decide
    exact hI.card_eq ▸ hle I hI.isIndepSet
  · have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    simpa using hind.card_le_indepNum

/-- The complement `((cycleGraph 4).addTrueTwin 0)ᶜ` of the true-twin extension of `cycleGraph 4`
is Berge-perfect. -/
theorem isPerfect_compl_addTrueTwin_cycleGraph_four :
    ((cycleGraph 4).addTrueTwin 0)ᶜ.IsPerfect :=
  isPerfect_addTrueTwin_cycleGraph_four.compl_of_weakPerfect

/-- The chromatic number of `(cycleGraph 4)ᶜ` is `2`. -/
private theorem chromaticNumber_compl_cycleGraph_four : (cycleGraph 4)ᶜ.chromaticNumber = 2 := by
  rw [isPerfect_cycleGraph_four.chromaticNumber_compl_eq_indepNum, cycleGraph_four_indepNum_eq_two]
  rfl

/-- The chromatic number of `(cycleGraph 5)ᶜ` is `3` (strictly exceeding `ω((cycleGraph 5)ᶜ) = 2`
and witnessing sharpness of Berge perfection). -/
private theorem chromaticNumber_compl_cycleGraph_five : (cycleGraph 5)ᶜ.chromaticNumber = 3 := by
  have hcol3 : (cycleGraph 5)ᶜ.Colorable 3 := by
    refine ⟨Coloring.mk (fun i : Fin 5 ↦ ⟨i.val / 2, by omega⟩) ?_⟩
    intro u v huv hEq
    fin_cases u <;> fin_cases v <;> simp_all [cycleGraph]
  have hnot2 : ¬ (cycleGraph 5)ᶜ.Colorable 2 := by
    rintro ⟨c⟩
    have h02 : (c 0).val ≠ (c 2).val :=
      Fin.val_ne_of_ne (c.valid (by decide : (cycleGraph 5)ᶜ.Adj 0 2))
    have h24 : (c 2).val ≠ (c 4).val :=
      Fin.val_ne_of_ne (c.valid (by decide : (cycleGraph 5)ᶜ.Adj 2 4))
    have h41 : (c 4).val ≠ (c 1).val :=
      Fin.val_ne_of_ne (c.valid (by decide : (cycleGraph 5)ᶜ.Adj 4 1))
    have h13 : (c 1).val ≠ (c 3).val :=
      Fin.val_ne_of_ne (c.valid (by decide : (cycleGraph 5)ᶜ.Adj 1 3))
    have h30 : (c 3).val ≠ (c 0).val :=
      Fin.val_ne_of_ne (c.valid (by decide : (cycleGraph 5)ᶜ.Adj 3 0))
    have hc0 := (c 0).isLt
    have hc1 := (c 1).isLt
    have hc2 := (c 2).isLt
    have hc3 := (c 3).isLt
    have hc4 := (c 4).isLt
    omega
  have hle : (cycleGraph 5)ᶜ.chromaticNumber ≤ (3 : ℕ) :=
    chromaticNumber_le_iff_colorable.mpr hcol3
  have hlt : ((2 : ℕ) : ℕ∞) < (cycleGraph 5)ᶜ.chromaticNumber :=
    lt_of_not_ge fun h ↦ hnot2 (chromaticNumber_le_iff_colorable.mp h)
  exact le_antisymm hle (Order.add_one_le_of_lt hlt)

end Witnesses

end SimpleGraph
