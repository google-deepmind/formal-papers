module

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication

/-!
# Lovász's Weak Perfect Graph Theorem under Standard Lean Axioms

This module proves Lovász's (1972) Replication Lemma and Weak Perfect Graph Theorem (`Gᶜ.IsPerfect
↔ G.IsPerfect`) directly on canonical `SimpleGraph` carriers over arbitrary (possibly infinite)
vertex types under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without
invoking `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` or any `@[megatheorem_corollary]`
declaration.

1. **Vertex-weight replication (`lem:sd_replication`)**:
   - `PaperLib.SimpleGraph.IsPerfect.weightReplication`: false-twin vertex-weight replication
     `(weightReplication G) w` preserves Berge perfection (`IsPerfect`) for arbitrary vertex types
     `V : Type*` and arbitrary weight functions `w : V → ℕ`.
   - `PaperLib.SimpleGraph.compl_weightReplication_compl_eq_cliqueReplication`: identifies the
     true-twin (clique) vertex-weight replication `((weightReplication Gᶜ) w)ᶜ` extensionally
     with the canonical clique replication `SimpleGraph.cliqueReplication G w`.
   - `PaperLib.SimpleGraph.IsPerfect.compl_weightReplication_compl`: true-twin (clique)
     vertex-weight replication `((weightReplication Gᶜ) w)ᶜ` preserves `IsPerfect`, derived from
     `SimpleGraph.isPerfect_cliqueReplication` in
     `PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication`.
2. **Lovász's Weak Perfect Graph Theorem (`thm:sd_wpgt`)**:
   - `PaperLib.SimpleGraph.weakPerfectGraphTheorem`: if `G : SimpleGraph V` is perfect
     (`G.IsPerfect`), then its complement `Gᶜ` is perfect (`Gᶜ.IsPerfect`), proved by finite
     induction on induced vertex cardinality using `IsPerfect.compl_weightReplication_compl` and
     the size-product inequality `IsPerfect.satisfiesLovaszSizeProduct` (`|V(H)| ≤ α(H) · ω(H)`).
   - `PaperLib.SimpleGraph.isPerfect_compl_iff_weak`: `Gᶜ.IsPerfect ↔ G.IsPerfect` on arbitrary
     vertex types.
3. **Independence–clique-cover duality (`cor:sd_alpha_theta`)**:
   - `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_cliqueCoverNumber`,
     `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_toNat_cliqueCoverNumber`, and
     `PaperLib.SimpleGraph.IsPerfect.exists_isCliquePartition_indepNum`: for every finite
     perfect graph `G`, `α(G) = θ(G)` and `V` admits a partition into `G.indepNum` cliques of `G`.
4. **Concrete witnesses (`prop:sd_wpgt_witnesses`)**:
   - `PaperLib.SimpleGraph.weakPerfectGraphTheorem_top`,
     `PaperLib.SimpleGraph.weakPerfectGraphTheorem_bot`,
     `PaperLib.SimpleGraph.isPerfect_compl_of_isChordal`,
     `PaperLib.SimpleGraph.isPerfect_compl_diamondGraph`,
     `PaperLib.SimpleGraph.isPerfect_compl_cycleGraph_four`, and the negative witness
     `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_five`.

## Main declarations

- `PaperLib.SimpleGraph.IsPerfect.weightReplication`,
  `PaperLib.SimpleGraph.compl_weightReplication_compl_eq_cliqueReplication`,
  `PaperLib.SimpleGraph.IsPerfect.compl_weightReplication_compl`
- `PaperLib.SimpleGraph.weakPerfectGraphTheorem`, `PaperLib.SimpleGraph.isPerfect_compl_iff_weak`
- `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_cliqueCoverNumber`,
  `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_toNat_cliqueCoverNumber`,
  `PaperLib.SimpleGraph.IsPerfect.exists_isCliquePartition_indepNum`
- `PaperLib.SimpleGraph.weakPerfectGraphTheorem_top`,
  `PaperLib.SimpleGraph.weakPerfectGraphTheorem_bot`,
  `PaperLib.SimpleGraph.isPerfect_compl_of_isChordal`,
  `PaperLib.SimpleGraph.isPerfect_compl_diamondGraph`,
  `PaperLib.SimpleGraph.isPerfect_compl_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_five`

## References

* Tom Adamczewski, William F. Klostermeyer, *A Counterexample to an Eternal Domination
  Conjecture*, arXiv:2609.11500 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ReplicationLemma

private lemma chromaticNumber_eq_cliqueNum_of_isPerfect {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsPerfect) : G.chromaticNumber = G.cliqueNum := by
  have huniv := hG (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso G), cliqueNum_congr (induceUnivIso G)] at huniv

/-- **False-twin vertex-weight replication lemma**: if `G : SimpleGraph V` is Berge-perfect on an
arbitrary (possibly infinite) vertex type `V`, then for every weight function `w : V → ℕ`, the
false-twin replicated graph `(weightReplication G) w` is Berge-perfect. -/
theorem IsPerfect.weightReplication {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect)
    (w : V → ℕ) : (PaperLib.SimpleGraph.weightReplication G w).IsPerfect := by
  intro S hS
  let T : Set V := Sigma.fst '' S
  have hT : T.Finite := hS.image Sigma.fst
  have hrep : ∀ u : T, ∃ p : S, p.val.1 = u.val := fun ⟨_, p, hp, hpu⟩ ↦ ⟨⟨p, hp⟩, hpu⟩
  choose rep hrep_eq using hrep
  have hrep_inj : Function.Injective rep := fun {u₁ u₂} h ↦ Subtype.ext <|
    (hrep_eq u₁).symm.trans ((congrArg (fun p : S ↦ p.val.1) h).trans (hrep_eq u₂))
  let emb : G.induce T ↪g (PaperLib.SimpleGraph.weightReplication G w).induce S :=
    { toFun := rep
      inj' := hrep_inj
      map_rel_iff' := fun {u₁ u₂} ↦ by
        change ((PaperLib.SimpleGraph.weightReplication G w).induce S).Adj (rep u₁) (rep u₂) ↔
          (G.induce T).Adj u₁ u₂
        simp only [induce_adj, weightReplication_adj]
        rw [hrep_eq u₁, hrep_eq u₂] }
  let proj : (PaperLib.SimpleGraph.weightReplication G w).induce S →g G.induce T :=
    { toFun := fun p ↦ ⟨p.val.1, ⟨p.val, p.property, rfl⟩⟩
      map_rel' := fun {_ _} h ↦ h }
  have : Finite S := hS.to_subtype
  have hcl : (G.induce T).cliqueNum ≤
      ((PaperLib.SimpleGraph.weightReplication G w).induce S).cliqueNum := by
    obtain ⟨K, hK⟩ := (G.induce T).exists_isNClique_cliqueNum
    have hKs : ((PaperLib.SimpleGraph.weightReplication G w).induce S).IsClique
        ((K.map emb.toEmbedding : Finset S) : Set S) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact emb.map_adj_iff.mpr (hK.isClique ha hb (emb.injective.ne_iff.mp hne))
    simpa [hK.card_eq] using hKs.card_le_cliqueNum
  have hch_le : ((PaperLib.SimpleGraph.weightReplication G w).induce S).chromaticNumber ≤
      (G.induce T).chromaticNumber := chromaticNumber_mono_of_hom proj
  have hcl_le_ch :=
    ((PaperLib.SimpleGraph.weightReplication G w).induce S).cliqueNum_le_chromaticNumber
  have hT_eq : (G.induce T).chromaticNumber = (G.induce T).cliqueNum := hG hT
  exact le_antisymm (hch_le.trans (hT_eq ▸ Nat.cast_le.mpr hcl)) hcl_le_ch

/-- True-twin (clique) vertex-weight replication `((weightReplication Gᶜ) w)ᶜ` coincides
extensionally with the canonical clique replication `G.cliqueReplication w`. -/
theorem compl_weightReplication_compl_eq_cliqueReplication {V : Type*} (G : SimpleGraph V)
    (w : V → ℕ) :
    (PaperLib.SimpleGraph.weightReplication Gᶜ w)ᶜ = G.cliqueReplication w := by
  ext ⟨v₁, i₁⟩ ⟨v₂, i₂⟩
  simp only [compl_adj, weightReplication_adj, cliqueReplication_adj, ne_eq, Sigma.mk.inj_iff]
  by_cases h : v₁ = v₂
  · subst h; simp [Fin.ext_iff]
  · simp [h]

/-- **Lovász's true-twin (clique) vertex-weight replication lemma**: if `G : SimpleGraph V` is
Berge-perfect on an arbitrary (possibly infinite) vertex type `V`, then for every weight function
`w : V → ℕ`, the clique-replicated graph `((weightReplication Gᶜ) w)ᶜ` is Berge-perfect. -/
theorem IsPerfect.compl_weightReplication_compl {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect)
    (w : V → ℕ) : ((PaperLib.SimpleGraph.weightReplication Gᶜ w)ᶜ).IsPerfect := by
  rw [compl_weightReplication_compl_eq_cliqueReplication]
  exact isPerfect_cliqueReplication hG w

end ReplicationLemma

section WeakPerfectGraphTheorem

private lemma exists_isNIndepSet_disjoint_of_not_colorable {W : Type*} [Fintype W]
    {H : SimpleGraph W}
    (hih : ∀ (U : Set W) [Fintype U], Fintype.card U < Fintype.card W →
      (H.induce U).IsPerfect → (H.induce U)ᶜ.chromaticNumber = (H.induce U)ᶜ.cliqueNum)
    (hH : H.IsPerfect) (hncol : ¬ Hᶜ.Colorable H.indepNum)
    {K : Finset W} (hK : H.IsClique (K : Set W)) (hKne : K.Nonempty) :
    ∃ I : Finset W, H.IsNIndepSet H.indepNum I ∧ Disjoint I K := by
  classical
  let U : Set W := (K : Set W)ᶜ
  have hcardU : Fintype.card U < Fintype.card W := by
    obtain ⟨k₀, hk₀⟩ := hKne
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (by simpa [U] using hk₀)
  have hU_eq := hih U hcardU (hH.induce U)
  let β := (H.induce U).indepNum
  have hU_col : (Hᶜ.induce U).Colorable β := by
    rw [induce_compl, ← chromaticNumber_le_iff_colorable, hU_eq, cliqueNum_compl]
  have hβα : H.indepNum ≤ β := by
    by_contra hlt
    have hK_col : (Hᶜ.induce (K : Set W)).Colorable 1 := by
      rw [colorable_one_iff]
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, compl_adj, bot_adj, iff_false, not_and, not_not]
      intro huv
      exact hK hu hv huv
    have hbig : Hᶜ.Colorable (β + 1) :=
      colorable_add_of_union_eq_univ (Set.compl_union_self (K : Set W)) hU_col hK_col
    exact hncol (hbig.mono (by omega))
  obtain ⟨I₀, hI₀⟩ := (H.induce U).exists_isNIndepSet_indepNum
  let I₁ : Finset W := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI₁_ind : H.IsIndepSet (I₁ : Set W) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne_ab
    exact hI₀.isIndepSet ha hb (Subtype.coe_ne_coe.mp hne_ab)
  have hI₁_card : H.indepNum ≤ I₁.card := by
    rw [Finset.card_map, hI₀.card_eq]
    exact hβα
  obtain ⟨I, hII₁, hI_card⟩ := Finset.exists_subset_card_eq hI₁_card
  refine ⟨I, ⟨hI₁_ind.mono (Finset.coe_subset.mpr hII₁), hI_card⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro v hvI hvK
  have hvI₁ := hII₁ hvI
  rw [Finset.mem_map] at hvI₁
  obtain ⟨⟨w, hw⟩, _, rfl⟩ := hvI₁
  exact hw hvK

private lemma cliqueNum_compl_weightReplication_compl_le_of_sum_le {W : Type*}
    {H : SimpleGraph W} {w : W → ℕ} {m : ℕ}
    (hsum : ∀ K : Finset W, H.IsClique (K : Set W) → K.Nonempty → ∑ v ∈ K, w v ≤ m) :
    (((weightReplication Hᶜ) w)ᶜ).cliqueNum ≤ m := by
  classical
  obtain ⟨C, hC⟩ := (((weightReplication Hᶜ) w)ᶜ).exists_isNClique_cliqueNum
  let K : Finset W := C.image Sigma.fst
  by_cases hKne : K.Nonempty
  · have hK : H.IsClique (K : Set W) := by
      intro u hu v hv huv
      simp only [K, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨p, hp, rfl⟩ := hu
      obtain ⟨q, hq, rfl⟩ := hv
      have hpq : p ≠ q := fun h ↦ huv (congrArg Sigma.fst h)
      have hadj' := hC.isClique hp hq hpq
      rw [compl_weightReplication_compl_eq_cliqueReplication, cliqueReplication_adj] at hadj'
      rcases hadj' with ⟨heq, _⟩ | hadj
      · exact False.elim (huv heq)
      · exact hadj
    have hsub : C ⊆ K.sigma fun v ↦ (Finset.univ : Finset (Fin (w v))) := fun p hp ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hp, Finset.mem_univ _⟩
    have hcard_C : C.card ≤ ∑ v ∈ K, w v := by
      calc
        C.card ≤ (K.sigma fun v ↦ (Finset.univ : Finset (Fin (w v)))).card :=
          Finset.card_le_card hsub
        _ = ∑ v ∈ K, w v := by simp [Finset.card_sigma]
    rw [← hC.card_eq]
    exact hcard_C.trans (hsum K hK hKne)
  · rw [Finset.not_nonempty_iff_eq_empty] at hKne
    have hC0 : C = ∅ := Finset.image_eq_empty.mp hKne
    rw [← hC.card_eq, hC0, Finset.card_empty]
    exact Nat.zero_le _

private lemma compl_chromaticNumber_eq_cliqueNum_of_isPerfect :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsPerfect → Hᶜ.chromaticNumber = Hᶜ.cliqueNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro W _ H hcard hH
    by_cases hempty : IsEmpty W
    · rw [chromaticNumber_eq_zero_of_isEmpty, Hᶜ.cliqueNum_of_isEmpty, Nat.cast_zero]
    · have hne : Nonempty W := not_isEmpty_iff.mp hempty
      let α := H.indepNum
      have hα_pos : 0 < α := by
        dsimp only [α]
        rw [← cliqueNum_compl]
        exact Nat.pos_of_ne_zero Hᶜ.cliqueNum_ne_zero_of_finite
      suffices hcol : Hᶜ.Colorable α by
        exact le_antisymm
          (hcol.chromaticNumber_le.trans (by rw [cliqueNum_compl]))
          Hᶜ.cliqueNum_le_chromaticNumber
      by_contra hncol
      have hClaim : ∀ K : Finset W, H.IsClique (K : Set W) → K.Nonempty →
          ∃ I : Finset W, H.IsNIndepSet α I ∧ Disjoint I K := fun K hK hKne ↦
        exists_isNIndepSet_disjoint_of_not_colorable
          (fun U _ hcardU hU ↦ ih (Fintype.card U) (hcard ▸ hcardU) (H.induce U) rfl hU)
          hH hncol hK hKne
      let M : Finset (Finset W) := Finset.univ.filter fun I : Finset W ↦ H.IsNIndepSet α I
      obtain ⟨I₀, hI₀⟩ := H.exists_isNIndepSet_indepNum
      have hM_pos : 1 ≤ M.card :=
        Finset.card_pos.mpr ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀⟩⟩
      let w : W → ℕ := fun v ↦ (M.filter fun I ↦ v ∈ I).card
      let Hw := ((weightReplication Hᶜ) w)ᶜ
      have hsize := IsPerfect.satisfiesLovaszSizeProduct
        (IsPerfect.compl_weightReplication_compl hH w) Set.univ (Set.toFinite Set.univ)
      rw [Nat.card_congr (induceUnivIso Hw).toEquiv, Nat.card_eq_fintype_card,
        indepNum_congr (induceUnivIso Hw), cliqueNum_congr (induceUnivIso Hw)] at hsize
      have hcard_Hw : Fintype.card ((v : W) × Fin (w v)) = M.card * α := by
        rw [Fintype.card_sigma]
        simp_rw [Fintype.card_fin, w, Finset.card_filter]
        rw [Finset.sum_comm]
        have hI_card : ∀ I ∈ M, ∑ v : W, (if v ∈ I then 1 else 0) = α := fun I hI ↦ by
          have hIn := (Finset.mem_filter.mp hI).2
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hIn.card_eq]
        rw [Finset.sum_congr rfl hI_card, Finset.sum_const, smul_eq_mul]
      have hsum_le : ∀ K : Finset W, H.IsClique (K : Set W) → K.Nonempty →
          ∑ v ∈ K, w v ≤ M.card - 1 := fun K hK hKne ↦ by
        obtain ⟨I₁, hI₁, hdisj⟩ := hClaim K hK hKne
        have hI₁M : I₁ ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₁⟩
        have hsum_w : ∑ v ∈ K, w v = ∑ I ∈ M, (K ∩ I).card := by
          simp_rw [w, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
        have hsplit := Finset.add_sum_erase M (fun I ↦ (K ∩ I).card) hI₁M
        have hzero : (K ∩ I₁).card = 0 := by
          rw [Finset.card_eq_zero, Finset.inter_comm]
          exact Finset.disjoint_iff_inter_eq_empty.mp hdisj
        have hle_one : ∀ I ∈ M.erase I₁, (K ∩ I).card ≤ 1 := fun I hI ↦ by
          have hIn := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hI)).2
          refine Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hab ↦ ?_
          rw [Finset.mem_inter] at ha hb
          exact hIn.isIndepSet ha.2 hb.2 hab (hK ha.1 hb.1 hab)
        rw [hsum_w, ← hsplit, hzero, zero_add]
        calc
          ∑ I ∈ M.erase I₁, (K ∩ I).card ≤ ∑ _I ∈ M.erase I₁, 1 := Finset.sum_le_sum hle_one
          _ = (M.erase I₁).card := by simp
          _ = M.card - 1 := Finset.card_erase_of_mem hI₁M
      have hind_Hw : Hw.indepNum ≤ α := by
        simpa [Hw, compl_weightReplication_compl_eq_cliqueReplication] using
          H.cliqueReplication_indepNum_le w
      have hcl_Hw : Hw.cliqueNum ≤ M.card - 1 :=
        cliqueNum_compl_weightReplication_compl_le_of_sum_le hsum_le
      have hmul : M.card * α ≤ α * (M.card - 1) := by
        rw [hcard_Hw] at hsize
        exact hsize.trans (Nat.mul_le_mul hind_Hw hcl_Hw)
      have hcontra : M.card ≤ M.card - 1 := by
        rw [Nat.mul_comm] at hmul
        exact Nat.le_of_mul_le_mul_left hmul hα_pos
      omega

/-- **Lovász's Weak Perfect Graph Theorem (under standard Lean axioms)**: the complement `Gᶜ`
of any Berge-perfect simple graph `G` on an arbitrary (possibly infinite) vertex type `V` is
Berge-perfect. -/
theorem weakPerfectGraphTheorem {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) :
    Gᶜ.IsPerfect := by
  intro S hS
  have : Finite S := hS.to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  rw [induce_compl]
  exact compl_chromaticNumber_eq_cliqueNum_of_isPerfect (Fintype.card S) (G.induce S) rfl
    (hG.induce S)

/-- **Lovász's Weak Perfect Graph Theorem (biconditional, under standard Lean axioms)**: on an
arbitrary vertex type `V`, `Gᶜ` is Berge-perfect if and only if `G` is Berge-perfect. -/
theorem isPerfect_compl_iff_weak {V : Type*} {G : SimpleGraph V} :
    Gᶜ.IsPerfect ↔ G.IsPerfect :=
  ⟨fun h ↦ compl_compl G ▸ weakPerfectGraphTheorem h, weakPerfectGraphTheorem⟩

end WeakPerfectGraphTheorem

section AlphaThetaDuality

/-- For every finite Berge-perfect simple graph `G`, its independence number equals its clique cover
number (`(G.indepNum : ℕ∞) = cliqueCoverNumber G`). -/
theorem IsPerfect.indepNum_eq_cliqueCoverNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : (G.indepNum : ℕ∞) = cliqueCoverNumber G := by
  rw [cliqueCoverNumber_def, ← cliqueNum_compl]
  exact (chromaticNumber_eq_cliqueNum_of_isPerfect (weakPerfectGraphTheorem hG)).symm

/-- Natural-number form of `α(G) = θ(G)` for finite Berge-perfect simple graphs:
`G.indepNum = (cliqueCoverNumber G).toNat`. -/
theorem IsPerfect.indepNum_eq_toNat_cliqueCoverNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.indepNum = (cliqueCoverNumber G).toNat := by
  rw [← IsPerfect.indepNum_eq_cliqueCoverNumber hG, ENat.toNat_natCast]

/-- Every finite Berge-perfect simple graph `G` admits a partition of its vertex set into
`G.indepNum` cliques of `G`. -/
theorem IsPerfect.exists_isCliquePartition_indepNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : ∃ P : Fin G.indepNum → Set V, (IsCliquePartition G) P := by
  rw [← colorable_compl_iff_exists_isCliquePartition, ← isCliqueCoverable_iff,
    ← cliqueCoverNumber_le_iff_isCliqueCoverable, ← IsPerfect.indepNum_eq_cliqueCoverNumber hG]

end AlphaThetaDuality

section Witnesses

/-- Positive witness: the complement `(⊤ : SimpleGraph V)ᶜ` of any complete graph is
Berge-perfect (under standard Lean axioms). -/
theorem weakPerfectGraphTheorem_top {V : Type*} : (⊤ : SimpleGraph V)ᶜ.IsPerfect :=
  weakPerfectGraphTheorem isChordal_top.isPerfect

/-- Positive witness: the complement `(⊥ : SimpleGraph V)ᶜ` of any edgeless graph is
Berge-perfect (under standard Lean axioms). -/
theorem weakPerfectGraphTheorem_bot {V : Type*} : (⊥ : SimpleGraph V)ᶜ.IsPerfect :=
  weakPerfectGraphTheorem isChordal_bot.isPerfect

/-- Positive witness: the complement `Gᶜ` of any chordal simple graph `G` on an arbitrary vertex
type `V` is Berge-perfect (under standard Lean axioms). -/
theorem isPerfect_compl_of_isChordal {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) :
    Gᶜ.IsPerfect :=
  weakPerfectGraphTheorem hG.isPerfect

/-- Concrete finite nontrivial non-complete witness: the complement `diamondGraphᶜ` is
Berge-perfect (under standard Lean axioms). -/
theorem isPerfect_compl_diamondGraph : diamondGraphᶜ.IsPerfect :=
  isPerfect_compl_of_isChordal isChordal_diamondGraph

/-- Concrete finite non-chordal witness: the complement `(cycleGraph 4)ᶜ` (`≅ 2K₂`) is
Berge-perfect (under standard Lean axioms). -/
theorem isPerfect_compl_cycleGraph_four : (cycleGraph 4)ᶜ.IsPerfect :=
  weakPerfectGraphTheorem isPerfect_cycleGraph_four

/-- Negative witness: `(cycleGraph 5)ᶜ` is not Berge-perfect (confirming `IsPerfect` cannot be
dropped from `weakPerfectGraphTheorem`, under standard Lean axioms). -/
theorem not_isPerfect_compl_cycleGraph_five : ¬ (cycleGraph 5)ᶜ.IsPerfect :=
  isPerfect_compl_iff_weak.not.mpr not_isPerfect_cycleGraph_five

end Witnesses

end PaperLib.SimpleGraph
