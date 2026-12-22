module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.ShrinkGluing

/-!
# Relative Admissibility in $3$-Connected Planar Circuits

This module establishes the relative admissibility theorem needed to find an
$\mathcal{R}_2$-admissible vertex inside the last ear of a minimally $M$-connected graph
(Jackson–Jordán, JCTB 2005, Section 4).

Given a $3$-connected planar circuit `G` (`5 ≤ |V|`) and a critical vertex subset `W`
with `2 ≤ |Wᶜ|`, there does not always exist a circuit-admissible vertex in `Wᶜ`; however,
there always exists a vertex `v ∈ Wᶜ` of degree `3` with non-adjacent neighbors `x, y`
that is **relatively admissible** with respect to `W` (`SimpleGraph.IsRelAdmAt G W v x y`):
every critical subset `Q` avoiding `v` and containing `x, y` satisfies `Q ∪ W = {v}ᶜ` and
`2 ≤ |Q ∩ W|`. Choosing a minimal such `Q` yields a planar circuit `(G + xy)[Q]` that glues
directly onto `W` when lifting to a $1$-reduction of the ambient minimally $M$-connected graph.

## Main Definitions & Results

- `SimpleGraph.IsRelAdmAt`: relative admissibility of a degree-$3$ vertex `v ∈ Wᶜ` with pair `x, y`.
- `SimpleGraph.IsCircuitAdmAt.isRelAdmAt`: every circuit-admissible vertex in `Wᶜ` is relatively
  admissible with respect to any critical `W`.
- `SimpleGraph.exists_isRelAdm_in_compl`: every critical subset `W` of a $3$-connected planar
  circuit with `2 ≤ |Wᶜ|` admits a relatively admissible triple `(v, x, y)` with `v ∈ Wᶜ`.
- `SimpleGraph.exists_min_critical_circuit_of_oneReduce`: for any critical `W` and relatively
  admissible `(v, x, y)`, there is a subset `Q ⊆ {v}ᶜ` containing `x, y` such that
  `(G + xy)[Q]` is a planar circuit, `Q ∪ W = {v}ᶜ`, and `2 ≤ (Q ∩ W).card`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- A degree-$3$ vertex `v ∈ Wᶜ` with distinct non-adjacent neighbors `x, y` is **relatively
admissible** with respect to `W` if every critical subset `Q` avoiding `v` and containing `x, y`
covers `{v}ᶜ \ W` (i.e., `Q ∪ W = {v}ᶜ`) and overlaps `W` in at least `2` vertices. -/
def IsRelAdmAt [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (v x y : V) : Prop :=
  v ∈ Wᶜ ∧ Nat.card (G.neighborSet v) = 3 ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
    ∀ Q : Finset V, G.IsCritical Q → v ∉ Q → x ∈ Q → y ∈ Q →
      Q ∪ W = ({v} : Finset V)ᶜ ∧ 2 ≤ (Q ∩ W).card

/-- Expansion lemma for `SimpleGraph.IsRelAdmAt`. -/
@[simp] theorem isRelAdmAt_iff [DecidableEq V] {G : SimpleGraph V} {W : Finset V} {v x y : V} :
    G.IsRelAdmAt W v x y ↔
      v ∈ Wᶜ ∧ Nat.card (G.neighborSet v) = 3 ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ Q : Finset V, G.IsCritical Q → v ∉ Q → x ∈ Q → y ∈ Q →
          Q ∪ W = ({v} : Finset V)ᶜ ∧ 2 ≤ (Q ∩ W).card :=
  Iff.rfl

private lemma two_le_card_nbrs_in_critical [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {Q : Finset V} (hQ : G.IsCritical Q) (hQ3 : 3 ≤ Q.card)
    {u : V} (hu : u ∈ Q) :
    2 ≤ (G.neighborFinset u ∩ Q).card := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hQ' := (isCritical_iff_edgeFinsetOn G Q).mp hQ
  have hQer_ne : Q.erase u ≠ Finset.univ := fun h ↦ by
    have := h ▸ Finset.mem_univ u
    exact (Finset.notMem_erase u Q) this
  have hQer_card : (Q.erase u).card = Q.card - 1 := Finset.card_erase_of_mem hu
  have hQer_le := hG'.2.2 (Q.erase u) hQer_ne (by omega)
  have hdisj : Disjoint ({u} : Finset V) (Q.erase u) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u Q)
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  have hsing : (G.edgeFinsetOn {u}).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
      rw [Finset.mem_singleton] at ha hb
      exact hab.ne (ha.trans hb.symm)
  have hcross : (G.crossEdgeFinset {u} (Q.erase u)).card = (G.neighborFinset u ∩ Q).card := by
    have heq : G.neighborFinset u ∩ Q = G.neighborFinset u ∩ Q.erase u := by
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.ne.symm, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]
    exact G.card_crossEdgeFinset_singleton (Finset.notMem_erase u Q)
  rw [Finset.singleton_union, Finset.insert_erase hu, hsing, zero_add, hcross] at hcnt
  omega

private lemma isCritical_erase_of_deg_two [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset V} (hQ : G.IsCritical Q) (hQ3 : 3 ≤ Q.card) {u : V} (hu : u ∈ Q)
    (hdeg2 : (G.neighborFinset u ∩ Q).card = 2) :
    G.IsCritical (Q.erase u) := by
  have hQ' := (isCritical_iff_edgeFinsetOn G Q).mp hQ
  have hQer_ne : Q.erase u ≠ Finset.univ := fun h ↦ by
    have := h ▸ Finset.mem_univ u
    exact (Finset.notMem_erase u Q) this
  have hQer_card : (Q.erase u).card = Q.card - 1 := Finset.card_erase_of_mem hu
  have hdisj : Disjoint ({u} : Finset V) (Q.erase u) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u Q)
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  have hsing : (G.edgeFinsetOn {u}).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
      rw [Finset.mem_singleton] at ha hb
      exact hab.ne (ha.trans hb.symm)
  have hcross : (G.crossEdgeFinset {u} (Q.erase u)).card = (G.neighborFinset u ∩ Q).card := by
    have heq : G.neighborFinset u ∩ Q = G.neighborFinset u ∩ Q.erase u := by
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.ne.symm, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]
    exact G.card_crossEdgeFinset_singleton (Finset.notMem_erase u Q)
  rw [Finset.singleton_union, Finset.insert_erase hu, hsing, zero_add, hcross] at hcnt
  exact (isCritical_iff_edgeFinsetOn G (Q.erase u)).mpr ⟨hQer_ne, by omega, by omega⟩

/-- Every circuit-admissible triple `(v, x, y)` with `v ∈ Wᶜ` is relatively admissible with
respect to any critical subset `W`. -/
theorem IsCircuitAdmAt.isRelAdmAt [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) {W : Finset V} (hW : G.IsCritical W)
    {v x y : V} (hv : v ∈ Wᶜ) (hadm : G.IsCircuitAdmAt v x y) :
    G.IsRelAdmAt W v x y := by
  classical
  have hdeg : G.degree v = 3 := (G.natCard_neighborSet_eq_degree v).symm.trans hadm.1
  have hno := (hG.isCircuitAdmAt_iff_no_critical hdeg hadm.2.1 hadm.2.2.1
    hadm.2.2.2.1 hadm.2.2.2.2.1).mp hadm
  refine ⟨hv, hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2.1,
    fun Q hQ hvQ hxQ hyQ ↦ ?_⟩
  have hQeq : Q = ({v} : Finset V)ᶜ := by
    by_contra hne
    exact hno Q hQ hvQ hne ⟨hxQ, hyQ⟩
  have hW_sub : W ⊆ ({v} : Finset V)ᶜ := fun u hu ↦ by
    rw [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact (Finset.mem_compl.mp hv) hu
  have hW2 : 2 ≤ W.card := ((isCritical_iff_edgeFinsetOn G W).mp hW).2.1
  rw [hQeq, Finset.union_eq_left.mpr hW_sub, Finset.inter_eq_right.mpr hW_sub]
  exact ⟨rfl, hW2⟩

/-- Cyclic rotation of a `ThreeWayFlower` sending `(x₁, x₂, x₃) ↦ (x₂, x₃, x₁)`. -/
private def ThreeWayFlower.rotate [DecidableEq V] {G : SimpleGraph V} {v x₁ x₂ x₃ : V}
    (F : ThreeWayFlower G v x₁ x₂ x₃) : ThreeWayFlower G v x₂ x₃ x₁ where
  T := F.T
  A₁ := F.A₂
  A₂ := F.A₃
  A₃ := F.A₁
  union_eq := by
    rw [← F.union_eq]; ext u; simp only [Finset.mem_union]; tauto
  disj_T_A₁ := F.disj_T_A₂
  disj_T_A₂ := F.disj_T_A₃
  disj_T_A₃ := F.disj_T_A₁
  disj_A₁_A₂ := F.disj_A₂_A₃
  disj_A₂_A₃ := F.disj_A₃_A₁
  disj_A₃_A₁ := F.disj_A₁_A₂
  x₁_mem := F.x₂_mem
  x₂_mem := F.x₃_mem
  x₃_mem := F.x₁_mem
  T_crit := F.T_crit
  TA₁_crit := F.TA₂_crit
  TA₂_crit := F.TA₃_crit
  TA₃_crit := F.TA₁_crit
  X₁_crit := by
    have heq : F.T ∪ F.A₃ ∪ F.A₁ = F.T ∪ F.A₃ ∪ F.A₁ := rfl
    exact F.X₂_crit
  X₂_crit := F.X₃_crit
  X₃_crit := F.X₁_crit
  no_edge_12 := F.no_edge_23
  no_edge_23 := F.no_edge_31
  no_edge_31 := F.no_edge_12

private lemma petal_compl_eq_A1 [DecidableEq V] {G : SimpleGraph V} {v x₁ x₂ x₃ : V}
    (F : ThreeWayFlower G v x₁ x₂ x₃) :
    (insert v (F.T ∪ F.A₂ ∪ F.A₃))ᶜ = F.A₁ := by
  ext u
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_union, not_or]
  constructor
  · rintro ⟨huv, ⟨⟨huT, hu2⟩, hu3⟩⟩
    have hu_c : u ∈ ({v} : Finset V)ᶜ := by
      rw [Finset.mem_compl, Finset.mem_singleton]; exact huv
    rw [← F.union_eq] at hu_c
    simp only [Finset.mem_union] at hu_c
    rcases hu_c with ((hT | h1) | h2) | h3
    · exact (huT hT).elim
    · exact h1
    · exact (hu2 h2).elim
    · exact (hu3 h3).elim
  · intro hu1
    have hv1 : u ≠ v := by
      have hu_c : u ∈ ({v} : Finset V)ᶜ := by
        rw [← F.union_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hu1))
      exact Finset.mem_singleton.not.mp (Finset.mem_compl.mp hu_c)
    exact ⟨hv1, ⟨⟨Finset.disjoint_right.mp F.disj_T_A₁ hu1,
      Finset.disjoint_left.mp F.disj_A₁_A₂ hu1⟩,
      Finset.disjoint_right.mp F.disj_A₃_A₁ hu1⟩⟩

private lemma minPetal_subset_of_isCritical {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) {v x₁ x₂ x₃ : V} {Z Q : Finset V}
    (hZ : IsMinPetal G v x₁ x₂ x₃ Z) (hQ : G.IsCritical Q) (hvQ : v ∉ Q)
    (hx2 : x₂ ∈ Q) (hx3 : x₃ ∈ Q) (h23 : x₂ ≠ x₃) :
    Z ⊆ Q := by
  classical
  have hinter : 2 ≤ (Q ∩ Z).card := by
    have hsub : ({x₂, x₃} : Finset V) ⊆ Q ∩ Z := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx2, hZ.2.2.1⟩
      · exact Finset.mem_inter.mpr ⟨hx3, hZ.2.2.2.1⟩
    calc 2 = ({x₂, x₃} : Finset V).card := (Finset.card_pair h23).symm
      _ ≤ (Q ∩ Z).card := Finset.card_le_card hsub
  have hunion : Q ∪ Z ≠ Finset.univ := fun h ↦ by
    have hvU : v ∈ Q ∪ Z := h ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hvU with h1 | h2
    · exact hvQ h1
    · exact hZ.2.1 h2
  have hcrit := (hQ.union_and_inter hG hZ.1 hinter hunion).2.1
  have heq := hZ.2.2.2.2.2 (Q ∩ Z) hcrit Finset.inter_subset_right
    (Finset.mem_inter.mpr ⟨hx2, hZ.2.2.1⟩) (Finset.mem_inter.mpr ⟨hx3, hZ.2.2.2.1⟩)
  exact heq ▸ Finset.inter_subset_left

private lemma isRelAdmAt_of_petal_subset [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {W : Finset V} {v x₁ x₂ x₃ : V}
    (hv : v ∈ Wᶜ) (hdeg : G.degree v = 3) (h23 : x₂ ≠ x₃)
    (hnbrs : G.neighborFinset v = {x₁, x₂, x₃})
    (F : ThreeWayFlower G v x₁ x₂ x₃)
    (hZ1 : IsMinPetal G v x₁ x₂ x₃ (F.T ∪ F.A₂ ∪ F.A₃))
    (hA1_sub : F.A₁ ⊆ W)
    (hW2 : (W ∩ F.A₂).Nonempty) (hW3 : (W ∩ F.A₃).Nonempty) :
    G.IsRelAdmAt W v x₂ x₃ := by
  have hvx2 : G.Adj v x₂ := (G.mem_neighborFinset v x₂).mp (hnbrs.symm ▸ by simp)
  have hvx3 : G.Adj v x₃ := (G.mem_neighborFinset v x₃).mp (hnbrs.symm ▸ by simp)
  have hnot23 : ¬ G.Adj x₂ x₃ := F.no_edge_23 x₂ F.x₂_mem x₃ F.x₃_mem
  have hnc : Nat.card (G.neighborSet v) = 3 := (G.natCard_neighborSet_eq_degree v).trans hdeg
  refine ⟨hv, hnc, hvx2, hvx3, h23, hnot23, fun Q hQ hvQ hx2Q hx3Q ↦ ?_⟩
  let Z₁ := F.T ∪ F.A₂ ∪ F.A₃
  have hZ1_sub : Z₁ ⊆ Q := minPetal_subset_of_isCritical hG hZ1 hQ hvQ hx2Q hx3Q h23
  have hcompl := petal_compl_eq_A1 F
  have hQW : Q ∪ W = ({v} : Finset V)ᶜ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro (huQ | huW) rfl
      · exact hvQ huQ
      · exact (Finset.mem_compl.mp hv) huW
    · intro huv
      by_cases huZ : u ∈ Z₁
      · exact Or.inl (hZ1_sub huZ)
      · have huA1 : u ∈ F.A₁ := by
          rw [← hcompl, Finset.mem_compl, Finset.mem_insert]
          push Not; exact ⟨huv, huZ⟩
        exact Or.inr (hA1_sub huA1)
  obtain ⟨a₂, ha₂⟩ := hW2
  obtain ⟨a₃, ha₃⟩ := hW3
  obtain ⟨ha₂W, ha₂A⟩ := Finset.mem_inter.mp ha₂
  obtain ⟨ha₃W, ha₃A⟩ := Finset.mem_inter.mp ha₃
  have hne23 : a₂ ≠ a₃ := fun h ↦ Finset.disjoint_left.mp F.disj_A₂_A₃ ha₂A (h ▸ ha₃A)
  have hsub2 : ({a₂, a₃} : Finset V) ⊆ Q ∩ W := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hZ1_sub (Finset.mem_union_left _ (Finset.mem_union_right _ ha₂A)),
        ha₂W⟩
    · exact Finset.mem_inter.mpr ⟨hZ1_sub (Finset.mem_union_right _ ha₃A), ha₃W⟩
  refine ⟨hQW, ?_⟩
  calc 2 = ({a₂, a₃} : Finset V).card := (Finset.card_pair hne23).symm
    _ ≤ (Q ∩ W).card := Finset.card_le_card hsub2

private lemma exists_isRelAdm_of_threeWayFlower [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    (h5 : 5 ≤ Fintype.card V) {W : Finset V} (hW : G.IsCritical W) :
    ∀ m : ℕ, ∀ {w y₁ y₂ y₃ : V} (F : ThreeWayFlower G w y₁ y₂ y₃),
      w ∈ Wᶜ → G.degree w = 3 → y₁ ≠ y₂ → y₂ ≠ y₃ → y₃ ≠ y₁ →
      G.neighborFinset w = {y₁, y₂, y₃} →
      IsMinPetal G w y₁ y₂ y₃ (F.T ∪ F.A₂ ∪ F.A₃) →
      IsMinPetal G w y₂ y₃ y₁ (F.T ∪ F.A₃ ∪ F.A₁) →
      IsMinPetal G w y₃ y₁ y₂ (F.T ∪ F.A₁ ∪ F.A₂) →
      (W ∩ F.A₁).Nonempty → (W ∩ F.A₂).Nonempty → (W ∩ F.A₃).Nonempty →
      ¬ F.A₁ ⊆ W → ¬ F.A₂ ⊆ W → ¬ F.A₃ ⊆ W →
      (F.A₁ \ W).card = m →
      ∃ v x y : V, G.IsRelAdmAt W v x y := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w y₁ y₂ y₃ F hwW hdegw h12 h23 h31 hnbrw hZ1 hZ2 hZ3
      hW1 hW2 hW3 hnot1 hnot2 hnot3 hm
    let Z₁ := F.T ∪ F.A₂ ∪ F.A₃
    have hcompl1 : (insert w Z₁)ᶜ = F.A₁ := petal_compl_eq_A1 F
    -- Step 1: W ∪ Z₁ is critical
    have hWZ1_inter : 2 ≤ (W ∩ Z₁).card := by
      obtain ⟨a₂, ha₂⟩ := hW2; obtain ⟨a₃, ha₃⟩ := hW3
      obtain ⟨ha₂W, ha₂A⟩ := Finset.mem_inter.mp ha₂
      obtain ⟨ha₃W, ha₃A⟩ := Finset.mem_inter.mp ha₃
      have hne : a₂ ≠ a₃ := fun h ↦ Finset.disjoint_left.mp F.disj_A₂_A₃ ha₂A (h ▸ ha₃A)
      have hsub : ({a₂, a₃} : Finset V) ⊆ W ∩ Z₁ := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨ha₂W, Finset.mem_union_left _ (Finset.mem_union_right _ ha₂A)⟩
        · exact Finset.mem_inter.mpr ⟨ha₃W, Finset.mem_union_right _ ha₃A⟩
      calc 2 = ({a₂, a₃} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (W ∩ Z₁).card := Finset.card_le_card hsub
    have hw_not_WZ1 : w ∉ W ∪ Z₁ := by
      rw [Finset.mem_union]; push Not; exact ⟨Finset.mem_compl.mp hwW, hZ1.2.1⟩
    have hWZ1_neU : W ∪ Z₁ ≠ Finset.univ := fun h ↦ hw_not_WZ1 (h ▸ Finset.mem_univ w)
    have hWZ1_crit : G.IsCritical (W ∪ Z₁) :=
      (hW.union_and_inter hG hZ1.1 hWZ1_inter hWZ1_neU).1
    -- Step 2: y₁ ∉ W (else G.neighborFinset w ⊆ W ∪ Z₁ forces F.A₁ ⊆ W)
    have hy1_notW : y₁ ∉ W := by
      intro hy1W
      have hsub_nbr : G.neighborFinset w ⊆ W ∪ Z₁ := by
        rw [hnbrw]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Finset.mem_union_left _ hy1W
        · exact Finset.mem_union_right _ hZ1.2.2.1
        · exact Finset.mem_union_right _ hZ1.2.2.2.1
      have heq_compl : W ∪ Z₁ = ({w} : Finset V)ᶜ := by
        by_contra hne
        exact hG.not_isCritical_of_nbrs_subset hWZ1_crit hw_not_WZ1 hne hsub_nbr
      apply hnot1
      intro u huA1
      have hu_c : u ∈ ({w} : Finset V)ᶜ := by
        rw [← F.union_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ huA1))
      rw [← heq_compl] at hu_c
      rcases Finset.mem_union.mp hu_c with huW | huZ
      · exact huW
      · have hu_not : u ∉ insert w Z₁ := by
          rw [← Finset.mem_compl, hcompl1]; exact huA1
        exact (hu_not (Finset.mem_insert_of_mem huZ)).elim
    -- Step 3: W'' := insert w (W ∪ Z₁) is critical with (W'')ᶜ = F.A₁ \ W
    let W'' := insert w (W ∪ Z₁)
    have hW''_compl : W''ᶜ = F.A₁ \ W := by
      ext u
      simp only [W'', Finset.mem_compl, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
        not_or]
      constructor
      · rintro ⟨huw, huW, huZ⟩
        have huA1 : u ∈ F.A₁ := by
          rw [← hcompl1, Finset.mem_compl, Finset.mem_insert]; push Not; exact ⟨huw, huZ⟩
        exact ⟨huA1, huW⟩
      · rintro ⟨huA1, huW⟩
        have hnot : u ∉ insert w Z₁ := by
          rw [← Finset.mem_compl, hcompl1]; exact huA1
        rw [Finset.mem_insert] at hnot; push Not at hnot
        exact ⟨hnot.1, huW, hnot.2⟩
    have hy1_mem_diff : y₁ ∈ F.A₁ \ W := Finset.mem_sdiff.mpr ⟨F.x₁_mem, hy1_notW⟩
    have hW''_neU : W'' ≠ Finset.univ := fun h ↦ by
      have hy1_c : y₁ ∈ W''ᶜ := hW''_compl.symm ▸ hy1_mem_diff
      exact (Finset.mem_compl.mp hy1_c) (h ▸ Finset.mem_univ y₁)
    have hdegw_WZ1 : (G.neighborFinset w ∩ (W ∪ Z₁)).card = 2 := by
      have heq : G.neighborFinset w ∩ (W ∪ Z₁) = {y₂, y₃} := by
        ext u
        simp only [Finset.mem_inter, hnbrw, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union]
        constructor
        · rintro ⟨rfl | rfl | rfl, huW | huZ⟩
          · exact (hy1_notW huW).elim
          · exact (hZ1.2.2.2.2.1 huZ).elim
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), Or.inr hZ1.2.2.1⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inr hZ1.2.2.2.1⟩
      rw [heq, Finset.card_pair h23]
    have hW''_crit : G.IsCritical W'' :=
      hWZ1_crit.insert_degThree hw_not_WZ1 hdegw_WZ1 hW''_neU
    have hm1 : 1 ≤ m := by
      rw [← hm]; exact Finset.card_pos.mpr ⟨y₁, hy1_mem_diff⟩
    by_cases hm2 : 2 ≤ m
    · -- Inductive step: 2 ≤ (W'')ᶜ.card
      have hcnt := hW''_crit.compl_counting hG (by rw [hW''_compl, hm]; exact hm2)
      have hpos3 : 0 < (W''ᶜ.filter fun v ↦ G.degree v = 3).card := by omega
      obtain ⟨v, hv_filt⟩ := Finset.card_pos.mp hpos3
      obtain ⟨hv_c, hdegv⟩ := Finset.mem_filter.mp hv_filt
      have hv_diff : v ∈ F.A₁ \ W := hW''_compl ▸ hv_c
      have hv_notW : v ∈ Wᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv_diff).2
      by_cases hrel : ∃ x y : V, G.IsRelAdmAt W v x y
      · obtain ⟨x, y, hxy⟩ := hrel; exact ⟨v, x, y, hxy⟩
      · have hnotadm : ¬ G.IsCircuitAdm v := fun ⟨x, y, hadm⟩ ↦
          hrel ⟨x, y, hadm.isRelAdmAt hG hW hv_notW⟩
        obtain ⟨u₁, u₂, u₃, hu12, hu23, hu31, hnbrv⟩ :=
          exists_three_neighbors_of_degree_eq_three hdegv
        obtain ⟨F', hZ'1, hZ'2, hZ'3⟩ :=
          exists_minimal_threeWayFlower hG h3 h5 hdegv hnotadm hu12 hu23 hu31 hnbrv
        -- If any petal F'.A_r is disjoint from W, exists_isCircuitAdm_in_petal finishes!
        have hdisj_case : ∀ {a₁ a₂ a₃ : V} {Z' : Finset V} (F0 : ThreeWayFlower G v a₁ a₂ a₃),
            a₁ ≠ a₂ → a₂ ≠ a₃ → a₃ ≠ a₁ → G.neighborFinset v = {a₁, a₂, a₃} →
            IsMinPetal G v a₁ a₂ a₃ Z' → (insert v Z')ᶜ = F0.A₁ →
            Disjoint W F0.A₁ → ∃ u x y : V, G.IsRelAdmAt W u x y := by
          intro a₁ a₂ a₃ Z' F0 ha12 ha23 ha31 hnb0 hZ0 hcm0 hdj
          obtain ⟨u, hu_c, x, y, hadm⟩ := exists_isCircuitAdm_in_petal hG h3 h5
            (insert v Z')ᶜ.card hdegv ha12 ha23 ha31 hnb0 hZ0 rfl
          have huA : u ∈ F0.A₁ := hcm0 ▸ hu_c
          have hu_notW : u ∈ Wᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hdj huA)
          exact ⟨u, x, y, hadm.isRelAdmAt hG hW hu_notW⟩
        have hnbrv2 : G.neighborFinset v = {u₂, u₃, u₁} := by
          rw [hnbrv]; ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
            fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
        have hnbrv3 : G.neighborFinset v = {u₃, u₁, u₂} := by
          rw [hnbrv]; ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
            fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
        let F'2 := F'.rotate
        let F'3 := F'2.rotate
        by_cases hW'1 : (W ∩ F'.A₁).Nonempty
        · by_cases hW'2 : (W ∩ F'.A₂).Nonempty
          · by_cases hW'3 : (W ∩ F'.A₃).Nonempty
            · -- W meets all three petals of F'. None of F'.A_r can be ⊆ W (else v is IsRelAdmAt)!
              have hnot'1 : ¬ F'.A₁ ⊆ W := fun hsub ↦
                hrel ⟨u₂, u₃, isRelAdmAt_of_petal_subset hG hv_notW hdegv hu23 hnbrv F' hZ'1
                  hsub hW'2 hW'3⟩
              have hnot'2 : ¬ F'.A₂ ⊆ W := fun hsub ↦
                hrel ⟨u₃, u₁, isRelAdmAt_of_petal_subset hG hv_notW hdegv hu31 hnbrv2 F'2
                  hZ'2 hsub hW'3 hW'1⟩
              have hnot'3 : ¬ F'.A₃ ⊆ W := fun hsub ↦
                hrel ⟨u₁, u₂, isRelAdmAt_of_petal_subset hG hv_notW hdegv hu12 hnbrv3 F'3
                  hZ'3 hsub hW'1 hW'2⟩
              -- Shrink helper when w ∉ F0.A₁
              have hshrink : ∀ {a₁ a₂ a₃ : V} (F0 : ThreeWayFlower G v a₁ a₂ a₃),
                  a₁ ≠ a₂ → a₂ ≠ a₃ → a₃ ≠ a₁ → G.neighborFinset v = {a₁, a₂, a₃} →
                  IsMinPetal G v a₁ a₂ a₃ (F0.T ∪ F0.A₂ ∪ F0.A₃) →
                  IsMinPetal G v a₂ a₃ a₁ (F0.T ∪ F0.A₃ ∪ F0.A₁) →
                  IsMinPetal G v a₃ a₁ a₂ (F0.T ∪ F0.A₁ ∪ F0.A₂) →
                  (W ∩ F0.A₁).Nonempty → (W ∩ F0.A₂).Nonempty → (W ∩ F0.A₃).Nonempty →
                  ¬ F0.A₁ ⊆ W → ¬ F0.A₂ ⊆ W → ¬ F0.A₃ ⊆ W →
                  w ∉ F0.A₁ → ∃ u x y : V, G.IsRelAdmAt W u x y := by
                intro a₁ a₂ a₃ F0 ha12 ha23 ha31 hnb0 hM1 hM2 hM3
                  hM_W1 hM_W2 hM_W3 hMn1 hMn2 hMn3 hw_notA1
                let Z0 := F0.T ∪ F0.A₂ ∪ F0.A₃
                have hcm0 := petal_compl_eq_A1 F0
                have hwv : w ≠ v := fun h ↦ by
                  have : v ∈ W'' := h ▸ Finset.mem_insert_self w (W ∪ Z₁)
                  exact (Finset.mem_compl.mp hv_c) this
                have hw_Z0 : w ∈ Z0 := by
                  have hw_not_c : w ∉ (insert v Z0)ᶜ := by rw [hcm0]; exact hw_notA1
                  rw [Finset.mem_compl, not_not, Finset.mem_insert] at hw_not_c
                  exact hw_not_c.resolve_left hwv
                -- S := W'' ∩ Z0 is critical with 3 ≤ S.card and w ∈ S, y₁ ∉ S
                let S := W'' ∩ Z0
                have ⟨b₂, hb₂⟩ := hM_W2
                have ⟨b₃, hb₃⟩ := hM_W3
                obtain ⟨hb₂W, hb₂A⟩ := Finset.mem_inter.mp hb₂
                obtain ⟨hb₃W, hb₃A⟩ := Finset.mem_inter.mp hb₃
                have hb23 : b₂ ≠ b₃ :=
                  fun h ↦ Finset.disjoint_left.mp F0.disj_A₂_A₃ hb₂A (h ▸ hb₃A)
                have hwb2 : w ≠ b₂ := fun h ↦ (Finset.mem_compl.mp hwW) (h ▸ hb₂W)
                have hwb3 : w ≠ b₃ := fun h ↦ (Finset.mem_compl.mp hwW) (h ▸ hb₃W)
                have hw_S : w ∈ S := Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hw_Z0⟩
                have hb2_S : b₂ ∈ S := Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hb₂W),
                   Finset.mem_union_left _ (Finset.mem_union_right _ hb₂A)⟩
                have hb3_S : b₃ ∈ S := Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hb₃W),
                   Finset.mem_union_right _ hb₃A⟩
                have hS3 : 3 ≤ S.card := by
                  have hsub : ({w, b₂, b₃} : Finset V) ⊆ S := by
                    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl <;> assumption
                  have hc3 : ({w, b₂, b₃} : Finset V).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [hwb2, hwb3]), Finset.card_pair hb23]
                  exact hc3 ▸ Finset.card_le_card hsub
                have hW''Z0_neU : W'' ∪ Z0 ≠ Finset.univ := fun h ↦ by
                  have hvU : v ∈ W'' ∪ Z0 := h ▸ Finset.mem_univ v
                  rcases Finset.mem_union.mp hvU with h1 | h2
                  · exact (Finset.mem_compl.mp hv_c) h1
                  · exact hM1.2.1 h2
                have hS2 : 2 ≤ (W'' ∩ Z0).card := by change 2 ≤ S.card; omega
                have hS_crit : G.IsCritical S :=
                  (hW''_crit.union_and_inter hG hM1.1 hS2 hW''Z0_neU).2.1
                have hy1_notS : y₁ ∉ S := fun h ↦ by
                  have hy1_W'' := (Finset.mem_inter.mp h).1
                  have hy1_c : y₁ ∈ W''ᶜ := hW''_compl.symm ▸ hy1_mem_diff
                  exact (Finset.mem_compl.mp hy1_c) hy1_W''
                have hdegw_S_ge : 2 ≤ (G.neighborFinset w ∩ S).card :=
                  two_le_card_nbrs_in_critical hG hS_crit hS3 hw_S
                have hnbr_S_sub : G.neighborFinset w ∩ S ⊆ {y₂, y₃} := by
                  intro u hu
                  obtain ⟨hun, huS⟩ := Finset.mem_inter.mp hu
                  rw [hnbrw] at hun; simp only [Finset.mem_insert, Finset.mem_singleton] at hun ⊢
                  rcases hun with rfl | rfl | rfl
                  · exact (hy1_notS huS).elim
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                have hnbr_S_eq : G.neighborFinset w ∩ S = {y₂, y₃} :=
                  Finset.eq_of_subset_of_card_le hnbr_S_sub (by rw [Finset.card_pair h23]; omega)
                have hdegw_S : (G.neighborFinset w ∩ S).card = 2 := by
                  rw [hnbr_S_eq, Finset.card_pair h23]
                have hSer_crit : G.IsCritical (S.erase w) :=
                  isCritical_erase_of_deg_two hS_crit hS3 hw_S hdegw_S
                have hy2_Ser : y₂ ∈ S.erase w := by
                  have hy2S : y₂ ∈ S := (Finset.mem_inter.mp
                    (hnbr_S_eq.symm ▸ Finset.mem_insert_self y₂ {y₃})).2
                  have hwy2 : y₂ ≠ w := ((G.mem_neighborFinset w y₂).mp
                    (hnbrw.symm ▸ by simp)).ne.symm
                  exact Finset.mem_erase.mpr ⟨hwy2, hy2S⟩
                have hy3_Ser : y₃ ∈ S.erase w := by
                  have hy3S : y₃ ∈ S := (Finset.mem_inter.mp
                    (hnbr_S_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃))).2
                  have hwy3 : y₃ ≠ w := ((G.mem_neighborFinset w y₃).mp
                    (hnbrw.symm ▸ by simp)).ne.symm
                  exact Finset.mem_erase.mpr ⟨hwy3, hy3S⟩
                have hZ1_sub_Ser : Z₁ ⊆ S.erase w :=
                  minPetal_subset_of_isCritical hG hZ1 hSer_crit (Finset.notMem_erase w S)
                    hy2_Ser hy3_Ser h23
                have hZ1_sub_Z0 : insert w Z₁ ⊆ Z0 := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | huZ
                  · exact hw_Z0
                  · exact (Finset.mem_inter.mp (Finset.erase_subset w S (hZ1_sub_Ser huZ))).2
                have hA1_sub : F0.A₁ ⊆ F.A₁ := by
                  intro u hu
                  rw [← hcompl1, Finset.mem_compl]
                  intro hu'
                  have huZ0 : u ∈ Z0 := hZ1_sub_Z0 hu'
                  have hu_not : u ∉ insert v Z0 := by
                    rw [← Finset.mem_compl, hcm0]; exact hu
                  exact hu_not (Finset.mem_insert_of_mem huZ0)
                have hdiff_ssub : F0.A₁ \ W ⊂ F.A₁ \ W := by
                  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff hA1_sub
                    Finset.Subset.rfl, fun heq ↦ ?_⟩
                  have hv_in : v ∈ F0.A₁ \ W := heq.symm ▸ hv_diff
                  have hv_A : v ∈ F0.A₁ := (Finset.mem_sdiff.mp hv_in).1
                  have hv_not : v ∉ insert v Z0 := by
                    rw [← Finset.mem_compl, hcm0]; exact hv_A
                  exact hv_not (Finset.mem_insert_self v Z0)
                have hlt : (F0.A₁ \ W).card < m := by
                  rw [← hm]; exact Finset.card_lt_card hdiff_ssub
                exact ih (F0.A₁ \ W).card hlt F0 hv_notW hdegv ha12 ha23 ha31 hnb0
                  hM1 hM2 hM3 hM_W1 hM_W2 hM_W3 hMn1 hMn2 hMn3 rfl
              by_cases hw1 : w ∉ F'.A₁
              · exact hshrink F' hu12 hu23 hu31 hnbrv hZ'1 hZ'2 hZ'3
                  hW'1 hW'2 hW'3 hnot'1 hnot'2 hnot'3 hw1
              · push Not at hw1
                have hw2 : w ∉ F'.A₂ := Finset.disjoint_left.mp F'.disj_A₁_A₂ hw1
                exact hshrink F'2 hu23 hu31 hu12 hnbrv2
                  hZ'2 hZ'3 hZ'1 hW'2 hW'3 hW'1 hnot'2 hnot'3 hnot'1 hw2
            · exact hdisj_case F'3 hu31 hu12 hu23 hnbrv3
                hZ'3 (petal_compl_eq_A1 F'3)
                (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hW'3))
          · exact hdisj_case F'2 hu23 hu31 hu12 hnbrv2
              hZ'2 (petal_compl_eq_A1 F'2)
              (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hW'2))
        · exact hdisj_case F' hu12 hu23 hu31 hnbrv hZ'1 (petal_compl_eq_A1 F')
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hW'1))
    · -- Base case: m = 1, so F.A₁ \ W = {y₁}, W'' = {y₁}ᶜ, and y₁ is relatively admissible!
      have hm_eq : (F.A₁ \ W).card = 1 := by omega
      have hdiff_eq : F.A₁ \ W = {y₁} :=
        (Finset.eq_singleton_iff_unique_mem.mpr ⟨hy1_mem_diff, fun u hu ↦ by
          by_contra hne
          have h2 : 2 ≤ (F.A₁ \ W).card := by
            have hsub : ({u, y₁} : Finset V) ⊆ F.A₁ \ W := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            calc 2 = ({u, y₁} : Finset V).card := (Finset.card_pair hne).symm
              _ ≤ (F.A₁ \ W).card := Finset.card_le_card hsub
          omega⟩)
      have hW''_eq : W'' = ({y₁} : Finset V)ᶜ := by
        rw [← compl_compl W'', hW''_compl, hdiff_eq]
      have hdegy1 : G.degree y₁ = 3 :=
        (hG.isCritical_compl_singleton).mp (hW''_eq ▸ hW''_crit)
      have hwy1 : G.Adj w y₁ := (G.mem_neighborFinset w y₁).mp (hnbrw.symm ▸ by simp)
      have hy1w : G.Adj y₁ w := hwy1.symm
      obtain ⟨a, ha_nb, haw⟩ : ∃ a ∈ G.neighborFinset y₁, a ≠ w := by
        have hgt : 1 < (G.neighborFinset y₁).card := by
          rw [card_neighborFinset_eq_degree]; omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hgt
        by_cases h1 : u₁ = w
        · exact ⟨u₂, hu₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
        · exact ⟨u₁, hu₁, h1⟩
      have hy1a : G.Adj y₁ a := (G.mem_neighborFinset y₁ a).mp ha_nb
      have hnot_wa : ¬ G.Adj w a := by
        intro hwa
        have ha_w : a ∈ ({y₁, y₂, y₃} : Finset V) := hnbrw ▸ (G.mem_neighborFinset w a).mpr hwa
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_w
        rcases ha_w with h | h | h
        · exact hy1a.ne h.symm
        · exact F.no_edge_12 y₁ F.x₁_mem y₂ F.x₂_mem (h ▸ hy1a)
        · exact F.no_edge_31 y₃ F.x₃_mem y₁ F.x₁_mem (h ▸ hy1a).symm
      refine ⟨y₁, w, a, Finset.mem_compl.mpr hy1_notW,
        (G.natCard_neighborSet_eq_degree y₁).trans hdegy1, hy1w, hy1a, haw.symm, hnot_wa, ?_⟩
      intro Q hQ hy1Q hwQ haQ
      have hQ3 : 3 ≤ Q.card := by
        have hQ2 : 2 ≤ Q.card := ((isCritical_iff_edgeFinsetOn G Q).mp hQ).2.1
        by_contra hlt
        have hQc : Q.card = 2 := by omega
        have hQeq : Q = {w, a} := by
          have hsub : ({w, a} : Finset V) ⊆ Q := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair haw.symm, hQc])).symm
        have hQe : (G.edgeFinsetOn Q).card = 1 := by
          have := ((isCritical_iff_edgeFinsetOn G Q).mp hQ).2.2; omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (G.edgeFinsetOn Q).card)
        induction e using Sym2.inductionOn with
        | _ u₁ u₂ =>
          obtain ⟨hadj, hu1, hu2⟩ := edgeFinsetOn_mk_mem.mp he
          rw [hQeq] at hu1 hu2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
          · exact hadj.ne rfl
          · exact hnot_wa hadj
          · exact hnot_wa hadj.symm
          · exact hadj.ne rfl
      have hdegw_Q_ge : 2 ≤ (G.neighborFinset w ∩ Q).card :=
        two_le_card_nbrs_in_critical hG hQ hQ3 hwQ
      have hnbr_Q_sub : G.neighborFinset w ∩ Q ⊆ {y₂, y₃} := by
        intro u hu
        obtain ⟨hun, huQ⟩ := Finset.mem_inter.mp hu
        rw [hnbrw] at hun; simp only [Finset.mem_insert, Finset.mem_singleton] at hun ⊢
        rcases hun with rfl | rfl | rfl
        · exact (hy1Q huQ).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hnbr_Q_eq : G.neighborFinset w ∩ Q = {y₂, y₃} :=
        Finset.eq_of_subset_of_card_le hnbr_Q_sub (by rw [Finset.card_pair h23]; omega)
      have hdegw_Q : (G.neighborFinset w ∩ Q).card = 2 := by
        rw [hnbr_Q_eq, Finset.card_pair h23]
      have hQer_crit : G.IsCritical (Q.erase w) :=
        isCritical_erase_of_deg_two hQ hQ3 hwQ hdegw_Q
      have hy2_Qer : y₂ ∈ Q.erase w := by
        have hy2Q : y₂ ∈ Q := (Finset.mem_inter.mp
          (hnbr_Q_eq.symm ▸ Finset.mem_insert_self y₂ {y₃})).2
        have hwy2 : y₂ ≠ w := ((G.mem_neighborFinset w y₂).mp (hnbrw.symm ▸ by simp)).ne.symm
        exact Finset.mem_erase.mpr ⟨hwy2, hy2Q⟩
      have hy3_Qer : y₃ ∈ Q.erase w := by
        have hy3Q : y₃ ∈ Q := (Finset.mem_inter.mp
          (hnbr_Q_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃))).2
        have hwy3 : y₃ ≠ w := ((G.mem_neighborFinset w y₃).mp (hnbrw.symm ▸ by simp)).ne.symm
        exact Finset.mem_erase.mpr ⟨hwy3, hy3Q⟩
      have hZ1_sub_Q : Z₁ ⊆ Q :=
        (minPetal_subset_of_isCritical hG hZ1 hQer_crit (Finset.notMem_erase w Q)
          hy2_Qer hy3_Qer h23).trans (Finset.erase_subset w Q)
      refine ⟨?_, ?_⟩
      · ext u
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_singleton]
        constructor
        · rintro (huQ | huW) rfl
          · exact hy1Q huQ
          · exact hy1_notW huW
        · intro huy1
          have huW'' : u ∈ W'' := by
            rw [hW''_eq, Finset.mem_compl, Finset.mem_singleton]; exact huy1
          rcases Finset.mem_insert.mp huW'' with rfl | huWZ
          · exact Or.inl hwQ
          · rcases Finset.mem_union.mp huWZ with huW | huZ
            · exact Or.inr huW
            · exact Or.inl (hZ1_sub_Q huZ)
      · exact hWZ1_inter.trans (Finset.card_le_card fun u hu ↦ by
          obtain ⟨huW, huZ⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_inter.mpr ⟨hZ1_sub_Q huZ, huW⟩)

/-- **Relative Admissibility Existence Theorem**: in a $3$-connected planar circuit `G`
(`5 ≤ |V|`), for every critical subset `W` with `2 ≤ Wᶜ.card`, there exists a relatively
admissible triple `(v, x, y)` with `v ∈ Wᶜ`. -/
theorem exists_isRelAdm_in_compl [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {W : Finset V} (hW : G.IsCritical W) (hC2 : 2 ≤ Wᶜ.card) :
    ∃ v x y : V, G.IsRelAdmAt W v x y := by
  classical
  have hcnt := hW.compl_counting hG hC2
  have hpos3 : 0 < (Wᶜ.filter fun v ↦ G.degree v = 3).card := by omega
  obtain ⟨w, hw_filt⟩ := Finset.card_pos.mp hpos3
  obtain ⟨hwW, hdegw⟩ := Finset.mem_filter.mp hw_filt
  by_cases hrel : ∃ x y : V, G.IsRelAdmAt W w x y
  · obtain ⟨x, y, hxy⟩ := hrel; exact ⟨w, x, y, hxy⟩
  · have hnotadm : ¬ G.IsCircuitAdm w := fun ⟨x, y, hadm⟩ ↦
      hrel ⟨x, y, hadm.isRelAdmAt hG hW hwW⟩
    obtain ⟨y₁, y₂, y₃, h12, h23, h31, hnbrw⟩ :=
      exists_three_neighbors_of_degree_eq_three hdegw
    obtain ⟨F, hZ1, hZ2, hZ3⟩ :=
      exists_minimal_threeWayFlower hG h3 h5 hdegw hnotadm h12 h23 h31 hnbrw
    have hdisj_case : ∀ {a₁ a₂ a₃ : V} {Z' : Finset V} (F0 : ThreeWayFlower G w a₁ a₂ a₃),
        a₁ ≠ a₂ → a₂ ≠ a₃ → a₃ ≠ a₁ → G.neighborFinset w = {a₁, a₂, a₃} →
        IsMinPetal G w a₁ a₂ a₃ Z' → (insert w Z')ᶜ = F0.A₁ →
        Disjoint W F0.A₁ → ∃ u x y : V, G.IsRelAdmAt W u x y := by
      intro a₁ a₂ a₃ Z' F0 ha12 ha23 ha31 hnb0 hZ0 hcm0 hdj
      obtain ⟨u, hu_c, x, y, hadm⟩ := exists_isCircuitAdm_in_petal hG h3 h5
        (insert w Z')ᶜ.card hdegw ha12 ha23 ha31 hnb0 hZ0 rfl
      have huA : u ∈ F0.A₁ := hcm0 ▸ hu_c
      have hu_notW : u ∈ Wᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hdj huA)
      exact ⟨u, x, y, hadm.isRelAdmAt hG hW hu_notW⟩
    by_cases hW1 : (W ∩ F.A₁).Nonempty
    · by_cases hW2 : (W ∩ F.A₂).Nonempty
      · by_cases hW3 : (W ∩ F.A₃).Nonempty
        · have hnot1 : ¬ F.A₁ ⊆ W := fun hsub ↦
            hrel ⟨y₂, y₃, isRelAdmAt_of_petal_subset hG hwW hdegw h23 hnbrw F hZ1
              hsub hW2 hW3⟩
          have hnbrw2 : G.neighborFinset w = {y₂, y₃, y₁} := by
            rw [hnbrw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hnbrw3 : G.neighborFinset w = {y₃, y₁, y₂} := by
            rw [hnbrw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hnot2 : ¬ F.A₂ ⊆ W := fun hsub ↦
            hrel ⟨y₃, y₁, isRelAdmAt_of_petal_subset hG hwW hdegw h31 hnbrw2 F.rotate
              hZ2 hsub hW3 hW1⟩
          have hnot3 : ¬ F.A₃ ⊆ W := fun hsub ↦
            hrel ⟨y₁, y₂, isRelAdmAt_of_petal_subset hG hwW hdegw h12 hnbrw3 F.rotate.rotate
              hZ3 hsub hW1 hW2⟩
          exact exists_isRelAdm_of_threeWayFlower hG h3 h5 hW (F.A₁ \ W).card F hwW hdegw
            h12 h23 h31 hnbrw hZ1 hZ2 hZ3 hW1 hW2 hW3 hnot1 hnot2 hnot3 rfl
        · exact hdisj_case F.rotate.rotate h31 h12 h23
            (by rw [hnbrw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
            hZ3 (petal_compl_eq_A1 F.rotate.rotate)
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hW3))
      · exact hdisj_case F.rotate h23 h31 h12
          (by rw [hnbrw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          hZ2 (petal_compl_eq_A1 F.rotate)
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hW2))
    · exact hdisj_case F h12 h23 h31 hnbrw hZ1 (petal_compl_eq_A1 F)
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hW1))

/-- **Minimal Critical Circuit Extraction**: for a planar circuit `G`, critical `W`, and a
relatively admissible triple `(v, x, y)`, there exists a subset `Q ⊆ {v}ᶜ` containing `x, y`
such that `(G + xy)[Q]` is a planar circuit, `Q ∪ W = {v}ᶜ`, and `2 ≤ (Q ∩ W).card`. -/
theorem exists_min_critical_circuit_of_oneReduce [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) {W : Finset V} {v x y : V}
    (hrel : G.IsRelAdmAt W v x y) :
    ∃ Q : Finset V, v ∉ Q ∧ x ∈ Q ∧ y ∈ Q ∧ Q ∪ W = ({v} : Finset V)ᶜ ∧
      2 ≤ (Q ∩ W).card ∧ ((G.addEdge x y).induce (Q : Set V)).IsPlanarCircuit := by
  classical
  obtain ⟨_, hnc, hvx, hvy, hxy, hnotxy, huniv⟩ := hrel
  have hdeg : G.degree v = 3 := (G.natCard_neighborSet_eq_degree v).symm.trans hnc
  let 𝒮 : Finset (Finset V) :=
    Finset.univ.powerset.filter fun Q ↦ G.IsCritical Q ∧ v ∉ Q ∧ x ∈ Q ∧ y ∈ Q
  have hcompl_mem : ({v} : Finset V)ᶜ ∈ 𝒮 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hG.isCritical_compl_singleton.mpr hdeg, by simp, ?_, ?_⟩
    · rw [Finset.mem_compl, Finset.mem_singleton]; exact hvx.ne.symm
    · rw [Finset.mem_compl, Finset.mem_singleton]; exact hvy.ne.symm
  obtain ⟨Q, hQ_mem, hQ_min⟩ :=
    Finset.exists_min_image 𝒮 Finset.card ⟨({v} : Finset V)ᶜ, hcompl_mem⟩
  obtain ⟨_, hQ_crit, hvQ, hxQ, hyQ⟩ := Finset.mem_filter.mp hQ_mem
  obtain ⟨hQW, hinter⟩ := huniv Q hQ_crit hvQ hxQ hyQ
  refine ⟨Q, hvQ, hxQ, hyQ, hQW, hinter, ?_⟩
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hQ' := (isCritical_iff_edgeFinsetOn G Q).mp hQ_crit
  -- Helper: edge count of (G.addEdge x y) on any subset U ⊆ Q
  have hedge_add : ∀ U : Finset V,
      ((G.addEdge x y).edgeFinsetOn U).card =
        (G.edgeFinsetOn U).card + if x ∈ U ∧ y ∈ U then 1 else 0 := by
    intro U
    by_cases hxyU : x ∈ U ∧ y ∈ U
    · simp only [hxyU, and_self, ↓reduceIte]
      have hnot_mem : s(x, y) ∉ G.edgeFinsetOn U := fun hm ↦
        hnotxy (edgeFinsetOn_mk_mem.mp hm).1
      have heq : (G.addEdge x y).edgeFinsetOn U = insert s(x, y) (G.edgeFinsetOn U) := by
        ext e
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [edgeFinsetOn_mk_mem, addEdge_adj, Finset.mem_insert]
          constructor
          · rintro ⟨hG_ab | ⟨_, hs⟩, ha, hb⟩
            · exact Or.inr ⟨hG_ab, ha, hb⟩
            · exact Or.inl hs
          · rintro (hs | ⟨hG_ab, ha, hb⟩)
            · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨Or.inr ⟨hxy, rfl⟩, hxyU.1, hxyU.2⟩
              · exact ⟨Or.inr ⟨hxy.symm, Sym2.eq_swap⟩, hxyU.2, hxyU.1⟩
            · exact ⟨Or.inl hG_ab, ha, hb⟩
      rw [heq, Finset.card_insert_of_notMem hnot_mem]
    · simp only [hxyU, ↓reduceIte, add_zero]
      congr 1
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [edgeFinsetOn_mk_mem, addEdge_adj]
        constructor
        · rintro ⟨hG_ab | ⟨_, hs⟩, ha, hb⟩
          · exact ⟨hG_ab, ha, hb⟩
          · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hxyU ⟨ha, hb⟩).elim
            · exact (hxyU ⟨hb, ha⟩).elim
        · rintro ⟨hG_ab, ha, hb⟩
          exact ⟨Or.inl hG_ab, ha, hb⟩
  -- Show 4 ≤ Q.card (neither size 2 nor size 3 can have non-adjacent x, y and 2|Q| - 3 edges)
  have hQcard : Fintype.card ↥(Q : Set V) = Q.card :=
    Fintype.card_of_subtype Q fun _ ↦ Finset.mem_coe
  have hQ4 : 4 ≤ Q.card := by
    by_contra hlt
    have hQ2 := hQ'.2.1
    have hQc := hQ'.2.2
    have hle_pairs : (G.edgeFinsetOn Q).card + 1 ≤ Q.card.choose 2 := by
      have hsub : insert s(x, y) (G.edgeFinsetOn Q) ⊆ (⊤ : SimpleGraph V).edgeFinsetOn Q := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ a b =>
          rcases Finset.mem_insert.mp he with hs | hG_e
          · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact edgeFinsetOn_mk_mem.mpr ⟨hxy, hxQ, hyQ⟩
            · exact edgeFinsetOn_mk_mem.mpr ⟨hxy.symm, hyQ, hxQ⟩
          · obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp hG_e
            exact edgeFinsetOn_mk_mem.mpr ⟨hab.ne, ha, hb⟩
      have hnot_mem : s(x, y) ∉ G.edgeFinsetOn Q := fun hm ↦
        hnotxy (edgeFinsetOn_mk_mem.mp hm).1
      have htop_card : ((⊤ : SimpleGraph V).edgeFinsetOn Q).card = Q.card.choose 2 := by
        have htop_ind : (⊤ : SimpleGraph V).induce (Q : Set V) = ⊤ := by
          ext a b
          simp only [induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.ext_iff]
        have h2 : ((⊤ : SimpleGraph ↥(Q : Set V))).edgeFinset.card =
            (Fintype.card ↥(Q : Set V)).choose 2 :=
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two
        have h3 := (⊤ : SimpleGraph V).card_edgeFinsetOn_eq_natCard_induce Q
        rw [h3, htop_ind, Nat.card_eq_fintype_card, card_edgeSet, h2, hQcard]
      calc (G.edgeFinsetOn Q).card + 1
          = (insert s(x, y) (G.edgeFinsetOn Q)).card := (Finset.card_insert_of_notMem hnot_mem).symm
        _ ≤ ((⊤ : SimpleGraph V).edgeFinsetOn Q).card := Finset.card_le_card hsub
        _ = Q.card.choose 2 := htop_card
    have hcases : Q.card = 2 ∨ Q.card = 3 := by omega
    rcases hcases with hc2 | hc3
    · have hc : Nat.choose 2 2 = 1 := rfl
      rw [hc2, hc] at hle_pairs; rw [hc2] at hQc; omega
    · have hc : Nat.choose 3 2 = 3 := rfl
      rw [hc3, hc] at hle_pairs; rw [hc3] at hQc; omega
  -- Verify isPlanarCircuit_iff_edgeFinsetOn on H := (G.addEdge x y).induce Q
  let H := (G.addEdge x y).induce (Q : Set V)
  have hH_edges : ∀ S : Finset ↥(Q : Set V),
      (H.edgeFinsetOn S).card =
        ((G.addEdge x y).edgeFinsetOn (S.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
    intro S
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
        exact edgeFinsetOn_mk_mem.mpr ⟨hab,
          Finset.mem_map.mpr ⟨a, ha, rfl⟩, Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
        exact ⟨s(a', b'), edgeFinsetOn_mk_mem.mpr ⟨hab, ha', hb'⟩, rfl⟩
  rw [isPlanarCircuit_iff_edgeFinsetOn]
  refine ⟨by rw [hQcard]; exact hQ4, ?_, ?_⟩
  · have hH_univ : H.edgeFinset.card = ((G.addEdge x y).edgeFinsetOn Q).card := by
      have h1 := (G.addEdge x y).card_edgeFinsetOn_eq_natCard_induce Q
      rw [Nat.card_eq_fintype_card, card_edgeSet] at h1
      exact h1.symm
    change H.edgeFinset.card = 2 * Fintype.card ↥(Q : Set V) - 2
    rw [hH_univ, hedge_add, hQcard]
    simp only [hxQ, hyQ, and_self, ↓reduceIte]
    have hQc := hQ'.2.2
    omega
  · intro S hSne hS2
    let U : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hUcard : U.card = S.card := Finset.card_map _
    have hU_sub : U ⊆ Q := by
      intro u hu; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu; exact Finset.mem_coe.mp a.property
    have hU_ssub : U ⊂ Q := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, fun hUQ ↦ hSne ?_⟩
      ext a
      simp only [Finset.mem_univ, iff_true]
      have haU : a.val ∈ U := by rw [hUQ]; exact Finset.mem_coe.mp a.property
      obtain ⟨b, hbS, hba⟩ := Finset.mem_map.mp haU
      exact Subtype.ext hba ▸ hbS
    have hU_neU : U ≠ Finset.univ := fun h ↦ hvQ (hU_sub (h ▸ Finset.mem_univ v))
    have hGU_le := hG'.2.2 U hU_neU (by omega)
    change (H.edgeFinsetOn S).card ≤ 2 * S.card - 3
    rw [hH_edges S, hedge_add U]
    by_cases hxyU : x ∈ U ∧ y ∈ U
    · simp only [hxyU, and_self, ↓reduceIte]
      by_contra hgt
      have hU_eq : (G.edgeFinsetOn U).card = 2 * U.card - 3 := by omega
      have hU_crit : G.IsCritical U :=
        (isCritical_iff_edgeFinsetOn G U).mpr ⟨hU_neU, by omega, hU_eq⟩
      have hU_mem : U ∈ 𝒮 := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hU_crit, fun hvU ↦ hvQ (hU_sub hvU),
          hxyU.1, hxyU.2⟩
      have hle := hQ_min U hU_mem
      have hlt := Finset.card_lt_card hU_ssub
      omega
    · simp only [hxyU, ↓reduceIte, add_zero]; omega

end SimpleGraph
