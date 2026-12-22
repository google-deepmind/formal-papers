module

public import PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Mozhan Partitions: Structure Lemma and Swapping Lemma

Proofs of Mozhan's Structure Lemma and Swapping Lemma for optimal and proper Mozhan partitions:

1. **Mozhan's Structure Lemma** (`MozhanPartition.chromaticNumber_partComp`,
   `MozhanPartition.le_partDegree`, `MozhanPartition.main_mozhan_lemma_one`,
   `MozhanPartition.main_mozhan_lemma_two`, `MozhanPartition.main_mozhan_lemma_three`,
   `MozhanPartition.main_mozhan_lemma`):
   - $\chi(X_i^*) = t_i + 1$ and $d_{X_i}(v) \ge t_i$ for every $i$;
   - $d_{X_i}(v) = t_i$ for every $i$ when $v$ is low;
   - if $d_{X_i}(v) = t_i$, then either $X_i^* \cong K_{t_i + 1}$ or $t_i = 2$ and $X_i^*$ is an odd
     cycle $C_{2m+3}$.
2. **Mozhan's Swapping Lemma** (`MozhanPartition.swap`, `MozhanPartition.swapping_is_optimal`,
   `MozhanPartition.swapOfPartComp`, `MozhanPartition.swapping_is_proper`):
   swapping $v$ with $y \in V(X_j^*) \setminus \{v\}$ preserves optimality when $d_{X_j}(v) = t_j$
   and preserves properness when $P$ is proper and $y$ is low.

## Main declarations

- `SimpleGraph.MozhanPartition.chromaticNumber_partComp`,
  `SimpleGraph.MozhanPartition.le_partDegree`,
  `SimpleGraph.MozhanPartition.main_mozhan_lemma_one`,
  `SimpleGraph.MozhanPartition.main_mozhan_lemma_two`,
  `SimpleGraph.MozhanPartition.main_mozhan_lemma_three`,
  `SimpleGraph.MozhanPartition.main_mozhan_lemma`.
- `SimpleGraph.MozhanPartition.swap`, `SimpleGraph.MozhanPartition.swapping_is_optimal`,
  `SimpleGraph.MozhanPartition.swapOfPartComp`, `SimpleGraph.MozhanPartition.swapping_is_proper`.

## References

* Rachel Galindo, Jessica McDonald, *On graphs with chromatic number and maximum degree both
  equal to nine*, arXiv:2408.12693 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section MozhanMain

variable {V : Type*} {G : SimpleGraph V} {k p : ℕ} {t : Fin p → ℕ}

private def prefixSumS {p : ℕ} (t : Fin p → ℕ) (i : Fin p) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), t j

private lemma prefixSumS_add_eq_sum_le {p : ℕ} (t : Fin p → ℕ) (i : Fin p) :
    prefixSumS t i + t i = ∑ j ∈ Finset.univ.filter (· ≤ i), t j := by
  have hsub : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr Or.inl,
      fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) le_of_lt⟩
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [prefixSumS, hsub, Finset.sum_insert hnot, add_comm]

private lemma prefixSumS_add_le_sum {p : ℕ} (t : Fin p → ℕ) (i : Fin p) :
    prefixSumS t i + t i ≤ ∑ j : Fin p, t j := by
  rw [prefixSumS_add_eq_sum_le]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _

private lemma prefixSumS_disjoint {p : ℕ} (t : Fin p → ℕ) {i j : Fin p} (hij : i < j) :
    prefixSumS t i + t i ≤ prefixSumS t j := by
  rw [prefixSumS_add_eq_sum_le, prefixSumS]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, lt_of_le_of_lt (Finset.mem_filter.mp hr).2 hij⟩)
    fun _ _ _ ↦ Nat.zero_le _

private lemma colorable_of_mozhan_partsS {V : Type*} {G : SimpleGraph V} {p : ℕ}
    {t : Fin p → ℕ} (v : V) (part : Fin p → Set V) (hcov : (⋃ i, part i) = {v}ᶜ)
    (hcol : ∀ i, (G.induce (part i)).Colorable (t i)) :
    G.Colorable (1 + ∑ i : Fin p, t i) := by
  classical
  let C : ∀ i, (G.induce (part i)).Coloring (Fin (t i)) := fun i ↦ (hcol i).some
  have hmem : ∀ u : V, u ≠ v → ∃ i : Fin p, u ∈ part i := fun u hu ↦
    Set.mem_iUnion.mp (hcov.symm ▸ hu)
  let colFun : V → Fin (1 + ∑ i : Fin p, t i) := fun u ↦
    if hu : u = v then ⟨∑ i : Fin p, t i, by omega⟩
    else
      let i := (hmem u hu).choose
      have hi := (hmem u hu).choose_spec
      ⟨prefixSumS t i + (C i ⟨u, hi⟩).val, by
        have h1 := (C i ⟨u, hi⟩).isLt
        have h2 := prefixSumS_add_le_sum t i
        omega⟩
  refine ⟨Coloring.mk colFun ?_⟩
  intro a b hab hEq
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set j := (hmem b hb).choose
    have hj := (hmem b hb).choose_spec
    have hval : ∑ i : Fin p, t i = prefixSumS t j + (C j ⟨b, hj⟩).val :=
      congrArg Fin.val hEq
    have h1 := (C j ⟨b, hj⟩).isLt
    have h2 := prefixSumS_add_le_sum t j
    omega
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set i := (hmem a ha).choose
    have hi := (hmem a ha).choose_spec
    have hval : prefixSumS t i + (C i ⟨a, hi⟩).val = ∑ j : Fin p, t j :=
      congrArg Fin.val hEq
    have h1 := (C i ⟨a, hi⟩).isLt
    have h2 := prefixSumS_add_le_sum t i
    omega
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set i := (hmem a ha).choose; have hi := (hmem a ha).choose_spec
    set j := (hmem b hb).choose; have hj := (hmem b hb).choose_spec
    have hval : prefixSumS t i + (C i ⟨a, hi⟩).val = prefixSumS t j + (C j ⟨b, hj⟩).val :=
      congrArg Fin.val hEq
    rcases lt_trichotomy i j with hij | hij | hij
    · have hdisj := prefixSumS_disjoint t hij
      have hlt_a := (C i ⟨a, hi⟩).isLt
      omega
    · have ha' : a ∈ part j := hij ▸ hi
      have hCa_aux : ∀ {i₁ i₂ : Fin p} (heq : i₁ = i₂)
          {hi₁ : a ∈ part i₁} {hi₂ : a ∈ part i₂},
          (C i₁ ⟨a, hi₁⟩).val = (C i₂ ⟨a, hi₂⟩).val := fun heq _ _ ↦ by subst heq; rfl
      have hCa := hCa_aux hij (hi₁ := hi) (hi₂ := ha')
      have hsi : prefixSumS t i = prefixSumS t j := by rw [hij]
      exact (C j).valid (v := ⟨a, ha'⟩) (w := ⟨b, hj⟩) hab (Fin.ext (by omega))
    · have hdisj := prefixSumS_disjoint t hij
      have hlt_b := (C j ⟨b, hj⟩).isLt
      omega

private lemma colorable_of_mozhan_insert_part (v : V) (part : Fin p → Set V)
    (hcov : (⋃ i, part i) = {v}ᶜ) (i₀ : Fin p)
    (hcol₀ : (G.induce (insert v (part i₀))).Colorable (t i₀))
    (hcol : ∀ i, i ≠ i₀ → (G.induce (part i)).Colorable (t i)) :
    G.Colorable (∑ i : Fin p, t i) := by
  classical
  let C₀ : (G.induce (insert v (part i₀))).Coloring (Fin (t i₀)) := hcol₀.some
  let C : ∀ i, (G.induce (part i)).Coloring (Fin (t i)) := fun i ↦
    if h : i = i₀ then h ▸ Coloring.mk (fun x ↦ C₀ ⟨x.val, Set.mem_insert_of_mem v x.property⟩)
      (fun hadj ↦ C₀.valid hadj)
    else (hcol i h).some
  have hC_eval : ∀ (j' : Fin p) (u : V) (hu : u ∈ part j') (h : j' = i₀),
      (C j' ⟨u, hu⟩).val = (C₀ ⟨u, Set.mem_insert_of_mem v (h ▸ hu)⟩).val := by
    rintro j' u hu rfl
    dsimp only [C]
    rw [dite_eq_left rfl]
    rfl
  have hmem : ∀ u : V, u ≠ v → ∃ i : Fin p, u ∈ part i := fun u hu ↦
    Set.mem_iUnion.mp (hcov.symm ▸ hu)
  let colFun : V → Fin (∑ i : Fin p, t i) := fun u ↦
    if hu : u = v then
      ⟨prefixSumS t i₀ + (C₀ ⟨v, Set.mem_insert _ _⟩).val, by
        have h1 := (C₀ ⟨v, Set.mem_insert _ _⟩).isLt
        have h2 := prefixSumS_add_le_sum t i₀
        omega⟩
    else
      let i := (hmem u hu).choose
      have hi := (hmem u hu).choose_spec
      ⟨prefixSumS t i + (C i ⟨u, hi⟩).val, by
        have h1 := (C i ⟨u, hi⟩).isLt
        have h2 := prefixSumS_add_le_sum t i
        omega⟩
  refine ⟨Coloring.mk colFun ?_⟩
  intro a b hab hEq
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set j := (hmem b hb).choose; have hj := (hmem b hb).choose_spec
    have hval : prefixSumS t i₀ + (C₀ ⟨v, Set.mem_insert _ _⟩).val =
        prefixSumS t j + (C j ⟨b, hj⟩).val := congrArg Fin.val hEq
    rcases lt_trichotomy i₀ j with hij | hij | hij
    · have := prefixSumS_disjoint t hij; have := (C₀ ⟨v, Set.mem_insert _ _⟩).isLt; omega
    · have hC_eq := hC_eval j b hj hij.symm
      have hadj₀ : (G.induce (insert v (part i₀))).Adj
          ⟨v, Set.mem_insert _ _⟩ ⟨b, Set.mem_insert_of_mem v (hij.symm ▸ hj)⟩ := ha ▸ hab
      have hsi : prefixSumS t i₀ = prefixSumS t j := by rw [hij]
      exact C₀.valid hadj₀ (Fin.ext (by omega))
    · have := prefixSumS_disjoint t hij; have := (C j ⟨b, hj⟩).isLt; omega
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set i := (hmem a ha).choose; have hi := (hmem a ha).choose_spec
    have hval : prefixSumS t i + (C i ⟨a, hi⟩).val =
        prefixSumS t i₀ + (C₀ ⟨v, Set.mem_insert _ _⟩).val := congrArg Fin.val hEq
    rcases lt_trichotomy i i₀ with hij | hij | hij
    · have := prefixSumS_disjoint t hij; have := (C i ⟨a, hi⟩).isLt; omega
    · have hC_eq := hC_eval i a hi hij
      have hadj₀ : (G.induce (insert v (part i₀))).Adj
          ⟨a, Set.mem_insert_of_mem v (hij ▸ hi)⟩ ⟨v, Set.mem_insert _ _⟩ := hb ▸ hab
      have hsi : prefixSumS t i = prefixSumS t i₀ := by rw [hij]
      exact C₀.valid hadj₀ (Fin.ext (by omega))
    · have := prefixSumS_disjoint t hij; have := (C₀ ⟨v, Set.mem_insert _ _⟩).isLt; omega
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set i := (hmem a ha).choose; have hi := (hmem a ha).choose_spec
    set j := (hmem b hb).choose; have hj := (hmem b hb).choose_spec
    have hval : prefixSumS t i + (C i ⟨a, hi⟩).val = prefixSumS t j + (C j ⟨b, hj⟩).val :=
      congrArg Fin.val hEq
    rcases lt_trichotomy i j with hij | hij | hij
    · have := prefixSumS_disjoint t hij; have := (C i ⟨a, hi⟩).isLt; omega
    · have ha' : a ∈ part j := hij ▸ hi
      have hCa_aux : ∀ {i₁ i₂ : Fin p} (heq : i₁ = i₂)
          {hi₁ : a ∈ part i₁} {hi₂ : a ∈ part i₂},
          (C i₁ ⟨a, hi₁⟩).val = (C i₂ ⟨a, hi₂⟩).val := fun heq _ _ ↦ by subst heq; rfl
      have hCa := hCa_aux hij (hi₁ := hi) (hi₂ := ha')
      have hsi : prefixSumS t i = prefixSumS t j := by rw [hij]
      exact (C j).valid (v := ⟨a, ha'⟩) (w := ⟨b, hj⟩) hab (Fin.ext (by omega))
    · have := prefixSumS_disjoint t hij; have := (C j ⟨b, hj⟩).isLt; omega

/-- Part 1(a) of Mozhan's Structure Lemma: for any Mozhan `t`-partition `P` of a
`k`-vertex-critical graph (`1 + ∑ i, t i = k`, `t i ≥ 1`), the active component `P.partComp i`
has chromatic number `t i + 1`. -/
theorem MozhanPartition.chromaticNumber_partComp (hG : G.IsVertexCritical k)
    (_ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k)
    (P : G.MozhanPartition t) (i : Fin p) :
    (P.partComp i).chromaticNumber = t i + 1 := by
  classical
  have hcol_part : ∀ j, (G.induce (P.part j)).Colorable (t j) := fun j ↦
    chromaticNumber_le_iff_colorable.mp (P.chromaticNumber_part j).le
  have hupper : (P.partComp i).Colorable (t i + 1) := by
    obtain ⟨c⟩ := hcol_part i
    refine ⟨Coloring.mk (fun x ↦ if hx : x.val = P.special then Fin.last (t i)
      else (c ⟨x.val, P.mem_part_of_mem_partCompSet_ne i x.property hx⟩).castSucc) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    by_cases hav : a = P.special <;> by_cases hbv : b = P.special
    · exact absurd (hav.trans hbv.symm) (G.ne_of_adj hab)
    · simp only [hav, hbv, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [hav, hbv, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [hav, hbv, ↓reduceDIte]
      exact Fin.castSucc_injective (t i) |>.ne (c.valid hab)
  refine le_antisymm (by simpa using hupper.chromaticNumber_le) ?_
  by_contra hlt; push Not at hlt
  have hlt' : (P.partComp i).chromaticNumber < ((t i : ℕ) : ℕ∞) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hlt
  rw [ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hlt'
  have hcol_ins : (G.induce (insert P.special (P.part i))).Colorable (t i) := by
    rw [colorable_iff_forall_connectedComponent]
    intro D
    let H₀ := G.induce (insert P.special (P.part i))
    change (H₀.induce D.supp).Colorable (t i)
    let v₀ : ↥(insert P.special (P.part i)) :=
      ⟨P.special, Set.mem_insert P.special (P.part i)⟩
    by_cases hvD : v₀ ∈ D
    · let e : H₀.induce D.supp ≃g P.partComp i :=
        { toFun := fun x ↦ ⟨x.val.val, (P.mem_partCompSet_iff i).mpr ⟨x.val.property,
            ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff D v₀).mp hvD).trans
              ((ConnectedComponent.mem_supp_iff D x.val).mp x.property).symm)⟩⟩
          invFun := fun y ↦ ⟨⟨y.val, P.partCompSet_subset_insert i y.property⟩,
            (ConnectedComponent.mem_supp_iff D _).mpr <|
              (ConnectedComponent.eq.mpr ((P.mem_partCompSet_iff i).mp y.property).2.symm).trans
                ((ConnectedComponent.mem_supp_iff D v₀).mp hvD)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact (colorable_congr e).mpr hlt'
    · have hsub : ∀ x : D.supp, x.val.val ∈ P.part i := fun x ↦ by
        rcases Set.mem_insert_iff.mp x.val.property with heq | hx
        · exact absurd ((ConnectedComponent.mem_supp_iff D x.val).mp x.property ▸
            (by congr 1; exact Subtype.ext heq.symm)) hvD
        · exact hx
      let f : H₀.induce D.supp →g G.induce (P.part i) :=
        { toFun := fun x ↦ ⟨x.val.val, hsub x⟩, map_rel' := id }
      exact (hcol_part i).of_hom f
  have hcolG : G.Colorable (k - 1) := by
    have h1 := colorable_of_mozhan_insert_part P.special P.part P.iUnion_eq i hcol_ins
      fun j _ ↦ hcol_part j
    have heq : (∑ j : Fin p, t j) = k - 1 := by omega
    exact heq ▸ h1
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hG' : G.IsVertexCritical (m + 1) := hm ▸ hG
  have hm_eq : k - 1 = m := by omega
  exact (isVertexCritical_succ_iff_colorable.mp hG').1 (hm_eq ▸ hcolG)

/-- Part 1(b) of Mozhan's Structure Lemma: for any Mozhan `t`-partition `P` of a
`k`-vertex-critical graph (`1 + ∑ i, t i = k`, `t i ≥ 1`), the special vertex has at least
`t i` neighbors in `P.part i`. -/
theorem MozhanPartition.le_partDegree [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k)
    (P : G.MozhanPartition t) (i : Fin p) :
    t i ≤ G.partDegree P.special (P.part i) := by
  have := Fintype.ofFinite V
  classical
  by_contra hlt; push Not at hlt
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp (P.chromaticNumber_part i).le
  let nbrFin : Finset V := (G.neighborFinset P.special).filter (· ∈ P.part i)
  have hnbr_card : #nbrFin < t i := by
    rw [← partDegree_eq_card_filter]; exact hlt
  let used : Finset (Fin (t i)) := nbrFin.attach.image fun w ↦
    c ⟨w.val, (Finset.mem_filter.mp w.property).2⟩
  have hused : #used < t i := (Finset.card_image_le.trans_eq Finset.card_attach).trans_lt hnbr_card
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa using hused : #used < #(Finset.univ : Finset (Fin (t i))))
  have hcol : (P.partComp i).Colorable (t i) := by
    refine ⟨Coloring.mk (fun x ↦ if hx : x.val = P.special then c₀
      else c ⟨x.val, P.mem_part_of_mem_partCompSet_ne i x.property hx⟩) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    by_cases hav : a = P.special <;> by_cases hbv : b = P.special
    · exact absurd (hav.trans hbv.symm) (G.ne_of_adj hab)
    · simp only [hav, hbv, ↓reduceDIte]
      intro hEq
      apply hc₀
      refine Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G P.special b).mpr (hav ▸ hab),
          P.mem_part_of_mem_partCompSet_ne i hb hbv⟩⟩, Finset.mem_attach _ _, hEq.symm⟩
    · simp only [hav, hbv, ↓reduceDIte]
      intro hEq
      apply hc₀
      refine Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G P.special a).mpr (hbv ▸ hab.symm),
          P.mem_part_of_mem_partCompSet_ne i ha hav⟩⟩, Finset.mem_attach _ _, hEq⟩
    · simp only [hav, hbv, ↓reduceDIte]
      exact c.valid hab
  have hle := hcol.chromaticNumber_le
  rw [P.chromaticNumber_partComp hG ht hsum i] at hle
  have : t i + 1 ≤ t i := by exact_mod_cast hle
  omega

/-- Part 1 of Mozhan's Structure Lemma: `(P.partComp i).chromaticNumber = t i + 1` and
`t i ≤ G.partDegree P.special (P.part i)` for every part `i`. -/
theorem MozhanPartition.main_mozhan_lemma_one [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k)
    (P : G.MozhanPartition t) (i : Fin p) :
    (P.partComp i).chromaticNumber = t i + 1 ∧ t i ≤ G.partDegree P.special (P.part i) :=
  ⟨P.chromaticNumber_partComp hG ht hsum i, P.le_partDegree hG ht hsum i⟩

/-- Part 2 of Mozhan's Structure Lemma: if `P.special` is low in `G`, then
`G.partDegree P.special (P.part i) = t i` for every `i`. -/
theorem MozhanPartition.main_mozhan_lemma_two [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k)
    (P : G.MozhanPartition t) (hlow : G.IsLowVertex P.special) (i : Fin p) :
    G.partDegree P.special (P.part i) = t i := by
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin p)), t j ≤ G.partDegree P.special (P.part j) :=
    fun j _ ↦ P.le_partDegree hG ht hsum j
  have hdeg_lt : (G.neighborSet P.special).ncard < k := by
    have h1 := isLowVertex_iff.mp hlow
    rw [hG.chromaticNumber_eq] at h1
    exact_mod_cast h1
  have hsum_eq : ∑ j ∈ (Finset.univ : Finset (Fin p)), G.partDegree P.special (P.part j) =
      ∑ j ∈ (Finset.univ : Finset (Fin p)), t j := by
    have h1 : (∑ j ∈ (Finset.univ : Finset (Fin p)), G.partDegree P.special (P.part j)) =
        (G.neighborSet P.special).ncard := P.sum_partDegree_eq_ncard
    have hge : ∑ j ∈ (Finset.univ : Finset (Fin p)), t j ≤
        ∑ j ∈ (Finset.univ : Finset (Fin p)), G.partDegree P.special (P.part j) :=
      Finset.sum_le_sum hle
    have h2 : 1 + ∑ j ∈ (Finset.univ : Finset (Fin p)), t j = k := hsum
    omega
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm i (Finset.mem_univ i) |>.symm

/-- Raw part family obtained by swapping `P.special` with `y` across part `j`. -/
def MozhanPartition.swapPart (P : G.MozhanPartition t) (j : Fin p) (y : V) : Fin p → Set V :=
  fun i ↦ if i = j then insert P.special (P.part j \ {y}) else P.part i

/-- Definitional expansion of `SimpleGraph.MozhanPartition.swapPart`. -/
lemma MozhanPartition.swapPart_def (P : G.MozhanPartition t) (j : Fin p) (y : V) :
    P.swapPart j y = fun i ↦ if i = j then insert P.special (P.part j \ {y}) else P.part i := rfl

@[simp]
lemma MozhanPartition.swapPart_self (P : G.MozhanPartition t) (j : Fin p) (y : V) :
    P.swapPart j y j = insert P.special (P.part j \ {y}) := by
  rw [MozhanPartition.swapPart_def]
  simp

@[simp]
lemma MozhanPartition.swapPart_ne (P : G.MozhanPartition t) (j : Fin p) (y : V)
    {i : Fin p} (hij : i ≠ j) :
    P.swapPart j y i = P.part i := by
  rw [MozhanPartition.swapPart_def]
  simp [hij]

lemma MozhanPartition.swapPart_special_notMem (P : G.MozhanPartition t) (j : Fin p) {y : V}
    (hy : y ∈ P.part j) : y ∉ P.swapPart j y j := by
  rw [MozhanPartition.swapPart_self]
  simp [P.ne_special_of_mem_part hy]

lemma MozhanPartition.swapPart_notMem (P : G.MozhanPartition t) (j : Fin p) {y : V}
    (hy : y ∈ P.part j) (i : Fin p) : y ∉ P.swapPart j y i := by
  by_cases hij : i = j
  · subst hij
    exact P.swapPart_special_notMem i hy
  · rw [MozhanPartition.swapPart_ne P j y hij]
    exact fun hyi ↦ P.ne_of_mem_part_of_mem_part hij hyi hy rfl

lemma MozhanPartition.swapPart_pairwise_disjoint (P : G.MozhanPartition t) (j : Fin p) (y : V) :
    Pairwise fun i₁ i₂ ↦ Disjoint (P.swapPart j y i₁) (P.swapPart j y i₂) := by
  intro i₁ i₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
  · exact hne (h1.trans h2.symm)
  · subst h1
    rw [MozhanPartition.swapPart_self] at hu₁
    rw [MozhanPartition.swapPart_ne P i₁ y h2] at hu₂
    rcases Set.mem_insert_iff.mp hu₁ with hu_sp | ⟨hu_j, _⟩
    · rw [hu_sp] at hu₂
      exact P.special_notMem i₂ hu₂
    · exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hu_j hu₂
  · subst h2
    rw [MozhanPartition.swapPart_ne P i₂ y h1] at hu₁
    rw [MozhanPartition.swapPart_self] at hu₂
    rcases Set.mem_insert_iff.mp hu₂ with hu_sp | ⟨hu_j, _⟩
    · rw [hu_sp] at hu₁
      exact P.special_notMem i₁ hu₁
    · exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hu₁ hu_j
  · rw [MozhanPartition.swapPart_ne P j y h1] at hu₁
    rw [MozhanPartition.swapPart_ne P j y h2] at hu₂
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hu₁ hu₂

lemma MozhanPartition.swapPart_iUnion_eq (P : G.MozhanPartition t) (j : Fin p) {y : V}
    (hy : y ∈ P.part j) : (⋃ i, P.swapPart j y i) = {y}ᶜ := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hui⟩ rfl
    exact P.swapPart_notMem j hy i hui
  · intro huy
    by_cases huv : u = P.special
    · refine ⟨j, ?_⟩
      rw [MozhanPartition.swapPart_self, huv]
      exact Set.mem_insert _ _
    · obtain ⟨i, hui⟩ := P.mem_part_iff_ne.mpr huv
      refine ⟨i, ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [MozhanPartition.swapPart_self]
        exact Set.mem_insert_of_mem _ ⟨hui, huy⟩
      · rw [MozhanPartition.swapPart_ne P j y hij]
        exact hui

/-- Swap the special vertex `P.special` with `y ∈ P.part j` given a proof that the updated part
`insert P.special (P.part j \ {y})` still has chromatic number `t j`. -/
def MozhanPartition.swap (P : G.MozhanPartition t) (j : Fin p) (y : V)
    (hy : y ∈ P.part j)
    (hchi : (G.induce (insert P.special (P.part j \ {y}))).chromaticNumber = t j) :
    G.MozhanPartition t where
  special := y
  part := P.swapPart j y
  special_notMem := P.swapPart_notMem j hy
  pairwise_disjoint := P.swapPart_pairwise_disjoint j y
  iUnion_eq := P.swapPart_iUnion_eq j hy
  chromaticNumber_part i := by
    by_cases hij : i = j
    · subst hij
      rw [MozhanPartition.swapPart_self]
      exact hchi
    · rw [MozhanPartition.swapPart_ne P j y hij]
      exact P.chromaticNumber_part i

@[simp]
theorem MozhanPartition.swap_special (P : G.MozhanPartition t) (j : Fin p) (y : V)
    (hy : y ∈ P.part j)
    (hchi : (G.induce (insert P.special (P.part j \ {y}))).chromaticNumber = t j) :
    (P.swap j y hy hchi).special = y := rfl

@[simp]
theorem MozhanPartition.swap_part_self (P : G.MozhanPartition t) (j : Fin p) (y : V)
    (hy : y ∈ P.part j)
    (hchi : (G.induce (insert P.special (P.part j \ {y}))).chromaticNumber = t j) :
    (P.swap j y hy hchi).part j = insert P.special (P.part j \ {y}) :=
  P.swapPart_self j y

@[simp]
theorem MozhanPartition.swap_part_ne (P : G.MozhanPartition t) (j : Fin p) (y : V)
    (hy : y ∈ P.part j)
    (hchi : (G.induce (insert P.special (P.part j \ {y}))).chromaticNumber = t j)
    {i : Fin p} (hij : i ≠ j) :
    (P.swap j y hy hchi).part i = P.part i :=
  P.swapPart_ne j y hij

private lemma ncard_edgeSet_induce_insert [Finite V] (G : SimpleGraph V) (u : V)
    (S : Set V) (hu : u ∉ S) :
    (G.induce (insert u S)).edgeSet.ncard = (G.induce S).edgeSet.ncard + G.partDegree u S := by
  have := Fintype.ofFinite V
  classical
  let U := insert u S
  let G_U := G.induce U
  let G_S := G.induce S
  have hsum_U := sum_degrees_eq_twice_card_edges G_U
  have hsum_S := sum_degrees_eq_twice_card_edges G_S
  have hcard_U : #G_U.edgeFinset = G_U.edgeSet.ncard := by
    have := Set.ncard_coe_finset G_U.edgeFinset
    simpa [G_U] using this.symm
  have hcard_S : #G_S.edgeFinset = G_S.edgeSet.ncard := by
    have := Set.ncard_coe_finset G_S.edgeFinset
    simpa [G_S] using this.symm
  let u₀ : U := ⟨u, Set.mem_insert u S⟩
  let incl : S ↪ U := ⟨fun x ↦ ⟨x.val, Set.mem_insert_of_mem u x.property⟩,
    fun a b h ↦ Subtype.ext (by simpa using h)⟩
  have huniv_U : (Finset.univ : Finset U) = insert u₀ (Finset.univ.map incl) := by
    ext ⟨x, hx⟩
    rw [Finset.mem_insert, Finset.mem_map]
    constructor
    · intro _
      rcases Set.mem_insert_iff.mp hx with hxu | hxS
      · exact Or.inl (Subtype.ext hxu)
      · exact Or.inr ⟨⟨x, hxS⟩, Finset.mem_univ _, rfl⟩
    · intro _; exact Finset.mem_univ _
  have hu₀_not : u₀ ∉ Finset.univ.map incl := by
    rw [Finset.mem_map]
    simp only [Finset.mem_univ, true_and, not_exists, incl, u₀]
    intro x hx
    exact hu ((Subtype.mk.injEq _ _ _ _).mp hx ▸ x.property)
  have hdeg_u₀ : G_U.degree u₀ = G.partDegree u S := by
    rw [partDegree_def, ← Set.coe_toFinset (G.neighborSet u ∩ S), Set.ncard_coe_finset,
      ← G_U.card_neighborFinset_eq_degree u₀]
    refine Finset.card_bij (fun (x : U) _ ↦ x.val) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    · have hadj : G.Adj u x.val := (mem_neighborFinset G_U u₀ x).mp hx
      have hxS : x.val ∈ S := (Set.mem_insert_iff.mp x.property).resolve_left hadj.ne'
      exact Set.mem_toFinset.mpr ⟨hadj, hxS⟩
    · obtain ⟨hadj, hwS⟩ := Set.mem_toFinset.mp hw
      exact ⟨⟨w, Set.mem_insert_of_mem u hwS⟩,
        (mem_neighborFinset G_U u₀ _).mpr hadj, rfl⟩
  have hdeg_S : ∀ x : S, G_U.degree (incl x) =
      G_S.degree x + (if G.Adj u x.val then 1 else 0) := by
    intro x
    rw [← G_U.card_neighborFinset_eq_degree (incl x), ← G_S.card_neighborFinset_eq_degree x]
    by_cases hadj : G.Adj u x.val
    · have hsub : G_U.neighborFinset (incl x) =
          insert u₀ ((G_S.neighborFinset x).map incl) := by
        ext ⟨y, hy⟩
        rw [Finset.mem_insert, Finset.mem_map]
        constructor
        · intro hyN
          have hxy : G.Adj x.val y := (mem_neighborFinset G_U (incl x) ⟨y, hy⟩).mp hyN
          rcases Set.mem_insert_iff.mp hy with hyu | hyS
          · exact Or.inl (Subtype.ext hyu)
          · exact Or.inr ⟨⟨y, hyS⟩, (mem_neighborFinset G_S x ⟨y, hyS⟩).mpr hxy, rfl⟩
        · rintro (hyu | ⟨⟨z, hzS⟩, hxz, hyz⟩)
          · have hyu' : y = u := congrArg Subtype.val hyu
            exact (mem_neighborFinset G_U (incl x) ⟨y, hy⟩).mpr (hyu' ▸ hadj.symm)
          · have hyz' : y = z := (congrArg Subtype.val hyz).symm
            exact (mem_neighborFinset G_U (incl x) ⟨y, hy⟩).mpr
              (hyz' ▸ (mem_neighborFinset G_S x ⟨z, hzS⟩).mp hxz)
      have hu₀_not' : u₀ ∉ (G_S.neighborFinset x).map incl := by
        rw [Finset.mem_map]
        simp only [mem_neighborFinset, not_exists, not_and, incl, u₀]
        intro z _ hz
        exact hu ((Subtype.mk.injEq _ _ _ _).mp hz ▸ z.property)
      have hite : (if G.Adj u x.val then 1 else 0) = 1 := by simp [hadj]
      rw [hsub, Finset.card_insert_of_notMem hu₀_not', Finset.card_map, hite]
    · have hsub : G_U.neighborFinset (incl x) = (G_S.neighborFinset x).map incl := by
        ext ⟨y, hy⟩
        rw [Finset.mem_map]
        constructor
        · intro hyN
          have hxy : G.Adj x.val y := (mem_neighborFinset G_U (incl x) ⟨y, hy⟩).mp hyN
          have hyu : y ≠ u := fun h ↦ hadj (h ▸ hxy.symm)
          have hyS : y ∈ S := (Set.mem_insert_iff.mp hy).resolve_left hyu
          exact ⟨⟨y, hyS⟩, (mem_neighborFinset G_S x ⟨y, hyS⟩).mpr hxy, rfl⟩
        · rintro ⟨⟨z, hzS⟩, hxz, hyz⟩
          have hyz' : y = z := (congrArg Subtype.val hyz).symm
          exact (mem_neighborFinset G_U (incl x) ⟨y, hy⟩).mpr
            (hyz' ▸ (mem_neighborFinset G_S x ⟨z, hzS⟩).mp hxz)
      have hite : (if G.Adj u x.val then 1 else 0) = 0 := by simp [hadj]
      rw [hsub, Finset.card_map, hite, add_zero]
  have hsum_adj : (∑ x : S, if G.Adj u x.val then 1 else 0) = G.partDegree u S := by
    rw [partDegree_def, ← Set.coe_toFinset (G.neighborSet u ∩ S), Set.ncard_coe_finset]
    have hfilter : (∑ x : S, if G.Adj u x.val then 1 else 0) =
        #(Finset.univ.filter fun x : S ↦ G.Adj u x.val) := by
      rw [Finset.card_filter]
    rw [hfilter]
    refine Finset.card_bij (fun (x : S) _ ↦ x.val)
      (fun x hx ↦ Set.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hx).2, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ let ⟨hadj, hwS⟩ := Set.mem_toFinset.mp hw
        ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
  rw [huniv_U, Finset.sum_insert hu₀_not, Finset.sum_map, hdeg_u₀] at hsum_U
  simp only [hdeg_S] at hsum_U
  rw [Finset.sum_add_distrib, hsum_S, hsum_adj, hcard_U, hcard_S] at hsum_U
  dsimp only [G_U, U, G_S] at hsum_U
  omega

private lemma mem_of_walk_closed {W : Type*} {H : SimpleGraph W} {S : Set W}
    (hclosed : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S) {a b : W} (p : H.Walk a b) (ha : a ∈ S) :
    b ∈ S := by
  induction p with
  | nil => exact ha
  | @cons u v _ huv _ ih => exact ih (hclosed u ha v huv)

private lemma swap_adj_step [Finite V] (hG : G.IsVertexCritical k) (ht : ∀ i, 1 ≤ t i)
    (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t) (hopt : P.IsOptimal)
    (j : Fin p) (hdeg : G.partDegree P.special (P.part j) = t j)
    {y : V} (hy : y ∈ P.part j) (hadj : G.Adj P.special y) :
    ∃ hchi : (G.induce (insert P.special (P.part j \ {y}))).chromaticNumber = t j,
      let P' := P.swap j y hy hchi
      P'.edgeWeight = P.edgeWeight ∧
      G.partDegree y (P'.part j) = t j ∧
      P'.partCompSet j = P.partCompSet j := by
  have := Fintype.ofFinite V
  classical
  let Yj : Set V := insert P.special (P.part j \ {y})
  have hcol_part : ∀ i, (G.induce (P.part i)).Colorable (t i) := fun i ↦
    chromaticNumber_le_iff_colorable.mp (P.chromaticNumber_part i).le
  have hcol_Yj : (G.induce Yj).Colorable (t j) := by
    obtain ⟨c⟩ := hcol_part j
    let nbrSub : Finset V := (G.neighborFinset P.special).filter (· ∈ P.part j \ {y})
    have hy_mem_nbr : y ∈ (G.neighborFinset P.special).filter (· ∈ P.part j) :=
      Finset.mem_filter.mpr ⟨(mem_neighborFinset G P.special y).mpr hadj, hy⟩
    have hsub_erase : nbrSub ⊆ ((G.neighborFinset P.special).filter (· ∈ P.part j)).erase y := by
      intro w hw
      obtain ⟨hw1, hw2, hw3⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨hw3, Finset.mem_filter.mpr ⟨hw1, hw2⟩⟩
    have hnbr_lt : #nbrSub < t j := by
      have h1 := (Finset.card_le_card hsub_erase).trans_lt (Finset.card_erase_lt_of_mem hy_mem_nbr)
      have hcard_eq : #((G.neighborFinset P.special).filter (· ∈ P.part j)) =
          G.partDegree P.special (P.part j) := by
        rw [partDegree_def, ← Set.ncard_coe_finset]
        congr 1
        ext w
        simp [mem_neighborFinset]
      omega
    let used : Finset (Fin (t j)) := nbrSub.attach.image fun w ↦
      c ⟨w.val, (Finset.mem_filter.mp w.property).2.1⟩
    have hused : #used < t j := (Finset.card_image_le.trans_eq Finset.card_attach).trans_lt hnbr_lt
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa using hused : #used < #(Finset.univ : Finset (Fin (t j))))
    refine ⟨Coloring.mk (fun x ↦ if hx : x.val = P.special then c₀
      else c ⟨x.val, ((Set.mem_insert_iff.mp x.property).resolve_left hx).1⟩) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    by_cases hav : a = P.special <;> by_cases hbv : b = P.special
    · exact absurd (hav.trans hbv.symm) (G.ne_of_adj hab)
    · simp only [hav, hbv, ↓reduceDIte]
      intro hEq
      apply hc₀
      exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G P.special b).mpr (hav ▸ hab),
          (Set.mem_insert_iff.mp hb).resolve_left hbv⟩⟩, Finset.mem_attach _ _, hEq.symm⟩
    · simp only [hav, hbv, ↓reduceDIte]
      intro hEq
      apply hc₀
      exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G P.special a).mpr (hbv ▸ hab.symm),
          (Set.mem_insert_iff.mp ha).resolve_left hav⟩⟩, Finset.mem_attach _ _, hEq⟩
    · simp only [hav, hbv, ↓reduceDIte]
      exact c.valid hab
  have hchi_Yj : (G.induce Yj).chromaticNumber = t j := by
    refine le_antisymm hcol_Yj.chromaticNumber_le ?_
    by_contra hlt; push Not at hlt
    obtain ⟨tj', htj'⟩ : ∃ tj', t j = tj' + 1 := ⟨t j - 1, by have := ht j; omega⟩
    rw [htj', Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff,
      chromaticNumber_le_iff_colorable] at hlt
    let t' : Fin p → ℕ := fun i ↦ if i = j then tj' else t i
    have hcolG : G.Colorable (1 + ∑ i : Fin p, t' i) :=
      colorable_of_mozhan_partsS y (P.swapPart j y) (P.swapPart_iUnion_eq j hy) fun i ↦ by
        by_cases hij : i = j
        · subst hij
          rw [MozhanPartition.swapPart_self]
          simpa [t'] using hlt
        · rw [MozhanPartition.swapPart_ne P j y hij]
          simpa [t', hij] using hcol_part i
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hsum_t' : 1 + ∑ i : Fin p, t' i ≤ m := by
      have hsplit : ∑ i : Fin p, t i = t j + ∑ i ∈ Finset.univ.erase j, t i :=
        (Finset.add_sum_erase Finset.univ t (Finset.mem_univ j)).symm
      have hsplit' : ∑ i : Fin p, t' i = t' j + ∑ i ∈ Finset.univ.erase j, t' i :=
        (Finset.add_sum_erase Finset.univ t' (Finset.mem_univ j)).symm
      have ht'_eq : t' j = tj' := by simp [t']
      have hrest : ∑ i ∈ Finset.univ.erase j, t' i = ∑ i ∈ Finset.univ.erase j, t i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [t', (Finset.mem_erase.mp hi).1]
      omega
    have hG' : G.IsVertexCritical (m + 1) := hm ▸ hG
    exact (isVertexCritical_succ_iff_colorable.mp hG').1 (hcolG.mono hsum_t')
  refine ⟨hchi_Yj, ?_⟩
  let P' := P.swap j y hy hchi_Yj
  have hunion : insert P.special (P.part j) = insert y Yj := by
    ext w
    simp only [Yj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hw)
      · exact Or.inr (Or.inl rfl)
      · by_cases hwy : w = y
        · exact Or.inl hwy
        · exact Or.inr (Or.inr ⟨hw, hwy⟩)
    · rintro (rfl | rfl | ⟨hw, _⟩)
      · exact Or.inr hy
      · exact Or.inl rfl
      · exact Or.inr hw
  have hedge_P := ncard_edgeSet_induce_insert G P.special (P.part j) (P.special_notMem j)
  have hedge_P' := ncard_edgeSet_induce_insert G y Yj
    (show y ∉ Yj by simp [Yj, P.ne_special_of_mem_part hy])
  have hedge_eq : (G.induce (insert P.special (P.part j))).edgeSet.ncard =
      (G.induce (insert y Yj)).edgeSet.ncard := by
    rw [hunion]
  have hopt_le : P.edgeWeight ≤ P'.edgeWeight := hopt P'
  have hpj : P'.part j = Yj := P.swap_part_self j y hy hchi_Yj
  have hsplit_P : P.edgeWeight = (G.induce (P.part j)).edgeSet.ncard +
      ∑ i ∈ Finset.univ.erase j, (G.induce (P.part i)).edgeSet.ncard := by
    rw [MozhanPartition.edgeWeight_def]
    exact (Finset.add_sum_erase Finset.univ (fun i ↦ (G.induce (P.part i)).edgeSet.ncard)
      (Finset.mem_univ j)).symm
  have hsplit_P' : P'.edgeWeight = (G.induce Yj).edgeSet.ncard +
      ∑ i ∈ Finset.univ.erase j, (G.induce (P'.part i)).edgeSet.ncard := by
    rw [MozhanPartition.edgeWeight_def, ← hpj]
    exact (Finset.add_sum_erase Finset.univ (fun i ↦ (G.induce (P'.part i)).edgeSet.ncard)
      (Finset.mem_univ j)).symm
  have hrest_P' : ∑ i ∈ Finset.univ.erase j, (G.induce (P'.part i)).edgeSet.ncard =
      ∑ i ∈ Finset.univ.erase j, (G.induce (P.part i)).edgeSet.ncard :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [P.swap_part_ne j y hy hchi_Yj (Finset.mem_erase.mp hi).1]
  have hle_j : (G.induce (P.part j)).edgeSet.ncard ≤ (G.induce Yj).edgeSet.ncard := by omega
  have hge_y : t j ≤ G.partDegree y (P'.part j) := P'.le_partDegree hG ht hsum j
  have hdeg_Yj : G.partDegree y Yj = G.partDegree y (P'.part j) := by rw [hpj]
  have hdeg_y' : G.partDegree y (P'.part j) = t j := by omega
  have hwt_eq : P'.edgeWeight = P.edgeWeight := by omega
  refine ⟨hwt_eq, hdeg_y', ?_⟩
  have hU_eq : insert P'.special (P'.part j) = insert P.special (P.part j) := by
    simpa [P', Yj] using hunion.symm
  ext w
  rw [P.mem_partCompSet_iff j, P'.mem_partCompSet_iff j]
  let fLR : G.induce (insert P'.special (P'.part j)) →g
      G.induce (insert P.special (P.part j)) :=
    { toFun := fun x ↦ ⟨x.val, hU_eq ▸ x.property⟩
      map_rel' := id }
  let fRL : G.induce (insert P.special (P.part j)) →g
      G.induce (insert P'.special (P'.part j)) :=
    { toFun := fun x ↦ ⟨x.val, hU_eq.symm ▸ x.property⟩
      map_rel' := id }
  constructor
  · rintro ⟨hw', ⟨q'⟩⟩
    have hw : w ∈ insert P.special (P.part j) := hU_eq ▸ hw'
    have hadj0 : (G.induce (insert P.special (P.part j))).Adj
        ⟨P.special, Set.mem_insert P.special (P.part j)⟩
        (fLR ⟨P'.special, Set.mem_insert P'.special (P'.part j)⟩) := hadj
    exact ⟨hw, (Adj.reachable hadj0).trans ⟨q'.map fLR⟩⟩
  · rintro ⟨hw, ⟨q⟩⟩
    have hw' : w ∈ insert P'.special (P'.part j) := hU_eq.symm ▸ hw
    have hadj0 : (G.induce (insert P'.special (P'.part j))).Adj
        ⟨P'.special, Set.mem_insert P'.special (P'.part j)⟩
        (fRL ⟨P.special, Set.mem_insert P.special (P.part j)⟩) := hadj.symm
    exact ⟨hw', (Adj.reachable hadj0).trans ⟨q.map fRL⟩⟩

private lemma swap_walk_reach [Finite V] (hG : G.IsVertexCritical k) (ht : ∀ i, 1 ≤ t i)
    (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t) (hopt : P.IsOptimal)
    (j : Fin p) (_hdeg : G.partDegree P.special (P.part j) = t j) :
    ∀ {a b : P.partCompSet j}, (P.partComp j).Walk a b →
      (∃ Pa : G.MozhanPartition t, Pa.special = a.val ∧
        (∀ i, i ≠ j → Pa.part i = P.part i) ∧
        insert a.val (Pa.part j) = insert P.special (P.part j) ∧
        Pa.edgeWeight = P.edgeWeight ∧
        G.partDegree a.val (Pa.part j) = t j ∧
        Pa.partCompSet j = P.partCompSet j) →
      ∃ Pb : G.MozhanPartition t, Pb.special = b.val ∧
        (∀ i, i ≠ j → Pb.part i = P.part i) ∧
        insert b.val (Pb.part j) = insert P.special (P.part j) ∧
        Pb.edgeWeight = P.edgeWeight ∧
        G.partDegree b.val (Pb.part j) = t j ∧
        Pb.partCompSet j = P.partCompSet j := by
  intro a b q
  induction q with
  | nil => exact id
  | @cons a c b hac q' ih =>
    rintro ⟨Pa, ha_sp, ha_other, ha_ins, ha_wt, ha_deg, ha_comp⟩
    apply ih
    have hac_adj : G.Adj Pa.special c.val := ha_sp ▸ hac
    have hc_ne : c.val ≠ Pa.special := hac_adj.ne'
    have hc_mem : c.val ∈ Pa.part j := by
      have hcU : c.val ∈ insert P.special (P.part j) := P.partCompSet_subset_insert j c.property
      rw [← ha_ins] at hcU
      rcases Set.mem_insert_iff.mp hcU with h | h
      · exact absurd (h.trans ha_sp.symm) hc_ne
      · exact h
    have hPa_opt : Pa.IsOptimal := fun Q ↦ ha_wt ▸ hopt Q
    obtain ⟨hchi, hwt', hdeg', hcomp'⟩ :=
      swap_adj_step hG ht hsum Pa hPa_opt j (ha_sp ▸ ha_deg) hc_mem hac_adj
    let Pc := Pa.swap j c.val hc_mem hchi
    refine ⟨Pc, rfl, fun i hij ↦ (Pa.swap_part_ne j c.val hc_mem hchi hij).trans (ha_other i hij),
      ?_, hwt'.trans ha_wt, hdeg', hcomp'.trans ha_comp⟩
    ext w
    have h1 : w ∈ insert c.val (Pc.part j) ↔ w ∈ insert Pa.special (Pa.part j) := by
      simp only [Pc, MozhanPartition.swap_part_self, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | ⟨hw, _⟩)
        · exact Or.inr hc_mem
        · exact Or.inl rfl
        · exact Or.inr hw
      · rintro (rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · by_cases hwc : w = c.val
          · exact Or.inl hwc
          · exact Or.inr (Or.inr ⟨hw, hwc⟩)
    rw [h1, ha_sp, ha_ins]

/-- Part 1 of Mozhan's Swapping Lemma: if `P` is optimal, `G.partDegree P.special (P.part j) =
t j`, and `y ∈ P.partCompSet j \ {P.special}`, then swapping `P.special` with `y` produces a valid
optimal `t`-partition of `G`. -/
theorem MozhanPartition.swapping_is_optimal [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hopt : P.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree P.special (P.part j) = t j) {y : V}
    (hy : y ∈ P.partCompSet j \ {P.special}) :
    ∃ hchi : (G.induce (insert P.special (P.part j \ {y}))).chromaticNumber = t j,
      (P.swap j y (P.sdiff_singleton_partCompSet_subset j hy) hchi).IsOptimal := by
  have hy_mem : y ∈ P.part j := P.sdiff_singleton_partCompSet_subset j hy
  obtain ⟨q⟩ := (P.partComp_connected j) ⟨P.special, P.special_mem_partCompSet j⟩ ⟨y, hy.1⟩
  obtain ⟨Py, hy_sp, hy_other, hy_ins, hy_wt, _, _⟩ :=
    @swap_walk_reach V G k p t _ hG ht hsum P hopt j hdeg
      ⟨P.special, P.special_mem_partCompSet j⟩ ⟨y, hy.1⟩ q
      ⟨P, rfl, fun _ _ ↦ rfl, rfl, rfl, hdeg, rfl⟩
  have hy_sp' : Py.special = y := hy_sp
  have hy_part_eq : Py.part j = insert P.special (P.part j \ {y}) := by
    ext w
    have hnot : y ∉ Py.part j := hy_sp' ▸ Py.special_notMem j
    have hmem_iff : w ∈ Py.part j ↔ w ∈ insert y (Py.part j) ∧ w ≠ y :=
      ⟨fun hw ↦ ⟨Set.mem_insert_of_mem y hw, fun h ↦ hnot (h ▸ hw)⟩,
        fun ⟨hw, hne⟩ ↦ (Set.mem_insert_iff.mp hw).resolve_left hne⟩
    rw [hmem_iff, hy_ins]
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hw, hne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hw, hne⟩
    · rintro (rfl | ⟨hw, hne⟩)
      · exact ⟨Or.inl rfl, fun h ↦ hy.2 (Set.mem_singleton_iff.mpr h.symm)⟩
      · exact ⟨Or.inr hw, hne⟩
  have hchi : (G.induce (insert P.special (P.part j \ {y}))).chromaticNumber = t j := by
    rw [← hy_part_eq]; exact Py.chromaticNumber_part j
  have hPy_eq : Py = P.swap j y hy_mem hchi := by
    ext1
    · exact hy_sp'
    · funext i
      by_cases hij : i = j
      · subst hij; rw [hy_part_eq, P.swap_part_self]
      · rw [hy_other i hij, P.swap_part_ne _ _ _ _ hij]
  refine ⟨hchi, fun Q ↦ ?_⟩
  rw [← hPy_eq, hy_wt]
  exact hopt Q

/-- Convenience wrapper for swapping `P.special` with `y ∈ P.partCompSet j \ {P.special}` when `P`
is optimal and `G.partDegree P.special (P.part j) = t j`. -/
noncomputable def MozhanPartition.swapOfPartComp [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hopt : P.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree P.special (P.part j) = t j) {y : V}
    (hy : y ∈ P.partCompSet j \ {P.special}) : G.MozhanPartition t :=
  P.swap j y (P.sdiff_singleton_partCompSet_subset j hy)
    (P.swapping_is_optimal hG ht hsum hopt j hdeg hy).choose

@[simp]
theorem MozhanPartition.swapOfPartComp_special [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hopt : P.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree P.special (P.part j) = t j) {y : V}
    (hy : y ∈ P.partCompSet j \ {P.special}) :
    (P.swapOfPartComp hG ht hsum hopt j hdeg hy).special = y := rfl

@[simp]
theorem MozhanPartition.swapOfPartComp_part_self [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hopt : P.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree P.special (P.part j) = t j) {y : V}
    (hy : y ∈ P.partCompSet j \ {P.special}) :
    (P.swapOfPartComp hG ht hsum hopt j hdeg hy).part j = insert P.special (P.part j \ {y}) :=
  P.swap_part_self j y _ _

@[simp]
theorem MozhanPartition.swapOfPartComp_part_ne [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hopt : P.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree P.special (P.part j) = t j) {y : V}
    (hy : y ∈ P.partCompSet j \ {P.special}) {i : Fin p} (hij : i ≠ j) :
    (P.swapOfPartComp hG ht hsum hopt j hdeg hy).part i = P.part i :=
  P.swap_part_ne j y _ _ hij

/-- Swapping `P.special` with `y ∈ P.partCompSet j \ {P.special}` via `swapOfPartComp` yields
an optimal partition. -/
theorem MozhanPartition.swapOfPartComp_isOptimal [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hopt : P.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree P.special (P.part j) = t j) {y : V}
    (hy : y ∈ P.partCompSet j \ {P.special}) :
    (P.swapOfPartComp hG ht hsum hopt j hdeg hy).IsOptimal :=
  (P.swapping_is_optimal hG ht hsum hopt j hdeg hy).choose_spec

/-- Part 2 of Mozhan's Swapping Lemma: if `P` is proper and `y ∈ P.partCompSet j \ {P.special}`
is low in `G`, then swapping `P.special` with `y` yields a proper `t`-partition of `G`. -/
theorem MozhanPartition.swapping_is_proper [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hprop : P.IsProper) (j : Fin p) {y : V}
    (hy : y ∈ P.partCompSet j \ {P.special}) (hy_low : G.IsLowVertex y) :
    (P.swapOfPartComp hG ht hsum hprop.isOptimal j
      (P.main_mozhan_lemma_two hG ht hsum hprop.isLowVertex j) hy).IsProper :=
  ⟨P.swapOfPartComp_isOptimal hG ht hsum hprop.isOptimal j
      (P.main_mozhan_lemma_two hG ht hsum hprop.isLowVertex j) hy, hy_low⟩

private def cycleGraphIsoOfEq : ∀ {a b : ℕ}, a = b → cycleGraph a ≃g cycleGraph b
  | _, _, rfl => RelIso.refl _

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b ≤ a then a.val - b.val else n - b.val + a.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.mpr h
  · rw [Fin.val_sub]
    have ha := a.isLt
    have hb := b.isLt
    have hlt : a.val < b.val := lt_of_not_ge h
    rw [Nat.mod_eq_of_lt (by omega)]

private lemma exists_iso_cycleGraph_of_connected_of_isRegularOfDegree_two [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hreg : H.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (cycleGraph (Fintype.card V) ≃g H) := by
  classical
  have hnot_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, _, hcard⟩ :=
      hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨hconn.nonempty.some, trivial⟩
    have hle : H.degree v ≤ 1 := by rw [← ncard_neighborSet]; simpa [neighborSet] using hcard
    have := hreg v; omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨v₀, c, hc⟩ := hnot_acyc
  set m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → V := fun i ↦ c.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hlt : ∀ k : Fin m, k.val < c.support.tail.length := fun k ↦ by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ k : Fin m, c.support.tail[k.val]'(hlt k) = f k := fun k ↦ by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm)))
  have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hf_adj : ∀ i : Fin m, H.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have h0 : f i = c.getVert 0 := by
        simp only [f, hlast, m, Walk.getVert_length, Walk.getVert_zero]
      have h1 : f (i + 1) = c.getVert 1 := by simp only [f, hval_add i, hlast, ↓reduceIte, zero_add]
      rw [h0, h1]; exact c.adj_getVert_succ (by omega)
    · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
      simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
  have hf_adj_prev : ∀ i : Fin m, H.Adj (f i) (f (i - 1)) := fun i ↦ by
    simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
  have hnbr : ∀ (i : Fin m) (w : V), H.Adj (f i) w → w = f (i + 1) ∨ w = f (i - 1) := by
    intro i w hadj
    have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
      have hstep : i + 1 + 1 = i := by rw [hf_inj h, sub_add_cancel]
      have hv := congrArg Fin.val hstep
      rw [hval_add (i + 1), hval_add i] at hv
      split_ifs at hv <;> omega
    have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ H.neighborFinset (f i) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset H _ _).mpr (hf_adj i)
      · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset H _ _).mpr (hf_adj_prev i)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hab])
    have hw : w ∈ ({f (i + 1), f (i - 1)} : Finset V) :=
      heq.symm ▸ (mem_neighborFinset H _ _).mpr hadj
    exact (Finset.mem_insert.mp hw).imp id Finset.mem_singleton.mp
  have hf_surj : Function.Surjective f := fun u ↦ by
    by_contra hu
    obtain ⟨p⟩ := hconn (f 0) u
    have hclosed : ∀ x ∈ Set.range f, ∀ y, H.Adj x y → y ∈ Set.range f := by
      rintro _ ⟨i, rfl⟩ y hxy
      exact (hnbr i y hxy).elim (fun h ↦ ⟨i + 1, h.symm⟩) (fun h ↦ ⟨i - 1, h.symm⟩)
    exact hu (mem_of_walk_closed hclosed p ⟨0, rfl⟩)
  let e : Fin m ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm_card : m = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr e
  refine ⟨hm_card ▸ hm3, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card V = r + 2 := ⟨Fintype.card V - 2, by omega⟩
  let e' : Fin (r + 2) ≃ V := (finCongr (hm_card.trans hr).symm).trans e
  have hadj_iff : ∀ a b : Fin (r + 2),
      H.Adj (e' a) (e' b) ↔ (cycleGraph (r + 2)).Adj a b := by
    intro a b
    let a₀ : Fin m := ⟨a.val, by omega⟩
    let b₀ : Fin m := ⟨b.val, by omega⟩
    have ha₀_eq : finCongr (hm_card.trans hr).symm a = a₀ := Fin.ext rfl
    have hb₀_eq : finCongr (hm_card.trans hr).symm b = b₀ := Fin.ext rfl
    change H.Adj (e (finCongr (hm_card.trans hr).symm a))
        (e (finCongr (hm_card.trans hr).symm b)) ↔ (cycleGraph (r + 2)).Adj a b
    rw [ha₀_eq, hb₀_eq]
    change H.Adj (f a₀) (f b₀) ↔ (cycleGraph (r + 2)).Adj a b
    constructor
    · intro hij
      rcases hnbr a₀ (f b₀) hij with h | h
      · have hval : b₀.val = (a₀ + 1).val := congrArg Fin.val (hf_inj h)
        rw [hval_add a₀] at hval
        have ha_lt : a.val < r + 2 := a.isLt
        have hb_lt : b.val < r + 2 := b.isLt
        have hb_sub : b - a = 1 := Fin.ext (by
          rw [fin_sub_val, Fin.val_one' (r + 2), Nat.mod_eq_of_lt (by omega : 1 < r + 2)]
          dsimp [a₀, b₀] at hval
          split_ifs at hval <;> split_ifs <;> omega)
        exact cycleGraph_adj.mpr (Or.inr hb_sub)
      · have hstep : a₀ = b₀ + 1 := eq_add_of_sub_eq (hf_inj h).symm
        have hval := congrArg Fin.val hstep
        rw [hval_add b₀] at hval
        have ha_lt : a.val < r + 2 := a.isLt
        have hb_lt : b.val < r + 2 := b.isLt
        have ha_sub : a - b = 1 := Fin.ext (by
          rw [fin_sub_val, Fin.val_one' (r + 2), Nat.mod_eq_of_lt (by omega : 1 < r + 2)]
          dsimp [a₀, b₀] at hval
          split_ifs at hval <;> split_ifs <;> omega)
        exact cycleGraph_adj.mpr (Or.inl ha_sub)
    · intro hij
      rcases cycleGraph_adj.mp hij with h | h
      · have hval := congrArg Fin.val h
        rw [fin_sub_val, Fin.val_one' (r + 2), Nat.mod_eq_of_lt (by omega : 1 < r + 2)] at hval
        have ha_lt : a.val < r + 2 := a.isLt
        have hb_lt : b.val < r + 2 := b.isLt
        have ha₀ : a₀ = b₀ + 1 := Fin.ext (by
          rw [hval_add b₀]
          dsimp [a₀, b₀]
          split_ifs at hval <;> split_ifs <;> omega)
        rw [ha₀]; exact (hf_adj b₀).symm
      · have hval := congrArg Fin.val h
        rw [fin_sub_val, Fin.val_one' (r + 2), Nat.mod_eq_of_lt (by omega : 1 < r + 2)] at hval
        have ha_lt : a.val < r + 2 := a.isLt
        have hb_lt : b.val < r + 2 := b.isLt
        have hb₀ : b₀ = a₀ + 1 := Fin.ext (by
          rw [hval_add a₀]
          dsimp [a₀, b₀]
          split_ifs at hval <;> split_ifs <;> omega)
        rw [hb₀]; exact hf_adj a₀
  exact ⟨(cycleGraphIsoOfEq hr).trans ⟨e', @hadj_iff⟩⟩

private lemma isClique_of_connected_of_isRegularOfDegree_one [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hconn : H.Connected) (hreg : H.IsRegularOfDegree 1) :
    H.IsClique Set.univ ∧ Fintype.card V = 2 := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree v₀, hreg v₀])
  have hv01 : H.Adj v₀ v₁ := (mem_neighborFinset H v₀ v₁).mp (hv₁ ▸ Finset.mem_singleton_self v₁)
  obtain ⟨w₁, hw₁⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree v₁, hreg v₁])
  have hv0_mem : v₀ ∈ H.neighborFinset v₁ := (mem_neighborFinset H v₁ v₀).mpr hv01.symm
  rw [hw₁, Finset.mem_singleton] at hv0_mem
  have hv₁_nbr : H.neighborFinset v₁ = {v₀} := hv0_mem ▸ hw₁
  have hclosed : ∀ u ∈ ({v₀, v₁} : Set V), ∀ w, H.Adj u w → w ∈ ({v₀, v₁} : Set V) := by
    intro u hu w huw
    rcases hu with hu | hu
    · rw [hu] at huw
      have : w ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ w).mpr huw
      rw [hv₁, Finset.mem_singleton] at this
      exact Or.inr this
    · rw [Set.mem_singleton_iff] at hu
      rw [hu] at huw
      have : w ∈ H.neighborFinset v₁ := (mem_neighborFinset H v₁ w).mpr huw
      rw [hv₁_nbr, Finset.mem_singleton] at this
      exact Or.inl this
  have huniv : ∀ u : V, u ∈ ({v₀, v₁} : Set V) := fun u ↦ by
    obtain ⟨p⟩ := hconn v₀ u
    exact mem_of_walk_closed hclosed p (Or.inl rfl)
  refine ⟨fun a _ b _ hab ↦ ?_, ?_⟩
  · rcases huniv a with rfl | rfl <;> rcases huniv b with rfl | rfl
    · exact absurd rfl hab
    · exact hv01
    · exact hv01.symm
    · exact absurd rfl hab
  · have hset : (Finset.univ : Finset V) = insert v₀ {v₁} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact huniv u
    rw [← Finset.card_univ, hset, Finset.card_pair hv01.ne]

private lemma isClique_of_connected_of_isRegular_of_not_cliqueFree [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d) (hconn : H.Connected)
    (hreg : H.IsRegularOfDegree d) (hncl : ¬ H.CliqueFree (d + 1)) :
    H.IsClique Set.univ ∧ Fintype.card V = d + 1 := by
  classical
  rw [CliqueFree] at hncl; push Not at hncl
  obtain ⟨S, hS⟩ := hncl
  have hclosed : ∀ u ∈ (S : Set V), ∀ w, H.Adj u w → w ∈ (S : Set V) := by
    intro u hu w huw
    have hsub : S.erase u ⊆ H.neighborFinset u := fun z hz ↦
      (mem_neighborFinset H u z).mpr
        (hS.isClique hu (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1.symm)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem hu, hS.card_eq, H.card_neighborFinset_eq_degree u, hreg u];
          omega)
    exact Finset.mem_of_mem_erase (heq ▸ (mem_neighborFinset H u w).mpr huw)
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [hS.card_eq]; omega : 0 < #S)
  have huniv : ∀ u : V, u ∈ S := fun u ↦ by
    obtain ⟨p⟩ := hconn u₀ u
    exact mem_of_walk_closed hclosed p hu₀
  refine ⟨fun a _ b _ hab ↦ hS.isClique (huniv a) (huniv b) hab, ?_⟩
  have hset : (Finset.univ : Finset V) = S := by
    ext u; simp only [Finset.mem_univ, true_iff]; exact huniv u
  rw [← Finset.card_univ, hset, hS.card_eq]

private lemma cycleGraph_two_mul_colorable_two (q : ℕ) (hq : 2 ≤ q) :
    (cycleGraph (2 * q)).Colorable 2 := by
  obtain ⟨q', hq'⟩ : ∃ q', 2 * q = q' + 2 := ⟨2 * q - 2, by omega⟩
  refine (colorable_congr (cycleGraphIsoOfEq hq')).mpr ?_
  refine ⟨Coloring.mk (fun i : Fin (q' + 2) ↦
      ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro a b hab hEq
  have hval_eq : a.val % 2 = b.val % 2 := congrArg Fin.val hEq
  have ha_lt : a.val < q' + 2 := a.isLt
  have hb_lt : b.val < q' + 2 := b.isLt
  rcases cycleGraph_adj.mp hab with h | h
  · have h1 := congrArg Fin.val h
    rw [fin_sub_val, Fin.val_one' (q' + 2), Nat.mod_eq_of_lt (by omega : 1 < q' + 2)] at h1
    split_ifs at h1 <;> omega
  · have h1 := congrArg Fin.val h
    rw [fin_sub_val, Fin.val_one' (q' + 2), Nat.mod_eq_of_lt (by omega : 1 < q' + 2)] at h1
    split_ifs at h1 <;> omega

/-- Part 3 of Mozhan's Structure Lemma: if `P` is optimal and `G.partDegree P.special (P.part j)
= t j`, then either `P.partCompSet j` induces a `(t j + 1)`-clique in `G`, or `t j = 2` and
`P.partComp j` is isomorphic to an odd cycle `cycleGraph (2 * m + 3)`. -/
theorem MozhanPartition.main_mozhan_lemma_three [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k)
    (P : G.MozhanPartition t) (hopt : P.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree P.special (P.part j) = t j) :
    (G.IsClique (P.partCompSet j) ∧ (P.partCompSet j).ncard = t j + 1) ∨
      (t j = 2 ∧ ∃ m : ℕ, Nonempty (cycleGraph (2 * m + 3) ≃g P.partComp j)) := by
  have := Fintype.ofFinite V
  classical
  have hconn : (P.partComp j).Connected := P.partComp_connected j
  have hreg : (P.partComp j).IsRegularOfDegree (t j) := by
    intro u
    obtain ⟨q⟩ := hconn ⟨P.special, P.special_mem_partCompSet j⟩ u
    obtain ⟨Pu, hu_sp, _, hu_ins, _, hu_deg, hu_comp⟩ :=
      @swap_walk_reach V G k p t _ hG ht hsum P hopt j hdeg
        ⟨P.special, P.special_mem_partCompSet j⟩ u q
        ⟨P, rfl, fun _ _ ↦ rfl, rfl, rfl, hdeg, rfl⟩
    have hdeg_u : (P.partComp j).degree u = G.partDegree u.val (Pu.part j) := by
      rw [partDegree_def, ← Set.coe_toFinset (G.neighborSet u.val ∩ Pu.part j),
        Set.ncard_coe_finset, ← (P.partComp j).card_neighborFinset_eq_degree u]
      refine Finset.card_bij (fun (x : P.partCompSet j) _ ↦ x.val) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
      · have hadj : G.Adj u.val x.val := (mem_neighborFinset (P.partComp j) u x).mp hx
        have hx_ins : x.val ∈ insert u.val (Pu.part j) := by
          rw [hu_ins]; exact P.partCompSet_subset_insert j x.property
        exact Set.mem_toFinset.mpr ⟨hadj, (Set.mem_insert_iff.mp hx_ins).resolve_left hadj.ne'⟩
      · obtain ⟨hadj, hw_part⟩ := Set.mem_toFinset.mp hw
        have hw_comp : w ∈ P.partCompSet j := by
          rw [← hu_comp]
          have hu_sp_mem : u.val ∈ Pu.partCompSet j := hu_sp ▸ Pu.special_mem_partCompSet j
          have hw_ins : w ∈ insert u.val (Pu.part j) := Set.mem_insert_of_mem u.val hw_part
          rw [← hu_sp] at hu_sp_mem hw_ins hadj
          exact Pu.mem_partCompSet_of_adj j hu_sp_mem hw_ins hadj
        exact ⟨⟨w, hw_comp⟩, (mem_neighborFinset (P.partComp j) u _).mpr hadj, rfl⟩
    rw [hdeg_u, hu_deg]
  have hcard_eq : (P.partCompSet j).ncard = Fintype.card (P.partCompSet j) := by
    have h1 : (P.partCompSet j).ncard = #(P.partCompSet j).toFinset := by
      simpa using Set.ncard_coe_finset (P.partCompSet j).toFinset
    exact h1.trans (Set.toFinset_card (P.partCompSet j))
  have hcl_iff : (P.partComp j).IsClique Set.univ ↔ G.IsClique (P.partCompSet j) := by
    constructor
    · intro h a ha b hb hab
      exact h (Set.mem_univ ⟨a, ha⟩) (Set.mem_univ ⟨b, hb⟩)
        (fun h' ↦ hab (congrArg Subtype.val h'))
    · intro h x _ y _ hxy
      exact h x.property y.property (fun h' ↦ hxy (Subtype.ext h'))
  rcases lt_trichotomy (t j) 2 with ht1 | ht2 | ht3
  · have ht1' : t j = 1 := by have := ht j; omega
    obtain ⟨hcl, hcard⟩ := isClique_of_connected_of_isRegularOfDegree_one hconn (ht1' ▸ hreg)
    exact Or.inl ⟨hcl_iff.mp hcl, by omega⟩
  · obtain ⟨h3, ⟨e⟩⟩ :=
      exists_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn (ht2 ▸ hreg)
    have hnot_even : ¬ Even (Fintype.card (P.partCompSet j)) := by
      rintro ⟨q, hq⟩
      have h2q : Fintype.card (P.partCompSet j) = 2 * q := by omega
      have hcol2 : (P.partComp j).Colorable 2 :=
        (cycleGraph_two_mul_colorable_two q (by omega)).of_hom
          ((cycleGraphIsoOfEq h2q.symm).trans e).symm.toRelEmbedding.toRelHom
      have hle := hcol2.chromaticNumber_le
      rw [P.chromaticNumber_partComp hG ht hsum j, ht2] at hle
      exact absurd hle (by decide)
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot_even
    have hm : Fintype.card (P.partCompSet j) = 2 * (r - 1) + 3 := by omega
    exact Or.inr ⟨ht2, r - 1, ⟨(cycleGraphIsoOfEq hm.symm).trans e⟩⟩
  · have hncl : ¬ (P.partComp j).CliqueFree (t j + 1) := by
      intro hcl
      have hcol : (P.partComp j).Colorable (t j) :=
        colorable_of_forall_degree_le_of_cliqueFree ht3 (fun v ↦ (hreg v).le) hcl
      have hle := hcol.chromaticNumber_le
      rw [P.chromaticNumber_partComp hG ht hsum j] at hle
      have : t j + 1 ≤ t j := by exact_mod_cast hle
      omega
    obtain ⟨hcl, hcard⟩ :=
      isClique_of_connected_of_isRegular_of_not_cliqueFree (ht j) hconn hreg hncl
    exact Or.inl ⟨hcl_iff.mp hcl, by omega⟩

/-- **Mozhan's Structure Lemma** (bundling all three parts of `main_mozhan_lemma`). -/
theorem MozhanPartition.main_mozhan_lemma [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hopt : P.IsOptimal) :
    (∀ i, (P.partComp i).chromaticNumber = t i + 1 ∧ t i ≤ G.partDegree P.special (P.part i)) ∧
    (G.IsLowVertex P.special → ∀ i, G.partDegree P.special (P.part i) = t i) ∧
    (∀ i, G.partDegree P.special (P.part i) = t i →
      (G.IsClique (P.partCompSet i) ∧ (P.partCompSet i).ncard = t i + 1) ∨
        (t i = 2 ∧ ∃ m : ℕ, Nonempty (cycleGraph (2 * m + 3) ≃g P.partComp i))) :=
  ⟨P.main_mozhan_lemma_one hG ht hsum,
    P.main_mozhan_lemma_two hG ht hsum,
    P.main_mozhan_lemma_three hG ht hsum hopt⟩

end MozhanMain

end SimpleGraph
