module

public import PaperLib.Combinatorics.Ramsey.StahlMatching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import PaperLib.Combinatorics.SimpleGraph.TutteBerge
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Regular-Target Matching Ramsey Numbers (Faudree–Schelp–Sheehan Theorem)

This module establishes the Tutte–Berge odd-component barrier bridge for matching avoidance,
universal lower bounds for two-color matching Ramsey numbers, and the Faudree–Schelp–Sheehan
(1980) exact formula for `k`-regular target graphs (`1 ≤ k ≤ 6`):

1. **Tutte–Berge odd-component barrier bridge**:
   `SimpleGraph.exists_tutteBerge_oddComponents` derives the induced-component odd-barrier
   inequalities for graphs avoiding `cliqueUnion (fun _ : Fin m ↦ 2)` from
   `SimpleGraph.exists_isTutteBergeOddDecomposition`
   (`PaperLib.Combinatorics.SimpleGraph.TutteBerge`).
2. **Universal matching lower bounds**:
   `SimpleGraph.le_edgeRamseyNumber₂_cliqueUnion_two_add_sub_one` ($|V| + m - 1 \le R(m K_2, G)$
   when every vertex of $G$ has degree $\ge 1$, via $K_{m-1} \vee \overline{K}_{|V|-1}$) and
   `SimpleGraph.le_edgeRamseyNumber₂_cliqueUnion_two_sub_indepNum`
   ($|V| + 2m - \alpha(G) - 1 \le R(m K_2, G)$ when $G$ has an edge, via
   $K_{2m-1} \sqcup \overline{K}_{|V| - \alpha(G) - 1}$).
3. **Faudree–Schelp–Sheehan theorem (1980) for $k$-regular graphs ($1 \le k \le 6$)**:
   `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_of_regular` proves
   $$R(m K_2, G) = \max\bigl(|V| + 2m - \alpha(G) - 1,\; |V| + m - 1\bigr)$$
   for every finite nonempty $k$-regular graph $G$ ($1 \le k \le 6$, $m \ge 1$) directly via
   Tutte–Berge odd-component barrier decompositions, avoiding Brooks' theorem.
4. **Concrete `[Nontrivial]` separation witnesses**:
   `SimpleGraph.exists_nontrivial_regularMatching_witness` exhibits strict regime separations on
   the 3-regular graph $K_{3,3}$ ($R(2 K_2, K_{3,3}) = 7$ with positive/negative `IsEdgeRamsey₂`
   threshold witnesses on `Fin 7` and `Fin 6`) and on the 2-regular cycle $C_5$
   ($R(2 K_2, C_5) = 6$, $R(3 K_2, C_5) = 8$).

## Main declarations

- `SimpleGraph.exists_tutteBerge_oddComponents`:
  Tutte–Berge odd-component barrier corollary for `cliqueUnion (fun _ : Fin m ↦ 2)`.
- `SimpleGraph.le_edgeRamseyNumber₂_cliqueUnion_two_add_sub_one`,
  `SimpleGraph.le_edgeRamseyNumber₂_cliqueUnion_two_sub_indepNum`:
  universal matching Ramsey lower bounds.
- `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_of_regular`:
  Faudree–Schelp–Sheehan exact Ramsey formula for $k$-regular graphs ($1 \le k \le 6$, $1 \le m$).
- `SimpleGraph.exists_nontrivial_regularMatching_witness`:
  concrete nontrivial evaluations and strict branch-separation witnesses.

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 0. Tutte–Berge Odd-Component Barrier Bridge -/

section TutteBergeBridge

private lemma maxMatchingSize_lt_of_not_cliqueUnion_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} (hG : ¬ cliqueUnion (fun _ : Fin m ↦ 2) ⊑ G) :
    G.maxMatchingSize < m := by
  classical
  by_contra! hm_le
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hm_le.trans hMcard.symm.le)
  have hM' : G.IsMatchingSet (M' : Set (Sym2 V)) :=
    ⟨Set.Subset.trans (Finset.coe_subset.mpr hM'sub) hM.1,
      fun _ he₁ _ he₂ hne ↦ hM.2 (hM'sub he₁) (hM'sub he₂) hne⟩
  let e : Fin m ≃ M' := (M'.equivFinOfCardEq hM'card).symm
  let f : Fin m → V := fun i ↦ (Quot.out (e i).val).1
  let g : Fin m → V := fun i ↦ (Quot.out (e i).val).2
  have hmk : ∀ i : Fin m, s(f i, g i) = (e i).val := fun i ↦ Quot.out_eq (e i).val
  have hadj : ∀ i : Fin m, G.Adj (f i) (g i) := fun i ↦ by
    rw [← mem_edgeSet, hmk i]
    exact hM'.1 (e i).property
  have hsym : ∀ {i j : Fin m}, s(f i, g i) = s(f j, g j) → i = j := fun {i j} h ↦
    e.injective (Subtype.ext ((hmk i).symm.trans (h.trans (hmk j))))
  refine hG (cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, hadj⟩)
  · intro i j hij
    exact hsym (hM'.eq_of_mem (hmk i ▸ (e i).property) (hmk j ▸ (e j).property)
      (Sym2.mem_mk_left _ _) (hij ▸ Sym2.mem_mk_left _ _))
  · intro i j hij
    exact hsym (hM'.eq_of_mem (hmk i ▸ (e i).property) (hmk j ▸ (e j).property)
      (Sym2.mem_mk_right _ _) (hij ▸ Sym2.mem_mk_right _ _))
  · intro i j hij
    have heq := hM'.eq_of_mem (hmk i ▸ (e i).property) (hmk j ▸ (e j).property)
      (Sym2.mem_mk_left _ _) (hij ▸ Sym2.mem_mk_right _ _)
    have hij' : i = j := hsym heq
    subst hij'
    exact (hadj i).ne hij

/-- **Tutte–Berge odd-component barrier theorem.** For any finite simple graph `G : SimpleGraph V`
and `1 ≤ m` such that `G` contains no `m`-edge matching `cliqueUnion (fun _ : Fin m ↦ 2)`, there
exists a barrier `S : Finset V` such that every connected component `C` of `G.induce (Sᶜ : Set V)`
satisfies `Odd C.supp.ncard` and
`S.card + ∑ C : (G.induce (Sᶜ : Set V)).ConnectedComponent, (C.supp.ncard - 1) / 2 ≤ m - 1`
(equivalently
`Fintype.card V + S.card ≤ 2 * m - 2 + Fintype.card (G.induce (Sᶜ : Set V)).ConnectedComponent`).
-/
theorem exists_tutteBerge_oddComponents {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (hG : ¬ cliqueUnion (fun _ : Fin m ↦ 2) ⊑ G) :
    ∃ S : Finset V,
      (∀ C : (G.induce (Sᶜ : Set V)).ConnectedComponent, Odd C.supp.ncard) ∧
      S.card + ∑ C : (G.induce (Sᶜ : Set V)).ConnectedComponent, (C.supp.ncard - 1) / 2 ≤
        m - 1 ∧
      Fintype.card V + S.card ≤
        2 * m - 2 + Fintype.card (G.induce (Sᶜ : Set V)).ConnectedComponent := by
  classical
  obtain ⟨B, r, A, hdec⟩ := G.exists_isTutteBergeOddDecomposition
  have hmax : G.maxMatchingSize ≤ m - 1 := by
    have hlt := maxMatchingSize_lt_of_not_cliqueUnion_two hG
    omega
  let H := G.induce (Bᶜ : Set V)
  have hv_notB : ∀ {i : Fin r} {v : V}, v ∈ A i → v ∉ B := fun {i v} hv hvB ↦
    Finset.disjoint_left.mp (hdec.disjoint_B i) hvB hv
  have hrep : ∀ i : Fin r, ∃ v : V, v ∈ A i := fun i ↦
    let ⟨⟨v, hv⟩⟩ := (hdec.connected i).nonempty
    ⟨v, hv⟩
  let toComp : Fin r → H.ConnectedComponent := fun i ↦
    H.connectedComponentMk ⟨(hrep i).choose, hv_notB (hrep i).choose_spec⟩
  have hwalk_stay : ∀ {i : Fin r} {a b : (Bᶜ : Set V)},
      H.Walk a b → a.val ∈ A i → b.val ∈ A i := by
    intro i a b p ha
    induction p with
    | nil => exact ha
    | @cons u v w huv q ih =>
      apply ih
      rcases hdec.cover v.val with hvB | ⟨j, hvj⟩
      · exact (v.property hvB).elim
      · by_cases hij : i = j
        · exact hij ▸ hvj
        · exact ((hdec.no_cross_adj hij ha hvj) huv).elim
  have hwalk_lift : ∀ {i : Fin r} {x y : (A i : Set V)},
      (G.induce (A i : Set V)).Walk x y →
        H.Reachable ⟨x.val, hv_notB x.property⟩ ⟨y.val, hv_notB y.property⟩ := by
    intro i x y p
    induction p with
    | nil => exact .rfl
    | @cons u v w huv q ih =>
      have hadj : H.Adj ⟨u.val, hv_notB u.property⟩ ⟨v.val, hv_notB v.property⟩ := huv
      exact hadj.reachable.trans ih
  have hsupp : ∀ (i : Fin r) (z : (Bᶜ : Set V)), z ∈ (toComp i).supp ↔ z.val ∈ A i := by
    intro i z
    dsimp only [toComp]
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    constructor
    · intro h
      obtain ⟨p⟩ := h.symm
      exact hwalk_stay p (hrep i).choose_spec
    · intro hz
      obtain ⟨p⟩ := (hdec.connected i).preconnected ⟨z.val, hz⟩
        ⟨(hrep i).choose, (hrep i).choose_spec⟩
      exact hwalk_lift p
  have htoComp_inj : Function.Injective toComp := by
    intro i j hij
    obtain ⟨v, hv⟩ := hrep i
    let x : (Bᶜ : Set V) := ⟨v, hv_notB hv⟩
    have hx_j : x.val ∈ A j := (hsupp j x).mp (hij ▸ (hsupp i x).mpr hv)
    by_contra hne
    exact Finset.disjoint_left.mp (hdec.pairwise_disjoint hne) hv hx_j
  have htoComp_surj : Function.Surjective toComp := by
    intro C
    obtain ⟨z, hzC⟩ := C.nonempty_supp
    rcases hdec.cover z.val with hzB | ⟨i, hzi⟩
    · exact (z.property hzB).elim
    · refine ⟨i, ConnectedComponent.supp_injective ?_⟩
      ext w
      have hw1 : w ∈ (toComp i).supp ↔ H.Reachable w z := by
        have hz_i : H.connectedComponentMk z = toComp i :=
          (ConnectedComponent.mem_supp_iff _ _).mp ((hsupp i z).mpr hzi)
        rw [ConnectedComponent.mem_supp_iff, ← hz_i, ConnectedComponent.eq]
      have hw2 : w ∈ C.supp ↔ H.Reachable w z := by
        have hz_C : H.connectedComponentMk z = C := (ConnectedComponent.mem_supp_iff _ _).mp hzC
        rw [ConnectedComponent.mem_supp_iff, ← hz_C, ConnectedComponent.eq]
      exact hw1.trans hw2.symm
  have hsupp_ncard : ∀ i : Fin r, (toComp i).supp.ncard = (A i).card := by
    intro i
    have himg : Subtype.val '' (toComp i).supp = (A i : Set V) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hsupp i z).mp hz
      · intro hv
        exact ⟨⟨v, hv_notB hv⟩, (hsupp i _).mpr hv, rfl⟩
    rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  let eqv : Fin r ≃ H.ConnectedComponent := Equiv.ofBijective toComp ⟨htoComp_inj, htoComp_surj⟩
  have hodd : ∀ C : H.ConnectedComponent, Odd C.supp.ncard := fun C ↦ by
    rw [← eqv.apply_symm_apply C]
    change Odd (toComp (eqv.symm C)).supp.ncard
    rw [hsupp_ncard]
    exact hdec.odd_card _
  have hTB1 : B.card + ∑ C : H.ConnectedComponent, (C.supp.ncard - 1) / 2 ≤ m - 1 := by
    rw [← Equiv.sum_comp eqv (fun C : H.ConnectedComponent ↦ (C.supp.ncard - 1) / 2)]
    simp_rw [show ∀ i : Fin r, (eqv i).supp.ncard = (A i).card from hsupp_ncard]
    rw [hdec.maxMatchingSize_eq]
    exact hmax
  have hcard_eq : Fintype.card (G.induce (Bᶜ : Set V)).ConnectedComponent = r := by
    change Fintype.card H.ConnectedComponent = r
    rw [Fintype.card_congr eqv.symm, Fintype.card_fin]
  have hcomp_sum :
      ∑ i : Fin r, (2 * (((A i).card - 1) / 2) + 1) = ∑ i : Fin r, (A i).card := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨t, ht⟩ := hdec.odd_card i
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hcomp_sum
  have htot := hdec.card_add_sum_card
  have hmatch := hdec.maxMatchingSize_eq
  refine ⟨B, hodd, hTB1, ?_⟩
  rw [hcard_eq]
  omega

end TutteBergeBridge

/-! ### 1. Universal Matching Ramsey Lower Bounds -/

section LowerBounds

private lemma not_cliqueUnion_two_join_top_bot {m k : ℕ} (hm : 1 ≤ m) :
    ¬ cliqueUnion (fun _ : Fin m ↦ 2) ⊑
      ((⊤ : SimpleGraph (Fin (m - 1))).join (⊥ : SimpleGraph (Fin k))) := by
  classical
  intro hcont; rw [cliqueUnion_two_isContained_iff] at hcont
  rcases hcont with ⟨f, g, hf, hg, hfg, hadj⟩
  have hhit : ∀ i : Fin m, ∃ a : Fin (m - 1), f i = .inl a ∨ g i = .inl a := fun i ↦ by
    cases hfi : f i with
    | inl a => exact ⟨a, Or.inl rfl⟩
    | inr b => cases hgi : g i with
      | inl a => exact ⟨a, Or.inr rfl⟩
      | inr b' => have hi := hadj i; rw [hfi, hgi, join_adj_inr, bot_adj] at hi; exact False.elim hi
  let φ : Fin m → Fin (m - 1) := fun i ↦ (hhit i).choose
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    rcases (hhit i).choose_spec with hi | hi <;> rcases (hhit j).choose_spec with hj | hj
    · exact hf (hi.trans (congrArg Sum.inl hij |>.trans hj.symm))
    · exact False.elim (hfg i j (hi.trans (congrArg Sum.inl hij |>.trans hj.symm)))
    · exact False.elim (hfg j i (hj.trans (congrArg Sum.inl hij.symm |>.trans hi.symm)))
    · exact hg (hi.trans (congrArg Sum.inl hij |>.trans hj.symm))
  have hcard := Fintype.card_le_of_injective φ hφ_inj; simp only [Fintype.card_fin] at hcard; omega

private lemma not_cliqueUnion_two_sum_top_bot {m k : ℕ} (hm : 1 ≤ m) :
    ¬ cliqueUnion (fun _ : Fin m ↦ 2) ⊑
      ((⊤ : SimpleGraph (Fin (2 * m - 1))) ⊕g (⊥ : SimpleGraph (Fin k))) := by
  rintro ⟨c⟩
  have hleft : ∀ x : Σ _ : Fin m, Fin 2, ∃ a : Fin (2 * m - 1), c x = .inl a := fun ⟨i, b⟩ ↦ by
    cases hx : c ⟨i, b⟩ with
    | inl a => exact ⟨a, rfl⟩
    | inr d =>
      have hp : (cliqueUnion (fun _ : Fin m ↦ 2)).Adj ⟨i, b⟩ ⟨i, 1 - b⟩ := by
        rw [cliqueUnion_adj_mk_self]; fin_cases b <;> decide
      have hadj : ((⊤ : SimpleGraph (Fin (2 * m - 1))) ⊕g (⊥ : SimpleGraph (Fin k))).Adj
          (c ⟨i, b⟩) (c ⟨i, 1 - b⟩) := c.toHom.map_adj hp
      rw [hx] at hadj; cases hy : c ⟨i, 1 - b⟩ <;> simp [hy] at hadj
  let φ : (Σ _ : Fin m, Fin 2) → Fin (2 * m - 1) := fun x ↦ (hleft x).choose
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ c.injective
    ((hleft x).choose_spec.trans (congrArg Sum.inl hxy |>.trans (hleft y).choose_spec.symm))
  have h2m : Fintype.card (Σ _ : Fin m, Fin 2) = 2 * m := by
    rw [Fintype.card_sigma]; simp [mul_comm]
  have hcard := Fintype.card_le_of_injective φ hφ_inj; rw [h2m, Fintype.card_fin] at hcard; omega

/-- Universal lower bound `|V| + m - 1 ≤ R(m K_2, G)` for any finite nonempty graph `G` in which
every vertex has degree at least `1`, witnessed by `K_{m - 1} ∨ \overline{K}_{|V| - 1}`. -/
theorem le_edgeRamseyNumber₂_cliqueUnion_two_add_sub_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hdeg : ∀ v : V, ∃ w : V, G.Adj v w) :
    Fintype.card V + m - 1 ≤ edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) G := by
  let F : SimpleGraph (Fin (m - 1) ⊕ Fin (Fintype.card V - 1)) :=
    (⊤ : SimpleGraph (Fin (m - 1))).join (⊥ : SimpleGraph (Fin (Fintype.card V - 1)))
  have hF : ¬ cliqueUnion (fun _ : Fin m ↦ 2) ⊑ F := not_cliqueUnion_two_join_top_bot hm
  have hFc : ¬ G ⊑ Fᶜ := by
    rintro ⟨c⟩; let fc : V → Fin (m - 1) ⊕ Fin (Fintype.card V - 1) := c
    have hFc_eq : Fᶜ =
        (⊥ : SimpleGraph (Fin (m - 1))) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) := by
      simp [F, compl_join_eq_sum_compl]
    have hright : ∀ v : V, ∃ b : Fin (Fintype.card V - 1), fc v = .inr b := fun v ↦ by
      obtain ⟨w, hvw⟩ := hdeg v
      have hadj : Fᶜ.Adj (fc v) (fc w) := c.toHom.map_adj hvw; rw [hFc_eq] at hadj
      cases hcv : fc v with
      | inr b => exact ⟨b, rfl⟩
      | inl a => rw [hcv] at hadj; cases hcw : fc w <;> simp [hcw] at hadj
    let φ : V → Fin (Fintype.card V - 1) := fun v ↦ (hright v).choose
    have hφ_inj : Function.Injective φ := fun u v huv ↦ c.injective
      ((hright u).choose_spec.trans (congrArg Sum.inr huv |>.trans (hright v).choose_spec.symm))
    have hcard := Fintype.card_le_of_injective φ hφ_inj; rw [Fintype.card_fin] at hcard
    have hpos : 0 < Fintype.card V := Fintype.card_pos; omega
  have hlt := lt_edgeRamseyNumber₂_of_avoid hF hFc
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hlt
  have hpos : 0 < Fintype.card V := Fintype.card_pos; omega

/-- Universal lower bound `|V| + 2 * m - G.indepNum - 1 ≤ R(m K_2, G)` for any finite graph `G`
containing at least one edge, witnessed by `K_{2m - 1} ⊔ \overline{K}_{|V| - \alpha(G) - 1}`. -/
theorem le_edgeRamseyNumber₂_cliqueUnion_two_sub_indepNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hedge : ∃ u v : V, G.Adj u v) :
    Fintype.card V + 2 * m - G.indepNum - 1 ≤
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) G := by
  classical
  obtain ⟨u₀, v₀, huv₀⟩ := hedge
  have hα_lt : G.indepNum < Fintype.card V := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hnot_both : u₀ ∉ I ∨ v₀ ∉ I := by
      by_contra hboth; push Not at hboth
      exact hI.isIndepSet hboth.1 hboth.2 (G.ne_of_adj huv₀) huv₀
    have hlt_univ : I.card < (Finset.univ : Finset V).card := by
      rcases hnot_both with hu | hv
      · exact Finset.card_lt_card ⟨Finset.subset_univ I, fun h ↦ hu (h (Finset.mem_univ u₀))⟩
      · exact Finset.card_lt_card ⟨Finset.subset_univ I, fun h ↦ hv (h (Finset.mem_univ v₀))⟩
    rwa [hI.card_eq, Finset.card_univ] at hlt_univ
  let k : ℕ := Fintype.card V - G.indepNum - 1
  let F : SimpleGraph (Fin (2 * m - 1) ⊕ Fin k) :=
    (⊤ : SimpleGraph (Fin (2 * m - 1))) ⊕g (⊥ : SimpleGraph (Fin k))
  have hF : ¬ cliqueUnion (fun _ : Fin m ↦ 2) ⊑ F := not_cliqueUnion_two_sum_top_bot hm
  have hFc : ¬ G ⊑ Fᶜ := by
    rintro ⟨c⟩; let fc : V → Fin (2 * m - 1) ⊕ Fin k := c
    have hFc_eq : Fᶜ = (⊥ : SimpleGraph (Fin (2 * m - 1))).join (⊤ : SimpleGraph (Fin k)) := by
      simp [F, compl_sum_eq_join_compl]
    let IL : Finset V := Finset.univ.filter fun v ↦ (fc v).isLeft = true
    let IR : Finset V := Finset.univ.filter fun v ↦ ¬ (fc v).isLeft = true
    have hIL_indep : G.IsIndepSet (IL : Set V) := fun x hx y hy _ hadj ↦ by
      have hxL := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyL := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hcadj : Fᶜ.Adj (fc x) (fc y) := c.toHom.map_adj hadj; rw [hFc_eq] at hcadj
      cases hcx : fc x with
      | inr _ => simp [hcx] at hxL
      | inl a => cases hcy : fc y with
        | inr _ => simp [hcy] at hyL
        | inl b => rw [hcx, hcy, join_adj_inl, bot_adj] at hcadj; exact hcadj
    have hIL_card : IL.card ≤ G.indepNum := hIL_indep.card_le_indepNum
    have hright : ∀ v ∈ IR, ∃ b : Fin k, fc v = .inr b := fun v hv ↦ by
      have hvR := (Finset.mem_filter.mp hv).2
      cases hcv : fc v with | inl _ => simp [hcv] at hvR | inr b => exact ⟨b, rfl⟩
    have hIR_card : IR.card ≤ k := by
      let φ : IR → Fin k := fun v ↦ (hright v.val v.property).choose
      have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext (c.injective
        ((hright x.val x.property).choose_spec.trans (congrArg Sum.inr hxy |>.trans
          (hright y.val y.property).choose_spec.symm)))
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
    have hpart : IL.card + IR.card = Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun v ↦ (fc v).isLeft = true)
    omega
  have hlt := lt_edgeRamseyNumber₂_of_avoid hF hFc
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hlt; omega

end LowerBounds

/-! ### 2. Faudree–Schelp–Sheehan Theorem for `k`-Regular Graphs (`1 ≤ k ≤ 6`) -/

section RegularMatchingRamsey

private lemma card_fin_filter_Ico {r a b : ℕ} (hab : a ≤ b) (hbr : b ≤ r) :
    (Finset.univ.filter fun i : Fin r ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  refine (Finset.card_bij (fun i _ ↦ (⟨i.val - a, by
      have := (Finset.mem_filter.mp (by assumption :
        i ∈ Finset.univ.filter fun i : Fin r ↦ a ≤ i.val ∧ i.val < b)).2; omega⟩ : Fin (b - a)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro i hi j hj hEq
    have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2
    exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
  · intro j _
    exact ⟨⟨j.val + a, by have := j.isLt; omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := j.isLt; dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩

private lemma card_fin_filter_ge {r k : ℕ} (hk : k ≤ r) :
    (Finset.univ.filter fun i : Fin r ↦ k ≤ i.val).card = r - k := by
  have heq : (Finset.univ.filter fun i : Fin r ↦ k ≤ i.val) =
      Finset.univ.filter fun i : Fin r ↦ k ≤ i.val ∧ i.val < r := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
    exact fun _ ↦ i.isLt
  rw [heq, card_fin_filter_Ico hk le_rfl]

private lemma sum_fin_lt_succ {r : ℕ} (f : Fin r → ℕ) {k : ℕ} (hk : k + 1 ≤ r) :
    (∑ i : Fin r, if i.val < k + 1 then f i else 0) =
      (∑ i : Fin r, if i.val < k then f i else 0) + f ⟨k, hk⟩ := by
  let i₀ : Fin r := ⟨k, hk⟩
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun i : Fin r ↦ if i.val < k + 1 then f i else 0) (Finset.mem_univ i₀)).symm
  have hi₀ : (if i₀.val < k + 1 then f i₀ else 0) = f i₀ := by simp [i₀]
  have h0 : (if i₀.val < k then f i₀ else 0) = 0 := by simp [i₀]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (if i.val < k + 1 then f i else 0) =
      ∑ i : Fin r, if i.val < k then f i else 0 := by
    calc ∑ i ∈ Finset.univ.erase i₀, (if i.val < k + 1 then f i else 0)
        = ∑ i ∈ Finset.univ.erase i₀, (if i.val < k then f i else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            split_ifs <;> first | rfl | omega
      _ = (if i₀.val < k then f i₀ else 0) +
            ∑ i ∈ Finset.univ.erase i₀, (if i.val < k then f i else 0) := by rw [h0, zero_add]
      _ = ∑ i : Fin r, if i.val < k then f i else 0 := Finset.add_sum_erase Finset.univ
            (fun i : Fin r ↦ if i.val < k then f i else 0) (Finset.mem_univ i₀)
  rw [h1, hi₀, hrest, add_comm]

private lemma sum_fin_lt_zero_split {r : ℕ} (f : Fin r → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (∑ i : Fin r, if i.val < k then f i else 0) =
      f ⟨0, by omega⟩ + ∑ i : Fin r, if 0 < i.val ∧ i.val < k then f i else 0 := by
  let i0 : Fin r := ⟨0, by omega⟩
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun i : Fin r ↦ if i.val < k then f i else 0) (Finset.mem_univ i0)).symm
  have hv0 : (if i0.val < k then f i0 else 0) = f i0 := by have hlt : i0.val < k := hk1; simp [hlt]
  have hz0 : (if 0 < i0.val ∧ i0.val < k then f i0 else 0) = 0 := by simp [i0]
  rw [h1, hv0]; congr 1
  calc ∑ i ∈ Finset.univ.erase i0, (if i.val < k then f i else 0)
      = ∑ i ∈ Finset.univ.erase i0, (if 0 < i.val ∧ i.val < k then f i else 0) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          split_ifs <;> first | rfl | omega
    _ = (if 0 < i0.val ∧ i0.val < k then f i0 else 0) +
          ∑ i ∈ Finset.univ.erase i0, (if 0 < i.val ∧ i.val < k then f i else 0) := by
        rw [hz0, zero_add]
    _ = ∑ i : Fin r, if 0 < i.val ∧ i.val < k then f i else 0 := Finset.add_sum_erase Finset.univ
          (fun i : Fin r ↦ if 0 < i.val ∧ i.val < k then f i else 0) (Finset.mem_univ i0)

private lemma isContained_compl_of_partition {V : Type*} [Fintype V] {G : SimpleGraph V}
    {N r : ℕ} {F : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (e : Fin r ≃ (F.induce (Sᶜ : Set (Fin N))).ConnectedComponent) (part : V → Fin r)
    (hindep : ∀ i : Fin r, G.IsIndepSet {v : V | part v = i})
    (hcard : ∀ i : Fin r, (Finset.univ.filter (fun v ↦ part v = i)).card ≤ (e i).supp.ncard) :
    G ⊑ Fᶜ := by
  classical
  let H := F.induce (Sᶜ : Set (Fin N))
  have hfit : ∀ i : Fin r, Fintype.card {v : V // part v = i} ≤ Fintype.card (e i).supp :=
    fun i ↦ by
      rw [Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hcard i
  let φ : ∀ i : Fin r, {v : V // part v = i} ↪ (e i).supp :=
    fun i ↦ (Function.Embedding.nonempty_of_card_le (hfit i)).some
  let fH : V → (Sᶜ : Set (Fin N)) := fun v ↦ (φ (part v) ⟨v, rfl⟩).val
  let f : V → Fin N := fun v ↦ (fH v).val
  have hcomp_eq : ∀ u : V, H.connectedComponentMk (fH u) = e (part u) := fun u ↦
    (ConnectedComponent.mem_supp_iff (e (part u)) (fH u)).mp (φ (part u) ⟨u, rfl⟩).property
  have hf_aux : ∀ {i j : Fin r} {x : {w : V // part w = i}} {y : {w : V // part w = j}},
      (φ i x).val = (φ j y).val → x.val = y.val := fun {i j x y} hxy ↦ by
    have hij : i = j := e.injective
      (ConnectedComponent.eq_of_common_vertex (φ i x).property (hxy ▸ (φ j y).property))
    subst hij; exact congrArg Subtype.val ((φ i).injective (Subtype.ext hxy))
  have hf_inj : Function.Injective f := fun _ _ huv ↦ hf_aux (Subtype.ext huv)
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩⟩
  refine (F.compl_adj (f u) (f v)).mpr ⟨hf_inj.ne (G.ne_of_adj huv), fun hadjF ↦ ?_⟩
  have hadjH : H.Adj (fH u) (fH v) := hadjF
  have hp : part u = part v := e.injective
    ((hcomp_eq u).symm.trans ((ConnectedComponent.sound hadjH.reachable).trans (hcomp_eq v)))
  exact hindep (part u) rfl hp.symm (G.ne_of_adj huv) huv

private lemma exists_partition_of_sum_le {V : Type*} {r : ℕ} (hr : 1 ≤ r) (cap : Fin r → ℕ) :
    ∀ r₀ : ℕ, r₀ ≤ r → ∀ A : Finset V,
      A.card ≤ (∑ i : Fin r, if i.val < r₀ then cap i else 0) →
      ∃ p : V → Fin r,
        (∀ a ∈ A, (p a).val < r₀) ∧ (∀ i : Fin r, (A.filter (fun a ↦ p a = i)).card ≤ cap i) := by
  classical
  intro r₀
  induction r₀ with
  | zero =>
    intro _ A hA
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, Nat.le_zero,
      Finset.card_eq_zero] at hA
    subst hA; exact ⟨fun _ ↦ ⟨0, hr⟩, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha), by simp⟩
  | succ r₀ ih =>
    intro hr₀ A hA; let i₀ : Fin r := ⟨r₀, hr₀⟩; rw [sum_fin_lt_succ cap hr₀] at hA
    obtain ⟨B, hBA, hBk⟩ := Finset.exists_subset_card_eq (min_le_left A.card (cap i₀))
    have hrem : (A \ B).card ≤ ∑ i : Fin r, if i.val < r₀ then cap i else 0 := by
      rw [Finset.card_sdiff_of_subset hBA, hBk]; dsimp only [i₀] at *; omega
    obtain ⟨p', hp'_lt, hp'_card⟩ := ih (Nat.le_of_succ_le hr₀) (A \ B) hrem
    refine ⟨fun a ↦ if a ∈ B then i₀ else p' a, fun a ha ↦ ?_, fun i ↦ ?_⟩
    · by_cases haB : a ∈ B
      · simp [haB, i₀]
      · simpa [haB] using Nat.lt_succ_of_lt (hp'_lt a (Finset.mem_sdiff.mpr ⟨ha, haB⟩))
    · by_cases hi : i = i₀
      · subst hi
        have hsub : A.filter (fun a ↦ (if a ∈ B then i₀ else p' a) = i₀) ⊆ B := fun a ha ↦ by
          rcases Finset.mem_filter.mp ha with ⟨haA, hpa⟩; by_contra haB
          simp only [haB, ↓reduceIte] at hpa
          have hlt := hp'_lt a (Finset.mem_sdiff.mpr ⟨haA, haB⟩)
          rw [hpa] at hlt; exact Nat.lt_irrefl r₀ hlt
        exact (Finset.card_le_card hsub).trans (hBk ▸ min_le_right _ _)
      · have hsub : A.filter (fun a ↦ (if a ∈ B then i₀ else p' a) = i) ⊆
            (A \ B).filter (fun a ↦ p' a = i) := fun a ha ↦ by
          rcases Finset.mem_filter.mp ha with ⟨haA, hpa⟩
          have haB : a ∉ B := fun hB ↦ by simp [hB] at hpa; exact hi hpa.symm
          simp only [haB, ↓reduceIte] at hpa
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, haB⟩, hpa⟩
        exact (Finset.card_le_card hsub).trans (hp'_card i)

private lemma isContained_compl_of_split_partition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N r r₀ : ℕ} {F : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (e : Fin r ≃ (F.induce (Sᶜ : Set (Fin N))).ConnectedComponent)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (p_I : V → Fin r)
    (hpI_lt : ∀ a ∈ I, (p_I a).val < r₀)
    (hpI_card : ∀ i : Fin r, (I.filter (fun a ↦ p_I a = i)).card ≤ (e i).supp.ncard)
    (p_R : ↥((Finset.univ \ I : Finset V) : Set V) → Fin r) (hpR_ge : ∀ b, r₀ ≤ (p_R b).val)
    (hpR_indep : ∀ i : Fin r, r₀ ≤ i.val →
      (G.induce ((Finset.univ \ I : Finset V) : Set V)).IsIndepSet {b | p_R b = i})
    (hpR_card : ∀ i : Fin r, r₀ ≤ i.val →
      (Finset.univ.filter (fun b ↦ p_R b = i)).card ≤ (e i).supp.ncard) : G ⊑ Fᶜ := by
  let R : Finset V := Finset.univ \ I
  let part : V → Fin r := fun v ↦
    if hv : v ∈ I then p_I v else p_R ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hnotI : ∀ {v : V} {i : Fin r}, r₀ ≤ i.val → part v = i → v ∉ I :=
    fun {v _} hir hpv hvI ↦ by
      simp only [part, hvI, ↓reduceDIte] at hpv; have := hpI_lt v hvI; omega
  refine isContained_compl_of_partition e part (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hi : i.val < r₀
    · intro u hu v hv hne hadjG; have hpu : part u = i := hu; have hpv : part v = i := hv
      have huI : u ∈ I := by
        by_contra hu'; simp only [part, hu', ↓reduceDIte] at hpu
        have hge := hpR_ge ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu'⟩⟩
        rw [hpu] at hge; omega
      have hvI : v ∈ I := by
        by_contra hv'; simp only [part, hv', ↓reduceDIte] at hpv
        have hge := hpR_ge ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv'⟩⟩
        rw [hpv] at hge; omega
      exact hI huI hvI hne hadjG
    · have hir : r₀ ≤ i.val := not_lt.mp hi
      intro u hu v hv huv hadjG; have hpu : part u = i := hu; have hpv : part v = i := hv
      have huI := hnotI hir hpu; have hvI := hnotI hir hpv
      have huR : p_R ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩⟩ = i := by
        simpa only [part, huI, ↓reduceDIte] using hpu
      have hvR : p_R ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩⟩ = i := by
        simpa only [part, hvI, ↓reduceDIte] using hpv
      exact hpR_indep i hir huR hvR (fun h ↦ huv (congrArg Subtype.val h)) hadjG
  · by_cases hi : i.val < r₀
    · have hsub : Finset.univ.filter (fun v ↦ part v = i) ⊆ I.filter (fun v ↦ p_I v = i) :=
        fun v hv ↦ by
          have hpv := (Finset.mem_filter.mp hv).2
          by_cases hvI : v ∈ I
          · exact Finset.mem_filter.mpr ⟨hvI, by simpa [part, hvI] using hpv⟩
          · simp only [part, hvI, ↓reduceDIte] at hpv
            have hge := hpR_ge ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩⟩
            rw [hpv] at hge; omega
      exact (Finset.card_le_card hsub).trans (hpI_card i)
    · have hir : r₀ ≤ i.val := not_lt.mp hi
      let φ : {v : V // part v = i} → {b : ↥(R : Set V) // p_R b = i} := fun v ↦
        have hvI : v.val ∉ I := hnotI hir v.property
        ⟨⟨v.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.val, hvI⟩⟩,
          by simpa only [part, hvI, ↓reduceDIte] using v.property⟩
      have hφ_inj : Function.Injective φ := fun u v huv ↦ Subtype.ext
        (congrArg (fun z : {b : ↥(R : Set V) // p_R b = i} ↦ z.val.val) huv)
      have hcard := Fintype.card_le_of_injective φ hφ_inj
      rw [Fintype.card_subtype, Fintype.card_subtype] at hcard; exact hcard.trans (hpR_card i hir)

private lemma degree_induce_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Finset V) (w : (R : Set V)) :
    (G.induce (R : Set V)).degree w = (G.neighborFinset w.val ∩ R).card := by
  let GR := G.induce (R : Set V); rw [← GR.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset w.val x.val).mpr ((GR.mem_neighborFinset w x).mp hx), x.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ by
      rcases Finset.mem_inter.mp hy with ⟨hyG, hyR⟩
      exact ⟨⟨y, hyR⟩, (GR.mem_neighborFinset w ⟨y, hyR⟩).mpr
        ((G.mem_neighborFinset w.val y).mp hyG), rfl⟩)

private lemma regular_bipartite_double_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : ∀ v : V, G.degree v = k)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    k * I.card + 2 * (G.induce ((Finset.univ \ I : Finset V) : Set V)).edgeFinset.card =
      k * (Finset.univ \ I).card := by
  let R : Finset V := Finset.univ \ I; let GR := G.induce (R : Set V)
  have hI_nb : ∀ v ∈ I, G.neighborFinset v ∩ R = G.neighborFinset v := fun v hv ↦
    Finset.inter_eq_left.mpr fun w hw ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwI ↦
      have hadj := (G.mem_neighborFinset v w).mp hw; hI hv hwI hadj.ne hadj⟩
  have hsum_I : ∑ v ∈ I, (G.neighborFinset v ∩ R).card = k * I.card := by
    calc ∑ v ∈ I, (G.neighborFinset v ∩ R).card = ∑ v ∈ I, G.degree v :=
          Finset.sum_congr rfl fun v hv ↦ by rw [hI_nb v hv, G.card_neighborFinset_eq_degree]
      _ = k * I.card := by
          rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble :
      ∑ v ∈ I, (G.neighborFinset v ∩ R).card = ∑ w ∈ R, (G.neighborFinset w ∩ I).card := by
    have hL : ∀ v ∈ I, (G.neighborFinset v ∩ R).card = ∑ w ∈ R, if G.Adj v w then 1 else 0 :=
      fun v _ ↦ by rw [show G.neighborFinset v ∩ R = R.filter (G.Adj v) by
        ext w; simp [Finset.mem_inter, G.mem_neighborFinset, and_comm], Finset.card_filter]
    have hR : ∀ w ∈ R, (G.neighborFinset w ∩ I).card = ∑ v ∈ I, if G.Adj w v then 1 else 0 :=
      fun w _ ↦ by rw [show G.neighborFinset w ∩ I = I.filter (G.Adj w) by
        ext v; simp [Finset.mem_inter, G.mem_neighborFinset, and_comm], Finset.card_filter]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
  have hdeg_split : ∀ w ∈ R,
      (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ R).card = k := fun w _ ↦ by
    have hdisj : Disjoint (G.neighborFinset w ∩ I) (G.neighborFinset w ∩ R) :=
      (Finset.disjoint_sdiff (s := I) (t := Finset.univ)).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have hunion : G.neighborFinset w ∩ I ∪ G.neighborFinset w ∩ R = G.neighborFinset w := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_sdiff,
        Finset.mem_univ, true_and, R]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree, hreg w]
  have hsum_R : ∑ w ∈ R, (G.neighborFinset w ∩ R).card = 2 * GR.edgeFinset.card := by
    calc ∑ w ∈ R, (G.neighborFinset w ∩ R).card
        = ∑ w : (R : Set V), (G.neighborFinset w.val ∩ R).card :=
          (Finset.sum_coe_sort R (fun w ↦ (G.neighborFinset w ∩ R).card)).symm
      _ = ∑ w : (R : Set V), GR.degree w :=
          Finset.sum_congr rfl fun w _ ↦ (degree_induce_eq_card_inter R w).symm
      _ = 2 * GR.edgeFinset.card := GR.sum_degrees_eq_twice_card_edges
  have htot := Finset.sum_congr rfl hdeg_split
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← hdouble, hsum_I,
    hsum_R] at htot; exact htot

private lemma sum_sq_le_sq_sum {ι : Type*} (S : Finset ι) (d : ι → ℕ) :
    ∑ a ∈ S, d a ^ 2 ≤ (∑ a ∈ S, d a) ^ 2 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; omega

private lemma sum_sq_sub_sq_ge_two_mul_pred {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (hS : 2 ≤ S.card) (hd : ∀ a ∈ S, 1 ≤ d a) :
    2 * (∑ a ∈ S, d a - 1) + ∑ a ∈ S, d a ^ 2 ≤ (∑ a ∈ S, d a) ^ 2 := by
  classical
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let R₁ := ∑ a ∈ S.erase b₀, d a
  have hS_er : 1 ≤ (S.erase b₀).card := by have := Finset.card_erase_add_one hb₀; omega
  have hR₁ : 1 ≤ R₁ := by
    calc 1 ≤ (S.erase b₀).card := hS_er
      _ = ∑ _ ∈ S.erase b₀, 1 := by simp
      _ ≤ ∑ a ∈ S.erase b₀, d a := Finset.sum_le_sum fun a ha ↦ hd a (Finset.mem_of_mem_erase ha)
  have hdb₀ : 1 ≤ d b₀ := hd b₀ hb₀
  have hsplit1 : ∑ a ∈ S, d a = d b₀ + R₁ := (Finset.add_sum_erase S d hb₀).symm
  have hsplit2 : ∑ a ∈ S, d a ^ 2 = d b₀ ^ 2 + ∑ a ∈ S.erase b₀, d a ^ 2 :=
    (Finset.add_sum_erase S (fun a ↦ d a ^ 2) hb₀).symm
  have hsq : ∑ a ∈ S.erase b₀, d a ^ 2 ≤ R₁ ^ 2 := sum_sq_le_sq_sum (S.erase b₀) d
  have hmul : d b₀ + R₁ ≤ d b₀ * R₁ + 1 := by
    have : (0 : ℤ) ≤ ((d b₀ : ℤ) - 1) * ((R₁ : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    exact_mod_cast (by linarith : (d b₀ : ℤ) + R₁ ≤ d b₀ * R₁ + 1)
  have h2mul : 2 * (d b₀ + R₁ - 1) ≤ 2 * d b₀ * R₁ := by rw [mul_assoc]; omega
  rw [hsplit1, hsplit2, add_sq]; omega

private lemma regular_subcase_B2_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hreg : ∀ v : V, G.degree v = k) {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V))
    (hI_card : I.card = G.indepNum) {q' : ℕ} (hq'1 : 1 ≤ q') (hq'_alpha : 3 * q' + 1 ≤ I.card)
    (hno : ¬ cliqueUnion (fun _ : Fin q' ↦ 2) ⊑
      (G.induce ((Finset.univ \ I : Finset V) : Set V))ᶜ) : False := by
  classical
  let R : Finset V := Finset.univ \ I; let GR := G.induce (R : Set V)
  have hR_fintype : Fintype.card (R : Set V) = R.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hGR_deg : ∀ v : (R : Set V), GR.degree v ≤ k - 1 := fun v ↦ by
    have hnb_I : 1 ≤ (G.neighborFinset v.val ∩ I).card := by
      by_contra hlt; have hemp : G.neighborFinset v.val ∩ I = ∅ := Finset.card_eq_zero.mp (by omega)
      have hins : G.IsIndepSet ((insert v.val I : Finset V) : Set V) := fun x hx y hy hne hadj ↦ by
        have hno_adj : ∀ u ∈ I, ¬ G.Adj v.val u := fun u hu hvu ↦ Finset.notMem_empty u
          (hemp ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvu, hu⟩)
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxI <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyI
        exacts [hne rfl, hno_adj y hyI hadj, hno_adj x hxI hadj.symm, hI_ind hxI hyI hne hadj]
      have hle := hins.card_le_indepNum
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp v.property).2, hI_card] at hle; omega
    have hdisj : Disjoint (G.neighborFinset v.val ∩ I) (G.neighborFinset v.val ∩ R) :=
      (Finset.disjoint_sdiff (s := I) (t := Finset.univ)).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have hunion : G.neighborFinset v.val ∩ I ∪ G.neighborFinset v.val ∩ R =
        G.neighborFinset v.val := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_sdiff,
        Finset.mem_univ, true_and, R]; tauto
    have htot : (G.neighborFinset v.val ∩ I).card + GR.degree v = k := by
      rw [degree_induce_eq_card_inter R v, ← Finset.card_union_of_disjoint hdisj, hunion,
        G.card_neighborFinset_eq_degree, hreg v.val]
    omega
  have hcount := regular_bipartite_double_count hreg hI_ind
  change k * I.card + 2 * GR.edgeFinset.card = k * R.card at hcount
  have hIR_le : I.card ≤ R.card := by nlinarith
  let δ : ℕ := R.card - I.card
  have hR_eq : R.card = I.card + δ := (Nat.add_sub_of_le hIR_le).symm
  have hedge_le : 2 * GR.edgeFinset.card ≤ 6 * δ := by
    have hkδ : 2 * GR.edgeFinset.card = k * δ := by nlinarith
    rw [hkδ]; exact Nat.mul_le_mul_right δ hk6
  obtain ⟨T, hTodd, hTB1, hTB2⟩ := exists_tutteBerge_oddComponents GRᶜ hq'1 hno
  let HR := GRᶜ.induce (Tᶜ : Set (R : Set V)); let p : ℕ := Fintype.card HR.ConnectedComponent
  change T.card + ∑ D : HR.ConnectedComponent, (D.supp.ncard - 1) / 2 ≤ q' - 1 at hTB1
  change Fintype.card (R : Set V) + T.card ≤ 2 * q' - 2 + p at hTB2; rw [hR_fintype] at hTB2
  by_cases hp1 : p ≤ 1
  · omega
  · have hp2 : 2 ≤ p := by omega
    let d : HR.ConnectedComponent → ℕ := fun D ↦ D.supp.ncard
    obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image Finset.univ d
      (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
    let u : ℕ := d a₀; let S_other : Finset HR.ConnectedComponent := Finset.univ.erase a₀
    let B : ℕ := ∑ D ∈ S_other, d D
    have hd_pos : ∀ D : HR.ConnectedComponent, 1 ≤ d D := fun D ↦ (hTodd D).pos
    have hS_card : S_other.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
    have hB_ge : p - 1 ≤ B := by
      calc p - 1 = ∑ _ ∈ S_other, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS_card]
        _ ≤ B := Finset.sum_le_sum fun D _ ↦ hd_pos D
    have hTc_card : (Tᶜ : Set (R : Set V)).ncard = R.card - T.card := by
      rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl, hR_fintype]
    have hsum_d : ∑ D : HR.ConnectedComponent, d D = R.card - T.card := by
      rw [HR.sum_connectedComponent_ncard_supp, Nat.card_coe_set_eq, hTc_card]
    have hsum_split : u + B = R.card - T.card := by
      rw [← hsum_d]; exact Finset.add_sum_erase Finset.univ d (Finset.mem_univ a₀)
    have hT_le : T.card ≤ R.card := by rw [← hR_fintype]; exact Finset.card_le_univ T
    have hcomp_adj : ∀ {x y : (Tᶜ : Set (R : Set V))},
        HR.connectedComponentMk x ≠ HR.connectedComponentMk y → GR.Adj x.val y.val :=
      fun {x y} hne_c ↦ by
        have hne_R : x.val ≠ y.val :=
            fun h ↦ hne_c (congrArg HR.connectedComponentMk (Subtype.ext h))
        have hnot_HR : ¬ HR.Adj x y := fun hadj ↦ hne_c (ConnectedComponent.sound hadj.reachable)
        change ¬ GRᶜ.Adj x.val y.val at hnot_HR; rw [GR.compl_adj] at hnot_HR
        push Not at hnot_HR; exact hnot_HR hne_R
    have hdeg_ge : ∀ D : HR.ConnectedComponent, ∀ x ∈ D.supp,
        (u + B) - d D ≤ GR.degree x.val := fun D x hxD ↦ by
      have hx_comp : HR.connectedComponentMk x = D := (ConnectedComponent.mem_supp_iff D x).mp hxD
      let others := (Finset.univ : Finset (Tᶜ : Set (R : Set V))).filter
        fun y ↦ HR.connectedComponentMk y ≠ D
      have hothers_sub : others.image Subtype.val ⊆ GR.neighborFinset x.val := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        exact (GR.mem_neighborFinset x.val y.val).mpr
          (hcomp_adj (hx_comp.symm ▸ (Finset.mem_filter.mp hy).2.symm))
      have hothers_card : others.card = (u + B) - d D := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Tᶜ : Set (R : Set V))))
          (p := fun y ↦ HR.connectedComponentMk y = D)
        have hsame : (Finset.univ.filter fun y ↦ HR.connectedComponentMk y = D).card = d D := by
          change (Finset.univ.filter fun y ↦ HR.connectedComponentMk y = D).card = D.supp.ncard
          rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [ConnectedComponent.mem_supp_iff]
        have huniv_c : (Finset.univ : Finset (Tᶜ : Set (R : Set V))).card = u + B := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hTc_card,
            hsum_split]
        change _ + others.card = _ at hpart; omega
      calc (u + B) - d D = others.card := hothers_card.symm
        _ = (others.image Subtype.val).card :=
            (Finset.card_image_of_injective others Subtype.val_injective).symm
        _ ≤ (GR.neighborFinset x.val).card := Finset.card_le_card hothers_sub
        _ = GR.degree x.val := GR.card_neighborFinset_eq_degree x.val
    have hB_le5 : B ≤ 5 := by
      obtain ⟨x₀, hx₀⟩ := a₀.nonempty_supp
      have h1 := hdeg_ge a₀ x₀ hx₀; have h2 := hGR_deg x₀.val
      have hdu : u + B - d a₀ = B := by dsimp only [u]; omega
      omega
    have hu_le5 : u ≤ 5 := by
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < S_other.card)
      obtain ⟨y₀, hy₀⟩ := b₀.nonempty_supp
      have h1 := hdeg_ge b₀ y₀ hy₀; have h2 := hGR_deg y₀.val
      have hle : d b₀ ≤ B := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb₀
      omega
    have hdeg_sum_ge :
        2 * u * B + B ^ 2 ≤ 2 * GR.edgeFinset.card + ∑ D ∈ S_other, d D ^ 2 := by
      have hsum_Tc : ∑ x : (Tᶜ : Set (R : Set V)), GR.degree x.val ≤ 2 * GR.edgeFinset.card := by
        rw [← GR.sum_degrees_eq_twice_card_edges]
        have h1 : ∑ x : (Tᶜ : Set (R : Set V)), GR.degree x.val =
            ∑ v ∈ (Finset.univ.filter fun v : (R : Set V) ↦ v ∈ (Tᶜ : Set (R : Set V))),
              GR.degree v :=
          Finset.sum_bij (fun x _ ↦ x.val)
              (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [h1]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hfib : ∑ D : HR.ConnectedComponent, d D * ((u + B) - d D) ≤
          ∑ x : (Tᶜ : Set (R : Set V)), GR.degree x.val := by
        have hcomp_sum : ∑ x : (Tᶜ : Set (R : Set V)), (u + B - d (HR.connectedComponentMk x)) =
            ∑ D : HR.ConnectedComponent, d D * (u + B - d D) := by
          rw [← Finset.sum_fiberwise Finset.univ HR.connectedComponentMk
            (fun x ↦ u + B - d (HR.connectedComponentMk x))]
          refine Finset.sum_congr rfl fun D _ ↦ ?_
          have hcard_fib :
              (Finset.univ.filter fun x ↦ HR.connectedComponentMk x = D).card = d D := by
            change (Finset.univ.filter fun x ↦ HR.connectedComponentMk x = D).card = D.supp.ncard
            rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [ConnectedComponent.mem_supp_iff]
          calc ∑ x ∈ Finset.univ.filter (fun x ↦ HR.connectedComponentMk x = D),
                (u + B - d (HR.connectedComponentMk x))
              = ∑ _ ∈ Finset.univ.filter (fun x ↦ HR.connectedComponentMk x = D),
                  (u + B - d D) := Finset.sum_congr rfl fun x hx ↦ by
                    rw [(Finset.mem_filter.mp hx).2]
            _ = d D * (u + B - d D) := by rw [Finset.sum_const, hcard_fib, smul_eq_mul]
        rw [← hcomp_sum]; exact Finset.sum_le_sum fun x _ ↦ hdeg_ge (HR.connectedComponentMk x) x
          ((ConnectedComponent.mem_supp_iff _ x).mpr rfl)
      have hsplit_fib : ∑ D : HR.ConnectedComponent, d D * (u + B - d D) =
          u * B + ∑ D ∈ S_other, d D * (u + B - d D) := by
        rw [← Finset.add_sum_erase Finset.univ (fun D ↦ d D * (u + B - d D)) (Finset.mem_univ a₀)]
        have h0 : d a₀ * (u + B - d a₀) = u * B := by dsimp only [u]; rw [Nat.add_sub_cancel_left]
        rw [h0]
      have hother_id :
          (∑ D ∈ S_other, d D * (u + B - d D)) + ∑ D ∈ S_other, d D ^ 2 = B * u + B ^ 2 := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ D ∈ S_other, d D * (u + B - d D) + d D ^ 2 = d D * u + d D * B :=
          fun D hD ↦ by
            have hle : d D ≤ B := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hD
            zify [show d D ≤ u + B by omega]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, sq]
      have h2ub : u * B + B * u = 2 * u * B := by ring
      have htot := hfib.trans hsum_Tc; rw [hsplit_fib] at htot; omega
    have hsum_odd : 2 * ∑ D : HR.ConnectedComponent, (d D - 1) / 2 + p = u + B := by
      have hcon : ∑ D : HR.ConnectedComponent, (2 * ((d D - 1) / 2) + 1) =
          ∑ D : HR.ConnectedComponent, d D :=
        Finset.sum_congr rfl fun D _ ↦ by dsimp only [d]; obtain ⟨r, hr⟩ := hTodd D; omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one] at hcon
      change _ + p = _ at hcon; rw [hcon, hsum_d, hsum_split]
    have hR2_le : 2 * R.card ≤ 2 * q' - 2 + p + u + B := by omega
    have h6δ : 6 * δ + 24 ≤ 3 * (p + u + B) := by omega
    have hmain : 24 + 2 * u * B + B ^ 2 ≤ 3 * (p + u + B) + ∑ D ∈ S_other, d D ^ 2 := by omega
    by_cases hp2_eq : p = 2
    · obtain ⟨b₀, hb₀⟩ : ∃ b₀, S_other = {b₀} := Finset.card_eq_one.mp (by omega)
      have hB_eq : B = d b₀ := by simp [B, hb₀]
      have hsq_eq : ∑ D ∈ S_other, d D ^ 2 = B ^ 2 := by simp [hb₀, hB_eq]
      have hBu : B ≤ u := hB_eq ▸ ha₀_max b₀ (Finset.mem_univ b₀)
      have hB1 : 1 ≤ B := by omega
      rw [hp2_eq, hsq_eq] at hmain
      rcases (by omega : B = 1 ∨ 2 ≤ B) with hB_1 | hB2
      · rw [hB_1] at hmain; omega
      · have : (0 : ℤ) ≤ ((u : ℤ) - 2) * ((B : ℤ) - 2) := mul_nonneg (by omega) (by omega)
        have : 3 * u + 3 * B ≤ 2 * u * B + 4 :=
          by exact_mod_cast (by linarith : 3 * (u : ℤ) + 3 * B ≤ 2 * u * B + 4)
        omega
    · have hp3 : 3 ≤ p := by omega
      have hdiff := sum_sq_sub_sq_ge_two_mul_pred S_other d (by omega) (fun D _ ↦ hd_pos D)
      change 2 * (B - 1) + ∑ D ∈ S_other, d D ^ 2 ≤ B ^ 2 at hdiff
      have hu1 : 1 ≤ u := hd_pos a₀
      have : (0 : ℤ) ≤ ((u : ℤ) - 1) * (2 * (B : ℤ) - 3) := mul_nonneg (by omega) (by omega)
      have : 3 * u + 2 * B ≤ 2 * u * B + 3 :=
        by exact_mod_cast (by linarith : 3 * (u : ℤ) + 2 * B ≤ 2 * u * B + 3)
      have hpB : p ≤ B + 1 := by omega
      omega

private lemma regular_subcase_B1_embed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N r r₀ q' : ℕ} {F : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (e : Fin r ≃ (F.induce (Sᶜ : Set (Fin N))).ConnectedComponent)
    (sz : Fin r → ℕ) (hsz : ∀ i : Fin r, sz i = (e i).supp.ncard)
    (hsz_pos : ∀ i : Fin r, 1 ≤ sz i) (hr_ge : r₀ + q' ≤ r)
    (hmid_sz : ∀ j : Fin q', 3 ≤ sz ⟨r₀ + j.val, by have := j.isLt; omega⟩)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V))
    (p_I : V → Fin r) (hpI_lt : ∀ a ∈ I, (p_I a).val < r₀)
    (hpI_card : ∀ i : Fin r, (I.filter (fun a ↦ p_I a = i)).card ≤ sz i)
    (hR_card : (Finset.univ \ I).card = r - r₀ + q')
    (hmatch : cliqueUnion (fun _ : Fin q' ↦ 2) ⊑
      (G.induce ((Finset.univ \ I : Finset V) : Set V))ᶜ) : G ⊑ Fᶜ := by
  classical
  let R : Finset V := Finset.univ \ I
  have hR_fintype : Fintype.card (R : Set V) = R.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [cliqueUnion_two_isContained_iff] at hmatch; rcases hmatch with ⟨f, g, hf, hg, hfg, hadj⟩
  let M_R : Finset (R : Set V) := Finset.univ.image f ∪ Finset.univ.image g
  have hdisj_fg : Disjoint (Finset.univ.image f) (Finset.univ.image g) :=
    Finset.disjoint_left.mpr fun x hxf hxg ↦ by
      rcases Finset.mem_image.mp hxf with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hxg with ⟨j, -, hij⟩; exact hfg i j hij.symm
  have hM_card : M_R.card = 2 * q' := by
    rw [Finset.card_union_of_disjoint hdisj_fg, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]; omega
  let R_rem : Finset (R : Set V) := Finset.univ \ M_R
  have hR_rem_card : R_rem.card = r - (r₀ + q') := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M_R), Finset.card_univ,
      hR_fintype, hM_card, hR_card]; omega
  let eRem : R_rem ≃ Finset.univ.filter (fun i : Fin r ↦ r₀ + q' ≤ i.val) :=
    Finset.equivOfCardEq (hR_rem_card.trans (card_fin_filter_ge hr_ge).symm)
  let mapC : (Fin q' × Fin 2) ⊕ R_rem → (R : Set V)
    | .inl (j, 0) => f j | .inl (j, 1) => g j | .inr x => x.val
  have hmapC_inj : Function.Injective mapC := by
    rintro (⟨j₁, b₁⟩ | x₁) (⟨j₂, b₂⟩ | x₂) hEq
    · fin_cases b₁ <;> fin_cases b₂
      · exact congrArg (fun j ↦ Sum.inl (j, 0)) (hf hEq)
      · exact False.elim (hfg j₁ j₂ hEq)
      · exact False.elim (hfg j₂ j₁ hEq.symm)
      · exact congrArg (fun j ↦ Sum.inl (j, 1)) (hg hEq)
    · exfalso; have hnot : mapC (.inl (j₁, b₁)) ∈ M_R := by
        fin_cases b₁
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact (Finset.mem_sdiff.mp x₂.property).2 ((show mapC (.inl (j₁, b₁)) =
          x₂.val from hEq) ▸ hnot)
    · exfalso; have hnot : mapC (.inl (j₂, b₂)) ∈ M_R := by
        fin_cases b₂
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact (Finset.mem_sdiff.mp x₁.property).2 ((show mapC (.inl (j₂, b₂)) =
          x₁.val from hEq.symm) ▸ hnot)
    · exact congrArg Sum.inr (Subtype.ext hEq)
  have hcard_eq : Fintype.card ((Fin q' × Fin 2) ⊕ R_rem) = Fintype.card (R : Set V) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      hR_rem_card, hR_fintype, hR_card]; omega
  let eR : (Fin q' × Fin 2) ⊕ R_rem ≃ (R : Set V) := Equiv.ofBijective mapC
    ((Fintype.bijective_iff_injective_and_card mapC).mpr ⟨hmapC_inj, hcard_eq⟩)
  let p_R : ↥(R : Set V) → Fin r := fun x ↦ match eR.symm x with
    | .inl (j, _) => ⟨r₀ + j.val, by have := j.isLt; omega⟩
    | .inr y => (eRem y).val
  have hpR_ge : ∀ x : (R : Set V), r₀ ≤ (p_R x).val := fun x ↦ by
    dsimp only [p_R]; cases hsym : eR.symm x with
    | inl p => dsimp only; omega
    | inr y => have hge := (Finset.mem_filter.mp (eRem y).property).2; dsimp only; omega
  have hfib_mid : ∀ j : Fin q', ∀ x : (R : Set V),
      p_R x = ⟨r₀ + j.val, by have := j.isLt; omega⟩ → x = f j ∨ x = g j := fun j x hx ↦ by
    dsimp only [p_R] at hx; cases hsym : eR.symm x with
    | inl p =>
      rcases p with ⟨j', b⟩; rw [hsym] at hx
      have hjj : j' = j := Fin.ext (by have := congrArg Fin.val hx; dsimp only at this; omega)
      subst hjj; have hx' : x = mapC (.inl (j', b)) := eR.symm_apply_eq.mp hsym
      fin_cases b; exacts [Or.inl hx', Or.inr hx']
    | inr y =>
      rw [hsym] at hx; have hge := (Finset.mem_filter.mp (eRem y).property).2
      have hval := congrArg Fin.val hx; dsimp only at hval; omega
  have hfib_tail : ∀ i : Fin r, r₀ + q' ≤ i.val →
      ∀ x y : (R : Set V), p_R x = i → p_R y = i → x = y := fun i hi x y hx hy ↦ by
    have haux : ∀ z : (R : Set V), p_R z = i → ∃ a : R_rem, eR.symm z = .inr a ∧ (eRem a).val = i :=
      fun z hz ↦ by
        dsimp only [p_R] at hz; cases hsym : eR.symm z with
        | inl p =>
          rw [hsym] at hz; have hj := p.1.isLt; have := congrArg Fin.val hz; dsimp at this; omega
        | inr a => rw [hsym] at hz; exact ⟨a, rfl, hz⟩
    obtain ⟨ax, hax1, hax2⟩ := haux x hx; obtain ⟨ay, hay1, hay2⟩ := haux y hy
    have ha : ax = ay := eRem.injective (Subtype.ext (hax2.trans hay2.symm))
    exact eR.symm.injective (hax1.trans (congrArg Sum.inr ha |>.trans hay1.symm))
  refine isContained_compl_of_split_partition e hI_ind p_I hpI_lt
    (fun i ↦ hsz i ▸ hpI_card i) p_R hpR_ge (fun i hir ↦ ?_) (fun i hir ↦ ?_)
  · by_cases hi2 : i.val < r₀ + q'
    · let j : Fin q' := ⟨i.val - r₀, by omega⟩
      have hij : i = ⟨r₀ + j.val, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only [j]; omega)
      have hnot_fg : ¬ (G.induce (R : Set V)).Adj (f j) (g j) := by
        have hcadj := hadj j; rw [compl_adj] at hcadj; exact hcadj.2
      intro x hx y hy hne hadjG
      rcases hfib_mid j x (hij ▸ hx) with rfl | rfl <;>
        rcases hfib_mid j y (hij ▸ hy) with rfl | rfl
      exacts [hne rfl, hnot_fg hadjG, hnot_fg hadjG.symm, hne rfl]
    · exact fun _ hx _ hy hne _ ↦ hne (hfib_tail i (not_lt.mp hi2) _ _ hx hy)
  · rw [← hsz i]; by_cases hi2 : i.val < r₀ + q'
    · let j : Fin q' := ⟨i.val - r₀, by omega⟩
      have hij : i = ⟨r₀ + j.val, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only [j]; omega)
      have hsub : Finset.univ.filter (fun x : (R : Set V) ↦ p_R x = i) ⊆ {f j, g j} :=
        fun x hx ↦ by
          rcases hfib_mid j x (hij ▸ (Finset.mem_filter.mp hx).2) with rfl | rfl <;> simp
      have h2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have h3 : 3 ≤ sz i := hij ▸ hmid_sz j
      exact h2.trans (by omega : 2 ≤ sz i)
    · have h1 : (Finset.univ.filter (fun x : (R : Set V) ↦ p_R x = i)).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy ↦
          hfib_tail i (not_lt.mp hi2) x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      exact h1.trans (hsz_pos i)

/-- **Faudree–Schelp–Sheehan Theorem (1980)** for `k`-regular graphs (`1 ≤ k ≤ 6`, `1 ≤ m`):
for any finite nonempty `k`-regular simple graph `G` with `1 ≤ k ≤ 6` and any `1 ≤ m`,
$$R(m K_2, G) = \max\bigl(|V| + 2m - \alpha(G) - 1,\; |V| + m - 1\bigr).$$ -/
theorem edgeRamseyNumber₂_cliqueUnion_two_of_regular {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hreg : ∀ v, G.degree v = k) (hm : 1 ≤ m) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) G =
      max (Fintype.card V + 2 * m - G.indepNum - 1) (Fintype.card V + m - 1) := by
  classical
  have hdeg : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree, hreg v]; exact hk1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos; exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀, hvw₀⟩ := hdeg v₀
  refine le_antisymm ?_ (max_le
    (le_edgeRamseyNumber₂_cliqueUnion_two_sub_indepNum hm ⟨v₀, w₀, hvw₀⟩)
    (le_edgeRamseyNumber₂_cliqueUnion_two_add_sub_one hm hdeg))
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  set n := Fintype.card V; set α := G.indepNum; set N := max (n + 2 * m - α - 1) (n + m - 1)
  intro F; by_cases hF : cliqueUnion (fun _ : Fin m ↦ 2) ⊑ F
  · exact Or.inl hF
  · refine Or.inr ?_
    obtain ⟨S, hodd, hTB1, hTB2⟩ := exists_tutteBerge_oddComponents F hm hF
    let H := F.induce (Sᶜ : Set (Fin N))
    let r := Fintype.card H.ConnectedComponent; let s := S.card
    let e₀ : Fin r ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
    let sz₀ : Fin r → ℕ := fun i ↦ (e₀ i).supp.ncard
    let e : Fin r ≃ H.ConnectedComponent := (Tuple.sortDesc sz₀).trans e₀
    let sz : Fin r → ℕ := fun i ↦ (e i).supp.ncard
    have hanti : Antitone sz := Tuple.antitone_sortDesc sz₀
    have hsz_odd : ∀ i : Fin r, Odd (sz i) := fun i ↦ hodd (e i)
    have hsz_pos : ∀ i : Fin r, 1 ≤ sz i := fun i ↦ (hsz_odd i).pos
    have hsum_sz : ∑ i : Fin r, sz i = N - s := by
      rw [Equiv.sum_comp e (fun C : H.ConnectedComponent ↦ C.supp.ncard),
        H.sum_connectedComponent_ncard_supp, Nat.card_coe_set_eq, ← Finset.coe_compl,
        Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin]
    have hsum_half : s + ∑ i : Fin r, (sz i - 1) / 2 ≤ m - 1 := by
      rw [Equiv.sum_comp e (fun C : H.ConnectedComponent ↦ (C.supp.ncard - 1) / 2)]; exact hTB1
    have hs_le : s ≤ m - 1 := by omega
    have hN_ge1 : n + 2 * m - α - 1 ≤ N := le_max_left _ _
    have hN_ge2 : n + m - 1 ≤ N := le_max_right _ _
    have hS_le_N : s ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have hsum_ceil : n ≤ ∑ i : Fin r, (sz i + 1) / 2 := by
      have hpair : ∑ i : Fin r, ((sz i + 1) / 2 + (sz i - 1) / 2) = ∑ i : Fin r, sz i :=
        Finset.sum_congr rfl fun i _ ↦ by obtain ⟨t, ht⟩ := hsz_odd i; omega
      rw [Finset.sum_add_distrib, hsum_sz] at hpair; omega
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hI_ind : G.IsIndepSet (I : Set V) := hI.isIndepSet; have hI_card : I.card = α := hI.card_eq
    have hα_pos : 1 ≤ α := by
      have hsgl : G.IsIndepSet (({v₀} : Finset V) : Set V) := fun x hx y hy hne _ ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact hne (hx.trans hy.symm)
      simpa using hsgl.card_le_indepNum
    have hα_lt_n : α < n := by
      have hnot : v₀ ∉ I ∨ w₀ ∉ I := by
        by_contra hboth; push Not at hboth
        exact hI_ind hboth.1 hboth.2 (G.ne_of_adj hvw₀) hvw₀
      have hlt : I.card < (Finset.univ : Finset V).card := by
        rcases hnot with hv | hw
        · exact Finset.card_lt_card ⟨Finset.subset_univ I, fun h ↦ hv (h (Finset.mem_univ v₀))⟩
        · exact Finset.card_lt_card ⟨Finset.subset_univ I, fun h ↦ hw (h (Finset.mem_univ w₀))⟩
      rwa [Finset.card_univ, hI_card] at hlt
    have hr_ge : n - α + 1 + s ≤ r := by
      simp only [Fintype.card_fin] at hTB2; change N + s ≤ 2 * m - 2 + r at hTB2; omega
    have hr_pos : 1 ≤ r := by omega
    let R : Finset V := Finset.univ \ I
    have hR_card : R.card = n - α := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
    have hR_fintype : Fintype.card (R : Set V) = R.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    let P : ℕ → Prop := fun t ↦ α ≤ ∑ i : Fin r, if i.val < t then sz i else 0
    have hPr : P r := by
      have h1 : (∑ i : Fin r, if i.val < r then sz i else 0) = ∑ i : Fin r, sz i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      dsimp only [P]; rw [h1, hsum_sz]; omega
    let r₀ : ℕ := Nat.find ⟨r, hPr⟩
    have hr₀_spec : α ≤ ∑ i : Fin r, if i.val < r₀ then sz i else 0 := Nat.find_spec ⟨r, hPr⟩
    have hr₀_le : r₀ ≤ r := Nat.find_min' ⟨r, hPr⟩ hPr
    have hr₀_pos : 1 ≤ r₀ := by
      by_contra h0; have hr0 : r₀ = 0 := by omega
      rw [hr0] at hr₀_spec
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero] at hr₀_spec; omega
    have hr₀_min : ∑ i : Fin r, (if i.val < r₀ - 1 then sz i else 0) < α := by
      by_contra! hge; exact Nat.find_min ⟨r, hPr⟩ (by omega : r₀ - 1 < r₀) hge
    obtain ⟨p_I, hpI_lt, hpI_card⟩ := exists_partition_of_sum_le hr_pos sz r₀ hr₀_le I
      (hI_card ▸ hr₀_spec)
    by_cases hcaseA : n - α ≤ r - r₀
    · let remComps : Finset (Fin r) := Finset.univ.filter fun i ↦ r₀ ≤ i.val
      obtain ⟨eR⟩ := Function.Embedding.nonempty_of_card_le (α := (R : Set V)) (β := remComps) (by
        rw [hR_fintype, Fintype.card_coe]; dsimp only [remComps]
        rw [card_fin_filter_ge hr₀_le, hR_card]; exact hcaseA)
      refine isContained_compl_of_split_partition e hI_ind p_I hpI_lt hpI_card
        (fun b ↦ (eR b).val) (fun b ↦ (Finset.mem_filter.mp (eR b).property).2)
        (fun _ _ _ hx _ hy hne _ ↦ hne (eR.injective (Subtype.ext (hx.trans hy.symm))))
        (fun i _ ↦ ?_)
      have hle1 : (Finset.univ.filter (fun b : (R : Set V) ↦ (eR b).val = i)).card ≤ 1 :=
        Finset.card_le_one.mpr fun _ hx _ hy ↦ eR.injective (Subtype.ext
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
      exact hle1.trans (hsz_pos i)
    · push Not at hcaseA
      let q' : ℕ := (n - α) - (r - r₀)
      have hq'1 : 1 ≤ q' := by omega
      have hq'_le : q' ≤ r₀ - 1 := by omega
      have hr₀2 : 2 ≤ r₀ := by omega
      let i_last : Fin r := ⟨r₀ - 1, by omega⟩
      have hsz_last : 3 ≤ sz i_last := by
        by_contra hlt3
        have hsz_eq1 : sz i_last = 1 := by obtain ⟨t, ht⟩ := hsz_odd i_last; omega
        have hge_eq1 : ∀ i : Fin r, r₀ - 1 ≤ i.val → sz i = 1 := fun i hi ↦ by
          have hle1 := hanti (show i_last ≤ i from Fin.mk_le_mk.mpr hi)
          have hge1 := hsz_pos i; omega
        have hsplit_r₀ : (∑ i : Fin r, if i.val < r₀ then sz i else 0) =
            (∑ i : Fin r, if i.val < r₀ - 1 then sz i else 0) + sz i_last := by
          simpa only [Nat.sub_add_cancel hr₀_pos] using sum_fin_lt_succ sz (k := r₀ - 1) (by omega)
        have hsum_pref : (∑ i : Fin r, if i.val < r₀ then sz i else 0) = α := by
          rw [hsplit_r₀, hsz_eq1] at hr₀_spec ⊢; omega
        have hsum_tail : (∑ i : Fin r, if r₀ ≤ i.val then sz i else 0) = r - r₀ := by
          calc ∑ i : Fin r, (if r₀ ≤ i.val then sz i else 0)
              = ∑ i : Fin r, (if r₀ ≤ i.val then 1 else 0) := Finset.sum_congr rfl fun i _ ↦ by
                  by_cases hi : r₀ ≤ i.val
                  · simp only [hi, ↓reduceIte, hge_eq1 i (by omega)]
                  · simp only [hi, ↓reduceIte]
            _ = (Finset.univ.filter fun i : Fin r ↦ r₀ ≤ i.val).card :=
                (Finset.card_filter _ _).symm
            _ = r - r₀ := card_fin_filter_ge hr₀_le
        have hsum_all : N - s = α + (r - r₀) := by
          rw [← hsum_sz, ← hsum_pref, ← hsum_tail, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
        omega
      have hα_ge : 3 * (r₀ - 1) + 1 ≤ α := by
        have hlt_lt : (Finset.univ.filter fun i : Fin r ↦ i.val < r₀ - 1).card = r₀ - 1 := by
          have heq : (Finset.univ.filter fun i : Fin r ↦ i.val < r₀ - 1) =
              Finset.univ.filter fun i : Fin r ↦ 0 ≤ i.val ∧ i.val < r₀ - 1 := by ext i; simp
          rw [heq, card_fin_filter_Ico (by omega) (by omega)]; simp
        have h3 : 3 * (r₀ - 1) ≤ ∑ i : Fin r, if i.val < r₀ - 1 then sz i else 0 := by
          calc 3 * (r₀ - 1) = ∑ _ ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < r₀ - 1), 3 := by
                rw [Finset.sum_const, hlt_lt, smul_eq_mul, mul_comm]
            _ = ∑ i : Fin r, (if i.val < r₀ - 1 then 3 else 0) := by rw [Finset.sum_filter]
            _ ≤ ∑ i : Fin r, (if i.val < r₀ - 1 then sz i else 0) := Finset.sum_le_sum fun i _ ↦ by
                split_ifs with hi
                · exact hsz_last.trans (hanti (show i ≤ i_last from Fin.mk_le_mk.mpr (by omega)))
                · exact le_rfl
        omega
      have hα_q' : 3 * q' + 1 ≤ I.card := by rw [hI_card]; omega
      let i0 : Fin r := ⟨0, hr_pos⟩
      have hi0_ge : sz i_last ≤ sz i0 :=
        hanti (show i0 ≤ i_last from Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hpref_id :
          (∑ i : Fin r, if i.val < r₀ then (sz i + 1) / 2 else 0) + (sz i0 - sz i_last) / 2 +
            (∑ i : Fin r, if 0 < i.val ∧ i.val < r₀ - 1 then (sz i - 1) / 2 else 0) =
              1 + ∑ i : Fin r, if i.val < r₀ - 1 then sz i else 0 := by
        have h1 : (∑ i : Fin r, if i.val < r₀ then (sz i + 1) / 2 else 0) =
            (∑ i : Fin r, if i.val < r₀ - 1 then (sz i + 1) / 2 else 0) + (sz i_last + 1) / 2 := by
          simpa only [Nat.sub_add_cancel hr₀_pos] using
            sum_fin_lt_succ (fun i ↦ (sz i + 1) / 2) (k := r₀ - 1) (by omega)
        have h2 := sum_fin_lt_zero_split (fun i ↦ (sz i + 1) / 2) (by omega : 1 ≤ r₀ - 1) (by omega)
        have h3 := sum_fin_lt_zero_split sz (by omega : 1 ≤ r₀ - 1) (by omega)
        have hmid_pair :
            (∑ i : Fin r, if 0 < i.val ∧ i.val < r₀ - 1 then (sz i + 1) / 2 else 0) +
              (∑ i : Fin r, if 0 < i.val ∧ i.val < r₀ - 1 then (sz i - 1) / 2 else 0) =
                ∑ i : Fin r, if 0 < i.val ∧ i.val < r₀ - 1 then sz i else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            split_ifs <;> [obtain ⟨t, ht⟩ := hsz_odd i; rfl]; omega
        obtain ⟨t0, ht0⟩ := hsz_odd i0; obtain ⟨tL, htL⟩ := hsz_odd i_last
        have h4 : (sz i0 + 1) / 2 + (sz i_last + 1) / 2 + (sz i0 - sz i_last) / 2 =
            1 + sz i0 := by omega
        change _ = sz i0 + _ at h3; change _ = (sz i0 + 1) / 2 + _ at h2; linarith
      have htail_eq :
          (∑ i : Fin r, if r₀ ≤ i.val then (sz i + 1) / 2 else 0) =
            (r - r₀) + ∑ i : Fin r, if r₀ ≤ i.val then (sz i - 1) / 2 else 0 := by
        have h1 : ∑ i : Fin r, (if r₀ ≤ i.val then (sz i + 1) / 2 else 0) =
            ∑ i : Fin r, ((if r₀ ≤ i.val then 1 else 0) +
              (if r₀ ≤ i.val then (sz i - 1) / 2 else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            split_ifs <;> [obtain ⟨t, ht⟩ := hsz_odd i; rfl]; omega
        rw [h1, Finset.sum_add_distrib, ← Finset.card_filter, card_fin_filter_ge hr₀_le]
      have hsum_ceil_split :
          (∑ i : Fin r, (sz i + 1) / 2) =
            (∑ i : Fin r, if i.val < r₀ then (sz i + 1) / 2 else 0) +
              (∑ i : Fin r, if r₀ ≤ i.val then (sz i + 1) / 2 else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
      have htail_ge :
          q' + (sz i0 - sz i_last) / 2 +
              (∑ i : Fin r, if 0 < i.val ∧ i.val < r₀ - 1 then (sz i - 1) / 2 else 0) ≤
            ∑ i : Fin r, if r₀ ≤ i.val then (sz i - 1) / 2 else 0 := by omega
      let J : Finset (Fin r) := Finset.univ.filter fun i ↦ r₀ ≤ i.val ∧ 3 ≤ sz i
      have hJ_ge : r₀ - 1 ≤ J.card := by
        by_contra! hJ_lt
        have hmid_card :
            (Finset.univ.filter fun i : Fin r ↦ 0 < i.val ∧ i.val < r₀ - 1).card = r₀ - 2 := by
          have heq : (Finset.univ.filter fun i : Fin r ↦ 0 < i.val ∧ i.val < r₀ - 1) =
              Finset.univ.filter fun i : Fin r ↦ 1 ≤ i.val ∧ i.val < r₀ - 1 := by
            ext i; simp [Nat.succ_le_iff]
          rw [heq, card_fin_filter_Ico (by omega) (by omega)]; omega
        have hLHS_ge :
            (r₀ - 2) * ((sz i_last - 1) / 2) ≤
              ∑ i : Fin r, if 0 < i.val ∧ i.val < r₀ - 1 then (sz i - 1) / 2 else 0 := by
          calc (r₀ - 2) * ((sz i_last - 1) / 2)
              = ∑ _ ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val < r₀ - 1),
                  (sz i_last - 1) / 2 := by rw [Finset.sum_const, hmid_card, smul_eq_mul]
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val < r₀ - 1),
                  (sz i - 1) / 2 := Finset.sum_le_sum fun i hi ↦ by
                have him := (Finset.mem_filter.mp hi).2
                have hge := hanti (show i ≤ i_last from Fin.mk_le_mk.mpr (by omega)); omega
            _ = _ := by rw [Finset.sum_filter]
        have hRHS_le :
            ∑ i : Fin r, (if r₀ ≤ i.val then (sz i - 1) / 2 else 0) ≤
              J.card * ((sz i_last - 1) / 2) := by
          calc ∑ i : Fin r, (if r₀ ≤ i.val then (sz i - 1) / 2 else 0)
              = ∑ i ∈ J, (sz i - 1) / 2 := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                by_cases hir : r₀ ≤ i.val
                · by_cases hi3 : 3 ≤ sz i
                  · simp [hir, hi3]
                  · obtain ⟨t, ht⟩ := hsz_odd i; have hi1 : sz i = 1 := by omega
                    simp only [hir, hi1, Nat.sub_self, Nat.zero_div]; split_ifs <;> rfl
                · simp [hir]
            _ ≤ ∑ _ ∈ J, (sz i_last - 1) / 2 := Finset.sum_le_sum fun i hi ↦ by
                have hir := (Finset.mem_filter.mp hi).2.1
                have hle := hanti (show i_last ≤ i from Fin.mk_le_mk.mpr (by omega)); omega
            _ = J.card * ((sz i_last - 1) / 2) := by rw [Finset.sum_const, smul_eq_mul]
        have hmul_le : J.card * ((sz i_last - 1) / 2) ≤ (r₀ - 2) * ((sz i_last - 1) / 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hJ_le_tail : J.card ≤ r - r₀ :=
        (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩).trans (card_fin_filter_ge hr₀_le).le
      have hmid_sz : ∀ j : Fin q', 3 ≤ sz ⟨r₀ + j.val, by have := j.isLt; omega⟩ := fun j ↦ by
        by_contra! hlt
        have hsub : J ⊆ Finset.univ.filter (fun i : Fin r ↦ r₀ ≤ i.val ∧ i.val < r₀ + j.val) :=
          fun i hi ↦ by
            rcases Finset.mem_filter.mp hi with ⟨_, hir, hi3⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, ?_⟩
            by_contra! hge
            have hle := hanti (show (⟨r₀ + j.val, by have := j.isLt; omega⟩ : Fin r) ≤ i from
              Fin.mk_le_mk.mpr hge)
            omega
        have hlt_card :
            (Finset.univ.filter fun i : Fin r ↦ r₀ ≤ i.val ∧ i.val < r₀ + j.val).card = j.val := by
          have hj := j.isLt; rw [card_fin_filter_Ico (by omega) (by omega)]; omega
        have := Finset.card_le_card hsub; have := j.isLt; omega
      by_cases hmatch : cliqueUnion (fun _ : Fin q' ↦ 2) ⊑ (G.induce (R : Set V))ᶜ
      · exact regular_subcase_B1_embed e sz (fun _ ↦ rfl) hsz_pos (by omega) hmid_sz hI_ind p_I
          hpI_lt hpI_card (by rw [hR_card]; omega) hmatch
      · exact False.elim (regular_subcase_B2_contradiction hk1 hk6 hreg hI_ind hI_card hq'1
          hα_q' hmatch)

end RegularMatchingRamsey

/-! ### 3. Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for the Faudree–Schelp–Sheehan regular-target matching Ramsey
theorem: evaluates `R(2 K_2, K_{3,3}) = 7` (3-regular second-branch witness with positive and
negative `IsEdgeRamsey₂` threshold separation on `Fin 7` and `Fin 6`), `R(2 K_2, C_5) = 6`, and
`R(3 K_2, C_5) = 8` (2-regular first-branch witness). -/
theorem exists_nontrivial_regularMatching_witness :
    Nontrivial (Fin 3 ⊕ Fin 3) ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2))
        ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))) = 7 ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2)) (cycleGraph 5) = 6 ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 3 ↦ 2)) (cycleGraph 5) = 8 ∧
      (⊤ : SimpleGraph (Fin 7)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin 2 ↦ 2))
        ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))) ∧
      ¬ (⊤ : SimpleGraph (Fin 6)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin 2 ↦ 2))
        ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))) := by
  let K33 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
    (⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))
  have hK33_reg : ∀ v : Fin 3 ⊕ Fin 3, K33.degree v = 3 := by
    rintro (u | w) <;> [rw [degree_join_inl]; rw [degree_join_inr]] <;> simp
  have hK33_indep : K33.indepNum = 3 := by
    classical
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := K33.exists_isNIndepSet_indepNum
      by_cases hL : ∃ a : Fin 3, Sum.inl a ∈ I
      · obtain ⟨a, ha⟩ := hL
        have hsub : I ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
          cases x with
          | inl u => exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
          | inr w => exact False.elim (hI.isIndepSet ha hx (by simp) (join_adj_inl_inr a w))
        have hle := (Finset.card_le_card hsub).trans
          (Finset.card_image_of_injective _ Sum.inl_injective).le
        rw [Finset.card_univ, Fintype.card_fin, hI.card_eq] at hle; exact hle
      · push Not at hL
        have hsub : I ⊆ Finset.univ.image Sum.inr := fun x hx ↦ by
          cases x with
          | inl a => exact False.elim (hL a hx)
          | inr w => exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
        have hle := (Finset.card_le_card hsub).trans
          (Finset.card_image_of_injective _ Sum.inr_injective).le
        rw [Finset.card_univ, Fintype.card_fin, hI.card_eq] at hle; exact hle
    · let I : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inl
      have hI_ind : K33.IsIndepSet (I : Set (Fin 3 ⊕ Fin 3)) := fun _ hx _ hy _ hadj ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, -, rfl⟩
        rw [join_adj_inl, bot_adj] at hadj; exact hadj
      have hI_card : I.card = 3 := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      exact (le_of_eq hI_card.symm).trans hI_ind.card_le_indepNum
  have hR_K33 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2)) K33 = 7 := by
    have h := edgeRamseyNumber₂_cliqueUnion_two_of_regular (G := K33) (k := 3) (m := 2)
      (by decide) (by decide) hK33_reg (by decide)
    rw [Fintype.card_sum, Fintype.card_fin, hK33_indep] at h; exact h
  have hC5_reg : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 := by intro v; fin_cases v <;> decide
  have hC5_indep : (cycleGraph 5).indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
      have hdec : ∀ S : Finset (Fin 5),
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (cycleGraph 5).Adj x y) → S.card ≤ 2 := by decide
      rw [← hI.card_eq]; exact hdec I fun x hx y hy hne hadj ↦ hI.isIndepSet hx hy hne hadj
    · let I : Finset (Fin 5) := {0, 2}
      have hI_ind : (cycleGraph 5).IsIndepSet (I : Set (Fin 5)) := fun x hx y hy hne hadj ↦ by
        simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hne rfl
        · exact absurd hadj (by decide)
        · exact absurd hadj (by decide)
        · exact hne rfl
      exact (le_of_eq (by decide : 2 = I.card)).trans hI_ind.card_le_indepNum
  have hR_C5_2 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2)) (cycleGraph 5) = 6 := by
    have h := edgeRamseyNumber₂_cliqueUnion_two_of_regular (G := cycleGraph 5) (k := 2) (m := 2)
      (by decide) (by decide) hC5_reg (by decide)
    rw [Fintype.card_fin, hC5_indep] at h; exact h
  have hR_C5_3 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 3 ↦ 2)) (cycleGraph 5) = 8 := by
    have h := edgeRamseyNumber₂_cliqueUnion_two_of_regular (G := cycleGraph 5) (k := 2) (m := 3)
      (by decide) (by decide) hC5_reg (by decide)
    rw [Fintype.card_fin, hC5_indep] at h; exact h
  refine ⟨⟨.inl 0, .inr 0, by simp⟩, hR_K33, hR_C5_2, hR_C5_3, ?_, ?_⟩
  · rw [← edgeRamseyNumber₂_le_iff, hR_K33]
  · intro h6; have hle := edgeRamseyNumber₂_le_iff.mpr h6
    change edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2)) K33 ≤ 6 at hle
    rw [hR_K33] at hle; omega

end Witnesses

end SimpleGraph
