module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph

import PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge
import Mathlib.Combinatorics.Hall.Finite

/-!
# Regular `{1, 2}`-Factors and the Henning–Yeo Matching Bounds

This module proves the Hajnal–Tutte `{1, 2}`-factor theorem for finite regular simple graphs of
positive degree and the Henning–Yeo tight lower bounds on the matching number
`SimpleGraph.maxMatchingSize` of finite connected `k`-regular graphs (`k ≥ 2`).

## Main declarations

- **Hajnal–Tutte `{1, 2}`-factor theorem**:
  `SimpleGraph.IsRegularOfDegree.exists_perm_adj`, `SimpleGraph.exists_isCycle_of_perm_adj`,
  `SimpleGraph.IsRegularOfDegree.exists_one_two_factor`.
- **Henning–Yeo matching lower bounds**:
  `SimpleGraph.IsRegularOfDegree.henning_yeo_even`,
  `SimpleGraph.IsRegularOfDegree.henning_yeo_odd`.

## References

* Saieed Akbari, Reza Hosseini Dolatabadi, Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, *On
  the $Δ$-edge stability number of graphs*, arXiv:2403.05254 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Local Graph-Counting Helpers -/

section Helpers

private lemma mul_card_le_sum {α : Type*} (s : Finset α) (c : ℕ) (f : α → ℕ)
    (h : ∀ x ∈ s, c ≤ f x) : c * s.card ≤ ∑ x ∈ s, f x :=
  (show c * s.card = ∑ _x ∈ s, c by simp [mul_comm]).trans_le (Finset.sum_le_sum h)

private noncomputable def cutEdges {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) : ℕ := ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

private lemma cutEdges_eq_sum_left {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] [DecidableRel G.Adj] (S T : Finset V) :
    cutEdges G S T = ∑ u ∈ S, (G.neighborFinset u ∩ T).card := by
  rw [cutEdges, Finset.card_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.card_filter]; congr 1; ext v; simp [mem_neighborFinset, and_comm]

private lemma cutEdges_symm {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) : cutEdges G S T = cutEdges G T S :=
  Finset.card_bij (fun p _ ↦ p.swap) (fun ⟨_, _⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    fun ⟨u, v⟩ hp ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2,
        (Finset.mem_product.mp h1).1⟩, h2.symm⟩, rfl⟩

private lemma cutEdges_self_eq_two_mul_edgesIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj] (T : Finset V) :
    cutEdges G T T = 2 * (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T).card := by
  let E := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
  have h1 : ∀ e ∈ E, (T.filter fun v ↦ v ∈ e).card = 2 := fun e he ↦ by
    have he1 := Finset.mem_filter.mp he
    rw [show T.filter (fun v ↦ v ∈ e) = e.toFinset from Finset.ext fun v ↦ by
      simp only [Finset.mem_filter, Sym2.mem_toFinset]
      exact ⟨And.right, fun hv ↦ ⟨he1.2 v hv, hv⟩⟩]
    exact Sym2.card_toFinset_of_not_isDiag e
      (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he1.1))
  have hdouble : 2 * E.card = ∑ u ∈ T, (E.filter fun e ↦ u ∈ e).card := by
    rw [show 2 * E.card = ∑ e ∈ E, (T.filter fun v ↦ v ∈ e).card from by
      rw [← Finset.sum_congr rfl fun e he ↦ (h1 e he).symm]; simp [mul_comm]]
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [cutEdges_eq_sum_left, hdouble]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.card_bij (fun v _ ↦ s(u, v))
    (fun v hv ↦ by
      simp only [Finset.mem_inter, mem_neighborFinset] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hv.1, fun w hw ↦
        (Sym2.mem_iff.mp hw).elim (· ▸ hu) (· ▸ hv.2)⟩, Sym2.mem_mk_left u v⟩)
    (fun _ _ _ _ h ↦ Sym2.congr_right.mp h) fun e he ↦ by
      obtain ⟨heE, hue⟩ := Finset.mem_filter.mp he
      obtain ⟨heG, heT⟩ := Finset.mem_filter.mp heE; induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp heG; rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact ⟨b, Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G _ _).mpr hab, heT b (Sym2.mem_mk_right _ _)⟩, rfl⟩
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G _ _).mpr hab.symm, heT a (Sym2.mem_mk_left _ _)⟩, Sym2.eq_swap⟩

private lemma cutEdges_pos_of_connected {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {T A : Finset V} (hT : T.Nonempty)
    (hA : A.Nonempty) (hdisj : Disjoint T A)
    (hclosed : ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ T ∨ w ∈ A) : 1 ≤ cutEdges G T A := by
  classical
  obtain ⟨u, hu⟩ := hT; obtain ⟨a, ha⟩ := hA; obtain ⟨p⟩ := hconn.preconnected u a
  have hex : ∀ {x y : V} (q : G.Walk x y), x ∈ T → y ∉ T → ∃ x' ∈ T, ∃ y' ∈ A, G.Adj x' y' := by
    intro x y q hx hy; induction q with
    | nil => exact (hy hx).elim
    | @cons x z y hxz _ ih =>
      exact if hz : z ∈ T then ih hz hy else (hclosed x hx z hxz).elim (absurd · hz)
        fun h ↦ ⟨x, hx, z, h, hxz⟩
  obtain ⟨x', hx', y', hy', hadj⟩ := hex p hu (Finset.disjoint_right.mp hdisj ha)
  exact Finset.one_le_card.mpr
    ⟨(x', y'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx', hy'⟩, hadj⟩⟩

private lemma degree_sum_eq_cutEdges_add {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {T A : Finset V} (hdisj : Disjoint T A)
    (hclosed : ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ T ∨ w ∈ A) :
    k * T.card = cutEdges G T T + cutEdges G T A := by
  classical
  rw [cutEdges_eq_sum_left, cutEdges_eq_sum_left, ← Finset.sum_add_distrib]
  have hterm : ∀ u ∈ T, (G.neighborFinset u ∩ T).card + (G.neighborFinset u ∩ A).card = k :=
    fun u hu ↦ by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)),
        show (G.neighborFinset u ∩ T) ∪ (G.neighborFinset u ∩ A) = G.neighborFinset u from
          Finset.ext fun w ↦ by
            simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
            exact ⟨fun h ↦ h.elim And.left And.left, fun hw ↦
              (hclosed u hu w hw).elim (fun hwt ↦ Or.inl ⟨hw, hwt⟩) (fun hwa ↦ Or.inr ⟨hw, hwa⟩)⟩,
        G.card_neighborFinset_eq_degree, hreg u]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma cutEdges_ge_k_of_card_le {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {T A : Finset V} (hTne : T.Nonempty) (hTle : T.card ≤ k) (hdisj : Disjoint T A)
    (hclosed : ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ T ∨ w ∈ A) : k ≤ cutEdges G T A := by
  classical
  have hsum : cutEdges G T T ≤ T.card * (T.card - 1) := by
    rw [cutEdges_eq_sum_left]
    exact (Finset.sum_le_sum fun u hu ↦ Finset.card_le_card (fun w hw ↦ Finset.mem_erase.mpr
      ⟨(G.ne_of_adj ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1)).symm,
        (Finset.mem_inter.mp hw).2⟩) |>.trans_eq (Finset.card_erase_of_mem hu)).trans_eq
      (by simp)
  have hz_deg : (k : ℤ) * T.card = cutEdges G T T + cutEdges G T A := by
    exact_mod_cast degree_sum_eq_cutEdges_add hreg hdisj hclosed
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
  zify [hpos] at hsum
  have : 0 ≤ ((T.card : ℤ) - 1) * ((k : ℤ) - T.card) := mul_nonneg (by omega) (by omega)
  exact_mod_cast (by nlinarith : (k : ℤ) ≤ cutEdges G T A)

private lemma sum_cutEdges_eq_sum_inter {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] [DecidableRel G.Adj] (A : Finset V) (ℱ : Finset (Finset V))
    (hℱdisj : (ℱ : Set (Finset V)).PairwiseDisjoint id) :
    ∑ T ∈ ℱ, cutEdges G T A = ∑ a ∈ A, (G.neighborFinset a ∩ ℱ.biUnion id).card := by
  simp_rw [cutEdges_symm G _ A, cutEdges_eq_sum_left]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hun : G.neighborFinset a ∩ ℱ.biUnion id = ℱ.biUnion (fun T ↦ G.neighborFinset a ∩ T) := by
    ext w; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]; tauto
  have hcd : (ℱ.biUnion fun T ↦ G.neighborFinset a ∩ T).card =
      ∑ T ∈ ℱ, (G.neighborFinset a ∩ T).card := Finset.card_biUnion fun T₁ h1 T₂ h2 hne ↦
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (hℱdisj h1 h2 hne))
  rw [hun, hcd]

private lemma sum_cutEdges_swap_le {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (A : Finset V) (ℱ : Finset (Finset V)) (hℱdisj : (ℱ : Set (Finset V)).PairwiseDisjoint id) :
    ∑ T ∈ ℱ, cutEdges G T A ≤ k * A.card := by
  classical
  rw [sum_cutEdges_eq_sum_inter G A ℱ hℱdisj]
  exact (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_left).trans_eq <| by
    rw [Finset.sum_congr rfl fun a _ ↦ by rw [G.card_neighborFinset_eq_degree, hreg a]]
    simp [mul_comm]

private lemma sum_cutEdges_partition {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (A : Finset V) (ℱ : Finset (Finset V)) (hℱdisj : (ℱ : Set (Finset V)).PairwiseDisjoint id)
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ ℱ.biUnion id) (hdisjA : Disjoint A (ℱ.biUnion id)) :
    cutEdges G A A + ∑ T ∈ ℱ, cutEdges G T A = k * A.card := by
  rw [sum_cutEdges_eq_sum_inter G A ℱ hℱdisj, cutEdges_eq_sum_left, ← Finset.sum_add_distrib]
  have hterm : ∀ a ∈ A,
      (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ ℱ.biUnion id).card = k := fun a _ ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjA)),
      show (G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ ℱ.biUnion id) = G.neighborFinset a from
        Finset.ext fun w ↦ by
          simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
          exact ⟨fun h ↦ h.elim And.left And.left, fun hw ↦
            (hcov w).elim (fun hwa ↦ Or.inl ⟨hw, hwa⟩) (fun hwf ↦ Or.inr ⟨hw, hwf⟩)⟩,
      G.card_neighborFinset_eq_degree, hreg a]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

end Helpers

/-! ### 2. Hajnal–Tutte `{1, 2}`-Factor Theorem -/

section HajnalTutte

/-- **Hajnal–Tutte permutation lemma**: every finite `d`-regular simple graph with `1 ≤ d`
admits a permutation `π : Equiv.Perm V` such that `G.Adj v (π v)` for every vertex `v`. -/
theorem IsRegularOfDegree.exists_perm_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    ∃ π : Equiv.Perm V, ∀ v : V, G.Adj v (π v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let t : V → Finset V := fun v ↦ G.neighborFinset v
  have hhall : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := fun S ↦ by
    let T := S.biUnion t
    have hleft : ∑ u ∈ S, (T.filter fun w ↦ G.Adj u w).card = d * S.card := by
      have hterm : ∀ u ∈ S, (T.filter fun w ↦ G.Adj u w).card = d := fun u hu ↦ by
        have hsub : T.filter (fun w ↦ G.Adj u w) = G.neighborFinset u := by
          ext w; simp only [Finset.mem_filter, T, Finset.mem_biUnion, t, mem_neighborFinset]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨u, hu, h⟩, h⟩⟩
        rw [hsub, G.card_neighborFinset_eq_degree, hreg u]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hright : ∑ w ∈ T, (S.filter fun u ↦ G.Adj u w).card ≤ d * T.card := calc
      _ ≤ ∑ w ∈ T, (G.neighborFinset w).card := Finset.sum_le_sum fun w _ ↦ Finset.card_le_card
          fun u hu ↦ (mem_neighborFinset G w u).mpr (Finset.mem_filter.mp hu).2.symm
      _ = ∑ _w ∈ T, d := Finset.sum_congr rfl fun w _ ↦ by
          rw [G.card_neighborFinset_eq_degree, hreg w]
      _ = d * T.card := by simp [mul_comm]
    have hswap : ∑ u ∈ S, (T.filter fun w ↦ G.Adj u w).card =
        ∑ w ∈ T, (S.filter fun u ↦ G.Adj u w).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    exact Nat.le_of_mul_le_mul_left (hleft ▸ hswap ▸ hright) hd
  obtain ⟨f, hinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
    fun v ↦ (mem_neighborFinset G v _).mp (hft v)⟩

private lemma exists_isCycle_of_perm_adj_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {π : Equiv.Perm V} (hπ : ∀ v, G.Adj v (π v)) (v : V) [DecidablePred (π.SameCycle v)] :
    let O := Finset.univ.filter (π.SameCycle v)
    2 ≤ O.card ∧ (3 ≤ O.card →
      ∃ c : G.Walk v v, c.IsCycle ∧ c.length = O.card ∧ (∀ x, x ∈ c.support ↔ x ∈ O) ∧
        ∀ e ∈ c.edges, ∃ x ∈ O, e = s(x, π x)) := by
  classical
  intro O
  have hvO : v ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Equiv.Perm.SameCycle.refl π v⟩
  have h2 : 2 ≤ O.card := by
    have hsub : ({v, π v} : Finset V) ⊆ O := fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hvO)
      fun h ↦ (Finset.mem_singleton.mp h) ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_apply_right.mpr .rfl⟩
    simpa [Finset.card_pair (hπ v).ne] using Finset.card_le_card hsub
  refine ⟨h2, fun h3 ↦ ?_⟩; have hcycOn : π.IsCycleOn (O : Set V) := by
    refine ⟨⟨fun x hx ↦ ?_, fun x _ y _ heq ↦ π.injective heq, fun y hy ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
    · simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Equiv.Perm.sameCycle_apply_right.mpr hx
    · simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨π.symm y, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_symm_apply_right.mpr hy⟩, π.apply_symm_apply y⟩
    · simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hx.symm.trans hy
  let n := O.card - 3; have hn : n + 3 = O.card := by omega
  have hxO : ∀ i : Fin (n + 3), (π ^ i.val) v ∈ O := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_pow_right.mpr (.refl π v)⟩
  have hf_edge : ∀ a b : Fin (n + 3), (cycleGraph (n + 3)).Adj a b →
      ∃ x ∈ O, s((π ^ a.val) v, (π ^ b.val) v) = s(x, π x) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · obtain ⟨x, hx, h⟩ := this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.ne.symm)
      exact ⟨x, hx, Sym2.eq_swap.trans h⟩
    rcases cycleGraph_adj'.mp hab with h | h
    · have ha0 : a.val = 0 := by rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at h; omega
      have hb_last : b.val = n + 2 := by
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at h; omega
      refine ⟨(π ^ b.val) v, hxO b, ?_⟩
      have hpow : π ((π ^ (n + 2)) v) = v := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show n + 2 + 1 = O.card by omega,
          hcycOn.pow_card_apply hvO]
      rw [ha0, pow_zero, Equiv.Perm.coe_one, id_eq, Sym2.eq_swap, hb_last, hpow]
    · have hb_succ : b.val = a.val + 1 := by
        rw [Fin.sub_val_of_le (Fin.le_of_lt hlt)] at h; omega
      refine ⟨(π ^ a.val) v, hxO a, ?_⟩
      rw [hb_succ, pow_succ', Equiv.Perm.mul_apply]
  let f : cycleGraph (n + 3) →g G :=
    { toFun := fun i ↦ (π ^ i.val) v,
      map_rel' := fun {a b} hab ↦ by
        obtain ⟨x, _, hx⟩ := hf_edge a b hab
        rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hπ x
        · rw [h1, h2]; exact (hπ x).symm }
  let c : G.Walk v v := ((cycleGraph.cycle n).map f).copy (by simp [f]) (by simp [f])
  refine ⟨c, (Walk.isCycle_copy _ _).mpr ((cycleGraph.isCycle_cycle).map fun i j hij ↦
    Fin.ext (hcycOn.injOn_pow_apply hvO (hn ▸ i.isLt) (hn ▸ j.isLt) hij)), by simp [c, hn],
    fun x ↦ ?_, fun e he ↦ ?_⟩
  · simp only [c, Walk.support_copy, Walk.support_map, List.mem_map]
    refine ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ hxO i, fun hx ↦ ?_⟩
    obtain ⟨k, hk, hkx⟩ := hcycOn.exists_pow_eq hvO hx
    exact ⟨⟨k, hn.symm ▸ hk⟩, cycleGraph.mem_support_cycle _, hkx⟩
  · rw [show c.edges = ((cycleGraph.cycle n).map f).edges from Walk.edges_copy _ _ _,
      Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with | _ a b =>
    exact hf_edge a b ((cycleGraph.cycle n).adj_of_mem_edges he')

/-- **Orbit cycle lemma**: given a permutation `π` with `G.Adj v (π v)` for all `v`, each
`π`-orbit `O` at `v` has cardinality at least `2`, and whenever `3 ≤ O.card`, it is spanned by
a simple cycle `c : G.Walk v v` of length `O.card` in `G` whose edges are `{x, π x}` for
`x ∈ O`. -/
theorem exists_isCycle_of_perm_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {π : Equiv.Perm V} (hπ : ∀ v, G.Adj v (π v)) (v : V) [DecidablePred (π.SameCycle v)] :
    let O := Finset.univ.filter (π.SameCycle v)
    2 ≤ O.card ∧ (3 ≤ O.card →
      ∃ c : G.Walk v v, c.IsCycle ∧ c.length = O.card ∧ (∀ x, x ∈ c.support ↔ x ∈ O) ∧
        ∀ e ∈ c.edges, ∃ x ∈ O, e = s(x, π x)) :=
  exists_isCycle_of_perm_adj_aux hπ v

/-- **Hajnal–Tutte `{1, 2}`-factor theorem**: every finite `d`-regular simple graph with `1 ≤ d`
admits a spanning `{1, 2}`-factor `F : G.Subgraph` whose connected components are either edges
`K₂` (`K.supp.ncard = 2` with every vertex of `F`-degree `1`) or spanning simple cycles of
length at least `3` (`K.supp.ncard ≥ 3` with every vertex of `F`-degree `2` and all cycle edges
in `F.edgeSet`). -/
theorem IsRegularOfDegree.exists_one_two_factor {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    ∃ (F : G.Subgraph) (_ : ∀ v, Fintype (F.neighborSet v)),
      F.verts = Set.univ ∧ (∀ v, F.degree v = 1 ∨ F.degree v = 2) ∧
      ∀ K : F.coe.ConnectedComponent,
        (K.supp.ncard = 2 ∧ ∀ w ∈ K.supp, F.degree w.val = 1) ∨
        (3 ≤ K.supp.ncard ∧ (∀ w ∈ K.supp, F.degree w.val = 2) ∧
          ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ c.length = K.supp.ncard ∧
            {x : V | x ∈ c.support} = Subtype.val '' K.supp ∧
            ∀ e ∈ c.edges, e ∈ F.edgeSet) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨π, hπ⟩ := hreg.exists_perm_adj hd
  let F : G.Subgraph :=
    { verts := Set.univ, Adj := fun u v ↦ π u = v ∨ π v = u
      adj_sub := by
        rintro u v (rfl | rfl)
        · exact hπ u
        · exact (hπ v).symm
      edge_vert := fun _ ↦ Set.mem_univ _, symm.symm := fun _ _ h ↦ h.symm }
  let hfin : ∀ v, Fintype (F.neighborSet v) := fun _ ↦ Fintype.ofFinite _
  have hN : ∀ u : V, F.neighborSet u = {π u, π.symm u} := fun u ↦ Set.ext fun w ↦ by
    simp only [Subgraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, F]
    exact ⟨fun h ↦ h.elim (· ▸ Or.inl rfl) (fun h2 ↦ Or.inr ((Equiv.eq_symm_apply π).mpr h2)),
      fun h ↦ h.elim (· ▸ Or.inl rfl) (fun h2 ↦ Or.inr ((Equiv.eq_symm_apply π).mp h2))⟩
  have hdeg_eq : ∀ u : V, @Subgraph.degree _ G F u (hfin u) = ({π u, π.symm u} : Set V).ncard :=
    fun u ↦ by rw [Subgraph.degree, Set.fintypeCard_eq_ncard, hN u]
  have hdeg_one : ∀ u : V, π u = π.symm u → @Subgraph.degree _ G F u (hfin u) = 1 :=
    fun u h ↦ by rw [hdeg_eq, h]; simp
  have hdeg_two : ∀ u : V, π u ≠ π.symm u → @Subgraph.degree _ G F u (hfin u) = 2 :=
    fun u h ↦ by rw [hdeg_eq]; exact Set.ncard_pair h
  refine ⟨F, hfin, rfl, fun v ↦
    if hsame : π v = π.symm v then Or.inl (hdeg_one v hsame) else Or.inr (hdeg_two v hsame),
    fun K ↦ ?_⟩
  obtain ⟨⟨v, hv⟩, rfl⟩ := K.exists_rep
  have hreach_iff : ∀ u : V,
      F.coe.Reachable ⟨v, Set.mem_univ v⟩ ⟨u, Set.mem_univ u⟩ ↔ π.SameCycle v u := fun u ↦
    ⟨fun ⟨p⟩ ↦ by
      have hstep : ∀ {a b : F.verts}, F.coe.Walk a b → π.SameCycle a.val b.val := fun q ↦ by
        induction q with
        | nil => exact .refl π _
        | @cons a _ _ hab _ ih =>
          exact (hab.elim (· ▸ Equiv.Perm.sameCycle_apply_right.mpr .rfl)
            (· ▸ Equiv.Perm.sameCycle_apply_left.mpr .rfl)).trans ih
      exact hstep p, fun hsc ↦
      let ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      have hpow : ∀ m : ℕ, F.coe.Reachable ⟨v, Set.mem_univ v⟩ ⟨(π ^ m) v, Set.mem_univ _⟩ :=
        fun m ↦ Nat.rec (by simp) (fun _ ih ↦ ih.trans
          (Adj.reachable (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply])))) m
      hk ▸ hpow k⟩
  let O := Finset.univ.filter (π.SameCycle v)
  have hKeq : Subtype.val '' (F.coe.connectedComponentMk ⟨v, hv⟩).supp = (O : Set V) := by
    ext x; simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      Subtype.exists, Finset.mem_coe, O, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, _, hy, hyx⟩ ↦ hyx ▸ (reachable_comm.trans (hreach_iff y)).mp hy,
      fun h ↦ ⟨x, Set.mem_univ _, (reachable_comm.trans (hreach_iff x)).mpr h, rfl⟩⟩
  have hncard : (F.coe.connectedComponentMk ⟨v, hv⟩).supp.ncard = O.card := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hKeq, Set.ncard_coe_finset]
  obtain ⟨h2, hcyc⟩ := exists_isCycle_of_perm_adj_aux hπ v; have h2' : 2 ≤ O.card := h2
  by_cases hcard2 : O.card = 2
  · refine Or.inl ⟨hncard.trans hcard2, fun w hw ↦ hdeg_one w.val ?_⟩
    have hwO : w.val ∈ O := by rw [← Finset.mem_coe, ← hKeq]; exact ⟨w, hw, rfl⟩
    have hwsc : π.SameCycle v w.val := (Finset.mem_filter.mp hwO).2
    by_contra hne
    have h1 : w.val ≠ π w.val := (hπ w.val).ne
    have h2n : w.val ≠ π.symm w.val := fun heq ↦ h1 (by simpa using congrArg π heq.symm)
    have hsub3 : ({w.val, π w.val, π.symm w.val} : Finset V) ⊆ O := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hwO
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_apply_right.mpr hwsc⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_symm_apply_right.mpr hwsc⟩
    have h3le : 3 ≤ ({w.val, π w.val, π.symm w.val} : Finset V).card := by
      have hnot : w.val ∉ ({π w.val, π.symm w.val} : Finset V) := by simp [h1, h2n]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne]
    have := h3le.trans (Finset.card_le_card hsub3); omega
  · have h3O : 3 ≤ O.card := by omega
    obtain ⟨c, hc, hlen, hsupp, hedges⟩ := hcyc h3O
    have h3K : 3 ≤ (F.coe.connectedComponentMk ⟨v, hv⟩).supp.ncard := by rw [hncard]; omega
    refine Or.inr ⟨h3K, fun w hw ↦ hdeg_two w.val fun heq ↦ ?_, v, c, hc, hlen.trans hncard.symm,
      ?_, fun e he ↦ ?_⟩
    · have hwO : w.val ∈ O := by rw [← Finset.mem_coe, ← hKeq]; exact ⟨w, hw, rfl⟩
      have hwsc : π.SameCycle v w.val := (Finset.mem_filter.mp hwO).2
      have hinv : π (π w.val) = w.val := by rw [heq, π.apply_symm_apply]
      have hpow2 : ∀ m : ℕ, (π ^ m) w.val = w.val ∨ (π ^ m) w.val = π w.val := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rcases ih with h | h <;> simp [pow_succ', h, hinv]
      have hOsub : O ⊆ {w.val, π w.val} := fun x hx ↦ by
        obtain ⟨m, rfl⟩ := (hwsc.symm.trans (Finset.mem_filter.mp hx).2).exists_nat_pow_eq
        simpa [Finset.mem_insert, Finset.mem_singleton] using hpow2 m
      have := (Finset.card_le_card hOsub).trans Finset.card_le_two; omega
    · ext x; change x ∈ c.support ↔ x ∈ Subtype.val '' (F.coe.connectedComponentMk ⟨v, hv⟩).supp
      rw [hKeq, Finset.mem_coe]; exact hsupp x
    · obtain ⟨x, _, rfl⟩ := hedges e he
      exact F.mem_edgeSet.mpr (Or.inl rfl)

end HajnalTutte

/-! ### 3. Henning–Yeo Matching Bounds -/

section HenningYeo

private lemma gallaiEdmonds_comp_closed {V : Type*} [Fintype V]
    {G : SimpleGraph V} {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ) :
    ∀ u ∈ K, ∀ w, G.Adj u w → w ∈ K ∨ w ∈ G.gallaiEdmondsA Finset.univ := by
  classical
  obtain ⟨hCbasic, hCclosed, _, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  intro u hu w huw; by_cases hwD : w ∈ G.gallaiEdmondsD Finset.univ
  · exact Or.inl (hCclosed K hK u hu w hwD huw)
  · exact Or.inr (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ w, hwD, u, (hCbasic K hK).2.1 hu, huw⟩)

private lemma even_cutEdges_self {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) : Even (cutEdges G T T) := by
  classical
  let P := (T ×ˢ T).filter fun p ↦ G.Adj p.1 p.2
  let E : Finset (Sym2 V) := P.image fun p ↦ s(p.1, p.2)
  have hfib : ∀ e ∈ E, (P.filter fun p ↦ s(p.1, p.2) = e).card = 2 := fun e he ↦ by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨habT, hadj⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habT
    have hne : (a, b) ≠ (b, a) := fun h ↦ G.ne_of_adj hadj (congrArg Prod.fst h)
    rw [show P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} from by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, P, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hu, hv⟩, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩]
    exact Finset.card_pair hne
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2))
    (s := P) (t := E) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
  change cutEdges G T T = _ at hsum
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact ⟨E.card, hsum.trans (two_mul _)⟩

private lemma two_le_cutEdges_of_even_mul {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) {T A : Finset V} (hTne : T.Nonempty)
    (hAne : A.Nonempty) (hdisj : Disjoint T A) (heven : Even (k * T.card))
    (hclosed : ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ T ∨ w ∈ A) : 2 ≤ cutEdges G T A := by
  have hpos := cutEdges_pos_of_connected hconn hTne hAne hdisj hclosed
  have hdeg := degree_sum_eq_cutEdges_add hreg hdisj hclosed
  obtain ⟨r, hr⟩ := even_cutEdges_self G T
  obtain ⟨s, hs⟩ := heven
  omega

private lemma gallaiEdmonds_cutEdges_even_of_even_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (heven : Even k) (hconn : G.Connected)
    (hAne : (G.gallaiEdmondsA Finset.univ).Nonempty)
    {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ) :
    2 ≤ cutEdges G K (G.gallaiEdmondsA Finset.univ) := by
  classical
  let ⟨hCbasic, _, _, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  exact two_le_cutEdges_of_even_mul hreg hconn (hCbasic K hK).1 hAne
    (Finset.disjoint_of_subset_left (hCbasic K hK).2.1
      (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ))
    (heven.mul_right K.card) (gallaiEdmonds_comp_closed hK)

private lemma gallaiEdmondsComps_le_one_of_A_eq_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hA : G.gallaiEdmondsA Finset.univ = ∅) :
    (G.gallaiEdmondsComps Finset.univ).card ≤ 1 := by
  classical
  obtain ⟨hCbasic, hCclosed, hCdisj, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  by_contra hgt
  obtain ⟨K₁, hK₁, K₂, hK₂, hne⟩ := Finset.one_lt_card.mp (by omega :
    1 < (G.gallaiEdmondsComps Finset.univ).card)
  obtain ⟨u, hu⟩ := (hCbasic K₁ hK₁).1; obtain ⟨v, hv⟩ := (hCbasic K₂ hK₂).1
  have hwalk_stay : ∀ {a b : V}, G.Walk a b → a ∈ K₁ → b ∈ K₁ := fun p ↦ by
    induction p with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      intro hx; have hyD : y ∈ G.gallaiEdmondsD Finset.univ := by
        by_contra hyD
        have hyA := mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ y, hyD, x, (hCbasic K₁ hK₁).2.1 hx, hxy⟩
        rw [hA] at hyA; exact Finset.notMem_empty y hyA
      exact ih (hCclosed K₁ hK₁ x hx y hyD hxy)
  obtain ⟨p⟩ := hconn.preconnected u v
  exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne) (hwalk_stay p hu) hv

/-- **Henning–Yeo matching bound (even degree)**: for a finite connected `k`-regular graph with
`Even k` and `2 ≤ k`,
`min (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2))) ((Fintype.card V - 1 : ℝ) / 2)`
is at most `(G.maxMatchingSize : ℝ)`. -/
theorem IsRegularOfDegree.henning_yeo_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hconn : G.Connected)
    (heven : Even k) (hk : 2 ≤ k) :
    min (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2)))
        ((Fintype.card V - 1 : ℝ) / 2) ≤ (G.maxMatchingSize : ℝ) := by
  classical
  obtain ⟨_, hform⟩ := G.gallai_edmonds_structure Finset.univ
  obtain ⟨hCbasic, _, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  set A := G.gallaiEdmondsA Finset.univ; set D := G.gallaiEdmondsD Finset.univ
  set Comps := G.gallaiEdmondsComps Finset.univ
  have hnu : 2 * G.maxMatchingSize + Comps.card = Fintype.card V + A.card := by
    have := G.maxMatchedOn_univ_eq_two_mul_maxMatchingSize; rw [Finset.card_univ] at hform; omega
  by_cases hA0 : A = ∅
  · have := gallaiEdmondsComps_le_one_of_A_eq_empty hconn hA0; rw [hA0, Finset.card_empty] at hnu
    have : 2 * (G.maxMatchingSize : ℝ) + (Comps.card : ℝ) = Fintype.card V := by exact_mod_cast hnu
    exact min_le_of_right_le (by linarith [show (Comps.card : ℝ) ≤ 1 by exact_mod_cast ‹_›])
  · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA0
    let C₁ := Comps.filter fun K ↦ cutEdges G K A < k
    let C₂ := Comps.filter fun K ↦ k ≤ cutEdges G K A
    have hC_disj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun K h1 h2 ↦ by
      simp only [C₁, C₂, Finset.mem_filter] at h1 h2; omega
    have hC_un : C₁ ∪ C₂ = Comps := Finset.ext fun K ↦ by
      simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
        by_cases hlt : cutEdges G K A < k
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩⟩
    have hC_split : C₁.card + C₂.card = Comps.card := by
      rw [← Finset.card_union_of_disjoint hC_disj, hC_un]
    have hK_large : ∀ K ∈ C₁, k + 1 ≤ K.card := fun K hK ↦ by
      obtain ⟨hKComps, _⟩ := Finset.mem_filter.mp hK; by_contra hle
      have := cutEdges_ge_k_of_card_le hreg (hCbasic K hKComps).1 (by omega)
        (Finset.disjoint_of_subset_left (hCbasic K hKComps).2.1 hdisjDA)
        (gallaiEdmonds_comp_closed hKComps); omega
    have hedge_sum : 2 * C₁.card + k * C₂.card ≤ k * A.card := by
      have := sum_cutEdges_swap_le hreg A Comps hCdisj
      have : ∑ K ∈ Comps, cutEdges G K A = (∑ K ∈ C₁, cutEdges G K A) + ∑ K ∈ C₂, cutEdges G K A :=
        by rw [← hC_un, Finset.sum_union hC_disj]
      have := mul_card_le_sum C₁ 2 (fun K ↦ cutEdges G K A) fun K hK ↦
        gallaiEdmonds_cutEdges_even_of_even_deg hreg heven hconn hAne (Finset.mem_filter.mp hK).1
      have := mul_card_le_sum C₂ k (fun K ↦ cutEdges G K A) fun K hK ↦ (Finset.mem_filter.mp hK).2
      omega
    have hvert_sum : A.card + (k + 1) * C₁.card + C₂.card ≤ Fintype.card V := by
      have : D.card = ∑ K ∈ Comps, K.card := by rw [← hCun, Finset.card_biUnion hCdisj]; rfl
      have : A.card + D.card ≤ Fintype.card V := by
        rw [add_comm, ← Finset.card_union_of_disjoint hdisjDA]; exact Finset.card_le_univ _
      have : ∑ K ∈ Comps, K.card = (∑ K ∈ C₁, K.card) + ∑ K ∈ C₂, K.card := by
        rw [← hC_un, Finset.sum_union hC_disj]
      have := mul_card_le_sum C₁ (k + 1) Finset.card hK_large
      have := mul_card_le_sum C₂ 1 Finset.card fun K hK ↦
        Finset.card_pos.mpr (hCbasic K (Finset.mem_filter.mp hK).1).1; omega
    have hedZ : (2 : ℤ) * C₁.card + k * C₂.card ≤ k * A.card := by exact_mod_cast hedge_sum
    have hvtZ : (A.card : ℤ) + (k + 1) * C₁.card + C₂.card ≤ Fintype.card V := by
      exact_mod_cast hvert_sum
    have hnuZ : (2 : ℤ) * G.maxMatchingSize + C₁.card + C₂.card = Fintype.card V + A.card := by
      exact_mod_cast (by omega : 2 * G.maxMatchingSize + C₁.card + C₂.card = _)
    have := mul_le_mul_of_nonneg_left hedZ (by omega : (0 : ℤ) ≤ k + 2)
    have := mul_le_mul_of_nonneg_left hvtZ (by omega : (0 : ℤ) ≤ k - 2)
    have : 0 ≤ (2 * (k : ℤ) - 4) * C₂.card := mul_nonneg (by omega) (Nat.cast_nonneg _)
    have hboundR : (2 * ((k : ℝ) ^ 2 + k + 2)) * (G.maxMatchingSize : ℝ) ≥
        ((k : ℝ) ^ 2 + 4) * Fintype.card V := by
      exact_mod_cast (by nlinarith : (2 * (k ^ 2 + k + 2 : ℤ)) * G.maxMatchingSize ≥
        (k ^ 2 + 4 : ℤ) * Fintype.card V)
    exact min_le_of_left_le ((div_le_iff₀ (by positivity)).mpr (by linarith))

private lemma gallaiEdmonds_evenComps_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let A := G.gallaiEdmondsA Finset.univ
    let D := G.gallaiEdmondsD Finset.univ
    let C := Finset.univ \ (D ∪ A)
    let GC := G.induce (C : Set V)
    let ℰ : Finset (Finset V) :=
      Finset.univ.image fun c : GC.ConnectedComponent ↦ c.supp.toFinset.image Subtype.val
    (∀ E ∈ ℰ, E.Nonempty ∧ E ⊆ C ∧ Even E.card ∧ ∀ u ∈ E, ∀ w ∈ C, G.Adj u w → w ∈ E) ∧
    (ℰ : Set (Finset V)).PairwiseDisjoint id ∧ ℰ.biUnion id = C := by
  intro A D C GC ℰ
  let EOf : GC.ConnectedComponent → Finset V := fun c ↦ c.supp.toFinset.image Subtype.val
  have hE_ne : ∀ c, (EOf c).Nonempty := fun c ↦ ⟨c.nonempty_supp.some.val,
    Finset.mem_image.mpr ⟨c.nonempty_supp.some, Set.mem_toFinset.mpr c.nonempty_supp.some_mem, rfl⟩⟩
  have hE_sub : ∀ c, EOf c ⊆ C := fun c x hx ↦ by
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
    exact hy ▸ y.property
  have hE_closed_C : ∀ c, ∀ u ∈ EOf c, ∀ w ∈ C, G.Adj u w → w ∈ EOf c := fun c u hu w hwC huw ↦ by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨⟨w, hwC⟩, Set.mem_toFinset.mpr
      (c.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hu') huw), rfl⟩
  have hℰ_disj : (ℰ : Set (Finset V)).PairwiseDisjoint id := fun E₁ hE₁ E₂ hE₂ hne ↦ by
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₁)
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₂)
    change Disjoint (EOf c₁) (EOf c₂); rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨x₂, hx₂, hxx⟩ := Finset.mem_image.mp hx2; have : x₂ = x₁ := Subtype.ext hxx; subst this
    exact (fun h ↦ hne (congrArg EOf h)) (ConnectedComponent.eq_of_common_vertex
      (Set.mem_toFinset.mp hx₁) (Set.mem_toFinset.mp hx₂))
  have hℰ_biUnion : ℰ.biUnion id = C := by
    ext x; simp only [ℰ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, hxE⟩ ↦ hE_sub c hxE, fun hxC ↦
      ⟨EOf (GC.connectedComponentMk ⟨x, hxC⟩), ⟨_, rfl⟩, Finset.mem_image.mpr
        ⟨⟨x, hxC⟩, Set.mem_toFinset.mpr ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩⟩
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  obtain ⟨hmA, _⟩ := G.gallai_edmonds_tightness hm hmax
  have hE_even : ∀ c, Even (EOf c).card := fun c ↦ by
    let mE : V → Option V := fun x ↦ if x ∈ EOf c then m x else none
    have hmE_into : ∀ x ∈ EOf c, ∃ y ∈ EOf c, m x = some y := fun x hx ↦ by
      have hxC := hE_sub c hx
      have hxnotD : x ∉ D := fun h ↦ (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left _ h)
      have hxnotA : x ∉ A := fun h ↦ (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_right _ h)
      have hsome : (m x).isSome := by by_contra hnone; exact hxnotD (mem_gallaiEdmondsD.mpr
        ⟨Finset.mem_univ x, m, hm, hmax, Option.not_isSome_iff_eq_none.mp hnone⟩)
      obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hsome; have hadj := (hm.1 x y hxy).2.2
      exact ⟨y, hE_closed_C c x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h ↦
        (Finset.mem_union.mp h).elim
          (fun hyD ↦ hxnotA (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ x, hxnotD, y, hyD, hadj.symm⟩))
          (fun hyA ↦ let ⟨_, hvD, hyv⟩ := hmA y hyA
            hxnotD (Option.some.inj ((hm.2 x y hxy).symm.trans hyv) ▸ hvD))⟩) hadj, hxy⟩
    have hmE : G.IsMatchOn (EOf c) mE := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩ <;>
        (by_cases hx : x ∈ EOf c; swap; · simp only [mE, hx, ↓reduceIte] at hxy; cases hxy) <;>
        (simp only [mE, hx, ↓reduceIte] at hxy; obtain ⟨z, hz, hxz⟩ := hmE_into x hx)
      · exact ⟨hx, Option.some.inj (hxz.symm.trans hxy) ▸ hz, (hm.1 x y hxy).2.2⟩
      · simp [mE, Option.some.inj (hxz.symm.trans hxy) ▸ hz, hm.2 x y hxy]
    have hmatchedE : matchedOn (EOf c) mE = (EOf c).card := by
      rw [matchedOn_def]; congr 1; ext x; simp only [Finset.mem_filter, mE]
      exact ⟨And.left, fun hx ↦ let ⟨_, _, hxy⟩ := hmE_into x hx; ⟨hx, by simp [hx, hxy]⟩⟩
    exact hmatchedE ▸ even_matchedOn hmE
  refine ⟨fun E hE ↦ ?_, hℰ_disj, hℰ_biUnion⟩
  dsimp only [ℰ] at hE; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hE
  exact ⟨hE_ne c, hE_sub c, hE_even c, hE_closed_C c⟩

private lemma gallaiEdmonds_conn_ineq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (A : Finset V) (hAne : A.Nonempty) (CompAll : Finset (Finset V))
    (hCompAll_disj : (CompAll : Set (Finset V)).PairwiseDisjoint id)
    (hCompAll_ne : ∀ T ∈ CompAll, T.Nonempty)
    (hCompAll_closed : ∀ T ∈ CompAll, ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ T ∨ w ∈ A)
    (hcovAll : ∀ v : V, v ∈ A ∨ v ∈ CompAll.biUnion id)
    (hdisjAll : Disjoint A (CompAll.biUnion id)) :
    A.card + CompAll.card ≤
      (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A).card +
        (∑ T ∈ CompAll, cutEdges G T A) + 1 := by
  classical
  let VH := ↥A ⊕ ↥CompAll; let H : SimpleGraph VH := {
    Adj := fun x y ↦ match x, y with
      | .inl a₁, .inl a₂ => G.Adj a₁.val a₂.val | .inl a, .inr T => ∃ u ∈ T.val, G.Adj a.val u
      | .inr T, .inl a => ∃ u ∈ T.val, G.Adj u a.val | .inr _, .inr _ => False
    symm.symm := fun x y h ↦ by rcases x with a₁ | T₁ <;> rcases y with a₂ | T₂ <;> first
      | exact h.symm | exact h | (rcases h with ⟨u, hu, hadj⟩; exact ⟨u, hu, hadj.symm⟩)
    loopless.irrefl := fun x h ↦ by cases x with | inl _ => exact G.irrefl h | inr _ => exact h }
  have hH_conn : H.Connected := by
    have pickT : ∀ v ∉ A, ∃ T ∈ CompAll, v ∈ T :=
      fun v hv ↦ Finset.mem_biUnion.mp ((hcovAll v).resolve_left hv)
    let mapV : V → VH := fun v ↦ if hvA : v ∈ A then .inl ⟨v, hvA⟩
      else .inr ⟨(pickT v hvA).choose, (pickT v hvA).choose_spec.1⟩
    have hmapV_adj : ∀ {u w : V}, G.Adj u w → mapV u = mapV w ∨ H.Adj (mapV u) (mapV w) := by
      intro u w huw; by_cases huA : u ∈ A <;> by_cases hwA : w ∈ A
      · right; simpa [mapV, huA, hwA, H] using huw
      · right; simpa [mapV, huA, hwA, H] using ⟨w, (pickT w hwA).choose_spec.2, huw⟩
      · right; simpa [mapV, huA, hwA, H] using ⟨u, (pickT u huA).choose_spec.2, huw⟩
      · left; have hu_ex := pickT u huA; have hw_ex := pickT w hwA
        have hsameT : hu_ex.choose = hw_ex.choose := by
          by_contra hneT
          rcases hCompAll_closed _ hu_ex.choose_spec.1 u hu_ex.choose_spec.2 w huw with hT | hA'
          · exact Finset.disjoint_left.mp
              (hCompAll_disj hu_ex.choose_spec.1 hw_ex.choose_spec.1 hneT) hT hw_ex.choose_spec.2
          · exact hwA hA'
        simp only [mapV, huA, ↓reduceDIte, hwA]; exact congrArg Sum.inr (Subtype.ext hsameT)
    have hsurj : Function.Surjective mapV := by
      rintro (⟨a, ha⟩ | ⟨T, hT⟩); · exact ⟨a, by simp [mapV, ha]⟩
      · obtain ⟨u, huT⟩ := hCompAll_ne T hT
        have hu_notA : u ∉ A := fun huA ↦
          Finset.disjoint_left.mp hdisjAll huA (Finset.mem_biUnion.mpr ⟨T, hT, huT⟩)
        have hu_ex := pickT u hu_notA; have hTeq : hu_ex.choose = T := by
          by_contra hne; exact Finset.disjoint_left.mp
            (hCompAll_disj hu_ex.choose_spec.1 hT hne) hu_ex.choose_spec.2 huT
        exact ⟨u, by simp only [mapV, hu_notA, ↓reduceDIte]
                     exact congrArg Sum.inr (Subtype.ext hTeq)⟩
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl ⟨hAne.choose, hAne.choose_spec⟩⟩ }
    obtain ⟨u, rfl⟩ := hsurj x; obtain ⟨v, rfl⟩ := hsurj y
    obtain ⟨p⟩ := hconn.preconnected u v; induction p with
    | nil => exact .rfl
    | @cons x y z hxy _ ih => exact (hmapV_adj hxy).elim (· ▸ ih) (·.reachable.trans ih)
  have hH_verts : Fintype.card VH ≤ H.edgeFinset.card + 1 := by
    have h := hH_conn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, ← H.coe_edgeFinset, Nat.card_coe_set_eq,
      Set.ncard_coe_finset] at h
  let EA := H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v.isLeft
  let EB := H.edgeFinset.filter fun e ↦ ∃ v ∈ e, v.isRight
  have hcovE : H.edgeFinset ⊆ EA ∪ EB := fun e he ↦ by
    by_cases hL : ∀ v ∈ e, v.isLeft
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hL⟩)
    · push Not at hL; obtain ⟨v, hve, hvL⟩ := hL; exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨he, v, hve, by rcases v with _ | _ <;> simp_all⟩)
  let fA : VH → V := fun x ↦ match x with | .inl a => a.val | .inr _ => hAne.choose
  have hL_ex : ∀ e ∈ EA, e ∈ H.edgeFinset ∧ ∃ a₁ a₂ : ↥A, e = s(.inl a₁, .inl a₂) := fun e he ↦ by
    obtain ⟨heH, hL⟩ := Finset.mem_filter.mp he; refine ⟨heH, ?_⟩
    induction e using Sym2.ind with | _ x y =>
    rcases x with a₁ | _; swap; · exact absurd (hL _ (Sym2.mem_mk_left _ _)) (by simp)
    rcases y with a₂ | _; swap; · exact absurd (hL _ (Sym2.mem_mk_right _ _)) (by simp)
    exact ⟨a₁, a₂, rfl⟩
  have hEA_le : EA.card ≤ (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A).card := by
    refine Finset.card_le_card_of_injOn (Sym2.map fA) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · obtain ⟨heH, a₁, a₂, rfl⟩ := hL_ex e he
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (H.mem_edgeFinset.mp heH),
        fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ a₁.property) (· ▸ a₂.property)⟩
    · obtain ⟨_, a₁, b₁, rfl⟩ := hL_ex e₁ he₁; obtain ⟨_, a₂, b₂, rfl⟩ := hL_ex e₂ he₂
      simp only [Sym2.map_mk, fA, Sym2.eq_iff] at heq; rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        [rw [Subtype.ext ha, Subtype.ext hb]; rw [Subtype.ext ha, Subtype.ext hb, Sym2.eq_swap]]
  have hEB_le : EB.card ≤ ∑ T ∈ CompAll, cutEdges G T A := by
    have hEB_sub : EB ⊆ Finset.univ.biUnion fun T : ↥CompAll ↦ H.incidenceFinset (.inr T) :=
      fun e he ↦ by
        obtain ⟨heH, v, hve, hvR⟩ := Finset.mem_filter.mp he
        rcases v with _ | T
        · simp at hvR
        · exact Finset.mem_biUnion.mpr
            ⟨T, Finset.mem_univ T, H.mem_incidenceFinset.mpr ⟨H.mem_edgeFinset.mp heH, hve⟩⟩
    have hdegT : ∀ T : ↥CompAll, H.degree (.inr T) ≤ cutEdges G T.val A := fun T ↦ by
      rw [← H.card_neighborFinset_eq_degree, cutEdges]; let gT : VH → V × V := fun x ↦ match x with
        | .inl a => if h : ∃ u ∈ T.val, G.Adj u a.val then (h.choose, a.val) else (a.val, a.val)
        | .inr _ => (hAne.choose, hAne.choose)
      refine Finset.card_le_card_of_injOn gT (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      · rw [Finset.mem_coe, mem_neighborFinset] at hx; rcases x with a | _
        · have hex : ∃ u ∈ T.val, G.Adj u a.val := hx; simp only [gT, hex, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hex.choose_spec.1, a.property⟩,
            hex.choose_spec.2⟩
        · exact False.elim hx
      · rw [Finset.mem_coe, mem_neighborFinset] at hx₁ hx₂
        rcases x₁ with a₁ | _; swap; · exact False.elim hx₁
        rcases x₂ with a₂ | _; swap; · exact False.elim hx₂
        have h1 : ∃ u ∈ T.val, G.Adj u a₁.val := hx₁; have h2 : ∃ u ∈ T.val, G.Adj u a₂.val := hx₂
        simp only [gT, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
        exact congrArg Sum.inl (Subtype.ext heq.2)
    have hsum : EB.card ≤ ∑ T : ↥CompAll, cutEdges G T.val A :=
      (Finset.card_le_card hEB_sub).trans <| (Finset.card_biUnion_le).trans <|
        (Finset.sum_congr rfl fun T _ ↦ H.card_incidenceFinset_eq_degree _).trans_le <|
          Finset.sum_le_sum fun T _ ↦ hdegT T
    rwa [Finset.sum_coe_sort CompAll (fun T ↦ cutEdges G T A)] at hsum
  have : Fintype.card VH = A.card + CompAll.card := by simp [VH, Fintype.card_sum, Fintype.card_coe]
  have := (Finset.card_le_card hcovE).trans (Finset.card_union_le EA EB); omega

private lemma henning_yeo_odd_algebra (k n s a b c eS eA eB eE cA cB cE : ℤ)
    (hk : 3 ≤ k) (ha_le : k * a ≤ eA) (ha_c : a ≤ cA) (hb_le : b ≤ eB) (hb_c : (k + 2) * b ≤ cB)
    (he_le : 2 * c ≤ eE) (hc_c : 2 * c ≤ cE) (hc0 : 0 ≤ c)
    (hdeg : 2 * eS + eA + eB + eE = k * s) (hvert : s + cA + cB + cE = n)
    (hconn : s + a + b + c ≤ eS + eA + eB + eE + 1) (heS : 0 ≤ eS) :
    (k ^ 3 - 3 * k) * (a + b) ≤
      (k ^ 3 - 3 * k) * s + (k ^ 2 - 3 * k + 2) * n + (2 * k - 2) := by
  let l1 : ℤ := k ^ 2 + k - 4; let l2 : ℤ := k ^ 2 - 3 * k + 2; let l3 : ℤ := 2 * k - 2
  have hl1_sub : 0 ≤ l1 - l3 := by dsimp [l1, l3]; nlinarith
  have hl2 : 0 ≤ l2 := by dsimp [l2]; nlinarith
  have hl3 : 0 ≤ l3 := by dsimp [l3]; omega
  have h2l1 : 0 ≤ 2 * l1 - l3 := by dsimp [l1, l3]; nlinarith
  have hA : (k ^ 3 - 3 * k) * a ≤ (l1 - l3) * eA + l2 * cA + l3 * a := by
    have := mul_le_mul_of_nonneg_left ha_le hl1_sub; have := mul_le_mul_of_nonneg_left ha_c hl2
    have : (l1 - l3) * (k * a) + l2 * a + l3 * a = (k ^ 3 - 3 * k) * a := by
      dsimp [l1, l2, l3]; ring
    linarith
  have hB : (k ^ 3 - 3 * k) * b ≤ (l1 - l3) * eB + l2 * cB + l3 * b := by
    have := mul_le_mul_of_nonneg_left hb_le hl1_sub; have := mul_le_mul_of_nonneg_left hb_c hl2
    have : (l1 - l3) * b + l2 * ((k + 2) * b) + l3 * b = (k ^ 3 - 3 * k) * b := by
      dsimp [l1, l2, l3]; ring
    linarith
  have hE : 0 ≤ (l1 - l3) * eE + l2 * cE + l3 * c := by
    have := mul_le_mul_of_nonneg_left he_le hl1_sub; have := mul_le_mul_of_nonneg_left hc_c hl2
    have := mul_nonneg (by dsimp [l1, l2, l3]; nlinarith : 0 ≤ 2 * (l1 - l3) + 2 * l2 + l3) hc0
    linarith
  have := mul_nonneg h2l1 heS
  have := mul_nonneg hl3 (by linarith : 0 ≤ eS + eA + eB + eE + 1 - (s + a + b + c))
  have hid : ((l1 - l3) * eA + l2 * cA + l3 * a) + ((l1 - l3) * eB + l2 * cB + l3 * b) +
      ((l1 - l3) * eE + l2 * cE + l3 * c) + (2 * l1 - l3) * eS +
      l3 * (eS + eA + eB + eE + 1 - (s + a + b + c)) = (k ^ 3 - 3 * k) * s + l2 * n + l3 := by
    calc _ = l1 * (2 * eS + eA + eB + eE) + l2 * (s + cA + cB + cE) + l3 - (l2 + l3) * s := by
          dsimp [l1, l2, l3]; ring
      _ = l1 * (k * s) + l2 * n + l3 - (l2 + l3) * s := by rw [hdeg, hvert]
      _ = (k ^ 3 - 3 * k) * s + l2 * n + l3 := by dsimp [l1, l2, l3]; ring
  linarith

private lemma gallaiEdmonds_odd_deg_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (hodd : Odd k) (hk : 3 ≤ k)
    (hAne : (G.gallaiEdmondsA Finset.univ).Nonempty) :
    ((k : ℤ) ^ 3 - 3 * k) * (G.gallaiEdmondsComps Finset.univ).card ≤
      ((k : ℤ) ^ 3 - 3 * k) * (G.gallaiEdmondsA Finset.univ).card +
        ((k : ℤ) ^ 2 - 3 * k + 2) * Fintype.card V + (2 * k - 2) := by
  classical
  set A := G.gallaiEdmondsA Finset.univ; set D := G.gallaiEdmondsD Finset.univ
  set C := Finset.univ \ (D ∪ A); set Comps := G.gallaiEdmondsComps Finset.univ
  let 𝒜 := Comps.filter fun K ↦ K.card ≤ k; let ℬ := Comps.filter fun K ↦ k < K.card
  let ℰ := Finset.univ.image fun c : (G.induce (C : Set V)).ConnectedComponent ↦
    c.supp.toFinset.image Subtype.val
  let eS := (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A).card
  obtain ⟨hoddC, _⟩ := G.gallai_edmonds_structure Finset.univ
  obtain ⟨hCbasic, _, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  obtain ⟨hℰ_props, hℰ_disj, hℰ_biUnion⟩ := gallaiEdmonds_evenComps_props G
  have hD_C_no_edge : ∀ u ∈ D, ∀ w ∈ C, ¬ G.Adj u w := fun u hu w hw hadj ↦
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ w,
      fun h ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h), u, hu, hadj⟩))
  have hE_closed : ∀ E ∈ ℰ, ∀ u ∈ E, ∀ w, G.Adj u w → w ∈ E ∨ w ∈ A := fun E hE u hu w huw ↦ by
    obtain ⟨_, hEC, _, hEcl⟩ := hℰ_props E hE
    by_cases hwA : w ∈ A
    · exact Or.inr hwA
    · exact Or.inl (hEcl u hu w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h ↦
        (Finset.mem_union.mp h).elim (fun hwD ↦ hD_C_no_edge w hwD u (hEC hu) huw.symm) hwA⟩) huw)
  have hAB_disj : Disjoint 𝒜 ℬ := Finset.disjoint_left.mpr fun K h1 h2 ↦ by
    simp only [𝒜, ℬ, Finset.mem_filter] at h1 h2; omega
  have hAB_union : 𝒜 ∪ ℬ = Comps := by
    ext K; simp only [𝒜, ℬ, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
      by_cases hle : K.card ≤ k
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩⟩
  have hComps_ℰ_disj : Disjoint Comps ℰ := Finset.disjoint_left.mpr fun T h1 h2 ↦
    let ⟨x, hx⟩ := (hCbasic T h1).1; (Finset.mem_sdiff.mp ((hℰ_props T h2).2.1 hx)).2
      (Finset.mem_union_left _ ((hCbasic T h1).2.1 hx))
  let CompAll := Comps ∪ ℰ
  have hCompAll_disj : (CompAll : Set (Finset V)).PairwiseDisjoint id := fun T₁ h1 T₂ h2 hne ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp h1) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp h2) with h2 | h2
    · exact hCdisj h1 h2 hne
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp
        ((hℰ_props T₂ h2).2.1 hx2)).2 (Finset.mem_union_left _ ((hCbasic T₁ h1).2.1 hx1))
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp
        ((hℰ_props T₁ h1).2.1 hx1)).2 (Finset.mem_union_left _ ((hCbasic T₂ h2).2.1 hx2))
    · exact hℰ_disj h1 h2 hne
  have hCompAll_biUnion : CompAll.biUnion id = D ∪ C := by
    change (Comps ∪ ℰ).biUnion id = D ∪ C
    rw [Finset.union_biUnion]; exact congrArg₂ (· ∪ ·) hCun hℰ_biUnion
  have hcovAll : ∀ v : V, v ∈ A ∨ v ∈ CompAll.biUnion id := fun v ↦ by
    rw [hCompAll_biUnion]
    by_cases hvA : v ∈ A
    · exact Or.inl hvA
    · by_cases hvD : v ∈ D
      · exact Or.inr (Finset.mem_union_left _ hvD)
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
          fun h ↦ (Finset.mem_union.mp h).elim hvD hvA⟩))
  have hdisjAll : Disjoint A (CompAll.biUnion id) := by
    rw [hCompAll_biUnion, Finset.disjoint_union_right]
    exact ⟨hdisjDA.symm, Finset.disjoint_left.mpr fun a haA haC ↦
      (Finset.mem_sdiff.mp haC).2 (Finset.mem_union_right _ haA)⟩
  have hdeg_all := sum_cutEdges_partition hreg A CompAll hCompAll_disj hcovAll hdisjAll
  have heS := cutEdges_self_eq_two_mul_edgesIn G A
  have hsum_split : ∑ T ∈ CompAll, cutEdges G T A =
      (∑ K ∈ 𝒜, cutEdges G K A) + (∑ K ∈ ℬ, cutEdges G K A) + ∑ E ∈ ℰ, cutEdges G E A := by
    change ∑ T ∈ Comps ∪ ℰ, cutEdges G T A = _
    rw [Finset.sum_union hComps_ℰ_disj, ← hAB_union, Finset.sum_union hAB_disj]
  have hvert_split : A.card + (∑ K ∈ 𝒜, K.card) + (∑ K ∈ ℬ, K.card) +
      ∑ E ∈ ℰ, E.card = Fintype.card V := by
    have hA_DC : Disjoint A (D ∪ C) := by rwa [← hCompAll_biUnion]
    have hun : A ∪ (D ∪ C) = Finset.univ := by ext v; simpa [← hCompAll_biUnion] using hcovAll v
    have : A.card + (D.card + C.card) = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxD hxC ↦
          (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left _ hxD)),
        ← Finset.card_union_of_disjoint hA_DC, hun, Finset.card_univ]
    have : D.card = (∑ K ∈ 𝒜, K.card) + ∑ K ∈ ℬ, K.card := by
      rw [show D.card = ∑ K ∈ Comps, K.card from by
        dsimp only [D]; rw [← hCun, Finset.card_biUnion hCdisj]; rfl,
        ← hAB_union, Finset.sum_union hAB_disj]
    have : C.card = ∑ E ∈ ℰ, E.card := by
      change (Finset.univ \ (D ∪ A)).card = _; rw [← hℰ_biUnion, Finset.card_biUnion hℰ_disj]; rfl
    omega
  have := gallaiEdmonds_conn_ineq hconn A hAne CompAll hCompAll_disj
    (fun T hT ↦ (Finset.mem_union.mp hT).elim (fun h ↦ (hCbasic T h).1) (fun h ↦ (hℰ_props T h).1))
    (fun T hT ↦ (Finset.mem_union.mp hT).elim (fun h ↦ gallaiEdmonds_comp_closed h) (hE_closed T))
    hcovAll hdisjAll
  have : CompAll.card = 𝒜.card + ℬ.card + ℰ.card := by
    change (Comps ∪ ℰ).card = _
    rw [Finset.card_union_of_disjoint hComps_ℰ_disj, ← hAB_union,
      Finset.card_union_of_disjoint hAB_disj]
  have ha1 := mul_card_le_sum 𝒜 k (fun K ↦ cutEdges G K A) fun K hK ↦
    let ⟨hKComps, hKle⟩ := Finset.mem_filter.mp hK
    cutEdges_ge_k_of_card_le hreg (hCbasic K hKComps).1 hKle
      (Finset.disjoint_of_subset_left (hCbasic K hKComps).2.1 hdisjDA)
      (gallaiEdmonds_comp_closed hKComps)
  have ha2 := mul_card_le_sum 𝒜 1 Finset.card fun K hK ↦
    Finset.card_pos.mpr (hCbasic K (Finset.mem_filter.mp hK).1).1
  have hb1 := mul_card_le_sum ℬ 1 (fun K ↦ cutEdges G K A) fun K hK ↦
    let ⟨hKComps, _⟩ := Finset.mem_filter.mp hK; cutEdges_pos_of_connected hconn
      (hCbasic K hKComps).1 hAne (Finset.disjoint_of_subset_left (hCbasic K hKComps).2.1 hdisjDA)
      (gallaiEdmonds_comp_closed hKComps)
  have hb2 := mul_card_le_sum ℬ (k + 2) Finset.card fun K hK ↦ by
    obtain ⟨hKComps, hkK⟩ := Finset.mem_filter.mp hK; obtain ⟨_, _⟩ := hoddC K hKComps
    obtain ⟨_, _⟩ := hodd; omega
  have he1 := mul_card_le_sum ℰ 2 (fun E ↦ cutEdges G E A) fun E hE ↦ by
    obtain ⟨hEne, hEC, ⟨r, hr⟩, _⟩ := hℰ_props E hE
    exact two_le_cutEdges_of_even_mul hreg hconn hEne hAne (Finset.disjoint_left.mpr fun x hx hxA ↦
      (Finset.mem_sdiff.mp (hEC hx)).2 (Finset.mem_union_right _ hxA))
      ⟨k * r, by rw [hr]; ring⟩ (hE_closed E hE)
  have he2 := mul_card_le_sum ℰ 2 Finset.card fun E hE ↦ by
    obtain ⟨hEne, _, ⟨r, hr⟩, _⟩ := hℰ_props E hE; have := Finset.card_pos.mpr hEne; omega
  have hAlg := henning_yeo_odd_algebra k (Fintype.card V) A.card 𝒜.card ℬ.card ℰ.card
    eS (∑ K ∈ 𝒜, cutEdges G K A) (∑ K ∈ ℬ, cutEdges G K A) (∑ E ∈ ℰ, cutEdges G E A)
    (∑ K ∈ 𝒜, K.card) (∑ K ∈ ℬ, K.card) (∑ E ∈ ℰ, E.card) (by exact_mod_cast hk)
    (by exact_mod_cast ha1) (by exact_mod_cast (by omega : 𝒜.card ≤ ∑ K ∈ 𝒜, K.card))
    (by exact_mod_cast (by omega : ℬ.card ≤ ∑ K ∈ ℬ, cutEdges G K A))
    (by exact_mod_cast hb2) (by exact_mod_cast he1) (by exact_mod_cast he2) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : 2 * eS + (∑ K ∈ 𝒜, cutEdges G K A) +
      (∑ K ∈ ℬ, cutEdges G K A) + ∑ E ∈ ℰ, cutEdges G E A = k * A.card))
    (by exact_mod_cast hvert_split)
    (by exact_mod_cast (by omega : A.card + 𝒜.card + ℬ.card + ℰ.card ≤ eS +
      (∑ K ∈ 𝒜, cutEdges G K A) + (∑ K ∈ ℬ, cutEdges G K A) + (∑ E ∈ ℰ, cutEdges G E A) + 1))
    (Nat.cast_nonneg _)
  rwa [show (𝒜.card : ℤ) + ℬ.card = Comps.card from by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union] :
      𝒜.card + ℬ.card = Comps.card)] at hAlg

/-- **Henning–Yeo matching bound (odd degree)**: for a finite connected `k`-regular graph with
`Odd k` and `3 ≤ k`,
`(((k ^ 3 - k ^ 2 - 2 : ℝ) * Fintype.card V - 2 * k + 2) / (2 * (k ^ 3 - 3 * k)))`
is at most `(G.maxMatchingSize : ℝ)`. -/
theorem IsRegularOfDegree.henning_yeo_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hconn : G.Connected)
    (hodd : Odd k) (hk : 3 ≤ k) :
    (((k ^ 3 - k ^ 2 - 2 : ℝ) * Fintype.card V - 2 * k + 2) / (2 * (k ^ 3 - 3 * k))) ≤
      (G.maxMatchingSize : ℝ) := by
  classical
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2_real : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < 2 * ((k : ℝ) ^ 3 - 3 * k) := by
    have : (k : ℝ) ^ 3 - 3 * k = k * ((k : ℝ) ^ 2 - 3) := by ring
    rw [this]; exact mul_pos zero_lt_two (mul_pos (by linarith) (by linarith))
  have heven_n : Even (Fintype.card V) := by
    have hsum : k * Fintype.card V = 2 * G.edgeFinset.card := calc
      _ = ∑ v : V, G.degree v := by rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, mul_comm]
      _ = 2 * G.edgeFinset.card := by convert G.sum_degrees_eq_twice_card_edges
    exact (Nat.even_mul.mp ⟨G.edgeFinset.card, by omega⟩).resolve_left
      (Nat.not_even_iff_odd.mpr hodd)
  obtain ⟨_, hform⟩ := G.gallai_edmonds_structure Finset.univ
  set A := G.gallaiEdmondsA Finset.univ; set Comps := G.gallaiEdmondsComps Finset.univ
  have hnu : 2 * G.maxMatchingSize + Comps.card = Fintype.card V + A.card := by
    have := G.maxMatchedOn_univ_eq_two_mul_maxMatchingSize; rw [Finset.card_univ] at hform; omega
  by_cases hA0 : A = ∅
  · have htle1 : Comps.card ≤ 1 := gallaiEdmondsComps_le_one_of_A_eq_empty hconn hA0
    rw [hA0, Finset.card_empty] at hnu
    have hteven : Even Comps.card := by
      obtain ⟨r, hr⟩ := heven_n; exact ⟨r - G.maxMatchingSize, by omega⟩
    obtain ⟨m, hm⟩ := hteven
    have ht0 : Comps.card = 0 := by omega
    have h2nuR : (2 : ℝ) * G.maxMatchingSize = Fintype.card V := by
      exact_mod_cast (by omega : 2 * G.maxMatchingSize = Fintype.card V)
    rw [div_le_iff₀ hden_pos]
    have hsub : ((k : ℝ) ^ 3 - 3 * k) * (2 * G.maxMatchingSize) =
        ((k : ℝ) ^ 3 - 3 * k) * Fintype.card V := by rw [h2nuR]
    have : (0 : ℝ) ≤ (k - 1) * (k - 2) * Fintype.card V + (2 * k - 2) :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _))
        (by linarith)
    linarith [show (G.maxMatchingSize : ℝ) * (2 * ((k : ℝ) ^ 3 - 3 * k)) =
      ((k : ℝ) ^ 3 - 3 * k) * (2 * G.maxMatchingSize) by ring]
  · have hbound := gallaiEdmonds_odd_deg_bound hreg hconn hodd hk
      (Finset.ne_empty_iff_nonempty.mp hA0)
    have hnuZ : (2 : ℤ) * G.maxMatchingSize + Comps.card = Fintype.card V + A.card := by
      exact_mod_cast hnu
    have hmainZ : ((k : ℤ) ^ 3 - k ^ 2 - 2) * Fintype.card V - 2 * k + 2 ≤
        (2 * ((k : ℤ) ^ 3 - 3 * k)) * G.maxMatchingSize := by
      have : (2 * ((k : ℤ) ^ 3 - 3 * k)) * G.maxMatchingSize =
          ((k : ℤ) ^ 3 - 3 * k) * (Fintype.card V + A.card - Comps.card) := by rw [← hnuZ]; ring
      nlinarith
    exact (div_le_iff₀ hden_pos).mpr (by
      linarith [show (((k : ℝ) ^ 3 - k ^ 2 - 2) * Fintype.card V - 2 * k + 2) ≤
        (2 * ((k : ℝ) ^ 3 - 3 * k)) * G.maxMatchingSize from by exact_mod_cast hmainZ])

end HenningYeo

end SimpleGraph
