module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Basic

/-!
# Maximum Triangles in Graphs of Bounded Maximum Degree

This module proves Chase's theorem (2020) resolving the Gan--Loh--Sudakov conjecture (2015) for
triangles: among all simple graphs on $n$ vertices of maximum degree at most $d$, the number of
triangles is maximized by the disjoint union of $\lfloor n / (d + 1) \rfloor$ copies of $K_{d+1}$
and one copy of $K_{n \bmod (d+1)}$.

## Main results

- `PaperLib.SimpleGraph.disjointCliqueCount_add_le`: superadditivity of the extremal clique-count
  function $n \mapsto \lfloor n / (d + 1) \rfloor \binom{d+1}{k} + \binom{n \bmod (d+1)}{k}$ for
  $k \ge 1$.
- `PaperLib.SimpleGraph.sum_card_cliqueFinset_three_inter_closedNeighbor_le`: the double-counting
  bound $\sum_v |\{T \in K_3(G) : T \cap N_G[v] \neq \emptyset\}| \le
  \sum_v \binom{\deg(v) + 1}{3}$.
- `PaperLib.SimpleGraph.card_cliqueFinset_three_le_of_degree_le`: Chase's bound on
  `#(G.cliqueFinset 3)` under `∀ v, G.degree v ≤ d`.
- `PaperLib.SimpleGraph.card_cliqueFinset_three_le_of_maxDegree_le`: corollary stated directly in
  terms of `G.maxDegree ≤ d`.
- `PaperLib.SimpleGraph.exists_maxDegree_three_cliqueFinset_three_eq`: non-degenerate attainment
  witness on `Fin 7` (the disjoint union $K_4 \sqcup K_3$ with maximum degree $3$ and $5$
  triangles).

All proofs use standard Lean axioms.

## References

- Z. Chase, *The maximum number of triangles in a graph of given maximum degree*,
  Advances in Combinatorics 2020:10, 5 pp.
- W. Gan, P.-S. Loh, and B. Sudakov, *Maximizing the number of independent sets of a fixed size*,
  Combinatorics, Probability and Computing 24 (2015), 521--527.
-/

open Finset _root_.SimpleGraph

public section

namespace PaperLib.SimpleGraph

private lemma choose_add_choose_le_choose_add_self (r x y : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (r + x).choose k + (r + y).choose k ≤ (r + x + y).choose k + r.choose k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction y with
  | zero => simp
  | succ y ih =>
    have h1 : (r + (y + 1)).choose (k' + 1) = (r + y).choose k' + (r + y).choose (k' + 1) := by
      rw [← add_assoc, Nat.choose_succ_succ]
    have h2 : (r + x + (y + 1)).choose (k' + 1) =
        (r + x + y).choose k' + (r + x + y).choose (k' + 1) := by
      rw [← add_assoc, Nat.choose_succ_succ]
    have hmono : (r + y).choose k' ≤ (r + x + y).choose k' :=
      Nat.choose_le_choose k' (by omega)
    omega

/-- The extremal clique-count function
`n ↦ (n / (d + 1)) * (d + 1).choose k + (n % (d + 1)).choose k` is superadditive in `n` for
every `k ≥ 1`. -/
theorem disjointCliqueCount_add_le {n₁ n₂ d k : ℕ} (hk : 1 ≤ k) :
    n₁ / (d + 1) * (d + 1).choose k + (n₁ % (d + 1)).choose k +
      (n₂ / (d + 1) * (d + 1).choose k + (n₂ % (d + 1)).choose k) ≤
    (n₁ + n₂) / (d + 1) * (d + 1).choose k + ((n₁ + n₂) % (d + 1)).choose k := by
  set m := d + 1
  have hm : 0 < m := Nat.succ_pos d
  set p₁ := n₁ / m
  set q₁ := n₁ % m
  set p₂ := n₂ / m
  set q₂ := n₂ % m
  have hn₁ : n₁ = m * p₁ + q₁ := (Nat.div_add_mod n₁ m).symm
  have hn₂ : n₂ = m * p₂ + q₂ := (Nat.div_add_mod n₂ m).symm
  have hq₁ : q₁ < m := Nat.mod_lt n₁ hm
  have hq₂ : q₂ < m := Nat.mod_lt n₂ hm
  by_cases hq : q₁ + q₂ < m
  · have hmulp : m * (p₁ + p₂) = m * p₁ + m * p₂ := mul_add m p₁ p₂
    have hsum : n₁ + n₂ = (q₁ + q₂) + m * (p₁ + p₂) := by omega
    have hdiv : (n₁ + n₂) / m = p₁ + p₂ := by
      rw [hsum, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hq, zero_add]
    have hmod : (n₁ + n₂) % m = q₁ + q₂ := by
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
    have hch := choose_add_choose_le_choose_add_self 0 q₁ q₂ hk
    have h0 : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt hk
    rw [hdiv, hmod]
    simp only [zero_add, h0, add_zero] at hch
    have hmul : (p₁ + p₂) * m.choose k = p₁ * m.choose k + p₂ * m.choose k := add_mul _ _ _
    omega
  · set r := q₁ + q₂ - m
    have hr : r < m := by omega
    have hr₁ : r ≤ q₁ := by omega
    have hr₂ : r ≤ q₂ := by omega
    have hmulp : m * (p₁ + p₂ + 1) = m * p₁ + m * p₂ + m := by
      rw [mul_add, mul_add, mul_one]
    have hsum : n₁ + n₂ = r + m * (p₁ + p₂ + 1) := by omega
    have hdiv : (n₁ + n₂) / m = p₁ + p₂ + 1 := by
      rw [hsum, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add]
    have hmod : (n₁ + n₂) % m = r := by
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hch := choose_add_choose_le_choose_add_self r (q₁ - r) (q₂ - r) hk
    have heq₁ : r + (q₁ - r) = q₁ := by omega
    have heq₂ : r + (q₂ - r) = q₂ := by omega
    have heqm : q₁ + (q₂ - r) = m := by omega
    rw [heq₁, heq₂, heqm] at hch
    rw [hdiv, hmod]
    have hmul : (p₁ + p₂ + 1) * m.choose k =
        p₁ * m.choose k + p₂ * m.choose k + m.choose k := by
      simp [add_mul]
    omega

section DoubleCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_cliqueFinset_three_mem_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #((G.cliqueFinset 3).filter fun t ↦ v ∈ t) ≤ (G.degree v).choose 2 := by
  have hcard : #((G.cliqueFinset 3).filter fun t ↦ v ∈ t) ≤
      #((G.neighborFinset v).powersetCard 2) := by
    refine Finset.card_le_card_of_injOn (fun t ↦ t.erase v) ?_ ?_
    · intro t ht
      simp only [mem_coe, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at ht
      rw [mem_coe, mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro w hw
        rw [mem_erase] at hw
        rw [mem_neighborFinset]
        exact ht.1.1 ht.2 hw.2 hw.1.symm
      · rw [card_erase_of_mem ht.2, ht.1.2]
    · intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      simp only [mem_coe, mem_filter] at ht₁ ht₂
      rw [← insert_erase ht₁.2, ← insert_erase ht₂.2, heq]
  simpa [card_powersetCard, card_neighborFinset_eq_degree] using hcard

private lemma card_powersetCard_two_inter_cliqueFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a : V} {t : Finset V} (ht : t ∈ G.cliqueFinset 3) (hv : v ∉ t)
    (ha : a ∈ t ∩ G.neighborFinset v) :
    #((insert v (t.erase a)).powersetCard 2 ∩ G.cliqueFinset 2) = #(t ∩ G.neighborFinset v) := by
  have hta : a ∈ t := (mem_inter.mp ha).1
  have hav : G.Adj v a := (mem_neighborFinset G v a).mp (mem_inter.mp ha).2
  have htclique : G.IsClique (t : Set V) := (mem_cliqueFinset_iff.mp ht).isClique
  have htcard : #t = 3 := (mem_cliqueFinset_iff.mp ht).card_eq
  have hta_card : #(t.erase a) = 2 := by rw [card_erase_of_mem hta, htcard]
  have hta_clique : t.erase a ∈ G.cliqueFinset 2 := by
    rw [mem_cliqueFinset_iff, isNClique_iff]
    exact ⟨htclique.subset (erase_subset a t), hta_card⟩
  have hset : (insert v (t.erase a)).powersetCard 2 ∩ G.cliqueFinset 2 =
      insert (t.erase a) (((t.erase a) ∩ G.neighborFinset v).image fun w ↦ {v, w}) := by
    ext e
    simp only [mem_inter, mem_powersetCard, mem_insert, mem_image, mem_cliqueFinset_iff,
      isNClique_iff]
    constructor
    · rintro ⟨⟨hesub, hecard⟩, heclique, _⟩
      by_cases hve : v ∈ e
      · right
        have hercard : #(e.erase v) = 1 := by rw [card_erase_of_mem hve, hecard]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hercard
        have hwe : w ∈ e := by
          have : w ∈ e.erase v := by rw [hw]; exact mem_singleton_self w
          exact (mem_erase.mp this).2
        have hwv : w ≠ v := by
          have : w ∈ e.erase v := by rw [hw]; exact mem_singleton_self w
          exact (mem_erase.mp this).1
        have heq : e = {v, w} := by
          rw [← insert_erase hve, hw]
        refine ⟨w, ⟨?_, ?_⟩, heq.symm⟩
        · have hwS : w ∈ insert v (t.erase a) := hesub hwe
          exact (mem_insert.mp hwS).resolve_left hwv
        · rw [mem_neighborFinset]
          exact heclique hve hwe hwv.symm
      · left
        have hesub' : e ⊆ t.erase a := by
          intro x hx
          have hxS := hesub hx
          exact (mem_insert.mp hxS).resolve_left (fun h ↦ hve (h ▸ hx))
        exact eq_of_subset_of_card_le hesub' (by omega)
    · rintro (rfl | ⟨w, ⟨hwta, hwv⟩, rfl⟩)
      · exact ⟨⟨subset_insert _ _, hta_card⟩, (mem_cliqueFinset_iff.mp hta_clique).isClique,
        hta_card⟩
      · have hvw : v ≠ w := by
          intro h; exact hv (h ▸ (mem_erase.mp hwta).2)
        have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hwv
        refine ⟨⟨?_, card_pair hvw⟩, ?_, card_pair hvw⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem hwta
        · intro x hx y hy hxy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
            at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hxy rfl).elim
  rw [hset]
  have hnotmem :
      t.erase a ∉ ((t.erase a) ∩ G.neighborFinset v).image fun w ↦ ({v, w} : Finset V) := by
    intro hmem
    rw [mem_image] at hmem
    obtain ⟨w, _, heq⟩ := hmem
    have : v ∈ t.erase a := heq ▸ mem_insert_self v {w}
    exact hv (mem_erase.mp this).2
  rw [card_insert_of_notMem hnotmem]
  have hinj : Set.InjOn (fun w : V ↦ ({v, w} : Finset V))
      ↑((t.erase a) ∩ G.neighborFinset v) := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp only at heq
    have hw₁' : w₁ ≠ v := fun h ↦ hv (h ▸ (mem_erase.mp (mem_inter.mp hw₁).1).2)
    have hmem : w₁ ∈ ({v, w₂} : Finset V) := heq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hmem
    exact hmem.resolve_left hw₁'
  rw [card_image_of_injOn hinj]
  have herase : (t.erase a) ∩ G.neighborFinset v = (t ∩ G.neighborFinset v).erase a := by
    ext x; simp
  rw [herase, card_erase_of_mem ha]
  have hpos : 1 ≤ #(t ∩ G.neighborFinset v) := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private lemma card_clique_pairs_eq_card_star_triples (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    #((Finset.univ ×ˢ G.cliqueFinset 3).filter fun p ↦
        p.1 ∉ p.2 ∧ #(p.2 ∩ G.neighborFinset p.1) = k) =
    #(((Finset.univ : Finset V).sigma fun a ↦ (G.neighborFinset a).powersetCard 3).filter fun q ↦
        #(q.2.powersetCard 2 ∩ G.cliqueFinset 2) = k) := by
  set Xk := (Finset.univ ×ˢ G.cliqueFinset 3).filter fun p ↦
    p.1 ∉ p.2 ∧ #(p.2 ∩ G.neighborFinset p.1) = k
  set Yk := ((Finset.univ : Finset V).sigma fun a ↦ (G.neighborFinset a).powersetCard 3).filter
    fun q ↦ #(q.2.powersetCard 2 ∩ G.cliqueFinset 2) = k
  let r : (V × Finset V) → (Σ _ : V, Finset V) → Prop :=
    fun p q ↦ q.1 ∈ p.2 ∩ G.neighborFinset p.1 ∧ q.2 = insert p.1 (p.2.erase q.1)
  have hmul : #Xk * k = #Yk * k := by
    refine Finset.card_mul_eq_card_mul (r := r) ?_ ?_
    · intro p hp
      rcases p with ⟨v, t⟩
      simp only [Xk, mem_filter, mem_product, mem_univ, true_and] at hp
      obtain ⟨ht, hv, hcard⟩ := hp
      let φ : V → (Σ _ : V, Finset V) := fun a ↦ ⟨a, insert v (t.erase a)⟩
      have hfib : Yk.bipartiteAbove r (v, t) = (t ∩ G.neighborFinset v).image φ := by
        ext ⟨a, S⟩
        simp only [bipartiteAbove, mem_filter, mem_image, r, φ]
        constructor
        · rintro ⟨_, ha, hS⟩
          exact ⟨a, ha, Sigma.ext rfl (heq_of_eq hS.symm)⟩
        · rintro ⟨a', ha', heq⟩
          cases heq
          refine ⟨?_, ha', rfl⟩
          have hta : a ∈ t := (mem_inter.mp ha').1
          have hav : G.Adj v a := (mem_neighborFinset G v a).mp (mem_inter.mp ha').2
          have htclique : G.IsClique (t : Set V) := (mem_cliqueFinset_iff.mp ht).isClique
          have htcard : #t = 3 := (mem_cliqueFinset_iff.mp ht).card_eq
          simp only [Yk, mem_filter, mem_sigma, mem_univ, true_and, mem_powersetCard]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro w hw
            rw [mem_neighborFinset]
            rcases mem_insert.mp hw with rfl | hw'
            · exact hav.symm
            · exact htclique hta (mem_erase.mp hw').2 (mem_erase.mp hw').1.symm
          · have hv' : v ∉ t.erase a := fun h ↦ hv (mem_erase.mp h).2
            rw [card_insert_of_notMem hv', card_erase_of_mem hta, htcard]
          · rw [card_powersetCard_two_inter_cliqueFinset_eq G ht hv ha', hcard]
      rw [hfib, card_image_of_injective _ (fun _ _ h ↦ congrArg Sigma.fst h), hcard]
    · intro q hq
      rcases q with ⟨a, S⟩
      simp only [Yk, mem_filter, mem_sigma, mem_univ, true_and, mem_powersetCard] at hq
      obtain ⟨⟨hSsub, hScard⟩, hcard⟩ := hq
      set F := S.filter fun v ↦ S.erase v ∈ G.cliqueFinset 2
      let ψ : V → V × Finset V := fun v ↦ (v, insert a (S.erase v))
      have hfib : Xk.bipartiteBelow r ⟨a, S⟩ = F.image ψ := by
        ext ⟨v, t⟩
        simp only [bipartiteBelow, mem_filter, mem_image, r, ψ]
        constructor
        · rintro ⟨hp, ha, hS⟩
          simp only [Xk, mem_filter, mem_product, mem_univ, true_and] at hp
          obtain ⟨ht, hv, _⟩ := hp
          have hvS : v ∈ S := hS ▸ mem_insert_self v _
          have hvnot : v ∉ t.erase a := fun h ↦ hv (mem_erase.mp h).2
          have herase : S.erase v = t.erase a := by
            rw [hS, erase_insert hvnot]
          have hta : a ∈ t := (mem_inter.mp ha).1
          have hclique2 : S.erase v ∈ G.cliqueFinset 2 := by
            rw [herase, mem_cliqueFinset_iff, isNClique_iff]
            exact ⟨(mem_cliqueFinset_iff.mp ht).isClique.subset (erase_subset a t),
              by rw [card_erase_of_mem hta, (mem_cliqueFinset_iff.mp ht).card_eq]⟩
          refine ⟨v, ?_, Prod.ext rfl ?_⟩
          · exact mem_filter.mpr ⟨hvS, hclique2⟩
          · rw [herase, insert_erase hta]
        · rintro ⟨v', hv', heq⟩
          cases heq
          have hvS : v ∈ S := (mem_filter.mp hv').1
          have hcl2 : S.erase v ∈ G.cliqueFinset 2 := (mem_filter.mp hv').2
          have haS : a ∉ S := fun h ↦ G.loopless.irrefl a ((mem_neighborFinset G a a).mp (hSsub h))
          have haer : a ∉ S.erase v := fun h ↦ haS (mem_erase.mp h).2
          have hav : G.Adj a v := (mem_neighborFinset G a v).mp (hSsub hvS)
          have hva : v ≠ a := hav.symm.ne
          have hvt : v ∉ insert a (S.erase v) := by
            simp [hva]
          have ht : insert a (S.erase v) ∈ G.cliqueFinset 3 := by
            rw [mem_cliqueFinset_iff, isNClique_iff]
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
              simp only [coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact (hxy rfl).elim
              · exact (mem_neighborFinset G x y).mp (hSsub (mem_erase.mp hy).2)
              · exact ((mem_neighborFinset G y x).mp (hSsub (mem_erase.mp hx).2)).symm
              · exact (mem_cliqueFinset_iff.mp hcl2).isClique hx hy hxy
            · rw [card_insert_of_notMem haer, (mem_cliqueFinset_iff.mp hcl2).card_eq]
          have ha_in : a ∈ insert a (S.erase v) ∩ G.neighborFinset v := by
            exact mem_inter.mpr ⟨mem_insert_self a _, (mem_neighborFinset G v a).mpr hav.symm⟩
          have hSrec : insert v ((insert a (S.erase v)).erase a) = S := by
            rw [erase_insert haer, insert_erase hvS]
          refine ⟨?_, ha_in, hSrec.symm⟩
          simp only [Xk, mem_filter, mem_product, mem_univ, true_and]
          refine ⟨ht, hvt, ?_⟩
          have heq := card_powersetCard_two_inter_cliqueFinset_eq G ht hvt ha_in
          rw [hSrec, hcard] at heq
          exact heq.symm
      have hFcard : #F = k := by
        have hFimg : F.image (fun v ↦ S.erase v) = S.powersetCard 2 ∩ G.cliqueFinset 2 := by
          ext e
          simp only [mem_image, mem_inter, mem_powersetCard, F, mem_filter]
          constructor
          · rintro ⟨v, ⟨hvS, hvcl⟩, rfl⟩
            exact ⟨⟨erase_subset v S, by rw [card_erase_of_mem hvS, hScard]⟩, hvcl⟩
          · rintro ⟨⟨hesub, hecard⟩, hecl⟩
            have hdiff : #(S \ e) = 1 := by rw [card_sdiff_of_subset hesub, hScard, hecard]
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
            have hvdiff : v ∈ S \ e := by rw [hv]; exact mem_singleton_self v
            have hvS : v ∈ S := (mem_sdiff.mp hvdiff).1
            have her : S.erase v = e := by
              ext x
              constructor
              · intro hx
                have hxS := (mem_erase.mp hx).2
                have hxv := (mem_erase.mp hx).1
                by_contra hxe
                have : x ∈ S \ e := mem_sdiff.mpr ⟨hxS, hxe⟩
                rw [hv, mem_singleton] at this
                exact hxv this
              · intro hxe
                refine mem_erase.mpr ⟨?_, hesub hxe⟩
                intro hxv
                exact (mem_sdiff.mp hvdiff).2 (hxv ▸ hxe)
            exact ⟨v, ⟨hvS, her ▸ hecl⟩, her⟩
        have hinj : Set.InjOn (fun v ↦ S.erase v) ↑F := by
          intro v₁ hv₁ v₂ hv₂ heq
          dsimp only at heq
          by_contra hne
          have hv₁S : v₁ ∈ S := (mem_filter.mp hv₁).1
          have : v₁ ∈ S.erase v₂ := mem_erase.mpr ⟨hne, hv₁S⟩
          rw [← heq] at this
          exact (mem_erase.mp this).1 rfl
        rw [← card_image_of_injOn hinj, hFimg, hcard]
      rw [hfib, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), hFcard]
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- Double-counting bound on the number of triangles meeting the closed neighborhood of each
vertex: summing over all vertices `v`, the number of triangles intersecting `{v} ∪ N(v)` is at
most `∑ v, (G.degree v + 1).choose 3`. -/
theorem sum_card_cliqueFinset_three_inter_closedNeighbor_le (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, #((G.cliqueFinset 3).filter fun t ↦ (t ∩ insert v (G.neighborFinset v)).Nonempty) ≤
    ∑ v : V, (G.degree v + 1).choose 3 := by
  have hsplit : ∀ v : V,
      #((G.cliqueFinset 3).filter fun t ↦ (t ∩ insert v (G.neighborFinset v)).Nonempty) =
        #((G.cliqueFinset 3).filter fun t ↦ v ∈ t) +
        #((G.cliqueFinset 3).filter fun t ↦ v ∉ t ∧ (t ∩ G.neighborFinset v).Nonempty) := by
    intro v
    rw [← card_union_of_disjoint]
    · congr 1
      ext t
      simp only [mem_filter, mem_union, Finset.Nonempty, mem_inter, mem_insert]
      constructor
      · rintro ⟨ht, w, hwt, rfl | hwN⟩
        · exact Or.inl ⟨ht, hwt⟩
        · by_cases hvt : v ∈ t
          · exact Or.inl ⟨ht, hvt⟩
          · exact Or.inr ⟨ht, hvt, w, hwt, hwN⟩
      · rintro (⟨ht, hvt⟩ | ⟨ht, _, w, hwt, hwN⟩)
        · exact ⟨ht, v, hvt, Or.inl rfl⟩
        · exact ⟨ht, w, hwt, Or.inr hwN⟩
    · rw [disjoint_filter]
      intro t _ h1 h2
      exact h2.1 h1
  simp_rw [hsplit, Finset.sum_add_distrib, Nat.choose_succ_succ _ 2]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ v : V, #((G.cliqueFinset 3).filter fun t ↦ v ∈ t) ≤
      ∑ v : V, (G.degree v).choose 2 :=
    Finset.sum_le_sum fun v _ ↦ card_cliqueFinset_three_mem_le G v
  have h2 : ∑ v : V, #((G.cliqueFinset 3).filter fun t ↦
        v ∉ t ∧ (t ∩ G.neighborFinset v).Nonempty) ≤
      ∑ v : V, (G.degree v).choose 3 := by
    set X := (Finset.univ ×ˢ G.cliqueFinset 3).filter fun p ↦
      p.1 ∉ p.2 ∧ (p.2 ∩ G.neighborFinset p.1).Nonempty
    set Xk : ℕ → Finset (V × Finset V) := fun k ↦
      (Finset.univ ×ˢ G.cliqueFinset 3).filter fun p ↦
        p.1 ∉ p.2 ∧ #(p.2 ∩ G.neighborFinset p.1) = k
    set Y := (Finset.univ : Finset V).sigma fun a ↦ (G.neighborFinset a).powersetCard 3
    set Yk : ℕ → Finset (Σ _ : V, Finset V) := fun k ↦
      Y.filter fun q ↦ #(q.2.powersetCard 2 ∩ G.cliqueFinset 2) = k
    have hXsum : ∑ v : V, #((G.cliqueFinset 3).filter fun t ↦
          v ∉ t ∧ (t ∩ G.neighborFinset v).Nonempty) = #X := by
      simp only [X, Finset.card_filter, Finset.sum_product]
    have hYsum : #Y = ∑ v : V, (G.degree v).choose 3 := by
      simp [Y, card_sigma, card_powersetCard, card_neighborFinset_eq_degree]
    have hXpart : X = Xk 1 ∪ Xk 2 ∪ Xk 3 := by
      ext ⟨v, t⟩
      simp only [X, Xk, mem_filter, mem_union, mem_product, mem_univ, true_and]
      constructor
      · rintro ⟨ht, hv, hne⟩
        have hpos : 1 ≤ #(t ∩ G.neighborFinset v) := Finset.card_pos.mpr hne
        have hle : #(t ∩ G.neighborFinset v) ≤ 3 :=
          (Finset.card_le_card inter_subset_left).trans_eq (mem_cliqueFinset_iff.mp ht).card_eq
        have hcases : #(t ∩ G.neighborFinset v) = 1 ∨ #(t ∩ G.neighborFinset v) = 2 ∨
            #(t ∩ G.neighborFinset v) = 3 := by omega
        rcases hcases with h | h | h
        · exact Or.inl (Or.inl ⟨ht, hv, h⟩)
        · exact Or.inl (Or.inr ⟨ht, hv, h⟩)
        · exact Or.inr ⟨ht, hv, h⟩
      · rintro ((⟨ht, hv, h⟩ | ⟨ht, hv, h⟩) | ⟨ht, hv, h⟩) <;>
          exact ⟨ht, hv, Finset.card_pos.mp (by omega)⟩
    have hXcard : #X = #(Xk 1) + #(Xk 2) + #(Xk 3) := by
      rw [hXpart, card_union_of_disjoint, card_union_of_disjoint]
      · rw [disjoint_filter]; intro p _ h1 h2; omega
      · rw [Finset.disjoint_union_left]
        refine ⟨?_, ?_⟩
        · rw [disjoint_filter]; intro p _ h1 h2; omega
        · rw [disjoint_filter]; intro p _ h1 h2; omega
    have hYsub : Yk 1 ∪ Yk 2 ∪ Yk 3 ⊆ Y := by
      refine union_subset (union_subset ?_ ?_) ?_ <;> exact filter_subset _ _
    have hYcard : #(Yk 1) + #(Yk 2) + #(Yk 3) ≤ #Y := by
      calc #(Yk 1) + #(Yk 2) + #(Yk 3)
          = #(Yk 1 ∪ Yk 2 ∪ Yk 3) := by
            rw [card_union_of_disjoint, card_union_of_disjoint]
            · rw [disjoint_filter]; intro q _ h1 h2; omega
            · rw [Finset.disjoint_union_left]
              refine ⟨?_, ?_⟩
              · rw [disjoint_filter]; intro q _ h1 h2; omega
              · rw [disjoint_filter]; intro q _ h1 h2; omega
        _ ≤ #Y := Finset.card_le_card hYsub
    have heq1 : #(Xk 1) = #(Yk 1) := card_clique_pairs_eq_card_star_triples G (by omega)
    have heq2 : #(Xk 2) = #(Yk 2) := card_clique_pairs_eq_card_star_triples G (by omega)
    have heq3 : #(Xk 3) = #(Yk 3) := card_clique_pairs_eq_card_star_triples G (by omega)
    rw [hXsum, hXcard, heq1, heq2, heq3, ← hYsum]
    exact hYcard
  exact Nat.add_le_add h1 h2

end DoubleCounting

private lemma card_cliqueFinset_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : W ≃ V) (k : ℕ) :
    #((G.comap e).cliqueFinset k) = #(G.cliqueFinset k) := by
  refine Finset.card_bij (fun t _ ↦ t.map e.toEmbedding) ?_ ?_ ?_
  · intro t ht
    rw [mem_cliqueFinset_iff, isNClique_iff] at ht ⊢
    refine ⟨?_, by rw [card_map, ht.2]⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ht.1 hu hw (fun h ↦ hxy (congrArg e h))
  · intro t₁ _ t₂ _ heq
    exact Finset.map_injective e.toEmbedding heq
  · intro t ht
    refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_cliqueFinset_iff, isNClique_iff] at ht ⊢
      refine ⟨?_, by rw [card_map, ht.2]⟩
      intro u hu w hw huw
      simp only [coe_map, Set.mem_image] at hu hw
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hw
      change G.Adj (e (e.symm x)) (e (e.symm y))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact ht.1 hx hy (fun h ↦ huw (congrArg e.symm h))
    · ext x
      simp

private lemma degree_comap_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : W ↪ V) (w : W) :
    (G.comap f).degree w ≤ G.degree (f w) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : ((G.comap f).neighborFinset w).map f ⊆ G.neighborFinset (f w) := by
    intro v hv
    rw [mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact (mem_neighborFinset G (f w) (f u)).mpr ((mem_neighborFinset (G.comap f) w u).mp hu)
  exact (card_map f).symm.trans_le (Finset.card_le_card hsub)

private lemma card_cliqueFinset_three_le_fin (n d : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) →
      #(G.cliqueFinset 3) ≤ n / (d + 1) * (d + 1).choose 3 + (n % (d + 1)).choose 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hd
    by_cases hn : n = 0
    · subst hn
      have hempty : G.cliqueFinset 3 = ∅ := by
        ext t
        simp only [notMem_empty, iff_false, mem_cliqueFinset_iff, isNClique_iff]
        intro h
        have := Finset.card_le_univ t
        simp [h.2] at this
      simp [hempty]
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hsum := sum_card_cliqueFinset_three_inter_closedNeighbor_le G
      have hex : ∃ v ∈ (Finset.univ : Finset (Fin n)),
          #((G.cliqueFinset 3).filter fun t ↦
              (t ∩ insert v (G.neighborFinset v)).Nonempty) ≤ (G.degree v + 1).choose 3 := by
        by_contra hall
        push Not at hall
        have hlt := Finset.sum_lt_sum_of_nonempty hne hall
        omega
      obtain ⟨v, _, hv⟩ := hex
      set S := insert v (G.neighborFinset v)
      have hvN : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
      have hScard : #S = G.degree v + 1 := by
        rw [card_insert_of_notMem hvN, card_neighborFinset_eq_degree]
      have hSpos : 1 ≤ #S := by omega
      have hSle : #S ≤ d + 1 := by have := hd v; omega
      set A := (G.cliqueFinset 3).filter fun t ↦ (t ∩ S).Nonempty
      set B := (G.cliqueFinset 3).filter fun t ↦ ¬ (t ∩ S).Nonempty
      have hAB : #(G.cliqueFinset 3) = #A + #B := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext t
          simp only [A, B, mem_union, mem_filter]
          tauto
        · rw [disjoint_filter]
          intro t _ h1 h2; exact h2 h1
      have hA : #A ≤ #S / (d + 1) * (d + 1).choose 3 + (#S % (d + 1)).choose 3 := by
        have hA1 : #A ≤ (#S).choose 3 := hScard.symm ▸ hv
        by_cases hSeq : #S = d + 1
        · rw [hSeq, Nat.div_self (Nat.succ_pos d), one_mul, Nat.mod_self]
          simpa [hSeq] using hA1
        · have hSlt : #S < d + 1 := by omega
          rw [Nat.div_eq_of_lt hSlt, zero_mul, zero_add, Nat.mod_eq_of_lt hSlt]
          exact hA1
      set T := Sᶜ
      have hST : #S + #T = n := by
        simp [T]
      have hTlt : #T < n := by omega
      let eT : {x : Fin n // x ∈ T} ≃ Fin #T :=
        Fintype.equivFinOfCardEq (Fintype.card_coe T)
      let ι : Fin #T ↪ Fin n := eT.symm.toEmbedding.trans (Function.Embedding.subtype _)
      let H : SimpleGraph (Fin #T) := G.comap ι
      have hHdeg : ∀ u : Fin #T, H.degree u ≤ d := fun u ↦
        (degree_comap_le G ι u).trans (hd (ι u))
      have hB_le : #B ≤ #(H.cliqueFinset 3) := by
        refine Finset.card_le_card_of_injOn
          (fun t ↦ Finset.univ.filter fun u : Fin #T ↦ ι u ∈ t) ?_ ?_
        · intro t ht
          simp only [mem_coe, B, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at ht
          have htT : t ⊆ T := by
            intro x hxt
            rw [mem_compl]
            intro hxS
            exact ht.2 ⟨x, mem_inter.mpr ⟨hxt, hxS⟩⟩
          rw [mem_coe, mem_cliqueFinset_iff, isNClique_iff]
          refine ⟨?_, ?_⟩
          · intro u hu w hw huw
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hu hw
            exact ht.1.1 hu hw (fun h ↦ huw (ι.injective h))
          · have hmap : (Finset.univ.filter fun u : Fin #T ↦ ι u ∈ t).map ι = t := by
              ext x
              simp only [mem_map, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨u, hu, rfl⟩; exact hu
              · intro hxt
                refine ⟨eT ⟨x, htT hxt⟩, ?_, ?_⟩
                · change (eT.symm (eT ⟨x, htT hxt⟩)).val ∈ t
                  simpa using hxt
                · change (eT.symm (eT ⟨x, htT hxt⟩)).val = x
                  simp
            rw [← card_map ι, hmap, ht.1.2]
        · intro t₁ ht₁ t₂ ht₂ heq
          dsimp only at heq
          simp only [mem_coe] at ht₁ ht₂
          have hsub : ∀ {t}, t ∈ B → t ⊆ T := by
            intro t ht x hxt
            rw [mem_compl]
            intro hxS
            exact (mem_filter.mp ht).2 ⟨x, mem_inter.mpr ⟨hxt, hxS⟩⟩
          ext x
          by_cases hxT : x ∈ T
          · have hmem : ∀ t : Finset (Fin n),
                (eT ⟨x, hxT⟩ ∈ Finset.univ.filter fun u : Fin #T ↦ ι u ∈ t) ↔ x ∈ t := by
              intro t
              simp only [mem_filter, mem_univ, true_and]
              change (eT.symm (eT ⟨x, hxT⟩)).val ∈ t ↔ x ∈ t
              simp
            rw [← hmem t₁, ← hmem t₂, heq]
          · exact ⟨fun h ↦ (hxT (hsub ht₁ h)).elim, fun h ↦ (hxT (hsub ht₂ h)).elim⟩
      have hB : #B ≤ #T / (d + 1) * (d + 1).choose 3 + (#T % (d + 1)).choose 3 :=
        hB_le.trans (ih #T hTlt H hHdeg)
      have hcomb := disjointCliqueCount_add_le (n₁ := #S) (n₂ := #T) (d := d) (k := 3) (by omega)
      rw [hST] at hcomb
      omega

/-- **Chase's theorem** (2020), resolving the triangle case of the Gan--Loh--Sudakov conjecture:
if every vertex of a finite simple graph `G` has degree at most `d`, then the number of triangles
in `G` is at most `(n / (d + 1)) * (d + 1).choose 3 + (n % (d + 1)).choose 3`, where
`n = Fintype.card V`. -/
theorem card_cliqueFinset_three_le_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    #(G.cliqueFinset 3) ≤
      Fintype.card V / (d + 1) * (d + 1).choose 3 + (Fintype.card V % (d + 1)).choose 3 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have hHdeg : ∀ u, H.degree u ≤ d := fun u ↦
    (degree_comap_le G e.toEmbedding u).trans (hd (e u))
  have hcard : #(H.cliqueFinset 3) = #(G.cliqueFinset 3) :=
    card_cliqueFinset_comap_equiv G e 3
  rw [← hcard]
  exact card_cliqueFinset_three_le_fin (Fintype.card V) d H hHdeg

/-- **Chase's theorem** (2020) stated in terms of `SimpleGraph.maxDegree`: if `G.maxDegree ≤ d`,
then `#(G.cliqueFinset 3)` is bounded by the triangle count of disjoint cliques of sizes `d + 1`
and `Fintype.card V % (d + 1)`. -/
theorem card_cliqueFinset_three_le_of_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.maxDegree ≤ d) :
    #(G.cliqueFinset 3) ≤
      Fintype.card V / (d + 1) * (d + 1).choose 3 + (Fintype.card V % (d + 1)).choose 3 :=
  card_cliqueFinset_three_le_of_degree_le fun v ↦ (G.degree_le_maxDegree v).trans hd

/-- Non-degenerate attainment witness for Chase's bound: the disjoint union `K_4 ⊔ K_3` on `Fin 7`
has maximum degree `3` and attains `7 / 4 * 4.choose 3 + (7 % 4).choose 3 = 5` triangles. -/
theorem exists_maxDegree_three_cliqueFinset_three_eq :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
      G.maxDegree = 3 ∧
      #(G.cliqueFinset 3) =
        Fintype.card (Fin 7) / (3 + 1) * (3 + 1).choose 3 +
          (Fintype.card (Fin 7) % (3 + 1)).choose 3 := by
  let G : SimpleGraph (Fin 7) :=
    { Adj u v := u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨G, inferInstance, ?_, ?_⟩
  · decide
  · decide

end PaperLib.SimpleGraph

end
