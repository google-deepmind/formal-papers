module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Tutte's Contraction Lemma and Cyclic-Order Trichotomy

This module proves the two combinatorial ingredients used in the inductive proof of Wagner's
theorem via combinatorial planar rotation systems:

1. **Tutte's Contraction Lemma** (`SimpleGraph.exists_adj_isVertexConnected_three_contractEdge`):
   every finite `3`-vertex-connected simple graph on at least `5` vertices has an edge whose
   single-edge contraction remains `3`-vertex-connected.
2. **Cyclic-Order Trichotomy** (`SimpleGraph.cyclicOrder_trichotomy`): any cover of `Fin k`
   (`k ≥ 3`) by two subsets `A, B` of size at least `2` either shares at least `3` elements,
   contains an alternating quadruple `i₀ < i₁ < i₂ < i₃`, or splits along a cyclic interval pair
   with at most two boundary overlap points.
-/

public section

namespace SimpleGraph

/-! ### 1. Tutte's Contraction Lemma -/

section TutteContraction

private lemma encard_pair_lt_three {V : Type*} (x y : V) :
    ({x, y} : Set V).encard < 3 := by
  calc
    ({x, y} : Set V).encard ≤ ({y} : Set V).encard + 1 := Set.encard_insert_le {y} x
    _ = ((2 : ℕ) : ℕ∞) := by rw [Set.encard_singleton]; norm_num
    _ < ((3 : ℕ) : ℕ∞) := ENat.natCast_lt_natCast.mpr (by omega)

private lemma reachable_contractEdge_of_walk_avoiding {V : Type*} {G : SimpleGraph V}
    {x y : V} {S : Set (Quotient (edgeSetoid s(x, y)))}
    {a b : V} (p : G.Walk a b)
    (hp : ∀ w ∈ p.support, contractProj s(x, y) w ∉ S) :
    ((G.contractEdge s(x, y)).induce Sᶜ).Reachable
      ⟨contractProj s(x, y) a, hp a p.start_mem_support⟩
      ⟨contractProj s(x, y) b, hp b p.end_mem_support⟩ := by
  induction p with
  | nil => exact .rfl
  | @cons u w v hadj q ih =>
    have hu : contractProj s(x, y) u ∉ S := hp u (by simp)
    have hw : contractProj s(x, y) w ∉ S := hp w (by simp)
    have hq : ∀ t ∈ q.support, contractProj s(x, y) t ∉ S :=
      fun t ht ↦ hp t (by simp [ht])
    have hrest := ih hq
    by_cases heq : contractProj s(x, y) u = contractProj s(x, y) w
    · have hsub : (⟨contractProj s(x, y) u, hu⟩ : (Sᶜ : Set _)) =
          ⟨contractProj s(x, y) w, hw⟩ := Subtype.ext heq
      rw [hsub]
      exact hrest
    · have hstep : ((G.contractEdge s(x, y)).induce Sᶜ).Adj
          ⟨contractProj s(x, y) u, hu⟩ ⟨contractProj s(x, y) w, hw⟩ :=
        contractEdge_adj_iff.mpr ⟨heq, u, w, hadj, rfl, rfl⟩
      exact hstep.reachable.trans hrest

private lemma contractProj_eq_self_iff {V : Type*} {x y w : V} :
    contractProj s(x, y) w = contractProj s(x, y) x ↔ w = x ∨ w = y := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  constructor
  · rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma contractProj_eq_of_ne_pair {V : Type*} {x y z w : V}
    (hzx : z ≠ x) (hzy : z ≠ y) :
    contractProj s(x, y) w = contractProj s(x, y) z ↔ w = z := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  constructor
  · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩)
    · rfl
    · exact (hzy rfl).elim
    · exact (hzx rfl).elim
  · rintro rfl; exact Or.inl rfl

private lemma exists_triple_cut_of_not_isVertexConnected_three_contractEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 3) (hcard : 5 ≤ Nat.card V)
    {x y : V} (hxy : G.Adj x y) (hnot : ¬ (G.contractEdge s(x, y)).IsVertexConnected 3) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ ¬ (G.induce ({x, y, z} : Set V)ᶜ).Preconnected := by
  classical
  have hcardQ : 3 + 1 ≤ ENat.card (Quotient (edgeSetoid s(x, y))) := by
    have hq := hxy.natCard_quotient_edgeSetoid_add_one
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast (by omega : 4 ≤ Nat.card (Quotient (edgeSetoid s(x, y))))
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨S, hS, hdisc⟩ := hnot hcardQ
  set π : V → Quotient (edgeSetoid s(x, y)) := contractProj s(x, y)
  set q₀ : Quotient (edgeSetoid s(x, y)) := π x
  have hpre_disc : ¬ (G.induce (π ⁻¹' S)ᶜ).Preconnected := by
    intro hpc
    apply hdisc
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hpc ⟨u, ha⟩ ⟨v, hb⟩)
    exact reachable_contractEdge_of_walk_avoiding p (fun w hw ↦ hp w hw)
  by_cases hq₀ : q₀ ∈ S
  · lift S to Finset (Quotient (edgeSetoid s(x, y))) using
      Set.encard_lt_top_iff.1 (hS.trans (ENat.natCast_lt_top 3))
    rw [Set.encard_coe_eq_coe_finsetCard] at hS
    have hScard : S.card ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hS)
    set T := S.erase q₀
    have hTcard : T.card ≤ 1 := by
      have hTe : T.card = S.card - 1 := Finset.card_erase_of_mem hq₀
      omega
    rcases Finset.eq_empty_or_nonempty T with hTe | ⟨q₁, hq₁⟩
    · have hSeq : (S : Set _) = {q₀} := by
        ext q
        simp only [Finset.mem_coe, Set.mem_singleton_iff]
        constructor
        · intro hq
          by_contra hne
          have : q ∈ T := Finset.mem_erase.mpr ⟨hne, hq⟩
          rw [hTe] at this; exact Finset.notMem_empty q this
        · rintro rfl; exact hq₀
      have hpre : π ⁻¹' (S : Set _) = {x, y} := by
        ext w
        simp only [Set.mem_preimage, hSeq, Set.mem_singleton_iff, Set.mem_insert_iff]
        exact contractProj_eq_self_iff
      rw [hpre] at hpre_disc
      exact (hpre_disc ((isVertexConnected_iff.mp hG).2 (encard_pair_lt_three x y))).elim
    · have hTeq : T = {q₁} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hq₁, fun q hq ↦ ?_⟩
        by_contra hne
        have h2 : 2 ≤ T.card := by
          have hsub : ({q, q₁} : Finset _) ⊆ T := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption
          calc
            2 = ({q, q₁} : Finset _).card := (Finset.card_pair hne).symm
            _ ≤ T.card := Finset.card_le_card hsub
        omega
      have hq₁ne : q₁ ≠ q₀ := (Finset.mem_erase.mp hq₁).1
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q₁
      have hzx : z ≠ x := fun h ↦ hq₁ne (by change π z = π x; rw [h])
      have hzy : z ≠ y := fun h ↦ hq₁ne (by
        change contractProj s(x, y) z = contractProj s(x, y) x
        exact contractProj_eq_self_iff.mpr (Or.inr h))
      have hpre : π ⁻¹' (S : Set _) = {x, y, z} := by
        ext w
        simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hw
          by_cases h0 : π w = q₀
          · rcases contractProj_eq_self_iff.mp h0 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hmemT : π w ∈ T := Finset.mem_erase.mpr ⟨h0, hw⟩
            rw [hTeq, Finset.mem_singleton] at hmemT
            exact Or.inr (Or.inr ((contractProj_eq_of_ne_pair hzx hzy).mp hmemT))
        · rintro (rfl | rfl | rfl)
          · exact hq₀
          · have : π w = q₀ := contractProj_eq_self_iff.mpr (Or.inr rfl)
            rw [this]; exact hq₀
          · exact (Finset.mem_erase.mp hq₁).2
      rw [hpre] at hpre_disc
      exact ⟨z, hzx, hzy, hpre_disc⟩
  · have hinj : Set.InjOn π (π ⁻¹' S) := by
      intro u hu v hv huv
      by_contra hne
      have hs : s(u, v) = s(x, y) := (contractProj_eq_iff.mp huv).resolve_left hne
      have hu0 : π u = q₀ := by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact contractProj_eq_self_iff.mpr (Or.inr rfl)
      exact hq₀ (hu0 ▸ hu)
    have hpre_lt : (π ⁻¹' S).encard < 3 :=
      (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage π S) hinj).trans_lt hS
    exact (hpre_disc ((isVertexConnected_iff.mp hG).2 hpre_lt)).elim

private lemma exists_adj_boundary_of_walk {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) {P : V → Prop} (ha : P a) (hb : ¬ P b) :
    ∃ u v : V, u ∈ p.support ∧ v ∈ p.support ∧ G.Adj u v ∧ P u ∧ ¬ P v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u w v hadj q ih =>
    by_cases hw : P w
    · obtain ⟨u', v', hu', hv', hadj', hPu', hPv'⟩ := ih hw hb
      exact ⟨u', v', by simp [hu'], by simp [hv'], hadj', hPu', hPv'⟩
    · exact ⟨u, w, by simp, by simp, hadj, ha, hw⟩

private lemma exists_adj_in_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexConnected 3) : ∃ x y : V, G.Adj x y := by
  obtain ⟨hconn, hnt⟩ := isVertexConnected_one.mp (hG.anti (by norm_num))
  obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
  obtain ⟨p⟩ := hconn.preconnected a b
  cases p with
  | nil => exact (hab rfl).elim
  | cons hadj _ => exact ⟨a, _, hadj⟩

/-- **Tutte's Contraction Lemma**: every finite `3`-vertex-connected simple graph on at least `5`
vertices has an edge whose single-edge contraction is `3`-vertex-connected. -/
theorem exists_adj_isVertexConnected_three_contractEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 3) (hcard : 5 ≤ Nat.card V) :
    ∃ x y : V, G.Adj x y ∧ (G.contractEdge s(x, y)).IsVertexConnected 3 := by
  classical
  cases nonempty_fintype V
  by_contra hno
  push Not at hno
  let Good : Finset V → Prop := fun C ↦
    ∃ x y z : V, G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧ C.Nonempty ∧
      (∃ t : V, t ∉ C ∧ t ≠ x ∧ t ≠ y ∧ t ≠ z) ∧
      (∀ v ∈ C, v ≠ x ∧ v ≠ y ∧ v ≠ z) ∧
      (∀ a ∈ C, ∀ b : V, G.Adj a b → b ≠ x → b ≠ y → b ≠ z → b ∈ C) ∧
      (∀ a ∈ C, ∀ b ∈ C, ∃ p : G.Walk a b, ∀ t ∈ p.support, t ∈ C)
  have hcomp_good : ∀ {x y z a₀ b₀ : V} (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
      (ha₀ : a₀ ∉ ({x, y, z} : Set V)) (hb₀ : b₀ ∉ ({x, y, z} : Set V)),
      ¬ (G.induce ({x, y, z} : Set V)ᶜ).Reachable ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ →
      ∃ C : Finset V, Good C ∧
        (∀ v : V, v ∈ C ↔ ∃ hv : v ∉ ({x, y, z} : Set V),
          (G.induce ({x, y, z} : Set V)ᶜ).Reachable ⟨a₀, ha₀⟩ ⟨v, hv⟩) := by
    intro x y z a₀ b₀ hxy hzx hzy ha₀ hb₀ hnr
    let C : Finset V := Finset.univ.filter fun v ↦
      ∃ hv : v ∉ ({x, y, z} : Set V),
        (G.induce ({x, y, z} : Set V)ᶜ).Reachable ⟨a₀, ha₀⟩ ⟨v, hv⟩
    have hmem : ∀ v : V, v ∈ C ↔ ∃ hv : v ∉ ({x, y, z} : Set V),
        (G.induce ({x, y, z} : Set V)ᶜ).Reachable ⟨a₀, ha₀⟩ ⟨v, hv⟩ := fun v ↦ by
      simp [C]
    refine ⟨C, ⟨x, y, z, hxy, hzx, hzy, ⟨a₀, (hmem a₀).mpr ⟨ha₀, .rfl⟩⟩, ?_, ?_, ?_, ?_⟩, hmem⟩
    · refine ⟨b₀, ?_, ?_, ?_, ?_⟩
      · intro hbC; obtain ⟨_, hr⟩ := (hmem b₀).mp hbC; exact hnr hr
      · exact fun h ↦ hb₀ (by simp [h])
      · exact fun h ↦ hb₀ (by simp [h])
      · exact fun h ↦ hb₀ (by simp [h])
    · intro v hv
      obtain ⟨hv', _⟩ := (hmem v).mp hv
      exact ⟨fun h ↦ hv' (by simp [h]), fun h ↦ hv' (by simp [h]), fun h ↦ hv' (by simp [h])⟩
    · intro a ha b hab hbx hby hbz
      obtain ⟨ha', hra⟩ := (hmem a).mp ha
      have hb' : b ∉ ({x, y, z} : Set V) := by simp [hbx, hby, hbz]
      have hstep : (G.induce ({x, y, z} : Set V)ᶜ).Adj ⟨a, ha'⟩ ⟨b, hb'⟩ := hab
      exact (hmem b).mpr ⟨hb', hra.trans hstep.reachable⟩
    · intro a ha b hb
      obtain ⟨ha', hra⟩ := (hmem a).mp ha
      obtain ⟨hb', hrb⟩ := (hmem b).mp hb
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hra.symm.trans hrb)
      refine ⟨p, fun t ht ↦ ?_⟩
      have ht' : t ∉ ({x, y, z} : Set V) := hp t ht
      have hwalk : (G.induce ({x, y, z} : Set V)ᶜ).Reachable ⟨a, ha'⟩ ⟨t, ht'⟩ :=
        reachable_induce_iff.mpr
          ⟨p.takeUntil t ht, fun w hw ↦ hp w (p.support_takeUntil_subset_support ht hw)⟩
      exact (hmem t).mpr ⟨ht', hra.trans hwalk⟩
  have hex_good : ∃ n : ℕ, ∃ C : Finset V, Good C ∧ C.card = n := by
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_adj_in_connected hG
    obtain ⟨z₀, hzx₀, hzy₀, hdisc₀⟩ :=
      exists_triple_cut_of_not_isVertexConnected_three_contractEdge hG hcard hxy₀ (hno x₀ y₀ hxy₀)
    unfold Preconnected at hdisc₀
    push Not at hdisc₀
    obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hnr⟩ := hdisc₀
    obtain ⟨C, hC, _⟩ := hcomp_good hxy₀ hzx₀ hzy₀ ha₀ hb₀ hnr
    exact ⟨C.card, C, hC, rfl⟩
  let n₀ := Nat.find hex_good
  obtain ⟨C, ⟨x, y, z, hxy, hzx, hzy, ⟨a₀, ha₀C⟩, ⟨b₀, hb₀C, hb₀x, hb₀y, hb₀z⟩,
      hC_disj, hC_closed, _⟩, hCcard⟩ := Nat.find_spec hex_good
  -- Step 1: find `w ∈ C` adjacent to `z` using a walk from `a₀` to `b₀` avoiding `{x, y}`.
  have ha₀_not : a₀ ∉ ({x, y} : Set V) := by
    have := hC_disj a₀ ha₀C; simp [this.1, this.2.1]
  have hb₀_not : b₀ ∉ ({x, y} : Set V) := by simp [hb₀x, hb₀y]
  obtain ⟨p₁, hp₁⟩ := isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable a₀ b₀)
    (encard_pair_lt_three x y) ha₀_not hb₀_not
  obtain ⟨w, v₁, _, hv₁p, hwv₁, hwC, hv₁C⟩ :=
    exists_adj_boundary_of_walk p₁ (P := fun t ↦ t ∈ C) ha₀C hb₀C
  have hv₁_eq_z : v₁ = z := by
    by_contra hne
    have hv₁xy := hp₁ v₁ hv₁p
    have hv₁x : v₁ ≠ x := fun h ↦ hv₁xy (by simp [h])
    have hv₁y : v₁ ≠ y := fun h ↦ hv₁xy (by simp [h])
    exact hv₁C (hC_closed w hwC v₁ hwv₁ hv₁x hv₁y hne)
  have hzw : G.Adj z w := hv₁_eq_z ▸ hwv₁.symm
  -- Step 2: contract `s(z, w)` to get a triple cut `{z, w, u}`.
  obtain ⟨u, huz, huw, hdisc_u⟩ :=
    exists_triple_cut_of_not_isVertexConnected_three_contractEdge hG hcard hzw (hno z w hzw)
  unfold Preconnected at hdisc_u
  push Not at hdisc_u
  obtain ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, hnr_pq⟩ := hdisc_u
  -- Step 3: pick `s ∈ {x, y} \ {u}` and `r ∈ {p₀, q₀}` not reachable from `s` in `G - {z, w, u}`.
  have hwx : w ≠ x := (hC_disj w hwC).1
  have hwy : w ≠ y := (hC_disj w hwC).2.1
  have hxy_ne : x ≠ y := hxy.ne
  have hs_ex : ∃ s : V, (s = x ∨ s = y) ∧ s ∉ ({z, w, u} : Set V) := by
    by_cases hxu : x = u
    · refine ⟨y, Or.inr rfl, ?_⟩
      simp [hzy.symm, hwy.symm, hxu ▸ hxy_ne.symm]
    · refine ⟨x, Or.inl rfl, ?_⟩
      simp [hzx.symm, hwx.symm, hxu]
  obtain ⟨s, hsxy, hs_not⟩ := hs_ex
  have hr_ex : ∃ r : V, ∃ hr : r ∉ ({z, w, u} : Set V),
      ¬ (G.induce ({z, w, u} : Set V)ᶜ).Reachable ⟨r, hr⟩ ⟨s, hs_not⟩ := by
    by_cases hrp : (G.induce ({z, w, u} : Set V)ᶜ).Reachable ⟨p₀, hp₀⟩ ⟨s, hs_not⟩
    · refine ⟨q₀, hq₀, fun hrq ↦ hnr_pq (hrp.trans hrq.symm)⟩
    · exact ⟨p₀, hp₀, hrp⟩
  obtain ⟨r, hr_not, hnr_rs⟩ := hr_ex
  obtain ⟨E, hE_good, hE_mem⟩ := hcomp_good hzw huz huw hr_not hs_not hnr_rs
  have hx_notE : x ∉ E := by
    intro hxE
    obtain ⟨hx_not, hrx⟩ := (hE_mem x).mp hxE
    rcases hsxy with hsx | hsy
    · subst hsx; exact hnr_rs hrx
    · have hadj : (G.induce ({z, w, u} : Set V)ᶜ).Adj ⟨x, hx_not⟩ ⟨s, hs_not⟩ := hsy ▸ hxy
      exact hnr_rs (hrx.trans hadj.reachable)
  have hy_notE : y ∉ E := by
    intro hyE
    obtain ⟨hy_not, hry⟩ := (hE_mem y).mp hyE
    rcases hsxy with hsx | hsy
    · have hadj : (G.induce ({z, w, u} : Set V)ᶜ).Adj ⟨y, hy_not⟩ ⟨s, hs_not⟩ := hsx ▸ hxy.symm
      exact hnr_rs (hry.trans hadj.reachable)
    · subst hsy; exact hnr_rs hry
  have hz_notE : z ∉ E := fun h ↦ ((hE_mem z).mp h).1 (by simp)
  have hw_notE : w ∉ E := fun h ↦ ((hE_mem w).mp h).1 (by simp)
  -- Step 4: find `e₀ ∈ E` adjacent to `w` using a walk from `r` to `w` avoiding `{z, u}`.
  have hr_zu : r ∉ ({z, u} : Set V) := fun h ↦ by
    rcases h with rfl | rfl <;> exact hr_not (by simp)
  have hw_zu : w ∉ ({z, u} : Set V) := by simp [hzw.ne.symm, huw.symm]
  obtain ⟨p₂, hp₂⟩ := isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable r w)
    (encard_pair_lt_three z u) hr_zu hw_zu
  have hrE : r ∈ E := (hE_mem r).mpr ⟨hr_not, .rfl⟩
  obtain ⟨e₀, v₂, _, hv₂p, he₀v₂, he₀E, hv₂E⟩ :=
    exists_adj_boundary_of_walk p₂ (P := fun t ↦ t ∈ E) hrE hw_notE
  have hv₂_eq_w : v₂ = w := by
    by_contra hne
    have hv₂zu := hp₂ v₂ hv₂p
    have hv₂z : v₂ ≠ z := fun h ↦ hv₂zu (by simp [h])
    have hv₂u : v₂ ≠ u := fun h ↦ hv₂zu (by simp [h])
    have hv₂_not : v₂ ∉ ({z, w, u} : Set V) := by simp [hv₂z, hne, hv₂u]
    obtain ⟨he₀_not, hre₀⟩ := (hE_mem e₀).mp he₀E
    have hstep : (G.induce ({z, w, u} : Set V)ᶜ).Adj ⟨e₀, he₀_not⟩ ⟨v₂, hv₂_not⟩ := he₀v₂
    exact hv₂E ((hE_mem v₂).mpr ⟨hv₂_not, hre₀.trans hstep.reachable⟩)
  have hwe₀ : G.Adj w e₀ := hv₂_eq_w ▸ he₀v₂.symm
  -- Step 5: `E ⊆ C.erase w`, giving `E.card < C.card`, contradicting minimality of `n₀`.
  have he₀C : e₀ ∈ C := hC_closed w hwC e₀ hwe₀
    (fun h ↦ hx_notE (h ▸ he₀E)) (fun h ↦ hy_notE (h ▸ he₀E)) (fun h ↦ hz_notE (h ▸ he₀E))
  have hE_sub_C : E ⊆ C.erase w := by
    intro t htE
    have htw : t ≠ w := fun h ↦ hw_notE (h ▸ htE)
    refine Finset.mem_erase.mpr ⟨htw, ?_⟩
    obtain ⟨he₀_not, hre₀⟩ := (hE_mem e₀).mp he₀E
    obtain ⟨ht_not, hrt⟩ := (hE_mem t).mp htE
    obtain ⟨q, hq⟩ := reachable_induce_iff.mp (hre₀.symm.trans hrt)
    have hqE : ∀ m ∈ q.support, m ∈ E := fun m hm ↦ by
      have hm_not : m ∉ ({z, w, u} : Set V) := hq m hm
      have hm_reach : (G.induce ({z, w, u} : Set V)ᶜ).Reachable ⟨e₀, he₀_not⟩ ⟨m, hm_not⟩ :=
        reachable_induce_iff.mpr
          ⟨q.takeUntil m hm, fun k hk ↦ hq k (q.support_takeUntil_subset_support hm hk)⟩
      exact (hE_mem m).mpr ⟨hm_not, hre₀.trans hm_reach⟩
    have hwalkC : ∀ {a b : V} (q' : G.Walk a b), a ∈ C → (∀ m ∈ q'.support, m ∈ E) → b ∈ C := by
      intro a b q' haC hq'E
      induction q' with
      | nil => exact haC
      | @cons a₁ a₂ b₁ hadj q'' ih =>
        have ha₂E : a₂ ∈ E := hq'E a₂ (by simp)
        have ha₂C : a₂ ∈ C := hC_closed a₁ haC a₂ hadj
          (fun h ↦ hx_notE (h ▸ ha₂E)) (fun h ↦ hy_notE (h ▸ ha₂E)) (fun h ↦ hz_notE (h ▸ ha₂E))
        exact ih ha₂C (fun m hm ↦ hq'E m (by simp [hm]))
    exact hwalkC q he₀C hqE
  have hlt : E.card < n₀ := by
    calc
      E.card ≤ (C.erase w).card := Finset.card_le_card hE_sub_C
      _ < C.card := Finset.card_erase_lt_of_mem hwC
      _ = n₀ := hCcard
  exact Nat.find_min hex_good hlt ⟨E, hE_good, rfl⟩

end TutteContraction

/-! ### 2. Cyclic-Order Trichotomy on `Fin k` -/

section CyclicOrderTrichotomy

private def HasAltQuad {k : ℕ} (A B : Finset (Fin k)) : Prop :=
  ∃ i₀ i₁ i₂ i₃ : Fin k, i₀.val < i₁.val ∧ i₁.val < i₂.val ∧ i₂.val < i₃.val ∧
    ((i₀ ∈ A ∧ i₁ ∈ B ∧ i₂ ∈ A ∧ i₃ ∈ B) ∨ (i₀ ∈ B ∧ i₁ ∈ A ∧ i₂ ∈ B ∧ i₃ ∈ A))

private lemma hasAltQuad_comm {k : ℕ} {A B : Finset (Fin k)} (h : HasAltQuad A B) :
    HasAltQuad B A := by
  obtain ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hAB⟩ := h
  exact ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hAB.symm⟩

private lemma hasAltQuad_of_shift {k : ℕ} (hk : 0 < k) (s : ℕ) {A B : Finset (Fin k)}
    (h : HasAltQuad
      (Finset.univ.filter fun i : Fin k ↦ (⟨(i.val + s) % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ A)
      (Finset.univ.filter fun i : Fin k ↦ (⟨(i.val + s) % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ B)) :
    HasAltQuad A B := by
  let rot : Fin k → Fin k := fun i ↦ ⟨(i.val + s) % k, Nat.mod_lt _ hk⟩
  have hshift_one : ∀ {X Y : Finset (Fin k)} (i₀ i₁ i₂ i₃ : Fin k),
      i₀.val < i₁.val → i₁.val < i₂.val → i₂.val < i₃.val →
      rot i₀ ∈ X → rot i₁ ∈ Y → rot i₂ ∈ X → rot i₃ ∈ Y → HasAltQuad X Y := by
    intro X Y i₀ i₁ i₂ i₃ h01 h12 h23 h0 h1 h2 h3
    set s' := s % k
    have hs' : s' < k := Nat.mod_lt s hk
    have hmod : ∀ i : Fin k, (rot i).val = (i.val + s') % k := fun i ↦ by
      simp [rot, s', Nat.add_mod]
    have hlt_eq : ∀ i : Fin k, i.val + s' < k → (rot i).val = i.val + s' := fun i h ↦ by
      rw [hmod i, Nat.mod_eq_of_lt h]
    have hge_eq : ∀ i : Fin k, ¬ (i.val + s' < k) → (rot i).val = i.val + s' - k := fun i h ↦ by
      rw [hmod i, Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega)]
    by_cases c3 : i₃.val + s' < k
    · have v0 := hlt_eq i₀ (by omega); have v1 := hlt_eq i₁ (by omega)
      have v2 := hlt_eq i₂ (by omega); have v3 := hlt_eq i₃ c3
      exact ⟨rot i₀, rot i₁, rot i₂, rot i₃, by omega, by omega, by omega,
        Or.inl ⟨h0, h1, h2, h3⟩⟩
    · by_cases c2 : i₂.val + s' < k
      · have v0 := hlt_eq i₀ (by omega); have v1 := hlt_eq i₁ (by omega)
        have v2 := hlt_eq i₂ c2; have v3 := hge_eq i₃ c3
        exact ⟨rot i₃, rot i₀, rot i₁, rot i₂, by omega, by omega, by omega,
          Or.inr ⟨h3, h0, h1, h2⟩⟩
      · by_cases c1 : i₁.val + s' < k
        · have v0 := hlt_eq i₀ (by omega); have v1 := hlt_eq i₁ c1
          have v2 := hge_eq i₂ c2; have v3 := hge_eq i₃ c3
          exact ⟨rot i₂, rot i₃, rot i₀, rot i₁, by omega, by omega, by omega,
            Or.inl ⟨h2, h3, h0, h1⟩⟩
        · by_cases c0 : i₀.val + s' < k
          · have v0 := hlt_eq i₀ c0; have v1 := hge_eq i₁ c1
            have v2 := hge_eq i₂ c2; have v3 := hge_eq i₃ c3
            exact ⟨rot i₁, rot i₂, rot i₃, rot i₀, by omega, by omega, by omega,
              Or.inr ⟨h1, h2, h3, h0⟩⟩
          · have v0 := hge_eq i₀ c0; have v1 := hge_eq i₁ c1
            have v2 := hge_eq i₂ c2; have v3 := hge_eq i₃ c3
            exact ⟨rot i₀, rot i₁, rot i₂, rot i₃, by omega, by omega, by omega,
              Or.inl ⟨h0, h1, h2, h3⟩⟩
  obtain ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hAB | hBA⟩ := h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAB
    exact hshift_one i₀ i₁ i₂ i₃ h01 h12 h23 hAB.1 hAB.2.1 hAB.2.2.1 hAB.2.2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hBA
    exact hasAltQuad_comm (hshift_one i₀ i₁ i₂ i₃ h01 h12 h23 hBA.1 hBA.2.1 hBA.2.2.1 hBA.2.2.2)

private def rotEquiv {k : ℕ} (hk : 0 < k) (s : ℕ) : Fin k ≃ Fin k where
  toFun i := ⟨(i.val + s) % k, Nat.mod_lt _ hk⟩
  invFun i := ⟨(i.val + (k - s % k)) % k, Nat.mod_lt _ hk⟩
  left_inv i := by
    apply Fin.ext
    change ((i.val + s) % k + (k - s % k)) % k = i.val
    have hs : s % k < k := Nat.mod_lt s hk
    have hdiv : k * (s / k) + s % k = s := Nat.div_add_mod s k
    have hmul : k * (s / k + 1) = k * (s / k) + k := Nat.mul_succ k (s / k)
    rw [Nat.mod_add_mod, show i.val + s + (k - s % k) = i.val + k * (s / k + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    change ((i.val + (k - s % k)) % k + s) % k = i.val
    have hs : s % k < k := Nat.mod_lt s hk
    have hdiv : k * (s / k) + s % k = s := Nat.div_add_mod s k
    have hmul : k * (s / k + 1) = k * (s / k) + k := Nat.mul_succ k (s / k)
    rw [Nat.mod_add_mod, show i.val + (k - s % k) + s = i.val + k * (s / k + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

private lemma card_filter_rot {k : ℕ} (hk : 0 < k) (s : ℕ) (X : Finset (Fin k)) :
    (Finset.univ.filter fun i : Fin k ↦ (⟨(i.val + s) % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ X).card =
      X.card := by
  refine Finset.card_bij (fun i _ ↦ rotEquiv hk s i) ?_ ?_ ?_
  · intro i hi
    simpa [rotEquiv] using hi
  · intro i₁ _ i₂ _ h
    exact (rotEquiv hk s).injective h
  · intro j hj
    refine ⟨(rotEquiv hk s).symm j, ?_, (rotEquiv hk s).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change rotEquiv hk s ((rotEquiv hk s).symm j) ∈ X
    rw [(rotEquiv hk s).apply_symm_apply]
    exact hj

/-- **Cyclic-Order Trichotomy on `Fin k`**: if `A, B ⊆ Fin k` (`k ≥ 3`) cover `Fin k` and each has
cardinality at least `2`, then either `|A ∩ B| ≥ 3`, or `A` and `B` alternate on some strictly
increasing quadruple `i₀ < i₁ < i₂ < i₃`, or after a cyclic rotation and optional swap of `A` and
`B`, `A` and `B` form two complementary cyclic intervals overlapping in at most their two boundary
endpoints `0` and `p`. -/
theorem cyclicOrder_trichotomy {k : ℕ} (hk : 3 ≤ k) (A B : Finset (Fin k))
    (hcov : ∀ i : Fin k, i ∈ A ∨ i ∈ B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    3 ≤ (A ∩ B).card ∨
    (∃ i₀ i₁ i₂ i₃ : Fin k, i₀.val < i₁.val ∧ i₁.val < i₂.val ∧ i₂.val < i₃.val ∧
      ((i₀ ∈ A ∧ i₁ ∈ B ∧ i₂ ∈ A ∧ i₃ ∈ B) ∨ (i₀ ∈ B ∧ i₁ ∈ A ∧ i₂ ∈ B ∧ i₃ ∈ A))) ∨
    (∃ (s p : ℕ) (_ : 1 ≤ p) (_ : p < k) (swapAB addY0 addXp : Bool),
      let rot : Fin k → Fin k := fun i ↦ ⟨(i.val + s) % k, Nat.mod_lt _ (by omega)⟩
      let A₁ : Finset (Fin k) := if swapAB then B else A
      let B₁ : Finset (Fin k) := if swapAB then A else B
      (∀ i : Fin k, rot i ∈ A₁ ↔ i.val < p ∨ (addXp = true ∧ i.val = p)) ∧
      (∀ i : Fin k, rot i ∈ B₁ ↔ p ≤ i.val ∨ (addY0 = true ∧ i.val = 0))) := by
  have hk0 : 0 < k := by omega
  by_cases h3 : 3 ≤ (A ∩ B).card
  · exact Or.inl h3
  by_cases halt : HasAltQuad A B
  · exact Or.inr (Or.inl halt)
  right; right
  have hle2 : (A ∩ B).card ≤ 2 := by omega
  -- Helper: setup shifted sets `A'`, `B'` for any shift `s`.
  have hshift_props : ∀ s : ℕ,
      let rot : Fin k → Fin k := fun i ↦ ⟨(i.val + s) % k, Nat.mod_lt _ hk0⟩
      let A' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ A
      let B' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ B
      (∀ i : Fin k, i ∈ A' ∨ i ∈ B') ∧ ¬ HasAltQuad A' B' ∧
      2 ≤ A'.card ∧ 2 ≤ B'.card := fun s ↦ by
    refine ⟨fun i ↦ ?_, fun h ↦ halt (hasAltQuad_of_shift hk0 s h), ?_, ?_⟩
    · simpa using hcov ⟨(i.val + s) % k, Nat.mod_lt _ hk0⟩
    · rw [card_filter_rot hk0 s A]; exact hA
    · rw [card_filter_rot hk0 s B]; exact hB
  -- Case split on `(A ∩ B).card ∈ {0, 1, 2}`.
  have hcases : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 ∨ (A ∩ B).card = 2 := by omega
  rcases hcases with hcard0 | hcard1 | hcard2
  · -- Case 0: `A ∩ B = ∅`. Find a boundary `s` with `s ∈ A` and `(s - 1) mod k ∈ B`.
    have hdisj : ∀ i : Fin k, ¬ (i ∈ A ∧ i ∈ B) := by
      have hempty : A ∩ B = ∅ := Finset.card_eq_zero.mp hcard0
      intro i ⟨hiA, hiB⟩
      have : i ∈ A ∩ B := Finset.mem_inter.mpr ⟨hiA, hiB⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    obtain ⟨b, hbB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hex_t : ∃ t : ℕ, (⟨(b.val + t) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ A := by
      refine ⟨(a.val + k - b.val) % k, ?_⟩
      have hidx : (b.val + (a.val + k - b.val) % k) % k = a.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + (a.val + k - b.val) = a.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt a.isLt]
      convert haA using 1
      exact Fin.ext hidx
    let t₀ := Nat.find hex_t
    have ht₀A : (⟨(b.val + t₀) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ A := Nat.find_spec hex_t
    have ht₀_pos : 0 < t₀ := by
      by_contra h0
      have ht0 : t₀ = 0 := by omega
      have heq : (⟨(b.val + t₀) % k, Nat.mod_lt _ hk0⟩ : Fin k) = b :=
        Fin.ext (by simp [ht0, Nat.mod_eq_of_lt b.isLt])
      rw [heq] at ht₀A
      exact hdisj b ⟨ht₀A, hbB⟩
    have ht₀_prev : (⟨(b.val + (t₀ - 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ B := by
      have hnotA : (⟨(b.val + (t₀ - 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∉ A :=
        Nat.find_min hex_t (by omega)
      exact (hcov _).resolve_left hnotA
    let s := (b.val + t₀) % k
    let rot : Fin k → Fin k := fun i ↦ ⟨(i.val + s) % k, Nat.mod_lt _ hk0⟩
    let A' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ A
    let B' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ B
    obtain ⟨hcov', halt', _, _⟩ := hshift_props s
    have hdisj' : ∀ i : Fin k, ¬ (i ∈ A' ∧ i ∈ B') := fun i ⟨h1, h2⟩ ↦
      hdisj (rot i) ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have h0A' : (⟨0, hk0⟩ : Fin k) ∈ A' := by
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, rot, Nat.zero_add, s,
        Nat.mod_mod]
      exact ht₀A
    have hlastB' : (⟨k - 1, by omega⟩ : Fin k) ∈ B' := by
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, rot, s]
      have hidx : (k - 1 + (b.val + t₀) % k) % k = (b.val + (t₀ - 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show k - 1 + (b.val + t₀) = (b.val + (t₀ - 1)) + k by omega, Nat.add_mod_right]
      convert ht₀_prev using 1
      exact Fin.ext hidx
    have hex_p : ∃ n : ℕ, ∃ hn : n < k, (⟨n, hn⟩ : Fin k) ∈ B' :=
      ⟨k - 1, by omega, hlastB'⟩
    let p := Nat.find hex_p
    obtain ⟨hpk, hpB'⟩ := Nat.find_spec hex_p
    have hp1 : 1 ≤ p := by
      by_contra h0
      have hp0 : p = 0 := by omega
      have : (⟨0, hk0⟩ : Fin k) ∈ B' := by convert hpB' using 1; exact Fin.ext hp0.symm
      exact hdisj' ⟨0, hk0⟩ ⟨h0A', this⟩
    have hlow : ∀ i : Fin k, i.val < p → i ∈ A' ∧ i ∉ B' := fun i hi ↦ by
      have hnotB : i ∉ B' := fun hiB ↦ Nat.find_min hex_p hi ⟨i.isLt, hiB⟩
      exact ⟨(hcov' i).resolve_right hnotB, hnotB⟩
    have hhigh : ∀ i : Fin k, p ≤ i.val → i ∈ B' ∧ i ∉ A' := fun i hi ↦ by
      have hiB : i ∈ B' := by
        by_contra hnotB
        have hiA : i ∈ A' := (hcov' i).resolve_right hnotB
        have hpi : p < i.val := by
          by_contra hle
          have heq : i = ⟨p, hpk⟩ := Fin.ext (by dsimp; omega)
          exact hnotB (heq ▸ hpB')
        have hik : i.val < k - 1 := by
          by_contra hge
          have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact hnotB (heq ▸ hlastB')
        exact halt' ⟨⟨0, hk0⟩, ⟨p, hpk⟩, i, ⟨k - 1, by omega⟩,
          by dsimp; omega, by dsimp; omega, by dsimp; omega,
          Or.inl ⟨h0A', hpB', hiA, hlastB'⟩⟩
      exact ⟨hiB, fun hiA ↦ hdisj' i ⟨hiA, hiB⟩⟩
    refine ⟨s, p, hp1, hpk, false, false, false, ?_, ?_⟩
    · intro i
      simp only [Bool.false_eq_true, false_and, or_false, ↓reduceIte]
      constructor
      · intro hi
        by_contra hge
        exact (hhigh i (by omega)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · intro hi
        exact (Finset.mem_filter.mp (hlow i hi).1).2
    · intro i
      simp only [Bool.false_eq_true, false_and, or_false, ↓reduceIte]
      constructor
      · intro hi
        by_contra hlt
        exact (hlow i (by omega)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · intro hi
        exact (Finset.mem_filter.mp (hhigh i hi).1).2
  · -- Case 1: `(A ∩ B).card = 1`. Rotate the unique common point `c` to `0`.
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
    have hcAB : c ∈ A ∧ c ∈ B := Finset.mem_inter.mp (hc_eq ▸ Finset.mem_singleton_self c)
    let s := c.val
    let rot : Fin k → Fin k := fun i ↦ ⟨(i.val + s) % k, Nat.mod_lt _ hk0⟩
    let A' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ A
    let B' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ B
    obtain ⟨hcov', halt', hA'card, hB'card⟩ := hshift_props s
    have h0A' : (⟨0, hk0⟩ : Fin k) ∈ A' := by
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, rot, Nat.zero_add, s,
        Nat.mod_eq_of_lt c.isLt]
      exact hcAB.1
    have h0B' : (⟨0, hk0⟩ : Fin k) ∈ B' := by
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, rot, Nat.zero_add, s,
        Nat.mod_eq_of_lt c.isLt]
      exact hcAB.2
    have hinter' : ∀ i : Fin k, i ∈ A' → i ∈ B' → i.val = 0 := by
      intro i hiA hiB
      have hmem : rot i ∈ A ∩ B :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2⟩
      rw [hc_eq, Finset.mem_singleton] at hmem
      have h0 : rot ⟨0, hk0⟩ = c := Fin.ext (by simp [rot, s, Nat.mod_eq_of_lt c.isLt])
      exact congrArg Fin.val ((rotEquiv hk0 s).injective (hmem.trans h0.symm))
    let swapAB : Bool := decide ((⟨1, by omega⟩ : Fin k) ∈ B')
    let A₁' : Finset (Fin k) := if swapAB then B' else A'
    let B₁' : Finset (Fin k) := if swapAB then A' else B'
    have hcov₁ : ∀ i : Fin k, i ∈ A₁' ∨ i ∈ B₁' := by
      intro i
      cases hsw : swapAB
      · simp only [A₁', B₁', hsw, Bool.false_eq_true, ↓reduceIte]; exact hcov' i
      · simp only [A₁', B₁', hsw, ↓reduceIte]; exact (hcov' i).symm
    have halt₁ : ¬ HasAltQuad A₁' B₁' := by
      cases hsw : swapAB
      · simp only [A₁', B₁', hsw, Bool.false_eq_true, ↓reduceIte]; exact halt'
      · simp only [A₁', B₁', hsw, ↓reduceIte]; exact fun h ↦ halt' (hasAltQuad_comm h)
    have h0A₁ : (⟨0, hk0⟩ : Fin k) ∈ A₁' := by
      cases hsw : swapAB <;> simp [A₁', hsw, h0A', h0B']
    have h0B₁ : (⟨0, hk0⟩ : Fin k) ∈ B₁' := by
      cases hsw : swapAB <;> simp [B₁', hsw, h0A', h0B']
    have hinter₁ : ∀ i : Fin k, i ∈ A₁' → i ∈ B₁' → i.val = 0 := by
      intro i h1 h2
      cases hsw : swapAB
      · simp only [A₁', B₁', hsw, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact hinter' i h1 h2
      · simp only [A₁', B₁', hsw, ↓reduceIte] at h1 h2
        exact hinter' i h2 h1
    have h1A₁ : (⟨1, by omega⟩ : Fin k) ∈ A₁' := by
      by_cases h1B : (⟨1, by omega⟩ : Fin k) ∈ B'
      · simp [A₁', swapAB, h1B]
      · simp only [A₁', swapAB, h1B, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (hcov' ⟨1, by omega⟩).resolve_right h1B
    have h1notB₁ : (⟨1, by omega⟩ : Fin k) ∉ B₁' := fun h1B₁ ↦ by
      have := hinter₁ ⟨1, by omega⟩ h1A₁ h1B₁; dsimp at this; omega
    have hB₁_card : 2 ≤ B₁'.card := by
      cases hsw : swapAB
      · simp only [B₁', hsw, Bool.false_eq_true, ↓reduceIte]; exact hB'card
      · simp only [B₁', hsw, ↓reduceIte]; exact hA'card
    have hex_p : ∃ n : ℕ, ∃ hn : n < k, 1 ≤ n ∧ (⟨n, hn⟩ : Fin k) ∈ B₁' := by
      have hpos : 0 < (B₁'.erase ⟨0, hk0⟩).card := by
        have := Finset.card_erase_of_mem h0B₁; omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      obtain ⟨hj0, hjB⟩ := Finset.mem_erase.mp hj
      have hj1 : 1 ≤ j.val := by
        by_contra h0; exact hj0 (Fin.ext (by dsimp; omega))
      exact ⟨j.val, j.isLt, hj1, hjB⟩
    let p := Nat.find hex_p
    obtain ⟨hpk, hp1, hpB₁⟩ := Nat.find_spec hex_p
    have hp2 : 2 ≤ p := by
      by_contra hlt
      have hp_eq : p = 1 := by omega
      exact h1notB₁ (by convert hpB₁ using 1; exact Fin.ext hp_eq.symm)
    have hlow : ∀ i : Fin k, 0 < i.val → i.val < p → i ∈ A₁' ∧ i ∉ B₁' := fun i hi0 hip ↦ by
      have hnotB : i ∉ B₁' := fun hiB ↦ Nat.find_min hex_p hip ⟨i.isLt, by omega, hiB⟩
      exact ⟨(hcov₁ i).resolve_right hnotB, hnotB⟩
    have hhigh : ∀ i : Fin k, p ≤ i.val → i ∈ B₁' ∧ i ∉ A₁' := fun i hi ↦ by
      have hi_notA : i ∉ A₁' := by
        intro hiA
        have hpi : p < i.val := by
          by_contra hle
          have heq : i = ⟨p, hpk⟩ := Fin.ext (by dsimp; omega)
          have h0 := hinter₁ ⟨p, hpk⟩ (heq ▸ hiA) hpB₁
          dsimp at h0; omega
        exact halt₁ ⟨⟨0, hk0⟩, ⟨1, by omega⟩, ⟨p, hpk⟩, i,
          by dsimp; omega, by dsimp; omega, by dsimp; omega,
          Or.inr ⟨h0B₁, h1A₁, hpB₁, hiA⟩⟩
      exact ⟨(hcov₁ i).resolve_left hi_notA, hi_notA⟩
    refine ⟨s, p, hp1, hpk, swapAB, true, false, ?_, ?_⟩
    · intro i
      have hmemA : rot i ∈ (if swapAB then B else A) ↔ i ∈ A₁' := by
        cases hsw : swapAB <;> simp [A₁', A', B', hsw]
      rw [hmemA]
      simp only [Bool.false_eq_true, false_and, or_false]
      constructor
      · intro hi
        by_contra hge
        exact (hhigh i (by omega)).2 hi
      · intro hi
        rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
        · exact (Fin.ext hi0 : i = ⟨0, hk0⟩) ▸ h0A₁
        · exact (hlow i hi0 hi).1
    · intro i
      have hmemB : rot i ∈ (if swapAB then A else B) ↔ i ∈ B₁' := by
        cases hsw : swapAB <;> simp [B₁', A', B', hsw]
      rw [hmemB]
      simp only [true_and]
      constructor
      · intro hi
        by_contra hno
        push Not at hno
        exact (hlow i (by omega) hno.1).2 hi
      · rintro (hi | hi0)
        · exact (hhigh i hi).1
        · exact (Fin.ext hi0 : i = ⟨0, hk0⟩) ▸ h0B₁
  · -- Case 2: `(A ∩ B).card = 2`. Rotate one common point `c₁` to `0`, second to `p`.
    obtain ⟨c₁, c₂, hcne, hc_eq⟩ := Finset.card_eq_two.mp hcard2
    have hc₁AB : c₁ ∈ A ∧ c₁ ∈ B := Finset.mem_inter.mp (hc_eq ▸ by simp)
    have hc₂AB : c₂ ∈ A ∧ c₂ ∈ B := Finset.mem_inter.mp (hc_eq ▸ by simp)
    let s := c₁.val
    let rot : Fin k → Fin k := fun i ↦ ⟨(i.val + s) % k, Nat.mod_lt _ hk0⟩
    let A' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ A
    let B' := Finset.univ.filter fun i : Fin k ↦ rot i ∈ B
    obtain ⟨hcov', halt', _, _⟩ := hshift_props s
    let p := (c₂.val + k - c₁.val) % k
    have hpk : p < k := Nat.mod_lt _ hk0
    have hrot_0 : rot ⟨0, hk0⟩ = c₁ := Fin.ext (by simp [rot, s, Nat.mod_eq_of_lt c₁.isLt])
    have hrot_p : rot ⟨p, hpk⟩ = c₂ := by
      apply Fin.ext
      change ((c₂.val + k - c₁.val) % k + c₁.val) % k = c₂.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show c₂.val + k - c₁.val + c₁.val = c₂.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt c₂.isLt]
    have hp1 : 1 ≤ p := by
      by_contra h0
      have hp0 : p = 0 := by omega
      have : c₁ = c₂ := by
        rw [← hrot_0, ← hrot_p]; congr 1; exact Fin.ext hp0.symm
      exact hcne this
    have h0A' : (⟨0, hk0⟩ : Fin k) ∈ A' := by simp [A', hrot_0, hc₁AB.1]
    have h0B' : (⟨0, hk0⟩ : Fin k) ∈ B' := by simp [B', hrot_0, hc₁AB.2]
    have hpA' : (⟨p, hpk⟩ : Fin k) ∈ A' := by simp [A', hrot_p, hc₂AB.1]
    have hpB' : (⟨p, hpk⟩ : Fin k) ∈ B' := by simp [B', hrot_p, hc₂AB.2]
    have hinter' : ∀ i : Fin k, i ∈ A' → i ∈ B' → i.val = 0 ∨ i.val = p := by
      intro i hiA hiB
      have hmem : rot i ∈ A ∩ B :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2⟩
      rw [hc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · left; exact congrArg Fin.val ((rotEquiv hk0 s).injective (h1.trans hrot_0.symm))
      · right; exact congrArg Fin.val ((rotEquiv hk0 s).injective (h2.trans hrot_p.symm))
    -- Neither open arc `L = (0, p)` nor `R = (p, k)` can mix exclusive labels, and `L, R` cannot
    -- share the same exclusive label.
    have hL_mono : ∀ i₁ i₂ : Fin k, 0 < i₁.val → i₁.val < p → 0 < i₂.val → i₂.val < p →
        i₁ ∈ A' → i₂ ∈ B' → False := by
      intro i₁ i₂ h10 h1p h20 h2p h1A h2B
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · exact halt' ⟨⟨0, hk0⟩, i₁, i₂, ⟨p, hpk⟩, by dsimp; omega, hlt, by dsimp; omega,
          Or.inr ⟨h0B', h1A, h2B, hpA'⟩⟩
      · have h0p := hinter' i₁ h1A ((Fin.ext heq : i₁ = i₂) ▸ h2B)
        omega
      · exact halt' ⟨⟨0, hk0⟩, i₂, i₁, ⟨p, hpk⟩, by dsimp; omega, hgt, by dsimp; omega,
          Or.inl ⟨h0A', h2B, h1A, hpB'⟩⟩
    have hR_mono : ∀ i₁ i₂ : Fin k, p < i₁.val → p < i₂.val → i₁ ∈ A' → i₂ ∈ B' → False := by
      intro i₁ i₂ h1p h2p h1A h2B
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · exact halt' ⟨⟨0, hk0⟩, ⟨p, hpk⟩, i₁, i₂, by dsimp; omega, by dsimp; omega, hlt,
          Or.inl ⟨h0A', hpB', h1A, h2B⟩⟩
      · have h0p := hinter' i₁ h1A ((Fin.ext heq : i₁ = i₂) ▸ h2B)
        omega
      · exact halt' ⟨⟨0, hk0⟩, ⟨p, hpk⟩, i₂, i₁, by dsimp; omega, by dsimp; omega, hgt,
          Or.inr ⟨h0B', hpA', h2B, h1A⟩⟩
    have hLR_A : ∀ i₁ i₂ : Fin k, 0 < i₁.val → i₁.val < p → p < i₂.val →
        i₁ ∈ A' → i₂ ∈ A' → False := fun i₁ i₂ h10 h1p h2p h1A h2A ↦
      halt' ⟨⟨0, hk0⟩, i₁, ⟨p, hpk⟩, i₂, by dsimp; omega, by dsimp; omega, by dsimp; omega,
        Or.inr ⟨h0B', h1A, hpB', h2A⟩⟩
    have hLR_B : ∀ i₁ i₂ : Fin k, 0 < i₁.val → i₁.val < p → p < i₂.val →
        i₁ ∈ B' → i₂ ∈ B' → False := fun i₁ i₂ h10 h1p h2p h1B h2B ↦
      halt' ⟨⟨0, hk0⟩, i₁, ⟨p, hpk⟩, i₂, by dsimp; omega, by dsimp; omega, by dsimp; omega,
        Or.inl ⟨h0A', h1B, hpA', h2B⟩⟩
    by_cases hflip : (∃ i : Fin k, 0 < i.val ∧ i.val < p ∧ i ∉ A') ∨
        (∃ i : Fin k, p < i.val ∧ i ∉ B')
    · -- `L ⊆ B' \ A'` and `R ⊆ A' \ B'`, so use `swapAB = true`.
      have hLB : ∀ i : Fin k, 0 < i.val → i.val < p → i ∈ B' ∧ i ∉ A' := fun i hi0 hip ↦ by
        have hnotA : i ∉ A' := by
          intro hiA
          rcases hflip with ⟨j, hj0, hjp, hjA⟩ | ⟨j, hjp, hjB⟩
          · exact hL_mono i j hi0 hip hj0 hjp hiA ((hcov' j).resolve_left hjA)
          · exact hLR_A i j hi0 hip hjp hiA ((hcov' j).resolve_right hjB)
        exact ⟨(hcov' i).resolve_left hnotA, hnotA⟩
      have hRA : ∀ i : Fin k, p < i.val → i ∈ A' ∧ i ∉ B' := fun i hip ↦ by
        have hnotB : i ∉ B' := by
          intro hiB
          rcases hflip with ⟨j, hj0, hjp, hjA⟩ | ⟨j, hjp, hjB⟩
          · exact hLR_B j i hj0 hjp hip ((hcov' j).resolve_left hjA) hiB
          · exact hR_mono j i hjp hip ((hcov' j).resolve_right hjB) hiB
        exact ⟨(hcov' i).resolve_right hnotB, hnotB⟩
      refine ⟨s, p, hp1, hpk, true, true, true, ?_, ?_⟩
      · intro i
        simp only [↓reduceIte, true_and]
        have hmem : rot i ∈ B ↔ i ∈ B' := by simp [B']
        rw [hmem]
        constructor
        · intro hi
          by_contra hno; push Not at hno
          exact (hRA i (by omega)).2 hi
        · rintro (hlt | heq)
          · rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
            · exact (Fin.ext hi0 : i = ⟨0, hk0⟩) ▸ h0B'
            · exact (hLB i hi0 hlt).1
          · exact (Fin.ext heq : i = ⟨p, hpk⟩) ▸ hpB'
      · intro i
        simp only [↓reduceIte, true_and]
        have hmem : rot i ∈ A ↔ i ∈ A' := by simp [A']
        rw [hmem]
        constructor
        · intro hi
          by_contra hno; push Not at hno
          exact (hLB i (by omega) hno.1).2 hi
        · rintro (hge | hi0)
          · rcases Nat.eq_or_lt_of_le hge with heq | hlt
            · exact (Fin.ext heq.symm : i = ⟨p, hpk⟩) ▸ hpA'
            · exact (hRA i hlt).1
          · exact (Fin.ext hi0 : i = ⟨0, hk0⟩) ▸ h0A'
    · -- `L ⊆ A' \ B'` and `R ⊆ B' \ A'`, so use `swapAB = false`.
      push Not at hflip
      obtain ⟨hLA, hRB⟩ := hflip
      have hLnotB : ∀ i : Fin k, 0 < i.val → i.val < p → i ∉ B' := fun i hi0 hip hiB ↦ by
        have h0p := hinter' i (hLA i hi0 hip) hiB; omega
      have hRnotA : ∀ i : Fin k, p < i.val → i ∉ A' := fun i hip hiA ↦ by
        have h0p := hinter' i hiA (hRB i hip); omega
      refine ⟨s, p, hp1, hpk, false, true, true, ?_, ?_⟩
      · intro i
        simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        have hmem : rot i ∈ A ↔ i ∈ A' := by simp [A']
        rw [hmem]
        constructor
        · intro hi
          by_contra hno; push Not at hno
          exact hRnotA i (by omega) hi
        · rintro (hlt | heq)
          · rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
            · exact (Fin.ext hi0 : i = ⟨0, hk0⟩) ▸ h0A'
            · exact hLA i hi0 hlt
          · exact (Fin.ext heq : i = ⟨p, hpk⟩) ▸ hpA'
      · intro i
        simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        have hmem : rot i ∈ B ↔ i ∈ B' := by simp [B']
        rw [hmem]
        constructor
        · intro hi
          by_contra hno; push Not at hno
          exact hLnotB i (by omega) hno.1 hi
        · rintro (hge | hi0)
          · rcases Nat.eq_or_lt_of_le hge with heq | hlt
            · exact (Fin.ext heq.symm : i = ⟨p, hpk⟩) ▸ hpB'
            · exact hRB i hlt
          · exact (Fin.ext hi0 : i = ⟨0, hk0⟩) ▸ h0B'

end CyclicOrderTrichotomy

end SimpleGraph
