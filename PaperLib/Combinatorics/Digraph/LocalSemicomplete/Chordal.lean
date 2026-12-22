module

public import PaperLib.Combinatorics.Digraph.LocalSemicomplete.CanonicalTriple

import Mathlib.Tactic.FinCases

/-!
# Chordality of Locally Semicomplete and Semicomplete Digraphs

This module proves the Huang–Ye chordality characterization for finite loopless locally
semicomplete digraphs and derives the Meister–Telle characterization for finite semicomplete
digraphs as an immediate corollary, together with finite separation witnesses on `Fin 4`.

1. **Existence of a di-simplicial vertex**:
   `Digraph.IsLocallySemicomplete.exists_isDiSimplicial` proves that every finite nonempty
   loopless locally semicomplete digraph whose symmetric part is chordal and which contains
   neither an induced asymmetric directed cycle nor any of the four Meister–Telle forbidden
   semicomplete subdigraphs possesses a di-simplicial vertex.
2. **Chordality characterizations**:
   `Digraph.IsLocallySemicomplete.isChordal_iff` characterizes chordality of finite loopless
   locally semicomplete digraphs, and `Digraph.IsSemicomplete.isChordal_iff` specializes this to
   finite semicomplete digraphs (where induced asymmetric cycles of length at least `4` cannot
   occur and asymmetric `3`-cycles are already excluded by forbidden-subdigraph freeness).
3. **Finite separation witnesses**:
   `Digraph.lscChordalFinFour` and `Digraph.exists_fin_four_localSemicomplete_witnesses` witness
   both the necessity of excluding induced asymmetric cycles of length at least `4` (via
   `directedCycle 4`) and the existence of non-semicomplete chordal locally semicomplete
   digraphs.

## Main declarations

- `Digraph.IsLocallySemicomplete.exists_isDiSimplicial`
- `Digraph.IsLocallySemicomplete.isChordal_iff`
- `Digraph.IsSemicomplete.isChordal_iff`
- `Digraph.lscChordalFinFour`, `Digraph.lscChordalFinFour_def`, `Digraph.lscChordalFinFour_adj`,
  `Digraph.instDecidableRelLscChordalFinFourAdj`
- `Digraph.exists_fin_four_localSemicomplete_witnesses`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Digraph

namespace Digraph

section LocalSemicompleteChordal
variable {V : Type*} {D : Digraph V}

private lemma exists_canonical_mixed_of_isTypeTwo [Finite V] (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hfree : D.IsForbiddenSemicompleteFree)
    {x : V} (hx : D.IsTypeTwo x) :
    ∃ z y : V, D.symmPart.IsDiSimplicial z ∧ MixedCircuitStep D x z y := by
  have hnot1 : ¬ ∀ ⦃u w : V⦄, D.IsViolatingTriple u x w →
      D.asymPart.Adj u x ∧ D.asymPart.Adj x w := fun h ↦ hx.2.2 ⟨hx.1, hx.2.1, h⟩
  push Not at hnot1
  obtain ⟨u₀, w₀, hviol, hnasym⟩ := hnot1
  rcases hviol.exists_asym with hu₀x | hxw₀
  · have hsym : D.symmPart.Adj x w₀ := by
      by_contra hnsym
      exact hnasym hu₀x ⟨hviol.2.2.1, fun hw₀x ↦ hnsym ⟨hviol.2.2.1, hw₀x⟩⟩
    obtain ⟨u₁, hu₁_sim, hu₁_viol, hu₁_asym⟩ :=
      hlsc.exists_isCanonicalViolatingTriple_left hL hS hnocyc hfree hviol hu₀x
    exact ⟨u₁, w₀, hu₁_sim, .inl ⟨hu₁_viol, hu₁_asym, hsym⟩⟩
  · have hsym : D.symmPart.Adj u₀ x := by
      by_contra hnsym
      exact hnasym ⟨hviol.2.1, fun hxu₀ ↦ hnsym ⟨hviol.2.1, hxu₀⟩⟩ hxw₀
    obtain ⟨w₁, hw₁_sim, hw₁_viol, hw₁_asym⟩ :=
      hlsc.exists_isCanonicalViolatingTriple_right hL hS hnocyc hfree hviol hxw₀
    exact ⟨w₁, u₀, hw₁_sim, .inr ⟨hw₁_viol, hsym, hw₁_asym⟩⟩

private lemma canonical_triple_step_of_typeOne (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) (hfree : D.IsForbiddenSemicompleteFree)
    {x v w z y : V} (hv : D.IsTypeOne v) (hcan : D.IsCanonicalViolatingTriple x v w)
    (hz_sim : D.symmPart.IsDiSimplicial z) (hstep : MixedCircuitStep D x z y) :
    D.IsCanonicalViolatingTriple z v w := by
  have ⟨hxv, hvw⟩ := hv.2.2 hcan.1
  have hxw_ne : x ≠ w := hcan.1.2.2.2.1
  have hnxw : ¬ D.Adj x w := hcan.1.2.2.2.2
  have hnwx : ¬ D.Adj w x := fun hwx ↦
    not_three_asym_cycle hL hfree hxv hvw ⟨hwx, hnxw⟩
  have hw_sim : D.symmPart.IsDiSimplicial w := hcan.2.2 hvw
  have hnyw_both : ∀ {a : V}, D.symmPart.Adj a x → a ≠ w ∧ ¬ D.Adj a w ∧ ¬ D.Adj w a := by
    intro a hax
    have haw_ne : a ≠ w := fun heq ↦ hnxw (heq ▸ hax.2)
    have hnaw : ¬ D.Adj a w := fun haw ↦
      (hlsc.adj_of_mem_outNeighbor hxw_ne hax.1 haw).elim hnxw hnwx
    have hnwa : ¬ D.Adj w a := fun hwa ↦
      (hlsc.adj_of_mem_inNeighbor hxw_ne hax.2 hwa).elim hnxw hnwx
    exact ⟨haw_ne, hnaw, hnwa⟩
  rcases hstep with ⟨hzxy, hzx, hxy⟩ | ⟨hyxz, hyx, hxz⟩
  · have hyz : D.Adj y z :=
      (hlsc.adj_of_mem_inNeighbor hzxy.2.2.2.1 hzx.1 hxy.2).resolve_left hzxy.2.2.2.2
    obtain ⟨hyw_ne, hnyw, hnwy⟩ := hnyw_both hxy.symm
    have hyv_ne : y ≠ v := fun heq ↦ hxv.2 (heq ▸ hxy.2)
    have hnvy : ¬ D.Adj v y := fun hvy ↦
      (hlsc.adj_of_mem_outNeighbor hyw_ne hvy hvw.1).elim hnyw hnwy
    have hyv : D.Adj y v := (hlsc.adj_of_mem_outNeighbor hyv_ne hxy.1 hxv.1).resolve_right hnvy
    have hzw_ne : z ≠ w := fun heq ↦ hnyw (heq ▸ hyz)
    have hnzw : ¬ D.Adj z w := fun hzw ↦
      (hlsc.adj_of_mem_outNeighbor hxw_ne hzx.1 hzw).elim hnxw hnwx
    have hnwz : ¬ D.Adj w z := fun hwz ↦
      (hlsc.adj_of_mem_inNeighbor hyw_ne hyz hwz).elim hnyw hnwy
    have hzv_ne : z ≠ v := fun heq ↦ hxv.2 (heq ▸ hzx.1)
    have hnvz : ¬ D.Adj v z := fun hvz ↦
      (hlsc.adj_of_mem_outNeighbor hzw_ne hvz hvw.1).elim hnzw hnwz
    have hzv : D.Adj z v := (hlsc.adj_of_mem_outNeighbor hzv_ne hyz hyv).resolve_right hnvz
    exact ⟨⟨hv.1, hzv, hvw.1, hzw_ne, hnzw⟩, fun _ ↦ hz_sim, fun _ ↦ hw_sim⟩
  · have hzy : D.Adj z y :=
      (hlsc.adj_of_mem_outNeighbor hyxz.2.2.2.1 hyx.2 hxz.1).resolve_left hyxz.2.2.2.2
    obtain ⟨hyw_ne, hnyw, hnwy⟩ := hnyw_both hyx
    have hzw_ne : z ≠ w := fun heq ↦ hnxw (heq ▸ hxz.1)
    have hnzw : ¬ D.Adj z w := fun hzw ↦
      (hlsc.adj_of_mem_outNeighbor hyw_ne hzy hzw).elim hnyw hnwy
    have hnwz : ¬ D.Adj w z := fun hwz ↦
      (hlsc.adj_of_mem_inNeighbor hxw_ne hxz.1 hwz).elim hnxw hnwx
    have hzv_ne : z ≠ v := fun heq ↦
      (hlsc.adj_of_mem_outNeighbor hyw_ne (heq ▸ hzy) hvw.1).elim hnyw hnwy
    have hnvz : ¬ D.Adj v z := fun hvz ↦
      (hlsc.adj_of_mem_outNeighbor hzw_ne hvz hvw.1).elim hnzw hnwz
    have hzv : D.Adj z v := (hlsc.adj_of_mem_outNeighbor hzv_ne hxz.1 hxv.1).resolve_right hnvz
    exact ⟨⟨hv.1, hzv, hvw.1, hzw_ne, hnzw⟩, fun _ ↦ hz_sim, fun _ ↦ hw_sim⟩

private lemma exists_typeOne_asym_pred [Finite V] (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hfree : D.IsForbiddenSemicompleteFree)
    (hno : ∀ x : V, ¬ D.IsDiSimplicial x) {v : V} (hv : D.IsTypeOne v) :
    ∃ u : V, D.IsTypeOne u ∧ D.asymPart.Adj u v := by
  obtain ⟨u₀, w₀, hviol₀⟩ := exists_isViolatingTriple_of_not_isDiSimplicial hv.1 hv.2.1
  obtain ⟨u, w, hcan⟩ := hlsc.exists_isCanonicalViolatingTriple hL hS hnocyc hfree hviol₀
  by_contra hno_pred
  push Not at hno_pred
  have hno_type1 : ∀ x : V, D.IsCanonicalViolatingTriple x v w → ¬ D.IsTypeOne x :=
    fun x hxcan hx1 ↦ hno_pred x hx1 (hv.2.2 hxcan.1).1
  let P : V → Prop := fun x ↦ D.IsTypeTwo x ∧ D.IsCanonicalViolatingTriple x v w
  have hu_P : P u := ⟨⟨hcan.2.1 (hv.2.2 hcan.1).1, hno u, hno_type1 u hcan⟩, hcan⟩
  have hP_step : ∀ x : V, P x → ∃ z y : V, P z ∧ MixedCircuitStep D x z y := by
    rintro x ⟨hx2, hxcan⟩
    obtain ⟨z, y, hz_sim, hstep⟩ :=
      exists_canonical_mixed_of_isTypeTwo hL hlsc hS hnocyc hfree hx2
    have hz_can := canonical_triple_step_of_typeOne hL hlsc hfree hv hxcan hz_sim hstep
    exact ⟨z, y, ⟨⟨hz_sim, hno z, hno_type1 z hz_can⟩, hz_can⟩, hstep⟩
  obtain ⟨m, z, y, hinj, hstep⟩ := exists_mixed_circuit_of_step P u hu_P hP_step
  exact no_mixed_circuit hlsc hL hnocyc hfree m z y hinj hstep

private lemma exists_typeOne_asym_cycle [Finite V] {P : V → Prop} {v₀ : V} (hv₀ : P v₀)
    (hpred : ∀ v : V, P v → ∃ u : V, P u ∧ D.asymPart.Adj u v) :
    ∃ C : List V, D.asymPart.IsDirectedCycle C ∧ ∀ v ∈ C, P v := by
  classical
  let T := {v : V // P v}
  let next : T → T :=
      fun x ↦ ⟨(hpred x.val x.property).choose, (hpred x.val x.property).choose_spec.1⟩
  have hnext_adj : ∀ x : T, D.asymPart.Adj (next x).val x.val :=
    fun x ↦ (hpred x.val x.property).choose_spec.2
  let seq : ℕ → T := fun n ↦ next^[n] ⟨v₀, hv₀⟩
  obtain ⟨a₀, b₀, hab₀, heq₀⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have hexQ : ∃ b : ℕ, ∃ a < b, seq a = seq b := by
    rcases lt_or_gt_of_ne hab₀ with hlt | hgt
    · exact ⟨b₀, a₀, hlt, heq₀⟩
    · exact ⟨a₀, b₀, hgt, heq₀.symm⟩
  let b := Nat.find hexQ
  obtain ⟨a, hab, heq⟩ := Nat.find_spec hexQ
  have hbmin : ∀ b' < b, ∀ a' < b', seq a' ≠ seq b' :=
    fun b' hb' a' ha' h ↦ Nat.find_min hexQ hb' ⟨a', ha', h⟩
  let L := b - a
  have hLpos : 0 < L := Nat.sub_pos_of_lt hab
  let C : List V := (List.ofFn fun i : Fin L ↦ (seq (a + i.val)).val).reverse
  have hC_len : C.length = L := by simp [C]
  refine ⟨C, ⟨List.ne_nil_iff_length_pos.mpr (by omega), ?_, ?_, ?_⟩, ?_⟩
  · refine List.nodup_reverse.mpr (List.nodup_ofFn.mpr fun i j hij ↦ ?_)
    wlog hlt : i.val < j.val generalizing i j
    · exact if h : i = j then h else (this j i hij.symm (by omega)).symm
    exact (hbmin (a + j.val) (by omega) (a + i.val) (by omega) (Subtype.ext hij)).elim
  · rw [List.isChain_reverse]
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn, List.getElem_ofFn] at hi ⊢
    have hstep : seq (a + (i + 1)) = next (seq (a + i)) := by
      simp only [seq, ← add_assoc]; exact Function.iterate_succ_apply' next _ _
    rw [hstep]
    exact hnext_adj (seq (a + i))
  · rw [List.getLast_reverse, List.head_reverse, List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [List.length_ofFn, List.getElem_ofFn, add_zero]
    have hwrap : seq a = next (seq (a + (L - 1))) := by
      rw [heq, show Nat.find hexQ = a + (L - 1) + 1 by omega]
      exact Function.iterate_succ_apply' next _ _
    rw [hwrap]
    exact hnext_adj (seq (a + (L - 1)))
  · intro v hv
    simp only [C, List.mem_reverse, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    exact (seq (a + i.val)).property

private lemma shorter_asym_cycle_of_chord {C : List V} (hC : D.asymPart.IsDirectedCycle C)
    {i j : Fin C.length} (hij_ne : i ≠ j)
    (hnot : ¬ ((i.val + 1) % C.length = j.val ∨ (j.val + 1) % C.length = i.val))
    (hadj : D.asymPart.Adj C[i.val] C[j.val]) :
    ∃ C' : List V, D.asymPart.IsDirectedCycle C' ∧ C'.length < C.length ∧ ∀ x ∈ C', x ∈ C := by
  let L := C.length; let C' := C.rotate j.val; let k := (i.val + L - j.val) % L
  have hL : 0 < L := List.length_pos_iff.mpr hC.ne_nil
  have hkj : (k + j.val) % L = i.val := by
    dsimp [k]; rw [Nat.mod_add_mod, show i.val + L - j.val + j.val = i.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hk_pos : 0 < k := by
    by_contra hk0; rw [show k = 0 by omega, zero_add, Nat.mod_eq_of_lt j.isLt] at hkj
    exact hij_ne (Fin.ext hkj.symm)
  have hk_lt : k + 1 < L := by
    have hk_le : k < L := Nat.mod_lt _ hL; by_contra hkge; have hkeq : k + 1 = L := by omega
    exact hnot (.inl (by rw [← hkj, Nat.mod_add_mod, show k + j.val + 1 = (k + 1) + j.val by omega,
      hkeq, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]))
  let C₂ := C'.take (k + 1); have hC' := hC.rotate j.val
  have hlenC2 : C₂.length = k + 1 := List.length_take_of_le (by rw [List.length_rotate]; omega)
  refine ⟨C₂, ⟨List.ne_nil_iff_length_pos.mpr (by omega), hC'.nodup.sublist (List.take_sublist _ _),
    hC'.isChain.take (k + 1), ?_⟩, by omega,
    fun x hx ↦ List.mem_rotate.mp (List.mem_of_mem_take hx)⟩
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
  simp only [C₂, List.getElem_take, hlenC2, Nat.add_sub_cancel, C', List.getElem_rotate,
    zero_add, Nat.mod_eq_of_lt j.isLt]
  simpa only [L, hkj] using hadj

private lemma not_exists_isTypeOne [Finite V] (hL : D.IsLoopless) (hlsc : D.IsLocallySemicomplete)
    (hS : D.symmPart.IsChordal) (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C)
    (hfree : D.IsForbiddenSemicompleteFree) (hno : ∀ x : V, ¬ D.IsDiSimplicial x) :
    ¬ ∃ v : V, D.IsTypeOne v := by
  classical
  rintro ⟨v₀, hv₀⟩
  have hex_cyc : ∃ C : List V, D.asymPart.IsDirectedCycle C ∧ ∀ v ∈ C, D.IsTypeOne v :=
    exists_typeOne_asym_cycle hv₀ fun v hv ↦
      exists_typeOne_asym_pred hL hlsc hS hnocyc hfree hno hv
  let Q : ℕ → Prop := fun n ↦
    ∃ C : List V, D.asymPart.IsDirectedCycle C ∧ (∀ v ∈ C, D.IsTypeOne v) ∧ C.length = n
  have hexQ : ∃ n, Q n := let ⟨C, hC, hT⟩ := hex_cyc; ⟨C.length, C, hC, hT, rfl⟩
  obtain ⟨C, hC, hT, hClen⟩ := Nat.find_spec hexQ
  have hmin : ∀ C' : List V, D.asymPart.IsDirectedCycle C' → (∀ v ∈ C', D.IsTypeOne v) →
      C.length ≤ C'.length :=
    fun C' hC' hT' ↦ hClen ▸ Nat.find_min' hexQ ⟨C', hC', hT', rfl⟩
  let L := C.length
  have hL3 : 3 ≤ L := hC.three_le_length_of_isOriented D.isOriented_asymPart
  have hL4 : 4 ≤ L := by
    by_contra hlt; have hLeq : C.length = 3 := by omega
    have h01 := hC.adj_mod_succ ⟨0, by omega⟩
    have h12 := hC.adj_mod_succ ⟨1, by omega⟩
    have h20 := hC.adj_mod_succ ⟨2, by omega⟩
    simp only [hLeq] at h01 h12 h20
    exact not_three_asym_cycle hL hfree h01 h12 h20
  have : NeZero L := ⟨by omega⟩
  have h1val : (1 : Fin L).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  let g : Fin L → V := fun i ↦ C[i.val]
  have hginj : Function.Injective g := List.nodup_iff_injective_getElem.mp hC.nodup
  have hgfwd : ∀ i : Fin L, D.asymPart.Adj (g i) (g (i + 1)) := fun i ↦ by
    have hsucc : (i + 1).val = (i.val + 1) % L := by rw [Fin.val_add, h1val]
    simpa only [g, hsucc] using hC.adj_mod_succ i
  have hchord_symm : ∀ {i j : Fin L}, i ≠ j →
      ¬ ((i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) →
      (D.Adj (g i) (g j) ∨ D.Adj (g j) (g i)) → D.symmPart.Adj (g i) (g j) := by
    intro i j hij_ne hnon hadj
    have hna : ¬ D.asymPart.Adj (g i) (g j) := fun ha ↦ by
      obtain ⟨C', hC', hlen', hsub⟩ := shorter_asym_cycle_of_chord hC hij_ne hnon ha
      exact absurd (hmin C' hC' fun x hx ↦ hT x (hsub x hx)) (by omega)
    have hnb : ¬ D.asymPart.Adj (g j) (g i) := fun ha ↦ by
      obtain ⟨C', hC', hlen', hsub⟩ :=
        shorter_asym_cycle_of_chord hC hij_ne.symm (by tauto) ha
      exact absurd (hmin C' hC' fun x hx ↦ hT x (hsub x hx)) (by omega)
    rcases hadj with h1 | h2
    · exact ⟨h1, by_contra fun h2 ↦ hna ⟨h1, h2⟩⟩
    · exact ⟨by_contra fun h1 ↦ hnb ⟨h2, h1⟩, h2⟩
  have hnot_ind : ¬ D.IsInducedDirectedCycle C := fun hind ↦ hnocyc ⟨C, hC, hind⟩
  have hDC : D.IsDirectedCycle C := hC.mono D.asymPart_le
  have hex_chord : ∃ a b : Fin L, a ≠ b ∧
      ¬ ((a.val + 1) % L = b.val ∨ (b.val + 1) % L = a.val) ∧ D.symmPart.Adj (g a) (g b) := by
    by_contra hno_c
    push Not at hno_c
    refine hnot_ind ⟨hDC, fun i j hadj ↦ ?_⟩
    by_contra hnon
    have hij_ne : i ≠ j := fun h ↦ hadj.ne (congrArg g h)
    exact hno_c i j hij_ne (not_or.mp hnon)
      (hchord_symm hij_ne hnon ((toSimpleGraphInclusive_adj D _ _).mp hadj).2)
  obtain ⟨a, b, hab_ne, hab_non, hab_sym⟩ := hex_chord
  let d₀ := (b.val + L - a.val) % L
  have hd₀_sum : a + Fin.ofNat L d₀ = b := Fin.ext (by
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_mod, Nat.add_mod_mod,
      show a.val + (b.val + L - a.val) =
          b.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])
  have hd₀_ge2 : 2 ≤ d₀ := by
    have hd₀_lt : d₀ < L := Nat.mod_lt _ (by omega)
    by_contra hlt
    have hd01 : d₀ = 0 ∨ d₀ = 1 := by omega
    rcases hd01 with h0 | h1
    · rw [h0] at hd₀_sum; exact hab_ne (by simpa using hd₀_sum)
    · rw [h1] at hd₀_sum
      refine hab_non (.inl ?_)
      have := congrArg Fin.val hd₀_sum
      rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < L)] at this
      exact this
  have hd₀_le : d₀ ≤ L - 2 := by
    have hd₀_lt : d₀ < L := Nat.mod_lt _ (by omega)
    by_contra hgt
    have hdL : d₀ = L - 1 := by omega
    refine hab_non (.inr ?_)
    have hb1 : b + 1 = a := by
      rw [← hd₀_sum, add_assoc]
      have : Fin.ofNat L d₀ + (1 : Fin L) = 0 := Fin.ext (by
        rw [Fin.val_add, Fin.val_ofNat, h1val,
          Nat.mod_eq_of_lt hd₀_lt, show d₀ + 1 = L by omega, Nat.mod_self]; rfl)
      simpa [this]
    have := congrArg Fin.val hb1
    rw [Fin.val_add, h1val] at this
    exact this
  let R : ℕ → Prop := fun d ↦ 2 ≤ d ∧ d ≤ L - 2 ∧ ∃ i : Fin L,
    D.symmPart.Adj (g i) (g (i + Fin.ofNat L d))
  have hexR : ∃ d, R d := ⟨d₀, hd₀_ge2, hd₀_le, a, by rwa [hd₀_sum]⟩
  let s := Nat.find hexR
  obtain ⟨hs2, hsle, i₀, hi₀⟩ := Nat.find_spec hexR
  have hs_eq2 : s = 2 := by
    by_contra hne2
    have hs3 : 3 ≤ s := by omega
    have h1s_ne : i₀ + 1 ≠ i₀ + Fin.ofNat L s := fun h ↦ by
      have h1 : (1 : Fin L) = Fin.ofNat L s := add_left_cancel h
      have h2 := congrArg Fin.val h1
      rw [h1val, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : s < L)] at h2
      omega
    have hadj_1s := hlsc.adj_of_mem_outNeighbor (hginj.ne h1s_ne) (hgfwd i₀).1 hi₀.1
    have h1s_eq : i₀ + 1 + Fin.ofNat L (s - 1) = i₀ + Fin.ofNat L s := by
      rw [add_assoc]
      congr 1
      exact Fin.ext (by
        rw [Fin.val_add, h1val, Fin.val_ofNat, Fin.val_ofNat,
          Nat.mod_eq_of_lt (by omega : s - 1 < L), show 1 + (s - 1) = s by omega])
    have h1s_non : ¬ (((i₀ + 1).val + 1) % L = (i₀ + Fin.ofNat L s).val ∨
        ((i₀ + Fin.ofNat L s).val + 1) % L = (i₀ + 1).val) := by
      rintro (h1 | h2)
      · have hEq : i₀ + 1 + 1 = i₀ + Fin.ofNat L s := Fin.ext (by
          rw [Fin.val_add, h1val]; exact h1)
        have hEq' : (1 : Fin L) + 1 = Fin.ofNat L s := add_left_cancel (by rwa [← add_assoc])
        have hval := congrArg Fin.val hEq'
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 1 + 1 < L), Fin.val_ofNat,
          Nat.mod_eq_of_lt (by omega : s < L)] at hval
        omega
      · have hEq : i₀ + Fin.ofNat L s + 1 = i₀ + 1 := Fin.ext (by
          rw [Fin.val_add, h1val]; exact h2)
        have hEq' : Fin.ofNat L s + (1 : Fin L) = 1 := add_left_cancel (by rwa [← add_assoc])
        have hEq0 : Fin.ofNat L s = 0 := add_right_cancel (b := (1 : Fin L)) (by simpa using hEq')
        have hval := congrArg Fin.val hEq0
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : s < L), Fin.val_zero] at hval
        omega
    have hsym_1s : D.symmPart.Adj (g (i₀ + 1)) (g (i₀ + 1 + Fin.ofNat L (s - 1))) := by
      rw [h1s_eq]; exact hchord_symm h1s_ne h1s_non hadj_1s
    exact Nat.find_min hexR (by omega : s - 1 < s) ⟨by omega, by omega, i₀ + 1, hsym_1s⟩
  have hsym02 : D.symmPart.Adj (g i₀) (g (i₀ + 1 + 1)) := by
    have h2eq : i₀ + Fin.ofNat L s = i₀ + 1 + 1 := by
      rw [hs_eq2, add_assoc]
      congr 1
      exact Fin.ext (by rw [Fin.val_add, h1val, Fin.val_ofNat])
    rwa [← h2eq]
  have hT2 : D.IsTypeOne (g (i₀ + 1 + 1)) := hT _ (List.getElem_mem _)
  have h10_ne : g (i₀ + 1) ≠ g i₀ := hginj.ne fun h ↦ by
    have h10 : (1 : Fin L) = 0 := add_left_cancel (a := i₀) (by simpa using h)
    have hval := congrArg Fin.val h10
    rw [h1val, Fin.val_zero] at hval
    omega
  have hviol : D.IsViolatingTriple (g (i₀ + 1)) (g (i₀ + 1 + 1)) (g i₀) :=
    ⟨hT2.1, (hgfwd (i₀ + 1)).1, hsym02.2, h10_ne, (hgfwd i₀).2⟩
  exact (hT2.2.2 hviol).2.2 hsym02.1

/-- **Existence of a di-simplicial vertex (Huang–Ye)**: every finite nonempty loopless locally
semicomplete digraph whose symmetric part is chordal, with no induced asymmetric directed cycle
and no Meister–Telle forbidden semicomplete subdigraph, possesses a di-simplicial vertex. -/
theorem IsLocallySemicomplete.exists_isDiSimplicial [Finite V] [Nonempty V] (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hfree : D.IsForbiddenSemicompleteFree) :
    ∃ v : V, D.IsDiSimplicial v := by
  by_contra hno
  push Not at hno
  have hno1 : ¬ ∃ v : V, D.IsTypeOne v :=
    not_exists_isTypeOne hL hlsc hS hnocyc hfree hno
  obtain ⟨v₀, hv₀_sim⟩ := hS.exists_isDiSimplicial
  have hv₀_type2 : D.IsTypeTwo v₀ := ⟨hv₀_sim, hno v₀, fun h1 ↦ hno1 ⟨v₀, h1⟩⟩
  have hstep : ∀ v : V, D.IsTypeTwo v → ∃ z w : V, D.IsTypeTwo z ∧ MixedCircuitStep D v z w := by
    intro v hv
    obtain ⟨z, w, hz_sim, hst⟩ :=
      exists_canonical_mixed_of_isTypeTwo hL hlsc hS hnocyc hfree hv
    exact ⟨z, w, ⟨hz_sim, hno z, fun h1 ↦ hno1 ⟨z, h1⟩⟩, hst⟩
  obtain ⟨m, z, w, hinj, hcirc⟩ := exists_mixed_circuit_of_step D.IsTypeTwo v₀ hv₀_type2 hstep
  exact no_mixed_circuit hlsc hL hnocyc hfree m z w hinj hcirc

/-- **Huang–Ye chordality characterization**: a finite loopless locally semicomplete digraph `D`
is chordal if and only if its symmetric part `D.symmPart` is chordal, `D` contains no induced
asymmetric directed cycle, and `D` is free of the four Meister–Telle forbidden semicomplete
subdigraphs. -/
theorem IsLocallySemicomplete.isChordal_iff [Finite V] (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) :
    D.IsChordal ↔
      D.symmPart.IsChordal ∧ (¬ ∃ C : List V, D.IsInducedAsymCycle C) ∧
        D.IsForbiddenSemicompleteFree := by
  refine ⟨fun hD ↦ ⟨hD.isChordal_symmPart, hD.not_exists_isInducedAsymCycle,
      hD.isForbiddenSemicompleteFree⟩, fun ⟨hS, hnocyc, hfree⟩ S hS_ne ↦ ?_⟩
  have : Nonempty S := hS_ne.to_subtype
  exact (hlsc.induce S).exists_isDiSimplicial (hL.induce S) (symmPart_induce D S ▸ hS.induce S)
    (fun ⟨C, hC⟩ ↦ hnocyc ⟨C.map Subtype.val, hC.map_embedding (D.induceEmbedding S)⟩)
    ((D.induceEmbedding S).isForbiddenSemicompleteFree hfree)

/-- **Meister–Telle chordality characterization for semicomplete digraphs**: a finite semicomplete
digraph `D` is chordal if and only if its symmetric part `D.symmPart` is chordal and `D` is free
of the four Meister–Telle forbidden semicomplete subdigraphs. -/
theorem IsSemicomplete.isChordal_iff [Finite V] (hsemi : D.IsSemicomplete) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ D.IsForbiddenSemicompleteFree := by
  rw [hsemi.isLocallySemicomplete.isChordal_iff hsemi.isLoopless]
  refine ⟨fun ⟨hS, _, hfree⟩ ↦ ⟨hS, hfree⟩, fun ⟨hS, hfree⟩ ↦ ⟨hS, ?_, hfree⟩⟩
  rintro ⟨C, hC⟩
  have hlen3 : 3 ≤ C.length := hC.three_le_length
  by_cases hlen4 : 4 ≤ C.length
  · have h02_ne : C[0]'(by omega) ≠ C[2]'(by omega) := fun h ↦ by
      have := (List.nodup_iff_injective_getElem.mp hC.1.nodup)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h
      simp at this
    have h02_adj : D.toSimpleGraphInclusive.Adj (C[0]'(by omega)) (C[2]'(by omega)) :=
      (toSimpleGraphInclusive_adj D _ _).mpr ⟨h02_ne, hsemi.adj_or_adj h02_ne⟩
    rcases hC.2.2 (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) h02_adj with h1 | h2
    · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < C.length)] at h1; norm_num at h1
    · rw [Nat.mod_eq_of_lt (by omega : 2 + 1 < C.length)] at h2; norm_num at h2
  · have hlen : C.length = 3 := by omega
    have h01 := hC.1.adj_mod_succ ⟨0, by omega⟩
    have h12 := hC.1.adj_mod_succ ⟨1, by omega⟩
    have h20 := hC.1.adj_mod_succ ⟨2, by omega⟩
    simp only [hlen] at h01 h12 h20
    exact not_three_asym_cycle hsemi.isLoopless hfree h01 h12 h20

end LocalSemicompleteChordal

/-! ### Finite Separation Witnesses -/

section Witnesses

/-- A `4`-vertex non-semicomplete chordal locally semicomplete digraph (missing any arc between
`0` and `3`). -/
@[expose] def lscChordalFinFour : Digraph (Fin 4) :=
  ofArcSet {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)}

/-- Definitional unfolding of `Digraph.lscChordalFinFour`. -/
lemma lscChordalFinFour_def :
    lscChordalFinFour = ofArcSet {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)} := rfl

/-- Adjacency characterization of `Digraph.lscChordalFinFour`. -/
@[simp, grind =] theorem lscChordalFinFour_adj (u v : Fin 4) :
    lscChordalFinFour.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 3) := by
  simp only [lscChordalFinFour, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  tauto

/-- Decidable adjacency instance for `Digraph.lscChordalFinFour`. -/
instance instDecidableRelLscChordalFinFourAdj : DecidableRel lscChordalFinFour.Adj :=
  fun u v ↦ decidable_of_iff' _ (lscChordalFinFour_adj u v)

/-- Separation witnesses on `Fin 4`:
1. `directedCycle 4` is loopless, locally semicomplete, has chordal symmetric part, and is
   forbidden-semicomplete-free, yet contains the induced asymmetric `4`-cycle `[0, 1, 2, 3]` and
   fails to be chordal;
2. `lscChordalFinFour` is loopless, locally semicomplete, non-semicomplete, and chordal. -/
theorem exists_fin_four_localSemicomplete_witnesses :
    ((directedCycle 4).IsLoopless ∧ (directedCycle 4).IsLocallySemicomplete ∧
      (directedCycle 4).symmPart.IsChordal ∧
      (directedCycle 4).IsForbiddenSemicompleteFree ∧
      (directedCycle 4).IsInducedAsymCycle [0, 1, 2, 3] ∧
      ¬ (directedCycle 4).IsChordal) ∧
    (lscChordalFinFour.IsLoopless ∧ lscChordalFinFour.IsLocallySemicomplete ∧
      ¬ lscChordalFinFour.IsSemicomplete ∧ lscChordalFinFour.IsChordal) := by
  let : DecidableRel (directedCycle 4).Adj :=
    fun u v ↦ decidable_of_iff' _ (directedCycle_adj u v)
  have hor4 : (directedCycle 4).IsOriented := by
    rw [isOriented_iff]
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all [directedCycle_adj]
  have hcyc4 : (directedCycle 4).IsInducedAsymCycle [0, 1, 2, 3] := by
    refine ⟨⟨List.cons_ne_nil _ _, by decide, ?_, ?_⟩,
      ⟨List.cons_ne_nil _ _, by decide, ?_, ?_⟩, fun i j hadj ↦ ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, asymPart_adj, and_true]
      decide
    · simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons, asymPart_adj]
      decide
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      decide
    · simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
      decide
    · rw [toSimpleGraphInclusive_adj] at hadj
      fin_cases i <;> fin_cases j <;> simp_all [directedCycle_adj]
  have hno_symm_emb : ∀ {F : Digraph (Fin 4)}, F.Adj 0 2 → F.Adj 2 0 →
      IsEmpty (F.Embedding (directedCycle 4)) := fun h02 h20 ↦
    ⟨fun f ↦ hor4 (f.map_rel_iff.mpr h02) (f.map_rel_iff.mpr h20)⟩
  have hfree4 : (directedCycle 4).IsForbiddenSemicompleteFree := by
    refine ⟨hno_symm_emb (by decide) (by decide), hno_symm_emb (by decide) (by decide),
      hno_symm_emb (by decide) (by decide), ⟨fun f ↦ ?_⟩⟩
    have h01 : (directedCycle 4).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    have h12 : (directedCycle 4).Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
    have h20 : (directedCycle 4).Adj (f 2) (f 0) := f.map_rel_iff.mpr (by decide)
    generalize f 0 = a at h01 h20
    generalize f 1 = b at h01 h12
    generalize f 2 = c at h12 h20
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [directedCycle_adj]
  refine ⟨⟨by decide, by decide, symmPart_of_isOriented hor4 ▸ isChordal_bot, hfree4, hcyc4,
      hcyc4.not_isChordal⟩,
    ⟨by decide, by decide, by decide,
      IsPerfectElimination.isChordal (σ := Equiv.refl (Fin 4))
        (by rw [isPerfectElimination_iff]; decide)⟩⟩

end Witnesses

end Digraph
