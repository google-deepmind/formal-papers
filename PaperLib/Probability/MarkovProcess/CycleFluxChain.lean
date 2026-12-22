/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CycleFluxForest

/-!
# Derived Loop-Erased Markov Chain, Stationary Distribution, and Cycle-Popping Fluxes

Algebraic and probabilistic transition theory for the Qian--Qian--Qian derived loop-erased Markov
chain `(η_n, X_{n+1})` associated with a finite-state Markov generator `Q : Matrix S S ℝ`:
* Derived-path step weights `Matrix.derivedStepWeight` and path weights `Matrix.derivedWeight`;
* Exact algebraic global balance `Matrix.derivedWeight_balance` and exact cycle-popping sums
  `Matrix.sum_poppedCycle_derivedStepWeight`;
* Embedded jump transition matrix `Matrix.jumpMatrix`, derived-pair transition matrix
  `Matrix.derivedPairProb`, stationary distribution `Matrix.derivedPairDist`, and stationary
  cycle-popping flux identity `Matrix.sum_poppedCycle_derivedPairDist`;
* Uniqueness of left null vectors of irreducible generators `Matrix.eq_smul_stationaryWeight` and
  a concrete three-state witness on `Matrix.asymCycleGeneratorFinThree`.

## Main declarations

* `Matrix.derivedStepWeight`, `Matrix.derivedWeight`, `Matrix.derivedWeight_balance`,
  `Matrix.sum_poppedCycle_derivedStepWeight`, `Matrix.sum_head_derivedWeight_eq`.
* `Matrix.jumpMatrix`, `Matrix.isStochasticMatrix_jumpMatrix`, `Matrix.derivedPairProb`,
  `Matrix.isStochasticMatrix_derivedPairProb`, `Matrix.derivedPairWeight`,
  `Matrix.derivedPairNorm`, `Matrix.derivedPairDist`, `Matrix.isProbDist_derivedPairDist`,
  `Matrix.derivedPairDist_vecMul_derivedPairProb`, `Matrix.sum_poppedCycle_derivedPairDist`,
  `Matrix.eq_smul_stationaryWeight_of_vecMul_eq_zero`, `Matrix.witness_derivedPairDist_fin_three`.

## References

* Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng, *The limit of mesoscopic one-way fluxes in a
  nonequilibrium chemical reaction with complex mechanism*, arXiv:2111.07497 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Simple-path list helpers, derived weights, global balance, and cycle-popping sums -/

section SimplePathHelpers
variable {S : Type*}

private lemma dropLast_ne_nil_of_two_le {l : List S} (hl : 2 ≤ l.length) : l.dropLast ≠ [] :=
  List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)

private lemma two_le_length_of_head_ne_last {γ : SimplePath S} (hne : γ.head ≠ γ.last) :
    2 ≤ γ.vertices.length := by
  by_contra hlt; push Not at hlt
  have hlen1 : γ.vertices.length = 1 := le_antisymm (by omega) γ.length_pos
  rcases hlv : γ.vertices with - | ⟨a, t⟩
  · exact γ.nonempty hlv
  · have ht0 : t = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hlv, List.length_cons] at hlen1; omega)
    subst ht0
    have h1 : γ.head = a := by simp [SimplePath.head_def, hlv]
    have h2 : γ.last = a := by simp [SimplePath.last_def, hlv]
    exact hne (h1.trans h2.symm)

private lemma dropLast_append_singleton (l : List S) (x : S) : (l ++ [x]).dropLast = l := by
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil x []), List.dropLast_singleton,
    List.append_nil]

private lemma last_notMem_dropLast (γ : SimplePath S) : γ.last ∉ γ.vertices.dropLast := fun h ↦ by
  have happ : γ.vertices.dropLast ++ [γ.last] = γ.vertices :=
    List.dropLast_append_getLast γ.nonempty
  have hnd : (γ.vertices.dropLast ++ [γ.last]).Nodup := by rw [happ]; exact γ.nodup
  exact (List.nodup_append.mp hnd).2.2 γ.last h γ.last (List.mem_singleton_self _) rfl

private lemma nonempty_erase_last_iff_two_le [DecidableEq S] (γ : SimplePath S) :
    (γ.toFinset.erase γ.last).Nonempty ↔ 2 ≤ γ.vertices.length := by
  have hcard : (γ.toFinset.erase γ.last).card = γ.vertices.length - 1 := by
    rw [Finset.card_erase_of_mem (SimplePath.mem_toFinset.mpr γ.last_mem),
      γ.card_toFinset_eq_length]
  rw [← Finset.card_pos, hcard]; omega

end SimplePathHelpers

section DerivedAlgebra
variable {S R : Type*} [Fintype S] [DecidableEq S]

/-- Unnormalized algebraic step weight `Q.pathEdgeProd γ.vertices * (-1) ^ (|S| - |γ|) *
Q.complPrincipalMinor γ.toFinset` of a simple path `γ`. -/
def derivedStepWeight [CommRing R] (Q : Matrix S S R) (γ : SimplePath S) : R :=
  Q.pathEdgeProd γ.vertices * ((-1 : R) ^ (Fintype.card S - γ.vertices.length) *
    Q.complPrincipalMinor γ.toFinset)

theorem derivedStepWeight_def [CommRing R] (Q : Matrix S S R) (γ : SimplePath S) :
    Q.derivedStepWeight γ = Q.pathEdgeProd γ.vertices *
      ((-1 : R) ^ (Fintype.card S - γ.vertices.length) * Q.complPrincipalMinor γ.toFinset) := rfl

/-- Qian--Qian--Qian derived simple-path invariant weight
`Q.departureSum γ.last * Q.derivedStepWeight γ`. -/
def derivedWeight [CommRing R] (Q : Matrix S S R) (γ : SimplePath S) : R :=
  Q.departureSum γ.last * Q.derivedStepWeight γ

theorem derivedWeight_def [CommRing R] (Q : Matrix S S R) (γ : SimplePath S) :
    Q.derivedWeight γ = Q.departureSum γ.last * Q.derivedStepWeight γ := rfl

omit [Fintype S] in
private def incomingToFun (γ' : SimplePath S)
    (p : {p : SimplePath S × S // p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ'}) :
    ({_u : Unit // (γ'.toFinset.erase γ'.last).Nonempty} ⊕
      {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧
        Disjoint c.toFinset (γ'.toFinset.erase γ'.last)}) :=
  let γ := p.val.1
  let x := p.val.2
  have hx_ne : x ≠ γ.last := p.property.1
  have heq : γ.loopEraseStep x = γ' := p.property.2
  have hx_last : x = γ'.last := by rw [← heq, SimplePath.last_loopEraseStep]
  if hx : x ∈ γ.vertices then
    have hlt := (SimplePath.idxOf_add_one_lt_iff_ne_last hx).mpr hx_ne
    let c : Cycle S := ((γ.vertices.drop (γ.vertices.idxOf x) : List S) : Cycle S)
    have hpop : γ.poppedCycle? x = some c := by
      rw [SimplePath.poppedCycle?_def, dite_eq_left ⟨hx, hlt⟩]
    have hc : c.IsSimpleCycle := SimplePath.isSimpleCycle_of_poppedCycle?_eq_some hpop
    have hzc : γ'.last ∈ c := by
      obtain ⟨tail, _, _, hc_eq⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
      rw [← hc_eq, ← hx_last, Cycle.mem_coe_iff]; exact List.mem_cons_self
    have hdisj : Disjoint c.toFinset (γ'.toFinset.erase γ'.last) := by
      obtain ⟨tail, _, happ, hc_eq⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
      rw [heq] at happ
      have hnd : (γ'.vertices ++ tail).Nodup := happ ▸ γ.nodup
      have hdisjL := (List.nodup_append.mp hnd).2.2
      rw [Finset.disjoint_left]; intro u hu huA
      rw [← hc_eq, Cycle.coe_toFinset, List.mem_toFinset] at hu
      have hu_ne : u ≠ γ'.last := (Finset.mem_erase.mp huA).1
      have hu_mem : u ∈ γ'.vertices := SimplePath.mem_toFinset.mp (Finset.mem_erase.mp huA).2
      rcases List.mem_cons.mp hu with rfl | hu_tail
      · exact hu_ne hx_last
      · exact hdisjL u hu_mem u hu_tail rfl
    Sum.inr ⟨c, hc, hzc, hdisj⟩
  else
    have happ : γ'.vertices = γ.vertices ++ [x] := by
      rw [← heq, SimplePath.loopEraseStep_of_notMem hx]
    have hA : (γ'.toFinset.erase γ'.last).Nonempty := (nonempty_erase_last_iff_two_le γ').mpr (by
      rw [happ, List.length_append, List.length_singleton]; have := γ.length_pos; omega)
    Sum.inl ⟨(), hA⟩

omit [Fintype S] in
private noncomputable def incomingInvFun (γ' : SimplePath S) :
    ({_u : Unit // (γ'.toFinset.erase γ'.last).Nonempty} ⊕
      {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧
        Disjoint c.toFinset (γ'.toFinset.erase γ'.last)}) →
    {p : SimplePath S × S // p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ'}
  | Sum.inl ⟨(), hA⟩ =>
    have hlen : 2 ≤ γ'.vertices.length := (nonempty_erase_last_iff_two_le γ').mp hA
    let l₀ := γ'.vertices.dropLast
    let γ₀ : SimplePath S :=
      ⟨l₀, dropLast_ne_nil_of_two_le hlen, γ'.nodup.sublist (List.dropLast_sublist _)⟩
    have happ : l₀ ++ [γ'.last] = γ'.vertices := List.dropLast_append_getLast γ'.nonempty
    have hnot : γ'.last ∉ l₀ := last_notMem_dropLast γ'
    ⟨(γ₀, γ'.last), fun h : γ'.last = γ₀.last ↦ hnot (h.symm ▸ γ₀.last_mem), by
      ext1; rw [SimplePath.loopEraseStep_of_notMem hnot]; exact happ⟩
  | Sum.inr ⟨c, hc, hzc, hdisj⟩ =>
    let tail := (simpleCycle_rotate_head hc hzc).choose
    have hspec := (simpleCycle_rotate_head hc hzc).choose_spec
    have htail : tail ≠ [] := hspec.1
    have hnd_c : (γ'.last :: tail).Nodup := hspec.2.1
    have hcoe : ((γ'.last :: tail : List S) : Cycle S) = c := hspec.2.2
    have hnd_app : (γ'.vertices ++ tail).Nodup := by
      refine List.nodup_append.mpr ⟨γ'.nodup, (List.nodup_cons.mp hnd_c).2, fun a ha b hb heq ↦ ?_⟩
      subst heq
      have ha_ne : a ≠ γ'.last := fun h ↦ (List.nodup_cons.mp hnd_c).1 (h ▸ hb)
      have haA : a ∈ γ'.toFinset.erase γ'.last :=
        Finset.mem_erase.mpr ⟨ha_ne, SimplePath.mem_toFinset.mpr ha⟩
      have haC : a ∈ c.toFinset := by
        rw [← hcoe, Cycle.coe_toFinset, List.mem_toFinset]; exact List.mem_cons_of_mem _ hb
      exact (Finset.disjoint_left.mp hdisj) haC haA
    let γ₀ : SimplePath S :=
      ⟨γ'.vertices ++ tail, List.append_ne_nil_of_left_ne_nil γ'.nonempty tail, hnd_app⟩
    have hne_last : γ'.last ≠ γ₀.last := fun heq ↦ by
      have hlast : γ₀.last = tail.getLast htail := by
        rw [SimplePath.last_def]; exact List.getLast_append_of_ne_nil _ htail
      have hmem : γ'.last ∈ tail := by rw [heq, hlast]; exact List.getLast_mem htail
      exact (List.nodup_cons.mp hnd_c).1 hmem
    have heq_step : γ₀.loopEraseStep γ'.last = γ' := by
      ext1; have hmem : γ'.last ∈ γ₀.vertices := List.mem_append_left _ γ'.last_mem
      rw [SimplePath.loopEraseStep_of_mem hmem]
      have hlen_lt : γ'.vertices.length - 1 < γ₀.vertices.length := by
        change γ'.vertices.length - 1 < (γ'.vertices ++ tail).length
        rw [List.length_append]; have := γ'.length_pos; omega
      have hget : γ₀.vertices[γ'.vertices.length - 1]'hlen_lt = γ'.last := by
        change (γ'.vertices ++ tail)[γ'.vertices.length - 1]'hlen_lt = γ'.last
        rw [List.getElem_append_left (Nat.sub_lt γ'.length_pos Nat.one_pos),
          ← List.getLast_eq_getElem γ'.nonempty]; rfl
      have hidx_eq : γ₀.vertices.idxOf γ'.last = γ'.vertices.length - 1 := by
        rw [← hget]; exact List.Nodup.idxOf_getElem γ₀.nodup (γ'.vertices.length - 1) hlen_lt
      change (γ'.vertices ++ tail).take (γ₀.vertices.idxOf γ'.last + 1) = γ'.vertices
      rw [hidx_eq, show γ'.vertices.length - 1 + 1 = γ'.vertices.length by
        have := γ'.length_pos; omega, List.take_left]
    ⟨(γ₀, γ'.last), hne_last, heq_step⟩

omit [Fintype S] in
private lemma incoming_left_inv (γ' : SimplePath S)
    (p : {p : SimplePath S × S // p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ'}) :
    incomingInvFun γ' (incomingToFun γ' p) = p := by
  rcases p with ⟨⟨γ, x⟩, hx_ne, heq⟩
  have hx_last : x = γ'.last := by rw [← heq, SimplePath.last_loopEraseStep]
  by_cases hx : x ∈ γ.vertices
  · have hlt := (SimplePath.idxOf_add_one_lt_iff_ne_last hx).mpr hx_ne
    let c : Cycle S := ((γ.vertices.drop (γ.vertices.idxOf x) : List S) : Cycle S)
    have hpop : γ.poppedCycle? x = some c := by
      rw [SimplePath.poppedCycle?_def, dite_eq_left ⟨hx, hlt⟩]
    obtain ⟨tail₁, _, happ₁, hc₁⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
    rw [heq] at happ₁
    have hc : c.IsSimpleCycle := SimplePath.isSimpleCycle_of_poppedCycle?_eq_some hpop
    have hzc : γ'.last ∈ c := by
      rw [← hc₁, ← hx_last, Cycle.mem_coe_iff]; exact List.mem_cons_self
    have htail_eq : (simpleCycle_rotate_head hc hzc).choose = tail₁ :=
      unique_head_list_of_cycle hc.nodup (simpleCycle_rotate_head hc hzc).choose_spec.2.2
        (by rwa [← hx_last])
    have hto : ∃ hdisj, incomingToFun γ' ⟨(γ, x), hx_ne, heq⟩ = Sum.inr ⟨c, hc, hzc, hdisj⟩ := by
      refine ⟨?_, ?_⟩
      · have hnd : (γ'.vertices ++ tail₁).Nodup := happ₁ ▸ γ.nodup
        have hdisjL := (List.nodup_append.mp hnd).2.2
        rw [Finset.disjoint_left]; intro u hu huA
        rw [← hc₁, Cycle.coe_toFinset, List.mem_toFinset] at hu
        have hu_ne : u ≠ γ'.last := (Finset.mem_erase.mp huA).1
        have hu_mem : u ∈ γ'.vertices := SimplePath.mem_toFinset.mp (Finset.mem_erase.mp huA).2
        rcases List.mem_cons.mp hu with rfl | hu_tail
        · exact hu_ne hx_last
        · exact hdisjL u hu_mem u hu_tail rfl
      · unfold incomingToFun; rw [dite_eq_left hx]
    rcases hto with ⟨hdisj, hto⟩
    rw [hto]
    exact Subtype.ext (Prod.ext (SimplePath.ext (by
      change γ'.vertices ++ (simpleCycle_rotate_head hc hzc).choose = γ.vertices
      rw [htail_eq, happ₁])) hx_last.symm)
  · have happ : γ'.vertices = γ.vertices ++ [x] := by
      rw [← heq, SimplePath.loopEraseStep_of_notMem hx]
    have hA : (γ'.toFinset.erase γ'.last).Nonempty := (nonempty_erase_last_iff_two_le γ').mpr (by
      rw [happ, List.length_append, List.length_singleton]; have := γ.length_pos; omega)
    have hto : incomingToFun γ' ⟨(γ, x), hx_ne, heq⟩ = Sum.inl ⟨(), hA⟩ := by
      unfold incomingToFun; rw [dite_eq_right hx]
    rw [hto]
    exact Subtype.ext (Prod.ext (SimplePath.ext (by
      change γ'.vertices.dropLast = γ.vertices; rw [happ, dropLast_append_singleton]))
      hx_last.symm)

omit [Fintype S] in
private lemma incoming_right_inv (γ' : SimplePath S)
    (s : {_u : Unit // (γ'.toFinset.erase γ'.last).Nonempty} ⊕
      {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧
        Disjoint c.toFinset (γ'.toFinset.erase γ'.last)}) :
    incomingToFun γ' (incomingInvFun γ' s) = s := by
  rcases s with ⟨⟨⟩, hA⟩ | ⟨c, hc, hzc, hdisj⟩
  · unfold incomingToFun incomingInvFun; rw [dite_eq_right (last_notMem_dropLast γ')]
  · let tail := (simpleCycle_rotate_head hc hzc).choose
    have hspec := (simpleCycle_rotate_head hc hzc).choose_spec
    have hmem : γ'.last ∈ γ'.vertices ++ tail := List.mem_append_left _ γ'.last_mem
    have hnd_app := (incomingInvFun γ' (Sum.inr ⟨c, hc, hzc, hdisj⟩)).val.1.nodup
    have hlen_lt : γ'.vertices.length - 1 < (γ'.vertices ++ tail).length := by
      rw [List.length_append]; have := γ'.length_pos; omega
    have hget : (γ'.vertices ++ tail)[γ'.vertices.length - 1]'hlen_lt = γ'.last := by
      rw [List.getElem_append_left (Nat.sub_lt γ'.length_pos Nat.one_pos),
        ← List.getLast_eq_getElem γ'.nonempty]; rfl
    have hidx_eq : (γ'.vertices ++ tail).idxOf γ'.last = γ'.vertices.length - 1 := by
      rw [← hget]; exact List.Nodup.idxOf_getElem hnd_app (γ'.vertices.length - 1) hlen_lt
    have happ0 : γ'.vertices.dropLast ++ [γ'.last] = γ'.vertices :=
      List.dropLast_append_getLast γ'.nonempty
    have hdrop : (γ'.vertices ++ tail).drop ((γ'.vertices ++ tail).idxOf γ'.last) =
        γ'.last :: tail := by
      rw [hidx_eq, List.drop_append_of_le_length (by omega)]
      have hdrop_γ : γ'.vertices.drop (γ'.vertices.length - 1) = [γ'.last] := by
        rw [← List.length_dropLast (xs := γ'.vertices), ← happ0, dropLast_append_singleton,
          List.drop_left]
      rw [hdrop_γ]; rfl
    have hcyc_eq :
        (((γ'.vertices ++ tail).drop ((γ'.vertices ++ tail).idxOf γ'.last) : List S) :
          Cycle S) = c := by
      rw [hdrop]; exact hspec.2.2
    unfold incomingToFun
    have hinv_v : (incomingInvFun γ' (Sum.inr ⟨c, hc, hzc, hdisj⟩)).val.1.vertices =
        γ'.vertices ++ tail := rfl
    have hinv_x : (incomingInvFun γ' (Sum.inr ⟨c, hc, hzc, hdisj⟩)).val.2 = γ'.last := rfl
    rw [dite_eq_left (by rwa [hinv_v, hinv_x])]
    dsimp only
    congr 1; apply Subtype.ext
    simpa [hinv_v, hinv_x] using hcyc_eq

omit [Fintype S] in
private noncomputable def incomingEquiv (γ' : SimplePath S) :
    {p : SimplePath S × S // p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ'} ≃
      ({_u : Unit // (γ'.toFinset.erase γ'.last).Nonempty} ⊕
        {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧
          Disjoint c.toFinset (γ'.toFinset.erase γ'.last)}) :=
  ⟨incomingToFun γ', incomingInvFun γ', incoming_left_inv γ', incoming_right_inv γ'⟩

/-- **Qian--Qian--Qian Derived-Path Global Balance**: for any zero-row-sum matrix `Q` over a
commutative ring `R` and any simple path `γ' : SimplePath S`, `Q.derivedWeight γ'` equals the
total incoming step flux into `γ'`. -/
theorem derivedWeight_balance [CommRing R] {Q : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, Q i j = 0) (γ' : SimplePath S) :
    Q.derivedWeight γ' =
      ∑ p : SimplePath S × S,
        if p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ' then
          Q.derivedStepWeight p.1 * Q p.1.last p.2
        else 0 := by
  classical
  let A := γ'.toFinset.erase γ'.last
  have hzA : γ'.last ∉ A := Finset.notMem_erase _ _
  have hins : insert γ'.last A = γ'.toFinset :=
    Finset.insert_erase (SimplePath.mem_toFinset.mpr γ'.last_mem)
  have hbal := congrArg (Q.pathEdgeProd γ'.vertices * ·)
    (departureSum_mul_complPrincipalMinor_insert hrow A hzA)
  rw [hins, γ'.card_toFinset_eq_length] at hbal
  have hLHS : Q.pathEdgeProd γ'.vertices * (Q.departureSum γ'.last *
      ((-1 : R) ^ (Fintype.card S - γ'.vertices.length) * Q.complPrincipalMinor γ'.toFinset)) =
      Q.derivedWeight γ' := by
    rw [derivedWeight_def, derivedStepWeight_def]; ring
  rw [hLHS, mul_add] at hbal
  let instFC : Fintype {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧ Disjoint c.toFinset A} :=
    Fintype.ofEquiv
      {c : {c : Cycle S // c.IsSimpleCycle} // γ'.last ∈ c.val ∧ Disjoint c.val.toFinset A}
      ⟨fun c ↦ ⟨c.val.val, c.val.property, c.property.1, c.property.2⟩, fun c ↦ ⟨⟨c.val,
          c.property.1⟩, c.property.2.1, c.property.2.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_c : Q.pathEdgeProd γ'.vertices *
      (∑ c : {c : Cycle S // c.IsSimpleCycle},
        if γ'.last ∈ c.val ∧ Disjoint c.val.toFinset A then
          Q.cycleEdgeProd c.val * ((-1 : R) ^ (Fintype.card S - (c.val.toFinset ∪ A).card) *
            Q.complPrincipalMinor (c.val.toFinset ∪ A))
        else 0) =
      ∑ c : {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧ Disjoint c.toFinset A},
        Q.pathEdgeProd γ'.vertices * (Q.cycleEdgeProd c.val *
          ((-1 : R) ^ (Fintype.card S - (c.val.toFinset ∪ A).card) *
            Q.complPrincipalMinor (c.val.toFinset ∪ A))) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun c hc ↦ ⟨c.val, c.property, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun x :
        {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧ Disjoint c.toFinset A} ↦ x.val) heq))
      (fun c _ ↦ ⟨⟨c.val, c.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.2⟩,
          rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_c] at hbal
  have h1 : (Q.pathEdgeProd γ'.vertices *
        if _ : A.Nonempty then (-1 : R) ^ (Fintype.card S - A.card) * Q.complPrincipalMinor A
        else 0) =
      ∑ _u : {_u : Unit // A.Nonempty},
        Q.pathEdgeProd γ'.vertices *
          ((-1 : R) ^ (Fintype.card S - A.card) * Q.complPrincipalMinor A) := by
    by_cases hA : A.Nonempty
    · have : Unique {_u : Unit // A.Nonempty} := ⟨⟨⟨(), hA⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩
      rw [dite_eq_left hA, Fintype.sum_unique]
    · have : IsEmpty {_u : Unit // A.Nonempty} := ⟨fun u ↦ hA u.property⟩
      simp [hA]
  rw [h1] at hbal
  let fInl : {_u : Unit // A.Nonempty} → R := fun _ ↦
    Q.pathEdgeProd γ'.vertices * ((-1 : R) ^ (Fintype.card S - A.card) * Q.complPrincipalMinor A)
  let fInr : {c : Cycle S // c.IsSimpleCycle ∧ γ'.last ∈ c ∧ Disjoint c.toFinset A} → R := fun c ↦
    Q.pathEdgeProd γ'.vertices * (Q.cycleEdgeProd c.val *
      ((-1 : R) ^ (Fintype.card S - (c.val.toFinset ∪ A).card) *
        Q.complPrincipalMinor (c.val.toFinset ∪ A)))
  have hsum_elim : (∑ _u, fInl _u) + (∑ c, fInr c) = ∑ s, Sum.elim fInl fInr s :=
    (Fintype.sum_sum_type (Sum.elim fInl fInr)).symm
  have hRHS_eq : ∑ s, Sum.elim fInl fInr s =
      ∑ p : {p : SimplePath S × S // p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ'},
        Q.derivedStepWeight p.val.1 * Q p.val.1.last p.val.2 := by
    refine (Fintype.sum_equiv (incomingEquiv γ') _ (Sum.elim fInl fInr) ?_).symm
    rintro ⟨⟨γ, x⟩, hx_ne, heq⟩
    have hx_last : x = γ'.last := by rw [← heq, SimplePath.last_loopEraseStep]
    by_cases hx : x ∈ γ.vertices
    · have hlt := (SimplePath.idxOf_add_one_lt_iff_ne_last hx).mpr hx_ne
      let c : Cycle S := ((γ.vertices.drop (γ.vertices.idxOf x) : List S) : Cycle S)
      have hpop : γ.poppedCycle? x = some c := by
        rw [SimplePath.poppedCycle?_def, dite_eq_left ⟨hx, hlt⟩]
      obtain ⟨tail, htail, happ, hc_eq⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
      rw [heq] at happ
      have hto_eq : (incomingEquiv γ' ⟨(γ, x), hx_ne, heq⟩) =
          Sum.inr ⟨c, SimplePath.isSimpleCycle_of_poppedCycle?_eq_some hpop, by
            rw [← hc_eq, ← hx_last, Cycle.mem_coe_iff]; exact List.mem_cons_self, by
            have hnd : (γ'.vertices ++ tail).Nodup := happ ▸ γ.nodup
            have hdisjL := (List.nodup_append.mp hnd).2.2
            rw [Finset.disjoint_left]; intro u hu huA
            rw [← hc_eq, Cycle.coe_toFinset, List.mem_toFinset] at hu
            have hu_ne : u ≠ γ'.last := (Finset.mem_erase.mp huA).1
            have hu_mem : u ∈ γ'.vertices := SimplePath.mem_toFinset.mp (Finset.mem_erase.mp huA).2
            rcases List.mem_cons.mp hu with rfl | hu_tail
            · exact hu_ne hx_last
            · exact hdisjL u hu_mem u hu_tail rfl⟩ := by
        change incomingToFun γ' ⟨(γ, x), hx_ne, heq⟩ = _
        unfold incomingToFun; rw [dite_eq_left hx]
      rw [hto_eq]; dsimp only [Sum.elim, fInr]
      have hlast_γ : γ.last = tail.getLast htail := by
        rw [SimplePath.last_def]
        have hne_app : γ'.vertices ++ tail ≠ [] := List.append_ne_nil_of_right_ne_nil _ htail
        have hget : γ.vertices.getLast γ.nonempty = (γ'.vertices ++ tail).getLast hne_app := by
          congr 1
        exact hget.trans (List.getLast_append_of_ne_nil _ htail)
      have hlast_cyc : (x :: tail).getLast (List.cons_ne_nil x tail) = tail.getLast htail :=
        List.getLast_cons htail
      have hprod : Q.pathEdgeProd γ.vertices * Q γ.last x =
          Q.pathEdgeProd γ'.vertices * Q.cycleEdgeProd c := by
        rw [← hc_eq, Q.pathEdgeProd_cycle_eq x tail, happ,
          Q.pathEdgeProd_append γ'.vertices tail γ'.nonempty htail, hlast_γ, hlast_cyc]
        cases tail with
        | nil => exact absurd rfl htail
        | cons t₀ ts =>
          have hγ_last : γ'.vertices.getLast γ'.nonempty = x := hx_last.symm
          simp only [List.head_cons, hγ_last, pathEdgeProd_cons_cons]; ring
      have htoFinset : γ.toFinset = c.toFinset ∪ A := by
        have hγ : γ.toFinset = γ'.toFinset ∪ tail.toFinset := by
          ext u; simp [SimplePath.mem_toFinset, happ]
        have hc_set : c.toFinset = insert x tail.toFinset := by
          rw [← hc_eq, Cycle.coe_toFinset, List.toFinset_cons]
        rw [hγ, ← hins, hc_set, hx_last]; ext u; simp [or_left_comm, or_comm]
      rw [derivedStepWeight_def, htoFinset,
        γ.card_toFinset_eq_length.symm.trans (congrArg Finset.card htoFinset)]
      calc _ = (Q.pathEdgeProd γ.vertices * Q γ.last x) *
              ((-1 : R) ^ (Fintype.card S - (c.toFinset ∪ A).card) *
                Q.complPrincipalMinor (c.toFinset ∪ A)) := by ring
        _ = (Q.pathEdgeProd γ'.vertices * Q.cycleEdgeProd c) *
              ((-1 : R) ^ (Fintype.card S - (c.toFinset ∪ A).card) *
                Q.complPrincipalMinor (c.toFinset ∪ A)) := by rw [hprod]
        _ = _ := by ring
    · have happ : γ'.vertices = γ.vertices ++ [x] := by
        rw [← heq, SimplePath.loopEraseStep_of_notMem hx]
      have hA : A.Nonempty := (nonempty_erase_last_iff_two_le γ').mpr (by
        rw [happ, List.length_append, List.length_singleton]; have := γ.length_pos; omega)
      have hto_eq : incomingEquiv γ' ⟨(γ, x), hx_ne, heq⟩ = Sum.inl ⟨(), hA⟩ := by
        change incomingToFun γ' ⟨(γ, x), hx_ne, heq⟩ = _
        unfold incomingToFun; rw [dite_eq_right hx]
      rw [hto_eq]; dsimp only [Sum.elim, fInl]
      have htoFinset : γ.toFinset = A := by
        have h1 : γ'.toFinset = insert x γ.toFinset := by
          ext u; simp [SimplePath.mem_toFinset, happ, or_comm]
        rw [show A = γ'.toFinset.erase γ'.last from rfl, ← hx_last, h1,
          Finset.erase_insert (by simpa [SimplePath.mem_toFinset] using hx)]
      rw [derivedStepWeight_def, htoFinset,
        γ.card_toFinset_eq_length.symm.trans (congrArg Finset.card htoFinset),
        happ, Q.pathEdgeProd_append_singleton γ.vertices x γ.nonempty, hx_last,
        SimplePath.last_def]; ring
  rw [hbal, hsum_elim, hRHS_eq, ← Finset.sum_filter]
  exact (Finset.sum_subtype (p := fun p : SimplePath S × S ↦
      p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ') _ (fun _ ↦ by simp)
    (fun p ↦ Q.derivedStepWeight p.1 * Q p.1.last p.2)).symm

private noncomputable def poppedCycleEquivMem (z₀ : S) {c : Cycle S} (hc : c.IsSimpleCycle)
    (hz : z₀ ∈ c.toFinset) :
    {p : SimplePath S × S // p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c} ≃ Unit := by
  have hzc : z₀ ∈ c := Cycle.mem_toFinset.mp hz
  let tail := (simpleCycle_rotate_head hc hzc).choose
  have hspec := (simpleCycle_rotate_head hc hzc).choose_spec
  let γ₀ : SimplePath S := ⟨z₀ :: tail, List.cons_ne_nil _ _, hspec.2.1⟩
  have hpop₀ : γ₀.poppedCycle? z₀ = some c :=
    SimplePath.poppedCycle?_eq_some_iff_append.mpr ⟨tail, hspec.1, by
      have hstep : γ₀.loopEraseStep z₀ = SimplePath.singleton z₀ := γ₀.loopEraseStep_head
      rw [hstep]; rfl, hspec.2.2⟩
  refine Equiv.mk (fun _ ↦ ()) (fun _ ↦ ⟨(γ₀, z₀), rfl, hpop₀⟩) ?_ (fun _ ↦ rfl)
  rintro ⟨⟨γ, x⟩, hhead, hpop⟩
  obtain ⟨t₁, _, happ₁, hc₁⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
  have hx_eq : x = z₀ := by
    by_contra hxne
    have hz_mem : z₀ ∈ (γ.loopEraseStep x).vertices := by
      rw [← hhead, ← γ.head_loopEraseStep x]; exact (γ.loopEraseStep x).head_mem
    have hz_c : z₀ ∈ x :: t₁ := by rwa [← List.mem_toFinset, ← Cycle.coe_toFinset, hc₁]
    rcases List.mem_cons.mp hz_c with hzx | hzt₁
    · exact hxne hzx.symm
    · exact (List.nodup_append.mp (happ₁ ▸ γ.nodup)).2.2 _ hz_mem _ hzt₁ rfl
  subst hx_eq
  have hstep : γ.loopEraseStep x = SimplePath.singleton x := by
    rw [← hhead]; exact γ.loopEraseStep_head
  rw [hstep, SimplePath.vertices_singleton] at happ₁
  have ht_eq : tail = t₁ := unique_head_list_of_cycle hc.nodup hspec.2.2 hc₁
  exact Subtype.ext (Prod.ext (SimplePath.ext (by
    change x :: tail = γ.vertices; rw [ht_eq, happ₁]; rfl)) rfl)

private def poppedCycleNotMemToFun (z₀ : S) {c : Cycle S} (hz : z₀ ∉ c.toFinset)
    (p : {p : SimplePath S × S // p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c}) :
    {q : SimplePath S // q.head = z₀ ∧ Disjoint q.toFinset c.toFinset} × c.toFinset :=
  let γ := p.val.1
  let x := p.val.2
  have hhead : γ.head = z₀ := p.property.1
  have hpop : γ.poppedCycle? x = some c := p.property.2
  have hxC : x ∈ c.toFinset := by
    obtain ⟨tail, _, _, hc_eq⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
    rw [← hc_eq, Cycle.coe_toFinset, List.mem_toFinset]; exact List.mem_cons_self
  let pref := γ.loopEraseStep x
  have hlen_pref : 2 ≤ pref.vertices.length :=
    two_le_length_of_head_ne_last fun h ↦ by
      rw [SimplePath.head_loopEraseStep, SimplePath.last_loopEraseStep, hhead] at h
      exact hz (h ▸ hxC)
  let q : SimplePath S :=
    ⟨pref.vertices.dropLast, dropLast_ne_nil_of_two_le hlen_pref,
      pref.nodup.sublist (List.dropLast_sublist _)⟩
  have hpref_last : pref.vertices.getLast pref.nonempty = x := SimplePath.last_loopEraseStep γ x
  have hq_head : q.head = z₀ := by
    have happ_p : q.vertices ++ [x] = pref.vertices := by
      rw [← hpref_last]; exact List.dropLast_append_getLast pref.nonempty
    rw [← hhead, ← γ.head_loopEraseStep x]
    change q.vertices.head q.nonempty = pref.vertices.head pref.nonempty
    have h1 : (q.vertices ++ [x]).head (List.append_ne_nil_of_left_ne_nil q.nonempty [x]) =
        q.vertices.head q.nonempty := List.head_append_of_ne_nil q.nonempty
    exact h1.symm.trans (by congr 1)
  have hq_disj : Disjoint q.toFinset c.toFinset := by
    obtain ⟨tail, _, happ, hc_eq⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
    have happ_all : γ.vertices = q.vertices ++ (x :: tail) := by
      have happ_p : q.vertices ++ [x] = pref.vertices := by
        rw [← hpref_last]; exact List.dropLast_append_getLast pref.nonempty
      rw [happ, ← happ_p, List.append_assoc]; rfl
    have hnd : (q.vertices ++ (x :: tail)).Nodup := happ_all ▸ γ.nodup
    rw [Finset.disjoint_left]; intro u hu huC
    rw [← hc_eq, Cycle.coe_toFinset, List.mem_toFinset] at huC
    exact (List.nodup_append.mp hnd).2.2 u (SimplePath.mem_toFinset.mp hu) u huC rfl
  (⟨q, hq_head, hq_disj⟩, ⟨x, hxC⟩)

private noncomputable def poppedCycleNotMemInvFun (z₀ : S) {c : Cycle S} (hc : c.IsSimpleCycle)
    (qx : {q : SimplePath S // q.head = z₀ ∧ Disjoint q.toFinset c.toFinset} × c.toFinset) :
    {p : SimplePath S × S // p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c} :=
  let q := qx.1.val
  have hq_head : q.head = z₀ := qx.1.property.1
  have hq_disj : Disjoint q.toFinset c.toFinset := qx.1.property.2
  let x := qx.2.val
  have hxC : x ∈ c.toFinset := qx.2.property
  have hxc : x ∈ c := Cycle.mem_toFinset.mp hxC
  let tail := (simpleCycle_rotate_head hc hxc).choose
  have hspec := (simpleCycle_rotate_head hc hxc).choose_spec
  have hnd_all : (q.vertices ++ x :: tail).Nodup := by
    refine List.nodup_append.mpr ⟨q.nodup, hspec.2.1, fun a ha b hb heq ↦ ?_⟩
    subst heq
    have haC : a ∈ c.toFinset := by
      rw [← hspec.2.2, Cycle.coe_toFinset, List.mem_toFinset]; exact hb
    exact (Finset.disjoint_left.mp hq_disj) (SimplePath.mem_toFinset.mpr ha) haC
  let γ : SimplePath S :=
    ⟨q.vertices ++ x :: tail, List.append_ne_nil_of_left_ne_nil q.nonempty (x :: tail), hnd_all⟩
  have hγ_head : γ.head = z₀ := by
    rw [SimplePath.head_def, ← hq_head, SimplePath.head_def]
    exact List.head_append_of_ne_nil q.nonempty
  have hstep : (γ.loopEraseStep x).vertices = q.vertices ++ [x] := by
    have hx_mem : x ∈ γ.vertices := List.mem_append_right _ List.mem_cons_self
    rw [SimplePath.loopEraseStep_of_mem hx_mem]
    have hlen_lt : q.vertices.length < γ.vertices.length := by
      change q.vertices.length < (q.vertices ++ x :: tail).length
      rw [List.length_append, List.length_cons]; omega
    have hget : γ.vertices[q.vertices.length]'hlen_lt = x := by
      change (q.vertices ++ x :: tail)[q.vertices.length]'hlen_lt = x
      rw [List.getElem_append_right le_rfl]; simp
    have hidx : γ.vertices.idxOf x = q.vertices.length := by
      rw [← hget]; exact List.Nodup.idxOf_getElem γ.nodup q.vertices.length hlen_lt
    change (q.vertices ++ x :: tail).take (γ.vertices.idxOf x + 1) = q.vertices ++ [x]
    rw [hidx, show q.vertices ++ x :: tail = (q.vertices ++ [x]) ++ tail by simp,
      ← List.length_singleton (a := x), ← List.length_append, List.take_left]
  have hpop : γ.poppedCycle? x = some c :=
    SimplePath.poppedCycle?_eq_some_iff_append.mpr
      ⟨tail, hspec.1, by rw [hstep]; simp [γ], hspec.2.2⟩
  ⟨(γ, x), hγ_head, hpop⟩

private noncomputable def poppedCycleEquivNotMem (z₀ : S) {c : Cycle S} (hc : c.IsSimpleCycle)
    (hz : z₀ ∉ c.toFinset) :
    {p : SimplePath S × S // p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c} ≃
      {q : SimplePath S // q.head = z₀ ∧ Disjoint q.toFinset c.toFinset} × c.toFinset where
  toFun := poppedCycleNotMemToFun z₀ hz
  invFun := poppedCycleNotMemInvFun z₀ hc
  left_inv := by
    rintro ⟨⟨γ, x⟩, hhead, hpop⟩
    obtain ⟨tail₁, _, happ₁, hc₁⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
    have hxC : x ∈ c.toFinset := by
      rw [← hc₁, Cycle.coe_toFinset, List.mem_toFinset]; exact List.mem_cons_self
    have hspec := (simpleCycle_rotate_head hc (Cycle.mem_toFinset.mp hxC)).choose_spec
    have ht_eq : (simpleCycle_rotate_head hc (Cycle.mem_toFinset.mp hxC)).choose = tail₁ :=
      unique_head_list_of_cycle hc.nodup hspec.2.2 hc₁
    refine Subtype.ext (Prod.ext (SimplePath.ext ?_) rfl)
    change (γ.loopEraseStep x).vertices.dropLast ++
        x :: (simpleCycle_rotate_head hc (Cycle.mem_toFinset.mp hxC)).choose = γ.vertices
    have hlast : (γ.loopEraseStep x).vertices.getLast (γ.loopEraseStep x).nonempty = x :=
      SimplePath.last_loopEraseStep γ x
    have happ_p : (γ.loopEraseStep x).vertices.dropLast ++ [x] = (γ.loopEraseStep x).vertices := by
      simpa [hlast] using List.dropLast_append_getLast (γ.loopEraseStep x).nonempty
    rw [ht_eq, happ₁, show (γ.loopEraseStep x).vertices.dropLast ++ x :: tail₁ =
        ((γ.loopEraseStep x).vertices.dropLast ++ [x]) ++ tail₁ by simp, happ_p]
  right_inv := by
    rintro ⟨⟨q, hq_head, hq_disj⟩, ⟨x, hxC⟩⟩
    refine Prod.ext (Subtype.ext (SimplePath.ext ?_)) rfl
    have hxc : x ∈ c := Cycle.mem_toFinset.mp hxC
    let tail := (simpleCycle_rotate_head hc hxc).choose
    have hnd_all := (poppedCycleNotMemInvFun z₀ hc (⟨q, hq_head, hq_disj⟩, ⟨x, hxC⟩)).val.1.nodup
    let γ : SimplePath S :=
      ⟨q.vertices ++ x :: tail, List.append_ne_nil_of_left_ne_nil q.nonempty (x :: tail), hnd_all⟩
    have hx_mem : x ∈ γ.vertices := List.mem_append_right _ List.mem_cons_self
    have hlen_lt : q.vertices.length < γ.vertices.length := by
      change q.vertices.length < (q.vertices ++ x :: tail).length
      rw [List.length_append, List.length_cons]; omega
    have hget : γ.vertices[q.vertices.length]'hlen_lt = x := by
      change (q.vertices ++ x :: tail)[q.vertices.length]'hlen_lt = x
      rw [List.getElem_append_right le_rfl]; simp
    have hidx : γ.vertices.idxOf x = q.vertices.length := by
      rw [← hget]; exact List.Nodup.idxOf_getElem γ.nodup q.vertices.length hlen_lt
    have hstep : (γ.loopEraseStep x).vertices = q.vertices ++ [x] := by
      rw [SimplePath.loopEraseStep_of_mem hx_mem]
      change (q.vertices ++ x :: tail).take (γ.vertices.idxOf x + 1) = q.vertices ++ [x]
      rw [hidx, show q.vertices ++ x :: tail = (q.vertices ++ [x]) ++ tail by simp,
        ← List.length_singleton (a := x), ← List.length_append, List.take_left]
    change (γ.loopEraseStep x).vertices.dropLast = q.vertices
    rw [hstep, dropLast_append_singleton]

/-- **Cycle-Popping Weight Identity**: for any zero-row-sum matrix `Q` over a commutative ring `R`,
fixed initial vertex `z₀ : S`, and simple directed cycle `c`, summing
`Q.derivedStepWeight γ * Q γ.last x` over all transitions `(γ, x)` starting at `z₀` that pop `c`
equals `Q.cycleEdgeProd c * (-1) ^ (|S| - |c|) * Q.complPrincipalMinor c.toFinset`. -/
theorem sum_poppedCycle_derivedStepWeight [CommRing R] {Q : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, Q i j = 0) (z₀ : S) {c : Cycle S} (hc : c.IsSimpleCycle) :
    ∑ p : SimplePath S × S,
        (if p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c then
          Q.derivedStepWeight p.1 * Q p.1.last p.2
        else 0) =
      Q.cycleEdgeProd c * ((-1 : R) ^ (Fintype.card S - c.toFinset.card) *
        Q.complPrincipalMinor c.toFinset) := by
  classical
  rw [← Finset.sum_filter]
  have hsub : (∑ a ∈ Finset.univ.filter (fun p : SimplePath S × S ↦
        p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c),
        Q.derivedStepWeight a.1 * Q a.1.last a.2) =
      ∑ p : {p : SimplePath S × S // p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c},
        Q.derivedStepWeight p.val.1 * Q p.val.1.last p.val.2 := by
    refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  by_cases hz : z₀ ∈ c.toFinset
  · refine (Fintype.sum_equiv (poppedCycleEquivMem z₀ hc hz) _ (fun _ : Unit ↦
      Q.cycleEdgeProd c * ((-1 : R) ^ (Fintype.card S - c.toFinset.card) *
        Q.complPrincipalMinor c.toFinset)) ?_).trans (Fintype.sum_unique _)
    rintro ⟨⟨γ, x⟩, hhead, hpop⟩
    obtain ⟨tail, _, happ, hc_eq⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
    have hx_eq : x = z₀ := by
      by_contra hxne
      have hz_mem : z₀ ∈ (γ.loopEraseStep x).vertices := by
        rw [← hhead, ← γ.head_loopEraseStep x]; exact (γ.loopEraseStep x).head_mem
      have hz_c : z₀ ∈ x :: tail := by rwa [← List.mem_toFinset, ← Cycle.coe_toFinset, hc_eq]
      rcases List.mem_cons.mp hz_c with hzx | hzt
      · exact hxne hzx.symm
      · exact (List.nodup_append.mp (happ ▸ γ.nodup)).2.2 _ hz_mem _ hzt rfl
    subst hx_eq
    have hstep : γ.loopEraseStep x = SimplePath.singleton x := by
      rw [← hhead]; exact γ.loopEraseStep_head
    have hγ_vert : γ.vertices = x :: tail := by simpa [hstep] using happ
    have hγ_last : γ.last = (x :: tail).getLast (List.cons_ne_nil x tail) := by
      rw [SimplePath.last_def]; congr 1
    have hγ_set : γ.toFinset = c.toFinset := by
      rw [← hc_eq, Cycle.coe_toFinset, SimplePath.toFinset_def, hγ_vert]
    rw [derivedStepWeight_def, hγ_set,
      γ.card_toFinset_eq_length.symm.trans (congrArg Finset.card hγ_set)]
    calc _ = (Q.pathEdgeProd (x :: tail) * Q ((x :: tail).getLast (List.cons_ne_nil x tail)) x) *
            ((-1 : R) ^ (Fintype.card S - c.toFinset.card) * Q.complPrincipalMinor c.toFinset) := by
          rw [hγ_vert, hγ_last]; ring
      _ = Q.cycleEdgeProd c * ((-1 : R) ^ (Fintype.card S - c.toFinset.card) *
            Q.complPrincipalMinor c.toFinset) := by rw [← Q.pathEdgeProd_cycle_eq x tail, hc_eq]
  · have hsum := Fintype.sum_equiv (poppedCycleEquivNotMem z₀ hc hz)
      (fun p : {p : SimplePath S × S // p.1.head = z₀ ∧ p.1.poppedCycle? p.2 = some c} ↦
        Q.derivedStepWeight p.val.1 * Q p.val.1.last p.val.2)
      (fun qx : {q : SimplePath S // q.head = z₀ ∧ Disjoint q.toFinset c.toFinset} × c.toFinset ↦
        Q.cycleEdgeProd c * ((Q.pathEdgeProd qx.1.val.vertices * Q qx.1.val.last qx.2.val) *
          ((-1 : R) ^ (Fintype.card S - (c.toFinset ∪ qx.1.val.toFinset).card) *
            Q.complPrincipalMinor (c.toFinset ∪ qx.1.val.toFinset))))
      (fun ⟨⟨γ, x⟩, hhead, hpop⟩ ↦ by
        obtain ⟨tail, _, happ, hc_eq⟩ := SimplePath.poppedCycle?_eq_some_iff_append.mp hpop
        let pref := γ.loopEraseStep x
        let q := (poppedCycleEquivNotMem z₀ hc hz ⟨(γ, x), hhead, hpop⟩).1.val
        have hq_vert : q.vertices = pref.vertices.dropLast := rfl
        have hx_val : (poppedCycleEquivNotMem z₀ hc hz ⟨(γ, x), hhead, hpop⟩).2.val = x := rfl
        have hpref_last : pref.vertices.getLast pref.nonempty = x :=
          SimplePath.last_loopEraseStep γ x
        have happ_p : q.vertices ++ [x] = pref.vertices := by
          rw [hq_vert, ← hpref_last]; exact List.dropLast_append_getLast pref.nonempty
        have happ_all : γ.vertices = q.vertices ++ x :: tail := by
          rw [happ, ← happ_p, List.append_assoc]; rfl
        have hγ_last : γ.last = (x :: tail).getLast (List.cons_ne_nil x tail) := by
          rw [SimplePath.last_def]
          have hne_app : q.vertices ++ x :: tail ≠ [] :=
            List.append_ne_nil_of_left_ne_nil q.nonempty (x :: tail)
          have hget :
              γ.vertices.getLast γ.nonempty = (q.vertices ++ x :: tail).getLast hne_app := by
            congr 1
          exact hget.trans (List.getLast_append_of_ne_nil _ (List.cons_ne_nil x tail))
        have hprod : Q.pathEdgeProd γ.vertices * Q γ.last x =
            Q.cycleEdgeProd c * (Q.pathEdgeProd q.vertices * Q q.last x) := by
          rw [happ_all, hγ_last, Q.pathEdgeProd_append_cons q.vertices x tail q.nonempty,
            ← hc_eq, Q.pathEdgeProd_cycle_eq x tail, SimplePath.last_def]; ring
        have hγ_set : γ.toFinset = c.toFinset ∪ q.toFinset := by
          have h1 : γ.toFinset = q.toFinset ∪ (x :: tail).toFinset := by
            ext u; simp [SimplePath.mem_toFinset, happ_all, or_left_comm]
          have hc_set : c.toFinset = (x :: tail).toFinset := by
            rw [← hc_eq, Cycle.coe_toFinset]
          rw [h1, hc_set, Finset.union_comm]
        rw [derivedStepWeight_def, hx_val, hγ_set,
          γ.card_toFinset_eq_length.symm.trans (congrArg Finset.card hγ_set)]
        calc _ = (Q.pathEdgeProd γ.vertices * Q γ.last x) *
                ((-1 : R) ^ (Fintype.card S - (c.toFinset ∪ q.toFinset).card) *
                  Q.complPrincipalMinor (c.toFinset ∪ q.toFinset)) := by ring
          _ = Q.cycleEdgeProd c * (Q.pathEdgeProd q.vertices * Q q.last x) *
                ((-1 : R) ^ (Fintype.card S - (c.toFinset ∪ q.toFinset).card) *
                  Q.complPrincipalMinor (c.toFinset ∪ q.toFinset)) := by rw [hprod]
          _ = _ := by ring)
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [sum_simplePathPrefix_mul_complPrincipalMinor hrow hc.nonempty_toFinset hz]

/-- Total derived-path weight over all simple paths starting at `z₀` equals
`(-1) ^ (|S| - 1) * ∑ j : S, Q.departureSum j * Q.complPrincipalMinor {j}` (and in particular is
independent of `z₀`). -/
theorem sum_head_derivedWeight_eq [CommRing R] {Q : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, Q i j = 0) (z₀ : S) :
    ∑ γ : SimplePath S, (if γ.head = z₀ then Q.derivedWeight γ else 0) =
      ∑ j : S, Q.departureSum j *
        ((-1 : R) ^ (Fintype.card S - 1) * Q.complPrincipalMinor {j}) := by
  classical
  have hpart : ∀ j : S,
      (∑ γ : SimplePath S, if γ.head = z₀ ∧ γ.last = j then Q.derivedStepWeight γ else 0) =
        (-1 : R) ^ (Fintype.card S - 1) * Q.complPrincipalMinor {j} := fun j ↦ by
    by_cases hj : z₀ = j
    · subst hj
      rw [Finset.sum_eq_single (SimplePath.singleton z₀)]
      · simp [derivedStepWeight_def]
      · intro γ _ hne; refine ite_eq_right fun ⟨hh, hl⟩ ↦ hne ?_
        ext1
        rcases hlv : γ.vertices with - | ⟨a, t⟩
        · exact absurd hlv γ.nonempty
        · have ha : a = z₀ := by simpa [SimplePath.head_def, hlv] using hh
          subst ha
          cases t with
          | nil => rfl
          | cons b u =>
            have hlast : (a :: b :: u).getLast (List.cons_ne_nil a _) = a := by
              simpa [SimplePath.last_def, hlv] using hl
            have hmem : a ∈ b :: u := by
              rw [← hlast]; exact List.getLast_mem (List.cons_ne_nil b u)
            exact absurd hmem (List.nodup_cons.mp (hlv ▸ γ.nodup)).1
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz_not : z₀ ∉ ({j} : Finset S) := by simpa using hj
      have hpref := sum_simplePathPrefix_mul_complPrincipalMinor (Q := Q) hrow
        (Finset.singleton_nonempty j) hz_not
      rw [Finset.card_singleton] at hpref
      rw [← hpref, ← Finset.sum_filter]
      have huniq_y : ∀ p : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset {j}},
          (∑ y : ({j} : Finset S), (Q.pathEdgeProd p.val.vertices * Q p.val.last y.val) *
            ((-1 : R) ^ (Fintype.card S - ({j} ∪ p.val.toFinset).card) *
              Q.complPrincipalMinor ({j} ∪ p.val.toFinset))) =
          (Q.pathEdgeProd p.val.vertices * Q p.val.last j) *
            ((-1 : R) ^ (Fintype.card S - (insert j p.val.toFinset).card) *
              Q.complPrincipalMinor (insert j p.val.toFinset)) := fun p ↦ by
        have : Unique ({j} : Finset S) :=
          ⟨⟨⟨j, Finset.mem_singleton_self j⟩⟩, fun y ↦ Subtype.ext
              (Finset.mem_singleton.mp y.property)⟩
        rw [Fintype.sum_unique]; simp only [Finset.singleton_union]
        have hd : (default : ({j} : Finset S)).val = j :=
          Finset.mem_singleton.mp (default : ({j} : Finset S)).property
        rw [hd]
      simp_rw [huniq_y]
      refine Finset.sum_bij
        (fun γ hγ ↦ ⟨⟨γ.vertices.dropLast,
          dropLast_ne_nil_of_two_le (two_le_length_of_head_ne_last (by
            have ⟨hh, hl⟩ := (Finset.mem_filter.mp hγ).2; rw [hh, hl]; exact hj)),
          γ.nodup.sublist (List.dropLast_sublist _)⟩, by
          have ⟨hh, hl⟩ := (Finset.mem_filter.mp hγ).2
          have hne_dl : γ.vertices.dropLast ≠ [] :=
            dropLast_ne_nil_of_two_le (two_le_length_of_head_ne_last (by rw [hh, hl]; exact hj))
          have happ : γ.vertices.dropLast ++ [j] = γ.vertices := by
            rw [← hl]; exact List.dropLast_append_getLast γ.nonempty
          refine ⟨?_, ?_⟩
          · change γ.vertices.dropLast.head hne_dl = z₀
            rw [← hh, SimplePath.head_def]
            have h1 : (γ.vertices.dropLast ++ [j]).head
                (List.append_ne_nil_of_left_ne_nil hne_dl [j]) =
                γ.vertices.dropLast.head hne_dl :=
              List.head_append_of_ne_nil hne_dl
            exact h1.symm.trans (by congr 1)
          · rw [Finset.disjoint_singleton_right, SimplePath.mem_toFinset]
            change j ∉ γ.vertices.dropLast
            rw [← hl]; exact last_notMem_dropLast γ⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hγ₁).2.2
          have h2 := (Finset.mem_filter.mp hγ₂).2.2
          have hdl : γ₁.vertices.dropLast = γ₂.vertices.dropLast :=
            congrArg (fun p : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset {j}} ↦
              p.val.vertices) heq
          ext1
          rw [← List.dropLast_append_getLast γ₁.nonempty,
            ← List.dropLast_append_getLast γ₂.nonempty, hdl,
            show γ₁.vertices.getLast γ₁.nonempty = j from h1,
            show γ₂.vertices.getLast γ₂.nonempty = j from h2])
        (fun ⟨p, hp_head, hp_disj⟩ _ ↦ by
          have hj_not : j ∉ p.vertices := by
            simpa [Finset.disjoint_singleton_right, SimplePath.mem_toFinset] using hp_disj
          have hnd : (p.vertices ++ [j]).Nodup := List.nodup_append.mpr
            ⟨p.nodup, List.nodup_singleton j, fun a ha b hb heq ↦
              hj_not (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
          let γ : SimplePath S :=
            ⟨p.vertices ++ [j], List.append_ne_nil_of_left_ne_nil p.nonempty [j], hnd⟩
          refine ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [SimplePath.head_def, ← hp_head, SimplePath.head_def]
            exact List.head_append_of_ne_nil p.nonempty
          · rw [SimplePath.last_def]; exact List.getLast_append_singleton p.vertices
          · exact Subtype.ext (SimplePath.ext (dropLast_append_singleton p.vertices j)))
        (fun γ hγ ↦ by
          have ⟨hh, hl⟩ := (Finset.mem_filter.mp hγ).2
          have hne_dl : γ.vertices.dropLast ≠ [] :=
            dropLast_ne_nil_of_two_le (two_le_length_of_head_ne_last (by rw [hh, hl]; exact hj))
          have happ : γ.vertices.dropLast ++ [j] = γ.vertices := by
            rw [← hl]; exact List.dropLast_append_getLast γ.nonempty
          have hset : insert j γ.vertices.dropLast.toFinset = γ.toFinset := by
            ext u
            simp only [Finset.mem_insert, List.mem_toFinset, SimplePath.mem_toFinset]
            conv_rhs => rw [← happ]
            rw [List.mem_append, List.mem_singleton, or_comm]
          have hpe : Q.pathEdgeProd γ.vertices =
              Q.pathEdgeProd γ.vertices.dropLast * Q (γ.vertices.dropLast.getLast hne_dl) j := by
            conv_lhs => rw [← happ]
            exact Q.pathEdgeProd_append_singleton γ.vertices.dropLast j hne_dl
          rw [derivedStepWeight_def]
          change Q.pathEdgeProd γ.vertices * _ =
            (Q.pathEdgeProd γ.vertices.dropLast * Q (γ.vertices.dropLast.getLast hne_dl) j) *
              ((-1 : R) ^ (Fintype.card S - (insert j γ.vertices.dropLast.toFinset).card) *
                Q.complPrincipalMinor (insert j γ.vertices.dropLast.toFinset))
          rw [hset, γ.card_toFinset_eq_length, hpe])
  calc ∑ γ : SimplePath S, (if γ.head = z₀ then Q.derivedWeight γ else 0)
      = ∑ γ : SimplePath S, ∑ j : S,
          if γ.head = z₀ ∧ γ.last = j then Q.departureSum j * Q.derivedStepWeight γ else 0 := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_eq_single γ.last]
        · by_cases hh : γ.head = z₀ <;> simp [hh, derivedWeight_def]
        · intro j _ hne; exact ite_eq_right fun h ↦ hne h.2.symm
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ j : S, Q.departureSum j *
          ∑ γ : SimplePath S, if γ.head = z₀ ∧ γ.last = j then Q.derivedStepWeight γ else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ by split_ifs <;> simp
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by rw [hpart j]

end DerivedAlgebra

/-! ### 2. Embedded jump chain, derived-pair transition matrix, and stationary distribution -/

section DerivedChainProb
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For an irreducible Markov generator on a nontrivial finite state space, every state has strictly
positive departure rate `0 < Q.departureSum i`. -/
theorem departureSum_pos_of_isIrreducibleGenerator [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (i : S) : 0 < Q.departureSum i := by
  obtain ⟨j, hji⟩ := exists_ne i
  have hreach := hQ.reachable i j
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨k, hik, _⟩
  · exact absurd rfl hji
  · rw [departureSum_def]
    refine lt_of_lt_of_le hik.2 (Finset.single_le_sum (fun m hm ↦ ?_) ?_)
    · exact hQ.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hm).symm
    · exact Finset.mem_erase.mpr ⟨hik.1.symm, Finset.mem_univ k⟩

/-- Embedded discrete-time jump transition matrix `P i j = Q i j / Q.departureSum i` for `i ≠ j`
(and `0` on the diagonal when `Q.departureSum i ≠ 0`, else `1` on the diagonal). -/
noncomputable def jumpMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if Q.departureSum i = 0 then (if i = j then 1 else 0)
    else if i = j then 0 else Q i j / Q.departureSum i

theorem jumpMatrix_def (Q : Matrix S S ℝ) : Q.jumpMatrix = Matrix.of fun i j ↦
    if Q.departureSum i = 0 then (if i = j then 1 else 0)
    else if i = j then 0 else Q i j / Q.departureSum i := rfl

@[simp, grind =] theorem jumpMatrix_apply (Q : Matrix S S ℝ) (i j : S) :
    Q.jumpMatrix i j =
      if Q.departureSum i = 0 then (if i = j then 1 else 0)
      else if i = j then 0 else Q i j / Q.departureSum i := rfl

theorem jumpMatrix_apply_of_ne {Q : Matrix S S ℝ} {i j : S}
    (hdep : Q.departureSum i ≠ 0) (hij : i ≠ j) :
    Q.jumpMatrix i j = Q i j / Q.departureSum i := by
  simp [jumpMatrix_apply, hdep, hij]

/-- The embedded jump matrix `Q.jumpMatrix` of any Markov generator `Q` is row-stochastic. -/
theorem isStochasticMatrix_jumpMatrix {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    ProbabilityTheory.IsStochasticMatrix Q.jumpMatrix := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [jumpMatrix_apply]; by_cases h0 : Q.departureSum i = 0
    · simp only [h0, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h0, ↓reduceIte]; by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        refine div_nonneg (hQ.offDiag hij) ?_
        exact Finset.sum_nonneg fun k hk ↦ hQ.offDiag (Finset.ne_of_mem_erase hk).symm
  · by_cases h0 : Q.departureSum i = 0
    · simp [jumpMatrix_apply, h0]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [jumpMatrix_apply, h0, ↓reduceIte, zero_add]
      have hterm : ∑ j ∈ Finset.univ.erase i, (if i = j then 0 else Q i j / Q.departureSum i) =
          ∑ j ∈ Finset.univ.erase i, Q i j / Q.departureSum i :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm
      rw [hterm, ← Finset.sum_div, ← departureSum_def, div_self h0]

/-- One-step transition matrix on derived-path / next-state pairs `(γ, x) : SimplePath S × S`:
from `(γ, x)` deterministic update `γ' = γ.loopEraseStep x` followed by embedded jump `x → y`. -/
noncomputable def derivedPairProb (Q : Matrix S S ℝ) :
    Matrix (SimplePath S × S) (SimplePath S × S) ℝ :=
  Matrix.of fun p q ↦ if q.1 = p.1.loopEraseStep p.2 then Q.jumpMatrix p.2 q.2 else 0

theorem derivedPairProb_def (Q : Matrix S S ℝ) : Q.derivedPairProb =
    Matrix.of fun p q ↦ if q.1 = p.1.loopEraseStep p.2 then Q.jumpMatrix p.2 q.2 else 0 := rfl

@[simp, grind =] theorem derivedPairProb_apply (Q : Matrix S S ℝ) (p q : SimplePath S × S) :
    Q.derivedPairProb p q = if q.1 = p.1.loopEraseStep p.2 then Q.jumpMatrix p.2 q.2 else 0 := rfl

/-- `Q.derivedPairProb` is row-stochastic whenever `Q` is a Markov generator. -/
theorem isStochasticMatrix_derivedPairProb {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    ProbabilityTheory.IsStochasticMatrix Q.derivedPairProb := by
  have hJ := isStochasticMatrix_jumpMatrix hQ
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · rw [derivedPairProb_apply]; split_ifs
    · exact hJ.nonneg p.2 q.2
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (p.1.loopEraseStep p.2)]
    · simp only [derivedPairProb_apply, ↓reduceIte]; exact hJ.row_sum p.2
    · intro γ _ hne; exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Unnormalized stationary weight of a derived pair `(γ, x)` rooted at `z₀`:
`Q.derivedStepWeight γ * Q γ.last x` when `γ.head = z₀` and `x ≠ γ.last`, and `0` otherwise. -/
def derivedPairWeight (Q : Matrix S S ℝ) (z₀ : S) (p : SimplePath S × S) : ℝ :=
  if p.1.head = z₀ ∧ p.2 ≠ p.1.last then Q.derivedStepWeight p.1 * Q p.1.last p.2 else 0

theorem derivedPairWeight_def (Q : Matrix S S ℝ) (z₀ : S) (p : SimplePath S × S) :
    Q.derivedPairWeight z₀ p =
      if p.1.head = z₀ ∧ p.2 ≠ p.1.last then Q.derivedStepWeight p.1 * Q p.1.last p.2 else 0 := rfl

/-- Total algebraic normalization constant `∑ j : S, Q.departureSum j * (-1) ^ (|S| - 1) *
Q.complPrincipalMinor {j}` for the derived-pair stationary weights. -/
def derivedPairNorm (Q : Matrix S S ℝ) : ℝ :=
  ∑ j : S, Q.departureSum j * ((-1 : ℝ) ^ (Fintype.card S - 1) * Q.complPrincipalMinor {j})

theorem derivedPairNorm_def (Q : Matrix S S ℝ) : Q.derivedPairNorm =
    ∑ j : S, Q.departureSum j * ((-1 : ℝ) ^ (Fintype.card S - 1) * Q.complPrincipalMinor {j}) := rfl

/-- Normalized stationary probability distribution on `SimplePath S × S` rooted at `z₀`. -/
noncomputable def derivedPairDist (Q : Matrix S S ℝ) (z₀ : S) (p : SimplePath S × S) : ℝ :=
  Q.derivedPairWeight z₀ p / Q.derivedPairNorm

theorem derivedPairDist_def (Q : Matrix S S ℝ) (z₀ : S) (p : SimplePath S × S) :
    Q.derivedPairDist z₀ p = Q.derivedPairWeight z₀ p / Q.derivedPairNorm := rfl

private lemma derivedStepWeight_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsIrreducibleGenerator)
    (γ : SimplePath S) : 0 ≤ Q.derivedStepWeight γ := by
  rw [derivedStepWeight_def]
  have hpath : 0 ≤ Q.pathEdgeProd γ.vertices := by
    suffices key : ∀ l : List S, l.Nodup → 0 ≤ Q.pathEdgeProd l from key γ.vertices γ.nodup
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd; cases t with
      | nil => simp
      | cons b u =>
        rw [pathEdgeProd_cons_cons]
        have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        exact mul_nonneg (hQ.isMarkovGenerator.offDiag hab) (ih (List.nodup_cons.mp hnd).2)
  rw [← γ.card_toFinset_eq_length]
  exact mul_nonneg hpath
    (neg_one_pow_mul_complPrincipalMinor_pos_of_isIrreducibleGenerator hQ γ.nonempty_toFinset).le

/-- For an irreducible generator `Q` on a nontrivial state space, `0 < Q.derivedPairNorm`. -/
theorem derivedPairNorm_pos [Nontrivial S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducibleGenerator) :
    0 < Q.derivedPairNorm := by
  rw [derivedPairNorm_def]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (departureSum_pos_of_isIrreducibleGenerator hQ j)
    (neg_one_pow_mul_complPrincipalMinor_singleton_pos hQ j)) Finset.univ_nonempty

/-- Relation between `Q.derivedPairNorm` and the mean departure rate `∑ j, Q.stationaryWeight j *
Q.departureSum j`: `Q.derivedPairNorm / ((-1) ^ (|S| - 1) * Q.cycleFluxDenominator)` equals the
stationary mean departure rate. -/
theorem derivedPairNorm_div_eq_mean_departure [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    Q.derivedPairNorm / ((-1 : ℝ) ^ (Fintype.card S - 1) * Q.cycleFluxDenominator) =
      ∑ j : S, Q.stationaryWeight j * Q.departureSum j := by
  rw [derivedPairNorm_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stationaryWeight_def]
  have h1 : (-1 : ℝ) ^ (Fintype.card S - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hD := cycleFluxDenominator_ne_zero hQ
  field_simp

/-- Sum of `Q.derivedPairWeight z₀` over all pairs equals `Q.derivedPairNorm`. -/
theorem sum_derivedPairWeight_eq_norm {Q : Matrix S S ℝ} (hrow : ∀ i : S, ∑ j : S, Q i j = 0)
    (z₀ : S) : ∑ p : SimplePath S × S, Q.derivedPairWeight z₀ p = Q.derivedPairNorm := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ γ : SimplePath S,
      (∑ x : S, Q.derivedPairWeight z₀ (γ, x)) = if γ.head = z₀ then Q.derivedWeight γ else 0 := by
    intro γ; by_cases hh : γ.head = z₀
    · rw [ite_eq_left hh, derivedWeight_def, departureSum_def, Finset.sum_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ.last)]
      simp only [derivedPairWeight_def, hh, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        zero_add]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_left ⟨trivial, Finset.ne_of_mem_erase hx⟩]; ring
    · rw [ite_eq_right hh]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [derivedPairWeight_def, hh]
  simp_rw [hinner]; exact sum_head_derivedWeight_eq hrow z₀

/-- `Q.derivedPairDist z₀` is a probability distribution on `SimplePath S × S`. -/
theorem isProbDist_derivedPairDist [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) :
    (∀ p : SimplePath S × S, 0 ≤ Q.derivedPairDist z₀ p) ∧
      ∑ p : SimplePath S × S, Q.derivedPairDist z₀ p = 1 := by
  have hnorm := derivedPairNorm_pos hQ
  refine ⟨fun p ↦ div_nonneg ?_ hnorm.le, ?_⟩
  · rw [derivedPairWeight_def]; split_ifs with h
    · exact mul_nonneg (derivedStepWeight_nonneg hQ p.1) (hQ.isMarkovGenerator.offDiag h.2.symm)
    · exact le_rfl
  · simp only [derivedPairDist_def, ← Finset.sum_div,
      sum_derivedPairWeight_eq_norm hQ.isMarkovGenerator.row_sum z₀, div_self hnorm.ne']

/-- **Stationarity of the Derived-Pair Distribution**: for an irreducible Markov generator `Q` on a
nontrivial finite state space and any root `z₀ : S`, `Q.derivedPairDist z₀` is a stationary left
eigenvector of `Q.derivedPairProb`: `Q.derivedPairDist z₀ ᵥ* Q.derivedPairProb =
Q.derivedPairDist z₀`. -/
theorem derivedPairDist_vecMul_derivedPairProb [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) :
    Q.derivedPairDist z₀ ᵥ* Q.derivedPairProb = Q.derivedPairDist z₀ := by
  ext ⟨γ', y⟩
  simp only [Matrix.vecMul, dotProduct, derivedPairDist_def, derivedPairProb_apply,
    div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hbal := derivedWeight_balance hQ.isMarkovGenerator.row_sum γ'
  by_cases hh : γ'.head = z₀
  · have hsum_in : (∑ p : SimplePath S × S,
        Q.derivedPairWeight z₀ p * (if γ' = p.1.loopEraseStep p.2 then Q.jumpMatrix p.2 y else 0)) =
        Q.derivedWeight γ' * Q.jumpMatrix γ'.last y := by
      have hterm : ∀ p : SimplePath S × S,
          Q.derivedPairWeight z₀ p *
              (if γ' = p.1.loopEraseStep p.2 then Q.jumpMatrix p.2 y else 0) =
            (if p.2 ≠ p.1.last ∧ p.1.loopEraseStep p.2 = γ' then
              Q.derivedStepWeight p.1 * Q p.1.last p.2 else 0) * Q.jumpMatrix γ'.last y := by
        intro p; rw [derivedPairWeight_def]; by_cases hstep : p.1.loopEraseStep p.2 = γ'
        · have hp_head : p.1.head = z₀ := by rw [← p.1.head_loopEraseStep p.2, hstep, hh]
          have hp_last : p.2 = γ'.last := by rw [← hstep, SimplePath.last_loopEraseStep]
          by_cases hne : p.2 ≠ p.1.last
          · rw [ite_eq_left ⟨hp_head, hne⟩, ite_eq_left hstep.symm, ite_eq_left ⟨hne, hstep⟩,
              hp_last]
          · simp [hne, hstep]
        · have hne_sym : ¬γ' = p.1.loopEraseStep p.2 := fun h ↦ hstep h.symm
          simp [hstep, hne_sym]
      simp_rw [hterm, ← Finset.sum_mul, ← hbal]
    rw [hsum_in, derivedWeight_def, derivedPairWeight_def]
    have hdep := (departureSum_pos_of_isIrreducibleGenerator hQ γ'.last).ne'
    by_cases hy : y = γ'.last
    · subst hy; simp [jumpMatrix_apply, hdep]
    · rw [jumpMatrix_apply_of_ne hdep (Ne.symm hy), ite_eq_left ⟨hh, hy⟩]
      field_simp
  · rw [derivedPairWeight_def, ite_eq_right (fun h ↦ hh h.1)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hstep : γ' = p.1.loopEraseStep p.2
    · have hp_head : p.1.head ≠ z₀ := fun h ↦ hh (by rw [hstep, SimplePath.head_loopEraseStep, h])
      simp [derivedPairWeight_def, hp_head]
    · simp [hstep]

/-- **Stationary Cycle-Popping Flux Formula**: under `Q.derivedPairDist z₀`, the total stationary
probability of transitions popping a simple directed cycle `c` equals
`Q.cycleFlux c / (∑ j : S, Q.stationaryWeight j * Q.departureSum j)`. -/
theorem sum_poppedCycle_derivedPairDist [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (z₀ : S) {c : Cycle S} (hc : c.IsSimpleCycle) :
    ∑ p : SimplePath S × S, (if p.1.poppedCycle? p.2 = some c then Q.derivedPairDist z₀ p else 0) =
      Q.cycleFlux c / (∑ j : S, Q.stationaryWeight j * Q.departureSum j) := by
  have hpop := sum_poppedCycle_derivedStepWeight hQ.isMarkovGenerator.row_sum z₀ hc
  have hLHS : (∑ p : SimplePath S × S,
        if p.1.poppedCycle? p.2 = some c then Q.derivedPairDist z₀ p else 0) =
      (Q.cycleEdgeProd c * ((-1 : ℝ) ^ (Fintype.card S - c.toFinset.card) *
        Q.complPrincipalMinor c.toFinset)) / Q.derivedPairNorm := by
    rw [← hpop, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [derivedPairDist_def, derivedPairWeight_def]
    by_cases hp : p.1.poppedCycle? p.2 = some c
    · have hne : p.2 ≠ p.1.last := by
        rw [SimplePath.poppedCycle?_def] at hp; split_ifs at hp with h
        exact (SimplePath.idxOf_add_one_lt_iff_ne_last h.1).mp h.2
      by_cases hh : p.1.head = z₀ <;> simp [hp, hh, hne]
    · simp [hp]
  rw [hLHS, ← derivedPairNorm_div_eq_mean_departure hQ]
  have hD := (neg_one_pow_mul_cycleFluxDenominator_pos hQ).ne'
  have hcf : Q.cycleFlux c =
      (Q.cycleEdgeProd c * ((-1 : ℝ) ^ (Fintype.card S - c.toFinset.card) *
        Q.complPrincipalMinor c.toFinset)) /
        ((-1 : ℝ) ^ (Fintype.card S - 1) * Q.cycleFluxDenominator) := by
    rw [cycleFlux_def,
      ← mul_div_mul_left _ _ (pow_ne_zero (Fintype.card S - 1) (by norm_num : (-1 : ℝ) ≠ 0))]
    congr 1
    have hlen_le : c.length ≤ Fintype.card S :=
      (Cycle.card_toFinset_eq_length hc.nodup) ▸ Finset.card_le_univ c.toFinset
    have hlen2 : 2 ≤ c.length := hc.two_le_length
    have hexp : Fintype.card S - 1 + (c.length - 1) =
        2 * (c.length - 1) + (Fintype.card S - c.toFinset.card) := by
      rw [Cycle.card_toFinset_eq_length hc.nodup]; omega
    have hsign : (-1 : ℝ) ^ (Fintype.card S - 1) * (-1 : ℝ) ^ (c.length - 1) =
        (-1 : ℝ) ^ (Fintype.card S - c.toFinset.card) := by
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    calc _ = Q.cycleEdgeProd c * (((-1 : ℝ) ^ (Fintype.card S - 1) * (-1 : ℝ) ^ (c.length - 1)) *
            Q.complPrincipalMinor c.toFinset) := by ring
      _ = _ := by rw [hsign]
  rw [hcf, div_div_div_cancel_right₀ hD]

/-- **Uniqueness of Stationary Vector for Irreducible Generators**: any left null vector
`v ᵥ* Q = 0` of an irreducible Markov generator `Q` on a nonempty finite state space is a scalar
multiple of `Q.stationaryWeight`. -/
theorem eq_smul_stationaryWeight_of_vecMul_eq_zero [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {v : S → ℝ} (hv : v ᵥ* Q = 0) :
    v = (∑ j : S, v j) • Q.stationaryWeight := by
  have hker : ∀ w : S → ℝ, w ᵥ* Q = 0 → (∃ i₀ : S, w i₀ = 0) → w = 0 := fun w hw ⟨i₀, hi₀⟩ ↦ by
    have hmul_zero : ∀ u : S → ℝ, u ᵥ* Q = 0 → (∀ i, 0 ≤ u i) → (∃ i₀, u i₀ = 0) → u = 0 := by
      intro u hu hu_nn ⟨a, ha⟩
      have key : ∀ b : S, Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < Q x y) b a → u b = 0 := by
        intro b hba; induction hba using Relation.ReflTransGen.head_induction_on with
        | refl => exact ha
        | @head x y hxy _ ih =>
          have huy0 : (u ᵥ* Q) y = 0 := congrFun hu y
          rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
            ih, zero_mul, zero_add] at huy0
          have hterm_nn : ∀ z ∈ Finset.univ.erase y, 0 ≤ u z * Q z y := fun z hz ↦
            mul_nonneg (hu_nn z) (hQ.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hz))
          have hux : u x * Q x y = 0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp huy0 x
            (Finset.mem_erase.mpr ⟨hxy.1, Finset.mem_univ x⟩)
          exact (mul_eq_zero.mp hux).resolve_right hxy.2.ne'
      ext b; exact key b (hQ.reachable b a)
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i / Q.stationaryWeight i)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ w i / Q.stationaryWeight i)
    let u : S → ℝ := fun i ↦ w i - r * Q.stationaryWeight i
    have hu_null : u ᵥ* Q = 0 := by
      have hu_eq : u = w - r • Q.stationaryWeight := by ext i; simp [u]
      rw [hu_eq, Matrix.sub_vecMul, Matrix.smul_vecMul, hw, stationaryWeight_vecMul_eq_zero hQ,
        smul_zero, sub_zero]
    have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by
      have hpos := stationaryWeight_pos hQ i
      have hle : r ≤ w i / Q.stationaryWeight i := Finset.inf'_le _ (Finset.mem_univ i)
      dsimp only [u]; linarith [(le_div_iff₀ hpos).mp hle]
    have hu_zero : u j₀ = 0 := by
      have hpos := stationaryWeight_pos hQ j₀
      have hr_eq : r = w j₀ / Q.stationaryWeight j₀ := hj₀
      dsimp only [u]; rw [hr_eq, div_mul_cancel₀ _ hpos.ne', sub_self]
    have hu0 : u = 0 := hmul_zero u hu_null hu_nn ⟨j₀, hu_zero⟩
    have hr0 : r = 0 := by
      have h0 : w i₀ - r * Q.stationaryWeight i₀ = 0 := congrFun hu0 i₀
      rw [hi₀, zero_sub, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (stationaryWeight_pos hQ i₀).ne'
    ext i; have h0 : w i - r * Q.stationaryWeight i = 0 := congrFun hu0 i
    rw [hr0, zero_mul, sub_zero] at h0; exact h0
  obtain ⟨i₀⟩ := ‹Nonempty S›
  let c : ℝ := v i₀ / Q.stationaryWeight i₀
  have hdiff : (v - c • Q.stationaryWeight) ᵥ* Q = 0 := by
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, hv, stationaryWeight_vecMul_eq_zero hQ,
      smul_zero, sub_zero]
  have hzero_at : (v - c • Q.stationaryWeight) i₀ = 0 := by
    simp [c, div_mul_cancel₀ _ (stationaryWeight_pos hQ i₀).ne']
  have hv_eq : v = c • Q.stationaryWeight := sub_eq_zero.mp (hker _ hdiff ⟨i₀, hzero_at⟩)
  have hc_sum : c = ∑ j : S, v j := by
    rw [hv_eq]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_stationaryWeight_eq_one hQ, mul_one]
  rw [← hc_sum]; exact hv_eq

/-- Concrete `Fin 3` witness verifying the derived-pair stationary distribution and exact
cycle-popping probabilities on `Matrix.asymCycleGeneratorFinThree`. -/
theorem witness_derivedPairDist_fin_three :
    let Q := asymCycleGeneratorFinThree
    Q.derivedPairNorm = 55 ∧
    Q.derivedPairDist 0 ᵥ* Q.derivedPairProb = Q.derivedPairDist 0 ∧
    (∑ p : SimplePath (Fin 3) × Fin 3,
      if p.1.poppedCycle? p.2 = some (([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)) then
        Q.derivedPairDist 0 p else 0) = 6 / 55 := by
  intro Q
  have ⟨hirr, hden, _, _, hflux1, _, _⟩ := witness_asymCycleGeneratorFinThree
  have hdep : Q.departureSum 0 = 3 ∧ Q.departureSum 1 = 4 ∧ Q.departureSum 2 = 2 := by
    have hrow : ∀ i : Fin 3, Q.departureSum i = -Q i i := fun i ↦ by
      have h0 := hirr.isMarkovGenerator.row_sum i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← departureSum_def] at h0
      linarith
    rw [hrow 0, hrow 1, hrow 2]; norm_num [Q]
  have hstat : Q.stationaryWeight 0 = 1 / 4 ∧ Q.stationaryWeight 1 = 1 / 4 ∧
      Q.stationaryWeight 2 = 1 / 2 := by
    have hbal0 := congrFun (stationaryWeight_vecMul_eq_zero hirr) 0
    have hbal1 := congrFun (stationaryWeight_vecMul_eq_zero hirr) 1
    have hsum := sum_stationaryWeight_eq_one hirr
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at hbal0 hbal1
    rw [Fin.sum_univ_three] at hsum
    have hq : Q 0 0 = -3 ∧ Q 1 0 = 1 ∧ Q 2 0 = 1 ∧ Q 0 1 = 2 ∧ Q 1 1 = -4 ∧ Q 2 1 = 1 := by
      norm_num [Q]
    change Q.stationaryWeight 0 * Q 0 0 + Q.stationaryWeight 1 * Q 1 0 +
      Q.stationaryWeight 2 * Q 2 0 = 0 at hbal0
    change Q.stationaryWeight 0 * Q 0 1 + Q.stationaryWeight 1 * Q 1 1 +
      Q.stationaryWeight 2 * Q 2 1 = 0 at hbal1
    change Q.stationaryWeight 0 + Q.stationaryWeight 1 + Q.stationaryWeight 2 = 1 at hsum
    rw [hq.1, hq.2.1, hq.2.2.1] at hbal0
    rw [hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2] at hbal1
    exact ⟨by linarith, by linarith, by linarith⟩
  have hmean : ∑ j : Fin 3, Q.stationaryWeight j * Q.departureSum j = 11 / 4 := by
    rw [Fin.sum_univ_three, hstat.1, hstat.2.1, hstat.2.2, hdep.1, hdep.2.1, hdep.2.2]; norm_num
  have hnorm : Q.derivedPairNorm = 55 := by
    have hdiv := derivedPairNorm_div_eq_mean_departure hirr
    rw [hmean, hden, Fintype.card_fin] at hdiv
    norm_num at hdiv; linarith
  refine ⟨hnorm, derivedPairDist_vecMul_derivedPairProb hirr 0, ?_⟩
  have hsc : (([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)).IsSimpleCycle :=
    ⟨Cycle.nodup_coe_iff.mpr (by decide),
      (Cycle.nontrivial_coe_nodup_iff (by decide)).mpr (by simp)⟩
  rw [sum_poppedCycle_derivedPairDist hirr 0 hsc, hflux1, hmean]; norm_num

end DerivedChainProb
end Matrix
