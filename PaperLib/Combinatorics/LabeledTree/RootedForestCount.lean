module

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Logic.Equiv.Fintype

/-!
# Generalized Cayley Rooted Forest Formula and Meir--Moon Tree Distance Enumeration

This module establishes two classical enumeration theorems for labeled trees and forests on a
finite vertex type `V`:

1. **Generalized Cayley / Takács rooted forest formula**: For any finite vertex type `V` with
   `Fintype.card V = s` and any nonempty root subset `R : Finset V` of cardinality `k = R.card`,
   the number of rooted labeled forests `(F, R)` on `V` equals
   $$T_{s, k} = \begin{cases} k \cdot s^{s - k - 1} & \text{if } 1 \le k < s, \\
   1 & \text{if } k = s. \end{cases}$$
   The proof transports `(F, R)` via `SimpleGraph.rootedForestEquivTreeOption` to trees on
   `Option V` whose neighborhood of `none` is `Option.some '' R`, uses symmetric group invariance
   on `k`-subsets of `V`, and sums Moon's multinomial degree-sequence formula
   (`SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ`) over `Finset.piAntidiag`.

2. **Backbone--forest decomposition and Meir--Moon labeled tree distance distribution**: For
   `s = Fintype.card V ≥ 2`, distinct vertices `u ≠ v`, and `1 ≤ ℓ ≤ s - 1`, decomposing a tree
   `T` with `T.dist u v = ℓ` into its unique `(ℓ + 1)`-vertex path `hT.uniquePath u v` and the
   complementary rooted forest on those `ℓ + 1` roots yields
   $$|\{T \text{ tree on } V : \mathrm{dist}_T(u, v) = \ell\}|
     = (\ell + 1) s^{s - \ell - 2} \frac{(s - 2)!}{(s - \ell - 1)!},$$
   and dividing by Cayley's `s^{s - 2}` gives the Meir--Moon uniform labeled tree distance
   probability `SimpleGraph.meirMoonTreeDistProb s ℓ`.

## Main declarations

- `SimpleGraph.natCard_isRootedForest`, `SimpleGraph.natCard_isRootedForest_of_card_lt`,
  `SimpleGraph.natCard_isRootedForest_univ`, `SimpleGraph.ncard_setOf_isRootedForest`,
  `SimpleGraph.fintypeCard_isRootedForest`
- `SimpleGraph.natCard_isTree_dist_eq`, `SimpleGraph.ncard_setOf_isTree_dist_eq`,
  `SimpleGraph.meirMoonTreeDistProb`, `SimpleGraph.meirMoonTreeDistProb_def`,
  `SimpleGraph.natCard_isTree_dist_eq_div_natCard_isTree`
- `SimpleGraph.natCard_isRootedForest_fin_three_two_witness`,
  `SimpleGraph.natCard_isTree_dist_eq_fin_three_witness`

## References

* Barak Budnick, Ofer Biham, Eytan Katzav, *The distribution of shortest path lengths on trees
  of a given size in subcritical Erdos-Renyi networks*, arXiv:2310.01591 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Finset
open scoped Nat

namespace SimpleGraph

/-! ### 1. Generalized Cayley / Takács Rooted Labeled Forest Enumeration -/

section RootedForestCount

private noncomputable def optionTreeRelIsoOfPerm {V : Type*} (σ : Equiv.Perm V) :
    SimpleGraph (Option V) ≃ SimpleGraph (Option V) where
  toFun T := T.comap (Equiv.optionCongr σ.symm)
  invFun T := T.comap (Equiv.optionCongr σ)
  left_inv T := by
    ext (_ | u) (_ | v) <;> simp
  right_inv T := by
    ext (_ | u) (_ | v) <;> simp

private lemma optionTreeRelIsoOfPerm_isTree {V : Type*} (σ : Equiv.Perm V)
    {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    (optionTreeRelIsoOfPerm σ T).IsTree := by
  let iso : optionTreeRelIsoOfPerm σ T ≃g T :=
    { toEquiv := Equiv.optionCongr σ.symm
      map_rel_iff' := Iff.rfl }
  refine ⟨Connected.mk fun x y ↦ ?_, fun v c hc ↦ ?_⟩
  · have hmap := (hT.connected (iso x) (iso y)).map iso.symm.toHom
    simpa using hmap
  · exact hT.isAcyclic (c.map iso.toHom) (hc.map iso.injective)

private lemma optionTreeRelIsoOfPerm_neighborSet_none {V : Type*} (σ : Equiv.Perm V)
    (T : SimpleGraph (Option V)) (R : Set V)
    (hN : T.neighborSet none = Option.some '' R) :
    (optionTreeRelIsoOfPerm σ T).neighborSet none = Option.some '' (σ '' R) := by
  ext (_ | v)
  · simp [optionTreeRelIsoOfPerm]
  · have hadj : (optionTreeRelIsoOfPerm σ T).Adj none (some v) ↔
        T.Adj none (some (σ.symm v)) := Iff.rfl
    have hmem : (some (σ.symm v) : Option V) ∈ T.neighborSet none ↔
        (some (σ.symm v) : Option V) ∈ Option.some '' R := by rw [hN]
    simp only [mem_neighborSet, Set.mem_image, Option.some.injEq, exists_eq_right] at hmem ⊢
    rw [hadj, hmem]
    refine ⟨fun hr ↦ ⟨σ.symm v, hr, σ.apply_symm_apply v⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rwa [σ.symm_apply_apply]

private lemma natCard_optionTree_neighborSet_none_eq_congr {V : Type*}
    {R₁ R₂ : Finset V} (hcard : R₁.card = R₂.card) :
    Nat.card {T : SimpleGraph (Option V) //
        T.IsTree ∧ T.neighborSet none = Option.some '' (R₁ : Set V)} =
      Nat.card {T : SimpleGraph (Option V) //
        T.IsTree ∧ T.neighborSet none = Option.some '' (R₂ : Set V)} := by
  classical
  let e : {x : V // x ∈ R₁} ≃ {x : V // x ∈ R₂} := Fintype.equivOfCardEq (by simp [hcard])
  let σ : Equiv.Perm V := Equiv.extendSubtype e
  have hσ_image : σ '' (R₁ : Set V) = (R₂ : Set V) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hsub : σ u = (e ⟨u, hu⟩ : V) := Equiv.extendSubtype_apply_of_mem e u hu
      rw [hsub]
      exact (e ⟨u, hu⟩).property
    · intro hv
      refine ⟨(e.symm ⟨v, hv⟩ : V), (e.symm ⟨v, hv⟩).property, ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem e (e.symm ⟨v, hv⟩ : V) (e.symm ⟨v, hv⟩).property,
        Subtype.coe_eta, Equiv.apply_symm_apply]
  refine Nat.card_congr
    { toFun := fun T ↦ ⟨optionTreeRelIsoOfPerm σ T.val, optionTreeRelIsoOfPerm_isTree σ
        T.property.1,
        by rw [optionTreeRelIsoOfPerm_neighborSet_none σ T.val _ T.property.2, hσ_image]⟩
      invFun := fun T ↦ ⟨optionTreeRelIsoOfPerm σ.symm T.val,
        optionTreeRelIsoOfPerm_isTree σ.symm T.property.1, by
        have hsymm_img : σ.symm '' (R₂ : Set V) = (R₁ : Set V) := by
          rw [← hσ_image, Set.image_image]
          simp
        rw [optionTreeRelIsoOfPerm_neighborSet_none σ.symm T.val _ T.property.2, hsymm_img]⟩
      left_inv := fun T ↦ Subtype.ext ((optionTreeRelIsoOfPerm σ).left_inv T.val)
      right_inv := fun T ↦ Subtype.ext ((optionTreeRelIsoOfPerm σ).right_inv T.val) }

private lemma natCard_optionTree_ncard_none_eq_choose_mul {V : Type*} [Fintype V]
    (R : Finset V) :
    Nat.card {T : SimpleGraph (Option V) //
        T.IsTree ∧ (T.neighborSet none).ncard = R.card} =
      (Fintype.card V).choose R.card *
        Nat.card {T : SimpleGraph (Option V) //
          T.IsTree ∧ T.neighborSet none = Option.some '' (R : Set V)} := by
  classical
  let k := R.card
  let P := (Finset.univ : Finset V).powersetCard k
  let Fiber (R' : P) :=
    {T : SimpleGraph (Option V) // T.IsTree ∧ T.neighborSet none = Option.some '' (R'.val : Set V)}
  have hsplit :
      (Σ R' : P, Fiber R') ≃
        {T : SimpleGraph (Option V) // T.IsTree ∧ (T.neighborSet none).ncard = k} := by
    refine Equiv.ofBijective (fun p ↦ ⟨p.2.val, p.2.property.1, ?_⟩) ⟨?_, ?_⟩
    · rw [p.2.property.2, Set.ncard_image_of_injective _ (Option.some_injective V),
        Set.ncard_coe_finset, (Finset.mem_powersetCard.mp p.1.property).2]
    · rintro ⟨R₁, T₁, _, hN₁⟩ ⟨R₂, T₂, _, hN₂⟩ heq
      have hTeq : T₁ = T₂ := congrArg Subtype.val heq
      subst hTeq
      have hReq : R₁ = R₂ := Subtype.ext <| Finset.coe_injective <|
        Set.image_injective.mpr (Option.some_injective V) (hN₁.symm.trans hN₂)
      subst hReq
      rfl
    · rintro ⟨T, hT, hnc⟩
      let S : Finset V := (Finset.univ : Finset V).filter fun v : V ↦ T.Adj none (some v)
      have hN_eq : T.neighborSet none = Option.some '' (S : Set V) := by
        ext (_ | v)
        · simp [mem_neighborSet]
        · simp [S, mem_neighborSet]
      have hScard : S.card = k := by
        rw [← Set.ncard_coe_finset,
          ← Set.ncard_image_of_injective _ (Option.some_injective V), ← hN_eq, hnc]
      exact ⟨⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩,
        ⟨T, hT, hN_eq⟩⟩, rfl⟩
  rw [← Nat.card_congr hsplit, Nat.card_sigma]
  have hconst : ∀ R' ∈ (Finset.univ : Finset P),
      Nat.card (Fiber R') =
        Nat.card {T : SimpleGraph (Option V) //
          T.IsTree ∧ T.neighborSet none = Option.some '' (R : Set V)} := by
    intro R' _
    exact natCard_optionTree_neighborSet_none_eq_congr (Finset.mem_powersetCard.mp R'.property).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

private lemma option_multinomial_eq_choose_mul {V : Type*} [Fintype V]
    (a : ℕ) (g : V → ℕ) :
    Nat.multinomial Finset.univ (fun x : Option V ↦ Option.elim x a g) =
      (a + ∑ v : V, g v).choose a * Nat.multinomial Finset.univ g := by
  classical
  have hpos_prod : 0 < (a ! * ∏ v : V, (g v)!) :=
    Nat.mul_pos (Nat.factorial_pos a) (Finset.prod_pos fun v _ ↦ Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_left hpos_prod ?_
  have hprod_opt :
      ∏ x : Option V, (Option.elim x a g)! = a ! * ∏ v : V, (g v)! := by
    rw [Fintype.prod_option]
    rfl
  have hsum_opt :
      ∑ x : Option V, Option.elim x a g = a + ∑ v : V, g v := by
    rw [Fintype.sum_option]
    rfl
  calc
    (a ! * ∏ v : V, (g v)!) *
        Nat.multinomial Finset.univ (fun x : Option V ↦ Option.elim x a g)
      = (∏ x : Option V, (Option.elim x a g)!) *
          Nat.multinomial Finset.univ (fun x : Option V ↦ Option.elim x a g) := by
        rw [hprod_opt]
    _ = (∑ x : Option V, Option.elim x a g)! := Nat.multinomial_spec _ _
    _ = (a + ∑ v : V, g v)! := by rw [hsum_opt]
    _ = a ! * (∑ v : V, g v)! * (a + ∑ v : V, g v).choose a := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a _),
          Nat.add_sub_cancel_left]
        ring
    _ = (a ! * ∏ v : V, (g v)!) *
          ((a + ∑ v : V, g v).choose a * Nat.multinomial Finset.univ g) := by
        calc
          a ! * (∑ v : V, g v)! * (a + ∑ v : V, g v).choose a
              = a ! * ((∏ v : V, (g v)!) * Nat.multinomial Finset.univ g) *
                  (a + ∑ v : V, g v).choose a := by rw [Nat.multinomial_spec]
          _ = (a ! * ∏ v : V, (g v)!) *
                ((a + ∑ v : V, g v).choose a * Nat.multinomial Finset.univ g) := by ring

private lemma natCard_optionTree_ncard_none_eq_formula {V : Type*} [Fintype V]
    {k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ Fintype.card V) :
    Nat.card {T : SimpleGraph (Option V) // T.IsTree ∧ (T.neighborSet none).ncard = k} =
      (Fintype.card V - 1).choose (k - 1) * (Fintype.card V) ^ (Fintype.card V - k) := by
  classical
  let s := Fintype.card V
  have hs1 : 1 ≤ s := hk1.trans hks
  have hopt_card : 2 ≤ Fintype.card (Option V) := by
    rw [Fintype.card_option]
    omega
  have _ : Nontrivial (Option V) := Fintype.one_lt_card_iff_nontrivial.mp hopt_card
  let A := Finset.piAntidiag (Finset.univ : Finset V) (s - k)
  let Fiber (g : A) :=
    {T : SimpleGraph (Option V) //
      T.IsTree ∧ ∀ x : Option V, (T.neighborSet x).ncard = Option.elim x (k - 1) g.val + 1}
  have hsplit :
      (Σ g : A, Fiber g) ≃
        {T : SimpleGraph (Option V) // T.IsTree ∧ (T.neighborSet none).ncard = k} := by
    refine Equiv.ofBijective (fun p ↦ ⟨p.2.val, p.2.property.1, ?_⟩) ⟨?_, ?_⟩
    · have h0 := p.2.property.2 none
      dsimp only [Option.elim] at h0
      omega
    · rintro ⟨g₁, T₁, _, hf₁⟩ ⟨g₂, T₂, _, hf₂⟩ heq
      have hTeq : T₁ = T₂ := congrArg Subtype.val heq
      subst hTeq
      have hgeq : g₁ = g₂ := Subtype.ext <| funext fun v ↦ by
        have hv1 := hf₁ (some v)
        have hv2 := hf₂ (some v)
        dsimp only [Option.elim] at hv1 hv2
        omega
      subst hgeq
      rfl
    · rintro ⟨T, hT, hnc⟩
      let g : V → ℕ := fun v ↦ (T.neighborSet (some v)).ncard - 1
      have hsum_opt := hT.sum_ncard_neighborSet_sub_one
      rw [Fintype.sum_option, Fintype.card_option] at hsum_opt
      have hg_sum : ∑ v : V, g v = s - k := by
        dsimp only [g, s]
        omega
      have hg_mem : g ∈ A := Finset.mem_piAntidiag.mpr ⟨hg_sum, fun _ _ ↦ Finset.mem_univ _⟩
      refine ⟨⟨⟨g, hg_mem⟩, ⟨T, hT, fun x ↦ ?_⟩⟩, rfl⟩
      cases x with
      | none =>
        dsimp only [Option.elim]
        omega
      | some v =>
        dsimp only [Option.elim, g]
        exact (Nat.sub_add_cancel (hT.pos_ncard_neighborSet (some v))).symm
  rw [← Nat.card_congr hsplit, Nat.card_sigma]
  have hterm : ∀ g ∈ (Finset.univ : Finset A),
      Nat.card (Fiber g) =
        (s - 1).choose (k - 1) * Nat.multinomial Finset.univ g.val := by
    intro g _
    have hg_sum : ∑ v : V, g.val v = s - k := (Finset.mem_piAntidiag.mp g.property).1
    have hopt_sum : ∑ x : Option V, Option.elim x (k - 1) g.val = Fintype.card (Option V) - 2 := by
      rw [Fintype.sum_option, Fintype.card_option]
      dsimp only [Option.elim]
      rw [hg_sum]
      dsimp only [s]
      omega
    rw [natCard_isTree_ncard_neighborSet_eq_succ hopt_card,
      ite_eq_left_iff.mpr (fun h ↦ (h hopt_sum).elim),
      option_multinomial_eq_choose_mul, hg_sum, show k - 1 + (s - k) = s - 1 by omega]
  have hsum_coe : ∑ g : A, Nat.multinomial Finset.univ g.val =
      ∑ g ∈ A, Nat.multinomial Finset.univ g := by
    rw [← Finset.sum_attach A (fun g ↦ Nat.multinomial Finset.univ g)]
    rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_coe]
  have hmult_sum := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset V)
    (fun _ : V ↦ (1 : ℕ)) (s - k)
  simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.cast_id] at hmult_sum
  change (s - 1).choose (k - 1) *
      ∑ g ∈ Finset.univ.piAntidiag (s - k), Nat.multinomial Finset.univ g =
    (s - 1).choose (k - 1) * s ^ (s - k)
  rw [← hmult_sum]

/-- **Generalized Cayley / Takács rooted labeled forest formula (`Nat.card` form).**
On a finite vertex type `V` with `s = Fintype.card V` and a root finset `R : Finset V` of size
`k = R.card ≥ 1`, the number of rooted forests `(F, R)` on `V` equals `k * s ^ (s - k - 1)`
when `k < s`, and `1` when `k = s`. -/
theorem natCard_isRootedForest {V : Type*} [Fintype V] (R : Finset V) (hR1 : 1 ≤ R.card) :
    Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} =
      if R.card < Fintype.card V then
        R.card * (Fintype.card V) ^ (Fintype.card V - R.card - 1)
      else 1 := by
  let s := Fintype.card V
  let k := R.card
  have hks : k ≤ s := Finset.card_le_univ R
  have hs1 : 1 ≤ s := hR1.trans hks
  have hfor_equiv :
      {F : SimpleGraph V // F.IsRootedForest (R : Set V)} ≃
        {T : SimpleGraph (Option V) //
          T.IsTree ∧ T.neighborSet none = Option.some '' (R : Set V)} :=
    { toFun := fun F ↦ ⟨optionTreeOfForest F.val
        (R : Set V), isTree_optionTreeOfForest F.property, by
        ext (_ | v)
        · simp [mem_neighborSet]
        · simp [mem_neighborSet]⟩
      invFun := fun T ↦ ⟨T.val.comap Option.some, by
        have hroot_eq : {r : V | T.val.Adj none (some r)} = (R : Set V) := by
          ext r
          have hmem : (some r : Option V) ∈ T.val.neighborSet none ↔
              (some r : Option V) ∈ Option.some '' (R : Set V) := by rw [T.property.2]
          simpa [mem_neighborSet] using hmem
        convert isRootedForest_of_optionTree T.property.1 using 1
        exact hroot_eq.symm⟩
      left_inv := fun F ↦ Subtype.ext (by ext u v; rfl)
      right_inv := fun T ↦ Subtype.ext <| by
        ext (_ | u) (_ | v)
        · exact iff_of_false (optionTreeOfForest_adj_none _ _) (T.val.loopless.irrefl none)
        · have hmem : (some v : Option V) ∈ T.val.neighborSet none ↔
              (some v : Option V) ∈ Option.some '' (R : Set V) := by rw [T.property.2]
          simpa [mem_neighborSet] using hmem.symm
        · have hmem : (some u : Option V) ∈ T.val.neighborSet none ↔
              (some u : Option V) ∈ Option.some '' (R : Set V) := by rw [T.property.2]
          simpa [mem_neighborSet, adj_comm] using hmem.symm
        · rfl }
  have hbal : s.choose k * Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} =
      (s - 1).choose (k - 1) * s ^ (s - k) := by
    have h1 := natCard_optionTree_ncard_none_eq_choose_mul R
    rw [← Nat.card_congr hfor_equiv] at h1
    exact h1.symm.trans (natCard_optionTree_ncard_none_eq_formula hR1 hks)
  have hchoose_rel : k * s.choose k = s * (s - 1).choose (k - 1) := by
    have hrel := Nat.add_one_mul_choose_eq (s - 1) (k - 1)
    rw [show s - 1 + 1 = s by omega, show k - 1 + 1 = k by omega] at hrel
    linarith
  have hcancel : s * Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} =
      k * s ^ (s - k) := by
    have hpos_ch : 0 < (s - 1).choose (k - 1) := Nat.choose_pos (by omega)
    refine Nat.eq_of_mul_eq_mul_left hpos_ch ?_
    calc
      (s - 1).choose (k - 1) *
          (s * Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)})
        = (s * (s - 1).choose (k - 1)) *
            Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} := by ring
      _ = (k * s.choose k) *
            Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} := by rw [hchoose_rel]
      _ = k * (s.choose k *
            Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)}) := by ring
      _ = k * ((s - 1).choose (k - 1) * s ^ (s - k)) := by rw [hbal]
      _ = (s - 1).choose (k - 1) * (k * s ^ (s - k)) := by ring
  split_ifs with hlt
  · have hpow : s ^ (s - k) = s * s ^ (s - k - 1) := by
      have hexp : s - k = (s - k - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ']
    rw [hpow] at hcancel
    refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) ?_
    calc
      s * Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)}
        = k * (s * s ^ (s - k - 1)) := hcancel
      _ = s * (k * s ^ (s - k - 1)) := by ring
  · have hkeq : k = s := by omega
    rw [hkeq, Nat.sub_self, pow_zero, mul_one] at hcancel
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (hcancel.trans (mul_one s).symm)

/-- Generalized Cayley formula in the strict regime `1 ≤ R.card < Fintype.card V`. -/
theorem natCard_isRootedForest_of_card_lt {V : Type*} [Fintype V] (R : Finset V)
    (hR1 : 1 ≤ R.card) (hlt : R.card < Fintype.card V) :
    Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} =
      R.card * (Fintype.card V) ^ (Fintype.card V - R.card - 1) := by
  rw [natCard_isRootedForest R hR1, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]

/-- On a nonempty finite vertex type `V`, `(⊥, Set.univ)` is the unique rooted forest with root
set `Set.univ`. -/
theorem natCard_isRootedForest_univ (V : Type*) [Finite V] [Nonempty V] :
    Nat.card {F : SimpleGraph V // F.IsRootedForest Set.univ} = 1 := by
  let _ := Fintype.ofFinite V
  have h := natCard_isRootedForest (Finset.univ : Finset V) Fintype.card_pos
  simp only [Finset.coe_univ, Finset.card_univ, lt_self_iff_false, ↓reduceIte] at h
  exact h

/-- Generalized Cayley formula (`Set.ncard` form). -/
theorem ncard_setOf_isRootedForest {V : Type*} [Fintype V] (R : Finset V) (hR1 : 1 ≤ R.card) :
    {F : SimpleGraph V | F.IsRootedForest (R : Set V)}.ncard =
      if R.card < Fintype.card V then
        R.card * (Fintype.card V) ^ (Fintype.card V - R.card - 1)
      else 1 := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isRootedForest R hR1

/-- Generalized Cayley formula (`Fintype.card` form). -/
theorem fintypeCard_isRootedForest {V : Type*} [Fintype V] (R : Finset V)
    [Fintype {F : SimpleGraph V // F.IsRootedForest (R : Set V)}] (hR1 : 1 ≤ R.card) :
    Fintype.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} =
      if R.card < Fintype.card V then
        R.card * (Fintype.card V) ^ (Fintype.card V - R.card - 1)
      else 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_isRootedForest R hR1

end RootedForestCount

/-! ### 2. Backbone--Forest Decomposition and Meir--Moon Tree Distance Enumeration -/

section MeirMoonDistance

private def pathGraphOfList {V : Type*} : List V → SimpleGraph V
  | [] => ⊥
  | [_] => ⊥
  | a :: b :: rest => SimpleGraph.edge a b ⊔ pathGraphOfList (b :: rest)

private lemma pathGraphOfList_adj_mem {V : Type*} :
    ∀ {w : List V} {x y : V}, (pathGraphOfList w).Adj x y → x ∈ w ∧ y ∈ w
  | [], _, _, h => False.elim h
  | [_], _, _, h => False.elim h
  | a :: b :: rest, x, y, h => by
    rw [pathGraphOfList, sup_adj] at h
    rcases h with hedge | hrest
    · rw [edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
    · have ih := pathGraphOfList_adj_mem hrest
      exact ⟨List.mem_cons_of_mem a ih.1, List.mem_cons_of_mem a ih.2⟩

private lemma pathGraphOfList_reachable_of_mem {V : Type*} :
    ∀ {w : List V} {x y : V} (_ : x ∈ w) (_ : y ∈ w), (pathGraphOfList w).Reachable x y
  | [], _, _, hx, _ => by simp at hx
  | [c], x, y, hx, hy => by
    simp only [List.mem_singleton] at hx hy
    subst hx hy
    exact Reachable.refl _
  | a :: b :: rest, x, y, hx, hy => by
    have hab : (pathGraphOfList (a :: b :: rest)).Reachable a b := by
      rcases eq_or_ne a b with rfl | hne
      · exact Reachable.refl a
      · exact Adj.reachable (Or.inl ⟨rfl, hne⟩)
    have hrest_le : pathGraphOfList (b :: rest) ≤ pathGraphOfList (a :: b :: rest) := le_sup_right
    have hto_a : ∀ z ∈ a :: b :: rest, (pathGraphOfList (a :: b :: rest)).Reachable a z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Reachable.refl z
      · exact hab.trans
          ((pathGraphOfList_reachable_of_mem (List.mem_cons_self ..) hz').map (Hom.ofLE hrest_le))
    exact (hto_a x hx).symm.trans (hto_a y hy)

private lemma exists_isPath_pathGraphOfList_endpoints {V : Type*} :
    ∀ {w : List V} (_ : w.Nodup) {u v : V} (_ : w.head? = some u) (_ : w.getLast? = some v),
      ∃ p : (pathGraphOfList w).Walk u v, p.IsPath ∧ p.length = w.length - 1 ∧ p.support = w
  | [], _, _, _, hu, _ => by simp at hu
  | [c], _, u, v, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
  | a :: b :: rest, hnd, u, v, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst a
    have hv' : (b :: rest).getLast? = some v := by
      simpa using hv
    have hnd_cons := List.nodup_cons.mp hnd
    have hab : u ≠ b := fun h ↦ hnd_cons.1 (h ▸ List.mem_cons_self ..)
    have hadj : (pathGraphOfList (u :: b :: rest)).Adj u b := Or.inl ⟨rfl, hab⟩
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ :=
      exists_isPath_pathGraphOfList_endpoints hnd_cons.2 rfl hv'
    have hle : pathGraphOfList (b :: rest) ≤ pathGraphOfList (u :: b :: rest) := le_sup_right
    let q' := q.mapLe hle
    have hq'_supp : q'.support = b :: rest := by
      dsimp only [q', Walk.mapLe]
      rw [Walk.support_map, List.map_id'' (Hom.ofLE_apply _), hq_supp]
    have hq'_path : q'.IsPath := (Walk.isPath_mapLe _).mpr hq_path
    refine ⟨Walk.cons hadj q', ?_, ?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨hq'_path, ?_⟩
      rw [hq'_supp]
      exact hnd_cons.1
    · rw [Walk.length_cons, Walk.length_mapLe, hq_len]
      simp
    · rw [Walk.support_cons, hq'_supp]

private lemma pathGraphOfList_le_of_isPath {V : Type*} {T : SimpleGraph V} :
    ∀ {u v : V} {p : T.Walk u v} (_ : p.IsPath), pathGraphOfList p.support ≤ T := by
  intro u v p hp
  induction p with
  | nil => exact bot_le
  | @cons a b c hab rest ih =>
    cases rest with
    | nil =>
      intro x y h
      rw [Walk.support_cons, Walk.support_nil, pathGraphOfList, sup_adj] at h
      rcases h with hedge | hbot
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      · exact False.elim hbot
    | cons hbd rest' =>
      have hsub := ih hp.of_cons
      intro x y h
      rw [Walk.support_cons, Walk.support_cons, pathGraphOfList, sup_adj] at h
      rcases h with hedge | hrest
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      · exact hsub hrest

private lemma isRootedForest_sup_edge_of_mem_roots {V : Type*} {F : SimpleGraph V}
    {R : Set V} (hF : F.IsRootedForest R) {a b : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    (F ⊔ SimpleGraph.edge a b).IsRootedForest (R \ {b}) := by
  have hnot_reach : ¬ F.Reachable a b := by
    intro hr
    obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk a)
    exact hab ((huniq a ⟨ha, rfl⟩).trans (huniq b ⟨hb, ConnectedComponent.sound hr.symm⟩).symm)
  have hacyc : (F ⊔ SimpleGraph.edge a b).IsAcyclic :=
    hF.1.sup_edge_of_not_reachable hnot_reach
  have hadj_ab : (F ⊔ SimpleGraph.edge a b).Adj a b := Or.inr ⟨rfl, hab⟩
  have hreach_F : ∀ {x y : V}, F.Reachable x y → (F ⊔ SimpleGraph.edge a b).Reachable x y :=
    fun hr ↦ hr.map (Hom.ofLE le_sup_left)
  have hreach_split : ∀ {x y : V}, (F ⊔ SimpleGraph.edge a b).Reachable x y →
      F.Reachable x y ∨
        (F.Reachable x a ∧ F.Reachable b y) ∨ (F.Reachable x b ∧ F.Reachable a y) := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons u v z huv rest ih =>
      rcases huv with huvF | ⟨hs, _⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (huvF.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨huvF.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨huvF.reachable.trans h1, h2⟩)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h1⟩)
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h1⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h2⟩)
  refine ⟨hacyc, fun c ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quot.exists_rep c
  let r₀ := hF.rootOf x
  have hr₀_mem : r₀ ∈ R := hF.rootOf_mem_roots x
  have hr₀_reach : F.Reachable x r₀ := hF.reachable_rootOf x
  by_cases hr₀_b : r₀ = b
  · have hxb : F.Reachable x b := hr₀_b ▸ hr₀_reach
    have hxa : (F ⊔ SimpleGraph.edge a b).Reachable x a :=
      (hreach_F hxb).trans hadj_ab.symm.reachable
    refine ⟨a, ⟨⟨ha, hab⟩, ConnectedComponent.sound hxa.symm⟩, ?_⟩
    rintro y ⟨⟨hyR, hyb⟩, hyc⟩
    have hy_reach : (F ⊔ SimpleGraph.edge a b).Reachable y a :=
      (ConnectedComponent.exact hyc).trans hxa
    rcases hreach_split hy_reach with hya | ⟨hya, _⟩ | ⟨hyb', _⟩
    · obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk a)
      exact (huniq y ⟨hyR, ConnectedComponent.sound hya⟩).trans (huniq a ⟨ha, rfl⟩).symm
    · obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk a)
      exact (huniq y ⟨hyR, ConnectedComponent.sound hya⟩).trans (huniq a ⟨ha, rfl⟩).symm
    · exfalso
      obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk b)
      exact hyb ((huniq y ⟨hyR, ConnectedComponent.sound hyb'⟩).trans (huniq b ⟨hb, rfl⟩).symm)
  · refine ⟨r₀, ⟨⟨hr₀_mem, hr₀_b⟩, ConnectedComponent.sound (hreach_F hr₀_reach).symm⟩, ?_⟩
    rintro y ⟨⟨hyR, hyb⟩, hyc⟩
    have hy_reach : (F ⊔ SimpleGraph.edge a b).Reachable y r₀ :=
      (ConnectedComponent.exact hyc).trans (hreach_F hr₀_reach)
    rcases hreach_split hy_reach with hyr₀ | ⟨_, hbr₀⟩ | ⟨hyb', _⟩
    · obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk r₀)
      exact (huniq y ⟨hyR, ConnectedComponent.sound hyr₀⟩).trans (huniq r₀ ⟨hr₀_mem, rfl⟩).symm
    · exfalso
      obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk b)
      exact hr₀_b ((huniq r₀ ⟨hr₀_mem, ConnectedComponent.sound hbr₀.symm⟩).trans
        (huniq b ⟨hb, rfl⟩).symm)
    · exfalso
      obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk b)
      exact hyb ((huniq y ⟨hyR, ConnectedComponent.sound hyb'⟩).trans (huniq b ⟨hb, rfl⟩).symm)

private lemma isRootedForest_sup_pathGraphOfList {V : Type*} :
    ∀ {w : List V} (_ : w.Nodup) {F : SimpleGraph V} {R : Set V}
      (_ : {x : V | x ∈ w} ⊆ R) (_ : F.IsRootedForest R),
      (F ⊔ pathGraphOfList w).IsRootedForest (R \ {x : V | x ∈ w.tail})
  | [], _, F, R, _, hF => by
    have hempty : {x : V | x ∈ ([] : List V).tail} = ∅ := by ext; simp
    rw [pathGraphOfList, sup_bot_eq, hempty, Set.sdiff_empty]
    exact hF
  | [_], _, F, R, _, hF => by
    have hempty : ∀ c : V, {x : V | x ∈ ([c] : List V).tail} = ∅ := fun _ ↦ by ext; simp
    rw [pathGraphOfList, sup_bot_eq, hempty, Set.sdiff_empty]
    exact hF
  | a :: b :: rest, hnd, F, R, hsub, hF => by
    have hnd_cons := List.nodup_cons.mp hnd
    have hsub_tail : {x : V | x ∈ b :: rest} ⊆ R := fun x hx ↦ hsub (List.mem_cons_of_mem a hx)
    have ih := isRootedForest_sup_pathGraphOfList hnd_cons.2 hsub_tail hF
    have ha_mem : a ∈ R \ {x : V | x ∈ (b :: rest).tail} :=
      ⟨hsub (List.mem_cons_self ..), fun ha_rest ↦ hnd_cons.1 (List.mem_cons_of_mem b ha_rest)⟩
    have hb_mem : b ∈ R \ {x : V | x ∈ (b :: rest).tail} :=
      ⟨hsub (List.mem_cons_of_mem a (List.mem_cons_self ..)),
        (List.nodup_cons.mp hnd_cons.2).1⟩
    have hab : a ≠ b := fun h ↦ hnd_cons.1 (h ▸ List.mem_cons_self ..)
    have hstep := isRootedForest_sup_edge_of_mem_roots ih ha_mem hb_mem hab
    have hgraph_eq : (F ⊔ pathGraphOfList (b :: rest)) ⊔ SimpleGraph.edge a b =
        F ⊔ pathGraphOfList (a :: b :: rest) := by
      rw [pathGraphOfList]
      ac_rfl
    have hset_eq : (R \ {x : V | x ∈ (b :: rest).tail}) \ {b} =
        R \ {x : V | x ∈ (a :: b :: rest).tail} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.tail_cons, List.mem_cons,
        Set.mem_singleton_iff]
      tauto
    rw [hgraph_eq, hset_eq] at hstep
    exact hstep

private lemma isTree_sup_pathGraphOfList {V : Type*} {w : List V} (hnd : w.Nodup)
    {u : V} (hu : w.head? = some u) {F : SimpleGraph V}
    (hF : F.IsRootedForest {x : V | x ∈ w}) :
    (F ⊔ pathGraphOfList w).IsTree := by
  cases w with
  | nil => simp at hu
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst a
    have _ : Nonempty V := ⟨u⟩
    have hrf := isRootedForest_sup_pathGraphOfList hnd (Set.Subset.refl _) hF
    have hset : {x : V | x ∈ u :: rest} \ {x : V | x ∈ (u :: rest).tail} = {u} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.tail_cons, List.mem_cons,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hxr, hnot⟩
        · rfl
        · exact (hnot hxr).elim
      · rintro rfl
        exact ⟨Or.inl rfl, (List.nodup_cons.mp hnd).1⟩
    rw [hset] at hrf
    refine ⟨Connected.mk fun x y ↦ ?_, hrf.1⟩
    have hreach_a : ∀ z : V, (F ⊔ pathGraphOfList (u :: rest)).Reachable z u := by
      intro z
      obtain ⟨r, ⟨hr_mem, hr_comp⟩, _⟩ :=
        hrf.2 ((F ⊔ pathGraphOfList (u :: rest)).connectedComponentMk z)
      rw [Set.mem_singleton_iff] at hr_mem
      subst hr_mem
      exact (ConnectedComponent.exact hr_comp).symm
    exact (hreach_a x).trans (hreach_a y).symm

private lemma walk_reachable_sdiff_of_no_adj {V : Type*} {T P : SimpleGraph V} :
    ∀ {a b : V} (p : T.Walk a b),
      (∀ c d, T.Adj c d → c ∈ p.support → d ∈ p.support → ¬ P.Adj c d) → (T \ P).Reachable a b := by
  intro a b p hnoP
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hadj : (T \ P).Adj x y := ⟨hxy, hnoP x y hxy (by simp) (by simp)⟩
    exact hadj.reachable.trans (ih fun c d hcd hc hd ↦
      hnoP c d hcd (List.mem_cons_of_mem x hc) (List.mem_cons_of_mem x hd))

private lemma isRootedForest_sdiff_uniquePath {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (T \ pathGraphOfList (hT.uniquePath u v).support).IsRootedForest
      {x : V | x ∈ (hT.uniquePath u v).support} := by
  classical
  let w := (hT.uniquePath u v).support
  let P := pathGraphOfList w
  let F := T \ P
  have hP_le : P ≤ T := pathGraphOfList_le_of_isPath (hT.uniquePath_isPath u v)
  refine ⟨hT.isAcyclic.anti sdiff_le, fun c ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quot.exists_rep c
  let q := hT.uniquePath x u
  have hu_mem_q : u ∈ q.support := Walk.end_mem_support q
  have hu_mem_w : u ∈ w := Walk.start_mem_support (hT.uniquePath u v)
  let S : Finset V := q.support.toFinset.filter (· ∈ w)
  have hS_ne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_mem_q, hu_mem_w⟩⟩
  obtain ⟨r, hrS, hr_min⟩ := S.exists_min_image
    (fun z ↦ if hz : z ∈ q.support then (q.takeUntil z hz).length else 0) hS_ne
  have hr_q : r ∈ q.support := List.mem_toFinset.mp (Finset.mem_filter.mp hrS).1
  have hr_w : r ∈ w := (Finset.mem_filter.mp hrS).2
  let q₁ := q.takeUntil r hr_q
  have hq₁_no_w : ∀ z ∈ q₁.support, z ≠ r → z ∉ w := by
    intro z hz hzr hzw
    have hz_q : z ∈ q.support := Walk.support_takeUntil_subset_support q hr_q hz
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz_q, hzw⟩
    have hle := hr_min z hzS
    simp only [hz_q, hr_q, ↓reduceDIte] at hle
    have hsplit := Walk.takeUntil_takeUntil q hr_q hz
    have hlen_sum : (q₁.takeUntil z hz).length + (q₁.dropUntil z hz).length = q₁.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hdrop_ne : ¬ (q₁.dropUntil z hz).Nil := Walk.not_nil_of_ne hzr
    have hdrop_pos : 0 < (q₁.dropUntil z hz).length := by
      cases hd : q₁.dropUntil z hz with
      | nil => exact (hdrop_ne (hd ▸ Walk.Nil.nil)).elim
      | cons _ _ => simp
    have heq_len : (q₁.takeUntil z hz).length = (q.takeUntil z hz_q).length :=
      congrArg Walk.length hsplit
    change q₁.length ≤ (q.takeUntil z hz_q).length at hle
    omega
  have hreach_xr : F.Reachable x r := by
    refine walk_reachable_sdiff_of_no_adj q₁ fun a b _ ha hb hPab ↦ ?_
    have hab_w := pathGraphOfList_adj_mem hPab
    rcases eq_or_ne a r with har_eq | har
    · subst har_eq
      have hbr : b ≠ a := (P.ne_of_adj hPab).symm
      exact hq₁_no_w b hb hbr hab_w.2
    · exact hq₁_no_w a ha har hab_w.1
  refine ⟨r, ⟨hr_w, ConnectedComponent.sound hreach_xr.symm⟩, ?_⟩
  rintro r' ⟨hr'_w, hr'_comp⟩
  have hreach_rr' : F.Reachable r' r :=
    (ConnectedComponent.exact hr'_comp).trans hreach_xr
  obtain ⟨p₁, hp₁_path⟩ := hreach_rr'.exists_isPath
  obtain ⟨p₂⟩ := pathGraphOfList_reachable_of_mem hr'_w hr_w
  let p₂_path := p₂.toPath.val
  have hp₂_isPath : p₂_path.IsPath := p₂.toPath.property
  let p₁T := p₁.mapLe (sdiff_le : F ≤ T)
  let p₂T := p₂_path.mapLe hP_le
  have hp₁T_isPath : p₁T.IsPath := (Walk.isPath_mapLe _).mpr hp₁_path
  have hp₂T_isPath : p₂T.IsPath := (Walk.isPath_mapLe _).mpr hp₂_isPath
  have hp_eq : p₁T = p₂T :=
    (hT.uniquePath_eq_of_isPath hp₁T_isPath).trans (hT.uniquePath_eq_of_isPath hp₂T_isPath).symm
  cases p₁ with
  | nil => rfl
  | @cons _ v₁ _ hay₁ rest₁ =>
    cases hp₂c : p₂_path with
    | nil =>
      have hlen := congrArg Walk.length hp_eq
      simp [p₁T, p₂T, hp₂c] at hlen
    | @cons _ v₂ _ haz₂ rest₂ =>
      have hsupp1 : rest₁.support[0]? = rest₂.support[0]? := by
        have hs := congrArg (fun l : List V ↦ l[1]?) (congrArg Walk.support hp_eq)
        simp only [p₁T, p₂T, hp₂c, Walk.mapLe, Walk.support_map, Walk.support_cons,
          List.map_id'' (Hom.ofLE_apply _), List.getElem?_cons_succ] at hs
        exact hs
      have hv_eq : v₁ = v₂ := by
        simpa [Walk.head_support] using hsupp1
      subst hv_eq
      exact (hay₁.2 haz₂).elim

private lemma finite_nodup_list_subset {V : Type*} :
    ∀ (m : ℕ) (S : Finset V),
      Finite {l : List V // l.Nodup ∧ l.length = m ∧ ∀ x ∈ l, x ∈ S}
  | 0, S =>
    Finite.of_injective (fun _ ↦ ()) fun ⟨l₁, _, h₁, _⟩ ⟨l₂, _, h₂, _⟩ _ ↦
      Subtype.ext ((List.length_eq_zero_iff.mp h₁).trans (List.length_eq_zero_iff.mp h₂).symm)
  | m + 1, S => by
    classical
    have _ : ∀ a : S, Finite {l : List V // l.Nodup ∧ l.length = m ∧ ∀ x ∈ l, x ∈ S.erase a.val} :=
      fun a ↦ finite_nodup_list_subset m (S.erase a.val)
    refine Finite.of_injective
      (f := fun l : {l : List V // l.Nodup ∧ l.length = m + 1 ∧ ∀ x ∈ l, x ∈ S} ↦
        (match hl : l.val with
        | [] => False.elim (by have h := l.property.2.1; rw [hl] at h; simp at h)
        | a :: rest =>
          have hnd_cons := List.nodup_cons.mp (hl ▸ l.property.1)
          have haS : a ∈ S := l.property.2.2 a (hl ▸ List.mem_cons_self ..)
          (⟨⟨a, haS⟩, ⟨rest, hnd_cons.2, by have h := l.property.2.1; rw [hl] at h; simpa using h,
            fun x hx ↦ Finset.mem_erase.mpr
              ⟨fun hxa ↦ by dsimp only at hxa; subst hxa; exact hnd_cons.1 hx,
                l.property.2.2 x (hl ▸ List.mem_cons_of_mem a hx)⟩⟩⟩ :
            Σ a : S, {r : List V // r.Nodup ∧ r.length = m ∧ ∀ x ∈ r, x ∈ S.erase a.val}))) ?_
    intro l₁ l₂ heq
    rcases l₁ with ⟨_ | ⟨a₁, r₁⟩, hnd₁, hlen₁, hsub₁⟩
    · simp at hlen₁
    rcases l₂ with ⟨_ | ⟨a₂, r₂⟩, hnd₂, hlen₂, hsub₂⟩
    · simp at hlen₂
    dsimp only at heq
    have ha : a₁ = a₂ := congrArg (fun p ↦ p.1.val) heq
    subst ha
    have hr : r₁ = r₂ := by
      have h2 := eq_of_heq (Sigma.ext_iff.mp heq).2
      exact congrArg Subtype.val h2
    subst hr
    rfl

private lemma natCard_nodup_list_subset {V : Type*} :
    ∀ (m : ℕ) (S : Finset V),
      Nat.card {l : List V // l.Nodup ∧ l.length = m ∧ ∀ x ∈ l, x ∈ S} =
        S.card.descFactorial m
  | 0, S => by
    let instU : Unique {l : List V // l.Nodup ∧ l.length = 0 ∧ ∀ x ∈ l, x ∈ S} :=
      { default := ⟨[], List.nodup_nil, rfl, fun _ h ↦ by simp at h⟩
        uniq := fun ⟨l, _, hlen, _⟩ ↦ Subtype.ext (List.length_eq_zero_iff.mp hlen) }
    rw [Nat.card_unique, Nat.descFactorial_zero]
  | m + 1, S => by
    classical
    let Fiber (a : S) :=
      {l : List V // l.Nodup ∧ l.length = m ∧ ∀ x ∈ l, x ∈ S.erase a.val}
    have _ : ∀ a : S, Finite (Fiber a) := fun a ↦ finite_nodup_list_subset m (S.erase a.val)
    have hsplit :
        (Σ a : S, Fiber a) ≃
          {l : List V // l.Nodup ∧ l.length = m + 1 ∧ ∀ x ∈ l, x ∈ S} := by
      refine Equiv.ofBijective
        (fun p ↦ ⟨p.1.val :: p.2.val, List.nodup_cons.mpr ⟨fun hmem ↦ by
          have hmem_erase := p.2.property.2.2 p.1.val hmem
          simp at hmem_erase, p.2.property.1⟩, by simp [p.2.property.2.1], fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact p.1.property
            · exact Finset.mem_of_mem_erase (p.2.property.2.2 x hxt)⟩) ⟨?_, ?_⟩
      · rintro ⟨a₁, l₁, hnd₁, hlen₁, hsub₁⟩ ⟨a₂, l₂, hnd₂, hlen₂, hsub₂⟩ heq
        have hlist := congrArg Subtype.val heq
        simp only [List.cons.injEq] at hlist
        have ha : a₁ = a₂ := Subtype.ext hlist.1
        subst ha
        have hl : l₁ = l₂ := hlist.2
        subst hl
        rfl
      · rintro ⟨l, hnd, hlen, hsub⟩
        cases l with
        | nil => simp at hlen
        | cons a rest =>
          have hnd_cons := List.nodup_cons.mp hnd
          have haS : a ∈ S := hsub a (List.mem_cons_self ..)
          have hlen' : rest.length = m := by
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact hlen
          refine ⟨⟨⟨a, haS⟩, ⟨rest, hnd_cons.2, hlen', fun x hx ↦ ?_⟩⟩, rfl⟩
          refine Finset.mem_erase.mpr ⟨?_, hsub x (List.mem_cons_of_mem a hx)⟩
          rintro rfl
          exact hnd_cons.1 hx
    rw [← Nat.card_congr hsplit, Nat.card_sigma]
    have hconst : ∀ a ∈ (Finset.univ : Finset S),
        Nat.card (Fiber a) = (S.card - 1).descFactorial m := by
      intro a _
      rw [natCard_nodup_list_subset m (S.erase a.val), Finset.card_erase_of_mem a.property]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul]
    rcases eq_or_ne S.card 0 with h0 | hpos
    · rw [h0, zero_mul, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.zero_lt_succ m)]
    · have hsucc := Nat.succ_descFactorial_succ (S.card - 1) m
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)] at hsucc
      exact hsucc.symm

private lemma natCard_backbone_list {V : Type*} [Fintype V]
    {u v : V} (huv : u ≠ v) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) :
    Nat.card {w : List V // w.Nodup ∧ w.length = ℓ + 1 ∧
        w.head? = some u ∧ w.getLast? = some v} =
      (Fintype.card V - 2).descFactorial (ℓ - 1) := by
  classical
  let S : Finset V := ((Finset.univ : Finset V).erase u).erase v
  have hScard : S.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  let m := ℓ - 1
  have hm : m + 1 = ℓ := Nat.sub_add_cancel hℓ1
  have heq :
      {l : List V // l.Nodup ∧ l.length = m ∧ ∀ x ∈ l, x ∈ S} ≃
        {w : List V // w.Nodup ∧ w.length = ℓ + 1 ∧
          w.head? = some u ∧ w.getLast? = some v} := by
    refine Equiv.ofBijective
      (fun l ↦ ⟨u :: (l.val ++ [v]), ?_, ?_, rfl, ?_⟩) ⟨?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, l.property.1, List.nodup_singleton v, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        refine ⟨fun hu_mem ↦ ?_, huv⟩
        have := l.property.2.2 u hu_mem
        simp [S] at this
      · intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        rintro rfl
        have := l.property.2.2 x hx
        simp [S] at this
    · simp [l.property.2.1, ← hm]
    · have hne_nil : l.val ++ [v] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      rw [List.getLast?_cons_of_ne_nil hne_nil,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    · rintro ⟨l₁, _, _, _⟩ ⟨l₂, _, _, _⟩ h
      have hlist := congrArg Subtype.val h
      simp only [List.cons.injEq, List.append_cancel_right_eq] at hlist
      exact Subtype.ext hlist.2
    · rintro ⟨w, hnd, hlen, hu, hv⟩
      cases w with
      | nil => simp at hu
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hu
        subst a
        have hrest_ne : rest ≠ [] := by
          rintro rfl
          simp at hlen
          omega
        have hv_rest : rest.getLast? = some v := by
          rwa [List.getLast?_cons_of_ne_nil hrest_ne] at hv
        have hdrop_eq : rest.dropLast ++ [v] = rest := by
          have hgl : rest.getLast hrest_ne = v := by
            rw [List.getLast?_eq_some_getLast hrest_ne, Option.some.injEq] at hv_rest
            exact hv_rest
          simpa [hgl] using List.dropLast_append_getLast hrest_ne
        have hnd_cons := List.nodup_cons.mp hnd
        have hnd_rest : (rest.dropLast ++ [v]).Nodup := by
          rw [hdrop_eq]
          exact hnd_cons.2
        have hnd_app := List.nodup_append.mp hnd_rest
        refine ⟨⟨rest.dropLast, hnd_app.1, ?_, fun x hx ↦ ?_⟩,
          Subtype.ext (by dsimp; rw [hdrop_eq])⟩
        · have hlen_rest : (rest.dropLast ++ [v]).length = ℓ := by
            rw [hdrop_eq]
            simp at hlen
            omega
          simp only [List.length_append, List.length_singleton] at hlen_rest
          omega
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩⟩
          · intro hxv
            exact hnd_app.2.2 x hx v (List.mem_singleton_self v) hxv
          · intro hxu
            subst hxu
            exact hnd_cons.1 (hdrop_eq ▸ List.mem_append_left _ hx)
  rw [← Nat.card_congr heq, natCard_nodup_list_subset m S, hScard]

/-- **Meir--Moon labeled tree distance enumeration (`Nat.card` form).**
On a finite vertex type `V` with `s = Fintype.card V ≥ 2`, distinct vertices `u ≠ v`, and
`1 ≤ ℓ ≤ s - 1`, the number of labeled trees `T` on `V` with `T.dist u v = ℓ` equals
`T_{s, ℓ + 1} * (s - 2).descFactorial (ℓ - 1)`, i.e.
`(ℓ + 1) * s ^ (s - ℓ - 2) * (s - 2).descFactorial (ℓ - 1)` when `ℓ + 1 < s` and
`(s - 2).descFactorial (ℓ - 1)` when `ℓ = s - 1`. -/
theorem natCard_isTree_dist_eq {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ Fintype.card V - 1) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.dist u v = ℓ} =
      (if ℓ + 1 < Fintype.card V then
        (ℓ + 1) * (Fintype.card V) ^ (Fintype.card V - ℓ - 2)
      else 1) * (Fintype.card V - 2).descFactorial (ℓ - 1) := by
  classical
  let s := Fintype.card V
  have hs2 : 2 ≤ s := by omega
  let W := {w : List V // w.Nodup ∧ w.length = ℓ + 1 ∧
    w.head? = some u ∧ w.getLast? = some v}
  let Fiber (w : W) := {F : SimpleGraph V // F.IsRootedForest {x : V | x ∈ w.val}}
  have hdist_sup : ∀ p : Σ w : W, Fiber w, (p.2.val ⊔ pathGraphOfList p.1.val).dist u v = ℓ := by
    intro p
    obtain ⟨q, hq_path, hq_len, _⟩ :=
      exists_isPath_pathGraphOfList_endpoints p.1.property.1 p.1.property.2.2.1 p.1.property.2.2.2
    let qT := q.mapLe (le_sup_right : pathGraphOfList p.1.val ≤ p.2.val ⊔ pathGraphOfList p.1.val)
    have hqT_path : qT.IsPath := (Walk.isPath_mapLe _).mpr hq_path
    have hT := isTree_sup_pathGraphOfList p.1.property.1 p.1.property.2.2.1 p.2.property
    rw [← hT.uniquePath_length_eq_dist u v, ← hT.uniquePath_eq_of_isPath hqT_path,
      Walk.length_mapLe, hq_len, p.1.property.2.1]
    omega
  have hsplit :
      (Σ w : W, Fiber w) ≃ {T : SimpleGraph V // T.IsTree ∧ T.dist u v = ℓ} := by
    refine Equiv.ofBijective
      (fun p ↦ ⟨p.2.val ⊔ pathGraphOfList p.1.val,
        isTree_sup_pathGraphOfList p.1.property.1 p.1.property.2.2.1 p.2.property, hdist_sup p⟩)
      ⟨?_, ?_⟩
    · rintro ⟨w₁, F₁, hF₁⟩ ⟨w₂, F₂, hF₂⟩ heq
      have hTeq : F₁ ⊔ pathGraphOfList w₁.val = F₂ ⊔ pathGraphOfList w₂.val :=
          congrArg Subtype.val heq
      let T := F₁ ⊔ pathGraphOfList w₁.val
      have hT : T.IsTree := isTree_sup_pathGraphOfList w₁.property.1 w₁.property.2.2.1 hF₁
      obtain ⟨p₁, hp₁_path, _, hp₁_supp⟩ :=
        exists_isPath_pathGraphOfList_endpoints w₁.property.1 w₁.property.2.2.1 w₁.property.2.2.2
      obtain ⟨p₂, hp₂_path, _, hp₂_supp⟩ :=
        exists_isPath_pathGraphOfList_endpoints w₂.property.1 w₂.property.2.2.1 w₂.property.2.2.2
      let p₁T := p₁.mapLe (le_sup_right : pathGraphOfList w₁.val ≤ T)
      let p₂T := p₂.mapLe (hTeq ▸ (le_sup_right : pathGraphOfList w₂.val ≤
        F₂ ⊔ pathGraphOfList w₂.val))
      have hp₁T_path : p₁T.IsPath := (Walk.isPath_mapLe _).mpr hp₁_path
      have hp₂T_path : p₂T.IsPath := (Walk.isPath_mapLe _).mpr hp₂_path
      have hp_walk_eq : p₁T = p₂T :=
        (hT.uniquePath_eq_of_isPath hp₁T_path).trans (hT.uniquePath_eq_of_isPath hp₂T_path).symm
      have hw_eq : w₁.val = w₂.val := by
        have hsupp_eq := congrArg Walk.support hp_walk_eq
        simpa [p₁T, p₂T, hp₁_supp, hp₂_supp] using hsupp_eq
      have hw_sub : w₁ = w₂ := Subtype.ext hw_eq
      subst hw_sub
      have hF₁_disj : Disjoint F₁ (pathGraphOfList w₁.val) := by
        rw [disjoint_iff]
        ext x y
        simp only [inf_adj, bot_adj, iff_false, not_and]
        intro hFxy hPxy
        have hmem := pathGraphOfList_adj_mem hPxy
        have hroot := hF₁.rootOf_eq_of_adj hFxy
        have hr1 := hF₁.rootOf_eq_of_mem_roots hmem.1
        have hr2 := hF₁.rootOf_eq_of_mem_roots hmem.2
        exact (pathGraphOfList w₁.val).ne_of_adj hPxy (hr1.symm.trans (hroot.trans hr2))
      have hF₂_disj : Disjoint F₂ (pathGraphOfList w₁.val) := by
        rw [disjoint_iff]
        ext x y
        simp only [inf_adj, bot_adj, iff_false, not_and]
        intro hFxy hPxy
        have hmem := pathGraphOfList_adj_mem hPxy
        have hroot := hF₂.rootOf_eq_of_adj hFxy
        have hr1 := hF₂.rootOf_eq_of_mem_roots hmem.1
        have hr2 := hF₂.rootOf_eq_of_mem_roots hmem.2
        exact (pathGraphOfList w₁.val).ne_of_adj hPxy (hr1.symm.trans (hroot.trans hr2))
      have hF_eq : F₁ = F₂ := by
        have h1 : (F₁ ⊔ pathGraphOfList w₁.val) \ pathGraphOfList w₁.val = F₁ :=
          hF₁_disj.sup_sdiff_cancel_right
        have h2 : (F₂ ⊔ pathGraphOfList w₁.val) \ pathGraphOfList w₁.val = F₂ :=
          hF₂_disj.sup_sdiff_cancel_right
        rw [← h1, ← h2, hTeq]
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hF_eq))
    · rintro ⟨T, hT, hdist⟩
      let p := hT.uniquePath u v
      have hp_path : p.IsPath := hT.uniquePath_isPath u v
      have hp_len : p.length = ℓ := (hT.uniquePath_length_eq_dist u v).trans hdist
      have hw_nd : p.support.Nodup := hp_path.support_nodup
      have hw_len : p.support.length = ℓ + 1 := by
        rw [Walk.length_support, hp_len]
      have hw_head : p.support.head? = some u := by
        cases p <;> rfl
      have hw_last : p.support.getLast? = some v := by
        rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil p), Walk.getLast_support]
      have hP_le : pathGraphOfList p.support ≤ T := pathGraphOfList_le_of_isPath hp_path
      refine ⟨⟨⟨p.support, hw_nd, hw_len, hw_head, hw_last⟩,
        ⟨T \ pathGraphOfList p.support, isRootedForest_sdiff_uniquePath hT u v⟩⟩, ?_⟩
      exact Subtype.ext (sdiff_sup_cancel hP_le)
  have hW_fin : Finite W := by
    have _ : Finite {l : List V // l.Nodup ∧ l.length = ℓ + 1 ∧
        ∀ x ∈ l, x ∈ (Finset.univ : Finset V)} :=
      finite_nodup_list_subset (ℓ + 1) Finset.univ
    refine Finite.of_injective
      (fun w : W ↦ (⟨w.val, w.property.1, w.property.2.1, fun x _ ↦ Finset.mem_univ x⟩ :
        {l : List V // l.Nodup ∧ l.length = ℓ + 1 ∧ ∀ x ∈ l, x ∈ (Finset.univ : Finset V)})) ?_
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    injection heq with h1
    subst h1
    rfl
  let _ := Fintype.ofFinite W
  rw [← Nat.card_congr hsplit, Nat.card_sigma]
  have hconst : ∀ w ∈ (Finset.univ : Finset W),
      Nat.card (Fiber w) =
        if ℓ + 1 < Fintype.card V then
          (ℓ + 1) * (Fintype.card V) ^ (Fintype.card V - ℓ - 2)
        else 1 := by
    intro w _
    have hset_eq : {x : V | x ∈ w.val} = (w.val.toFinset : Set V) := by
      ext x
      simp
    have hcard_w : w.val.toFinset.card = ℓ + 1 := by
      rw [List.toFinset_card_of_nodup w.property.1, w.property.2.1]
    have hrf := natCard_isRootedForest w.val.toFinset (by omega)
    rw [← hset_eq] at hrf
    change Nat.card (Fiber w) = _
    rw [hrf]
    generalize w.val.toFinset.card = kw at hcard_w ⊢
    subst hcard_w
    have hexp : Fintype.card V - (ℓ + 1) - 1 = Fintype.card V - ℓ - 2 := by omega
    rw [hexp]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, natCard_backbone_list huv hℓ1, smul_eq_mul, mul_comm]

/-- Meir--Moon labeled tree distance enumeration (`Set.ncard` form). -/
theorem ncard_setOf_isTree_dist_eq {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ Fintype.card V - 1) :
    {T : SimpleGraph V | T.IsTree ∧ T.dist u v = ℓ}.ncard =
      (if ℓ + 1 < Fintype.card V then
        (ℓ + 1) * (Fintype.card V) ^ (Fintype.card V - ℓ - 2)
      else 1) * (Fintype.card V - 2).descFactorial (ℓ - 1) := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_dist_eq huv hℓ1 hℓs

/-- The Meir--Moon uniform labeled tree shortest-path-length probability on `s`-vertex trees:
`((ℓ + 1) / s ^ ℓ) * ((s - 2)! / (s - ℓ - 1)!)`. -/
noncomputable def meirMoonTreeDistProb (s ℓ : ℕ) : ℝ :=
  (((ℓ + 1 : ℕ) : ℝ) / (s : ℝ) ^ ℓ) *
    (((s - 2).factorial : ℝ) / ((s - ℓ - 1).factorial : ℝ))

/-- Definitional unfolding of `SimpleGraph.meirMoonTreeDistProb`. -/
theorem meirMoonTreeDistProb_def (s ℓ : ℕ) :
    meirMoonTreeDistProb s ℓ =
      (((ℓ + 1 : ℕ) : ℝ) / (s : ℝ) ^ ℓ) *
        (((s - 2).factorial : ℝ) / ((s - ℓ - 1).factorial : ℝ)) := by
  rfl

private lemma descFactorial_mul_factorial_eq (n : ℕ) :
    ∀ k : ℕ, k ≤ n → n.descFactorial k * (n - k)! = n !
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k ≤ n := by omega
    rw [Nat.descFactorial_succ]
    have hfac : (n - k)! = (n - k) * (n - (k + 1))! := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
    calc
      (n - k) * n.descFactorial k * (n - (k + 1))!
        = n.descFactorial k * ((n - k) * (n - (k + 1))!) := by ring
      _ = n.descFactorial k * (n - k)! := by rw [← hfac]
      _ = n ! := descFactorial_mul_factorial_eq n k hk'

/-- Dividing the count of labeled trees on `V` (`s = Fintype.card V ≥ 2`) with `T.dist u v = ℓ`
(`u ≠ v`, `1 ≤ ℓ ≤ s - 1`) by Cayley's total labeled tree count `s ^ (s - 2)` yields
`SimpleGraph.meirMoonTreeDistProb s ℓ`. -/
theorem natCard_isTree_dist_eq_div_natCard_isTree {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ Fintype.card V - 1) :
    (Nat.card {T : SimpleGraph V // T.IsTree ∧ T.dist u v = ℓ} : ℝ) /
        (Nat.card {T : SimpleGraph V // T.IsTree} : ℝ) =
      meirMoonTreeDistProb (Fintype.card V) ℓ := by
  let s := Fintype.card V
  have hs2 : 2 ≤ s := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [natCard_isTree_dist_eq huv hℓ1 hℓs, natCard_isTree V, Nat.card_eq_fintype_card,
    meirMoonTreeDistProb_def]
  have hdesc :
      ((s - 2).descFactorial (ℓ - 1) : ℝ) =
        ((s - 2).factorial : ℝ) / ((s - ℓ - 1).factorial : ℝ) := by
    have hmul := descFactorial_mul_factorial_eq (s - 2) (ℓ - 1) (by omega)
    rw [show s - 2 - (ℓ - 1) = s - ℓ - 1 by omega] at hmul
    have hmul_real :
        ((s - 2).descFactorial (ℓ - 1) : ℝ) * ((s - ℓ - 1).factorial : ℝ) =
          ((s - 2).factorial : ℝ) := by
      exact_mod_cast hmul
    have hfac_ne : ((s - ℓ - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact eq_div_of_mul_eq hfac_ne hmul_real
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (((if ℓ + 1 < s then (ℓ + 1) * s ^ (s - ℓ - 2) else 1) *
      (s - 2).descFactorial (ℓ - 1) : ℕ) : ℝ) / ((s ^ (s - 2) : ℕ) : ℝ) =
    (((ℓ + 1 : ℕ) : ℝ) / (s : ℝ) ^ ℓ) *
      (((s - 2).factorial : ℝ) / ((s - ℓ - 1).factorial : ℝ))
  push_cast
  rw [hdesc]
  split_ifs with hlt
  · have hs2' : 2 ≤ Fintype.card V := hs2
    have hexp_eq : Fintype.card V - ℓ - 2 + ℓ = Fintype.card V - 2 := by omega
    have hpow_split : (s : ℝ) ^ (s - 2) = (s : ℝ) ^ (s - ℓ - 2) * (s : ℝ) ^ ℓ := by
      change (Fintype.card V : ℝ) ^ (Fintype.card V - 2) =
        (Fintype.card V : ℝ) ^ (Fintype.card V - ℓ - 2) * (Fintype.card V : ℝ) ^ ℓ
      rw [← pow_add, hexp_eq]
    rw [hpow_split, div_eq_iff (mul_ne_zero (pow_ne_zero _ hs_ne) (pow_ne_zero _ hs_ne))]
    have hinv : (s : ℝ) ^ ℓ * ((s : ℝ)⁻¹) ^ ℓ = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hs_ne, one_pow]
    simp only [div_eq_mul_inv]
    calc
      ((ℓ : ℝ) + 1) * (s : ℝ) ^ (s - ℓ - 2) *
          (((s - 2).factorial : ℝ) * ((s - ℓ - 1).factorial : ℝ)⁻¹)
        = ((ℓ : ℝ) + 1) * (s : ℝ) ^ (s - ℓ - 2) *
            (((s - 2).factorial : ℝ) * ((s - ℓ - 1).factorial : ℝ)⁻¹) *
            ((s : ℝ) ^ ℓ * ((s : ℝ)⁻¹) ^ ℓ) := by rw [hinv, mul_one]
      _ = ((ℓ : ℝ) + 1) * ((s : ℝ)⁻¹) ^ ℓ *
            (((s - 2).factorial : ℝ) * ((s - ℓ - 1).factorial : ℝ)⁻¹) *
            ((s : ℝ) ^ (s - ℓ - 2) * (s : ℝ) ^ ℓ) := by ring
      _ = ((ℓ : ℝ) + 1) * ((s : ℝ) ^ ℓ)⁻¹ *
            (((s - 2).factorial : ℝ) * ((s - ℓ - 1).factorial : ℝ)⁻¹) *
            ((s : ℝ) ^ (s - ℓ - 2) * (s : ℝ) ^ ℓ) := by rw [inv_pow]
  · have hs2' : 2 ≤ Fintype.card V := hs2
    have hℓ_eq : ℓ + 1 = Fintype.card V := by omega
    have hpow_eq : (s : ℝ) ^ ℓ = (s : ℝ) * (s : ℝ) ^ (s - 2) := by
      change (Fintype.card V : ℝ) ^ ℓ =
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card V - 2)
      have hexp : ℓ = (Fintype.card V - 2) + 1 := by omega
      rw [hexp, pow_succ']
    have hℓ1_cast : (ℓ : ℝ) + 1 = (s : ℝ) := by
      exact_mod_cast hℓ_eq
    rw [hpow_eq, hℓ1_cast, div_mul_eq_div_div, div_self hs_ne, one_div]
    ring

end MeirMoonDistance

/-! ### 3. Concrete Finite Witnesses -/

section Witnesses

/-- On `Fin 3`, there are `2 * 3^(3 - 2 - 1) = 2` rooted forests with root set `{0, 1}`. -/
theorem natCard_isRootedForest_fin_three_two_witness :
    Nat.card {F : SimpleGraph (Fin 3) //
        F.IsRootedForest (({0, 1} : Finset (Fin 3)) : Set (Fin 3))} =
      2 := by
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [natCard_isRootedForest _ (by omega), hcard]
  have hcard3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hcard3]
  norm_num

/-- On `Fin 3`, there are `2` labeled trees with `T.dist 0 1 = 1` and `1` labeled tree with
`T.dist 0 1 = 2`. -/
theorem natCard_isTree_dist_eq_fin_three_witness :
    Nat.card {T : SimpleGraph (Fin 3) // T.IsTree ∧ T.dist (0 : Fin 3) 1 = 1} = 2 ∧
      Nat.card {T : SimpleGraph (Fin 3) // T.IsTree ∧ T.dist (0 : Fin 3) 1 = 2} = 1 := by
  refine ⟨?_, ?_⟩
  · rw [natCard_isTree_dist_eq (u := (0 : Fin 3)) (v := 1) (ℓ := 1)
      (by decide) (by decide) (by decide)]
    norm_num [Nat.descFactorial]
  · rw [natCard_isTree_dist_eq (u := (0 : Fin 3)) (v := 1) (ℓ := 2)
      (by decide) (by decide) (by decide)]
    norm_num [Nat.descFactorial]

end Witnesses

end SimpleGraph
