module

public import PaperLib.Combinatorics.MixedGraph.MixedCage

/-!
# Girth-Five Mixed Moore Bounds and Sharpness Witnesses

This module establishes refined lower bounds on the vertex order of $[z, r; 5]$-mixed graphs and
$[z, r; 5]$-mixed cages when `0 < z`, together with a sharpness witness on $C_5 \boxtimes K_2$
showing that the naive mixed Moore bound $r^2 + r + 4z + 1$ requires the regime hypothesis
$4z \le r + 2$:

1. **Universal girth-five lower bound `r ^ 2 + 2 * r + 3`**:
   by decomposing around a base vertex $v$ into $\{v\}$, its digon neighborhood $S_1$, its
   distance-$2$ digon neighborhood $S_2$, its out-arc neighborhood $A^+$, its in-arc neighborhood
   $A^-$, and the sets $F^+ = N_E(w^+) \setminus A^+$ and $F^- = N_E(w^-) \setminus A^-$ for
   chosen $w^+ \in A^+$ and $w^- \in A^-$, every nonempty finite $(z, r)$-mixed regular graph with
   `0 < z` and `5 ≤ X.mixedEgirth` has at least `r ^ 2 + 2 * r + 3` vertices.
2. **Conditional mixed Moore bound `r ^ 2 + r + 4 * z + 1` for `4 * z ≤ r + 2`**:
   whenever `4 * z ≤ r + 2`, the inequality `r ^ 2 + r + 4 * z + 1 ≤ r ^ 2 + 2 * r + 3` yields
   `r ^ 2 + r + 4 * z + 1 ≤ Fintype.card V` and
   `r ^ 2 + r + 4 * z + 1 ≤ mixedCageOrder z r 5`.
3. **Boundary witness at `[2, 1; 5]`**:
   the mixed graph on `Fin 5 × Fin 2` whose digons form disjoint edges within each fiber
   `{i} × Fin 2` and whose arcs connect `(i, a)` to `(i + 1, b)` is a `[2, 1; 5]`-mixed graph of
   order `10`, proving `ExistsMixedRegularGirthOfOrder 2 1 5 10` and
   `mixedCageOrder 2 1 5 ≤ 10 < 1 ^ 2 + 1 + 4 * 2 + 1`.

## Main declarations

- `MixedGraph.IsMixedRegular.card_ge_sq_add_two_mul_add_three_of_five_le_mixedEgirth`
- `MixedGraph.IsMixedRegularOfGirth.card_ge_sq_add_two_mul_add_three`
- `MixedGraph.sq_add_two_mul_add_three_le_mixedCageOrder`
- `MixedGraph.IsMixedRegular.card_ge_sq_add_add_four_mul_add_one_of_five_le_mixedEgirth`
- `MixedGraph.IsMixedRegularOfGirth.card_ge_sq_add_add_four_mul_add_one`
- `MixedGraph.sq_add_add_four_mul_add_one_le_mixedCageOrder`
- `MixedGraph.exists_mixedRegularOfGirth_two_one_five_ten`
- `MixedGraph.mixedCageOrder_two_one_five_le_ten`

## References

- G. Araujo-Pardo, C. Hernández-Cruz, and J. J. Montellano-Ballesteros, *Mixed cages*,
  Graphs and Combinatorics **35** (2019), no. 5, 989--999.
- C. Dalfó, M. A. Fiol, and N. López, *Sequence mixed graphs*,
  Discrete Applied Mathematics **219** (2017), 110--116.
- J. Tuite and G. Erskine, *On total regularity of mixed graphs with order close to the Moore
  bound*, Graphs and Combinatorics **38** (2022), no. 4, 143.
* Gabriela Araujo-Pardo, Lydia Mirabel Mendoza-Cadena, *A Note on Mixed Cages of Girth 5*,
  arXiv:2503.17152 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function TauCeti

namespace MixedGraph

/-! ### 1. Universal Girth-Five Lower Bound `r ^ 2 + 2 * r + 3` and Conditional Moore Bound -/

section GirthFiveBounds

variable {V : Type*}

private lemma arc_ne {X : MixedGraph V} {a b : V} (h : X.arc a b) : a ≠ b :=
  fun hEq ↦ X.arc_asymm h (hEq ▸ h)

private def mkMixedWalk3 {X : MixedGraph V} {a b c : V}
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c) (e₃ : X.toDigraph.Adj c a) :
    ArrowWalk X.toDigraph.AdjHom a a :=
  (((ArrowWalk.nil a).cons ⟨e₁⟩).cons ⟨e₂⟩).cons ⟨e₃⟩

private lemma not_mixed_triangle {X : MixedGraph V} (hg : 5 ≤ X.mixedEgirth)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c) (e₃ : X.toDigraph.Adj c a) : False := by
  let w := mkMixedWalk3 e₁ e₂ e₃
  have hlen : w.length = 3 := rfl
  have hw : X.IsMixedCycle w := by
    rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def, hlen]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    change ([b, c, a] : List V).Nodup
    simp [hab.symm, hbc, hca]
  have hle := hg.trans hw.mixedEgirth_le_length
  rw [hlen] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

private def mkMixedWalk4 {X : MixedGraph V} {a b c d : V}
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c)
    (e₃ : X.toDigraph.Adj c d) (e₄ : X.toDigraph.Adj d a) :
    ArrowWalk X.toDigraph.AdjHom a a :=
  ((((ArrowWalk.nil a).cons ⟨e₁⟩).cons ⟨e₂⟩).cons ⟨e₃⟩).cons ⟨e₄⟩

private lemma not_mixed_quad {X : MixedGraph V} (hg : 5 ≤ X.mixedEgirth)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e₁ : X.toDigraph.Adj a b) (e₂ : X.toDigraph.Adj b c)
    (e₃ : X.toDigraph.Adj c d) (e₄ : X.toDigraph.Adj d a) : False := by
  let w := mkMixedWalk4 e₁ e₂ e₃ e₄
  have hlen : w.length = 4 := rfl
  have hw : X.IsMixedCycle w := by
    rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def, hlen]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    change ([b, c, d, a] : List V).Nodup
    simp [hbc, hbd, hab.symm, hcd, hac.symm, had.symm]
  have hle := hg.trans hw.mixedEgirth_le_length
  rw [hlen] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

private lemma card_sdiff_neighborFinset_ge [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableEq V] {w : V} {A : Finset V} {z r : ℕ}
    (hdeg : X.digonDegree w = r) (hwA : w ∈ A) (hA : A.card = z) :
    r - (z - 1) ≤ ((X.digon.neighborFinset w) \ A).card := by
  have hsum : ((X.digon.neighborFinset w) \ A).card +
      ((X.digon.neighborFinset w) ∩ A).card = (X.digon.neighborFinset w).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hncard : (X.digon.neighborFinset w).card = r :=
    (X.digon.card_neighborFinset_eq_degree w).trans ((X.digonDegree_def w).symm.trans hdeg)
  have hsub : (X.digon.neighborFinset w) ∩ A ⊆ A.erase w := by
    intro y hy
    obtain ⟨hwy, hyA⟩ := Finset.mem_inter.mp hy
    have hadj : X.digon.Adj w y := (X.digon.mem_neighborFinset w y).mp hwy
    exact Finset.mem_erase.mpr ⟨hadj.ne', hyA⟩
  have hinter : ((X.digon.neighborFinset w) ∩ A).card ≤ z - 1 := by
    calc ((X.digon.neighborFinset w) ∩ A).card
      _ ≤ (A.erase w).card := Finset.card_le_card hsub
      _ = A.card - 1 := Finset.card_erase_of_mem hwA
      _ = z - 1 := by rw [hA]
  omega

/-- Every nonempty finite `(z, r)`-mixed regular graph `X` with `0 < z` and `5 ≤ X.mixedEgirth`
has at least `r ^ 2 + 2 * r + 3` vertices. -/
theorem IsMixedRegular.card_ge_sq_add_two_mul_add_three_of_five_le_mixedEgirth
    [Fintype V] [Nonempty V] {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {z r : ℕ} (h : X.IsMixedRegular z r) (hz : 0 < z) (hg : 5 ≤ X.mixedEgirth) :
    r ^ 2 + 2 * r + 3 ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let S0 : Finset V := {v}
  let S1 : Finset V := X.digon.neighborFinset v
  let W : V → Finset V := fun u ↦ (X.digon.neighborFinset u).erase v
  let S2 : Finset V := S1.biUnion W
  let Aplus : Finset V := Finset.univ.filter (X.arc v)
  let Aminus : Finset V := Finset.univ.filter (fun u ↦ X.arc u v)
  have hd01 : Disjoint S0 S1 := by
    refine Finset.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
    rw [Finset.mem_singleton] at hx0
    subst hx0
    exact X.digon.loopless.irrefl x ((X.digon.mem_neighborFinset x x).mp hx1)
  have hd02 : Disjoint S0 S2 := by
    refine Finset.disjoint_left.mpr fun x hx0 hx2 ↦ ?_
    rw [Finset.mem_singleton] at hx0
    subst hx0
    obtain ⟨_, _, hxu⟩ := Finset.mem_biUnion.mp hx2
    exact (Finset.mem_erase.mp hxu).1 rfl
  have hd0p : Disjoint S0 Aplus := by
    refine Finset.disjoint_left.mpr fun x hx0 hxp ↦ ?_
    rw [Finset.mem_singleton] at hx0
    subst hx0
    have ha : X.arc x x := (Finset.mem_filter.mp hxp).2
    exact X.arc_asymm ha ha
  have hd0m : Disjoint S0 Aminus := by
    refine Finset.disjoint_left.mpr fun x hx0 hxm ↦ ?_
    rw [Finset.mem_singleton] at hx0
    subst hx0
    have ha : X.arc x x := (Finset.mem_filter.mp hxm).2
    exact X.arc_asymm ha ha
  have hd12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    obtain ⟨u, hu1, hyu⟩ := Finset.mem_biUnion.mp hy2
    have hvy : X.digon.Adj v y := (X.digon.mem_neighborFinset v y).mp hy1
    have hvu : X.digon.Adj v u := (X.digon.mem_neighborFinset v u).mp hu1
    have huy : X.digon.Adj u y := (X.digon.mem_neighborFinset u y).mp (Finset.mem_erase.mp hyu).2
    exact not_mixed_triangle hg hvu.ne huy.ne hvy.ne' (.inl hvu) (.inl huy) (.inl hvy.symm)
  have hd1p : Disjoint S1 Aplus := by
    refine Finset.disjoint_left.mpr fun y hy1 hyp ↦ ?_
    exact X.disjoint_digon_arc ((X.digon.mem_neighborFinset v y).mp hy1)
      (Finset.mem_filter.mp hyp).2
  have hd1m : Disjoint S1 Aminus := by
    refine Finset.disjoint_left.mpr fun y hy1 hym ↦ ?_
    exact X.disjoint_digon_arc ((X.digon.mem_neighborFinset v y).mp hy1).symm
      (Finset.mem_filter.mp hym).2
  have hd2p : Disjoint S2 Aplus := by
    refine Finset.disjoint_left.mpr fun y hy2 hyp ↦ ?_
    obtain ⟨u, hu1, hyu⟩ := Finset.mem_biUnion.mp hy2
    have hvu : X.digon.Adj v u := (X.digon.mem_neighborFinset v u).mp hu1
    obtain ⟨hyv, huy'⟩ := Finset.mem_erase.mp hyu
    have huy : X.digon.Adj u y := (X.digon.mem_neighborFinset u y).mp huy'
    have hvy : X.arc v y := (Finset.mem_filter.mp hyp).2
    exact not_mixed_triangle hg hyv.symm huy.ne' hvu.ne'
      (.inr hvy) (.inl huy.symm) (.inl hvu.symm)
  have hd2m : Disjoint S2 Aminus := by
    refine Finset.disjoint_left.mpr fun y hy2 hym ↦ ?_
    obtain ⟨u, hu1, hyu⟩ := Finset.mem_biUnion.mp hy2
    have hvu : X.digon.Adj v u := (X.digon.mem_neighborFinset v u).mp hu1
    obtain ⟨hyv, huy'⟩ := Finset.mem_erase.mp hyu
    have huy : X.digon.Adj u y := (X.digon.mem_neighborFinset u y).mp huy'
    have hyv_arc : X.arc y v := (Finset.mem_filter.mp hym).2
    exact not_mixed_triangle hg hvu.ne huy.ne hyv
      (.inl hvu) (.inl huy) (.inr hyv_arc)
  have hdpm : Disjoint Aplus Aminus := by
    refine Finset.disjoint_left.mpr fun y hyp hym ↦ ?_
    exact X.arc_asymm (Finset.mem_filter.mp hyp).2 (Finset.mem_filter.mp hym).2
  have hpair2 : (S1 : Set V).PairwiseDisjoint W := by
    intro u₁ hu₁ u₂ hu₂ hu12
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    have hvu₁ : X.digon.Adj v u₁ := (X.digon.mem_neighborFinset v u₁).mp hu₁
    have hvu₂ : X.digon.Adj v u₂ := (X.digon.mem_neighborFinset v u₂).mp hu₂
    obtain ⟨hyv, hu₁y'⟩ := Finset.mem_erase.mp hy₁
    have hu₁y : X.digon.Adj u₁ y := (X.digon.mem_neighborFinset u₁ y).mp hu₁y'
    have hu₂y : X.digon.Adj u₂ y :=
      (X.digon.mem_neighborFinset u₂ y).mp (Finset.mem_erase.mp hy₂).2
    exact not_mixed_quad hg hvu₁.ne hyv.symm hvu₂.ne hu₁y.ne hu12 hu₂y.ne'
      (.inl hvu₁) (.inl hu₁y) (.inl hu₂y.symm) (.inl hvu₂.symm)
  have hc0 : S0.card = 1 := Finset.card_singleton v
  have hc1 : S1.card = r :=
    (X.digon.card_neighborFinset_eq_degree v).trans
      ((X.digonDegree_def v).symm.trans (h.digonDegree_eq v))
  have hcW : ∀ u ∈ S1, (W u).card = r - 1 := by
    intro u hu
    have hmem : v ∈ X.digon.neighborFinset u :=
      (X.digon.mem_neighborFinset u v).mpr ((X.digon.mem_neighborFinset v u).mp hu).symm
    rw [Finset.card_erase_of_mem hmem, X.digon.card_neighborFinset_eq_degree u,
      ← X.digonDegree_def u, h.digonDegree_eq u]
  have hc2 : S2.card = r * (r - 1) := by
    rw [Finset.card_biUnion hpair2, Finset.sum_congr rfl hcW, Finset.sum_const, hc1, smul_eq_mul]
  have hcp : Aplus.card = z := by
    have heq : Aplus = Finset.univ.filter (fun u ↦ X.arc v u) := by
      ext u; simp [Aplus]
    rw [heq, ← outArcDegree_def, h.outArcDegree_eq v]
  have hcm : Aminus.card = z := by
    rw [← inArcDegree_def, h.inArcDegree_eq v]
  have hAp_ne : Aplus.Nonempty := Finset.card_pos.mp (hcp.symm ▸ hz)
  have hAm_ne : Aminus.Nonempty := Finset.card_pos.mp (hcm.symm ▸ hz)
  obtain ⟨wplus, hwplus⟩ := hAp_ne
  obtain ⟨wminus, hwminus⟩ := hAm_ne
  have hvwp : X.arc v wplus := (Finset.mem_filter.mp hwplus).2
  have hwmv : X.arc wminus v := (Finset.mem_filter.mp hwminus).2
  let Fplus : Finset V := (X.digon.neighborFinset wplus) \ Aplus
  let Fminus : Finset V := (X.digon.neighborFinset wminus) \ Aminus
  have hdp0 : Disjoint Fplus S0 := by
    refine Finset.disjoint_left.mpr fun y hyp hy0 ↦ ?_
    rw [Finset.mem_singleton] at hy0
    subst hy0
    have hwpy : X.digon.Adj wplus y :=
      (X.digon.mem_neighborFinset wplus y).mp (Finset.mem_sdiff.mp hyp).1
    exact X.disjoint_digon_arc hwpy.symm hvwp
  have hdp1 : Disjoint Fplus S1 := by
    refine Finset.disjoint_left.mpr fun y hyp hy1 ↦ ?_
    have hwpy : X.digon.Adj wplus y :=
      (X.digon.mem_neighborFinset wplus y).mp (Finset.mem_sdiff.mp hyp).1
    have hvy : X.digon.Adj v y := (X.digon.mem_neighborFinset v y).mp hy1
    exact not_mixed_triangle hg (arc_ne hvwp) hwpy.ne hvy.ne'
      (.inr hvwp) (.inl hwpy) (.inl hvy.symm)
  have hdp2 : Disjoint Fplus S2 := by
    refine Finset.disjoint_left.mpr fun y hyp hy2 ↦ ?_
    have hwpy : X.digon.Adj wplus y :=
      (X.digon.mem_neighborFinset wplus y).mp (Finset.mem_sdiff.mp hyp).1
    obtain ⟨u, hu1, hyu⟩ := Finset.mem_biUnion.mp hy2
    have hvu : X.digon.Adj v u := (X.digon.mem_neighborFinset v u).mp hu1
    obtain ⟨hyv, huy'⟩ := Finset.mem_erase.mp hyu
    have huy : X.digon.Adj u y := (X.digon.mem_neighborFinset u y).mp huy'
    have hwpu : wplus ≠ u := fun hEq ↦ X.disjoint_digon_arc (hEq ▸ hvu) hvwp
    exact not_mixed_quad hg (arc_ne hvwp) hyv.symm hvu.ne hwpy.ne hwpu huy.ne'
      (.inr hvwp) (.inl hwpy) (.inl huy.symm) (.inl hvu.symm)
  have hdpp : Disjoint Fplus Aplus := Finset.sdiff_disjoint
  have hdpm' : Disjoint Fplus Aminus := by
    refine Finset.disjoint_left.mpr fun y hyp hym ↦ ?_
    have hwpy : X.digon.Adj wplus y :=
      (X.digon.mem_neighborFinset wplus y).mp (Finset.mem_sdiff.mp hyp).1
    have hyv_arc : X.arc y v := (Finset.mem_filter.mp hym).2
    exact not_mixed_triangle hg (arc_ne hvwp) hwpy.ne (arc_ne hyv_arc)
      (.inr hvwp) (.inl hwpy) (.inr hyv_arc)
  have hdm0 : Disjoint Fminus S0 := by
    refine Finset.disjoint_left.mpr fun y hym hy0 ↦ ?_
    rw [Finset.mem_singleton] at hy0
    subst hy0
    have hwmy : X.digon.Adj wminus y :=
      (X.digon.mem_neighborFinset wminus y).mp (Finset.mem_sdiff.mp hym).1
    exact X.disjoint_digon_arc hwmy hwmv
  have hdm1 : Disjoint Fminus S1 := by
    refine Finset.disjoint_left.mpr fun y hym hy1 ↦ ?_
    have hwmy : X.digon.Adj wminus y :=
      (X.digon.mem_neighborFinset wminus y).mp (Finset.mem_sdiff.mp hym).1
    have hvy : X.digon.Adj v y := (X.digon.mem_neighborFinset v y).mp hy1
    exact not_mixed_triangle hg hvy.ne hwmy.ne' (arc_ne hwmv)
      (.inl hvy) (.inl hwmy.symm) (.inr hwmv)
  have hdm2 : Disjoint Fminus S2 := by
    refine Finset.disjoint_left.mpr fun y hym hy2 ↦ ?_
    have hwmy : X.digon.Adj wminus y :=
      (X.digon.mem_neighborFinset wminus y).mp (Finset.mem_sdiff.mp hym).1
    obtain ⟨u, hu1, hyu⟩ := Finset.mem_biUnion.mp hy2
    have hvu : X.digon.Adj v u := (X.digon.mem_neighborFinset v u).mp hu1
    obtain ⟨hyv, huy'⟩ := Finset.mem_erase.mp hyu
    have huy : X.digon.Adj u y := (X.digon.mem_neighborFinset u y).mp huy'
    have huwm : u ≠ wminus := fun hEq ↦ X.disjoint_digon_arc (hEq ▸ hvu).symm hwmv
    exact not_mixed_quad hg hvu.ne hyv.symm (arc_ne hwmv).symm huy.ne huwm hwmy.ne'
      (.inl hvu) (.inl huy) (.inl hwmy.symm) (.inr hwmv)
  have hdmp : Disjoint Fminus Aplus := by
    refine Finset.disjoint_left.mpr fun y hym hyp ↦ ?_
    have hwmy : X.digon.Adj wminus y :=
      (X.digon.mem_neighborFinset wminus y).mp (Finset.mem_sdiff.mp hym).1
    have hvy_arc : X.arc v y := (Finset.mem_filter.mp hyp).2
    exact not_mixed_triangle hg (arc_ne hvy_arc) hwmy.ne' (arc_ne hwmv)
      (.inr hvy_arc) (.inl hwmy.symm) (.inr hwmv)
  have hdmm : Disjoint Fminus Aminus := Finset.sdiff_disjoint
  have hdpm_F : Disjoint Fplus Fminus := by
    refine Finset.disjoint_left.mpr fun y hyp hym ↦ ?_
    have hwpy : X.digon.Adj wplus y :=
      (X.digon.mem_neighborFinset wplus y).mp (Finset.mem_sdiff.mp hyp).1
    have hwmy : X.digon.Adj wminus y :=
      (X.digon.mem_neighborFinset wminus y).mp (Finset.mem_sdiff.mp hym).1
    have hyv : y ≠ v := fun hEq ↦
      Finset.disjoint_left.mp hdp0 hyp (Finset.mem_singleton.mpr hEq)
    have hwpwm : wplus ≠ wminus := fun hEq ↦
      Finset.disjoint_left.mp hdpm hwplus (hEq ▸ hwminus)
    exact not_mixed_quad hg (arc_ne hvwp) hyv.symm (arc_ne hwmv).symm hwpy.ne hwpwm hwmy.ne'
      (.inr hvwp) (.inl hwpy) (.inl hwmy.symm) (.inr hwmv)
  have hcfp : r - (z - 1) ≤ Fplus.card :=
    card_sdiff_neighborFinset_ge (h.digonDegree_eq wplus) hwplus hcp
  have hcfm : r - (z - 1) ≤ Fminus.card :=
    card_sdiff_neighborFinset_ge (h.digonDegree_eq wminus) hwminus hcm
  have hdu1 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hdu2 : Disjoint ((S0 ∪ S1) ∪ S2) Aplus :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd0p, hd1p⟩, hd2p⟩
  have hdu3 : Disjoint (((S0 ∪ S1) ∪ S2) ∪ Aplus) Aminus :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd0m, hd1m⟩, hd2m⟩, hdpm⟩
  have hdu4 : Disjoint ((((S0 ∪ S1) ∪ S2) ∪ Aplus) ∪ Aminus) Fplus :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdp0.symm, hdp1.symm⟩, hdp2.symm⟩,
          hdpp.symm⟩,
        hdpm'.symm⟩
  have hdu5 : Disjoint (((((S0 ∪ S1) ∪ S2) ∪ Aplus) ∪ Aminus) ∪ Fplus) Fminus :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hdm0.symm, hdm1.symm⟩, hdm2.symm⟩,
            hdmp.symm⟩,
          hdmm.symm⟩,
        hdpm_F⟩
  have htot : ((((((S0 ∪ S1) ∪ S2) ∪ Aplus) ∪ Aminus) ∪ Fplus) ∪ Fminus).card ≤
      Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdu5, Finset.card_union_of_disjoint hdu4,
    Finset.card_union_of_disjoint hdu3, Finset.card_union_of_disjoint hdu2,
    Finset.card_union_of_disjoint hdu1, Finset.card_union_of_disjoint hd01,
    hc0, hc1, hc2, hcp, hcm] at htot
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at htot ⊢
    omega
  · have hrr : r + r * (r - 1) = r ^ 2 := by
      rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨m, rfl⟩
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
    by_cases hrz : r ≤ z - 1
    · omega
    · omega

/-- Every nonempty finite `[z, r; 5]`-mixed graph with `0 < z` has at least `r ^ 2 + 2 * r + 3`
vertices. -/
theorem IsMixedRegularOfGirth.card_ge_sq_add_two_mul_add_three [Fintype V] [Nonempty V]
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ}
    (h : X.IsMixedRegularOfGirth z r 5) (hz : 0 < z) :
    r ^ 2 + 2 * r + 3 ≤ Fintype.card V := by
  have heg : X.mixedEgirth = 5 :=
    (mixedGirth_eq_iff_mixedEgirth_eq (by decide : (5 : ℕ) ≠ 0)).mp h.mixedGirth_eq
  exact h.isMixedRegular.card_ge_sq_add_two_mul_add_three_of_five_le_mixedEgirth hz heg.symm.le

/-- Whenever `0 < z` and at least one `[z, r; 5]`-mixed graph exists,
`r ^ 2 + 2 * r + 3 ≤ mixedCageOrder z r 5`. -/
theorem sq_add_two_mul_add_three_le_mixedCageOrder {z r : ℕ} (hz : 0 < z)
    (hex : ∃ n, ExistsMixedRegularGirthOfOrder z r 5 n) :
    r ^ 2 + 2 * r + 3 ≤ mixedCageOrder z r 5 := by
  rw [le_mixedCageOrder_iff hex]
  intro n hexn
  obtain ⟨hn, X, _, _, hX⟩ := existsMixedRegularGirthOfOrder_iff.mp hexn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using hX.card_ge_sq_add_two_mul_add_three hz

/-- Conditional mixed Moore lower bound for extended mixed girth `≥ 5`: whenever `0 < z` and
`4 * z ≤ r + 2`, every nonempty finite `(z, r)`-mixed regular graph with `5 ≤ X.mixedEgirth` has at
least `r ^ 2 + r + 4 * z + 1` vertices. -/
theorem IsMixedRegular.card_ge_sq_add_add_four_mul_add_one_of_five_le_mixedEgirth
    [Fintype V] [Nonempty V] {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {z r : ℕ} (h : X.IsMixedRegular z r) (hz : 0 < z) (hzr : 4 * z ≤ r + 2)
    (hg : 5 ≤ X.mixedEgirth) :
    r ^ 2 + r + 4 * z + 1 ≤ Fintype.card V := by
  have hbound := h.card_ge_sq_add_two_mul_add_three_of_five_le_mixedEgirth hz hg
  omega

/-- Conditional mixed Moore lower bound for `[z, r; 5]`-mixed graphs: whenever `0 < z` and
`4 * z ≤ r + 2`, every nonempty finite `[z, r; 5]`-mixed graph has at least
`r ^ 2 + r + 4 * z + 1` vertices. -/
theorem IsMixedRegularOfGirth.card_ge_sq_add_add_four_mul_add_one [Fintype V] [Nonempty V]
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r : ℕ}
    (h : X.IsMixedRegularOfGirth z r 5) (hz : 0 < z) (hzr : 4 * z ≤ r + 2) :
    r ^ 2 + r + 4 * z + 1 ≤ Fintype.card V := by
  have hbound := h.card_ge_sq_add_two_mul_add_three hz
  omega

/-- Conditional mixed Moore lower bound on `mixedCageOrder z r 5`: whenever `0 < z`,
`4 * z ≤ r + 2`, and at least one `[z, r; 5]`-mixed graph exists,
`r ^ 2 + r + 4 * z + 1 ≤ mixedCageOrder z r 5`. -/
theorem sq_add_add_four_mul_add_one_le_mixedCageOrder {z r : ℕ} (hz : 0 < z)
    (hzr : 4 * z ≤ r + 2) (hex : ∃ n, ExistsMixedRegularGirthOfOrder z r 5 n) :
    r ^ 2 + r + 4 * z + 1 ≤ mixedCageOrder z r 5 := by
  have hbound := sq_add_two_mul_add_three_le_mixedCageOrder hz hex
  omega

end GirthFiveBounds

/-! ### 2. Boundary Witness `C_5 ⊠ K_2` at `[2, 1; 5]` -/

section SharpnessWitness

private def cycleFiveBlowupK2 : MixedGraph (Fin 5 × Fin 2) where
  digon :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ p.2 ≠ q.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  arc p q := q.1 = p.1 + 1
  arc_asymm := by
    intro p q hpq hqp
    revert p q
    decide
  disjoint_digon_arc := by
    intro p q hd ha
    revert p q
    decide

private instance : DecidableRel cycleFiveBlowupK2.digon.Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

private instance : DecidableRel cycleFiveBlowupK2.arc :=
  fun p q ↦ inferInstanceAs (Decidable (q.1 = p.1 + 1))

private lemma cycleFiveBlowupK2_isMixedRegular : cycleFiveBlowupK2.IsMixedRegular 2 1 := by
  rw [isMixedRegular_iff]
  intro v
  revert v
  decide

private def cycleFiveWalkShift :
    ∀ {u w : Fin 5 × Fin 2}, ArrowWalk cycleFiveBlowupK2.toDigraph.AdjHom u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (t := x) (x := y) p _ =>
      cycleFiveWalkShift p + (if x.1 = y.1 then 0 else 1)

private lemma cycleFiveWalkShift_le_length :
    ∀ {u w : Fin 5 × Fin 2} (p : ArrowWalk cycleFiveBlowupK2.toDigraph.AdjHom u w),
      cycleFiveWalkShift p ≤ p.length
  | _, _, .nil _ => by simp [cycleFiveWalkShift]
  | _, _, .cons (t := x) (x := y) p _ => by
      have ih := cycleFiveWalkShift_le_length p
      simp only [cycleFiveWalkShift, ArrowWalk.length, Quiver.Path.length_cons] at ih ⊢
      split_ifs <;> omega

private lemma fst_eq_add_cycleFiveWalkShift :
    ∀ {u w : Fin 5 × Fin 2} (p : ArrowWalk cycleFiveBlowupK2.toDigraph.AdjHom u w),
      w.1 = u.1 + Fin.ofNat 5 (cycleFiveWalkShift p)
  | _, _, .nil _ => by simp [cycleFiveWalkShift]
  | _, _, .cons (t := x) (x := y) p e => by
      have ih := fst_eq_add_cycleFiveWalkShift p
      simp only [cycleFiveWalkShift, Fin.ofNat_eq_cast] at ih ⊢
      rcases e.down with hd | ha
      · have hxy : x.1 = y.1 := hd.1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h), add_zero, ← hxy, ih]
      · have hyx : y.1 = x.1 + 1 := ha
        have hne : x.1 ≠ y.1 := fun heq ↦
          absurd (add_left_cancel ((heq.trans hyx).symm.trans (add_zero x.1).symm))
            (by decide : (1 : Fin 5) ≠ 0)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hyx, ih]
        ext
        simp only [Fin.val_add, Fin.val_natCast, Fin.val_one]
        omega

private lemma fst_eq_of_cycleFiveWalkShift_eq_zero :
    ∀ {u w : Fin 5 × Fin 2} (p : ArrowWalk cycleFiveBlowupK2.toDigraph.AdjHom u w),
      cycleFiveWalkShift p = 0 → ∀ z ∈ p.vertices, z.1 = u.1
  | _, _, .nil _, _, z, hz => by
      simp only [Quiver.Path.vertices, List.mem_singleton] at hz
      rw [hz]
  | u, _, .cons (t := x) (x := y) p _, hzero, z, hz => by
      simp only [cycleFiveWalkShift, Nat.add_eq_zero_iff] at hzero
      have hxy : x.1 = y.1 := by
        by_contra hne
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hzero
        exact one_ne_zero hzero.2
      have hx : x.1 = u.1 :=
        fst_eq_of_cycleFiveWalkShift_eq_zero p hzero.1 x
          (@Quiver.Path.end_mem_vertices (Fin 5 × Fin 2) ⟨cycleFiveBlowupK2.toDigraph.AdjHom⟩ u x p)
      change z ∈ p.vertices.concat y at hz
      rw [List.concat_eq_append, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz' | rfl
      · exact fst_eq_of_cycleFiveWalkShift_eq_zero p hzero.1 z hz'
      · exact hxy.symm.trans hx

private lemma cycleFiveBlowupK2_mixedEgirth : cycleFiveBlowupK2.mixedEgirth = 5 := by
  refine le_antisymm ?_ ?_
  · let v0 : Fin 5 × Fin 2 := (0, 0)
    let v1 : Fin 5 × Fin 2 := (1, 0)
    let v2 : Fin 5 × Fin 2 := (2, 0)
    let v3 : Fin 5 × Fin 2 := (3, 0)
    let v4 : Fin 5 × Fin 2 := (4, 0)
    have ha01 : cycleFiveBlowupK2.arc v0 v1 := by decide
    have ha12 : cycleFiveBlowupK2.arc v1 v2 := by decide
    have ha23 : cycleFiveBlowupK2.arc v2 v3 := by decide
    have ha34 : cycleFiveBlowupK2.arc v3 v4 := by decide
    have ha40 : cycleFiveBlowupK2.arc v4 v0 := by decide
    let c : ArrowWalk cycleFiveBlowupK2.toDigraph.AdjHom v0 v0 :=
      ((((((ArrowWalk.nil v0).cons ⟨.inr ha01⟩).cons ⟨.inr ha12⟩).cons
        ⟨.inr ha23⟩).cons ⟨.inr ha34⟩).cons ⟨.inr ha40⟩)
    have hc : cycleFiveBlowupK2.IsMixedCycle c := by
      rw [isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
      refine ⟨⟨by simp [c, Quiver.Path.length], ?_⟩, by simp [c, Quiver.Path.length]⟩
      change ([v1, v2, v3, v4, v0] : List (Fin 5 × Fin 2)).Nodup
      decide
    exact hc.mixedEgirth_le_length
  · rw [le_mixedEgirth_iff]
    intro v c hc
    have hshift_eq := fst_eq_add_cycleFiveWalkShift c
    have hmod : Fin.ofNat 5 (cycleFiveWalkShift c) = 0 := by
      have h0 : v.1 + Fin.ofNat 5 (cycleFiveWalkShift c) = v.1 + 0 := by
        rw [add_zero]
        exact hshift_eq.symm
      exact add_left_cancel h0
    rw [Fin.ofNat_eq_cast] at hmod
    have hdvd : 5 ∣ cycleFiveWalkShift c := (Fin.natCast_eq_zero).mp hmod
    have hpos : 0 < cycleFiveWalkShift c := by
      by_contra hnot
      have hzero : cycleFiveWalkShift c = 0 := Nat.eq_zero_of_not_pos hnot
      have htail_mem : ∀ z ∈ c.vertices.tail, z ∈ c.vertices :=
        fun z hz ↦ List.mem_of_mem_tail hz
      have hinj : Set.InjOn Prod.snd (c.vertices.tail.toFinset : Set (Fin 5 × Fin 2)) := by
        intro z₁ hz₁ z₂ hz₂ hsnd
        have h1 : z₁.1 = v.1 :=
          fst_eq_of_cycleFiveWalkShift_eq_zero c hzero z₁
            (htail_mem z₁ (List.mem_toFinset.mp hz₁))
        have h2 : z₂.1 = v.1 :=
          fst_eq_of_cycleFiveWalkShift_eq_zero c hzero z₂
            (htail_mem z₂ (List.mem_toFinset.mp hz₂))
        exact Prod.ext (h1.trans h2.symm) hsnd
      have hnodup : c.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c).mp hc.1).2
      have hcard_le : c.vertices.tail.toFinset.card ≤ Fintype.card (Fin 2) :=
        Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) hinj
      rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin] at hcard_le
      have hlen_tail : c.vertices.tail.length = c.length := by
        have hcl : c.vertices.length = c.length + 1 :=
          @Quiver.Path.vertices_length (Fin 5 × Fin 2) ⟨cycleFiveBlowupK2.toDigraph.AdjHom⟩ v v c
        rw [List.length_tail, hcl]
        omega
      have h3 : 3 ≤ c.length := hc.three_le_length
      omega
    have h5le : 5 ≤ cycleFiveWalkShift c := Nat.le_of_dvd hpos hdvd
    exact Nat.cast_le.mpr (h5le.trans (cycleFiveWalkShift_le_length c))

private lemma cycleFiveBlowupK2_isMixedRegularOfGirth :
    cycleFiveBlowupK2.IsMixedRegularOfGirth 2 1 5 :=
  isMixedRegularOfGirth_iff.mpr ⟨cycleFiveBlowupK2_isMixedRegular,
    (mixedGirth_eq_iff_mixedEgirth_eq (by decide : (5 : ℕ) ≠ 0)).mpr cycleFiveBlowupK2_mixedEgirth⟩

/-- **Boundary witness at `[2, 1; 5]`**: the lexicographic blowup $C_5 \boxtimes K_2$ on
`Fin 5 × Fin 2` is a `[2, 1; 5]`-mixed graph of order `10`. -/
theorem exists_mixedRegularOfGirth_two_one_five_ten :
    ExistsMixedRegularGirthOfOrder 2 1 5 10 := by
  have h := ExistsMixedRegularGirthOfOrder.of_fintype cycleFiveBlowupK2_isMixedRegularOfGirth
  simpa using h

/-- Sharpness bound `mixedCageOrder 2 1 5 ≤ 10` (`< 1 ^ 2 + 1 + 4 * 2 + 1 = 11`), demonstrating that
the condition `4 * z ≤ r + 2` in `sq_add_add_four_mul_add_one_le_mixedCageOrder` cannot be
omitted. -/
theorem mixedCageOrder_two_one_five_le_ten : mixedCageOrder 2 1 5 ≤ 10 :=
  mixedCageOrder_le exists_mixedRegularOfGirth_two_one_five_ten

end SharpnessWitness

end MixedGraph
