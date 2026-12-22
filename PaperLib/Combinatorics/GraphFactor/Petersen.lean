module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import Mathlib.Combinatorics.Hall.Finite

/-!
# Petersen's Two-Factorization Theorem and Almost-Regular Spanning Subgraphs

This module proves Petersen's $2$-factor and $2$-factorization theorems for finite even-regular
simple graphs, derives even-$k$ factor extraction in finite even-regular simple graphs, and proves
that every finite $d$-regular simple graph (including odd $d$) admits a spanning subgraph whose
degrees all lie in $\{k - 1, k\}$ for every even integer $k \le d$.

The proof works internally on finite loopless multigraphs represented by edge-multiplicity functions
`w : Sym2 V → ℕ`:

1. **Balanced orientation of Eulerian multigraphs**: decomposing each edge multiplicity as
   `w e = 2 * (w e / 2) + (w e % 2)` pairs off parallel edges in opposite directions and reduces the
   remaining simple Eulerian graph to Veblen's cycle decomposition
   (`SimpleGraph.forall_even_degree_iff_hasCycleDecomposition`), orienting each cycle consistently.
2. **Regular $2$-factor extraction via Hall's Marriage Theorem**: in a $(2r)$-regular loopless
   multigraph with $r \ge 1$, a balanced orientation has constant in-degree and out-degree $r$ at
   every vertex. Double-counting directed edges verifies Hall's condition on the bipartite
   out-neighborhood family, yielding a fixed-point-free permutation whose undirected multigraph is
   $2$-regular.
3. **Petersen's $2$-factorization and $(k - 1, k)$-factors**: for simple $(2r)$-regular graphs,
   induction on $r$ gives a $2$-factorization (`SimpleGraph.isKFactorable_two_of_isRegularOfDegree`)
   and hence a $k$-factor for every even $k \le d$ when $d$ is even
   (`SimpleGraph.exists_isKFactor_of_even_of_isRegularOfDegree`). When $d$ is odd, Handshaking
   implies `Even (Fintype.card V)`, augmenting `G` by a $1$-factor of `⊤` produces a
   $(d + 1)$-regular loopless multigraph, extracting a $k$-regular sub-multigraph and intersecting
   with `G` yields a $(k - 1, k)$-factor
   (`SimpleGraph.hasGFFactor_sub_one_of_even_of_isRegularOfDegree`).
4. **Nontrivial positive and sharpness witnesses**: $2$-factorability of $K_5$, a $(1, 2)$-factor on
   $K_4$, and Sylvester's $16$-vertex $3$-regular bridged graph `SimpleGraph.sylvesterCubicGraph`,
   which satisfies `d = 3`, `Even 2`, and `2 ≤ 3` yet admits no $2$-factor (while still admitting a
   $(1, 2)$-factor), demonstrating sharpness of `Even d`.

## Main declarations

- `SimpleGraph.isKFactorable_two_of_forall_ncard_neighborSet`,
  `SimpleGraph.isKFactorable_two_of_isRegularOfDegree`: every finite $(2r)$-regular simple graph is
  `(2, r)`-factorable.
- `SimpleGraph.exists_isKFactor_two_of_isRegularOfDegree`: every finite $(2r)$-regular simple graph
  with $1 \le r$ admits a $2$-factor.
- `SimpleGraph.exists_isKFactor_of_even_of_isRegularOfDegree`: every finite $d$-regular simple graph
  with $d$ even admits a $k$-factor for every even $k \le d$.
- `SimpleGraph.hasGFFactor_sub_one_of_even_of_forall_ncard_neighborSet`,
  `SimpleGraph.hasGFFactor_sub_one_of_even_of_isRegularOfDegree`,
  `SimpleGraph.exists_spanning_subgraph_ncard_neighborSet_sub_one_le`,
  `SimpleGraph.exists_spanning_subgraph_degree_sub_one_le`: every finite $d$-regular simple graph
  admits a spanning subgraph with all vertex degrees in $\{k - 1, k\}$ for every even $k \le d$.
- `SimpleGraph.isKFactorable_two_top_fin_five`,
  `SimpleGraph.hasGFFactor_one_two_top_fin_four`,
  `SimpleGraph.sylvesterCubicGraph`,
  `SimpleGraph.isRegularOfDegree_sylvesterCubicGraph`,
  `SimpleGraph.not_exists_isKFactor_two_sylvesterCubicGraph`,
  `SimpleGraph.hasGFFactor_one_two_sylvesterCubicGraph`: concrete positive and sharpness witnesses.

## References

* Noga Alon, *Connectivity Graph-Codes*, arXiv:2308.07653 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section MultigraphOrientation

variable {V : Type*}

/-- Directed arc multiplicity traversed along a walk `p : G.Walk a b`. -/
private def walkDir [DecidableEq V] {G : SimpleGraph V} :
    {a b : V} → G.Walk a b → V → V → ℕ
  | _, _, .nil, _, _ => 0
  | a, _, .cons (v := c) _ q, x, y =>
      (if x = a ∧ y = c then 1 else 0) + walkDir q x y

private lemma walkDir_diag [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (v : V) : walkDir p v v = 0 := by
  induction p with
  | nil => rfl
  | @cons u w _ huw _ ih =>
    have hne : ¬ (v = u ∧ v = w) := fun ⟨h1, h2⟩ ↦ huw.ne (h1.symm.trans h2)
    simp [walkDir, hne, ih]

private lemma walkDir_add_symm [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {x y : V} (hxy : x ≠ y) :
    walkDir p x y + walkDir p y x = p.edges.count s(x, y) := by
  induction p with
  | nil => simp [walkDir]
  | @cons u w _ _ q ih =>
    have hhead : (if x = u ∧ y = w then 1 else 0) + (if y = u ∧ x = w then 1 else 0) =
        if s(u, w) = s(x, y) then 1 else 0 := by
      simp only [Sym2.eq_iff]
      by_cases h1 : x = u ∧ y = w
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hxy, hxy.symm]
      · by_cases h2 : y = u ∧ x = w
        · rcases h2 with ⟨rfl, rfl⟩
          simp [h1]
        · have h3 : ¬ ((u = x ∧ w = y) ∨ (u = y ∧ w = x)) := by tauto
          simp [h1, h2, h3]
    simp only [Walk.edges_cons, List.count_cons, beq_iff_eq, walkDir]
    omega

private lemma walkDir_add_symm_of_isTrail [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsTrail) {x y : V} (hxy : x ≠ y) :
    walkDir p x y + walkDir p y x = if s(x, y) ∈ p.edges then 1 else 0 := by
  rw [walkDir_add_symm p hxy]
  by_cases hmem : s(x, y) ∈ p.edges
  · simp [hmem, List.count_eq_one_of_mem hp.edges_nodup hmem]
  · simp [hmem, List.count_eq_zero.mpr hmem]

private lemma sum_walkDir_out_balance [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (v : V) :
    (∑ y : V, walkDir p v y) + (if v = b then 1 else 0) =
      (∑ x : V, walkDir p x v) + (if v = a then 1 else 0) := by
  induction p with
  | nil => rfl
  | @cons u w _ _ q ih =>
    have hout : ∑ y : V, walkDir (.cons ‹G.Adj u w› q) v y =
        (if v = u then 1 else 0) + ∑ y : V, walkDir q v y := by
      simp_rw [walkDir, Finset.sum_add_distrib]
      congr 1
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu]
    have hin : ∑ x : V, walkDir (.cons ‹G.Adj u w› q) x v =
        (if v = w then 1 else 0) + ∑ x : V, walkDir q x v := by
      simp_rw [walkDir, Finset.sum_add_distrib]
      congr 1
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw]
    rw [hout, hin]
    omega

private lemma sum_walkDir_eq_of_closed [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (v : V) :
    ∑ y : V, walkDir p v y = ∑ x : V, walkDir p x v :=
  Nat.add_right_cancel (sum_walkDir_out_balance p v)

/-- Balanced orientation of a finite simple graph whose vertices all have even degree. -/
private lemma exists_balanced_orientation_simple [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v)) :
    ∃ dir : V × V → ℕ,
      (∀ v : V, dir (v, v) = 0) ∧
      (∀ u v : V, dir (u, v) + dir (v, u) = if G.Adj u v then 1 else 0) ∧
      (∀ v : V, ∑ u : V, dir (v, u) = ∑ u : V, dir (u, v)) := by
  classical
  obtain ⟨k, u, c, hcyc, hdisj, hunion⟩ :=
    forall_even_degree_iff_hasCycleDecomposition.mp heven
  refine ⟨fun p ↦ ∑ i : Fin k, walkDir (c i) p.1 p.2, fun v ↦ ?_, fun x y ↦ ?_, fun v ↦ ?_⟩
  · simp [walkDir_diag]
  · by_cases hxy : x = y
    · subst hxy
      simp [walkDir_diag]
    · rw [← Finset.sum_add_distrib]
      simp_rw [fun i ↦ walkDir_add_symm_of_isTrail (hcyc i).isTrail hxy, ← Walk.mem_edgeSet]
      by_cases hadj : G.Adj x y
      · have hmem : s(x, y) ∈ ⋃ i, (c i).edgeSet := by
          rw [hunion, mem_edgeSet]; exact hadj
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem
        have huniq : ∀ j : Fin k, (if s(x, y) ∈ (c j).edgeSet then 1 else 0) =
            if j = i₀ then 1 else 0 := fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · have hnot : s(x, y) ∉ (c j).edgeSet := fun hmem_j ↦
              Set.disjoint_left.mp (hdisj hj) hmem_j hi₀
            simp [hj, hnot]
        simp_rw [huniq]
        simp [hadj]
      · simp only [hadj, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : s(x, y) ∉ (c i).edgeSet := fun hi ↦
          hadj (G.mem_edgeSet.mp (hunion ▸ Set.mem_iUnion.mpr ⟨i, hi⟩))
        simp [hnot]
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_walkDir_eq_of_closed (c i) v

/-- Balanced orientation of any finite loopless Eulerian multigraph `w : Sym2 V → ℕ`. -/
private lemma exists_balanced_orientation_multigraph [Fintype V]
    (w : Sym2 V → ℕ) (hloop : ∀ v : V, w s(v, v) = 0)
    (heven : ∀ v : V, Even (∑ u : V, w s(v, u))) :
    ∃ dir : V × V → ℕ,
      (∀ v : V, dir (v, v) = 0) ∧
      (∀ u v : V, dir (u, v) + dir (v, u) = w s(u, v)) ∧
      (∀ v : V, ∑ u : V, dir (v, u) = ∑ u : V, dir (u, v)) := by
  classical
  let G₀ : SimpleGraph V :=
    { Adj := fun u v ↦ w s(u, v) % 2 = 1
      symm.symm := fun u v h ↦ by rwa [Sym2.eq_swap]
      loopless.irrefl := fun v h ↦ by simp [hloop v] at h }
  let _ : DecidableRel G₀.Adj := fun u v ↦ inferInstanceAs (Decidable (w s(u, v) % 2 = 1))
  have hdeg₀ : ∀ v : V, G₀.degree v = ∑ u : V, w s(v, u) % 2 := fun v ↦ by
    rw [← G₀.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (if w s(v, u) % 2 = 1 then 1 else 0) = w s(v, u) % 2
    rcases Nat.mod_two_eq_zero_or_one (w s(v, u)) with h | h <;> simp [h]
  have heven₀ : ∀ v : V, Even (G₀.degree v) := fun v ↦ by
    rw [hdeg₀ v]
    have hsplit : ∑ u : V, w s(v, u) =
        2 * (∑ u : V, w s(v, u) / 2) + ∑ u : V, w s(v, u) % 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ (Nat.div_add_mod (w s(v, u)) 2).symm
    obtain ⟨m, hm⟩ := heven v
    exact ⟨m - ∑ u : V, w s(v, u) / 2, by omega⟩
  obtain ⟨dir₀, hdiag₀, hsum₀, hbal₀⟩ := exists_balanced_orientation_simple G₀ heven₀
  refine ⟨fun p ↦ w s(p.1, p.2) / 2 + dir₀ p, fun v ↦ ?_, fun u v ↦ ?_, fun v ↦ ?_⟩
  · simp [hloop v, hdiag₀ v]
  · have hmod : (if G₀.Adj u v then 1 else 0) = w s(u, v) % 2 := by
      change (if w s(u, v) % 2 = 1 then 1 else 0) = w s(u, v) % 2
      rcases Nat.mod_two_eq_zero_or_one (w s(u, v)) with h | h <;> simp [h]
    have hs := hsum₀ u v
    rw [hmod] at hs
    have hswap : w s(v, u) = w s(u, v) := congrArg w Sym2.eq_swap
    have hdiv := Nat.div_add_mod (w s(u, v)) 2
    dsimp only
    rw [hswap]
    omega
  · simp_rw [Finset.sum_add_distrib, hbal₀ v]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ congrArg (fun e ↦ w e / 2) Sym2.eq_swap

/-- Edge multiplicity induced by a fixed-point-free permutation `σ : Equiv.Perm V`. -/
private def permMult [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) (e : Sym2 V) : ℕ :=
  (Finset.univ.filter fun x : V ↦ s(x, σ x) = e).card

private lemma permMult_apply [Fintype V] [DecidableEq V] {σ : Equiv.Perm V}
    (hfp : ∀ x : V, σ x ≠ x) (u v : V) :
    permMult σ s(u, v) = (if σ u = v then 1 else 0) + (if σ v = u then 1 else 0) := by
  by_cases huv : u = v
  · subst huv
    have hempty : (Finset.univ.filter fun x : V ↦ s(x, σ x) = s(u, u)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter, Sym2.eq_iff] at hx
      rcases hx.2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> exact hfp _ h2
    rw [permMult, hempty]
    simp [hfp u]
  · have hpred : ∀ x : V, s(x, σ x) = s(u, v) ↔ (x = u ∧ σ u = v) ∨ (x = v ∧ σ v = u) := by
      intro x
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
    rw [permMult, Finset.card_filter]
    have hpoint : ∀ x : V, (if s(x, σ x) = s(u, v) then 1 else 0) =
        (if x = u ∧ σ u = v then 1 else 0) + (if x = v ∧ σ v = u then 1 else 0) := by
      intro x
      simp only [hpred x]
      by_cases hxu : x = u
      · subst hxu; simp [huv]
      · simp [hxu]
    simp_rw [hpoint, Finset.sum_add_distrib]
    have h1 : (∑ x : V, if x = u ∧ σ u = v then 1 else 0) = if σ u = v then 1 else 0 := by
      by_cases h : σ u = v <;> simp [h]
    have h2 : (∑ x : V, if x = v ∧ σ v = u then 1 else 0) = if σ v = u then 1 else 0 := by
      by_cases h : σ v = u <;> simp [h]
    rw [h1, h2]

private lemma permMult_diag [Fintype V] [DecidableEq V] {σ : Equiv.Perm V}
    (hfp : ∀ x : V, σ x ≠ x) (v : V) : permMult σ s(v, v) = 0 := by
  simp [permMult_apply hfp v v, hfp v]

private lemma sum_permMult [Fintype V] [DecidableEq V] {σ : Equiv.Perm V}
    (hfp : ∀ x : V, σ x ≠ x) (u : V) : ∑ v : V, permMult σ s(u, v) = 2 := by
  simp_rw [permMult_apply hfp u, Finset.sum_add_distrib]
  have h1 : (∑ v : V, if σ u = v then 1 else 0) = 1 := by simp
  have h2 : (∑ v : V, if σ v = u then 1 else 0) = 1 := by
    have hiff : ∀ v : V, (σ v = u) ↔ (v = σ.symm u) := fun v ↦ (Equiv.eq_symm_apply σ).symm
    simp_rw [hiff]
    simp
  omega

/-- Every $(2r)$-regular finite loopless multigraph with $1 \le r$ contains a $2$-regular loopless
sub-multigraph. -/
private lemma exists_two_regular_submultigraph [Fintype V]
    (w : Sym2 V → ℕ) (hloop : ∀ v : V, w s(v, v) = 0) {r : ℕ} (hr : 1 ≤ r)
    (hreg : ∀ v : V, ∑ u : V, w s(v, u) = 2 * r) :
    ∃ f : Sym2 V → ℕ,
      (∀ v : V, f s(v, v) = 0) ∧ (∀ e : Sym2 V, f e ≤ w e) ∧
        (∀ v : V, ∑ u : V, f s(v, u) = 2) := by
  classical
  have heven : ∀ v : V, Even (∑ u : V, w s(v, u)) := fun v ↦ ⟨r, by rw [hreg v]; ring⟩
  obtain ⟨dir, hdiag, hsum, hbal⟩ := exists_balanced_orientation_multigraph w hloop heven
  have hout : ∀ v : V, ∑ u : V, dir (v, u) = r := fun v ↦ by
    have htot : ∑ u : V, (dir (v, u) + dir (u, v)) = 2 * r := by
      simp_rw [hsum v]; exact hreg v
    rw [Finset.sum_add_distrib, ← hbal v] at htot
    omega
  have hin : ∀ v : V, ∑ u : V, dir (u, v) = r := fun v ↦ (hbal v).symm.trans (hout v)
  let t : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦ 1 ≤ dir (u, v)
  have hhall : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := fun S ↦ by
    let T := S.biUnion t
    have hrow : ∀ u ∈ S, ∑ v ∈ T, dir (u, v) = r := fun u hu ↦ by
      rw [← hout u]
      refine Finset.sum_subset (Finset.subset_univ T) fun v _ hvT ↦ ?_
      have hnot : ¬ 1 ≤ dir (u, v) := fun h1 ↦
        hvT (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩⟩)
      omega
    have hcol : ∀ v ∈ T, ∑ u ∈ S, dir (u, v) ≤ r := fun v _ ↦ by
      rw [← hin v]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hmul : S.card * r ≤ T.card * r := calc
      S.card * r = ∑ u ∈ S, r := by simp
      _ = ∑ u ∈ S, ∑ v ∈ T, dir (u, v) := Finset.sum_congr rfl fun u hu ↦ (hrow u hu).symm
      _ = ∑ v ∈ T, ∑ u ∈ S, dir (u, v) := Finset.sum_comm
      _ ≤ ∑ v ∈ T, r := Finset.sum_le_sum hcol
      _ = T.card * r := by simp
    exact Nat.le_of_mul_le_mul_right hmul hr
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  let σ : Equiv.Perm V := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hσ_dir : ∀ u : V, 1 ≤ dir (u, σ u) := fun u ↦ (Finset.mem_filter.mp (hg_mem u)).2
  have hfp : ∀ u : V, σ u ≠ u := fun u heq ↦ by
    have h1 := hσ_dir u
    change 1 ≤ dir (u, g u) at h1
    change g u = u at heq
    rw [heq, hdiag u] at h1
    omega
  refine ⟨permMult σ, permMult_diag hfp, fun e ↦ ?_, sum_permMult hfp⟩
  induction e using Sym2.ind with | _ u v =>
    by_cases huv : u = v
    · subst huv; simp [permMult_diag hfp]
    · rw [permMult_apply hfp u v, ← hsum u v]
      have h1 : (if σ u = v then 1 else 0) ≤ dir (u, v) := by
        split_ifs with h
        · rw [← h]; exact hσ_dir u
        · exact Nat.zero_le _
      have h2 : (if σ v = u then 1 else 0) ≤ dir (v, u) := by
        split_ifs with h
        · rw [← h]; exact hσ_dir v
        · exact Nat.zero_le _
      omega

/-- Iterated $2$-factor extraction: every $(2r)$-regular finite loopless multigraph contains a
$(2s)$-regular loopless sub-multigraph for every $s \le r$. -/
private lemma exists_even_regular_submultigraph [Fintype V] {s : ℕ} :
    ∀ {r : ℕ}, s ≤ r → ∀ (w : Sym2 V → ℕ), (∀ v : V, w s(v, v) = 0) →
      (∀ v : V, ∑ u : V, w s(v, u) = 2 * r) →
      ∃ w' : Sym2 V → ℕ,
        (∀ v : V, w' s(v, v) = 0) ∧ (∀ e : Sym2 V, w' e ≤ w e) ∧
          (∀ v : V, ∑ u : V, w' s(v, u) = 2 * s) := by
  induction s with
  | zero =>
    intro r _ w _ _
    exact ⟨fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ Nat.zero_le _, fun _ ↦ by simp⟩
  | succ s ih =>
    intro r hsr w hloop hreg
    obtain ⟨f₀, hf₀_loop, hf₀_le, hf₀_reg⟩ :=
      exists_two_regular_submultigraph w hloop (by omega : 1 ≤ r) hreg
    let w₁ : Sym2 V → ℕ := fun e ↦ w e - f₀ e
    have hw₁_loop : ∀ v : V, w₁ s(v, v) = 0 := fun v ↦ by simp [w₁, hloop v]
    have hw₁_reg : ∀ v : V, ∑ u : V, w₁ s(v, u) = 2 * (r - 1) := fun v ↦ by
      have hadd : (∑ u : V, w₁ s(v, u)) + ∑ u : V, f₀ s(v, u) = ∑ u : V, w s(v, u) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hf₀_le s(v, u))
      rw [hf₀_reg v, hreg v] at hadd
      omega
    obtain ⟨w'', hw''_loop, hw''_le, hw''_reg⟩ :=
      ih (by omega : s ≤ r - 1) w₁ hw₁_loop hw₁_reg
    refine ⟨fun e ↦ f₀ e + w'' e, fun v ↦ by simp [hf₀_loop v, hw''_loop v], fun e ↦ ?_,
      fun v ↦ ?_⟩
    · have hle := hw''_le e
      have hf := hf₀_le e
      dsimp only [w₁] at hle ⊢
      omega
    · simp_rw [Finset.sum_add_distrib, hf₀_reg v, hw''_reg v]
      omega

end MultigraphOrientation

section PetersenTwoFactor

variable {V : Type*}

private lemma degree_add_degree_sdiff [Fintype V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel (G \ F).Adj]
    (hFG : F ≤ G) (v : V) : F.degree v + (G \ F).degree v = G.degree v := by
  classical
  have hsub : F.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
    (G.mem_neighborFinset v w).mpr (hFG ((F.mem_neighborFinset v w).mp hw))
  rw [← G.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree,
    ← (G \ F).card_neighborFinset_eq_degree, neighborFinset_sdiff, add_comm]
  exact Finset.card_sdiff_add_card_eq_card hsub

private lemma isKFactorable_two_fintype [Fintype V] {r : ℕ} :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree (2 * r) → G.IsKFactorable 2 r := by
  induction r with
  | zero =>
    intro G _ hreg
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hpos : 0 < G.degree u := huv.degree_pos_left
      have h0 : G.degree u = 0 := hreg u
      omega
    rw [hbot]
    exact isKFactorable_bot_zero V 2
  | succ r ih =>
    intro G _ hreg
    classical
    let w : Sym2 V → ℕ := fun e ↦ if e ∈ G.edgeSet then 1 else 0
    have hloop : ∀ v : V, w s(v, v) = 0 := fun v ↦ by simp [w]
    have hw_reg : ∀ v : V, ∑ u : V, w s(v, u) = 2 * (r + 1) := fun v ↦ by
      have hdeg : G.degree v = ∑ u : V, w s(v, u) := by
        rw [← G.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [w]
      exact hdeg.symm.trans (hreg v)
    obtain ⟨f, hf_loop, hf_le, hf_reg⟩ :=
      exists_two_regular_submultigraph w hloop (Nat.succ_pos r) hw_reg
    let F₀ : SimpleGraph V :=
      { Adj := fun u v ↦ f s(u, v) = 1
        symm.symm := fun u v h ↦ by rwa [Sym2.eq_swap]
        loopless.irrefl := fun v h ↦ by simp [hf_loop v] at h }
    have hF₀_le : F₀ ≤ G := fun u v h ↦ by
      have hle := hf_le s(u, v)
      change f s(u, v) = 1 at h
      simp only [w, mem_edgeSet] at hle
      by_contra hnot
      simp [h, hnot] at hle
    have hF₀_reg : F₀.IsRegularOfDegree 2 := fun v ↦ by
      rw [← F₀.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
        ← hf_reg v]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hle : f s(v, u) ≤ 1 := by
        refine (hf_le s(v, u)).trans ?_
        dsimp only [w]
        split_ifs <;> decide
      change (if f s(v, u) = 1 then 1 else 0) = f s(v, u)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
    have hF₀_kfac : G.IsKFactor F₀ 2 :=
      isKFactor_iff_isRegularOfDegree.mpr ⟨hF₀_le, hF₀_reg⟩
    have hsdiff_reg : (G \ F₀).IsRegularOfDegree (2 * r) := fun v ↦ by
      have hadd := degree_add_degree_sdiff hF₀_le v
      rw [hF₀_reg v, hreg v] at hadd
      omega
    obtain ⟨H, hH⟩ := ih (G \ F₀) hsdiff_reg
    refine ⟨Fin.cons F₀ H, ?_⟩
    rw [isKFactorization_iff]
    refine ⟨Fin.forall_fin_succ.mpr ⟨hF₀_kfac, fun i ↦ (hH.isKFactor i).mono_graph sdiff_le⟩,
      ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
          simpa using disjoint_sdiff_self_right.mono_right (hH.isKFactor j).le
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simpa using (disjoint_sdiff_self_right.mono_right (hH.isKFactor i).le).symm
        | succ j =>
          simpa using hH.pairwise_disjoint (fun h ↦ hij (congrArg Fin.succ h))
    · ext u v
      rw [iSup_adj]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact hF₀_le hi
        | succ j => exact (sdiff_le : G \ F₀ ≤ G) ((hH.isKFactor j).le hi)
      · intro huv
        by_cases h0 : F₀.Adj u v
        · exact ⟨0, h0⟩
        · have hsdiff : (G \ F₀).Adj u v := by simp [huv, h0]
          rw [← hH.iSup_eq, iSup_adj] at hsdiff
          obtain ⟨j, hj⟩ := hsdiff
          exact ⟨j.succ, hj⟩

/-- **Petersen's $2$-factorization theorem** (`Set.ncard` formulation): if every vertex of a finite
simple graph `G` has neighbor-set cardinality `2 * r`, then `G` admits a `2`-factorization into
`r` edge-disjoint `2`-factors. -/
theorem isKFactorable_two_of_forall_ncard_neighborSet [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hreg : ∀ v : V, (G.neighborSet v).ncard = 2 * r) :
    G.IsKFactorable 2 r := by
  cases nonempty_fintype V
  classical
  exact isKFactorable_two_fintype G fun v ↦ (G.ncard_neighborSet v).symm.trans (hreg v)

/-- **Petersen's $2$-factorization theorem**: every finite `(2 * r)`-regular simple graph is
`(2, r)`-factorable. -/
theorem isKFactorable_two_of_isRegularOfDegree [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hreg : G.IsRegularOfDegree (2 * r)) :
    G.IsKFactorable 2 r :=
  isKFactorable_two_of_forall_ncard_neighborSet fun v ↦ (G.ncard_neighborSet v).trans (hreg v)

/-- **Petersen's $2$-factor theorem**: every finite `(2 * r)`-regular simple graph with `1 ≤ r`
admits a `2`-factor. -/
theorem exists_isKFactor_two_of_isRegularOfDegree [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hreg : G.IsRegularOfDegree (2 * r)) (hr : 1 ≤ r) :
    ∃ F : SimpleGraph V, G.IsKFactor F 2 := by
  obtain ⟨H, hH⟩ := isKFactorable_two_of_isRegularOfDegree hreg
  exact ⟨H ⟨0, hr⟩, hH.isKFactor ⟨0, hr⟩⟩

/-- Every finite `d`-regular simple graph of even degree `d` admits a `k`-factor for every even
integer `k ≤ d`. -/
theorem exists_isKFactor_of_even_of_isRegularOfDegree [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hd : Even d) (hk : Even k)
    (hkd : k ≤ d) :
    ∃ F : SimpleGraph V, G.IsKFactor F k := by
  have hncard : ∀ v : V, (G.neighborSet v).ncard = d :=
    fun v ↦ (G.ncard_neighborSet v).trans (hreg v)
  cases nonempty_fintype V
  classical
  obtain ⟨r, hr⟩ := hd
  obtain ⟨s, hs⟩ := hk
  have hsr : s ≤ r := by omega
  have h2r : ∀ v : V, (G.neighborSet v).ncard = 2 * r := fun v ↦ by rw [hncard v]; omega
  obtain ⟨H, hH⟩ := isKFactorable_two_of_forall_ncard_neighborSet h2r
  let H' : Fin s → SimpleGraph V := fun j ↦ H (Fin.castLE hsr j)
  let F : SimpleGraph V := ⨆ j : Fin s, H' j
  have hFG : F ≤ G := iSup_le fun j ↦ (hH.isKFactor (Fin.castLE hsr j)).le
  have hF_fac : F.IsKFactorization 2 H' := by
    rw [isKFactorization_iff]
    refine ⟨fun j ↦ ?_, fun i j hij ↦
      hH.pairwise_disjoint ((Fin.castLE_injective hsr).ne hij), rfl⟩
    rw [isKFactor_iff]
    exact ⟨le_iSup H' j, (hH.isKFactor (Fin.castLE hsr j)).encard_neighborSet⟩
  have hF_reg : F.IsRegularOfDegree k := by
    have hk_eq : Fintype.card (Fin s) * 2 = k := by simp [hs]; omega
    exact hk_eq ▸ hF_fac.isRegularOfDegree
  exact ⟨F, isKFactor_iff_isRegularOfDegree.mpr ⟨hFG, hF_reg⟩⟩

end PetersenTwoFactor

section AlmostRegularSubgraphs

variable {V : Type*}

/-- Every finite simple graph whose vertices all have neighbor-set cardinality `d` admits a
`(k - 1, k)`-factor for every even integer `k ≤ d`. -/
theorem hasGFFactor_sub_one_of_even_of_forall_ncard_neighborSet [Finite V] {G : SimpleGraph V}
    {d k : ℕ} (hreg : ∀ v : V, (G.neighborSet v).ncard = d) (hk : Even k) (hkd : k ≤ d) :
    G.HasGFFactor (fun _ ↦ k - 1) (fun _ ↦ k) := by
  cases nonempty_fintype V
  classical
  have hG_reg : G.IsRegularOfDegree d := fun v ↦ (G.ncard_neighborSet v).symm.trans (hreg v)
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨F, hF⟩ := exists_isKFactor_of_even_of_isRegularOfDegree hG_reg hd hk hkd
    rw [hasGFFactor_iff]
    refine ⟨F, ?_⟩
    rw [isGFFactor_iff_degree]
    exact ⟨hF.le, fun v ↦ by rw [hF.degree_eq v]; exact ⟨Nat.sub_le k 1, le_rfl⟩⟩
  · have heven_card : Even (Fintype.card V) := by
      have hodd_verts := G.even_card_odd_degree_vertices
      have hfilter : ({v : V | Odd (G.degree v)} : Finset V) = Finset.univ := by
        ext v; simp [hG_reg v, hd]
      rwa [hfilter, Finset.card_univ] at hodd_verts
    obtain ⟨m, hm, H, hH⟩ := exists_pos_isKFactorable_top_iff_even_card.mpr heven_card
    let M : SimpleGraph V := H ⟨0, hm⟩
    have hM_deg : ∀ v : V, M.degree v = 1 := fun v ↦ (hH.isKFactor ⟨0, hm⟩).degree_eq v
    let wG : Sym2 V → ℕ := fun e ↦ if e ∈ G.edgeSet then 1 else 0
    let wM : Sym2 V → ℕ := fun e ↦ if e ∈ M.edgeSet then 1 else 0
    let w : Sym2 V → ℕ := fun e ↦ wG e + wM e
    have hw_loop : ∀ v : V, w s(v, v) = 0 := fun v ↦ by simp [w, wG, wM]
    have hsum_ind : ∀ (J : SimpleGraph V) (v : V),
        (∑ u : V, if s(v, u) ∈ J.edgeSet then 1 else 0) = J.degree v := fun J v ↦ by
      rw [← J.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun u _ ↦ by simp
    obtain ⟨r, hr⟩ := hd
    obtain ⟨s, hs⟩ := hk
    have hw_reg : ∀ v : V, ∑ u : V, w s(v, u) = 2 * (r + 1) := fun v ↦ by
      simp_rw [w, Finset.sum_add_distrib, wG, wM, hsum_ind, hG_reg v, hM_deg v]
      omega
    obtain ⟨w', -, hw'_le, hw'_reg⟩ :=
      exists_even_regular_submultigraph (by omega : s ≤ r + 1) w hw_loop hw_reg
    let H' : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ 1 ≤ w' s(u, v)
        symm.symm := fun u v ⟨hg, hw1⟩ ↦ ⟨hg.symm, by rwa [Sym2.eq_swap]⟩
        loopless.irrefl := fun v ⟨hg, _⟩ ↦ G.loopless.irrefl v hg }
    have hH'_le : H' ≤ G := fun _ _ h ↦ h.1
    rw [hasGFFactor_iff]
    refine ⟨H', ?_⟩
    rw [isGFFactor_iff_degree]
    refine ⟨hH'_le, fun v ↦ ?_⟩
    have hH'_deg : H'.degree v = ∑ u : V, if H'.Adj v u then 1 else 0 := by
      rw [← H'.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
    have hle_upper : ∀ u : V, (if H'.Adj v u then 1 else 0) ≤ w' s(v, u) := fun u ↦ by
      by_cases h : H'.Adj v u
      · simp only [h, ↓reduceIte]; exact h.2
      · simp [h]
    have hle_lower : ∀ u : V,
        w' s(v, u) ≤ (if H'.Adj v u then 1 else 0) + wM s(v, u) := fun u ↦ by
      have hbound := hw'_le s(v, u)
      simp only [w, wG, wM, mem_edgeSet] at hbound ⊢
      by_cases hg : G.Adj v u <;> by_cases hm' : M.Adj v u <;>
        by_cases hw1 : 1 ≤ w' s(v, u) <;> simp [H', hg, hm', hw1] at hbound ⊢ <;> omega
    have hsum_upper : H'.degree v ≤ 2 * s := by
      rw [hH'_deg, ← hw'_reg v]
      exact Finset.sum_le_sum fun u _ ↦ hle_upper u
    have hsum_lower : 2 * s ≤ H'.degree v + 1 := by
      calc
        2 * s = ∑ u : V, w' s(v, u) := (hw'_reg v).symm
        _ ≤ ∑ u : V, ((if H'.Adj v u then 1 else 0) + wM s(v, u)) :=
          Finset.sum_le_sum fun u _ ↦ hle_lower u
        _ = H'.degree v + M.degree v := by
          rw [Finset.sum_add_distrib, ← hH'_deg, hsum_ind]
        _ = H'.degree v + 1 := by rw [hM_deg v]
    omega

/-- Every finite `d`-regular simple graph admits a `(k - 1, k)`-factor for every even integer
`k ≤ d`. -/
theorem hasGFFactor_sub_one_of_even_of_isRegularOfDegree [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : Even k) (hkd : k ≤ d) :
    G.HasGFFactor (fun _ ↦ k - 1) (fun _ ↦ k) :=
  hasGFFactor_sub_one_of_even_of_forall_ncard_neighborSet
    (fun v ↦ (G.ncard_neighborSet v).trans (hreg v)) hk hkd

/-- Every finite `d`-regular simple graph admits a spanning subgraph `H' ≤ G` whose neighbor-set
cardinalities all satisfy `k - 1 ≤ (H'.neighborSet v).ncard ≤ k` for any even integer `k ≤ d`. -/
theorem exists_spanning_subgraph_ncard_neighborSet_sub_one_le [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : Even k) (hkd : k ≤ d) :
    ∃ H' : SimpleGraph V,
      H' ≤ G ∧ ∀ v : V, k - 1 ≤ (H'.neighborSet v).ncard ∧ (H'.neighborSet v).ncard ≤ k := by
  simpa only [hasGFFactor_iff, isGFFactor_iff] using
    hasGFFactor_sub_one_of_even_of_isRegularOfDegree hreg hk hkd

/-- Convenience `degree` formulation of `exists_spanning_subgraph_ncard_neighborSet_sub_one_le` on
`[Fintype V]`: every finite `d`-regular simple graph admits a decidable spanning subgraph `H' ≤ G`
with `k - 1 ≤ H'.degree v ≤ k` at every vertex `v` for any even integer `k ≤ d`. -/
theorem exists_spanning_subgraph_degree_sub_one_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : Even k) (hkd : k ≤ d) :
    ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj),
      H' ≤ G ∧ ∀ v : V, k - 1 ≤ H'.degree v ∧ H'.degree v ≤ k := by
  obtain ⟨H', hH'_le, hH'_deg⟩ :=
    exists_spanning_subgraph_ncard_neighborSet_sub_one_le hreg hk hkd
  have : DecidableRel H'.Adj := Classical.decRel H'.Adj
  refine ⟨H', this, hH'_le, fun v ↦ ?_⟩
  rw [← H'.ncard_neighborSet v]
  exact hH'_deg v

end AlmostRegularSubgraphs

section Witnesses

/-- Positive witness: the `4`-regular complete graph `K₅` on `Fin 5` is `(2, 2)`-factorable. -/
theorem isKFactorable_two_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).IsKFactorable 2 2 :=
  isKFactorable_two_of_isRegularOfDegree (r := 2) IsRegularOfDegree.top

/-- Positive witness: the `3`-regular complete graph `K₄` on `Fin 4` admits a `(1, 2)`-factor. -/
theorem hasGFFactor_one_two_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).HasGFFactor (fun _ ↦ 1) (fun _ ↦ 2) :=
  hasGFFactor_sub_one_of_even_of_isRegularOfDegree (d := 3) (k := 2)
    IsRegularOfDegree.top even_two (by decide)

/-- Five-vertex leaf gadget (`K₄ - e` on `{1, 2, 3, 4}` with vertex `0` joined to its two
degree-`2` vertices `1` and `2`), having degree `2` at `0` and degree `3` at `1, 2, 3, 4`. -/
private def cubicLeafGadget : SimpleGraph (Fin 5) where
  Adj x y := (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2)) ∨
    (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ¬ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
  symm.symm _ _ h := by
    rcases h with h1 | h2 | ⟨hx0, hy0, hxy, hnot⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨hy0, hx0, hxy.symm, by tauto⟩)
  loopless.irrefl x h := by
    rcases h with ⟨rfl, h1 | h2⟩ | ⟨rfl, h1 | h2⟩ | ⟨_, _, hne, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact hne rfl

private instance instDecidableRelCubicLeafGadgetAdj : DecidableRel cubicLeafGadget.Adj :=
  fun x y ↦ by
    unfold cubicLeafGadget
    dsimp only
    infer_instance

private lemma degree_cubicLeafGadget_zero : cubicLeafGadget.degree 0 = 2 := by
  have hnf : cubicLeafGadget.neighborFinset 0 = {1, 2} := by
    ext y; fin_cases y <;> decide
  rw [← cubicLeafGadget.card_neighborFinset_eq_degree, hnf]
  decide

private lemma degree_cubicLeafGadget_of_ne_zero {x : Fin 5} (hx : x ≠ 0) :
    cubicLeafGadget.degree x = 3 := by
  fin_cases x
  · exact (hx rfl).elim
  · decide
  · decide
  · decide
  · decide

/-- Structured `16`-vertex `3`-regular bridged graph on `Option (Fin 3 × Fin 5)`. -/
private def sylvesterCubicAux : SimpleGraph (Option (Fin 3 × Fin 5)) where
  Adj
    | none, none => False
    | none, some (_, x) => x = 0
    | some (_, x), none => x = 0
    | some (i, x), some (j, y) => i = j ∧ cubicLeafGadget.Adj x y
  symm.symm
    | none, none, h => h
    | none, some _, h => h
    | some _, none, h => h
    | some _, some _, ⟨hij, hxy⟩ => ⟨hij.symm, cubicLeafGadget.adj_symm hxy⟩
  loopless.irrefl
    | none, h => h
    | some _, ⟨_, hxx⟩ => cubicLeafGadget.loopless.irrefl _ hxx

private instance instDecidableRelSylvesterCubicAuxAdj : DecidableRel sylvesterCubicAux.Adj
  | none, none => isFalse id
  | none, some (_, x) => inferInstanceAs (Decidable (x = 0))
  | some (_, x), none => inferInstanceAs (Decidable (x = 0))
  | some (i, x), some (j, y) => inferInstanceAs (Decidable (i = j ∧ cubicLeafGadget.Adj x y))

private lemma isRegularOfDegree_sylvesterCubicAux : sylvesterCubicAux.IsRegularOfDegree 3 := by
  rintro (_ | ⟨i, x⟩)
  · rw [← sylvesterCubicAux.card_neighborFinset_eq_degree]
    let f : Fin 3 → Option (Fin 3 × Fin 5) := fun j ↦ some (j, 0)
    have hf : Function.Injective f := fun a b h ↦ (Prod.mk.inj (Option.some.inj h)).1
    have hnf : sylvesterCubicAux.neighborFinset none = Finset.univ.image f := by
      ext z
      rw [mem_neighborFinset, Finset.mem_image]
      rcases z with _ | ⟨j, y⟩ <;> simp [f, sylvesterCubicAux, eq_comm]
    rw [hnf, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  · rw [← sylvesterCubicAux.card_neighborFinset_eq_degree]
    let f : Fin 5 → Option (Fin 3 × Fin 5) := fun y ↦ some (i, y)
    have hf : Function.Injective f := fun a b h ↦ (Prod.mk.inj (Option.some.inj h)).2
    let S := (cubicLeafGadget.neighborFinset x).image f
    have hScard : S.card = cubicLeafGadget.degree x := by
      rw [Finset.card_image_of_injective _ hf, cubicLeafGadget.card_neighborFinset_eq_degree]
    by_cases hx : x = 0
    · subst hx
      have hnf : sylvesterCubicAux.neighborFinset (some (i, 0)) = insert none S := by
        ext z
        rw [mem_neighborFinset]
        rcases z with _ | ⟨j, y⟩ <;> simp [S, f, sylvesterCubicAux, eq_comm, and_comm]
      have hnot : none ∉ S := by simp [S, f]
      rw [hnf, Finset.card_insert_of_notMem hnot, hScard, degree_cubicLeafGadget_zero]
    · have hnf : sylvesterCubicAux.neighborFinset (some (i, x)) = S := by
        ext z
        rw [mem_neighborFinset]
        rcases z with _ | ⟨j, y⟩
        · simp [S, f, sylvesterCubicAux, hx]
        · simp [S, f, sylvesterCubicAux, eq_comm, and_comm]
      rw [hnf, hScard, degree_cubicLeafGadget_of_ne_zero hx]

private lemma not_exists_isKFactor_two_sylvesterCubicAux :
    ¬ ∃ F : SimpleGraph (Option (Fin 3 × Fin 5)), sylvesterCubicAux.IsKFactor F 2 := by
  classical
  rintro ⟨F, hF⟩
  have hev : ∀ v, Even (F.degree v) := fun v ↦ by rw [hF.degree_eq v]; exact even_two
  have hcut := forall_even_degree_iff_forall_even_card_interedges.mp hev
  have hno_bridge : ∀ i : Fin 3, ¬ F.Adj (some (i, 0)) none := fun i hadj ↦ by
    let S : Finset (Option (Fin 3 × Fin 5)) := Finset.univ.image fun x : Fin 5 ↦ some (i, x)
    have hle1 : (F.interedges S Sᶜ).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      have heq : ∀ p ∈ F.interedges S Sᶜ, p = (some (i, 0), none) := fun p hp ↦ by
        obtain ⟨hpS, hpSc, hpAdj⟩ := F.mem_interedges_iff.mp hp
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hpS
        have hGAdj : sylvesterCubicAux.Adj p.1 p.2 := hF.le hpAdj
        rw [← hx] at hGAdj
        rcases hp2_cases : p.2 with _ | ⟨j, y⟩
        · rw [hp2_cases] at hGAdj
          change x = 0 at hGAdj
          exact Prod.ext (by rw [← hx, hGAdj]) hp2_cases
        · rw [hp2_cases] at hGAdj hpSc
          obtain ⟨rfl, -⟩ := hGAdj
          exact (Finset.mem_compl.mp hpSc (Finset.mem_image_of_mem _ (Finset.mem_univ y))).elim
      exact (heq p₁ hp₁).trans (heq p₂ hp₂).symm
    have hevS : Even (F.interedges S Sᶜ).card := hcut S
    have hzero : (F.interedges S Sᶜ).card = 0 := by obtain ⟨m, hm⟩ := hevS; omega
    have hmem : (some (i, 0), none) ∈ F.interedges S Sᶜ := by
      rw [F.mk_mem_interedges_iff]
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), ?_, hadj⟩
      rw [Finset.mem_compl]
      simp [S]
    rw [Finset.card_eq_zero.mp hzero] at hmem
    exact Finset.notMem_empty _ hmem
  have hempty : F.neighborSet none = ∅ := by
    ext w
    simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    have hG := hF.le hadj
    rcases w with _ | ⟨i, x⟩
    · exact hG
    · change x = 0 at hG
      subst hG
      exact hno_bridge i hadj.symm
  have henc := hF.encard_neighborSet none
  simp [hempty] at henc

private def sylvesterCubicEquiv : Option (Fin 3 × Fin 5) ≃ Fin 16 where
  toFun
    | none => 0
    | some (i, x) => ⟨1 + 5 * i.val + x.val, by omega⟩
  invFun k :=
    if hk : k.val = 0 then none
    else some (⟨(k.val - 1) / 5, by omega⟩, ⟨(k.val - 1) % 5, by omega⟩)
  left_inv
    | none => by simp
    | some (i, x) => by
      have hne : 1 + 5 * i.val + x.val ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  right_inv k := by
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rfl
    · simp only [hk, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

/-- **Sylvester's `16`-vertex `3`-regular bridged graph** on `Fin 16`: central vertex `0` is
joined by three bridges to vertices `1, 6, 11`, each serving as the attachment vertex (`% 5 = 0`
after shifting by `-1`) of a `5`-vertex leaf gadget (`K₄ - e` plus a vertex joined to its two
degree-`2` vertices) on `{1..5}`, `{6..10}`, and `{11..15}`. -/
@[expose] def sylvesterCubicGraph : SimpleGraph (Fin 16) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 6 ∨ v = 11)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 6 ∨ u = 11)) ∨
    (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ (u.val - 1) / 5 = (v.val - 1) / 5 ∧
      (((u.val - 1) % 5 = 0 ∧ ((v.val - 1) % 5 = 1 ∨ (v.val - 1) % 5 = 2)) ∨
       ((v.val - 1) % 5 = 0 ∧ ((u.val - 1) % 5 = 1 ∨ (u.val - 1) % 5 = 2)) ∨
       ((u.val - 1) % 5 ≠ 0 ∧ (v.val - 1) % 5 ≠ 0 ∧
         ¬ (((u.val - 1) % 5 = 1 ∧ (v.val - 1) % 5 = 2) ∨
            ((u.val - 1) % 5 = 2 ∧ (v.val - 1) % 5 = 1)))))
  symm.symm u v h := by
    rcases h with h1 | h2 | ⟨hu0, hv0, huv, hdiv, hg⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · refine Or.inr (Or.inr ⟨hv0, hu0, huv.symm, hdiv.symm, ?_⟩)
      rcases hg with hg1 | hg2 | ⟨ha, hb, hnot⟩
      · exact Or.inr (Or.inl hg1)
      · exact Or.inl hg2
      · exact Or.inr (Or.inr ⟨hb, ha, by tauto⟩)
  loopless.irrefl u h := by
    rcases h with ⟨rfl, h1 | h6 | h11⟩ | ⟨rfl, h1 | h6 | h11⟩ | ⟨_, _, hne, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h6 (by decide)
    · exact absurd h11 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h6 (by decide)
    · exact absurd h11 (by decide)
    · exact hne rfl

/-- Definitional expansion of `SimpleGraph.sylvesterCubicGraph`. -/
theorem sylvesterCubicGraph_def (u v : Fin 16) :
    sylvesterCubicGraph.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 6 ∨ v = 11)) ∨
       (v = 0 ∧ (u = 1 ∨ u = 6 ∨ u = 11)) ∨
       (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ (u.val - 1) / 5 = (v.val - 1) / 5 ∧
         (((u.val - 1) % 5 = 0 ∧ ((v.val - 1) % 5 = 1 ∨ (v.val - 1) % 5 = 2)) ∨
          ((v.val - 1) % 5 = 0 ∧ ((u.val - 1) % 5 = 1 ∨ (u.val - 1) % 5 = 2)) ∨
          ((u.val - 1) % 5 ≠ 0 ∧ (v.val - 1) % 5 ≠ 0 ∧
            ¬ (((u.val - 1) % 5 = 1 ∧ (v.val - 1) % 5 = 2) ∨
               ((u.val - 1) % 5 = 2 ∧ (v.val - 1) % 5 = 1)))))) :=
  rfl

/-- Decidable adjacency on `SimpleGraph.sylvesterCubicGraph`. -/
instance instDecidableRelSylvesterCubicGraphAdj : DecidableRel sylvesterCubicGraph.Adj :=
  fun u v ↦ by
    rw [sylvesterCubicGraph_def]
    infer_instance

/-- Vertex `0` of `SimpleGraph.sylvesterCubicGraph` is adjacent solely to the three bridge
endpoints `1`, `6`, and `11`. -/
@[simp, grind =]
theorem sylvesterCubicGraph_adj_zero_iff (v : Fin 16) :
    sylvesterCubicGraph.Adj 0 v ↔ v = 1 ∨ v = 6 ∨ v = 11 := by
  rw [sylvesterCubicGraph_def]
  constructor
  · rintro (⟨-, hv⟩ | ⟨rfl, h0⟩ | ⟨h0, -⟩)
    · exact hv
    · rcases h0 with h | h | h <;> exact absurd h (by decide)
    · exact (h0 rfl).elim
  · intro hv
    exact Or.inl ⟨rfl, hv⟩

private lemma sylvesterCubicGraph_adj_mk {i j : Fin 3} {x y : Fin 5}
    (hp1 : 1 + 5 * i.val + x.val < 16) (hp2 : 1 + 5 * j.val + y.val < 16) :
    sylvesterCubicGraph.Adj ⟨1 + 5 * i.val + x.val, hp1⟩ ⟨1 + 5 * j.val + y.val, hp2⟩ ↔
      i = j ∧ cubicLeafGadget.Adj x y := by
  rw [sylvesterCubicGraph_def]
  have hi := i.isLt
  have hj := j.isLt
  have hx := x.isLt
  have hy := y.isLt
  have hne1 : (⟨1 + 5 * i.val + x.val, hp1⟩ : Fin 16) ≠ 0 := by
    intro h; have h0 := congrArg Fin.val h; dsimp only at h0; omega
  have hne2 : (⟨1 + 5 * j.val + y.val, hp2⟩ : Fin 16) ≠ 0 := by
    intro h; have h0 := congrArg Fin.val h; dsimp only at h0; omega
  have hdiv1 : (1 + 5 * i.val + x.val - 1) / 5 = i.val := by omega
  have hdiv2 : (1 + 5 * j.val + y.val - 1) / 5 = j.val := by omega
  have hmod1 : (1 + 5 * i.val + x.val - 1) % 5 = x.val := by omega
  have hmod2 : (1 + 5 * j.val + y.val - 1) % 5 = y.val := by omega
  simp only [hne1, hne2, false_and, false_or]
  rw [hdiv1, hdiv2, hmod1, hmod2]
  by_cases hij : i = j
  · subst hij
    have hxy_iff :
        (⟨1 + 5 * i.val + x.val, hp1⟩ : Fin 16) ≠ ⟨1 + 5 * i.val + y.val, hp2⟩ ↔ x ≠ y := by
      refine ⟨fun h hxy ↦ ?_, fun hxy huv ↦ hxy (Fin.ext ?_)⟩
      · subst hxy
        exact h rfl
      · have hv_eq := congrArg Fin.val huv
        dsimp only at hv_eq
        omega
    have hf0 : ∀ z : Fin 5, (z.val = 0) ↔ (z = 0) :=
      fun z ↦ ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
    have hf1 : ∀ z : Fin 5, (z.val = 1) ↔ (z = 1) :=
      fun z ↦ ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
    have hf2 : ∀ z : Fin 5, (z.val = 2) ↔ (z = 2) :=
      fun z ↦ ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
    have hfn0 : ∀ z : Fin 5, (z.val ≠ 0) ↔ (z ≠ 0) := fun z ↦ not_congr (hf0 z)
    rw [hxy_iff, hf0 x, hf0 y, hf1 x, hf1 y, hf2 x, hf2 y, hfn0 x, hfn0 y]
    refine ⟨?_, ?_⟩
    · rintro ⟨-, -, hxy, -, hg⟩
      rcases hg with hA | hB | ⟨hx0, hy0, hnot⟩
      · exact ⟨rfl, Or.inl hA⟩
      · exact ⟨rfl, Or.inr (Or.inl hB)⟩
      · exact ⟨rfl, Or.inr (Or.inr ⟨hx0, hy0, hxy, hnot⟩)⟩
    · rintro ⟨-, hc⟩
      refine ⟨hne1, hne2, cubicLeafGadget.ne_of_adj hc, rfl, ?_⟩
      rcases hc with hA | hB | ⟨hx0, hy0, -, hnot⟩
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr ⟨hx0, hy0, hnot⟩)
  · have hij_val : i.val ≠ j.val := Fin.val_injective.ne hij
    simp [hij, hij_val]

private def sylvesterCubicIso : sylvesterCubicAux ≃g sylvesterCubicGraph where
  toEquiv := sylvesterCubicEquiv
  map_rel_iff' := by
    rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩)
    · simp [sylvesterCubicEquiv, sylvesterCubicAux]
    · change sylvesterCubicGraph.Adj 0 ⟨1 + 5 * j.val + y.val, _⟩ ↔ y = 0
      rw [sylvesterCubicGraph_adj_zero_iff]
      simp only [Fin.ext_iff]
      have hj := j.isLt
      have hy := y.isLt
      omega
    · change sylvesterCubicGraph.Adj ⟨1 + 5 * i.val + x.val, _⟩ 0 ↔ x = 0
      rw [sylvesterCubicGraph.adj_comm, sylvesterCubicGraph_adj_zero_iff]
      simp only [Fin.ext_iff]
      have hi := i.isLt
      have hx := x.isLt
      omega
    · exact sylvesterCubicGraph_adj_mk _ _

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v := by
  rw [← H.ncard_neighborSet, ← G.ncard_neighborSet]
  have hbij : G.neighborSet v ≃ H.neighborSet (e v) :=
    { toFun := fun u ↦ ⟨e u.val, e.map_adj_iff.mpr u.property⟩
      invFun := fun w ↦ ⟨e.symm w.val, by simpa using e.symm.map_adj_iff.mpr w.property⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr hbij.symm

/-- `SimpleGraph.sylvesterCubicGraph` is `3`-regular. -/
theorem isRegularOfDegree_sylvesterCubicGraph : sylvesterCubicGraph.IsRegularOfDegree 3 := by
  intro v
  obtain ⟨u, rfl⟩ := sylvesterCubicIso.surjective v
  rw [iso_degree_eq sylvesterCubicIso u]
  exact isRegularOfDegree_sylvesterCubicAux u

/-- Sharpness witness for `Even d` in `exists_isKFactor_of_even_of_isRegularOfDegree`:
`SimpleGraph.sylvesterCubicGraph` is `3`-regular on `Fin 16`, yet admits no `2`-factor. -/
theorem not_exists_isKFactor_two_sylvesterCubicGraph :
    ¬ ∃ F : SimpleGraph (Fin 16), sylvesterCubicGraph.IsKFactor F 2 := by
  rintro ⟨F, hF⟩
  exact not_exists_isKFactor_two_sylvesterCubicAux ⟨_, hF.congr sylvesterCubicIso.symm⟩

/-- Although `SimpleGraph.sylvesterCubicGraph` admits no `2`-factor, it is `3`-regular and
therefore admits a `(1, 2)`-factor by `hasGFFactor_sub_one_of_even_of_isRegularOfDegree`. -/
theorem hasGFFactor_one_two_sylvesterCubicGraph :
    sylvesterCubicGraph.HasGFFactor (fun _ ↦ 1) (fun _ ↦ 2) :=
  hasGFFactor_sub_one_of_even_of_isRegularOfDegree
    isRegularOfDegree_sylvesterCubicGraph even_two (by decide)

end Witnesses

end SimpleGraph
