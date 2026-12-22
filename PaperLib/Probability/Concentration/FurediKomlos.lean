module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Füredi–Komlós Trace Moment Method and Walk Counting

This module develops the deterministic foundation for the Füredi–Komlós (1981) trace moment
method: eigenvalue-power trace expansion and closed-walk trace expansion for real symmetric
matrices, a rooted tree branching inequality, and the Füredi–Komlós four-tag injective counting
bound for canonical closed walks.

## Main declarations

* `Matrix.IsSymm.trace_pow_eq_sum_eigenvalues`, `Matrix.trace_pow_eq_sum_closedWalks`: spectral
  eigenvalue-power trace identity and closed-walk trace expansion.
* `SimpleGraph.treeChild`, `SimpleGraph.activeChildCount`,
  `SimpleGraph.IsTree.sum_activeChildCount_le`: rooted tree branching bound `∑_{m(p) ≥ 2} m(p) ≤
  2|X|`.
* `ProbabilityTheory.walkEdges`, `ProbabilityTheory.walkEdgeMult`,
  `ProbabilityTheory.IsCanonicalClosedWalkAllowLoops`, `ProbabilityTheory.IsCanonicalClosedWalk`,
  `ProbabilityTheory.card_canonicalClosedWalkAllowLoops_le`,
  `ProbabilityTheory.card_canonicalClosedWalks_le`: Füredi–Komlós 4-tag injective walk encoding
  bound.

## References

* Pierfrancesco Dionigi, Dániel Keliger, *The effects of initial conditions on the accuracy of
  mean-field approximations of Markov processes on large random graphs*, arXiv:2506.12872 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### 1. Symmetric Matrix Trace Eigenvalue Sum and Closed-Walk Expansion -/

namespace Matrix

section PowerTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real symmetric matrix `W`, `(W ^ m).trace = ∑ i, λ_i ^ m` for every `m : ℕ`. -/
theorem IsSymm.trace_pow_eq_sum_eigenvalues {W : Matrix ι ι ℝ} (hW : W.IsSymm) (m : ℕ) :
    (W ^ m).trace =
      ∑ i : ι, (Matrix.isHermitian_iff_isSymm.mpr hW).eigenvalues i ^ m := by
  have hH : W.IsHermitian := isHermitian_iff_isSymm.mpr hW
  conv_lhs => rw [hH.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply]
  rw [trace_mul_cycle, ← Unitary.coe_star]
  have hu : (star (hH.eigenvectorUnitary : Matrix ι ι ℝ)) * hH.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [show (↑(star hH.eigenvectorUnitary) : Matrix ι ι ℝ) =
      star (hH.eigenvectorUnitary : Matrix ι ι ℝ) from rfl, hu, one_mul, diagonal_pow]
  simp

end PowerTrace

section ClosedWalkTrace

private def openWalkWeight {ι R : Type*} [Mul R] (W : Matrix ι ι R) (i j : ι) :
    (k : ℕ) → (Fin k → ι) → R
  | 0, _ => W i j
  | k + 1, u => openWalkWeight W i (u (Fin.last k)) k (Fin.init u) * W (u (Fin.last k)) j

private lemma sum_openWalkWeight {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (W : Matrix ι ι R) (i j : ι) (k : ℕ) :
    ∑ u : Fin k → ι, openWalkWeight W i j k u = (W ^ (k + 1)) i j := by
  induction k generalizing j with
  | zero => simp [openWalkWeight]
  | succ k ih =>
    let e : (Fin (k + 1) → ι) ≃ (Fin k → ι) × ι :=
      { toFun := fun u ↦ (Fin.init u, u (Fin.last k))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun u ↦ Fin.snoc_init_self u
        right_inv := fun p ↦ by ext <;> simp }
    have he : ∑ u : Fin (k + 1) → ι, openWalkWeight W i j (k + 1) u =
        ∑ p : (Fin k → ι) × ι, openWalkWeight W i p.2 k p.1 * W p.2 j :=
      Fintype.sum_equiv e _ (fun p ↦ openWalkWeight W i p.2 k p.1 * W p.2 j) fun u ↦ by
        simp [e, openWalkWeight]
    rw [he, Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_mul, ih, pow_succ, Matrix.mul_apply]

private lemma openWalkWeight_eq_closed_prod {ι R : Type*} [CommSemiring R] (W : Matrix ι ι R)
    (i : ι) (k : ℕ) (u : Fin k → ι) :
    openWalkWeight W i i k u =
      ∏ t : Fin (k + 1),
        W ((Fin.cons i u : Fin (k + 1) → ι) t)
          ((Fin.cons i u : Fin (k + 1) → ι)
            ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
  let w : Fin (k + 1) → ι := Fin.cons i u
  have hw0 : w 0 = i := by simp [w]
  have hgen : ∀ (m : ℕ) (hm : m ≤ k) (j : ι) (v : Fin m → ι)
      (_h : ∀ s : Fin m, v s = u ⟨s.val, lt_of_lt_of_le s.isLt hm⟩),
      openWalkWeight W i j m v =
        (∏ t : Fin m,
          W (w ⟨t.val, by omega⟩) (w ⟨t.val + 1, by omega⟩)) *
          W (w ⟨m, Nat.lt_succ_of_le hm⟩) j := by
    intro m
    induction m with
    | zero =>
      intro hm j _ _
      simp [openWalkWeight, hw0]
    | succ m ih =>
      intro hm j v hv
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have hv' : ∀ s : Fin m, Fin.init v s = u ⟨s.val, lt_of_lt_of_le s.isLt hm'⟩ := fun s ↦ by
        simp [Fin.init_def, hv s.castSucc]
      rw [openWalkWeight, ih hm' (v (Fin.last m)) (Fin.init v) hv', Fin.prod_univ_castSucc,
        mul_assoc]
      have hlast : v (Fin.last m) = u ⟨m, lt_of_lt_of_le (Fin.last m).isLt hm⟩ := hv (Fin.last m)
      have hmid : w ⟨m, Nat.lt_succ_of_le hm'⟩ = w ⟨(Fin.last m).val, by omega⟩ := rfl
      have hnext : w ⟨(Fin.last m).val + 1, by omega⟩ =
          u ⟨m, lt_of_lt_of_le (Fin.last m).isLt hm⟩ := by
        simp [w, Fin.cons]
      have hnext' : w ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          u ⟨m, lt_of_lt_of_le (Fin.last m).isLt hm⟩ := by
        simp [w, Fin.cons]
      rw [hlast, hmid, hnext, hnext', mul_assoc]
      rfl
  have h0 := hgen k le_rfl i u (fun _ ↦ rfl)
  rw [h0, Fin.prod_univ_castSucc]
  have hmod_lt : ∀ t : Fin k, (t.val + 1) % (k + 1) = t.val + 1 := fun t ↦
    Nat.mod_eq_of_lt (by omega)
  have hmod_last : (k + 1) % (k + 1) = 0 := Nat.mod_self (k + 1)
  have hprod : ∏ t : Fin k, W (w ⟨t.val, by omega⟩) (w ⟨t.val + 1, by omega⟩) =
      ∏ t : Fin k, W (w t.castSucc)
        (w ⟨(t.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have ha : (⟨t.val, by omega⟩ : Fin (k + 1)) = t.castSucc := rfl
    have hb : (⟨t.val + 1, by omega⟩ : Fin (k + 1)) =
        ⟨(t.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
      ext; simp [Fin.val_castSucc, hmod_lt t]
    rw [ha, hb]
  rw [hprod]
  congr 1
  have hcast_last : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
  have hzero : (⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
      Fin (k + 1)) = 0 := by
    ext; simp [hmod_last]
  change W (w ⟨k, Nat.lt_succ_of_le le_rfl⟩) i =
    W (w (Fin.last k)) (w ⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
  rw [hcast_last, hzero, hw0]

/-- **Closed-walk trace expansion**: for any `m ≥ 1` and square matrix `W : Matrix ι ι R` over a
commutative semiring `R`, `(W ^ m).trace` equals the sum over all closed walks `w : Fin m → ι`
of `∏ t : Fin m, W (w t) (w ((t + 1) mod m))`. -/
theorem trace_pow_eq_sum_closedWalks {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (W : Matrix ι ι R) {m : ℕ} (hm : 1 ≤ m) :
    (W ^ m).trace =
      ∑ w : Fin m → ι, ∏ t : Fin m, W (w t) (w ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [trace]
  simp_rw [diag_apply, ← sum_openWalkWeight W]
  let e : ι × (Fin k → ι) ≃ (Fin (k + 1) → ι) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun w ↦ (w 0, Fin.tail w)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun w ↦ Fin.cons_self_tail w }
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv e _ (fun w ↦ ∏ t : Fin (k + 1),
    W (w t) (w ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))]
  intro p
  exact openWalkWeight_eq_closed_prod W p.1 k p.2

end ClosedWalkTrace

end Matrix

/-! ### 2. Tree Branching Lemma and Füredi–Komlós Walk-Counting Bound -/

namespace SimpleGraph

section TreeBranching

variable {V : Type*}

/-- Vertex `c` is a child of `p` in `T` rooted at `root` when `T.Adj p c` and `c` is one step
farther from `root` than `p`. -/
def treeChild (T : SimpleGraph V) (root p c : V) : Prop :=
  T.Adj p c ∧ T.dist root c = T.dist root p + 1

/-- Definitional unfolding of `SimpleGraph.treeChild`. -/
theorem treeChild_def (T : SimpleGraph V) (root p c : V) :
    treeChild T root p c ↔ T.Adj p c ∧ T.dist root c = T.dist root p + 1 := by rfl

/-- Unfolding characterization of `SimpleGraph.treeChild`. -/
@[simp, grind =]
theorem treeChild_iff (T : SimpleGraph V) (root p c : V) :
    treeChild T root p c ↔ T.Adj p c ∧ T.dist root c = T.dist root p + 1 := by rfl

/-- Number of children `c` of `p` in `T` rooted at `root` whose subtree contains at least one
vertex of `X`. -/
noncomputable def activeChildCount (T : SimpleGraph V) [Fintype V] (root : V)
    (X : Finset V) (p : V) : ℕ :=
  @Finset.card V (@Finset.filter V
    (fun c ↦ treeChild T root p c ∧ ∃ x ∈ X, ∀ q : T.Walk root x, q.IsPath → c ∈ q.support)
    (fun _ ↦ Classical.propDecidable _) Finset.univ)

/-- Definitional unfolding of `SimpleGraph.activeChildCount`. -/
theorem activeChildCount_def (T : SimpleGraph V) [Fintype V] (root : V) (X : Finset V) (p : V) :
    activeChildCount T root X p =
      @Finset.card V (@Finset.filter V
        (fun c ↦ treeChild T root p c ∧ ∃ x ∈ X, ∀ q : T.Walk root x, q.IsPath → c ∈ q.support)
        (fun _ ↦ Classical.propDecidable _) Finset.univ) := by rfl

/-- When `X = ∅`, every vertex has `activeChildCount = 0`. -/
@[simp]
theorem activeChildCount_empty (T : SimpleGraph V) [Fintype V] (root p : V) :
    activeChildCount T root ∅ p = 0 := by
  classical
  simp [activeChildCount_def]

private lemma IsTree.length_eq_dist {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {q : T.Walk u v} (hq : q.IsPath) : q.length = T.dist u v := by
  obtain ⟨p, hp, hplen⟩ := (hT.connected u v).exists_path_of_dist
  rw [← hplen, Subtype.mk.inj ((hT.isAcyclic.subsingleton_path u v).elim ⟨q, hq⟩ ⟨p, hp⟩)]

private lemma IsTree.mem_subtree_takeUntil {T : SimpleGraph V} (hT : T.IsTree) {root c x : V}
    (hc : ∀ q : T.Walk root x, q.IsPath → c ∈ q.support) {p : T.Walk root c} (hp : p.IsPath)
    {q : T.Walk root x} (hq : q.IsPath) : p.support ⊆ q.support := by
  classical
  have hmem := hc q hq
  have heq : q.takeUntil c hmem = p :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path root c).elim
      ⟨q.takeUntil c hmem, hq.takeUntil hmem⟩ ⟨p, hp⟩)
  rw [← heq]
  exact Walk.support_takeUntil_subset_support q hmem

private lemma IsTree.treeChild_penultimate {T : SimpleGraph V} (hT : T.IsTree) {root c : V}
    (hc : c ≠ root) {q : T.Walk root c} (hq : q.IsPath) :
    treeChild T root q.penultimate c := by
  classical
  have hnil : ¬ q.Nil := hq.nil_iff_eq.not.mpr hc.symm
  have hadj := q.adj_penultimate hnil
  have hq_eq : q.dropLast.concat hadj = q := q.concat_dropLast hadj
  have hdrop_path : q.dropLast.IsPath :=
    Walk.IsPath.mk' (by
      rw [Walk.support_dropLast hnil]
      exact hq.support_nodup.sublist (List.dropLast_sublist _))
  refine ⟨hadj, ?_⟩
  have hlen : q.dropLast.length + 1 = q.length := by
    rw [← hq_eq, Walk.length_concat]
    simp
  rw [← hT.length_eq_dist hq, ← hT.length_eq_dist hdrop_path, hlen]

private lemma IsTree.treeChild_unique_parent {T : SimpleGraph V} (hT : T.IsTree) {root p₁ p₂ c : V}
    (h₁ : treeChild T root p₁ c) (h₂ : treeChild T root p₂ c) : p₁ = p₂ := by
  classical
  obtain ⟨q₁, hq₁⟩ := hT.connected.exists_isPath root p₁
  obtain ⟨q₂, hq₂⟩ := hT.connected.exists_isPath root p₂
  have hnot1 : c ∉ q₁.support := fun hm ↦ by
    have hlen := q₁.length_takeUntil_le_length hm
    have h1 := hT.length_eq_dist (hq₁.takeUntil hm)
    have h2 := hT.length_eq_dist hq₁
    have h3 := h₁.2
    omega
  have hnot2 : c ∉ q₂.support := fun hm ↦ by
    have hlen := q₂.length_takeUntil_le_length hm
    have h1 := hT.length_eq_dist (hq₂.takeUntil hm)
    have h2 := hT.length_eq_dist hq₂
    have h3 := h₂.2
    omega
  have heq : q₁.concat h₁.1 = q₂.concat h₂.1 :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path root c).elim
      ⟨q₁.concat h₁.1, hq₁.concat hnot1 h₁.1⟩ ⟨q₂.concat h₂.1, hq₂.concat hnot2 h₂.1⟩)
  simpa using congrArg Walk.penultimate heq

/-- **Rooted tree branching lemma**: for any finite tree `T`, root `root`, and vertex subset `X`,
if `m p` counts the children of `p` whose subtrees intersect `X`, then
`∑ p, (if 2 ≤ m p then m p else 0) ≤ 2 * X.card`. -/
theorem IsTree.sum_activeChildCount_le [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (root : V) (X : Finset V) :
    ∑ p : V, (if 2 ≤ activeChildCount T root X p then activeChildCount T root X p else 0) ≤
      2 * X.card := by
  classical
  let A : Finset V :=
    Finset.univ.filter fun c ↦ ∃ x ∈ X, ∀ q : T.Walk root x, q.IsPath → c ∈ q.support
  have hchild_mem : ∀ {p c : V}, treeChild T root p c → c ∈ A → p ∈ A := by
    intro p c hpc hcA
    obtain ⟨x, hxX, hx⟩ := (Finset.mem_filter.mp hcA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxX, fun q hq ↦ ?_⟩
    obtain ⟨qp, hqp⟩ := hT.connected.exists_isPath root p
    have hnotc : c ∉ qp.support := fun hm ↦ by
      have h1 := hT.length_eq_dist (hqp.takeUntil hm)
      have h2 := hT.length_eq_dist hqp
      have h3 := qp.length_takeUntil_le_length hm
      have h4 := hpc.2
      omega
    have hc_supp := hT.mem_subtree_takeUntil hx (hqp.concat hnotc hpc.1) hq
    exact hc_supp (Walk.support_subset_support_concat _ _ qp.end_mem_support)
  have hne_root : ∀ c ∈ A, ∀ {p}, treeChild T root p c → c ≠ root := by
    intro c _ p hpc heq
    subst heq
    have := hpc.2
    simp at this
  let childrenA (p : V) : Finset V :=
    Finset.univ.filter fun c ↦ treeChild T root p c ∧ c ∈ A
  have hm_eq : ∀ p, activeChildCount T root X p = (childrenA p).card := fun p ↦ by
    simp only [activeChildCount_def, childrenA, A, Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1; ext c; simp
  have hchild_sub : ∀ {p}, childrenA p ⊆ A.erase root := by
    intro p c hc
    obtain ⟨hpc, hcA⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_erase.mpr ⟨hne_root c hcA hpc, hcA⟩
  have hdisj : Set.PairwiseDisjoint (A : Set V) childrenA := by
    intro p₁ _ p₂ _ hne
    change Disjoint (childrenA p₁) (childrenA p₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    exact hne (hT.treeChild_unique_parent
      ((Finset.mem_filter.mp hc₁).2.1) ((Finset.mem_filter.mp hc₂).2.1))
  have hsum_all : ∑ p ∈ A, activeChildCount T root X p ≤ A.card := by
    simp_rw [hm_eq]
    rw [← Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne ↦ hdisj hp₁ hp₂ hne)]
    refine (Finset.card_le_card ?_).trans (Finset.card_le_card (Finset.erase_subset root A))
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨p, _, hcp⟩ := hc
    exact hchild_sub hcp
  have hzero_in_X : ∀ p ∈ A, activeChildCount T root X p = 0 → p ∈ X := by
    intro p hpA hp0
    obtain ⟨x, hxX, hx⟩ := (Finset.mem_filter.mp hpA).2
    by_cases hpx : p = x
    · exact hpx ▸ hxX
    · obtain ⟨q, hq⟩ := hT.connected.exists_isPath root x
      have hpq : p ∈ q.support := hx q hq
      let r := q.dropUntil p hpq
      have hr : r.IsPath := hq.dropUntil hpq
      have hr_nil : ¬ r.Nil := hr.nil_iff_eq.not.mpr fun heq ↦
        hpx (by simpa [r] using heq)
      let c := r.snd
      have hpc_adj : T.Adj p c := r.adj_snd hr_nil
      have hcp_dist : T.dist root c = T.dist root p + 1 := by
        have hqt := hq.takeUntil hpq
        have h_take_spec := q.take_spec hpq
        have hc_not_take : c ∉ (q.takeUntil p hpq).support := by
          intro hct
          have hnodup := hq.support_nodup
          rw [← h_take_spec, Walk.support_append] at hnodup
          exact (List.disjoint_of_nodup_append hnodup) hct
            (by simpa [c, r] using r.snd_mem_tail_support hr_nil)
        have hp_concat : ((q.takeUntil p hpq).concat hpc_adj).IsPath :=
          hqt.concat hc_not_take hpc_adj
        rw [← hT.length_eq_dist hp_concat, Walk.length_concat, hT.length_eq_dist hqt]
      have hcA : c ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxX, fun q' hq' ↦ ?_⟩
        have heq : q' = q := Subtype.mk.inj ((hT.isAcyclic.subsingleton_path root x).elim
          ⟨q', hq'⟩ ⟨q, hq⟩)
        rw [heq]
        have hc_r : c ∈ r.support := by
          rw [← Walk.cons_support_tail hr_nil]
          exact List.mem_cons_of_mem _
            (by rw [Walk.support_tail_of_not_nil r hr_nil]
                exact by simpa [c, r] using r.snd_mem_tail_support hr_nil)
        exact Walk.support_dropUntil_subset_support q hpq hc_r
      have hc_mem : c ∈ childrenA p := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨hpc_adj, hcp_dist⟩, hcA⟩
      have hpos : 0 < activeChildCount T root X p := by
        rw [hm_eq]
        exact Finset.card_pos.mpr ⟨c, hc_mem⟩
      omega
  have houtside : ∀ p ∉ A, activeChildCount T root X p = 0 := by
    intro p hpA
    rw [hm_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    exact hpA (hchild_mem (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2)
  let A₀ := A.filter fun p ↦ activeChildCount T root X p = 0
  let A₁ := A.filter fun p ↦ activeChildCount T root X p = 1
  let A₂ := A.filter fun p ↦ 2 ≤ activeChildCount T root X p
  have h1 : A = A₀ ∪ (A₁ ∪ A₂) := by
    ext p; simp only [A₀, A₁, A₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; by_cases h0 : activeChildCount T root X p = 0
      · exact Or.inl ⟨hp, h0⟩
      · by_cases h1' : activeChildCount T root X p = 1
        · exact Or.inr (Or.inl ⟨hp, h1'⟩)
        · exact Or.inr (Or.inr ⟨hp, by omega⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint A₀ (A₁ ∪ A₂) := Finset.disjoint_left.mpr fun p h0 h12 ↦ by
    simp only [A₀, A₁, A₂, Finset.mem_filter, Finset.mem_union] at h0 h12
    omega
  have hd2 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun p h1' h2' ↦ by
    simp only [A₁, A₂, Finset.mem_filter] at h1' h2'
    omega
  have hpart : A.card = A₀.card + A₁.card + A₂.card := by
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  have hsum_split : ∑ p ∈ A, activeChildCount T root X p =
      A₁.card + ∑ p ∈ A₂, activeChildCount T root X p := by
    conv_lhs => rw [h1, Finset.sum_union hd1, Finset.sum_union hd2]
    have hs0 : ∑ p ∈ A₀, activeChildCount T root X p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hs1 : ∑ p ∈ A₁, activeChildCount T root X p = A₁.card := by
      rw [Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    rw [hs0, zero_add, hs1]
  have hA₀_sub : A₀ ⊆ X := fun p hp ↦
    hzero_in_X p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hle_minus : ∑ p ∈ A₂, (activeChildCount T root X p - 1) ≤ A₀.card := by
    have hsum_A₂ : ∑ p ∈ A₂, (activeChildCount T root X p - 1) + A₂.card =
        ∑ p ∈ A₂, activeChildCount T root X p := by
      have hcard_sum : A₂.card = ∑ _ ∈ A₂, 1 := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have := (Finset.mem_filter.mp hp).2
      omega
    omega
  have hmain_A₂ : ∑ p ∈ A₂, activeChildCount T root X p ≤ 2 * X.card := by
    calc ∑ p ∈ A₂, activeChildCount T root X p
        ≤ ∑ p ∈ A₂, 2 * (activeChildCount T root X p - 1) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have := (Finset.mem_filter.mp hp).2
          omega
      _ = 2 * ∑ p ∈ A₂, (activeChildCount T root X p - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * A₀.card := Nat.mul_le_mul_left 2 hle_minus
      _ ≤ 2 * X.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hA₀_sub)
  have hsum_univ :
      ∑ p : V, (if 2 ≤ activeChildCount T root X p then activeChildCount T root X p else 0) =
        ∑ p ∈ A₂, activeChildCount T root X p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₂]
    exact ⟨fun h ↦ ⟨by_contra fun hp ↦ by have := houtside p hp; omega, h⟩, fun h ↦ h.2⟩
  exact hsum_univ ▸ hmain_A₂

end TreeBranching

end SimpleGraph

namespace ProbabilityTheory

section WalkCounting

/-- The finset of undirected edges traversed by a walk `w : Fin (m + 1) → ι`. -/
def walkEdges {m : ℕ} {ι : Type*} [DecidableEq ι] (w : Fin (m + 1) → ι) : Finset (Sym2 ι) :=
  Finset.univ.image fun t : Fin m ↦ s(w t.castSucc, w t.succ)

/-- Definitional unfolding of `ProbabilityTheory.walkEdges`. -/
theorem walkEdges_def {m : ℕ} {ι : Type*} [DecidableEq ι] (w : Fin (m + 1) → ι) :
    walkEdges w = Finset.univ.image fun t : Fin m ↦ s(w t.castSucc, w t.succ) := by rfl

/-- Membership characterization for `ProbabilityTheory.walkEdges`. -/
theorem mem_walkEdges_iff {m : ℕ} {ι : Type*} [DecidableEq ι] (w : Fin (m + 1) → ι)
    {a : Sym2 ι} :
    a ∈ walkEdges w ↔ ∃ t : Fin m, s(w t.castSucc, w t.succ) = a := by
  simp [walkEdges_def]

/-- Multiplicity (number of traversals) of an undirected pair `a` in a walk `w`. -/
def walkEdgeMult {m : ℕ} {ι : Type*} [DecidableEq ι] (w : Fin (m + 1) → ι) (a : Sym2 ι) : ℕ :=
  #(Finset.univ.filter fun t : Fin m ↦ s(w t.castSucc, w t.succ) = a)

/-- Definitional unfolding of `ProbabilityTheory.walkEdgeMult`. -/
theorem walkEdgeMult_def {m : ℕ} {ι : Type*} [DecidableEq ι] (w : Fin (m + 1) → ι)
    (a : Sym2 ι) :
    walkEdgeMult w a = #(Finset.univ.filter fun t : Fin m ↦ s(w t.castSucc, w t.succ) = a) := by
  rfl

/-- An edge not traversed by `w` has multiplicity `0`. -/
@[simp]
theorem walkEdgeMult_eq_zero_of_notMem {m : ℕ} {ι : Type*} [DecidableEq ι]
    (w : Fin (m + 1) → ι) {a : Sym2 ι} (ha : a ∉ walkEdges w) :
    walkEdgeMult w a = 0 := by
  rw [walkEdgeMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  exact ha (mem_walkEdges_iff w |>.mpr ⟨t, (Finset.mem_filter.mp ht).2⟩)

/-- Canonical Füredi–Komlós closed walk (allowing possible self-loops) of length `2 * k` on `v`
vertices with `e` distinct `Sym2` pairs, starting and ending at `0`, visiting `Fin v` surjectively
in increasing first-appearance order `0, 1, …, v - 1`, and traversing every edge in `walkEdges w`
at least twice. -/
def IsCanonicalClosedWalkAllowLoops (k v e : ℕ) (w : Fin (2 * k + 1) → Fin v) : Prop :=
  (w 0).val = 0 ∧
  (w (Fin.last (2 * k))).val = 0 ∧
  Function.Surjective w ∧
  (∀ (t : Fin (2 * k + 1)) (x : Fin v), x < w t → ∃ s : Fin (2 * k + 1), s < t ∧ w s = x) ∧
  (walkEdges w).card = e ∧
  (∀ a ∈ walkEdges w, 2 ≤ walkEdgeMult w a)

/-- Canonical Füredi–Komlós closed walk of length `2 * k` on `v` vertices with `e` distinct
undirected edges, starting and ending at `0`, with no self-loops, visiting `Fin v` surjectively in
increasing first-appearance order `0, 1, …, v - 1`, and traversing every edge in `walkEdges w` at
least twice. -/
def IsCanonicalClosedWalk (k v e : ℕ) (w : Fin (2 * k + 1) → Fin v) : Prop :=
  (w 0).val = 0 ∧
  (w (Fin.last (2 * k))).val = 0 ∧
  (∀ t : Fin (2 * k), w t.castSucc ≠ w t.succ) ∧
  Function.Surjective w ∧
  (∀ (t : Fin (2 * k + 1)) (x : Fin v), x < w t → ∃ s : Fin (2 * k + 1), s < t ∧ w s = x) ∧
  (walkEdges w).card = e ∧
  (∀ a ∈ walkEdges w, 2 ≤ walkEdgeMult w a)

/-- Definitional unfolding of `ProbabilityTheory.IsCanonicalClosedWalk`. -/
theorem isCanonicalClosedWalk_def (k v e : ℕ) (w : Fin (2 * k + 1) → Fin v) :
    IsCanonicalClosedWalk k v e w ↔
      (w 0).val = 0 ∧
      (w (Fin.last (2 * k))).val = 0 ∧
      (∀ t : Fin (2 * k), w t.castSucc ≠ w t.succ) ∧
      Function.Surjective w ∧
      (∀ (t : Fin (2 * k + 1)) (x : Fin v), x < w t → ∃ s : Fin (2 * k + 1), s < t ∧ w s = x) ∧
      (walkEdges w).card = e ∧
      (∀ a ∈ walkEdges w, 2 ≤ walkEdgeMult w a) := by
  rfl

/-- Every loopless canonical closed walk satisfies `IsCanonicalClosedWalkAllowLoops`. -/
theorem IsCanonicalClosedWalk.allowLoops {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalk k v e w) :
    IsCanonicalClosedWalkAllowLoops k v e w :=
  ⟨hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩

private inductive WalkStepTag
  | F
  | P
  | D_unique
  | Choice
  deriving DecidableEq

private def walkStepTagEquivFin4 : WalkStepTag ≃ Fin 4 where
  toFun
    | .F => 0
    | .P => 1
    | .D_unique => 2
    | .Choice => 3
  invFun
    | ⟨0, _⟩ => .F
    | ⟨1, _⟩ => .P
    | ⟨2, _⟩ => .D_unique
    | ⟨3, _⟩ => .Choice
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance : Fintype WalkStepTag :=
  Fintype.ofEquiv (Fin 4) walkStepTagEquivFin4.symm

private def prefixVisited {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ) : Finset (Fin v) :=
  (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t).image w

private def prefixFirstTime {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ)
    (x : Fin v) : Fin (m + 1) :=
  if h : (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w s = x).Nonempty then
    (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w s = x).min' h
  else 0

private def prefixParent {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ) (x : Fin v) : Fin v :=
  let s := prefixFirstTime w t x
  if 0 < s.val then w ⟨s.val - 1, by omega⟩ else x

private def prefixEdgeCount {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ)
    (a : Sym2 (Fin v)) : ℕ :=
  #(Finset.univ.filter fun s : Fin m ↦ s.val < t ∧ s(w s.castSucc, w s.succ) = a)

private def prefixOneVisitChildren {m v : ℕ} (w : Fin (m + 1) → Fin v) (t : ℕ)
    (u : Fin v) : Finset (Fin v) :=
  (prefixVisited w t).filter fun c ↦
    c.val ≠ 0 ∧ prefixParent w t c = u ∧ prefixEdgeCount w t s(u, c) = 1

private lemma prefixVisited_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) :
    prefixVisited w₁ t = prefixVisited w₂ t := by
  ext x
  simp only [prefixVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨s, hst, rfl⟩
  · exact ⟨s, hst, (h s hst).symm⟩
  · exact ⟨s, hst, h s hst⟩

private lemma prefixFirstTime_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (x : Fin v) :
    prefixFirstTime w₁ t x = prefixFirstTime w₂ t x := by
  have hfilt : Finset.univ.filter (fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w₁ s = x) =
      Finset.univ.filter (fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w₂ s = x) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hs ↦ ⟨hs.1, h s hs.1 ▸ hs.2⟩, fun hs ↦ ⟨hs.1, (h s hs.1).symm ▸ hs.2⟩⟩
  simp only [prefixFirstTime, hfilt]

private lemma prefixFirstTime_le_of_eq {m v : ℕ} {w : Fin (m + 1) → Fin v} {t : ℕ}
    {s : Fin (m + 1)} (hst : s.val ≤ t) :
    prefixFirstTime w t (w s) ≤ s := by
  have hne : (Finset.univ.filter fun s' : Fin (m + 1) ↦ s'.val ≤ t ∧ w s' = w s).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, rfl⟩⟩
  simpa [prefixFirstTime, hne] using
    Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, rfl⟩)

private lemma prefixFirstTime_spec {m v : ℕ} {w : Fin (m + 1) → Fin v} {t : ℕ} {x : Fin v}
    (hx : x ∈ prefixVisited w t) :
    (prefixFirstTime w t x).val ≤ t ∧ w (prefixFirstTime w t x) = x := by
  simp only [prefixVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hne : (Finset.univ.filter fun s : Fin (m + 1) ↦ s.val ≤ t ∧ w s = x).Nonempty := by
    obtain ⟨s, hst, rfl⟩ := hx; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, rfl⟩⟩
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  simpa [prefixFirstTime, hne] using hmem

private lemma prefixParent_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (x : Fin v) :
    prefixParent w₁ t x = prefixParent w₂ t x := by
  have hft := prefixFirstTime_congr h x
  dsimp only [prefixParent]
  by_cases h1 : 0 < (prefixFirstTime w₁ t x).val
  · have h2 : 0 < (prefixFirstTime w₂ t x).val := hft ▸ h1
    have hle : (prefixFirstTime w₁ t x).val ≤ t := by
      dsimp only [prefixFirstTime] at h1 ⊢
      split_ifs at h1 ⊢ with hne
      · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
      · simp at h1
    have hpre := h ⟨(prefixFirstTime w₁ t x).val - 1, by omega⟩ (by simp; omega)
    simp only [h1, h2, ↓reduceIte]
    rw [hpre]
    congr 1
    exact Fin.ext (by simp [hft])
  · have h2 : ¬ 0 < (prefixFirstTime w₂ t x).val := hft ▸ h1
    simp only [h1, h2, ↓reduceIte]

private lemma prefixEdgeCount_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (a : Sym2 (Fin v)) :
    prefixEdgeCount w₁ t a = prefixEdgeCount w₂ t a := by
  dsimp only [prefixEdgeCount]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hs ↦ ⟨hs.1, ?_⟩, fun hs ↦ ⟨hs.1, ?_⟩⟩
  · have h1 := h s.castSucc (by simp [Fin.val_castSucc]; omega)
    have h2 := h s.succ (by simp; omega)
    simpa [h1, h2] using hs.2
  · have h1 := h s.castSucc (by simp [Fin.val_castSucc]; omega)
    have h2 := h s.succ (by simp; omega)
    simpa [h1, h2] using hs.2

private lemma prefixOneVisitChildren_congr {m v : ℕ} {w₁ w₂ : Fin (m + 1) → Fin v} {t : ℕ}
    (h : ∀ s : Fin (m + 1), s.val ≤ t → w₁ s = w₂ s) (u : Fin v) :
    prefixOneVisitChildren w₁ t u = prefixOneVisitChildren w₂ t u := by
  dsimp only [prefixOneVisitChildren]
  rw [prefixVisited_congr h]
  ext c
  simp only [Finset.mem_filter, prefixParent_congr h c, prefixEdgeCount_congr h s(u, c)]

private lemma prefixFirstTime_eq_of_mem {m v : ℕ} {w : Fin (m + 1) → Fin v} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {x : Fin v} (hx : x ∈ prefixVisited w t₁) :
    prefixFirstTime w t₁ x = prefixFirstTime w t₂ x := by
  obtain ⟨hle1, hw1⟩ := prefixFirstTime_spec hx
  have hx2 : x ∈ prefixVisited w t₂ := by
    simp only [prefixVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨s, hs.trans ht, rfl⟩
  obtain ⟨hle2, hw2⟩ := prefixFirstTime_spec hx2
  refine le_antisymm ?_ ?_
  · have h1 := prefixFirstTime_le_of_eq (w := w) (t := t₂) (s := prefixFirstTime w t₁ x)
      (hle1.trans ht)
    rw [hw1] at h1
    have h2 := prefixFirstTime_le_of_eq (w := w) (t := t₁) (s := prefixFirstTime w t₂ x)
      (le_trans h1 hle1)
    rwa [hw2] at h2
  · have h1 := prefixFirstTime_le_of_eq (w := w) (t := t₂) (s := prefixFirstTime w t₁ x)
      (hle1.trans ht)
    rwa [hw1] at h1

private lemma prefixParent_eq_of_mem {m v : ℕ} {w : Fin (m + 1) → Fin v} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {x : Fin v} (hx : x ∈ prefixVisited w t₁) :
    prefixParent w t₁ x = prefixParent w t₂ x := by
  simp only [prefixParent, prefixFirstTime_eq_of_mem ht hx]

private lemma prefixVisited_F_succ {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalkAllowLoops k v e w) {t : Fin (2 * k)}
    (hnew : w t.succ ∉ prefixVisited w t.val) :
    (w t.succ).val = (prefixVisited w t.val).card := by
  have hlt : ∀ x : Fin v, x < w t.succ → x ∈ prefixVisited w t.val := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := hw.2.2.2.1 t.succ x hx
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change s.val < t.val + 1 at hs
    omega
  have hge : ∀ x ∈ prefixVisited w t.val, x < w t.succ := by
    intro x hx
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with rfl | hgt
    · exact hnew hx
    · simp only [prefixVisited, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', hs', hws'⟩ := hw.2.2.2.1 s (w t.succ) hgt
      apply hnew
      refine Finset.mem_image.mpr ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hws'⟩
      have : s'.val < s.val := hs'
      omega
  have heq : prefixVisited w t.val = Finset.univ.filter (fun x : Fin v ↦ x < w t.succ) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hge x, hlt x⟩
  rw [heq]
  have hinj : #(Finset.univ.filter fun x : Fin v ↦ x < w t.succ) = (w t.succ).val := by
    trans #(Finset.univ.image (Fin.castLE (le_of_lt (w t.succ).isLt) :
      Fin (w t.succ).val → Fin v))
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
        Fin.val_castLE]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ by
        change x.val < (w t.succ).val
        rw [← hy]
        exact y.isLt⟩
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  exact hinj.symm

private lemma discoveryTree_isTree {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalkAllowLoops k v e w) :
    ∃ T : SimpleGraph (Fin v), T.IsTree ∧
      (∀ x y : Fin v, T.Adj x y ↔
        (x.val ≠ 0 ∧ prefixParent w (2 * k) x = y) ∨
          (y.val ≠ 0 ∧ prefixParent w (2 * k) y = x)) ∧
      (∀ x : Fin v, x.val ≠ 0 → prefixParent w (2 * k) x < x) ∧
      (∀ x : Fin v, x.val ≠ 0 → 0 < (prefixFirstTime w (2 * k) x).val) := by
  have hv_pos : 0 < v := Nat.zero_lt_of_lt (w 0).isLt
  have hmem_all : ∀ x : Fin v, x ∈ prefixVisited w (2 * k) := fun x ↦ by
    obtain ⟨s, hs⟩ := hw.2.2.1 x
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_succ_iff.mp s.isLt⟩, hs⟩
  have hft_pos : ∀ x : Fin v, x.val ≠ 0 → 0 < (prefixFirstTime w (2 * k) x).val := fun x hx ↦ by
    obtain ⟨_, hweq⟩ := prefixFirstTime_spec (hmem_all x)
    by_contra h0
    have hz : (prefixFirstTime w (2 * k) x).val = 0 := by omega
    have hz' : prefixFirstTime w (2 * k) x = 0 := Fin.ext hz
    rw [hz'] at hweq
    exact hx ((congrArg Fin.val hweq).symm.trans hw.1)
  have hpar_lt : ∀ x : Fin v, x.val ≠ 0 → prefixParent w (2 * k) x < x := by
    intro x hx
    have hpos := hft_pos x hx
    obtain ⟨_, hweq⟩ := prefixFirstTime_spec (hmem_all x)
    have hpar_eq : prefixParent w (2 * k) x =
        w ⟨(prefixFirstTime w (2 * k) x).val - 1, by omega⟩ := by
      simp [prefixParent, hpos]
    rw [hpar_eq]
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hgt
    · have hle := prefixFirstTime_le_of_eq (w := w) (t := 2 * k)
        (s := ⟨(prefixFirstTime w (2 * k) x).val - 1, by omega⟩) (by omega)
      rw [← heq] at hle
      change (prefixFirstTime w (2 * k) x).val ≤ (prefixFirstTime w (2 * k) x).val - 1 at hle
      omega
    · obtain ⟨s, hs_lt, hws⟩ := hw.2.2.2.1
        ⟨(prefixFirstTime w (2 * k) x).val - 1, by omega⟩ x hgt
      have hle := prefixFirstTime_le_of_eq (w := w) (t := 2 * k) (s := s) (by
        have := s.isLt; omega)
      rw [hws] at hle
      have : s.val < (prefixFirstTime w (2 * k) x).val - 1 := hs_lt
      have : (prefixFirstTime w (2 * k) x).val ≤ s.val := hle
      omega
  let T : SimpleGraph (Fin v) :=
    { Adj := fun x y ↦ (x.val ≠ 0 ∧ prefixParent w (2 * k) x = y) ∨
        (y.val ≠ 0 ∧ prefixParent w (2 * k) y = x)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨hx, heq⟩ | ⟨hx, heq⟩ <;> exact (hpar_lt x hx).ne heq⟩ }
  have hacyc : T.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (id : Fin v → Fin v)
      fun a u z hau haz hu ha_z ↦ ?_
    rcases hau with ⟨ha0, rfl⟩ | ⟨hu0, rfl⟩
    · rcases haz with ⟨_, rfl⟩ | ⟨hz0, rfl⟩
      · rfl
      · exact False.elim ((hpar_lt z hz0).not_ge ha_z)
    · exact False.elim ((hpar_lt u hu0).not_ge hu)
  have hconn : T.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨0, hv_pos⟩⟩⟩
    have hreach0 : ∀ n (x : Fin v), x.val < n → T.Reachable x ⟨0, hv_pos⟩ := by
      intro n
      induction n with
      | zero => intro x hx; omega
      | succ n ih =>
        intro x hx
        by_cases hx0 : x.val = 0
        · rw [show x = ⟨0, hv_pos⟩ from Fin.ext hx0]
        · have hlt := hpar_lt x hx0
          have hadj : T.Adj x (prefixParent w (2 * k) x) := Or.inl ⟨hx0, rfl⟩
          exact hadj.reachable.trans (ih (prefixParent w (2 * k) x) (by
            have : (prefixParent w (2 * k) x).val < x.val := hlt
            omega))
    intro u z
    exact (hreach0 v u u.isLt).trans (hreach0 v z z.isLt).symm
  exact ⟨T, ⟨hconn, hacyc⟩, fun _ _ ↦ Iff.rfl, hpar_lt, hft_pos⟩

private lemma discoveryTree_dist_parent {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (_hw : IsCanonicalClosedWalkAllowLoops k v e w) {T : SimpleGraph (Fin v)} (hT : T.IsTree)
    (hT_adj : ∀ x y : Fin v, T.Adj x y ↔
      (x.val ≠ 0 ∧ prefixParent w (2 * k) x = y) ∨
        (y.val ≠ 0 ∧ prefixParent w (2 * k) y = x))
    (hpar_lt : ∀ x : Fin v, x.val ≠ 0 → prefixParent w (2 * k) x < x) :
    ∀ z : Fin v, z.val ≠ 0 →
      T.dist ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ z =
        T.dist ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ (prefixParent w (2 * k) z) + 1 := by
  let r : Fin v := ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩
  have hex : ∀ n (z : Fin v), z.val < n →
      ∃ q : T.Walk r z, q.IsPath ∧ ∀ y ∈ q.support, y ≤ z := by
    intro n
    induction n with
    | zero => intro z hz; omega
    | succ n ih =>
      intro z hz
      by_cases hz0 : z.val = 0
      · refine ⟨(SimpleGraph.Walk.nil : T.Walk r r).copy rfl (Fin.ext hz0).symm, ?_, fun y hy ↦ ?_⟩
        · simp
        · have hy0 : y = r := by simpa using hy
          rw [hy0, show z = r from Fin.ext hz0]
      · have hlt : prefixParent w (2 * k) z < z := hpar_lt z hz0
        obtain ⟨qp, hqp, hle⟩ := ih (prefixParent w (2 * k) z) (by
          have : (prefixParent w (2 * k) z).val < z.val := hlt
          omega)
        have hnot : z ∉ qp.support := fun hm ↦ (hle z hm).not_gt hlt
        have hadj : T.Adj (prefixParent w (2 * k) z) z := (hT_adj _ _).mpr (Or.inr ⟨hz0, rfl⟩)
        refine ⟨qp.concat hadj, hqp.concat hnot hadj, fun y hy ↦ ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact (hle y hy).trans hlt.le
        · exact le_rfl
  intro z hz0
  obtain ⟨qp, hqp, hle⟩ := hex v (prefixParent w (2 * k) z) (prefixParent w (2 * k) z).isLt
  have hlt := hpar_lt z hz0
  have hnot : z ∉ qp.support := fun hm ↦ (hle z hm).not_gt hlt
  have hadj : T.Adj (prefixParent w (2 * k) z) z := (hT_adj _ _).mpr (Or.inr ⟨hz0, rfl⟩)
  rw [← hT.length_eq_dist (hqp.concat hnot hadj), SimpleGraph.Walk.length_concat,
    hT.length_eq_dist hqp]

private lemma prefixOneVisitChildren_active {k v e : ℕ} {w : Fin (2 * k + 1) → Fin v}
    (hw : IsCanonicalClosedWalkAllowLoops k v e w) {T : SimpleGraph (Fin v)} (hT : T.IsTree)
    (hT_adj : ∀ x y : Fin v, T.Adj x y ↔
      (x.val ≠ 0 ∧ prefixParent w (2 * k) x = y) ∨
        (y.val ≠ 0 ∧ prefixParent w (2 * k) y = x))
    (hpar_lt : ∀ x : Fin v, x.val ≠ 0 → prefixParent w (2 * k) x < x)
    (hft_pos : ∀ x : Fin v, x.val ≠ 0 → 0 < (prefixFirstTime w (2 * k) x).val)
    (X : Finset (Fin v))
    (hX : ∀ t : Fin (2 * k), s(w t.castSucc, w t.succ) ∉ T.edgeSet →
      w t.castSucc ∈ X ∧ w t.succ ∈ X)
    {t : Fin (2 * k)} {c : Fin v}
    (hc : c ∈ prefixOneVisitChildren w t.val (w t.castSucc)) :
    SimpleGraph.treeChild T ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ (w t.castSucc) c ∧
      ∃ x ∈ X, ∀ q : T.Walk ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩ x, q.IsPath → c ∈ q.support := by
  classical
  let r : Fin v := ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩
  let u := w t.castSucc
  have hc_filt := Finset.mem_filter.mp hc
  have hc_vis : c ∈ prefixVisited w t.val := hc_filt.1
  obtain ⟨hc0, hc_par, hc_cnt⟩ := hc_filt.2
  have hle_t : t.val ≤ 2 * k := by omega
  have hc_par_full : prefixParent w (2 * k) c = u :=
    (prefixParent_eq_of_mem hle_t hc_vis).symm.trans hc_par
  have hadj_uc : T.Adj u c := (hT_adj u c).mpr (Or.inr ⟨hc0, hc_par_full⟩)
  have hdist_uc : T.dist r c = T.dist r u + 1 := by
    simpa [hc_par_full] using discoveryTree_dist_parent hw hT hT_adj hpar_lt c hc0
  refine ⟨⟨hadj_uc, hdist_uc⟩, ?_⟩
  let S_c : Set (Fin v) := {y | ∀ q : T.Walk r y, q.IsPath → c ∈ q.support}
  have hc_mem_Sc : c ∈ S_c := fun q _ ↦ SimpleGraph.Walk.end_mem_support q
  have hu_not_Sc : u ∉ S_c := fun hu ↦ by
    obtain ⟨qu, hqu⟩ := hT.connected.exists_isPath r u
    have hcm := hu qu hqu
    have h1 := hT.length_eq_dist (hqu.takeUntil hcm)
    have h2 := hT.length_eq_dist hqu
    have h3 := qu.length_takeUntil_le_length hcm
    omega
  have hedge_Sc : ∀ a b : Fin v, T.Adj a b → a ∈ S_c → b ∉ S_c → s(a, b) = s(u, c) := by
    intro a b hadj ha hb
    obtain ⟨qa, hqa⟩ := hT.connected.exists_isPath r a
    have hb_mem : b ∈ qa.support := by
      by_contra hb_not
      exact hb (fun q hq ↦ by
        have heq : q = qa.concat hadj := Subtype.mk.inj ((hT.isAcyclic.subsingleton_path r b).elim
          ⟨q, hq⟩ ⟨qa.concat hadj, hqa.concat hb_not hadj⟩)
        rw [heq, SimpleGraph.Walk.support_concat]
        exact List.mem_append_left _ (ha qa hqa))
    have hnil : ¬ qa.Nil := by
      cases qa with
      | nil => exact False.elim (hadj.ne (by simpa [eq_comm] using hb_mem))
      | cons _ _ => simp
    have hb_pen : b = qa.penultimate := hT.isAcyclic.eq_penultimate_of_adj_end hqa hadj hb_mem
    have hca : c = a := by
      have hca_mem := ha qa hqa
      have h' := qa.adj_penultimate hnil
      have hqa_eq : qa.dropLast.concat h' = qa := qa.concat_dropLast h'
      have hq'p : qa.dropLast.IsPath :=
        SimpleGraph.Walk.IsPath.mk' (by
          rw [SimpleGraph.Walk.support_dropLast hnil]
          exact hqa.support_nodup.sublist (List.dropLast_sublist _))
      have hc_not_q' : c ∉ qa.dropLast.support := fun hcq' ↦ hb (fun q hq ↦ by
        have heq : q = qa.dropLast.copy rfl hb_pen.symm := Subtype.mk.inj
          ((hT.isAcyclic.subsingleton_path r b).elim
            ⟨q, hq⟩ ⟨qa.dropLast.copy rfl hb_pen.symm, by simpa using hq'p⟩)
        rw [heq]; simpa using hcq')
      rw [← hqa_eq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hca_mem
      exact hca_mem.resolve_left hc_not_q'
    subst hca
    have htc : SimpleGraph.treeChild T r b c := by
      rw [hb_pen]
      exact hT.treeChild_penultimate (fun hcr ↦ hu_not_Sc (by
        have hlen0 : T.dist r c = 0 := by rw [hcr]; simp
        omega)) hqa
    have hbu : b = u := hT.treeChild_unique_parent htc ⟨hadj_uc, hdist_uc⟩
    rw [hbu, Sym2.eq_swap]
  have hft_c := prefixFirstTime_eq_of_mem hle_t hc_vis
  have hft_c_pos : 0 < (prefixFirstTime w t.val c).val := by rw [hft_c]; exact hft_pos c hc0
  obtain ⟨hft_le_t, hw_ft_c⟩ := prefixFirstTime_spec hc_vis
  let s₀ : Fin (2 * k) := ⟨(prefixFirstTime w t.val c).val - 1, by omega⟩
  have hs₀_lt : s₀.val < t.val := by simp only [s₀]; omega
  have hs₀_edge : s(w s₀.castSucc, w s₀.succ) = s(u, c) := by
    have h1 : w s₀.castSucc = u := by
      change w s₀.castSucc = w t.castSucc
      have hpar_eq : prefixParent w t.val c =
          w ⟨(prefixFirstTime w t.val c).val - 1, by omega⟩ := by simp [prefixParent, hft_c_pos]
      rw [← hc_par, hpar_eq]; rfl
    have h2 : w s₀.succ = c := by rw [← hw_ft_c]; congr 1; exact Fin.ext (by simp [s₀]; omega)
    rw [h1, h2]
  have hex_step : ∃ s₁ : Fin (2 * k),
      (prefixFirstTime w t.val c).val ≤ s₁.val ∧ s₁.val < t.val ∧ w s₁.castSucc ∈ S_c ∧
        w s₁.succ ∉ S_c := by
    have hex_n : ∀ n j : ℕ, (prefixFirstTime w t.val c).val ≤ j → (hj : j + n = t.val) →
        w ⟨j, by omega⟩ ∈ S_c →
        ∃ s₁ : Fin (2 * k), (prefixFirstTime w t.val c).val ≤ s₁.val ∧ s₁.val < t.val ∧
          w s₁.castSucc ∈ S_c ∧ w s₁.succ ∉ S_c := by
      intro n
      induction n with
      | zero =>
        intro j _ hj hmem
        have hj_eq : (⟨j, by omega⟩ : Fin (2 * k + 1)) = t.castSucc :=
          Fin.ext (by simp [Fin.val_castSucc]; omega)
        rw [hj_eq] at hmem; exact False.elim (hu_not_Sc hmem)
      | succ n ih =>
        intro j hle_j hj hmem
        let s₁ : Fin (2 * k) := ⟨j, by omega⟩
        by_cases hsucc : w s₁.succ ∈ S_c
        · exact ih (j + 1) (by omega) (by omega) (by simpa [s₁, Fin.succ] using hsucc)
        · exact ⟨s₁, hle_j, by simp [s₁]; omega, hmem, hsucc⟩
    exact hex_n (t.val -
      (prefixFirstTime w t.val c).val) (prefixFirstTime w t.val c).val le_rfl (by omega)
      (by simpa [hw_ft_c] using hc_mem_Sc)
  obtain ⟨s₁, hs₁_ge, hs₁_lt, hs₁_in, hs₁_out⟩ := hex_step
  have hs₁_nonTree : s(w s₁.castSucc, w s₁.succ) ∉ T.edgeSet := by
    intro hmem
    have heq : s(w s₁.castSucc, w s₁.succ) = s(u, c) := hedge_Sc _ _ hmem hs₁_in hs₁_out
    have hs_ne : s₀ ≠ s₁ := fun heq_s ↦ by
      have := congrArg Fin.val heq_s; simp only [s₀] at this; omega
    have hcard_ge : 2 ≤ prefixEdgeCount w t.val s(u, c) := by
      have hsub : {s₀, s₁} ⊆ Finset.univ.filter
          (fun s : Fin (2 * k) ↦ s.val < t.val ∧ s(w s.castSucc, w s.succ) = s(u, c)) := by
        intro s hs; rw [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_lt, hs₀_edge⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_lt, heq⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hs_ne] at h2; exact h2
    dsimp only [u] at hcard_ge; omega
  exact ⟨w s₁.castSucc, (hX s₁ hs₁_nonTree).1, hs₁_in⟩

/-- **Füredi–Komlós canonical walk counting bound** (allowing possible self-loops): for `k ≥ 1`,
`1 ≤ v ≤ k + 1`, `e ≤ k`, the number of canonical closed walks (with or without self-loops) of
length `2 * k` on `v` vertices with `e` distinct `Sym2` pairs is at most
`4 ^ (2 * k) * (k + 1) ^ (6 * (e + 1 - v) + (2 * k - 2 * e))`. -/
theorem card_canonicalClosedWalkAllowLoops_le {k v e : ℕ} (_hk : 1 ≤ k) (hv1 : 1 ≤ v)
    (hvk : v ≤ k + 1) (_hek : e ≤ k) :
    Nat.card {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w} ≤
      4 ^ (2 * k) * (k + 1) ^ (6 * (e + 1 - v) + (2 * k - 2 * e)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let B : ℕ := 6 * (e + 1 - v) + (2 * k - 2 * e)
  let Wset := Finset.univ.filter fun w : Fin (2 * k + 1) → Fin v ↦
    IsCanonicalClosedWalkAllowLoops k v e w
  let stepTag (w : Fin (2 * k + 1) → Fin v) (t : Fin (2 * k)) : WalkStepTag :=
    let u := w t.castSucc
    let y := w t.succ
    if y ∉ prefixVisited w t.val then WalkStepTag.F
    else if u.val ≠ 0 ∧ prefixParent w t.val u = y then WalkStepTag.P
    else if y ∈ prefixOneVisitChildren w t.val u ∧ (prefixOneVisitChildren w t.val u).card = 1 then
      WalkStepTag.D_unique
    else WalkStepTag.Choice
  have hchoice_le : ∀ w ∈ Wset, #(Finset.univ.filter fun t : Fin (2 * k) ↦
      stepTag w t = WalkStepTag.Choice) ≤ B := by
    intro w hw_mem
    have hw : IsCanonicalClosedWalkAllowLoops k v e w := (Finset.mem_filter.mp hw_mem).2
    obtain ⟨T, hT, hT_adj, hpar_lt, hft_pos⟩ := discoveryTree_isTree hw
    have hT_sub : T.edgeFinset ⊆ walkEdges w := by
      intro a ha
      rw [SimpleGraph.mem_edgeFinset] at ha
      induction a using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet, hT_adj] at ha
      have hft_step : ∀ z : Fin v, z.val ≠ 0 →
          s(prefixParent w (2 * k) z, z) ∈ walkEdges w := fun z hz0 ↦ by
        have hmem_z : z ∈ prefixVisited w (2 * k) := by
          obtain ⟨s, hs⟩ := hw.2.2.1 z
          exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_succ_iff.mp s.isLt⟩, hs⟩
        have hpos := hft_pos z hz0
        obtain ⟨hle, hweq⟩ := prefixFirstTime_spec hmem_z
        let s₀ : Fin (2 * k) := ⟨(prefixFirstTime w (2 * k) z).val - 1, by omega⟩
        refine (mem_walkEdges_iff w).mpr ⟨s₀, ?_⟩
        have h1 : w s₀.castSucc = prefixParent w (2 * k) z := by
          dsimp only [prefixParent]; simp only [hpos, ↓reduceIte]; rfl
        have h2 : w s₀.succ = z := by rw [← hweq]; congr 1; ext; simp [s₀]; omega
        rw [h1, h2]
      rcases ha with ⟨hx0, rfl⟩ | ⟨hy0, rfl⟩
      · rw [Sym2.eq_swap]; exact hft_step x hx0
      · exact hft_step y hy0
    let N := walkEdges w \ T.edgeFinset
    have hN_card : N.card = e + 1 - v := by
      have hT_card := hT.card_edgeFinset
      rw [Fintype.card_fin] at hT_card
      rw [Finset.card_sdiff_of_subset hT_sub, hw.2.2.2.2.1]; omega
    let X : Finset (Fin v) := N.biUnion fun a ↦ Finset.univ.filter (· ∈ a)
    have hX_card : X.card ≤ 2 * (e + 1 - v) := by
      calc X.card
          ≤ ∑ a ∈ N, #(Finset.univ.filter (· ∈ a)) := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ N, 2 := Finset.sum_le_sum fun a _ ↦ by
            induction a using Sym2.ind with | _ x y =>
            have hsub : Finset.univ.filter (· ∈ s(x, y)) ⊆ ({x, y} : Finset (Fin v)) :=
              fun z hz ↦ by simpa [Sym2.mem_iff] using (Finset.mem_filter.mp hz).2
            exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        _ = 2 * N.card := by simp [mul_comm]
        _ = 2 * (e + 1 - v) := by rw [hN_card]
    have hX_nonTree : ∀ t : Fin (2 * k), s(w t.castSucc, w t.succ) ∉ T.edgeSet →
        w t.castSucc ∈ X ∧ w t.succ ∈ X := fun t ht ↦ by
      have ha_mem : s(w t.castSucc, w t.succ) ∈ N := Finset.mem_sdiff.mpr
        ⟨(mem_walkEdges_iff w).mpr ⟨t, rfl⟩, by simpa [SimpleGraph.mem_edgeFinset] using ht⟩
      exact ⟨Finset.mem_biUnion.mpr ⟨_, ha_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩,
        Finset.mem_biUnion.mpr ⟨_, ha_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
    let C := Finset.univ.filter fun t : Fin (2 * k) ↦ stepTag w t = WalkStepTag.Choice
    let C_ex := C.filter fun t ↦ 2 ≤ prefixEdgeCount w t.val s(w t.castSucc, w t.succ)
    let C_nt := C.filter fun t ↦
      s(w t.castSucc, w t.succ) ∉ T.edgeSet ∧ prefixEdgeCount w t.val s(w t.castSucc, w t.succ) < 2
    let C_br := C.filter fun t ↦
      s(w t.castSucc, w t.succ) ∈ T.edgeSet ∧ prefixEdgeCount w t.val s(w t.castSucc, w t.succ) < 2
    have hC_sub : C ⊆ C_ex ∪ (C_nt ∪ C_br) := fun t ht ↦ by
      simp only [C_ex, C_nt, C_br, Finset.mem_union, Finset.mem_filter]
      by_cases h2 : 2 ≤ prefixEdgeCount w t.val s(w t.castSucc, w t.succ)
      · exact Or.inl ⟨ht, h2⟩
      · by_cases hT_mem : s(w t.castSucc, w t.succ) ∈ T.edgeSet
        · exact Or.inr (Or.inr ⟨ht, hT_mem, by omega⟩)
        · exact Or.inr (Or.inl ⟨ht, hT_mem, by omega⟩)
    have h_cnt_inj : ∀ (a : Sym2 (Fin v)) {t₁ t₂ : Fin (2 * k)},
        s(w t₁.castSucc, w t₁.succ) = a → s(w t₂.castSucc, w t₂.succ) = a →
        t₁ < t₂ → prefixEdgeCount w t₁.val a < prefixEdgeCount w t₂.val a := by
      intro a t₁ t₂ h₁ h₂ hlt
      have hsub : Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t₁.val ∧
          s(w s.castSucc, w s.succ) = a) ⊆
          Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t₂.val ∧
            s(w s.castSucc, w s.succ) = a) := fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2.1.trans hlt, hs.2.2⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
        have ht₁_in : t₁ ∈ Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t₁.val ∧
            s(w s.castSucc, w s.succ) = a) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h₁⟩
        exact lt_irrefl t₁.val (Finset.mem_filter.mp ht₁_in).2.1⟩)
    have hC_ex_le : C_ex.card ≤ 2 * k - 2 * e := by
      have hpart_ex : C_ex ⊆ (walkEdges w).biUnion fun a ↦ Finset.univ.filter fun t : Fin (2 * k) ↦
          s(w t.castSucc, w t.succ) = a ∧ 2 ≤ prefixEdgeCount w t.val a := fun t ht ↦
        Finset.mem_biUnion.mpr ⟨s(w t.castSucc, w t.succ), (mem_walkEdges_iff w).mpr ⟨t, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp ht).2⟩⟩
      have hcard_a : ∀ a ∈ walkEdges w,
          #(Finset.univ.filter fun t : Fin (2 * k) ↦
            s(w t.castSucc, w t.succ) = a ∧ 2 ≤ prefixEdgeCount w t.val a) ≤
            walkEdgeMult w a - 2 := by
        intro a ha
        let f : Fin (2 * k) → ℕ := fun t ↦ prefixEdgeCount w t.val a - 2
        refine (Finset.card_le_card_of_injOn f
          (t := Finset.range (walkEdgeMult w a - 2)) ?_ ?_).trans (by simp)
        · exact fun t ht ↦ by
            have ht' := (Finset.mem_filter.mp ht).2
            rw [Finset.mem_coe, Finset.mem_range]
            have hlt_mult : prefixEdgeCount w t.val a < walkEdgeMult w a := by
              rw [walkEdgeMult_def, prefixEdgeCount]
              have hsub : Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t.val ∧
                  s(w s.castSucc, w s.succ) = a) ⊆
                  Finset.univ.filter (fun s : Fin (2 * k) ↦ s(w s.castSucc, w s.succ) = a) :=
                fun s hs ↦ by rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2.2⟩
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
                have ht_in : t ∈ Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < t.val ∧
                    s(w s.castSucc, w s.succ) = a) := by
                  rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.1⟩
                exact lt_irrefl t.val (Finset.mem_filter.mp ht_in).2.1⟩)
            change prefixEdgeCount w t.val a - 2 < walkEdgeMult w a - 2; omega
        · intro t₁ ht₁ t₂ ht₂ hfeq
          have ht₁' := (Finset.mem_filter.mp ht₁).2; have ht₂' := (Finset.mem_filter.mp ht₂).2
          rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
          · have := h_cnt_inj a ht₁'.1 ht₂'.1 hlt; dsimp only [f] at hfeq; omega
          · rfl
          · have := h_cnt_inj a ht₂'.1 ht₁'.1 hgt; dsimp only [f] at hfeq; omega
      calc C_ex.card
          ≤ #((walkEdges w).biUnion fun a ↦ Finset.univ.filter fun t : Fin (2 * k) ↦
              s(w t.castSucc, w t.succ) = a ∧ 2 ≤ prefixEdgeCount w t.val a) :=
            Finset.card_le_card hpart_ex
        _ ≤ ∑ a ∈ walkEdges w, #(Finset.univ.filter fun t : Fin (2 * k) ↦
              s(w t.castSucc, w t.succ) = a ∧ 2 ≤ prefixEdgeCount w t.val a) :=
            Finset.card_biUnion_le
        _ ≤ ∑ a ∈ walkEdges w, (walkEdgeMult w a - 2) := Finset.sum_le_sum hcard_a
        _ = 2 * k - 2 * e := by
            have hsum_mult : ∑ a ∈ walkEdges w, walkEdgeMult w a = 2 * k := by
              simp_rw [walkEdgeMult_def, Finset.card_filter]; rw [Finset.sum_comm]
              trans ∑ t : Fin (2 * k), 1
              · refine Finset.sum_congr rfl fun t _ ↦ ?_
                have hmem_t : s(w t.castSucc, w t.succ) ∈ walkEdges w :=
                  (mem_walkEdges_iff w).mpr ⟨t, rfl⟩
                rw [Finset.sum_ite_eq _ (s(w t.castSucc, w t.succ)) (fun _ ↦ (1 : ℕ))]
                simp [hmem_t]
              · simp
            have hsum_sub : ∑ a ∈ walkEdges w, (walkEdgeMult w a - 2) + 2 * e =
                ∑ a ∈ walkEdges w, walkEdgeMult w a := by
              have he2 : 2 * e = ∑ _ ∈ walkEdges w, 2 := by
                rw [Finset.sum_const, hw.2.2.2.2.1, smul_eq_mul, mul_comm]
              rw [he2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have := hw.2.2.2.2.2 a ha; omega
            omega
    have hC_nt_le : C_nt.card ≤ 2 * (e + 1 - v) := by
      let f : Fin (2 * k) → Sym2 (Fin v) × Fin 2 := fun t ↦
        (s(w t.castSucc, w t.succ),
          ⟨min (prefixEdgeCount w t.val s(w t.castSucc, w t.succ)) 1, by omega⟩)
      have hinj : Set.InjOn f (C_nt : Set (Fin (2 * k))) := by
        intro t₁ ht₁ t₂ ht₂ hfeq
        have ht₁' := (Finset.mem_filter.mp ht₁).2; have ht₂' := (Finset.mem_filter.mp ht₂).2
        have hedge : s(w t₁.castSucc, w t₁.succ) = s(w t₂.castSucc, w t₂.succ) :=
          congrArg Prod.fst hfeq
        have hcnt_eq : prefixEdgeCount w t₁.val s(w t₁.castSucc, w t₁.succ) =
            prefixEdgeCount w t₂.val s(w t₁.castSucc, w t₁.succ) := by
          have hv := congrArg (fun p : Sym2 (Fin v) × Fin 2 ↦ p.2.val) hfeq
          dsimp only [f] at hv; rw [← hedge] at hv
          have hlt1 := ht₁'.2; have hlt2 := ht₂'.2; rw [← hedge] at hlt2; omega
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · exact False.elim ((h_cnt_inj _ rfl hedge.symm hlt).ne hcnt_eq)
        · rfl
        · exact False.elim ((h_cnt_inj _ hedge.symm rfl hgt).ne hcnt_eq.symm)
      have hmaps : Set.MapsTo f (C_nt : Set (Fin (2 * k)))
          ((N ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _) : Set _) := by
        intro t ht
        have ht' := (Finset.mem_filter.mp ht).2
        rw [Finset.mem_coe, Finset.mem_product]
        refine ⟨Finset.mem_sdiff.mpr ⟨(mem_walkEdges_iff w).mpr ⟨t, rfl⟩, ?_⟩,
          Finset.mem_univ _⟩
        change s(w t.castSucc, w t.succ) ∉ T.edgeFinset
        simpa [SimpleGraph.mem_edgeFinset] using ht'.1
      calc C_nt.card
          ≤ #(N ×ˢ (Finset.univ : Finset (Fin 2))) := Finset.card_le_card_of_injOn f hmaps hinj
        _ = 2 * N.card := by simp [Finset.card_product, mul_comm]
        _ = 2 * (e + 1 - v) := by rw [hN_card]
    have hC_br_le : C_br.card ≤ 4 * (e + 1 - v) := by
      let r : Fin v := ⟨0, Nat.zero_lt_of_lt (w 0).isLt⟩
      have hbr_prop : ∀ t ∈ C_br,
          2 ≤ SimpleGraph.activeChildCount T r X (w t.castSucc) ∧
          SimpleGraph.treeChild T r (w t.castSucc) (w t.succ) ∧
          (∃ x ∈ X, ∀ q : T.Walk r x, q.IsPath → w t.succ ∈ q.support) ∧
          (w t.succ).val ≠ 0 ∧
          prefixParent w (2 * k) (w t.succ) = w t.castSucc ∧
          prefixEdgeCount w t.val s(w t.castSucc, w t.succ) = 1 := by
        intro t ht
        have ht_filt := Finset.mem_filter.mp ht
        have ht_choice := (Finset.mem_filter.mp ht_filt.1).2
        obtain ⟨ht_T, ht_lt2⟩ := ht_filt.2
        have hy_vis : w t.succ ∈ prefixVisited w t.val := by
          by_contra hnot
          have : stepTag w t = WalkStepTag.F := by simp [stepTag, hnot]
          rw [this] at ht_choice; cases ht_choice
        have hnot_P :
            ¬ ((w t.castSucc).val ≠ 0 ∧ prefixParent w t.val (w t.castSucc) = w t.succ) := by
          intro hP
          have : stepTag w t = WalkStepTag.P := by simp [stepTag, hy_vis, hP]
          rw [this] at ht_choice; cases ht_choice
        have hle_t : t.val ≤ 2 * k := by omega
        have hu_vis : w t.castSucc ∈ prefixVisited w t.val :=
          Finset.mem_image.mpr ⟨t.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
        have hadj_uy : T.Adj (w t.castSucc) (w t.succ) := ht_T
        rw [hT_adj] at hadj_uy
        have hy_par : (w t.succ).val ≠ 0 ∧ prefixParent w (2 * k) (w t.succ) = w t.castSucc := by
          rcases hadj_uy with ⟨hu0, hpu⟩ | hy
          · exact False.elim (hnot_P ⟨hu0, (prefixParent_eq_of_mem hle_t hu_vis).trans hpu⟩)
          · exact hy
        have hy_par_t : prefixParent w t.val (w t.succ) = w t.castSucc :=
          (prefixParent_eq_of_mem hle_t hy_vis).trans hy_par.2
        have hft_y := prefixFirstTime_eq_of_mem hle_t hy_vis
        have hft_y_pos : 0 < (prefixFirstTime w t.val (w t.succ)).val := by
          rw [hft_y]; exact hft_pos _ hy_par.1
        obtain ⟨hft_le, hweq_y⟩ := prefixFirstTime_spec hy_vis
        let s₀ : Fin (2 * k) := ⟨(prefixFirstTime w t.val (w t.succ)).val - 1, by omega⟩
        have hs₀_lt : s₀.val < t.val := by simp only [s₀]; omega
        have hs₀_edge : s(w s₀.castSucc, w s₀.succ) = s(w t.castSucc, w t.succ) := by
          have h1 : w s₀.castSucc = w t.castSucc := by
            have hp : prefixParent w t.val (w t.succ) =
                w ⟨(prefixFirstTime w t.val (w t.succ)).val - 1, by omega⟩ := by
              simp [prefixParent, hft_y_pos]
            rw [← hy_par_t, hp]; rfl
          have h2 : w s₀.succ = w t.succ := by rw [← hweq_y]; congr 1; ext; simp [s₀]; omega
          rw [h1, h2]
        have hcnt_ge1 : 1 ≤ prefixEdgeCount w t.val s(w t.castSucc, w t.succ) :=
          Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_lt, hs₀_edge⟩⟩
        have hcnt_eq1 : prefixEdgeCount w t.val s(w t.castSucc, w t.succ) = 1 := by omega
        have hy_ovc : w t.succ ∈ prefixOneVisitChildren w t.val (w t.castSucc) :=
          Finset.mem_filter.mpr ⟨hy_vis, hy_par.1, hy_par_t, hcnt_eq1⟩
        have hovc_ne1 : (prefixOneVisitChildren w t.val (w t.castSucc)).card ≠ 1 := by
          intro heq1
          have : stepTag w t = WalkStepTag.D_unique := by
            simp [stepTag, hy_vis, hnot_P, hy_ovc, heq1]
          rw [this] at ht_choice; cases ht_choice
        have hovc_ge2 : 2 ≤ (prefixOneVisitChildren w t.val (w t.castSucc)).card := by
          have := Finset.card_pos.mpr ⟨w t.succ, hy_ovc⟩; omega
        have hact_ge2 : 2 ≤ SimpleGraph.activeChildCount T r X (w t.castSucc) := by
          rw [SimpleGraph.activeChildCount_def]; refine hovc_ge2.trans ?_
          convert Finset.card_le_card (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            prefixOneVisitChildren_active hw hT hT_adj hpar_lt hft_pos X hX_nonTree hc⟩)
        have hy_act :=
          prefixOneVisitChildren_active hw hT hT_adj hpar_lt hft_pos X hX_nonTree hy_ovc
        exact ⟨hact_ge2, hy_act.1, hy_act.2, hy_par.1, hy_par.2, hcnt_eq1⟩
      let target : Finset (Fin v) := Finset.univ.filter fun y ↦
        y.val ≠ 0 ∧ 2 ≤ SimpleGraph.activeChildCount T r X (prefixParent w (2 * k) y) ∧
        SimpleGraph.treeChild T r (prefixParent w (2 * k) y) y ∧
        (∃ x ∈ X, ∀ q : T.Walk r x, q.IsPath → y ∈ q.support)
      have hinj_y : Set.InjOn (fun t : Fin (2 * k) ↦ w t.succ) (C_br : Set (Fin (2 * k))) := by
        intro t₁ ht₁ t₂ ht₂ hy_eq; dsimp only at hy_eq
        obtain ⟨_, _, _, _, hp₁, hc₁⟩ := hbr_prop t₁ ht₁
        obtain ⟨_, _, _, _, hp₂, hc₂⟩ := hbr_prop t₂ ht₂
        have hu_eq : w t₁.castSucc = w t₂.castSucc := hp₁.symm.trans (hy_eq ▸ hp₂)
        have hedge : s(w t₁.castSucc, w t₁.succ) = s(w t₂.castSucc, w t₂.succ) := by
          rw [hu_eq, hy_eq]
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · have hlt_cnt := h_cnt_inj s(w t₁.castSucc, w t₁.succ) rfl hedge.symm hlt
          rw [hedge, hc₂] at hlt_cnt; rw [hedge] at hc₁; omega
        · rfl
        · have hlt_cnt := h_cnt_inj s(w t₂.castSucc, w t₂.succ) rfl hedge hgt
          rw [← hedge, hc₁] at hlt_cnt; rw [← hedge] at hc₂; omega
      have hmaps_y : Set.MapsTo (fun t : Fin (2 * k) ↦ w t.succ)
          (C_br : Set (Fin (2 * k))) (target : Set (Fin v)) := by
        intro t ht; obtain ⟨hact, htc, hexX, hy0, hpy, _⟩ := hbr_prop t ht
        rw [Finset.mem_coe]
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hy0, hpy.symm ▸ hact, hpy.symm ▸ htc, hexX⟩
      have htarget_le : target.card ≤ 4 * (e + 1 - v) := by
        have hpart_tgt : target.card = ∑ p : Fin v,
            #(target.filter fun y ↦ prefixParent w (2 * k) y = p) := by
          rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun y h₁ h₂ ↦
            hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
          congr 1; ext y
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun hy ↦ ⟨prefixParent w (2 * k) y, hy, rfl⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
        have hterm_le : ∀ p : Fin v, #(target.filter fun y ↦ prefixParent w (2 * k) y = p) ≤
            if 2 ≤ SimpleGraph.activeChildCount T r X p then
              SimpleGraph.activeChildCount T r X p else 0 := by
          intro p; split_ifs with hp
          · rw [SimpleGraph.activeChildCount_def]
            exact @Finset.card_le_card (Fin v)
              (target.filter fun y ↦ prefixParent w (2 * k) y = p)
              (@Finset.filter (Fin v) (fun c ↦
                SimpleGraph.treeChild T r p c ∧
                  ∃ x ∈ X, ∀ q : T.Walk r x, q.IsPath → c ∈ q.support)
                (fun _ ↦ Classical.propDecidable _) Finset.univ)
              fun y hy ↦ by
              have hy1 := (Finset.mem_filter.mp hy).1
              have hy_eq := (Finset.mem_filter.mp hy).2
              have hy_f := (Finset.mem_filter.mp hy1).2
              exact (@Finset.mem_filter (Fin v) _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
                ⟨Finset.mem_univ _, hy_eq ▸ hy_f.2.2.1, hy_f.2.2.2⟩
          · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro y hy; have hy1 := (Finset.mem_filter.mp hy).1
            have hy_eq := (Finset.mem_filter.mp hy).2
            have hy_f := (Finset.mem_filter.mp hy1).2; exact hp (hy_eq ▸ hy_f.2.1)
        calc target.card
            = ∑ p : Fin v, #(target.filter fun y ↦ prefixParent w (2 * k) y = p) := hpart_tgt
          _ ≤ ∑ p : Fin v, (if 2 ≤ SimpleGraph.activeChildCount T r X p then
                SimpleGraph.activeChildCount T r X p else 0) :=
              Finset.sum_le_sum fun p _ ↦ hterm_le p
          _ ≤ 2 * X.card := hT.sum_activeChildCount_le r X
          _ ≤ 2 * (2 * (e + 1 - v)) := Nat.mul_le_mul_left 2 hX_card
          _ = 4 * (e + 1 - v) := by ring
      exact (Finset.card_le_card_of_injOn _ hmaps_y hinj_y).trans htarget_le
    calc C.card
        ≤ (C_ex ∪ (C_nt ∪ C_br)).card := Finset.card_le_card hC_sub
      _ ≤ C_ex.card + (C_nt.card + C_br.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ (2 * k - 2 * e) + (2 * (e + 1 - v) + 4 * (e + 1 - v)) :=
          Nat.add_le_add hC_ex_le (Nat.add_le_add hC_nt_le hC_br_le)
      _ = B := by dsimp only [B]; omega
  let choiceIdx (tags : Fin (2 * k) → WalkStepTag) (t : Fin (2 * k)) : ℕ :=
    #(Finset.univ.filter fun s : Fin (2 * k) ↦ s < t ∧ tags s = WalkStepTag.Choice)
  let encode : (Fin (2 * k + 1) → Fin v) → (Fin (2 * k) → WalkStepTag) × (Fin B → Fin v) :=
    fun w ↦ (stepTag w, fun j ↦
      if h : ∃ t : Fin (2 * k), stepTag w t = WalkStepTag.Choice ∧ choiceIdx (stepTag w) t = j.val
      then w (Classical.choose h).succ
      else ⟨0, hv1⟩)
  have henc_inj : Set.InjOn encode (Wset : Set (Fin (2 * k + 1) → Fin v)) := by
    intro w₁ hw₁ w₂ hw₂ henc
    have htag : stepTag w₁ = stepTag w₂ := congrArg Prod.fst henc
    have hch : (encode w₁).2 = (encode w₂).2 := congrArg Prod.snd henc
    have hw₁' : IsCanonicalClosedWalkAllowLoops k v e w₁ := (Finset.mem_filter.mp hw₁).2
    have hw₂' : IsCanonicalClosedWalkAllowLoops k v e w₂ := (Finset.mem_filter.mp hw₂).2
    have hind : ∀ n (s : Fin (2 * k + 1)), s.val ≤ n → w₁ s = w₂ s := by
      intro n
      induction n with
      | zero =>
        intro s hs
        have hs0 : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs)
        subst hs0; exact Fin.ext (hw₁'.1.trans hw₂'.1.symm)
      | succ n ih =>
        intro s hs
        by_cases hsn : s.val ≤ n
        · exact ih s hsn
        · have hs_eq : s.val = n + 1 := by omega
          have hn_lt : n < 2 * k := by have := s.isLt; omega
          let t : Fin (2 * k) := ⟨n, hn_lt⟩
          have hs_succ : s = t.succ := Fin.ext (by simp [t, hs_eq])
          rw [hs_succ]
          have hpref : ∀ s' : Fin (2 * k + 1), s'.val ≤ t.val → w₁ s' = w₂ s' := fun s' hs' ↦
            ih s' hs'
          have htag_t : stepTag w₁ t = stepTag w₂ t := congrFun htag t
          cases hcase : stepTag w₁ t with
          | F =>
            have h1 : w₁ t.succ ∉ prefixVisited w₁ t.val := by
              intro hm
              have hnot : stepTag w₁ t ≠ WalkStepTag.F := by
                simp only [stepTag, hm, not_true_eq_false, ↓reduceIte]; split_ifs <;> decide
              exact hnot hcase
            have h2 : w₂ t.succ ∉ prefixVisited w₂ t.val := by
              intro hm
              have hnot : stepTag w₂ t ≠ WalkStepTag.F := by
                simp only [stepTag, hm, not_true_eq_false, ↓reduceIte]; split_ifs <;> decide
              exact hnot (htag_t.symm.trans hcase)
            rw [Fin.ext_iff, prefixVisited_F_succ hw₁' h1, prefixVisited_F_succ hw₂' h2,
              prefixVisited_congr hpref]
          | P =>
            have h1_p : (w₁ t.castSucc).val ≠ 0 ∧
                prefixParent w₁ t.val (w₁ t.castSucc) = w₁ t.succ := by
              dsimp only [stepTag] at hcase; split_ifs at hcase with h1 h2; exact h2
            have h2_p : (w₂ t.castSucc).val ≠ 0 ∧
                prefixParent w₂ t.val (w₂ t.castSucc) = w₂ t.succ := by
              have hcase2 : stepTag w₂ t = WalkStepTag.P := htag_t.symm.trans hcase
              dsimp only [stepTag] at hcase2; split_ifs at hcase2 with h1 h2; exact h2
            have hu : w₁ t.castSucc = w₂ t.castSucc := hpref t.castSucc (by simp)
            rw [← h1_p.2, ← h2_p.2, prefixParent_congr hpref, hu]
          | D_unique =>
            have h1_d : w₁ t.succ ∈ prefixOneVisitChildren w₁ t.val (w₁ t.castSucc) ∧
                (prefixOneVisitChildren w₁ t.val (w₁ t.castSucc)).card = 1 := by
              dsimp only [stepTag] at hcase; split_ifs at hcase with h1 h2 h3; exact h3
            have h2_d : w₂ t.succ ∈ prefixOneVisitChildren w₂ t.val (w₂ t.castSucc) := by
              have hcase2 : stepTag w₂ t = WalkStepTag.D_unique := htag_t.symm.trans hcase
              dsimp only [stepTag] at hcase2; split_ifs at hcase2 with h1 h2 h3; exact h3.1
            have hu : w₁ t.castSucc = w₂ t.castSucc := hpref t.castSucc (by simp)
            rw [← hu, ← prefixOneVisitChildren_congr hpref] at h2_d
            exact Finset.card_le_one.mp (le_of_eq h1_d.2) _ h1_d.1 _ h2_d
          | Choice =>
            have hj1 : choiceIdx (stepTag w₁) t < B := by
              have hsub : Finset.univ.filter (fun s' : Fin (2 * k) ↦
                  s' < t ∧ stepTag w₁ s' = WalkStepTag.Choice) ⊆
                  Finset.univ.filter (fun s' : Fin (2 * k) ↦
                    stepTag w₁ s' = WalkStepTag.Choice) := fun s' hs' ↦ by
                simp only [Finset.mem_filter] at hs' ⊢; exact ⟨Finset.mem_univ _, hs'.2.2⟩
              have hssub : Finset.univ.filter (fun s' : Fin (2 * k) ↦
                  s' < t ∧ stepTag w₁ s' = WalkStepTag.Choice) ⊂
                  Finset.univ.filter (fun s' : Fin (2 * k) ↦
                    stepTag w₁ s' = WalkStepTag.Choice) :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
                  have ht_in : t ∈ Finset.univ.filter (fun s' : Fin (2 * k) ↦
                      s' < t ∧ stepTag w₁ s' = WalkStepTag.Choice) := by
                    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcase⟩
                  exact lt_irrefl t (Finset.mem_filter.mp ht_in).2.1⟩
              exact (Finset.card_lt_card hssub).trans_le (hchoice_le w₁ hw₁)
            let j : Fin B := ⟨choiceIdx (stepTag w₁) t, hj1⟩
            have huniq : ∀ w (hw_tag : stepTag w t = WalkStepTag.Choice)
                (h : ∃ t' : Fin (2 * k), stepTag w t' = WalkStepTag.Choice ∧
                  choiceIdx (stepTag w) t' = j.val),
                choiceIdx (stepTag w) t = j.val → Classical.choose h = t := by
              intro w hw_tag h hj_eq
              obtain ⟨ht'_tag, ht'_idx⟩ := Classical.choose_spec h
              have hci_inj : ∀ {a b : Fin (2 * k)},
                  stepTag w a = WalkStepTag.Choice → stepTag w b = WalkStepTag.Choice →
                  a < b → choiceIdx (stepTag w) a < choiceIdx (stepTag w) b := by
                intro a b ha _ hab
                have hsub : Finset.univ.filter (fun s' : Fin (2 * k) ↦
                    s' < a ∧ stepTag w s' = WalkStepTag.Choice) ⊆
                    Finset.univ.filter (fun s' : Fin (2 * k) ↦
                      s' < b ∧ stepTag w s' = WalkStepTag.Choice) := fun s' hs' ↦ by
                  simp only [Finset.mem_filter] at hs' ⊢
                  exact ⟨Finset.mem_univ _, hs'.2.1.trans hab, hs'.2.2⟩
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
                  have ha_in : a ∈ Finset.univ.filter (fun s' : Fin (2 * k) ↦
                      s' < a ∧ stepTag w s' = WalkStepTag.Choice) := by
                    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ha⟩
                  exact lt_irrefl a (Finset.mem_filter.mp ha_in).2.1⟩)
              rcases lt_trichotomy (Classical.choose h) t with hlt | heq | hgt
              · exact False.elim ((hci_inj ht'_tag hw_tag hlt).ne (ht'_idx.trans hj_eq.symm))
              · exact heq
              · exact False.elim ((hci_inj hw_tag ht'_tag hgt).ne (hj_eq.trans ht'_idx.symm))
            have hval := congrFun hch j
            have hex1 : ∃ t' : Fin (2 * k), stepTag w₁ t' = WalkStepTag.Choice ∧
                choiceIdx (stepTag w₁) t' = j.val := ⟨t, hcase, rfl⟩
            have hex2 : ∃ t' : Fin (2 * k), stepTag w₂ t' = WalkStepTag.Choice ∧
                choiceIdx (stepTag w₂) t' = j.val :=
              ⟨t, htag_t.symm.trans hcase, by simp [j, htag]⟩
            dsimp only [encode] at hval; simp only [hex1, hex2, ↓reduceDIte] at hval
            rw [huniq w₁ hcase hex1 rfl,
              huniq w₂ (htag_t.symm.trans hcase) hex2 (by simp [j, htag])] at hval
            exact hval
    exact funext fun s ↦ hind (2 * k) s (Nat.lt_succ_iff.mp s.isLt)
  have hcard_le := Finset.card_le_card_of_injOn encode
    (t := (Finset.univ : Finset ((Fin (2 * k) → WalkStepTag) × (Fin B → Fin v))))
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) henc_inj
  have htarget_card :
      #(Finset.univ : Finset ((Fin (2 * k) → WalkStepTag) × (Fin B → Fin v))) ≤
      4 ^ (2 * k) * (k + 1) ^ B := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_congr walkStepTagEquivFin4, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvk B)
  exact hcard_le.trans htarget_card

/-- **Füredi–Komlós canonical walk counting bound**: for `k ≥ 1`, `1 ≤ v ≤ k + 1`, `e ≤ k`,
the number of canonical closed walks of length `2 * k` on `v` vertices with `e` distinct edges is
at most `4 ^ (2 * k) * (k + 1) ^ (6 * (e + 1 - v) + (2 * k - 2 * e))`. -/
theorem card_canonicalClosedWalks_le {k v e : ℕ} (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hvk : v ≤ k + 1)
    (hek : e ≤ k) :
    Nat.card {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalk k v e w} ≤
      4 ^ (2 * k) * (k + 1) ^ (6 * (e + 1 - v) + (2 * k - 2 * e)) := by
  classical
  have hinj : Function.Injective
      (fun w : {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalk k v e w} ↦
        (⟨w.val, w.property.allowLoops⟩ :
          {w : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w})) := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    simpa [Subtype.ext_iff] using h
  exact (Nat.card_le_card_of_injective _ hinj).trans
    (card_canonicalClosedWalkAllowLoops_le hk hv1 hvk hek)

end WalkCounting

end ProbabilityTheory
