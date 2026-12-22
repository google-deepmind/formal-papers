module

public import PaperLib.Probability.ContactProcessPhaseTransition.GraphicalStability
public import PaperLib.Probability.ContactProcessPhaseTransition.TreeGeometry

/-!
# Tube Subgraphs, Dyadic First-Hit Restart, and Supercritical Slab Bounds on $\mathbb{T}^{k + 1}$

This module develops vertex-restricted subgraphs `SimpleGraph.subgraphOn`, dyadic first-hit
restart inequalities for finite-time hitting events, automorphism invariance of hitting
probabilities on `SimpleGraph.regularTreeBranchGraph k`, and the extraction of a fixed-time
geodesic-tube slab lower bound whenever `treeHitProb` exceeds $k^{-n/2}$.

## Main declarations
* `SimpleGraph.subgraphOn`, `ProbabilityTheory.hasOpenPath_subgraphOn_iff_induce`: restricting
  edges of a graph to a vertex subset `S` without changing the sample space.
* `ProbabilityTheory.singleEdgeJump_prob_ge`: explicit positive lower bound on the probability
  of a time-$1$ open path across a single edge.
* `ProbabilityTheory.dyadicRestart_concat_le`, `ProbabilityTheory.dyadicRestart_sum_bucket_le`:
  elementary dyadic first-hit restart inequalities without continuous-time stopping times.
* `ProbabilityTheory.treeHitProb`, `ProbabilityTheory.contactHitEvent_measure_eq_treeHitProb`:
  distance-invariant hitting probabilities on `regularTreeBranchGraph k`.
* `ProbabilityTheory.exists_tube_slab_supercritical`: extraction of fixed-time tube parameters
  $(R_0, L, T, p_{\mathrm{slab}})$ satisfying $k^{L - (R_0 + 1)} p_{\mathrm{slab}}^2 \ge 2$.
* `SimpleGraph.treeTube_subset_branch_suffix`: metric suffix separation showing that tubes
  along deep half-tree segments stay strictly inside their branch subtrees.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal NNReal Topology BigOperators

namespace SimpleGraph

/-! ### Vertex-restricted subgraph `subgraphOn` and tree suffix separation -/

section SubgraphOn

/-- Restrict the edges of `G` to those with both endpoints in `S`, keeping the same vertex type. -/
def subgraphOn {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩

/-- Definitional adjacency of `subgraphOn G S`. -/
@[simp]
theorem subgraphOn_adj {V : Type*} (G : SimpleGraph V) (S : Set V) {u v : V} :
    (G.subgraphOn S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := Iff.rfl

/-- `G.subgraphOn S ≤ G`. -/
theorem subgraphOn_le {V : Type*} (G : SimpleGraph V) (S : Set V) : G.subgraphOn S ≤ G :=
  fun _ _ h ↦ h.2.2

/-- Monotonicity of `subgraphOn` in the vertex subset. -/
theorem subgraphOn_mono {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    G.subgraphOn S₁ ≤ G.subgraphOn S₂ :=
  fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨h hu, h hv, hadj⟩

/-- A graph isomorphism `φ : G ≃g H` restricts to an isomorphism `G.subgraphOn S ≃g
H.subgraphOn (φ '' S)`. -/
def isoSubgraphOn {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set V) : G.subgraphOn S ≃g H.subgraphOn (φ '' S) where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    change (φ u ∈ φ '' S ∧ φ v ∈ φ '' S ∧ H.Adj (φ u) (φ v)) ↔
      (u ∈ S ∧ v ∈ S ∧ G.Adj u v)
    simp only [φ.injective.mem_set_image, φ.map_rel_iff]

/-- Evaluation of `isoSubgraphOn`. -/
@[simp]
theorem isoSubgraphOn_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set V) (u : V) : isoSubgraphOn φ S u = φ u := rfl

end SubgraphOn

section SuffixSeparation

/-- In `regularTreeBranchGraph k`, the distance between `branch j (p ++ s)` and `branch j s`
equals `p.length`. -/
theorem dist_branch_append_eq {k : ℕ} (j : Fin (k + 1)) (p s : List (Fin k)) :
    (regularTreeBranchGraph k).dist (RegularTreeBranch.branch j (p ++ s))
      (RegularTreeBranch.branch j s) = p.length := by
  have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
  apply le_antisymm
  · induction p with
    | nil => simp
    | cons c p' ih =>
      have hadj : (regularTreeBranchGraph k).Adj (.branch j (c :: (p' ++ s)))
          (.branch j (p' ++ s)) :=
        regularTreeBranchGraph_adj.mpr (Or.inr rfl)
      calc
        (regularTreeBranchGraph k).dist (.branch j (c :: (p' ++ s))) (.branch j s)
            ≤ (regularTreeBranchGraph k).dist (.branch j (c :: (p' ++ s))) (.branch j (p' ++ s)) +
              (regularTreeBranchGraph k).dist (.branch j (p' ++ s)) (.branch j s) :=
          hconn.dist_triangle
        _ ≤ 1 + p'.length :=
          Nat.add_le_add ((regularTreeBranchGraph k).dist_eq_one_iff_adj.mpr hadj).le ih
        _ = (c :: p').length := by simp [Nat.add_comm]
  · have htri : (regularTreeBranchGraph k).dist .base (.branch j (p ++ s)) ≤
        (regularTreeBranchGraph k).dist .base (.branch j s) +
        (regularTreeBranchGraph k).dist (.branch j s) (.branch j (p ++ s)) :=
      hconn.dist_triangle
    rw [dist_base_regularTreeBranchGraph_eq_depth, dist_base_regularTreeBranchGraph_eq_depth,
      (regularTreeBranchGraph k).dist_comm] at htri
    simp only [RegularTreeBranch.depth_branch, List.length_append] at htri
    omega

/-- Any walk in `regularTreeBranchGraph k` from a vertex inside `{branch j l | s <:+ l}` to a
vertex outside that subtree must pass through `branch j s`. -/
theorem mem_support_of_walk_exit_branch_suffix {k : ℕ} (j : Fin (k + 1)) (s : List (Fin k))
    {u y : RegularTreeBranch k}
    (hu : ∃ l, s <:+ l ∧ u = RegularTreeBranch.branch j l)
    (hy : ¬ ∃ l, s <:+ l ∧ y = RegularTreeBranch.branch j l)
    (p : (regularTreeBranchGraph k).Walk u y) :
    RegularTreeBranch.branch j s ∈ p.support := by
  induction p with
  | nil => exact absurd hu hy
  | @cons a b c hab q ih =>
    by_cases hb : ∃ l, s <:+ l ∧ b = RegularTreeBranch.branch j l
    · exact List.mem_cons_of_mem a (ih hb hy)
    · rcases hu with ⟨la, hsla, rfl⟩
      have hla_eq : la = s := by
        by_contra hne
        have hcons : ∃ c₀ l', la = c₀ :: l' ∧ s <:+ l' := by
          rcases hsla with ⟨r, hr⟩
          cases r with
          | nil => exact absurd (by simpa using hr.symm) hne
          | cons c₀ r' => exact ⟨c₀, r' ++ s, hr.symm, ⟨r', rfl⟩⟩
        rcases hcons with ⟨c₀, l', rfl, hsl'⟩
        rcases regularTreeBranchGraph_adj.mp hab with hbpar | hapar
        · cases b with
          | base => simp at hbpar
          | branch jb lb =>
            cases lb with
            | nil => simp at hbpar
            | cons cb lb' =>
              simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq,
                RegularTreeBranch.branch.injEq] at hbpar
              rcases hbpar with ⟨rfl, rfl⟩
              exact hb ⟨cb :: c₀ :: l',
                (hsl'.trans (List.suffix_cons c₀ l')).trans (List.suffix_cons cb _), rfl⟩
        · simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq] at hapar
          subst hapar
          exact hb ⟨l', hsl', rfl⟩
      subst hla_eq
      exact List.mem_cons_self

/-- Distance lower bound when exiting the subtree `{branch j l | s <:+ l}`: if `s <:+ a` and `y`
is outside that subtree, then `dist (branch j a) y ≥ a.length - s.length + 1`. -/
theorem dist_ge_of_not_branch_suffix {k : ℕ} (j : Fin (k + 1)) (s a : List (Fin k))
    (hs : s <:+ a) {y : RegularTreeBranch k}
    (hy : ¬ ∃ l, s <:+ l ∧ y = RegularTreeBranch.branch j l) :
    a.length - s.length + 1 ≤ (regularTreeBranchGraph k).dist (RegularTreeBranch.branch j a) y := by
  have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
  obtain ⟨p, hp⟩ := (hconn (.branch j a) y).exists_walk_length_eq_dist
  have hmem : RegularTreeBranch.branch j s ∈ p.support :=
    mem_support_of_walk_exit_branch_suffix j s ⟨a, hs, rfl⟩ hy p
  let q₁ := p.takeUntil (.branch j s) hmem
  let q₂ := p.dropUntil (.branch j s) hmem
  have hlen : q₁.length + q₂.length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hq₁ : a.length - s.length ≤ q₁.length := by
    rcases hs with ⟨r, rfl⟩
    have hd := (regularTreeBranchGraph k).dist_le q₁
    rw [dist_branch_append_eq] at hd
    simp only [List.length_append]
    omega
  have hq₂ : 1 ≤ q₂.length := by
    by_contra h0
    have hz : q₂.length = 0 := by omega
    cases hq : q₂ with
    | nil => exact hy ⟨s, List.suffix_refl s, rfl⟩
    | cons _ _ => simp [hq] at hz
  omega

/-- **Tube Suffix Separation**: if `u` and `v` are in branch `j` with `(p ++ s) <:+ u` and
`u <:+ v` where `R + 1 ≤ p.length`, then the entire geodesic tube
`treeTube k (branch j u) (branch j v) R` is contained in `{branch j l | s <:+ l}`. -/
theorem treeTube_subset_branch_suffix {k : ℕ} (j : Fin (k + 1)) (s u v : List (Fin k))
    (R : ℕ) (hsu : s <:+ u) (huv : u <:+ v) (hbuf : s.length + R + 1 ≤ u.length)
    {y : RegularTreeBranch k}
    (hy : y ∈ treeTube k (RegularTreeBranch.branch j u) (RegularTreeBranch.branch j v) R) :
    ∃ l, s <:+ l ∧ y = RegularTreeBranch.branch j l := by
  by_contra hnot
  have hdu : u.length - s.length + 1 ≤
      (regularTreeBranchGraph k).dist (.branch j u) y :=
    dist_ge_of_not_branch_suffix j s u hsu hnot
  have hdv : v.length - s.length + 1 ≤
      (regularTreeBranchGraph k).dist (.branch j v) y :=
    dist_ge_of_not_branch_suffix j s v (hsu.trans huv) hnot
  rw [(regularTreeBranchGraph k).dist_comm] at hdv
  have hduv : (regularTreeBranchGraph k).dist (.branch j u) (.branch j v) =
      v.length - u.length := by
    rcases huv with ⟨q, rfl⟩
    rw [(regularTreeBranchGraph k).dist_comm, dist_branch_append_eq]
    simp only [List.length_append]
    omega
  have hmem := mem_treeTube_iff.mp hy
  rw [hduv] at hmem
  have hlen_le : u.length ≤ v.length := huv.length_le
  omega

end SuffixSeparation

end SimpleGraph

namespace ProbabilityTheory

/-! ### Pathwise restriction, single-edge jump, and dyadic first-hit restart -/

section SubgraphAndJump

/-- If an open path in `G.subgraphOn S` starts at `u ∈ S`, then it ends in `S` and pulls back
to an open path in the induced graph `G.induce S` on `comapGraphicalSample Subtype.val ω`. -/
theorem hasOpenPath_subgraphOn_iff_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    (rate s t : ℝ) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (ω : ContactGraphicalSample V) :
    (canonicalHarrisEnv rate ω).HasOpenPath (G.subgraphOn S) rate s u t v ↔
      (canonicalHarrisEnv rate (comapGraphicalSample (Subtype.val : ↑S → V) ω)).HasOpenPath
        (G.induce S) rate s ⟨u, hu⟩ t ⟨v, hv⟩ := by
  rw [canonicalHarrisEnv_comapGraphicalSample]
  constructor
  · intro hp
    induction hp with
    | @residence a b x hab hfree =>
      exact .residence hab hfree
    | @arrowStep a τ b x y z haτ hτb hfree harr _ ih =>
      obtain ⟨hxS, hyS, hxy⟩ := harr.1
      refine .arrowStep haτ hτb hfree ?_ (ih hyS hv)
      exact ⟨hxy, harr.2⟩
  · intro hp
    let f : G.induce S →g G.subgraphOn S :=
      { toFun := Subtype.val
        map_rel' := fun {a b} h ↦ ⟨a.property, b.property, h⟩ }
    exact hp.map_hom f

/-- Any open path in `regularTreeBranchGraph k` restricted to a subset `S` contained in branch `j`
corresponds to an open path in `regularHalfTreeGraph k` on `comapGraphicalSample`. -/
theorem hasOpenPath_halfTree_of_subgraphOn_branch {k : ℕ} (j : Fin (k + 1))
    {S : Set (RegularTreeBranch k)}
    (hS : S ⊆ Set.range (halfTreeToBranchEmb k j))
    (rate s t : ℝ) {u v : List (Fin k)} (ω : ContactGraphicalSample (RegularTreeBranch k))
    (hp : (canonicalHarrisEnv rate ω).HasOpenPath
      ((regularTreeBranchGraph k).subgraphOn S) rate s (.branch j u) t (.branch j v)) :
    (canonicalHarrisEnv rate (comapGraphicalSample (halfTreeToBranchEmb k j) ω)).HasOpenPath
      (regularHalfTreeGraph k) rate s u t v := by
  rw [canonicalHarrisEnv_comapGraphicalSample]
  have haux : ∀ {a b : ℝ} {x y : RegularTreeBranch k},
      (canonicalHarrisEnv rate ω).HasOpenPath ((regularTreeBranchGraph k).subgraphOn S) rate
        a x b y →
      ∀ (ux uy : List (Fin k)), x = .branch j ux → y = .branch j uy →
        ((canonicalHarrisEnv rate ω).comap (halfTreeToBranchEmb k j)).HasOpenPath
          (regularHalfTreeGraph k) rate a ux b uy := by
    intro a b x y hpath
    induction hpath with
    | @residence a₀ b₀ x₀ hab hfree =>
      intro ux uy hx hy
      have hux : ux = uy := (RegularTreeBranch.branch.inj (hx.symm.trans hy)).2
      subst hux; subst hx
      exact .residence hab hfree
    | @arrowStep a₀ τ b₀ x₀ y₀ z₀ haτ hτb hfree harr _ ih =>
      intro ux uz hx hz
      subst hx
      obtain ⟨_, hyS, hxy⟩ := harr.1
      obtain ⟨uy, huy⟩ := hS hyS
      simp only [halfTreeToBranchEmb_apply] at huy
      have hadj : (regularHalfTreeGraph k).Adj ux uy := by
        rw [← (halfTreeToBranchEmb k j).map_rel_iff]
        simpa [huy] using hxy
      refine .arrowStep haτ hτb hfree ?_ (ih uy uz huy.symm hz)
      exact ⟨hadj, by simpa [huy] using harr.2⟩
  exact haux hp u v rfl rfl

/-- Single-edge time-$1$ jump lower bound: along any edge `G.Adj u v`, the probability that
there is an open path from `(0, u)` to `(1, v)` using only `{u, v}` is at least
`Real.exp (-2) * (1 - Real.exp (-rate))`. -/
theorem singleEdgeJump_prob_ge {V : Type*} (G : SimpleGraph V) {rate : ℝ} (hr : 0 < rate)
    {u v : V} (huv : G.Adj u v) :
    Real.exp (-2) * (1 - Real.exp (-rate)) ≤
      (contactGraphicalMeasure V).real
        {ω | (canonicalHarrisEnv rate ω).HasOpenPath (G.subgraphOn {u, v}) rate 0 u 1 v} := by
  let p_jump : ℝ := Real.exp (-1) * Real.exp (-1) * (1 - Real.exp (-rate))
  have hp_eq : p_jump = Real.exp (-2) * (1 - Real.exp (-rate)) := by
    simp only [p_jump, ← Real.exp_add]
    norm_num
  let Good : Set (ContactGraphicalSample V) :=
    {ω' | 1 < max (ω' (.inl u) 0) 0 ∧ 1 < max (ω' (.inl v) 0) 0 ∧
      max (ω' (.inr (u, v)) 0) 0 ≤ rate}
  have hGood_sub : Good ⊆
      {ω | (canonicalHarrisEnv rate ω).HasOpenPath (G.subgraphOn {u, v}) rate 0 u 1 v} := by
    intro ω' ⟨hu_no, hv_no, harr⟩
    let τ : ℝ := streamArrival rate 0 (ω' (.inr (u, v)))
    have hτ_eq : τ = max (ω' (.inr (u, v)) 0) 0 / rate := by
      simp only [τ, streamArrival_def, ite_eq_left hr, streamPartialSum_succ, streamPartialSum_zero,
        zero_add]
    have hτ0 : 0 ≤ τ := by rw [hτ_eq]; exact div_nonneg (le_max_right _ _) hr.le
    have hτ1 : τ ≤ 1 := by rw [hτ_eq]; exact (div_le_one hr).mpr harr
    have hfree_u : (canonicalHarrisEnv rate ω').IsRecoveryFree u 0 τ := by
      rw [HarrisEnv.isRecoveryFree_iff]
      intro t ht hrec
      obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω' u t).mp hrec
      have h0le : recoveryArrival u 0 ω' ≤ recoveryArrival u n ω' :=
        monotone_streamArrival 1 (ω' (.inl u)) (Nat.zero_le n)
      have h0eq : recoveryArrival u 0 ω' = max (ω' (.inl u) 0) 0 := by
        rw [recoveryArrival_def, streamArrival_def, ite_eq_left one_pos, streamPartialSum_succ,
          streamPartialSum_zero, zero_add, div_one]
      linarith [ht.2]
    have hfree_v : (canonicalHarrisEnv rate ω').IsRecoveryFree v τ 1 := by
      rw [HarrisEnv.isRecoveryFree_iff]
      intro t ht hrec
      obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω' v t).mp hrec
      have h0le : recoveryArrival v 0 ω' ≤ recoveryArrival v n ω' :=
        monotone_streamArrival 1 (ω' (.inl v)) (Nat.zero_le n)
      have h0eq : recoveryArrival v 0 ω' = max (ω' (.inl v) 0) 0 := by
        rw [recoveryArrival_def, streamArrival_def, ite_eq_left one_pos, streamPartialSum_succ,
          streamPartialSum_zero, zero_add, div_one]
      linarith [ht.2]
    have hact : (canonicalHarrisEnv rate ω').HasActiveArrow (G.subgraphOn {u, v}) rate u v τ := by
      rw [hasActiveArrow_canonicalHarrisEnv_iff]
      exact ⟨⟨Set.mem_insert u _, Set.mem_insert_of_mem u rfl, huv⟩, hr, 0, rfl⟩
    exact .arrowStep hτ0 hτ1 hfree_u hact (.residence hτ1 hfree_v)
  have hGood_prob : (contactGraphicalMeasure V).real Good = p_jump := by
    have hne_uv : u ≠ v := huv.ne
    let idx : Fin 3 → ContactStreamIndex V
      | ⟨0, _⟩ => .inl u
      | ⟨1, _⟩ => .inl v
      | ⟨2, _⟩ => .inr (u, v)
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [idx, hne_uv, hne_uv.symm] at hab ⊢
    have hind := (iIndepFun_infinitePi
      (P := fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).precomp hidx_inj
    let E3 : Fin 3 → Set (ℕ → ℝ)
      | ⟨0, _⟩ => {w | 1 < max (w 0) 0}
      | ⟨1, _⟩ => {w | 1 < max (w 0) 0}
      | ⟨2, _⟩ => {w | max (w 0) 0 ≤ rate}
    have hE3_meas (i : Fin 3) : MeasurableSet (E3 i) := by
      fin_cases i
      · exact measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
      · exact measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
      · exact measurableSet_le ((measurable_pi_apply 0).max measurable_const) measurable_const
    have hGood_eq : Good = ⋂ i ∈ (Finset.univ : Finset (Fin 3)),
        (fun ω' : ContactGraphicalSample V ↦ ω' (idx i)) ⁻¹' E3 i := by
      ext ω'
      simp only [Good, mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_const, mem_preimage]
      exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i; exacts [h0, h1, h2],
        fun h ↦ ⟨h 0, h 1, h 2⟩⟩
    have hmeas_eq : (contactGraphicalMeasure V) Good = ENNReal.ofReal p_jump := by
      rw [hGood_eq, contactGraphicalMeasure_def,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
          (fun i _ ↦ hE3_meas i), Fin.prod_univ_three]
      have heval (i : Fin 3) : (Measure.infinitePi fun _ : ContactStreamIndex V ↦
          poissonStreamMeasure) ((fun ω' ↦ ω' (idx i)) ⁻¹' E3 i) = poissonStreamMeasure (E3 i) :=
        (measurePreserving_eval_infinitePi
          (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) (idx i)).measure_preimage
          (hE3_meas i).nullMeasurableSet
      rw [heval 0, heval 1, heval 2]
      have h0 : poissonStreamMeasure (E3 0) = ENNReal.ofReal (Real.exp (-1)) := by
        have h := poissonStreamMeasure_real_noMark (rate := 1) (t := 1) one_pos zero_le_one
        rw [one_mul, neg_one_mul, measureReal_def] at h
        rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have h2 : poissonStreamMeasure (E3 2) = ENNReal.ofReal (1 - Real.exp (-rate)) := by
        have hcomp : E3 2 = {w : ℕ → ℝ | rate < max (w 0) 0}ᶜ := by
          ext w; simp [E3]
        have hno : poissonStreamMeasure {w : ℕ → ℝ | rate < max (w 0) 0} =
            ENNReal.ofReal (Real.exp (-rate)) := by
          have h := poissonStreamMeasure_real_noMark hr zero_le_one
          rw [mul_one, mul_one, measureReal_def] at h
          rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [hcomp, prob_compl_eq_one_sub
          (measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)),
          hno, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
      rw [h0, h2, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    have hp_nn : 0 ≤ p_jump := by
      refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) ?_
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)]
    rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal hp_nn]
  rw [← hp_eq, ← hGood_prob]
  exact measureReal_mono hGood_sub

/-- Probability of no recovery at vertex `v` during `[0, 1]` equals `Real.exp (-1)`. -/
theorem noRecovery_unit_prob {V : Type*} (v : V) :
    (contactGraphicalMeasure V).real {ω | 1 < max (ω (.inl v) 0) 0} = Real.exp (-1) := by
  have heq : {ω : ContactGraphicalSample V | 1 < max (ω (.inl v) 0) 0} =
      (fun ω ↦ ω (.inl v)) ⁻¹' {w : ℕ → ℝ | 1 * 1 < max (w 0) 0} := by
    ext ω; simp
  rw [heq, measureReal_def, contactGraphicalMeasure_def,
    (measurePreserving_eval_infinitePi
      (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) (.inl v)).measure_preimage
      (measurableSet_lt measurable_const
        ((measurable_pi_apply 0).max measurable_const)).nullMeasurableSet,
    ← measureReal_def]
  simpa using poissonStreamMeasure_real_noMark (rate := 1) (t := 1) one_pos zero_le_one

/-- Hitting event `∃ t ≥ 0, v ∈ ξ_t^{G, rate, A}`. -/
def contactHitEvent {V : Type*} (G : SimpleGraph V) (rate : ℝ) (A : Set V) (v : V) :
    Set (ContactGraphicalSample V) :=
  {ω | ∃ t ≥ 0, v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t}

/-- Finite-horizon hitting event `∃ t ∈ [0, T), v ∈ ξ_t^{G, rate, A}`. -/
def contactHitEventLt {V : Type*} (G : SimpleGraph V) (rate : ℝ) (A : Set V) (v : V) (T : ℝ) :
    Set (ContactGraphicalSample V) :=
  {ω | ∃ t, 0 ≤ t ∧ t < T ∧ v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t}

/-- Dyadic grid hitting approximation up to horizon `L : ℕ` with mesh `2 ^ (-M)`. -/
def dyadicHitEvent {V : Type*} (G : SimpleGraph V) (rate : ℝ) (A : Set V) (v : V)
    (L M : ℕ) : Set (ContactGraphicalSample V) :=
  ⋃ j ∈ Finset.range (L * 2 ^ M),
    {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A ((j : ℝ) / (2 : ℝ) ^ M)}

/-- `dyadicHitEvent` is measurable. -/
theorem measurableSet_dyadicHitEvent {V : Type*} [Countable V] (G : SimpleGraph V) (rate : ℝ)
    (A : Set V) (v : V) (L M : ℕ) :
    MeasurableSet (dyadicHitEvent G rate A v L M) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦
    measurableSet_mem_infectedSet G rate A v measurable_const

/-- `dyadicHitEvent` is monotone in `M`. -/
theorem dyadicHitEvent_mono {V : Type*} (G : SimpleGraph V) (rate : ℝ) (A : Set V) (v : V)
    (L : ℕ) : Monotone (dyadicHitEvent G rate A v L) := by
  intro M₁ M₂ hM ω hω
  simp only [dyadicHitEvent, mem_iUnion, Finset.mem_range, mem_ofPred_eq] at hω ⊢
  obtain ⟨j, hj, hmem⟩ := hω
  refine ⟨j * 2 ^ (M₂ - M₁), ?_, ?_⟩
  · have hpow : 2 ^ M₁ * 2 ^ (M₂ - M₁) = 2 ^ M₂ := by
      rw [← pow_add, Nat.add_sub_of_le hM]
    rw [← hpow, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hj (by positivity)
  · have hdiv : ((j * 2 ^ (M₂ - M₁) : ℕ) : ℝ) / (2 : ℝ) ^ M₂ = (j : ℝ) / (2 : ℝ) ^ M₁ := by
      have hpow : (2 : ℝ) ^ M₂ = (2 : ℝ) ^ M₁ * (2 : ℝ) ^ (M₂ - M₁) := by
        rw [← pow_add, Nat.add_sub_of_le hM]
      push_cast
      rw [hpow]
      field_simp
    rwa [hdiv]

/-- `contactHitEventLt` equals the increasing union of `dyadicHitEvent` over `M : ℕ`. -/
theorem contactHitEventLt_eq_iUnion_dyadicHitEvent {V : Type*} (G : SimpleGraph V) (rate : ℝ)
    (A : Set V) (v : V) (L : ℕ) :
    contactHitEventLt G rate A v (L : ℝ) = ⋃ M : ℕ, dyadicHitEvent G rate A v L M := by
  ext ω
  simp only [contactHitEventLt, dyadicHitEvent, mem_ofPred_eq, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨t, ht0, htL, u, huA, hp⟩
    have hnot_rec : ∀ n : ℕ, recoveryArrival v n ω ≠ t := fun n hn ↦
      hp.not_mem_recoveries_right ⟨n, hn⟩
    have hε_ex : ∃ ε > 0, t + ε < L ∧ (canonicalHarrisEnv rate ω).IsRecoveryFree v t (t + ε) := by
      by_cases hex : ∃ n : ℕ, t < recoveryArrival v n ω
      · classical
        let idx := Nat.find hex
        have hgt : t < recoveryArrival v idx ω := Nat.find_spec hex
        let ε := min ((recoveryArrival v idx ω - t) / 2) (((L : ℝ) - t) / 2)
        have hε : 0 < ε := lt_min (by linarith) (by linarith)
        have hε_right : ε ≤ ((L : ℝ) - t) / 2 := min_le_right _ _
        have hε_left : ε ≤ (recoveryArrival v idx ω - t) / 2 := min_le_left _ _
        refine ⟨ε, hε, by linarith, ?_⟩
        rw [HarrisEnv.isRecoveryFree_iff]
        intro τ hτ hrec
        obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω v τ).mp hrec
        rcases lt_or_ge n idx with hlt | hge
        · have hle : recoveryArrival v n ω ≤ t := not_lt.mp (Nat.find_min hex hlt)
          exact hnot_rec n (le_antisymm hle hτ.1)
        · have hge' : recoveryArrival v idx ω ≤ recoveryArrival v n ω :=
            monotone_streamArrival 1 (ω (.inl v)) hge
          linarith [hτ.2]
      · push Not at hex
        refine ⟨((L : ℝ) - t) / 2, by linarith, by linarith, ?_⟩
        rw [HarrisEnv.isRecoveryFree_iff]
        intro τ hτ hrec
        obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω v τ).mp hrec
        exact hnot_rec n (le_antisymm (hex n) hτ.1)
    obtain ⟨ε, hε, htεL, hfree⟩ := hε_ex
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (1 : ℝ) / (2 : ℝ) ^ M < ε := by
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, ?_⟩
      have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : 1 / ε < (2 : ℝ) ^ M := hM.trans hpow
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    let j : ℕ := Nat.floor (t * (2 : ℝ) ^ M) + 1
    have hj_ge : t ≤ (j : ℝ) / (2 : ℝ) ^ M := by
      have hlt : t * (2 : ℝ) ^ M < (j : ℝ) := by
        simp only [j, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      exact (le_div_iff₀ (by positivity)).mpr hlt.le
    have hj_le : (j : ℝ) / (2 : ℝ) ^ M ≤ t + ε := by
      have hfl : (Nat.floor (t * (2 : ℝ) ^ M) : ℝ) ≤ t * (2 : ℝ) ^ M :=
        Nat.floor_le (mul_nonneg ht0 (by positivity))
      have hlt : (j : ℝ) / (2 : ℝ) ^ M ≤ t + 1 / (2 : ℝ) ^ M := by
        simp only [j, Nat.cast_add, Nat.cast_one]
        rw [add_div]
        gcongr
        exact (div_le_iff₀ (by positivity)).mpr hfl
      linarith
    have hj_lt : j < L * 2 ^ M := by
      have hlt_r : (j : ℝ) < ((L * 2 ^ M : ℕ) : ℝ) := by
        push_cast
        have hlt2 : (j : ℝ) / (2 : ℝ) ^ M < (L : ℝ) := hj_le.trans_lt htεL
        exact (div_lt_iff₀ (by positivity)).mp hlt2
      exact_mod_cast hlt_r
    refine ⟨M, j, hj_lt, u, huA, hp.trans (.residence hj_ge ?_)⟩
    rw [HarrisEnv.isRecoveryFree_iff] at hfree ⊢
    intro τ hτ
    exact hfree τ ⟨hτ.1, hτ.2.trans hj_le⟩
  · rintro ⟨M, j, hj, hmem⟩
    refine ⟨(j : ℝ) / (2 : ℝ) ^ M, by positivity, ?_, hmem⟩
    have hjr : (j : ℝ) < (L : ℝ) * (2 : ℝ) ^ M := by exact_mod_cast hj
    exact (div_lt_iff₀ (by positivity)).mpr hjr

/-- `contactHitEventLt G rate A v L` is measurable for every `L : ℕ`. -/
theorem measurableSet_contactHitEventLt {V : Type*} [Countable V] (G : SimpleGraph V) (rate : ℝ)
    (A : Set V) (v : V) (L : ℕ) :
    MeasurableSet (contactHitEventLt G rate A v (L : ℝ)) := by
  rw [contactHitEventLt_eq_iUnion_dyadicHitEvent]
  exact MeasurableSet.iUnion (measurableSet_dyadicHitEvent G rate A v L)

/-- Measure of `dyadicHitEvent` converges upward to the measure of `contactHitEventLt`. -/
theorem tendsto_measureReal_dyadicHitEvent {V : Type*} (G : SimpleGraph V)
    (rate : ℝ) (A : Set V) (v : V) (L : ℕ) :
    Tendsto (fun M ↦ (contactGraphicalMeasure V).real (dyadicHitEvent G rate A v L M)) atTop
      (𝓝 ((contactGraphicalMeasure V).real (contactHitEventLt G rate A v (L : ℝ)))) := by
  rw [contactHitEventLt_eq_iUnion_dyadicHitEvent]
  have h := tendsto_measure_iUnion_atTop (μ := contactGraphicalMeasure V)
    (dyadicHitEvent_mono G rate A v L)
  have hfin : (contactGraphicalMeasure V) (⋃ M, dyadicHitEvent G rate A v L M) ≠ ⊤ :=
    measure_ne_top _ _
  exact (ENNReal.continuousAt_toReal hfin).tendsto.comp h

/-- Monotonicity of the filtration generated by `sampleBefore rate t`. -/
theorem measurableSet_comap_sampleBefore_mono {V : Type*} {rate t₁ t₂ : ℝ} (hr : 0 ≤ rate)
    (hle : t₁ ≤ t₂) {A : Set (ContactGraphicalSample V)}
    (hA : MeasurableSet[MeasurableSpace.comap (sampleBefore rate t₁) inferInstance] A) :
    MeasurableSet[MeasurableSpace.comap (sampleBefore rate t₂) inferInstance] A := by
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨sampleBefore rate t₁ ⁻¹' S, hS.preimage (measurable_sampleBefore rate t₁), ?_⟩
  ext ω
  simp only [mem_preimage, sampleBefore_sampleBefore_of_le hr hle]

/-- **Dyadic First-Hit Restart (Concatenation)**: if whenever `w ∈ ξ_t^{G, {u}}` (`t ∈ [0, L)`)
and `sampleRestart rate t ω ∈ B` we have `ω ∈ Target` (almost surely for each `t`), then
`P(contactHitEventLt G rate {u} w L) * P(B) ≤ P(Target)`. -/
theorem dyadicRestart_concat_le {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate : ℝ} (hr : 0 < rate) (u w : V) (L : ℕ)
    {B Target : Set (ContactGraphicalSample V)} (hB : MeasurableSet B)
    (hstep : ∀ t : ℝ, 0 ≤ t → t < L →
      ∀ᵐ ω ∂(contactGraphicalMeasure V),
        w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} t →
        sampleRestart rate t ω ∈ B → ω ∈ Target) :
    (contactGraphicalMeasure V).real (contactHitEventLt G rate {u} w (L : ℝ)) *
        (contactGraphicalMeasure V).real B ≤
      (contactGraphicalMeasure V).real Target := by
  have hM : ∀ M : ℕ,
      (contactGraphicalMeasure V).real (dyadicHitEvent G rate {u} w L M) *
          (contactGraphicalMeasure V).real B ≤
        (contactGraphicalMeasure V).real Target := by
    intro M
    let t (j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ) ^ M
    let N : ℕ := L * 2 ^ M
    let E (j : ℕ) : Set (ContactGraphicalSample V) :=
      {ω | w ∈ (canonicalHarrisEnv rate (sampleBefore rate (t j) ω)).infectedSet G rate {u} (t j)}
    let F (j : ℕ) : Set (ContactGraphicalSample V) :=
      E j \ ⋃ i ∈ Finset.range j, E i
    have hE_comap (j : ℕ) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate (t j)) inferInstance] (E j) :=
      MeasurableSpace.measurableSet_comap.mpr
        ⟨_, measurableSet_mem_infectedSet G rate {u} w measurable_const, rfl⟩
    have hF_comap (j : ℕ) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate (t j)) inferInstance] (F j) := by
      refine (hE_comap j).diff (Finset.measurableSet_biUnion _ fun i hi ↦ ?_)
      have hle : t i ≤ t j := by
        simp only [Finset.mem_range] at hi
        exact div_le_div_of_nonneg_right (by exact_mod_cast hi.le) (by positivity)
      exact measurableSet_comap_sampleBefore_mono hr.le hle (hE_comap i)
    have hF_meas (j : ℕ) : MeasurableSet (F j) :=
      (measurable_sampleBefore rate (t j)).comap_le _ (hF_comap j)
    have hF_disj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) F := by
      intro i _ j _ hij
      change Disjoint (F i) (F j)
      rw [Set.disjoint_left]
      intro ω hωi hωj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hωj.2 (mem_biUnion (Finset.mem_range.mpr hlt) hωi.1)
      · exact hωi.2 (mem_biUnion (Finset.mem_range.mpr hgt) hωj.1)
    have hF_union : (⋃ j ∈ Finset.range N, F j) = ⋃ j ∈ Finset.range N, E j := by
      ext ω
      simp only [mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, hFj⟩; exact ⟨j, hj, hFj.1⟩
      · rintro ⟨j, hj, hEj⟩
        classical
        let j₀ := Nat.find (⟨j, hEj⟩ : ∃ m, ω ∈ E m)
        have hj₀_le : j₀ ≤ j := Nat.find_min' _ hEj
        refine ⟨j₀, lt_of_le_of_lt hj₀_le hj, Nat.find_spec (⟨j, hEj⟩ : ∃ m, ω ∈ E m), ?_⟩
        simp only [mem_iUnion, Finset.mem_range, not_exists]
        intro i hi
        exact Nat.find_min (⟨j, hEj⟩ : ∃ m, ω ∈ E m) hi
    have hE_ae (j : ℕ) :
        E j =ᵐ[contactGraphicalMeasure V]
          {ω | w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j)} := by
      filter_upwards [ae_infectedSet_sampleBefore G hr (by positivity : 0 ≤ t j) le_rfl {u}]
        with ω hω
      simp only [E, mem_ofPred_eq, hω]
    have hU_ae : (⋃ j ∈ Finset.range N, F j) =ᵐ[contactGraphicalMeasure V]
        dyadicHitEvent G rate {u} w L M := by
      rw [hF_union]
      have hall : ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ j : ℕ,
          (ω ∈ E j ↔ w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j)) := by
        rw [ae_all_iff]
        intro j
        filter_upwards [hE_ae j] with ω hω
        exact hω
      filter_upwards [hall] with ω hω
      simp only [dyadicHitEvent, mem_iUnion, Finset.mem_range, mem_ofPred_eq, N]
      exact exists_congr fun j ↦ exists_congr fun _ ↦ hω j
    have hprod (j : ℕ) :
        (contactGraphicalMeasure V).real (F j ∩ sampleRestart rate (t j) ⁻¹' B) =
          (contactGraphicalMeasure V).real (F j) * (contactGraphicalMeasure V).real B := by
      obtain ⟨S, hS_meas, hS_eq⟩ := MeasurableSpace.measurableSet_comap.mp (hF_comap j)
      have hind := indepFun_sampleBefore_sampleRestart (V := V) rate (t j)
      rw [← hS_eq, measureReal_def,
        hind.measure_inter_preimage_eq_mul S B hS_meas hB,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hS_eq,
        (measurePreserving_sampleRestart rate (t j)).measureReal_preimage hB.nullMeasurableSet]
    have hsub_ae : ∀ᵐ ω ∂(contactGraphicalMeasure V),
        ω ∈ (⋃ j ∈ Finset.range N, (F j ∩ sampleRestart rate (t j) ⁻¹' B)) → ω ∈ Target := by
      have hall : ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ j : ℕ, j < N →
          (ω ∈ E j → w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j)) ∧
          (w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j) →
            sampleRestart rate (t j) ω ∈ B → ω ∈ Target) := by
        rw [ae_all_iff]
        intro j
        by_cases hj : j < N
        · have htj_lt : t j < (L : ℝ) := by
            have hlt : (j : ℝ) < (L : ℝ) * (2 : ℝ) ^ M := by exact_mod_cast hj
            exact (div_lt_iff₀ (by positivity)).mpr hlt
          filter_upwards [hE_ae j, hstep (t j) (by positivity) htj_lt] with ω h1 h2 _
          exact ⟨h1.mp, h2⟩
        · exact Eventually.of_forall fun _ h ↦ absurd h hj
      filter_upwards [hall] with ω hω hmem
      simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage] at hmem
      obtain ⟨j, hj, hFj, hBj⟩ := hmem
      exact (hω j hj).2 ((hω j hj).1 hFj.1) hBj
    have hdisj_inter : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun j ↦ F j ∩ sampleRestart rate (t j) ⁻¹' B) :=
      fun i hi j hj hij ↦ (hF_disj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_union :
        (contactGraphicalMeasure V).real
            (⋃ j ∈ Finset.range N, (F j ∩ sampleRestart rate (t j) ⁻¹' B)) =
          (contactGraphicalMeasure V).real (dyadicHitEvent G rate {u} w L M) *
            (contactGraphicalMeasure V).real B := by
      rw [measureReal_biUnion_finset hdisj_inter (fun j _ ↦
        (hF_meas j).inter (hB.preimage (measurable_sampleRestart rate (t j))))]
      simp_rw [hprod]
      rw [← Finset.sum_mul,
        ← measureReal_biUnion_finset hF_disj (fun j _ ↦ hF_meas j),
        measureReal_def, measure_congr hU_ae, ← measureReal_def]
    rw [← hmeas_union, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  exact le_of_tendsto (tendsto_measureReal_dyadicHitEvent G rate {u} w L |>.mul tendsto_const_nhds)
    (Eventually.of_forall hM)

/-- **Dyadic First-Hit Restart (Integer Buckets)**: if whenever `w ∈ ξ_t^{G, {u}}` (`t ∈ [0, L)`)
and `sampleRestart rate t ω ∈ B` we have `ω ∈ Target (⌊t⌋)` (almost surely), then
`P(contactHitEventLt G rate {u} w L) * P(B) ≤ ∑ b ∈ Finset.range L, P(Target b)`. -/
theorem dyadicRestart_sum_bucket_le {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate : ℝ} (hr : 0 < rate) (u w : V) (L : ℕ)
    {B : Set (ContactGraphicalSample V)} (hB : MeasurableSet B)
    (Target : ℕ → Set (ContactGraphicalSample V))
    (hstep : ∀ (b : ℕ) (t : ℝ), b < L → (b : ℝ) ≤ t → t < (b + 1 : ℕ) →
      ∀ᵐ ω ∂(contactGraphicalMeasure V),
        w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} t →
        sampleRestart rate t ω ∈ B → ω ∈ Target b) :
    (contactGraphicalMeasure V).real (contactHitEventLt G rate {u} w (L : ℝ)) *
        (contactGraphicalMeasure V).real B ≤
      ∑ b ∈ Finset.range L, (contactGraphicalMeasure V).real (Target b) := by
  have hM : ∀ M : ℕ,
      (contactGraphicalMeasure V).real (dyadicHitEvent G rate {u} w L M) *
          (contactGraphicalMeasure V).real B ≤
        ∑ b ∈ Finset.range L, (contactGraphicalMeasure V).real (Target b) := by
    intro M
    let t (j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ) ^ M
    let N : ℕ := L * 2 ^ M
    let E (j : ℕ) : Set (ContactGraphicalSample V) :=
      {ω | w ∈ (canonicalHarrisEnv rate (sampleBefore rate (t j) ω)).infectedSet G rate {u} (t j)}
    let F (j : ℕ) : Set (ContactGraphicalSample V) :=
      E j \ ⋃ i ∈ Finset.range j, E i
    have hE_comap (j : ℕ) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate (t j)) inferInstance] (E j) :=
      MeasurableSpace.measurableSet_comap.mpr
        ⟨_, measurableSet_mem_infectedSet G rate {u} w measurable_const, rfl⟩
    have hF_comap (j : ℕ) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate (t j)) inferInstance] (F j) := by
      refine (hE_comap j).diff (Finset.measurableSet_biUnion _ fun i hi ↦ ?_)
      have hle : t i ≤ t j := by
        simp only [Finset.mem_range] at hi
        exact div_le_div_of_nonneg_right (by exact_mod_cast hi.le) (by positivity)
      exact measurableSet_comap_sampleBefore_mono hr.le hle (hE_comap i)
    have hF_meas (j : ℕ) : MeasurableSet (F j) :=
      (measurable_sampleBefore rate (t j)).comap_le _ (hF_comap j)
    have hF_disj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) F := by
      intro i _ j _ hij
      change Disjoint (F i) (F j)
      rw [Set.disjoint_left]
      intro ω hωi hωj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hωj.2 (mem_biUnion (Finset.mem_range.mpr hlt) hωi.1)
      · exact hωi.2 (mem_biUnion (Finset.mem_range.mpr hgt) hωj.1)
    have hE_ae (j : ℕ) :
        E j =ᵐ[contactGraphicalMeasure V]
          {ω | w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j)} := by
      filter_upwards [ae_infectedSet_sampleBefore G hr (by positivity : 0 ≤ t j) le_rfl {u}]
        with ω hω
      simp only [E, mem_ofPred_eq, hω]
    have hU_ae : (⋃ j ∈ Finset.range N, F j) =ᵐ[contactGraphicalMeasure V]
        dyadicHitEvent G rate {u} w L M := by
      have hF_union : (⋃ j ∈ Finset.range N, F j) = ⋃ j ∈ Finset.range N, E j := by
        ext ω
        simp only [mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, hFj⟩; exact ⟨j, hj, hFj.1⟩
        · rintro ⟨j, hj, hEj⟩
          classical
          let j₀ := Nat.find (⟨j, hEj⟩ : ∃ m, ω ∈ E m)
          have hj₀_le : j₀ ≤ j := Nat.find_min' _ hEj
          refine ⟨j₀, lt_of_le_of_lt hj₀_le hj, Nat.find_spec (⟨j, hEj⟩ : ∃ m, ω ∈ E m), ?_⟩
          simp only [mem_iUnion, Finset.mem_range, not_exists]
          intro i hi
          exact Nat.find_min (⟨j, hEj⟩ : ∃ m, ω ∈ E m) hi
      rw [hF_union]
      have hall : ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ j : ℕ,
          (ω ∈ E j ↔ w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j)) := by
        rw [ae_all_iff]
        intro j
        filter_upwards [hE_ae j] with ω hω
        exact hω
      filter_upwards [hall] with ω hω
      simp only [dyadicHitEvent, mem_iUnion, Finset.mem_range, mem_ofPred_eq, N]
      exact exists_congr fun j ↦ exists_congr fun _ ↦ hω j
    have hprod (j : ℕ) :
        (contactGraphicalMeasure V).real (F j ∩ sampleRestart rate (t j) ⁻¹' B) =
          (contactGraphicalMeasure V).real (F j) * (contactGraphicalMeasure V).real B := by
      obtain ⟨S, hS_meas, hS_eq⟩ := MeasurableSpace.measurableSet_comap.mp (hF_comap j)
      have hind := indepFun_sampleBefore_sampleRestart (V := V) rate (t j)
      rw [← hS_eq, measureReal_def,
        hind.measure_inter_preimage_eq_mul S B hS_meas hB,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hS_eq,
        (measurePreserving_sampleRestart rate (t j)).measureReal_preimage hB.nullMeasurableSet]
    let bucket (b : ℕ) : Finset ℕ := (Finset.range N).filter fun j ↦ j / 2 ^ M = b
    have hbucket_le (b : ℕ) (hb : b ∈ Finset.range L) :
        ∑ j ∈ bucket b, (contactGraphicalMeasure V).real (F j) *
            (contactGraphicalMeasure V).real B ≤
          (contactGraphicalMeasure V).real (Target b) := by
      have hbL : b < L := Finset.mem_range.mp hb
      have hdisj_b : Set.PairwiseDisjoint (bucket b : Set ℕ)
          (fun j ↦ F j ∩ sampleRestart rate (t j) ⁻¹' B) :=
        fun i hi j hj hij ↦
          (hF_disj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij).mono
            Set.inter_subset_left Set.inter_subset_left
      have hsub_b : ∀ᵐ ω ∂(contactGraphicalMeasure V),
          ω ∈ (⋃ j ∈ bucket b, (F j ∩ sampleRestart rate (t j) ⁻¹' B)) → ω ∈ Target b := by
        have hall : ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ j : ℕ, j ∈ bucket b →
            (ω ∈ E j → w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j)) ∧
            (w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t j) →
              sampleRestart rate (t j) ω ∈ B → ω ∈ Target b) := by
          rw [ae_all_iff]
          intro j
          by_cases hj : j ∈ bucket b
          · have hdiv : j / 2 ^ M = b := (Finset.mem_filter.mp hj).2
            have hpos2 : 0 < 2 ^ M := by positivity
            have hlo : b * 2 ^ M ≤ j := by
              have := Nat.div_mul_le_self j (2 ^ M); rwa [hdiv] at this
            have hhi : j < (b + 1) * 2 ^ M := by
              have := Nat.lt_mul_div_succ j hpos2; rw [hdiv] at this; linarith
            have htlo : (b : ℝ) ≤ t j := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast hlo
            have hthi : t j < ((b + 1 : ℕ) : ℝ) := by
              rw [div_lt_iff₀ (by positivity)]
              exact_mod_cast hhi
            filter_upwards [hE_ae j, hstep b (t j) hbL htlo hthi] with ω h1 h2 _
            exact ⟨h1.mp, h2⟩
          · exact Eventually.of_forall fun _ h ↦ absurd h hj
        filter_upwards [hall] with ω hω hmem
        simp only [mem_iUnion, mem_inter_iff, mem_preimage] at hmem
        obtain ⟨j, hj, hFj, hBj⟩ := hmem
        exact (hω j hj).2 ((hω j hj).1 hFj.1) hBj
      calc
        ∑ j ∈ bucket b, (contactGraphicalMeasure V).real (F j) *
            (contactGraphicalMeasure V).real B
            = ∑ j ∈ bucket b,
                (contactGraphicalMeasure V).real (F j ∩ sampleRestart rate (t j) ⁻¹' B) := by
              simp_rw [hprod]
        _ = (contactGraphicalMeasure V).real
              (⋃ j ∈ bucket b, (F j ∩ sampleRestart rate (t j) ⁻¹' B)) :=
              (measureReal_biUnion_finset hdisj_b fun j _ ↦
                (hF_meas j).inter (hB.preimage (measurable_sampleRestart rate (t j)))).symm
        _ ≤ (contactGraphicalMeasure V).real (Target b) := by
              rw [measureReal_def, measureReal_def]
              exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_b)
    have hsum_buckets :
        ∑ b ∈ Finset.range L, ∑ j ∈ bucket b, (contactGraphicalMeasure V).real (F j) =
          ∑ j ∈ Finset.range N, (contactGraphicalMeasure V).real (F j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ j / 2 ^ M) (s := Finset.range N)
        (t := Finset.range L)]
      intro j hj
      rw [Finset.mem_range] at hj ⊢
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    calc
      (contactGraphicalMeasure V).real (dyadicHitEvent G rate {u} w L M) *
          (contactGraphicalMeasure V).real B
          = (contactGraphicalMeasure V).real (⋃ j ∈ Finset.range N, F j) *
              (contactGraphicalMeasure V).real B := by
            rw [measureReal_def, ← measure_congr hU_ae, ← measureReal_def]
      _ = (∑ j ∈ Finset.range N, (contactGraphicalMeasure V).real (F j)) *
            (contactGraphicalMeasure V).real B := by
            rw [measureReal_biUnion_finset hF_disj fun j _ ↦ hF_meas j]
      _ = ∑ b ∈ Finset.range L, ∑ j ∈ bucket b,
            (contactGraphicalMeasure V).real (F j) * (contactGraphicalMeasure V).real B := by
            rw [← hsum_buckets, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul _ _ _
      _ ≤ ∑ b ∈ Finset.range L, (contactGraphicalMeasure V).real (Target b) :=
            Finset.sum_le_sum hbucket_le
  exact le_of_tendsto (tendsto_measureReal_dyadicHitEvent G rate {u} w L |>.mul tendsto_const_nhds)
    (Eventually.of_forall hM)

end SubgraphAndJump

/-! ### Hitting probabilities and supercritical tube slabs on `regularTreeBranchGraph k` -/

section TreeHitAndSlab

/-- Probability that the contact process on `regularTreeBranchGraph k` starting from `base` ever
hits `treeRayVertex hk n` (distance `n` from `base`). -/
noncomputable def treeHitProb {k : ℕ} (hk : 1 ≤ k) (rate : ℝ) (n : ℕ) : ℝ :=
  (contactGraphicalMeasure (RegularTreeBranch k)).real
    (contactHitEvent (regularTreeBranchGraph k) rate {RegularTreeBranch.base}
      (treeRayVertex hk n))

/-- Definitional formula for `treeHitProb`. -/
theorem treeHitProb_def {k : ℕ} (hk : 1 ≤ k) (rate : ℝ) (n : ℕ) :
    treeHitProb hk rate n =
      (contactGraphicalMeasure (RegularTreeBranch k)).real
        (contactHitEvent (regularTreeBranchGraph k) rate {RegularTreeBranch.base}
          (treeRayVertex hk n)) := rfl

/-- Automorphism invariance of tube-restricted fixed-time transition probability on
`regularTreeBranchGraph k`. -/
theorem tube_slab_prob_eq_of_dist_eq {k : ℕ} (hk : 1 ≤ k) (rate : ℝ) (R : ℕ) (T : ℝ)
    {u₁ v₁ u₂ v₂ : RegularTreeBranch k}
    (hdist : (regularTreeBranchGraph k).dist u₁ v₁ = (regularTreeBranchGraph k).dist u₂ v₂) :
    (contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | v₁ ∈ (canonicalHarrisEnv rate ω).infectedSet
          ((regularTreeBranchGraph k).subgraphOn (treeTube k u₁ v₁ R : Set _)) rate {u₁} T} =
      (contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | v₂ ∈ (canonicalHarrisEnv rate ω).infectedSet
          ((regularTreeBranchGraph k).subgraphOn (treeTube k u₂ v₂ R : Set _)) rate {u₂} T} := by
  obtain ⟨φ, hφu, hφv⟩ := exists_iso_map_pair_of_dist_eq hk hdist
  have hS : φ '' (treeTube k u₁ v₁ R : Set _) = (treeTube k u₂ v₂ R : Set _) := by
    rw [← Finset.coe_image, map_treeTube, hφu, hφv]
  let ψ : (regularTreeBranchGraph k).subgraphOn (treeTube k u₁ v₁ R : Set _) ≃g
      (regularTreeBranchGraph k).subgraphOn (treeTube k u₂ v₂ R : Set _) :=
    (isoSubgraphOn φ _).trans
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          change ((regularTreeBranchGraph k).subgraphOn (treeTube k u₂ v₂ R : Set _)).Adj a b ↔
            ((regularTreeBranchGraph k).subgraphOn (φ '' (treeTube k u₁ v₁ R : Set _))).Adj a b
          rw [hS] }
  have hpre : comapGraphicalSample φ ⁻¹'
      {ω | v₁ ∈ (canonicalHarrisEnv rate ω).infectedSet
        ((regularTreeBranchGraph k).subgraphOn (treeTube k u₁ v₁ R : Set _)) rate {u₁} T} =
      {ω | v₂ ∈ (canonicalHarrisEnv rate ω).infectedSet
        ((regularTreeBranchGraph k).subgraphOn (treeTube k u₂ v₂ R : Set _)) rate {u₂} T} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff,
      exists_eq_left]
    rw [canonicalHarrisEnv_comapGraphicalSample]
    have hiff := HarrisEnv.hasOpenPath_comap_iso_iff ψ (ω := canonicalHarrisEnv rate ω)
      (rate := rate) (s := 0) (t := T) (w₁ := u₁) (w₂ := v₁)
    have hψ_fn : (ψ : RegularTreeBranch k → RegularTreeBranch k) = φ := rfl
    rw [hψ_fn, hφu, hφv] at hiff
    exact hiff
  rw [← hpre]
  exact ((measurePreserving_comapGraphicalSample φ.injective).measureReal_preimage
    (measurableSet_mem_infectedSet _ _ _ _ measurable_const).nullMeasurableSet).symm

/-- Automorphism invariance of ball-restricted finite-horizon hitting probability on
`regularTreeBranchGraph k`. -/
theorem ball_hitLt_prob_eq_of_dist_eq {k : ℕ} (hk : 1 ≤ k) (rate : ℝ) (R : ℕ) (T : ℕ)
    {u₁ v₁ u₂ v₂ : RegularTreeBranch k}
    (hdist : (regularTreeBranchGraph k).dist u₁ v₁ = (regularTreeBranchGraph k).dist u₂ v₂) :
    (contactGraphicalMeasure (RegularTreeBranch k)).real
        (contactHitEventLt
          ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k u₁ R : Set _))
          rate {u₁} v₁ (T : ℝ)) =
      (contactGraphicalMeasure (RegularTreeBranch k)).real
        (contactHitEventLt
          ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k u₂ R : Set _))
          rate {u₂} v₂ (T : ℝ)) := by
  obtain ⟨φ, hφu, hφv⟩ := exists_iso_map_pair_of_dist_eq hk hdist
  have hS : φ '' (treeClosedBall k u₁ R : Set _) = (treeClosedBall k u₂ R : Set _) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, mem_treeClosedBall_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [← hφu, φ.dist_eq]; exact hx
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [← φ.dist_eq, hφu, φ.apply_symm_apply]; exact hy
  let ψ : (regularTreeBranchGraph k).subgraphOn (treeClosedBall k u₁ R : Set _) ≃g
      (regularTreeBranchGraph k).subgraphOn (treeClosedBall k u₂ R : Set _) :=
    (isoSubgraphOn φ _).trans
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by
          change ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k u₂ R : Set _)).Adj a b ↔
            ((regularTreeBranchGraph k).subgraphOn
              (φ '' (treeClosedBall k u₁ R : Set _))).Adj a b
          rw [hS] }
  have hpre : comapGraphicalSample φ ⁻¹'
      contactHitEventLt ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k u₁ R : Set _))
        rate {u₁} v₁ (T : ℝ) =
      contactHitEventLt ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k u₂ R : Set _))
        rate {u₂} v₂ (T : ℝ) := by
    ext ω
    simp only [mem_preimage, contactHitEventLt, mem_ofPred_eq, HarrisEnv.mem_infectedSet,
      Set.mem_singleton_iff, exists_eq_left]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [canonicalHarrisEnv_comapGraphicalSample]
    have hiff := HarrisEnv.hasOpenPath_comap_iso_iff ψ (ω := canonicalHarrisEnv rate ω)
      (rate := rate) (s := 0) (t := t) (w₁ := u₁) (w₂ := v₁)
    have hψ_fn : (ψ : RegularTreeBranch k → RegularTreeBranch k) = φ := rfl
    rw [hψ_fn, hφu, hφv] at hiff
    exact hiff
  rw [← hpre]
  exact ((measurePreserving_comapGraphicalSample φ.injective).measureReal_preimage
    (measurableSet_contactHitEventLt _ _ _ _ T).nullMeasurableSet).symm

/-- Finite ball and horizon exhaustion of `contactHitEvent` on `regularTreeBranchGraph k`. -/
theorem contactHitEvent_eq_iUnion_ball_lt {k : ℕ} (rate : ℝ) (u v : RegularTreeBranch k) :
    contactHitEvent (regularTreeBranchGraph k) rate {u} v =
      ⋃ N : ℕ, contactHitEventLt
        ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k u N : Set _))
        rate {u} v (N : ℝ) := by
  ext ω
  simp only [contactHitEvent, contactHitEventLt, mem_ofPred_eq, mem_iUnion,
    HarrisEnv.mem_infectedSet, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨t, ht0, hp⟩
    obtain ⟨S, hSfin, huS, hvS, hpS⟩ := HarrisEnv.hasOpenPath_iff_exists_finite_induce.mp hp
    let Sf : Finset (RegularTreeBranch k) := hSfin.toFinset
    let R : ℕ := Sf.sup (fun x ↦ (regularTreeBranchGraph k).dist u x)
    let N : ℕ := max R (Nat.floor t + 1)
    have hS_sub : S ⊆ (treeClosedBall k u N : Set _) := by
      intro x hx
      rw [Finset.mem_coe, mem_treeClosedBall_iff]
      exact (Finset.le_sup (f := fun z ↦ (regularTreeBranchGraph k).dist u z)
        (hSfin.mem_toFinset.mpr hx)).trans (le_max_left R _)
    refine ⟨N, t, ht0, ?_, ?_⟩
    · have hfl : t < (Nat.floor t + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one t
      exact hfl.trans_le (by exact_mod_cast le_max_right R (Nat.floor t + 1))
    · let f : (regularTreeBranchGraph k).induce S →g
          (regularTreeBranchGraph k).subgraphOn (treeClosedBall k u N : Set _) :=
        { toFun := Subtype.val
          map_rel' := fun {a b} h ↦ ⟨hS_sub a.property, hS_sub b.property, h⟩ }
      exact hpS.map_hom f
  · rintro ⟨N, t, ht0, _, hp⟩
    exact ⟨t, ht0, hp.mono (subgraphOn_le _ _) le_rfl⟩

/-- Along the ray `treeRayVertex hk`, the distance between `treeRayVertex hk a` and
`treeRayVertex hk b` equals `|a - b|`. -/
theorem dist_treeRayVertex {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    (regularTreeBranchGraph k).dist (treeRayVertex hk a) (treeRayVertex hk b) =
      (a - b) + (b - a) := by
  suffices ∀ m n : ℕ, m ≤ n →
      (regularTreeBranchGraph k).dist (treeRayVertex hk m) (treeRayVertex hk n) = n - m by
    rcases le_total a b with hab | hba
    · rw [this a b hab]; omega
    · rw [(regularTreeBranchGraph k).dist_comm, this b a hba]; omega
  intro m n hmn
  cases m with
  | zero =>
    rw [treeRayVertex_zero, dist_base_regularTreeBranchGraph_eq_depth, depth_treeRayVertex]
    omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      rw [treeRayVertex_succ, treeRayVertex_succ, (regularTreeBranchGraph k).dist_comm]
      have hrep : List.replicate n (⟨0, hk⟩ : Fin k) =
          List.replicate (n - m) ⟨0, hk⟩ ++ List.replicate m ⟨0, hk⟩ := by
        rw [← List.replicate_add, Nat.sub_add_cancel (by omega)]
      rw [hrep, dist_branch_append_eq, List.length_replicate]
      omega

/-- **Supercritical Geodesic-Tube Slab Extraction**: if `2 ≤ k`, `0 < rate`, and there exists
`n₀ ≥ 1` with `(1 / √k)^{n₀} < treeHitProb hk rate n₀`, then there exist tube radius `R₀`,
macro-step length `L > R₀ + 1`, integer slab duration `T ≥ 1`, and slab transition lower bound
`p_slab > 0` such that `2 ≤ k ^ (L - (R₀ + 1)) * p_slab ^ 2` and every pair `(u, v)` at
distance `L` achieves at least `p_slab` inside `treeTube k u v R₀` at time `T`. -/
theorem exists_tube_slab_supercritical {k : ℕ} (hk : 2 ≤ k) {rate : ℝ} (hr : 0 < rate)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hhit : (1 / Real.sqrt (k : ℝ)) ^ n₀ < treeHitProb (by omega : 1 ≤ k) rate n₀) :
    ∃ (R₀ L T : ℕ) (p_slab : ℝ),
      R₀ + 1 < L ∧ 1 ≤ T ∧ 0 < p_slab ∧
      2 ≤ (k : ℝ) ^ (L - (R₀ + 1)) * p_slab ^ 2 ∧
      ∀ u v : RegularTreeBranch k, (regularTreeBranchGraph k).dist u v = L →
        p_slab ≤ (contactGraphicalMeasure (RegularTreeBranch k)).real
          {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet
            ((regularTreeBranchGraph k).subgraphOn (treeTube k u v R₀ : Set _)) rate {u} (T : ℝ)}
    := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let o : RegularTreeBranch k := RegularTreeBranch.base
  let v₀ : RegularTreeBranch k := treeRayVertex hk1 n₀
  -- Step 1: pick finite N₀ ≥ 1 (taking R₀ = N₀, T₀ = N₀) so base ball-hit prob q₀ > k^{-n₀/2}
  have hmono : Monotone fun N : ℕ ↦
      contactHitEventLt ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k o N : Set _))
        rate {o} v₀ (N : ℝ) := by
    intro N₁ N₂ hN ω ⟨t, ht0, htN, u, hu, hp⟩
    refine ⟨t, ht0, htN.trans_le (by exact_mod_cast hN), u, hu, hp.mono ?_ le_rfl⟩
    refine subgraphOn_mono _ fun x hx ↦ ?_
    rw [Finset.mem_coe, mem_treeClosedBall_iff] at hx ⊢
    exact hx.trans hN
  have htend : Tendsto (fun N : ℕ ↦
      (contactGraphicalMeasure (RegularTreeBranch k)).real
        (contactHitEventLt ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k o N : Set _))
          rate {o} v₀ (N : ℝ))) atTop (𝓝 (treeHitProb hk1 rate n₀)) := by
    rw [treeHitProb_def, contactHitEvent_eq_iUnion_ball_lt]
    have h := tendsto_measure_iUnion_atTop (μ := contactGraphicalMeasure (RegularTreeBranch k))
      hmono
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
  have hev := htend.eventually (eventually_gt_nhds hhit)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  let R₀ : ℕ := max N₁ 1
  have hR₀_pos : 1 ≤ R₀ := le_max_right N₁ 1
  let q₀ : ℝ := (contactGraphicalMeasure (RegularTreeBranch k)).real
    (contactHitEventLt ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k o R₀ : Set _))
      rate {o} v₀ (R₀ : ℝ))
  have hq₀_gt : (1 / Real.sqrt (k : ℝ)) ^ n₀ < q₀ := hN₁ R₀ (le_max_left N₁ 1)
  have hq₀_pos : 0 < q₀ := (by positivity : (0 : ℝ) < (1 / Real.sqrt (k : ℝ)) ^ n₀).trans hq₀_gt
  -- Step 2: m-step dyadic concatenation inside treeTube k o (treeRayVertex hk1 (m * n₀)) R₀
  let qTube (m : ℕ) : ℝ :=
    (contactGraphicalMeasure (RegularTreeBranch k)).real
      (contactHitEventLt
        ((regularTreeBranchGraph k).subgraphOn
          (treeTube k o (treeRayVertex hk1 (m * n₀)) R₀ : Set _))
        rate {o} (treeRayVertex hk1 (m * n₀)) ((m * R₀ : ℕ) : ℝ))
  have hqTube_ge : ∀ m : ℕ, 1 ≤ m → q₀ ^ m ≤ qTube m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.zero_add, pow_one, one_mul, qTube]
        refine measureReal_mono fun ω ⟨t, ht0, htR, u, hu, hp⟩ ↦
          ⟨t, ht0, htR, u, hu, hp.mono (subgraphOn_mono _ fun x hx ↦ ?_) le_rfl⟩
        rw [Finset.mem_coe, mem_treeClosedBall_iff] at hx
        rw [Finset.mem_coe, mem_treeTube_iff]
        have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
        have htri : (regularTreeBranchGraph k).dist x (treeRayVertex hk1 n₀) ≤
            (regularTreeBranchGraph k).dist x o +
              (regularTreeBranchGraph k).dist o (treeRayVertex hk1 n₀) := hconn.dist_triangle
        have hcomm : (regularTreeBranchGraph k).dist x o = (regularTreeBranchGraph k).dist o x :=
          (regularTreeBranchGraph k).dist_comm
        omega
      | succ m' =>
        let m1 : ℕ := m' + 1
        have hm1 : 1 ≤ m1 := Nat.succ_pos m'
        have ih' := ih hm1
        let w : RegularTreeBranch k := treeRayVertex hk1 (m1 * n₀)
        let v : RegularTreeBranch k := treeRayVertex hk1 ((m1 + 1) * n₀)
        let G_prev := (regularTreeBranchGraph k).subgraphOn (treeTube k o w R₀ : Set _)
        let G_next := (regularTreeBranchGraph k).subgraphOn (treeTube k o v R₀ : Set _)
        let G_ball := (regularTreeBranchGraph k).subgraphOn (treeClosedBall k w R₀ : Set _)
        let B := contactHitEventLt G_ball rate {w} v (R₀ : ℝ)
        have hB_meas : MeasurableSet B := measurableSet_contactHitEventLt G_ball rate {w} v R₀
        have hB_prob : (contactGraphicalMeasure (RegularTreeBranch k)).real B = q₀ := by
          apply ball_hitLt_prob_eq_of_dist_eq hk1 rate R₀ R₀
          have h1 := dist_treeRayVertex hk1 (m1 * n₀) ((m1 + 1) * n₀)
          have h2 := dist_treeRayVertex hk1 0 n₀
          simp only [treeRayVertex_zero] at h2
          rw [h1, h2]
          have hle : m1 * n₀ ≤ (m1 + 1) * n₀ := Nat.mul_le_mul_right n₀ (Nat.le_succ m1)
          have heq : (m1 + 1) * n₀ - m1 * n₀ = n₀ := by rw [Nat.succ_mul]; omega
          omega
        have hmul_step : (m1 + 1) * n₀ = m1 * n₀ + n₀ := Nat.succ_mul m1 n₀
        have hd_ow : (regularTreeBranchGraph k).dist o w = m1 * n₀ := by
          rw [dist_base_regularTreeBranchGraph_eq_depth, depth_treeRayVertex]
        have hd_ov : (regularTreeBranchGraph k).dist o v = (m1 + 1) * n₀ := by
          rw [dist_base_regularTreeBranchGraph_eq_depth, depth_treeRayVertex]
        have hd_wv : (regularTreeBranchGraph k).dist w v = n₀ := by
          have h1 := dist_treeRayVertex hk1 (m1 * n₀) ((m1 + 1) * n₀)
          rw [h1, hmul_step]
          omega
        have hprev_le : G_prev ≤ G_next := by
          refine subgraphOn_mono _ fun x hx ↦ ?_
          rw [Finset.mem_coe, mem_treeTube_iff] at hx ⊢
          have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
          have htri : (regularTreeBranchGraph k).dist x v ≤
              (regularTreeBranchGraph k).dist x w + (regularTreeBranchGraph k).dist w v :=
            hconn.dist_triangle
          omega
        have hball_le : G_ball ≤ G_next := by
          refine subgraphOn_mono _ fun x hx ↦ ?_
          rw [Finset.mem_coe, mem_treeClosedBall_iff] at hx
          rw [Finset.mem_coe, mem_treeTube_iff]
          have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
          have htri1 : (regularTreeBranchGraph k).dist o x ≤
              (regularTreeBranchGraph k).dist o w + (regularTreeBranchGraph k).dist w x :=
            hconn.dist_triangle
          have htri2 : (regularTreeBranchGraph k).dist x v ≤
              (regularTreeBranchGraph k).dist x w + (regularTreeBranchGraph k).dist w v :=
            hconn.dist_triangle
          have hcomm : (regularTreeBranchGraph k).dist x w =
              (regularTreeBranchGraph k).dist w x := (regularTreeBranchGraph k).dist_comm
          omega
        have hconcat := dyadicRestart_concat_le G_prev hr o w (m1 * R₀) hB_meas
          (Target := contactHitEventLt G_next rate {o} v (((m1 + 1) * R₀ : ℕ) : ℝ)) (by
          intro t ht0 htlt
          filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
            ae_noArrival_at_contactGraphicalMeasure hr t] with ω hlim ⟨hno_rec, hno_arr⟩ h1 h2
          obtain ⟨u1, hu1, hp1⟩ := h1
          simp only [Set.mem_singleton_iff] at hu1; subst hu1
          obtain ⟨s, hs0, hsR, u2, hu2, hp2⟩ := h2
          simp only [Set.mem_singleton_iff] at hu2; subst hu2
          have hp2' : (canonicalHarrisEnv rate ω).HasOpenPath G_ball rate t w (t + s) v := by
            have hiff := hasOpenPath_sampleRestart_iff (G := G_ball) hr ht0 (a := 0) (b := s)
              le_rfl hlim hno_rec hno_arr (u := w) (v := v)
            simpa only [add_zero] using hiff.mp hp2
          refine ⟨t + s, add_nonneg ht0 hs0, ?_, o, rfl,
            (hp1.mono hprev_le le_rfl).trans (hp2'.mono hball_le le_rfl)⟩
          have hmulR : ((m1 + 1) * R₀ : ℕ) = m1 * R₀ + R₀ := Nat.succ_mul m1 R₀
          rw [hmulR, Nat.cast_add]
          linarith)
        rw [hB_prob] at hconcat
        calc
          q₀ ^ (m1 + 1) = q₀ ^ m1 * q₀ := pow_succ q₀ m1
          _ ≤ qTube m1 * q₀ := mul_le_mul_of_nonneg_right ih' hq₀_pos.le
          _ ≤ qTube (m1 + 1) := hconcat
  -- Step 3: choose m large enough that k^{m*n₀ - (R₀ + 1)} * (q₀^m / (e * m * R₀))^2 ≥ 2
  have hα_gt : 1 < (k : ℝ) ^ n₀ * q₀ ^ 2 := by
    have hsq : ((1 / Real.sqrt (k : ℝ)) ^ n₀) ^ 2 < q₀ ^ 2 :=
      pow_lt_pow_left₀ hq₀_gt (by positivity) two_ne_zero
    have hpow_eq : ((1 / Real.sqrt (k : ℝ)) ^ n₀) ^ 2 = ((k : ℝ) ^ n₀)⁻¹ := by
      rw [← pow_mul, mul_comm n₀ 2, pow_mul, div_pow, one_pow, Real.sq_sqrt hk_pos.le,
        one_div, inv_pow]
    rw [hpow_eq] at hsq
    calc
      (1 : ℝ) = (k : ℝ) ^ n₀ * ((k : ℝ) ^ n₀)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ < (k : ℝ) ^ n₀ * q₀ ^ 2 := mul_lt_mul_of_pos_left hsq (by positivity)
  let α : ℝ := (k : ℝ) ^ n₀ * q₀ ^ 2
  let C : ℝ := 2 * (k : ℝ) ^ (R₀ + 1) * Real.exp 2 * (R₀ : ℝ) ^ 2
  have hC_pos : 0 < C := by positivity
  -- Use α^m / m^2 → ∞ (elementary binomial bound: for δ = α - 1 > 0, α^m ≥ C(m,3) δ^3)
  let δ : ℝ := α - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hα_gt
  obtain ⟨m, hm_ge⟩ : ∃ m : ℕ, max (R₀ + 2) (Nat.ceil (12 * C / δ ^ 3) + 3) ≤ m :=
    ⟨max (R₀ + 2) (Nat.ceil (12 * C / δ ^ 3) + 3), le_rfl⟩
  have hm_pos : 1 ≤ m := by omega
  have hL_gt : R₀ + 1 < m * n₀ := by
    have : R₀ + 2 ≤ m := (le_max_left _ _).trans hm_ge
    nlinarith
  have hm3 : 3 ≤ m := by
    have : Nat.ceil (12 * C / δ ^ 3) + 3 ≤ m := (le_max_right _ _).trans hm_ge
    omega
  have hα_dom : C * (m : ℝ) ^ 2 ≤ α ^ m := by
    have hbin : ((m.choose 3 : ℕ) : ℝ) * δ ^ 3 ≤ (1 + δ) ^ m := by
      rw [add_pow]
      have hterm := Finset.single_le_sum
        (f := fun i ↦ (1 : ℝ) ^ i * δ ^ (m - i) * (m.choose i : ℝ))
        (fun i _ ↦ by positivity) (a := m - 3)
        (Finset.mem_range.mpr (show m - 3 < m + 1 by omega))
      have hsub : m - (m - 3) = 3 := by omega
      have hch : m.choose (m - 3) = m.choose 3 := Nat.choose_symm (by omega)
      rw [one_pow, one_mul, hsub, hch, mul_comm] at hterm
      exact hterm
    have hchoose : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 ≤ (m.choose 3 : ℕ) := by
      have hnat : m * (m - 1) * (m - 2) = 6 * m.choose 3 := by
        have h1 := Nat.choose_succ_right_eq m 2
        have h2 := Nat.choose_two_right m
        have h3 : m.choose 3 * 3 = m.choose 2 * (m - 2) := by
          simpa [Nat.mul_comm] using h1
        have h4 : 2 * m.choose 2 = m * (m - 1) := by
          rw [h2]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
        nlinarith
      have hcast : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) = 6 * (m.choose 3 : ℝ) := by
        have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          simpa using (Nat.cast_sub (show 1 ≤ m by omega) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ))
        have h2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          simpa using (Nat.cast_sub (show 2 ≤ m by omega) : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - (2 : ℕ))
        rw [← h1, ← h2]
        exact_mod_cast hnat
      linarith
    have hm_sub : 12 * C / δ ^ 3 ≤ (m : ℝ) - 2 := by
      have h1 : (Nat.ceil (12 * C / δ ^ 3) : ℝ) + 3 ≤ (m : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans hm_ge
      linarith [Nat.le_ceil (12 * C / δ ^ 3)]
    have hm_half : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hα_eq : α = 1 + δ := by simp [δ]
    rw [hα_eq]
    have hprod_le : (m : ℝ) * ((m : ℝ) / 2) * (12 * C / δ ^ 3) ≤
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      have h1 : (m : ℝ) * ((m : ℝ) / 2) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hm_half (by positivity)
      exact mul_le_mul h1 hm_sub (by positivity) (by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        nlinarith)
    calc
      C * (m : ℝ) ^ 2
          = ((m : ℝ) * ((m : ℝ) / 2) * (12 * C / δ ^ 3) / 6) * δ ^ 3 := by
            field_simp; ring
      _ ≤ ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * δ ^ 3 := by
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hprod_le (by norm_num)) (by positivity)
      _ ≤ ((m.choose 3 : ℕ) : ℝ) * δ ^ 3 := mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ ≤ (1 + δ) ^ m := hbin
  -- Step 4: bucket pigeonhole over m * R₀ integer times
  let L : ℕ := m * n₀
  let L_T : ℕ := m * R₀
  have hLT_pos : 1 ≤ L_T := Nat.mul_pos hm_pos hR₀_pos
  let vL : RegularTreeBranch k := treeRayVertex hk1 L
  let G_tube := (regularTreeBranchGraph k).subgraphOn (treeTube k o vL R₀ : Set _)
  let B_hold : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
    {ω' | 1 < max (ω' (Sum.inl vL) 0) 0}
  have hB_hold_meas : MeasurableSet B_hold :=
    measurableSet_lt measurable_const
      (((measurable_pi_apply (0 : ℕ)).comp
        (measurable_pi_apply (Sum.inl vL : ContactStreamIndex (RegularTreeBranch k)))).max
        measurable_const)
  have hB_hold_prob :
      (contactGraphicalMeasure (RegularTreeBranch k)).real B_hold = Real.exp (-1) :=
    noRecovery_unit_prob vL
  let Target (b : ℕ) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
    {ω | vL ∈ (canonicalHarrisEnv rate ω).infectedSet G_tube rate {o} ((b + 1 : ℕ) : ℝ)}
  have hsum_ge := dyadicRestart_sum_bucket_le G_tube hr o vL L_T hB_hold_meas Target (by
    intro b t _ htlo hthi
    have ht0 : 0 ≤ t := (Nat.cast_nonneg b).trans htlo
    filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
      ae_noArrival_at_contactGraphicalMeasure hr t] with ω hlim ⟨hno_rec, hno_arr⟩ h1 h2
    obtain ⟨u1, hu1, hp1⟩ := h1
    simp only [Set.mem_singleton_iff] at hu1; subst hu1
    have hrem_nn : 0 ≤ ((b + 1 : ℕ) : ℝ) - t := sub_nonneg.mpr hthi.le
    have hrem_le : ((b + 1 : ℕ) : ℝ) - t ≤ 1 := by
      push_cast; linarith
    have hfree_r : (canonicalHarrisEnv rate (sampleRestart rate t ω)).IsRecoveryFree vL 0
        (((b + 1 : ℕ) : ℝ) - t) := by
      rw [HarrisEnv.isRecoveryFree_iff]
      intro τ hτ hrec
      obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate _ vL τ).mp hrec
      have h0le : recoveryArrival vL 0 (sampleRestart rate t ω) ≤
          recoveryArrival vL n (sampleRestart rate t ω) :=
        monotone_streamArrival 1 ((sampleRestart rate t ω) (.inl vL)) (Nat.zero_le n)
      have h0eq : recoveryArrival vL 0 (sampleRestart rate t ω) =
          max ((sampleRestart rate t ω) (.inl vL) 0) 0 := by
        rw [recoveryArrival_def, streamArrival_def, ite_eq_left one_pos, streamPartialSum_succ,
          streamPartialSum_zero, zero_add, div_one]
      have hgt : 1 < max ((sampleRestart rate t ω) (.inl vL) 0) 0 := h2
      linarith [hτ.2]
    have hp_hold : (canonicalHarrisEnv rate ω).HasOpenPath G_tube rate t vL
        ((b + 1 : ℕ) : ℝ) vL := by
      have hiff := hasOpenPath_sampleRestart_iff (G := G_tube) hr ht0 (a := 0)
        (b := ((b + 1 : ℕ) : ℝ) - t) le_rfl hlim hno_rec hno_arr (u := vL) (v := vL)
      have hr : (canonicalHarrisEnv rate (sampleRestart rate t ω)).HasOpenPath G_tube rate 0 vL
          (((b + 1 : ℕ) : ℝ) - t) vL := .residence hrem_nn hfree_r
      simpa only [add_zero, add_sub_cancel] using hiff.mp hr
    exact ⟨o, rfl, hp1.trans hp_hold⟩)
  rw [hB_hold_prob] at hsum_ge
  have hsum_ge2 : q₀ ^ m * Real.exp (-1) ≤
      ∑ b ∈ Finset.range L_T, (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b) :=
    (mul_le_mul_of_nonneg_right (hqTube_ge m hm_pos) (Real.exp_nonneg _)).trans hsum_ge
  have hLT_ne : (Finset.range L_T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.range L_T)
    (fun b ↦ (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b)) hLT_ne
  let T : ℕ := b₀ + 1
  let p_slab : ℝ := q₀ ^ m * Real.exp (-1) / (L_T : ℝ)
  have hp_pos : 0 < p_slab := by positivity
  have hp_le_T : p_slab ≤ (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b₀) := by
    have hsum_le : ∑ b ∈ Finset.range L_T,
        (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b) ≤
        (L_T : ℝ) * (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b₀) := by
      calc
        ∑ b ∈ Finset.range L_T,
            (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b)
            ≤ ∑ _b ∈ Finset.range L_T,
                (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b₀) :=
              Finset.sum_le_sum fun b hb ↦ hmax b hb
        _ = (L_T : ℝ) * (contactGraphicalMeasure (RegularTreeBranch k)).real (Target b₀) := by
              simp
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨R₀, L, T, p_slab, hL_gt, Nat.succ_pos b₀, hp_pos, ?_, ?_⟩
  · have hpow_split : (k : ℝ) ^ (L - (R₀ + 1)) * (k : ℝ) ^ (R₀ + 1) = (k : ℝ) ^ L := by
      rw [← pow_add, Nat.sub_add_cancel hL_gt.le]
    have hexp_sq : Real.exp (-1) ^ 2 * Real.exp 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have hmul : (k : ℝ) ^ (L - (R₀ + 1)) * p_slab ^ 2 * (C * (m : ℝ) ^ 2) = 2 * α ^ m := by
      have hLT_eq : (L_T : ℝ) = (m : ℝ) * (R₀ : ℝ) := by push_cast [L_T]; rfl
      have hαm : α ^ m = (k : ℝ) ^ L * (q₀ ^ m) ^ 2 := by
        simp only [α, mul_pow, ← pow_mul, L, mul_comm n₀ m, mul_comm 2 m]
      have hRne : (R₀ : ℝ) ≠ 0 := by positivity
      have hmne : (m : ℝ) ≠ 0 := by positivity
      calc
        (k : ℝ) ^ (L - (R₀ + 1)) * p_slab ^ 2 * (C * (m : ℝ) ^ 2)
            = 2 * ((k : ℝ) ^ (L - (R₀ + 1)) * (k : ℝ) ^ (R₀ + 1)) * (q₀ ^ m) ^ 2 *
                (Real.exp (-1) ^ 2 * Real.exp 2) *
                (((R₀ : ℝ) ^ 2 * (m : ℝ) ^ 2) / (L_T : ℝ) ^ 2) := by
              simp only [p_slab, C, div_pow, mul_pow]
              ring
        _ = 2 * (k : ℝ) ^ L * (q₀ ^ m) ^ 2 * 1 * 1 := by
              rw [hpow_split, hexp_sq, hLT_eq, mul_pow]
              field_simp
        _ = 2 * α ^ m := by rw [hαm]; ring
    have hCm2_pos : 0 < C * (m : ℝ) ^ 2 := by positivity
    nlinarith [hmul, hα_dom]
  · intro u v hdist
    have hdist_vL : (regularTreeBranchGraph k).dist o vL = L := by
      rw [dist_base_regularTreeBranchGraph_eq_depth, depth_treeRayVertex]
    rw [tube_slab_prob_eq_of_dist_eq hk1 rate R₀ (T : ℝ) (hdist.trans hdist_vL.symm)]
    exact hp_le_T

end TreeHitAndSlab

end ProbabilityTheory
