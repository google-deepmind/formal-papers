module

public import PaperLib.Dynamics.SymbolicDynamics.LabeledGraph

/-!
# Communicating Components, Condensation, and Ray Tail Stabilization

This module develops positive-length reachability, recurrent and transient vertices, strongly
connected labeled directed multigraphs, density of periodic points in strongly connected edge
shifts, communicating component decompositions, the condensation partial order, terminal and source
components, hereditary invariance of terminal components, tail component stabilization of rays,
and component realization of irreducible presented sofic shifts under standard Lean axioms,
following D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*,
Cambridge University Press, 1995, §§3.3 and 4.4.

## Main declarations

* `SymbolicDynamics.FullShift.LabeledGraph.HasPosPath`, `LabeledGraph.IsRecurrent`,
  `LabeledGraph.IsTransient`, `LabeledGraph.IsStronglyConnected`,
  `LabeledGraph.IsEssential.isIrreducible_edgeShift_iff_isStronglyConnected`,
  `LabeledGraph.IsStronglyConnected.dense_periodicPts_edgeShift`,
  `LabeledGraph.IsStronglyConnected.isIrreducible_presentedShift`.
* `LabeledGraph.recurrentSetoid`, `LabeledGraph.Component`, `LabeledGraph.Component.carrier`,
  `LabeledGraph.componentSubgraph`, `LabeledGraph.componentInclusion`,
  `LabeledGraph.componentSubgraph_isStronglyConnected`, `LabeledGraph.componentShift`,
  `LabeledGraph.componentShiftEquiv`, `LabeledGraph.exists_mem_componentShift_eq_of_le`.
* `LabeledGraph.ConnectsTo`, `LabeledGraph.IsTerminalComponent`, `LabeledGraph.IsSourceComponent`,
  `LabeledGraph.HasNoSinks.exists_isTerminalComponent_reachable`,
  `LabeledGraph.IsTerminalComponent.isHereditarySet_carrier`,
  `LabeledGraph.existsUnique_leftTail_component`, `LabeledGraph.existsUnique_rightTail_component`,
  `LabeledGraph.exists_component_presentedShift_eq_of_isIrreducible`.

## References

* Klaus Thomsen, *On the future cover of a sofic shift*, arXiv:2512.01368 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Function Set
universe u v w

namespace SymbolicDynamics.FullShift

private theorem exists_min_nat_image {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℕ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  obtain ⟨x, hx, hfx⟩ :=
    (Set.mem_image _ _ _).mp (WellFounded.min_mem Nat.lt_wfRel.wf (f '' S) (hS.image f))
  exact ⟨x, hx, fun y hy ↦
    not_lt.mp fun hlt ↦ WellFounded.not_lt_min Nat.lt_wfRel.wf (f '' S) ⟨y, hy, rfl⟩ (hfx ▸ hlt)⟩

private theorem restrictShift_one_iterate {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ)
    (k : ℕ) (x : X) : (X.restrictShift 1)^[k] x = X.restrictShift (k : ℤ) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Subshift.restrictShift_add]
    exact congrArg (fun m : ℤ ↦ X.restrictShift m x) (by omega)

private theorem eq_getElem_of_ofFn_eq {α : Type*} {n : ℕ} {f : ℤ → α} {w : List α}
    (h : List.ofFn (fun i : Fin n ↦ f (i.val : ℤ)) = w) (k : ℕ) (hk : k < w.length) :
    f (k : ℤ) = w[k] := by
  have hkn : k < n := (by have := congrArg List.length h; simp at this; omega)
  simpa [hk, hkn] using congrArg (fun l : List α ↦ l[k]?) h

private def walkCast {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : G.Walk m :=
  ⟨fun i ↦ w.edges ⟨i.val, h ▸ i.isLt⟩, fun i hi ↦ w.adj i (h ▸ hi)⟩

private theorem walkCast_label {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : (walkCast h w).label = w.label := by
  subst h; ext; simp [walkCast, LabeledGraph.Walk.label_def]

namespace LabeledGraph

section ReachabilityAndRecurrence
variable {V : Type u} {E : Type v} {A : Type w}

/-- Positive-length reachability `u →⁺ v` via an anchored walk of length `n > 0` in `G`. -/
def HasPosPath (G : LabeledGraph V E A) (u v : V) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nonempty (G.AnchoredWalk u v n)

theorem hasPosPath_def (G : LabeledGraph V E A) (u v : V) :
    G.HasPosPath u v = (∃ n : ℕ, 0 < n ∧ Nonempty (G.AnchoredWalk u v n)) := by rfl

@[grind =] theorem hasPosPath_iff {G : LabeledGraph V E A} {u v : V} :
    G.HasPosPath u v ↔ ∃ n : ℕ, 0 < n ∧ Nonempty (G.AnchoredWalk u v n) := by rfl

/-- Every directed edge `e` witnesses positive-length reachability `G.src e →⁺ G.tgt e`. -/
theorem HasPosPath.of_edge {G : LabeledGraph V E A} (e : E) :
    G.HasPosPath (G.src e) (G.tgt e) :=
  ⟨1, Nat.one_pos, ⟨AnchoredWalk.single G e⟩⟩

/-- Positive-length reachability is transitive via anchored-walk concatenation. -/
theorem HasPosPath.trans {G : LabeledGraph V E A} {u v z : V} (h₁ : G.HasPosPath u v)
    (h₂ : G.HasPosPath v z) : G.HasPosPath u z := by
  obtain ⟨m, hm, ⟨p⟩⟩ := h₁; obtain ⟨n, hn, ⟨q⟩⟩ := h₂
  exact ⟨m + n, by omega, ⟨p.append q⟩⟩

private def Walk.toAnchored {G : LabeledGraph V E A} {n : ℕ} (w : G.Walk n) (hn : 0 < n) :
    G.AnchoredWalk (w.src hn) (w.tgt hn) n :=
  ⟨w, fun _ ↦ rfl, fun _ ↦ rfl, fun h0 ↦ absurd h0 (Nat.ne_of_gt hn)⟩

/-- Every positive-length walk witnesses `G.HasPosPath (w.src hn) (w.tgt hn)`. -/
theorem Walk.hasPosPath {G : LabeledGraph V E A} {n : ℕ} (w : G.Walk n) (hn : 0 < n) :
    G.HasPosPath (w.src hn) (w.tgt hn) :=
  ⟨n, hn, ⟨Walk.toAnchored w hn⟩⟩

private def AnchoredWalk.takePos {G : LabeledGraph V E A} {u v : V} {n : ℕ}
    (p : G.AnchoredWalk u v n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    G.AnchoredWalk u (G.src (p.toWalk.edges ⟨k, hkn⟩)) k where
  toWalk := p.toWalk.take k (Nat.le_of_lt hkn)
  src_eq _ := by simpa [Walk.src_apply, Walk.take_def] using p.src_eq (Nat.lt_trans hk0 hkn)
  tgt_eq _ := by
    simp only [Walk.tgt_apply, Walk.take_def]
    simpa [show k - 1 + 1 = k by omega] using p.toWalk.adj (k - 1) (by omega)
  eq_of_zero h0 := absurd h0 (Nat.ne_of_gt hk0)

private def AnchoredWalk.dropPos {G : LabeledGraph V E A} {u v : V} {n : ℕ}
    (p : G.AnchoredWalk u v n) {k : ℕ} (hkn : k < n) :
    G.AnchoredWalk (G.src (p.toWalk.edges ⟨k, hkn⟩)) v (n - k) where
  toWalk := p.toWalk.drop k (Nat.le_of_lt hkn)
  src_eq _ := by simp [Walk.src_apply, Walk.drop_def]
  tgt_eq _ := by
    have ht := p.tgt_eq (Nat.lt_of_le_of_lt (Nat.zero_le k) hkn); rw [Walk.tgt_apply] at ht
    simpa [Walk.tgt_apply, Walk.drop_def, show k + (n - k - 1) = n - 1 by omega] using ht
  eq_of_zero _ := by omega

/-- A vertex `v` is **recurrent** if there is a positive-length closed walk from `v` to `v`. -/
def IsRecurrent (G : LabeledGraph V E A) (v : V) : Prop := G.HasPosPath v v

theorem isRecurrent_def (G : LabeledGraph V E A) (v : V) :
    G.IsRecurrent v = G.HasPosPath v v := by rfl

@[grind =] theorem isRecurrent_iff {G : LabeledGraph V E A} {v : V} :
    G.IsRecurrent v ↔ G.HasPosPath v v := by rfl

/-- A vertex `v` is **transient** if it admits no positive-length closed walk to itself. -/
def IsTransient (G : LabeledGraph V E A) (v : V) : Prop := ¬ G.IsRecurrent v

theorem isTransient_def (G : LabeledGraph V E A) (v : V) :
    G.IsTransient v = ¬ G.IsRecurrent v := by rfl

@[simp, grind =] theorem isTransient_iff {G : LabeledGraph V E A} {v : V} :
    G.IsTransient v ↔ ¬ G.IsRecurrent v := by rfl

/-- A labeled graph is **strongly connected** if `V` is nonempty and `u →⁺ v` for all `u, v`. -/
def IsStronglyConnected (G : LabeledGraph V E A) : Prop :=
  Nonempty V ∧ ∀ u v : V, G.HasPosPath u v

theorem isStronglyConnected_def (G : LabeledGraph V E A) :
    G.IsStronglyConnected = (Nonempty V ∧ ∀ u v : V, G.HasPosPath u v) := by rfl

@[grind =] theorem isStronglyConnected_iff {G : LabeledGraph V E A} :
    G.IsStronglyConnected ↔ Nonempty V ∧ ∀ u v : V, G.HasPosPath u v := by rfl

/-- Every vertex of a strongly connected graph is recurrent. -/
theorem IsStronglyConnected.isRecurrent {G : LabeledGraph V E A} (hG : G.IsStronglyConnected)
    (v : V) : G.IsRecurrent v := hG.2 v v

/-- Every strongly connected labeled graph is essential (has neither sinks nor sources). -/
theorem IsStronglyConnected.isEssential {G : LabeledGraph V E A} (hG : G.IsStronglyConnected) :
    G.IsEssential := by
  rw [isEssential_iff, hasNoSinks_iff, hasNoSources_iff]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;> obtain ⟨n, hn, ⟨p⟩⟩ := hG.2 v v
  · exact ⟨p.toWalk.edges ⟨0, hn⟩, (Walk.src_apply _ hn).symm.trans (p.src_eq hn)⟩
  · exact ⟨p.toWalk.edges ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
      (Walk.tgt_apply _ hn).symm.trans (p.tgt_eq hn)⟩
end ReachabilityAndRecurrence

section StronglyConnectedShifts
variable {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E] [DiscreteTopology E]

private theorem hasPosPath_of_edgeShift {G : LabeledGraph V E A} {x : ℤ → E} (hx : x ∈ G.edgeShift)
    {a b : ℤ} (hab : a < b) : G.HasPosPath (G.src (x a)) (G.src (x b)) := by
  let n : ℕ := (b - a).toNat; have hn : 0 < n := by omega
  let w := Walk.ofEdgeShift hx a n
  have htgt : w.tgt hn = G.src (x b) := by
    simp only [w, Walk.tgt_apply, Walk.edges_ofEdgeShift]
    rw [show a + ((n - 1 : ℕ) : ℤ) = b - 1 by omega]
    simpa [show b - 1 + 1 = b by omega] using mem_edgeShift_iff.mp hx (b - 1)
  exact (by simp [w] : w.src hn = G.src (x a)) ▸ htgt ▸ w.hasPosPath hn

/-- For essential `G` with discrete edges, `G.edgeShift.IsIrreducible ↔ G.IsStronglyConnected`. -/
theorem IsEssential.isIrreducible_edgeShift_iff_isStronglyConnected {G : LabeledGraph V E A}
    (hG : G.IsEssential) : G.edgeShift.IsIrreducible ↔ G.IsStronglyConnected := by
  rw [Subshift.isIrreducible_iff, isStronglyConnected_iff]
  refine ⟨fun ⟨⟨x₀, _⟩, hbr⟩ ↦ ⟨⟨G.src (x₀ 0)⟩, fun u₀ v₀ ↦ ?_⟩, fun ⟨⟨v₀⟩, hsc⟩ ↦ ?_⟩
  · obtain ⟨e₁, he₁⟩ := hasNoSinks_iff.mp hG.hasNoSinks u₀
    obtain ⟨e₂, he₂⟩ := hasNoSources_iff.mp hG.hasNoSources v₀
    obtain ⟨z₁, hz₁, hz₁0⟩ := hG.exists_mem_edgeShift_extending_walk (Walk.single G e₁) Nat.one_pos
    obtain ⟨z₂, hz₂, hz₂0⟩ := hG.exists_mem_edgeShift_extending_walk (Walk.single G e₂) Nat.one_pos
    obtain ⟨w, hw_mem⟩ := hbr [e₁] (mem_biLanguage_iff.mpr ⟨z₁, hz₁, by simpa using hz₁0 0⟩) [e₂]
      (mem_biLanguage_iff.mpr ⟨z₂, hz₂, by simpa using hz₂0 0⟩)
    obtain ⟨z, hz, hzw⟩ := mem_biLanguage_iff.mp hw_mem
    have h0 : z 0 = e₁ := by simpa using eq_getElem_of_ofFn_eq hzw 0 (by simp)
    have hlast : z ((w.length + 1 : ℕ) : ℤ) = e₂ := by
      have h := eq_getElem_of_ofFn_eq hzw (w.length + 1) (by simp)
      rw [List.getElem_append_right (by simp)] at h; simpa using h
    let P := Walk.ofEdgeShift hz 0 (w.length + 2)
    have hPtgt : P.tgt (by omega) = v₀ := by
      simp only [P, Walk.tgt_apply, Walk.edges_ofEdgeShift, zero_add]
      rw [show (w.length + 2 - 1 : ℕ) = w.length + 1 by omega, hlast, he₂]
    exact (by simp [P, h0, he₁] : P.src (by omega) = u₀) ▸ hPtgt ▸ P.hasPosPath (by omega)
  · obtain ⟨e₀, _⟩ := hasNoSinks_iff.mp hG.hasNoSinks v₀
    obtain ⟨z₀, hz₀, _⟩ := hG.exists_mem_edgeShift_extending_walk (Walk.single G e₀) Nat.one_pos
    refine ⟨⟨z₀, hz₀⟩, fun u hu v hv ↦ ?_⟩
    rcases eq_or_ne u [] with rfl | hu_ne; · exact ⟨[], by simpa using hv⟩
    rcases eq_or_ne v [] with rfl | hv_ne; · exact ⟨[], by simpa using hu⟩
    obtain ⟨x₁, hx₁, hxu⟩ := mem_biLanguage_iff.mp hu
    obtain ⟨x₂, hx₂, hxv⟩ := mem_biLanguage_iff.mp hv
    let w₁ := Walk.ofEdgeShift hx₁ 0 u.length; let w₂ := Walk.ofEdgeShift hx₂ 0 v.length
    obtain ⟨m, hm, ⟨p⟩⟩ := hsc (w₁.tgt (List.length_pos_iff.mpr hu_ne))
      (w₂.src (List.length_pos_iff.mpr hv_ne))
    let W := ((Walk.toAnchored w₁ (List.length_pos_iff.mpr hu_ne)).append
      (p.append (Walk.toAnchored w₂ (List.length_pos_iff.mpr hv_ne)))).toWalk
    obtain ⟨z, hz, hzW⟩ := hG.exists_mem_edgeShift_extending_walk W (by omega)
    refine ⟨List.ofFn p.toWalk.edges, mem_biLanguage_iff.mpr
      ⟨z, hz, List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_⟩⟩
    have hidx : idx < u.length + (m + v.length) := by simp at h₁; omega
    simp only [List.getElem_ofFn]; rw [hzW ⟨idx, hidx⟩]
    by_cases hiu : idx < u.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hiu]),
        ← eq_getElem_of_ofFn_eq hxu idx hiu]
      simp [W, Walk.toAnchored, AnchoredWalk.append_def, Walk.append_def, w₁, hiu]
    · by_cases him : idx < u.length + m
      · rw [List.getElem_append_left (by simp [him]),
          List.getElem_append_right (by simpa using not_lt.mp hiu)]
        simp [W, Walk.toAnchored, AnchoredWalk.append_def, Walk.append_def, hiu,
          show idx - u.length < m by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_ofFn]
        rw [← eq_getElem_of_ofFn_eq hxv (idx - (u.length + m)) (by omega)]
        simp [W, Walk.toAnchored, AnchoredWalk.append_def, Walk.append_def, w₂, hiu,
          show ¬ idx - u.length < m by omega,
          show idx - u.length - m = idx - (u.length + m) by omega]

/-- In a strongly connected labeled graph, shift-periodic points are dense in `G.edgeShift`. -/
theorem IsStronglyConnected.dense_periodicPts_edgeShift {G : LabeledGraph V E A}
    (hG : G.IsStronglyConnected) :
    Dense {x : G.edgeShift | ∃ p > 0, (G.edgeShift.restrictShift 1)^[p] x = x} := by
  rw [dense_iff_inter_open]; rintro O hO ⟨z, hzO⟩; obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨I, s, hs, hpi⟩ := isOpen_pi_iff.mp hW z.val hzO
  let L : ℕ := I.sup Int.natAbs; let m : ℕ := 2 * L + 1; have hm : 0 < m := by omega
  let w₁ := Walk.ofEdgeShift z.property (-(L : ℤ)) m; obtain ⟨k, hk, ⟨q⟩⟩ :=
      hG.2 (w₁.tgt hm) (w₁.src hm)
  let p : ℕ := m + k; have hp : 0 < p := by omega
  let C := w₁.append q.toWalk fun _ _ ↦ (q.src_eq hk).symm
  let idx : ℤ → Fin p := fun n ↦ ⟨((n + (L : ℤ)) % (p : ℤ)).toNat, by
    have h0 := Int.emod_nonneg (n + (L : ℤ)) (by omega : (p : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (n + (L : ℤ)) (by omega : (0 : ℤ) < p); omega⟩
  let x₀ : ℤ → E := fun n ↦ C.edges (idx n)
  have hx₀ : x₀ ∈ G.edgeShift := mem_edgeShift_iff.mpr fun n ↦ by
    have h0 := Int.emod_nonneg (n + (L : ℤ)) (by omega : (p : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (n + (L : ℤ)) (by omega : (0 : ℤ) < p)
    have hone : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    by_cases hlt : (idx n).val + 1 < p
    · have hlt_z : (n + (L : ℤ)) % (p : ℤ) + 1 < (p : ℤ) := by dsimp [idx] at hlt; omega
      have hnext : idx (n + 1) = ⟨(idx n).val + 1, hlt⟩ := by
        ext; dsimp [idx]
        rw [show n + 1 + (L : ℤ) = (n + (L : ℤ)) + 1 by omega, Int.add_emod, hone,
          Int.emod_eq_of_lt (by omega) hlt_z]; omega
      simpa [x₀, hnext] using C.adj (idx n).val hlt
    · have hlast : (idx n).val = p - 1 := by have := (idx n).isLt; omega
      have hnext : idx (n + 1) = ⟨0, hp⟩ := by
        ext; dsimp [idx]
        have hrem : (n + (L : ℤ)) % (p : ℤ) = (p : ℤ) - 1 := by dsimp [idx] at hlast; omega
        rw [show n + 1 + (L : ℤ) = (n + (L : ℤ)) + 1 by omega, Int.add_emod, hrem, hone,
          show (p : ℤ) - 1 + 1 = (p : ℤ) by omega, Int.emod_self]; simp
      have hC_loop : C.tgt hp = C.src hp := by
        simp only [C, p, Walk.tgt_apply, Walk.src_apply, Walk.append_def, hm,
          show ¬ m + k - 1 < m by omega, ↓reduceDIte]
        rw [(Fin.ext (by dsimp; omega) :
            (⟨m + k - 1 - m, by omega⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩),
          ← Walk.tgt_apply _ hk, q.tgt_eq hk, Walk.src_apply]
      simpa [x₀, (Fin.ext hlast : idx n = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩), hnext,
        Walk.tgt_apply, Walk.src_apply] using hC_loop
  refine ⟨⟨x₀, hx₀⟩, hpi fun i hi ↦ by
      have habs : i.natAbs ≤ L := Finset.le_sup (f := Int.natAbs) hi
      have hmod : (i + (L : ℤ)) % (p : ℤ) = i + (L : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by dsimp [p, m]; omega)
      have hlt_m : (i + (L : ℤ)).toNat < m := by dsimp [m]; omega
      have hx_eq : x₀ i = z.val i := by
        dsimp only [x₀]; rw [Walk.append_def]
        simp only [idx, hmod, hlt_m, ↓reduceDIte, w₁, Walk.edges_ofEdgeShift]
        exact congrArg z.val (by omega)
      change x₀ i ∈ s i; rw [hx_eq]; exact (hs i hi).2, p, hp, by
      ext n; rw [restrictShift_one_iterate, Subshift.coe_restrictShift, shift_apply]
      dsimp only [x₀]; congr 1; ext; dsimp [idx]
      rw [show (p : ℤ) + n + (L : ℤ) = (n + (L : ℤ)) + 1 * (p : ℤ) by ring,
        Int.add_mul_emod_self_right]⟩

/-- Every strongly connected finite graph over a T2 alphabet presents an irreducible shift. -/
theorem IsStronglyConnected.isIrreducible_presentedShift [Finite E] [TopologicalSpace A]
    [T2Space A] {G : LabeledGraph V E A} (hG : G.IsStronglyConnected) :
    G.presentedShift.IsIrreducible := by
  obtain ⟨v₀⟩ := hG.1; obtain ⟨e₀, _⟩ := hasNoSinks_iff.mp hG.isEssential.hasNoSinks v₀
  obtain ⟨x₀, hx₀, _⟩ :=
    hG.isEssential.exists_mem_edgeShift_extending_walk (Walk.single G e₀) Nat.one_pos
  refine Subshift.isIrreducible_iff.mpr
    ⟨⟨_, mem_presentedShift_iff.mpr ⟨x₀, hx₀, rfl⟩⟩, fun u hu v hv ↦ ?_⟩
  rcases eq_or_ne u [] with rfl | hu_ne; · exact ⟨[], by simpa using hv⟩
  rcases eq_or_ne v [] with rfl | hv_ne; · exact ⟨[], by simpa using hu⟩
  obtain ⟨w₁, hw₁⟩ := (hG.isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hu_ne).mp hu
  obtain ⟨w₂, hw₂⟩ := (hG.isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hv_ne).mp hv
  obtain ⟨m, hm, ⟨p⟩⟩ := hG.2 (w₁.tgt (List.length_pos_iff.mpr hu_ne))
    (w₂.src (List.length_pos_iff.mpr hv_ne))
  let W := (Walk.toAnchored w₁ (List.length_pos_iff.mpr hu_ne)).append
    (p.append (Walk.toAnchored w₂ (List.length_pos_iff.mpr hv_ne)))
  have hlbl : W.toWalk.label = u ++ p.toWalk.label ++ v := by
    simp [W, Walk.toAnchored, AnchoredWalk.label_append, hw₁, hw₂, List.append_assoc]
  exact ⟨p.toWalk.label,
    (hG.isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil (by simp [hu_ne])).mpr
      ⟨walkCast (by simp) W.toWalk, (walkCast_label _ _).trans hlbl⟩⟩
end StronglyConnectedShifts

section ComponentsAndCondensation
variable {V : Type u} {E : Type v} {A : Type w}

/-- Mutual positive-length reachability equivalence relation on recurrent vertices of `G`. -/
def recurrentSetoid (G : LabeledGraph V E A) : Setoid {v : V // G.IsRecurrent v} where
  r u w := G.HasPosPath u.val w.val ∧ G.HasPosPath w.val u.val
  iseqv := ⟨fun u ↦ ⟨u.property, u.property⟩, fun h ↦ ⟨h.2, h.1⟩, fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1,
      h₂.2.trans h₁.2⟩⟩

theorem recurrentSetoid_def (G : LabeledGraph V E A) (u w : {v : V // G.IsRecurrent v}) :
    G.recurrentSetoid.r u w = (G.HasPosPath u.val w.val ∧ G.HasPosPath w.val u.val) := by rfl

@[simp, grind =] theorem recurrentSetoid_rel_iff {G : LabeledGraph V E A}
    {u w : {v : V // G.IsRecurrent v}} :
    G.recurrentSetoid.r u w ↔ G.HasPosPath u.val w.val ∧ G.HasPosPath w.val u.val := by rfl

/-- Type of **communicating components** (irreducible components) of `G`. -/
def Component (G : LabeledGraph V E A) : Type u := Quotient G.recurrentSetoid

theorem component_def (G : LabeledGraph V E A) :
    G.Component = Quotient G.recurrentSetoid := by rfl

/-- Over a finite vertex set, `G.Component` is finite. -/
instance instFiniteComponent [Finite V] (G : LabeledGraph V E A) : Finite G.Component := by
  delta Component; infer_instance

/-- Communicating component of a recurrent vertex `v` in `G`. -/
def Component.mk {G : LabeledGraph V E A} (v : V) (hv : G.IsRecurrent v) : G.Component :=
  Quotient.mk G.recurrentSetoid ⟨v, hv⟩

@[simp, grind =] theorem Component.mk_eq_mk_iff {G : LabeledGraph V E A} {u v : V}
    {hu : G.IsRecurrent u} {hv : G.IsRecurrent v} :
    Component.mk u hu = Component.mk v hv ↔ G.HasPosPath u v ∧ G.HasPosPath v u := by
  delta Component Component.mk; exact Quotient.eq

/-- Underlying nonempty vertex carrier `|C| ⊆ V` of a communicating component `C : G.Component`.
-/
def Component.carrier {G : LabeledGraph V E A} (C : G.Component) : Set V :=
  {v : V | ∃ hv : G.IsRecurrent v, Component.mk v hv = C}

theorem Component.carrier_def {G : LabeledGraph V E A} (C : G.Component) :
    C.carrier = {v : V | ∃ hv : G.IsRecurrent v, Component.mk v hv = C} := by rfl

@[simp, grind =] theorem Component.mem_carrier_iff {G : LabeledGraph V E A} {C : G.Component}
    {v : V} : v ∈ C.carrier ↔ ∃ hv : G.IsRecurrent v, Component.mk v hv = C := by rfl

/-- Every communicating component has a nonempty vertex carrier. -/
theorem Component.carrier_nonempty {G : LabeledGraph V E A} (C : G.Component) :
    C.carrier.Nonempty := by
  delta Component at C; exact Quotient.inductionOn C fun u ↦ ⟨u.val, u.property, rfl⟩

/-- Every vertex in a component carrier is recurrent. -/
theorem Component.isRecurrent_of_mem {G : LabeledGraph V E A} {C : G.Component} {v : V}
    (hv : v ∈ C.carrier) : G.IsRecurrent v := hv.choose

/-- Any two vertices in the same component carrier are connected by a positive-length walk. -/
theorem Component.hasPosPath_of_mem {G : LabeledGraph V E A} {C : G.Component} {u v : V}
    (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) : G.HasPosPath u v := by
  obtain ⟨_, rfl⟩ := hu; obtain ⟨_, heq⟩ := hv; exact (Component.mk_eq_mk_iff.mp heq.symm).1

/-- Any vertex mutually positively reachable with `u ∈ C.carrier` belongs to `C.carrier`. -/
theorem Component.mem_carrier_of_mutual {G : LabeledGraph V E A} {C : G.Component} {u v : V}
    (hu : u ∈ C.carrier) (huv : G.HasPosPath u v) (hvu : G.HasPosPath v u) : v ∈ C.carrier := by
  obtain ⟨_, rfl⟩ := hu
  exact ⟨isRecurrent_iff.mpr (hvu.trans huv), Component.mk_eq_mk_iff.mpr ⟨hvu, huv⟩⟩

/-- Component carriers are pairwise disjoint: sharing a vertex forces component equality. -/
theorem Component.eq_of_mem_carrier {G : LabeledGraph V E A} {C₁ C₂ : G.Component} {v : V}
    (h₁ : v ∈ C₁.carrier) (h₂ : v ∈ C₂.carrier) : C₁ = C₂ := by
  obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, rfl⟩ := h₂; rfl

/-- Induced **component subgraph** `G|_C` on the carrier of `C : G.Component`. -/
def componentSubgraph (G : LabeledGraph V E A) (C : G.Component) :
    LabeledGraph C.carrier {e : E // G.src e ∈ C.carrier ∧ G.tgt e ∈ C.carrier} A :=
  G.hereditarySubgraph C.carrier

theorem componentSubgraph_def (G : LabeledGraph V E A) (C : G.Component) :
    G.componentSubgraph C = G.hereditarySubgraph C.carrier := by rfl

@[simp, grind =] theorem coe_componentSubgraph_src (G : LabeledGraph V E A) (C : G.Component)
    (e : {e : E // G.src e ∈ C.carrier ∧ G.tgt e ∈ C.carrier}) :
    ((G.componentSubgraph C).src e).val = G.src e.val := by
  rw [componentSubgraph_def, coe_hereditarySubgraph_src]

@[simp, grind =] theorem coe_componentSubgraph_tgt (G : LabeledGraph V E A) (C : G.Component)
    (e : {e : E // G.src e ∈ C.carrier ∧ G.tgt e ∈ C.carrier}) :
    ((G.componentSubgraph C).tgt e).val = G.tgt e.val := by
  rw [componentSubgraph_def, coe_hereditarySubgraph_tgt]

@[simp, grind =] theorem componentSubgraph_label (G : LabeledGraph V E A) (C : G.Component)
    (e : {e : E // G.src e ∈ C.carrier ∧ G.tgt e ∈ C.carrier}) :
    (G.componentSubgraph C).label e = G.label e.val := by
  rw [componentSubgraph_def, hereditarySubgraph_label]

/-- Canonical labeled-graph inclusion homomorphism `(G.componentSubgraph C) → G`. -/
def componentInclusion (G : LabeledGraph V E A) (C : G.Component) :
    LabeledGraphHom (G.componentSubgraph C) G :=
  ⟨Subtype.val, Subtype.val, fun e ↦ (coe_componentSubgraph_src G C e).symm,
    fun e ↦ (coe_componentSubgraph_tgt G C e).symm, fun e ↦ (componentSubgraph_label G C e).symm⟩

theorem componentInclusion_def (G : LabeledGraph V E A) (C : G.Component) :
    (G.componentInclusion C).vertMap = Subtype.val ∧
      (G.componentInclusion C).edgeMap = Subtype.val := by exact ⟨rfl, rfl⟩

@[simp] theorem componentInclusion_vertMap (G : LabeledGraph V E A) (C : G.Component)
    (u : C.carrier) : (G.componentInclusion C).vertMap u = u.val := by rfl

@[simp] theorem componentInclusion_edgeMap (G : LabeledGraph V E A) (C : G.Component)
    (e : {e : E // G.src e ∈ C.carrier ∧ G.tgt e ∈ C.carrier}) :
    (G.componentInclusion C).edgeMap e = e.val := by rfl

private theorem anchoredWalk_edges_mem_carrier {G : LabeledGraph V E A} {C : G.Component}
    {u v : V} {n : ℕ} (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) (hn : 0 < n)
    (p : G.AnchoredWalk u v n) (i : Fin n) :
    G.src (p.toWalk.edges i) ∈ C.carrier ∧ G.tgt (p.toWalk.edges i) ∈ C.carrier := by
  have hvu := Component.hasPosPath_of_mem hv hu
  have hux : G.HasPosPath u (G.src (p.toWalk.edges i)) := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [(Fin.ext hi0 : i = ⟨0, hn⟩), ← Walk.src_apply, p.src_eq hn]
      exact isRecurrent_iff.mp (Component.isRecurrent_of_mem hu)
    · exact ⟨i.val, hipos, ⟨p.takePos hipos i.isLt⟩⟩
  have hyv : G.HasPosPath (G.tgt (p.toWalk.edges i)) v := by
    by_cases hilt : i.val + 1 < n
    · rw [p.toWalk.adj i.val hilt]; exact ⟨n - (i.val + 1), by omega, ⟨p.dropPos hilt⟩⟩
    · rw [(Fin.ext (by omega : i.val = n - 1) : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩),
        ← Walk.tgt_apply _ hn, p.tgt_eq hn]
      exact Component.hasPosPath_of_mem hv hv
  have hxy := HasPosPath.of_edge (G := G) (p.toWalk.edges i)
  exact ⟨Component.mem_carrier_of_mutual hu hux (hxy.trans (hyv.trans hvu)),
    Component.mem_carrier_of_mutual hu (hux.trans hxy) (hyv.trans hvu)⟩

/-- Every component subgraph `G.componentSubgraph C` is strongly connected. -/
theorem componentSubgraph_isStronglyConnected (G : LabeledGraph V E A) (C : G.Component) :
    (G.componentSubgraph C).IsStronglyConnected := by
  refine ⟨C.carrier_nonempty.to_subtype, fun u v ↦ ?_⟩
  obtain ⟨n, hn, ⟨p⟩⟩ := Component.hasPosPath_of_mem u.property v.property
  refine ⟨n, hn, ⟨⟨⟨fun i ↦ ⟨p.toWalk.edges i, anchoredWalk_edges_mem_carrier u.property
      v.property hn p i⟩,
    fun i hi ↦ Subtype.ext <| by simp [p.toWalk.adj i hi]⟩,
    fun _ ↦ Subtype.ext <| by simpa [Walk.src_apply] using p.src_eq hn,
    fun _ ↦ Subtype.ext <| by simpa [Walk.tgt_apply] using p.tgt_eq hn,
    fun h0 ↦ absurd h0 (Nat.ne_of_gt hn)⟩⟩⟩

/-- Every component subgraph `G.componentSubgraph C` is essential. -/
theorem componentSubgraph_isEssential (G : LabeledGraph V E A) (C : G.Component) :
    (G.componentSubgraph C).IsEssential :=
  (G.componentSubgraph_isStronglyConnected C).isEssential

/-- Component subgraphs inherit right-resolving determinism from `G`. -/
theorem IsRightResolving.componentSubgraph {G : LabeledGraph V E A} (hG : G.IsRightResolving)
    (C : G.Component) : (G.componentSubgraph C).IsRightResolving :=
  hG.hereditarySubgraph C.carrier

section ComponentShift
variable [TopologicalSpace E] [DiscreteTopology E]

/-- Two-sided **component edge subshift** of `G.edgeShift` supported on `C.carrier`. -/
def componentShift (G : LabeledGraph V E A) (C : G.Component) : Subshift E ℤ where
  carrier := {x : ℤ → E | x ∈ G.edgeShift ∧ ∀ n : ℤ, G.src (x n) ∈ C.carrier}
  isClosed := by
    have hcl : IsClosed ((G.edgeShift : Set (ℤ → E)) ∩
        ⋂ n : ℤ, (fun x : ℤ → E ↦ x n) ⁻¹' (G.src ⁻¹' C.carrier)) :=
      G.edgeShift.isClosed.inter <|
        isClosed_iInter fun n ↦ (isClosed_discrete _).preimage (continuous_apply n)
    convert hcl using 1; ext x; simp
  mapsTo k _ hx := ⟨G.edgeShift.mapsTo k hx.1, fun n ↦ hx.2 (k + n)⟩

theorem componentShift_def (G : LabeledGraph V E A) (C : G.Component) :
    (G.componentShift C : Set (ℤ → E)) =
      {x : ℤ → E | x ∈ G.edgeShift ∧ ∀ n : ℤ, G.src (x n) ∈ C.carrier} := by rfl

@[simp, grind =] theorem mem_componentShift_iff {G : LabeledGraph V E A} {C : G.Component}
    {x : ℤ → E} : x ∈ G.componentShift C ↔ x ∈ G.edgeShift ∧ ∀ n : ℤ, G.src (x n) ∈ C.carrier :=
  by rfl

/-- Conjugacy `(G.componentSubgraph C).edgeShift ≃ G.componentShift C` via edge inclusion. -/
def componentShiftEquiv (G : LabeledGraph V E A) (C : G.Component) :
    SubshiftEquiv (G.componentSubgraph C).edgeShift (G.componentShift C) :=
  SubshiftEquiv.ofEquiv
    ⟨fun x ↦ ⟨fun n ↦ (x.val n).val, mem_edgeShift_iff.mpr fun n ↦ by
        have h := congrArg Subtype.val (mem_edgeShift_iff.mp x.property n)
        rwa [coe_componentSubgraph_tgt, coe_componentSubgraph_src] at h, fun n ↦
            (x.val n).property.1⟩,
      fun y ↦ ⟨fun n ↦ ⟨y.val n, y.property.2 n,
          (mem_edgeShift_iff.mp y.property.1 n).symm ▸ y.property.2 (n + 1)⟩,
        mem_edgeShift_iff.mpr fun n ↦ Subtype.ext <| by simp [mem_edgeShift_iff.mp y.property.1 n]⟩,
      fun _ ↦ Subtype.ext <| funext fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    ((continuous_pi fun n ↦ continuous_subtypeVal.comp
      ((continuous_apply n).comp continuous_subtypeVal)).subtype_mk _)
    ((continuous_pi fun n ↦ ((continuous_apply n).comp
      continuous_subtypeVal).subtype_mk _).subtype_mk _)
    (fun _ _ ↦ Subtype.ext rfl)

theorem componentShiftEquiv_def (G : LabeledGraph V E A) (C : G.Component)
    (x : (G.componentSubgraph C).edgeShift) (n : ℤ) :
    ((G.componentShiftEquiv C x : G.componentShift C) : ℤ → E) n = (x.val n).val := by rfl

@[simp, grind =] theorem coe_componentShiftEquiv_apply (G : LabeledGraph V E A) (C : G.Component)
    (x : (G.componentSubgraph C).edgeShift) (n : ℤ) :
    ((G.componentShiftEquiv C x : G.componentShift C) : ℤ → E) n = (x.val n).val := by rfl

/-- Left-tail stabilization in `C.carrier` gives agreement on `(-∞, M]` with `componentShift`. -/
theorem exists_mem_componentShift_eq_of_le {G : LabeledGraph V E A} {x : ℤ → E}
    (hx : x ∈ G.edgeShift) {C : G.Component} {N : ℤ}
    (hN : ∀ j ≤ N, G.src (x j) ∈ C.carrier) :
    ∃ r ∈ G.componentShift C, ∃ M : ℤ, ∀ j ≤ M, x j = r j := by
  obtain ⟨γ, hγ, hγ0⟩ :=
    (G.componentSubgraph_isEssential C).hasNoSinks.exists_mem_oneSidedShift_src_eq
      ⟨G.src (x N), hN N le_rfl⟩
  let r : ℤ → E := glueRightRay x (N - 1) (fun k ↦ (γ k).val)
  have hcompat : G.tgt (x (N - 1)) = G.src (γ 0).val := by
    have hstep := mem_edgeShift_iff.mp hx (N - 1); rw [show N - 1 + 1 = N by omega] at hstep
    have hsrc0 := congrArg Subtype.val hγ0; rw [coe_componentSubgraph_src] at hsrc0
    exact hstep.trans hsrc0.symm
  have hr_edge : r ∈ G.edgeShift := glueRightRay_mem_edgeShift hx
    (mem_oneSidedShift_iff.mpr fun k ↦ by
      have hk := congrArg Subtype.val (mem_oneSidedShift_iff.mp hγ k)
      rwa [coe_componentSubgraph_tgt, coe_componentSubgraph_src] at hk) hcompat
  refine ⟨r, ⟨hr_edge, fun j ↦ ?_⟩, N - 1, fun j hj ↦ (glueRightRay_of_le _ _ hj).symm⟩
  by_cases hj : j ≤ N - 1
  · dsimp only [r]; rw [glueRightRay_of_le _ _ hj]; exact hN j (by omega)
  · rw [show j = (N - 1) + 1 + ((j - N).toNat : ℤ) by omega]; dsimp only [r]
    rw [glueRightRay_add_one_add_nat]; exact (γ (j - N).toNat).property.1
end ComponentShift

/-- Condensation reachability `C₁ ≼ C₂` between communicating components via a positive walk. -/
def ConnectsTo (G : LabeledGraph V E A) (C₁ C₂ : G.Component) : Prop :=
  ∃ v₁ ∈ C₁.carrier, ∃ v₂ ∈ C₂.carrier, G.HasPosPath v₁ v₂

theorem connectsTo_def (G : LabeledGraph V E A) (C₁ C₂ : G.Component) :
    G.ConnectsTo C₁ C₂ = (∃ v₁ ∈ C₁.carrier, ∃ v₂ ∈ C₂.carrier, G.HasPosPath v₁ v₂) := by rfl

@[grind =] theorem connectsTo_iff {G : LabeledGraph V E A} {C₁ C₂ : G.Component} :
    G.ConnectsTo C₁ C₂ ↔ ∃ v₁ ∈ C₁.carrier, ∃ v₂ ∈ C₂.carrier, G.HasPosPath v₁ v₂ := by rfl

/-- Condensation reachability `G.ConnectsTo` is reflexive on `G.Component`. -/
theorem ConnectsTo.refl {G : LabeledGraph V E A} (C : G.Component) : G.ConnectsTo C C :=
  let ⟨v, hv⟩ := C.carrier_nonempty
  ⟨v, hv, v, hv, isRecurrent_iff.mp (Component.isRecurrent_of_mem hv)⟩

/-- Condensation reachability `G.ConnectsTo` is transitive on `G.Component`. -/
theorem ConnectsTo.trans {G : LabeledGraph V E A} {C₁ C₂ C₃ : G.Component}
    (h₁ : G.ConnectsTo C₁ C₂) (h₂ : G.ConnectsTo C₂ C₃) : G.ConnectsTo C₁ C₃ := by
  obtain ⟨v₁, hv₁, u₂, hu₂, hp₁⟩ := h₁; obtain ⟨v₂, hv₂, u₃, hu₃, hp₂⟩ := h₂
  exact ⟨v₁, hv₁, u₃, hu₃, (hp₁.trans (Component.hasPosPath_of_mem hu₂ hv₂)).trans hp₂⟩

/-- Condensation reachability `G.ConnectsTo` is antisymmetric on `G.Component`. -/
theorem ConnectsTo.antisymm {G : LabeledGraph V E A} {C₁ C₂ : G.Component}
    (h₁ : G.ConnectsTo C₁ C₂) (h₂ : G.ConnectsTo C₂ C₁) : C₁ = C₂ := by
  obtain ⟨v₁, hv₁, u₂, hu₂, hp₁⟩ := h₁; obtain ⟨v₂, hv₂, u₁, hu₁, hp₂⟩ := h₂
  exact Component.eq_of_mem_carrier (Component.mem_carrier_of_mutual hv₁ hp₁
    ((Component.hasPosPath_of_mem hu₂ hv₂).trans
      (hp₂.trans (Component.hasPosPath_of_mem hu₁ hv₁)))) hu₂

/-- A component `C` is **terminal** (a sink in the condensation DAG) if `C ≼ C' → C' = C`. -/
def IsTerminalComponent (G : LabeledGraph V E A) (C : G.Component) : Prop :=
  ∀ C' : G.Component, G.ConnectsTo C C' → C' = C

theorem isTerminalComponent_def (G : LabeledGraph V E A) (C : G.Component) :
    G.IsTerminalComponent C = ∀ C' : G.Component, G.ConnectsTo C C' → C' = C := by rfl

@[grind =] theorem isTerminalComponent_iff {G : LabeledGraph V E A} {C : G.Component} :
    G.IsTerminalComponent C ↔ ∀ C' : G.Component, G.ConnectsTo C C' → C' = C := by rfl

/-- A component `C` is a **source component** in the condensation DAG if `C' ≼ C → C' = C`. -/
def IsSourceComponent (G : LabeledGraph V E A) (C : G.Component) : Prop :=
  ∀ C' : G.Component, G.ConnectsTo C' C → C' = C

theorem isSourceComponent_def (G : LabeledGraph V E A) (C : G.Component) :
    G.IsSourceComponent C = ∀ C' : G.Component, G.ConnectsTo C' C → C' = C := by rfl

@[grind =] theorem isSourceComponent_iff {G : LabeledGraph V E A} {C : G.Component} :
    G.IsSourceComponent C ↔ ∀ C' : G.Component, G.ConnectsTo C' C → C' = C := by rfl

private theorem hasNoSinks_exists_recurrent_reachable [Finite V] {G : LabeledGraph V E A}
    (hG : G.HasNoSinks) (v : V) : ∃ w : V, G.IsRecurrent w ∧ G.HasPosPath v w := by
  choose outEdge hout using hasNoSinks_iff.mp hG
  let ed : ℕ → E := fun n ↦ Nat.recOn n (outEdge v) fun _ e ↦ outEdge (G.tgt e)
  have hadj : ∀ n : ℕ, G.tgt (ed n) = G.src (ed (n + 1)) := fun n ↦ (hout (G.tgt (ed n))).symm
  have hseg : ∀ {a b : ℕ}, a < b → G.HasPosPath (G.src (ed a)) (G.src (ed b)) := fun {a b} hab ↦ by
    let w : G.Walk (b - a) := ⟨fun t ↦ ed (a + t.val), fun t _ ↦ (hadj (a + t)).trans rfl⟩
    have ht : w.tgt (by omega) = G.src (ed b) := by
      simp only [w, Walk.tgt_apply]
      simpa [show a + (b - a - 1) = b - 1 by omega, show b - 1 + 1 = b by omega] using hadj (b - 1)
    exact (by simp [w] : w.src (by omega) = G.src (ed a)) ▸ ht ▸ w.hasPosPath (by omega)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ G.src (ed (k + 1)))
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨G.src (ed (i + 1)), isRecurrent_iff.mpr ?_, hout v ▸ hseg (Nat.succ_pos i)⟩
    have hp := hseg (Nat.add_lt_add_right hlt 1); rwa [← heq] at hp
  · refine ⟨G.src (ed (j + 1)), isRecurrent_iff.mpr ?_, hout v ▸ hseg (Nat.succ_pos j)⟩
    have hp := hseg (Nat.add_lt_add_right hgt 1); rwa [heq] at hp

/-- On a finite sink-free graph, every vertex reaches a terminal component by a positive walk. -/
theorem HasNoSinks.exists_isTerminalComponent_reachable [Finite V] {G : LabeledGraph V E A}
    (hG : G.HasNoSinks) (v : V) :
    ∃ C : G.Component, G.IsTerminalComponent C ∧ ∃ w ∈ C.carrier, G.HasPosPath v w := by classical
  let _ : Fintype G.Component := Fintype.ofFinite G.Component
  let S : Set G.Component := {C : G.Component | ∃ w ∈ C.carrier, G.HasPosPath v w}
  obtain ⟨w₀, hr₀, hvw₀⟩ := hasNoSinks_exists_recurrent_reachable hG v
  have hS_ne : S.Nonempty := ⟨Component.mk w₀ hr₀, w₀, ⟨hr₀, rfl⟩, hvw₀⟩
  let deg : G.Component → ℕ := fun C ↦ (Finset.univ.filter fun C' ↦ G.ConnectsTo C C').card
  obtain ⟨C, hCS, hmin⟩ := exists_min_nat_image hS_ne deg
  refine ⟨C, fun C₁ (hCC₁ : G.ConnectsTo C C₁) ↦ ?_, hCS⟩; by_contra hne
  obtain ⟨w, hwC, hvw⟩ := hCS; obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := connectsTo_iff.mp hCC₁
  have hC₁S : C₁ ∈ S := ⟨u₂, hu₂, (hvw.trans (Component.hasPosPath_of_mem hwC hu₁)).trans hu₁₂⟩
  have hsub : Finset.univ.filter (fun C' ↦ G.ConnectsTo C₁ C') ⊆
      Finset.univ.filter (fun C' ↦ G.ConnectsTo C C') := fun C' hC' ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC' ⊢; exact hCC₁.trans hC'
  exact Nat.not_lt.mpr (hmin C₁ hC₁S) (Finset.card_lt_card <|
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨C, by simp [ConnectsTo.refl C], fun hmem ↦
      hne (hCC₁.antisymm (Finset.mem_filter.mp hmem).2).symm⟩)

/-- On a finite nonempty sink-free labeled graph, at least one terminal component exists. -/
theorem HasNoSinks.exists_isTerminalComponent [Finite V] [Nonempty V] {G : LabeledGraph V E A}
    (hG : G.HasNoSinks) : ∃ C : G.Component, G.IsTerminalComponent C :=
  let ⟨v⟩ := ‹Nonempty V›; let ⟨C, hC, _⟩ := hG.exists_isTerminalComponent_reachable v; ⟨C, hC⟩

/-- On a finite sink-free labeled graph, the carrier of every terminal component is hereditary. -/
theorem IsTerminalComponent.isHereditarySet_carrier [Finite V] {G : LabeledGraph V E A}
    {C : G.Component} (hC : G.IsTerminalComponent C) (hG : G.HasNoSinks) :
    G.IsHereditarySet C.carrier := by
  rw [isHereditarySet_iff]; intro e hu
  obtain ⟨C', _, w, hw, hvw⟩ := hG.exists_isTerminalComponent_reachable (G.tgt e)
  obtain rfl := hC C' ⟨G.src e, hu, w, hw, (HasPosPath.of_edge e).trans hvw⟩
  exact Component.mem_carrier_of_mutual hu (HasPosPath.of_edge e)
    (hvw.trans (Component.hasPosPath_of_mem hw hu))

/-- On a finite sink-free graph, follower sets in a terminal component subgraph match `G`. -/
@[simp, grind =] theorem IsTerminalComponent.vertexFollowerSet_componentSubgraph [Finite V]
    [TopologicalSpace E] [DiscreteTopology E] {G : LabeledGraph V E A} {C : G.Component}
    (hC : G.IsTerminalComponent C) (hG : G.HasNoSinks) (u : C.carrier) :
    (G.componentSubgraph C).vertexFollowerSet u = G.vertexFollowerSet u.val := by
  rw [componentSubgraph_def]
  exact (hC.isHereditarySet_carrier hG).vertexFollowerSet_hereditarySubgraph u

/-- On a finite sink-free follower-separated graph, terminal component subgraphs are separated. -/
theorem IsTerminalComponent.componentSubgraph_isFollowerSeparated [Finite V] [TopologicalSpace E]
    [DiscreteTopology E] {G : LabeledGraph V E A} {C : G.Component}
    (hC : G.IsTerminalComponent C) (hG : G.HasNoSinks) (hsep : G.IsFollowerSeparated) :
    (G.componentSubgraph C).IsFollowerSeparated := by
  rw [componentSubgraph_def]
  exact (hC.isHereditarySet_carrier hG).hereditarySubgraph_isFollowerSeparated hsep

section RayTailStabilization
variable [Finite V]

private theorem existsUnique_natTail_component {G : LabeledGraph V E A} (seq : ℕ → V)
    (hdir : (∀ a b : ℕ, a < b → G.HasPosPath (seq a) (seq b)) ∨
      (∀ a b : ℕ, a < b → G.HasPosPath (seq b) (seq a))) :
    ∃! C : G.Component, ∃ M : ℕ, ∀ n ≥ M, seq n ∈ C.carrier := by classical
  let _ : Fintype V := Fintype.ofFinite V
  let InfOften : Set V := {v : V | ∀ K : ℕ, ∃ n ≥ K, seq n = v}
  let bound : V → ℕ := fun v ↦ if h : v ∈ InfOften then 0 else Classical.choose (not_forall.mp h)
  let M : ℕ := Finset.univ.sup bound
  have hmem_inf : ∀ n ≥ M, seq n ∈ InfOften := fun n hn ↦ by
    by_contra hnot
    have hle : bound (seq n) ≤ M := Finset.le_sup (f := bound) (Finset.mem_univ (seq n))
    simp only [bound, hnot, ↓reduceDIte] at hle
    exact not_exists.mp (Classical.choose_spec (not_forall.mp hnot)) n ⟨hle.trans hn, rfl⟩
  have hrM : G.IsRecurrent (seq M) := by
    obtain ⟨n, hn, hseq⟩ := hmem_inf M le_rfl (M + 1); rcases hdir with hfwd | hbwd
    · exact isRecurrent_iff.mpr (by simpa [hseq] using hfwd M n (by omega))
    · exact isRecurrent_iff.mpr (by simpa [hseq] using hbwd M n (by omega))
  let C : G.Component := Component.mk (seq M) hrM; have hMC : seq M ∈ C.carrier := ⟨hrM, rfl⟩
  have htail : ∀ n ≥ M, seq n ∈ C.carrier := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with hne | hlt
    · exact hne ▸ hMC
    · obtain ⟨m, hm, hseqm⟩ := hmem_inf M le_rfl (n + 1); rcases hdir with hfwd | hbwd
      · exact Component.mem_carrier_of_mutual hMC (hfwd M n hlt)
          (by simpa [hseqm] using hfwd n m (by omega))
      · exact Component.mem_carrier_of_mutual hMC (by simpa [hseqm] using hbwd n m (by omega))
          (hbwd M n hlt)
  exact ⟨C, ⟨M, htail⟩, fun C' ⟨M', hM'⟩ ↦ Component.eq_of_mem_carrier
    (hM' (max M M') (le_max_right _ _)) (htail (max M M') (le_max_left _ _))⟩

variable [TopologicalSpace E] [DiscreteTopology E]

/-- Every ray `x ∈ G.edgeShift` on finite `V` stabilizes in a unique left-tail component. -/
theorem existsUnique_leftTail_component {G : LabeledGraph V E A} {x : ℤ → E}
    (hx : x ∈ G.edgeShift) :
    ∃! C : G.Component, ∃ N : ℤ, ∀ j ≤ N, G.src (x j) ∈ C.carrier := by
  obtain ⟨C, ⟨M, hM⟩, huniq⟩ := existsUnique_natTail_component (fun n : ℕ ↦ G.src (x (-(n : ℤ))))
    (Or.inr fun a b hab ↦ hasPosPath_of_edgeShift hx (by omega))
  exact ⟨C, ⟨-(M : ℤ), fun j hj ↦ (by omega : j = -((-j).toNat : ℤ)) ▸ hM (-j).toNat (by omega)⟩,
    fun C' ⟨N', hN'⟩ ↦ huniq C' ⟨max M (-N').toNat, fun n hn ↦ hN' (-(n : ℤ)) (by omega)⟩⟩

/-- Every ray `x ∈ G.edgeShift` on finite `V` stabilizes in a unique right-tail component. -/
theorem existsUnique_rightTail_component {G : LabeledGraph V E A} {x : ℤ → E}
    (hx : x ∈ G.edgeShift) :
    ∃! C : G.Component, ∃ N : ℤ, ∀ j ≥ N, G.src (x j) ∈ C.carrier := by
  obtain ⟨C, ⟨M, hM⟩, huniq⟩ := existsUnique_natTail_component (fun n : ℕ ↦ G.src (x (n : ℤ)))
    (Or.inl fun a b hab ↦ hasPosPath_of_edgeShift hx (by omega))
  exact ⟨C, ⟨(M : ℤ), fun j hj ↦ (by omega : j = (j.toNat : ℤ)) ▸ hM j.toNat (by omega)⟩,
    fun C' ⟨N', hN'⟩ ↦ huniq C' ⟨max M N'.toNat, fun n hn ↦ hN' (n : ℤ) (by omega)⟩⟩

/-- If finite `G` presents an irreducible shift, some `G.componentSubgraph C` presents it. -/
theorem exists_component_presentedShift_eq_of_isIrreducible [Finite E] [TopologicalSpace A]
    [T2Space A] {G : LabeledGraph V E A} (hirr : G.presentedShift.IsIrreducible) :
    ∃ C : G.Component, (G.componentSubgraph C).presentedShift = G.presentedShift := by classical
  obtain ⟨⟨y₀, hy₀⟩, hbr⟩ := Subshift.isIrreducible_iff.mp hirr
  obtain ⟨x₀, hx₀, _⟩ := mem_presentedShift_iff.mp hy₀
  obtain ⟨C₀, _⟩ := existsUnique_rightTail_component hx₀
  by_contra hnone; push Not at hnone
  have hbad : ∀ C : G.Component, ∃ w : List A, w ≠ [] ∧ w ∈ biLanguage ↑G.presentedShift ∧
      w ∉ biLanguage ↑(G.componentSubgraph C).presentedShift := fun C ↦ by
    obtain ⟨w, hwG, hwC⟩ := Set.not_subset.mp fun hsub ↦
      hnone C (le_antisymm (G.componentInclusion C).presentedShift_le
        (Subshift.le_iff_biLanguage_subset.mpr hsub))
    refine ⟨w, fun h0 ↦ hwC (h0 ▸ nil_mem_biLanguage_iff.mpr (Subshift.isIrreducible_iff.mp
      (G.componentSubgraph_isStronglyConnected C).isIrreducible_presentedShift).1), hwG, hwC⟩
  choose wBad hwBad_ne hwBad_mem hwBad_not using hbad
  let _ : Fintype G.Component := Fintype.ofFinite G.Component
  have hmerge : ∀ L : List G.Component, ∃ W ∈ biLanguage ↑G.presentedShift,
      ∀ C ∈ L, ∃ pre suf : List A, W = pre ++ wBad C ++ suf := fun L ↦ by
    induction L with
    | nil => exact ⟨wBad C₀, hwBad_mem C₀, by simp⟩
    | cons C₁ tl ih =>
      obtain ⟨W₀, hW₀, htl⟩ := ih; obtain ⟨b, hb⟩ := hbr (wBad C₁) (hwBad_mem C₁) W₀ hW₀
      refine ⟨wBad C₁ ++ b ++ W₀, hb, fun C hC ↦ ?_⟩
      rcases List.mem_cons.mp hC with rfl | hmem
      · exact ⟨[], b ++ W₀, by simp⟩
      · obtain ⟨pre, suf, rfl⟩ := htl C hmem; exact ⟨wBad C₁ ++ b ++ pre, suf, by simp⟩
  obtain ⟨W, hW_mem, hW_all⟩ := hmerge Finset.univ.toList
  have hW_pos : 0 < W.length := by
    obtain ⟨pre, _, hW_eq⟩ := hW_all C₀ (Finset.mem_toList.mpr (Finset.mem_univ C₀))
    have := List.length_pos_iff.mpr (hwBad_ne C₀); simp [hW_eq]; omega
  let _ : Fintype V := Fintype.ofFinite V; let K : ℕ := Fintype.card V
  have hrep : ∀ n : ℕ, ∃ U ∈ biLanguage ↑G.presentedShift, ∃ p : ℕ → ℕ,
      (∀ a b : ℕ, a < b → b ≤ n → p a + W.length ≤ p b) ∧
        ∀ k ≤ n, p k + W.length ≤ U.length ∧ (U.drop (p k)).take W.length = W := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨W, hW_mem, fun _ ↦ 0, by omega, fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        exact ⟨by simp, by simp⟩⟩
    | succ n ih =>
      obtain ⟨U, hU, p, hgap, hat⟩ := ih; obtain ⟨b, hb⟩ := hbr U hU W hW_mem
      have hle : p n + W.length ≤ (U ++ b).length := by
        have := (hat n le_rfl).1; simp; omega
      let p' : ℕ → ℕ := fun k ↦ if k ≤ n then p k else (U ++ b).length
      refine ⟨U ++ b ++ W, hb, p', fun a c hac hcn ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hcn' : c ≤ n
        · simp only [p', show a ≤ n by omega, hcn', ↓reduceIte]; exact hgap a c hac hcn'
        · obtain rfl : c = n + 1 := by omega
          simp only [p', show a ≤ n by omega, Nat.not_succ_le_self n, ↓reduceIte]
          rcases eq_or_lt_of_le (show a ≤ n by omega) with rfl | han; · exact hle
          have := hgap a n han le_rfl; omega
      · by_cases hkn : k ≤ n
        · obtain ⟨hk_len, hk_eq⟩ := hat k hkn
          refine ⟨by simp [p', hkn]; omega, ?_⟩
          simp only [p', hkn, ↓reduceIte, List.append_assoc]
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega), hk_eq]
        · obtain rfl : k = n + 1 := by omega
          exact ⟨by simp [p']; omega, by simp [p', Nat.not_succ_le_self n]⟩
  obtain ⟨U, hU, pos, hgap, hat⟩ := hrep K; obtain ⟨y, hy, hyU⟩ := mem_biLanguage_iff.mp hU
  obtain ⟨z, hz, rfl⟩ := mem_presentedShift_iff.mp hy
  obtain ⟨i, j, hij_ne, hv_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (K + 1) ↦ G.src (z ((pos t.val : ℕ) : ℤ))) (by simp [K])
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hv_eq.symm
      (lt_of_le_of_ne (not_lt.mp hij) (Fin.val_ne_of_ne hij_ne.symm))
  have hi_le_j : pos i.val + W.length ≤ pos j.val := hgap i.val j.val hij (Nat.le_of_lt_succ j.isLt)
  have hrec : G.IsRecurrent (G.src (z ((pos i.val : ℕ) : ℤ))) := isRecurrent_iff.mpr <| by
    simpa [← hv_eq] using hasPosPath_of_edgeShift hz (a := (pos i.val : ℤ)) (b := (pos j.val : ℤ))
      (by exact_mod_cast (by omega : pos i.val < pos j.val))
  let C : G.Component := Component.mk _ hrec
  have hmemC : ∀ t : ℕ, pos i.val ≤ t → t ≤ pos j.val → G.src (z (t : ℤ)) ∈ C.carrier :=
    fun t h1 h2 ↦ by
      have hiC : G.src (z ((pos i.val : ℕ) : ℤ)) ∈ C.carrier := ⟨hrec, rfl⟩
      rcases eq_or_lt_of_le h1 with rfl | h1'; · exact hiC
      rcases eq_or_lt_of_le h2 with rfl | h2'; · exact hv_eq ▸ hiC
      exact Component.mem_carrier_of_mutual hiC
        (hasPosPath_of_edgeShift hz (by exact_mod_cast h1'))
        (hv_eq ▸ hasPosPath_of_edgeShift hz (by exact_mod_cast h2'))
  obtain ⟨pre, suf, hW_eq⟩ := hW_all C (Finset.mem_toList.mpr (Finset.mem_univ C))
  let st : ℕ := pos i.val + pre.length
  have hst_end : st + (wBad C).length ≤ pos j.val := by dsimp [st]; simp [hW_eq] at hi_le_j; omega
  let wSub : (G.componentSubgraph C).Walk (wBad C).length :=
    ⟨fun r ↦ ⟨z ((st + r.val : ℕ) : ℤ), hmemC _ (by dsimp [st]; omega) (by omega),
        (mem_edgeShift_iff.mp hz ((st + r.val : ℕ) : ℤ)).symm ▸
          hmemC (st + r.val + 1) (by dsimp [st]; omega) (by omega)⟩,
      fun r _ ↦ Subtype.ext <| by
        simpa [show ((st + (r + 1) : ℕ) : ℤ) = ((st + r : ℕ) : ℤ) + 1 by omega] using
          mem_edgeShift_iff.mp hz ((st + r : ℕ) : ℤ)⟩
  refine hwBad_not C (((G.componentSubgraph_isEssential
    C).mem_biLanguage_presentedShift_iff_of_ne_nil (hwBad_ne C)).mpr
    ⟨wSub, List.ext_getElem (by simp) fun r _ h₂ ↦ ?_⟩)
  obtain ⟨hi_len, hi_eq⟩ := hat i.val (Nat.le_of_lt_succ i.isLt)
  have hWr : pre.length + r < W.length := by simp [hW_eq]; omega
  have heqW : U[pos i.val + (pre.length + r)]'(by omega) = W[pre.length + r] := by
    have hdt := congrArg (fun l : List A ↦ l[pre.length + r]?) hi_eq
    simpa [hWr, show pos i.val + (pre.length + r) < U.length by omega] using hdt
  have hz_eq := eq_getElem_of_ofFn_eq hyU (pos i.val + (pre.length + r)) (by omega)
  rw [Walk.getElem_label]; simp only [wSub, componentSubgraph_label]
  simp only [oneBlockCode_apply] at hz_eq
  rw [show st + r = pos i.val + (pre.length + r) by dsimp [st]; omega]
  exact_mod_cast hz_eq.trans (heqW.trans <| by
    simp [hW_eq, List.append_assoc, List.getElem_append_right (Nat.le_add_right pre.length r),
      List.getElem_append_left h₂])
end RayTailStabilization
end ComponentsAndCondensation
end LabeledGraph
end SymbolicDynamics.FullShift
