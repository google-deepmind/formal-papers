module

public import PaperLib.Topology.SurfaceMappingClass.VertexSectors
public import PaperLib.Topology.SurfaceMappingClass.CellularSurface
import PaperLib.Topology.SurfaceMappingClass.EdgeTwoSides
import TauCeti.Topology.JordanCurve.Interval

/-!
# Polygonal Face-Boundary Cycles of Cubic Embedded Surface Graphs

Proves that every complementary face `F = connectedComponentIn G.carrierᶜ x₀` of a connected,
simple embedded surface graph `G` with `CycleCover`, `FaceInDisks φ`, `ChartEscape φ`, and
vertex degrees in `{2, 3}` is bounded by a single simple polygonal cycle of length `k ≥ 3`
forming a planar Jordan curve `Γ ⊆ ball (0 : ℂ) 3` in a chart `φ i`, with
`F = φ i '' jordanInside Γ`, `closure F = φ i '' filledHull Γ`, and `frontier F = φ i '' Γ`.

## Main theorems

- `TopologicalSpace.frontier_face_eq_biUnion_faceEdges`: the frontier of every face is the union
  of the closed edges in `faceEdges G F`.
- `TopologicalSpace.exists_face_boundary_cycle`: every face `F` is the chart image of the Jordan
  interior of a simple cycle of `k ≥ 3` distinct edges of `G`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Filter unitInterval TauCeti

namespace TopologicalSpace

section FaceBoundary

private lemma unitMidpoint_mem_Ioo_fb : unitMidpoint ∈ Ioo (0 : I) 1 :=
  ⟨show (0 : ℝ) < (1 / 2 : ℝ) by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- Extract a simple cycle of length `k ≥ 3` from any nonempty degree-2 edge subset `E` of a
simple embedded surface graph (no self-loops, no parallel edges). -/
private lemma exists_simple_cycle_of_deg_two
    {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S)
    (hsimple : ∀ i j : Fin G.numEdges, i ≠ j →
      ({G.edge i 0, G.edge i 1} : Set S) ≠ {G.edge j 0, G.edge j 1})
    {E : Finset (Fin G.numEdges)} (hE_ne : E.Nonempty)
    (hdeg2 : ∀ v ∈ G.verts, (E ∩ G.incEdges v).card = 0 ∨ (E ∩ G.incEdges v).card = 2) :
    ∃ (k : ℕ) (_ : 3 ≤ k) (e : Fin k → Fin G.numEdges) (dir : Fin k → Bool),
      have _ : NeZero k := ⟨by omega⟩
      (∀ r, e r ∈ E) ∧ Function.Injective e ∧
      (∀ r : Fin k,
        G.edge (e r) (orientParam (dir r) 1) =
        G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0)) ∧
      Function.Injective (fun r : Fin k ↦ G.edge (e r) (orientParam (dir r) 0)) := by
  classical
  -- Directed edge states `(v, e)` where `e ∈ E` and `v` is an endpoint of `e`.
  let State :=
    {p : S × Fin G.numEdges // p.2 ∈ E ∧ (G.edge p.2 0 = p.1 ∨ G.edge p.2 1 = p.1)}
  let otherEnd (p : State) : S :=
    if G.edge p.val.2 0 = p.val.1 then G.edge p.val.2 1 else G.edge p.val.2 0
  have hother_mem : ∀ p : State,
      G.edge p.val.2 0 = otherEnd p ∨ G.edge p.val.2 1 = otherEnd p := by
    intro p; dsimp only [otherEnd]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hother_vert : ∀ p : State, otherEnd p ∈ G.verts := by
    intro p; dsimp only [otherEnd]; split_ifs
    · exact (G.edge_endpoints p.val.2).2
    · exact (G.edge_endpoints p.val.2).1
  have hother_ne : ∀ p : State, otherEnd p ≠ p.val.1 := by
    intro p; dsimp only [otherEnd]; split_ifs with h
    · rw [← h]; exact fun heq ↦ (by norm_num : (1 : I) ≠ 0) (G.edge_injective p.val.2 heq)
    · exact h
  have hother_pair : ∀ p : State,
      ({G.edge p.val.2 0, G.edge p.val.2 1} : Set S) = {p.val.1, otherEnd p} := by
    intro p; dsimp only [otherEnd]; split_ifs with h
    · rw [h]
    · have h1 : G.edge p.val.2 1 = p.val.1 := p.property.2.resolve_left h
      rw [h1, Set.pair_comm]
  have hnext_ex : ∀ p : State, ∃ e' ∈ E, e' ≠ p.val.2 ∧
      (G.edge e' 0 = otherEnd p ∨ G.edge e' 1 = otherEnd p) := by
    intro p
    have hmem : p.val.2 ∈ E ∩ G.incEdges (otherEnd p) :=
      Finset.mem_inter.mpr ⟨p.property.1, (G.mem_incEdges_iff _ _).mpr (hother_mem p)⟩
    have hpos : 0 < (E ∩ G.incEdges (otherEnd p)).card := Finset.card_pos.mpr ⟨p.val.2, hmem⟩
    have hc2 : (E ∩ G.incEdges (otherEnd p)).card = 2 :=
      (hdeg2 (otherEnd p) (hother_vert p)).resolve_left hpos.ne'
    have hcard1 : ((E ∩ G.incEdges (otherEnd p)).erase p.val.2).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, hc2]
    obtain ⟨e', he'⟩ := Finset.card_pos.mp (hcard1 ▸ Nat.one_pos)
    have ⟨hne, hinter⟩ := Finset.mem_erase.mp he'
    have ⟨heE, heInc⟩ := Finset.mem_inter.mp hinter
    exact ⟨e', heE, hne, (G.mem_incEdges_iff _ _).mp heInc⟩
  let step : State → State := fun p ↦
    ⟨(otherEnd p, (hnext_ex p).choose), (hnext_ex p).choose_spec.1,
      (hnext_ex p).choose_spec.2.2⟩
  have hstep_fst : ∀ p : State, (step p).val.1 = otherEnd p := fun _ ↦ rfl
  have hstep_ne : ∀ p : State, (step p).val.2 ≠ p.val.2 := fun p ↦ (hnext_ex p).choose_spec.2.1
  obtain ⟨e₀, he₀⟩ := hE_ne
  let s₀ : State := ⟨(G.edge e₀ 0, e₀), he₀, Or.inl rfl⟩
  let seq : ℕ → State := fun n ↦ step^[n] s₀
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) :=
    fun n ↦ Function.iterate_succ_apply' step n s₀
  have hvert_mem : ∀ n, (seq n).val.1 ∈ G.verts := by
    intro n
    rcases (seq n).property.2 with h0 | h1
    · exact h0 ▸ (G.edge_endpoints _).1
    · exact h1 ▸ (G.edge_endpoints _).2
  -- By finiteness of `G.verts`, some vertex repeats at positive distance `k`.
  have hrep : ∃ k : ℕ, 0 < k ∧ ∃ a : ℕ, (seq (a + k)).val.1 = (seq a).val.1 := by
    have _ : Finite G.verts := Finset.finite_toSet G.verts
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ (⟨(seq n).val.1, hvert_mem n⟩ : G.verts))
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact ⟨n - m, Nat.sub_pos_of_lt hlt, m, by
        have hval := congrArg Subtype.val heq
        rw [Nat.add_sub_of_le hlt.le]; exact hval.symm⟩
    · exact ⟨m - n, Nat.sub_pos_of_lt hgt, n, by
        have hval := congrArg Subtype.val heq
        rw [Nat.add_sub_of_le hgt.le]; exact hval⟩
  let k : ℕ := Nat.find hrep
  have hk_spec : 0 < k ∧ ∃ a : ℕ, (seq (a + k)).val.1 = (seq a).val.1 := Nat.find_spec hrep
  have hk_min : ∀ m < k, ¬ (0 < m ∧ ∃ a : ℕ, (seq (a + m)).val.1 = (seq a).val.1) :=
    fun m hm ↦ Nat.find_min hrep hm
  obtain ⟨a, ha_eq⟩ := hk_spec.2
  have hk_ne1 : k ≠ 1 := by
    intro hk1; rw [hk1, hseq_succ, hstep_fst] at ha_eq
    exact hother_ne (seq a) ha_eq
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    have h1 : (seq (a + 1)).val.1 = otherEnd (seq a) := by rw [hseq_succ, hstep_fst]
    have h2 : otherEnd (seq (a + 1)) = (seq a).val.1 := by
      have := ha_eq; rw [hk2, show a + 2 = (a + 1) + 1 from rfl, hseq_succ, hstep_fst] at this
      exact this
    have hne : (seq (a + 1)).val.2 ≠ (seq a).val.2 := by rw [hseq_succ]; exact hstep_ne (seq a)
    have hpair1 := hother_pair (seq a)
    have hpair2 := hother_pair (seq (a + 1))
    rw [h1, h2] at hpair2
    exact hsimple _ _ hne (hpair2.trans ((Set.pair_comm _ _).trans hpair1.symm))
  have hk3 : 3 ≤ k := by omega
  have _ : NeZero k := ⟨by omega⟩
  let e : Fin k → Fin G.numEdges := fun r ↦ (seq (a + r.val)).val.2
  let dir : Fin k → Bool := fun r ↦ decide (G.edge (e r) 0 = (seq (a + r.val)).val.1)
  have hv0 : ∀ r : Fin k, G.edge (e r) (orientParam (dir r) 0) = (seq (a + r.val)).val.1 := by
    intro r; dsimp only [dir, e]
    by_cases h0 : G.edge (seq (a + r.val)).val.2 0 = (seq (a + r.val)).val.1
    · simp [h0]
    · simp only [decide_eq_false h0, orientParam_false, unitInterval.symm_zero]
      exact (seq (a + r.val)).property.2.resolve_left h0
  have hv1 : ∀ r : Fin k, G.edge (e r) (orientParam (dir r) 1) = otherEnd (seq (a + r.val)) := by
    intro r; dsimp only [dir, e, otherEnd]
    by_cases h0 : G.edge (seq (a + r.val)).val.2 0 = (seq (a + r.val)).val.1
    · simp [h0]
    · simp [h0]
  have hvinj : Function.Injective (fun r : Fin k ↦ G.edge (e r) (orientParam (dir r) 0)) := by
    intro r s hrs
    dsimp only at hrs
    rw [hv0 r, hv0 s] at hrs
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine hk_min (s.val - r.val) (by omega) ⟨by omega, a + r.val, ?_⟩
      rw [show a + r.val + (s.val - r.val) = a + s.val from by omega]; exact hrs.symm
    · refine hk_min (r.val - s.val) (by omega) ⟨by omega, a + s.val, ?_⟩
      rw [show a + s.val + (r.val - s.val) = a + r.val from by omega]; exact hrs
  have hcyc : ∀ r : Fin k,
      G.edge (e r) (orientParam (dir r) 1) =
      G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0) := by
    intro r; rw [hv1 r, hv0 (r + 1)]
    have hsucc : otherEnd (seq (a + r.val)) = (seq (a + (r.val + 1))).val.1 := by
      rw [show a + (r.val + 1) = (a + r.val) + 1 from by omega, hseq_succ, hstep_fst]
    rw [hsucc]
    by_cases hlast : r.val + 1 < k
    · have hval : (r + 1 : Fin k).val = r.val + 1 := by
        change (r.val + 1 % k) % k = r.val + 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hlast]
      rw [hval]
    · have hrk : r.val + 1 = k := by omega
      have hval : (r + 1 : Fin k).val = 0 := by
        change (r.val + 1 % k) % k = 0
        rw [Nat.mod_eq_of_lt (by omega : 1 < k), hrk, Nat.mod_self]
      rw [hval, hrk, add_zero, ha_eq]
  have he_inj : Function.Injective e := by
    intro r s hrs
    by_contra hne
    have hpair_r : ({G.edge (e r) 0, G.edge (e r) 1} : Set S) =
        {G.edge (e r) (orientParam (dir r) 0), G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0)} :=
      (hother_pair (seq (a + r.val))).trans (by rw [← hv0 r, ← hv1 r, hcyc r])
    have hpair_s : ({G.edge (e s) 0, G.edge (e s) 1} : Set S) =
        {G.edge (e s) (orientParam (dir s) 0), G.edge (e (s + 1)) (orientParam (dir (s + 1)) 0)} :=
      (hother_pair (seq (a + s.val))).trans (by rw [← hv0 s, ← hv1 s, hcyc s])
    have heq_set : ({G.edge (e r) (orientParam (dir r) 0),
        G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0)} : Set S) =
        {G.edge (e s) (orientParam (dir s) 0),
        G.edge (e (s + 1)) (orientParam (dir (s + 1)) 0)} :=
      hpair_r.symm.trans
        ((congrArg (fun j ↦ ({G.edge j 0, G.edge j 1} : Set S)) hrs).trans hpair_s)
    have hmem1 : G.edge (e r) (orientParam (dir r) 0) ∈
        ({G.edge (e s) (orientParam (dir s) 0),
          G.edge (e (s + 1)) (orientParam (dir (s + 1)) 0)} : Set S) :=
      heq_set ▸ Or.inl rfl
    have hmem2 : G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0) ∈
        ({G.edge (e s) (orientParam (dir s) 0),
          G.edge (e (s + 1)) (orientParam (dir (s + 1)) 0)} : Set S) :=
      heq_set ▸ Or.inr rfl
    rcases hmem1 with h1 | h1
    · exact hne (hvinj h1)
    · have hrs1 : r = s + 1 := hvinj h1
      rcases hmem2 with h2 | h2
      · have hsr1 : r + 1 = s := hvinj h2
        have hstep_val : ∀ x y : Fin k, y = x + 1 →
            y.val = if x.val + 1 < k then x.val + 1 else 0 := by
          intro x y hxy
          have := congrArg Fin.val hxy
          change y.val = (x.val + 1 % k) % k at this
          rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at this
          split_ifs with hlt
          · rwa [Nat.mod_eq_of_lt hlt] at this
          · have hx1 : x.val + 1 = k := by omega
            rwa [hx1, Nat.mod_self] at this
        have hr_val := hstep_val s r hrs1
        have hs_val := hstep_val r s hsr1.symm
        split_ifs at hr_val hs_val <;> omega
      · exact hne (by simpa using hvinj h2)
  exact ⟨k, hk3, e, dir, fun r ↦ (seq (a + r.val)).property.1, he_inj, hcyc, hvinj⟩

/-- Pulling back a simple cycle of `k ≥ 3` edges of `G` contained in `φ '' ball (0 : ℂ) 3`
through an open embedding `φ : ℂ → S` yields a Jordan curve `Γ ⊆ ball (0 : ℂ) 3`. -/
private lemma isJordanCurve_cycle_preimage
    {S : Type*} [TopologicalSpace S]
    (G : EmbeddedSurfaceGraph S) {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    {k : ℕ} (hk : 3 ≤ k) [NeZero k]
    {e : Fin k → Fin G.numEdges} (he_inj : Function.Injective e)
    {dir : Fin k → Bool}
    (hcyc : ∀ r : Fin k,
      G.edge (e r) (orientParam (dir r) 1) =
      G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0))
    (hvinj : Function.Injective (fun r : Fin k ↦ G.edge (e r) (orientParam (dir r) 0)))
    (hsub : (⋃ r : Fin k, range (G.edge (e r))) ⊆ φ '' ball (0 : ℂ) 3) :
    let Γ := φ ⁻¹' (⋃ r : Fin k, range (G.edge (e r)))
    IsJordanCurve Γ ∧ Γ ⊆ ball (0 : ℂ) 3 ∧
      φ '' Γ = ⋃ r : Fin k, range (G.edge (e r)) := by
  classical
  let K : Set S := ⋃ r : Fin k, range (G.edge (e r))
  let Γ : Set ℂ := φ ⁻¹' K
  have hΓ_ball : Γ ⊆ ball (0 : ℂ) 3 := fun z hz ↦ by
    obtain ⟨w, hw, hweq⟩ := hsub hz
    exact hφ.injective hweq ▸ hw
  have hφΓ : φ '' Γ = K :=
    image_preimage_eq_iff.mpr (hsub.trans (image_subset_range _ _))
  -- Lift each oriented edge continuously to `α r : I → ℂ`.
  have hlift : ∀ r : Fin k, ∃ α : C(I, ℂ),
      ∀ t : I, φ (α t) = G.edge (e r) (orientParam (dir r) t) := by
    intro r
    have hcont_ori : Continuous (fun t : I ↦ orientParam (dir r) t) := by
      cases hdir : dir r
      · simp only [orientParam_false]; exact unitInterval.continuous_symm
      · simp only [orientParam_true]; exact continuous_id
    have hex : ∀ t : I, ∃ z : ℂ, φ z = G.edge (e r) (orientParam (dir r) t) := fun t ↦ by
      obtain ⟨z, -, hz⟩ := hsub (mem_iUnion.mpr ⟨r, mem_range_self _⟩)
      exact ⟨z, hz⟩
    let αf : I → ℂ := fun t ↦ (hex t).choose
    have hαf : ∀ t : I, φ (αf t) = G.edge (e r) (orientParam (dir r) t) :=
      fun t ↦ (hex t).choose_spec
    have hαf_cont : Continuous αf := by
      rw [hφ.isInducing.continuous_iff]
      have hfun : φ ∘ αf = fun t ↦ G.edge (e r) (orientParam (dir r) t) := funext hαf
      rw [hfun]; exact (G.edge (e r)).continuous.comp hcont_ori
    exact ⟨⟨αf, hαf_cont⟩, hαf⟩
  choose α hφα using hlift
  have hα_cyc : ∀ r : Fin k, α r 1 = α (r + 1) 0 := fun r ↦
    hφ.injective ((hφα r 1).trans ((hcyc r).trans (hφα (r + 1) 0).symm))
  have hfin_add_one : ∀ (m : ℕ) (hm : m < k),
      (⟨m, hm⟩ + 1 : Fin k) = if h : m + 1 < k then ⟨m + 1, h⟩ else ⟨0, by omega⟩ := by
    intro m hm; apply Fin.ext
    change (m + 1 % k) % k = _
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : m + 1 = k := by omega
      rw [this, Nat.mod_self]
  let clampI (u : ℝ) : I :=
    ⟨max 0 (min 1 u), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (clampI u : ℝ) = u := fun u h0 h1 ↦ by
    change max 0 (min 1 u) = u
    rw [min_eq_right h1, max_eq_right h0]
  let γ : ℝ → ℂ := fun x ↦
    if hx : 0 ≤ x ∧ x < (k : ℝ) then
      α ⟨Nat.floor x, Nat.floor_lt hx.1 |>.mpr hx.2⟩ (clampI (x - (Nat.floor x : ℝ)))
    else α ⟨0, by omega⟩ 0
  have hγ_seg : ∀ (m : ℕ) (hm : m < k) (x : ℝ),
      x ∈ Icc (m : ℝ) ((m : ℝ) + 1) →
      γ x = α ⟨m, hm⟩ (clampI (x - (m : ℝ))) := by
    intro m hm x ⟨hxm, hxm1⟩
    by_cases hlt : x < (m : ℝ) + 1
    · have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg m) hxm
      have hxk : x < (k : ℝ) := lt_of_lt_of_le hlt (by exact_mod_cast hm)
      have hfl : Nat.floor x = m := Nat.floor_eq_iff hx0 |>.mpr ⟨hxm, hlt⟩
      dsimp only [γ]; split_ifs with h
      · have hr : (⟨Nat.floor x, (Nat.floor_lt h.1).mpr h.2⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext hfl
        have ht : clampI (x - (Nat.floor x : ℝ)) = clampI (x - (m : ℝ)) :=
          Subtype.ext (by simp [clampI, hfl])
        exact congr (congrArg (fun r : Fin k ↦ (α r : I → ℂ)) hr) ht
      · exact (h ⟨hx0, hxk⟩).elim
    · have hxeq : x = (m : ℝ) + 1 := le_antisymm hxm1 (not_lt.mp hlt)
      have hcl1 : clampI (x - (m : ℝ)) = 1 := Subtype.ext (by
        rw [hxeq, add_sub_cancel_left]; exact hclamp_eq 1 (by norm_num) le_rfl)
      rw [hcl1, hα_cyc ⟨m, hm⟩, hfin_add_one m hm]
      by_cases hm1 : m + 1 < k
      · have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hxk : x < (k : ℝ) := by rw [hxeq]; exact_mod_cast hm1
        have hfl : Nat.floor x = m + 1 := by
          rw [hxeq, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
        dsimp only [γ]; split_ifs with h1
        · have hr : (⟨Nat.floor x, (Nat.floor_lt h1.1).mpr h1.2⟩ : Fin k) = ⟨m + 1, hm1⟩ :=
            Fin.ext hfl
          have ht : clampI (x - (Nat.floor x : ℝ)) = 0 := Subtype.ext (by
            rw [hfl, hxeq]; push_cast; rw [sub_self]; exact hclamp_eq 0 le_rfl (by norm_num))
          exact congr (congrArg (fun r : Fin k ↦ (α r : I → ℂ)) hr) ht
        · exact (h1 ⟨hx0, hxk⟩).elim
      · have hxk : ¬ x < (k : ℝ) := by
          have : m + 1 = k := by omega
          rw [hxeq, show (m : ℝ) + 1 = (k : ℝ) by exact_mod_cast this]; exact lt_irrefl _
        dsimp only [γ]; split_ifs with h1
        · exact (hxk h1.2).elim
        · rfl
  have hcont_seg : ∀ (m : ℕ) (hm : m < k), ContinuousOn γ (Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m hm
    have hcont : Continuous (fun x : ℝ ↦ α ⟨m, hm⟩ (clampI (x - (m : ℝ)))) := by
      refine (α ⟨m, hm⟩).continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
    exact hcont.continuousOn.congr (fun x hx ↦ hγ_seg m hm x hx)
  have hcont_prefix : ∀ n : ℕ, n ≤ k → ContinuousOn γ (Icc (0 : ℝ) (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro _; rw [Nat.cast_zero, Icc_self]; exact continuousOn_singleton _ _
    | succ m ih =>
      intro hmk
      have hU : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Icc (0 : ℝ) (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
        rw [Nat.cast_succ, Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (by linarith)]
      rw [hU]
      exact (ih (by omega)).union_of_isClosed (hcont_seg m (by omega)) isClosed_Icc isClosed_Icc
  have hcont : ContinuousOn γ (Icc (0 : ℝ) (k : ℝ)) := hcont_prefix k le_rfl
  have hclosed : γ 0 = γ (k : ℝ) := by
    have h0 : γ 0 = α ⟨0, by omega⟩ 0 := by
      have := hγ_seg 0 (by omega) 0 ⟨by norm_num, by norm_num⟩
      simpa [clampI] using this
    have hk_eq : γ (k : ℝ) = α ⟨0, by omega⟩ 0 := by simp [γ]
    exact h0.trans hk_eq.symm
  have hinj : InjOn γ (Ico (0 : ℝ) (k : ℝ)) := by
    intro x hx y hy hxy
    have hfl_x : Nat.floor x < k := (Nat.floor_lt hx.1).mpr hx.2
    have hfl_y : Nat.floor y < k := (Nat.floor_lt hy.1).mpr hy.2
    let rx : Fin k := ⟨Nat.floor x, hfl_x⟩
    let ry : Fin k := ⟨Nat.floor y, hfl_y⟩
    let tx : I := clampI (x - (Nat.floor x : ℝ))
    let ty : I := clampI (y - (Nat.floor y : ℝ))
    have htx_val : (tx : ℝ) = x - (Nat.floor x : ℝ) :=
      hclamp_eq _ (sub_nonneg.mpr (Nat.floor_le hx.1))
        (by linarith [Nat.lt_floor_add_one x])
    have hty_val : (ty : ℝ) = y - (Nat.floor y : ℝ) :=
      hclamp_eq _ (sub_nonneg.mpr (Nat.floor_le hy.1))
        (by linarith [Nat.lt_floor_add_one y])
    have htx_lt1 : tx < 1 := by
      change (tx : ℝ) < 1; rw [htx_val]; linarith [Nat.lt_floor_add_one x]
    have hty_lt1 : ty < 1 := by
      change (ty : ℝ) < 1; rw [hty_val]; linarith [Nat.lt_floor_add_one y]
    have hγx : γ x = α rx tx := by simp [γ, hx.1, hx.2, rx, tx]
    have hγy : γ y = α ry ty := by simp [γ, hy.1, hy.2, ry, ty]
    have hφeq : G.edge (e rx) (orientParam (dir rx) tx) =
        G.edge (e ry) (orientParam (dir ry) ty) := by
      rw [← hφα rx tx, ← hφα ry ty, ← hγx, ← hγy, hxy]
    have hori_Ioo : ∀ (b : Bool) (t : I),
        (0 : I) < t → t < 1 → orientParam b t ∈ Ioo (0 : I) 1 := by
      intro b t ht0 ht1; cases b
      · simp only [orientParam_false]
        exact ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith [show (t : ℝ) < 1 from ht1],
          show 1 - (t : ℝ) < 1 by linarith [show (0 : ℝ) < (t : ℝ) from ht0]⟩
      · exact ⟨ht0, ht1⟩
    by_cases hrx_ry : rx = ry
    · have hfl_eq : Nat.floor x = Nat.floor y := congrArg Fin.val hrx_ry
      rw [hrx_ry] at hφeq
      have ht_eq : orientParam (dir ry) tx = orientParam (dir ry) ty :=
        (G.edge_injective (e ry)) hφeq
      have htx_ty : tx = ty := by
        cases h : dir ry <;> simp only [h, orientParam_true, orientParam_false] at ht_eq
        · exact unitInterval.symm_involutive.injective ht_eq
        · exact ht_eq
      have hv_eq := congrArg Subtype.val htx_ty
      rw [htx_val, hty_val, hfl_eq] at hv_eq; linarith
    · have hene : e rx ≠ e ry := fun h ↦ hrx_ry (he_inj h)
      by_cases htx0 : tx = 0
      · by_cases hty0 : ty = 0
        · rw [htx0, hty0] at hφeq; exact (hrx_ry (hvinj hφeq)).elim
        · have hty_pos : (0 : I) < ty := lt_of_le_of_ne ty.property.1 (Ne.symm hty0)
          exact (G.edge_open_disjoint_edge (e ry) (e rx) hene.symm
            (orientParam (dir ry) ty) (hori_Ioo _ _ hty_pos hty_lt1)
            (orientParam (dir rx) tx) hφeq.symm).elim
      · have htx_pos : (0 : I) < tx := lt_of_le_of_ne tx.property.1 (Ne.symm htx0)
        exact (G.edge_open_disjoint_edge (e rx) (e ry) hene
          (orientParam (dir rx) tx) (hori_Ioo _ _ htx_pos htx_lt1)
          (orientParam (dir ry) ty) hφeq).elim
  have himg : γ '' Icc (0 : ℝ) (k : ℝ) = Γ := by
    ext z; constructor
    · rintro ⟨x, -, rfl⟩
      change φ (γ x) ∈ K
      dsimp only [γ]; split_ifs with hlt
      · let r : Fin k := ⟨Nat.floor x, (Nat.floor_lt hlt.1).mpr hlt.2⟩
        rw [hφα r _]; exact mem_iUnion.mpr ⟨r, mem_range_self _⟩
      · rw [hφα ⟨0, by omega⟩ 0]
        exact mem_iUnion.mpr ⟨⟨0, by omega⟩, mem_range_self _⟩
    · intro hz
      obtain ⟨r, t, ht⟩ := mem_iUnion.mp hz
      let s : I := orientParam (dir r) t
      have hs_eq : orientParam (dir r) s = t := orientParam_orientParam (dir r) t
      let x : ℝ := (r.val : ℝ) + (s : ℝ)
      have hx_seg : x ∈ Icc (r.val : ℝ) ((r.val : ℝ) + 1) :=
        ⟨by linarith [s.property.1], by linarith [s.property.2]⟩
      have hx_Icc : x ∈ Icc (0 : ℝ) (k : ℝ) :=
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) r.val, s.property.1],
         by have : (r.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast r.isLt
            linarith [s.property.2]⟩
      refine ⟨x, hx_Icc, hφ.injective ?_⟩
      rw [hγ_seg r.val r.isLt x hx_seg]
      have hcl : clampI (x - (r.val : ℝ)) = s := Subtype.ext (by
        rw [show x - (r.val : ℝ) =
            (s : ℝ) by ring]; exact hclamp_eq s.val s.property.1 s.property.2)
      rw [hcl, hφα r s, hs_eq, ht]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨(isJordanCurve_iff_exists_injOn_Ico hk_pos).mpr ⟨γ, hcont, hclosed, hinj, himg⟩,
    hΓ_ball, hφΓ⟩

/-- The frontier of any face `F = connectedComponentIn G.carrierᶜ x₀` equals the union of the
closed edges in `faceEdges G F`. -/
theorem frontier_face_eq_biUnion_faceEdges
    {S : Type*} [TopologicalSpace S] [T2Space S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover) (hfid : G.FaceInDisks φ)
    (hdeg : ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3)
    {x₀ : S} (hx₀ : x₀ ∈ G.carrierᶜ)
    [DecidablePred fun e : Fin G.numEdges ↦
      G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀)] :
    frontier (connectedComponentIn G.carrierᶜ x₀) =
      ⋃ e ∈ faceEdges G (connectedComponentIn G.carrierᶜ x₀), range (G.edge e) := by
  classical
  let F := connectedComponentIn G.carrierᶜ x₀
  ext x; constructor
  · intro hx_fr
    have hx_car : x ∈ G.carrier := frontier_face_subset_carrier hφ_open hφ_cov G x₀ hx_fr
    rcases (G.mem_carrier_iff x).mp hx_car with hxV | ⟨e, t, rfl⟩
    · have hcard2 : (faceEdges G F ∩ G.incEdges x).card = 2 :=
        card_faceEdges_inter_incEdges_eq_two hφ_open hφ_cov G hcc hfid hdeg hx₀ hxV hx_fr
      obtain ⟨e, he⟩ :=
        Finset.card_pos.mp (by omega : 0 < (faceEdges G F ∩ G.incEdges x).card)
      have ⟨heF, heInc⟩ := Finset.mem_inter.mp he
      refine mem_biUnion heF ?_
      rcases (G.mem_incEdges_iff x e).mp heInc with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · by_cases ht0 : t = 0
      · have hxV : G.edge e t ∈ G.verts := ht0 ▸ (G.edge_endpoints e).1
        have hcard2 : (faceEdges G F ∩ G.incEdges (G.edge e t)).card = 2 :=
          card_faceEdges_inter_incEdges_eq_two hφ_open hφ_cov G hcc hfid hdeg hx₀ hxV hx_fr
        obtain ⟨e', he'⟩ := Finset.card_pos.mp
          (by omega : 0 < (faceEdges G F ∩ G.incEdges (G.edge e t)).card)
        have ⟨heF, heInc⟩ := Finset.mem_inter.mp he'
        refine mem_biUnion heF ?_
        rcases (G.mem_incEdges_iff _ e').mp heInc with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      · by_cases ht1 : t = 1
        · have hxV : G.edge e t ∈ G.verts := ht1 ▸ (G.edge_endpoints e).2
          have hcard2 : (faceEdges G F ∩ G.incEdges (G.edge e t)).card = 2 :=
            card_faceEdges_inter_incEdges_eq_two hφ_open hφ_cov G hcc hfid hdeg hx₀ hxV hx_fr
          obtain ⟨e', he'⟩ := Finset.card_pos.mp
            (by omega : 0 < (faceEdges G F ∩ G.incEdges (G.edge e t)).card)
          have ⟨heF, heInc⟩ := Finset.mem_inter.mp he'
          refine mem_biUnion heF ?_
          rcases (G.mem_incEdges_iff _ e').mp heInc with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · have ht_Ioo : t ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
          obtain ⟨y₁, y₂, -, -, -, hiff, hfr⟩ :=
            exists_unique_two_faces_of_edge hφ_open hφ_cov G hcc hfid e
          have heF : e ∈ faceEdges G F := by
            rw [mem_faceEdges_iff]
            rcases (hiff t ht_Ioo x₀ hx₀).mp (frontier_subset_closure hx_fr) with h1 | h2
            · change G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀)
              rw [h1]; exact (hfr (mem_range_self _)).1
            · change G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀)
              rw [h2]; exact (hfr (mem_range_self _)).2
          exact mem_biUnion heF (mem_range_self t)
  · intro hx
    obtain ⟨e, heF, hx_rng⟩ := mem_iUnion₂.mp hx
    obtain ⟨y₁, y₂, -, -, -, hiff, hfr⟩ :=
      exists_unique_two_faces_of_edge hφ_open hφ_cov G hcc hfid e
    have hmid_cl : G.edge e unitMidpoint ∈ closure F :=
      frontier_subset_closure ((mem_faceEdges_iff G F e).mp heF)
    rcases (hiff unitMidpoint unitMidpoint_mem_Ioo_fb x₀ hx₀).mp hmid_cl with h1 | h2
    · change x ∈ frontier (connectedComponentIn G.carrierᶜ x₀)
      rw [h1]; exact (hfr hx_rng).1
    · change x ∈ frontier (connectedComponentIn G.carrierᶜ x₀)
      rw [h2]; exact (hfr hx_rng).2

/-- **Polygonal face-boundary cycle theorem**: for every face
`F = connectedComponentIn G.carrierᶜ x₀` of a connected, simple embedded surface graph `G`
on a connected surface `S` with `CycleCover`, `FaceInDisks φ`, `ChartEscape φ`, and vertex
degrees in `{2, 3}`, there exist a chart `φ i`, a cycle length `k ≥ 3`, pairwise distinct
edges `e : Fin k → Fin G.numEdges` with orientations `dir : Fin k → Bool`, and a planar
Jordan curve `Γ ⊆ ball (0 : ℂ) 3` such that:
- `F = φ i '' jordanInside Γ`, `closure F = φ i '' filledHull Γ`, and `frontier F = φ i '' Γ`,
- `φ i '' Γ = ⋃ r : Fin k, range (G.edge (e r))`,
- `faceEdges G F = Finset.univ.image e`,
- consecutive edges meet cyclically at pairwise distinct vertices. -/
theorem exists_face_boundary_cycle
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hconn : IsConnected G.carrier)
    (hcc : G.CycleCover) (hfid : G.FaceInDisks φ) (hesc : G.ChartEscape φ)
    (hdeg : ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3)
    (hsimple : ∀ i j : Fin G.numEdges, i ≠ j →
      ({G.edge i 0, G.edge i 1} : Set S) ≠ {G.edge j 0, G.edge j 1})
    {x₀ : S} (hx₀ : x₀ ∈ G.carrierᶜ)
    [DecidablePred fun e : Fin G.numEdges ↦
      G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀)] :
    ∃ (i : Fin N) (k : ℕ) (_ : 3 ≤ k) (e : Fin k → Fin G.numEdges) (dir : Fin k → Bool)
      (Γ : Set ℂ),
      have _ : NeZero k := ⟨by omega⟩
      IsJordanCurve Γ ∧ Γ ⊆ ball (0 : ℂ) 3 ∧
      connectedComponentIn G.carrierᶜ x₀ = φ i '' jordanInside Γ ∧
      closure (connectedComponentIn G.carrierᶜ x₀) = φ i '' filledHull Γ ∧
      frontier (connectedComponentIn G.carrierᶜ x₀) = φ i '' Γ ∧
      φ i '' Γ = (⋃ r : Fin k, range (G.edge (e r))) ∧
      faceEdges G (connectedComponentIn G.carrierᶜ x₀) = Finset.univ.image e ∧
      Function.Injective e ∧
      (∀ r : Fin k,
        G.edge (e r) (orientParam (dir r) 1) =
        G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0)) ∧
      Function.Injective (fun r : Fin k ↦ G.edge (e r) (orientParam (dir r) 0)) := by
  classical
  let F := connectedComponentIn G.carrierᶜ x₀
  have hF_open : IsOpen F := isOpen_face_of_atlas hφ_open hφ_cov G x₀
  have hF_ne : F.Nonempty := ⟨x₀, mem_connectedComponentIn hx₀⟩
  have hfr_eq : frontier F = ⋃ e ∈ faceEdges G F, range (G.edge e) :=
    frontier_face_eq_biUnion_faceEdges hφ_open hφ_cov G hcc hfid hdeg hx₀
  have hfr_ne : (frontier F).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hF_closed : IsClosed F := by
      rw [← frontier_subset_iff_isClosed, hemp]; exact empty_subset _
    have hF_univ : F = univ :=
      (isClopen_iff.mp ⟨hF_closed, hF_open⟩).resolve_left hF_ne.ne_empty
    obtain ⟨g, hg⟩ := hconn.nonempty
    have hgF : g ∈ F := hF_univ.symm ▸ mem_univ g
    exact connectedComponentIn_subset G.carrierᶜ x₀ hgF hg
  have hE_ne : (faceEdges G F).Nonempty := by
    obtain ⟨x, hx⟩ := hfr_ne
    rw [hfr_eq] at hx
    obtain ⟨e, he, -⟩ := mem_iUnion₂.mp hx
    exact ⟨e, he⟩
  have hdeg2 : ∀ v ∈ G.verts,
      (faceEdges G F ∩ G.incEdges v).card = 0 ∨ (faceEdges G F ∩ G.incEdges v).card = 2 := by
    intro v hv
    by_cases hv_fr : v ∈ frontier F
    · exact Or.inr (card_faceEdges_inter_incEdges_eq_two
        hφ_open hφ_cov G hcc hfid hdeg hx₀ hv hv_fr)
    · left
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      have ⟨heF, heInc⟩ := Finset.mem_inter.mp he
      refine hv_fr (hfr_eq.symm ▸ mem_biUnion heF ?_)
      rcases (G.mem_incEdges_iff v e).mp heInc with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  obtain ⟨k, hk, e, dir, he_mem, he_inj, hcyc, hvinj⟩ :=
    exists_simple_cycle_of_deg_two G hsimple hE_ne hdeg2
  have _ : NeZero k := ⟨by omega⟩
  obtain ⟨i, hi_sub⟩ := hfid x₀ hx₀
  let K : Set S := ⋃ r : Fin k, range (G.edge (e r))
  have hK_fr : K ⊆ frontier F := by
    rintro x hx; obtain ⟨r, hr⟩ := mem_iUnion.mp hx
    exact hfr_eq.symm ▸ mem_biUnion (he_mem r) hr
  have hK_ball : K ⊆ φ i '' ball (0 : ℂ) 3 :=
    hK_fr.trans (frontier_subset_closure.trans hi_sub)
  have hK_car : K ⊆ G.carrier :=
    hK_fr.trans (frontier_face_subset_carrier hφ_open hφ_cov G x₀)
  obtain ⟨hΓ_J, hΓ_ball, hφΓ⟩ :=
    isJordanCurve_cycle_preimage G (hφ_open i) hk he_inj hcyc hvinj hK_ball
  let Γ : Set ℂ := φ i ⁻¹' K
  have hΓ_fill_ball : filledHull Γ ⊆ ball (0 : ℂ) 3 := by
    have henc : JordanStrictlyEncloses Γ (sphere (0 : ℂ) 3) := by
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (by norm_num)]; exact hΓ_ball
    have hsub := henc.filledHull_subset_jordanInside hΓ_J (isJordanCurve_sphere 0 (by norm_num))
    rwa [jordanInside_sphere 0 (by norm_num)] at hsub
  let U_F : Set ℂ := φ i ⁻¹' F
  have hUF_open : IsOpen U_F := hF_open.preimage (hφ_open i).continuous
  have hUF_img : φ i '' U_F = F :=
    image_preimage_eq_iff.mpr ((subset_closure.trans hi_sub).trans (image_subset_range _ _))
  have hUF_conn : IsConnected U_F := by
    refine ⟨?_, fun A B hA hB hAB ⟨zA, hzA, hA'⟩ ⟨zB, hzB, hB'⟩ ↦ ?_⟩
    · obtain ⟨z, hz, -⟩ := hUF_img.symm.subset (mem_connectedComponentIn hx₀)
      exact ⟨z, hz⟩
    · have hcov : F ⊆ φ i '' A ∪ φ i '' B := by
        rw [← hUF_img, ← image_union]; exact image_mono hAB
      obtain ⟨y, hyF, ⟨a, ha, hya⟩, ⟨b, hb, hyb⟩⟩ :=
        isPreconnected_connectedComponentIn _ _
          ((hφ_open i).isOpenMap A hA) ((hφ_open i).isOpenMap B hB) hcov
          ⟨φ i zA, hzA, ⟨zA, hA', rfl⟩⟩ ⟨φ i zB, hzB, ⟨zB, hB', rfl⟩⟩
      exact ⟨a, show φ i a ∈ F from hya ▸ hyF, ha,
        (hφ_open i).injective (hya.trans hyb.symm) ▸ hb⟩
  have hUF_disj_Γ : Disjoint U_F Γ := by
    rw [Set.disjoint_left]; intro z hzF hzΓ
    have hfr : φ i z ∈ frontier F := hK_fr hzΓ
    exact hfr.2 (hF_open.interior_eq.symm ▸ hzF)
  -- Local one-sidedness at every point `z ∈ Γ`: on the side `Ω` containing `U_F`,
  -- no point of `φ i ⁻¹' G.carrier` approaches `z`.
  have hlocal_side : ∀ (Ω : Set ℂ),
      (Ω = jordanInside Γ ∨ Ω = jordanOutside Γ) → U_F ⊆ Ω →
      ∀ z ∈ Γ, ∃ U : Set ℂ,
        IsOpen U ∧ z ∈ U ∧ Disjoint (U ∩ Ω) (φ i ⁻¹' G.carrier) := by
    intro Ω hΩ hUF_Ω z hzΓ
    have hΩ_disj : Disjoint Ω Γ := by
      rcases hΩ with rfl | rfl
      · exact disjoint_jordanInside_self Γ
      · exact Set.disjoint_left.mpr fun _ hw hΓ ↦
          (mem_jordanOutside_iff.mp hw) (subset_filledHull hΓ)
    obtain ⟨r, t, ht⟩ := mem_iUnion.mp hzΓ
    by_cases ht_Ioo : t ∈ Ioo (0 : I) 1
    · have hmem_ball : G.edge (e r) t ∈ φ i '' ball (0 : ℂ) 3 :=
        ht.symm ▸ ⟨z, hΓ_ball hzΓ, rfl⟩
      obtain ⟨a, b, W, -, -, -, -, -, -, hW_open, hW_mem, -, hW_car, -, -, -, -, -, -⟩ :=
        exists_open_edge_two_sides G (hφ_open i) (e r) ht_Ioo hmem_ball
      refine ⟨φ i ⁻¹' W, hW_open.preimage (hφ_open i).continuous,
        show φ i z ∈ W from ht ▸ hW_mem, ?_⟩
      rw [Set.disjoint_left]; rintro w ⟨hwW, hwΩ⟩ hwG
      have hw_ed : φ i w ∈ G.edge (e r) '' Ioo a b := hW_car ▸ ⟨hwW, hwG⟩
      obtain ⟨s, -, hseq⟩ := hw_ed
      have hwΓ : w ∈ Γ := show φ i w ∈ K from mem_iUnion.mpr ⟨r, s, hseq⟩
      exact Set.disjoint_left.mp hΩ_disj hwΩ hwΓ
    · have ht01 : t = 0 ∨ t = 1 := by
        by_contra hnot; push Not at hnot
        exact ht_Ioo ⟨lt_of_le_of_ne t.property.1
            (Ne.symm hnot.1), lt_of_le_of_ne t.property.2 hnot.2⟩
      have hv_mem : φ i z ∈ G.verts := by
        rcases ht01 with rfl | rfl
        · exact ht ▸ (G.edge_endpoints (e r)).1
        · exact ht ▸ (G.edge_endpoints (e r)).2
      have hv_fr : φ i z ∈ frontier F := hK_fr hzΓ
      -- Find the cycle index `s` with vertex `v = G.edge (e s) (orientParam (dir s) 0)`.
      have hs_ex : ∃ s : Fin k, G.edge (e s) (orientParam (dir s) 0) = φ i z := by
        rcases ht01 with rfl | rfl
        · cases hdir : dir r
          · refine ⟨r + 1, ?_⟩
            rw [← hcyc r, hdir, orientParam_false, unitInterval.symm_one]; exact ht
          · refine ⟨r, ?_⟩
            rw [hdir, orientParam_true]; exact ht
        · cases hdir : dir r
          · refine ⟨r, ?_⟩
            rw [hdir, orientParam_false, unitInterval.symm_zero]; exact ht
          · refine ⟨r + 1, ?_⟩
            rw [← hcyc r, hdir, orientParam_true]; exact ht
      obtain ⟨s, hs_eq⟩ := hs_ex
      have hcard2_v : (faceEdges G F ∩ G.incEdges (φ i z)).card = 2 :=
        card_faceEdges_inter_incEdges_eq_two hφ_open hφ_cov G hcc hfid hdeg hx₀ hv_mem hv_fr
      have hs_ne : s - 1 ≠ s := fun h ↦ by
        have hadd : s = s + 1 := by
          have := congrArg (· + 1) h; rwa [sub_add_cancel] at this
        have hs_val : s.val = (s.val + 1) % k := by
          have := congrArg Fin.val hadd
          change s.val = (s.val + 1 % k) % k at this
          rwa [Nat.mod_eq_of_lt (by omega : 1 < k)] at this
        by_cases hlt : s.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hs_val; omega
        · have : s.val + 1 = k := by omega
          rw [this, Nat.mod_self] at hs_val; omega
      have he_prev_inc : e (s - 1) ∈ G.incEdges (φ i z) := by
        rw [G.mem_incEdges_iff]
        have h1 : G.edge (e (s - 1)) (orientParam (dir (s - 1)) 1) = φ i z := by
          rw [hcyc (s - 1), sub_add_cancel]; exact hs_eq
        cases hdir : dir (s - 1) <;> simp only [hdir, orientParam_true, orientParam_false,
          unitInterval.symm_one] at h1
        · exact Or.inl h1
        · exact Or.inr h1
      have he_curr_inc : e s ∈ G.incEdges (φ i z) := by
        rw [G.mem_incEdges_iff]
        cases hdir : dir s <;> simp only [hdir, orientParam_true, orientParam_false,
          unitInterval.symm_zero] at hs_eq
        · exact Or.inr hs_eq
        · exact Or.inl hs_eq
      have hpair_eq : faceEdges G F ∩ G.incEdges (φ i z) = {e (s - 1), e s} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he''
          · exact Finset.mem_inter.mpr ⟨he_mem (s - 1), he_prev_inc⟩
          · rcases Finset.mem_singleton.mp he'' with rfl
            exact Finset.mem_inter.mpr ⟨he_mem s, he_curr_inc⟩
        · rw [Finset.card_pair (fun h ↦ hs_ne (he_inj h)), hcard2_v]
      refine exists_vertex_face_side_nhd hφ_open hφ_cov G hcc hfid hdeg hx₀ hΓ_J hΩ hUF_Ω
        hv_mem rfl hv_fr (hφΓ.symm ▸ hK_car) ?_ ?_
      · intro e' he'_inc he'_fr
        have he'_in : e' ∈ ({e (s - 1), e s} : Finset (Fin G.numEdges)) :=
          hpair_eq ▸ Finset.mem_inter.mpr ⟨(mem_faceEdges_iff G F e').mpr he'_fr, he'_inc⟩
        rw [hφΓ]
        rcases Finset.mem_insert.mp he'_in with rfl | he''
        · exact subset_iUnion (fun r' : Fin k ↦ range (G.edge (e r'))) (s - 1)
        · rcases Finset.mem_singleton.mp he'' with rfl
          exact subset_iUnion (fun r' : Fin k ↦ range (G.edge (e r'))) s
      · intro e' _ he'_notfr
        rw [hφΓ, Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hxK
        obtain ⟨r', u', hu'⟩ := mem_iUnion.mp hxK
        have hne : e' ≠ e r' := fun h ↦
          he'_notfr ((mem_faceEdges_iff G F (e r')).mp (he_mem r') |> (h.symm ▸ ·))
        exact G.edge_open_disjoint_edge e' (e r') hne u hu u' hu'.symm
  have hcl_Γ_closed : IsClosed (φ i '' filledHull Γ) :=
    (hΓ_J.isCompact_filledHull.image (hφ_open i).continuous).isClosed
  rcases hΓ_J.subset_jordanInside_or_jordanOutside hUF_conn.isPreconnected hUF_disj_Γ with
    hUF_in | hUF_out
  · -- Case A: `U_F ⊆ jordanInside Γ`. Show `G.carrier ∩ (φ i '' jordanInside Γ) = ∅`.
    choose U hU_open hU_mem hU_disj using fun z : Γ ↦
      hlocal_side (jordanInside Γ) (Or.inl rfl) hUF_in z.val z.property
    let V : Set S := φ i '' jordanInside Γ
    let W : Set S := (⋃ z : Γ, φ i '' U z) ∪ (φ i '' filledHull Γ)ᶜ
    have hV_open : IsOpen V := (hφ_open i).isOpenMap _ hΓ_J.isOpen_jordanInside
    have hW_open : IsOpen W :=
      (isOpen_iUnion fun z : Γ ↦ (hφ_open i).isOpenMap _ (hU_open z)).union
        hcl_Γ_closed.isOpen_compl
    have hcov : G.carrier ⊆ V ∪ W := by
      intro x _
      by_cases hfill : x ∈ φ i '' filledHull Γ
      · obtain ⟨w, hw_fill, rfl⟩ := hfill
        by_cases hwΓ : w ∈ Γ
        · exact Or.inr (Or.inl (mem_iUnion.mpr
            ⟨⟨w, hwΓ⟩, ⟨w, hU_mem ⟨w, hwΓ⟩, rfl⟩⟩))
        · exact Or.inl ⟨w, mem_jordanInside_iff.mpr ⟨hw_fill, hwΓ⟩, rfl⟩
      · exact Or.inr (Or.inr hfill)
    have hVW_disj : ¬ (G.carrier ∩ (V ∩ W)).Nonempty := by
      rintro ⟨x, hxG, ⟨w, hw_in, rfl⟩, hW⟩
      rcases hW with hU_u | hnot_fill
      · obtain ⟨z, ⟨u, huU, hueq⟩⟩ := mem_iUnion.mp hU_u
        have hwU : w ∈ U z := (hφ_open i).injective hueq ▸ huU
        exact Set.disjoint_left.mp (hU_disj z) ⟨hwU, hw_in⟩ hxG
      · exact hnot_fill ⟨w, jordanInside_subset_filledHull Γ hw_in, rfl⟩
    have hW_ne : (G.carrier ∩ W).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hΓ_J.nonempty
      exact ⟨φ i z₀, hK_car hz₀,
        Or.inl (mem_iUnion.mpr
          ⟨⟨z₀, hz₀⟩, ⟨z₀, hU_mem ⟨z₀, hz₀⟩, rfl⟩⟩)⟩
    have hV_emp : G.carrier ∩ V = ∅ := by
      by_contra hne
      have hV_ne : (G.carrier ∩ V).Nonempty := ne_empty_iff_nonempty.mp hne
      exact hVW_disj (hconn.isPreconnected V W hV_open hW_open hcov hV_ne hW_ne)
    have hV_sub_compl : V ⊆ G.carrierᶜ := fun x hxV hxG ↦
      Set.eq_empty_iff_forall_notMem.mp hV_emp x ⟨hxG, hxV⟩
    have hV_conn : IsPreconnected V :=
      (hΓ_J.isConnected_jordanInside.image _ (hφ_open i).continuous.continuousOn).isPreconnected
    have hx₀_V : x₀ ∈ V := by
      obtain ⟨z₀, hz₀_UF, hz₀_eq⟩ := hUF_img.symm.subset (mem_connectedComponentIn hx₀)
      exact ⟨z₀, hUF_in hz₀_UF, hz₀_eq⟩
    have hF_eq : F = V := by
      refine Subset.antisymm ?_ (hV_conn.subset_connectedComponentIn hx₀_V hV_sub_compl)
      rw [← hUF_img]; exact image_mono hUF_in
    have hclF_eq : closure F = φ i '' filledHull Γ := by
      rw [hF_eq]
      refine Subset.antisymm
        (closure_minimal (image_mono (jordanInside_subset_filledHull Γ)) hcl_Γ_closed) ?_
      rw [← hΓ_J.closure_jordanInside]
      exact image_closure_subset_closure_image (hφ_open i).continuous
    have hfrF_eq : frontier F = φ i '' Γ := by
      rw [frontier, hF_open.interior_eq, hclF_eq, hF_eq,
        ← image_sdiff (hφ_open i).injective]
      congr 1
      ext z; simp only [Set.mem_sdiff, mem_jordanInside_iff]
      constructor
      · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨h1, hnot⟩
      · intro hΓ; exact ⟨subset_filledHull hΓ, fun h ↦ h.2 hΓ⟩
    have hFE_eq : faceEdges G F = Finset.univ.image e := by
      ext e'; rw [Finset.mem_image, mem_faceEdges_iff, hfrF_eq, hφΓ]
      constructor
      · intro hmid
        obtain ⟨r, t, ht⟩ := mem_iUnion.mp hmid
        refine ⟨r, Finset.mem_univ r, ?_⟩
        by_contra hne
        exact G.edge_open_disjoint_edge e' (e r) (Ne.symm hne)
          unitMidpoint unitMidpoint_mem_Ioo_fb t ht.symm
      · rintro ⟨r, -, rfl⟩
        exact mem_iUnion.mpr ⟨r, mem_range_self unitMidpoint⟩
    exact ⟨i, k, hk, e, dir, Γ, hΓ_J, hΓ_ball, hF_eq, hclF_eq, hfrF_eq, hφΓ,
      hFE_eq, he_inj, hcyc, hvinj⟩
  · -- Case B: `U_F ⊆ jordanOutside Γ` contradicts connectedness of `G.carrier` + `ChartEscape`.
    exfalso
    choose U hU_open hU_mem hU_disj using fun z : Γ ↦
      hlocal_side (jordanOutside Γ) (Or.inr rfl) hUF_out z.val z.property
    let V : Set S := φ i '' (jordanInside Γ ∪ ⋃ z : Γ, U z)
    let W : Set S := (φ i '' filledHull Γ)ᶜ
    have hV_open : IsOpen V := (hφ_open i).isOpenMap _
      (hΓ_J.isOpen_jordanInside.union (isOpen_iUnion fun z : Γ ↦ hU_open z))
    have hW_open : IsOpen W := hcl_Γ_closed.isOpen_compl
    have hcov : G.carrier ⊆ V ∪ W := by
      intro x _
      by_cases hfill : x ∈ φ i '' filledHull Γ
      · obtain ⟨w, hw_fill, rfl⟩ := hfill
        by_cases hwΓ : w ∈ Γ
        · exact Or.inl
            ⟨w, Or.inr (mem_iUnion.mpr ⟨⟨w, hwΓ⟩, hU_mem ⟨w, hwΓ⟩⟩), rfl⟩
        · exact Or.inl ⟨w, Or.inl (mem_jordanInside_iff.mpr ⟨hw_fill, hwΓ⟩), rfl⟩
      · exact Or.inr hfill
    have hV_ne : (G.carrier ∩ V).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hΓ_J.nonempty
      exact ⟨φ i z₀, hK_car hz₀,
        ⟨z₀, Or.inr (mem_iUnion.mpr
          ⟨⟨z₀, hz₀⟩, hU_mem ⟨z₀, hz₀⟩⟩), rfl⟩⟩
    have hW_ne : (G.carrier ∩ W).Nonempty := by
      obtain ⟨C_out, hC_car, hC_J, hC_disj⟩ := hesc i
      obtain ⟨x_out, hx_out⟩ := hC_J.nonempty
      refine ⟨x_out, hC_car hx_out, fun hfill ↦ ?_⟩
      obtain ⟨w, hw_fill, rfl⟩ := hfill
      exact Set.disjoint_left.mp hC_disj hx_out
        ⟨w, ball_subset_closedBall (hΓ_fill_ball hw_fill), rfl⟩
    obtain ⟨x, hxG, ⟨w, hwV, rfl⟩, hxW⟩ :=
      hconn.isPreconnected V W hV_open hW_open hcov hV_ne hW_ne
    have hw_not_fill : w ∉ filledHull Γ := fun h ↦ hxW ⟨w, h, rfl⟩
    rcases hwV with hw_in | hw_u
    · exact hw_not_fill (jordanInside_subset_filledHull Γ hw_in)
    · obtain ⟨z, hwU⟩ := mem_iUnion.mp hw_u
      exact Set.disjoint_left.mp (hU_disj z) ⟨hwU, mem_jordanOutside_iff.mpr hw_not_fill⟩ hxG

end FaceBoundary

end TopologicalSpace
