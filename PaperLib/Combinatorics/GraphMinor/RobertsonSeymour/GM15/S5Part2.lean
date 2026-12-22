/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.TangleLemmas
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialExists
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialFacts
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ForestRegions
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S4c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S5b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S3
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Epstein
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

/-!
Part 2 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w
variable {α : Type u} {β : Type v}

/-- For any `k : ℕ`, `frontier (atomZone H d z k)` is contained in `H.U` and every point `y` on it
lies in an atom `a_y ∈ H.A` with `k ≤ d z a_y + 2` and `d z a_y ≤ k + 3`. -/
theorem frontier_atomZone_subset_U
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {z : Set S} (k : ℕ)
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (hMetric : HasTangleMetric H θ T d) (hz : z ∈ H.A) :
    ∀ y ∈ frontier (atomZone H d z k),
      y ∈ H.U ∧ ∀ a_y ∈ H.A, y ∈ a_y → k ≤ d z a_y + 2 ∧ d z a_y ≤ k + 3 := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨_, _, _, _, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  have hd_inc := atom_closure_dist_le_three hS hMetric
  have hfin_gt : {b ∈ H.A | k < d z b}.Finite := (finite_A hS H).subset fun _ h => h.1
  have hCompl : (atomZone H d z k)ᶜ = ⋃ b ∈ {b ∈ H.A | k < d z b}, b := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
    obtain ⟨b, hb, hxb⟩ := exists_atom_of_point H x
    rw [mem_atomZone_iff_of_mem_atom hb hxb, not_le]
    exact ⟨fun hlt => ⟨b, ⟨hb, hlt⟩, hxb⟩,
      fun ⟨b', ⟨hb', hlt⟩, hxb'⟩ => atom_eq_of_mem hb hb' hxb hxb' ▸ hlt⟩
  intro y ⟨hy_cl, hy_not_int⟩
  have hy_cl_compl : y ∈ closure (atomZone H d z k)ᶜ := by rwa [closure_compl]
  rw [hCompl, hfin_gt.closure_biUnion] at hy_cl_compl
  obtain ⟨b, ⟨hb, hgt⟩, hyb⟩ := mem_iUnion₂.mp hy_cl_compl
  have hle1 := (closure_atomZone_props hS hConn hMetric hz y hy_cl).2
  refine ⟨?_, fun a_y ha_y hy_ay => ⟨?_, hle1 a_y ha_y hy_ay⟩⟩
  · by_contra hyU
    obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem hyU
    have hrA : r ∈ H.A := Or.inr hr
    by_cases hle : d z r ≤ k
    · have hr_sub : r ⊆ atomZone H d z k := fun x hx => ⟨r, hrA, hle, hx⟩
      exact hy_not_int (mem_interior.mpr ⟨r, hr_sub, region_isOpen hr, hyr⟩)
    · have hr_disj : Disjoint r (atomZone H d z k) :=
        Set.disjoint_left.mpr fun x hx hZ => hle ((mem_atomZone_iff_of_mem_atom hrA hx).mp hZ)
      exact Set.disjoint_left.mp hr_disj
        (mem_closure_iff.mp hy_cl r (region_isOpen hr) hyr).choose_spec.1
        (mem_closure_iff.mp hy_cl r (region_isOpen hr) hyr).choose_spec.2
  · have hinc : d a_y b ≤ 3 := hd_inc a_y ha_y b hb ⟨y, hy_ay, hyb⟩
    have htri := hd_tri z hz a_y ha_y b hb
    omega

/-- When `lam < θ`, `atomZone H d z lam` is preconnected. -/
theorem isPreconnected_atomZone
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ lam : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {z : Set S}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (hMetric : HasTangleMetric H θ T d) (hz : z ∈ H.A) (hlam : lam < θ) :
    IsPreconnected (atomZone H d z lam) := by
  obtain ⟨_, hd_refl, _, _, _, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨_, K, ins, hK, hins, hd⟩ := hMetric
  obtain ⟨τ, hτz⟩ := atom_nonempty hz
  have hpiece : ∀ a ∈ H.A, d z a ≤ lam →
      ∃ C : Set S, IsPreconnected C ∧ τ ∈ C ∧ a ⊆ C ∧ C ⊆ atomZone H d z lam := by
    intro a ha hle
    by_cases hza : z = a
    · subst hza
      exact ⟨z, atom_isPreconnected hz, hτz, Subset.rfl, fun x hx => ⟨z, hz, hle, hx⟩⟩
    · have htm_lt : tangleMetric H K ins θ z a < θ := by
        rw [← hd z hz a ha]
        omega
      obtain ⟨u, W, z', a', hz', ha', hW_lt, hW_len, hz_sub, ha_sub⟩ :=
        exists_walk_of_tangleMetric_lt hK.2.1 ins hza htm_lt
      rw [← hd z hz a ha] at hW_len
      obtain ⟨_, hW_pre⟩ := isClosed_and_isPreconnected_insWalk hins W hW_lt
      obtain ⟨σz, hσz, hσzW⟩ := (GM14.theorem_3_1_proof hS hK hins hz' W hW_lt).mp hz_sub
      obtain ⟨σa, hσa, hσaW⟩ := (GM14.theorem_3_1_proof hS hK hins ha' W hW_lt).mp ha_sub
      have hW_sub_Z : insWalk ins K W ⊆ atomZone H d z lam := by
        intro x hxW
        obtain ⟨b, hb, hxb⟩ := exists_atom_of_point H x
        obtain ⟨b', hb'⟩ := exists_correspondingAtom hK.2.1 hb
        have hb'_sub : b' ⊆ insWalk ins K W :=
          (GM14.theorem_3_1_proof hS hK hins hb' W hW_lt).mpr ⟨x, hxb, hxW⟩
        have hle2 := two_mul_tangleMetric_le_of_walk hK.2.1 ins θ hz' hb' W hW_lt hz_sub hb'_sub
        rw [← hd z hz b hb] at hle2
        exact ⟨b, hb, by omega, hxb⟩
      have hzw_pre : IsPreconnected (z ∪ insWalk ins K W) :=
        (atom_isPreconnected hz).union' ⟨σz, hσz, hσzW⟩ hW_pre
      have hzaw_pre : IsPreconnected (z ∪ insWalk ins K W ∪ a) :=
        hzw_pre.union' ⟨σa, Or.inr hσaW, hσa⟩ (atom_isPreconnected ha)
      refine ⟨z ∪ insWalk ins K W ∪ a, hzaw_pre, Or.inl (Or.inl hτz), subset_union_right, ?_⟩
      refine union_subset (union_subset ?_ hW_sub_Z) (fun x hx => ⟨a, ha, hle, hx⟩)
      exact fun x hx => ⟨z, hz, by rw [hd_refl z hz]; exact Nat.zero_le _, hx⟩
  choose! C hC_pre hτC haC hCZ using hpiece
  have hEq : atomZone H d z lam = ⋃ a ∈ {a ∈ H.A | d z a ≤ lam}, C a := by
    apply Subset.antisymm
    · rintro x ⟨a, ha, hle, hxa⟩
      exact mem_iUnion₂.mpr ⟨a, ⟨ha, hle⟩, haC a ha hle hxa⟩
    · exact iUnion₂_subset fun a ⟨ha, hle⟩ => hCZ a ha hle
  rw [hEq]
  exact isPreconnected_biUnion_of_mem (x₀ := τ) (fun a ⟨ha, hle⟩ => hτC a ha hle)
    (fun a ⟨ha, hle⟩ => hC_pre a ha hle)

/-- When `6 ≤ lam`, there is a region `r ∈ H.R` with `closure r ⊆ atomZone H d z lam`. -/
theorem exists_region_closure_subset_atomZone
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {θ lam : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {z : Set S}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (hMetric : HasTangleMetric H θ T d) (hz : z ∈ H.A) (hlam : 6 ≤ lam) :
    ∃ r ∈ H.R, closure r ⊆ atomZone H d z lam := by
  obtain ⟨_, _, _, hd_symm, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  have hd_inc := atom_closure_dist_le_three hS hMetric
  obtain ⟨σ, hσz⟩ := atom_nonempty hz
  obtain ⟨r, hr, hσr⟩ := exists_region_closure_mem_of_closedSurface hS H σ
  have hrA : r ∈ H.A := Or.inr hr
  have hdr : d z r ≤ 3 := hd_inc z hz r hrA ⟨σ, hσz, hσr⟩
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨a_y, ha_y, hy_ay⟩ := exists_atom_of_point H y
  have h1 : d a_y r ≤ 3 := hd_inc a_y ha_y r hrA ⟨y, hy_ay, hy⟩
  have h2 : d r a_y = d a_y r := hd_symm r hrA a_y ha_y
  have htri := hd_tri z hz r hrA a_y ha_y
  exact ⟨a_y, ha_y, by omega, hy_ay⟩

/-- If `r ∈ Γ.R` is a region of `Γ` and `Γ'` is a drawing with `Disjoint r Γ'.U` and
`closure r \ r ⊆ Γ'.U`, then `r ∈ Γ'.R`. -/
theorem mem_R_of_disjoint_U_of_frontier_subset {S : Type w} [TopologicalSpace S]
    [LocallyConnectedSpace S] {Γ Γ' : Drawing S} {r : Set S}
    (hr : r ∈ Γ.R) (hdisj : Disjoint r Γ'.U) (hbd : closure r \ r ⊆ Γ'.U) :
    r ∈ Γ'.R := by
  obtain ⟨x, hxr⟩ := region_nonempty hr
  have hxU' : x ∉ Γ'.U := disjoint_left.mp hdisj hxr
  refine (GM11.mem_R_iff _).mpr ⟨x, hxU', subset_antisymm ?_ ?_⟩
  · exact (region_isPreconnected hr).subset_connectedComponentIn hxr
      fun y hy => ⟨mem_univ _, disjoint_left.mp hdisj hy⟩
  · have hcov : connectedComponentIn (univ \ Γ'.U) x ⊆ r ∪ (closure r)ᶜ := by
      intro y hy
      by_cases hyc : y ∈ closure r
      · refine Or.inl ?_
        by_contra hyr
        exact (connectedComponentIn_subset _ _ hy).2 (hbd ⟨hyc, hyr⟩)
      · exact Or.inr hyc
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (region_isOpen hr)
      isClosed_closure.isOpen_compl ?_ hcov ⟨x, mem_connectedComponentIn ⟨mem_univ _, hxU'⟩, hxr⟩
    exact disjoint_left.mpr fun y hy h => h (subset_closure hy)

/-- A simple walk drawing `walkDrawing P W` (`W.IsSimple`) contains no circuit subdrawing. -/
theorem not_isCircuit_subdrawing_walkDrawing {S : Type w} [TopologicalSpace S] [T2Space S]
    (P : Drawing S) {u v : S} {W : GraphWalk P.toGraph u v} (hW : W.IsSimple)
    {C : Drawing S} (hC : C.IsCircuit) (hCs : C.IsSubdrawing (walkDrawing P W)) : False := by
  induction W with
  | @nil a ha =>
    obtain ⟨e, heC⟩ := GM11.IsCircuit.E_nonempty hC
    have heW : e ∈ (walkDrawing P (.nil ha)).E := hCs.2 heC
    rw [GM11.walkDrawing_E] at heW
    simp at heW
  | @cons a w b e hlink r ih =>
    have hnd := List.nodup_cons.mp hW
    have ha_not : a ∉ r.support := hnd.1
    have hr_sim : r.IsSimple := hnd.2
    have haw : a ≠ w := fun hEq => ha_not (hEq ▸ r.start_mem_support)
    have hends_r : ∀ f ∈ r.edges, a ∉ closure f ∩ P.V := by
      intro f hf ha_f
      have hfP : f ∈ P.E :=
        (GM11.walkDrawing_isSubdrawing P r).2 (by rw [GM11.walkDrawing_E]; exact hf)
      obtain ⟨x, y, hxy⟩ := (P.toGraph.edge_mem_iff_exists_isLink f).mp hfP
      rw [hxy.2.2.2] at ha_f
      rcases ha_f with rfl | hEq
      · exact ha_not (r.left_mem_support_of_mem_edges hf hxy)
      · rw [mem_singleton_iff.mp hEq] at ha_not
        exact ha_not (r.left_mem_support_of_mem_edges hf hxy.symm)
    by_cases heC : e ∈ C.E
    · have hCP : C.IsSubdrawing P := hCs.trans (GM11.walkDrawing_isSubdrawing P (.cons hlink r))
      have haCV : a ∈ C.V := by
        have : a ∈ closure e ∩ C.V := by
          rw [hCP.closure_inter_V heC, hlink.2.2.2]; simp
        exact this.2
      obtain ⟨W_C, hWC_circ, hWC_pos, hCV, hCE⟩ := GM11.exists_walk_at hC haCV
      cases W_C with
      | nil _ => simp at hWC_pos
      | @cons _ u₁ _ f₁ hl₁ r₁ =>
        have hf₁C : f₁ ∈ C.E := hl₁.1
        have hf₁W : f₁ = e ∨ f₁ ∈ r.edges := by
          have := hCs.2 hf₁C
          rwa [GM11.walkDrawing_E, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons] at this
        have ha_f₁ : a ∈ closure f₁ ∩ P.V := by
          rw [← hCP.closure_inter_V hf₁C, hl₁.2.2.2]; simp
        have hf₁_eq : f₁ = e := hf₁W.resolve_right fun hfr => hends_r f₁ hfr ha_f₁
        have hu₁_eq : u₁ = w := by
          have hpair : ({a, u₁} : Set S) = {a, w} := by
            rw [← hl₁.2.2.2, hCP.closure_inter_V hf₁C, hf₁_eq, hlink.2.2.2]
          have : u₁ ∈ ({a, w} : Set S) := hpair ▸ Or.inr rfl
          rcases this with rfl | hEq
          · exfalso
            have hw_mem : w ∈ ({u₁, u₁} : Set S) := hpair.symm ▸ Or.inr rfl
            simp only [pair_eq_singleton, mem_singleton_iff] at hw_mem
            exact haw hw_mem.symm
          · exact mem_singleton_iff.mp hEq
        have hr₁_rev_pos : 0 < r₁.reverse.length := by
          rw [GraphWalk.length_reverse]
          cases r₁ with
          | nil _ => exact (haw hu₁_eq).elim
          | cons _ _ => simp
        generalize hrev : r₁.reverse = R₁
        cases R₁ with
        | nil _ => rw [hrev] at hr₁_rev_pos; simp at hr₁_rev_pos
        | @cons _ u₂ _ f₂ hl₂ r₂ =>
          have hf₂_r₁ : f₂ ∈ r₁.edges := by
            have : f₂ ∈ r₁.reverse.edges := by rw [hrev]; exact List.mem_cons_self
            rwa [GraphWalk.edges_reverse, List.mem_reverse] at this
          have hf₂C : f₂ ∈ C.E := hl₂.1
          have hf₂W : f₂ = e ∨ f₂ ∈ r.edges := by
            have := hCs.2 hf₂C
            rwa [GM11.walkDrawing_E, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons] at this
          have ha_f₂ : a ∈ closure f₂ ∩ P.V := by
            rw [← hCP.closure_inter_V hf₂C, hl₂.2.2.2]; simp
          have hf₂_eq : f₂ = e := hf₂W.resolve_right fun hfr => hends_r f₂ hfr ha_f₂
          have hnd_ed := (List.nodup_cons.mp hWC_circ.2).1
          exact hnd_ed (hf₁_eq.trans hf₂_eq.symm ▸ hf₂_r₁)
    · refine ih hr_sim ⟨fun x hxC => ?_, fun f hfC => ?_⟩
      · obtain ⟨W_x, _, hWx_pos, _, _⟩ := GM11.exists_walk_at hC hxC
        cases W_x with
        | nil _ => simp at hWx_pos
        | @cons _ _ _ f hl _ =>
          have hfC : f ∈ C.E := hl.1
          have hfW : f = e ∨ f ∈ r.edges := by
            have := hCs.2 hfC
            rwa [GM11.walkDrawing_E, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons] at this
          have hfr : f ∈ r.edges := hfW.resolve_left fun hEq => heC (hEq ▸ hfC)
          have hCP : C.IsSubdrawing P := hCs.trans (GM11.walkDrawing_isSubdrawing P (.cons hlink r))
          have hx_f : x ∈ closure f ∩ P.V := by
            rw [← hCP.closure_inter_V hfC, hl.2.2.2]; simp
          have hx_ne_a : x ≠ a := fun hEq => hends_r f hfr (hEq ▸ hx_f)
          have hxW : x = a ∨ x ∈ r.support := by
            have := hCs.1 hxC
            rwa [GM11.walkDrawing_V, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons] at this
          rw [GM11.walkDrawing_V]
          exact hxW.resolve_left hx_ne_a
      · have hfW : f = e ∨ f ∈ r.edges := by
          have := hCs.2 hfC
          rwa [GM11.walkDrawing_E, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons] at this
        rw [GM11.walkDrawing_E]
        exact hfW.resolve_left fun hEq => heC (hEq ▸ hfC)

/-- For any dial `Δ` of `F, Γ` with `F ∩ Γ.U ⊆ Γ.V`, `Γ.interSet Δ` contains no circuit
subdrawing. -/
theorem not_isCircuit_subdrawing_of_isDial {S : Type w} [TopologicalSpace S] [T2Space S]
    {Γ : Drawing S} {F Δ : Set S} (hU : F ∩ Γ.U ⊆ Γ.V) (hDial : IsDial Γ F Δ)
    {C : Drawing S} (hC : C.IsCircuit) (hCs : C.IsSubdrawing (Γ.interSet Δ)) : False := by
  rcases hDial.2.2 with hsub | ⟨u, v, _, _, hPath⟩
  · obtain ⟨e, heC⟩ := GM11.IsCircuit.E_nonempty hC
    have heΔ : e ∈ (Γ.interSet Δ).E := hCs.2 heC
    rw [Drawing.interSet, Drawing.span_E] at heΔ
    have he_pair : e ∈ Γ.E ∧ e ⊆ Δ := heΔ.1
    obtain ⟨_, hdV, heU, ⟨x, hxe⟩⟩ := GM11.PaintingOrDrawing.edge_props (Γ := .drawing Γ) he_pair.1
    exact Set.disjoint_left.mp hdV hxe (hU ⟨hsub ⟨he_pair.2 hxe, heU hxe⟩, heU hxe⟩)
  · let P := Γ.interSet Δ
    obtain ⟨W, hW, hPV, hPE⟩ := hPath
    have hEq : P = walkDrawing P W :=
      Drawing.ext_of_V_E (hPV.trans (GM11.walkDrawing_V P W).symm)
        (hPE.trans (GM11.walkDrawing_E P W).symm)
    exact not_isCircuit_subdrawing_walkDrawing P hW hC (hEq ▸ hCs)

/-- In a drawing `Γ` on a connected closed surface `S`, no dial `Δ` for an `O`-arc `F` (with
`F ∩ Γ.U ⊆ Γ.V`) can contain `closure r` for any region `r ∈ Γ.R`. -/
theorem not_closure_region_subset_of_isDial {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {Γ : Drawing S} {F Δ : Set S}
    (hF : IsOArc F) (hU : F ∩ Γ.U ⊆ Γ.V) (hDial : IsDial Γ F Δ)
    {r : Set S} (hr : r ∈ Γ.R) : ¬ (closure r ⊆ Δ) := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  intro hsub_r
  have hr_mem : r ∈ (Γ.interSet Δ).R := by
    have hSub : (Γ.interSet Δ).IsSubdrawing Γ := Drawing.span_isSubdrawing Γ _ _
    refine mem_R_of_disjoint_U_of_frontier_subset hr
      (Set.disjoint_left.mpr fun x hxr hxU => region_subset hr hxr (hSub.U_subset hxU)) ?_
    rintro x ⟨hxr_cl, hxr⟩
    have hxU : x ∈ Γ.U := by
      rcases GM11.closure_region_subset hr hxr_cl with h | h
      · exact (hxr h).elim
      · exact h
    by_cases hxV : x ∈ Γ.V
    · refine (Γ.interSet Δ).V_subset_U ?_
      rw [Drawing.interSet, Drawing.span_V, Drawing.spanV]
      exact Or.inl ⟨⟨hxV, hsub_r hxr_cl⟩, hxV⟩
    · obtain ⟨e, he, hxe⟩ := Γ.exists_edge_of_mem hxU hxV
      have he_r : e ⊆ closure r :=
        GM11.edge_subset_closure_of_incident hS he hr ⟨x, hxe, hxr_cl⟩
      have heΔ : e ∈ (Γ.interSet Δ).E := by
        rw [Drawing.interSet, Drawing.span_E]
        exact ⟨⟨he, he_r.trans hsub_r⟩, he⟩
      exact (heΔ.2.1 hxe).1
  have hCompl_ne : Δᶜ.Nonempty := by
    by_contra hEmp
    have hΔ_univ : Δ = univ := eq_univ_iff_forall.mpr fun x =>
      by_contra fun hx => hEmp ⟨x, hx⟩
    obtain ⟨φ⟩ := hF
    have hxF : (φ 1).val ∈ F := (φ 1).property
    have hx_bd : (φ 1).val ∈ subBd Δ := hDial.2.1.symm ▸ hxF
    rw [hΔ_univ, subBd, Set.sdiff_self, closure_empty, inter_empty] at hx_bd
    exact hx_bd
  obtain ⟨y, hy_out, hy_notU⟩ :=
    GM11.exists_notMem_U (Γ := Γ.interSet Δ) hS
      hDial.1.isClosed.isOpen_compl hCompl_ne
  obtain ⟨r_out, hr_out, hy_rout⟩ := exists_region_of_notMem hy_notU
  have hr_ne : r ≠ r_out := by
    rintro rfl
    exact hy_out (hsub_r (subset_closure hy_rout))
  exact hr_ne (GM11.region_eq_of_noCircuit hS (Γ := Γ.interSet Δ)
    (fun C hC hCs => not_isCircuit_subdrawing_of_isDial hU hDial hC hCs) hr_mem hr_out)

/-- In any drawing `Γ` on a `T1Space`, for every edge `e ∈ Γ.E`, `closure e ∩ Γ.V = closure e \
e`. -/
@[nolint unusedArguments] theorem closure_inter_V_eq_diff {S : Type w} [TopologicalSpace S]
    [T1Space S]
    (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) :
    closure e ∩ Γ.V = closure e \ e := by
  ext x
  have h := Set.ext_iff.mp (Γ.closure_diff_V he) x
  simp only [mem_inter_iff, mem_sdiff] at h ⊢
  exact ⟨fun ⟨hx, hv⟩ => ⟨hx, fun hxe => (h.mpr hxe).2 hv⟩,
    fun ⟨hx, hnot⟩ => ⟨hx, by_contra fun hv => hnot (h.mp ⟨hx, hv⟩)⟩⟩

/-- In a 2-cell drawing `Γ` on a connected closed surface `S` with `Γ.E.Nonempty`, every vertex
`v ∈ Γ.V` lies in the closure of some edge `e ∈ Γ.E` (`Γ` has no isolated vertices). -/
theorem exists_edge_closure_mem_of_twoCell {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {Γ : Drawing S}
    (h2cell : (PaintingOrDrawing.drawing Γ).IsTwoCell) (hE : Γ.E.Nonempty)
    {v : S} (hv : v ∈ Γ.V) :
    ∃ e ∈ Γ.E, v ∈ closure e := by
  obtain ⟨e₀, he₀⟩ := hE
  have hu₀_ex : (closure e₀ ∩ Γ.V).Nonempty := by
    rcases Γ.edge_cond e₀ he₀ with ⟨x, y, _, hcl, _⟩ | ⟨x, hcl, _⟩
    · rw [hcl]; exact ⟨x, Or.inl rfl⟩
    · rw [hcl]; exact ⟨x, rfl⟩
  obtain ⟨u₀, hu₀_cl, hu₀_V⟩ := hu₀_ex
  by_cases hvu : v = u₀
  · subst hvu; exact ⟨e₀, he₀, hu₀_cl⟩
  · obtain ⟨W⟩ := twoCell_toGraph_connected hS h2cell ⟨e₀, he₀⟩ hv hu₀_V
    cases W with
    | nil _ => exact (hvu rfl).elim
    | @cons _ w _ e hlink _ =>
      refine ⟨e, hlink.1, ?_⟩
      have : v ∈ closure e ∩ Γ.V := by rw [hlink.2.2.2]; exact Or.inl rfl
      exact this.1

/-- Helper lemma for `unionDrawing`: the arc components of `(Γ₁.U ∪ Γ₂.U) \ (Γ₁.V ∪ Γ₂.V)` are
`Γ₁.E ∪ Γ₂.E` when `Γ₁` and `Γ₂` only meet at `Γ₁.V ∩ Γ₂.V`. -/
@[nolint unusedArguments] theorem arcComponentsIn_union {S : Type w} [TopologicalSpace S]
    [T1Space S]
    (Γ₁ Γ₂ : Drawing S)
    (h1 : ∀ e₁ ∈ Γ₁.E, closure e₁ ∩ Γ₂.V ⊆ Γ₁.V)
    (h2 : ∀ e₂ ∈ Γ₂.E, closure e₂ ∩ Γ₁.V ⊆ Γ₂.V)
    (h3 : ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, closure e₁ ∩ closure e₂ ⊆ Γ₁.V ∩ Γ₂.V) :
    arcComponentsIn ((Γ₁.U ∪ Γ₂.U) \ (Γ₁.V ∪ Γ₂.V)) = Γ₁.E ∪ Γ₂.E := by
  have hdiff : (Γ₁.U ∪ Γ₂.U) \ (Γ₁.V ∪ Γ₂.V) = ⋃₀ (Γ₁.E ∪ Γ₂.E) := by
    ext x
    simp only [mem_sdiff, mem_union, not_or, mem_sUnion]
    constructor
    · rintro ⟨hx₁ | hx₂, hnot₁, hnot₂⟩
      · obtain ⟨e, he, hxe⟩ := Γ₁.exists_edge_of_mem hx₁ hnot₁
        exact ⟨e, Or.inl he, hxe⟩
      · obtain ⟨e, he, hxe⟩ := Γ₂.exists_edge_of_mem hx₂ hnot₂
        exact ⟨e, Or.inr he, hxe⟩
    · rintro ⟨e, he₁ | he₂, hxe⟩
      · have hxU : x ∈ Γ₁.U \ Γ₁.V := he₁.2.1 hxe
        refine ⟨Or.inl hxU.1, hxU.2, fun hxV₂ => hxU.2 (h1 e he₁ ⟨subset_closure hxe, hxV₂⟩)⟩
      · have hxU : x ∈ Γ₂.U \ Γ₂.V := he₂.2.1 hxe
        refine ⟨Or.inr hxU.1, fun hxV₁ => hxU.2 (h2 e he₂ ⟨subset_closure hxe, hxV₁⟩), hxU.2⟩
  have hpre : ∀ {D : Set S}, IsPreconnected D → D ⊆ ⋃₀ (Γ₁.E ∪ Γ₂.E) →
      ∀ {e : Set S}, e ∈ Γ₁.E ∪ Γ₂.E → ∀ {x : S}, x ∈ D → x ∈ e → D ⊆ e := by
    intro D hD hDsub e he x hxD hxe
    have hfin : (Γ₁.E ∪ Γ₂.E).Finite := Γ₁.finite_edges.union Γ₂.finite_edges
    set B : Set S := ⋃ f ∈ (Γ₁.E ∪ Γ₂.E) \ {e}, closure f
    have hBcl : IsClosed B :=
      (hfin.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure
    have hcover : D ⊆ closure e ∪ B := by
      intro y hy
      obtain ⟨f, hf, hyf⟩ := hDsub hy
      by_cases hfe : f = e
      · exact Or.inl (subset_closure (hfe ▸ hyf))
      · exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfe⟩, subset_closure hyf⟩)
    have hnotV : ∀ y ∈ D, y ∉ Γ₁.V ∪ Γ₂.V := by
      intro y hy
      have hy_diff : y ∈ (Γ₁.U ∪ Γ₂.U) \ (Γ₁.V ∪ Γ₂.V) := hdiff.symm ▸ hDsub hy
      exact hy_diff.2
    have hdisj : ∀ y ∈ D, y ∈ closure e → y ∉ B := by
      intro y hy hye hyB
      obtain ⟨f, ⟨hf, hfe⟩, hyf⟩ := mem_iUnion₂.mp hyB
      have hy_notV := hnotV y hy
      rcases he with he₁ | he₂ <;> rcases hf with hf₁ | hf₂
      · have h1' : y ∈ e := by
          rw [← Γ₁.closure_diff_V he₁]; exact ⟨hye, fun h => hy_notV (Or.inl h)⟩
        have h2' : y ∈ f := by
          rw [← Γ₁.closure_diff_V hf₁]; exact ⟨hyf, fun h => hy_notV (Or.inl h)⟩
        exact hfe (Γ₁.edge_eq_of_mem hf₁ he₁ h2' h1')
      · exact hy_notV (Or.inl (h3 e he₁ f hf₂ ⟨hye, hyf⟩).1)
      · exact hy_notV (Or.inl (h3 f hf₁ e he₂ ⟨hyf, hye⟩).1)
      · have h1' : y ∈ e := by
          rw [← Γ₂.closure_diff_V he₂]; exact ⟨hye, fun h => hy_notV (Or.inr h)⟩
        have h2' : y ∈ f := by
          rw [← Γ₂.closure_diff_V hf₂]; exact ⟨hyf, fun h => hy_notV (Or.inr h)⟩
        exact hfe (Γ₂.edge_eq_of_mem hf₂ he₂ h2' h1')
    have hnone : ¬ (D ∩ B).Nonempty := by
      intro hne
      obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.mp hD _ _ isClosed_closure hBcl
        hcover ⟨x, hxD, subset_closure hxe⟩ hne
      exact hdisj y hy hyA hyB
    intro y hy
    have hyA : y ∈ closure e := (hcover hy).resolve_right fun hyB => hnone ⟨y, hy, hyB⟩
    have hy_notV := hnotV y hy
    rcases he with he₁ | he₂
    · rw [← Γ₁.closure_diff_V he₁]; exact ⟨hyA, fun h => hy_notV (Or.inl h)⟩
    · rw [← Γ₂.closure_diff_V he₂]; exact ⟨hyA, fun h => hy_notV (Or.inr h)⟩
  rw [hdiff]
  ext C
  constructor
  · rintro ⟨⟨x, hx⟩, hsub, hconn, hmax⟩
    obtain ⟨e, he, hxe⟩ := hsub hx
    have hCe : C ⊆ e := hpre hconn.isConnected.isPreconnected hsub he hx hxe
    have he_path : IsPathConnected e := by
      rcases he with he₁ | he₂
      · exact he₁.2.2.1
      · exact he₂.2.2.1
    have : e = C := hmax e (subset_sUnion_of_mem he) he_path hCe
    exact this ▸ he
  · intro he
    rcases he with he₁ | he₂
    · refine ⟨he₁.1, subset_sUnion_of_mem (Or.inl he₁), he₁.2.2.1,
        fun D hD hconn heD => ?_⟩
      obtain ⟨x, hx⟩ := he₁.1
      exact (hpre hconn.isConnected.isPreconnected hD (Or.inl he₁) (heD hx) hx).antisymm heD
    · refine ⟨he₂.1, subset_sUnion_of_mem (Or.inr he₂), he₂.2.2.1,
        fun D hD hconn heD => ?_⟩
      obtain ⟨x, hx⟩ := he₂.1
      exact (hpre hconn.isConnected.isPreconnected hD (Or.inr he₂) (heD hx) hx).antisymm heD

/-- Union of two drawings `Γ₁` and `Γ₂` on a `T1Space` whose edges only meet each other's vertices
in `Γ₁.V ∩ Γ₂.V` and whose edge closures only meet in `Γ₁.V ∩ Γ₂.V`. -/
def unionDrawing {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ₁ Γ₂ : Drawing S)
    (h1 : ∀ e₁ ∈ Γ₁.E, closure e₁ ∩ Γ₂.V ⊆ Γ₁.V)
    (h2 : ∀ e₂ ∈ Γ₂.E, closure e₂ ∩ Γ₁.V ⊆ Γ₂.V)
    (h3 : ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, closure e₁ ∩ closure e₂ ⊆ Γ₁.V ∩ Γ₂.V) :
    Drawing S where
  U := Γ₁.U ∪ Γ₂.U
  V := Γ₁.V ∪ Γ₂.V
  V_subset_U := union_subset_union Γ₁.V_subset_U Γ₂.V_subset_U
  isClosed_U := Γ₁.isClosed_U.union Γ₂.isClosed_U
  finite_V := Γ₁.finite_V.union Γ₂.finite_V
  finite_edges := by
    rw [arcComponentsIn_union Γ₁ Γ₂ h1 h2 h3]
    exact Γ₁.finite_edges.union Γ₂.finite_edges
  edge_cond := by
    intro e he
    rw [arcComponentsIn_union Γ₁ Γ₂ h1 h2 h3] at he
    have hcl_inter : closure e ∩ (Γ₁.V ∪ Γ₂.V) = closure e \ e := by
      rcases he with he₁ | he₂
      · rw [← closure_inter_V_eq_diff Γ₁ he₁]
        ext x
        simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.elim id fun hV₂ => h1 e he₁ ⟨hx, hV₂⟩⟩,
          fun ⟨hx, h⟩ => ⟨hx, Or.inl h⟩⟩
      · rw [← closure_inter_V_eq_diff Γ₂ he₂]
        ext x
        simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.elim (fun hV₁ => h2 e he₂ ⟨hx, hV₁⟩) id⟩,
          fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩
    rw [hcl_inter]
    rcases he with he₁ | he₂
    · rw [← closure_inter_V_eq_diff Γ₁ he₁]
      exact Γ₁.edge_cond e he₁
    · rw [← closure_inter_V_eq_diff Γ₂ he₂]
      exact Γ₂.edge_cond e he₂

@[simp]
theorem unionDrawing_U {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ₁ Γ₂ : Drawing S)
    (h1 : ∀ e₁ ∈ Γ₁.E, closure e₁ ∩ Γ₂.V ⊆ Γ₁.V)
    (h2 : ∀ e₂ ∈ Γ₂.E, closure e₂ ∩ Γ₁.V ⊆ Γ₂.V)
    (h3 : ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, closure e₁ ∩ closure e₂ ⊆ Γ₁.V ∩ Γ₂.V) :
    (unionDrawing Γ₁ Γ₂ h1 h2 h3).U = Γ₁.U ∪ Γ₂.U := rfl

@[simp]
theorem unionDrawing_V {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ₁ Γ₂ : Drawing S)
    (h1 : ∀ e₁ ∈ Γ₁.E, closure e₁ ∩ Γ₂.V ⊆ Γ₁.V)
    (h2 : ∀ e₂ ∈ Γ₂.E, closure e₂ ∩ Γ₁.V ⊆ Γ₂.V)
    (h3 : ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, closure e₁ ∩ closure e₂ ⊆ Γ₁.V ∩ Γ₂.V) :
    (unionDrawing Γ₁ Γ₂ h1 h2 h3).V = Γ₁.V ∪ Γ₂.V := rfl

@[simp]
theorem unionDrawing_E {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ₁ Γ₂ : Drawing S)
    (h1 : ∀ e₁ ∈ Γ₁.E, closure e₁ ∩ Γ₂.V ⊆ Γ₁.V)
    (h2 : ∀ e₂ ∈ Γ₂.E, closure e₂ ∩ Γ₁.V ⊆ Γ₂.V)
    (h3 : ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, closure e₁ ∩ closure e₂ ⊆ Γ₁.V ∩ Γ₂.V) :
    (unionDrawing Γ₁ Γ₂ h1 h2 h3).E = Γ₁.E ∪ Γ₂.E :=
  arcComponentsIn_union Γ₁ Γ₂ h1 h2 h3

theorem isSubdrawing_left_unionDrawing {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ₁ Γ₂ : Drawing S)
    (h1 : ∀ e₁ ∈ Γ₁.E, closure e₁ ∩ Γ₂.V ⊆ Γ₁.V)
    (h2 : ∀ e₂ ∈ Γ₂.E, closure e₂ ∩ Γ₁.V ⊆ Γ₂.V)
    (h3 : ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, closure e₁ ∩ closure e₂ ⊆ Γ₁.V ∩ Γ₂.V) :
    Γ₁.IsSubdrawing (unionDrawing Γ₁ Γ₂ h1 h2 h3) :=
  ⟨subset_union_left, by rw [unionDrawing_E]; exact subset_union_left⟩

theorem isSubdrawing_right_unionDrawing {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ₁ Γ₂ : Drawing S)
    (h1 : ∀ e₁ ∈ Γ₁.E, closure e₁ ∩ Γ₂.V ⊆ Γ₁.V)
    (h2 : ∀ e₂ ∈ Γ₂.E, closure e₂ ∩ Γ₁.V ⊆ Γ₂.V)
    (h3 : ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, closure e₁ ∩ closure e₂ ⊆ Γ₁.V ∩ Γ₂.V) :
    Γ₂.IsSubdrawing (unionDrawing Γ₁ Γ₂ h1 h2 h3) :=
  ⟨subset_union_right, by rw [unionDrawing_E]; exact subset_union_right⟩

/-- If every atom in `Γ₁.A \ Γ₂.A` is contained in `Z`, then every atom in `Γ₂.A \ Γ₁.A` is also
contained in `Z`. -/
theorem atom_subset_of_compl_subset {S : Type w} [TopologicalSpace S]
    {Γ₁ Γ₂ : Drawing S} {Z : Set S}
    (hZ : ∀ a ∈ Γ₁.A, a ∉ Γ₂.A → a ⊆ Z) :
    ∀ a' ∈ Γ₂.A, a' ∉ Γ₁.A → a' ⊆ Z := by
  intro a' ha' hnot σ hσ
  obtain ⟨a, ha, hσa⟩ := exists_atom_of_point Γ₁ σ
  by_cases ha₂ : a ∈ Γ₂.A
  · exact (hnot (atom_eq_of_mem ha' ha₂ hσ hσa ▸ ha)).elim
  · exact hZ a ha ha₂ hσa

/-- Dichotomy for atoms, vertices, and edges of `H` and `H'` relative to `atomZone H d z lam` under
`IsRearrangedWithin`. -/
theorem IsRearrangedWithin.atomZone_dichotomy {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' : Drawing S} {η : SpanEmbedding H G} {η' : SpanEmbedding H' G}
    {θ_star θ lam : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' : Set S → Set S → ℕ} {z : Set S}
    (hRearr : IsRearrangedWithin G H H' η η' θ_star θ lam T_star T T' d d' z) :
    let Z := atomZone H d z lam
    (∀ a ∈ H.A, (d z a ≤ lam ∧ a ⊆ Z) ∨ (lam < d z a ∧ Disjoint a Z ∧ a ∈ H'.A)) ∧
    (∀ a' ∈ H'.A, a' ⊆ Z ∨ (Disjoint a' Z ∧ a' ∈ H.A ∧ lam < d z a')) ∧
    (∀ v ∈ H.V, (d z {v} ≤ lam ∧ v ∈ Z) ∨
      (lam < d z {v} ∧ v ∉ Z ∧ v ∈ H'.V ∧ η'.vMap v = η.vMap v)) ∧
    (∀ v' ∈ H'.V, v' ∈ Z ∨ (v' ∉ Z ∧ v' ∈ H.V ∧ lam < d z {v'} ∧ η'.vMap v' = η.vMap v')) ∧
    (∀ e ∈ H.E, (d z e ≤ lam ∧ e ⊆ Z) ∨
      (lam < d z e ∧ Disjoint e Z ∧ e ∈ H'.E ∧ η'.eMap e = η.eMap e)) ∧
    (∀ e' ∈ H'.E, e' ⊆ Z ∨ (Disjoint e' Z ∧ e' ∈ H.E ∧ lam < d z e' ∧ η'.eMap e' = η.eMap e')) := by
  have hS : IsClosedSurface S :=
    ⟨hRearr.isSpan.isSurface.1, hRearr.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hRearr.isSpan.bd_empty x hx⟩
  have : ConnectedSpace S := hRearr.isSpan.isConnected
  obtain ⟨hA₁, hA₂⟩ := atom_subset_or_disjoint_atomZone (d := d) (z := z)
      (lam := lam) hRearr.atom_mem
  refine ⟨hA₁, hA₂, fun v hv => ?_, fun v' hv' => ?_, fun e he => ?_, fun e' he' => ?_⟩
  · rcases hA₁ {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩)) with ⟨hle, hsub⟩ | ⟨hlt, hdisj, _⟩
    · exact Or.inl ⟨hle, hsub rfl⟩
    · obtain ⟨hv', heq⟩ := hRearr.vMap_eq v hv hlt
      exact Or.inr ⟨hlt, fun hvZ => Set.disjoint_left.mp hdisj rfl hvZ, hv', heq⟩
  · rcases hA₂ {v'} (Or.inl (Or.inl ⟨v', hv', rfl⟩)) with hsub | ⟨hdisj, ha, hlt⟩
    · exact Or.inl (hsub rfl)
    · have hvH : v' ∈ H.V := vertex_mem_V_of_mem_A hS hv' ha
      obtain ⟨_, heq⟩ := hRearr.vMap_eq v' hvH hlt
      exact Or.inr ⟨fun hvZ => Set.disjoint_left.mp hdisj rfl hvZ, hvH, hlt, heq⟩
  · rcases hA₁ e (Or.inl (Or.inr he)) with ⟨hle, hsub⟩ | ⟨hlt, hdisj, _⟩
    · exact Or.inl ⟨hle, hsub⟩
    · obtain ⟨he', heq⟩ := hRearr.eMap_eq e he hlt
      exact Or.inr ⟨hlt, hdisj, he', heq⟩
  · rcases hA₂ e' (Or.inl (Or.inr he')) with hsub | ⟨hdisj, ha, hlt⟩
    · exact Or.inl hsub
    · have heH : e' ∈ H.E := edge_mem_E_of_mem_A hS he' ha
      obtain ⟨_, heq⟩ := hRearr.eMap_eq e' heH hlt
      exact Or.inr ⟨hdisj, heH, hlt, heq⟩

/-- Claims (3), (4), (5), (6) of Graph Minors XV, (5.2) (pages 130–131), together with distance
bounds on `closure Z₁` and `closure Z₂`. -/
theorem lemma_5_2_claims_3_to_6
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' H'' : Drawing S}
    {η : SpanEmbedding H G} {η' : SpanEmbedding H' G} {η'' : SpanEmbedding H'' G}
    {θ_star θ lam lam₁ lam₂ μ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' T'' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' d'' : Set S → Set S → ℕ} {z₁ z₂ z₃ : Set S} {τ : S}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hθ_lt : 4 * lam + 2 < θ)
    (hlam₁ : 4 ≤ lam₁) (hlam₂ : 4 ≤ lam₂)
    (hlam : 6 * lam₁ + 5 * lam₂ + 3 * μ + 4 ≤ lam)
    (hRearr₁ : IsRearrangedWithin G H H' η η' θ_star θ lam₁ T_star T T' d d' z₁)
    (hRearr₂ : IsRearrangedWithin G H' H'' η' η'' θ_star (θ - (4 * lam₁ + 2)) lam₂ T_star T' T'' d'
        d'' z₂)
    (hStep₂ : IsMuSteppedSpan G H'' η'' d'' μ)
    (hτz₂ : τ ∈ z₂) (hz₃ : z₃ ∈ H.A) (hτz₃ : τ ∈ z₃) :
    let Z₁ := atomZone H d z₁ lam₁
    let Z₂ := atomZone H' d' z₂ lam₂
    lam - lam₁ < d z₁ z₃ ∧
    (∀ σ₁ ∈ Z₁, lam - 2 * lam₁ < pointDist H d τ σ₁ ∧
      lam - 6 * lam₁ - 2 < pointDist H' d' τ σ₁) ∧
    (∀ σ₂ ∈ Z₂, pointDist H d τ σ₂ ≤ pointDist H' d' τ σ₂ ∧
      pointDist H' d' τ σ₂ ≤ lam₂) ∧
    (∀ σ₁ ∈ Z₁, ∀ σ₂ ∈ Z₂, lam - 2 * lam₁ - lam₂ < pointDist H d σ₁ σ₂) ∧
    (∀ x₁ ∈ closure Z₁, ∀ x₂ ∈ closure Z₂,
      lam - 2 * lam₁ - lam₂ - 6 < pointDist H d x₁ x₂) ∧
    Disjoint (closure Z₁) (closure Z₂) ∧
    z₂ = z₃ := by
  intro Z₁ Z₂
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have hMetric : HasTangleMetric H θ T d := hRearr₁.isCompression.hasMetric
  have hMetric' : HasTangleMetric H' (θ - (4 * lam₁ + 2)) T' d' := hRearr₁.isCompression.hasMetric'
  have hMetric'' : HasTangleMetric H'' (θ - (4 * lam₁ + 2) - (4 * lam₂ + 2)) T'' d'' :=
    hRearr₂.isCompression.hasMetric'
  obtain ⟨_, hd_refl, hd_le_θ, hd_symm, hd_tri, hd_inc⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨_, hd'_refl, hd'_le_θ', hd'_symm, hd'_tri, _⟩ :=
    gm11_theorem_9_1 H' (θ - (4 * lam₁ + 2)) T' d' hS hConn hMetric'
  have hord := hFlat.order_ge
  -- Claim (3): `lam - lam₁ < d z₁ z₃`
  have hClaim3 : lam - lam₁ < d z₁ z₃ := by
    by_contra hle_not
    have hle_z : d z₁ z₃ ≤ lam - lam₁ := Nat.le_of_not_lt hle_not
    let θ₀ := θ - (4 * lam + 2)
    let T₀ := GM10.truncation T'' θ₀
    have h1_θ₀ : 1 ≤ θ₀ := by dsimp [θ₀]; omega
    have hle_θ₀ : θ₀ ≤ θ - (4 * lam₁ + 2) - (4 * lam₂ + 2) := by dsimp [θ₀]; omega
    obtain ⟨d₀, hM₀, hd₀_eq, hpt₀_eq⟩ :=
      hasTangleMetric_truncation_of_hasTangleMetric hMetric'' h1_θ₀ hle_θ₀
    have hRearr₀ : IsRearrangedWithin G H H'' η η'' θ_star θ lam T_star T T₀ d d₀ z₃ := by
      refine ⟨hz₃, hFlat.isSpan, hRearr₂.isSpan'.truncation h1_θ₀ hle_θ₀, ?_, ?_, ?_, ?_⟩
      · intro a ha hlt
        have htri := hd_tri z₃ hz₃ z₁ hRearr₁.z_mem a ha
        have hsym := hd_symm z₃ hz₃ z₁ hRearr₁.z_mem
        have hlt₁ : lam₁ < d z₁ a := by omega
        have ha' : a ∈ H'.A := hRearr₁.atom_mem a ha hlt₁
        obtain ⟨σ, hσa⟩ := atom_nonempty ha
        have hpt_H : pointDist H d τ σ = d z₃ a := pointDist_eq_of_mem_atom hz₃ ha hτz₃ hσa
        have hpt_H' : pointDist H' d' τ σ = d' z₂ a :=
          pointDist_eq_of_mem_atom hRearr₂.z_mem ha' hτz₂ hσa
        have hcomp₁ := hRearr₁.isCompression.dist_le τ σ
        have hlt₂ : lam₂ < d' z₂ a := by omega
        exact hRearr₂.atom_mem a ha' hlt₂
      · intro v hv hlt
        have ha : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hv, rfl⟩)
        have htri := hd_tri z₃ hz₃ z₁ hRearr₁.z_mem {v} ha
        have hsym := hd_symm z₃ hz₃ z₁ hRearr₁.z_mem
        have hlt₁ : lam₁ < d z₁ {v} := by omega
        obtain ⟨hv', hv_eq₁⟩ := hRearr₁.vMap_eq v hv hlt₁
        have ha' : ({v} : Set S) ∈ H'.A := Or.inl (Or.inl ⟨v, hv', rfl⟩)
        have hpt_H : pointDist H d τ v = d z₃ {v} := pointDist_eq_of_mem_atom hz₃ ha hτz₃ rfl
        have hpt_H' : pointDist H' d' τ v = d' z₂ {v} :=
          pointDist_eq_of_mem_atom hRearr₂.z_mem ha' hτz₂ rfl
        have hcomp₁ := hRearr₁.isCompression.dist_le τ v
        have hlt₂ : lam₂ < d' z₂ {v} := by omega
        obtain ⟨hv'', hv_eq₂⟩ := hRearr₂.vMap_eq v hv' hlt₂
        exact ⟨hv'', hv_eq₂.trans hv_eq₁⟩
      · intro e he hlt
        have ha : e ∈ H.A := Or.inl (Or.inr he)
        have htri := hd_tri z₃ hz₃ z₁ hRearr₁.z_mem e ha
        have hsym := hd_symm z₃ hz₃ z₁ hRearr₁.z_mem
        have hlt₁ : lam₁ < d z₁ e := by omega
        obtain ⟨he', he_eq₁⟩ := hRearr₁.eMap_eq e he hlt₁
        have ha' : e ∈ H'.A := Or.inl (Or.inr he')
        obtain ⟨σ, hσe⟩ := he.1
        have hpt_H : pointDist H d τ σ = d z₃ e := pointDist_eq_of_mem_atom hz₃ ha hτz₃ hσe
        have hpt_H' : pointDist H' d' τ σ = d' z₂ e :=
          pointDist_eq_of_mem_atom hRearr₂.z_mem ha' hτz₂ hσe
        have hcomp₁ := hRearr₁.isCompression.dist_le τ σ
        have hlt₂ : lam₂ < d' z₂ e := by omega
        obtain ⟨he'', he_eq₂⟩ := hRearr₂.eMap_eq e he' hlt₂
        exact ⟨he'', he_eq₂.trans he_eq₁⟩
      · refine ⟨by omega, hMetric, hM₀, fun σ₁ σ₂ => ?_⟩
        obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
        obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
        have hle_θ : pointDist H d σ₁ σ₂ ≤ θ := by
          rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂]
          exact hd_le_θ a₁ ha₁ a₂ ha₂
        have h1 := hRearr₁.isCompression.dist_le σ₁ σ₂
        have h2 := hRearr₂.isCompression.dist_le σ₁ σ₂
        rw [hpt₀_eq σ₁ σ₂]
        omega
    obtain ⟨P, u, v, hu, hv, hP, hdist⟩ := hStep₂
    have hdist₀ : μ ≤ d₀ {u} {v} := by
      rw [hd₀_eq {u} (Or.inl (Or.inl ⟨u, hu, rfl⟩)) {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩))]
      omega
    exact hFlat.no_stepped_rearrangement hRearr₀ ⟨P, u, v, hu, hv, hP, hdist₀⟩
  -- Claim (4): for all `σ₁ ∈ Z₁`, `lam - 2 * lam₁ < pointDist H d τ σ₁` and `lam - 6 * lam₁ - 2 <
  -- pointDist H' d' τ σ₁`
  have hClaim4 : ∀ σ₁ ∈ Z₁, lam - 2 * lam₁ < pointDist H d τ σ₁ ∧
      lam - 6 * lam₁ - 2 < pointDist H' d' τ σ₁ := by
    rintro σ₁ ⟨a₁, ha₁, hle₁, hσ₁⟩
    have hpt : pointDist H d τ σ₁ = d z₃ a₁ := pointDist_eq_of_mem_atom hz₃ ha₁ hτz₃ hσ₁
    have htri := hd_tri z₁ hRearr₁.z_mem a₁ ha₁ z₃ hz₃
    have hsym := hd_symm a₁ ha₁ z₃ hz₃
    have hcomp₁ := hRearr₁.isCompression.dist_le τ σ₁
    exact ⟨by omega, by omega⟩
  -- Claim (5): for all `σ₂ ∈ Z₂`, `pointDist H d τ σ₂ ≤ pointDist H' d' τ σ₂ ≤ lam₂`
  have hClaim5 : ∀ σ₂ ∈ Z₂, pointDist H d τ σ₂ ≤ pointDist H' d' τ σ₂ ∧
      pointDist H' d' τ σ₂ ≤ lam₂ := by
    rintro σ₂ ⟨a₂', ha₂', hle₂, hσ₂⟩
    have hpt' : pointDist H' d' τ σ₂ = d' z₂ a₂' :=
      pointDist_eq_of_mem_atom hRearr₂.z_mem ha₂' hτz₂ hσ₂
    have hle_lam₂ : pointDist H' d' τ σ₂ ≤ lam₂ := by omega
    have hZ₁_sub : ∀ a' ∈ H'.A, a' ∉ H.A → a' ⊆ Z₁ := by
      intro a' ha' hnot
      rcases hRearr₁.atomZone_dichotomy.2.1 a' ha' with hsub | ⟨_, haH, _⟩
      · exact hsub
      · exact (hnot haH).elim
    have hltZ₁ : ∀ σ₁ ∈ Z₁, pointDist H' d' τ σ₂ < pointDist H' d' τ σ₁ := by
      intro σ₁ hσ₁
      have := (hClaim4 σ₁ hσ₁).2
      omega
    have hle_H := theorem_4_2_proof H' H Z₁ (θ - (4 * lam₁ + 2)) θ (4 * lam₁ + 2) T' T d' d τ σ₂
      hS hConn hMetric' hMetric hZ₁_sub (Or.inr hRearr₁.isCompression) hltZ₁ (by omega)
    exact ⟨hle_H, hle_lam₂⟩
  -- Claim (6): for all `σ₁ ∈ Z₁, σ₂ ∈ Z₂`, `lam - 2 * lam₁ - lam₂ < pointDist H d σ₁ σ₂`
  have hClaim6 : ∀ σ₁ ∈ Z₁, ∀ σ₂ ∈ Z₂, lam - 2 * lam₁ - lam₂ < pointDist H d σ₁ σ₂ := by
    intro σ₁ hσ₁ σ₂ hσ₂
    obtain ⟨a₁, ha₁, hle₁, hσ₁_a⟩ := hσ₁
    obtain ⟨a₂, ha₂, hσ₂_a⟩ := exists_atom_of_point H σ₂
    have hpt_12 : pointDist H d σ₁ σ₂ = d a₁ a₂ := pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁_a hσ₂_a
    have hpt_τ2 : pointDist H d τ σ₂ = d z₃ a₂ := pointDist_eq_of_mem_atom hz₃ ha₂ hτz₃ hσ₂_a
    have h5 := hClaim5 σ₂ hσ₂
    have htri₁ := hd_tri z₁ hRearr₁.z_mem a₁ ha₁ a₂ ha₂
    have htri₂ := hd_tri z₁ hRearr₁.z_mem a₂ ha₂ z₃ hz₃
    have hsym₂ := hd_symm z₃ hz₃ a₂ ha₂
    omega
  -- Closure distance bound
  have hClosureDist : ∀ x₁ ∈ closure Z₁, ∀ x₂ ∈ closure Z₂,
      lam - 2 * lam₁ - lam₂ - 6 < pointDist H d x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨σ₁, hσ₁Z₁, hle_x₁⟩ :=
      (closure_atomZone_props hS hConn hMetric hRearr₁.z_mem x₁ hx₁).1
    have hfin₂ : {a' ∈ H'.A | d' z₂ a' ≤ lam₂}.Finite := (finite_A hS H').subset fun _ h => h.1
    have hEq₂ : Z₂ = ⋃ a' ∈ {a' ∈ H'.A | d' z₂ a' ≤ lam₂}, a' := by
      ext x; simp [Z₂, atomZone, and_assoc]
    have hx₂' : x₂ ∈ ⋃ a' ∈ {a' ∈ H'.A | d' z₂ a' ≤ lam₂}, closure a' := by
      rwa [← hfin₂.closure_biUnion, ← hEq₂]
    obtain ⟨b', ⟨hb', hle_b'⟩, hx₂_b'⟩ := mem_iUnion₂.mp hx₂'
    obtain ⟨σ₂, hσ₂_b'⟩ := atom_nonempty hb'
    have hσ₂Z₂ : σ₂ ∈ Z₂ := ⟨b', hb', hle_b', hσ₂_b'⟩
    obtain ⟨a_x₁, ha_x₁, hx₁_a⟩ := exists_atom_of_point H x₁
    obtain ⟨a_σ₁, ha_σ₁, hσ₁_a⟩ := exists_atom_of_point H σ₁
    obtain ⟨a_x₂, ha_x₂, hx₂_a⟩ := exists_atom_of_point H x₂
    obtain ⟨a_σ₂, ha_σ₂, hσ₂_a⟩ := exists_atom_of_point H σ₂
    -- Since `σ₂ ∈ b' ∈ H'.A` and `σ₂ ∈ Z₂`, `b'` cannot be in `Z₁` (by `hClaim6`), so `b' ∈ H.A`!
    have hb'_H : b' ∈ H.A := by
      rcases hRearr₁.atomZone_dichotomy.2.1 b' hb' with hsub | ⟨_, haH, _⟩
      · exfalso
        have hσ₂Z₁ : σ₂ ∈ Z₁ := hsub hσ₂_b'
        have h6 := hClaim6 σ₂ hσ₂Z₁ σ₂ hσ₂Z₂
        rw [pointDist_eq_of_mem_atom ha_σ₂ ha_σ₂ hσ₂_a hσ₂_a, hd_refl a_σ₂ ha_σ₂] at h6
        omega
      · exact haH
    have hb'_eq : a_σ₂ = b' := atom_eq_of_mem ha_σ₂ hb'_H hσ₂_a hσ₂_b'
    have hinc₂ : d a_x₂ a_σ₂ ≤ 3 :=
      atom_closure_dist_le_three hS hMetric a_x₂ ha_x₂ a_σ₂ ha_σ₂ ⟨x₂, hx₂_a, hb'_eq ▸ hx₂_b'⟩
    have h6 := hClaim6 σ₁ hσ₁Z₁ σ₂ hσ₂Z₂
    rw [pointDist_eq_of_mem_atom ha_σ₁ ha_σ₂ hσ₁_a hσ₂_a] at h6
    rw [pointDist_eq_of_mem_atom ha_σ₁ ha_x₁ hσ₁_a hx₁_a] at hle_x₁
    rw [pointDist_eq_of_mem_atom ha_x₁ ha_x₂ hx₁_a hx₂_a]
    have htri₁ := hd_tri a_σ₁ ha_σ₁ a_x₁ ha_x₁ a_x₂ ha_x₂
    have htri₂ := hd_tri a_σ₁ ha_σ₁ a_x₂ ha_x₂ a_σ₂ ha_σ₂
    omega
  have hDisj : Disjoint (closure Z₁) (closure Z₂) := by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨a, ha, hxa⟩ := exists_atom_of_point H x
    have hlt := hClosureDist x hx₁ x hx₂
    rw [pointDist_eq_of_mem_atom ha ha hxa hxa, hd_refl a ha] at hlt
    omega
  have hz₂_eq : z₂ = z₃ := by
    have hz₂_Z₂ : z₂ ⊆ Z₂ := fun x hx => ⟨z₂, hRearr₂.z_mem,
        by rw [hd'_refl z₂ hRearr₂.z_mem]; omega, hx⟩
    rcases hRearr₁.atomZone_dichotomy.2.1 z₂ hRearr₂.z_mem with hsub | ⟨_, haH, _⟩
    · exfalso
      exact Set.disjoint_left.mp hDisj (subset_closure (hsub hτz₂)) (subset_closure (hz₂_Z₂ hτz₂))
    · exact atom_eq_of_mem haH hz₃ hτz₂ hτz₃
  exact ⟨hClaim3, hClaim4, hClaim5, hClaim6, hClosureDist, hDisj, hz₂_eq⟩

/-- Claim (10) of Graph Minors XV, (5.2) (page 132):
With `S₁ = {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4}` and
`S₂ = {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4}`, there is no walk in `G` from
`η.vMap '' S₁` to `η.vMap '' S₂` whose vertices in `V(η.imageGraph)` all belong to
`η.vMap '' S₁ ∪ η.vMap '' S₂`. -/
theorem no_walk_between_S₁_S₂
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ lam lam₁ lam₂ μ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {Z₁ Z₂ : Set S}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hMetric : HasTangleMetric H θ T d)
    (hθ_lt : 4 * lam + 2 < θ)
    (hlam₁ : 4 ≤ lam₁) (hlam₂ : 4 ≤ lam₂)
    (hlam : 6 * lam₁ + 5 * lam₂ + 3 * μ + 4 ≤ lam)
    (hClaim6 : ∀ σ₁ ∈ Z₁, ∀ σ₂ ∈ Z₂, lam - 2 * lam₁ - lam₂ < pointDist H d σ₁ σ₂)
    {a b : α} (W : GraphWalk G a b)
    (ha : a ∈ η.vMap '' {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4})
    (hb : b ∈ η.vMap '' {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4})
    (hW_V : ∀ w ∈ W.support, w ∈ V(η.imageGraph) →
      w ∈ η.vMap '' {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4} ∪
        η.vMap '' {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4}) :
    False := by
  let S₁ : Set S := {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4}
  let S₂ : Set S := {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4}
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨_, _, _, hd_symm, hd_tri, _, hd_inc_e⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  have hdist_S : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, max μ 4 < d {s₁} {s₂} := by
    rintro s₁ ⟨hs₁V, σ₁, hσ₁Z₁, hle₁⟩ s₂ ⟨hs₂V, σ₂, hσ₂Z₂, hle₂⟩
    obtain ⟨a₁, ha₁, hσ₁a₁⟩ := exists_atom_of_point H σ₁
    obtain ⟨a₂, ha₂, hσ₂a₂⟩ := exists_atom_of_point H σ₂
    have hs₁A : ({s₁} : Set S) ∈ H.A := Or.inl (Or.inl ⟨s₁, hs₁V, rfl⟩)
    have hs₂A : ({s₂} : Set S) ∈ H.A := Or.inl (Or.inl ⟨s₂, hs₂V, rfl⟩)
    have h6 := hClaim6 σ₁ hσ₁Z₁ σ₂ hσ₂Z₂
    rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁a₁ hσ₂a₂] at h6
    rw [pointDist_eq_of_mem_atom ha₁ hs₁A hσ₁a₁ rfl] at hle₁
    rw [pointDist_eq_of_mem_atom ha₂ hs₂A hσ₂a₂ rfl] at hle₂
    have htri₁ := hd_tri a₁ ha₁ {s₁} hs₁A a₂ ha₂
    have htri₂ := hd_tri {s₁} hs₁A {s₂} hs₂A a₂ ha₂
    have hsym₂ := hd_symm {s₂} hs₂A a₂ ha₂
    omega
  obtain ⟨W_sim, hW_sim, hW_sub, _⟩ := exists_isSimple_subwalk W
  obtain ⟨y₂, W₁, _, hy₂S₂, rfl, hfirst₂⟩ :=
    exists_first_append_of_mem_set W_sim (X := η.vMap '' S₂) ⟨b, W_sim.end_mem_support, hb⟩
  have hW₁_sim : W₁.IsSimple := (isSimple_of_append hW_sim).1
  have hW₁_rev_sim : W₁.reverse.IsSimple := by
    unfold GraphWalk.IsSimple at hW₁_sim ⊢
    rwa [GraphWalk.support_reverse, List.nodup_reverse]
  obtain ⟨y₁, W₂_rev, _, hy₁S₁, hrev_eq, hfirst₁⟩ :=
    exists_first_append_of_mem_set W₁.reverse (X := η.vMap '' S₁)
      ⟨a, by rw [GraphWalk.support_reverse, List.mem_reverse]; exact W₁.start_mem_support, ha⟩
  have hW₂_rev_sim : W₂_rev.IsSimple := (GM09.isSimple_of_append (hrev_eq ▸ hW₁_rev_sim)).1
  let W₀ : GraphWalk G y₁ y₂ := W₂_rev.reverse
  have hW₀_sim : W₀.IsSimple := by
    unfold GraphWalk.IsSimple at hW₂_rev_sim ⊢
    rwa [GraphWalk.support_reverse, List.nodup_reverse]
  have hW₀_sub_W₁ : ∀ w ∈ W₀.support, w ∈ W₁.support := by
    intro w hw
    have hw_rev : w ∈ W₂_rev.support := by rwa [GraphWalk.support_reverse, List.mem_reverse] at hw
    have hw_W₁rev : w ∈ W₁.reverse.support := by
      rw [hrev_eq, GraphWalk.mem_support_append]
      exact Or.inl hw_rev
    rwa [GraphWalk.support_reverse, List.mem_reverse] at hw_W₁rev
  have hW₀_sub_W : ∀ w ∈ W₀.support, w ∈ W.support := fun w hw =>
    hW_sub w (by rw [GraphWalk.mem_support_append]; exact Or.inl (hW₀_sub_W₁ w hw))
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := hy₁S₁
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := hy₂S₂
  have hgt := hdist_S s₁ hs₁ s₂ hs₂
  have hs₁_ne_s₂ : s₁ ≠ s₂ := by
    rintro rfl
    obtain ⟨_, hd_refl, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
    rw [hd_refl {s₁} (Or.inl (Or.inl ⟨s₁, hs₁.1, rfl⟩))] at hgt
    omega
  have hy₁_ne_y₂ : y₁ ≠ y₂ := by
    rw [← hs₁_eq, ← hs₂_eq]
    exact fun h => hs₁_ne_s₂ (η.bijOn_v.injOn hs₁.1 hs₂.1 h)
  let P₀ := walkSubgraph W₀
  have hP₀_path : IsGraphPathWithEnds G P₀ y₁ y₂ := isGraphPathWithEnds_walkSubgraph hW₀_sim
  have hVP₀ : V(P₀) ∩ V(η.imageGraph) = {y₁, y₂} := by
    rw [vertexSet_walkSubgraph]
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hw₀, hwIm⟩
      rcases hW_V w (hW₀_sub_W w hw₀) hwIm with hwS₁ | hwS₂
      · left
        have hw_rev : w ∈ W₂_rev.support := by
          rwa [GraphWalk.support_reverse, List.mem_reverse] at hw₀
        exact hfirst₁ w hw_rev hwS₁
      · right
        exact hfirst₂ w (hW₀_sub_W₁ w hw₀) hwS₂
    · rintro (rfl | rfl)
      · exact ⟨W₀.start_mem_support, hs₁_eq ▸ η.bijOn_v.mapsTo hs₁.1⟩
      · exact ⟨W₀.end_mem_support, hs₂_eq ▸ η.bijOn_v.mapsTo hs₂.1⟩
  have hEP₀ : Disjoint E(P₀) E(η.imageGraph) := by
    refine Set.disjoint_left.mpr fun e_G heP₀ heIm => ?_
    obtain ⟨u, v, hlinkP₀⟩ := (P₀.edge_mem_iff_exists_isLink e_G).mp heP₀
    have huv_ne : u ≠ v := fun h => hP₀_path.not_isLink_self (h ▸ hlinkP₀)
    have hlinkG : G.IsLink e_G u v := ((walkSubgraph_le W₀).isLink_iff hlinkP₀.edge_mem).mp hlinkP₀
    have hlinkIm : η.imageGraph.IsLink e_G u v := (η.imageGraph_le.isLink_iff heIm).mpr hlinkG
    have hu_mem : u ∈ ({y₁, y₂} : Set α) := hVP₀ ▸ ⟨hlinkP₀.left_mem, hlinkIm.left_mem⟩
    have hv_mem : v ∈ ({y₁, y₂} : Set α) := hVP₀ ▸ ⟨hlinkP₀.right_mem, hlinkIm.right_mem⟩
    obtain ⟨f, hfH, rfl⟩ := η.bijOn_e.surjOn heIm
    have hlink_y : η.imageGraph.IsLink (η.eMap f) (η.vMap s₁) (η.vMap s₂) := by
      rw [hs₁_eq, hs₂_eq]
      rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
      · exact (huv_ne rfl).elim
      · exact hlinkIm
      · exact hlinkIm.symm
      · exact (huv_ne rfl).elim
    have hlinkH : H.toGraph.IsLink f s₁ s₂ :=
      (η.isLink_iff_of_ne hfH hs₁.1 hs₂.1 hs₁_ne_s₂).mp hlink_y
    have hs₁_f : s₁ ∈ closure f := by
      have : s₁ ∈ closure f ∩ H.V := by rw [hlinkH.2.2.2]; exact Or.inl rfl
      exact this.1
    have hs₂_f : s₂ ∈ closure f := by
      have : s₂ ∈ closure f ∩ H.V := by rw [hlinkH.2.2.2]; exact Or.inr rfl
      exact this.1
    have hd1 : d {s₁} f ≤ 2 := hd_inc_e s₁ hs₁.1 f hfH hs₁_f
    have hd2 : d {s₂} f ≤ 2 := hd_inc_e s₂ hs₂.1 f hfH hs₂_f
    have hsym2 : d f {s₂} = d {s₂} f :=
      hd_symm f (Or.inl (Or.inr hfH)) {s₂} (Or.inl (Or.inl ⟨s₂, hs₂.1, rfl⟩))
    have htri := hd_tri {s₁} (Or.inl (Or.inl ⟨s₁, hs₁.1, rfl⟩)) f (Or.inl (Or.inr hfH))
      {s₂} (Or.inl (Or.inl ⟨s₂, hs₂.1, rfl⟩))
    omega
  have hHPath : IsHPathWithEnds G η.imageGraph P₀ (η.vMap s₁) (η.vMap s₂) := by
    rw [hs₁_eq, hs₂_eq]
    exact ⟨η.imageGraph_le, hP₀_path, hy₁_ne_y₂,
      hs₁_eq ▸ η.bijOn_v.mapsTo hs₁.1, hs₂_eq ▸ η.bijOn_v.mapsTo hs₂.1, hVP₀, hEP₀⟩
  exact not_isMuSteppedSpan_of_isFlatSpan hFlat hMetric hθ_lt
    ⟨P₀, s₁, s₂, hs₁.1, hs₂.1, hHPath, by omega⟩

/-- Claim (9) of Graph Minors XV, (5.2) (page 132):
For any rearrangement `H', η', T'` of `H, η, T` within `lam` of `z` (with `2 ≤ lam` and
`2 ≤ θ - (4 * lam + 2)`), from every vertex `y ∈ H'.V ∩ closure (atomZone H d z lam)` there is a
walk `W` in `G` from `η'.vMap y` to `η.vMap s` for some `s ∈ H.V \ atomZone H d z lam` with
`∃ σ ∈ atomZone H d z lam, pointDist H d σ s ≤ 4` such that every vertex of `W` is either `η.vMap s`
or `η'.vMap v` for some `v ∈ H'.V ∩ atomZone H d z lam`. -/
theorem IsRearrangedWithin.exists_walk_to_outside
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' : Drawing S} {η : SpanEmbedding H G} {η' : SpanEmbedding H' G}
    {θ_star θ lam : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' : Set S → Set S → ℕ} {z : Set S}
    (hRearr : IsRearrangedWithin G H H' η η' θ_star θ lam T_star T T' d d' z)
    (hlam : 2 ≤ lam) (hθ' : 2 ≤ θ - (4 * lam + 2))
    {y : S} (hyV : y ∈ H'.V) (hyZ : y ∈ closure (atomZone H d z lam)) :
    let Z := atomZone H d z lam
    ∃ (s : S) (W : GraphWalk G (η'.vMap y) (η.vMap s)),
      s ∈ H.V ∧ s ∉ Z ∧
      (∃ σ ∈ Z, pointDist H d σ s ≤ 4) ∧
      ∀ w ∈ W.support, w = η.vMap s ∨ ∃ v ∈ H'.V, v ∈ Z ∧ w = η'.vMap v := by
  intro Z
  have hS : IsClosedSurface S :=
    ⟨hRearr.isSpan.isSurface.1, hRearr.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hRearr.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hRearr.isSpan.isConnected
  have hMetric : HasTangleMetric H θ T d := hRearr.isCompression.hasMetric
  obtain ⟨_, _, _, hd_symm, hd_tri, _, hd_inc_e⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  have h2E : 2 ≤ H.E.ncard := two_le_ncard_edges_of_tangle hS hMetric.1 (by omega)
  obtain ⟨e_far, he_far, hd_far⟩ :=
    gm12_theorem_1_2 H θ T d z hS hConn (by omega) hMetric h2E hRearr.z_mem
  have hv_far_ex : (closure e_far ∩ H.V).Nonempty := by
    rcases H.edge_cond e_far he_far with ⟨x, u, _, hcl, _⟩ | ⟨x, hcl, _⟩
    · rw [hcl]; exact ⟨x, Or.inl rfl⟩
    · rw [hcl]; exact ⟨x, rfl⟩
  obtain ⟨v_out, hv_out_cl, hv_out_H⟩ := hv_far_ex
  have hd_v_out : lam < d z {v_out} := by
    have hinc : d {v_out} e_far ≤ 2 := hd_inc_e v_out hv_out_H e_far he_far hv_out_cl
    have htri := hd_tri z hRearr.z_mem {v_out} (Or.inl (Or.inl ⟨v_out, hv_out_H, rfl⟩))
      e_far (Or.inl (Or.inr he_far))
    omega
  have hv_out_notZ : v_out ∉ Z := fun h =>
    Nat.not_le.mpr hd_v_out ((mem_atomZone_iff_of_mem_atom (Or.inl (Or.inl ⟨v_out, hv_out_H, rfl⟩))
        rfl).mp h)
  have hv_out_H' : v_out ∈ H'.V := (hRearr.vMap_eq v_out hv_out_H hd_v_out).1
  have hE'_ne : H'.E.Nonempty := edges_nonempty_of_tangle hS hRearr.isSpan'.isRespectful hθ'
  obtain ⟨W_raw⟩ := twoCell_toGraph_connected hS hRearr.isSpan'.isRespectful.1 hE'_ne hyV hv_out_H'
  obtain ⟨W₀, hW₀_sim, _, _⟩ := exists_isSimple_subwalk W_raw
  obtain ⟨s, W₁, _, ⟨hs_H', hs_notZ⟩, hW₀_eq, hfirst⟩ :=
    exists_first_append_of_mem_set W₀ (X := {v ∈ H'.V | v ∉ Z})
      ⟨v_out, W₀.end_mem_support, hv_out_H', hv_out_notZ⟩
  have hW₁_sim : W₁.IsSimple := (GM09.isSimple_of_append (hW₀_eq ▸ hW₀_sim)).1
  rcases hRearr.atomZone_dichotomy.2.2.2.1 s hs_H' with hsZ | ⟨_, hs_H, hs_gt, hs_map⟩
  · exact (hs_notZ hsZ).elim
  have hs_dist : ∃ σ ∈ Z, pointDist H d σ s ≤ 4 := by
    by_cases hys : y = s
    · subst hys
      obtain ⟨σ, hσZ, hle3⟩ := (closure_atomZone_props hS hConn hMetric hRearr.z_mem y hyZ).1
      exact ⟨σ, hσZ, by omega⟩
    · have hW₁_rev_sim : W₁.reverse.IsSimple := by
        unfold GraphWalk.IsSimple at hW₁_sim ⊢
        rwa [GraphWalk.support_reverse, List.nodup_reverse]
      generalize hrev : W₁.reverse = R
      cases R with
      | nil _ =>
        exact (hys rfl).elim
      | @cons _ v_prev _ e' hlink r =>
        have hv_prev_W₁ : v_prev ∈ W₁.support := by
          have : v_prev ∈ W₁.reverse.support := by
            rw [hrev, GraphWalk.support_cons]
            exact List.mem_cons_of_mem _ r.start_mem_support
          rwa [GraphWalk.support_reverse, List.mem_reverse] at this
        have hv_prev_ne_s : v_prev ≠ s := by
          intro hEq
          rw [hrev] at hW₁_rev_sim
          exact (List.nodup_cons.mp hW₁_rev_sim).1 (hEq ▸ r.start_mem_support)
        have hv_prev_H' : v_prev ∈ H'.V := hlink.2.2.1
        have hv_prev_Z : v_prev ∈ Z := by
          by_contra hnotZ
          exact hv_prev_ne_s (hfirst v_prev hv_prev_W₁ ⟨hv_prev_H', hnotZ⟩)
        have he'_H' : e' ∈ H'.E := hlink.1
        have hs_cl : s ∈ closure e' := by
          have : s ∈ closure e' ∩ H'.V := by rw [hlink.2.2.2]; exact Or.inl rfl
          exact this.1
        have hv_prev_cl : v_prev ∈ closure e' := by
          have : v_prev ∈ closure e' ∩ H'.V := by rw [hlink.2.2.2]; exact Or.inr rfl
          exact this.1
        rcases hRearr.atomZone_dichotomy.2.2.2.2.2 e' he'_H' with he'Z | ⟨_, he'H, _, _⟩
        · have hs_clZ : s ∈ closure Z := closure_mono he'Z hs_cl
          obtain ⟨σ, hσZ, hle3⟩ := (closure_atomZone_props hS hConn hMetric hRearr.z_mem s hs_clZ).1
          exact ⟨σ, hσZ, by omega⟩
        · have hv_prev_H : v_prev ∈ H.V := by
            have : v_prev ∈ closure e' ∩ H.V := by
              rw [closure_inter_V_eq_diff H he'H, ← closure_inter_V_eq_diff H' he'_H']
              exact ⟨hv_prev_cl, hv_prev_H'⟩
            exact this.2
          refine ⟨v_prev, hv_prev_Z, ?_⟩
          have hd1 : d {v_prev} e' ≤ 2 := hd_inc_e v_prev hv_prev_H e' he'H hv_prev_cl
          have hd2 : d {s} e' ≤ 2 := hd_inc_e s hs_H e' he'H hs_cl
          have hsym2 : d e' {s} = d {s} e' :=
            hd_symm e' (Or.inl (Or.inr he'H)) {s} (Or.inl (Or.inl ⟨s, hs_H, rfl⟩))
          have htri := hd_tri {v_prev} (Or.inl (Or.inl ⟨v_prev, hv_prev_H, rfl⟩))
            e' (Or.inl (Or.inr he'H)) {s} (Or.inl (Or.inl ⟨s, hs_H, rfl⟩))
          have hpd : pointDist H d v_prev s = d {v_prev} {s} :=
            pointDist_eq_of_mem_atom (a₁ := {v_prev}) (a₂ := {s})
              (Or.inl (Or.inl ⟨v_prev, hv_prev_H, rfl⟩))
              (Or.inl (Or.inl ⟨s, hs_H, rfl⟩)) rfl rfl
          omega
  obtain ⟨W_im, hW_im_sim, hW_im_sup, _⟩ := η'.exists_walk_imageGraph W₁ hW₁_sim
  have ⟨W_G, hWG_sup⟩ : ∃ W_G : GraphWalk G (η'.vMap y) (η.vMap s), W_G.support = W_im.support := by
    rw [← hs_map]
    obtain ⟨W_G0, hWG0_sup, _⟩ := GM09.exists_walk_up_of_le η'.imageGraph_le W_im
    exact ⟨W_G0, hWG0_sup⟩
  refine ⟨s, W_G, hs_H, hs_notZ, hs_dist, fun w hw => ?_⟩
  have hw_im : w ∈ W_im.support := hWG_sup ▸ hw
  rw [hW_im_sup, List.mem_map] at hw_im
  obtain ⟨v, hv_W₁, rfl⟩ := hw_im
  have hv_H' : v ∈ H'.V := W₁.mem_vertexSet_of_mem_support hv_W₁
  by_cases hvZ : v ∈ Z
  · exact Or.inr ⟨v, hv_H', hvZ, rfl⟩
  · have hvs : v = s := hfirst v hv_W₁ ⟨hv_H', hvZ⟩
    subst hvs
    exact Or.inl hs_map

/-- From any vertex `a ∈ W.support` of a walk `W : GraphWalk G x y`, there is a walk `W' : GraphWalk
G a y`
whose support is contained in `W.support`. -/
theorem exists_walk_from_of_mem_support {G : Graph α β} {x y a : α}
    (W : GraphWalk G x y) (ha : a ∈ W.support) :
    ∃ W' : GraphWalk G a y, ∀ w ∈ W'.support, w ∈ W.support := by
  induction W with
  | @nil u hu =>
    rw [GraphWalk.support_nil, List.mem_singleton] at ha
    subst ha
    exact ⟨.nil hu, fun w hw => hw⟩
  | @cons u v z e hlink r ih =>
    rw [GraphWalk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | har
    · exact ⟨.cons hlink r, fun w hw => hw⟩
    · obtain ⟨W', hW'⟩ := ih har
      exact ⟨W', fun w hw => by rw [GraphWalk.support_cons]; exact List.mem_cons_of_mem u (hW' w
          hw)⟩

/-- Between any two vertices `a₁, a₂ ∈ W.support` of a walk `W : GraphWalk G x y`, there is a walk
`W' : GraphWalk G a₁ a₂` whose support is contained in `W.support`. -/
theorem exists_walk_between_of_mem_support {G : Graph α β} {x y a₁ a₂ : α}
    (W : GraphWalk G x y) (ha₁ : a₁ ∈ W.support) (ha₂ : a₂ ∈ W.support) :
    ∃ W' : GraphWalk G a₁ a₂, ∀ w ∈ W'.support, w ∈ W.support := by
  obtain ⟨W₁, hW₁⟩ := exists_walk_from_of_mem_support W ha₁
  obtain ⟨W₂, hW₂⟩ := exists_walk_from_of_mem_support W ha₂
  refine ⟨W₁.append W₂.reverse, fun w hw => ?_⟩
  rcases (GraphWalk.mem_support_append _ _).mp hw with hw₁ | hw₂
  · exact hW₁ w hw₁
  · rw [GraphWalk.support_reverse, List.mem_reverse] at hw₂
    exact hW₂ w hw₂

/-- Claim (10) of `(5.2)` (page 132) in full: no walk `W` in `G` from `X₁` to `X₂` has all its
vertices in `V(η(H))` contained in `X₁ ∪ X₂`. -/
theorem no_walk_between_X₁_X₂
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' H'' : Drawing S}
    {η : SpanEmbedding H G} {η' : SpanEmbedding H' G} {η'' : SpanEmbedding H'' G}
    {θ_star θ lam lam₁ lam₂ μ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' T'' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' d'' : Set S → Set S → ℕ} {z₁ z₂ : Set S}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hθ_lt : 4 * lam + 2 < θ)
    (hlam₁ : 4 ≤ lam₁) (hlam₂ : 4 ≤ lam₂)
    (hlam : 6 * lam₁ + 5 * lam₂ + 3 * μ + 4 ≤ lam)
    (hRearr₁ : IsRearrangedWithin G H H' η η' θ_star θ lam₁ T_star T T' d d' z₁)
    (hRearr₂ : IsRearrangedWithin G H' H'' η' η'' θ_star (θ - (4 * lam₁ + 2)) lam₂ T_star T' T'' d'
        d'' z₂)
    (hStep : IsMuSteppedSpan G H'' η'' d'' μ)
    {a₁ a₂ : α} (W : GraphWalk G a₁ a₂)
    (ha₁ : a₁ ∈ (η.vMap '' {s ∈ H.V | ∃ σ₁ ∈ atomZone H d z₁ lam₁, pointDist H d σ₁ s ≤ μ + 4}) ∪
      (η'.vMap '' (H'.V ∩ atomZone H d z₁ lam₁)))
    (ha₂ : a₂ ∈ (η.vMap '' {s ∈ H.V | ∃ σ₂ ∈ atomZone H' d' z₂ lam₂, pointDist H d σ₂ s ≤ μ + 4}) ∪
      (η''.vMap '' (H''.V ∩ atomZone H' d' z₂ lam₂)))
    (hW_V : ∀ w ∈ W.support, w ∈ V(η.imageGraph) →
      w ∈ ((η.vMap '' {s ∈ H.V | ∃ σ₁ ∈ atomZone H d z₁ lam₁, pointDist H d σ₁ s ≤ μ + 4}) ∪
          (η'.vMap '' (H'.V ∩ atomZone H d z₁ lam₁))) ∪
        ((η.vMap '' {s ∈ H.V | ∃ σ₂ ∈ atomZone H' d' z₂ lam₂, pointDist H d σ₂ s ≤ μ + 4}) ∪
          (η''.vMap '' (H''.V ∩ atomZone H' d' z₂ lam₂)))) :
    False := by
  let Z₁ := atomZone H d z₁ lam₁
  let Z₂ := atomZone H' d' z₂ lam₂
  let S₁ := {s ∈ H.V | ∃ σ₁ ∈ Z₁, pointDist H d σ₁ s ≤ μ + 4}
  let S₂ := {s ∈ H.V | ∃ σ₂ ∈ Z₂, pointDist H d σ₂ s ≤ μ + 4}
  let X₁ := (η.vMap '' S₁) ∪ (η'.vMap '' (H'.V ∩ Z₁))
  let X₂ := (η.vMap '' S₂) ∪ (η''.vMap '' (H''.V ∩ Z₂))
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have hMetric : HasTangleMetric H θ T d := hRearr₁.isCompression.hasMetric
  have hMetric' : HasTangleMetric H' (θ - (4 * lam₁ + 2)) T' d' := hRearr₁.isCompression.hasMetric'
  obtain ⟨_, _, _, hd_symm, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨_, _, _, hd'_symm, hd'_tri, _⟩ := gm11_theorem_9_1 H' (θ - (4 * lam₁ + 2)) T' d' hS hConn
      hMetric'
  obtain ⟨τ, hτ_z₂⟩ := atom_nonempty hRearr₂.z_mem
  obtain ⟨z₃, hz₃, hτ_z₃⟩ := exists_atom_of_point H τ
  obtain ⟨_, hClaim4, _, hClaim6, _, _, _⟩ :=
    lemma_5_2_claims_3_to_6 hFlat hθ_lt hlam₁ hlam₂ hlam hRearr₁ hRearr₂ hStep hτ_z₂ hz₃ hτ_z₃
  have hX₁_V : ∀ w ∈ X₁, w ∈ V(η.imageGraph) → w ∈ η.vMap '' S₁ := by
    rintro w (hw | ⟨v, ⟨hvH', hvZ₁⟩, rfl⟩) hw_im
    · exact hw
    · obtain ⟨x, hxH, hmap⟩ := η.bijOn_v.surjOn hw_im
      by_cases hxZ₁ : x ∈ Z₁
      · refine ⟨x, ⟨hxH, x, hxZ₁, ?_⟩, hmap⟩
        obtain ⟨_, hd_refl, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
        have hxA : ({x} : Set S) ∈ H.A := Or.inl (Or.inl ⟨x, hxH, rfl⟩)
        rw [pointDist_eq_of_mem_atom (a₁ := {x}) (a₂ := {x}) hxA hxA rfl rfl, hd_refl {x} hxA]
        omega
      · rcases hRearr₁.atomZone_dichotomy.2.2.1 x hxH with ⟨_, hxZ₁'⟩ | ⟨_, _, hxH', hx_map⟩
        · exact (hxZ₁ hxZ₁').elim
        · have hxv : x = v := η'.bijOn_v.injOn hxH' hvH' (hx_map.trans hmap)
          exact (hxZ₁ (hxv ▸ hvZ₁)).elim
  have hX₂_V : ∀ w ∈ X₂, w ∈ V(η.imageGraph) → w ∈ η.vMap '' S₁ ∪ η.vMap '' S₂ := by
    rintro w (hw | ⟨v, ⟨hvH'', hvZ₂⟩, rfl⟩) hw_im
    · exact Or.inr hw
    · obtain ⟨x, hxH, hmap⟩ := η.bijOn_v.surjOn hw_im
      obtain ⟨_, hd_refl, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
      have hxA : ({x} : Set S) ∈ H.A := Or.inl (Or.inl ⟨x, hxH, rfl⟩)
      have h0 : pointDist H d x x = 0 := by
        rw [pointDist_eq_of_mem_atom (a₁ := {x}) (a₂ := {x}) hxA hxA rfl rfl, hd_refl {x} hxA]
      by_cases hxZ₁ : x ∈ Z₁
      · exact Or.inl ⟨x, ⟨hxH, x, hxZ₁, by omega⟩, hmap⟩
      · by_cases hxZ₂ : x ∈ Z₂
        · exact Or.inr ⟨x, ⟨hxH, x, hxZ₂, by omega⟩, hmap⟩
        · rcases hRearr₁.atomZone_dichotomy.2.2.1 x hxH with ⟨_, hxZ₁'⟩ | ⟨_, _, hxH', hx_map₁⟩
          · exact (hxZ₁ hxZ₁').elim
          · rcases hRearr₂.atomZone_dichotomy.2.2.1 x hxH' with ⟨_, hxZ₂'⟩ | ⟨_, _, hxH'', hx_map₂⟩
            · exact (hxZ₂ hxZ₂').elim
            · have hxv : x = v := η''.bijOn_v.injOn hxH'' hvH'' ((hx_map₂.trans hx_map₁).trans hmap)
              exact (hxZ₂ (hxv ▸ hvZ₂)).elim
  have ⟨s₁, hs₁, W_left, hW_left⟩ :
      ∃ s₁ ∈ S₁, ∃ W_left : GraphWalk G (η.vMap s₁) a₁, ∀ w ∈ W_left.support, w ∈ X₁ := by
    rcases ha₁ with ⟨s₁, hs₁, rfl⟩ | ⟨y₁, ⟨hy₁H', hy₁Z₁⟩, rfl⟩
    · exact ⟨s₁, hs₁, .nil (η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hs₁.1)), fun w hw => by
        rw [GraphWalk.support_nil, List.mem_singleton] at hw
        subst hw; exact Or.inl ⟨s₁, hs₁, rfl⟩⟩
    · obtain ⟨s₁, W₀, hs₁H, _, ⟨σ₁, hσ₁Z₁, hle4⟩, hW₀_sup⟩ :=
        hRearr₁.exists_walk_to_outside (by omega) (by omega) hy₁H' (subset_closure hy₁Z₁)
      have hs₁S₁ : s₁ ∈ S₁ := ⟨hs₁H, σ₁, hσ₁Z₁, by omega⟩
      refine ⟨s₁, hs₁S₁, W₀.reverse, fun w hw => ?_⟩
      rw [GraphWalk.support_reverse, List.mem_reverse] at hw
      rcases hW₀_sup w hw with rfl | ⟨v, hvH', hvZ₁, rfl⟩
      · exact Or.inl ⟨s₁, hs₁S₁, rfl⟩
      · exact Or.inr ⟨v, ⟨hvH', hvZ₁⟩, rfl⟩
  have ⟨s₂, hs₂, W_right, hW_right⟩ :
      ∃ s₂ ∈ S₂, ∃ W_right : GraphWalk G a₂ (η.vMap s₂), ∀ w ∈ W_right.support, w ∈ X₂ := by
    rcases ha₂ with ⟨s₂, hs₂, rfl⟩ | ⟨y₂, ⟨hy₂H'', hy₂Z₂⟩, rfl⟩
    · exact ⟨s₂, hs₂, .nil (η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hs₂.1)), fun w hw => by
        rw [GraphWalk.support_nil, List.mem_singleton] at hw
        subst hw; exact Or.inl ⟨s₂, hs₂, rfl⟩⟩
    · obtain ⟨s₂, W₀, hs₂H', _, ⟨σ₂, hσ₂Z₂, hle4⟩, hW₀_sup⟩ :=
        hRearr₂.exists_walk_to_outside (by omega) (by omega) hy₂H'' (subset_closure hy₂Z₂)
      have hlt_Z₁ : ∀ σ₁ ∈ Z₁, pointDist H' d' σ₂ s₂ < pointDist H' d' σ₂ σ₁ := by
        intro σ₁ hσ₁Z₁
        have h4 := (hClaim4 σ₁ hσ₁Z₁).2
        obtain ⟨a_σ₁, ha_σ₁, hσ₁_a⟩ := exists_atom_of_point H' σ₁
        obtain ⟨a_σ₂, ha_σ₂, hσ₂_a⟩ := exists_atom_of_point H' σ₂
        have hd'_σ₂ : d' z₂ a_σ₂ ≤ lam₂ := (mem_atomZone_iff_of_mem_atom ha_σ₂ hσ₂_a).mp hσ₂Z₂
        rw [pointDist_eq_of_mem_atom hRearr₂.z_mem ha_σ₁ hτ_z₂ hσ₁_a] at h4
        rw [pointDist_eq_of_mem_atom ha_σ₂ ha_σ₁ hσ₂_a hσ₁_a]
        have hsym := hd'_symm z₂ hRearr₂.z_mem a_σ₁ ha_σ₁
        have htri := hd'_tri a_σ₁ ha_σ₁ a_σ₂ ha_σ₂ z₂ hRearr₂.z_mem
        have hsym2 := hd'_symm a_σ₂ ha_σ₂ z₂ hRearr₂.z_mem
        have hsym3 := hd'_symm a_σ₁ ha_σ₁ a_σ₂ ha_σ₂
        omega
      have hs₂_notZ₁ : s₂ ∉ Z₁ := by
        intro hs₂Z₁
        have hlt := hlt_Z₁ s₂ hs₂Z₁
        omega
      rcases hRearr₁.atomZone_dichotomy.2.2.2.1 s₂ hs₂H' with hs₂Z₁ | ⟨_, hs₂H, _, hs₂_map⟩
      · exact (hs₂_notZ₁ hs₂Z₁).elim
      have hZ₁_sub : ∀ a' ∈ H'.A, a' ∉ H.A → a' ⊆ Z₁ := by
        intro a' ha' hnot
        rcases hRearr₁.atomZone_dichotomy.2.1 a' ha' with hsub | ⟨_, haH, _⟩
        · exact hsub
        · exact (hnot haH).elim
      have hd_le_d' : pointDist H d σ₂ s₂ ≤ pointDist H' d' σ₂ s₂ :=
        theorem_4_2_proof H' H Z₁ (θ - (4 * lam₁ + 2)) θ (4 * lam₁ + 2) T' T d' d σ₂ s₂
          hS hConn hMetric' hMetric hZ₁_sub (Or.inr hRearr₁.isCompression) hlt_Z₁ (by omega)
      have hs₂S₂ : s₂ ∈ S₂ := ⟨hs₂H, σ₂, hσ₂Z₂, by omega⟩
      have ⟨W₁, hW₁_sup⟩ : ∃ W₁ : GraphWalk G (η''.vMap y₂) (η.vMap s₂), W₁.support = W₀.support :=
          by
        rw [← hs₂_map]
        exact ⟨W₀, rfl⟩
      refine ⟨s₂, hs₂S₂, W₁, fun w hw => ?_⟩
      rw [hW₁_sup] at hw
      rcases hW₀_sup w hw with rfl | ⟨v, hvH'', hvZ₂, rfl⟩
      · rw [hs₂_map]
        exact Or.inl ⟨s₂, hs₂S₂, rfl⟩
      · exact Or.inr ⟨v, ⟨hvH'', hvZ₂⟩, rfl⟩
  let W_full := W_left.append (W.append W_right)
  refine no_walk_between_S₁_S₂ hFlat hMetric hθ_lt hlam₁ hlam₂ hlam hClaim6 W_full
    ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ (fun w hw hw_im => ?_)
  rcases (GraphWalk.mem_support_append _ _).mp hw with hw_l | hw_r
  · exact Or.inl (hX₁_V w (hW_left w hw_l) hw_im)
  · rcases (GraphWalk.mem_support_append _ _).mp hw_r with hw_m | hw_r2
    · rcases hW_V w hw_m hw_im with hwX₁ | hwX₂
      · exact Or.inl (hX₁_V w hwX₁ hw_im)
      · exact hX₂_V w hwX₂ hw_im
    · exact hX₂_V w (hW_right w hw_r2) hw_im

/-- A point `x` lies in `Γ.U` if and only if `x ∈ Γ.V` or `x ∈ e` for some `e ∈ Γ.E`. -/
theorem mem_U_iff_mem_V_or_mem_E {S : Type w} [TopologicalSpace S] [T1Space S]
    (Γ : Drawing S) (x : S) :
    x ∈ Γ.U ↔ x ∈ Γ.V ∨ ∃ e ∈ Γ.E, x ∈ e := by
  rw [Γ.U_eq, mem_union, mem_iUnion₂]
  constructor
  · rintro (hxV | ⟨e, he, hxcl⟩)
    · exact Or.inl hxV
    · by_cases hxe : x ∈ e
      · exact Or.inr ⟨e, he, hxe⟩
      · have hxV : x ∈ closure e ∩ Γ.V := by
          rw [closure_inter_V_eq_diff Γ he]
          exact ⟨hxcl, hxe⟩
        exact Or.inl hxV.2
  · rintro (hxV | ⟨e, he, hxe⟩)
    · exact Or.inl hxV
    · exact Or.inr ⟨e, he, subset_closure hxe⟩

/-- For every atom `a ∈ Γ.A` of a drawing `Γ`, `closure a \ a ⊆ Γ.U`. -/
theorem closure_atom_diff_subset_U {S : Type w} [TopologicalSpace S] [T1Space S]
    [LocallyConnectedSpace S] (Γ : Drawing S) {a : Set S} (ha : a ∈ Γ.A) :
    closure a \ a ⊆ Γ.U := by
  rcases ha with (⟨v, _, rfl⟩ | he) | hr
  · rw [closure_singleton, Set.sdiff_self]
    exact empty_subset _
  · rw [← closure_inter_V_eq_diff Γ he]
    exact inter_subset_right.trans Γ.V_subset_U
  · intro x ⟨hx_cl, hx_not⟩
    exact (closure_region_subset hr hx_cl).resolve_left hx_not

/-- If a region `r ∈ Γ₁.R` is disjoint from `Γ₂.U` and satisfies `closure r \ r ⊆ Γ₂.U`, then
`r ∈ Γ₂.R`. -/
theorem region_mem_of_disjoint_U {S : Type w} [TopologicalSpace S] [LocallyConnectedSpace S]
    {Γ₁ Γ₂ : Drawing S} {r : Set S} (hr : r ∈ Γ₁.R)
    (hdisj : Disjoint r Γ₂.U) (hbd : closure r \ r ⊆ Γ₂.U) :
    r ∈ Γ₂.R := by
  obtain ⟨x, hxr⟩ := region_nonempty hr
  have hxU₂ : x ∉ Γ₂.U := Set.disjoint_left.mp hdisj hxr
  obtain ⟨r', hr', hxr'⟩ := exists_region_of_notMem (Γ := Γ₂) hxU₂
  have hsub₁ : r ⊆ r' := subset_region hr' (region_isPreconnected hr) hdisj hxr hxr'
  have hsub₂ : r' ⊆ r := by
    intro y hy
    by_contra hyr
    have hy_not_cl : y ∈ (closure r)ᶜ := fun hycl => region_subset hr' hy (hbd ⟨hycl, hyr⟩)
    obtain ⟨z, _, hzr, hz_compl⟩ :=
      region_isPreconnected hr' r (closure r)ᶜ (region_isOpen hr) isClosed_closure.isOpen_compl
        (fun w hw => by_cases Or.inl fun hwr =>
          Or.inr fun hwcl => region_subset hr' hw (hbd ⟨hwcl, hwr⟩))
        ⟨x, hxr', hxr⟩ ⟨y, hy, hy_not_cl⟩
    exact hz_compl (subset_closure hzr)
  exact Subset.antisymm hsub₁ hsub₂ ▸ hr'

end PaperLib.GraphMinor.GM15
end
