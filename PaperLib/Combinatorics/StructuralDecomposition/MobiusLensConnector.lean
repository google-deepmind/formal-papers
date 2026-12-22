module

public import PaperLib.Combinatorics.StructuralDecomposition.MobiusLensMap

import PaperLib.Topology.Path.Arc

/-!
# Lens-to-Vertex Connector Paths

Constructs an explicit 1- or 2-segment injective connector path from the circular lens boundary
`∂L_β` to a non-separator vertex in a normalized straight-line planar drawing, avoiding the rest
of the drawing and staying strictly outside the lens.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set Topology

section MobiusLensConnector

variable {V : Type*}

/-! ### 1. Lens-to-Vertex Connector Path -/

/-- Concatenating two injective paths whose ranges meet solely at their shared endpoint yields
an injective path. -/
lemma path_trans_injective_of_inter_eq_singleton
    {a b c : ℂ} {γ₁ : _root_.Path a b} {γ₂ : _root_.Path b c}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hinter : Set.range γ₁ ∩ Set.range γ₂ = {b}) :
    Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h := congrArg Subtype.val (hγ₁ hst); exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (s : ℝ), _⟩ = b :=
      Set.mem_singleton_iff.mp (hinter.subset ⟨Set.mem_range_self _, ⟨_, hst.symm⟩⟩)
    have hs1 : 2 * (s : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have ht0 : 2 * (t : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.symm.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (t : ℝ), _⟩ = b :=
      Set.mem_singleton_iff.mp (hinter.subset ⟨Set.mem_range_self _, ⟨_, hst⟩⟩)
    have ht1 : 2 * (t : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have hs0 : 2 * (s : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have h := congrArg Subtype.val (hγ₂ hst); exact Subtype.ext (by linarith)

/-- Given a normalized straight-line planar drawing of `H` with `ν x = -1`, `ν y = 1`, `H.Adj x y`,
and a vertex `a₀ ∉ {x, y}` with `0 ≤ (ν a₀).im`, constructs a lens angle `β ∈ (0, π / 4)`, a
vertex `a ∉ {x, y}`, a lens-boundary point `p₁`, and an injective path `σ : Path p₁ (ν a)` whose
open interior lies strictly above the lens (`(mobius z).arg > -π + β`) and avoids `H` and `[-1, 1]`,
while all of `H \ [-1, 1]` also lies strictly above the lens (`(mobius z).arg > -π + β`). -/
lemma exists_lens_connector {W : Type*} [Finite W] {H : SimpleGraph W}
    {ν : W → ℂ} (hD : H.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {x y a₀ : W} (hxy : H.Adj x y) (hx : ν x = -1) (hy : ν y = 1)
    (ha₀x : a₀ ≠ x) (ha₀y : a₀ ≠ y) (ha₀_im : 0 ≤ (ν a₀).im) :
    ∃ (β : ℝ) (a : W) (p₁ : ℂ) (σ : _root_.Path p₁ (ν a)),
      0 < β ∧ β < Real.pi / 4 ∧ a ≠ x ∧ a ≠ y ∧
      p₁ ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius p₁).arg = -Real.pi + β ∧
      Injective σ ∧
      (∀ z ∈ σ '' Set.Ioo (0 : unitInterval) 1,
        z ∉ segment ℝ (-1 : ℂ) 1 ∧ -Real.pi + β < (mobius z).arg ∧
        (∀ w : W, z ≠ ν w) ∧
        (∀ u v : W, H.Adj u v → z ∉ openSegment ℝ (ν u) (ν v))) ∧
      (∀ w : W, w ≠ x → w ≠ y → -Real.pi + β < (mobius (ν w)).arg) ∧
      (∀ u v : W, H.Adj u v → s(u, v) ≠ s(x, y) →
        ∀ z ∈ openSegment ℝ (ν u) (ν v), -Real.pi + β < (mobius z).arg) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨δH, hδH_pos, hδH_lt, hgap_v, hgap_e⟩ := exists_arg_mobius_gap hD hxy hx hy
  -- Define compact obstacle set K = vertices ≠ x, y plus all closed edges ≠ s(x, y)
  let K : Set ℂ :=
    (⋃ w ∈ ({x, y}ᶜ : Set W), {ν w}) ∪
      ⋃ u : W, ⋃ v : W, ⋃ (_ : H.Adj u v ∧ s(u, v) ≠ s(x, y)), segment ℝ (ν u) (ν v)
  have hK_closed : IsClosed K := by
    refine IsClosed.union (isClosed_iUnion_of_finite fun _ ↦
      isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton) ?_
    refine isClosed_iUnion_of_finite fun u ↦ isClosed_iUnion_of_finite fun v ↦
      isClosed_iUnion_of_finite fun _ ↦ ?_
    rw [← path_segment_range]
    exact (isCompact_range (_root_.Path.segment (ν u) (ν v)).continuous).isClosed
  have h0_notK : (0 : ℂ) ∉ K := by
    have h0_ioo : (0 : ℂ) ∈ _root_.Path.segment (ν x) (ν y) '' Set.Ioo (0 : unitInterval) 1 := by
      rw [path_segment_image_Ioo, hx, hy]
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        simp [Complex.real_smul]⟩
    rintro (hvm | hem)
    · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_singleton_iff] at hvm
      rcases hvm with ⟨w, _, hw⟩
      exact hD.vertex_notMem_image_Ioo hxy w (hw ▸ h0_ioo)
    · simp only [Set.mem_iUnion] at hem
      rcases hem with ⟨u, v, ⟨huv, hne⟩, hseg⟩
      rw [← path_segment_range] at hseg
      rcases hseg with ⟨t, ht⟩
      by_cases ht0 : t = 0
      · subst ht0; exact hD.vertex_notMem_image_Ioo hxy u (by simpa [← ht] using h0_ioo)
      · by_cases ht1 : t = 1
        · subst ht1; exact hD.vertex_notMem_image_Ioo hxy v (by simpa [← ht] using h0_ioo)
        · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
          exact Set.disjoint_left.mp (hD.disjoint_image_Ioo huv hxy hne) ⟨t, htioo, ht⟩ h0_ioo
  -- Step 1: Build a 1- or 2-segment connector from 0 into {im > 0} to some vertex a ∉ {x, y}:
  -- specifically a point q with q.im > 0, vertex a ≠ x, y, such that:
  --  (a) openSegment ℝ 0 q avoids K (and [-1, 1], automatic since q.im > 0!)
  --  (b) either q = ν a, OR (q ≠ ν a, q ∉ K, cross2D q (ν a) ≠ 0,
  --      segment ℝ q (ν a) avoids [-1, 1], and openSegment ℝ q (ν a) avoids K)
  have hex_broken : ∃ (a : W) (q : ℂ), a ≠ x ∧ a ≠ y ∧ 0 < q.im ∧
      (∀ z ∈ openSegment ℝ (0 : ℂ) q, z ∉ K) ∧
      (q = ν a ∨
        (q ≠ ν a ∧ q ∉ K ∧ cross2D q (ν a) ≠ 0 ∧
         (∀ z ∈ segment ℝ q (ν a), z ∉ segment ℝ (-1 : ℂ) 1) ∧
         (∀ z ∈ openSegment ℝ q (ν a), z ∉ K))) := by
    by_cases hex_pos : ∃ w : W, w ≠ x ∧ w ≠ y ∧ 0 < (ν w).im
    · rcases hex_pos with ⟨w₀, hw₀x, hw₀y, hw₀_im⟩
      -- Ray from 0 to ν w₀ hits K at a smallest parameter t* ∈ (0, 1]
      let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | t • ν w₀ ∈ K}
      have h1S : (1 : ℝ) ∈ S := by
        refine ⟨⟨zero_le_one, le_rfl⟩, Or.inl ?_⟩
        simp only [one_smul, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]
        exact ⟨w₀, ⟨hw₀x, hw₀y⟩, rfl⟩
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (hK_closed.preimage (continuous_id.smul continuous_const))
      have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
      let tstar : ℝ := sInf S
      have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
      have htstar_pos : 0 < tstar := by
        refine lt_of_le_of_ne htstar_mem.1.1 (Ne.symm fun h0 ↦ ?_)
        have := htstar_mem.2
        rw [h0, zero_smul] at this
        exact h0_notK this
      let zstar : ℂ := tstar • ν w₀
      have hzstar_im : 0 < zstar.im := by
        dsimp only [zstar]
        simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        exact mul_pos htstar_pos hw₀_im
      have hopen_free : ∀ t : ℝ, 0 < t → t < tstar → t • ν w₀ ∉ K := by
        intro t ht0 htt hmem
        have hlt1 : t ≤ 1 := le_trans htt.le htstar_mem.1.2
        have := csInf_le hS_bdd ⟨⟨ht0.le, hlt1⟩, hmem⟩
        linarith
      -- Check whether zstar is a vertex ν a (with a ≠ x, y)
      by_cases hvis : ∃ a : W, a ≠ x ∧ a ≠ y ∧ zstar = ν a
      · rcases hvis with ⟨a, hax, hay, hza⟩
        refine ⟨a, zstar, hax, hay, hzstar_im, ?_, Or.inl hza⟩
        rintro z ⟨r1, r2, hr1, hr2, hr12, rfl⟩
        simp only [smul_zero, zero_add, zstar, smul_smul]
        have hr2_lt : r2 < 1 := by linarith
        exact hopen_free (r2 * tstar) (mul_pos hr2 htstar_pos) (by nlinarith)
      · -- zstar ∈ K and zstar is not a vertex, so zstar ∈ openSegment ℝ (ν u) (ν v) for some
        -- edge u ~ v with s(u, v) ≠ s(x, y), and at least one of u, v is not in {x, y}!
        push Not at hvis
        have hzstar_not_v : ∀ w : W, zstar ≠ ν w := by
          intro w heq
          by_cases hwx : w = x
          · subst hwx; rw [hx] at heq; have := congrArg Complex.im heq; simp at this; linarith
          · by_cases hwy : w = y
            · subst hwy; rw [hy] at heq; have := congrArg Complex.im heq; simp at this; linarith
            · exact hvis w hwx hwy heq
        have hex_edge : ∃ u v : W, H.Adj u v ∧ s(u, v) ≠ s(x, y) ∧
            u ≠ x ∧ u ≠ y ∧ zstar ∈ openSegment ℝ (ν u) (ν v) := by
          rcases htstar_mem.2 with hvm | hem
          · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or] at hvm
            rcases hvm with ⟨w, ⟨hwx, hwy⟩, hw⟩
            exact (hvis w hwx hwy hw).elim
          · simp only [Set.mem_iUnion] at hem
            rcases hem with ⟨u, v, ⟨huv, hne⟩, hseg⟩
            have hopen : zstar ∈ openSegment ℝ (ν u) (ν v) := by
              rcases hseg with ⟨r1, r2, hr1, hr2, hr12, hreq⟩
              refine ⟨r1, r2, ?_, ?_, hr12, hreq⟩
              · refine lt_of_le_of_ne hr1 fun h0 ↦ ?_
                have hr21 : r2 = 1 := by linarith
                rw [← h0, hr21, zero_smul, one_smul, zero_add] at hreq
                exact hzstar_not_v v hreq.symm
              · refine lt_of_le_of_ne hr2 fun h0 ↦ ?_
                have hr11 : r1 = 1 := by linarith
                rw [← h0, hr11, zero_smul, one_smul, add_zero] at hreq
                exact hzstar_not_v u hreq.symm
            by_cases hu : u ≠ x ∧ u ≠ y
            · exact ⟨u, v, huv, hne, hu.1, hu.2, hopen⟩
            · have hv : v ≠ x ∧ v ≠ y := by
                push Not at hu
                refine ⟨fun hvx ↦ ?_, fun hvy ↦ ?_⟩
                · by_cases hux : u = x
                  · exact huv.ne (hux.trans hvx.symm)
                  · exact hne (by rw [hu hux, hvx, Sym2.eq_swap])
                · by_cases hux : u = x
                  · exact hne (by rw [hux, hvy])
                  · exact huv.ne ((hu hux).trans hvy.symm)
              exact ⟨v, u, huv.symm, by rwa [Sym2.eq_swap], hv.1, hv.2,
                openSegment_symm ℝ (ν u) (ν v) ▸ hopen⟩
        rcases hex_edge with ⟨u, v, huv, hne_xy, hux, huy, hz_open⟩
        -- Prove cross2D zstar (ν u) ≠ 0 (non-collinearity of 0, zstar, ν u)
        have hnoncol : cross2D zstar (ν u) ≠ 0 := by
          intro h0
          have hz0 : zstar ≠ 0 := fun h ↦ by rw [h] at hzstar_im; simp at hzstar_im
          obtain ⟨c, hc⟩ := (cross2D_eq_zero_iff_exists_smul hz0).mp h0
          rcases hz_open with ⟨s1, s2, hs1, hs2, hs12, hseq⟩
          -- Check cases on c:
          by_cases hc_le : c ≤ 0
          · -- 0 ∈ segment ℝ (ν u) zstar ⊆ segment ℝ (ν u) (ν v) ⊆ K, contradicting h0_notK!
            have h0in : (0 : ℂ) ∈ segment ℝ (ν u) zstar := by
              refine ⟨1 / (1 - c), (-c) / (1 - c), div_nonneg zero_le_one (by linarith),
                div_nonneg (by linarith) (by linarith),
                by field_simp [show 1 - c ≠ 0 by linarith]; ring, ?_⟩
              rw [hc, smul_smul, ← add_smul]
              have : 1 / (1 - c) * c + (-c) / (1 - c) = 0 := by
                field_simp [show 1 - c ≠ 0 by linarith]; ring
              rw [this, zero_smul]
            have hseg_sub : segment ℝ (ν u) zstar ⊆ segment ℝ (ν u) (ν v) :=
              (convex_segment (ν u) (ν v)).segment_subset (left_mem_segment ℝ _ _)
                (openSegment_subset_segment ℝ _ _ ⟨s1, s2, hs1, hs2, hs12, hseq⟩)
            exact h0_notK (Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
              Set.mem_iUnion.mpr ⟨⟨huv, hne_xy⟩, hseg_sub h0in⟩⟩⟩))
          · push Not at hc_le
            by_cases hc_lt : c < 1
            · -- ν u = (c * tstar) • ν w₀ ∈ K with 0 < c * tstar < tstar!
              have hmemK : (c * tstar) • ν w₀ ∈ K := by
                have heq : (c * tstar) • ν w₀ = ν u := by rw [mul_smul, ← hc]
                rw [heq]; exact Or.inl (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
                  ⟨by simp [hux, huy], rfl⟩⟩)
              exact hopen_free (c * tstar) (mul_pos hc_le htstar_pos) (by nlinarith) hmemK
            · push Not at hc_lt
              rcases eq_or_lt_of_le hc_lt with rfl | hc_gt
              · rw [one_smul] at hc; exact hzstar_not_v u hc.symm
              · -- c > 1 implies ν v = d • zstar with d = (1 - s1 * c) / s2 < 1!
                let d : ℝ := (1 - s1 * c) / s2
                have hνv : ν v = d • zstar := by
                  have h1 : s2 • ν v = (1 - s1 * c) • zstar := by
                    rw [sub_smul, one_smul, mul_smul, ← hc, ← hseq]; abel
                  have h2 : s2⁻¹ • (s2 • ν v) = s2⁻¹ • ((1 - s1 * c) • zstar) :=
                    congrArg (s2⁻¹ • ·) h1
                  rw [smul_smul, inv_mul_cancel₀ hs2.ne', one_smul, smul_smul,
                    inv_mul_eq_div] at h2
                  exact h2
                have hd_lt : d < 1 := by
                  dsimp only [d]; rw [div_lt_one hs2]; nlinarith
                by_cases hd_le : d ≤ 0
                · -- 0 ∈ segment ℝ zstar (ν v) ⊆ segment ℝ (ν u) (ν v) ⊆ K!
                  have h0in : (0 : ℂ) ∈ segment ℝ zstar (ν v) := by
                    refine ⟨(-d) / (1 - d), 1 / (1 - d), div_nonneg (by linarith) (by linarith),
                      div_nonneg zero_le_one (by linarith),
                      by field_simp [show 1 - d ≠ 0 by linarith]; ring, ?_⟩
                    have hzero : (-d) / (1 - d) + 1 / (1 - d) * d = 0 := by
                      field_simp [show 1 - d ≠ 0 by linarith]; ring
                    calc (-d / (1 - d)) • zstar + (1 / (1 - d)) • ν v
                        = (-d / (1 - d)) • zstar + (1 / (1 - d) * d) • zstar := by
                          congr 1; rw [hνv, smul_smul]
                      _ = (-d / (1 - d) + 1 / (1 - d) * d) • zstar := (add_smul _ _ _).symm
                      _ = 0 := by rw [hzero, zero_smul]
                  have hseg_sub : segment ℝ zstar (ν v) ⊆ segment ℝ (ν u) (ν v) :=
                    (convex_segment (ν u) (ν v)).segment_subset
                      (openSegment_subset_segment ℝ _ _ ⟨s1, s2, hs1, hs2, hs12, hseq⟩)
                      (right_mem_segment ℝ _ _)
                  exact h0_notK (Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
                    Set.mem_iUnion.mpr ⟨⟨huv, hne_xy⟩, hseg_sub h0in⟩⟩⟩))
                · push Not at hd_le
                  -- 0 < d < 1: (d * tstar) • ν w₀ = ν v ∈ segment (ν u) (ν v) ⊆ K!
                  have hmemK : (d * tstar) • ν w₀ ∈ K := by
                    have heq : (d * tstar) • ν w₀ = ν v := by rw [mul_smul, ← hνv]
                    rw [heq]
                    exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
                      Set.mem_iUnion.mpr ⟨⟨huv, hne_xy⟩, right_mem_segment ℝ _ _⟩⟩⟩)
                  exact hopen_free (d * tstar) (mul_pos hd_le htstar_pos) (by nlinarith) hmemK
        -- Now perturb zstar to q_ε = (1 - ε) • zstar for tiny ε ∈ (0, 1) so [q_ε, ν u) avoids K
        -- and [q_ε, ν u] avoids [-1, 1]!
        -- First note the compact segment seg0 := segment ℝ zstar (ν u) avoids:
        --  (1) [-1, 1]
        --  (2) every vertex ν w (w ≠ u)
        --  (3) every closed edge segment ℝ (ν a') (ν b') not incident to u
        let seg0 : Set ℂ := segment ℝ zstar (ν u)
        have hseg0_comp : IsCompact seg0 := by
          dsimp only [seg0]; rw [← path_segment_range]
          exact isCompact_range (_root_.Path.segment zstar (ν u)).continuous
        have hseg0_sub : seg0 ⊆ segment ℝ (ν u) (ν v) :=
          (convex_segment (ν u) (ν v)).segment_subset
            (openSegment_subset_segment ℝ _ _ hz_open) (left_mem_segment ℝ _ _)
        have hseg0_no_v : ν v ∉ seg0 := by
          rintro ⟨a1, a2, ha1, ha2, ha12, haeq⟩
          rcases hz_open with ⟨s1, s2, hs1, hs2, hs12, hseq⟩
          rw [← hseq, smul_add, smul_smul, smul_smul] at haeq
          have hveq : (1 - a1 * s2) • (ν v - ν u) = 0 := by
            have h1 : (a1 * s1 + a2) + a1 * s2 = 1 := by nlinarith
            have h3 : (a1 * s1 + a2) • ν u + (a1 * s2) • ν v = ν v := by
              rw [add_smul]; linear_combination haeq
            have h4 : (a1 * s1 + a2) = 1 - a1 * s2 := by linarith
            rw [h4, sub_smul, one_smul] at h3
            rw [sub_smul, one_smul, smul_sub]
            linear_combination -h3
          have hne_uv : ν v - ν u ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne huv.ne.symm)
          have hcoef : 1 - a1 * s2 = 0 := (smul_eq_zero.mp hveq).resolve_right hne_uv
          nlinarith
        have hseg0_pts_open_or_u : ∀ p ∈ seg0, p = ν u ∨ p ∈ openSegment ℝ (ν u) (ν v) := by
          intro p hp
          by_cases hpu : p = ν u
          · exact Or.inl hpu
          · right
            have hmem := hseg0_sub hp
            rcases hmem with ⟨r1, r2, hr1, hr2, hr12, hreq⟩
            refine ⟨r1, r2, ?_, ?_, hr12, hreq⟩
            · refine lt_of_le_of_ne hr1 fun h0 ↦ ?_
              have hr21 : r2 = 1 := by linarith
              rw [← h0, hr21, zero_smul, one_smul, zero_add] at hreq
              exact hseg0_no_v (hreq ▸ hp)
            · refine lt_of_le_of_ne hr2 fun h0 ↦ ?_
              have hr11 : r1 = 1 := by linarith
              rw [← h0, hr11, zero_smul, one_smul, add_zero] at hreq
              exact hpu hreq.symm
        -- Closed obstacle set K_far := [-1, 1] ∪ {ν w | w ≠ u} ∪ {seg(a', b') | u ∉ {a', b'}}
        let K_far : Set ℂ :=
          segment ℝ (-1 : ℂ) 1 ∪
          (⋃ w ∈ ({u}ᶜ : Set W), {ν w}) ∪
          ⋃ a' : W, ⋃ b' : W, ⋃ (_ : H.Adj a' b' ∧ a' ≠ u ∧ b' ≠ u), segment ℝ (ν a') (ν b')
        have hK_far_closed : IsClosed K_far := by
          have hseg_cl : IsClosed (segment ℝ (-1 : ℂ) 1) := by
            rw [← path_segment_range]
            exact (isCompact_range (_root_.Path.segment (-1 : ℂ) 1).continuous).isClosed
          refine (hseg_cl.union (isClosed_iUnion_of_finite fun _ ↦
            isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton)).union ?_
          refine isClosed_iUnion_of_finite fun a' ↦ isClosed_iUnion_of_finite fun b' ↦
            isClosed_iUnion_of_finite fun _ ↦ ?_
          rw [← path_segment_range]
          exact (isCompact_range (_root_.Path.segment (ν a') (ν b')).continuous).isClosed
        have hseg0_disj_far : Disjoint seg0 K_far := by
          rw [Set.disjoint_left]
          intro p hp hfar
          rcases hseg0_pts_open_or_u p hp with rfl | hp_open
          · rcases hfar with (h1 | h2) | h3
            · exact (hgap_v u hux huy).1 h1
            · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff] at h2
              rcases h2 with ⟨w, hwu, hweq⟩
              exact hwu (hD.injective_vertex hweq.symm)
            · simp only [Set.mem_iUnion] at h3
              rcases h3 with ⟨a', b', ⟨hab', hau, hbu⟩, hseg'⟩
              rw [← path_segment_range] at hseg'
              rcases hseg' with ⟨t, ht⟩
              by_cases ht0 : t = 0
              · subst ht0; simp only [_root_.Path.source] at ht; exact hau (hD.injective_vertex ht)
              · by_cases ht1 : t = 1
                · subst ht1
                  simp only [_root_.Path.target] at ht
                  exact hbu (hD.injective_vertex ht)
                · exact hD.vertex_notMem_image_Ioo hab' u ⟨t,
                    ⟨lt_of_le_of_ne t.property.1
                        (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, ht⟩
          · rcases hfar with (h1 | h2) | h3
            · exact (hgap_e u v huv hne_xy p hp_open).1 h1
            · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff] at h2
              rcases h2 with ⟨w, _, hweq⟩
              exact hD.vertex_notMem_image_Ioo huv w
                (by rw [path_segment_image_Ioo, ← hweq]; exact hp_open)
            · simp only [Set.mem_iUnion] at h3
              rcases h3 with ⟨a', b', ⟨hab', hau, hbu⟩, hseg'⟩
              have hne_s : s(a', b') ≠ s(u, v) := fun h ↦
                (Sym2.eq_iff.mp h).elim (fun h' ↦ hau h'.1) (fun h' ↦ hbu h'.2)
              rw [← path_segment_range] at hseg'
              rcases hseg' with ⟨t, ht⟩
              by_cases ht0 : t = 0
              · subst ht0
                simp only [_root_.Path.source] at ht
                exact hD.vertex_notMem_image_Ioo huv a'
                  (by rw [path_segment_image_Ioo, ht]; exact hp_open)
              · by_cases ht1 : t = 1
                · subst ht1
                  simp only [_root_.Path.target] at ht
                  exact hD.vertex_notMem_image_Ioo huv b'
                    (by rw [path_segment_image_Ioo, ht]; exact hp_open)
                · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hab' huv hne_s)
                    ⟨t, ⟨lt_of_le_of_ne t.property.1
                        (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, ht⟩
                    (by rw [path_segment_image_Ioo]; exact hp_open)
        -- By compactness of seg0 and closedness of K_far, there is r_far > 0 such that
        -- ∀ p ∈ seg0, ball p r_far is disjoint from K_far!
        have hex_rfar : ∃ r_far > 0, ∀ p ∈ seg0, ∀ q', ‖q' - p‖ < r_far → q' ∉ K_far := by
          have hcov : ∀ p ∈ seg0, ∃ r > 0, Metric.ball p (2 * r) ⊆ K_farᶜ := by
            intro p hp
            obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hK_far_closed.isOpen_compl p
              (Set.disjoint_left.mp hseg0_disj_far hp)
            exact ⟨R / 2, half_pos hR, by rwa [show 2 * (R / 2) = R by ring]⟩
          choose r hrpos hrball using fun p : seg0 ↦ hcov p.val p.property
          have hopen : seg0 ⊆ ⋃ p : seg0, Metric.ball p.val (r p) :=
            fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrpos ⟨p, hp⟩)⟩
          obtain ⟨t, ht⟩ := hseg0_comp.elim_finite_subcover (fun p : seg0 ↦ Metric.ball p.val (r p))
            (fun _ ↦ Metric.isOpen_ball) hopen
          have htne : t.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hmem := ht (left_mem_segment ℝ zstar (ν u))
            simp [hemp] at hmem
          refine ⟨t.inf' htne r, (Finset.lt_inf'_iff _).mpr fun p _ ↦ hrpos p,
            fun p hp q' hq' ↦ ?_⟩
          obtain ⟨x₀, hx₀t, hpx₀⟩ := Set.mem_iUnion₂.mp (ht hp)
          have hle : t.inf' htne r ≤ r x₀ := Finset.inf'_le _ hx₀t
          have hq'x₀ : q' ∈ Metric.ball x₀.val (2 * r x₀) := by
            rw [Metric.mem_ball, dist_eq_norm] at hpx₀ ⊢
            calc ‖q' - x₀.val‖ = ‖(q' - p) + (p - x₀.val)‖ := by congr 1; abel
              _ ≤ ‖q' - p‖ + ‖p - x₀.val‖ := norm_add_le _ _
              _ < r x₀ + r x₀ := add_lt_add (lt_of_lt_of_le hq' hle) hpx₀
              _ = 2 * r x₀ := by ring
          exact hrball x₀ hq'x₀
        obtain ⟨r_far, hr_far_pos, hr_far⟩ := hex_rfar
        -- For every neighbor w of u with w ≠ v, find ε_w > 0 such that for 0 < ε < ε_w,
        -- cross2D ((1 - ε) • zstar - ν u) (ν w - ν u) ≠ 0!
        have hex_eps_w : ∀ w : W, ∃ εw > 0, H.Adj u w → w ≠ v →
            ∀ ε : ℝ, 0 < ε → ε < εw → cross2D ((1 - ε) • zstar - ν u) (ν w - ν u) ≠ 0 := by
          intro w
          by_cases hcond : H.Adj u w ∧ w ≠ v
          · by_cases hcr0 : cross2D (zstar - ν u) (ν w - ν u) = 0
            · -- zstar - ν u and ν w - ν u are collinear, so cross2D zstar (ν w - ν u) ≠ 0
              refine ⟨1, zero_lt_one, fun _ _ ε hε0 _ hzero ↦ ?_⟩
              have hne_zu : zstar - ν u ≠ 0 := sub_ne_zero.mpr (hzstar_not_v u)
              obtain ⟨c, hc⟩ := (cross2D_eq_zero_iff_exists_smul hne_zu).mp hcr0
              have hc0 : c ≠ 0 := by
                intro h0; rw [h0, zero_smul] at hc
                exact sub_ne_zero.mpr (hD.injective_vertex.ne hcond.1.ne.symm) hc
              have hsplit : (1 - ε) • zstar - ν u = (zstar - ν u) - ε • zstar := by
                rw [sub_smul, one_smul]; abel
              rw [hsplit, cross2D_sub_left, hcr0, zero_sub, cross2D_smul_left, hc,
                cross2D_smul_right] at hzero
              have hcz : cross2D zstar (zstar - ν u) = -cross2D zstar (ν u) := by
                rw [cross2D_sub_right, cross2D_self, zero_sub]
              rw [hcz] at hzero
              have : ε * (c * cross2D zstar (ν u)) = 0 := by linarith
              exact hnoncol
                ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hε0.ne')).resolve_left hc0)
            · -- Nonzero at ε = 0, so nonzero for small ε by continuity!
              let f : ℝ → ℝ := fun ε ↦ cross2D ((1 - ε) • zstar - ν u) (ν w - ν u)
              have hcont : Continuous f :=
                continuous_cross2D.comp
                  ((((continuous_const.sub continuous_id).smul continuous_const).sub
                    continuous_const).prodMk continuous_const)
              have hf0 : f 0 ≠ 0 := by simpa [f] using hcr0
              obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp
                ((isOpen_ne.preimage hcont).mem_nhds hf0)
              exact ⟨δ, hδpos, fun _ _ ε hε0 hεδ ↦ hball (by
                simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hεδ)⟩
          · exact ⟨1, zero_lt_one, fun h1 h2 ↦ (hcond ⟨h1, h2⟩).elim⟩
        choose εw hεw_pos hεw_prop using hex_eps_w
        let ε_nbr : ℝ := (Finset.univ : Finset W).inf' ⟨u, Finset.mem_univ u⟩ εw
        have hε_nbr_pos : 0 < ε_nbr := (Finset.lt_inf'_iff _).mpr fun w _ ↦ hεw_pos w
        have hz_norm_pos : 0 < ‖zstar‖ := norm_pos_iff.mpr fun h ↦ by
          rw [h] at hzstar_im; simp at hzstar_im
        let ε : ℝ := min (1 / 2) (min (r_far / (2 * ‖zstar‖)) (ε_nbr / 2))
        have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min
          (div_pos hr_far_pos (mul_pos two_pos hz_norm_pos)) (half_pos hε_nbr_pos))
        have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hε_far : ε * ‖zstar‖ < r_far := by
          have hle : ε ≤ r_far / (2 * ‖zstar‖) := le_trans (min_le_right _ _) (min_le_left _ _)
          calc ε * ‖zstar‖ ≤ (r_far / (2 * ‖zstar‖)) * ‖zstar‖ :=
                mul_le_mul_of_nonneg_right hle (norm_nonneg _)
            _ = r_far / 2 := by field_simp [hz_norm_pos.ne']
            _ < r_far := half_lt_self hr_far_pos
        have hε_nbr : ε < ε_nbr := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
          (half_lt_self hε_nbr_pos)
        let q : ℂ := (1 - ε) • zstar
        have hq_im : 0 < q.im := by
          dsimp only [q]
          simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          exact mul_pos (by linarith) hzstar_im
        have hq_notK : q ∉ K := by
          have : q = ((1 - ε) * tstar) • ν w₀ := by dsimp only [q, zstar]; rw [mul_smul]
          rw [this]
          exact hopen_free ((1 - ε) * tstar) (mul_pos (by linarith) htstar_pos) (by nlinarith)
        have hq_ne_u : q ≠ ν u := fun h ↦ hq_notK (Or.inl (Set.mem_iUnion.mpr ⟨u,
          Set.mem_iUnion.mpr ⟨by simp [hux, huy], h⟩⟩))
        have hq_noncol : cross2D q (ν u) ≠ 0 := by
          dsimp only [q]; rw [cross2D_smul_left]
          exact mul_ne_zero (by linarith) hnoncol
        -- Every point of segment ℝ q (ν u) is within ε * ‖zstar‖ < r_far of seg0, so avoids K_far!
        have hseg_q_not_far : ∀ z ∈ segment ℝ q (ν u), z ∉ K_far := by
          rintro z ⟨r1, r2, hr1, hr2, hr12, rfl⟩
          let p0 : ℂ := r1 • zstar + r2 • ν u
          have hp0 : p0 ∈ seg0 := ⟨r1, r2, hr1, hr2, hr12, rfl⟩
          refine hr_far p0 hp0 (r1 • q + r2 • ν u) ?_
          have hdiff : (r1 • q + r2 • ν u) - p0 = (-(r1 * ε)) • zstar := by
            dsimp only [q, p0]; rw [sub_smul, one_smul, smul_sub, neg_smul, mul_smul]; abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hr1 hε_pos.le)]
          have hr1_le1 : r1 ≤ 1 := by linarith
          calc r1 * ε * ‖zstar‖ ≤ 1 * ε * ‖zstar‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr1_le1 hε_pos.le)
                  (norm_nonneg _)
            _ = ε * ‖zstar‖ := by ring
            _ < r_far := hε_far
        refine ⟨u, q, hux, huy, hq_im, ?_, Or.inr ⟨hq_ne_u, hq_notK, hq_noncol, ?_, ?_⟩⟩
        · rintro z ⟨r1, r2, hr1, hr2, hr12, rfl⟩
          have : r1 • (0 : ℂ) + r2 • q = (r2 * (1 - ε) * tstar) • ν w₀ := by
            dsimp only [q, zstar]; simp only [smul_zero, zero_add, smul_smul]; ring_nf
          rw [this]
          have hr2_lt : r2 < 1 := by linarith
          have hmul_lt : r2 * (1 - ε) < 1 := by nlinarith
          exact hopen_free _ (mul_pos (mul_pos hr2 (by linarith)) htstar_pos) (by nlinarith)
        · intro z hz hmem
          exact hseg_q_not_far z hz (Or.inl (Or.inl hmem))
        · intro z hz hmemK
          have hnotfar := hseg_q_not_far z (openSegment_subset_segment ℝ _ _ hz)
          rcases hmemK with hvm | hem
          · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or] at hvm
            rcases hvm with ⟨w, _, rfl⟩
            by_cases hwu : w = u
            · rcases hwu with rfl
              rcases hz with ⟨r1, r2, hr1, hr2, hr12, hreq⟩
              have : r1 • (q - ν w) = 0 := by
                have h1 : ν w = (r1 + r2) • ν w := by rw [hr12, one_smul]
                rw [add_smul] at h1; rw [smul_sub]; linear_combination hreq + h1
              exact hq_ne_u (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left hr1.ne'))
            · exact hnotfar (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr
                ⟨hwu, rfl⟩⟩)))
          · simp only [Set.mem_iUnion] at hem
            rcases hem with ⟨a', b', ⟨hab', _⟩, hseg'⟩
            by_cases hinc : a' ≠ u ∧ b' ≠ u
            · exact hnotfar (Or.inr (Set.mem_iUnion.mpr ⟨a', Set.mem_iUnion.mpr ⟨b',
                Set.mem_iUnion.mpr ⟨⟨hab', hinc.1, hinc.2⟩, hseg'⟩⟩⟩))
            · -- Edge is incident to u: swap so a' = u!
              have hseg_u : ∃ w : W, H.Adj u w ∧ z ∈ segment ℝ (ν u) (ν w) := by
                by_cases ha'u : a' = u
                · exact ⟨b', ha'u ▸ hab', ha'u ▸ hseg'⟩
                · have hb'u : b' = u := by tauto
                  exact ⟨a', hb'u ▸ hab'.symm, hb'u ▸ (segment_symm ℝ (ν a') (ν b') ▸ hseg')⟩
              rcases hseg_u with ⟨w, huw, r1, r2, hr1, hr2, hr12, hreq⟩
              rcases hz with ⟨s1, s2, hs1, hs2, hs12, hseq⟩
              have hdiff1 : z - ν u = s1 • (q - ν u) := by
                have h1 : ν u = (s1 + s2) • ν u := by rw [hs12, one_smul]
                rw [add_smul] at h1; rw [← hseq, smul_sub]
                calc s1 • q + s2 • ν u - ν u
                    = s1 • q + s2 • ν u - (s1 • ν u + s2 • ν u) := by rw [← h1]
                  _ = s1 • q - s1 • ν u := by abel
              have hdiff2 : z - ν u = r2 • (ν w - ν u) := by
                have h1 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
                rw [add_smul] at h1; rw [← hreq, smul_sub]
                calc r1 • ν u + r2 • ν w - ν u
                    = r1 • ν u + r2 • ν w - (r1 • ν u + r2 • ν u) := by rw [← h1]
                  _ = r2 • ν w - r2 • ν u := by abel
              have hr2_ne : r2 ≠ 0 := by
                intro h0; rw [h0, zero_smul] at hdiff2
                rw [hdiff2] at hdiff1
                exact hq_ne_u (sub_eq_zero.mp ((smul_eq_zero.mp hdiff1.symm).resolve_left hs1.ne'))
              have hcr_zero : cross2D (q - ν u) (ν w - ν u) = 0 := by
                have h0 : cross2D (s1 • (q - ν u)) (r2 • (ν w - ν u)) = 0 := by
                  rw [← hdiff1, ← hdiff2, cross2D_self]
                rw [cross2D_smul_left, cross2D_smul_right] at h0
                exact (mul_eq_zero.mp
                  ((mul_eq_zero.mp h0).resolve_left hs1.ne')).resolve_left hr2_ne
              by_cases hwv : w = v
              · have hcr_v : cross2D (q - ν u) (ν v - ν u) = 0 := hwv ▸ hcr_zero
                -- cross2D (q - ν u) (ν v - ν u) = 0; since zstar ∈ openSegment (ν u) (ν v),
                -- ν v - ν u = k • (zstar - ν u) with k > 0, giving cross2D zstar (ν u) = 0!
                rcases hz_open with ⟨p1, p2, hp1, hp2, hp12, hpeq⟩
                have hzu : zstar - ν u = p2 • (ν v - ν u) := by
                  have h1 : ν u = (p1 + p2) • ν u := by rw [hp12, one_smul]
                  rw [add_smul] at h1; rw [← hpeq, smul_sub]
                  calc p1 • ν u + p2 • ν v - ν u
                      = p1 • ν u + p2 • ν v - (p1 • ν u + p2 • ν u) := by rw [← h1]
                    _ = p2 • ν v - p2 • ν u := by abel
                have hcr_zu : cross2D (q - ν u) (zstar - ν u) = 0 := by
                  rw [hzu, cross2D_smul_right, hcr_v, mul_zero]
                have hsplit : q - ν u = (zstar - ν u) - ε • zstar := by
                  dsimp only [q]; rw [sub_smul, one_smul]; abel
                rw [hsplit, cross2D_sub_left, cross2D_self, zero_sub, cross2D_smul_left,
                  cross2D_sub_right, cross2D_self, zero_sub] at hcr_zu
                have : ε * cross2D zstar (ν u) = 0 := by linarith
                exact hnoncol ((mul_eq_zero.mp this).resolve_left hε_pos.ne')
              · have hle_w : ε < εw w :=
                  lt_of_lt_of_le hε_nbr (Finset.inf'_le _ (Finset.mem_univ w))
                exact hεw_prop w huw hwv ε hε_pos hle_w hcr_zero
    · -- No vertex w ∉ {x, y} has (ν w).im > 0! Since (ν a₀).im ≥ 0, (ν a₀).im = 0, and in fact
      -- EVERY vertex of H has im ≤ 0, so ALL edges of H lie in {im ≤ 0} (convex!).
      push Not at hex_pos
      have hall_le0 : ∀ w : W, (ν w).im ≤ 0 := fun w ↦ by
        by_cases hwx : w = x
        · subst hwx; simp [hx]
        · by_cases hwy : w = y
          · subst hwy; simp [hy]
          · exact hex_pos w hwx hwy
      have hK_le0 : ∀ z ∈ K, z.im ≤ 0 := by
        rintro z (hvm | hem)
        · simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or] at hvm
          rcases hvm with ⟨w, _, rfl⟩; exact hall_le0 w
        · simp only [Set.mem_iUnion] at hem
          rcases hem with ⟨u, v, _, r1, r2, hr1, hr2, _, rfl⟩
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          nlinarith [hall_le0 u, hall_le0 v]
      have ha₀_im0 : (ν a₀).im = 0 := le_antisymm (hall_le0 a₀) ha₀_im
      have ha₀_re_ne : (ν a₀).re ≠ 0 := by
        intro h0
        exact (hgap_v a₀ ha₀x ha₀y).1
          (mem_segment_neg_one_one_iff.mpr ⟨ha₀_im0, by linarith, by linarith⟩)
      -- Use q = I: openSegment 0 I and openSegment I (ν a₀) both lie in {im > 0} (disjoint from K!)
      refine ⟨a₀, I, ha₀x, ha₀y, by simp, ?_, Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · rintro z ⟨r1, r2, _, hr2, _, rfl⟩ hzK
        have := hK_le0 _ hzK
        simp [Complex.real_smul] at this; linarith
      · intro h; have := congrArg Complex.im h; simp at this; linarith
      · intro h; have := hK_le0 I h; simp at this; linarith
      · rw [cross2D_def]
        simp only [I_re, zero_mul, I_im, one_mul, zero_sub, ne_eq, neg_eq_zero]
        exact ha₀_re_ne
      · rintro z ⟨r1, r2, hr1, hr2, hr12, rfl⟩ hmem
        have him := (mem_segment_neg_one_one_iff.mp hmem).1
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_one, zero_mul, add_zero, ha₀_im0,
          mul_zero] at him
        have hr21 : r2 = 1 := by linarith
        rw [him, hr21, zero_smul, one_smul, zero_add] at hmem
        exact (hgap_v a₀ ha₀x ha₀y).1 hmem
      · rintro z ⟨r1, r2, hr1, hr2, _, rfl⟩ hzK
        have := hK_le0 _ hzK
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_one, zero_mul, add_zero, ha₀_im0,
          mul_zero] at this
        linarith
  -- Step 2: Choose β ∈ (0, π/4) smaller than δH and (in the 2-segment case) smaller than the gap
  -- of segment ℝ q (ν a) from [-1, 1], then truncate [0, q] at t₁ • q ∈ ∂L_β!
  rcases hex_broken with ⟨a, q, hax, hay, hq_im, h0q_free, hcase⟩
  -- Helper: any point z with z.im > 0 and z ∉ K avoids all vertices and open edges of H
  have hnotK_avoid : ∀ z : ℂ, 0 < z.im → z ∉ K →
      z ∉ segment ℝ (-1 : ℂ) 1 ∧ (∀ w : W, z ≠ ν w) ∧
      (∀ u v : W, H.Adj u v → z ∉ openSegment ℝ (ν u) (ν v)) := by
    intro z hzim hzK
    refine ⟨fun h ↦ by have := (mem_segment_neg_one_one_iff.mp h).1; linarith,
      fun w hw ↦ ?_, fun u v huv hp ↦ ?_⟩
    · by_cases hwx : w = x
      · subst hwx; rw [hx] at hw; have := congrArg Complex.im hw; simp at this; linarith
      · by_cases hwy : w = y
        · subst hwy; rw [hy] at hw; have := congrArg Complex.im hw; simp at this; linarith
        · exact hzK (Or.inl (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨by simp [hwx, hwy], hw⟩⟩))
    · by_cases hsame : s(u, v) = s(x, y)
      · have hseg : z ∈ segment ℝ (-1 : ℂ) 1 := by
          have := openSegment_subset_segment ℝ _ _ hp
          rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rwa [hx, hy] at this
          · rw [hx, hy, segment_symm] at this; exact this
        have := (mem_segment_neg_one_one_iff.mp hseg).1; linarith
      · exact hzK (Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
          Set.mem_iUnion.mpr ⟨⟨huv, hsame⟩, openSegment_subset_segment ℝ _ _ hp⟩⟩⟩))
  rcases hcase with rfl | ⟨hq_ne_a, hq_notK, hq_noncol, hqa_avoid, hqa_free⟩
  · -- 1-segment case: q = ν a!
    let β : ℝ := min (δH / 2) (Real.pi / 8)
    have hβ0 : 0 < β := lt_min (half_pos hδH_pos) (by positivity)
    have hβ_lt : β < Real.pi / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hβ_lt_δH : β < δH := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδH_pos)
    have hqa_out : -Real.pi + β < (mobius (ν a)).arg :=
      lt_of_lt_of_le (by linarith) (hgap_v a hax hay).2.1
    obtain ⟨t₁, ht₁, ht₁_eq, ht₁_gt⟩ :=
      exists_ray_lens_hit hq_im hβ0 (by linarith [Real.pi_pos]) hqa_out
    let p₁ : ℂ := t₁ • ν a
    have hp₁_im : 0 < p₁.im := by
      dsimp only [p₁]
      simp only [real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_pos ht₁.1 hq_im
    have hp₁_ne : p₁ ≠ ν a := by
      intro h
      have : (1 - t₁) • ν a = 0 := by
        dsimp only [p₁] at h; rw [sub_smul, one_smul]; linear_combination -h
      have hne0 : ν a ≠ 0 := fun h0 ↦ by rw [h0] at hq_im; simp at hq_im
      have : 1 - t₁ = 0 := (smul_eq_zero.mp this).resolve_right hne0
      linarith [ht₁.2]
    refine ⟨β, a, p₁, _root_.Path.segment p₁ (ν a), hβ0, hβ_lt, hax, hay,
      fun h ↦ by have := (mem_segment_neg_one_one_iff.mp h).1; linarith,
      ht₁_eq, _root_.Path.segment_injective_of_ne hp₁_ne, ?_,
      fun w hwx hwy ↦ lt_of_lt_of_le (by linarith) (hgap_v w hwx hwy).2.1,
      fun u v huv hne z hz ↦ lt_of_lt_of_le (by linarith) (hgap_e u v huv hne z hz).2.1⟩
    intro z hz
    rw [path_segment_image_Ioo] at hz
    rcases hz with ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    let t : ℝ := r1 * t₁ + r2
    have hzt : r1 • p₁ + r2 • ν a = t • ν a := by
      dsimp only [p₁, t]; rw [smul_smul, add_smul]
    have ht_gt : t₁ < t := by dsimp only [t]; nlinarith [ht₁.2]
    have ht_lt : t < 1 := by dsimp only [t]; nlinarith [ht₁.2]
    have ht_pos : 0 < t := lt_trans ht₁.1 ht_gt
    rw [hzt]
    have hzim : 0 < (t • ν a).im := by
      simp only [real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_pos ht_pos hq_im
    have hzK : t • ν a ∉ K := h0q_free (t • ν a) ⟨1 - t, t, by linarith, ht_pos, by ring, by simp⟩
    obtain ⟨h1, h2, h3⟩ := hnotK_avoid _ hzim hzK
    exact ⟨h1, ht₁_gt t ⟨ht_gt, ht_lt.le⟩, h2, h3⟩
  · -- 2-segment case: [p₁, q] concatenated with [q, ν a]!
    -- First compute a uniform gap δ_qa > 0 for segment ℝ q (ν a) from [-1, 1]
    have hqa_gap : ∃ δqa > 0, ∀ z ∈ segment ℝ q (ν a), -Real.pi + δqa ≤ (mobius z).arg := by
      let f : unitInterval → ℂ := fun t ↦ mobius (_root_.Path.segment q (ν a) t)
      have hf_slit : ∀ t : unitInterval, f t ∈ Complex.slitPlane := fun t ↦
        (mobius_mem_slitPlane_iff.mp (hqa_avoid _ (by
          rw [← path_segment_range]; exact Set.mem_range_self t))).2
      have hf_cont : Continuous f := by
        have hf_eq : f = fun t ↦
            (_root_.Path.segment q (ν a) t + 1) / (_root_.Path.segment q (ν a) t - 1) :=
          funext fun t ↦ mobius_def _
        rw [hf_eq]
        refine ((_root_.Path.segment q (ν a)).continuous.add continuous_const).div
          ((_root_.Path.segment q (ν a)).continuous.sub continuous_const) fun t ↦
            sub_ne_zero.mpr (mobius_mem_slitPlane_iff.mp (hqa_avoid _ (by
              rw [← path_segment_range]; exact Set.mem_range_self t))).1
      let g : unitInterval → ℝ := fun t ↦ (f t).arg + Real.pi
      have hg_cont : Continuous g :=
        (continuous_iff_continuousAt.mpr fun t ↦
          (Complex.continuousAt_arg (hf_slit t)).comp hf_cont.continuousAt).add continuous_const
      have hg_pos : ∀ t : unitInterval, 0 < g t := fun t ↦ by
        dsimp only [g]; linarith [Complex.neg_pi_lt_arg (f t)]
      obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
      refine ⟨g t₀, hg_pos t₀, fun z hz ↦ ?_⟩
      rw [← path_segment_range] at hz; rcases hz with ⟨t, rfl⟩
      have hmin : g t₀ ≤ g t := ht₀ (Set.mem_univ t)
      dsimp only [g, f] at hmin ⊢; linarith
    obtain ⟨δqa, hδqa_pos, hδqa⟩ := hqa_gap
    let β : ℝ := min (min (δH / 2) (δqa / 2)) (Real.pi / 8)
    have hβ0 : 0 < β := lt_min (lt_min (half_pos hδH_pos) (half_pos hδqa_pos)) (by positivity)
    have hβ_lt : β < Real.pi / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hβ_lt_δH : β < δH := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      (half_lt_self hδH_pos)
    have hβ_lt_δqa : β < δqa := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _))
      (half_lt_self hδqa_pos)
    have hq_out : -Real.pi + β < (mobius q).arg :=
      lt_of_lt_of_le (by linarith) (hδqa q (left_mem_segment ℝ q (ν a)))
    obtain ⟨t₁, ht₁, ht₁_eq, ht₁_gt⟩ :=
      exists_ray_lens_hit hq_im hβ0 (by linarith [Real.pi_pos]) hq_out
    let p₁ : ℂ := t₁ • q
    have hp₁_im : 0 < p₁.im := by
      dsimp only [p₁]
      simp only [real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_pos ht₁.1 hq_im
    have hp₁_ne_q : p₁ ≠ q := by
      intro h
      have : (1 - t₁) • q = 0 := by
        dsimp only [p₁] at h; rw [sub_smul, one_smul]; linear_combination -h
      have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0] at hq_im; simp at hq_im
      linarith [(smul_eq_zero.mp this).resolve_right hq0, ht₁.2]
    let σ₁ : _root_.Path p₁ q := _root_.Path.segment p₁ q
    let σ₂ : _root_.Path q (ν a) := _root_.Path.segment q (ν a)
    have hinter : Set.range σ₁ ∩ Set.range σ₂ = {q} := by
      apply Set.Subset.antisymm
      · rintro z ⟨hz1, hz2⟩
        rw [path_segment_range] at hz1 hz2
        rcases hz1 with ⟨r1, r2, hr1, hr2, hr12, hr_eq⟩
        rcases hz2 with ⟨s1, s2, hs1, hs2, hs12, hs_eq⟩
        have hcr : cross2D q z = 0 := by
          rw [← hr_eq]; dsimp only [p₁]
          rw [smul_smul, ← add_smul, cross2D_smul_right, cross2D_self, mul_zero]
        rw [← hs_eq, cross2D_add_right, cross2D_smul_right, cross2D_smul_right, cross2D_self,
          mul_zero, zero_add] at hcr
        have hs20 : s2 = 0 := (mul_eq_zero.mp hcr).resolve_right hq_noncol
        have hs11 : s1 = 1 := by linarith
        rw [← hs_eq, hs11, hs20, one_smul, zero_smul, add_zero]
        exact Set.mem_singleton q
      · rintro _ rfl; exact ⟨σ₁.target_mem_range, σ₂.source_mem_range⟩
    have hσ_inj : Injective (σ₁.trans σ₂) := path_trans_injective_of_inter_eq_singleton
      (_root_.Path.segment_injective_of_ne hp₁_ne_q)
      (_root_.Path.segment_injective_of_ne hq_ne_a) hinter
    refine ⟨β, a, p₁, σ₁.trans σ₂, hβ0, hβ_lt, hax, hay,
      fun h ↦ by have := (mem_segment_neg_one_one_iff.mp h).1; linarith,
      ht₁_eq, hσ_inj, ?_,
      fun w hwx hwy ↦ lt_of_lt_of_le (by linarith) (hgap_v w hwx hwy).2.1,
      fun u v huv hne z hz ↦ lt_of_lt_of_le (by linarith) (hgap_e u v huv hne z hz).2.1⟩
    intro z hz
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hσ_inj] at hz
    rcases hz with ⟨hz_ran, hz_not_end⟩
    have hzp₁ : z ≠ p₁ := fun h ↦ hz_not_end (Or.inl h)
    have hza : z ≠ ν a := fun h ↦ hz_not_end (Or.inr h)
    rw [_root_.Path.trans_range] at hz_ran
    rcases hz_ran with hz1 | hz2
    · rw [path_segment_range] at hz1
      rcases hz1 with ⟨r1, r2, hr1, hr2, hr12, rfl⟩
      let t : ℝ := r1 * t₁ + r2
      have hzt : r1 • p₁ + r2 • q = t • q := by dsimp only [p₁, t]; rw [smul_smul, add_smul]
      have hr2_pos : 0 < r2 := by
        refine lt_of_le_of_ne hr2 (Ne.symm fun h0 ↦ hzp₁ ?_)
        have hr11 : r1 = 1 := by linarith
        rw [hr11, h0, one_smul, zero_smul, add_zero]
      have ht_gt : t₁ < t := by dsimp only [t]; nlinarith [ht₁.2]
      have ht_le : t ≤ 1 := by dsimp only [t]; nlinarith [ht₁.2]
      have ht_pos : 0 < t := lt_trans ht₁.1 ht_gt
      rw [hzt]
      have hzim : 0 < (t • q).im := by
        simp only [real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_pos ht_pos hq_im
      have hzK : t • q ∉ K := by
        rcases eq_or_lt_of_le ht_le with ht1 | ht_lt
        · rw [ht1, one_smul]; exact hq_notK
        · exact h0q_free (t • q) ⟨1 - t, t, by linarith, ht_pos, by ring, by simp⟩
      obtain ⟨h1, h2, h3⟩ := hnotK_avoid _ hzim hzK
      exact ⟨h1, ht₁_gt t ⟨ht_gt, ht_le⟩, h2, h3⟩
    · rw [path_segment_range] at hz2
      have hnot_seg : z ∉ segment ℝ (-1 : ℂ) 1 := hqa_avoid z hz2
      have harg_gt : -Real.pi + β < (mobius z).arg :=
        lt_of_lt_of_le (by linarith) (hδqa z hz2)
      have hzK : z ∉ K := by
        by_cases hzq : z = q
        · rwa [hzq]
        · refine hqa_free z ?_
          rcases hz2 with ⟨r1, r2, hr1, hr2, hr12, hreq⟩
          refine ⟨r1, r2, ?_, ?_, hr12, hreq⟩
          · refine lt_of_le_of_ne hr1 fun h0 ↦ hza ?_
            have hr21 : r2 = 1 := by linarith
            rw [← h0, hr21, zero_smul, one_smul, zero_add] at hreq; exact hreq.symm
          · refine lt_of_le_of_ne hr2 fun h0 ↦ hzq ?_
            have hr11 : r1 = 1 := by linarith
            rw [← h0, hr11, zero_smul, one_smul, add_zero] at hreq; exact hreq.symm
      refine ⟨hnot_seg, harg_gt, fun w hw ↦ ?_, fun u v huv hp ↦ ?_⟩
      · by_cases hwx : w = x
        · subst hwx; exact hnot_seg (by rw [hw, hx]; exact left_mem_segment ℝ _ _)
        · by_cases hwy : w = y
          · subst hwy; exact hnot_seg (by rw [hw, hy]; exact right_mem_segment ℝ _ _)
          · exact hzK (Or.inl (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨by simp [hwx, hwy], hw⟩⟩))
      · by_cases hsame : s(u, v) = s(x, y)
        · apply hnot_seg
          have := openSegment_subset_segment ℝ _ _ hp
          rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rwa [hx, hy] at this
          · rw [hx, hy, segment_symm] at this; exact this
        · exact hzK (Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
            Set.mem_iUnion.mpr ⟨⟨huv, hsame⟩, openSegment_subset_segment ℝ _ _ hp⟩⟩⟩))


end MobiusLensConnector

end SimpleGraph
