module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.GoodCover

/-!
# Hilbert-Jump Frontier Cover and Complement Closure for Restricted Power Families

This module completes Pillar 1: for every finite restricted power family
`finiteRestrictedPowerFamily S` (and hence every `restrictedPowerFamily K`), every
existentially definable set has existentially definable complement, and
`realExpansionTheory (restrictedPowerFamily K)` is model complete.

Main results:
- `Real.exists_goodCover_frontier_nonsingY`,
  `Real.exists_goodCover_frontier_basicPowerSet`: finite empty-interior existentially
  definable frontier covers for every `basicPowerSet`.
- `Real.isExistentialDefinableIn_compl_finiteRestrictedPowerFamily`,
  `Real.isExistentialDefinableIn_compl_restrictedPowerFamily`,
  `Real.isModelComplete_realExpansionTheory_restrictedPowerFamily`: full Gabrielov–Miller
  complement closure and model completeness for restricted power families.
-/

@[expose] public section

open Filter FirstOrder.Language Set Topology
open scoped Matrix

namespace Real

/-! ### 4. Frontier Cover for a Nonsingular-in-`y` Piece (`m ≥ 1`) -/

/-- Frontier cover for a single `NonsingYPowerPiece Q` (`m > 0`). -/
theorem exists_goodCover_frontier_nonsingY {n m s d : ℕ} (hm : 0 < m) (exps : Fin s → ℝ)
    (Q : NonsingYPowerPiece (n := n) (m := m) exps d) :
    ∃ W : Set (Fin n → ℝ),
      frontier (xCoord '' Q.piece.toSet) ∩ openUnitCube n ⊆ W ∧ IsGoodCover exps W := by
  classical
  let M : Set (Fin (n + m) → ℝ) := Q.piece.toSet
  let h : Fin m → MvPolynomial (PowerVar n m s) ℝ := Q.h
  let Δ_y : MvPolynomial (PowerVar n m s) ℝ := yJacDetPoly exps h
  by_cases hMne : M.Nonempty
  · -- Step 1: Uniform ball-supremum exponent bound `K₀` for `Δ_y` on `M`
    have hΔ_def : analyticOMinimalStructure.IsDefinableFun M (evalPowerPolyVec exps Δ_y) := by
      have hΔ_box := isDefinableFun_evalPowerPolyVec_analytic exps Δ_y
      exact hΔ_box.mono Q.piece.isDefinable (fun z hz ↦ powerBox_subset_closedPowerBox n m hz.1)
    obtain ⟨K₀, hK₀⟩ := exists_uniform_ball_sup_exponent_bound_analytic hΔ_def
    let N : ℕ := K₀ + 1
    let R_max : ℕ := Fintype.card (DegIdx m N)
    -- Step 2: Uniform `Δ_y` upper bound on `closedPowerBox n m`
    have hΔ_bdd : ∃ B : ℝ, ∀ z ∈ M, |evalPowerPolyVec exps Δ_y z| ≤ B := by
      have hcont : ContinuousOn (fun z ↦ |evalPowerPolyVec exps Δ_y z|) (closedPowerBox n m) :=
        continuous_abs.comp_continuousOn
          ((continuousOn_evalPowerPolyVec exps Δ_y).mono (closedPowerBox_subset_posYDomain n m))
      obtain ⟨B, hB⟩ := (isCompact_closedPowerBox n m).exists_bound_of_continuousOn hcont
      refine ⟨B, fun z hz ↦ ?_⟩
      have h1 := hB z (powerBox_subset_closedPowerBox n m hz.1)
      rwa [Real.norm_eq_abs, abs_abs] at h1
    have hgrowth_at : ∀ z₀ ∈ closure M, ∃ c > 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∃ z ∈ M, dist z z₀ ≤ r ∧ c * r ^ K₀ ≤ |evalPowerPolyVec exps Δ_y z| := by
      intro z₀ hz₀
      have hEqM : M ∩ {z | evalPowerPolyVec exps Δ_y z ≠ 0} = M :=
        Set.inter_eq_left.mpr fun z hz ↦ Q.hyDet z hz
      obtain ⟨B, hB⟩ := hΔ_bdd
      exact hK₀ z₀ (hEqM.symm ▸ hz₀) ⟨1, zero_lt_one, B, fun z hz _ ↦ hB z hz⟩
    -- Step 3: Face + ideal-matrix rank strata cover (proper faces and interior `Δ_y = 0`)
    let StratumIdx : Type :=
      Σ (F : FaceSpec m) (r₀ : Fin (R_max + 1)),
        (Fin r₀.val → DegIdx m N) × (Fin r₀.val → DegIdx m N × Fin m)
    have hstratum_cover : ∀ idx : StratumIdx, ∃ W : Set (Fin n → ℝ),
        {x : Fin n → ℝ | ∃ w₀ ∈ powerBox n (faceDim idx.1),
          xCoord w₀ = x ∧ faceEmbedVec idx.1 w₀ ∈ closure M ∧
          ((∃ j : Fin m, idx.1 j ≠ none) ∨
            evalPowerPolyVec exps Δ_y (faceEmbedVec idx.1 w₀) = 0) ∧
          evalPowerPolyVec exps (idealMinorPoly exps N h idx.2.2.1 idx.2.2.2)
            (faceEmbedVec idx.1 w₀) ≠ 0 ∧
          (∀ p ∈ allIdealMinorPolys exps N h (idx.2.1.val + 1),
            evalPowerPolyVec exps p (faceEmbedVec idx.1 w₀) = 0)} ⊆ W ∧
        IsGoodCover exps W := by
      intro ⟨F, r₀, rowEmb, colEmb⟩
      let m' : ℕ := faceDim F
      let isProper : Prop := ∃ j : Fin m, F j ≠ none
      let eqsZ : Finset (MvPolynomial (PowerVar n m' s) ℝ) :=
        (((List.finRange m).map fun a ↦ restrictPolyToFace exps F (h a)) ++
        ((allIdealMinorPolys exps N h (r₀.val + 1)).map (restrictPolyToFace exps F)) ++
        (if isProper then [] else [restrictPolyToFace exps F Δ_y])).toFinset
      let ineqsZ : Finset (MvPolynomial (PowerVar n m' s) ℝ) :=
        {(restrictPolyToFace exps F (idealMinorPoly exps N h rowEmb colEmb)) ^ 2}
      obtain ⟨K, d_R, R, hR_eq⟩ :=
        exists_smoothDecomp_powerBox (n := n) (m := m') exps eqsZ ineqsZ
      let W_k : Fin K → Set (Fin n → ℝ) := fun k ↦
        xCoord '' ((R k).toSet ∩
          {w | ∀ p ∈ allYJacMinorPolys exps (R k).H (R k).c, evalPowerPolyVec exps p w = 0})
      refine ⟨⋃ k : Fin K, W_k k, ?_,
        isGoodCover_iUnion_fintype fun k ↦
          isGoodCover_xCoord_piece_inter_zero exps (R k) _
            (empty_interior_xCoord_piece_of_all_yMinors_zero exps (R k))⟩
      rintro x ⟨w₀, hw₀_box, rfl, hz₀_cl, hcond, hmin_ne, hall_min0⟩
      let z₀ : Fin (n + m) → ℝ := faceEmbedVec F w₀
      have hz₀_h0 : ∀ a : Fin m, evalPowerPolyVec exps (h a) z₀ = 0 := fun a ↦ by
        have hcl0 : evalPowerPolyVec exps (h a) z₀ ∈ closure ({0} : Set ℝ) :=
          closure_mono
            (fun _ hy ↦ by
              rcases hy with ⟨z, hz, rfl⟩
              exact Set.mem_singleton_iff.mpr (Q.piece.H_zero z hz (Q.rowEmb a)))
            (mem_closure_image ((continuousOn_evalPowerPolyVec exps (h a)).continuousAt
              ((isOpen_posYDomain n m).mem_nhds
                (closedPowerBox_subset_posYDomain n m
                  (faceEmbedVec_mem_closedPowerBox F hw₀_box))))
              hz₀_cl)
        rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl0
      have hw₀_Z : w₀ ∈ {w : Fin (n + m') → ℝ | w ∈ powerBox n m' ∧
          (∀ f ∈ eqsZ, evalPowerPolyVec exps f w = 0) ∧
          (∀ g ∈ ineqsZ, 0 < evalPowerPolyVec exps g w)} := by
        refine ⟨hw₀_box, fun f hf ↦ ?_, fun g hg ↦ ?_⟩
        · simp only [eqsZ, List.mem_toFinset, List.mem_append, List.mem_map] at hf
          rcases hf with (⟨a, _, rfl⟩ | ⟨p, hp, rfl⟩) | hf3
          · rw [evalPowerPolyVec_restrictPolyToFace]; exact hz₀_h0 a
          · rw [evalPowerPolyVec_restrictPolyToFace]; exact hall_min0 p hp
          · split_ifs at hf3 with hprop
            · simp at hf3
            · rw [List.mem_singleton.mp hf3, evalPowerPolyVec_restrictPolyToFace]
              exact hcond.resolve_left hprop
        · rw [Finset.mem_singleton.mp hg, evalPowerPolyVec_pow,
            evalPowerPolyVec_restrictPolyToFace]
          exact sq_pos_of_ne_zero hmin_ne
      rw [hR_eq] at hw₀_Z
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw₀_Z
      refine Set.mem_iUnion.mpr ⟨k, w₀, ⟨hk, ?_⟩, rfl⟩
      -- Every `y`-minor of `(R k).H` vanishes at `w₀` by `not_const_rank_idealMatrix_at_closure`
      intro p hp_mem
      by_contra hp_ne
      obtain ⟨rE, cE, rfl⟩ := (mem_allYJacMinorPolys_iff exps (R k).H (R k).c p).mp hp_mem
      obtain ⟨γ, ε₁, L₁, hε₁, hL₁, hγ_x₀, hγ_mem, hγ_lip⟩ :=
        exists_analytic_section_of_yMinor_ne_zero exps (R k) hk hp_ne
      let ψ : (Fin n → ℝ) → (Fin m → ℝ) := fun x' ↦ yCoord (faceEmbedVec F (γ x'))
      have hx₀_eq : xCoord z₀ = xCoord w₀ := by
        ext i; simp [z₀, faceEmbedVec_def, xCoord_def]
      have hψ_append : ∀ x' : Fin n → ℝ, dist x' (xCoord z₀) < ε₁ →
          Fin.append x' (ψ x') = faceEmbedVec F (γ x') := fun x' hx' ↦ by
        ext r
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · have hx_γ := (hγ_mem x' (hx₀_eq ▸ hx')).2
          have hi := congrFun hx_γ i
          simpa only [Fin.append_left, faceEmbedVec_def, xCoord_def] using hi.symm
        · simp [ψ, yCoord_def]
      -- Continuity of the `(rowEmb, colEmb)` minor at `z₀` gives a lower bound `δ₀`
      let δ₀ : ℝ := |evalPowerPolyVec exps (idealMinorPoly exps N h rowEmb colEmb) z₀| / 2
      have hδ₀ : 0 < δ₀ := half_pos (abs_pos.mpr hmin_ne)
      have hmin_cont : ContinuousAt (fun x' ↦
          |evalPowerPolyVec exps (idealMinorPoly exps N h rowEmb colEmb) (faceEmbedVec F (γ x'))|)
          (xCoord z₀) := by
        have hγ_cont : ContinuousAt γ (xCoord z₀) := by
          rw [Metric.continuousAt_iff]
          intro η hη
          refine ⟨min ε₁ (η / (L₁ + 1)),
            lt_min hε₁ (div_pos hη (by linarith)), fun x' hx' ↦ ?_⟩
          have h1 := hγ_lip x' (hx₀_eq ▸ (lt_of_lt_of_le hx' (min_le_left _ _)))
          rw [hx₀_eq, hγ_x₀]
          calc dist (γ x') w₀ ≤ L₁ * dist x' (xCoord w₀) := h1
            _ ≤ (L₁ + 1) * dist x' (xCoord w₀) :=
                mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            _ < (L₁ + 1) * (η / (L₁ + 1)) :=
                mul_lt_mul_of_pos_left
                  (hx₀_eq ▸ lt_of_lt_of_le hx' (min_le_right _ _)) (by linarith)
            _ = η := by field_simp [show (L₁ + 1 : ℝ) ≠ 0 by linarith]
        have hf_cont : ContinuousAt (fun z ↦
            |evalPowerPolyVec exps (idealMinorPoly exps N h rowEmb colEmb) z|) z₀ :=
          continuous_abs.continuousAt.comp ((continuousOn_evalPowerPolyVec exps _).continuousAt
            ((isOpen_posYDomain n m).mem_nhds
              (closedPowerBox_subset_posYDomain n m (faceEmbedVec_mem_closedPowerBox F hw₀_box))))
        have hfe_cont : ContinuousAt (fun x' ↦ faceEmbedVec F (γ x')) (xCoord z₀) :=
          (continuous_faceEmbedVec F).continuousAt.comp hγ_cont
        exact hf_cont.comp_of_eq hfe_cont (by simp [hx₀_eq, hγ_x₀, z₀])
      have hmin_nhd : ∀ᶠ x' in 𝓝 (xCoord z₀),
          δ₀ < |evalPowerPolyVec exps (idealMinorPoly exps N h rowEmb colEmb)
            (faceEmbedVec F (γ x'))| :=
        hmin_cont.eventually (Ioi_mem_nhds (by
          simp only [hx₀_eq, hγ_x₀, z₀, δ₀]
          linarith [abs_pos.mpr hmin_ne]))
      obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmin_nhd
      let ε : ℝ := min ε₁ ε₂
      obtain ⟨c, hc, hgrowth⟩ := hgrowth_at z₀ hz₀_cl
      refine not_const_rank_idealMatrix_at_closure (M := M) hm exps h rowEmb colEmb
        (fun z hz ↦ hz.1) (fun z hz a ↦ Q.piece.H_zero z hz (Q.rowEmb a))
        (faceEmbedVec_mem_closedPowerBox F hw₀_box) hc hgrowth
        (ψ := ψ) (ε := ε) (L := L₁) (δ₀ := δ₀)
        (lt_min hε₁ hε₂) hL₁ hδ₀ ?_ ?_ ?_ ?_ ?_
      · intro x' hx'
        have hx'₁ : dist x' (xCoord z₀) < ε₁ := lt_of_lt_of_le hx' (min_le_left _ _)
        rw [hψ_append x' hx'₁]
        exact faceEmbedVec_mem_closedPowerBox F (hγ_mem x' (hx₀_eq ▸ hx'₁)).1.1
      · intro x' hx'
        have hx'₁ : dist x' (xCoord z₀) < ε₁ := lt_of_lt_of_le hx' (min_le_left _ _)
        have hlip := hγ_lip x' (hx₀_eq ▸ hx'₁)
        rw [hx₀_eq]
        refine le_trans ?_ hlip
        rw [dist_pi_le_iff dist_nonneg]
        intro j
        simp only [ψ, yCoord_def, faceEmbedVec_def, Fin.append_right, faceEmbedY_def]
        split
        · exact dist_le_pi_dist (γ x') w₀ _
        · rw [dist_self]; exact dist_nonneg
        · rw [dist_self]; exact dist_nonneg
      · intro x' hx'
        have hx'₁ : dist x' (xCoord z₀) < ε₁ := lt_of_lt_of_le hx' (min_le_left _ _)
        have hx'₂ : dist x' (xCoord z₀) < ε₂ := lt_of_lt_of_le hx' (min_le_right _ _)
        rw [hψ_append x' hx'₁, ← evalPowerPolyVec_idealMinorPoly]
        exact (hball₂ hx'₂).le
      · intro x' hx' row col
        have hx'₁ : dist x' (xCoord z₀) < ε₁ := lt_of_lt_of_le hx' (min_le_left _ _)
        rw [hψ_append x' hx'₁, ← evalPowerPolyVec_idealMinorPoly]
        have hγZ : γ x' ∈ ⋃ k' : Fin K, (R k').toSet :=
          Set.mem_iUnion.mpr ⟨k, (hγ_mem x' (hx₀_eq ▸ hx'₁)).1⟩
        rw [← hR_eq] at hγZ
        have hmem_p : idealMinorPoly exps N h (Fin.snoc rowEmb row) (Fin.snoc colEmb col) ∈
            allIdealMinorPolys exps N h (r₀.val + 1) :=
          (mem_allIdealMinorPolys_iff exps N h (r₀.val + 1) _).mpr
            ⟨Fin.snoc rowEmb row, Fin.snoc colEmb col, rfl⟩
        have h0 := hγZ.2.1 (restrictPolyToFace exps F _)
          (List.mem_toFinset.mpr
            (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem_p, rfl⟩))))
        rwa [evalPowerPolyVec_restrictPolyToFace] at h0
      · intro z hzM hdist hy_eq
        have hx_lt : dist (xCoord z) (xCoord z₀) < ε := by
          have hle : dist (xCoord z) (xCoord z₀) ≤ dist z z₀ := by
            rw [dist_pi_le_iff dist_nonneg]
            intro i; exact dist_le_pi_dist z z₀ (Fin.castAdd m i)
          exact lt_of_le_of_lt hle hdist
        have hx'₁ : dist (xCoord z) (xCoord z₀) < ε₁ :=
          lt_of_lt_of_le hx_lt (min_le_left _ _)
        by_cases hprop : isProper
        · obtain ⟨j₀, hj₀⟩ := hprop
          have hyz := hzM.1.2 j₀
          have hψj : ψ (xCoord z) j₀ = (1 / 2 : ℝ) ∨ ψ (xCoord z) j₀ = 2 := by
            simp only [ψ, yCoord_def, faceEmbedVec_def, Fin.append_right, faceEmbedY_def]
            split
            · exact absurd ‹_› hj₀
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hval : z (Fin.natAdd n j₀) = ψ (xCoord z) j₀ := congrFun hy_eq j₀
          rcases hψj with h12 | h2 <;> linarith [hyz.1, hyz.2]
        · have hz_eq : z = faceEmbedVec F (γ (xCoord z)) := by
            rw [← hψ_append (xCoord z) hx'₁, ← hy_eq]
            ext r
            exact Fin.addCases (fun i ↦ by simp [xCoord_def]) (fun j ↦ by simp [yCoord_def]) r
          have hγZ : γ (xCoord z) ∈ ⋃ k' : Fin K, (R k').toSet :=
            Set.mem_iUnion.mpr ⟨k, (hγ_mem (xCoord z) (hx₀_eq ▸ hx'₁)).1⟩
          rw [← hR_eq] at hγZ
          have hΔ_mem : restrictPolyToFace exps F Δ_y ∈ eqsZ := by
            simp [eqsZ, hprop]
          have h0 := hγZ.2.1 _ hΔ_mem
          rw [evalPowerPolyVec_restrictPolyToFace, ← hz_eq] at h0
          exact Q.hyDet z hzM h0
    obtain ⟨W_bd, hW_bd_sub, hW_bd_good⟩ := exists_goodCover_iUnion_fintype hstratum_cover
    -- Step 4: Interior `Δ_y ≠ 0` cover (`Q.piece.c > m`, `jacDet = 0`, `g ∈ ineqs = 0`)
    let IntPolys : Finset (MvPolynomial (PowerVar n m s) ℝ) :=
      insert (jacDetPoly exps Q.piece.e Q.piece.H) Q.piece.ineqs.toFinset
    have hint_g_cover : ∀ g : {p : MvPolynomial (PowerVar n m s) ℝ // p ∈ IntPolys},
        ∃ W : Set (Fin n → ℝ),
          {x : Fin n → ℝ | ∃ z₀ ∈ powerBox n m,
            xCoord z₀ = x ∧ z₀ ∈ closure M ∧
            evalPowerPolyVec exps Δ_y z₀ ≠ 0 ∧
            evalPowerPolyVec exps g.val z₀ = 0} ⊆ W ∧
          IsGoodCover exps W := by
      intro ⟨g, hg⟩
      let eqsG : Finset (MvPolynomial (PowerVar n m s) ℝ) :=
        insert g (Finset.univ.image h)
      obtain ⟨K, d_R, R, hR_eq⟩ :=
        exists_smoothDecomp_powerBox (n := n) (m := m) exps eqsG {Δ_y ^ 2}
      refine ⟨⋃ k : Fin K, if d_R k < n then xCoord '' (R k).toSet else ∅, ?_, ?_⟩
      · rintro x ⟨z₀, hz₀_box, rfl, hz₀_cl, hΔ₀, hg0⟩
        have hz₀_h0 : ∀ a : Fin m, evalPowerPolyVec exps (h a) z₀ = 0 := fun a ↦ by
          have hcl0 : evalPowerPolyVec exps (h a) z₀ ∈ closure ({0} : Set ℝ) :=
            closure_mono
              (fun _ hy ↦ by
                rcases hy with ⟨z, hz, rfl⟩
                exact Set.mem_singleton_iff.mpr (Q.piece.H_zero z hz (Q.rowEmb a)))
              (mem_closure_image ((continuousOn_evalPowerPolyVec exps (h a)).continuousAt
                ((isOpen_posYDomain n m).mem_nhds
                  (powerBox_subset_posYDomain n m hz₀_box))) hz₀_cl)
          rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl0
        have hz₀_Z : z₀ ∈ {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧
            (∀ f ∈ eqsG, evalPowerPolyVec exps f z = 0) ∧
            (∀ q ∈ ({Δ_y ^ 2} : Finset _), 0 < evalPowerPolyVec exps q z)} := by
          refine ⟨hz₀_box, fun f hf ↦ ?_, fun q hq ↦ ?_⟩
          · rcases Finset.mem_insert.mp hf with rfl | hfm
            · exact hg0
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hfm; exact hz₀_h0 a
          · rw [Finset.mem_singleton.mp hq, evalPowerPolyVec_pow]; exact sq_pos_of_ne_zero hΔ₀
        rw [hR_eq] at hz₀_Z
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz₀_Z
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hd_lt : d_R k < n := by
          by_contra hge
          push Not at hge
          have hRk_Z : ∀ z ∈ (R k).toSet,
              z ∈ {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧
                (∀ f ∈ eqsG, evalPowerPolyVec exps f z = 0) ∧
                (∀ q ∈ ({Δ_y ^ 2} : Finset _), 0 < evalPowerPolyVec exps q z)} :=
            fun z hz ↦ by
              rw [hR_eq]; exact Set.mem_iUnion.mpr ⟨k, hz⟩
          obtain ⟨_, W_open, hW_open, hz₀W, hW_sub⟩ :=
            smoothPiece_subset_h_zero_open_of_dim_ge exps h (R k) hge
              (fun z hz a ↦ (hRk_Z z hz).2.1 (h a)
                (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)))
              hk hΔ₀
          obtain ⟨z₁, hz₁W, hz₁M⟩ :=
            _root_.mem_closure_iff.mp hz₀_cl W_open hW_open hz₀W
          have hz₁Rk : z₁ ∈ (R k).toSet :=
            hW_sub z₁ hz₁W (fun a ↦ Q.piece.H_zero z₁ hz₁M (Q.rowEmb a))
          have hg1 : evalPowerPolyVec exps g z₁ = 0 :=
            (hRk_Z z₁ hz₁Rk).2.1 g (Finset.mem_insert_self _ _)
          rcases Finset.mem_insert.mp hg with rfl | hgin
          · exact Q.piece.det_ne_zero z₁ hz₁M hg1
          · linarith [hz₁M.2.2.2.2 g (List.mem_toFinset.mp hgin)]
        simp only [hd_lt, ↓reduceIte]
        exact ⟨z₀, hk, rfl⟩
      · refine isGoodCover_iUnion_fintype fun k ↦ ?_
        split_ifs with hd_lt
        · exact isGoodCover_xCoord_piece_of_dim_lt exps (R k) hd_lt
        · exact isGoodCover_empty exps
    obtain ⟨W_intG, hW_intG_sub, hW_intG_good⟩ := exists_goodCover_iUnion_fintype hint_g_cover
    -- Step 5: Interior `Δ_y ≠ 0` overdetermined cover (`Q.piece.c > m`)
    have hover_cover : ∃ W : Set (Fin n → ℝ),
        (if m < Q.piece.c then
          {x : Fin n → ℝ | ∃ z₀ ∈ powerBox n m,
            xCoord z₀ = x ∧ z₀ ∈ closure M ∧ evalPowerPolyVec exps Δ_y z₀ ≠ 0}
        else ∅) ⊆ W ∧
        IsGoodCover exps W := by
      by_cases hcm : m < Q.piece.c
      · simp only [hcm, ↓reduceIte]
        let eqsH : Finset (MvPolynomial (PowerVar n m s) ℝ) := Finset.univ.image Q.piece.H
        obtain ⟨K, d_R, R, hR_eq⟩ :=
          exists_smoothDecomp_powerBox (n := n) (m := m) exps eqsH {Δ_y ^ 2}
        refine ⟨⋃ k : Fin K, if d_R k < n then xCoord '' (R k).toSet else ∅, ?_, ?_⟩
        · rintro x ⟨z₀, hz₀_box, rfl, hz₀_cl, hΔ₀⟩
          have hz₀_H : ∀ r : Fin Q.piece.c, evalPowerPolyVec exps (Q.piece.H r) z₀ = 0 :=
            fun r ↦ by
              have hcl0 : evalPowerPolyVec exps (Q.piece.H r) z₀ ∈ closure ({0} : Set ℝ) :=
                closure_mono
                  (fun _ hy ↦ by
                    rcases hy with ⟨z, hz, rfl⟩
                    exact Set.mem_singleton_iff.mpr (Q.piece.H_zero z hz r))
                  (mem_closure_image
                    ((continuousOn_evalPowerPolyVec exps (Q.piece.H r)).continuousAt
                      ((isOpen_posYDomain n m).mem_nhds
                        (powerBox_subset_posYDomain n m hz₀_box)))
                    hz₀_cl)
              rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl0
          have hz₀_Z : z₀ ∈ {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧
              (∀ f ∈ eqsH, evalPowerPolyVec exps f z = 0) ∧
              (∀ q ∈ ({Δ_y ^ 2} : Finset _), 0 < evalPowerPolyVec exps q z)} := by
            refine ⟨hz₀_box, fun f hf ↦ ?_, fun q hq ↦ ?_⟩
            · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hf; exact hz₀_H r
            · rw [Finset.mem_singleton.mp hq, evalPowerPolyVec_pow]; exact sq_pos_of_ne_zero hΔ₀
          rw [hR_eq] at hz₀_Z
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz₀_Z
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          have hd_lt : d_R k < n := by
            by_contra hge
            push Not at hge
            have hRk_Z : ∀ z ∈ (R k).toSet,
                z ∈ {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧
                  (∀ f ∈ eqsH, evalPowerPolyVec exps f z = 0) ∧
                  (∀ q ∈ ({Δ_y ^ 2} : Finset _), 0 < evalPowerPolyVec exps q z)} :=
              fun z hz ↦ by
                rw [hR_eq]; exact Set.mem_iUnion.mpr ⟨k, hz⟩
            obtain ⟨hd_eq, W_open, hW_open, hz₀W, hW_sub⟩ :=
              smoothPiece_subset_h_zero_open_of_dim_ge exps h (R k) hge
                (fun z hz a ↦ (hRk_Z z hz).2.1 (h a)
                  (Finset.mem_image.mpr ⟨Q.rowEmb a, Finset.mem_univ _, rfl⟩))
                hk hΔ₀
            obtain ⟨z₁, hz₁W, hz₁M⟩ :=
              _root_.mem_closure_iff.mp hz₀_cl W_open hW_open hz₀W
            have hz₁Rk : z₁ ∈ (R k).toSet :=
              hW_sub z₁ hz₁W (fun a ↦ Q.piece.H_zero z₁ hz₁M (Q.rowEmb a))
            -- On `R k` (dim `n`), `Q.piece.H` vanishes identically, contradicting `d < n`
            obtain ⟨Ψ_R, U_R, _, hU_R_open, _, hu₁_UR, _, _,
                hΨR_an, hΨR_u₁, hΨR_props, _⟩ :=
              exists_analytic_chart_of_jacDet_ne_zero exps (R k).e (R k).H
                (powerBox_subset_posYDomain n m hz₁Rk.1) ((R k).H_zero z₁ hz₁Rk)
                ((R k).det_ne_zero z₁ hz₁Rk)
            obtain ⟨W_op, hW_op_open, hz₁_Wop, hW_op⟩ := (R k).hopen z₁ hz₁Rk
            let u₁ : Fin (d_R k) → ℝ := fun b ↦ z₁ ((R k).e (Sum.inr b))
            let U₁ : Set (Fin (d_R k) → ℝ) := U_R ∩ Ψ_R ⁻¹' W_op
            have hU₁_open : IsOpen U₁ := by
              rw [isOpen_iff_mem_nhds]
              intro u hu
              exact Filter.inter_mem (hU_R_open.mem_nhds hu.1)
                ((hΨR_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds
                  (hW_op_open.mem_nhds hu.2))
            have hu₁_U₁ : u₁ ∈ U₁ :=
              ⟨hu₁_UR, by
                change Ψ_R (fun b ↦ z₁ ((R k).e (Sum.inr b))) ∈ W_op
                rw [hΨR_u₁]
                exact hz₁_Wop⟩
            -- Build injective linear map `(Fin (d_R k) → ℝ) → (Fin d → ℝ)`
            let freeQ : (Fin (n + m) → ℝ) →L[ℝ] (Fin d → ℝ) :=
              ContinuousLinearMap.pi fun b : Fin d ↦
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
                  (Q.piece.e (Sum.inr b))
            have hinj : Function.Injective (freeQ.comp (fderiv ℝ Ψ_R u₁)).toLinearMap := by
              rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
              intro v hv
              let w : Fin (n + m) → ℝ := fderiv ℝ Ψ_R u₁ v
              have hw_free : ∀ b : Fin d, w (Q.piece.e (Sum.inr b)) = 0 := fun b ↦ by
                have hb := congrFun hv b
                simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, freeQ,
                  ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
                  Pi.zero_apply] using hb
              -- `Q.piece.H r ∘ Ψ_R = 0` on `U₁`, so `S_Q *ᵥ dep_w = 0`
              let S_Q : Matrix (Fin Q.piece.c) (Fin Q.piece.c) ℝ :=
                Matrix.of fun r j ↦
                  evalPowerPolyVec exps (jacMatrixPoly exps Q.piece.e Q.piece.H r j) z₁
              have hSQ_det : S_Q.det ≠ 0 := by
                have hdet := Q.piece.det_ne_zero z₁ hz₁M
                rwa [jacDetPoly_def, evalPowerPolyVec_det] at hdet
              have hSQ_w : S_Q *ᵥ (fun j : Fin Q.piece.c ↦ w (Q.piece.e (Sum.inl j))) = 0 := by
                ext r
                have hcomp0 :
                    (fun u ↦ evalPowerPolyVec exps (Q.piece.H r) (Ψ_R u)) =ᶠ[𝓝 u₁] 0 :=
                  Filter.eventually_of_mem (hU₁_open.mem_nhds hu₁_U₁) fun u hu ↦
                    (hRk_Z (Ψ_R u) (hW_op (Ψ_R u) hu.2
                      (hΨR_props u hu.1).2.2.1)).2.1 (Q.piece.H r)
                      (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
                have hfd_r := hasFDerivAt_evalPowerPolyVec exps (Q.piece.H r)
                  (powerBox_subset_posYDomain n m hz₁M.1)
                have hfd1 := (hΨR_u₁.symm ▸ hfd_r).comp u₁
                  (hΨR_an u₁ hu₁_UR).differentiableAt.hasFDerivAt
                have hfd2 :=
                  (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u₁).congr_of_eventuallyEq hcomp0
                have h0 := congrArg
                  (fun f : (Fin (d_R k) → ℝ) →L[ℝ] ℝ ↦ f v) (hfd1.unique hfd2)
                rw [show (Ψ_R fun b ↦ z₁ ((R k).e (Sum.inr b))) = z₁ from hΨR_u₁] at h0
                simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
                  ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply] at h0
                rw [← Equiv.sum_comp Q.piece.e, Fintype.sum_sum_type] at h0
                have hsum_inr : ∑ b : Fin d, evalPowerPolyVec exps
                    (pderivPower exps (Q.piece.e (Sum.inr b)) (Q.piece.H r)) z₁ *
                    w (Q.piece.e (Sum.inr b)) = 0 :=
                  Finset.sum_eq_zero fun b _ ↦ by rw [hw_free b, mul_zero]
                rw [hsum_inr, add_zero] at h0
                simpa only [Matrix.mulVec, dotProduct, S_Q, Matrix.of_apply, jacMatrixPoly_def,
                  Pi.zero_apply, w] using h0
              have hw_dep : ∀ j : Fin Q.piece.c, w (Q.piece.e (Sum.inl j)) = 0 := by
                have hinv := congrArg (S_Q⁻¹ *ᵥ ·) hSQ_w
                rw [Matrix.mulVec_mulVec,
                  Matrix.nonsing_inv_mul S_Q (isUnit_iff_ne_zero.mpr hSQ_det),
                  Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
                exact fun j ↦ congrFun hinv j
              have hw0 : w = 0 := by
                ext col
                have hcol := Q.piece.e.apply_symm_apply col
                rw [← hcol]
                cases Q.piece.e.symm col with
                | inl j => exact hw_dep j
                | inr b => exact hw_free b
              ext b
              have hcoord_eq :
                  (fun u : Fin (d_R k) → ℝ ↦ Ψ_R u ((R k).e (Sum.inr b))) =ᶠ[𝓝 u₁]
                  (fun u ↦ u b) :=
                Filter.eventually_of_mem (hU_R_open.mem_nhds hu₁_UR) fun u hu ↦
                  (hΨR_props u hu).2.1 b
              have hfd1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
                ((R k).e (Sum.inr b))).hasFDerivAt.comp u₁
                (hΨR_an u₁ hu₁_UR).differentiableAt.hasFDerivAt)
              have hfd2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d_R k) ↦ ℝ)
                b).hasFDerivAt (x := u₁) |>.congr_of_eventuallyEq hcoord_eq
              have heq := congrArg
                (fun f : (Fin (d_R k) → ℝ) →L[ℝ] ℝ ↦ f v) (hfd1.unique hfd2)
              have hwb : w ((R k).e (Sum.inr b)) = 0 := congrFun hw0 ((R k).e (Sum.inr b))
              simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
                Pi.zero_apply, w, hwb] using heq.symm
            have hfr := LinearMap.finrank_le_finrank_of_injective
              (f := (freeQ.comp (fderiv ℝ Ψ_R u₁)).toLinearMap) hinj
            simp only [Module.finrank_fin_fun] at hfr
            have hQcard := Q.piece.card_eq
            omega
          simp only [hd_lt, ↓reduceIte]
          exact ⟨z₀, hk, rfl⟩
        · refine isGoodCover_iUnion_fintype fun k ↦ ?_
          split_ifs with hd_lt
          · exact isGoodCover_xCoord_piece_of_dim_lt exps (R k) hd_lt
          · exact isGoodCover_empty exps
      · simp only [hcm, ↓reduceIte]
        exact ⟨∅, Set.Subset.rfl, isGoodCover_empty exps⟩
    obtain ⟨W_over, hW_over_sub, hW_over_good⟩ := hover_cover
    -- Step 6: Combine `W_bd ∪ W_intG ∪ W_over` and verify every frontier point is covered!
    refine ⟨W_bd ∪ W_intG ∪ W_over, ?_,
      (isGoodCover_union (isGoodCover_union hW_bd_good hW_intG_good) hW_over_good)⟩
    rintro x ⟨hxFr, hxCube⟩
    -- Lift `x ∈ closure (xCoord '' M)` to some `z₀ ∈ closure M` with `xCoord z₀ = x`
    have hlift : ∃ z₀ ∈ closure M, xCoord z₀ = x := by
      have hK_cpt : IsCompact (closedPowerBox n m) := isCompact_closedPowerBox n m
      have hcl_sub : closure M ⊆ closedPowerBox n m :=
        hK_cpt.isClosed.closure_subset_iff.mpr
          fun z hz ↦ powerBox_subset_closedPowerBox n m hz.1
      have hcl_cpt : IsCompact (closure M) := hK_cpt.of_isClosed_subset isClosed_closure hcl_sub
      have hx_cont : Continuous (xCoord (n := n) (m := m)) :=
        continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)
      have himg_cl : IsClosed (xCoord '' closure M) := (hcl_cpt.image hx_cont).isClosed
      have hsub : xCoord '' M ⊆ xCoord '' closure M := Set.image_mono subset_closure
      have hx_in : x ∈ xCoord '' closure M := himg_cl.closure_subset_iff.mpr hsub hxFr.1
      exact hx_in
    obtain ⟨z₀, hz₀_cl, hx₀_eq⟩ := hlift
    have hz₀_cbox : z₀ ∈ closedPowerBox n m :=
      (isCompact_closedPowerBox n m).isClosed.closure_subset_iff.mpr
        (fun z (hz : z ∈ Q.piece.toSet) ↦ powerBox_subset_closedPowerBox n m hz.1) hz₀_cl
    obtain ⟨F, w₀, hw₀_box, hFz₀⟩ := exists_face_of_mem_closedPowerBox
      (fun i ↦ by simpa only [← hx₀_eq, xCoord_def] using hxCube i) hz₀_cbox.2
    -- Check if `z₀` is on a proper face OR has `Δ_y z₀ = 0`
    by_cases hbd : (∃ j : Fin m, F j ≠ none) ∨ evalPowerPolyVec exps Δ_y z₀ = 0
    · -- Find maximal `r₀ ≤ R_max` with a nonzero `r₀ × r₀` minor of `idealMatrix`
      have hex_r : ∃ r : ℕ, r ≤ R_max ∧
          (∃ (rowEmb : Fin r → DegIdx m N) (colEmb : Fin r → DegIdx m N × Fin m),
            evalPowerPolyVec exps (idealMinorPoly exps N h rowEmb colEmb) z₀ ≠ 0) ∧
          (∀ p ∈ allIdealMinorPolys exps N h (r + 1), evalPowerPolyVec exps p z₀ = 0) := by
        let S_r : Finset ℕ := (Finset.range (R_max + 1)).filter fun r ↦
          ∃ (rowEmb : Fin r → DegIdx m N) (colEmb : Fin r → DegIdx m N × Fin m),
            evalPowerPolyVec exps (idealMinorPoly exps N h rowEmb colEmb) z₀ ≠ 0
        have h0_mem : 0 ∈ S_r := by
          simp only [S_r, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
          refine ⟨Fin.elim0, Fin.elim0, ?_⟩
          rw [evalPowerPolyVec_idealMinorPoly, Matrix.det_isEmpty]
          exact one_ne_zero
        let r₀ : ℕ := S_r.max' ⟨0, h0_mem⟩
        have hr₀_mem : r₀ ∈ S_r := Finset.max'_mem S_r ⟨0, h0_mem⟩
        simp only [S_r, Finset.mem_filter, Finset.mem_range] at hr₀_mem
        refine ⟨r₀, Nat.lt_succ_iff.mp hr₀_mem.1, hr₀_mem.2, fun p hp ↦ ?_⟩
        obtain ⟨rowEmb, colEmb, rfl⟩ := (mem_allIdealMinorPolys_iff exps N h (r₀ + 1) p).mp hp
        by_contra hne
        by_cases hlt : r₀ < R_max
        · have hmem' : r₀ + 1 ∈ S_r := by
            simp only [S_r, Finset.mem_filter, Finset.mem_range]
            exact ⟨Nat.succ_lt_succ hlt, rowEmb, colEmb, hne⟩
          have hle := Finset.le_max' S_r (r₀ + 1) hmem'
          omega
        · have hgt : R_max < r₀ + 1 := by omega
          have hnot_inj : ¬ Function.Injective rowEmb := by
            intro hinj
            have hle := Fintype.card_le_of_injective rowEmb hinj
            simp only [Fintype.card_fin] at hle
            change r₀ + 1 ≤ R_max at hle
            omega
          rw [Function.Injective] at hnot_inj
          push Not at hnot_inj
          obtain ⟨a, b, hab, hnab⟩ := hnot_inj
          apply hne
          rw [evalPowerPolyVec_idealMinorPoly]
          exact Matrix.det_zero_of_row_eq hnab (funext fun col ↦ by simp [hab])
      obtain ⟨r₀, hr₀_le, ⟨rowEmb, colEmb, hmin_ne⟩, hall0⟩ := hex_r
      refine Or.inl (Or.inl (hW_bd_sub (Set.mem_iUnion.mpr
        ⟨⟨F, ⟨r₀, Nat.lt_succ_of_le hr₀_le⟩, rowEmb, colEmb⟩, w₀, hw₀_box, ?_,
          hFz₀.symm ▸ hz₀_cl, hFz₀.symm ▸ hbd, hFz₀.symm ▸ hmin_ne,
          fun p hp ↦ hFz₀.symm ▸ hall0 p hp⟩)))
      ext i
      have hi := congrFun hx₀_eq i
      simpa only [← hFz₀, faceEmbedVec_def, xCoord_def, Fin.append_left] using hi
    · -- Interior point `z₀ ∈ powerBox n m` with `Δ_y z₀ ≠ 0`
      push Not at hbd
      have hz₀_box : z₀ ∈ powerBox n m := by
        refine ⟨fun i ↦ by simpa only [← hx₀_eq, xCoord_def] using hxCube i, fun j ↦ ?_⟩
        have hval := congrFun hFz₀ (Fin.natAdd n j)
        simp only [faceEmbedVec_def, Fin.append_right, faceEmbedY_def] at hval
        split at hval
        · rw [← hval]
          exact hw₀_box.2 _
        · rename_i hFj
          rw [hbd.1 j] at hFj
          exact absurd hFj (by simp)
        · rename_i hFj
          rw [hbd.1 j] at hFj
          exact absurd hFj (by simp)
      have hΔ₀ : evalPowerPolyVec exps Δ_y z₀ ≠ 0 := hbd.2
      by_cases hcm : m < Q.piece.c
      · refine Or.inr (hW_over_sub ?_)
        simp only [hcm, ↓reduceIte]
        exact ⟨z₀, hz₀_box, hx₀_eq, hz₀_cl, hΔ₀⟩
      · -- `Q.piece.c ≤ m`; since `M.Nonempty`, `Q.rowEmb` is injective so `Q.piece.c = m`
        have hm_le : m ≤ Q.piece.c := by
          obtain ⟨z₁, hz₁M⟩ := hMne
          have hinj : Function.Injective Q.rowEmb := by
            intro a b hab
            by_contra hne
            apply Q.hyDet z₁ hz₁M
            rw [yJacDetPoly_def, yJacMinorPoly_def, evalPowerPolyVec_det]
            exact Matrix.det_zero_of_row_eq hne (funext fun col ↦ by simp [hab])
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Q.rowEmb hinj
        have hcm_eq : Q.piece.c = m := le_antisymm (not_lt.mp hcm) hm_le
        -- Check whether `jacDet = 0` or some `g ∈ ineqs` vanishes at `z₀`
        by_cases hkill : ∃ g ∈ IntPolys, evalPowerPolyVec exps g z₀ = 0
        · obtain ⟨g, hg, hg0⟩ := hkill
          exact Or.inl (Or.inr (hW_intG_sub (Set.mem_iUnion.mpr
            ⟨⟨g, hg⟩, z₀, hz₀_box, hx₀_eq, hz₀_cl, hΔ₀, hg0⟩)))
        · -- Otherwise `Q.piece.c = m`, `jacDet z₀ ≠ 0`, `∀ g ∈ ineqs, 0 < g z₀`:
          -- analytic continuation on `{h = 0}` forces `x ∈ interior (xCoord '' M)`!
          exfalso
          push Not at hkill
          have hjac₀ : evalPowerPolyVec exps (jacDetPoly exps Q.piece.e Q.piece.H) z₀ ≠ 0 :=
            hkill _ (Finset.mem_insert_self _ _)
          have hineqs₀ : ∀ g ∈ Q.piece.ineqs, 0 < evalPowerPolyVec exps g z₀ :=
            fun g hg ↦ by
              have hge : 0 ≤ evalPowerPolyVec exps g z₀ :=
                isClosed_Ici.closure_subset_iff.mpr
                  (by rintro _ ⟨z, hz, rfl⟩; exact (hz.2.2.2.2 g hg).le)
                  (mem_closure_image ((continuousOn_evalPowerPolyVec exps g).continuousAt
                    ((isOpen_posYDomain n m).mem_nhds (powerBox_subset_posYDomain n m hz₀_box)))
                    hz₀_cl)
              exact lt_of_le_of_ne hge
                (Ne.symm (hkill g (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hg))))
          have hz₀_h0 : ∀ a : Fin m, evalPowerPolyVec exps (h a) z₀ = 0 := fun a ↦ by
            have hcl0 : evalPowerPolyVec exps (h a) z₀ ∈ closure ({0} : Set ℝ) :=
              closure_mono
                (fun _ hy ↦ by
                  rcases hy with ⟨z, hz, rfl⟩
                  exact Set.mem_singleton_iff.mpr (Q.piece.H_zero z hz (Q.rowEmb a)))
                (mem_closure_image ((continuousOn_evalPowerPolyVec exps (h a)).continuousAt
                  ((isOpen_posYDomain n m).mem_nhds (powerBox_subset_posYDomain n m hz₀_box)))
                  hz₀_cl)
            rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl0
          let eStd : Fin m ⊕ Fin n ≃ Fin (n + m) :=
            (Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv
          have hdet_std : evalPowerPolyVec exps (jacDetPoly exps eStd h) z₀ ≠ 0 := by
            have hEq : jacDetPoly exps eStd h = Δ_y := by
              rw [jacDetPoly_def]
              change (jacMatrixPoly exps eStd h).det = yJacDetPoly exps h
              rw [yJacDetPoly_def, yJacMinorPoly_def]
              congr 1
            rwa [hEq]
          obtain ⟨Ψ, U, W_ch, hU_open, hW_ch_open, hx₀_U, hz₀_Wch, hW_ch_pos, hΨ_an,
              hΨx₀, hΨ_props, hW_ch_inv⟩ :=
            exists_analytic_chart_of_jacDet_ne_zero exps eStd h
              (powerBox_subset_posYDomain n m hz₀_box) hz₀_h0 hdet_std
          have hu₀_eq : (fun b : Fin n ↦ z₀ (eStd (Sum.inr b))) = x := by
            ext b
            have hb := congrFun hx₀_eq b
            simpa only [xCoord_def, eStd, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr,
              finSumFinEquiv_apply_left] using hb
          -- Open subset of `U` where `Ψ x' ∈ powerBox`, `jacDet ≠ 0`, `ineqs > 0`
          let G : Set (Fin (n + m) → ℝ) :=
            powerBox n m ∩
              {z | evalPowerPolyVec exps (jacDetPoly exps Q.piece.e Q.piece.H) z ≠ 0} ∩
              {z | ∀ g ∈ Q.piece.ineqs, 0 < evalPowerPolyVec exps g z}
          have hG_open : IsOpen G := by
            have hEqG : G = powerBox n m ∩
                {z | z ∈ posYDomain n m ∧
                  evalPowerPolyVec exps (jacDetPoly exps Q.piece.e Q.piece.H) z ≠ 0} ∩
                {z | z ∈ posYDomain n m ∧
                  ∀ g ∈ Q.piece.ineqs, 0 < evalPowerPolyVec exps g z} := by
              ext z
              simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq]
              exact ⟨fun ⟨⟨hb, hj⟩, hi⟩ ↦
                ⟨⟨hb, powerBox_subset_posYDomain n m hb, hj⟩,
                  powerBox_subset_posYDomain n m hb, hi⟩,
                fun ⟨⟨hb, _, hj⟩, _, hi⟩ ↦ ⟨⟨hb, hj⟩, hi⟩⟩
            rw [hEqG]
            exact ((isOpen_powerBox n m).inter
              (isOpen_inter_evalPowerPolyVec_ne_zero exps _)).inter
              (isOpen_inter_evalPowerPolyVec_pos exps Q.piece.ineqs)
          have hz₀_G : z₀ ∈ G := ⟨⟨hz₀_box, hjac₀⟩, hineqs₀⟩
          let U₀ : Set (Fin n → ℝ) := U ∩ Ψ ⁻¹' G
          have hU₀_open : IsOpen U₀ := by
            rw [isOpen_iff_mem_nhds]
            intro u hu
            exact Filter.inter_mem (hU_open.mem_nhds hu.1)
              ((hΨ_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds
                (hG_open.mem_nhds hu.2))
          have hx_U₀ : x ∈ U₀ := ⟨hu₀_eq ▸ hx₀_U, by
            simp only [Set.mem_preimage, ← hu₀_eq, hΨx₀]; exact hz₀_G⟩
          obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU₀_open x hx_U₀
          -- Find a point `z₁ ∈ M ∩ W_ch` with `xCoord z₁ ∈ Metric.ball x δ`
          let W₁ : Set (Fin (n + m) → ℝ) := W_ch ∩ xCoord ⁻¹' Metric.ball x δ
          have hW₁_open : IsOpen W₁ := hW_ch_open.inter
            (Metric.isOpen_ball.preimage
              (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)))
          have hz₀_W₁ : z₀ ∈ W₁ := ⟨hz₀_Wch, by
            simp only [Set.mem_preimage, hx₀_eq, Metric.mem_ball, dist_self]; exact hδ⟩
          obtain ⟨z₁, hz₁_W₁, hz₁_M⟩ :=
            _root_.mem_closure_iff.mp hz₀_cl W₁ hW₁_open hz₀_W₁
          let x₁ : Fin n → ℝ := xCoord z₁
          have hx₁_ball : x₁ ∈ Metric.ball x δ := hz₁_W₁.2
          have hΨx₁ : Ψ x₁ = z₁ := by
            have h1 :=
              (hW_ch_inv z₁ hz₁_W₁.1 (fun a ↦ Q.piece.H_zero z₁ hz₁_M (Q.rowEmb a))).2
            have h2 : (fun b : Fin n ↦ z₁ (eStd (Sum.inr b))) = x₁ := by
              ext b; simp [x₁, xCoord_def, eStd]
            rwa [h2] at h1
          -- `Q.rowEmb` is bijective since `Q.piece.c = m`, so `Q.piece.H` vanishes on `Ψ '' ball`
          have hrow_bij : Function.Bijective Q.rowEmb := by
            have hinj : Function.Injective Q.rowEmb := by
              intro a b hab
              by_contra hne
              apply Q.hyDet z₁ hz₁_M
              rw [yJacDetPoly_def, yJacMinorPoly_def, evalPowerPolyVec_det]
              exact Matrix.det_zero_of_row_eq hne (funext fun col ↦ by simp [hab])
            have hsurj : Function.Surjective Q.rowEmb := by
              have hcard_eq : Fintype.card (Fin m) = Fintype.card (Fin Q.piece.c) := by
                simp [hcm_eq]
              exact ((Fintype.bijective_iff_injective_and_card Q.rowEmb).mpr
                ⟨hinj, hcard_eq⟩).2
            exact ⟨hinj, hsurj⟩
          have hΨ_H : ∀ x' ∈ Metric.ball x δ, ∀ r : Fin Q.piece.c,
              evalPowerPolyVec exps (Q.piece.H r) (Ψ x') = 0 := fun x' hx' r ↦ by
            obtain ⟨a, rfl⟩ := hrow_bij.2 r
            exact (hΨ_props x' (hball_sub hx').1).2.2.1 a
          -- By `Q.piece.hopen z₁` and real-analytic continuation on `Metric.ball x δ`,
          -- every `f ∈ Q.piece.extraEqs` vanishes on `Ψ '' Metric.ball x δ`!
          obtain ⟨W_op, hW_op_open, hz₁_Wop, hW_op⟩ := Q.piece.hopen z₁ hz₁_M
          have hΨ_extra : ∀ x' ∈ Metric.ball x δ, ∀ f ∈ Q.piece.extraEqs,
              evalPowerPolyVec exps f (Ψ x') = 0 := by
            intro x' hx' f hf
            have han :
                AnalyticOnNhd ℝ (fun u ↦ evalPowerPolyVec exps f (Ψ u)) (Metric.ball x δ) :=
              fun u hu ↦ (analyticAt_evalPowerPolyVec exps f
                (powerBox_subset_posYDomain n m (hball_sub hu).2.1.1)).comp_of_eq
                (hΨ_an u (hball_sub hu).1) rfl
            have hev : (fun u ↦ evalPowerPolyVec exps f (Ψ u)) =ᶠ[𝓝 x₁] 0 := by
              have hΨ_cont :=
                (hΨ_an x₁ (hball_sub hx₁_ball).1).differentiableAt.continuousAt
              have hnhd : Ψ ⁻¹' W_op ∩ Metric.ball x δ ∈ 𝓝 x₁ :=
                Filter.inter_mem
                  (hΨ_cont.preimage_mem_nhds
                    (by rw [hΨx₁]; exact hW_op_open.mem_nhds hz₁_Wop))
                  (Metric.isOpen_ball.mem_nhds hx₁_ball)
              exact Filter.eventually_of_mem hnhd fun u ⟨huW, hub⟩ ↦
                (hW_op (Ψ u) huW (hΨ_H u hub)).2.2.1 f hf
            have hconn : IsPreconnected (Metric.ball x δ) := (convex_ball x δ).isPreconnected
            exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx₁_ball hev hx'
          -- Hence `Metric.ball x δ ⊆ xCoord '' M`, contradicting `x ∈ frontier (xCoord '' M)`!
          have hball_M : Metric.ball x δ ⊆ xCoord '' M := fun x' hx' ↦ by
            have hxG := (hball_sub hx').2
            refine ⟨Ψ x', ⟨hxG.1.1, hΨ_H x' hx', hΨ_extra x' hx', hxG.1.2, hxG.2⟩, ?_⟩
            ext i
            have h1 := (hΨ_props x' (hball_sub hx').1).2.1 i
            simpa only [xCoord_def, eStd, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr,
              finSumFinEquiv_apply_left] using h1
          exact hxFr.2 (interior_maximal hball_M Metric.isOpen_ball (Metric.mem_ball_self hδ))
  · refine ⟨∅, ?_, isGoodCover_empty exps⟩
    have hempty : M = ∅ := Set.not_nonempty_iff_eq_empty.mp hMne
    change frontier (xCoord '' M) ∩ openUnitCube n ⊆ ∅
    rw [hempty]
    simp

/-! ### 5. Frontier Cover for `basicPowerSet` and Full Restricted Power Complement Closure -/

/-- Frontier cover for any `basicPowerSet exps eqs ineqs` in `(-1, 1)^n × (1/2, 2)^m`. -/
theorem exists_goodCover_frontier_basicPowerSet {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    ∃ W : Set (Fin n → ℝ),
      frontier (Prod.fst '' basicPowerSet exps eqs ineqs) ∩ openUnitCube n ⊆ W ∧
      IsGoodCover exps W := by
  classical
  cases m with
  | zero =>
    obtain ⟨M, d, P, hEq⟩ := exists_smoothDecomp_basicPowerSet exps eqs ineqs
    have hproj : Prod.fst '' basicPowerSet exps eqs ineqs =
        ⋃ k : Fin M, xCoord '' (P k).toSet := by
      ext x
      simp only [Set.mem_image, Set.mem_iUnion, Prod.exists]
      constructor
      · rintro ⟨x', y, hp, rfl⟩
        rw [hEq] at hp
        obtain ⟨k, w, hw, hwp⟩ := Set.mem_iUnion.mp hp
        exact ⟨k, w, hw, congrArg Prod.fst hwp⟩
      · rintro ⟨k, z, hz, rfl⟩
        exact ⟨xCoord z, yCoord z, hEq.symm ▸ Set.mem_iUnion.mpr ⟨k, z, hz, rfl⟩, rfl⟩
    obtain ⟨W, hW_sub, hW_good⟩ := exists_goodCover_iUnion_fintype
      (fun k : Fin M ↦ exists_goodCover_frontier_m_zero exps (P k))
    refine ⟨W, ?_, hW_good⟩
    rw [hproj]
    rintro x ⟨hxFr, hxCube⟩
    have hfr_sub : frontier (⋃ k : Fin M, xCoord '' (P k).toSet) ⊆
        ⋃ k : Fin M, frontier (xCoord '' (P k).toSet) := by
      have hbi : ∀ t : Finset (Fin M),
          frontier (⋃ k ∈ t, xCoord '' (P k).toSet) ⊆
            ⋃ k ∈ t, frontier (xCoord '' (P k).toSet) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
          exact (frontier_union_subset _ _).trans
            ((Set.union_subset_union Set.inter_subset_left Set.inter_subset_right).trans
              (Set.union_subset_union_right _ ih))
      simpa only [Finset.mem_univ, Set.iUnion_true] using hbi Finset.univ
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hfr_sub hxFr)
    exact hW_sub (Set.mem_iUnion.mpr ⟨k, hk, hxCube⟩)
  | succ m =>
    obtain ⟨M, d, Q, hEq⟩ := exists_nonsingular_y_decomp_basicPowerSet exps eqs ineqs
    obtain ⟨W, hW_sub, hW_good⟩ := exists_goodCover_iUnion_fintype
      (fun k : Fin M ↦ exists_goodCover_frontier_nonsingY (Nat.succ_pos m) exps (Q k))
    refine ⟨W, ?_, hW_good⟩
    rw [hEq]
    rintro x ⟨hxFr, hxCube⟩
    have hfr_sub : frontier (⋃ k : Fin M, xCoord '' (Q k).piece.toSet) ⊆
        ⋃ k : Fin M, frontier (xCoord '' (Q k).piece.toSet) := by
      have hbi : ∀ t : Finset (Fin M),
          frontier (⋃ k ∈ t, xCoord '' (Q k).piece.toSet) ⊆
            ⋃ k ∈ t, frontier (xCoord '' (Q k).piece.toSet) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
          exact (frontier_union_subset _ _).trans
            ((Set.union_subset_union Set.inter_subset_left Set.inter_subset_right).trans
              (Set.union_subset_union_right _ ih))
      simpa only [Finset.mem_univ, Set.iUnion_true] using hbi Finset.univ
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hfr_sub hxFr)
    exact hW_sub (Set.mem_iUnion.mpr ⟨k, hk, hxCube⟩)

/-- **Gabrielov–Miller Complement Closure for Finite Restricted Power Families**: every
existentially definable set in `finiteRestrictedPowerFamily S` has existentially definable
complement. -/
theorem isExistentialDefinableIn_compl_finiteRestrictedPowerFamily (S : Finset ℝ)
    (n : ℕ) (E : Set (Fin n → ℝ))
    (hE : IsExistentialDefinableIn (finiteRestrictedPowerFamily S) E) :
    IsExistentialDefinableIn (finiteRestrictedPowerFamily S) Eᶜ := by
  classical
  let s : ℕ := S.card
  let eS : Fin s ≃ {r : ℝ // r ∈ S} :=
    (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin {r : ℝ // r ∈ S}).symm
  let exps : Fin s → ℝ := fun i ↦ (eS i).val
  have himg : Finset.univ.image exps = S := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exps]
    constructor
    · rintro ⟨i, rfl⟩; exact (eS i).property
    · intro hr; exact ⟨eS.symm ⟨r, hr⟩, by simp⟩
  rw [← himg] at hE ⊢
  refine compl_closed_finiteRestrictedPowerFamily_of_frontier_cover exps ?_ n E hE
  intro k m eqs ineqs
  obtain ⟨W, hW_sub, hW_good⟩ := exists_goodCover_frontier_basicPowerSet exps eqs ineqs
  exact ⟨W, hW_sub, hW_good.2.1, hW_good.2.2⟩

/-- **Gabrielov–Miller Complement Closure for `restrictedPowerFamily K`**: for every subfield
`K : Subfield ℝ`, every existentially definable set in `restrictedPowerFamily K` has existentially
definable complement. -/
theorem isExistentialDefinableIn_compl_restrictedPowerFamily (K : Subfield ℝ)
    (n : ℕ) (E : Set (Fin n → ℝ))
    (hE : IsExistentialDefinableIn (restrictedPowerFamily K) E) :
    IsExistentialDefinableIn (restrictedPowerFamily K) Eᶜ :=
  compl_closed_restrictedPowerFamily_of_finite
    isExistentialDefinableIn_compl_finiteRestrictedPowerFamily K n E hE

/-- **Model Completeness of the Restricted Power-Field Theory**: for every subfield
`K : Subfield ℝ`, `realExpansionTheory (restrictedPowerFamily K)` is model complete. -/
theorem isModelComplete_realExpansionTheory_restrictedPowerFamily (K : Subfield ℝ) :
    (realExpansionTheory (restrictedPowerFamily K)).IsModelComplete :=
  (hasExistentialDefinableElimination_iff_isModelComplete _).mp
    (hasExistentialDefinableElimination_iff_compl_closed.mpr
      (isExistentialDefinableIn_compl_restrictedPowerFamily K))

end Real
