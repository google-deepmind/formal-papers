module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.InteriorApexTriangles

/-!
# Sweep-Endpoint Ordering and Semicircle Apex-Triangle Bounds

This module proves the Kelly–Moser / Csima–Sawyer semicircle lower bounds on the number of
ordinary-apex triangles incident to a pseudoline `L₀` in a crossing pseudoline arrangement:

1. Strictly interior wires at the first event (`t = 0`) or last event (`t = numEvents - 1`) of a
   `SweepWitness` correspond to unique angles and hence ordinary vertices on `L₀`.
2. `PaperLib.LineArrangement.three_le_apexTriangleCount_of_ordinaryCountOn_eq_zero`:
   $t_2(L_0) = 0 \implies a_2(L_0) \ge 3$.
3. `PaperLib.LineArrangement.two_le_apexTriangleCount_of_ordinaryCountOn_eq_one`:
   $t_2(L_0) = 1 \implies a_2(L_0) \ge 2$.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
- L. M. Kelly and W. O. J. Moser, *On the number of ordinary lines determined by $n$ points*,
  Canad. J. Math. **10** (1958), 210–219, DOI `10.4153/CJM-1958-024-6`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped unitInterval LinearAlgebra.Projectivization
open Set Topology LineArrangement TauCeti

namespace PaperLib.LineArrangement

section SweepOrderingAndSemicircle

lemma permAt_gt_after_crossing_of_W {n : ℕ} (W : WiringDiagram n) {i j : Fin n} (hij : i < j)
    {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) :
    ∀ k, t₀.val < k → k ≤ W.numEvents → W.permAt k j < W.permAt k i := by
  intro k htk hk
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = t₀.val + 1 + d := ⟨k - (t₀.val + 1), by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [W.permAt_succ_of_lt t₀.isLt]
    simp only [Equiv.trans_apply]
    obtain ⟨hi, hj⟩ := (huniq t₀).mpr rfl
    exact (reverseIntervalPerm_lt_iff_of_both (W.rightIdx_lt t₀) hj hi).mpr
      (W.permAt_lt_before_crossing hij huniq t₀.val le_rfl)
  | succ d ih =>
    have hm : t₀.val + 1 + d < W.numEvents := by omega
    have hstep : t₀.val + 1 + (d + 1) = (t₀.val + 1 + d) + 1 := by omega
    rw [hstep, W.permAt_succ_of_lt hm]
    simp only [Equiv.trans_apply]
    have hnot : ¬ (W.inEvent ⟨t₀.val + 1 + d, hm⟩ j ∧ W.inEvent ⟨t₀.val + 1 + d, hm⟩ i) := by
      rw [and_comm, huniq ⟨t₀.val + 1 + d, hm⟩]
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv; omega
    exact (reverseIntervalPerm_lt_iff_of_not_both (W.rightIdx_lt ⟨t₀.val + 1 + d, hm⟩) hnot).mpr
      (ih (by omega) (by omega))

lemma sweep_crossing_lt_iff {n : ℕ} {C : AntipodalCrosscut n} (S : C.SweepWitness)
    {i j : Fin n} (hang : C.angle (S.eSort i) < C.angle (S.eSort j)) :
    S.W.permAt S.W.numEvents j < S.W.permAt S.W.numEvents i := by
  have hij : i < j := lt_of_not_ge fun hge ↦ not_le_of_gt hang (S.angle_mono hge)
  have hsl : S.W.slope i ≠ S.W.slope j := fun h ↦ hang.ne ((S.slope_eq_iff i j).mp h)
  obtain ⟨t₀, ht₀_spec, ht₀_uniq⟩ := S.W.existsUnique_crossing i j hsl
  exact permAt_gt_after_crossing_of_W S.W hij
    (fun t ↦ ⟨fun h ↦ ht₀_uniq t h, fun h ↦ h ▸ ht₀_spec⟩) S.W.numEvents t₀.isLt le_rfl

lemma sweep_parallel_end_lt {n : ℕ} {C : AntipodalCrosscut n} (S : C.SweepWitness)
    {i j : Fin n} (hij : i < j) (hang : C.angle (S.eSort i) = C.angle (S.eSort j)) :
    S.W.permAt S.W.numEvents i < S.W.permAt S.W.numEvents j :=
  S.W.permAt_lt_of_parallel hij ((S.slope_eq_iff i j).mpr hang) S.W.numEvents le_rfl

lemma inEvent_iff_end_slot_of_last {n : ℕ} (W : WiringDiagram n) (hpos : 0 < W.numEvents)
    (i : Fin n) :
    let tlast : Fin W.numEvents := ⟨W.numEvents - 1, by omega⟩
    W.inEvent tlast i ↔
      W.leftIdx tlast ≤ (W.permAt W.numEvents i).val ∧
      (W.permAt W.numEvents i).val ≤ W.rightIdx tlast := by
  intro tlast
  have hstep : W.numEvents = tlast.val + 1 := by dsimp [tlast]; omega
  rw [hstep, W.permAt_succ_of_lt tlast.isLt]
  simp only [Equiv.trans_apply]
  constructor
  · intro hi
    have h1 := hi.1
    have h2 := hi.2
    have hval := reverseIntervalPerm_apply_of_mem (W.rightIdx_lt tlast) h1 h2
    rw [hval]; omega
  · intro hmem
    by_contra hnot
    have hval := reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt tlast) hnot
    rw [hval] at hmem
    exact hnot hmem

lemma angle_lt_of_inEvent_lt {n : ℕ} {C : AntipodalCrosscut n} (S : C.SweepWitness)
    {t : Fin S.W.numEvents} {i j : Fin n}
    (hi : S.W.inEvent t i) (hj : S.W.inEvent t j)
    (hslot : S.W.permAt t.val i < S.W.permAt t.val j) :
    C.angle (S.eSort i) < C.angle (S.eSort j) := by
  have hne : i ≠ j := fun h ↦ hslot.ne (congrArg (S.W.permAt t.val) h)
  have hsl : S.W.slope i ≠ S.W.slope j := fun h ↦ hne (S.W.parallel_disjoint t i j h hi hj)
  have hang_ne : C.angle (S.eSort i) ≠ C.angle (S.eSort j) := fun h ↦
    hsl ((S.slope_eq_iff i j).mpr h)
  have hij : i < j := by
    by_contra hnot
    have hji : j < i := lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
    obtain ⟨t₀, ht₀_spec, ht₀_uniq⟩ := S.W.existsUnique_crossing j i hsl.symm
    have ht_eq : t = t₀ := ht₀_uniq t ⟨hj, hi⟩
    have hlt := S.W.permAt_lt_before_crossing hji
      (fun t' ↦ ⟨fun h ↦ ht₀_uniq t' h, fun h ↦ h ▸ ht₀_spec⟩) t.val (ht_eq ▸ le_rfl)
    exact lt_asymm hslot hlt
  exact lt_of_le_of_ne (S.angle_mono hij.le) hang_ne

lemma mem_ordinaryVerticesOn_iff_angle_unique
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (m : Fin n) :
    R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ) ∈ ordinaryVerticesOn 𝒜 L₀ ↔
      ∀ k : Fin n, R.C.angle k = R.C.angle m → k = m := by
  classical
  let θ : ↥(range R.C.angle) := ⟨R.C.angle m, m, rfl⟩
  let p : ℙ ℝ (Fin 3 → ℝ) := (R.eV (.inr θ)).val
  have hp_eq : p = R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ) := R.Φ_eV_inr θ
  have hp_vert : p ∈ vertices 𝒜 := (R.eV (.inr θ)).property
  have hp_L₀ : p ∈ L₀ := hp_eq ▸ R.Φ_param_mem _
  have hinc_set : {M ∈ 𝒜 | p ∈ M} =
      insert L₀ ((fun k : Fin n ↦ (R.eL k.castSucc).val) ''
        {k : Fin n | R.C.angle k = R.C.angle m}) := by
    ext M; constructor
    · rintro ⟨hM, hpM⟩
      let a : Fin (n + 1) := R.eL.symm ⟨M, hM⟩
      have hMa : (R.eL a).val = M := congrArg Subtype.val (R.eL.apply_symm_apply ⟨M, hM⟩)
      revert hMa
      refine Fin.lastCases (fun hMa ↦ ?_) (fun k hMa ↦ ?_) a
      · exact Or.inl (by rw [← hMa, R.eL_last])
      · refine Or.inr ⟨k, ?_, hMa⟩
        have hmem_k : (R.eV (.inr θ)).val ∈ (R.eL k.castSucc).val := hMa.symm ▸ hpM
        exact (R.C.memVertex_inr_castSucc θ k).mp ((R.hinc (.inr θ) k.castSucc).mpr hmem_k)
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨hL₀, hp_L₀⟩
      · exact ⟨(R.eL k.castSucc).property,
          (R.hinc (.inr θ) k.castSucc).mp ((R.C.memVertex_inr_castSucc θ k).mpr hk)⟩
  have hL₀_not : L₀ ∉ (fun k : Fin n ↦ (R.eL k.castSucc).val) ''
      {k : Fin n | R.C.angle k = R.C.angle m} := by
    rintro ⟨k, -, hk⟩
    have := R.eL.injective (Subtype.ext (hk.trans (congrArg Subtype.val R.eL_last.symm)))
    exact Fin.castSucc_ne_last k this
  have hinj : Function.Injective (fun k : Fin n ↦ (R.eL k.castSucc).val) := fun k₁ k₂ h ↦
    Fin.castSucc_injective n (R.eL.injective (Subtype.ext h))
  have hfin_k : {k : Fin n | R.C.angle k = R.C.angle m}.Finite := Set.toFinite _
  have hmult : multiplicity 𝒜 p = 1 + {k : Fin n | R.C.angle k = R.C.angle m}.ncard := by
    rw [multiplicity_def, hinc_set, Set.ncard_insert_of_notMem hL₀_not (hfin_k.image _),
      Set.ncard_image_of_injective _ hinj]
    omega
  rw [← hp_eq, mem_ordinaryVerticesOn_iff]
  constructor
  · rintro ⟨-, hmult2, -⟩ k hk
    have hcard1 : {j : Fin n | R.C.angle j = R.C.angle m}.ncard = 1 := by omega
    obtain ⟨j₀, hj₀⟩ := Set.ncard_eq_one.mp hcard1
    have hm_in : m ∈ ({j₀} : Set (Fin n)) := by rw [← hj₀]; rfl
    have hk_in : k ∈ ({j₀} : Set (Fin n)) := by rw [← hj₀]; exact hk
    exact (mem_singleton_iff.mp hk_in).trans (mem_singleton_iff.mp hm_in).symm
  · intro huniq
    refine ⟨hp_vert, ?_, hp_L₀⟩
    have hset_eq : {j : Fin n | R.C.angle j = R.C.angle m} = {m} := by
      ext j; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨huniq j, fun h ↦ h ▸ rfl⟩
    rw [hmult, hset_eq, Set.ncard_singleton]

lemma strict_interior_first_is_ordinary
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    (hpos : 0 < S.W.numEvents) {k : Fin n}
    (hlo : S.W.leftIdx ⟨0, hpos⟩ < k.val) (hhi : k.val < S.W.rightIdx ⟨0, hpos⟩) :
    R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort k))) : ℂ) ∈ ordinaryVerticesOn 𝒜 L₀ := by
  let t₀ : Fin S.W.numEvents := ⟨0, hpos⟩
  let u_lo : Fin n := ⟨S.W.leftIdx t₀, lt_of_lt_of_le (S.W.lt_idx t₀) (S.W.rightIdx_lt t₀).le⟩
  let u_hi : Fin n := ⟨S.W.rightIdx t₀, S.W.rightIdx_lt t₀⟩
  have hlo_in : S.W.inEvent t₀ u_lo := by
    rw [WiringDiagram.inEvent_iff]; change S.W.leftIdx t₀ ≤ ((S.W.permAt 0) u_lo).val ∧ _
    rw [S.W.permAt_zero]; exact ⟨le_rfl, (S.W.lt_idx t₀).le⟩
  have hk_in : S.W.inEvent t₀ k := by
    rw [WiringDiagram.inEvent_iff]; change S.W.leftIdx t₀ ≤ ((S.W.permAt 0) k).val ∧ _
    rw [S.W.permAt_zero]; exact ⟨hlo.le, hhi.le⟩
  have hhi_in : S.W.inEvent t₀ u_hi := by
    rw [WiringDiagram.inEvent_iff]; change S.W.leftIdx t₀ ≤ ((S.W.permAt 0) u_hi).val ∧ _
    rw [S.W.permAt_zero]; exact ⟨(S.W.lt_idx t₀).le, le_rfl⟩
  have hang_lo : R.C.angle (S.eSort u_lo) < R.C.angle (S.eSort k) :=
    angle_lt_of_inEvent_lt S hlo_in hk_in (by
      change (S.W.permAt 0) u_lo < (S.W.permAt 0) k
      rw [S.W.permAt_zero]; exact Fin.lt_def.mpr hlo)
  have hang_hi : R.C.angle (S.eSort k) < R.C.angle (S.eSort u_hi) :=
    angle_lt_of_inEvent_lt S hk_in hhi_in (by
      change (S.W.permAt 0) k < (S.W.permAt 0) u_hi
      rw [S.W.permAt_zero]; exact Fin.lt_def.mpr hhi)
  rw [mem_ordinaryVerticesOn_iff_angle_unique]
  intro m hm
  let j := S.eSort.symm m
  have hj_eq : R.C.angle (S.eSort j) = R.C.angle (S.eSort k) := by simpa [j] using hm
  have hj_gt : u_lo < j := lt_of_not_ge fun hge ↦
    not_le_of_gt hang_lo (hj_eq ▸ S.angle_mono hge)
  have hj_lt : j < u_hi := lt_of_not_ge fun hge ↦
    not_le_of_gt hang_hi (hj_eq ▸ S.angle_mono hge)
  have hj_in : S.W.inEvent t₀ j := by
    rw [WiringDiagram.inEvent_iff]; change S.W.leftIdx t₀ ≤ ((S.W.permAt 0) j).val ∧ _
    rw [S.W.permAt_zero]; exact ⟨(Fin.lt_def.mp hj_gt).le, (Fin.lt_def.mp hj_lt).le⟩
  have hjk : j = k := S.W.parallel_disjoint t₀ j k ((S.slope_eq_iff j k).mpr hj_eq) hj_in hk_in
  rw [← S.eSort.apply_symm_apply m]; exact congrArg S.eSort hjk

lemma strict_interior_last_is_ordinary
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    (hpos : 0 < S.W.numEvents) {k : Fin n}
    (hlo : S.W.leftIdx ⟨S.W.numEvents - 1, by omega⟩ < (S.W.permAt (S.W.numEvents - 1) k).val)
    (hhi : (S.W.permAt (S.W.numEvents - 1) k).val < S.W.rightIdx ⟨S.W.numEvents - 1, by omega⟩) :
    R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort k))) : ℂ) ∈ ordinaryVerticesOn 𝒜 L₀ := by
  let tlast : Fin S.W.numEvents := ⟨S.W.numEvents - 1, by omega⟩
  let u_lo : Fin n := (S.W.permAt tlast.val).symm
    ⟨S.W.leftIdx tlast, lt_of_lt_of_le (S.W.lt_idx tlast) (S.W.rightIdx_lt tlast).le⟩
  let u_hi : Fin n := (S.W.permAt tlast.val).symm
    ⟨S.W.rightIdx tlast, S.W.rightIdx_lt tlast⟩
  have hlo_slot : (S.W.permAt tlast.val u_lo).val = S.W.leftIdx tlast := by simp [u_lo]
  have hhi_slot : (S.W.permAt tlast.val u_hi).val = S.W.rightIdx tlast := by simp [u_hi]
  have hlo_in : S.W.inEvent tlast u_lo := ⟨hlo_slot.ge, hlo_slot.le.trans (S.W.lt_idx tlast).le⟩
  have hk_in : S.W.inEvent tlast k := ⟨hlo.le, hhi.le⟩
  have hhi_in : S.W.inEvent tlast u_hi := ⟨(S.W.lt_idx tlast).le.trans hhi_slot.ge, hhi_slot.le⟩
  have hang_lo : R.C.angle (S.eSort u_lo) < R.C.angle (S.eSort k) :=
    angle_lt_of_inEvent_lt S hlo_in hk_in (Fin.lt_def.mpr (by rw [hlo_slot]; exact hlo))
  have hang_hi : R.C.angle (S.eSort k) < R.C.angle (S.eSort u_hi) :=
    angle_lt_of_inEvent_lt S hk_in hhi_in (Fin.lt_def.mpr (by rw [hhi_slot]; exact hhi))
  have hstep : S.W.numEvents = tlast.val + 1 := by dsimp [tlast]; omega
  have hend_hi : (S.W.permAt S.W.numEvents u_hi).val = S.W.leftIdx tlast := by
    rw [hstep, S.W.permAt_succ_val_of_inEvent hhi_in, hhi_slot]; omega
  have hend_lo : (S.W.permAt S.W.numEvents u_lo).val = S.W.rightIdx tlast := by
    rw [hstep, S.W.permAt_succ_val_of_inEvent hlo_in, hlo_slot]; omega
  rw [mem_ordinaryVerticesOn_iff_angle_unique]
  intro m hm
  let j := S.eSort.symm m
  have hj_eq : R.C.angle (S.eSort j) = R.C.angle (S.eSort k) := by simpa [j] using hm
  have h1 : S.W.permAt S.W.numEvents u_hi < S.W.permAt S.W.numEvents j :=
    sweep_crossing_lt_iff S (hj_eq.symm ▸ hang_hi)
  have h2 : S.W.permAt S.W.numEvents j < S.W.permAt S.W.numEvents u_lo :=
    sweep_crossing_lt_iff S (hj_eq.symm ▸ hang_lo)
  have hj_in : S.W.inEvent tlast j := (inEvent_iff_end_slot_of_last S.W hpos j).mpr
    ⟨by rw [← hend_hi]; exact (Fin.lt_def.mp h1).le,
     by rw [← hend_lo]; exact (Fin.lt_def.mp h2).le⟩
  have hjk : j = k := S.W.parallel_disjoint tlast j k ((S.slope_eq_iff j k).mpr hj_eq) hj_in hk_in
  rw [← S.eSort.apply_symm_apply m]; exact congrArg S.eSort hjk

lemma numEvents_pos_of_not_isPencil_at
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (_hnotp : ¬ IsPencil 𝒜) (_hn : 2 ≤ n)
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness) :
    0 < S.W.numEvents :=
  S.W.pos_numEvents

lemma first_event_size_two_apexTriangle
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (harr : IsLineArrangement 𝒜)
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    (hpos : 0 < S.W.numEvents)
    (hsize : S.W.rightIdx ⟨0, hpos⟩ = S.W.leftIdx ⟨0, hpos⟩ + 1) :
    let t₀ : Fin S.W.numEvents := ⟨0, hpos⟩
    let i : Fin n := ⟨S.W.leftIdx t₀, lt_of_lt_of_le (S.W.lt_idx t₀) (S.W.rightIdx_lt t₀).le⟩
    let j : Fin n := ⟨S.W.rightIdx t₀, S.W.rightIdx_lt t₀⟩
    R.C.angle (S.eSort i) < R.C.angle (S.eSort j) ∧
    (∀ k : Fin n, ¬ (R.C.angle (S.eSort i) < R.C.angle k ∧
      R.C.angle k < R.C.angle (S.eSort j))) ∧
    ∃ (T : Set ℂ), T ⊆ jordanInside R.C.curve ∧
      IsApexTriangle 𝒜 (R.Φ '' T) (R.Φ (S.evtVert t₀)) L₀ ∧
      (∀ θ ∈ Icc (R.C.angle (S.eSort i)) (R.C.angle (S.eSort j)),
        R.Φ (R.C.param (Circle.exp θ) : ℂ) ∈ frontier (R.Φ '' T)) ∧
      R.Φ (R.C.param 1 : ℂ) ∉ frontier (R.Φ '' T) ∧
      frontier T ∩ R.C.curve ⊆
        (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) '' Ioo 0 Real.pi ∧
      (frontier T ∩ R.C.curve).Nonempty := by
  intro t₀ i j
  have hi : S.W.inEvent t₀ i := by
    rw [WiringDiagram.inEvent_iff]; change S.W.leftIdx t₀ ≤ ((S.W.permAt 0) i).val ∧ _
    rw [S.W.permAt_zero]; exact ⟨le_rfl, (S.W.lt_idx t₀).le⟩
  have hj : S.W.inEvent t₀ j := by
    rw [WiringDiagram.inEvent_iff]; change S.W.leftIdx t₀ ≤ ((S.W.permAt 0) j).val ∧ _
    rw [S.W.permAt_zero]; exact ⟨(S.W.lt_idx t₀).le, le_rfl⟩
  have hang : R.C.angle (S.eSort i) < R.C.angle (S.eSort j) :=
    angle_lt_of_inEvent_lt S hi hj (by
      change (S.W.permAt 0) i < (S.W.permAt 0) j
      rw [S.W.permAt_zero]; exact Fin.lt_def.mpr (S.W.lt_idx t₀))
  have hno_mid : ∀ k : Fin n, ¬ (R.C.angle (S.eSort i) < R.C.angle k ∧
      R.C.angle k < R.C.angle (S.eSort j)) := by
    rintro k ⟨h1, h2⟩
    let m := S.eSort.symm k
    have hmk : R.C.angle (S.eSort m) = R.C.angle k := by simp [m]
    have hmi : i < m := lt_of_not_ge fun hge ↦ not_le_of_gt h1 (hmk ▸ S.angle_mono hge)
    have hmj : m < j := lt_of_not_ge fun hge ↦ not_le_of_gt h2 (hmk ▸ S.angle_mono hge)
    have h1' : S.W.leftIdx t₀ < m.val := hmi
    have h2' : m.val < S.W.rightIdx t₀ := hmj
    have hs : S.W.rightIdx t₀ = S.W.leftIdx t₀ + 1 := hsize
    omega
  exact ⟨hang, hno_mid, exists_apexTriangle_boundary_top harr R S hi hj hsize hang hno_mid
    (fun t' ht' ↦ False.elim (Nat.not_lt_zero t'.val ht'))
    (fun t' ht' ↦ False.elim (Nat.not_lt_zero t'.val ht'))⟩

lemma last_event_size_two_apexTriangle
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (harr : IsLineArrangement 𝒜)
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    (hpos : 0 < S.W.numEvents)
    (hsize : S.W.rightIdx ⟨S.W.numEvents - 1, by omega⟩ =
      S.W.leftIdx ⟨S.W.numEvents - 1, by omega⟩ + 1) :
    let tlast : Fin S.W.numEvents := ⟨S.W.numEvents - 1, by omega⟩
    ∃ (T : Set ℂ), T ⊆ jordanInside R.C.curve ∧
      IsApexTriangle 𝒜 (R.Φ '' T) (R.Φ (S.evtVert tlast)) L₀ ∧
      R.Φ (R.C.param 1 : ℂ) ∉ frontier (R.Φ '' T) ∧
      frontier T ∩ R.C.curve ⊆
        (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) '' Ioo Real.pi (2 * Real.pi) ∧
      (frontier T ∩ R.C.curve).Nonempty := by
  intro tlast
  let i : Fin n := (S.W.permAt tlast.val).symm
    ⟨S.W.leftIdx tlast, lt_of_lt_of_le (S.W.lt_idx tlast) (S.W.rightIdx_lt tlast).le⟩
  let j : Fin n := (S.W.permAt tlast.val).symm
    ⟨S.W.rightIdx tlast, S.W.rightIdx_lt tlast⟩
  have hi_slot : (S.W.permAt tlast.val i).val = S.W.leftIdx tlast := by simp [i]
  have hj_slot : (S.W.permAt tlast.val j).val = S.W.rightIdx tlast := by simp [j]
  have hi : S.W.inEvent tlast i := ⟨hi_slot.ge, hi_slot.le.trans (S.W.lt_idx tlast).le⟩
  have hj : S.W.inEvent tlast j := ⟨(S.W.lt_idx tlast).le.trans hj_slot.ge, hj_slot.le⟩
  have hang : R.C.angle (S.eSort i) < R.C.angle (S.eSort j) :=
    angle_lt_of_inEvent_lt S hi hj
      (Fin.lt_def.mpr (by rw [hi_slot, hj_slot]; exact S.W.lt_idx tlast))
  have hstep : S.W.numEvents = tlast.val + 1 := by dsimp [tlast]; omega
  have hend_j : (S.W.permAt S.W.numEvents j).val = S.W.leftIdx tlast := by
    rw [hstep, S.W.permAt_succ_val_of_inEvent hj, hj_slot]; omega
  have hend_i : (S.W.permAt S.W.numEvents i).val = S.W.rightIdx tlast := by
    rw [hstep, S.W.permAt_succ_val_of_inEvent hi, hi_slot]; omega
  have hno_mid : ∀ k : Fin n, ¬ (R.C.angle (S.eSort i) < R.C.angle k ∧
      R.C.angle k < R.C.angle (S.eSort j)) := by
    rintro k ⟨h1, h2⟩
    let m := S.eSort.symm k
    have hmk : R.C.angle (S.eSort m) = R.C.angle k := by simp [m]
    have hjm : S.W.permAt S.W.numEvents j < S.W.permAt S.W.numEvents m :=
      sweep_crossing_lt_iff S (hmk.symm ▸ h2)
    have hmi : S.W.permAt S.W.numEvents m < S.W.permAt S.W.numEvents i :=
      sweep_crossing_lt_iff S (hmk.symm ▸ h1)
    have h1' : S.W.leftIdx tlast < (S.W.permAt S.W.numEvents m).val :=
      hend_j ▸ Fin.lt_def.mp hjm
    have h2' : (S.W.permAt S.W.numEvents m).val < S.W.rightIdx tlast :=
      hend_i ▸ Fin.lt_def.mp hmi
    have hs : S.W.rightIdx tlast = S.W.leftIdx tlast + 1 := hsize
    omega
  exact exists_apexTriangle_boundary_bot harr R S hi hj hsize hang hno_mid
    (fun t' ht' ↦ False.elim (by
      have := t'.isLt; have : tlast.val < t'.val := ht'; dsimp [tlast] at this; omega))
    (fun t' ht' ↦ False.elim (by
      have := t'.isLt; have : tlast.val < t'.val := ht'; dsimp [tlast] at this; omega))

lemma ne_of_upper_lower_triangles
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) {T₁ T₂ : Set ℂ}
    (hT₁ : T₁ ⊆ jordanInside R.C.curve) (hT₂ : T₂ ⊆ jordanInside R.C.curve)
    (hup : frontier T₁ ∩ R.C.curve ⊆ (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) '' Ioo 0 Real.pi)
    (hne : (frontier T₁ ∩ R.C.curve).Nonempty)
    (hlo : frontier T₂ ∩ R.C.curve ⊆
      (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) '' Ioo Real.pi (2 * Real.pi)) :
    R.Φ '' T₁ ≠ R.Φ '' T₂ := by
  intro hEq
  have hT_eq : T₁ = T₂ := by
    ext z; constructor
    · intro hz
      have hmem : R.Φ z ∈ R.Φ '' T₂ := hEq ▸ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hzw⟩ := hmem
      exact R.Φ_bij_inside.injOn (hT₂ hw) (hT₁ hz) hzw ▸ hw
    · intro hz
      have hmem : R.Φ z ∈ R.Φ '' T₁ := hEq.symm ▸ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hzw⟩ := hmem
      exact R.Φ_bij_inside.injOn (hT₁ hw) (hT₂ hz) hzw ▸ hw
  obtain ⟨z, hz⟩ := hne
  obtain ⟨θ₁, hθ₁, hz₁⟩ := hup hz
  obtain ⟨θ₂, hθ₂, hz₂⟩ := hlo (hT_eq ▸ hz)
  have hexp : Circle.exp θ₁ = Circle.exp θ₂ :=
    R.C.param.injective (Subtype.ext (hz₁.trans hz₂.symm))
  have hθ₂' : θ₂ - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  have hneg : Circle.exp θ₁ = -Circle.exp (θ₂ - Real.pi) := by
    rw [← circle_exp_add_pi, sub_add_cancel]; exact hexp
  exact circle_exp_ne_neg_of_mem_Ioo hθ₁ hθ₂' hneg

/-- **Semicircle bound for `t₂(L₀) = 0`**: every line containing no ordinary vertices is the base
of at least `3` ordinary-apex triangles. -/
theorem three_le_apexTriangleCount_of_ordinaryCountOn_eq_zero
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} (hL₀ : L₀ ∈ 𝒜)
    (ht0 : ordinaryCountOn 𝒜 L₀ = 0) :
    3 ≤ apexTriangleCount 𝒜 L₀ := by
  have hno_ord : ∀ p, p ∉ ordinaryVerticesOn 𝒜 L₀ := fun p hp ↦ by
    have hfin_o : (ordinaryVerticesOn 𝒜 L₀).Finite :=
      (finite_vertices hfin hcross.isLineArrangement).subset fun _ h ↦
        (mem_ordinaryVerticesOn_iff.mp h).1
    have hpos := (Set.ncard_pos hfin_o).mpr ⟨p, hp⟩
    rw [ordinaryCountOn_def] at ht0; omega
  have h3 : 3 ≤ 𝒜.ncard := by
    by_contra! hlt
    have := three_le_ncard_of_not_isPencil hcross.isLineArrangement (by
      have hne : 𝒜.ncard ≠ 0 := (Set.ncard_pos hfin).mpr ⟨L₀, hL₀⟩ |>.ne'
      by_cases h1 : 𝒜.ncard = 1
      · obtain ⟨L, hL⟩ := Set.ncard_eq_one.mp h1
        obtain ⟨q, hq⟩ := (hcross.isTopologicalLineArrangement.isPseudoline hL₀).nonempty
        exact False.elim (hnotp (isPencil_iff.mpr ⟨q, fun M hM ↦ by
          have : M = L₀ := by
            rw [hL, mem_singleton_iff] at hM hL₀; exact hM.trans hL₀.symm
          exact this ▸ hq⟩))
      · omega) hnotp
    omega
  obtain ⟨R⟩ := exists_antipodalCrosscutRealization_at hfin hcross.isTopologicalLineArrangement
    (by omega) hnotp L₀ hL₀
  have hn2 : 2 ≤ 𝒜.ncard - 1 := by omega
  obtain ⟨S⟩ := R.C.exists_sweepWitness
  have hpos := S.W.pos_numEvents
  have hsize0 : S.W.rightIdx ⟨0, hpos⟩ = S.W.leftIdx ⟨0, hpos⟩ + 1 := by
    have hlt := S.W.lt_idx ⟨0, hpos⟩
    by_contra hne
    have hmid : S.W.leftIdx ⟨0, hpos⟩ + 1 < S.W.rightIdx ⟨0, hpos⟩ := by omega
    let k : Fin (𝒜.ncard - 1) := ⟨S.W.leftIdx ⟨0, hpos⟩ + 1,
      lt_trans hmid (S.W.rightIdx_lt ⟨0, hpos⟩)⟩
    exact hno_ord _ (strict_interior_first_is_ordinary R S hpos (k := k) (Nat.lt_succ_self _) hmid)
  obtain ⟨hang, hno_mid, T₁, -, hApex₁, hfr₁, -, -, -⟩ :=
    first_event_size_two_apexTriangle hcross.isLineArrangement R S hpos hsize0
  let i₀ : Fin (𝒜.ncard - 1) :=
    ⟨S.W.leftIdx ⟨0, hpos⟩, lt_of_lt_of_le (S.W.lt_idx ⟨0, hpos⟩) (S.W.rightIdx_lt ⟨0, hpos⟩).le⟩
  let j₀ : Fin (𝒜.ncard - 1) := ⟨S.W.rightIdx ⟨0, hpos⟩, S.W.rightIdx_lt ⟨0, hpos⟩⟩
  set φ : ℝ := (R.C.angle (S.eSort i₀) + R.C.angle (S.eSort j₀)) / 2 with hφ_def
  have hφ_Ioo : φ ∈ Ioo (R.C.angle (S.eSort i₀)) (R.C.angle (S.eSort j₀)) :=
    ⟨by linarith [hang], by linarith [hang]⟩
  have hφ_pi : φ ∈ Ico 0 Real.pi :=
    ⟨((R.C.angle_mem _).1.trans hφ_Ioo.1).le, hφ_Ioo.2.trans (R.C.angle_mem _).2⟩
  have hφ_av : ∀ k, R.C.angle k ≠ φ := fun k hk ↦ hno_mid k (hk.symm ▸ hφ_Ioo)
  let R' := R.rotate φ hφ_pi hφ_av
  obtain ⟨S'⟩ := R'.C.exists_sweepWitness
  have hpos' := S'.W.pos_numEvents
  have hsize0' : S'.W.rightIdx ⟨0, hpos'⟩ = S'.W.leftIdx ⟨0, hpos'⟩ + 1 := by
    have hlt := S'.W.lt_idx ⟨0, hpos'⟩
    by_contra hne
    have hmid : S'.W.leftIdx ⟨0, hpos'⟩ + 1 < S'.W.rightIdx ⟨0, hpos'⟩ := by omega
    let k : Fin (𝒜.ncard - 1) := ⟨S'.W.leftIdx ⟨0, hpos'⟩ + 1,
      lt_trans hmid (S'.W.rightIdx_lt ⟨0, hpos'⟩)⟩
    exact hno_ord _
      (strict_interior_first_is_ordinary R' S' hpos' (k := k) (Nat.lt_succ_self _) hmid)
  let tlast' : Fin S'.W.numEvents := ⟨S'.W.numEvents - 1, by omega⟩
  have hsizel' : S'.W.rightIdx tlast' = S'.W.leftIdx tlast' + 1 := by
    have hlt := S'.W.lt_idx tlast'
    by_contra hne
    have hmid : S'.W.leftIdx tlast' + 1 < S'.W.rightIdx tlast' := by omega
    let s : Fin (𝒜.ncard - 1) := ⟨S'.W.leftIdx tlast' + 1,
      lt_trans hmid (S'.W.rightIdx_lt tlast')⟩
    let k := (S'.W.permAt tlast'.val).symm s
    have hk_slot : (S'.W.permAt tlast'.val k).val = S'.W.leftIdx tlast' + 1 := by simp [k, s]
    exact hno_ord _ (strict_interior_last_is_ordinary R' S' hpos'
      (by change S'.W.leftIdx tlast' < (S'.W.permAt tlast'.val k).val; rw [hk_slot]; omega)
      (by change (S'.W.permAt tlast'.val k).val < S'.W.rightIdx tlast'; rw [hk_slot]; exact hmid))
  obtain ⟨-, -, T₂, hT₂_sub, hApex₂, -, hnot1₂, hup₂, hne₂⟩ :=
    first_event_size_two_apexTriangle hcross.isLineArrangement R' S' hpos' hsize0'
  obtain ⟨T₃, hT₃_sub, hApex₃, hnot1₃, hlo₃, -⟩ :=
    last_event_size_two_apexTriangle hcross.isLineArrangement R' S' hpos' hsizel'
  have hcut_eq : R'.Φ (R'.C.param 1 : ℂ) = R.Φ (R.C.param (Circle.exp φ) : ℂ) := by
    rw [R.rotate_Φ φ hφ_pi hφ_av, R.rotate_param_one φ hφ_pi hφ_av]
  have hcut_in₁ : R'.Φ (R'.C.param 1 : ℂ) ∈ frontier (R.Φ '' T₁) := by
    rw [hcut_eq]; exact hfr₁ φ ⟨hφ_Ioo.1.le, hφ_Ioo.2.le⟩
  have h12 : R.Φ '' T₁ ≠ R'.Φ '' T₂ := fun h ↦ hnot1₂ (h ▸ hcut_in₁)
  have h13 : R.Φ '' T₁ ≠ R'.Φ '' T₃ := fun h ↦ hnot1₃ (h ▸ hcut_in₁)
  have h23 : R'.Φ '' T₂ ≠ R'.Φ '' T₃ :=
    ne_of_upper_lower_triangles R' hT₂_sub hT₃_sub hup₂ hne₂ hlo₃
  have hsub : ({R.Φ '' T₁, R'.Φ '' T₂, R'.Φ '' T₃} : Set _) ⊆ apexTrianglesOn 𝒜 L₀ := by
    rintro F (rfl | rfl | rfl)
    · exact mem_apexTrianglesOn_iff.mpr ⟨_, hApex₁⟩
    · exact mem_apexTrianglesOn_iff.mpr ⟨_, hApex₂⟩
    · exact mem_apexTrianglesOn_iff.mpr ⟨_, hApex₃⟩
  have hcard3 : ({R.Φ '' T₁, R'.Φ '' T₂, R'.Φ '' T₃} : Set _).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  rw [apexTriangleCount_def]
  calc 3 = ({R.Φ '' T₁, R'.Φ '' T₂, R'.Φ '' T₃} : Set _).ncard := hcard3.symm
    _ ≤ (apexTrianglesOn 𝒜 L₀).ncard :=
      Set.ncard_le_ncard hsub (finite_apexTrianglesOn hfin hcross L₀)

/-- **Semicircle bound for `t₂(L₀) = 1`**: every line containing exactly one ordinary vertex is the
base of at least `2` ordinary-apex triangles. -/
theorem two_le_apexTriangleCount_of_ordinaryCountOn_eq_one
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} (hL₀ : L₀ ∈ 𝒜)
    (ht1 : ordinaryCountOn 𝒜 L₀ = 1) :
    2 ≤ apexTriangleCount 𝒜 L₀ := by
  rw [ordinaryCountOn_def] at ht1
  obtain ⟨p, hp_set⟩ := Set.ncard_eq_one.mp ht1
  have hp_ord : p ∈ ordinaryVerticesOn 𝒜 L₀ := by rw [hp_set]; exact mem_singleton p
  have hp_vert : p ∈ vertices 𝒜 := (mem_ordinaryVerticesOn_iff.mp hp_ord).1
  have hp_in_L₀ : p ∈ L₀ := (mem_ordinaryVerticesOn_iff.mp hp_ord).2.2
  have h3 : 3 ≤ 𝒜.ncard := by
    by_contra! hlt
    have := three_le_ncard_of_not_isPencil hcross.isLineArrangement (by
      have hne : 𝒜.ncard ≠ 0 := (Set.ncard_pos hfin).mpr ⟨L₀, hL₀⟩ |>.ne'
      by_cases h1 : 𝒜.ncard = 1
      · obtain ⟨L, hL⟩ := Set.ncard_eq_one.mp h1
        exact False.elim (hnotp (isPencil_iff.mpr ⟨p, fun M hM ↦ by
          have : M = L₀ := by rw [hL, mem_singleton_iff] at hM hL₀; exact hM.trans hL₀.symm
          exact this ▸ hp_in_L₀⟩))
      · omega) hnotp
    omega
  obtain ⟨R₀⟩ := exists_antipodalCrosscutRealization_at hfin hcross.isTopologicalLineArrangement
    (by omega) hnotp L₀ hL₀
  have hn2 : 2 ≤ 𝒜.ncard - 1 := by omega
  -- Find the unique wire `m_p` passing through `p`
  have hex_mp : ∃ m_p : Fin (𝒜.ncard - 1),
      R₀.Φ (R₀.C.param (Circle.exp (R₀.C.angle m_p)) : ℂ) = p := by
    obtain ⟨θ, hθ⟩ : ∃ θ : ↥(range R₀.C.angle), (R₀.eV (.inr θ)).val = p := by
      let v : ↥(vertices 𝒜) := ⟨p, hp_vert⟩
      rcases h : R₀.eV.symm v with z | θ
      · exfalso
        have hv_eq : R₀.Φ z.val = p := by
          rw [← R₀.Φ_eV_inl z, ← h]; exact congrArg Subtype.val (R₀.eV.apply_symm_apply v)
        exact R₀.Φ_bij_inside.mapsTo (R₀.C.affineVertices_subset_jordanInside z.property)
          (hv_eq.symm ▸ hp_in_L₀)
      · refine ⟨θ, ?_⟩
        rw [← h]; exact congrArg Subtype.val (R₀.eV.apply_symm_apply v)
    obtain ⟨m_p, hm_p⟩ := θ.property
    refine ⟨m_p, ?_⟩
    rw [← hθ, R₀.Φ_eV_inr θ, hm_p]
  obtain ⟨m_p, hm_p⟩ := hex_mp
  have huniq_mp : ∀ k : Fin (𝒜.ncard - 1), R₀.C.angle k = R₀.C.angle m_p → k = m_p :=
    (mem_ordinaryVerticesOn_iff_angle_unique R₀ m_p).mp (hm_p.symm ▸ hp_ord)
  obtain ⟨φ, hφ_pi, hφ_av, hmin_mp'⟩ := R₀.exists_cut_before m_p
  have hmin_mp : ∀ j : Fin (𝒜.ncard - 1), j ≠ m_p →
      (R₀.rotate φ hφ_pi hφ_av).C.angle m_p < (R₀.rotate φ hφ_pi hφ_av).C.angle j :=
    fun j hj ↦ hmin_mp' j (fun h ↦ hj (huniq_mp j h))
  let R := R₀.rotate φ hφ_pi hφ_av
  obtain ⟨S⟩ := R.C.exists_sweepWitness
  have hpos := S.W.pos_numEvents
  -- In `R`, `m_p` has strictly smallest angle, so `S.eSort 0 = m_p`!
  have h0_eq : S.eSort ⟨0, by omega⟩ = m_p := by
    by_contra hne
    have hlt := hmin_mp (S.eSort ⟨0, by omega⟩) hne
    have hle := S.angle_mono
      (show (⟨0, by omega⟩ : Fin (𝒜.ncard - 1)) ≤ S.eSort.symm m_p from Nat.zero_le _)
    dsimp only at hle
    rw [S.eSort.apply_symm_apply] at hle
    exact not_lt_of_ge hle hlt
  have huniq_in_R : ∀ k : Fin (𝒜.ncard - 1),
      R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort k))) : ℂ) ∈ ordinaryVerticesOn 𝒜 L₀ →
      k = ⟨0, by omega⟩ := by
    intro k hk
    have hkp : R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort k))) : ℂ) = p := by
      rw [hp_set, mem_singleton_iff] at hk; exact hk
    have hmp_p : R.Φ (R.C.param (Circle.exp (R.C.angle m_p)) : ℂ) = p := by
      have hne_L : (R₀.eL m_p.castSucc).val ≠ L₀ := fun h ↦
        Fin.castSucc_ne_last m_p
          (R₀.eL.injective (Subtype.ext (h.trans (congrArg Subtype.val R₀.eL_last.symm))))
      have h1 : R.Φ (R.C.param (Circle.exp (R.C.angle m_p)) : ℂ) ∈ (R₀.eL m_p.castSucc).val := by
        have hm := (R.hinc (.inr ⟨R.C.angle m_p, m_p, rfl⟩) m_p.castSucc).mp
          ((R.C.memVertex_inr_castSucc _ m_p).mpr rfl)
        rwa [R.Φ_eV_inr, R₀.rotate_eL φ hφ_pi hφ_av] at hm
      have h2 : p ∈ (R₀.eL m_p.castSucc).val := by
        have hm := (R₀.hinc (.inr ⟨R₀.C.angle m_p, m_p, rfl⟩) m_p.castSucc).mp
          ((R₀.C.memVertex_inr_castSucc _ m_p).mpr rfl)
        rwa [R₀.Φ_eV_inr, hm_p] at hm
      obtain ⟨u, -, huniq⟩ := isLineArrangement_iff.mp hcross.isLineArrangement
        _ (R₀.eL m_p.castSucc).property L₀ hL₀ hne_L
      exact (huniq _ ⟨h1, R.Φ_param_mem _⟩).trans (huniq _ ⟨h2, hp_in_L₀⟩).symm
    have hEq := hkp.trans hmp_p.symm
    rw [R.Φ_param_eq_iff] at hEq
    rcases hEq with h1 | h2
    · have hang_eq := circle_exp_eq_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h1
      by_contra hne0
      have hne_mp : S.eSort k ≠ m_p := fun h ↦ hne0 (S.eSort.injective (h.trans h0_eq.symm))
      exact (hmin_mp _ hne_mp).ne' hang_eq
    · exact False.elim (circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h2)
  -- At `t = 0`, wire `0` is at slot `0`, so cannot be strictly interior!
  have hsize0 : S.W.rightIdx ⟨0, hpos⟩ = S.W.leftIdx ⟨0, hpos⟩ + 1 := by
    have hlt := S.W.lt_idx ⟨0, hpos⟩
    by_contra hne
    have hmid : S.W.leftIdx ⟨0, hpos⟩ + 1 < S.W.rightIdx ⟨0, hpos⟩ := by omega
    let k : Fin (𝒜.ncard - 1) := ⟨S.W.leftIdx ⟨0, hpos⟩ + 1,
      lt_trans hmid (S.W.rightIdx_lt ⟨0, hpos⟩)⟩
    have hk0 := huniq_in_R k
      (strict_interior_first_is_ordinary R S hpos (k := k) (Nat.lt_succ_self _) hmid)
    have : k.val = 0 := congrArg Fin.val hk0
    dsimp [k] at this; omega
  -- At `t = last`, wire `0` has strictly smallest angle so ends at slot `n - 1`!
  have h0_end : (S.W.permAt S.W.numEvents ⟨0, by omega⟩).val = (𝒜.ncard - 1) - 1 := by
    have hgt : ∀ k : Fin (𝒜.ncard - 1), k ≠ ⟨0, by omega⟩ →
        S.W.permAt S.W.numEvents k < S.W.permAt S.W.numEvents ⟨0, by omega⟩ := fun k hk ↦
      sweep_crossing_lt_iff S (h0_eq.symm ▸ hmin_mp (S.eSort k)
        (fun h ↦ hk (S.eSort.injective (h.trans h0_eq.symm))))
    by_contra hne
    have hlt : (S.W.permAt S.W.numEvents ⟨0, by omega⟩).val < (𝒜.ncard - 1) - 1 := by
      have := (S.W.permAt S.W.numEvents ⟨0, by omega⟩).isLt; omega
    let top : Fin (𝒜.ncard - 1) := ⟨(𝒜.ncard - 1) - 1, by omega⟩
    let k := (S.W.permAt S.W.numEvents).symm top
    have hk_ne : k ≠ ⟨0, by omega⟩ := fun h ↦ by
      have : top = S.W.permAt S.W.numEvents ⟨0, by omega⟩ := by rw [← h]; simp [k]
      have hv := congrArg Fin.val this; dsimp [top] at hv; omega
    have hlt' := hgt k hk_ne
    have hkv : (S.W.permAt S.W.numEvents k).val = (𝒜.ncard - 1) - 1 := by simp [k, top]
    have : (S.W.permAt S.W.numEvents k).val < (S.W.permAt S.W.numEvents ⟨0, by omega⟩).val := hlt'
    omega
  let tlast : Fin S.W.numEvents := ⟨S.W.numEvents - 1, by omega⟩
  have hsizel : S.W.rightIdx tlast = S.W.leftIdx tlast + 1 := by
    have hlt := S.W.lt_idx tlast
    by_contra hne
    have hmid : S.W.leftIdx tlast + 1 < S.W.rightIdx tlast := by omega
    let s : Fin (𝒜.ncard - 1) := ⟨S.W.leftIdx tlast + 1, lt_trans hmid (S.W.rightIdx_lt tlast)⟩
    let k := (S.W.permAt tlast.val).symm s
    have hk_slot : (S.W.permAt tlast.val k).val = S.W.leftIdx tlast + 1 := by simp [k, s]
    have hk0 := huniq_in_R k (strict_interior_last_is_ordinary R S hpos
      (by change S.W.leftIdx tlast < (S.W.permAt tlast.val k).val; rw [hk_slot]; omega)
      (by change (S.W.permAt tlast.val k).val < S.W.rightIdx tlast; rw [hk_slot]; exact hmid))
    rw [hk0] at hk_slot
    have hstep : S.W.numEvents = tlast.val + 1 := by dsimp [tlast]; omega
    have h0_in : S.W.inEvent tlast ⟨0, by omega⟩ := by
      change S.W.leftIdx tlast ≤ (S.W.permAt tlast.val ⟨0, by omega⟩).val ∧
        (S.W.permAt tlast.val ⟨0, by omega⟩).val ≤ S.W.rightIdx tlast
      rw [hk_slot]; omega
    have hval := S.W.permAt_succ_val_of_inEvent h0_in
    rw [← hstep, h0_end, hk_slot] at hval
    have := S.W.rightIdx_lt tlast
    omega
  obtain ⟨-, -, T₁, hT₁_sub, hApex₁, -, -, hup₁, hne₁⟩ :=
    first_event_size_two_apexTriangle hcross.isLineArrangement R S hpos hsize0
  obtain ⟨T₂, hT₂_sub, hApex₂, -, hlo₂, -⟩ :=
    last_event_size_two_apexTriangle hcross.isLineArrangement R S hpos hsizel
  have h12 : R.Φ '' T₁ ≠ R.Φ '' T₂ :=
    ne_of_upper_lower_triangles R hT₁_sub hT₂_sub hup₁ hne₁ hlo₂
  have hsub : ({R.Φ '' T₁, R.Φ '' T₂} : Set _) ⊆ apexTrianglesOn 𝒜 L₀ := by
    rintro F (rfl | rfl)
    · exact mem_apexTrianglesOn_iff.mpr ⟨_, hApex₁⟩
    · exact mem_apexTrianglesOn_iff.mpr ⟨_, hApex₂⟩
  rw [apexTriangleCount_def, ← Set.ncard_pair h12]
  exact Set.ncard_le_ncard hsub (finite_apexTrianglesOn hfin hcross L₀)

end SweepOrderingAndSemicircle

end PaperLib.LineArrangement

end
