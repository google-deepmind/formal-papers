module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal

/-!
# Uniform Simplicial-Complex Triangulations and $P_1$ Nodal Witness

This module proves that the structured diagonal-split triangulation `TaylorHood.uniformTriMesh N hN`
of `(0, 1)²` (`N ≥ 1`) satisfies `IsTriangulationSimplicialComplex` and exhibits an explicit
non-vacuity witness at `N = 2` for `FiniteElement.p1NodalHat`, `FiniteElement.vertexStarArea`,
`FiniteElement.trapezoidalInner`, and `FiniteElement.existsUnique_homDirichlet_scalarPoisson`.

## Main declarations

* `FiniteElement.isTriangulationSimplicialComplex_uniformTriMesh`
* `FiniteElement.exists_uniformTriMesh2_p1Nodal_witness`

## References

* Fethi Ben Belgacem, *Optimisation approach for the Monge-Ampere equation*, arXiv:1701.05388
  (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open MeasureTheory Set
open PaperLib.FiniteElement

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section UniformTriMeshWitness

private lemma nat_le_of_div {N a b : ℕ} (hN : 0 < N) (h : (a : ℝ) / N ≤ (b : ℝ) / N) : a ≤ b := by
  exact_mod_cast (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mp h

private lemma nat_lt_of_div {N a b : ℕ} (hN : 0 < N) (h : (a : ℝ) / N < (b : ℝ) / N) : a < b := by
  exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mp h

private lemma gridPoint_mem_uniformTri_range {N : ℕ} (hN : 0 < N)
    {T : MeshSimplex[2]} (hT : T ∈ TaylorHood.uniformTriMesh N hN) {a b : ℕ}
    (hx : TaylorHood.gridPoint N a b ∈ T.closedInterior) :
    TaylorHood.gridPoint N a b ∈ Set.range T.points := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT
  · rw [TaylorHood.mem_lowerTri_closedInterior_iff] at hx
    have hax : (i : ℕ) ≤ a ∧ a ≤ (i : ℕ) + 1 :=
      ⟨nat_le_of_div hN hx.1, nat_le_of_div hN (by simpa using hx.2.1)⟩
    have hbx : (j : ℕ) ≤ b ∧ b ≤ (j : ℕ) + 1 :=
      ⟨nat_le_of_div hN hx.2.2.1, nat_le_of_div hN (by simpa using hx.2.2.2.1)⟩
    have hdiag : (b : ℤ) - j ≤ (a : ℤ) - i := by
      have h : ((b : ℝ) - j) / N ≤ ((a : ℝ) - i) / N := by
        simpa [TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one, sub_div] using hx.2.2.2.2
      exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp h
    rcases Nat.eq_or_lt_of_le hax.1 with rfl | _
    · have : b = j := by omega
      subst this; exact ⟨0, rfl⟩
    · have : a = (i : ℕ) + 1 := by omega
      subst this
      rcases Nat.eq_or_lt_of_le hbx.1 with rfl | _
      · exact ⟨1, rfl⟩
      · have : b = (j : ℕ) + 1 := by omega
        subst this; exact ⟨2, rfl⟩
  · rw [TaylorHood.mem_upperTri_closedInterior_iff] at hx
    have hax : (i : ℕ) ≤ a ∧ a ≤ (i : ℕ) + 1 :=
      ⟨nat_le_of_div hN hx.1, nat_le_of_div hN (by simpa using hx.2.1)⟩
    have hbx : (j : ℕ) ≤ b ∧ b ≤ (j : ℕ) + 1 :=
      ⟨nat_le_of_div hN hx.2.2.1, nat_le_of_div hN (by simpa using hx.2.2.2.1)⟩
    have hdiag : (a : ℤ) - i ≤ (b : ℤ) - j := by
      have h : ((a : ℝ) - i) / N ≤ ((b : ℝ) - j) / N := by
        simpa [TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one, sub_div] using hx.2.2.2.2
      exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp h
    rcases Nat.eq_or_lt_of_le hbx.1 with rfl | _
    · have : a = i := by omega
      subst this; exact ⟨0, rfl⟩
    · have : b = (j : ℕ) + 1 := by omega
      subst this
      rcases Nat.eq_or_lt_of_le hax.1 with rfl | _
      · exact ⟨2, rfl⟩
      · have : a = (i : ℕ) + 1 := by omega
        subst this; exact ⟨1, rfl⟩

private lemma cell_bounds_of_mem_uniformTri {N : ℕ} (hN : 0 < N)
    {T : MeshSimplex[2]} (hT : T ∈ TaylorHood.uniformTriMesh N hN) {x : TaylorHood.Vec2}
    (hx : x ∈ T.closedInterior) :
    ∃ i j : Fin N, (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N ∧
      (j : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / N ∧
      ((T = TaylorHood.lowerTri N hN i j ∧ x 1 - (j : ℝ) / N ≤ x 0 - (i : ℝ) / N) ∨
       (T = TaylorHood.upperTri N hN i j ∧ x 0 - (i : ℝ) / N ≤ x 1 - (j : ℝ) / N)) := by
  obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT
  · rw [TaylorHood.mem_lowerTri_closedInterior_iff] at hx
    exact ⟨i, j, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, Or.inl ⟨rfl, hx.2.2.2.2⟩⟩
  · rw [TaylorHood.mem_upperTri_closedInterior_iff] at hx
    exact ⟨i, j, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, Or.inr ⟨rfl, hx.2.2.2.2⟩⟩

private lemma mem_vert_segment_endpoints {N : ℕ} (hN : 0 < N) {a : ℕ} {j₁ : Fin N}
    {x : TaylorHood.Vec2} (hx0 : x 0 = (a : ℝ) / N) (hx1_lt1 : (j₁ : ℝ) / N < x 1)
    (hx1_lt2 : x 1 < ((j₁ : ℝ) + 1) / N) (T : MeshSimplex[2]) {i j : Fin N}
    (hxT : (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N ∧
      (j : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / N ∧
      ((T = TaylorHood.lowerTri N hN i j ∧ x 1 - (j : ℝ) / N ≤ x 0 - (i : ℝ) / N) ∨
       (T = TaylorHood.upperTri N hN i j ∧ x 0 - (i : ℝ) / N ≤ x 1 - (j : ℝ) / N))) :
    TaylorHood.gridPoint N a j₁ ∈ T.closedInterior ∧
      TaylorHood.gridPoint N a ((j₁ : ℕ) + 1) ∈ T.closedInterior := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj_eq : j = j₁ := Fin.ext <| by
    have h1 := nat_lt_of_div hN (a := j) (b := (j₁ : ℕ) + 1)
      (by push_cast; exact hxT.2.2.1.trans_lt hx1_lt2)
    have h2 := nat_lt_of_div hN (a := j₁) (b := (j : ℕ) + 1)
      (by push_cast; exact hx1_lt1.trans_le hxT.2.2.2.1)
    omega
  subst hj_eq
  rcases hxT.2.2.2.2 with ⟨rfl, hdiag⟩ | ⟨rfl, hdiag⟩
  · have hgt := nat_lt_of_div hN (a := i) (b := a)
      (by linarith [hx0, hdiag, hx1_lt1, hxT.2.2.1])
    have hle := nat_le_of_div hN (a := a) (b := (i : ℕ) + 1) (by simpa [hx0] using hxT.2.1)
    have ha_eq : a = (i : ℕ) + 1 := by omega
    subst ha_eq
    simp only [TaylorHood.mem_lowerTri_closedInterior_iff, TaylorHood.gridPoint_zero,
      TaylorHood.gridPoint_one, Nat.cast_add, Nat.cast_one]
    refine ⟨⟨?_, le_rfl, le_rfl, ?_, ?_⟩, ⟨?_, le_rfl, ?_, le_rfl, ?_⟩⟩
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [sub_self, add_div, add_sub_cancel_left]; exact div_nonneg zero_le_one hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [add_div, add_sub_cancel_left, add_div, add_sub_cancel_left]
  · have hlt := nat_lt_of_div hN (a := a) (b := (i : ℕ) + 1)
      (by push_cast; linarith [hx0, hdiag, hx1_lt2, hxT.2.2.2.1,
        add_div (i : ℝ) 1 N, add_div (j : ℝ) 1 N])
    have hge := nat_le_of_div hN (a := i) (b := a) (hx0 ▸ hxT.1)
    have ha_eq : a = (i : ℕ) := by omega
    subst ha_eq
    simp only [TaylorHood.mem_upperTri_closedInterior_iff, TaylorHood.gridPoint_zero,
      TaylorHood.gridPoint_one, Nat.cast_add, Nat.cast_one]
    refine ⟨⟨le_rfl, ?_, le_rfl, ?_, ?_⟩, ⟨le_rfl, ?_, ?_, le_rfl, ?_⟩⟩
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [sub_self, sub_self]
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [sub_self, add_div, add_sub_cancel_left]; exact div_nonneg zero_le_one hNpos.le

private lemma mem_horiz_segment_endpoints {N : ℕ} (hN : 0 < N) {b : ℕ} {i₁ : Fin N}
    {x : TaylorHood.Vec2} (hx1 : x 1 = (b : ℝ) / N) (hx0_lt1 : (i₁ : ℝ) / N < x 0)
    (hx0_lt2 : x 0 < ((i₁ : ℝ) + 1) / N) (T : MeshSimplex[2]) {i j : Fin N}
    (hxT : (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N ∧
      (j : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / N ∧
      ((T = TaylorHood.lowerTri N hN i j ∧ x 1 - (j : ℝ) / N ≤ x 0 - (i : ℝ) / N) ∨
       (T = TaylorHood.upperTri N hN i j ∧ x 0 - (i : ℝ) / N ≤ x 1 - (j : ℝ) / N))) :
    TaylorHood.gridPoint N i₁ b ∈ T.closedInterior ∧
      TaylorHood.gridPoint N ((i₁ : ℕ) + 1) b ∈ T.closedInterior := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hi_eq : i = i₁ := Fin.ext <| by
    have h1 := nat_lt_of_div hN (a := i) (b := (i₁ : ℕ) + 1)
      (by push_cast; exact hxT.1.trans_lt hx0_lt2)
    have h2 := nat_lt_of_div hN (a := i₁) (b := (i : ℕ) + 1)
      (by push_cast; exact hx0_lt1.trans_le hxT.2.1)
    omega
  subst hi_eq
  rcases hxT.2.2.2.2 with ⟨rfl, hdiag⟩ | ⟨rfl, hdiag⟩
  · have hlt := nat_lt_of_div hN (a := b) (b := (j : ℕ) + 1)
      (by push_cast; linarith [hx1, hdiag, hx0_lt2, hxT.2.1,
        add_div (i : ℝ) 1 N, add_div (j : ℝ) 1 N])
    have hge := nat_le_of_div hN (a := j) (b := b) (hx1 ▸ hxT.2.2.1)
    have hb_eq : b = (j : ℕ) := by omega
    subst hb_eq
    simp only [TaylorHood.mem_lowerTri_closedInterior_iff, TaylorHood.gridPoint_zero,
      TaylorHood.gridPoint_one, Nat.cast_add, Nat.cast_one]
    refine ⟨⟨le_rfl, ?_, le_rfl, ?_, ?_⟩, ⟨?_, le_rfl, le_rfl, ?_, ?_⟩⟩
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [sub_self, sub_self]
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [sub_self, add_div, add_sub_cancel_left]; exact div_nonneg zero_le_one hNpos.le
  · have hgt := nat_lt_of_div hN (a := j) (b := b)
      (by linarith [hx1, hdiag, hx0_lt1, hxT.1])
    have hle := nat_le_of_div hN (a := b) (b := (j : ℕ) + 1) (by simpa [hx1] using hxT.2.2.2.1)
    have hb_eq : b = (j : ℕ) + 1 := by omega
    subst hb_eq
    simp only [TaylorHood.mem_upperTri_closedInterior_iff, TaylorHood.gridPoint_zero,
      TaylorHood.gridPoint_one, Nat.cast_add, Nat.cast_one]
    refine ⟨⟨le_rfl, ?_, ?_, le_rfl, ?_⟩, ⟨?_, le_rfl, ?_, le_rfl, ?_⟩⟩
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [sub_self, add_div, add_sub_cancel_left]; exact div_nonneg zero_le_one hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [add_div, add_sub_cancel_left, add_div, add_sub_cancel_left]

private lemma mem_grid_segment_of_coord {N : ℕ} (hN : 0 < N) {p q x : TaylorHood.Vec2}
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ ((N : ℝ)⁻¹))
    (h0 : x 0 = (1 - (N : ℝ) * t) * p 0 + ((N : ℝ) * t) * q 0)
    (h1 : x 1 = (1 - (N : ℝ) * t) * p 1 + ((N : ℝ) * t) * q 1) : x ∈ segment ℝ p q := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (segment_eq_image ℝ p q).symm ▸ ⟨(N : ℝ) * t, ⟨mul_nonneg hNpos.le ht0, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_left ht1 hNpos.le).trans (by field_simp [hNpos.ne']; rfl)
  · ext r; fin_cases r
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h0.symm
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h1.symm

/-- Every uniform `N × N` triangulation `TaylorHood.uniformTriMesh N hN` (`N ≥ 1`) satisfies
`IsTriangulationSimplicialComplex unitSquareOpen (TaylorHood.uniformTriMesh N hN)`. -/
theorem isTriangulationSimplicialComplex_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsTriangulationSimplicialComplex TaylorHood.unitSquareOpen
      (TaylorHood.uniformTriMesh N hN) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine isTriangulationSimplicialComplex_of_inter_subset
    (isConformingMesh_uniformTriMesh N hN) fun T₁ hT₁ T₂ hT₂ x ⟨hx₁, hx₂⟩ ↦ ?_
  obtain ⟨i₁, j₁, hx0₁l, hx0₁u, hx1₁l, hx1₁u, htri₁⟩ :=
    cell_bounds_of_mem_uniformTri hN hT₁ hx₁
  obtain ⟨i₂, j₂, hx0₂l, hx0₂u, hx1₂l, hx1₂u, htri₂⟩ :=
    cell_bounds_of_mem_uniformTri hN hT₂ hx₂
  by_cases h0a : x 0 = (i₁ : ℝ) / N ∨ x 0 = ((i₁ : ℝ) + 1) / N
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, x 0 = (a : ℝ) / N :=
      h0a.elim (fun h ↦ ⟨i₁, h⟩) fun h ↦ ⟨(i₁ : ℕ) + 1, by simpa using h⟩
    by_cases h1b : x 1 = (j₁ : ℝ) / N ∨ x 1 = ((j₁ : ℝ) + 1) / N
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, x 1 = (b : ℝ) / N :=
        h1b.elim (fun h ↦ ⟨j₁, h⟩) fun h ↦ ⟨(j₁ : ℕ) + 1, by simpa using h⟩
      have hxg : x = TaylorHood.gridPoint N a b := by
        ext r; fin_cases r <;> simp [TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one, ha, hb]
      rw [hxg] at hx₁ hx₂ ⊢
      exact subset_convexHull ℝ _ ⟨gridPoint_mem_uniformTri_range hN hT₁ hx₁,
        gridPoint_mem_uniformTri_range hN hT₂ hx₂⟩
    · push Not at h1b
      have h1lt₁ : (j₁ : ℝ) / N < x 1 := lt_of_le_of_ne hx1₁l h1b.1.symm
      have h1lt₂ : x 1 < ((j₁ : ℝ) + 1) / N := lt_of_le_of_ne hx1₁u h1b.2
      have e1 := mem_vert_segment_endpoints hN ha h1lt₁ h1lt₂ T₁
        ⟨hx0₁l, hx0₁u, hx1₁l, hx1₁u, htri₁⟩
      have e2 := mem_vert_segment_endpoints hN ha h1lt₁ h1lt₂ T₂
        ⟨hx0₂l, hx0₂u, hx1₂l, hx1₂u, htri₂⟩
      have hp : TaylorHood.gridPoint N a j₁ ∈ Set.range T₁.points ∩ Set.range T₂.points :=
        ⟨gridPoint_mem_uniformTri_range hN hT₁ e1.1, gridPoint_mem_uniformTri_range hN hT₂ e2.1⟩
      have hq : TaylorHood.gridPoint N a ((j₁ : ℕ) + 1) ∈
          Set.range T₁.points ∩ Set.range T₂.points :=
        ⟨gridPoint_mem_uniformTri_range hN hT₁ e1.2, gridPoint_mem_uniformTri_range hN hT₂ e2.2⟩
      refine segment_subset_convexHull hp hq ?_
      refine mem_grid_segment_of_coord hN (x 1 - (j₁ : ℝ) / N) (by linarith)
        (by linarith [add_div (j₁ : ℝ) 1 N, one_div (N : ℝ)]) ?_ ?_
      · simp [TaylorHood.gridPoint_zero, ha]; ring
      · simp [TaylorHood.gridPoint_one]; field_simp [hNpos.ne']; ring
  · push Not at h0a
    have h0lt₁ : (i₁ : ℝ) / N < x 0 := lt_of_le_of_ne hx0₁l h0a.1.symm
    have h0lt₂ : x 0 < ((i₁ : ℝ) + 1) / N := lt_of_le_of_ne hx0₁u h0a.2
    by_cases h1b : x 1 = (j₁ : ℝ) / N ∨ x 1 = ((j₁ : ℝ) + 1) / N
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, x 1 = (b : ℝ) / N :=
        h1b.elim (fun h ↦ ⟨j₁, h⟩) fun h ↦ ⟨(j₁ : ℕ) + 1, by simpa using h⟩
      have e1 := mem_horiz_segment_endpoints hN hb h0lt₁ h0lt₂ T₁
        ⟨hx0₁l, hx0₁u, hx1₁l, hx1₁u, htri₁⟩
      have e2 := mem_horiz_segment_endpoints hN hb h0lt₁ h0lt₂ T₂
        ⟨hx0₂l, hx0₂u, hx1₂l, hx1₂u, htri₂⟩
      have hp : TaylorHood.gridPoint N i₁ b ∈ Set.range T₁.points ∩ Set.range T₂.points :=
        ⟨gridPoint_mem_uniformTri_range hN hT₁ e1.1, gridPoint_mem_uniformTri_range hN hT₂ e2.1⟩
      have hq : TaylorHood.gridPoint N ((i₁ : ℕ) + 1) b ∈
          Set.range T₁.points ∩ Set.range T₂.points :=
        ⟨gridPoint_mem_uniformTri_range hN hT₁ e1.2, gridPoint_mem_uniformTri_range hN hT₂ e2.2⟩
      refine segment_subset_convexHull hp hq ?_
      refine mem_grid_segment_of_coord hN (x 0 - (i₁ : ℝ) / N) (by linarith)
        (by linarith [add_div (i₁ : ℝ) 1 N, one_div (N : ℝ)]) ?_ ?_
      · simp [TaylorHood.gridPoint_zero]; field_simp [hNpos.ne']; ring
      · simp [TaylorHood.gridPoint_one, hb]; ring
    · push Not at h1b
      have h1lt₁ : (j₁ : ℝ) / N < x 1 := lt_of_le_of_ne hx1₁l h1b.1.symm
      have h1lt₂ : x 1 < ((j₁ : ℝ) + 1) / N := lt_of_le_of_ne hx1₁u h1b.2
      have hi_eq : i₂ = i₁ := Fin.ext <| by
        have h1 := nat_lt_of_div hN (a := i₂) (b := (i₁ : ℕ) + 1)
          (by push_cast; exact hx0₂l.trans_lt h0lt₂)
        have h2 := nat_lt_of_div hN (a := i₁) (b := (i₂ : ℕ) + 1)
          (by push_cast; exact h0lt₁.trans_le hx0₂u)
        omega
      have hj_eq : j₂ = j₁ := Fin.ext <| by
        have h1 := nat_lt_of_div hN (a := j₂) (b := (j₁ : ℕ) + 1)
          (by push_cast; exact hx1₂l.trans_lt h1lt₂)
        have h2 := nat_lt_of_div hN (a := j₁) (b := (j₂ : ℕ) + 1)
          (by push_cast; exact h1lt₁.trans_le hx1₂u)
        omega
      rw [hi_eq, hj_eq] at htri₂
      rcases htri₁ with ⟨rfl, hd₁⟩ | ⟨rfl, hd₁⟩ <;> rcases htri₂ with ⟨rfl, hd₂⟩ | ⟨rfl, hd₂⟩
      · rw [Set.inter_self, (TaylorHood.lowerTri N hN i₁ j₁).convexHull_eq_closedInterior]
        exact hx₁
      · have hdiag : x 1 - (j₁ : ℝ) / N = x 0 - (i₁ : ℝ) / N := le_antisymm hd₁ hd₂
        refine segment_subset_convexHull
          (⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩ : TaylorHood.gridPoint N i₁ j₁ ∈
            Set.range (TaylorHood.lowerTri N hN i₁ j₁).points ∩
              Set.range (TaylorHood.upperTri N hN i₁ j₁).points)
          (⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩ : TaylorHood.gridPoint N ((i₁ : ℕ) + 1) ((j₁ : ℕ) + 1) ∈
            Set.range (TaylorHood.lowerTri N hN i₁ j₁).points ∩
              Set.range (TaylorHood.upperTri N hN i₁ j₁).points)
          (mem_grid_segment_of_coord hN (x 0 - (i₁ : ℝ) / N) (by linarith)
            (by linarith [add_div (i₁ : ℝ) 1 N, one_div (N : ℝ)])
            (by simp only [TaylorHood.gridPoint_zero, Nat.cast_add, Nat.cast_one]
                field_simp [hNpos.ne']; ring)
            (by simp only [TaylorHood.gridPoint_one, Nat.cast_add, Nat.cast_one]
                have h2 : x 1 = (j₁ : ℝ) / N + (x 0 - (i₁ : ℝ) / N) := by linarith
                rw [h2]; field_simp [hNpos.ne']; ring))
      · have hdiag : x 1 - (j₁ : ℝ) / N = x 0 - (i₁ : ℝ) / N := le_antisymm hd₂ hd₁
        refine segment_subset_convexHull
          (⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩ : TaylorHood.gridPoint N i₁ j₁ ∈
            Set.range (TaylorHood.upperTri N hN i₁ j₁).points ∩
              Set.range (TaylorHood.lowerTri N hN i₁ j₁).points)
          (⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩ : TaylorHood.gridPoint N ((i₁ : ℕ) + 1) ((j₁ : ℕ) + 1) ∈
            Set.range (TaylorHood.upperTri N hN i₁ j₁).points ∩
              Set.range (TaylorHood.lowerTri N hN i₁ j₁).points)
          (mem_grid_segment_of_coord hN (x 0 - (i₁ : ℝ) / N) (by linarith)
            (by linarith [add_div (i₁ : ℝ) 1 N, one_div (N : ℝ)])
            (by simp only [TaylorHood.gridPoint_zero, Nat.cast_add, Nat.cast_one]
                field_simp [hNpos.ne']; ring)
            (by simp only [TaylorHood.gridPoint_one, Nat.cast_add, Nat.cast_one]
                have h2 : x 1 = (j₁ : ℝ) / N + (x 0 - (i₁ : ℝ) / N) := by linarith
                rw [h2]; field_simp [hNpos.ne']; ring))
      · rw [Set.inter_self, (TaylorHood.upperTri N hN i₁ j₁).convexHull_eq_closedInterior]
        exact hx₁

private theorem p1Nodal_witness_of {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {P₀ : Euc[2]} (hP₀_mem : P₀ ∈ meshVertices mesh) (hP₀_dom : P₀ ∈ Ω) :
    P₀ ∈ interiorVertices Ω mesh ∧ 0 < vertexStarArea mesh P₀ ∧
      p1NodalHat hmesh htri P₀ ∈ zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh) ∧
      0 < trapezoidalInner hmesh 1 (p1NodalHat hmesh htri P₀) (p1NodalHat hmesh htri P₀) ∧
      (∃ u : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh),
        u ≠ 0 ∧ ∀ v : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh),
          pressureGradInner hmesh 1 u v = (v : ConformingScalarFE hmesh 1) P₀) := by
  have hP₀_int : P₀ ∈ interiorVertices Ω mesh :=
    (mem_interiorVertices_iff_mem_domain hmesh).mpr ⟨hP₀_mem, hP₀_dom⟩
  have hw_mem := p1NodalHat_mem_zeroOnFacets hmesh htri hP₀_int
  have hw_ne : p1NodalHat hmesh htri P₀ ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun u : ConformingScalarFE hmesh 1 ↦ u P₀) h0
    rw [p1NodalHat_apply_vertex hmesh htri P₀ hP₀_mem] at hv
    split_ifs at hv with h
    · exact one_ne_zero hv
    · exact (h rfl).elim
  have htrap : 0 < trapezoidalInner hmesh 1 (p1NodalHat hmesh htri P₀)
      (p1NodalHat hmesh htri P₀) :=
    lt_of_le_of_ne (trapezoidalInner_self_nonneg hmesh _) fun h0 ↦
      hw_ne ((trapezoidalInner_self_eq_zero_iff hmesh htri _).mp h0.symm)
  let ℓ : ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v P₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨u, hu, _⟩ := existsUnique_homDirichlet_scalarPoisson hmesh ℓ
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have htest := hu ⟨p1NodalHat hmesh htri P₀, hw_mem⟩
    rw [h0, Submodule.coe_zero, map_zero, LinearMap.zero_apply] at htest
    have h1 : ℓ (p1NodalHat hmesh htri P₀) = 1 := by
      change p1NodalHat hmesh htri P₀ P₀ = 1
      rw [p1NodalHat_apply_vertex hmesh htri P₀ hP₀_mem]
      split_ifs with h
      · rfl
      · exact (h rfl).elim
    linarith
  exact ⟨hP₀_int, vertexStarArea_pos hP₀_mem, hw_mem, htrap, u, hu_ne, hu⟩

/-- **Non-vacuity benchmark on `(0, 1)²`** (`TaylorHood.uniformTriMesh 2`): exhibits the interior
center node `(1/2, 1/2) ∈ interiorVertices`, strictly positive `vertexStarArea`, nontrivial
homogeneous Dirichlet nodal hat `w ∈ V_{0h}`, strict positivity of `trapezoidalInner`, and a
nonzero unique solution of `existsUnique_homDirichlet_scalarPoisson`. -/
theorem exists_uniformTriMesh2_p1Nodal_witness :
    let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    let P₀ := TaylorHood.vec2 (1 / 2) (1 / 2)
    P₀ ∈ interiorVertices TaylorHood.unitSquareOpen mesh ∧
      0 < vertexStarArea mesh P₀ ∧
      p1NodalHat hmesh htri P₀ ∈
        zeroOnFacetsScalarSubmodule hmesh 1
          (boundaryMeshFacets TaylorHood.unitSquareOpen mesh) ∧
      0 < trapezoidalInner hmesh 1 (p1NodalHat hmesh htri P₀) (p1NodalHat hmesh htri P₀) ∧
      (∃ u : zeroOnFacetsScalarSubmodule hmesh 1
          (boundaryMeshFacets TaylorHood.unitSquareOpen mesh),
        u ≠ 0 ∧ ∀ v : zeroOnFacetsScalarSubmodule hmesh 1
            (boundaryMeshFacets TaylorHood.unitSquareOpen mesh),
          pressureGradInner hmesh 1 u v = (v : ConformingScalarFE hmesh 1) P₀) := by
  intro mesh hmesh htri P₀
  have hpt : (TaylorHood.lowerTri 2 Nat.zero_lt_two ⟨1, by norm_num⟩
      ⟨1, by norm_num⟩).points 0 = P₀ := by
    refine PiLp.ext fun r ↦ ?_
    fin_cases r
    · change (TaylorHood.lowerTri 2 Nat.zero_lt_two ⟨1, by norm_num⟩
        ⟨1, by norm_num⟩).points 0 0 = P₀ 0
      rw [TaylorHood.lowerTri_points_zero, TaylorHood.gridPoint_zero]
      dsimp only [P₀]; rw [TaylorHood.vec2_zero]; norm_num
    · change (TaylorHood.lowerTri 2 Nat.zero_lt_two ⟨1, by norm_num⟩
        ⟨1, by norm_num⟩).points 0 1 = P₀ 1
      rw [TaylorHood.lowerTri_points_zero, TaylorHood.gridPoint_one]
      dsimp only [P₀]; rw [TaylorHood.vec2_one]; norm_num
  have hP₀_mem : P₀ ∈ meshVertices mesh :=
    hpt ▸ mem_meshVertices_of_point (TaylorHood.lowerTri_mem_uniformTriMesh Nat.zero_lt_two
      ⟨1, by norm_num⟩ ⟨1, by norm_num⟩) 0
  have hP₀_dom : P₀ ∈ TaylorHood.unitSquareOpen := by
    rw [TaylorHood.mem_unitSquareOpen_iff]
    simp only [P₀, TaylorHood.vec2_zero, TaylorHood.vec2_one]
    norm_num
  exact p1Nodal_witness_of hmesh htri hP₀_mem hP₀_dom

end UniformTriMeshWitness

end FiniteElement

end
