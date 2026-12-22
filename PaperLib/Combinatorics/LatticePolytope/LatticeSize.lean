module

public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import TauCeti.Analysis.Convex.CoordinateSimplex

/-!
# Lattice Width, Lattice Size, and Fundamental Row Inequalities

Reusable Layer 3 theory of directional lattice width $\mathrm{w}_h(P)$, lattice width
$\mathrm{w}(P)$, simplex-aligned functional $l_1(P)$, and lattice sizes $\mathrm{ls}_\Delta(P)$
and $\mathrm{ls}_\square(P)$ relative to `TauCeti.coordinateSimplex`
$\Delta = \mathrm{conv}\{0, e_1, \dots, e_d\}$ and the unit cube $\square = [0, 1]^d$ in
$\mathbb{R}^\iota$.

## Main declarations

- Coordinate simplex and unit cube dilations:
  `LatticePolytope.coordinateSimplex_eq_convexHull_single`,
  `LatticePolytope.mem_smul_coordinateSimplex_iff`, `LatticePolytope.mem_smul_unitCube_iff`.
- Directional lattice width and lattice width: `LatticePolytope.dirLatticeWidth`,
  `LatticePolytope.dirLatticeWidth_neg`, `LatticePolytope.dirLatticeWidth_nonneg`,
  `LatticePolytope.dirLatticeWidth_mono`, `LatticePolytope.dirLatticeWidth_vadd`,
  `LatticePolytope.dirLatticeWidth_le_of_forall_mem`,
  `LatticePolytope.dirLatticeWidth_convexHull_finset`,
  `LatticePolytope.dirLatticeWidth_eq_natCast_of_isLatticePolytope`,
  `LatticePolytope.latticeWidth`, `LatticePolytope.latticeWidth_nonneg`,
  `LatticePolytope.latticeWidth_le`, `LatticePolytope.le_latticeWidth_iff`,
  `LatticePolytope.exists_isPrimitiveVec_dirLatticeWidth_eq_latticeWidth`,
  `LatticePolytope.latticeWidth_image_affineEquiv`.
- Simplex and unit-cube lattice sizes: `LatticePolytope.l1Size`, `LatticePolytope.l1Size_nonneg`,
  `LatticePolytope.l1Size_vadd`, `LatticePolytope.l1Size_convexHull_finset`,
  `LatticePolytope.l1Size_eq_natCast_of_isLatticePolytope`, `LatticePolytope.latticeSizeSimplex`,
  `LatticePolytope.latticeSizeCube`, `LatticePolytope.exists_nat_subset_smul_unitCube_and_simplex`,
  `LatticePolytope.exists_affineEquiv_subset_latticeSizeSimplex`,
  `LatticePolytope.exists_affineEquiv_subset_latticeSizeCube`,
  `LatticePolytope.latticeSizeSimplex_image_affineEquiv`,
  `LatticePolytope.latticeSizeCube_image_affineEquiv`,
  `LatticePolytope.exists_vadd_subset_l1Size_smul_coordinateSimplex`,
  `LatticePolytope.latticeSizeSimplex_le_of_l1Size`,
  `LatticePolytope.l1Size_le_of_subset_smul_coordinateSimplex`,
  `LatticePolytope.l1Size_ge_latticeSizeSimplex_of_isLatticePolytope`,
  `LatticePolytope.exists_matrix_l1Size_eq_latticeSizeSimplex`,
  `LatticePolytope.pi_single_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_eq`,
  `LatticePolytope.zero_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_ones_eq`,
  `LatticePolytope.dirLatticeWidth_row_le_of_subset_smul_unitCube`,
  `LatticePolytope.exists_matrix_dirLatticeWidth_le_latticeSizeCube`,
  `LatticePolytope.latticeSizeCube_le_of_matrix_dirLatticeWidth_le`,
  `LatticePolytope.le_latticeSizeCube_of_forall_matrix`.
- Fundamental width-size inequalities and row-operation invariance:
  `LatticePolytope.dirLatticeWidth_matrixAffineEquiv`,
  `LatticePolytope.dirLatticeWidth_pi_single_matrixAffineEquiv`,
  `LatticePolytope.dirLatticeWidth_pi_single_le_l1Size`,
  `LatticePolytope.dirLatticeWidth_row_le_l1Size`,
  `LatticePolytope.dirLatticeWidth_indicator_le_l1Size`,
  `LatticePolytope.dirLatticeWidth_sum_rows_le_l1Size`,
  `LatticePolytope.l1Size_matrixAffineEquiv`, `LatticePolytope.l1Size_permRows`,
  `LatticePolytope.l1Size_rowReplaceNegSum`.
- Benchmark witnesses: `LatticePolytope.coordinateSimplex_isEmptyLatticePolytope`,
  `LatticePolytope.unitSquare_latticeSizeCube`, `LatticePolytope.unitSquare_latticeSizeSimplex`,
  `LatticePolytope.segment_two_zero_not_isPrimitiveSegment`,
  `LatticePolytope.not_isPrimitiveVec_two_four`.

## References

* Abdulrahman Alajmi, Sayok Chakravarty, Zachary Kaplan, Jenya Soprunova, *Lattice Size in
  Higher Dimension*, arXiv:2209.00712 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Pointwise

namespace LatticePolytope

section Helpers

private lemma sSup_translate_eq {S : Set ℝ} (hS : S.Nonempty) (hb : BddAbove S) (c : ℝ) :
    sSup ((· + c) '' S) = sSup S + c := by
  have hb' : BddAbove ((· + c) '' S) :=
    let ⟨M, hM⟩ := hb; ⟨M + c, by rintro _ ⟨x, hx, rfl⟩; linarith [hM hx]⟩
  refine le_antisymm (csSup_le (hS.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hb hx]
  · rw [← le_sub_iff_add_le]
    refine csSup_le hS fun x hx ↦ le_sub_iff_add_le.mpr ?_
    exact le_csSup hb' ⟨x, hx, rfl⟩

private lemma sInf_translate_eq {S : Set ℝ} (hS : S.Nonempty) (hb : BddBelow S) (c : ℝ) :
    sInf ((· + c) '' S) = sInf S + c := by
  have hb' : BddBelow ((· + c) '' S) :=
    let ⟨m, hm⟩ := hb; ⟨m + c, by rintro _ ⟨x, hx, rfl⟩; linarith [hm hx]⟩
  refine le_antisymm ?_ (le_csInf (hS.image _) ?_)
  · rw [← sub_le_iff_le_add]
    refine le_csInf hS fun x hx ↦ sub_le_iff_le_add.mpr ?_
    exact csInf_le hb' ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hb hx]

private lemma image_neg_linear_eq {ι : Type*} [Fintype ι] (c : ι → ℝ) (P : Set (ι → ℝ)) :
    ((fun x ↦ ∑ i, (-c i) * x i) '' P) = -((fun x ↦ ∑ i, c i * x i) '' P) := by
  ext t
  simp only [Set.mem_image, Set.mem_neg, neg_mul, Finset.sum_neg_distrib]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩

private lemma bddAbove_sum_image {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    BddAbove ((fun x : ι → ℝ ↦ ∑ i, x i) '' P) := by
  simpa only [one_mul] using (isBounded_image_linear (fun _ : ι ↦ (1 : ℝ)) hP).1

private lemma bddBelow_coord_image {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (i : ι) :
    BddBelow ((fun x : ι → ℝ ↦ x i) '' P) := by
  classical
  let _ := Fintype.ofFinite ι
  simpa [Pi.single_apply] using (isBounded_image_linear (Pi.single i (1 : ℝ)) hP).2

private lemma inf_coord_eq_int {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) (i : ι) :
    ∃ b : ℤ, sInf ((fun x : ι → ℝ ↦ x i) '' P) = (b : ℝ) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨_, b, _, hb⟩ := hP.exists_int_eq_sSup_sInf_linear hne (Pi.single i 1)
  exact ⟨b, by simpa [Pi.single_apply] using hb⟩

private lemma isBounded_matrixAffineEquiv_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) : Bornology.IsBounded (matrixAffineEquiv A v '' P) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)] at hP ⊢
  obtain ⟨R, hR⟩ := hP
  let C : ℝ := ∑ i : ι, (∑ j : ι, |((A : Matrix ι ι ℤ) i j : ℝ)| * max R 0 + |(v i : ℝ)|)
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun a _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (abs_nonneg _))]
  intro r
  have hr : |matrixAffineEquiv A v x r| ≤
      ∑ j : ι, |((A : Matrix ι ι ℤ) r j : ℝ)| * max R 0 + |(v r : ℝ)| := by
    simp only [matrixAffineEquiv_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, intCast_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hxj : |x j| ≤ max R 0 :=
      (Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans (hxR.trans (le_max_left R 0))
    exact mul_le_mul_of_nonneg_left hxj (abs_nonneg _)
  exact hr.trans (Finset.single_le_sum (f := fun k ↦
    ∑ j : ι, |((A : Matrix ι ι ℤ) k j : ℝ)| * max R 0 + |(v k : ℝ)|)
    (fun k _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (abs_nonneg _))
    (Finset.mem_univ r))

end Helpers

/-! ### Coordinate simplex and unit cube dilations -/

section SimplexAndCube

/-- `TauCeti.coordinateSimplex ι` is the convex hull of $\{0\} \cup \{e_i\}$. -/
theorem coordinateSimplex_eq_convexHull_single {ι : Type*} [Fintype ι] [DecidableEq ι] :
    TauCeti.coordinateSimplex ι =
      convexHull ℝ (insert (0 : ι → ℝ) (Set.range fun i : ι ↦ Pi.single i (1 : ℝ))) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (TauCeti.convex_coordinateSimplex ι))
  · intro x hx
    rw [TauCeti.mem_coordinateSimplex] at hx
    let w : Option ι → ℝ := Option.elim' (1 - ∑ i, x i) x
    let z : Option ι → ι → ℝ := Option.elim' 0 (fun i ↦ Pi.single i (1 : ℝ))
    have hw₀ : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ w o := by
      rintro (_ | i) _
      · dsimp [w]; linarith [hx.2]
      · exact hx.1 i
    have hw₁ : ∑ o : Option ι, w o = 1 := by rw [Fintype.sum_option]; simp [w]
    have hz : ∀ o ∈ (Finset.univ : Finset (Option ι)),
        z o ∈ insert (0 : ι → ℝ) (Set.range fun i : ι ↦ Pi.single i (1 : ℝ)) := by
      rintro (_ | i) _ <;> [exact Set.mem_insert _ _; exact Set.mem_insert_of_mem _ ⟨i, rfl⟩]
    have hx_sum : ∑ o : Option ι, w o • z o = x := by
      rw [Fintype.sum_option]; funext j; simp [w, z, Pi.single_apply]
    rw [← hx_sum]
    exact (convex_convexHull ℝ _).sum_mem hw₀ hw₁ fun o ho ↦ subset_convexHull ℝ _ (hz o ho)
  · rintro y (rfl | ⟨i, rfl⟩)
    · rw [TauCeti.mem_coordinateSimplex]; simp
    · rw [TauCeti.mem_coordinateSimplex]
      exact ⟨fun j ↦ by by_cases hij : j = i <;> simp [hij], by simp⟩

/-- Membership in a nonnegative dilation $l \cdot \Delta$ of `TauCeti.coordinateSimplex ι`. -/
theorem mem_smul_coordinateSimplex_iff {ι : Type*} [Fintype ι] {l : ℝ} (hl : 0 ≤ l)
    {x : ι → ℝ} :
    x ∈ l • TauCeti.coordinateSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ l := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · have hne : (TauCeti.coordinateSimplex ι).Nonempty := ⟨0, by simp⟩
    rw [Set.zero_smul_set hne, Set.mem_zero]
    refine ⟨by rintro rfl; simp, fun ⟨h0, hsum⟩ ↦ funext fun i ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans hsum) (h0 i)⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl_pos.ne', TauCeti.mem_coordinateSimplex]
    constructor
    · rintro ⟨h0, hsum⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := h0 i; simp only [Pi.smul_apply, smul_eq_mul] at hi
        nlinarith [inv_pos.mpr hl_pos]
      · have hsm : ∑ i, l⁻¹ * x i ≤ 1 := by simpa only [Pi.smul_apply, smul_eq_mul] using hsum
        rw [← Finset.mul_sum] at hsm
        exact (inv_mul_le_iff₀ hl_pos).mp hsm |>.trans_eq (mul_one l)
    · rintro ⟨h0, hsum⟩
      refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hl_pos.le) (h0 i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
      rw [← Finset.sum_div]
      exact (div_le_one hl_pos).mpr hsum

/-- Membership in a nonnegative dilation $l \cdot [0, 1]^\iota$ of the unit cube. -/
theorem mem_smul_unitCube_iff {ι : Type*} {l : ℝ} (hl : 0 ≤ l) {x : ι → ℝ} :
    x ∈ l • Set.Icc (0 : ι → ℝ) 1 ↔ ∀ i, 0 ≤ x i ∧ x i ≤ l := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · have hne : (Set.Icc (0 : ι → ℝ) 1).Nonempty := ⟨0, by simp⟩
    rw [Set.zero_smul_set hne, Set.mem_zero]
    exact ⟨fun h i ↦ by rw [h]; simp, fun h ↦ funext fun i ↦ le_antisymm (h i).2 (h i).1⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl_pos.ne', Set.mem_Icc, Pi.le_def, Pi.le_def]
    simp only [Pi.zero_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul,
      le_div_iff₀ hl_pos, div_le_iff₀ hl_pos, zero_mul, one_mul]
    exact forall_and.symm

end SimplexAndCube

/-! ### Directional lattice width and lattice width -/

section LatticeWidth

variable {ι : Type*} [Fintype ι]

/-- Directional lattice width $\mathrm{w}_h(P) = \sup_{x \in P} \langle h, x \rangle -
\inf_{x \in P} \langle h, x \rangle$. -/
noncomputable def dirLatticeWidth (h : ι → ℤ) (P : Set (ι → ℝ)) : ℝ :=
  sSup ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) -
    sInf ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P)

/-- Definitional characterization of `LatticePolytope.dirLatticeWidth`. -/
theorem dirLatticeWidth_def (h : ι → ℤ) (P : Set (ι → ℝ)) :
    dirLatticeWidth h P =
      sSup ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) -
        sInf ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) := rfl

@[simp] theorem dirLatticeWidth_empty (h : ι → ℤ) :
    dirLatticeWidth h (∅ : Set (ι → ℝ)) = 0 := by
  simp [dirLatticeWidth]

@[simp] theorem dirLatticeWidth_neg (h : ι → ℤ) (P : Set (ι → ℝ)) :
    dirLatticeWidth (-h) P = dirLatticeWidth h P := by
  rw [dirLatticeWidth_def, dirLatticeWidth_def]
  have heq : ((fun x ↦ ∑ i, ((-h) i : ℝ) * x i) '' P) =
      ((fun x ↦ ∑ i, (-(h i : ℝ)) * x i) '' P) := by
    simp [Pi.neg_apply]
  rw [heq, image_neg_linear_eq, Real.sSup_neg, Real.sInf_neg]
  ring

/-- The directional lattice width of any bounded set is nonnegative. -/
theorem dirLatticeWidth_nonneg (h : ι → ℤ) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    0 ≤ dirLatticeWidth h P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨hupp, hlow⟩ := isBounded_image_linear (fun i ↦ (h i : ℝ)) hP
    rw [dirLatticeWidth_def, sub_nonneg]
    exact csInf_le_csSup (hne.image _) hlow hupp

/-- Monotonicity of directional lattice width on nonempty bounded subsets. -/
theorem dirLatticeWidth_mono (h : ι → ℤ) {Q P : Set (ι → ℝ)} (hQ : Q.Nonempty)
    (hP : Bornology.IsBounded P) (hQP : Q ⊆ P) :
    dirLatticeWidth h Q ≤ dirLatticeWidth h P := by
  obtain ⟨hupp, hlow⟩ := isBounded_image_linear (fun i ↦ (h i : ℝ)) hP
  have himg := Set.image_mono (f := fun x ↦ ∑ i, (h i : ℝ) * x i) hQP
  rw [dirLatticeWidth_def, dirLatticeWidth_def]
  exact sub_le_sub (csSup_le_csSup hupp (hQ.image _) himg)
    (csInf_le_csInf hlow (hQ.image _) himg)

/-- Translation invariance of directional lattice width. -/
theorem dirLatticeWidth_vadd (h : ι → ℤ) (v : ι → ℝ) {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) : dirLatticeWidth h (v +ᵥ P) = dirLatticeWidth h P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨hupp, hlow⟩ := isBounded_image_linear (fun i ↦ (h i : ℝ)) hP
    let c : ℝ := ∑ i, (h i : ℝ) * v i
    have himg : ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' (v +ᵥ P)) =
        (· + c) '' ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) := by
      ext t
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨∑ i, (h i : ℝ) * x i, ⟨x, hx, rfl⟩, by
          simp [mul_add, Finset.sum_add_distrib, add_comm, c]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨v + x, ⟨x, hx, rfl⟩, by
          simp [mul_add, Finset.sum_add_distrib, add_comm, c]⟩
    rw [dirLatticeWidth_def, dirLatticeWidth_def, himg,
      sSup_translate_eq (hne.image _) hupp c, sInf_translate_eq (hne.image _) hlow c]
    ring

/-- Upper bound on directional lattice width from pointwise linear bounds. -/
theorem dirLatticeWidth_le_of_forall_mem (h : ι → ℤ) {P : Set (ι → ℝ)} (hP : P.Nonempty)
    {a b : ℝ} (hab : ∀ x ∈ P, a ≤ ∑ i, (h i : ℝ) * x i ∧ ∑ i, (h i : ℝ) * x i ≤ b) :
    dirLatticeWidth h P ≤ b - a := by
  rw [dirLatticeWidth_def]
  have h1 : sSup ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) ≤ b :=
    csSup_le (hP.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ (hab x hx).2
  have h2 : a ≤ sInf ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) :=
    le_csInf (hP.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ (hab x hx).1
  linarith

/-- Directional lattice width of the convex hull of a nonempty finset in $\mathbb{R}^\iota$. -/
theorem dirLatticeWidth_convexHull_finset (h : ι → ℤ) {S : Finset (ι → ℝ)} (hS : S.Nonempty) :
    dirLatticeWidth h (convexHull ℝ (S : Set (ι → ℝ))) =
      S.sup' hS (fun x ↦ ∑ i, (h i : ℝ) * x i) -
        S.inf' hS (fun x ↦ ∑ i, (h i : ℝ) * x i) := by
  rw [dirLatticeWidth_def, sSup_image_linear_convexHull_finset _ hS,
    sInf_image_linear_convexHull_finset _ hS]

/-- On any nonempty lattice polytope $P$, the directional lattice width in direction $h$ is a
natural number. -/
theorem dirLatticeWidth_eq_natCast_of_isLatticePolytope (h : ι → ℤ) {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) :
    ∃ n : ℕ, dirLatticeWidth h P = n := by
  obtain ⟨a, b, ha, hb⟩ := hP.exists_int_eq_sSup_sInf_linear hne h
  have h0 : 0 ≤ dirLatticeWidth h P := dirLatticeWidth_nonneg h hP.isBounded
  rw [dirLatticeWidth_def, ha, hb] at h0 ⊢
  have hab : b ≤ a := by exact_mod_cast sub_nonneg.mp h0
  refine ⟨(a - b).toNat, ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hab)).symm

/-- Directional lattice width under a matrix unimodular affine equivalence:
$\mathrm{w}_h(A P + v) = \mathrm{w}_{A^T h}(P)$. -/
theorem dirLatticeWidth_matrixAffineEquiv [DecidableEq ι] (h : ι → ℤ)
    (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    dirLatticeWidth h (matrixAffineEquiv A v '' P) =
      dirLatticeWidth ((A : Matrix ι ι ℤ)ᵀ *ᵥ h) P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · let w : ι → ℤ := (A : Matrix ι ι ℤ)ᵀ *ᵥ h
    let c : ℝ := ∑ i, (h i : ℝ) * (v i : ℝ)
    have hdot : ∀ x : ι → ℝ,
        ∑ i, (h i : ℝ) * matrixAffineEquiv A v x i = ∑ j, (w j : ℝ) * x j + c := fun x ↦ by
      simp only [matrixAffineEquiv_apply, Pi.add_apply, intCast_apply, mul_add,
        Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hwj : (w j : ℝ) = ∑ i, (h i : ℝ) * ((A : Matrix ι ι ℤ) i j : ℝ) := by
        simp [w, Matrix.mulVec, dotProduct, mul_comm]
      rw [hwj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have himg : ((fun y ↦ ∑ i, (h i : ℝ) * y i) '' (matrixAffineEquiv A v '' P)) =
        (· + c) '' ((fun x ↦ ∑ j, (w j : ℝ) * x j) '' P) := by
      ext t
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨∑ j, (w j : ℝ) * x j, ⟨x, hx, rfl⟩, (hdot x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨matrixAffineEquiv A v x, ⟨x, hx, rfl⟩, hdot x⟩
    obtain ⟨hupp, hlow⟩ := isBounded_image_linear (fun j ↦ (w j : ℝ)) hP
    rw [dirLatticeWidth_def, dirLatticeWidth_def, himg,
      sSup_translate_eq (hne.image _) hupp c, sInf_translate_eq (hne.image _) hlow c]
    ring

/-- Lattice width of $P \subseteq \mathbb{R}^\iota$:
$\min_{h \in \mathbb{Z}^\iota \setminus \{0\}} \mathrm{w}_h(P)$. -/
noncomputable def latticeWidth (P : Set (ι → ℝ)) : ℝ :=
  sInf ((fun h : ι → ℤ ↦ dirLatticeWidth h P) '' {h : ι → ℤ | h ≠ 0})

/-- Definitional characterization of `LatticePolytope.latticeWidth`. -/
theorem latticeWidth_def (P : Set (ι → ℝ)) :
    latticeWidth P = sInf ((fun h : ι → ℤ ↦ dirLatticeWidth h P) '' {h : ι → ℤ | h ≠ 0}) := rfl

omit [Fintype ι] in
private lemma nonempty_ne_zero_int_vec [Nonempty ι] : {h : ι → ℤ | h ≠ 0}.Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 1, fun h0 ↦ by have := congrFun h0 i; simp at this⟩

/-- Lattice width of any bounded subset is nonnegative. -/
theorem latticeWidth_nonneg [Nonempty ι] {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    0 ≤ latticeWidth P :=
  le_csInf (nonempty_ne_zero_int_vec.image _) fun _ ⟨h, _, heq⟩ ↦
    heq ▸ dirLatticeWidth_nonneg h hP

/-- Lattice width is bounded above by the directional width in any nonzero integer direction. -/
theorem latticeWidth_le {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) {h : ι → ℤ}
    (hh : h ≠ 0) : latticeWidth P ≤ dirLatticeWidth h P :=
  csInf_le ⟨0, fun _ ⟨g, _, heq⟩ ↦ heq ▸ dirLatticeWidth_nonneg g hP⟩ ⟨h, hh, rfl⟩

/-- Characterization of lower bounds on `LatticePolytope.latticeWidth`. -/
theorem le_latticeWidth_iff [Nonempty ι] {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P)
    (c : ℝ) :
    c ≤ latticeWidth P ↔ ∀ h : ι → ℤ, h ≠ 0 → c ≤ dirLatticeWidth h P := by
  rw [latticeWidth_def]
  have hbdd : BddBelow ((fun h : ι → ℤ ↦ dirLatticeWidth h P) '' {h : ι → ℤ | h ≠ 0}) :=
    ⟨0, fun _ ⟨g, _, heq⟩ ↦ heq ▸ dirLatticeWidth_nonneg g hP⟩
  exact ⟨fun hc h hh ↦
      (le_csInf_iff hbdd (nonempty_ne_zero_int_vec.image _)).mp hc _ ⟨h, hh, rfl⟩,
    fun h ↦ le_csInf (nonempty_ne_zero_int_vec.image _) fun _ ⟨v, hv, heq⟩ ↦ heq ▸ h v hv⟩

/-- For any nonempty lattice polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ nonempty), there
exists a primitive direction attaining `LatticePolytope.latticeWidth P`. -/
theorem exists_isPrimitiveVec_dirLatticeWidth_eq_latticeWidth [Nonempty ι] {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) :
    ∃ h : ι → ℤ, IsPrimitiveVec h ∧ dirLatticeWidth h P = latticeWidth P := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ h : ι → ℤ, h ≠ 0 ∧ dirLatticeWidth h P = n}
  have hS_ne : S.Nonempty := by
    obtain ⟨h, hh⟩ := nonempty_ne_zero_int_vec (ι := ι)
    obtain ⟨n, hn⟩ := dirLatticeWidth_eq_natCast_of_isLatticePolytope h hP hne
    exact ⟨n, h, hh, hn⟩
  obtain ⟨h, hh, hh_eq⟩ := Nat.sInf_mem hS_ne
  rcases exists_primitiveVec_direction hh with ⟨g, w, hg, hw_prim, hgw, _⟩
  have hdir_g : dirLatticeWidth h P = (g : ℝ) * dirLatticeWidth w P := by
    have himg : ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) =
        ((g : ℝ) * ·) '' ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P) := by
      ext t
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨∑ i, (w i : ℝ) * x i, ⟨x, hx, rfl⟩, ?_⟩
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hi : h i = (g : ℤ) * w i := by simpa using congrFun hgw i
          rw [hi]; push_cast; ring
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hi : h i = (g : ℤ) * w i := by simpa using congrFun hgw i
          rw [hi]; push_cast; ring
    obtain ⟨hupp, hlow⟩ := isBounded_image_linear (fun i ↦ (w i : ℝ)) hP.isBounded
    have hne_w : ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P).Nonempty := hne.image _
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    have hmul_sup : sSup (((g : ℝ) * ·) '' ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P)) =
        (g : ℝ) * sSup ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P) := by
      refine le_antisymm (csSup_le (hne_w.image _) ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hupp hy) hg0.le
      · have hbound : BddAbove (((g : ℝ) * ·) '' ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P)) :=
          let ⟨M, hM⟩ := hupp
          ⟨(g : ℝ) * M, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hy) hg0.le⟩
        rw [← le_div_iff₀' hg0]
        refine csSup_le hne_w fun y hy ↦ (le_div_iff₀' hg0).mpr ?_
        exact le_csSup hbound ⟨y, hy, rfl⟩
    have hmul_inf : sInf (((g : ℝ) * ·) '' ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P)) =
        (g : ℝ) * sInf ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P) := by
      refine le_antisymm ?_ (le_csInf (hne_w.image _) ?_)
      · have hbound : BddBelow (((g : ℝ) * ·) '' ((fun x ↦ ∑ i, (w i : ℝ) * x i) '' P)) :=
          let ⟨m, hm⟩ := hlow
          ⟨(g : ℝ) * m, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hy) hg0.le⟩
        rw [← div_le_iff₀' hg0]
        refine le_csInf hne_w fun y hy ↦ (div_le_iff₀' hg0).mpr ?_
        exact csInf_le hbound ⟨y, hy, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hlow hy) hg0.le
    rw [dirLatticeWidth_def, dirLatticeWidth_def, himg, hmul_sup, hmul_inf]
    ring
  have hw_le_h : dirLatticeWidth w P ≤ dirLatticeWidth h P := by
    rw [hdir_g]
    exact le_mul_of_one_le_left (dirLatticeWidth_nonneg w hP.isBounded) (by exact_mod_cast hg)
  have hmin_eq : latticeWidth P = ((sInf S : ℕ) : ℝ) := by
    refine le_antisymm ((latticeWidth_le hP.isBounded hh).trans hh_eq.le) ?_
    rw [le_latticeWidth_iff hP.isBounded]
    intro u hu
    obtain ⟨m, hm⟩ := dirLatticeWidth_eq_natCast_of_isLatticePolytope u hP hne
    rw [hm]
    exact_mod_cast Nat.sInf_le (s := S) ⟨u, hu, hm⟩
  exact ⟨w, hw_prim, le_antisymm (hw_le_h.trans (hh_eq.trans hmin_eq.symm).le)
    (latticeWidth_le hP.isBounded hw_prim.ne_zero)⟩

/-- Unimodular affine equivalences preserve `LatticePolytope.latticeWidth`. -/
theorem latticeWidth_image_affineEquiv {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    latticeWidth (f '' P) = latticeWidth P := by
  classical
  obtain ⟨A, v, rfl⟩ := (isUnimodularAffineEquiv_iff_exists_gl f).mp hf
  rw [latticeWidth_def, latticeWidth_def]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(A : Matrix ι ι ℤ)ᵀ *ᵥ h, fun h0 ↦ hh ?_,
      (dirLatticeWidth_matrixAffineEquiv h A v hP).symm⟩
    have hmul : (((transposeGL A)⁻¹ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) *ᵥ
        ((A : Matrix ι ι ℤ)ᵀ *ᵥ h) = 0 := by rw [h0, Matrix.mulVec_zero]
    rwa [← coe_transposeGL, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hmul
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(((transposeGL A)⁻¹ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) *ᵥ w,
      fun h0 ↦ hw ?_, ?_⟩
    · have hmul := congrArg (((transposeGL A : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) *ᵥ ·)
        h0
      simpa [Matrix.mulVec_mulVec, Units.mul_inv] using hmul
    · rw [dirLatticeWidth_matrixAffineEquiv _ A v hP, ← coe_transposeGL, Matrix.mulVec_mulVec,
        Units.mul_inv, Matrix.one_mulVec]

end LatticeWidth

/-! ### `l1Size`, simplex lattice size, and cube lattice size -/

section LatticeSize

variable {ι : Type*} [Fintype ι]

/-- The functional $l_1(P) = \sup_{x \in P} \sum_i x_i - \sum_i \inf_{x \in P} x_i$. -/
noncomputable def l1Size (P : Set (ι → ℝ)) : ℝ :=
  sSup ((fun x : ι → ℝ ↦ ∑ i, x i) '' P) - ∑ i : ι, sInf ((fun x : ι → ℝ ↦ x i) '' P)

/-- Definitional characterization of `LatticePolytope.l1Size`. -/
theorem l1Size_def (P : Set (ι → ℝ)) :
    l1Size P = sSup ((fun x : ι → ℝ ↦ ∑ i, x i) '' P) -
      ∑ i : ι, sInf ((fun x : ι → ℝ ↦ x i) '' P) := rfl

@[simp] theorem l1Size_empty : l1Size (∅ : Set (ι → ℝ)) = 0 := by
  simp [l1Size]

/-- `LatticePolytope.l1Size` of any bounded subset is nonnegative. -/
theorem l1Size_nonneg {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) : 0 ≤ l1Size P := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have h1 : ∑ i : ι, x₀ i ≤ sSup ((fun x : ι → ℝ ↦ ∑ i, x i) '' P) :=
      le_csSup (bddAbove_sum_image hP) ⟨x₀, hx₀, rfl⟩
    have h2 : ∑ i : ι, sInf ((fun x : ι → ℝ ↦ x i) '' P) ≤ ∑ i : ι, x₀ i :=
      Finset.sum_le_sum fun i _ ↦ csInf_le (bddBelow_coord_image hP i) ⟨x₀, hx₀, rfl⟩
    rw [l1Size_def]; linarith

/-- Translation invariance of `LatticePolytope.l1Size`. -/
theorem l1Size_vadd (v : ι → ℝ) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    l1Size (v +ᵥ P) = l1Size P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg_sum : ((fun x : ι → ℝ ↦ ∑ i, x i) '' (v +ᵥ P)) =
        (· + ∑ i, v i) '' ((fun x : ι → ℝ ↦ ∑ i, x i) '' P) := by
      ext t
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨∑ i, x i, ⟨x, hx, rfl⟩, by simp [Finset.sum_add_distrib, add_comm]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨v + x, ⟨x, hx, rfl⟩, by simp [Finset.sum_add_distrib, add_comm]⟩
    have himg_i : ∀ i : ι, ((fun x : ι → ℝ ↦ x i) '' (v +ᵥ P)) =
        (· + v i) '' ((fun x : ι → ℝ ↦ x i) '' P) := fun i ↦ by
      ext t
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x i, ⟨x, hx, rfl⟩, add_comm _ _⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨v + x, ⟨x, hx, rfl⟩, add_comm _ _⟩
    rw [l1Size_def, l1Size_def, himg_sum,
      sSup_translate_eq (hne.image _) (bddAbove_sum_image hP) (∑ i, v i)]
    have hsum_inf : ∑ i : ι, sInf ((fun x : ι → ℝ ↦ x i) '' (v +ᵥ P)) =
        (∑ i : ι, sInf ((fun x : ι → ℝ ↦ x i) '' P)) + ∑ i : ι, v i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [himg_i i, sInf_translate_eq (hne.image _) (bddBelow_coord_image hP i) (v i)]
    rw [hsum_inf]
    ring

/-- Formula for `LatticePolytope.l1Size` on the convex hull of a nonempty finset. -/
theorem l1Size_convexHull_finset {S : Finset (ι → ℝ)} (hS : S.Nonempty) :
    l1Size (convexHull ℝ (S : Set (ι → ℝ))) =
      S.sup' hS (fun x ↦ ∑ i, x i) - ∑ i : ι, S.inf' hS (fun x ↦ x i) := by
  classical
  rw [l1Size_def]
  have h1 : sSup ((fun x : ι → ℝ ↦ ∑ i, x i) '' convexHull ℝ (S : Set (ι → ℝ))) =
      S.sup' hS (fun x ↦ ∑ i, x i) := by
    simpa only [one_mul] using sSup_image_linear_convexHull_finset (fun _ : ι ↦ (1 : ℝ)) hS
  have h2 : ∀ i : ι, sInf ((fun x : ι → ℝ ↦ x i) '' convexHull ℝ (S : Set (ι → ℝ))) =
      S.inf' hS (fun x ↦ x i) := fun i ↦ by
    simpa [Pi.single_apply] using sInf_image_linear_convexHull_finset (Pi.single i (1 : ℝ)) hS
  simp_rw [h1, h2]

/-- On any nonempty lattice polytope, `LatticePolytope.l1Size` is a natural number. -/
theorem l1Size_eq_natCast_of_isLatticePolytope {P : Set (ι → ℝ)} (hP : IsLatticePolytope P)
    (hne : P.Nonempty) : ∃ n : ℕ, l1Size P = n := by
  obtain ⟨a, _, ha, _⟩ := hP.exists_int_eq_sSup_sInf_linear hne (fun _ ↦ 1)
  have ha' : sSup ((fun x : ι → ℝ ↦ ∑ i, x i) '' P) = (a : ℝ) := by
    simpa only [Int.cast_one, one_mul] using ha
  choose b hb using fun i : ι ↦ inf_coord_eq_int hP hne i
  have h0 : 0 ≤ l1Size P := l1Size_nonneg hP.isBounded
  rw [l1Size_def, ha'] at h0 ⊢
  simp_rw [hb] at h0 ⊢
  rw [← Int.cast_sum] at h0 ⊢
  have hab : ∑ i : ι, b i ≤ a := by exact_mod_cast sub_nonneg.mp h0
  refine ⟨(a - ∑ i : ι, b i).toNat, ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hab)).symm

/-- Simplex lattice size $\mathrm{ls}_\Delta(P)$: smallest $l \in \mathbb{N}$ such that
$L(P) \subseteq l \Delta$ for some unimodular affine equivalence $L$. -/
noncomputable def latticeSizeSimplex (P : Set (ι → ℝ)) : ℕ :=
  sInf {l : ℕ | ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
    IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • TauCeti.coordinateSimplex ι}

/-- Definitional characterization of `LatticePolytope.latticeSizeSimplex`. -/
theorem latticeSizeSimplex_def (P : Set (ι → ℝ)) :
    latticeSizeSimplex P = sInf {l : ℕ | ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • TauCeti.coordinateSimplex ι} := rfl

omit [Fintype ι] in
/-- Unit-cube lattice size $\mathrm{ls}_\square(P)$: smallest $l \in \mathbb{N}$ such that
$L(P) \subseteq [0, l]^\iota$ for some unimodular affine equivalence $L$. -/
noncomputable def latticeSizeCube (P : Set (ι → ℝ)) : ℕ :=
  sInf {l : ℕ | ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
    IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • Set.Icc (0 : ι → ℝ) 1}

omit [Fintype ι] in
/-- Definitional characterization of `LatticePolytope.latticeSizeCube`. -/
theorem latticeSizeCube_def (P : Set (ι → ℝ)) :
    latticeSizeCube P = sInf {l : ℕ | ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • Set.Icc (0 : ι → ℝ) 1} := rfl

omit [Fintype ι] in
private lemma exists_nat_bound_of_isBounded [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    ∃ N : ℕ, ∀ x ∈ P, ∀ i : ι, |x i| ≤ (N : ℝ) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  obtain ⟨N, hN⟩ := exists_nat_ge (max R 0)
  refine ⟨N, fun x hx i ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans
    (hxR.trans ((le_max_left R 0).trans hN))

/-- Every bounded subset admits an integer translation into a natural dilation of the unit cube and
the coordinate simplex. -/
theorem exists_nat_subset_smul_unitCube_and_simplex {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    (∃ l : ℕ, ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • Set.Icc (0 : ι → ℝ) 1) ∧
    (∃ l : ℕ, ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • TauCeti.coordinateSimplex ι) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_bound_of_isBounded hP
  let f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := matrixAffineEquiv 1 (fun _ ↦ (N : ℤ))
  have hf : IsUnimodularAffineEquiv f := isUnimodularAffineEquiv_matrixAffineEquiv _ _
  have hcoord : ∀ x ∈ P, ∀ i : ι, 0 ≤ f x i ∧ f x i ≤ (2 * N : ℕ) := fun x hxP i ↦ by
    have hi := abs_le.mp (hN x hxP i)
    have h1mul : ((1 : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ x = x := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp only [f, matrixAffineEquiv_apply, Units.val_one, h1mul, Pi.add_apply, intCast_apply,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨2 * N, f, hf, fun y hy ↦ ?_⟩, ⟨2 * N * Fintype.card ι, f, hf, fun y hy ↦ ?_⟩⟩
  · rcases hy with ⟨x, hxP, rfl⟩
    exact (mem_smul_unitCube_iff (Nat.cast_nonneg _)).mpr fun i ↦ by
      simpa using hcoord x hxP i
  · rcases hy with ⟨x, hxP, rfl⟩
    rw [mem_smul_coordinateSimplex_iff (Nat.cast_nonneg _)]
    refine ⟨fun i ↦ (hcoord x hxP i).1, ?_⟩
    calc ∑ i : ι, f x i ≤ ∑ _ : ι, ((2 * N : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hcoord x hxP i).2
      _ = ((2 * N * Fintype.card ι : ℕ) : ℝ) := by simp [mul_comm]

/-- Any bounded subset $P$ admits an affine unimodular map sending $P$ into
`latticeSizeSimplex P` times the coordinate simplex. -/
theorem exists_affineEquiv_subset_latticeSizeSimplex {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧
        f '' P ⊆ (latticeSizeSimplex P : ℝ) • TauCeti.coordinateSimplex ι := by
  obtain ⟨l, hl⟩ := (exists_nat_subset_smul_unitCube_and_simplex hP).2
  exact Nat.sInf_mem
    (s := {l : ℕ | ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • TauCeti.coordinateSimplex ι})
    ⟨l, hl⟩

omit [Fintype ι] in
/-- Any bounded subset $P$ admits an affine unimodular map sending $P$ into
`latticeSizeCube P` times the unit cube. -/
theorem exists_affineEquiv_subset_latticeSizeCube [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧
        f '' P ⊆ (latticeSizeCube P : ℝ) • Set.Icc (0 : ι → ℝ) 1 := by
  let _ := Fintype.ofFinite ι
  obtain ⟨l, hl⟩ := (exists_nat_subset_smul_unitCube_and_simplex hP).1
  exact Nat.sInf_mem
    (s := {l : ℕ | ∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ),
      IsUnimodularAffineEquiv f ∧ f '' P ⊆ (l : ℝ) • Set.Icc (0 : ι → ℝ) 1})
    ⟨l, hl⟩

/-- Upper bound on `LatticePolytope.latticeSizeSimplex` from any unimodular containment. -/
theorem latticeSizeSimplex_le {P : Set (ι → ℝ)} {l : ℕ} {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f)
    (hsub : f '' P ⊆ (l : ℝ) • TauCeti.coordinateSimplex ι) :
    latticeSizeSimplex P ≤ l :=
  Nat.sInf_le ⟨f, hf, hsub⟩

omit [Fintype ι] in
/-- Upper bound on `LatticePolytope.latticeSizeCube` from any unimodular containment. -/
theorem latticeSizeCube_le {P : Set (ι → ℝ)} {l : ℕ} {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f)
    (hsub : f '' P ⊆ (l : ℝ) • Set.Icc (0 : ι → ℝ) 1) :
    latticeSizeCube P ≤ l :=
  Nat.sInf_le ⟨f, hf, hsub⟩

/-- Characterization of lower bounds on `LatticePolytope.latticeSizeSimplex`. -/
theorem le_latticeSizeSimplex_iff {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) (m : ℕ) :
    m ≤ latticeSizeSimplex P ↔
      ∀ (l : ℕ) (f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)),
        IsUnimodularAffineEquiv f → f '' P ⊆ (l : ℝ) • TauCeti.coordinateSimplex ι → m ≤ l := by
  rw [latticeSizeSimplex_def]
  exact ⟨fun hm l f hf hsub ↦ hm.trans (Nat.sInf_le ⟨f, hf, hsub⟩),
    fun h ↦ le_csInf (exists_nat_subset_smul_unitCube_and_simplex hP).2
      fun l ⟨f, hf, hsub⟩ ↦ h l f hf hsub⟩

omit [Fintype ι] in
/-- Characterization of lower bounds on `LatticePolytope.latticeSizeCube`. -/
theorem le_latticeSizeCube_iff [Finite ι] {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) (m : ℕ) :
    m ≤ latticeSizeCube P ↔
      ∀ (l : ℕ) (f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)),
        IsUnimodularAffineEquiv f → f '' P ⊆ (l : ℝ) • Set.Icc (0 : ι → ℝ) 1 → m ≤ l := by
  let _ := Fintype.ofFinite ι
  rw [latticeSizeCube_def]
  exact ⟨fun hm l f hf hsub ↦ hm.trans (Nat.sInf_le ⟨f, hf, hsub⟩),
    fun h ↦ le_csInf (exists_nat_subset_smul_unitCube_and_simplex hP).1
      fun l ⟨f, hf, hsub⟩ ↦ h l f hf hsub⟩

omit [Fintype ι] in
private lemma isUnimodularAffineEquiv_comp {f g : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (hg : IsUnimodularAffineEquiv g) :
    IsUnimodularAffineEquiv (f.trans g) := by
  rw [isUnimodularAffineEquiv_iff] at hf hg ⊢
  refine ⟨fun z ↦ ?_, fun w ↦ ?_⟩
  · rcases hf.1 z with ⟨u, hu⟩; rcases hg.1 u with ⟨w, hw⟩
    exact ⟨w, by simp [AffineEquiv.trans_apply, hu, hw]⟩
  · rcases hg.2 w with ⟨u, hu⟩; rcases hf.2 u with ⟨z, hz⟩
    exact ⟨z, by
      rw [AffineEquiv.symm_apply_eq, AffineEquiv.trans_apply, ← hz, AffineEquiv.apply_symm_apply,
        ← hu, AffineEquiv.apply_symm_apply]⟩

omit [Fintype ι] in
private lemma isUnimodularAffineEquiv_symm {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f) : IsUnimodularAffineEquiv f.symm := by
  rw [isUnimodularAffineEquiv_iff] at hf ⊢
  exact ⟨hf.2, hf.1⟩

/-- `LatticePolytope.latticeSizeSimplex` is invariant under unimodular affine equivalences. -/
theorem latticeSizeSimplex_image_affineEquiv {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    latticeSizeSimplex (f '' P) = latticeSizeSimplex P := by
  rw [latticeSizeSimplex_def, latticeSizeSimplex_def]
  congr 1; ext l
  refine ⟨fun ⟨g, hg, hsub⟩ ↦ ⟨f.trans g, isUnimodularAffineEquiv_comp hf hg, ?_⟩,
    fun ⟨g, hg, hsub⟩ ↦ ⟨f.symm.trans g,
      isUnimodularAffineEquiv_comp (isUnimodularAffineEquiv_symm hf) hg, ?_⟩⟩
  · rwa [Set.image_image] at hsub
  · simpa [Set.image_image] using hsub

omit [Fintype ι] in
/-- `LatticePolytope.latticeSizeCube` is invariant under unimodular affine equivalences. -/
theorem latticeSizeCube_image_affineEquiv {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    latticeSizeCube (f '' P) = latticeSizeCube P := by
  rw [latticeSizeCube_def, latticeSizeCube_def]
  congr 1; ext l
  refine ⟨fun ⟨g, hg, hsub⟩ ↦ ⟨f.trans g, isUnimodularAffineEquiv_comp hf hg, ?_⟩,
    fun ⟨g, hg, hsub⟩ ↦ ⟨f.symm.trans g,
      isUnimodularAffineEquiv_comp (isUnimodularAffineEquiv_symm hf) hg, ?_⟩⟩
  · rwa [Set.image_image] at hsub
  · simpa [Set.image_image] using hsub

/-- On a nonempty lattice polytope $P$, an integer translation places $P$ inside
$l_1(P) \cdot \Delta$. -/
theorem exists_vadd_subset_l1Size_smul_coordinateSimplex {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) :
    ∃ v : ι → ℤ, intCast v +ᵥ P ⊆ (l1Size P) • TauCeti.coordinateSimplex ι := by
  choose b hb using fun i : ι ↦ inf_coord_eq_int hP hne i
  refine ⟨-b, ?_⟩
  rintro _ ⟨x, hxP, rfl⟩
  rw [mem_smul_coordinateSimplex_iff (l1Size_nonneg hP.isBounded)]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hle : (b i : ℝ) ≤ x i :=
      hb i ▸ csInf_le (bddBelow_coord_image hP.isBounded i) ⟨x, hxP, rfl⟩
    simp only [vadd_eq_add, Pi.add_apply, intCast_neg, Pi.neg_apply, intCast_apply]
    linarith
  · have hsum_le : ∑ i, x i ≤ sSup ((fun y : ι → ℝ ↦ ∑ i, y i) '' P) :=
      le_csSup (bddAbove_sum_image hP.isBounded) ⟨x, hxP, rfl⟩
    simp only [vadd_eq_add, Pi.add_apply, intCast_neg, Pi.neg_apply, intCast_apply,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [l1Size_def]
    simp_rw [hb]
    linarith

/-- For a nonempty lattice polytope $P$ and any unimodular affine equivalence $f$,
$\mathrm{ls}_\Delta(P) \le l_1(f(P))$. -/
theorem latticeSizeSimplex_le_of_l1Size {P : Set (ι → ℝ)} (hP : IsLatticePolytope P)
    (hne : P.Nonempty) {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)} (hf : IsUnimodularAffineEquiv f)
    {l : ℕ} (hl : l1Size (f '' P) ≤ (l : ℝ)) : latticeSizeSimplex P ≤ l := by
  have hfP : IsLatticePolytope (f '' P) := hP.image_affineEquiv hf
  obtain ⟨v, hv⟩ := exists_vadd_subset_l1Size_smul_coordinateSimplex hfP (hne.image f)
  have hsub_l : intCast v +ᵥ (f '' P) ⊆ (l : ℝ) • TauCeti.coordinateSimplex ι := by
    intro y hy
    have hy' := (mem_smul_coordinateSimplex_iff (l1Size_nonneg hfP.isBounded)).mp (hv hy)
    exact (mem_smul_coordinateSimplex_iff (Nat.cast_nonneg l)).mpr ⟨hy'.1, hy'.2.trans hl⟩
  let g : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := f.trans (AffineEquiv.vaddConst ℝ (intCast v))
  have hg : IsUnimodularAffineEquiv g := by
    have hf' := hf
    rw [isUnimodularAffineEquiv_iff] at hf' ⊢
    refine ⟨fun z ↦ ?_, fun w ↦ ?_⟩
    · rcases hf'.1 z with ⟨u, hu⟩; exact ⟨u + v, by simp [g, hu, add_comm]⟩
    · rcases hf'.2 (w - v) with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [AffineEquiv.symm_apply_eq, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
        vadd_eq_add, ← hz, AffineEquiv.apply_symm_apply, intCast_sub]
      abel
  have hg_img : g '' P = intCast v +ᵥ (f '' P) := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, AffineEquiv.trans_apply,
      AffineEquiv.vaddConst_apply, vadd_eq_add, g]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, by rw [← h, add_comm]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rw [← h, add_comm]⟩⟩
  exact latticeSizeSimplex_le hg (hg_img ▸ hsub_l)

/-- Containment in $l \cdot \Delta$ implies $l_1(P) \le l$. -/
theorem l1Size_le_of_subset_smul_coordinateSimplex {P : Set (ι → ℝ)} (hne : P.Nonempty)
    {l : ℝ} (hl : 0 ≤ l) (hsub : P ⊆ l • TauCeti.coordinateSimplex ι) : l1Size P ≤ l := by
  have hsum : sSup ((fun x : ι → ℝ ↦ ∑ i, x i) '' P) ≤ l :=
    csSup_le (hne.image _) fun _ ⟨x, hx, hxe⟩ ↦
      hxe ▸ ((mem_smul_coordinateSimplex_iff hl).mp (hsub hx)).2
  have hinf : ∀ i : ι, 0 ≤ sInf ((fun x : ι → ℝ ↦ x i) '' P) := fun i ↦
    le_csInf (hne.image _) fun _ ⟨x, hx, hxe⟩ ↦
      hxe ▸ ((mem_smul_coordinateSimplex_iff hl).mp (hsub hx)).1 i
  have hsum_inf : 0 ≤ ∑ i : ι, sInf ((fun x : ι → ℝ ↦ x i) '' P) :=
    Finset.sum_nonneg fun i _ ↦ hinf i
  rw [l1Size_def]
  linarith

/-- For a nonempty lattice polytope $P$, $\mathrm{ls}_\Delta(P) \le l_1(f(P))$ for every unimodular
affine equivalence $f$. -/
theorem l1Size_ge_latticeSizeSimplex_of_isLatticePolytope {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)}
    (hf : IsUnimodularAffineEquiv f) : (latticeSizeSimplex P : ℝ) ≤ l1Size (f '' P) := by
  obtain ⟨n, hn⟩ := l1Size_eq_natCast_of_isLatticePolytope (hP.image_affineEquiv hf) (hne.image f)
  have hle := latticeSizeSimplex_le_of_l1Size hP hne hf hn.le
  rw [hn]
  exact_mod_cast hle

/-- On a nonempty lattice polytope $P$, $\mathrm{ls}_\Delta(P)$ is attained as
$l_1(A P)$ for some unimodular matrix $A \in \mathrm{GL}(\iota, \mathbb{Z})$. -/
theorem exists_matrix_l1Size_eq_latticeSizeSimplex [DecidableEq ι] {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) :
    ∃ A : Matrix.GeneralLinearGroup ι ℤ,
      l1Size (matrixAffineEquiv A 0 '' P) = latticeSizeSimplex P := by
  obtain ⟨f, hf, hsub⟩ := exists_affineEquiv_subset_latticeSizeSimplex hP.isBounded
  obtain ⟨A, v, rfl⟩ := (isUnimodularAffineEquiv_iff_exists_gl f).mp hf
  have hle : l1Size (matrixAffineEquiv A v '' P) ≤ latticeSizeSimplex P :=
    l1Size_le_of_subset_smul_coordinateSimplex (hne.image _) (Nat.cast_nonneg _) hsub
  have heq_vadd : matrixAffineEquiv A v '' P = intCast v +ᵥ (matrixAffineEquiv A 0 '' P) := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, matrixAffineEquiv_apply, intCast_zero, add_zero,
      vadd_eq_add]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, by rw [← h]; abel⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rw [← h]; abel⟩⟩
  rw [heq_vadd, l1Size_vadd _ ((hP.image_affineEquiv
    (isUnimodularAffineEquiv_matrixAffineEquiv A 0)).isBounded)] at hle
  have hge := l1Size_ge_latticeSizeSimplex_of_isLatticePolytope hP hne
    (isUnimodularAffineEquiv_matrixAffineEquiv A 0)
  exact ⟨A, le_antisymm hle hge⟩

/-- If a nonempty compact set $Q \subseteq l \cdot \Delta$ has directional width $l$ in a
coordinate direction $e_i$, then $l \cdot e_i \in Q$. -/
theorem pi_single_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_eq [DecidableEq ι]
    {Q : Set (ι → ℝ)} (hK : IsCompact Q) (hne : Q.Nonempty) {l : ℝ} (hl : 0 ≤ l)
    (hsub : Q ⊆ l • TauCeti.coordinateSimplex ι) (i : ι)
    (hw : dirLatticeWidth (Pi.single i (1 : ℤ)) Q = l) :
    Pi.single i l ∈ Q := by
  let e : ι → ℤ := Pi.single i 1
  obtain ⟨x, hxQ, hxmax⟩ := IsCompact.exists_mem_eq_sSup_linear hK hne fun j ↦ (e j : ℝ)
  have hsup_le : sSup ((fun y ↦ ∑ j, (e j : ℝ) * y j) '' Q) ≤ l := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub hy)
    have hsum_y : ∑ j, (e j : ℝ) * y j = y i := by simp [e, Pi.single_apply]
    dsimp only
    rw [hsum_y]
    exact (Finset.single_le_sum (fun j _ ↦ hyΔ.1 j) (Finset.mem_univ i)).trans hyΔ.2
  have hinf_ge : 0 ≤ sInf ((fun y ↦ ∑ j, (e j : ℝ) * y j) '' Q) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub hy)
    have hsum_y : ∑ j, (e j : ℝ) * y j = y i := by simp [e, Pi.single_apply]
    dsimp only
    rw [hsum_y]
    exact hyΔ.1 i
  rw [dirLatticeWidth_def] at hw
  have hsup_eq : sSup ((fun y ↦ ∑ j, (e j : ℝ) * y j) '' Q) = l := by
    dsimp only [e] at hsup_le hinf_ge ⊢
    linarith
  have hxi : x i = l := by
    have hsum_x : ∑ j, (e j : ℝ) * x j = x i := by simp [e, Pi.single_apply]
    linarith [hxmax, hsup_eq, hsum_x]
  have hxΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub hxQ)
  have hx_eq : x = Pi.single i l := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp only [Pi.single_eq_of_ne hji]
      have hsum_le : x i + x j ≤ ∑ k, x k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        exact add_le_add le_rfl (Finset.single_le_sum (fun k _ ↦ hxΔ.1 k)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      linarith [hxΔ.1 j, hxΔ.2, hxi]
  exact hx_eq ▸ hxQ

/-- If a nonempty compact set $Q \subseteq l \cdot \Delta$ has directional width $l$ in the
all-ones direction $(1, \dots, 1)$, then $0 \in Q$. -/
theorem zero_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_ones_eq
    {Q : Set (ι → ℝ)} (hK : IsCompact Q) (hne : Q.Nonempty) {l : ℝ} (hl : 0 ≤ l)
    (hsub : Q ⊆ l • TauCeti.coordinateSimplex ι)
    (hw : dirLatticeWidth (fun _ ↦ (1 : ℤ)) Q = l) :
    (0 : ι → ℝ) ∈ Q := by
  obtain ⟨x, hxQ, hxmin⟩ := IsCompact.exists_mem_eq_sInf_linear hK hne fun _ ↦ (1 : ℝ)
  have hsup_le : sSup ((fun y ↦ ∑ i, ((1 : ℤ) : ℝ) * y i) '' Q) ≤ l := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa only [Int.cast_one, one_mul] using ((mem_smul_coordinateSimplex_iff hl).mp (hsub hy)).2
  have hinf_ge : 0 ≤ sInf ((fun y ↦ ∑ i, ((1 : ℤ) : ℝ) * y i) '' Q) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa only [Int.cast_one, one_mul] using
      Finset.sum_nonneg fun i _ ↦ ((mem_smul_coordinateSimplex_iff hl).mp (hsub hy)).1 i
  rw [dirLatticeWidth_def] at hw
  have hinf_eq : sInf ((fun y ↦ ∑ i, ((1 : ℤ) : ℝ) * y i) '' Q) = 0 := by
    simp only [Int.cast_one] at hw hsup_le hinf_ge ⊢; linarith
  simp only [Int.cast_one] at hinf_eq
  have hx_sum : ∑ i, x i = 0 := by simpa only [one_mul] using hxmin.trans hinf_eq
  have hxΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub hxQ)
  have hx0 : x = 0 := funext fun i ↦
    le_antisymm ((Finset.single_le_sum (fun j _ ↦ hxΔ.1 j) (Finset.mem_univ i)).trans hx_sum.le)
      (hxΔ.1 i)
  exact hx0 ▸ hxQ

/-- Containment in $[0, l]^\iota$ under a unimodular matrix $A$ bounds each row directional width
by $l$. -/
theorem dirLatticeWidth_row_le_of_subset_smul_unitCube [DecidableEq ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) {l : ℕ}
    (hsub : matrixAffineEquiv A v '' P ⊆ (l : ℝ) • Set.Icc (0 : ι → ℝ) 1) (i : ι) :
    dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P ≤ l := by
  refine (dirLatticeWidth_le_of_forall_mem _ hne (a := -(v i : ℝ)) (b := (l : ℝ) - (v i : ℝ))
    fun x hx ↦ ?_).trans_eq (by ring)
  have hy := (mem_smul_unitCube_iff (Nat.cast_nonneg l)).mp (hsub ⟨x, hx, rfl⟩) i
  have hrow : ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j =
      matrixAffineEquiv A v x i - (v i : ℝ) := by
    simp [matrixAffineEquiv_apply, Matrix.mulVec, dotProduct, intCast_apply]
  rw [hrow]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Any bounded subset $P$ admits $A \in \mathrm{GL}(\iota, \mathbb{Z})$ whose row directional
widths are at most `latticeSizeCube P`. -/
theorem exists_matrix_dirLatticeWidth_le_latticeSizeCube [DecidableEq ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    ∃ A : Matrix.GeneralLinearGroup ι ℤ, ∀ i : ι,
      dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P ≤ latticeSizeCube P := by
  obtain ⟨f, hf, hsub⟩ := exists_affineEquiv_subset_latticeSizeCube hP
  obtain ⟨A, v, rfl⟩ := (isUnimodularAffineEquiv_iff_exists_gl f).mp hf
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨A, fun i ↦ by simp⟩
  · exact ⟨A, fun i ↦ dirLatticeWidth_row_le_of_subset_smul_unitCube hne A v hsub i⟩

end LatticeSize

/-! ### Fundamental width-size inequalities and row-operation invariance -/

section IntroLemmas

variable {ι : Type*} [Fintype ι]

/-- Coordinate directional width after applying a unimodular matrix affine equivalence equals the
corresponding row directional width on $P$. -/
theorem dirLatticeWidth_pi_single_matrixAffineEquiv [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (i : ι) :
    dirLatticeWidth (Pi.single i (1 : ℤ)) (matrixAffineEquiv A v '' P) =
      dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P := by
  rw [dirLatticeWidth_matrixAffineEquiv (Pi.single i (1 : ℤ)) A v hP]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- For a nonempty lattice polytope $P$, unit-cube lattice size is bounded by any unimodular
matrix whose row directional widths are at most $l$. -/
theorem latticeSizeCube_le_of_matrix_dirLatticeWidth_le [DecidableEq ι] {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) (A : Matrix.GeneralLinearGroup ι ℤ) {l : ℕ}
    (hw : ∀ i : ι, dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P ≤ l) :
    latticeSizeCube P ≤ l := by
  have hA0 := hP.image_affineEquiv (isUnimodularAffineEquiv_matrixAffineEquiv A 0)
  choose b hb using fun i : ι ↦ inf_coord_eq_int hA0 (hne.image _) i
  refine latticeSizeCube_le (isUnimodularAffineEquiv_matrixAffineEquiv A (-b)) ?_
  rintro _ ⟨x, hxP, rfl⟩
  rw [mem_smul_unitCube_iff (Nat.cast_nonneg l)]
  intro i
  let y := matrixAffineEquiv A 0 x
  have hy_mem : y ∈ matrixAffineEquiv A 0 '' P := ⟨x, hxP, rfl⟩
  have hinf_le : (b i : ℝ) ≤ y i :=
    hb i ▸ csInf_le (bddBelow_coord_image hA0.isBounded i) ⟨y, hy_mem, rfl⟩
  have heq1 : ((fun z : ι → ℝ ↦ ∑ j, (((Pi.single i (1 : ℤ) : ι → ℤ) j : ℤ) : ℝ) * z j) ''
      (matrixAffineEquiv A 0 '' P)) =
      ((fun z : ι → ℝ ↦ z i) '' (matrixAffineEquiv A 0 '' P)) := by
    ext t; simp [Pi.single_apply]
  have hsup_le : y i - (b i : ℝ) ≤
      dirLatticeWidth (Pi.single i (1 : ℤ)) (matrixAffineEquiv A 0 '' P) := by
    rw [dirLatticeWidth_def, heq1, ← hb i]
    have hupp := (isBounded_image_linear (Pi.single i (1 : ℝ)) hA0.isBounded).1
    have h1 : y i ≤ sSup ((fun z : ι → ℝ ↦ z i) '' (matrixAffineEquiv A 0 '' P)) :=
      le_csSup (by simpa [Pi.single_apply] using hupp) ⟨y, hy_mem, rfl⟩
    linarith
  have hw_i := (dirLatticeWidth_pi_single_matrixAffineEquiv A 0 hP.isBounded i).symm ▸ hw i
  have hy_eq : matrixAffineEquiv A (-b) x i = y i - (b i : ℝ) := by
    simp [y, matrixAffineEquiv_apply, intCast_apply, sub_eq_add_neg]
  rw [hy_eq]
  exact ⟨by linarith, by linarith⟩

/-- Lower bound on `LatticePolytope.latticeSizeCube` if every unimodular matrix has some row of
directional width at least $m$. -/
theorem le_latticeSizeCube_of_forall_matrix [DecidableEq ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (m : ℕ)
    (h : ∀ A : Matrix.GeneralLinearGroup ι ℤ, ∃ i : ι,
      (m : ℝ) ≤ dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P) :
    m ≤ latticeSizeCube P := by
  obtain ⟨A, hA⟩ := exists_matrix_dirLatticeWidth_le_latticeSizeCube hP
  obtain ⟨i, hi⟩ := h A
  exact_mod_cast hi.trans (hA i)

/-- Any $0$-$1$ directional width of a bounded set $P$ is at most $l_1(P)$. -/
theorem dirLatticeWidth_indicator_le_l1Size {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P)
    {e : ι → ℤ} (he : ∀ i, e i = 0 ∨ e i = 1) :
    dirLatticeWidth e P ≤ l1Size P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · let m : ι → ℝ := fun i ↦ sInf ((fun x : ι → ℝ ↦ x i) '' P)
    let S : ℝ := sSup ((fun x : ι → ℝ ↦ ∑ i, x i) '' P)
    have hmin : ∀ i : ι, ∀ x ∈ P, m i ≤ x i := fun i x hx ↦
      csInf_le (bddBelow_coord_image hP i) ⟨x, hx, rfl⟩
    have hsum : ∀ x ∈ P, ∑ i, x i ≤ S := fun x hx ↦
      le_csSup (bddAbove_sum_image hP) ⟨x, hx, rfl⟩
    refine (dirLatticeWidth_le_of_forall_mem e hne
      (a := ∑ i, (e i : ℝ) * m i) (b := S - ∑ i, ((1 - e i : ℤ) : ℝ) * m i)
      fun x hx ↦ ?_).trans_eq ?_
    · have h0 : ∀ i : ι, (0 : ℝ) ≤ e i ∧ (0 : ℝ) ≤ (1 - e i : ℤ) := fun i ↦ by
        rcases he i with h | h <;> simp [h]
      have hlow : ∑ i, (e i : ℝ) * m i ≤ ∑ i, (e i : ℝ) * x i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmin i x hx) (h0 i).1
      have hcomp : ∑ i, ((1 - e i : ℤ) : ℝ) * m i ≤ ∑ i, ((1 - e i : ℤ) : ℝ) * x i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmin i x hx) (h0 i).2
      have hadd : (∑ i, (e i : ℝ) * x i) + ∑ i, ((1 - e i : ℤ) : ℝ) * x i = ∑ i, x i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      exact ⟨hlow, by linarith [hsum x hx]⟩
    · rw [l1Size_def]
      have hadd : (∑ i, (e i : ℝ) * m i) + ∑ i, ((1 - e i : ℤ) : ℝ) * m i = ∑ i, m i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      linarith

/-- Each standard basis directional width $\mathrm{w}_{e_i}(P)$ is at most $l_1(P)$. -/
theorem dirLatticeWidth_pi_single_le_l1Size [DecidableEq ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (i : ι) :
    dirLatticeWidth (Pi.single i (1 : ℤ)) P ≤ l1Size P :=
  dirLatticeWidth_indicator_le_l1Size hP fun j ↦ by
    by_cases hji : j = i <;> simp [hji]

/-- Every row directional width $\mathrm{w}_{h_i}(P)$ of $A \in \mathrm{GL}(\iota, \mathbb{Z})$ is
at most $l_1(AP + v)$. -/
theorem dirLatticeWidth_row_le_l1Size [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    (v : ι → ℤ) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) (i : ι) :
    dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P ≤ l1Size (matrixAffineEquiv A v '' P) := by
  rw [← dirLatticeWidth_pi_single_matrixAffineEquiv A v hP i]
  exact dirLatticeWidth_pi_single_le_l1Size (isBounded_matrixAffineEquiv_image A v hP) i

/-- The directional width in the sum of any nonempty set of rows of
$A \in \mathrm{GL}(\iota, \mathbb{Z})$ is at most $l_1(AP + v)$. -/
theorem dirLatticeWidth_sum_rows_le_l1Size [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    (v : ι → ℤ) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) (S : Finset ι) :
    dirLatticeWidth (fun j ↦ ∑ i ∈ S, (A : Matrix ι ι ℤ) i j) P ≤
      l1Size (matrixAffineEquiv A v '' P) := by
  classical
  let e : ι → ℤ := fun i ↦ if i ∈ S then 1 else 0
  have he : ∀ i, e i = 0 ∨ e i = 1 := fun i ↦ by by_cases hi : i ∈ S <;> simp [e, hi]
  have htr : (A : Matrix ι ι ℤ)ᵀ *ᵥ e = fun j ↦ ∑ i ∈ S, (A : Matrix ι ι ℤ) i j := by
    funext j
    simp [Matrix.mulVec, dotProduct, e]
  rw [← htr, ← dirLatticeWidth_matrixAffineEquiv e A v hP]
  exact dirLatticeWidth_indicator_le_l1Size (isBounded_matrixAffineEquiv_image A v hP) he

/-- Explicit row-wise formula for $l_1(AP + v)$. -/
theorem l1Size_matrixAffineEquiv [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    (v : ι → ℤ) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    l1Size (matrixAffineEquiv A v '' P) =
      sSup ((fun x : ι → ℝ ↦ ∑ j, ((∑ i : ι, (A : Matrix ι ι ℤ) i j : ℤ) : ℝ) * x j) '' P) -
        ∑ i : ι, sInf ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · let csum : ℝ := ∑ i : ι, (v i : ℝ)
    have hdot_sum : ∀ x : ι → ℝ, ∑ i, matrixAffineEquiv A v x i =
        ∑ j, ((∑ i : ι, (A : Matrix ι ι ℤ) i j : ℤ) : ℝ) * x j + csum := fun x ↦ by
      simp only [matrixAffineEquiv_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, intCast_apply, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Int.cast_sum, Finset.sum_mul]
    have himg_sum : ((fun y : ι → ℝ ↦ ∑ i, y i) '' (matrixAffineEquiv A v '' P)) =
        (· + csum) ''
          ((fun x : ι → ℝ ↦ ∑ j, ((∑ i : ι, (A : Matrix ι ι ℤ) i j : ℤ) : ℝ) * x j) '' P) := by
      ext t; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, (hdot_sum x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨matrixAffineEquiv A v x, ⟨x, hx, rfl⟩, hdot_sum x⟩
    have himg_row : ∀ i : ι, ((fun y : ι → ℝ ↦ y i) '' (matrixAffineEquiv A v '' P)) =
        (· + (v i : ℝ)) '' ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P) :=
      fun i ↦ by
        ext t; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j, ⟨x, hx, rfl⟩, by
            simp [matrixAffineEquiv_apply, Matrix.mulVec, dotProduct, intCast_apply]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨matrixAffineEquiv A v x, ⟨x, hx, rfl⟩, by
            simp [matrixAffineEquiv_apply, Matrix.mulVec, dotProduct, intCast_apply]⟩
    have hupp := (isBounded_image_linear
      (fun j ↦ ((∑ i : ι, (A : Matrix ι ι ℤ) i j : ℤ) : ℝ)) hP).1
    have hlow : ∀ i : ι,
        BddBelow ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P) :=
      fun i ↦ (isBounded_image_linear (fun j ↦ ((A : Matrix ι ι ℤ) i j : ℝ)) hP).2
    rw [l1Size_def, himg_sum, sSup_translate_eq (hne.image _) hupp csum]
    have hinf_sum : ∑ i : ι, sInf ((fun y : ι → ℝ ↦ y i) '' (matrixAffineEquiv A v '' P)) =
        (∑ i : ι, sInf ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P)) +
          csum := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [himg_row i, sInf_translate_eq (hne.image _) (hlow i) (v i : ℝ)]
    rw [hinf_sum]
    ring

/-- Permuting the rows of $A \in \mathrm{GL}(\iota, \mathbb{Z})$ leaves $l_1(AP + v)$ invariant. -/
theorem l1Size_permRows [DecidableEq ι] (σ : Equiv.Perm ι) (A : Matrix.GeneralLinearGroup ι ℤ)
    (v : ι → ℤ) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    l1Size (matrixAffineEquiv (permMatrixGL σ * A) v '' P) =
      l1Size (matrixAffineEquiv A v '' P) := by
  rw [l1Size_matrixAffineEquiv (permMatrixGL σ * A) v hP, l1Size_matrixAffineEquiv A v hP]
  have hcol : ∀ j,
      ∑ i : ι, ((permMatrixGL σ * A : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) i j =
        ∑ i : ι, (A : Matrix ι ι ℤ) i j := fun j ↦ by
    simp_rw [permMatrixGL_mul_apply]
    exact Equiv.sum_comp σ fun i ↦ (A : Matrix ι ι ℤ) i j
  simp_rw [hcol]
  congr 1
  simp_rw [permMatrixGL_mul_apply]
  exact Equiv.sum_comp σ fun i ↦
    sInf ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P)

/-- Replacing row `i₀` of $A \in \mathrm{GL}(\iota, \mathbb{Z})$ by the negated sum of all rows of
$A$ preserves $l_1(AP + v)$. -/
theorem l1Size_rowReplaceNegSum [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ) (i₀ : ι)
    (v : ι → ℤ) {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    l1Size (matrixAffineEquiv (rowReplaceNegSum A i₀) v '' P) =
      l1Size (matrixAffineEquiv A v '' P) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · let B : Matrix.GeneralLinearGroup ι ℤ := rowReplaceNegSum A i₀
    have hB_rowSum : ∀ j, ∑ i : ι, (B : Matrix ι ι ℤ) i j = -(A : Matrix ι ι ℤ) i₀ j := fun j ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [B, rowReplaceNegSum_apply_self]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (rowReplaceNegSum A i₀ : Matrix ι ι ℤ) i j =
          ∑ i ∈ Finset.univ.erase i₀, (A : Matrix ι ι ℤ) i j :=
        Finset.sum_congr rfl fun i hi ↦ rowReplaceNegSum_apply_of_ne A (Finset.mem_erase.mp hi).1 j
      rw [hrest, ← Finset.sum_erase_add (a := i₀) _ (fun i ↦ (A : Matrix ι ι ℤ) i j)
        (Finset.mem_univ i₀)]
      ring
    have hsupB : sSup ((fun x : ι → ℝ ↦
          ∑ j, ((∑ i : ι, (B : Matrix ι ι ℤ) i j : ℤ) : ℝ) * x j) '' P) =
        -sInf ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i₀ j : ℝ) * x j) '' P) := by
      have heq : ((fun x : ι → ℝ ↦
            ∑ j, ((∑ i : ι, (B : Matrix ι ι ℤ) i j : ℤ) : ℝ) * x j) '' P) =
          ((fun x : ι → ℝ ↦ ∑ j, (-((A : Matrix ι ι ℤ) i₀ j : ℝ)) * x j) '' P) := by
        simp_rw [hB_rowSum, Int.cast_neg]
      rw [heq, image_neg_linear_eq, Real.sSup_neg]
    have hinfB₀ : -sInf ((fun x : ι → ℝ ↦ ∑ j, ((B : Matrix ι ι ℤ) i₀ j : ℝ) * x j) '' P) =
        sSup ((fun x : ι → ℝ ↦
          ∑ j, ((∑ i : ι, (A : Matrix ι ι ℤ) i j : ℤ) : ℝ) * x j) '' P) := by
      have heq : ((fun x : ι → ℝ ↦ ∑ j, ((B : Matrix ι ι ℤ) i₀ j : ℝ) * x j) '' P) =
          ((fun x : ι → ℝ ↦
            ∑ j, (-((∑ i : ι, (A : Matrix ι ι ℤ) i j : ℤ) : ℝ)) * x j) '' P) := by
        simp_rw [B, rowReplaceNegSum_apply_self, Int.cast_neg]
      rw [heq, image_neg_linear_eq, Real.sInf_neg, neg_neg]
    rw [l1Size_matrixAffineEquiv B v hP, l1Size_matrixAffineEquiv A v hP, hsupB,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (a := i₀) _
        (fun i ↦ sInf ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P))
        (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
          sInf ((fun x : ι → ℝ ↦ ∑ j, ((B : Matrix ι ι ℤ) i j : ℝ) * x j) '' P) =
        ∑ i ∈ Finset.univ.erase i₀,
          sInf ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp_rw [B, rowReplaceNegSum_apply_of_ne A (Finset.mem_erase.mp hi).1]
    rw [hrest, sub_eq_add_neg, neg_add, hinfB₀]
    ring

end IntroLemmas

/-! ### Benchmark witnesses -/

section Witnesses

/-- The standard coordinate simplex `TauCeti.coordinateSimplex ι` is an empty lattice polytope. -/
theorem coordinateSimplex_isEmptyLatticePolytope (ι : Type*) [Fintype ι] :
    IsEmptyLatticePolytope (TauCeti.coordinateSimplex ι) := by
  classical
  rw [isEmptyLatticePolytope_iff]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · let S : Finset (ι → ℤ) := insert 0 (Finset.univ.image fun i ↦ Pi.single i (1 : ℤ))
    rw [isLatticePolytope_iff]
    refine ⟨S, ?_⟩
    rw [coordinateSimplex_eq_convexHull_single]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, S]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, Or.inl rfl, intCast_zero⟩
      · refine ⟨Pi.single i 1, Or.inr ⟨i, rfl⟩, ?_⟩
        funext j; by_cases hij : j = i <;> simp [intCast_apply, hij]
    · rintro ⟨_, rfl | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl intCast_zero
      · exact Or.inr ⟨i, by funext j; by_cases hij : j = i <;> simp [intCast_apply, hij]⟩
  · rw [TauCeti.mem_coordinateSimplex] at hz
    have hz0 : ∀ i, 0 ≤ z i := fun i ↦ by
      have := hz.1 i; rw [intCast_apply] at this; exact_mod_cast this
    have hzsum : ∑ i, z i ≤ 1 := by
      have := hz.2; simp_rw [intCast_apply] at this; exact_mod_cast this
    have hsum0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ ↦ hz0 i
    rcases (by omega : ∑ i, z i = 0 ∨ ∑ i, z i = 1) with h0 | h1
    · have hzero : z = 0 := funext fun i ↦ by
        have hle := Finset.single_le_sum (fun j _ ↦ hz0 j) (Finset.mem_univ i)
        have hi0 := hz0 i
        rw [Pi.zero_apply]
        omega
      rw [hzero, intCast_zero, mem_extremePoints_iff_left]
      refine ⟨by rw [TauCeti.mem_coordinateSimplex]; simp, fun a ha b hb hab ↦ ?_⟩
      rcases hab with ⟨u, v, hu, hv, _, huv⟩
      rw [TauCeti.mem_coordinateSimplex] at ha hb
      exact funext fun i ↦ by
        have hi : u * a i + v * b i = 0 := by simpa using congrFun huv i
        dsimp only [Pi.zero_apply]
        nlinarith [ha.1 i, hb.1 i]
    · have hex : ∃ i, z i = 1 := by
        by_contra hnone
        push Not at hnone
        have hlt : ∀ i, z i = 0 := fun i ↦ by
          have hle := Finset.single_le_sum (fun j _ ↦ hz0 j) (Finset.mem_univ i)
          have hi0 := hz0 i
          have hne1 := hnone i
          omega
        simp [hlt] at h1
      rcases hex with ⟨i, hi⟩
      have hsingle : z = Pi.single i 1 := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [hi]
        · rw [Pi.single_eq_of_ne hji]
          have hsum_pair := Finset.add_sum_erase (s := Finset.univ) (f := z) (a := i)
            (Finset.mem_univ i)
          have hle := Finset.single_le_sum (fun k _ ↦ hz0 k)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have hzj := hz0 j
          omega
      have hcast : intCast z = Pi.single i (1 : ℝ) := by
        funext j; by_cases hji : j = i <;> simp [intCast_apply, hsingle, hji]
      rw [hcast, mem_extremePoints_iff_left]
      refine ⟨by rw [TauCeti.mem_coordinateSimplex]; exact ⟨fun j ↦ by
          by_cases hji : j = i <;> simp [hji], by simp⟩,
        fun a ha b hb hab ↦ ?_⟩
      rcases hab with ⟨u, v, hu, hv, huv1, huv⟩
      rw [TauCeti.mem_coordinateSimplex] at ha hb
      have hai : a i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ ha.1 j) (Finset.mem_univ i)).trans
        ha.2
      have hbi : b i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hb.1 j) (Finset.mem_univ i)).trans
        hb.2
      have hi1 : u * a i + v * b i = 1 := by simpa using congrFun huv i
      have ha1 : a i = 1 := by nlinarith
      exact funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [ha1]
        · rw [Pi.single_eq_of_ne hji]
          have hle := Finset.single_le_sum (fun k _ ↦ ha.1 k)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have hsum := ha.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
          linarith [ha.1 j]

/-- Positive witness: the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ has
$\mathrm{ls}_\square([0, 1]^2) = 1$. -/
theorem unitSquare_latticeSizeCube :
    latticeSizeCube (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
  apply le_antisymm
  · refine latticeSizeCube_le (isUnimodularAffineEquiv_matrixAffineEquiv 1 0) ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [matrixAffineEquiv_apply, intCast_zero, add_zero] using hx
  · refine le_latticeSizeCube_of_forall_matrix isCompact_Icc.isBounded 1 fun A ↦ ?_
    refine ⟨0, ?_⟩
    have h0_mem : (0 : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by simp
    have hrow_ne : (fun j : Fin 2 ↦ (A : Matrix (Fin 2) (Fin 2) ℤ) 0 j) ≠ 0 :=
      (isPrimitiveVec_row_of_gl A 0).ne_zero
    have hex : ∃ j : Fin 2, (A : Matrix (Fin 2) (Fin 2) ℤ) 0 j ≠ 0 := by
      by_contra h0; push Not at h0; exact hrow_ne (funext h0)
    obtain ⟨j, hj⟩ := hex
    have hej_mem : Pi.single j (1 : ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
      refine ⟨fun k ↦ by by_cases hkj : k = j <;> simp [hkj],
        fun k ↦ by by_cases hkj : k = j <;> simp [hkj]⟩
    have hbdd : Bornology.IsBounded (Set.Icc (0 : Fin 2 → ℝ) 1) := isCompact_Icc.isBounded
    have hupp := (isBounded_image_linear
      (fun k : Fin 2 ↦ ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 k : ℝ)) hbdd).1
    have hlow := (isBounded_image_linear
      (fun k : Fin 2 ↦ ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 k : ℝ)) hbdd).2
    have hv0 : (0 : ℝ) ∈ ((fun x : Fin 2 → ℝ ↦
        ∑ k, ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 k : ℝ) * x k) '' Set.Icc 0 1) :=
      ⟨0, h0_mem, by simp⟩
    have hvj : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 j : ℝ) ∈ ((fun x : Fin 2 → ℝ ↦
        ∑ k, ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 k : ℝ) * x k) '' Set.Icc 0 1) :=
      ⟨Pi.single j 1, hej_mem, by simp [Pi.single_apply]⟩
    have hs1 := le_csSup hupp hv0
    have hs2 := le_csSup hupp hvj
    have hi1 := csInf_le hlow hv0
    have hi2 := csInf_le hlow hvj
    have habs : (1 : ℝ) ≤ |((A : Matrix (Fin 2) (Fin 2) ℤ) 0 j : ℝ)| := by
      exact_mod_cast Int.one_le_abs hj
    rw [dirLatticeWidth_def, Nat.cast_one]
    rcases le_or_gt ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 j) 0 with hj0 | hj0
    · have : (1 : ℝ) ≤ -((A : Matrix (Fin 2) (Fin 2) ℤ) 0 j : ℝ) := by
        simpa [abs_of_nonpos
          (show ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 j : ℝ) ≤ 0 by exact_mod_cast hj0)] using habs
      linarith
    · have : (1 : ℝ) ≤ ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 j : ℝ) := by
        simpa [abs_of_pos
          (show (0 : ℝ) < ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 j : ℝ) by exact_mod_cast hj0)]
          using habs
      linarith

/-- Positive witness: the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ has
$\mathrm{ls}_\Delta([0, 1]^2) = 2$. -/
theorem unitSquare_latticeSizeSimplex :
    latticeSizeSimplex (Set.Icc (0 : Fin 2 → ℝ) 1) = 2 := by
  apply le_antisymm
  · refine latticeSizeSimplex_le (isUnimodularAffineEquiv_matrixAffineEquiv 1 0) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : matrixAffineEquiv (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) (0 : Fin 2 → ℤ) x =
        x := by
      ext i
      simp [matrixAffineEquiv_apply]
    rw [h1, mem_smul_coordinateSimplex_iff (by norm_num)]
    have h0 : x 0 ≤ 1 := by simpa using hx.2 0
    have h1' : x 1 ≤ 1 := by simpa using hx.2 1
    exact ⟨fun i ↦ hx.1 i, by norm_num; linarith⟩
  · rw [le_latticeSizeSimplex_iff isCompact_Icc.isBounded]
    intro l f hf hsub
    rw [isUnimodularAffineEquiv_iff] at hf
    by_contra! hl
    have hl1 : l ≤ 1 := by omega
    let corners : Fin 4 → (Fin 2 → ℝ) := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]
    have hc_int : ∀ a : Fin 4, ∃ z : Fin 2 → ℤ, corners a = intCast z := fun a ↦ by
      fin_cases a
      · exact ⟨![0, 0], by ext i; fin_cases i <;> simp [corners, intCast_apply]⟩
      · exact ⟨![1, 0], by ext i; fin_cases i <;> simp [corners, intCast_apply]⟩
      · exact ⟨![0, 1], by ext i; fin_cases i <;> simp [corners, intCast_apply]⟩
      · exact ⟨![1, 1], by ext i; fin_cases i <;> simp [corners, intCast_apply]⟩
    have hc_mem : ∀ a : Fin 4, corners a ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := fun a ↦ by
      fin_cases a <;> simp [corners, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
    have hmap : ∀ a : Fin 4, ∃ b : Fin 3, f (corners a) = intCast
        ((![![0, 0], ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ℤ) b) := fun a ↦ by
      obtain ⟨z, hz⟩ := hc_int a
      obtain ⟨w, hw⟩ := hf.1 z
      have hw_mem : intCast w ∈ (l : ℝ) • TauCeti.coordinateSimplex (Fin 2) :=
        hw ▸ hz ▸ hsub ⟨corners a, hc_mem a, rfl⟩
      rw [mem_smul_coordinateSimplex_iff (Nat.cast_nonneg l)] at hw_mem
      have hw0 : 0 ≤ w 0 ∧ 0 ≤ w 1 := by
        have h0 := hw_mem.1 0; have h1 := hw_mem.1 1
        simp only [intCast_apply] at h0 h1
        exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
      have hws : w 0 + w 1 ≤ 1 := by
        have : (w 0 : ℝ) + (w 1 : ℝ) ≤ l := by
          simpa [Fin.sum_univ_two, intCast_apply] using hw_mem.2
        have hlt : (w 0 : ℝ) + (w 1 : ℝ) ≤ 1 := this.trans (by exact_mod_cast hl1)
        exact_mod_cast hlt
      rcases (by omega : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1))
        with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · refine ⟨0, ?_⟩
        rw [hz, hw]; congr 1; ext i; fin_cases i <;> simp [h0, h1]
      · refine ⟨1, ?_⟩
        rw [hz, hw]; congr 1; ext i; fin_cases i <;> simp [h0, h1]
      · refine ⟨2, ?_⟩
        rw [hz, hw]; congr 1; ext i; fin_cases i <;> simp [h0, h1]
    choose g hg using hmap
    have hginj : Function.Injective g := fun a₁ a₂ heq ↦ by
      have hfeq : f (corners a₁) = f (corners a₂) := by rw [hg a₁, hg a₂, heq]
      have hceq : corners a₁ = corners a₂ := f.injective hfeq
      fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | exact False.elim (by
        have h0 := congrFun hceq 0
        have h1 := congrFun hceq 1
        simp [corners] at h0 h1)
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard

/-- Negative witness: the lattice segment $[(0, 0), (2, 0)]$ is not primitive (it has lattice length
$2$). -/
theorem segment_two_zero_not_isPrimitiveSegment :
    ¬ IsPrimitiveSegment (0 : Fin 2 → ℤ) ![2, 0] := by
  rw [isPrimitiveSegment_iff_latticeSegmentLength_eq_one, latticeSegmentLength_eq_gcd]
  decide

/-- Negative witness: the vector $(2, 4) \in \mathbb{Z}^2$ is not primitive. -/
theorem not_isPrimitiveVec_two_four : ¬ IsPrimitiveVec (![2, 4] : Fin 2 → ℤ) := by
  rw [isPrimitiveVec_iff]
  decide

end Witnesses

end LatticePolytope
