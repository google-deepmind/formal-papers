module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.TaylorJump

/-!
# Good Frontier Covers and Local Analytic Sections for Smooth Power Pieces

This module establishes the empty-interior frontier cover machinery (`IsGoodCover`) used by
`HilbertJump.lean` to prove Gabrielov–Miller complement closure for restricted power families.

Main results:
- `Real.IsGoodCover`: existentially definable sets in `finiteRestrictedPowerFamily` with empty
  interior.
- `Real.empty_interior_xCoord_piece_of_all_yMinors_zero`,
  `Real.isGoodCover_xCoord_piece_of_dim_lt`: empty-interior projection bounds for critical and
  low-dimensional `SmoothPowerPiece`s via `OMinimalStructure.empty_interior_proj_of_rank_lt`.
- `Real.exists_analytic_section_of_yMinor_ne_zero`: local real-analytic `x`-section on a
  `SmoothPowerPiece` where a full `c × c` `y`-minor is nonzero.
- `Real.smoothPiece_subset_h_zero_open_of_dim_ge`,
  `Real.exists_goodCover_frontier_m_zero`: `m = 0` frontier covers and open-piece projection.
-/

@[expose] public section

open Filter FirstOrder.Language Set Topology
open scoped Matrix

namespace Real

/-! ### 1. Frontier-Cover Combinatorics and Empty-Interior Projection Lemmas -/

/-- Convenience predicate: `W ⊆ Fin n → ℝ` is `analyticOMinimalStructure`-definable, has empty
interior, and `compactifyVec '' (W ∩ openUnitCube n)` is existentially definable in
`finiteRestrictedPowerFamily (Finset.univ.image exps)`. -/
def IsGoodCover {n s : ℕ} (exps : Fin s → ℝ) (W : Set (Fin n → ℝ)) : Prop :=
  analyticOMinimalStructure.IsDefinable W ∧
  interior W = ∅ ∧
  IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps))
    (compactifyVec '' (W ∩ openUnitCube n))

lemma isGoodCover_def {n s : ℕ} (exps : Fin s → ℝ) (W : Set (Fin n → ℝ)) :
    IsGoodCover exps W ↔
      analyticOMinimalStructure.IsDefinable W ∧
      interior W = ∅ ∧
      IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps))
        (compactifyVec '' (W ∩ openUnitCube n)) := Iff.rfl

@[simp] lemma isGoodCover_empty {n s : ℕ} (exps : Fin s → ℝ) :
    IsGoodCover exps (∅ : Set (Fin n → ℝ)) := by
  refine ⟨OMinimalStructure.IsDefinable.empty analyticOMinimalStructure n, interior_empty, ?_⟩
  rw [Set.empty_inter, Set.image_empty]
  exact IsExistentialDefinableIn.empty

lemma isGoodCover_union {n s : ℕ} {exps : Fin s → ℝ} {W₁ W₂ : Set (Fin n → ℝ)}
    (h₁ : IsGoodCover exps W₁) (h₂ : IsGoodCover exps W₂) :
    IsGoodCover exps (W₁ ∪ W₂) := by
  refine ⟨h₁.1.union h₂.1, OMinimalStructure.empty_interior_union h₁.1 h₂.1 h₁.2.1 h₂.2.1, ?_⟩
  rw [Set.union_inter_distrib_right, Set.image_union]
  exact h₁.2.2.union h₂.2.2

lemma isGoodCover_biUnion {n s : ℕ} {ι : Type*} {exps : Fin s → ℝ} (t : Finset ι)
    {W : ι → Set (Fin n → ℝ)} (hW : ∀ i ∈ t, IsGoodCover exps (W i)) :
    IsGoodCover exps (⋃ i ∈ t, W i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [isGoodCover_empty]
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isGoodCover_union (hW a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))

lemma isGoodCover_iUnion_fintype {n s : ℕ} {ι : Type*} [Finite ι] {exps : Fin s → ℝ}
    {W : ι → Set (Fin n → ℝ)} (hW : ∀ i : ι, IsGoodCover exps (W i)) :
    IsGoodCover exps (⋃ i : ι, W i) := by
  classical
  have hfin : (Set.univ : Set ι).Finite := Set.finite_univ
  have hEq : (⋃ i : ι, W i) = ⋃ i ∈ hfin.toFinset, W i := by ext x; simp
  rw [hEq]
  exact isGoodCover_biUnion hfin.toFinset fun i _ ↦ hW i

lemma exists_goodCover_iUnion_fintype {n s : ℕ} {ι : Type*} [Finite ι] {exps : Fin s → ℝ}
    {A : ι → Set (Fin n → ℝ)}
    (hA : ∀ i : ι, ∃ W : Set (Fin n → ℝ), A i ⊆ W ∧ IsGoodCover exps W) :
    ∃ W : Set (Fin n → ℝ), (⋃ i : ι, A i) ⊆ W ∧ IsGoodCover exps W := by
  classical
  refine ⟨⋃ i : ι, (hA i).choose, ?_, isGoodCover_iUnion_fintype fun i ↦ (hA i).choose_spec.2⟩
  exact Set.iUnion_subset fun i ↦
    (hA i).choose_spec.1.trans (Set.subset_iUnion (fun j ↦ (hA j).choose) i)

private lemma isDefinable_powerBox_inter_eqs {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    analyticOMinimalStructure.IsDefinable
      {w : Fin (n + m) → ℝ | w ∈ powerBox n m ∧ ∀ p ∈ eqs, evalPowerPolyVec exps p w = 0} := by
  classical
  let D := analyticOMinimalStructure
  have hB : D.IsDefinable (powerBox n m) := isDefinable_powerBox_analytic n m
  have hB_cl : powerBox n m ⊆ closedPowerBox n m := powerBox_subset_closedPowerBox n m
  induction eqs with
  | nil =>
    refine hB.of_eq (Set.ext fun w ↦ by simp)
  | cons p ps ih =>
    have hp : D.IsDefinableFun (powerBox n m) (evalPowerPolyVec exps p) :=
      (isDefinableFun_evalPowerPolyVec_analytic exps p).mono hB hB_cl
    let p₀ : (Fin (n + m) → ℝ) → ℝ := fun w ↦
      if w ∈ powerBox n m then evalPowerPolyVec exps p w else 0
    have hp₀ : D.IsDefinableFun Set.univ p₀ := isDefFun_extend_zero_of_definable hp
    have hp_def : D.IsDefinable {w | w ∈ powerBox n m ∧ evalPowerPolyVec exps p w = 0} := by
      refine (hB.inter (OMinimalStructure.isDef_fun_eq hp₀
        (OMinimalStructure.isDef_fun_const D (n + m) 0))).of_eq (Set.ext fun w ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_right fun hw ↦ by simp [p₀, hw]
    refine (hp_def.inter ih).of_eq (Set.ext fun w ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    tauto

lemma isExistentialDefinableIn_compactify_xCoord_basic {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps))
      (compactifyVec '' ((Prod.fst '' basicPowerSet exps eqs ineqs) ∩ openUnitCube n)) := by
  have hsub : Prod.fst '' basicPowerSet exps eqs ineqs ⊆ openUnitCube n := by
    rintro x ⟨p, hp, rfl⟩; exact hp.1
  rw [Set.inter_eq_left.mpr hsub]
  exact isExistentialDefinableIn_of_basicPowerSet exps eqs ineqs

lemma isGoodCover_xCoord_piece_inter_zero {n m s d : ℕ} (exps : Fin s → ℝ)
    (R : SmoothPowerPiece (n := n) (m := m) exps d)
    (extra : List (MvPolynomial (PowerVar n m s) ℝ))
    (hint : interior (xCoord ''
      (R.toSet ∩ {w | ∀ p ∈ extra, evalPowerPolyVec exps p w = 0})) = ∅) :
    IsGoodCover exps (xCoord ''
      (R.toSet ∩ {w | ∀ p ∈ extra, evalPowerPolyVec exps p w = 0})) := by
  classical
  obtain ⟨eqs, ineqs, hbasic⟩ := R.exists_basicPowerSet_eq_vecToPair_image
  let S : Set (Fin (n + m) → ℝ) :=
    R.toSet ∩ {w | ∀ p ∈ extra, evalPowerPolyVec exps p w = 0}
  let eqs' : Finset (MvPolynomial (PowerVar n m s) ℝ) := eqs ∪ extra.toFinset
  have hS_basic : basicPowerSet exps eqs' ineqs = vecToPair '' S := by
    ext ⟨x, y⟩
    simp only [basicPowerSet_def, Set.mem_ofPred_eq, eqs', Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hy, hEq, hIneq⟩
      have hmemB : (x, y) ∈ basicPowerSet exps eqs ineqs :=
        ⟨hx, hy, fun f hf ↦ hEq f (Or.inl hf), hIneq⟩
      rw [← hbasic] at hmemB
      obtain ⟨w, hwR, hwp⟩ := hmemB
      refine ⟨w, ⟨hwR, fun p hp ↦ ?_⟩, hwp⟩
      have hw_eq : w = pairToVec (x, y) := by rw [← hwp, pairToVec_vecToPair]
      rw [hw_eq, evalPowerPolyVec_pairToVec]
      exact hEq p (Or.inr hp)
    · rintro ⟨w, ⟨hwR, hwEx⟩, hwp⟩
      have hmemB : (x, y) ∈ basicPowerSet exps eqs ineqs := by
        rw [← hbasic]; exact ⟨w, hwR, hwp⟩
      have hw_eq : w = pairToVec (x, y) := by rw [← hwp, pairToVec_vecToPair]
      refine ⟨hmemB.1, hmemB.2.1, fun f hf ↦ ?_, hmemB.2.2.2⟩
      rcases hf with hf | hf
      · exact hmemB.2.2.1 f hf
      · have hfx := hwEx f hf
        rw [hw_eq, evalPowerPolyVec_pairToVec] at hfx
        exact hfx
  have hproj_eq : xCoord '' S = Prod.fst '' basicPowerSet exps eqs' ineqs := by
    rw [hS_basic, Set.image_image]
    rfl
  have hS_def : analyticOMinimalStructure.IsDefinable S := by
    have hEx_def := isDefinable_powerBox_inter_eqs exps extra
    have hEqS : S = R.toSet ∩
        {w : Fin (n + m) → ℝ | w ∈ powerBox n m ∧ ∀ p ∈ extra, evalPowerPolyVec exps p w = 0} := by
      ext w
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hR, hE⟩ ↦ ⟨hR, hR.1, hE⟩, fun ⟨hR, _, hE⟩ ↦ ⟨hR, hE⟩⟩
    rw [hEqS]
    exact R.isDefinable.inter hEx_def
  have hx_def : analyticOMinimalStructure.IsDefinable (xCoord '' S) := by
    refine hS_def.exists_append.of_eq (Set.ext fun x ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Fin.append x y, hy, by ext i; simp [xCoord_def]⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨yCoord z, ?_⟩
      convert hz using 1
      exact pairToVec_vecToPair z
  refine ⟨hx_def, hint, ?_⟩
  rw [hproj_eq]
  exact isExistentialDefinableIn_compactify_xCoord_basic exps eqs' ineqs

/-- For any `SmoothPowerPiece R`, the subset where all `R.c × R.c` `y`-minors of `R.H` vanish has
empty-interior `xCoord`-projection. -/
theorem empty_interior_xCoord_piece_of_all_yMinors_zero {n m s d : ℕ} (exps : Fin s → ℝ)
    (R : SmoothPowerPiece (n := n) (m := m) exps d) :
    interior (xCoord ''
      (R.toSet ∩
        {w | ∀ p ∈ allYJacMinorPolys exps R.H R.c, evalPowerPolyVec exps p w = 0})) = ∅ := by
  let S : Set (Fin (n + m) → ℝ) :=
    R.toSet ∩ {w | ∀ p ∈ allYJacMinorPolys exps R.H R.c, evalPowerPolyVec exps p w = 0}
  have hS_def : analyticOMinimalStructure.IsDefinable S := by
    have hEx := isDefinable_powerBox_inter_eqs exps (allYJacMinorPolys exps R.H R.c)
    have hEqS : S = R.toSet ∩ {w | w ∈ powerBox n m ∧
        ∀ p ∈ allYJacMinorPolys exps R.H R.c, evalPowerPolyVec exps p w = 0} := by
      ext w; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hR, hE⟩ ↦ ⟨hR, hR.1, hE⟩, fun ⟨hR, _, hE⟩ ↦ ⟨hR, hE⟩⟩
    rw [hEqS]
    exact R.isDefinable.inter hEx
  have hS_pos : ∀ w ∈ S, w ∈ posYDomain n m := fun w hw ↦ powerBox_subset_posYDomain n m hw.1.1
  refine OMinimalStructure.empty_interior_proj_of_rank_lt
    (D := analyticOMinimalStructure) (h := fun r w ↦ evalPowerPolyVec exps (R.H r) w)
    hS_def
    (fun r w hw ↦ (hasFDerivAt_evalPowerPolyVec exps (R.H r) (hS_pos w hw)).differentiableAt)
    (fun r w hw ↦ R.H_zero w hw.1 r)
    (fun w hw ↦ ?_)
  let J : Matrix (Fin R.c) (Fin (n + m)) ℝ :=
    Matrix.of fun r col ↦ evalPowerPolyVec exps (pderivPower exps col (R.H r)) w
  have hfull : ∃ colEmb : Fin R.c → Fin (n + m), (J.submatrix id colEmb).det ≠ 0 := by
    refine ⟨fun k ↦ R.e (Sum.inl k), ?_⟩
    have hsub : J.submatrix id (fun k ↦ R.e (Sum.inl k)) = Matrix.of fun r k ↦
        evalPowerPolyVec exps (jacMatrixPoly exps R.e R.H r k) w := by
      ext r k; simp [J, jacMatrixPoly_def]
    rw [hsub]
    have hdet := R.det_ne_zero w hw.1
    rwa [jacDetPoly_def, evalPowerPolyVec_det] at hdet
  have hy0 : ∀ colEmb : Fin R.c → Fin m,
      (J.submatrix id (fun b ↦ Fin.natAdd n (colEmb b))).det = 0 := by
    intro colEmb
    have h0 := hw.2 (yJacMinorPoly exps R.H id colEmb)
      ((mem_allYJacMinorPolys_iff exps R.H R.c _).mpr ⟨id, colEmb, rfl⟩)
    have hsub : J.submatrix id (fun b ↦ Fin.natAdd n (colEmb b)) = Matrix.of fun a b ↦
        evalPowerPolyVec exps (pderivPower exps (Fin.natAdd n (colEmb b)) (R.H a)) w := by
      ext a b; rfl
    rw [hsub]
    simpa only [yJacMinorPoly_def, evalPowerPolyVec_det, Matrix.of_apply, id_eq] using h0
  have hnot := not_surjective_xCoord_ker_of_all_yMinors_zero J hfull hy0
  intro hsurj
  apply hnot
  intro x
  obtain ⟨⟨v, hv⟩, hvx⟩ := hsurj x
  refine ⟨⟨v, ?_⟩, hvx⟩
  ext r
  have hfd := (hasFDerivAt_evalPowerPolyVec exps (R.H r) (hS_pos w hw)).fderiv
  have hvr := hv r
  rw [hfd] at hvr
  simpa only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply]
    using hvr

/-- Any `SmoothPowerPiece R` of dimension `d < n` has empty-interior `xCoord`-projection and
is a good cover. -/
theorem isGoodCover_xCoord_piece_of_dim_lt {n m s d : ℕ} (exps : Fin s → ℝ)
    (R : SmoothPowerPiece (n := n) (m := m) exps d) (hd : d < n) :
    IsGoodCover exps (xCoord '' R.toSet) := by
  have hcm : m < R.c := by have := R.card_eq; omega
  have hall0 : ∀ w ∈ R.toSet, ∀ p ∈ allYJacMinorPolys exps R.H R.c,
      evalPowerPolyVec exps p w = 0 := by
    intro w _ p hp
    obtain ⟨rowEmb, colEmb, rfl⟩ := (mem_allYJacMinorPolys_iff exps R.H R.c p).mp hp
    have hnot_inj : ¬ Function.Injective colEmb := by
      intro hinj
      have hle := Fintype.card_le_of_injective colEmb hinj
      simp only [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    rw [yJacMinorPoly_def, evalPowerPolyVec_det]
    exact Matrix.det_zero_of_column_eq hne fun row ↦ by simp [hab]
  have hEq : R.toSet ∩ {w | ∀ p ∈ allYJacMinorPolys exps R.H R.c, evalPowerPolyVec exps p w = 0} =
      R.toSet := Set.inter_eq_left.mpr hall0
  have hint : interior (xCoord '' R.toSet) = ∅ := by
    rw [← hEq]
    exact empty_interior_xCoord_piece_of_all_yMinors_zero exps R
  have hint0 : interior (xCoord '' (R.toSet ∩
      {w | ∀ p ∈ ([] : List (MvPolynomial (PowerVar n m s) ℝ)),
        evalPowerPolyVec exps p w = 0})) = ∅ := by
    simpa only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
      Set.inter_univ] using hint
  simpa only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
    Set.inter_univ] using isGoodCover_xCoord_piece_inter_zero exps R [] hint0

/-! ### 2. Local Real-Analytic Section Where a Full `y`-Minor is Nonzero -/

/-- If a `SmoothPowerPiece R` has a point `w₀ ∈ R.toSet` where some `R.c × R.c` `y`-minor of
`R.H` is nonzero, then `R` admits a local differentiable (in fact real-analytic) `x`-section
`γ : B(xCoord w₀, ε) → R.toSet` with `γ (xCoord w₀) = w₀` and `xCoord (γ x) = x`. -/
theorem exists_analytic_section_of_yMinor_ne_zero {n m s d : ℕ} (exps : Fin s → ℝ)
    (R : SmoothPowerPiece (n := n) (m := m) exps d) {w₀ : Fin (n + m) → ℝ} (hw₀ : w₀ ∈ R.toSet)
    {rowEmb : Fin R.c → Fin R.c} {colEmb : Fin R.c → Fin m}
    (hminor : evalPowerPolyVec exps (yJacMinorPoly exps R.H rowEmb colEmb) w₀ ≠ 0) :
    ∃ (γ : (Fin n → ℝ) → (Fin (n + m) → ℝ)) (ε L : ℝ),
      0 < ε ∧ 0 ≤ L ∧ γ (xCoord w₀) = w₀ ∧
      (∀ x : Fin n → ℝ, dist x (xCoord w₀) < ε → γ x ∈ R.toSet ∧ xCoord (γ x) = x) ∧
      (∀ x : Fin n → ℝ, dist x (xCoord w₀) < ε → dist (γ x) w₀ ≤ L * dist x (xCoord w₀)) := by
  classical
  have hrow_inj : Function.Injective rowEmb := by
    intro a b hab
    by_contra hne
    apply hminor
    rw [yJacMinorPoly_def, evalPowerPolyVec_det]
    exact Matrix.det_zero_of_row_eq hne (funext fun col ↦ by simp [Matrix.of_apply, hab])
  have hcol_inj : Function.Injective colEmb := by
    intro a b hab
    by_contra hne
    apply hminor
    rw [yJacMinorPoly_def, evalPowerPolyVec_det]
    exact Matrix.det_zero_of_column_eq hne fun row ↦ by simp [Matrix.of_apply, hab]
  let eRow : Fin R.c ≃ Fin R.c :=
    Equiv.ofBijective rowEmb (Finite.injective_iff_bijective.mp hrow_inj)
  have hminor_id : evalPowerPolyVec exps (yJacMinorPoly exps R.H id colEmb) w₀ ≠ 0 := by
    intro h0
    apply hminor
    simp only [yJacMinorPoly_def, evalPowerPolyVec_det, Matrix.of_apply, id_eq] at h0 ⊢
    have hsub : (Matrix.of fun a b : Fin R.c ↦
        evalPowerPolyVec exps
          (pderivPower exps (Fin.natAdd n (colEmb b)) (R.H (rowEmb a))) w₀) =
        (Matrix.of fun a b : Fin R.c ↦
          evalPowerPolyVec exps
            (pderivPower exps (Fin.natAdd n (colEmb b)) (R.H a)) w₀).submatrix eRow id := by
      ext a b; simp [eRow]
    rw [hsub, Matrix.det_permute, h0, mul_zero]
  let dep : Fin R.c → Fin (n + m) := fun k ↦ Fin.natAdd n (colEmb k)
  have hdep_inj : Function.Injective dep :=
    (Fin.natAdd_injective m n).comp hcol_inj
  let depSet : Finset (Fin (n + m)) := Finset.univ.image dep
  have hdep_card : depSet.card = R.c := by
    rw [Finset.card_image_of_injective _ hdep_inj, Finset.card_fin]
  have hcompl_card : Fintype.card {k : Fin (n + m) // k ∉ depSet} = d := by
    have h1 : Fintype.card {k : Fin (n + m) // k ∉ depSet} = depSetᶜ.card := by
      rw [← Fintype.card_coe depSetᶜ]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ (Finset.mem_compl).symm)
    rw [h1, Finset.card_compl, Fintype.card_fin, hdep_card]
    have := R.card_eq; omega
  let eDep : Fin R.c ≃ {k : Fin (n + m) // k ∈ depSet} :=
    Equiv.ofBijective (fun k ↦ ⟨dep k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
      ⟨fun k₁ k₂ h ↦ hdep_inj (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hx; ⟨k, Subtype.ext hk⟩⟩
  obtain ⟨eFree⟩ : Nonempty (Fin d ≃ {k : Fin (n + m) // k ∉ depSet}) :=
    ⟨(finCongr hcompl_card.symm).trans (Fintype.equivFin _).symm⟩
  let eSub : Fin R.c ⊕ Fin d ≃ Fin (n + m) :=
    (eDep.sumCongr eFree).trans (Equiv.sumCompl (· ∈ depSet))
  have heSub_inl : ∀ k : Fin R.c, eSub (Sum.inl k) = Fin.natAdd n (colEmb k) := fun k ↦ rfl
  have hdet_sub : evalPowerPolyVec exps (jacDetPoly exps eSub R.H) w₀ ≠ 0 := by
    have hEq : jacDetPoly exps eSub R.H = yJacMinorPoly exps R.H id colEmb := by
      rw [jacDetPoly_def, yJacMinorPoly_def]
      congr 1
    rwa [hEq]
  obtain ⟨Ψ, U, W, hU_open, hW_open, hu₀_U, hw₀_W, hW_pos, hΨ_an, hΨu₀, hΨ_props, _⟩ :=
    exists_analytic_chart_of_jacDet_ne_zero exps eSub R.H
      (powerBox_subset_posYDomain n m hw₀.1) (R.H_zero w₀ hw₀) hdet_sub
  obtain ⟨W_op, hW_op_open, hw₀_Wop, hW_op⟩ := R.hopen w₀ hw₀
  let u₀ : Fin d → ℝ := fun b ↦ w₀ (eSub (Sum.inr b))
  have hx_not_dep : ∀ i : Fin n, Fin.castAdd m i ∉ depSet := by
    intro i hi
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
    have hval := congrArg Fin.val hk
    simp only [dep, Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  let idxX : Fin n → Fin d := fun i ↦ eFree.symm ⟨Fin.castAdd m i, hx_not_dep i⟩
  have hidxX_spec : ∀ i : Fin n, eSub (Sum.inr (idxX i)) = Fin.castAdd m i := fun i ↦ by
    change (eFree (eFree.symm ⟨Fin.castAdd m i, hx_not_dep i⟩)).val = Fin.castAdd m i
    rw [Equiv.apply_symm_apply]
  have hidxX_inj : Function.Injective idxX := by
    intro i₁ i₂ h
    have h1 := congrArg (fun b ↦ eSub (Sum.inr b)) h
    rw [hidxX_spec i₁, hidxX_spec i₂] at h1
    exact Fin.castAdd_injective n m h1
  let embed : (Fin n → ℝ) → (Fin d → ℝ) := fun x b ↦
    if h : ∃ i : Fin n, idxX i = b then x h.choose else u₀ b
  have hembed_x₀ : embed (xCoord w₀) = u₀ := by
    ext b
    dsimp only [embed]
    split_ifs with h
    · simp only [xCoord_def, u₀]
      rw [← hidxX_spec h.choose, h.choose_spec]
    · rfl
  have hembed_idx : ∀ x : Fin n → ℝ, ∀ i : Fin n, embed x (idxX i) = x i := fun x i ↦ by
    have hex : ∃ i' : Fin n, idxX i' = idxX i := ⟨i, rfl⟩
    have hch : hex.choose = i := hidxX_inj hex.choose_spec
    simp only [embed, hex, ↓reduceDIte, hch]
  have hembed_diff : Differentiable ℝ embed := by
    intro x
    refine differentiableAt_pi.mpr fun b ↦ ?_
    dsimp only [embed]
    split_ifs with h
    · exact differentiableAt_apply h.choose x
    · exact differentiableAt_const (u₀ b)
  let γ : (Fin n → ℝ) → (Fin (n + m) → ℝ) := fun x ↦ Ψ (embed x)
  have hγ_x₀ : γ (xCoord w₀) = w₀ := by
    dsimp only [γ]
    rw [hembed_x₀]
    exact hΨu₀
  have hγ_diff : DifferentiableAt ℝ γ (xCoord w₀) :=
    (hembed_x₀.symm ▸ (hΨ_an u₀ hu₀_U).differentiableAt).comp (xCoord w₀) (hembed_diff (xCoord w₀))
  let V : Set (Fin n → ℝ) := embed ⁻¹' (U ∩ Ψ ⁻¹' W_op)
  have hV_open : IsOpen V := by
    have hU₀ : IsOpen (U ∩ Ψ ⁻¹' W_op) := by
      rw [isOpen_iff_mem_nhds]
      intro u hu
      exact Filter.inter_mem (hU_open.mem_nhds hu.1)
        ((hΨ_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds (hW_op_open.mem_nhds hu.2))
    exact hU₀.preimage hembed_diff.continuous
  have hx₀_V : xCoord w₀ ∈ V := ⟨by rwa [hembed_x₀], by
    change Ψ (embed (xCoord w₀)) ∈ W_op
    rw [hembed_x₀]
    exact hΨu₀.symm ▸ hw₀_Wop⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hV_open (xCoord w₀) hx₀_V
  -- Pointwise Lipschitz bound at `xCoord w₀` from `hγ_diff`
  have hfd := hγ_diff.hasFDerivAt
  have ho := hfd.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  have h1 : ∀ᶠ x in 𝓝 (xCoord w₀),
      ‖γ x - γ (xCoord w₀) - fderiv ℝ γ (xCoord w₀) (x - xCoord w₀)‖ ≤ 1 * ‖x - xCoord w₀‖ :=
    ho zero_lt_one
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp h1
  let ε : ℝ := min ε₁ ε₂
  let L : ℝ := ‖fderiv ℝ γ (xCoord w₀)‖ + 1
  refine ⟨γ, ε, L, lt_min hε₁ hε₂, by positivity, hγ_x₀, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxV : x ∈ V := hball₁ (lt_of_lt_of_le hx (min_le_left _ _))
    have hΨ_mem := hΨ_props (embed x) hxV.1
    refine ⟨hW_op (γ x) hxV.2 hΨ_mem.2.2.1, ?_⟩
    ext i
    simp only [xCoord_def, γ, ← hidxX_spec i, hΨ_mem.2.1 (idxX i), hembed_idx]
  · have h2 := hball₂ (lt_of_lt_of_le hx (min_le_right _ _))
    rw [one_mul, hγ_x₀] at h2
    have htri : ‖γ x - w₀‖ ≤
        ‖γ x - w₀ - fderiv ℝ γ (xCoord w₀) (x - xCoord w₀)‖ +
          ‖fderiv ℝ γ (xCoord w₀) (x - xCoord w₀)‖ := by
      have heq : γ x - w₀ = (γ x - w₀ - fderiv ℝ γ (xCoord w₀) (x - xCoord w₀)) +
          fderiv ℝ γ (xCoord w₀) (x - xCoord w₀) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have hop := (fderiv ℝ γ (xCoord w₀)).le_opNorm (x - xCoord w₀)
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖γ x - w₀‖ ≤ ‖x - xCoord w₀‖ + ‖fderiv ℝ γ (xCoord w₀)‖ * ‖x - xCoord w₀‖ :=
          htri.trans (add_le_add h2 hop)
      _ = L * ‖x - xCoord w₀‖ := by dsimp only [L]; ring

/-! ### 3. Interior `Δ_y ≠ 0` Boundary Lemmas and `m = 0` Case -/

/-- On a zero locus `{h = 0, Δ_y ≠ 0}` in `powerBox n m`, NO `SmoothPowerPiece R` can have
dimension `> n`, and any `n`-dimensional piece `R` containing `z₀` covers an open neighborhood of
`z₀` inside `{h = 0}`. -/
lemma smoothPiece_subset_h_zero_open_of_dim_ge {n m s d : ℕ} (exps : Fin s → ℝ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ)
    (R : SmoothPowerPiece (n := n) (m := m) exps d) (hd : n ≤ d)
    (hR_h : ∀ z ∈ R.toSet, ∀ a : Fin m, evalPowerPolyVec exps (h a) z = 0)
    {z₀ : Fin (n + m) → ℝ} (hz₀ : z₀ ∈ R.toSet)
    (hΔ₀ : evalPowerPolyVec exps (yJacDetPoly exps h) z₀ ≠ 0) :
    d = n ∧ ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
      ∀ z ∈ W, (∀ a : Fin m, evalPowerPolyVec exps (h a) z = 0) → z ∈ R.toSet := by
  classical
  -- Chart `Ψ_R : U_R → R.toSet` of `R` at `z₀`
  obtain ⟨Ψ_R, U_R, W_R, hU_R_open, _, hu₀_UR, hz₀_WR, _, hΨR_an, hΨR_u₀, hΨR_props, _⟩ :=
    exists_analytic_chart_of_jacDet_ne_zero exps R.e R.H
      (powerBox_subset_posYDomain n m hz₀.1) (R.H_zero z₀ hz₀) (R.det_ne_zero z₀ hz₀)
  obtain ⟨W_op, hW_op_open, hz₀_Wop, hW_op⟩ := R.hopen z₀ hz₀
  let u₀ : Fin d → ℝ := fun b ↦ z₀ (R.e (Sum.inr b))
  let U₁ : Set (Fin d → ℝ) := U_R ∩ Ψ_R ⁻¹' W_op
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (hU_R_open.mem_nhds hu.1)
      ((hΨR_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds (hW_op_open.mem_nhds hu.2))
  have hu₀_U₁ : u₀ ∈ U₁ := ⟨hu₀_UR, by change Ψ_R u₀ ∈ W_op; exact hΨR_u₀.symm ▸ hz₀_Wop⟩
  have hΨR_in_R : ∀ u ∈ U₁, Ψ_R u ∈ R.toSet := fun u hu ↦
    hW_op (Ψ_R u) hu.2 (hΨR_props u hu.1).2.2.1
  -- Show `L := fderiv ℝ (xCoord ∘ Ψ_R) u₀ : (Fin d → ℝ) → (Fin n → ℝ)` is injective
  let Φ : (Fin d → ℝ) → (Fin n → ℝ) := fun u ↦ xCoord (Ψ_R u)
  let xLin : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin n ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) (Fin.castAdd m i)
  have hΦ_eq : Φ = xLin ∘ Ψ_R := by ext u i; rfl
  have hΦ_an : AnalyticAt ℝ Φ u₀ := by
    rw [hΦ_eq]
    exact (xLin.analyticAt (Ψ_R u₀)).comp (hΨR_an u₀ hu₀_UR)
  have hΦ_fderiv : HasFDerivAt Φ (xLin.comp (fderiv ℝ Ψ_R u₀)) u₀ := by
    rw [hΦ_eq]
    exact xLin.hasFDerivAt.comp u₀ (hΨR_an u₀ hu₀_UR).differentiableAt.hasFDerivAt
  have hL_inj : Function.Injective (xLin.comp (fderiv ℝ Ψ_R u₀)) := by
    change Function.Injective (xLin.comp (fderiv ℝ Ψ_R u₀)).toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let w : Fin (n + m) → ℝ := fderiv ℝ Ψ_R u₀ v
    have hwx : xCoord w = 0 := by
      ext i
      have hi := congrFun hv i
      simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, xLin,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, xCoord_def,
        Pi.zero_apply] using hi
    -- `h a ∘ Ψ_R = 0` on `U₁` implies `J_y(h)(z₀) *ᵥ yCoord w = 0`
    let Jy : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun a j ↦ evalPowerPolyVec exps (pderivY exps j (h a)) z₀
    have hJy_det : Jy.det ≠ 0 := by
      rw [yJacDetPoly_def, yJacMinorPoly_def, evalPowerPolyVec_det] at hΔ₀
      convert hΔ₀ using 2
      ext a j; simp [Jy]
    have hJy_w : Jy *ᵥ yCoord w = 0 := by
      ext a
      have hcomp_zero : (fun u ↦ evalPowerPolyVec exps (h a) (Ψ_R u)) =ᶠ[𝓝 u₀] 0 :=
        Filter.eventually_of_mem (hU₁_open.mem_nhds hu₀_U₁) fun u hu ↦
          hR_h (Ψ_R u) (hΨR_in_R u hu) a
      have hfd_h := hasFDerivAt_evalPowerPolyVec exps (h a) (powerBox_subset_posYDomain n m hz₀.1)
      have hfd_comp := (hΨR_u₀.symm ▸ hfd_h).comp u₀
        (hΨR_an u₀ hu₀_UR).differentiableAt.hasFDerivAt
      have hfd_zero : HasFDerivAt (fun u ↦ evalPowerPolyVec exps (h a) (Ψ_R u)) 0 u₀ :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u₀).congr_of_eventuallyEq hcomp_zero
      have h0 := congrArg (fun f : (Fin d → ℝ) →L[ℝ] ℝ ↦ f v) (hfd_comp.unique hfd_zero)
      rw [show (Ψ_R fun j ↦ z₀ (R.e (Sum.inr j))) = z₀ from hΨR_u₀] at h0
      simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply] at h0
      rw [Fin.sum_univ_add] at h0
      have hwx' : ∀ i : Fin n, w (Fin.castAdd m i) = 0 := fun i ↦ congrFun hwx i
      simp only [w, hwx', mul_zero, Finset.sum_const_zero, zero_add, pderivPower_natAdd] at h0
      simpa only [Matrix.mulVec, dotProduct, Jy, Matrix.of_apply, yCoord_def, Pi.zero_apply, w]
        using h0
    have hwy : yCoord w = 0 := by
      have hinv := congrArg (Jy⁻¹ *ᵥ ·) hJy_w
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Jy (isUnit_iff_ne_zero.mpr hJy_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    have hw0 : w = 0 := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · exact congrFun hwx i
      · exact congrFun hwy j
    -- Since `(Ψ_R u) (R.e (Sum.inr b)) = u b` on `U_R`, `v b = w (R.e (Sum.inr b)) = 0`
    ext b
    have hcoord_eq : (fun u : Fin d → ℝ ↦ Ψ_R u (R.e (Sum.inr b))) =ᶠ[𝓝 u₀] (fun u ↦ u b) :=
      Filter.eventually_of_mem (hU_R_open.mem_nhds hu₀_UR) fun u hu ↦ (hΨR_props u hu).2.1 b
    have hfd1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
      (R.e (Sum.inr b))).hasFDerivAt.comp u₀ (hΨR_an u₀ hu₀_UR).differentiableAt.hasFDerivAt)
    have hfd2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b).hasFDerivAt
      (x := u₀) |>.congr_of_eventuallyEq hcoord_eq
    have heq := congrArg (fun f : (Fin d → ℝ) →L[ℝ] ℝ ↦ f v) (hfd1.unique hfd2)
    have hwb : w (R.e (Sum.inr b)) = 0 := congrFun hw0 (R.e (Sum.inr b))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply,
      w, hwb] using heq.symm
  have hd_le : d ≤ n := by
    let L := (xLin.comp (fderiv ℝ Ψ_R u₀)).toLinearMap
    have hfr := LinearMap.finrank_le_finrank_of_injective (f := L) hL_inj
    simpa only [Module.finrank_fin_fun] using hfr
  have hdn : d = n := le_antisymm hd_le hd
  subst hdn
  refine ⟨rfl, ?_⟩
  -- `Φ : ℝ^n → ℝ^n` is analytic with bijective derivative at `u₀`, hence open onto a nhd
  let L := (xLin.comp (fderiv ℝ Ψ_R u₀)).toLinearMap
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective (f := L)).mp hL_inj⟩
  let L_equiv : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofBijective _ hL_bij).toContinuousLinearEquiv
  obtain ⟨p, hp⟩ := hΦ_an
  have hstrict_p := hp.hasStrictFDerivAt
  have hstrict : HasStrictFDerivAt Φ (L_equiv : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) u₀ := by
    have heq : (continuousMultilinearCurryFin1 ℝ (Fin d → ℝ) (Fin d → ℝ) (p 1)) =
        (L_equiv : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := by
      have h1 := hstrict_p.hasFDerivAt.unique hΦ_fderiv
      rw [h1]; ext v i; rfl
    rwa [heq] at hstrict_p
  -- Analytic graph chart for `{h = 0}` at `z₀`
  let eStd : Fin m ⊕ Fin d ≃ Fin (d + m) :=
    (Equiv.sumComm (Fin m) (Fin d)).trans finSumFinEquiv
  have hdet_std : evalPowerPolyVec exps (jacDetPoly exps eStd h) z₀ ≠ 0 := by
    have hEq : jacDetPoly exps eStd h = yJacDetPoly exps h := by
      rw [jacDetPoly_def, yJacDetPoly_def, yJacMinorPoly_def]
      congr 1
    rwa [hEq]
  obtain ⟨Ψ_h, U_h, W_h, hU_h_open, hW_h_open, _, hz₀_Wh, _, _, _, _, hW_h_inv⟩ :=
    exists_analytic_chart_of_jacDet_ne_zero exps eStd h
      (powerBox_subset_posYDomain d m hz₀.1) (hR_h z₀ hz₀) hdet_std
  let U₂ : Set (Fin d → ℝ) := U₁ ∩ Ψ_R ⁻¹' W_h
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (hU₁_open.mem_nhds hu.1)
      ((hΨR_an u hu.1.1).differentiableAt.continuousAt.preimage_mem_nhds (hW_h_open.mem_nhds hu.2))
  have hu₀_U₂ : u₀ ∈ U₂ := ⟨hu₀_U₁, by change Ψ_R u₀ ∈ W_h; exact hΨR_u₀.symm ▸ hz₀_Wh⟩
  have himg_nhd : Φ '' U₂ ∈ 𝓝 (xCoord z₀) := by
    have h1 := hstrict.map_nhds_eq_of_equiv
    have hΦu₀ : Φ u₀ = xCoord z₀ := by change xCoord (Ψ_R u₀) = xCoord z₀; rw [hΨR_u₀]
    rw [← hΦu₀, ← h1]
    exact Filter.image_mem_map (hU₂_open.mem_nhds hu₀_U₂)
  obtain ⟨V_x, hVx_sub, hVx_open, hx₀_Vx⟩ := mem_nhds_iff.mp himg_nhd
  let W_fin : Set (Fin (d + m) → ℝ) := W_h ∩ xLin ⁻¹' V_x
  refine ⟨W_fin, hW_h_open.inter (hVx_open.preimage xLin.continuous), ⟨hz₀_Wh, hx₀_Vx⟩, ?_⟩
  intro z hzW hzh
  obtain ⟨u, huU₂, hu_x⟩ := hVx_sub hzW.2
  have hz_eq := (hW_h_inv z hzW.1 hzh).2
  have hΨRu_eq := (hW_h_inv (Ψ_R u) huU₂.2 (hR_h (Ψ_R u) (hΨR_in_R u huU₂.1))).2
  have hcoord : (fun b : Fin d ↦ z (eStd (Sum.inr b))) =
      (fun b : Fin d ↦ Ψ_R u (eStd (Sum.inr b))) := by
    ext b
    have hb := congrFun hu_x b
    simpa only [Φ, xCoord_def, xLin, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      eStd, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
      using hb.symm
  have hz_eq_ΨR : z = Ψ_R u := by rw [← hz_eq, hcoord, hΨRu_eq]
  rw [hz_eq_ΨR]
  exact hΨR_in_R u huU₂.1

/-- `m = 0` frontier cover for any `SmoothPowerPiece P` in `powerBox n 0`. -/
lemma exists_goodCover_frontier_m_zero {n s d : ℕ} (exps : Fin s → ℝ)
    (P : SmoothPowerPiece (n := n) (m := 0) exps d) :
    ∃ W : Set (Fin n → ℝ),
      frontier (xCoord '' P.toSet) ∩ openUnitCube n ⊆ W ∧ IsGoodCover exps W := by
  classical
  by_cases hPne : P.toSet.Nonempty
  · by_cases hc0 : P.c = 0
    · -- `P.toSet` is open in `powerBox n 0`, so every boundary point inside `powerBox n 0`
      -- kills some `g ∈ P.ineqs`.
      have hP_open : IsOpen P.toSet := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        obtain ⟨W, hW_open, hzW, hW⟩ := P.hopen z hz
        refine Filter.mem_of_superset (hW_open.mem_nhds hzW) fun w hw ↦ hW w hw fun r ↦ ?_
        have hr := r.isLt; omega
      have hcover_g : ∀ g : MvPolynomial (PowerVar n 0 s) ℝ, g ∈ P.ineqs →
          ∃ W : Set (Fin n → ℝ),
            {x : Fin n → ℝ | x ∈ openUnitCube n ∧
              x ∈ frontier (xCoord '' P.toSet) ∧
              evalPowerPolyVec exps g (Fin.append x Fin.elim0) = 0} ⊆ W ∧
            IsGoodCover exps W := by
        intro g hg
        obtain ⟨M, d_R, R, hR_eq⟩ := exists_smoothDecomp_powerBox (n := n) (m := 0) exps {g} ∅
        refine ⟨⋃ k : Fin M, if d_R k < n then xCoord '' (R k).toSet else ∅, ?_, ?_⟩
        · rintro x ⟨hxCube, hxFr, hg0⟩
          let z₀ : Fin (n + 0) → ℝ := Fin.append x Fin.elim0
          have hz₀_box : z₀ ∈ powerBox n 0 :=
            ⟨fun i ↦ by simpa only [z₀, Fin.append_left] using hxCube i, fun j ↦ Fin.elim0 j⟩
          have hz₀_mem : z₀ ∈ {z : Fin (n + 0) → ℝ | z ∈ powerBox n 0 ∧
              (∀ f ∈ ({g} : Finset _), evalPowerPolyVec exps f z = 0) ∧
              (∀ q ∈ (∅ : Finset _), 0 < evalPowerPolyVec exps q z)} :=
            ⟨hz₀_box, fun f hf ↦ by rw [Finset.mem_singleton.mp hf]; exact hg0,
              fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩
          rw [hR_eq] at hz₀_mem
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz₀_mem
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          have hd_lt : d_R k < n := by
            by_contra hge
            push Not at hge
            have hck : (R k).c = 0 := by have := (R k).card_eq; omega
            obtain ⟨W, hW_open, hz₀W, hW⟩ := (R k).hopen z₀ hk
            have hz₀_cl : z₀ ∈ closure P.toSet := by
              have hcl := hxFr.1
              have hcont : Continuous (fun x : Fin n → ℝ ↦ Fin.append x (Fin.elim0 : Fin 0 → ℝ)) :=
                continuous_pi fun r ↦ Fin.addCases (fun i ↦ by simpa using continuous_apply i)
                  (fun j ↦ Fin.elim0 j) r
              have hmem := mem_closure_image hcont.continuousAt hcl
              refine closure_mono ?_ hmem
              rintro _ ⟨_, ⟨z, hzP, rfl⟩, rfl⟩
              convert hzP using 1
              ext r; exact Fin.addCases (fun i ↦ by simp [xCoord_def]) (fun j ↦ Fin.elim0 j) r
            obtain ⟨z₁, hz₁W, hz₁P⟩ := _root_.mem_closure_iff.mp hz₀_cl W hW_open hz₀W
            have hz₁R : z₁ ∈ (R k).toSet := hW z₁ hz₁W fun r ↦ by
              have hr := r.isLt; omega
            have hz₁Z : z₁ ∈ ⋃ k' : Fin M, (R k').toSet := Set.mem_iUnion.mpr ⟨k, hz₁R⟩
            rw [← hR_eq] at hz₁Z
            have h0 := hz₁Z.2.1 g (Finset.mem_singleton.mpr rfl)
            have hpos := hz₁P.2.2.2.2 g hg
            linarith
          simp only [hd_lt, ↓reduceIte]
          exact ⟨z₀, hk, by ext i; simp [z₀, xCoord_def]⟩
        · refine isGoodCover_iUnion_fintype fun k ↦ ?_
          split_ifs with hd_lt
          · exact isGoodCover_xCoord_piece_of_dim_lt exps (R k) hd_lt
          · exact isGoodCover_empty exps
      obtain ⟨W, hW_sub, hW_good⟩ := exists_goodCover_iUnion_fintype
        (ι := {g : MvPolynomial (PowerVar n 0 s) ℝ // g ∈ P.ineqs}) (exps := exps)
        (fun g ↦ hcover_g g.val g.property)
      refine ⟨W, fun x ⟨hxFr, hxCube⟩ ↦ hW_sub ?_, hW_good⟩
      let z₀ : Fin (n + 0) → ℝ := Fin.append x Fin.elim0
      have hz₀_box : z₀ ∈ powerBox n 0 :=
        ⟨fun i ↦ by simpa only [z₀, Fin.append_left] using hxCube i, fun j ↦ Fin.elim0 j⟩
      have hz₀_cl : z₀ ∈ closure P.toSet := by
        have hcont : Continuous (fun x : Fin n → ℝ ↦ Fin.append x (Fin.elim0 : Fin 0 → ℝ)) :=
          continuous_pi fun r ↦ Fin.addCases (fun i ↦ by simpa using continuous_apply i)
            (fun j ↦ Fin.elim0 j) r
        have hmem := mem_closure_image hcont.continuousAt hxFr.1
        refine closure_mono ?_ hmem
        rintro _ ⟨_, ⟨z, hzP, rfl⟩, rfl⟩
        convert hzP using 1
        ext r; exact Fin.addCases (fun i ↦ by simp [xCoord_def]) (fun j ↦ Fin.elim0 j) r
      have hz₀_notP : z₀ ∉ P.toSet := by
        intro hz₀P
        apply hxFr.2
        have hopen_img : IsOpen (xCoord '' P.toSet) := by
          have hEq : xCoord '' P.toSet =
              (fun x : Fin n → ℝ ↦ Fin.append x Fin.elim0) ⁻¹' P.toSet := by
            ext y
            simp only [Set.mem_image, Set.mem_preimage]
            constructor
            · rintro ⟨z, hzP, rfl⟩
              have hzeq : Fin.append (xCoord z) Fin.elim0 = z := by
                ext k; exact Fin.addCases (fun i ↦ by simp [xCoord_def]) (fun j ↦ Fin.elim0 j) k
              rwa [hzeq]
            · intro hy
              exact ⟨Fin.append y Fin.elim0, hy, by ext i; simp [xCoord_def]⟩
          rw [hEq]
          exact hP_open.preimage (continuous_pi fun r ↦
            Fin.addCases (fun i ↦ by simpa using continuous_apply i) (fun j ↦ Fin.elim0 j) r)
        rw [hopen_img.interior_eq]
        exact ⟨z₀, hz₀P, by ext i; simp [z₀, xCoord_def]⟩
      have hex_g : ∃ g ∈ P.ineqs, evalPowerPolyVec exps g z₀ = 0 := by
        by_contra hall
        push Not at hall
        have hge : ∀ g ∈ P.ineqs, 0 ≤ evalPowerPolyVec exps g z₀ := fun g hg ↦
          isClosed_Ici.closure_subset_iff.mpr
            (by rintro _ ⟨z, hz, rfl⟩; exact (hz.2.2.2.2 g hg).le)
            (mem_closure_image ((continuousOn_evalPowerPolyVec exps g).continuousAt
              ((isOpen_posYDomain n 0).mem_nhds (powerBox_subset_posYDomain n 0 hz₀_box))) hz₀_cl)
        have hpos : ∀ g ∈ P.ineqs, 0 < evalPowerPolyVec exps g z₀ := fun g hg ↦
          lt_of_le_of_ne (hge g hg) (Ne.symm (hall g hg))
        have hEx0 : ∀ f ∈ P.extraEqs, evalPowerPolyVec exps f z₀ = 0 := fun f hf ↦ by
          have hcl0 : evalPowerPolyVec exps f z₀ ∈ closure ({0} : Set ℝ) :=
            closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact Set.mem_singleton_iff.mpr (hz.2.2.1 f hf))
              (mem_closure_image ((continuousOn_evalPowerPolyVec exps f).continuousAt
                ((isOpen_posYDomain n 0).mem_nhds (powerBox_subset_posYDomain n 0 hz₀_box))) hz₀_cl)
          rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl0
        have hdet : evalPowerPolyVec exps (jacDetPoly exps P.e P.H) z₀ ≠ 0 := by
          rw [jacDetPoly_def, evalPowerPolyVec_det]
          have h0 : Matrix.det (Matrix.of fun r k : Fin P.c ↦
              evalPowerPolyVec exps (jacMatrixPoly exps P.e P.H r k) z₀) = 1 := by
            have _ : IsEmpty (Fin P.c) := ⟨fun r ↦ by have hr := r.isLt; omega⟩
            exact Matrix.det_isEmpty
          rw [h0]; exact one_ne_zero
        exact hz₀_notP ⟨hz₀_box, fun r ↦ by have hr := r.isLt; omega,
          hEx0, hdet, hpos⟩
      obtain ⟨g, hg, hg0⟩ := hex_g
      exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hxCube, hxFr, hg0⟩
    · -- `P.c > 0`, so `P.toSet ⊆ Z := {∀ r, P.H r = 0}`, and no `n`-dim piece meets `closure`
      let eqsH : Finset (MvPolynomial (PowerVar n 0 s) ℝ) := Finset.univ.image P.H
      obtain ⟨M, d_R, R, hR_eq⟩ := exists_smoothDecomp_powerBox (n := n) (m := 0) exps eqsH ∅
      refine ⟨⋃ k : Fin M, if d_R k < n then xCoord '' (R k).toSet else ∅, ?_, ?_⟩
      · rintro x ⟨hxFr, hxCube⟩
        let z₀ : Fin (n + 0) → ℝ := Fin.append x Fin.elim0
        have hz₀_box : z₀ ∈ powerBox n 0 :=
          ⟨fun i ↦ by simpa only [z₀, Fin.append_left] using hxCube i, fun j ↦ Fin.elim0 j⟩
        have hz₀_cl : z₀ ∈ closure P.toSet := by
          have hcont : Continuous (fun x : Fin n → ℝ ↦ Fin.append x (Fin.elim0 : Fin 0 → ℝ)) :=
            continuous_pi fun r ↦ Fin.addCases (fun i ↦ by simpa using continuous_apply i)
              (fun j ↦ Fin.elim0 j) r
          have hmem := mem_closure_image hcont.continuousAt hxFr.1
          refine closure_mono ?_ hmem
          rintro _ ⟨_, ⟨z, hzP, rfl⟩, rfl⟩
          convert hzP using 1
          ext r; exact Fin.addCases (fun i ↦ by simp [xCoord_def]) (fun j ↦ Fin.elim0 j) r
        have hz₀_H : ∀ r : Fin P.c, evalPowerPolyVec exps (P.H r) z₀ = 0 := fun r ↦ by
          have hcl0 : evalPowerPolyVec exps (P.H r) z₀ ∈ closure ({0} : Set ℝ) :=
            closure_mono
              (by rintro _ ⟨z, hz, rfl⟩; exact Set.mem_singleton_iff.mpr (P.H_zero z hz r))
              (mem_closure_image ((continuousOn_evalPowerPolyVec exps (P.H r)).continuousAt
                ((isOpen_posYDomain n 0).mem_nhds (powerBox_subset_posYDomain n 0 hz₀_box))) hz₀_cl)
          rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl0
        have hz₀_mem : z₀ ∈ {z : Fin (n + 0) → ℝ | z ∈ powerBox n 0 ∧
            (∀ f ∈ eqsH, evalPowerPolyVec exps f z = 0) ∧
            (∀ q ∈ (∅ : Finset _), 0 < evalPowerPolyVec exps q z)} := by
          refine ⟨hz₀_box, fun f hf ↦ ?_, fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hf
          exact hz₀_H r
        rw [hR_eq] at hz₀_mem
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz₀_mem
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hd_lt : d_R k < n := by
          by_contra hge
          push Not at hge
          have hck : (R k).c = 0 := by have := (R k).card_eq; omega
          obtain ⟨W, hW_open, hz₀W, hW⟩ := (R k).hopen z₀ hk
          obtain ⟨z₁, hz₁W, hz₁P⟩ := _root_.mem_closure_iff.mp hz₀_cl W hW_open hz₀W
          have hW_H : ∀ z ∈ W, ∀ r : Fin P.c, evalPowerPolyVec exps (P.H r) z = 0 := by
            intro z hzW r
            have hzR : z ∈ (R k).toSet := hW z hzW fun a ↦ by have ha := a.isLt; omega
            have hzZ : z ∈ ⋃ k' : Fin M, (R k').toSet := Set.mem_iUnion.mpr ⟨k, hzR⟩
            rw [← hR_eq] at hzZ
            exact hzZ.2.1 (P.H r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
          have hdet_ne := P.det_ne_zero z₁ hz₁P
          have hfd0 : ∀ r : Fin P.c, ∀ col : Fin (n + 0),
              evalPowerPolyVec exps (pderivPower exps col (P.H r)) z₁ = 0 := by
            intro r col
            have hev : evalPowerPolyVec exps (P.H r) =ᶠ[𝓝 z₁] 0 :=
              Filter.eventually_of_mem (hW_open.mem_nhds hz₁W) fun z hz ↦ hW_H z hz r
            have hfd1 := hasFDerivAt_evalPowerPolyVec exps (P.H r)
              (powerBox_subset_posYDomain n 0 hz₁P.1)
            have hfd2 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z₁).congr_of_eventuallyEq hev
            have h0 := congrArg (fun f : (Fin (n + 0) → ℝ) →L[ℝ] ℝ ↦ f (Pi.single col 1))
              (hfd1.unique hfd2)
            simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
              zero_apply] at h0
            rw [Finset.sum_eq_single col] at h0
            · simpa only [Pi.single_eq_same, mul_one] using h0
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          apply hdet_ne
          rw [jacDetPoly_def, evalPowerPolyVec_det]
          have hzero_mat : (Matrix.of fun r j : Fin P.c ↦
              evalPowerPolyVec exps (jacMatrixPoly exps P.e P.H r j) z₁) = 0 := by
            ext r j; simp [jacMatrixPoly_def, hfd0]
          have _ : Nonempty (Fin P.c) := ⟨⟨0, Nat.pos_of_ne_zero hc0⟩⟩
          rw [hzero_mat, Matrix.det_zero]
        simp only [hd_lt, ↓reduceIte]
        exact ⟨z₀, hk, by ext i; simp [z₀, xCoord_def]⟩
      · refine isGoodCover_iUnion_fintype fun k ↦ ?_
        split_ifs with hd_lt
        · exact isGoodCover_xCoord_piece_of_dim_lt exps (R k) hd_lt
        · exact isGoodCover_empty exps
  · refine ⟨∅, ?_, isGoodCover_empty exps⟩
    have hempty : P.toSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hPne
    simp [hempty]


end Real
