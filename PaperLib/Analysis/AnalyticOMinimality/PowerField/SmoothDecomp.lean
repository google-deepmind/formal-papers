module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PowerJet

/-!
# Smooth Stratification of Basic Power Sets

This module develops the Gabrielov–Miller smooth stratification of any `basicPowerSet` in
`(-1, 1)^n × (1/2, 2)^m` into finitely many smooth `PowerVar` pieces:

- `Real.SmoothPowerPiece`: a `d`-dimensional smooth `PowerVar` manifold piece inside
  `powerBox n m`, open in `{H = 0}`, whose point set is itself a `basicPowerSet`.
- `Real.exists_smoothDecomp_piece`: cutting a `d`-dimensional smooth piece `P` by finitely many
  polynomial equations decomposes `P ∩ {eqs = 0}` into a single `d`-dimensional smooth piece with
  the same `(c, e, H)` plus finitely many smooth pieces of strictly smaller dimension `< d`.
- `Real.exists_smoothDecomp_basicPowerSet`: every `basicPowerSet` in `(-1, 1)^n × (1/2, 2)^m` is
  a finite union of `SmoothPowerPiece`s.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### 1. Coordinate Conversions and `SmoothPowerPiece` -/

/-- Projection of `z : Fin (n + m) → ℝ` onto the `x`-coordinates `Fin n → ℝ`. -/
def xCoord {n m : ℕ} (z : Fin (n + m) → ℝ) : Fin n → ℝ :=
  fun i ↦ z (Fin.castAdd m i)

lemma xCoord_def {n m : ℕ} (z : Fin (n + m) → ℝ) :
    xCoord z = fun i ↦ z (Fin.castAdd m i) := rfl

/-- Projection of `z : Fin (n + m) → ℝ` onto the `y`-coordinates `Fin m → ℝ`. -/
def yCoord {n m : ℕ} (z : Fin (n + m) → ℝ) : Fin m → ℝ :=
  fun j ↦ z (Fin.natAdd n j)

lemma yCoord_def {n m : ℕ} (z : Fin (n + m) → ℝ) :
    yCoord z = fun j ↦ z (Fin.natAdd n j) := rfl

/-- Conversion from `Fin (n + m) → ℝ` to `(Fin n → ℝ) × (Fin m → ℝ)`. -/
def vecToPair {n m : ℕ} (z : Fin (n + m) → ℝ) : (Fin n → ℝ) × (Fin m → ℝ) :=
  (xCoord z, yCoord z)

lemma vecToPair_def {n m : ℕ} (z : Fin (n + m) → ℝ) :
    vecToPair z = (xCoord z, yCoord z) := rfl

/-- Conversion from `(Fin n → ℝ) × (Fin m → ℝ)` to `Fin (n + m) → ℝ`. -/
def pairToVec {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) : Fin (n + m) → ℝ :=
  Fin.append p.1 p.2

lemma pairToVec_def {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    pairToVec p = Fin.append p.1 p.2 := rfl

@[simp] lemma xCoord_pairToVec {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    xCoord (pairToVec p) = p.1 := by
  ext i; simp [xCoord_def, pairToVec_def]

@[simp] lemma yCoord_pairToVec {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    yCoord (pairToVec p) = p.2 := by
  ext j; simp [yCoord_def, pairToVec_def]

@[simp] lemma vecToPair_pairToVec {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    vecToPair (pairToVec p) = p :=
  Prod.ext (xCoord_pairToVec p) (yCoord_pairToVec p)

@[simp] lemma pairToVec_vecToPair {n m : ℕ} (z : Fin (n + m) → ℝ) :
    pairToVec (vecToPair z) = z := by
  ext r
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · simp [pairToVec_def, vecToPair_def, xCoord_def]
  · simp [pairToVec_def, vecToPair_def, yCoord_def]

@[simp] lemma evalPowerPolyVec_pairToVec {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    evalPowerPolyVec exps P (pairToVec p) = evalPowerPoly exps P p.1 p.2 := by
  simp [evalPowerPolyVec_def, pairToVec_def]

lemma pairToVec_mem_powerBox_iff {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    pairToVec p ∈ powerBox n m ↔ p.1 ∈ openUnitCube n ∧ p.2 ∈ openHalfTwoCube m := by
  simp only [powerBox_def, openUnitCube_def, openHalfTwoCube_def, pairToVec_def, mem_ofPred_eq,
    Fin.append_left, Fin.append_right]

lemma prod_fst_image_vecToPair {n m : ℕ} (S : Set (Fin (n + m) → ℝ)) :
    Prod.fst '' (vecToPair '' S) = xCoord '' S := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨vecToPair z, ⟨z, hz, rfl⟩, rfl⟩

/-- The underlying point set in `(-1, 1)^n × (1/2, 2)^m` of a smooth `PowerVar` piece. -/
def smoothPieceSet {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (extraEqs ineqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    Set (Fin (n + m) → ℝ) :=
  {z | z ∈ powerBox n m ∧
    (∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0) ∧
    (∀ f ∈ extraEqs, evalPowerPolyVec exps f z = 0) ∧
    evalPowerPolyVec exps (jacDetPoly exps e H) z ≠ 0 ∧
    (∀ g ∈ ineqs, 0 < evalPowerPolyVec exps g z)}

lemma smoothPieceSet_def {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (extraEqs ineqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    smoothPieceSet exps e H extraEqs ineqs =
      {z | z ∈ powerBox n m ∧
        (∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0) ∧
        (∀ f ∈ extraEqs, evalPowerPolyVec exps f z = 0) ∧
        evalPowerPolyVec exps (jacDetPoly exps e H) z ≠ 0 ∧
        (∀ g ∈ ineqs, 0 < evalPowerPolyVec exps g z)} := rfl

/-- A `d`-dimensional smooth `PowerVar` manifold piece inside `powerBox n m`, relatively open in
`{H = 0}`. -/
structure SmoothPowerPiece {n m s : ℕ} (exps : Fin s → ℝ) (d : ℕ) where
  /-- Codimension of the manifold piece. -/
  c : ℕ
  /-- Coordinate split into `c` dependent coordinates and `d` free coordinates. -/
  e : Fin c ⊕ Fin d ≃ Fin (n + m)
  /-- Defining equations whose dependent Jacobian determinant is nonvanishing on the piece. -/
  H : Fin c → MvPolynomial (PowerVar n m s) ℝ
  /-- Extra equations satisfied identically on the piece. -/
  extraEqs : List (MvPolynomial (PowerVar n m s) ℝ)
  /-- Strict positivity inequalities cutting out the piece. -/
  ineqs : List (MvPolynomial (PowerVar n m s) ℝ)
  /-- Relative openness of the piece inside the zero locus of `H`. -/
  hopen : ∀ z₀ ∈ smoothPieceSet exps e H extraEqs ineqs,
    ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
      ∀ z ∈ W, (∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0) →
        z ∈ smoothPieceSet exps e H extraEqs ineqs

/-- Point set of a `SmoothPowerPiece` in `Fin (n + m) → ℝ`. -/
def SmoothPowerPiece.toSet {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) : Set (Fin (n + m) → ℝ) :=
  smoothPieceSet exps P.e P.H P.extraEqs P.ineqs

lemma SmoothPowerPiece.toSet_def {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    P.toSet = smoothPieceSet exps P.e P.H P.extraEqs P.ineqs := rfl

lemma SmoothPowerPiece.card_eq {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    P.c + d = n + m := by
  have h := Fintype.card_congr P.e
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

lemma SmoothPowerPiece.subset_powerBox {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    P.toSet ⊆ powerBox n m := fun _ hz ↦ hz.1

lemma SmoothPowerPiece.subset_closedPowerBox {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    P.toSet ⊆ closedPowerBox n m :=
  P.subset_powerBox.trans (powerBox_subset_closedPowerBox n m)

lemma SmoothPowerPiece.subset_posYDomain {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    P.toSet ⊆ posYDomain n m :=
  P.subset_closedPowerBox.trans (closedPowerBox_subset_posYDomain n m)

lemma SmoothPowerPiece.H_zero {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    ∀ z ∈ P.toSet, ∀ r : Fin P.c, evalPowerPolyVec exps (P.H r) z = 0 :=
  fun _ hz ↦ hz.2.1

lemma SmoothPowerPiece.det_ne_zero {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    ∀ z ∈ P.toSet, evalPowerPolyVec exps (jacDetPoly exps P.e P.H) z ≠ 0 :=
  fun _ hz ↦ hz.2.2.2.1

lemma SmoothPowerPiece.isDefinable {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    analyticOMinimalStructure.IsDefinable P.toSet := by
  classical
  let D := analyticOMinimalStructure
  have hB : D.IsDefinable (powerBox n m) := isDefinable_powerBox_analytic n m
  have hB_cl : powerBox n m ⊆ closedPowerBox n m := powerBox_subset_closedPowerBox n m
  have hEq0 : ∀ f : MvPolynomial (PowerVar n m s) ℝ,
      D.IsDefinable {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧ evalPowerPolyVec exps f z = 0} := by
    intro f
    have hf : D.IsDefinableFun (powerBox n m) (evalPowerPolyVec exps f) :=
      (isDefinableFun_evalPowerPolyVec_analytic exps f).mono hB hB_cl
    let f₀ : (Fin (n + m) → ℝ) → ℝ := fun z ↦
      if z ∈ powerBox n m then evalPowerPolyVec exps f z else 0
    have hf₀ : D.IsDefinableFun Set.univ f₀ := isDefFun_extend_zero_of_definable hf
    refine (hB.inter (OMinimalStructure.isDef_fun_eq hf₀
      (OMinimalStructure.isDef_fun_const D (n + m) 0))).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun hz ↦ ?_
    simp [f₀, hz]
  have hGt0 : ∀ g : MvPolynomial (PowerVar n m s) ℝ,
      D.IsDefinable {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧ 0 < evalPowerPolyVec exps g z} := by
    intro g
    have hg : D.IsDefinableFun (powerBox n m) (evalPowerPolyVec exps g) :=
      (isDefinableFun_evalPowerPolyVec_analytic exps g).mono hB hB_cl
    let g₀ : (Fin (n + m) → ℝ) → ℝ := fun z ↦
      if z ∈ powerBox n m then evalPowerPolyVec exps g z else 0
    have hg₀ : D.IsDefinableFun Set.univ g₀ := isDefFun_extend_zero_of_definable hg
    refine (hB.inter (OMinimalStructure.isDef_fun_lt
      (OMinimalStructure.isDef_fun_const D (n + m) 0) hg₀)).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun hz ↦ ?_
    simp [g₀, hz]
  have hH_def : D.IsDefinable {z | z ∈ powerBox n m ∧
      ∀ r : Fin P.c, evalPowerPolyVec exps (P.H r) z = 0} := by
    refine (hB.inter (OMinimalStructure.isDef_iInter_fin fun r : Fin P.c ↦ hEq0 (P.H r))).of_eq
      (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hz, hall⟩ ↦ ⟨hz, fun r ↦ (hall r).2⟩,
      fun ⟨hz, hall⟩ ↦ ⟨hz, fun r ↦ ⟨hz, hall r⟩⟩⟩
  have hEx_def : D.IsDefinable {z | z ∈ powerBox n m ∧
      ∀ f ∈ P.extraEqs, evalPowerPolyVec exps f z = 0} := by
    refine (hB.inter (OMinimalStructure.isDef_iInter_fin fun i : Fin P.extraEqs.length ↦
      hEq0 (P.extraEqs.get i))).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hall⟩
      refine ⟨hz, fun f hf ↦ ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
      exact (hall i).2
    · rintro ⟨hz, hall⟩
      exact ⟨hz, fun i ↦ ⟨hz, hall _ (List.get_mem _ i)⟩⟩
  have hIn_def : D.IsDefinable {z | z ∈ powerBox n m ∧
      ∀ g ∈ P.ineqs, 0 < evalPowerPolyVec exps g z} := by
    refine (hB.inter (OMinimalStructure.isDef_iInter_fin fun i : Fin P.ineqs.length ↦
      hGt0 (P.ineqs.get i))).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hall⟩
      refine ⟨hz, fun g hg ↦ ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
      exact (hall i).2
    · rintro ⟨hz, hall⟩
      exact ⟨hz, fun i ↦ ⟨hz, hall _ (List.get_mem _ i)⟩⟩
  have hDet_def : D.IsDefinable {z | z ∈ powerBox n m ∧
      evalPowerPolyVec exps (jacDetPoly exps P.e P.H) z ≠ 0} := by
    refine (hB.inter (hEq0 (jacDetPoly exps P.e P.H)).compl).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    tauto
  refine (((hH_def.inter hEx_def).inter hDet_def).inter hIn_def).of_eq (Set.ext fun z ↦ ?_)
  simp only [SmoothPowerPiece.toSet_def, smoothPieceSet_def, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- Every `SmoothPowerPiece` corresponds via `vecToPair` to a `basicPowerSet`. -/
lemma SmoothPowerPiece.exists_basicPowerSet_eq_vecToPair_image {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    ∃ eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ),
      vecToPair '' P.toSet = basicPowerSet exps eqs ineqs := by
  classical
  refine ⟨Finset.univ.image P.H ∪ P.extraEqs.toFinset,
    insert ((jacDetPoly exps P.e P.H) ^ 2) P.ineqs.toFinset, ?_⟩
  ext p
  simp only [mem_image, basicPowerSet_def, SmoothPowerPiece.toSet_def, smoothPieceSet_def,
    mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, List.mem_toFinset]
  constructor
  · rintro ⟨z, ⟨hzBox, hH, hEx, hDet, hIn⟩, rfl⟩
    have hbox := (pairToVec_mem_powerBox_iff (vecToPair z)).mp (by rwa [pairToVec_vecToPair])
    refine ⟨hbox.1, hbox.2, ?_, ?_⟩
    · rintro f (⟨r, rfl⟩ | hf)
      · rw [← evalPowerPolyVec_pairToVec, pairToVec_vecToPair]; exact hH r
      · rw [← evalPowerPolyVec_pairToVec, pairToVec_vecToPair]; exact hEx f hf
    · rintro g (rfl | hg)
      · rw [← evalPowerPolyVec_pairToVec, pairToVec_vecToPair, evalPowerPolyVec_pow]
        exact sq_pos_of_ne_zero hDet
      · rw [← evalPowerPolyVec_pairToVec, pairToVec_vecToPair]; exact hIn g hg
  · rintro ⟨hx, hy, hEqs, hIneqs⟩
    refine ⟨pairToVec p, ⟨(pairToVec_mem_powerBox_iff p).mpr ⟨hx, hy⟩, ?_, ?_, ?_, ?_⟩,
      vecToPair_pairToVec p⟩
    · intro r
      rw [evalPowerPolyVec_pairToVec]
      exact hEqs (P.H r) (Or.inl ⟨r, rfl⟩)
    · intro f hf
      rw [evalPowerPolyVec_pairToVec]
      exact hEqs f (Or.inr hf)
    · have hsq : 0 < evalPowerPoly exps ((jacDetPoly exps P.e P.H) ^ 2) p.1 p.2 :=
        hIneqs _ (Or.inl rfl)
      rw [← evalPowerPolyVec_pairToVec, evalPowerPolyVec_pow] at hsq
      intro h0
      rw [h0] at hsq
      norm_num at hsq
    · intro g hg
      rw [evalPowerPolyVec_pairToVec]
      exact hIneqs g (Or.inr hg)

/-! ### 2. Smooth Piece Operations: Base Open Box, Inequalities, Vanishing, and Hyperplane Cut -/

/-- Openness of the locus in `posYDomain n m` where finitely many `PowerVar` polynomials are
strictly positive. -/
lemma isOpen_inter_evalPowerPolyVec_pos {n m s : ℕ} (exps : Fin s → ℝ)
    (ineqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    IsOpen {z : Fin (n + m) → ℝ | z ∈ posYDomain n m ∧
      ∀ g ∈ ineqs, 0 < evalPowerPolyVec exps g z} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hz_pos, hgt⟩
  have hpos_nhd : posYDomain n m ∈ 𝓝 z := (isOpen_posYDomain n m).mem_nhds hz_pos
  have hgt_nhd : (⋂ g ∈ ineqs.toFinset, {w | 0 < evalPowerPolyVec exps g w}) ∈ 𝓝 z :=
    (Filter.biInter_finset_mem ineqs.toFinset).mpr fun g hg ↦
      (differentiableAt_evalPowerPolyVec exps g hz_pos).continuousAt.eventually
        (Ioi_mem_nhds (hgt g (List.mem_toFinset.mp hg)))
  refine Filter.mem_of_superset (Filter.inter_mem hpos_nhd hgt_nhd) fun w ⟨hw_pos, hw_gt⟩ ↦
    ⟨hw_pos, fun g hg ↦ ?_⟩
  have hmem := (mem_iInter₂.mp hw_gt) g (List.mem_toFinset.mpr hg)
  exact hmem

/-- Openness of the nonvanishing locus of a `PowerVar` polynomial inside `posYDomain n m`. -/
lemma isOpen_inter_evalPowerPolyVec_ne_zero {n m s : ℕ} (exps : Fin s → ℝ)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    IsOpen {z : Fin (n + m) → ℝ | z ∈ posYDomain n m ∧ evalPowerPolyVec exps f z ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hz_pos, hne⟩
  have hpos_nhd : posYDomain n m ∈ 𝓝 z := (isOpen_posYDomain n m).mem_nhds hz_pos
  have hne_nhd : {w | evalPowerPolyVec exps f w ≠ 0} ∈ 𝓝 z :=
    (differentiableAt_evalPowerPolyVec exps f hz_pos).continuousAt.eventually
      (isOpen_ne.mem_nhds hne)
  exact Filter.inter_mem hpos_nhd hne_nhd

/-- Base `(n + m)`-dimensional smooth piece `{z ∈ powerBox n m | ∀ g ∈ ineqs, 0 < g z}`. -/
noncomputable def SmoothPowerPiece.ofOpenPowerBox {n m s : ℕ} (exps : Fin s → ℝ)
    (ineqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    SmoothPowerPiece (n := n) (m := m) exps (n + m) where
  c := 0
  e := Equiv.emptySum (Fin 0) (Fin (n + m))
  H := Fin.elim0
  extraEqs := []
  ineqs := ineqs
  hopen := by
    intro z₀ hz₀
    let W : Set (Fin (n + m) → ℝ) :=
      powerBox n m ∩ {z | z ∈ posYDomain n m ∧ ∀ g ∈ ineqs, 0 < evalPowerPolyVec exps g z}
    refine ⟨W, (isOpen_powerBox n m).inter (isOpen_inter_evalPowerPolyVec_pos exps ineqs),
      ⟨hz₀.1, closedPowerBox_subset_posYDomain n m (powerBox_subset_closedPowerBox n m hz₀.1),
        hz₀.2.2.2.2⟩, fun z hz _ ↦ ?_⟩
    have hdet : evalPowerPolyVec exps
        (jacDetPoly exps (Equiv.emptySum (Fin 0) (Fin (n + m))) Fin.elim0) z = 1 := by
      simp [jacDetPoly_def]
    exact ⟨hz.1, fun r ↦ Fin.elim0 r, fun _ hf ↦ False.elim (List.not_mem_nil hf),
      by rw [hdet]; exact one_ne_zero, hz.2.2⟩

lemma SmoothPowerPiece.ofOpenPowerBox_toSet {n m s : ℕ} (exps : Fin s → ℝ)
    (ineqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    (SmoothPowerPiece.ofOpenPowerBox (n := n) (m := m) exps ineqs).toSet =
      {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧
        ∀ g ∈ ineqs, 0 < evalPowerPolyVec exps g z} := by
  ext z
  simp only [SmoothPowerPiece.toSet_def, SmoothPowerPiece.ofOpenPowerBox, smoothPieceSet_def,
    mem_ofPred_eq]
  constructor
  · rintro ⟨hbox, _, _, _, hgt⟩; exact ⟨hbox, hgt⟩
  · rintro ⟨hbox, hgt⟩
    have hdet : evalPowerPolyVec exps
        (jacDetPoly exps (Equiv.emptySum (Fin 0) (Fin (n + m))) Fin.elim0) z = 1 := by
      simp [jacDetPoly_def]
    exact ⟨hbox, fun r ↦ Fin.elim0 r, fun _ hf ↦ False.elim (List.not_mem_nil hf),
      by rw [hdet]; exact one_ne_zero, hgt⟩

/-- Adding finitely many strict polynomial inequalities to a `SmoothPowerPiece` preserves
`(c, e, H, extraEqs)` and relative openness in `{H = 0}`. -/
noncomputable def SmoothPowerPiece.addIneqs {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d)
    (extraIneqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    SmoothPowerPiece (n := n) (m := m) exps d where
  c := P.c
  e := P.e
  H := P.H
  extraEqs := P.extraEqs
  ineqs := P.ineqs ++ extraIneqs
  hopen := by
    intro z₀ hz₀
    have hz₀_P : z₀ ∈ P.toSet :=
      ⟨hz₀.1, hz₀.2.1, hz₀.2.2.1, hz₀.2.2.2.1,
        fun g hg ↦ hz₀.2.2.2.2 g (List.mem_append_left extraIneqs hg)⟩
    obtain ⟨W₁, hW₁_open, hz₀_W₁, hW₁⟩ := P.hopen z₀ hz₀_P
    let W₂ : Set (Fin (n + m) → ℝ) :=
      {z | z ∈ posYDomain n m ∧ ∀ g ∈ extraIneqs, 0 < evalPowerPolyVec exps g z}
    refine ⟨W₁ ∩ W₂, hW₁_open.inter (isOpen_inter_evalPowerPolyVec_pos exps extraIneqs),
      ⟨hz₀_W₁, P.subset_posYDomain hz₀_P,
        fun g hg ↦ hz₀.2.2.2.2 g (List.mem_append_right P.ineqs hg)⟩, fun z ⟨hzW₁, hzW₂⟩ hH ↦ ?_⟩
    have hzP : z ∈ P.toSet := hW₁ z hzW₁ hH
    refine ⟨hzP.1, hzP.2.1, hzP.2.2.1, hzP.2.2.2.1, fun g hg ↦ ?_⟩
    rcases List.mem_append.mp hg with hgP | hgE
    · exact hzP.2.2.2.2 g hgP
    · exact hzW₂.2 g hgE

lemma SmoothPowerPiece.addIneqs_toSet {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d)
    (extraIneqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    (P.addIneqs extraIneqs).toSet =
      P.toSet ∩ {z | ∀ g ∈ extraIneqs, 0 < evalPowerPolyVec exps g z} := by
  ext z
  simp only [SmoothPowerPiece.toSet_def, SmoothPowerPiece.addIneqs, smoothPieceSet_def,
    mem_inter_iff, mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨hbox, hH, hEx, hDet, hgt⟩
    exact ⟨⟨hbox, hH, hEx, hDet, fun g hg ↦ hgt g (Or.inl hg)⟩,
      fun g hg ↦ hgt g (Or.inr hg)⟩
  · rintro ⟨⟨hbox, hH, hEx, hDet, hgtP⟩, hgtE⟩
    exact ⟨hbox, hH, hEx, hDet, fun g hg ↦ hg.elim (hgtP g) (hgtE g)⟩

/-- List of all iterated tangent derivations of `F` of length `≤ K`. -/
noncomputable def allTangentDerivPolysUpTo {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) :
    ℕ → MvPolynomial (PowerVar n m s) ℝ → List (MvPolynomial (PowerVar n m s) ℝ)
  | 0, F => [F]
  | k + 1, F =>
    let prev := allTangentDerivPolysUpTo exps e H k F
    prev ++ prev.flatMap fun p ↦ (List.finRange d).map fun j : Fin d ↦
      tangentDerivPoly exps e H j p

lemma allTangentDerivPolysUpTo_zero {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (F : MvPolynomial (PowerVar n m s) ℝ) :
    allTangentDerivPolysUpTo exps e H 0 F = [F] := rfl

lemma allTangentDerivPolysUpTo_succ {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ)
    (F : MvPolynomial (PowerVar n m s) ℝ) :
    allTangentDerivPolysUpTo exps e H (k + 1) F =
      let prev := allTangentDerivPolysUpTo exps e H k F
      prev ++ prev.flatMap fun p ↦ (List.finRange d).map fun j : Fin d ↦
        tangentDerivPoly exps e H j p := rfl

lemma mem_allTangentDerivPolysUpTo_iff {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (K : ℕ)
    (F p : MvPolynomial (PowerVar n m s) ℝ) :
    p ∈ allTangentDerivPolysUpTo exps e H K F ↔
      ∃ α : List (Fin d), α.length ≤ K ∧ p = iterTangentDerivPoly exps e H α F := by
  induction K generalizing p with
  | zero =>
    rw [allTangentDerivPolysUpTo_zero, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], Nat.le_refl 0, rfl⟩
    · rintro ⟨α, hlen, rfl⟩
      cases α with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
    rw [allTangentDerivPolysUpTo_succ, List.mem_append, List.mem_flatMap]
    constructor
    · rintro (hp | ⟨q, hq, hp⟩)
      · obtain ⟨α, hlen, rfl⟩ := (ih p).mp hp
        exact ⟨α, Nat.le_succ_of_le hlen, rfl⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
        obtain ⟨α, hlen, rfl⟩ := (ih q).mp hq
        exact ⟨j :: α, Nat.succ_le_succ hlen, rfl⟩
    · rintro ⟨α, hlen, rfl⟩
      cases α with
      | nil =>
        exact Or.inl ((ih _).mpr ⟨[], Nat.zero_le k, rfl⟩)
      | cons j β =>
        have hβ : β.length ≤ k := by simp only [List.length_cons] at hlen; omega
        right
        refine ⟨iterTangentDerivPoly exps e H β F, (ih _).mpr ⟨β, hβ, rfl⟩,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

lemma vanishesToOrder_iff_forall_mem_allTangentDerivPolysUpTo {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) (K : ℕ)
    (F : MvPolynomial (PowerVar n m s) ℝ) :
    VanishesToOrder exps e H z K F ↔
      ∀ p ∈ allTangentDerivPolysUpTo exps e H K F, evalPowerPolyVec exps p z = 0 := by
  simp only [vanishesToOrder_def]
  constructor
  · intro h p hp
    obtain ⟨α, hlen, rfl⟩ := (mem_allTangentDerivPolysUpTo_iff exps e H K F p).mp hp
    exact h α hlen
  · intro h α hlen
    exact h _ ((mem_allTangentDerivPolysUpTo_iff exps e H K F _).mpr ⟨α, hlen, rfl⟩)

/-- Adding all tangent derivations of `F` up to order `K₀` to `P.extraEqs` yields a smooth piece
of the same dimension `d` with the exact same `(c, e, H, ineqs)`. -/
lemma smoothPieceSet_addVanishingEqs_hopen {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d)
    (F : MvPolynomial (PowerVar n m s) ℝ) (K₀ : ℕ)
    (hvan_open : ∀ z₀ ∈ P.toSet, VanishesToOrder exps P.e P.H z₀ K₀ F →
      ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
        ∀ z ∈ W ∩ P.toSet, ∀ α : List (Fin d),
          evalPowerPolyVec exps (iterTangentDerivPoly exps P.e P.H α F) z = 0) :
    ∀ z₀ ∈ smoothPieceSet exps P.e P.H
        (P.extraEqs ++ allTangentDerivPolysUpTo exps P.e P.H K₀ F) P.ineqs,
      ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
        ∀ z ∈ W, (∀ r : Fin P.c, evalPowerPolyVec exps (P.H r) z = 0) →
          z ∈ smoothPieceSet exps P.e P.H
            (P.extraEqs ++ allTangentDerivPolysUpTo exps P.e P.H K₀ F) P.ineqs := by
  intro z₀ hz₀
  have hz₀_P : z₀ ∈ P.toSet :=
    ⟨hz₀.1, hz₀.2.1, fun f hf ↦ hz₀.2.2.1 f (List.mem_append_left _ hf), hz₀.2.2.2.1,
      hz₀.2.2.2.2⟩
  have hz₀_van : VanishesToOrder exps P.e P.H z₀ K₀ F :=
    (vanishesToOrder_iff_forall_mem_allTangentDerivPolysUpTo exps P.e P.H z₀ K₀ F).mpr
      fun p hp ↦ hz₀.2.2.1 p (List.mem_append_right _ hp)
  obtain ⟨W₁, hW₁_open, hz₀_W₁, hW₁⟩ := P.hopen z₀ hz₀_P
  obtain ⟨W₂, hW₂_open, hz₀_W₂, hW₂⟩ := hvan_open z₀ hz₀_P hz₀_van
  refine ⟨W₁ ∩ W₂, hW₁_open.inter hW₂_open, ⟨hz₀_W₁, hz₀_W₂⟩, fun z ⟨hzW₁, hzW₂⟩ hH ↦ ?_⟩
  have hzP : z ∈ P.toSet := hW₁ z hzW₁ hH
  refine ⟨hzP.1, hzP.2.1, fun f hf ↦ ?_, hzP.2.2.2.1, hzP.2.2.2.2⟩
  rcases List.mem_append.mp hf with hfP | hfV
  · exact hzP.2.2.1 f hfP
  · obtain ⟨α, _, rfl⟩ := (mem_allTangentDerivPolysUpTo_iff exps P.e P.H K₀ F f).mp hfV
    exact hW₂ z ⟨hzW₂, hzP⟩ α

/-- Equivalence moving one free coordinate `j : Fin (d' + 1)` into the last dependent slot
`Fin.last c : Fin (c + 1)`. -/
noncomputable def moveFreeToDepEquiv {c d' : ℕ} (j : Fin (d' + 1)) :
    Fin (c + 1) ⊕ Fin d' ≃ Fin c ⊕ Fin (d' + 1) :=
  ((finSumFinEquiv (m := c) (n := 1)).symm.sumCongr (Equiv.refl (Fin d'))).trans <|
    (Equiv.sumAssoc (Fin c) (Fin 1) (Fin d')).trans <|
      (Equiv.refl (Fin c)).sumCongr <|
        ((Equiv.sumComm (Fin 1) (Fin d')).trans
          (finSumFinEquiv (m := d') (n := 1))).trans (Equiv.swap (Fin.last d') j)

lemma moveFreeToDepEquiv_def {c d' : ℕ} (j : Fin (d' + 1)) :
    moveFreeToDepEquiv (c := c) j =
      ((finSumFinEquiv (m := c) (n := 1)).symm.sumCongr (Equiv.refl (Fin d'))).trans
        ((Equiv.sumAssoc (Fin c) (Fin 1) (Fin d')).trans
          ((Equiv.refl (Fin c)).sumCongr
            (((Equiv.sumComm (Fin 1) (Fin d')).trans
              (finSumFinEquiv (m := d') (n := 1))).trans (Equiv.swap (Fin.last d') j)))) := rfl

lemma moveFreeToDepEquiv_inl_castSucc {c d' : ℕ} (j : Fin (d' + 1)) (a : Fin c) :
    moveFreeToDepEquiv j (Sum.inl a.castSucc) = Sum.inl a := by
  have hcast : a.castSucc = Fin.castAdd 1 a := rfl
  simp [moveFreeToDepEquiv_def, hcast]

lemma moveFreeToDepEquiv_inl_last {c d' : ℕ} (j : Fin (d' + 1)) :
    moveFreeToDepEquiv (c := c) j (Sum.inl (Fin.last c)) = Sum.inr j := by
  have hlast_c : Fin.last c = Fin.natAdd c (0 : Fin 1) := by ext; simp
  have hlast_d : Fin.natAdd d' (0 : Fin 1) = Fin.last d' := by ext; simp
  simp [moveFreeToDepEquiv_def, hlast_c, hlast_d]

/-- Extend the dependent-coordinate equivalence `e` by promoting free coordinate `j` to the last
dependent coordinate. -/
noncomputable def extendCoordEquiv {n m c d' : ℕ}
    (e : Fin c ⊕ Fin (d' + 1) ≃ Fin (n + m)) (j : Fin (d' + 1)) :
    Fin (c + 1) ⊕ Fin d' ≃ Fin (n + m) :=
  (moveFreeToDepEquiv j).trans e

lemma extendCoordEquiv_def {n m c d' : ℕ}
    (e : Fin c ⊕ Fin (d' + 1) ≃ Fin (n + m)) (j : Fin (d' + 1)) :
    extendCoordEquiv e j = (moveFreeToDepEquiv j).trans e := rfl

lemma extendCoordEquiv_inl {n m c d' : ℕ}
    (e : Fin c ⊕ Fin (d' + 1) ≃ Fin (n + m)) (j : Fin (d' + 1)) (k : Fin (c + 1)) :
    extendCoordEquiv e j (Sum.inl k) =
      Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k := by
  refine Fin.lastCases ?_ (fun a ↦ ?_) k
  · simp [extendCoordEquiv_def, moveFreeToDepEquiv_inl_last]
  · simp [extendCoordEquiv_def, moveFreeToDepEquiv_inl_castSucc]

/-- The Jacobian determinant of `(H, G)` with respect to `extendCoordEquiv e j` is identically
equal to `tangentDerivPoly exps e H j G`. -/
lemma jacDetPoly_extendCoordEquiv_eq_tangentDerivPoly {n m s c d' : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin (d' + 1) ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin (d' + 1))
    (G : MvPolynomial (PowerVar n m s) ℝ) :
    jacDetPoly exps (extendCoordEquiv e j) (Fin.lastCases G H) =
      tangentDerivPoly exps e H j G := by
  simp only [jacDetPoly_def, jacMatrixPoly_def, tangentDerivPoly_def]
  congr 1
  ext r k
  simp [extendCoordEquiv_inl]

/-- Cutting a `(d' + 1)`-dimensional smooth piece `P` by `G = 0` on the transverse locus
`D_j G ≠ 0` produces a `d'`-dimensional smooth piece. -/
noncomputable def SmoothPowerPiece.cutHyperplane {n m s d' : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps (d' + 1))
    (j : Fin (d' + 1)) (G : MvPolynomial (PowerVar n m s) ℝ) :
    SmoothPowerPiece (n := n) (m := m) exps d' where
  c := P.c + 1
  e := extendCoordEquiv P.e j
  H := Fin.lastCases G P.H
  extraEqs := P.extraEqs
  ineqs := (jacDetPoly exps P.e P.H) ^ 2 :: P.ineqs
  hopen := by
    intro z₀ hz₀
    have hdet₀ : evalPowerPolyVec exps (jacDetPoly exps P.e P.H) z₀ ≠ 0 := by
      have hsq : 0 < evalPowerPolyVec exps ((jacDetPoly exps P.e P.H) ^ 2) z₀ :=
        hz₀.2.2.2.2 _ List.mem_cons_self
      rw [evalPowerPolyVec_pow] at hsq
      intro h0; rw [h0] at hsq; norm_num at hsq
    have hz₀_P : z₀ ∈ P.toSet :=
      ⟨hz₀.1, fun r ↦ by simpa only [Fin.lastCases_castSucc] using hz₀.2.1 r.castSucc,
        hz₀.2.2.1, hdet₀, fun g hg ↦ hz₀.2.2.2.2 g (List.mem_cons_of_mem _ hg)⟩
    obtain ⟨W₁, hW₁_open, hz₀_W₁, hW₁⟩ := P.hopen z₀ hz₀_P
    let W₂ : Set (Fin (n + m) → ℝ) :=
      {z | z ∈ posYDomain n m ∧
        evalPowerPolyVec exps (tangentDerivPoly exps P.e P.H j G) z ≠ 0}
    have hz₀_W₂ : z₀ ∈ W₂ :=
      ⟨P.subset_posYDomain hz₀_P, by
        rw [← jacDetPoly_extendCoordEquiv_eq_tangentDerivPoly]
        exact hz₀.2.2.2.1⟩
    refine ⟨W₁ ∩ W₂, hW₁_open.inter (isOpen_inter_evalPowerPolyVec_ne_zero exps _),
      ⟨hz₀_W₁, hz₀_W₂⟩, fun z ⟨hzW₁, hzW₂⟩ hH ↦ ?_⟩
    have hzP : z ∈ P.toSet :=
      hW₁ z hzW₁ fun r ↦ by simpa only [Fin.lastCases_castSucc] using hH r.castSucc
    refine ⟨hzP.1, hH, hzP.2.2.1, ?_, fun g hg ↦ ?_⟩
    · rw [jacDetPoly_extendCoordEquiv_eq_tangentDerivPoly]
      exact hzW₂.2
    · rcases List.mem_cons.mp hg with rfl | hgP
      · rw [evalPowerPolyVec_pow]
        exact sq_pos_of_ne_zero hzP.2.2.2.1
      · exact hzP.2.2.2.2 g hgP

lemma SmoothPowerPiece.mem_cutHyperplane_toSet_iff {n m s d' : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps (d' + 1))
    (j : Fin (d' + 1)) (G : MvPolynomial (PowerVar n m s) ℝ)
    (z : Fin (n + m) → ℝ) :
    z ∈ (P.cutHyperplane j G).toSet ↔
      z ∈ P.toSet ∧ evalPowerPolyVec exps G z = 0 ∧
        evalPowerPolyVec exps (tangentDerivPoly exps P.e P.H j G) z ≠ 0 := by
  simp only [SmoothPowerPiece.toSet_def, SmoothPowerPiece.cutHyperplane, smoothPieceSet_def,
    mem_ofPred_eq, List.mem_cons, jacDetPoly_extendCoordEquiv_eq_tangentDerivPoly]
  constructor
  · rintro ⟨hbox, hH, hEx, hTD, hgt⟩
    have hsq : 0 < evalPowerPolyVec exps ((jacDetPoly exps P.e P.H) ^ 2) z :=
      hgt _ (Or.inl rfl)
    rw [evalPowerPolyVec_pow] at hsq
    have hdet : evalPowerPolyVec exps (jacDetPoly exps P.e P.H) z ≠ 0 := by
      intro h0; rw [h0] at hsq; norm_num at hsq
    exact ⟨⟨hbox, fun r ↦ by simpa only [Fin.lastCases_castSucc] using hH r.castSucc,
      hEx, hdet, fun g hg ↦ hgt g (Or.inr hg)⟩,
      by simpa only [Fin.lastCases_last] using hH (Fin.last P.c), hTD⟩
  · rintro ⟨⟨hbox, hH, hEx, hdet, hgt⟩, hG, hTD⟩
    refine ⟨hbox, fun r ↦ Fin.lastCases
      (motive := fun t ↦ evalPowerPolyVec exps (Fin.lastCases G P.H t) z = 0)
      (by simpa only [Fin.lastCases_last] using hG)
      (fun a ↦ by simpa only [Fin.lastCases_castSucc] using hH a) r,
      hEx, hTD, fun g hg ↦ ?_⟩
    rcases hg with rfl | hgP
    · rw [evalPowerPolyVec_pow]; exact sq_pos_of_ne_zero hdet
    · exact hgt g hgP

/-! ### 3. Finite-Family Combinators and Smooth Stratification Theorem -/

/-- Empty family of smooth pieces covers `∅`. -/
lemma exists_fin_pieces_empty {n m s : ℕ} {exps : Fin s → ℝ} {P_dim : ℕ → Prop} :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ (∅ : Set (Fin (n + m) → ℝ)) = ⋃ a, (Q a).toSet :=
  ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, by simp⟩

/-- Cast the dimension index of a `SmoothPowerPiece` along an equality without changing `toSet`. -/
def SmoothPowerPiece.castDim {n m s d₁ d₂ : ℕ} {exps : Fin s → ℝ} (h : d₁ = d₂)
    (P : SmoothPowerPiece (n := n) (m := m) exps d₁) :
    SmoothPowerPiece (n := n) (m := m) exps d₂ :=
  h ▸ P

lemma SmoothPowerPiece.castDim_def {n m s d₁ d₂ : ℕ} {exps : Fin s → ℝ} (h : d₁ = d₂)
    (P : SmoothPowerPiece (n := n) (m := m) exps d₁) :
    P.castDim h = h ▸ P := rfl

@[simp] lemma SmoothPowerPiece.castDim_toSet {n m s d₁ d₂ : ℕ} {exps : Fin s → ℝ} (h : d₁ = d₂)
    (P : SmoothPowerPiece (n := n) (m := m) exps d₁) :
    (P.castDim h).toSet = P.toSet := by
  subst h; rfl

/-- Concatenate two finite families of smooth pieces. -/
lemma exists_fin_pieces_union {n m s : ℕ} {exps : Fin s → ℝ}
    {P_dim : ℕ → Prop} {S₁ S₂ : Set (Fin (n + m) → ℝ)}
    (h₁ : ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ S₁ = ⋃ a, (Q a).toSet)
    (h₂ : ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ S₂ = ⋃ a, (Q a).toSet) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ S₁ ∪ S₂ = ⋃ a, (Q a).toSet := by
  rcases h₁ with ⟨N₁, dim₁, Q₁, hP₁, hS₁⟩
  rcases h₂ with ⟨N₂, dim₂, Q₂, hP₂, hS₂⟩
  let Q : ∀ k : Fin (N₁ + N₂), SmoothPowerPiece (n := n) (m := m) exps
      (Fin.addCases dim₁ dim₂ k) :=
    Fin.addCases (motive := fun k ↦ SmoothPowerPiece exps (Fin.addCases dim₁ dim₂ k))
      (fun i ↦ (Q₁ i).castDim (by simp only [Fin.addCases_left]))
      (fun j ↦ (Q₂ j).castDim (by simp only [Fin.addCases_right]))
  refine ⟨N₁ + N₂, Fin.addCases dim₁ dim₂, Q,
    fun a ↦ Fin.addCases (motive := fun k ↦ P_dim (Fin.addCases dim₁ dim₂ k))
      (fun i ↦ by simpa only [Fin.addCases_left] using hP₁ i)
      (fun j ↦ by simpa only [Fin.addCases_right] using hP₂ j) a, ?_⟩
  rw [hS₁, hS₂]
  ext z
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨Fin.castAdd N₂ a, by
        simpa only [Q, Fin.addCases_left, SmoothPowerPiece.castDim_toSet] using ha⟩
    · exact ⟨Fin.natAdd N₁ b, by
        simpa only [Q, Fin.addCases_right, SmoothPowerPiece.castDim_toSet] using hb⟩
  · rintro ⟨k, hk⟩
    refine Fin.addCases
      (motive := fun t ↦ z ∈ (Q t).toSet → (∃ a, z ∈ (Q₁ a).toSet) ∨ ∃ b, z ∈ (Q₂ b).toSet)
      (fun a ha ↦ Or.inl ⟨a, by
        simpa only [Q, Fin.addCases_left, SmoothPowerPiece.castDim_toSet] using ha⟩)
      (fun b hb ↦ Or.inr ⟨b, by
        simpa only [Q, Fin.addCases_right, SmoothPowerPiece.castDim_toSet] using hb⟩) k hk

/-- Flatten a `Fin M`-indexed family of finite families of smooth pieces. -/
lemma exists_fin_pieces_iUnion {n m s M : ℕ} {exps : Fin s → ℝ}
    {P_dim : ℕ → Prop} {S : Fin M → Set (Fin (n + m) → ℝ)}
    (hS : ∀ k : Fin M, ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ S k = ⋃ a, (Q a).toSet) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ (⋃ k : Fin M, S k) = ⋃ a, (Q a).toSet := by
  induction M with
  | zero =>
    simpa only [iUnion_of_empty] using exists_fin_pieces_empty (exps := exps) (P_dim := P_dim)
  | succ M ih =>
    have hhead := hS (Fin.last M)
    have htail := ih (S := fun k : Fin M ↦ S k.castSucc) fun k ↦ hS k.castSucc
    have hunion := exists_fin_pieces_union htail hhead
    rcases hunion with ⟨N, dim, Q, hP, hEq⟩
    refine ⟨N, dim, Q, hP, ?_⟩
    rw [← hEq]
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact Fin.lastCases
        (motive := fun t ↦ z ∈ S t → (∃ a : Fin M, z ∈ S a.castSucc) ∨ z ∈ S (Fin.last M))
        (fun h ↦ Or.inr h) (fun a ha ↦ Or.inl ⟨a, ha⟩) k hk
    · rintro (⟨a, ha⟩ | hlast)
      · exact ⟨a.castSucc, ha⟩
      · exact ⟨Fin.last M, hlast⟩

/-- Flatten a `Finite`-indexed family of finite families of smooth pieces. -/
lemma exists_fin_pieces_iUnion_finite {n m s : ℕ} {exps : Fin s → ℝ}
    {ι : Type} [Finite ι] {P_dim : ℕ → Prop} {S : ι → Set (Fin (n + m) → ℝ)}
    (hS : ∀ k : ι, ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ S k = ⋃ a, (Q a).toSet) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ a, P_dim (dim a)) ∧ (⋃ k : ι, S k) = ⋃ a, (Q a).toSet := by
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨N, dim, Q, hP, hEq⟩ :=
    exists_fin_pieces_iUnion (P_dim := P_dim) (S := fun k : Fin M ↦ S (e.symm k))
      fun k ↦ hS (e.symm k)
  refine ⟨N, dim, Q, hP, ?_⟩
  rw [← hEq]
  ext z
  simp only [mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, by simpa only [Equiv.symm_apply_apply] using hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩⟩

/-- **Smooth Stratification of a Cut Piece**: cutting a `d`-dimensional `SmoothPowerPiece` `P` by
finitely many `PowerVar` equations `eqs` yields a single `d`-dimensional smooth piece with the
exact same `(c, e, H, ineqs)` (and larger `extraEqs`) together with finitely many smooth pieces of
strictly smaller dimension `< d`. -/
theorem exists_smoothDecomp_piece {n m s d : ℕ} (exps : Fin s → ℝ)
    (P : SmoothPowerPiece (n := n) (m := m) exps d)
    (eqs : List (MvPolynomial (PowerVar n m s) ℝ)) :
    ∃ (extraEqs' : List (MvPolynomial (PowerVar n m s) ℝ))
      (_ : ∀ z₀ ∈ smoothPieceSet exps P.e P.H extraEqs' P.ineqs,
        ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
          ∀ z ∈ W, (∀ r : Fin P.c, evalPowerPolyVec exps (P.H r) z = 0) →
            z ∈ smoothPieceSet exps P.e P.H extraEqs' P.ineqs)
      (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      (∀ f ∈ P.extraEqs, f ∈ extraEqs') ∧
      (∀ a, dim a < d) ∧
      (P.toSet ∩ {z | ∀ f ∈ eqs, evalPowerPolyVec exps f z = 0}) =
        smoothPieceSet exps P.e P.H extraEqs' P.ineqs ∪ ⋃ a : Fin N, (Q a).toSet := by
  revert P eqs
  induction d using Nat.strong_induction_on with
  | _ d ih_d =>
    intro P eqs
    induction eqs with
    | nil =>
      refine ⟨P.extraEqs, P.hopen, 0, Fin.elim0, fun a ↦ Fin.elim0 a,
        fun _ hf ↦ hf, fun a ↦ Fin.elim0 a, ?_⟩
      ext z
      simp [SmoothPowerPiece.toSet_def]
    | cons F eqs' ih_eqs =>
      obtain ⟨extraEqs₁, hopen₁, N₁, dim₁, Q₁, hsub₁, hdim₁, hEq₁⟩ := ih_eqs
      let P₁ : SmoothPowerPiece (n := n) (m := m) exps d :=
        ⟨P.c, P.e, P.H, extraEqs₁, P.ineqs, hopen₁⟩
      have hQ₁_cut : ∃ (N : ℕ) (dim : Fin N → ℕ)
          (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
          (∀ a, dim a < d) ∧
          (⋃ a : Fin N₁, (Q₁ a).toSet ∩ {z | evalPowerPolyVec exps F z = 0}) =
            ⋃ a, (Q a).toSet := by
        refine exists_fin_pieces_iUnion (P_dim := fun k ↦ k < d)
          (S := fun a : Fin N₁ ↦ (Q₁ a).toSet ∩ {z | evalPowerPolyVec exps F z = 0}) fun a ↦ ?_
        obtain ⟨exA, hopA, NA, dimA, QA, _, hdimA, hEqA⟩ :=
          ih_d (dim₁ a) (hdim₁ a) (Q₁ a) [F]
        let QtopA : SmoothPowerPiece (n := n) (m := m) exps (dim₁ a) :=
          ⟨(Q₁ a).c, (Q₁ a).e, (Q₁ a).H, exA, (Q₁ a).ineqs, hopA⟩
        have hEqA' : (Q₁ a).toSet ∩ {z | evalPowerPolyVec exps F z = 0} =
            QtopA.toSet ∪ ⋃ b : Fin NA, (QA b).toSet := by
          simpa only [List.mem_singleton, forall_eq, SmoothPowerPiece.toSet_def] using hEqA
        rw [hEqA']
        exact exists_fin_pieces_union (P_dim := fun k ↦ k < d) (S₁ := QtopA.toSet)
          (S₂ := ⋃ b : Fin NA, (QA b).toSet)
          ⟨1, fun _ ↦ dim₁ a, fun _ ↦ QtopA, fun _ ↦ hdim₁ a, (iUnion_const _).symm⟩
          ⟨NA, dimA, QA, fun b ↦ (hdimA b).trans (hdim₁ a), rfl⟩
      obtain ⟨K₀, hK₀⟩ := exists_uniform_vanishing_order_dichotomy exps P₁.e P₁.H
        P₁.isDefinable P₁.subset_closedPowerBox P₁.H_zero P₁.det_ne_zero P₁.hopen F
      let extraEqs₂ : List (MvPolynomial (PowerVar n m s) ℝ) :=
        P₁.extraEqs ++ allTangentDerivPolysUpTo exps P₁.e P₁.H K₀ F
      have hopen₂ : ∀ z₀ ∈ smoothPieceSet exps P.e P.H extraEqs₂ P.ineqs,
          ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
            ∀ z ∈ W, (∀ r : Fin P.c, evalPowerPolyVec exps (P.H r) z = 0) →
              z ∈ smoothPieceSet exps P.e P.H extraEqs₂ P.ineqs := by
        refine smoothPieceSet_addVanishingEqs_hopen P₁ F K₀ fun z₀ hz₀ hvan ↦ ?_
        have hF0 : evalPowerPolyVec exps F z₀ = 0 := by
          simpa only [iterTangentDerivPoly_nil] using hvan [] (Nat.zero_le K₀)
        rcases hK₀ z₀ hz₀ hF0 with ⟨_, hW⟩ | ⟨β, j, hβ_lt, _, hne⟩
        · exact hW
        · have hle : (j :: β).length ≤ K₀ := by simp only [List.length_cons]; omega
          exact False.elim (hne (by simpa only [iterTangentDerivPoly_cons] using hvan (j :: β) hle))
      have hP₁_sub : smoothPieceSet exps P.e P.H extraEqs₂ P.ineqs ⊆
          P₁.toSet ∩ {z | evalPowerPolyVec exps F z = 0} := fun z hz ↦ by
        have hzP₁ : z ∈ P₁.toSet :=
          ⟨hz.1, hz.2.1, fun f hf ↦ hz.2.2.1 f (List.mem_append_left _ hf),
            hz.2.2.2.1, hz.2.2.2.2⟩
        have hF0 : evalPowerPolyVec exps F z = 0 :=
          hz.2.2.1 F (List.mem_append_right _
            ((mem_allTangentDerivPolysUpTo_iff exps P.e P.H K₀ F F).mpr
              ⟨[], Nat.zero_le K₀, rfl⟩))
        exact ⟨hzP₁, hF0⟩
      have hP₁_cut : ∃ (N : ℕ) (dim : Fin N → ℕ)
          (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
          (∀ a, dim a < d) ∧
          P₁.toSet ∩ {z | evalPowerPolyVec exps F z = 0} =
            smoothPieceSet exps P.e P.H extraEqs₂ P.ineqs ∪ ⋃ a, (Q a).toSet := by
        cases d with
        | zero =>
          refine ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, ?_⟩
          rw [iUnion_of_empty, union_empty]
          refine Subset.antisymm (fun z ⟨hzP₁, hF0⟩ ↦ ?_) hP₁_sub
          rcases hK₀ z hzP₁ hF0 with ⟨hvan, _⟩ | ⟨_, j, _, _, _⟩
          · refine ⟨hzP₁.1, hzP₁.2.1, fun f hf ↦ ?_, hzP₁.2.2.2.1, hzP₁.2.2.2.2⟩
            rcases List.mem_append.mp hf with hf₁ | hfV
            · exact hzP₁.2.2.1 f hf₁
            · exact (vanishesToOrder_iff_forall_mem_allTangentDerivPolysUpTo
                exps P.e P.H z K₀ F).mp hvan f hfV
          · exact Fin.elim0 j
        | succ d' =>
          let Idx := Σ (l : Fin K₀), (Fin l.val → Fin (d' + 1)) × Fin (d' + 1)
          let R : Idx → SmoothPowerPiece (n := n) (m := m) exps d' := fun idx ↦
            P₁.cutHyperplane idx.2.2
              (iterTangentDerivPoly exps P₁.e P₁.H (List.ofFn idx.2.1) F)
          have hR_pieces : ∃ (N : ℕ) (dim : Fin N → ℕ)
              (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
              (∀ a, dim a < d' + 1) ∧
              (⋃ idx : Idx, (R idx).toSet ∩ {z | evalPowerPolyVec exps F z = 0}) =
                ⋃ a, (Q a).toSet := by
            refine exists_fin_pieces_iUnion_finite (P_dim := fun k ↦ k < d' + 1)
              (S := fun idx : Idx ↦ (R idx).toSet ∩ {z | evalPowerPolyVec exps F z = 0})
              fun idx ↦ ?_
            obtain ⟨exR, hopR, NR, dimR, QR, _, hdimR, hEqR⟩ :=
              ih_d d' (Nat.lt_succ_self d') (R idx) [F]
            let QtopR : SmoothPowerPiece (n := n) (m := m) exps d' :=
              ⟨(R idx).c, (R idx).e, (R idx).H, exR, (R idx).ineqs, hopR⟩
            have hEqR' : (R idx).toSet ∩ {z | evalPowerPolyVec exps F z = 0} =
                QtopR.toSet ∪ ⋃ b : Fin NR, (QR b).toSet := by
              simpa only [List.mem_singleton, forall_eq, SmoothPowerPiece.toSet_def] using hEqR
            rw [hEqR']
            exact exists_fin_pieces_union (P_dim := fun k ↦ k < d' + 1) (S₁ := QtopR.toSet)
              (S₂ := ⋃ b : Fin NR, (QR b).toSet)
              ⟨1, fun _ ↦ d', fun _ ↦ QtopR, fun _ ↦ Nat.lt_succ_self d', (iUnion_const _).symm⟩
              ⟨NR, dimR, QR, fun b ↦ (hdimR b).trans (Nat.lt_succ_self d'), rfl⟩
          obtain ⟨NR, dimR, QR, hdimR, hEqR⟩ := hR_pieces
          refine ⟨NR, dimR, QR, hdimR, ?_⟩
          rw [← hEqR]
          refine Subset.antisymm (fun z ⟨hzP₁, hF0⟩ ↦ ?_) (union_subset hP₁_sub ?_)
          · rcases hK₀ z hzP₁ hF0 with ⟨hvan, _⟩ | ⟨β, j, hβ_lt, hβ_zero, hβ_ne⟩
            · left
              refine ⟨hzP₁.1, hzP₁.2.1, fun f hf ↦ ?_, hzP₁.2.2.2.1, hzP₁.2.2.2.2⟩
              rcases List.mem_append.mp hf with hf₁ | hfV
              · exact hzP₁.2.2.1 f hf₁
              · exact (vanishesToOrder_iff_forall_mem_allTangentDerivPolysUpTo
                  exps P.e P.H z K₀ F).mp hvan f hfV
            · right
              refine mem_iUnion.mpr ⟨⟨⟨β.length, hβ_lt⟩, (fun t ↦ β.get t), j⟩, ?_, hF0⟩
              rw [SmoothPowerPiece.mem_cutHyperplane_toSet_iff]
              simpa only [List.ofFn_get] using ⟨hzP₁, hβ_zero, hβ_ne⟩
          · refine iUnion_subset fun idx z ⟨hzR, hF0⟩ ↦ ?_
            exact ⟨((P₁.mem_cutHyperplane_toSet_iff _ _ z).mp hzR).1, hF0⟩
      obtain ⟨N₂, dim₂, Q₂, hdim₂, hEqP₁⟩ := hP₁_cut
      obtain ⟨N_all, dim_all, Q_all, hdim_all, hEq_all⟩ :=
        exists_fin_pieces_union (P_dim := fun k ↦ k < d) (S₁ := ⋃ a : Fin N₂, (Q₂ a).toSet)
          (S₂ := ⋃ a : Fin N₁, (Q₁ a).toSet ∩ {z | evalPowerPolyVec exps F z = 0})
          ⟨N₂, dim₂, Q₂, hdim₂, rfl⟩ hQ₁_cut
      refine ⟨extraEqs₂, hopen₂, N_all, dim_all, Q_all,
        fun f hf ↦ List.mem_append_left _ (hsub₁ f hf), hdim_all, ?_⟩
      have hLHS : P.toSet ∩ {z | ∀ f ∈ F :: eqs', evalPowerPolyVec exps f z = 0} =
          (P.toSet ∩ {z | ∀ f ∈ eqs', evalPowerPolyVec exps f z = 0}) ∩
            {z | evalPowerPolyVec exps F z = 0} := by
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro ⟨hzP, hall⟩
          exact ⟨⟨hzP, fun f hf ↦ hall f (Or.inr hf)⟩, hall F (Or.inl rfl)⟩
        · rintro ⟨⟨hzP, hall⟩, hF0⟩
          exact ⟨hzP, fun f hf ↦ hf.elim (fun h ↦ h ▸ hF0) (hall f)⟩
      rw [hLHS, hEq₁, union_inter_distrib_right]
      change (P₁.toSet ∩ {z | evalPowerPolyVec exps F z = 0}) ∪
          ((⋃ a : Fin N₁, (Q₁ a).toSet) ∩ {z | evalPowerPolyVec exps F z = 0}) = _
      rw [hEqP₁, iUnion_inter, union_assoc, hEq_all]

/-- Every basic `PowerVar` subset of `powerBox n m` is a finite union of `SmoothPowerPiece`s. -/
theorem exists_smoothDecomp_powerBox {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧
        (∀ f ∈ eqs, evalPowerPolyVec exps f z = 0) ∧
        (∀ g ∈ ineqs, 0 < evalPowerPolyVec exps g z)} =
      ⋃ a : Fin N, (Q a).toSet := by
  let P₀ := SmoothPowerPiece.ofOpenPowerBox (n := n) (m := m) exps ineqs.toList
  obtain ⟨extraEqs', hopen', N, dim, Q, _, _, hEq⟩ :=
    exists_smoothDecomp_piece exps P₀ eqs.toList
  let Qtop : SmoothPowerPiece (n := n) (m := m) exps (n + m) :=
    ⟨P₀.c, P₀.e, P₀.H, extraEqs', P₀.ineqs, hopen'⟩
  have hU := exists_fin_pieces_union (P_dim := fun _ ↦ True) (S₁ := Qtop.toSet)
    (S₂ := ⋃ a : Fin N, (Q a).toSet)
    ⟨1, fun _ ↦ n + m, fun _ ↦ Qtop, fun _ ↦ trivial, (iUnion_const _).symm⟩
    ⟨N, dim, Q, fun _ ↦ trivial, rfl⟩
  obtain ⟨N', dim', Q', _, hEq'⟩ := hU
  refine ⟨N', dim', Q', ?_⟩
  rw [← hEq']
  have hLHS : {z : Fin (n + m) → ℝ | z ∈ powerBox n m ∧
      (∀ f ∈ eqs, evalPowerPolyVec exps f z = 0) ∧
      (∀ g ∈ ineqs, 0 < evalPowerPolyVec exps g z)} =
      P₀.toSet ∩ {z | ∀ f ∈ eqs.toList, evalPowerPolyVec exps f z = 0} := by
    rw [SmoothPowerPiece.ofOpenPowerBox_toSet]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_toList]
    tauto
  rw [hLHS, hEq]
  rfl

/-- Every `basicPowerSet` in `(-1, 1)^n × (1/2, 2)^m` is a finite union of `vecToPair`-images of
`SmoothPowerPiece`s. -/
theorem exists_smoothDecomp_basicPowerSet {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, SmoothPowerPiece (n := n) (m := m) exps (dim a)),
      basicPowerSet exps eqs ineqs = ⋃ a : Fin N, vecToPair '' (Q a).toSet := by
  obtain ⟨N, dim, Q, hEq⟩ := exists_smoothDecomp_powerBox (n := n) (m := m) exps eqs ineqs
  refine ⟨N, dim, Q, ?_⟩
  rw [← image_iUnion, ← hEq]
  ext p
  simp only [basicPowerSet_def, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy, heq, hgt⟩
    refine ⟨pairToVec p, ⟨(pairToVec_mem_powerBox_iff p).mpr ⟨hx, hy⟩,
      fun f hf ↦ by rw [evalPowerPolyVec_pairToVec]; exact heq f hf,
      fun g hg ↦ by rw [evalPowerPolyVec_pairToVec]; exact hgt g hg⟩,
      vecToPair_pairToVec p⟩
  · rintro ⟨z, ⟨hbox, heq, hgt⟩, rfl⟩
    have hxy := (pairToVec_mem_powerBox_iff (vecToPair z)).mp (by rwa [pairToVec_vecToPair])
    refine ⟨hxy.1, hxy.2,
      fun f hf ↦ by rw [← evalPowerPolyVec_pairToVec, pairToVec_vecToPair]; exact heq f hf,
      fun g hg ↦ by rw [← evalPowerPolyVec_pairToVec, pairToVec_vecToPair]; exact hgt g hg⟩

end Real
