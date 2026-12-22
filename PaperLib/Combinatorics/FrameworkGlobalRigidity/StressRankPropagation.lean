module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarConnelly

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Stress-Matrix Rank Propagation Across Edge Additions and Henneberg 1-Extensions

This file establishes edge-addition monotonicity (`exists_stressMatrix_rank_of_le`), symbolic
Cramer/adjugate stress-basis specialization from a single rigid realization to all generic
realizations (`exists_stressMatrix_rank_generic_of_exists`), and stress-matrix rank propagation
across planar Henneberg 1-extensions (`exists_stressMatrix_rank_hennebergOneExt`).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

section StressRankPropagation

/-- Edge addition preserves the existence of a maximal-rank equilibrium stress. -/
theorem exists_stressMatrix_rank_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hle : G ≤ H) {p : V → EuclideanSpace ℝ (Fin 2)}
    (h : ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).rank = Fintype.card V - 3) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress H p ω ∧
      (stressMatrix ω).rank = Fintype.card V - 3 := by
  obtain ⟨ω, hω, hrk⟩ := h
  exact ⟨ω, ⟨hω.isFrameworkStress.mono hle, hω.sum_smul_sub_eq_zero⟩, hrk⟩

/-- Turn edge weights `w : H.edgeSet → ℝ` into a symmetric `H`-supported stress kernel. -/
private def edgeStress {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : H.edgeSet → ℝ) : V → V → ℝ :=
  fun i j ↦ if h : H.Adj i j then w ⟨s(i, j), H.mem_edgeSet.mpr h⟩ else 0

private lemma isFrameworkStress_edgeStress {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : H.edgeSet → ℝ) : IsFrameworkStress H (edgeStress H w) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ by simp [edgeStress, hij]⟩
  by_cases h : H.Adj i j
  · have h' : H.Adj j i := h.symm
    simp only [edgeStress, h, h', ↓reduceDIte]
    congr 1; exact Subtype.ext Sym2.eq_swap
  · have h' : ¬ H.Adj j i := fun hji ↦ h hji.symm
    simp [edgeStress, h, h']

/-- Symbolic equilibrium matrix `A_poly : Matrix (V × Fin 2) H.edgeSet (MvPolynomial (V × Fin 2) ℚ)`
whose evaluation at `flatConfig x` encodes equilibrium of edge weights `w : H.edgeSet → ℝ`. -/
private noncomputable def eqMatrixPoly {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) : Matrix (V × Fin 2) H.edgeSet (MvPolynomial (V × Fin 2) ℚ) :=
  Matrix.of fun vk e ↦
    ∑ u : V, if s(vk.1, u) = e.val then
      MvPolynomial.X (vk.1, vk.2) - MvPolynomial.X (u, vk.2) else 0

private lemma aeval_eqMatrixPoly_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V → EuclideanSpace ℝ (Fin 2)) (w : H.edgeSet → ℝ) (v : V) (k : Fin 2) :
    ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x)) *ᵥ w) (v, k) =
      (∑ u : V, edgeStress H w v u • (x v - x u)) k := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eqMatrixPoly, Matrix.of_apply,
    map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ = (EuclideanSpace.proj k) (∑ u : V, edgeStress H w v u • (x v - x u))
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hadj : H.Adj v u
  · let e0 : H.edgeSet := ⟨s(v, u), H.mem_edgeSet.mpr hadj⟩
    rw [Finset.sum_eq_single e0]
    · simp only [e0, ↓reduceIte, map_sub, MvPolynomial.aeval_X, edgeStress, hadj, ↓reduceDIte,
        map_smul, smul_eq_mul]
      exact mul_comm _ _
    · intro e _ hne
      have hne' : s(v, u) ≠ e.val := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ e0)).elim
  · have hsum0 : ∑ e : H.edgeSet,
        MvPolynomial.aeval (flatConfig x)
          (if s(v, u) = e.val then MvPolynomial.X (v, k) - MvPolynomial.X (u, k)
            else (0 : MvPolynomial (V × Fin 2) ℚ)) * w e = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : s(v, u) ≠ e.val := fun h ↦ hadj (by simpa [← h] using e.property)
      simp [hne]
    rw [hsum0]
    simp [edgeStress, hadj]

/-- Symbolic polynomial stress matrix over an arbitrary commutative ring `R`. -/
private noncomputable def stressMatrixRing {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (ω : V → V → R) : Matrix V V R :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, ω i k else -ω i j

private lemma map_stressMatrixRing {V R S : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CommRing S] (f : R →+* S) (ω : V → V → R) :
    (stressMatrixRing ω).map f = stressMatrixRing (fun i j ↦ f (ω i j)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [stressMatrixRing, map_sum]
  · simp [stressMatrixRing, hij]

private lemma stressMatrixRing_eq_stressMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → V → ℝ) : stressMatrixRing ω = stressMatrix ω := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [stressMatrixRing]
  · simp [stressMatrixRing, hij]

/-- **Symbolic Stress-Basis Specialization**: if `H` has an infinitesimally rigid affinely spanning
realization `q₀` admitting an equilibrium stress `ω₀` of stress-matrix rank `|V| - 3`, then every
generic planar realization `p` of `H` also admits an equilibrium stress of stress-matrix rank
`|V| - 3`. -/
theorem exists_stressMatrix_rank_generic_of_exists {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hV : 3 ≤ Fintype.card V)
    {q₀ : V → EuclideanSpace ℝ (Fin 2)} (hq₀_aff : affineSpan ℝ (Set.range q₀) = ⊤)
    (hq₀_rig : IsInfinitesimallyRigid H q₀)
    (hω₀ : ∃ ω₀ : V → V → ℝ, IsEquilibriumStress H q₀ ω₀ ∧
      (stressMatrix ω₀).rank = Fintype.card V - 3)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsGenericConfig p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress H p ω ∧
      (stressMatrix ω).rank = Fintype.card V - 3 := by
  classical
  obtain ⟨ω₀, hω₀_eq, hω₀_rk⟩ := hω₀
  let r : ℕ := 2 * Fintype.card V - 3
  -- Compute rank of A(x) via linear equivalence ker(A(x)) ≃ equilibriumStressSubmodule H x
  have hker_dim : ∀ x : V → EuclideanSpace ℝ (Fin 2),
      Module.finrank ℝ (LinearMap.ker
        ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))).mulVecLin) =
      Module.finrank ℝ (equilibriumStressSubmodule H x) := fun x ↦ by
    let eStress : LinearMap.ker
        ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))).mulVecLin ≃ₗ[ℝ]
        equilibriumStressSubmodule H x :=
      { toFun := fun w ↦ ⟨edgeStress H w.val, ⟨isFrameworkStress_edgeStress H w.val, fun v ↦ by
          ext k
          have h0 := congr_fun w.property (v, k)
          rw [Matrix.mulVecLin_apply, aeval_eqMatrixPoly_mulVec H x w.val v k] at h0
          simpa using h0⟩⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext <| by
          ext i j; by_cases h : H.Adj i j <;> simp [edgeStress, h]
        map_smul' := fun c w ↦ Subtype.ext <| by
          ext i j; by_cases h : H.Adj i j <;> simp [edgeStress, h]
        invFun := fun ω ↦ ⟨fun e ↦ Sym2.lift ⟨fun i j ↦ ω.val i j,
            ω.property.isFrameworkStress.symm⟩ e.val, by
          rw [LinearMap.mem_ker]
          ext ⟨v, k⟩
          rw [Matrix.mulVecLin_apply, aeval_eqMatrixPoly_mulVec]
          have hsame : edgeStress H
              (fun e : H.edgeSet ↦
                Sym2.lift ⟨fun i j ↦ ω.val i j, ω.property.isFrameworkStress.symm⟩ e.val) =
                    ω.val := by
            ext i j
            by_cases h : H.Adj i j
            · simp [edgeStress, h]
            · simp [edgeStress, h, ω.property.isFrameworkStress.eq_zero_of_not_adj h]
          rw [hsame, ω.property.sum_smul_sub_eq_zero v]
          rfl⟩
        left_inv := fun w ↦ Subtype.ext <| by
          ext ⟨e, he⟩
          induction e using Sym2.inductionOn with
          | _ i j =>
            have hij : H.Adj i j := H.mem_edgeSet.mp he
            simp [edgeStress, hij]
        right_inv := fun ω ↦ Subtype.ext <| by
          ext i j
          by_cases h : H.Adj i j
          · simp [edgeStress, h]
          · simp [edgeStress, h, ω.property.isFrameworkStress.eq_zero_of_not_adj h] }
    exact eStress.finrank_eq
  have hrank_A : ∀ x : V → EuclideanSpace ℝ (Fin 2),
      ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))).rank =
        Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap H x)) := fun x ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, hker_dim x] at hrn
    have hdual := H.finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap x
    rw [Nat.card_eq_fintype_card] at hdual
    omega
  have hrk_q₀ : ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig q₀))).rank = r := by
    rw [hrank_A q₀, (isInfinitesimallyRigid_iff_finrank_range_eq H hq₀_aff).mp hq₀_rig]
    dsimp only [r]; omega
  have hrk_le : ∀ x : V → EuclideanSpace ℝ (Fin 2),
      ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))).rank ≤ r := fun x ↦ by
    rw [hrank_A x]
    have h1 := H.finrank_range_asimowRothRigidityMap_le_rigidityRank x
    have h2 := H.rigidityRank_add_choose_le (d := 2) (by omega)
    have hch : (2 + 1).choose 2 = 3 := by decide
    dsimp only [r]; omega
  -- Extract an r × r invertible minor of A(q₀)
  obtain ⟨rows, cols, hdet_q₀⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrk_q₀.ge
  let Asub_poly : Matrix (Fin r) (Fin r) (MvPolynomial (V × Fin 2) ℚ) :=
    (eqMatrixPoly H).submatrix rows cols
  let Δ_poly : MvPolynomial (V × Fin 2) ℚ := Asub_poly.det
  have hΔ_eval : ∀ x : V → EuclideanSpace ℝ (Fin 2),
      MvPolynomial.aeval (flatConfig x) Δ_poly =
        (((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))).submatrix rows cols).det :=
    fun x ↦ by
      dsimp only [Δ_poly, Asub_poly]
      change (MvPolynomial.aeval (flatConfig x)).toRingHom _ = _
      rw [RingHom.map_det]
      rfl
  have hΔ_q₀_ne : MvPolynomial.aeval (flatConfig q₀) Δ_poly ≠ 0 := by
    rw [hΔ_eval q₀]; exact hdet_q₀
  have hΔ_poly_ne : Δ_poly ≠ 0 := fun h0 ↦ hΔ_q₀_ne (by rw [h0, map_zero])
  have hΔ_p_ne : MvPolynomial.aeval (flatConfig p) Δ_poly ≠ 0 := fun h0 ↦
    hΔ_poly_ne (algebraicIndependent_iff.mp hp Δ_poly h0)
  -- Construct the symbolic Cramer/adjugate stress basis v_poly for non-basic edges
  let N_cols := {e : H.edgeSet // e ∉ Set.range cols}
  let v_poly : N_cols → H.edgeSet → MvPolynomial (V × Fin 2) ℚ := fun e₀ e ↦
    if h : e ∈ Set.range cols then
      -(Asub_poly.adjugate *ᵥ fun i : Fin r ↦ eqMatrixPoly H (rows i) e₀.val) h.choose
    else if e = e₀.val then Δ_poly else 0
  have hv_poly_cols : ∀ (e₀ : N_cols) (j : Fin r),
      v_poly e₀ (cols j) =
        -(Asub_poly.adjugate *ᵥ fun i : Fin r ↦ eqMatrixPoly H (rows i) e₀.val) j := fun e₀ j ↦ by
    have hmem : cols j ∈ Set.range cols := ⟨j, rfl⟩
    simp only [v_poly, hmem, ↓reduceDIte]
    have hch : hmem.choose = j := cols.injective hmem.choose_spec
    rw [hch]
  have hv_poly_nonbasic : ∀ (e₀ : N_cols) (e : H.edgeSet), e ∉ Set.range cols →
      v_poly e₀ e = if e = e₀.val then Δ_poly else 0 := fun e₀ e he ↦ by
    simp only [v_poly, he, ↓reduceDIte]
  -- At any x with Δ(x) ≠ 0, v_poly(x) lies in ker A(x)
  have hv_ker : ∀ (x : V → EuclideanSpace ℝ (Fin 2)),
      MvPolynomial.aeval (flatConfig x) Δ_poly ≠ 0 → ∀ e₀ : N_cols,
      ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))) *ᵥ
        (fun e ↦ MvPolynomial.aeval (flatConfig x) (v_poly e₀ e)) = 0 := by
    intro x hΔx e₀
    let Ax := (eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig x))
    let vx : H.edgeSet → ℝ := fun e ↦ MvPolynomial.aeval (flatConfig x) (v_poly e₀ e)
    -- Step A: (Ax *ᵥ vx) vanishes on all basic rows `rows i`
    have hrows_zero : ∀ i : Fin r, (Ax *ᵥ vx) (rows i) = 0 := fun i ↦ by
      have hsplit : (Ax *ᵥ vx) (rows i) =
          (∑ j : Fin r, Ax (rows i) (cols j) * vx (cols j)) +
          Ax (rows i) e₀.val * vx e₀.val := by
        simp only [Matrix.mulVec, dotProduct]
        let S : Finset H.edgeSet := Finset.univ.image cols
        have he₀_notMem : e₀.val ∉ S := by
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
          exact e₀.property
        have hsupp : ∀ e : H.edgeSet, e ∉ insert e₀.val S → Ax (rows i) e * vx e = 0 := by
          intro e he
          have he1 : e ≠ e₀.val := fun h ↦ he (Finset.mem_insert.mpr (Or.inl h))
          have he2 : e ∉ Set.range cols := by
            rintro ⟨j, rfl⟩
            exact he (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_image_of_mem cols (Finset.mem_univ j))))
          simp [vx, hv_poly_nonbasic e₀ e he2, he1]
        rw [← Finset.sum_subset (Finset.subset_univ (insert e₀.val S))
          (fun e _ he ↦ hsupp e he)]
        rw [Finset.sum_insert he₀_notMem, add_comm]
        congr 1
        rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ cols.injective h)]
      rw [hsplit]
      have hvec : (∑ j : Fin r, Ax (rows i) (cols j) * vx (cols j)) =
          -((Ax.submatrix rows cols * (Ax.submatrix rows cols).adjugate) *ᵥ
            fun t : Fin r ↦ Ax (rows t) e₀.val) i := by
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvj : vx (cols j) =
            -((Ax.submatrix rows cols).adjugate *ᵥ fun t : Fin r ↦ Ax (rows t) e₀.val) j := by
          dsimp only [vx]
          rw [hv_poly_cols e₀ j, map_neg]
          congr 1
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hadj : MvPolynomial.aeval (flatConfig x) (Asub_poly.adjugate j t) =
              (Ax.submatrix rows cols).adjugate j t := by
            have hm := RingHom.map_adjugate (MvPolynomial.aeval (flatConfig x)).toRingHom Asub_poly
            exact congr_fun (congr_fun hm j) t
          rw [hadj]; rfl
        rw [hvj]
        simp only [Matrix.mulVec, dotProduct]
        ring
      rw [hvec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul]
      have hve₀ : vx e₀.val = (Ax.submatrix rows cols).det := by
        dsimp only [vx]
        simp only [hv_poly_nonbasic e₀ e₀.val e₀.property, ↓reduceIte, hΔ_eval x]
        rfl
      rw [hve₀]; ring
    -- Step B: since Ax.rank ≤ r and rows are linearly independent, every row of Ax is in their span
    have hli_rows : LinearIndependent ℝ (fun i : Fin r ↦ Ax (rows i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsub0 : (Ax.submatrix rows cols)ᵀ *ᵥ c = 0 := by
        ext j
        have hj := congr_fun hc (cols j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
      have hdet_ne : (Ax.submatrix rows cols)ᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose, ← hΔ_eval x]; exact hΔx
      exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hsub0) i
    have hspan_eq : Submodule.span ℝ (Set.range (fun i : Fin r ↦ Ax (rows i))) =
        Submodule.span ℝ (Set.range Ax.row) := by
      refine Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨rows i, hi⟩) ?_
      rw [finrank_span_eq_card hli_rows, Fintype.card_fin, Ax.finrank_span_range_row]
      exact hrk_le x
    ext vk
    have hmem : Ax vk ∈ Submodule.span ℝ (Set.range (fun i : Fin r ↦ Ax (rows i))) := by
      rw [hspan_eq]
      exact Submodule.subset_span ⟨vk, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    change Ax vk ⬝ᵥ vx = 0
    rw [← hc, Finsupp.sum]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum]
      have hi : ∑ j : H.edgeSet, Ax (rows i) j * vx j = 0 := hrows_zero i
      rw [hi, mul_zero]
  -- Express ω₀ as a linear combination of the v_poly basis at q₀
  let w₀ : H.edgeSet → ℝ := fun e ↦
    Sym2.lift ⟨fun i j ↦ ω₀ i j, hω₀_eq.isFrameworkStress.symm⟩ e.val
  have hw₀_edge : edgeStress H w₀ = ω₀ := by
    ext i j
    by_cases h : H.Adj i j
    · simp [edgeStress, h, w₀]
    · simp [edgeStress, h, hω₀_eq.isFrameworkStress.eq_zero_of_not_adj h]
  have hw₀_ker : ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig q₀))) *ᵥ w₀ = 0 := by
    ext ⟨v, k⟩
    rw [aeval_eqMatrixPoly_mulVec, hw₀_edge, hω₀_eq.sum_smul_sub_eq_zero v]; rfl
  let c₀ : N_cols → ℝ := fun e₀ ↦ w₀ e₀.val / MvPolynomial.aeval (flatConfig q₀) Δ_poly
  have hw₀_comb : w₀ = fun e ↦ ∑ e₀ : N_cols,
      c₀ e₀ * MvPolynomial.aeval (flatConfig q₀) (v_poly e₀ e) := by
    let diff : H.edgeSet → ℝ :=
      w₀ - fun e ↦ ∑ e₀ : N_cols, c₀ e₀ * MvPolynomial.aeval (flatConfig q₀) (v_poly e₀ e)
    have hdiff_nonbasic : ∀ e : H.edgeSet, e ∉ Set.range cols → diff e = 0 := fun e he ↦ by
      dsimp only [diff, Pi.sub_apply]
      rw [Finset.sum_eq_single (⟨e, he⟩ : N_cols)]
      · simp only [hv_poly_nonbasic ⟨e, he⟩ e he, ↓reduceIte]
        dsimp only [c₀]
        rw [div_mul_cancel₀ _ hΔ_q₀_ne, sub_self]
      · intro e₀ _ hne
        have hne' : e ≠ e₀.val := fun h ↦ hne (Subtype.ext h.symm)
        rw [hv_poly_nonbasic e₀ e he]
        simp [hne']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hdiff_ker : ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig q₀))) *ᵥ diff = 0 := by
      rw [Matrix.mulVec_sub, hw₀_ker, zero_sub, neg_eq_zero]
      have hcomb_eq : (fun e ↦ ∑ e₀ : N_cols,
            c₀ e₀ * MvPolynomial.aeval (flatConfig q₀) (v_poly e₀ e)) =
          ∑ e₀ : N_cols, c₀ e₀ • (fun e ↦ MvPolynomial.aeval (flatConfig q₀) (v_poly e₀ e)) := by
        ext e; simp [Finset.sum_apply]
      rw [hcomb_eq, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun e₀ _ ↦ by
        rw [Matrix.mulVec_smul, hv_ker q₀ hΔ_q₀_ne e₀, smul_zero]
    have hsub_zero :
        (((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig q₀))).submatrix rows cols)
          *ᵥ (fun j : Fin r ↦ diff (cols j)) = 0 := by
      ext i
      have hi := congr_fun hdiff_ker (rows i)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
      let S : Finset H.edgeSet := Finset.univ.image cols
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he ↦ by
        have hnot : e ∉ Set.range cols := by
          rintro ⟨j, rfl⟩; exact he (Finset.mem_image_of_mem cols (Finset.mem_univ j))
        rw [hdiff_nonbasic e hnot, mul_zero])] at hi
      rwa [Finset.sum_image (fun j₁ _ j₂ _ h ↦ cols.injective h)] at hi
    have hdiff_cols : ∀ j : Fin r, diff (cols j) = 0 :=
      fun j ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet_q₀ hsub_zero) j
    ext e
    by_cases he : e ∈ Set.range cols
    · obtain ⟨j, rfl⟩ := he; exact sub_eq_zero.mp (hdiff_cols j)
    · exact sub_eq_zero.mp (hdiff_nonbasic e he)
  -- Pick a nonzero (|V| - 3) × (|V| - 3) minor of stressMatrix ω₀
  obtain ⟨ρ, γ, hminor_ne⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hω₀_rk.ge
  -- Form the symbolic determinant D_sym in variables N_cols ⊕ (V × Fin 2)
  let W_sym : H.edgeSet → MvPolynomial (N_cols ⊕ (V × Fin 2)) ℚ := fun e ↦
    ∑ e₀ : N_cols, MvPolynomial.X (Sum.inl e₀) * MvPolynomial.rename Sum.inr (v_poly e₀ e)
  let ω_sym : V → V → MvPolynomial (N_cols ⊕ (V × Fin 2)) ℚ := fun i j ↦
    if h : H.Adj i j then W_sym ⟨s(i, j), H.mem_edgeSet.mpr h⟩ else 0
  let D_sym : MvPolynomial (N_cols ⊕ (V × Fin 2)) ℚ :=
    ((stressMatrixRing ω_sym).submatrix ρ γ).det
  -- Evaluating D_sym at Sum.elim c (flatConfig x) gives det((stressMatrix ...).submatrix ρ γ)
  have hD_eval : ∀ (t : N_cols → ℝ) (x : V → EuclideanSpace ℝ (Fin 2)),
      MvPolynomial.aeval (Sum.elim t (flatConfig x)) D_sym =
        ((stressMatrix (edgeStress H fun e ↦ ∑ e₀ : N_cols,
            t e₀ * MvPolynomial.aeval (flatConfig x) (v_poly e₀ e))).submatrix ρ γ).det := by
    intro t x
    dsimp only [D_sym]
    change (MvPolynomial.aeval (Sum.elim t (flatConfig x))).toRingHom _ = _
    rw [RingHom.map_det]
    congr 1
    have hω_eq : (fun u v ↦
        (MvPolynomial.aeval (Sum.elim t (flatConfig x))).toRingHom (ω_sym u v)) =
        edgeStress H (fun e ↦ ∑ e₀ : N_cols,
          t e₀ * MvPolynomial.aeval (flatConfig x) (v_poly e₀ e)) := by
      ext u v
      by_cases huv : H.Adj u v
      · simp only [ω_sym, huv, ↓reduceDIte, W_sym, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.aeval_rename,
          edgeStress]
        rfl
      · simp [ω_sym, huv, edgeStress]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    change ((stressMatrixRing ω_sym).map
      (MvPolynomial.aeval (Sum.elim t (flatConfig x))).toRingHom) (ρ i) (γ j) = _
    rw [map_stressMatrixRing, hω_eq, stressMatrixRing_eq_stressMatrix]
  have hD_q₀_ne : MvPolynomial.aeval (Sum.elim c₀ (flatConfig q₀)) D_sym ≠ 0 := by
    rw [hD_eval c₀ q₀]
    have hsame : edgeStress H (fun e ↦ ∑ e₀ : N_cols,
        c₀ e₀ * MvPolynomial.aeval (flatConfig q₀) (v_poly e₀ e)) = ω₀ := by
      rw [← hw₀_comb, hw₀_edge]
    rw [hsame]; exact hminor_ne
  have hD_sym_ne : D_sym ≠ 0 := fun h0 ↦ hD_q₀_ne (by rw [h0, map_zero])
  -- Specialize X := flatConfig p to obtain a nonzero polynomial Q_p : MvPolynomial N_cols ℝ
  let Q_sym : MvPolynomial N_cols (MvPolynomial (V × Fin 2) ℚ) :=
    MvPolynomial.sumAlgEquiv ℚ N_cols (V × Fin 2) D_sym
  have hQ_sym_ne : Q_sym ≠ 0 := fun h0 ↦
    hD_sym_ne ((MvPolynomial.sumAlgEquiv ℚ N_cols (V × Fin 2)).injective
      (by simpa [Q_sym] using h0))
  let Q_p : MvPolynomial N_cols ℝ :=
    MvPolynomial.map (MvPolynomial.aeval (flatConfig p)).toRingHom Q_sym
  have hQ_p_ne : Q_p ≠ 0 := by
    intro h0
    apply hQ_sym_ne
    apply MvPolynomial.ext
    intro m
    have hm : Q_p.coeff m = 0 := by rw [h0]; simp
    rw [MvPolynomial.coeff_map] at hm
    change MvPolynomial.aeval (flatConfig p) (Q_sym.coeff m) = 0 at hm
    rw [AddMonoidAlgebra.coeff_zero]
    exact algebraicIndependent_iff.mp hp (Q_sym.coeff m) hm
  have hQ_p_eval : ∀ t : N_cols → ℝ,
      MvPolynomial.eval t Q_p = MvPolynomial.aeval (Sum.elim t (flatConfig p)) D_sym := fun t ↦ by
    let φ₁ : MvPolynomial (N_cols ⊕ (V × Fin 2)) ℚ →+* ℝ :=
      (MvPolynomial.eval t).comp
        ((MvPolynomial.map (MvPolynomial.aeval (flatConfig p)).toRingHom).comp
          (MvPolynomial.sumAlgEquiv ℚ N_cols (V × Fin 2)).toRingHom)
    let φ₂ : MvPolynomial (N_cols ⊕ (V × Fin 2)) ℚ →+* ℝ :=
      (MvPolynomial.aeval (Sum.elim t (flatConfig p))).toRingHom
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro q; simp [φ₁, φ₂]
      · rintro (e₀ | x)
        · simp [φ₁, φ₂]
        · simp [φ₁, φ₂]
    exact congrArg (fun f : MvPolynomial (N_cols ⊕ (V × Fin 2)) ℚ →+* ℝ ↦ f D_sym) hφ
  -- Since ℝ is infinite and Q_p ≠ 0, there exists t₀ with Q_p(t₀) ≠ 0
  have hex : ∃ t₀ : N_cols → ℝ, MvPolynomial.eval t₀ Q_p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ_p_ne (MvPolynomial.funext fun t ↦ by rw [hall t, map_zero])
  obtain ⟨t₀, ht₀⟩ := hex
  let w_p : H.edgeSet → ℝ := fun e ↦
    ∑ e₀ : N_cols, t₀ e₀ * MvPolynomial.aeval (flatConfig p) (v_poly e₀ e)
  let ω_p : V → V → ℝ := edgeStress H w_p
  refine ⟨ω_p, ?_, ?_⟩
  · refine ⟨isFrameworkStress_edgeStress H w_p, fun v ↦ ?_⟩
    have hker_p : ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig p))) *ᵥ w_p = 0 := by
      have hw_eq : w_p = ∑ e₀ : N_cols,
          t₀ e₀ • (fun e ↦ MvPolynomial.aeval (flatConfig p) (v_poly e₀ e)) := by
        ext e; simp [w_p, Finset.sum_apply]
      rw [hw_eq, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun e₀ _ ↦ by
        rw [Matrix.mulVec_smul, hv_ker p hΔ_p_ne e₀, smul_zero]
    ext k
    have h0 := congr_fun hker_p (v, k)
    rw [aeval_eqMatrixPoly_mulVec H p w_p v k] at h0
    simpa [ω_p] using h0
  · have hdet_ne : ((stressMatrix ω_p).submatrix ρ γ).det ≠ 0 := by
      rw [← hD_eval t₀ p, ← hQ_p_eval t₀]; exact ht₀
    have hge : Fintype.card V - 3 ≤ (stressMatrix ω_p).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨ρ, γ, hdet_ne⟩
    have hω_eq_p : IsEquilibriumStress H p ω_p := by
      refine ⟨isFrameworkStress_edgeStress H w_p, fun v ↦ ?_⟩
      have hker_p : ((eqMatrixPoly H).map (MvPolynomial.aeval (flatConfig p))) *ᵥ w_p = 0 := by
        have hw_eq : w_p = ∑ e₀ : N_cols,
            t₀ e₀ • (fun e ↦ MvPolynomial.aeval (flatConfig p) (v_poly e₀ e)) := by
          ext e; simp [w_p, Finset.sum_apply]
        rw [hw_eq, Matrix.mulVec_sum]
        exact Finset.sum_eq_zero fun e₀ _ ↦ by
          rw [Matrix.mulVec_smul, hv_ker p hΔ_p_ne e₀, smul_zero]
      ext k
      have h0 := congr_fun hker_p (v, k)
      rw [aeval_eqMatrixPoly_mulVec H p w_p v k] at h0
      simpa [ω_p] using h0
    have hle := rank_stressMatrix_le_card_sub_succ (hp.affineSpan_eq_top hV) hω_eq_p
    omega

/-- Non-bridge edges carry an equilibrium stress with nonzero weight on that edge. -/
theorem exists_isEquilibriumStress_ne_zero_of_not_isRigidityBridge
    {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p) {a b : V} (hab : G.Adj a b)
    (hnb : ¬ G.IsRigidityBridge 2 s(a, b)) :
    ∃ η : V → V → ℝ, IsEquilibriumStress G p η ∧ η a b ≠ 0 := by
  classical
  let G' := G.deleteEdges {s(a, b)}
  have hle : G' ≤ G := G.deleteEdges_le _
  have hsub : equilibriumStressSubmodule G' p ≤ equilibriumStressSubmodule G p :=
    fun η hη ↦ ⟨hη.isFrameworkStress.mono hle, hη.sum_smul_sub_eq_zero⟩
  have he_mem : s(a, b) ∈ G.edgeSet := G.mem_edgeSet.mpr hab
  have hrk_eq : G'.rigidityRank 2 = G.rigidityRank 2 := by
    have heq := Matroid.deleteElem_rank_eq_of_not_isColoop (M := G.rigidityMatroid 2) hnb
    rw [← G.rigidityMatroid_deleteEdges_singleton 2 s(a, b), ← G.rigidityRank_def 2,
      ← G'.rigidityRank_def 2] at heq
    exact heq
  have hdimG := G.finrank_equilibriumStressSubmodule_add_rigidityRank_of_isGenericConfig hp
  have hdimG' := G'.finrank_equilibriumStressSubmodule_add_rigidityRank_of_isGenericConfig hp
  have hcard_del : Nat.card G'.edgeSet + 1 = Nat.card G.edgeSet := by
    have heq : G'.edgeFinset = G.edgeFinset.erase s(a, b) := by
      ext e; simp [G', SimpleGraph.edgeSet_deleteEdges, Finset.mem_erase, and_comm]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeSet, heq]
    exact Finset.card_erase_add_one (G.mem_edgeFinset.mpr he_mem)
  have hlt_dim : Module.finrank ℝ (equilibriumStressSubmodule G' p) <
      Module.finrank ℝ (equilibriumStressSubmodule G p) := by omega
  have hne : equilibriumStressSubmodule G' p ≠ equilibriumStressSubmodule G p := fun h ↦ by
    rw [h] at hlt_dim; exact lt_irrefl _ hlt_dim
  have hnot_le : ¬ equilibriumStressSubmodule G p ≤ equilibriumStressSubmodule G' p :=
    fun h ↦ hne (le_antisymm hsub h)
  rw [not_le_iff_exists_mem_notMem] at hnot_le
  obtain ⟨η, hηG, hηG'⟩ := hnot_le
  refine ⟨η, hηG, fun h0 ↦ hηG' ⟨⟨hηG.isFrameworkStress.symm, fun i j hij ↦ ?_⟩,
    hηG.sum_smul_sub_eq_zero⟩⟩
  by_cases hGij : G.Adj i j
  · have hsym : s(i, j) = s(a, b) := by
      by_contra hne_s
      exact hij (G.deleteEdges_adj.mpr ⟨hGij, hne_s⟩)
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0
    · rw [hηG.isFrameworkStress.symm]; exact h0
  · exact hηG.isFrameworkStress.eq_zero_of_not_adj hGij

/-- **Henneberg 1-extension stress-matrix rank propagation**: if `G` on `|V| ≥ 4` vertices is
generically infinitesimally rigid, `a, b, c` are pairwise distinct with `G.Adj a b` not a rigidity
bridge, and `(G, p)` admits an equilibrium stress of stress-matrix rank `|V| - 3`, then every
generic realization of `G.hennebergOneExt a b c` admits an equilibrium stress of stress-matrix
rank `|Option V| - 3`. -/
theorem exists_stressMatrix_rank_hennebergOneExt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hrig : IsInfinitesimallyRigid G p)
    {a b c : V} (hab : G.Adj a b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnb : ¬ G.IsRigidityBridge 2 s(a, b))
    (hω : ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).rank = Fintype.card V - 3)
    {p' : Option V → EuclideanSpace ℝ (Fin 2)} (hp' : IsGenericConfig p') :
    ∃ ω' : Option V → Option V → ℝ,
      IsEquilibriumStress (G.hennebergOneExt a b c) p' ω' ∧
      (stressMatrix ω').rank = Fintype.card (Option V) - 3 := by
  classical
  obtain ⟨ω, hω_eq, hω_rk⟩ := hω
  obtain ⟨η, hη_eq, hη_ab⟩ := exists_isEquilibriumStress_ne_zero_of_not_isRigidityBridge hp hab hnb
  -- Perturb ω to ω' = ω + t • η so that ω' a b ≠ 0 and rank(stressMatrix ω') = |V| - 3
  obtain ⟨ρ, γ, hminor_ne⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hω_rk.ge
  let M_poly : Matrix (Fin (Fintype.card V - 3)) (Fin (Fintype.card V - 3)) (Polynomial ℝ) :=
    Matrix.of fun i j ↦
      Polynomial.C (stressMatrix ω (ρ i) (γ j)) +
        Polynomial.C (stressMatrix η (ρ i) (γ j)) * Polynomial.X
  let P_det : Polynomial ℝ := M_poly.det
  have hP_eval : ∀ t : ℝ, P_det.eval t =
      ((stressMatrix (ω + t • η)).submatrix ρ γ).det := fun t ↦ by
    dsimp only [P_det]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, Matrix.of_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Matrix.submatrix_apply, stressMatrix_add, stressMatrix_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP_ne : P_det ≠ 0 := fun h0 ↦ hminor_ne (by
    have h := hP_eval 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at h
    exact h.symm)
  let bad : Set ℝ := {t : ℝ | P_det.eval t = 0} ∪ {-(ω a b) / η a b}
  have hbad_fin : bad.Finite :=
    ((Polynomial.finite_setOfPred_isRoot hP_ne).union (Set.finite_singleton _))
  obtain ⟨t, ht_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht_det : ((stressMatrix (ω + t • η)).submatrix ρ γ).det ≠ 0 := by
    rw [← hP_eval t]
    exact fun h ↦ ht_not.2 (Or.inl h)
  have ht_ab : (ω + t • η) a b ≠ 0 := by
    intro h0
    apply ht_not.2
    refine Or.inr ?_
    simp only [Set.mem_singleton_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    field_simp [hη_ab]
    linarith
  let ω1 : V → V → ℝ := ω + t • η
  have hω1_eq : IsEquilibriumStress G p ω1 :=
    (equilibriumStressSubmodule G p).add_mem hω_eq
      ((equilibriumStressSubmodule G p).smul_mem t hη_eq)
  have hω1_rk : (stressMatrix ω1).rank = Fintype.card V - 3 := by
    have hge : Fintype.card V - 3 ≤ (stressMatrix ω1).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨ρ, γ, ht_det⟩
    have hle := rank_stressMatrix_le_card_sub_succ (hp.affineSpan_eq_top (by omega)) hω1_eq
    omega
  -- Place `none` at the midpoint of `p a` and `p b`
  let q₀ : Option V → EuclideanSpace ℝ (Fin 2) :=
    extendConfig p (AffineMap.lineMap (p a) (p b) (1 / 2 : ℝ))
  have hnc : ¬ Collinear ℝ ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    let s : Finset V := {a, b, c}
    have hs_card : s.card = 3 := by
      simp [s, hab.ne, hac, hbc]
    have haff : AffineIndependent ℝ (fun x : s ↦ p x.val) :=
      hp.inGeneralPosition s (by omega)
    have hspan_top : affineSpan ℝ (Set.range (fun x : s ↦ p x.val)) = ⊤ := by
      have hcard : Fintype.card s =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by
        simp [hs_card]
      exact haff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard
    have hrange : Set.range (fun x : s ↦ p x.val) =
        ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp only [Set.mem_range, Subtype.exists, Finset.mem_insert, Finset.mem_singleton, s,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
    rw [hrange] at hspan_top
    have hdim := hcol.finrank_le_one
    rw [← direction_affineSpan, hspan_top, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin] at hdim
    omega
  have hq₀_rig : IsInfinitesimallyRigid (G.hennebergOneExt a b c) q₀ :=
    hrig.hennebergOneExt_lineMap_of_not_collinear a b c (by norm_num) (by norm_num) hnc
  have hq₀_aff : affineSpan ℝ (Set.range q₀) = ⊤ := by
    have hsub : Set.range p ⊆ Set.range q₀ := by
      rintro x ⟨i, rfl⟩; exact ⟨some i, rfl⟩
    exact eq_top_iff.mpr ((hp.affineSpan_eq_top (by omega)) ▸ affineSpan_mono ℝ hsub)
  -- Construct explicit equilibrium stress ω₀ on (G.hennebergOneExt a b c, q₀)
  let lam : ℝ := ω1 a b
  have hlam_ne : lam ≠ 0 := ht_ab
  let ω₀ : Option V → Option V → ℝ := fun x y ↦
    match x, y with
    | none, none => 0
    | none, some v => if v = a ∨ v = b then 2 * lam else 0
    | some u, none => if u = a ∨ u = b then 2 * lam else 0
    | some u, some v => if s(u, v) = s(a, b) then 0 else ω1 u v
  have hω₀_fs : IsFrameworkStress (G.hennebergOneExt a b c) ω₀ := by
    refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with
      | none => cases y <;> rfl
      | some u =>
        cases y with
        | none => rfl
        | some v =>
          simp only [ω₀]
          by_cases h : s(u, v) = s(a, b)
          · have h' : s(v, u) = s(a, b) := Sym2.eq_swap.trans h
            simp [h, h']
          · have h' : s(v, u) ≠ s(a, b) := fun hs ↦ h (Sym2.eq_swap.trans hs)
            simp [h, h', hω1_eq.isFrameworkStress.symm]
    · cases x with
      | none =>
        cases y with
        | none => rfl
        | some v =>
          have hnv : ¬ (v = a ∨ v = b) := fun h ↦ hxy (by
            rcases h with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl))
          simp [ω₀, hnv]
      | some u =>
        cases y with
        | none =>
          have hnu : ¬ (u = a ∨ u = b) := fun h ↦ hxy (by
            rcases h with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl))
          simp [ω₀, hnu]
        | some v =>
          simp only [SimpleGraph.hennebergOneExt_adj_some_some, not_and_or, not_not] at hxy
          rcases hxy with hna | hsym
          · simp only [ω₀]; split_ifs
            · rfl
            · exact hω1_eq.isFrameworkStress.eq_zero_of_not_adj hna
          · simp only [ω₀, hsym, ↓reduceIte]
  have hmid : q₀ none = (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b := by
    simp only [q₀, extendConfig_none, AffineMap.lineMap_apply_module]
    norm_num
  have hω₀_eq : IsEquilibriumStress (G.hennebergOneExt a b c) q₀ ω₀ := by
    refine ⟨hω₀_fs, fun x ↦ ?_⟩
    cases x with
    | none =>
      rw [Fintype.sum_option]
      simp only [ω₀, zero_smul, zero_add]
      have hsupp : ∀ v : V, v ∉ ({a, b} : Finset V) →
          (if v = a ∨ v = b then 2 * lam else 0) • (q₀ none - q₀ (some v)) = 0 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V))
        (fun v _ hv ↦ hsupp v hv)]
      rw [Finset.sum_pair hab.ne]
      simp only [true_or, or_true, ↓reduceIte, hmid]
      change (2 * lam) • ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b - p a) +
        (2 * lam) • ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b - p b) = 0
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul]; ring
    | some u =>
      rw [Fintype.sum_option]
      have hbase := hω1_eq.sum_smul_sub_eq_zero u
      by_cases hua : u = a
      · rcases hua with rfl
        have hsum_some : ∑ v : V, ω₀ (some u) (some v) • (q₀ (some u) - q₀ (some v)) =
            (∑ v : V, ω1 u v • (p u - p v)) - lam • (p u - p b) := by
          rw [eq_sub_iff_add_eq]
          have h1 := Finset.add_sum_erase Finset.univ
            (fun v : V ↦ ω1 u v • (p u - p v)) (Finset.mem_univ b)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun v : V ↦ ω₀ (some u) (some v) • (q₀ (some u) - q₀ (some v))) (Finset.mem_univ b)
          have h0 : ω₀ (some u) (some b) = 0 := by simp [ω₀]
          rw [h0, zero_smul, zero_add] at h2
          rw [← h1, ← h2, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvb : v ≠ b := Finset.ne_of_mem_erase hv
          have hne : s(u, v) ≠ s(u, b) := by
            intro hs
            rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact hvb rfl
            · exact hab.ne h1
          simp only [ω₀, hne, ↓reduceIte, q₀, extendConfig_some]
        rw [hsum_some, hbase, zero_sub]
        simp only [ω₀, true_or, ↓reduceIte, hmid]
        change (2 * lam) • (p u - ((1 / 2 : ℝ) • p u + (1 / 2 : ℝ) • p b)) +
          -(lam • (p u - p b)) = 0
        ext k; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]; ring
      · by_cases hub : u = b
        · rcases hub with rfl
          have hsum_some : ∑ v : V, ω₀ (some u) (some v) • (q₀ (some u) - q₀ (some v)) =
              (∑ v : V, ω1 u v • (p u - p v)) - lam • (p u - p a) := by
            rw [eq_sub_iff_add_eq]
            have h1 := Finset.add_sum_erase Finset.univ
              (fun v : V ↦ ω1 u v • (p u - p v)) (Finset.mem_univ a)
            have h2 := Finset.add_sum_erase Finset.univ
              (fun v : V ↦ ω₀ (some u) (some v) • (q₀ (some u) - q₀ (some v))) (Finset.mem_univ a)
            have h0 : ω₀ (some u) (some a) = 0 := by
              simp only [ω₀, Sym2.eq_swap, ↓reduceIte]
            rw [h0, zero_smul, zero_add] at h2
            rw [← h1, ← h2, add_comm]
            have hsym : ω1 u a = lam := hω1_eq.isFrameworkStress.symm u a
            rw [hsym]
            congr 1
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hva : v ≠ a := Finset.ne_of_mem_erase hv
            have hne : s(u, v) ≠ s(a, u) := by
              intro hs
              rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hab.ne h1.symm
              · exact hva h2
            simp only [ω₀, hne, ↓reduceIte, q₀, extendConfig_some]
          rw [hsum_some, hbase, zero_sub]
          simp only [ω₀, or_true, ↓reduceIte, hmid]
          change (2 * lam) • (p u - ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p u)) +
            -(lam • (p u - p a)) = 0
          ext k; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
            PiLp.zero_apply, smul_eq_mul]; ring
        · simp only [ω₀, hua, hub, or_self, ↓reduceIte, zero_smul, zero_add]
          have hsum_some : ∑ v : V, ω₀ (some u) (some v) • (q₀ (some u) - q₀ (some v)) =
              ∑ v : V, ω1 u v • (p u - p v) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hne : s(u, v) ≠ s(a, b) := by
              intro hs
              rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hua rfl
              · exact hub rfl
            simp only [ω₀, hne, ↓reduceIte, q₀, extendConfig_some]
          rw [hsum_some, hbase]
  -- Compute rank(Ω₀) = |Option V| - 3 via congruence L * Ω₀ * Lᵀ = blockDiag(4*lam, Ω1)
  let L : Matrix (Option V) (Option V) ℝ := Matrix.of fun x y ↦
    match x, y with
    | none, none => 1
    | none, some _ => 0
    | some u, none => if u = a ∨ u = b then (1 / 2 : ℝ) else 0
    | some u, some v => if u = v then 1 else 0
  let Linv : Matrix (Option V) (Option V) ℝ := Matrix.of fun x y ↦
    match x, y with
    | none, none => 1
    | none, some _ => 0
    | some u, none => if u = a ∨ u = b then -(1 / 2 : ℝ) else 0
    | some u, some v => if u = v then 1 else 0
  have hLLinv : L * Linv = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Fintype.sum_option, L, Linv, Matrix.of_apply, Matrix.one_apply]
    cases x <;> cases y
    · simp
    · simp
    · rename_i u
      simp only [mul_one, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, reduceCtorEq]
      split_ifs <;> ring
    · rename_i u v
      simp only [mul_zero, zero_add, Option.some.injEq, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hLinvL : Linv * L = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Fintype.sum_option, L, Linv, Matrix.of_apply, Matrix.one_apply]
    cases x <;> cases y
    · simp
    · simp
    · rename_i u
      simp only [mul_one, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, reduceCtorEq]
      split_ifs <;> ring
    · rename_i u v
      simp only [mul_zero, zero_add, Option.some.injEq, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let Ω₀ := stressMatrix ω₀
  let Ω1 := stressMatrix ω1
  have hΩ₀_nn : Ω₀ none none = 4 * lam := by
    dsimp only [Ω₀]
    rw [stressMatrix_apply_diag_of_diag_zero (hω₀_fs.diag_eq_zero none), Fintype.sum_option]
    simp only [ω₀, zero_add]
    have hsupp : ∀ v : V, v ∉ ({a, b} : Finset V) → (if v = a ∨ v = b then 2 * lam else 0) = 0 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) (fun v _ hv ↦ hsupp v hv),
      Finset.sum_pair hab.ne]
    simp only [true_or, or_true, ↓reduceIte]; ring
  have hΩ₀_ns : ∀ v : V, Ω₀ none (some v) = if v = a ∨ v = b then -(2 * lam) else 0 := fun v ↦ by
    dsimp only [Ω₀]
    rw [stressMatrix_apply_of_ne ω₀ (by simp)]
    simp only [ω₀]; split_ifs <;> ring
  have hΩ₀_sn : ∀ u : V, Ω₀ (some u) none = if u = a ∨ u = b then -(2 * lam) else 0 := fun u ↦ by
    dsimp only [Ω₀]
    rw [stressMatrix_apply_of_ne ω₀ (by simp)]
    simp only [ω₀]; split_ifs <;> ring
  have hΩ₀_ss : ∀ u v : V, Ω₀ (some u) (some v) =
      Ω1 u v + (if (u = a ∨ u = b) ∧ (v = a ∨ v = b) then lam else 0) := fun u v ↦ by
    dsimp only [Ω₀, Ω1]
    by_cases huv : u = v
    · subst huv
      rw [stressMatrix_apply_diag_of_diag_zero (hω₀_fs.diag_eq_zero (some u)),
        stressMatrix_apply_diag_of_diag_zero (hω1_eq.isFrameworkStress.diag_eq_zero u),
        Fintype.sum_option]
      by_cases hua : u = a
      · rcases hua with rfl
        simp only [ω₀, true_or, and_self, ↓reduceIte]
        have h1 := Finset.add_sum_erase Finset.univ (fun k : V ↦ ω1 u k) (Finset.mem_univ b)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun k : V ↦ if s(u, k) = s(u, b) then (0 : ℝ) else ω1 u k) (Finset.mem_univ b)
        simp only [↓reduceIte, zero_add] at h2
        have hsame : ∑ k ∈ Finset.univ.erase b,
            (if s(u, k) = s(u, b) then (0 : ℝ) else ω1 u k) =
            ∑ k ∈ Finset.univ.erase b, ω1 u k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : s(u, k) ≠ s(u, b) := by
            intro hs
            rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Finset.ne_of_mem_erase hk rfl
            · exact hab.ne h1
          simp [hne]
        rw [← h2, hsame, ← h1]; dsimp only [lam]; ring
      · by_cases hub : u = b
        · rcases hub with rfl
          simp only [ω₀, or_true, and_self, ↓reduceIte]
          have h1 := Finset.add_sum_erase Finset.univ (fun k : V ↦ ω1 u k) (Finset.mem_univ a)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun k : V ↦ if s(u, k) = s(a, u) then (0 : ℝ) else ω1 u k) (Finset.mem_univ a)
          simp only [Sym2.eq_swap, ↓reduceIte, zero_add] at h2
          have hsame : ∑ k ∈ Finset.univ.erase a,
              (if s(u, k) = s(a, u) then (0 : ℝ) else ω1 u k) =
              ∑ k ∈ Finset.univ.erase a, ω1 u k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hne : s(u, k) ≠ s(a, u) := by
              intro hs
              rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, rfl⟩
              · exact hab.ne h1.symm
              · exact Finset.ne_of_mem_erase hk rfl
            simp [hne]
          rw [← h2, hsame, ← h1, hω1_eq.isFrameworkStress.symm u a]; dsimp only [lam]; ring
        · simp only [ω₀, hua, hub, or_self, and_self, ↓reduceIte, zero_add, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hne : s(u, k) ≠ s(a, b) := by
            intro hs
            rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hua rfl
            · exact hub rfl
          simp [hne]
    · have hne_opt : (some u : Option V) ≠ some v := fun h ↦ huv (Option.some.inj h)
      rw [stressMatrix_apply_of_ne ω₀ hne_opt, stressMatrix_apply_of_ne ω1 huv]
      by_cases hsym : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; simp [ω₀, lam]
        · rw [h1, h2]
          simp only [ω₀, Sym2.eq_swap, ↓reduceIte, or_true, true_or, and_self, lam,
            hω1_eq.isFrameworkStress.symm b a]
          ring
      · have hnot : ¬ ((u = a ∨ u = b) ∧ (v = a ∨ v = b)) := by
          rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact huv rfl
          · exact hsym rfl
          · exact hsym Sym2.eq_swap
          · exact huv rfl
        simp only [ω₀, hsym, hnot, ↓reduceIte, add_zero]
  let M : Matrix (Option V) (Option V) ℝ := L * Ω₀ * Lᵀ
  have hM_nn : M none none = 4 * lam := by
    simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, L, Matrix.of_apply,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, mul_one, mul_zero, hΩ₀_nn]
  have hM_ns : ∀ v : V, M none (some v) = 0 := fun v ↦ by
    simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, L, Matrix.of_apply,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hΩ₀_nn, hΩ₀_ns]
    split_ifs <;> ring
  have hM_sn : ∀ u : V, M (some u) none = 0 := fun u ↦ by
    simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, L, Matrix.of_apply,
      mul_one, mul_zero, Finset.sum_const_zero, add_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hΩ₀_nn, hΩ₀_sn]
    split_ifs <;> ring
  have hM_ss : ∀ u v : V, M (some u) (some v) = Ω1 u v := fun u v ↦ by
    simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, L, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hΩ₀_nn, hΩ₀_ns, hΩ₀_sn, hΩ₀_ss]
    by_cases hu : u = a ∨ u = b <;> by_cases hv : v = a ∨ v = b <;> simp [hu, hv]; ring
  -- Extend the (n-3)×(n-3) minor of Ω1 to an (n-2)×(n-2) minor of M
  let k_rank : ℕ := Fintype.card V - 3
  have hk_eq : k_rank + 1 = Fintype.card (Option V) - 3 := by
    simp only [k_rank, Fintype.card_option]; omega
  let ρ' : Fin (k_rank + 1) ↪ Option V :=
    ⟨Fin.cases none (fun i ↦ some (ρ i)), fun i j h ↦ by
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => simp at h
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at h
        | succ j =>
          simp only [Fin.cases_succ, Option.some.injEq] at h
          exact congrArg Fin.succ (ρ.injective h)⟩
  let γ' : Fin (k_rank + 1) ↪ Option V :=
    ⟨Fin.cases none (fun j ↦ some (γ j)), fun i j h ↦ by
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => simp at h
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at h
        | succ j =>
          simp only [Fin.cases_succ, Option.some.injEq] at h
          exact congrArg Fin.succ (γ.injective h)⟩
  have hρ0 : ρ' 0 = none := rfl
  have hρs : ∀ i : Fin k_rank, ρ' i.succ = some (ρ i) := fun _ ↦ rfl
  have hγ0 : γ' 0 = none := rfl
  have hγs : ∀ j : Fin k_rank, γ' j.succ = some (γ j) := fun _ ↦ rfl
  have hdet_M : (M.submatrix ρ' γ').det ≠ 0 := by
    rw [Matrix.det_succ_row_zero]
    rw [Fin.sum_univ_succ]
    have h0 : (M.submatrix ρ' γ') 0 0 = 4 * lam := by
      simp only [Matrix.submatrix_apply, hρ0, hγ0, hM_nn]
    have hrest : ∑ i : Fin k_rank,
        (-1 : ℝ) ^ (i.succ : ℕ) * (M.submatrix ρ' γ') 0 i.succ *
          ((M.submatrix ρ' γ').submatrix Fin.succ i.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hz : (M.submatrix ρ' γ') 0 i.succ = 0 := by
        simp only [Matrix.submatrix_apply, hρ0, hγs, hM_ns]
      rw [hz, mul_zero, zero_mul]
    have hsub : (M.submatrix ρ' γ').submatrix Fin.succ (0 : Fin (k_rank + 1)).succAbove =
        Ω1.submatrix ρ γ := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hρs, hγs, hM_ss]
    rw [h0, hrest, add_zero, hsub]
    simp only [Fin.val_zero, pow_zero, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hlam_ne) ht_det
  have hM_ge : Fintype.card (Option V) - 3 ≤ M.rank := by
    rw [← hk_eq]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨ρ', γ', hdet_M⟩
  have hΩ₀_ge : Fintype.card (Option V) - 3 ≤ Ω₀.rank := by
    have h1 : M.rank ≤ (L * Ω₀).rank := Matrix.rank_mul_le_left _ _
    have h2 : (L * Ω₀).rank ≤ Ω₀.rank := Matrix.rank_mul_le_right _ _
    omega
  have hΩ₀_le : Ω₀.rank ≤ Fintype.card (Option V) - 3 :=
    rank_stressMatrix_le_card_sub_succ hq₀_aff hω₀_eq
  have hΩ₀_rk : (stressMatrix ω₀).rank = Fintype.card (Option V) - 3 := by
    dsimp only [Ω₀] at hΩ₀_ge hΩ₀_le; omega
  -- Transfer the maximal-rank equilibrium stress to any generic p'
  exact exists_stressMatrix_rank_generic_of_exists (by simp; omega) hq₀_aff hq₀_rig
    ⟨ω₀, hω₀_eq, hΩ₀_rk⟩ hp'

end StressRankPropagation

end EuclideanGeometry
