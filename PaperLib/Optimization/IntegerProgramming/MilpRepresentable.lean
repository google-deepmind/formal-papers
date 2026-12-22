module

public import PaperLib.Optimization.IntegerProgramming.RealPolyhedra

import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.ConstraintStability
import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.QuadraticValue

/-!
# MILP-Representable Sets, Finite Linear Attainment, and Parametric Semicontinuity

This module builds the canonical theory of mixed-integer linear programming representable sets
(`Optimization.IsMilpRepresentable`) on top of
`PaperLib.Optimization.IntegerProgramming.RealPolyhedra` (which it re-exports), establishing
universal finite linear attainment, algebraic/geometric constructors and closure rules,
extended-real parametric lower semicontinuity under rational constraint matrices, the boundedness
bridge to finite unions of real polyhedra, and concrete non-vacuity and sharpness witnesses.

## Main declarations

- **MILP-representable sets**: `Optimization.IsMilpRepresentable`,
  `Optimization.isMilpRepresentable_def`, `Optimization.isMilpRepresentable_iff`.
- **Universal finite linear attainment**:
  `Optimization.IsMilpRepresentable.exists_finset_isLeast_dotProduct`,
  `Optimization.IsMilpRepresentable.exists_finset_sInf_eq_inf'`.
- **Constructors and closure**: `Optimization.isMilpRepresentable_empty`,
  `Optimization.isMilpRepresentable_univ`, `Optimization.isMilpRepresentable_halfspacePolyhedron`,
  `Optimization.isMilpRepresentable_mixedIntFeasibleSet`, `Optimization.isMilpRepresentable_Icc`,
  `Optimization.isMilpRepresentable_singleton`, `Optimization.isMilpRepresentable_nonnegOrthant`,
  `Optimization.isMilpRepresentable_unitCube`, `Optimization.isMilpRepresentable_binaryCube`,
  `Optimization.IsMilpRepresentable.inter_halfspacePolyhedron`,
  `Optimization.IsMilpRepresentable.inter`, `Optimization.IsMilpRepresentable.prod_sum`,
  `Optimization.IsMilpRepresentable.prod_unitCube`.
- **Parametric MILP extended-real lower semicontinuity**:
  `Optimization.isOpen_setOf_lt_sInf_dotProduct_mixedIntFeasibleSet`,
  `Optimization.lowerSemicontinuous_sInf_dotProduct_mixedIntFeasibleSet_ereal`.
- **Bridge to finite unions of real polyhedra**:
  `Optimization.IsMilpRepresentable.isFiniteUnionPolyhedra_of_isBounded`.
- **Non-vacuity and separation witnesses**:
  `Optimization.exists_nontrivial_isMilpRepresentable_nonConvex_fin_two`,
  `Optimization.not_isMilpRepresentable_pi_Ioo_zero_one_fin_two`,
  `Optimization.not_isFiniteUnionPolyhedra_intPoints_fin_one`,
  `Optimization.exists_nontrivial_isMilpRepresentable_separation_fin_two`.

## References

* Anirudh Subramanyam, *A Lagrangian Dual Method for Two-Stage Robust Optimization with Binary
  Uncertainties*, arXiv:2112.13138 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix Pointwise

namespace Optimization

open PaperLib.Optimization
open PaperLib.Matrix (IsRational)

/-! ### 1. MILP-Representable Sets -/

section MilpRepresentable

/-- A subset `S ⊆ n → ℝ` (`[Fintype n]`) is **MILP-representable** if it is the coordinate
projection onto `n` of a mixed-integer linear feasible set defined by a rational matrix
`A : Matrix (Fin r) (n ⊕ Fin p ⊕ Fin q) ℝ` (`IsRational A`) and arbitrary real right-hand side
`b : Fin r → ℝ`, with continuous auxiliary variables `Fin p` and integer auxiliary variables
`Fin q`. -/
def IsMilpRepresentable {n : Type*} [Fintype n] (S : Set (n → ℝ)) : Prop :=
  ∃ (p q r : ℕ) (A : Matrix (Fin r) (n ⊕ Fin p ⊕ Fin q) ℝ) (b : Fin r → ℝ),
    IsRational A ∧
    S = (fun w : (n ⊕ Fin p ⊕ Fin q) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
      mixedIntFeasibleSet A (Set.range (Sum.inr ∘ Sum.inr)) b

/-- Definitional equality for `Optimization.IsMilpRepresentable`. -/
lemma isMilpRepresentable_def {n : Type*} [Fintype n] (S : Set (n → ℝ)) :
    IsMilpRepresentable S =
      (∃ (p q r : ℕ) (A : Matrix (Fin r) (n ⊕ Fin p ⊕ Fin q) ℝ) (b : Fin r → ℝ),
        IsRational A ∧
        S = (fun w : (n ⊕ Fin p ⊕ Fin q) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
          mixedIntFeasibleSet A (Set.range (Sum.inr ∘ Sum.inr)) b) :=
  rfl

/-- Unfolding equivalence for `Optimization.IsMilpRepresentable`. -/
@[simp]
lemma isMilpRepresentable_iff {n : Type*} [Fintype n] {S : Set (n → ℝ)} :
    IsMilpRepresentable S ↔
      ∃ (p q r : ℕ) (A : Matrix (Fin r) (n ⊕ Fin p ⊕ Fin q) ℝ) (b : Fin r → ℝ),
        IsRational A ∧
        S = (fun w : (n ⊕ Fin p ⊕ Fin q) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
          mixedIntFeasibleSet A (Set.range (Sum.inr ∘ Sum.inr)) b :=
  Iff.rfl

private lemma isMilpRepresentable_of_finite_index {n ι₁ ι₂ κ : Type*} [Fintype n]
    [Fintype ι₁] [Fintype ι₂] [Finite κ]
    {A : Matrix κ (n ⊕ ι₁ ⊕ ι₂) ℝ} (hA : IsRational A) (b : κ → ℝ) :
    IsMilpRepresentable
      ((fun w : (n ⊕ ι₁ ⊕ ι₂) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A (Set.range (Sum.inr ∘ Sum.inr)) b) := by
  classical
  let _ := Fintype.ofFinite κ
  obtain ⟨p, ⟨e₁⟩⟩ := Finite.exists_equiv_fin ι₁
  obtain ⟨q, ⟨e₂⟩⟩ := Finite.exists_equiv_fin ι₂
  obtain ⟨r, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  let eCol : n ⊕ Fin p ⊕ Fin q ≃ n ⊕ ι₁ ⊕ ι₂ :=
    Equiv.sumCongr (Equiv.refl n) (Equiv.sumCongr e₁.symm e₂.symm)
  let A' : Matrix (Fin r) (n ⊕ Fin p ⊕ Fin q) ℝ := A.submatrix eκ.symm eCol
  refine ⟨p, q, r, A', b ∘ eκ.symm, hA.submatrix eκ.symm eCol, ?_⟩
  ext x
  simp only [Set.mem_image, mem_mixedIntFeasibleSet_iff]
  constructor
  · rintro ⟨w, ⟨hw_Ax, hw_int⟩, rfl⟩
    refine ⟨w ∘ eCol, ⟨fun i ↦ ?_, fun idx hidx ↦ ?_⟩, rfl⟩
    · have hrow : (A' *ᵥ (w ∘ eCol)) i = (A *ᵥ w) (eκ.symm i) := by
        simp only [A', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        exact Equiv.sum_comp eCol fun j ↦ A (eκ.symm i) j * w j
      rw [hrow]; exact hw_Ax (eκ.symm i)
    · rcases hidx with ⟨k, rfl⟩
      exact hw_int (Sum.inr (Sum.inr (e₂.symm k))) ⟨e₂.symm k, rfl⟩
  · rintro ⟨w', ⟨hw'_Ax, hw'_int⟩, rfl⟩
    refine ⟨w' ∘ eCol.symm, ⟨fun i ↦ ?_, fun idx hidx ↦ ?_⟩, rfl⟩
    · have hrow : (A *ᵥ (w' ∘ eCol.symm)) i = (A' *ᵥ w') (eκ i) := by
        simp only [A', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        have hcomp := Equiv.sum_comp eCol fun j ↦ A i j * w' (eCol.symm j)
        simpa using hcomp.symm
      rw [hrow]; simpa using hw'_Ax (eκ i)
    · rcases hidx with ⟨j₂, rfl⟩
      have hj₂ : (Sum.inr (Sum.inr (e₂ j₂)) : n ⊕ Fin p ⊕ Fin q) ∈ Set.range (Sum.inr ∘ Sum.inr) :=
        ⟨e₂ j₂, rfl⟩
      simpa [eCol] using hw'_int _ hj₂

private lemma fixedIntSlice_iff {n : Type*} [Fintype n] [DecidableEq n] {p q r : ℕ}
    (A : Matrix (Fin r) (n ⊕ Fin p ⊕ Fin q) ℝ) (b : Fin r → ℝ) (z₀ : Fin q → ℤ)
    (w : (n ⊕ Fin p ⊕ Fin q) → ℝ) :
    let Az : Matrix (Fin r ⊕ Fin q ⊕ Fin q) (n ⊕ Fin p ⊕ Fin q) ℝ := Matrix.of fun row col ↦
      match row with
      | Sum.inl i => A i col
      | Sum.inr (Sum.inl j) => if col = Sum.inr (Sum.inr j) then 1 else 0
      | Sum.inr (Sum.inr j) => if col = Sum.inr (Sum.inr j) then -1 else 0
    let bz : Fin r ⊕ Fin q ⊕ Fin q → ℝ := fun row ↦
      match row with
      | Sum.inl i => b i
      | Sum.inr (Sum.inl j) => (z₀ j : ℝ)
      | Sum.inr (Sum.inr j) => -(z₀ j : ℝ)
    w ∈ Az.halfspacePolyhedron bz ↔
      w ∈ mixedIntFeasibleSet A (Set.range (Sum.inr ∘ Sum.inr)) b ∧
        ∀ j : Fin q, w (Sum.inr (Sum.inr j)) = (z₀ j : ℝ) := by
  dsimp only
  have hpos (j : Fin q) :
      (∑ col : n ⊕ Fin p ⊕ Fin q, (if col = Sum.inr (Sum.inr j) then (1 : ℝ) else 0) * w col) =
        w (Sum.inr (Sum.inr j)) := by simp
  have hneg (j : Fin q) :
      (∑ col : n ⊕ Fin p ⊕ Fin q, (if col = Sum.inr (Sum.inr j) then (-1 : ℝ) else 0) * w col) =
        -w (Sum.inr (Sum.inr j)) := by simp
  rw [Matrix.mem_halfspacePolyhedron_iff, mem_mixedIntFeasibleSet_iff]
  constructor
  · intro hAz
    have hA_le : A *ᵥ w ≤ b := fun i ↦ by simpa [Matrix.mulVec, dotProduct] using hAz (Sum.inl i)
    have heq (j : Fin q) : w (Sum.inr (Sum.inr j)) = (z₀ j : ℝ) := by
      have h1 : w (Sum.inr (Sum.inr j)) ≤ (z₀ j : ℝ) := by
        simpa [Matrix.mulVec, dotProduct, hpos j] using hAz (Sum.inr (Sum.inl j))
      have h2 : -w (Sum.inr (Sum.inr j)) ≤ -(z₀ j : ℝ) := by
        simpa [Matrix.mulVec, dotProduct, hneg j] using hAz (Sum.inr (Sum.inr j))
      linarith
    refine ⟨⟨hA_le, ?_⟩, heq⟩
    rintro _ ⟨j, rfl⟩
    exact ⟨z₀ j, (heq j).symm⟩
  · rintro ⟨⟨hA_le, _⟩, heq⟩ row
    rcases row with i | j | j
    · simpa [Matrix.mulVec, dotProduct] using hA_le i
    · simp [Matrix.mulVec, dotProduct, heq j]
    · simp [Matrix.mulVec, dotProduct, heq j]

private lemma dotProduct_mem_convexHull_bounds' {n : Type*} [Fintype n]
    {V : Finset (n → ℝ)} (hV : V.Nonempty) (c : n → ℝ) {x : n → ℝ}
    (hx : x ∈ convexHull ℝ (V : Set (n → ℝ))) :
    ∃ v ∈ V, c ⬝ᵥ v ≤ c ⬝ᵥ x := by
  obtain ⟨v₀, hv₀, hv₀_min⟩ := V.exists_min_image (fun v ↦ c ⬝ᵥ v) hV
  refine ⟨v₀, hv₀, ?_⟩
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hx
  have hcx : c ⬝ᵥ x = ∑ v ∈ V, w v * (c ⬝ᵥ v) := by
    rw [← hw_eq, dotProduct_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  rw [hcx]
  calc c ⬝ᵥ v₀ = ∑ v ∈ V, w v * (c ⬝ᵥ v₀) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ v ∈ V, w v * (c ⬝ᵥ v) :=
      Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hv₀_min v hv) (hw_nn v hv)

/-- **Universal finite linear attainment for MILP-representable sets.** Any nonempty
MILP-representable set `S ⊆ n → ℝ` admits a single nonempty finite subset `V ⊆ S` such that
for **every** `c : n → ℝ` with `BddBelow ((c ⬝ᵥ ·) '' S)`, the linear functional `c ⬝ᵥ ·`
attains its global minimum on `S` at some point of `V`. -/
theorem IsMilpRepresentable.exists_finset_isLeast_dotProduct {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hS : IsMilpRepresentable S) (hne : S.Nonempty) :
    ∃ V : Finset (n → ℝ),
      V.Nonempty ∧
      (V : Set (n → ℝ)) ⊆ S ∧
      ∀ c : n → ℝ, BddBelow ((c ⬝ᵥ ·) '' S) →
        ∃ v ∈ V, IsLeast ((c ⬝ᵥ ·) '' S) (c ⬝ᵥ v) := by
  classical
  rcases hS with ⟨p, q, r, A, b, hA, rfl⟩
  let π : ((n ⊕ Fin p ⊕ Fin q) → ℝ) → (n → ℝ) := fun w i ↦ w (Sum.inl i)
  let I : Set (n ⊕ Fin p ⊕ Fin q) := Set.range (Sum.inr ∘ Sum.inr)
  let F : Set ((n ⊕ Fin p ⊕ Fin q) → ℝ) := mixedIntFeasibleSet A I b
  let F₀ : Set ((n ⊕ Fin p ⊕ Fin q) → ℝ) := mixedIntFeasibleSet A I 0
  have hFne : F.Nonempty := by obtain ⟨_, ⟨w, hw, rfl⟩⟩ := hne; exact ⟨w, hw⟩
  obtain ⟨C₀, C₁, _, _, hdecomp⟩ := exists_bounded_add_zero_of_isRational hA I
  let R : ℝ := C₀ + C₁ * ‖b‖
  let M_int : ℤ := ⌈R⌉
  let I_box : Finset (Fin q → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-M_int) M_int
  let Az : Matrix (Fin r ⊕ Fin q ⊕ Fin q) (n ⊕ Fin p ⊕ Fin q) ℝ := Matrix.of fun row col ↦
    match row with
    | Sum.inl i => A i col
    | Sum.inr (Sum.inl j) => if col = Sum.inr (Sum.inr j) then 1 else 0
    | Sum.inr (Sum.inr j) => if col = Sum.inr (Sum.inr j) then -1 else 0
  let bz (z₀ : Fin q → ℤ) : Fin r ⊕ Fin q ⊕ Fin q → ℝ := fun row ↦
    match row with
    | Sum.inl i => b i
    | Sum.inr (Sum.inl j) => (z₀ j : ℝ)
    | Sum.inr (Sum.inr j) => -(z₀ j : ℝ)
  have hK_int : ∀ k ∈ F, ‖k‖ ≤ R →
      ∃ z₀ ∈ I_box, k ∈ Az.halfspacePolyhedron (bz z₀) := fun k hk hk_norm ↦ by
    choose z hz using fun j : Fin q ↦ hk.2 (Sum.inr (Sum.inr j)) ⟨j, rfl⟩
    refine ⟨z, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_,
      (fixedIntSlice_iff A b z k).mpr ⟨hk, fun j ↦ (hz j).symm⟩⟩
    have hpi : |k (Sum.inr (Sum.inr j))| ≤ ‖k‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm k (Sum.inr (Sum.inr j))
    have hz_abs : |(z j : ℝ)| ≤ (M_int : ℝ) := by
      simpa [hz j] using (hpi.trans hk_norm).trans (Int.le_ceil R)
    exact ⟨by exact_mod_cast (abs_le.mp hz_abs).1, by exact_mod_cast (abs_le.mp hz_abs).2⟩
  let I_feas : Finset (Fin q → ℤ) := I_box.filter fun z₀ ↦ (Az.halfspacePolyhedron (bz z₀)).Nonempty
  have hV_slice : ∀ z₀ : Fin q → ℤ, ∃ Vz : Finset ((n ⊕ Fin p ⊕ Fin q) → ℝ),
      ((Az.halfspacePolyhedron (bz z₀)).Nonempty →
        Vz.Nonempty ∧ (Vz : Set _) ⊆ Az.halfspacePolyhedron (bz z₀) ∧
          Az.halfspacePolyhedron (bz z₀) =
            convexHull ℝ (Vz : Set _) + Az.halfspacePolyhedron 0) := fun z₀ ↦ by
    by_cases hne_z : (Az.halfspacePolyhedron (bz z₀)).Nonempty
    · obtain ⟨Vz, h1, h2, h3⟩ :=
        exists_finset_conv_add_recession_of_halfspacePolyhedron Az (bz z₀) hne_z
      exact ⟨Vz, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hne_z⟩
  choose Vz hVz_spec using hV_slice
  let V_F : Finset ((n ⊕ Fin p ⊕ Fin q) → ℝ) := I_feas.biUnion Vz
  have hV_F_sub : (V_F : Set ((n ⊕ Fin p ⊕ Fin q) → ℝ)) ⊆ F := fun v hv ↦ by
    obtain ⟨z₀, hz₀, hvz⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    exact ((fixedIntSlice_iff A b z₀ v).mp ((hVz_spec z₀ (Finset.mem_filter.mp hz₀).2).2.1 hvz)).1
  have hV_F_ne : V_F.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hFne
    obtain ⟨k₀, hk₀, _, _, _, hk₀_norm⟩ := hdecomp b w₀ hw₀
    obtain ⟨z₀, hz₀_box, hk₀_Az⟩ := hK_int k₀ hk₀ hk₀_norm
    obtain ⟨v₀, hv₀⟩ := (hVz_spec z₀ ⟨k₀, hk₀_Az⟩).1
    exact ⟨v₀, Finset.mem_biUnion.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz₀_box, ⟨k₀, hk₀_Az⟩⟩, hv₀⟩⟩
  refine ⟨V_F.image π, hV_F_ne.image π, fun x hx ↦ ?_, fun c hbdd ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨v, hV_F_sub hv, rfl⟩
  · let c_ext : (n ⊕ Fin p ⊕ Fin q) → ℝ := Sum.elim c (fun _ ↦ 0)
    have hc_dot (w : (n ⊕ Fin p ⊕ Fin q) → ℝ) : c_ext ⬝ᵥ w = c ⬝ᵥ π w := by
      simp only [c_ext, π, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero]
    have hc_rec_F0 : ∀ d ∈ F₀, 0 ≤ c_ext ⬝ᵥ d := fun d hd ↦ by
      obtain ⟨B, hB⟩ := hbdd
      obtain ⟨w₀, hw₀⟩ := hFne
      by_contra hneg
      push Not at hneg
      have hcd : 0 < -(c_ext ⬝ᵥ d) := neg_pos.mpr hneg
      obtain ⟨N, hN⟩ := exists_nat_gt ((c_ext ⬝ᵥ w₀ - B + 1) / (-(c_ext ⬝ᵥ d)))
      have hwN : w₀ + (N : ℝ) • d ∈ F := ⟨fun i ↦ by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [show (A *ᵥ w₀) i ≤ b i from hw₀.1 i, show (A *ᵥ d) i ≤ 0 from hd.1 i,
          Nat.cast_nonneg (α := ℝ) N], fun idx hidx ↦ by
        obtain ⟨zw, hzw⟩ := hw₀.2 idx hidx; obtain ⟨zd, hzd⟩ := hd.2 idx hidx
        exact ⟨zw + (N : ℤ) * zd, by simp [hzw, hzd]⟩⟩
      have hle : B ≤ c_ext ⬝ᵥ (w₀ + (N : ℝ) • d) := by
        rw [hc_dot]; exact hB ⟨π (w₀ + (N : ℝ) • d), ⟨_, hwN, rfl⟩, rfl⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
      linarith [(div_lt_iff₀ hcd).mp hN]
    obtain ⟨vStar, hvStar_mem, hvStar_min⟩ := V_F.exists_min_image (fun v ↦ c_ext ⬝ᵥ v) hV_F_ne
    refine ⟨π vStar, Finset.mem_image_of_mem π hvStar_mem,
      ⟨π vStar, ⟨vStar, hV_F_sub hvStar_mem, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨k, hk, d, hd, rfl, hk_norm⟩ := hdecomp b w hw
    obtain ⟨z₀, hz₀_box, hk_Az⟩ := hK_int k hk hk_norm
    have hz₀_feas : z₀ ∈ I_feas := Finset.mem_filter.mpr ⟨hz₀_box, ⟨k, hk_Az⟩⟩
    obtain ⟨hVz_ne, _, hVz_eq⟩ := hVz_spec z₀ ⟨k, hk_Az⟩
    rw [hVz_eq] at hk_Az
    rcases hk_Az with ⟨p_conv, hp_conv, r_rec, hr_rec, hk_eq⟩
    have hr_F0 : r_rec ∈ F₀ := ⟨fun i ↦ by
      simpa [Az, Matrix.mulVec, dotProduct] using hr_rec (Sum.inl i), fun _ ⟨j, hj⟩ ↦ by
      subst hj
      have h1 : r_rec (Sum.inr (Sum.inr j)) ≤ 0 := by
        simpa [Az, Matrix.mulVec, dotProduct] using hr_rec (Sum.inr (Sum.inl j))
      have h2 : -r_rec (Sum.inr (Sum.inr j)) ≤ 0 := by
        simpa [Az, Matrix.mulVec, dotProduct] using hr_rec (Sum.inr (Sum.inr j))
      exact ⟨0, by simp [show r_rec (Sum.inr (Sum.inr j)) = 0 by linarith]⟩⟩
    obtain ⟨v₀, hv₀, hv₀_le⟩ := dotProduct_mem_convexHull_bounds' hVz_ne c_ext hp_conv
    have hkd_le : c_ext ⬝ᵥ vStar ≤ c_ext ⬝ᵥ (k + d) := by
      rw [dotProduct_add, ← hk_eq, dotProduct_add]
      linarith [hvStar_min v₀ (Finset.mem_biUnion.mpr ⟨z₀, hz₀_feas, hv₀⟩), hv₀_le,
        hc_rec_F0 r_rec hr_F0, hc_rec_F0 d hd]
    simpa [hc_dot, π] using hkd_le

/-- Finite-`inf'` formula for the infimal linear objective over any nonempty MILP-representable
set, uniform across all bounded-below objective directions `c : n → ℝ`. -/
theorem IsMilpRepresentable.exists_finset_sInf_eq_inf' {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hS : IsMilpRepresentable S) (hne : S.Nonempty) :
    ∃ (V : Finset (n → ℝ)) (hV : V.Nonempty),
      (V : Set (n → ℝ)) ⊆ S ∧
      ∀ c : n → ℝ, BddBelow ((c ⬝ᵥ ·) '' S) →
        sInf ((c ⬝ᵥ ·) '' S) = V.inf' hV (fun v ↦ c ⬝ᵥ v) := by
  obtain ⟨V, hV_ne, hV_sub, hleast⟩ := hS.exists_finset_isLeast_dotProduct hne
  refine ⟨V, hV_ne, hV_sub, fun c hbdd ↦ ?_⟩
  obtain ⟨v, hv, hv_least⟩ := hleast c hbdd
  obtain ⟨u, hu, hu_min⟩ := V.exists_min_image (fun x ↦ c ⬝ᵥ x) hV_ne
  have hinf : V.inf' hV_ne (fun x ↦ c ⬝ᵥ x) = c ⬝ᵥ u :=
    le_antisymm (Finset.inf'_le _ hu) (Finset.le_inf' _ _ fun y hy ↦ hu_min y hy)
  refine le_antisymm ?_ ?_
  · rw [hinf]; exact csInf_le hbdd ⟨u, hV_sub hu, rfl⟩
  · exact le_csInf (hne.image _) (by
      rintro _ ⟨x, hx, rfl⟩; exact (Finset.inf'_le _ hv).trans (hv_least.2 ⟨x, hx, rfl⟩))

/-- The empty set is MILP-representable. -/
theorem isMilpRepresentable_empty (n : Type*) [Fintype n] :
    IsMilpRepresentable (∅ : Set (n → ℝ)) := by
  refine ⟨0, 0, 1, 0, fun _ ↦ -1, PaperLib.Matrix.isRational_zero, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_image, mem_mixedIntFeasibleSet_iff, false_iff,
    not_exists, not_and]
  intro w ⟨hw, _⟩ _
  have h0 : ((0 : Matrix (Fin 1) (n ⊕ Fin 0 ⊕ Fin 0) ℝ) *ᵥ w) 0 ≤ (-1 : ℝ) := hw 0
  simp only [Matrix.zero_mulVec, Pi.zero_apply] at h0
  linarith

/-- The full space `Set.univ` is MILP-representable. -/
theorem isMilpRepresentable_univ (n : Type*) [Fintype n] :
    IsMilpRepresentable (Set.univ : Set (n → ℝ)) := by
  refine ⟨0, 0, 0, 0, Fin.elim0, PaperLib.Matrix.isRational_zero, ?_⟩
  ext x
  simp only [Set.mem_univ, Set.mem_image, mem_mixedIntFeasibleSet_iff, true_iff]
  refine ⟨Sum.elim x (Sum.elim Fin.elim0 Fin.elim0), ⟨fun i ↦ Fin.elim0 i, ?_⟩, rfl⟩
  rintro _ ⟨k, rfl⟩; exact Fin.elim0 k

/-- Every half-space polyhedron `A.halfspacePolyhedron b` with rational constraint matrix
`IsRational A` and arbitrary real right-hand side `b` is MILP-representable. -/
theorem isMilpRepresentable_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : IsRational A) (b : m → ℝ) :
    IsMilpRepresentable (A.halfspacePolyhedron b) := by
  let A' : Matrix m (n ⊕ Empty ⊕ Empty) ℝ := Matrix.of fun i col ↦
    match col with | Sum.inl j => A i j | Sum.inr _ => 0
  have hA' : IsRational A' := PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun i col ↦ by
    rcases col with j | (e | e)
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA i j
    · exact Empty.elim e
    · exact Empty.elim e
  have himg : A.halfspacePolyhedron b =
      (fun w : (n ⊕ Empty ⊕ Empty) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A' (Set.range (Sum.inr ∘ Sum.inr)) b := by
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Set.mem_image, mem_mixedIntFeasibleSet_iff]
    constructor
    · intro hx
      refine ⟨Sum.elim x (Sum.elim Empty.elim Empty.elim), ⟨fun i ↦ ?_, ?_⟩, rfl⟩
      · simpa [A', Matrix.mulVec, dotProduct] using hx i
      · rintro _ ⟨⟨⟩, rfl⟩
    · rintro ⟨w, ⟨hw, _⟩, rfl⟩ i; simpa [A', Matrix.mulVec, dotProduct] using hw i
  rw [himg]; exact isMilpRepresentable_of_finite_index hA' b

/-- Any mixed-integer feasible set `mixedIntFeasibleSet A I b` with rational constraint matrix
`IsRational A`, arbitrary integer-constrained coordinate set `I : Set n`, and real vector
`b : m → ℝ` is MILP-representable. -/
theorem isMilpRepresentable_mixedIntFeasibleSet {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : IsRational A) (I : Set n) (b : m → ℝ) :
    IsMilpRepresentable (mixedIntFeasibleSet A I b) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let A' : Matrix (m ⊕ I ⊕ I) (n ⊕ Empty ⊕ I) ℝ := Matrix.of fun row col ↦
    match row, col with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl k), Sum.inl j => if j = k.val then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inr l) => if k = l then -1 else 0
    | Sum.inr (Sum.inr k), Sum.inl j => if j = k.val then -1 else 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) => if k = l then 1 else 0
  have hA' : IsRational A' := PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun row col ↦ by
    rcases row with i | k | k <;> rcases col with j | e | l
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA i j
    · exact Empty.elim e
    · exact ⟨0, by simp [A']⟩
    · by_cases h : j = k.val <;> [exact ⟨1, by simp [A', h]⟩; exact ⟨0, by simp [A', h]⟩]
    · exact Empty.elim e
    · by_cases h : k = l <;> [exact ⟨-1, by simp [A', h]⟩; exact ⟨0, by simp [A', h]⟩]
    · by_cases h : j = k.val <;> [exact ⟨-1, by simp [A', h]⟩; exact ⟨0, by simp [A', h]⟩]
    · exact Empty.elim e
    · by_cases h : k = l <;> [exact ⟨1, by simp [A', h]⟩; exact ⟨0, by simp [A', h]⟩]
  let bFull : (m ⊕ I ⊕ I) → ℝ := Sum.elim b (fun _ ↦ 0)
  have himg : mixedIntFeasibleSet A I b =
      (fun w : (n ⊕ Empty ⊕ I) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A' (Set.range (Sum.inr ∘ Sum.inr)) bFull := by
    ext x
    simp only [Set.mem_image, mem_mixedIntFeasibleSet_iff]
    constructor
    · rintro ⟨hx_Ax, hx_int⟩
      let w : (n ⊕ Empty ⊕ I) → ℝ := Sum.elim x (Sum.elim Empty.elim fun k ↦ x k.val)
      refine ⟨w, ⟨fun row ↦ ?_, fun _ ⟨k, hk⟩ ↦ hk ▸ hx_int k.val k.property⟩, rfl⟩
      rcases row with i | k | k
      · simpa [A', bFull, w, Matrix.mulVec, dotProduct] using hx_Ax i
      · simp [A', bFull, w, Matrix.mulVec, dotProduct]
      · simp [A', bFull, w, Matrix.mulVec, dotProduct]
    · rintro ⟨w, ⟨hw_Ax, hw_int⟩, rfl⟩
      refine ⟨fun i ↦ by simpa [A', bFull, Matrix.mulVec, dotProduct] using hw_Ax (Sum.inl i),
        fun i hi ↦ ?_⟩
      have hpos := hw_Ax (Sum.inr (Sum.inl ⟨i, hi⟩))
      have hneg := hw_Ax (Sum.inr (Sum.inr ⟨i, hi⟩))
      simp only [A', bFull, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, neg_mul, Sum.elim_inr] at hpos hneg
      have h1 : w (Sum.inl i) - w (Sum.inr (Sum.inr ⟨i, hi⟩)) ≤ 0 := by simpa using hpos
      have h2 : -w (Sum.inl i) + w (Sum.inr (Sum.inr ⟨i, hi⟩)) ≤ 0 := by
        simpa [sub_eq_add_neg] using hneg
      dsimp only
      rw [show w (Sum.inl i) = w (Sum.inr (Sum.inr ⟨i, hi⟩)) by linarith]
      exact hw_int _ ⟨⟨i, hi⟩, rfl⟩
  rw [himg]; exact isMilpRepresentable_of_finite_index hA' bFull

/-- Every coordinate box `Set.Icc l u` with arbitrary real bounds `l u : n → ℝ` is
MILP-representable. -/
theorem isMilpRepresentable_Icc {n : Type*} [Fintype n] (l u : n → ℝ) :
    IsMilpRepresentable (Set.Icc l u) := by
  classical
  let A : Matrix (n ⊕ n) n ℝ := Matrix.of fun row j ↦
    match row with
    | Sum.inl i => if j = i then -1 else 0
    | Sum.inr i => if j = i then 1 else 0
  let b : n ⊕ n → ℝ := Sum.elim (-l) u
  have hA : IsRational A := PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun row j ↦ by
    rcases row with i | i <;> by_cases h : j = i <;>
      [exact ⟨-1, by simp [A, h]⟩; exact ⟨0, by simp [A, h]⟩;
       exact ⟨1, by simp [A, h]⟩; exact ⟨0, by simp [A, h]⟩]
  have heq : Set.Icc l u = A.halfspacePolyhedron b := by
    ext x
    simp only [Set.mem_Icc, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall, A, b,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨fun i ↦ by simpa using neg_le_neg (hl i), fun i ↦ by simpa using hu i⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i ↦ by linarith [show -x i ≤ -l i by simpa using h1 i],
        fun i ↦ by simpa using h2 i⟩
  rw [heq]; exact isMilpRepresentable_halfspacePolyhedron hA b

/-- Every singleton `{x₀}` in `n → ℝ` is MILP-representable. -/
theorem isMilpRepresentable_singleton {n : Type*} [Fintype n] (x₀ : n → ℝ) :
    IsMilpRepresentable ({x₀} : Set (n → ℝ)) := by
  rw [← Set.Icc_self x₀]; exact isMilpRepresentable_Icc x₀ x₀

/-- The nonnegative orthant `{x : n → ℝ | 0 ≤ x}` is MILP-representable. -/
theorem isMilpRepresentable_nonnegOrthant (n : Type*) [Fintype n] :
    IsMilpRepresentable {x : n → ℝ | 0 ≤ x} := by
  classical
  have heq : {x : n → ℝ | 0 ≤ x} = ((-1 : Matrix n n ℝ)).halfspacePolyhedron 0 := by
    ext x; simp [Matrix.neg_mulVec, Pi.le_def]
  rw [heq]; exact isMilpRepresentable_halfspacePolyhedron PaperLib.Matrix.isRational_one.neg 0

/-- The closed unit hypercube `{x : n → ℝ | IsUnitIntervalVec x}` is MILP-representable. -/
theorem isMilpRepresentable_unitCube (n : Type*) [Fintype n] :
    IsMilpRepresentable {x : n → ℝ | IsUnitIntervalVec x} := by
  have heq : {x : n → ℝ | IsUnitIntervalVec x} = Set.Icc (0 : n → ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, isUnitIntervalVec_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply]
    exact forall_and
  rw [heq]; exact isMilpRepresentable_Icc 0 1

/-- The binary hypercube `{x : n → ℝ | IsBinaryVec x}` is MILP-representable. -/
theorem isMilpRepresentable_binaryCube (n : Type*) [Fintype n] :
    IsMilpRepresentable {x : n → ℝ | IsBinaryVec x} := by
  classical
  let A : Matrix (n ⊕ n) n ℝ := Matrix.of fun row j ↦
    match row with
    | Sum.inl i => if j = i then -1 else 0
    | Sum.inr i => if j = i then 1 else 0
  let b : n ⊕ n → ℝ := Sum.elim 0 1
  have hA : IsRational A := PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun row j ↦ by
    rcases row with i | i <;> by_cases h : j = i <;>
      [exact ⟨-1, by simp [A, h]⟩; exact ⟨0, by simp [A, h]⟩;
       exact ⟨1, by simp [A, h]⟩; exact ⟨0, by simp [A, h]⟩]
  have heq : {x : n → ℝ | IsBinaryVec x} = mixedIntFeasibleSet A Set.univ b := by
    ext x
    simp only [Set.mem_ofPred_eq, isBinaryVec_iff, isBinary_iff, mem_mixedIntFeasibleSet_iff,
      Pi.le_def, Sum.forall, A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Set.mem_univ,
      forall_true_left, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Sum.elim_inl, Pi.zero_apply, neg_nonpos, Sum.elim_inr, Pi.one_apply]
    constructor
    · intro hx
      refine ⟨⟨fun i ↦ by rcases hx i with h | h <;> linarith,
        fun i ↦ by rcases hx i with h | h <;> linarith⟩, fun i ↦ ?_⟩
      rcases hx i with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    · rintro ⟨⟨h0, h1⟩, hint⟩ i
      obtain ⟨z, hz⟩ := hint i
      have h0z : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ h0 i : (0 : ℝ) ≤ (z : ℝ))
      have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ h1 i : (z : ℝ) ≤ (1 : ℝ))
      have h01 : z = 0 ∨ z = 1 := by omega
      rcases h01 with rfl | rfl
      · exact Or.inl (by simpa using hz.symm)
      · exact Or.inr (by simpa using hz.symm)
  rw [heq]; exact isMilpRepresentable_mixedIntFeasibleSet hA Set.univ b

/-- Intersecting an MILP-representable set `S ⊆ n → ℝ` with a rational half-space polyhedron
`M.halfspacePolyhedron d` (`IsRational M`, arbitrary real `d`) preserves MILP-representability. -/
theorem IsMilpRepresentable.inter_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {S : Set (n → ℝ)} (hS : IsMilpRepresentable S) {M : Matrix m n ℝ} (hM : IsRational M)
    (d : m → ℝ) :
    IsMilpRepresentable (S ∩ M.halfspacePolyhedron d) := by
  classical
  rcases hS with ⟨p, q, r, A, b, hA, rfl⟩
  let A' : Matrix (Fin r ⊕ m) (n ⊕ Fin p ⊕ Fin q) ℝ := Matrix.of fun row col ↦
    match row, col with
    | Sum.inl i, _ => A i col
    | Sum.inr k, Sum.inl j => M k j
    | Sum.inr _, Sum.inr _ => 0
  let b' : Fin r ⊕ m → ℝ := Sum.elim b d
  have hA' : IsRational A' := PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun row col ↦ by
    rcases row with i | k
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA i col
    · rcases col with j | (_ | _)
      · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hM k j
      · exact ⟨0, by simp [A']⟩
      · exact ⟨0, by simp [A']⟩
  have himg : ((fun w : (n ⊕ Fin p ⊕ Fin q) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A (Set.range (Sum.inr ∘ Sum.inr)) b) ∩ M.halfspacePolyhedron d =
      (fun w : (n ⊕ Fin p ⊕ Fin q) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A' (Set.range (Sum.inr ∘ Sum.inr)) b' := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Matrix.mem_halfspacePolyhedron_iff,
      mem_mixedIntFeasibleSet_iff, Pi.le_def, Sum.forall]
    constructor
    · rintro ⟨⟨w, ⟨hw_A, hw_int⟩, rfl⟩, hx_M⟩
      exact ⟨w, ⟨⟨hw_A, fun k ↦ by simpa [A', b', Matrix.mulVec, dotProduct] using hx_M k⟩,
        hw_int⟩, rfl⟩
    · rintro ⟨w, ⟨⟨hw_A, hw_M⟩, hw_int⟩, rfl⟩
      exact ⟨⟨w, ⟨hw_A, hw_int⟩, rfl⟩,
        fun k ↦ by simpa [A', b', Matrix.mulVec, dotProduct] using hw_M k⟩
  rw [himg]; exact isMilpRepresentable_of_finite_index hA' b'

/-- The intersection of two MILP-representable sets in `n → ℝ` is MILP-representable. -/
theorem IsMilpRepresentable.inter {n : Type*} [Fintype n] {S₁ S₂ : Set (n → ℝ)}
    (hS₁ : IsMilpRepresentable S₁) (hS₂ : IsMilpRepresentable S₂) :
    IsMilpRepresentable (S₁ ∩ S₂) := by
  classical
  rcases hS₁ with ⟨p₁, q₁, r₁, A₁, b₁, hA₁, rfl⟩
  rcases hS₂ with ⟨p₂, q₂, r₂, A₂, b₂, hA₂, rfl⟩
  let A' : Matrix (Fin r₁ ⊕ Fin r₂) (n ⊕ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)) ℝ :=
    Matrix.of fun row col ↦
      match row, col with
      | Sum.inl i₁, Sum.inl j => A₁ i₁ (Sum.inl j)
      | Sum.inl i₁, Sum.inr (Sum.inl (Sum.inl k₁)) => A₁ i₁ (Sum.inr (Sum.inl k₁))
      | Sum.inl i₁, Sum.inr (Sum.inr (Sum.inl l₁)) => A₁ i₁ (Sum.inr (Sum.inr l₁))
      | Sum.inl _, _ => 0
      | Sum.inr i₂, Sum.inl j => A₂ i₂ (Sum.inl j)
      | Sum.inr i₂, Sum.inr (Sum.inl (Sum.inr k₂)) => A₂ i₂ (Sum.inr (Sum.inl k₂))
      | Sum.inr i₂, Sum.inr (Sum.inr (Sum.inr l₂)) => A₂ i₂ (Sum.inr (Sum.inr l₂))
      | Sum.inr _, _ => 0
  let b' : Fin r₁ ⊕ Fin r₂ → ℝ := Sum.elim b₁ b₂
  have hA' : IsRational A' := PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun row col ↦ by
    rcases row with i₁ | i₂ <;> rcases col with j | (k₁ | k₂) | (l₁ | l₂)
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₁ i₁ (Sum.inl j)
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₁ i₁ (Sum.inr (Sum.inl k₁))
    · exact ⟨0, by simp [A']⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₁ i₁ (Sum.inr (Sum.inr l₁))
    · exact ⟨0, by simp [A']⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₂ i₂ (Sum.inl j)
    · exact ⟨0, by simp [A']⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₂ i₂ (Sum.inr (Sum.inl k₂))
    · exact ⟨0, by simp [A']⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₂ i₂ (Sum.inr (Sum.inr l₂))
  have himg : ((fun w : (n ⊕ Fin p₁ ⊕ Fin q₁) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A₁ (Set.range (Sum.inr ∘ Sum.inr)) b₁) ∩
      ((fun w : (n ⊕ Fin p₂ ⊕ Fin q₂) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A₂ (Set.range (Sum.inr ∘ Sum.inr)) b₂) =
      (fun w : (n ⊕ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A' (Set.range (Sum.inr ∘ Sum.inr)) b' := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, mem_mixedIntFeasibleSet_iff]
    constructor
    · rintro ⟨⟨w₁, ⟨hw₁_A, hw₁_int⟩, hx₁⟩, ⟨w₂, ⟨hw₂_A, hw₂_int⟩, hx₂⟩⟩
      let w : (n ⊕ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)) → ℝ := Sum.elim x
        (Sum.elim (Sum.elim (fun k₁ ↦ w₁ (Sum.inr (Sum.inl k₁)))
            (fun k₂ ↦ w₂ (Sum.inr (Sum.inl k₂))))
          (Sum.elim (fun l₁ ↦ w₁ (Sum.inr (Sum.inr l₁))) (fun l₂ ↦ w₂ (Sum.inr (Sum.inr l₂)))))
      refine ⟨w, ⟨fun row ↦ ?_, fun _ ⟨l, hl⟩ ↦ ?_⟩, rfl⟩
      · rcases row with i₁ | i₂
        · have hrow : (A' *ᵥ w) (Sum.inl i₁) = (A₁ *ᵥ w₁) i₁ := by
            simp only [A', w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
              Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
            have hwx : (∑ j : n, A₁ i₁ (Sum.inl j) * x j) =
                ∑ j : n, A₁ i₁ (Sum.inl j) * w₁ (Sum.inl j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← congrFun hx₁ j]
            rw [hwx]
          simpa [b', hrow] using hw₁_A i₁
        · have hrow : (A' *ᵥ w) (Sum.inr i₂) = (A₂ *ᵥ w₂) i₂ := by
            simp only [A', w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
              Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
            have hwx : (∑ j : n, A₂ i₂ (Sum.inl j) * x j) =
                ∑ j : n, A₂ i₂ (Sum.inl j) * w₂ (Sum.inl j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← congrFun hx₂ j]
            rw [hwx]
          simpa [b', hrow] using hw₂_A i₂
      · subst hl; rcases l with l₁ | l₂
        · exact hw₁_int _ ⟨l₁, rfl⟩
        · exact hw₂_int _ ⟨l₂, rfl⟩
    · rintro ⟨w, ⟨hw_A, hw_int⟩, rfl⟩
      let w₁ : (n ⊕ Fin p₁ ⊕ Fin q₁) → ℝ := Sum.elim (fun i ↦ w (Sum.inl i))
        (Sum.elim (fun k₁ ↦ w (Sum.inr (Sum.inl (Sum.inl k₁))))
          (fun l₁ ↦ w (Sum.inr (Sum.inr (Sum.inl l₁)))))
      let w₂ : (n ⊕ Fin p₂ ⊕ Fin q₂) → ℝ := Sum.elim (fun i ↦ w (Sum.inl i))
        (Sum.elim (fun k₂ ↦ w (Sum.inr (Sum.inl (Sum.inr k₂))))
          (fun l₂ ↦ w (Sum.inr (Sum.inr (Sum.inr l₂)))))
      refine ⟨⟨w₁, ⟨fun i₁ ↦ ?_, fun _ ⟨l₁, hl⟩ ↦ hl ▸ hw_int _ ⟨Sum.inl l₁, rfl⟩⟩, rfl⟩,
        ⟨w₂, ⟨fun i₂ ↦ ?_, fun _ ⟨l₂, hl⟩ ↦ hl ▸ hw_int _ ⟨Sum.inr l₂, rfl⟩⟩, rfl⟩⟩
      · have hrow : (A₁ *ᵥ w₁) i₁ = (A' *ᵥ w) (Sum.inl i₁) := by
          simp only [A', w₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
        simpa [b', hrow] using hw_A (Sum.inl i₁)
      · have hrow : (A₂ *ᵥ w₂) i₂ = (A' *ᵥ w) (Sum.inr i₂) := by
          simp only [A', w₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
        simpa [b', hrow] using hw_A (Sum.inr i₂)
  rw [himg]; exact isMilpRepresentable_of_finite_index hA' b'

/-- The Cartesian product on `n₁ ⊕ n₂` of two MILP-representable sets `S₁ ⊆ n₁ → ℝ` and
`S₂ ⊆ n₂ → ℝ` is MILP-representable. -/
theorem IsMilpRepresentable.prod_sum {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {S₁ : Set (n₁ → ℝ)} {S₂ : Set (n₂ → ℝ)}
    (hS₁ : IsMilpRepresentable S₁) (hS₂ : IsMilpRepresentable S₂) :
    IsMilpRepresentable
      {w : (n₁ ⊕ n₂) → ℝ | (fun i ↦ w (Sum.inl i)) ∈ S₁ ∧ (fun j ↦ w (Sum.inr j)) ∈ S₂} := by
  classical
  rcases hS₁ with ⟨p₁, q₁, r₁, A₁, b₁, hA₁, rfl⟩
  rcases hS₂ with ⟨p₂, q₂, r₂, A₂, b₂, hA₂, rfl⟩
  let A : Matrix (Fin r₁ ⊕ Fin r₂) ((n₁ ⊕ n₂) ⊕ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)) ℝ :=
    Matrix.of fun row col ↦
      match row, col with
      | Sum.inl i₁, Sum.inl (Sum.inl j₁) => A₁ i₁ (Sum.inl j₁)
      | Sum.inl i₁, Sum.inr (Sum.inl (Sum.inl k₁)) => A₁ i₁ (Sum.inr (Sum.inl k₁))
      | Sum.inl i₁, Sum.inr (Sum.inr (Sum.inl l₁)) => A₁ i₁ (Sum.inr (Sum.inr l₁))
      | Sum.inl _, _ => 0
      | Sum.inr i₂, Sum.inl (Sum.inr j₂) => A₂ i₂ (Sum.inl j₂)
      | Sum.inr i₂, Sum.inr (Sum.inl (Sum.inr k₂)) => A₂ i₂ (Sum.inr (Sum.inl k₂))
      | Sum.inr i₂, Sum.inr (Sum.inr (Sum.inr l₂)) => A₂ i₂ (Sum.inr (Sum.inr l₂))
      | Sum.inr _, _ => 0
  let b : Fin r₁ ⊕ Fin r₂ → ℝ := Sum.elim b₁ b₂
  have hA : IsRational A := PaperLib.Matrix.isRational_iff_forall_exists_rat.mpr fun row col ↦ by
    rcases row with i₁ | i₂ <;> rcases col with (j₁ | j₂) | (k₁ | k₂) | (l₁ | l₂)
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₁ i₁ (Sum.inl j₁)
    · exact ⟨0, by simp [A]⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₁ i₁ (Sum.inr (Sum.inl k₁))
    · exact ⟨0, by simp [A]⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₁ i₁ (Sum.inr (Sum.inr l₁))
    · exact ⟨0, by simp [A]⟩
    · exact ⟨0, by simp [A]⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₂ i₂ (Sum.inl j₂)
    · exact ⟨0, by simp [A]⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₂ i₂ (Sum.inr (Sum.inl k₂))
    · exact ⟨0, by simp [A]⟩
    · exact PaperLib.Matrix.isRational_iff_forall_exists_rat.mp hA₂ i₂ (Sum.inr (Sum.inr l₂))
  have himg :
      {w : (n₁ ⊕ n₂) → ℝ |
        (fun i ↦ w (Sum.inl i)) ∈
          (fun w : (n₁ ⊕ Fin p₁ ⊕ Fin q₁) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
            mixedIntFeasibleSet A₁ (Set.range (Sum.inr ∘ Sum.inr)) b₁ ∧
        (fun j ↦ w (Sum.inr j)) ∈
          (fun w : (n₂ ⊕ Fin p₂ ⊕ Fin q₂) → ℝ ↦ fun j ↦ w (Sum.inl j)) ''
            mixedIntFeasibleSet A₂ (Set.range (Sum.inr ∘ Sum.inr)) b₂} =
      (fun w : ((n₁ ⊕ n₂) ⊕ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)) → ℝ ↦
        fun i ↦ w (Sum.inl i)) ''
        mixedIntFeasibleSet A (Set.range (Sum.inr ∘ Sum.inr)) b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_mixedIntFeasibleSet_iff]
    constructor
    · rintro ⟨⟨w₁, ⟨hw₁_A, hw₁_int⟩, hx₁⟩, ⟨w₂, ⟨hw₂_A, hw₂_int⟩, hx₂⟩⟩
      let w : ((n₁ ⊕ n₂) ⊕ (Fin p₁ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)) → ℝ := Sum.elim x
        (Sum.elim (Sum.elim (fun k₁ ↦ w₁ (Sum.inr (Sum.inl k₁)))
            (fun k₂ ↦ w₂ (Sum.inr (Sum.inl k₂))))
          (Sum.elim (fun l₁ ↦ w₁ (Sum.inr (Sum.inr l₁))) (fun l₂ ↦ w₂ (Sum.inr (Sum.inr l₂)))))
      refine ⟨w, ⟨fun row ↦ ?_, fun _ ⟨l, hl⟩ ↦ ?_⟩, rfl⟩
      · rcases row with i₁ | i₂
        · have hrow : (A *ᵥ w) (Sum.inl i₁) = (A₁ *ᵥ w₁) i₁ := by
            simp only [A, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
              Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
            have hx1 : (∑ j₁ : n₁, A₁ i₁ (Sum.inl j₁) * x (Sum.inl j₁)) =
                ∑ j₁ : n₁, A₁ i₁ (Sum.inl j₁) * w₁ (Sum.inl j₁) :=
              Finset.sum_congr rfl fun j₁ _ ↦ by rw [← congrFun hx₁ j₁]
            rw [hx1]
          simpa [b, hrow] using hw₁_A i₁
        · have hrow : (A *ᵥ w) (Sum.inr i₂) = (A₂ *ᵥ w₂) i₂ := by
            simp only [A, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
              Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
            have hx2 : (∑ j₂ : n₂, A₂ i₂ (Sum.inl j₂) * x (Sum.inr j₂)) =
                ∑ j₂ : n₂, A₂ i₂ (Sum.inl j₂) * w₂ (Sum.inl j₂) :=
              Finset.sum_congr rfl fun j₂ _ ↦ by rw [← congrFun hx₂ j₂]
            rw [hx2]
          simpa [b, hrow] using hw₂_A i₂
      · subst hl; rcases l with l₁ | l₂
        · exact hw₁_int _ ⟨l₁, rfl⟩
        · exact hw₂_int _ ⟨l₂, rfl⟩
    · rintro ⟨w, ⟨hw_A, hw_int⟩, rfl⟩
      let w₁ : (n₁ ⊕ Fin p₁ ⊕ Fin q₁) → ℝ := Sum.elim (fun i ↦ w (Sum.inl (Sum.inl i)))
        (Sum.elim (fun k₁ ↦ w (Sum.inr (Sum.inl (Sum.inl k₁))))
          (fun l₁ ↦ w (Sum.inr (Sum.inr (Sum.inl l₁)))))
      let w₂ : (n₂ ⊕ Fin p₂ ⊕ Fin q₂) → ℝ := Sum.elim (fun j ↦ w (Sum.inl (Sum.inr j)))
        (Sum.elim (fun k₂ ↦ w (Sum.inr (Sum.inl (Sum.inr k₂))))
          (fun l₂ ↦ w (Sum.inr (Sum.inr (Sum.inr l₂)))))
      refine ⟨⟨w₁, ⟨fun i₁ ↦ ?_, fun _ ⟨l₁, hl⟩ ↦ hl ▸ hw_int _ ⟨Sum.inl l₁, rfl⟩⟩, rfl⟩,
        ⟨w₂, ⟨fun i₂ ↦ ?_, fun _ ⟨l₂, hl⟩ ↦ hl ▸ hw_int _ ⟨Sum.inr l₂, rfl⟩⟩, rfl⟩⟩
      · have hrow : (A₁ *ᵥ w₁) i₁ = (A *ᵥ w) (Sum.inl i₁) := by
          simp only [A, w₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
        simpa [b, hrow] using hw_A (Sum.inl i₁)
      · have hrow : (A₂ *ᵥ w₂) i₂ = (A *ᵥ w) (Sum.inr i₂) := by
          simp only [A, w₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
        simpa [b, hrow] using hw_A (Sum.inr i₂)
  rw [himg]; exact isMilpRepresentable_of_finite_index hA b

/-- The product on `n ⊕ m` of an MILP-representable set `S ⊆ n → ℝ` with the unit hypercube
`[0, 1]^m` is MILP-representable. -/
theorem IsMilpRepresentable.prod_unitCube {n m : Type*} [Fintype n] [Fintype m]
    {S : Set (n → ℝ)} (hS : IsMilpRepresentable S) :
    IsMilpRepresentable
      {w : (n ⊕ m) → ℝ |
        (fun i ↦ w (Sum.inl i)) ∈ S ∧ IsUnitIntervalVec (fun j ↦ w (Sum.inr j))} :=
  hS.prod_sum (isMilpRepresentable_unitCube m)

end MilpRepresentable

/-! ### 2. Parametric MILP Extended-Real Lower Semicontinuity and Bounded Polyhedral Bridge -/

section ParametricMilpLscAndBridge

/-- For any rational constraint matrix `A : Matrix κ ι ℝ`, integer coordinate set `S : Set ι`,
linear cost `c : ι → ℝ`, and real threshold `α : ℝ`, the strict superlevel set
`{η : κ → ℝ | (α : EReal) < sInf ((fun y ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η)}`
is open in `κ → ℝ`, provided `c ⬝ᵥ ·` is bounded below at every feasible `η`. -/
theorem isOpen_setOf_lt_sInf_dotProduct_mixedIntFeasibleSet {ι κ : Type*} [Fintype ι] [Finite κ]
    {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) (c : ι → ℝ)
    (hbdd : ∀ η ∈ mixedIntFeasibleDom A S,
      BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet A S η))
    (α : ℝ) :
    IsOpen
      {η : κ → ℝ |
        (α : EReal) <
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η)} := by
  let Γ : Set (κ → ℝ) := mixedIntFeasibleDom A S
  have hΓ_closed : IsClosed Γ := isClosed_mixedIntFeasibleDom_of_isRational hA S
  have hlsc := lowerSemicontinuousOn_mixedIntQuadVal_of_isRational (0 : Matrix ι ι ℝ) hA S
  have hobj_eq : mixedIntQuadObj (0 : Matrix ι ι ℝ) c = (c ⬝ᵥ ·) :=
    funext fun y ↦ mixedIntQuadObj_zero_mat c y
  let V : (κ → ℝ) → ℝ := fun η ↦ mixedIntQuadVal (0 : Matrix ι ι ℝ) A S c η
  have hsub_dom : (fun η : κ → ℝ ↦ (c, η)) '' Γ ⊆ mixedIntQuadDom (0 : Matrix ι ι ℝ) A S := by
    rintro _ ⟨η, hη, rfl⟩
    refine ⟨hη, ?_⟩
    rw [hobj_eq]; exact hbdd η hη
  have hlsc_V : LowerSemicontinuousOn V Γ := fun η₀ hη₀ a ha ↦ by
    have htend : Tendsto (fun η : κ → ℝ ↦ (c, η)) (𝓝[Γ] η₀)
        (𝓝[mixedIntQuadDom (0 : Matrix ι ι ℝ) A S] (c, η₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_const.prodMk continuous_id).continuousWithinAt
        (eventually_nhdsWithin_of_forall fun η hη ↦ hsub_dom ⟨η, hη, rfl⟩)
    exact htend.eventually (hlsc (c, η₀) (hsub_dom ⟨η₀, hη₀, rfl⟩) a ha)
  obtain ⟨U, hU_open, hU_eq⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.mp hlsc_V α
  have hV_eq (η : κ → ℝ) (hη : η ∈ Γ) :
      sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η) =
        (V η : EReal) := by
    have hV_bdd : BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet A S η) := hbdd η hη
    have hne : (mixedIntFeasibleSet A S η).Nonempty := hη
    refine le_antisymm ?_ ?_
    · obtain ⟨y₀, hy₀⟩ := hne
      have htop :
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η) ≠ ⊤ :=
        (lt_of_le_of_lt (sInf_le (Set.mem_image_of_mem _ hy₀)) (EReal.coe_lt_top _)).ne
      obtain ⟨B, hB⟩ := hV_bdd
      have hbot :
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η) ≠ ⊥ := by
        have hle : (B : EReal) ≤
            sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η) :=
          le_sInf fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ EReal.coe_le_coe_iff.mpr (hB ⟨y, hy, rfl⟩)
        exact (lt_of_lt_of_le (EReal.bot_lt_coe B) hle).ne'
      have hcoe := EReal.coe_toReal htop hbot
      rw [← hcoe]
      refine EReal.coe_le_coe_iff.mpr ?_
      change _ ≤ sInf (mixedIntQuadObj (0 : Matrix ι ι ℝ) c '' mixedIntFeasibleSet A S η)
      refine le_csInf ⟨_, y₀, hy₀, rfl⟩ fun _ ⟨y, hy, hyEq⟩ ↦ ?_
      rw [← hyEq, mixedIntQuadObj_zero_mat]
      exact EReal.coe_le_coe_iff.mp (hcoe.trans_le (sInf_le (Set.mem_image_of_mem _ hy)))
    · exact le_sInf fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ EReal.coe_le_coe_iff.mpr (by
        change mixedIntQuadVal (0 : Matrix ι ι ℝ) A S c η ≤ c ⬝ᵥ y
        rw [mixedIntQuadVal_def, hobj_eq]
        exact csInf_le hV_bdd ⟨y, hy, rfl⟩)
  have heq :
      {η : κ → ℝ |
        (α : EReal) <
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η)} =
      Γᶜ ∪ U := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    by_cases hη : η ∈ Γ
    · have hmem_V : α < V η ↔ η ∈ U := by
        have h1 : η ∈ Γ ∩ V ⁻¹' Set.Ioi α ↔ η ∈ Γ ∩ U := by rw [hU_eq]
        simpa [hη] using h1
      rw [hV_eq η hη, EReal.coe_lt_coe_iff, hmem_V]; simp [hη]
    · have hemp : mixedIntFeasibleSet A S η = ∅ := Set.not_nonempty_iff_eq_empty.mp hη
      simp [hemp, hη, EReal.coe_lt_top]
  rw [heq]; exact hΓ_closed.isOpen_compl.union hU_open

/-- Extended-real lower semicontinuity of the parametric MILP optimal value
`η ↦ sInf ((fun y ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η)` on all of `κ → ℝ`
(returning `⊤` on infeasible `η`) under `IsRational A` alone. -/
theorem lowerSemicontinuous_sInf_dotProduct_mixedIntFeasibleSet_ereal {ι κ : Type*} [Fintype ι]
    [Finite κ] {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) (c : ι → ℝ)
    (hbdd : ∀ η ∈ mixedIntFeasibleDom A S,
      BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet A S η)) :
    LowerSemicontinuous
      (fun η : κ → ℝ ↦
        sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  cases y with
  | bot =>
    have heq :
        (fun η : κ → ℝ ↦
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η)) ⁻¹'
          Set.Ioi ⊥ = Set.univ := by
      ext η
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases hη : η ∈ mixedIntFeasibleDom A S
      · obtain ⟨B, hB⟩ := hbdd η hη
        exact lt_of_lt_of_le (EReal.bot_lt_coe B)
          (le_sInf fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ EReal.coe_le_coe_iff.mpr (hB ⟨y, hy, rfl⟩))
      · have hemp : mixedIntFeasibleSet A S η = ∅ := Set.not_nonempty_iff_eq_empty.mp hη
        simp [hemp]
    rw [heq]; exact isOpen_univ
  | coe α =>
    simpa [Set.preimage, Set.Ioi] using
      isOpen_setOf_lt_sInf_dotProduct_mixedIntFeasibleSet hA S c hbdd α
  | top =>
    have heq :
        (fun η : κ → ℝ ↦
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S η)) ⁻¹'
          Set.Ioi ⊤ = ∅ := by ext η; simp
    rw [heq]; exact isOpen_empty

/-- Every **bounded** MILP-representable set `S ⊆ n → ℝ` is a finite union of real polyhedra. -/
theorem IsMilpRepresentable.isFiniteUnionPolyhedra_of_isBounded {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hS : IsMilpRepresentable S) (hbdd : Bornology.IsBounded S) :
    IsFiniteUnionPolyhedra S := by
  classical
  rcases hS with ⟨p, q, r, A, b, hA, rfl⟩
  let πL : ((n ⊕ Fin p ⊕ Fin q) → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun w i ↦ w (Sum.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let I : Set (n ⊕ Fin p ⊕ Fin q) := Set.range (Sum.inr ∘ Sum.inr)
  let F : Set ((n ⊕ Fin p ⊕ Fin q) → ℝ) := mixedIntFeasibleSet A I b
  rcases F.eq_empty_or_nonempty with hFemp | hFne
  · change IsFiniteUnionPolyhedra (πL '' F)
    rw [hFemp, Set.image_empty]; exact isFiniteUnionPolyhedra_empty n
  · have hπ_zero : ∀ d ∈ mixedIntFeasibleSet A I 0, πL d = 0 := fun d hd ↦ by
      obtain ⟨w₀, hw₀⟩ := hFne
      obtain ⟨C, hC⟩ := hbdd.subset_closedBall (πL w₀)
      by_contra hne0
      have hpos : 0 < ‖πL d‖ := norm_pos_iff.mpr hne0
      obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 + 1) / ‖πL d‖)
      have hwN : w₀ + (N : ℝ) • d ∈ F := ⟨fun i ↦ by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [show (A *ᵥ w₀) i ≤ b i from hw₀.1 i, show (A *ᵥ d) i ≤ 0 from hd.1 i,
          Nat.cast_nonneg (α := ℝ) N], fun idx hidx ↦ by
        obtain ⟨zw, hzw⟩ := hw₀.2 idx hidx; obtain ⟨zd, hzd⟩ := hd.2 idx hidx
        exact ⟨zw + (N : ℤ) * zd, by simp [hzw, hzd]⟩⟩
      have hball : πL (w₀ + (N : ℝ) • d) ∈ Metric.closedBall (πL w₀) C := hC ⟨_, hwN, rfl⟩
      rw [map_add, map_smul, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at hball
      linarith [(div_lt_iff₀ hpos).mp hN, le_max_left C 0]
    obtain ⟨C₀, C₁, _, _, hdecomp⟩ := exists_bounded_add_zero_of_isRational hA I
    let R : ℝ := C₀ + C₁ * ‖b‖
    let M_int : ℤ := ⌈R⌉
    let I_box : Finset (Fin q → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-M_int) M_int
    let Az : Matrix (Fin r ⊕ Fin q ⊕ Fin q) (n ⊕ Fin p ⊕ Fin q) ℝ := Matrix.of fun row col ↦
      match row with
      | Sum.inl i => A i col
      | Sum.inr (Sum.inl j) => if col = Sum.inr (Sum.inr j) then 1 else 0
      | Sum.inr (Sum.inr j) => if col = Sum.inr (Sum.inr j) then -1 else 0
    let bz (z₀ : Fin q → ℤ) : Fin r ⊕ Fin q ⊕ Fin q → ℝ := fun row ↦
      match row with
      | Sum.inl i => b i
      | Sum.inr (Sum.inl j) => (z₀ j : ℝ)
      | Sum.inr (Sum.inr j) => -(z₀ j : ℝ)
    have hproj_eq : πL '' F = πL '' (⋃ z₀ : I_box, Az.halfspacePolyhedron (bz z₀.val)) := by
      ext x
      simp only [Set.mem_image, Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨k, hk, d, hd, rfl, hk_norm⟩ := hdecomp b w hw
        choose z₀ hz₀ using fun j : Fin q ↦ hk.2 (Sum.inr (Sum.inr j)) ⟨j, rfl⟩
        have hz₀_box : z₀ ∈ I_box := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (by
          have hpi : |k (Sum.inr (Sum.inr j))| ≤ ‖k‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm k (Sum.inr (Sum.inr j))
          have hz_abs : |(z₀ j : ℝ)| ≤ (M_int : ℝ) := by
            simpa [hz₀ j] using (hpi.trans hk_norm).trans (Int.le_ceil R)
          exact ⟨by exact_mod_cast (abs_le.mp hz_abs).1, by exact_mod_cast (abs_le.mp hz_abs).2⟩)
        refine ⟨k, ⟨z₀, hz₀_box, (fixedIntSlice_iff A b z₀ k).mpr ⟨hk, fun j ↦ (hz₀ j).symm⟩⟩, ?_⟩
        rw [map_add, hπ_zero d hd, add_zero]
      · rintro ⟨w, ⟨z₀, _, hw⟩, rfl⟩
        exact ⟨w, ((fixedIntSlice_iff A b z₀ w).mp hw).1, rfl⟩
    change IsFiniteUnionPolyhedra (πL '' F)
    rw [hproj_eq]
    exact (isFiniteUnionPolyhedra_of_finite_iUnion (fun _ : I_box ↦ Az)
      (fun z₀ : I_box ↦ bz z₀.val)).image_linearMap πL

end ParametricMilpLscAndBridge

/-! ### 3. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete non-convex MILP-representable set in `Fin 2 → ℝ`:
`S = {(y₀, y₁) | (y₀ = 0 ∨ y₀ = 1) ∧ 0 ≤ y₁ ∧ y₁ ≤ 1}`. -/
theorem exists_nontrivial_isMilpRepresentable_nonConvex_fin_two :
    ∃ S : Set (Fin 2 → ℝ),
      S.Nonempty ∧ IsMilpRepresentable S ∧ ¬ Convex ℝ S := by
  let S : Set (Fin 2 → ℝ) := {y | (y 0 = 0 ∨ y 0 = 1) ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}
  let Aq : Matrix (Fin 4) (Fin 2) ℚ := Matrix.of fun
    | 0, 0 => -1 | 0, 1 => 0
    | 1, 0 => 1 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => -1
    | 3, 0 => 0 | 3, 1 => 1
  let A : Matrix (Fin 4) (Fin 2) ℝ := Aq.map (Rat.cast : ℚ → ℝ)
  let b : Fin 4 → ℝ := ![0, 1, 0, 1]
  have hA : IsRational A := ⟨Aq, rfl⟩
  have hS_eq : S = mixedIntFeasibleSet A {0} b := by
    ext y
    simp only [S, Set.mem_ofPred_eq, mem_mixedIntFeasibleSet_iff, Pi.le_def,
      Set.mem_singleton_iff, forall_eq]
    have hmul : ∀ i : Fin 4, (A *ᵥ y) i ≤ b i ↔
        (match i with
        | 0 => -y 0 ≤ 0 | 1 => y 0 ≤ 1 | 2 => -y 1 ≤ 0 | 3 => y 1 ≤ 1) := fun i ↦ by
      fin_cases i <;> simp [A, Aq, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · rintro ⟨hy0, hy1_0, hy1_1⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> rw [hmul] <;> rcases hy0 with h | h <;> linarith
      · rcases hy0 with h | h
        · exact ⟨0, by simp [h]⟩
        · exact ⟨1, by simp [h]⟩
    · rintro ⟨hAy, z, hz⟩
      have h0 : 0 ≤ y 0 := by linarith [(hmul 0).mp (hAy 0)]
      have h1 : y 0 ≤ 1 := (hmul 1).mp (hAy 1)
      have h2 : 0 ≤ y 1 := by linarith [(hmul 2).mp (hAy 2)]
      have h3 : y 1 ≤ 1 := (hmul 3).mp (hAy 3)
      have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ h0 : (0 : ℝ) ≤ (z : ℝ))
      have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ h1 : (z : ℝ) ≤ (1 : ℝ))
      have hz01 : z = 0 ∨ z = 1 := by omega
      refine ⟨?_, h2, h3⟩
      rcases hz01 with rfl | rfl
      · exact Or.inl (by simpa using hz.symm)
      · exact Or.inr (by simpa using hz.symm)
  have hS_milp : IsMilpRepresentable S := by
    rw [hS_eq]; exact isMilpRepresentable_mixedIntFeasibleSet hA {0} b
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ S := ⟨Or.inl rfl, le_rfl, zero_le_one⟩
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ S := ⟨Or.inr rfl, le_rfl, zero_le_one⟩
  have hnot_conv : ¬ Convex ℝ S := fun hconv ↦ by
    have hmid : (1 / 2 : ℝ) • (![0, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) ∈ S :=
      hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
    have hm0 : ((1 / 2 : ℝ) • (![0, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ)) 0 =
        1 / 2 := by norm_num
    rcases hmid.1 with heq | heq <;> linarith
  exact ⟨S, ⟨![0, 0], h0⟩, hS_milp, hnot_conv⟩

/-- Negative separation witness in `Fin 2 → ℝ`: the open unit square `(0, 1)²` is not
MILP-representable because it fails universal finite linear attainment along `c = (1, 1)`. -/
theorem not_isMilpRepresentable_pi_Ioo_zero_one_fin_two :
    ¬ IsMilpRepresentable (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
  intro hmilp
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1
  have hne : S.Nonempty := ⟨fun _ ↦ 1 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨V, _, hV_sub, hleast⟩ := hmilp.exists_finset_isLeast_dotProduct hne
  let c : Fin 2 → ℝ := fun _ ↦ 1
  have hbdd : BddBelow ((c ⬝ᵥ ·) '' S) := ⟨0, fun _ ⟨y, hy, hyEq⟩ ↦ by
    rw [← hyEq]; simp only [c, dotProduct, Fin.sum_univ_two, one_mul]
    linarith [(hy 0 (Set.mem_univ 0)).1, (hy 1 (Set.mem_univ 1)).1]⟩
  obtain ⟨v, hv, hv_least⟩ := hleast c hbdd
  have hvS : v ∈ S := hV_sub hv
  let y : Fin 2 → ℝ := fun i ↦ v i / 2
  have hyS : y ∈ S := fun i hi ↦
    ⟨half_pos (hvS i hi).1, (div_lt_one (by norm_num)).mpr (by linarith [(hvS i hi).2])⟩
  have hv0_pos : 0 < v 0 := (hvS 0 (Set.mem_univ 0)).1
  have hv1_pos : 0 < v 1 := (hvS 1 (Set.mem_univ 1)).1
  have hle : c ⬝ᵥ v ≤ c ⬝ᵥ y := hv_least.2 ⟨y, hyS, rfl⟩
  simp only [c, y, dotProduct, Fin.sum_univ_two, one_mul] at hle
  linarith

/-- Sharpness witness for boundedness in `IsMilpRepresentable.isFiniteUnionPolyhedra_of_isBounded`:
the integer lattice `intPoints (Fin 1)` is MILP-representable, yet is not a finite union of real
polyhedra (every convex subset of `intPoints (Fin 1)` is a subsingleton). -/
theorem not_isFiniteUnionPolyhedra_intPoints_fin_one :
    IsMilpRepresentable (intPoints (Fin 1)) ∧ ¬ IsFiniteUnionPolyhedra (intPoints (Fin 1)) := by
  constructor
  · have heq : intPoints (Fin 1) =
        mixedIntFeasibleSet (0 : Matrix (Fin 0) (Fin 1) ℝ) Set.univ Fin.elim0 := by
      ext x; simp [mem_intPoints_iff]
    rw [heq]
    exact isMilpRepresentable_mixedIntFeasibleSet PaperLib.Matrix.isRational_zero Set.univ Fin.elim0
  · rintro ⟨k, r, A, b, hEq⟩
    have hsub (i : Fin k) : ((A i).halfspacePolyhedron (b i)).Subsingleton := by
      intro x hx y hy
      by_contra hne
      have h0ne : x 0 ≠ y 0 := fun h ↦ hne (funext fun j ↦ by fin_cases j; exact h)
      have hxI : x ∈ intPoints (Fin 1) := hEq.symm ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
      have hyI : y ∈ intPoints (Fin 1) := hEq.symm ▸ Set.mem_iUnion.mpr ⟨i, hy⟩
      obtain ⟨zx, hzx⟩ := mem_intPoints_iff.mp hxI 0
      obtain ⟨zy, hzy⟩ := mem_intPoints_iff.mp hyI 0
      have hz_ne : zx ≠ zy := fun h ↦ h0ne (by rw [← hzx, ← hzy, h])
      have ht_mem (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
          (1 - t) • x + t • y ∈ intPoints (Fin 1) :=
        hEq.symm ▸ Set.mem_iUnion.mpr ⟨i, (A i).convex_halfspacePolyhedron (b i) hx hy
          (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)⟩
      let t₀ : ℝ := 1 / (2 * |(zy - zx : ℤ)| : ℝ)
      have hdiff_pos : (0 : ℝ) < |(zy - zx : ℤ)| := by
        have hnz : (zy - zx : ℤ) ≠ 0 := sub_ne_zero.mpr hz_ne.symm
        exact_mod_cast abs_pos.mpr hnz
      have hdiff_ge1 : (1 : ℝ) ≤ |(zy - zx : ℤ)| := by
        have hnz : (zy - zx : ℤ) ≠ 0 := sub_ne_zero.mpr hz_ne.symm
        have h1 : (1 : ℤ) ≤ |zy - zx| := Int.one_le_abs hnz
        exact_mod_cast h1
      have ht0_pos : 0 < t₀ := by positivity
      have ht0_le : t₀ ≤ 1 := by
        dsimp [t₀]; rw [div_le_one (by positivity)]; linarith
      obtain ⟨zm, hzm⟩ := mem_intPoints_iff.mp (ht_mem t₀ ht0_pos.le ht0_le) 0
      have hval : ((zm - zx : ℤ) : ℝ) = t₀ * ((zy - zx : ℤ) : ℝ) := by
        simp only [Int.cast_sub, hzm, hzx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hzy]
        ring
      have habs : ((|zm - zx| : ℤ) : ℝ) = 1 / 2 := by
        rw [Int.cast_abs, hval, abs_mul, abs_of_pos ht0_pos, ← Int.cast_abs]
        dsimp [t₀]
        field_simp [hdiff_pos.ne']
      have h2eq : ((2 * |zm - zx| : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_ofNat, Int.cast_one, habs]; norm_num
      have h2int : (2 : ℤ) * |zm - zx| = 1 := Int.cast_injective h2eq
      omega
    have hfin : (intPoints (Fin 1)).Finite := by
      rw [hEq]; exact Set.finite_iUnion fun i ↦ (hsub i).finite
    have hinf : (intPoints (Fin 1)).Infinite :=
      Set.infinite_of_injective_forall_mem
        (f := fun z : ℤ ↦ fun _ : Fin 1 ↦ (z : ℝ))
        (fun a b hab ↦ Int.cast_injective (congrFun hab 0))
        (fun z ↦ mem_intPoints_iff.mpr fun _ ↦ ⟨z, rfl⟩)
    exact hinf hfin

/-- Combined positive and negative non-vacuity separation witness for `IsMilpRepresentable`
on `Fin 2 → ℝ`. -/
theorem exists_nontrivial_isMilpRepresentable_separation_fin_two :
    ∃ S₁ S₂ : Set (Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
      S₁.Nonempty ∧ IsMilpRepresentable S₁ ∧ ¬ Convex ℝ S₁ ∧
      S₂.Nonempty ∧ ¬ IsMilpRepresentable S₂ := by
  obtain ⟨S₁, hS₁_ne, hS₁_milp, hS₁_nconv⟩ :=
    exists_nontrivial_isMilpRepresentable_nonConvex_fin_two
  let S₂ : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1
  have hS₂_ne : S₂.Nonempty := ⟨fun _ ↦ 1 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  exact ⟨S₁, S₂, inferInstance, hS₁_ne, hS₁_milp, hS₁_nconv, hS₂_ne,
    not_isMilpRepresentable_pi_Ioo_zero_one_fin_two⟩

end Witnesses

end Optimization
