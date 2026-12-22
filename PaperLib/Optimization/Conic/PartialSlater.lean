/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.Spectrahedron

import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# Partial-Slater Strong Duality for Mixed Polyhedral and Semidefinite Conic Programs

Rockafellar's mixed polyhedral–nonpolyhedral strong duality theorem specialized to
finite-dimensional conic linear programs over the product cone
`(ProperCone.nonnegOrthant m).prodLp (ProperCone.psdCone n)` and linear optimization over
polyhedrally constrained spectrahedra under standard Lean axioms:

1. **Coordinate-free affine Farkas lemma (`Optimization.forall_inner_le_iff_exists_nonneg`)**: on
   any finite-dimensional real inner product space `F`, a linear inequality `⟪b, y⟫ ≤ d` is a
   consequence of a feasible finite system `∀ i: m, ⟪a i, y⟫ ≤ γ i` if and only if `(b, d)` is
   dominated by a nonnegative conic combination of `(a i, γ i)`.
2. **Partial dual Slater condition (`ProperCone.HasPartialDualSlater`)**: dual feasibility with
   nonnegative polyhedral slack `(c - A.adjoint y).fst ∈ ProperCone.nonnegOrthant m` and strictly
   positive definite matrix slack `((c - A.adjoint y).snd).toMatrix.PosDef`, requiring no interior
   point in the polyhedral coordinates (so implicit linear equalities `a_i^\top y = \gamma_i`
   encoded as pairs of opposite inequalities are permitted).
3. **Mixed conic primal attainment and zero duality gap**: Hahn–Banach separation on the open
   positive-definite cone combined with radial polyhedral perturbation and the affine Farkas lemma
   establishes primal attainment
   (`ProperCone.HasPartialDualSlater.exists_isPrimalOptimal_of_dualOptVal_lt_top`) and
   unconditional `EReal` strong duality
   (`ProperCone.HasPartialDualSlater.dualOptVal_eq_primalOptVal`).
4. **Polyhedral-spectrahedral strong duality (`Matrix.*_poly_spectrahedron_*`)**: explicit weak and
   strong duality characterizations for maximizing and minimizing `a ⬝ᵥ u` over
   `{u: ι → ℝ | D *ᵥ u ≤ rhs ∧ u ∈ Matrix.spectrahedron H₀ H}` when there exists `u₀` satisfying
   `D *ᵥ u₀ ≤ rhs` and `(Matrix.lmiEval H₀ H u₀).PosDef`.
5. **Boundary-polyhedral separation witnesses**: explicit mixed conic and polyhedral-spectrahedral
   programs with tight polyhedral equality constraints that violate full `ProperCone.HasDualSlater`
   while satisfying `ProperCone.HasPartialDualSlater` with zero finite duality gap.

## Main declarations

- **Coordinate-free affine Farkas lemma**:
  `Optimization.forall_inner_le_iff_exists_nonneg`.
- **Partial dual Slater condition and mixed conic strong duality**:
  `ProperCone.HasPartialDualSlater`, `ProperCone.hasPartialDualSlater_def`,
  `ProperCone.hasPartialDualSlater_iff`, `ProperCone.HasPartialDualSlater.dualFeasible_nonempty`,
  `ProperCone.hasPartialDualSlater_of_hasDualSlater`,
  `ProperCone.HasPartialDualSlater.exists_isPrimalOptimal_of_dualOptVal_lt_top`,
  `ProperCone.HasPartialDualSlater.dualOptVal_eq_primalOptVal`,
  `ProperCone.HasPartialDualSlater.exists_isPrimalOptimal_of_primalFeasible_nonempty`.
- **Polyhedral-spectrahedral weak and strong duality**:
  `Matrix.poly_spectrahedron_max_weak_duality`, `Matrix.poly_spectrahedron_min_weak_duality`,
  `Matrix.forall_mem_poly_spectrahedron_le_iff`, `Matrix.forall_mem_poly_spectrahedron_ge_iff`,
  `Matrix.sSup_poly_spectrahedron_eq_sInf`, `Matrix.sInf_poly_spectrahedron_eq_sSup`,
  `Matrix.sInf_ereal_poly_spectrahedron_eq_sSup`.
- **Boundary-polyhedral witnesses**:
  `ProperCone.exists_hasPartialDualSlater_not_hasDualSlater`,
  `Matrix.exists_poly_spectrahedron_tight_eq_strong_duality`.

 following R. T. Rockafellar, *Convex Analysis*,
Princeton University Press, 1970, Theorem 28.2:

-
  `Optimization.forall_inner_le_iff_exists_nonneg`.
-
  `ProperCone.HasPartialDualSlater`, `ProperCone.hasPartialDualSlater_def`,
  `ProperCone.hasPartialDualSlater_iff`, `ProperCone.HasPartialDualSlater.dualFeasible_nonempty`,
  `ProperCone.hasPartialDualSlater_of_hasDualSlater`.
-
  `ProperCone.HasPartialDualSlater.exists_isPrimalOptimal_of_dualOptVal_lt_top`,
  `ProperCone.HasPartialDualSlater.dualOptVal_eq_primalOptVal`,
  `ProperCone.HasPartialDualSlater.exists_isPrimalOptimal_of_primalFeasible_nonempty`.
-
  `Matrix.poly_spectrahedron_max_weak_duality`, `Matrix.poly_spectrahedron_min_weak_duality`,
  `Matrix.forall_mem_poly_spectrahedron_le_iff`, `Matrix.forall_mem_poly_spectrahedron_ge_iff`,
  `Matrix.sSup_poly_spectrahedron_eq_sInf`, `Matrix.sInf_poly_spectrahedron_eq_sSup`,
  `Matrix.sInf_ereal_poly_spectrahedron_eq_sSup`.
-
  `ProperCone.exists_hasPartialDualSlater_not_hasDualSlater`,
  `Matrix.exists_poly_spectrahedron_tight_eq_strong_duality`.

## References

* Benjamin Grimmer, Sunghyeon Jo, Chanwoo Park, *On Minimax Optimality and Uniqueness of
  Fixed-Step First-Order Methods for Smooth Convex Optimization*, arXiv:2609.07671 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped Pointwise

/-! ### 1. Coordinate-free affine Farkas lemma -/

namespace Optimization

/-- **Coordinate-free affine Farkas lemma** on a finite-dimensional real inner product space `F`:
if `{y : F | ∀ i : m, ⟪a i, y⟫ ≤ γ i}` is nonempty, then `⟪b, y⟫ ≤ d` holds on every solution of the
finite linear inequality system if and only if `b` is a nonnegative combination `∑ i, lam i • a i`
with `∑ i, lam i * γ i ≤ d`. -/
theorem forall_inner_le_iff_exists_nonneg {m F : Type*} [Fintype m]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {a : m → F} {γ : m → ℝ} (hne : ∃ y₀ : F, ∀ i : m, inner ℝ (a i) y₀ ≤ γ i)
    (b : F) (d : ℝ) :
    (∀ y : F, (∀ i : m, inner ℝ (a i) y ≤ γ i) → inner ℝ b y ≤ d) ↔
      ∃ lam : m → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i : m, lam i • a i = b ∧
        ∑ i : m, lam i * γ i ≤ d := by
  refine ⟨fun hvalid ↦ ?_, fun ⟨lam, hlam, hsum, hle⟩ y hy ↦ ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hne
    let g : m ⊕ Unit → WithLp 2 (F × ℝ) := Sum.elim
      (fun i ↦ WithLp.toLp 2 (a i, γ i)) (fun _ ↦ WithLp.toLp 2 (0, 1))
    have hmem : WithLp.toLp 2 (b, d) ∈ ProperCone.fgSpan g := by
      rw [← (ProperCone.fgSpan g).innerDual_innerDual, ProperCone.mem_innerDual]
      intro w hw; rw [SetLike.mem_coe, ProperCone.mem_innerDual_fgSpan_iff] at hw
      set u : F := w.ofLp.1; set τ : ℝ := w.ofLp.2
      have hτ_nn : 0 ≤ τ := by
        have h1 := hw (.inr ()); rw [WithLp.prod_inner_apply] at h1
        simpa only [g, Sum.elim_inr, WithLp.ofLp_toLp, inner_zero_left, zero_add,
          RCLike.inner_apply, conj_trivial, mul_one] using h1
      have hau : ∀ i : m, inner ℝ (a i) (-u) ≤ τ * γ i := fun i ↦ by
        have hi := hw (.inl i); rw [WithLp.prod_inner_apply] at hi
        simp only [g, Sum.elim_inl, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial] at hi
        rw [inner_neg_right]; linarith
      change 0 ≤ inner ℝ w (WithLp.toLp 2 (b, d))
      rw [WithLp.prod_inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      change 0 ≤ inner ℝ u b + d * τ
      rcases eq_or_lt_of_le hτ_nn with hτ0 | hτ_pos
      · rw [← hτ0, mul_zero, add_zero]
        have hbu : inner ℝ b (-u) ≤ 0 := by
          by_contra hpos; push Not at hpos
          let s : ℝ := (|d - inner ℝ b y₀| + 1) / inner ℝ b (-u)
          have hs : 0 < s := div_pos (by positivity) hpos
          have hy_feas : ∀ i : m, inner ℝ (a i) (y₀ + s • (-u)) ≤ γ i := fun i ↦ by
            rw [inner_add_right, inner_smul_right]
            have hi0 : inner ℝ (a i) (-u) ≤ 0 := by simpa [← hτ0] using hau i
            nlinarith [hy₀ i]
          have hbd := hvalid (y₀ + s • (-u)) hy_feas
          rw [inner_add_right, inner_smul_right] at hbd
          have hcancel : s * inner ℝ b (-u) = |d - inner ℝ b y₀| + 1 := by
            dsimp [s]; field_simp [hpos.ne']
          linarith [le_abs_self (d - inner ℝ b y₀)]
        rw [inner_neg_right, real_inner_comm] at hbu; linarith
      · have hy_feas : ∀ i : m, inner ℝ (a i) (τ⁻¹ • (-u)) ≤ γ i := fun i ↦ by
          rw [inner_smul_right, inv_mul_le_iff₀ hτ_pos]; exact hau i
        have hbd := hvalid (τ⁻¹ • (-u)) hy_feas
        rw [inner_smul_right, inv_mul_le_iff₀ hτ_pos, inner_neg_right, real_inner_comm] at hbd
        linarith
    obtain ⟨μ, hμ, hμ_eq⟩ := ProperCone.mem_fgSpan_iff.mp hmem
    refine ⟨fun i ↦ μ (.inl i), fun i ↦ hμ (.inl i), ?_, ?_⟩
    · have hfst := congrArg (WithLp.fstL 2 ℝ F ℝ) hμ_eq; rw [map_sum] at hfst
      simp only [map_smul, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, g,
        Sum.elim_inl, Sum.elim_inr] at hfst
      simpa using hfst
    · have hsnd := congrArg (WithLp.sndL 2 ℝ F ℝ) hμ_eq; rw [map_sum] at hsnd
      simp only [map_smul, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, g,
        Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hsnd
      have hsnd' : (∑ i : m, μ (.inl i) * γ i) + μ (.inr ()) * 1 = d := hsnd
      linarith [hμ (.inr ())]
  · rw [← hsum, sum_inner]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hle
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (hy i) (hlam i)

end Optimization

/-! ### 2. Partial dual Slater condition and mixed conic strong duality -/

namespace ProperCone

/-- **Partial dual Slater condition** for a mixed polyhedral–semidefinite conic program over the
product cone `(ProperCone.nonnegOrthant m).prodLp (ProperCone.psdCone n)`: existence of `y : F`
whose polyhedral slack `(c - A.adjoint y).fst` lies in `ProperCone.nonnegOrthant m` and whose
symmetric matrix slack `((c - A.adjoint y).snd).toMatrix` is strictly positive definite. -/
def HasPartialDualSlater (m n : Type*) [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F)
    (c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)) : Prop :=
  ∃ y : F, (c - A.adjoint y).fst ∈ nonnegOrthant m ∧
    ((c - A.adjoint y).snd).toMatrix.PosDef

theorem hasPartialDualSlater_def (m n : Type*) [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F)
    (c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)) :
    HasPartialDualSlater m n A c =
      (∃ y : F, (c - A.adjoint y).fst ∈ nonnegOrthant m ∧
        ((c - A.adjoint y).snd).toMatrix.PosDef) := by rfl

@[simp, grind =]
theorem hasPartialDualSlater_iff {m n : Type*} [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F}
    {c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)} :
    HasPartialDualSlater m n A c ↔
      ∃ y : F, (c - A.adjoint y).fst ∈ nonnegOrthant m ∧
        ((c - A.adjoint y).snd).toMatrix.PosDef := by rfl

private theorem mem_mixed_dualFeasible_iff {m n : Type*} [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F}
    {c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)} {y : F} :
    y ∈ ((nonnegOrthant m).prodLp (psdCone n)).dualFeasible A c ↔
      (c - A.adjoint y).fst ∈ nonnegOrthant m ∧
        (c - A.adjoint y).snd ∈ psdCone n := by
  rw [mem_dualFeasible_iff, innerDual_prodLp,
    (isSelfDual_nonnegOrthant m).innerDual_eq, innerDual_psdCone,
    mem_prodLp_iff]

/-- Partial dual Slater feasibility implies nonemptiness of the mixed conic dual feasible set. -/
theorem HasPartialDualSlater.dualFeasible_nonempty {m n : Type*} [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F}
    {c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)} (h : HasPartialDualSlater m n A c) :
    (((nonnegOrthant m).prodLp (psdCone n)).dualFeasible A c).Nonempty :=
  let ⟨y, hp, hs⟩ := h
  ⟨y, mem_mixed_dualFeasible_iff.mpr ⟨hp, mem_psdCone_iff.mpr hs.posSemidef⟩⟩

/-- Full `ProperCone.HasDualSlater` on `(nonnegOrthant m).prodLp (psdCone n)` implies
`ProperCone.HasPartialDualSlater`. -/
theorem hasPartialDualSlater_of_hasDualSlater {m n : Type*} [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F}
    {c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)}
    (h : ((nonnegOrthant m).prodLp (psdCone n)).HasDualSlater A c) :
    HasPartialDualSlater m n A c := by
  obtain ⟨y, hy⟩ := hasDualSlater_iff.mp h
  rw [innerDual_prodLp, (isSelfDual_nonnegOrthant m).innerDual_eq,
    innerDual_psdCone, mem_interior_prodLp_iff,
    mem_interior_psdCone_iff] at hy
  exact ⟨y, interior_subset hy.1, hy.2⟩

private def inlPolyLin (m n : Type*) :
    EuclideanSpace ℝ m →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) where
  toFun u := WithLp.toLp 2 (u, 0)
  map_add' _ _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (zero_add 0).symm)
  map_smul' r _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (smul_zero r).symm)

private lemma exists_psd_separator_of_disjoint {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : Set F} (hU_conv : Convex ℝ U) {y₁ ybar : F} (hy₁U : y₁ ∈ U) {H : F → SymmFrobenius n}
    (hH_aff : ∀ {w₁ w₂ : F} {u v : ℝ}, u + v = 1 → H (u • w₁ + v • w₂) = u • H w₁ + v • H w₂)
    (hybar_s : (H ybar).toMatrix.PosDef) (hdisj : ∀ y ∈ U, H y ∉ psdCone n) :
    ∃ X₀ ∈ psdCone n,
      0 < inner ℝ X₀ (H ybar) ∧ ∀ y ∈ U, inner ℝ X₀ (H y) ≤ 0 := by
  let S₁ : Set (SymmFrobenius n) := H '' U
  let S₂ : Set (SymmFrobenius n) := interior (psdCone n : Set (SymmFrobenius n))
  have hybar_int : H ybar ∈ S₂ := mem_interior_psdCone_iff.mpr hybar_s
  have hS₁_conv : Convex ℝ S₁ := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ u v hu hv huv
    exact ⟨u • w₁ + v • w₂, hU_conv hw₁ hw₂ hu hv huv, hH_aff huv⟩
  have h0_not_mem : (0 : SymmFrobenius n) ∉ S₂ - S₁ := by
    rintro ⟨Z, hZ, _, ⟨y, hyU, rfl⟩, hsub⟩
    exact hdisj y hyU ((sub_eq_zero.mp hsub).symm ▸ interior_subset hZ)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open
    ((psdCone n).convex.interior.sub hS₁_conv) (IsOpen.sub_right isOpen_interior)
    h0_not_mem
  let X₀ : SymmFrobenius n := (InnerProductSpace.toDual ℝ (SymmFrobenius n)).symm f
  have hsep : ∀ Z ∈ S₂, ∀ y ∈ U, inner ℝ X₀ (H y) < inner ℝ X₀ Z := fun Z hZ y hy ↦ by
    have hlt := hf _ (Set.sub_mem_sub hZ ⟨y, hy, rfl⟩)
    rw [map_zero, map_sub, ← InnerProductSpace.toDual_symm_apply,
      ← InnerProductSpace.toDual_symm_apply] at hlt
    linarith
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ by
    have hlt := hsep (H ybar) hybar_int y₁ hy₁U; simp [h0] at hlt
  have hX₀_psd : X₀ ∈ psdCone n := by
    rw [mem_psdCone_iff_forall_inner_nonneg]
    intro W hW; by_contra hneg; push Not at hneg
    let B : ℝ := inner ℝ X₀ (H ybar) - inner ℝ X₀ (H y₁)
    let t : ℝ := (|B| + 1) / (-inner ℝ X₀ W)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hZW : H ybar + t • W ∈ S₂ := by
      rw [mem_interior_psdCone_iff, map_add, map_smul]
      exact hybar_s.add_posSemidef ((mem_psdCone_iff.mp hW).smul ht.le)
    have hlt := hsep (H ybar + t • W) hZW y₁ hy₁U
    rw [inner_add_right, inner_smul_right] at hlt
    have hcancel : t * inner ℝ X₀ W = -(|B| + 1) := by dsimp [t]; field_simp [hneg.ne]
    linarith [le_abs_self B]
  have hHybar_pos : 0 < inner ℝ X₀ (H ybar) := by
    rw [real_inner_comm]
    exact inner_pos_of_mem_interior_of_mem_innerDual hybar_int
      ((innerDual_psdCone n).symm ▸ hX₀_psd) hX₀_ne
  refine ⟨X₀, hX₀_psd, hHybar_pos, fun y hy ↦ ?_⟩
  by_contra hpos; push Not at hpos
  let ε : ℝ := inner ℝ X₀ (H y) / (2 * inner ℝ X₀ (H ybar))
  have hε : 0 < ε := div_pos hpos (by positivity)
  have hεZ : ε • H ybar ∈ S₂ := by
    rw [mem_interior_psdCone_iff, map_smul]; exact hybar_s.smul hε
  have hlt := hsep (ε • H ybar) hεZ y hy
  rw [inner_smul_right] at hlt
  have hcancel : ε * inner ℝ X₀ (H ybar) = inner ℝ X₀ (H y) / 2 := by
    dsimp [ε]; field_simp [hHybar_pos.ne']
  linarith

/-- **Partial-Slater primal attainment**: for any finite-dimensional constraint space `F`, if
`ProperCone.HasPartialDualSlater m n A c` holds and the dual optimal value is `< ⊤`, then there
exists a primal optimal `x* ∈ (nonnegOrthant m).prodLp (psdCone n)` attaining `dualOptVal`. -/
theorem HasPartialDualSlater.exists_isPrimalOptimal_of_dualOptVal_lt_top
    {m n : Type*} [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F}
    {b : F} {c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)}
    (hD : HasPartialDualSlater m n A c)
    (hfin : ((nonnegOrthant m).prodLp (psdCone n)).dualOptVal A b c < ⊤) :
    ∃ x,
      ((nonnegOrthant m).prodLp (psdCone n)).IsPrimalOptimal A b c x ∧
        (inner ℝ c x : EReal) = ((nonnegOrthant m).prodLp (psdCone n)).dualOptVal A b c := by
  classical
  set K := (nonnegOrthant m).prodLp (psdCone n)
  obtain ⟨ybar, hybar_p, hybar_s⟩ := hD
  have hbot : ⊥ < K.dualOptVal A b c := bot_lt_dualOptVal_of_nonempty
    (HasPartialDualSlater.dualFeasible_nonempty ⟨ybar, hybar_p, hybar_s⟩)
  let d : ℝ := (K.dualOptVal A b c).toReal
  have hd : K.dualOptVal A b c = (d : EReal) := (EReal.coe_toReal hfin.ne hbot.ne').symm
  have hd_le : ∀ y ∈ K.dualFeasible A c, inner ℝ b y ≤ d := fun y hy ↦
    EReal.coe_le_coe_iff.mp ((le_dualOptVal_of_mem hy).trans_eq hd)
  let a_p (i : m) : F := A (inlPolyLin m n (EuclideanSpace.single i 1))
  have ha_p_inner : ∀ (i : m) (y : F), inner ℝ (a_p i) y = ((A.adjoint y).fst).ofLp i := by
    intro i y; rw [← A.adjoint_inner_right, WithLp.prod_inner_apply]
    simp [inlPolyLin, EuclideanSpace.inner_single_left]
  let P : Set F := {y : F | ∀ i : m, inner ℝ (a_p i) y ≤ c.fst.ofLp i}
  have hP_iff : ∀ y : F, y ∈ P ↔ (c - A.adjoint y).fst ∈ nonnegOrthant m := fun y ↦ by
    rw [mem_nonnegOrthant_iff]
    exact forall_congr' fun i ↦ by
      rw [ha_p_inner]; simp only [WithLp.sub_fst, WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg]
  have hybar_P : ybar ∈ P := (hP_iff ybar).mpr hybar_p
  have hP_conv : Convex ℝ P := fun y₁ hy₁ y₂ hy₂ u v hu hv huv i ↦ by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) hu)
      (mul_le_mul_of_nonneg_left (hy₂ i) hv)).trans_eq (by rw [← add_mul, huv, one_mul])
  let H (y : F) : SymmFrobenius n := (c - A.adjoint y).snd
  have hH_affine : ∀ {y₁ y₂ : F} {u v : ℝ}, u + v = 1 →
      H (u • y₁ + v • y₂) = u • H y₁ + v • H y₂ := fun {y₁ y₂ u v} huv ↦ by
    dsimp [H]; rw [map_add, map_smul, map_smul]
    change c.snd - (u • (A.adjoint y₁).snd + v • (A.adjoint y₂).snd) =
      u • (c.snd - (A.adjoint y₁).snd) + v • (c.snd - (A.adjoint y₂).snd)
    calc
      c.snd - (u • (A.adjoint y₁).snd + v • (A.adjoint y₂).snd) =
          (u + v) • c.snd - (u • (A.adjoint y₁).snd + v • (A.adjoint y₂).snd) := by
            rw [huv, one_smul]
      _ = u • (c.snd - (A.adjoint y₁).snd) + v • (c.snd - (A.adjoint y₂).snd) := by
            rw [add_smul, smul_sub, smul_sub]; abel
  let U : Set F := {y ∈ P | d < inner ℝ b y}
  suffices hcert : ∃ xstar ∈ K.primalFeasible A b, inner ℝ c xstar ≤ d by
    obtain ⟨xstar, hxstar_feas, hcx_le⟩ := hcert
    have heq_opt : K.primalOptVal A b c = (inner ℝ c xstar : EReal) :=
      le_antisymm (primalOptVal_le_of_mem hxstar_feas)
        (((EReal.coe_le_coe_iff.mpr hcx_le).trans_eq hd.symm).trans
          (K.dualOptVal_le_primalOptVal A b c))
    have heq_dual : (inner ℝ c xstar : EReal) = K.dualOptVal A b c :=
      le_antisymm ((EReal.coe_le_coe_iff.mpr hcx_le).trans_eq hd.symm)
        ((K.dualOptVal_le_primalOptVal A b c).trans_eq heq_opt)
    exact ⟨xstar, isPrimalOptimal_iff_primalOptVal_eq.mpr ⟨hxstar_feas, heq_opt⟩, heq_dual⟩
  have hex_X₀ : ∃ X₀ ∈ psdCone n,
      0 ≤ inner ℝ X₀ (H ybar) ∧ ∀ y ∈ P, 0 ≤ inner ℝ X₀ (H y) → inner ℝ b y ≤ d := by
    rcases U.eq_empty_or_nonempty with hU_empty | ⟨y₁, hy₁U⟩
    · refine ⟨0, (psdCone n).zero_mem, by simp, fun y hyP _ ↦ ?_⟩
      by_contra hgt; push Not at hgt; exact Set.notMem_empty y (hU_empty ▸ ⟨hyP, hgt⟩)
    · have hU_conv : Convex ℝ U := by
        rintro w₁ ⟨hw₁P, hw₁d⟩ w₂ ⟨hw₂P, hw₂d⟩ u v hu hv huv
        refine ⟨hP_conv hw₁P hw₂P hu hv huv, ?_⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        rcases eq_or_lt_of_le hu with rfl | hu'
        · rw [zero_add] at huv; subst huv; linarith
        · exact (by rw [← add_mul, huv, one_mul] : d = u * d + v * d).trans_lt
            (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁d hu')
              (mul_le_mul_of_nonneg_left hw₂d.le hv))
      obtain ⟨X₀, hX₀_psd, hHybar_pos, hU_nonpos⟩ :=
        exists_psd_separator_of_disjoint hU_conv hy₁U hH_affine hybar_s fun y ⟨hyP, hyd⟩ hy_s ↦
          not_le_of_gt hyd (hd_le y (mem_mixed_dualFeasible_iff.mpr ⟨(hP_iff y).mp hyP, hy_s⟩))
      refine ⟨X₀, hX₀_psd, hHybar_pos.le, fun y hyP hHy_nn ↦ ?_⟩
      by_contra hgt; push Not at hgt
      let gap : ℝ := inner ℝ b y - d
      have hgap : 0 < gap := sub_pos.mpr hgt
      let M : ℝ := |inner ℝ b y - inner ℝ b ybar| + 1
      let θ : ℝ := min (1 / 2) (gap / (2 * M))
      have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos hgap (by positivity))
      have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let yθ : F := (1 - θ) • y + θ • ybar
      have hyθ_d : d < inner ℝ b yθ := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have h₀ := mul_le_mul_of_nonneg_left (le_abs_self (inner ℝ b y - inner ℝ b ybar)) hθ_pos.le
        have h₁ : θ * |inner ℝ b y - inner ℝ b ybar| ≤ θ * M :=
          mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hθ_pos.le
        have h₂ : θ * M ≤ (gap / (2 * M)) * M :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by dsimp [M]; positivity)
        have h₃ : (gap / (2 * M)) * M = gap / 2 := by
          have hM : M ≠ 0 := by dsimp [M]; positivity
          field_simp [hM]
        have hcalc : (1 - θ) * inner ℝ b y + θ * inner ℝ b ybar =
            d + gap - θ * (inner ℝ b y - inner ℝ b ybar) := by dsimp [gap]; ring
        linarith
      have hle0 := hU_nonpos yθ ⟨hP_conv hyP hybar_P (by linarith) hθ_pos.le (by ring), hyθ_d⟩
      rw [hH_affine (by ring : (1 - θ) + θ = 1), inner_add_right, inner_smul_right,
        inner_smul_right] at hle0
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - θ) hHy_nn, mul_pos hθ_pos hHybar_pos]
  obtain ⟨X₀, hX₀_psd, hHybar_nn, hX₀_dom⟩ := hex_X₀
  let a_s : F := A (WithLp.toLp 2 (0, X₀))
  have ha_s_inner : ∀ y : F, inner ℝ X₀ (H y) = inner ℝ c.snd X₀ - inner ℝ a_s y := fun y ↦ by
    have hadj : inner ℝ a_s y = inner ℝ X₀ (A.adjoint y).snd := by
      rw [← A.adjoint_inner_right, WithLp.prod_inner_apply]; simp
    change inner ℝ X₀ (c.snd - (A.adjoint y).snd) = _
    rw [inner_sub_right, hadj, real_inner_comm c.snd X₀]
  let a_aug : m ⊕ Unit → F := Sum.elim a_p (fun _ ↦ a_s)
  let γ_aug : m ⊕ Unit → ℝ := Sum.elim (fun i ↦ c.fst.ofLp i) (fun _ ↦ inner ℝ c.snd X₀)
  have hybar_aug : ∀ k : m ⊕ Unit, inner ℝ (a_aug k) ybar ≤ γ_aug k := by
    rintro (i | ⟨⟨⟩⟩)
    · exact hybar_P i
    · dsimp [a_aug, γ_aug]; linarith [ha_s_inner ybar]
  have hall_aug : ∀ y : F, (∀ k : m ⊕ Unit, inner ℝ (a_aug k) y ≤ γ_aug k) →
      inner ℝ b y ≤ d := fun y hy ↦
    hX₀_dom y (fun i ↦ hy (.inl i)) (by
      have hs := hy (.inr ()); dsimp [a_aug, γ_aug] at hs; linarith [ha_s_inner y])
  obtain ⟨μ, hμ, hsum, hle⟩ :=
    (Optimization.forall_inner_le_iff_exists_nonneg ⟨ybar, hybar_aug⟩ b d).mp hall_aug
  let xp : EuclideanSpace ℝ m := ∑ i : m, μ (.inl i) • EuclideanSpace.single i 1
  let κ : ℝ := μ (.inr ())
  let xstar : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) := WithLp.toLp 2 (xp, κ • X₀)
  have hxp_apply : ∀ i : m, xp.ofLp i = μ (.inl i) := fun i ↦ by simp [xp, Pi.single_apply]
  have hxstar_K : xstar ∈ K :=
    ⟨fun i ↦ by change 0 ≤ xp.ofLp i; rw [hxp_apply]; exact hμ (.inl i),
      (psdCone n).smul_mem hX₀_psd (hμ (.inr ()))⟩
  have hAx : A xstar = b := by
    have hx_eq : xstar = inlPolyLin m n xp + κ • WithLp.toLp 2 (0, X₀) :=
      (WithLp.equiv 2 _).injective (Prod.ext (by simp [xstar, inlPolyLin])
        (by simp [xstar, inlPolyLin, κ]))
    rw [hx_eq, map_add, map_smul]; dsimp [xp]; rw [map_sum, map_sum]; simp_rw [map_smul]
    simpa only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, a_aug,
      Sum.elim_inl, Sum.elim_inr, κ] using hsum
  have hcx : inner ℝ c xstar ≤ d := by
    rw [WithLp.prod_inner_apply]
    simp only [xstar, inner_smul_right, PiLp.inner_apply, hxp_apply, RCLike.inner_apply,
      conj_trivial]
    have hle' : (∑ i : m, μ (.inl i) * c.fst.ofLp i) + κ * inner ℝ c.snd X₀ ≤ d := by
      simpa only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, γ_aug,
        Sum.elim_inl, Sum.elim_inr, κ] using hle
    exact hle'
  exact ⟨xstar, ⟨hxstar_K, hAx⟩, hcx⟩

/-- **Partial-Slater strong conic duality**: `ProperCone.HasPartialDualSlater m n A c` implies zero
conic duality gap `dualOptVal = primalOptVal` in `EReal` on `(nonnegOrthant m).prodLp (psdCone n)`.
-/
theorem HasPartialDualSlater.dualOptVal_eq_primalOptVal
    {m n : Type*} [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F}
    {b : F} {c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)}
    (hD : HasPartialDualSlater m n A c) :
    ((nonnegOrthant m).prodLp (psdCone n)).dualOptVal A b c =
      ((nonnegOrthant m).prodLp (psdCone n)).primalOptVal A b c := by
  set K := (nonnegOrthant m).prodLp (psdCone n)
  rcases eq_top_or_lt_top (K.dualOptVal A b c) with htop | hfin
  · exact le_antisymm (K.dualOptVal_le_primalOptVal A b c) (htop ▸ le_top)
  · obtain ⟨x, hxOpt, hxEq⟩ := hD.exists_isPrimalOptimal_of_dualOptVal_lt_top hfin
    exact hxEq.symm.trans (isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2.symm

/-- Under `ProperCone.HasPartialDualSlater` and primal feasibility, a primal optimal solution exists
and attains `dualOptVal`. -/
theorem HasPartialDualSlater.exists_isPrimalOptimal_of_primalFeasible_nonempty
    {m n : Type*} [Fintype m] [Fintype n]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] F}
    {b : F} {c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)}
    (hD : HasPartialDualSlater m n A c)
    (hP : (((nonnegOrthant m).prodLp (psdCone n)).primalFeasible A b).Nonempty) :
    ∃ x,
      ((nonnegOrthant m).prodLp (psdCone n)).IsPrimalOptimal A b c x ∧
        (inner ℝ c x : EReal) = ((nonnegOrthant m).prodLp (psdCone n)).dualOptVal A b c :=
  hD.exists_isPrimalOptimal_of_dualOptVal_lt_top (dualOptVal_lt_top_of_primalFeasible_nonempty hP)

end ProperCone

/-! ### 3. Polyhedral-spectrahedral weak and strong duality -/

namespace Matrix

private noncomputable def polyLmiCLM {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (D : Matrix m ι ℝ) (H : ι → Matrix n n ℝ) :
    WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →L[ℝ] EuclideanSpace ℝ ι :=
  let L : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun z := WithLp.toLp 2 fun l : ι ↦
        (Dᵀ *ᵥ z.fst.ofLp) l - (H l * z.snd.toMatrix).trace
      map_add' _ _ := by
        ext l; simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.add_fst, WithLp.add_snd,
          mulVec_add, map_add, Matrix.mul_add, trace_add]; ring
      map_smul' _ _ := by
        ext l; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.smul_fst,
          WithLp.smul_snd, mulVec_smul, map_smul, Matrix.mul_smul, trace_smul,
          RingHom.id_apply]; ring }
  { toLinearMap := L, cont := LinearMap.continuous_of_finiteDimensional L }

private lemma polyLmiCLM_apply {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (D : Matrix m ι ℝ) (H : ι → Matrix n n ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n)) (l : ι) :
    (polyLmiCLM D H z).ofLp l = (Dᵀ *ᵥ z.fst.ofLp) l - (H l * z.snd.toMatrix).trace := by rfl

private lemma adjoint_polyLmiCLM {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (D : Matrix m ι ℝ) {H : ι → Matrix n n ℝ} (hH : ∀ l, (H l).IsHermitian)
    (y : EuclideanSpace ℝ ι) :
    ((polyLmiCLM D H).adjoint y).fst = WithLp.toLp 2 (D *ᵥ y.ofLp) ∧
      ((polyLmiCLM D H).adjoint y).snd.toMatrix = -(∑ l : ι, y.ofLp l • H l) := by
  let S : SymmFrobenius n :=
    -(∑ l : ι, y.ofLp l • SymmFrobenius.ofIsSymm (H l) (isHermitian_iff_isSymm.mp (hH l)))
  have hadj : (polyLmiCLM D H).adjoint y = WithLp.toLp 2 (WithLp.toLp 2 (D *ᵥ y.ofLp), S) := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, WithLp.prod_inner_apply]
    simp only [polyLmiCLM_apply, RCLike.inner_apply, conj_trivial]
    have h₁ : inner ℝ (WithLp.toLp 2 (D *ᵥ y.ofLp) : EuclideanSpace ℝ m) z.ofLp.1 =
        ∑ l : ι, y.ofLp l * (Dᵀ *ᵥ z.fst.ofLp) l := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, mulVec, dotProduct, transpose_apply]
      calc
        ∑ i : m, z.ofLp.1.ofLp i * ∑ l : ι, D i l * y.ofLp l =
          ∑ i : m, ∑ l : ι, y.ofLp l * (D i l * z.fst.ofLp i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
              change z.fst.ofLp i * (D i l * y.ofLp l) = y.ofLp l * (D i l * z.fst.ofLp i); ring
        _ = ∑ l : ι, y.ofLp l * ∑ i : m, D i l * z.fst.ofLp i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have h₂ : inner ℝ S z.ofLp.2 = -(∑ l : ι, y.ofLp l * (H l * z.snd.toMatrix).trace) := by
      dsimp [S]; rw [inner_neg_left, sum_inner]; congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, SymmFrobenius.inner_eq_trace_mul,
        SymmFrobenius.toMatrix_ofIsSymm]
    rw [h₁, h₂, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hadj]; exact ⟨rfl, by simp [S, SymmFrobenius.toMatrix_ofIsSymm]⟩

/-- Weak duality for maximizing `a ⬝ᵥ u` over `{u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}`. -/
theorem poly_spectrahedron_max_weak_duality {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {D : Matrix m ι ℝ} {rhs w : m → ℝ} {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    {a u : ι → ℝ} {Z : Matrix n n ℝ}
    (hu_poly : D *ᵥ u ≤ rhs) (hu_sdp : u ∈ spectrahedron H₀ H)
    (hw : 0 ≤ w) (hZ : Z.PosSemidef)
    (heq : ∀ l : ι, (Dᵀ *ᵥ w) l - (H l * Z).trace = a l) :
    dotProduct a u ≤ dotProduct w rhs + (H₀ * Z).trace := by
  have htr : 0 ≤ (lmiEval H₀ H u * Z).trace := hu_sdp.trace_mul_nonneg hZ
  have hpoly : 0 ≤ dotProduct w (rhs - D *ᵥ u) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sub_nonneg.mpr (hu_poly i))
  have hid : (lmiEval H₀ H u * Z).trace + dotProduct w (rhs - D *ᵥ u) =
      dotProduct w rhs + (H₀ * Z).trace - dotProduct a u := by
    rw [lmiEval_def, add_mul, trace_add, Finset.sum_mul, trace_sum, dotProduct_sub]
    have h₁ : ∑ l : ι, ((u l • H l) * Z).trace = ∑ l : ι, u l * (H l * Z).trace :=
      Finset.sum_congr rfl fun l _ ↦ by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
    have h₂ : dotProduct w (D *ᵥ u) = ∑ l : ι, u l * (Dᵀ *ᵥ w) l := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]; rfl
    have h₃ : dotProduct a u = ∑ l : ι, u l * ((Dᵀ *ᵥ w) l - (H l * Z).trace) := by
      simp only [dotProduct, ← heq]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h₁, h₂, h₃]
    have hcomb : (∑ l : ι, u l * (H l * Z).trace) - (∑ l : ι, u l * (Dᵀ *ᵥ w) l) +
        ∑ l : ι, u l * ((Dᵀ *ᵥ w) l - (H l * Z).trace) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    linarith
  linarith

/-- Weak duality for minimizing `a ⬝ᵥ u` over `{u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}`. -/
theorem poly_spectrahedron_min_weak_duality {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {D : Matrix m ι ℝ} {rhs w : m → ℝ} {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    {a u : ι → ℝ} {Z : Matrix n n ℝ}
    (hu_p : D *ᵥ u ≤ rhs) (hu_s : u ∈ spectrahedron H₀ H) (hw : 0 ≤ w) (hZ : Z.PosSemidef)
    (heq : ∀ l : ι, (H l * Z).trace - (Dᵀ *ᵥ w) l = a l) :
    -dotProduct w rhs - (H₀ * Z).trace ≤ dotProduct a u := by
  have h := poly_spectrahedron_max_weak_duality (a := -a) hu_p hu_s hw hZ
    fun l ↦ by simp only [Pi.neg_apply]; linarith [heq l]
  rw [neg_dotProduct] at h; linarith

/-- **Partial-Slater support-bound characterization (maximization form)**: when there exists `u₀`
with `D *ᵥ u₀ ≤ rhs` and `(lmiEval H₀ H u₀).PosDef`, `a ⬝ᵥ u ≤ t` holds on the polyhedrally
constrained spectrahedron if and only if a nonnegative multiplier `w` and positive semidefinite
matrix `Z` certify the upper bound `w ⬝ᵥ rhs + (H₀ * Z).trace ≤ t`. -/
theorem forall_mem_poly_spectrahedron_le_iff {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {D : Matrix m ι ℝ} {rhs : m → ℝ} {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (hSlater : ∃ u₀ : ι → ℝ, D *ᵥ u₀ ≤ rhs ∧ (lmiEval H₀ H u₀).PosDef)
    (a : ι → ℝ) (t : ℝ) :
    (∀ u : ι → ℝ, D *ᵥ u ≤ rhs → u ∈ spectrahedron H₀ H → dotProduct a u ≤ t) ↔
      ∃ (w : m → ℝ) (Z : Matrix n n ℝ), 0 ≤ w ∧ Z.PosSemidef ∧
        (∀ l : ι, (Dᵀ *ᵥ w) l - (H l * Z).trace = a l) ∧
        dotProduct w rhs + (H₀ * Z).trace ≤ t := by
  refine ⟨fun hle ↦ ?_, fun ⟨w, Z, hw, hZ, heq, hval⟩ u hu_p hu_s ↦
    (poly_spectrahedron_max_weak_duality hu_p hu_s hw hZ heq).trans hval⟩
  let A := polyLmiCLM D H
  let c : WithLp 2 (EuclideanSpace ℝ m × SymmFrobenius n) :=
    WithLp.toLp 2 (WithLp.toLp 2 rhs, SymmFrobenius.ofIsSymm H₀ (isHermitian_iff_isSymm.mp hH₀))
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  have hslack : ∀ y : EuclideanSpace ℝ ι,
      ((c - A.adjoint y).fst ∈ ProperCone.nonnegOrthant m ↔ D *ᵥ y.ofLp ≤ rhs) ∧
        ((c - A.adjoint y).snd).toMatrix = lmiEval H₀ H y.ofLp := fun y ↦ by
    obtain ⟨hfst, hsnd⟩ := adjoint_polyLmiCLM D hH y
    refine ⟨?_, ?_⟩
    · rw [ProperCone.mem_nonnegOrthant_iff]; refine forall_congr' fun i ↦ ?_
      change 0 ≤ rhs i - ((A.adjoint y).fst).ofLp i ↔ (D *ᵥ y.ofLp) i ≤ rhs i
      rw [hfst, WithLp.ofLp_toLp, sub_nonneg]
    · change (c.snd - (A.adjoint y).snd).toMatrix = _
      rw [map_sub, hsnd, sub_neg_eq_add, lmiEval_def]; rfl
  have hPS : ProperCone.HasPartialDualSlater m n A c := by
    obtain ⟨u₀, hu₀_p, hu₀_pd⟩ := hSlater
    exact ⟨WithLp.toLp 2 u₀, (hslack (WithLp.toLp 2 u₀)).1.mpr hu₀_p,
      by rw [(hslack (WithLp.toLp 2 u₀)).2]; exact hu₀_pd⟩
  have hd_le :
      ((ProperCone.nonnegOrthant m).prodLp (ProperCone.psdCone n)).dualOptVal A b c ≤
        (t : EReal) := by
    rw [ProperCone.dualOptVal_le_iff]; intro y hy
    rw [ProperCone.mem_mixed_dualFeasible_iff, (hslack y).1, ProperCone.mem_psdCone_iff,
      (hslack y).2, ← mem_spectrahedron_iff] at hy
    have hby : inner ℝ b y = dotProduct a y.ofLp := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [b, mul_comm]
    rw [hby]; exact EReal.coe_le_coe_iff.mpr (hle y.ofLp hy.1 hy.2)
  obtain ⟨z, hzOpt, hzVal⟩ :=
    hPS.exists_isPrimalOptimal_of_dualOptVal_lt_top (hd_le.trans_lt (EReal.coe_lt_top t))
  refine ⟨z.fst.ofLp, z.snd.toMatrix, fun i ↦ hzOpt.1.1.1 i, hzOpt.1.1.2,
    fun l ↦ congrFun (congrArg WithLp.ofLp hzOpt.1.2) l, ?_⟩
  have hcz : inner ℝ c z = dotProduct z.fst.ofLp rhs + (H₀ * z.snd.toMatrix).trace := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, SymmFrobenius.inner_eq_trace_mul]
    simp only [c, SymmFrobenius.toMatrix_ofIsSymm, RCLike.inner_apply, conj_trivial, dotProduct]
    rfl
  linarith [EReal.coe_le_coe_iff.mp (hzVal.trans_le hd_le)]

/-- **Partial-Slater lower-bound characterization (minimization form)**: when there exists `u₀`
with `D *ᵥ u₀ ≤ rhs` and `(lmiEval H₀ H u₀).PosDef`, `t ≤ a ⬝ᵥ u` holds on the polyhedrally
constrained spectrahedron if and only if a nonnegative multiplier `w` and positive semidefinite
matrix `Z` certify the lower bound `t ≤ -w ⬝ᵥ rhs - (H₀ * Z).trace`. -/
theorem forall_mem_poly_spectrahedron_ge_iff {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {D : Matrix m ι ℝ} {rhs : m → ℝ} {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (hSlater : ∃ u₀ : ι → ℝ, D *ᵥ u₀ ≤ rhs ∧ (lmiEval H₀ H u₀).PosDef)
    (a : ι → ℝ) (t : ℝ) :
    (∀ u : ι → ℝ, D *ᵥ u ≤ rhs → u ∈ spectrahedron H₀ H → t ≤ dotProduct a u) ↔
      ∃ (w : m → ℝ) (Z : Matrix n n ℝ), 0 ≤ w ∧ Z.PosSemidef ∧
        (∀ l : ι, (H l * Z).trace - (Dᵀ *ᵥ w) l = a l) ∧
        t ≤ -dotProduct w rhs - (H₀ * Z).trace := by
  have hequiv :
      (∀ u : ι → ℝ, D *ᵥ u ≤ rhs → u ∈ spectrahedron H₀ H → t ≤ dotProduct a u) ↔
        (∀ u : ι → ℝ, D *ᵥ u ≤ rhs → u ∈ spectrahedron H₀ H → dotProduct (-a) u ≤ -t) :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by
      rw [neg_dotProduct, neg_le_neg_iff]
  rw [hequiv, forall_mem_poly_spectrahedron_le_iff hH₀ hH hSlater (-a) (-t)]
  refine exists_congr fun w ↦ exists_congr fun Z ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr ?_ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact forall_congr' fun l ↦ by simp only [Pi.neg_apply]; constructor <;> intro h <;> linarith

/-- **Real strong duality (maximization form)** over `{u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}`
under partial Slater strict feasibility and upper boundedness. -/
theorem sSup_poly_spectrahedron_eq_sInf {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {D : Matrix m ι ℝ} {rhs : m → ℝ} {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (hSlater : ∃ u₀ : ι → ℝ, D *ᵥ u₀ ≤ rhs ∧ (lmiEval H₀ H u₀).PosDef) (a : ι → ℝ)
    (hbdd : BddAbove ((fun u ↦ dotProduct a u) '' {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H})) :
    sSup ((fun u ↦ dotProduct a u) '' {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}) =
      sInf ((fun p : (m → ℝ) × Matrix n n ℝ ↦ dotProduct p.1 rhs + (H₀ * p.2).trace) ''
        {p | 0 ≤ p.1 ∧ p.2.PosSemidef ∧ ∀ l : ι, (Dᵀ *ᵥ p.1) l - (H l * p.2).trace = a l}) := by
  let S : Set ℝ := (fun u ↦ dotProduct a u) '' {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}
  obtain ⟨u₀, hu₀_p, hu₀_pd⟩ := hSlater
  obtain ⟨w₀, Z₀, hw₀, hZ₀, heq₀, hle₀⟩ :=
    (forall_mem_poly_spectrahedron_le_iff hH₀ hH ⟨u₀, hu₀_p, hu₀_pd⟩ a (sSup S)).mp
      fun u hp hs ↦ le_csSup hbdd ⟨u, ⟨hp, hs⟩, rfl⟩
  have hTbdd :
      BddBelow ((fun p : (m → ℝ) × Matrix n n ℝ ↦ dotProduct p.1 rhs + (H₀ * p.2).trace) ''
        {p | 0 ≤ p.1 ∧ p.2.PosSemidef ∧ ∀ l : ι, (Dᵀ *ᵥ p.1) l - (H l * p.2).trace = a l}) :=
    ⟨dotProduct a u₀, by
      rintro _ ⟨⟨w, Z⟩, ⟨hw, hZ, heq⟩, rfl⟩
      exact poly_spectrahedron_max_weak_duality hu₀_p hu₀_pd.posSemidef hw hZ heq⟩
  refine le_antisymm (le_csInf ⟨_, (w₀, Z₀), ⟨hw₀, hZ₀, heq₀⟩, rfl⟩ ?_)
    ((csInf_le hTbdd ⟨(w₀, Z₀), ⟨hw₀, hZ₀, heq₀⟩, rfl⟩).trans hle₀)
  rintro _ ⟨⟨w, Z⟩, ⟨hw, hZ, heq⟩, rfl⟩
  refine csSup_le ⟨dotProduct a u₀, u₀, ⟨hu₀_p, hu₀_pd.posSemidef⟩, rfl⟩ ?_
  rintro _ ⟨u, ⟨hu_p, hu_s⟩, rfl⟩; exact poly_spectrahedron_max_weak_duality hu_p hu_s hw hZ heq

/-- **Real strong duality (minimization form)** over `{u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}`
under partial Slater strict feasibility and lower boundedness. -/
theorem sInf_poly_spectrahedron_eq_sSup {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {D : Matrix m ι ℝ} {rhs : m → ℝ} {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (hSlater : ∃ u₀ : ι → ℝ, D *ᵥ u₀ ≤ rhs ∧ (lmiEval H₀ H u₀).PosDef) (a : ι → ℝ)
    (hbdd : BddBelow ((fun u ↦ dotProduct a u) '' {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H})) :
    sInf ((fun u ↦ dotProduct a u) '' {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}) =
      sSup ((fun p : (m → ℝ) × Matrix n n ℝ ↦ -dotProduct p.1 rhs - (H₀ * p.2).trace) ''
        {p | 0 ≤ p.1 ∧ p.2.PosSemidef ∧ ∀ l : ι, (H l * p.2).trace - (Dᵀ *ᵥ p.1) l = a l}) := by
  let S : Set ℝ := (fun u ↦ dotProduct a u) '' {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}
  obtain ⟨u₀, hu₀_p, hu₀_pd⟩ := hSlater
  obtain ⟨w₀, Z₀, hw₀, hZ₀, heq₀, hge₀⟩ :=
    (forall_mem_poly_spectrahedron_ge_iff hH₀ hH ⟨u₀, hu₀_p, hu₀_pd⟩ a (sInf S)).mp
      fun u hp hs ↦ csInf_le hbdd ⟨u, ⟨hp, hs⟩, rfl⟩
  have hTbdd : BddAbove
      ((fun p : (m → ℝ) × Matrix n n ℝ ↦ -dotProduct p.1 rhs - (H₀ * p.2).trace) ''
        {p | 0 ≤ p.1 ∧ p.2.PosSemidef ∧ ∀ l : ι, (H l * p.2).trace - (Dᵀ *ᵥ p.1) l = a l}) :=
    ⟨dotProduct a u₀, by
      rintro _ ⟨⟨w, Z⟩, ⟨hw, hZ, heq⟩, rfl⟩
      exact poly_spectrahedron_min_weak_duality hu₀_p hu₀_pd.posSemidef hw hZ heq⟩
  refine le_antisymm (hge₀.trans (le_csSup hTbdd ⟨(w₀, Z₀), ⟨hw₀, hZ₀, heq₀⟩, rfl⟩))
    (csSup_le ⟨_, (w₀, Z₀), ⟨hw₀, hZ₀, heq₀⟩, rfl⟩ ?_)
  rintro _ ⟨⟨w, Z⟩, ⟨hw, hZ, heq⟩, rfl⟩
  refine le_csInf ⟨dotProduct a u₀, u₀, ⟨hu₀_p, hu₀_pd.posSemidef⟩, rfl⟩ ?_
  rintro _ ⟨u, ⟨hu_p, hu_s⟩, rfl⟩; exact poly_spectrahedron_min_weak_duality hu_p hu_s hw hZ heq

/-- **Unconditional `EReal` strong duality (minimization form)** over
`{u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}` under partial Slater strict feasibility. -/
theorem sInf_ereal_poly_spectrahedron_eq_sSup {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {D : Matrix m ι ℝ} {rhs : m → ℝ} {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (hSlater : ∃ u₀ : ι → ℝ, D *ᵥ u₀ ≤ rhs ∧ (lmiEval H₀ H u₀).PosDef) (a : ι → ℝ) :
    sInf ((fun u : ι → ℝ ↦ ((dotProduct a u : ℝ) : EReal)) ''
        {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}) =
      sSup ((fun p : (m → ℝ) × Matrix n n ℝ ↦
          ((-dotProduct p.1 rhs - (H₀ * p.2).trace : ℝ) : EReal)) ''
        {p | 0 ≤ p.1 ∧ p.2.PosSemidef ∧ ∀ l : ι, (H l * p.2).trace - (Dᵀ *ᵥ p.1) l = a l}) := by
  set S : Set EReal := (fun u : ι → ℝ ↦ ((dotProduct a u : ℝ) : EReal)) ''
    {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}
  set T : Set EReal := (fun p : (m → ℝ) × Matrix n n ℝ ↦
      ((-dotProduct p.1 rhs - (H₀ * p.2).trace : ℝ) : EReal)) ''
    {p | 0 ≤ p.1 ∧ p.2.PosSemidef ∧ ∀ l : ι, (H l * p.2).trace - (Dᵀ *ᵥ p.1) l = a l}
  have hge : sSup T ≤ sInf S := by
    refine sSup_le ?_; rintro _ ⟨⟨w, Z⟩, ⟨hw, hZ, heq⟩, rfl⟩
    refine le_sInf ?_; rintro _ ⟨u, ⟨hu_p, hu_s⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (poly_spectrahedron_min_weak_duality hu_p hu_s hw hZ heq)
  rcases eq_bot_or_bot_lt (sInf S) with hbot | hfin_bot
  · rw [hbot]; exact le_antisymm bot_le (hbot ▸ hge)
  · obtain ⟨u₀, hu₀_p, hu₀_pd⟩ := hSlater
    have htop : sInf S < ⊤ := (sInf_le (⟨u₀, ⟨hu₀_p, hu₀_pd.posSemidef⟩, rfl⟩ : _ ∈ S)).trans_lt
      (EReal.coe_lt_top (dotProduct a u₀))
    let t : ℝ := (sInf S).toReal
    have ht : sInf S = (t : EReal) := (EReal.coe_toReal htop.ne hfin_bot.ne').symm
    obtain ⟨w, Z, hw, hZ, heq, hval⟩ :=
      (forall_mem_poly_spectrahedron_ge_iff hH₀ hH ⟨u₀, hu₀_p, hu₀_pd⟩ a t).mp fun u hp hs ↦
        EReal.coe_le_coe_iff.mp (ht ▸ sInf_le (⟨u, ⟨hp, hs⟩, rfl⟩ : _ ∈ S))
    exact le_antisymm (ht.trans_le ((EReal.coe_le_coe_iff.mpr hval).trans
      (le_sSup (⟨(w, Z), ⟨hw, hZ, heq⟩, rfl⟩ : _ ∈ T)))) hge

/-- **Polyhedral-spectrahedral tight-equality witness**: maximizing `u₁` over `{u : Fin 2 → ℝ |
D *ᵥ u ≤ 0 ∧ u ∈ spectrahedron H₀ H}` with two-sided polyhedral equality `u₀ ≤ 0 ∧ -u₀ ≤ 0` and LMI
`1 - u₁ ≥ 0` has empty polyhedral interior (`¬ ∃ u, ∀ i, (D *ᵥ u) i < rhs i`), satisfies partial
Slater at `u₀ = 0`, and attains exact primal–dual optimum `1`. -/
theorem exists_poly_spectrahedron_tight_eq_strong_duality :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (rhs a : Fin 2 → ℝ)
      (H₀ : Matrix (Fin 1) (Fin 1) ℝ) (H : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      H₀.IsHermitian ∧ (∀ l, (H l).IsHermitian) ∧
      (¬ ∃ u : Fin 2 → ℝ, ∀ i : Fin 2, (D *ᵥ u) i < rhs i) ∧
      (∃ u₀ : Fin 2 → ℝ, D *ᵥ u₀ ≤ rhs ∧ (lmiEval H₀ H u₀).PosDef) ∧
      sSup ((fun u ↦ dotProduct a u) '' {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}) = 1 ∧
      sInf ((fun p : (Fin 2 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ ↦
            dotProduct p.1 rhs + (H₀ * p.2).trace) ''
          {p | 0 ≤ p.1 ∧ p.2.PosSemidef ∧
            ∀ l : Fin 2, (Dᵀ *ᵥ p.1) l - (H l * p.2).trace = a l}) = 1 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0
  let rhs : Fin 2 → ℝ := 0
  let a : Fin 2 → ℝ := fun l ↦ if l = 0 then 0 else 1
  let H₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let H : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun l ↦ if l = 1 then -1 else 0
  have hH₀_herm : H₀.IsHermitian := isHermitian_one
  have hH_herm : ∀ l : Fin 2, (H l).IsHermitian := fun l ↦ by
    fin_cases l <;> simp [H]
  have hDu : ∀ (u : Fin 2 → ℝ), (D *ᵥ u) 0 = u 0 ∧ (D *ᵥ u) 1 = -u 0 := fun u ↦ by
    simp [D, mulVec, dotProduct]
  have hno_strict : ¬ ∃ u : Fin 2 → ℝ, ∀ i : Fin 2, (D *ᵥ u) i < rhs i := by
    rintro ⟨u, hu⟩
    have h0 := hu 0; have h1 := hu 1
    rw [(hDu u).1] at h0; rw [(hDu u).2] at h1
    simp only [rhs, Pi.zero_apply] at h0 h1; linarith
  have hSlater : ∃ u₀ : Fin 2 → ℝ, D *ᵥ u₀ ≤ rhs ∧ (lmiEval H₀ H u₀).PosDef :=
    ⟨0, by simp [rhs], by rw [lmiEval_zero]; exact PosDef.one⟩
  have hu1_le : ∀ {u : Fin 2 → ℝ}, u ∈ spectrahedron H₀ H → u 1 ≤ 1 := fun {u} hu ↦ by
    have hdiag : 0 ≤ lmiEval H₀ H u 0 0 := by
      simpa [dotProduct, mulVec] using hu.dotProduct_mulVec_nonneg (1 : Fin 1 → ℝ)
    have heval : lmiEval H₀ H u 0 0 = 1 - u 1 := by
      simp [H₀, H, Fin.sum_univ_two]; ring
    linarith
  have hbdd : BddAbove ((fun u ↦ dotProduct a u) ''
      {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, ⟨_, hu_s⟩, rfl⟩
    have hau : dotProduct a u = u 1 := by simp [a, dotProduct]
    exact hau.trans_le (hu1_le hu_s)
  have hsSup : sSup ((fun u ↦ dotProduct a u) ''
      {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H}) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, ⟨by simp [rhs],
        by rw [zero_mem_spectrahedron_iff]; exact PosDef.one.posSemidef⟩,
        by simp [a, dotProduct]⟩ ?_
      rintro _ ⟨u, ⟨_, hu_s⟩, rfl⟩
      have hau : dotProduct a u = u 1 := by simp [a, dotProduct]
      exact hau.trans_le (hu1_le hu_s)
    · let ustar : Fin 2 → ℝ := fun l ↦ if l = 0 then 0 else 1
      have hustar_mem : ustar ∈ {u | D *ᵥ u ≤ rhs ∧ u ∈ spectrahedron H₀ H} := by
        refine ⟨fun i ↦ by fin_cases i <;> simp [D, rhs, ustar, mulVec, dotProduct], ?_⟩
        rw [mem_spectrahedron_iff]
        have hz : lmiEval H₀ H ustar = 0 := by
          ext i j; fin_cases i; fin_cases j; simp [H₀, H, ustar, Fin.sum_univ_two]
        rw [hz]; exact PosSemidef.zero
      refine le_trans ?_ (le_csSup hbdd ⟨ustar, hustar_mem, rfl⟩)
      simp [a, ustar, dotProduct]
  have hduality := sSup_poly_spectrahedron_eq_sInf hH₀_herm hH_herm hSlater a hbdd
  exact ⟨D, rhs, a, H₀, H, hH₀_herm, hH_herm, hno_strict, hSlater, hsSup,
    hduality.symm.trans hsSup⟩

end Matrix

/-! ### 4. Boundary-polyhedral mixed conic separation witness -/

namespace ProperCone

/-- **Boundary-polyhedral separation witness**: a mixed conic program on
`(nonnegOrthant (Fin 2)).prodLp (psdCone (Fin 2))` with tight polyhedral equality constraints
failing full `ProperCone.HasDualSlater` yet satisfying `ProperCone.HasPartialDualSlater` with zero
finite duality gap. -/
theorem exists_hasPartialDualSlater_not_hasDualSlater :
    ∃ (A : WithLp 2 (EuclideanSpace ℝ (Fin 2) × SymmFrobenius (Fin 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1))
      (c : WithLp 2 (EuclideanSpace ℝ (Fin 2) × SymmFrobenius (Fin 2))),
      HasPartialDualSlater (Fin 2) (Fin 2) A c ∧
      ¬ ((nonnegOrthant (Fin 2)).prodLp (psdCone (Fin 2))).HasDualSlater A c ∧
      ((nonnegOrthant (Fin 2)).prodLp (psdCone (Fin 2))).dualOptVal A b c =
        ((nonnegOrthant (Fin 2)).prodLp (psdCone (Fin 2))).primalOptVal A b c ∧
      ((nonnegOrthant (Fin 2)).prodLp (psdCone (Fin 2))).dualOptVal A b c = (0 : EReal) := by
  let D : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 1 else -1
  let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let A := Matrix.polyLmiCLM D H
  let c : WithLp 2 (EuclideanSpace ℝ (Fin 2) × SymmFrobenius (Fin 2)) :=
    WithLp.toLp 2 (0, SymmFrobenius.ofIsSymm 1 isSymm_one)
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  have hPS : HasPartialDualSlater (Fin 2) (Fin 2) A c :=
    ⟨0, by simp only [map_zero, sub_zero, c]; exact (nonnegOrthant (Fin 2)).zero_mem,
      by simp only [map_zero, sub_zero, c]; exact PosDef.one⟩
  have hcoord : ∀ y : EuclideanSpace ℝ (Fin 1),
      ((c - A.adjoint y).fst).ofLp 0 = -y.ofLp 0 ∧
        ((c - A.adjoint y).fst).ofLp 1 = y.ofLp 0 := fun y ↦ by
    obtain ⟨hfst, _⟩ := Matrix.adjoint_polyLmiCLM D (H := H) (fun _ ↦ isHermitian_zero) y
    change 0 - ((A.adjoint y).fst).ofLp 0 = -y.ofLp 0 ∧ 0 - ((A.adjoint y).fst).ofLp 1 = y.ofLp 0
    rw [hfst, WithLp.ofLp_toLp]
    simp only [D, mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero, of_apply,
      ↓reduceIte, one_mul, Fin.one_eq_zero_iff]; norm_num
  have hnotFull :
      ¬ ((nonnegOrthant (Fin 2)).prodLp (psdCone (Fin 2))).HasDualSlater A c := fun hfull ↦ by
    obtain ⟨y, hy⟩ := hasDualSlater_iff.mp hfull
    rw [innerDual_prodLp, (isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
      innerDual_psdCone, mem_interior_prodLp_iff,
      mem_interior_nonnegOrthant_iff] at hy
    have h0 := hy.1 0; have h1 := hy.1 1
    rw [(hcoord y).1] at h0; rw [(hcoord y).2] at h1; linarith
  refine ⟨A, b, c, hPS, hnotFull, hPS.dualOptVal_eq_primalOptVal, le_antisymm ?_ ?_⟩
  · rw [dualOptVal_le_iff]; intro y hy
    rw [mem_mixed_dualFeasible_iff, mem_nonnegOrthant_iff] at hy
    have h0 := hy.1 0; have h1 := hy.1 1; rw [(hcoord y).1] at h0; rw [(hcoord y).2] at h1
    have hy0 : y.ofLp 0 = 0 := by linarith
    rw [PiLp.inner_apply, Fintype.sum_unique]; simp [Fin.default_eq_zero, b, hy0]
  · exact le_trans (by simp) (le_dualOptVal_of_mem (b := b) (y := 0)
      (mem_mixed_dualFeasible_iff.mpr
        ⟨by simp only [map_zero, sub_zero, c]; exact (nonnegOrthant (Fin 2)).zero_mem,
          by simp only [map_zero, sub_zero, c, mem_psdCone_iff]
             exact PosDef.one.posSemidef⟩))

end ProperCone

end
