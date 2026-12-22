/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix

/-!
# Finite-Direction Matrix Decomposition and `log det` Concavity

This module supplies the matrix-algebraic and measure-theoretic ingredients for the interior
Evans–Krylov and boundary Krylov–Safonov regularity proofs in `MongeAmpere`:

1. **Finite-direction matrix decomposition** (`exists_finite_directions_decomp`): covers the
   compact symmetric ellipticity slice `[(lam/2) I, Lam I]` by finitely many entrywise boxes,
   yielding unit vectors `ξ : Fin N → ℝⁿ` (containing all standard basis vectors `eᵢ` and diagonal
   pairs `(eᵢ ± eⱼ)/√2`) such that every symmetric matrix `P ∈ [lam I, Lam I]` decomposes as
   `P = ∑ r, β r • (ξ r ⊗ ξ r)` with uniform bounds `0 < β_min ≤ β r ≤ β_max`.
2. **Global concavity of `log det`** (`trace_inv_mul_sub_le_log_det_sub`): for positive-definite
   matrices `A, B`, `trace (A⁻¹ * (A - B)) ≤ Real.log A.det - Real.log B.det`.
3. **Inverse uniform ellipticity** (`uniformlyEllipticOn_inv_of_symm`): if `A` is symmetric and
   uniformly elliptic with constants `lam ≤ Lam`, then `A⁻¹` is uniformly elliptic with constants
   `Lam⁻¹ ≤ lam⁻¹`.
4. **Constant `Lⁿ` ball bound** (`eLpNorm_const_restrict_ball_le`): bounds the `Lⁿ` norm of a
   nonnegative constant on a Euclidean ball by `C * (2 * R)`.
-/

public section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

/-! ## Section 1: Finite-Direction Positive Decomposition of Symmetric Elliptic Matrices -/

section FiniteDirections

/-- Index type for a single orthonormal-basis block: `n` basis vectors, `n(n-1)` sum pairs,
and `n(n-1)` difference pairs. -/
private abbrev BlockIdx (n : ℕ) :=
  Fin n ⊕ { p : Fin n × Fin n // p.1 ≠ p.2 } ⊕ { p : Fin n × Fin n // p.1 ≠ p.2 }

/-- Unit vectors associated to an orthonormal basis `q` of `ℝⁿ`. -/
private noncomputable def blockVec {n : ℕ}
    (q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    BlockIdx n → EuclideanSpace ℝ (Fin n)
  | Sum.inl i => q i
  | Sum.inr (Sum.inl p) => (Real.sqrt 2)⁻¹ • (q p.val.1 + q p.val.2)
  | Sum.inr (Sum.inr p) => (Real.sqrt 2)⁻¹ • (q p.val.1 - q p.val.2)

private lemma norm_blockVec {n : ℕ}
    (q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (b : BlockIdx n) :
    ‖blockVec q b‖ = 1 := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  match b with
  | Sum.inl i => exact q.orthonormal.1 i
  | Sum.inr (Sum.inl ⟨(i, j), hij⟩) =>
    dsimp [blockVec]
    have hi : ‖q i‖ = 1 := q.orthonormal.1 i
    have hj : ‖q j‖ = 1 := q.orthonormal.1 j
    have horth : ⟪q i, q j⟫_ℝ = 0 := q.orthonormal.2 hij
    have hnorm : ‖q i + q j‖ = Real.sqrt 2 := by
      have hsq : ‖q i + q j‖ ^ 2 = 2 := by
        rw [norm_add_sq_real, hi, hj, horth]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsq2), hnorm,
      inv_mul_cancel₀ hsq2.ne']
  | Sum.inr (Sum.inr ⟨(i, j), hij⟩) =>
    dsimp [blockVec]
    have hi : ‖q i‖ = 1 := q.orthonormal.1 i
    have hj : ‖q j‖ = 1 := q.orthonormal.1 j
    have horth : ⟪q i, q j⟫_ℝ = 0 := q.orthonormal.2 hij
    have hnorm : ‖q i - q j‖ = Real.sqrt 2 := by
      have hsq : ‖q i - q j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, hi, hj, horth]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsq2), hnorm,
      inv_mul_cancel₀ hsq2.ne']

/-- Parseval identity in coordinates: `∑ k, q k r * q k s = δ_{r s}`. -/
private lemma orthonormalBasis_sum_coord_mul {n : ℕ}
    (q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (r s : Fin n) :
    ∑ k : Fin n, q k r * q k s = if r = s then (1 : ℝ) else 0 := by
  let er : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single r 1
  let es : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hrepr : ∑ k : Fin n, ⟪q k, er⟫_ℝ • q k = er := q.sum_repr' er
  have hinner : ⟪es, er⟫_ℝ = ∑ k : Fin n, ⟪q k, er⟫_ℝ * ⟪es, q k⟫_ℝ := by
    conv_lhs => rw [← hrepr]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right]
  have hLHS : ⟪es, er⟫_ℝ = if r = s then (1 : ℝ) else 0 := by
    simp only [er, es, EuclideanSpace.inner_single_right, PiLp.single_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  rw [← hLHS, hinner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ⟪q k, er⟫_ℝ = q k r := by
    simp [er, EuclideanSpace.inner_single_right]
  have h2 : ⟪es, q k⟫_ℝ = q k s := by
    rw [real_inner_comm]
    simp [es, EuclideanSpace.inner_single_right]
  rw [h1, h2]

/-- Sum of `blockVec q b r * blockVec q b s` over one full block equals `(2 n - 1) δ_{r s}`. -/
private lemma sum_blockVec_mul {n : ℕ} (hn : 0 < n)
    (q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (r s : Fin n) :
    ∑ b : BlockIdx n, blockVec q b r * blockVec q b s =
      (2 * (n : ℝ) - 1) * (if r = s then (1 : ℝ) else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hpair : ∀ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
      blockVec q (Sum.inr (Sum.inl p)) r * blockVec q (Sum.inr (Sum.inl p)) s +
      blockVec q (Sum.inr (Sum.inr p)) r * blockVec q (Sum.inr (Sum.inr p)) s =
        q p.val.1 r * q p.val.1 s + q p.val.2 r * q p.val.2 s := fun ⟨(i, j), hij⟩ ↦ by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
    have hadd : ∀ t : Fin n, blockVec q (Sum.inr (Sum.inl ⟨(i, j), hij⟩)) t =
        (Real.sqrt 2)⁻¹ * (q i t + q j t) := fun _ ↦ rfl
    have hsub : ∀ t : Fin n, blockVec q (Sum.inr (Sum.inr ⟨(i, j), hij⟩)) t =
        (Real.sqrt 2)⁻¹ * (q i t - q j t) := fun _ ↦ rfl
    rw [hadd r, hadd s, hsub r, hsub s]
    calc (Real.sqrt 2)⁻¹ * (q i r + q j r) * ((Real.sqrt 2)⁻¹ * (q i s + q j s)) +
          (Real.sqrt 2)⁻¹ * (q i r - q j r) * ((Real.sqrt 2)⁻¹ * (q i s - q j s))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
            ((q i r + q j r) * (q i s + q j s) + (q i r - q j r) * (q i s - q j s)) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * (q i r * q i s + q j r * q j s)) := by rw [h2]; ring
      _ = q i r * q i s + q j r * q j s := by ring
  have hoff : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
      (q p.val.1 r * q p.val.1 s + q p.val.2 r * q p.val.2 s) =
        2 * ((n : ℝ) - 1) * ∑ i : Fin n, q i r * q i s := by
    have hsub_off : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        (q p.val.1 r * q p.val.1 s + q p.val.2 r * q p.val.2 s) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (q p.1 r * q p.1 s + q p.2 r * q p.2 s) :=
      Finset.sum_nbij (fun p ↦ p.val)
        (fun p _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, p.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub_off]
    have hsplit : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        (q p.1 r * q p.1 s + q p.2 r * q p.2 s) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (q i r * q i s + q j r * q j s) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp [ne_comm]
    rw [hsplit]
    have h1 : ∀ i : Fin n, ∑ _j ∈ Finset.univ.erase i, q i r * q i s =
        ((n : ℝ) - 1) * (q i r * q i s) := fun i ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, q j r * q j s =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, q i r * q i s := by
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
    rw [hswap]
    have hdouble : ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, q i r * q i s =
        ((n : ℝ) - 1) * ∑ i : Fin n, q i r * q i s := by
      simp_rw [h1, ← Finset.mul_sum]
    rw [hdouble]; ring
  have hsum_eq : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
      (blockVec q (Sum.inr (Sum.inl p)) r * blockVec q (Sum.inr (Sum.inl p)) s +
        blockVec q (Sum.inr (Sum.inr p)) r * blockVec q (Sum.inr (Sum.inr p)) s) =
      2 * ((n : ℝ) - 1) * ∑ i : Fin n, q i r * q i s := by
    rw [Finset.sum_congr rfl fun p _ ↦ hpair p, hoff]
  change (∑ i : Fin n, q i r * q i s) + _ = _
  rw [hsum_eq, orthonormalBasis_sum_coord_mul]
  ring

/-- Expansion of any symmetric matrix `E` in a single `blockVec q` basis with explicit diagonal and
off-diagonal weights. -/
private lemma symm_matrix_block_decomp {n : ℕ}
    (q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (r s : Fin n) :
    let E' : Fin n → Fin n → ℝ := fun i j ↦ ⟪q i, E.toEuclideanLin (q j)⟫_ℝ
    E r s = ∑ i : Fin n, E' i i * (q i r * q i s) +
      ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        ((E' p.val.1 p.val.2 / 2) *
            (blockVec q (Sum.inr (Sum.inl p)) r * blockVec q (Sum.inr (Sum.inl p)) s) +
          (-(E' p.val.1 p.val.2 / 2)) *
            (blockVec q (Sum.inr (Sum.inr p)) r * blockVec q (Sum.inr (Sum.inr p)) s)) := by
  intro E'
  have hE'_symm : ∀ i j, E' i j = E' j i := fun i j ↦ by
    dsimp [E']
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    conv_lhs => rw [← hE.eq]
    rw [Matrix.vecMul_transpose]
  have hdiff : ∀ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
      (E' p.val.1 p.val.2 / 2) *
          (blockVec q (Sum.inr (Sum.inl p)) r * blockVec q (Sum.inr (Sum.inl p)) s) +
        (-(E' p.val.1 p.val.2 / 2)) *
          (blockVec q (Sum.inr (Sum.inr p)) r * blockVec q (Sum.inr (Sum.inr p)) s) =
      (E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s + q p.val.2 r * q p.val.1 s) :=
          fun ⟨(i, j), _⟩ ↦ by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
    have hadd : ∀ t : Fin n, blockVec q (Sum.inr (Sum.inl ⟨(i, j), ‹i ≠ j›⟩)) t =
        (Real.sqrt 2)⁻¹ * (q i t + q j t) := fun _ ↦ rfl
    have hsub : ∀ t : Fin n, blockVec q (Sum.inr (Sum.inr ⟨(i, j), ‹i ≠ j›⟩)) t =
        (Real.sqrt 2)⁻¹ * (q i t - q j t) := fun _ ↦ rfl
    rw [hadd r, hadd s, hsub r, hsub s]
    calc (E' i j / 2) * ((Real.sqrt 2)⁻¹ * (q i r + q j r) *
            ((Real.sqrt 2)⁻¹ * (q i s + q j s))) +
          -(E' i j / 2) * ((Real.sqrt 2)⁻¹ * (q i r - q j r) *
            ((Real.sqrt 2)⁻¹ * (q i s - q j s)))
        = (E' i j / 2) * (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
            ((q i r + q j r) * (q i s + q j s) - (q i r - q j r) * (q i s - q j s))) := by ring
      _ = (E' i j / 2) * ((2 : ℝ)⁻¹ * (2 * (q i r * q j s + q j r * q i s))) := by rw [h2]; ring
      _ = (E' i j / 2) * (q i r * q j s + q j r * q i s) := by ring
  rw [Finset.sum_congr rfl fun p _ ↦ hdiff p]
  have hoff : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
      (E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s + q p.val.2 r * q p.val.1 s) =
      ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, E' p.val.1 p.val.2 *
          (q p.val.1 r * q p.val.2 s) := by
    have hswap : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        (E' p.val.1 p.val.2 / 2) * (q p.val.2 r * q p.val.1 s) =
        ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
          (E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s) := by
      let e : { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ { p : Fin n × Fin n // p.1 ≠ p.2 } :=
        { toFun := fun ⟨(i, j), h⟩ ↦ ⟨(j, i), h.symm⟩
          invFun := fun ⟨(i, j), h⟩ ↦ ⟨(j, i), h.symm⟩
          left_inv := fun ⟨(_, _), _⟩ ↦ rfl
          right_inv := fun ⟨(_, _), _⟩ ↦ rfl }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun ⟨(i, j), _⟩ _ ↦ ?_
      dsimp [e]; rw [hE'_symm j i]
    calc ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
          (E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s + q p.val.2 r * q p.val.1 s)
        = ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
            ((E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s) +
              (E' p.val.1 p.val.2 / 2) * (q p.val.2 r * q p.val.1 s)) := by
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
            (E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s)) +
          (∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
            (E' p.val.1 p.val.2 / 2) * (q p.val.2 r * q p.val.1 s)) := Finset.sum_add_distrib
      _ = ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
            ((E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s) +
              (E' p.val.1 p.val.2 / 2) * (q p.val.1 r * q p.val.2 s)) := by
            rw [hswap, ← Finset.sum_add_distrib]
      _ = ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
            E' p.val.1 p.val.2 * (q p.val.1 r * q p.val.2 s) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hoff]
  have hcombine : ∑ i : Fin n, E' i i * (q i r * q i s) +
      ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, E' p.val.1 p.val.2 * (q p.val.1 r * q p.val.2 s) =
      ∑ i : Fin n, ∑ j : Fin n, E' i j * (q i r * q j s) := by
    have hsub_off : ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        E' p.val.1 p.val.2 * (q p.val.1 r * q p.val.2 s) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          E' p.1 p.2 * (q p.1 r * q p.2 s) :=
      Finset.sum_nbij (fun p ↦ p.val)
        (fun p _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, p.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub_off]
    have hdiag : ∑ i : Fin n, E' i i * (q i r * q i s) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
          E' p.1 p.2 * (q p.1 r * q p.2 s) := by
      refine Finset.sum_nbij (fun i ↦ (i, i)) (fun i _ ↦ by simp)
        (fun i _ j _ h ↦ (Prod.mk.inj h).1)
        (fun ⟨i, j⟩ hp ↦ by
          have hij : i = j := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
          subst hij; exact ⟨i, Finset.mem_univ i, rfl⟩) (fun _ _ ↦ rfl)
    rw [hdiag, add_comm, Finset.sum_filter_not_add_sum_filter, Fintype.sum_prod_type]
  rw [hcombine]
  let er : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single r 1
  let es : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hr_repr : er = ∑ i : Fin n, q i r • q i := by
    have h := (q.sum_repr' er).symm
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have : ⟪q i, er⟫_ℝ = q i r := by simp [er, EuclideanSpace.inner_single_right]
    rw [this]
  have hs_repr : es = ∑ j : Fin n, q j s • q j := by
    have h := (q.sum_repr' es).symm
    refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    have : ⟪q j, es⟫_ℝ = q j s := by simp [es, EuclideanSpace.inner_single_right]
    rw [this]
  have hErs : E r s = ⟪er, E.toEuclideanLin es⟫_ℝ := by
    simp only [er, es, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp
  rw [hErs]
  conv_lhs => rw [hr_repr, hs_repr]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  dsimp [E']; ring

private lemma toEuclideanLin_eigenvectorBasis_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (i : Fin n) :
    A.toEuclideanLin (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i :=
  WithLp.ofLp_injective 2 (by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hH.mulVec_eigenvectorBasis i)

/-- **Finite-direction positive matrix decomposition** (Caffarelli–Cabré Lemma 6.2 / Evans–Krylov):
for `n ≥ 1` and `0 < lam ≤ Lam`, there exists a finite family of unit vectors
`ξ : Fin N → ℝⁿ` (`N ≥ 1`), containing all standard basis vectors `eᵢ` and diagonal vectors
`(eᵢ ± eⱼ) / √2` (`i ≠ j`), together with constants `0 < β_min ≤ β_max`, such that EVERY symmetric
matrix `P` satisfying `lam ‖v‖² ≤ vᵀ P v ≤ Lam ‖v‖²` can be expressed as
`P i j = ∑ r, β r * (ξ r i * ξ r j)` with `β_min ≤ β r ≤ β_max` for all `r`. -/
theorem exists_finite_directions_decomp {n : ℕ} (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ (N : ℕ) (_ : 0 < N) (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (β_min β_max : ℝ),
      0 < β_min ∧ β_min ≤ β_max ∧
      (∀ r : Fin N, ‖ξ r‖ = 1) ∧
      (∀ i : Fin n, ∃ r : Fin N, ξ r = EuclideanSpace.single i 1) ∧
      (∀ i j : Fin n, i ≠ j →
        (∃ r : Fin N, ξ r = (Real.sqrt 2)⁻¹ •
          (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)) ∧
        (∃ r : Fin N, ξ r = (Real.sqrt 2)⁻¹ •
          (EuclideanSpace.single i 1 - EuclideanSpace.single j 1))) ∧
      ∀ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm →
        (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ P.toQuadraticForm' v) →
        (∀ v : EuclideanSpace ℝ (Fin n), P.toQuadraticForm' v ≤ Lam * ‖v‖ ^ 2) →
        ∃ β : Fin N → ℝ, (∀ r : Fin N, β_min ≤ β r ∧ β r ≤ β_max) ∧
          ∀ i j : Fin n, P i j = ∑ r : Fin N, β r * (ξ r i * ξ r j) := by
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  let δ : ℝ := lam / (4 * (2 * (n : ℝ) - 1))
  have hδ_pos : 0 < δ := by positivity
  let η : ℝ := δ / (n : ℝ) ^ 2
  have hη_pos : 0 < η := by positivity
  let K : Set (Matrix (Fin n) (Fin n) ℝ) :=
    { A | A.IsSymm ∧ (∀ v : EuclideanSpace ℝ (Fin n), (lam / 2) * ‖v‖ ^ 2 ≤ A.toQuadraticForm' v) ∧
      (∀ v : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' v ≤ Lam * ‖v‖ ^ 2) }
  have hK_sub : K ⊆ (Set.Icc (-Lam) Lam).matrix := by
    intro A ⟨hAs, hAlo, hAhi⟩ i j
    have hpsd : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' v := fun v ↦
      le_trans (by positivity) (hAlo v)
    have habs : |A i j| ≤ Lam := by
      let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      have hplus := hAhi (ei + ej)
      have hminus := hAhi (ei - ej)
      have hlo_p := hpsd (ei + ej)
      have hlo_m := hpsd (ei - ej)
      have hquad : ∀ a b : EuclideanSpace ℝ (Fin n),
          A.toQuadraticForm' (WithLp.ofLp (a + b)) - A.toQuadraticForm' (WithLp.ofLp (a - b)) =
            4 * dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp b) := fun a b ↦ by
        simp only [Matrix.toQuadraticForm'_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
          Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
          add_dotProduct, sub_dotProduct]
        have hsym : dotProduct (WithLp.ofLp b) (A *ᵥ WithLp.ofLp a) =
            dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp b) := by
          rw [Matrix.dotProduct_mulVec]
          conv_lhs => rw [← hAs.eq]
          rw [Matrix.vecMul_transpose, dotProduct_comm]
        linarith only [hsym]
      have h1 : A i j = dotProduct (WithLp.ofLp ei) (A *ᵥ WithLp.ofLp ej) := by
        simp [ei, ej, dotProduct, Matrix.mulVec]
      have hei : ‖ei‖ ^ 2 = 1 := by simp [ei]
      have hej : ‖ej‖ ^ 2 = 1 := by simp [ej]
      have hpar : ‖ei + ej‖ ^ 2 + ‖ei - ej‖ ^ 2 = 4 := by
        rw [norm_add_sq_real, norm_sub_sq_real, hei, hej]; ring
      have hub_sum : A.toQuadraticForm' (WithLp.ofLp (ei + ej)) +
          A.toQuadraticForm' (WithLp.ofLp (ei - ej)) ≤ 4 * Lam :=
        calc A.toQuadraticForm' (WithLp.ofLp (ei + ej)) +
              A.toQuadraticForm' (WithLp.ofLp (ei - ej))
            ≤ Lam * ‖ei + ej‖ ^ 2 + Lam * ‖ei - ej‖ ^ 2 := add_le_add hplus hminus
          _ = Lam * (‖ei + ej‖ ^ 2 + ‖ei - ej‖ ^ 2) := by ring
          _ = 4 * Lam := by rw [hpar]; ring
      rw [h1, abs_le]
      have hpol := hquad ei ej
      constructor <;> linarith only [hpol, hlo_p, hlo_m, hub_sum]
    exact abs_le.1 habs
  have hcont_entry : ∀ i j : Fin n, Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hK_closed : IsClosed K := by
    have hsum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ → ℝ),
        (∀ k ∈ s, Continuous (f k)) → Continuous (fun A ↦ ∑ k ∈ s, f k A) := fun s f hf ↦ by
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | cons a t ha ih =>
        simp only [Finset.sum_cons]
        exact continuous_add.comp ((hf a (Finset.mem_cons_self a t)).prodMk
          (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)))
    have hcont_quad : ∀ v : EuclideanSpace ℝ (Fin n),
        Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.toQuadraticForm' v) := fun v ↦ by
      simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
      exact hsum_cont Finset.univ (fun i A ↦ v i * ∑ j : Fin n, A i j * v j) fun i _ ↦
        continuous_mul.comp (continuous_const.prodMk
          (hsum_cont Finset.univ (fun j A ↦ A i j * v j) fun j _ ↦
            continuous_mul.comp ((hcont_entry i j).prodMk continuous_const)))
    have h1 : IsClosed { A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm } := by
      have heq : { A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm } =
          ⋂ i : Fin n, ⋂ j : Fin n, { A | A j i = A i j } := by
        ext A; simp only [mem_ofPred_eq, mem_iInter]
        exact Matrix.ext_iff.symm
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (hcont_entry j i) (hcont_entry i j)
    have h2 : IsClosed { A : Matrix (Fin n) (Fin n) ℝ |
        ∀ v : EuclideanSpace ℝ (Fin n), (lam / 2) * ‖v‖ ^ 2 ≤ A.toQuadraticForm' v } := by
      have heq : { A : Matrix (Fin n) (Fin n) ℝ |
          ∀ v : EuclideanSpace ℝ (Fin n), (lam / 2) * ‖v‖ ^ 2 ≤ A.toQuadraticForm' v } =
          ⋂ v : EuclideanSpace ℝ (Fin n), { A | (lam / 2) * ‖v‖ ^ 2 ≤ A.toQuadraticForm' v } := by
        ext A; simp
      rw [heq]
      exact isClosed_iInter fun v ↦ isClosed_le continuous_const (hcont_quad v)
    have h3 : IsClosed { A : Matrix (Fin n) (Fin n) ℝ |
        ∀ v : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' v ≤ Lam * ‖v‖ ^ 2 } := by
      have heq : { A : Matrix (Fin n) (Fin n) ℝ |
          ∀ v : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' v ≤ Lam * ‖v‖ ^ 2 } =
          ⋂ v : EuclideanSpace ℝ (Fin n), { A | A.toQuadraticForm' v ≤ Lam * ‖v‖ ^ 2 } := by
        ext A; simp
      rw [heq]
      exact isClosed_iInter fun v ↦ isClosed_le (hcont_quad v) continuous_const
    exact h1.inter (h2.inter h3)
  have hK_cpt : IsCompact K := (isCompact_Icc.matrix).of_isClosed_subset hK_closed hK_sub
  let U : Matrix (Fin n) (Fin n) ℝ → Set (Matrix (Fin n) (Fin n) ℝ) :=
    fun P ↦ { A | ∀ i j : Fin n, |A i j - P i j| < η }
  have hU_open : ∀ P, IsOpen (U P) := fun P ↦ by
    have heq : U P = ⋂ i : Fin n, ⋂ j : Fin n, { A | |A i j - P i j| < η } := by ext A; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (((hcont_entry i j).sub continuous_const).abs) continuous_const
  have hU_mem : ∀ P, P ∈ U P := fun P i j ↦ by simp [hη_pos]
  obtain ⟨S, hS_cov⟩ := hK_cpt.elim_finite_subcover (fun P : K ↦ U P.val)
    (fun P ↦ hU_open P.val) (fun P hP ↦ mem_iUnion.2 ⟨⟨P, hP⟩, hU_mem P⟩)
  -- Build `M = S.card + 1` blocks: block `0` is the standard orthonormal basis; blocks `1..S.card`
  -- are the eigenbases of matrices in `S`.
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let M : ℕ := S.card + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_cast : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
  let center (k : Fin S.card) : Matrix (Fin n) (Fin n) ℝ := (eS k).val.val
  have hcenter_mem : ∀ k : Fin S.card, center k ∈ K := fun k ↦ (eS k).val.property
  let basisBlock : Fin M → OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := fun m ↦
    if hm : m.val = 0 then EuclideanSpace.basisFun (Fin n) ℝ
    else (Matrix.isHermitian_iff_isSymm.2 (hcenter_mem ⟨m.val - 1, by omega⟩).1).eigenvectorBasis
  let Idx := Fin M × BlockIdx n
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let N : ℕ := Fintype.card Idx
  have hN_pos : 0 < N :=
    Fintype.card_pos_iff.2 ⟨⟨⟨0, hM_pos⟩, Sum.inl ⟨0, hn⟩⟩⟩
  let ξ : Fin N → EuclideanSpace ℝ (Fin n) := fun r ↦
    let p := eIdx.symm r
    blockVec (basisBlock p.1) p.2
  let β_min : ℝ := lam / (4 * (M : ℝ) * (2 * (n : ℝ) - 1))
  let β_max : ℝ := Lam + lam
  have hβmin_pos : 0 < β_min := by positivity
  have hβ_le : β_min ≤ β_max := by
    have h1 : 1 ≤ 4 * (M : ℝ) * (2 * (n : ℝ) - 1) := by
      have hm1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM_pos
      have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
        linarith
      nlinarith
    have h2 : β_min ≤ lam := div_le_self hlam.le h1
    linarith
  refine ⟨N, hN_pos, ξ, β_min, β_max, hβmin_pos, hβ_le, ?_, ?_, ?_, ?_⟩
  · intro r; exact norm_blockVec _ _
  · intro i
    refine ⟨eIdx (⟨0, hM_pos⟩, Sum.inl i), ?_⟩
    simp [ξ, basisBlock, blockVec, EuclideanSpace.basisFun_apply]
  · intro i j hij
    refine ⟨⟨eIdx (⟨0, hM_pos⟩, Sum.inr (Sum.inl ⟨(i, j), hij⟩)), ?_⟩,
      ⟨eIdx (⟨0, hM_pos⟩, Sum.inr (Sum.inr ⟨(i, j), hij⟩)), ?_⟩⟩
    · simp [ξ, basisBlock, blockVec, EuclideanSpace.basisFun_apply]
    · simp [ξ, basisBlock, blockVec, EuclideanSpace.basisFun_apply]
  · intro P hPs hPlo hPhi
    let Pflat : Matrix (Fin n) (Fin n) ℝ := P - (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hPflat_mem : Pflat ∈ K := by
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        simp only [Pflat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        have := congrFun (congrFun hPs.eq j) i
        simp only [Matrix.transpose_apply] at this
        rw [this]; by_cases hij : i = j <;> simp [hij, eq_comm]
      · intro v
        have h1 : Pflat.toQuadraticForm' v = P.toQuadraticForm' v - (lam / 2) * ‖v‖ ^ 2 := by
          simp only [Pflat, Matrix.toQuadraticForm'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          have hnorm : dotProduct (WithLp.ofLp v) (WithLp.ofLp v) = ‖v‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rw [hnorm]
        rw [h1]; linarith [hPlo v]
      · intro v
        have h1 : Pflat.toQuadraticForm' v = P.toQuadraticForm' v - (lam / 2) * ‖v‖ ^ 2 := by
          simp only [Pflat, Matrix.toQuadraticForm'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          have hnorm : dotProduct (WithLp.ofLp v) (WithLp.ofLp v) = ‖v‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rw [hnorm]
        rw [h1]; linarith [hPhi v, mul_nonneg (by positivity : 0 ≤ lam / 2) (sq_nonneg ‖v‖)]
    obtain ⟨Pk, hPk_S, hPk_U⟩ := mem_iUnion₂.1 (hS_cov hPflat_mem)
    let k0 : Fin S.card := eS.symm ⟨Pk, hPk_S⟩
    have hcenter_k0 : center k0 = Pk.val := by simp [center, k0]
    let m0 : Fin M := ⟨k0.val + 1, by omega⟩
    have hm0_ne : m0.val ≠ 0 := Nat.succ_ne_zero _
    let hPk_herm : (center k0).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.2 (hcenter_mem k0).1
    let q0 : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := basisBlock m0
    have hq0_eq : q0 = hPk_herm.eigenvectorBasis := by
      dsimp only [q0, basisBlock]
      simp only [hm0_ne, ↓reduceDIte]
    let E : Matrix (Fin n) (Fin n) ℝ := Pflat - Pk.val
    have hE_symm : E.IsSymm := by
      ext i j
      simp only [E, Matrix.transpose_apply, Matrix.sub_apply]
      have h1 := congrFun (congrFun hPflat_mem.1.eq j) i
      have h2 := congrFun (congrFun Pk.property.1.eq j) i
      simp only [Matrix.transpose_apply] at h1 h2
      rw [h1, h2]
    let E' : Fin n → Fin n → ℝ := fun i j ↦ ⟪q0 i, E.toEuclideanLin (q0 j)⟫_ℝ
    have hE'_abs : ∀ i j : Fin n, |E' i j| ≤ δ := fun i j ↦ by
      dsimp [E']
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]
      simp only [dotProduct, Matrix.mulVec]
      calc |∑ r : Fin n, q0 i r * ∑ s : Fin n, E r s * q0 j s|
          = |∑ r : Fin n, ∑ s : Fin n, q0 i r * E r s * q0 j s| := by
              congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ ∑ r : Fin n, ∑ s : Fin n, |q0 i r * E r s * q0 j s| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _r : Fin n, ∑ _s : Fin n, η := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hqi : |q0 i r| ≤ 1 :=
              (PiLp.norm_apply_le (q0 i) r).trans_eq (q0.orthonormal.1 i)
            have hqj : |q0 j s| ≤ 1 :=
              (PiLp.norm_apply_le (q0 j) s).trans_eq (q0.orthonormal.1 j)
            have hErs : |E r s| ≤ η := (hPk_U r s).le
            calc |q0 i r| * |E r s| * |q0 j s| ≤ 1 * η * 1 := by
                  gcongr
              _ = η := by ring
        _ = (n : ℝ) ^ 2 * η := by simp [Finset.sum_const]; ring
        _ = δ := by dsimp [η]; field_simp [hn_pos.ne']
    -- Eigenvalues of `Pk` lie in `[lam / 2, Lam]`.
    have hμ_bnd : ∀ i : Fin n, lam / 2 ≤ hPk_herm.eigenvalues i ∧ hPk_herm.eigenvalues i ≤ Lam := by
      intro i
      let v : EuclideanSpace ℝ (Fin n) := hPk_herm.eigenvectorBasis i
      have hv : ‖v‖ = 1 := hPk_herm.eigenvectorBasis.orthonormal.1 i
      have hqv : (center k0).toQuadraticForm' v = hPk_herm.eigenvalues i := by
        have h1 : ⟪v, (center k0).toEuclideanLin v⟫_ℝ = hPk_herm.eigenvalues i := by
          rw [toEuclideanLin_eigenvectorBasis_eq hPk_herm i]
          change ⟪v, hPk_herm.eigenvalues i • v⟫_ℝ = hPk_herm.eigenvalues i
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
        rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.toQuadraticForm'_apply, WithLp.ofLp_toLp, dotProduct_comm]
      have hlo := (hcenter_mem k0).2.1 v
      have hhi := (hcenter_mem k0).2.2 v
      rw [hv, one_pow, mul_one, hqv] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hPk_decomp : ∀ r s : Fin n,
        Pk.val r s = ∑ i : Fin n, hPk_herm.eigenvalues i * (q0 i r * q0 i s) := fun r s ↦ by
      rw [← hcenter_k0]
      let er : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single r 1
      let es : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
      have h1 : (center k0) r s = ⟪er, (center k0).toEuclideanLin es⟫_ℝ := by
        simp only [er, es, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp
      have hr_repr : er = ∑ i : Fin n, q0 i r • q0 i := by
        refine (q0.sum_repr' er).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        have : ⟪q0 i, er⟫_ℝ = q0 i r := by simp [er, EuclideanSpace.inner_single_right]
        rw [this]
      have hs_repr : es = ∑ j : Fin n, q0 j s • q0 j := by
        refine (q0.sum_repr' es).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        have : ⟪q0 j, es⟫_ℝ = q0 j s := by simp [es, EuclideanSpace.inner_single_right]
        rw [this]
      rw [h1]
      conv_lhs => rw [hr_repr, hs_repr]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      have hinner : ∀ j : Fin n,
          ⟪q0 i r • q0 i, (center k0).toEuclideanLin (q0 j s • q0 j)⟫_ℝ =
            if i = j then hPk_herm.eigenvalues i * (q0 i r * q0 i s) else 0 := fun j ↦ by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, hq0_eq,
          toEuclideanLin_eigenvectorBasis_eq hPk_herm j]
        change q0 i r * (q0 j s * ⟪hPk_herm.eigenvectorBasis i,
          hPk_herm.eigenvalues j • hPk_herm.eigenvectorBasis j⟫_ℝ) = _
        rw [real_inner_smul_right]
        by_cases hij : i = j
        · subst hij
          rw [real_inner_self_eq_norm_sq, hPk_herm.eigenvectorBasis.orthonormal.1 i, hq0_eq]
          simp; ring
        · rw [hPk_herm.eigenvectorBasis.orthonormal.2 hij]; simp [hij]
      rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_ite_eq]; simp
    -- Define the extra block-`m0` weights and uniform background weight `β_min`.
    let wExtra : BlockIdx n → ℝ
      | Sum.inl i => hPk_herm.eigenvalues i + E' i i + δ
      | Sum.inr (Sum.inl p) => E' p.val.1 p.val.2 / 2 + δ
      | Sum.inr (Sum.inr p) => -(E' p.val.1 p.val.2 / 2) + δ
    have hwExtra_nn : ∀ b : BlockIdx n, 0 ≤ wExtra b := fun b ↦ by
      match b with
      | Sum.inl i =>
        dsimp [wExtra]
        have := (abs_le.1 (hE'_abs i i)).1
        linarith [(hμ_bnd i).1, hδ_pos]
      | Sum.inr (Sum.inl ⟨(i, j), _⟩) =>
        dsimp [wExtra]
        have := (abs_le.1 (hE'_abs i j)).1
        linarith [hδ_pos]
      | Sum.inr (Sum.inr ⟨(i, j), _⟩) =>
        dsimp [wExtra]
        have := (abs_le.1 (hE'_abs i j)).2
        linarith [hδ_pos]
    have hδ_le_quarter : δ ≤ lam / 4 := by
      have : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
        linarith
      dsimp [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hβmin_le_quarter : β_min ≤ lam / 4 := by
      have : (1 : ℝ) ≤ (M : ℝ) * (2 * (n : ℝ) - 1) := by
        have hm1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM_pos
        have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
          linarith
        nlinarith
      dsimp [β_min]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hwExtra_le : ∀ b : BlockIdx n, wExtra b ≤ Lam + lam / 2 := fun b ↦ by
      match b with
      | Sum.inl i =>
        dsimp [wExtra]
        have := (abs_le.1 (hE'_abs i i)).2
        linarith [(hμ_bnd i).2, hδ_le_quarter]
      | Sum.inr (Sum.inl ⟨(i, j), _⟩) =>
        dsimp [wExtra]
        have := (abs_le.1 (hE'_abs i j)).2
        linarith [hδ_le_quarter, hlam, hLam]
      | Sum.inr (Sum.inr ⟨(i, j), _⟩) =>
        dsimp [wExtra]
        have := (abs_le.1 (hE'_abs i j)).1
        linarith [hδ_le_quarter, hlam, hLam]
    let β_idx : Idx → ℝ := fun p ↦ β_min + if p.1 = m0 then wExtra p.2 else 0
    let β : Fin N → ℝ := fun r ↦ β_idx (eIdx.symm r)
    refine ⟨β, fun r ↦ ?_, fun r s ↦ ?_⟩
    · dsimp [β, β_idx]
      split_ifs with hm
      · constructor
        · linarith [hwExtra_nn (eIdx.symm r).2]
        · linarith [hwExtra_le (eIdx.symm r).2, hβmin_le_quarter]
      · exact ⟨by linarith, by linarith⟩
    · have hsum_reidx : ∑ k : Fin N, β k * (ξ k r * ξ k s) =
          ∑ p : Idx, β_idx p * (blockVec (basisBlock p.1) p.2 r *
            blockVec (basisBlock p.1) p.2 s) :=
        Equiv.sum_comp eIdx.symm (fun p : Idx ↦
          β_idx p * (blockVec (basisBlock p.1) p.2 r * blockVec (basisBlock p.1) p.2 s))
      rw [hsum_reidx, Fintype.sum_prod_type]
      have hsplit : ∑ m : Fin M, ∑ b : BlockIdx n,
          β_idx (m, b) * (blockVec (basisBlock m) b r * blockVec (basisBlock m) b s) =
          (∑ m : Fin M, β_min * ∑ b : BlockIdx n,
            blockVec (basisBlock m) b r * blockVec (basisBlock m) b s) +
          ∑ b : BlockIdx n, wExtra b * (blockVec q0 b r * blockVec q0 b s) := by
        have h1 : ∀ m : Fin M, ∑ b : BlockIdx n,
            β_idx (m, b) * (blockVec (basisBlock m) b r * blockVec (basisBlock m) b s) =
            β_min * (∑ b : BlockIdx n,
              blockVec (basisBlock m) b r * blockVec (basisBlock m) b s) +
            if m = m0 then ∑ b : BlockIdx n,
              wExtra b * (blockVec q0 b r * blockVec q0 b s) else 0 := fun m ↦ by
          dsimp [β_idx]
          split_ifs with hm
          · subst hm
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
          · simp_rw [add_zero, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun m _ ↦ h1 m, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsplit]
      have hbg : ∑ m : Fin M, β_min * ∑ b : BlockIdx n,
          blockVec (basisBlock m) b r * blockVec (basisBlock m) b s =
          (lam / 4) * (if r = s then (1 : ℝ) else 0) := by
        simp_rw [sum_blockVec_mul hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        dsimp [β_min]
        field_simp [hM_cast.ne', h2n1_pos.ne']
      have hextra : ∑ b : BlockIdx n, wExtra b * (blockVec q0 b r * blockVec q0 b s) =
          Pflat r s + (lam / 4) * (if r = s then (1 : ℝ) else 0) := by
        have hsum_δ : ∑ b : BlockIdx n, δ * (blockVec q0 b r * blockVec q0 b s) =
            (lam / 4) * (if r = s then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, sum_blockVec_mul hn]
          dsimp [δ]; field_simp [h2n1_pos.ne']
        have hsub : ∑ b : BlockIdx n, wExtra b * (blockVec q0 b r * blockVec q0 b s) =
            (∑ i : Fin n, hPk_herm.eigenvalues i * (q0 i r * q0 i s)) +
            (∑ i : Fin n, E' i i * (q0 i r * q0 i s) +
              ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
                ((E' p.val.1 p.val.2 / 2) *
                    (blockVec q0 (Sum.inr (Sum.inl p)) r * blockVec q0 (Sum.inr (Sum.inl p)) s) +
                  (-(E' p.val.1 p.val.2 / 2)) *
                    (blockVec q0 (Sum.inr (Sum.inr p)) r *
                      blockVec q0 (Sum.inr (Sum.inr p)) s))) +
            ∑ b : BlockIdx n, δ * (blockVec q0 b r * blockVec q0 b s) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          conv_rhs =>
            arg 2
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          dsimp only [wExtra]
          change (∑ i : Fin n, (hPk_herm.eigenvalues i + E' i i + δ) * (q0 i r * q0 i s)) +
            ((∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
                (E' p.val.1 p.val.2 / 2 + δ) *
                  (blockVec q0 (Sum.inr (Sum.inl p)) r * blockVec q0 (Sum.inr (Sum.inl p)) s)) +
              (∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
                (-(E' p.val.1 p.val.2 / 2) + δ) *
                  (blockVec q0 (Sum.inr (Sum.inr p)) r * blockVec q0 (Sum.inr (Sum.inr p)) s))) =
            (∑ i : Fin n, hPk_herm.eigenvalues i * (q0 i r * q0 i s)) +
            (∑ i : Fin n, E' i i * (q0 i r * q0 i s) +
              ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
                ((E' p.val.1 p.val.2 / 2) *
                    (blockVec q0 (Sum.inr (Sum.inl p)) r * blockVec q0 (Sum.inr (Sum.inl p)) s) +
                  (-(E' p.val.1 p.val.2 / 2)) *
                    (blockVec q0 (Sum.inr (Sum.inr p)) r *
                      blockVec q0 (Sum.inr (Sum.inr p)) s))) +
            ((∑ i : Fin n, δ * (q0 i r * q0 i s)) +
              ((∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
                  δ * (blockVec q0 (Sum.inr (Sum.inl p)) r *
                    blockVec q0 (Sum.inr (Sum.inl p)) s)) +
                (∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
                  δ * (blockVec q0 (Sum.inr (Sum.inr p)) r *
                    blockVec q0 (Sum.inr (Sum.inr p)) s))))
          simp_rw [add_mul, Finset.sum_add_distrib]
          ring
        rw [hsub, ← hPk_decomp r s, ← symm_matrix_block_decomp q0 hE_symm r s, hsum_δ]
        have : Pk.val r s + E r s = Pflat r s := by simp [E]
        linarith
      rw [hbg, hextra]
      simp only [Pflat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hrs : r = s
      · subst hrs; simp; ring
      · simp [hrs]

end FiniteDirections

/-! ## Section 2: Global Concavity of `log det` and Inverse Uniform Ellipticity -/

section ConcavityAndEllipticity

/-- **Global concavity of `log det`** on symmetric positive-definite matrices:
for `A.PosDef` and `B.PosDef`, `trace (A⁻¹ * (A - B)) ≤ Real.log A.det - Real.log B.det`. -/
theorem trace_inv_mul_sub_le_log_det_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (A⁻¹ * (A - B)).trace ≤ Real.log A.det - Real.log B.det := by
  let D : Matrix (Fin n) (Fin n) ℝ := A - B
  have hAs : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hBs : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian
  have hD_symm : D.IsSymm := by
    ext i j
    simp only [D, Matrix.transpose_apply, Matrix.sub_apply]
    have h1 := congrFun (congrFun hAs i) j
    have h2 := congrFun (congrFun hBs i) j
    simp only [Matrix.transpose_apply] at h1 h2
    rw [h1, h2]
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 - t) • B + t • A
  have hM_pd : ∀ t ∈ Icc (0 : ℝ) 1, (M t).PosDef := fun t ⟨ht0, ht1⟩ ↦ by
    have hMs : (M t).IsSymm := by
      ext i j
      simp only [M, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 := congrFun (congrFun hBs i) j
      have h2 := congrFun (congrFun hAs i) j
      simp only [Matrix.transpose_apply] at h1 h2
      rw [h1, h2]
    refine Matrix.PosDef.of_toQuadraticForm' hMs fun v hv ↦ ?_
    have hvB : 0 < B.toQuadraticForm' v := by
      simpa [Matrix.toQuadraticForm'_apply, star_trivial] using hB.dotProduct_mulVec_pos hv
    have hvA : 0 < A.toQuadraticForm' v := by
      simpa [Matrix.toQuadraticForm'_apply, star_trivial] using hA.dotProduct_mulVec_pos hv
    have heq : (M t).toQuadraticForm' v =
        (1 - t) * B.toQuadraticForm' v + t * A.toQuadraticForm' v := by
      simp only [M, Matrix.toQuadraticForm'_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [heq]
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · nlinarith
  have hM_deriv : ∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s ↦ M s i j) (D i j) t := fun t i j ↦ by
    have h1 : (fun s : ℝ ↦ M s i j) = fun s ↦ B i j + s * D i j := by
      ext s; simp only [M, D, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [h1]
    simpa using ((hasDerivAt_id t).mul_const (D i j)).const_add (B i j)
  let f : ℝ → ℝ := fun t ↦ Real.log (M t).det
  let f' : ℝ → ℝ := fun t ↦ ((M t)⁻¹ * D).trace
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hdet_pos : 0 < (M t).det := (hM_pd t ht).det_pos
    have hdet := hasDerivAt_det_curve (hM_deriv t)
    have hlog := (Real.hasDerivAt_log hdet_pos.ne').comp t hdet
    have hinv : (M t).det⁻¹ • (M t).adjugate = (M t)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine hlog.congr_deriv ?_
    dsimp [f']
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hinv]
  have hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f' (-((M t)⁻¹ * D * (M t)⁻¹ * D).trace) t := fun t ht ↦ by
    have hdet_ne : (M t).det ≠ 0 := (hM_pd t ht).det_pos.ne'
    have hinv := hasDerivAt_matrix_inv_entry hdet_ne (hM_deriv t)
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, ∑ j : Fin n, (M s)⁻¹ i j * D j i)
        (∑ i : Fin n, ∑ j : Fin n, ((-(M t)⁻¹ * D * (M t)⁻¹) i j) * D j i) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hinv i j).mul_const (D j i)
    refine hsum.congr_deriv ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.neg_apply,
      neg_mul, Finset.sum_neg_distrib]
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Icc (0 : ℝ) 1) := fun t ht ↦
    (hf'_deriv t ht).continuousAt.continuousWithinAt
  have hf'_anti : AntitoneOn f' (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hf'_cont
      (fun t ht ↦ (hf'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hf'_deriv t htI).deriv]
    have hnn := trace_inv_mul_symm_sq_nonneg (hM_pd t htI) hD_symm
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one hf_cont
    (fun t ht ↦ (hf_deriv t (Ioo_subset_Icc_self ht)))
  have hf1 : f 1 = Real.log A.det := by simp [f, M]
  have hf0 : f 0 = Real.log B.det := by simp [f, M]
  have hM1 : M 1 = A := by simp [M]
  have hle : f' 1 ≤ f' c := hf'_anti (Ioo_subset_Icc_self hc) ⟨zero_le_one, le_rfl⟩ hc.2.le
  rw [hf1, hf0, sub_zero, div_one] at hslope
  dsimp [f'] at hle
  rw [hM1] at hle
  linarith

/-- Uniform ellipticity of the matrix inverse `x ↦ (A x)⁻¹` for a pointwise symmetric uniformly
elliptic matrix family `A` with constants `lam ≤ Lam`. -/
theorem uniformlyEllipticOn_inv_of_symm {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam Lam : ℝ} (hA : UniformlyEllipticOn s A lam Lam)
    (hSymm : ∀ x ∈ s, (A x).IsSymm) :
    UniformlyEllipticOn s (fun x ↦ (A x)⁻¹) Lam⁻¹ lam⁻¹ := by
  have hlam : 0 < lam := hA.pos
  have hle : lam ≤ Lam := hA.le
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hle
  rw [uniformlyEllipticOn_iff]
  refine ⟨inv_pos.2 hLam, inv_anti₀ hlam hle, fun x hx ↦ ?_⟩
  have hHerm : (A x).IsHermitian := Matrix.isHermitian_iff_isSymm.2 (hSymm x hx)
  let b := hHerm.eigenvectorBasis
  let μ := hHerm.eigenvalues
  have hμ_bnd : ∀ i : Fin n, lam ≤ μ i ∧ μ i ≤ Lam := fun i ↦ by
    have hv : ‖b i‖ = 1 := b.orthonormal.1 i
    have hq : (A x).toQuadraticForm' (b i) = μ i := by
      have h1 : ⟪b i, (A x).toEuclideanLin (b i)⟫_ℝ = μ i := by
        rw [toEuclideanLin_eigenvectorBasis_eq hHerm i]
        change ⟪b i, μ i • b i⟫_ℝ = μ i
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
      rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.toQuadraticForm'_apply, WithLp.ofLp_toLp, dotProduct_comm]
    have hlo := hA.lower_bound hx (b i)
    have hhi := hA.upper_bound hx (b i) (b i)
    rw [hv, one_pow, mul_one, hq] at hlo
    rw [hv, mul_one, mul_one] at hhi
    have hq' : dotProduct (WithLp.ofLp (b i)) (A x *ᵥ WithLp.ofLp (b i)) = μ i := by
      simpa [Matrix.toQuadraticForm'_apply] using hq
    rw [hq'] at hhi
    exact ⟨hlo, (abs_le.1 hhi).2⟩
  have hpd : (A x).PosDef := hA.posDef hx (hSymm x hx)
  have hdet_ne : (A x).det ≠ 0 := hpd.det_pos.ne'
  have hinv_eig : ∀ i : Fin n, (A x)⁻¹.toEuclideanLin (b i) = (μ i)⁻¹ • b i := fun i ↦ by
    have hμ_pos : 0 < μ i := lt_of_lt_of_le hlam (hμ_bnd i).1
    have hAeig : (A x) *ᵥ WithLp.ofLp (b i) = μ i • WithLp.ofLp (b i) :=
      hHerm.mulVec_eigenvectorBasis i
    have hmul : (A x) *ᵥ ((A x)⁻¹ *ᵥ WithLp.ofLp (b i)) =
        (A x) *ᵥ ((μ i)⁻¹ • WithLp.ofLp (b i)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet_ne),
        Matrix.one_mulVec, Matrix.mulVec_smul, hAeig, smul_smul, inv_mul_cancel₀ hμ_pos.ne',
        one_smul]
    have heq := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (A x)).mpr (isUnit_iff_ne_zero.mpr hdet_ne)) hmul
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using heq)
  have hrepr : ∀ η ξ : EuclideanSpace ℝ (Fin n),
      dotProduct (WithLp.ofLp η) ((A x)⁻¹ *ᵥ WithLp.ofLp ξ) =
        ∑ i : Fin n, (μ i)⁻¹ * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ := fun η ξ ↦ by
    have h1 : dotProduct (WithLp.ofLp η) ((A x)⁻¹ *ᵥ WithLp.ofLp ξ) =
        ⟪η, (A x)⁻¹.toEuclideanLin ξ⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]
    rw [h1]
    have hη := (b.sum_repr' η).symm
    have hξ := (b.sum_repr' ξ).symm
    conv_lhs => rw [hη, hξ]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j : Fin n,
        ⟪⟪b i, η⟫_ℝ • b i, (A x)⁻¹.toEuclideanLin (⟪b j, ξ⟫_ℝ • b j)⟫_ℝ =
          if i = j then (μ i)⁻¹ * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ else 0 := fun j ↦ by
      rw [map_smul, hinv_eig j, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
        simp; ring
      · rw [b.orthonormal.2 hij]; simp [hij]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]; simp
  have hparseval : ∀ v : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ⟪b i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 :=
    fun v ↦ by simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right v
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, hrepr ξ ξ, ← hparseval ξ, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have h1 : Lam⁻¹ ≤ (μ i)⁻¹ := inv_anti₀ (lt_of_lt_of_le hlam (hμ_bnd i).1) (hμ_bnd i).2
      nlinarith [sq_nonneg ⟪b i, ξ⟫_ℝ]
  · rw [hrepr η ξ]
    calc |∑ i : Fin n, (μ i)⁻¹ * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ|
        ≤ ∑ i : Fin n, |(μ i)⁻¹ * ⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, lam⁻¹ * (|⟪b i, η⟫_ℝ| * |⟪b i, ξ⟫_ℝ|) := Finset.sum_le_sum fun i _ ↦ by
          have hμp : 0 < μ i := lt_of_lt_of_le hlam (hμ_bnd i).1
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hμp), mul_assoc]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam (hμ_bnd i).1) (by positivity)
      _ = lam⁻¹ * ∑ i : Fin n, |⟪b i, η⟫_ℝ| * |⟪b i, ξ⟫_ℝ| := (Finset.mul_sum _ _ _).symm
      _ ≤ lam⁻¹ * (Real.sqrt (∑ i : Fin n, |⟪b i, η⟫_ℝ| ^ 2) *
          Real.sqrt (∑ i : Fin n, |⟪b i, ξ⟫_ℝ| ^ 2)) := mul_le_mul_of_nonneg_left (by
            simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
              (fun i ↦ |⟪b i, η⟫_ℝ|) (fun i ↦ |⟪b i, ξ⟫_ℝ|)) (inv_nonneg.2 hlam.le)
      _ = lam⁻¹ * ‖η‖ * ‖ξ‖ := by
          simp only [sq_abs, hparseval, Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- Upper bound on the `Lⁿ` norm of a nonnegative constant restricted to a Euclidean ball of
radius `R > 0`: `eLpNorm (fun _ ↦ C) n (volume.restrict (ball c R)) ≤ ENNReal.ofReal (C * (2 * R))`.
-/
theorem eLpNorm_const_restrict_ball_le {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) :
    eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ C) (Fintype.card (Fin n))
      (volume.restrict (ball c R)) ≤ ENNReal.ofReal (C * (2 * R)) := by
  have hcard : (Fintype.card (Fin n) : ℝ≥0∞) ≠ 0 := by simp [hn.ne']
  have htop : (Fintype.card (Fin n) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [eLpNorm_const' C hcard htop]
  simp only [Measure.restrict_apply_univ, Real.eNorm_eq_ofReal hC, ENNReal.toReal_natCast,
    Fintype.card_fin]
  have hvol : volume (ball c R) ≤ ENNReal.ofReal ((2 * R) ^ n) := by
    let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Icc (c i - R) (c i + R)
    have hsub : ball c R ⊆ WithLp.ofLp ⁻¹' box := fun y hy i _ ↦ by
      have hd : |y i - c i| ≤ R := by
        calc |y i - c i| = ‖(y - c) i‖ := by simp
          _ ≤ ‖y - c‖ := PiLp.norm_apply_le (y - c) i
          _ = dist y c := (dist_eq_norm y c).symm
          _ ≤ R := (mem_ball.1 hy).le
      exact ⟨by linarith [(abs_le.1 hd).1], by linarith [(abs_le.1 hd).2]⟩
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    calc volume (ball c R)
        ≤ volume (WithLp.ofLp ⁻¹' box : Set (EuclideanSpace ℝ (Fin n))) := measure_mono hsub
      _ = volume box := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
            hbox_meas.nullMeasurableSet
      _ = ENNReal.ofReal ((2 * R) ^ n) := by
          dsimp only [box]
          rw [volume_pi_pi]
          have hterm : ∀ i : Fin n, volume (Icc (c i - R) (c i + R)) = ENNReal.ofReal (2 * R) :=
            fun i ↦ by rw [Real.volume_Icc]; congr 1; ring
          simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [ENNReal.ofReal_pow (by positivity)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  calc ENNReal.ofReal C * (volume (ball c R)) ^ (1 / (n : ℝ))
      ≤ ENNReal.ofReal C * (ENNReal.ofReal ((2 * R) ^ n)) ^ (1 / (n : ℝ)) := by
          gcongr
    _ = ENNReal.ofReal C * ENNReal.ofReal (((2 * R) ^ n) ^ (1 / (n : ℝ))) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ = ENNReal.ofReal C * ENNReal.ofReal (2 * R) := by
          congr 2; rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
    _ = ENNReal.ofReal (C * (2 * R)) := (ENNReal.ofReal_mul hC).symm

end ConcavityAndEllipticity

end TauCeti.PDE

end
