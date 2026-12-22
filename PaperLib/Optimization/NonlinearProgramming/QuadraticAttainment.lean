module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IsLUB
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Quadratic Attainment on Convex Polyhedra (Frank–Wolfe Theorem)

This module proves the **Frank–Wolfe theorem (1956)** on the global attainment of quadratic programs
over arbitrary convex polyhedra in finite-dimensional real vector spaces, without any positive
semidefiniteness or symmetry hypothesis on the Hessian matrix:

1. **Symmetrization & algebraic identities**: any quadratic objective
   $q(x) = g^\top x + \tfrac{1}{2} x^\top H x$ (`Optimization.qpObj H g`) coincides with
   `Optimization.qpObj ((1 / 2 : ℝ) • (H + Hᵀ)) g`, and $x^\top Q x + c^\top x$ coincides with
   `Optimization.qpObj (2 • Q) c`.
2. **Coordinate-independent Frank–Wolfe attainment**: given any nonempty
   `TauCeti.IsConvexPolyhedron` $P$ in a finite-dimensional real normed space $V$ and any quadratic
   function $q(x) = B(x, x) + \ell(x) + c_0$ with $B$ bilinear and $\ell$ linear, if $q$ is
   bounded below on $P$, then $q$ attains its global minimum on $P$.
   The proof proceeds by strong induction on the affine dimension
   $\mathrm{dim}(\mathrm{aff}(P))$ (`Module.finrank ℝ (affineSpan ℝ P).direction`):
   - if a minimizing sequence has a bounded subsequence, properness of $V$ and closedness of $P$
     yield attainment by compactness;
   - if every minimizing sequence is unbounded, normalizing along a convergent unit-sphere
     subsequence extracts a nonzero asymptotic recession direction $d \in \mathrm{recessionCone}(P)$
     with $B_s(d, d) = 0$ and $\ell(d) + 2 B_s(x, d) \ge 0$ on $P$; either $-d \in
     \mathrm{recessionCone}(P)$ (making $q$ invariant along $d$, reducing to a hyperplane section
     of strictly smaller affine dimension) or some defining inequality is strictly negative on $d$
     (projecting the minimizing sequence along $-d$ onto a boundary facet of strictly smaller affine
     dimension without increasing $q$).
3. **Matrix half-space & QP corollaries**:
   - `Optimization.isConvexPolyhedron_halfspacePolyhedron` and
     `Optimization.isConvexPolyhedron_qpFeasibleSet`.
   - `Optimization.exists_isMinOn_qpObj_of_bddBelow`,
     `Optimization.exists_isQPPrimalOpt_of_bddBelow`, and
     `Optimization.exists_isLeast_qpObj_of_bddBelow`: Frank–Wolfe attainment for `qpObj H g` on
     `A.halfspacePolyhedron b` and `qpFeasibleSet A b`.
   - `Optimization.exists_isMinOn_quad_add_linear_of_bddBelow`: attainment for
     $x \mapsto x^\top Q x + c^\top x$.
4. **Nontrivial positive and negative witnesses**:
   - `Optimization.exists_indefinite_qp_attainment_witness_fin2`: indefinite $x_0 x_1$ on
     $\mathbb{R}_{\ge 0}^2$ attaining its minimum at $(0, 0)$ (showing `PosSemidef` is unnecessary).
   - `Optimization.exists_nonpolyhedral_closed_convex_no_attainment_fin2`: closed convex
     non-polyhedral set $\{(x_0, x_1) \mid 0 \le x_0, 0 \le x_1, 1 \le x_0 x_1\}$ where $x_0$ is
     bounded below yet fails to attain its infimum, showing polyhedrality is essential.

## Main declarations

- `Optimization.qpObj_symmetrize`, `Optimization.dotProduct_mulVec_add_dotProduct_eq_qpObj`.
- `Optimization.isConvexPolyhedron_halfspacePolyhedron`,
  `Optimization.isConvexPolyhedron_qpFeasibleSet`.
- `Optimization.exists_isMinOn_quad_of_isConvexPolyhedron`: coordinate-independent Frank–Wolfe
  theorem for `TauCeti.IsConvexPolyhedron`.
- `Optimization.exists_isMinOn_qpObj_of_bddBelow`, `Optimization.exists_isQPPrimalOpt_of_bddBelow`,
  `Optimization.exists_isLeast_qpObj_of_bddBelow`,
  `Optimization.exists_isMinOn_quad_add_linear_of_bddBelow`.
- `Optimization.exists_indefinite_qp_attainment_witness_fin2`,
  `Optimization.exists_nonpolyhedral_closed_convex_no_attainment_fin2`.

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators Topology

namespace Optimization

section Symmetrization

variable {ι : Type*} [Fintype ι]

/-- Quadratic forms depend only on the symmetric part $\frac{1}{2}(H + H^\top)$ of `H`:
`qpObj ((1 / 2 : ℝ) • (H + Hᵀ)) g p = qpObj H g p`. -/
theorem qpObj_symmetrize (H : Matrix ι ι ℝ) (g p : ι → ℝ) :
    qpObj ((1 / 2 : ℝ) • (H + Hᵀ)) g p = qpObj H g p := by
  rw [qpObj_def, qpObj_def]
  have hquad : p ⬝ᵥ (((1 / 2 : ℝ) • (H + Hᵀ)) *ᵥ p) = p ⬝ᵥ (H *ᵥ p) := by
    rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add]
    have htr : p ⬝ᵥ (Hᵀ *ᵥ p) = p ⬝ᵥ (H *ᵥ p) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    rw [htr, smul_eq_mul]; ring
  rw [hquad]

/-- Expressing $p^\top Q p + c^\top p$ in terms of `Optimization.qpObj (2 • Q) c p`. -/
theorem dotProduct_mulVec_add_dotProduct_eq_qpObj (Q : Matrix ι ι ℝ) (c p : ι → ℝ) :
    p ⬝ᵥ (Q *ᵥ p) + c ⬝ᵥ p = qpObj (2 • Q) c p := by
  rw [qpObj_def, smul_mulVec, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]; ring

end Symmetrization

section FrankWolfeCore

private lemma continuous_bilinear_of_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Continuous (fun p : V × V ↦ B p.1 p.2) := by
  let b := Module.finBasis ℝ V
  have heq : (fun p : V × V ↦ B p.1 p.2) =
      fun p : V × V ↦ ∑ i, ∑ j, (b.repr p.1 i * b.repr p.2 j) * B (b i) (b j) := by
    ext ⟨u, v⟩
    conv_lhs =>
      rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  have hcoord (i : Fin (Module.finrank ℝ V)) : Continuous (fun v : V ↦ b.repr v i) :=
    (b.coord i).continuous_of_finiteDimensional
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (((hcoord i).comp continuous_fst).mul ((hcoord j).comp continuous_snd)).mul continuous_const

private lemma isMinOn_of_bounded_subseq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (hP_closed : IsClosed P) (q : V → ℝ) (hq_cont : Continuous q)
    (hbdd : BddBelow (q '' P)) {x : ℕ → V} (hxP : ∀ k, x k ∈ P)
    (hx_lim : Tendsto (fun k ↦ q (x k)) atTop (𝓝 (sInf (q '' P))))
    (hx_bdd : ∃ R : ℝ, ∀ N : ℕ, ∃ k ≥ N, ‖x k‖ ≤ R) :
    ∃ xStar ∈ P, IsMinOn q P xStar := by
  obtain ⟨R, hR⟩ := hx_bdd
  choose φ_step hφ_ge hφ_norm using hR
  let φ : ℕ → ℕ := Nat.rec (φ_step 0) (fun _ prev ↦ φ_step (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (φ n + 1))
  have hφ_mem (n : ℕ) : x (φ n) ∈ P ∩ Metric.closedBall (0 : V) R := by
    refine ⟨hxP (φ n), Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    cases n with
    | zero => exact hφ_norm 0
    | succ m => exact hφ_norm (φ m + 1)
  have hK : IsCompact (P ∩ Metric.closedBall (0 : V) R) :=
    (isCompact_closedBall (0 : V) R).inter_left hP_closed
  obtain ⟨xStar, hxStar_mem, ψ, hψ_mono, hx_conv⟩ := hK.tendsto_subseq hφ_mem
  have hq_conv : Tendsto (fun n ↦ q (x (φ (ψ n)))) atTop (𝓝 (q xStar)) :=
    (hq_cont.tendsto xStar).comp hx_conv
  have hq_alpha : Tendsto (fun n ↦ q (x (φ (ψ n)))) atTop (𝓝 (sInf (q '' P))) :=
    hx_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hq_eq : q xStar = sInf (q '' P) := tendsto_nhds_unique hq_conv hq_alpha
  refine ⟨xStar, hxStar_mem.1, fun y hy ↦ ?_⟩
  rw [hq_eq]
  exact csInf_le hbdd ⟨y, hy, rfl⟩

private lemma exists_isMinOn_quad_symm_aux
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hBsymm : ∀ u v, B u v = B v u)
    (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ) :
    ∀ (m : ℕ) (P : Set V),
      TauCeti.IsConvexPolyhedron P →
      Module.finrank ℝ (affineSpan ℝ P).direction ≤ m →
      P.Nonempty → BddBelow ((fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B x x) '' P) →
      ∃ x ∈ P, IsMinOn (fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B x x) P x := by
  let q : V → ℝ := fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B x x
  have hB_cont : Continuous (fun p : V × V ↦ B p.1 p.2) :=
    continuous_bilinear_of_finiteDimensional B
  have hℓ_cont : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hq_cont : Continuous q :=
    (continuous_const.add hℓ_cont).add
      (continuous_const.mul (hB_cont.comp (continuous_id.prodMk continuous_id)))
  have hq_ray (xv dv : V) (t : ℝ) :
      q (xv + t • dv) = q xv + t * (ℓ dv + B xv dv) + (1 / 2 : ℝ) * t ^ 2 * B dv dv := by
    simp only [q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBsymm dv xv]
    ring
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P hP hdim hne hbdd
    have hP_closed : IsClosed P := hP.isClosed
    have himg_ne : (q '' P).Nonempty := hne.image q
    obtain ⟨u_seq, _, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf himg_ne hbdd
    choose x hxP hxq using fun k ↦ hu_mem k
    have hx_lim : Tendsto (fun k ↦ q (x k)) atTop (𝓝 (sInf (q '' P))) := by
      simpa only [hxq] using hu_lim
    by_cases hx_bdd : ∃ R : ℝ, ∀ N : ℕ, ∃ k ≥ N, ‖x k‖ ≤ R
    · exact isMinOn_of_bounded_subseq hP_closed q hq_cont hbdd hxP hx_lim hx_bdd
    · push Not at hx_bdd
      have hx_atTop : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
        tendsto_atTop.mpr fun R ↦ by
          obtain ⟨N, hN⟩ := hx_bdd R
          exact eventually_atTop.mpr ⟨N, fun k hk ↦ (hN k hk).le⟩
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_atTop.eventually_gt_atTop 0)
      let x' : ℕ → V := fun k ↦ x (k + N₀)
      have hx'_mem (k : ℕ) : x' k ∈ P := hxP (k + N₀)
      have hx'_norm_pos (k : ℕ) : 0 < ‖x' k‖ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hx'_atTop : Tendsto (fun k ↦ ‖x' k‖) atTop atTop :=
        hx_atTop.comp (tendsto_add_atTop_nat N₀)
      have hx'_qlim : Tendsto (fun k ↦ q (x' k)) atTop (𝓝 (sInf (q '' P))) :=
        hx_lim.comp (tendsto_add_atTop_nat N₀)
      let u : ℕ → V := fun k ↦ ‖x' k‖⁻¹ • x' k
      have hu_sphere (k : ℕ) : u k ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (hx'_norm_pos k).ne']
      obtain ⟨d, hd_sphere, φ, hφ_mono, hu_conv⟩ :=
        (isCompact_sphere (0 : V) 1).tendsto_subseq hu_sphere
      have hd_norm : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd_sphere
      have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd_norm
      let x'' : ℕ → V := fun k ↦ x' (φ k)
      let u'' : ℕ → V := fun k ↦ u (φ k)
      have hx''_mem (k : ℕ) : x'' k ∈ P := hx'_mem (φ k)
      have hx''_norm_pos (k : ℕ) : 0 < ‖x'' k‖ := hx'_norm_pos (φ k)
      have hx''_atTop : Tendsto (fun k ↦ ‖x'' k‖) atTop atTop :=
        hx'_atTop.comp hφ_mono.tendsto_atTop
      have hx''_qlim : Tendsto (fun k ↦ q (x'' k)) atTop (𝓝 (sInf (q '' P))) :=
        hx'_qlim.comp hφ_mono.tendsto_atTop
      have hu''_conv : Tendsto u'' atTop (𝓝 d) := hu_conv
      have hx''_eq (k : ℕ) : x'' k = ‖x'' k‖ • u'' k := by
        dsimp [x'', u'', u]
        rw [smul_inv_smul₀ (hx''_norm_pos k).ne']
      obtain ⟨n, g, hP_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
      have hd_rec_lin (i : Fin n) : (g i).contLinear d ≤ 0 := by
        have hle (k : ℕ) : (g i).contLinear (u'' k) + g i 0 / ‖x'' k‖ ≤ 0 := by
          have hgx : g i (x'' k) ≤ 0 := by
            have hx := hx''_mem k; rw [hP_eq] at hx; exact hx i
          have hde : g i (x'' k) = ‖x'' k‖ * (g i).contLinear (u'' k) + g i 0 := by
            have hsub := (g i).contLinear_apply_vsub (x'' k) 0
            rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at hsub
            conv_lhs at hsub => rw [hx''_eq k, map_smul, smul_eq_mul]
            linarith
          have hpos := hx''_norm_pos k
          have hmul : ‖x'' k‖ * ((g i).contLinear (u'' k) + g i 0 / ‖x'' k‖) ≤ 0 := by
            calc ‖x'' k‖ * ((g i).contLinear (u'' k) + g i 0 / ‖x'' k‖)
                = ‖x'' k‖ * (g i).contLinear (u'' k) + g i 0 := by
                  rw [mul_add, mul_div_cancel₀ _ hpos.ne']
              _ = g i (x'' k) := hde.symm
              _ ≤ 0 := hgx
          exact nonpos_of_mul_nonpos_right hmul hpos
        have htend : Tendsto (fun k ↦ (g i).contLinear (u'' k) + g i 0 / ‖x'' k‖) atTop
            (𝓝 ((g i).contLinear d + 0)) :=
          (((g i).contLinear.continuous.tendsto d).comp hu''_conv).add
            (tendsto_const_nhds.div_atTop hx''_atTop)
        rw [add_zero] at htend
        exact le_of_tendsto htend (Eventually.of_forall hle)
      have hd_rec : ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ P := by
        intro x₀ hx₀ t ht
        rw [hP_eq] at hx₀ ⊢
        intro i
        have hsub := (g i).contLinear_apply_vsub (x₀ + t • d) x₀
        rw [vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul, vsub_eq_sub] at hsub
        have hle := mul_nonpos_of_nonneg_of_nonpos ht (hd_rec_lin i)
        linarith [hx₀ i]
      have hBdd_zero : B d d = 0 := by
        have hdiv_lhs : Tendsto (fun k ↦ q (x'' k) / ‖x'' k‖ ^ 2) atTop (𝓝 0) :=
          hx''_qlim.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hx''_atTop)
        have hB_uu : Tendsto (fun k ↦ B (u'' k) (u'' k)) atTop (𝓝 (B d d)) :=
          (hB_cont.tendsto (d, d)).comp (hu''_conv.prodMk_nhds hu''_conv)
        have hdiv_rhs : Tendsto (fun k ↦ c₀ / ‖x'' k‖ ^ 2 + ℓ (u'' k) / ‖x'' k‖ +
            (1 / 2 : ℝ) * B (u'' k) (u'' k)) atTop (𝓝 (0 + 0 + (1 / 2 : ℝ) * B d d)) := by
          refine ((tendsto_const_nhds.div_atTop
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hx''_atTop)).add
            (((hℓ_cont.tendsto d).comp hu''_conv).div_atTop hx''_atTop)).add ?_
          exact tendsto_const_nhds.mul hB_uu
        have hev_eq : ∀ k, q (x'' k) / ‖x'' k‖ ^ 2 =
            c₀ / ‖x'' k‖ ^ 2 + ℓ (u'' k) / ‖x'' k‖ + (1 / 2 : ℝ) * B (u'' k) (u'' k) := by
          intro k
          have hpos := hx''_norm_pos k
          have hx_lhs : q (x'' k) =
              c₀ + ‖x'' k‖ * ℓ (u'' k) + (1 / 2 : ℝ) * ‖x'' k‖ ^ 2 * B (u'' k) (u'' k) := by
            dsimp [q]
            conv_lhs => rw [hx''_eq k]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            ring
          rw [hx_lhs]
          field_simp [hpos.ne']
        simp_rw [hev_eq] at hdiv_lhs
        have heq0 := tendsto_nhds_unique hdiv_lhs hdiv_rhs
        linarith
      have hlin_nonneg : ∀ x ∈ P, 0 ≤ ℓ d + B x d := by
        intro x₀ hx₀
        by_contra hneg
        push Not at hneg
        let t : ℝ := (q x₀ - sInf (q '' P) + 1) / (-(ℓ d + B x₀ d))
        have hle_inf : sInf (q '' P) ≤ q x₀ := csInf_le hbdd ⟨x₀, hx₀, rfl⟩
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) (neg_pos.mpr hneg).le
        have hmem : x₀ + t • d ∈ P := hd_rec x₀ hx₀ t ht_nn
        have hle : sInf (q '' P) ≤ q (x₀ + t • d) := csInf_le hbdd ⟨_, hmem, rfl⟩
        rw [hq_ray, hBdd_zero, mul_zero, add_zero] at hle
        have hprod : t * (ℓ d + B x₀ d) = -(q x₀ - sInf (q '' P) + 1) := by
          dsimp [t]
          field_simp [hneg.ne]
        linarith
      by_cases hneg_lin : ∃ i : Fin n, (g i).contLinear d < 0
      · let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (g i).contLinear d < 0
        have hI_ne : I.Nonempty := by
          obtain ⟨i, hi⟩ := hneg_lin
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let ratio (k : ℕ) (i : Fin n) : ℝ := g i (x'' k) / (g i).contLinear d
        have hratio_nn (k : ℕ) {i : Fin n} (hi : i ∈ I) : 0 ≤ ratio k i := by
          have hi_lt : (g i).contLinear d < 0 := (Finset.mem_filter.mp hi).2
          have hgx : g i (x'' k) ≤ 0 := by
            have hx := hx''_mem k; rw [hP_eq] at hx; exact hx i
          exact div_nonneg_of_nonpos hgx hi_lt.le
        let t_seq (k : ℕ) : ℝ := I.inf' hI_ne (ratio k)
        have ht_spec (k : ℕ) : ∃ i ∈ I, ratio k i = t_seq k := by
          obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hI_ne (ratio k)
          exact ⟨i, hi, hmin.symm⟩
        choose idx hidx_mem hidx_eq using ht_spec
        let z : ℕ → V := fun k ↦ x'' k - t_seq k • d
        have hz_mem (k : ℕ) : z k ∈ P := by
          rw [hP_eq]
          intro i
          have hsub := (g i).contLinear_apply_vsub (x'' k - t_seq k • d) (x'' k)
          rw [vsub_eq_sub, sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, vsub_eq_sub] at hsub
          have hgx : g i (x'' k) ≤ 0 := by
            have hx := hx''_mem k; rw [hP_eq] at hx; exact hx i
          by_cases hi : i ∈ I
          · have hi_lt : (g i).contLinear d < 0 := (Finset.mem_filter.mp hi).2
            have hle_t : t_seq k ≤ ratio k i := Finset.inf'_le (ratio k) hi
            have hmul : ratio k i * (g i).contLinear d ≤ t_seq k * (g i).contLinear d :=
              mul_le_mul_of_nonpos_right hle_t hi_lt.le
            have hrat : ratio k i * (g i).contLinear d = g i (x'' k) := by
              dsimp [ratio]; exact div_mul_cancel₀ _ hi_lt.ne
            rw [hrat] at hmul
            linarith
          · have hi_eq : (g i).contLinear d = 0 := by
              have hnot : ¬ (g i).contLinear d < 0 := fun hlt ↦
                hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
              exact le_antisymm (hd_rec_lin i) (not_lt.mp hnot)
            rw [hi_eq, mul_zero, neg_zero] at hsub
            linarith
        have hz_act (k : ℕ) : g (idx k) (z k) = 0 := by
          have hi_lt : (g (idx k)).contLinear d < 0 := (Finset.mem_filter.mp (hidx_mem k)).2
          have hsub := (g (idx k)).contLinear_apply_vsub (z k) (x'' k)
          have hz_sub : z k -ᵥ x'' k = (-t_seq k) • d := by
            change x'' k - t_seq k • d - x'' k = (-t_seq k) • d
            rw [sub_sub_cancel_left, neg_smul]
          rw [hz_sub, map_smul, smul_eq_mul, ← hidx_eq k, vsub_eq_sub] at hsub
          have hrat : ratio k (idx k) * (g (idx k)).contLinear d = g (idx k) (x'' k) := by
            dsimp [ratio]; exact div_mul_cancel₀ _ hi_lt.ne
          rw [neg_mul, hrat] at hsub
          linarith
        have hqz_le (k : ℕ) : q (z k) ≤ q (x'' k) := by
          have ht_nn : 0 ≤ t_seq k := by
            rw [← hidx_eq k]; exact hratio_nn k (hidx_mem k)
          have hlin := hlin_nonneg (x'' k) (hx''_mem k)
          have hval : z k = x'' k + (-t_seq k) • d := by
            dsimp [z]; rw [neg_smul, sub_eq_add_neg]
          rw [hval, hq_ray, hBdd_zero, mul_zero, add_zero]
          nlinarith
        obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
        have : Infinite {k : ℕ // idx k = i₀} := hi₀_inf
        obtain ⟨k₀⟩ := Nonempty.intro (Classical.arbitrary {k : ℕ // idx k = i₀})
        have hi₀_mem : i₀ ∈ I := k₀.property ▸ hidx_mem k₀.val
        have hi₀_lt : (g i₀).contLinear d < 0 := (Finset.mem_filter.mp hi₀_mem).2
        let F : Set V := P ∩ {x : V | g i₀ x = 0}
        have hF_eq : F = P ∩ {x : V | -g i₀ x ≤ 0} := by
          ext y
          refine and_congr_right fun hyP ↦ ?_
          have hgy : g i₀ y ≤ 0 := by rw [hP_eq] at hyP; exact hyP i₀
          simp only [Set.mem_ofPred_eq, neg_nonpos]
          exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hgy h⟩
        have hF_poly : TauCeti.IsConvexPolyhedron F := by
          rw [hF_eq]; exact hP.inter (TauCeti.isConvexPolyhedron_setOf_le (-g i₀))
        have hz_F (k : ℕ) (hk : idx k = i₀) : z k ∈ F := ⟨hz_mem k, hk ▸ hz_act k⟩
        have hF_ne : F.Nonempty := ⟨z k₀.val, hz_F k₀.val k₀.property⟩
        have hF_dim : Module.finrank ℝ (affineSpan ℝ F).direction < m := by
          have hwitness : ∃ p ∈ P, (g i₀).toAffineMap p ≠ 0 := by
            have hp_mem : z k₀.val + d ∈ P := by
              simpa [one_smul] using hd_rec (z k₀.val) (hz_mem k₀.val) 1 zero_le_one
            refine ⟨z k₀.val + d, hp_mem, ?_⟩
            have hsub := (g i₀).contLinear_apply_vsub (z k₀.val + d) (z k₀.val)
            rw [vsub_eq_sub, add_sub_cancel_left, vsub_eq_sub] at hsub
            have hact : g i₀ (z k₀.val) = 0 := (hz_F k₀.val k₀.property).2
            have hval : (g i₀).toAffineMap (z k₀.val + d) = (g i₀).contLinear d := by
              change g i₀ (z k₀.val + d) = _; linarith
            rw [hval]
            exact hi₀_lt.ne
          have hlt := (g i₀).toAffineMap.finrank_direction_inter_zero_lt hF_ne hwitness
          exact hlt.trans_le hdim
        have hF_bdd : BddBelow (q '' F) := hbdd.mono (Set.image_mono Set.inter_subset_left)
        obtain ⟨xStar, hxStar_F, hxStar_min⟩ := ih _ hF_dim F hF_poly le_rfl hF_ne hF_bdd
        refine ⟨xStar, hxStar_F.1, fun y hy ↦ ?_⟩
        have hq_le_inf : q xStar ≤ sInf (q '' P) := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨N, hN⟩ :=
            eventually_atTop.mp (hx''_qlim.eventually_lt_const (lt_add_of_pos_right _ hε))
          obtain ⟨k, hk_eq, hk_gt⟩ :=
            (Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hi₀_inf)) N
          have hzkF : z k ∈ F := hz_F k hk_eq
          calc q xStar ≤ q (z k) := hxStar_min hzkF
            _ ≤ q (x'' k) := hqz_le k
            _ ≤ sInf (q '' P) + ε := (hN k hk_gt.le).le
        exact hq_le_inf.trans (csInf_le hbdd ⟨y, hy, rfl⟩)
      · push Not at hneg_lin
        have hd_lin_zero : ∀ i : Fin n, (g i).contLinear d = 0 :=
          fun i ↦ le_antisymm (hd_rec_lin i) (hneg_lin i)
        have hd_line : ∀ x ∈ P, ∀ t : ℝ, x + t • d ∈ P := by
          intro x₀ hx₀ t
          rw [hP_eq] at hx₀ ⊢
          intro i
          have hsub := (g i).contLinear_apply_vsub (x₀ + t • d) x₀
          rw [vsub_eq_sub, add_sub_cancel_left, map_smul, hd_lin_zero i, smul_zero,
            vsub_eq_sub] at hsub
          linarith [hx₀ i]
        have hlin_zero : ∀ x ∈ P, ℓ d + B x d = 0 := by
          intro x₀ hx₀
          refine le_antisymm ?_ (hlin_nonneg x₀ hx₀)
          by_contra hpos
          push Not at hpos
          let t : ℝ := -(q x₀ - sInf (q '' P) + 1) / (ℓ d + B x₀ d)
          have hmem : x₀ + t • d ∈ P := hd_line x₀ hx₀ t
          have hle : sInf (q '' P) ≤ q (x₀ + t • d) := csInf_le hbdd ⟨_, hmem, rfl⟩
          rw [hq_ray, hBdd_zero, mul_zero, add_zero] at hle
          have hprod : t * (ℓ d + B x₀ d) = -(q x₀ - sInf (q '' P) + 1) := by
            dsimp [t]; field_simp [hpos.ne']
          linarith
        have hq_inv : ∀ x ∈ P, ∀ t : ℝ, q (x + t • d) = q x := by
          intro x₀ hx₀ t
          rw [hq_ray, hlin_zero x₀ hx₀, hBdd_zero]; ring
        obtain ⟨φ, _, hφ_d⟩ := exists_dual_vector ℝ d (norm_ne_zero_iff.mpr hd_ne)
        have hφ_d1 : φ d = 1 := by simpa [hd_norm] using hφ_d
        let F : Set V := P ∩ {x : V | φ x = 0}
        have hF_eq : F = P ∩ ({x : V | φ.toContinuousAffineMap x ≤ 0} ∩
            {x : V | (-φ).toContinuousAffineMap x ≤ 0}) := by
          ext y
          simp only [F, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact and_congr_right fun _ ↦ by
            change φ y = 0 ↔ φ y ≤ 0 ∧ -φ y ≤ 0
            rw [neg_nonpos, le_antisymm_iff]
        have hF_poly : TauCeti.IsConvexPolyhedron F := by
          rw [hF_eq]
          exact hP.inter ((TauCeti.isConvexPolyhedron_setOf_le φ.toContinuousAffineMap).inter
            (TauCeti.isConvexPolyhedron_setOf_le (-φ).toContinuousAffineMap))
        have hproj (y : V) (hy : y ∈ P) : y + (-φ y) • d ∈ F := by
          refine ⟨hd_line y hy (-φ y), ?_⟩
          change φ (y + (-φ y) • d) = 0
          rw [map_add, map_smul, smul_eq_mul, hφ_d1, mul_one, add_neg_cancel]
        obtain ⟨x₀, hx₀⟩ := hne
        have hF_ne : F.Nonempty := ⟨x₀ + (-φ x₀) • d, hproj x₀ hx₀⟩
        have hF_dim : Module.finrank ℝ (affineSpan ℝ F).direction < m := by
          have hwitness : ∃ p ∈ P, φ.toLinearMap.toAffineMap p ≠ 0 := by
            obtain ⟨y₀, hy₀⟩ := hF_ne
            have hp_mem : y₀ + d ∈ P := by
              simpa [one_smul] using hd_line y₀ hy₀.1 1
            refine ⟨y₀ + d, hp_mem, ?_⟩
            have hy₀_zero : φ y₀ = 0 := hy₀.2
            change φ (y₀ + d) ≠ 0
            rw [map_add, hy₀_zero, zero_add, hφ_d1]
            exact one_ne_zero
          have hlt := φ.toLinearMap.toAffineMap.finrank_direction_inter_zero_lt hF_ne hwitness
          exact hlt.trans_le hdim
        have hF_bdd : BddBelow (q '' F) := hbdd.mono (Set.image_mono Set.inter_subset_left)
        obtain ⟨xStar, hxStar_F, hxStar_min⟩ := ih _ hF_dim F hF_poly le_rfl hF_ne hF_bdd
        refine ⟨xStar, hxStar_F.1, fun y hy ↦ ?_⟩
        calc q xStar ≤ q (y + (-φ y) • d) := hxStar_min (hproj y hy)
          _ = q y := hq_inv y hy (-φ y)

end FrankWolfeCore

section FrankWolfeTheorems

/-- **Frank–Wolfe theorem (coordinate-independent polyhedral form).** Let `P` be a nonempty
convex polyhedron (`TauCeti.IsConvexPolyhedron P`) in a finite-dimensional real normed space `V`,
and let $q(x) = B(x, x) + \ell(x) + c_0$ be any quadratic function given by a bilinear form `B`,
a linear functional `ℓ`, and a constant `c₀` (with no symmetry or positive semidefiniteness
assumption on `B`). If `q` is bounded below on `P`, then `q` attains its global minimum on `P`. -/
theorem exists_isMinOn_quad_of_isConvexPolyhedron
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) (c₀ : ℝ)
    (hbdd : BddBelow ((fun x ↦ B x x + ℓ x + c₀) '' P)) :
    ∃ x ∈ P, IsMinOn (fun x ↦ B x x + ℓ x + c₀) P x := by
  let B_s : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ B u v + B v u
          map_add' := fun v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun r v ↦ by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have hB_s_symm : ∀ u v, B_s u v = B_s v u := fun u v ↦ add_comm (B u v) (B v u)
  have hq_eq : (fun x ↦ B x x + ℓ x + c₀) = (fun x ↦ c₀ + ℓ x + (1 / 2 : ℝ) * B_s x x) := by
    ext x
    change B x x + ℓ x + c₀ = c₀ + ℓ x + (1 / 2 : ℝ) * (B x x + B x x)
    ring
  rw [hq_eq] at hbdd ⊢
  exact exists_isMinOn_quad_symm_aux B_s hB_s_symm ℓ c₀
    (Module.finrank ℝ (affineSpan ℝ P).direction) P hP le_rfl hne hbdd

variable {ι κ : Type*} [Fintype ι]

/-- Every matrix half-space polyhedron `A.halfspacePolyhedron b` with finitely many rows is a
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_halfspacePolyhedron [Finite κ] (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    TauCeti.IsConvexPolyhedron (A.halfspacePolyhedron b) := by
  let ℓ (i : κ) : (ι → ℝ) →L[ℝ] ℝ := ∑ j : ι, A i j • ContinuousLinearMap.proj j
  let g (i : κ) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (ι → ℝ) (b i)
  have heq : A.halfspacePolyhedron b = {x : ι → ℝ | ∀ i, g i x ≤ 0} := by
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hval : g i x = (A *ᵥ x) i - b i := by
      simp [g, ℓ, Matrix.mulVec, dotProduct]
    rw [hval, sub_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every QP feasible set `Optimization.qpFeasibleSet A b` with finitely many constraints is a
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_qpFeasibleSet [Finite κ] (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    TauCeti.IsConvexPolyhedron (qpFeasibleSet A b) := by
  have heq : qpFeasibleSet A b = A.halfspacePolyhedron b := by
    ext p; simp [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  rw [heq]
  exact isConvexPolyhedron_halfspacePolyhedron A b

/-- **Frank–Wolfe theorem (1956)** for `Optimization.qpObj`: if the quadratic objective
$q(p) = g^\top p + \tfrac{1}{2} p^\top H p$ is bounded below on a nonempty matrix half-space
polyhedron $P = \{p \mid A p \le b\}$ (`Matrix.halfspacePolyhedron A b`), then $q$ attains its
global minimum on $P$. No symmetry or positive semidefiniteness of `H` is assumed. -/
theorem exists_isMinOn_qpObj_of_bddBelow [Finite κ] (H : Matrix ι ι ℝ) (g : ι → ℝ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : BddBelow (qpObj H g '' A.halfspacePolyhedron b)) :
    ∃ p ∈ A.halfspacePolyhedron b, IsMinOn (qpObj H g) (A.halfspacePolyhedron b) p := by
  let B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ v))
          map_add' := fun v₁ v₂ ↦ by rw [mulVec_add, dotProduct_add, mul_add]
          map_smul' := fun r v ↦ by
            rw [mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, add_dotProduct, LinearMap.add_apply]
        ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_dotProduct, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]
        ring }
  let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ g ⬝ᵥ u
      map_add' := fun u₁ u₂ ↦ dotProduct_add g u₁ u₂
      map_smul' := fun r u ↦ by
        rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply] }
  have hq : (fun p : ι → ℝ ↦ B p p + ℓ p + 0) = qpObj H g := by
    ext p; simp [B, ℓ, qpObj_def]; ring
  rw [← hq] at hbdd ⊢
  exact exists_isMinOn_quad_of_isConvexPolyhedron
    (isConvexPolyhedron_halfspacePolyhedron A b) hne B ℓ 0 hbdd

/-- **Frank–Wolfe theorem (`IsQPPrimalOpt` form)**: if `qpObj H g` is bounded below on a nonempty
feasible polyhedron `qpFeasibleSet A b`, there exists a global primal minimizer `p` satisfying
`Optimization.IsQPPrimalOpt H g A b p`. -/
theorem exists_isQPPrimalOpt_of_bddBelow [Finite κ] (H : Matrix ι ι ℝ) (g : ι → ℝ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hfeas : ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀)
    (hbdd : BddBelow (qpObj H g '' qpFeasibleSet A b)) :
    ∃ p : ι → ℝ, IsQPPrimalOpt H g A b p := by
  have heq : qpFeasibleSet A b = A.halfspacePolyhedron b := by
    ext p; simp [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  obtain ⟨p₀, hp₀⟩ := hfeas
  have hne : (A.halfspacePolyhedron b).Nonempty := ⟨p₀, heq ▸ hp₀⟩
  obtain ⟨p, hp, hmin⟩ :=
    exists_isMinOn_qpObj_of_bddBelow H g A b hne (heq ▸ hbdd)
  exact ⟨p, isQPPrimalOpt_iff_isMinOn.mpr ⟨heq.symm ▸ hp, heq.symm ▸ hmin⟩⟩

/-- **Frank–Wolfe theorem (`IsLeast` form)**: if `qpObj H g` is bounded below on a nonempty
matrix half-space polyhedron $P = \{p \mid A p \le b\}$, then `qpObj H g '' P` has a least
element achieved at some $p \in P$. -/
theorem exists_isLeast_qpObj_of_bddBelow [Finite κ] (H : Matrix ι ι ℝ) (g : ι → ℝ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : BddBelow (qpObj H g '' A.halfspacePolyhedron b)) :
    ∃ p ∈ A.halfspacePolyhedron b,
      IsLeast (qpObj H g '' A.halfspacePolyhedron b) (qpObj H g p) := by
  obtain ⟨p, hp, hmin⟩ := exists_isMinOn_qpObj_of_bddBelow H g A b hne hbdd
  refine ⟨p, hp, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmin hq

/-- **Frank–Wolfe theorem ($x^\top Q x + c^\top x$ form)**: for any square matrix `Q` and linear
vector `c`, if $x \mapsto x^\top Q x + c^\top x$ is bounded below on a nonempty matrix half-space
polyhedron `A.halfspacePolyhedron b`, then it attains its global minimum on
`A.halfspacePolyhedron b`. -/
theorem exists_isMinOn_quad_add_linear_of_bddBelow [Finite κ] (Q : Matrix ι ι ℝ) (c : ι → ℝ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : BddBelow ((fun x ↦ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x) '' A.halfspacePolyhedron b)) :
    ∃ x ∈ A.halfspacePolyhedron b,
      IsMinOn (fun x ↦ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x) (A.halfspacePolyhedron b) x := by
  have heq : (fun x ↦ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x) = qpObj (2 • Q) c :=
    funext (dotProduct_mulVec_add_dotProduct_eq_qpObj Q c)
  rw [heq] at hbdd ⊢
  exact exists_isMinOn_qpObj_of_bddBelow (2 • Q) c A b hne hbdd

end FrankWolfeTheorems

section Witnesses

private def indefQuadFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def nonnegOrthantMatFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else 0

/-- Positive witness on `Fin 2` showing positive semidefiniteness is not needed in the
Frank–Wolfe theorem: the indefinite quadratic $p_0 p_1$ (`qpObj indefQuadFin2 0 p = p 0 * p 1`,
neither `PosSemidef` nor negative `PosSemidef`) is bounded below on the nonnegative quadrant
$\{p \mid -p \le 0\}$ and attains its minimum at $(0, 0)$. -/
theorem exists_indefinite_qp_attainment_witness_fin2 :
    ∃ (H A : Matrix (Fin 2) (Fin 2) ℝ) (g b pStar : Fin 2 → ℝ),
      ¬ H.PosSemidef ∧ ¬ (-H).PosSemidef ∧
      BddBelow (qpObj H g '' A.halfspacePolyhedron b) ∧
      IsQPPrimalOpt H g A b pStar := by
  let H := indefQuadFin2
  let A := nonnegOrthantMatFin2
  let g : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := 0
  let pStar : Fin 2 → ℝ := 0
  have hobj (p : Fin 2 → ℝ) : qpObj H g p = p 0 * p 1 := by
    simp [H, indefQuadFin2, g, qpObj_def, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hfeas_iff (p : Fin 2 → ℝ) : p ∈ A.halfspacePolyhedron b ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 := by
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Fin.forall_fin_two,
      A, nonnegOrthantMatFin2, b, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hnot_psd : ¬ H.PosSemidef := fun hpsd ↦ by
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ (H *ᵥ v) = -2 := by
      simp [H, indefQuadFin2, v, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    linarith
  have hnot_npsd : ¬ (-H).PosSemidef := fun hpsd ↦ by
    let v : Fin 2 → ℝ := fun i ↦ 1
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ ((-H) *ᵥ v) = -2 := by
      simp [H, indefQuadFin2, v, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    linarith
  have hbdd : BddBelow (qpObj H g '' A.halfspacePolyhedron b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [hobj]
    obtain ⟨hp0, hp1⟩ := (hfeas_iff p).mp hp
    exact mul_nonneg hp0 hp1
  have hopt : IsQPPrimalOpt H g A b pStar := by
    refine ⟨fun i ↦ ?_, fun q hq ↦ ?_⟩
    · fin_cases i <;> simp [A, nonnegOrthantMatFin2, b, pStar, mulVec, dotProduct]
    · have hq' : q ∈ A.halfspacePolyhedron b := hq
      obtain ⟨hq0, hq1⟩ := (hfeas_iff q).mp hq'
      rw [hobj, hobj]
      simpa [pStar] using mul_nonneg hq0 hq1
  exact ⟨H, A, g, b, pStar, hnot_psd, hnot_npsd, hbdd, hopt⟩

/-- Negative witness on `Fin 2` showing polyhedrality is essential in the Frank–Wolfe theorem:
on the nonempty closed convex non-polyhedral set $S = \{x \mid 0 \le x_0,\, 0 \le x_1,\,
1 \le x_0 x_1\}$, the linear objective $q(x) = x_0$ (`qpObj 0 g x`) is bounded below by $0$, yet
attains no minimum on $S$ (and consequently `¬ TauCeti.IsConvexPolyhedron S`). -/
theorem exists_nonpolyhedral_closed_convex_no_attainment_fin2 :
    ∃ (S : Set (Fin 2 → ℝ)) (g : Fin 2 → ℝ),
      S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ ¬ TauCeti.IsConvexPolyhedron S ∧
      BddBelow (qpObj 0 g '' S) ∧ ¬ ∃ x ∈ S, IsMinOn (qpObj 0 g) S x := by
  let S : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1}
  let g : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hobj (x : Fin 2 → ℝ) : qpObj 0 g x = x 0 := by
    simp [g, dotProduct]
  have hne : S.Nonempty := ⟨fun _ ↦ 1, by simp [S]⟩
  have hclosed : IsClosed S :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le continuous_const ((continuous_apply 0).mul (continuous_apply 1))))
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    have hcross_sq : 4 ≤ (x 0 * y 1 + x 1 * y 0) ^ 2 := by
      have h1 : 1 ≤ (x 0 * x 1) * (y 0 * y 1) :=
        one_mul (1 : ℝ) ▸ mul_le_mul hx.2.2 hy.2.2 zero_le_one (mul_nonneg hx.1 hx.2.1)
      have h2 : 0 ≤ (x 0 * y 1 - x 1 * y 0) ^ 2 := sq_nonneg _
      nlinarith
    have hcross : 2 ≤ x 0 * y 1 + x 1 * y 0 := by
      have hnn : 0 ≤ x 0 * y 1 + x 1 * y 0 :=
        add_nonneg (mul_nonneg hx.1 hy.2.1) (mul_nonneg hx.2.1 hy.1)
      nlinarith
    have hprod : 1 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by
      calc (1 : ℝ) = (a + b) ^ 2 := by rw [hab, one_pow]
        _ = a ^ 2 * 1 + b ^ 2 * 1 + a * b * 2 := by ring
        _ ≤ a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) + a * b * (x 0 * y 1 + x 1 * y 0) := by
          gcongr
          · exact hx.2.2
          · exact hy.2.2
        _ = (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by ring
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hprod
  have hbdd : BddBelow (qpObj 0 g '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hobj]
    exact hx.1
  have hno_min : ¬ ∃ x ∈ S, IsMinOn (qpObj 0 g) S x := by
    rintro ⟨x, hx, hmin⟩
    have hx0_pos : 0 < x 0 := by
      refine lt_of_le_of_ne hx.1 fun h0 ↦ ?_
      have hprod := hx.2.2
      rw [← h0, zero_mul] at hprod
      linarith
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 / 2 else 2 * x 1
    have hyS : y ∈ S := by
      refine ⟨by simp [y]; linarith, by simp [y]; linarith [hx.2.1], ?_⟩
      simpa [y, show (x 0 / 2) * (2 * x 1) = x 0 * x 1 by ring] using hx.2.2
    have hle : qpObj 0 g x ≤ qpObj 0 g y := hmin hyS
    rw [hobj, hobj] at hle
    simp [y] at hle
    linarith
  have hnot_poly : ¬ TauCeti.IsConvexPolyhedron S := fun hpoly ↦ by
    let ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ g ⬝ᵥ x
        map_add' := fun u v ↦ dotProduct_add g u v
        map_smul' := fun r u ↦ by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply] }
    have hq : (fun x : Fin 2 → ℝ ↦
        (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ) x x + ℓ x + 0) = qpObj 0 g := by
      ext x; simp [ℓ, qpObj_def]
    rw [← hq] at hbdd
    obtain ⟨x, hx, hmin⟩ := exists_isMinOn_quad_of_isConvexPolyhedron hpoly hne 0 ℓ 0 hbdd
    rw [hq] at hmin
    exact hno_min ⟨x, hx, hmin⟩
  exact ⟨S, g, hne, hclosed, hconv, hnot_poly, hbdd, hno_min⟩

end Witnesses

end Optimization
