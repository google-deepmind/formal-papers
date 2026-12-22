module

public import PaperLib.Analysis.C0DirectSum.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Data.Nat.Pairing

/-!
# Continuous Duals of $c_0$-Direct Sums and the Model Spaces `c0SumL1` and `c0SumL2`

This module establishes the isometric identification between the continuous dual of a $c_0$-direct
sum `C0DirectSum 𝕜 X` and the `ℓ^1`-direct sum `lp (fun i ↦ StrongDual 𝕜 (X i)) 1` over
`𝕜 ∈ {ℝ, ℂ}`, defines the model Banach spaces `NormedSpace.c0SumLp 𝕜 p`, `NormedSpace.c0SumL1 𝕜`,
and `NormedSpace.c0SumL2 𝕜`, and proves their Pełczyński $c_0$-stabilization and complemented
subspace embeddings of `PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)` and `C₀(ℕ, 𝕜)`.

## Main declarations

- `C0DirectSum.dualEquiv`: isometric dual equivalence
  `lp (fun i ↦ StrongDual 𝕜 (X i)) 1 ≃ₗᵢ[𝕜] StrongDual 𝕜 (C0DirectSum 𝕜 X)` over `𝕜 ∈ {ℝ, ℂ}`.
- `NormedSpace.c0SumLp`, `NormedSpace.c0SumL1`, `NormedSpace.c0SumL2`: the model spaces
  `(⨁_n ℓ_p^{n+1})_{c_0}` (`p = 1, 2`).
- `NormedSpace.isComplementedSubspaceIso_piLp_c0SumLp`: `1`-complemented embedding of each block
  `PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)` into `c0SumLp 𝕜 p`.
- `NormedSpace.isComplementedSubspaceIso_zeroAtInfty_c0SumLp`: `1`-complemented embedding of
  `C₀(ℕ, 𝕜)` into `c0SumLp 𝕜 p`.
- `NormedSpace.nonempty_c0SumLp_stabilize`: Pełczyński stabilization
  `c0SumLp 𝕜 p ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ c0SumLp 𝕜 p)`.

## References

* Sanne ter Horst, Niels Jakob Laustsen, *Equivalence after extension and Schur coupling for
  Fredholm operators on Banach spaces*, arXiv:2210.16926 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace C0DirectSum

section Dual

variable {𝕜 ι : Type*} [RCLike 𝕜] {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

private theorem sum_norm_comp_single_le (Λ : StrongDual 𝕜 (C0DirectSum 𝕜 X))
    (s : Finset ι) : ∑ i ∈ s, ‖Λ.comp (single (𝕜 := 𝕜) i)‖ ≤ ‖Λ‖ := by
  classical
  suffices hε : ∀ ε : ℝ, 0 < ε → ∑ i ∈ s, ‖Λ.comp (single (𝕜 := 𝕜) i)‖ ≤ ‖Λ‖ + ε by
    by_contra! hlt
    have h1 := hε ((∑ i ∈ s, ‖Λ.comp (single (𝕜 := 𝕜) i)‖ - ‖Λ‖) / 2) (by linarith)
    linarith
  intro ε hε
  set δ : ℝ := ε / ((s.card : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hx_ex : ∀ i : ι, ∃ v : X i, ‖v‖ ≤ 1 ∧
      ‖Λ.comp (single (𝕜 := 𝕜) i)‖ - δ ≤ ‖Λ (single (𝕜 := 𝕜) i v)‖ := by
    intro i
    by_cases hle : ‖Λ.comp (single (𝕜 := 𝕜) i)‖ ≤ δ
    · refine ⟨0, by simp, ?_⟩
      have h0 : ‖Λ (single (𝕜 := 𝕜) i 0)‖ = 0 := by simp
      linarith
    · push Not at hle
      have hc_nn : 0 ≤ ‖Λ.comp (single (𝕜 := 𝕜) i)‖ - δ := by linarith
      have hnot : ¬ ∀ v : X i, ‖(Λ.comp (single (𝕜 := 𝕜) i)) v‖ ≤
          (‖Λ.comp (single (𝕜 := 𝕜) i)‖ - δ) * ‖v‖ := by
        intro hb
        have := (Λ.comp (single (𝕜 := 𝕜) i)).opNorm_le_bound hc_nn hb
        linarith
      push Not at hnot
      obtain ⟨w, hw⟩ := hnot
      have hw_pos : 0 < ‖w‖ := by
        by_contra! hw0
        have hwz : w = 0 := norm_eq_zero.1 (le_antisymm hw0 (norm_nonneg w))
        have hw0' : ‖(Λ.comp (single (𝕜 := 𝕜) i)) w‖ = 0 := by simp [hwz]
        have hmul0 : (‖Λ.comp (single (𝕜 := 𝕜) i)‖ - δ) * ‖w‖ = 0 := by simp [hwz]
        linarith
      refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, ?_, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      · rw [← ContinuousLinearMap.comp_apply, map_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 hw_pos.le), ← div_eq_inv_mul, le_div_iff₀ hw_pos]
        exact hw.le
  choose v hv_norm hv_val using hx_ex
  have hθ_ex (i : ι) : ∃ θ : 𝕜, ‖θ‖ = 1 ∧ θ * Λ (single (𝕜 := 𝕜) i (v i)) =
      ‖Λ (single (𝕜 := 𝕜) i (v i))‖ := by
    obtain ⟨θ, hθ, hmul⟩ := RCLike.exists_norm_eq_mul_self (Λ (single (𝕜 := 𝕜) i (v i)))
    exact ⟨θ, hθ, hmul.symm⟩
  choose θ hθ_norm hθ_mul using hθ_ex
  let g : C0DirectSum 𝕜 X := ∑ i ∈ s, single (𝕜 := 𝕜) i (θ i • v i)
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [norm_sum_single, ← NNReal.coe_one, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_smul, hθ_norm i, one_mul]
    exact hv_norm i
  have hΛg : ‖Λ g‖ = ∑ i ∈ s, ‖Λ (single (𝕜 := 𝕜) i (v i))‖ := by
    have hsum : Λ g = ((∑ i ∈ s, ‖Λ (single (𝕜 := 𝕜) i (v i))‖ : ℝ) : 𝕜) := by
      simp [g, hθ_mul]
    rw [hsum, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  calc ∑ i ∈ s, ‖Λ.comp (single (𝕜 := 𝕜) i)‖
      ≤ ∑ i ∈ s, (‖Λ (single (𝕜 := 𝕜) i (v i))‖ + δ) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [hv_val i]
    _ = ‖Λ g‖ + (s.card : ℝ) * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hΛg]
    _ ≤ ‖Λ‖ * ‖g‖ + (s.card : ℝ) * δ := by gcongr; exact Λ.le_opNorm g
    _ ≤ ‖Λ‖ * 1 + (s.card : ℝ) * δ := by gcongr
    _ ≤ ‖Λ‖ + ε := by
        rw [mul_one]
        have hcard : (s.card : ℝ) * δ ≤ ε := by
          dsimp [δ]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith
        linarith

private theorem summable_norm_comp_single (Λ : StrongDual 𝕜 (C0DirectSum 𝕜 X)) :
    Summable fun i ↦ ‖Λ.comp (single (𝕜 := 𝕜) i)‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_norm_comp_single_le Λ)

private theorem dualPairing_summable (a : lp (fun i ↦ StrongDual 𝕜 (X i)) 1)
    (x : C0DirectSum 𝕜 X) : Summable fun i ↦ ‖a i (x i)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    ((lp.memℓp a).summable (by simp) |>.mul_right ‖x‖)
  have ha := (a i).le_opNorm (x i)
  have hz := norm_apply_le_norm x i
  simpa [Real.rpow_one] using ha.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg (a i)))

variable (𝕜 X) in
/-- **Isometric dual of a $c_0$-direct sum.** Over `𝕜 ∈ {ℝ, ℂ}`, the pairing
`(a, x) ↦ ∑' i, a i (x i)` identifies `lp (fun i ↦ StrongDual 𝕜 (X i)) 1` isometrically with
`StrongDual 𝕜 (C0DirectSum 𝕜 X)`. -/
def dualEquiv :
    lp (fun i ↦ StrongDual 𝕜 (X i)) 1 ≃ₗᵢ[𝕜] StrongDual 𝕜 (C0DirectSum 𝕜 X) := by
  classical
  let evalFun (a : lp (fun i ↦ StrongDual 𝕜 (X i)) 1) : StrongDual 𝕜 (C0DirectSum 𝕜 X) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' i, a i (x i)
        map_add' := fun x y ↦ by
          simp only [add_apply, map_add]
          exact (dualPairing_summable a x).of_norm.tsum_add (dualPairing_summable a y).of_norm
        map_smul' := fun c x ↦ by
          simp only [smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, tsum_mul_left] }
      ‖a‖ fun x ↦ by
        have hsum := dualPairing_summable a x
        have hsum_a : Summable fun i ↦ ‖a i‖ := by simpa using (lp.memℓp a).summable one_pos
        calc ‖∑' i, a i (x i)‖
            ≤ ∑' i, ‖a i (x i)‖ := norm_tsum_le_tsum_norm hsum
          _ ≤ ∑' i, ‖a i‖ * ‖x‖ := hsum.tsum_le_tsum (fun i ↦
              ((a i).le_opNorm (x i)).trans
                (mul_le_mul_of_nonneg_left (norm_apply_le_norm x i) (norm_nonneg _)))
              (hsum_a.mul_right ‖x‖)
          _ = (∑' i, ‖a i‖) * ‖x‖ := tsum_mul_right
          _ = ‖a‖ * ‖x‖ := by
              congr 1
              simpa [Real.rpow_one] using (lp.norm_eq_tsum_rpow (p := 1) one_pos a).symm
  have heval_single (a : lp (fun i ↦ StrongDual 𝕜 (X i)) 1) (i : ι) (v : X i) :
      evalFun a (single (𝕜 := 𝕜) i v) = a i v := by
    change (∑' j, a j ((single (𝕜 := 𝕜) i v) j)) = a i v
    have hterm : (fun j ↦ a j ((single (𝕜 := 𝕜) i v) j)) =
        fun j ↦ if j = i then a i v else 0 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hterm, tsum_ite_eq]
  let P : lp (fun i ↦ StrongDual 𝕜 (X i)) 1 →ₗᵢ[𝕜] StrongDual 𝕜 (C0DirectSum 𝕜 X) :=
    { toFun := evalFun
      map_add' := fun a b ↦ by
        ext x
        change (∑' i, (a i + b i) (x i)) = (∑' i, a i (x i)) + ∑' i, b i (x i)
        simp_rw [_root_.add_apply]
        exact (dualPairing_summable a x).of_norm.tsum_add (dualPairing_summable b x).of_norm
      map_smul' := fun c a ↦ by
        ext x
        change (∑' i, (c • a i) (x i)) = c • ∑' i, a i (x i)
        simp_rw [_root_.smul_apply, smul_eq_mul]
        exact tsum_mul_left
      norm_map' := fun a ↦ by
        change ‖evalFun a‖ = ‖a‖
        refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _) ?_
        refine lp.norm_le_of_forall_sum_le one_pos (norm_nonneg _) fun s ↦ ?_
        have hcomp (i : ι) : (evalFun a).comp (single (𝕜 := 𝕜) i) = a i := by
          ext v
          exact heval_single a i v
        simpa [hcomp, ENNReal.toReal_one, Real.rpow_one] using
          sum_norm_comp_single_le (evalFun a) s }
  refine LinearIsometryEquiv.ofSurjective P fun Λ ↦ ?_
  let a : lp (fun i ↦ StrongDual 𝕜 (X i)) 1 :=
    ⟨fun i ↦ Λ.comp (single (𝕜 := 𝕜) i),
      memℓp_gen (by simpa using summable_norm_comp_single Λ)⟩
  refine ⟨a, continuousLinearMap_ext fun i v ↦ ?_⟩
  change evalFun a (single (𝕜 := 𝕜) i v) = Λ (single (𝕜 := 𝕜) i v)
  rw [heval_single]
  rfl

/-- Evaluation of `dualEquiv 𝕜 X a` at `x : C0DirectSum 𝕜 X` as the `tsum` `∑' i, a i (x i)`. -/
@[simp, grind =]
theorem dualEquiv_apply
    (a : lp (fun i ↦ StrongDual 𝕜 (X i)) 1) (x : C0DirectSum 𝕜 X) :
    dualEquiv 𝕜 X a x = ∑' i, a i (x i) :=
  (rfl)

/-- Coordinate formula for `(dualEquiv 𝕜 X).symm Λ i` via composition with `single i`. -/
@[simp, grind =]
theorem dualEquiv_symm_apply
    (Λ : StrongDual 𝕜 (C0DirectSum 𝕜 X)) (i : ι) :
    (dualEquiv 𝕜 X).symm Λ i = Λ.comp (single (𝕜 := 𝕜) i) := by
  classical
  ext v
  have h := congrArg (fun g : StrongDual 𝕜 (C0DirectSum 𝕜 X) ↦ g (single (𝕜 := 𝕜) i v))
    ((dualEquiv 𝕜 X).apply_symm_apply Λ)
  rw [dualEquiv_apply] at h
  have hterm : (fun j ↦ ((dualEquiv 𝕜 X).symm Λ j) ((single (𝕜 := 𝕜) i v) j)) =
      fun j ↦ if j = i then ((dualEquiv 𝕜 X).symm Λ i) v else 0 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hterm, tsum_ite_eq] at h
  exact h

end Dual

end C0DirectSum

/-! ### Section 2: The model spaces `c0SumLp 𝕜 p`, `c0SumL1 𝕜`, and `c0SumL2 𝕜` -/

namespace NormedSpace

open C0DirectSum

section LpBlocks

/-- The $c_0$-direct sum `(⨁_{n : ℕ} ℓ_p^{n+1}(𝕜))_{c_0}` of finite-dimensional `ℓ_p` spaces. -/
abbrev c0SumLp (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  C0DirectSum 𝕜 (fun n : ℕ ↦ PiLp p (fun _ : Fin (n + 1) ↦ 𝕜))

/-- The $c_0$-direct sum `(⨁_{n : ℕ} ℓ_1^{n+1}(𝕜))_{c_0}`. -/
abbrev c0SumL1 (𝕜 : Type*) [NontriviallyNormedField 𝕜] :=
  c0SumLp 𝕜 1

/-- The $c_0$-direct sum `(⨁_{n : ℕ} ℓ_2^{n+1}(𝕜))_{c_0}`. -/
abbrev c0SumL2 (𝕜 : Type*) [NontriviallyNormedField 𝕜] :=
  c0SumLp 𝕜 2

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- For every `1 ≤ p` and `n : ℕ`, `PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)` embeds as a `1`-complemented
subspace of `c0SumLp 𝕜 p`. -/
theorem isComplementedSubspaceIso_piLp_c0SumLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    ContinuousLinearMap.IsComplementedSubspaceIso 𝕜
      (PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)) (c0SumLp 𝕜 p) :=
  ⟨C0DirectSum.single (𝕜 := 𝕜) (X := fun m : ℕ ↦ PiLp p (fun _ : Fin (m + 1) ↦ 𝕜)) n,
   C0DirectSum.proj 𝕜 (fun m : ℕ ↦ PiLp p (fun _ : Fin (m + 1) ↦ 𝕜)) n,
   C0DirectSum.proj_comp_single_same (𝕜 := 𝕜)
     (X := fun m : ℕ ↦ PiLp p (fun _ : Fin (m + 1) ↦ 𝕜)) n⟩

/-- For every `1 ≤ p`, `C₀(ℕ, 𝕜)` embeds as a `1`-complemented subspace of `c0SumLp 𝕜 p`
via the `0`-th coordinate of each block. -/
theorem isComplementedSubspaceIso_zeroAtInfty_c0SumLp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 C₀(ℕ, 𝕜) (c0SumLp 𝕜 p) := by
  let j0 (n : ℕ) : 𝕜 →L[𝕜] PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) :=
    LinearMap.mkContinuous
      { toFun := fun c ↦ WithLp.toLp p (fun i : Fin (n + 1) ↦ if i = 0 then c else 0)
        map_add' := fun a b ↦ by ext i; by_cases hi : i = 0 <;> simp [hi]
        map_smul' := fun c a ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] }
      1 fun c ↦ by
        rw [one_mul]
        rcases p.dichotomy with rfl | hp
        · change ‖WithLp.toLp ∞ (fun i : Fin (n + 1) ↦ if i = 0 then c else 0)‖ ≤ ‖c‖
          rw [PiLp.norm_eq_ciSup]
          refine ciSup_le fun i ↦ ?_
          by_cases hi : i = 0 <;> simp [hi]
        · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
          change ‖WithLp.toLp p (fun i : Fin (n + 1) ↦ if i = 0 then c else 0)‖ ≤ ‖c‖
          rw [PiLp.norm_eq_sum hp0]
          have hsum : ∑ i : Fin (n + 1), ‖(if i = 0 then c else 0 : 𝕜)‖ ^ p.toReal =
              ‖c‖ ^ p.toReal := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hi
              simp [hi, Real.zero_rpow hp0.ne']
            · intro h0
              exact (h0 (Finset.mem_univ 0)).elim
          simp only [hsum]
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  let r0 (n : ℕ) : PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) →L[𝕜] 𝕜 :=
    PiLp.proj p (fun _ : Fin (n + 1) ↦ 𝕜) 0
  have hj_le (n : ℕ) : ‖j0 n‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let J : C₀(ℕ, 𝕜) →L[𝕜] c0SumLp 𝕜 p :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ C0DirectSum.mk (fun n ↦ j0 n (f n)) <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ ((j0 n).le_opNorm (f n)).trans
              (mul_le_mul_of_nonneg_right (hj_le n) (norm_nonneg _)))
            (by simpa only [one_mul, norm_zero] using f.tendsto_cofinite.norm)
        map_add' := fun f g ↦ by
          ext n i
          change WithLp.ofLp (j0 n ((f + g) n)) i = WithLp.ofLp (j0 n (f n) + j0 n (g n)) i
          simp [(j0 n).map_add]
        map_smul' := fun c f ↦ by
          ext n i
          change WithLp.ofLp (j0 n (c • f n)) i = WithLp.ofLp (c • j0 n (f n)) i
          rw [(j0 n).map_smul] }
      1 fun f ↦ (C0DirectSum.norm_le_iff (by positivity)).2 fun n ↦ by
        calc ‖j0 n (f n)‖ ≤ ‖j0 n‖ * ‖f n‖ := (j0 n).le_opNorm _
          _ ≤ 1 * ‖f n‖ := by gcongr; exact hj_le n
          _ ≤ 1 * ‖f‖ := by gcongr; exact ZeroAtInftyContinuousMap.norm_coe_le_norm f n
  let R : c0SumLp 𝕜 p →L[𝕜] C₀(ℕ, 𝕜) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ r0 n (x n)) <|
          NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ by
            have hx := (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_norm_cofinite) ε hε
            refine hx.mono fun n hn ↦ ?_
            have hr_le : ‖r0 n (x n)‖ ≤ ‖x n‖ := PiLp.norm_apply_le (x n) 0
            exact hr_le.trans_lt (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hn)
        map_add' := fun x y ↦ by
          ext n
          simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_add]
        map_smul' := fun c x ↦ by
          ext n
          simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_smul] }
      1 fun x ↦ (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun n ↦ by
        rw [one_mul]
        change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (fun m ↦ r0 m (x m)) _ n‖ ≤ ‖x‖
        rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
        exact (PiLp.norm_apply_le (x n) 0).trans (C0DirectSum.norm_apply_le_norm x n)
  refine ⟨J, R, ?_⟩
  ext f n
  simp [R, J, r0, j0]

/-- **Pełczyński $c_0$-stabilization of `c0SumLp 𝕜 p`**:
`c0SumLp 𝕜 p ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ c0SumLp 𝕜 p)` for every `1 ≤ p`.
Each block `PiLp p (Fin (n + 1) → 𝕜)` embeds `1`-complementably into `PiLp p (Fin (m + 1) → 𝕜)`
for every `m ≥ n`, and `Nat.pairEquiv` repeats blocks infinitely often, so Pełczyński's
decomposition yields the stabilization isomorphism. -/
theorem nonempty_c0SumLp_stabilize {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Nonempty (c0SumLp 𝕜 p ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ c0SumLp 𝕜 p)) := by
  let Z := C0DirectSum 𝕜 (fun _ : ℕ ↦ c0SumLp 𝕜 p)
  have hStabZ : Nonempty (Z ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ Z)) :=
    ⟨(natStabilizeEquiv (𝕜 := 𝕜) (c0SumLp 𝕜 p)).symm.toContinuousLinearEquiv⟩
  let eZ : Z ≃ₗᵢ[𝕜]
      C0DirectSum 𝕜 (fun n : ℕ ↦ PiLp p (fun _ : Fin ((Nat.pairEquiv.symm n).2 + 1) ↦ 𝕜)) :=
    natProdStabilizeEquiv (𝕜 := 𝕜) (fun m : ℕ ↦ PiLp p (fun _ : Fin (m + 1) ↦ 𝕜))
  have h_le (n : ℕ) : (Nat.pairEquiv.symm n).2 + 1 ≤ n + 1 := by
    have h1 := Nat.right_le_pair (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2
    have h2 : Nat.pair (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2 = n :=
      Nat.pairEquiv.apply_symm_apply n
    omega
  let embedBlock (n : ℕ) :
      PiLp p (fun _ : Fin ((Nat.pairEquiv.symm n).2 + 1) ↦ 𝕜) →L[𝕜]
        PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) :=
    let m : ℕ := (Nat.pairEquiv.symm n).2 + 1
    let hm : m ≤ n + 1 := h_le n
    LinearMap.mkContinuous
      { toFun := fun v ↦ WithLp.toLp p fun i : Fin (n + 1) ↦
          if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0
        map_add' := fun u v ↦ by
          ext i
          change (if h : (i : ℕ) < m then WithLp.ofLp u ⟨i, h⟩ + WithLp.ofLp v ⟨i, h⟩ else 0) =
            (if h : (i : ℕ) < m then WithLp.ofLp u ⟨i, h⟩ else 0) +
              (if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0)
          split_ifs <;> simp
        map_smul' := fun c v ↦ by
          ext i
          change (if h : (i : ℕ) < m then c * WithLp.ofLp v ⟨i, h⟩ else 0) =
            c * (if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0)
          split_ifs <;> simp }
      1 fun v ↦ by
        rw [one_mul]
        rcases p.dichotomy with rfl | hp
        · change ‖WithLp.toLp ∞ (fun i : Fin (n + 1) ↦
              if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0)‖ ≤ ‖v‖
          rw [PiLp.norm_eq_ciSup]
          refine ciSup_le fun i ↦ ?_
          change ‖if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0‖ ≤ ‖v‖
          split_ifs with h
          · exact PiLp.norm_apply_le v ⟨i, h⟩
          · simp [norm_nonneg]
        · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
          change ‖WithLp.toLp p (fun i : Fin (n + 1) ↦
              if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0)‖ ≤ ‖v‖
          rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            ?_ (one_div_nonneg.2 hp0.le)
          let f : ℕ → ℝ := fun k ↦ if h : k < m then ‖WithLp.ofLp v ⟨k, h⟩‖ ^ p.toReal else 0
          have h1 : (∑ i : Fin (n + 1), ‖(WithLp.toLp p fun i : Fin (n + 1) ↦
                if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0).ofLp i‖ ^ p.toReal) =
              ∑ i : Fin (n + 1), f i := Finset.sum_congr rfl fun i _ ↦ by
            change ‖if h : (i : ℕ) < m then WithLp.ofLp v ⟨i, h⟩ else 0‖ ^ p.toReal = f i
            by_cases h : (i : ℕ) < m
            · simp [f, h]
            · simp [f, h, Real.zero_rpow hp0.ne']
          have h2 : (∑ i : Fin (n + 1), f i) = ∑ k ∈ Finset.range (n + 1), f k := by
            rw [Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [Finset.mem_range.1 hk]
          have h3 : (∑ k ∈ Finset.range (n + 1), f k) = ∑ k ∈ Finset.range m, f k := by
            refine (Finset.sum_subset (Finset.range_mono hm) fun k _ hnot ↦ ?_).symm
            have hnot' : ¬ k < m := by simpa [Finset.mem_range] using hnot
            simp [f, hnot']
          have h4 : (∑ k ∈ Finset.range m, f k) =
              ∑ i : Fin m, ‖WithLp.ofLp v i‖ ^ p.toReal := by
            symm
            exact Finset.sum_fin_eq_sum_range (fun i : Fin m ↦ ‖WithLp.ofLp v i‖ ^ p.toReal)
          exact (h1.trans (h2.trans (h3.trans h4))).le
  let projBlock (n : ℕ) :
      PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) →L[𝕜]
        PiLp p (fun _ : Fin ((Nat.pairEquiv.symm n).2 + 1) ↦ 𝕜) :=
    let m : ℕ := (Nat.pairEquiv.symm n).2 + 1
    let hm : m ≤ n + 1 := h_le n
    LinearMap.mkContinuous
      { toFun := fun w ↦ WithLp.toLp p fun i : Fin m ↦
          WithLp.ofLp w ⟨i, lt_of_lt_of_le i.isLt hm⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun w ↦ by
        rw [one_mul]
        rcases p.dichotomy with rfl | hp
        · change ‖WithLp.toLp ∞ (fun i : Fin m ↦
              WithLp.ofLp w ⟨i, lt_of_lt_of_le i.isLt hm⟩)‖ ≤ ‖w‖
          rw [PiLp.norm_eq_ciSup]
          exact ciSup_le fun i ↦ PiLp.norm_apply_le w ⟨i, lt_of_lt_of_le i.isLt hm⟩
        · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
          change ‖WithLp.toLp p (fun i : Fin m ↦
              WithLp.ofLp w ⟨i, lt_of_lt_of_le i.isLt hm⟩)‖ ≤ ‖w‖
          rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            ?_ (one_div_nonneg.2 hp0.le)
          let g : Fin m → Fin (n + 1) := fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hm⟩
          have hg_inj : Function.Injective g := fun i j h ↦ Fin.ext (Fin.mk.inj h)
          have h1 : (∑ i : Fin m, ‖(WithLp.toLp p fun i : Fin m ↦
                WithLp.ofLp w (g i)).ofLp i‖ ^ p.toReal) =
              ∑ i : Fin m, ‖WithLp.ofLp w (g i)‖ ^ p.toReal := rfl
          have h2 : (∑ i : Fin m, ‖WithLp.ofLp w (g i)‖ ^ p.toReal) =
              ∑ i ∈ Finset.univ.image g, ‖WithLp.ofLp w i‖ ^ p.toReal := by
            symm
            exact Finset.sum_image fun i _ j _ h ↦ hg_inj h
          have h3 : (∑ i ∈ Finset.univ.image g, ‖WithLp.ofLp w i‖ ^ p.toReal) ≤
              ∑ i : Fin (n + 1), ‖WithLp.ofLp w i‖ ^ p.toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ Real.rpow_nonneg (norm_nonneg _) _
          exact h1.trans_le (h2.trans_le h3)
  have hembed_norm (n : ℕ) : ‖embedBlock n‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hproj_norm (n : ℕ) : ‖projBlock n‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let Jmid :
      C0DirectSum 𝕜 (fun n : ℕ ↦ PiLp p (fun _ : Fin ((Nat.pairEquiv.symm n).2 + 1) ↦ 𝕜)) →L[𝕜]
        c0SumLp 𝕜 p :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ C0DirectSum.mk (fun n ↦ embedBlock n (x n)) <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ ((embedBlock n).le_opNorm (x n)).trans
              (mul_le_mul_of_nonneg_right (hembed_norm n) (norm_nonneg _)))
            (by simpa only [one_mul] using x.tendsto_norm_cofinite)
        map_add' := fun x y ↦ by
          ext n i
          change WithLp.ofLp (embedBlock n (x n + y n)) i =
            WithLp.ofLp (embedBlock n (x n) + embedBlock n (y n)) i
          rw [(embedBlock n).map_add]
        map_smul' := fun c x ↦ by
          ext n i
          change WithLp.ofLp (embedBlock n (c • x n)) i =
            WithLp.ofLp (c • embedBlock n (x n)) i
          rw [(embedBlock n).map_smul] }
      1 fun x ↦ (C0DirectSum.norm_le_iff (by positivity)).2 fun n ↦ by
        rw [one_mul]
        have hmul : ‖embedBlock n‖ * ‖x n‖ ≤ 1 * ‖x‖ :=
          mul_le_mul (hembed_norm n) (C0DirectSum.norm_apply_le_norm x n)
            (norm_nonneg _) zero_le_one
        exact ((embedBlock n).le_opNorm (x n)).trans (by simpa [one_mul] using hmul)
  let Rmid :
      c0SumLp 𝕜 p →L[𝕜]
        C0DirectSum 𝕜 (fun n : ℕ ↦ PiLp p (fun _ : Fin ((Nat.pairEquiv.symm n).2 + 1) ↦ 𝕜)) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ C0DirectSum.mk (fun n ↦ projBlock n (y n)) <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ ((projBlock n).le_opNorm (y n)).trans
              (mul_le_mul_of_nonneg_right (hproj_norm n) (norm_nonneg _)))
            (by simpa only [one_mul] using y.tendsto_norm_cofinite)
        map_add' := fun x y ↦ by
          ext n i
          change WithLp.ofLp (projBlock n (x n + y n)) i =
            WithLp.ofLp (projBlock n (x n) + projBlock n (y n)) i
          rw [(projBlock n).map_add]
        map_smul' := fun c x ↦ by
          ext n i
          change WithLp.ofLp (projBlock n (c • x n)) i =
            WithLp.ofLp (c • projBlock n (x n)) i
          rw [(projBlock n).map_smul] }
      1 fun y ↦ (C0DirectSum.norm_le_iff (by positivity)).2 fun n ↦ by
        rw [one_mul]
        have hmul : ‖projBlock n‖ * ‖y n‖ ≤ 1 * ‖y‖ :=
          mul_le_mul (hproj_norm n) (C0DirectSum.norm_apply_le_norm y n)
            (norm_nonneg _) zero_le_one
        exact ((projBlock n).le_opNorm (y n)).trans (by simpa [one_mul] using hmul)
  have hmid : Rmid.comp Jmid = ContinuousLinearMap.id 𝕜 _ := by
    ext x n i
    have hi : (i : ℕ) < (Nat.pairEquiv.symm n).2 + 1 := i.isLt
    change (if h : (i : ℕ) < (Nat.pairEquiv.symm n).2 + 1 then
      WithLp.ofLp (x n) ⟨i, h⟩ else 0) = WithLp.ofLp (x n) i
    exact dite_eq_left hi
  have hZc : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 Z (c0SumLp 𝕜 p) :=
    (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv
      eZ.toContinuousLinearEquiv).trans ⟨Jmid, Rmid, hmid⟩
  have hcZ : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (c0SumLp 𝕜 p) Z :=
    ⟨C0DirectSum.single (𝕜 := 𝕜) (X := fun _ : ℕ ↦ c0SumLp 𝕜 p) 0,
     C0DirectSum.proj 𝕜 (fun _ : ℕ ↦ c0SumLp 𝕜 p) 0,
     C0DirectSum.proj_comp_single_same (𝕜 := 𝕜) (X := fun _ : ℕ ↦ c0SumLp 𝕜 p) 0⟩
  exact nonempty_continuousLinearEquiv_of_c0_pelczynski hcZ hZc hStabZ

end LpBlocks

end NormedSpace

end
