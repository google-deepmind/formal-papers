module

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction

/-!
# General-Parameter LLL Shortest-Vector Approximation

General-parameter Lovász approximation base `α(δ) = 4 / (4δ - 1)` for `δ ∈ (1/4, 1]`,
Gram–Schmidt norm decay and shortest-vector approximation bounds for Lovász-reduced lattice bases
with arbitrary parameter `δ ∈ (1/4, 1]`, unconditional existence of integer-matrix LLL-reduced
bases achieving the `α(δ)^((d-1)/2)` shortest-vector bound for any `δ ∈ (1/4, 1)`, and boundary
sharpness witnesses at `δ = 3/4` and `δ = 1/4`.

## Main declarations

- **Approximation base**: `ZLattice.lovaszApproxBase`, `ZLattice.lovaszApproxBase_def`,
  `ZLattice.lovaszApproxBase_three_fourths`, `ZLattice.lovaszApproxBase_pos`,
  `ZLattice.one_lt_lovaszApproxBase`, `ZLattice.one_le_lovaszApproxBase`.
- **General-`δ` GSO decay and SVP bounds**:
  `ZLattice.IsLovaszReduced.gsoVec_norm_sq_le_mul_succ`,
  `ZLattice.IsLovaszReduced.gsoVec_norm_sq_le_pow`,
  `ZLattice.IsLovaszReduced.first_norm_sq_le`,
  `ZLattice.IsLovaszReduced.first_norm_le`,
  `ZLattice.IsLovaszReduced.shortest_basis_norm_le`.
- **Unconditional integer-matrix LLL existence and SVP bound**:
  `Matrix.exists_gl_isLovaszReduced_first_norm_le`.
- **Boundary sharpness at `δ = 1/4`**:
  `Matrix.boundaryQuarterMatrix`, `Matrix.boundaryQuarterMatrix_def`,
  `Matrix.boundaryQuarterMatrix_apply`,
  `Matrix.linearIndependent_colVec_boundaryQuarterMatrix`,
  `Matrix.isLovaszReduced_quarter_boundaryQuarterMatrix`,
  `Matrix.norm_colVec_zero_boundaryQuarterMatrix`,
  `Matrix.norm_two_mul_colVec_one_sub_zero_boundaryQuarterMatrix`,
  `Matrix.not_exists_approx_bound_at_quarter`.

## References

* Simon Kristensen, Oskar Mathiasen, *BBP-type formulas -- an elementary approach*,
  arXiv:2208.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ## General-Parameter Lovász Approximation Base and SVP Bounds -/

namespace ZLattice

/-- The Lovász approximation base `α(δ) = 4 / (4δ - 1)` governing the Gram–Schmidt norm decay of
a Lovász-reduced lattice basis with parameter `δ > 1/4`. -/
noncomputable def lovaszApproxBase (δ : ℝ) : ℝ := 4 / (4 * δ - 1)

/-- Definitional equality unfolding `ZLattice.lovaszApproxBase`. -/
theorem lovaszApproxBase_def (δ : ℝ) : lovaszApproxBase δ = 4 / (4 * δ - 1) := rfl

/-- At the classical parameter `δ = 3/4`, the Lovász approximation base equals `2`. -/
theorem lovaszApproxBase_three_fourths : lovaszApproxBase (3 / 4) = 2 := by
  rw [lovaszApproxBase_def]; norm_num

/-- For `δ > 1/4`, the Lovász approximation base `4 / (4δ - 1)` is strictly positive. -/
theorem lovaszApproxBase_pos {δ : ℝ} (hδ : 1 / 4 < δ) : 0 < lovaszApproxBase δ := by
  rw [lovaszApproxBase_def]
  exact div_pos (by norm_num) (by linarith)

/-- For `1/4 < δ < 1`, the Lovász approximation base satisfies `1 < 4 / (4δ - 1)`. -/
theorem one_lt_lovaszApproxBase {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    1 < lovaszApproxBase δ := by
  rw [lovaszApproxBase_def, one_lt_div (by linarith)]
  linarith

/-- For `1/4 < δ ≤ 1`, the Lovász approximation base satisfies `1 ≤ 4 / (4δ - 1)`. -/
theorem one_le_lovaszApproxBase {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ lovaszApproxBase δ := by
  rw [lovaszApproxBase_def, one_le_div (by linarith)]
  linarith

section GeneralDelta
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} {δ : ℝ} {b : Fin d → E}

/-- Adjacent Gram–Schmidt norm-squared decay for a Lovász-reduced family with parameter `δ > 1/4`:
`‖bᵢ*‖² ≤ (4 / (4δ - 1)) ‖b_{i+1}*‖²`. -/
theorem IsLovaszReduced.gsoVec_norm_sq_le_mul_succ
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) (i : Fin d) (hi : i.val + 1 < d) :
    ‖gsoVec b i‖ ^ 2 ≤ lovaszApproxBase δ * ‖gsoVec b ⟨i.val + 1, hi⟩‖ ^ 2 := by
  obtain ⟨hsize, hlov⟩ := (isLovaszReduced_iff δ b).mp hred
  have hmu : |gsoMu b ⟨i.val + 1, hi⟩ i| ≤ 1 / 2 :=
    (isSizeReduced_iff b).mp hsize ⟨i.val + 1, hi⟩ i (Nat.lt_succ_self i.val)
  have hmu_sq : gsoMu b ⟨i.val + 1, hi⟩ i ^ 2 ≤ 1 / 4 := by
    simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hmu 2).trans (by norm_num)
  have hstep : (δ - 1 / 4) * ‖gsoVec b i‖ ^ 2 ≤ ‖gsoVec b ⟨i.val + 1, hi⟩‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖gsoVec b i‖)).trans (hlov i hi)
  have hpos : 0 < 4 * δ - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (lovaszApproxBase_pos hδ).le
  have hcancel : lovaszApproxBase δ * (δ - 1 / 4) = 1 := by
    rw [lovaszApproxBase_def]
    field_simp [hpos.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Iterated Gram–Schmidt norm-squared decay for a Lovász-reduced family with parameter `δ > 1/4`:
for all `i ≤ j`, `‖bᵢ*‖² ≤ (4 / (4δ - 1))^(j - i) ‖bⱼ*‖²`. -/
theorem IsLovaszReduced.gsoVec_norm_sq_le_pow
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) {i j : Fin d} (hij : i ≤ j) :
    ‖gsoVec b i‖ ^ 2 ≤ lovaszApproxBase δ ^ (j.val - i.val) * ‖gsoVec b j‖ ^ 2 := by
  have haux : ∀ (m : ℕ) (hm : i.val + m < d),
      ‖gsoVec b i‖ ^ 2 ≤ lovaszApproxBase δ ^ m * ‖gsoVec b ⟨i.val + m, hm⟩‖ ^ 2 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : i.val + m < d := Nat.lt_of_succ_lt hm
      have hsucc := hred.gsoVec_norm_sq_le_mul_succ hδ ⟨i.val + m, hm'⟩ hm
      calc ‖gsoVec b i‖ ^ 2
          ≤ lovaszApproxBase δ ^ m * ‖gsoVec b ⟨i.val + m, hm'⟩‖ ^ 2 := ih hm'
        _ ≤ lovaszApproxBase δ ^ m *
              (lovaszApproxBase δ * ‖gsoVec b ⟨i.val + m + 1, hm⟩‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsucc (pow_nonneg (lovaszApproxBase_pos hδ).le m)
        _ = lovaszApproxBase δ ^ (m + 1) * ‖gsoVec b ⟨i.val + m + 1, hm⟩‖ ^ 2 := by ring
  have hm : i.val + (j.val - i.val) < d := by omega
  have hfin : (⟨i.val + (j.val - i.val), hm⟩ : Fin d) = j := Fin.ext (Nat.add_sub_of_le hij)
  simpa only [hfin] using haux (j.val - i.val) hm

private lemma exists_gsoVec_norm_le_int_sum
    (hb : LinearIndependent ℝ b) {z : Fin d → ℤ} (hz : z ≠ 0) :
    ∃ k : Fin d, ‖gsoVec b k‖ ≤ ‖∑ j : Fin d, (z j : ℝ) • b j‖ := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter fun j ↦ z j ≠ 0
  have hs : s.Nonempty := by
    by_contra hne
    apply hz; ext j; by_contra hzj
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩⟩
  let k : Fin d := s.max' hs
  refine ⟨k, ?_⟩
  have hzk : z k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  set x : E := ∑ j : Fin d, (z j : ℝ) • b j
  have hinner_self : inner ℝ (b k) (gsoVec b k) = ‖gsoVec b k‖ ^ 2 := by
    have h := gsoMu_self hb k
    rw [gsoMu_def, div_eq_one_iff_eq (gsoVec_norm_sq_pos hb k).ne'] at h
    exact h
  have hinner_lt : ∀ j : Fin d, j < k → inner ℝ (b j) (gsoVec b k) = 0 := fun j hlt ↦ by
    have h := gsoMu_eq_zero_of_lt b hlt
    rw [gsoMu_def, div_eq_zero_iff] at h
    exact h.resolve_right (gsoVec_norm_sq_pos hb k).ne'
  have hinner : inner ℝ x (gsoVec b k) = (z k : ℝ) * ‖gsoVec b k‖ ^ 2 := by
    simp only [x, sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_eq_single k]
    · rw [hinner_self]
    · intro j _ hjk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [hinner_lt j hlt, mul_zero]
      · have hzj : z j = 0 := by
          by_contra hne
          exact not_lt_of_ge
            (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hgt
        rw [hzj, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hnorm_pos : 0 < ‖gsoVec b k‖ := norm_pos_iff.mpr (gsoVec_ne_zero hb k)
  exact le_of_mul_le_mul_right (by
    calc ‖gsoVec b k‖ * ‖gsoVec b k‖ = 1 * ‖gsoVec b k‖ ^ 2 := by ring
      _ ≤ |(z k : ℝ)| * ‖gsoVec b k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Int.one_le_abs hzk) (sq_nonneg _)
      _ = |inner ℝ x (gsoVec b k)| := by
          rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖gsoVec b k‖)]
      _ ≤ ‖x‖ * ‖gsoVec b k‖ := abs_real_inner_le_norm x (gsoVec b k)) hnorm_pos

/-- General-parameter squared shortest-vector approximation bound: for a linearly independent
Lovász-reduced family `b : Fin d → E` (`d > 0`, `1/4 < δ ≤ 1`), the squared norm of `b₀` is at most
`(4 / (4δ - 1))^(d - 1)` times the squared norm of every nonzero integer combination of `b`. -/
theorem IsLovaszReduced.first_norm_sq_le
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hb : LinearIndependent ℝ b) (hd : 0 < d) {z : Fin d → ℤ} (hz : z ≠ 0) :
    ‖b ⟨0, hd⟩‖ ^ 2 ≤ lovaszApproxBase δ ^ (d - 1) * ‖∑ j : Fin d, (z j : ℝ) • b j‖ ^ 2 := by
  obtain ⟨k, hnorm_le⟩ := exists_gsoVec_norm_le_int_sum hb hz
  have hdecay := hred.gsoVec_norm_sq_le_pow hδ (show (⟨0, hd⟩ : Fin d) ≤ k from Nat.zero_le k.val)
  have hα1 : 1 ≤ lovaszApproxBase δ := one_le_lovaszApproxBase hδ hδ1
  have hα0 : 0 ≤ lovaszApproxBase δ := (lovaszApproxBase_pos hδ).le
  rw [← gsoVec_zero (b := b) hd]
  calc ‖gsoVec b ⟨0, hd⟩‖ ^ 2
      ≤ lovaszApproxBase δ ^ (k.val - 0) * ‖gsoVec b k‖ ^ 2 := hdecay
    _ ≤ lovaszApproxBase δ ^ (d - 1) * ‖∑ j : Fin d, (z j : ℝ) • b j‖ ^ 2 := by
        rw [Nat.sub_zero]
        exact mul_le_mul (pow_le_pow_right₀ hα1 (Nat.le_sub_one_of_lt k.isLt))
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) (sq_nonneg _) (pow_nonneg hα0 _)

/-- General-parameter shortest-vector approximation bound: for a linearly independent
Lovász-reduced family `b : Fin d → E` (`d > 0`, `1/4 < δ ≤ 1`), the norm of `b₀` is at most
`(4 / (4δ - 1))^((d - 1)/2)` times the norm of every nonzero integer combination of `b`. -/
theorem IsLovaszReduced.first_norm_le
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hb : LinearIndependent ℝ b) (hd : 0 < d) {z : Fin d → ℤ} (hz : z ≠ 0) :
    ‖b ⟨0, hd⟩‖ ≤
      lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * ‖∑ j : Fin d, (z j : ℝ) • b j‖ := by
  have hsq := hred.first_norm_sq_le hδ hδ1 hb hd hz
  have hα : 0 ≤ lovaszApproxBase δ := (lovaszApproxBase_pos hδ).le
  have hrhs_nonneg :
      0 ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * ‖∑ j : Fin d, (z j : ℝ) • b j‖ :=
    mul_nonneg (Real.rpow_nonneg hα _) (norm_nonneg _)
  have hsq' :
      ‖b ⟨0, hd⟩‖ ^ 2 ≤
        (lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * ‖∑ j : Fin d, (z j : ℝ) • b j‖) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2)) 2,
      ← Real.rpow_mul hα]
    have hexp : (((d - 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq'

/-- For any shortest vector `b i₀` in a linearly independent Lovász-reduced family `b : Fin d → E`
(`1/4 < δ ≤ 1`), `‖b i₀‖` is at most `(4 / (4δ - 1))^((d - 1)/2)` times the norm of every nonzero
integer combination of `b`. -/
theorem IsLovaszReduced.shortest_basis_norm_le
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hb : LinearIndependent ℝ b) {i₀ : Fin d} (hi₀ : ∀ j : Fin d, ‖b i₀‖ ≤ ‖b j‖)
    {z : Fin d → ℤ} (hz : z ≠ 0) :
    ‖b i₀‖ ≤
      lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * ‖∑ j : Fin d, (z j : ℝ) • b j‖ :=
  (hi₀ ⟨0, Fin.pos i₀⟩).trans (hred.first_norm_le hδ hδ1 hb (Fin.pos i₀) hz)

end GeneralDelta
end ZLattice

/-! ## Unconditional Integer-Matrix General-`δ` LLL Existence and Boundary Sharpness -/

namespace Matrix
open ZLattice

/-- **Unconditional Integer-Matrix General-`δ` LLL Existence and SVP Bound**: every integer matrix
`B : Matrix (Fin n) (Fin d) ℤ` with `d > 0` linearly independent columns admits a unimodular
transformation `U ∈ GL_d(ℤ)` such that the columns of `B U` are Lovász-reduced with parameter
`δ ∈ (1/4, 1)` and the first reduced basis vector approximates every nonzero lattice vector within
`(4 / (4δ - 1))^((d - 1)/2)`. -/
theorem exists_gl_isLovaszReduced_first_norm_le {n d : ℕ}
    (B : Matrix (Fin n) (Fin d) ℤ) (hB : LinearIndependent ℝ B.colVec) (hd : 0 < d)
    {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    ∃ U : GL (Fin d) ℤ,
      IsLovaszReduced δ (B * (U : Matrix (Fin d) (Fin d) ℤ)).colVec ∧
      ∀ z : Fin d → ℤ, z ≠ 0 →
        ‖(B * (U : Matrix (Fin d) (Fin d) ℤ)).colVec ⟨0, hd⟩‖ ≤
          lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) *
            ‖∑ j : Fin d, (z j : ℝ) • B.colVec j‖ := by
  obtain ⟨U, hred⟩ := exists_gl_isLovaszReduced B hB hδ1
  have hB' : LinearIndependent ℝ (B * (U : Matrix (Fin d) (Fin d) ℤ)).colVec :=
    linearIndependent_colVec_mul_gl hB U
  refine ⟨U, hred, fun z hz ↦ ?_⟩
  let w : Fin d → ℤ := ((U⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) *ᵥ z
  have hw : w ≠ 0 := by
    intro hw0
    apply hz
    have hmul : (U : Matrix (Fin d) (Fin d) ℤ) *ᵥ w = z := by
      simp [w, Matrix.mulVec_mulVec]
    rw [hw0, Matrix.mulVec_zero] at hmul
    exact hmul.symm
  have hsum :
      ∑ k : Fin d, (w k : ℝ) • (B * (U : Matrix (Fin d) (Fin d) ℤ)).colVec k =
        ∑ j : Fin d, (z j : ℝ) • B.colVec j := by
    have hBw : (B * (U : Matrix (Fin d) (Fin d) ℤ)) *ᵥ w = B *ᵥ z := by
      simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    ext i
    have hcongr := congrArg (fun v : Fin n → ℤ ↦ (v i : ℝ)) hBw
    simpa [Matrix.mulVec, dotProduct, colVec_apply, mul_comm, Finset.sum_apply] using hcongr
  rw [← hsum]
  exact hred.first_norm_le hδ hδ1.le hB' hd hw

/-! ### Boundary Sharpness at `δ = 1/4` -/

/-- The family of `2 × 2` integer matrices `B_C = [[2C, C], [0, 1]]` demonstrating that Lovász
reduction at the boundary parameter `δ = 1/4` yields no bounded shortest-vector approximation
ratio. -/
def boundaryQuarterMatrix (C : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 * (C : ℤ)
    else if i = 0 ∧ j = 1 then (C : ℤ)
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- Definitional equality unfolding `Matrix.boundaryQuarterMatrix`. -/
theorem boundaryQuarterMatrix_def (C : ℕ) :
    boundaryQuarterMatrix C = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2 * (C : ℤ)
      else if i = 0 ∧ j = 1 then (C : ℤ)
      else if i = 1 ∧ j = 1 then 1
      else 0 := rfl

@[simp, grind =]
theorem boundaryQuarterMatrix_apply (C : ℕ) (i j : Fin 2) :
    boundaryQuarterMatrix C i j =
      if i = 0 ∧ j = 0 then 2 * (C : ℤ)
      else if i = 0 ∧ j = 1 then (C : ℤ)
      else if i = 1 ∧ j = 1 then 1
      else 0 := rfl

/-- For every `C ≥ 1`, the columns of `B_C = [[2C, C], [0, 1]]` are linearly independent over `ℝ`.
-/
theorem linearIndependent_colVec_boundaryQuarterMatrix {C : ℕ} (hC : 1 ≤ C) :
    LinearIndependent ℝ (boundaryQuarterMatrix C).colVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    colVec_apply, boundaryQuarterMatrix_apply] at h0 h1
  norm_num at h0 h1
  have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
  have hc0 : c 0 = 0 := by nlinarith
  intro i; fin_cases i
  · exact hc0
  · exact h1

/-- For every `C ≥ 1`, `B_C = [[2C, C], [0, 1]]` is Lovász-reduced at the boundary parameter
`δ = 1/4` (with `μ₁₀ = 1/2`, so `δ - μ₁₀² = 0`). -/
theorem isLovaszReduced_quarter_boundaryQuarterMatrix {C : ℕ} (hC : 1 ≤ C) :
    IsLovaszReduced (1 / 4) (boundaryQuarterMatrix C).colVec := by
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg0 : gsoVec (boundaryQuarterMatrix C).colVec 0 = (boundaryQuarterMatrix C).colVec 0 :=
    gsoVec_zero (d := 2) (by decide)
  have hmu10 : gsoMu (boundaryQuarterMatrix C).colVec 1 0 = 1 / 2 := by
    rw [gsoMu_def, hg0, inner_colVec, ← real_inner_self_eq_norm_sq, inner_colVec]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      boundaryQuarterMatrix_apply]
    norm_num
    field_simp [hC0]
  rw [isLovaszReduced_iff, isSizeReduced_iff]
  refine ⟨fun i j hji ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd hji (lt_irrefl _)
    · exact absurd hji (by decide)
    · change |gsoMu (boundaryQuarterMatrix C).colVec 1 0| ≤ 1 / 2
      rw [hmu10]; norm_num
    · exact absurd hji (lt_irrefl _)
  · fin_cases i
    · change (1 / 4 - gsoMu (boundaryQuarterMatrix C).colVec 1 0 ^ 2) *
        ‖gsoVec (boundaryQuarterMatrix C).colVec 0‖ ^ 2 ≤
        ‖gsoVec (boundaryQuarterMatrix C).colVec 1‖ ^ 2
      rw [hmu10]; norm_num
    · exact absurd hi (by decide)

/-- The first column of `B_C = [[2C, C], [0, 1]]` has Euclidean norm `2C`. -/
theorem norm_colVec_zero_boundaryQuarterMatrix (C : ℕ) :
    ‖(boundaryQuarterMatrix C).colVec 0‖ = 2 * (C : ℝ) := by
  have hsq : ‖(boundaryQuarterMatrix C).colVec 0‖ ^ 2 = (2 * (C : ℝ)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_colVec]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      boundaryQuarterMatrix_apply]
    norm_num; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The nonzero lattice vector `2 b₁ - b₀ = (0, 2)` of `B_C = [[2C, C], [0, 1]]` has Euclidean
norm `2`. -/
theorem norm_two_mul_colVec_one_sub_zero_boundaryQuarterMatrix (C : ℕ) :
    ‖(2 : ℝ) • (boundaryQuarterMatrix C).colVec 1 - (boundaryQuarterMatrix C).colVec 0‖ = 2 := by
  have hsq :
      ‖(2 : ℝ) • (boundaryQuarterMatrix C).colVec 1 - (boundaryQuarterMatrix C).colVec 0‖ ^ 2 =
        (2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, colVec_apply,
      boundaryQuarterMatrix_apply, star_trivial]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- **Boundary failure at `δ = 1/4`**: there is no finite constant `M` bounding `‖b₀‖ ≤ M ‖v‖`
across all linearly independent `2 × 2` integer bases that are Lovász-reduced with parameter
`δ = 1/4` and all nonzero lattice vectors `v`. -/
theorem not_exists_approx_bound_at_quarter :
    ¬ ∃ M : ℝ, ∀ (B : Matrix (Fin 2) (Fin 2) ℤ),
      LinearIndependent ℝ B.colVec → IsLovaszReduced (1 / 4) B.colVec →
      ∀ z : Fin 2 → ℤ, z ≠ 0 →
        ‖B.colVec 0‖ ≤ M * ‖∑ j : Fin 2, (z j : ℝ) • B.colVec j‖ := by
  rintro ⟨M, hM⟩
  let C : ℕ := max 1 (Nat.ceil M + 1)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCM : M < (C : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : Nat.ceil M + 1 ≤ C := le_max_right _ _
    have h3 : ((Nat.ceil M : ℝ) + 1) ≤ (C : ℝ) := by exact_mod_cast h2
    linarith
  let z : Fin 2 → ℤ := fun j ↦ if j = 0 then -1 else 2
  have hz : z ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [z] at this
  have hcomb :
      ∑ j : Fin 2, (z j : ℝ) • (boundaryQuarterMatrix C).colVec j =
        (2 : ℝ) • (boundaryQuarterMatrix C).colVec 1 - (boundaryQuarterMatrix C).colVec 0 := by
    rw [Fin.sum_univ_two]
    simp only [z, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, neg_smul, one_smul]
    abel
  have hbound := hM (boundaryQuarterMatrix C)
    (linearIndependent_colVec_boundaryQuarterMatrix hC1)
    (isLovaszReduced_quarter_boundaryQuarterMatrix hC1) z hz
  rw [hcomb, norm_colVec_zero_boundaryQuarterMatrix C,
    norm_two_mul_colVec_one_sub_zero_boundaryQuarterMatrix C] at hbound
  linarith

end Matrix
