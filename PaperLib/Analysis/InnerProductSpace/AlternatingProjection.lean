module

public import PaperLib.Statistics.Semiparametric.AlternatingProjection

/-!
# Alternating Projections, Complement Series, and Projection-Product Neumann Series

This module extends real von Neumann alternating projection theory from
`PaperLib.Statistics.Semiparametric.AlternatingProjection` to arbitrary real or complex inner
product spaces (`[RCLike 𝕜]`), establishes the alternating orthogonal-complement series, develops
power-contractive Neumann series and similarity conjugation for Banach algebras and matrices, and
proves strict operator-norm contraction for products of orthogonal projections onto disjoint
subspaces in finite dimensions:

- Scalar-restriction bridge (`Submodule.orthogonal_restrictScalars_alternating_projection`,
  `Submodule.hasOrthogonalProjection_restrictScalars`,
  `Submodule.starProjection_restrictScalars_apply_alternating_projection`,
  `Submodule.alternatingResidual_orthogonal_restrictScalars_apply`) and strong convergence of
  alternating projections over `RCLike 𝕜` (`Submodule.tendsto_comp_starProjection_pow`).
- Alternating orthogonal-complement series (`Submodule.alternatingComplementTerm`), its closed-form
  even/odd expressions, exact telescoping partial sums for $x \in A$, ordered partial-sum
  convergence in general Hilbert spaces (`Submodule.tendsto_sum_range_alternatingComplementTerm`),
  and unconditional `HasSum` convergence under spectral gap
  (`Submodule.hasSum_alternatingComplementTerm_of_norm_lt_one`) or finite-dimensionality
  (`Submodule.hasSum_alternatingComplementTerm`).
- Power-contractive Neumann series in complete normed rings (`‖T ^ m‖ < 1` for $m \ge 1$ implies
  norm summability, invertibility of $1 - T$, and `HasSum` convergence to `(1 - T)⁻¹ʳ`), together
  with unit conjugation (`hasSum_conj_pow`, `hasSum_conj_pow_ringInverse_one_sub`) and matrix
  similarity conjugation (`Matrix.hasSum_conj_pow_inv_one_sub`).
- Finite-dimensional strict contraction `‖S₁.starProjection ∘L S₂.starProjection‖ < 1` when
  $S_1 \cap S_2 = \{0\}$ (`Submodule.norm_comp_starProjection_lt_one`), the resulting projection-
  product Neumann series (`Submodule.hasSum_comp_starProjection_pow`), the reduced-difference
  contraction `‖A.starProjection ∘L B.starProjection - (A ⊓ B).starProjection‖ < 1`
  (`Submodule.norm_comp_starProjection_sub_inf_lt_one`), and explicit positive/negative witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Submodule.orthogonal_restrictScalars_alternating_projection`,
  `Submodule.hasOrthogonalProjection_restrictScalars`,
  `Submodule.starProjection_restrictScalars_apply_alternating_projection`,
  `Submodule.alternatingResidual_orthogonal_restrictScalars_apply`,
  `Submodule.tendsto_comp_starProjection_pow`: `RCLike` scalar-restriction bridge and strong
  alternating projection convergence.
- `Submodule.alternatingComplementTerm`,
  `Submodule.sum_range_two_mul_alternatingComplementTerm`,
  `Submodule.sum_range_two_mul_add_one_alternatingComplementTerm`,
  `Submodule.tendsto_sum_range_alternatingComplementTerm`,
  `Submodule.hasSum_alternatingComplementTerm_of_norm_lt_one`,
  `Submodule.hasSum_alternatingComplementTerm`: alternating orthogonal-complement series and
  convergence theorems.
- `summable_norm_pow_of_norm_pow_lt_one`, `tendsto_norm_pow_zero_of_norm_pow_lt_one`,
  `isUnit_one_sub_of_norm_pow_lt_one`, `hasSum_pow_ringInverse_one_sub_of_norm_pow_lt_one`,
  `hasSum_conj_pow_ringInverse_one_sub`, `Matrix.hasSum_conj_pow_inv_one_sub`: power-contractive
  Neumann series and conjugation invariance.
- `Submodule.norm_comp_starProjection_lt_one`, `Submodule.isUnit_one_sub_comp_starProjection`,
  `Submodule.hasSum_comp_starProjection_pow`,
  `Submodule.norm_comp_starProjection_sub_inf_lt_one`: finite-dimensional projection-product
  contraction and Neumann series.
- `Submodule.complexAxisZero`, `Submodule.complexDiagonal`: nontrivial complex two-dimensional
  positive and negative witnesses.

## References

* Akihiko Inoue, *Explicit formulas for the inverses of Toeplitz matrices, with applications*,
  arXiv:2105.01165 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

/-! ### `RCLike` scalar-restriction bridge and von Neumann alternating projections -/

namespace Submodule

section RCLikeBridge

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Any submodule admitting an orthogonal projection is topologically closed. -/
theorem isClosed_of_hasOrthogonalProjection_alternating_projection (T : Submodule 𝕜 H)
    [T.HasOrthogonalProjection] :
    IsClosed (T : Set H) := by
  rw [← T.orthogonal_orthogonal]
  exact Tᗮ.isClosed_orthogonal

/-- In a complete inner product space, the intersection of two submodules admitting orthogonal
projections also admits an orthogonal projection. -/
theorem hasOrthogonalProjection_inf [CompleteSpace H] (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] :
    (A ⊓ B).HasOrthogonalProjection := by
  have hcl : IsClosed ((A ⊓ B : Submodule 𝕜 H) : Set H) :=
    (isClosed_of_hasOrthogonalProjection_alternating_projection A).inter
      (isClosed_of_hasOrthogonalProjection_alternating_projection B)
  have : CompleteSpace ↥(A ⊓ B) := hcl.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (A ⊓ B)

/-- Under a compatible real inner product $\langle x, y \rangle_{\mathbb{R}} =
\mathrm{Re}\langle x, y \rangle_{\mathbb{K}}$, the real orthogonal complement of the scalar
restriction of a $\mathbb{K}$-submodule $T$ coincides with the scalar restriction of $T^\perp$. -/
theorem orthogonal_restrictScalars_alternating_projection
    [InnerProductSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (hinner : ∀ x y : H, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜) (T : Submodule 𝕜 H) :
    (T.restrictScalars ℝ)ᗮ = Tᗮ.restrictScalars ℝ := by
  ext x
  simp only [mem_orthogonal, restrictScalars_mem]
  constructor
  · intro hx y hy
    have hnorm : ‖⟪y, x⟫_𝕜‖ ^ 2 = 0 := by
      have h0 : ⟪⟪y, x⟫_𝕜 • y, x⟫_ℝ = 0 := hx (⟪y, x⟫_𝕜 • y) (T.smul_mem _ hy)
      rw [hinner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h0
      exact h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro hx y hy
    rw [hinner, hx y hy, map_zero]

/-- If a $\mathbb{K}$-submodule $T$ admits a $\mathbb{K}$-orthogonal projection, then its real
scalar restriction admits a real orthogonal projection for any compatible real inner product
$\langle x, y \rangle_{\mathbb{R}} = \mathrm{Re}\langle x, y \rangle_{\mathbb{K}}$. -/
theorem hasOrthogonalProjection_restrictScalars [InnerProductSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (hinner : ∀ x y : H, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜) (T : Submodule 𝕜 H)
    [T.HasOrthogonalProjection] :
    (T.restrictScalars ℝ).HasOrthogonalProjection where
  exists_orthogonal v := by
    refine ⟨T.starProjection v, T.starProjection_apply_mem v, ?_⟩
    rw [orthogonal_restrictScalars_alternating_projection hinner T, restrictScalars_mem]
    exact T.sub_starProjection_mem_orthogonal v

/-- For any compatible real inner product $\langle x, y \rangle_{\mathbb{R}} =
\mathrm{Re}\langle x, y \rangle_{\mathbb{K}}$, the real orthogonal projection onto the
scalar restriction $T|_{\mathbb{R}}$ agrees pointwise with the $\mathbb{K}$-orthogonal projection
onto $T$. -/
theorem starProjection_restrictScalars_apply_alternating_projection
    [InnerProductSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (hinner : ∀ x y : H, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜) (T : Submodule 𝕜 H)
    [T.HasOrthogonalProjection] [(T.restrictScalars ℝ).HasOrthogonalProjection] (x : H) :
    (T.restrictScalars ℝ).starProjection x = T.starProjection x := by
  refine eq_starProjection_of_mem_orthogonal (T.starProjection_apply_mem x) ?_
  rw [orthogonal_restrictScalars_alternating_projection hinner T, restrictScalars_mem]
  exact T.sub_starProjection_mem_orthogonal x

/-- Exact correspondence between the real alternating residual operator of
$(B^\perp|_{\mathbb{R}}, A^\perp|_{\mathbb{R}})$ and the $\mathbb{K}$-linear alternating
projection powers $(P_A P_B)^N$. -/
theorem alternatingResidual_orthogonal_restrictScalars_apply
    [InnerProductSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (hinner : ∀ x y : H, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜) (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    [(Aᗮ.restrictScalars ℝ).HasOrthogonalProjection]
    [(Bᗮ.restrictScalars ℝ).HasOrthogonalProjection] (N : ℕ) (x : H) :
    (Bᗮ.restrictScalars ℝ).alternatingResidual (Aᗮ.restrictScalars ℝ) N x =
      ((A.starProjection ∘L B.starProjection) ^ N) x := by
  have hresA : ∀ y : H, (Aᗮ.restrictScalars ℝ).residualProjection y = A.starProjection y := by
    intro y
    rw [residualProjection_apply,
      starProjection_restrictScalars_apply_alternating_projection hinner Aᗮ y,
      starProjection_orthogonal_val, sub_sub_cancel]
  have hresB : ∀ y : H, (Bᗮ.restrictScalars ℝ).residualProjection y = B.starProjection y := by
    intro y
    rw [residualProjection_apply,
      starProjection_restrictScalars_apply_alternating_projection hinner Bᗮ y,
      starProjection_orthogonal_val, sub_sub_cancel]
  induction N with
  | zero =>
    simp [alternatingResidual_zero]
  | succ N ih =>
    rw [alternatingResidual_succ, comp_apply, ih, comp_apply, hresB, hresA,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply, comp_apply]

/-- **Von Neumann alternating projection theorem over `RCLike 𝕜`**: for any two submodules
$A, B \subseteq H$ of a real or complex Hilbert space admitting orthogonal projections and every
$x \in H$, the alternating projection iterates $(P_A P_B)^N x$ converge strongly in $H$ to the
orthogonal projection of $x$ onto $A \cap B$. -/
theorem tendsto_comp_starProjection_pow [CompleteSpace H] (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection]
    (x : H) :
    Tendsto (fun N : ℕ ↦ ((A.starProjection ∘L B.starProjection) ^ N) x)
      atTop (𝓝 ((A ⊓ B).starProjection x)) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  have hinner : ∀ u v : H, ⟪u, v⟫_ℝ = RCLike.re ⟪u, v⟫_𝕜 := fun _ _ ↦ rfl
  have _ : (Aᗮ.restrictScalars ℝ).HasOrthogonalProjection :=
    hasOrthogonalProjection_restrictScalars hinner Aᗮ
  have _ : (Bᗮ.restrictScalars ℝ).HasOrthogonalProjection :=
    hasOrthogonalProjection_restrictScalars hinner Bᗮ
  have _ : ((A ⊓ B).restrictScalars ℝ).HasOrthogonalProjection :=
    hasOrthogonalProjection_restrictScalars hinner (A ⊓ B)
  have hinf : (Bᗮ.restrictScalars ℝ)ᗮ ⊓ (Aᗮ.restrictScalars ℝ)ᗮ =
      (A ⊓ B).restrictScalars ℝ := by
    rw [orthogonal_restrictScalars_alternating_projection hinner Bᗮ,
      orthogonal_restrictScalars_alternating_projection hinner Aᗮ,
      orthogonal_orthogonal, orthogonal_orthogonal, inf_comm, ← restrictScalars_inf]
  have hlim :
      ((Bᗮ.restrictScalars ℝ)ᗮ ⊓ (Aᗮ.restrictScalars ℝ)ᗮ).starProjection x =
        (A ⊓ B).starProjection x := by
    have hcongr :
        ((Bᗮ.restrictScalars ℝ)ᗮ ⊓ (Aᗮ.restrictScalars ℝ)ᗮ).starProjection x =
          ((A ⊓ B).restrictScalars ℝ).starProjection x := by
      refine eq_starProjection_of_mem_orthogonal ?_ ?_
      · rw [hinf]; exact ((A ⊓ B).restrictScalars ℝ).starProjection_apply_mem x
      · rw [hinf]; exact ((A ⊓ B).restrictScalars ℝ).sub_starProjection_mem_orthogonal x
    rw [hcongr, starProjection_restrictScalars_apply_alternating_projection hinner (A ⊓ B) x]
  have htend := tendsto_alternatingResidual (Bᗮ.restrictScalars ℝ) (Aᗮ.restrictScalars ℝ) x
  rw [hlim] at htend
  exact htend.congr fun N ↦
    alternatingResidual_orthogonal_restrictScalars_apply hinner A B N x

end RCLikeBridge

/-! ### Alternating orthogonal-complement series -/

section AlternatingComplementSeries

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Recursive terms of the alternating orthogonal-complement series associated with submodules
$A, B \subseteq H$ and a vector $x \in H$:
$a_0 = -P_{B^\perp} x$, $a_{2k+1} = -P_{A^\perp} a_{2k}$, and $a_{2k+2} = -P_{B^\perp} a_{2k+1}$. -/
noncomputable def alternatingComplementTerm (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) : ℕ → H
  | 0 => -Bᗮ.starProjection x
  | n + 1 =>
    if Even n then -Aᗮ.starProjection (alternatingComplementTerm A B x n)
    else -Bᗮ.starProjection (alternatingComplementTerm A B x n)

/-- Base step of `Submodule.alternatingComplementTerm`. -/
@[simp, grind =]
theorem alternatingComplementTerm_zero (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) :
    A.alternatingComplementTerm B x 0 = -Bᗮ.starProjection x := rfl

/-- One-step recursion for `Submodule.alternatingComplementTerm`. -/
theorem alternatingComplementTerm_succ (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) (n : ℕ) :
    A.alternatingComplementTerm B x (n + 1) =
      if Even n then -Aᗮ.starProjection (A.alternatingComplementTerm B x n)
      else -Bᗮ.starProjection (A.alternatingComplementTerm B x n) := rfl

/-- Odd-index recursion for `Submodule.alternatingComplementTerm`. -/
@[simp, grind =]
theorem alternatingComplementTerm_two_mul_add_one (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) (k : ℕ) :
    A.alternatingComplementTerm B x (2 * k + 1) =
      -Aᗮ.starProjection (A.alternatingComplementTerm B x (2 * k)) := by
  rw [alternatingComplementTerm_succ, ite_eq_left (even_two_mul k)]

/-- Positive even-index recursion for `Submodule.alternatingComplementTerm`. -/
@[simp, grind =]
theorem alternatingComplementTerm_two_mul_add_two (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) (k : ℕ) :
    A.alternatingComplementTerm B x (2 * k + 2) =
      -Bᗮ.starProjection (A.alternatingComplementTerm B x (2 * k + 1)) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, alternatingComplementTerm_succ,
    ite_eq_right (Nat.not_even_bit1 k)]

/-- Closed-form power expression for even-indexed terms of `Submodule.alternatingComplementTerm`. -/
theorem alternatingComplementTerm_even_eq_pow (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) (k : ℕ) :
    A.alternatingComplementTerm B x (2 * k) =
      -Bᗮ.starProjection (((Aᗮ.starProjection ∘L Bᗮ.starProjection) ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, alternatingComplementTerm_two_mul_add_two,
      alternatingComplementTerm_two_mul_add_one, ih, map_neg, map_neg, neg_neg, map_neg,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply, comp_apply]

/-- Closed-form power expression for odd-indexed terms of `Submodule.alternatingComplementTerm`. -/
theorem alternatingComplementTerm_odd_eq_pow (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) (k : ℕ) :
    A.alternatingComplementTerm B x (2 * k + 1) =
      ((Aᗮ.starProjection ∘L Bᗮ.starProjection) ^ (k + 1)) x := by
  rw [alternatingComplementTerm_two_mul_add_one, alternatingComplementTerm_even_eq_pow,
    map_neg, neg_neg, pow_succ', ContinuousLinearMap.mul_def, comp_apply, comp_apply]

/-- Closed-form definition of `Submodule.alternatingComplementTerm` by parity of the index. -/
theorem alternatingComplementTerm_def (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (x : H) (n : ℕ) :
    A.alternatingComplementTerm B x n =
      if Even n then
        -Bᗮ.starProjection (((Aᗮ.starProjection ∘L Bᗮ.starProjection) ^ (n / 2)) x)
      else
        ((Aᗮ.starProjection ∘L Bᗮ.starProjection) ^ (n / 2 + 1)) x := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega]
    exact alternatingComplementTerm_even_eq_pow A B x k
  · rw [ite_eq_right (Nat.not_even_bit1 k), show (2 * k + 1) / 2 = k by omega]
    exact alternatingComplementTerm_odd_eq_pow A B x k

private theorem comp_starProjection_pow_mem_left (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] {x : H} (hx : x ∈ A) (N : ℕ) :
    ((A.starProjection ∘L B.starProjection) ^ N) x ∈ A := by
  cases N with
  | zero => simpa using hx
  | succ N =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, comp_apply]
    exact A.starProjection_apply_mem _

/-- For $x \in A$, the $2N$-th alternating complement term equals the step difference
$P_B (P_A P_B)^N x - (P_A P_B)^N x$. -/
theorem alternatingComplementTerm_two_mul_of_mem (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] {x : H} (hx : x ∈ A) (N : ℕ) :
    A.alternatingComplementTerm B x (2 * N) =
      B.starProjection (((A.starProjection ∘L B.starProjection) ^ N) x) -
        ((A.starProjection ∘L B.starProjection) ^ N) x := by
  induction N with
  | zero =>
    simp [starProjection_orthogonal_val]
  | succ N ih =>
    have huN : ((A.starProjection ∘L B.starProjection) ^ N) x ∈ A :=
      comp_starProjection_pow_mem_left A B hx N
    have hQA_uN : Aᗮ.starProjection (((A.starProjection ∘L B.starProjection) ^ N) x) = 0 := by
      rw [starProjection_orthogonal_val, A.starProjection_eq_self_iff.mpr huN, sub_self]
    have hodd : A.alternatingComplementTerm B x (2 * N + 1) =
        ((A.starProjection ∘L B.starProjection) ^ (N + 1)) x -
          B.starProjection (((A.starProjection ∘L B.starProjection) ^ N) x) := by
      rw [alternatingComplementTerm_two_mul_add_one, ih, map_sub, hQA_uN, sub_zero,
        starProjection_orthogonal_val, neg_sub, pow_succ', ContinuousLinearMap.mul_def,
        comp_apply, comp_apply]
    have hQB_vN : Bᗮ.starProjection
        (B.starProjection (((A.starProjection ∘L B.starProjection) ^ N) x)) = 0 := by
      rw [starProjection_orthogonal_val,
        B.starProjection_eq_self_iff.mpr (B.starProjection_apply_mem _), sub_self]
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, alternatingComplementTerm_two_mul_add_two, hodd,
      map_sub, hQB_vN, sub_zero, starProjection_orthogonal_val, neg_sub]

/-- For $x \in A$, the $(2N+1)$-st alternating complement term equals the step difference
$(P_A P_B)^{N+1} x - P_B (P_A P_B)^N x$. -/
theorem alternatingComplementTerm_two_mul_add_one_of_mem (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] {x : H} (hx : x ∈ A) (N : ℕ) :
    A.alternatingComplementTerm B x (2 * N + 1) =
      ((A.starProjection ∘L B.starProjection) ^ (N + 1)) x -
        B.starProjection (((A.starProjection ∘L B.starProjection) ^ N) x) := by
  have huN : ((A.starProjection ∘L B.starProjection) ^ N) x ∈ A :=
    comp_starProjection_pow_mem_left A B hx N
  have hQA_uN : Aᗮ.starProjection (((A.starProjection ∘L B.starProjection) ^ N) x) = 0 := by
    rw [starProjection_orthogonal_val, A.starProjection_eq_self_iff.mpr huN, sub_self]
  rw [alternatingComplementTerm_two_mul_add_one,
    alternatingComplementTerm_two_mul_of_mem A B hx N, map_sub, hQA_uN, sub_zero,
    starProjection_orthogonal_val, neg_sub, pow_succ', ContinuousLinearMap.mul_def, comp_apply,
    comp_apply]

/-- For $x \in A$, the even partial sum of `Submodule.alternatingComplementTerm` telescopes to
$(P_A P_B)^N x - x$. -/
theorem sum_range_two_mul_alternatingComplementTerm (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] {x : H} (hx : x ∈ A) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), A.alternatingComplementTerm B x k =
      ((A.starProjection ∘L B.starProjection) ^ N) x - x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, alternatingComplementTerm_two_mul_of_mem A B hx N,
      alternatingComplementTerm_two_mul_add_one_of_mem A B hx N]
    abel

/-- For $x \in A$, the odd partial sum of `Submodule.alternatingComplementTerm` telescopes to
$P_B (P_A P_B)^N x - x$. -/
theorem sum_range_two_mul_add_one_alternatingComplementTerm (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] {x : H} (hx : x ∈ A) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), A.alternatingComplementTerm B x k =
      B.starProjection (((A.starProjection ∘L B.starProjection) ^ N) x) - x := by
  rw [Finset.sum_range_succ, sum_range_two_mul_alternatingComplementTerm A B hx N,
    alternatingComplementTerm_two_mul_of_mem A B hx N]
  abel

/-- In any real or complex Hilbert space, for every $x \in A$, the ordered partial sums of
`Submodule.alternatingComplementTerm` converge strongly to $-P_{(A \cap B)^\perp} x$. -/
theorem tendsto_sum_range_alternatingComplementTerm [CompleteSpace H] (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection]
    {x : H} (hx : x ∈ A) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, A.alternatingComplementTerm B x k)
      atTop (𝓝 (-(A ⊓ B)ᗮ.starProjection x)) := by
  have hlim_eq : (A ⊓ B).starProjection x - x = -(A ⊓ B)ᗮ.starProjection x := by
    rw [starProjection_orthogonal_val, neg_sub]
  have hbase : Tendsto (fun N : ℕ ↦ ((A.starProjection ∘L B.starProjection) ^ N) x)
      atTop (𝓝 ((A ⊓ B).starProjection x)) :=
    tendsto_comp_starProjection_pow A B x
  have heven : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), A.alternatingComplementTerm B x k)
      atTop (𝓝 (-(A ⊓ B)ᗮ.starProjection x)) := by
    rw [← hlim_eq]
    exact (hbase.sub tendsto_const_nhds).congr fun N ↦
      (sum_range_two_mul_alternatingComplementTerm A B hx N).symm
  have hPB_fix : B.starProjection ((A ⊓ B).starProjection x) = (A ⊓ B).starProjection x :=
    B.starProjection_eq_self_iff.mpr ((A ⊓ B).starProjection_apply_mem x).2
  have hodd :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N + 1), A.alternatingComplementTerm B x k)
        atTop (𝓝 (-(A ⊓ B)ᗮ.starProjection x)) := by
    rw [← hlim_eq, ← hPB_fix]
    exact (((B.starProjection.continuous.tendsto _).comp hbase).sub tendsto_const_nhds).congr
      fun N ↦ (sum_range_two_mul_add_one_alternatingComplementTerm A B hx N).symm
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-- Whenever `Submodule.alternatingComplementTerm A B x` is unconditionally summable for $x \in A$,
its unconditional sum equals $-P_{(A \cap B)^\perp} x$. -/
theorem hasSum_alternatingComplementTerm_of_summable [CompleteSpace H] (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection]
    {x : H} (hx : x ∈ A) (hsum : Summable (A.alternatingComplementTerm B x)) :
    HasSum (A.alternatingComplementTerm B x) (-(A ⊓ B)ᗮ.starProjection x) := by
  have heq : ∑' k, A.alternatingComplementTerm B x k = -(A ⊓ B)ᗮ.starProjection x :=
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
      (tendsto_sum_range_alternatingComplementTerm A B hx)
  exact heq ▸ hsum.hasSum

private theorem comp_starProjection_inf_right (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection] :
    (A.starProjection ∘L B.starProjection) ∘L (A ⊓ B).starProjection =
      (A ⊓ B).starProjection := by
  ext v
  simp only [comp_apply]
  have hv := (A ⊓ B).starProjection_apply_mem v
  rw [B.starProjection_eq_self_iff.mpr hv.2, A.starProjection_eq_self_iff.mpr hv.1]

private theorem inf_comp_starProjection_left (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection] :
    (A ⊓ B).starProjection ∘L (A.starProjection ∘L B.starProjection) =
      (A ⊓ B).starProjection := by
  ext v
  apply ext_inner_right 𝕜
  intro w
  simp only [comp_apply]
  have hw := (A ⊓ B).starProjection_apply_mem w
  calc ⟪(A ⊓ B).starProjection (A.starProjection (B.starProjection v)), w⟫_𝕜
      = ⟪A.starProjection (B.starProjection v), (A ⊓ B).starProjection w⟫_𝕜 :=
        (A ⊓ B).inner_starProjection_left_eq_right _ _
    _ = ⟪B.starProjection v, A.starProjection ((A ⊓ B).starProjection w)⟫_𝕜 :=
        A.inner_starProjection_left_eq_right _ _
    _ = ⟪B.starProjection v, (A ⊓ B).starProjection w⟫_𝕜 := by
        rw [A.starProjection_eq_self_iff.mpr hw.1]
    _ = ⟪v, B.starProjection ((A ⊓ B).starProjection w)⟫_𝕜 :=
        B.inner_starProjection_left_eq_right _ _
    _ = ⟪v, (A ⊓ B).starProjection w⟫_𝕜 := by
        rw [B.starProjection_eq_self_iff.mpr hw.2]
    _ = ⟪(A ⊓ B).starProjection v, w⟫_𝕜 :=
        ((A ⊓ B).inner_starProjection_left_eq_right _ _).symm

private theorem comp_starProjection_pow_sub_inf_apply (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection]
    (x : H) (N : ℕ) :
    ((A.starProjection ∘L B.starProjection) ^ N) x - (A ⊓ B).starProjection x =
      ((A.starProjection ∘L B.starProjection - (A ⊓ B).starProjection) ^ N)
        (x - (A ⊓ B).starProjection x) := by
  set P := A.starProjection ∘L B.starProjection
  set M := (A ⊓ B).starProjection
  set R := P - M
  have hMP : M ∘L P = M := inf_comp_starProjection_left A B
  have hPM : P ∘L M = M := comp_starProjection_inf_right A B
  have hMM : M ∘L M = M := (A ⊓ B).isIdempotentElem_starProjection
  have hMR : M ∘L R = 0 := by
    ext v; simp [R, hMP, hMM]
  have hMRpow : ∀ k : ℕ, M ((R ^ k) (x - M x)) = 0 := fun k ↦ by
    cases k with
    | zero =>
      simp only [pow_zero, ContinuousLinearMap.one_def, id_apply, map_sub]
      rw [← comp_apply, hMM, sub_self]
    | succ k =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ← comp_apply, hMR, zero_apply]
  have hPMx : P (M x) = M x := by
    simpa [comp_apply] using DFunLike.congr_fun hPM x
  induction N with
  | zero => simp
  | succ N ih =>
    have hP_eq : P = R + M := by simp [R]
    calc (P ^ (N + 1)) x - M x
        = P ((P ^ N) x) - P (M x) := by
          rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, hPMx]
      _ = P ((P ^ N) x - M x) := (map_sub P _ _).symm
      _ = (R + M) ((R ^ N) (x - M x)) := by rw [ih, hP_eq]
      _ = R ((R ^ N) (x - M x)) + M ((R ^ N) (x - M x)) := by simp
      _ = (R ^ (N + 1)) (x - M x) := by
          rw [hMRpow N, add_zero, pow_succ', ContinuousLinearMap.mul_def, comp_apply]

/-- If the reduced alternating projection operator $P_A P_B - P_{A \cap B}$ is a strict
contraction, then `Submodule.alternatingComplementTerm A B x` is norm-summable and unconditionally
sums to $-P_{(A \cap B)^\perp} x$ for every $x \in A$. -/
theorem hasSum_alternatingComplementTerm_of_norm_lt_one [CompleteSpace H] (A B : Submodule 𝕜 H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection]
    (hnorm : ‖A.starProjection ∘L B.starProjection - (A ⊓ B).starProjection‖ < 1)
    {x : H} (hx : x ∈ A) :
    HasSum (A.alternatingComplementTerm B x) (-(A ⊓ B)ᗮ.starProjection x) := by
  set R := A.starProjection ∘L B.starProjection - (A ⊓ B).starProjection
  set y := x - (A ⊓ B).starProjection x
  have hbound_even : ∀ N : ℕ, ‖A.alternatingComplementTerm B x (2 * N)‖ ≤ ‖R‖ ^ N * ‖y‖ := by
    intro N
    have hterm : A.alternatingComplementTerm B x (2 * N) = -Bᗮ.starProjection ((R ^ N) y) := by
      have hQB_M : Bᗮ.starProjection ((A ⊓ B).starProjection x) = 0 := by
        rw [starProjection_orthogonal_val,
          B.starProjection_eq_self_iff.mpr ((A ⊓ B).starProjection_apply_mem x).2, sub_self]
      rw [alternatingComplementTerm_two_mul_of_mem A B hx N,
        ← comp_starProjection_pow_sub_inf_apply A B x N, map_sub, hQB_M, sub_zero,
        starProjection_orthogonal_val, neg_sub]
    rw [hterm, norm_neg]
    calc ‖Bᗮ.starProjection ((R ^ N) y)‖
        ≤ ‖(R ^ N) y‖ := Bᗮ.norm_starProjection_apply_le _
      _ ≤ ‖R ^ N‖ * ‖y‖ := le_opNorm _ _
      _ ≤ ‖R‖ ^ N * ‖y‖ := by
        cases N with
        | zero =>
          simp only [pow_zero, one_mul, ContinuousLinearMap.one_def]
          exact (mul_le_mul_of_nonneg_right norm_id_le (norm_nonneg y)).trans_eq (one_mul _)
        | succ N =>
          exact mul_le_mul_of_nonneg_right (norm_pow_le' R (Nat.succ_pos N)) (norm_nonneg y)
  have hbound_odd : ∀ N : ℕ, ‖A.alternatingComplementTerm B x (2 * N + 1)‖ ≤ ‖R‖ ^ N * ‖y‖ := by
    intro N
    rw [alternatingComplementTerm_two_mul_add_one, norm_neg]
    exact (Aᗮ.norm_starProjection_apply_le _).trans (hbound_even N)
  have hgeom : Summable (fun N : ℕ ↦ ‖R‖ ^ N * ‖y‖) :=
    (summable_geometric_of_lt_one (norm_nonneg R) hnorm).mul_right ‖y‖
  have hsum_norm : Summable (fun k : ℕ ↦ ‖A.alternatingComplementTerm B x k‖) := by
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := 2 * ∑' N, ‖R‖ ^ N * ‖y‖) ?_
    intro n
    have hsub : ∑ k ∈ Finset.range n, ‖A.alternatingComplementTerm B x k‖ ≤
        ∑ k ∈ Finset.range (2 * n), ‖A.alternatingComplementTerm B x k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ norm_nonneg _
    have hsplit : ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), ‖A.alternatingComplementTerm B x k‖ ≤
        2 * ∑ N ∈ Finset.range m, ‖R‖ ^ N * ‖y‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        linarith [hbound_even m, hbound_odd m]
    exact (hsub.trans (hsplit n)).trans
      (mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity)
        zero_le_two)
  exact hasSum_alternatingComplementTerm_of_summable A B hx hsum_norm.of_norm

end AlternatingComplementSeries

end Submodule

/-! ### Power-contractive Neumann series and similarity conjugation -/

section PowerContractionNeumann

variable {R : Type*} [NormedRing R]

private theorem sum_range_mul_eq_sum_sum (f : ℕ → ℝ) (m N : ℕ) :
    ∑ k ∈ Finset.range (m * N), f k =
      ∑ j ∈ Finset.range m, ∑ q ∈ Finset.range N, f (m * q + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]

/-- If $T \in R$ satisfies $\|T^m\| < 1$ for some $m \ge 1$ in a normed ring, then the norm series
$\sum_{k=0}^\infty \|T^k\|$ is summable. -/
theorem summable_norm_pow_of_norm_pow_lt_one {T : R} {m : ℕ} (hm : 1 ≤ m) (hTm : ‖T ^ m‖ < 1) :
    Summable (fun k : ℕ ↦ ‖T ^ k‖) := by
  have hres : ∀ j : ℕ, Summable (fun q : ℕ ↦ ‖T ^ (m * q + j)‖) := by
    intro j
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun q : ℕ ↦ ‖T ^ m‖ ^ (q + 1) * ‖T ^ j‖) :=
      ((summable_geometric_of_lt_one (norm_nonneg _) hTm).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)).mul_right ‖T ^ j‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hgeom
    calc ‖T ^ (m * (q + 1) + j)‖
        = ‖(T ^ m) ^ (q + 1) * T ^ j‖ := by rw [pow_add, pow_mul]
      _ ≤ ‖(T ^ m) ^ (q + 1)‖ * ‖T ^ j‖ := norm_mul_le _ _
      _ ≤ ‖T ^ m‖ ^ (q + 1) * ‖T ^ j‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le' (T ^ m) (Nat.succ_pos q)) (norm_nonneg _)
  refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
    (c := ∑ j ∈ Finset.range m, ∑' q : ℕ, ‖T ^ (m * q + j)‖) ?_
  intro N
  have hsub : ∑ k ∈ Finset.range N, ‖T ^ k‖ ≤ ∑ k ∈ Finset.range (m * N), ‖T ^ k‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_left N hm))
      fun _ _ _ ↦ norm_nonneg _
  rw [sum_range_mul_eq_sum_sum] at hsub
  refine hsub.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (hres j).sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _

/-- If $T \in R$ satisfies $\|T^m\| < 1$ for some $m \ge 1$ in a normed ring, then $\|T^k\| \to 0$
as $k \to \infty$. -/
theorem tendsto_norm_pow_zero_of_norm_pow_lt_one {T : R} {m : ℕ} (hm : 1 ≤ m) (hTm : ‖T ^ m‖ < 1) :
    Tendsto (fun k : ℕ ↦ ‖T ^ k‖) atTop (𝓝 0) :=
  (summable_norm_pow_of_norm_pow_lt_one hm hTm).tendsto_atTop_zero

/-- If $T \in R$ satisfies $\|T^m\| < 1$ for some $m \ge 1$ in a complete normed ring, then $1 - T$
is a unit. -/
theorem isUnit_one_sub_of_norm_pow_lt_one [CompleteSpace R] {T : R} {m : ℕ} (hm : 1 ≤ m)
    (hTm : ‖T ^ m‖ < 1) :
    IsUnit (1 - T) := by
  have hsum : Summable (fun k : ℕ ↦ T ^ k) :=
    (summable_norm_pow_of_norm_pow_lt_one hm hTm).of_norm
  exact ⟨⟨1 - T, ∑' k : ℕ, T ^ k, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- **Power-contractive Neumann series**: if $T \in R$ satisfies $\|T^m\| < 1$ for some $m \ge 1$ in
a complete normed ring, then $\sum_{k=0}^\infty T^k$ converges unconditionally to $(1 - T)^{-1}$. -/
theorem hasSum_pow_ringInverse_one_sub_of_norm_pow_lt_one [CompleteSpace R] {T : R} {m : ℕ}
    (hm : 1 ≤ m) (hTm : ‖T ^ m‖ < 1) :
    HasSum (fun k : ℕ ↦ T ^ k) (Ring.inverse (1 - T)) := by
  have hsum : Summable (fun k : ℕ ↦ T ^ k) :=
    (summable_norm_pow_of_norm_pow_lt_one hm hTm).of_norm
  let u : Rˣ := ⟨1 - T, ∑' k : ℕ, T ^ k, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩
  have hinv : Ring.inverse (1 - T) = ∑' k : ℕ, T ^ k := by
    change Ring.inverse (u : R) = (u⁻¹ : Rˣ)
    exact Ring.inverse_unit u
  rw [hinv]
  exact hsum.hasSum

end PowerContractionNeumann

section RingConjugation

variable {R : Type*} [Ring R]

/-- Powers commute with conjugation by a unit: $(u x u^{-1})^k = u x^k u^{-1}$. -/
theorem conj_pow_eq (u : Rˣ) (x : R) (k : ℕ) :
    ((u : R) * x * (u⁻¹ : Rˣ)) ^ k = (u : R) * x ^ k * (u⁻¹ : Rˣ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (u : R) * x ^ k * (u⁻¹ : Rˣ) * ((u : R) * x * (u⁻¹ : Rˣ))
        = (u : R) * x ^ k * (((u⁻¹ : Rˣ) * (u : R)) * x) * (u⁻¹ : Rˣ) := by simp [mul_assoc]
      _ = (u : R) * (x ^ k * x) * (u⁻¹ : Rˣ) := by simp [mul_assoc]

/-- Conjugation by a unit preserves invertibility of $1 - x$. -/
theorem isUnit_one_sub_conj (u : Rˣ) {x : R} (hx : IsUnit (1 - x)) :
    IsUnit (1 - (u : R) * x * (u⁻¹ : Rˣ)) := by
  rcases hx with ⟨v, hv⟩
  refine ⟨u * v * u⁻¹, ?_⟩
  simp only [Units.val_mul, hv, mul_sub, sub_mul, mul_one, Units.mul_inv]

/-- The ring inverse of $1 - u x u^{-1}$ is the conjugate of the ring inverse of $1 - x$. -/
theorem ringInverse_one_sub_conj (u : Rˣ) {x : R} (hx : IsUnit (1 - x)) :
    Ring.inverse (1 - (u : R) * x * (u⁻¹ : Rˣ)) =
      (u : R) * Ring.inverse (1 - x) * (u⁻¹ : Rˣ) := by
  rcases hx with ⟨v, hv⟩
  let w : Rˣ := u * v * u⁻¹
  have hw : (w : R) = 1 - (u : R) * x * (u⁻¹ : Rˣ) := by
    simp only [w, Units.val_mul, hv, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [← hw, ← hv, Ring.inverse_unit w, Ring.inverse_unit v]
  simp [w, mul_assoc]

/-- In a topological ring, conjugation by a unit preserves the sum of a power series. -/
theorem hasSum_conj_pow [TopologicalSpace R] [IsTopologicalSemiring R] (u : Rˣ) {x L : R}
    (h : HasSum (fun k : ℕ ↦ x ^ k) L) :
    HasSum (fun k : ℕ ↦ ((u : R) * x * (u⁻¹ : Rˣ)) ^ k) ((u : R) * L * (u⁻¹ : Rˣ)) := by
  simpa only [conj_pow_eq] using (h.mul_left (u : R)).mul_right ((u⁻¹ : Rˣ) : R)

/-- In a topological ring, the Neumann series of a unit-conjugate $u x u^{-1}$ converges to
$(1 - u x u^{-1})^{-1}$. -/
theorem hasSum_conj_pow_ringInverse_one_sub [TopologicalSpace R] [IsTopologicalSemiring R] (u : Rˣ)
    {x : R} (hx : IsUnit (1 - x)) (h : HasSum (fun k : ℕ ↦ x ^ k) (Ring.inverse (1 - x))) :
    HasSum (fun k : ℕ ↦ ((u : R) * x * (u⁻¹ : Rˣ)) ^ k)
      (Ring.inverse (1 - (u : R) * x * (u⁻¹ : Rˣ))) := by
  rw [ringInverse_one_sub_conj u hx]
  exact hasSum_conj_pow u h

end RingConjugation

namespace Matrix

section MatrixConjugation

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d]

/-- Powers of a matrix conjugate by an invertible matrix satisfy $(U M U^{-1})^k = U M^k U^{-1}$. -/
theorem conj_pow [CommRing 𝕜] {U M : Matrix d d 𝕜} (hU : IsUnit U) (k : ℕ) :
    (U * M * U⁻¹) ^ k = U * M ^ k * U⁻¹ := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv U hdet]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc U * M ^ k * U⁻¹ * (U * M * U⁻¹)
        = U * M ^ k * (U⁻¹ * U) * M * U⁻¹ := by simp [Matrix.mul_assoc]
      _ = U * (M ^ k * M) * U⁻¹ := by
        rw [Matrix.nonsing_inv_mul U hdet, Matrix.mul_one]
        simp [Matrix.mul_assoc]

/-- Matrix similarity conjugation preserves invertibility of $1 - M$. -/
theorem isUnit_one_sub_conj [CommRing 𝕜] {U M : Matrix d d 𝕜} (hU : IsUnit U)
    (hM : IsUnit (1 - M)) :
    IsUnit (1 - U * M * U⁻¹) := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hinvU : IsUnit U⁻¹ :=
    ⟨⟨U⁻¹, U, Matrix.nonsing_inv_mul U hdet, Matrix.mul_nonsing_inv U hdet⟩, rfl⟩
  have heq : 1 - U * M * U⁻¹ = U * (1 - M) * U⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv U hdet]
  rw [heq]
  exact (hU.mul hM).mul hinvU

/-- The matrix inverse of $1 - U M U^{-1}$ is $U (1 - M)^{-1} U^{-1}$. -/
theorem inv_one_sub_conj [CommRing 𝕜] {U M : Matrix d d 𝕜} (hU : IsUnit U)
    (hM : IsUnit (1 - M)) :
    (1 - U * M * U⁻¹)⁻¹ = U * (1 - M)⁻¹ * U⁻¹ := by
  have hdetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hdetM : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hM
  have hdetC : IsUnit (1 - U * M * U⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_conj hU hM)
  have hconj : 1 - U * M * U⁻¹ = U * (1 - M) * U⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv U hdetU]
  have hmul : (1 - U * M * U⁻¹) * (U * (1 - M)⁻¹ * U⁻¹) = 1 := by
    calc (1 - U * M * U⁻¹) * (U * (1 - M)⁻¹ * U⁻¹)
        = (U * (1 - M) * U⁻¹) * (U * (1 - M)⁻¹ * U⁻¹) := by rw [hconj]
      _ = U * (1 - M) * (U⁻¹ * U) * (1 - M)⁻¹ * U⁻¹ := by simp [Matrix.mul_assoc]
      _ = U * ((1 - M) * (1 - M)⁻¹) * U⁻¹ := by
          rw [Matrix.nonsing_inv_mul U hdetU, Matrix.mul_one]
          simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv (1 - M) hdetM, Matrix.mul_one,
            Matrix.mul_nonsing_inv U hdetU]
  calc (1 - U * M * U⁻¹)⁻¹
      = (1 - U * M * U⁻¹)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (1 - U * M * U⁻¹)⁻¹ * ((1 - U * M * U⁻¹) * (U * (1 - M)⁻¹ * U⁻¹)) := by rw [hmul]
    _ = ((1 - U * M * U⁻¹)⁻¹ * (1 - U * M * U⁻¹)) * (U * (1 - M)⁻¹ * U⁻¹) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = U * (1 - M)⁻¹ * U⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdetC, Matrix.one_mul]

/-- Similarity conjugation of a convergent matrix Neumann series $\sum_{k=0}^\infty M^k =
(1 - M)^{-1}$ yields $\sum_{k=0}^\infty (U M U^{-1})^k = (1 - U M U^{-1})^{-1}$. -/
theorem hasSum_conj_pow_inv_one_sub [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    {U M : Matrix d d 𝕜} (hU : IsUnit U) (hM : IsUnit (1 - M))
    (hsum : HasSum (fun k : ℕ ↦ M ^ k) (1 - M)⁻¹) :
    HasSum (fun k : ℕ ↦ (U * M * U⁻¹) ^ k) (1 - U * M * U⁻¹)⁻¹ := by
  rw [inv_one_sub_conj hU hM]
  simpa only [conj_pow hU] using (hsum.mul_left U).mul_right U⁻¹

end MatrixConjugation

end Matrix

/-! ### Finite-dimensional projection-product contraction and unconditional complement series -/

namespace Submodule

section FiniteDimensionalProjectionProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Finite-dimensional projection-product strict contraction**: if $S_1, S_2 \subseteq E$ are
submodules of a finite-dimensional real or complex inner product space with $S_1 \cap S_2 = \{0\}$,
then $\|P_{S_1} P_{S_2}\| < 1$. -/
theorem norm_comp_starProjection_lt_one (S₁ S₂ : Submodule 𝕜 E) (h : S₁ ⊓ S₂ = ⊥) :
    ‖S₁.starProjection ∘L S₂.starProjection‖ < 1 := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  set T : E →L[𝕜] E := S₁.starProjection ∘L S₂.starProjection
  by_cases hnt : Nontrivial E
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ hxn.ne']
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMaxOn hne T.continuous.norm.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀_mem
    have hT_le : ‖T‖ ≤ ‖T v₀‖ := by
      refine opNorm_le_bound T (norm_nonneg _) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
        have hu : u ∈ Metric.sphere (0 : E) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
        have hTu : ‖T u‖ ≤ ‖T v₀‖ := hv₀_max hu
        have hscale : ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ := by
          simp [u, map_smul, norm_smul]
        rw [hscale] at hTu
        have hmul := mul_le_mul_of_nonneg_right hTu hvn.le
        have hcancel : ‖v‖⁻¹ * ‖T v‖ * ‖v‖ = ‖T v‖ := by field_simp [hvn.ne']
        linarith
    have hTv₀_le : ‖T v₀‖ ≤ 1 := by
      calc ‖T v₀‖ = ‖S₁.starProjection (S₂.starProjection v₀)‖ := rfl
        _ ≤ ‖S₂.starProjection v₀‖ := S₁.norm_starProjection_apply_le _
        _ ≤ ‖v₀‖ := S₂.norm_starProjection_apply_le _
        _ = 1 := hv₀_norm
    have hTv₀_lt : ‖T v₀‖ < 1 := by
      refine lt_of_le_of_ne hTv₀_le fun heq ↦ ?_
      have hP₂_norm : ‖S₂.starProjection v₀‖ = ‖v₀‖ := by
        refine le_antisymm (S₂.norm_starProjection_apply_le v₀) ?_
        calc ‖v₀‖ = 1 := hv₀_norm
          _ = ‖S₁.starProjection (S₂.starProjection v₀)‖ := heq.symm
          _ ≤ ‖S₂.starProjection v₀‖ := S₁.norm_starProjection_apply_le _
      have hv₀_S₂ : v₀ ∈ S₂ := (S₂.mem_iff_norm_starProjection v₀).mpr hP₂_norm
      have hP₂v₀ : S₂.starProjection v₀ = v₀ := S₂.starProjection_eq_self_iff.mpr hv₀_S₂
      have hP₁_norm : ‖S₁.starProjection v₀‖ = ‖v₀‖ := by
        rw [hv₀_norm, ← hP₂v₀]; exact heq
      have hv₀_S₁ : v₀ ∈ S₁ := (S₁.mem_iff_norm_starProjection v₀).mpr hP₁_norm
      have hv₀_zero : v₀ = 0 := by
        have hmem : v₀ ∈ S₁ ⊓ S₂ := ⟨hv₀_S₁, hv₀_S₂⟩
        rw [h, mem_bot] at hmem
        exact hmem
      simp [hv₀_zero] at hv₀_norm
    exact hT_le.trans_lt hTv₀_lt
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hT0 : T = 0 := by ext v; exact Subsingleton.elim _ _
    simp [hT0]

/-- In a finite-dimensional inner product space, $1 - P_{S_1} P_{S_2}$ is invertible whenever
$S_1 \cap S_2 = \{0\}$. -/
theorem isUnit_one_sub_comp_starProjection (S₁ S₂ : Submodule 𝕜 E) (h : S₁ ⊓ S₂ = ⊥) :
    IsUnit (1 - S₁.starProjection ∘L S₂.starProjection) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  exact isUnit_one_sub_of_norm_lt_one (norm_comp_starProjection_lt_one S₁ S₂ h)

/-- In a finite-dimensional inner product space, the Neumann series
$\sum_{k=0}^\infty (P_{S_1} P_{S_2})^k$ converges unconditionally to $(1 - P_{S_1} P_{S_2})^{-1}$
whenever $S_1 \cap S_2 = \{0\}$. -/
theorem hasSum_comp_starProjection_pow (S₁ S₂ : Submodule 𝕜 E) (h : S₁ ⊓ S₂ = ⊥) :
    HasSum (fun k : ℕ ↦ (S₁.starProjection ∘L S₂.starProjection) ^ k)
      (Ring.inverse (1 - S₁.starProjection ∘L S₂.starProjection)) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  exact hasSum_geom_series_inverse (S₁.starProjection ∘L S₂.starProjection)
    (norm_comp_starProjection_lt_one S₁ S₂ h)

private theorem starProjection_inf_orthogonal_eq_sub (U V : Submodule 𝕜 E) (hVU : V ≤ U) :
    (U ⊓ Vᗮ).starProjection = U.starProjection - V.starProjection := by
  ext v
  simp only [sub_apply]
  refine eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine ⟨U.sub_mem (U.starProjection_apply_mem v) (hVU (V.starProjection_apply_mem v)), ?_⟩
    rw [SetLike.mem_coe, mem_orthogonal]
    intro w hw
    rw [inner_sub_right, ← U.inner_starProjection_left_eq_right,
      ← V.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr (hVU hw),
      V.starProjection_eq_self_iff.mpr hw, sub_self]
  · rw [mem_orthogonal]
    intro w hw
    have hsplit : v - (U.starProjection v - V.starProjection v) =
        (v - U.starProjection v) + V.starProjection v := by abel
    have h1 : ⟪w, v - U.starProjection v⟫_𝕜 = 0 :=
      (mem_orthogonal U _).mp (U.sub_starProjection_mem_orthogonal v) w hw.1
    have h2 : ⟪w, V.starProjection v⟫_𝕜 = 0 :=
      inner_eq_zero_symm.mp
        ((mem_orthogonal V _).mp hw.2 (V.starProjection v) (V.starProjection_apply_mem v))
    rw [hsplit, inner_add_right, h1, h2, add_zero]

/-- For any two submodules $A, B \subseteq E$ of a finite-dimensional real or complex inner product
space, the reduced alternating projection operator $P_A P_B - P_{A \cap B}$ has operator norm
strictly less than $1$. -/
theorem norm_comp_starProjection_sub_inf_lt_one (A B : Submodule 𝕜 E) :
    ‖A.starProjection ∘L B.starProjection - (A ⊓ B).starProjection‖ < 1 := by
  set M := A ⊓ B
  have hA₀ : (A ⊓ Mᗮ).starProjection = A.starProjection - M.starProjection :=
    starProjection_inf_orthogonal_eq_sub A M inf_le_left
  have hB₀ : (B ⊓ Mᗮ).starProjection = B.starProjection - M.starProjection :=
    starProjection_inf_orthogonal_eq_sub B M inf_le_right
  have hcomp : (A ⊓ Mᗮ).starProjection ∘L (B ⊓ Mᗮ).starProjection =
      A.starProjection ∘L B.starProjection - M.starProjection := by
    ext v
    have hv := M.starProjection_apply_mem v
    have hBM : B.starProjection (M.starProjection v) = M.starProjection v :=
      B.starProjection_eq_self_iff.mpr hv.2
    have hAM : A.starProjection (M.starProjection v) = M.starProjection v :=
      A.starProjection_eq_self_iff.mpr hv.1
    have hMB : M.starProjection (B.starProjection v) = M.starProjection v := by
      apply ext_inner_right 𝕜
      intro w
      have hw := M.starProjection_apply_mem w
      rw [M.inner_starProjection_left_eq_right, B.inner_starProjection_left_eq_right,
        B.starProjection_eq_self_iff.mpr hw.2, ← M.inner_starProjection_left_eq_right]
    have hMM : M.starProjection (M.starProjection v) = M.starProjection v :=
      M.starProjection_eq_self_iff.mpr hv
    simp [hA₀, hB₀, hAM, hMB, hMM]
  have hdisj : (A ⊓ Mᗮ) ⊓ (B ⊓ Mᗮ) = ⊥ := by
    ext v
    simp only [mem_inf, mem_bot]
    refine ⟨fun ⟨⟨hvA, hvM⟩, ⟨hvB, _⟩⟩ ↦ ?_, fun hv ↦ by subst hv; simp⟩
    have hv_in : v ∈ M ⊓ Mᗮ := ⟨⟨hvA, hvB⟩, hvM⟩
    simpa [M.orthogonal_disjoint.eq_bot] using hv_in
  rw [← hcomp]
  exact norm_comp_starProjection_lt_one (A ⊓ Mᗮ) (B ⊓ Mᗮ) hdisj

/-- In a finite-dimensional real or complex inner product space, for any submodules $A, B$ and
$x \in A$, the alternating orthogonal-complement series converges unconditionally to
$-P_{(A \cap B)^\perp} x$. -/
theorem hasSum_alternatingComplementTerm (A B : Submodule 𝕜 E) {x : E} (hx : x ∈ A) :
    HasSum (A.alternatingComplementTerm B x) (-(A ⊓ B)ᗮ.starProjection x) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  exact hasSum_alternatingComplementTerm_of_norm_lt_one A B
    (norm_comp_starProjection_sub_inf_lt_one A B) hx

/-- In a finite-dimensional real or complex inner product space, for any submodules $A, B$ and
$x \in A$, $P_{(A \cap B)^\perp} x = -\sum_{k=0}^\infty a_k$. -/
theorem starProjection_orthogonal_inf_eq_neg_tsum (A B : Submodule 𝕜 E) {x : E} (hx : x ∈ A) :
    (A ⊓ B)ᗮ.starProjection x = -∑' k, A.alternatingComplementTerm B x k := by
  rw [(hasSum_alternatingComplementTerm A B hx).tsum_eq, neg_neg]

end FiniteDimensionalProjectionProduct

/-! ### Nontrivial complex two-dimensional witnesses -/

section ComplexWitnesses

/-- The first complex coordinate line $\mathbb{C} e_0$ in $\mathbb{C}^2$. -/
noncomputable def complexAxisZero : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

/-- Definitional equality for `Submodule.complexAxisZero`. -/
theorem complexAxisZero_def :
    complexAxisZero = ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := rfl

/-- The complex diagonal line $\mathbb{C}(e_0 + e_1)$ in $\mathbb{C}^2$. -/
noncomputable def complexDiagonal : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ℂ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) + EuclideanSpace.single (1 : Fin 2) (1 : ℂ))

/-- Definitional equality for `Submodule.complexDiagonal`. -/
theorem complexDiagonal_def :
    complexDiagonal =
      ℂ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := rfl

/-- The coordinate line $\mathbb{C} e_0$ is nontrivial. -/
theorem complexAxisZero_ne_bot : complexAxisZero ≠ ⊥ := by
  intro h
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ complexAxisZero :=
    subset_span (Set.mem_singleton _)
  rw [h, mem_bot] at hmem
  have h0 := congr_fun (congr_arg WithLp.ofLp hmem) 0
  simp at h0

/-- The coordinate line $\mathbb{C} e_0$ and diagonal $\mathbb{C}(e_0 + e_1)$ intersect trivially
in $\mathbb{C}^2$. -/
theorem complexAxisZero_inf_complexDiagonal :
    complexAxisZero ⊓ complexDiagonal = ⊥ := by
  ext v
  simp only [mem_inf, mem_bot, complexAxisZero_def, complexDiagonal_def, mem_span_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp (ha.trans hb.symm)) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp (ha.trans hb.symm)) 1
    simp at h0 h1
    subst ha
    have ha0 : a = 0 := h0.trans h1.symm
    simp [ha0]
  · intro hv
    subst hv
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- Positive non-vacuity witness: the projection product $P_{\mathbb{C} e_0}
P_{\mathbb{C}(e_0+e_1)}$ has operator norm strictly less than $1$. -/
theorem norm_comp_starProjection_complexAxisZero_complexDiagonal_lt_one :
    ‖complexAxisZero.starProjection ∘L complexDiagonal.starProjection‖ < 1 :=
  norm_comp_starProjection_lt_one complexAxisZero complexDiagonal
    complexAxisZero_inf_complexDiagonal

/-- The projection product $P_{\mathbb{C} e_0} P_{\mathbb{C}(e_0+e_1)}$ is nonzero, showing that
the strict contraction is genuinely non-orthogonal. -/
theorem comp_starProjection_complexAxisZero_complexDiagonal_ne_zero :
    complexAxisZero.starProjection ∘L complexDiagonal.starProjection ≠ 0 := by
  intro h
  let d : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) + EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hd_mem : d ∈ complexDiagonal := subset_span (Set.mem_singleton d)
  have hval : complexAxisZero.starProjection (complexDiagonal.starProjection d) = 0 := by
    have := DFunLike.congr_fun h d
    simpa [comp_apply] using this
  rw [complexDiagonal.starProjection_eq_self_iff.mpr hd_mem] at hval
  have hproj : complexAxisZero.starProjection d = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
    refine eq_starProjection_of_mem_orthogonal (subset_span (Set.mem_singleton _)) ?_
    rw [complexAxisZero_def, mem_orthogonal_singleton_iff_inner_right]
    simp [d, EuclideanSpace.inner_single_left]
  rw [hproj] at hval
  have h0 := congr_fun (congr_arg WithLp.ofLp hval) 0
  simp at h0

/-- Positive non-vacuity witness for the projection-product Neumann series on $\mathbb{C}^2$. -/
theorem hasSum_comp_starProjection_complexAxisZero_complexDiagonal :
    HasSum (fun k : ℕ ↦ (complexAxisZero.starProjection ∘L complexDiagonal.starProjection) ^ k)
      (Ring.inverse (1 - complexAxisZero.starProjection ∘L complexDiagonal.starProjection)) :=
  hasSum_comp_starProjection_pow complexAxisZero complexDiagonal
    complexAxisZero_inf_complexDiagonal

/-- Positive witness for the alternating orthogonal-complement series on $\mathbb{C}^2$ evaluated
at $e_0 \in \mathbb{C} e_0$. -/
theorem hasSum_alternatingComplementTerm_complexAxisZero_complexDiagonal :
    HasSum (complexAxisZero.alternatingComplementTerm complexDiagonal
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))
      (-(complexAxisZero ⊓ complexDiagonal)ᗮ.starProjection
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) :=
  hasSum_alternatingComplementTerm complexAxisZero complexDiagonal
    (subset_span (Set.mem_singleton _))

/-- Negative witness: for $L_1 = L_2 = \mathbb{C} e_0 \neq \{0\}$, the operator norm of
$P_{L_1} P_{L_1}$ equals $1$. -/
theorem norm_comp_starProjection_complexAxisZero_self :
    ‖complexAxisZero.starProjection ∘L complexAxisZero.starProjection‖ = 1 := by
  have hidem : complexAxisZero.starProjection ∘L complexAxisZero.starProjection =
      complexAxisZero.starProjection :=
    complexAxisZero.isIdempotentElem_starProjection
  rw [hidem]
  refine le_antisymm complexAxisZero.starProjection_norm_le ?_
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have he₀_mem : e₀ ∈ complexAxisZero := subset_span (Set.mem_singleton e₀)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hle := le_opNorm complexAxisZero.starProjection e₀
  rw [complexAxisZero.starProjection_eq_self_iff.mpr he₀_mem, he₀_norm, mul_one] at hle
  exact hle

/-- Negative witness: for $L_1 = L_2 = \mathbb{C} e_0 \neq \{0\}$, $L_1 \cap L_2 \neq \{0\}$ and
$1 - P_{L_1} P_{L_1}$ is not invertible. -/
theorem not_isUnit_one_sub_comp_starProjection_complexAxisZero :
    ¬IsUnit (1 - complexAxisZero.starProjection ∘L complexAxisZero.starProjection) := by
  rintro ⟨u, hu⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have he₀_mem : e₀ ∈ complexAxisZero := subset_span (Set.mem_singleton e₀)
  have hP : complexAxisZero.starProjection e₀ = e₀ :=
    complexAxisZero.starProjection_eq_self_iff.mpr he₀_mem
  have hu_e₀ : (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₀ = 0 := by
    rw [hu]
    simp [hP]
  have hzero : e₀ = 0 := by
    have hmul :
        ((u⁻¹ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₀) = e₀ := by
      change ((u⁻¹ * u :
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₀ = e₀
      simp
    rw [hu_e₀, map_zero] at hmul
    exact hmul.symm
  have h0 := congr_fun (congr_arg WithLp.ofLp hzero) 0
  simp [e₀] at h0

end ComplexWitnesses

end Submodule
