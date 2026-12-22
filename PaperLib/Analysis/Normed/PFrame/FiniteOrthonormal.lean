module

public import PaperLib.Analysis.Normed.PFrame.Basic
public import PaperLib.Analysis.SchauderFrame.PFrame
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Finite $p$-Orthonormal Bases in Normed Spaces

This module defines finite $p$-orthonormal bases ($1 < p < \infty$) for normed spaces `X` over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ via their algebraic basis, biorthogonal coordinate
functional, unit-norm, and $\ell^p$-sum axioms (without presupposing an ambient isometric
equivalence with $\ell^p(\iota)$), establishes their coordinate expansion, Parseval $p$-frame
property, finite-dimensionality, completeness, minimal spanning/norm characterization, and
equivalence with `NormedSpace.IsPOrthonormalBasis`, and constructs canonical $p$-orthonormal bases
on $\ell^p(\iota)$ and $2$-orthonormal bases from finite Hilbert-space orthonormal bases.

## Main declarations

* `PaperLib.NormedSpace.IsFinitePOrthonormalBasis`,
  `PaperLib.NormedSpace.isFinitePOrthonormalBasis_def`,
  `PaperLib.NormedSpace.isFinitePOrthonormalBasis_iff`: definition and characterizations of a
  finite $p$-orthonormal basis $(\{f_j\}_{j \in \iota}, \{\tau_j\}_{j \in \iota})$.
* `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.mk'`: minimal constructor from span,
  biorthogonality, and the $\ell^p$-norm expansion identity.
* `PaperLib.NormedSpace.isFinitePOrthonormalBasis_iff_isPOrthonormalBasis`: equivalence on finite
  index types between `PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ` and
  `1 < p ∧ NormedSpace.IsPOrthonormalBasis 𝕜 (ENNReal.ofReal p) τ f`.
* `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.basis`,
  `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.sum_repr`,
  `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.norm_eq_sum_rpow`,
  `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.norm_rpow_eq_sum`,
  `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.isParsevalPFrame`,
  `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.finiteDimensional`,
  `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.finrank_eq_card`,
  `PaperLib.NormedSpace.IsFinitePOrthonormalBasis.completeSpace`: algebraic, analytic, and
  dimensional API.
* `PaperLib.NormedSpace.isFinitePOrthonormalBasis_piLp`,
  `PaperLib.InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis`: canonical
  $p$-orthonormal bases on $\ell^p(\iota)$ and finite-dimensional Hilbert spaces.
* `PaperLib.NormedSpace.isFinitePOrthonormalBasis_ell3_finThree`,
  `PaperLib.NormedSpace.not_isFinitePOrthonormalBasis_two_smul_euclideanTwo`: positive and negative
  carrier witnesses.

## References

- P. Casazza, O. Christensen, and D. T. Stoeva, *Frame expansions in separable Banach spaces*,
  J. Math. Anal. Appl. (2005), `doi:10.1016/j.jmaa.2005.02.015`.
- O. Christensen and D. T. Stoeva, *$p$-Frames in Separable Banach Spaces*, Adv. Comput. Math.
  18 (2003), no. 2–4, 117–126, `doi:10.1023/a:1021364413257`.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics 233, Springer, 2016, `doi:10.1007/978-3-319-31557-7`.
* K. Mahesh Krishna, *Functional Ghobber-Jaming Uncertainty Principle*, arXiv:2306.01014 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace

namespace PaperLib.NormedSpace

open _root_.NormedSpace

section Definitions

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι]
  [DecidableEq ι]

/-- A pair `(f, τ)` of continuous linear functionals `f : ι → StrongDual 𝕜 X` and vectors
`τ : ι → X` is a finite **$p$-orthonormal basis** (`1 < p < ∞`) for `X` if `τ` is a basis of `X`
with associated coordinate functionals `f`, every `f j` and `τ j` has norm `1`, and
`‖∑ j, a j • τ j‖ = (∑ j, ‖a j‖ ^ p) ^ (1 / p)` for every `a : ι → 𝕜`. -/
def IsFinitePOrthonormalBasis (p : ℝ) (f : ι → StrongDual 𝕜 X) (τ : ι → X) : Prop :=
  1 < p ∧
  LinearIndependent 𝕜 τ ∧
  Submodule.span 𝕜 (Set.range τ) = ⊤ ∧
  (∀ j k : ι, f j (τ k) = if j = k then 1 else 0) ∧
  (∀ j : ι, ‖f j‖ = 1 ∧ ‖τ j‖ = 1) ∧
  (∀ a : ι → 𝕜, ‖∑ j : ι, a j • τ j‖ = (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p))

/-- Definitional unfolding of `IsFinitePOrthonormalBasis`. -/
lemma isFinitePOrthonormalBasis_def (p : ℝ) (f : ι → StrongDual 𝕜 X) (τ : ι → X) :
    IsFinitePOrthonormalBasis p f τ =
      (1 < p ∧
      LinearIndependent 𝕜 τ ∧
      Submodule.span 𝕜 (Set.range τ) = ⊤ ∧
      (∀ j k : ι, f j (τ k) = if j = k then 1 else 0) ∧
      (∀ j : ι, ‖f j‖ = 1 ∧ ‖τ j‖ = 1) ∧
      (∀ a : ι → 𝕜, ‖∑ j : ι, a j • τ j‖ = (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p))) := by
  rw [IsFinitePOrthonormalBasis]

/-- Characterization of `IsFinitePOrthonormalBasis`. -/
lemma isFinitePOrthonormalBasis_iff (p : ℝ) (f : ι → StrongDual 𝕜 X) (τ : ι → X) :
    IsFinitePOrthonormalBasis p f τ ↔
      1 < p ∧
      LinearIndependent 𝕜 τ ∧
      Submodule.span 𝕜 (Set.range τ) = ⊤ ∧
      (∀ j k : ι, f j (τ k) = if j = k then 1 else 0) ∧
      (∀ j : ι, ‖f j‖ = 1 ∧ ‖τ j‖ = 1) ∧
      (∀ a : ι → 𝕜, ‖∑ j : ι, a j • τ j‖ = (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p)) := by
  rw [isFinitePOrthonormalBasis_def]

end Definitions

section BasicProperties

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι]
  [DecidableEq ι] {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}

private lemma sum_repr_of_span_biorthogonal
    (hspan : Submodule.span 𝕜 (Set.range τ) = ⊤)
    (hbio : ∀ j k : ι, f j (τ k) = if j = k then 1 else 0) (x : X) :
    ∑ j : ι, f j x • τ j = x := by
  have hx : x ∈ Submodule.span 𝕜 (Set.range τ) := hspan ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ ?_) ?_ (fun y z _ _ hy hz ↦ ?_)
    (fun c y _ hy ↦ ?_) hx
  · obtain ⟨k, rfl⟩ := hy
    have hterm : (fun j : ι ↦ f j (τ k) • τ j) = fun j : ι ↦ if j = k then τ k else 0 := by
      ext j
      rw [hbio]
      split_ifs with h
      · subst h; simp
      · simp
    rw [hterm, Finset.sum_ite_eq' Finset.univ k (fun _ ↦ τ k)]
    simp
  · simp
  · simp only [map_add, add_smul, Finset.sum_add_distrib, hy, hz]
  · calc
      ∑ j : ι, f j (c • y) • τ j
        = ∑ j : ι, c • (f j y • τ j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, smul_eq_mul, smul_smul]
      _ = c • ∑ j : ι, f j y • τ j := Finset.smul_sum.symm
      _ = c • y := by rw [hy]

/-- The exponent of a finite $p$-orthonormal basis satisfies `1 < p`. -/
lemma IsFinitePOrthonormalBasis.one_lt (hfτ : IsFinitePOrthonormalBasis p f τ) : 1 < p :=
  (isFinitePOrthonormalBasis_iff p f τ).mp hfτ |>.1

/-- The exponent of a finite $p$-orthonormal basis is strictly positive. -/
lemma IsFinitePOrthonormalBasis.pos (hfτ : IsFinitePOrthonormalBasis p f τ) : 0 < p :=
  lt_trans zero_lt_one hfτ.one_lt

/-- The primal vectors of a finite $p$-orthonormal basis are linearly independent. -/
lemma IsFinitePOrthonormalBasis.linearIndependent (hfτ : IsFinitePOrthonormalBasis p f τ) :
    LinearIndependent 𝕜 τ :=
  (isFinitePOrthonormalBasis_iff p f τ).mp hfτ |>.2.1

/-- The primal vectors of a finite $p$-orthonormal basis span `X`. -/
lemma IsFinitePOrthonormalBasis.span_eq (hfτ : IsFinitePOrthonormalBasis p f τ) :
    Submodule.span 𝕜 (Set.range τ) = ⊤ :=
  (isFinitePOrthonormalBasis_iff p f τ).mp hfτ |>.2.2.1

/-- Biorthogonality `f j (τ k) = δ_{j,k}` for a finite $p$-orthonormal basis. -/
lemma IsFinitePOrthonormalBasis.apply_basis (hfτ : IsFinitePOrthonormalBasis p f τ) (j k : ι) :
    f j (τ k) = if j = k then 1 else 0 :=
  ((isFinitePOrthonormalBasis_iff p f τ).mp hfτ |>.2.2.2.1) j k

/-- Diagonal biorthogonality `f j (τ j) = 1`. -/
lemma IsFinitePOrthonormalBasis.apply_basis_self (hfτ : IsFinitePOrthonormalBasis p f τ) (j : ι) :
    f j (τ j) = 1 := by simp [hfτ.apply_basis]

/-- Off-diagonal biorthogonality `f j (τ k) = 0` for `j ≠ k`. -/
lemma IsFinitePOrthonormalBasis.apply_basis_ne (hfτ : IsFinitePOrthonormalBasis p f τ) {j k : ι}
    (hjk : j ≠ k) : f j (τ k) = 0 := by simp [hfτ.apply_basis, hjk]

/-- Applying `f k` to a finite linear combination `∑ j, c j • τ j` extracts `c k`. -/
lemma IsFinitePOrthonormalBasis.apply_sum_smul (hfτ : IsFinitePOrthonormalBasis p f τ)
    (c : ι → 𝕜) (k : ι) :
    f k (∑ j : ι, c j • τ j) = c k := by
  rw [map_sum]
  have hterm : (fun j : ι ↦ f k (c j • τ j)) = fun j : ι ↦ if j = k then c k else 0 := by
    ext j
    rw [map_smul, smul_eq_mul, hfτ.apply_basis]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [hterm, Finset.sum_ite_eq' Finset.univ k (fun _ ↦ c k)]
  simp

/-- Every coordinate functional of a finite $p$-orthonormal basis has operator norm `1`. -/
lemma IsFinitePOrthonormalBasis.norm_dual (hfτ : IsFinitePOrthonormalBasis p f τ) (j : ι) :
    ‖f j‖ = 1 :=
  (((isFinitePOrthonormalBasis_iff p f τ).mp hfτ |>.2.2.2.2.1) j).1

/-- Every primal basis vector of a finite $p$-orthonormal basis has norm `1`. -/
lemma IsFinitePOrthonormalBasis.norm_vec (hfτ : IsFinitePOrthonormalBasis p f τ) (j : ι) :
    ‖τ j‖ = 1 :=
  (((isFinitePOrthonormalBasis_iff p f τ).mp hfτ |>.2.2.2.2.1) j).2

/-- The $\ell^p$ norm formula for finite linear combinations of a $p$-orthonormal basis. -/
lemma IsFinitePOrthonormalBasis.norm_sum_smul (hfτ : IsFinitePOrthonormalBasis p f τ) (a : ι → 𝕜) :
    ‖∑ j : ι, a j • τ j‖ = (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p) :=
  ((isFinitePOrthonormalBasis_iff p f τ).mp hfτ |>.2.2.2.2.2) a

/-- The `Module.Basis` associated to a finite $p$-orthonormal basis. -/
def IsFinitePOrthonormalBasis.basis (hfτ : IsFinitePOrthonormalBasis p f τ) :
    Module.Basis ι 𝕜 X :=
  Module.Basis.mk hfτ.linearIndependent (le_of_eq hfτ.span_eq.symm)

/-- Definitional unfolding of `IsFinitePOrthonormalBasis.basis`. -/
lemma IsFinitePOrthonormalBasis.basis_def (hfτ : IsFinitePOrthonormalBasis p f τ) :
    hfτ.basis = Module.Basis.mk hfτ.linearIndependent (le_of_eq hfτ.span_eq.symm) := by
  rw [basis]

/-- The `j`-th vector of `hfτ.basis` is `τ j`. -/
@[simp]
lemma IsFinitePOrthonormalBasis.basis_apply (hfτ : IsFinitePOrthonormalBasis p f τ) (j : ι) :
    hfτ.basis j = τ j := by
  rw [hfτ.basis_def, Module.Basis.mk_apply]

/-- Every vector `x : X` expands as `∑ j, f j x • τ j`. -/
theorem IsFinitePOrthonormalBasis.sum_repr (hfτ : IsFinitePOrthonormalBasis p f τ) (x : X) :
    ∑ j : ι, f j x • τ j = x :=
  sum_repr_of_span_biorthogonal hfτ.span_eq hfτ.apply_basis x

/-- The `j`-th coordinate of `x` in `hfτ.basis` is `f j x`. -/
@[simp]
lemma IsFinitePOrthonormalBasis.basis_repr_apply (hfτ : IsFinitePOrthonormalBasis p f τ)
    (x : X) (j : ι) :
    hfτ.basis.repr x j = f j x := by
  have h1 : ∑ k : ι, hfτ.basis.repr x k • τ k = x := by
    simpa only [hfτ.basis_apply] using hfτ.basis.sum_repr x
  calc
    hfτ.basis.repr x j = f j (∑ k : ι, hfτ.basis.repr x k • τ k) :=
      (hfτ.apply_sum_smul (fun k ↦ hfτ.basis.repr x k) j).symm
    _ = f j x := by rw [h1]

/-- For every `x : X`, `‖x‖ = (∑ j, ‖f j x‖ ^ p) ^ (1 / p)`. -/
theorem IsFinitePOrthonormalBasis.norm_eq_sum_rpow (hfτ : IsFinitePOrthonormalBasis p f τ) (x : X) :
    ‖x‖ = (∑ j : ι, ‖f j x‖ ^ p) ^ (1 / p) := by
  calc
    ‖x‖ = ‖∑ j : ι, f j x • τ j‖ := by rw [hfτ.sum_repr]
    _ = (∑ j : ι, ‖f j x‖ ^ p) ^ (1 / p) := hfτ.norm_sum_smul (fun j ↦ f j x)

/-- For every `x : X`, `‖x‖ ^ p = ∑ j, ‖f j x‖ ^ p`. -/
theorem IsFinitePOrthonormalBasis.norm_rpow_eq_sum (hfτ : IsFinitePOrthonormalBasis p f τ) (x : X) :
    ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p := by
  rw [hfτ.norm_eq_sum_rpow x, ← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ by positivity),
    one_div_mul_cancel hfτ.pos.ne', Real.rpow_one]

/-- The coordinate functionals of a finite $p$-orthonormal basis form a Parseval $p$-frame
for `X`. -/
theorem IsFinitePOrthonormalBasis.isParsevalPFrame (hfτ : IsFinitePOrthonormalBasis p f τ) :
    IsParsevalPFrame p f :=
  isParsevalPFrame_iff p f |>.mpr ⟨hfτ.one_lt.le, hfτ.norm_rpow_eq_sum⟩

/-- A normed space admitting a finite $p$-orthonormal basis is finite-dimensional. -/
theorem IsFinitePOrthonormalBasis.finiteDimensional (hfτ : IsFinitePOrthonormalBasis p f τ) :
    FiniteDimensional 𝕜 X :=
  Module.Finite.of_basis hfτ.basis

/-- The dimension of a space with an `ι`-indexed $p$-orthonormal basis equals `Fintype.card ι`. -/
theorem IsFinitePOrthonormalBasis.finrank_eq_card (hfτ : IsFinitePOrthonormalBasis p f τ) :
    Module.finrank 𝕜 X = Fintype.card ι :=
  Module.finrank_eq_card_basis hfτ.basis

/-- Every normed space admitting a finite $p$-orthonormal basis is complete (a Banach space). -/
theorem IsFinitePOrthonormalBasis.completeSpace (hfτ : IsFinitePOrthonormalBasis p f τ) :
    CompleteSpace X := by
  have : FiniteDimensional 𝕜 X := hfτ.finiteDimensional
  exact FiniteDimensional.completeSpace 𝕜 X

/-- Minimal constructor for `IsFinitePOrthonormalBasis`: linear independence and unit norms of
both `τ j` and `f j` follow automatically from spanning, biorthogonality, and the $\ell^p$-norm
expansion identity. -/
theorem IsFinitePOrthonormalBasis.mk' {p : ℝ} (hp : 1 < p)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hspan : Submodule.span 𝕜 (Set.range τ) = ⊤)
    (hbio : ∀ j k : ι, f j (τ k) = if j = k then 1 else 0)
    (hnorm : ∀ a : ι → 𝕜, ‖∑ j : ι, a j • τ j‖ = (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p)) :
    IsFinitePOrthonormalBasis p f τ := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hli : LinearIndependent 𝕜 τ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h0 : (∑ k : ι, ‖a k‖ ^ p) ^ (1 / p) = 0 := by
      rw [← hnorm a, ha, norm_zero]
    have hsum0 : ∑ k : ι, ‖a k‖ ^ p = 0 := by
      calc
        ∑ k : ι, ‖a k‖ ^ p = ((∑ k : ι, ‖a k‖ ^ p) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ by positivity),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ = 0 ^ p := by rw [h0]
        _ = 0 := Real.zero_rpow hp_pos.ne'
    have hj0 : ‖a j‖ ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp hsum0 j (Finset.mem_univ j)
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (a j)) hp_pos.ne').mp hj0)
  have hτ_norm : ∀ j : ι, ‖τ j‖ = 1 := fun j ↦ by
    let a : ι → 𝕜 := fun k ↦ if k = j then 1 else 0
    have hsum_vec : ∑ k : ι, a k • τ k = τ j := by
      have hterm : (fun k : ι ↦ a k • τ k) = fun k : ι ↦ if k = j then τ j else 0 := by
        ext k
        dsimp [a]
        split_ifs with h
        · subst h; simp
        · simp
      rw [hterm, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ τ j)]
      simp
    have hsum_norm : ∑ k : ι, ‖a k‖ ^ p = 1 := by
      have hterm : (fun k : ι ↦ ‖a k‖ ^ p) = fun k : ι ↦ if k = j then (1 : ℝ) else 0 := by
        ext k; dsimp [a]; split_ifs <;> simp [Real.zero_rpow hp_pos.ne']
      rw [hterm, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ (1 : ℝ))]
      simp
    have hj := hnorm a
    rw [hsum_vec, hsum_norm, Real.one_rpow] at hj
    exact hj
  have hsum_repr : ∀ x : X, ∑ j : ι, f j x • τ j = x :=
    sum_repr_of_span_biorthogonal hspan hbio
  have hf_norm : ∀ j : ι, ‖f j‖ = 1 := fun j ↦ by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      have hpow : ‖f j x‖ ^ p ≤ ‖x‖ ^ p := by
        have hx_norm : ‖x‖ ^ p = ∑ k : ι, ‖f k x‖ ^ p := by
          calc
            ‖x‖ ^ p = ‖∑ k : ι, f k x • τ k‖ ^ p := by rw [hsum_repr x]
            _ = ((∑ k : ι, ‖f k x‖ ^ p) ^ (1 / p)) ^ p := by rw [hnorm]
            _ = ∑ k : ι, ‖f k x‖ ^ p := by
              rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ by positivity),
                one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        rw [hx_norm]
        exact Finset.single_le_sum (f := fun k : ι ↦ ‖f k x‖ ^ p)
          (fun k _ ↦ Real.rpow_nonneg (norm_nonneg (f k x)) p) (Finset.mem_univ j)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).mp hpow
    · have h1 : (1 : ℝ) = ‖f j (τ j)‖ := by simp [hbio j j]
      calc
        (1 : ℝ) = ‖f j (τ j)‖ := h1
        _ ≤ ‖f j‖ * ‖τ j‖ := (f j).le_opNorm (τ j)
        _ = ‖f j‖ := by rw [hτ_norm j, mul_one]
  exact (isFinitePOrthonormalBasis_iff p f τ).mpr
    ⟨hp, hli, hspan, hbio, fun j ↦ ⟨hf_norm j, hτ_norm j⟩, hnorm⟩

/-- On a finite index type `ι`, `(f, τ)` is a finite $p$-orthonormal basis for `X` if and only if
`1 < p` and `(τ, f)` is an isometric $\ell^p(\iota)$ synthesis basis
`NormedSpace.IsPOrthonormalBasis 𝕜 (ENNReal.ofReal p) τ f`. -/
theorem isFinitePOrthonormalBasis_iff_isPOrthonormalBasis
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (f : ι → StrongDual 𝕜 X) (τ : ι → X) :
    IsFinitePOrthonormalBasis p f τ ↔
      1 < p ∧ IsPOrthonormalBasis 𝕜 (ENNReal.ofReal p) τ f := by
  constructor
  · intro hfτ
    have hp : 1 < p := hfτ.one_lt
    have hp_pos : 0 < p := hfτ.pos
    have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
    have hmem : ∀ a : ι → 𝕜, Memℓp a (ENNReal.ofReal p) := fun a ↦
      memℓp_gen (hasSum_fintype fun i : ι ↦ ‖a i‖ ^ (ENNReal.ofReal p).toReal).summable
    let Θ : X ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal p) :=
      { toFun := fun x ↦ ⟨fun i ↦ f i x, hmem fun i ↦ f i x⟩
        invFun := fun c ↦ ∑ i : ι, c i • τ i
        map_add' := fun x y ↦ by ext i; exact map_add (f i) x y
        map_smul' := fun r x ↦ by ext i; exact map_smul (f i) r x
        left_inv := fun x ↦ hfτ.sum_repr x
        right_inv := fun c ↦ by
          ext i
          exact hfτ.apply_sum_smul (fun j ↦ c j) i
        norm_map' := fun x ↦ by
          rw [lp.norm_eq_tsum_rpow (by rw [hp_toReal]; exact hp_pos), tsum_fintype, hp_toReal]
          exact (hfτ.norm_eq_sum_rpow x).symm }
    refine ⟨hp, isPOrthonormalBasis_iff.mpr ⟨Θ, fun _ _ ↦ rfl, fun c ↦ ?_⟩⟩
    exact hasSum_fintype fun i : ι ↦ c i • τ i
  · rintro ⟨hp, hpo⟩
    have hp_pos : 0 < p := lt_trans zero_lt_one hp
    have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
    have hbio : ∀ j k : ι, f j (τ k) = if j = k then 1 else 0 := hpo.biorthogonal
    obtain ⟨Θ, _, hsyn⟩ := isPOrthonormalBasis_iff.mp hpo
    have hspan : Submodule.span 𝕜 (Set.range τ) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : ∑ i : ι, (Θ x) i • τ i = x := by
        have h1 := (hsyn (Θ x)).unique (hasSum_fintype fun i : ι ↦ (Θ x) i • τ i)
        simpa only [Θ.symm_apply_apply] using h1.symm
      rw [← hx]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hnorm : ∀ a : ι → 𝕜, ‖∑ j : ι, a j • τ j‖ = (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p) := fun a ↦ by
      let c : lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal p) :=
        ⟨a, memℓp_gen (hasSum_fintype fun i : ι ↦ ‖a i‖ ^ (ENNReal.ofReal p).toReal).summable⟩
      have hsymm : Θ.symm c = ∑ j : ι, a j • τ j :=
        (hsyn c).unique (hasSum_fintype fun j : ι ↦ a j • τ j)
      calc
        ‖∑ j : ι, a j • τ j‖ = ‖Θ.symm c‖ := by rw [hsymm]
        _ = ‖c‖ := Θ.symm.norm_map c
        _ = (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p) := by
          rw [lp.norm_eq_tsum_rpow (by rw [hp_toReal]; exact hp_pos), tsum_fintype, hp_toReal]
          rfl
    exact IsFinitePOrthonormalBasis.mk' hp hspan hbio hnorm

end BasicProperties

section CanonicalExamples

/-- The canonical coordinate pair `(PiLp.proj (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜),
PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι)` is a finite $p$-orthonormal basis for
`PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)` whenever `1 < p`. -/
theorem isFinitePOrthonormalBasis_piLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsFinitePOrthonormalBasis p
      (PiLp.proj (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜))
      (PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hspan : Submodule.span 𝕜 (Set.range (PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι)) = ⊤ :=
    (PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι).span_eq
  have hbio : ∀ j k : ι,
      PiLp.proj (𝕜 := 𝕜) (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) j
        (PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι k) = if j = k then 1 else 0 := by
    intro j k
    simp only [PiLp.proj_apply, PiLp.basisFun_apply, PiLp.single_apply]
  have hnorm : ∀ a : ι → 𝕜, ‖∑ j : ι, a j • PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι j‖ =
      (∑ j : ι, ‖a j‖ ^ p) ^ (1 / p) := by
    intro a
    have htoLp : ∑ j : ι, a j • PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι j =
        WithLp.toLp (ENNReal.ofReal p) a := by
      simpa only [PiLp.basisFun_repr, WithLp.ofLp_toLp] using
        (PiLp.basisFun (ENNReal.ofReal p) 𝕜 ι).sum_repr (WithLp.toLp (ENNReal.ofReal p) a)
    rw [htoLp, PiLp.norm_eq_sum (by rw [hp_toReal]; exact hp_pos), hp_toReal]
  exact IsFinitePOrthonormalBasis.mk' hp hspan hbio hnorm

end CanonicalExamples

section Witnesses

/-- Positive witness: the canonical coordinate pair on `ℓ^3(Fin 3)` is a finite
$3$-orthonormal basis. -/
theorem isFinitePOrthonormalBasis_ell3_finThree :
    ∃ (p : ℝ) (_ : Fact (1 ≤ ENNReal.ofReal p)),
      IsFinitePOrthonormalBasis p
        (PiLp.proj (ENNReal.ofReal p) (fun _ : Fin 3 ↦ ℝ))
        (PiLp.basisFun (ENNReal.ofReal p) ℝ (Fin 3)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  exact ⟨3, inferInstance, isFinitePOrthonormalBasis_piLp (by norm_num) ℝ (Fin 3)⟩

/-- Negative witness: doubling the standard basis of `EuclideanSpace ℝ (Fin 2)` violates unit
norm and is not a finite $2$-orthonormal basis. -/
theorem not_isFinitePOrthonormalBasis_two_smul_euclideanTwo :
    ¬ IsFinitePOrthonormalBasis (2 : ℝ)
      (orthonormalBasisDual (EuclideanSpace.basisFun (Fin 2) ℝ))
      (fun j : Fin 2 ↦ (2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  intro h
  have h1 := h.norm_vec 0
  rw [norm_smul, Real.norm_ofNat, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0,
    mul_one] at h1
  norm_num at h1

end Witnesses

end PaperLib.NormedSpace

namespace PaperLib.InnerProductSpace

/-- Every finite orthonormal basis `b : OrthonormalBasis ι 𝕜 H` of a Hilbert space induces a
finite $2$-orthonormal basis `(PaperLib.NormedSpace.orthonormalBasisDual b, b)` for `H`. -/
theorem isFinitePOrthonormalBasis_orthonormalBasis {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 H) :
    PaperLib.NormedSpace.IsFinitePOrthonormalBasis 2
      (PaperLib.NormedSpace.orthonormalBasisDual b) b := by
  have hspan : Submodule.span 𝕜 (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr' x]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hbio : ∀ j k : ι, PaperLib.NormedSpace.orthonormalBasisDual b j (b k) =
      if j = k then 1 else 0 := by
    intro j k
    rw [PaperLib.NormedSpace.orthonormalBasisDual_apply]
    exact orthonormal_iff_ite.mp b.orthonormal j k
  have hnorm : ∀ a : ι → 𝕜, ‖∑ j : ι, a j • b j‖ =
      (∑ j : ι, ‖a j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro a
    have hrepr : b.repr (∑ j : ι, a j • b j) = WithLp.toLp 2 a := by
      ext k
      rw [b.repr_apply_apply, inner_sum]
      have hterm : (fun j : ι ↦ ⟪b k, a j • b j⟫_𝕜) =
          fun j : ι ↦ if j = k then a k else 0 := by
        ext j
        rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k j]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      rw [hterm, Finset.sum_ite_eq' Finset.univ k (fun _ ↦ a k)]
      simp
    rw [← b.repr.norm_map, hrepr]
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [PiLp.norm_eq_sum h2]
    simp
  exact PaperLib.NormedSpace.IsFinitePOrthonormalBasis.mk' one_lt_two hspan hbio hnorm

end PaperLib.InnerProductSpace
