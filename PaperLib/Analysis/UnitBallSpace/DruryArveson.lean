module

public import PaperLib.Analysis.UnitBallSpace.Multiplier
public import PaperLib.Analysis.UnitBallSpace.Parseval
public import PaperLib.Analysis.UnitBallSpace.RadialDerivative
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The Drury–Arveson Space on the Complex Unit Ball

Formalizes the Drury–Arveson space $H^2_n$ on the open Euclidean unit ball
$\mathbb{B}_n \subset \mathbb{C}^n$ (`Complex.DruryArvesonSpace`):

1. **Combinatorial weights and multinomial kernel expansion**: defines
   `Complex.druryArvesonWeight n α = (\prod_{j=1}^n \alpha_j!) / (|\alpha|!)`, proves the exact
   degree-$d$ multinomial identity `Complex.sum_multinomial_monomial_mul_conj`, and deduces the
   unconditional reproducing-kernel series `Complex.hasSum_monomial_div_druryArvesonWeight` and
   its diagonal specialization `Complex.hasSum_norm_monomial_sq_div_druryArvesonWeight`.
2. **Hilbert space structure and Taylor realization**: defines `Complex.DruryArvesonSpace n`
   wrapping $\ell^2(\mathbb{N}^n, \mathbb{C})$, equips it with `AddCommGroup`, `Module ℂ`,
   `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`, and the linear isometry
   `Complex.DruryArvesonSpace.toLpEquiv`, constructs the holomorphic representative
   `Complex.DruryArvesonSpace.evalFun`, establishes `differentiableOn_evalFun`, `hasSum_evalFun`,
   `ballTaylorCoeff_evalFun`, `norm_sq_eq_tsum`, `inner_eq_tsum`, `norm_evalFun_le`,
   reconstruction constructors `ofTaylor` and `mkOfDifferentiableOn`, and the membership
   criterion `Complex.mem_druryArvesonSpace_iff`.
3. **RKHS instance, exact Szegő kernel, monomials, and multiplier witness**: equips
   `DruryArvesonSpace n` with `RKHS ℂ (DruryArvesonSpace n) (unitBall n) ℂ`, proves the exact
   reproducing kernel formulas `kerFun_apply_eval`, `kernel_apply_one`, and `norm_kerFun_eq`,
   constructs `constOne` and `monomial`, shows coordinate multipliers `z ↦ z_j` are contractions
   of operator norm `1`, and verifies a concrete non-vacuity witness on `DruryArvesonSpace 2`.

## Main declarations

* `Complex.druryArvesonWeight`, `Complex.druryArvesonWeight_def`, `Complex.druryArvesonWeight_pos`,
  `Complex.druryArvesonWeight_le_one`, `Complex.druryArvesonWeight_zero`,
  `Complex.druryArvesonWeight_single`, `Complex.sum_multinomial_monomial_mul_conj`,
  `Complex.hasSum_monomial_div_druryArvesonWeight`,
  `Complex.hasSum_norm_monomial_sq_div_druryArvesonWeight`.
* `Complex.DruryArvesonSpace`, `Complex.DruryArvesonSpace.toLpEquiv`,
  `Complex.DruryArvesonSpace.evalFun`, `Complex.DruryArvesonSpace.evalFun_def`,
  `Complex.DruryArvesonSpace.differentiableOn_evalFun`,
  `Complex.DruryArvesonSpace.hasSum_evalFun`, `Complex.DruryArvesonSpace.ballTaylorCoeff_evalFun`,
  `Complex.DruryArvesonSpace.norm_sq_eq_tsum`, `Complex.DruryArvesonSpace.inner_eq_tsum`,
  `Complex.DruryArvesonSpace.norm_evalFun_le`, `Complex.DruryArvesonSpace.ofTaylor`,
  `Complex.DruryArvesonSpace.mkOfDifferentiableOn`, `Complex.mem_druryArvesonSpace_iff`.
* `Complex.DruryArvesonSpace.instRKHS`, `Complex.DruryArvesonSpace.coe_apply`,
  `Complex.DruryArvesonSpace.ext_unitBall`, `Complex.DruryArvesonSpace.kerFun_apply_eval`,
  `Complex.DruryArvesonSpace.kernel_apply_one`, `Complex.DruryArvesonSpace.norm_kerFun_eq`,
  `Complex.DruryArvesonSpace.constOne`, `Complex.DruryArvesonSpace.monomial`,
  `Complex.DruryArvesonSpace.isMultiplier_coord`,
  `Complex.DruryArvesonSpace.opNorm_multiplierOp_coord_eq_one`,
  `Complex.DruryArvesonSpace.fin2_witness`.

## References

* Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu, *Roots and Logarithms of Multipliers*,
  arXiv:2405.14401 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate ENNReal Real lp

namespace Complex

/-! ### Drury–Arveson Weight and Multinomial Identities -/

section WeightAndMultinomial

/-- Combinatorial weight `w_α = (∏ j, α j !) / (∑ j, α j)!` of the Drury–Arveson space `H^2_n`. -/
noncomputable def druryArvesonWeight (n : ℕ) (α : Fin n → ℕ) : ℝ :=
  ((∏ j, (α j).factorial : ℕ) : ℝ) / (((∑ j, α j).factorial : ℕ) : ℝ)

/-- Definitional unfolding of `Complex.druryArvesonWeight`. -/
theorem druryArvesonWeight_def (n : ℕ) (α : Fin n → ℕ) :
    druryArvesonWeight n α =
      ((∏ j, (α j).factorial : ℕ) : ℝ) / (((∑ j, α j).factorial : ℕ) : ℝ) := by
  rw [druryArvesonWeight]

/-- Every Drury–Arveson combinatorial weight is strictly positive. -/
theorem druryArvesonWeight_pos (n : ℕ) (α : Fin n → ℕ) : 0 < druryArvesonWeight n α := by
  rw [druryArvesonWeight_def]
  exact div_pos (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)))
    (Nat.cast_pos.mpr (Nat.factorial_pos (∑ j, α j)))

/-- Every Drury–Arveson combinatorial weight satisfies `druryArvesonWeight n α ≤ 1`. -/
theorem druryArvesonWeight_le_one (n : ℕ) (α : Fin n → ℕ) : druryArvesonWeight n α ≤ 1 := by
  rw [druryArvesonWeight_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos (∑ j, α j)))]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.prod_factorial_dvd_factorial_sum Finset.univ α)

/-- At multi-index `0`, `druryArvesonWeight n 0 = 1`. -/
@[simp, grind =]
theorem druryArvesonWeight_zero (n : ℕ) : druryArvesonWeight n 0 = 1 := by
  simp [druryArvesonWeight_def]

/-- At any single-coordinate multi-index `Pi.single j 1`, `druryArvesonWeight` equals `1`. -/
theorem druryArvesonWeight_single (n : ℕ) (j : Fin n) :
    druryArvesonWeight n (Pi.single j 1) = 1 := by
  rw [druryArvesonWeight_def]
  have hsum : ∑ i : Fin n, (Pi.single j 1 : Fin n → ℕ) i = 1 := by simp
  have hprod : ∏ i : Fin n, ((Pi.single j 1 : Fin n → ℕ) i).factorial = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      by_cases hi : i = j
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
  rw [hsum, hprod]; simp

private lemma druryArvesonWeight_update_succ {n : ℕ} (j : Fin n) (α : Fin n → ℕ) :
    druryArvesonWeight n (Function.update α j (α j + 1)) =
      (((α j + 1 : ℕ) : ℝ) / (((∑ i, α i) + 1 : ℕ) : ℝ)) * druryArvesonWeight n α := by
  rw [druryArvesonWeight_def, druryArvesonWeight_def]
  have hsum : ∑ i : Fin n, Function.update α j (α j + 1) i = (∑ i, α i) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (Function.update α j (α j + 1)) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
    omega
  have hprod : ∏ i : Fin n, (Function.update α j (α j + 1) i).factorial =
      (α j + 1) * ∏ i, (α i).factorial := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (Function.update α j (α j + 1) i).factorial)
        (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (α i).factorial) (Finset.mem_univ j),
      Function.update_self, Nat.factorial_succ,
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
      mul_assoc]
  rw [hsum, hprod, Nat.factorial_succ]
  push_cast
  have h1 : (∑ i, α i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (((∑ i, α i).factorial : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  field_simp [h1, h2]

private lemma inv_druryArvesonWeight_eq_div {n d : ℕ} {α : Fin n → ℕ} (hα : ∑ j, α j = d) :
    (druryArvesonWeight n α)⁻¹ = (d.factorial : ℝ) / ((∏ j, (α j).factorial : ℕ) : ℝ) := by
  rw [druryArvesonWeight_def, hα, inv_div]

private lemma multinomial_cast_eq_div {n d : ℕ} {α : Fin n → ℕ} (hα : ∑ j, α j = d) :
    (Nat.multinomial Finset.univ α : ℝ) =
      (d.factorial : ℝ) / ((∏ j, (α j).factorial : ℕ) : ℝ) := by
  have hspec : (∏ j, (α j).factorial) * Nat.multinomial Finset.univ α = d.factorial := by
    rw [← hα]; exact Nat.multinomial_spec Finset.univ α
  have hden : ((∏ j, (α j).factorial : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j))).ne'
  rw [eq_div_iff hden, mul_comm, ← Nat.cast_mul, hspec]

/-- **Exact finite-degree multinomial identity on `EuclideanSpace ℂ (Fin n)`.** For every `d : ℕ`
and `z w : EuclideanSpace ℂ (Fin n)`, the degree-`d` multinomial sum of `z^α * conj (w^α)` equals
`(inner ℂ w z) ^ d`. -/
theorem sum_multinomial_monomial_mul_conj (n d : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    ∑ α ∈ Finset.finAntidiagonal n d,
      (((d.factorial : ℝ) / ((∏ j, (α j).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
        ((∏ j, z j ^ α j) * starRingEnd ℂ (∏ j, w j ^ α j)) =
      (inner ℂ w z) ^ d := by
  have hinner : inner ℂ w z = ∑ j : Fin n, z j * starRingEnd ℂ (w j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [hinner, Finset.sum_pow_eq_sum_piAntidiag,
    show Finset.piAntidiag Finset.univ d = Finset.finAntidiagonal n d by ext α; simp]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ j, α j = d := Finset.mem_finAntidiagonal.mp hα
  have hcoef : (((d.factorial : ℝ) / ((∏ j, (α j).factorial : ℕ) : ℝ) : ℝ) : ℂ) =
      (Nat.multinomial Finset.univ α : ℂ) := by
    rw [← multinomial_cast_eq_div hsum, Complex.ofReal_natCast]
  have hprod : (∏ j, (z j * starRingEnd ℂ (w j)) ^ α j) =
      (∏ j, z j ^ α j) * starRingEnd ℂ (∏ j, w j ^ α j) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  rw [hcoef, hprod]

/-- **Reproducing-kernel series for the Drury–Arveson weight on `unitBall n`.** For
`z, w ∈ unitBall n`, the weighted monomial series `(w_α)⁻¹ z^α conj (w^α)` converges unconditionally
to `(1 - inner ℂ w z)⁻¹`. -/
theorem hasSum_monomial_div_druryArvesonWeight {n : ℕ} {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) (hw : w ∈ unitBall n) :
    HasSum
      (fun α : Fin n → ℕ ↦ ((druryArvesonWeight n α)⁻¹ : ℂ) *
        ((∏ j, z j ^ α j) * starRingEnd ℂ (∏ j, w j ^ α j)))
      ((1 - inner ℂ w z)⁻¹) := by
  let f : (Fin n → ℕ) → ℂ := fun α ↦
    ((druryArvesonWeight n α)⁻¹ : ℂ) * ((∏ j, z j ^ α j) * starRingEnd ℂ (∏ j, w j ^ α j))
  let r : ℝ := ∑ j : Fin n, ‖z j‖ * ‖w j‖
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hr_lt_one : r < 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖z j‖) (fun j ↦ ‖w j‖)
    rw [← EuclideanSpace.norm_sq_eq z, ← EuclideanSpace.norm_sq_eq w] at hcs
    have hz2 : ‖z‖ ^ 2 < 1 := by have := mem_unitBall_iff.mp hz; nlinarith [norm_nonneg z]
    have hw2 : ‖w‖ ^ 2 < 1 := by have := mem_unitBall_iff.mp hw; nlinarith [norm_nonneg w]
    have hsq_lt : r ^ 2 < 1 := hcs.trans_lt (by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖])
    nlinarith
  have hnorm_sum : ∀ d : ℕ, ∑ α ∈ Finset.finAntidiagonal n d, ‖f α‖ = r ^ d := fun d ↦ by
    rw [Finset.sum_pow_eq_sum_piAntidiag,
      show Finset.piAntidiag Finset.univ d = Finset.finAntidiagonal n d by ext α; simp]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsum : ∑ j, α j = d := Finset.mem_finAntidiagonal.mp hα
    simp only [f, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (druryArvesonWeight_pos n α).le, Complex.norm_conj, norm_prod,
      norm_pow, inv_druryArvesonWeight_eq_div hsum, ← multinomial_cast_eq_div hsum,
      ← Finset.prod_mul_distrib, mul_pow]
  have hgeom : Summable (fun d : ℕ ↦ r ^ d) := summable_geometric_of_lt_one hr_nonneg hr_lt_one
  have hf_summable : Summable f := by
    refine Summable.of_norm <|
      summable_of_sum_le (c := ∑' d : ℕ, r ^ d) (fun _ ↦ norm_nonneg _) fun F ↦ ?_
    let M : ℕ := (F.sup fun α ↦ ∑ j, α j) + 1
    have hsub : F ⊆ (Finset.range M).biUnion (Finset.finAntidiagonal n) := fun α hα ↦
      Finset.mem_biUnion.mpr ⟨∑ j, α j,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun α ↦ ∑ j, α j) hα)),
        Finset.mem_finAntidiagonal.mpr rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) (Finset.finAntidiagonal n) := by
      intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro α h1 h2
      exact hne ((Finset.mem_finAntidiagonal.mp h1).symm.trans (Finset.mem_finAntidiagonal.mp h2))
    calc ∑ α ∈ F, ‖f α‖
        ≤ ∑ α ∈ (Finset.range M).biUnion (Finset.finAntidiagonal n), ‖f α‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ d ∈ Finset.range M, r ^ d := by
          rw [Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl fun d _ ↦ hnorm_sum d
      _ ≤ ∑' d : ℕ, r ^ d := hgeom.sum_le_tsum (Finset.range M) fun d _ ↦ pow_nonneg hr_nonneg d
  let e : (Σ d : ℕ, {α : Fin n → ℕ // α ∈ Finset.finAntidiagonal n d}) ≃ (Fin n → ℕ) :=
    { toFun := fun p ↦ p.2.val
      invFun := fun α ↦ ⟨∑ j, α j, ⟨α, Finset.mem_finAntidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨d, ⟨α, hα⟩⟩ ↦ by
        have hd := Finset.mem_finAntidiagonal.mp hα; subst hd; rfl
      right_inv := fun _ ↦ rfl }
  have hinner_lt : ‖inner ℂ w z‖ < 1 := (norm_inner_le_norm w z).trans_lt <|
    (mul_le_of_le_one_left (norm_nonneg z) (mem_unitBall_iff.mp hw).le).trans_lt
      (mem_unitBall_iff.mp hz)
  have htsum_eq : ∑' α : Fin n → ℕ, f α = (1 - inner ℂ w z)⁻¹ := by
    calc ∑' α : Fin n → ℕ, f α
        = ∑' p : Σ d : ℕ, {α : Fin n → ℕ // α ∈ Finset.finAntidiagonal n d}, f p.2.val :=
          (e.tsum_eq f).symm
      _ = ∑' d : ℕ, ∑' α : {α : Fin n → ℕ // α ∈ Finset.finAntidiagonal n d}, f α.val :=
          (e.summable_iff.mpr hf_summable).tsum_sigma' fun _ ↦ (hasSum_fintype _).summable
      _ = ∑' d : ℕ, (inner ℂ w z) ^ d := by
          refine tsum_congr fun d ↦ ?_
          rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (Finset.finAntidiagonal n d)]
          refine (Finset.sum_congr rfl fun α hα ↦ ?_).trans
            (sum_multinomial_monomial_mul_conj n d z w)
          dsimp only [f]
          rw [← Complex.ofReal_inv,
            inv_druryArvesonWeight_eq_div (Finset.mem_finAntidiagonal.mp hα)]
      _ = (1 - inner ℂ w z)⁻¹ := (hasSum_geometric_of_norm_lt_one hinner_lt).tsum_eq
  exact htsum_eq ▸ hf_summable.hasSum

/-- **Diagonal reproducing-kernel identity for the Drury–Arveson weight on `unitBall n`.** For
every `z ∈ unitBall n`, `∑_α ‖z^α‖^2 / druryArvesonWeight n α = (1 - ‖z‖^2)⁻¹`. -/
theorem hasSum_norm_monomial_sq_div_druryArvesonWeight {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) :
    HasSum (fun α : Fin n → ℕ ↦ ‖∏ j, z j ^ α j‖ ^ 2 / druryArvesonWeight n α)
      ((1 - ‖z‖ ^ 2)⁻¹) := by
  have hC := Complex.reCLM.hasSum (hasSum_monomial_div_druryArvesonWeight hz hz)
  refine hC.congr_fun (fun α ↦ ?_) |>.trans_eq ?_
  · have hmul : (∏ j, z j ^ α j) * starRingEnd ℂ (∏ j, z j ^ α j) =
        ((‖∏ j, z j ^ α j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj', Complex.ofReal_pow]
    simp only [Complex.reCLM_apply, hmul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv, mul_comm]
  · have hin : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z]; norm_cast
    rw [hin, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.reCLM_apply, Complex.ofReal_re]

end WeightAndMultinomial

/-! ### The Drury–Arveson Hilbert Space $H^2_n$ -/

/-- The Drury–Arveson Hilbert space `H^2_n` on the open complex unit ball `unitBall n`, realized
via its square-summable weighted Taylor coefficients `toLp : lp (fun _ : Fin n → ℕ ↦ ℂ) 2`. -/
@[ext]
structure DruryArvesonSpace (n : ℕ) where
  /-- The underlying `ℓ²(Fin n → ℕ, ℂ)` sequence of weighted Taylor coefficients
  `α ↦ √(druryArvesonWeight n α) * ballTaylorCoeff h α`. -/
  toLp : lp (fun _ : Fin n → ℕ ↦ ℂ) 2

namespace DruryArvesonSpace

section HilbertStructure

noncomputable section

/-- Injectivity of the coefficient map `DruryArvesonSpace.toLp`. -/
theorem toLp_injective {n : ℕ} : Function.Injective (toLp (n := n)) :=
  fun _ _ h ↦ DruryArvesonSpace.ext h

/-- Zero element of `DruryArvesonSpace n`. -/
instance {n : ℕ} : Zero (DruryArvesonSpace n) := ⟨⟨0⟩⟩

/-- Addition on `DruryArvesonSpace n`. -/
instance {n : ℕ} : Add (DruryArvesonSpace n) := ⟨fun h₁ h₂ ↦ ⟨h₁.toLp + h₂.toLp⟩⟩

/-- Negation on `DruryArvesonSpace n`. -/
instance {n : ℕ} : Neg (DruryArvesonSpace n) := ⟨fun h ↦ ⟨-h.toLp⟩⟩

/-- Subtraction on `DruryArvesonSpace n`. -/
instance {n : ℕ} : Sub (DruryArvesonSpace n) := ⟨fun h₁ h₂ ↦ ⟨h₁.toLp - h₂.toLp⟩⟩

/-- Natural scalar multiplication on `DruryArvesonSpace n`. -/
instance {n : ℕ} : SMul ℕ (DruryArvesonSpace n) := ⟨fun k h ↦ ⟨k • h.toLp⟩⟩

/-- Integer scalar multiplication on `DruryArvesonSpace n`. -/
instance {n : ℕ} : SMul ℤ (DruryArvesonSpace n) := ⟨fun k h ↦ ⟨k • h.toLp⟩⟩

/-- Complex scalar multiplication on `DruryArvesonSpace n`. -/
instance {n : ℕ} : SMul ℂ (DruryArvesonSpace n) := ⟨fun c h ↦ ⟨c • h.toLp⟩⟩

@[simp] theorem toLp_zero {n : ℕ} : (0 : DruryArvesonSpace n).toLp = 0 := by rfl

@[simp] theorem toLp_add {n : ℕ} (h₁ h₂ : DruryArvesonSpace n) :
    (h₁ + h₂).toLp = h₁.toLp + h₂.toLp := by rfl

@[simp] theorem toLp_neg {n : ℕ} (h : DruryArvesonSpace n) : (-h).toLp = -h.toLp := by rfl

@[simp] theorem toLp_sub {n : ℕ} (h₁ h₂ : DruryArvesonSpace n) :
    (h₁ - h₂).toLp = h₁.toLp - h₂.toLp := by rfl

@[simp] theorem toLp_smul {n : ℕ} (c : ℂ) (h : DruryArvesonSpace n) :
    (c • h).toLp = c • h.toLp := by rfl

/-- `AddCommGroup` structure on `DruryArvesonSpace n`. -/
instance instAddCommGroup {n : ℕ} : AddCommGroup (DruryArvesonSpace n) :=
  fast_instance% toLp_injective.addCommGroup _ toLp_zero toLp_add toLp_neg toLp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module ℂ` structure on `DruryArvesonSpace n`. -/
instance instModuleComplex {n : ℕ} : Module ℂ (DruryArvesonSpace n) :=
  fast_instance% toLp_injective.module ℂ
    { toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } toLp_smul

/-- Inner product core on `DruryArvesonSpace n` induced by `lp (fun _ : Fin n → ℕ ↦ ℂ) 2`. -/
abbrev innerCore (n : ℕ) : InnerProductSpace.Core ℂ (DruryArvesonSpace n) where
  inner h₁ h₂ := ⟪h₁.toLp, h₂.toLp⟫_ℂ
  conj_inner_symm h₁ h₂ := inner_conj_symm (𝕜 := ℂ) h₁.toLp h₂.toLp
  re_inner_nonneg _ := inner_self_nonneg (𝕜 := ℂ)
  definite _ hh := toLp_injective (inner_self_eq_zero.mp hh)
  add_left h₁ h₂ h₃ := inner_add_left h₁.toLp h₂.toLp h₃.toLp
  smul_left h₁ h₂ c := inner_smul_left h₁.toLp h₂.toLp c

/-- `NormedAddCommGroup` structure on `DruryArvesonSpace n`. -/
instance instNormedAddCommGroup {n : ℕ} : NormedAddCommGroup (DruryArvesonSpace n) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore n)

/-- `InnerProductSpace ℂ` structure on `DruryArvesonSpace n`. -/
instance instInnerProductSpace {n : ℕ} : InnerProductSpace ℂ (DruryArvesonSpace n) :=
  InnerProductSpace.ofCore (innerCore n).toCore

@[simp]
theorem inner_toLp {n : ℕ} (h₁ h₂ : DruryArvesonSpace n) :
    ⟪h₁.toLp, h₂.toLp⟫_ℂ = ⟪h₁, h₂⟫_ℂ := by rfl

@[simp]
theorem norm_toLp {n : ℕ} (h : DruryArvesonSpace n) : ‖h.toLp‖ = ‖h‖ := by
  have hsq : ‖h.toLp‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) h.toLp, ← inner_self_eq_norm_sq (𝕜 := ℂ) h]; rfl
  nlinarith [norm_nonneg h.toLp, norm_nonneg h]

/-- Canonical linear isometric equivalence between `DruryArvesonSpace n` and
`lp (fun _ : Fin n → ℕ ↦ ℂ) 2`. -/
@[expose] def toLpEquiv (n : ℕ) :
    DruryArvesonSpace n ≃ₗᵢ[ℂ] lp (fun _ : Fin n → ℕ ↦ ℂ) 2 where
  toFun := toLp
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' h := norm_toLp h

@[simp] theorem toLpEquiv_apply {n : ℕ} (h : DruryArvesonSpace n) :
    toLpEquiv n h = h.toLp := by rfl

@[simp] theorem toLpEquiv_symm_apply {n : ℕ} (x : lp (fun _ : Fin n → ℕ ↦ ℂ) 2) :
    (toLpEquiv n).symm x = ⟨x⟩ := by rfl

/-- Completeness of `DruryArvesonSpace n` as a complex Hilbert space. -/
instance instCompleteSpace {n : ℕ} : CompleteSpace (DruryArvesonSpace n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((toLpEquiv n).isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨⟨v⟩, ?_⟩
  have hfn : (fun k ↦ (toLpEquiv n).symm (u k).toLp) = u := by ext1 k; simp
  rw [← hfn]
  exact ((toLpEquiv n).symm.continuous.tendsto v).comp hv

/-- `DruryArvesonSpace n` is nontrivial for every `n : ℕ`. -/
instance instNontrivial {n : ℕ} : Nontrivial (DruryArvesonSpace n) :=
  ⟨⟨0, ⟨lp.single 2 0 1⟩, fun h ↦ by
    have := congr_arg (fun u : DruryArvesonSpace n ↦ u.toLp 0) h; simp at this⟩⟩

end

end HilbertStructure

section HolomorphicEvaluation

private lemma lp_memℓp_two_iff {n : ℕ} (f : (Fin n → ℕ) → ℂ) :
    Memℓp f 2 ↔ Summable (fun α ↦ ‖f α‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]; simp [ENNReal.toReal_ofNat]

private lemma lp_norm_sq_eq_tsum {n : ℕ} (x : lp (fun _ : Fin n → ℕ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' α, ‖x α‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num) x
  simpa [ENNReal.toReal_ofNat] using h

private lemma sqrt_weight_ne_zero {n : ℕ} (α : Fin n → ℕ) :
    (√(druryArvesonWeight n α) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (druryArvesonWeight_pos n α)).ne'

private lemma sqrt_weight_sq {n : ℕ} (α : Fin n → ℕ) :
    (√(druryArvesonWeight n α) : ℂ) ^ 2 = (druryArvesonWeight n α : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (druryArvesonWeight_pos n α).le]

private noncomputable def kernelLp {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    lp (fun _ : Fin n → ℕ ↦ ℂ) 2 :=
  ⟨fun α ↦ starRingEnd ℂ (∏ j, z j ^ α j) / (√(druryArvesonWeight n α) : ℂ), by
    rw [lp_memℓp_two_iff]
    have heq : (fun α : Fin n → ℕ ↦
        ‖starRingEnd ℂ (∏ j, z j ^ α j) / (√(druryArvesonWeight n α) : ℂ)‖ ^ 2) =
        fun α : Fin n → ℕ ↦ ‖∏ j, z j ^ α j‖ ^ 2 / druryArvesonWeight n α := by
      funext α
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_conj,
        div_pow, Real.sq_sqrt (druryArvesonWeight_pos n α).le]
    rw [heq]; exact (hasSum_norm_monomial_sq_div_druryArvesonWeight hz).summable⟩

private lemma norm_sq_kernelLp {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖kernelLp hz‖ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ := by
  rw [lp_norm_sq_eq_tsum]
  have heq : (fun α : Fin n → ℕ ↦ ‖kernelLp hz α‖ ^ 2) =
      fun α : Fin n → ℕ ↦ ‖∏ j, z j ^ α j‖ ^ 2 / druryArvesonWeight n α := by
    funext α
    change ‖starRingEnd ℂ (∏ j, z j ^ α j) / (√(druryArvesonWeight n α) : ℂ)‖ ^ 2 = _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_conj,
      div_pow, Real.sq_sqrt (druryArvesonWeight_pos n α).le]
  rw [heq]; exact (hasSum_norm_monomial_sq_div_druryArvesonWeight hz).tsum_eq

private lemma norm_kernelLp {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖kernelLp hz‖ = (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hz1 : ‖z‖ < 1 := mem_unitBall_iff.mp hz
  have ht : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ‖kernelLp hz‖ = √((1 - ‖z‖ ^ 2)⁻¹) := by
    rw [← norm_sq_kernelLp hz, Real.sqrt_sq (norm_nonneg _)]
  rw [hsq, Real.sqrt_eq_rpow, Real.inv_rpow ht.le, Real.rpow_neg ht.le]

private lemma inner_kernelLp_apply {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n)
    (h : DruryArvesonSpace n) (α : Fin n → ℕ) :
    ⟪kernelLp hz α, h.toLp α⟫_ℂ =
      (h.toLp α / (√(druryArvesonWeight n α) : ℂ)) * ∏ j, z j ^ α j := by
  rw [RCLike.inner_apply]
  change h.toLp α *
      (starRingEnd ℂ) (starRingEnd ℂ (∏ j, z j ^ α j) / (√(druryArvesonWeight n α) : ℂ)) = _
  rw [map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]; ring

private lemma summable_norm_of_summable_druryArvesonWeight {n : ℕ} {c : (Fin n → ℕ) → ℂ}
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    Summable (fun α : Fin n → ℕ ↦ ‖c α * ∏ j, z j ^ α j‖) := by
  have hk := (hasSum_norm_monomial_sq_div_druryArvesonWeight hz).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) ((hc.add hk).div_const 2)
  have hw := druryArvesonWeight_pos n α
  have hsw := Real.sqrt_pos.mpr hw
  have hsq : 0 ≤ (‖c α‖ * √(druryArvesonWeight n α) -
      ‖∏ j, z j ^ α j‖ / √(druryArvesonWeight n α)) ^ 2 := sq_nonneg _
  have hprod : (‖c α‖ * √(druryArvesonWeight n α)) *
      (‖∏ j, z j ^ α j‖ / √(druryArvesonWeight n α)) = ‖c α * ∏ j, z j ^ α j‖ := by
    rw [norm_mul]; field_simp [hsw.ne']
  have h1 : (‖c α‖ * √(druryArvesonWeight n α)) ^ 2 = druryArvesonWeight n α * ‖c α‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw.le, mul_comm]
  have h2 : (‖∏ j, z j ^ α j‖ / √(druryArvesonWeight n α)) ^ 2 =
      ‖∏ j, z j ^ α j‖ ^ 2 / druryArvesonWeight n α := by
    rw [div_pow, Real.sq_sqrt hw.le]
  nlinarith

private lemma mem_ball_equiv_symm_iff {n : ℕ} {z : Fin n → ℂ} :
    (EuclideanSpace.equiv (Fin n) ℂ).symm z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 ↔
      ∑ j, ‖z j‖ ^ 2 < 1 := by
  rw [mem_ball_zero_iff]
  have hsq : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [← hsq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm z)],
    fun h ↦ by nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm z)]⟩

private lemma differentiableOn_tsum_of_summable_druryArvesonWeight {n : ℕ}
    {c : (Fin n → ℕ) → ℂ}
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2)) :
    let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ ∑' α : Fin n → ℕ, c α * ∏ j, z j ^ α j
    DifferentiableOn ℂ g (unitBall n) ∧
      (∀ z ∈ unitBall n, HasSum (fun α : Fin n → ℕ ↦ c α * ∏ j, z j ^ α j) (g z)) ∧
      ∀ α : Fin n → ℕ, ballTaylorCoeff g α = c α := by
  intro g
  have hhasSum : ∀ z ∈ unitBall n,
      HasSum (fun α : Fin n → ℕ ↦ c α * ∏ j, z j ^ α j) (g z) := fun z hz ↦
    (summable_norm_of_summable_druryArvesonWeight hc hz).of_norm.hasSum
  have hsub_conv : {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} ⊆ monomialConvDomain c := by
    rw [monomialConvDomain_def]
    refine interior_maximal (fun z hz ↦ ?_) (isOpen_euclideanUnitBall n)
    refine (summable_norm_of_summable_druryArvesonWeight hc
      (mem_unitBall_iff.mpr (mem_ball_zero_iff.mp (mem_ball_equiv_symm_iff.mpr hz)))).congr
      fun α ↦ ?_
    change ‖c α * ∏ j, z j ^ α j‖ = ‖(∏ j, z j ^ α j) • c α‖; rw [smul_eq_mul, mul_comm]
  have hdiff : DifferentiableOn ℂ g (unitBall n) := by
    rw [unitBall_def]
    have hmaps : MapsTo (EuclideanSpace.equiv (Fin n) ℂ)
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} :=
      fun z hz ↦ mem_ball_equiv_symm_iff.mp (by simpa using hz)
    have hcomp := ((differentiableOn_tsum_monomialConvDomain c).mono hsub_conv).comp
      (EuclideanSpace.equiv (Fin n) ℂ).differentiable.differentiableOn hmaps
    refine hcomp.congr fun z _ ↦ tsum_congr fun α ↦ ?_
    simp only [smul_eq_mul, mul_comm]; rfl
  have hcoeff : ∀ α : Fin n → ℕ, ballTaylorCoeff g α = c α := fun α ↦ by
    have hdiff' : DifferentiableOn ℂ g (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
      simpa only [← unitBall_def] using hdiff
    exact congr_fun ((existsUnique_hasSum_ball_monomial hdiff').unique
      (fun _ hz ↦ hasSum_ballTaylorCoeff hdiff' hz)
      (fun z hz ↦ hhasSum z (by simpa only [unitBall_def] using hz))) α
  exact ⟨hdiff, hhasSum, hcoeff⟩

/-- Holomorphic representative function of `h : DruryArvesonSpace n` on `EuclideanSpace ℂ (Fin n)`,
given by `∑' α, (h.toLp α / √(druryArvesonWeight n α)) * ∏ j, z j ^ α j` on `unitBall n` and `0`
outside `unitBall n`. -/
noncomputable def evalFun {n : ℕ} (h : DruryArvesonSpace n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ := by
  classical
  exact if z ∈ unitBall n then
    ∑' α : Fin n → ℕ, (h.toLp α / (√(druryArvesonWeight n α) : ℂ)) * ∏ j, z j ^ α j
  else 0

/-- Definitional unfolding of `DruryArvesonSpace.evalFun`. -/
theorem evalFun_def {n : ℕ} (h : DruryArvesonSpace n) (z : EuclideanSpace ℂ (Fin n)) :
    evalFun h z = by
      classical
      exact if z ∈ unitBall n then
        ∑' α : Fin n → ℕ, (h.toLp α / (√(druryArvesonWeight n α) : ℂ)) * ∏ j, z j ^ α j
      else 0 := by
  rw [evalFun]

/-- On `unitBall n`, `evalFun h z` equals the weighted monomial series of `h.toLp`. -/
theorem evalFun_of_mem_unitBall {n : ℕ} (h : DruryArvesonSpace n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    evalFun h z =
      ∑' α : Fin n → ℕ, (h.toLp α / (√(druryArvesonWeight n α) : ℂ)) * ∏ j, z j ^ α j := by
  classical rw [evalFun_def]; split_ifs; rfl

/-- Outside `unitBall n`, `evalFun h z = 0`. -/
theorem evalFun_of_notMem_unitBall {n : ℕ} (h : DruryArvesonSpace n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∉ unitBall n) : evalFun h z = 0 := by
  classical rw [evalFun_def]; split_ifs; rfl

private lemma evalFun_eq_inner_kernelLp {n : ℕ} (h : DruryArvesonSpace n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    evalFun h z = ⟪kernelLp hz, h.toLp⟫_ℂ := by
  rw [evalFun_of_mem_unitBall h hz, lp.inner_eq_tsum]
  exact tsum_congr fun α ↦ (inner_kernelLp_apply hz h α).symm

/-- `evalFun 0 z = 0`. -/
@[simp]
theorem evalFun_zero {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    evalFun (0 : DruryArvesonSpace n) z = 0 := by
  classical rw [evalFun_def]; split_ifs <;> simp

/-- Additivity of `evalFun` in the space element `h`. -/
theorem evalFun_add {n : ℕ} (h₁ h₂ : DruryArvesonSpace n) (z : EuclideanSpace ℂ (Fin n)) :
    evalFun (h₁ + h₂) z = evalFun h₁ z + evalFun h₂ z := by
  by_cases hz : z ∈ unitBall n
  · simp only [evalFun_eq_inner_kernelLp _ hz, toLp_add, inner_add_right]
  · simp [evalFun_of_notMem_unitBall _ hz]

/-- Subtractivity of `evalFun` in the space element `h`. -/
theorem evalFun_sub {n : ℕ} (h₁ h₂ : DruryArvesonSpace n) (z : EuclideanSpace ℂ (Fin n)) :
    evalFun (h₁ - h₂) z = evalFun h₁ z - evalFun h₂ z := by
  by_cases hz : z ∈ unitBall n
  · simp only [evalFun_eq_inner_kernelLp _ hz, toLp_sub, inner_sub_right]
  · simp [evalFun_of_notMem_unitBall _ hz]

/-- Negation commutes with `evalFun`. -/
theorem evalFun_neg {n : ℕ} (h : DruryArvesonSpace n) (z : EuclideanSpace ℂ (Fin n)) :
    evalFun (-h) z = -evalFun h z := by
  by_cases hz : z ∈ unitBall n
  · simp only [evalFun_eq_inner_kernelLp _ hz, toLp_neg, inner_neg_right]
  · simp [evalFun_of_notMem_unitBall _ hz]

/-- Scalar multiplication commutes with `evalFun`. -/
theorem evalFun_smul {n : ℕ} (c : ℂ) (h : DruryArvesonSpace n) (z : EuclideanSpace ℂ (Fin n)) :
    evalFun (c • h) z = c * evalFun h z := by
  by_cases hz : z ∈ unitBall n
  · simp only [evalFun_eq_inner_kernelLp _ hz, toLp_smul, inner_smul_right]
  · simp [evalFun_of_notMem_unitBall _ hz]

private lemma summable_druryArvesonWeight_coe_sq {n : ℕ} (h : DruryArvesonSpace n) :
    Summable (fun α : Fin n → ℕ ↦
      druryArvesonWeight n α * ‖h.toLp α / (√(druryArvesonWeight n α) : ℂ)‖ ^ 2) := by
  have heq : (fun α : Fin n → ℕ ↦
      druryArvesonWeight n α * ‖h.toLp α / (√(druryArvesonWeight n α) : ℂ)‖ ^ 2) =
      fun α ↦ ‖h.toLp α‖ ^ 2 := by
    funext α
    have hw := druryArvesonWeight_pos n α
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hw.le, mul_div_cancel₀ _ hw.ne']
  rw [heq]; exact (lp_memℓp_two_iff _).mp (lp.memℓp h.toLp)

/-- Every `h : DruryArvesonSpace n` defines a complex differentiable function `evalFun h` on
`unitBall n`. -/
theorem differentiableOn_evalFun {n : ℕ} (h : DruryArvesonSpace n) :
    DifferentiableOn ℂ (evalFun h) (unitBall n) :=
  (differentiableOn_tsum_of_summable_druryArvesonWeight
    (summable_druryArvesonWeight_coe_sq h)).1.congr fun _ hz ↦ evalFun_of_mem_unitBall h hz

/-- Exact Taylor coefficient formula `ballTaylorCoeff (evalFun h) α = h.toLp α / √(w_α)`. -/
theorem ballTaylorCoeff_evalFun {n : ℕ} (h : DruryArvesonSpace n) (α : Fin n → ℕ) :
    ballTaylorCoeff (evalFun h) α = h.toLp α / (√(druryArvesonWeight n α) : ℂ) := by
  rw [← (differentiableOn_tsum_of_summable_druryArvesonWeight
    (summable_druryArvesonWeight_coe_sq h)).2.2 α]
  exact ballTaylorCoeff_congr (fun z hz ↦
    evalFun_of_mem_unitBall h (by simpa only [unitBall_def] using hz)) α

/-- Global unconditional Taylor expansion of `evalFun h` on `unitBall n`. -/
theorem hasSum_evalFun {n : ℕ} (h : DruryArvesonSpace n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) :
    HasSum (fun α : Fin n → ℕ ↦ ballTaylorCoeff (evalFun h) α * ∏ j, z j ^ α j)
      (evalFun h z) := by
  simp_rw [ballTaylorCoeff_evalFun]
  rw [evalFun_eq_inner_kernelLp h hz]
  exact (lp.hasSum_inner (kernelLp hz) h.toLp).congr_fun fun α ↦ (inner_kernelLp_apply hz h α).symm

/-- Exact weighted Taylor-series norm identity for `DruryArvesonSpace n`:
`‖h‖ ^ 2 = ∑' α, druryArvesonWeight n α * ‖ballTaylorCoeff (evalFun h) α‖ ^ 2`. -/
theorem norm_sq_eq_tsum {n : ℕ} (h : DruryArvesonSpace n) :
    ‖h‖ ^ 2 =
      ∑' α : Fin n → ℕ, druryArvesonWeight n α * ‖ballTaylorCoeff (evalFun h) α‖ ^ 2 := by
  rw [← norm_toLp h, lp_norm_sq_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  have hw := druryArvesonWeight_pos n α
  rw [ballTaylorCoeff_evalFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hw.le,
    mul_div_cancel₀ _ hw.ne']

/-- Exact weighted Taylor-series inner product identity on `DruryArvesonSpace n`. -/
theorem inner_eq_tsum {n : ℕ} (h₁ h₂ : DruryArvesonSpace n) :
    ⟪h₁, h₂⟫_ℂ =
      ∑' α : Fin n → ℕ, (druryArvesonWeight n α : ℂ) *
        starRingEnd ℂ (ballTaylorCoeff (evalFun h₁) α) * ballTaylorCoeff (evalFun h₂) α := by
  rw [← inner_toLp, lp.inner_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  rw [RCLike.inner_apply, ballTaylorCoeff_evalFun, ballTaylorCoeff_evalFun,
    map_div₀, Complex.conj_ofReal]
  field_simp [sqrt_weight_ne_zero α]
  rw [mul_assoc, sqrt_weight_sq α]; ring

/-- Reproducing-kernel Cauchy–Schwarz bound on `unitBall n`:
`‖evalFun h z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖h‖`. -/
theorem norm_evalFun_le {n : ℕ} (h : DruryArvesonSpace n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) :
    ‖evalFun h z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
  rw [evalFun_eq_inner_kernelLp h hz, ← norm_kernelLp hz, ← norm_toLp h]
  exact norm_inner_le_norm (kernelLp hz) h.toLp

/-- Construct an element of `DruryArvesonSpace n` from a square-summable weighted Taylor coefficient
sequence `c : (Fin n → ℕ) → ℂ`. -/
@[expose] noncomputable def ofTaylor {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2)) :
    DruryArvesonSpace n :=
  ⟨⟨fun α ↦ (√(druryArvesonWeight n α) : ℂ) * c α, by
    rw [lp_memℓp_two_iff]
    have heq : (fun α : Fin n → ℕ ↦ ‖(√(druryArvesonWeight n α) : ℂ) * c α‖ ^ 2) =
        fun α ↦ druryArvesonWeight n α * ‖c α‖ ^ 2 := by
      funext α
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (druryArvesonWeight_pos n α).le]
    rw [heq]; exact hc⟩⟩

@[simp]
theorem ofTaylor_toLp {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2))
    (α : Fin n → ℕ) :
    (ofTaylor c hc).toLp α = (√(druryArvesonWeight n α) : ℂ) * c α := by rfl

/-- The Taylor coefficients of `evalFun (ofTaylor c hc)` recover `c`. -/
@[simp]
theorem ballTaylorCoeff_evalFun_ofTaylor {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2))
    (α : Fin n → ℕ) :
    ballTaylorCoeff (evalFun (ofTaylor c hc)) α = c α := by
  rw [ballTaylorCoeff_evalFun, ofTaylor_toLp, mul_div_cancel_left₀ _ (sqrt_weight_ne_zero α)]

/-- Unconditional Taylor expansion of `evalFun (ofTaylor c hc)` on `unitBall n`. -/
theorem hasSum_evalFun_ofTaylor {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    HasSum (fun α : Fin n → ℕ ↦ c α * ∏ j, z j ^ α j) (evalFun (ofTaylor c hc) z) := by
  simpa only [ballTaylorCoeff_evalFun_ofTaylor] using hasSum_evalFun (ofTaylor c hc) hz

/-- Pointwise evaluation formula for `evalFun (ofTaylor c hc)` on `unitBall n`. -/
theorem evalFun_ofTaylor {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    evalFun (ofTaylor c hc) z = ∑' α : Fin n → ℕ, c α * ∏ j, z j ^ α j :=
  (hasSum_evalFun_ofTaylor c hc hz).tsum_eq.symm

/-- Norm-squared formula for `ofTaylor c hc`. -/
theorem norm_sq_ofTaylor {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖c α‖ ^ 2)) :
    ‖ofTaylor c hc‖ ^ 2 = ∑' α : Fin n → ℕ, druryArvesonWeight n α * ‖c α‖ ^ 2 := by
  simp only [norm_sq_eq_tsum, ballTaylorCoeff_evalFun_ofTaylor]

/-- Construct an element of `DruryArvesonSpace n` from a holomorphic function `f` on `unitBall n`
whose Taylor coefficients are weighted square-summable. -/
noncomputable def mkOfDifferentiableOn {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (_hf : DifferentiableOn ℂ f (unitBall n))
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖ballTaylorCoeff f α‖ ^ 2)) :
    DruryArvesonSpace n :=
  ofTaylor (ballTaylorCoeff f) hc

/-- On `unitBall n`, `evalFun (mkOfDifferentiableOn hf hc)` agrees pointwise with `f`. -/
theorem eqOn_evalFun_mkOfDifferentiableOn {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n))
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖ballTaylorCoeff f α‖ ^ 2)) :
    Set.EqOn (evalFun (mkOfDifferentiableOn hf hc)) f (unitBall n) := fun z hz ↦
  (hasSum_evalFun_ofTaylor (ballTaylorCoeff f) hc hz).unique <|
    hasSum_ballTaylorCoeff (by simpa only [← unitBall_def] using hf)
      (by simpa only [← unitBall_def] using hz)

/-- Norm-squared formula for `mkOfDifferentiableOn hf hc`. -/
theorem norm_sq_mkOfDifferentiableOn {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n))
    (hc : Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖ballTaylorCoeff f α‖ ^ 2)) :
    ‖mkOfDifferentiableOn hf hc‖ ^ 2 =
      ∑' α : Fin n → ℕ, druryArvesonWeight n α * ‖ballTaylorCoeff f α‖ ^ 2 :=
  norm_sq_ofTaylor (ballTaylorCoeff f) hc

end HolomorphicEvaluation

end DruryArvesonSpace

/-- **Drury–Arveson membership characterization.** A function `f : EuclideanSpace ℂ (Fin n) → ℂ`
agrees on `unitBall n` with `DruryArvesonSpace.evalFun h` for some `h : DruryArvesonSpace n` if and
only if `f` is complex differentiable on `unitBall n` and
`∑_α druryArvesonWeight n α * ‖ballTaylorCoeff f α‖ ^ 2` is summable. -/
theorem mem_druryArvesonSpace_iff {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    (∃ h : DruryArvesonSpace n, Set.EqOn (DruryArvesonSpace.evalFun h) f (unitBall n)) ↔
      DifferentiableOn ℂ f (unitBall n) ∧
        Summable (fun α : Fin n → ℕ ↦ druryArvesonWeight n α * ‖ballTaylorCoeff f α‖ ^ 2) := by
  constructor
  · rintro ⟨h, heq⟩
    have hf : DifferentiableOn ℂ f (unitBall n) :=
      (DruryArvesonSpace.differentiableOn_evalFun h).congr fun z hz ↦ (heq hz).symm
    have hcoeff : ∀ α : Fin n → ℕ,
        ballTaylorCoeff f α = h.toLp α / (√(druryArvesonWeight n α) : ℂ) := fun α ↦ by
      rw [← DruryArvesonSpace.ballTaylorCoeff_evalFun h α]
      exact ballTaylorCoeff_congr (fun z hz ↦ (heq (by simpa only [unitBall_def] using hz)).symm) α
    refine ⟨hf, ?_⟩
    simp_rw [hcoeff]
    exact DruryArvesonSpace.summable_druryArvesonWeight_coe_sq h
  · rintro ⟨hf, hc⟩
    exact ⟨DruryArvesonSpace.mkOfDifferentiableOn hf hc,
      DruryArvesonSpace.eqOn_evalFun_mkOfDifferentiableOn hf hc⟩

/-! ### RKHS Structure, Exact Szegő Kernel, Monomials, and Multiplier Witness -/

namespace DruryArvesonSpace

section RKHSAndKernel

private noncomputable def kerVec {n : ℕ} (z : unitBall n) : DruryArvesonSpace n :=
  ⟨kernelLp z.property⟩

private lemma evalFun_eq_inner_kerVec {n : ℕ} (z : unitBall n) (h : DruryArvesonSpace n) :
    evalFun h z.val = ⟪kerVec z, h⟫_ℂ :=
  evalFun_eq_inner_kernelLp h z.property

/-- Canonical `RKHS` instance on `DruryArvesonSpace n` over `unitBall n`, realizing each element
`h : DruryArvesonSpace n` as the holomorphic function `z ↦ evalFun h z.1` on `unitBall n`. -/
noncomputable instance instRKHS (n : ℕ) :
    RKHS ℂ (DruryArvesonSpace n) (unitBall n) ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : unitBall n ↦
    LinearMap.mkContinuous
      { toFun := fun h ↦ evalFun h z.val
        map_add' := fun h₁ h₂ ↦ evalFun_add h₁ h₂ z.val
        map_smul' := fun c h ↦ evalFun_smul c h z.val }
      ((1 - ‖z.val‖ ^ 2) ^ (-(1 / 2 : ℝ))) (fun h ↦ norm_evalFun_le h z.property)
  coeCLM_injective := fun h₁ h₂ heq ↦ by
    apply DruryArvesonSpace.ext; ext α
    have heval : ∀ z ∈ unitBall n, evalFun h₁ z = evalFun h₂ z := fun z hz ↦
      congrFun heq ⟨z, hz⟩
    have htc := ballTaylorCoeff_congr
      (fun z hz ↦ heval z (by simpa only [unitBall_def] using hz)) α
    rw [ballTaylorCoeff_evalFun, ballTaylorCoeff_evalFun] at htc
    exact (div_left_inj₀ (sqrt_weight_ne_zero α)).mp htc

/-- Pointwise evaluation of `h : DruryArvesonSpace n` at `z : unitBall n` equals `evalFun h z.1`. -/
@[simp, grind =]
theorem coe_apply {n : ℕ} (h : DruryArvesonSpace n) (z : unitBall n) :
    h z = evalFun h z.val := by rfl

/-- Extensionality on `unitBall n`: if `evalFun h₁` and `evalFun h₂` agree on `unitBall n`, then
`h₁ = h₂`. -/
theorem ext_unitBall {n : ℕ} {h₁ h₂ : DruryArvesonSpace n}
    (h : ∀ z ∈ unitBall n, evalFun h₁ z = evalFun h₂ z) : h₁ = h₂ :=
  RKHS.ext fun z ↦ by simp [h z.val z.property]

private lemma kerFun_eq_kerVec {n : ℕ} (z : unitBall n) :
    RKHS.kerFun (DruryArvesonSpace n) z 1 = kerVec z := by
  refine ext_inner_right ℂ fun h ↦ ?_
  rw [RKHS.kerFun_inner, coe_apply, evalFun_eq_inner_kerVec]; simp

/-- **Exact Drury–Arveson / Szegő reproducing kernel formula.** For all `z, w : unitBall n`,
`(RKHS.kerFun (DruryArvesonSpace n) z 1) w = (1 - inner ℂ z.1 w.1)⁻¹`. -/
theorem kerFun_apply_eval {n : ℕ} (z w : unitBall n) :
    (RKHS.kerFun (DruryArvesonSpace n) z 1) w = (1 - inner ℂ z.val w.val)⁻¹ := by
  rw [kerFun_eq_kerVec, coe_apply, evalFun_of_mem_unitBall _ w.property]
  have heq : (fun α : Fin n → ℕ ↦
      ((kerVec z).toLp α / (√(druryArvesonWeight n α) : ℂ)) * ∏ j, w.val j ^ α j) =
      fun α : Fin n → ℕ ↦ ((druryArvesonWeight n α)⁻¹ : ℂ) *
        ((∏ j, w.val j ^ α j) * starRingEnd ℂ (∏ j, z.val j ^ α j)) := by
    funext α
    change (starRingEnd ℂ (∏ j, z.val j ^ α j) / (√(druryArvesonWeight n α) : ℂ) /
        (√(druryArvesonWeight n α) : ℂ)) * ∏ j, w.val j ^ α j = _
    rw [div_div, ← sq, sqrt_weight_sq α, div_eq_mul_inv, ← Complex.ofReal_inv]; ring
  rw [heq]; exact (hasSum_monomial_div_druryArvesonWeight w.property z.property).tsum_eq

/-- Exact matrix-entry formula for `RKHS.kernel (DruryArvesonSpace n)`:
`RKHS.kernel (DruryArvesonSpace n) w z 1 = (1 - inner ℂ z.1 w.1)⁻¹`. -/
theorem kernel_apply_one {n : ℕ} (w z : unitBall n) :
    RKHS.kernel (DruryArvesonSpace n) w z 1 = (1 - inner ℂ z.val w.val)⁻¹ := by
  rw [← RKHS.kerFun_apply]; exact kerFun_apply_eval z w

/-- Exact norm-squared formula for the Drury–Arveson reproducing kernel vector:
`‖RKHS.kerFun (DruryArvesonSpace n) z 1‖ ^ 2 = (1 - ‖z.1‖ ^ 2)⁻¹`. -/
theorem norm_kerFun_eq {n : ℕ} (z : unitBall n) :
    ‖RKHS.kerFun (DruryArvesonSpace n) z 1‖ ^ 2 = (1 - ‖z.val‖ ^ 2)⁻¹ := by
  rw [kerFun_eq_kerVec, ← norm_toLp]; exact norm_sq_kernelLp z.property

end RKHSAndKernel

section MonomialsAndMultipliers

/-- The monomial `z ↦ ∏ j, z j ^ α j` as an element of `DruryArvesonSpace n`. -/
noncomputable def monomial {n : ℕ} (α : Fin n → ℕ) : DruryArvesonSpace n :=
  ⟨lp.single (E := fun _ : Fin n → ℕ ↦ ℂ) 2 α (√(druryArvesonWeight n α) : ℂ)⟩

private lemma monomial_toLp {n : ℕ} (α β : Fin n → ℕ) :
    (monomial α).toLp β = if β = α then (√(druryArvesonWeight n α) : ℂ) else 0 := by
  change lp.single (E := fun _ : Fin n → ℕ ↦ ℂ) 2 α (√(druryArvesonWeight n α) : ℂ) β = _
  rw [lp.single_apply]
  by_cases h : β = α
  · subst h; simp
  · simp [h]

/-- On `unitBall n`, `evalFun (monomial α) z = ∏ j, z j ^ α j`. -/
theorem evalFun_monomial {n : ℕ} (α : Fin n → ℕ) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) : evalFun (monomial α) z = ∏ j, z j ^ α j := by
  rw [evalFun_of_mem_unitBall (monomial α) hz, tsum_eq_single α]
  · rw [monomial_toLp]; split_ifs with h0
    · rw [div_self (sqrt_weight_ne_zero α), one_mul]
    · exact absurd rfl h0
  · intro β hβα; rw [monomial_toLp]; split_ifs with h0
    · exact absurd h0 hβα
    · rw [zero_div, zero_mul]

/-- Pointwise evaluation of `monomial α` at `z : unitBall n` equals `∏ j, z.1 j ^ α j`. -/
@[grind =]
theorem monomial_apply {n : ℕ} (α : Fin n → ℕ) (z : unitBall n) :
    (monomial α : DruryArvesonSpace n) z = ∏ j, z.val j ^ α j := by
  rw [coe_apply, evalFun_monomial α z.property]

/-- Squared norm of `monomial α` in `DruryArvesonSpace n`:
`‖monomial α‖ ^ 2 = druryArvesonWeight n α`. -/
theorem norm_sq_monomial {n : ℕ} (α : Fin n → ℕ) :
    ‖monomial α‖ ^ 2 = druryArvesonWeight n α := by
  rw [← norm_toLp]
  change ‖lp.single (E := fun _ : Fin n → ℕ ↦ ℂ) 2 α (√(druryArvesonWeight n α) : ℂ)‖ ^ 2 = _
  rw [lp.norm_single (by norm_num), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (druryArvesonWeight_pos n α).le]

/-- Norm of `monomial α` in `DruryArvesonSpace n`:
`‖monomial α‖ = √(druryArvesonWeight n α)`. -/
theorem norm_monomial {n : ℕ} (α : Fin n → ℕ) :
    ‖monomial α‖ = √(druryArvesonWeight n α) := by
  rw [← Real.sqrt_sq (norm_nonneg (monomial α)), norm_sq_monomial]

/-- Inner product against a monomial extracts the weighted Taylor coefficient:
`⟪monomial α, h⟫_ℂ = (druryArvesonWeight n α : ℂ) * ballTaylorCoeff (evalFun h) α`. -/
theorem inner_monomial_left {n : ℕ} (α : Fin n → ℕ) (h : DruryArvesonSpace n) :
    ⟪monomial α, h⟫_ℂ = (druryArvesonWeight n α : ℂ) * ballTaylorCoeff (evalFun h) α := by
  rw [← inner_toLp]
  change ⟪lp.single (E := fun _ : Fin n → ℕ ↦ ℂ) 2 α (√(druryArvesonWeight n α) : ℂ),
      h.toLp⟫_ℂ = _
  rw [lp.inner_single_left, RCLike.inner_apply, Complex.conj_ofReal, ballTaylorCoeff_evalFun]
  field_simp [sqrt_weight_ne_zero α]; rw [sqrt_weight_sq α]

/-- Pairwise orthogonality of monomials in `DruryArvesonSpace n`. -/
theorem inner_monomial_monomial {n : ℕ} (α β : Fin n → ℕ) :
    ⟪monomial α, monomial β⟫_ℂ = if α = β then (druryArvesonWeight n α : ℂ) else 0 := by
  rw [inner_monomial_left, ballTaylorCoeff_evalFun, monomial_toLp]
  split_ifs with h
  · subst h; rw [div_self (sqrt_weight_ne_zero α), mul_one]
  · simp

/-- The constant function `1` in `DruryArvesonSpace n`. -/
noncomputable def constOne {n : ℕ} : DruryArvesonSpace n := monomial 0

/-- On `unitBall n`, `evalFun constOne z = 1`. -/
theorem evalFun_constOne {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    evalFun (constOne : DruryArvesonSpace n) z = 1 := by
  rw [constOne, evalFun_monomial 0 hz]; simp

/-- Pointwise evaluation of `constOne` at `z : unitBall n` equals `1`. -/
@[grind =]
theorem constOne_apply {n : ℕ} (z : unitBall n) : (constOne : DruryArvesonSpace n) z = 1 := by
  rw [constOne, monomial_apply]; simp

/-- `constOne` has unit norm in `DruryArvesonSpace n`. -/
@[simp]
theorem norm_constOne {n : ℕ} : ‖(constOne : DruryArvesonSpace n)‖ = 1 := by
  have hsq : ‖(constOne : DruryArvesonSpace n)‖ ^ 2 = 1 := by
    rw [constOne, norm_sq_monomial, druryArvesonWeight_zero]
  nlinarith [norm_nonneg (constOne : DruryArvesonSpace n)]

private def shiftUp {n : ℕ} (j : Fin n) (α : Fin n → ℕ) : Fin n → ℕ :=
  Function.update α j (α j + 1)

private lemma shiftUp_injective {n : ℕ} (j : Fin n) : Function.Injective (shiftUp j) := by
  intro α₁ α₂ h; ext i
  by_cases hi : i = j
  · subst hi; have h' := congr_fun h i; simp only [shiftUp, Function.update_self] at h'; omega
  · have h' := congr_fun h i; simpa only [shiftUp, Function.update_of_ne hi] using h'

private lemma notMem_range_shiftUp_imp {n : ℕ} (j : Fin n) {β : Fin n → ℕ}
    (hβ : β ∉ Set.range (shiftUp j)) : β j = 0 := by
  by_contra hne; refine hβ ⟨Function.update β j (β j - 1), ?_⟩; ext i
  by_cases hi : i = j
  · subst hi; simp [shiftUp]; omega
  · simp [shiftUp, Function.update_of_ne hi]

private lemma update_pred_shiftUp {n : ℕ} (j : Fin n) (α : Fin n → ℕ) :
    Function.update (shiftUp j α) j (shiftUp j α j - 1) = α := by
  ext i; by_cases hi : i = j <;> simp [shiftUp, hi]

private noncomputable def coordShiftFun {n : ℕ} (j : Fin n) (h : DruryArvesonSpace n)
    (β : Fin n → ℕ) : ℂ :=
  if β j = 0 then 0 else
    (√(((β j : ℕ) : ℝ) / ((∑ i, β i : ℕ) : ℝ)) : ℂ) * h.toLp (Function.update β j (β j - 1))

private lemma norm_sq_coordShiftFun_shiftUp_le {n : ℕ} (j : Fin n) (h : DruryArvesonSpace n)
    (α : Fin n → ℕ) : ‖coordShiftFun j h (shiftUp j α)‖ ^ 2 ≤ ‖h.toLp α‖ ^ 2 := by
  have hne : shiftUp j α j ≠ 0 := by simp [shiftUp]
  have hsum_le : shiftUp j α j ≤ ∑ i, shiftUp j α i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hratio_le : ((shiftUp j α j : ℕ) : ℝ) / ((∑ i, shiftUp j α i : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hsum_le) (by positivity)
  dsimp only [coordShiftFun]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [update_pred_shiftUp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) hratio_le

private lemma coordShiftFun_memℓp {n : ℕ} (j : Fin n) (h : DruryArvesonSpace n) :
    Memℓp (coordShiftFun j h) 2 := by
  rw [lp_memℓp_two_iff]
  have hcomp : Summable (fun α ↦ ‖coordShiftFun j h (shiftUp j α)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_sq_coordShiftFun_shiftUp_le j h)
      ((lp_memℓp_two_iff _).mp (lp.memℓp h.toLp))
  refine ((shiftUp_injective j).summable_iff fun β hβ ↦ ?_).mp hcomp
  dsimp only [coordShiftFun]; split_ifs with h0
  · simp
  · exact (h0 (notMem_range_shiftUp_imp j hβ)).elim

private noncomputable def coordShiftCLM {n : ℕ} (j : Fin n) :
    DruryArvesonSpace n →L[ℂ] DruryArvesonSpace n :=
  LinearMap.mkContinuous
    { toFun := fun h : DruryArvesonSpace n ↦
        (⟨⟨coordShiftFun j h, coordShiftFun_memℓp j h⟩⟩ : DruryArvesonSpace n)
      map_add' := fun h₁ h₂ ↦ by
        apply DruryArvesonSpace.ext; ext β
        simp only [toLp_add, FunLike.coe_add, Pi.add_apply, lp.coe_mk, coordShiftFun]
        split_ifs <;> simp [mul_add]
      map_smul' := fun c h ↦ by
        apply DruryArvesonSpace.ext; ext β
        simp only [toLp_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          lp.coe_mk, coordShiftFun]
        split_ifs <;> simp [mul_left_comm] }
    1 (fun h ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_toLp, ← norm_toLp h]
      let lhsLp : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 := ⟨coordShiftFun j h, coordShiftFun_memℓp j h⟩
      change ‖lhsLp‖ ^ 2 ≤ ‖h.toLp‖ ^ 2
      rw [lp_norm_sq_eq_tsum lhsLp, lp_norm_sq_eq_tsum h.toLp]
      let g : (Fin n → ℕ) → ℝ := fun β ↦ ‖coordShiftFun j h β‖ ^ 2
      have hg_supp : Function.support g ⊆ Set.range (shiftUp j) :=
        Function.support_subset_iff'.mpr fun β hβ ↦ by
          dsimp only [g, coordShiftFun]; split_ifs with h0
          · simp
          · exact (h0 (notMem_range_shiftUp_imp j hβ)).elim
      change ∑' β, g β ≤ _
      rw [← (shiftUp_injective j).tsum_eq hg_supp]
      have hs2 : Summable (fun α ↦ ‖h.toLp α‖ ^ 2) := (lp_memℓp_two_iff _).mp (lp.memℓp h.toLp)
      have hs1 : Summable (fun α ↦ g (shiftUp j α)) :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_sq_coordShiftFun_shiftUp_le j h) hs2
      exact hs1.tsum_le_tsum (norm_sq_coordShiftFun_shiftUp_le j h) hs2)

private lemma coordShiftCLM_apply_eval {n : ℕ} (j : Fin n) (h : DruryArvesonSpace n)
    (z : unitBall n) : (coordShiftCLM j h) z = z.val j * h z := by
  rw [coe_apply, evalFun_of_mem_unitBall _ z.property, coe_apply]
  have hzero : ∀ β ∉ Set.range (shiftUp j),
      ((coordShiftCLM j h).toLp β / (√(druryArvesonWeight n β) : ℂ)) * ∏ i, z.val i ^ β i = 0 := by
    intro β hβ
    have hlp : (coordShiftCLM j h).toLp β = 0 := by
      change coordShiftFun j h β = 0; dsimp only [coordShiftFun]
      split_ifs with h0
      · rfl
      · exact (h0 (notMem_range_shiftUp_imp j hβ)).elim
    rw [hlp, zero_div, zero_mul]
  rw [← (shiftUp_injective j).tsum_eq (Function.support_subset_iff'.mpr hzero)]
  have hterm : ∀ α : Fin n → ℕ,
      ((coordShiftCLM j h).toLp (shiftUp j α) / (√(druryArvesonWeight n (shiftUp j α)) : ℂ)) *
          ∏ i, z.val i ^ (shiftUp j α) i =
        z.val j * ((h.toLp α / (√(druryArvesonWeight n α) : ℂ)) * ∏ i, z.val i ^ α i) := by
    intro α
    have hne : shiftUp j α j ≠ 0 := by simp [shiftUp]
    have hsum_up : ∑ i, shiftUp j α i = (∑ i, α i) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (shiftUp j α) (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, shiftUp j α i = ∑ i ∈ Finset.univ.erase j, α i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [shiftUp, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest, shiftUp, Function.update_self]; omega
    have hj_up : shiftUp j α j = α j + 1 := by simp [shiftUp]
    have hlp : (coordShiftCLM j h).toLp (shiftUp j α) =
        (√(((α j + 1 : ℕ) : ℝ) / (((∑ i, α i) + 1 : ℕ) : ℝ)) : ℂ) * h.toLp α := by
      change coordShiftFun j h (shiftUp j α) = _; dsimp only [coordShiftFun]
      split_ifs with h0
      · exact (hne h0).elim
      · rw [update_pred_shiftUp, hj_up, hsum_up]
    have hw_up : √(druryArvesonWeight n (shiftUp j α)) =
        √(((α j + 1 : ℕ) : ℝ) / (((∑ i, α i) + 1 : ℕ) : ℝ)) * √(druryArvesonWeight n α) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact congrArg Real.sqrt (druryArvesonWeight_update_succ j α)
    have hprod_z : ∏ i : Fin n, z.val i ^ (shiftUp j α) i =
        z.val j * ∏ i : Fin n, z.val i ^ α i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ z.val i ^ (shiftUp j α) i)
          (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ z.val i ^ α i) (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, z.val i ^ (shiftUp j α) i =
          ∏ i ∈ Finset.univ.erase j, z.val i ^ α i :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [shiftUp, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hj_up, pow_succ', hrest]; ring
    have hr_ne : (√(((α j + 1 : ℕ) : ℝ) / (((∑ i, α i) + 1 : ℕ) : ℝ)) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hlp, hw_up, Complex.ofReal_mul, hprod_z]; field_simp [hr_ne, sqrt_weight_ne_zero α]
  simp_rw [hterm, tsum_mul_left]; rw [evalFun_of_mem_unitBall h z.property]

/-- Every coordinate function `z ↦ z.1 j` is a multiplier of `DruryArvesonSpace n`. -/
theorem isMultiplier_coord (n : ℕ) (j : Fin n) :
    RKHS.IsMultiplier (DruryArvesonSpace n) (fun z : unitBall n ↦ z.val j) := by
  rw [RKHS.isMultiplier_iff]; exact fun h ↦ ⟨coordShiftCLM j h, coordShiftCLM_apply_eval j h⟩

/-- Each coordinate multiplier operator on `DruryArvesonSpace n` has operator norm `1`. -/
theorem opNorm_multiplierOp_coord_eq_one (n : ℕ) (j : Fin n) :
    ‖RKHS.multiplierOp (DruryArvesonSpace n) (isMultiplier_coord n j)‖ = 1 := by
  have heq :
      RKHS.multiplierOp (DruryArvesonSpace n) (isMultiplier_coord n j) = coordShiftCLM j := by
    refine ContinuousLinearMap.ext fun h ↦ RKHS.ext fun z ↦ ?_
    rw [RKHS.multiplierOp_apply_eval, coordShiftCLM_apply_eval]
  rw [heq]
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 : ‖coordShiftCLM j constOne‖ ≤
      ‖coordShiftCLM j‖ * ‖(constOne : DruryArvesonSpace n)‖ := ContinuousLinearMap.le_opNorm _ _
  have himg : coordShiftCLM j constOne = monomial (Pi.single j 1) := by
    refine RKHS.ext fun z ↦ ?_
    rw [coordShiftCLM_apply_eval, constOne_apply, mul_one, monomial_apply]
    symm
    refine (Finset.prod_eq_single j (fun i _ hij ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ j)).elim)).trans (by simp)
    simp [Pi.single_eq_of_ne hij]
  have hnorm_img : ‖monomial (Pi.single j 1)‖ = 1 := by
    rw [norm_monomial, druryArvesonWeight_single, Real.sqrt_one]
  rw [himg, hnorm_img, norm_constOne, mul_one] at h1; exact h1

/-- Concrete non-vacuity witness on `DruryArvesonSpace 2`: evaluates the reproducing kernel
`k_w = RKHS.kerFun (DruryArvesonSpace 2) w 1` at `w = (1/2, 0)` (giving `‖k_w‖^2 = 4/3`,
`k_w w = 4/3`, `k_w 0 = 1`), shows `f(z) = 2 + z_0` is a multiplier with
`M_f^* k_w = (5/2) k_w`, and computes `‖M_f‖ = 3`. -/
theorem fin2_witness :
    let wVec : EuclideanSpace ℂ (Fin 2) := !₂[(1 / 2 : ℂ), 0]
    ∃ hw : wVec ∈ unitBall 2,
      let w : unitBall 2 := ⟨wVec, hw⟩
      let z0 : unitBall 2 := ⟨0, zero_mem_unitBall 2⟩
      let kw : DruryArvesonSpace 2 := RKHS.kerFun (DruryArvesonSpace 2) w 1
      let f : unitBall 2 → ℂ := fun z ↦ 2 + z.val 0
      ‖kw‖ ^ 2 = 4 / 3 ∧
        kw w = 4 / 3 ∧
        kw z0 = 1 ∧
        ∃ hf : RKHS.IsMultiplier (DruryArvesonSpace 2) f,
          (RKHS.multiplierOp (DruryArvesonSpace 2) hf).adjoint kw = (5 / 2 : ℂ) • kw ∧
          ‖RKHS.multiplierOp (DruryArvesonSpace 2) hf‖ = 3 := by
  intro wVec
  have hwVec_sq : ‖wVec‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [wVec]; norm_num
  have hw : wVec ∈ unitBall 2 := by rw [mem_unitBall_iff]; nlinarith [norm_nonneg wVec]
  refine ⟨hw, ?_⟩
  intro w z0 kw f
  have hinner_ww : inner ℂ wVec wVec = (1 / 4 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) wVec]; norm_cast; rw [hwVec_sq]; norm_num
  have hnorm_kw : ‖kw‖ ^ 2 = 4 / 3 := by
    rw [norm_kerFun_eq]; change (1 - ‖wVec‖ ^ 2)⁻¹ = 4 / 3; rw [hwVec_sq]; norm_num
  have hkw_w : kw w = 4 / 3 := by
    rw [kerFun_apply_eval]; change (1 - inner ℂ wVec wVec)⁻¹ = 4 / 3; rw [hinner_ww]; norm_num
  have hkw_0 : kw z0 = 1 := by
    rw [kerFun_apply_eval]; change (1 - inner ℂ wVec 0)⁻¹ = 1
    rw [inner_zero_right wVec]; norm_num
  have hf : RKHS.IsMultiplier (DruryArvesonSpace 2) f :=
    (RKHS.isMultiplier_const (DruryArvesonSpace 2) (2 : ℂ)).add (isMultiplier_coord 2 0)
  refine ⟨hnorm_kw, hkw_w, hkw_0, hf, ?_, ?_⟩
  · have hfw : f w = (5 / 2 : ℂ) := by simp [f, w, wVec]; norm_num
    simpa only [hfw, map_div₀, map_ofNat] using RKHS.adjoint_multiplierOp_kerFun hf w
  · have hM_upper : ‖RKHS.multiplierOp (DruryArvesonSpace 2) hf‖ ≤ 3 := by
      have heq : RKHS.multiplierOp (DruryArvesonSpace 2) hf =
          RKHS.multiplierOp (DruryArvesonSpace 2)
            (RKHS.isMultiplier_const (DruryArvesonSpace 2) (2 : ℂ)) +
          RKHS.multiplierOp (DruryArvesonSpace 2) (isMultiplier_coord 2 0) := by
        rw [← RKHS.multiplierOp_add]
      rw [heq, RKHS.multiplierOp_const]
      calc ‖(2 : ℂ) • (1 : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2) +
              RKHS.multiplierOp (DruryArvesonSpace 2) (isMultiplier_coord 2 0)‖
          ≤ ‖(2 : ℂ) • (1 : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2)‖ +
              ‖RKHS.multiplierOp (DruryArvesonSpace 2) (isMultiplier_coord 2 0)‖ :=
            norm_add_le _ _
        _ ≤ ‖(2 : ℂ)‖ * ‖(1 : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2)‖ + 1 := by
            rw [opNorm_multiplierOp_coord_eq_one]; exact add_le_add (norm_smul_le _ _) le_rfl
        _ ≤ 2 * 1 + 1 := by
            have h1 : ‖(1 : DruryArvesonSpace 2 →L[ℂ] DruryArvesonSpace 2)‖ ≤ 1 :=
              ContinuousLinearMap.norm_id_le
            have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
            rw [h2]; linarith
        _ = 3 := by norm_num
    have hM_lower_w : 5 / 2 ≤ ‖RKHS.multiplierOp (DruryArvesonSpace 2) hf‖ := by
      have hle := RKHS.norm_le_opNorm_multiplierOp_of_exists_ne_zero hf (w := w)
        ⟨constOne, by rw [constOne_apply]; exact one_ne_zero⟩
      have hfw_norm : ‖f w‖ = 5 / 2 := by
        have hfw : f w = ((5 / 2 : ℝ) : ℂ) := by simp [f, w, wVec]; norm_num
        rw [hfw, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    refine le_antisymm hM_upper ?_
    by_contra hlt; push Not at hlt
    let r : ℝ := (‖RKHS.multiplierOp (DruryArvesonSpace 2) hf‖ - 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt : r < 1 := by dsimp [r]; linarith
    let zrVec : EuclideanSpace ℂ (Fin 2) := !₂[(r : ℂ), 0]
    have hzr_sq : ‖zrVec‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [zrVec, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hzr_mem : zrVec ∈ unitBall 2 := by rw [mem_unitBall_iff]; nlinarith [norm_nonneg zrVec]
    have hle := RKHS.norm_le_opNorm_multiplierOp_of_exists_ne_zero hf (w := ⟨zrVec, hzr_mem⟩)
      ⟨constOne, by rw [constOne_apply]; exact one_ne_zero⟩
    have hfzr : ‖f ⟨zrVec, hzr_mem⟩‖ = 2 + r := by
      have heq : f ⟨zrVec, hzr_mem⟩ = ((2 + r : ℝ) : ℂ) := by simp [f, zrVec]
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hfzr] at hle; dsimp [r] at hle; linarith

end MonomialsAndMultipliers

end DruryArvesonSpace

end Complex
