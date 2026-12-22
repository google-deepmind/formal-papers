module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeWeakLaw

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Row Fluctuation Operator, L^m Bounds, and Polynomial Domination

This module supplies the row-conditioning fluctuation operator `fluctRow`, `L^m` contraction and
Hölder bounds, and universal polynomial moment domination via `entrySum` for real symmetric
standard Wigner ensembles:

1. **Row fluctuation operator `fluctRow`** (`Q_i f = f - condExpRow ν i f`): commutation with
   unrelated row replacements, exact Schur identity
   `fluctRow ν i ((G^{(T)}_{ii})⁻¹) = H_{ii} - schurQuadFluct N x T z i`, and `L^m` bounds via
   Jensen and Fubini (`integral_norm_condExpRow_pow_le`, `integral_norm_fluctRow_pow_le`).
2. **Probability-space inequalities**: elementary `L²` Cauchy-Schwarz on events
   (`integral_set_le_sqrt_mul_sqrt`), multi-factor AM-GM Hölder (`integral_prod_norm_le`),
   `rpow_add_pow_le`, and product perturbation (`je_prod_add_le_prod_add_err`).
3. **Universal polynomial domination** (`entrySum`, `integral_entrySum_pow_le`,
   `norm_inv_minorRes_diag_le_entrySum`, `norm_diag_sub_schurQuadFluct_le_entrySum`).

## Main declarations

* `ProbabilityTheory.fluctRow`, `ProbabilityTheory.fluctRow_inv_minorRes_diag_eq`,
  `ProbabilityTheory.rowFluct_eq_fluctRow_inv_diag`,
  `ProbabilityTheory.integral_norm_condExpRow_pow_le`,
  `ProbabilityTheory.integral_norm_fluctRow_pow_le`: row fluctuation operator and `L^m` bounds.
* `ProbabilityTheory.integral_set_le_sqrt_mul_sqrt`, `ProbabilityTheory.integral_prod_norm_le`,
  `ProbabilityTheory.entrySum`, `ProbabilityTheory.integral_entrySum_pow_le`,
  `ProbabilityTheory.norm_inv_minorRes_diag_le_entrySum`,
  `ProbabilityTheory.norm_diag_sub_schurQuadFluct_le_entrySum`: Hölder and `entrySum` bounds.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Row Fluctuation Operator, `L^m` Bounds, and Polynomial Domination -/

section RowFluctuation

/-- Row-`i` fluctuation operator `Q_i f = f - condExpRow ν i f`. -/
def fluctRow {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) : ℂ :=
  f x - condExpRow ν i f x

/-- Definitional expansion of `fluctRow`. -/
theorem fluctRow_def {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    fluctRow ν i f x = f x - condExpRow ν i f x := by rfl

/-- `fluctRow` of the zero function vanishes. -/
@[simp]
theorem fluctRow_zero {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N) (x : UpperTri N → ℝ) :
    fluctRow ν i 0 x = 0 := by
  rw [fluctRow_def, condExpRow_def]; simp

/-- `fluctRow` is `ℂ`-linear in scalar multiplication. -/
theorem fluctRow_const_mul {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (c : ℂ) (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    fluctRow ν i (fun u ↦ c * f u) x = c * fluctRow ν i f x := by
  rw [fluctRow_def, fluctRow_def, condExpRow_def, condExpRow_def, integral_const_mul]
  ring

/-- `fluctRow` commutes with complex conjugation. -/
theorem fluctRow_conj {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    fluctRow ν i (fun u ↦ conj (f u)) x = conj (fluctRow ν i f x) := by
  rw [fluctRow_def, fluctRow_def, condExpRow_conj, map_sub]

/-- `fluctRow ν i f` is strongly measurable whenever `f` is strongly measurable. -/
theorem stronglyMeasurable_fluctRow {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) {f : (UpperTri N → ℝ) → ℂ}
    (hf : StronglyMeasurable f) : StronglyMeasurable (fluctRow ν i f) := by
  have heq : fluctRow ν i f = fun x ↦ f x - condExpRow ν i f x := rfl
  rw [heq]
  exact hf.sub (stronglyMeasurable_condExpRow i hf)

/-- `condExpRow ν j` preserves row-`k`-independence for EVERY pair `(j, k)`. -/
theorem condExpRow_replaceRow_other {N : ℕ} (ν : UpperTri N → Measure ℝ) (j k : Fin N)
    {f : (UpperTri N → ℝ) → ℂ} (hf : ∀ u w, f (replaceRow k u w) = f u)
    (x : UpperTri N → ℝ) (w : {p : UpperTri N // rowIncident k p} → ℝ) :
    condExpRow ν j f (replaceRow k x w) = condExpRow ν j f x := by
  rw [condExpRow_def, condExpRow_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  let w' : {p : UpperTri N // rowIncident k p} → ℝ :=
    fun p ↦ if hj : rowIncident j p.val then y ⟨p.val, hj⟩ else w p
  have hcomm : replaceRow j (replaceRow k x w) y = replaceRow k (replaceRow j x y) w' := by
    funext p
    rw [replaceRow_def, replaceRow_def, replaceRow_def, replaceRow_def]
    by_cases hj : rowIncident j p <;> by_cases hk : rowIncident k p <;> simp [w', hj, hk]
  dsimp only
  rw [hcomm, hf]

/-- `fluctRow ν j` preserves row-`k`-independence for EVERY pair `(j, k)`. -/
theorem fluctRow_replaceRow_other {N : ℕ} (ν : UpperTri N → Measure ℝ) (j k : Fin N)
    {f : (UpperTri N → ℝ) → ℂ} (hf : ∀ u w, f (replaceRow k u w) = f u)
    (x : UpperTri N → ℝ) (w : {p : UpperTri N // rowIncident k p} → ℝ) :
    fluctRow ν j f (replaceRow k x w) = fluctRow ν j f x := by
  rw [fluctRow_def, fluctRow_def, hf, condExpRow_replaceRow_other ν j k hf x w]

/-- Injectivity of `a ↦ upperTriIdx i a` for a fixed row `i`. -/
theorem upperTriIdx_injective_right {N : ℕ} (i : Fin N) :
    Function.Injective (fun a : Fin N ↦ upperTriIdx i a) := by
  intro a₁ a₂ h
  have hp := congrArg (fun q : UpperTri N ↦ q.val) h
  dsimp only at hp
  rw [upperTriIdx_def, upperTriIdx_def] at hp
  split_ifs at hp with h1 h2 h2
  · exact (Prod.mk.inj hp).2
  · have hEq := (Prod.mk.inj hp).1
    exact absurd (hEq ▸ le_rfl) h2
  · have hEq := (Prod.mk.inj hp).1
    exact absurd (hEq.symm ▸ le_rfl) h1
  · exact (Prod.mk.inj hp).1

/-- `upperTriIdx i a` is always incident to row `i`. -/
private lemma rowIncident_upperTriIdx {N : ℕ} (i a : Fin N) : rowIncident i (upperTriIdx i a) := by
  change (upperTriIdx i a).val.1 = i ∨ (upperTriIdx i a).val.2 = i
  rw [upperTriIdx_def]
  split_ifs <;> simp

/-- For `a ≠ i`, the upper-triangular index `upperTriIdx i a` is strictly off-diagonal. -/
private lemma upperTriIdx_strict_lt {N : ℕ} {i a : Fin N} (hne : a ≠ i) :
    (upperTriIdx i a).val.1 < (upperTriIdx i a).val.2 := by
  rw [upperTriIdx_def]
  split_ifs with h
  · exact lt_of_le_of_ne h hne.symm
  · exact lt_of_not_ge h

/-- Helper: integrability of a single coordinate under a finite product probability measure. -/
private lemma integrable_eval_of_memLp {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ a, IsProbabilityMeasure (μ a)] {a : ι} (hmem : MemLp id 1 (μ a)) :
    Integrable (fun y : ι → ℝ ↦ y a) (Measure.pi μ) :=
  integrable_eval (hmem.integrable (le_refl 1))

/-- Helper: product of two distinct mean-zero coordinates has zero expectation under
`Measure.pi`. -/
private lemma integral_eval_mul_eval_eq_zero {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (μ a)]
    {a b : ι} (hab : a ≠ b) (hzero : ∫ t, t ∂(μ a) = 0)
    (hma : MemLp id 1 (μ a)) (hmb : MemLp id 1 (μ b)) :
    Integrable (fun y : ι → ℝ ↦ y a * y b) (Measure.pi μ) ∧
      ∫ y : ι → ℝ, y a * y b ∂(Measure.pi μ) = 0 := by
  classical
  let g : ι → ℝ → ℝ := fun c t ↦ if c = a ∨ c = b then t else 1
  have hprod : (fun y : ι → ℝ ↦ y a * y b) = fun y ↦ ∏ c : ι, g c (y c) := by
    funext y
    have hsub : ∏ c : ι, g c (y c) = ∏ c ∈ ({a, b} : Finset ι), g c (y c) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [g, hc.1, hc.2]
    rw [hsub, Finset.prod_pair hab]
    simp [g]
  have hint : Integrable (fun y : ι → ℝ ↦ ∏ c : ι, g c (y c)) (Measure.pi μ) := by
    refine Integrable.fintype_prod fun c ↦ ?_
    dsimp only [g]
    split_ifs with hc
    · rcases hc with rfl | rfl
      · exact hma.integrable (le_refl 1)
      · exact hmb.integrable (le_refl 1)
    · exact integrable_const 1
  rw [hprod]
  refine ⟨hint, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  simpa [g] using hzero

/-- Helper: `condExpRow ν i` of `symmMatrixOfUpper N u i i` is `0`. -/
private lemma condExpRow_symmMatrixOfUpper_diag_eq_zero {N : ℕ}
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) (i : Fin N) (x : UpperTri N → ℝ) :
    condExpRow ν i (fun u ↦ symmMatrixOfUpper N u i i) x = 0 := by
  rw [isStandardRealWignerFamily_def] at hW
  rcases hW with ⟨hprob, hzero, _, _, hmom⟩
  rw [condExpRow_def]
  let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let p0 : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i i, rowIncident_upperTriIdx i i⟩
  have hfun : (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦
      symmMatrixOfUpper N (replaceRow i x y) i i) = fun y ↦ (y p0 : ℂ) := by
    funext y
    rw [symmMatrixOfUpper_def, replaceRow_apply_of_mem i x y p0.property]
  have hint0 : Integrable (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦ y p0)
      (Measure.pi νRow) :=
    integrable_eval_of_memLp (μ := νRow) (by simpa using ((hmom 1 (le_refl 1)).2 p0.val).1)
  have hof := Complex.ofRealCLM.integral_comp_comm hint0
  simp only [Complex.ofRealCLM_apply] at hof
  have heval : ∫ y, y p0 ∂(Measure.pi νRow) = ∫ t, t ∂(ν p0.val) := integral_eval
  change ∫ y, symmMatrixOfUpper N (replaceRow i x y) i i ∂(Measure.pi νRow) = 0
  rw [hfun, hof, heval, hzero p0.val, Complex.ofReal_zero]

/-- Helper: `condExpRow ν i` of `schurQuadFluct N u T z i` is `0`. -/
private lemma condExpRow_schurQuadFluct_eq_zero {N : ℕ}
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) (T : Finset (Fin N)) (z : ℂ) (i : Fin N)
    (x : UpperTri N → ℝ) :
    condExpRow ν i (fun u ↦ schurQuadFluct N u T z i) x = 0 := by
  rw [isStandardRealWignerFamily_def] at hW
  rcases hW with ⟨hprob, hzero, hoff, _, hmom⟩
  let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let G : Fin N → Fin N → ℂ := fun a b ↦
    Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a b
  have hG_indep : ∀ y a b,
      Matrix.jMinRes (symmMatrixOfUpper N (replaceRow i x y)) (insert i T) z a b = G a b :=
    fun y a b ↦ congrFun (congrFun
      (minorRes_symmMatrixOfUpper_replaceRow (Finset.mem_insert_self i T) x y z) a) b
  have hreal_int : ∀ a b : Fin N,
      Integrable (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦
        y ⟨upperTriIdx i a, rowIncident_upperTriIdx i a⟩ *
          y ⟨upperTriIdx i b, rowIncident_upperTriIdx i b⟩) (Measure.pi νRow) := fun a b ↦ by
    let pa : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i a, rowIncident_upperTriIdx i a⟩
    let pb : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i b, rowIncident_upperTriIdx i b⟩
    by_cases hab : a = b
    · subst hab
      have hmp := measurePreserving_eval νRow pa
      have hmem2 := ((hmom 2 (by norm_num)).2 pa.val).1
      have hsq : Integrable (fun t : ℝ ↦ t * t) (ν pa.val) := by
        have hn := hmem2.integrable_norm_pow two_ne_zero
        refine hn.mono' (continuous_id.mul continuous_id).measurable.aestronglyMeasurable ?_
        filter_upwards with t
        simp [Real.norm_eq_abs, sq]
      exact hmp.integrable_comp_of_integrable hsq
    · have hpne : pa ≠ pb := fun h ↦
        hab (upperTriIdx_injective_right i (congrArg Subtype.val h))
      exact (integral_eval_mul_eval_eq_zero (μ := νRow) hpne (hzero pa.val)
        (by simpa using ((hmom 1 (le_refl 1)).2 pa.val).1)
        (by simpa using ((hmom 1 (le_refl 1)).2 pb.val).1)).1
  have hterm_int : ∀ a b : Fin N, Integrable (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦
      symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
        symmMatrixOfUpper N (replaceRow i x y) b i) (Measure.pi νRow) := fun a b ↦ by
    let pa : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i a, rowIncident_upperTriIdx i a⟩
    let pb : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i b, rowIncident_upperTriIdx i b⟩
    have hfun : (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦
        symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
          symmMatrixOfUpper N (replaceRow i x y) b i) =
        fun y ↦ G a b * ((y pa * y pb : ℝ) : ℂ) := by
      funext y
      rw [symmMatrixOfUpper_def, symmMatrixOfUpper_def, upperTriIdx_comm b i,
        replaceRow_apply_of_mem i x y pa.property, replaceRow_apply_of_mem i x y pb.property]
      push_cast; ring
    rw [hfun]
    exact (hreal_int a b).ofReal.const_mul (G a b)
  have hterm_val : ∀ a b : Fin N,
      ∫ y : {p : UpperTri N // rowIncident i p} → ℝ,
        symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
          symmMatrixOfUpper N (replaceRow i x y) b i ∂(Measure.pi νRow) =
        if a = b then ((N : ℂ)⁻¹) * G a a else 0 := fun a b ↦ by
    let pa : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i a, rowIncident_upperTriIdx i a⟩
    let pb : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i b, rowIncident_upperTriIdx i b⟩
    have hfun : (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦
        symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
          symmMatrixOfUpper N (replaceRow i x y) b i) =
        fun y ↦ G a b * ((y pa * y pb : ℝ) : ℂ) := by
      funext y
      rw [symmMatrixOfUpper_def, symmMatrixOfUpper_def, upperTriIdx_comm b i,
        replaceRow_apply_of_mem i x y pa.property, replaceRow_apply_of_mem i x y pb.property]
      push_cast; ring
    have hof := Complex.ofRealCLM.integral_comp_comm (hreal_int a b)
    simp only [Complex.ofRealCLM_apply] at hof
    rw [hfun, integral_const_mul, hof]
    split_ifs with hab
    · subst hab
      by_cases hai : a = i
      · subst hai
        have hG0 : G a a = 0 :=
          Matrix.minorRes_apply_of_mem_left _ (Finset.mem_insert_self a T) a
        rw [hG0, zero_mul, mul_zero]
      · have hsq : ∫ y, y pa * y pa ∂(Measure.pi νRow) = ∫ t, t ^ 2 ∂(ν pa.val) := by
          simpa only [sq] using
            (integral_comp_eval (μ := νRow) (i := pa) (f := fun t : ℝ ↦ t ^ 2)
              (continuous_pow 2).aestronglyMeasurable)
        rw [hsq, hoff pa.val (upperTriIdx_strict_lt hai)]
        push_cast; ring
    · have hpne : pa ≠ pb := fun h ↦
        hab (upperTriIdx_injective_right i (congrArg Subtype.val h))
      rw [(integral_eval_mul_eval_eq_zero (μ := νRow) hpne (hzero pa.val)
        (by simpa using ((hmom 1 (le_refl 1)).2 pa.val).1)
        (by simpa using ((hmom 1 (le_refl 1)).2 pb.val).1)).2,
        Complex.ofReal_zero, mul_zero]
  rw [condExpRow_def]
  have hfun : (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦
      schurQuadFluct N (replaceRow i x y) T z i) =
      fun y ↦ (∑ a : Fin N, ∑ b : Fin N,
        symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
          symmMatrixOfUpper N (replaceRow i x y) b i) -
        ((N : ℂ)⁻¹) * ∑ a : Fin N, G a a := by
    funext y
    rw [schurQuadFluct_def]
    simp_rw [hG_indep y]
  rw [hfun, integral_sub
      (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b)
      (integrable_const _)]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b]
  have hsum_eq : ∑ a : Fin N, ∫ y, (∑ b : Fin N,
      symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
        symmMatrixOfUpper N (replaceRow i x y) b i) ∂(Measure.pi νRow) =
      ((N : ℂ)⁻¹) * ∑ a : Fin N, G a a := by
    calc ∑ a : Fin N, ∫ y, (∑ b : Fin N,
            symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
              symmMatrixOfUpper N (replaceRow i x y) b i) ∂(Measure.pi νRow)
        = ∑ a : Fin N, ∑ b : Fin N, ∫ y,
            symmMatrixOfUpper N (replaceRow i x y) i a * G a b *
              symmMatrixOfUpper N (replaceRow i x y) b i ∂(Measure.pi νRow) :=
          Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hterm_int a b
      _ = ∑ a : Fin N, ∑ b : Fin N, (if a = b then ((N : ℂ)⁻¹) * G a a else 0) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hterm_val a b
      _ = ∑ a : Fin N, ((N : ℂ)⁻¹) * G a a := by simp
      _ = ((N : ℂ)⁻¹) * ∑ a : Fin N, G a a := (Finset.mul_sum _ _ _).symm
  rw [hsum_eq, integral_const, probReal_univ, one_smul, sub_self]

/-- **Exact row-fluctuation Schur identity**: for `i ∉ T` and `z.im ≠ 0`,
`fluctRow ν i ((G^{(T)}_{ii})⁻¹) x = H_{ii}(x) - schurQuadFluct N x T z i`. -/
theorem fluctRow_inv_minorRes_diag_eq {N : ℕ} {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) {T : Finset (Fin N)} {z : ℂ} (hz : z.im ≠ 0)
    {i : Fin N} (hi : i ∉ T) (x : UpperTri N → ℝ) :
    fluctRow ν i (fun u ↦ (Matrix.jMinRes (symmMatrixOfUpper N u) T z i i)⁻¹) x =
      symmMatrixOfUpper N x i i - schurQuadFluct N x T z i := by
  have hprob : ∀ p, IsProbabilityMeasure (ν p) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hmom := by rw [isStandardRealWignerFamily_def] at hW; exact hW.2.2.2.2
  let f₁ : (UpperTri N → ℝ) → ℂ := fun u ↦ symmMatrixOfUpper N u i i
  let f₂ : (UpperTri N → ℝ) → ℂ := fun u ↦ schurQuadFluct N u T z i
  let f₃ : (UpperTri N → ℝ) → ℂ := fun u ↦
    -z - ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N u) (insert i T) z a a
  have hdecomp : (fun u ↦ (Matrix.jMinRes (symmMatrixOfUpper N u) T z i i)⁻¹) =
      fun u ↦ f₁ u - f₂ u + f₃ u := by
    funext u
    have hsch := (isHermitian_symmMatrixOfUpper N u).inv_minorRes_diag_eq (T := T) hz hi
    dsimp only [f₁, f₂, f₃]
    rw [hsch, schurQuadFluct_def]
    ring
  let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  have hf₁_int : Integrable (fun y ↦ f₁ (replaceRow i x y)) (Measure.pi νRow) := by
    let p0 : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i i, rowIncident_upperTriIdx i i⟩
    have hfun : (fun y ↦ f₁ (replaceRow i x y)) = fun y ↦ (y p0 : ℂ) := by
      funext y; dsimp only [f₁]; rw [symmMatrixOfUpper_def, replaceRow_apply_of_mem i x y
          p0.property]
    rw [hfun]
    exact (integrable_eval_of_memLp (μ := νRow)
      (by simpa using ((hmom 1 (le_refl 1)).2 p0.val).1)).ofReal
  have hf₂_int : Integrable (fun y ↦ f₂ (replaceRow i x y)) (Measure.pi νRow) := by
    let G : Fin N → Fin N → ℂ := fun a b ↦
      Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a b
    have hfun : (fun y ↦ f₂ (replaceRow i x y)) =
        fun y ↦ (∑ a : Fin N, ∑ b : Fin N,
          G a b * ((y ⟨upperTriIdx i a, rowIncident_upperTriIdx i a⟩ *
            y ⟨upperTriIdx i b, rowIncident_upperTriIdx i b⟩ : ℝ) : ℂ)) -
          ((N : ℂ)⁻¹) * ∑ a : Fin N, G a a := by
      funext y
      dsimp only [f₂]
      rw [schurQuadFluct_def]
      have hG : ∀ a b, Matrix.jMinRes (symmMatrixOfUpper N (replaceRow i x y))
          (insert i T) z a b = G a b := fun a b ↦
        congrFun (congrFun
          (minorRes_symmMatrixOfUpper_replaceRow (Finset.mem_insert_self i T) x y z) a) b
      simp_rw [hG, symmMatrixOfUpper_def, upperTriIdx_comm _ i]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [replaceRow_apply_of_mem i x y (rowIncident_upperTriIdx i a),
        replaceRow_apply_of_mem i x y (rowIncident_upperTriIdx i b)]
      push_cast; ring
    rw [hfun]
    refine Integrable.sub (integrable_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun b _ ↦ Integrable.const_mul ?_ _) (integrable_const _)
    let pa : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i a, rowIncident_upperTriIdx i a⟩
    let pb : {p : UpperTri N // rowIncident i p} := ⟨upperTriIdx i b, rowIncident_upperTriIdx i b⟩
    have hreal : Integrable (fun y : {p : UpperTri N // rowIncident i p} → ℝ ↦ y pa * y pb)
        (Measure.pi νRow) := by
      by_cases hab : a = b
      · subst hab
        have hmp := measurePreserving_eval νRow pa
        have hmem2 := ((hmom 2 (by norm_num)).2 pa.val).1
        have hsq : Integrable (fun t : ℝ ↦ t * t) (ν pa.val) := by
          refine (hmem2.integrable_norm_pow two_ne_zero).mono'
            (continuous_id.mul continuous_id).measurable.aestronglyMeasurable ?_
          filter_upwards with t; simp [Real.norm_eq_abs, sq]
        exact hmp.integrable_comp_of_integrable hsq
      · have hpne : pa ≠ pb := fun h ↦
          hab (upperTriIdx_injective_right i (congrArg Subtype.val h))
        exact (integral_eval_mul_eval_eq_zero (μ := νRow) hpne
          ((isStandardRealWignerFamily_def N ν c₂ μ).mp hW |>.2.1 pa.val)
          (by simpa using ((hmom 1 (le_refl 1)).2 pa.val).1)
          (by simpa using ((hmom 1 (le_refl 1)).2 pb.val).1)).1
    exact hreal.ofReal
  have hf₃_indep : ∀ y, f₃ (replaceRow i x y) = f₃ x := fun y ↦ by
    dsimp only [f₃]
    simp_rw [minorRes_symmMatrixOfUpper_replaceRow (Finset.mem_insert_self i T) x y z]
  have hf₃_int : Integrable (fun y ↦ f₃ (replaceRow i x y)) (Measure.pi νRow) := by
    simp_rw [hf₃_indep]; exact integrable_const _
  have hf₁₂_int : Integrable (fun y ↦ f₁ (replaceRow i x y) - f₂ (replaceRow i x y))
      (Measure.pi νRow) := hf₁_int.sub hf₂_int
  rw [fluctRow_def, condExpRow_def]
  have hval := congrFun hdecomp x
  have hint_eq : ∫ y, (Matrix.jMinRes (symmMatrixOfUpper N (replaceRow i x y)) T z i i)⁻¹
        ∂(Measure.pi νRow) =
      ∫ y, (f₁ (replaceRow i x y) - f₂ (replaceRow i x y) + f₃ (replaceRow i x y))
        ∂(Measure.pi νRow) := by
    simp_rw [congrFun hdecomp]
  change (Matrix.jMinRes (symmMatrixOfUpper N x) T z i i)⁻¹ -
      ∫ y, (Matrix.jMinRes (symmMatrixOfUpper N (replaceRow i x y)) T z i i)⁻¹
        ∂(Measure.pi νRow) = _
  rw [hval, hint_eq, integral_add hf₁₂_int hf₃_int, integral_sub hf₁_int hf₂_int]
  have h1 : ∫ y, f₁ (replaceRow i x y) ∂(Measure.pi νRow) = 0 := by
    rw [← condExpRow_def]; exact condExpRow_symmMatrixOfUpper_diag_eq_zero hW i x
  have h2 : ∫ y, f₂ (replaceRow i x y) ∂(Measure.pi νRow) = 0 := by
    rw [← condExpRow_def]; exact condExpRow_schurQuadFluct_eq_zero hW T z i x
  have h3 : ∫ y, f₃ (replaceRow i x y) ∂(Measure.pi νRow) = f₃ x := by
    rw [← condExpRow_def]; exact condExpRow_eq_of_indep i hf₃_indep
  rw [h1, h2, h3]
  ring

/-- Special case `T = ∅`: `jeRowFluct N x z i = fluctRow ν i ((G^{(∅)}_{ii})⁻¹) x`. -/
theorem rowFluct_eq_fluctRow_inv_diag {N : ℕ} {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) {z : ℂ} (hz : z.im ≠ 0)
    (i : Fin N) (x : UpperTri N → ℝ) :
    jeRowFluct N x z i =
      fluctRow ν i (fun u ↦ (Matrix.jMinRes (symmMatrixOfUpper N u) ∅ z i i)⁻¹) x := by
  rw [jeRowFluct_def, fluctRow_inv_minorRes_diag_eq hW hz (Finset.notMem_empty i) x]

/-- Product-space split equivalence for `rowIncident i` (local helper). -/
private lemma measurePreserving_rowIncident_split_aux {N : ℕ} (ν : UpperTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) :
    let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
    let νRest : {p : UpperTri N // ¬ rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowIncident i))
      (Measure.pi ν) ((Measure.pi νRow).prod (Measure.pi νRest)) := by
  intro νRow νRest
  have hmp0 := measurePreserving_piEquivPiSubtypeProd ν (rowIncident i)
  have hmeas_eq : ((@Measure.pi _ _ (Subtype.fintype (rowIncident i)) _ fun p ↦ ν p.val).prod
        (Measure.pi fun p ↦ ν p.val)) = (Measure.pi νRow).prod (Measure.pi νRest) := by
    congr!
  exact hmeas_eq ▸ hmp0

/-- **`L^m` contraction of `condExpRow`** via Jensen + Fubini. -/
theorem integral_norm_condExpRow_pow_le {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) {f : (UpperTri N → ℝ) → ℂ}
    {m : ℕ} (hm : 1 ≤ m) (hf : StronglyMeasurable f)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ m) (Measure.pi ν)) :
    Integrable (fun x ↦ ‖condExpRow ν i f x‖ ^ m) (Measure.pi ν) ∧
      ∫ x, ‖condExpRow ν i f x‖ ^ m ∂(Measure.pi ν) ≤ ∫ x, ‖f x‖ ^ m ∂(Measure.pi ν) := by
  let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let νRest : {p : UpperTri N // ¬ rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowIncident i)
  have hmp := measurePreserving_rowIncident_split_aux ν i
  have hreass : ∀ x y, replaceRow i x y = e.symm (y, (e x).2) := fun x y ↦ by
    funext p
    rw [replaceRow_def]
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
  have hfe_int : Integrable (fun z ↦ ‖f (e.symm z)‖ ^ m)
      ((Measure.pi νRow).prod (Measure.pi νRest)) := by
    have hcomp : Integrable ((fun z ↦ ‖f (e.symm z)‖ ^ m) ∘ e) (Measure.pi ν) := by
      simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hint
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp
  let G : (UpperTri N → ℝ) → ℝ := fun x ↦
    ∫ y, ‖f (replaceRow i x y)‖ ^ m ∂(Measure.pi νRow)
  have hG_eq : ∀ x, G x = ∫ y, ‖f (e.symm (y, (e x).2))‖ ^ m ∂(Measure.pi νRow) := fun x ↦ by
    dsimp only [G]; simp_rw [hreass x]
  have hG_int : Integrable G (Measure.pi ν) := by
    have h1 : Integrable (fun z₂ ↦ ∫ y, ‖f (e.symm (y, z₂))‖ ^ m ∂(Measure.pi νRow))
        (Measure.pi νRest) := hfe_int.integral_prod_right
    have hmp2 : MeasurePreserving (fun x ↦ (e x).2) (Measure.pi ν) (Measure.pi νRest) :=
      (MeasureTheory.measurePreserving_snd (μ := Measure.pi νRow) (ν := Measure.pi νRest)).comp hmp
    simpa only [Function.comp_def, ← hG_eq] using hmp2.integrable_comp_of_integrable h1
  have hae_int : ∀ᵐ x ∂(Measure.pi ν),
      Integrable (fun y ↦ ‖f (replaceRow i x y)‖ ^ m) (Measure.pi νRow) := by
    have hmp2 : MeasurePreserving (fun x ↦ (e x).2) (Measure.pi ν) (Measure.pi νRest) :=
      (MeasureTheory.measurePreserving_snd (μ := Measure.pi νRow) (ν := Measure.pi νRest)).comp hmp
    have h1 := hmp2.quasiMeasurePreserving.ae hfe_int.prod_left_ae
    filter_upwards [h1] with x hx
    simpa only [← hreass x] using hx
  have hG_val : ∫ x, G x ∂(Measure.pi ν) = ∫ x, ‖f x‖ ^ m ∂(Measure.pi ν) := by
    have hc := integral_condExpRow i (f := fun u ↦ ((‖f u‖ ^ m : ℝ) : ℂ)) hint.ofReal
    have hG_c : (fun x ↦ condExpRow ν i (fun u ↦ ((‖f u‖ ^ m : ℝ) : ℂ)) x) =ᵐ[Measure.pi ν]
        fun x ↦ (G x : ℂ) := by
      filter_upwards [hae_int] with x hx
      rw [condExpRow_def]
      have hof := Complex.ofRealCLM.integral_comp_comm hx
      simp only [Complex.ofRealCLM_apply] at hof
      exact hof
    rw [integral_congr_ae hG_c] at hc
    have hof1 := Complex.ofRealCLM.integral_comp_comm hG_int
    have hof2 := Complex.ofRealCLM.integral_comp_comm hint
    simp only [Complex.ofRealCLM_apply] at hof1 hof2
    rw [hof1, hof2] at hc
    exact Complex.ofReal_injective hc
  have hae_le : ∀ᵐ x ∂(Measure.pi ν), ‖condExpRow ν i f x‖ ^ m ≤ G x := by
    filter_upwards [hae_int] with x hx
    have hx1 : Integrable (fun y ↦ ‖f (replaceRow i x y)‖) (Measure.pi νRow) := by
      have hsm : AEStronglyMeasurable (fun y ↦ ‖f (replaceRow i x y)‖) (Measure.pi νRow) :=
        (hf.comp_measurable ((continuous_replaceRow i).comp
          (continuous_const.prodMk continuous_id)).measurable).norm.aestronglyMeasurable
      refine ((integrable_const (1 : ℝ)).add hx).mono' hsm (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [Pi.add_apply]
      by_cases h1 : ‖f (replaceRow i x y)‖ ≤ 1
      · linarith [pow_nonneg (norm_nonneg (f (replaceRow i x y))) m]
      · push Not at h1
        have hpow : ‖f (replaceRow i x y)‖ ≤ ‖f (replaceRow i x y)‖ ^ m :=
          calc ‖f (replaceRow i x y)‖ = ‖f (replaceRow i x y)‖ ^ 1 := (pow_one _).symm
            _ ≤ ‖f (replaceRow i x y)‖ ^ m := pow_le_pow_right₀ h1.le hm
        linarith
    have hjen : (∫ y, ‖f (replaceRow i x y)‖ ∂(Measure.pi νRow)) ^ m ≤ G x :=
      (convexOn_pow m).map_integral_le (continuous_pow m).continuousOn isClosed_Ici
        (ae_of_all _ fun y ↦ norm_nonneg _) hx1 hx
    have hnorm : ‖condExpRow ν i f x‖ ≤ ∫ y, ‖f (replaceRow i x y)‖ ∂(Measure.pi νRow) :=
      norm_condExpRow_le ν i f x
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm m).trans hjen
  have hint_lhs : Integrable (fun x ↦ ‖condExpRow ν i f x‖ ^ m) (Measure.pi ν) := by
    refine hG_int.mono' ((stronglyMeasurable_condExpRow i hf).norm.pow m).aestronglyMeasurable ?_
    filter_upwards [hae_le] with x hx
    rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
  exact ⟨hint_lhs, (integral_mono_ae hint_lhs hG_int hae_le).trans_eq hG_val⟩

/-- Elementary norm-difference power bound: `‖a - b‖ ^ m ≤ 2 ^ m * (‖a‖ ^ m + ‖b‖ ^ m)`. -/
theorem norm_sub_pow_le_two_pow (a b : ℂ) (m : ℕ) :
    ‖a - b‖ ^ m ≤ (2 : ℝ) ^ m * (‖a‖ ^ m + ‖b‖ ^ m) := by
  have h1 : ‖a - b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    have htri := norm_sub_le a b
    linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  calc ‖a - b‖ ^ m
      ≤ (2 * max ‖a‖ ‖b‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) h1 m
    _ = (2 : ℝ) ^ m * (max ‖a‖ ‖b‖) ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (‖a‖ ^ m + ‖b‖ ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖a‖ ‖b‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg a) m]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg b) m]

/-- **`L^m` bound for `fluctRow`**: `∫ ‖Q_i f‖^m ≤ 2^{m+1} * ∫ ‖f‖^m`. -/
theorem integral_norm_fluctRow_pow_le {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) {f : (UpperTri N → ℝ) → ℂ}
    {m : ℕ} (hm : 1 ≤ m) (hf : StronglyMeasurable f)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ m) (Measure.pi ν)) :
    Integrable (fun x ↦ ‖fluctRow ν i f x‖ ^ m) (Measure.pi ν) ∧
      ∫ x, ‖fluctRow ν i f x‖ ^ m ∂(Measure.pi ν) ≤
        (2 : ℝ) ^ (m + 1) * ∫ x, ‖f x‖ ^ m ∂(Measure.pi ν) := by
  obtain ⟨hc_int, hc_le⟩ := integral_norm_condExpRow_pow_le i hm hf hint
  have hdom : ∀ x, ‖fluctRow ν i f x‖ ^ m ≤
      (2 : ℝ) ^ m * (‖f x‖ ^ m + ‖condExpRow ν i f x‖ ^ m) := fun x ↦ by
    rw [fluctRow_def]; exact norm_sub_pow_le_two_pow _ _ m
  have hsum_int : Integrable (fun x ↦ (2 : ℝ) ^ m * (‖f x‖ ^ m + ‖condExpRow ν i f x‖ ^ m))
      (Measure.pi ν) := (hint.add hc_int).const_mul _
  have hfl_int : Integrable (fun x ↦ ‖fluctRow ν i f x‖ ^ m) (Measure.pi ν) := by
    refine hsum_int.mono' ((stronglyMeasurable_fluctRow i hf).norm.pow m).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
    exact hdom x
  refine ⟨hfl_int, ?_⟩
  calc ∫ x, ‖fluctRow ν i f x‖ ^ m ∂(Measure.pi ν)
      ≤ ∫ x, (2 : ℝ) ^ m * (‖f x‖ ^ m + ‖condExpRow ν i f x‖ ^ m) ∂(Measure.pi ν) :=
        integral_mono hfl_int hsum_int hdom
    _ = (2 : ℝ) ^ m * ((∫ x, ‖f x‖ ^ m ∂(Measure.pi ν)) +
          ∫ x, ‖condExpRow ν i f x‖ ^ m ∂(Measure.pi ν)) := by
        rw [integral_const_mul, integral_add hint hc_int]
    _ ≤ (2 : ℝ) ^ m * ((∫ x, ‖f x‖ ^ m ∂(Measure.pi ν)) + ∫ x, ‖f x‖ ^ m ∂(Measure.pi ν)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hc_le _) (by positivity)
    _ = (2 : ℝ) ^ (m + 1) * ∫ x, ‖f x‖ ^ m ∂(Measure.pi ν) := by rw [pow_succ]; ring

/-- Elementary `L²` Cauchy-Schwarz bound on an event `s`:
`∫ x in s, g x ∂μ ≤ √(∫ x, g x ^ 2 ∂μ) * √(μ.real s)` for nonnegative `g`. -/
theorem integral_set_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) {g : α → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_meas : StronglyMeasurable g)
    (hg_sq : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x in s, g x ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) * Real.sqrt (μ.real s) := by
  have hg_int : Integrable g μ := by
    refine ((integrable_const (1 : ℝ)).add hg_sq).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn x)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (g x - 1)]
  set I : ℝ := ∫ x, g x ^ 2 ∂μ
  set P : ℝ := μ.real s
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hP_nn : 0 ≤ P := measureReal_nonneg
  rcases eq_or_lt_of_le hP_nn with hP0 | hPpos
  · have hμ0 : μ s = 0 := by
      have h1 : (μ s).toReal = 0 := hP0.symm
      exact (ENNReal.toReal_eq_zero_iff (μ s)).mp h1 |>.resolve_right (measure_ne_top μ s)
    rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
    positivity
  · rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
    · have hae0 : (fun x ↦ g x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg_sq).mp hI0.symm
      have hae_g : g =ᵐ[μ] 0 := by
        filter_upwards [hae0] with x hx
        exact sq_eq_zero_iff.mp hx
      have hzero : ∫ x in s, g x ∂μ = 0 := by
        rw [← integral_indicator hs]
        have h0 : s.indicator g =ᵐ[μ] 0 := by
          filter_upwards [hae_g] with x hx
          by_cases hxs : x ∈ s <;> simp [hxs, hx]
        rw [integral_congr_ae h0]; simp
      rw [hzero]; positivity
    · let a : ℝ := Real.sqrt P / Real.sqrt I
      have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr hPpos) (Real.sqrt_pos.mpr hIpos)
      have hpt : ∀ x, s.indicator g x ≤
          (a / 2) * g x ^ 2 + (1 / (2 * a)) * s.indicator (1 : α → ℝ) x := fun x ↦ by
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, Pi.one_apply, mul_one]
          have hsq : 0 ≤ (Real.sqrt a * g x - 1 / Real.sqrt a) ^ 2 := sq_nonneg _
          have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
          have hexp : (Real.sqrt a * g x - 1 / Real.sqrt a) ^ 2 =
              a * g x ^ 2 - 2 * g x + 1 / a := by
            rw [sub_sq, mul_pow, Real.sq_sqrt ha_pos.le, div_pow, one_pow,
              Real.sq_sqrt ha_pos.le]
            field_simp [hne]
          linarith [show (1 / (2 * a) : ℝ) = (1 / a) / 2 by ring]
        · simp only [Set.indicator_of_notMem hxs, mul_zero, add_zero]
          positivity
      have hind_int : Integrable (s.indicator (1 : α → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hs
      rw [← integral_indicator hs]
      calc ∫ x, s.indicator g x ∂μ
          ≤ ∫ x, ((a / 2) * g x ^ 2 + (1 / (2 * a)) * s.indicator (1 : α → ℝ) x) ∂μ :=
            integral_mono (hg_int.indicator hs) ((hg_sq.const_mul _).add (hind_int.const_mul _)) hpt
        _ = (a / 2) * I + (1 / (2 * a)) * P := by
            rw [integral_add (hg_sq.const_mul _) (hind_int.const_mul _),
              integral_const_mul, integral_const_mul, integral_indicator_one hs]
        _ = Real.sqrt I * Real.sqrt P := by
            dsimp only [a]
            have h1 : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hIpos).ne'
            have h2 : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
            field_simp [h1, h2]
            nlinarith [Real.sq_sqrt hI_nn, Real.sq_sqrt hP_nn]

/-- Multi-factor `L^m` Hölder inequality on a probability space via AM-GM:
if `∫ ‖a r x‖^m ≤ B r ^ m` for `r : Fin m`, then `∫ ‖∏ r, a r x‖ ≤ ∏ r, B r`. -/
theorem integral_prod_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : ℕ} (hm : 1 ≤ m) {a : Fin m → α → ℂ} {B : Fin m → ℝ}
    (hB_nn : ∀ r, 0 ≤ B r) (ha_meas : ∀ r, StronglyMeasurable (a r))
    (ha_int : ∀ r, Integrable (fun x ↦ ‖a r x‖ ^ m) μ)
    (ha_le : ∀ r, ∫ x, ‖a r x‖ ^ m ∂μ ≤ B r ^ m) :
    Integrable (fun x ↦ ∏ r : Fin m, a r x) μ ∧
      ∫ x, ‖∏ r : Fin m, a r x‖ ∂μ ≤ ∏ r : Fin m, B r := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hprod_sm : StronglyMeasurable (fun x ↦ ∏ r : Fin m, a r x) := by
    have heq : (∏ r : Fin m, a r) = fun x ↦ ∏ r : Fin m, a r x := by
      funext x; exact Finset.prod_apply x Finset.univ a
    rw [← heq]
    exact Finset.stronglyMeasurable_prod Finset.univ fun r _ ↦ ha_meas r
  have hamgm_base : ∀ x, ‖∏ r : Fin m, a r x‖ ≤ ((m : ℝ)⁻¹) * ∑ r : Fin m, ‖a r x‖ ^ m := fun x ↦ by
    rw [norm_prod]
    have h1 := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
      (w := fun _ : Fin m ↦ (m : ℝ)⁻¹) (z := fun r : Fin m ↦ ‖a r x‖ ^ m)
      (fun _ _ ↦ by positivity)
      (by simp [hm_pos.ne'])
      (fun r _ ↦ pow_nonneg (norm_nonneg _) m)
    have hlhs : ∏ r : Fin m, (‖a r x‖ ^ m) ^ ((m : ℝ)⁻¹) = ∏ r : Fin m, ‖a r x‖ := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hm_pos.ne',
        Real.rpow_one]
    rw [hlhs, ← Finset.mul_sum] at h1
    exact h1
  have hprod_int : Integrable (fun x ↦ ∏ r : Fin m, a r x) μ :=
    ((integrable_finsetSum _ fun r _ ↦ ha_int r).const_mul _).mono'
      hprod_sm.aestronglyMeasurable (ae_of_all _ hamgm_base)
  refine ⟨hprod_int, ?_⟩
  by_cases hzero : ∃ r : Fin m, B r = 0
  · obtain ⟨r0, hr0⟩ := hzero
    have hint0 : ∫ x, ‖a r0 x‖ ^ m ∂μ = 0 :=
      le_antisymm ((ha_le r0).trans (by rw [hr0, zero_pow (by omega)]))
        (integral_nonneg fun x ↦ pow_nonneg (norm_nonneg _) m)
    have hae0 : (fun x ↦ ‖a r0 x‖ ^ m) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ pow_nonneg (norm_nonneg _) m) (ha_int r0)).mp hint0
    have hae_prod : (fun x ↦ ‖∏ r : Fin m, a r x‖) =ᵐ[μ] 0 := by
      filter_upwards [hae0] with x hx
      have h0 : ‖a r0 x‖ = 0 := eq_zero_of_pow_eq_zero hx
      rw [norm_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ r0) h0
    rw [integral_congr_ae hae_prod]
    simp only [Pi.zero_apply, integral_zero]
    exact Finset.prod_nonneg fun r _ ↦ hB_nn r
  · push Not at hzero
    have hB_pos : ∀ r, 0 < B r := fun r ↦ lt_of_le_of_ne (hB_nn r) (Ne.symm (hzero r))
    have hP_pos : 0 < ∏ r : Fin m, B r := Finset.prod_pos fun r _ ↦ hB_pos r
    have hpt : ∀ x, ‖∏ r : Fin m, a r x‖ / ∏ r : Fin m, B r ≤
        ((m : ℝ)⁻¹) * ∑ r : Fin m, (‖a r x‖ / B r) ^ m := fun x ↦ by
      rw [norm_prod, ← Finset.prod_div_distrib]
      have h1 := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
        (w := fun _ : Fin m ↦ (m : ℝ)⁻¹) (z := fun r : Fin m ↦ (‖a r x‖ / B r) ^ m)
        (fun _ _ ↦ by positivity)
        (by simp [hm_pos.ne'])
        (fun r _ ↦ pow_nonneg (div_nonneg (norm_nonneg _) (hB_nn r)) m)
      have hlhs : ∏ r : Fin m, ((‖a r x‖ / B r) ^ m) ^ ((m : ℝ)⁻¹) =
          ∏ r : Fin m, (‖a r x‖ / B r) := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (norm_nonneg _) (hB_nn r)),
          mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
      rw [hlhs, ← Finset.mul_sum] at h1
      exact h1
    have hdiv_int : ∀ r, Integrable (fun x ↦ (‖a r x‖ / B r) ^ m) μ := fun r ↦ by
      simp_rw [div_pow]; exact (ha_int r).div_const _
    have hint_div : (∫ x, ‖∏ r : Fin m, a r x‖ ∂μ) / (∏ r : Fin m, B r) ≤ 1 := by
      calc (∫ x, ‖∏ r : Fin m, a r x‖ ∂μ) / (∏ r : Fin m, B r)
          = ∫ x, ‖∏ r : Fin m, a r x‖ / ∏ r : Fin m, B r ∂μ := (integral_div _ _).symm
        _ ≤ ∫ x, ((m : ℝ)⁻¹) * ∑ r : Fin m, (‖a r x‖ / B r) ^ m ∂μ :=
            integral_mono (hprod_int.norm.div_const _)
              ((integrable_finsetSum _ fun r _ ↦ hdiv_int r).const_mul _) hpt
        _ = ((m : ℝ)⁻¹) * ∑ r : Fin m, (∫ x, ‖a r x‖ ^ m ∂μ) / B r ^ m := by
            rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ hdiv_int r]
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [div_pow]; exact integral_div _ _
        _ ≤ ((m : ℝ)⁻¹) * ∑ _r : Fin m, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
            exact (div_le_one (pow_pos (hB_pos r) m)).mpr (ha_le r)
        _ = 1 := by simp [hm_pos.ne']
    exact (div_le_one hP_pos).mp hint_div

/-- Subadditivity of `(·) ^ (1 / k)` on nonnegative reals: `(a ^ k + R) ^ (1/k) ≤ a + R ^ (1/k)`. -/
theorem rpow_add_pow_le {a R : ℝ} {k : ℕ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hk : 1 ≤ k) :
    (a ^ k + R) ^ ((k : ℝ)⁻¹) ≤ a + R ^ ((k : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow_ge : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ k + y ^ k ≤ (x + y) ^ k := fun x y hx hy ↦ by
    clear ha hR hk_pos
    induction k with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h1 := ih hn
        rw [pow_succ, pow_succ, pow_succ]
        nlinarith [pow_nonneg hx n, pow_nonneg hy n]
  have hstep : a ^ k + R ≤ (a + R ^ ((k : ℝ)⁻¹)) ^ k := by
    have hRk : (R ^ ((k : ℝ)⁻¹)) ^ k = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    calc a ^ k + R = a ^ k + (R ^ ((k : ℝ)⁻¹)) ^ k := by rw [hRk]
      _ ≤ (a + R ^ ((k : ℝ)⁻¹)) ^ k := hpow_ge a (R ^ ((k : ℝ)⁻¹)) ha (Real.rpow_nonneg hR _)
  calc (a ^ k + R) ^ ((k : ℝ)⁻¹)
      ≤ ((a + R ^ ((k : ℝ)⁻¹)) ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hstep (by positivity)
    _ = a + R ^ ((k : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hk_pos.ne',
          Real.rpow_one]

/-- Perturbation bound for a finite product:
`∏ r : Fin m, (b r + δ) ≤ (∏ r, b r) + (m : ℝ) * (M + δ) ^ (m - 1) * δ` when `0 ≤ b r ≤ M`. -/
theorem je_prod_add_le_prod_add_err {m : ℕ} (b : Fin m → ℝ) {M δ : ℝ}
    (hb_nn : ∀ r, 0 ≤ b r) (hb_le : ∀ r, b r ≤ M) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    ∏ r : Fin m, (b r + δ) ≤ (∏ r : Fin m, b r) + (m : ℝ) * (M + δ) ^ (m - 1) * δ := by
  have hprod_bound : ∀ {k : ℕ} (f : Fin k → ℝ), (∀ r, 0 ≤ f r) → (∀ r, f r ≤ M + δ) →
      ∏ r : Fin k, f r ≤ (M + δ) ^ k := fun {k} f hf0 hfle ↦ by
    induction k with
    | zero => simp
    | succ k' ihk =>
      rw [Fin.prod_univ_succ, pow_succ']
      exact mul_le_mul (hfle 0) (ihk (fun r ↦ f r.succ) (fun r ↦ hf0 r.succ)
        (fun r ↦ hfle r.succ)) (Finset.prod_nonneg fun r _ ↦ hf0 r.succ) (by linarith)
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hih := ih (fun r ↦ b r.succ) (fun r ↦ hb_nn r.succ) (fun r ↦ hb_le r.succ)
    have hprod_le : ∏ r : Fin n, (b r.succ + δ) ≤ (M + δ) ^ n :=
      hprod_bound (fun r : Fin n ↦ b r.succ + δ) (fun r ↦ by linarith [hb_nn r.succ])
        (fun r ↦ by linarith [hb_le r.succ])
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hpow_step : (M + δ) * (M + δ) ^ (n - 1) = (M + δ) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      have h1 : b 0 * (∏ r : Fin n, (b r.succ + δ)) ≤
          b 0 * (∏ r : Fin n, b r.succ) + (n : ℝ) * (M + δ) ^ n * δ := by
        calc b 0 * (∏ r : Fin n, (b r.succ + δ))
            ≤ b 0 * ((∏ r : Fin n, b r.succ) + (n : ℝ) * (M + δ) ^ (n - 1) * δ) :=
              mul_le_mul_of_nonneg_left hih (hb_nn 0)
          _ = b 0 * (∏ r : Fin n, b r.succ) + (n : ℝ) * (b 0 * (M + δ) ^ (n - 1)) * δ := by ring
          _ ≤ b 0 * (∏ r : Fin n, b r.succ) + (n : ℝ) * ((M + δ) * (M + δ) ^ (n - 1)) * δ := by
              have hb0 : b 0 ≤ M + δ := by linarith [hb_le 0]
              have hnn : 0 ≤ (n : ℝ) * (M + δ) ^ (n - 1) * δ := by positivity
              nlinarith
          _ = b 0 * (∏ r : Fin n, b r.succ) + (n : ℝ) * (M + δ) ^ n * δ := by rw [hpow_step]
      have h2 : δ * (∏ r : Fin n, (b r.succ + δ)) ≤ (M + δ) ^ n * δ := by
        nlinarith [mul_le_mul_of_nonneg_left hprod_le hδ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Universal polynomial domination functional `entrySum N x = 1 + ∑ q, |x q|`. -/
def entrySum (N : ℕ) (x : UpperTri N → ℝ) : ℝ :=
  1 + ∑ q : UpperTri N, |x q|

/-- Definitional expansion of `entrySum`. -/
theorem entrySum_def (N : ℕ) (x : UpperTri N → ℝ) :
    entrySum N x = 1 + ∑ q : UpperTri N, |x q| := by rfl

/-- `entrySum N x ≥ 1` everywhere. -/
theorem one_le_entrySum (N : ℕ) (x : UpperTri N → ℝ) : 1 ≤ entrySum N x := by
  rw [entrySum_def]
  linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun q : UpperTri N ↦ |x q|)
    (fun q _ ↦ abs_nonneg _)]

/-- Continuity of `entrySum N`. -/
theorem continuous_entrySum (N : ℕ) : Continuous (entrySum N) := by
  change Continuous (fun x : UpperTri N → ℝ ↦ 1 + ∑ q : UpperTri N, |x q|)
  exact continuous_const.add (continuous_finsetSum _ fun q _ ↦
    continuous_abs.comp (continuous_apply q))

/-- Pointwise bound `|x q| ≤ entrySum N x`. -/
theorem abs_apply_le_entrySum (N : ℕ) (x : UpperTri N → ℝ) (q : UpperTri N) :
    |x q| ≤ entrySum N x := by
  rw [entrySum_def]
  have h1 : |x q| ≤ ∑ p : UpperTri N, |x p| :=
    Finset.single_le_sum (f := fun p : UpperTri N ↦ |x p|)
      (fun p _ ↦ abs_nonneg _) (Finset.mem_univ q)
  linarith

/-- Row-sum bound `∑ a, |x (upperTriIdx c a)| ≤ entrySum N x`. -/
theorem sum_abs_upperTriIdx_le_entrySum (N : ℕ) (x : UpperTri N → ℝ) (c : Fin N) :
    ∑ a : Fin N, |x (upperTriIdx c a)| ≤ entrySum N x := by
  rw [entrySum_def]
  have hle : ∑ a : Fin N, |x (upperTriIdx c a)| ≤ ∑ q : UpperTri N, |x q| := by
    rw [← Finset.sum_image (f := fun q : UpperTri N ↦ |x q|)
      (g := fun a : Fin N ↦ upperTriIdx c a) (fun a₁ _ a₂ _ h ↦ upperTriIdx_injective_right c h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun q _ _ ↦ abs_nonneg _)
  linarith

/-- Universal `L^M` moment bound for `entrySum N x` under any standard real Wigner family. -/
theorem integral_entrySum_pow_le {N : ℕ} (hN : 1 ≤ N) {ν : UpperTri N → Measure ℝ}
    {c₂ : ℝ} {μ : ℕ → ℝ} (hW : IsStandardRealWignerFamily N ν c₂ μ) {M : ℕ} (hM : 1 ≤ M) :
    Integrable (fun x : UpperTri N → ℝ ↦ entrySum N x ^ M) (Measure.pi ν) ∧
      ∫ x : UpperTri N → ℝ, entrySum N x ^ M ∂(Measure.pi ν) ≤
        (2 * (N : ℝ) ^ 2) ^ (M + 1) * (1 + μ M) := by
  rw [isStandardRealWignerFamily_def] at hW
  rcases hW with ⟨hprob, _, _, _, hmom⟩
  obtain ⟨hμpos, hμbd⟩ := hmom M hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcard : Fintype.card (UpperTri N) ≤ N ^ 2 := by
    calc Fintype.card (UpperTri N)
        ≤ Fintype.card (Fin N × Fin N) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = N ^ 2 := by simp [sq]
  have hcard_r : (Fintype.card (UpperTri N) : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hcard
  have hK_le : (1 : ℝ) + (Fintype.card (UpperTri N) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    linarith
  have hdom : ∀ x : UpperTri N → ℝ, entrySum N x ^ M ≤
      (2 * (N : ℝ) ^ 2) ^ M * (1 + ∑ q : UpperTri N, |x q| ^ M) := fun x ↦ by
    let K : ℝ := 1 + (Fintype.card (UpperTri N) : ℝ)
    have hKpos : 0 < K := by dsimp only [K]; positivity
    have hconv := (convexOn_pow M (𝕜 := ℝ)).map_sum_le
      (t := Finset.univ (α := Option (UpperTri N)))
      (w := fun _ ↦ K⁻¹)
      (p := fun o : Option (UpperTri N) ↦ match o with | none => 1 | some q => |x q|)
      (fun _ _ ↦ by positivity)
      (by simp [K, hKpos.ne', add_comm])
      (fun o _ ↦ by cases o <;> simp [Set.mem_Ici])
    have hlhs : (∑ o : Option (UpperTri N), K⁻¹ •
        (match o with | none => (1 : ℝ) | some q => |x q|)) = K⁻¹ * entrySum N x := by
      simp only [smul_eq_mul, ← Finset.mul_sum, Fintype.sum_option, entrySum_def]
    have hrhs : (∑ o : Option (UpperTri N), K⁻¹ •
        (match o with | none => (1 : ℝ) | some q => |x q|) ^ M) =
        K⁻¹ * (1 + ∑ q : UpperTri N, |x q| ^ M) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, Fintype.sum_option, one_pow]
    rw [hlhs, hrhs, mul_pow] at hconv
    have hpowK : entrySum N x ^ M ≤ K ^ (M - 1) * (1 + ∑ q : UpperTri N, |x q| ^ M) := by
      have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hKpos.le M)
      have h1 : K ^ M * ((K⁻¹) ^ M * entrySum N x ^ M) = entrySum N x ^ M := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hKpos.ne', one_pow, one_mul]
      have hKM : K ^ M = K ^ (M - 1) * K := by
        rw [← pow_succ, Nat.sub_add_cancel hM]
      have h2 : K ^ M * (K⁻¹ * (1 + ∑ q : UpperTri N, |x q| ^ M)) =
          K ^ (M - 1) * (1 + ∑ q : UpperTri N, |x q| ^ M) := by
        rw [← mul_assoc, hKM, mul_assoc (K ^ (M - 1)) K K⁻¹, mul_inv_cancel₀ hKpos.ne', mul_one]
      linarith
    have hK_pow : K ^ (M - 1) ≤ (2 * (N : ℝ) ^ 2) ^ M := by
      have hK1 : 1 ≤ K := by
        dsimp only [K]
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (UpperTri N))]
      calc K ^ (M - 1) ≤ K ^ M := pow_le_pow_right₀ hK1 (Nat.sub_le M 1)
        _ ≤ (2 * (N : ℝ) ^ 2) ^ M := pow_le_pow_left₀ hKpos.le hK_le M
    have hsn : 0 ≤ ∑ q : UpperTri N, |x q| ^ M := Finset.sum_nonneg fun q _ ↦ by positivity
    exact hpowK.trans (mul_le_mul_of_nonneg_right hK_pow (by linarith))
  have hq_int : ∀ q : UpperTri N, Integrable (fun x : UpperTri N → ℝ ↦ |x q| ^ M) (Measure.pi ν) ∧
      ∫ x : UpperTri N → ℝ, |x q| ^ M ∂(Measure.pi ν) ≤ μ M := fun q ↦ by
    obtain ⟨hmem, hbd⟩ := hμbd q
    have hmp := measurePreserving_eval ν q
    have h1d : Integrable (fun t : ℝ ↦ |t| ^ M) (ν q) := by
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by omega)
    refine ⟨hmp.integrable_comp_of_integrable h1d, ?_⟩
    rw [integral_comp_eval (μ := ν) (i := q) (f := fun t : ℝ ↦ |t| ^ M)
      (continuous_abs.pow M).aestronglyMeasurable]
    have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by rw [Real.le_sqrt (by norm_num) hNpos.le]; linarith
    have hpow1 : (1 : ℝ) ≤ (Real.sqrt (N : ℝ)) ^ M := one_le_pow₀ hsqrt1
    have hle : ∀ t : ℝ, |t| ^ M ≤ |Real.sqrt (N : ℝ) * t| ^ M := fun t ↦ by
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hNpos), mul_pow]
      nlinarith [pow_nonneg (abs_nonneg t) M]
    have h1d_sc : Integrable (fun t : ℝ ↦ |Real.sqrt (N : ℝ) * t| ^ M) (ν q) := by
      have hsc := hmem.const_mul (Real.sqrt (N : ℝ))
      simpa [Real.norm_eq_abs] using hsc.integrable_norm_pow (by omega)
    exact (integral_mono h1d h1d_sc hle).trans hbd
  have hsum_int : Integrable (fun x : UpperTri N → ℝ ↦
      (2 * (N : ℝ) ^ 2) ^ M * (1 + ∑ q : UpperTri N, |x q| ^ M)) (Measure.pi ν) :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum _ fun q _ ↦ (hq_int q).1)).const_mul _
  have hint : Integrable (fun x : UpperTri N → ℝ ↦ entrySum N x ^ M) (Measure.pi ν) := by
    refine hsum_int.mono' ((continuous_entrySum N).pow M).measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg ((zero_le_one).trans (one_le_entrySum N x)) M)]
    exact hdom x
  refine ⟨hint, ?_⟩
  calc ∫ x, entrySum N x ^ M ∂(Measure.pi ν)
      ≤ ∫ x, (2 * (N : ℝ) ^ 2) ^ M * (1 + ∑ q : UpperTri N, |x q| ^ M) ∂(Measure.pi ν) :=
        integral_mono hint hsum_int hdom
    _ = (2 * (N : ℝ) ^ 2) ^ M * (1 + ∑ q : UpperTri N, ∫ x, |x q| ^ M ∂(Measure.pi ν)) := by
        rw [integral_const_mul, integral_add (integrable_const _)
          (integrable_finsetSum _ fun q _ ↦ (hq_int q).1), integral_const, probReal_univ,
          one_smul, integral_finsetSum _ fun q _ ↦ (hq_int q).1]
    _ ≤ (2 * (N : ℝ) ^ 2) ^ M * (1 + (Fintype.card (UpperTri N) : ℝ) * μ M) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hs : ∑ q : UpperTri N, ∫ x, |x q| ^ M ∂(Measure.pi ν) ≤
            ∑ _q : UpperTri N, μ M := Finset.sum_le_sum fun q _ ↦ (hq_int q).2
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
        linarith
    _ ≤ (2 * (N : ℝ) ^ 2) ^ M * ((2 * (N : ℝ) ^ 2) * (1 + μ M)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (1 : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
        nlinarith
    _ = (2 * (N : ℝ) ^ 2) ^ (M + 1) * (1 + μ M) := by rw [pow_succ]; ring

/-- Helper: unconditional `entrySum` bound on the Schur quadratic form
`∑ a, ∑ b, H_{c a} G^{(insert c T)}_{a b} H_{b c}`. -/
private lemma norm_schurQuad_le_entrySum {N : ℕ} (hN : 1 ≤ N) (x : UpperTri N → ℝ)
    (T : Finset (Fin N)) {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (c : Fin N) :
    ‖∑ a : Fin N, ∑ b : Fin N,
      symmMatrixOfUpper N x c a * Matrix.jMinRes (symmMatrixOfUpper N x) (insert c T) z a b *
        symmMatrixOfUpper N x b c‖ ≤ (N : ℝ) * entrySum N x ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hz_pos : 0 < z.im := (inv_pos.mpr hNpos).trans_le hz_lo
  have hinv_im : z.im⁻¹ ≤ (N : ℝ) := by rw [inv_le_comm₀ hz_pos hNpos]; exact hz_lo
  calc ‖∑ a : Fin N, ∑ b : Fin N,
          symmMatrixOfUpper N x c a *
            Matrix.jMinRes (symmMatrixOfUpper N x) (insert c T) z a b *
            symmMatrixOfUpper N x b c‖
      ≤ ∑ a : Fin N, ∑ b : Fin N,
          ‖symmMatrixOfUpper N x c a *
            Matrix.jMinRes (symmMatrixOfUpper N x) (insert c T) z a b *
            symmMatrixOfUpper N x b c‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ ≤ ∑ a : Fin N, ∑ b : Fin N,
          |x (upperTriIdx c a)| * (N : ℝ) * |x (upperTriIdx c b)| := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_mul, norm_mul, symmMatrixOfUpper_def, symmMatrixOfUpper_def,
          upperTriIdx_comm b c, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hG := (isHermitian_symmMatrixOfUpper N x).norm_minorRes_apply_le
          (insert c T) hz_pos.ne' a b
        rw [abs_of_pos hz_pos] at hG
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hG.trans hinv_im) (abs_nonneg _)) (abs_nonneg _)
    _ = (N : ℝ) * (∑ a : Fin N, |x (upperTriIdx c a)|) *
          (∑ b : Fin N, |x (upperTriIdx c b)|) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by ring
    _ ≤ (N : ℝ) * entrySum N x * entrySum N x := by
        have hs := sum_abs_upperTriIdx_le_entrySum N x c
        have hS_nn : 0 ≤ entrySum N x := zero_le_one.trans (one_le_entrySum N x)
        have hsn : 0 ≤ ∑ a : Fin N, |x (upperTriIdx c a)| :=
          Finset.sum_nonneg fun a _ ↦ abs_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs hNpos.le) hs hsn
          (mul_nonneg hNpos.le hS_nn)
    _ = (N : ℝ) * entrySum N x ^ 2 := by ring

/-- Unconditional pointwise bound on `‖(G^{(T)}_{cc})⁻¹‖` in terms of `entrySum N x`. -/
theorem norm_inv_minorRes_diag_le_entrySum {N : ℕ} (hN : 1 ≤ N) (x : UpperTri N → ℝ)
    {T : Finset (Fin N)} {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (hz_hi : z.im ≤ 10)
    (hre : |z.re| ≤ (N : ℝ)) {c : Fin N} (hc : c ∉ T) :
    ‖(Matrix.jMinRes (symmMatrixOfUpper N x) T z c c)⁻¹‖ ≤
      13 * (N : ℝ) * entrySum N x ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz_pos : 0 < z.im := (inv_pos.mpr hNpos).trans_le hz_lo
  have hS1 : 1 ≤ entrySum N x := one_le_entrySum N x
  have hS_sq : entrySum N x ≤ entrySum N x ^ 2 := by nlinarith
  have h1_sq : 1 ≤ entrySum N x ^ 2 := by nlinarith
  have hz_norm : ‖z‖ ≤ 11 * (N : ℝ) := by
    have htri : ‖z‖ ≤ |z.re| + |z.im| := by
      have h1 : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
      calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [← h1]
        _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_pos hz_pos] at htri
    linarith
  have hsch := (isHermitian_symmMatrixOfUpper N x).inv_minorRes_diag_eq (T := T) hz_pos.ne' hc
  rw [hsch]
  have hquad := norm_schurQuad_le_entrySum hN x T hz_lo c
  have hHcc : ‖symmMatrixOfUpper N x c c‖ ≤ entrySum N x := by
    rw [symmMatrixOfUpper_def, Complex.norm_real, Real.norm_eq_abs]
    exact abs_apply_le_entrySum N x _
  have htri1 := norm_sub_le (symmMatrixOfUpper N x c c - z)
    (∑ a : Fin N, ∑ b : Fin N, symmMatrixOfUpper N x c a *
      Matrix.jMinRes (symmMatrixOfUpper N x) (insert c T) z a b * symmMatrixOfUpper N x b c)
  have htri2 := norm_sub_le (symmMatrixOfUpper N x c c) z
  nlinarith

/-- Unconditional pointwise bound on `‖H_{ii} - schurQuadFluct N x T z i‖` via `entrySum N x`. -/
theorem norm_diag_sub_schurQuadFluct_le_entrySum {N : ℕ} (hN : 1 ≤ N) (x : UpperTri N → ℝ)
    (T : Finset (Fin N)) {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (i : Fin N) :
    ‖symmMatrixOfUpper N x i i - schurQuadFluct N x T z i‖ ≤
      3 * (N : ℝ) * entrySum N x ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz_pos : 0 < z.im := (inv_pos.mpr hNpos).trans_le hz_lo
  have hinv_im : z.im⁻¹ ≤ (N : ℝ) := by rw [inv_le_comm₀ hz_pos hNpos]; exact hz_lo
  have hS1 : 1 ≤ entrySum N x := one_le_entrySum N x
  have hS_sq : entrySum N x ≤ entrySum N x ^ 2 := by nlinarith
  have h1_sq : 1 ≤ entrySum N x ^ 2 := by nlinarith
  have hquad := norm_schurQuad_le_entrySum hN x T hz_lo i
  have htr : ‖((N : ℂ)⁻¹) * ∑ a : Fin N,
      Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a‖ ≤ (N : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a‖
        ≤ (N : ℝ)⁻¹ * ∑ a : Fin N, ‖Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _a : Fin N, (N : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
          have hG := (isHermitian_symmMatrixOfUpper N x).norm_minorRes_apply_le
            (insert i T) hz_pos.ne' a a
          rw [abs_of_pos hz_pos] at hG; exact hG.trans hinv_im
      _ = (N : ℝ) := by simp [hNpos.ne']
  have hHii : ‖symmMatrixOfUpper N x i i‖ ≤ entrySum N x := by
    rw [symmMatrixOfUpper_def, Complex.norm_real, Real.norm_eq_abs]
    exact abs_apply_le_entrySum N x _
  rw [schurQuadFluct_def]
  have h1 := norm_sub_le (symmMatrixOfUpper N x i i)
    ((∑ a : Fin N, ∑ b : Fin N, symmMatrixOfUpper N x i a *
      Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a b * symmMatrixOfUpper N x b i) -
      ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a)
  have h2 := norm_sub_le
    (∑ a : Fin N, ∑ b : Fin N, symmMatrixOfUpper N x i a *
      Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a b * symmMatrixOfUpper N x b i)
    (((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a)
  nlinarith

end RowFluctuation

end ProbabilityTheory

end
