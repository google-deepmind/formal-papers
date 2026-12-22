module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeHVector
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeLefschetz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# McMullen--Timorin Wall-Crossing Hodge--Riemann Invariance

Algebraic and geometric wall-crossing engine for McMullen (1993) / Timorin (1999) on
`Convex.SimplePolytopeType`: ambient volume polynomials and circuit uniqueness, wall
nondegeneracy and volume-polynomial jump across a simple `(n + 1)`-circuit wall, and signature-based
wall-crossing invariance of `SatisfiesHodgeRiemann`. All proofs use standard Lean axioms only.
-/

public section
namespace PaperLib.Convex
open PaperLib _root_.Convex
open Filter MeasureTheory
open scoped Pointwise RealInnerProductSpace Topology
attribute [local instance] MvPolynomial.gradedAlgebra
namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-! ### Part 1: Ambient volume polynomial, powers of linear forms, and circuit polynomials -/

/-- The volume polynomial of `T : SimplePolytopeType n M` embedded into `MvPolynomial (Fin N) ℝ`
along an index map `ι : Fin M → Fin N`. -/
@[expose] noncomputable def ambientVolumePoly {n M N : ℕ} (T : SimplePolytopeType n M)
    (ι : Fin M → Fin N) : MvPolynomial (Fin N) ℝ := MvPolynomial.rename ι (volumePoly T)

theorem ambientVolumePoly_def {n M N : ℕ} (T : SimplePolytopeType n M) (ι : Fin M → Fin N) :
    (ambientVolumePoly T) ι = MvPolynomial.rename ι (volumePoly T) := rfl

/-- `T.ambientVolumePoly ι` is homogeneous of degree `n`. -/
theorem isHomogeneous_ambientVolumePoly {n M N : ℕ} (T : SimplePolytopeType n M)
    (ι : Fin M → Fin N) : ((ambientVolumePoly T) ι).IsHomogeneous n :=
  (isHomogeneous_volumePoly T).rename_isHomogeneous

/-- Evaluating `T.ambientVolumePoly ι` at `h` equals evaluating `T.volumePoly` at `h ∘ ι`. -/
@[simp, grind =]
theorem eval_ambientVolumePoly {n M N : ℕ} (T : SimplePolytopeType n M) (ι : Fin M → Fin N)
    (h : Fin N → ℝ) :
    MvPolynomial.eval h ((ambientVolumePoly T) ι) = MvPolynomial.eval (h ∘ ι) (volumePoly T) := by
  rw [ambientVolumePoly_def, MvPolynomial.eval_rename]

/-- Partial derivative of `T.ambientVolumePoly ι` with respect to an active variable `ι k`. -/
theorem pderiv_ambientVolumePoly_apply {n M N : ℕ} (T : SimplePolytopeType n M)
    {ι : Fin M → Fin N} (hι : Function.Injective ι) (k : Fin M) :
    MvPolynomial.pderiv (ι k) ((ambientVolumePoly T) ι) =
      MvPolynomial.rename ι (MvPolynomial.pderiv k (volumePoly T)) :=
  MvPolynomial.pderiv_rename hι k (volumePoly T)

/-- Partial derivative of `T.ambientVolumePoly ι` vanishes on variables outside `Set.range ι`. -/
theorem pderiv_ambientVolumePoly_of_notMem_range {n M N : ℕ} (T : SimplePolytopeType n M)
    (ι : Fin M → Fin N) {j : Fin N} (hj : j ∉ Set.range ι) :
    MvPolynomial.pderiv j ((ambientVolumePoly T) ι) = 0 :=
  MvPolynomial.pderiv_rename_eq_zero_of_notMem_range hj (volumePoly T)

/-- Translation invariance of `T.ambientVolumePoly ι` in the ambient normal system `u`. -/
theorem sum_inner_smul_pderiv_ambientVolumePoly {n M N : ℕ} (T : SimplePolytopeType n M)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) {u : Fin N → EuclideanSpace ℝ (Fin n)}
    {ι : Fin M → Fin N} (hι : Function.Injective ι) (hu : ∀ k : Fin M, T.normals k = u (ι k))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin N, ⟪v, u i⟫ • MvPolynomial.pderiv i ((ambientVolumePoly T) ι) = 0 := by
  classical
  have hzero_out : ∀ i : Fin N, i ∉ Finset.univ.image ι →
      ⟪v, u i⟫ • MvPolynomial.pderiv i ((ambientVolumePoly T) ι) = 0 := fun i hi ↦ by
    rw [(pderiv_ambientVolumePoly_of_notMem_range T) ι fun ⟨k, hk⟩ ↦
      hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩), smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hzero_out i hi),
    Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
  have hsum : ∑ k : Fin M, ⟪v, u (ι k)⟫ • MvPolynomial.pderiv (ι k) ((ambientVolumePoly T) ι) =
      MvPolynomial.rename ι
        (∑ k : Fin M, ⟪v, T.normals k⟫ • MvPolynomial.pderiv k (volumePoly T)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(pderiv_ambientVolumePoly_apply T) hι k, hu k, map_smul]
  rw [hsum, (sum_inner_smul_pderiv_volumePoly T) hn hne v, map_zero]

private lemma polyDiffOp_rename_apply {M N : ℕ} {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (P Q : MvPolynomial (Fin M) ℝ) :
    polyDiffOp (MvPolynomial.rename ι P) (MvPolynomial.rename ι Q) =
      MvPolynomial.rename ι (polyDiffOp P Q) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P k hP =>
    rw [map_mul, MvPolynomial.rename_X, polyDiffOp_mul, polyDiffOp_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, polyDiffOp_X, polyDiffOp_X]
    change polyDiffOp (MvPolynomial.rename ι P)
        (MvPolynomial.pderiv (ι k) (MvPolynomial.rename ι Q)) =
      MvPolynomial.rename ι (polyDiffOp P (MvPolynomial.pderiv k Q))
    rw [MvPolynomial.pderiv_rename hι k Q, hP]

private noncomputable def restrictVarAlgHom {M N : ℕ} (ι : Fin M → Fin N) :
    MvPolynomial (Fin N) ℝ →ₐ[ℝ] MvPolynomial (Fin M) ℝ := by
  classical
  exact MvPolynomial.aeval fun i : Fin N ↦
    if h : ∃ k : Fin M, ι k = i then (MvPolynomial.X h.choose : MvPolynomial (Fin M) ℝ) else 0

private lemma restrictVarAlgHom_X_apply {M N : ℕ} {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (k : Fin M) : restrictVarAlgHom ι (MvPolynomial.X (ι k)) = MvPolynomial.X k := by
  classical
  rw [restrictVarAlgHom, MvPolynomial.aeval_X]; split_ifs with h
  · exact congrArg MvPolynomial.X (hι h.choose_spec)
  · exact absurd ⟨k, rfl⟩ h

private lemma restrictVarAlgHom_X_of_notMem {M N : ℕ} (ι : Fin M → Fin N) {j : Fin N}
    (hj : j ∉ Set.range ι) : restrictVarAlgHom ι (MvPolynomial.X j) = 0 := by
  classical
  rw [restrictVarAlgHom, MvPolynomial.aeval_X]; split_ifs with h
  · exact absurd h hj
  · rfl

private lemma restrictVarAlgHom_rename {M N : ℕ} {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (P : MvPolynomial (Fin M) ℝ) : restrictVarAlgHom ι (MvPolynomial.rename ι P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [restrictVarAlgHom] | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k hP => rw [map_mul, MvPolynomial.rename_X, map_mul, hP, restrictVarAlgHom_X_apply hι k]

private lemma isHomogeneous_restrictVarAlgHom {M N k : ℕ} (ι : Fin M → Fin N)
    {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous k) :
    (restrictVarAlgHom ι P).IsHomogeneous k := by
  classical
  have h1 : ∀ i : Fin N, (restrictVarAlgHom ι (MvPolynomial.X i)).IsHomogeneous 1 := fun i ↦ by
    rw [restrictVarAlgHom, MvPolynomial.aeval_X]; split_ifs
    · exact MvPolynomial.isHomogeneous_X ℝ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hdeg : ∑ i ∈ e.support, e i = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, show restrictVarAlgHom ι (MvPolynomial.C (P.coeff e)) =
    MvPolynomial.C (P.coeff e) by simp [restrictVarAlgHom], Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ e.support, restrictVarAlgHom ι (MvPolynomial.X i ^ e i)).IsHomogeneous k :=
    hdeg ▸ MvPolynomial.IsHomogeneous.prod e.support _ (fun i ↦ e i) fun i _ ↦ by
      rw [map_pow]; simpa only [one_mul] using (h1 i).pow (e i)
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin M) (P.coeff e : ℝ)).mul hprod

private lemma polyDiffOp_apply_rename_eq {M N : ℕ} {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (P : MvPolynomial (Fin N) ℝ) (Q : MvPolynomial (Fin M) ℝ) :
    polyDiffOp P (MvPolynomial.rename ι Q) =
      MvPolynomial.rename ι (polyDiffOp (restrictVarAlgHom ι P) Q) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a => simp [restrictVarAlgHom] | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P j hP =>
    rw [polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_X]
    change polyDiffOp P (MvPolynomial.pderiv j (MvPolynomial.rename ι Q)) = _
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨k, rfl⟩ := hj
      rw [MvPolynomial.pderiv_rename hι k Q, hP, map_mul, restrictVarAlgHom_X_apply hι k,
        polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_X]; rfl
    · rw [MvPolynomial.pderiv_rename_eq_zero_of_notMem_range hj Q, map_zero, map_mul,
        restrictVarAlgHom_X_of_notMem ι hj, mul_zero, map_zero, LinearMap.zero_apply, map_zero]

private lemma restrictVarAlgHom_supportLinearFormN {M N : ℕ} {ι : Fin M → Fin N}
    (hι : Function.Injective ι) (h : Fin N → ℝ) :
    restrictVarAlgHom ι (supportLinearFormN h) = supportLinearFormN (h ∘ ι) := by
  classical
  rw [supportLinearFormN_def, map_sum, supportLinearFormN_def]
  have hzero : ∀ i : Fin N, i ∉ Finset.univ.image ι →
      restrictVarAlgHom ι (h i • MvPolynomial.X i) = 0 := fun i hi ↦ by
    rw [map_smul, restrictVarAlgHom_X_of_notMem ι fun ⟨k, hk⟩ ↦
      hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩), smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hzero i hi),
    Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, restrictVarAlgHom_X_apply hι k]; rfl

private lemma polyDiffOp_supportLinearFormN_pow_one {N : ℕ} (α : Fin N → ℝ) (i : Fin N) (d : ℕ) :
    MvPolynomial.pderiv i ((supportLinearFormN α) ^ d) =
      (d : ℝ) • (MvPolynomial.C (α i) * (supportLinearFormN α) ^ (d - 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpd : MvPolynomial.pderiv i (supportLinearFormN α) = MvPolynomial.C (α i) := by
      rw [supportLinearFormN_def, map_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [MvPolynomial.pderiv_X, hji.symm]) (by simp)]
      simp [MvPolynomial.pderiv_X, MvPolynomial.smul_eq_C_mul]
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, hpd]
    cases d with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ (supportLinearFormN α) m, MvPolynomial.smul_eq_C_mul,
        Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

/-- Applying `polyDiffOp P` (for `P` homogeneous of degree `k ≤ d`) to `(supportLinearFormN α)^d`
evaluates `P` at `α` times `d.descFactorial k` times `(supportLinearFormN α)^(d - k)`. -/
theorem polyDiffOp_supportLinearFormN_pow {N : ℕ} (α : Fin N → ℝ) :
    ∀ {k d : ℕ} {P : MvPolynomial (Fin N) ℝ}, P.IsHomogeneous k → k ≤ d →
      polyDiffOp P ((supportLinearFormN α) ^ d) = (d.descFactorial k : ℝ) •
          (MvPolynomial.C (MvPolynomial.eval α P) * (supportLinearFormN α) ^ (d - k)) := by
  have hmono : ∀ (e : Fin N →₀ ℕ) (d : ℕ), e.degree ≤ d →
      polyDiffOp (MvPolynomial.monomial e (1 : ℝ)) ((supportLinearFormN α) ^ d) =
        (d.descFactorial e.degree : ℝ) •
          (MvPolynomial.C (MvPolynomial.eval α (MvPolynomial.monomial e 1)) *
            (supportLinearFormN α) ^ (d - e.degree)) := by
    intro e; induction e using Finsupp.induction_linear with
    | zero => intro d _; simp [MvPolynomial.monomial_zero']
    | add f g hf hg =>
      intro d hfg
      have hdeg_f : f.degree ≤ d := le_trans (by rw [map_add]; omega) hfg
      have hdeg_g : g.degree ≤ d - f.degree := by rw [map_add] at hfg; omega
      rw [show MvPolynomial.monomial (f + g) (1 : ℝ) = MvPolynomial.monomial g 1 *
        MvPolynomial.monomial f 1 by rw [MvPolynomial.monomial_mul_monomial, one_mul, add_comm],
        polyDiffOp_mul, mul_apply_eq_comp, hf d hdeg_f, map_smul, ← MvPolynomial.smul_eq_C_mul,
        map_smul, hg (d - f.degree) hdeg_g, map_add,
        ← Nat.descFactorial_mul_descFactorial (n := d) (Nat.le_add_right f.degree g.degree),
        Nat.add_sub_cancel_left, Nat.cast_mul, Nat.sub_sub, map_mul]
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]; ring
    | single i m =>
      induction m with
      | zero => intro d _; simp [Finsupp.single_zero, MvPolynomial.monomial_zero']
      | succ m ihm =>
        intro d hd
        have hdeg : (Finsupp.single i (m + 1)).degree = m + 1 := by simp [Finsupp.degree_single]
        have hdeg_m : (Finsupp.single i m).degree ≤ d - 1 := by
          simp only [Finsupp.degree_single]; rw [hdeg] at hd; omega
        rw [show MvPolynomial.monomial (Finsupp.single i (m + 1)) (1 : ℝ) =
            MvPolynomial.monomial (Finsupp.single i m) 1 * MvPolynomial.X i by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add],
          polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_X]
        change polyDiffOp _ (MvPolynomial.pderiv i ((supportLinearFormN α) ^ d)) = _
        rw [polyDiffOp_supportLinearFormN_pow_one, map_smul, ← MvPolynomial.smul_eq_C_mul,
          map_smul, ihm (d - 1) hdeg_m]
        simp only [Finsupp.degree_single, map_mul, MvPolynomial.eval_monomial,
          Finsupp.prod_single_index, pow_zero, one_mul, MvPolynomial.eval_X]
        have hdf : d.descFactorial (m + 1) = d * (d - 1).descFactorial m := by
          cases d with
          | zero => rw [hdeg] at hd; omega
          | succ d => rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ]
        rw [show d - 1 - m = d - (m + 1) by omega, hdf, Nat.cast_mul]
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]; ring
  intro k d P hP hkd
  conv_lhs => rw [P.as_sum]
  rw [map_sum, LinearMap.sum_apply]
  have hterm : ∀ e ∈ P.support, polyDiffOp (MvPolynomial.monomial e (P.coeff e))
      ((supportLinearFormN α) ^ d) = (d.descFactorial k : ℝ) •
        (MvPolynomial.C (MvPolynomial.eval α (MvPolynomial.monomial e (P.coeff e))) *
          (supportLinearFormN α) ^ (d - k)) := fun e he ↦ by
    have hdeg : e.degree = k := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp he)
    have hsc : MvPolynomial.monomial e (P.coeff e) = P.coeff e • MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hev : MvPolynomial.eval α (MvPolynomial.monomial e (P.coeff e)) =
        P.coeff e * MvPolynomial.eval α (MvPolynomial.monomial e 1) := by
      rw [hsc, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    conv_lhs => rw [hsc]
    rw [map_smul, LinearMap.smul_apply, hmono e d (hdeg ▸ hkd), hdeg, hev, map_mul]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.sum_mul, ← map_sum, ← map_sum,
    ← P.as_sum]

/-- Top-degree specialization of `polyDiffOp_supportLinearFormN_pow`. -/
theorem constantCoeff_polyDiffOp_supportLinearFormN_pow {N d : ℕ} (α : Fin N → ℝ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous d) :
    MvPolynomial.constantCoeff (polyDiffOp P ((supportLinearFormN α) ^ d)) =
      (d.factorial : ℝ) * MvPolynomial.eval α P := by
  rw [polyDiffOp_supportLinearFormN_pow α hP le_rfl, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_self, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_C]

private lemma eval_add_eq_of_sum_pderiv_eq_zero {N : ℕ} {w : Fin N → ℝ}
    {Q : MvPolynomial (Fin N) ℝ} (hzero : ∑ i : Fin N, w i • MvPolynomial.pderiv i Q = 0)
    (h : Fin N → ℝ) :
    MvPolynomial.eval (h + w) Q = MvPolynomial.eval h Q := by
  have hbase : ∀ (t : ℝ) (P : MvPolynomial (Fin N) ℝ),
      HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (h + s • w) P)
        (MvPolynomial.eval (h + t • w) (∑ i : Fin N, w i • MvPolynomial.pderiv i P)) t := by
    intro t P; induction P using MvPolynomial.induction_on with
    | C a =>
      rw [show (fun s : ℝ ↦ MvPolynomial.eval (h + s • w) (MvPolynomial.C a)) = fun _ ↦ a by
        ext s; simp]; simpa using hasDerivAt_const t a
    | add P₁ P₂ h₁ h₂ =>
      rw [show (fun s : ℝ ↦ MvPolynomial.eval (h + s • w) (P₁ + P₂)) =
        fun s : ℝ ↦ MvPolynomial.eval (h + s • w) P₁ + MvPolynomial.eval (h + s • w) P₂ by
        ext s; simp]
      convert h₁.add h₂ using 1; simp only [map_add, smul_add, Finset.sum_add_distrib]
    | mul_X P j hP =>
      have hX : HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (h + s • w) (MvPolynomial.X j))
          (w j) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ h j + s * w j) (0 + 1 * w j) t :=
          (hasDerivAt_const t (h j)).add ((hasDerivAt_id t).mul_const (w j))
        rw [show (fun s : ℝ ↦ MvPolynomial.eval (h + s • w) (MvPolynomial.X j)) =
          fun s : ℝ ↦ h j + s * w j by ext s; simp]; simpa using h1
      rw [show (fun s : ℝ ↦ MvPolynomial.eval (h + s • w) (P * MvPolynomial.X j)) =
        fun s : ℝ ↦ MvPolynomial.eval (h + s • w) P * MvPolynomial.eval (h + s • w)
          (MvPolynomial.X j) by ext s; simp]
      convert hP.mul hX using 1
      simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, smul_add,
        Finset.sum_add_distrib, map_add, map_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      have hsingle : ∑ i : Fin N, w i * (MvPolynomial.eval (h + t • w) P *
          MvPolynomial.eval (h + t • w) ((Pi.single i (1 : MvPolynomial (Fin N) ℝ) :
            Fin N → MvPolynomial (Fin N) ℝ) j)) = MvPolynomial.eval (h + t • w) P * w j := by
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne (Ne.symm hij)])
          (by simp)]; simp [mul_comm]
      have hsum_eq : ∑ i : Fin N, w i * (MvPolynomial.eval (h + t • w) (MvPolynomial.pderiv i P) *
          (h + t • w) j) = ∑ i : Fin N, w i * MvPolynomial.eval (h + t • w)
            (MvPolynomial.pderiv i P) * (h + t • w) j :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsingle, Finset.sum_mul, hsum_eq]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (h + s • w) Q) 0 t :=
    fun t ↦ by simpa [hzero] using hbase t Q
  simpa using is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) 1 0

/-- **Circuit Uniqueness Theorem**: a homogeneous degree-`d` polynomial `Q` depending only on the
`(n + 1)` variables of a circuit `S` and invariant under all translations is a scalar multiple of
`(supportLinearFormN α) ^ d`. -/
theorem eq_C_mul_supportLinearFormN_pow_of_circuit {n N d : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin n)} {S : Finset (Fin N)} {α : Fin N → ℝ}
    (hScard : S.card = n + 1)
    (hlin : ∀ I : Finset (Fin N), I ⊆ S → I.card = n → LinearIndependent ℝ (fun i : I ↦ u i.val))
    (hdep : ∑ i ∈ S, α i • u i = 0) (hα_ne : ∀ i ∈ S, α i ≠ 0) (hα_out : ∀ j ∉ S, α j = 0)
    {Q : MvPolynomial (Fin N) ℝ} (hQhom : Q.IsHomogeneous d)
    (hout : ∀ j ∉ S, MvPolynomial.pderiv j Q = 0)
    (htrans : ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin N, ⟪v, u i⟫ • MvPolynomial.pderiv i Q = 0) :
    ∃ c : ℝ, Q = MvPolynomial.C c * (supportLinearFormN α) ^ d := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let I : Finset (Fin N) := S.erase i₀
  have hIcard : I.card = n := by rw [Finset.card_erase_of_mem hi₀, hScard]; omega
  let b : Module.Basis I ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank' (fun i : I ↦ u i.val)
      (hlin I (Finset.erase_subset i₀ S) hIcard)
      (by rw [Fintype.card_coe, hIcard, finrank_euclideanSpace_fin])
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i ↦ ⟪x, u i.val⟫
      map_add' := fun x y ↦ funext fun i ↦ inner_add_left x y (u i.val)
      map_smul' := fun r x ↦ funext fun i ↦ real_inner_smul_left x (u i.val) r }
  have hφ_surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
        hIcard])).mp <| by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
        conv_lhs => rhs; rw [← b.sum_repr x]
        rw [inner_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_right, show ⟪x, b i⟫ = 0 by simpa [φ, b] using congr_fun hx i,
            mul_zero]
  let c : ℝ := (α i₀)⁻¹ ^ d * MvPolynomial.eval (Pi.single i₀ (1 : ℝ)) Q
  refine ⟨c, mvPolynomial_eq_of_eval_eq_on_open isOpen_univ Set.univ_nonempty fun h _ ↦ ?_⟩
  obtain ⟨v, hv⟩ := hφ_surj (fun i : I ↦ -h i.val)
  let h' : Fin N → ℝ := h + translationVec u v
  have hh'_I : ∀ i ∈ I, h' i = 0 := fun i hi ↦ by
    simp [h', translationVec_apply, show ⟪v, u i⟫ = -h i from congr_fun hv ⟨i, hi⟩]
  have hα_inner : ∑ i ∈ S, α i * ⟪v, u i⟫ = 0 := by
    simpa only [inner_sum, real_inner_smul_right] using
      (show ⟪v, ∑ i ∈ S, α i • u i⟫ = 0 by rw [hdep, inner_zero_right])
  have hlin_eq : ∑ i ∈ S, α i * h' i = ∑ i ∈ S, α i * h i := by
    calc ∑ i ∈ S, α i * h' i = ∑ i ∈ S, (α i * h i + α i * ⟪v, u i⟫) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [h', translationVec_apply, mul_add]
      _ = ∑ i ∈ S, α i * h i + ∑ i ∈ S, α i * ⟪v, u i⟫ := Finset.sum_add_distrib
      _ = ∑ i ∈ S, α i * h i := by rw [hα_inner, add_zero]
  have hscalar : h' i₀ = (α i₀)⁻¹ * ∑ i ∈ S, α i * h i := by
    rw [← hlin_eq, ← Finset.add_sum_erase S (fun i ↦ α i * h' i) hi₀,
      Finset.sum_eq_zero (fun i hi ↦ by rw [hh'_I i hi, mul_zero]), add_zero,
      inv_mul_cancel_left₀ (hα_ne i₀ hi₀)]
  let h'' : Fin N → ℝ := h' i₀ • Pi.single i₀ (1 : ℝ)
  have hdiff_out : ∑ i : Fin N, (h'' - h') i • MvPolynomial.pderiv i Q = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i ∈ S
      · by_cases hii : i = i₀
        · subst hii; simp [h'']
        · rw [Pi.sub_apply, hh'_I i (Finset.mem_erase.mpr ⟨hii, hi⟩)]
          simp [h'', Pi.single_eq_of_ne hii]
      · rw [hout i hi, smul_zero]
  have heval_lin : MvPolynomial.eval h (supportLinearFormN α) = ∑ i ∈ S, α i * h i := by
    rw [supportLinearFormN_def, map_sum,
      ← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hα_out j hj])]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [MvPolynomial.smul_eq_C_mul]
  calc MvPolynomial.eval h Q = MvPolynomial.eval h' Q :=
          (eval_add_eq_of_sum_pderiv_eq_zero (htrans v) h).symm
    _ = MvPolynomial.eval h'' Q := by
          have := eval_add_eq_of_sum_pderiv_eq_zero hdiff_out h'
          rw [show h' + (h'' - h') = h'' by abel] at this; exact this.symm
    _ = (h' i₀) ^ d * MvPolynomial.eval (Pi.single i₀ (1 : ℝ)) Q := by
          simpa [h'', Pi.smul_def, smul_eq_mul] using hQhom.eval_smul (h' i₀) (Pi.single i₀ (1 : ℝ))
    _ = MvPolynomial.eval h (MvPolynomial.C c * (supportLinearFormN α) ^ d) := by
          rw [map_mul, MvPolynomial.eval_C, map_pow, heval_lin, hscalar, mul_pow]
          dsimp only [c]; ring

/-! ### Part 2: Wall nondegeneracy and volume-polynomial jump across a simple wall -/

/-- **Wall Nondegeneracy Theorem**: at a wall point `h_star` for a simple `(n + 1)`-circuit `S`
with `p ≤ q` (`p + q = n + 1`), if every active facet `r` of `T` outside `S` satisfies the
Hodge--Riemann relations at `T.facetHeightMap hn r (h_star ∘ ι)`, `h_star` translates to a vector
vanishing on `S` and strictly positive outside `S`, and there is a degree-`p` homogeneous
polynomial in the ambient annihilator of `T.ambientVolumePoly ι` not vanishing at `α`, then
`T.lefschetzBilinForm (h_star ∘ ι) k hk` is nondegenerate for every `2 * k ≤ n`. -/
theorem ker_lefschetzBilinForm_wall_eq_bot {n M N p q : ℕ} (T : SimplePolytopeType n M)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty)
    {u : Fin N → EuclideanSpace ℝ (Fin n)} {ι : Fin M → Fin N}
    (hι : Function.Injective ι) (hu : ∀ r : Fin M, T.normals r = u (ι r))
    {S : Finset (Fin N)} {α : Fin N → ℝ} (hScard : S.card = n + 1)
    (hlin : ∀ I : Finset (Fin N), I ⊆ S → I.card = n → LinearIndependent ℝ (fun i : I ↦ u i.val))
    (hdep : ∑ i ∈ S, α i • u i = 0) (hα_ne : ∀ i ∈ S, α i ≠ 0) (hα_out : ∀ j ∉ S, α j = 0)
    (hpq : p ≤ q) (hsum : p + q =
      n + 1) {Pm : MvPolynomial (Fin N) ℝ} (hPm_hom : Pm.IsHomogeneous p)
    (hPm_ann : polyDiffOp Pm ((ambientVolumePoly T) ι) = 0) (hPm_eval : MvPolynomial.eval α Pm ≠ 0)
    {h_star : Fin N → ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_S : ∀ i ∈ S, ⟪x_star, u i⟫ = h_star i) (hx_out : ∀ j ∉ S, ⟪x_star, u j⟫ < h_star j)
    (hfacets : ∀ r : Fin M, ι r ∉ S →
      (SatisfiesHodgeRiemann (T.facetType hn r)) (T.facetHeightMap hn r (h_star ∘ ι)))
    (k : ℕ) (hk : 2 * k ≤ n) :
    ((lefschetzBilinForm T) (h_star ∘ ι) k hk).ker = ⊥ := by
  rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T), LinearMap.ker_eq_bot,
    injective_iff_map_eq_zero]
  intro x hx
  rcases eq_or_lt_of_le hk with heq | hlt
  · rw [show n - 2 * k = 0 by omega] at hx; simpa only [lefschetzPowMap_zero] using hx
  · let h' : Fin N → ℝ := h_star + translationVec u (-x_star)
    let F := T.facetType hn; let fh := T.facetHeightMap hn; let fp := (facetPullback T) hn hne
    have hh'_S : ∀ i ∈ S, h' i = 0 := fun i hi ↦ by
      simp [h', translationVec_apply, inner_neg_left, hx_S i hi]
    have hh'_out : ∀ j ∉ S, 0 < h' j := fun j hj ↦ by
      simp only [h', Pi.add_apply, translationVec_apply, inner_neg_left]; linarith [hx_out j hj]
    have hdiff : (h' ∘ ι) - (h_star ∘ ι) ∈ translationSubspace T.normals :=
      ⟨-x_star, by ext r; simp [h', translationVecLM_apply, translationVec_apply, hu r]⟩
    have hx' : (lefschetzPowMap T) (h' ∘ ι) k (n - 2 * k) x = 0 := by
      rwa [(lefschetzPowMap_eq_of_sub_mem_translationSubspace T) (by omega) hne hdiff]
    have hB0 : (lefschetzBilinForm T) (h' ∘ ι) k hk x x = 0 :=
      LinearMap.congr_fun (show x ∈ ((lefschetzBilinForm T) (h' ∘ ι) k hk).ker by
        rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T)]; exact hx') x
    have hprim : ∀ r : Fin M, fp r k x ∈ (primitiveSubspace (F r)) (fh r (h' ∘ ι)) k (by omega) :=
      fun r ↦ by
        rw [mem_primitiveSubspace_iff, ← (facetPullback_lefschetzPowMap T) hn hne r (h' ∘ ι) k,
          show (lefschetzPowMap T) (h' ∘ ι) k (n - 1 - 2 * k + 1) x = 0 by
            obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero] at hx' ⊢
            change (supportLinearFormN (h' ∘ ι)) ^ (n - 1 - 2 * k +
                1) * P.val ∈ (polytopeAnnIdeal T)
            rw [show n - 1 - 2 * k + 1 = n - 2 * k by omega]; exact hx', map_zero]
    have hfacets' : ∀ r : Fin M, ι r ∉ S → (SatisfiesHodgeRiemann (F r)) (fh r (h' ∘ ι)) :=
      fun r hr ↦ by
        obtain ⟨h₀, hh₀⟩ := hne
        have hfdiff : fh r (h' ∘ ι) - fh r (h_star ∘ ι) ∈ translationSubspace (F r).normals := by
          rw [← map_sub, show (h' ∘ ι) - (h_star ∘ ι) = translationVecLM T.normals (-x_star) by
            ext s; simp [h', translationVecLM_apply, translationVec_apply, hu s]]
          exact T.facetHeightMap_translationVecLM_mem hn r (-x_star)
        exact (satisfiesHodgeRiemann_of_sub_mem_translationSubspace (F r)) (by omega)
          ⟨_, T.facetHeightMap_mem_cone hn r hh₀⟩ hfdiff (hfacets r hr)
    have hsum0 : ∑ r : Fin M, (h' ∘ ι) r *
        (lefschetzBilinForm (F r)) (fh r (h' ∘ ι)) k (by omega) (fp r k x) (fp r k x) = 0 := by
      rw [← (lefschetzBilinForm_eq_sum_facet T) hn hne (h' ∘ ι) k hlt x x]; exact hB0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by
      by_cases hrS : ι r ∈ S
      · simp [hh'_S (ι r) hrS]
      · by_cases hxr : fp r k x = 0
        · simp [hxr]
        · exact mul_nonneg (hh'_out (ι r) hrS).le
            (((satisfiesHodgeRiemann_iff _ _).mp (hfacets' r hrS)).2 k (by omega) _
              (hprim r) hxr).le).mp hsum0
    have hpull_zero : ∀ r : Fin M, ι r ∉ S → fp r k x = 0 := fun r hrS ↦ by
      by_contra hxr
      have hpos : 0 < (h' ∘ ι) r *
          (lefschetzBilinForm (F r)) (fh r (h' ∘ ι)) k (by omega) (fp r k x) (fp r k x) :=
        mul_pos (hh'_out (ι r) hrS)
          (((satisfiesHodgeRiemann_iff _ _).mp (hfacets' r hrS)).2 k (by omega) _ (hprim r) hxr)
      linarith [hall r (Finset.mem_univ r)]
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]; change P.val ∈ (polytopeAnnIdeal T)
    rw [(mem_polytopeAnnIdeal_iff T)]
    let Q : MvPolynomial (Fin N) ℝ :=
      polyDiffOp (MvPolynomial.rename ι P.val) ((ambientVolumePoly T) ι)
    have hcomm : ∀ i : Fin N, MvPolynomial.pderiv i Q = polyDiffOp (MvPolynomial.rename ι P.val)
          (MvPolynomial.pderiv i ((ambientVolumePoly T) ι)) := fun i ↦ by
      have h1 : MvPolynomial.pderiv i Q =
          (polyDiffOp (MvPolynomial.X i) * polyDiffOp (MvPolynomial.rename ι P.val))
            ((ambientVolumePoly T) ι) := by rw [mul_apply_eq_comp, polyDiffOp_X]; rfl
      have h2 : polyDiffOp (MvPolynomial.rename ι P.val)
          (MvPolynomial.pderiv i ((ambientVolumePoly T) ι)) =
          (polyDiffOp (MvPolynomial.rename ι P.val) * polyDiffOp (MvPolynomial.X i))
            ((ambientVolumePoly T) ι) := by rw [mul_apply_eq_comp, polyDiffOp_X]; rfl
      rw [h1, h2, ← polyDiffOp_mul, ← polyDiffOp_mul, mul_comm]
    have hQhom : Q.IsHomogeneous (n - k) :=
      isHomogeneous_polyDiffOp P.property.rename_isHomogeneous
        ((isHomogeneous_ambientVolumePoly T) ι) (by omega)
    obtain ⟨c, hc⟩ := eq_C_mul_supportLinearFormN_pow_of_circuit hScard hlin hdep hα_ne hα_out
      hQhom (fun j hj ↦ by
        rw [hcomm]; by_cases hjr : j ∈ Set.range ι
        · obtain ⟨r, rfl⟩ := hjr
          rw [(pderiv_ambientVolumePoly_apply T) hι r, polyDiffOp_rename_apply hι]
          have hpull := hpull_zero r hj
          rw [(facetPullback_apply T), Submodule.Quotient.mk_eq_zero] at hpull
          have hann : polyDiffOp ((facetPullbackAlgHom T) hn r P.val) (volumePoly (F r)) = 0 :=
            (mem_polytopeAnnIdeal_iff (F r)).mp hpull
          rw [(polyDiffOp_pderiv_volumePoly T) hn hne r P.val, hann, map_zero, map_zero]
        · rw [(pderiv_ambientVolumePoly_of_notMem_range T) ι hjr, map_zero])
      (fun v ↦ by
        simp_rw [hcomm, ← map_smul, ← map_sum]
        rw [(sum_inner_smul_pderiv_ambientVolumePoly T) hn hne hι hu v, map_zero])
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let R : MvPolynomial (Fin N) ℝ := Pm * (MvPolynomial.X i₀) ^ (n - k - p)
    have hRhom : R.IsHomogeneous (n - k) := by
      have h1 := hPm_hom.mul ((MvPolynomial.isHomogeneous_X ℝ i₀).pow (n - k - p))
      rwa [one_mul, Nat.add_sub_cancel' (by omega : p ≤ n - k)] at h1
    have hcalc : (0 : ℝ) = c * (((n - k).factorial : ℝ) * MvPolynomial.eval α R) := by
      rw [← map_zero MvPolynomial.constantCoeff, ← show polyDiffOp R Q = 0 by
          dsimp only [Q, R]; rw [← mul_apply_eq_comp, ← polyDiffOp_mul,
            show Pm * MvPolynomial.X i₀ ^ (n - k - p) * MvPolynomial.rename ι P.val =
              (MvPolynomial.X i₀ ^ (n - k - p) * MvPolynomial.rename ι P.val) * Pm by ring,
            polyDiffOp_mul, mul_apply_eq_comp, hPm_ann, map_zero],
        hc, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.constantCoeff_C, constantCoeff_polyDiffOp_supportLinearFormN_pow α hRhom]
    have hc0 : c = 0 := (mul_eq_zero.mp hcalc.symm).resolve_right
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by
        dsimp only [R]; rw [map_mul, map_pow, MvPolynomial.eval_X]
        exact mul_ne_zero hPm_eval (pow_ne_zero _ (hα_ne i₀ hi₀))))
    exact MvPolynomial.rename_injective ι hι <| by
      rw [← polyDiffOp_rename_apply hι, map_zero]; change Q = 0; rw [hc, hc0, map_zero, zero_mul]

/-- **Volume-Polynomial Jump Across a Simple Wall**: if `Tm` and `Tp` have identical partial
derivatives outside a circuit `S = S_+ ⊔ S_-`, and some `k ∈ S_+` has `S.erase k` as a vertex of
`Tm` but not a face of `Tp`, then
`Tm.ambientVolumePoly ιm - Tp.ambientVolumePoly ιp = C c_S * (supportLinearFormN α) ^ n` with
`0 < (-1)^|S_-| * c_S`. -/
theorem ambientVolumePoly_sub_eq_C_mul_pow_of_wall {n Mm Mp N : ℕ}
    (Tm : SimplePolytopeType n Mm) (Tp : SimplePolytopeType n Mp)
    (hn : 2 ≤ n) (hnem : Tm.cone.Nonempty) (hnep : Tp.cone.Nonempty)
    {u : Fin N → EuclideanSpace ℝ (Fin n)}
    {ιm : Fin Mm → Fin N} {ιp : Fin Mp → Fin N}
    (hιm : Function.Injective ιm) (hιp : Function.Injective ιp)
    (hum : ∀ r : Fin Mm, Tm.normals r = u (ιm r))
    (hup : ∀ r : Fin Mp, Tp.normals r = u (ιp r))
    {S : Finset (Fin N)} {α : Fin N → ℝ}
    (hScard : S.card = n + 1)
    (hlin : ∀ I : Finset (Fin N), I ⊆ S → I.card = n → LinearIndependent ℝ (fun i : I ↦ u i.val))
    (hdep : ∑ i ∈ S, α i • u i = 0) (hα_ne : ∀ i ∈ S, α i ≠ 0) (hα_out : ∀ j ∉ S, α j = 0)
    (hpd_out : ∀ j ∉ S, MvPolynomial.pderiv j ((ambientVolumePoly Tm) ιm) =
        MvPolynomial.pderiv j ((ambientVolumePoly Tp) ιp))
    {k : Fin N} (hkS : k ∈ S) (hkpos : 0 < α k)
    {I₀ : Finset (Fin Mm)} (hI₀ : I₀ ∈ Tm.vertices) (hI₀_img : I₀.image ιm = S.erase k)
    (hnot_plus : ¬ ∃ J ∈ Tp.vertices, S.erase k ⊆ J.image ιp) :
    ∃ c_S : ℝ, 0 < (-1 : ℝ) ^ (S.filter fun i ↦ α i < 0).card * c_S ∧
      (ambientVolumePoly Tm) ιm - (ambientVolumePoly Tp) ιp =
        MvPolynomial.C c_S * (supportLinearFormN α) ^ n := by
  classical
  let D : MvPolynomial (Fin N) ℝ := (ambientVolumePoly Tm) ιm - (ambientVolumePoly Tp) ιp
  obtain ⟨c_S, hc_S⟩ := eq_C_mul_supportLinearFormN_pow_of_circuit hScard hlin hdep hα_ne hα_out
    (((isHomogeneous_ambientVolumePoly Tm) ιm).sub ((isHomogeneous_ambientVolumePoly Tp) ιp))
    (fun j hj ↦ by rw [map_sub, hpd_out j hj, sub_self])
    (fun v ↦ by
      simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib,
        (sum_inner_smul_pderiv_ambientVolumePoly Tm) hn hnem hιm hum v,
        (sum_inner_smul_pderiv_ambientVolumePoly Tp) hn hnep hιp hup v, sub_self])
  refine ⟨c_S, ?_, hc_S⟩
  let P : MvPolynomial (Fin N) ℝ := ∏ i ∈ S.erase k, MvPolynomial.X i
  have hPhom : P.IsHomogeneous n := by
    have hcard : (S.erase k).card = n := by rw [Finset.card_erase_of_mem hkS, hScard]; omega
    simpa [hcard] using MvPolynomial.IsHomogeneous.prod (S.erase k)
      (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)) (fun _ ↦ 1)
      (fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i)
  have hP_plus : polyDiffOp P ((ambientVolumePoly Tp) ιp) = 0 := by
    by_cases hsub : ∀ i ∈ S.erase k, i ∈ Set.range ιp
    · let K : Finset (Fin Mp) := (S.erase k).attach.image fun i ↦ (hsub i.val i.property).choose
      have hK_img : K.image ιp = S.erase k := by
        ext i; simp only [K, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨by rintro ⟨r, ⟨j, hj, rfl⟩, rfl⟩; rw [(hsub j hj).choose_spec]; exact hj,
          fun hi ↦ ⟨(hsub i hi).choose, ⟨i, hi, rfl⟩, (hsub i hi).choose_spec⟩⟩
      have hP_ren : P = MvPolynomial.rename ιp (∏ r ∈ K, MvPolynomial.X r) := by
        dsimp only [P]; rw [map_prod, ← hK_img, Finset.prod_image (fun a _ b _ hab ↦ hιp hab)]
        exact Finset.prod_congr rfl fun r _ ↦ (MvPolynomial.rename_X ιp r).symm
      rw [hP_ren, ambientVolumePoly_def, polyDiffOp_rename_apply hιp,
        (mem_polytopeAnnIdeal_iff Tp).mp
          ((prod_X_mem_polytopeAnnIdeal_of_not_face Tp) (by omega) hnep
          fun ⟨J, hJ, hKJ⟩ ↦ hnot_plus ⟨J, hJ, hK_img ▸ Finset.image_subset_image hKJ⟩), map_zero]
    · push Not at hsub; obtain ⟨j, hjS, hjn⟩ := hsub
      rw [show P = (∏ i ∈ (S.erase k).erase j, MvPolynomial.X i) * MvPolynomial.X j by
          dsimp only [P]; rw [mul_comm, Finset.mul_prod_erase _ _ hjS],
        polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_X]
      change polyDiffOp _ (MvPolynomial.pderiv j ((ambientVolumePoly Tp) ιp)) = 0
      rw [(pderiv_ambientVolumePoly_of_notMem_range Tp) ιp hjn, map_zero]
  have hP_minus : 0 < MvPolynomial.constantCoeff (polyDiffOp P ((ambientVolumePoly Tm) ιm)) := by
    have hP_ren : P = MvPolynomial.rename ιm (∏ r ∈ I₀, MvPolynomial.X r) := by
      dsimp only [P]; rw [map_prod, ← hI₀_img, Finset.prod_image (fun a _ b _ hab ↦ hιm hab)]
      exact Finset.prod_congr rfl fun r _ ↦ (MvPolynomial.rename_X ιm r).symm
    rw [hP_ren, ambientVolumePoly_def, polyDiffOp_rename_apply hιm,
      MvPolynomial.constantCoeff_rename]
    exact (constantCoeff_polyDiffOp_prod_X_vertex_pos Tm) (by omega) hnem hI₀
  have hRHS : MvPolynomial.constantCoeff (polyDiffOp P ((ambientVolumePoly Tm) ιm)) =
      c_S * ((n.factorial : ℝ) * ∏ i ∈ S.erase k, α i) := by
    rw [show MvPolynomial.constantCoeff (polyDiffOp P ((ambientVolumePoly Tm) ιm)) =
        MvPolynomial.constantCoeff (polyDiffOp P D) by dsimp only [D]; rw [map_sub, hP_plus,
        sub_zero], show D = MvPolynomial.C c_S * (supportLinearFormN α) ^ n from hc_S,
      ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.constantCoeff_C,
      constantCoeff_polyDiffOp_supportLinearFormN_pow α hPhom]
    dsimp only [P]; rw [map_prod]; simp only [MvPolynomial.eval_X]
  let Sm : Finset (Fin N) := S.filter fun i ↦ α i < 0
  let Sp : Finset (Fin N) := (S.erase k).filter fun i ↦ 0 < α i
  have hpart : S.erase k = Sp ∪ Sm := by
    ext i; simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hik, hiS⟩ ↦ (lt_or_gt_of_ne (hα_ne i hiS)).elim (fun h ↦ Or.inr ⟨hiS, h⟩)
        (fun h ↦ Or.inl ⟨⟨hik, hiS⟩, h⟩),
      fun h ↦ h.elim (fun ⟨⟨hik, hiS⟩, _⟩ ↦ ⟨hik, hiS⟩)
        (fun ⟨hiS, hlt⟩ ↦ ⟨fun h ↦ by rw [h] at hlt; linarith, hiS⟩)⟩
  have hprod_sign : ∏ i ∈ S.erase k, α i =
      (-1 : ℝ) ^ Sm.card * ((∏ i ∈ Sp, α i) * (∏ i ∈ Sm, (-α i))) := by
    rw [hpart, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]),
      Finset.prod_congr rfl (fun i _ ↦ show -α i = (-1 : ℝ) * α i by ring),
      Finset.prod_mul_distrib, Finset.prod_const]
    have hsq : (-1 : ℝ) ^ Sm.card * (-1 : ℝ) ^ Sm.card = 1 := by rw [← mul_pow]; norm_num
    calc (∏ i ∈ Sp, α i) * ∏ i ∈ Sm, α i = ((-1 : ℝ) ^ Sm.card * (-1 : ℝ) ^ Sm.card) *
            ((∏ i ∈ Sp, α i) * ∏ i ∈ Sm, α i) := by rw [hsq, one_mul]
      _ = _ := by ring
  refine pos_of_mul_pos_left (b := (n.factorial : ℝ) * ((∏ i ∈ Sp, α i) * (∏ i ∈ Sm, (-α i))))
    ?_ (mul_pos (Nat.cast_pos.mpr n.factorial_pos) (mul_pos
      (Finset.prod_pos fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (Finset.prod_pos fun i hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2))).le
  rw [show ((-1 : ℝ) ^ Sm.card * c_S) *
      ((n.factorial : ℝ) * ((∏ i ∈ Sp, α i) * (∏ i ∈ Sm, (-α i)))) =
      c_S * ((n.factorial : ℝ) * ∏ i ∈ S.erase k, α i) by rw [hprod_sign]; ring, ← hRHS]
  exact hP_minus

/-! ### Part 3: Purely algebraic wall-crossing Hodge--Riemann invariance -/

private lemma constantCoeff_polyDiffOp_smul_add_smul_pow_aux {N : ℕ} (a b : ℝ)
    (A B R V : MvPolynomial (Fin N) ℝ) (r : ℕ) :
    MvPolynomial.constantCoeff (polyDiffOp ((a • A + b • B) ^ r * R) V) =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * a ^ j * b ^ (r - j) *
        MvPolynomial.constantCoeff (polyDiffOp (A ^ j * B ^ (r - j) * R) V) := by
  rw [add_pow, Finset.sum_mul, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show (a • A) ^ j * (b • B) ^ (r - j) * ↑(r.choose j) * R =
        ((r.choose j : ℝ) * a ^ j * b ^ (r - j)) • (A ^ j * B ^ (r - j) * R) by
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_natCast]; ring,
      map_smul, LinearMap.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.constantCoeff_C]

/-- Lower semicontinuity of the positive index of inertia `sigPos` for a continuous family of
quadratic forms on a finite-dimensional real normed space. -/
theorem eventually_sigPos_le_of_cont {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : ℝ → _root_.QuadraticForm ℝ W}
    (hcont : Continuous fun p : ℝ × W ↦ Q p.1 p.2) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, _root_.sigPos (Q t₀) ≤ _root_.sigPos (Q t) := by
  obtain ⟨U, hU_dim, hU_pos⟩ := QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef (Q t₀)
  have hG_open : IsOpen {p : ℝ × U | 0 < Q p.1 p.2.val} := isOpen_lt continuous_const
    (hcont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have hsub : ({t₀} : Set ℝ) ×ˢ Metric.sphere (0 : U) 1 ⊆ {p : ℝ × U | 0 < Q p.1 p.2.val} := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩; rw [Set.mem_singleton_iff] at ht; subst ht
    exact hU_pos u fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp hu; simp [h0] at this
  obtain ⟨V₁, V₂, hV₁_open, _, ht₀V₁, hSV₂, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : U) 1) hG_open hsub
  refine Filter.mem_of_superset (hV₁_open.mem_nhds (ht₀V₁ (Set.mem_singleton t₀))) fun t ht ↦ ?_
  rw [← hU_dim]; refine le_sigPos_of_posDef (Q t) fun v hv ↦ ?_
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : U := ‖v‖⁻¹ • v
  have hu_sph : u ∈ Metric.sphere (0 : U) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
      inv_mul_cancel₀ hnv.ne']
  rw [QuadraticMap.restrict_apply, show v = ‖v‖ • u by rw [smul_smul, mul_inv_cancel₀ hnv.ne',
    one_smul], Submodule.coe_smul_of_tower, (Q t).map_smul, smul_eq_mul]
  exact mul_pos (mul_pos hnv hnv) (@hprod (t, u) ⟨ht, hSV₂ hu_sph⟩)

private lemma sigPos_eq_of_nondegenerate_Icc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : ℝ → _root_.QuadraticForm ℝ W}
    (hcont : Continuous fun p : ℝ × W ↦ Q p.1 p.2)
    (hnondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q t).Nondegenerate) :
    _root_.sigPos (Q 0) = _root_.sigPos (Q 1) ∧ _root_.sigNeg (Q 0) = _root_.sigNeg (Q 1) := by
  have hlc : IsLocallyConstant (fun t : Set.Icc (0 : ℝ) 1 ↦ _root_.sigPos (Q t.val)) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro t₀
    have hpos :=
      continuous_subtypeVal.continuousAt.eventually (eventually_sigPos_le_of_cont hcont t₀.val)
    have hneg : ∀ᶠ t : Set.Icc (0 : ℝ) 1 in 𝓝 t₀,
        _root_.sigNeg (Q t₀.val) ≤ _root_.sigNeg (Q t.val) := by
      simpa only [sigPos_neg] using continuous_subtypeVal.continuousAt.eventually
          (eventually_sigPos_le_of_cont (Q := fun t ↦ -Q t) hcont.neg t₀.val)
    filter_upwards [hpos, hneg] with t hle_pos hle_neg
    have hsum_t := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q t.val)
        (hnondeg t.val t.property)
    have hsum_0 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q t₀.val)
        (hnondeg t₀.val t₀.property)
    omega
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨Set.nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have hpos_eq : _root_.sigPos (Q 0) = _root_.sigPos (Q 1) :=
    hlc.apply_eq_of_preconnectedSpace ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have h0 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q 0)
    (hnondeg 0 (Set.left_mem_Icc.mpr zero_le_one))
  have h1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q 1)
    (hnondeg 1 (Set.right_mem_Icc.mpr zero_le_one))
  exact ⟨hpos_eq, by omega⟩

private lemma continuous_lefschetzBilinForm_line {n M d : ℕ} (T : SimplePolytopeType n M)
    (h₀ h₁ : Fin M → ℝ) (k : ℕ) (hk : 2 * k ≤ n)
    (b : Module.Basis (Fin d) ℝ (gradedQuotient M (polytopeAnnIdeal T) k)) :
    Continuous fun p : ℝ × (Fin d → ℝ) ↦
      (((lefschetzBilinForm T) ((1 - p.1) • h₀ + p.1 • h₁) k hk).toQuadraticMap.comp
        b.equivFun.symm.toLinearMap) p.2 := by
  let hPath : ℝ → Fin M → ℝ := fun t ↦ (1 - t) • h₀ + t • h₁
  let B (t : ℝ) := (lefschetzBilinForm T) (hPath t) k hk
  have hcont_pair : ∀ x y, Continuous fun t : ℝ ↦ B t x y := fun x y ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hexp : (fun t : ℝ ↦ B t (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q)) =
        fun t : ℝ ↦ (-1 : ℝ) ^ k * ∑ j ∈ Finset.range (n - 2 * k + 1),
          ((n - 2 * k).choose j : ℝ) * (1 - t) ^ j * t ^ (n - 2 * k - j) *
            MvPolynomial.constantCoeff (polyDiffOp ((supportLinearFormN h₀) ^ j *
              (supportLinearFormN h₁) ^ (n - 2 * k - j) * (P.val * Q.val)) (volumePoly T)) := by
      ext t
      have hL : supportLinearFormN (hPath t) =
          (1 - t) • supportLinearFormN h₀ + t • supportLinearFormN h₁ := by
        simp only [supportLinearFormN_def, hPath, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
      rw [show B t = (lefschetzBilinForm T) (hPath t) k hk from rfl, lefschetzBilinForm_apply, hL,
        mul_assoc, constantCoeff_polyDiffOp_smul_add_smul_pow_aux]
    rw [hexp]; fun_prop
  have hform : (fun p : ℝ × (Fin d → ℝ) ↦
      (((lefschetzBilinForm T) ((1 - p.1) • h₀ + p.1 • h₁) k hk).toQuadraticMap.comp
        b.equivFun.symm.toLinearMap) p.2) = fun p : ℝ × (Fin d → ℝ) ↦
      ∑ r : Fin d, ∑ s : Fin d, p.2 r * p.2 s * B p.1 (b r) (b s) := by
    ext ⟨t, v⟩; change B t (b.equivFun.symm v) (b.equivFun.symm v) = _
    rw [b.equivFun_symm_apply v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [((isSymm_lefschetzBilinForm T) (hPath t) k hk).eq (b s) (b r)]; ring
  rw [hform]; fun_prop

private lemma sig_lefschetzBilinForm_eq_of_line_nondegenerate {n M : ℕ} (T : SimplePolytopeType n M)
    {h₀ h₁ : Fin M → ℝ} (k : ℕ) (hk : 2 * k ≤ n)
    (hker : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((lefschetzBilinForm T) ((1 - t) • h₀ + t • h₁) k hk).ker = ⊥) :
    _root_.sigPos ((lefschetzBilinForm T) h₀ k hk).toQuadraticMap =
      _root_.sigPos ((lefschetzBilinForm T) h₁ k hk).toQuadraticMap ∧
    _root_.sigNeg ((lefschetzBilinForm T) h₀ k hk).toQuadraticMap =
      _root_.sigNeg ((lefschetzBilinForm T) h₁ k hk).toQuadraticMap := by
  have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) k
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let b := Module.finBasis ℝ (gradedQuotient M (polytopeAnnIdeal T) k)
  let e := b.equivFun; let hPath : ℝ → Fin M → ℝ := fun t ↦ (1 - t) • h₀ + t • h₁
  have hnondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (((lefschetzBilinForm T) (hPath t) k hk).toQuadraticMap.comp
        e.symm.toLinearMap).Nondegenerate := fun t ht ↦ by
    have hsym_t : (((lefschetzBilinForm T) (hPath t) k hk).comp
        e.symm.toLinearMap e.symm.toLinearMap).IsSymm :=
      ⟨fun x y ↦ ((isSymm_lefschetzBilinForm T) (hPath t) k hk).eq (e.symm x) (e.symm y)⟩
    refine QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr ?_
    rw [show ((lefschetzBilinForm T) (hPath t) k hk).toQuadraticMap.comp e.symm.toLinearMap =
        (((lefschetzBilinForm T) (hPath t) k hk).comp e.symm.toLinearMap
          e.symm.toLinearMap).toQuadraticMap from rfl,
      LinearMap.BilinForm.radical_toQuadraticMap _ hsym_t, Submodule.eq_bot_iff]
    intro v hv
    have hev : e.symm v ∈ ((lefschetzBilinForm T) (hPath t) k hk).ker := LinearMap.mem_ker.mpr <|
      LinearMap.ext fun w ↦ by simpa [e.symm_apply_apply] using LinearMap.congr_fun hv (e w)
    rw [hker t ht, Submodule.mem_bot] at hev; exact e.symm.injective (by simpa using hev)
  obtain ⟨hp, hn⟩ := sigPos_eq_of_nondegenerate_Icc
    ((continuous_lefschetzBilinForm_line T) h₀ h₁ k hk b) hnondeg
  rw [QuadraticForm.sigPos_comp_of_surjective _ e.symm.surjective,
    QuadraticForm.sigPos_comp_of_surjective _ e.symm.surjective,
    show hPath 0 = h₀ by ext i; simp [hPath], show hPath 1 = h₁ by ext i; simp [hPath]] at hp
  rw [QuadraticForm.sigNeg_comp_of_surjective _ e.symm.surjective,
    QuadraticForm.sigNeg_comp_of_surjective _ e.symm.surjective,
    show hPath 0 = h₀ by ext i; simp [hPath], show hPath 1 = h₁ by ext i; simp [hPath]] at hn
  exact ⟨hp, hn⟩

private lemma eventually_sig_lefschetzBilinForm_eq_of_ker_bot {n M : ℕ}
    (T : SimplePolytopeType n M) (h₀ h₁ : Fin M → ℝ) (k : ℕ) (hk : 2 * k ≤ n)
    (hker0 : ((lefschetzBilinForm T) h₀ k hk).ker = ⊥) :
    ∀ᶠ t : ℝ in 𝓝 0,
      _root_.sigPos ((lefschetzBilinForm T) ((1 - t) • h₀ + t • h₁) k hk).toQuadraticMap =
        _root_.sigPos ((lefschetzBilinForm T) h₀ k hk).toQuadraticMap ∧
      _root_.sigNeg ((lefschetzBilinForm T) ((1 - t) • h₀ + t • h₁) k hk).toQuadraticMap =
        _root_.sigNeg ((lefschetzBilinForm T) h₀ k hk).toQuadraticMap := by
  have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) k
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let b := Module.finBasis ℝ (gradedQuotient M (polytopeAnnIdeal T) k)
  let e := b.equivFun; let hPath : ℝ → Fin M → ℝ := fun t ↦ (1 - t) • h₀ + t • h₁
  let Qpath : ℝ → _root_.QuadraticForm ℝ (Fin _ → ℝ) :=
    fun t ↦ ((lefschetzBilinForm T) (hPath t) k hk).toQuadraticMap.comp e.symm.toLinearMap
  have hcont : Continuous fun p : ℝ × (Fin _ → ℝ) ↦ Qpath p.1 p.2 :=
    (continuous_lefschetzBilinForm_line T) h₀ h₁ k hk b
  have hpos := eventually_sigPos_le_of_cont (Q := Qpath) hcont 0
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), _root_.sigNeg (Qpath 0) ≤ _root_.sigNeg (Qpath t) := by
    simpa only [sigPos_neg] using eventually_sigPos_le_of_cont (Q := fun t ↦ -Qpath t) hcont.neg 0
  have hsum0 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr <| by
      rw [LinearMap.BilinForm.radical_toQuadraticMap _ ((isSymm_lefschetzBilinForm T) h₀ k hk)]
      exact hker0)
  filter_upwards [hpos, hneg] with t hpt hnt
  rw [QuadraticForm.sigPos_comp_of_surjective _ e.symm.surjective,
    QuadraticForm.sigPos_comp_of_surjective _ e.symm.surjective,
    show hPath 0 = h₀ by ext i; simp [hPath]] at hpt
  rw [QuadraticForm.sigNeg_comp_of_surjective _ e.symm.surjective,
    QuadraticForm.sigNeg_comp_of_surjective _ e.symm.surjective,
    show hPath 0 = h₀ by ext i; simp [hPath]] at hnt
  have hle : _root_.sigPos ((lefschetzBilinForm T) (hPath t) k hk).toQuadraticMap +
      _root_.sigNeg ((lefschetzBilinForm T) (hPath t) k hk).toQuadraticMap ≤
      Module.finrank ℝ (gradedQuotient M (polytopeAnnIdeal T) k) :=
    le_trans (Nat.le_add_right _ _)
      (QuadraticForm.sigPos_add_sigNeg_add_radical
        (Q := ((lefschetzBilinForm T) (hPath t) k hk).toQuadraticMap)).le
  exact ⟨by dsimp only [hPath] at hpt hnt hle; omega, by dsimp only [hPath] at hpt hnt hle; omega⟩

private lemma sig_span_singleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : _root_.QuadraticForm ℝ V) {v : V} (hv : v ≠ 0) :
    (0 < Q v → _root_.sigPos (Q.restrict (ℝ ∙ v)) = 1 ∧ _root_.sigNeg (Q.restrict (ℝ ∙ v)) = 0) ∧
    (Q v < 0 → _root_.sigPos (Q.restrict (ℝ ∙ v)) = 0 ∧
      _root_.sigNeg (Q.restrict (ℝ ∙ v)) = 1) := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hdim : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv
  have hposDef : ∀ (Q' : _root_.QuadraticForm ℝ (ℝ ∙ v)),
      (0 < Q' ⟨v, Submodule.mem_span_singleton_self v⟩) →
      _root_.sigPos Q' = 1 ∧ _root_.sigNeg Q' = 0 := fun Q' hq ↦ by
    have hpd : Q'.PosDef := fun w hw ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.property
      have hc0 : c ≠ 0 := fun h0 ↦ hw (Subtype.ext (by rw [← hc, h0, zero_smul]; rfl))
      rw [show w = c • (⟨v, Submodule.mem_span_singleton_self v⟩ : (ℝ ∙ v)) from
        Subtype.ext (by simp [hc]), Q'.map_smul, smul_eq_mul]
      exact mul_pos (mul_self_pos.mpr hc0) hq
    obtain ⟨hneg0, hrad⟩ := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q').mp hpd
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q'
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad)
    rw [hdim, hneg0, add_zero] at hsum; exact ⟨hsum, hneg0⟩
  refine ⟨fun hq ↦ hposDef (Q.restrict (ℝ ∙ v)) hq, fun hq ↦ ?_⟩
  obtain ⟨hp, hn⟩ := hposDef (-(Q.restrict (ℝ ∙ v))) (by change 0 < -Q v; linarith)
  have hsn : _root_.sigNeg (-(Q.restrict (ℝ ∙ v))) = _root_.sigPos (Q.restrict (ℝ ∙ v)) := by
    have := QuadraticForm.sigNeg_smul_of_neg (Q.restrict (ℝ ∙ v)) (by norm_num : (-1 : ℝ) < 0)
    rw [neg_one_smul] at this; exact this
  rw [sigPos_neg] at hp; exact ⟨by omega, by omega⟩

/-- **Signature Criterion for Hodge--Riemann**: assuming `T.SatisfiesHardLefschetz h`,
`T.SatisfiesHodgeRiemann h` holds if and only if the degree-0 Lefschetz form has `sigNeg = 0` and
for every `2 * (k + 1) ≤ n`, `sigNeg(B_{k+1}) = sigPos(B_k)`. -/
theorem satisfiesHodgeRiemann_iff_sig_of_hl {n M : ℕ} (T : SimplePolytopeType n M)
    {h : Fin M → ℝ} (hHL : (SatisfiesHardLefschetz T) h) :
    (SatisfiesHodgeRiemann T) h ↔
      (∀ (hk0 : 2 * 0 ≤ n), _root_.sigNeg ((lefschetzBilinForm T) h 0 hk0).toQuadraticMap = 0) ∧
      (∀ (k : ℕ) (hk : 2 * (k + 1) ≤ n),
        _root_.sigNeg ((lefschetzBilinForm T) h (k + 1) hk).toQuadraticMap =
          _root_.sigPos ((lefschetzBilinForm T) h k (by omega)).toQuadraticMap) := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hHL' := ((satisfiesHardLefschetz_iff T) h).mp hHL
  let B := (lefschetzBilinForm T) h; let Psub := (primitiveSubspace T) h
  have hnd : ∀ (j : ℕ) (hj : 2 * j ≤ n), (B j hj).toQuadraticMap.Nondegenerate := fun j hj ↦ by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot,
      LinearMap.BilinForm.radical_toQuadraticMap _ ((isSymm_lefschetzBilinForm T) h j hj),
      (ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T), LinearMap.ker_eq_bot]; exact hHL' j hj
  have hsplit : ∀ (k : ℕ) (hk : 2 * (k + 1) ≤ n),
      _root_.sigNeg (B (k + 1) hk).toQuadraticMap =
        _root_.sigNeg ((B (k + 1) hk).toQuadraticMap.restrict (Psub (k + 1) hk)) +
          _root_.sigPos (B k (by omega)).toQuadraticMap ∧
      ((B (k + 1) hk).toQuadraticMap.restrict (Psub (k + 1) hk)).Nondegenerate := fun k hk ↦ by
    have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) k
    have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) (k + 1)
    have hker : (B (k + 1) hk).ker = ⊥ := by
      rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T), LinearMap.ker_eq_bot]; exact hHL' _ hk
    have hcompl : IsCompl (Psub (k + 1) hk) (LinearMap.range ((lefschetzPowMap T) h k 1)) := by
      let L := supportLinearFormN h; let r := n - 2 * (k + 1) + 1
      have hr : n - 2 * k = r + 1 := by omega
      have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) (k + (n - 2 * k))
      have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <| by
        rw [show k + (n - 2 * k) = n - k by omega]
        exact (finrank_gradedQuotient_symm T) (by omega)).mp (hHL' k (by omega))
      refine ⟨Submodule.disjoint_def.mpr fun z hzP ⟨y, hy⟩ ↦ ?_,
        codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
      · subst hy; obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [mem_primitiveSubspace_iff, lefschetzPowMap_apply, lefschetzPowMap_apply,
          Submodule.Quotient.mk_eq_zero] at hzP
        rw [show (Submodule.Quotient.mk P : gradedQuotient M (polytopeAnnIdeal T) k) = 0 by
          apply hHL' k (by omega); rw [map_zero, lefschetzPowMap_apply,
            Submodule.Quotient.mk_eq_zero]
          change L ^ (n - 2 * k) * P.val ∈ (polytopeAnnIdeal T)
          rw [hr, pow_add, mul_assoc]; exact hzP, map_zero]
      · obtain ⟨Q', rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hdeg : (L ^ r * Q'.val).IsHomogeneous (k + (n - 2 * k)) := by
          have h1 := (isHomogeneous_supportLinearFormN_pow h r).mul Q'.property
          rwa [show r + (k + 1) = k + (n - 2 * k) by omega] at h1
        obtain ⟨y, hy⟩ := hsurj (Submodule.Quotient.mk ⟨_, hdeg⟩)
        obtain ⟨R, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hsub : Submodule.Quotient.mk Q' - (lefschetzPowMap T) h k 1 (Submodule.Quotient.mk R) ∈
            Psub (k + 1) hk := by
          rw [mem_primitiveSubspace_iff, map_sub, sub_eq_zero, lefschetzPowMap_apply,
            lefschetzPowMap_apply, lefschetzPowMap_apply, Submodule.Quotient.eq]
          rw [lefschetzPowMap_apply, Submodule.Quotient.eq] at hy
          change L ^ r * Q'.val - L ^ r * (L ^ 1 * R.val) ∈ (polytopeAnnIdeal T)
          rw [show L ^ r * Q'.val - L ^ r * (L ^ 1 * R.val) =
              -(L ^ (n - 2 * k) * R.val - L ^ r * Q'.val)
            by rw [hr, pow_add]; ring]; exact Submodule.neg_mem _ hy
        rw [show Submodule.Quotient.mk Q' = (Submodule.Quotient.mk Q' -
          (lefschetzPowMap T) h k 1 (Submodule.Quotient.mk R)) +
          (lefschetzPowMap T) h k 1 (Submodule.Quotient.mk R) by abel]
        exact Submodule.add_mem_sup hsub ⟨Submodule.Quotient.mk R, rfl⟩
    have horth : ∀ p ∈ Psub (k + 1) hk, ∀ r ∈ LinearMap.range ((lefschetzPowMap T) h k 1),
        B (k + 1) hk p r = 0 := fun p hp r ⟨y, hy⟩ ↦ by
      rw [← hy]; exact (lefschetzBilinForm_eq_zero_of_mem_primitiveSubspace T) h k hk hp y
    have hsig := QuadraticForm.sigNeg_eq_add_of_isCompl (B (k + 1) hk).toQuadraticMap hcompl
      fun p hp r hr ↦ by
        rw [LinearMap.BilinMap.polar_toQuadraticMap, horth p hp r hr,
          ((isSymm_lefschetzBilinForm T) h (k + 1) hk).eq r p, horth p hp r hr, add_zero]
    let eR := LinearEquiv.ofInjective ((lefschetzPowMap T) h k 1)
      (hHL.injective_lefschetzPowMap_le (by omega))
    have hcomp_neg : ((B (k + 1) hk).toQuadraticMap.restrict
        (LinearMap.range ((lefschetzPowMap T) h k 1))).comp eR.toLinearMap =
        (-1 : ℝ) • (B k (by omega)).toQuadraticMap := by
      ext u; change B (k + 1) hk ((lefschetzPowMap T) h k 1 u) ((lefschetzPowMap T) h k 1 u) =
        (-1 : ℝ) * B k (by omega) u u
      rw [(lefschetzBilinForm_lefschetzPowMap_one T) h k hk u u]; ring
    have hnd_P : ((B (k + 1) hk).toQuadraticMap.restrict (Psub (k + 1) hk)).Nondegenerate :=
      QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr <| by
        rw [show (B (k + 1) hk).toQuadraticMap.restrict _ =
            ((B (k + 1) hk).restrict _).toQuadraticMap from rfl,
          LinearMap.BilinForm.radical_toQuadraticMap _
            (((isSymm_lefschetzBilinForm T) h (k + 1) hk).restrict _), Submodule.eq_bot_iff]
        intro p hp
        have hp_val : p.val ∈ (B (k + 1) hk).ker := LinearMap.mem_ker.mpr <|
          LinearMap.ext fun v ↦ by
            obtain ⟨p', hp', r, hr, rfl⟩ := Submodule.mem_sup.mp
              (show v ∈ Psub (k + 1) hk ⊔ LinearMap.range ((lefschetzPowMap T) h k 1) by
                rw [hcompl.codisjoint.eq_top]; trivial)
            rw [map_add, horth p.val p.property r hr, add_zero]; exact LinearMap.congr_fun hp ⟨p',
                hp'⟩
        rw [hker, Submodule.mem_bot] at hp_val; exact Subtype.ext hp_val
    exact ⟨by rw [hsig, ← QuadraticForm.sigNeg_comp_of_surjective _ eR.surjective, hcomp_neg,
      QuadraticForm.sigNeg_smul_of_neg _ (by norm_num : (-1 : ℝ) < 0)], hnd_P⟩
  have hprim0 : ∀ (hk0 : 2 * 0 ≤ n) (y : gradedQuotient M (polytopeAnnIdeal T) 0),
      y ∈ Psub 0 hk0 := fun hk0 y ↦ by
    rw [mem_primitiveSubspace_iff]; obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero]
    change (supportLinearFormN h) ^ (n - 2 * 0 + 1) * P.val ∈ (polytopeAnnIdeal T)
    exact (mem_polytopeAnnIdeal_iff T).mpr (polyDiffOp_eq_zero_of_lt (k := n + 1)
      (by simpa using (isHomogeneous_supportLinearFormN_pow h (n - 2 * 0 + 1)).mul P.property)
      (isHomogeneous_volumePoly T) (by omega))
  rw [(satisfiesHodgeRiemann_iff T) h]; constructor
  · intro hHR; refine ⟨fun hk0 ↦ ?_, fun k hk ↦ ?_⟩
    · have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) 0
      exact ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp
        (fun y hy ↦ hHR.2 0 hk0 y (hprim0 hk0 y) hy)).1
    · have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) (k + 1)
      have hneg0 := ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp
        (show ((B (k + 1) hk).toQuadraticMap.restrict (Psub (k + 1) hk)).PosDef from
          fun v hv ↦ hHR.2 (k + 1) hk v.val v.property fun h0 ↦ hv (Subtype.ext h0))).1
      have hs := (hsplit k hk).1; dsimp only [B, Psub] at hneg0 hs; omega
  · rintro ⟨h0, hs⟩; refine ⟨hHL, fun k hk x hx hx0 ↦ ?_⟩
    cases k with
    | zero =>
      have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) 0
      exact ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr
        ⟨h0 hk, QuadraticMap.nondegenerate_iff_radical_eq_bot.mp (hnd 0 hk)⟩) x hx0
    | succ k =>
      have := finiteDimensional_gradedQuotient M (polytopeAnnIdeal T) (k + 1)
      have hnegP : _root_.sigNeg ((B (k + 1) hk).toQuadraticMap.restrict (Psub (k + 1) hk)) =
        0 := by
        have h1 := (hsplit k hk).1; have h2 := hs k hk; dsimp only [B, Psub] at h1 ⊢; omega
      exact ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr
        ⟨hnegP, QuadraticMap.nondegenerate_iff_radical_eq_bot.mp (hsplit k hk).2⟩)
        ⟨x, hx⟩ fun h0 ↦ hx0 (congrArg Subtype.val h0)

private lemma eval_zero_of_ann_of_sub_pow {n N k r : ℕ}
    {Vm Vp : MvPolynomial (Fin N) ℝ} {α : Fin N → ℝ} {c_S : ℝ} (hc_ne : c_S ≠ 0)
    (hVdiff : Vm - Vp = MvPolynomial.C c_S * (supportLinearFormN α) ^ n)
    {i₀ : Fin N} (hi₀ : α i₀ ≠ 0) {Q : MvPolynomial (Fin N) ℝ}
    (hQhom : Q.IsHomogeneous r) (hQann : polyDiffOp Q Vp = 0) (hQeval : MvPolynomial.eval α Q ≠ 0)
    (hkr : k + r ≤ n) {P : MvPolynomial (Fin N) ℝ} (hPhom : P.IsHomogeneous k)
    (hPann : polyDiffOp P Vm = 0) :
    MvPolynomial.eval α P = 0 := by
  let R : MvPolynomial (Fin N) ℝ := Q * (MvPolynomial.X i₀) ^ (n - k - r)
  have hPR_hom : (P * R).IsHomogeneous n := by
    have h1 := hPhom.mul (hQhom.mul ((MvPolynomial.isHomogeneous_X ℝ i₀).pow (n - k - r)))
    rwa [one_mul, Nat.add_sub_cancel' (by omega : r ≤ n - k),
      Nat.add_sub_cancel' (by omega : k ≤ n)] at h1
  have h0 : MvPolynomial.constantCoeff (polyDiffOp (P * R) (Vm - Vp)) = 0 := by
    rw [map_sub, show polyDiffOp (P * R) Vm = 0 by
        rw [mul_comm, polyDiffOp_mul, mul_apply_eq_comp, hPann, map_zero],
      show polyDiffOp (P * R) Vp = 0 by
        dsimp only [R]; rw [show P * (Q * MvPolynomial.X i₀ ^ (n - k - r)) =
          (P * MvPolynomial.X i₀ ^ (n - k - r)) * Q by ring,
          polyDiffOp_mul, mul_apply_eq_comp, hQann, map_zero], sub_self, map_zero]
  rw [hVdiff, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.constantCoeff_C, constantCoeff_polyDiffOp_supportLinearFormN_pow α hPR_hom,
    map_mul] at h0
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc_ne)).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))).resolve_right (by
      dsimp only [R]; rw [map_mul, map_pow, MvPolynomial.eval_X]
      exact mul_ne_zero hQeval (pow_ne_zero _ hi₀)))

private lemma constantCoeff_polyDiffOp_C_pow_eq_zero {n N k : ℕ} (hk : 2 * k ≤ n)
    (α h : Fin N → ℝ) (c_S : ℝ) {P Q : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous k)
    (hzero : MvPolynomial.eval α ((supportLinearFormN h) ^ (n - 2 * k) * P * Q) = 0) :
    MvPolynomial.constantCoeff (polyDiffOp ((supportLinearFormN h) ^ (n - 2 * k) * P * Q)
        (MvPolynomial.C c_S * (supportLinearFormN α) ^ n)) = 0 := by
  have hdeg : ((supportLinearFormN h) ^ (n - 2 * k) * P * Q).IsHomogeneous n := by
    have h1 := ((isHomogeneous_supportLinearFormN_pow h (n - 2 * k)).mul hP).mul hQ
    rwa [show n - 2 * k + k + k = n by omega] at h1
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.constantCoeff_C, constantCoeff_polyDiffOp_supportLinearFormN_pow α hdeg, hzero,
    mul_zero, mul_zero]

private noncomputable def ambientQuotMap {n M N : ℕ} (T : SimplePolytopeType n M)
    (ι : Fin M → Fin N) (k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin N) ℝ k →ₗ[ℝ]
      gradedQuotient M (polytopeAnnIdeal T) k where
  toFun P := Submodule.Quotient.mk ⟨restrictVarAlgHom ι P.val, isHomogeneous_restrictVarAlgHom ι
      P.property⟩
  map_add' P Q := by rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp [map_add]
  map_smul' a P := by rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp [map_smul]

private lemma ambientQuotMap_surjective {n M N : ℕ} (T : SimplePolytopeType n M)
    {ι : Fin M → Fin N} (hι : Function.Injective ι) (k : ℕ) :
    Function.Surjective ((ambientQuotMap T) ι k) := fun y ↦ by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨⟨MvPolynomial.rename ι P.val, P.property.rename_isHomogeneous⟩, ?_⟩
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk P
  congr 1; exact Subtype.ext (restrictVarAlgHom_rename hι P.val)

private lemma ambientQuotMap_eq_zero_iff {n M N : ℕ} (T : SimplePolytopeType n M)
    {ι : Fin M → Fin N} (hι : Function.Injective ι) (k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) :
    (ambientQuotMap T) ι k P = 0 ↔ polyDiffOp P.val ((ambientVolumePoly T) ι) = 0 := by
  change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, ambientVolumePoly_def, polyDiffOp_apply_rename_eq hι]
  change restrictVarAlgHom ι P.val ∈ (polytopeAnnIdeal T) ↔ _; rw [(mem_polytopeAnnIdeal_iff T)]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ MvPolynomial.rename_injective ι hι (by rw [h, map_zero])⟩

private lemma ambientQuotMap_lefschetzBilinForm {n M N : ℕ} (T : SimplePolytopeType n M)
    {ι : Fin M → Fin N} (hι : Function.Injective ι) (h : Fin N → ℝ) (k : ℕ) (hk : 2 * k ≤ n)
    (P Q : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) :
    (lefschetzBilinForm T) (h ∘ ι) k hk ((ambientQuotMap T) ι k P) ((ambientQuotMap T) ι k Q) =
      (-1 : ℝ) ^ k * MvPolynomial.constantCoeff
        (polyDiffOp ((supportLinearFormN h) ^ (n - 2 * k) * P.val * Q.val)
          ((ambientVolumePoly T) ι)) := by
  change (lefschetzBilinForm T) (h ∘ ι) k hk (Submodule.Quotient.mk _) (Submodule.Quotient.mk _) = _
  rw [lefschetzBilinForm_apply, ambientVolumePoly_def, polyDiffOp_apply_rename_eq hι,
    MvPolynomial.constantCoeff_rename]
  congr 2
  have h1 : restrictVarAlgHom ι ((supportLinearFormN h) ^ (n - 2 * k) * P.val * Q.val) =
      (supportLinearFormN (h ∘ ι)) ^ (n - 2 * k) * restrictVarAlgHom ι P.val *
        restrictVarAlgHom ι Q.val := by
    rw [map_mul, map_mul, map_pow, restrictVarAlgHom_supportLinearFormN hι]
  rw [h1]

private lemma eval_supportLinearFormN_comm {N : ℕ} (α h : Fin N → ℝ) :
    MvPolynomial.eval α (supportLinearFormN h) = MvPolynomial.eval h (supportLinearFormN α) := by
  simp only [supportLinearFormN_def, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma satisfiesHodgeRiemann_iff_of_volumePoly_sub_pow_le {n Mm Mp N p q : ℕ}
    (Tm : SimplePolytopeType n Mm) (Tp : SimplePolytopeType n Mp)
    {ιm : Fin Mm → Fin N} {ιp : Fin Mp → Fin N}
    (hιm : Function.Injective ιm) (hιp : Function.Injective ιp)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = n + 1)
    {α : Fin N → ℝ} {c_S : ℝ} (hc_sign : 0 < (-1 : ℝ) ^ q * c_S)
    (hVdiff : (ambientVolumePoly Tm) ιm - (ambientVolumePoly Tp) ιp =
      MvPolynomial.C c_S * (supportLinearFormN α) ^ n)
    {Pm Pp : MvPolynomial (Fin N) ℝ}
    (hPm_hom : Pm.IsHomogeneous p) (hPm_ann : polyDiffOp Pm ((ambientVolumePoly Tm) ιm) = 0)
    (hPm_eval : MvPolynomial.eval α Pm ≠ 0)
    (hPp_hom : Pp.IsHomogeneous q) (hPp_ann : polyDiffOp Pp ((ambientVolumePoly Tp) ιp) = 0)
    (hPp_eval : MvPolynomial.eval α Pp ≠ 0)
    {hm h_star hp_vec : Fin N → ℝ}
    (hsegm : ∀ t ∈ Set.Ico (0 : ℝ) 1, ((1 - t) • hm + t • h_star) ∘ ιm ∈ Tm.cone)
    (hsegp : ∀ t ∈ Set.Ico (0 : ℝ) 1, ((1 - t) • hp_vec + t • h_star) ∘ ιp ∈ Tp.cone)
    (hα_star : MvPolynomial.eval h_star (supportLinearFormN α) = 0)
    (hα_plus : MvPolynomial.eval hp_vec (supportLinearFormN α) < 0)
    (hHLm : ∀ h ∈ Tm.cone, (SatisfiesHardLefschetz Tm) h)
    (hHLp : ∀ h ∈ Tp.cone, (SatisfiesHardLefschetz Tp) h)
    (hwallm : ∀ (k : ℕ) (hk : 2 * k ≤ n), ((lefschetzBilinForm Tm) (h_star ∘ ιm) k hk).ker = ⊥) :
    (SatisfiesHodgeRiemann Tm) (hm ∘ ιm) ↔ (SatisfiesHodgeRiemann Tp) (hp_vec ∘ ιp) := by
  let Vm := (ambientVolumePoly Tm) ιm; let Vp := (ambientVolumePoly Tp) ιp
  let Lα := supportLinearFormN α; let Bm := (lefschetzBilinForm Tm); let Bp :=
    (lefschetzBilinForm Tp)
  have hc_ne : c_S ≠ 0 := fun h0 ↦ by simp [h0] at hc_sign
  have hL0_zero : ∀ h0 : ∀ i, α i = 0, supportLinearFormN α = 0 := fun h0 ↦ by
    simp [supportLinearFormN_def, funext h0]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, α i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [hL0_zero h0, map_zero] at hα_plus; exact lt_irrefl 0 hα_plus
  have hVdiff_sym : (ambientVolumePoly Tp) ιp - (ambientVolumePoly Tm) ιm =
      MvPolynomial.C (-c_S) * (supportLinearFormN α) ^ n := by
    rw [show (ambientVolumePoly Tp) ιp - (ambientVolumePoly Tm) ιm =
      -((ambientVolumePoly Tm) ιm - (ambientVolumePoly Tp) ιp) by ring, hVdiff, map_neg]; ring
  have hVplus : (ambientVolumePoly Tp) ιp =
      (ambientVolumePoly Tm) ιm - MvPolynomial.C c_S * (supportLinearFormN α) ^ n := by
    rw [← hVdiff]; ring
  have hdiff_zero : ∀ {k : ℕ} {P : MvPolynomial (Fin N) ℝ}, P.IsHomogeneous k → k ≤ n →
      MvPolynomial.eval α P = 0 → polyDiffOp P Vm = polyDiffOp P Vp := fun hPhom hkn hPeval ↦
    sub_eq_zero.mp <| by
      rw [← map_sub, show Vm - Vp = (ambientVolumePoly Tm) ιm - (ambientVolumePoly Tp) ιp from rfl,
        hVdiff, ← MvPolynomial.smul_eq_C_mul, map_smul,
        polyDiffOp_supportLinearFormN_pow α hPhom hkn, hPeval, map_zero, zero_mul, smul_zero,
        smul_zero]
  have hsig_minus_star : ∀ (k : ℕ) (hk : 2 * k ≤ n),
      _root_.sigPos (Bm (hm ∘ ιm) k hk).toQuadraticMap =
        _root_.sigPos (Bm (h_star ∘ ιm) k hk).toQuadraticMap ∧
      _root_.sigNeg (Bm (hm ∘ ιm) k hk).toQuadraticMap =
        _root_.sigNeg (Bm (h_star ∘ ιm) k hk).toQuadraticMap := fun k hk ↦
    (sig_lefschetzBilinForm_eq_of_line_nondegenerate Tm) k hk fun t ⟨ht0, ht1⟩ ↦ by
      rw [show (1 - t) • (hm ∘ ιm) + t • (h_star ∘ ιm) = ((1 - t) • hm + t • h_star) ∘ ιm by
        ext r; simp]
      rcases eq_or_lt_of_le ht1 with rfl | htlt
      · simpa using hwallm k hk
      · rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap Tm), LinearMap.ker_eq_bot]
        exact ((satisfiesHardLefschetz_iff Tm) _).mp (hHLm _ (hsegm t ⟨ht0, htlt⟩)) k hk
  have hjump : ∀ (k : ℕ) (hk : 2 * k ≤ n),
      _root_.sigPos (Bp (hp_vec ∘ ιp) k hk).toQuadraticMap =
        _root_.sigPos (Bm (hm ∘ ιm) k hk).toQuadraticMap +
          (if p ≤ k ∧ Even (k - p) then 1 else 0) ∧
      _root_.sigNeg (Bp (hp_vec ∘ ιp) k hk).toQuadraticMap =
        _root_.sigNeg (Bm (hm ∘ ιm) k hk).toQuadraticMap +
          (if p ≤ k ∧ ¬ Even (k - p) then 1 else 0) := by
    intro k hk; have := finiteDimensional_gradedQuotient Mp (polytopeAnnIdeal Tp) k
    let qm := (ambientQuotMap Tm) ιm k; let qp := (ambientQuotMap Tp) ιp k
    have hker_le : ∀ P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k, qp P = 0 → qm P = 0 :=
      fun P hP ↦ by
        have hPann := ((ambientQuotMap_eq_zero_iff Tp) hιp k P).mp hP
        exact ((ambientQuotMap_eq_zero_iff Tm) hιm k P).mpr ((hdiff_zero P.property (by omega)
          (eval_zero_of_ann_of_sub_pow (neg_ne_zero.mpr hc_ne) hVdiff_sym hi₀ hPm_hom hPm_ann
            hPm_eval (by omega) P.property hPann)).trans hPann)
    have hsub_zero : ∀ P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k,
        qp ⟨MvPolynomial.rename ιp (restrictVarAlgHom ιp P.val) - P.val,
          ((isHomogeneous_restrictVarAlgHom ιp P.property).rename_isHomogeneous).sub
            P.property⟩ = 0 :=
      fun P ↦ by
        rw [(ambientQuotMap_eq_zero_iff Tp) hιp, map_sub, LinearMap.sub_apply,
          ambientVolumePoly_def,
          polyDiffOp_rename_apply hιp, polyDiffOp_apply_rename_eq hιp, sub_self]
    let π : gradedQuotient Mp (polytopeAnnIdeal Tp) k →ₗ[ℝ]
        gradedQuotient Mm (polytopeAnnIdeal Tm) k :=
      Submodule.liftQ _
        { toFun := fun P ↦ qm ⟨MvPolynomial.rename ιp P.val, P.property.rename_isHomogeneous⟩
          map_add' := fun P Q ↦ by rw [← map_add]; congr 1; exact Subtype.ext (by simp [map_add])
          map_smul' := fun a P ↦ by
            rw [← map_smul]; congr 1; exact Subtype.ext (by simp [map_smul]) }
        fun P hP ↦ hker_le ⟨MvPolynomial.rename ιp P.val, P.property.rename_isHomogeneous⟩
            <| by
          have hPann : polyDiffOp P.val (volumePoly Tp) = 0 := (mem_polytopeAnnIdeal_iff Tp).mp hP
          rw [(ambientQuotMap_eq_zero_iff Tp) hιp, ambientVolumePoly_def,
            polyDiffOp_rename_apply hιp,
            hPann, map_zero]
    have hπ_qp : ∀ P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k, π (qp P) = qm P := fun P ↦
      sub_eq_zero.mp <| by
        change qm ⟨MvPolynomial.rename ιp (restrictVarAlgHom ιp P.val), _⟩ - qm P = 0
        rw [← map_sub]; exact hker_le _ (hsub_zero P)
    have hπ_surj : Function.Surjective π := fun y ↦ by
      obtain ⟨P, rfl⟩ := (ambientQuotMap_surjective Tm) hιm k y; exact ⟨qp P, hπ_qp P⟩
    by_cases hkp : p ≤ k
    · let ev : gradedQuotient Mp (polytopeAnnIdeal Tp) k →ₗ[ℝ] ℝ := Submodule.liftQ _
          { toFun := fun P ↦ MvPolynomial.eval α (MvPolynomial.rename ιp P.val)
            map_add' := fun P Q ↦ by simp [map_add]
            map_smul' := fun a P ↦ by
              change MvPolynomial.eval α (MvPolynomial.rename ιp (a • P.val)) = _
              rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; rfl }
          fun P hP ↦ by
            have hPann : polyDiffOp P.val (volumePoly Tp) = 0 := (mem_polytopeAnnIdeal_iff Tp).mp hP
            exact eval_zero_of_ann_of_sub_pow (neg_ne_zero.mpr hc_ne) hVdiff_sym hi₀ hPm_hom
              hPm_ann hPm_eval (by omega) P.property.rename_isHomogeneous
              (by rw [ambientVolumePoly_def, polyDiffOp_rename_apply hιp, hPann, map_zero])
      have hev_qp : ∀ P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k,
          ev (qp P) = MvPolynomial.eval α P.val := fun P ↦ sub_eq_zero.mp <| by
        have h0 := eval_zero_of_ann_of_sub_pow (neg_ne_zero.mpr hc_ne) hVdiff_sym hi₀ hPm_hom
          hPm_ann hPm_eval (by omega)
          (((isHomogeneous_restrictVarAlgHom ιp P.property).rename_isHomogeneous).sub P.property)
          (((ambientQuotMap_eq_zero_iff Tp) hιp k _).mp (hsub_zero P))
        rwa [map_sub] at h0
      let E_raw : MvPolynomial (Fin N) ℝ := Pm * (MvPolynomial.X i₀) ^ (k - p)
      have hE_raw_hom : E_raw.IsHomogeneous k := by
        have h1 := hPm_hom.mul ((MvPolynomial.isHomogeneous_X ℝ i₀).pow (k - p))
        rwa [one_mul, Nat.add_sub_cancel' hkp] at h1
      let E_k : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k :=
        (MvPolynomial.eval α E_raw)⁻¹ • ⟨E_raw, hE_raw_hom⟩
      have hE_eval : MvPolynomial.eval α E_k.val = 1 := by
        change MvPolynomial.eval α ((MvPolynomial.eval α E_raw)⁻¹ • E_raw) = 1
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          inv_mul_cancel₀ (by dsimp only [E_raw]; rw [map_mul, map_pow, MvPolynomial.eval_X]
                              exact mul_ne_zero hPm_eval (pow_ne_zero _ hi₀))]
      have hE_ann : polyDiffOp E_k.val ((ambientVolumePoly Tm) ιm) = 0 := by
        change polyDiffOp ((MvPolynomial.eval α E_raw)⁻¹ • (Pm * MvPolynomial.X i₀ ^ (k - p))) _ = 0
        rw [map_smul, LinearMap.smul_apply, mul_comm Pm, polyDiffOp_mul, mul_apply_eq_comp,
          hPm_ann, map_zero, smul_zero]
      let e_k : gradedQuotient Mp (polytopeAnnIdeal Tp) k := qp E_k
      have hev_ek : ev e_k = 1 := by rw [hev_qp, hE_eval]
      have hπ_ek : π e_k = 0 := by
        rw [hπ_qp, ((ambientQuotMap_eq_zero_iff Tm) hιm k E_k).mpr hE_ann]
      have he_k_ne : e_k ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hev_ek; norm_num at hev_ek
      let W := LinearMap.ker ev
      have hsub_W : ∀ x, x - ev x • e_k ∈ W := fun x ↦ by
        change ev (x - ev x • e_k) = 0; rw [map_sub, map_smul, hev_ek, smul_eq_mul, mul_one,
          sub_self]
      have hcompl : IsCompl W (ℝ ∙ e_k) := ⟨Submodule.disjoint_def.mpr fun x hxW hxE ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxE
          have h0 : ev (c • e_k) = 0 := hxW
          rw [map_smul, hev_ek, smul_eq_mul, mul_one] at h0; rw [h0, zero_smul],
        codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ by
          rw [show x = (x - ev x • e_k) + ev x • e_k by abel]
          exact Submodule.add_mem_sup (hsub_W x)
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩
      let eW : W ≃ₗ[ℝ] gradedQuotient Mm (polytopeAnnIdeal Tm) k :=
        LinearEquiv.ofBijective (π.comp W.subtype) ⟨by
            rw [injective_iff_map_eq_zero]; intro ⟨x, hxW⟩ hx0
            obtain ⟨P, rfl⟩ := (ambientQuotMap_surjective Tp) hιp k x
            have hPannm : polyDiffOp P.val Vm = 0 := by
              rw [← (ambientQuotMap_eq_zero_iff Tm) hιm k P, ← hπ_qp P]; exact hx0
            exact Subtype.ext (((ambientQuotMap_eq_zero_iff Tp) hιp k P).mpr
              ((hdiff_zero P.property (by omega)
                  (by rw [← hev_qp P]; exact hxW)).symm.trans hPannm)),
          fun y ↦ by obtain ⟨x, rfl⟩ := hπ_surj y
                     exact ⟨⟨x - ev x • e_k, hsub_W x⟩, by simp [map_sub, map_smul, hπ_ek]⟩⟩
      have horth_any : ∀ (h : Fin N → ℝ), ∀ w ∈ W, ∀ z ∈ (ℝ ∙ e_k),
          Bp (h ∘ ιp) k hk w z = 0 := fun h w hw z hz ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        obtain ⟨P, rfl⟩ := (ambientQuotMap_surjective Tp) hιp k w
        have hPeval : MvPolynomial.eval α P.val = 0 := by rw [← hev_qp P]; exact hw
        rw [map_smul, smul_eq_mul, (ambientQuotMap_lefschetzBilinForm Tp) hιp h k hk P E_k, hVplus,
          map_sub, map_sub, show polyDiffOp ((supportLinearFormN h) ^ (n - 2 * k) * P.val * E_k.val)
            ((ambientVolumePoly Tm) ιm) = 0 by rw [polyDiffOp_mul, mul_apply_eq_comp, hE_ann,
            map_zero], map_zero, constantCoeff_polyDiffOp_C_pow_eq_zero hk α h c_S P.property
                E_k.property
            (by rw [map_mul, map_mul, hPeval, mul_zero, zero_mul]), sub_self, mul_zero, mul_zero]
      have hrest_W : ∀ (h : Fin N → ℝ), (Bp (h ∘ ιp) k hk).toQuadraticMap.restrict W =
          (Bm (h ∘ ιm) k hk).toQuadraticMap.comp eW.toLinearMap := fun h ↦ by
        ext ⟨w, hw⟩; obtain ⟨P, rfl⟩ := (ambientQuotMap_surjective Tp) hιp k w
        have hPeval : MvPolynomial.eval α P.val = 0 := by rw [← hev_qp P]; exact hw
        change Bp (h ∘ ιp) k hk (qp P) (qp P) = Bm (h ∘ ιm) k hk (π (qp P)) (π (qp P))
        rw [hπ_qp P, (ambientQuotMap_lefschetzBilinForm Tp) hιp h k hk P P,
          (ambientQuotMap_lefschetzBilinForm Tm) hιm h k hk P P, hVplus, map_sub, map_sub,
          constantCoeff_polyDiffOp_C_pow_eq_zero hk α h c_S P.property P.property
            (by rw [map_mul, map_mul, hPeval, mul_zero]), sub_zero]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((eventually_sig_lefschetzBilinForm_eq_of_ker_bot Tm) (h_star ∘ ιm) (hp_vec ∘ ιm) k hk
          (hwallm k hk))
      let ε : ℝ := min (1 / 2) (δ / 2); let h_eps : Fin N → ℝ := (1 - ε) • h_star + ε • hp_vec
      have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
      have hsig_eps_minus := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))
      rw [show (1 - ε) • (h_star ∘ ιm) + ε • (hp_vec ∘ ιm) = h_eps ∘ ιm by ext r; simp [h_eps]]
        at hsig_eps_minus
      have hα_eps_neg : MvPolynomial.eval h_eps Lα < 0 := by
        have hL : MvPolynomial.eval h_eps Lα =
            (1 - ε) * MvPolynomial.eval h_star Lα + ε * MvPolynomial.eval hp_vec Lα := by
          simp only [h_eps, Lα, supportLinearFormN_def, map_sum, MvPolynomial.smul_eq_C_mul,
            map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hL, hα_star, mul_zero, zero_add]; exact mul_neg_of_pos_of_neg hε_pos hα_plus
      have hek_sign : 0 < (-1 : ℝ) ^ (k - p) * Bp (h_eps ∘ ιp) k hk e_k e_k := by
        have hek_val : Bp (h_eps ∘ ιp) k hk e_k e_k =
            -((-1 : ℝ) ^ k * c_S * (n.factorial : ℝ) *
              (MvPolynomial.eval h_eps Lα) ^ (n - 2 * k)) := by
          rw [(ambientQuotMap_lefschetzBilinForm Tp) hιp h_eps k hk E_k E_k, hVplus, map_sub,
            map_sub, show polyDiffOp ((supportLinearFormN h_eps) ^ (n - 2 * k) * E_k.val * E_k.val)
              ((ambientVolumePoly Tm) ιm) = 0 by rw [polyDiffOp_mul, mul_apply_eq_comp, hE_ann,
              map_zero], map_zero, zero_sub, ← MvPolynomial.smul_eq_C_mul, map_smul,
            MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C,
            constantCoeff_polyDiffOp_supportLinearFormN_pow α (by
              have h1 := ((isHomogeneous_supportLinearFormN_pow h_eps (n -
                  2 * k)).mul E_k.property).mul
                E_k.property
              rwa [show n - 2 * k + k + k = n by omega] at h1),
            map_mul, map_mul, map_pow, hE_eval, eval_supportLinearFormN_comm]; ring
        rw [hek_val]; let a : ℝ := -MvPolynomial.eval h_eps Lα
        rw [show MvPolynomial.eval h_eps Lα = (-1 : ℝ) * a by dsimp [a]; ring, mul_pow,
          show (-1 : ℝ) ^ (k - p) * -((-1 : ℝ) ^ k * c_S * (n.factorial : ℝ) *
            ((-1 : ℝ) ^ (n - 2 * k) * a ^ (n - 2 * k))) =
            ((-1 : ℝ) ^ (k - p + 1 + k + (n - 2 * k))) * (c_S * ((n.factorial : ℝ) *
              a ^ (n - 2 * k))) by rw [pow_add, pow_add, pow_add, pow_one]; ring,
          show k - p + 1 + k + (n - 2 * k) = q by omega, ← mul_assoc]
        exact mul_pos hc_sign (mul_pos (Nat.cast_pos.mpr n.factorial_pos)
          (pow_pos (neg_pos.mpr hα_eps_neg) _))
      have horth_p : ∀ a ∈ W, ∀ b ∈ (ℝ ∙ e_k),
          QuadraticMap.polar (Bp (h_eps ∘ ιp) k hk).toQuadraticMap a b = 0 := fun a ha b hb ↦ by
        rw [LinearMap.BilinMap.polar_toQuadraticMap, horth_any h_eps a ha b hb,
          ((isSymm_lefschetzBilinForm Tp) (h_eps ∘ ιp) k hk).eq b a,
          horth_any h_eps a ha b hb, add_zero]
      have horth_sig := And.intro
        (QuadraticForm.sigPos_eq_add_of_isCompl _ hcompl horth_p)
        (QuadraticForm.sigNeg_eq_add_of_isCompl _ hcompl horth_p)
      rw [hrest_W h_eps, QuadraticForm.sigPos_comp_of_surjective _ eW.surjective,
        QuadraticForm.sigNeg_comp_of_surjective _ eW.surjective] at horth_sig
      have hh_eps_plus : h_eps ∘ ιp ∈ Tp.cone := by
        have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have h1 := hsegp (1 - ε) ⟨by linarith, by linarith⟩
        rwa [show ((1 - (1 - ε)) • hp_vec + (1 - ε) • h_star) ∘ ιp = h_eps ∘ ιp by
          ext r; simp [h_eps]; ring] at h1
      have hsig_plus_eq := sig_lefschetzBilinForm_eq_of_line_nondegenerate Tp (h₀ := hp_vec ∘ ιp)
        (h₁ := h_eps ∘ ιp) k hk fun t ⟨ht0, ht1⟩ ↦ by
          rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap Tp), LinearMap.ker_eq_bot]
          exact ((satisfiesHardLefschetz_iff Tp) _).mp (hHLp _ (Tp.convex_cone
            (by simpa using hsegp 0 ⟨le_rfl, zero_lt_one⟩) hh_eps_plus (by linarith) ht0
            (by ring))) k hk
      have hspan_sig := sig_span_singleton (Bp (h_eps ∘ ιp) k hk).toQuadraticMap he_k_ne
      by_cases hev : Even (k - p)
      · obtain ⟨hsp1, hsn0⟩ := hspan_sig.1 (by simpa [hev.neg_one_pow] using hek_sign)
        dsimp only [Bm, Bp] at hsig_plus_eq horth_sig hsp1 hsn0 hsig_eps_minus hsig_minus_star ⊢
        rw [hsig_plus_eq.1, hsig_plus_eq.2, horth_sig.1, horth_sig.2, hsp1, hsn0,
          hsig_eps_minus.1, hsig_eps_minus.2, (hsig_minus_star k hk).1, (hsig_minus_star k hk).2]
        simp [hkp, hev]
      · have hneg_ek : Bp (h_eps ∘ ιp) k hk e_k e_k < 0 := by
          rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow] at hek_sign; linarith
        obtain ⟨hsp0, hsn1⟩ := hspan_sig.2 hneg_ek
        dsimp only [Bm, Bp] at hsig_plus_eq horth_sig hsp0 hsn1 hsig_eps_minus hsig_minus_star ⊢
        rw [hsig_plus_eq.1, hsig_plus_eq.2, horth_sig.1, horth_sig.2, hsp0, hsn1,
          hsig_eps_minus.1, hsig_eps_minus.2, (hsig_minus_star k hk).1, (hsig_minus_star k hk).2]
        simp [hkp, hev]
    · let eπ : gradedQuotient Mp (polytopeAnnIdeal Tp) k ≃ₗ[ℝ]
          gradedQuotient Mm (polytopeAnnIdeal Tm) k :=
        LinearEquiv.ofBijective π ⟨by
            rw [injective_iff_map_eq_zero]; intro x hx
            obtain ⟨P, rfl⟩ := (ambientQuotMap_surjective Tp) hιp k x
            have hPannm : polyDiffOp P.val Vm = 0 := by
              rw [← (ambientQuotMap_eq_zero_iff Tm) hιm k P, ← hπ_qp P]; exact hx
            exact ((ambientQuotMap_eq_zero_iff Tp) hιp k P).mpr ((hdiff_zero P.property (by omega)
              (eval_zero_of_ann_of_sub_pow hc_ne hVdiff hi₀ hPp_hom hPp_ann hPp_eval (by omega)
                P.property hPannm)).symm.trans hPannm), hπ_surj⟩
      have hB_star_eq : ∀ x y, Bp (h_star ∘ ιp) k hk x y = Bm (h_star ∘ ιm) k hk (eπ x) (eπ y) :=
        fun x y ↦ by
          obtain ⟨P, rfl⟩ := (ambientQuotMap_surjective Tp) hιp k x
          obtain ⟨Q, rfl⟩ := (ambientQuotMap_surjective Tp) hιp k y
          change Bp (h_star ∘ ιp) k hk (qp P) (qp Q) = Bm (h_star ∘ ιm) k hk (π (qp P)) (π (qp Q))
          rw [hπ_qp P, hπ_qp Q, (ambientQuotMap_lefschetzBilinForm Tp) hιp h_star k hk P Q,
            (ambientQuotMap_lefschetzBilinForm Tm) hιm h_star k hk P Q, hVplus, map_sub, map_sub,
            constantCoeff_polyDiffOp_C_pow_eq_zero hk α h_star c_S P.property Q.property
              (by rw [map_mul, map_mul, map_pow, eval_supportLinearFormN_comm, hα_star,
                zero_pow (by omega : n - 2 * k ≠ 0), zero_mul, zero_mul]), sub_zero]
      have hwallp : (Bp (h_star ∘ ιp) k hk).ker = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x hx
        have hx' : eπ x ∈ (Bm (h_star ∘ ιm) k hk).ker := LinearMap.mem_ker.mpr <|
          LinearMap.ext fun y ↦ by
            have h0 := LinearMap.congr_fun hx (eπ.symm y)
            rwa [hB_star_eq, eπ.apply_symm_apply] at h0
        rw [hwallm k hk, Submodule.mem_bot] at hx'; exact eπ.injective (by simpa using hx')
      have hsig_plus_star := sig_lefschetzBilinForm_eq_of_line_nondegenerate Tp (h₀ :=
        hp_vec ∘ ιp)
        (h₁ := h_star ∘ ιp) k hk fun t ⟨ht0, ht1⟩ ↦ by
          rw [show (1 - t) • (hp_vec ∘ ιp) + t • (h_star ∘ ιp) =
            ((1 - t) • hp_vec + t • h_star) ∘ ιp by ext r; simp]
          rcases eq_or_lt_of_le ht1 with rfl | htlt
          · simpa using hwallp
          · rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap Tp), LinearMap.ker_eq_bot]
            exact ((satisfiesHardLefschetz_iff Tp) _).mp (hHLp _ (hsegp t ⟨ht0, htlt⟩)) k hk
      have hQ_star_eq : (Bp (h_star ∘ ιp) k hk).toQuadraticMap =
          (Bm (h_star ∘ ιm) k hk).toQuadraticMap.comp eπ.toLinearMap := by
        ext x; exact hB_star_eq x x
      rw [hsig_plus_star.1, hsig_plus_star.2, hQ_star_eq,
        QuadraticForm.sigPos_comp_of_surjective _ eπ.surjective,
        QuadraticForm.sigNeg_comp_of_surjective _ eπ.surjective,
        (hsig_minus_star k hk).1, (hsig_minus_star k hk).2]; simp [hkp]
  rw [(satisfiesHodgeRiemann_iff_sig_of_hl Tm) (hHLm _ (by simpa using hsegm 0 ⟨le_rfl,
    zero_lt_one⟩)),
    (satisfiesHodgeRiemann_iff_sig_of_hl Tp) (hHLp _ (by simpa using hsegp 0 ⟨le_rfl,
      zero_lt_one⟩))]
  have h0_eq : ∀ (hk0 : 2 * 0 ≤ n), _root_.sigNeg (Bp (hp_vec ∘ ιp) 0 hk0).toQuadraticMap =
      _root_.sigNeg (Bm (hm ∘ ιm) 0 hk0).toQuadraticMap := fun hk0 ↦ by
    simpa only [show ¬ p ≤ 0 by omega, false_and, ↓reduceIte, add_zero] using (hjump 0 hk0).2
  have hstep_eq : ∀ (k : ℕ) (hk : 2 * (k + 1) ≤ n),
      (_root_.sigNeg (Bp (hp_vec ∘ ιp) (k + 1) hk).toQuadraticMap =
        _root_.sigPos (Bp (hp_vec ∘ ιp) k (by omega)).toQuadraticMap) ↔
      (_root_.sigNeg (Bm (hm ∘ ιm) (k + 1) hk).toQuadraticMap =
        _root_.sigPos (Bm (hm ∘ ιm) k (by omega)).toQuadraticMap) := fun k hk ↦ by
    have h1 := (hjump (k + 1) hk).2; have h2 := (hjump k (by omega)).1
    have hdelta : (if p ≤ k + 1 ∧ ¬ Even (k + 1 - p) then (1 : ℕ) else 0) =
        (if p ≤ k ∧ Even (k - p) then (1 : ℕ) else 0) := by
      by_cases hpk : p ≤ k
      · simp only [show k + 1 - p = (k - p) + 1 by omega, Nat.even_add_one, not_not, hpk,
          show p ≤ k + 1 by omega, true_and]
      · by_cases hpk1 : p ≤ k + 1
        · simp [hpk, hpk1, show k + 1 - p = 0 by omega]
        · simp [hpk, hpk1]
    rw [h1, h2, hdelta]; omega
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨fun hk0 ↦ (h0_eq hk0).trans (ha hk0),
    fun k hk ↦ (hstep_eq k hk).mpr (hb k hk)⟩,
    fun ⟨ha, hb⟩ ↦ ⟨fun hk0 ↦ (h0_eq hk0).symm.trans (ha hk0),
      fun k hk ↦ (hstep_eq k hk).mp (hb k hk)⟩⟩

/-- **Algebraic Wall-Crossing Hodge--Riemann Invariance** (symmetric in `p, q`): across a simple
wall where `Tm.ambientVolumePoly ιm - Tp.ambientVolumePoly ιp = C c_S * (supportLinearFormN α)^n`
with `0 < (-1)^q * c_S`, `1 ≤ p`, `1 ≤ q`, `p + q = n + 1`, under Hard Lefschetz on both chambers
and wall nondegeneracy on the smaller side (`p ≤ q` or `q ≤ p`), `SatisfiesHodgeRiemann` holds on
`Tm` if and only if it holds on `Tp`. -/
theorem satisfiesHodgeRiemann_iff_of_volumePoly_sub_pow {n Mm Mp N p q : ℕ}
    (Tm : SimplePolytopeType n Mm) (Tp : SimplePolytopeType n Mp)
    {ιm : Fin Mm → Fin N} {ιp : Fin Mp → Fin N}
    (hιm : Function.Injective ιm) (hιp : Function.Injective ιp)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = n + 1)
    {α : Fin N → ℝ} {c_S : ℝ} (hc_sign : 0 < (-1 : ℝ) ^ q * c_S)
    (hVdiff : (ambientVolumePoly Tm) ιm - (ambientVolumePoly Tp) ιp =
      MvPolynomial.C c_S * (supportLinearFormN α) ^ n)
    {Pm Pp : MvPolynomial (Fin N) ℝ}
    (hPm_hom : Pm.IsHomogeneous p) (hPm_ann : polyDiffOp Pm ((ambientVolumePoly Tm) ιm) = 0)
    (hPm_eval : MvPolynomial.eval α Pm ≠ 0)
    (hPp_hom : Pp.IsHomogeneous q) (hPp_ann : polyDiffOp Pp ((ambientVolumePoly Tp) ιp) = 0)
    (hPp_eval : MvPolynomial.eval α Pp ≠ 0)
    {hm h_star hp_vec : Fin N → ℝ}
    (hsegm : ∀ t ∈ Set.Ico (0 : ℝ) 1, ((1 - t) • hm + t • h_star) ∘ ιm ∈ Tm.cone)
    (hsegp : ∀ t ∈ Set.Ico (0 : ℝ) 1, ((1 - t) • hp_vec + t • h_star) ∘ ιp ∈ Tp.cone)
    (hα_minus : 0 < MvPolynomial.eval hm (supportLinearFormN α))
    (hα_star : MvPolynomial.eval h_star (supportLinearFormN α) = 0)
    (hα_plus : MvPolynomial.eval hp_vec (supportLinearFormN α) < 0)
    (hHLm : ∀ h ∈ Tm.cone, (SatisfiesHardLefschetz Tm) h)
    (hHLp : ∀ h ∈ Tp.cone, (SatisfiesHardLefschetz Tp) h)
    (hwallm : p ≤ q → ∀ (k : ℕ) (hk : 2 * k ≤ n),
      ((lefschetzBilinForm Tm) (h_star ∘ ιm) k hk).ker = ⊥)
    (hwallp : q ≤ p → ∀ (k : ℕ) (hk : 2 * k ≤ n),
      ((lefschetzBilinForm Tp) (h_star ∘ ιp) k hk).ker = ⊥) :
    (SatisfiesHodgeRiemann Tm) (hm ∘ ιm) ↔ (SatisfiesHodgeRiemann Tp) (hp_vec ∘ ιp) := by
  rcases le_total p q with hpq | hqp
  · exact satisfiesHodgeRiemann_iff_of_volumePoly_sub_pow_le Tm Tp hιm hιp hp hpq hsum hc_sign
      hVdiff hPm_hom hPm_ann hPm_eval hPp_hom hPp_ann hPp_eval hsegm hsegp hα_star hα_plus hHLm
      hHLp (hwallm hpq)
  · let α' : Fin N → ℝ := -α; let c_S' : ℝ := -((-1 : ℝ) ^ n * c_S)
    have hL_neg : supportLinearFormN α' = -supportLinearFormN α := by
      simp [supportLinearFormN_def, α', Finset.sum_neg_distrib]
    have hVdiff' : (ambientVolumePoly Tp) ιp - (ambientVolumePoly Tm) ιm =
        MvPolynomial.C c_S' * (supportLinearFormN α') ^ n := by
      rw [hL_neg, neg_pow, show (ambientVolumePoly Tp) ιp - (ambientVolumePoly Tm) ιm =
        -((ambientVolumePoly Tm) ιm - (ambientVolumePoly Tp) ιp) by ring, hVdiff]
      dsimp only [c_S']; simp only [map_neg, map_mul, map_pow, map_one]
      have hsq : (-1 : MvPolynomial (Fin N) ℝ) ^ n * (-1 : MvPolynomial (Fin N) ℝ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      calc -(MvPolynomial.C c_S * (supportLinearFormN α) ^ n) =
              -(((-1 : MvPolynomial (Fin N) ℝ) ^ n * (-1 : MvPolynomial (Fin N) ℝ) ^ n) *
                MvPolynomial.C c_S * (supportLinearFormN α) ^ n) := by rw [hsq, one_mul]
        _ = _ := by ring
    have hc_sign' : 0 < (-1 : ℝ) ^ p * c_S' := by
      dsimp only [c_S']
      have h1 : (-1 : ℝ) ^ p * (-1 : ℝ) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ q := by
        rw [show (-1 : ℝ) ^ p * (-1 : ℝ) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (p + 1 + n) by
          rw [pow_add, pow_add, pow_one], show p + 1 + n = q + 2 * p by omega, pow_add, pow_mul]
        norm_num
      rw [show (-1 : ℝ) ^ p * -((-1 : ℝ) ^ n * c_S) =
        ((-1 : ℝ) ^ p * (-1 : ℝ) * (-1 : ℝ) ^ n) * c_S by ring, h1]; exact hc_sign
    have heval_neg : ∀ {d : ℕ} {P : MvPolynomial (Fin N) ℝ}, P.IsHomogeneous d →
        MvPolynomial.eval α P ≠ 0 → MvPolynomial.eval α' P ≠ 0 := fun {d} {P} hP hne ↦ by
      have := hP.eval_smul (-1 : ℝ) α; rw [show (-1 : ℝ) • α = α' by ext i; simp [α']] at this
      rw [this]; exact mul_ne_zero (pow_ne_zero d (by norm_num)) hne
    exact (satisfiesHodgeRiemann_iff_of_volumePoly_sub_pow_le Tp Tm hιp hιm hq hqp (by omega)
      hc_sign' hVdiff' hPp_hom hPp_ann (heval_neg hPp_hom hPp_eval) hPm_hom hPm_ann
      (heval_neg hPm_hom hPm_eval) hsegp hsegm (by rw [hL_neg, map_neg, hα_star, neg_zero])
      (by rw [hL_neg, map_neg]; linarith) hHLp hHLm (hwallp hqp)).symm

end SimplePolytopeType

end PaperLib.Convex
