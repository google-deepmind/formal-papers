module
public import PaperLib.Probability.RandomMatrixUniversality.GOETridiagonal
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Topology.Order.FiniteFamily
/-! # Exact GOE Joint Eigenvalue Density (`β = 1`) via Dumitriu--Edelman Tridiagonalization
Proves the ordered/symmetrized GOE joint eigenvalue density, `β = 1` Mehta--Selberg integral, and
a.s. eigenvalue simplicity via moment-space Jacobians (`psi1`/`psi2`) and Dirichlet integration. -/
public section
noncomputable section
open Function InnerProductSpace Matrix MeasureTheory Polynomial ProbabilityTheory Set
open TauCeti.Probability
open Real (sqrt exp Gamma rpow_pos_of_pos Gamma_pos_of_pos)
open ENNReal (ofReal)
open Finset (sum_congr prod_congr sum_add_distrib prod_mul_distrib prod_const prod_filter
  sum_eq_single sum_eq_zero prod_eq_one card_univ mem_filter mem_erase prod_pos
  prod_nonneg add_sum_erase sum_ite_eq mul_sum prod_comm abs_prod mem_Ioi mem_range prod_eq_zero)
open Fintype (card_fin)
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology
namespace ProbabilityTheory
/-! ### Vandermonde product and GOE joint eigenvalue densities -/
/-- Unsigned Vandermonde product `∏_{i < j} |x i - x j|` on `Fin N → ℝ`. -/
def twVdmProd₁ {N : ℕ} (x : Fin N → ℝ) : ℝ := ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j|
/-- Definitional expansion of `twVdmProd₁`. -/
theorem twVdmProd_def {N : ℕ} (x : Fin N → ℝ) :
    twVdmProd₁ x = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| := (rfl)
/-- `twVdmProd₁` equals the absolute value of the Vandermonde determinant. -/
theorem vandermondeProd_eq_abs_det_vandermonde {N : ℕ} (x : Fin N → ℝ) :
    twVdmProd₁ x = |(vandermonde x).det| := by
  rw [twVdmProd_def, det_vandermonde, abs_prod]
  exact prod_congr rfl fun _ _ ↦ by rw [abs_prod]; exact prod_congr rfl fun _ _ ↦ abs_sub_comm _ _
/-- `twVdmProd₁ x` is nonnegative. -/
private lemma vandermondeProd_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ twVdmProd₁ x := by
  rw [vandermondeProd_eq_abs_det_vandermonde]; exact abs_nonneg _
/-- On strictly decreasing tuples, `twVdmProd₁ x` is strictly positive. -/
theorem twVdmProd_pos_strictAnti₁ {N : ℕ} {x : Fin N → ℝ} (hx : StrictAnti x) :
    0 < twVdmProd₁ x :=
  prod_pos fun _ _ ↦ prod_pos fun _ hj ↦ abs_pos.mpr (sub_pos.mpr (hx (mem_Ioi.mp hj))).ne'
/-- `twVdmProd₁` is invariant under every permutation of coordinates. -/
@[simp] theorem twVdmProd_comp_perm₁ {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    twVdmProd₁ (x ∘ σ) = twVdmProd₁ x := by
  rw [vandermondeProd_eq_abs_det_vandermonde, vandermondeProd_eq_abs_det_vandermonde,
    show vandermonde (x ∘ σ) = (vandermonde x).submatrix σ id by ext _ _; simp [vandermonde_apply],
    det_permute, abs_mul]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
/-- Scaling homogeneity of `twVdmProd₁`. -/
theorem twVdmProd_smul₁ {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    twVdmProd₁ (c • x) = |c| ^ (N * (N - 1) / 2) * twVdmProd₁ x := by
  rw [vandermondeProd_eq_abs_det_vandermonde, vandermondeProd_eq_abs_det_vandermonde,
    show vandermonde (c • x) = vandermonde x * diagonal (fun j : Fin N ↦ c ^ j.val) by
      ext _ _; simp [mul_diagonal, vandermonde_apply, mul_pow, mul_comm],
    det_mul, det_diagonal, abs_mul, abs_prod, mul_comm]
  congr 1; simp_rw [abs_pow, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id]
/-- `twVdmProd₁` is continuous. -/
@[fun_prop]
theorem tw_cont_vdmProd₁ (N : ℕ) : Continuous (twVdmProd₁ (N := N)) := by
  unfold twVdmProd₁; fun_prop
/-- `twVdmProd₁` is measurable. -/
@[fun_prop] theorem measurable_vandermondeProd (N : ℕ) : Measurable (twVdmProd₁ (N := N)) :=
  (tw_cont_vdmProd₁ N).measurable
/-- The strictly decreasing Weyl chamber `{x : Fin N → ℝ | StrictAnti x}`. -/
def goeOrderedChamber (N : ℕ) : Set (Fin N → ℝ) := {x | StrictAnti x}
/-- Definitional expansion of `goeOrderedChamber`. -/
theorem goeOrderedChamber_def (N : ℕ) : goeOrderedChamber N = {x | StrictAnti x} := (rfl)
/-- `goeOrderedChamber N` is open. -/
theorem isOpen_goeOrderedChamber (N : ℕ) : IsOpen (goeOrderedChamber N) :=
  TauCeti.isOpen_setOf_strictAnti
/-- `goeOrderedChamber N` is measurable. -/
theorem measurableSet_goeOrderedChamber (N : ℕ) : MeasurableSet (goeOrderedChamber N) :=
  (isOpen_goeOrderedChamber N).measurableSet
/-- Exact normalizing constant `2^{N/2} ∏_{k=1}^N Γ(k/2)` for the ordered GOE eigenvalue density. -/
def goeOrderedNormalizingConst (N : ℕ) : ℝ :=
  (2 : ℝ) ^ ((N : ℝ) / 2) * ∏ k ∈ Finset.range N, Gamma (((k + 1 : ℕ) : ℝ) / 2)
/-- Definitional expansion of `goeOrderedNormalizingConst`. -/
theorem goeOrderedNormalizingConst_def (N : ℕ) : goeOrderedNormalizingConst N =
    (2 : ℝ) ^ ((N : ℝ) / 2) * ∏ k ∈ Finset.range N, Gamma (((k + 1 : ℕ) : ℝ) / 2) := (rfl)
/-- `goeOrderedNormalizingConst N` is strictly positive for all `N`. -/
theorem goeOrderedNormalizingConst_pos (N : ℕ) : 0 < goeOrderedNormalizingConst N :=
  mul_pos (rpow_pos_of_pos zero_lt_two _) (prod_pos fun _ _ ↦ Gamma_pos_of_pos (by positivity))
/-- Real-valued ordered GOE joint eigenvalue density for `goeRealMatrix N` on `Fin N → ℝ`. -/
def goeOrderedPDFReal (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (goeOrderedChamber N).indicator (fun y ↦ (goeOrderedNormalizingConst N)⁻¹ * twVdmProd₁ y *
    exp (-(∑ i : Fin N, y i ^ 2) / 2)) x
/-- Definitional expansion of `goeOrderedPDFReal`. -/
theorem goeOrderedPDFReal_def (N : ℕ) (x : Fin N → ℝ) : goeOrderedPDFReal N x =
    (goeOrderedChamber N).indicator (fun y ↦ (goeOrderedNormalizingConst N)⁻¹ * twVdmProd₁ y *
      exp (-(∑ i : Fin N, y i ^ 2) / 2)) x := (rfl)
/-- Value of `goeOrderedPDFReal N` inside the strictly decreasing Weyl chamber. -/
@[simp] theorem goeOrderedPDFReal_of_mem (N : ℕ) {x : Fin N → ℝ} (hx : x ∈ goeOrderedChamber N) :
    goeOrderedPDFReal N x = (goeOrderedNormalizingConst N)⁻¹ * twVdmProd₁ x *
      exp (-(∑ i : Fin N, x i ^ 2) / 2) := by rw [goeOrderedPDFReal_def, Set.indicator_of_mem hx]
/-- `goeOrderedPDFReal N x` is nonnegative everywhere. -/
theorem goeOrderedPDFReal_nonneg (N : ℕ) (x : Fin N → ℝ) : 0 ≤ goeOrderedPDFReal N x :=
  Set.indicator_nonneg (fun y _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr
    (goeOrderedNormalizingConst_pos N).le) (vandermondeProd_nonneg y)) (Real.exp_pos _).le) x
/-- `goeOrderedPDFReal N` vanishes outside the strictly decreasing Weyl chamber. -/
@[simp] theorem goeOrderedPDFReal_of_not_mem (N : ℕ) {x} (hx : x ∉ goeOrderedChamber N) :
    goeOrderedPDFReal N x = 0 := by rw [goeOrderedPDFReal_def, Set.indicator_of_notMem hx]
/-- `goeOrderedPDFReal N` is measurable. -/
@[fun_prop] theorem measurable_goeOrderedPDFReal (N : ℕ) : Measurable (goeOrderedPDFReal N) :=
  ((measurable_const.mul (measurable_vandermondeProd N)).mul (Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).neg.div_const
      2))).indicator (measurableSet_goeOrderedChamber N)
/-- `ℝ≥0∞`-valued ordered GOE joint eigenvalue density for `goeRealMatrix N`. -/
def goeOrderedPDF (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ := ofReal (goeOrderedPDFReal N x)
/-- Definitional expansion of `goeOrderedPDF`. -/
theorem goeOrderedPDF_def (N : ℕ) (x : Fin N → ℝ) :
    goeOrderedPDF N x = ofReal (goeOrderedPDFReal N x) := (rfl)
/-- `goeOrderedPDF N` is measurable. -/
@[fun_prop] theorem measurable_goeOrderedPDF (N : ℕ) : Measurable (goeOrderedPDF N) :=
  ENNReal.measurable_ofReal.comp (measurable_goeOrderedPDFReal N)
/-- Real-valued permutation-invariant GOE joint eigenvalue density for `goeRealMatrix N`. -/
def goeSymmetrizedPDFReal (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  ((N.factorial : ℝ) * goeOrderedNormalizingConst N)⁻¹ * twVdmProd₁ x *
    exp (-(∑ i : Fin N, x i ^ 2) / 2)
/-- Definitional expansion of `goeSymmetrizedPDFReal`. -/
theorem goeSymmetrizedPDFReal_def (N : ℕ) (x : Fin N → ℝ) : goeSymmetrizedPDFReal N x =
    ((N.factorial : ℝ) * goeOrderedNormalizingConst N)⁻¹ * twVdmProd₁ x *
      exp (-(∑ i : Fin N, x i ^ 2) / 2) := (rfl)
/-- `goeSymmetrizedPDFReal N x` is nonnegative everywhere. -/
theorem goeSymmetrizedPDFReal_nonneg (N : ℕ) (x : Fin N → ℝ) : 0 ≤ goeSymmetrizedPDFReal N x :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
    (goeOrderedNormalizingConst_pos N).le)) (vandermondeProd_nonneg x)) (Real.exp_pos _).le
/-- `goeSymmetrizedPDFReal N` is invariant under every permutation of coordinates. -/
@[simp] theorem goeSymmetrizedPDFReal_comp_perm (N : ℕ) (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    goeSymmetrizedPDFReal N (x ∘ σ) = goeSymmetrizedPDFReal N x := by
  rw [goeSymmetrizedPDFReal_def, goeSymmetrizedPDFReal_def, twVdmProd_comp_perm₁]
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ x i ^ 2)]
/-- `goeSymmetrizedPDFReal N` is measurable. -/
@[fun_prop] theorem measurable_goeSymmetrizedPDFReal (N) : Measurable (goeSymmetrizedPDFReal N) :=
  (measurable_const.mul (measurable_vandermondeProd N)).mul (Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).neg.div_const 2))
/-- `ℝ≥0∞`-valued permutation-invariant GOE joint eigenvalue density for `goeRealMatrix N`. -/
def goeSymmetrizedPDF (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ := ofReal (goeSymmetrizedPDFReal N x)
/-- Definitional expansion of `goeSymmetrizedPDF`. -/
theorem goeSymmetrizedPDF_def (N : ℕ) (x : Fin N → ℝ) :
    goeSymmetrizedPDF N x = ofReal (goeSymmetrizedPDFReal N x) := (rfl)
/-- `goeSymmetrizedPDF N` is measurable. -/
@[fun_prop] theorem measurable_goeSymmetrizedPDF (N : ℕ) : Measurable (goeSymmetrizedPDF N) :=
  ENNReal.measurable_ofReal.comp (measurable_goeSymmetrizedPDFReal N)
/-! ### Calculus, product-measure, and confluent Vandermonde helpers -/
private abbrev RVec (m : ℕ) := Fin m → ℝ
private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private lemma det_fderiv_eq_det_jacobian {m : ℕ} {f : RVec m → RVec m} {x : RVec m}
    (hf : DifferentiableAt ℝ f x) : (fderiv ℝ f x).toLinearMap.det =
      (of fun i j : Fin m ↦ deriv (fun t : ℝ ↦ f (update x j t) i) (x j)).det := by
  rw [← LinearMap.det_toMatrix']; congr 1; ext i j
  let γ (t : ℝ) : RVec m := x + (t - x j) • Pi.single j 1
  have hγ_eq (t : ℝ) : γ t = update x j t := funext fun k ↦ by by_cases h : k = j <;> simp [γ, h]
  have hγ : HasDerivAt γ (Pi.single j 1) (x j) := by
    simpa [γ] using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const
      (Pi.single j (1 : ℝ) : RVec m)).const_add x
  have hcomp : HasFDerivAt (fun y : RVec m ↦ f y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp (fderiv ℝ f x))
      (γ (x j)) := by rw [hγ_eq, update_eq_self]
                      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
                        i).hasFDerivAt.comp x hf.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (update x j t) i) ((fderiv ℝ f x) (Pi.single j 1) i)
      (x j) := by simpa [comp_def, hγ_eq] using hcomp.comp_hasDerivAt (x j) hγ
  simp only [LinearMap.toMatrix'_apply, of_apply, hderiv.deriv]; rfl
private lemma measurePreserving_piPerm {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    MeasurePreserving (fun f : α → ℝ ↦ fun b : β ↦ f (e.symm b))
      (volume : Measure (α → ℝ)) (volume : Measure (β → ℝ)) := by
  simpa [show (MeasurableEquiv.piCongrLeft (fun _ : β ↦ ℝ) e : (α → ℝ) → (β → ℝ)) =
      fun f b ↦ f (e.symm b) from funext fun _ ↦ funext fun _ ↦ by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft], volume_pi] using
    measurePreserving_piCongrLeft (fun _ : β ↦ (volume : Measure ℝ)) e
private lemma map_withDensity_of_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} (he : MeasurePreserving e μ ν)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun a ↦ f (e a))).map e = ν.withDensity f := by
  ext s hs; rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (he.measurable hs),
    show (e ⁻¹' s).indicator (fun a ↦ f (e a)) = (s.indicator f) ∘ e from
      funext fun a ↦ by by_cases ha : e a ∈ s <;> simp [indicator, ha]]
  simp only [Function.comp_apply]
  rw [← lintegral_map (hf.indicator hs) he.measurable, he.map_eq, lintegral_indicator hs]
private lemma conj_diagonal_pow {N : ℕ} {U : Mat N} (d : RVec N) (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (m : ℕ) : (U * diagonal d * Uᵀ) ^ m = U * diagonal (fun j ↦ d j ^ m) * Uᵀ := by
  induction m with | zero => simp [h1] | succ m ih =>
    rw [pow_succ, ih, show U * diagonal (fun j ↦ d j ^ m) * Uᵀ * (U * diagonal d * Uᵀ) =
        U * (diagonal (fun j ↦ d j ^ m) * ((Uᵀ * U) * diagonal d)) * Uᵀ by simp [Matrix.mul_assoc],
      h2, Matrix.one_mul, diagonal_mul_diagonal]; simp_rw [← pow_succ]
private lemma pi_withDensity_fin {N : ℕ} (f : Fin N → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (f i))] :
    Measure.pi (fun i : Fin N ↦ (volume : Measure ℝ).withDensity (f i)) =
      (volume : Measure (RVec N)).withDensity (fun x ↦ ∏ i : Fin N, f i (x i)) := by
  induction N with
  | zero =>
    ext s _; by_cases hmem : (Fin.elim0 : RVec 0) ∈ s
    · rw [show s = univ from by ext x; simp only [mem_univ, iff_true]; rwa [Subsingleton.elim x],
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, volume_pi, Measure.pi_univ]; simp
    · rw [show s = ∅ from by
        ext x; simp only [mem_empty_iff_false, iff_false]; rwa [Subsingleton.elim x]]; simp
  | succ m ih =>
    let ν (i : Fin (m + 1)) : Measure ℝ := volume.withDensity (f i)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hsplit : (ν 0).prod (Measure.pi fun i : Fin m ↦ ν i.succ) =
        ((volume : Measure ℝ).prod (volume : Measure (RVec m))).withDensity
          (fun p ↦ ∏ i : Fin (m + 1), f i (e p i)) := by
      have h1 := MeasureTheory.prod_withDensity (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (RVec m))) (g := fun x : RVec m ↦ ∏ i, f i.succ (x i)) (hf 0)
        (Finset.measurable_prod Finset.univ fun (i : Fin m) _ ↦
          (hf i.succ).comp (measurable_pi_apply i))
      simpa only [ν, ih (fun i : Fin m ↦ f i.succ) (fun i ↦ hf i.succ)] using h1.trans (by
        congr 1; funext p; rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove])
    rw [← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq,
      show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm = e from rfl]
    simp only [Fin.succAbove_zero]; rw [hsplit, ← Measure.volume_eq_prod]
    exact map_withDensity_of_mp (f := fun x : RVec (m + 1) ↦ ∏ i, f i (x i))
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm)
      (Finset.measurable_prod Finset.univ fun (i : Fin (m + 1)) _ ↦
        (hf i).comp (measurable_pi_apply i))
private def packEquiv {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : (α → ℝ) × (β → ℝ)) : γ → ℝ :=
  fun c ↦ Sum.elim p.1 p.2 (e.symm c)
private def unpackEquiv {α β γ : Type*} (e : α ⊕ β ≃ γ) (x : γ → ℝ) : (α → ℝ) × (β → ℝ) :=
  (fun a ↦ x (e (Sum.inl a)), fun b ↦ x (e (Sum.inr b)))
private lemma unpackEquiv_packEquiv {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : (α → ℝ) × (β → ℝ)) :
    unpackEquiv e (packEquiv e p) = p := by ext i <;> simp [unpackEquiv, packEquiv]
private lemma packEquiv_unpackEquiv {α β γ : Type*} (e : α ⊕ β ≃ γ) (x : γ → ℝ) :
    packEquiv e (unpackEquiv e x) = x := by
  ext c; simp only [packEquiv, unpackEquiv]; have hc := e.apply_symm_apply c
  cases h : e.symm c with | inl a => rw [h] at hc; simp [hc] | inr b => rw [h] at hc; simp [hc]
private lemma measurePreserving_packEquiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ⊕ β ≃ γ) : MeasurePreserving (packEquiv e)
      ((volume : Measure (α → ℝ)).prod (volume : Measure (β → ℝ))) (volume : Measure (γ → ℝ)) := by
  let toSum : (α → ℝ) × (β → ℝ) → (α ⊕ β → ℝ) := fun p ↦ Sum.elim p.1 p.2
  have hm : Measurable toSum := Measurable.of_eval fun x ↦ by
    cases x with | inl a => exact (measurable_pi_apply a).comp measurable_fst
                 | inr b => exact (measurable_pi_apply b).comp measurable_snd
  refine (measurePreserving_piPerm e).comp ⟨hm, Eq.symm <| Measure.pi_eq fun s hs ↦ ?_⟩
  change (Measure.map toSum _) _ = _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), show toSum ⁻¹' (univ.pi s) =
      (univ.pi (fun a ↦ s (Sum.inl a))) ×ˢ (univ.pi (fun b ↦ s (Sum.inr b))) by
      ext ⟨f, g⟩; simp [toSum, Sum.forall],
    Measure.prod_prod, volume_pi, volume_pi, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
private lemma abs_det_confluentVandermonde {N : ℕ} (lam : RVec N) :
    |(of fun (k j : Fin (N + N)) ↦
        if h : j.val < N then (k.val : ℝ) * (lam ⟨j.val, h⟩) ^ (k.val - 1)
        else (lam ⟨j.val - N, by omega⟩) ^ k.val).det| = (twVdmProd₁ lam) ^ 4 := by
  have hsum : ∑ _ : Fin N, 2 = N + N := by simp; omega
  let e : Fin (N + N) ≃ Σ _ : Fin N, Fin 2 :=
    { toFun := fun j ↦ if h : j.val < N then ⟨⟨j.val, h⟩, 1⟩
        else ⟨⟨j.val - N, by omega⟩, 0⟩
      invFun := fun p ↦ if p.2 = 1 then ⟨p.1.val, by omega⟩ else ⟨N + p.1.val, by omega⟩
      left_inv := fun j ↦ by
        by_cases h : j.val < N
        · simp [h]
        · simp only [h, ↓reduceDIte, Fin.isValue, zero_ne_one, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, k⟩ ↦ by fin_cases k <;> simp [i.isLt, show ¬ N + i.val < N by omega] }
  let τ : Fin (N + N) ≃ Fin (∑ _ : Fin N, 2) := e.trans (finSigmaFinEquiv (n := fun _ ↦ 2))
  let c : Fin (N + N) ≃ Fin (∑ _ : Fin N, 2) := finCongr hsum.symm
  let A := Matrix.confluentVandermonde lam (fun _ : Fin N ↦ 2)
  have hM : (of fun (k j : Fin (N + N)) ↦
      if h : j.val < N then (k.val : ℝ) * (lam ⟨j.val, h⟩) ^ (k.val - 1)
      else (lam ⟨j.val - N, by omega⟩) ^ k.val) =
      ((A.submatrix (c.symm.trans τ) id).submatrix c c)ᵀ := by
    ext k j
    simp only [of_apply, transpose_apply, submatrix_apply, Equiv.trans_apply, id_eq, A, τ, c,
      finCongr_apply]
    change _ = Matrix.confluentVandermonde lam (fun _ ↦ 2)
      (finSigmaFinEquiv (e j)) (Fin.cast hsum.symm k)
    rw [Matrix.confluentVandermonde_finSigmaFinEquiv]
    by_cases hj : j.val < N <;> simp [e, hj]
  have hsign : |(Equiv.Perm.sign (c.symm.trans τ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (c.symm.trans τ)) with hs | hs <;> simp [hs]
  rw [hM, det_transpose, det_submatrix_equiv_self c, det_permute (c.symm.trans τ) A, abs_mul,
    hsign, one_mul, Matrix.det_confluentVandermonde, abs_prod]
  simp_rw [abs_prod, twVdmProd_def, ← Finset.prod_pow]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) from by ext; simp, prod_filter]
  refine prod_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> simp [hij, abs_pow, abs_sub_comm]
/-! ### Open simplex Dirichlet integral and chi density simplification -/
private def openSimplex (n : ℕ) : Set (RVec n) :=
  {w | (∀ i : Fin n, 0 < w i) ∧ ∑ i : Fin n, w i < 1}
private def specW (n : ℕ) (w : RVec n) (j : Fin (n + 1)) : ℝ :=
  if h : j.val < n then w ⟨j.val, h⟩ else 1 - ∑ i : Fin n, w i
private lemma specW_pos {n : ℕ} {w : RVec n} (hw : w ∈ openSimplex n) (j : Fin (n + 1)) :
    0 < specW n w j := by by_cases hj : j.val < n <;> simp only [specW, hj, ↓reduceDIte]
                          · exact hw.1 ⟨j.val, hj⟩
                          · exact sub_pos.mpr hw.2
private lemma sum_specW {n : ℕ} (w : RVec n) : ∑ j : Fin (n + 1), specW n w j = 1 := by
  rw [Fin.sum_univ_castSucc]; simp [specW]
private lemma measurableSet_openSimplex (n : ℕ) : MeasurableSet (openSimplex n) :=
  ((show IsOpen {w : RVec n | ∀ i : Fin n, 0 < w i} by
    rw [show {w : RVec n | ∀ i : Fin n, 0 < w i} = ⋂ i : Fin n, {w | 0 < w i} by ext w; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (f := fun w : RVec n ↦ ∑ i, w i) (by fun_prop) continuous_const)).measurableSet
private lemma measurable_specW (n : ℕ) (j : Fin (n + 1)) : Measurable (fun w ↦ specW n w j) := by
  by_cases hj : j.val < n <;> (simp only [specW, hj, ↓reduceDIte]; fun_prop)
private lemma chiPDFReal_inv_sqrt_two {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    chiPDFReal (k : ℝ) (sqrt 2)⁻¹ x = 2 / Gamma ((k : ℝ) / 2) * x ^ (k - 1) * exp (-(x ^ 2)) := by
  rw [chiPDFReal_of_pos (Nat.cast_pos.mpr hk) (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) hx,
    div_inv_eq_mul, div_inv_eq_mul, Real.mul_rpow hx.le (Real.sqrt_nonneg 2),
    show x ^ ((k : ℝ) - 1) = x ^ (k - 1) by rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one],
    show -((x * sqrt 2) ^ 2) / 2 = -(x ^ 2) by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring]
  have h2 : (2 : ℝ) ^ (1 - (k : ℝ) / 2) * (sqrt 2) ^ ((k : ℝ) - 1) * sqrt 2 = 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, mul_assoc, ← Real.rpow_add zero_lt_two,
      ← Real.rpow_add zero_lt_two,
      show 1 - (k : ℝ) / 2 + (1 / 2 * ((k : ℝ) - 1) + 1 / 2) = 1 by ring, Real.rpow_one]
  linear_combination (Gamma ((k : ℝ) / 2))⁻¹ * x ^ (k - 1) * exp (-x ^ 2) * h2
private lemma lintegral_openSimplex_prod_inv_sqrt (n : ℕ) :
    ∫⁻ w in openSimplex n, ofReal (∏ j : Fin (n + 1), (sqrt (specW n w j))⁻¹) ∂volume =
      ofReal (Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) / Gamma (((n + 1 : ℕ) : ℝ) / 2)) := by
  set p := Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2); set g := Gamma (((n + 1 : ℕ) : ℝ) / 2)
  have hp : 0 < p := Real.rpow_pos_of_pos Real.pi_pos _
  have hg : 0 < g := Real.Gamma_pos_of_pos (by positivity); let a : RVec (n + 1) := fun _ ↦ 1 / 2
  have hone := lintegral_dirichletChartPDF_eq_one (a := a) (fun _ ↦ by norm_num [a]) (Fin.last n)
  let e : Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n} :=
    { toFun := fun j ↦ ⟨j.castSucc, (Fin.castSucc_lt_last j).ne⟩
      invFun := fun i ↦ ⟨i.val.val, by
        have := i.val.isLt; have : i.val.val ≠ n := fun h ↦ i.property (Fin.ext h); omega⟩
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  have hconst : Gamma (∑ i : Fin (n + 1), a i) / ∏ i : Fin (n + 1), Gamma (a i) = g / p := by
    rw [show ∑ i : Fin (n + 1), a i = ((n + 1 : ℕ) : ℝ) / 2 by simp [a, div_eq_mul_inv],
      show ∏ i : Fin (n + 1), Gamma (a i) = p by
        simp only [a, Real.Gamma_one_half_eq, prod_const, card_univ, card_fin]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
        congr 1; ring]
  rw [← (measurePreserving_piPerm e).map_eq, lintegral_map
    (measurable_dirichletChartPDF a (Fin.last n)) (measurePreserving_piPerm e).measurable,
    show ∫⁻ w : RVec n, dirichletChartPDF a (Fin.last n) (fun i ↦ w (e.symm i)) ∂volume =
      ofReal (g / p) * ∫⁻ w in openSimplex n,
        ofReal (∏ j : Fin (n + 1), (sqrt (specW n w j))⁻¹) ∂volume by
      rw [← lintegral_const_mul _ (f := fun w : RVec n ↦
          ofReal (∏ j : Fin (n + 1), (sqrt (specW n w j))⁻¹))
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun j _ ↦
          (Real.continuous_sqrt.measurable.comp (measurable_specW n j)).inv)),
        ← lintegral_indicator (measurableSet_openSimplex n)]; refine lintegral_congr fun w ↦ ?_
      have hsum : ∑ i : {i : Fin (n + 1) // i ≠ Fin.last n}, w (e.symm i) = ∑ j : Fin n, w j := by
        rw [← Equiv.sum_comp e]; exact sum_congr rfl fun _ _ ↦ by simp
      have hmem : (fun i ↦ w (e.symm i)) ∈ dirichletChartRegion (Fin.last n) ↔ w ∈ openSimplex n :=
        by rw [mem_dirichletChartRegion_iff, hsum]
           exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by simpa using h1 (e j), h2⟩,
             fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 (e.symm i), h2⟩⟩
      by_cases hw : w ∈ openSimplex n
      · simp only [Set.indicator_of_mem hw, dirichletChartPDF_eq_ofReal,
          dirichletChartPDFReal_of_mem a (hmem.mpr hw), hconst]
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        have hpow (x : ℝ) (hx : 0 < x) : x ^ ((1 : ℝ) / 2 - 1) = (sqrt x)⁻¹ := by
          rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by ring, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
        rw [hsum, show ∏ i : {i // i ≠ Fin.last n}, (w (e.symm i)) ^ (a i - 1) =
            ∏ j : Fin n, (sqrt (w j))⁻¹ by
          rw [← Equiv.prod_comp e]
          exact prod_congr rfl fun j _ ↦ by simp only [Equiv.symm_apply_apply, a, hpow _ (hw.1 j)],
          hpow _ (sub_pos.mpr hw.2), show ∏ j : Fin (n + 1), (sqrt (specW n w j))⁻¹ =
              (∏ j : Fin n, (sqrt (w j))⁻¹) * (sqrt (1 - ∑ j : Fin n, w j))⁻¹ by
            rw [Fin.prod_univ_castSucc]
            exact congrArg₂ (· * ·) (prod_congr rfl fun j _ ↦ by simp [specW, j.isLt])
              (by simp [specW]), mul_assoc]
      · simp [Set.indicator_of_notMem hw, mt hmem.mp hw]] at hone
  rw [← one_mul (∫⁻ w in openSimplex n, ofReal (∏ j : Fin (n + 1), (sqrt (specW n w j))⁻¹) ∂volume),
    ← show ofReal (p / g) * ofReal (g / p) = 1 by rw [← ENNReal.ofReal_mul (by positivity),
      show p / g * (g / p) = 1 by field_simp [hp.ne', hg.ne'], ENNReal.ofReal_one],
    mul_assoc, hone, mul_one]
/-! ### Tridiagonal moment map `psi1`, Krylov recursion, and Jacobian -/
private def interleaveIdx (n : ℕ) : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) where
  toFun | Sum.inl r => ⟨2 * r.val, by omega⟩ | Sum.inr r => ⟨2 * r.val + 1, by omega⟩
  invFun k := if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv | Sum.inl _ => by simp [Nat.mul_div_right _ zero_lt_two]
           | Sum.inr _ => by simp [Nat.mul_add_div zero_lt_two]
  right_inv k := by
    by_cases h : k.val % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> exact Fin.ext (by dsimp; omega)
private abbrev unpackAB (n : ℕ) := unpackEquiv (interleaveIdx n)
private abbrev packAB (n : ℕ) := packEquiv (interleaveIdx n)
private lemma unpackAB_packAB (n : ℕ) (p : RVec (n + 1) × RVec n) :
    unpackAB n (packAB n p) = p := unpackEquiv_packEquiv (interleaveIdx n) p
private lemma symmTridiag_congr {n : ℕ} {x x' : RVec (2 * n + 1)} {i j : Fin (n + 1)}
    (h : ∀ l : Fin (2 * n + 1), l.val ≤ i.val + j.val → x l = x' l) :
    symmTridiag (unpackAB n x).1 (unpackAB n x).2 i j =
      symmTridiag (unpackAB n x').1 (unpackAB n x').2 i j := by
  by_cases h0 : i = j
  · subst h0; rw [symmTridiag_apply_self, symmTridiag_apply_self]
    exact h ⟨2 * i.val, by omega⟩ (by dsimp; omega)
  · by_cases h1 : i.val + 1 = j.val
    · rw [symmTridiag_apply_succ_right _ _ h1, symmTridiag_apply_succ_right _ _ h1]
      exact h ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega)
    · by_cases h2 : j.val + 1 = i.val
      · rw [symmTridiag_apply_succ_left _ _ h2, symmTridiag_apply_succ_left _ _ h2]
        exact h ⟨2 * j.val + 1, by omega⟩ (by dsimp; omega)
      · rw [symmTridiag_apply_of_ne _ _ h0 h1 h2, symmTridiag_apply_of_ne _ _ h0 h1 h2]
private def krylovVec {n : ℕ} (a : RVec (n + 1)) (b : RVec n) (k : ℕ) : RVec (n + 1) :=
  (symmTridiag a b ^ k) *ᵥ Pi.single 0 1
private lemma krylovVec_succ {n : ℕ} (a : RVec (n + 1)) (b : RVec n) (k : ℕ) :
    krylovVec a b (k + 1) = symmTridiag a b *ᵥ krylovVec a b k := by
  rw [krylovVec, krylovVec, pow_succ', mulVec_mulVec]
private lemma krylovVec_eq_zero_of_lt {n : ℕ} (a : RVec (n + 1)) (b : RVec n) :
    ∀ (k : ℕ) (j : Fin (n + 1)), k < j.val → krylovVec a b k j = 0 := by
  intro k; induction k with
  | zero => intro j hj; simp [krylovVec, show j ≠ 0 from fun h ↦ by simp [h] at hj]
  | succ k ih =>
    intro j hj; rw [krylovVec_succ, mulVec, dotProduct]; refine sum_eq_zero fun l _ ↦ ?_
    by_cases hlt : k < l.val
    · rw [ih l hlt, mul_zero]
    · rw [symmTridiag_apply_of_ne a b (fun h ↦ by subst h; omega) (by omega) (by omega), zero_mul]
private lemma krylovVec_diag {n : ℕ} (a : RVec (n + 1)) (b : RVec n) : ∀ (k : ℕ) (hk : k < n + 1),
    krylovVec a b k ⟨k, hk⟩ = ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), b j := by
  intro k; induction k with
  | zero => intro hk; simp [krylovVec, show (⟨0, hk⟩ : Fin (n + 1)) = 0 from rfl]
  | succ k ih =>
    intro hk; rw [krylovVec_succ, mulVec, dotProduct, sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · rw [symmTridiag_apply_succ_left a b (by simp), ih (by omega),
        show Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) by
          ext j; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega, Finset.prod_insert (by simp)]
    · intro l _ hne; by_cases hlt : k < l.val
      · rw [krylovVec_eq_zero_of_lt a b k l hlt, mul_zero]
      · have : l.val ≠ k := fun h ↦ hne (Fin.ext h)
        rw [symmTridiag_apply_of_ne a b
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (by dsimp; omega) (by dsimp; omega), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
private lemma krylovVec_depends {n : ℕ} : ∀ (k : ℕ) (j : Fin (n + 1)) (x x' : RVec (2 * n + 1)),
    (∀ l : Fin (2 * n + 1), l.val < k + j.val → x l = x' l) →
    krylovVec (unpackAB n x).1 (unpackAB n x).2 k j =
      krylovVec (unpackAB n x').1 (unpackAB n x').2 k j := by
  intro k; induction k with | zero => intro _ _ _ _; simp [krylovVec] | succ k ih =>
    intro j x x' hagree; rw [krylovVec_succ, krylovVec_succ, mulVec, mulVec, dotProduct, dotProduct]
    refine sum_congr rfl fun l _ ↦ ?_; by_cases hlt : k < l.val
    · rw [krylovVec_eq_zero_of_lt _ _ k l hlt, krylovVec_eq_zero_of_lt _ _ k l hlt]; ring
    · by_cases hfar : l.val ≤ j.val + 1
      · exact congrArg₂ (· * ·) (symmTridiag_congr fun r hr ↦ hagree r (by omega))
          (ih l x x' fun r hr ↦ hagree r (by omega))
      · rw [symmTridiag_apply_of_ne _ _ (fun h ↦ by subst h; omega) (by omega) (by omega),
          symmTridiag_apply_of_ne _ _ (fun h ↦ by subst h; omega) (by omega) (by omega)]; ring
private lemma differentiable_krylovVec {n : ℕ} (k : ℕ) (j : Fin (n + 1)) :
    Differentiable ℝ (fun x : RVec (2 * n + 1) ↦
      krylovVec (unpackAB n x).1 (unpackAB n x).2 k j) := by
  induction k generalizing j with
  | zero => simp_rw [krylovVec, pow_zero, one_mulVec]; exact differentiable_const _
  | succ k ih =>
    intro x; simp_rw [krylovVec_succ, mulVec, dotProduct]
    refine DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.mul ?_ (ih l x)
    by_cases h0 : j = l
    · subst h0; simp_rw [symmTridiag_apply_self]; exact (differentiable_apply _) x
    · by_cases h1 : j.val + 1 = l.val
      · simp_rw [symmTridiag_apply_succ_right _ _ h1]; exact (differentiable_apply _) x
      · by_cases h2 : l.val + 1 = j.val
        · simp_rw [symmTridiag_apply_succ_left _ _ h2]; exact (differentiable_apply _) x
        · simp_rw [symmTridiag_apply_of_ne _ _ h0 h1 h2]; exact differentiableAt_const _
private def psi1 (n : ℕ) (x : RVec (2 * n + 1)) : RVec (2 * n + 1) :=
  fun k ↦ krylovVec (unpackAB n x).1 (unpackAB n x).2 (k.val + 1) 0
private lemma psi1_eq_pow_apply {n : ℕ} (x : RVec (2 * n + 1)) (k : Fin (2 * n + 1)) :
    psi1 n x k = (symmTridiag (unpackAB n x).1 (unpackAB n x).2 ^ (k.val + 1)) 0 0 := by
  simp [psi1, krylovVec]
private lemma differentiable_psi1 (n : ℕ) : Differentiable ℝ (psi1 n) :=
  fun x ↦ differentiableAt_pi.mpr fun k ↦ (differentiable_krylovVec (k.val + 1) 0) x
private lemma krylovVec_dot_symm {n : ℕ} (a : RVec (n + 1)) (b : RVec n) (p q : ℕ) :
    krylovVec a b (p + q) 0 = dotProduct (krylovVec a b p) (krylovVec a b q) := by
  rw [show krylovVec a b (p + q) 0 = (symmTridiag a b ^ (p + q)) 0 0 by simp [krylovVec],
    pow_add, ← show (symmTridiag a b ^ p)ᵀ = symmTridiag a b ^ p by
      rw [transpose_pow, symmTridiag_transpose], Matrix.mul_apply]
  exact sum_congr rfl fun _ _ ↦ by simp [krylovVec, transpose_apply]
private abbrev bProdSq {n : ℕ} (x : RVec (2 * n + 1)) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), (unpackAB n x).2 j ^ 2
private lemma bProdSq_congr {n : ℕ} {x x' : RVec (2 * n + 1)} {m : ℕ}
    (h : ∀ l : Fin (2 * n + 1), l.val < 2 * m → x l = x' l) : bProdSq x m = bProdSq x' m :=
  prod_congr rfl fun j hj ↦ by
    have := (mem_filter.mp hj).2
    change x (interleaveIdx n (Sum.inr j)) ^ 2 = x' (interleaveIdx n (Sum.inr j)) ^ 2
    rw [h _ (by dsimp [interleaveIdx]; omega)]
private lemma psi1_even_split {n : ℕ} (r : Fin (n + 1)) (x : RVec (2 * n + 1)) :
    ∃ rem : ℝ, psi1 n x ⟨2 * r.val, by omega⟩ = bProdSq x r.val * (unpackAB n x).1 r + rem ∧
      (∀ x' : RVec (2 * n + 1), (∀ l : Fin (2 * n + 1), l.val < 2 * r.val → x l = x' l) →
        psi1 n x' ⟨2 * r.val, by omega⟩ = bProdSq x' r.val * (unpackAB n x').1 r + rem) := by
  let g (y : RVec (2 * n + 1)) (p : Fin (n + 1) × Fin (n + 1)) : ℝ :=
    krylovVec (unpackAB n y).1 (unpackAB n y).2 r.val p.1 *
      symmTridiag (unpackAB n y).1 (unpackAB n y).2 p.1 p.2 *
      krylovVec (unpackAB n y).1 (unpackAB n y).2 r.val p.2
  have hexp (y : RVec (2 * n + 1)) : psi1 n y ⟨2 * r.val, by omega⟩ =
      bProdSq y r.val * (unpackAB n y).1 r + ∑ p ∈ Finset.univ.erase (r, r), g y p := by
    set a := (unpackAB n y).1; set b := (unpackAB n y).2; set v := krylovVec a b r.val
    rw [show psi1 n y ⟨2 * r.val, by omega⟩ = ∑ p : Fin (n + 1) × Fin (n + 1), g y p by
        rw [show psi1 n y ⟨2 * r.val, by omega⟩ = dotProduct v (symmTridiag a b *ᵥ v) by
          simpa [psi1, show 2 * r.val + 1 = r.val + (r.val + 1) by omega, krylovVec_succ, v] using
            krylovVec_dot_symm a b r.val (r.val + 1), dotProduct, Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ ↦ by
          rw [mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun _ _ ↦ by dsimp [g, v]; ring,
      ← add_sum_erase _ _ (Finset.mem_univ (r, r))]; congr 1; dsimp only [g, bProdSq]
    rw [symmTridiag_apply_self, krylovVec_diag _ _ r.val r.isLt, Finset.prod_pow]; ring
  refine ⟨∑ p ∈ Finset.univ.erase (r, r), g x p, hexp x, fun x' hagree ↦ ?_⟩
  rw [hexp x']; congr 1; refine sum_congr rfl fun p hp ↦ ?_; by_cases hi : r.val < p.1.val
  · simp [g, krylovVec_eq_zero_of_lt _ _ r.val p.1 hi]
  · by_cases hj : r.val < p.2.val
    · simp [g, krylovVec_eq_zero_of_lt _ _ r.val p.2 hj]
    · have hlt : p.1.val + p.2.val < 2 * r.val := lt_of_le_of_ne (by omega) fun heq ↦
        (mem_erase.mp hp).1 (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      dsimp only [g]; rw [(krylovVec_depends r.val p.1 x x' fun l hl ↦ hagree l (by omega)).symm,
        (krylovVec_depends r.val p.2 x x' fun l hl ↦ hagree l (by omega)).symm,
        symmTridiag_congr fun l hl ↦ (hagree l (by omega)).symm]
private lemma psi1_odd_split {n : ℕ} (r : Fin n) (x : RVec (2 * n + 1)) :
    ∃ rem : ℝ, psi1 n x ⟨2 * r.val + 1, by omega⟩ = bProdSq x r.val * (unpackAB n x).2 r ^ 2 + rem ∧
      (∀ y : RVec (2 * n + 1), (∀ l : Fin (2 * n + 1), l.val < 2 * r.val + 1 → x l = y l) →
        psi1 n y ⟨2 * r.val + 1, by omega⟩ = bProdSq y r.val * (unpackAB n y).2 r ^ 2 + rem) := by
  let remFn (y : RVec (2 * n + 1)) : ℝ :=
    ∑ i ∈ Finset.univ.erase r.succ, (krylovVec (unpackAB n y).1 (unpackAB n y).2 (r.val + 1) i) ^ 2
  have hexp (y : RVec (2 * n + 1)) :
      psi1 n y ⟨2 * r.val + 1, by omega⟩ = bProdSq y r.val * (unpackAB n y).2 r ^ 2 + remFn y := by
    set a := (unpackAB n y).1; set b := (unpackAB n y).2; set v := krylovVec a b (r.val + 1)
    rw [show psi1 n y ⟨2 * r.val + 1, by omega⟩ = ∑ i : Fin (n + 1), v i ^ 2 by
        simpa [psi1, show 2 * r.val + 1 + 1 = (r.val + 1) + (r.val + 1) by omega, dotProduct, sq,
          v] using krylovVec_dot_symm a b (r.val + 1) (r.val + 1),
      ← add_sum_erase _ _ (Finset.mem_univ r.succ)]; congr 1
    dsimp only [v, bProdSq]; rw [show r.succ = ⟨r.val + 1, by omega⟩ from rfl,
      krylovVec_diag a b (r.val + 1) (by omega),
      show Finset.univ.filter (fun j : Fin n ↦ j.val < r.val + 1) =
          insert r (Finset.univ.filter (fun j : Fin n ↦ j.val < r.val)) by
        ext j; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.prod_insert (by simp), mul_pow, Finset.prod_pow, mul_comm]
  refine ⟨remFn x, hexp x, fun x' hagree ↦ ?_⟩
  rw [hexp x']; congr 1; refine sum_congr rfl fun i hi ↦ ?_; by_cases hlt : r.val + 1 < i.val
  · simp [krylovVec_eq_zero_of_lt _ _ (r.val + 1) i hlt]
  · have : i.val ≠ r.val + 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
    rw [(krylovVec_depends (r.val + 1) i x x' fun l hl ↦ hagree l (by omega)).symm]
private def U1 (n : ℕ) : Set (RVec (2 * n + 1)) := {x | ∀ j : Fin n, 0 < (unpackAB n x).2 j}
private lemma measurableSet_U1 (n : ℕ) : MeasurableSet (U1 n) := by
  rw [show U1 n = ⋂ j : Fin n, {x | 0 < x ⟨2 * j.val + 1, by omega⟩} by
    ext x; simp [U1, unpackEquiv, interleaveIdx]]
  exact MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const (measurable_pi_apply _)
private lemma injOn_psi1 (n : ℕ) : InjOn (psi1 n) (U1 n) := by
  intro x hx x' hx' heq; suffices h : ∀ m : ℕ, ∀ l : Fin (2 * n + 1), l.val < m → x l = x' l from
    funext fun l ↦ h (2 * n + 1) l l.isLt
  intro m; induction m with | zero => intro _ hl; omega | succ m ih =>
    intro l hl; by_cases hlt : l.val < m
    · exact ih l hlt
    · have hbpos (k : ℕ) : bProdSq x k ≠ 0 := (prod_pos fun j _ ↦ sq_pos_of_pos (hx j)).ne'
      by_cases heven : m % 2 = 0
      · let r : Fin (n + 1) := ⟨m / 2, by omega⟩; obtain ⟨_, h1, h2⟩ := psi1_even_split r x
        have hr := congrFun heq ⟨2 * r.val, by omega⟩
        rw [h1, h2 x' (fun k hk ↦ ih k (by dsimp [r] at hk; omega)),
          ← bProdSq_congr (fun k hk ↦ ih k (by dsimp [r] at hk; omega))] at hr
        rw [show l = ⟨2 * r.val, by omega⟩ from Fin.ext (by dsimp [r]; omega)]
        exact mul_left_cancel₀ (hbpos r.val) (add_right_cancel hr)
      · let r : Fin n := ⟨m / 2, by omega⟩; obtain ⟨_, h1, h2⟩ := psi1_odd_split r x
        have hr := congrFun heq ⟨2 * r.val + 1, by omega⟩
        rw [h1, h2 x' (fun k hk ↦ ih k (by dsimp [r] at hk; omega)),
          ← bProdSq_congr (fun k hk ↦ ih k (by dsimp [r] at hk; omega))] at hr
        have hbsq := mul_left_cancel₀ (hbpos r.val) (add_right_cancel hr)
        rw [show l = ⟨2 * r.val + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega)]
        exact (show (unpackAB n x).2 r = (unpackAB n x').2 r by nlinarith [hx r, hx' r])
private lemma card_filter_gt_fin {m : ℕ} (k : ℕ) :
    (Finset.univ.filter fun r : Fin m ↦ k < r.val).card = m - 1 - k := by
  refine (Finset.card_bij (fun r _ ↦ r.val)
    (fun r hr ↦ Finset.mem_Ioo.mpr ⟨(mem_filter.mp hr).2, r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ⟨⟨a, (Finset.mem_Ioo.mp ha).2⟩,
      mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp ha).1⟩, rfl⟩)).trans ?_
  rw [Nat.card_Ioo]; omega
private lemma abs_det_fderiv_psi1 (n : ℕ) {x : RVec (2 * n + 1)} (hx : x ∈ U1 n) :
    |(fderiv ℝ (psi1 n) x).toLinearMap.det| =
      (2 : ℝ) ^ n * ∏ j : Fin n, (unpackAB n x).2 j ^ (4 * (n - j.val) - 1) := by
  rw [det_fderiv_eq_det_jacobian (differentiable_psi1 n x)]
  let J := of fun i j : Fin (2 * n + 1) ↦ deriv (fun t : ℝ ↦ psi1 n (update x j t) i) (x j)
  let b := (unpackAB n x).2
  have hpre (k : Fin (2 * n + 1)) (t : ℝ) :
      ∀ l : Fin (2 * n + 1), l.val < k.val → x l = update x k t l :=
    fun l hl ↦ (update_of_ne (fun h ↦ by subst h; omega) t x).symm
  have hswap (m : ℕ) : ∏ r : Fin m, bProdSq x r.val = ∏ j : Fin n, b j ^ (2 * (m - 1 - j.val)) := by
    simp_rw [bProdSq, prod_filter]; rw [prod_comm]
    exact prod_congr rfl fun j _ ↦ by rw [← prod_filter, prod_const, card_filter_gt_fin, ← pow_mul]
  rw [det_of_isLowerTriangular _ (fun i j hij ↦ by
      have hlt : i.val < j.val := hij; simp only [of_apply]
      rw [show (fun t : ℝ ↦ psi1 n (update x j t) i) = fun _ ↦ psi1 n x i from
        funext fun t ↦ krylovVec_depends (i.val + 1) 0 (update x j t) x fun l hl ↦
          update_of_ne (fun h ↦ by subst h; simp at hl; omega) t x, deriv_const]),
    ← Equiv.prod_comp (interleaveIdx n) (fun k ↦ J k k), Fintype.prod_sum_type,
    show ∏ r : Fin (n + 1), J (interleaveIdx n (Sum.inl r)) (interleaveIdx n (Sum.inl r)) =
        ∏ r : Fin (n + 1), bProdSq x r.val from prod_congr rfl fun r _ ↦ by
      obtain ⟨rem, _, h2⟩ := psi1_even_split r x; simp only [J, of_apply]
      rw [show (fun t : ℝ ↦ psi1 n (update x (interleaveIdx n (Sum.inl r)) t)
          (interleaveIdx n (Sum.inl r))) = fun t ↦ bProdSq x r.val * t + rem from funext fun t ↦ by
        rw [show interleaveIdx n (Sum.inl r) = ⟨2 * r.val, by omega⟩ from rfl,
          h2 _ (hpre ⟨2 * r.val, by omega⟩ t), ← bProdSq_congr (hpre ⟨2 * r.val, by omega⟩ t)]
        simp [unpackEquiv, interleaveIdx]]; simp,
    show ∏ r : Fin n, J (interleaveIdx n (Sum.inr r)) (interleaveIdx n (Sum.inr r)) =
        ∏ r : Fin n, (2 * b r * bProdSq x r.val) from prod_congr rfl fun r _ ↦ by
      obtain ⟨rem, _, h2⟩ := psi1_odd_split r x; simp only [J, of_apply]
      rw [show (fun t : ℝ ↦ psi1 n (update x (interleaveIdx n (Sum.inr r)) t)
          (interleaveIdx n (Sum.inr r))) = fun t ↦ bProdSq x r.val * t ^ 2 + rem from funext fun t ↦
        by rw [show interleaveIdx n (Sum.inr r) = ⟨2 * r.val + 1, by omega⟩ from rfl,
            h2 _ (hpre ⟨2 * r.val + 1, by omega⟩ t),
            ← bProdSq_congr fun l hl ↦ hpre ⟨2 * r.val + 1, by omega⟩ t l (by dsimp; omega)]
           simp [unpackEquiv, interleaveIdx],
        (((hasDerivAt_pow 2 _).const_mul _).add_const rem).deriv]
      dsimp [b, unpackAB, unpackEquiv]; ring,
    hswap (n + 1)]; simp_rw [prod_mul_distrib, prod_const, card_univ, card_fin]
  rw [hswap n, show (∏ j : Fin n, b j ^ (2 * (n + 1 - 1 - j.val))) *
        ((2 : ℝ) ^ n * (∏ j : Fin n, b j) * ∏ j : Fin n, b j ^ (2 * (n - 1 - j.val))) =
      (2 : ℝ) ^ n * ((∏ j : Fin n, b j ^ (2 * (n + 1 - 1 - j.val))) *
        ((∏ j : Fin n, b j) * ∏ j : Fin n, b j ^ (2 * (n - 1 - j.val)))) by ring,
    show (∏ j : Fin n, b j ^ (2 * (n + 1 - 1 - j.val))) *
        ((∏ j : Fin n, b j) * ∏ j : Fin n, b j ^ (2 * (n - 1 - j.val))) =
      ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1) by
        simp_rw [← prod_mul_distrib]
        exact prod_congr rfl fun j _ ↦ by rw [← pow_succ', ← pow_add]; congr 1; omega,
    abs_of_pos (mul_pos (pow_pos zero_lt_two n) (prod_pos fun j _ ↦ pow_pos (hx j) _))]
/-! ### Spectral-to-moments map `psi2`: injectivity and confluent-Vandermonde Jacobian -/
private def splitIdx (n : ℕ) : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) where
  toFun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr j => ⟨n + 1 + j.val, by omega⟩
  invFun k := if h : k.val < n + 1 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - (n + 1), by omega⟩
  left_inv | Sum.inl i => by simp [i.isLt]
           | Sum.inr j => by simp [show ¬ n + 1 + j.val < n + 1 by omega]
  right_inv k := by by_cases h : k.val < n + 1 <;> simp only [h, ↓reduceDIte]
                    exact Fin.ext (by dsimp; omega)
private abbrev unpackLW (n : ℕ) := unpackEquiv (splitIdx n)
private abbrev packLW (n : ℕ) := packEquiv (splitIdx n)
private lemma unpackLW_packLW (n : ℕ) (p : RVec (n + 1) × RVec n) :
    unpackLW n (packLW n p) = p := unpackEquiv_packEquiv (splitIdx n) p
private def psi2 (n : ℕ) (y : RVec (2 * n + 1)) : RVec (2 * n + 1) :=
  fun k ↦ ∑ j : Fin (n + 1), specW n (unpackLW n y).2 j * (unpackLW n y).1 j ^ (k.val + 1)
private lemma psi2_eq_add_sum (n : ℕ) (y : RVec (2 * n + 1)) (k : Fin (2 * n + 1)) :
    psi2 n y k = (unpackLW n y).1 (Fin.last n) ^ (k.val + 1) + ∑ r : Fin n, (unpackLW n y).2 r *
      ((unpackLW n y).1 r.castSucc ^ (k.val + 1) - (unpackLW n y).1 (Fin.last n) ^ (k.val + 1)) :=
  by simp only [psi2, Fin.sum_univ_castSucc, specW, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
    Fin.val_last, lt_self_iff_false, sub_mul, one_mul, Finset.sum_mul, Finset.sum_sub_distrib,
    mul_sub]; ring
private def U2 (n : ℕ) : Set (RVec (2 * n + 1)) :=
  {y | (unpackLW n y).1 ∈ goeOrderedChamber (n + 1) ∧ (unpackLW n y).2 ∈ openSimplex n}
private lemma measurableSet_U2 (n : ℕ) : MeasurableSet (U2 n) :=
  ((measurableSet_goeOrderedChamber (n + 1)).preimage
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).inter
    ((measurableSet_openSimplex n).preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
private lemma differentiable_psi2 (n : ℕ) : Differentiable ℝ (psi2 n) := fun y ↦
  differentiableAt_pi.mpr fun k ↦ by simp_rw [psi2_eq_add_sum, unpackEquiv]; fun_prop
private lemma strictAnti_eq_of_image_eq {N : ℕ} {f g : RVec N} (hf : StrictAnti f)
    (hg : StrictAnti g) (hs : Finset.image f Finset.univ = Finset.image g Finset.univ) : f = g := by
  suffices h : ∀ k : ℕ, ∀ i : Fin N, i.val < k → f i = g i from funext fun i ↦ h N i i.isLt
  intro k; induction k with | zero => intro _ hi; omega | succ k ih =>
    intro i hi
    have hle (u v : RVec N) (hu : StrictAnti u) (hv : StrictAnti v)
        (h : Finset.image u Finset.univ = Finset.image v Finset.univ)
        (hih : ∀ j : Fin N, j.val < k → u j = v j) : u i ≤ v i := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem u (Finset.mem_univ i))
      by_cases hlt : j < i
      · have := hih j (by have : j.val < i.val := hlt; omega); linarith [hu hlt]
      · exact hj ▸ hv.antitone (not_lt.mp hlt)
    exact le_antisymm (hle f g hf hg hs ih) (hle g f hg hf hs.symm fun j hj ↦ (ih j hj).symm)
private lemma injOn_psi2 (n : ℕ) : InjOn (psi2 n) (U2 n) := by
  intro y hy y' hy' heq; set lam := (unpackLW n y).1; set w := (unpackLW n y).2
  set lam' := (unpackLW n y').1; set w' := (unpackLW n y').2
  have hmom (k : ℕ) (hk : k ≤ 2 * n + 1) : ∑ j : Fin (n + 1), specW n w j * lam j ^ k =
      ∑ j : Fin (n + 1), specW n w' j * lam' j ^ k := by
    cases k with | zero => simp [sum_specW] | succ m => exact congrFun heq ⟨m, by omega⟩
  have hpoly (P : Polynomial ℝ) (hP : P.natDegree ≤ 2 * n + 1) :
      ∑ j : Fin (n + 1), specW n w j * P.eval (lam j) =
        ∑ j : Fin (n + 1), specW n w' j * P.eval (lam' j) := by
    simp_rw [eval_eq_sum_range, mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    exact sum_congr rfl fun k hk ↦ by
      simp_rw [mul_left_comm _ (P.coeff k), ← mul_sum, hmom k (by have := mem_range.mp hk; omega)]
  let L (s : Finset (Fin (n + 1))) (f : RVec (n + 1)) : Polynomial ℝ := ∏ j ∈ s, (X - C (f j))
  have hdeg (s : Finset (Fin (n + 1))) (f : RVec (n + 1)) : (L s f).natDegree ≤ s.card :=
    (natDegree_prod_le (s := s) (f := fun j ↦ X - C (f j))).trans (by simp)
  have hne (i : Fin (n + 1)) : (L (Finset.univ.erase i) lam).eval (lam i) ≠ 0 := by
    simpa [L, eval_prod] using Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hy.1.injective.ne (mem_erase.mp hj).1.symm)
  have hdeg_er (i : Fin (n + 1)) : (L (Finset.univ.erase i) lam).natDegree ≤ n := by
    have h1 := hdeg (Finset.univ.erase i) lam
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ, card_fin] at h1
  have hlam : lam = lam' := strictAnti_eq_of_image_eq hy.1 hy'.1
    (Finset.eq_of_subset_of_card_le (fun a ha ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      let P1 := L (Finset.univ.erase i) lam; let P2 := L Finset.univ lam'
      have h0 := hpoly (P1 * P2) (natDegree_mul_le.trans (by
        have h1 := hdeg_er i; have h2 := hdeg Finset.univ lam'
        rw [card_univ, card_fin] at h2; dsimp only [P1, P2]; omega))
      rw [sum_eq_single i (fun j _ hji ↦ by
            simp only [eval_mul, P1, L, eval_prod]
            rw [prod_eq_zero (mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp),
              zero_mul, mul_zero]) (fun h ↦ absurd (Finset.mem_univ i) h),
        sum_eq_zero fun j _ ↦ by
          simp only [eval_mul, P2, L, eval_prod]
          rw [prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero, mul_zero],
        eval_mul] at h0
      have hz := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (specW_pos hy.2 i).ne')).resolve_left (hne i)
      simp only [P2, L, eval_prod, Finset.prod_eq_zero_iff, eval_sub, eval_X, eval_C] at hz
      obtain ⟨j, -, hj⟩ := hz
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (sub_eq_zero.mp hj).symm⟩) (by
      rw [Finset.card_image_of_injective _ hy.1.injective,
        Finset.card_image_of_injective _ hy'.1.injective]))
  have hw : w = w' := by
    ext j; let i : Fin (n + 1) := j.castSucc; let P := L (Finset.univ.erase i) lam
    have h0 := hpoly P (by have := hdeg_er i; dsimp only [P]; omega)
    have hev (u : RVec n) : ∑ m : Fin (n + 1), specW n u m * P.eval (lam m) =
        specW n u i * P.eval (lam i) := sum_eq_single i (fun m _ hmi ↦ by
      simp only [P, L, eval_prod]
      rw [prod_eq_zero (mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩) (by simp), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
    rw [← hlam, hev w, hev w'] at h0; simpa [i, specW, j.isLt] using mul_right_cancel₀ (hne i) h0
  rw [← packEquiv_unpackEquiv (splitIdx n) y, ← packEquiv_unpackEquiv (splitIdx n) y']
  exact congrArg (packLW n) (Prod.ext hlam hw)
private lemma abs_det_fderiv_psi2 (n : ℕ) {y : RVec (2 * n + 1)} (hy : y ∈ U2 n) :
    |(fderiv ℝ (psi2 n) y).toLinearMap.det| =
      (twVdmProd₁ (unpackLW n y).1) ^ 4 * ∏ j : Fin (n + 1), specW n (unpackLW n y).2 j := by
  set lam := (unpackLW n y).1; set w := (unpackLW n y).2
  rw [det_fderiv_eq_det_jacobian (differentiable_psi2 n y)]
  let J := of fun k j : Fin (2 * n + 1) ↦ deriv (fun t : ℝ ↦ psi2 n (update y j t) k) (y j)
  have hJ (k j : Fin (2 * n + 1)) : J k j = if h : j.val < n + 1 then
      ((k.val + 1 : ℕ) : ℝ) * specW n w ⟨j.val, h⟩ * lam ⟨j.val, h⟩ ^ k.val
      else lam ⟨j.val - (n + 1), by omega⟩ ^ (k.val + 1) - lam (Fin.last n) ^ (k.val + 1) := by
    simp only [J, of_apply]; by_cases hj : j.val < n + 1
    · simp only [hj, ↓reduceDIte]; let i0 : Fin (n + 1) := ⟨j.val, hj⟩
      have hje : j = splitIdx n (Sum.inl i0) := Fin.ext rfl
      rw [show (fun t : ℝ ↦ psi2 n (update y j t) k) = fun t ↦ specW n w i0 * t ^ (k.val + 1) +
            ∑ m ∈ Finset.univ.erase i0, specW n w m * lam m ^ (k.val + 1) from funext fun t ↦ by
          have hup : unpackLW n (update y j t) = (update lam i0 t, w) := by
            ext m <;> simp only [unpackEquiv, hje, lam, w, update_apply,
              (splitIdx n).injective.eq_iff, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
          simp only [psi2, hup, ← add_sum_erase Finset.univ _ (Finset.mem_univ i0), update_self]
          exact congrArg _ (sum_congr rfl fun m hm ↦ by rw [update_of_ne (mem_erase.mp hm).1]),
        (((hasDerivAt_pow (k.val + 1) (y j)).const_mul _).add_const _).deriv,
        show y j = lam i0 from by simp [lam, unpackEquiv, hje], Nat.add_sub_cancel]
      dsimp [i0]; ring
    · simp only [hj, ↓reduceDIte]; let r0 : Fin n := ⟨j.val - (n + 1), by omega⟩
      have hje : j = splitIdx n (Sum.inr r0) := Fin.ext (by dsimp [splitIdx, r0]; omega)
      rw [show (fun t : ℝ ↦ psi2 n (update y j t) k) =
          fun t ↦ t * (lam r0.castSucc ^ (k.val + 1) - lam (Fin.last n) ^ (k.val + 1)) +
            (lam (Fin.last n) ^ (k.val + 1) + ∑ r ∈ Finset.univ.erase r0,
              w r * (lam r.castSucc ^ (k.val + 1) - lam (Fin.last n) ^ (k.val + 1))) from
          funext fun t ↦ by
            have hup : unpackLW n (update y j t) = (lam, update w r0 t) := by
              ext m <;> simp only [unpackEquiv, hje, lam, w, update_apply,
                (splitIdx n).injective.eq_iff, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
            rw [psi2_eq_add_sum, hup, ← add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
            dsimp only; rw [update_self, sum_congr rfl fun r hr ↦ by
              rw [update_of_ne (mem_erase.mp hr).1]]; ring,
        (((hasDerivAt_id' (y j)).mul_const _).add_const _).deriv, one_mul,
        show r0.castSucc = ⟨j.val - (n + 1), by omega⟩ from Fin.ext rfl]
  let N := n + 1; let jlast : Fin (N + N) := ⟨2 * n + 1, by dsimp [N]; omega⟩
  let C : Mat (N + N) := of fun k j ↦ if h : j.val < N then
    (k.val : ℝ) * lam ⟨j.val, h⟩ ^ (k.val - 1) else lam ⟨j.val - N, by omega⟩ ^ k.val
  let D : Mat (N + N) := diagonal fun j ↦ if h : j.val < N then specW n w ⟨j.val, h⟩ else 1
  let S : Mat (N + N) := of fun i j ↦
    (if i = j then (1 : ℝ) else 0) + (if i = jlast ∧ N ≤ j.val ∧ j.val < 2 * n + 1 then -1 else 0)
  have hS : S.det = 1 := by
    rw [det_of_isLowerTriangular _ (fun i j hij ↦ by
      have : i.val < j.val := hij; simp [S, show i ≠ j from fun h ↦ by subst h; omega,
        show i ≠ jlast from fun h ↦ by subst h; dsimp [jlast, N] at *; omega])]
    exact prod_eq_one fun i _ ↦ by simp only [S, of_apply, ↓reduceIte]
                                   rw [ite_eq_right fun ⟨h1, _, h3⟩ ↦ by
                                     subst h1; dsimp [jlast] at h3; omega, add_zero]
  have hD : D.det = ∏ j : Fin N, specW n w j := by
    rw [det_diagonal, Fin.prod_univ_add]
    exact (congrArg₂ (· * ·) (prod_congr rfl fun j _ ↦ by simp [j.isLt])
      (prod_eq_one fun _ _ ↦ by simp)).trans (mul_one _)
  let B : Mat (N + N) := C * D * S
  have hB (k j : Fin (N + N)) : B k j = if h : j.val < N then
      (k.val : ℝ) * specW n w ⟨j.val, h⟩ * lam ⟨j.val, h⟩ ^ (k.val - 1)
      else if j.val < 2 * n + 1 then lam ⟨j.val - N, by omega⟩ ^ k.val - lam (Fin.last n) ^ k.val
      else lam (Fin.last n) ^ k.val := by
    have hCD (a b : Fin (N + N)) : (C * D) a b = if h : b.val < N then
        (a.val : ℝ) * specW n w ⟨b.val, h⟩ * lam ⟨b.val, h⟩ ^ (a.val - 1)
        else lam ⟨b.val - N, by omega⟩ ^ a.val := by
      simp only [mul_diagonal, C, D, of_apply]; split_ifs <;> ring
    rw [show B k j = (C * D) k j +
        (if N ≤ j.val ∧ j.val < 2 * n + 1 then -((C * D) k jlast) else 0) by
      simp only [B, Matrix.mul_apply, S, of_apply, mul_add, sum_add_distrib]; congr 1
      · simp [mul_ite]
      · by_cases h : N ≤ j.val ∧ j.val < 2 * n + 1
        · simp [h, mul_ite]
        · rw [ite_eq_right h]; exact sum_eq_zero fun _ _ ↦ by
            rw [ite_eq_right fun ⟨_, h1, h2⟩ ↦ h ⟨h1, h2⟩, mul_zero], hCD, hCD]
    by_cases hj : j.val < N
    · simp [hj, show ¬ N ≤ j.val by omega]
    · by_cases hj2 : j.val < 2 * n + 1
      · simp [hj, hj2, show ¬ jlast.val < N by dsimp [jlast, N]; omega,
          show (⟨jlast.val - N, by dsimp [jlast, N]; omega⟩ : Fin (n + 1)) = Fin.last n from
            Fin.ext (by dsimp [jlast, N]; omega), show N ≤ j.val by omega, sub_eq_add_neg]
      · simp [hj, hj2, show (⟨j.val - N, by omega⟩ : Fin (n + 1)) = Fin.last n from
          Fin.ext (by dsimp [N]; omega)]
  have hBJ : |B.det| = |J.det| := by
    let e : Fin (2 * n + 1 + 1) ≃ Fin (N + N) := (Fin.castOrderIso (by dsimp [N]; omega)).toEquiv
    let B' : Mat (2 * n + 1 + 1) := B.submatrix e e
    rw [← det_submatrix_equiv_self e B, show B.submatrix e e = B' from rfl,
      det_succ_row_zero, sum_eq_single (Fin.last (2 * n + 1))]
    · rw [show B' 0 (Fin.last (2 * n + 1)) = 1 by
          simp only [B', submatrix_apply, e, Fin.castOrderIso, hB]; simp [N]; omega,
        show B'.submatrix Fin.succ (Fin.last (2 * n + 1)).succAbove = J by
          ext k j; simp only [submatrix_apply, B', e, Fin.castOrderIso, hB, hJ, Fin.succAbove_last]
          by_cases hj : j.val < n + 1 <;> simp [N, hj, j.isLt],
        mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    · intro j _ hjne
      rw [show B' 0 j = 0 by
            simp only [B', submatrix_apply, e, Fin.castOrderIso, hB]
            have hjlt : j.val < 2 * n + 1 := by
              have := j.isLt; have : j.val ≠ 2 * n + 1 := fun h ↦ hjne (Fin.ext h); omega
            by_cases hjN : j.val < N <;> simp [hjN, hjlt], mul_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [← hBJ]; simp only [B, det_mul, hS, mul_one, abs_mul, hD]
  rw [abs_det_confluentVandermonde lam, abs_of_pos (prod_pos fun j _ ↦ specW_pos hy.2 j)]
/-! ### Spectral map, Lanczos surjectivity, and change-of-variables assembly -/
private lemma symmTridiag_eigenvec_first_ne_zero {n : ℕ} {a : RVec (n + 1)} {b : RVec n}
    (hb : ∀ j, 0 < b j) {μ : ℝ} {v : RVec (n + 1)} (hv : symmTridiag a b *ᵥ v = μ • v)
    (h0 : v 0 = 0) : v = 0 := by
  ext i; suffices ∀ m (hm : m < n + 1), v ⟨m, hm⟩ = 0 from this i.val i.isLt
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm; cases m with | zero => exact h0 | succ k =>
      have hrow := congrFun hv ⟨k, by omega⟩
      rw [mulVec, dotProduct, sum_eq_single (⟨k + 1, hm⟩ : Fin (n + 1))] at hrow
      · rw [symmTridiag_apply_succ_right a b (by simp)] at hrow
        simp only [Pi.smul_apply, smul_eq_mul, ih k (by omega) (by omega), mul_zero] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hb ⟨k, by omega⟩).ne'
      · intro l _ hne; by_cases hlt : l.val < k + 1
        · rw [ih l.val hlt l.isLt, mul_zero]
        · have : l.val ≠ k + 1 := fun h ↦ hne (Fin.ext h)
          rw [symmTridiag_apply_of_ne a b
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h ↦ hne (Fin.ext (by dsimp at h; omega))) (by dsimp; omega), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
private lemma measurable_ev0_symmTridiag (N : ℕ) :
    Measurable fun p : RVec N × RVec (N - 1) ↦ (isHermitian_symmTridiag p.1 p.2).eigenvalues₀ := by
  have hc : Continuous (fun p : RVec N × RVec (N - 1) ↦ symmTridiag p.1 p.2) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases h0 : i = j
    · subst h0; simp_rw [symmTridiag_apply_self]; fun_prop
    · by_cases h1 : i.val + 1 = j.val
      · simp_rw [symmTridiag_apply_succ_right _ _ h1]; fun_prop
      · by_cases h2 : j.val + 1 = i.val
        · simp_rw [symmTridiag_apply_succ_left _ _ h2]; fun_prop
        · simp_rw [symmTridiag_apply_of_ne _ _ h0 h1 h2]; exact continuous_const
  exact ((continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℝ)).comp
    (hc.subtype_mk fun p ↦ isHermitian_symmTridiag p.1 p.2)).measurable
private def tridiagEig (n : ℕ) (x : RVec (2 * n + 1)) : RVec (n + 1) :=
  fun i ↦ (isHermitian_symmTridiag (unpackAB n x).1 (unpackAB n x).2).eigenvalues₀
    (i.cast (card_fin (n + 1)).symm)
private lemma measurable_tridiagEig (n : ℕ) : Measurable (tridiagEig n) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply (i.cast (card_fin (n + 1)).symm)).comp
    ((measurable_ev0_symmTridiag (n + 1)).comp (Measurable.prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))
private lemma spectMap_spec (n : ℕ) {x : RVec (2 * n + 1)} (hx : x ∈ U1 n) :
    ∃ y ∈ U2 n, (unpackLW n y).1 = tridiagEig n x ∧ psi2 n y = psi1 n x ∧
      ∑ i : Fin (n + 1), (unpackAB n x).1 i ^ 2 + 2 * ∑ j : Fin n, (unpackAB n x).2 j ^ 2 =
        ∑ i : Fin (n + 1), (unpackLW n y).1 i ^ 2 ∧
      ∏ j : Fin n, (unpackAB n x).2 j ^ (n - j.val) =
        (∏ i : Fin (n + 1), sqrt (specW n (unpackLW n y).2 i)) *
          twVdmProd₁ (unpackLW n y).1 := by
  set a := (unpackAB n x).1; set b := (unpackAB n x).2
  set T := symmTridiag a b; have hT := isHermitian_symmTridiag a b
  let U : Mat (n + 1) := hT.eigenvectorUnitary
  have hstar : star U = Uᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, hstar] using Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, hstar] using Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hT_pow (m : ℕ) : T ^ m = U * diagonal (fun j ↦ hT.eigenvalues j ^ m) * Uᵀ := by
    rw [show T = U * diagonal hT.eigenvalues * Uᵀ by
      simpa [U, hstar, Unitary.conjStarAlgAut_apply] using hT.spectral_theorem]
    exact conj_diagonal_pow hT.eigenvalues hUUT hUTU m
  let σ : Equiv.Perm (Fin (n + 1)) :=
    (Fin.castOrderIso (card_fin (n + 1)).symm).toEquiv.trans (Fintype.equivOfCardEq (card_fin _))
  have hev (i : Fin (n + 1)) : hT.eigenvalues (σ i) = tridiagEig n x i := by
    simp [IsHermitian.eigenvalues, σ, tridiagEig]
  let q : RVec (n + 1) := fun i ↦ U 0 (σ i); let w : RVec n := fun j ↦ q j.castSucc ^ 2
  let y : RVec (2 * n + 1) := packLW n (tridiagEig n x, w)
  have hq_sum : ∑ i : Fin (n + 1), q i ^ 2 = 1 := by
    have h00 := congrFun (congrFun hUUT 0) 0
    simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h00
    change ∑ i : Fin (n + 1), U 0 (σ i) ^ 2 = 1
    rw [Equiv.sum_comp σ (fun j ↦ U 0 j ^ 2)]; simpa [sq] using h00
  have hq_ne (i : Fin (n + 1)) : q i ≠ 0 := fun h0 ↦ by
    have hvec := symmTridiag_eigenvec_first_ne_zero hx (hT.mulVec_eigenvectorBasis (σ i))
      (by simpa [q, U] using h0)
    have hnorm := hT.eigenvectorBasis.orthonormal.1 (σ i)
    rw [show hT.eigenvectorBasis (σ i) = 0 from by ext r; exact congrFun hvec r, norm_zero] at hnorm
    norm_num at hnorm
  have hw_mem : w ∈ openSimplex n := ⟨fun j ↦ sq_pos_of_ne_zero (hq_ne j.castSucc), by
    have := sq_pos_of_ne_zero (hq_ne (Fin.last n)); rw [Fin.sum_univ_castSucc] at hq_sum; linarith⟩
  have hspecW (i : Fin (n + 1)) : specW n w i = q i ^ 2 := by
    by_cases hi : i.val < n
    · simp [specW, hi, w, show (⟨i.val, hi⟩ : Fin n).castSucc = i from Fin.ext rfl]
    · have hi_eq : i = Fin.last n := Fin.ext (by dsimp [Fin.last]; have := i.isLt; omega)
      subst hi_eq; simp only [specW, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      rw [Fin.sum_univ_castSucc] at hq_sum; linarith
  have hanti : StrictAnti (tridiagEig n x) := fun i j hij ↦ by
    refine lt_of_le_of_ne
      (hT.eigenvalues₀_antitone (Fin.le_def.mpr (by simpa using Fin.le_def.mp hij.le))) fun heq ↦ ?_
    let e1 := hT.eigenvectorBasis (σ i); let e2 := hT.eigenvectorBasis (σ j)
    have hinner := congrArg (fun z ↦ ⟪e1, z⟫) (show q j • e1 - q i • e2 = 0 by
      ext r; exact congrFun (symmTridiag_eigenvec_first_ne_zero hx
        (v := q j • ⇑e1 - q i • ⇑e2) (μ := tridiagEig n x j)
        (by rw [mulVec_sub, mulVec_smul, mulVec_smul,
              show T *ᵥ ⇑e1 = hT.eigenvalues (σ i) • ⇑e1 from hT.mulVec_eigenvectorBasis (σ i),
              show T *ᵥ ⇑e2 = hT.eigenvalues (σ j) • ⇑e2 from hT.mulVec_eigenvectorBasis (σ j),
              hev, hev, heq, smul_sub, smul_comm (q j), smul_comm (q i)])
        (by change q j * e1 0 - q i * e2 0 = 0
            rw [← hT.eigenvectorUnitary_apply, ← hT.eigenvectorUnitary_apply]; ring)) r)
    simp only [e1, e2, inner_zero_right, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp hT.eigenvectorBasis.orthonormal, ↓reduceIte, σ.injective.ne hij.ne,
      mul_one, mul_zero, sub_zero] at hinner; exact hq_ne j hinner
  have hunp : unpackLW n y = (tridiagEig n x, w) := unpackLW_packLW n _
  refine ⟨y, ⟨by rw [hunp, goeOrderedChamber_def]; exact hanti, by simpa [hunp] using hw_mem⟩,
    congrArg Prod.fst hunp, ?_, ?_, ?_⟩
  · ext k; rw [psi1_eq_pow_apply, show symmTridiag (unpackAB n x).1 (unpackAB n x).2 = T from rfl,
      hT_pow (k.val + 1), Matrix.mul_apply]; simp only [psi2, hunp, mul_diagonal, transpose_apply]
    rw [← Equiv.sum_comp σ (fun j ↦ U 0 j * hT.eigenvalues j ^ (k.val + 1) * U 0 j)]
    exact sum_congr rfl fun _ _ ↦ by simp only [hspecW, q, hev]; ring
  · have htr1 : trace (T * T) = ∑ i : Fin (n + 1), (unpackLW n y).1 i ^ 2 := by
      rw [← pow_two, hT_pow 2, trace_mul_cycle, hUTU, Matrix.one_mul, trace_diagonal,
        ← Equiv.sum_comp σ (fun j ↦ hT.eigenvalues j ^ 2)]; simp only [hunp, hev]
    have htr2 : trace (T * T) = ∑ i : Fin (n + 1), a i ^ 2 + 2 * ∑ j : Fin n, b j ^ 2 := by
      simp only [trace, Matrix.diag_apply, Matrix.mul_apply]
      simp_rw [show ∀ i l : Fin (n + 1), T i l * T l i = (if i = l then a i ^ 2 else 0) +
          (if h : i.val + 1 = l.val then b ⟨i.val, by omega⟩ ^ 2 else 0) +
          (if h : l.val + 1 = i.val then b ⟨l.val, by omega⟩ ^ 2 else 0) from fun i l ↦ by
        rw [show T l i = T i l from congrFun (congrFun (symmTridiag_transpose a b) i) l, ← sq]
        dsimp only [T]; by_cases h0 : i = l
        · subst h0; simp [symmTridiag_apply_self]
        · by_cases h1 : i.val + 1 = l.val
          · rw [symmTridiag_apply_succ_right a b h1]
            simp [h0, h1, show l.val + 1 ≠ i.val by omega]
          · by_cases h2 : l.val + 1 = i.val
            · rw [symmTridiag_apply_succ_left a b h2]; simp [h0, h1, h2]
            · rw [symmTridiag_apply_of_ne a b h0 h1 h2]; simp [h0, h1, h2], sum_add_distrib]
      have hu : ∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
          (if h : i.val + 1 = l.val then b ⟨i.val, by omega⟩ ^ 2 else 0) = ∑ j, b j ^ 2 := by
        rw [Fin.sum_univ_castSucc, show ∑ l : Fin (n + 1),
            (if h : (Fin.last n).val + 1 = l.val then b ⟨(Fin.last n).val, by omega⟩ ^ 2 else 0) =
            0 from sum_eq_zero fun l _ ↦
              dite_eq_right (by have := l.isLt; simp only [Fin.val_last]; omega), add_zero]
        exact sum_congr rfl fun j _ ↦ by
          rw [sum_eq_single j.succ (fun _ _ hne ↦ dite_eq_right fun h ↦
            hne (Fin.ext (by simpa using h.symm))) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      rw [show (∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
          if h : l.val + 1 = i.val then b ⟨l.val, by omega⟩ ^ 2 else 0) =
          ∑ j : Fin n, b j ^ 2 by rw [Finset.sum_comm]; exact hu]
      simp only [sum_ite_eq, Finset.mem_univ, ↓reduceIte, hu]; ring
    exact htr2.symm.trans htr1
  · let K : Mat (n + 1) := of fun i k ↦ krylovVec a b k.val i
    have hK_det : |K.det| = ∏ j : Fin n, b j ^ (n - j.val) := by
      rw [det_of_isUpperTriangular (M := K) (fun i k hik ↦ krylovVec_eq_zero_of_lt a b k.val i hik),
        prod_congr rfl fun k _ ↦ by simpa [K] using krylovVec_diag a b k.val k.isLt]
      simp_rw [prod_filter]; rw [prod_comm,
        show ∏ j : Fin n, ∏ k : Fin (n + 1), (if j.val < k.val then b j else 1) =
          ∏ j : Fin n, b j ^ (n - j.val) from prod_congr rfl fun j _ ↦ by
            rw [← prod_filter, prod_const, card_filter_gt_fin]; simp,
        abs_of_pos (prod_pos fun j _ ↦ pow_pos (hx j) _)]
    have hK_eq : K = U * diagonal (fun j ↦ U 0 j) * vandermonde hT.eigenvalues := by
      ext i k; rw [show K i k = (T ^ k.val) i 0 by simp [K, krylovVec, T], hT_pow k.val,
        Matrix.mul_apply, Matrix.mul_apply]
      simp only [mul_diagonal, transpose_apply, vandermonde_apply]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hUdet : |U.det| = 1 := by
      have h1 : U.det ^ 2 = 1 := by
        have := congrArg Matrix.det hUTU; rwa [det_mul, det_transpose, det_one, ← sq] at this
      nlinarith [sq_abs U.det, abs_nonneg U.det]
    rw [← hK_det, hK_eq, det_mul, det_mul, det_diagonal, abs_mul, abs_mul, hUdet, one_mul,
      abs_prod, ← Equiv.prod_comp σ (fun j ↦ |U 0 j|),
      ← vandermondeProd_eq_abs_det_vandermonde, ← twVdmProd_comp_perm₁ _ σ]
    exact congrArg₂ (· * ·) (prod_congr rfl fun _ _ ↦ by
      simp only [hunp, hspecW, q, Real.sqrt_sq_eq_abs])
      (by simp only [hunp]; congr 1; ext i; exact hev i)
private lemma psi2_image_subset_psi1 (n : ℕ) {y : RVec (2 * n + 1)} (hy : y ∈ U2 n) :
    ∃ x ∈ U1 n, psi1 n x = psi2 n y := by
  set lam := (unpackLW n y).1; set w := (unpackLW n y).2
  let q : RVec (n + 1) := fun j ↦ sqrt (specW n w j)
  let v : Fin (n + 1) → Euc (n + 1) := fun k ↦ WithLp.toLp 2 (fun j ↦ q j * lam j ^ k.val)
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmul : vandermonde lam *ᵥ c = 0 := by
      ext j; refine (mul_eq_zero.mp ?_).resolve_left (Real.sqrt_pos.mpr (specW_pos hy.2 j)).ne'
      have hj := congrFun (congrArg WithLp.ofLp hc) j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hj
      rw [mulVec, dotProduct, mul_sum, ← hj]
      exact sum_congr rfl fun _ _ ↦ by simp only [vandermonde_apply]; ring
    have hdet : IsUnit (vandermonde lam).det := isUnit_iff_ne_zero.mpr (abs_pos.mp (by
      rw [← vandermondeProd_eq_abs_det_vandermonde]; exact twVdmProd_pos_strictAnti₁ hy.1))
    have hinv := congrArg (fun z ↦ (vandermonde lam)⁻¹ *ᵥ z) hmul
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at hinv
    exact fun i ↦ congrFun hinv i
  let u : Fin (n + 1) → Euc (n + 1) := gramSchmidtNormed ℝ v
  have hu : Orthonormal ℝ u := gramSchmidtNormed_orthonormal hv
  let L : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun j ↦ lam j * z j)
      map_add' := fun z1 z2 ↦ by ext j; exact mul_add (lam j) (z1 j) (z2 j)
      map_smul' := fun c z ↦ by ext j; change lam j * (c * z j) = c * (lam j * z j); ring }
  have hL_v (r : Fin (n + 1)) (hr : r.val + 1 < n + 1) : L (v r) = v ⟨r.val + 1, hr⟩ := by
    ext j; simp [L, v, pow_succ]; ring
  have hspan_L (k m : Fin (n + 1)) (hkm : k.val + 1 ≤ m.val) {z : Euc (n + 1)}
      (hz : z ∈ Submodule.span ℝ (v '' Iic k)) : L z ∈ Submodule.span ℝ (v '' Iic m) := by
    have h2 := Submodule.mem_map_of_mem (f := L) hz; rw [Submodule.map_span, ← image_comp] at h2
    refine Submodule.span_mono ?_ h2; rintro _ ⟨r, hr, rfl⟩
    have hr' : r.val + 1 < n + 1 := by have : r.val ≤ k.val := hr; have := m.isLt; omega
    exact ⟨⟨r.val + 1, hr'⟩, Fin.le_def.mpr (by have : r.val ≤ k.val := hr; dsimp; omega),
      (hL_v r hr').symm⟩
  have horth {i m : Fin (n + 1)} (him : m.val < i.val) {z : Euc (n + 1)}
      (hz : z ∈ Submodule.span ℝ (v '' Iic m)) : ⟪u i, z⟫ = 0 := by
    rw [← span_gramSchmidt_Iic ℝ v m, ← span_gramSchmidtNormed (𝕜 := ℝ) v] at hz
    refine Submodule.span_induction (p := fun w _ ↦ ⟪u i, w⟫ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hz
    rintro _ ⟨r, hr, rfl⟩
    exact hu.2 (show i ≠ r from fun h ↦ by subst h; have : i.val ≤ m.val := hr; omega)
  let Q : Mat (n + 1) := of fun j k ↦ u k j
  have hQTQ : Qᵀ * Q = 1 := by
    ext i k; rw [show (Qᵀ * Q) i k = ⟪u i, u k⟫ by
        rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact sum_congr rfl fun _ _ ↦ by simp [Q, mul_comm],
      orthonormal_iff_ite.mp hu i k, Matrix.one_apply]
  have hQ0 (j : Fin (n + 1)) : Q j 0 = q j := by
    have hnorm0 : ‖v 0‖ = 1 := by
      have hsq : ‖v 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; refine (sum_congr rfl fun j _ ↦ ?_).trans (sum_specW w)
        rw [Real.norm_eq_abs, sq_abs]; change (sqrt (specW n w j) * lam j ^ 0) ^ 2 = specW n w j
        rw [pow_zero, mul_one, Real.sq_sqrt (specW_pos hy.2 j).le]
      nlinarith [norm_nonneg (v 0)]
    have hu0 : u 0 = v 0 := by
      change (‖gramSchmidt ℝ v (⊥ : Fin (n + 1))‖ : ℝ)⁻¹ • gramSchmidt ℝ v (⊥ : Fin (n + 1)) = v 0
      rw [gramSchmidt_bot]; change (‖v 0‖ : ℝ)⁻¹ • v 0 = v 0; rw [hnorm0, inv_one, one_smul]
    simp [Q, hu0, v]
  let T : Mat (n + 1) := Qᵀ * diagonal lam * Q
  have hT_inner (i k : Fin (n + 1)) : T i k = ⟪u i, L (u k)⟫ := by
    rw [show T i k = ∑ j : Fin (n + 1), (Qᵀ * diagonal lam) i j * Q j k from Matrix.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; exact sum_congr rfl fun _ _ ↦ by
      simp only [mul_diagonal, transpose_apply, Q, of_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.star_apply, star_trivial, WithLp.ofLp_toLp]; ring
  have hT_symm : Tᵀ = T := by simp [T, transpose_mul, Matrix.mul_assoc]
  have hT_zero {i k : Fin (n + 1)} (hik : k.val + 1 < i.val) : T i k = 0 := by
    rw [hT_inner]; refine horth (m := ⟨k.val + 1, by have := i.isLt; omega⟩) hik
      (hspan_L k _ le_rfl ?_)
    rw [← span_gramSchmidt_Iic ℝ v k, ← span_gramSchmidtNormed (𝕜 := ℝ) v]
    exact Submodule.subset_span ⟨k, mem_Iic.mpr le_rfl, rfl⟩
  let a : RVec (n + 1) := fun i ↦ T i i; let b : RVec n := fun j ↦ T j.succ j.castSucc
  have hT_eq : T = symmTridiag a b := by
    ext i k; by_cases h0 : i = k
    · subst h0; simp [a, symmTridiag_apply_self]
    · by_cases h1 : i.val + 1 = k.val
      · rw [symmTridiag_apply_succ_right a b h1,
          show T i k = T k i from congrFun (congrFun hT_symm k) i]
        dsimp only [b]; congr 1; exact Fin.ext (by simp; omega)
      · by_cases h2 : k.val + 1 = i.val
        · rw [symmTridiag_apply_succ_left a b h2]
          dsimp [b]; congr 1; exact Fin.ext (by simp; omega)
        · rw [symmTridiag_apply_of_ne a b h0 h1 h2]; by_cases hlt : k.val + 1 < i.val
          · exact hT_zero hlt
          · rw [show T i k = T k i from congrFun (congrFun hT_symm k) i]
            exact hT_zero (by have : i.val ≠ k.val := fun h ↦ h0 (Fin.ext h); omega)
  have hb_pos (j : Fin n) : 0 < b j := by
    have hlhs : ⟪u j.succ, v j.succ⟫ = ‖gramSchmidt ℝ v j.succ‖ := by
      rw [gramSchmidt_def'' ℝ v j.succ, inner_add_right,
        show ⟪u j.succ, ∑ i ∈ Finset.Iio j.succ, _⟫ = 0 from by
          rw [inner_sum]; exact sum_eq_zero fun i hi ↦ by
            rw [inner_smul_right, show ⟪u j.succ, gramSchmidt ℝ v i⟫ = 0 from by
              simp only [u, gramSchmidtNormed, inner_smul_left]
              rw [gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hi).ne', mul_zero], mul_zero],
        add_zero]; simp only [u, gramSchmidtNormed, inner_smul_left, real_inner_self_eq_norm_sq,
        starRingEnd_apply, star_trivial, RCLike.ofReal_real_eq_id, id_eq]
      field_simp [norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j.succ hv)]
    have hrhs : ⟪u j.succ, v j.succ⟫ = ‖gramSchmidt ℝ v j.castSucc‖ * b j := by
      rw [show v j.succ = L (v j.castSucc) from (hL_v j.castSucc (by simp)).symm,
        gramSchmidt_def'' ℝ v j.castSucc, map_add, map_sum,
        inner_add_right, show ⟪u j.succ, ∑ i ∈ Finset.Iio j.castSucc, _⟫ = 0 from by
          rw [inner_sum]; refine sum_eq_zero fun i hi ↦ ?_
          rw [map_smul, inner_smul_right, horth (m := j.castSucc) (by simp)
            (hspan_L i j.castSucc (by have : i.val < j.val := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
                                      simp only [Fin.val_castSucc]; omega)
              (by rw [← span_gramSchmidt_Iic]
                  exact Submodule.subset_span ⟨i, mem_Iic.mpr le_rfl, rfl⟩)), mul_zero], add_zero]
      conv_lhs => rw [show gramSchmidt ℝ v j.castSucc = ‖gramSchmidt ℝ v j.castSucc‖ • u j.castSucc
        by simp [u, gramSchmidtNormed, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j.castSucc hv))],
        map_smul, inner_smul_right, ← hT_inner]
    nlinarith [norm_pos_iff.mpr (gramSchmidt_ne_zero j.succ hv),
      norm_pos_iff.mpr (gramSchmidt_ne_zero j.castSucc hv)]
  refine ⟨packAB n (a, b), by simpa [U1, unpackAB_packAB] using hb_pos, ?_⟩
  have hT_pow (m : ℕ) : T ^ m = Qᵀ * diagonal (fun j ↦ lam j ^ m) * Q := by
    simpa [T] using conj_diagonal_pow (U := Qᵀ) lam (by simpa using hQTQ)
      (by simpa using mul_eq_one_comm.mp hQTQ) m
  ext k; rw [psi1_eq_pow_apply, unpackAB_packAB, ← hT_eq, hT_pow (k.val + 1), Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, psi2, hQ0]
  exact sum_congr rfl fun j _ ↦ by rw [← Real.sq_sqrt (specW_pos hy.2 j).le]; ring
private def f1Real (n : ℕ) (x : RVec (2 * n + 1)) : ℝ :=
  (∏ i : Fin (n + 1), gaussianPDFReal 0 1 ((unpackAB n x).1 i)) *
    ∏ j : Fin n, chiPDFReal ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹) ((unpackAB n x).2 j)
private def f2Const (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
    ∏ k ∈ Finset.range n, Gamma (((k + 1 : ℕ) : ℝ) / 2)
private def f2Real (n : ℕ) (y : RVec (2 * n + 1)) : ℝ :=
  ((f2Const n)⁻¹ * twVdmProd₁ (unpackLW n y).1 *
    exp (-(∑ i : Fin (n + 1), (unpackLW n y).1 i ^ 2) / 2)) *
    ∏ i : Fin (n + 1), (sqrt (specW n (unpackLW n y).2 i))⁻¹
private lemma law_tridiagEig_eq_withDensity (n : ℕ) :
    (goeDumitriuMeasure (n + 1)).map (fun p ↦ tridiagEig n (packAB n p)) =
      (volume : Measure (RVec (n + 1))).withDensity (goeOrderedPDF (n + 1)) := by
  let f1 (x : RVec (2 * n + 1)) : ℝ≥0∞ := ofReal (f1Real n x)
  let f2 (y : RVec (2 * n + 1)) : ℝ≥0∞ := ofReal (f2Real n y)
  have hf1_nn (x : RVec (2 * n + 1)) : 0 ≤ f1Real n x := mul_nonneg
    (prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
    (prod_nonneg fun _ _ ↦ chiPDFReal_nonneg _ _ _)
  have hC_pos : 0 < f2Const n := mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.rpow_pos_of_pos Real.pi_pos _)) (prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (by positivity))
  have hf1_meas : Measurable f1 := ENNReal.measurable_ofReal.comp
    ((Finset.measurable_prod _ fun _ _ ↦ (measurable_gaussianPDFReal 0 1).comp
      (measurable_pi_apply _)).mul (Finset.measurable_prod _ fun _ _ ↦
        (measurable_chiPDFReal _ _).comp (measurable_pi_apply _)))
  have hmp_ab := measurePreserving_packEquiv (interleaveIdx n)
  have hde_eq : (goeDumitriuMeasure (n + 1)).map (packAB n) =
      (volume : Measure (RVec (2 * n + 1))).withDensity f1 := by
    rw [show goeDumitriuMeasure (n + 1) =
        ((volume : Measure (RVec (n + 1))).prod (volume : Measure (RVec n))).withDensity
          (fun p ↦ f1 (packAB n p)) by
      rw [goeDumitriuMeasure_def]
      change (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).prod
          (Measure.pi fun j : Fin n ↦ chiMeasure ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹)) = _
      rw [show Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
          (volume : Measure (RVec (n + 1))).withDensity (fun a ↦ ∏ i, gaussianPDF 0 1 (a i)) by
            rw [show (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) = fun _ ↦
              volume.withDensity (gaussianPDF 0 1) from funext fun _ ↦ gaussianReal_of_var_ne_zero 0
                one_ne_zero]
            exact @pi_withDensity_fin (n + 1) _ (fun _ ↦ measurable_gaussianPDF 0 1)
              (fun _ ↦ by rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]; infer_instance),
        show Measure.pi (fun j : Fin n ↦ chiMeasure ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹)) =
          (volume : Measure (RVec n)).withDensity
            (fun b ↦ ∏ j, chiPDF ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹) (b j)) by
            rw [show (fun j : Fin n ↦ chiMeasure ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹)) = fun j ↦
              volume.withDensity (chiPDF ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹)) from funext fun j ↦
                chiMeasure_eq_withDensity (Nat.cast_pos.mpr (by omega))]
            exact @pi_withDensity_fin n _ (fun _ ↦ measurable_chiPDF _ _) (fun j ↦ by
              rw [← chiMeasure_eq_withDensity (Nat.cast_pos.mpr (by omega))]
              have hpr := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (n - j.val))
                (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
              exact @IsFiniteMeasure.toSigmaFinite _ _ _
                ⟨by rw [hpr.measure_univ]; exact ENNReal.one_lt_top⟩),
        MeasureTheory.prod_withDensity
          (f := fun a : RVec (n + 1) ↦ ∏ i, gaussianPDF 0 1 (a i))
          (g := fun b : RVec n ↦ ∏ j, chiPDF ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹) (b j))
          (Finset.measurable_prod _ fun _ _ ↦ (measurable_gaussianPDF 0 1).comp
            (measurable_pi_apply _))
          (Finset.measurable_prod _ fun _ _ ↦ (measurable_chiPDF _ _).comp (measurable_pi_apply _))]
      congr 1; funext p; simp only [f1, f1Real, unpackAB_packAB, gaussianPDF_def, chiPDF_eq_ofReal]
      rw [ENNReal.ofReal_mul (prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ chiPDFReal_nonneg _ _ _)]]
    exact map_withDensity_of_mp hmp_ab hf1_meas
  have hratio {x y : RVec (2 * n + 1)} (hx : x ∈ U1 n) (hy : y ∈ U2 n)
      (htr : ∑ i : Fin (n + 1), (unpackAB n x).1 i ^ 2 + 2 * ∑ j : Fin n, (unpackAB n x).2 j ^ 2 =
        ∑ i : Fin (n + 1), (unpackLW n y).1 i ^ 2)
      (hkr : ∏ j : Fin n, (unpackAB n x).2 j ^ (n - j.val) =
        (∏ i : Fin (n + 1), sqrt (specW n (unpackLW n y).2 i)) *
          twVdmProd₁ (unpackLW n y).1) :
      f1Real n x * |(fderiv ℝ (psi2 n) y).toLinearMap.det| =
        f2Real n y * |(fderiv ℝ (psi1 n) x).toLinearMap.det| := by
    set a := (unpackAB n x).1; set b := (unpackAB n x).2
    set lam := (unpackLW n y).1; set w := (unpackLW n y).2
    set P := (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2)
    set G := ∏ k ∈ Finset.range n, Gamma (((k + 1 : ℕ) : ℝ) / 2)
    rw [abs_det_fderiv_psi1 n hx, abs_det_fderiv_psi2 n hy]
    have hga : ∏ i : Fin (n + 1), gaussianPDFReal 0 1 (a i) =
        P⁻¹ * exp (-(∑ i : Fin (n + 1), a i ^ 2) / 2) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, prod_mul_distrib,
        prod_const, card_univ, card_fin, ← Real.exp_sum]
      exact congrArg₂ (· * ·) (by rw [inv_pow]; congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Real.mul_rpow zero_le_two Real.pi_pos.le,
        one_div_mul_eq_div]) (by congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib])
    have hcb : ∏ j : Fin n, chiPDFReal ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹) (b j) =
        (2 : ℝ) ^ n * G⁻¹ * (∏ j, b j ^ (n - j.val - 1)) * exp (-(∑ j, b j ^ 2)) := by
      simp_rw [show ∀ j : Fin n, chiPDFReal ((n - j.val : ℕ) : ℝ) ((sqrt 2)⁻¹) (b j) =
          (2 : ℝ) * (Gamma (((n - j.val : ℕ) : ℝ) / 2))⁻¹ * b j ^ (n - j.val - 1) * exp (-(b j ^ 2))
        from fun j ↦ by rw [chiPDFReal_inv_sqrt_two (by omega) (hx j), div_eq_mul_inv],
        prod_mul_distrib, prod_const, card_univ, card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
      rw [Finset.prod_inv_distrib, show ∏ j : Fin n, Gamma (((n - j.val : ℕ) : ℝ) / 2) = G by
        rw [Fin.prod_univ_eq_prod_range (fun j ↦ Gamma (((n - j : ℕ) : ℝ) / 2))]
        refine (prod_congr rfl fun j hj ↦ ?_).trans
          (Finset.prod_range_reflect (fun k ↦ Gamma (((k + 1 : ℕ) : ℝ) / 2)) n)
        have := mem_range.mp hj; congr 2; exact_mod_cast (show n - j = n - 1 - j + 1 by omega)]
    have hexp : exp (-(∑ i : Fin (n + 1), a i ^ 2) / 2) * exp (-(∑ j : Fin n, b j ^ 2)) =
        exp (-(∑ i : Fin (n + 1), lam i ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; linarith [htr]
    have hpid : (∏ j : Fin n, b j ^ (n - j.val - 1)) *
          ((twVdmProd₁ lam) ^ 4 * ∏ i : Fin (n + 1), specW n w i) =
        (twVdmProd₁ lam * ∏ i : Fin (n + 1), (sqrt (specW n w i))⁻¹) *
          ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1) := by
      rw [← show (∏ j : Fin n, b j ^ (n - j.val - 1)) * (∏ j : Fin n, b j ^ (n - j.val)) ^ 3 =
            ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1) by
          rw [← Finset.prod_pow, ← prod_mul_distrib]
          exact prod_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_add]; congr 1; omega,
        show (∏ i : Fin (n + 1), specW n w i) = (∏ i : Fin (n + 1), (sqrt (specW n w i))⁻¹) *
            (∏ i : Fin (n + 1), sqrt (specW n w i)) ^ 3 by
          rw [← Finset.prod_pow, ← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by
            have hsp := Real.sqrt_pos.mpr (specW_pos hy.2 i)
            have hsq := Real.sq_sqrt (specW_pos hy.2 i).le
            field_simp [hsp.ne']; linarith [pow_succ (sqrt (specW n w i)) 2], hkr, mul_pow]; ring
    have hC : (P * G)⁻¹ = G⁻¹ * P⁻¹ := mul_inv_rev P G
    simp only [f1Real, f2Real, f2Const]; rw [hga, hcb]
    linear_combination (2 : ℝ) ^ n * P⁻¹ * G⁻¹ * exp (-(∑ i : Fin (n + 1), lam i ^ 2) / 2) * hpid +
      (2 : ℝ) ^ n * P⁻¹ * G⁻¹ * (∏ j : Fin n, b j ^ (n - j.val - 1)) *
        ((twVdmProd₁ lam) ^ 4 * ∏ i : Fin (n + 1), specW n w i) * hexp -
      (2 : ℝ) ^ n * twVdmProd₁ lam * exp (-(∑ i : Fin (n + 1), lam i ^ 2) / 2) *
        (∏ i, (sqrt (specW n w i))⁻¹) * (∏ j, b j ^ (4 * (n - j.val) - 1)) * hC
  ext A hA
  rw [show (fun p : RVec (n + 1) × RVec n ↦ tridiagEig n (packAB n p)) = tridiagEig n ∘ packAB n
      from rfl, ← Measure.map_map (measurable_tridiagEig n) hmp_ab.measurable, hde_eq,
    Measure.map_apply (measurable_tridiagEig n) hA,
    withDensity_apply _ ((measurable_tridiagEig n) hA), withDensity_apply _ hA]
  let E_A : Set (RVec (2 * n + 1)) := U1 n ∩ tridiagEig n ⁻¹' A
  let F_A : Set (RVec (2 * n + 1)) := U2 n ∩ (fun y ↦ (unpackLW n y).1) ⁻¹' A
  have hEm : MeasurableSet E_A := (measurableSet_U1 n).inter ((measurable_tridiagEig n) hA)
  have hFm : MeasurableSet F_A :=
    (measurableSet_U2 n).inter ((Measurable.of_eval fun _ ↦ measurable_pi_apply _) hA)
  let H (m : RVec (2 * n + 1)) : ℝ≥0∞ :=
    @dite ℝ≥0∞ (m ∈ psi2 n '' U2 n) (Classical.propDecidable _)
      (fun _ ↦ let y := invFunOn (psi2 n) (U2 n) m
        f2 y / ofReal |(fderiv ℝ (psi2 n) y).toLinearMap.det|) (fun _ ↦ 0)
  have hpos2 {y : RVec (2 * n + 1)} (hy : y ∈ U2 n) : 0 < |(fderiv ℝ (psi2 n) y).toLinearMap.det| :=
    by rw [abs_det_fderiv_psi2 n hy]
       exact mul_pos (pow_pos (twVdmProd_pos_strictAnti₁ hy.1) 4)
         (prod_pos fun j _ ↦ specW_pos hy.2 j)
  rw [show ∫⁻ x in tridiagEig n ⁻¹' A, f1 x ∂volume = ∫⁻ x in E_A, f1 x ∂volume by
      rw [← lintegral_indicator ((measurable_tridiagEig n) hA), ← lintegral_indicator hEm]
      exact lintegral_congr fun x ↦ by
        by_cases hx : x ∈ U1 n
        · by_cases hxa : tridiagEig n x ∈ A <;> simp [E_A, hx, hxa]
        · simp only [U1, mem_ofPred_eq, not_forall, not_lt] at hx; obtain ⟨j0, hj0⟩ := hx
          have hz : f1 x = 0 := by simp only [f1, f1Real]
                                   rw [prod_eq_zero (Finset.mem_univ j0) (chiPDFReal_of_nonpos hj0),
                                     mul_zero, ENNReal.ofReal_zero]
          simp [E_A, U1, show ¬ ∀ j, 0 < (unpackAB n x).2 j from fun h ↦ not_lt.mpr hj0 (h j0), hz],
    show ∫⁻ x in E_A, f1 x ∂volume = ∫⁻ m in psi1 n '' E_A, H m ∂volume by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hEm
        (fun x _ ↦ (differentiable_psi1 n x).hasFDerivAt.hasFDerivWithinAt)
        ((injOn_psi1 n).mono inter_subset_left)]
      refine (setLIntegral_congr_fun hEm fun x hx ↦ ?_).symm
      obtain ⟨y, hy, _, hpsi, htr, hkr⟩ := spectMap_spec n hx.1
      have hinv : invFunOn (psi2 n) (U2 n) (psi1 n x) = y := by
        rw [← hpsi]; exact (injOn_psi2 n).leftInvOn_invFunOn hy
      rw [show H (psi1 n x) = f2 y / ofReal |(fderiv ℝ (psi2 n) y).toLinearMap.det| by
          simp only [H, hinv, show psi1 n x ∈ psi2 n '' U2 n from ⟨y, hy, hpsi⟩, ↓reduceDIte],
        div_eq_mul_inv, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm _ (f2Real n y),
        ← hratio hx.1 hy htr hkr, ENNReal.ofReal_mul (hf1_nn x), mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hpos2 hy)).ne' ENNReal.ofReal_ne_top,
        mul_one],
    show psi1 n '' E_A = psi2 n '' F_A by
      ext m; constructor
      · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩; obtain ⟨y, hy, hl, hpsi, _, _⟩ := spectMap_spec n hx
        exact ⟨y, ⟨hy, by simpa [hl] using hxa⟩, hpsi⟩
      · rintro ⟨y, ⟨hy, hya⟩, rfl⟩; obtain ⟨x, hx, hpsi⟩ := psi2_image_subset_psi1 n hy
        obtain ⟨y', hy', hl', hpsi', _, _⟩ := spectMap_spec n hx
        have heq := injOn_psi2 n hy' hy (hpsi'.trans hpsi); subst heq
        exact ⟨x, ⟨hx, by simpa [← hl'] using hya⟩, hpsi⟩,
    ← show ∫⁻ y in F_A, f2 y ∂volume = ∫⁻ m in psi2 n '' F_A, H m ∂volume by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hFm
        (fun y _ ↦ (differentiable_psi2 n y).hasFDerivAt.hasFDerivWithinAt)
        ((injOn_psi2 n).mono inter_subset_left)]
      refine (setLIntegral_congr_fun hFm fun y hy ↦ ?_).symm
      rw [show H (psi2 n y) = f2 y / ofReal |(fderiv ℝ (psi2 n) y).toLinearMap.det| by
        simp only [H, show psi2 n y ∈ psi2 n '' U2 n from ⟨y, hy.1, rfl⟩, ↓reduceDIte,
          (injOn_psi2 n).leftInvOn_invFunOn hy.1]]
      exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hpos2 hy.1)).ne' ENNReal.ofReal_ne_top]
  have hmp := measurePreserving_packEquiv (splitIdx n)
  have hf2m : Measurable f2 := ENNReal.measurable_ofReal.comp
    (((measurable_const.mul ((measurable_vandermondeProd (n + 1)).comp
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _))).mul (Real.measurable_exp.comp
          ((Finset.measurable_sum _ fun i _ ↦
            (measurable_pi_apply (splitIdx n (Sum.inl i))).pow_const 2).neg.div_const 2))).mul
      (Finset.measurable_prod _ fun j _ ↦ (Real.continuous_sqrt.measurable.comp
        ((measurable_specW n j).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))).inv))
  rw [← lintegral_indicator hFm, ← hmp.map_eq, lintegral_map (hf2m.indicator hFm) hmp.measurable,
    lintegral_prod (fun p ↦ F_A.indicator f2 (packLW n p))
      ((hf2m.indicator hFm).comp hmp.measurable).aemeasurable, ← lintegral_indicator hA]
  refine lintegral_congr fun lam ↦ ?_; by_cases hmem : lam ∈ A ∧ lam ∈ goeOrderedChamber (n + 1)
  · have hnn : 0 ≤ (f2Const n)⁻¹ * twVdmProd₁ lam * exp (-(∑ i, lam i ^ 2) / 2) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hC_pos.le) (vandermondeProd_nonneg _))
        (Real.exp_pos _).le
    simp_rw [show ∀ w : RVec n, F_A.indicator f2 (packLW n (lam, w)) =
        (openSimplex n).indicator (fun w ↦ ofReal ((f2Const n)⁻¹ * twVdmProd₁ lam *
          exp (-(∑ i : Fin (n + 1), lam i ^ 2) / 2)) *
          ofReal (∏ i : Fin (n + 1), (sqrt (specW n w i))⁻¹)) w from fun w ↦ by
      have hiff : packLW n (lam, w) ∈ F_A ↔ w ∈ openSimplex n := by
        simp [F_A, U2, unpackLW_packLW, hmem.1, hmem.2]
      by_cases hw : w ∈ openSimplex n
      · rw [Set.indicator_of_mem (hiff.mpr hw), Set.indicator_of_mem hw]
        simp only [f2, f2Real, unpackLW_packLW]; rw [ENNReal.ofReal_mul hnn]
      · rw [Set.indicator_of_notMem (mt hiff.mp hw), Set.indicator_of_notMem hw]]
    rw [lintegral_indicator (measurableSet_openSimplex n),
      lintegral_const_mul _ (f := fun w : RVec n ↦
        ofReal (∏ i : Fin (n + 1), (sqrt (specW n w i))⁻¹))
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun j _ ↦
          (Real.continuous_sqrt.measurable.comp (measurable_specW n j)).inv)),
      lintegral_openSimplex_prod_inv_sqrt n, Set.indicator_of_mem hmem.1, goeOrderedPDF_def,
      goeOrderedPDFReal_of_mem (n + 1) hmem.2, ← ENNReal.ofReal_mul hnn]
    congr 1; simp only [f2Const, goeOrderedNormalizingConst_def]; rw [Finset.prod_range_succ _ n]
    field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne', (Real.rpow_pos_of_pos zero_lt_two _).ne',
      (prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (by positivity)).ne',
      (Real.Gamma_pos_of_pos (by positivity)).ne']
  · simp_rw [show ∀ w : RVec n, F_A.indicator f2 (packLW n (lam, w)) = 0 from fun w ↦
      Set.indicator_of_notMem (fun h ↦ hmem ⟨by simpa [F_A, unpackLW_packLW] using h.2,
        by simpa [F_A, U2, unpackLW_packLW] using h.1.1⟩) _, lintegral_zero]
    by_cases ha : lam ∈ A
    · simp [Set.indicator_of_mem ha, goeOrderedPDF_def,
        show lam ∉ goeOrderedChamber (n + 1) from fun hc ↦ hmem ⟨ha, hc⟩]
    · simp [Set.indicator_of_notMem ha]
/-! ### Main theorems: GOE joint eigenvalue density, Mehta--Selberg integral, simplicity -/
/-- Ordered eigenvalues of `goeRealMatrix N g` in nonincreasing order, indexed by `Fin N`. -/
def goeOrderedEigenvalues (N : ℕ) (g : Fin N × Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (isHermitian_goeRealMatrix N g).eigenvalues₀ (i.cast (card_fin N).symm)
/-- Definitional expansion of `goeOrderedEigenvalues`. -/
theorem goeOrderedEigenvalues_def (N : ℕ) (g : Fin N × Fin N → ℝ) (i : Fin N) :
    goeOrderedEigenvalues N g i =
      (isHermitian_goeRealMatrix N g).eigenvalues₀ (i.cast (card_fin N).symm) := (rfl)
/-- `goeOrderedEigenvalues N g` is antitone (nonincreasing). -/
theorem goeOrderedEigenvalues_antitone (N : ℕ) (g : Fin N × Fin N → ℝ) :
    Antitone (goeOrderedEigenvalues N g) := fun _ _ hij ↦
  (isHermitian_goeRealMatrix N g).eigenvalues₀_antitone (Fin.le_def.mpr (by simpa using hij))
private lemma continuous_goeRealMatrix (N : ℕ) : Continuous (goeRealMatrix N) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji <;>
    first | (simp_rw [goeRealMatrix_apply_of_lt _ hij]; fun_prop)
          | (simp_rw [goeRealMatrix_apply_self _ i]; fun_prop)
          | (simp_rw [goeRealMatrix_apply_of_gt _ hji]; fun_prop)
/-- `goeOrderedEigenvalues N` is measurable. -/
@[fun_prop] theorem measurable_goeOrderedEigenvalues (N) : Measurable (goeOrderedEigenvalues N) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply (i.cast (card_fin N).symm)).comp
    ((continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℝ)).comp
      ((continuous_goeRealMatrix N).subtype_mk fun g ↦ isHermitian_goeRealMatrix N g)).measurable
/-- Exact GOE ordered joint eigenvalue density (`β = 1`) under `gaussianMatrixMeasure N`. -/
theorem law_goeOrderedEigenvalues_eq_withDensity (N : ℕ) :
    (gaussianMatrixMeasure N).map (goeOrderedEigenvalues N) =
      (volume : Measure (Fin N → ℝ)).withDensity (goeOrderedPDF N) := by
  cases N with
  | zero =>
    ext s _; by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ s
    · rw [show s = univ from by ext x; simp only [mem_univ, iff_true]; rwa [Subsingleton.elim x],
        Measure.map_apply (measurable_goeOrderedEigenvalues 0) MeasurableSet.univ, preimage_univ,
        measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        show (fun x : Fin 0 → ℝ ↦ goeOrderedPDF 0 x) = fun _ ↦ 1 from funext fun x ↦ by
          simp [goeOrderedPDF_def, goeOrderedPDFReal_of_mem 0 (fun i _ _ ↦ i.elim0),
            goeOrderedNormalizingConst_def, twVdmProd_def],
        lintegral_const, volume_pi, Measure.pi_univ]; simp
    · rw [show s = ∅ from by ext x; simp only [mem_empty_iff_false, iff_false]
                             rwa [Subsingleton.elim x]]; simp
  | succ n =>
    let castFn : (Fin (Fintype.card (Fin (n + 1))) → ℝ) → RVec (n + 1) :=
      fun f i ↦ f (i.cast (card_fin (n + 1)).symm)
    rw [show goeOrderedEigenvalues (n + 1) =
        castFn ∘ fun g ↦ (isHermitian_goeRealMatrix (n + 1) g).eigenvalues₀ from rfl,
      ← Measure.map_map (g := castFn)
        (f := fun g ↦ (isHermitian_goeRealMatrix (n + 1) g).eigenvalues₀)
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
        (((continuous_eigenvalues₀ (n := Fin (n + 1)) (𝕜 := ℝ)).comp
          ((continuous_goeRealMatrix (n + 1)).subtype_mk fun g ↦
            isHermitian_goeRealMatrix (n + 1) g)).measurable),
      law_eigenvalues₀_goeRealMatrix_eq_symmTridiag (n + 1),
      Measure.map_map (g := castFn) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
        (measurable_ev0_symmTridiag (n + 1)),
      show (castFn ∘ fun p : RVec (n + 1) × RVec (n + 1 - 1) ↦
          (isHermitian_symmTridiag p.1 p.2).eigenvalues₀) =
        fun p ↦ tridiagEig n (packAB n p) from funext fun p ↦ by
          ext i; simp only [Function.comp_apply, castFn, tridiagEig, unpackAB_packAB]]
    exact law_tridiagEig_eq_withDensity n
/-- **Mehta--Selberg integral (`β = 1`, ordered chamber).** `goeOrderedPDF N` integrates to `1`. -/
theorem lintegral_goeOrderedPDF_eq_one (N : ℕ) :
    ∫⁻ x : Fin N → ℝ, goeOrderedPDF N x ∂volume = 1 := by
  have h := congrArg (fun μ : Measure (Fin N → ℝ) ↦ μ univ)
    (law_goeOrderedEigenvalues_eq_withDensity N)
  rw [Measure.map_apply (measurable_goeOrderedEigenvalues N) MeasurableSet.univ, preimage_univ,
    measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h; exact h.symm
/-- **Mehta--Selberg integral (`β = 1`, symmetrized).** `goeSymmetrizedPDF N` integrates to `1`. -/
theorem lintegral_goeSymmetrizedPDF_eq_one (N : ℕ) :
    ∫⁻ x : Fin N → ℝ, goeSymmetrizedPDF N x ∂volume = 1 := by
  let cham (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) := {x | x ∘ σ ∈ goeOrderedChamber N}
  have hmeas_c (σ : Equiv.Perm (Fin N)) : MeasurableSet (cham σ) :=
    (measurableSet_goeOrderedChamber N).preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hdisj : Pairwise (Disjoint on cham) := fun σ τ hne ↦ disjoint_left.mpr fun x hσ hτ ↦ by
    have heq := strictAnti_eq_of_image_eq hσ hτ (by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ.symm (σ i), by simpa using hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨σ.symm (τ i), by simpa using hi⟩⟩)
    exact hne (Equiv.ext fun i ↦ (fun a b hab ↦
      σ.symm.injective (hσ.injective (by simpa using hab))) (σ i) (τ i) (congrFun heq i))
  have hmp (σ : Equiv.Perm (Fin N)) : MeasurePreserving (fun x : RVec N ↦ x ∘ σ) volume volume :=
    measurePreserving_piPerm σ.symm
  have hvol_diag : volume (⋃ σ : Equiv.Perm (Fin N), cham σ)ᶜ = 0 := by
    refine measure_mono_null (t := ⋃ p : {p : Fin N × Fin N // p.1 < p.2},
        {x : RVec N | x p.val.1 = x p.val.2}) (fun x hx ↦ ?_) (measure_iUnion_null fun p ↦ ?_)
    · by_contra hnd
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, Subtype.forall, Prod.forall] at hnd
      have hinj : Injective x := fun i j hij ↦ by
        by_contra hne
        exact (lt_or_gt_of_ne hne).elim (fun h ↦ hnd i j h hij) (fun h ↦ hnd j i h hij.symm)
      let s := Tuple.sortDesc x; exact hx (mem_iUnion.mpr ⟨s,
        (Tuple.antitone_sortDesc x).strictAnti_of_injective (hinj.comp s.injective)⟩)
    · let L : RVec N →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p.val.1 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p.val.2
      rw [show {x : RVec N | x p.val.1 = x p.val.2} = (L.ker : Set (RVec N)) by
        ext x; simp [L, sub_eq_zero]]; refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
      have hmem : Pi.single p.val.1 (1 : ℝ) ∈ L.ker := htop ▸ Submodule.mem_top
      simp [L, LinearMap.mem_ker, Pi.single_eq_of_ne p.property.ne'] at hmem
  have hfact_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hpiece (σ : Equiv.Perm (Fin N)) :
      ∫⁻ x in cham σ, goeSymmetrizedPDF N x ∂volume = ofReal ((N.factorial : ℝ)⁻¹) := by
    rw [setLIntegral_congr_fun (hmeas_c σ)
        (g := fun x ↦ ofReal ((N.factorial : ℝ)⁻¹) * goeOrderedPDF N (x ∘ σ)) (fun x hx ↦ by
          dsimp only; rw [goeSymmetrizedPDF_def, goeOrderedPDF_def, goeOrderedPDFReal_of_mem N hx,
            ← goeSymmetrizedPDFReal_comp_perm N x σ, goeSymmetrizedPDFReal_def,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hfact_pos.le)]; congr 1; rw [mul_inv]; ring),
      lintegral_const_mul _ (f := fun x : RVec N ↦ goeOrderedPDF N (x ∘ σ))
        ((measurable_goeOrderedPDF N).comp (hmp σ).measurable),
      show cham σ = (fun x : RVec N ↦ x ∘ σ) ⁻¹' goeOrderedChamber N from rfl,
      ← setLIntegral_map (measurableSet_goeOrderedChamber N) (measurable_goeOrderedPDF N)
        (hmp σ).measurable, (hmp σ).map_eq,
      show ∫⁻ x in goeOrderedChamber N, goeOrderedPDF N x ∂volume =
        ∫⁻ x : RVec N, goeOrderedPDF N x ∂volume by
        rw [← lintegral_indicator (measurableSet_goeOrderedChamber N)]
        exact lintegral_congr fun x ↦ by
          by_cases hx : x ∈ goeOrderedChamber N <;> simp [Set.indicator, hx, goeOrderedPDF_def],
      lintegral_goeOrderedPDF_eq_one N, mul_one]
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hvol_diag),
    lintegral_iUnion hmeas_c hdisj, tsum_fintype]
  simp only [hpiece, Finset.sum_const, card_univ, Fintype.card_perm, card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_inv_cancel₀ hfact_pos.ne', ENNReal.ofReal_one]
/-- Almost-sure simplicity: ordered GOE eigenvalues are a.s. strictly decreasing. -/
theorem ae_strictAnti_goeOrderedEigenvalues (N : ℕ) :
    ∀ᵐ g ∂(gaussianMatrixMeasure N), StrictAnti (goeOrderedEigenvalues N g) := by
  have h0 : ((gaussianMatrixMeasure N).map (goeOrderedEigenvalues N)) (goeOrderedChamber N)ᶜ = 0 :=
    by rw [law_goeOrderedEigenvalues_eq_withDensity N,
        withDensity_apply _ (measurableSet_goeOrderedChamber N).compl]
       exact setLIntegral_eq_zero (measurableSet_goeOrderedChamber N).compl fun x hx ↦ by
         simp [goeOrderedPDF_def, goeOrderedPDFReal_of_not_mem N hx]
  rw [Measure.map_apply (measurable_goeOrderedEigenvalues N)
    (measurableSet_goeOrderedChamber N).compl] at h0; exact ae_iff.mpr h0
end ProbabilityTheory
