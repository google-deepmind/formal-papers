module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy
public import PaperLib.Dynamics.HyperbolicMarkovCoding.SinaiReduction

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbsProof

/-!
# Ruelle–Perron–Frobenius Theorem, Symbolic Gibbs Equilibria, and Quantitative EKP Bounds

Transfer operators, symbolic topological pressure, the canonical `IsRuelleGibbsEquilibrium`
predicate, (under standard Lean axioms) Ruelle–Gibbs–Pinsker thermodynamic formalism (variational
principle,
uniqueness, quantitative EKP bounds), concrete witnesses under standard Lean axioms (`FullRel (Fin
1)`, binary
Bernoulli shift `FullRel (Fin 2)`), primitivity-sharpness counterexample (`SwapRel`), and the
canonical Ruelle–Perron–Frobenius megatheorem with one- and two-sided corollaries.

## Main declarations
- Transfer operators & pressure: `Dynamics.ruelleNormalizedWeight`, `Dynamics.sftTransferOp`,
  `Dynamics.normalizedTransferOp`, `Dynamics.sftPartitionSum`, `Dynamics.sftTopologicalPressure`,
  `Dynamics.IsRuelleGibbsEquilibrium`.
- standard Lean axioms Gibbs–Pinsker formalism:
  `Dynamics.IsRuelleGibbsEquilibrium.sftTopologicalPressure_eq_log_eigval`,
  `Dynamics.IsRuelleGibbsEquilibrium.measureFreeEnergy_le_sftTopologicalPressure`,
  `Dynamics.IsRuelleGibbsEquilibrium.measureFreeEnergy_eq_sftTopologicalPressure`,
  `Dynamics.IsRuelleGibbsEquilibrium.exists_oneSided_ekp_bound`,
  `Dynamics.IsRuelleGibbsEquilibrium.eq_of_measureFreeEnergy_eq_sftTopologicalPressure`.
- Witnesses (under standard Lean axioms) & sharpness:
  `Dynamics.exists_isRuelleGibbsEquilibrium_fin_one`,
  `Dynamics.bernoulliTwoSidedFinTwo`, `Dynamics.bernoulliOneSidedFinTwo`,
  `Dynamics.isRuelleGibbsEquilibrium_bernoulli_fin_two`,
  `Dynamics.not_exists_isRuelleGibbsEquilibrium_swapRel`.
- Pillar 1 megatheorem & corollaries: `Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive`,
  `Dynamics.measureFreeEnergy_oneSided_le_sftTopologicalPressure`,
  `Dynamics.existsUnique_oneSided_equilibrium`, `Dynamics.exists_oneSided_ekp_bound`,
  `Dynamics.sftTopologicalPressure_eq_sSup_measureFreeEnergy`,
  `Dynamics.measureFreeEnergy_twoSided_le_sftTopologicalPressure`,
  `Dynamics.existsUnique_twoSided_equilibrium`, `Dynamics.exists_twoSided_ekp_bound`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace Dynamics

/-! ### Transfer Operators, Symbolic Topological Pressure, and `IsRuelleGibbsEquilibrium` -/

section RuelleWeight
variable {ι : Type*}
/-- Normalized Ruelle weight `g(y) = λ⁻¹ · (h(y) / h(σ_T^+(y))) · exp(ψ(y))`. -/
@[expose]
noncomputable def ruelleNormalizedWeight (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ) (y : OneSidedMarkovSpace T) : ℝ :=
  lam⁻¹ * (h y / h (oneSidedMarkovShift T y)) * Real.exp (ψ y)

lemma ruelleNormalizedWeight_def (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (y) : ruelleNormalizedWeight T ψ lam h y =
      lam⁻¹ * (h y / h (oneSidedMarkovShift T y)) * Real.exp (ψ y) := by rfl

/-- Strict positivity of `Dynamics.ruelleNormalizedWeight` for positive `lam` and `h`. -/
theorem ruelleNormalizedWeight_pos {T : ι → ι → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hh : ∀ y, 0 < h y) (y) : 0 < ruelleNormalizedWeight T ψ lam h y :=
  mul_pos (mul_pos (inv_pos.mpr hlam) (div_pos (hh y) (hh _))) (Real.exp_pos _)

/-- Cohomological logarithm identity for `Dynamics.ruelleNormalizedWeight`. -/
theorem log_ruelleNormalizedWeight {T : ι → ι → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hh : ∀ y, 0 < h y) (y) :
    Real.log (ruelleNormalizedWeight T ψ lam h y) =
      ψ y - Real.log lam + ((-Real.log (h (oneSidedMarkovShift T y))) - (-Real.log (h y))) := by
  rw [ruelleNormalizedWeight_def, Real.log_mul (mul_ne_zero (inv_ne_zero hlam.ne')
      (div_pos (hh y) (hh _)).ne') (Real.exp_ne_zero _),
    Real.log_mul (inv_ne_zero hlam.ne') (div_pos (hh y) (hh _)).ne',
    Real.log_inv, Real.log_div (hh y).ne' (hh _).ne', Real.log_exp]; ring
end RuelleWeight

section TransferOperatorsAndPressure
variable {ι : Type*} [Fintype ι]

/-- Ruelle transfer operator `(L_ψ φ)(x) = ∑_{T a x_0} exp(ψ(a · x)) · φ(a · x)`. -/
noncomputable def sftTransferOp (T : ι → ι → Prop) (ψ φ : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) : ℝ := by
  classical exact ∑ a : ι,
    if h : T a (x.val 0) then Real.exp (ψ (oneSidedMarkovCons a x h)) * φ (oneSidedMarkovCons a x h)
    else 0

lemma sftTransferOp_def (T : ι → ι → Prop) (ψ φ : OneSidedMarkovSpace T → ℝ) (x) :
    sftTransferOp T ψ φ x = (by
      classical exact ∑ a : ι, if h : T a (x.val 0) then
        Real.exp (ψ (oneSidedMarkovCons a x h)) * φ (oneSidedMarkovCons a x h) else 0) := by rfl

lemma sftTransferOp_apply (T : ι → ι → Prop) (ψ φ : OneSidedMarkovSpace T → ℝ) (x) :
    sftTransferOp T ψ φ x = sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) φ x := by
  classical rw [sftTransferOp_def, sftBranchTransferOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : T a (x.val 0)
  · rw [dite_eq_left ha, branchWeight_of_mem ha, oneSidedInverseBranch_of_mem ha]
  · rw [dite_eq_right ha, branchWeight_of_notMem ha, zero_mul]

/-- Additivity of `Dynamics.sftTransferOp` in the observable argument. -/
theorem sftTransferOp_add (T : ι → ι → Prop) (ψ φ₁ φ₂ : OneSidedMarkovSpace T → ℝ) (x) :
    sftTransferOp T ψ (φ₁ + φ₂) x = sftTransferOp T ψ φ₁ x + sftTransferOp T ψ φ₂ x := by
  simp only [sftTransferOp_apply, sftBranchTransferOp_def, Pi.add_apply, mul_add, sum_add_distrib]

/-- Scalar homogeneity of `Dynamics.sftTransferOp` in the observable argument. -/
theorem sftTransferOp_smul (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (c : ℝ)
    (φ : OneSidedMarkovSpace T → ℝ) (x) :
    sftTransferOp T ψ (c • φ) x = c * sftTransferOp T ψ φ x := by
  simp only [sftTransferOp_apply, sftBranchTransferOp_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise monotonicity of `Dynamics.sftTransferOp`. -/
theorem sftTransferOp_mono {T : ι → ι → Prop} {ψ φ₁ φ₂ : OneSidedMarkovSpace T → ℝ}
    (h : ∀ y, φ₁ y ≤ φ₂ y) (x) : sftTransferOp T ψ φ₁ x ≤ sftTransferOp T ψ φ₂ x := by
  simp only [sftTransferOp_apply, sftBranchTransferOp_def]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h _)
    (branchWeight_nonneg (fun y ↦ (Real.exp_pos (ψ y)).le) a x)

/-- Nonnegativity of `Dynamics.sftTransferOp` on nonnegative observables. -/
theorem sftTransferOp_nonneg {T : ι → ι → Prop} {ψ φ : OneSidedMarkovSpace T → ℝ}
    (h : ∀ y, 0 ≤ φ y) (x) : 0 ≤ sftTransferOp T ψ φ x :=
  (show sftTransferOp T ψ 0 x = 0 by simp [sftTransferOp_apply, sftBranchTransferOp_def]) ▸
    sftTransferOp_mono h x

private lemma sftTransferOp_iterate_mono {T : ι → ι → Prop} {ψ φ₁ φ₂ : OneSidedMarkovSpace T → ℝ}
    (h : ∀ y, φ₁ y ≤ φ₂ y) (n : ℕ) (x) :
    (sftTransferOp T ψ)^[n] φ₁ x ≤ (sftTransferOp T ψ)^[n] φ₂ x := by
  induction n generalizing x with
  | zero => exact h x
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact sftTransferOp_mono ih x

private lemma sftTransferOp_iterate_smul (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x) :
    (sftTransferOp T ψ)^[n] (c • φ) x = c * (sftTransferOp T ψ)^[n] φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (sftTransferOp T ψ)^[m] (c • φ) = c • (sftTransferOp T ψ)^[m] φ from funext ih,
      sftTransferOp_smul]

/-- Measurability of `Dynamics.sftTransferOp T ψ φ` for measurable `ψ` and `φ`. -/
theorem measurable_sftTransferOp [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {ψ φ : OneSidedMarkovSpace T → ℝ} (hψ : Measurable ψ) (hφ : Measurable φ) :
    Measurable (sftTransferOp T ψ φ) :=
  (funext (sftTransferOp_apply T ψ φ)).symm ▸ measurable_sftBranchTransferOp hψ.exp hφ

/-- Measurability of iterates `(Dynamics.sftTransferOp T ψ)^[n] φ` for measurable `ψ`, `φ`. -/
theorem measurable_sftTransferOp_iterate [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {ψ φ : OneSidedMarkovSpace T → ℝ} (hψ : Measurable ψ) (hφ : Measurable φ)
    (n : ℕ) : Measurable ((sftTransferOp T ψ)^[n] φ) := by
  induction n with
  | zero => exact hφ
  | succ _ ih => rw [Function.iterate_succ_apply']; exact measurable_sftTransferOp hψ ih

/-- Normalized transfer operator `(L̃ φ)(x) = λ⁻¹ h(x)⁻¹ (L_ψ (h · φ))(x)`. -/
noncomputable def normalizedTransferOp (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (lam : ℝ) (h φ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  lam⁻¹ * (h x)⁻¹ * sftTransferOp T ψ (fun y ↦ h y * φ y) x

lemma normalizedTransferOp_def (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h φ : OneSidedMarkovSpace T → ℝ) (x) : normalizedTransferOp T ψ lam h φ x =
      lam⁻¹ * (h x)⁻¹ * sftTransferOp T ψ (fun y ↦ h y * φ y) x := by rfl

/-- Normalization identity `normalizedTransferOp T ψ lam h 1 = 1` for a positive eigenfunction. -/
theorem normalizedTransferOp_one {T : ι → ι → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) (hh_ne : ∀ x, h x ≠ 0) (heig : ∀ x, sftTransferOp T ψ h x = lam * h x) (x) :
    normalizedTransferOp T ψ lam h (fun _ ↦ 1) x = 1 := by
  rw [normalizedTransferOp_def, show (fun y ↦ h y * (1 : ℝ)) = h from funext fun _ ↦ mul_one _,
    heig x]; have hx := hh_ne x; field_simp [hlam, hx]

/-- Iteration formula for `Dynamics.normalizedTransferOp`. -/
theorem normalizedTransferOp_iterate_eq {T : ι → ι → Prop} {ψ h : OneSidedMarkovSpace T → ℝ}
    {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0) (n : ℕ) (φ : OneSidedMarkovSpace T → ℝ) (x) :
    (normalizedTransferOp T ψ lam h)^[n] φ x =
      lam⁻¹ ^ n * (h x)⁻¹ * (sftTransferOp T ψ)^[n] (fun y ↦ h y * φ y) x := by
  induction n generalizing x with
  | zero => simp [inv_mul_cancel_left₀ (hh_ne x)]
  | succ m ih =>
    rw [Function.iterate_succ_apply', normalizedTransferOp_def,
      show (fun y ↦ h y * (normalizedTransferOp T ψ lam h)^[m] φ y) =
          (lam⁻¹ ^ m) • (sftTransferOp T ψ)^[m] (fun y ↦ h y * φ y) from funext fun y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ih y]; have hy := hh_ne y; field_simp [hy],
      sftTransferOp_smul, Function.iterate_succ_apply', pow_succ]; ring

/-- Identification of `sftBranchTransferOp` of `ruelleNormalizedWeight` with
`normalizedTransferOp`. -/
theorem sftBranchTransferOp_ruelleNormalizedWeight_eq {T : ι → ι → Prop}
    {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0)
    (φ : OneSidedMarkovSpace T → ℝ) (x) :
    sftBranchTransferOp T (ruelleNormalizedWeight T ψ lam h) φ x =
      normalizedTransferOp T ψ lam h φ x := by
  rw [sftBranchTransferOp_def, normalizedTransferOp_def, sftTransferOp_apply,
    sftBranchTransferOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hx : x ∈ oneSidedBranchDomain T a
  · rw [branchWeight_of_mem hx, branchWeight_of_mem hx, ruelleNormalizedWeight_def,
      oneSidedMarkovShift_oneSidedInverseBranch hx]; have hne := hh_ne x; field_simp [hne]
  · simp [branchWeight_of_notMem hx]

/-- Symbolic $n$-step partition sum `sup_x (L_ψ^n 1)(x)`. -/
@[expose]
noncomputable def sftPartitionSum (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (n : ℕ) : ℝ :=
  sSup (Set.range fun x : OneSidedMarkovSpace T ↦ (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x)

lemma sftPartitionSum_def (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (n : ℕ) :
    sftPartitionSum T ψ n =
      sSup (Set.range fun x : OneSidedMarkovSpace T ↦ (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x) := by
  rfl

/-- Symbolic topological pressure `limsup_{n → ∞} (1/n) log Z_n(ψ)`. -/
noncomputable def sftTopologicalPressure (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sInf ((fun N : ℕ ↦
    sSup ((fun n : ℕ ↦ Real.log (sftPartitionSum T ψ n) / (n : ℝ)) '' Set.Ici N)) '' Set.Ici 1)

lemma sftTopologicalPressure_def (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) :
    sftTopologicalPressure T ψ = sInf ((fun N : ℕ ↦
      sSup ((fun n : ℕ ↦ Real.log (sftPartitionSum T ψ n) / (n : ℝ)) '' Set.Ici N)) ''
        Set.Ici 1) := by rfl

/-- If `(1/n) log Z_n(ψ) → L`, then `sftTopologicalPressure T ψ = L`. -/
theorem sftTopologicalPressure_eq_of_tendsto {T : ι → ι → Prop} {ψ : OneSidedMarkovSpace T → ℝ}
    {L : ℝ} (ht : Tendsto (fun n : ℕ ↦ Real.log (sftPartitionSum T ψ n) / (n : ℝ)) atTop (𝓝 L)) :
    sftTopologicalPressure T ψ = L := by
  let a (n : ℕ) := Real.log (sftPartitionSum T ψ n) / (n : ℝ)
  let S (N : ℕ) := sSup (a '' Set.Ici N)
  have hBdd (N : ℕ) : BddAbove (a '' Set.Ici N) := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    refine ⟨max (L + 1) ((Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩ a), ?_⟩; rintro _ ⟨n, _, rfl⟩
    by_cases hn : N₀ ≤ n
    · exact (by linarith [(abs_lt.mp (Real.dist_eq (a n) L ▸ hN₀ n hn)).2] : a n ≤ L + 1).trans
        (le_max_left _ _)
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hge (ε : ℝ) (hε : 0 < ε) (N : ℕ) : L - ε ≤ S N := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht ε hε
    have h1 := (abs_lt.mp (Real.dist_eq (a (max N N₀)) L ▸ hN₀ (max N N₀) (le_max_right _ _))).1
    exact (by linarith : L - ε ≤ a (max N N₀)).trans
      (le_csSup (hBdd N) ⟨max N N₀, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩)
  have hbi : BddBelow (S '' Set.Ici 1) :=
    ⟨L - 1, by rintro _ ⟨k, _, rfl⟩; exact hge 1 zero_lt_one k⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht ε hε; let N := max N₀ 1
    have hSN : S N ≤ L + ε := csSup_le ⟨a N, ⟨N, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨n, hn, hr⟩ ↦
      hr ▸ by linarith
        [(abs_lt.mp (Real.dist_eq (a n) L ▸ hN₀ n (le_trans (le_max_left _ _) hn))).2]
    exact (csInf_le hbi ⟨N, Set.mem_Ici.mpr (le_max_right N₀ 1), rfl⟩).trans hSN
  · have hle : L - ε ≤ sftTopologicalPressure T ψ :=
      le_csInf ⟨S 1, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨N, _, hr⟩ ↦ hr ▸ hge ε hε N
    linarith

/-- Canonical Ruelle–Perron–Frobenius Gibbs equilibrium predicate for a one-sided $\rho$-Hölder
potential $\psi$ on `OneSidedMarkovSpace T`. -/
@[expose]
def IsRuelleGibbsEquilibrium [MeasurableSpace ι] [TopologicalSpace ι] (T : ι → ι → Prop) (ρ : ℝ)
    (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ)
    (m ν : Measure (OneSidedMarkovSpace T)) (νHat : Measure (TwoSidedMarkovSpace T)) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ IsOneSidedHolder ρ ψ ∧ 0 < lam ∧ IsOneSidedHolder ρ h ∧ (∀ x, 0 < h x) ∧
    IsProbabilityMeasure m ∧ (∫ x, h x ∂m = 1) ∧ (∀ x, sftTransferOp T ψ h x = lam * h x) ∧
    (∀ f : OneSidedMarkovSpace T → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      ∫ x, sftTransferOp T ψ f x ∂m = lam * ∫ x, f x ∂m) ∧
    (∃ C ≥ 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ g : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ g →
      ∀ n : ℕ, oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] g x -
        (∫ y, g y ∂m) * h x) ≤ C * θ ^ n * oneSidedHolderNorm ρ g) ∧
    ν = m.withDensity (fun x ↦ ENNReal.ofReal (h x)) ∧ IsProbabilityMeasure νHat ∧
    MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat ∧
    Measure.map (twoSidedToOneSided T) νHat = ν

lemma isRuelleGibbsEquilibrium_def [MeasurableSpace ι] [TopologicalSpace ι] (T : ι → ι → Prop)
    (ρ : ℝ) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ)
    (m ν : Measure (OneSidedMarkovSpace T)) (νHat : Measure (TwoSidedMarkovSpace T)) :
    IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat =
      (0 < ρ ∧ ρ < 1 ∧ IsOneSidedHolder ρ ψ ∧ 0 < lam ∧ IsOneSidedHolder ρ h ∧ (∀ x, 0 < h x) ∧
        IsProbabilityMeasure m ∧ (∫ x, h x ∂m = 1) ∧ (∀ x, sftTransferOp T ψ h x = lam * h x) ∧
        (∀ f : OneSidedMarkovSpace T → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
          ∫ x, sftTransferOp T ψ f x ∂m = lam * ∫ x, f x ∂m) ∧
        (∃ C ≥ 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ g : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ g →
          ∀ n : ℕ, oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] g x -
            (∫ y, g y ∂m) * h x) ≤ C * θ ^ n * oneSidedHolderNorm ρ g) ∧
        ν = m.withDensity (fun x ↦ ENNReal.ofReal (h x)) ∧ IsProbabilityMeasure νHat ∧
        MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat ∧
        Measure.map (twoSidedToOneSided T) νHat = ν) := by rfl

@[simp] lemma isRuelleGibbsEquilibrium_iff [MeasurableSpace ι] [TopologicalSpace ι]
    {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
    {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)} :
    IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat ↔
      0 < ρ ∧ ρ < 1 ∧ IsOneSidedHolder ρ ψ ∧ 0 < lam ∧ IsOneSidedHolder ρ h ∧ (∀ x, 0 < h x) ∧
        IsProbabilityMeasure m ∧ (∫ x, h x ∂m = 1) ∧ (∀ x, sftTransferOp T ψ h x = lam * h x) ∧
        (∀ f : OneSidedMarkovSpace T → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
          ∫ x, sftTransferOp T ψ f x ∂m = lam * ∫ x, f x ∂m) ∧
        (∃ C ≥ 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ g : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ g →
          ∀ n : ℕ, oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] g x -
            (∫ y, g y ∂m) * h x) ≤ C * θ ^ n * oneSidedHolderNorm ρ g) ∧
        ν = m.withDensity (fun x ↦ ENNReal.ofReal (h x)) ∧ IsProbabilityMeasure νHat ∧
        MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat ∧
        Measure.map (twoSidedToOneSided T) νHat = ν := by exact Iff.rfl
end TransferOperatorsAndPressure

/-! ### standard Lean axioms Ruelle–Gibbs–Pinsker Thermodynamic Formalism -/

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))

section RuelleGibbsStandardAxioms
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

namespace IsRuelleGibbsEquilibrium
lemma rho_pos (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) : 0 < ρ := H.1

lemma rho_lt_one (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) : ρ < 1 := H.2.1
variable (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H
lemma isOneSidedHolder_potential : IsOneSidedHolder ρ ψ := H.2.2.1

lemma eigval_pos : 0 < lam := H.2.2.2.1

lemma isOneSidedHolder_eigenfunc : IsOneSidedHolder ρ h := H.2.2.2.2.1

lemma eigenfunc_pos (x) : 0 < h x := H.2.2.2.2.2.1 x

lemma isProbabilityMeasure_m : IsProbabilityMeasure m := H.2.2.2.2.2.2.1

lemma integral_eigenfunc_m : ∫ x, h x ∂m = 1 := H.2.2.2.2.2.2.2.1

lemma sftTransferOp_eigenfunc (x) : sftTransferOp T ψ h x = lam * h x := H.2.2.2.2.2.2.2.2.1 x

lemma integral_sftTransferOp_m : ∀ f : OneSidedMarkovSpace T → ℝ, Measurable f →
    (∃ B : ℝ, ∀ x, |f x| ≤ B) → ∫ x, sftTransferOp T ψ f x ∂m = lam * ∫ x, f x ∂m :=
  H.2.2.2.2.2.2.2.2.2.1

lemma spectral_gap : ∃ C ≥ 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ g : OneSidedMarkovSpace T → ℝ,
    IsOneSidedHolder ρ g → ∀ n : ℕ, oneSidedHolderNorm ρ (fun x ↦
      lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] g x - (∫ y, g y ∂m) * h x) ≤
      C * θ ^ n * oneSidedHolderNorm ρ g := H.2.2.2.2.2.2.2.2.2.2.1

lemma nu_eq_withDensity : ν = m.withDensity (fun x ↦ ENNReal.ofReal (h x)) :=
  H.2.2.2.2.2.2.2.2.2.2.2.1

lemma isProbabilityMeasure_nuHat : IsProbabilityMeasure νHat := H.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma measurePreserving_nuHat : MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma map_twoSidedToOneSided_nuHat : Measure.map (twoSidedToOneSided T) νHat = ν :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The one-sided Gibbs measure `ν` is a probability measure. -/
theorem isProbabilityMeasure_nu : IsProbabilityMeasure ν := by
  have := H.isProbabilityMeasure_nuHat
  exact ⟨by rw [← H.map_twoSidedToOneSided_nuHat,
    Measure.map_apply (measurable_twoSidedToOneSided T) .univ, Set.preimage_univ, measure_univ]⟩

/-- The one-sided Gibbs measure `ν` is preserved by `oneSidedMarkovShift T`. -/
theorem measurePreserving_oneSidedMarkovShift_nu :
    MeasurePreserving (oneSidedMarkovShift T) ν ν :=
  H.map_twoSidedToOneSided_nuHat ▸
    measurePreserving_map_twoSidedToOneSided H.measurePreserving_nuHat

private lemma exists_abs_log_eigenfunc_le : ∃ B : ℝ, ∀ y, |-Real.log (h y)| ≤ B := by
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  let M := max (oneSidedSupNorm h) c₀; refine ⟨max |Real.log c₀| |Real.log M|, fun y ↦ ?_⟩
  rw [abs_neg, abs_le]
  exact ⟨by linarith [Real.log_le_log hc₀ (hlo y), neg_abs_le (Real.log c₀),
      le_max_left |Real.log c₀| |Real.log M|],
    by linarith [Real.log_le_log (H.eigenfunc_pos y) (((le_abs_self (h y)).trans
      (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc y)).trans (le_max_left _ c₀)),
      le_abs_self (Real.log M), le_max_right |Real.log c₀| |Real.log M|]⟩

/-- Topological pressure equals `Real.log lam` under `IsRuelleGibbsEquilibrium`. -/
theorem sftTopologicalPressure_eq_log_eigval : sftTopologicalPressure T ψ = Real.log lam := by
  have := H.isProbabilityMeasure_m; have hne := Measure.nonempty_of_neZero m
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  let M := oneSidedSupNorm h
  have hhi (x) : h x ≤ M :=
    (le_abs_self (h x)).trans (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x)
  have hM : 0 < M := hc₀.trans_le ((hlo hne.some).trans (hhi hne.some))
  have heig (n : ℕ) (x) : (sftTransferOp T ψ)^[n] h x = lam ^ n * h x := by
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', show (sftTransferOp T ψ)^[k] h = (lam ^ k) • h from
        funext ih, sftTransferOp_smul, H.sftTransferOp_eigenfunc x, pow_succ]; ring
  have hZ (n : ℕ) : (c₀ / M) * lam ^ n ≤ sftPartitionSum T ψ n ∧
      sftPartitionSum T ψ n ≤ (M / c₀) * lam ^ n := by
    have hup (x) : (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x ≤ (M / c₀) * lam ^ n := by
      have h2 := sftTransferOp_iterate_mono (ψ := ψ) (φ₁ := fun _ ↦ 1) (φ₂ := c₀⁻¹ • h) (fun y ↦ by
        simp [inv_mul_eq_div, one_le_div hc₀, hlo y]) n x
      rw [sftTransferOp_iterate_smul, heig] at h2
      have : 0 ≤ c₀⁻¹ * lam ^ n := by positivity [H.eigval_pos]
      nlinarith [hhi x, show c₀⁻¹ * (lam ^ n * h x) = (c₀⁻¹ * lam ^ n) * h x by ring,
        show (M / c₀) * lam ^ n = (c₀⁻¹ * lam ^ n) * M by ring]
    have hdn (x) : (c₀ / M) * lam ^ n ≤ (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x := by
      have h2 := sftTransferOp_iterate_mono (ψ := ψ) (φ₁ := M⁻¹ • h) (φ₂ := fun _ ↦ 1) (fun y ↦ by
        simp [inv_mul_eq_div, div_le_one hM, hhi y]) n x
      rw [sftTransferOp_iterate_smul, heig] at h2
      have : 0 ≤ M⁻¹ * lam ^ n := by positivity [H.eigval_pos]
      nlinarith [hlo x, show M⁻¹ * (lam ^ n * h x) = (M⁻¹ * lam ^ n) * h x by ring,
        show (c₀ / M) * lam ^ n = (M⁻¹ * lam ^ n) * c₀ by ring]
    exact ⟨(hdn hne.some).trans (le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hup x⟩ ⟨hne.some, rfl⟩),
      csSup_le ⟨_, ⟨hne.some, rfl⟩⟩ fun _ ⟨x, hr⟩ ↦ hr ▸ hup x⟩
  have hlog (c : ℝ) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
      Real.log (c * lam ^ n) / (n : ℝ) = Real.log c / (n : ℝ) + Real.log lam := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_mul hc.ne' (pow_pos H.eigval_pos n).ne', Real.log_pow, add_div,
      mul_div_cancel_left₀ _ hn0]
  have ht (c : ℝ) : Tendsto (fun n : ℕ ↦ c / (n : ℝ) + Real.log lam) atTop (𝓝 (Real.log lam)) := by
    simpa [zero_add] using (tendsto_const_nhds (x := c).div_atTop tendsto_natCast_atTop_atTop).add
      tendsto_const_nhds
  refine sftTopologicalPressure_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht (Real.log (c₀ / M))) (ht (Real.log (M / c₀)))
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hc₀ hM) hn]
      exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos (div_pos hc₀ hM)
        (pow_pos H.eigval_pos n)) (hZ n).1) (Nat.cast_nonneg n)⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hM hc₀) hn]
      exact div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le
        (mul_pos (div_pos hc₀ hM) (pow_pos H.eigval_pos n)) (hZ n).1) (hZ n).2)
        (Nat.cast_nonneg n)⟩))

variable [MeasurableSingletonClass ι]
/-- Integral identity `∫ x, f x ∂ν = ∫ x, h x * f x ∂m` for the Gibbs measure `ν`. -/
theorem integral_nu_eq (f : OneSidedMarkovSpace T → ℝ) : ∫ x, f x ∂ν = ∫ x, h x * f x ∂m := by
  rw [H.nu_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (H.eigenfunc_pos x).le, smul_eq_mul])

/-- Transfer-operator invariance `∫ L̃ φ dν = ∫ φ dν` for bounded measurable `φ`. -/
theorem integral_normalizedTransferOp_eq {φ : OneSidedMarkovSpace T → ℝ} (hφ : Measurable φ)
    (hbdd : ∃ B : ℝ, ∀ x, |φ x| ≤ B) :
    ∫ x, normalizedTransferOp T ψ lam h φ x ∂ν = ∫ x, φ x ∂ν := by
  obtain ⟨B, hB⟩ := hbdd; have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  rw [H.integral_nu_eq, H.integral_nu_eq,
    show (fun x ↦ h x * normalizedTransferOp T ψ lam h φ x) =
      fun x ↦ lam⁻¹ * sftTransferOp T ψ (fun y ↦ h y * φ y) x from funext fun x ↦ by
        rw [normalizedTransferOp_def]; have hx := (H.eigenfunc_pos x).ne'; field_simp [hx],
    integral_const_mul, H.integral_sftTransferOp_m (fun y ↦ h y * φ y) (hh_m.mul hφ)
      ⟨oneSidedSupNorm h * max B 0, fun x ↦ (abs_mul _ _).trans_le (mul_le_mul
        (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x)
        ((hB x).trans (le_max_left B 0)) (abs_nonneg _) (oneSidedSupNorm_nonneg h))⟩,
    inv_mul_cancel_left₀ H.eigval_pos.ne']

private lemma ruelleWeight_props (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ] :
    Measurable (ruelleNormalizedWeight T ψ lam h) ∧
      (∀ y, 0 < ruelleNormalizedWeight T ψ lam h y) ∧
      Integrable (fun y ↦ Real.log (ruelleNormalizedWeight T ψ lam h y)) μ ∧
      (∀ x, ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x = 1) := by
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  obtain ⟨Bu, hBu⟩ := H.exists_abs_log_eigenfunc_le
  refine ⟨(measurable_const.mul (hh_m.div (hh_m.comp (measurable_oneSidedMarkovShift T)))).mul
      (H.isOneSidedHolder_potential.measurable H.rho_lt_one).exp,
    ruelleNormalizedWeight_pos (ψ := ψ) H.eigval_pos H.eigenfunc_pos, ?_, fun x ↦ ?_⟩
  · rw [show (fun y ↦ Real.log (ruelleNormalizedWeight T ψ lam h y)) = fun y ↦ (ψ y - Real.log lam)
        + ((-Real.log (h (oneSidedMarkovShift T y))) - (-Real.log (h y))) from
      funext (log_ruelleNormalizedWeight H.eigval_pos H.eigenfunc_pos)]
    exact ((H.isOneSidedHolder_potential.integrable H.rho_lt_one μ).sub (integrable_const _)).add
      ((integrable_of_abs_le (hh_m.log.neg.comp (measurable_oneSidedMarkovShift T)) fun _ ↦ hBu _
        ).sub (integrable_of_abs_le hh_m.log.neg hBu))
  · have h1 := sftBranchTransferOp_ruelleNormalizedWeight_eq (T := T) (ψ := ψ) (lam := lam)
      (fun y ↦ (H.eigenfunc_pos y).ne') (fun _ ↦ 1) x
    rw [normalizedTransferOp_one H.eigval_pos.ne' (fun y ↦ (H.eigenfunc_pos y).ne')
      H.sftTransferOp_eigenfunc x] at h1; simpa [sftBranchTransferOp_def] using h1

private lemma measureFreeEnergy_log_ruelleNormalizedWeight {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    measureFreeEnergy (oneSidedMarkovShift T)
        (fun y ↦ Real.log (ruelleNormalizedWeight T ψ lam h y)) μ =
      measureFreeEnergy (oneSidedMarkovShift T) ψ μ - sftTopologicalPressure T ψ := by
  obtain ⟨Bu, hBu⟩ := H.exists_abs_log_eigenfunc_le
  have hψ_int := H.isOneSidedHolder_potential.integrable H.rho_lt_one μ
  have hfe := measureFreeEnergy_add_coboundary_of_bounded hμ (ψ := fun y ↦ ψ y - Real.log lam)
    (u := fun y ↦ -Real.log (h y)) (hψ_int.sub (integrable_const _))
    (H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one).log.neg ⟨Bu, hBu⟩
  rw [show (fun y ↦ Real.log (ruelleNormalizedWeight T ψ lam h y)) = fun y ↦ (ψ y - Real.log lam) +
      ((-Real.log (h (oneSidedMarkovShift T y))) - (-Real.log (h y))) from
    funext (log_ruelleNormalizedWeight H.eigval_pos H.eigenfunc_pos), hfe, measureFreeEnergy_def,
    measureFreeEnergy_def, H.sftTopologicalPressure_eq_log_eigval,
    integral_sub hψ_int (integrable_const _), integral_const, probReal_univ, one_smul]; ring

/-- **One-sided variational upper bound** ((under standard Lean axioms) given
`IsRuelleGibbsEquilibrium`). -/
theorem measureFreeEnergy_le_sftTopologicalPressure {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    measureFreeEnergy (oneSidedMarkovShift T) ψ μ ≤ sftTopologicalPressure T ψ := by
  obtain ⟨hg_m, hg_pos, hlog_int, hsum⟩ := H.ruelleWeight_props μ
  linarith [measureFreeEnergy_log_nonpos hμ hg_m hg_pos hlog_int (.of_forall hsum),
    H.measureFreeEnergy_log_ruelleNormalizedWeight hμ]

/-- **Attainment of topological pressure at `ν`** ((under standard Lean axioms) given
`IsRuelleGibbsEquilibrium`). -/
theorem measureFreeEnergy_eq_sftTopologicalPressure :
    measureFreeEnergy (oneSidedMarkovShift T) ψ ν = sftTopologicalPressure T ψ := by
  classical
  have := H.isProbabilityMeasure_nu; have hν := H.measurePreserving_oneSidedMarkovShift_nu
  obtain ⟨hg_m, hg_pos, hlog_int, hsum⟩ := H.ruelleWeight_props ν
  suffices h0 : measureFreeEnergy (oneSidedMarkovShift T)
      (fun y ↦ Real.log (ruelleNormalizedWeight T ψ lam h y)) ν = 0 by
    linarith [H.measureFreeEnergy_log_ruelleNormalizedWeight hν]
  rw [measureFreeEnergy_log_eq_zero_iff hν hg_m hg_pos hlog_int (.of_forall hsum)]; intro a
  have hp_int : Integrable (branchWeight T (ruelleNormalizedWeight T ψ lam h) a) ν :=
    integrable_of_abs_le (B := 1) (measurable_branchWeight hg_m a) fun x ↦ by
      have hnn (b : ι) := branchWeight_nonneg (T := T) (fun y ↦ (hg_pos y).le) b x
      rw [abs_of_nonneg (hnn a), ← hsum x]
      exact Finset.single_le_sum (fun b _ ↦ hnn b) (Finset.mem_univ a)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := ν)
    (fun _ _ _ ↦ (integrable_branchCondProb hν a).integrableOn)
    (fun _ _ _ ↦ hp_int.integrableOn) fun s hs _ ↦ ?_
  let A := oneSidedAtomSet T a ∩ oneSidedMarkovShift T ⁻¹' s
  have hAm := (measurableSet_oneSidedAtomSet T a).inter (measurable_oneSidedMarkovShift T hs)
  have htr := H.integral_normalizedTransferOp_eq (φ := A.indicator (fun _ ↦ 1))
    (measurable_const.indicator hAm) ⟨1, fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]⟩
  have hLφ : normalizedTransferOp T ψ lam h (A.indicator (fun _ ↦ 1)) =
      s.indicator (branchWeight T (ruelleNormalizedWeight T ψ lam h) a) := funext fun x ↦ by
    rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne') _ x,
      sftBranchTransferOp_def, Finset.sum_eq_single a (fun b _ hba ↦ ?_) (by simp)]
    · by_cases hxD : x ∈ oneSidedBranchDomain T a
      · have hmem : oneSidedInverseBranch T a x ∈ oneSidedAtomSet T a := by
          rw [oneSidedInverseBranch_of_mem hxD, mem_oneSidedAtomSet_iff,
            oneSidedMarkovCons_val_zero]
        by_cases hxs : x ∈ s <;> simp [A, hmem, oneSidedMarkovShift_oneSidedInverseBranch hxD, hxs]
      · by_cases hxs : x ∈ s <;> simp [branchWeight_of_notMem hxD, hxs]
    · by_cases hxD : x ∈ oneSidedBranchDomain T b
      · simp [show oneSidedInverseBranch T b x ∉ A from fun hm ↦ hba <| by
          simpa [oneSidedInverseBranch_of_mem hxD] using mem_oneSidedAtomSet_iff.mp hm.1]
      · simp [branchWeight_of_notMem hxD]
  rw [hLφ, integral_indicator hs, integral_indicator hAm, setIntegral_const, smul_eq_mul,
    mul_one] at htr; rw [setIntegral_branchCondProb hν a hs, ← htr]

/-- **Quantitative one-sided Ruelle–Gibbs–Pinsker EKP inequality** ((under standard Lean axioms)
given
`IsRuelleGibbsEquilibrium`). -/
theorem exists_oneSided_ekp_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : OneSidedMarkovSpace T → ℝ), IsOneSidedHolder ρ f →
      ∀ (μ : Measure (OneSidedMarkovSpace T)), IsProbabilityMeasure μ →
        MeasurePreserving (oneSidedMarkovShift T) μ μ →
        |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ K * oneSidedHolderNorm ρ f *
          Real.sqrt (sftTopologicalPressure T ψ -
            measureFreeEnergy (oneSidedMarkovShift T) ψ μ) := by
  have := H.isProbabilityMeasure_m; have := H.isProbabilityMeasure_nu
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  obtain ⟨C, hC0, θ, ⟨hθ0, hθ1⟩, hgap⟩ := H.spectral_gap
  let g := ruelleNormalizedWeight T ψ lam h; let Lnorm := normalizedTransferOp T ψ lam h
  let Kgap := c₀⁻¹ * (C + 1) * max (oneSidedHolderNorm ρ h) 1; let Bop := Kgap / (1 - θ)
  have hBop_pos : 0 < Bop := div_pos (by positivity) (by linarith)
  refine ⟨Real.sqrt 2 * Bop, mul_pos (Real.sqrt_pos.mpr zero_lt_two) hBop_pos,
    fun f hf μ _ hμ ↦ ?_⟩
  obtain ⟨hg_m, hg_pos, hlog_int, hsum⟩ := H.ruelleWeight_props μ
  have hbr {φ : OneSidedMarkovSpace T → ℝ} {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (x) :
      |sftBranchTransferOp T g φ x| ≤ B := by
    rw [sftBranchTransferOp_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum x, one_mul])
    have hnn := branchWeight_nonneg (T := T) (fun y ↦ (hg_pos y).le) a x
    rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left (hB _) hnn
  have hLb (n : ℕ) (x) : |Lnorm^[n] f x| ≤ oneSidedSupNorm f := by
    induction n generalizing x with
    | zero => exact abs_apply_le_oneSidedSupNorm hf x
    | succ _ ih =>
      rw [Function.iterate_succ_apply']; dsimp only [Lnorm]
      rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne') _ x]
      exact hbr ih x
  have hpt (n : ℕ) (x) :
      |Lnorm^[n] f x - ∫ y, f y ∂ν| ≤ (Kgap * oneSidedHolderNorm ρ f) * θ ^ n := by
    let D (z) := lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] (h * f) z - (∫ y, (h * f) y ∂m) * h z
    have hiter (z) : lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] (h * f) z = h z * Lnorm^[n] f z := by
      dsimp only [Lnorm]; rw [normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne')]
      have hz := (H.eigenfunc_pos z).ne'; change _ = h z * (lam⁻¹ ^ n * (h z)⁻¹ *
        (sftTransferOp T ψ)^[n] (h * f) z); field_simp [hz]
    have hbdd : BddAbove (Set.range fun z ↦ |D z|) :=
      ⟨oneSidedSupNorm h * oneSidedSupNorm f + |∫ y, (h * f) y ∂m| * oneSidedSupNorm h, by
        rintro _ ⟨z, rfl⟩; dsimp only [D]; rw [hiter z]
        have hhz := abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc z
        exact (abs_sub _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul hhz (hLb n z)
          (abs_nonneg _) (oneSidedSupNorm_nonneg h)))
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hhz (abs_nonneg _))))⟩
    have hsup : |D x| ≤ (C + 1) * θ ^ n * oneSidedHolderNorm ρ (h * f) :=
      ((le_csSup hbdd ⟨x, rfl⟩).trans (le_add_of_nonneg_right
        (oneSidedHolderSeminorm_nonneg H.rho_pos D))).trans
        ((hgap (h * f) (H.isOneSidedHolder_eigenfunc.mul hf) n).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ0.le n))
          (oneSidedHolderNorm_nonneg H.rho_pos _)))
    have hid : Lnorm^[n] f x - ∫ y, f y ∂ν = (h x)⁻¹ * D x := by
      dsimp only [D]; rw [hiter x, H.integral_nu_eq]; have hx := (H.eigenfunc_pos x).ne'
      change _ = (h x)⁻¹ * (h x * Lnorm^[n] f x - (∫ y, h y * f y ∂m) * h x); field_simp [hx]
    have hmul := (oneSidedHolderNorm_mul_le H.isOneSidedHolder_eigenfunc hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left (oneSidedHolderNorm ρ h) 1)
        (oneSidedHolderNorm_nonneg H.rho_pos f))
    rw [hid, abs_mul, abs_of_pos (inv_pos.mpr (H.eigenfunc_pos x))]
    exact (mul_le_mul (inv_anti₀ hc₀ (hlo x)) hsup (abs_nonneg _) (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (by positivity))
        (by positivity)).trans_eq (by dsimp [Kgap]; ring)
  let u (x) : ℝ := ∑' n : ℕ, (Lnorm^[n] f x - ∫ y, f y ∂ν)
  have hmaj := (summable_geometric_of_lt_one hθ0.le hθ1).mul_left (Kgap * oneSidedHolderNorm ρ f)
  have hu_sum (x) : Summable fun n : ℕ ↦ Lnorm^[n] f x - ∫ y, f y ∂ν :=
    .of_norm_bounded hmaj fun n ↦ (Real.norm_eq_abs _).trans_le (hpt n x)
  have hu_bdd (x) : |u x| ≤ Bop * oneSidedHolderNorm ρ f :=
    ((Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm (hu_sum x).norm).trans
      ((hu_sum x).norm.tsum_le_tsum (fun n ↦ (Real.norm_eq_abs _).trans_le (hpt n x)) hmaj))
      ).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1]; dsimp [Bop]; ring)
  have hu_m : Measurable u := measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum
    (Finset.range N) fun n _ ↦ by
      have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
      rw [show Lnorm^[n] f = fun x ↦ lam⁻¹ ^ n * (h x)⁻¹ * (sftTransferOp T ψ)^[n]
          (fun y ↦ h y * f y) x from funext (normalizedTransferOp_iterate_eq (fun y ↦
          (H.eigenfunc_pos y).ne') n f)]
      exact ((measurable_const.mul hh_m.inv).mul (measurable_sftTransferOp_iterate
        (H.isOneSidedHolder_potential.measurable H.rho_lt_one)
        (hh_m.mul (hf.measurable H.rho_lt_one)) n)).sub measurable_const)
    (tendsto_pi_nhds.mpr fun x ↦ (hu_sum x).hasSum.tendsto_sum_nat)
  have hpois (x) : u x - sftBranchTransferOp T g u x = f x - ∫ y, f y ∂ν := by
    rw [sftBranchTransferOp_def,
      show (∑ a : ι, branchWeight T g a x * u (oneSidedInverseBranch T a x))
        = ∑' n : ℕ, (Lnorm^[n + 1] f x - ∫ y, f y ∂ν) by
      simp_rw [u, ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun a _ ↦ (hu_sum (oneSidedInverseBranch T a x)).mul_left _]
      refine tsum_congr fun n ↦ ?_; dsimp only [g]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum x, one_mul]
      rw [← sftBranchTransferOp_def, sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦
        (H.eigenfunc_pos y).ne')]
      exact congrArg (· - ∫ y, f y ∂ν) (congrFun (Function.iterate_succ_apply' Lnorm n f) x).symm]
    dsimp only [u]; rw [(hu_sum x).tsum_eq_zero_add, Function.iterate_zero_apply]; ring
  have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, u x ∂μ - ∫ x, sftBranchTransferOp T g u x ∂μ := by
    rw [← integral_sub (integrable_of_abs_le hu_m hu_bdd)
        (integrable_of_abs_le (measurable_sftBranchTransferOp hg_m hu_m) (hbr hu_bdd)),
      integral_congr_ae (.of_forall hpois), integral_sub (hf.integrable H.rho_lt_one μ)
      (integrable_const _), integral_const, probReal_univ, one_smul]
  have hp := abs_integral_sub_sftBranchTransferOp_le hμ hg_m hg_pos hlog_int (.of_forall hsum) hu_m
    (mul_nonneg hBop_pos.le (oneSidedHolderNorm_nonneg H.rho_pos f)) hu_bdd
  rw [H.measureFreeEnergy_log_ruelleNormalizedWeight hμ, neg_sub, Real.sqrt_mul zero_le_two] at hp
  rw [hdiff]; exact hp.trans_eq (by ring)

/-- **Under standard Lean axioms, equilibrium uniqueness**: any `oneSidedMarkovShift T`-invariant
probability measure
attaining `sftTopologicalPressure T ψ` equals the Gibbs measure `ν`. -/
theorem eq_of_measureFreeEnergy_eq_sftTopologicalPressure {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hfe : measureFreeEnergy (oneSidedMarkovShift T) ψ μ = sftTopologicalPressure T ψ) : μ = ν := by
  have := H.isProbabilityMeasure_nu; obtain ⟨_, _, hekp⟩ := H.exists_oneSided_ekp_bound
  refine ext_of_generate_finite _ generateFrom_oneSidedCylinders
    (isPiSystem_oneSidedCylinders T) (fun _ ⟨_, w, hs⟩ ↦ ?_) (by simp)
  subst hs; have hS := measurableSet_oneSidedCylinder T w
  have hb := hekp ((oneSidedCylinder T w).indicator (fun _ ↦ 1))
    (isOneSidedHolder_indicator_cylinder H.rho_pos w) μ ‹_› hμ
  rw [hfe, sub_self, Real.sqrt_zero, mul_zero, abs_nonpos_iff, sub_eq_zero,
    integral_indicator_const _ hS, integral_indicator_const _ hS, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one, Measure.real_def, Measure.real_def] at hb
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hb
end IsRuelleGibbsEquilibrium
end RuelleGibbsStandardAxioms

/-! ### Base-Case (under standard Lean axioms) Witnesses and Primitivity-Sharpness Counterexample -/

section BaseCasesAndSharpness

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private noncomputable abbrev unifFinTwo : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

private lemma isProb_unifFinTwo : IsProbabilityMeasure unifFinTwo :=
  ⟨by simp [unifFinTwo, ENNReal.inv_two_add_inv_two]⟩

private abbrev mkFull2 (ω : ℤ → Fin 2) : TwoSidedMarkovSpace (FullRel (Fin 2)) :=
  ⟨ω, fun _ ↦ trivial⟩

private lemma measurable_mkFull2 : Measurable mkFull2 := .subtype_mk measurable_id

private abbrev consFull2 (a : Fin 2) (x : OneSidedMarkovSpace (FullRel (Fin 2))) :=
  oneSidedMarkovCons a x trivial

/-- **Base case 1 (singleton full shift)**: `FullRel (Fin 1)` satisfies `IsRuelleGibbsEquilibrium`
under standard Lean axioms for every $\rho \in (0, 1)$ and $\rho$-Hölder potential $\psi$. -/
theorem exists_isRuelleGibbsEquilibrium_fin_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace (FullRel (Fin 1)) → ℝ} (hψ : IsOneSidedHolder ρ ψ) :
    ∃ (lam : ℝ) (h : OneSidedMarkovSpace (FullRel (Fin 1)) → ℝ)
      (m ν : Measure (OneSidedMarkovSpace (FullRel (Fin 1))))
      (νHat : Measure (TwoSidedMarkovSpace (FullRel (Fin 1)))),
      IsRuelleGibbsEquilibrium (FullRel (Fin 1)) ρ ψ lam h m ν νHat := by
  let x₀ := constOneSidedFull (0 : Fin 1); let ω₀ := constTwoSidedFull (0 : Fin 1)
  have hx (x) : x = x₀ := Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)
  have hω (ω) : ω = ω₀ := Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)
  have hL (f : OneSidedMarkovSpace (FullRel (Fin 1)) → ℝ) (x) :
      sftTransferOp (FullRel (Fin 1)) ψ f x = Real.exp (ψ x₀) * f x₀ := by
    rw [sftTransferOp_apply, sftBranchTransferOp_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, branchWeight_of_mem (show x ∈ oneSidedBranchDomain _ 0 from trivial),
      hx (oneSidedInverseBranch _ 0 x)]
  have hL_iter (n : ℕ) (g : OneSidedMarkovSpace (FullRel (Fin 1)) → ℝ) (x) :
      (sftTransferOp (FullRel (Fin 1)) ψ)^[n] g x = Real.exp (ψ x₀) ^ n * g x₀ := by
    induction n generalizing x with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul, hx x]
    | succ _ ih => rw [Function.iterate_succ_apply', hL, ih x₀, pow_succ]; ring
  refine ⟨Real.exp (ψ x₀), fun _ ↦ 1, Measure.dirac x₀, Measure.dirac x₀, Measure.dirac ω₀,
    hρ0, hρ1, hψ, Real.exp_pos _, isOneSidedHolder_const hρ0 1, fun _ ↦ zero_lt_one, inferInstance,
    by simp, fun _ ↦ by simp [hL], fun _ _ _ ↦ by simp [hL],
    ⟨0, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun g _ n ↦ by
      rw [show (fun x ↦ (Real.exp (ψ x₀))⁻¹ ^ n * (sftTransferOp (FullRel (Fin 1)) ψ)^[n] g x -
          (∫ y, g y ∂Measure.dirac x₀) * 1) = 0 from funext fun _ ↦ by simp [hL_iter],
        oneSidedHolderNorm_zero]; simp⟩, by simp, inferInstance,
    ⟨measurable_twoSidedMarkovShift _, by
      rw [Measure.map_dirac' (measurable_twoSidedMarkovShift _), hω (twoSidedMarkovShift _ ω₀)]⟩,
    by rw [Measure.map_dirac' (measurable_twoSidedToOneSided _), hx (twoSidedToOneSided _ ω₀)]⟩

/-- Uniform $(1/2, 1/2)$-Bernoulli product probability measure on
`TwoSidedMarkovSpace (FullRel (Fin 2))`. -/
noncomputable def bernoulliTwoSidedFinTwo : Measure (TwoSidedMarkovSpace (FullRel (Fin 2))) :=
  (Measure.infinitePi fun _ : ℤ ↦ (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)).map
    fun ω : ℤ → Fin 2 ↦ ⟨ω, fun _ ↦ trivial⟩

lemma bernoulliTwoSidedFinTwo_def : bernoulliTwoSidedFinTwo =
    (Measure.infinitePi fun _ : ℤ ↦ (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)
      ).map fun ω : ℤ → Fin 2 ↦ ⟨ω, fun _ ↦ trivial⟩ := by rfl

/-- Uniform $(1/2, 1/2)$-Bernoulli probability measure on `OneSidedMarkovSpace (FullRel (Fin 2))`,
defined as the natural one-sided projection of `bernoulliTwoSidedFinTwo`. -/
noncomputable def bernoulliOneSidedFinTwo : Measure (OneSidedMarkovSpace (FullRel (Fin 2))) :=
  bernoulliTwoSidedFinTwo.map (twoSidedToOneSided (FullRel (Fin 2)))

lemma bernoulliOneSidedFinTwo_def : bernoulliOneSidedFinTwo =
    bernoulliTwoSidedFinTwo.map (twoSidedToOneSided (FullRel (Fin 2))) := by rfl

/-- `Dynamics.bernoulliTwoSidedFinTwo` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliTwoSidedFinTwo :
    IsProbabilityMeasure bernoulliTwoSidedFinTwo := by
  have : ∀ _ : ℤ, IsProbabilityMeasure unifFinTwo := fun _ ↦ isProb_unifFinTwo
  exact ⟨by rw [bernoulliTwoSidedFinTwo_def, Measure.map_apply measurable_mkFull2 .univ,
    Set.preimage_univ, measure_univ]⟩

/-- `Dynamics.bernoulliOneSidedFinTwo` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliOneSidedFinTwo :
    IsProbabilityMeasure bernoulliOneSidedFinTwo :=
  ⟨by rw [bernoulliOneSidedFinTwo_def, Measure.map_apply (measurable_twoSidedToOneSided _) .univ,
    Set.preimage_univ, measure_univ]⟩

private lemma bernoulliOneSidedFinTwo_cylinder (n : ℕ) (w : Fin n → Fin 2) :
    bernoulliOneSidedFinTwo (oneSidedCylinder (FullRel (Fin 2)) w) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  let IZ : Finset ℤ := (Finset.range n).map ⟨Nat.cast, Nat.cast_injective⟩
  have hsing (c : Fin 2) : unifFinTwo {c} = (2 : ℝ≥0∞)⁻¹ := by fin_cases c <;> simp [unifFinTwo]
  rw [bernoulliOneSidedFinTwo_def, Measure.map_apply (measurable_twoSidedToOneSided _)
      (measurableSet_oneSidedCylinder _ w), bernoulliTwoSidedFinTwo_def,
    Measure.map_apply measurable_mkFull2 ((measurable_twoSidedToOneSided _)
      (measurableSet_oneSidedCylinder _ w)),
    show mkFull2 ⁻¹' (twoSidedToOneSided (FullRel (Fin 2)) ⁻¹'
        oneSidedCylinder (FullRel (Fin 2)) w) =
      (IZ : Set ℤ).pi fun z ↦ {if hz : z.toNat < n then w ⟨z.toNat, hz⟩ else 0} by
      ext ω; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, twoSidedToOneSided_val_apply,
        Set.mem_pi, Finset.mem_coe, IZ, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk, Set.mem_singleton_iff]
      exact ⟨fun h z ⟨k, hk, hkz⟩ ↦ by subst hkz; simpa [hk] using h ⟨k, hk⟩,
        fun h j ↦ by simpa [j.isLt] using h (j.val : ℤ) ⟨j.val, j.isLt, rfl⟩⟩,
    @Measure.infinitePi_pi _ _ _ (fun _ : ℤ ↦ unifFinTwo) (fun _ ↦ isProb_unifFinTwo) IZ
      _ (fun _ _ ↦ measurableSet_singleton _),
    Finset.prod_congr rfl fun k _ ↦ hsing _, Finset.prod_const, Finset.card_map, Finset.card_range]

private lemma measurePreserving_bernoulliTwoSidedFinTwo :
    MeasurePreserving ⇑(twoSidedMarkovShift (FullRel (Fin 2)))
      bernoulliTwoSidedFinTwo bernoulliTwoSidedFinTwo := by
  refine ⟨measurable_twoSidedMarkovShift _, ?_⟩; let e : ℤ ≃ ℤ := Equiv.subRight 1
  have hcomm : ⇑(twoSidedMarkovShift (FullRel (Fin 2))) ∘ mkFull2 =
      mkFull2 ∘ MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Fin 2) e := funext fun ω ↦ Subtype.ext <|
    funext fun z ↦ by simp [mkFull2, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [bernoulliTwoSidedFinTwo_def, Measure.map_map (measurable_twoSidedMarkovShift _)
      measurable_mkFull2, hcomm, ← Measure.map_map measurable_mkFull2
      (MeasurableEquiv.measurable _)]
  exact congrArg (·.map mkFull2) (@Measure.infinitePi_map_piCongrLeft _ _ _
    (fun _ : ℤ ↦ unifFinTwo) (fun _ ↦ isProb_unifFinTwo) _ e)

private lemma sftTransferOp_zero_fullFin2 (f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ) (x) :
    sftTransferOp (FullRel (Fin 2)) 0 f x = f (consFull2 0 x) + f (consFull2 1 x) := by
  rw [sftTransferOp_apply, sftBranchTransferOp_def, Fin.sum_univ_two]
  simp [oneSidedInverseBranch_of_mem (show x ∈ oneSidedBranchDomain (FullRel (Fin 2)) _ from
    trivial)]

private lemma integral_sftTransferOp_bernoulliOneSidedFinTwo
    {f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ} (hf : Measurable f)
    (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    ∫ x, sftTransferOp (FullRel (Fin 2)) 0 f x ∂bernoulliOneSidedFinTwo =
      2 * ∫ x, f x ∂bernoulliOneSidedFinTwo := by
  obtain ⟨B, hB⟩ := hbdd; let c := consFull2; let μ := bernoulliOneSidedFinTwo
  have hc_m (a : Fin 2) : Measurable (c a) := .subtype_mk (Measurable.of_eval fun n ↦ by
    cases n with
    | zero => exact measurable_const
    | succ k => exact measurable_val_apply_oneSided _ k)
  let lhs := (2 : ℝ≥0∞)⁻¹ • (μ.map (c 0) + μ.map (c 1))
  have hlhs : lhs Set.univ = 1 := by
    simp [lhs, μ, Measure.map_apply (hc_m 0) .univ, Measure.map_apply (hc_m 1) .univ,
      ENNReal.inv_two_add_inv_two]
  have hdyad : lhs = μ := by
    have : IsFiniteMeasure lhs := ⟨hlhs ▸ ENNReal.one_lt_top⟩
    refine ext_of_generate_finite _ generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders _) (fun _ ⟨n, w, hs⟩ ↦ ?_) (by rw [hlhs, measure_univ])
    subst hs; have hS := measurableSet_oneSidedCylinder (FullRel (Fin 2)) w
    simp only [lhs, smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul,
      Measure.map_apply (hc_m 0) hS, Measure.map_apply (hc_m 1) hS]
    cases n with
    | zero =>
      rw [show oneSidedCylinder (FullRel (Fin 2)) w = Set.univ by ext x; simp]
      simp [μ, mul_add, ENNReal.inv_two_add_inv_two]
    | succ k =>
      have hpre (a : Fin 2) : c a ⁻¹' oneSidedCylinder (FullRel (Fin 2)) w =
          if w 0 = a then oneSidedCylinder (FullRel (Fin 2)) (Fin.tail w) else ∅ := by
        by_cases hwa : w 0 = a
        · rw [ite_eq_left hwa]; ext x; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff]
          exact ⟨fun hx j ↦ hx j.succ, fun hx j ↦ Fin.cases hwa.symm hx j⟩
        · rw [ite_eq_right hwa]; ext x; exact ⟨fun hx ↦ hwa (hx 0).symm, False.elim⟩
      rw [hpre 0, hpre 1, bernoulliOneSidedFinTwo_cylinder]
      rcases fin_two_cases (w 0) with hw | hw <;>
        simp [hw, μ, bernoulliOneSidedFinTwo_cylinder, pow_succ']
  have hint (a : Fin 2) : Integrable (fun x ↦ f (c a x)) μ :=
    integrable_of_abs_le (hf.comp (hc_m a)) fun _ ↦ hB _
  have h1 : ∫ x, f x ∂μ = (2 : ℝ)⁻¹ * (∫ x, f (c 0 x) ∂μ + ∫ x, f (c 1 x) ∂μ) := by
    conv_lhs => rw [← hdyad]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
      integral_add_measure
        ((integrable_map_measure hf.aestronglyMeasurable (hc_m 0).aemeasurable).mpr (hint 0))
        ((integrable_map_measure hf.aestronglyMeasurable (hc_m 1).aemeasurable).mpr (hint 1)),
      integral_map (hc_m 0).aemeasurable hf.aestronglyMeasurable,
      integral_map (hc_m 1).aemeasurable hf.aestronglyMeasurable]
  rw [show sftTransferOp (FullRel (Fin 2)) 0 f = fun x ↦ f (c 0 x) + f (c 1 x) from
    funext (sftTransferOp_zero_fullFin2 f), integral_add (hint 0) (hint 1), h1]; ring

/-- **Base case 2 (binary Bernoulli shift)**: on `FullRel (Fin 2)` at zero potential, the uniform
Bernoulli measures satisfy `IsRuelleGibbsEquilibrium` under standard Lean axioms for every $\rho
\in (0, 1)$. -/
theorem isRuelleGibbsEquilibrium_bernoulli_fin_two {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsRuelleGibbsEquilibrium (FullRel (Fin 2)) ρ 0 2 (fun _ ↦ 1)
      bernoulliOneSidedFinTwo bernoulliOneSidedFinTwo bernoulliTwoSidedFinTwo := by
  refine ⟨hρ0, hρ1, isOneSidedHolder_zero hρ0, zero_lt_two, isOneSidedHolder_const hρ0 1,
    fun _ ↦ zero_lt_one, inferInstance, by simp,
    fun _ ↦ by rw [sftTransferOp_zero_fullFin2]; norm_num,
    fun _ hf hbdd ↦ integral_sftTransferOp_bernoulliOneSidedFinTwo hf hbdd,
    ⟨2, zero_le_two, ρ, ⟨hρ0, hρ1⟩, fun g hg n ↦ ?_⟩, by simp, inferInstance,
    measurePreserving_bernoulliTwoSidedFinTwo, rfl⟩
  let c := consFull2; let μ := bernoulliOneSidedFinTwo
  let A (k : ℕ) (x) : ℝ := (2 : ℝ)⁻¹ ^ k * (sftTransferOp (FullRel (Fin 2)) 0)^[k] g x
  have hAs (k : ℕ) (x) : A (k + 1) x = (2 : ℝ)⁻¹ * (A k (c 0 x) + A k (c 1 x)) := by
    dsimp only [A]; rw [Function.iterate_succ_apply', sftTransferOp_zero_fullFin2, pow_succ]; ring
  have hosc (m k : ℕ) {x y} (hxy : OneSidedAgreesUpTo k x y) :
      |A m x - A m y| ≤ oneSidedHolderSeminorm ρ g * ρ ^ (k + m) := by
    induction m generalizing k x y with
    | zero => simpa [A] using abs_sub_le_oneSidedHolderSeminorm_mul_pow hg hxy
    | succ r ih =>
      have hc (a : Fin 2) : OneSidedAgreesUpTo (k + 1) (c a x) (c a y) :=
        fun j hj ↦ by cases j with | zero => rfl | succ i => exact hxy i (by omega)
      have h0 := ih (k + 1) (hc 0); have h1 := ih (k + 1) (hc 1)
      rw [show k + 1 + r = k + (r + 1) by omega] at h0 h1
      rw [hAs, hAs, show (2 : ℝ)⁻¹ * (A r (c 0 x) + A r (c 1 x)) -
          (2 : ℝ)⁻¹ * (A r (c 0 y) + A r (c 1 y)) =
          (2 : ℝ)⁻¹ * ((A r (c 0 x) - A r (c 0 y)) + (A r (c 1 x) - A r (c 1 y))) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith [abs_add_le (A r (c 0 x) - A r (c 0 y)) (A r (c 1 x) - A r (c 1 y))]
  have hAb (m : ℕ) (x) : |A m x| ≤ oneSidedSupNorm g := by
    induction m generalizing x with
    | zero => simpa [A] using abs_apply_le_oneSidedSupNorm hg x
    | succ r ih =>
      rw [hAs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith [abs_add_le (A r (c 0 x)) (A r (c 1 x)), ih (c 0 x), ih (c 1 x)]
  have hAm (m : ℕ) : Measurable (A m) :=
    measurable_const.mul (measurable_sftTransferOp_iterate measurable_const (hg.measurable hρ1) m)
  have hAi (m : ℕ) : ∫ y, A m y ∂μ = ∫ y, g y ∂μ := by
    induction m with
    | zero => simp [A]
    | succ r ih =>
      rw [show A (r + 1) = fun x ↦ (2 : ℝ)⁻¹ * sftTransferOp (FullRel (Fin 2)) 0 (A r) x from
          funext fun x ↦ by rw [hAs, sftTransferOp_zero_fullFin2], integral_const_mul,
        integral_sftTransferOp_bernoulliOneSidedFinTwo (hAm r) ⟨_, hAb r⟩,
        inv_mul_cancel_left₀ two_ne_zero, ih]
  have hAint : Integrable (A n) μ := integrable_of_abs_le (hAm n) (hAb n)
  let E x := A n x - (∫ y, g y ∂μ) * 1
  have hnn := mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 g) (pow_nonneg hρ0.le n)
  have hsup : oneSidedSupNorm E ≤ oneSidedHolderSeminorm ρ g * ρ ^ n :=
    Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ by
      dsimp only [E]; rw [mul_one, ← hAi n, show A n x - ∫ y, A n y ∂μ = ∫ y, (A n x - A n y) ∂μ by
        rw [integral_sub (integrable_const _) hAint, integral_const, probReal_univ, one_smul]]
      exact abs_integral_le_integral_abs.trans <|
        (integral_mono (show Integrable (fun y ↦ |A n x - A n y|) μ from
          ((integrable_const _).sub hAint).abs) (integrable_const _) fun y ↦ by
          simpa only [zero_add] using hosc n 0 (x := x) (y := y)
            (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))).trans_eq (by simp)) hnn
  have hsemi : oneSidedHolderSeminorm ρ E ≤ oneSidedHolderSeminorm ρ g * ρ ^ n :=
    Real.sSup_le (fun _ ⟨k, hr⟩ ↦ hr ▸ (div_le_iff₀ (pow_pos hρ0 k)).mpr (Real.sSup_le
      (fun _ ⟨x, y, hxy, hxyr⟩ ↦ hxyr ▸ by
        dsimp only [E]; rw [sub_sub_sub_cancel_right]
        exact (hosc n k hxy).trans_eq (by rw [pow_add]; ring))
      (by positivity [oneSidedHolderSeminorm_nonneg hρ0 g]))) hnn
  rw [oneSidedHolderNorm_def, oneSidedHolderNorm_def]
  change oneSidedSupNorm E + oneSidedHolderSeminorm ρ E ≤ _
  nlinarith [oneSidedSupNorm_nonneg g, pow_nonneg hρ0.le n]

/-- Zero-potential topological pressure `P_{FullRel (Fin 2)}(0) = log 2` (in Lean with standard
axioms). -/
theorem sftTopologicalPressure_fullRel_fin_two_zero :
    sftTopologicalPressure (FullRel (Fin 2)) 0 = Real.log 2 :=
  (isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num)
    (by norm_num)).sftTopologicalPressure_eq_log_eigval

/-- Positive Kolmogorov–Sinai entropy `h_ν(σ^+) = log 2` for `bernoulliOneSidedFinTwo`. -/
theorem kolmogorovSinaiEntropy_bernoulli_fin_two :
    MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift (FullRel (Fin 2)))
      bernoulliOneSidedFinTwo = ENNReal.ofReal (Real.log 2) := by
  have hRG := isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
  have hfe := hRG.measureFreeEnergy_eq_sftTopologicalPressure
  rw [measureFreeEnergy_zero, sftTopologicalPressure_fullRel_fin_two_zero] at hfe
  rw [← hfe, ENNReal.ofReal_toReal (kolmogorovSinaiEntropy_oneSidedMarkovShift_lt_top
    hRG.measurePreserving_oneSidedMarkovShift_nu).ne]

/-- Concrete (under standard Lean axioms) quantitative EKP bound around `bernoulliOneSidedFinTwo`.
-/
theorem exists_ekp_bound_bernoulli_fin_two {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ), IsOneSidedHolder ρ f →
      ∀ (μ : Measure (OneSidedMarkovSpace (FullRel (Fin 2)))), IsProbabilityMeasure μ →
        MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2))) μ μ →
        |∫ x, f x ∂μ - ∫ x, f x ∂bernoulliOneSidedFinTwo| ≤ K * oneSidedHolderNorm ρ f *
          Real.sqrt (Real.log 2 - (MeasureTheory.kolmogorovSinaiEntropy
            (oneSidedMarkovShift (FullRel (Fin 2))) μ).toReal) := by
  obtain ⟨K, hK, hekp⟩ :=
    (isRuelleGibbsEquilibrium_bernoulli_fin_two hρ0 hρ1).exists_oneSided_ekp_bound
  exact ⟨K, hK, fun f hf μ hprob hmp ↦ by
    simpa [sftTopologicalPressure_fullRel_fin_two_zero, measureFreeEnergy_zero] using
      hekp f hf μ hprob hmp⟩

/-- **Primitivity-sharpness counterexample** (under standard Lean axioms): the non-primitive
period-$2$ shift
`SwapRel` admits no `IsRuelleGibbsEquilibrium` at zero potential for any $\rho$. -/
theorem not_exists_isRuelleGibbsEquilibrium_swapRel (ρ : ℝ) :
    ¬ ∃ (lam : ℝ) (h : OneSidedMarkovSpace SwapRel → ℝ)
      (m ν : Measure (OneSidedMarkovSpace SwapRel)) (νHat : Measure (TwoSidedMarkovSpace SwapRel)),
      IsRuelleGibbsEquilibrium SwapRel ρ 0 lam h m ν νHat := by
  rintro ⟨lam, h, m, ν, νHat, hRG⟩
  let x₀ : OneSidedMarkovSpace SwapRel := ⟨fun n ↦ if Even n then 0 else 1, fun n ↦ by
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]⟩
  let x₁ : OneSidedMarkovSpace SwapRel := ⟨fun n ↦ if Even n then 1 else 0, fun n ↦ by
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]⟩
  have htwo (x : OneSidedMarkovSpace SwapRel) : x = x₀ ∨ x = x₁ := by
    have hstep (a : Fin 2) (h0 : x.val 0 = a) : ∀ n, x.val n = if Even n then a else 1 - a :=
        fun n ↦ by
      induction n with
      | zero => simpa using h0
      | succ k ih =>
        have hne : x.val k ≠ x.val (k + 1) := (swapRel_iff _ _).mp (x.property k); rw [ih] at hne
        rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases (x.val (k +
            1)) with hxk | hxk
          <;> by_cases hk : Even k <;> simp [hk, hxk, Nat.even_add_one] at hne ⊢
    rcases fin_two_cases (x.val 0) with h0 | h0
    · exact Or.inl (Subtype.ext (funext fun n ↦ by simpa [x₀] using hstep 0 h0 n))
    · exact Or.inr (Subtype.ext (funext fun n ↦ by simpa [x₁] using hstep 1 h0 n))
  have hL0 (f : OneSidedMarkovSpace SwapRel → ℝ) : sftTransferOp SwapRel 0 f x₀ = f x₁ := by
    have h0 : x₀ ∉ oneSidedBranchDomain SwapRel 0 := by simp [oneSidedBranchDomain_def, x₀]
    have h1 : x₀ ∈ oneSidedBranchDomain SwapRel 1 := by simp [oneSidedBranchDomain_def, x₀]
    rw [sftTransferOp_apply, sftBranchTransferOp_def, Fin.sum_univ_two, branchWeight_of_notMem h0,
      zero_mul, zero_add, branchWeight_of_mem h1, Pi.zero_apply, Real.exp_zero, one_mul,
      (htwo (oneSidedInverseBranch SwapRel 1 x₀)).resolve_left fun heq ↦ by
        have hc := congrFun (congrArg Subtype.val heq) 0
        rw [oneSidedInverseBranch_of_mem h1, oneSidedMarkovCons_val_zero] at hc; simp [x₀] at hc]
  have hL1 (f : OneSidedMarkovSpace SwapRel → ℝ) : sftTransferOp SwapRel 0 f x₁ = f x₀ := by
    have h0 : x₁ ∈ oneSidedBranchDomain SwapRel 0 := by simp [oneSidedBranchDomain_def, x₁]
    have h1 : x₁ ∉ oneSidedBranchDomain SwapRel 1 := by simp [oneSidedBranchDomain_def, x₁]
    rw [sftTransferOp_apply, sftBranchTransferOp_def, Fin.sum_univ_two, branchWeight_of_notMem h1,
      zero_mul, add_zero, branchWeight_of_mem h0, Pi.zero_apply, Real.exp_zero, one_mul,
      (htwo (oneSidedInverseBranch SwapRel 0 x₁)).resolve_right fun heq ↦ by
        have hc := congrFun (congrArg Subtype.val heq) 0
        rw [oneSidedInverseBranch_of_mem h0, oneSidedMarkovCons_val_zero] at hc; simp [x₁] at hc]
  have hlam1 : lam = 1 := by
    have he0 := hRG.sftTransferOp_eigenfunc x₀; rw [hL0] at he0
    have he1 := hRG.sftTransferOp_eigenfunc x₁; rw [hL1] at he1
    nlinarith [hRG.eigval_pos, mul_right_cancel₀ (hRG.eigenfunc_pos x₀).ne'
      (show lam ^ 2 * h x₀ = 1 * h x₀ by rw [sq, mul_assoc, ← he0, ← he1, one_mul])]
  let g : OneSidedMarkovSpace SwapRel → ℝ :=
    (oneSidedCylinder SwapRel (fun _ : Fin 1 ↦ (0 : Fin 2))).indicator (fun _ ↦ 1)
  have hg : IsOneSidedHolder ρ g := isOneSidedHolder_indicator_cylinder hRG.rho_pos _
  have hiter (n : ℕ) : ((sftTransferOp SwapRel 0)^[n] g x₀ = if Even n then 1 else 0) ∧
      ((sftTransferOp SwapRel 0)^[n] g x₁ = if Even n then 0 else 1) := by
    induction n with
    | zero => simp [g, x₀, x₁]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hL0, hL1, ih.1, ih.2]
      by_cases hk : Even k <;> simp [hk, Nat.even_add_one]
  obtain ⟨C, _, θ, ⟨hθ0, hθ1⟩, hgap⟩ := hRG.spectral_gap; let c := (∫ y, g y ∂m) * h x₀
  have hpt (n : ℕ) : |(sftTransferOp SwapRel 0)^[n] g x₀ - c| ≤
      C * θ ^ n * oneSidedHolderNorm ρ g := by
    let F x := |lam⁻¹ ^ n * (sftTransferOp SwapRel 0)^[n] g x - (∫ y, g y ∂m) * h x|
    have hbdd : BddAbove (Set.range F) := ((Set.finite_singleton (F x₁)).insert (F x₀)).subset (by
      rintro _ ⟨x, rfl⟩; rcases htwo x with rfl | rfl <;> simp) |>.bddAbove
    simpa [hlam1, c, F] using ((le_csSup hbdd ⟨x₀, rfl⟩).trans
      (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg hRG.rho_pos _))).trans (hgap g hg n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (by
    simpa using (tendsto_const_nhds (x := C).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1)
      ).mul_const (oneSidedHolderNorm ρ g) :
    Tendsto (fun n : ℕ ↦ C * θ ^ n * oneSidedHolderNorm ρ g) atTop (𝓝 0))).2 (1 / 2) (by norm_num))
  have he := (hpt (2 * N)).trans_lt (hN (2 * N) (by omega))
  have ho := (hpt (2 * N + 1)).trans_lt (hN (2 * N + 1) (by omega))
  rw [(hiter (2 * N)).1, ite_eq_left (even_two_mul N)] at he
  rw [(hiter (2 * N + 1)).1, ite_eq_right (by rw [Nat.even_add_one, not_not]; exact even_two_mul N),
    zero_sub, abs_neg] at ho
  linarith [show (1 : ℝ) ≤ |1 - c| + |c| by simpa [sub_add_cancel] using abs_add_le (1 - c) c]

end BaseCasesAndSharpness

/-! ### Pillar 1: Ruelle–Perron–Frobenius Theorem and Standard Symbolic Corollaries -/

section RuellePerronFrobeniusMegatheorem
/-- **Ruelle–Perron–Frobenius Theorem for Primitive Topological Markov Shifts**
(Ruelle; Bowen): every one-sided $\rho$-Hölder potential $\psi$ ($\rho \in (0, 1)$) on a
primitive finite-alphabet shift of finite type admits a positive leading eigenvalue $\lambda$,
positive $\rho$-Hölder eigenfunction $h$, eigenmeasure $m$, one-sided Gibbs equilibrium measure
$\nu = h\,m$, and natural two-sided lift $\hat{\nu}$ satisfying `IsRuelleGibbsEquilibrium`. -/
theorem ruelle_perronFrobenius_gibbs_of_isPrimitive.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) :
    ∃ (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ)
      (m ν : Measure (OneSidedMarkovSpace T)) (νHat : Measure (TwoSidedMarkovSpace T)),
      IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat := by
  have hiter : ∀ (n : ℕ) (φ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T),
      (sftTransferOp T ψ)^[n] φ x =
        (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[n] φ x := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro φ x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sftTransferOp_apply,
        show (sftTransferOp T ψ)^[k] φ =
          (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] φ from funext (ih φ)]
  obtain ⟨lam, h, m, ν, νHat, hlam, hh_hol, hh_pos, hm_prob, hm_h, hLh, hm_eig,
    ⟨C, hC, θ, hθ, hgap⟩, hν_eq, hνHat_prob, hνHat_mp, hνHat_map⟩ :=
    ruelle_perronFrobenius_branch_exists hprim hρ0 hρ1 hψ
  refine ⟨lam, h, m, ν, νHat, hρ0, hρ1, hψ, hlam, hh_hol, hh_pos, hm_prob, hm_h,
    fun x ↦ by rw [sftTransferOp_apply]; exact hLh x,
    fun f hf hB ↦ by simp_rw [sftTransferOp_apply]; exact hm_eig f hf hB,
    ⟨C, hC, θ, hθ, fun g hg n ↦ by simp_rw [hiter n g]; exact hgap g hg n⟩,
    hν_eq, hνHat_prob, hνHat_mp, hνHat_map⟩
end RuellePerronFrobeniusMegatheorem

private lemma isProb_map_twoSidedToOneSided {ι : Type*} [MeasurableSpace ι] {T : ι → ι → Prop}
    (μHat : Measure (TwoSidedMarkovSpace T)) [IsProbabilityMeasure μHat] :
    IsProbabilityMeasure (μHat.map (twoSidedToOneSided T)) :=
  ⟨by rw [Measure.map_apply (measurable_twoSidedToOneSided T) .univ, Set.preimage_univ,
    measure_univ]⟩

private lemma sqrt_lt_one_of_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : Real.sqrt ρ < 1 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1

private lemma eq_nuHat_of_twoSided_freeEnergy {ι : Type*} [Fintype ι]
    [TopologicalSpace ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible}
    {ρ lam : ℝ} (hρ1 : ρ < 1) {ψHat : TwoSidedMarkovSpace T → ℝ} (hψ : IsTwoSidedHolder ρ ψHat)
    {h : OneSidedMarkovSpace T → ℝ} {m ν : Measure (OneSidedMarkovSpace T)}
    {νHat μHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure μHat]
    (hRG : IsRuelleGibbsEquilibrium T (Real.sqrt ρ) (sinaiOneSided hirr ψHat) lam h m ν νHat)
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat)
    (hfe : measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat =
      sftTopologicalPressure T (sinaiOneSided hirr ψHat)) : μHat = νHat := by
  have := hRG.isProbabilityMeasure_nuHat; have := isProb_map_twoSidedToOneSided μHat
  rw [measureFreeEnergy_twoSided_eq_oneSided_sinai hirr hρ1 hψ hμ] at hfe
  exact eq_of_map_twoSidedToOneSided_eq hμ hRG.measurePreserving_nuHat
    ((hRG.eq_of_measureFreeEnergy_eq_sftTopologicalPressure
      (measurePreserving_map_twoSidedToOneSided hμ) hfe).trans
        hRG.map_twoSidedToOneSided_nuHat.symm)

section SymbolicMegatheoremCorollaries
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
include hprim hρ0 hρ1

/-- **One-sided variational upper bound** for primitive shifts of finite type. -/
theorem measureFreeEnergy_oneSided_le_sftTopologicalPressure
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    measureFreeEnergy (oneSidedMarkovShift T) ψ μ ≤ sftTopologicalPressure T ψ := by
  obtain ⟨_, _, _, _, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
  exact hRG.measureFreeEnergy_le_sftTopologicalPressure hμ

/-- **Existence and uniqueness of the one-sided equilibrium state** for primitive SFTs. -/
theorem existsUnique_oneSided_equilibrium
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) :
    ∃! ν : Measure (OneSidedMarkovSpace T),
      IsProbabilityMeasure ν ∧ MeasurePreserving (oneSidedMarkovShift T) ν ν ∧
        measureFreeEnergy (oneSidedMarkovShift T) ψ ν = sftTopologicalPressure T ψ := by
  obtain ⟨_, _, _, ν, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
  exact ⟨ν, ⟨hRG.isProbabilityMeasure_nu, hRG.measurePreserving_oneSidedMarkovShift_nu,
    hRG.measureFreeEnergy_eq_sftTopologicalPressure⟩,
    fun _ ⟨_, hμ_mp, hμ_fe⟩ ↦ hRG.eq_of_measureFreeEnergy_eq_sftTopologicalPressure hμ_mp hμ_fe⟩

/-- **Quantitative one-sided EKP inequality** around the unique one-sided equilibrium state `ν`. -/
theorem exists_oneSided_ekp_bound
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {ν : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (oneSidedMarkovShift T) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift T) ψ ν = sftTopologicalPressure T ψ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : OneSidedMarkovSpace T → ℝ), IsOneSidedHolder ρ f →
      ∀ (μ : Measure (OneSidedMarkovSpace T)), IsProbabilityMeasure μ →
        MeasurePreserving (oneSidedMarkovShift T) μ μ →
        |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ K * oneSidedHolderNorm ρ f *
          Real.sqrt (sftTopologicalPressure T ψ -
            measureFreeEnergy (oneSidedMarkovShift T) ψ μ) := by
  obtain ⟨_, _, _, _, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
  rw [hRG.eq_of_measureFreeEnergy_eq_sftTopologicalPressure hν hν_fe]
  exact hRG.exists_oneSided_ekp_bound

/-- **Symbolic variational principle**: pressure equals the supremum of invariant free energies. -/
theorem sftTopologicalPressure_eq_sSup_measureFreeEnergy
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) :
    sftTopologicalPressure T ψ =
      sSup {r : ℝ | ∃ μ : Measure (OneSidedMarkovSpace T),
        IsProbabilityMeasure μ ∧ MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
          r = measureFreeEnergy (oneSidedMarkovShift T) ψ μ} := by
  obtain ⟨_, _, _, ν, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
  refine le_antisymm (le_csSup ⟨sftTopologicalPressure T ψ, by
      rintro _ ⟨_, _, hμ, rfl⟩; exact hRG.measureFreeEnergy_le_sftTopologicalPressure hμ⟩
    ⟨ν, hRG.isProbabilityMeasure_nu, hRG.measurePreserving_oneSidedMarkovShift_nu,
      hRG.measureFreeEnergy_eq_sftTopologicalPressure.symm⟩)
    (csSup_le ⟨_, ν, hRG.isProbabilityMeasure_nu, hRG.measurePreserving_oneSidedMarkovShift_nu,
      hRG.measureFreeEnergy_eq_sftTopologicalPressure.symm⟩ fun _ ⟨_, _, hμ, hr⟩ ↦
      hr ▸ hRG.measureFreeEnergy_le_sftTopologicalPressure hμ)

/-- **Two-sided variational upper bound** for primitive SFTs and two-sided Hölder potentials. -/
theorem measureFreeEnergy_twoSided_le_sftTopologicalPressure
    {ψHat : TwoSidedMarkovSpace T → ℝ} (hψ : IsTwoSidedHolder ρ ψHat)
    {μHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure μHat]
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) :
    measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat ≤
      sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible ψHat) := by
  have := isProb_map_twoSidedToOneSided μHat
  rw [measureFreeEnergy_twoSided_eq_oneSided_sinai hprim.isIrreducible hρ1 hψ hμ]
  exact measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim (Real.sqrt_pos.mpr hρ0)
    (sqrt_lt_one_of_lt_one hρ0.le hρ1) (isOneSidedHolder_sinaiOneSided hprim.isIrreducible hρ1 hψ)
    (measurePreserving_map_twoSidedToOneSided hμ)

/-- **Existence and uniqueness of the two-sided symbolic equilibrium state** for primitive SFTs. -/
theorem existsUnique_twoSided_equilibrium
    {ψHat : TwoSidedMarkovSpace T → ℝ} (hψ : IsTwoSidedHolder ρ ψHat) :
    ∃! νHat : Measure (TwoSidedMarkovSpace T),
      IsProbabilityMeasure νHat ∧ MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat ∧
        measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat νHat =
          sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible ψHat) := by
  obtain ⟨_, _, _, _, νHat, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim
    (Real.sqrt_pos.mpr hρ0) (sqrt_lt_one_of_lt_one hρ0.le hρ1)
    (isOneSidedHolder_sinaiOneSided hprim.isIrreducible hρ1 hψ)
  have := hRG.isProbabilityMeasure_nuHat
  exact ⟨νHat, ⟨inferInstance, hRG.measurePreserving_nuHat, by
    rw [measureFreeEnergy_twoSided_eq_oneSided_sinai hprim.isIrreducible hρ1 hψ
      hRG.measurePreserving_nuHat, hRG.map_twoSidedToOneSided_nuHat]
    exact hRG.measureFreeEnergy_eq_sftTopologicalPressure⟩,
    fun _ ⟨_, hμ_mp, hμ_fe⟩ ↦ eq_nuHat_of_twoSided_freeEnergy hρ1 hψ hRG hμ_mp hμ_fe⟩

/-- **Quantitative two-sided EKP inequality** around the unique two-sided equilibrium state. -/
theorem exists_twoSided_ekp_bound
    {ψHat : TwoSidedMarkovSpace T → ℝ} (hψ : IsTwoSidedHolder ρ ψHat)
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hνHat : MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat)
    (hνHat_fe : measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat νHat =
      sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible ψHat)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : TwoSidedMarkovSpace T → ℝ), IsTwoSidedHolder ρ f →
      ∀ (μHat : Measure (TwoSidedMarkovSpace T)), IsProbabilityMeasure μHat →
        MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat →
        |∫ ω, f ω ∂μHat - ∫ ω, f ω ∂νHat| ≤ K * twoSidedHolderNorm ρ f *
          Real.sqrt (sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible ψHat) -
            measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat) := by
  obtain ⟨_, _, _, _, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim
    (Real.sqrt_pos.mpr hρ0) (sqrt_lt_one_of_lt_one hρ0.le hρ1)
    (isOneSidedHolder_sinaiOneSided hprim.isIrreducible hρ1 hψ)
  have := hRG.isProbabilityMeasure_nuHat; obtain ⟨K₁, hK₁, hekp₁⟩ := hRG.exists_oneSided_ekp_bound
  refine ⟨K₁ * sinaiHolderConst ρ, mul_pos hK₁ (sinaiHolderConst_pos hρ0 hρ1),
    fun f hf μHat _ hμHat ↦ ?_⟩
  have := isProb_map_twoSidedToOneSided μHat
  rw [eq_nuHat_of_twoSided_freeEnergy hρ1 hψ hRG hνHat hνHat_fe,
    ← integral_sinaiOneSided_map_eq hprim.isIrreducible hρ1 hf hμHat,
    ← integral_sinaiOneSided_map_eq hprim.isIrreducible hρ1 hf hRG.measurePreserving_nuHat,
    hRG.map_twoSidedToOneSided_nuHat,
    measureFreeEnergy_twoSided_eq_oneSided_sinai hprim.isIrreducible hρ1 hψ hμHat]
  exact (hekp₁ (sinaiOneSided hprim.isIrreducible f)
    (isOneSidedHolder_sinaiOneSided hprim.isIrreducible hρ1 hf)
    (μHat.map (twoSidedToOneSided T)) inferInstance (measurePreserving_map_twoSidedToOneSided hμHat)
    ).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (oneSidedHolderNorm_sinaiOneSided_le hprim.isIrreducible hρ1 hf) hK₁.le)
      (Real.sqrt_nonneg _)).trans_eq (by ring)

end SymbolicMegatheoremCorollaries

end Dynamics
