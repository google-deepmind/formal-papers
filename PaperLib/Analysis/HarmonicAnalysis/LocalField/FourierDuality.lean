module

public import PaperLib.Analysis.HarmonicAnalysis.LocalField.RankZeroCharacter
public import PaperLib.Analysis.HarmonicAnalysis.LocalField.VectorNormHaar

import PaperLib.NumberTheory.LocalField.LocalFourier

/-!
# Self-Dual Local Fourier Transform and $L^2$ Plancherel Isomorphism on $K^n$

This module develops the standard dot bilinear pairing `LocalFieldAnalysis.dotBilin`, the
self-dual local-field Fourier transform `LocalFieldAnalysis.localVecFourier` and inverse Fourier
transform `LocalFieldAnalysis.localVecFourierInv` on $K^n = (\mathrm{Fin}\,n \to K)$ equipped with
a rank-zero additive character and the normalized product Haar measure
`LocalFieldAnalysis.localVecHaar`, exact indicator formulas for $\mathcal{O}_K^n$ and coordinate
lattice boxes $(\varpi^r \mathcal{O}_K)^n$, Schwartz--Bruhat Fourier inversion and Parseval
identities, $L^1$ adjoint identities, and the unitary $L^2$ Fourier--Plancherel isomorphism
`LocalFieldAnalysis.localVecFourierLp`. All declarations are proved under standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.dotBilin`, `LocalFieldAnalysis.dotBilin_def`,
  `LocalFieldAnalysis.dotBilin_apply`, `LocalFieldAnalysis.dotBilin_comm`,
  `LocalFieldAnalysis.dotBilin_isSymm`, `LocalFieldAnalysis.dotBilin_nondegenerate`: standard dot
  bilinear pairing on $K^n$.
* `LocalFieldAnalysis.localVecFourier`, `LocalFieldAnalysis.localVecFourier_def`,
  `LocalFieldAnalysis.localVecFourier_apply`, `LocalFieldAnalysis.localVecFourierInv`,
  `LocalFieldAnalysis.localVecFourierInv_def`, `LocalFieldAnalysis.localVecFourierInv_apply`,
  `LocalFieldAnalysis.localVecFourierInv_eq_localVecFourier_neg`,
  `LocalFieldAnalysis.localVecFourier_zero_right`,
  `LocalFieldAnalysis.localVecFourierInv_zero_right`, `LocalFieldAnalysis.localVecFourier_smul`,
  `LocalFieldAnalysis.localVecFourierInv_smul`, `LocalFieldAnalysis.localVecFourier_add`,
  `LocalFieldAnalysis.localVecFourierInv_add`,
  `LocalFieldAnalysis.localVecFourier_indicator_integerBox`,
  `LocalFieldAnalysis.localVecFourierInv_indicator_integerBox`,
  `LocalFieldAnalysis.localVecFourier_indicator_localLatticeBox`,
  `LocalFieldAnalysis.localVecFourierInv_indicator_localLatticeBox`: normalized forward
  and inverse Fourier transforms on $K^n$, algebraic properties, and lattice-box formulas.
* `LocalFieldAnalysis.localVecFourier_mem_localSchwartz`,
  `LocalFieldAnalysis.localVecFourierInv_mem_localSchwartz`,
  `LocalFieldAnalysis.localVecFourierInv_localVecFourier`,
  `LocalFieldAnalysis.localVecFourier_localVecFourierInv`,
  `LocalFieldAnalysis.localVecFourier_plancherel_schwartz`,
  `LocalFieldAnalysis.integral_localVecFourier_mul_star`,
  `LocalFieldAnalysis.integral_localVecFourierInv_mul_star`,
  `LocalFieldAnalysis.localVecFourier_inner_schwartz`: Schwartz--Bruhat Fourier inversion,
  Plancherel, Parseval, and $L^1$ adjoint identities.
* `LocalFieldAnalysis.localSchwartzToLp`, `LocalFieldAnalysis.localSchwartzToLp_apply`,
  `LocalFieldAnalysis.denseRange_localSchwartzToLp`,
  `LocalFieldAnalysis.localVecFourierSchwartzEquiv`,
  `LocalFieldAnalysis.localVecFourierSchwartzEquiv_apply`,
  `LocalFieldAnalysis.localVecFourierSchwartzEquiv_symm_apply`,
  `LocalFieldAnalysis.localVecFourierSchwartzEquiv_isometry`,
  `LocalFieldAnalysis.localVecFourierLp`,
  `LocalFieldAnalysis.localVecFourierLp_of_mem_localSchwartz`,
  `LocalFieldAnalysis.localVecFourierLp_symm_of_mem_localSchwartz`,
  `LocalFieldAnalysis.localVecFourierLp_norm`, `LocalFieldAnalysis.localVecFourierLp_inner`,
  `LocalFieldAnalysis.localVecFourier_duality_padic_two_witness`: unitary $L^2$
  Fourier--Plancherel linear isometry equivalence and $\mathbb{Q}_2^2$ witness.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ComplexInnerProductSpace ENNReal NNRat NNReal Pointwise

/-! ### Self-Dual Local Fourier Transform on $K^n$ -/

section LocalVecFourier

/-- The standard dot bilinear pairing $\langle x, y \rangle = \sum_{i=1}^n x_i y_i$ on $K^n$. -/
noncomputable def dotBilin (K : Type*) [CommRing K] (n : ℕ) :
    LinearMap.BilinForm K (Fin n → K) := Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) K)

/-- Defining formula for `dotBilin`. -/
theorem dotBilin_def (K : Type*) [CommRing K] (n : ℕ) :
    dotBilin K n = Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) K) := by rfl

/-- Coordinate expansion `dotBilin K n x y = ∑ i : Fin n, x i * y i`. -/
@[simp, grind =]
theorem dotBilin_apply {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) :
    dotBilin K n x y = ∑ i : Fin n, x i * y i := by
  rw [dotBilin_def, Matrix.toBilin'_apply', Matrix.one_mulVec]; rfl

/-- Symmetry of `dotBilin`: `dotBilin K n x y = dotBilin K n y x`. -/
theorem dotBilin_comm {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) :
    dotBilin K n x y = dotBilin K n y x := by simp_rw [dotBilin_apply, mul_comm]

/-- `dotBilin K n` is a symmetric bilinear form. -/
theorem dotBilin_isSymm (K : Type*) [CommRing K] (n : ℕ) : (dotBilin K n).IsSymm := by
  exact ⟨fun x y ↦ dotBilin_comm x y⟩

/-- `dotBilin K n` is nondegenerate over any field `K`. -/
theorem dotBilin_nondegenerate (K : Type*) [Field K] (n : ℕ) : (dotBilin K n).Nondegenerate := by
  have hsingle (z : Fin n → K) (hz : ∀ i, dotBilin K n z (Pi.single i 1) = 0) : z = 0 :=
    funext fun i ↦ by
      have h := hz i
      rw [dotBilin_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at h
      simpa using h
  exact ⟨fun x hx ↦ hsingle x fun i ↦ hx (Pi.single i 1),
    fun y hy ↦ hsingle y fun i ↦ by rw [dotBilin_comm]; exact hy (Pi.single i 1)⟩

section FourierTransformAPI

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- Normalized Fourier transform on $K^n$ for `dotBilin K n`, $\chi$, and `localVecHaar K n`. -/
noncomputable def localVecFourier (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (y : Fin n → K) : ℂ :=
  localFourierTransform (dotBilin K n) χ (localVecHaar K n) f y

variable (K) in
/-- Defining formula for `localVecFourier`. -/
theorem localVecFourier_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) :
    localVecFourier K n χ f =
      localFourierTransform (dotBilin K n) χ (localVecHaar K n) f := by rfl

/-- Evaluation formula for `localVecFourier`. -/
theorem localVecFourier_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (y : Fin n → K) :
    localVecFourier K n χ f y =
      ∫ x, f x * χ (dotBilin K n x y) ∂(localVecHaar K n) := by rfl

variable (K) in
/-- The normalized inverse Fourier transform on $K^n$. -/
noncomputable def localVecFourierInv (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (y : Fin n → K) : ℂ :=
  localFourierTransform (-(dotBilin K n)) χ (localVecHaar K n) f y

variable (K) in
/-- Defining formula for `localVecFourierInv`. -/
theorem localVecFourierInv_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) :
    localVecFourierInv K n χ f =
      localFourierTransform (-(dotBilin K n)) χ (localVecHaar K n) f := by rfl

/-- Evaluation formula for `localVecFourierInv`. -/
theorem localVecFourierInv_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (y : Fin n → K) :
    localVecFourierInv K n χ f y =
      ∫ x, f x * χ (-(dotBilin K n x y)) ∂(localVecHaar K n) := by rfl

section FourierLemmas
variable {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]

/-- `localVecFourierInv K n χ f y = localVecFourier K n χ f (-y)`. -/
theorem localVecFourierInv_eq_localVecFourier_neg (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ)
    (y : Fin n → K) : localVecFourierInv K n χ f y = localVecFourier K n χ f (-y) := by
  simp only [localVecFourierInv_apply, localVecFourier_apply, map_neg]

/-- Evaluating `localVecFourier` at $0$ gives $\int_{K^n} f\,d\mu_{K^n}$. -/
@[simp, grind =]
theorem localVecFourier_zero_right (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) :
    localVecFourier K n χ f 0 = ∫ x, f x ∂(localVecHaar K n) := by
  exact localFourierTransform_zero _ _ _ _

/-- Evaluating `localVecFourierInv` at $0$ gives $\int_{K^n} f\,d\mu_{K^n}$. -/
@[simp, grind =]
theorem localVecFourierInv_zero_right (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) :
    localVecFourierInv K n χ f 0 = ∫ x, f x ∂(localVecHaar K n) := by
  exact localFourierTransform_zero _ _ _ _

/-- Scalar homogeneity of `localVecFourier`. -/
theorem localVecFourier_smul (χ : AddChar K ℂ) (c : ℂ) (f : (Fin n → K) → ℂ) :
    localVecFourier K n χ (c • f) = c • localVecFourier K n χ f := by
  exact localFourierTransform_smul _ _ _ _ _

/-- Scalar homogeneity of `localVecFourierInv`. -/
theorem localVecFourierInv_smul (χ : AddChar K ℂ) (c : ℂ) (f : (Fin n → K) → ℂ) :
    localVecFourierInv K n χ (c • f) = c • localVecFourierInv K n χ f := by
  exact localFourierTransform_smul _ _ _ _ _

/-- Additivity of `localVecFourier` on `localSchwartz (Fin n → K)`. -/
theorem localVecFourier_add {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f g : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K))
    (hg : g ∈ localSchwartz (Fin n → K)) :
    localVecFourier K n χ (f + g) = localVecFourier K n χ f + localVecFourier K n χ g := by
  exact localFourierTransform_add _ hχ.continuous _ hf hg

/-- Additivity of `localVecFourierInv` on `localSchwartz (Fin n → K)`. -/
theorem localVecFourierInv_add {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f g : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K))
    (hg : g ∈ localSchwartz (Fin n → K)) :
    localVecFourierInv K n χ (f + g) =
      localVecFourierInv K n χ f + localVecFourierInv K n χ g := by
  exact localFourierTransform_add _ hχ.continuous _ hf hg

/-- **Self-duality of $\mathcal{O}_K^n$:** $\mathcal{F}_\chi(\mathbf{1}_{\mathcal{O}_K^n}) =
\mathbf{1}_{\mathcal{O}_K^n}$ for rank-zero $\chi$. -/
theorem localVecFourier_indicator_integerBox {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) :
    localVecFourier K n χ ((integerBox K (Fin n)).indicator 1) =
      (integerBox K (Fin n)).indicator 1 := by
  ext y; rw [localVecFourier_apply]
  have hind (x : Fin n → K) :
      (integerBox K (Fin n)).indicator (1 : (Fin n → K) → ℂ) x * χ (dotBilin K n x y) =
        (integerBox K (Fin n)).indicator (fun z ↦ χ (dotBilin K n z y)) x := by
    by_cases hx : x ∈ integerBox K (Fin n) <;> simp [hx]
  simp_rw [hind, integral_indicator isOpen_integerBox.measurableSet]
  by_cases hy : y ∈ integerBox K (Fin n)
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    have hconst : Set.EqOn (fun z ↦ χ (dotBilin K n z y)) (fun _ ↦ (1 : ℂ))
        (integerBox K (Fin n)) := fun z hz ↦ by
      dsimp only; rw [dotBilin_apply]
      exact hχ.apply_of_mem_integer (sum_mem fun i _ ↦
        mul_mem (mem_integerBox.mp hz i) (mem_integerBox.mp hy i))
    rw [setIntegral_congr_fun isOpen_integerBox.measurableSet hconst, setIntegral_const,
      Measure.real, localVecHaar_integerBox, ENNReal.toReal_one, Complex.real_smul,
      Complex.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem hy, mem_integerBox, not_forall] at *; obtain ⟨i, hyi⟩ := hy
    have hyi_ne : y i ≠ 0 := fun h0 ↦ hyi (h0 ▸ zero_mem _)
    have hyi_neg : (normalizedValuation K (Units.mk0 (y i) hyi_ne)).toAdd < 0 := by
      by_contra hge; push Not at hge
      exact hyi (by simpa using
        (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 (y i) hyi_ne)).mpr hge)
    obtain ⟨x₀, hx₀_abs, hx₀_ne⟩ := (isRankZeroAddChar_iff.mp hχ).2
    have hyi_ge : (Nat.card 𝓀[K] : ℚ≥0) ≤ normalizedAbsoluteValue K (y i) := by
      rw [normalizedAbsoluteValue_apply_ne_zero (y i) hyi_ne]
      exact (zpow_one (Nat.card 𝓀[K] : ℚ≥0)).symm.trans_le
        (zpow_le_zpow_right₀ (by exact_mod_cast Nat.card_pos) (by omega))
    let u : Fin n → K := Pi.single i (x₀ / y i)
    have hu_box : u ∈ integerBox K (Fin n) := mem_integerBox.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [u, mem_integer_iff_normalizedAbsoluteValue_le_one, map_div₀, hx₀_abs]
          using div_le_one_of_le₀ hyi_ge zero_le
      · simp [u, hji, zero_mem]
    have hdot : dotBilin K n u y = x₀ := by
      rw [dotBilin_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [u, hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp [u, div_mul_cancel₀ _ hyi_ne]
    set I : ℂ := ∫ z in integerBox K (Fin n), χ (dotBilin K n z y) ∂(localVecHaar K n)
    have hshift : χ (dotBilin K n u y) * I = I := by
      dsimp only [I]; rw [← integral_const_mul]
      have heq (z : Fin n → K) :
          χ (dotBilin K n u y) * χ (dotBilin K n z y) = χ (dotBilin K n (z + u) y) := by
        rw [← AddChar.map_add_eq_mul]; congr 1
        simp_rw [dotBilin_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_comm]
      simp_rw [heq, ← integral_indicator isOpen_integerBox.measurableSet]
      have hind_shift (z : Fin n → K) :
          (integerBox K (Fin n)).indicator (fun w ↦ χ (dotBilin K n (w + u) y)) z =
            (integerBox K (Fin n)).indicator (fun w ↦ χ (dotBilin K n w y)) (z + u) := by
        have hiff : z ∈ integerBox K (Fin n) ↔ z + u ∈ integerBox K (Fin n) := by
          simp only [mem_integerBox]
          exact ⟨fun hz j ↦ add_mem (hz j) (mem_integerBox.mp hu_box j),
            fun hzu j ↦ by simpa using sub_mem (hzu j) (mem_integerBox.mp hu_box j)⟩
        by_cases hz : z ∈ integerBox K (Fin n)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.mp hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hiff.mpr hz)]
      simp_rw [hind_shift]
      exact integral_add_right_eq_self
        ((integerBox K (Fin n)).indicator fun w ↦ χ (dotBilin K n w y)) u
    rw [hdot] at hshift
    exact (mul_eq_zero.mp (show (χ x₀ - 1) * I = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr hx₀_ne)

/-- Self-duality of $\mathcal{O}_K^n$ under `localVecFourierInv`. -/
theorem localVecFourierInv_indicator_integerBox {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) :
    localVecFourierInv K n χ ((integerBox K (Fin n)).indicator 1) =
      (integerBox K (Fin n)).indicator 1 := by
  ext y; rw [localVecFourierInv_eq_localVecFourier_neg, localVecFourier_indicator_integerBox hχ]
  have hneg : -y ∈ integerBox K (Fin n) ↔ y ∈ integerBox K (Fin n) := by
    simp only [mem_integerBox, Pi.neg_apply]
    exact ⟨fun h i ↦ neg_neg (y i) ▸ neg_mem (h i), fun h i ↦ neg_mem (h i)⟩
  by_cases hy : y ∈ integerBox K (Fin n)
  · rw [Set.indicator_of_mem (hneg.mpr hy), Set.indicator_of_mem hy, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt hneg.mp hy), Set.indicator_of_notMem hy]

/-- Fourier transform of the indicator of a coordinate lattice box $(\varpi^r \mathcal{O}_K)^n$:
$\mathcal{F}_\chi(\mathbf{1}_{L_K^n(r)})(\xi) = q^{-nr} \mathbf{1}_{\{\|\xi\|_K \le q^r\}}$. -/
theorem localVecFourier_indicator_localLatticeBox {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (r : ℤ) (ξ : Fin n → K) :
    localVecFourier K n χ ((localLatticeBox K n r : Set (Fin n → K)).indicator 1) ξ =
      if localVecNorm K ξ ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ r then
        (Nat.card 𝓀[K] : ℂ) ^ (-((n : ℤ) * r))
      else 0 := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  let t : Kˣ := ϖ ^ (-r)
  have ht_inv : (t⁻¹ : Kˣ) = ϖ ^ r := by simp [t]
  have hmem (x : Fin n → K) :
      (t : K) • x ∈ integerBox K (Fin n) ↔ x ∈ (localLatticeBox K n r : Set (Fin n → K)) := by
    rw [coe_localLatticeBox_eq_smul_integerBox hϖ r, mem_smul_set]
    refine ⟨fun hx ↦ ⟨(t : K) • x, hx, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · rw [smul_smul, ← Units.val_mul, show (ϖ ^ r) * t = 1 by simp [t], Units.val_one, one_smul]
    · rw [← hxy, smul_smul, ← Units.val_mul, show t * (ϖ ^ r) = 1 by simp [t], Units.val_one,
        one_smul]
      exact hy
  have hind : (fun x : Fin n → K ↦
      (integerBox K (Fin n)).indicator (1 : (Fin n → K) → ℂ) ((t : K) • x)) =
      (localLatticeBox K n r : Set (Fin n → K)).indicator 1 := by
    ext x; by_cases hx : (t : K) • x ∈ integerBox K (Fin n)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mp hx), Pi.one_apply,
        Pi.one_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem x).mpr hx)]
  have hdil := localFourierTransform_dilate (dotBilin K n) χ (localVecHaar K n)
    ((integerBox K (Fin n)).indicator (1 : (Fin n → K) → ℂ)) t ξ
  rw [hind, ← localVecFourier_def, ← localVecFourier_def,
    localVecFourier_indicator_integerBox hχ] at hdil
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ht_abs : normalizedAbsoluteValue K (t : K) = (Nat.card 𝓀[K] : ℚ≥0) ^ r := by
    rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ (-r),
      toAdd_ofAdd, neg_neg]
  have hinv_abs : normalizedAbsoluteValue K ((t⁻¹ : Kˣ) : K) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-r) := by
    rw [ht_inv, normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ r,
      toAdd_ofAdd]
  have hbox_iff : ((t⁻¹ : Kˣ) : K) • ξ ∈ integerBox K (Fin n) ↔
      localVecNorm K ξ ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ r := by
    rw [mem_integerBox_iff_localVecNorm_le_one, localVecNorm_smul, hinv_abs, zpow_neg,
      inv_mul_le_iff₀ (zpow_pos (pos_iff_ne_zero.mpr hq0) r), mul_one]
  have hpref : ((normalizedAbsoluteValue K (t : K) : ℝ)⁻¹ ^ n : ℂ) =
      (Nat.card 𝓀[K] : ℂ) ^ (-((n : ℤ) * r)) := by
    rw [ht_abs]; push_cast
    rw [← zpow_neg, ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm r n]
  rw [hdil, hpref]; split_ifs with hξ
  · rw [Set.indicator_of_mem (hbox_iff.mpr hξ), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (mt hbox_iff.mp hξ), mul_zero]

/-- Inverse Fourier transform of the indicator of a coordinate lattice box
$(\varpi^r \mathcal{O}_K)^n$:
$\mathcal{F}_\chi^{-1}(\mathbf{1}_{L_K^n(r)})(\xi) =
q^{-nr} \mathbf{1}_{\{\|\xi\|_K \le q^r\}}$. -/
theorem localVecFourierInv_indicator_localLatticeBox {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (r : ℤ) (ξ : Fin n → K) :
    localVecFourierInv K n χ ((localLatticeBox K n r : Set (Fin n → K)).indicator 1) ξ =
      if localVecNorm K ξ ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ r then
        (Nat.card 𝓀[K] : ℂ) ^ (-((n : ℤ) * r))
      else 0 := by
  rw [localVecFourierInv_eq_localVecFourier_neg,
    localVecFourier_indicator_localLatticeBox hχ r (-ξ), localVecNorm_neg]

private lemma localVecHaar_eq_selfDual_of_poonenTate {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) :
    (∀ f ∈ localSchwartz (Fin n → K),
      localVecFourier K n χ f ∈ localSchwartz (Fin n → K) ∧
      localVecFourierInv K n χ f ∈ localSchwartz (Fin n → K) ∧
      localVecFourierInv K n χ (localVecFourier K n χ f) = f ∧
      localVecFourier K n χ (localVecFourierInv K n χ f) = f) ∧
    (∀ f ∈ localSchwartz (Fin n → K),
      ∫ y, ‖localVecFourier K n χ f y‖ ^ 2 ∂(localVecHaar K n) =
        ∫ x, ‖f x‖ ^ 2 ∂(localVecHaar K n)) ∧
    Dense {g : Lp ℂ 2 (localVecHaar K n) | ∃ (f : (Fin n → K) → ℂ)
      (hf : f ∈ localSchwartz (Fin n → K)),
      g = (localSchwartz_memLp (localVecHaar K n) hf).toLp f} := by
  obtain ⟨μ, μ', _, _, hsymm, hinv, hplanch, hdense_S, _⟩ :=
    poonenTate_local_fourier_plancherel hχ.isSmoothUnitaryAddChar (dotBilin_nondegenerate K n)
  have hμμ' : μ = μ' := hsymm (Or.inl (dotBilin_isSymm K n)); subst hμμ'
  set c : ℝ≥0 := addHaarScalarFactor μ (localVecHaar K n)
  have hμ_eq : μ = (c : ℝ≥0∞) • localVecHaar K n :=
    isAddLeftInvariant_eq_smul_of_regular μ (localVecHaar K n)
  have hflip : -(dotBilin K n).flip = -(dotBilin K n) := LinearMap.BilinForm.ext fun x y ↦ by
    change -(dotBilin K n y x) = -(dotBilin K n x y); rw [dotBilin_comm]
  have hsmul (B : LinearMap.BilinForm K (Fin n → K)) (g : (Fin n → K) → ℂ) :
      localFourierTransform B χ μ g =
        ((c : ℝ) : ℂ) • localFourierTransform B χ (localVecHaar K n) g := by
    ext y; rw [localFourierTransform_def, hμ_eq, integral_smul_measure, ENNReal.coe_toReal,
      Complex.real_smul]; rfl
  let f₀ : (Fin n → K) → ℂ := (integerBox K (Fin n)).indicator 1
  have hf₀ : f₀ ∈ localSchwartz (Fin n → K) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  have hinv_f₀ := (hinv f₀ hf₀).2.2.1
  rw [hsmul (dotBilin K n) f₀, ← localVecFourier_def, localVecFourier_indicator_integerBox hχ,
    hsmul (-(dotBilin K n).flip), hflip, ← localVecFourierInv_def, localVecFourierInv_smul,
    localVecFourierInv_indicator_integerBox hχ, smul_smul] at hinv_f₀
  have h0_eval := congrFun hinv_f₀ 0
  have hf₀_0 : f₀ 0 = 1 := Set.indicator_of_mem (mem_integerBox.mpr fun _ ↦ zero_mem _) _
  simp only [Pi.smul_apply, smul_eq_mul, hf₀_0] at h0_eval
  have hc_sq : (c : ℝ) * (c : ℝ) = 1 := Complex.ofReal_injective (by simpa using h0_eval)
  have hc_one : c = 1 := NNReal.eq (by rw [NNReal.coe_one]; nlinarith [c.coe_nonneg])
  obtain rfl : μ = localVecHaar K n := by rw [hμ_eq, hc_one, ENNReal.coe_one, one_smul]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_, hdense_S⟩
  · simpa only [hflip, localVecFourier_def, localVecFourierInv_def] using hinv f hf
  · simpa only [localVecFourier_def] using hplanch f hf

/-- `localVecFourier` maps `localSchwartz (Fin n → K)` into itself. -/
theorem localVecFourier_mem_localSchwartz {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K)) :
    localVecFourier K n χ f ∈ localSchwartz (Fin n → K) := by
  exact ((localVecHaar_eq_selfDual_of_poonenTate hχ).1 f hf).1

/-- `localVecFourierInv` maps `localSchwartz (Fin n → K)` into itself. -/
theorem localVecFourierInv_mem_localSchwartz {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K)) :
    localVecFourierInv K n χ f ∈ localSchwartz (Fin n → K) := by
  exact ((localVecHaar_eq_selfDual_of_poonenTate hχ).1 f hf).2.1

/-- Fourier inversion on Schwartz--Bruhat functions:
$\mathcal{F}_\chi^{-1}(\mathcal{F}_\chi f) = f$. -/
theorem localVecFourierInv_localVecFourier {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K)) :
    localVecFourierInv K n χ (localVecFourier K n χ f) = f := by
  exact ((localVecHaar_eq_selfDual_of_poonenTate hχ).1 f hf).2.2.1

/-- Fourier inversion on Schwartz--Bruhat functions:
$\mathcal{F}_\chi(\mathcal{F}_\chi^{-1} f) = f$. -/
theorem localVecFourier_localVecFourierInv {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K)) :
    localVecFourier K n χ (localVecFourierInv K n χ f) = f := by
  exact ((localVecHaar_eq_selfDual_of_poonenTate hχ).1 f hf).2.2.2

/-- Plancherel $L^2$-norm identity on Schwartz--Bruhat functions for `localVecHaar K n`. -/
theorem localVecFourier_plancherel_schwartz {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K)) :
    ∫ y, ‖localVecFourier K n χ f y‖ ^ 2 ∂(localVecHaar K n) =
      ∫ x, ‖f x‖ ^ 2 ∂(localVecHaar K n) := by
  exact (localVecHaar_eq_selfDual_of_poonenTate hχ).2.1 f hf

/-- $L^1$ adjointness between `localVecFourier` and `localVecFourierInv`. -/
theorem integral_localVecFourier_mul_star {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f g : (Fin n → K) → ℂ} (hf : Integrable f (localVecHaar K n))
    (hg : Integrable g (localVecHaar K n)) :
    ∫ y, localVecFourier K n χ f y * star (g y) ∂(localVecHaar K n) =
      ∫ x, f x * star (localVecFourierInv K n χ g x) ∂(localVecHaar K n) := by
  let μ := localVecHaar K n
  have hint_prod : Integrable (fun p : (Fin n → K) × (Fin n → K) ↦
      f p.2 * (star (g p.1) * χ (dotBilin K n p.2 p.1))) (μ.prod μ) := by
    have hcont : Continuous (fun p : (Fin n → K) × (Fin n → K) ↦ χ (dotBilin K n p.2 p.1)) := by
      refine hχ.continuous.comp ?_; simp_rw [dotBilin_apply]; fun_prop
    refine (hg.norm.mul_prod hf.norm).mono
      (hf.1.comp_snd.mul ((hg.1.comp_fst.star).mul hcont.aestronglyMeasurable))
      (Eventually.of_forall fun p ↦ by simp [norm_mul, hχ.norm_apply_eq_one, mul_comm])
  calc ∫ y, localVecFourier K n χ f y * star (g y) ∂μ
    _ = ∫ y, ∫ x, f x * (star (g y) * χ (dotBilin K n x y)) ∂μ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [localVecFourier_apply, ← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring))
    _ = ∫ x, ∫ y, f x * (star (g y) * χ (dotBilin K n x y)) ∂μ ∂μ :=
        integral_integral_swap hint_prod
    _ = ∫ x, f x * star (localVecFourierInv K n χ g x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [integral_const_mul, localVecFourierInv_apply]
          simp_rw [RCLike.star_def]; rw [← integral_conj]; congr 1
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [map_mul (starRingEnd ℂ), ← RCLike.star_def,
            ← hχ.apply_neg, neg_neg, dotBilin_comm])

/-- $L^1$ adjointness between `localVecFourierInv` and `localVecFourier`. -/
theorem integral_localVecFourierInv_mul_star {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {g φ : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n))
    (hφ : Integrable φ (localVecHaar K n)) :
    ∫ x, localVecFourierInv K n χ g x * star (φ x) ∂(localVecHaar K n) =
      ∫ y, g y * star (localVecFourier K n χ φ y) ∂(localVecHaar K n) := by
  let μ := localVecHaar K n
  have hneg : ∫ x, localVecFourierInv K n χ g x * star (φ x) ∂μ =
      ∫ y, localVecFourier K n χ g y * star (φ (-y)) ∂μ := by
    rw [← integral_neg_eq_self (fun y ↦ localVecFourier K n χ g y * star (φ (-y))) μ]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [localVecFourierInv_eq_localVecFourier_neg])
  have hinv_neg (ξ : Fin n → K) :
      localVecFourierInv K n χ (fun y ↦ φ (-y)) ξ = localVecFourier K n χ φ ξ := by
    rw [localVecFourierInv_apply, localVecFourier_apply,
      ← integral_neg_eq_self (fun y ↦ φ y * χ (dotBilin K n y ξ)) μ]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [map_neg (dotBilin K n), LinearMap.neg_apply])
  rw [hneg, integral_localVecFourier_mul_star hχ hg hφ.comp_neg]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [hinv_neg ξ])

/-- Parseval inner-product identity on Schwartz--Bruhat functions. -/
theorem localVecFourier_inner_schwartz {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f g : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K))
    (hg : g ∈ localSchwartz (Fin n → K)) :
    ∫ y, localVecFourier K n χ f y * star (localVecFourier K n χ g y) ∂(localVecHaar K n) =
      ∫ x, f x * star (g x) ∂(localVecHaar K n) := by
  rw [integral_localVecFourier_mul_star hχ (localSchwartz_integrable _ hf)
    (localSchwartz_integrable _ (localVecFourier_mem_localSchwartz hχ hg)),
    localVecFourierInv_localVecFourier hχ hg]

end FourierLemmas
end FourierTransformAPI
end LocalVecFourier

/-! ### $L^2$ Unitary Fourier--Plancherel Equivalence -/

section FourierLp

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma norm_sq_toLp_eq_integral {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {f : (Fin n → K) → ℂ} (hf : MemLp f 2 (localVecHaar K n)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(localVecHaar K n) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (hf.toLp f), L2.inner_def]
  have hae : (fun x ↦ inner ℂ ((hf.toLp f) x) ((hf.toLp f) x)) =ᵐ[localVecHaar K n]
      fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
    hf.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply', Complex.conj_mul']; simp
  rw [integral_congr_ae hae, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

variable (K) in
/-- Linear inclusion of `localSchwartz (Fin n → K)` into $L^2(K^n, \mu_{K^n})$. -/
noncomputable def localSchwartzToLp (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] :
    localSchwartz (Fin n → K) →ₗ[ℂ] Lp ℂ 2 (localVecHaar K n) where
  toFun f := (localSchwartz_memLp (localVecHaar K n) f.property).toLp f.val
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c f := by
    ext1
    filter_upwards [(localSchwartz_memLp (localVecHaar K n) (c • f).property).coeFn_toLp,
      Lp.coeFn_smul c ((localSchwartz_memLp (localVecHaar K n) f.property).toLp f.val),
      (localSchwartz_memLp (localVecHaar K n) f.property).coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl

/-- Evaluation formula for `localSchwartzToLp`. -/
@[simp, grind =]
theorem localSchwartzToLp_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (f : localSchwartz (Fin n → K)) :
    localSchwartzToLp K n f = (localSchwartz_memLp (localVecHaar K n) f.property).toLp f.val :=
        by rfl

/-- The image of `localSchwartzToLp` is dense in $L^2(K^n, \mu_{K^n})$. -/
theorem denseRange_localSchwartzToLp {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) :
    DenseRange (localSchwartzToLp K n) := by
  have hr : Set.range (localSchwartzToLp K n) =
      {g : Lp ℂ 2 (localVecHaar K n) | ∃ (f : (Fin n → K) → ℂ)
        (hf : f ∈ localSchwartz (Fin n → K)),
        g = (localSchwartz_memLp (localVecHaar K n) hf).toLp f} := by
    ext g; simp only [Set.mem_range, Subtype.exists, localSchwartzToLp_apply, Set.mem_ofPred_eq]
    exact ⟨fun ⟨f, hf, hfg⟩ ↦ ⟨f, hf, hfg.symm⟩, fun ⟨f, hf, hfg⟩ ↦ ⟨f, hf, hfg.symm⟩⟩
  change Dense (Set.range (localSchwartzToLp K n))
  rw [hr]; exact (localVecHaar_eq_selfDual_of_poonenTate hχ).2.2

variable (K) in
/-- The Fourier--Plancherel linear equivalence on `localSchwartz (Fin n → K)`. -/
noncomputable def localVecFourierSchwartzEquiv (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    localSchwartz (Fin n → K) ≃ₗ[ℂ] localSchwartz (Fin n → K) where
  toFun f := ⟨localVecFourier K n χ f.val, localVecFourier_mem_localSchwartz hχ f.property⟩
  map_add' f g := Subtype.ext (localVecFourier_add hχ f.property g.property)
  map_smul' c f := Subtype.ext (localVecFourier_smul χ c f.val)
  invFun g := ⟨localVecFourierInv K n χ g.val, localVecFourierInv_mem_localSchwartz hχ g.property⟩
  left_inv f := Subtype.ext (localVecFourierInv_localVecFourier hχ f.property)
  right_inv g := Subtype.ext (localVecFourier_localVecFourierInv hχ g.property)

/-- Underlying function of `localVecFourierSchwartzEquiv K n χ hχ f`. -/
@[simp, grind =]
theorem localVecFourierSchwartzEquiv_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (f : localSchwartz (Fin n → K)) :
    ((localVecFourierSchwartzEquiv K n χ hχ f : localSchwartz (Fin n → K)) :
      (Fin n → K) → ℂ) = localVecFourier K n χ f := by rfl

/-- Underlying function of `(localVecFourierSchwartzEquiv K n χ hχ).symm g`. -/
@[simp, grind =]
theorem localVecFourierSchwartzEquiv_symm_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (g : localSchwartz (Fin n → K)) :
    (((localVecFourierSchwartzEquiv K n χ hχ).symm g : localSchwartz (Fin n → K)) :
      (Fin n → K) → ℂ) = localVecFourierInv K n χ g := by rfl

/-- Isometry of `localVecFourierSchwartzEquiv` with respect to the $L^2$ norm. -/
theorem localVecFourierSchwartzEquiv_isometry {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (f : localSchwartz (Fin n → K)) :
    ‖localSchwartzToLp K n (localVecFourierSchwartzEquiv K n χ hχ f)‖ =
      ‖localSchwartzToLp K n f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [localSchwartzToLp_apply, localSchwartzToLp_apply, norm_sq_toLp_eq_integral,
    norm_sq_toLp_eq_integral, localVecFourierSchwartzEquiv_apply]
  exact localVecFourier_plancherel_schwartz hχ f.property

variable (K) in
/-- The $L^2$ unitary Fourier--Plancherel equivalence
$\mathcal{F}_\chi : L^2(K^n, \mu_{K^n}) \xrightarrow{\sim} L^2(K^n, \mu_{K^n})$. -/
noncomputable def localVecFourierLp (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    Lp ℂ 2 (localVecHaar K n) ≃ₗᵢ[ℂ] Lp ℂ 2 (localVecHaar K n) :=
  (localVecFourierSchwartzEquiv K n χ hχ).extendOfIsometry
    (localSchwartzToLp K n) (localSchwartzToLp K n)
    (denseRange_localSchwartzToLp hχ) (denseRange_localSchwartzToLp hχ)
    (localVecFourierSchwartzEquiv_isometry hχ)

section FourierLpLemmas
variable {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]

/-- On Schwartz--Bruhat functions, `localVecFourierLp` agrees with `localVecFourier`. -/
@[simp, grind =]
theorem localVecFourierLp_of_mem_localSchwartz {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K)) :
    localVecFourierLp K n χ hχ ((localSchwartz_memLp (localVecHaar K n) hf).toLp f) =
      (localSchwartz_memLp (localVecHaar K n) (localVecFourier_mem_localSchwartz hχ hf)).toLp
        (localVecFourier K n χ f) := by
  exact LinearEquiv.extendOfIsometry_eq (localVecFourierSchwartzEquiv K n χ hχ)
    (localSchwartzToLp K n) (localSchwartzToLp K n)
    (denseRange_localSchwartzToLp hχ) (denseRange_localSchwartzToLp hχ)
    (localVecFourierSchwartzEquiv_isometry hχ) ⟨f, hf⟩

/-- On Schwartz--Bruhat functions, `(localVecFourierLp).symm` agrees with `localVecFourierInv`. -/
@[simp, grind =]
theorem localVecFourierLp_symm_of_mem_localSchwartz {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : f ∈ localSchwartz (Fin n → K)) :
    (localVecFourierLp K n χ hχ).symm ((localSchwartz_memLp (localVecHaar K n) hf).toLp f) =
      (localSchwartz_memLp (localVecHaar K n) (localVecFourierInv_mem_localSchwartz hχ hf)).toLp
        (localVecFourierInv K n χ f) := by
  exact LinearEquiv.extendOfIsometry_symm_eq (localVecFourierSchwartzEquiv K n χ hχ)
    (localSchwartzToLp K n) (localSchwartzToLp K n)
    (denseRange_localSchwartzToLp hχ) (denseRange_localSchwartzToLp hχ)
    (localVecFourierSchwartzEquiv_isometry hχ) ⟨f, hf⟩

/-- `localVecFourierLp` preserves $L^2$ norms. -/
theorem localVecFourierLp_norm {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (u : Lp ℂ 2 (localVecHaar K n)) :
    ‖localVecFourierLp K n χ hχ u‖ = ‖u‖ := by
  exact (localVecFourierLp K n χ hχ).norm_map u

/-- `localVecFourierLp` preserves $L^2$ inner products. -/
theorem localVecFourierLp_inner {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (u v : Lp ℂ 2 (localVecHaar K n)) :
    ⟪localVecFourierLp K n χ hχ u, localVecFourierLp K n χ hχ v⟫ = ⟪u, v⟫ := by
  exact (localVecFourierLp K n χ hχ).inner_map_map u v

end FourierLpLemmas
end FourierLp

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_2^2$ -/

section ConcreteWitnesses

/-- Concrete non-vacuity and duality witness on $\mathbb{Q}_2^2$ with `padicStdAddChar 2`. -/
theorem localVecFourier_duality_padic_two_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
    let f₁ : (Fin 2 → ℚ_[2]) → ℂ :=
      (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])).indicator 1
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    have hf₁ : f₁ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen (isCompact_localLatticeBox 2 1)
        (isOpen_localLatticeBox 2 1) 1
    Nontrivial (Fin 2 → ℚ_[2]) ∧
      dotBilin ℚ_[2] 2 ![(2 : ℚ_[2]), 1] ![1, (2 : ℚ_[2])⁻¹] = 5 / 2 ∧
      localVecFourier ℚ_[2] 2 χ f₀ = f₀ ∧
      localVecFourier ℚ_[2] 2 χ f₁ ![(2 : ℚ_[2])⁻¹, 1] = (4 : ℂ)⁻¹ ∧
      localVecFourier ℚ_[2] 2 χ f₁ ![(4 : ℚ_[2])⁻¹, 0] = 0 ∧
      localVecFourierInv ℚ_[2] 2 χ (localVecFourier ℚ_[2] 2 χ f₁) = f₁ ∧
      ‖localVecFourierLp ℚ_[2] 2 χ hχ
        ((localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁)‖ = 1 / 2 := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  let f₁ : (Fin 2 → ℚ_[2]) → ℂ :=
    (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])).indicator 1
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  have hf₁ : f₁ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_localLatticeBox 2 1)
      (isOpen_localLatticeBox 2 1) 1
  have h2_abs : normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) = 2⁻¹ := by
    apply (NNRat.cast_strictMono (K := ℝ)).injective
    have h1 : (‖((2 : ℕ) : ℚ_[2])‖₊ : ℝ) = ((2⁻¹ : ℚ≥0) : ℝ) := by
      change ‖((2 : ℕ) : ℚ_[2])‖ = _; rw [Padic.norm_p]; norm_num
    have h2 : ((normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) : ℝ≥0) : ℝ) = ((2⁻¹ : ℚ≥0) : ℝ) :=
      (congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm 2 2)).trans h1
    exact_mod_cast h2
  have hinv2_abs : normalizedAbsoluteValue ℚ_[2] ((2 : ℚ_[2])⁻¹) = 2 := by
    rw [map_inv₀, h2_abs, inv_inv]
  have hinv4_abs : normalizedAbsoluteValue ℚ_[2] ((4 : ℚ_[2])⁻¹) = 4 := by
    rw [show (4 : ℚ_[2]) = (2 : ℚ_[2]) * 2 by norm_num, mul_inv, map_mul, hinv2_abs]; norm_num
  have hf1_in : localVecFourier ℚ_[2] 2 χ f₁ ![(2 : ℚ_[2])⁻¹, 1] = (4 : ℂ)⁻¹ := by
    have hle : localVecNorm ℚ_[2] ![(2 : ℚ_[2])⁻¹, 1] ≤ (Nat.card 𝓀[ℚ_[2]] : ℚ≥0) ^ (1 : ℤ) := by
      rw [localVecNorm_le_iff, Padic.natCard_residueField 2]; intro i; fin_cases i
      · simp [hinv2_abs]
      · simp
    dsimp only [f₁]
    rw [localVecFourier_indicator_localLatticeBox hχ 1 ![(2 : ℚ_[2])⁻¹, 1],
      ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), Padic.natCard_residueField 2]
    norm_num
  have hf1_out : localVecFourier ℚ_[2] 2 χ f₁ ![(4 : ℚ_[2])⁻¹, 0] = 0 := by
    have hnot : ¬ localVecNorm ℚ_[2] ![(4 : ℚ_[2])⁻¹, 0] ≤
        (Nat.card 𝓀[ℚ_[2]] : ℚ≥0) ^ (1 : ℤ) := by
      rw [Padic.natCard_residueField 2]; intro hle
      have h0 := (localVecNorm_le_iff.mp hle) 0
      simp only [Matrix.cons_val_zero, hinv4_abs, zpow_one, Nat.cast_ofNat] at h0
      exact absurd h0 (by norm_num)
    dsimp only [f₁]
    rw [localVecFourier_indicator_localLatticeBox hχ 1 ![(4 : ℚ_[2])⁻¹, 0],
      ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  have hnorm_f1 :
      ‖localVecFourierLp ℚ_[2] 2 χ hχ
        ((localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁)‖ = 1 / 2 := by
    rw [localVecFourierLp_norm]
    have hsq : ‖(localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁‖ ^ 2 = 1 / 4 := by
      rw [norm_sq_toLp_eq_integral]
      have hint : (fun x : Fin 2 → ℚ_[2] ↦ ‖f₁ x‖ ^ 2) =
          (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])) <;> simp [f₁, hx]
      rw [hint, integral_indicator_const _ (isOpen_localLatticeBox 2 1).measurableSet,
        smul_eq_mul, mul_one, localVecHaar_real_localLatticeBox, Padic.natCard_residueField 2]
      norm_num
    nlinarith [norm_nonneg ((localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁)]
  refine ⟨inferInstance, ?_, localVecFourier_indicator_integerBox hχ, hf1_in, hf1_out,
    localVecFourierInv_localVecFourier hχ hf₁, hnorm_f1⟩
  simp only [dotBilin_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, one_mul]
  norm_num

end ConcreteWitnesses

end LocalFieldAnalysis
