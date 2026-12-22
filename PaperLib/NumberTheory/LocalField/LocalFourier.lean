module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Support

/-!
# Poonen--Tate Local-Field Fourier--Plancherel Duality

This module proves the full nonarchimedean local-field Fourier--Plancherel duality theorem of
Tate's thesis (`TauCeti.poonenTate_local_fourier_plancherel`) and its punctured/zero-integral and
alternating corollaries under standard Lean axioms over any nonarchimedean local field $F$ and
finite-dimensional
space $F^d$, publicly re-exporting `PaperLib.NumberTheory.LocalField.FourierPlancherel`.

Under the standard dot pairing on $F^d$ and an additive character $\psi$ of conductor $c \in
\mathbb{Z}$, the $\psi$-orthogonal lattice of $L_n = (\varpi^n \mathcal{O}_F)^d$ is $L_{c - n}$,
giving two-sided Schwartz--Bruhat inversion and Plancherel under the Haar normalization
$q^{(c/2 - n)d}$. Factoring any nondegenerate bilinear form as $B(x, y) = x \cdot (M y)$ and
rescaling by the square root of the Haar modulus of $M^{-1}$ yields a self-dual Haar measure
$\mu = \mu'$, while coset sampling and shrinking origin neighborhoods give $L^2$-density.

## Main declarations

* `TauCeti.poonenTate_local_fourier_plancherel`: proved under standard Lean axioms, Poonen--Tate
  local-field
  Fourier--Plancherel duality, two-sided Schwartz--Bruhat inversion, Plancherel isometry, and
  $L^2$-density of full and punctured Schwartz spaces for any nondegenerate bilinear pairing $B$.
* `TauCeti.localFourierTransform_zeroIntegral_bijective_punctured`,
  `TauCeti.localFourierTransform_zeroIntegral_dense`,
  `TauCeti.localFourierTransform_alt_involutive`: $L^2$-isometric bijection
  $\mathcal{S}_0(F^d, \mu) \simeq_{\mathbb{C}} C_c^\infty(F^d \setminus \{0\})$, $L^2$-density of
  $\mathcal{S}_0(F^d, \mu)$ for $d \ge 1$, and self-dual involutivity for alternating pairings.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace TauCeti

/-! ### Standard Dot-Product Fourier Inversion and Plancherel Isometry -/

section DotBilinAlgebra

variable {F : Type*} [CommRing F]

private noncomputable def dotBilin (d : ℕ) : LinearMap.BilinForm F (Fin d → F) :=
  Matrix.toBilin' (1 : Matrix (Fin d) (Fin d) F)

private lemma dotBilin_apply {d : ℕ} (x y : Fin d → F) :
    dotBilin (F := F) d x y = ∑ i : Fin d, x i * y i := by
  rw [dotBilin, Matrix.toBilin'_apply', Matrix.one_mulVec]; rfl

private lemma dotBilin_comm {d : ℕ} (x y : Fin d → F) :
    dotBilin (F := F) d x y = dotBilin (F := F) d y x := by simp_rw [dotBilin_apply, mul_comm]

private lemma neg_dotBilin_flip (d : ℕ) : -(dotBilin (F := F) d).flip = -dotBilin (F := F) d :=
  LinearMap.BilinForm.ext fun x y ↦ by
    change -(dotBilin (F := F) d y x) = -(dotBilin (F := F) d x y); rw [dotBilin_comm]

private lemma dotBilin_single_left {d : ℕ} (i : Fin d) (a : F) (y : Fin d → F) :
    dotBilin (F := F) d (Pi.single i a) y = a * y i := by
  rw [dotBilin_apply, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

end DotBilinAlgebra

section DotBilinFourier

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma mem_localLatticeBox_sub_iff_forall_addChar_dotBilin_eq_one {d : ℕ}
    {ψ : AddChar F ℂ} {c : ℤ} (hc_triv : ∀ z ∈ valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1) (n : ℤ) (y : Fin d → F) :
    (∀ x ∈ localLatticeBox F d n, ψ (dotBilin (F := F) d x y) = 1) ↔
      y ∈ localLatticeBox F d (c - n) := by
  refine ⟨fun hy ↦ mem_localLatticeBox_iff.mpr fun i ↦ ?_, fun hy x hx ↦ ?_⟩
  · by_contra hyi
    have hyi_ne : y i ≠ 0 := fun h0 ↦ hyi (h0 ▸ zero_mem_valuationBall _)
    set k : ℤ := (normalizedValuation F (Units.mk0 (y i) hyi_ne)).toAdd
    have hk_lt : k < c - n := by
      by_contra hge; push Not at hge; refine hyi (Or.inr ?_)
      have hc := normalizedValuationWithZero_coe (Units.mk0 (y i) hyi_ne)
      rw [Units.val_mk0] at hc
      rw [hc, ← ofAdd_toAdd (normalizedValuation F (Units.mk0 (y i) hyi_ne)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact WithZero.exp_le_exp.mpr hge
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hc_nontriv
    set u : F := x₀ * ((Units.mk0 (y i) hyi_ne)⁻¹ : Fˣ)
    have hinv_mem : (((Units.mk0 (y i) hyi_ne)⁻¹ : Fˣ) : F) ∈ valuationBall F (-k) := by
      rw [mem_valuationBall_iff]; right
      rw [normalizedValuationWithZero_coe, map_inv, ← ofAdd_toAdd (normalizedValuation F _),
        ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]
    have hu_mem : u ∈ valuationBall F n :=
      (mul_mem_valuationBall hx₀_mem hinv_mem).imp id
        (WithZero.exp_le_exp.mpr (by omega : n ≤ (c - 1) + (-k))).trans
    have hsingle : Pi.single i u ∈ localLatticeBox F d n :=
      mem_localLatticeBox_iff.mpr fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using hu_mem
        · rw [Pi.single_eq_of_ne hji]; exact zero_mem_valuationBall n
    have heval := hy (Pi.single i u) hsingle
    rw [dotBilin_single_left, show u * y i = x₀ by
      dsimp only [u]; rw [mul_assoc]
      change x₀ * (((Units.mk0 (y i) hyi_ne)⁻¹ : Fˣ) * (Units.mk0 (y i) hyi_ne : Fˣ) : F) = x₀
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]] at heval
    exact hx₀_ne heval
  · rw [dotBilin_apply]
    refine hc_triv _ (show (∑ i : Fin d, x i * y i) ∈ valuationBallAddSubgroup F c from
      sum_mem fun i _ ↦ ?_)
    have hxy := mul_mem_valuationBall (mem_localLatticeBox_iff.mp hx i)
      (mem_localLatticeBox_iff.mp hy i)
    rwa [show n + (c - n) = c by ring] at hxy

private lemma setIntegral_localLatticeBox_addChar_dotBilin {d : ℕ}
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)] {ψ : AddChar F ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] (n : ℤ) (y : Fin d → F) :
    ∫ x in (localLatticeBox F d n : Set (Fin d → F)), ψ (dotBilin (F := F) d x y) ∂μ =
      (localLatticeBox F d (c - n) : Set (Fin d → F)).indicator
        (fun _ ↦ (μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ)) y := by
  set L := localLatticeBox F d n
  by_cases hy : y ∈ localLatticeBox F d (c - n)
  · rw [Set.indicator_of_mem hy,
      setIntegral_congr_fun (isOpen_localLatticeBox (F := F) d n).measurableSet
        ((mem_localLatticeBox_sub_iff_forall_addChar_dotBilin_eq_one hc_triv hc_nontriv n y).mpr
          hy),
      setIntegral_const, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hy]
    have hnot := mt
      (mem_localLatticeBox_sub_iff_forall_addChar_dotBilin_eq_one hc_triv hc_nontriv n y).mp hy
    push Not at hnot; rcases hnot with ⟨u, huL, huy_ne⟩
    set I : ℂ := ∫ x in (L : Set (Fin d → F)), ψ (dotBilin (F := F) d x y) ∂μ
    have hshift : ψ (dotBilin (F := F) d u y) * I = I := by
      dsimp only [I]; rw [← integral_const_mul]
      simp_rw [show ∀ x : Fin d → F, ψ (dotBilin (F := F) d u y) * ψ (dotBilin (F := F) d x y) =
          ψ (dotBilin (F := F) d (x + u) y) from fun x ↦ by
        rw [map_add, LinearMap.add_apply, add_comm (dotBilin (F := F) d x y),
          AddChar.map_add_eq_mul]]
      have hL_meas : MeasurableSet (L : Set (Fin d → F)) :=
        (isOpen_localLatticeBox (F := F) d n).measurableSet
      rw [← integral_indicator hL_meas, ← integral_indicator hL_meas]
      have hind_shift (x : Fin d → F) :
          (L : Set (Fin d → F)).indicator (fun z ↦ ψ (dotBilin (F := F) d (z + u) y)) x =
          (L : Set (Fin d → F)).indicator (fun z ↦ ψ (dotBilin (F := F) d z y)) (x + u) := by
        have hmem_iff : x ∈ L ↔ x + u ∈ L :=
          ⟨fun hx ↦ L.add_mem hx huL, fun hxu ↦ by simpa using L.sub_mem hxu huL⟩
        by_cases hx : x ∈ L <;> simp [hx, hmem_iff.mp, mt hmem_iff.mpr]
      simp_rw [hind_shift]
      exact integral_add_right_eq_self
        ((L : Set (Fin d → F)).indicator fun z ↦ ψ (dotBilin (F := F) d z y)) u
    exact (mul_eq_zero.mp (show (ψ (dotBilin (F := F) d u y) - 1) * I = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr huy_ne)

private lemma localFourierTransform_coset_indicator_dotBilin {d : ℕ}
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)] {ψ : AddChar F ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] (n : ℤ) (a y : Fin d → F) :
    localFourierTransform (dotBilin (F := F) d) ψ μ
      ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℂ)) y =
      (μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) * ψ (dotBilin (F := F) d a y) *
        (localLatticeBox F d (c - n) : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℂ)) y := by
  rw [localFourierTransform_def]
  have hind_mul (x : Fin d → F) :
      (a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator (fun _ ↦ (1 : ℂ)) x *
          ψ (dotBilin (F := F) d x y) =
        (localLatticeBox F d n : Set (Fin d → F)).indicator
          (fun u ↦ ψ (dotBilin (F := F) d (a + u) y)) (x + -a) := by
    have hmem : x ∈ a +ᵥ (localLatticeBox F d n : Set (Fin d → F)) ↔
        x + -a ∈ localLatticeBox F d n := by
      simp only [mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
      exact ⟨fun ⟨u, hu, hxu⟩ ↦ hxu ▸ by simpa using hu, fun hu ↦ ⟨x + -a, hu, by abel⟩⟩
    by_cases hx : x ∈ a +ᵥ (localLatticeBox F d n : Set (Fin d → F))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx), one_mul]
      congr 2; abel_nf
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx), zero_mul]
  simp_rw [hind_mul]
  rw [integral_add_right_eq_self
      ((localLatticeBox F d n : Set (Fin d → F)).indicator
        fun u ↦ ψ (dotBilin (F := F) d (a + u) y)) (-a),
    integral_indicator (isOpen_localLatticeBox (F := F) d n).measurableSet]
  simp_rw [show ∀ u : Fin d → F, ψ (dotBilin (F := F) d (a + u) y) =
      ψ (dotBilin (F := F) d a y) * ψ (dotBilin (F := F) d u y) from fun u ↦ by
    rw [map_add, LinearMap.add_apply, AddChar.map_add_eq_mul]]
  rw [integral_const_mul, setIntegral_localLatticeBox_addChar_dotBilin hc_triv hc_nontriv μ n y]
  by_cases hy : y ∈ (localLatticeBox F d (c - n) : Set (Fin d → F))
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

private lemma localFourierTransform_char_indicator_neg_dotBilin {d : ℕ}
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)] {ψ : AddChar F ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] (m : ℤ) (a z : Fin d → F) :
    localFourierTransform (-(dotBilin (F := F) d).flip) ψ μ
      (fun y ↦ ψ (dotBilin (F := F) d a y) *
        (localLatticeBox F d m : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℂ)) y) z =
      (μ.real (localLatticeBox F d m : Set (Fin d → F)) : ℂ) *
        (a +ᵥ (localLatticeBox F d (c - m) : Set (Fin d → F))).indicator
          (fun _ ↦ (1 : ℂ)) z := by
  rw [neg_dotBilin_flip, localFourierTransform_def]
  have hind (y : Fin d → F) :
      (ψ (dotBilin (F := F) d a y) *
          (localLatticeBox F d m : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℂ)) y) *
          ψ ((-dotBilin (F := F) d) y z) =
        (localLatticeBox F d m : Set (Fin d → F)).indicator
          (fun u ↦ ψ (dotBilin (F := F) d u (a - z))) y := by
    have hphase : ψ (dotBilin (F := F) d a y) * ψ ((-dotBilin (F := F) d) y z) =
        ψ (dotBilin (F := F) d y (a - z)) := by
      change ψ (dotBilin (F := F) d a y) * ψ (-(dotBilin (F := F) d y z)) = _
      rw [dotBilin_comm a y, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
        ← map_sub (dotBilin (F := F) d y)]
    by_cases hy : y ∈ (localLatticeBox F d m : Set (Fin d → F))
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one, hphase]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_mul]
  simp_rw [hind]
  rw [integral_indicator (isOpen_localLatticeBox (F := F) d m).measurableSet,
    setIntegral_localLatticeBox_addChar_dotBilin hc_triv hc_nontriv μ m (a - z)]
  have hmem_iff : a - z ∈ (localLatticeBox F d (c - m) : Set (Fin d → F)) ↔
      z ∈ a +ᵥ (localLatticeBox F d (c - m) : Set (Fin d → F)) := by
    simp only [mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    exact ⟨fun haz ↦ ⟨z - a, by simpa using (localLatticeBox F d (c - m)).neg_mem haz, by abel⟩,
      fun ⟨u, hu, hzu⟩ ↦ hzu ▸ by simpa using (localLatticeBox F d (c - m)).neg_mem hu⟩
  by_cases hz : z ∈ a +ᵥ (localLatticeBox F d (c - m) : Set (Fin d → F))
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem_iff.mpr hz), mul_one]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem_iff.mp hz), mul_zero]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma sum_smul_coset_indicator_of_mem {α : Type*} [Semiring α] {d : ℕ}
    {s : Finset (Fin d → F)} {L : Set (Fin d → F)}
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a +ᵥ L) (b +ᵥ L))
    {M : Type*} [AddCommMonoid M] [Module α M] (c : (Fin d → F) → α) (one : M)
    {a x : Fin d → F} (ha : a ∈ s) (hxa : x ∈ a +ᵥ L) :
    (∑ b ∈ s, c b • (b +ᵥ L).indicator (fun _ ↦ one)) x = c a • one := by
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · rw [Pi.smul_apply, Set.indicator_of_mem hxa]
  · intro b hb hba
    rw [Pi.smul_apply, Set.indicator_of_notMem
      (Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hxa), smul_zero]
  · exact fun ha' ↦ (ha' ha).elim

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma sum_smul_coset_indicator_of_notMem {α : Type*} [Semiring α] {d : ℕ}
    {s : Finset (Fin d → F)} {L : Set (Fin d → F)} {M : Type*} [AddCommMonoid M] [Module α M]
    (c : (Fin d → F) → α) (one : M) {x : Fin d → F} (hx : ∀ a ∈ s, x ∉ a +ᵥ L) :
    (∑ b ∈ s, c b • (b +ᵥ L).indicator (fun _ ↦ one)) x = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ by
    rw [Pi.smul_apply, Set.indicator_of_notMem (hx a ha), smul_zero]

private lemma mem_localSchwartz_smul_coset_indicator {d : ℕ} (c : ℂ) (a : Fin d → F) (n : ℤ) :
    (c • ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℂ))) ∈
      localSchwartz (Fin d → F) :=
  (localSchwartz (Fin d → F)).smul_mem c (localSchwartz_indicator_isCompact_isOpen
    ((isCompact_localLatticeBox (F := F) d n).vadd a)
    ((isOpen_localLatticeBox (F := F) d n).vadd a) 1)

private lemma exists_coset_sum_of_mem_localSchwartz {d : ℕ}
    {f : (Fin d → F) → ℂ} (hf : f ∈ localSchwartz (Fin d → F)) :
    ∃ (n : ℤ) (s : Finset (Fin d → F)),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a +ᵥ (localLatticeBox F d n : Set (Fin d → F)))
        (b +ᵥ (localLatticeBox F d n : Set (Fin d → F)))) ∧
      f = ∑ a ∈ s, f a • ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator
        fun _ ↦ (1 : ℂ)) := by
  classical
  rcases mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
  have hconst_nhds (x : Fin d → F) : ∃ m : ℤ, ∀ u ∈ localLatticeBox F d m, f (x + u) = f x := by
    have hev : {y : Fin d → F | f y = f x} ∈ 𝓝 (x + 0) := by
      rw [add_zero]; exact hf_lc.eventually_eq x
    have hcont : ContinuousAt (fun u : Fin d → F ↦ x + u) 0 :=
      (continuous_const.add continuous_id).continuousAt
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero (hcont.preimage_mem_nhds hev)
    exact ⟨m, fun u hu ↦ hm hu⟩
  choose m hm using hconst_nhds
  obtain ⟨t₀, -, ht₀_cover⟩ := hf_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ (localLatticeBox F d (m x) : Set (Fin d → F))) fun x _ ↦
    ((isOpen_localLatticeBox (F := F) d (m x)).vadd x).mem_nhds ⟨0, zero_mem _, add_zero x⟩
  let n : ℤ := (insert (0 : Fin d → F) t₀).sup' (Finset.insert_nonempty _ t₀) m
  have hf_inv (x : Fin d → F) {u : Fin d → F} (hu : u ∈ localLatticeBox F d n) :
      f (x + u) = f x := by
    by_cases hx_cov : ∃ z ∈ t₀, x ∈ z +ᵥ (localLatticeBox F d (m z) : Set (Fin d → F))
    · rcases hx_cov with ⟨z, hz, v, hv, rfl⟩
      have hu_mz := localLatticeBox_antitone d (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
      change f ((z + v) + u) = f (z + v)
      rw [add_assoc, hm z (v + u) ((localLatticeBox F d (m z)).add_mem hv hu_mz), hm z v hv]
    · have hx0 : f x = 0 := by_contra fun hfx ↦ by
        rcases mem_iUnion₂.mp (ht₀_cover (subset_tsupport f hfx)) with ⟨z, hz, hxz⟩
        exact hx_cov ⟨z, hz, hxz⟩
      have hxu0 : f (x + u) = 0 := by_contra fun hfxu ↦ by
        rcases mem_iUnion₂.mp (ht₀_cover (subset_tsupport f hfxu)) with ⟨z, hz, v, hv, hzv⟩
        have hu_mz :=
          localLatticeBox_antitone d (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
        refine hx_cov ⟨z, hz, v - u, (localLatticeBox F d (m z)).sub_mem hv hu_mz, ?_⟩
        dsimp only at hzv ⊢; rw [vadd_eq_add] at hzv ⊢
        calc z + (v - u) = (z + v) - u := by abel
          _ = (x + u) - u := by rw [hzv]
          _ = x := by abel
      rw [hxu0, hx0]
  obtain ⟨s, -, hdisj, hcov⟩ := exists_coset_representatives_localLatticeBox hf_supp.isCompact n
  refine ⟨n, s, hdisj, funext fun x ↦ ?_⟩
  by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ (localLatticeBox F d n : Set (Fin d → F))
  · rcases hxs with ⟨a, ha, hxa⟩
    rw [sum_smul_coset_indicator_of_mem hdisj f 1 ha hxa, smul_eq_mul, mul_one]
    rcases hxa with ⟨u, hu, rfl⟩; exact hf_inv a hu
  · push Not at hxs
    rw [sum_smul_coset_indicator_of_notMem f 1 hxs]
    exact by_contra fun hfx ↦ by
      rcases hcov x (subset_tsupport f hfx) with ⟨a, ha, h⟩; exact hxs a ha h

private lemma localFourierTransform_sum {d : ℕ}
    [MeasurableSpace (Fin d → F)] [OpensMeasurableSpace (Fin d → F)]
    (B : LinearMap.BilinForm F (Fin d → F)) {ψ : AddChar F ℂ} (hψ : Continuous ψ)
    (μ : Measure (Fin d → F)) [IsFiniteMeasureOnCompacts μ] {ι : Type*} (s : Finset ι)
    {g : ι → (Fin d → F) → ℂ} (hg : ∀ i ∈ s, g i ∈ localSchwartz (Fin d → F)) :
    localFourierTransform B ψ μ (∑ i ∈ s, g i) = ∑ i ∈ s, localFourierTransform B ψ μ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext y; rw [Finset.sum_empty, Finset.sum_empty, localFourierTransform_def]; simp
  | @insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ∈ localSchwartz (Fin d → F) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, localFourierTransform_add B hψ μ (hg a (Finset.mem_insert_self a s))
      (sum_mem hgs), ih hgs, Finset.sum_insert ha]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma localFourierTransform_smul_measure {d : ℕ} [MeasurableSpace (Fin d → F)]
    (B : LinearMap.BilinForm F (Fin d → F)) (ψ : AddChar F ℂ) (c : ℝ≥0)
    (μ : Measure (Fin d → F)) (f : (Fin d → F) → ℂ) :
    localFourierTransform B ψ ((c : ℝ≥0∞) • μ) f =
      ((c : ℝ) : ℂ) • localFourierTransform B ψ μ f := by
  ext y; rw [localFourierTransform_def, Pi.smul_apply, localFourierTransform_def,
    integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, smul_eq_mul]

private lemma mem_localSchwartz_char_mul_indicator_localLatticeBox {d : ℕ}
    {ψ : AddChar F ℂ} {c : ℤ} (hc_triv : ∀ z ∈ valuationBall F c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1) (m : ℤ) (a : Fin d → F) :
    (fun y : Fin d → F ↦ ψ (dotBilin (F := F) d a y) *
      (localLatticeBox F d m : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℂ)) y) ∈
      localSchwartz (Fin d → F) := by
  obtain ⟨r, ha_r⟩ := exists_mem_localLatticeBox a
  have hlc_char : IsLocallyConstant (fun y : Fin d → F ↦ ψ (dotBilin (F := F) d a y)) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro y₀
    filter_upwards [((isOpen_localLatticeBox (F := F) d (c - r)).vadd y₀).mem_nhds
      ⟨0, zero_mem _, add_zero y₀⟩] with y hy
    rcases hy with ⟨u, hu, rfl⟩; dsimp only
    rw [vadd_eq_add, map_add (dotBilin (F := F) d a), AddChar.map_add_eq_mul,
      (mem_localLatticeBox_sub_iff_forall_addChar_dotBilin_eq_one hc_triv hc_nontriv r u).mpr
        hu a ha_r, mul_one]
  rcases mem_localSchwartz_iff.mp (localSchwartz_indicator_isCompact_isOpen
    (isCompact_localLatticeBox (F := F) d m) (isOpen_localLatticeBox (F := F) d m) (1 : ℂ)) with
    ⟨hind_lc, hind_supp⟩
  exact mem_localSchwartz_iff.mpr ⟨hlc_char.mul hind_lc, hind_supp.mul_left⟩

private lemma isSmoothUnitaryAddChar_neg {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    IsSmoothUnitaryAddChar (ψ.compAddMonoidHom (-AddMonoidHom.id F)) := by
  rw [isSmoothUnitaryAddChar_iff] at hψ ⊢
  obtain ⟨x₀, hx₀⟩ := hψ.2.2
  exact ⟨hψ.1.comp continuous_neg, fun x ↦ hψ.2.1 (-x), -x₀,
    by change ψ (-(-x₀)) ≠ 1; rwa [neg_neg]⟩

variable (F) in
private noncomputable def stdAddHaar (d : ℕ) [MeasurableSpace (Fin d → F)]
    [BorelSpace (Fin d → F)] : Measure (Fin d → F) :=
  addHaarMeasure ⟨⟨integerBox F (Fin d), isCompact_integerBox⟩, by
    rw [isOpen_integerBox.interior_eq]; exact ⟨0, mem_integerBox.mpr fun _ ↦ zero_mem _⟩⟩

private instance isAddHaarMeasure_stdAddHaar (d : ℕ)
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)] :
    (stdAddHaar F d).IsAddHaarMeasure := isAddHaarMeasure_addHaarMeasure _

private lemma stdAddHaar_integerBox (d : ℕ)
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)] :
    stdAddHaar F d (integerBox F (Fin d)) = 1 := addHaarMeasure_self

private lemma exists_selfDual_addHaar_dotBilin (d : ℕ)
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    ∃ (μ : Measure (Fin d → F)), μ.IsAddHaarMeasure ∧
      (∀ f ∈ localSchwartz (Fin d → F),
        localFourierTransform (dotBilin (F := F) d) ψ μ f ∈ localSchwartz (Fin d → F) ∧
        localFourierTransform (-(dotBilin (F := F) d).flip) ψ μ f ∈ localSchwartz (Fin d → F) ∧
        localFourierTransform (-(dotBilin (F := F) d).flip) ψ μ
          (localFourierTransform (dotBilin (F := F) d) ψ μ f) = f ∧
        localFourierTransform (dotBilin (F := F) d) ψ μ
          (localFourierTransform (-(dotBilin (F := F) d).flip) ψ μ f) = f) ∧
      (∀ f ∈ localSchwartz (Fin d → F),
        ∫ y, ‖localFourierTransform (dotBilin (F := F) d) ψ μ f y‖ ^ 2 ∂μ =
          ∫ x, ‖f x‖ ^ 2 ∂μ) := by
  obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ.exists_conductor
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  let μ₀ := stdAddHaar F d
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  set α_real : ℝ := Real.sqrt (((Nat.card 𝓀[F] : ℝ) ^ c) ^ d)
  have hα_pos : 0 < α_real := Real.sqrt_pos.mpr (pow_pos (zpow_pos hq_pos c) d)
  let α_nn : ℝ≥0 := Real.toNNReal α_real
  have hα_coe : (α_nn : ℝ) = α_real := Real.coe_toNNReal α_real hα_pos.le
  let μ : Measure (Fin d → F) := (α_nn : ℝ≥0∞) • μ₀
  have hμ_haar : μ.IsAddHaarMeasure :=
    IsAddHaarMeasure.nnreal_smul μ₀ (by intro h0; rw [h0] at hα_coe; linarith [NNReal.coe_zero])
  have hμ_lat (n : ℤ) : μ.real (localLatticeBox F d n : Set (Fin d → F)) =
      α_real * (((Nat.card 𝓀[F] : ℝ) ^ (-n : ℤ)) ^ d) := by
    dsimp only [μ]
    rw [Measure.real, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      hα_coe, ← Measure.real,
      measureReal_addHaar_localLatticeBox_eq (stdAddHaar_integerBox d) n]
  have hprod_one (n : ℤ) : μ.real (localLatticeBox F d n : Set (Fin d → F)) *
      μ.real (localLatticeBox F d (c - n) : Set (Fin d → F)) = 1 := by
    rw [hμ_lat n, hμ_lat (c - n)]
    have hα_sq : α_real * α_real = ((Nat.card 𝓀[F] : ℝ) ^ c) ^ d :=
      Real.mul_self_sqrt (pow_nonneg (zpow_nonneg hq_pos.le c) d)
    calc (α_real * (((Nat.card 𝓀[F] : ℝ) ^ (-n : ℤ)) ^ d)) *
          (α_real * (((Nat.card 𝓀[F] : ℝ) ^ (-(c - n) : ℤ)) ^ d))
      _ = (α_real * α_real) * ((((Nat.card 𝓀[F] : ℝ) ^ (-n : ℤ)) *
            ((Nat.card 𝓀[F] : ℝ) ^ (-(c - n) : ℤ))) ^ d) := by rw [mul_pow]; ring
      _ = (((Nat.card 𝓀[F] : ℝ) ^ c) * ((Nat.card 𝓀[F] : ℝ) ^ (-c : ℤ))) ^ d := by
            rw [hα_sq, ← zpow_add₀ hq_pos.ne', show -n + -(c - n) = -c by ring, mul_pow]
      _ = 1 := by rw [← zpow_add₀ hq_pos.ne', add_neg_cancel, zpow_zero, one_pow]
  have hfwd_inv (ψ' : AddChar F ℂ) (hψ' : IsSmoothUnitaryAddChar ψ')
      (hc' : (∀ z ∈ valuationBall F c, ψ' z = 1) ∧ ∃ x₀ ∈ valuationBall F (c - 1), ψ' x₀ ≠ 1)
      (f : (Fin d → F) → ℂ) (hf : f ∈ localSchwartz (Fin d → F)) :
      localFourierTransform (dotBilin (F := F) d) ψ' μ f ∈ localSchwartz (Fin d → F) ∧
      localFourierTransform (-(dotBilin (F := F) d).flip) ψ' μ
        (localFourierTransform (dotBilin (F := F) d) ψ' μ f) = f := by
    have hψ'_cont : Continuous ψ' := (isSmoothUnitaryAddChar_iff.mp hψ').1
    obtain ⟨n, s, _, hf_eq⟩ := exists_coset_sum_of_mem_localSchwartz hf
    have hcoset_ft (a : Fin d → F) : localFourierTransform (dotBilin (F := F) d) ψ' μ
        ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℂ)) =
        (μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) •
          fun y ↦ ψ' (dotBilin (F := F) d a y) *
            (localLatticeBox F d (c - n) : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℂ)) y := by
      ext y; rw [localFourierTransform_coset_indicator_dotBilin hc'.1 hc'.2 μ n a y]
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hF_sum : localFourierTransform (dotBilin (F := F) d) ψ' μ f =
        ∑ a ∈ s, f a • localFourierTransform (dotBilin (F := F) d) ψ' μ
          ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℂ)) := by
      conv_lhs => rw [hf_eq]
      rw [localFourierTransform_sum (dotBilin (F := F) d) hψ'_cont μ s
        fun a _ ↦ mem_localSchwartz_smul_coset_indicator (f a) a n]
      exact Finset.sum_congr rfl fun a _ ↦ localFourierTransform_smul _ _ _ _ _
    have hF_term (a : Fin d → F) (ha : a ∈ s) :
        (f a • localFourierTransform (dotBilin (F := F) d) ψ' μ
          ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℂ))) ∈
          localSchwartz (Fin d → F) := by
      rw [hcoset_ft a]
      exact (localSchwartz (Fin d → F)).smul_mem (f a) ((localSchwartz (Fin d → F)).smul_mem _
        (mem_localSchwartz_char_mul_indicator_localLatticeBox hc'.1 hc'.2 (c - n) a))
    refine ⟨hF_sum ▸ sum_mem hF_term, ?_⟩
    rw [hF_sum, localFourierTransform_sum (-(dotBilin (F := F) d).flip) hψ'_cont μ s hF_term]
    conv_rhs => rw [hf_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [localFourierTransform_smul, hcoset_ft a, localFourierTransform_smul]; congr 1
    ext z; rw [Pi.smul_apply,
      localFourierTransform_char_indicator_neg_dotBilin hc'.1 hc'.2 μ (c - n) a z,
      smul_eq_mul, ← mul_assoc, show c - (c - n) = n by ring,
      (by exact_mod_cast hprod_one n :
        (μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) *
          (μ.real (localLatticeBox F d (c - n) : Set (Fin d → F)) : ℂ) = 1), one_mul]
  let ψ_neg : AddChar F ℂ := ψ.compAddMonoidHom (-AddMonoidHom.id F)
  have hc_neg : (∀ z ∈ valuationBall F c, ψ_neg z = 1) ∧
      ∃ x₀ ∈ valuationBall F (c - 1), ψ_neg x₀ ≠ 1 := by
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hc_nontriv
    exact ⟨fun z hz ↦ hc_triv (-z) (neg_mem_valuationBall hz),
      -x₀, neg_mem_valuationBall hx₀_mem, by change ψ (-(-x₀)) ≠ 1; rwa [neg_neg]⟩
  refine ⟨μ, hμ_haar, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have h1 := hfwd_inv ψ hψ ⟨hc_triv, hc_nontriv⟩ f hf
    have h2 := hfwd_inv ψ_neg (isSmoothUnitaryAddChar_neg hψ) hc_neg f hf
    have heq_bwd (g : (Fin d → F) → ℂ) :
        localFourierTransform (-(dotBilin (F := F) d).flip) ψ μ g =
          localFourierTransform (dotBilin (F := F) d) ψ_neg μ g := by
      rw [neg_dotBilin_flip]; ext y
      rw [localFourierTransform_def, localFourierTransform_def]
      simp only [LinearMap.neg_apply]; rfl
    have heq_fwd (g : (Fin d → F) → ℂ) :
        localFourierTransform (-(dotBilin (F := F) d).flip) ψ_neg μ g =
          localFourierTransform (dotBilin (F := F) d) ψ μ g := by
      rw [neg_dotBilin_flip]; ext y
      rw [localFourierTransform_def, localFourierTransform_def]; congr 1; ext x; congr 1
      change ψ (-(-(dotBilin (F := F) d x y))) = ψ (dotBilin (F := F) d x y); rw [neg_neg]
    rw [← heq_bwd f, heq_fwd] at h2
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · obtain ⟨hG_mem, hG_inv⟩ := hfwd_inv ψ hψ ⟨hc_triv, hc_nontriv⟩ f hf
    set G := localFourierTransform (dotBilin (F := F) d) ψ μ f
    obtain ⟨n, s, hdisj, hf_eq⟩ := exists_coset_sum_of_mem_localSchwartz hf
    have hG_sum (y : Fin d → F) : G y =
        (μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) *
          (localLatticeBox F d (c - n) : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℂ)) y *
          ∑ a ∈ s, f a * ψ (dotBilin (F := F) d a y) := by
      have hF_sum : G = ∑ a ∈ s, f a • localFourierTransform (dotBilin (F := F) d) ψ μ
          ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℂ)) := by
        dsimp only [G]; conv_lhs => rw [hf_eq]
        rw [localFourierTransform_sum (dotBilin (F := F) d) hψ_cont μ s
          fun a _ ↦ mem_localSchwartz_smul_coset_indicator (f a) a n]
        exact Finset.sum_congr rfl fun a _ ↦ localFourierTransform_smul _ _ _ _ _
      rw [hF_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul,
        localFourierTransform_coset_indicator_dotBilin hc_triv hc_nontriv μ n a y]; ring
    have hrhs_pt (x : Fin d → F) : ‖f x‖ ^ 2 = (∑ a ∈ s, (‖f a‖ ^ 2) •
        ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℝ))) x := by
      by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ (localLatticeBox F d n : Set (Fin d → F))
      · rcases hxs with ⟨a, ha, hxa⟩
        have hfx : f x = f a := by
          conv_lhs => rw [hf_eq]
          rw [sum_smul_coset_indicator_of_mem hdisj f 1 ha hxa, smul_eq_mul, mul_one]
        rw [hfx, sum_smul_coset_indicator_of_mem hdisj (fun b ↦ ‖f b‖ ^ 2) 1 ha hxa,
          smul_eq_mul, mul_one]
      · push Not at hxs
        have hfx0 : f x = 0 := by
          conv_lhs => rw [hf_eq]
          exact sum_smul_coset_indicator_of_notMem f 1 hxs
        rw [hfx0, norm_zero, sq, zero_mul,
          sum_smul_coset_indicator_of_notMem (fun b ↦ ‖f b‖ ^ 2) 1 hxs]
    have hrhs : ∫ x, ‖f x‖ ^ 2 ∂μ =
        μ.real (localLatticeBox F d n : Set (Fin d → F)) * ∑ a ∈ s, ‖f a‖ ^ 2 := by
      have hint_term (a : Fin d → F) (ha : a ∈ s) : Integrable (fun x ↦ ‖f a‖ ^ 2 *
          (a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
        Integrable.const_mul ((integrableOn_const
          ((isCompact_localLatticeBox (F := F) d n).vadd a).measure_ne_top).integrable_indicator
          ((isOpen_localLatticeBox (F := F) d n).vadd a).measurableSet) _
      simp_rw [show ∀ x, (∑ a ∈ s, (‖f a‖ ^ 2) •
          ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℝ))) x =
          ∑ a ∈ s, ‖f a‖ ^ 2 * (a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator
            (fun _ ↦ (1 : ℝ)) x from fun x ↦ by simp [Finset.sum_apply]] at hrhs_pt
      rw [integral_congr_ae (Filter.Eventually.of_forall hrhs_pt),
        integral_finsetSum s hint_term, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul,
        integral_indicator_const _ ((isOpen_localLatticeBox (F := F) d n).vadd a).measurableSet,
        smul_eq_mul, mul_one, measureReal_def, measure_vadd, ← measureReal_def, mul_comm]
    have hlhs_complex : ((∫ y, ‖G y‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((μ.real (localLatticeBox F d n : Set (Fin d → F)) * ∑ a ∈ s, ‖f a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      have hpt (y : Fin d → F) : ((‖G y‖ ^ 2 : ℝ) : ℂ) =
          ∑ a ∈ s, ((μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) * star (f a)) *
            (G y * ψ ((-(dotBilin (F := F) d).flip) y a)) := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← RCLike.star_def, mul_comm (star (G y)) (G y)]
        by_cases hy : y ∈ (localLatticeBox F d (c - n) : Set (Fin d → F))
        · have hstar_G : star (G y) = (μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) *
              ∑ a ∈ s, star (f a) * ψ (dotBilin (F := F) d (-a) y) := by
            rw [hG_sum y, Set.indicator_of_mem hy, mul_one, star_mul, RCLike.star_def,
              Complex.conj_ofReal, ← RCLike.star_def, star_sum, mul_comm]
            congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [star_mul, ← hψ.apply_neg, ← LinearMap.neg_apply, ← map_neg (dotBilin (F := F) d),
              mul_comm]
          rw [hstar_G, ← mul_assoc, mul_comm (G y), mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [neg_dotBilin_flip]
          change (μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) *
              (G y * (star (f a) * ψ (dotBilin (F := F) d (-a) y))) =
            ((μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) * star (f a)) *
              (G y * ψ (-(dotBilin (F := F) d y a)))
          rw [map_neg (dotBilin (F := F) d), LinearMap.neg_apply, dotBilin_comm a y]; ring
        · have hGy0 : G y = 0 := by rw [hG_sum y, Set.indicator_of_notMem hy, mul_zero, zero_mul]
          simp [hGy0]
      rcases mem_localSchwartz_iff.mp hG_mem with ⟨hG_lc, hG_supp⟩
      have hint_a (a : Fin d → F) (ha : a ∈ s) :
          Integrable (fun y ↦ ((μ.real (localLatticeBox F d n : Set (Fin d → F)) : ℂ) *
            star (f a)) * (G y * ψ ((-(dotBilin (F := F) d).flip) y a))) μ := by
        refine Integrable.const_mul ?_ _
        have hcont : Continuous (fun y ↦ G y * ψ ((-(dotBilin (F := F) d).flip) y a)) := by
          refine hG_lc.continuous.mul (hψ_cont.comp ?_)
          have hlin : (fun y : Fin d → F ↦ (-(dotBilin (F := F) d).flip) y a) =
              fun y ↦ -∑ i : Fin d, a i * y i := funext fun y ↦ by
            change -(dotBilin (F := F) d a y) = _; rw [dotBilin_apply]
          rw [hlin]; fun_prop
        exact hcont.integrable_of_hasCompactSupport hG_supp.mul_right
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum s hint_a,
        Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul, ← localFourierTransform_def,
        congrFun hG_inv a, mul_assoc, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hrhs]; exact Complex.ofReal_injective hlhs_complex

end DotBilinFourier

/-! ### $L^2$-Density of Full and Punctured Schwartz--Bruhat Spaces -/

section LpDensityAndTransport

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma norm_toLp_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (hf.toLp f), L2.inner_def]
  have hae : (fun x ↦ inner ℂ ((hf.toLp f) x) ((hf.toLp f) x)) =ᵐ[μ]
      fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply', Complex.conj_mul']; simp
  rw [integral_congr_ae hae, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

private lemma dist_toLp_le_of_integral_norm_sq_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {B : ℝ} (hB : 0 ≤ B) (hint : ∫ x, ‖f x - g x‖ ^ 2 ∂μ ≤ B ^ 2) :
    dist (hf.toLp f) (hg.toLp g) ≤ B := by
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg]
  have hsq := norm_toLp_sq_eq_integral_norm_sq (hf.sub hg)
  dsimp only [Pi.sub_apply] at hsq
  nlinarith [hsq, hint, norm_nonneg ((hf.sub hg).toLp (f - g)), hB]

private lemma dense_subspace_lp_of_smul_addHaar {d : ℕ}
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    {μ ν : Measure (Fin d → F)} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {P : ((Fin d → F) → ℂ) → Prop} (hP : ∀ f, P f → f ∈ localSchwartz (Fin d → F))
    (hdense : Dense {g : Lp ℂ 2 ν | ∃ (f : (Fin d → F) → ℂ) (hf : P f),
      g = (localSchwartz_memLp ν (hP f hf)).toLp f}) :
    Dense {g : Lp ℂ 2 μ | ∃ (f : (Fin d → F) → ℂ) (hf : P f),
      g = (localSchwartz_memLp μ (hP f hf)).toLp f} := by
  set c : ℝ≥0 := addHaarScalarFactor μ ν
  have hc_pos : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have hμ_eq : μ = (c : ℝ≥0∞) • ν := isAddLeftInvariant_eq_smul_of_regular μ ν
  rw [Metric.dense_iff]; intro g ε hε
  have hsqrt_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hc_pos)
  let gfun : (Fin d → F) → ℂ := (g : (Fin d → F) → ℂ)
  have hg_mem_μ : MemLp gfun 2 μ := Lp.memLp g
  have hg_mem_ν : MemLp gfun 2 ν := by
    have hν_eq : ν = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) • ((c : ℝ≥0∞) • ν) := by
      rw [smul_smul, ← ENNReal.coe_mul, inv_mul_cancel₀ hc_pos.ne', ENNReal.coe_one, one_smul]
    exact hν_eq ▸ (hμ_eq ▸ hg_mem_μ : MemLp gfun 2 ((c : ℝ≥0∞) • ν)).smul_measure ENNReal.coe_ne_top
  obtain ⟨g_s, hg_s_dist, ⟨f, hf, rfl⟩⟩ :=
    Metric.dense_iff.mp hdense (hg_mem_ν.toLp gfun) (ε / Real.sqrt (c : ℝ)) (div_pos hε hsqrt_pos)
  refine ⟨(localSchwartz_memLp μ (hP f hf)).toLp f, ?_, ⟨f, hf, rfl⟩⟩
  rw [Metric.mem_ball] at hg_s_dist ⊢
  rw [← Lp.toLp_coeFn g hg_mem_μ]
  set r := dist ((localSchwartz_memLp ν (hP f hf)).toLp f) (hg_mem_ν.toLp gfun)
  have hle : dist ((localSchwartz_memLp μ (hP f hf)).toLp f) (hg_mem_μ.toLp gfun) ≤
      Real.sqrt (c : ℝ) * r := by
    refine dist_toLp_le_of_integral_norm_sq_sub_le _ _ (mul_nonneg hsqrt_pos.le dist_nonneg) ?_
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hc_pos.le), hμ_eq, integral_smul_measure,
      ENNReal.coe_toReal, smul_eq_mul]
    have hsq_ν := norm_toLp_sq_eq_integral_norm_sq ((localSchwartz_memLp ν (hP f hf)).sub hg_mem_ν)
    dsimp only [Pi.sub_apply] at hsq_ν
    rw [← hsq_ν, MemLp.toLp_sub (localSchwartz_memLp ν (hP f hf)) hg_mem_ν, ← dist_eq_norm]
  exact hle.trans_lt ((mul_lt_mul_of_pos_left hg_s_dist hsqrt_pos).trans_eq
    (mul_div_cancel₀ ε hsqrt_pos.ne'))

private lemma exists_localSchwartz_integral_norm_sq_sub_le {d : ℕ}
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure]
    {g : (Fin d → F) → ℂ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h ∈ localSchwartz (Fin d → F), ∫ x, ‖g x - h x‖ ^ 2 ∂μ ≤ δ := by
  classical
  obtain ⟨tU, -, htU_cov⟩ := hg_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ (localLatticeBox F d 0 : Set (Fin d → F))) fun x _ ↦
    ((isOpen_localLatticeBox (F := F) d 0).vadd x).mem_nhds ⟨0, zero_mem _, add_zero x⟩
  let U : Set (Fin d → F) := ⋃ z ∈ tU, (z +ᵥ (localLatticeBox F d 0 : Set (Fin d → F)))
  have hU_compact : IsCompact U :=
    tU.isCompact_biUnion fun z _ ↦ (isCompact_localLatticeBox (F := F) d 0).vadd z
  have hU_open : IsOpen U := isOpen_biUnion fun z _ ↦ (isOpen_localLatticeBox (F := F) d 0).vadd z
  set V : ℝ := μ.real U + 1
  have hV_pos : 0 < V := by
    have hnonneg : 0 ≤ μ.real U := ENNReal.toReal_nonneg; dsimp only [V]; linarith
  set η : ℝ := Real.sqrt (δ / V) / 2
  have hη_pos : 0 < η := half_pos (Real.sqrt_pos.mpr (div_pos hδ hV_pos))
  have hloc (x : Fin d → F) : ∃ m : ℤ, 0 ≤ m ∧
      ∀ u ∈ localLatticeBox F d m, ‖g (x + u) - g x‖ < η := by
    obtain ⟨m₀, hm₀⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
      ((hg_cont.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (g x) hη_pos))
    refine ⟨max 0 m₀, le_max_left 0 m₀, fun u hu ↦ ?_⟩
    have hball : g (x + u) ∈ Metric.ball (g x) η :=
      hm₀ (localLatticeBox_antitone d (le_max_right 0 m₀) hu)
    rwa [Metric.mem_ball, dist_eq_norm] at hball
  choose m hm_nonneg hm_lt using hloc
  obtain ⟨t₀, -, ht₀_cov⟩ := hU_compact.elim_nhds_subcover
    (fun x ↦ x +ᵥ (localLatticeBox F d (m x) : Set (Fin d → F))) fun x _ ↦
    ((isOpen_localLatticeBox (F := F) d (m x)).vadd x).mem_nhds ⟨0, zero_mem _, add_zero x⟩
  let n : ℤ := (insert (0 : Fin d → F) t₀).sup' (Finset.insert_nonempty _ t₀) m
  have hn_nonneg : 0 ≤ n := (hm_nonneg 0).trans (Finset.le_sup' m (Finset.mem_insert_self 0 t₀))
  have hunif (x : Fin d → F) (hxU : x ∈ U) (u : Fin d → F) (hu : u ∈ localLatticeBox F d n) :
      ‖g (x + u) - g x‖ < 2 * η := by
    rcases mem_iUnion₂.mp (ht₀_cov hxU) with ⟨z, hz, v, hv, rfl⟩
    have hu_mz := localLatticeBox_antitone d (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
    have hvu : v + u ∈ localLatticeBox F d (m z) := (localLatticeBox F d (m z)).add_mem hv hu_mz
    dsimp only; rw [vadd_eq_add, add_assoc]
    calc ‖g (z + (v + u)) - g (z + v)‖
      _ = ‖(g (z + (v + u)) - g z) - (g (z + v) - g z)‖ := by ring_nf
      _ ≤ ‖g (z + (v + u)) - g z‖ + ‖g (z + v) - g z‖ := norm_sub_le _ _
      _ < η + η := add_lt_add (hm_lt z (v + u) hvu) (hm_lt z v hv)
      _ = 2 * η := by ring
  have hU_inv (x u : Fin d → F) (hu : u ∈ localLatticeBox F d n) (hxU : x ∈ U) : x + u ∈ U := by
    rcases mem_iUnion₂.mp hxU with ⟨z, hz, v, hv, rfl⟩
    refine mem_iUnion₂.mpr ⟨z, hz, v + u,
      (localLatticeBox F d 0).add_mem hv (localLatticeBox_antitone d hn_nonneg hu), ?_⟩
    dsimp only; rw [vadd_eq_add, vadd_eq_add, add_assoc]
  obtain ⟨s, hs_near, hdisj, hcov⟩ := exists_coset_representatives_localLatticeBox hU_compact n
  have hs_in_U (a : Fin d → F) (ha : a ∈ s) : a ∈ U := by
    rcases hs_near a ha with ⟨x, hxU, hxa⟩
    simpa using hU_inv x (a - x) (by simpa using (localLatticeBox F d n).neg_mem hxa) hxU
  let h : (Fin d → F) → ℂ :=
    ∑ a ∈ s, g a • ((a +ᵥ (localLatticeBox F d n : Set (Fin d → F))).indicator fun _ ↦ (1 : ℂ))
  have hh_mem : h ∈ localSchwartz (Fin d → F) :=
    sum_mem fun a _ ↦ mem_localSchwartz_smul_coset_indicator (g a) a n
  rcases mem_localSchwartz_iff.mp hh_mem with ⟨hh_lc, hh_supp⟩
  refine ⟨h, hh_mem, ?_⟩
  have hbound (x : Fin d → F) : ‖g x - h x‖ ^ 2 ≤ U.indicator (fun _ ↦ (2 * η) ^ 2) x := by
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      rcases hcov x hxU with ⟨a, ha_s, hxa⟩
      have hhx : h x = g a := by
        dsimp only [h]
        rw [sum_smul_coset_indicator_of_mem hdisj g 1 ha_s hxa, smul_eq_mul, mul_one]
      rw [hhx]; rcases hxa with ⟨u, hu, rfl⟩; dsimp only; rw [vadd_eq_add]
      exact sq_le_sq' (by linarith [norm_nonneg (g (a + u) - g a)])
        (hunif a (hs_in_U a ha_s) u hu).le
    · rw [Set.indicator_of_notMem hxU]
      have hgx0 : g x = 0 := by_contra fun hgx ↦ hxU (htU_cov (subset_tsupport g hgx))
      have hhx0 : h x = 0 := sum_smul_coset_indicator_of_notMem g 1 fun a ha ⟨u, hu, hxu⟩ ↦
        hxU (hxu ▸ hU_inv a u hu (hs_in_U a ha))
      rw [hgx0, hhx0, sub_self, norm_zero, sq, zero_mul]
  have hint_diff : Integrable (fun x ↦ ‖g x - h x‖ ^ 2) μ := by
    have hcont_diff : Continuous (fun x ↦ ‖g x - h x‖ ^ 2) :=
      continuous_pow 2 |>.comp (continuous_norm.comp (hg_cont.sub hh_lc.continuous))
    refine hcont_diff.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (hg_supp.isCompact.union hh_supp.isCompact) fun x hx ↦ ?_)
    rw [Function.mem_support] at hx; by_contra hnot; rw [mem_union, not_or] at hnot
    exact hx (by rw [image_eq_zero_of_notMem_tsupport hnot.1,
      image_eq_zero_of_notMem_tsupport hnot.2, sub_self, norm_zero, sq, zero_mul])
  have hle_int := integral_mono hint_diff
    ((integrableOn_const hU_compact.measure_ne_top).integrable_indicator hU_open.measurableSet)
    hbound
  rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul,
    show (2 * η) ^ 2 = δ / V by
      dsimp only [η]; rw [mul_div_cancel₀ _ (by norm_num),
        Real.sq_sqrt (div_nonneg hδ.le hV_pos.le)]] at hle_int
  exact hle_int.trans ((mul_le_mul_of_nonneg_right (by dsimp only [V]; linarith)
    (div_nonneg hδ.le hV_pos.le)).trans_eq (mul_div_cancel₀ δ hV_pos.ne'))

private lemma dense_localSchwartz_lp {d : ℕ}
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] :
    Dense {g : Lp ℂ 2 μ | ∃ (f : (Fin d → F) → ℂ) (hf : f ∈ localSchwartz (Fin d → F)),
      g = (localSchwartz_memLp μ hf).toLp f} := by
  rw [Metric.dense_iff]; intro g ε hε
  let f₀ : (Fin d → F) → ℂ := (g : (Fin d → F) → ℂ)
  have hf₀_mem : MemLp f₀ 2 μ := Lp.memLp g
  have hf₀_mem' : MemLp f₀ (ENNReal.ofReal 2) μ := by simpa using hf₀_mem
  obtain ⟨g_c, hg_supp, hg_int, hg_cont, hg_mem'⟩ :=
    hf₀_mem'.exists_hasCompactSupport_integral_rpow_sub_le
      (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos (half_pos hε))
  have hg_mem : MemLp g_c 2 μ := by simpa using hg_mem'
  obtain ⟨h, hh_mem, hh_int⟩ := exists_localSchwartz_integral_norm_sq_sub_le μ hg_cont hg_supp
    (sq_pos_of_pos (show 0 < ε / 3 by linarith))
  refine ⟨(localSchwartz_memLp μ hh_mem).toLp h, ?_, ⟨h, hh_mem, rfl⟩⟩
  rw [Metric.mem_ball]
  have hd1 : dist (hg_mem.toLp g_c) g ≤ ε / 2 := by
    rw [← Lp.toLp_coeFn g hf₀_mem, dist_comm]
    refine dist_toLp_le_of_integral_norm_sq_sub_le hf₀_mem hg_mem (half_pos hε).le ?_
    simpa [Real.rpow_natCast] using hg_int
  have hd2 : dist ((localSchwartz_memLp μ hh_mem).toLp h) (hg_mem.toLp g_c) ≤ ε / 3 := by
    rw [dist_comm]
    exact dist_toLp_le_of_integral_norm_sq_sub_le hg_mem (localSchwartz_memLp μ hh_mem)
      (by linarith) hh_int
  exact (dist_triangle _ (hg_mem.toLp g_c) _).trans_lt ((add_le_add hd2 hd1).trans_lt (by linarith))

private lemma dense_puncturedLocalSchwartz_lp {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] :
    Dense {g : Lp ℂ 2 μ | ∃ (f : (Fin d → F) → ℂ) (hf : f ∈ puncturedLocalSchwartz (Fin d → F)),
      g = (localSchwartz_memLp μ hf.1).toLp f} := by
  let μ₀ := stdAddHaar F d
  suffices hdense₀ : Dense {g : Lp ℂ 2 μ₀ | ∃ (f : (Fin d → F) → ℂ)
      (hf : f ∈ puncturedLocalSchwartz (Fin d → F)),
      g = (localSchwartz_memLp μ₀ hf.1).toLp f} from
    dense_subspace_lp_of_smul_addHaar (μ := μ) (ν := μ₀)
      (P := fun f ↦ f ∈ puncturedLocalSchwartz (Fin d → F))
      (fun _ hf ↦ (mem_puncturedLocalSchwartz_iff.mp hf).1) hdense₀
  have hqd_gt_one : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) ^ d :=
    one_lt_pow₀ (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F]))
      (Nat.one_le_iff_ne_zero.mp hd)
  have htend_zero : Tendsto
      (fun k : ℕ ↦ μ₀.real (localLatticeBox F d (k : ℤ) : Set (Fin d → F))) atTop (𝓝 0) := by
    have hμ₀_nat (k : ℕ) : μ₀.real (localLatticeBox F d (k : ℤ) : Set (Fin d → F)) =
        ((((Nat.card 𝓀[F] : ℝ) ^ d)⁻¹) ^ k) := by
      rw [measureReal_addHaar_localLatticeBox_eq (stdAddHaar_integerBox d) (k : ℤ),
        zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k d, pow_mul, inv_pow]
    simp_rw [hμ₀_nat]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hqd_gt_one)
  rw [Metric.dense_iff]; intro g ε hε
  obtain ⟨g₁, hg₁_dist, ⟨f, hf, rfl⟩⟩ :=
    Metric.dense_iff.mp (dense_localSchwartz_lp μ₀) g (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := (htend_zero.eventually (gt_mem_nhds (div_pos
    (sq_pos_of_pos (show 0 < ε / 3 by linarith)) (show 0 < ‖f 0‖ ^ 2 + 1 by positivity)))).exists
  let ind_k : (Fin d → F) → ℂ := (localLatticeBox F d (k : ℤ) : Set (Fin d → F)).indicator 1
  let p : (Fin d → F) → ℂ := f - f 0 • ind_k
  have hp_schwartz : p ∈ localSchwartz (Fin d → F) :=
    sub_mem hf ((localSchwartz (Fin d → F)).smul_mem (f 0) (localSchwartz_indicator_isCompact_isOpen
      (isCompact_localLatticeBox (F := F) d k) (isOpen_localLatticeBox (F := F) d k) 1))
  have hp_punct : p ∈ puncturedLocalSchwartz (Fin d → F) := by
    rw [mem_puncturedLocalSchwartz_iff_apply_zero hp_schwartz]
    dsimp only [p, ind_k, Pi.sub_apply, Pi.smul_apply]
    rw [Set.indicator_of_mem (localLatticeBox F d (k : ℤ)).zero_mem, Pi.one_apply, smul_eq_mul,
      mul_one, sub_self]
  have hp_s : p ∈ localSchwartz (Fin d → F) := (mem_puncturedLocalSchwartz_iff.mp hp_punct).1
  refine ⟨(localSchwartz_memLp μ₀ hp_s).toLp p, ?_, ⟨p, hp_punct, rfl⟩⟩
  rw [Metric.mem_ball] at hg₁_dist ⊢
  have hdist_pf : dist ((localSchwartz_memLp μ₀ hp_s).toLp p)
      ((localSchwartz_memLp μ₀ hf).toLp f) ≤ ε / 3 := by
    rw [dist_comm]
    refine dist_toLp_le_of_integral_norm_sq_sub_le (localSchwartz_memLp μ₀ hf)
      (localSchwartz_memLp μ₀ hp_s) (by linarith) ?_
    have hdiff_eq (x : Fin d → F) : ‖f x - p x‖ ^ 2 = ‖f 0‖ ^ 2 *
        (localLatticeBox F d (k : ℤ) : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℝ)) x := by
      rw [show f x - p x = f 0 • ind_k x by simp [p]]
      by_cases hx : x ∈ (localLatticeBox F d (k : ℤ) : Set (Fin d → F)) <;>
        simp [ind_k, hx, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [integral_congr_ae (Filter.Eventually.of_forall hdiff_eq), integral_const_mul,
      integral_indicator_const _ (isOpen_localLatticeBox (F := F) d (k : ℤ)).measurableSet,
      smul_eq_mul, mul_one]
    exact ((mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left hk.le (by positivity))).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  exact (dist_triangle _ ((localSchwartz_memLp μ₀ hf).toLp f) _).trans_lt
    ((add_le_add hdist_pf hg₁_dist.le).trans_lt (by linarith))

end LpDensityAndTransport

/-! ### Poonen--Tate Local Fourier--Plancherel Duality -/

section PoonenTateTheorem

/-- **Poonen--Tate local-field Fourier--Plancherel duality:** for any nonarchimedean local field
$F$, smooth nontrivial unitary additive character $\psi : F \to \mathbb{C}^\times$, dimension
$d \in \mathbb{N}$, and nondegenerate $F$-bilinear form $B$ on $F^d$, there exists a pair of
additive Haar measures $(\mu, \mu')$ on $F^d$ (with $\mu = \mu'$ whenever $B$ is symmetric or
alternating) such that `localFourierTransform B ψ μ` maps `localSchwartz (Fin d → F)` bijectively
onto itself with two-sided inverse `localFourierTransform (-B.flip) ψ μ'`, satisfies Plancherel
isometry $\int \|\mathcal{F}_{B,\psi,\mu} f\|^2\,d\mu' = \int \|f\|^2\,d\mu$, and both
`localSchwartz (Fin d → F)` and (for $d \ge 1$) `puncturedLocalSchwartz (Fin d → F)` are dense in
$L^2(F^d, \mu)$. -/
theorem poonenTate_local_fourier_plancherel
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {d : ℕ} [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {B : LinearMap.BilinForm F (Fin d → F)} (hB : B.Nondegenerate) :
    ∃ (μ μ' : Measure (Fin d → F)) (hμ : μ.IsAddHaarMeasure),
      μ'.IsAddHaarMeasure ∧
      ((B.IsSymm ∨ B.IsAlt) → μ = μ') ∧
      (∀ f ∈ localSchwartz (Fin d → F),
        localFourierTransform B ψ μ f ∈ localSchwartz (Fin d → F) ∧
        localFourierTransform (-B.flip) ψ μ' f ∈ localSchwartz (Fin d → F) ∧
        localFourierTransform (-B.flip) ψ μ' (localFourierTransform B ψ μ f) = f ∧
        localFourierTransform B ψ μ (localFourierTransform (-B.flip) ψ μ' f) = f) ∧
      (∀ f ∈ localSchwartz (Fin d → F),
        ∫ y, ‖localFourierTransform B ψ μ f y‖ ^ 2 ∂μ' = ∫ x, ‖f x‖ ^ 2 ∂μ) ∧
      Dense {g : Lp ℂ 2 μ | ∃ (f : (Fin d → F) → ℂ) (hf : f ∈ localSchwartz (Fin d → F)),
        g = (@localSchwartz_memLp _ _ _ _ μ
          hμ.toIsFiniteMeasureOnCompacts f hf).toLp f} ∧
      (1 ≤ d →
        Dense {g : Lp ℂ 2 μ | ∃ (f : (Fin d → F) → ℂ)
          (hf : f ∈ puncturedLocalSchwartz (Fin d → F)),
          g = (localSchwartz_memLp μ hf.1).toLp f}) := by
  obtain ⟨μ₀, hμ₀_haar, hdot_inv, hdot_planch⟩ := exists_selfDual_addHaar_dotBilin d hψ
  let M : Matrix (Fin d) (Fin d) F := LinearMap.BilinForm.toMatrix' B
  have hM_unit : IsUnit M.det := Ne.isUnit <| by
    rwa [← Matrix.nondegenerate_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
  have hB_eq (x y : Fin d → F) : B x y = dotBilin (F := F) d x (M.mulVec y) := by
    conv_lhs => rw [← Matrix.toBilin'_toMatrix' B]
    rw [Matrix.toBilin'_apply', dotBilin_apply]; rfl
  let e_add : (Fin d → F) ≃+ (Fin d → F) :=
    { toFun := M.mulVec, invFun := M⁻¹.mulVec
      left_inv := fun y ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec]
      right_inv := fun u ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add M }
  have he_cont : Continuous e_add := continuous_const.matrix_mulVec continuous_id
  have he_symm_cont : Continuous e_add.symm := continuous_const.matrix_mulVec continuous_id
  let e : (Fin d → F) ≃ₜ (Fin d → F) := ⟨e_add.toEquiv, he_cont, he_symm_cont⟩
  let ν₀ : Measure (Fin d → F) := μ₀.map e.symm
  have hν₀_haar : ν₀.IsAddHaarMeasure := e_add.symm.isAddHaarMeasure_map μ₀ he_symm_cont he_cont
  have hfwd₀ (f : (Fin d → F) → ℂ) : localFourierTransform B ψ μ₀ f =
      (localFourierTransform (dotBilin (F := F) d) ψ μ₀ f) ∘ e := by
    ext y; rw [localFourierTransform_def, Function.comp_apply, localFourierTransform_def]
    change ∫ x, f x * ψ (B x y) ∂μ₀ = ∫ x, f x * ψ (dotBilin (F := F) d x (M.mulVec y)) ∂μ₀
    simp_rw [hB_eq]
  have hbwd₀ (g : (Fin d → F) → ℂ) : localFourierTransform (-B.flip) ψ ν₀ g =
      localFourierTransform (-(dotBilin (F := F) d).flip) ψ μ₀ (g ∘ e.symm) := by
    ext z; rw [localFourierTransform_def, localFourierTransform_def]; dsimp only [ν₀]
    rw [e.symm.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply]; congr 2
    change -(B z (e.symm u)) = (-(dotBilin (F := F) d).flip) u z
    rw [hB_eq z (e.symm u), show M.mulVec (e.symm u) = u from e_add.right_inv u, neg_dotBilin_flip]
    change -(dotBilin (F := F) d z u) = -(dotBilin (F := F) d u z); rw [dotBilin_comm]
  set c : ℝ≥0 := addHaarScalarFactor ν₀ μ₀
  have hc_pos : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ν₀ μ₀
  have hν₀_eq : ν₀ = (c : ℝ≥0∞) • μ₀ := isAddLeftInvariant_eq_smul_of_regular ν₀ μ₀
  set r_real : ℝ := Real.sqrt (c : ℝ)
  have hr_pos : 0 < r_real := Real.sqrt_pos.mpr (by exact_mod_cast hc_pos)
  let r : ℝ≥0 := ⟨r_real, hr_pos.le⟩
  let μ : Measure (Fin d → F) := (r : ℝ≥0∞) • μ₀
  have hμ_haar : μ.IsAddHaarMeasure :=
    IsAddHaarMeasure.nnreal_smul μ₀ fun h0 ↦ hr_pos.ne' (congrArg NNReal.toReal h0)
  have hμ_eq_inv_ν₀ : μ = ((r⁻¹ : ℝ≥0) : ℝ≥0∞) • ν₀ := by
    have hrc : r = r⁻¹ * c := NNReal.eq <| (eq_inv_mul_iff_mul_eq₀ hr_pos.ne').mpr
      (Real.mul_self_sqrt (by exact_mod_cast hc_pos.le))
    dsimp only [μ]; rw [hν₀_eq, smul_smul, ← ENNReal.coe_mul, ← hrc]
  have hscale_fwd (f : (Fin d → F) → ℂ) :
      localFourierTransform B ψ μ f = (r_real : ℂ) • localFourierTransform B ψ μ₀ f :=
    localFourierTransform_smul_measure B ψ r μ₀ f
  have hscale_bwd (g : (Fin d → F) → ℂ) :
      localFourierTransform (-B.flip) ψ μ g =
        ((r_real⁻¹ : ℝ) : ℂ) • localFourierTransform (-B.flip) ψ ν₀ g := by
    rw [hμ_eq_inv_ν₀, localFourierTransform_smul_measure, NNReal.coe_inv]; rfl
  have hr_mul_inv : ((r_real⁻¹ : ℝ) : ℂ) * (r_real : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ hr_pos.ne'
  have hr_inv_mul : (r_real : ℂ) * ((r_real⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hr_pos.ne'
  refine ⟨μ, μ, hμ_haar, hμ_haar, fun _ ↦ rfl, fun f hf ↦ ?_, fun f hf ↦ ?_,
    dense_localSchwartz_lp μ, fun hd ↦ dense_puncturedLocalSchwartz_lp hd μ⟩
  · have hFf_mem : localFourierTransform B ψ μ f ∈ localSchwartz (Fin d → F) := by
      have hdot_f : localFourierTransform (dotBilin (F := F) d) ψ μ₀ f ∈
          localSchwartzSubmodule (Fin d → F) ℂ := by
        rw [← localSchwartz_def]; exact (hdot_inv f hf).1
      rw [hscale_fwd f, hfwd₀ f, localSchwartz_def]
      exact (localSchwartzSubmodule (Fin d → F) ℂ).smul_mem _
        (localSchwartz_comp_homeomorph hdot_f e)
    have hfsymm_mem : f ∘ e.symm ∈ localSchwartz (Fin d → F) := by
      rw [localSchwartz_def] at hf ⊢; exact localSchwartz_comp_homeomorph hf e.symm
    have hBf_mem : localFourierTransform (-B.flip) ψ μ f ∈ localSchwartz (Fin d → F) := by
      rw [hscale_bwd f, hbwd₀ f]
      exact (localSchwartz (Fin d → F)).smul_mem _ (hdot_inv (f ∘ e.symm) hfsymm_mem).2.1
    refine ⟨hFf_mem, hBf_mem, ?_, ?_⟩
    · rw [hscale_fwd f, localFourierTransform_smul, hscale_bwd, smul_smul, mul_comm, hr_mul_inv,
        one_smul, hbwd₀, hfwd₀, show ((localFourierTransform (dotBilin (F := F) d) ψ μ₀ f) ∘ e) ∘
          e.symm = localFourierTransform (dotBilin (F := F) d) ψ μ₀ f by ext u; simp]
      exact (hdot_inv f hf).2.2.1
    · rw [hscale_bwd f, localFourierTransform_smul, hscale_fwd, smul_smul, mul_comm, hr_inv_mul,
        one_smul, hfwd₀, hbwd₀, (hdot_inv (f ∘ e.symm) hfsymm_mem).2.2.2]
      ext y; simp
  · have hint_ν₀ : ∫ y, ‖localFourierTransform B ψ μ₀ f y‖ ^ 2 ∂ν₀ = ∫ x, ‖f x‖ ^ 2 ∂μ₀ := by
      dsimp only [ν₀]; rw [e.symm.measurableEmbedding.integral_map,
        show (fun u ↦ ‖localFourierTransform B ψ μ₀ f (e.symm u)‖ ^ 2) =
          fun u ↦ ‖localFourierTransform (dotBilin (F := F) d) ψ μ₀ f u‖ ^ 2 by
          ext u; rw [hfwd₀ f]; simp]
      exact hdot_planch f hf
    have hint1 : ∫ y, ‖localFourierTransform B ψ μ f y‖ ^ 2 ∂μ =
        ∫ y, r_real ^ 2 * ‖localFourierTransform B ψ μ₀ f y‖ ^ 2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [hscale_fwd f, Pi.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_of_nonneg hr_pos.le, mul_pow])
    calc ∫ y, ‖localFourierTransform B ψ μ f y‖ ^ 2 ∂μ
      _ = (r : ℝ)⁻¹ * (r_real ^ 2 * ∫ y, ‖localFourierTransform B ψ μ₀ f y‖ ^ 2 ∂ν₀) := by
            rw [hint1, hμ_eq_inv_ν₀, integral_smul_measure, ENNReal.coe_toReal, NNReal.coe_inv,
              smul_eq_mul, integral_const_mul]
      _ = r_real * ∫ x, ‖f x‖ ^ 2 ∂μ₀ := by
            rw [hint_ν₀]; change r_real⁻¹ * (r_real ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ₀) = _
            rw [show r_real⁻¹ * (r_real ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ₀) =
              (r_real⁻¹ * r_real) * (r_real * ∫ x, ‖f x‖ ^ 2 ∂μ₀) by ring,
              inv_mul_cancel₀ hr_pos.ne', one_mul]
      _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
            dsimp only [μ]; rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]; rfl

end PoonenTateTheorem

/-! ### Standard Corollaries of Poonen--Tate Local Fourier--Plancherel Duality -/

section PoonenTateCorollaries

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Punctured / zero-integral Fourier--Plancherel bijection and $L^2$-density:** for any
nondegenerate pairing $B$ and smooth nontrivial unitary additive character $\psi$, the dual Haar
pair $(\mu, \mu')$ from `poonenTate_local_fourier_plancherel` restricts
`localFourierTransform B ψ μ` to an $L^2$-isometric $\mathbb{C}$-linear isomorphism
$\mathcal{S}_0(F^d, \mu) \simeq_{\mathbb{C}} C_c^\infty(F^d \setminus \{0\})$, and whenever
$d \ge 1$ the subspace $\mathcal{S}_0(F^d, \mu)$ is dense in $L^2(F^d, \mu)$. -/
theorem localFourierTransform_zeroIntegral_bijective_punctured
    {d : ℕ} [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {B : LinearMap.BilinForm F (Fin d → F)} (hB : B.Nondegenerate) :
    ∃ (μ μ' : Measure (Fin d → F)) (hμ : μ.IsAddHaarMeasure),
      μ'.IsAddHaarMeasure ∧
      ∃ (e : @zeroIntegralLocalSchwartz (Fin d → F) _ _ _ μ
            hμ.toIsFiniteMeasureOnCompacts ≃ₗ[ℂ]
          puncturedLocalSchwartz (Fin d → F)),
        (∀ f : zeroIntegralLocalSchwartz (Fin d → F) μ,
          (e f : (Fin d → F) → ℂ) = localFourierTransform B ψ μ f.val) ∧
        (∀ g : puncturedLocalSchwartz (Fin d → F),
          (e.symm g : (Fin d → F) → ℂ) = localFourierTransform (-B.flip) ψ μ' g.val) ∧
        (∀ f : zeroIntegralLocalSchwartz (Fin d → F) μ,
          ∫ y, ‖(e f : (Fin d → F) → ℂ) y‖ ^ 2 ∂μ' = ∫ x, ‖f.val x‖ ^ 2 ∂μ) ∧
        (1 ≤ d →
          Dense {g : Lp ℂ 2 μ | ∃ (f : (Fin d → F) → ℂ)
            (hf : f ∈ zeroIntegralLocalSchwartz (Fin d → F) μ),
            g = (localSchwartz_memLp μ hf.1).toLp f}) := by
  obtain ⟨μ, μ', hμ, hμ', _, hinv, hplanch, hdense_S, hdense_P⟩ :=
    poonenTate_local_fourier_plancherel hψ hB
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  have hfwd (f : (Fin d → F) → ℂ) (hf : f ∈ zeroIntegralLocalSchwartz (Fin d → F) μ) :
      localFourierTransform B ψ μ f ∈ puncturedLocalSchwartz (Fin d → F) := by
    rcases mem_zeroIntegralLocalSchwartz_iff.mp hf with ⟨hf_s, hf_int⟩
    rwa [mem_puncturedLocalSchwartz_iff_apply_zero (hinv f hf_s).1, localFourierTransform_zero]
  have hbwd (g : (Fin d → F) → ℂ) (hg : g ∈ puncturedLocalSchwartz (Fin d → F)) :
      localFourierTransform (-B.flip) ψ μ' g ∈ zeroIntegralLocalSchwartz (Fin d → F) μ := by
    have hg_s : g ∈ localSchwartz (Fin d → F) := (mem_puncturedLocalSchwartz_iff.mp hg).1
    refine mem_zeroIntegralLocalSchwartz_iff.mpr ⟨(hinv g hg_s).2.1, ?_⟩
    rw [← localFourierTransform_zero B ψ μ, (hinv g hg_s).2.2.2]
    exact (mem_puncturedLocalSchwartz_iff_apply_zero hg_s).mp hg
  let e : zeroIntegralLocalSchwartz (Fin d → F) μ ≃ₗ[ℂ] puncturedLocalSchwartz (Fin d → F) :=
    { toFun := fun f ↦ ⟨localFourierTransform B ψ μ f.val, hfwd f.val f.property⟩
      map_add' := fun f g ↦ Subtype.ext (localFourierTransform_add B hψ_cont μ
        (mem_zeroIntegralLocalSchwartz_iff.mp f.property).1
            (mem_zeroIntegralLocalSchwartz_iff.mp g.property).1)
      map_smul' := fun c f ↦ Subtype.ext (localFourierTransform_smul B ψ μ c f.val)
      invFun := fun g ↦ ⟨localFourierTransform (-B.flip) ψ μ' g.val, hbwd g.val g.property⟩
      left_inv := fun f ↦ Subtype.ext (hinv f.val
          (mem_zeroIntegralLocalSchwartz_iff.mp f.property).1).2.2.1
      right_inv := fun g ↦ Subtype.ext (hinv g.val
          (mem_puncturedLocalSchwartz_iff.mp g.property).1).2.2.2 }
  refine ⟨μ, μ', hμ, hμ', e, fun _ ↦ rfl, fun _ ↦ rfl,
    fun f ↦ hplanch f.val (mem_zeroIntegralLocalSchwartz_iff.mp f.property).1, fun hd ↦ ?_⟩
  have hdense_P_μ' := dense_subspace_lp_of_smul_addHaar (μ := μ') (ν := μ)
    (P := fun f ↦ f ∈ puncturedLocalSchwartz (Fin d → F))
    (fun _ hf ↦ (mem_puncturedLocalSchwartz_iff.mp hf).1) (hdense_P hd)
  rw [Metric.dense_iff]; intro g ε hε
  obtain ⟨g₁, hg₁_dist, ⟨f, hf, rfl⟩⟩ := Metric.dense_iff.mp hdense_S g (ε / 2) (half_pos hε)
  have hf_hat : localFourierTransform B ψ μ f ∈ localSchwartz (Fin d → F) := (hinv f hf).1
  obtain ⟨p_lp, hp_dist, ⟨p, hp, rfl⟩⟩ := Metric.dense_iff.mp hdense_P_μ'
    ((localSchwartz_memLp μ' hf_hat).toLp (localFourierTransform B ψ μ f)) (ε / 2) (half_pos hε)
  have hp_s : p ∈ localSchwartz (Fin d → F) := (mem_puncturedLocalSchwartz_iff.mp hp).1
  let f₀ : (Fin d → F) → ℂ := localFourierTransform (-B.flip) ψ μ' p
  have hf₀_mem : f₀ ∈ zeroIntegralLocalSchwartz (Fin d → F) μ := hbwd p hp
  have hf₀_s : f₀ ∈ localSchwartz (Fin d → F) := (mem_zeroIntegralLocalSchwartz_iff.mp hf₀_mem).1
  refine ⟨(localSchwartz_memLp μ hf₀_s).toLp f₀, ?_, ⟨f₀, hf₀_mem, rfl⟩⟩
  rw [Metric.mem_ball] at hg₁_dist hp_dist ⊢
  have hle_f : dist ((localSchwartz_memLp μ hf₀_s).toLp f₀) ((localSchwartz_memLp μ hf).toLp f) ≤
      dist ((localSchwartz_memLp μ' hp_s).toLp p)
        ((localSchwartz_memLp μ' hf_hat).toLp (localFourierTransform B ψ μ f)) := by
    refine dist_toLp_le_of_integral_norm_sq_sub_le _ _ dist_nonneg ?_
    have hpl := hplanch (f₀ - f) (sub_mem hf₀_s hf)
    have hlin : localFourierTransform B ψ μ (f₀ - f) = p - localFourierTransform B ψ μ f := by
      rw [sub_eq_add_neg, localFourierTransform_add B hψ_cont μ hf₀_s (neg_mem hf),
        show (-f : (Fin d → F) → ℂ) = (-1 : ℂ) • f by simp, localFourierTransform_smul]
      simp [show localFourierTransform B ψ μ f₀ = p from (hinv p hp_s).2.2.2, sub_eq_add_neg]
    rw [hlin] at hpl
    have hsq2 := norm_toLp_sq_eq_integral_norm_sq
      ((localSchwartz_memLp μ' hp_s).sub (localSchwartz_memLp μ' hf_hat))
    dsimp only [Pi.sub_apply] at hpl hsq2
    rw [← hpl, ← hsq2, MemLp.toLp_sub (localSchwartz_memLp μ' hp_s)
      (localSchwartz_memLp μ' hf_hat), ← dist_eq_norm]
  exact (dist_triangle _ ((localSchwartz_memLp μ hf).toLp f) _).trans_lt
    ((add_le_add hle_f le_rfl).trans_lt ((add_lt_add hp_dist hg₁_dist).trans_eq (add_halves ε)))

/-- **Density of the zero-integral Schwartz subspace in $L^2(F^d, \mu)$ for $d \ge 1$:** for any
nondegenerate pairing $B$ and smooth nontrivial unitary additive character $\psi$ on $F^d$ with
$d \ge 1$, $\mathcal{S}_0(F^d, \mu)$ is dense in $L^2(F^d, \mu)$ for every additive Haar measure
$\mu$ on $F^d$. -/
theorem localFourierTransform_zeroIntegral_dense
    {d : ℕ} (hd : 1 ≤ d) [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {B : LinearMap.BilinForm F (Fin d → F)} (hB : B.Nondegenerate)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] :
    Dense {g : Lp ℂ 2 μ | ∃ (f : (Fin d → F) → ℂ)
      (hf : f ∈ zeroIntegralLocalSchwartz (Fin d → F) μ),
      g = (localSchwartz_memLp μ hf.1).toLp f} := by
  obtain ⟨ν, _, hν, _, _, _, _, _, hdense_ν⟩ :=
    localFourierTransform_zeroIntegral_bijective_punctured hψ hB
  have hc_pos : 0 < addHaarScalarFactor μ ν := addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have hsame (f : (Fin d → F) → ℂ) :
      f ∈ zeroIntegralLocalSchwartz (Fin d → F) μ ↔
        f ∈ zeroIntegralLocalSchwartz (Fin d → F) ν := by
    rw [mem_zeroIntegralLocalSchwartz_iff, mem_zeroIntegralLocalSchwartz_iff]
    have hint : ∫ x, f x ∂μ = ((addHaarScalarFactor μ ν : ℝ) : ℂ) * ∫ x, f x ∂ν := by
      conv_lhs => rw [isAddLeftInvariant_eq_smul_of_regular μ ν]
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    rw [hint, mul_eq_zero, or_iff_right (by exact_mod_cast hc_pos.ne')]
  convert dense_subspace_lp_of_smul_addHaar (μ := μ) (ν := ν)
    (P := fun f ↦ f ∈ zeroIntegralLocalSchwartz (Fin d → F) ν)
    (fun _ hf ↦ (mem_zeroIntegralLocalSchwartz_iff.mp hf).1) (hdense_ν hd) using 1
  ext g; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨f, hf, hfg⟩ ↦ ⟨f, (hsame f).mp hf, hfg⟩,
    fun ⟨f, hf, hfg⟩ ↦ ⟨f, (hsame f).mpr hf, hfg⟩⟩

/-- **Involutivity for alternating pairings:** if $B$ is a nondegenerate alternating bilinear form
on $F^d$, then `-B.flip = B`, so the self-dual Haar measure $\mu$ from
`poonenTate_local_fourier_plancherel` satisfies $\mathcal{F}_{B, \psi, \mu}^2 f = f$ and self-dual
Plancherel isometry for all $f \in C_c^\infty(F^d)$. -/
theorem localFourierTransform_alt_involutive
    {d : ℕ} [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {B : LinearMap.BilinForm F (Fin d → F)} (hB : B.Nondegenerate) (hBalt : B.IsAlt) :
    ∃ (μ : Measure (Fin d → F)), μ.IsAddHaarMeasure ∧
      (∀ f ∈ localSchwartz (Fin d → F),
        localFourierTransform B ψ μ f ∈ localSchwartz (Fin d → F) ∧
        localFourierTransform B ψ μ (localFourierTransform B ψ μ f) = f ∧
        ∫ y, ‖localFourierTransform B ψ μ f y‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ) := by
  obtain ⟨μ, μ', hμ, _, hself, hinv, hplanch, _, _⟩ := poonenTate_local_fourier_plancherel hψ hB
  have hμμ' : μ = μ' := hself (Or.inr hBalt)
  have hflip : -B.flip = B := LinearMap.BilinForm.ext fun x y ↦ by
    change -(B y x) = B x y; rw [← hBalt.neg_eq x y, neg_neg]
  refine ⟨μ, hμ, fun f hf ↦ ?_⟩
  obtain ⟨hFs, _, hinv1, _⟩ := hinv f hf
  exact ⟨hFs, by rwa [← hμμ', hflip] at hinv1, by have hpl := hplanch f hf; rwa [← hμμ'] at hpl⟩

end PoonenTateCorollaries

end TauCeti
