module

public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Spectral Monotonicity and 2-Step Dixmier Unitary Averaging in Type $\mathrm{II}_1$ Factors

This module establishes monotonicity of Borel spectral projections, finite projection splitting
by dimension, and a 2-step Dixmier unitary averaging theorem in any concrete Type $\mathrm{II}_1$
factor $(M, D)$.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section DixmierAverage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

lemma isStarProjection_one_mem : IsStarProjection (1 : M) :=
  ⟨by change (1 : M) * 1 = 1; exact one_mul 1, by change star (1 : M) = 1; exact star_one M⟩

lemma star_right_conjugate_le_of_le {a b u : M} (h : a ≤ b) :
    u * a * star u ≤ u * b * star u := by
  have h1 : 0 ≤ u * (b - a) * star u := star_right_conjugate_nonneg (sub_nonneg.mpr h) u
  have h2 : u * (b - a) * star u = u * b * star u - u * a * star u := by noncomm_ring
  exact sub_nonneg.mp (h2 ▸ h1)

lemma star_left_conjugate_le_of_le {a b u : M} (h : a ≤ b) :
    star u * a * u ≤ star u * b * u := by
  have h1 : 0 ≤ star u * (b - a) * u := star_left_conjugate_nonneg (sub_nonneg.mpr h) u
  have h2 : star u * (b - a) * u = star u * b * u - star u * a * u := by noncomm_ring
  exact sub_nonneg.mp (h2 ▸ h1)

lemma norm_le_of_neg_smul_le_of_le_smul {x : M} (hx : IsSelfAdjoint x) {r : ℝ}
    (hr : 0 ≤ r) (hlo : -((r : ℂ) • (1 : M)) ≤ x) (hhi : x ≤ (r : ℂ) • (1 : M)) :
    ‖x‖ ≤ r := by
  rw [hx.norm_le_iff_spectrum_subset_Icc hr]
  intro s hs
  have hlo' : algebraMap ℝ M (-r) ≤ x := by
    simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using hlo
  have hhi' : x ≤ algebraMap ℝ M r := by
    simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using hhi
  exact ⟨(algebraMap_le_iff_le_spectrum (a := x) (r := -r)).mp hlo' s hs,
    (le_algebraMap_iff_spectrum_le (a := x) (r := r)).mp hhi' s hs⟩

lemma le_norm_smul_one_of_nonneg {x : M} (hx : 0 ≤ x) :
    x ≤ ((‖x‖ : ℝ) : ℂ) • (1 : M) := by
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap x (norm_nonneg x) hx).mp le_rfl
  simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using h

lemma neg_norm_smul_one_le_of_isSelfAdjoint {x : M} (hx : IsSelfAdjoint x) :
    -(((‖x‖ : ℝ) : ℂ) • (1 : M)) ≤ x := by
  have hspec := (hx.norm_le_iff_spectrum_subset_Icc (norm_nonneg x)).mp le_rfl
  have h1 : algebraMap ℝ M (-‖x‖) ≤ x :=
    (algebraMap_le_iff_le_spectrum (a := x) (r := -‖x‖)).mpr fun s hs ↦ (hspec hs).1
  simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul, neg_smul] using h1

lemma le_norm_smul_one_of_isSelfAdjoint {x : M} (hx : IsSelfAdjoint x) :
    x ≤ ((‖x‖ : ℝ) : ℂ) • (1 : M) := by
  have hspec := (hx.norm_le_iff_spectrum_subset_Icc (norm_nonneg x)).mp le_rfl
  have h1 : x ≤ algebraMap ℝ M ‖x‖ :=
    (le_algebraMap_iff_spectrum_le (a := x) (r := ‖x‖)).mpr fun s hs ↦ (hspec hs).2
  simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using h1

lemma isStarProjection_nonneg {p : M} (hp : IsStarProjection p) : 0 ≤ p := by
  have h : p = star p * p := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  rw [h]; exact star_mul_self_nonneg p

lemma isStarProjection_le_one {p : M} (hp : IsStarProjection p) : p ≤ 1 := by
  have h : (1 : M) - p = star (1 - p) * (1 - p) := by
    rw [hp.one_sub.isSelfAdjoint.star_eq, hp.one_sub.isIdempotentElem.eq]
  exact sub_nonneg.mp (h ▸ star_mul_self_nonneg (1 - p))

private lemma real_smul_eq_coe_smul (r : ℝ) (x : M) : r • x = (r : ℂ) • x :=
  (Complex.coe_smul r x).symm

lemma smul_le_smul_of_nonneg {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {a : M} (ha : 0 ≤ a) :
    (r₁ : ℂ) • a ≤ (r₂ : ℂ) • a := by
  rw [← real_smul_eq_coe_smul, ← real_smul_eq_coe_smul]
  have h0 : 0 ≤ (r₂ - r₁) • a := smul_nonneg (sub_nonneg.mpr hr) ha
  rwa [sub_smul, sub_nonneg] at h0

lemma smul_le_smul_of_le {r : ℝ} (hr : 0 ≤ r) {a b : M} (hab : a ≤ b) :
    (r : ℂ) • a ≤ (r : ℂ) • b := by
  rw [← real_smul_eq_coe_smul, ← real_smul_eq_coe_smul]
  have h0 : 0 ≤ r • (b - a) := smul_nonneg hr (sub_nonneg.mpr hab)
  rwa [smul_sub, sub_nonneg] at h0

private lemma finset_sum_le_sum {ι : Type*} (s : Finset ι) {f g : ι → M}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma projLe_isStarProjection_sub {p q : M} (hq : IsStarProjection q) (hp : IsStarProjection p)
    (h : StarProjection.ProjLe p q) : IsStarProjection (q - p) :=
  h.isStarProjection_sub hp hq

lemma projLe_sub_left {p q : M} (hq : IsStarProjection q) (_hp : IsStarProjection p)
    (h : StarProjection.ProjLe p q) : StarProjection.ProjLe (q - p) q := by
  rw [StarProjection.projLe_iff, sub_mul, hq.isIdempotentElem.eq, h.mul_eq]

lemma projLe_trans {p q r : M} (hpq : StarProjection.ProjLe p q)
    (hqr : StarProjection.ProjLe q r) : StarProjection.ProjLe p r := by
  rw [StarProjection.projLe_iff]
  calc p * r = (p * q) * r := by rw [hpq.mul_eq]
    _ = p * (q * r) := by rw [mul_assoc]
    _ = p := by rw [hqr.mul_eq, hpq.mul_eq]

lemma isStarProjection_add {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p * q = 0) : IsStarProjection (p + q) := by
  have hqp : q * p = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hp hq hpq
  refine ⟨?_, ?_⟩
  · change (p + q) * (p + q) = p + q
    rw [add_mul, mul_add, mul_add, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, hpq, hqp,
      add_zero, zero_add]
  · change star (p + q) = p + q
    rw [star_add, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]

/-- Spectral projections $e_{[0, \lambda]}(x)$ are monotone in $\lambda$. -/
theorem projLe_spectralProjLe {x : M} (hx : 0 ≤ x) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    StarProjection.ProjLe (spectralProjLe x hx t₁) (spectralProjLe x hx t₂) := by
  refine StarProjection.projLe_iff.mpr ?_
  apply Subtype.ext
  let a : H →L[ℂ] H := x
  have ha : 0 ≤ a := Subtype.coe_le_coe.mpr hx
  let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  change a.spectralPVM.proj (spectralSetLe a t₁) (measurableSet_spectralSetLe a t₁) *
      a.spectralPVM.proj (spectralSetLe a t₂) (measurableSet_spectralSetLe a t₂) =
    a.spectralPVM.proj (spectralSetLe a t₁) (measurableSet_spectralSetLe a t₁)
  rw [a.spectralPVM.proj_inter (spectralSetLe a t₁) (spectralSetLe a t₂)
      (measurableSet_spectralSetLe a t₁) (measurableSet_spectralSetLe a t₂)]
  have hsub : spectralSetLe a t₁ ∩ spectralSetLe a t₂ = spectralSetLe a t₁ :=
    Set.inter_eq_left.mpr fun z hz ↦ ⟨hz.1, hz.2.trans hle⟩
  simp_rw [hsub]

/-- Upper spectral projections $e_{(\lambda, \infty)}(x)$ are antitone in $\lambda$. -/
theorem projLe_spectralProjGt {x : M} (hx : 0 ≤ x) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    StarProjection.ProjLe (spectralProjGt x hx t₂) (spectralProjGt x hx t₁) := by
  have h12 : spectralProjLe x hx t₁ * spectralProjLe x hx t₂ = spectralProjLe x hx t₁ :=
    StarProjection.projLe_iff.mp (projLe_spectralProjLe hx hle)
  have h21 : spectralProjLe x hx t₂ * spectralProjLe x hx t₁ = spectralProjLe x hx t₁ := by
    have hs := congrArg star h12
    rw [star_mul, (isStarProjection_spectralProjLe x hx t₁).isSelfAdjoint.star_eq,
      (isStarProjection_spectralProjLe x hx t₂).isSelfAdjoint.star_eq] at hs
    exact hs
  refine StarProjection.projLe_iff.mpr ?_
  change (1 - spectralProjLe x hx t₂) * (1 - spectralProjLe x hx t₁) = 1 - spectralProjLe x hx t₂
  rw [mul_sub, mul_one, sub_mul, one_mul, h21]
  abel

/-- If $0 \le x \le C \cdot 1$, then $e_{(C, \infty)}(x) = 0$. -/
theorem spectralProjGt_eq_zero_of_le {x : M} (hx : 0 ≤ x) {C : ℝ}
    (hle : x ≤ (C : ℂ) • (1 : M)) :
    spectralProjGt x hx C = 0 := by
  apply Subtype.ext
  let a : H →L[ℂ] H := x
  have ha : 0 ≤ a := Subtype.coe_le_coe.mpr hx
  let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hsr : SpectrumRestricts a Complex.reCLM := ha.isSelfAdjoint.spectrumRestricts
  have hspec_le : ∀ r ∈ spectrum ℝ a, r ≤ C :=
    (le_algebraMap_iff_spectrum_le (a := a) (r := C)).mp
      (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
        (Subtype.coe_le_coe.mpr hle))
  have huniv : spectralSetLe a C = Set.univ := by
    ext z
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    rcases (hsr.algebraMap_image.symm ▸ z.property :
      (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ a) with ⟨r, hr, hrz⟩
    have hre : (z : ℂ).re = r := by rw [← hrz]; simp
    exact ⟨hre.symm ▸ spectrum_nonneg_of_nonneg ha hr, hre.symm ▸ hspec_le r hr⟩
  change 1 - a.spectralPVM.proj (spectralSetLe a C) (measurableSet_spectralSetLe a C) = 0
  simp_rw [huniv, a.spectralPVM.proj_univ]
  exact sub_self 1

/-- Split any projection $q \in \mathcal{P}(M)$ into $\lfloor D(q) M_0 \rfloor$ pairwise orthogonal
subprojections of dimension $1 / M_0$ plus a remainder of dimension $< 1 / M_0$. -/
lemma exists_fin_split_of_dimension {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {q : M} (hq : IsStarProjection q)
    {M₀ : ℕ} (hM₀ : 0 < M₀) :
    ∃ (m : ℕ) (e : Fin m → M) (r : M),
      (∀ i, IsStarProjection (e i)) ∧
      (∀ i, StarProjection.ProjLe (e i) q) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, D (e i) = (M₀ : ℝ≥0∞)⁻¹) ∧
      IsStarProjection r ∧ StarProjection.ProjLe r q ∧
      (∀ i, e i * r = 0) ∧
      (∑ i : Fin m, e i) + r = q ∧
      D r < (M₀ : ℝ≥0∞)⁻¹ := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  have hDq_lt : D q < ⊤ :=
    (hD.mono_of_projLe isStarProjection_one_mem hq (StarProjection.projLe_one_right q)).trans_lt
      (hD1.symm ▸ ENNReal.one_lt_top)
  have hM₀_ne0 : (M₀ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM₀)
  have hM₀_pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  let m : ℕ := Nat.floor ((D q).toReal * M₀)
  have hm_le : (m : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ ≤ D q := by
    have h1 : (m : ℝ) * (M₀ : ℝ)⁻¹ ≤ (D q).toReal := by
      rw [← div_eq_mul_inv, div_le_iff₀ hM₀_pos]
      exact Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg hM₀_pos.le)
    calc (m : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹
        = ENNReal.ofReal ((m : ℝ) * (M₀ : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos hM₀_pos, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (D q).toReal := ENNReal.ofReal_le_ofReal h1
      _ = D q := ENNReal.ofReal_toReal hDq_lt.ne
  have hm_lt : D q < ((m + 1 : ℕ) : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ := by
    have h1 : (D q).toReal < ((m + 1 : ℕ) : ℝ) * (M₀ : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ hM₀_pos]
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((D q).toReal * M₀)
    calc D q = ENNReal.ofReal (D q).toReal := (ENNReal.ofReal_toReal hDq_lt.ne).symm
      _ < ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (M₀ : ℝ)⁻¹) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h1
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos hM₀_pos, ENNReal.ofReal_natCast]
  have hbuild : ∀ k : ℕ, k ≤ m →
      ∃ f : Fin k → M,
        (∀ i, IsStarProjection (f i)) ∧
        (∀ i, StarProjection.ProjLe (f i) q) ∧
        (∀ i j, i ≠ j → f i * f j = 0) ∧
        (∀ i, D (f i) = (M₀ : ℝ≥0∞)⁻¹) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hfp, hfle, hfo, hfD⟩ := ih (Nat.le_of_succ_le hk)
      set S := ∑ i : Fin k, f i
      have hSp : IsStarProjection S :=
        isStarProjection_finset_sum Finset.univ f (fun i _ ↦ hfp i) (fun i _ j _ hij ↦ hfo i j hij)
      have hSle : StarProjection.ProjLe S q :=
        StarProjection.projLe_iff.mpr (by
          dsimp only [S]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ StarProjection.projLe_iff.mp (hfle i))
      have hDS : D S = (k : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ := by
        rw [dimension_finset_sum hD Finset.univ f (fun i _ ↦ hfp i)
          (fun i _ j _ hij ↦ hfo i j hij)]
        simp [hfD]
      have hqS : IsStarProjection (q - S) := projLe_isStarProjection_sub hq hSp hSle
      have hDqS : D q = D S + D (q - S) := hD.apply_eq_add_sub hq hSp hSle
      have hinv_le : (M₀ : ℝ≥0∞)⁻¹ ≤ D (q - S) := by
        have hstep : (k : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ + (M₀ : ℝ≥0∞)⁻¹ ≤ D q := by
          calc (k : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ + (M₀ : ℝ≥0∞)⁻¹
              = ((k + 1 : ℕ) : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ := by
                rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            _ ≤ (m : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ :=
                mul_le_mul_left (Nat.cast_le.mpr hk) _
            _ ≤ D q := hm_le
        rw [hDqS, hDS] at hstep
        have hDS_ne : (k : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (ENNReal.inv_ne_top.mpr hM₀_ne0)
        exact (ENNReal.add_le_add_iff_left hDS_ne).mp hstep
      obtain ⟨fn, hfn, hfn_le, hDfn⟩ := exists_projLe_with_dimension hT hqS hinv_le
      have hfn_le_q : StarProjection.ProjLe fn q :=
        projLe_trans hfn_le (projLe_sub_left hq hSp hSle)
      have horth_last : ∀ j : Fin k, f j * fn = 0 := fun j ↦ by
        have h1 : f j * (q - S) = 0 := by
          have hjS : StarProjection.ProjLe (f j) S := by
            refine StarProjection.projLe_iff.mpr ?_
            rw [Finset.mul_sum, Finset.sum_eq_single j]
            · exact (hfp j).isIdempotentElem.eq
            · intro l _ hlj; exact hfo j l hlj.symm
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [mul_sub, StarProjection.projLe_iff.mp (hfle j),
            StarProjection.projLe_iff.mp hjS, sub_self]
        calc f j * fn = f j * ((q - S) * fn) := by rw [hfn_le.mul_eq_right hfn hqS]
          _ = (f j * (q - S)) * fn := by rw [mul_assoc]
          _ = 0 := by rw [h1, zero_mul]
      refine ⟨Fin.snoc (α := fun _ ↦ M) f fn,
        fun i ↦ Fin.lastCases (by simpa using hfn) (fun j ↦ by simpa using hfp j) i,
        fun i ↦ Fin.lastCases (by simpa using hfn_le_q) (fun j ↦ by simpa using hfle j) i,
        fun i j ↦ ?_,
        fun i ↦ Fin.lastCases (by simpa using hDfn) (fun j ↦ by simpa using hfD j) i⟩
      revert j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_)
        simpa using StarProjection.mul_eq_zero_symm_of_isStarProjection (hfp j') hfn
          (horth_last j')
      · refine Fin.lastCases (fun _ ↦ by simpa using horth_last i') (fun j' h ↦ ?_)
        simpa using hfo i' j' (fun h' ↦ h (by simp [h']))
  obtain ⟨e, hep, hele, heo, heD⟩ := hbuild m le_rfl
  set S := ∑ i : Fin m, e i
  have hSp : IsStarProjection S :=
    isStarProjection_finset_sum Finset.univ e (fun i _ ↦ hep i) (fun i _ j _ hij ↦ heo i j hij)
  have hSle : StarProjection.ProjLe S q :=
    StarProjection.projLe_iff.mpr (by
      dsimp only [S]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ StarProjection.projLe_iff.mp (hele i))
  have hDS : D S = (m : ℝ≥0∞) * (M₀ : ℝ≥0∞)⁻¹ := by
    rw [dimension_finset_sum hD Finset.univ e (fun i _ ↦ hep i) (fun i _ j _ hij ↦ heo i j hij)]
    simp [heD]
  have hrp : IsStarProjection (q - S) := projLe_isStarProjection_sub hq hSp hSle
  have hrle : StarProjection.ProjLe (q - S) q := projLe_sub_left hq hSp hSle
  have her : ∀ i, e i * (q - S) = 0 := fun i ↦ by
    have hiS : e i * S = e i := by
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (hep i).isIdempotentElem.eq
      · intro j _ hji; exact heo i j hji.symm
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [mul_sub, StarProjection.projLe_iff.mp (hele i), hiS, sub_self]
  have hDr : D (q - S) < (M₀ : ℝ≥0∞)⁻¹ := by
    have hadd : D S + D (q - S) < D S + (M₀ : ℝ≥0∞)⁻¹ := by
      rw [← hD.apply_eq_add_sub hq hSp hSle, hDS]
      simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hm_lt
    exact (ENNReal.add_lt_add_iff_left (by
      rw [hDS]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
        (ENNReal.inv_ne_top.mpr hM₀_ne0))).mp hadd
  exact ⟨m, e, q - S, hep, hele, heo, heD, hrp, hrle, her, add_sub_cancel S q, hDr⟩

private lemma shiftFin_bijective {N : ℕ} (hN : 0 < N) (b : Fin N) :
    Function.Bijective (fun a : Fin N ↦ (⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩ : Fin N)) :=
  Finite.injective_iff_bijective.mp fun a₁ a₂ h ↦ by
    apply Fin.ext
    have ha₁ := a₁.isLt; have ha₂ := a₂.isLt; have hb := b.isLt
    have hmod : (a₁.val + b.val) % N = (a₂.val + b.val) % N := Fin.mk.inj h
    by_cases h1 : a₁.val + b.val < N <;> by_cases h2 : a₂.val + b.val < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (not_lt.mp h2),
        Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (not_lt.mp h1), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (not_lt.mp h1), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (not_lt.mp h2), Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Step 1 of Dixmier averaging: cyclic shift unitaries on equal-dimension orthogonal projections
`e : Fin N₀ → M` fixing the orthogonal complement `R = 1 - ∑ e`. -/
private lemma exists_cyclic_shift_on_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {N₀ : ℕ} (hN₀ : 0 < N₀)
    {e : Fin N₀ → M} {R : M} {r₀ : ℝ≥0∞} (hr₀ : r₀ < ⊤)
    (hep : ∀ a, IsStarProjection (e a)) (heo : ∀ a b, a ≠ b → e a * e b = 0)
    (heD : ∀ a, D (e a) = r₀) (hRp : IsStarProjection R)
    (he_sum : ∑ a : Fin N₀, e a = 1 - R) (heR : ∀ a, e a * R = 0) :
    ∃ U : Fin N₀ → M,
      (∀ b, star (U b) * U b = 1 ∧ U b * star (U b) = 1) ∧
      (∀ (c : Fin N₀ → ℝ),
        (((N₀ : ℝ)⁻¹ : ℂ) • ∑ b : Fin N₀, U b * (∑ a : Fin N₀, (c a : ℂ) • e a) * star (U b)) =
          ((((N₀ : ℝ)⁻¹ * ∑ a : Fin N₀, c a : ℝ) : ℂ) • (1 - R))) ∧
      (∀ (y : M), R * y = y → y * R = y → ∀ b, U b * y * star (U b) = y) := by
  have hD := hT.2.2.1
  have hRe : ∀ a, R * e a = 0 := fun a ↦
    StarProjection.mul_eq_zero_symm_of_isStarProjection (hep a) hRp (heR a)
  let a0 : Fin N₀ := ⟨0, hN₀⟩
  have he_eq : ∀ a : Fin N₀, StarProjection.MurrayVonNeumannEquiv (e a0) (e a) := fun a ↦ by
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 (hep a0) (hep a) with
      hsub | hsub
    · obtain ⟨q', hq', hq'le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hq'eq : q' = e a := hD.eq_of_projLe_of_eq (hep a) hq' hq'le (heD a ▸ hr₀)
        ((hD.congr_of_murrayVonNeumannEquiv (hep a0) hq' heq).symm.trans
          ((heD a0).trans (heD a).symm))
      exact hq'eq ▸ heq
    · obtain ⟨q', hq', hq'le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hq'eq : q' = e a0 := hD.eq_of_projLe_of_eq (hep a0) hq' hq'le (heD a0 ▸ hr₀)
        ((hD.congr_of_murrayVonNeumannEquiv (hep a) hq' heq).symm.trans
          ((heD a).trans (heD a0).symm))
      exact (hq'eq ▸ heq).symm
  choose wa hwa_star hwa_mul using fun a ↦ StarProjection.murrayVonNeumannEquiv_iff.mp (he_eq a)
  let w : Fin N₀ → M := fun a ↦ e a * wa a * e a0
  have hw_star : ∀ a, star (w a) * w a = e a0 := fun a ↦
    (StarProjection.normalized_partialIsometry_of_star_mul (hep a0) (hep a)
      (hwa_star a) (hwa_mul a)).1
  have hw_mul : ∀ a, w a * star (w a) = e a := fun a ↦
    (StarProjection.normalized_partialIsometry_of_star_mul (hep a0) (hep a)
      (hwa_star a) (hwa_mul a)).2.1
  have hw_left : ∀ a, e a * w a = w a := fun a ↦ by
    dsimp only [w]; rw [← mul_assoc, ← mul_assoc, (hep a).isIdempotentElem.eq]
  have hw_right : ∀ a, w a * e a0 = w a := fun a ↦ by
    dsimp only [w]; rw [mul_assoc, (hep a0).isIdempotentElem.eq]
  let W : Fin N₀ → Fin N₀ → M := fun a b ↦ w a * star (w b)
  have hW_star : ∀ a b, star (W a b) = W b a := fun a b ↦ by
    dsimp only [W]; rw [star_mul, star_star]
  have hW_mul : ∀ a b c' d, W a b * W c' d = if b = c' then W a d else 0 := fun a b c' d ↦ by
    dsimp only [W]
    by_cases hbc : b = c'
    · subst hbc
      simp only [↓reduceIte, mul_assoc (w a), ← mul_assoc (star (w b)), hw_star b, ← mul_assoc,
        hw_right a]
    · simp only [hbc, ↓reduceIte]
      have h0 : star (w b) * w c' = 0 := by
        have h1 : star (w b) = star (w b) * e b := by
          simpa [star_mul, (hep b).isSelfAdjoint.star_eq] using congrArg star (hw_left b).symm
        calc star (w b) * w c' = (star (w b) * e b) * (e c' * w c') := by rw [← h1, hw_left c']
          _ = star (w b) * (e b * e c') * w c' := by simp only [mul_assoc]
          _ = 0 := by rw [heo b c' hbc, mul_zero, zero_mul]
      calc w a * star (w b) * (w c' * star (w d))
          = w a * ((star (w b) * w c') * star (w d)) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, zero_mul, mul_zero]
  have hW_diag : ∀ a, W a a = e a := fun a ↦ hw_mul a
  have hWR : ∀ a b, W a b * R = 0 := fun a b ↦ by
    have h1 : star (w b) = star (w b) * e b := by
      simpa [star_mul, (hep b).isSelfAdjoint.star_eq] using congrArg star (hw_left b).symm
    calc W a b * R = w a * (star (w b) * e b) * R := by dsimp only [W]; rw [← h1]
      _ = w a * star (w b) * (e b * R) := by simp only [mul_assoc]
      _ = 0 := by rw [heR b, mul_zero]
  have hRW : ∀ a b, R * W a b = 0 := fun a b ↦ by
    calc R * W a b = R * ((e a * w a) * star (w b)) := by dsimp only [W]; rw [hw_left a]
      _ = (R * e a) * w a * star (w b) := by simp only [mul_assoc]
      _ = 0 := by rw [hRe a, zero_mul, zero_mul]
  let shift : Fin N₀ → Fin N₀ → Fin N₀ := fun b a ↦ ⟨(a.val + b.val) % N₀, Nat.mod_lt _ hN₀⟩
  let U : Fin N₀ → M := fun b ↦ R + ∑ a : Fin N₀, W (shift b a) a
  have hU_star : ∀ b, star (U b) = R + ∑ a : Fin N₀, W a (shift b a) := fun b ↦ by
    dsimp only [U]; rw [star_add, hRp.isSelfAdjoint.star_eq, star_sum]; simp_rw [hW_star]
  have hU_unit : ∀ b, star (U b) * U b = 1 ∧ U b * star (U b) = 1 := fun b ↦ by
    constructor
    · rw [hU_star b]; dsimp only [U]
      rw [add_mul, mul_add, mul_add, hRp.isIdempotentElem.eq, Finset.mul_sum, Finset.sum_mul]
      have h01 : ∑ a : Fin N₀, R * W (shift b a) a = 0 := Finset.sum_eq_zero fun a _ ↦ hRW _ _
      have h02 : ∑ a : Fin N₀, W a (shift b a) * R = 0 := Finset.sum_eq_zero fun a _ ↦ hWR _ _
      have h3 : (∑ a : Fin N₀, W a (shift b a)) * (∑ a' : Fin N₀, W (shift b a') a') = 1 - R := by
        rw [Finset.sum_mul, ← he_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single a]
        · simp [hW_mul, hW_diag]
        · intro a' _ ha'
          have hne : shift b a ≠ shift b a' := fun h ↦ ha' ((shiftFin_bijective hN₀ b).1 h).symm
          rw [hW_mul]; simp [hne]
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [h01, h02, h3]; abel
    · rw [hU_star b]; dsimp only [U]
      rw [add_mul, mul_add, mul_add, hRp.isIdempotentElem.eq, Finset.mul_sum, Finset.sum_mul]
      have h01 : ∑ a : Fin N₀, R * W a (shift b a) = 0 := Finset.sum_eq_zero fun a _ ↦ hRW _ _
      have h02 : ∑ a : Fin N₀, W (shift b a) a * R = 0 := Finset.sum_eq_zero fun a _ ↦ hWR _ _
      have h3 : (∑ a : Fin N₀, W (shift b a) a) * (∑ a' : Fin N₀, W a' (shift b a')) = 1 - R := by
        have hsum_shift : ∑ a : Fin N₀, e (shift b a) = 1 - R :=
          (Fintype.sum_bijective (shift b) (shiftFin_bijective hN₀ b) _ _ (fun _ ↦ rfl)).trans
            he_sum
        rw [Finset.sum_mul, ← hsum_shift]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single a]
        · simp [hW_mul, hW_diag]
        · intro a' _ ha'; rw [hW_mul]; simp [Ne.symm ha']
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [h01, h02, h3]; abel
  have hU_e : ∀ b a, U b * e a * star (U b) = e (shift b a) := fun b a ↦ by
    rw [hU_star b]; dsimp only [U]
    have h1 : (R + ∑ a' : Fin N₀, W (shift b a') a') * e a = W (shift b a) a := by
      rw [add_mul, hRe a, zero_add, Finset.sum_mul, Finset.sum_eq_single a]
      · simp [← hW_diag a, hW_mul]
      · intro a' _ ha'; rw [← hW_diag a, hW_mul]; simp [ha']
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [h1, mul_add, hWR _ _, zero_add, Finset.mul_sum, Finset.sum_eq_single a]
    · simp [hW_mul, hW_diag]
    · intro a' _ ha'; rw [hW_mul]; simp [Ne.symm ha']
    · intro h; exact (h (Finset.mem_univ a)).elim
  refine ⟨U, hU_unit, fun c ↦ ?_, fun y hRy hyR b ↦ ?_⟩
  · have hterm : ∀ b : Fin N₀,
        U b * (∑ a : Fin N₀, (c a : ℂ) • e a) * star (U b) =
        ∑ a : Fin N₀, (c a : ℂ) • e (shift b a) := fun b ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, hU_e b a]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin N₀, ∑ b : Fin N₀, (c a : ℂ) • e (shift b a) =
        (c a : ℂ) • (1 - R) := fun a ↦ by
      rw [← Finset.smul_sum, ← he_sum]
      congr 1
      have hbij : Function.Bijective (fun b : Fin N₀ ↦ shift b a) := by
        have heq : (fun b : Fin N₀ ↦ shift b a) =
            (fun b : Fin N₀ ↦ (⟨(b.val + a.val) % N₀, Nat.mod_lt _ hN₀⟩ : Fin N₀)) := by
          ext b; simp only [shift, add_comm]
        rw [heq]; exact shiftFin_bijective hN₀ a
      exact Fintype.sum_bijective (fun b ↦ shift b a) hbij _ _ (fun _ ↦ rfl)
    simp_rw [hinner, ← Finset.sum_smul, smul_smul]
    congr 1; push_cast; rfl
  · rw [hU_star b]; dsimp only [U]
    have h1 : (R + ∑ a : Fin N₀, W (shift b a) a) * y = y := by
      rw [add_mul, hRy, Finset.sum_mul]
      have h0 : ∑ a : Fin N₀, W (shift b a) a * y = 0 := Finset.sum_eq_zero fun a _ ↦ by
        calc W (shift b a) a * y = W (shift b a) a * (R * y) := by rw [hRy]
          _ = (W (shift b a) a * R) * y := by rw [← mul_assoc]
          _ = 0 := by rw [hWR, zero_mul]
      rw [h0, add_zero]
    rw [h1, mul_add, hyR, Finset.mul_sum]
    have h0 : ∑ a : Fin N₀, y * W a (shift b a) = 0 := Finset.sum_eq_zero fun a _ ↦ by
      calc y * W a (shift b a) = (y * R) * W a (shift b a) := by rw [hyR]
        _ = y * (R * W a (shift b a)) := by rw [mul_assoc]
        _ = 0 := by rw [hRW, mul_zero]
    rw [h0, add_zero]

/-- Step 2 of Dixmier averaging: given a projection $g_0$ of dimension $1 / K$ and an operator
$-C g_0 \le E \le C g_0$, cyclic matrix-unit shifts average $E$ into
$[-(C/K)\cdot 1, (C/K)\cdot 1]$. -/
private lemma exists_cyclic_average_of_le_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {K : ℕ} (hK : 0 < K) {g₀ E : M} {C : ℝ}
    (hg₀ : IsStarProjection g₀) (hDg₀ : D g₀ = (K : ℝ≥0∞)⁻¹)
    (hE_lo : -((C : ℂ) • g₀) ≤ E) (hE_hi : E ≤ (C : ℂ) • g₀) :
    ∃ V : Fin K → M,
      (∀ d, star (V d) * V d = 1 ∧ V d * star (V d) = 1) ∧
      -(((C / K : ℝ) : ℂ) • (1 : M)) ≤
        (((K : ℝ)⁻¹ : ℂ) • ∑ d : Fin K, V d * E * star (V d)) ∧
      (((K : ℝ)⁻¹ : ℂ) • ∑ d : Fin K, V d * E * star (V d)) ≤
        ((C / K : ℝ) : ℂ) • (1 : M) := by
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨v, hv0, hv_star, hv_mul, hv_sum, _, _⟩ :=
    exists_matrixUnits_of_dimension_inv hT hK hg₀ hDg₀
  let shift : Fin K → Fin K → Fin K := fun d i ↦ ⟨(i.val + d.val) % K, Nat.mod_lt _ hK⟩
  let V : Fin K → M := fun d ↦ ∑ i : Fin K, v (shift d i) i
  have hV_star : ∀ d, star (V d) = ∑ i : Fin K, v i (shift d i) := fun d ↦ by
    dsimp only [V]; rw [star_sum]; simp_rw [hv_star]
  have hV_unit : ∀ d, star (V d) * V d = 1 ∧ V d * star (V d) = 1 := fun d ↦ by
    constructor
    · rw [hV_star d]; dsimp only [V]
      rw [Finset.sum_mul, ← hv_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp [hv_mul]
      · intro j _ hji
        have hne : shift d i ≠ shift d j := fun h ↦ hji ((shiftFin_bijective hK d).1 h).symm
        rw [hv_mul]; simp [hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · rw [hV_star d]; dsimp only [V]
      have hsum_shift : ∑ i : Fin K, v (shift d i) (shift d i) = 1 :=
        (Fintype.sum_bijective (shift d) (shiftFin_bijective hK d) _ _ (fun _ ↦ rfl)).trans hv_sum
      rw [Finset.sum_mul, ← hsum_shift]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp [hv_mul]
      · intro j _ hji; rw [hv_mul]; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
  have hV_conj : ∀ d, V d * g₀ * star (V d) = v d d := fun d ↦ by
    rw [← hv0, hV_star d]; dsimp only [V]
    let z0 : Fin K := ⟨0, hK⟩
    have hshift0 : shift d z0 = d := by
      apply Fin.ext; simp [shift, z0, Nat.mod_eq_of_lt d.isLt]
    have h1 : (∑ i : Fin K, v (shift d i) i) * v z0 z0 = v d z0 := by
      rw [Finset.sum_mul, Finset.sum_eq_single z0]
      · simp [hv_mul, hshift0]
      · intro i _ hi; rw [hv_mul]; simp [hi]
      · intro h; exact (h (Finset.mem_univ z0)).elim
    rw [h1, Finset.mul_sum, Finset.sum_eq_single z0]
    · simp [hv_mul, hshift0]
    · intro i _ hi; rw [hv_mul]; simp [Ne.symm hi]
    · intro h; exact (h (Finset.mem_univ z0)).elim
  have hlo : -((C : ℂ) • (1 : M)) ≤ ∑ d : Fin K, V d * E * star (V d) := by
    have h1 : -((C : ℂ) • (1 : M)) = ∑ d : Fin K, -((C : ℂ) • v d d) := by
      rw [← hv_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    rw [h1]
    refine finset_sum_le_sum Finset.univ fun d _ ↦ ?_
    have hc := star_right_conjugate_le_of_le (u := V d) hE_lo
    rwa [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hV_conj d] at hc
  have hhi : ∑ d : Fin K, V d * E * star (V d) ≤ (C : ℂ) • (1 : M) := by
    have h1 : (C : ℂ) • (1 : M) = ∑ d : Fin K, (C : ℂ) • v d d := by
      rw [← hv_sum, Finset.smul_sum]
    rw [h1]
    refine finset_sum_le_sum Finset.univ fun d _ ↦ ?_
    have hc := star_right_conjugate_le_of_le (u := V d) hE_hi
    rwa [mul_smul_comm, smul_mul_assoc, hV_conj d] at hc
  have hscale : ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ((C : ℂ) • (1 : M))) = ((C / K : ℝ) : ℂ) • (1 : M) := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_eq_div]
  refine ⟨V, hV_unit, ?_, ?_⟩
  · have h := smul_le_smul_of_le (inv_nonneg.mpr hK_real.le) hlo
    rw [smul_neg, hscale] at h
    simpa only [Complex.ofReal_inv] using h
  · have h := smul_le_smul_of_le (inv_nonneg.mpr hK_real.le) hhi
    rw [hscale] at h
    simpa only [Complex.ofReal_inv] using h

/-- Combine two unitary averaging families `U : Fin N₀ → M` and `V : Fin K → M` into a single
family indexed by `Fin (K * N₀)` and deduce the final operator-norm bound. -/
private lemma combine_two_step_dixmier {K N₀ : ℕ} (hK : 0 < K) (hN₀ : 0 < N₀)
    {x s E : M} (hx : 0 ≤ x) {C μ : ℝ} (hC : 0 < C)
    (hxs : 0 ≤ x - s ∧ x - s ≤ ((C / K : ℝ) : ℂ) • (1 : M))
    {U : Fin N₀ → M} (hU_unit : ∀ b, star (U b) * U b = 1 ∧ U b * star (U b) = 1)
    (havg1 : ((((N₀ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ b : Fin N₀, U b * s * star (U b)) =
      (μ : ℂ) • (1 : M) + E)
    {V : Fin K → M} (hV_unit : ∀ d, star (V d) * V d = 1 ∧ V d * star (V d) = 1)
    (hV_lo : -(((C / K : ℝ) : ℂ) • (1 : M)) ≤
      ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ d : Fin K, V d * E * star (V d)))
    (hV_hi : ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ d : Fin K, V d * E * star (V d)) ≤
      ((C / K : ℝ) : ℂ) • (1 : M)) :
    ∃ u : Fin (K * N₀) → M,
      (∀ i, star (u i) * u i = 1 ∧ u i * star (u i) = 1) ∧
      ‖((((K * N₀ : ℕ) : ℝ)⁻¹ : ℂ) • ∑ i : Fin (K * N₀), u i * x * star (u i)) -
        (μ : ℂ) • (1 : M)‖ ≤ 2 * C / K := by
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKN_pos : (0 : ℝ) < (K * N₀ : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hK hN₀)
  let prodEquiv : Fin (K * N₀) ≃ Fin K × Fin N₀ := finProdFinEquiv.symm
  let u : Fin (K * N₀) → M := fun idx ↦ V (prodEquiv idx).1 * U (prodEquiv idx).2
  have hu_unit : ∀ idx, star (u idx) * u idx = 1 ∧ u idx * star (u idx) = 1 := fun idx ↦ by
    dsimp only [u]
    constructor
    · rw [star_mul, mul_assoc, ← mul_assoc (star (V _)), (hV_unit _).1, one_mul, (hU_unit _).1]
    · rw [star_mul, mul_assoc, ← mul_assoc (U _), (hU_unit _).2, one_mul, (hV_unit _).2]
  have havg_split : ∀ y : M,
      ((((K * N₀ : ℕ) : ℝ)⁻¹ : ℂ) • ∑ idx : Fin (K * N₀), u idx * y * star (u idx)) =
      ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ d : Fin K,
        V d * (((((N₀ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ b : Fin N₀, U b * y * star (U b))) * star (V d)) := by
    intro y
    rw [Equiv.sum_comp prodEquiv
      (fun p : Fin K × Fin N₀ ↦ (V p.1 * U p.2) * y * star (V p.1 * U p.2)),
      Fintype.sum_prod_type]
    have hinv : ((((K * N₀ : ℕ) : ℝ)⁻¹ : ℂ)) =
        (((K : ℝ)⁻¹ : ℝ) : ℂ) * (((N₀ : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [mul_inv]
    rw [hinv, mul_smul, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ by rw [star_mul]; simp only [mul_assoc]
  set avgX : M := (((K * N₀ : ℕ) : ℝ)⁻¹ : ℂ) • ∑ idx : Fin (K * N₀), u idx * x * star (u idx)
  set avgS : M := (((K * N₀ : ℕ) : ℝ)⁻¹ : ℂ) • ∑ idx : Fin (K * N₀), u idx * s * star (u idx)
  set avgDiff : M :=
    (((K * N₀ : ℕ) : ℝ)⁻¹ : ℂ) • ∑ idx : Fin (K * N₀), u idx * (x - s) * star (u idx)
  have havg_eq : avgX - (μ : ℂ) • (1 : M) = avgDiff + (avgS - (μ : ℂ) • (1 : M)) := by
    have h1 : avgX = avgDiff + avgS := by
      dsimp only [avgX, avgDiff, avgS]
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun idx _ ↦ by noncomm_ring
    rw [h1]; abel
  have hdiff_lo : 0 ≤ avgDiff := by
    dsimp only [avgDiff]
    rw [← Complex.ofReal_inv, ← real_smul_eq_coe_smul]
    exact smul_nonneg (by positivity)
      (Finset.sum_nonneg fun idx _ ↦ star_right_conjugate_nonneg hxs.1 (u idx))
  have hdiff_hi : avgDiff ≤ ((C / K : ℝ) : ℂ) • (1 : M) := by
    have hsum_le : ∑ idx : Fin (K * N₀), u idx * (x - s) * star (u idx) ≤
        (((K * N₀ : ℕ) : ℝ) : ℂ) • (((C / K : ℝ) : ℂ) • (1 : M)) := by
      calc ∑ idx : Fin (K * N₀), u idx * (x - s) * star (u idx)
          ≤ ∑ _idx : Fin (K * N₀), ((C / K : ℝ) : ℂ) • (1 : M) :=
            finset_sum_le_sum Finset.univ fun idx _ ↦ by
              have h1 := star_right_conjugate_le_of_le (u := u idx) hxs.2
              rwa [mul_smul_comm, smul_mul_assoc, mul_one, (hu_unit idx).2] at h1
        _ = (((K * N₀ : ℕ) : ℝ) : ℂ) • (((C / K : ℝ) : ℂ) • (1 : M)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℂ (K * N₀), Complex.ofReal_natCast]
    dsimp only [avgDiff]
    rw [← Complex.ofReal_inv]
    calc ((((K * N₀ : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ idx : Fin (K * N₀), u idx * (x - s) * star (u idx)
        ≤ ((((K * N₀ : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          ((((K * N₀ : ℕ) : ℝ) : ℂ) • (((C / K : ℝ) : ℂ) • (1 : M))) :=
          smul_le_smul_of_le (by positivity) hsum_le
      _ = ((C / K : ℝ) : ℂ) • (1 : M) := by
          rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hKN_pos.ne',
            Complex.ofReal_one, one_smul]
  have havgS_eq : avgS - (μ : ℂ) • (1 : M) =
      ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ d : Fin K, V d * E * star (V d)) := by
    dsimp only [avgS]; rw [havg_split s, havg1]
    have hterm : ∀ d : Fin K, V d * ((μ : ℂ) • (1 : M) + E) * star (V d) =
        (μ : ℂ) • (1 : M) + V d * E * star (V d) := fun d ↦ by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, (hV_unit d).2]
    have hconst : ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ((K : ℕ) • ((μ : ℂ) • (1 : M)))) =
        (μ : ℂ) • (1 : M) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ K, smul_smul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hK_real.ne', Complex.ofReal_one, one_smul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_add, hconst]
    abel
  have hsa_avgX : IsSelfAdjoint (avgX - (μ : ℂ) • (1 : M)) := by
    have hterm_sa : ∀ w : M, star (w * x * star w) = w * x * star w := fun w ↦ by
      rw [star_mul, star_mul, star_star, hx.isSelfAdjoint.star_eq, mul_assoc]
    have h1 : IsSelfAdjoint avgX := by
      dsimp only [avgX]
      rw [IsSelfAdjoint, ← Complex.ofReal_inv, star_smul, RCLike.star_def, Complex.conj_ofReal,
        star_sum]
      congr 1; refine Finset.sum_congr rfl fun idx _ ↦ hterm_sa (u idx)
    have h2 : IsSelfAdjoint ((μ : ℂ) • (1 : M)) := by
      rw [IsSelfAdjoint, star_smul, RCLike.star_def, Complex.conj_ofReal, star_one]
    exact h1.sub h2
  have hbound_lo : -(((2 * C / K : ℝ) : ℂ) • (1 : M)) ≤ avgX - (μ : ℂ) • (1 : M) := by
    rw [havg_eq, havgS_eq]
    have hle_ck : C / K ≤ 2 * C / K := by
      have h2 : 2 * C / K = 2 * (C / K) := by ring
      linarith [div_pos hC hK_real]
    have h1 : -(((2 * C / K : ℝ) : ℂ) • (1 : M)) ≤ -(((C / K : ℝ) : ℂ) • (1 : M)) :=
      neg_le_neg (smul_le_smul_of_nonneg hle_ck zero_le_one)
    calc -(((2 * C / K : ℝ) : ℂ) • (1 : M))
        ≤ 0 + -(((C / K : ℝ) : ℂ) • (1 : M)) := by rwa [zero_add]
      _ ≤ avgDiff + ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ d : Fin K, V d * E * star (V d)) :=
          add_le_add hdiff_lo hV_lo
  have hbound_hi : avgX - (μ : ℂ) • (1 : M) ≤ ((2 * C / K : ℝ) : ℂ) • (1 : M) := by
    rw [havg_eq, havgS_eq]
    have h2 : ((C / K : ℝ) : ℂ) • (1 : M) + ((C / K : ℝ) : ℂ) • (1 : M) =
        ((2 * C / K : ℝ) : ℂ) • (1 : M) := by
      rw [← add_smul, ← Complex.ofReal_add]; congr 2; ring
    exact (add_le_add hdiff_hi hV_hi).trans_eq h2
  exact ⟨u, hu_unit, norm_le_of_neg_smul_le_of_le_smul hsa_avgX (by positivity) hbound_lo hbound_hi⟩

/-- **2-step Dixmier unitary averaging** in a Type $\mathrm{II}_1$ factor: every positive element
$x \in M_+$ can be averaged by finitely many unitaries in $M$ to lie within $\varepsilon$ in
operator norm of a nonnegative scalar multiple $\mu \cdot 1$. -/
theorem exists_dixmier_unitary_average {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {x : M} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_ : 0 < m) (u : Fin m → M) (μ : ℝ),
      0 ≤ μ ∧
      (∀ i, star (u i) * u i = 1 ∧ u i * star (u i) = 1) ∧
      ‖(((m : ℝ)⁻¹ : ℂ) • ∑ i : Fin m, u i * x * star (u i)) - (μ : ℂ) • (1 : M)‖ < ε := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  set C : ℝ := ‖x‖ + 1
  have hC : 0 < C := by positivity
  have hx_le : x ≤ (C : ℂ) • (1 : M) :=
    (le_norm_smul_one_of_nonneg hx).trans (smul_le_smul_of_nonneg (by linarith) zero_le_one)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (3 * C / ε)
  set K : ℕ := max K₀ 2
  have hK2 : 2 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hCK_lt : C / K < ε / 3 := by
    have h1 : 3 * C / ε < K := hK₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_iff₀ hK_real_pos]
    have h2 : 3 * C < K * ε := (div_lt_iff₀ hε).mp h1
    linarith
  let P : ℕ → M := fun k ↦ if k = 0 then 1 else spectralProjGt x hx ((k : ℝ) * C / K)
  have hPp : ∀ k, IsStarProjection (P k) := fun k ↦ by
    by_cases hk : k = 0
    · simp [P, hk]
    · simp [P, hk, isStarProjection_spectralProjGt]
  have hP_anti : ∀ k, StarProjection.ProjLe (P (k + 1)) (P k) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [P, StarProjection.projLe_one_right]
    · simp only [P, Nat.succ_ne_zero, ↓reduceIte, hk]
      refine projLe_spectralProjGt hx ?_
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC.le) hK_real_pos.le
  have hPK : P K = 0 := by
    have hK_ne : K ≠ 0 := Nat.pos_iff_ne_zero.mp hK_pos
    have hKC : (K : ℝ) * C / K = C := mul_div_cancel_left₀ C hK_real_pos.ne'
    simp only [P, hK_ne, ↓reduceIte, hKC]
    exact spectralProjGt_eq_zero_of_le hx hx_le
  let q : Fin K → M := fun k ↦ P k.val - P (k.val + 1)
  have hqp : ∀ k, IsStarProjection (q k) := fun k ↦
    projLe_isStarProjection_sub (hPp k.val) (hPp (k.val + 1)) (hP_anti k.val)
  have hP_le : ∀ {a b : ℕ}, a ≤ b → StarProjection.ProjLe (P b) (P a) := by
    intro a b hab
    induction hab with
    | refl => exact StarProjection.projLe_refl (hPp a)
    | @step b _ ih => exact projLe_trans (hP_anti b) ih
  have hqo : ∀ i j : Fin K, i ≠ j → q i * q j = 0 := by
    have hlt : ∀ i j : Fin K, i.val < j.val → q i * q j = 0 := fun i j hij ↦ by
      have h1 : StarProjection.ProjLe (P j.val) (P (i.val + 1)) := hP_le hij
      have h2 : StarProjection.ProjLe (P (j.val + 1)) (P (i.val + 1)) :=
        hP_le (Nat.le_succ_of_le hij)
      have h1' : StarProjection.ProjLe (P j.val) (P i.val) := hP_le hij.le
      have h2' : StarProjection.ProjLe (P (j.val + 1)) (P i.val) := hP_le (Nat.le_succ_of_le hij.le)
      dsimp only [q]
      rw [sub_mul, mul_sub, mul_sub,
        h1'.mul_eq_right (hPp j.val) (hPp i.val),
        h2'.mul_eq_right (hPp (j.val + 1)) (hPp i.val),
        h1.mul_eq_right (hPp j.val) (hPp (i.val + 1)),
        h2.mul_eq_right (hPp (j.val + 1)) (hPp (i.val + 1))]
      abel
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hqp j) (hqp i) (hlt j i h)
  have hq_sum : ∑ k : Fin K, q k = 1 := by
    rw [show (∑ k : Fin K, q k) = ∑ k ∈ Finset.range K, (P k - P (k + 1)) from
      Fin.sum_univ_eq_sum_range (fun k ↦ P k - P (k + 1)) K]
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (P k - P (k + 1)) = P 0 - P n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; abel
    rw [htel K, hPK, sub_zero]; simp [P]
  let s : M := ∑ k : Fin K, (((k.val : ℝ) * C / K : ℝ) : ℂ) • q k
  have hs_abel : s = (((C / K : ℝ) : ℂ) •
      ∑ k ∈ Finset.Ico 1 K, spectralProjGt x hx ((k : ℝ) * C / K)) := by
    have hcoeff : ∀ k : ℕ, (((k : ℝ) * C / K : ℝ) : ℂ) = (((C / K : ℝ) : ℂ) * (k : ℂ)) :=
      fun k ↦ by push_cast; ring
    have h1 : s = (((C / K : ℝ) : ℂ) • ∑ k ∈ Finset.range K, (k : ℂ) • (P k - P (k + 1))) := by
      dsimp only [s, q]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) * C / K : ℝ) : ℂ) • (P k - P (k + 1))) K,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k, mul_smul]
    have htel2 : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (k : ℂ) • (P k - P (k + 1)) =
          (∑ k ∈ Finset.Ico 1 n, P k) - ((n - 1 : ℕ) : ℂ) • P n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [Finset.sum_range_succ, ih]
          have hico : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : (n + 1) ∉ Finset.Ico 1 (n + 1) := by simp
          rw [hico, Finset.sum_insert hnot]
          simp only [Nat.add_sub_cancel, smul_sub]
          have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
          rw [hcast, add_smul, one_smul]; abel
    rw [h1, htel2 K, hPK, smul_zero, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    simp [P, hk0]
  have hxs : 0 ≤ x - s ∧ x - s ≤ ((C / K : ℝ) : ℂ) • (1 : M) := by
    obtain ⟨hlo, hhi⟩ := spectral_sandwich hx hC hx_le hK_pos
    rw [← hs_abel] at hlo
    constructor
    · exact sub_nonneg.mpr hlo
    · have hsplit : Finset.range K = insert 0 (Finset.Ico 1 K) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0_not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
      rw [hsplit, Finset.sum_insert h0_not, smul_add, ← hs_abel] at hhi
      have hp0_le : (((C / K : ℝ) : ℂ) • spectralProjGt x hx ((0 : ℕ) * C / K)) ≤
          ((C / K : ℝ) : ℂ) • (1 : M) :=
        smul_le_smul_of_le (by positivity)
          (isStarProjection_le_one (isStarProjection_spectralProjGt _ _ _))
      exact sub_le_iff_le_add.mpr (hhi.trans (add_le_add_left hp0_le s))
  -- Split each `q k` into pieces of dimension `1 / (K * K)` plus remainder `rk k`
  set M₀ : ℕ := K * K
  have hM₀_pos : 0 < M₀ := Nat.mul_pos hK_pos hK_pos
  have hM₀_ne0 : (M₀ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM₀_pos.ne'
  choose mk ek rk hekp hekle heko hekD hrkp hrkle hekr hsumk hDrk using
    fun k : Fin K ↦ exists_fin_split_of_dimension hT (hqp k) hM₀_pos
  set R : M := ∑ k : Fin K, rk k
  have hrk_orth : ∀ i j : Fin K, i ≠ j → rk i * rk j = 0 := fun i j hij ↦ by
    calc rk i * rk j = (rk i * q i) * (q j * rk j) := by
          rw [StarProjection.projLe_iff.mp (hrkle i), (hrkle j).mul_eq_right (hrkp j) (hqp j)]
      _ = rk i * (q i * q j) * rk j := by simp only [mul_assoc]
      _ = 0 := by rw [hqo i j hij, mul_zero, zero_mul]
  have hRp : IsStarProjection R :=
    isStarProjection_finset_sum Finset.univ rk (fun k _ ↦ hrkp k)
      (fun i _ j _ hij ↦ hrk_orth i j hij)
  have hDR : D R < (K : ℝ≥0∞)⁻¹ := by
    have hM₀_real : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_pos
    have hinv_ne : (M₀ : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hM₀_ne0
    have hDR_eq : D R = ∑ k : Fin K, D (rk k) :=
      dimension_finset_sum hD Finset.univ rk (fun k _ ↦ hrkp k)
        (fun i _ j _ hij ↦ hrk_orth i j hij)
    have hfin : ∀ k : Fin K, D (rk k) ≠ ⊤ := fun k ↦ ((hDrk k).trans hinv_ne.lt_top).ne
    have hlt_real : (D R).toReal < (K : ℝ)⁻¹ := by
      rw [hDR_eq, ENNReal.toReal_sum (fun k _ ↦ hfin k)]
      have hterm : ∀ k : Fin K, (D (rk k)).toReal < (M₀ : ℝ)⁻¹ := fun k ↦ by
        have h := ENNReal.toReal_strict_mono hinv_ne (hDrk k)
        rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
      have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
      have hsum_lt : ∑ k : Fin K, (D (rk k)).toReal < ∑ _k : Fin K, (M₀ : ℝ)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty hne (fun k _ ↦ hterm k)
      have hrhs : ∑ _k : Fin K, (M₀ : ℝ)⁻¹ = (K : ℝ)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M₀,
          Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hK_real_pos.ne', one_mul]
      exact hrhs ▸ hsum_lt
    have hDR_ne : D R ≠ ⊤ := by rw [hDR_eq]; exact ENNReal.sum_ne_top.mpr (fun k _ ↦ hfin k)
    calc D R = ENNReal.ofReal (D R).toReal := (ENNReal.ofReal_toReal hDR_ne).symm
      _ < ENNReal.ofReal (K : ℝ)⁻¹ :=
          (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hK_real_pos)).mpr hlt_real
      _ = (K : ℝ≥0∞)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos hK_real_pos, ENNReal.ofReal_natCast]
  -- Collect all `1 / M₀` pieces
  let ι := Σ k : Fin K, Fin (mk k)
  let N₀ : ℕ := Fintype.card ι
  let equiv : Fin N₀ ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin N₀ → M := fun a ↦ ek (equiv a).1 (equiv a).2
  let c : Fin N₀ → ℝ := fun a ↦ ((equiv a).1.val : ℝ) * C / K
  have hep : ∀ a, IsStarProjection (e a) := fun a ↦ hekp (equiv a).1 (equiv a).2
  have heD : ∀ a, D (e a) = (M₀ : ℝ≥0∞)⁻¹ := fun a ↦ hekD (equiv a).1 (equiv a).2
  have heo : ∀ a b : Fin N₀, a ≠ b → e a * e b = 0 := fun a b hab ↦ by
    have hne : equiv a ≠ equiv b := fun h ↦ hab (equiv.injective h)
    by_cases hk : (equiv a).1 = (equiv b).1
    · rcases ha_eq : equiv a with ⟨k₁, j₁⟩
      rcases hb_eq : equiv b with ⟨k₂, j₂⟩
      simp only [ha_eq, hb_eq] at hk hne
      subst hk
      have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
      dsimp only [e]; rw [ha_eq, hb_eq]; exact heko k₁ j₁ j₂ hj
    · dsimp only [e]
      calc ek (equiv a).1 (equiv a).2 * ek (equiv b).1 (equiv b).2
          = (ek (equiv a).1 (equiv a).2 * q (equiv a).1) *
              (q (equiv b).1 * ek (equiv b).1 (equiv b).2) := by
            rw [StarProjection.projLe_iff.mp (hekle _ _),
              (hekle _ _).mul_eq_right (hekp _ _) (hqp _)]
        _ = ek (equiv a).1 (equiv a).2 * (q (equiv a).1 * q (equiv b).1) *
              ek (equiv b).1 (equiv b).2 := by simp only [mul_assoc]
        _ = 0 := by rw [hqo _ _ hk, mul_zero, zero_mul]
  have he_sum : ∑ a : Fin N₀, e a = 1 - R := by
    have h1 : (∑ a : Fin N₀, e a) + R = 1 := by
      have hre : ∑ a : Fin N₀, e a = ∑ k : Fin K, ∑ j : Fin (mk k), ek k j := by
        rw [Equiv.sum_comp equiv (fun p : ι ↦ ek p.1 p.2), Fintype.sum_sigma]
      rw [hre, ← Finset.sum_add_distrib]
      simpa only [hsumk] using hq_sum
    exact eq_sub_of_add_eq h1
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have hN0 : N₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hsum0 : ∑ a : Fin N₀, e a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ (Nat.not_lt_zero a.val (hN0 ▸ a.isLt)).elim
    have hR1 : R = 1 := (sub_eq_zero.mp (he_sum.symm.trans hsum0)).symm
    have hlt : (1 : ℝ≥0∞) < (K : ℝ≥0∞)⁻¹ := by simpa [hR1, hD1] using hDR
    have hle : (K : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact_mod_cast (show 1 ≤ K by omega)
    exact not_lt_of_ge hle hlt
  have hN₀_real_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀_pos
  have heR_orth : ∀ a : Fin N₀, e a * R = 0 := fun a ↦ by
    dsimp only [R]; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : (equiv a).1 = k
    · subst hk; exact hekr _ _
    · calc e a * rk k = (e a * q (equiv a).1) * (q k * rk k) := by
            rw [StarProjection.projLe_iff.mp (hekle _ _), (hrkle k).mul_eq_right (hrkp k) (hqp k)]
        _ = e a * (q (equiv a).1 * q k) * rk k := by simp only [mul_assoc]
        _ = 0 := by rw [hqo _ _ hk, mul_zero, zero_mul]
  have hs_decomp : s = (∑ a : Fin N₀, (c a : ℂ) • e a) +
      ∑ k : Fin K, (((k.val : ℝ) * C / K : ℝ) : ℂ) • rk k := by
    dsimp only [s]
    have hre : ∑ a : Fin N₀, (c a : ℂ) • e a =
        ∑ k : Fin K, ∑ j : Fin (mk k), (((k.val : ℝ) * C / K : ℝ) : ℂ) • ek k j := by
      rw [Equiv.sum_comp equiv (fun p : ι ↦ (((p.1.val : ℝ) * C / K : ℝ) : ℂ) • ek p.1 p.2),
        Fintype.sum_sigma]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hsumk k, smul_add, Finset.smul_sum]
  -- Apply Step 1 unitaries `U : Fin N₀ → M`
  obtain ⟨U, hU_unit, hU_avg, hU_fix⟩ := exists_cyclic_shift_on_proj hT hN₀_pos
    (ENNReal.inv_ne_top.mpr hM₀_ne0).lt_top hep heo heD hRp he_sum heR_orth
  set μ : ℝ := (N₀ : ℝ)⁻¹ * ∑ a : Fin N₀, c a
  have hμ_nn : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr hN₀_real_pos.le)
    (Finset.sum_nonneg fun a _ ↦ by dsimp only [c]; positivity)
  have hμ_le : μ ≤ C := by
    have hca : ∀ a : Fin N₀, c a ≤ C := fun a ↦ by
      dsimp only [c]; rw [div_le_iff₀ hK_real_pos]
      have : ((equiv a).1.val : ℝ) ≤ K := by exact_mod_cast (equiv a).1.isLt.le
      nlinarith
    calc μ = (N₀ : ℝ)⁻¹ * ∑ a : Fin N₀, c a := rfl
      _ ≤ (N₀ : ℝ)⁻¹ * ∑ _a : Fin N₀, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hca a)
            (inv_nonneg.mpr hN₀_real_pos.le)
      _ = C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hN₀_real_pos.ne', one_mul]
  set sRem : M := ∑ k : Fin K, (((k.val : ℝ) * C / K : ℝ) : ℂ) • rk k
  have hsRem_R : R * sRem = sRem ∧ sRem * R = sRem := by
    have hrk_le_R : ∀ k, StarProjection.ProjLe (rk k) R := fun k ↦ by
      refine StarProjection.projLe_iff.mpr ?_
      dsimp only [R]; rw [Finset.mul_sum, Finset.sum_eq_single k]
      · exact (hrkp k).isIdempotentElem.eq
      · intro j _ hjk; exact hrk_orth k j hjk.symm
      · intro h; exact (h (Finset.mem_univ k)).elim
    constructor
    · dsimp only [sRem]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, (hrk_le_R k).mul_eq_right (hrkp k) hRp]
    · dsimp only [sRem]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_assoc, (hrk_le_R k).mul_eq]
  set E : M := sRem - (μ : ℂ) • R
  have havg1 : ((((N₀ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ b : Fin N₀, U b * s * star (U b)) =
      (μ : ℂ) • (1 : M) + E := by
    have hsplit : ∀ b, U b * s * star (U b) =
        U b * (∑ a : Fin N₀, (c a : ℂ) • e a) * star (U b) + sRem := fun b ↦ by
      rw [hs_decomp, mul_add, add_mul, hU_fix sRem hsRem_R.1 hsRem_R.2 b]
    have hconst : ((((N₀ : ℝ)⁻¹ : ℝ) : ℂ) • ((N₀ : ℕ) • sRem)) = sRem := by
      rw [← Nat.cast_smul_eq_nsmul ℂ N₀, smul_smul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hN₀_real_pos.ne', Complex.ofReal_one, one_smul]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_add, hconst]
    have hU_avg' : ((((N₀ : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ b : Fin N₀, U b * (∑ a : Fin N₀, (c a : ℂ) • e a) * star (U b)) =
        (μ : ℂ) • (1 - R) := by
      simpa only [Complex.ofReal_inv] using hU_avg c
    rw [hU_avg', smul_sub]
    dsimp only [E]; abel
  have hE_bounds : -((C : ℂ) • R) ≤ E ∧ E ≤ (C : ℂ) • R := by
    have hE_eq : E = ∑ k : Fin K, (((((k.val : ℝ) * C / K) - μ) : ℝ) : ℂ) • rk k := by
      dsimp only [E, sRem, R]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_sub, sub_smul]
    rw [hE_eq]
    constructor
    · have h1 : -((C : ℂ) • R) = ∑ k : Fin K, ((-C : ℝ) : ℂ) • rk k := by
        dsimp only [R]; rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_neg, neg_smul]
      rw [h1]
      refine finset_sum_le_sum Finset.univ fun k _ ↦ smul_le_smul_of_nonneg ?_
        (isStarProjection_nonneg (hrkp k))
      have hk_nn : 0 ≤ (k.val : ℝ) * C / K := by positivity
      linarith
    · have h1 : (C : ℂ) • R = ∑ k : Fin K, (C : ℂ) • rk k := by dsimp only [R]; rw [Finset.smul_sum]
      rw [h1]
      refine finset_sum_le_sum Finset.univ fun k _ ↦ smul_le_smul_of_nonneg ?_
        (isStarProjection_nonneg (hrkp k))
      have hk_le : (k.val : ℝ) * C / K ≤ C := by
        rw [div_le_iff₀ hK_real_pos]
        have : (k.val : ℝ) ≤ K := by exact_mod_cast k.isLt.le
        nlinarith
      linarith
  -- Step 2: cover `R` by `g₀` with `D g₀ = 1 / K` and apply `exists_cyclic_average_of_le_proj`
  have h1R_p : IsStarProjection (1 - R) := hRp.one_sub
  have hDR_le : D R ≤ (K : ℝ≥0∞)⁻¹ := hDR.le
  have h1R_D : D (1 - R) = 1 - D R := by
    have hadd :=
      hD.apply_eq_add_sub isStarProjection_one_mem hRp (StarProjection.projLe_one_right R)
    rw [hD1] at hadd
    have hDR_ne : D R ≠ ⊤ := (hDR_le.trans_lt ((ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr hK_pos.ne')).lt_top)).ne
    rw [hadd, ENNReal.add_sub_cancel_left hDR_ne]
  have hdiff_le : (K : ℝ≥0∞)⁻¹ - D R ≤ D (1 - R) := by
    rw [h1R_D]
    exact tsub_le_tsub_right (by rw [ENNReal.inv_le_one]; exact_mod_cast (show 1 ≤ K by omega)) _
  obtain ⟨g₀', hg₀'p, hg₀'le, hDg₀'⟩ := exists_projLe_with_dimension hT h1R_p hdiff_le
  have hRg₀' : R * g₀' = 0 := by
    have h1 : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hRp.isIdempotentElem.eq, sub_self]
    calc R * g₀' = R * ((1 - R) * g₀') := by rw [hg₀'le.mul_eq_right hg₀'p h1R_p]
      _ = (R * (1 - R)) * g₀' := by rw [mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
  set g₀ : M := R + g₀'
  have hg₀p : IsStarProjection g₀ := isStarProjection_add hRp hg₀'p hRg₀'
  have hDg₀ : D g₀ = (K : ℝ≥0∞)⁻¹ := by
    rw [hD.map_add_of_mul_eq_zero hRp hg₀'p hRg₀', hDg₀', add_tsub_cancel_of_le hDR_le]
  have hR_le_g₀ : R ≤ g₀ := by
    have h : g₀ - R = g₀' := by dsimp only [g₀]; abel
    exact sub_nonneg.mp (h ▸ isStarProjection_nonneg hg₀'p)
  have hCg : (C : ℂ) • R ≤ (C : ℂ) • g₀ := smul_le_smul_of_le hC.le hR_le_g₀
  obtain ⟨V, hV_unit, hV_lo, hV_hi⟩ := exists_cyclic_average_of_le_proj hT hK_pos hg₀p hDg₀
    ((neg_le_neg hCg).trans hE_bounds.1) (hE_bounds.2.trans hCg)
  have hV_lo' : -(((C / K : ℝ) : ℂ) • (1 : M)) ≤
      ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ d : Fin K, V d * E * star (V d)) := by
    simpa only [Complex.ofReal_inv] using hV_lo
  have hV_hi' : ((((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ d : Fin K, V d * E * star (V d)) ≤
      ((C / K : ℝ) : ℂ) • (1 : M) := by
    simpa only [Complex.ofReal_inv] using hV_hi
  obtain ⟨u, hu_unit, hnorm⟩ := combine_two_step_dixmier hK_pos hN₀_pos hx hC hxs
    hU_unit havg1 hV_unit hV_lo' hV_hi'
  refine ⟨K * N₀, Nat.mul_pos hK_pos hN₀_pos, u, μ, hμ_nn, hu_unit, ?_⟩
  have hlt : 2 * C / K < ε := by
    have : 2 * C / K = 2 * (C / K) := by ring
    linarith
  exact hnorm.trans_lt hlt

end DixmierAverage

end VonNeumannAlgebra
