module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DifferentialIrred
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DifferentialGalois
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.NilpotentPurity
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.OverconvergentField
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PicardVessiotRing
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.TateAlgebra

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor-Product Differential Semisimplicity and Dwork Purity Rigidity

Under standard Lean axioms, bridge from single-factor Dwork differential semisimplicity
(`DifferentialIrred`) and
Chevalley–Picard–Vessiot tensor-product semisimplicity (`DifferentialGalois`) to exact purity
rigidity (`NilpotentPurity`) for horizontal Frobenius eigenvectors on `TateDisk p r_q`:

- **Part 1 (`OverconvergentRing` Frobenius)**: `frobOverconvergentRing`,
  `frobOverconvergentRing_ofTateDisk`, `constantCoeff_frobOverconvergentRing`, and
  `overconvergentDeriv_frobOverconvergentRing`.
- **Part 2 (Tensor ODE, nilpotency, and semisimplicity)**: `tensorMatrixProd_reindex_ode`,
  `tensorJordanOp_pow_eq_zero`, `tensorJordanOp_reindex_pow_eq_zero`,
  `isDiffSemisimple_of_linearEquiv`, and `isDiffSemisimple_ofMatrix_tensorMatrixSum`.
- **Part 3 (No-poles regularity & dual Frobenius eigenvectors)**:
  `exists_overconvergentRing_of_dual_horizontal` and
  `exists_dual_evalZero_eigenvector_of_isDiffSemisimple`.
- **Part 4 (Crown Purity Rigidity Theorem)**: `eigenvalue_eq_of_dwork_tensor_frob`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Matrix TensorProduct

/-! ### Part 1: Frobenius Endomorphism on `OverconvergentRing p` -/

section FrobOverconvergent

variable {p : ℕ} [Fact p.Prime]

lemma frobPS_mem_overconvergentRing (q : ℕ) (hq : 0 < q) (f : OverconvergentRing p) :
    (PowerSeries.mk fun k => if q ∣ k then PowerSeries.coeff (k / q) f.val else 0) ∈
      OverconvergentRing p := by
  obtain ⟨r, hr, g, hg⟩ := f.property
  let r' : PosReal := ⟨r.val ^ ((q : ℝ)⁻¹), Real.rpow_pos_of_pos r.property _⟩
  have hr' : 1 < r'.val := Real.one_lt_rpow hr (inv_pos.mpr (Nat.cast_pos.mpr hq))
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hr'_pow : (PosReal.pow r' q).val = r.val := by
    simp only [PosReal.pow_val, r', ← Real.rpow_natCast, ← Real.rpow_mul r.property.le,
      inv_mul_cancel₀ hq_ne, Real.rpow_one]
  refine ⟨r', hr', TateDisk.frob q hq (TateDisk.restrict hr'_pow.le g), ?_⟩
  ext k
  rw [TateDisk.coeff_toPowerSeries, TateDisk.coeff_frob, PowerSeries.coeff_mk, ← hg]
  split_ifs <;> simp

private lemma toPowerSeries_frob_eq {r : PosReal} (q : ℕ) (hq : 0 < q)
    (g : TateDisk p (PosReal.pow r q)) :
    TateDisk.toPowerSeries (TateDisk.frob q hq g) =
      PowerSeries.mk fun k =>
        if q ∣ k then PowerSeries.coeff (k / q) (TateDisk.toPowerSeries g) else 0 := by
  ext k
  rw [TateDisk.coeff_toPowerSeries, TateDisk.coeff_frob, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- Frobenius `ℂ_[p]`-algebra endomorphism `f(T) ↦ f(T^q)` on `OverconvergentRing p`. -/
def frobOverconvergentRing (q : ℕ) (hq : 0 < q) :
    OverconvergentRing p →ₐ[ℂ_[p]] OverconvergentRing p where
  toFun f :=
    ⟨PowerSeries.mk fun k => if q ∣ k then PowerSeries.coeff (k / q) f.val else 0,
      frobPS_mem_overconvergentRing q hq f⟩
  map_one' := by
    apply Subtype.ext
    let r₀ : PosReal := ⟨2, by norm_num⟩
    have h1 : (1 : OverconvergentRing p).val =
        TateDisk.toPowerSeries (1 : TateDisk p (PosReal.pow r₀ q)) := by
      ext k; simp [PowerSeries.coeff_one]
    change (PowerSeries.mk fun k =>
      if q ∣ k then PowerSeries.coeff (k / q) (1 : OverconvergentRing p).val else 0) = 1
    rw [h1, ← toPowerSeries_frob_eq q hq, map_one, map_one]
  map_mul' f₁ f₂ := by
    apply Subtype.ext
    obtain ⟨r₁, hr₁, g₁, hg₁⟩ := f₁.property
    obtain ⟨r₂, hr₂, g₂, hg₂⟩ := f₂.property
    let r : PosReal := PosReal.inf r₁ r₂
    let r' : PosReal := ⟨r.val ^ ((q : ℝ)⁻¹), Real.rpow_pos_of_pos r.property _⟩
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hr'_pow : (PosReal.pow r' q).val = r.val := by
      simp only [PosReal.pow_val, r', ← Real.rpow_natCast, ← Real.rpow_mul r.property.le,
        inv_mul_cancel₀ hq_ne, Real.rpow_one]
    let g₁' : TateDisk p (PosReal.pow r' q) :=
      TateDisk.restrict (hr'_pow.le.trans (min_le_left _ _)) g₁
    let g₂' : TateDisk p (PosReal.pow r' q) :=
      TateDisk.restrict (hr'_pow.le.trans (min_le_right _ _)) g₂
    have h1 : f₁.val = TateDisk.toPowerSeries g₁' := by
      rw [← hg₁]; ext k; simp [g₁']
    have h2 : f₂.val = TateDisk.toPowerSeries g₂' := by
      rw [← hg₂]; ext k; simp [g₂']
    have h12 : (f₁ * f₂).val = TateDisk.toPowerSeries (g₁' * g₂') := by
      rw [Subalgebra.coe_mul, h1, h2, map_mul]
    change (PowerSeries.mk fun k =>
      if q ∣ k then PowerSeries.coeff (k / q) (f₁ * f₂).val else 0) =
      (PowerSeries.mk fun k => if q ∣ k then PowerSeries.coeff (k / q) f₁.val else 0) *
      (PowerSeries.mk fun k => if q ∣ k then PowerSeries.coeff (k / q) f₂.val else 0)
    rw [h12, h1, h2, ← toPowerSeries_frob_eq q hq (g₁' * g₂'),
      ← toPowerSeries_frob_eq q hq g₁', ← toPowerSeries_frob_eq q hq g₂', map_mul, map_mul]
  map_zero' := by
    apply Subtype.ext; ext k; simp
  map_add' f₁ f₂ := by
    apply Subtype.ext; ext k
    simp only [Subalgebra.coe_add, map_add, PowerSeries.coeff_mk]
    split_ifs <;> simp
  commutes' c := by
    apply Subtype.ext
    let r₀ : PosReal := ⟨2, by norm_num⟩
    have hc : (algebraMap ℂ_[p] (OverconvergentRing p) c).val =
        TateDisk.toPowerSeries (algebraMap ℂ_[p] (TateDisk p (PosReal.pow r₀ q)) c) := by
      ext k; simp [PowerSeries.coeff_C]
    change (PowerSeries.mk fun k =>
      if q ∣ k then
        PowerSeries.coeff (k / q) (algebraMap ℂ_[p] (OverconvergentRing p) c).val
      else 0) = (algebraMap ℂ_[p] (OverconvergentRing p) c).val
    rw [hc, ← toPowerSeries_frob_eq q hq, AlgHom.commutes]
    ext k; simp [PowerSeries.coeff_C]

@[simp] lemma coeff_frobOverconvergentRing (q : ℕ) (hq : 0 < q)
    (f : OverconvergentRing p) (k : ℕ) :
    PowerSeries.coeff k (frobOverconvergentRing q hq f).val =
      if q ∣ k then PowerSeries.coeff (k / q) f.val else 0 := by
  change PowerSeries.coeff k
    (PowerSeries.mk fun n => if q ∣ n then PowerSeries.coeff (n / q) f.val else 0) = _
  exact PowerSeries.coeff_mk k _

@[simp] lemma frobOverconvergentRing_ofTateDisk {r : PosReal} (hr : 1 < r.val)
    (q : ℕ) (hq : 0 < q) (f : TateDisk p (PosReal.pow r q)) :
    frobOverconvergentRing q hq (ofTateDisk (PosReal.one_lt_pow hr hq) f) =
      ofTateDisk hr (TateDisk.frob q hq f) := by
  apply Subtype.ext; ext k
  simp only [coeff_frobOverconvergentRing, ofTateDisk_val, TateDisk.coeff_toPowerSeries,
    TateDisk.coeff_frob]

@[simp] lemma constantCoeff_frobOverconvergentRing (q : ℕ) (hq : 0 < q)
    (f : OverconvergentRing p) :
    PowerSeries.constantCoeff (frobOverconvergentRing q hq f).val =
      PowerSeries.constantCoeff f.val := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_frobOverconvergentRing]
  simp

lemma overconvergentDeriv_frobOverconvergentRing (q : ℕ) (hq : 0 < q)
    (f : OverconvergentRing p) :
    overconvergentDeriv p (frobOverconvergentRing q hq f) =
      (q : ℂ_[p]) • frobOverconvergentRing q hq (overconvergentDeriv p f) := by
  apply Subtype.ext; ext k
  rw [overconvergentDeriv_val, coeff_eulerDerivPS, coeff_frobOverconvergentRing,
    SetLike.val_smul, PowerSeries.coeff_smul, smul_eq_mul, coeff_frobOverconvergentRing]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m hq, overconvergentDeriv_val, coeff_eulerDerivPS, Nat.cast_mul]
    ring
  · simp

end FrobOverconvergent

/-! ### Part 2: Tensor-Product ODE, Nilpotency, and Differential Semisimplicity -/

section TensorODEAndSemisimple

/-- Reindexed tensor-product Frobenius ODE from factor Frobenius ODEs. -/
lemma tensorMatrixProd_reindex_ode {p n m N : ℕ} [Fact p.Prime]
    (q : ℕ) (hq : 2 ≤ q) (r_q : PosReal) (hr_q : 1 < r_q.val)
    (eIdx : (Fin m → Fin n) ≃ Fin N)
    (G_fac : Fin m → Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_q q)))
    (M_fac : Fin m → Matrix (Fin n) (Fin n) (TateDisk p r_q))
    (hode_fac : ∀ (r : Fin m) (i j : Fin n),
      TateDisk.D (M_fac r i j) +
        (q : ℂ_[p]) • ∑ l : Fin n, TateDisk.frob q (by omega) (G_fac r i l) * M_fac r l j =
      ∑ l : Fin n, M_fac r i l *
        TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G_fac r l j)) :
    let G_tot := (tensorMatrixSum G_fac).reindex eIdx eIdx
    let M_tot := (tensorMatrixProd M_fac).reindex eIdx eIdx
    ∀ i j : Fin N,
      TateDisk.D (M_tot i j) +
        (q : ℂ_[p]) • ∑ l : Fin N, TateDisk.frob q (by omega) (G_tot i l) * M_tot l j =
      ∑ l : Fin N, M_tot i l *
        TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G_tot l j) := by
  intro G_tot M_tot i j
  let c : TateDisk p r_q := algebraMap ℂ_[p] (TateDisk p r_q) (q : ℂ_[p])
  have hc_smul : ∀ x : TateDisk p r_q, c * x = (q : ℂ_[p]) • x := fun x =>
    (Algebra.smul_def (q : ℂ_[p]) x).symm
  let G_res : Fin m → Matrix (Fin n) (Fin n) (TateDisk p r_q) :=
    fun r => (G_fac r).map (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)))
  let G_frob : Fin m → Matrix (Fin n) (Fin n) (TateDisk p r_q) :=
    fun r => (G_fac r).map (TateDisk.frob q (by omega))
  have hfac : ∀ r : Fin m,
      (M_fac r).map (fun x => TateDisk.D x) + c • (G_frob r * M_fac r) = M_fac r * G_res r := by
    intro r
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, G_frob, G_res, hc_smul]
    exact hode_fac r a b
  have htot := tensorMatrixProd_ode_of_factor_ode (fun x : TateDisk p r_q => TateDisk.D x)
    TateDisk.D_mul TateDisk.D_one c M_fac G_res G_frob hfac
  have hentry := congrArg (fun X => X (eIdx.symm i) (eIdx.symm j)) htot
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, hc_smul] at hentry
  have hG_frob_eq : tensorMatrixSum G_frob =
      (tensorMatrixSum G_fac).map (TateDisk.frob q (by omega)).toRingHom :=
    (tensorMatrixSum_map (TateDisk.frob q (by omega)).toRingHom G_fac).symm
  have hG_res_eq : tensorMatrixSum G_res =
      (tensorMatrixSum G_fac).map
        (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega))).toRingHom :=
    (tensorMatrixSum_map
      (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega))).toRingHom G_fac).symm
  rw [hG_frob_eq, hG_res_eq] at hentry
  have hsumL : (∑ l : Fin N, TateDisk.frob q (by omega) (G_tot i l) * M_tot l j) =
      ∑ γ : Fin m → Fin n,
        ((tensorMatrixSum G_fac).map (TateDisk.frob q (by omega)).toRingHom) (eIdx.symm i) γ *
          tensorMatrixProd M_fac γ (eIdx.symm j) := by
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [G_tot, M_tot, Matrix.reindex_apply]
  have hsumR :
      (∑ l : Fin N, M_tot i l *
          TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G_tot l j)) =
      ∑ γ : Fin m → Fin n,
        tensorMatrixProd M_fac (eIdx.symm i) γ *
          ((tensorMatrixSum G_fac).map
            (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega))).toRingHom) γ (eIdx.symm j) := by
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [G_tot, M_tot, Matrix.reindex_apply]
  rw [hsumL, hsumR]
  simpa only [M_tot, Matrix.reindex_apply, Matrix.submatrix_apply] using hentry

private lemma mul_pred_add_one_le_pow {n m : ℕ} (hn : 1 ≤ n) : m * (n - 1) + 1 ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m * (n - 1) + 1) * n ≤ n ^ m * n := Nat.mul_le_mul_right n ih
    have h1 : m * (n - 1) ≤ m * (n - 1) * n := Nat.le_mul_of_pos_right _ (by omega)
    have hstep : (m + 1) * (n - 1) + 1 = m * (n - 1) + n := by
      rw [add_mul, one_mul, add_assoc, Nat.sub_add_cancel hn]
    rw [pow_succ, hstep]
    linarith

private lemma tupleWeight_eq_of_tensorJordanOp_pow_ne_zero {K : Type*} [CommRing K] {n m : ℕ} :
    ∀ (t : ℕ) (β α : Fin m → Fin n),
      ((tensorJordanOp K n m) ^ t) β α ≠ 0 → tupleWeight β = tupleWeight α + t
  | 0, β, α, h => by
    rw [pow_zero, Matrix.one_apply] at h
    have hβα : β = α := by
      by_contra hne
      exact h (ite_eq_right hne)
    rw [hβα, add_zero]
  | t + 1, β, α, h => by
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : tensorJordanOp K n m β γ ≠ 0 := left_ne_zero_of_mul hγ
    have h2 : ((tensorJordanOp K n m) ^ t) γ α ≠ 0 := right_ne_zero_of_mul hγ
    have ih := tupleWeight_eq_of_tensorJordanOp_pow_ne_zero t γ α h2
    change tensorMatrixSum (fun _ : Fin m => jordanShiftMatrix K n) β γ ≠ 0 at h1
    rw [tensorMatrixSum_apply] at h1
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hr1 : jordanShiftMatrix K n (β r) (γ r) ≠ 0 := left_ne_zero_of_mul hr
    have hr2 : (∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) ≠ 0 :=
      right_ne_zero_of_mul hr
    have hstep : (β r).val = (γ r).val + 1 := by
      rw [jordanShiftMatrix_apply] at hr1
      by_contra hne
      exact hr1 (ite_eq_right hne)
    have hother : ∀ s ∈ Finset.univ.erase r, β s = γ s := by
      intro s hs
      by_contra hne
      exact hr2 (Finset.prod_eq_zero hs (ite_eq_right hne))
    have hwt : tupleWeight β = tupleWeight γ + 1 := by
      change (∑ s : Fin m, (β s).val) = (∑ s : Fin m, (γ s).val) + 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hstep]
      have hrest : (∑ s ∈ Finset.univ.erase r, (β s).val) = ∑ s ∈ Finset.univ.erase r, (γ s).val :=
        Finset.sum_congr rfl fun s hs => congrArg Fin.val (hother s hs)
      rw [hrest]
      ring
    omega

/-- Nilpotency of the `m`-fold tensor Jordan operator: `(tensorJordanOp K n m) ^ (n ^ m) = 0`. -/
lemma tensorJordanOp_pow_eq_zero {K : Type*} [CommRing K] {n m : ℕ} (hn : 1 ≤ n) :
    (tensorJordanOp K n m) ^ (n ^ m) = 0 := by
  ext β α
  by_contra hne
  have hwt := tupleWeight_eq_of_tensorJordanOp_pow_ne_zero (n ^ m) β α hne
  have hle := tupleWeight_le β
  have hpow := mul_pred_add_one_le_pow (m := m) hn
  omega

private lemma matrix_reindex_pow {K : Type*} [CommRing K] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α K) :
    ∀ k : ℕ, (A.reindex e e) ^ k = (A ^ k).reindex e e
  | 0 => by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  | k + 1 => by
    rw [pow_succ', pow_succ', matrix_reindex_pow e A k]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun a => A (e.symm i) a * (A ^ k) a (e.symm j)

/-- Reindexed nilpotency: `((tensorJordanOp K n m).reindex eIdx eIdx) ^ N = 0`. -/
lemma tensorJordanOp_reindex_pow_eq_zero {K : Type*} [CommRing K] {n m N : ℕ} (hn : 1 ≤ n)
    (eIdx : (Fin m → Fin n) ≃ Fin N) :
    ((tensorJordanOp K n m).reindex eIdx eIdx) ^ N = 0 := by
  have hcard : N = n ^ m := by
    have h := Fintype.card_congr eIdx
    simpa [Fintype.card_fun, Fintype.card_fin] using h.symm
  have hpow : (tensorJordanOp K n m) ^ N = 0 := hcard ▸ tensorJordanOp_pow_eq_zero hn
  rw [matrix_reindex_pow, hpow]
  ext i j
  simp [Matrix.reindex_apply]

/-- Transport of differential semisimplicity across an `L`-linear equivalence intertwining `nabla`.
-/
lemma isDiffSemisimple_of_linearEquiv {K L M₁ M₂ : Type*} [Field K] [Field L] [Algebra K L]
    {D : Derivation K L L} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (e : M₁ ≃ₗ[L] M₂) (he : ∀ m : M₁, e (dM₁.nabla m) = dM₂.nabla (e m))
    (h₁ : IsDiffSemisimple dM₁) : IsDiffSemisimple dM₂ := by
  intro W
  let W₁ : DiffSubmodule dM₁ :=
    { toSubmodule := W.toSubmodule.comap e.toLinearMap
      nabla_mem' := fun m hm => by
        change e (dM₁.nabla m) ∈ W.toSubmodule
        rw [he m]
        exact W.nabla_mem hm }
  obtain ⟨W₁', hinf, hsup⟩ := h₁ W₁
  let W₂' : DiffSubmodule dM₂ :=
    { toSubmodule := W₁'.toSubmodule.map e.toLinearMap
      nabla_mem' := by
        rintro _ ⟨m, hm, rfl⟩
        exact ⟨dM₁.nabla m, W₁'.nabla_mem hm, he m⟩ }
  refine ⟨W₂', ?_, ?_⟩
  · apply DiffSubmodule.ext
    rw [DiffSubmodule.toSubmodule_inf, DiffSubmodule.toSubmodule_bot, eq_bot_iff]
    rintro y ⟨hyW, m, hmW₁', rfl⟩
    have hm_inf : m ∈ (W₁ ⊓ W₁').toSubmodule := ⟨hyW, hmW₁'⟩
    rw [hinf, DiffSubmodule.toSubmodule_bot, Submodule.mem_bot] at hm_inf
    rw [hm_inf, map_zero]
    exact Submodule.zero_mem _
  · apply DiffSubmodule.ext
    rw [DiffSubmodule.toSubmodule_sup, DiffSubmodule.toSubmodule_top, eq_top_iff]
    intro y _
    have hmem : e.symm y ∈ (W₁ ⊔ W₁').toSubmodule := by
      rw [hsup, DiffSubmodule.toSubmodule_top]; trivial
    rw [DiffSubmodule.toSubmodule_sup, Submodule.mem_sup] at hmem
    obtain ⟨a, ha, b, hb, hab⟩ := hmem
    have hy : e a + e b = y := by
      rw [← map_add, hab, LinearEquiv.apply_symm_apply]
    exact Submodule.mem_sup.mpr ⟨e a, ha, e b, ⟨b, hb, rfl⟩, hy⟩

private lemma diffMod_intertwine_of_basis {K L M₁ M₂ ι : Type*} [Field K] [Field L] [Algebra K L]
    {D : Derivation K L L} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    [Finite ι] {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (e : M₁ ≃ₗ[L] M₂) (b : Module.Basis ι L M₁)
    (hb : ∀ a : ι, e (dM₁.nabla (b a)) = dM₂.nabla (e (b a))) (x : M₁) :
    e (dM₁.nabla x) = dM₂.nabla (e x) := by
  have : Fintype ι := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dM₁.nabla_smul, map_add, map_smul, map_smul, map_smul, dM₂.nabla_smul, hb a]

private lemma ofMatrix_neg_nabla_single {K L : Type*} [Field K] [Field L] [Algebra K L]
    {D : Derivation K L L} {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (a b : Fin n) :
    (DiffMod.ofMatrix D (-A)).nabla (Pi.single a (1 : L)) b = A b a := by
  rw [DiffMod.ofMatrix_nabla]
  have hD : D ((Pi.single a (1 : L) : Fin n → L) b) = 0 := by
    by_cases h : b = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [hD, zero_sub]
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_eq_single a]
  · simp
  · intro l _ hla; simp [Pi.single_eq_of_ne hla]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma isDiffSemisimple_of_finrank_eq_one {K L M : Type*} [Field K] [Field L] [Algebra K L]
    {D : Derivation K L L} [AddCommGroup M] [Module L M] [FiniteDimensional L M]
    (dM : DiffMod K L D M) (h1 : Module.finrank L M = 1) : IsDiffSemisimple dM := by
  intro W
  have hle : Module.finrank L W.toSubmodule ≤ 1 := h1 ▸ Submodule.finrank_le W.toSubmodule
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | htop
  · refine ⟨⊤, ?_, ?_⟩
    · apply DiffSubmodule.ext
      rw [DiffSubmodule.toSubmodule_inf, DiffSubmodule.toSubmodule_top, inf_top_eq,
        DiffSubmodule.toSubmodule_bot]
      exact Submodule.finrank_eq_zero.mp h0
    · exact sup_top_eq W
  · refine ⟨⊥, inf_bot_eq W, ?_⟩
    apply DiffSubmodule.ext
    rw [DiffSubmodule.toSubmodule_sup, DiffSubmodule.toSubmodule_bot, sup_bot_eq,
      DiffSubmodule.toSubmodule_top]
    exact Submodule.eq_top_of_finrank_eq (htop.trans h1.symm)

/-- Differential semisimplicity of the reindexed `m`-fold tensor sum connection `D + (⨁ G_r)`
whenever each factor connection `D + G_r` is semisimple. -/
theorem isDiffSemisimple_ofMatrix_tensorMatrixSum {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharZero K] [IsAlgClosed K] {D : Derivation K L L} (hconst : IsConstField K L D)
    {n m N : ℕ} (eIdx : (Fin m → Fin n) ≃ Fin N)
    (G : Fin m → Matrix (Fin n) (Fin n) L)
    (hss : ∀ r : Fin m, IsDiffSemisimple (DiffMod.ofMatrix D (-(G r)))) :
    IsDiffSemisimple (DiffMod.ofMatrix D (-((tensorMatrixSum G).reindex eIdx eIdx))) := by
  induction m generalizing N with
  | zero =>
    have hN : N = 1 := by
      have h := Fintype.card_congr eIdx
      simpa [Fintype.card_fun, Fintype.card_fin] using h.symm
    refine isDiffSemisimple_of_finrank_eq_one _ ?_
    rw [Module.finrank_fin_fun, hN]
  | succ m ih =>
    let G_tail : Fin m → Matrix (Fin n) (Fin n) L := fun r => G r.succ
    let M_tail : ℕ := Fintype.card (Fin m → Fin n)
    let eTail : (Fin m → Fin n) ≃ Fin M_tail := Fintype.equivFin (Fin m → Fin n)
    have hss_tail :
        IsDiffSemisimple (DiffMod.ofMatrix D (-((tensorMatrixSum G_tail).reindex eTail eTail))) :=
      ih eTail G_tail fun r => hss r.succ
    have hss_tp := isDiffSemisimple_tensorProduct hconst (hss 0) hss_tail
    let ePair : Fin n × Fin M_tail ≃ Fin N :=
      { toFun := fun p => eIdx (Fin.cons p.1 (eTail.symm p.2))
        invFun := fun k => (eIdx.symm k 0, eTail (Fin.tail (eIdx.symm k)))
        left_inv := fun ⟨i, j⟩ => by
          ext
          · simp
          · simp [Fin.tail_cons]
        right_inv := fun k => by
          simp [Fin.cons_self_tail] }
    let b₁ := Pi.basisFun L (Fin n)
    let b₂ := Pi.basisFun L (Fin M_tail)
    let bN := Pi.basisFun L (Fin N)
    let b12 := b₁.tensorProduct b₂
    let e : ((Fin n → L) ⊗[L] (Fin M_tail → L)) ≃ₗ[L] (Fin N → L) := b12.equiv bN ePair
    refine isDiffSemisimple_of_linearEquiv e ?_ hss_tp
    refine diffMod_intertwine_of_basis e b12 fun ⟨i, j⟩ => ?_
    have he_basis : ∀ a b, e (b₁ a ⊗ₜ[L] b₂ b) = bN (ePair (a, b)) := fun a b => by
      rw [← Module.Basis.tensorProduct_apply b₁ b₂ a b]
      exact b12.equiv_apply (b' := bN) (e := ePair) (i := (a, b))
    have htp : b12 (i, j) = b₁ i ⊗ₜ[L] b₂ j := Module.Basis.tensorProduct_apply b₁ b₂ i j
    rw [htp, he_basis, DiffMod.tensorProduct_nabla_tmul]
    set A₀ := G 0
    set A_t := (tensorMatrixSum G_tail).reindex eTail eTail
    have h1 : (DiffMod.ofMatrix D (-A₀)).nabla (b₁ i) = ∑ a : Fin n, A₀ a i • b₁ a := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b₁, Pi.basisFun_apply]
      rw [ofMatrix_neg_nabla_single, Finset.sum_eq_single a]
      · simp
      · intro l _ hla; simp [Pi.single_eq_of_ne (Ne.symm hla)]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h2 : (DiffMod.ofMatrix D (-A_t)).nabla (b₂ j) = ∑ b : Fin M_tail, A_t b j • b₂ b := by
      ext b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b₂, Pi.basisFun_apply]
      rw [ofMatrix_neg_nabla_single, Finset.sum_eq_single b]
      · simp
      · intro l _ hlb; simp [Pi.single_eq_of_ne (Ne.symm hlb)]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [h1, h2, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_add, map_sum, map_sum]
    ext k
    set α : Fin (m + 1) → Fin n := eIdx.symm k
    set β : Fin (m + 1) → Fin n := Fin.cons i (eTail.symm j)
    have hk_rhs : (DiffMod.ofMatrix D (-((tensorMatrixSum G).reindex eIdx eIdx))).nabla
        (bN (ePair (i, j))) k = tensorMatrixSum G α β := by
      rw [show bN (ePair (i, j)) = Pi.single (eIdx β) (1 : L) from Pi.basisFun_apply L (Fin N) _]
      rw [ofMatrix_neg_nabla_single]
      simp [Matrix.reindex_apply, α]
    rw [hk_rhs, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    have hL1 : (∑ a : Fin n, e ((A₀ a i • b₁ a) ⊗ₜ[L] b₂ j) k) =
        A₀ (α 0) i * if eTail (Fin.tail α) = j then 1 else 0 := by
      have hterm : ∀ a : Fin n, e ((A₀ a i • b₁ a) ⊗ₜ[L] b₂ j) k =
          A₀ a i * (if k = ePair (a, j) then 1 else 0) := fun a => by
        rw [← TensorProduct.smul_tmul', map_smul, he_basis]
        simp [bN, Pi.basisFun_apply, Pi.single_apply]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (α 0)]
      · congr 1
        have hiff : k = ePair (α 0, j) ↔ eTail (Fin.tail α) = j := by
          constructor
          · intro hk
            have := congrArg ePair.symm hk
            rw [ePair.symm_apply_apply] at this
            exact (Prod.mk.inj this).2
          · intro htail
            have : ePair.symm k = (α 0, j) := Prod.ext rfl htail
            rw [← this, ePair.apply_symm_apply]
        by_cases h : eTail (Fin.tail α) = j
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      · intro a _ ha
        have hne : k ≠ ePair (a, j) := fun hk => by
          have := congrArg ePair.symm hk
          rw [ePair.symm_apply_apply] at this
          exact ha (Prod.mk.inj this).1.symm
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hL2 : (∑ b : Fin M_tail, e (b₁ i ⊗ₜ[L] (A_t b j • b₂ b)) k) =
        (if α 0 = i then 1 else 0) * A_t (eTail (Fin.tail α)) j := by
      have hterm : ∀ b : Fin M_tail, e (b₁ i ⊗ₜ[L] (A_t b j • b₂ b)) k =
          A_t b j * (if k = ePair (i, b) then 1 else 0) := fun b => by
        rw [TensorProduct.tmul_smul, map_smul, he_basis]
        simp [bN, Pi.basisFun_apply, Pi.single_apply]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (eTail (Fin.tail α))]
      · rw [mul_comm]
        congr 1
        have hiff : k = ePair (i, eTail (Fin.tail α)) ↔ α 0 = i := by
          constructor
          · intro hk
            have := congrArg ePair.symm hk
            rw [ePair.symm_apply_apply] at this
            exact (Prod.mk.inj this).1
          · intro h0
            have : ePair.symm k = (i, eTail (Fin.tail α)) := Prod.ext h0 rfl
            rw [← this, ePair.apply_symm_apply]
        by_cases h : α 0 = i
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      · intro b _ hb
        have hne : k ≠ ePair (i, b) := fun hk => by
          have := congrArg ePair.symm hk
          rw [ePair.symm_apply_apply] at this
          exact hb (Prod.mk.inj this).2.symm
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL1, hL2, tensorMatrixSum_apply, Fin.sum_univ_succ]
    congr 1
    · have hprod0 :
          (∏ s ∈ Finset.univ.erase (0 : Fin (m + 1)), if α s = β s then (1 : L) else 0) =
            if eTail (Fin.tail α) = j then 1 else 0 := by
        have hbij :
            (∏ t : Fin m, if Fin.tail α t = eTail.symm j t then (1 : L) else 0) =
              ∏ s ∈ Finset.univ.erase (0 : Fin (m + 1)), if α s = β s then (1 : L) else 0 := by
          refine Finset.prod_bij (fun (t : Fin m) _ => t.succ) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero t, Finset.mem_univ _⟩
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro s hs
            exact ⟨Fin.pred s (Finset.ne_of_mem_erase hs), Finset.mem_univ _,
              Fin.succ_pred s (Finset.ne_of_mem_erase hs)⟩
          · intro t _
            by_cases h : α t.succ = eTail.symm j t <;> simp [Fin.tail, β, h]
        rw [← hbij]
        by_cases ht : eTail (Fin.tail α) = j
        · rw [ite_eq_left ht]
          have hfun : Fin.tail α = eTail.symm j := eTail.eq_symm_apply.mpr ht
          exact Finset.prod_eq_one fun t _ => by rw [hfun, ite_eq_left rfl]
        · rw [ite_eq_right ht]
          have hfun : Fin.tail α ≠ eTail.symm j := fun h => ht (by rw [h, eTail.apply_symm_apply])
          obtain ⟨t, htne⟩ : ∃ t : Fin m, Fin.tail α t ≠ eTail.symm j t := by
            by_contra hall; push Not at hall; exact hfun (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right htne)
      rw [hprod0]; rfl
    · simp only [A_t, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        tensorMatrixSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hprod_t :
          (∏ s ∈ Finset.univ.erase t.succ, if α s = β s then (1 : L) else 0) =
            (if α 0 = i then (1 : L) else 0) *
              ∏ u ∈ Finset.univ.erase t, if Fin.tail α u = eTail.symm j u then (1 : L) else 0 := by
        have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase t.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero t).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h0mem]
        congr 1
        symm
        refine Finset.prod_bij (fun (u : Fin m) _ => u.succ) ?_ ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero u,
            Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hu) (Fin.succ_injective _ h),
              Finset.mem_univ _⟩⟩
        · intro _ _ _ _ h; exact Fin.succ_injective _ h
        · intro s hs
          have h1 := Finset.mem_erase.mp hs
          have h2 := Finset.mem_erase.mp h1.2
          refine ⟨Fin.pred s h1.1, Finset.mem_erase.mpr ⟨fun heq => h2.1 ?_, Finset.mem_univ _⟩,
            Fin.succ_pred s h1.1⟩
          rw [← Fin.succ_pred s h1.1, heq]
        · intro u _
          by_cases h : α u.succ = eTail.symm j u <;> simp [Fin.tail, β, h]
      rw [hprod_t]
      have hβt : β t.succ = eTail.symm j t := by simp [β]
      rw [hβt]
      change (if α 0 = i then 1 else 0) * (G t.succ (α t.succ) (eTail.symm j t) * _) = _
      ring

end TensorODEAndSemisimple

/-! ### Part 3: Regularity and Dual Frobenius Eigenvector Theorem -/

section RegularityAndDualEigen

variable {p : ℕ} [Fact p.Prime]

private lemma exists_common_tateDisk {ι : Type*} [Finite ι]
    (r₀ : PosReal) (hr₀ : 1 < r₀.val) (f : ι → OverconvergentRing p) :
    ∃ (r₁ : PosReal) (hr₁ : 1 < r₁.val) (_ : r₁.val ≤ r₀.val) (g : ι → TateDisk p r₁),
      ∀ i : ι, ofTateDisk hr₁ (g i) = f i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hmem : ∀ i : ι, ∃ ρ : PosReal, 1 < ρ.val ∧
      ∃ g : TateDisk p ρ, TateDisk.toPowerSeries g = (f i).val := fun i => (f i).property
  choose ρ hρ g₀ hg₀ using hmem
  let S : Finset ℝ := insert r₀.val (Finset.univ.image fun i : ι => (ρ i).val)
  have hS : S.Nonempty := ⟨r₀.val, Finset.mem_insert_self _ _⟩
  let m : ℝ := S.min' hS
  have hm1 : 1 < m := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hr₀
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hρ i
  have hm_r₀ : m ≤ r₀.val := Finset.min'_le S r₀.val (Finset.mem_insert_self _ _)
  have hm_ρ : ∀ i : ι, m ≤ (ρ i).val := fun i =>
    Finset.min'_le S (ρ i).val
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let r₁ : PosReal := ⟨m, zero_lt_one.trans hm1⟩
  refine ⟨r₁, hm1, hm_r₀, fun i => TateDisk.restrict (hm_ρ i) (g₀ i), fun i => ?_⟩
  rw [ofTateDisk_restrict hm1 (hρ i) (hm_ρ i) (g₀ i)]
  exact Subtype.ext (hg₀ i)

private lemma neg_transpose_pow_eq_zero {K : Type*} [CommRing K] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) K} (hA : A ^ N = 0) : (-Aᵀ) ^ N = 0 := by
  have hneg : (-Aᵀ) ^ N = (-1 : K) ^ N • (Aᵀ ^ N) := by
    rw [← neg_one_smul K Aᵀ, smul_pow]
  rw [hneg, ← Matrix.transpose_pow, hA, Matrix.transpose_zero, smul_zero]

private def constCoeffOR : OverconvergentRing p →+* ℂ_[p] :=
  (PowerSeries.constantCoeff (R := ℂ_[p])).comp (OverconvergentRing p).val.toRingHom

private lemma constCoeffOR_apply (f : OverconvergentRing p) :
    constCoeffOR f = PowerSeries.constantCoeff f.val := rfl

private lemma constCoeffOR_smul (c : ℂ_[p]) (f : OverconvergentRing p) :
    constCoeffOR (c • f) = c * constCoeffOR f := by
  rw [constCoeffOR_apply, SetLike.val_smul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    constCoeffOR_apply]

private lemma constCoeffOR_ofTateDisk {r : PosReal} (hr : 1 < r.val) (f : TateDisk p r) :
    constCoeffOR (ofTateDisk hr f) = TateDisk.evalZero f := by
  rw [constCoeffOR_apply, ofTateDisk_val, ← PowerSeries.coeff_zero_eq_constantCoeff,
    TateDisk.coeff_toPowerSeries, TateDisk.evalZero_apply]

private lemma constCoeffOR_deriv (f : OverconvergentRing p) :
    constCoeffOR (overconvergentDeriv p f) = 0 := by
  rw [constCoeffOR_apply, overconvergentDeriv_val, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_eulerDerivPS]
  simp

private lemma constCoeffOR_frob (q : ℕ) (hq : 0 < q) (f : OverconvergentRing p) :
    constCoeffOR (frobOverconvergentRing q hq f) = constCoeffOR f :=
  constantCoeff_frobOverconvergentRing q hq f

private lemma ringHom_map_sum {R S ι : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : Finset ι) (g : ι → R) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, f.map_add, ih, Finset.sum_insert ha]

private lemma algHom_map_zero {K R S : Type*} [CommSemiring K] [Semiring R] [Semiring S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) : f 0 = 0 :=
  map_zero f

private lemma algHom_map_add {K R S : Type*} [CommSemiring K] [Semiring R] [Semiring S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (x y : R) : f (x + y) = f x + f y :=
  map_add f x y

private lemma algHom_map_sub {K R S : Type*} [CommSemiring K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (x y : R) : f (x - y) = f x - f y :=
  map_sub f x y

private lemma algHom_map_mul {K R S : Type*} [CommSemiring K] [Semiring R] [Semiring S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (x y : R) : f (x * y) = f x * f y :=
  map_mul f x y

private lemma algHom_map_neg {K R S : Type*} [CommSemiring K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (x : R) : f (-x) = -f x :=
  map_neg f x

private lemma algHom_map_sum {K R S ι : Type*} [CommSemiring K] [Semiring R] [Semiring S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (s : Finset ι) (g : ι → R) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  ringHom_map_sum f.toRingHom s g

private lemma mul_sum_comm_ring {R ι : Type*} [CommRing R] (s : Finset ι)
    (a : R) (f g : ι → R) :
    (∑ j ∈ s, f j * (a * g j)) = a * ∑ j ∈ s, f j * g j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma cancel_ode_ring {R : Type*} [CommRing R] (a b c S : R) :
    a * (b * c + a * S) - b * (a * c) + a * -(a * S) = 0 := by ring

private lemma ring_neg_mul {R : Type*} [Ring R] (a b : R) : -a * b = -(a * b) :=
  neg_mul a b

private lemma constCoeffOR_algebraMap (c : ℂ_[p]) :
    constCoeffOR (algebraMap ℂ_[p] (OverconvergentRing p) c) = c := by
  rw [constCoeffOR_apply, Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul, PowerSeries.coeff_one,
    ite_eq_left rfl, smul_eq_mul, mul_one]

private lemma dual_eval_eq_sum {L : Type*} [Field L] {N : ℕ}
    (ψ : Module.Dual L (Fin N → L)) (x : Fin N → L) :
    ψ x = ∑ i : Fin N, ψ (Pi.single i 1) * x i := by
  have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : L) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma exists_common_denom_overconvergentRing {N : ℕ}
    (w : Fin N → OverconvergentField p) :
    ∃ (d : OverconvergentRing p) (num : Fin N → OverconvergentRing p),
      d ≠ 0 ∧ ∀ i : Fin N,
        algebraMap (OverconvergentRing p) (OverconvergentField p) d * w i =
          algebraMap (OverconvergentRing p) (OverconvergentField p) (num i) := by
  classical
  let ιR := algebraMap (OverconvergentRing p) (OverconvergentField p)
  have hιR_inj : Function.Injective ιR :=
    IsFractionRing.injective (OverconvergentRing p) (OverconvergentField p)
  have hdiv : ∀ i : Fin N, ∃ a b : OverconvergentRing p,
      b ≠ 0 ∧ ιR b * w i = ιR a := fun i => by
    obtain ⟨a, b, hb, hwi⟩ := IsFractionRing.div_surjective (A := OverconvergentRing p) (w i)
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbL : ιR b ≠ 0 := (map_ne_zero_iff ιR hιR_inj).mpr hb0
    exact ⟨a, b, hb0, by rw [← hwi, mul_div_cancel₀ _ hbL]⟩
  choose a b hb0 hbw using hdiv
  let d : OverconvergentRing p := ∏ i : Fin N, b i
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb0 i
  refine ⟨d, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, hd0, fun i => ?_⟩
  have hd_split : d = (∏ j ∈ Finset.univ.erase i, b j) * b i := by
    rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
  calc ιR d * w i = ιR (∏ j ∈ Finset.univ.erase i, b j) * (ιR (b i) * w i) := by
        rw [hd_split, ιR.map_mul, mul_assoc]
    _ = ιR (∏ j ∈ Finset.univ.erase i, b j) * ιR (a i) := by rw [hbw i]
    _ = ιR (a i * ∏ j ∈ Finset.univ.erase i, b j) := by rw [← ιR.map_mul, mul_comm]

private lemma cleared_denom_ode_tateDisk {N : ℕ} {r r₁ : PosReal} (hr : 1 < r.val)
    (hr₁ : 1 < r₁.val) (hr₁_le : r₁.val ≤ r.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p r))
    (w : Fin N → OverconvergentField p)
    (hw : ∀ i : Fin N,
      overconvergentFieldDeriv p (w i) -
        ∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * w j = 0)
    (h : TateDisk p r₁) (y : Fin N → TateDisk p r₁)
    (hwy : ∀ i : Fin N,
      ofTateDiskField (p := p) hr₁ h * w i = ofTateDiskField (p := p) hr₁ (y i)) :
    let A₁ : Matrix (Fin N) (Fin N) (TateDisk p r₁) := -(G.map (TateDisk.restrict hr₁_le))ᵀ
    ∀ i : Fin N,
      h * TateDisk.D (y i) - TateDisk.D h * y i + h * ∑ j : Fin N, A₁ i j * y j = 0 := by
  intro A₁ i
  let φ₁ := ofTateDiskField (p := p) hr₁
  apply ofTateDiskField_injective hr₁
  have hA₁_entry : ∀ j : Fin N,
      φ₁ (A₁ i j * y j) = -(ofTateDiskField (p := p) hr (G j i) * φ₁ (y j)) := fun j => by
    rw [algHom_map_mul]
    have h1 : φ₁ (A₁ i j) = -(ofTateDiskField (p := p) hr (G j i)) := by
      change φ₁ (-TateDisk.restrict hr₁_le (G j i)) = _
      rw [algHom_map_neg, ofTateDiskField_restrict hr₁ hr hr₁_le (G j i)]
    rw [h1, neg_mul]
  change φ₁ (h * TateDisk.D (y i) - TateDisk.D h * y i + h * ∑ j : Fin N, A₁ i j * y j) = φ₁ 0
  rw [algHom_map_zero, algHom_map_add, algHom_map_sub, algHom_map_mul, algHom_map_mul,
    algHom_map_mul, algHom_map_sum]
  simp_rw [hA₁_entry, Finset.sum_neg_distrib]
  rw [← overconvergentFieldDeriv_ofTateDiskField, ← overconvergentFieldDeriv_ofTateDiskField]
  have hDy : overconvergentFieldDeriv p (φ₁ (y i)) =
      overconvergentFieldDeriv p (φ₁ h) * w i + φ₁ h * overconvergentFieldDeriv p (w i) := by
    rw [← hwy i, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (w i)]
  have hwi : overconvergentFieldDeriv p (w i) =
      ∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * w j := sub_eq_zero.mp (hw i)
  have hsum_y :
      (∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * φ₁ (y j)) =
        φ₁ h * ∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * w j := by
    calc (∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * φ₁ (y j))
        = ∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * (φ₁ h * w j) :=
          Finset.sum_congr rfl fun j _ => by rw [← hwy j]
      _ = φ₁ h * ∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * w j :=
          mul_sum_comm_ring Finset.univ (φ₁ h) (fun j => ofTateDiskField (p := p) hr (G j i)) w
  rw [hDy, hwi, ← hwy i, hsum_y]
  exact cancel_ode_ring (φ₁ h) (overconvergentFieldDeriv p (φ₁ h)) (w i)
    (∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * w j)

/-- Regularity / no-poles lift: any dual horizontal section over `OverconvergentField p` for a
connection with nilpotent residue `G(0)^N = 0` automatically lies in `OverconvergentRing p`. -/
lemma exists_overconvergentRing_of_dual_horizontal {N : ℕ} {r : PosReal} (hr : 1 < r.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p r))
    (hGnil : (G.map TateDisk.evalZero) ^ N = 0)
    (w : Fin N → OverconvergentField p)
    (hw : ∀ i : Fin N,
      overconvergentFieldDeriv p (w i) -
        ∑ j : Fin N, ofTateDiskField (p := p) hr (G j i) * w j = 0) :
    ∃ z : Fin N → OverconvergentRing p,
      (∀ i : Fin N, algebraMap (OverconvergentRing p) (OverconvergentField p) (z i) = w i) ∧
      (∀ i : Fin N,
        overconvergentDeriv p (z i) - ∑ j : Fin N, ofTateDisk hr (G j i) * z j = 0) := by
  let ιR := algebraMap (OverconvergentRing p) (OverconvergentField p)
  have hιR_inj : Function.Injective ιR :=
    IsFractionRing.injective (OverconvergentRing p) (OverconvergentField p)
  obtain ⟨d, num, hd0, hdw⟩ := exists_common_denom_overconvergentRing w
  have hdL : ιR d ≠ 0 := (map_ne_zero_iff ιR hιR_inj).mpr hd0
  let fOpt : Option (Fin N) → OverconvergentRing p
    | none => d
    | some i => num i
  obtain ⟨r₁, hr₁, hr₁_le, gOpt, hgOpt⟩ := exists_common_tateDisk r hr fOpt
  let h : TateDisk p r₁ := gOpt none
  let y : Fin N → TateDisk p r₁ := fun i => gOpt (some i)
  have hh_eq : ofTateDisk hr₁ h = d := hgOpt none
  have hy_eq : ∀ i, ofTateDisk hr₁ (y i) = num i := fun i => hgOpt (some i)
  have hh_ne : h ≠ 0 := fun hh0 => hd0 (by rw [← hh_eq, hh0, algHom_map_zero])
  let A₁ : Matrix (Fin N) (Fin N) (TateDisk p r₁) := -(G.map (TateDisk.restrict hr₁_le))ᵀ
  have hA₁_nil : (A₁.map TateDisk.evalZero) ^ N = 0 := by
    have hmap : A₁.map TateDisk.evalZero = -(G.map TateDisk.evalZero)ᵀ := by
      ext i j
      simp only [A₁, Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply, map_neg,
        TateDisk.evalZero_apply, TateDisk.coeff_restrict]
    rw [hmap]
    exact neg_transpose_pow_eq_zero hGnil
  have hwy : ∀ i : Fin N,
      ofTateDiskField (p := p) hr₁ h * w i = ofTateDiskField (p := p) hr₁ (y i) := fun i => by
    rw [ofTateDiskField_apply, ofTateDiskField_apply, hh_eq, hy_eq i]
    exact hdw i
  have hode_y := cleared_denom_ode_tateDisk hr hr₁ hr₁_le G w hw h y hwy
  obtain ⟨z₀, hz₀_mul, hz₀_ode⟩ := TateDisk.no_poles_of_nilpotent A₁ hA₁_nil h hh_ne y hode_y
  refine ⟨fun i => ofTateDisk hr₁ (z₀ i), fun i => ?_, fun i => ?_⟩
  · have hmul : ιR d * ιR (ofTateDisk hr₁ (z₀ i)) = ιR d * w i := by
      rw [hdw i, ← hh_eq, ← hy_eq i, hz₀_mul i, algHom_map_mul, ιR.map_mul]
    exact mul_left_cancel₀ hdL hmul
  · have hi := congrArg (ofTateDisk hr₁) (hz₀_ode i)
    rw [algHom_map_zero, algHom_map_add, algHom_map_sum, ← overconvergentDeriv_ofTateDisk] at hi
    have hsum : (∑ j : Fin N, ofTateDisk hr₁ (A₁ i j * z₀ j)) =
        -(∑ j : Fin N, ofTateDisk hr (G j i) * ofTateDisk hr₁ (z₀ j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [algHom_map_mul]
      change ofTateDisk hr₁ (-TateDisk.restrict hr₁_le (G j i)) * ofTateDisk hr₁ (z₀ j) = _
      rw [algHom_map_neg, ofTateDisk_restrict hr₁ hr hr₁_le (G j i)]
      exact ring_neg_mul _ _
    rw [hsum, ← sub_eq_add_neg] at hi
    exact hi

private def dualHorizSubmodule {N : ℕ} {r : PosReal} (hr : 1 < r.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    Submodule ℂ_[p] (Fin N → OverconvergentRing p) where
  carrier := { z | ∀ i : Fin N,
    overconvergentDeriv p (z i) - ∑ j : Fin N, ofTateDisk hr (G j i) * z j = 0 }
  zero_mem' := fun i => by simp
  add_mem' := fun {x y} hx hy i => by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    linear_combination hx i + hy i
  smul_mem' := fun c {x} hx i => by
    simp only [Pi.smul_apply, Derivation.map_smul, mul_smul_comm, ← Finset.smul_sum,
      ← smul_sub, hx i, smul_zero]

private def dualHorizEvalZero {N : ℕ} {r : PosReal} (hr : 1 < r.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    dualHorizSubmodule hr G →ₗ[ℂ_[p]] (Fin N → ℂ_[p]) where
  toFun z i := constCoeffOR (z.val i)
  map_add' _ _ := funext fun _ => constCoeffOR.map_add _ _
  map_smul' c x := funext fun i => by
    change constCoeffOR (c • x.val i) = c * constCoeffOR (x.val i)
    exact constCoeffOR_smul c (x.val i)

private lemma dualHorizEvalZero_ker {N : ℕ} {r : PosReal} (hr : 1 < r.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p r)) (z : dualHorizSubmodule hr G) :
    (G.map TateDisk.evalZero)ᵀ *ᵥ (dualHorizEvalZero hr G z) = 0 := by
  ext i
  have hi := congrArg constCoeffOR (z.property i)
  rw [constCoeffOR.map_zero, constCoeffOR.map_sub, constCoeffOR_deriv, zero_sub, neg_eq_zero,
    ringHom_map_sum] at hi
  simp_rw [constCoeffOR.map_mul, constCoeffOR_ofTateDisk] at hi
  simpa [Matrix.mulVec, dotProduct, dualHorizEvalZero] using hi

private lemma dualHorizEvalZero_injective {N : ℕ} {r : PosReal} (hr : 1 < r.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p r))
    (hGnil : (G.map TateDisk.evalZero) ^ N = 0) :
    Function.Injective (dualHorizEvalZero hr G) := by
  rw [injective_iff_map_eq_zero]
  intro z hz0
  obtain ⟨r₁, hr₁, hr₁_le, z₀, hz₀⟩ := exists_common_tateDisk r hr z.val
  let G₁ : Matrix (Fin N) (Fin N) (TateDisk p r₁) := G.map (TateDisk.restrict hr₁_le)
  let A₁ : Matrix (Fin N) (Fin N) (TateDisk p r₁) := -G₁ᵀ
  have hA₁_nil : (A₁.map TateDisk.evalZero) ^ N = 0 := by
    have hmap : A₁.map TateDisk.evalZero = -(G.map TateDisk.evalZero)ᵀ := by
      ext i j
      simp only [A₁, G₁, Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply, map_neg,
        TateDisk.evalZero_apply, TateDisk.coeff_restrict]
    rw [hmap]
    exact neg_transpose_pow_eq_zero hGnil
  have hode_z₀ : ∀ i : Fin N, TateDisk.D (z₀ i) + ∑ j : Fin N, A₁ i j * z₀ j = 0 := fun i => by
    apply ofTateDisk_injective hr₁
    rw [algHom_map_zero, algHom_map_add, algHom_map_sum, ← overconvergentDeriv_ofTateDisk, hz₀ i]
    have hsum : (∑ j : Fin N, ofTateDisk hr₁ (A₁ i j * z₀ j)) =
        -(∑ j : Fin N, ofTateDisk hr (G j i) * z.val j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [algHom_map_mul, hz₀ j]
      change ofTateDisk hr₁ (-TateDisk.restrict hr₁_le (G j i)) * z.val j = _
      rw [algHom_map_neg, ofTateDisk_restrict hr₁ hr hr₁_le (G j i)]
      exact ring_neg_mul _ _
    rw [hsum, ← sub_eq_add_neg]
    exact z.property i
  have hz₀_ev : ∀ i : Fin N, TateDisk.evalZero (z₀ i) = 0 := fun i => by
    have hi := congrFun hz0 i
    rw [← constCoeffOR_ofTateDisk hr₁, hz₀ i]
    exact hi
  have hz₀_zero : z₀ = 0 := TateDisk.eq_zero_of_ode_evalZero_eq_zero A₁ hA₁_nil z₀ hode_z₀ hz₀_ev
  apply Subtype.ext; funext i
  change z.val i = 0
  rw [← hz₀ i, hz₀_zero, Pi.zero_apply, algHom_map_zero]

private def dualHorizFrob {N q : ℕ} (hq : 2 ≤ q) {r_q : PosReal} (hr_q : 1 < r_q.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)))
    (M : Matrix (Fin N) (Fin N) (TateDisk p r_q))
    (hode : ∀ i j : Fin N,
      TateDisk.D (M i j) +
        (q : ℂ_[p]) • ∑ l : Fin N, TateDisk.frob q (by omega) (G i l) * M l j =
      ∑ l : Fin N, M i l * TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G l j)) :
    dualHorizSubmodule (PosReal.one_lt_pow hr_q (by omega)) G →ₗ[ℂ_[p]]
      dualHorizSubmodule (PosReal.one_lt_pow hr_q (by omega)) G :=
  let hqpos : 0 < q := by omega
  let hrq_pow : 1 < (PosReal.pow r_q q).val := PosReal.one_lt_pow hr_q hqpos
  { toFun := fun z =>
      ⟨fun i => ∑ j : Fin N, ofTateDisk hr_q (M j i) * frobOverconvergentRing q hqpos (z.val j),
        fun i => by
          have hode_R : ∀ k l : Fin N,
              overconvergentDeriv p (ofTateDisk hr_q (M k l)) +
                (q : ℂ_[p]) • ∑ t : Fin N,
                  frobOverconvergentRing q hqpos (ofTateDisk hrq_pow (G k t)) *
                    ofTateDisk hr_q (M t l) =
              ∑ t : Fin N, ofTateDisk hr_q (M k t) * ofTateDisk hrq_pow (G t l) := fun k l => by
            have h := congrArg (ofTateDisk hr_q) (hode k l)
            simp only [map_add, map_smul, map_sum, map_mul, ← overconvergentDeriv_ofTateDisk,
              ← frobOverconvergentRing_ofTateDisk hr_q q hqpos,
              ofTateDisk_restrict hr_q hrq_pow (PosReal.le_pow hr_q.le (by omega))] at h
            exact h
          rw [map_sum]
          have hterm : ∀ j : Fin N,
              overconvergentDeriv p
                  (ofTateDisk hr_q (M j i) * frobOverconvergentRing q hqpos (z.val j)) =
                overconvergentDeriv p (ofTateDisk hr_q (M j i)) *
                  frobOverconvergentRing q hqpos (z.val j) +
                ofTateDisk hr_q (M j i) * ((q : ℂ_[p]) •
                  ∑ k : Fin N, frobOverconvergentRing q hqpos (ofTateDisk hrq_pow (G k j)) *
                    frobOverconvergentRing q hqpos (z.val k)) := fun j => by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              overconvergentDeriv_frobOverconvergentRing, sub_eq_zero.mp (z.property j), map_sum]
            simp_rw [map_mul]
            ring
          simp_rw [hterm, Finset.sum_add_distrib]
          have hswap :
              (∑ j : Fin N, ofTateDisk hr_q (M j i) * ((q : ℂ_[p]) •
                  ∑ k : Fin N, frobOverconvergentRing q hqpos (ofTateDisk hrq_pow (G k j)) *
                    frobOverconvergentRing q hqpos (z.val k))) =
                ∑ k : Fin N,
                  ((q : ℂ_[p]) • ∑ j : Fin N,
                    frobOverconvergentRing q hqpos (ofTateDisk hrq_pow (G k j)) *
                      ofTateDisk hr_q (M j i)) *
                    frobOverconvergentRing q hqpos (z.val k) := by
            simp_rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_mul_assoc]
            congr 1; ring
          rw [hswap, ← Finset.sum_add_distrib]
          have hcomb :
              (∑ k : Fin N,
                  (overconvergentDeriv p (ofTateDisk hr_q (M k i)) *
                      frobOverconvergentRing q hqpos (z.val k) +
                    ((q : ℂ_[p]) • ∑ j : Fin N,
                      frobOverconvergentRing q hqpos (ofTateDisk hrq_pow (G k j)) *
                        ofTateDisk hr_q (M j i)) *
                      frobOverconvergentRing q hqpos (z.val k))) =
                ∑ l : Fin N, ofTateDisk hrq_pow (G l i) *
                  ∑ k : Fin N, ofTateDisk hr_q (M k l) *
                    frobOverconvergentRing q hqpos (z.val k) := by
            simp_rw [← add_mul, hode_R, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hcomb, sub_self]⟩
    map_add' := fun x y => Subtype.ext (funext fun i => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])
    map_smul' := fun c x => Subtype.ext (funext fun i => by
      simp only [SetLike.val_smul, Pi.smul_apply, map_smul, mul_smul_comm, ← Finset.smul_sum,
        RingHom.id_apply]) }

private lemma dualHorizEvalZero_frob {N q : ℕ} (hq : 2 ≤ q) {r_q : PosReal} (hr_q : 1 < r_q.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)))
    (M : Matrix (Fin N) (Fin N) (TateDisk p r_q))
    (hode : ∀ i j : Fin N,
      TateDisk.D (M i j) +
        (q : ℂ_[p]) • ∑ l : Fin N, TateDisk.frob q (by omega) (G i l) * M l j =
      ∑ l : Fin N, M i l * TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G l j))
    (z : dualHorizSubmodule (PosReal.one_lt_pow hr_q (by omega)) G) :
    dualHorizEvalZero (PosReal.one_lt_pow hr_q (by omega)) G (dualHorizFrob hq hr_q G M hode z) =
      (M.map TateDisk.evalZero)ᵀ *ᵥ
        dualHorizEvalZero (PosReal.one_lt_pow hr_q (by omega)) G z := by
  ext i
  change constCoeffOR
    (∑ j : Fin N, ofTateDisk hr_q (M j i) * frobOverconvergentRing q (by omega) (z.val j)) = _
  rw [ringHom_map_sum]
  simp_rw [constCoeffOR.map_mul, constCoeffOR_ofTateDisk, constCoeffOR_frob]
  rfl

private lemma exists_dual_horiz_field_of_semisimple {N q : ℕ} (hq : 2 ≤ q)
    {r_q : PosReal} (hr_q : 1 < r_q.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)))
    (hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr_q (by omega)))))))
    (v : Fin N → TateDisk p r_q) (hv_ne : v ≠ 0)
    (hv_ode : ∀ i : Fin N,
      TateDisk.D (v i) +
        ∑ j : Fin N, TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G i j) * v j = 0) :
    ∃ w : Fin N → OverconvergentField p,
      (∀ i : Fin N,
        overconvergentFieldDeriv p (w i) -
          ∑ j : Fin N,
            ofTateDiskField (p := p) (PosReal.one_lt_pow hr_q (by omega)) (G j i) * w j = 0) ∧
      (∑ i : Fin N, w i * ofTateDiskField (p := p) hr_q (v i) ≠ 0) ∧
      overconvergentFieldDeriv p (∑ i : Fin N, w i * ofTateDiskField (p := p) hr_q (v i)) = 0 := by
  have hrq_pow : 1 < (PosReal.pow r_q q).val := PosReal.one_lt_pow hr_q (by omega)
  let G_L : Matrix (Fin N) (Fin N) (OverconvergentField p) :=
    G.map (ofTateDiskField (p := p) hrq_pow)
  let dM := DiffMod.ofMatrix (overconvergentFieldDeriv p) (-G_L)
  let v_L : Fin N → OverconvergentField p := fun i => ofTateDiskField (p := p) hr_q (v i)
  have hv_L_ne : v_L ≠ 0 := fun h0 => hv_ne (funext fun i =>
    ofTateDiskField_injective hr_q (by
      rw [Pi.zero_apply, algHom_map_zero]
      exact congrFun h0 i))
  have hv_L_hor : v_L ∈ dM.horizontal := by
    rw [DiffMod.mem_horizontal]
    ext i
    rw [DiffMod.ofMatrix_nabla]
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, Pi.zero_apply]
    have hi := congrArg (ofTateDiskField (p := p) hr_q) (hv_ode i)
    rw [algHom_map_zero, algHom_map_add, algHom_map_sum,
      ← overconvergentFieldDeriv_ofTateDiskField] at hi
    simp_rw [algHom_map_mul,
      ofTateDiskField_restrict hr_q hrq_pow (PosReal.le_pow hr_q.le (by omega))] at hi
    exact hi
  obtain ⟨ψ, hψ_hor, hψv_ne⟩ :=
    horizontal_pairing_nondegenerate_of_isDiffSemisimple hss hv_L_hor hv_L_ne
  let w : Fin N → OverconvergentField p := fun i => ψ (Pi.single i 1)
  have hψv : ψ v_L = ∑ i : Fin N, w i * v_L i := dual_eval_eq_sum ψ v_L
  refine ⟨w, fun i => ?_, hψv ▸ hψv_ne, ?_⟩
  · have h0 : dM.dual.nabla ψ (Pi.single i (1 : OverconvergentField p)) = 0 := by
      rw [(DiffMod.mem_horizontal dM.dual).mp hψ_hor]; rfl
    rw [DiffMod.dual_nabla_apply, dual_eval_eq_sum ψ (dM.nabla (Pi.single i 1))] at h0
    have hsum : (∑ j : Fin N, w j * dM.nabla (Pi.single i (1 : OverconvergentField p)) j) =
        ∑ j : Fin N, G_L j i * w j :=
      Finset.sum_congr rfl fun j _ => by rw [ofMatrix_neg_nabla_single, mul_comm]
    rw [hsum] at h0
    exact h0
  · rw [← hψv]
    have h0 : dM.dual.nabla ψ v_L = 0 := by
      rw [(DiffMod.mem_horizontal dM.dual).mp hψ_hor]; rfl
    rw [DiffMod.dual_nabla_apply, (DiffMod.mem_horizontal dM).mp hv_L_hor,
      LinearMap.map_zero, sub_zero] at h0
    exact h0

private lemma exists_dual_pairing_nonzero {N q : ℕ} (hq : 2 ≤
    q) {r_q : PosReal} (hr_q : 1 < r_q.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)))
    (hGnil : (G.map TateDisk.evalZero) ^ N = 0)
    (hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr_q (by omega)))))))
    (v : Fin N → TateDisk p r_q) (hv_ne : v ≠ 0)
    (hv_ode : ∀ i : Fin N,
      TateDisk.D (v i) +
        ∑ j : Fin N, TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G i j) * v j = 0) :
    ∃ z : dualHorizSubmodule (PosReal.one_lt_pow hr_q (by omega)) G,
      ∑ i : Fin N, dualHorizEvalZero (PosReal.one_lt_pow hr_q (by omega)) G z i *
        TateDisk.evalZero (v i) ≠ 0 := by
  have hrq_pow : 1 < (PosReal.pow r_q q).val := PosReal.one_lt_pow hr_q (by omega)
  obtain ⟨w, hw_ode, hpair_ne, hDpair⟩ :=
    exists_dual_horiz_field_of_semisimple hq hr_q G hss v hv_ne hv_ode
  obtain ⟨z₀, hz₀_lift, hz₀_ode⟩ :=
    exists_overconvergentRing_of_dual_horizontal hrq_pow G hGnil w hw_ode
  let z : dualHorizSubmodule hrq_pow G := ⟨z₀, hz₀_ode⟩
  obtain ⟨c, hc⟩ := isConstField_overconvergentField p _ hDpair
  have hc_ne : c ≠ 0 := fun hc0 =>
    hpair_ne (by rw [← hc, hc0, (algebraMap ℂ_[p] (OverconvergentField p)).map_zero])
  let s : OverconvergentRing p := ∑ i : Fin N, z.val i * ofTateDisk hr_q (v i)
  have hs_eq : s = algebraMap ℂ_[p] (OverconvergentRing p) c := by
    let ιR := algebraMap (OverconvergentRing p) (OverconvergentField p)
    apply IsFractionRing.injective (OverconvergentRing p) (OverconvergentField p)
    change ιR s = ιR (algebraMap ℂ_[p] (OverconvergentRing p) c)
    rw [ringHom_map_sum ιR]
    have hL : (∑ i : Fin N, ιR (z.val i * ofTateDisk hr_q (v i))) =
        ∑ i : Fin N, w i * ofTateDiskField (p := p) hr_q (v i) :=
      Finset.sum_congr rfl fun i _ => by rw [ιR.map_mul, hz₀_lift i]; rfl
    rw [hL, ← hc, ← IsScalarTower.algebraMap_apply ℂ_[p] (OverconvergentRing p)
      (OverconvergentField p) c]
  have hαz : ∑ i : Fin N, dualHorizEvalZero hrq_pow G z i * TateDisk.evalZero (v i) = c := by
    have h0 := congrArg constCoeffOR hs_eq
    rw [constCoeffOR_algebraMap, ringHom_map_sum] at h0
    simp_rw [constCoeffOR.map_mul, constCoeffOR_ofTateDisk] at h0
    exact h0
  exact ⟨z, hαz.symm ▸ hc_ne⟩

private lemma exists_eigenvector_of_dual_functional {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (hfin : Module.Finite K V) (Φ : V →ₗ[K] V) (α : V →ₗ[K] K) {μ : K}
    (hα_Φ : ∀ v, α (Φ v) = μ * α v) (hα_ne : ∃ v, α v ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ Φ v = μ • v := by
  obtain ⟨v₀, hv₀⟩ := hα_ne
  let T : V →ₗ[K] V := Φ - μ • LinearMap.id
  have hnsurj : ¬ Function.Surjective T := fun hsurj => by
    obtain ⟨x, hx⟩ := hsurj v₀
    have h0 : α (T x) = 0 := by
      change α (Φ x - μ • x) = 0
      rw [map_sub, map_smul, smul_eq_mul, hα_Φ x, sub_self]
    rw [hx] at h0
    exact hv₀ h0
  have hninj : ¬ Function.Injective T := fun hinj =>
    hnsurj ((@LinearMap.injective_iff_surjective K V _ _ _ hfin T).mp hinj)
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => hninj (LinearMap.ker_eq_bot.mp hbot)
  exact ⟨v, hv_ne, sub_eq_zero.mp hv_ker⟩

/-- Dual Frobenius eigenvector theorem: under differential semisimplicity and nilpotency of `G(0)`,
a horizontal section `v` whose `T = 0` specialization is an `M(0)`-eigenvector with eigenvalue `μ`
forces a nonzero dual kernel vector `φ` (`G(0)ᵀ *ᵥ φ = 0`) which is an `M(0)ᵀ`-eigenvector with
the same eigenvalue `μ`. -/
theorem exists_dual_evalZero_eigenvector_of_isDiffSemisimple {N q : ℕ} (hq : 2 ≤ q)
    {r_q : PosReal} (hr_q : 1 < r_q.val)
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)))
    (M : Matrix (Fin N) (Fin N) (TateDisk p r_q))
    (hGnil : (G.map TateDisk.evalZero) ^ N = 0)
    (hode : ∀ i j : Fin N,
      TateDisk.D (M i j) +
        (q : ℂ_[p]) • ∑ l : Fin N, TateDisk.frob q (by omega) (G i l) * M l j =
      ∑ l : Fin N, M i l * TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G l j))
    (hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr_q (by omega)))))))
    (v : Fin N → TateDisk p r_q) (hv_ne : v ≠ 0)
    (hv_ode : ∀ i : Fin N,
      TateDisk.D (v i) +
        ∑ j : Fin N, TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G i j) * v j = 0)
    {μ : ℂ_[p]}
    (hv_eig : (M.map TateDisk.evalZero) *ᵥ (fun i => TateDisk.evalZero (v i)) =
      μ • (fun i => TateDisk.evalZero (v i))) :
    ∃ φ : Fin N → ℂ_[p],
      φ ≠ 0 ∧
      (G.map TateDisk.evalZero)ᵀ *ᵥ φ = 0 ∧
      (M.map TateDisk.evalZero)ᵀ *ᵥ φ = μ • φ := by
  have hrq_pow : 1 < (PosReal.pow r_q q).val := PosReal.one_lt_pow hr_q (by omega)
  let ev0 := dualHorizEvalZero hrq_pow G
  have hev0_inj : Function.Injective ev0 := dualHorizEvalZero_injective hrq_pow G hGnil
  have hfin : Module.Finite ℂ_[p] (dualHorizSubmodule hrq_pow G) :=
    Module.Finite.of_injective ev0 hev0_inj
  let Φ_star : dualHorizSubmodule hrq_pow G →ₗ[ℂ_[p]] dualHorizSubmodule hrq_pow G :=
    dualHorizFrob hq hr_q G M hode
  let α : dualHorizSubmodule hrq_pow G →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun z => ∑ i : Fin N, ev0 z i * TateDisk.evalZero (v i)
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_assoc] }
  have hα_Φ : ∀ z, α (Φ_star z) = μ * α z := fun z => by
    change (∑ i : Fin N, ev0 (Φ_star z) i * TateDisk.evalZero (v i)) =
      μ * ∑ j : Fin N, ev0 z j * TateDisk.evalZero (v j)
    rw [dualHorizEvalZero_frob hq hr_q G M hode z]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc (∑ j : Fin N, ∑ i : Fin N, TateDisk.evalZero (M j i) * ev0 z j * TateDisk.evalZero (v i))
        = ∑ j : Fin N, ev0 z j * ∑ i : Fin N,
            TateDisk.evalZero (M j i) * TateDisk.evalZero (v i) :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin N, ev0 z j * (μ * TateDisk.evalZero (v j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := congrFun hv_eig j
          simpa [Matrix.mulVec, dotProduct] using congrArg (ev0 z j * ·) hj
      _ = μ * ∑ j : Fin N, ev0 z j * TateDisk.evalZero (v j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hα_ne : ∃ z, α z ≠ 0 := exists_dual_pairing_nonzero hq hr_q G hGnil hss v hv_ne hv_ode
  obtain ⟨z₁, hz₁_ne, hΦz₁⟩ :=
    exists_eigenvector_of_dual_functional (K := ℂ_[p]) (V := dualHorizSubmodule hrq_pow G)
      hfin Φ_star α hα_Φ hα_ne
  refine ⟨ev0 z₁, fun h0 => hz₁_ne (hev0_inj (h0.trans (map_zero ev0).symm)),
    dualHorizEvalZero_ker hrq_pow G z₁, ?_⟩
  rw [← dualHorizEvalZero_frob hq hr_q G M hode z₁, hΦz₁, map_smul]

end RegularityAndDualEigen

/-! ### Part 4: Crown Purity Rigidity Theorem -/

section CrownPurity

/-- **Crown Purity Rigidity Theorem**: for a `2k`-fold tensor product of `n × n` Dwork Frobenius
connections with Jordan shift residue `G_0` at `T = 0`, lower-triangular Frobenius `M_r(0)` with
diagonal `(1, q, …, q^{n-1})`, and semisimple factor differential modules, any nonzero horizontal
section `v` on `TateDisk p r_q` whose `T = 0` specialization is an eigenvector of `M_tot(0)` with
eigenvalue `μ` must satisfy `μ = q^{k(n-1)}`. -/
theorem eigenvalue_eq_of_dwork_tensor_frob
    {p n k N : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hk : 1 ≤ k)
    (q : ℕ) (hq : 2 ≤ q) (r_q : PosReal) (hr_q : 1 < r_q.val)
    (eIdx : (Fin (2 * k) → Fin n) ≃ Fin N)
    (G_fac : Fin (2 * k) → Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_q q)))
    (M_fac : Fin (2 * k) → Matrix (Fin n) (Fin n) (TateDisk p r_q))
    (hG0 : ∀ r i j, TateDisk.evalZero (G_fac r i j) = jordanShiftMatrix ℂ_[p] n i j)
    (hM0_lower : ∀ r (i j : Fin n), i.val < j.val → TateDisk.evalZero (M_fac r i j) = 0)
    (hM0_diag : ∀ r (j : Fin n), TateDisk.evalZero (M_fac r j j) = (q : ℂ_[p]) ^ j.val)
    (hode_fac : ∀ r i j,
      TateDisk.D (M_fac r i j) +
        (q : ℂ_[p]) • ∑ l, TateDisk.frob q (by omega) (G_fac r i l) * M_fac r l j =
      ∑ l, M_fac r i l * TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G_fac r l j))
    (hss_fac : ∀ r : Fin (2 * k),
      IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
        (-((G_fac r).map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr_q (by omega)))))))
    (v : Fin N → TateDisk p r_q) (hv_ne : v ≠ 0)
    (hv_ode : ∀ i : Fin N,
      TateDisk.D (v i) +
        ∑ j : Fin N,
          TateDisk.restrict (PosReal.le_pow hr_q.le (by omega))
            (((tensorMatrixSum G_fac).reindex eIdx eIdx) i j) * v j = 0)
    {μ : ℂ_[p]}
    (hv_eig : (((tensorMatrixProd M_fac).reindex eIdx eIdx).map TateDisk.evalZero) *ᵥ
        (fun i => TateDisk.evalZero (v i)) =
      μ • (fun i => TateDisk.evalZero (v i))) :
    μ = (q : ℂ_[p]) ^ (k * (n - 1)) := by
  have _ := hk
  have hqpos : 0 < q := by omega
  have hrq_pow : 1 < (PosReal.pow r_q q).val := PosReal.one_lt_pow hr_q hqpos
  have hq_ne : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G_tot : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)) :=
    (tensorMatrixSum G_fac).reindex eIdx eIdx
  let M_tot : Matrix (Fin N) (Fin N) (TateDisk p r_q) :=
    (tensorMatrixProd M_fac).reindex eIdx eIdx
  let A : Fin (2 * k) → Matrix (Fin n) (Fin n) ℂ_[p] :=
    fun r => (M_fac r).map TateDisk.evalZero
  have hG_tot_eval : G_tot.map TateDisk.evalZero =
      (tensorJordanOp ℂ_[p] n (2 * k)).reindex eIdx eIdx := by
    ext i j
    simp only [G_tot, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    change TateDisk.evalZero (tensorMatrixSum G_fac (eIdx.symm i) (eIdx.symm j)) =
      tensorMatrixSum (fun _ : Fin (2 * k) => jordanShiftMatrix ℂ_[p] n) (eIdx.symm i) (eIdx.symm j)
    have hmap := congrArg (fun X => X (eIdx.symm i) (eIdx.symm j))
      (tensorMatrixSum_map (TateDisk.evalZero (p := p) (r := PosReal.pow r_q q)).toRingHom G_fac)
    simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      show (fun r => (G_fac r).map TateDisk.evalZero) =
        fun _ : Fin (2 * k) => jordanShiftMatrix ℂ_[p] n from
        funext fun r => Matrix.ext fun a b => hG0 r a b] using hmap
  have hGtot_nil : (G_tot.map TateDisk.evalZero) ^ N = 0 := by
    rw [hG_tot_eval]
    exact tensorJordanOp_reindex_pow_eq_zero (by omega : 1 ≤ n) eIdx
  have hM_tot_eval : M_tot.map TateDisk.evalZero = (tensorMatrixProd A).reindex eIdx eIdx := by
    ext i j
    simp only [M_tot, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hmap := congrArg (fun X => X (eIdx.symm i) (eIdx.symm j))
      (tensorMatrixProd_map (TateDisk.evalZero (p := p) (r := r_q)).toRingHom M_fac)
    simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, A] using hmap
  let v₀ : Fin N → ℂ_[p] := fun i => TateDisk.evalZero (v i)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    let G_res : Matrix (Fin N) (Fin N) (TateDisk p r_q) :=
      G_tot.map (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)))
    have hGres_nil : (G_res.map TateDisk.evalZero) ^ N = 0 := by
      have heq : G_res.map TateDisk.evalZero = G_tot.map TateDisk.evalZero := by
        ext i j; simp [G_res, TateDisk.evalZero_apply]
      rw [heq]; exact hGtot_nil
    exact hv_ne (TateDisk.eq_zero_of_ode_evalZero_eq_zero G_res hGres_nil v hv_ode
      fun i => congrFun h0 i)
  have hv₀_ker : (G_tot.map TateDisk.evalZero) *ᵥ v₀ = 0 := by
    ext i
    have hi := congrArg TateDisk.evalZero (hv_ode i)
    have hD0 : TateDisk.evalZero (TateDisk.D (v i)) = 0 := by simp [TateDisk.evalZero_apply]
    have hres0 : ∀ f : TateDisk p (PosReal.pow r_q q),
        TateDisk.evalZero (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) f) =
          TateDisk.evalZero f := fun _ => rfl
    simp only [map_add, map_sum, map_mul, map_zero, hD0, zero_add, hres0] at hi
    simpa [Matrix.mulVec, dotProduct, G_tot, v₀] using hi
  let v_tup : (Fin (2 * k) → Fin n) → ℂ_[p] := fun α => v₀ (eIdx α)
  have hv_tup_ne : v_tup ≠ 0 := fun h0 => hv₀_ne (funext fun i => by
    have hi := congrFun h0 (eIdx.symm i)
    simpa [v_tup] using hi)
  have hv_tup_ker : tensorJordanOp ℂ_[p] n (2 * k) *ᵥ v_tup = 0 := by
    ext α
    have h0 := congrFun hv₀_ker (eIdx α)
    rw [hG_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.zero_apply] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [v_tup] using h0
  have hv_tup_eig : tensorMatrixProd A *ᵥ v_tup = μ • v_tup := by
    ext α
    have h0 := congrFun hv_eig (eIdx α)
    rw [show ((tensorMatrixProd M_fac).reindex eIdx eIdx).map TateDisk.evalZero =
      (tensorMatrixProd A).reindex eIdx eIdx from hM_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.smul_apply, smul_eq_mul] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [v_tup, v₀] using h0
  have h1 : ∃ s : ℕ, μ = (q : ℂ_[p]) ^ (k * (n - 1) + s) :=
    eigenvalue_tensorJordan_ker A hM0_lower hM0_diag hv_tup_ne hv_tup_ker hv_tup_eig
  have hμ_ne : μ ≠ 0 := by
    obtain ⟨s, rfl⟩ := h1
    exact pow_ne_zero _ hq_ne
  have hode_tot := tensorMatrixProd_reindex_ode q hq r_q hr_q eIdx G_fac M_fac hode_fac
  have hss_tot : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G_tot.map (ofTateDiskField (p := p) hrq_pow)))) := by
    have hG_map : G_tot.map (ofTateDiskField (p := p) hrq_pow) =
        (tensorMatrixSum (fun r => (G_fac r).map (ofTateDiskField (p := p) hrq_pow))).reindex
          eIdx eIdx := by
      ext i j
      simp only [G_tot, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hmap := congrArg (fun X => X (eIdx.symm i) (eIdx.symm j))
        (tensorMatrixSum_map (ofTateDiskField (p := p) hrq_pow).toRingHom G_fac)
      simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmap
    rw [hG_map]
    exact isDiffSemisimple_ofMatrix_tensorMatrixSum (isConstField_overconvergentField p) eIdx
      (fun r => (G_fac r).map (ofTateDiskField (p := p) hrq_pow)) hss_fac
  obtain ⟨φ, hφ_ne, hφ_ker, hφ_eig⟩ :=
    exists_dual_evalZero_eigenvector_of_isDiffSemisimple hq hr_q G_tot M_tot hGtot_nil hode_tot
      hss_tot v hv_ne hv_ode hv_eig
  let φ_tup : (Fin (2 * k) → Fin n) → ℂ_[p] := fun α => φ (eIdx α)
  have hφ_tup_ne : φ_tup ≠ 0 := fun h0 => hφ_ne (funext fun i => by
    have hi := congrFun h0 (eIdx.symm i)
    simpa [φ_tup] using hi)
  have hφ_tup_ker : (tensorJordanOp ℂ_[p] n (2 * k))ᵀ *ᵥ φ_tup = 0 := by
    ext α
    have h0 := congrFun hφ_ker (eIdx α)
    rw [hG_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.zero_apply] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [φ_tup] using h0
  have hφ_tup_eigA : (tensorMatrixProd A)ᵀ *ᵥ φ_tup = μ • φ_tup := by
    ext α
    have h0 := congrFun hφ_eig (eIdx α)
    rw [hM_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [φ_tup] using h0
  let B : Fin (2 * k) → Matrix (Fin n) (Fin n) ℂ_[p] := fun r => (A r)⁻¹
  have hA_unit : ∀ r : Fin (2 * k), IsUnit (A r).det := fun r => by
    rw [isUnit_iff_ne_zero,
      Matrix.det_of_isLowerTriangular (A r) (fun i j hij => hM0_lower r i j hij)]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by
      rw [show A r j j = (q : ℂ_[p]) ^ j.val from hM0_diag r j]
      exact pow_ne_zero _ hq_ne
  have hBA : ∀ r : Fin (2 * k), B r * A r = 1 := fun r => Matrix.nonsing_inv_mul (A r) (hA_unit r)
  have hAB : ∀ r : Fin (2 * k), A r * B r = 1 := fun r => Matrix.mul_nonsing_inv (A r) (hA_unit r)
  have hB_props : ∀ r : Fin (2 * k),
      (∀ i j : Fin n, i.val < j.val → B r i j = 0) ∧
      (∀ j : Fin n, B r j j = ((q : ℂ_[p]) ^ j.val)⁻¹) := fun r =>
    inv_lowerTriangular_diag (A r) (B r) (fun j => (q : ℂ_[p]) ^ j.val)
      (fun j => pow_ne_zero _ hq_ne) (hM0_lower r) (hM0_diag r) (hBA r)
  have hBT_AT : (tensorMatrixProd B)ᵀ * (tensorMatrixProd A)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, tensorMatrixProd_mul]
    simp_rw [hAB]
    rw [tensorMatrixProd_one, Matrix.transpose_one]
  have hφ_tup_eigB : (tensorMatrixProd B)ᵀ *ᵥ φ_tup = μ⁻¹ • φ_tup := by
    have hmul : μ • ((tensorMatrixProd B)ᵀ *ᵥ φ_tup) = φ_tup := by
      rw [← Matrix.mulVec_smul, ← hφ_tup_eigA, Matrix.mulVec_mulVec, hBT_AT, Matrix.one_mulVec]
    calc (tensorMatrixProd B)ᵀ *ᵥ φ_tup
        = (μ⁻¹ * μ) • ((tensorMatrixProd B)ᵀ *ᵥ φ_tup) := by
          rw [inv_mul_cancel₀ hμ_ne, one_smul]
      _ = μ⁻¹ • (μ • ((tensorMatrixProd B)ᵀ *ᵥ φ_tup)) := mul_smul _ _ _
      _ = μ⁻¹ • φ_tup := by rw [hmul]
  have h2 : ∃ s' : ℕ, μ⁻¹ * (q : ℂ_[p]) ^ (k * (n - 1)) = (q : ℂ_[p]) ^ s' :=
    eigenvalue_tensorJordan_dual_ker hq_ne B (fun r => (hB_props r).1) (fun r => (hB_props r).2)
      hφ_tup_ne hφ_tup_ker hφ_tup_eigB
  have hq_nroot : ∀ m : ℕ, 0 < m → (q : ℂ_[p]) ^ m ≠ 1 := fun m hm heq => by
    have hnat : ((q ^ m : ℕ) : ℂ_[p]) = ((1 : ℕ) : ℂ_[p]) := by simpa using heq
    have hq1 : q ^ m = 1 := Nat.cast_injective hnat
    have hgt : 1 < q ^ m := one_lt_pow₀ (by omega : 1 < q) (by omega)
    omega
  exact eigenvalue_eq_of_pairing_purity hq_ne hq_nroot h1 h2

end CrownPurity

end Dwork

end
