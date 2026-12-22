module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.RieszMultiplicity
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Dwork's Nuclear Frobenius Operator on Vector-Valued Tate Disks

Construction (under standard Lean axioms) and spectral/trace theory for Dwork's nuclear Frobenius
operator
`Ψ_M = restrict ∘ U_q ∘ M` on the vector-valued 1D Tate disk Banach space `DiskVec p N r`:

- **Vector-valued Tate disk Banach space**: `DiskVec`, `diskVecEquiv`, norm bounds, and the
  nuclear Frobenius operator `diskFrobCLM` (`isNuclear_diskFrobCLM`).
- **Iterated Frobenius matrices & trace formula**: `frobMatIter`, `iterRadius`, `frobMatDisk`,
  `exists_isPrimitiveRoot_padicComplex`, and the finite Fourier inversion trace formula
  `sum_trace_frobMatIter_eq` and `sum_trace_frobMatIter_eq_sub`.
- **Fredholm quotient identity**: `mul_fredholmDet_smul_eq_fredholmDet` and
  `momentSeries_mul_fredholmDet_eq`.
- **Differential intertwining & horizontal Frobenius eigenvectors**: `diffOpDisk`,
  `diskFrobCLM_intertwine`, `evalZero_mulVec_of_frob_eigen`, and the main theorem
  `exists_tateDisk_horizontal_frob_eigenvector`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators Matrix

/-! ### Part 1: Vector-Valued Tate Disk Space and Nuclear Frobenius Operator -/

/-- Vector-valued 1D Tate disk Banach space `WeightedC0 p (Fin N × ℕ) (fun ik => r^{ik.2})`. -/
abbrev DiskVec (p N : ℕ) [Fact p.Prime] (r : PosReal) : Type :=
  WeightedC0 p (Fin N × ℕ) (fun ik => PosReal.pow r ik.2)

section DiskVecAndFrob

variable {p N : ℕ} [Fact p.Prime] {r : PosReal}

lemma posReal_le_pow {r : PosReal} (hr : 1 < r.val) {q : ℕ} (hq : 1 ≤ q) :
    r.val ≤ (PosReal.pow r q).val := by
  simpa only [PosReal.pow_val, pow_one] using pow_le_pow_right₀ hr.le hq

lemma diskVec_coord_tendsto_zero (v : DiskVec p N r) (i : Fin N) :
    Tendsto (fun k : ℕ => ‖v (i, k)‖ * r.val ^ k) atTop (nhds 0) := by
  have hinj : Function.Injective (fun k : ℕ => (i, k)) := fun _ _ h => (Prod.mk.inj h).2
  have hcomp : Tendsto (fun k : ℕ => (i, k)) cofinite cofinite := hinj.tendsto_cofinite
  simpa only [Nat.cofinite_eq_atTop, PosReal.pow_val, WeightedC0.toFun_eq_coe,
    Function.comp_def] using v.tendsto_zero.comp hcomp

lemma diskVec_of_tateDisk_tendsto_zero (f : Fin N → TateDisk p r) :
    Tendsto (fun ik : Fin N × ℕ => ‖(f ik.1).coeff ik.2‖ * (PosReal.pow r ik.2).val)
      cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : Set (Fin N × ℕ) :=
    ⋃ i : Fin N, ({i} : Set (Fin N)) ×ˢ { k : ℕ | ε ≤ ‖(f i).coeff k‖ * r.val ^ k }
  have hS_fin : S.Finite := Set.finite_iUnion fun i =>
    (Set.finite_singleton i).prod
      (WeightedC0.finite_ge_of_tendsto_zero (f i).toWeighted hε)
  filter_upwards [hS_fin.compl_mem_cofinite] with ik hik
  rw [Real.dist_eq, sub_zero, PosReal.pow_val,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))]
  exact lt_of_not_ge fun hge => hik (Set.mem_iUnion.mpr ⟨ik.1, rfl, hge⟩)

/-- Canonical `ℂ_[p]`-linear equivalence between `DiskVec p N r` and `Fin N → TateDisk p r`. -/
def diskVecEquiv : DiskVec p N r ≃ₗ[ℂ_[p]] (Fin N → TateDisk p r) where
  toFun v i := TateDisk.ofFun (fun k => v (i, k)) (diskVec_coord_tendsto_zero v i)
  invFun f := ⟨fun ik => (f ik.1).coeff ik.2, diskVec_of_tateDisk_tendsto_zero f⟩
  left_inv _ := WeightedC0.ext fun _ => rfl
  right_inv _ := funext fun _ => TateDisk.ext fun _ => rfl
  map_add' _ _ := funext fun _ => TateDisk.ext fun _ => rfl
  map_smul' _ _ := funext fun _ => TateDisk.ext fun _ => rfl

@[simp] lemma coeff_diskVecEquiv (v : DiskVec p N r) (i : Fin N) (k : ℕ) :
    (diskVecEquiv v i).coeff k = v (i, k) := rfl

@[simp] lemma diskVecEquiv_symm_apply (f : Fin N → TateDisk p r) (i : Fin N) (k : ℕ) :
    (diskVecEquiv.symm f) (i, k) = (f i).coeff k := rfl

lemma norm_diskVecEquiv_le (v : DiskVec p N r) (i : Fin N) :
    ‖diskVecEquiv v i‖ ≤ ‖v‖ :=
  (TateDisk.norm_le_iff (norm_nonneg v)).mpr fun k => WeightedC0.term_le_norm v (i, k)

lemma norm_diskVecEquiv_symm_le (f : Fin N → TateDisk p r) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ‖f i‖ ≤ C) : ‖diskVecEquiv.symm f‖ ≤ C :=
  (WeightedC0.norm_le_iff hC).mpr fun ik => (TateDisk.term_le_norm (f ik.1) ik.2).trans (hf ik.1)

lemma norm_diskVecEquiv_symm_le_sum (f : Fin N → TateDisk p r) :
    ‖diskVecEquiv.symm f‖ ≤ ∑ i : Fin N, ‖f i‖ :=
  norm_diskVecEquiv_symm_le f (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- Pre-restriction Frobenius operator `U_q ∘ M : DiskVec p N r →L DiskVec p N (r^q)`. -/
def diskFrobPreCLM (q : ℕ) (hq : 2 ≤ q) (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    DiskVec p N r →L[ℂ_[p]] DiskVec p N (PosReal.pow r q) :=
  let L : DiskVec p N r →ₗ[ℂ_[p]] DiskVec p N (PosReal.pow r q) :=
    { toFun := fun v => diskVecEquiv.symm fun i =>
        TateDisk.U q (by omega) (∑ j : Fin N, M i j * diskVecEquiv v j)
      map_add' := fun v w => by
        apply diskVecEquiv.injective
        ext i k
        simp only [LinearEquiv.apply_symm_apply, map_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply diskVecEquiv.injective
        ext i k
        simp only [LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, mul_smul_comm,
          ← Finset.smul_sum, RingHom.id_apply] }
  let C : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖
  L.mkContinuous C fun v => by
    have hC : 0 ≤ C :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine norm_diskVecEquiv_symm_le _ (mul_nonneg hC (norm_nonneg v)) fun i => ?_
    refine (TateDisk.norm_U_le q (by omega) _).trans ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hC (norm_nonneg v)) fun j _ => ?_
    rw [TateDisk.norm_mul_eq]
    have hMij : ‖M i j‖ ≤ C :=
      le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i))
    exact mul_le_mul hMij (norm_diskVecEquiv_le v j) (norm_nonneg _) hC

@[simp] lemma diskVecEquiv_diskFrobPreCLM (q : ℕ) (hq : 2 ≤ q)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (v : DiskVec p N r) (i : Fin N) :
    diskVecEquiv (diskFrobPreCLM q hq M v) i =
      TateDisk.U q (by omega) (∑ j : Fin N, M i j * diskVecEquiv v j) :=
  congrFun (diskVecEquiv.apply_symm_apply _) i

/-- Compact weight-decay restriction inclusion `DiskVec p N (r^q) →L DiskVec p N r`. -/
def diskRestrictCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val) :
    DiskVec p N (PosReal.pow r q) →L[ℂ_[p]] DiskVec p N r :=
  weightInclusionCLM zero_le_one fun ik => by
    simp only [PosReal.pow_val, one_mul]
    exact pow_le_pow_left₀ r.property.le (posReal_le_pow hr (by omega)) ik.2

@[simp] lemma diskRestrictCLM_apply (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (v : DiskVec p N (PosReal.pow r q)) (ik : Fin N × ℕ) :
    diskRestrictCLM q hq hr v ik = v ik := rfl

lemma isNuclear_diskRestrictCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val) :
    IsNuclear (diskRestrictCLM (p := p) (N := N) q hq hr) := by
  refine isNuclear_weightInclusionCLM zero_le_one _ ?_
  set ρ : ℝ := r.val / r.val ^ q
  have hρ_nn : 0 ≤ ρ := div_nonneg r.property.le (pow_nonneg r.property.le q)
  have hρ_lt : ρ < 1 := (div_lt_one (pow_pos r.property q)).mpr
    (by simpa only [pow_one] using pow_lt_pow_right₀ hr (by omega : 1 < q))
  have hpow : Tendsto (fun k : ℕ => ρ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  let B : Set (Fin N × ℕ) := (Set.univ : Set (Fin N)) ×ˢ Set.Iio K
  have hB_fin : B.Finite := Set.finite_univ.prod (Set.finite_lt_nat K)
  filter_upwards [hB_fin.compl_mem_cofinite] with ik hik
  have hge : K ≤ ik.2 := le_of_not_gt fun hlt => hik ⟨Set.mem_univ _, hlt⟩
  have hval : (PosReal.pow r ik.2).val / (PosReal.pow (PosReal.pow r q) ik.2).val = ρ ^ ik.2 := by
    simp only [PosReal.pow_val, ρ, div_pow]
  rw [hval]
  exact hK ik.2 hge

/-- Dwork's nuclear Frobenius operator `Ψ_M = restrict ∘ U_q ∘ M` on `DiskVec p N r`. -/
def diskFrobCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    DiskVec p N r →L[ℂ_[p]] DiskVec p N r :=
  (diskRestrictCLM q hq hr).comp (diskFrobPreCLM q hq M)

@[simp] lemma diskVecEquiv_diskFrobCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (v : DiskVec p N r) (i : Fin N) :
    diskVecEquiv (diskFrobCLM q hq hr M v) i =
      TateDisk.restrict (posReal_le_pow hr (by omega))
        (TateDisk.U q (by omega) (∑ j : Fin N, M i j * diskVecEquiv v j)) :=
  TateDisk.ext fun _ => rfl

/-- Dwork's Frobenius operator `diskFrobCLM q hq hr M` is nuclear on `DiskVec p N r`. -/
theorem isNuclear_diskFrobCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    IsNuclear (diskFrobCLM q hq hr M) :=
  (isNuclear_diskRestrictCLM q hq hr).comp_right (diskFrobPreCLM q hq M)

end DiskVecAndFrob

/-! ### Part 2: Iterated Frobenius Matrix and Finite Fourier Trace Formula -/

section IteratedMatrixAndTrace

variable {p N : ℕ} [Fact p.Prime]

/-- Frobenius-twisted matrix product `M(z^{q^{m-1}}) * ... * M(z)` at `z : ℂ_[p]` (`‖z‖ ≤ 1`). -/
def frobMatIter {r : PosReal} (hr : 1 < r.val) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    ℕ → (z : ℂ_[p]) → ‖z‖ ≤ 1 → Matrix (Fin N) (Fin N) ℂ_[p]
  | 0, _, _ => 1
  | m + 1, z, hz =>
      M.map (TateDisk.eval (z ^ (q ^ m)) (by
        calc ‖z ^ (q ^ m)‖ = ‖z‖ ^ (q ^ m) := norm_pow _ _
          _ ≤ 1 ^ (q ^ m) := pow_le_pow_left₀ (norm_nonneg _) hz _
          _ = 1 := one_pow _
          _ ≤ r.val := hr.le)) * frobMatIter hr q M m z hz

@[simp] lemma frobMatIter_zero {r : PosReal} (hr : 1 < r.val) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hr q M 0 z hz = 1 := rfl

@[simp] lemma frobMatIter_succ {r : PosReal} (hr : 1 < r.val) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hr q M (m + 1) z hz =
      M.map (TateDisk.eval (z ^ (q ^ m)) (by
        calc ‖z ^ (q ^ m)‖ = ‖z‖ ^ (q ^ m) := norm_pow _ _
          _ ≤ 1 ^ (q ^ m) := pow_le_pow_left₀ (norm_nonneg _) hz _
          _ = 1 := one_pow _
          _ ≤ r.val := hr.le)) * frobMatIter hr q M m z hz := rfl

lemma frobMatIter_succ_right {r : PosReal} (hr : 1 < r.val) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hr q M (m + 1) z hz =
      frobMatIter hr q M m (z ^ q)
        (by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg z) hz q).trans_eq (one_pow q)) *
        M.map (TateDisk.eval z (hz.trans hr.le)) := by
  induction m with
  | zero =>
    simp only [frobMatIter_succ, frobMatIter_zero, pow_zero, pow_one, Matrix.mul_one,
      Matrix.one_mul]
  | succ m ih =>
    rw [frobMatIter_succ, ih, ← Matrix.mul_assoc, frobMatIter_succ]
    congr 2
    ext i j
    simp only [Matrix.map_apply]
    change (∑' k : ℕ, (M i j).coeff k * (z ^ q ^ (m + 1)) ^ k) =
      ∑' k : ℕ, (M i j).coeff k * ((z ^ q) ^ q ^ m) ^ k
    rw [← pow_mul, ← pow_succ']

/-- Shrunk disk radius `r_m = r ^ (q ^ (m - 1))⁻¹` hosting the `m`-th holomorphic iterate. -/
def iterRadius (r : PosReal) (q m : ℕ) : PosReal :=
  ⟨r.val ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos r.property _⟩

@[simp] lemma iterRadius_val (r : PosReal) (q m : ℕ) :
    (iterRadius r q m).val = r.val ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹) := rfl

lemma one_lt_iterRadius {r : PosReal} (hr : 1 < r.val) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    1 < (iterRadius r q m).val :=
  Real.one_lt_rpow hr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by omega))))

lemma iterRadius_le {r : PosReal} (hr : 1 < r.val) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (iterRadius r q m).val ≤ r.val := by
  have h1 : (1 : ℝ) ≤ ((q ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (m - 1) q (by omega)
  calc (iterRadius r q m).val = r.val ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹) := rfl
    _ ≤ r.val ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.le (inv_le_one_of_one_le₀ h1)
    _ = r.val := Real.rpow_one r.val

lemma iterRadius_succ_le {r : PosReal} (hr : 1 < r.val) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (iterRadius r q (m + 1)).val ≤ (iterRadius r q m).val := by
  have hpos : (0 : ℝ) < ((q ^ (m - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hle : ((q ^ (m - 1) : ℕ) : ℝ) ≤ ((q ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
  simpa only [iterRadius_val, Nat.add_sub_cancel] using
    Real.rpow_le_rpow_of_exponent_le hr.le (inv_anti₀ hpos hle)

lemma iterRadius_succ_pow_le {r : PosReal} {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (PosReal.pow (iterRadius r q (m + 1)) (q ^ m)).val ≤ r.val := by
  have hqm : ((q ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m (by omega))
  have heq : (PosReal.pow (iterRadius r q (m + 1)) (q ^ m)).val = r.val := by
    simp only [PosReal.pow_val, iterRadius_val, Nat.add_sub_cancel, ← Real.rpow_natCast,
      ← Real.rpow_mul r.property.le, inv_mul_cancel₀ hqm, Real.rpow_one]
  exact heq.le

lemma iterRadius_pow_le {r : PosReal} (hr : 1 < r.val) {q : ℕ} (hq : 1 ≤ q) {m j : ℕ}
    (hj : j < m) : (PosReal.pow (iterRadius r q m) (q ^ j)).val ≤ r.val := by
  have hqm_pos : (0 : ℝ) < ((q ^ (m - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hle : ((q ^ j : ℕ) : ℝ) ≤ ((q ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : j ≤ m - 1)
  have hexp : ((q ^ (m - 1) : ℕ) : ℝ)⁻¹ * ((q ^ j : ℕ) : ℝ) ≤ 1 := by
    rw [inv_mul_eq_div, div_le_one hqm_pos]
    exact hle
  simp only [PosReal.pow_val, iterRadius_val, ← Real.rpow_natCast, ← Real.rpow_mul r.property.le]
  calc r.val ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹ * ((q ^ j : ℕ) : ℝ))
      ≤ r.val ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.le hexp
    _ = r.val := Real.rpow_one r.val

/-- Holomorphic `m`-fold Frobenius iterate `M^{(m)}(T) = M(T^{q^{m-1}}) * ... * M(T)` over
`TateDisk p (iterRadius r q m)`. -/
def frobMatDisk {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    (m : ℕ) → Matrix (Fin N) (Fin N) (TateDisk p (iterRadius r q m))
  | 0 => 1
  | m + 1 =>
      M.map ((TateDisk.frob (q ^ m) (Nat.pow_pos (by omega))).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (by omega) m))) *
        (frobMatDisk q hq hr M m).map (TateDisk.restrict (iterRadius_succ_le hr (by omega) m))

@[simp] lemma frobMatDisk_zero {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    frobMatDisk q hq hr M 0 = 1 := rfl

lemma frobMatDisk_succ {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) :
    frobMatDisk q hq hr M (m + 1) =
      M.map ((TateDisk.frob (q ^ m) (Nat.pow_pos (by omega))).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (by omega) m))) *
        (frobMatDisk q hq hr M m).map (TateDisk.restrict (iterRadius_succ_le hr (by omega) m)) :=
  rfl

private lemma eval_frob {r₁ : PosReal} (k : ℕ) (hk : 0 < k)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r₁.val) (f : TateDisk p (PosReal.pow r₁ k)) :
    TateDisk.eval z hz (TateDisk.frob k hk f) =
      TateDisk.eval (z ^ k) (by
        rw [norm_pow, PosReal.pow_val]
        exact pow_le_pow_left₀ (norm_nonneg z) hz k) f := by
  change ∑' n : ℕ, (TateDisk.frob k hk f).coeff n * z ^ n = ∑' m : ℕ, f.coeff m * (z ^ k) ^ m
  have hinj : Function.Injective (fun m : ℕ => k * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hk h
  rw [← hinj.tsum_eq (f := fun n : ℕ => (TateDisk.frob k hk f).coeff n * z ^ n)]
  · refine tsum_congr fun m => ?_
    rw [TateDisk.coeff_frob, ite_eq_left (dvd_mul_right k m),
      Nat.mul_div_cancel_left m hk, pow_mul]
  · intro n hn
    by_cases hd : k ∣ n
    · obtain ⟨m, rfl⟩ := hd; exact ⟨m, rfl⟩
    · simp [TateDisk.coeff_frob, hd] at hn

private lemma eval_restrict {r₁ r₂ : PosReal} (h : r₁.val ≤ r₂.val)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r₁.val) (f : TateDisk p r₂) :
    TateDisk.eval z hz (TateDisk.restrict h f) = TateDisk.eval z (hz.trans h) f := rfl

lemma eval_frobMatDisk {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1)
    (i j : Fin N) :
    TateDisk.eval z (hz.trans (one_lt_iterRadius hr (by omega) m).le)
        (frobMatDisk q hq hr M m i j) =
      frobMatIter hr q M m z hz i j := by
  induction m generalizing i j with
  | zero =>
    simp only [frobMatDisk_zero, frobMatIter_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [frobMatDisk_succ, frobMatIter_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      AlgHom.comp_apply, eval_frob, eval_restrict, eval_restrict, ih l j]

/-- Coefficient formula for `m`-th iterate of `diskFrobCLM` in terms of `frobMatDisk`. -/
theorem coeff_diskFrobCLM_pow {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (v : DiskVec p N r) (i : Fin N)
    (k : ℕ) :
    (diskVecEquiv (((diskFrobCLM q hq hr M) ^ m) v) i).coeff k =
      (∑ j : Fin N, frobMatDisk q hq hr M m i j *
        TateDisk.restrict (iterRadius_le hr (by omega) m) (diskVecEquiv v j)).coeff
        (q ^ m * k) := by
  induction m generalizing i k with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, frobMatDisk_zero]
    change (diskVecEquiv v i).coeff k =
      (∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) _) i j *
        TateDisk.restrict (iterRadius_le hr (by omega) 0) (diskVecEquiv v j)).coeff k
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  | succ m ih =>
    have hpow : (diskFrobCLM q hq hr M) ^ (m + 1) =
        (diskFrobCLM q hq hr M).comp ((diskFrobCLM q hq hr M) ^ m) := by
      rw [pow_succ']; rfl
    rw [hpow, ContinuousLinearMap.comp_apply, diskVecEquiv_diskFrobCLM,
      TateDisk.coeff_restrict, TateDisk.coeff_U]
    have hstep : ∀ j : Fin N,
        (M i j * diskVecEquiv (((diskFrobCLM q hq hr M) ^ m) v) j).coeff (q * k) =
          (TateDisk.frob (q ^ m) (Nat.pow_pos (by omega))
            (TateDisk.restrict (iterRadius_succ_pow_le (by omega) m) (M i j)) *
            ∑ l : Fin N,
              TateDisk.restrict (iterRadius_succ_le hr (by omega) m) (frobMatDisk q hq hr M m j l) *
                TateDisk.restrict (iterRadius_le hr (by omega) (m + 1)) (diskVecEquiv v l)).coeff
            (q ^ (m + 1) * k) := by
      intro j
      set f' : TateDisk p (PosReal.pow (iterRadius r q (m + 1)) (q ^ m)) :=
        TateDisk.restrict (iterRadius_succ_pow_le (by omega) m) (M i j)
      set g' : TateDisk p (iterRadius r q (m + 1)) :=
        ∑ l : Fin N,
          TateDisk.restrict (iterRadius_succ_le hr (by omega) m) (frobMatDisk q hq hr M m j l) *
            TateDisk.restrict (iterRadius_le hr (by omega) (m + 1)) (diskVecEquiv v l)
      have hUf := TateDisk.U_frob_mul (q ^ m) (Nat.pow_pos (by omega)) f' g'
      have hc := congrArg (fun x => x.coeff (q * k)) hUf
      rw [TateDisk.coeff_U, ← mul_assoc, ← pow_succ] at hc
      rw [hc, TateDisk.coeff_mul, TateDisk.coeff_mul]
      refine Finset.sum_congr rfl fun ab _ => ?_
      have hg_coeff : (TateDisk.U (q ^ m) (Nat.pow_pos (by omega)) g').coeff ab.2 =
          (diskVecEquiv (((diskFrobCLM q hq hr M) ^ m) v) j).coeff ab.2 := by
        rw [TateDisk.coeff_U, ih j ab.2, TateDisk.coeff_sum, TateDisk.coeff_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [TateDisk.coeff_mul, TateDisk.coeff_restrict]
      rw [hg_coeff]; rfl
    rw [TateDisk.coeff_sum]
    simp_rw [hstep, ← TateDisk.coeff_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [frobMatDisk_succ, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, AlgHom.comp_apply, mul_assoc]

/-- Diagonal matrix entry of `(diskFrobCLM q hq hr M) ^ m` equals the `((q^m - 1) * k)`-th
Taylor coefficient of `(frobMatDisk q hq hr M m) i i`. -/
theorem matrixEntry_diskFrobCLM_pow_diag {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (i : Fin N) (k : ℕ) :
    matrixEntry ((diskFrobCLM q hq hr M) ^ m) (i, k) (i, k) =
      (frobMatDisk q hq hr M m i i).coeff ((q ^ m - 1) * k) := by
  rw [matrixEntry_def]
  change (diskVecEquiv (((diskFrobCLM q hq hr M) ^ m) (WeightedC0.single (i, k) 1)) i).coeff k = _
  rw [coeff_diskFrobCLM_pow q hq hr M m]
  have hsingle : ∀ j : Fin N,
      TateDisk.restrict (iterRadius_le hr (by omega) m)
          (diskVecEquiv (WeightedC0.single (i, k) (1 : ℂ_[p])) j) =
        if j = i then (TateDisk.T : TateDisk p (iterRadius r q m)) ^ k else 0 := by
    intro j
    apply TateDisk.ext; intro n
    rw [TateDisk.coeff_restrict, coeff_diskVecEquiv, WeightedC0.single_apply]
    by_cases hji : j = i
    · subst hji; simp [TateDisk.coeff_T_pow]
    · have hne : (j, n) ≠ (i, k) := fun h => hji (Prod.mk.inj h).1
      rw [ite_eq_right hne, ite_eq_right hji, TateDisk.coeff_zero]
  simp_rw [hsingle, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), TateDisk.coeff_mul]
  have hadd : (q ^ m - 1) * k + k = q ^ m * k := by
    calc (q ^ m - 1) * k + k = (q ^ m - 1 + 1) * k := by ring
      _ = q ^ m * k := by rw [Nat.sub_add_cancel (Nat.one_le_pow m q (by omega))]
  rw [Finset.sum_eq_single ((q ^ m - 1) * k, k)]
  · simp [TateDisk.coeff_T_pow]
  · intro ab hab hne
    have hsum := Finset.mem_antidiagonal.mp hab
    have h2 : ab.2 ≠ k := fun hk => hne (Prod.ext (by omega) hk)
    simp [TateDisk.coeff_T_pow, h2]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hadd) hnot

/-- Every natural `K ≥ 1` admits a primitive `K`-th root of unity in `ℂ_[p]`. -/
theorem exists_isPrimitiveRoot_padicComplex {K : ℕ} (hK : 1 ≤ K) :
    ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ K := by
  have hne : (K : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : NeZero (K : ℂ_[p]) := ⟨hne⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] K

lemma norm_pow_le_one_of_isPrimitiveRoot {K : ℕ} (hK : 1 ≤ K) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ K) (t : ℕ) : ‖ζ ^ t‖ ≤ 1 := by
  have h1 : ‖ζ‖ ^ K = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  have hnorm : ‖ζ‖ = 1 := by
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · have := pow_lt_one₀ (norm_nonneg ζ) hlt (by omega : K ≠ 0)
      linarith
    · exact heq
    · have := one_lt_pow₀ hgt (by omega : K ≠ 0)
      linarith
  rw [norm_pow, hnorm, one_pow]

lemma one_le_pow_sub_one {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 1 ≤ q ^ m - 1 := by
  have h2 : 2 ≤ q ^ m := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

private lemma sum_eval_primitiveRoot {r₁ : PosReal} (hr₁ : 1 < r₁.val) {K : ℕ} (hK : 1 ≤ K)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ K) (f : TateDisk p r₁) :
    ∑ t : Fin K, TateDisk.eval (ζ ^ t.val)
        ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.val).trans hr₁.le) f =
      (K : ℂ_[p]) * ∑' k : ℕ, f.coeff (K * k) := by
  have hsum : ∀ t : Fin K, Summable fun n : ℕ => f.coeff n * (ζ ^ t.val) ^ n := fun t =>
    TateDisk.summable_eval (ζ ^ t.val)
        ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.val).trans hr₁.le) f
  have hswap : (∑ t : Fin K, ∑' n : ℕ, f.coeff n * (ζ ^ t.val) ^ n) =
      ∑' n : ℕ, ∑ t : Fin K, f.coeff n * (ζ ^ t.val) ^ n :=
    (Summable.tsum_finsetSum fun t _ => hsum t).symm
  change (∑ t : Fin K, ∑' n : ℕ, f.coeff n * (ζ ^ t.val) ^ n) = _
  rw [hswap]
  have hgeom : ∀ n : ℕ, (∑ t : Fin K, f.coeff n * (ζ ^ t.val) ^ n) =
      if K ∣ n then (K : ℂ_[p]) * f.coeff n else 0 := by
    intro n
    rw [← Finset.mul_sum]
    have hpow : (∑ t : Fin K, (ζ ^ t.val) ^ n) = ∑ j ∈ Finset.range K, (ζ ^ n) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ j) ^ n)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow]
    by_cases hd : K ∣ n
    · rw [ite_eq_left hd]
      have hzn : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hd
      simp [hzn, mul_comm]
    · rw [ite_eq_right hd]
      have hne : ζ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd n).mp hd)
      have hmul : (∑ j ∈ Finset.range K, (ζ ^ n) ^ j) * (ζ ^ n - 1) = 0 := by
        rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      rw [(mul_eq_zero.mp hmul).resolve_right hne, mul_zero]
  simp_rw [hgeom]
  have hinj : Function.Injective (fun k : ℕ => K * k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) h
  rw [← hinj.tsum_eq (f := fun n : ℕ => if K ∣ n then (K : ℂ_[p]) * f.coeff n else 0)]
  · rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [ite_eq_left (dvd_mul_right K k)]
  · intro n hn
    by_cases hd : K ∣ n
    · obtain ⟨k, rfl⟩ := hd; exact ⟨k, rfl⟩
    · simp [hd] at hn

/-- Finite Fourier inversion trace formula: the sum of traces of `frobMatIter` over all
`(q^m - 1)`-th roots of unity equals `(q^m - 1) * nuclearTrace ((diskFrobCLM q hq hr M) ^ m)`. -/
theorem sum_trace_frobMatIter_eq {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (q ^ m - 1)) :
    ∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.val)
          (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one hq hm) hζ t.val)) =
      ((q ^ m - 1 : ℕ) : ℂ_[p]) * nuclearTrace ((diskFrobCLM q hq hr M) ^ m) := by
  have hK : 1 ≤ q ^ m - 1 := one_le_pow_sub_one hq hm
  have hrm : 1 < (iterRadius r q m).val := one_lt_iterRadius hr (by omega) m
  have htr_eval :
      (∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.val) (norm_pow_le_one_of_isPrimitiveRoot hK hζ t.val))) =
      ∑ i : Fin N, ∑ t : Fin (q ^ m - 1),
        TateDisk.eval (ζ ^ t.val)
          ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.val).trans hrm.le)
          (frobMatDisk q hq hr M m i i) := by
    simp_rw [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    exact (eval_frobMatDisk q hq hr M m (ζ ^ t.val)
      (norm_pow_le_one_of_isPrimitiveRoot hK hζ t.val) i i).symm
  rw [htr_eval]
  simp_rw [sum_eval_primitiveRoot hrm hK hζ, ← Finset.mul_sum]
  congr 1
  have hsum_diag : Summable fun ik : Fin N × ℕ =>
      matrixEntry ((diskFrobCLM q hq hr M) ^ m) ik ik :=
    ((isNuclear_diskFrobCLM q hq hr M).pow hm).summable_diag
  rw [nuclearTrace_def, hsum_diag.tsum_prod' (fun i =>
    hsum_diag.comp_injective fun _ _ h => (Prod.mk.inj h).2), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun k => ?_
  exact (matrixEntry_diskFrobCLM_pow_diag q hq hr M m i k).symm

/-- Difference-of-traces form of the finite Fourier trace formula:
`∑_t Tr(M^{(m)}(ζ^t)) = Tr((q • Ψ_M)^m) - Tr(Ψ_M^m)`. -/
theorem sum_trace_frobMatIter_eq_sub {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (q ^ m - 1)) :
    ∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.val)
          (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one hq hm) hζ t.val)) =
      nuclearTrace (((q : ℂ_[p]) • diskFrobCLM q hq hr M) ^ m) -
        nuclearTrace ((diskFrobCLM q hq hr M) ^ m) := by
  rw [sum_trace_frobMatIter_eq q hq hr M hm hζ, smul_pow, nuclearTrace_smul,
    Nat.cast_sub (Nat.one_le_pow m q (by omega)), Nat.cast_pow, Nat.cast_one]
  ring

end IteratedMatrixAndTrace

/-! ### Part 3: Fredholm Quotient Identity -/

section FredholmQuotient

variable {p : ℕ} [Fact p.Prime]

/-- Logarithmic-derivative Fredholm quotient identity: if `F(0) = 1` and
`X * F' = (∑_{m ≥ 1} (Tr((c • u)^m) - Tr(u^m)) X^m) * F` for a nuclear operator `u`, then
`F * fredholmDet (c • u) = fredholmDet u`. -/
theorem mul_fredholmDet_smul_eq_fredholmDet {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (c : ℂ_[p])
    {F : PowerSeries ℂ_[p]} (hF0 : PowerSeries.constantCoeff F = 1)
    (hFode : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun m => if m = 0 then 0 else
        nuclearTrace ((c • u) ^ m) - nuclearTrace (u ^ m)) * F) :
    F * fredholmDet (c • u) = fredholmDet u := by
  let S_u : PowerSeries ℂ_[p] :=
    PowerSeries.mk fun m => if m = 0 then 0 else nuclearTrace (u ^ m)
  let S_cu : PowerSeries ℂ_[p] :=
    PowerSeries.mk fun m => if m = 0 then 0 else nuclearTrace ((c • u) ^ m)
  have hS_sub : PowerSeries.mk (fun m => if m = 0 then 0 else
      nuclearTrace ((c • u) ^ m) - nuclearTrace (u ^ m)) = S_cu - S_u := by
    ext m; simp only [S_cu, S_u, map_sub, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hc_det : ∀ v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w,
      PowerSeries.constantCoeff (fredholmDet v) = 1 := fun v => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fredholmDet, fredholmCoeff_zero]
  refine fredholm_eq_of_X_mul_derivative_eq (by rw [map_mul, hF0, hc_det, mul_one]) (hc_det u) ?_
    (X_mul_derivative_fredholmDet hu)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
  have h1 : PowerSeries.X * (F * PowerSeries.derivative (fredholmDet (c • u))) =
      F * (PowerSeries.X * PowerSeries.derivative (fredholmDet (c • u))) := by ring
  have h2 : PowerSeries.X * (fredholmDet (c • u) * PowerSeries.derivative F) =
      fredholmDet (c • u) * (PowerSeries.X * PowerSeries.derivative F) := by ring
  rw [h1, h2, X_mul_derivative_fredholmDet (hu.smul c), hFode, hS_sub]
  change F * (-S_cu * fredholmDet (c • u)) + fredholmDet (c • u) * ((S_cu - S_u) * F) =
    -S_u * (F * fredholmDet (c • u))
  ring

/-- Dwork Fredholm quotient identity for a moment generating series `F` whose logarithmic
derivative coefficients equal the finite root-of-unity trace sums of `frobMatIter`. -/
theorem momentSeries_mul_fredholmDet_eq {N q : ℕ} {r : PosReal}
    (hq : 2 ≤ q) (hr : 1 < r.val) (M : Matrix (Fin N) (Fin N) (TateDisk p r))
    {F : PowerSeries ℂ_[p]} {a : ℕ → ℂ_[p]}
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hFode : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun m => if m = 0 then 0 else a m) * F)
    (ha : ∀ (m : ℕ) (hm : 1 ≤ m), ∃ (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ (q ^ m - 1)),
      a m = ∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.val)
          (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one hq hm) hζ t.val))) :
    F * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) =
      fredholmDet (diskFrobCLM q hq hr M) := by
  refine mul_fredholmDet_smul_eq_fredholmDet (isNuclear_diskFrobCLM q hq hr M) (q : ℂ_[p]) hF0 ?_
  rw [hFode]
  congr 1
  ext m
  simp only [PowerSeries.coeff_mk]
  split_ifs with hm0
  · rfl
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨ζ, hζ, ham⟩ := ha m hm
    rw [ham, sum_trace_frobMatIter_eq_sub q hq hr M hm hζ]

end FredholmQuotient

/-! ### Part 4: Differential Intertwining and Horizontal Frobenius Eigenvectors -/

section IntertwiningAndEigenvector

variable {p N : ℕ} [Fact p.Prime] {r : PosReal}

/-- Connection differential operator `L_A(v)_i = D(v_i) + ∑_j A_{i,j} v_j` on `DiskVec p N r`. -/
def diffOpDisk (A : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    DiskVec p N r →ₗ[ℂ_[p]] DiskVec p N r :=
  let L : (Fin N → TateDisk p r) →ₗ[ℂ_[p]] (Fin N → TateDisk p r) :=
    { toFun := fun f i => TateDisk.D (f i) + ∑ j : Fin N, A i j * f j
      map_add' := fun f g => funext fun i => by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c f => funext fun i => by
        simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← Finset.smul_sum, smul_add,
          RingHom.id_apply] }
  diskVecEquiv.symm.toLinearMap.comp (L.comp diskVecEquiv.toLinearMap)

@[simp] lemma diskVecEquiv_diffOpDisk (A : Matrix (Fin N) (Fin N) (TateDisk p r))
    (v : DiskVec p N r) (i : Fin N) :
    diskVecEquiv (diffOpDisk A v) i =
      TateDisk.D (diskVecEquiv v i) + ∑ j : Fin N, A i j * diskVecEquiv v j :=
  congrFun (diskVecEquiv.apply_symm_apply _) i

private lemma D_restrict {r₁ r₂ : PosReal} (h : r₁.val ≤ r₂.val) (f : TateDisk p r₂) :
    TateDisk.D (TateDisk.restrict h f) = TateDisk.restrict h (TateDisk.D f) :=
  TateDisk.ext fun _ => rfl

/-- Exact intertwining `Ψ_M (L_{G_r} v) = q • L_{G_r} (Ψ_M v)` under the Frobenius ODE. -/
theorem diskFrobCLM_intertwine (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r))
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r q)))
    (hode : ∀ i j : Fin N,
      TateDisk.D (M i j) +
          (q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j =
        ∑ k : Fin N, M i k * TateDisk.restrict (posReal_le_pow hr (by omega)) (G k j))
    (v : DiskVec p N r) :
    let G_r := G.map (TateDisk.restrict (posReal_le_pow hr (by omega)))
    diskFrobCLM q hq hr M (diffOpDisk G_r v) =
      (q : ℂ_[p]) • diffOpDisk G_r (diskFrobCLM q hq hr M v) := by
  intro G_r
  apply diskVecEquiv.injective
  funext i
  set f : Fin N → TateDisk p r := diskVecEquiv v
  set hle := posReal_le_pow hr (by omega : 1 ≤ q)
  rw [diskVecEquiv_diskFrobCLM, map_smul, Pi.smul_apply, diskVecEquiv_diffOpDisk,
    smul_add, diskVecEquiv_diskFrobCLM, D_restrict, ← map_smul, TateDisk.D_U]
  have hterm2 :
      (q : ℂ_[p]) • ∑ k : Fin N, G_r i k * diskVecEquiv (diskFrobCLM q hq hr M v) k =
        TateDisk.restrict hle
          (TateDisk.U q (by omega)
            ((q : ℂ_[p]) • ∑ k : Fin N,
              TateDisk.frob q (by omega) (G i k) * ∑ j : Fin N, M k j * f j)) := by
    simp_rw [diskVecEquiv_diskFrobCLM, G_r, Matrix.map_apply, ← map_mul, ← map_sum, ← map_smul]
    congr 1
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (TateDisk.U_frob_mul q (by omega) (G i k) _).symm
  rw [hterm2, ← map_add, ← map_add]
  congr 2
  have hlhs : (∑ j : Fin N, M i j * diskVecEquiv (diffOpDisk G_r v) j) =
      (∑ j : Fin N, M i j * TateDisk.D (f j)) +
        ∑ j : Fin N, (∑ k : Fin N, M i k * G_r k j) * f j := by
    simp_rw [diskVecEquiv_diffOpDisk, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  have hrhs : TateDisk.D (∑ j : Fin N, M i j * f j) +
      (q : ℂ_[p]) • ∑ k : Fin N,
        TateDisk.frob q (by omega) (G i k) * ∑ j : Fin N, M k j * f j =
      (∑ j : Fin N, M i j * TateDisk.D (f j)) +
        ∑ j : Fin N,
          (TateDisk.D (M i j) +
            (q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j) * f j := by
    have hswap :
        (q : ℂ_[p]) • ∑ k : Fin N,
            TateDisk.frob q (by omega) (G i k) * ∑ j : Fin N, M k j * f j =
          ∑ j : Fin N,
            ((q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j) * f j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    rw [map_sum, hswap]
    simp_rw [TateDisk.D_mul, add_mul, Finset.sum_add_distrib]
    abel
  rw [hlhs, hrhs]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [G_r, Matrix.map_apply]
  rw [hode i j]

/-- Evaluating a `diskFrobCLM` eigenvector equation at `T = 0` yields an eigenvector of `M(0)`. -/
lemma evalZero_mulVec_of_frob_eigen (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) {v : Fin N → TateDisk p r} {μ : ℂ_[p]}
    (heig : ∀ i : Fin N,
      TateDisk.restrict (posReal_le_pow hr (by omega))
          (TateDisk.U q (by omega) (∑ j : Fin N, M i j * v j)) =
        μ • v i) :
    (M.map TateDisk.evalZero) *ᵥ (fun i => TateDisk.evalZero (v i)) =
      μ • (fun i => TateDisk.evalZero (v i)) := by
  funext i
  have h0 := congrArg TateDisk.evalZero (heig i)
  rw [TateDisk.evalZero_apply, TateDisk.coeff_restrict, TateDisk.coeff_U, mul_zero,
    ← TateDisk.evalZero_apply, map_sum, map_smul] at h0
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul, Pi.smul_apply] using h0

/-- Crown theorem: a pole `z₀ ≠ 0` of a rational function `P / Q` satisfying the Dwork Fredholm
quotient identity produces a nonzero horizontal section `v : Fin N → TateDisk p r` which is an
eigenvector of `Ψ_M` with eigenvalue `(q * z₀)⁻¹`, and whose value at `T = 0` satisfies the
corresponding finite-dimensional eigenvector equation for `M(0)`. -/
theorem exists_tateDisk_horizontal_frob_eigenvector (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.val)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r))
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r q)))
    (hode : ∀ i j : Fin N,
      TateDisk.D (M i j) +
          (q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j =
        ∑ k : Fin N, M i k * TateDisk.restrict (posReal_le_pow hr (by omega)) (G k j))
    {F : PowerSeries ℂ_[p]}
    (hdet : F * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) =
      fredholmDet (diskFrobCLM q hq hr M))
    {P Q : Polynomial ℂ_[p]} (hQF : Q.toPowerSeries * F = P.toPowerSeries)
    {z₀ : ℂ_[p]} (hz₀ : z₀ ≠ 0) (hQ : Q.eval z₀ = 0) (hP : P.eval z₀ ≠ 0) :
    let G_r := G.map (TateDisk.restrict (posReal_le_pow hr (by omega)))
    ∃ v : Fin N → TateDisk p r,
      v ≠ 0 ∧
      (∀ i : Fin N, TateDisk.D (v i) + ∑ j : Fin N, G_r i j * v j = 0) ∧
      (∀ i : Fin N,
        TateDisk.restrict (posReal_le_pow hr (by omega))
            (TateDisk.U q (by omega) (∑ j : Fin N, M i j * v j)) =
          ((q : ℂ_[p]) * z₀)⁻¹ • v i) ∧
      (M.map TateDisk.evalZero) *ᵥ (fun i => TateDisk.evalZero (v i)) =
        ((q : ℂ_[p]) * z₀)⁻¹ • (fun i => TateDisk.evalZero (v i)) := by
  intro G_r
  have hq_ne : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : P.toPowerSeries * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) =
      Q.toPowerSeries * fredholmDet (diskFrobCLM q hq hr M) := by
    calc P.toPowerSeries * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M)
        = (Q.toPowerSeries * F) * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) := by
          rw [← hQF]
      _ = Q.toPowerSeries * (F * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M)) :=
          mul_assoc _ _ _
      _ = Q.toPowerSeries * fredholmDet (diskFrobCLM q hq hr M) := by rw [hdet]
  obtain ⟨w, hw_ne, hLw, huw⟩ := exists_intertwining_eigenvector_of_poly_mul_fredholmDet_eq
    (isNuclear_diskFrobCLM q hq hr M) (diffOpDisk G_r) hq_ne hz₀
    (diskFrobCLM_intertwine q hq hr M G hode) hP hQ hrel
  refine ⟨diskVecEquiv w, ?_, ?_, ?_, ?_⟩
  · intro hv0
    exact hw_ne (diskVecEquiv.injective (hv0.trans (map_zero diskVecEquiv).symm))
  · intro i
    have hi := congrArg (fun x => diskVecEquiv x i) hLw
    simpa only [diskVecEquiv_diffOpDisk, map_zero, Pi.zero_apply] using hi
  · intro i
    have hi := congrArg (fun x => diskVecEquiv x i) huw
    simpa only [diskVecEquiv_diskFrobCLM, map_smul, Pi.smul_apply] using hi
  · refine evalZero_mulVec_of_frob_eigen q hq hr M fun i => ?_
    have hi := congrArg (fun x => diskVecEquiv x i) huw
    simpa only [diskVecEquiv_diskFrobCLM, map_smul, Pi.smul_apply] using hi

end IntertwiningAndEigenvector

end Dwork

end
