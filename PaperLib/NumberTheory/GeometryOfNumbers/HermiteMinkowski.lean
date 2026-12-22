module

public import PaperLib.NumberTheory.GeometryOfNumbers.HermiteConstant
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Convex.Body

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Linear Hermite Bounds, Minkowski's Second Theorem, and General-Rank Euclidean Sublattices

Linear upper bound $\gamma_n \le \frac{2}{3} n$ (`n ≥ 2`) on Hermite's constant
`ZLattice.hermiteConstant` (from `HermiteConstant`), Minkowski's second theorem with Hermite's
constant in non-squared and prefix geometric-mean forms on full-rank Euclidean lattices, and
determinant volume and Euclidean successive minima for general-rank discrete sublattices in
`EuclideanSpace ℝ (Fin m)`.

## Main declarations

- **Elementary Hermite bounds**: `ZLattice.hermiteConstant_nonneg`,
  `ZLattice.hermiteConstant_le_two_thirds_mul`.
- **Minkowski's second theorem with Hermite's constant**:
  `ZLattice.prod_successiveMin_euclideanUnitBall_le_hermiteConstant`,
  `ZLattice.prod_prefix_successiveMin_euclideanUnitBall_le_hermiteConstant`,
  `ZLattice.covolume_le_prod_successiveMin_euclideanUnitBall`.
- **General-rank Euclidean sublattices**: `ZLattice.sublatticeCovolume`,
  `ZLattice.sublatticeCovolume_def`, `ZLattice.sublatticeCovolume_eq_sqrt_det_gram`,
  `ZLattice.sublatticeCovolume_pos`, `ZLattice.sublatticeCovolume_eq_covolume`,
  `ZLattice.sublatticeCovolume_le_prod_norm`, `ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank`,
  `ZLattice.sublatticeCovolume_le_of_le_same_rank`, `ZLattice.sublatticeSuccessiveMin`,
  `ZLattice.sublatticeSuccessiveMin_def`, `ZLattice.sublatticeSuccessiveMin_eq_span_successiveMin`,
  `ZLattice.sublatticeSuccessiveMin_eq_successiveMin`, `ZLattice.sublatticeSuccessiveMin_pos`,
  `ZLattice.monotone_sublatticeSuccessiveMin`, `ZLattice.sublatticeSuccessiveMin_le_of_le`,
  `ZLattice.sublatticeSuccessiveMin_zero_le_norm`,
  `ZLattice.exists_linearIndependent_norm_eq_sublatticeSuccessiveMin`,
  `ZLattice.sublatticeSuccessiveMin_le_of_linearIndependent`,
  `ZLattice.prod_sublatticeSuccessiveMin_le_hermiteConstant`,
  `ZLattice.prod_prefix_sublatticeSuccessiveMin_le_hermiteConstant`,
  `ZLattice.sublatticeCovolume_le_prod_sublatticeSuccessiveMin`.

## Formalization notes

None.

## References

* Luca Notarnicola, Gabor Wiese, *The Hidden Lattice Problem*, arXiv:2111.05436 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Module Set Submodule
open scoped Matrix Nat Pointwise RealInnerProductSpace Topology

namespace ZLattice

/-! ## Elementary Upper Bounds on Hermite's Constant -/

/-- Hermite's constant is nonnegative in every dimension `n : ℕ`. -/
theorem hermiteConstant_nonneg (n : ℕ) : 0 ≤ hermiteConstant n :=
  (hermiteConstant_pos n).le

/-- **Elementary linear upper bound on Hermite's constant**: for every `n ≥ 2`,
$\gamma_n \le \frac{2}{3} n$. -/
theorem hermiteConstant_le_two_thirds_mul {n : ℕ} (hn : 2 ≤ n) :
    hermiteConstant n ≤ (2 / 3 : ℝ) * n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hbl := hermiteConstant_le_blichfeldt (by omega : 0 < 2)
    have hG : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 2) = 2 := by
      rw [show ((2 : ℕ) : ℝ) / 2 + 2 = ((2 : ℕ) + 1 : ℝ) by norm_num,
        Real.Gamma_nat_eq_factorial 2]
      norm_num
    rw [hG, show (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hbl
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h4pi : (2 / Real.pi) * 2 ≤ (2 / 3 : ℝ) * ((2 : ℕ) : ℝ) := by
      rw [show (2 / Real.pi) * 2 = 4 / Real.pi by ring,
        show (2 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 4 / 3 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    exact hbl.trans h4pi
  · have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    exact (hermiteConstant_le_div_eight_add_six_fifths n).trans (by linarith)

/-! ## Minkowski's Second Theorem with Hermite's Constant -/

section MinkowskiSecondHermite

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Minkowski's second theorem with Hermite's constant**: for any full discrete lattice `L` in
`EuclideanSpace ℝ (Fin n)`, the product of its Euclidean successive minima satisfies
$\prod_{i=0}^{n-1} \lambda_i(L) \le \gamma_n^{n/2} \cdot \mathrm{covol}(L)$. -/
theorem prod_successiveMin_euclideanUnitBall_le_hermiteConstant :
    ∏ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
        ZLattice.successiveMin L (ConvexBody.euclideanUnitBall n) i ≤
      (hermiteConstant n) ^ ((n : ℝ) / 2) * ZLattice.covolume L volume := by
  set P := ∏ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
    ZLattice.successiveMin L (ConvexBody.euclideanUnitBall n) i
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ ZLattice.successiveMin_nonneg L _ i
  have hrhs0 : 0 ≤ (hermiteConstant n) ^ ((n : ℝ) / 2) * ZLattice.covolume L volume :=
    mul_nonneg (Real.rpow_nonneg (hermiteConstant_nonneg n) _) (ZLattice.covolume_pos L volume).le
  have hsq : P ^ 2 ≤ ((hermiteConstant n) ^ ((n : ℝ) / 2) * ZLattice.covolume L volume) ^ 2 := by
    have hbase := prod_successiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq n L
    dsimp [P]
    rw [← Finset.prod_pow]
    refine hbase.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((hermiteConstant n) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (hermiteConstant_nonneg n),
      show ((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = (n : ℝ) by norm_num,
      Real.rpow_natCast]
  exact (sq_le_sq₀ hP0 hrhs0).mp hsq

/-- Auxiliary prefix-product inequality for a nondecreasing nonnegative sequence:
$(\prod_{i=0}^{r-1} f(i))^N \le (\prod_{i=0}^{N-1} f(i))^r$ for `1 ≤ r ≤ N`. -/
private lemma prod_prefix_pow_le_prod_pow {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) (f : ℕ → ℝ)
    (hf0 : ∀ i < N, 0 ≤ f i) (hf_mono : ∀ i j, i ≤ j → j < N → f i ≤ f j) :
    (∏ i ∈ Finset.range r, f i) ^ N ≤ (∏ i ∈ Finset.range N, f i) ^ r := by
  set P := ∏ i ∈ Finset.range r, f i
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i hi ↦ hf0 i ((Finset.mem_range.mp hi).trans_le hrN)
  set m := f (r - 1)
  have hm0 : 0 ≤ m := hf0 (r - 1) (by omega)
  have hP_le : P ≤ m ^ r := by
    calc P ≤ ∏ _i ∈ Finset.range r, m :=
          Finset.prod_le_prod₀ (fun i hi ↦ hf0 i ((Finset.mem_range.mp hi).trans_le hrN))
            fun i hi ↦ hf_mono i (r - 1) (by have := Finset.mem_range.mp hi; omega) (by omega)
      _ = m ^ r := by simp
  have htail_ge : m ^ (N - r) ≤ ∏ j ∈ Finset.range (N - r), f (r + j) := by
    calc m ^ (N - r) = ∏ _j ∈ Finset.range (N - r), m := by simp
      _ ≤ ∏ j ∈ Finset.range (N - r), f (r + j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hm0) fun j hj ↦
            hf_mono (r - 1) (r + j) (by omega) (by have := Finset.mem_range.mp hj; omega)
  have hsplit : ∏ i ∈ Finset.range N, f i =
      P * ∏ j ∈ Finset.range (N - r), f (r + j) := by
    conv_lhs => rw [show N = r + (N - r) by omega, Finset.prod_range_add]
  have hcross : P ^ (N - r) ≤ (∏ j ∈ Finset.range (N - r), f (r + j)) ^ r := by
    calc P ^ (N - r) ≤ (m ^ r) ^ (N - r) := pow_le_pow_left₀ hP0 hP_le (N - r)
      _ = (m ^ (N - r)) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (∏ j ∈ Finset.range (N - r), f (r + j)) ^ r :=
          pow_le_pow_left₀ (pow_nonneg hm0 (N - r)) htail_ge r
  calc P ^ N = P ^ r * P ^ (N - r) := by rw [← pow_add, show r + (N - r) = N by omega]
    _ ≤ P ^ r * (∏ j ∈ Finset.range (N - r), f (r + j)) ^ r :=
        mul_le_mul_of_nonneg_left hcross (pow_nonneg hP0 r)
    _ = (P * ∏ j ∈ Finset.range (N - r), f (r + j)) ^ r := (mul_pow _ _ r).symm
    _ = (∏ i ∈ Finset.range N, f i) ^ r := by rw [hsplit]

/-- **Prefix Minkowski's second theorem with Hermite's constant**: for any full discrete lattice
`L` in `EuclideanSpace ℝ (Fin n)` and any `1 ≤ r ≤ n`, the geometric mean of the first `r`
Euclidean successive minima satisfies
$(\prod_{i=0}^{r-1} \lambda_i(L))^{1/r} \le \sqrt{\gamma_n} \cdot \mathrm{covol}(L)^{1/n}$. -/
theorem prod_prefix_successiveMin_euclideanUnitBall_le_hermiteConstant {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ finrank ℝ (EuclideanSpace ℝ (Fin n))) :
    (∏ i : Fin r, ZLattice.successiveMin L (ConvexBody.euclideanUnitBall n)
        (Fin.castLE hrn i)) ^ ((1 : ℝ) / r) ≤
      Real.sqrt (hermiteConstant n) * (ZLattice.covolume L volume) ^ ((1 : ℝ) / n) := by
  set E := EuclideanSpace ℝ (Fin n)
  set B := ConvexBody.euclideanUnitBall n
  have hdim : finrank ℝ E = n := finrank_euclideanSpace_fin
  have hrn' : r ≤ n := hrn.trans_eq hdim
  have hn : 0 < n := by omega
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0B : (0 : E) ∈ interior (B : Set E) := ConvexBody.zero_mem_interior_euclideanUnitBall n
  have hmono : Monotone (ZLattice.successiveMin L B) := ZLattice.monotone_successiveMin L h0B
  have hpos (i : Fin (finrank ℝ E)) : 0 < ZLattice.successiveMin L B i :=
    ZLattice.successiveMin_pos L h0B i
  let f : ℕ → ℝ := ZLattice.successiveMinNat L B
  have hf_eq (i : ℕ) (hi : i < finrank ℝ E) : f i = ZLattice.successiveMin L B ⟨i, hi⟩ :=
    ZLattice.successiveMinNat_of_lt L B hi
  have hpref_eq : ∏ i : Fin r, ZLattice.successiveMin L B (Fin.castLE hrn i) =
      ∏ i ∈ Finset.range r, f i := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ (hf_eq i.val (i.isLt.trans_le hrn)).symm
  have hfull_eq : ∏ i : Fin (finrank ℝ E), ZLattice.successiveMin L B i =
      ∏ i ∈ Finset.range (finrank ℝ E), f i := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ (hf_eq i.val i.isLt).symm
  set P_r := ∏ i : Fin r, ZLattice.successiveMin L B (Fin.castLE hrn i)
  set P_n := ∏ i : Fin (finrank ℝ E), ZLattice.successiveMin L B i
  have hpow' : P_r ^ n ≤ P_n ^ r := by
    have hpow := prod_prefix_pow_le_prod_pow hr1 hrn f
      (fun i hi ↦ by rw [hf_eq i hi]; exact (hpos _).le)
      (fun i j hij hj ↦ by
        rw [hf_eq i (hij.trans_lt hj), hf_eq j hj]
        exact hmono (Fin.mk_le_mk.mpr hij))
    rw [← hpref_eq, ← hfull_eq] at hpow
    change P_r ^ finrank ℝ E ≤ P_n ^ r at hpow
    rwa [hdim] at hpow
  have hPr_pos : 0 < P_r := Finset.prod_pos fun i _ ↦ hpos _
  have hPn_pos : 0 < P_n := Finset.prod_pos fun i _ ↦ hpos _
  have h1 : P_r ^ ((1 : ℝ) / r) ≤ P_n ^ ((1 : ℝ) / n) := by
    have hrpow := Real.rpow_le_rpow (pow_nonneg hPr_pos.le n) hpow'
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((r : ℝ) * n))
    rw [← Real.rpow_natCast P_r n, ← Real.rpow_mul hPr_pos.le,
      ← Real.rpow_natCast P_n r, ← Real.rpow_mul hPn_pos.le] at hrpow
    have hexp1 : (n : ℝ) * ((1 : ℝ) / ((r : ℝ) * n)) = (1 : ℝ) / r := by field_simp [hrR, hnR]
    have hexp2 : (r : ℝ) * ((1 : ℝ) / ((r : ℝ) * n)) = (1 : ℝ) / n := by field_simp [hrR, hnR]
    rwa [hexp1, hexp2] at hrpow
  have h2 : P_n ^ ((1 : ℝ) / n) ≤
      Real.sqrt (hermiteConstant n) * (ZLattice.covolume L volume) ^ ((1 : ℝ) / n) := by
    have hmain := prod_successiveMin_euclideanUnitBall_le_hermiteConstant L
    have hrpow := Real.rpow_le_rpow hPn_pos.le hmain (by positivity : (0 : ℝ) ≤ (1 : ℝ) / n)
    rw [Real.mul_rpow (Real.rpow_nonneg (hermiteConstant_nonneg n) _)
      (ZLattice.covolume_pos L volume).le,
      ← Real.rpow_mul (hermiteConstant_nonneg n)] at hrpow
    have hexp : ((n : ℝ) / 2) * ((1 : ℝ) / n) = 1 / 2 := by field_simp [hnR]
    rwa [hexp, ← Real.sqrt_eq_rpow] at hrpow
  exact h1.trans h2

/-- **Lower bound on product of Euclidean successive minima via Hadamard's inequality**:
for any full discrete lattice `L` in `EuclideanSpace ℝ (Fin n)`,
$\mathrm{covol}(L) \le \prod_{i=0}^{n-1} \lambda_i(L)$. -/
theorem covolume_le_prod_successiveMin_euclideanUnitBall :
    ZLattice.covolume L volume ≤
      ∏ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
        ZLattice.successiveMin L (ConvexBody.euclideanUnitBall n) i := by
  set E := EuclideanSpace ℝ (Fin n)
  set B := ConvexBody.euclideanUnitBall n
  have h0B : (0 : E) ∈ interior (B : Set E) := ConvexBody.zero_mem_interior_euclideanUnitBall n
  obtain ⟨b, hbL, hbg, -, -⟩ := ZLattice.exists_basis_gauge_eq_successiveMin L h0B
  let o : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  calc ZLattice.covolume L volume
      ≤ |o.toBasis.det b| := ZLattice.covolume_le_abs_det L b hbL o
    _ = ‖o.toBasis.det b‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∏ i : Fin (finrank ℝ E), ‖b i‖ := o.norm_det_le_prod_norm b
    _ = ∏ i : Fin (finrank ℝ E), ZLattice.successiveMin L B i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ConvexBody.gauge_euclideanUnitBall, hbg i]

end MinkowskiSecondHermite

/-! ## General-Rank Discrete Sublattices in Euclidean Space -/

section SublatticeVolumeAndMinima

/-- Auxiliary real span $F(L) = \mathrm{span}_{\mathbb{R}}(L) \subseteq \mathbb{R}^m$ of a
`ℤ`-submodule `L` of `EuclideanSpace ℝ (Fin m)`. -/
private abbrev realSpanSubmodule {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))

/-- Auxiliary restriction of a `ℤ`-submodule `L` to its own real span `realSpanSubmodule L`,
realized via `ZLattice.comap ℝ L (realSpanSubmodule L).subtype`. -/
private noncomputable abbrev spanLattice {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℤ (realSpanSubmodule L) :=
  ZLattice.comap ℝ L (realSpanSubmodule L).subtype

private lemma discreteTopology_spanLattice {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    DiscreteTopology (spanLattice L) :=
  ZLattice.comap_discreteTopology ℝ L continuous_subtypeVal (realSpanSubmodule L).injective_subtype

private lemma isZLattice_spanLattice {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    IsZLattice ℝ (spanLattice L) :=
  have := discreteTopology_spanLattice L
  { span_top := by
      change Submodule.span ℝ
        ((Subtype.val : realSpanSubmodule L → EuclideanSpace ℝ (Fin m)) ⁻¹'
          (L : Set (EuclideanSpace ℝ (Fin m)))) = ⊤
      exact Submodule.span_span_coe_preimage }

/-- Auxiliary `ℤ`-linear equivalence between `L` and `spanLattice L`. -/
private noncomputable def equivSpanLattice {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : L ≃ₗ[ℤ] spanLattice L where
  toFun x := ⟨⟨x.val, Submodule.subset_span x.property⟩, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma coe_equivSpanLattice {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (x : L) :
    ((equivSpanLattice L x : realSpanSubmodule L) : EuclideanSpace ℝ (Fin m)) = (x : _) :=
  rfl

private lemma coe_equivSpanLattice_symm {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (y : spanLattice L) :
    (equivSpanLattice L).symm y = ⟨(y.val : EuclideanSpace ℝ (Fin m)), y.property⟩ :=
  rfl

private lemma finrank_realSpanSubmodule {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] : finrank ℝ (realSpanSubmodule L) = finrank ℤ L := by
  have : DiscreteTopology (spanLattice L) := discreteTopology_spanLattice L
  have : IsZLattice ℝ (spanLattice L) := isZLattice_spanLattice L
  rw [← ZLattice.rank ℝ (spanLattice L)]
  exact (equivSpanLattice L).symm.finrank_eq

/-- Auxiliary isometric equivalence between `realSpanSubmodule L` and
`EuclideanSpace ℝ (Fin (finrank ℤ L))` built from an orthonormal basis of `realSpanSubmodule L`. -/
private noncomputable def realSpanOrthonormalEquiv {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    realSpanSubmodule L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℤ L)) :=
  ((stdOrthonormalBasis ℝ (realSpanSubmodule L)).reindex
    (finCongr (finrank_realSpanSubmodule L))).repr

/-- Auxiliary full-rank lattice in `EuclideanSpace ℝ (Fin (finrank ℤ L))` isometric to `L`. -/
private noncomputable abbrev euclideanModelLattice {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    Submodule ℤ (EuclideanSpace ℝ (Fin (finrank ℤ L))) :=
  ZLattice.comap ℝ (spanLattice L)
    (realSpanOrthonormalEquiv L).symm.toContinuousLinearEquiv.toLinearMap

private lemma discreteTopology_euclideanModelLattice {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    DiscreteTopology (euclideanModelLattice L) := by
  have : DiscreteTopology (spanLattice L) := discreteTopology_spanLattice L
  infer_instance

private lemma isZLattice_euclideanModelLattice {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    IsZLattice ℝ (euclideanModelLattice L) := by
  have : DiscreteTopology (spanLattice L) := discreteTopology_spanLattice L
  have : IsZLattice ℝ (spanLattice L) := isZLattice_spanLattice L
  infer_instance

private lemma covolume_euclideanModelLattice {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    ZLattice.covolume (euclideanModelLattice L) volume =
      ZLattice.covolume (spanLattice L) volume := by
  have : DiscreteTopology (spanLattice L) := discreteTopology_spanLattice L
  have : IsZLattice ℝ (spanLattice L) := isZLattice_spanLattice L
  unfold euclideanModelLattice
  exact ZLattice.covolume_comap (spanLattice L) volume volume
    (e := (realSpanOrthonormalEquiv L).symm.toContinuousLinearEquiv)
    (realSpanOrthonormalEquiv L).symm.measurePreserving

/-- **Determinant volume of a discrete Euclidean sublattice** $\det(L) = \mathrm{vol}(L)$:
defined as the covolume of `L` inside its real span $\mathrm{span}_{\mathbb{R}}(L)$ with respect to
the induced inner-product Haar measure (equivalently via an orthonormal basis of
$\mathrm{span}_{\mathbb{R}}(L)$). For rank `0` (`L = ⊥`), this equals `1`. -/
noncomputable def sublatticeCovolume {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ZLattice.covolume (ZLattice.comap ℝ L
    (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).subtype) volume

/-- Definitional unfolding of `ZLattice.sublatticeCovolume`. -/
theorem sublatticeCovolume_def {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    sublatticeCovolume L =
      ZLattice.covolume (ZLattice.comap ℝ L
        (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).subtype) volume := (rfl)

private lemma sublatticeCovolume_eq_covolume_model {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    sublatticeCovolume L = ZLattice.covolume (euclideanModelLattice L) volume :=
  (covolume_euclideanModelLattice L).symm

/-- `ZLattice.sublatticeCovolume L` is strictly positive for any discrete sublattice `L` in
`EuclideanSpace ℝ (Fin m)`. -/
theorem sublatticeCovolume_pos {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] : 0 < sublatticeCovolume L := by
  have : DiscreteTopology (spanLattice L) := discreteTopology_spanLattice L
  have : IsZLattice ℝ (spanLattice L) := isZLattice_spanLattice L
  exact ZLattice.covolume_pos (spanLattice L) volume

/-- **Gram-determinant formula for `ZLattice.sublatticeCovolume`**: for any discrete sublattice `L`
in `EuclideanSpace ℝ (Fin m)` and any `ℤ`-basis `b : Basis ι ℤ L` indexed by a finite type `ι`
(in particular `ι = Fin n` when `finrank ℤ L = n`),
`sublatticeCovolume L = √(Matrix.gram ℝ (fun i ↦ (b i : EuclideanSpace ℝ (Fin m)))).det`,
independent of the choice of `ℤ`-basis `b`. -/
theorem sublatticeCovolume_eq_sqrt_det_gram {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    sublatticeCovolume L =
      Real.sqrt (Matrix.gram ℝ (fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m)))).det := by
  have : DiscreteTopology (spanLattice L) := discreteTopology_spanLattice L
  have : IsZLattice ℝ (spanLattice L) := isZLattice_spanLattice L
  let b' : Basis ι ℤ (spanLattice L) := b.map (equivSpanLattice L)
  have hsq : sublatticeCovolume L ^ 2 =
      (Matrix.gram ℝ (fun i : ι ↦ (b' i : realSpanSubmodule L))).det :=
    ZLattice.covolume_sq_eq_det_gram (spanLattice L) b'
  have hgram : Matrix.gram ℝ (fun i : ι ↦ (b' i : realSpanSubmodule L)) =
      Matrix.gram ℝ (fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m))) := by
    ext i j
    simp [Matrix.gram_apply, b', coe_equivSpanLattice]
  rw [hgram] at hsq
  rw [← hsq, Real.sqrt_sq (sublatticeCovolume_pos L).le]

/-- When `L` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin m)`, `sublatticeCovolume L`
coincides with the ambient covolume `ZLattice.covolume L volume`. -/
theorem sublatticeCovolume_eq_covolume {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    sublatticeCovolume L = ZLattice.covolume L volume := by
  classical
  let b := Free.chooseBasis ℤ L
  have hsq1 : sublatticeCovolume L ^ 2 =
      (Matrix.gram ℝ (fun i ↦ (b i : EuclideanSpace ℝ (Fin m)))).det := by
    rw [sublatticeCovolume_eq_sqrt_det_gram L b,
      Real.sq_sqrt (by rw [← ZLattice.covolume_sq_eq_det_gram L b]; positivity)]
  rw [← ZLattice.covolume_sq_eq_det_gram L b] at hsq1
  exact (pow_left_inj₀ (sublatticeCovolume_pos L).le (ZLattice.covolume_pos L volume).le
    two_ne_zero).mp hsq1

/-- **Hadamard's inequality for `ZLattice.sublatticeCovolume`**: for any discrete sublattice `L` in
`EuclideanSpace ℝ (Fin m)` and any `ℤ`-basis `b : Basis ι ℤ L`,
`sublatticeCovolume L ≤ ∏ i, ‖(b i : EuclideanSpace ℝ (Fin m))‖`. -/
theorem sublatticeCovolume_le_prod_norm {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) :
    sublatticeCovolume L ≤ ∏ i : ι, ‖(b i : EuclideanSpace ℝ (Fin m))‖ := by
  classical
  rw [sublatticeCovolume_eq_sqrt_det_gram L b]
  have hhad := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ)
    (fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m)))
  simp only [RCLike.re_to_real] at hhad
  rw [Finset.prod_pow] at hhad
  exact (Real.sqrt_le_sqrt hhad).trans_eq
    (Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))

/-- **Index scaling of `ZLattice.sublatticeCovolume` for same-rank discrete sublattices**: if
`L₁ ≤ L₂` are discrete sublattices in `EuclideanSpace ℝ (Fin m)` of equal `ℤ`-rank, then
`sublatticeCovolume L₁ = (Nat.card (L₂ ⧸ L₁.submoduleOf L₂) : ℝ) * sublatticeCovolume L₂`
(where `Nat.card (L₂ ⧸ L₁.submoduleOf L₂) = L₁.toAddSubgroup.relIndex L₂.toAddSubgroup`). -/
theorem sublatticeCovolume_eq_mul_of_le_same_rank {m : ℕ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hle : L₁ ≤ L₂) (hrank : finrank ℤ L₁ = finrank ℤ L₂) :
    sublatticeCovolume L₁ =
      (Nat.card (L₂ ⧸ L₁.submoduleOf L₂) : ℝ) * sublatticeCovolume L₂ := by
  have hspan_le : realSpanSubmodule L₁ ≤ realSpanSubmodule L₂ :=
    Submodule.span_mono hle
  have hspan_eq : realSpanSubmodule L₁ = realSpanSubmodule L₂ :=
    Submodule.eq_of_le_of_finrank_eq hspan_le <| by
      rw [finrank_realSpanSubmodule L₁, finrank_realSpanSubmodule L₂, hrank]
  set F := realSpanSubmodule L₂
  let M₁ : Submodule ℤ F := ZLattice.comap ℝ L₁ F.subtype
  let M₂ : Submodule ℤ F := spanLattice L₂
  have : DiscreteTopology M₁ :=
    ZLattice.comap_discreteTopology ℝ L₁ continuous_subtypeVal F.injective_subtype
  have : DiscreteTopology M₂ := discreteTopology_spanLattice L₂
  have : IsZLattice ℝ M₂ := isZLattice_spanLattice L₂
  have : IsZLattice ℝ M₁ := ⟨by
    apply eq_top_iff.mpr
    intro x _
    have hx : (x : EuclideanSpace ℝ (Fin m)) ∈ realSpanSubmodule L₁ := hspan_eq.symm ▸ x.property
    have hmap : Submodule.map F.subtype (Submodule.span ℝ (M₁ : Set F)) =
        realSpanSubmodule L₁ := by
      rw [Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.subtype_apply]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy,
        fun hz ↦ ⟨⟨z, hspan_le (Submodule.subset_span hz)⟩, hz, rfl⟩⟩
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
    exact (F.injective_subtype hyx) ▸ hy⟩
  have hM₁_vol : sublatticeCovolume L₁ = ZLattice.covolume M₁ volume := by
    classical
    let e₁ : L₁ ≃ₗ[ℤ] M₁ :=
      { toFun := fun x ↦ ⟨⟨x.val, hspan_le (Submodule.subset_span x.property)⟩, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨y.val.val, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have he₁_coe (x : L₁) : ((e₁ x : F) : EuclideanSpace ℝ (Fin m)) = (x : _) := rfl
    let b := Free.chooseBasis ℤ L₁
    have hg : Matrix.gram ℝ (fun i ↦ ((b.map e₁) i : F)) =
        Matrix.gram ℝ (fun i ↦ (b i : EuclideanSpace ℝ (Fin m))) := by
      ext i j
      simp [Matrix.gram_apply, he₁_coe]
    have hdet := ZLattice.covolume_sq_eq_det_gram M₁ (b.map e₁)
    rw [hg] at hdet
    have hsq1 : sublatticeCovolume L₁ ^ 2 =
        (Matrix.gram ℝ (fun i ↦ (b i : EuclideanSpace ℝ (Fin m)))).det := by
      rw [sublatticeCovolume_eq_sqrt_det_gram L₁ b, Real.sq_sqrt (by rw [← hdet]; positivity)]
    exact (pow_left_inj₀ (sublatticeCovolume_pos L₁).le (ZLattice.covolume_pos M₁ volume).le
      two_ne_zero).mp (hsq1.trans hdet.symm)
  have hM_le : M₁ ≤ M₂ := fun x hx ↦ hle hx
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' M₁ M₂ hM_le
  have hrel : M₁.toAddSubgroup.relIndex M₂.toAddSubgroup =
      Nat.card (L₂ ⧸ L₁.submoduleOf L₂) := by
    let e₂ : L₂ ≃ₗ[ℤ] M₂ := equivSpanLattice L₂
    have heq : Submodule.map e₂.toLinearMap (L₁.submoduleOf L₂) = M₁.submoduleOf M₂ := by
      ext y
      simp only [Submodule.mem_map, submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        refine ⟨e₂.symm y, ?_, e₂.apply_symm_apply y⟩
        rw [coe_equivSpanLattice_symm]
        exact hy
    exact (Nat.card_congr (Submodule.Quotient.equiv _ _ e₂ heq).toEquiv).symm
  have hM₂_vol : sublatticeCovolume L₂ = ZLattice.covolume M₂ volume := rfl
  rw [hM₁_vol, hM₂_vol, ← div_eq_iff (ZLattice.covolume_pos M₂ volume).ne', hdiv, hrel]

/-- **Antitonicity of `ZLattice.sublatticeCovolume` among same-rank discrete sublattices**: if
`L₁ ≤ L₂` are discrete sublattices in `EuclideanSpace ℝ (Fin m)` with
`finrank ℤ L₁ = finrank ℤ L₂`, then `sublatticeCovolume L₂ ≤ sublatticeCovolume L₁`. -/
theorem sublatticeCovolume_le_of_le_same_rank {m : ℕ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hle : L₁ ≤ L₂) (hrank : finrank ℤ L₁ = finrank ℤ L₂) :
    sublatticeCovolume L₂ ≤ sublatticeCovolume L₁ := by
  have heq := sublatticeCovolume_eq_mul_of_le_same_rank hle hrank
  have hpos1 : 0 < sublatticeCovolume L₁ := sublatticeCovolume_pos L₁
  have hpos2 : 0 < sublatticeCovolume L₂ := sublatticeCovolume_pos L₂
  have hcard_pos : 0 < Nat.card (L₂ ⧸ L₁.submoduleOf L₂) := by
    by_contra h0
    have hz : Nat.card (L₂ ⧸ L₁.submoduleOf L₂) = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at heq
    linarith
  have h1 : (1 : ℝ) ≤ (Nat.card (L₂ ⧸ L₁.submoduleOf L₂) : ℝ) := by
    exact_mod_cast hcard_pos
  calc sublatticeCovolume L₂ = 1 * sublatticeCovolume L₂ := (one_mul _).symm
    _ ≤ (Nat.card (L₂ ⧸ L₁.submoduleOf L₂) : ℝ) * sublatticeCovolume L₂ :=
        mul_le_mul_of_nonneg_right h1 hpos2.le
    _ = sublatticeCovolume L₁ := heq.symm

/-- **Euclidean successive minima of a general-rank discrete sublattice**
`L : Submodule ℤ (EuclideanSpace ℝ (Fin m))`: for `i : Fin (finrank ℤ L)`, the `(i : ℕ)`-th
successive minimum of `Metric.closedBall 0 1` with respect to `L`. -/
noncomputable def sublatticeSuccessiveMin {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (i : Fin (finrank ℤ L)) : ℝ :=
  (MeasureTheory.successiveMin L (Metric.closedBall 0 1) i : ℝ)

/-- Definitional unfolding of `ZLattice.sublatticeSuccessiveMin`. -/
theorem sublatticeSuccessiveMin_def {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (i : Fin (finrank ℤ L)) :
    sublatticeSuccessiveMin L i =
      (MeasureTheory.successiveMin L (Metric.closedBall 0 1) i : ℝ) := (rfl)

/-- Auxiliary lemma: `Set.finrank ℝ ((r • closedBall 0 1) ∩ L)` in the ambient space equals
`Set.finrank ℝ ((r • closedBall 0 1) ∩ spanLattice L)` inside `realSpanSubmodule L`. -/
private lemma setFinrank_smul_closedBall_inter_eq {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (r : NNReal) :
    Set.finrank ℝ (r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ∩ L) =
      Set.finrank ℝ (r • Metric.closedBall (0 : realSpanSubmodule L) 1 ∩ spanLattice L) := by
  set F := realSpanSubmodule L
  set S_E : Set (EuclideanSpace ℝ (Fin m)) :=
    r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ∩ L
  set S_F : Set F := r • Metric.closedBall (0 : F) 1 ∩ spanLattice L
  have himg : F.subtype '' S_F = S_E := by
    ext x
    simp only [Set.mem_image, S_F, S_E, Set.mem_inter_iff, SetLike.mem_coe,
      Submodule.subtype_apply, NNReal.smul_def]
    constructor
    · rintro ⟨⟨y, hyF⟩, ⟨⟨u, huB, huy⟩, hyL⟩, rfl⟩
      have huy' : (r : ℝ) • u = ⟨y, hyF⟩ := huy
      refine ⟨⟨(u : EuclideanSpace ℝ (Fin m)), ?_, congrArg Subtype.val huy'⟩, hyL⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖u‖ ≤ 1
      simpa only [Metric.mem_closedBall, dist_zero_right] using huB
    · rintro ⟨⟨u, huB, hux⟩, hxL⟩
      have hux' : (r : ℝ) • u = x := hux
      have hxF : x ∈ F := Submodule.subset_span hxL
      refine ⟨⟨x, hxF⟩, ⟨?_, hxL⟩, rfl⟩
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (r : ℝ) from r.val_nonneg) with hr0 | hr_pos
      · rw [← hr0, zero_smul] at hux'
        exact ⟨0, Metric.mem_closedBall_self zero_le_one, Subtype.ext (by simp [← hux'])⟩
      · have huF : u ∈ F := by
          have : u = (r : ℝ)⁻¹ • x := by rw [← hux', inv_smul_smul₀ hr_pos.ne']
          rw [this]
          exact F.smul_mem _ hxF
        refine ⟨⟨u, huF⟩, ?_, Subtype.ext hux'⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖u‖ ≤ 1
        simpa only [Metric.mem_closedBall, dist_zero_right] using huB
  rw [Set.finrank, Set.finrank, ← himg, ← Submodule.map_span,
    Submodule.finrank_map_subtype_eq]

/-- **Equivalence between `sublatticeSuccessiveMin` in the ambient space and
`ZLattice.successiveMin` inside the real span $\mathrm{span}_{\mathbb{R}}(L)$**: for any
`ℤ`-submodule `L` in `EuclideanSpace ℝ (Fin m)` and `i : Fin (finrank ℤ L)` with matching index `j`,
`sublatticeSuccessiveMin L i` equals `ZLattice.successiveMin` of `L` restricted to
`span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))` with respect to
`ConvexBody.closedUnitBall (span ℝ (L : Set (EuclideanSpace ℝ (Fin m))))`. -/
theorem sublatticeSuccessiveMin_eq_span_successiveMin {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (i : Fin (finrank ℤ L))
    {j : Fin (finrank ℝ (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))))}
    (hij : (i : ℕ) = j) :
    sublatticeSuccessiveMin L i =
      ZLattice.successiveMin
        (ZLattice.comap ℝ L (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).subtype)
        (ConvexBody.closedUnitBall (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m))))) j := by
  have heq : MeasureTheory.successiveMin L (Metric.closedBall 0 1) i =
      MeasureTheory.successiveMin (spanLattice L)
        (ConvexBody.closedUnitBall (realSpanSubmodule L)) j := by
    rw [MeasureTheory.successiveMin_def, MeasureTheory.successiveMin_def, hij,
      ConvexBody.coe_closedUnitBall]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, setFinrank_smul_closedBall_inter_eq]
  rw [sublatticeSuccessiveMin_def, heq]
  exact MeasureTheory.coe_successiveMin (spanLattice L)
    (ConvexBody.closedUnitBall (realSpanSubmodule L)) j

private lemma sublatticeSuccessiveMin_eq_model {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L]
    (i₀ : Fin (finrank ℤ L)) :
    sublatticeSuccessiveMin L i₀ =
      ZLattice.successiveMin (euclideanModelLattice L)
        (ConvexBody.euclideanUnitBall (finrank ℤ L))
        ⟨i₀.val, by rw [finrank_euclideanSpace_fin]; exact i₀.isLt⟩ := by
  let jSpan : Fin (finrank ℝ (realSpanSubmodule L)) :=
    ⟨i₀.val, by rw [finrank_realSpanSubmodule]; exact i₀.isLt⟩
  rw [sublatticeSuccessiveMin_eq_span_successiveMin L i₀ (j := jSpan) rfl]
  let e : EuclideanSpace ℝ (Fin (finrank ℤ L)) ≃L[ℝ] realSpanSubmodule L :=
    (realSpanOrthonormalEquiv L).symm.toContinuousLinearEquiv
  have hK_map : (ConvexBody.closedUnitBall (realSpanSubmodule L)).map
      (e.symm : realSpanSubmodule L →L[ℝ] _) = ConvexBody.euclideanUnitBall (finrank ℤ L) := by
    refine SetLike.coe_injective ?_
    ext x
    rw [ConvexBody.coe_map, Set.mem_image, SetLike.mem_coe, ConvexBody.mem_euclideanUnitBall]
    simp only [ConvexBody.coe_closedUnitBall, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_eq : (e.symm : realSpanSubmodule L →L[ℝ] _) y = (realSpanOrthonormalEquiv L) y := rfl
      rw [hy_eq, (realSpanOrthonormalEquiv L).norm_map]
      exact hy
    · intro hx
      refine ⟨(realSpanOrthonormalEquiv L).symm x, ?_,
        (realSpanOrthonormalEquiv L).apply_symm_apply x⟩
      rwa [(realSpanOrthonormalEquiv L).symm.norm_map]
  have hcomap := ZLattice.successiveMin_comap (spanLattice L)
    (ConvexBody.closedUnitBall (realSpanSubmodule L)) e
    (i := jSpan) (j := ⟨i₀.val, by rw [finrank_euclideanSpace_fin]; exact i₀.isLt⟩) rfl
  rw [hK_map] at hcomap
  exact hcomap.symm

/-- For any `ℤ`-submodule `L` in `EuclideanSpace ℝ (Fin m)` and matching indices `i` and `j`,
`sublatticeSuccessiveMin L i` coincides with
`ZLattice.successiveMin L (ConvexBody.euclideanUnitBall m) j`. -/
theorem sublatticeSuccessiveMin_eq_successiveMin {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (i : Fin (finrank ℤ L)) {j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))}
    (hij : (i : ℕ) = j) :
    sublatticeSuccessiveMin L i =
      ZLattice.successiveMin L (ConvexBody.euclideanUnitBall m) j := by
  rw [sublatticeSuccessiveMin_def, hij, ← ConvexBody.coe_euclideanUnitBall m]
  exact MeasureTheory.coe_successiveMin L (ConvexBody.euclideanUnitBall m) j

/-- Every Euclidean successive minimum of a discrete sublattice `L` is strictly positive. -/
theorem sublatticeSuccessiveMin_pos {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] (i : Fin (finrank ℤ L)) :
    0 < sublatticeSuccessiveMin L i := by
  have : DiscreteTopology (euclideanModelLattice L) := discreteTopology_euclideanModelLattice L
  have : IsZLattice ℝ (euclideanModelLattice L) := isZLattice_euclideanModelLattice L
  rw [sublatticeSuccessiveMin_eq_model L i]
  exact ZLattice.successiveMin_pos (euclideanModelLattice L)
    (ConvexBody.zero_mem_interior_euclideanUnitBall _) _

/-- The Euclidean successive minima `sublatticeSuccessiveMin L` are nondecreasing in the index. -/
theorem monotone_sublatticeSuccessiveMin {m : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] : Monotone (sublatticeSuccessiveMin L) := by
  have : DiscreteTopology (euclideanModelLattice L) := discreteTopology_euclideanModelLattice L
  have : IsZLattice ℝ (euclideanModelLattice L) := isZLattice_euclideanModelLattice L
  intro i j hij
  rw [sublatticeSuccessiveMin_eq_model L i, sublatticeSuccessiveMin_eq_model L j]
  exact ZLattice.monotone_successiveMin (euclideanModelLattice L)
    (ConvexBody.zero_mem_interior_euclideanUnitBall _) (Fin.mk_le_mk.mpr hij)

/-- **Simultaneous attainment of `ZLattice.sublatticeSuccessiveMin`**: for any discrete sublattice
`L` in `EuclideanSpace ℝ (Fin m)`, there exist `finrank ℤ L` `ℝ`-linearly independent vectors in `L`
whose norms equal the successive minima `sublatticeSuccessiveMin L i`. -/
theorem exists_linearIndependent_norm_eq_sublatticeSuccessiveMin {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    ∃ a : Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin m),
      LinearIndependent ℝ a ∧ ∀ i, a i ∈ L ∧ ‖a i‖ = sublatticeSuccessiveMin L i := by
  have : DiscreteTopology (spanLattice L) := discreteTopology_spanLattice L
  have : IsZLattice ℝ (spanLattice L) := isZLattice_spanLattice L
  set F := realSpanSubmodule L
  set K_F := ConvexBody.closedUnitBall F
  have h0K : (0 : F) ∈ interior (K_F : Set F) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  obtain ⟨a₀, ha₀_li, ha₀⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin (spanLattice L) h0K
  let σ : Fin (finrank ℤ L) ≃ Fin (finrank ℝ F) := finCongr (finrank_realSpanSubmodule L).symm
  refine ⟨fun i ↦ (a₀ (σ i) : EuclideanSpace ℝ (Fin m)),
    (ha₀_li.comp σ σ.injective).map' F.subtype F.ker_subtype, fun i ↦ ⟨(ha₀ (σ i)).1, ?_⟩⟩
  rw [sublatticeSuccessiveMin_eq_span_successiveMin L i (j := σ i) rfl, ← (ha₀ (σ i)).2,
    ConvexBody.coe_closedUnitBall, gauge_closedBall zero_le_one, div_one]
  rfl

/-- **Threshold upper bound on `ZLattice.sublatticeSuccessiveMin`**: if `i + 1` `ℝ`-linearly
independent vectors in `L` all have Euclidean norm at most `t`, then
`sublatticeSuccessiveMin L i ≤ t`. -/
theorem sublatticeSuccessiveMin_le_of_linearIndependent {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L]
    (i : Fin (finrank ℤ L)) {t : ℝ} {v : Fin (i.val + 1) → EuclideanSpace ℝ (Fin m)}
    (hv_li : LinearIndependent ℝ v) (hvL : ∀ j, v j ∈ L) (hvt : ∀ j, ‖v j‖ ≤ t) :
    sublatticeSuccessiveMin L i ≤ t := by
  have ht0 : 0 ≤ t := (norm_nonneg (v 0)).trans (hvt 0)
  set F := realSpanSubmodule L
  set K_F := ConvexBody.closedUnitBall F
  let jSpan : Fin (finrank ℝ F) := ⟨i.val, by rw [finrank_realSpanSubmodule]; exact i.isLt⟩
  rw [sublatticeSuccessiveMin_eq_span_successiveMin L i (j := jSpan) rfl]
  let w : Fin (jSpan.val + 1) → F := fun j ↦ ⟨v j, Submodule.subset_span (hvL j)⟩
  have hw_li : LinearIndependent ℝ w := by
    rw [← F.subtype.linearIndependent_iff F.ker_subtype]
    exact hv_li
  have hwL (j : Fin (jSpan.val + 1)) : w j ∈ spanLattice L := hvL j
  have hwK (j : Fin (jSpan.val + 1)) : w j ∈ t • (K_F : Set F) :=
    (ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall
      ConvexBody.coe_closedUnitBall ht0).mpr (hvt j)
  exact ZLattice.successiveMin_le ht0 hw_li hwL hwK

/-- **Antitonicity of `ZLattice.sublatticeSuccessiveMin` in the sublattice**: if `L₁ ≤ L₂` are
discrete sublattices in `EuclideanSpace ℝ (Fin m)`, then `finrank ℤ L₁ ≤ finrank ℤ L₂` and
`sublatticeSuccessiveMin L₂ ⟨i, hi₂⟩ ≤ sublatticeSuccessiveMin L₁ i` for every
`i : Fin (finrank ℤ L₁)`. -/
theorem sublatticeSuccessiveMin_le_of_le {m : ℕ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hle : L₁ ≤ L₂) (i : Fin (finrank ℤ L₁))
    (hi₂ : i.val < finrank ℤ L₂ :=
      i.isLt.trans_le (by
        rw [← finrank_realSpanSubmodule L₁, ← finrank_realSpanSubmodule L₂]
        exact Submodule.finrank_mono (Submodule.span_mono hle))) :
    sublatticeSuccessiveMin L₂ ⟨i.val, hi₂⟩ ≤ sublatticeSuccessiveMin L₁ i := by
  obtain ⟨a, ha_li, ha⟩ := exists_linearIndependent_norm_eq_sublatticeSuccessiveMin L₁
  let f_idx : Fin (i.val + 1) → Fin (finrank ℤ L₁) := Fin.castLE i.isLt
  let v : Fin (i.val + 1) → EuclideanSpace ℝ (Fin m) := a ∘ f_idx
  have hv_li : LinearIndependent ℝ v := ha_li.comp f_idx (Fin.castLE_injective i.isLt)
  refine sublatticeSuccessiveMin_le_of_linearIndependent L₂ ⟨i.val, hi₂⟩ hv_li
    (fun j ↦ hle (ha _).1) fun j ↦ ?_
  change ‖a (f_idx j)‖ ≤ sublatticeSuccessiveMin L₁ i
  rw [(ha _).2]
  exact monotone_sublatticeSuccessiveMin L₁ (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.isLt))

/-- Every nonzero vector `x ∈ L` of a discrete sublattice `L` has Euclidean norm at least the first
successive minimum `sublatticeSuccessiveMin L ⟨0, hpos⟩`. -/
theorem sublatticeSuccessiveMin_zero_le_norm {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L]
    {x : EuclideanSpace ℝ (Fin m)} (hxL : x ∈ L) (hx0 : x ≠ 0)
    (hpos : 0 < finrank ℤ L :=
      have : DiscreteTopology (ZLattice.comap ℝ L
          (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).subtype) :=
        ZLattice.comap_discreteTopology ℝ L continuous_subtypeVal
          (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).injective_subtype
      have : IsZLattice ℝ (ZLattice.comap ℝ L
          (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).subtype) :=
        ⟨Submodule.span_span_coe_preimage⟩
      ((Module.finrank_pos_iff (R := ℝ)
          (M := Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m))))).mpr
          ⟨⟨⟨x, Submodule.subset_span hxL⟩, 0,
            fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩).trans_eq
          ((ZLattice.rank ℝ (ZLattice.comap ℝ L (Submodule.span ℝ
            (L : Set (EuclideanSpace ℝ (Fin m)))).subtype)).symm.trans
            (LinearEquiv.finrank_eq
              ({ toFun := fun y ↦ ⟨y.val.val, y.property⟩
                 map_add' := fun _ _ ↦ rfl
                 map_smul' := fun _ _ ↦ rfl
                 invFun := fun y ↦ ⟨⟨y.val, Submodule.subset_span y.property⟩, y.property⟩
                 left_inv := fun _ ↦ rfl
                 right_inv := fun _ ↦ rfl } :
                ZLattice.comap ℝ L
                  (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).subtype ≃ₗ[ℤ] L)))) :
    sublatticeSuccessiveMin L ⟨0, hpos⟩ ≤ ‖x‖ := by
  have hx_li : LinearIndependent ℝ (fun _ : Fin 1 ↦ x) := .of_subsingleton 0 hx0
  exact sublatticeSuccessiveMin_le_of_linearIndependent L ⟨0, hpos⟩ hx_li
    (fun _ ↦ hxL) (fun _ ↦ le_rfl)

private lemma prod_sublatticeSuccessiveMin_eq_model {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    ∏ i : Fin (finrank ℤ L), sublatticeSuccessiveMin L i =
      ∏ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℤ L)))),
        ZLattice.successiveMin (euclideanModelLattice L)
          (ConvexBody.euclideanUnitBall (finrank ℤ L)) i := by
  let σ : Fin (finrank ℤ L) ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℤ L)))) :=
    finCongr finrank_euclideanSpace_fin.symm
  rw [← Equiv.prod_comp σ]
  exact Finset.prod_congr rfl fun i _ ↦ sublatticeSuccessiveMin_eq_model L i

/-- **Minkowski's second theorem with Hermite's constant for general-rank discrete sublattices**:
for any discrete sublattice `L` in `EuclideanSpace ℝ (Fin m)` of `ℤ`-rank `n = finrank ℤ L`,
$\prod_{i=0}^{n-1} \lambda_i(L) \le \gamma_n^{n/2} \cdot \mathrm{sublatticeCovolume}(L)$. -/
theorem prod_sublatticeSuccessiveMin_le_hermiteConstant {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    ∏ i : Fin (finrank ℤ L), sublatticeSuccessiveMin L i ≤
      (hermiteConstant (finrank ℤ L)) ^ ((finrank ℤ L : ℝ) / 2) * sublatticeCovolume L := by
  have : DiscreteTopology (euclideanModelLattice L) := discreteTopology_euclideanModelLattice L
  have : IsZLattice ℝ (euclideanModelLattice L) := isZLattice_euclideanModelLattice L
  rw [prod_sublatticeSuccessiveMin_eq_model L, sublatticeCovolume_eq_covolume_model L]
  exact prod_successiveMin_euclideanUnitBall_le_hermiteConstant (euclideanModelLattice L)

/-- **Prefix Minkowski's second theorem with Hermite's constant for general-rank discrete
sublattices**: for any discrete sublattice `L` in `EuclideanSpace ℝ (Fin m)` and
`1 ≤ r ≤ finrank ℤ L`,
$(\prod_{i=0}^{r-1} \lambda_i(L))^{1/r}
  \le \sqrt{\gamma_n} \cdot \mathrm{sublatticeCovolume}(L)^{1/n}$
where `n = finrank ℤ L`. -/
theorem prod_prefix_sublatticeSuccessiveMin_le_hermiteConstant {m r : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L]
    (hr1 : 1 ≤ r) (hrn : r ≤ finrank ℤ L) :
    (∏ i : Fin r, sublatticeSuccessiveMin L (Fin.castLE hrn i)) ^ ((1 : ℝ) / r) ≤
      Real.sqrt (hermiteConstant (finrank ℤ L)) *
        (sublatticeCovolume L) ^ ((1 : ℝ) / finrank ℤ L) := by
  have : DiscreteTopology (euclideanModelLattice L) := discreteTopology_euclideanModelLattice L
  have : IsZLattice ℝ (euclideanModelLattice L) := isZLattice_euclideanModelLattice L
  have hrn' : r ≤ finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℤ L))) := by
    rwa [finrank_euclideanSpace_fin]
  have hprod : ∏ i : Fin r, sublatticeSuccessiveMin L (Fin.castLE hrn i) =
      ∏ i : Fin r, ZLattice.successiveMin (euclideanModelLattice L)
        (ConvexBody.euclideanUnitBall (finrank ℤ L)) (Fin.castLE hrn' i) :=
    Finset.prod_congr rfl fun i _ ↦ sublatticeSuccessiveMin_eq_model L (Fin.castLE hrn i)
  rw [hprod, sublatticeCovolume_eq_covolume_model L]
  exact prod_prefix_successiveMin_euclideanUnitBall_le_hermiteConstant
    (euclideanModelLattice L) hr1 hrn'

/-- **Lower bound on product of sublattice successive minima via Hadamard's inequality**:
for any discrete sublattice `L` in `EuclideanSpace ℝ (Fin m)`,
`sublatticeCovolume L ≤ ∏ i : Fin (finrank ℤ L), sublatticeSuccessiveMin L i`. -/
theorem sublatticeCovolume_le_prod_sublatticeSuccessiveMin {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    sublatticeCovolume L ≤ ∏ i : Fin (finrank ℤ L), sublatticeSuccessiveMin L i := by
  have : DiscreteTopology (euclideanModelLattice L) := discreteTopology_euclideanModelLattice L
  have : IsZLattice ℝ (euclideanModelLattice L) := isZLattice_euclideanModelLattice L
  rw [prod_sublatticeSuccessiveMin_eq_model L, sublatticeCovolume_eq_covolume_model L]
  exact covolume_le_prod_successiveMin_euclideanUnitBall (euclideanModelLattice L)

end SublatticeVolumeAndMinima

end ZLattice
