module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import TauCeti.Analysis.Convex.Body

import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Babai-Reduced Lattice Bases and Successive-Minima Coordinate Bounds

Babai nearest-plane prefix reduction applied to triangular lattice bases adapted to a linearly
independent lattice family in a finite-dimensional real inner product space, together with
Hadamard/covolume coordinate bounds via Minkowski's second theorem.

All theorems are proved under standard Lean axioms.

## Main declarations

- `ZLattice.exists_basis_norm_sq_le_add_quarter_sum_of_linearIndependent`: for any discrete
  `ℤ`-submodule `L` and `ℝ`-linearly independent family `a : Fin (finrank ℝ E) → E` in `L`,
  there exists a `ℤ`-basis `b` of `L` with `‖gsoVec (fun k ↦ (b k : E)) i‖ ≤ ‖a i‖` and
  `‖(b i : E)‖ ^ 2 ≤ ‖a i‖ ^ 2 + ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * ‖a j‖ ^ 2`.
- `ZLattice.exists_basis_norm_sq_le_add_quarter_sum_successiveMin`: specialization to a family
  attaining the Euclidean successive minima `successiveMin L (ConvexBody.closedUnitBall E) i`.
- `ZLattice.exists_basis_norm_le_sqrt_mul_successiveMin`: Euclidean-norm bound
  `‖(b i : E)‖ ≤ √(finrank ℝ E) * successiveMin L (ConvexBody.closedUnitBall E) i`.
- `ZLattice.prod_successiveMin_euclideanUnitBall_le_sqrt_pow_mul_covolume`: Minkowski's second
  theorem for `ConvexBody.euclideanUnitBall d` gives
  `∏ i, successiveMin L (ConvexBody.euclideanUnitBall d) i ≤ (√d) ^ d * covolume L volume`.
- `ZLattice.exists_basis_euclideanSpace_prod_norm_le`: product-of-norms bound
  `∏ i, ‖(b i : E)‖ ≤ d ^ d * covolume L volume`.
- `ZLattice.abs_repr_mul_covolume_le_norm_mul_prod_erase`: Cramer–Hadamard bound
  `|b.repr x i| * covolume L volume ≤ ‖x‖ * ∏ j ∈ Finset.univ.erase i, ‖b j‖`.
- `ZLattice.exists_basis_euclideanSpace_repr_bound`: combined basis-length and coordinate bound
  `|b.repr x i| * ‖b i‖ ≤ d ^ d * ‖x‖` in `EuclideanSpace ℝ (Fin d)`.
-/

public section

open MeasureTheory Module Set Submodule
open scoped Matrix RealInnerProductSpace

namespace ZLattice

noncomputable section

/-! ## Gram–Schmidt Squared-Norm Expansions and Babai Prefix Rounding -/

section GSOAndBabaiPrefix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

private lemma norm_sq_sum_smul_gsoVec_finset (b : Fin d → E) (s : Finset (Fin d))
    (c : Fin d → ℝ) :
    ‖∑ k ∈ s, c k • gsoVec b k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 * ‖gsoVec b k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, ← mul_assoc, ← sq]
  · intro l _ hlk
    rw [gsoVec_orthogonal b hlk.symm, mul_zero, mul_zero]
  · intro hnot
    exact absurd hk hnot

private lemma sum_smul_eq_sum_gsoVec (b : Fin d → E) (x : Fin d → ℝ) :
    ∑ i : Fin d, x i • b i =
      ∑ i : Fin d, (x i + ∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i := by
  calc ∑ j : Fin d, x j • b j
      = ∑ j : Fin d, x j • (gsoVec b j + ∑ i ∈ Finset.Iio j, gsoMu b j i • gsoVec b i) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← eq_gsoVec_add_sum b j]
    _ = ∑ i : Fin d, x i • gsoVec b i +
          ∑ j : Fin d, ∑ i ∈ Finset.Iio j, (x j * gsoMu b j i) • gsoVec b i := by
        simp_rw [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    _ = ∑ i : Fin d, x i • gsoVec b i +
          ∑ i : Fin d, (∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i := by
        congr 1
        calc ∑ j : Fin d, ∑ i ∈ Finset.Iio j, (x j * gsoMu b j i) • gsoVec b i
            = ∑ j : Fin d, ∑ i : Fin d,
                if i < j then (x j * gsoMu b j i) • gsoVec b i else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.sum_filter]
                congr 1; ext i; simp
          _ = ∑ i : Fin d, ∑ j : Fin d,
                if i < j then (x j * gsoMu b j i) • gsoVec b i else 0 := Finset.sum_comm
          _ = ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (x j * gsoMu b j i) • gsoVec b i :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← Finset.sum_filter]
                congr 1; ext j; simp
          _ = ∑ i : Fin d, (∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul).symm
    _ = ∑ i : Fin d, (x i + ∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) • gsoVec b i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm

private lemma norm_sq_sum_smul_eq_sum_gsoVec (b : Fin d → E) (x : Fin d → ℝ) :
    ‖∑ i : Fin d, x i • b i‖ ^ 2 =
      ∑ i : Fin d, (x i + ∑ j ∈ Finset.Ioi i, x j * gsoMu b j i) ^ 2 * ‖gsoVec b i‖ ^ 2 := by
  rw [sum_smul_eq_sum_gsoVec b x, norm_sq_sum_smul_gsoVec_finset b Finset.univ]

private lemma norm_sq_sum_zsmul_eq_sum_gsoVec (b : Fin d → E) (z : Fin d → ℤ) :
    ‖∑ i : Fin d, z i • b i‖ ^ 2 =
      ∑ i : Fin d,
        ((z i : ℝ) + ∑ j ∈ Finset.Ioi i, (z j : ℝ) * gsoMu b j i) ^ 2 * ‖gsoVec b i‖ ^ 2 := by
  have hz : ∑ i : Fin d, z i • b i = ∑ i : Fin d, (z i : ℝ) • b i :=
    Finset.sum_congr rfl fun i _ ↦ (Int.cast_smul_eq_zsmul ℝ (z i) (b i)).symm
  rw [hz, norm_sq_sum_smul_eq_sum_gsoVec]

private lemma norm_sq_sum_Iic_zsmul_eq_sum_gsoVec (b : Fin d → E) (i : Fin d) (z : Fin d → ℤ) :
    ‖∑ j ∈ Finset.Iic i, z j • b j‖ ^ 2 =
      ∑ j ∈ Finset.Iic i,
        ((z j : ℝ) + ∑ k ∈ Finset.Ioc j i, (z k : ℝ) * gsoMu b k j) ^ 2 *
          ‖gsoVec b j‖ ^ 2 := by
  let z' : Fin d → ℤ := fun j ↦ if j ≤ i then z j else 0
  have hlhs : ∑ j ∈ Finset.Iic i, z j • b j = ∑ j : Fin d, z' j • b j := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [z', Finset.mem_Iic.mp hj]
    · intro j _ hj
      simp [z', Finset.mem_Iic.not.mp hj]
  rw [hlhs, norm_sq_sum_zsmul_eq_sum_gsoVec b z']
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Finset.mem_Iic.mp hj
    have hz'j : z' j = z j := ite_eq_left hji
    congr 2
    rw [hz'j]
    congr 1
    rw [← Finset.sum_subset (s₁ := Finset.Ioc j i) (s₂ := Finset.Ioi j)
      (fun k hk ↦ Finset.mem_Ioi.mpr (Finset.mem_Ioc.mp hk).1)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show z' k = z k from ite_eq_left (Finset.mem_Ioc.mp hk).2]
    · intro k hk₁ hk₂
      have hnot : ¬ k ≤ i := fun hle ↦ hk₂ (Finset.mem_Ioc.mpr ⟨Finset.mem_Ioi.mp hk₁, hle⟩)
      rw [show z' k = 0 from ite_eq_right hnot, Int.cast_zero, zero_mul]
  · intro j _ hj
    have hij : i < j := not_le.mp (Finset.mem_Iic.not.mp hj)
    have hz'j : z' j = 0 := ite_eq_right hij.not_ge
    have hsum0 : ∑ k ∈ Finset.Ioi j, (z' k : ℝ) * gsoMu b k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hik : i < k := hij.trans (Finset.mem_Ioi.mp hk)
        rw [show z' k = 0 from ite_eq_right hik.not_ge, Int.cast_zero, zero_mul]
    simp [hz'j, hsum0]

private lemma exists_int_prefix_gso_coeff_aux (b : Fin d → E) (i : Fin d) (m : ℕ)
    (hm : m ≤ i.val) :
    ∃ x : Fin d → ℤ,
      (∀ j : Fin d, i ≤ j → x j = 0) ∧
      (∀ j : Fin d, i.val - m ≤ j.val → j < i →
        |(x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j| ≤ 1 / 2) := by
  induction m with
  | zero =>
    exact ⟨0, fun _ _ ↦ rfl, fun j hj hji ↦ absurd (hj.trans_lt hji) (by omega)⟩
  | succ m ih =>
    obtain ⟨x, hx_ge, hx_mid⟩ := ih (Nat.le_of_succ_le hm)
    let j₀ : Fin d := ⟨i.val - (m + 1), by omega⟩
    have hj₀_lt : j₀ < i := by change i.val - (m + 1) < i.val; omega
    let t : ℝ := gsoMu b i j₀ + ∑ k ∈ Finset.Ioo j₀ i, (x k : ℝ) * gsoMu b k j₀
    let x' : Fin d → ℤ := Function.update x j₀ (-round t)
    refine ⟨x', fun j hij ↦ ?_, fun j hj hji ↦ ?_⟩
    · have hne : j ≠ j₀ := (hj₀_lt.trans_le hij).ne'
      simpa [x', hne] using hx_ge j hij
    · have hsum_eq : ∑ k ∈ Finset.Ioo j i, (x' k : ℝ) * gsoMu b k j =
          ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk_gt : j < k := (Finset.mem_Ioo.mp hk).1
          have hne : k ≠ j₀ :=
            Fin.ne_of_val_ne (by dsimp [j₀]; have : j.val < k.val := hk_gt; omega)
          simp [x', hne]
      rw [hsum_eq]
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        simp only [x', Function.update_self, Int.cast_neg]
        have heq : -(round t : ℝ) + gsoMu b i j₀ +
            ∑ k ∈ Finset.Ioo j₀ i, (x k : ℝ) * gsoMu b k j₀ = t - round t := by
          dsimp [t]; ring
        rw [heq]
        exact abs_sub_round t
      · have hj_val_ne : j.val ≠ i.val - (m + 1) := fun h ↦ hjj₀ (Fin.ext h)
        have hj' : i.val - m ≤ j.val := by omega
        simpa [x', hjj₀] using hx_mid j hj' hji

private lemma exists_int_prefix_gso_coeff_abs_le_half (b : Fin d → E) (i : Fin d) :
    ∃ x : Fin d → ℤ,
      (∀ j, i ≤ j → x j = 0) ∧
      (∀ j < i,
        |(x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j| ≤ 1 / 2) ∧
      ‖b i + ∑ j ∈ Finset.Iio i, x j • b j‖ ^ 2 ≤
        ‖gsoVec b i‖ ^ 2 + ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * ‖gsoVec b j‖ ^ 2 := by
  obtain ⟨x, hx_ge, hx_mid⟩ := exists_int_prefix_gso_coeff_aux b i i.val le_rfl
  have hx_le : ∀ j < i,
      |(x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j| ≤ 1 / 2 :=
    fun j hji ↦ hx_mid j (by omega) hji
  refine ⟨x, hx_ge, hx_le, ?_⟩
  let z : Fin d → ℤ := Function.update x i 1
  have hIic : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
  have hvec : b i + ∑ j ∈ Finset.Iio i, x j • b j = ∑ j ∈ Finset.Iic i, z j • b j := by
    rw [hIic, Finset.sum_insert (by simp)]
    simp only [z, Function.update_self, one_smul]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Iio.mp hj).ne]
  rw [hvec, norm_sq_sum_Iic_zsmul_eq_sum_gsoVec b i z, hIic, Finset.sum_insert (by simp)]
  have htop : ((z i : ℝ) + ∑ k ∈ Finset.Ioc i i, (z k : ℝ) * gsoMu b k i) ^ 2 *
      ‖gsoVec b i‖ ^ 2 = ‖gsoVec b i‖ ^ 2 := by
    simp [z]
  rw [htop]
  gcongr with j hj
  have hji : j < i := Finset.mem_Iio.mp hj
  have hIoc : Finset.Ioc j i = insert i (Finset.Ioo j i) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
    exact ⟨fun ⟨hjk, hki⟩ ↦ hki.eq_or_lt.imp_right fun hlt ↦ ⟨hjk, hlt⟩,
      fun h ↦ h.elim (fun hki ↦ ⟨hki ▸ hji, hki.le⟩) fun ⟨hjk, hki⟩ ↦ ⟨hjk, hki.le⟩⟩
  have hcoeff : (z j : ℝ) + ∑ k ∈ Finset.Ioc j i, (z k : ℝ) * gsoMu b k j =
      (x j : ℝ) + gsoMu b i j + ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j := by
    rw [hIoc, Finset.sum_insert (by simp)]
    have hzj : z j = x j := Function.update_of_ne hji.ne _ _
    have hzi : z i = 1 := Function.update_self _ _ _
    have hrest : ∑ k ∈ Finset.Ioo j i, (z k : ℝ) * gsoMu b k j =
        ∑ k ∈ Finset.Ioo j i, (x k : ℝ) * gsoMu b k j :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [show z k = x k from Function.update_of_ne (Finset.mem_Ioo.mp hk).2.ne _ _]
    rw [hzj, hzi, hrest]
    ring
  rw [hcoeff, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hx_le j hji) 2).trans (by norm_num)

private lemma inner_eq_zero_of_mem_span_gsoVec {b : Fin d → E} {i : Fin d} {v w : E}
    (hw : w ∈ Submodule.span ℝ (gsoVec b '' Set.Iio i))
    (hv : ∀ j < i, inner ℝ (gsoVec b j) v = 0) : inner ℝ w v = 0 := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨j, hj, rfl⟩
    exact hv j hj
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]

end GSOAndBabaiPrefix

/-! ## Prefix Gram–Schmidt Invariance and Triangular Reduction -/

section TriangularPrefixReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma zero_mem_interior_closedUnitBall :
    (0 : E) ∈ interior (ConvexBody.closedUnitBall E : Set E) :=
  ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall

private lemma gauge_closedUnitBall (x : E) :
    gauge (ConvexBody.closedUnitBall E : Set E) x = ‖x‖ := by
  rw [ConvexBody.coe_closedUnitBall, gauge_closedBall zero_le_one, div_one]

private lemma span_Iio_eq_of_triangular {d : ℕ} {u v : Fin d → E}
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hmem : ∀ j k : Fin d, k < j → v k ∈ Submodule.span ℝ (u '' Set.Iio j))
    (j : Fin d) :
    Submodule.span ℝ (v '' Set.Iio j) = Submodule.span ℝ (u '' Set.Iio j) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hmem j k hk
  · rw [Set.image_eq_range, Set.image_eq_range]
    exact (finrank_span_eq_card (hv.comp _ Subtype.val_injective)).trans
      (finrank_span_eq_card (hu.comp _ Subtype.val_injective)).symm

omit [FiniteDimensional ℝ E] in
private lemma gsoVec_eq_of_triangular_shift {d : ℕ} {u v : Fin d → E}
    (hspan : ∀ j : Fin d, Submodule.span ℝ (v '' Set.Iio j) = Submodule.span ℝ (u '' Set.Iio j))
    (hdiff : ∀ j : Fin d, v j - u j ∈ Submodule.span ℝ (u '' Set.Iio j)) (j : Fin d) :
    gsoVec v j = gsoVec u j := by
  have hv_mem : v j - gsoVec u j ∈ Submodule.span ℝ (v '' Set.Iio j) := by
    rw [hspan j, show v j - gsoVec u j = (v j - u j) + (u j - gsoVec u j) by abel]
    refine Submodule.add_mem _ (hdiff j) ?_
    rw [show u j - gsoVec u j = ∑ k ∈ Finset.Iio j, gsoMu u j k • gsoVec u k by
      rw [eq_gsoVec_add_sum u j, add_sub_cancel_left]]
    rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ u j]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩)
  have hortho : ∀ k < j, inner ℝ (gsoVec v k) (gsoVec u j) = 0 := by
    intro k hk
    have hvk : gsoVec v k ∈ Submodule.span ℝ (gsoVec u '' Set.Iio j) := by
      have hk_mem : gsoVec v k ∈ Submodule.span ℝ (gsoVec v '' Set.Iio j) :=
        Submodule.subset_span ⟨k, hk, rfl⟩
      rw [show (gsoVec v : Fin d → E) = InnerProductSpace.gramSchmidt ℝ v from rfl,
        InnerProductSpace.span_gramSchmidt_Iio ℝ v j, hspan j,
        ← InnerProductSpace.span_gramSchmidt_Iio ℝ u j] at hk_mem
      exact hk_mem
    exact inner_eq_zero_of_mem_span_gsoVec hvk fun r hr ↦ gsoVec_orthogonal u hr.ne
  have hdiff_gso : gsoVec u j - gsoVec v j ∈ Submodule.span ℝ (gsoVec v '' Set.Iio j) := by
    have hv_sub : v j - gsoVec v j ∈ Submodule.span ℝ (gsoVec v '' Set.Iio j) := by
      rw [show v j - gsoVec v j = ∑ k ∈ Finset.Iio j, gsoMu v j k • gsoVec v k by
        rw [eq_gsoVec_add_sum v j, add_sub_cancel_left]]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩)
    rw [show gsoVec u j - gsoVec v j = (v j - gsoVec v j) - (v j - gsoVec u j) by abel]
    refine Submodule.sub_mem _ hv_sub ?_
    rwa [show (gsoVec v : Fin d → E) = InnerProductSpace.gramSchmidt ℝ v from rfl,
      InnerProductSpace.span_gramSchmidt_Iio ℝ v j]
  have hzero : inner ℝ (gsoVec u j - gsoVec v j) (gsoVec u j - gsoVec v j) = 0 :=
    inner_eq_zero_of_mem_span_gsoVec hdiff_gso fun k hk ↦ by
      rw [inner_sub_right, hortho k hk, gsoVec_orthogonal v hk.ne, sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm

private lemma norm_gsoVec_le_of_triangular_basis {d : ℕ}
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Module.Basis (Fin d) ℝ E) (b' : Module.Basis (Fin d) ℤ L)
    (htri : ∀ j i : Fin d, j < i → e.repr (b' j : E) i = 0)
    (hred : ∀ j : Fin d, (b' j : E) = e j ∨ ∀ i : Fin d, |e.repr (b' j : E) i| ≤ 1 / 2)
    (j : Fin d) :
    ‖gsoVec (fun k ↦ (b' k : E)) j‖ ≤ ‖e j‖ := by
  let v : Fin d → E := fun k ↦ (b' k : E)
  have hv_li : LinearIndependent ℝ v := by
    have hfn : v = ⇑(b'.ofZLatticeBasis ℝ L) :=
      funext fun k ↦ (b'.ofZLatticeBasis_apply ℝ L k).symm
    rw [hfn]
    exact (b'.ofZLatticeBasis ℝ L).linearIndependent
  have hv_mem : ∀ r k : Fin d, k < r → v k ∈ Submodule.span ℝ ((⇑e) '' Set.Iio r) := by
    intro r k hkr
    rw [← e.sum_repr (v k)]
    have hsum : ∑ i : Fin d, e.repr (v k) i • e i =
        ∑ i ∈ Finset.Iio r, e.repr (v k) i • e i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hri : r ≤ i := not_lt.mp (Finset.mem_Iio.not.mp hi)
      rw [htri k i (hkr.trans_le hri), zero_smul]
    rw [hsum]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
  have hspan_eq : Submodule.span ℝ (v '' Set.Iio j) =
      Submodule.span ℝ ((⇑e) '' Set.Iio j) :=
    span_Iio_eq_of_triangular e.linearIndependent hv_li hv_mem j
  let c : ℝ := e.repr (v j) j
  have hc_abs : |c| ≤ 1 := by
    rcases hred j with hj | hj
    · have hc1 : c = 1 := by simp [c, v, hj]
      rw [hc1, abs_one]
    · exact (hj j).trans (by norm_num)
  have hsub_e : v j - c • e j ∈ Submodule.span ℝ ((⇑e) '' Set.Iio j) := by
    have hexp : v j = ∑ i ∈ Finset.Iic j, e.repr (v j) i • e i := by
      conv_lhs => rw [← e.sum_repr (v j)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [htri j i (not_le.mp (Finset.mem_Iic.not.mp hi)), zero_smul]
    have hIic : Finset.Iic j = insert j (Finset.Iio j) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
      exact le_iff_eq_or_lt
    rw [hexp, hIic, Finset.sum_insert (by simp)]
    simp only [c, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
  have hsub_gso : v j - gsoVec v j ∈ Submodule.span ℝ (gsoVec v '' Set.Iio j) := by
    rw [show v j - gsoVec v j = ∑ k ∈ Finset.Iio j, gsoMu v j k • gsoVec v k by
      rw [eq_gsoVec_add_sum v j, add_sub_cancel_left]]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩)
  let w : E := c • e j - gsoVec v j
  have hw_mem : w ∈ Submodule.span ℝ (gsoVec v '' Set.Iio j) := by
    have h1 : v j - c • e j ∈ Submodule.span ℝ (gsoVec v '' Set.Iio j) := by
      rwa [show (gsoVec v : Fin d → E) = InnerProductSpace.gramSchmidt ℝ v from rfl,
        InnerProductSpace.span_gramSchmidt_Iio ℝ v j, hspan_eq]
    rw [show w = (v j - gsoVec v j) - (v j - c • e j) by dsimp [w]; abel]
    exact Submodule.sub_mem _ hsub_gso h1
  have hw_ortho : inner ℝ (gsoVec v j) w = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_span_gsoVec hw_mem fun k hk ↦ gsoVec_orthogonal v hk.ne
  have hsq : ‖gsoVec v j‖ ^ 2 ≤ ‖e j‖ ^ 2 := by
    have hdecomp : c • e j = gsoVec v j + w := by dsimp [w]; abel
    have hpyth : ‖c • e j‖ ^ 2 = ‖gsoVec v j‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, hw_ortho]
      ring
    calc ‖gsoVec v j‖ ^ 2 ≤ ‖gsoVec v j‖ ^ 2 + ‖w‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = ‖c • e j‖ ^ 2 := hpyth.symm
      _ = |c| ^ 2 * ‖e j‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow]
      _ ≤ 1 ^ 2 * ‖e j‖ ^ 2 := by gcongr
      _ = ‖e j‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end TriangularPrefixReduction

/-- **Babai prefix-reduced lattice basis from any linearly independent lattice family**: for any
discrete `ℤ`-submodule `L` of a finite-dimensional real inner product space `E` and any `ℝ`-linearly
independent family `a : Fin (finrank ℝ E) → E` of vectors in `L`, there exists a `ℤ`-basis `b` of
`L` satisfying both `‖gsoVec (fun k ↦ (b k : E)) i‖ ≤ ‖a i‖` and
`‖(b i : E)‖ ^ 2 ≤ ‖a i‖ ^ 2 + ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * ‖a j‖ ^ 2` for every `i`. -/
theorem exists_basis_norm_sq_le_add_quarter_sum_of_linearIndependent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {a : Fin (Module.finrank ℝ E) → E} (ha : LinearIndependent ℝ a) (haL : ∀ i, a i ∈ L) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      (∀ i : Fin (Module.finrank ℝ E),
        ‖gsoVec (fun k ↦ (b k : E)) i‖ ≤ ‖a i‖) ∧
      (∀ i : Fin (Module.finrank ℝ E),
        ‖(b i : E)‖ ^ 2 ≤ ‖a i‖ ^ 2 + ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * ‖a j‖ ^ 2) := by
  let d : ℕ := Module.finrank ℝ E
  let e : Module.Basis (Fin d) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' a ha (Fintype.card_fin d)
  have he_coe : (⇑e) = a := coe_basisOfLinearIndependentOfCardEqFinrank' a ha (Fintype.card_fin d)
  have heL : ∀ i : Fin d, e i ∈ L := fun i ↦ by rw [he_coe]; exact haL i
  have : IsZLattice ℝ L :=
    ⟨eq_top_iff.mpr (e.span_eq ▸ Submodule.span_mono (Set.range_subset_iff.mpr heL))⟩
  obtain ⟨b', hb'⟩ := exists_basis_triangular e heL
  let v : Fin d → E := fun k ↦ (b' k : E)
  have hv_gso : ∀ j : Fin d, ‖gsoVec v j‖ ≤ ‖a j‖ := fun j ↦ by
    simpa [he_coe] using norm_gsoVec_le_of_triangular_basis L e b'
      (fun r s hrs ↦ (hb' r).1 s hrs) (fun r ↦ (hb' r).2) j
  choose x _ _ hx_norm using fun i : Fin d ↦ exists_int_prefix_gso_coeff_abs_le_half v i
  let U : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun j i ↦ if j = i then 1 else if j < i then x i j else 0
  have hU_tri : U.IsUpperTriangular := by
    intro j i hij
    have hij' : i < j := hij
    simp [U, hij'.ne', hij'.not_gt]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  have hU_unit : IsUnit U.det := by
    rw [hU_det]
    exact isUnit_one
  let eU : L ≃ₗ[ℤ] L := U.toLinearEquiv b' hU_unit
  let b : Module.Basis (Fin d) ℤ L := b'.map eU
  have hb_coe : ∀ i : Fin d, (b i : E) = v i + ∑ j ∈ Finset.Iio i, x i j • v j := by
    intro i
    have hbL : b i = b' i + ∑ j ∈ Finset.Iio i, x i j • b' j := by
      change eU (b' i) = _
      dsimp [eU]
      rw [Matrix.toLinearEquiv_apply, Matrix.toLin_self]
      have hsub : ∑ j : Fin d, U j i • b' j = ∑ j ∈ Finset.Iic i, U j i • b' j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        have hij : i < j := not_le.mp (Finset.mem_Iic.not.mp hj)
        simp [U, hij.ne', hij.not_gt]
      have hIic : Finset.Iic i = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
        exact le_iff_eq_or_lt
      rw [hsub, hIic, Finset.sum_insert (by simp)]
      rw [show U i i = 1 by simp [U], one_smul]
      have htail : ∑ j ∈ Finset.Iio i, U j i • b' j =
          ∑ j ∈ Finset.Iio i, x i j • b' j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j < i := Finset.mem_Iio.mp hj
        rw [show U j i = x i j by simp [U, hji.ne, hji]]
      rw [htail]
    calc ((b i : L) : E)
        = L.subtype (b' i + ∑ j ∈ Finset.Iio i, x i j • b' j) := congrArg L.subtype hbL
      _ = v i + ∑ j ∈ Finset.Iio i, x i j • v j := by
          simp [v, map_add, map_sum]
  let w : Fin d → E := fun k ↦ (b k : E)
  have hw_li : LinearIndependent ℝ w := by
    have hfn : w = ⇑(b.ofZLatticeBasis ℝ L) :=
      funext fun k ↦ (b.ofZLatticeBasis_apply ℝ L k).symm
    rw [hfn]
    exact (b.ofZLatticeBasis ℝ L).linearIndependent
  have hv_li : LinearIndependent ℝ v := by
    have hfn : v = ⇑(b'.ofZLatticeBasis ℝ L) :=
      funext fun k ↦ (b'.ofZLatticeBasis_apply ℝ L k).symm
    rw [hfn]
    exact (b'.ofZLatticeBasis ℝ L).linearIndependent
  have hdiff : ∀ j : Fin d, w j - v j ∈ Submodule.span ℝ (v '' Set.Iio j) := by
    intro j
    dsimp only [w]
    rw [hb_coe j, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun k hk ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩)
  have hmem : ∀ r k : Fin d, k < r → w k ∈ Submodule.span ℝ (v '' Set.Iio r) := by
    intro r k hkr
    dsimp only [w]
    rw [hb_coe k]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨k, hkr, rfl⟩) ?_
    exact Submodule.sum_mem _ fun s hs ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s, (Finset.mem_Iio.mp hs).trans hkr, rfl⟩)
  have hspan : ∀ j : Fin d, Submodule.span ℝ (w '' Set.Iio j) = Submodule.span ℝ (v '' Set.Iio j) :=
    span_Iio_eq_of_triangular hv_li hw_li hmem
  refine ⟨b, fun i ↦ ?_, fun i ↦ ?_⟩
  · change ‖gsoVec w i‖ ≤ ‖a i‖
    rw [gsoVec_eq_of_triangular_shift hspan hdiff i]
    exact hv_gso i
  · rw [hb_coe i]
    refine (hx_norm i).trans ?_
    have hsq_le : ∀ k : Fin d, ‖gsoVec v k‖ ^ 2 ≤ ‖a k‖ ^ 2 := fun k ↦
      pow_le_pow_left₀ (norm_nonneg _) (hv_gso k) 2
    exact add_le_add (hsq_le i)
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsq_le j) (by norm_num))

/-! ## Babai-Reduced Basis from Euclidean Successive Minima -/

section SuccessiveMinimaBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Quadratic Babai successive-minima basis bound**: every full discrete `ℤ`-lattice `L` in a
finite-dimensional real inner product space `E` admits a `ℤ`-basis `b` whose `i`-th vector
satisfies `‖b i‖ ^ 2 ≤ λᵢ(L) ^ 2 + (1 / 4) ∑_{j < i} λⱼ(L) ^ 2` for the closed unit ball. -/
theorem exists_basis_norm_sq_le_add_quarter_sum_successiveMin
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      ∀ i : Fin (Module.finrank ℝ E),
        ‖(b i : E)‖ ^ 2 ≤
          successiveMin L (ConvexBody.closedUnitBall E) i ^ 2 +
            ∑ j ∈ Finset.Iio i,
              (1 / 4 : ℝ) * successiveMin L (ConvexBody.closedUnitBall E) j ^ 2 := by
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L
    (zero_mem_interior_closedUnitBall (E := E))
  have hnorm : ∀ k, ‖a k‖ = successiveMin L (ConvexBody.closedUnitBall E) k := fun k ↦ by
    rw [← gauge_closedUnitBall, (haL k).2]
  obtain ⟨b, -, hb⟩ :=
    exists_basis_norm_sq_le_add_quarter_sum_of_linearIndependent L ha fun i ↦ (haL i).1
  refine ⟨b, fun i ↦ ?_⟩
  simpa only [hnorm] using hb i

/-- **Euclidean `√d` Babai successive-minima basis bound**: every full discrete `ℤ`-lattice `L` in
a finite-dimensional real inner product space `E` admits a `ℤ`-basis `b` with
`‖(b i : E)‖ ≤ √(finrank ℝ E) * successiveMin L (ConvexBody.closedUnitBall E) i`. -/
theorem exists_basis_norm_le_sqrt_mul_successiveMin
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      ∀ i : Fin (Module.finrank ℝ E),
        ‖(b i : E)‖ ≤
          Real.sqrt (Module.finrank ℝ E) * successiveMin L (ConvexBody.closedUnitBall E) i := by
  obtain ⟨b, hb⟩ := exists_basis_norm_sq_le_add_quarter_sum_successiveMin L
  refine ⟨b, fun i ↦ ?_⟩
  let d : ℕ := Module.finrank ℝ E
  let lam : Fin d → ℝ := successiveMin L (ConvexBody.closedUnitBall E)
  have hd_ge : (1 : ℝ) ≤ d := by
    have hi : 1 ≤ Module.finrank ℝ E := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    exact_mod_cast hi
  have hi_le : (i.val : ℝ) ≤ (d : ℝ) - 1 := by
    have hi : i.val + 1 ≤ d := i.isLt
    have hiR : (i.val : ℝ) + 1 ≤ d := by exact_mod_cast hi
    linarith
  have hmono : Monotone lam := monotone_successiveMin L (zero_mem_interior_closedUnitBall (E := E))
  have hnonneg : ∀ k, 0 ≤ lam k := fun k ↦ successiveMin_nonneg L (ConvexBody.closedUnitBall E) k
  have hsum_le : ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * lam j ^ 2 ≤
      (i.val : ℝ) * ((1 / 4 : ℝ) * lam i ^ 2) := by
    calc ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * lam j ^ 2
        ≤ ∑ _ ∈ Finset.Iio i, (1 / 4 : ℝ) * lam i ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hji : j ≤ i := (Finset.mem_Iio.mp hj).le
          have hle : lam j ≤ lam i := hmono hji
          have hsq : lam j ^ 2 ≤ lam i ^ 2 := pow_le_pow_left₀ (hnonneg j) hle 2
          gcongr
      _ = (i.val : ℝ) * ((1 / 4 : ℝ) * lam i ^ 2) := by
          rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have hcoeff : 1 + (i.val : ℝ) / 4 ≤ d := by linarith
  have hsq : ‖(b i : E)‖ ^ 2 ≤ (Real.sqrt d * lam i) ^ 2 := by
    calc ‖(b i : E)‖ ^ 2
        ≤ lam i ^ 2 + ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * lam j ^ 2 := hb i
      _ ≤ lam i ^ 2 + (i.val : ℝ) * ((1 / 4 : ℝ) * lam i ^ 2) := by linarith
      _ = (1 + (i.val : ℝ) / 4) * lam i ^ 2 := by ring
      _ ≤ (d : ℝ) * lam i ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (Real.sqrt d * lam i) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hrhs_nonneg : 0 ≤ Real.sqrt d * lam i :=
    mul_nonneg (Real.sqrt_nonneg _) (hnonneg i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs_nonneg two_ne_zero).mp hsq

end SuccessiveMinimaBasis

/-! ## Hadamard/Covolume Coordinate Bounds in Euclidean Space -/

section EuclideanSpaceBounds

private lemma closedUnitBall_euclideanSpace_eq (d : ℕ) :
    ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin d)) = ConvexBody.euclideanUnitBall d :=
  ConvexBody.ext (by rw [ConvexBody.coe_closedUnitBall, ConvexBody.coe_euclideanUnitBall])

/-- **Minkowski successive-minima product bound in `EuclideanSpace ℝ (Fin d)`**: for any full
discrete `ℤ`-lattice `L` in `EuclideanSpace ℝ (Fin d)` (`0 < d`),
`∏ i, successiveMin L (ConvexBody.euclideanUnitBall d) i ≤ (√d) ^ d * covolume L volume`. -/
theorem prod_successiveMin_euclideanUnitBall_le_sqrt_pow_mul_covolume {d : ℕ} (hd : 0 < d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        successiveMin L (ConvexBody.euclideanUnitBall d) i ≤
      (Real.sqrt d) ^ d * covolume L volume := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin d)) := ConvexBody.euclideanUnitBall d
  have hmink := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume
    (K := K) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  simp only [finrank_euclideanSpace_fin] at hmink
  have hprod_nonneg :
      0 ≤ ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L K i :=
    Finset.prod_nonneg fun i _ ↦ successiveMin_nonneg L K i
  have hcube : (2 / Real.sqrt d) ^ d ≤ volume.real (K : Set (EuclideanSpace ℝ (Fin d))) :=
    ConvexBody.two_div_sqrt_pow_le_volume_real_euclideanUnitBall d
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hmul_le :
      (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L K i) *
          (2 / Real.sqrt d) ^ d ≤
        2 ^ d * covolume L volume := by
    calc (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L K i) *
            (2 / Real.sqrt d) ^ d
        ≤ (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L K i) *
            volume.real (K : Set (EuclideanSpace ℝ (Fin d))) := by gcongr
      _ ≤ 2 ^ d * covolume L volume := hmink
  have hinv_nonneg : 0 ≤ (Real.sqrt d / 2) ^ d := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hmul_le hinv_nonneg
  have hlhs :
      (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L K i) *
          (2 / Real.sqrt d) ^ d * (Real.sqrt d / 2) ^ d =
        ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L K i := by
    rw [mul_assoc, ← mul_pow]
    have hcancel : (2 / Real.sqrt d) * (Real.sqrt d / 2) = 1 := by
      field_simp [hsqrt_pos.ne']
    rw [hcancel, one_pow, mul_one]
  have hrhs : 2 ^ d * covolume L volume * (Real.sqrt d / 2) ^ d =
      (Real.sqrt d) ^ d * covolume L volume := by
    calc 2 ^ d * covolume L volume * (Real.sqrt d / 2) ^ d
        = (2 ^ d * (Real.sqrt d / 2) ^ d) * covolume L volume := by ring
      _ = (2 * (Real.sqrt d / 2)) ^ d * covolume L volume := by rw [← mul_pow]
      _ = (Real.sqrt d) ^ d * covolume L volume := by
          have htwo : 2 * (Real.sqrt d / 2) = Real.sqrt d := by ring
          rw [htwo]
  rwa [hlhs, hrhs] at hscaled

/-- **Cramer–Hadamard coordinate bound**: for any `ℤ`-basis `b` of a full discrete `ℤ`-lattice `L`
in `EuclideanSpace ℝ (Fin d)`, every `x : L`, and every coordinate `i : Fin d`,
`|b.repr x i| * covolume L volume ≤ ‖x‖ * ∏ j ∈ Finset.univ.erase i, ‖b j‖`. -/
theorem abs_repr_mul_covolume_le_norm_mul_prod_erase {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin d) ℤ L) (x : L) (i : Fin d) :
    |((b.repr x i : ℤ) : ℝ)| * ZLattice.covolume L MeasureTheory.volume ≤
      ‖(x : EuclideanSpace ℝ (Fin d))‖ *
        ∏ j ∈ Finset.univ.erase i, ‖(b j : EuclideanSpace ℝ (Fin d))‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let b₀ : OrthonormalBasis (Fin d) ℝ E := EuclideanSpace.basisFun (Fin d) ℝ
  let bR : Module.Basis (Fin d) ℝ E := b.ofZLatticeBasis ℝ L
  let v : Fin d → E := Function.update (⇑bR) i (x : E)
  have hdet_eq : b₀.toBasis.det v = b₀.toBasis.det (⇑bR) * bR.det v := by
    have hsmul := b₀.toBasis.det.eq_smul_basis_det bR
    exact congrArg (fun f : E [⋀^Fin d]→ₗ[ℝ] ℝ ↦ f v) hsmul
  have hbR_det : bR.det v = ((b.repr x i : ℤ) : ℝ) := by
    have hx_sum : (x : E) = ∑ j : Fin d, ((b.repr x j : ℤ) : ℝ) • bR j := by
      have hxL : x = ∑ j : Fin d, b.repr x j • b j := (b.sum_repr x).symm
      calc (x : E) = L.subtype (∑ j : Fin d, b.repr x j • b j) := congrArg L.subtype hxL
        _ = ∑ j : Fin d, L.subtype (b.repr x j • b j) := map_sum L.subtype _ _
        _ = ∑ j : Fin d, ((b.repr x j : ℤ) : ℝ) • bR j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_zsmul L.subtype, ← Int.cast_smul_eq_zsmul ℝ]
            change ((b.repr x j : ℤ) : ℝ) • (b j : E) = ((b.repr x j : ℤ) : ℝ) • bR j
            rw [b.ofZLatticeBasis_apply ℝ L j]
    have hv_eq : v = Function.update (⇑bR) i
        (∑ j ∈ Finset.univ, ((b.repr x j : ℤ) : ℝ) • bR j) := by
      dsimp [v]
      rw [hx_sum]
    change (bR.det.toMultilinearMap) v = ((b.repr x i : ℤ) : ℝ)
    rw [hv_eq, MultilinearMap.map_update_sum]
    rw [Finset.sum_eq_single i]
    · rw [MultilinearMap.map_update_smul]
      change ((b.repr x i : ℤ) : ℝ) • bR.det (Function.update (⇑bR) i (bR i)) = _
      rw [Function.update_eq_self, bR.det_self, smul_eq_mul, mul_one]
    · intro j _ hji
      rw [MultilinearMap.map_update_smul]
      have hzero : bR.det (Function.update (⇑bR) i (bR j)) = 0 :=
        bR.det.map_eq_zero_of_eq (Function.update (⇑bR) i (bR j))
          (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm
      change ((b.repr x j : ℤ) : ℝ) • bR.det (Function.update (⇑bR) i (bR j)) = 0
      rw [hzero, smul_eq_mul, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hcovol : ‖b₀.toBasis.det (⇑bR)‖ = ZLattice.covolume L volume := by
    have hgram : (Matrix.gram ℝ (⇑bR)).det = ZLattice.covolume L volume ^ 2 := by
      have hfn : (fun j : Fin d ↦ (b j : E)) = ⇑bR :=
        funext fun j ↦ (b.ofZLatticeBasis_apply ℝ L j).symm
      rw [ZLattice.covolume_sq_eq_det_gram L b, hfn]
    have hgram_det := b₀.det_gram_eq_norm_det_sq (⇑bR)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hgram_det
    have hsq : ‖b₀.toBasis.det (⇑bR)‖ ^ 2 = ZLattice.covolume L volume ^ 2 := by
      rw [← hgram_det, hgram]
    exact (pow_left_inj₀ (norm_nonneg _) (ZLattice.covolume_pos L volume).le two_ne_zero).mp hsq
  have hhad : ‖b₀.toBasis.det v‖ ≤ ∏ j : Fin d, ‖v j‖ := b₀.norm_det_le_prod_norm v
  have hprod : ∏ j : Fin d, ‖v j‖ =
      ‖(x : E)‖ * ∏ j ∈ Finset.univ.erase i, ‖(b j : E)‖ := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖v j‖) (Finset.mem_univ i)]
    have hvi : ‖v i‖ = ‖(x : E)‖ := by simp [v]
    rw [hvi]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hvj : v j = (b j : E) := by
      dsimp [v, bR]
      rw [Function.update_of_ne hji, b.ofZLatticeBasis_apply ℝ L j]
    rw [hvj]
  calc |((b.repr x i : ℤ) : ℝ)| * ZLattice.covolume L volume
      = ‖bR.det v‖ * ‖b₀.toBasis.det (⇑bR)‖ := by rw [hbR_det, Real.norm_eq_abs, hcovol]
    _ = ‖b₀.toBasis.det (⇑bR) * bR.det v‖ := by rw [norm_mul, mul_comm]
    _ = ‖b₀.toBasis.det v‖ := by rw [← hdet_eq]
    _ ≤ ∏ j : Fin d, ‖v j‖ := hhad
    _ = ‖(x : E)‖ * ∏ j ∈ Finset.univ.erase i, ‖(b j : E)‖ := hprod

/-- **Babai basis norm-product bound in `EuclideanSpace ℝ (Fin d)`**: every full discrete
`ℤ`-lattice `L` in `EuclideanSpace ℝ (Fin d)` (`0 < d`) admits a `ℤ`-basis `b` with
`‖b i‖ ≤ √d * λᵢ(L)` for every `i` and `∏ i, ‖b i‖ ≤ d ^ d * covolume L volume`. -/
theorem exists_basis_euclideanSpace_prod_norm_le {d : ℕ} (hd : 0 < d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin d) ℤ L,
      (∀ i : Fin d,
        ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤
          Real.sqrt d * successiveMin L (ConvexBody.euclideanUnitBall d) ⟨i.val, by simp⟩) ∧
      ∏ i : Fin d, ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤
        (d : ℝ) ^ d * covolume L volume := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨b', hb'⟩ := exists_basis_norm_le_sqrt_mul_successiveMin L
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  let e : Fin (Module.finrank ℝ E) ≃ Fin d := finCongr hdim
  let b : Module.Basis (Fin d) ℤ L := b'.reindex e
  have hb_len : ∀ i : Fin d,
      ‖(b i : E)‖ ≤ Real.sqrt d *
        successiveMin L (ConvexBody.euclideanUnitBall d) ⟨i.val, by simp⟩ := by
    intro i
    have hidx : e.symm i = (⟨i.val, hdim.symm ▸ i.isLt⟩ : Fin (Module.finrank ℝ E)) := Fin.ext rfl
    have hbi : (b i : E) = (b' (e.symm i) : E) := congrArg Subtype.val (b'.reindex_apply e i)
    have hsqrt_eq : Real.sqrt (Module.finrank ℝ E) = Real.sqrt d := by rw [hdim]
    rw [hbi, ← hidx, ← closedUnitBall_euclideanSpace_eq d, ← hsqrt_eq]
    exact hb' (e.symm i)
  refine ⟨b, hb_len, ?_⟩
  have hprod_le : ∏ j : Fin d, ‖(b j : E)‖ ≤
      ∏ j : Fin d, (Real.sqrt d *
        successiveMin L (ConvexBody.euclideanUnitBall d) ⟨j.val, by simp⟩) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hb_len j
  have hprod_eq : ∏ j : Fin d, (Real.sqrt d *
        successiveMin L (ConvexBody.euclideanUnitBall d) ⟨j.val, by simp⟩) =
      (Real.sqrt d) ^ d *
        ∏ k : Fin (Module.finrank ℝ E), successiveMin L (ConvexBody.euclideanUnitBall d) k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      show (Real.sqrt d) ^ Fintype.card (Fin d) = (Real.sqrt d) ^ d by simp]
    congr 1
    exact Fintype.prod_equiv e.symm _
      (fun k ↦ successiveMin L (ConvexBody.euclideanUnitBall d) k) fun _ ↦ rfl
  calc ∏ j : Fin d, ‖(b j : E)‖
      ≤ (Real.sqrt d) ^ d *
          ∏ k : Fin (Module.finrank ℝ E), successiveMin L (ConvexBody.euclideanUnitBall d) k :=
        hprod_le.trans_eq hprod_eq
    _ ≤ (Real.sqrt d) ^ d * ((Real.sqrt d) ^ d * covolume L volume) := by
        gcongr
        exact prod_successiveMin_euclideanUnitBall_le_sqrt_pow_mul_covolume hd L
    _ = ((Real.sqrt d) ^ 2) ^ d * covolume L volume := by
        rw [← mul_assoc, ← mul_pow, sq]
    _ = (d : ℝ) ^ d * covolume L volume := by
        rw [Real.sq_sqrt (Nat.cast_nonneg d)]

/-- **Combined Babai basis-length and coordinate bound in `EuclideanSpace ℝ (Fin d)`**: for every
full discrete `ℤ`-lattice `L` in `EuclideanSpace ℝ (Fin d)` (`0 < d`), there exists a `ℤ`-basis
`b` of `L` satisfying `‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤ √d * λᵢ(L)` for all `i` and
`|b.repr x i| * ‖b i‖ ≤ d ^ d * ‖x‖` for all `x ∈ L` and `i : Fin d`. -/
theorem exists_basis_euclideanSpace_repr_bound {d : ℕ} (hd : 0 < d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin d) ℤ L,
      (∀ i : Fin d,
        ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤
          Real.sqrt d * successiveMin L (ConvexBody.euclideanUnitBall d) ⟨i.val, by simp⟩) ∧
      ∀ (x : L) (i : Fin d),
        |((b.repr x i : ℤ) : ℝ)| * ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤
          (d : ℝ) ^ d * ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨b, hb_len, hprod_b⟩ := exists_basis_euclideanSpace_prod_norm_le hd L
  refine ⟨b, hb_len, fun x i ↦ ?_⟩
  have hcramer := abs_repr_mul_covolume_le_norm_mul_prod_erase L b x i
  have hcovol_pos : 0 < covolume L volume := covolume_pos L volume
  have hmul : (|((b.repr x i : ℤ) : ℝ)| * ‖(b i : E)‖) * covolume L volume ≤
      ((d : ℝ) ^ d * ‖(x : E)‖) * covolume L volume := by
    calc (|((b.repr x i : ℤ) : ℝ)| * ‖(b i : E)‖) * covolume L volume
        = (|((b.repr x i : ℤ) : ℝ)| * covolume L volume) * ‖(b i : E)‖ := by ring
      _ ≤ (‖(x : E)‖ * ∏ j ∈ Finset.univ.erase i, ‖(b j : E)‖) * ‖(b i : E)‖ := by gcongr
      _ = ‖(x : E)‖ * (‖(b i : E)‖ * ∏ j ∈ Finset.univ.erase i, ‖(b j : E)‖) := by ring
      _ = ‖(x : E)‖ * ∏ j : Fin d, ‖(b j : E)‖ := by
          rw [Finset.mul_prod_erase Finset.univ (fun j ↦ ‖(b j : E)‖) (Finset.mem_univ i)]
      _ ≤ ‖(x : E)‖ * ((d : ℝ) ^ d * covolume L volume) := by gcongr
      _ = ((d : ℝ) ^ d * ‖(x : E)‖) * covolume L volume := by ring
  exact le_of_mul_le_mul_right hmul hcovol_pos

end EuclideanSpaceBounds

end

end ZLattice
