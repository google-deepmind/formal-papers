module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.NumberTheory.GeometryOfNumbers.BabaiBasis
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Ellipsoid Lattice-Point Bounds and Symmetric Convex Body Fiber Volumes

Reusable geometry-of-numbers volume and lattice-point estimates under standard Lean axioms:

- `PaperLib.ZLattice.card_ellipsoid_inter_le_babai`: $O(d^{d/2})$ ellipsoid lattice-point upper
  bound via Babai nearest-plane fundamental cells (`BabaiBasis`).
- `PaperLib.ZLattice.volume_convex_ge_fiber_proj` and
  `PaperLib.ZLattice.volume_convex_symm_ge_fiber_proj`: Fubini--Brunn--Minkowski cone-slice
  inequality relating the volume of a compact convex body in $\mathbb{R} \times \mathbb{R}^d$
  to its central fiber and coordinate projection.
- `PaperLib.ZLattice.volume_real_euclideanUnitBall_le`: explicit factorial upper bound
  $\omega_d \le (4 \pi e / d)^{d / 2}$ on the Euclidean unit-ball volume (`EuclideanMinkowski`).
- `PaperLib.ZLattice.two_mul_covolume_le_of_strict_sublattice`,
  `PaperLib.ZLattice.covolume_eq_relIndex_of_le_euclideanColLattice_one`,
  `PaperLib.ZLattice.one_le_covolume_of_le_euclideanColLattice_one`: strict sublattice covolume
  index bound and integer covolume for sublattices of $\mathbb{Z}^d$.

## Main declarations

- `PaperLib.ZLattice.card_ellipsoid_inter_le_babai`
- `PaperLib.ZLattice.volume_convex_ge_fiber_proj`
- `PaperLib.ZLattice.volume_convex_symm_ge_fiber_proj`
- `PaperLib.ZLattice.volume_real_euclideanUnitBall_le`
- `PaperLib.ZLattice.two_mul_covolume_le_of_strict_sublattice`
- `PaperLib.ZLattice.covolume_eq_relIndex_of_le_euclideanColLattice_one`
- `PaperLib.ZLattice.one_le_covolume_of_le_euclideanColLattice_one`

## References

- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1997.
- M. Henk, *Successive minima and lattice points*, RIMS Kokyuroku Bessatsu B19 (2010), 19–35.
- P. M. Gruber and C. G. Lekkerkerker, *Geometry of Numbers*, North-Holland, 1987.
-/

public section

open Filter Function MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.ZLattice

noncomputable section

/-! ## Babai Fundamental-Parallelepiped Packing and Ellipsoid Lattice Counts -/

section BabaiEllipsoid

private lemma closedBall_inter_le_babai_aux {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : Fin d → EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℝ a)
    (haL : ∀ i, a i ∈ L) (haB : ∀ i, ‖a i‖ ≤ 1) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
        (L : Set (EuclideanSpace ℝ (Fin d)))).Finite ∧
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
          (L : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) ≤
        (1 + Real.sqrt d / 2) ^ d *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
            ZLattice.covolume L volume := by
  classical
  let V := EuclideanSpace ℝ (Fin d)
  have hfin : (Metric.closedBall (0 : V) 1 ∩ (L : Set V)).Finite :=
    L.toAddSubgroup.finite_inter Metric.isBounded_closedBall
  refine ⟨hfin, ?_⟩
  have hdim : Module.finrank ℝ V = d := finrank_euclideanSpace_fin
  let eIdx : Fin d ≃ Fin (Module.finrank ℝ V) := finCongr hdim.symm
  let a' : Fin (Module.finrank ℝ V) → V := a ∘ eIdx.symm
  have ha' : LinearIndependent ℝ a' := ha.comp eIdx.symm eIdx.symm.injective
  have ha'L : ∀ i, a' i ∈ L := fun i ↦ haL (eIdx.symm i)
  have ha'B : ∀ i, ‖a' i‖ ≤ 1 := fun i ↦ haB (eIdx.symm i)
  obtain ⟨b, hb_gso, -⟩ :=
    ZLattice.exists_basis_norm_sq_le_add_quarter_sum_of_linearIndependent L ha' ha'L
  let bR : Fin (Module.finrank ℝ V) → V := fun k ↦ (b k : V)
  let bStar : Fin (Module.finrank ℝ V) → V := ZLattice.gsoVec bR
  have hbStar_le : ∀ i, ‖bStar i‖ ≤ 1 := fun i ↦ (hb_gso i).trans (ha'B i)
  have hbR_li : LinearIndependent ℝ bR := by
    have hfn : bR = ⇑(b.ofZLatticeBasis ℝ L) :=
      funext fun k ↦ (b.ofZLatticeBasis_apply ℝ L k).symm
    rw [hfn]
    exact (b.ofZLatticeBasis ℝ L).linearIndependent
  have hbStar_ne : ∀ i, bStar i ≠ 0 := by
    intro i hi
    have heq := ZLattice.eq_gsoVec_add_sum bR i
    rw [show ZLattice.gsoVec bR i = 0 from hi, zero_add] at heq
    have hspan_mem : bR i ∈ Submodule.span ℝ (bR '' Set.Iio i) := by
      rw [heq]
      have hsub : ∑ j ∈ Finset.Iio i, ZLattice.gsoMu bR i j • bStar j ∈
          Submodule.span ℝ (bStar '' Set.Iio i) :=
        Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
      rw [show bStar = InnerProductSpace.gramSchmidt ℝ bR from rfl,
        InnerProductSpace.span_gramSchmidt_Iio ℝ bR i] at hsub
      exact hsub
    have hnot : bR i ∉ Submodule.span ℝ (bR '' Set.Iio i) :=
      hbR_li.notMem_span_image (lt_irrefl i)
    exact hnot hspan_mem
  have hbStar_li : LinearIndependent ℝ bStar := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : inner ℝ (∑ j, c j • bStar j) (bStar i) = 0 := by rw [hc, inner_zero_left]
    rw [sum_inner] at h0
    have hsingle : (∑ j, inner ℝ (c j • bStar j) (bStar i)) = c i * ‖bStar i‖ ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      · intro j _ hji
        rw [inner_smul_left, RCLike.conj_to_real, ZLattice.gsoVec_orthogonal bR hji, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsingle, mul_eq_zero] at h0
    exact h0.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hbStar_ne i)))
  let eStar : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank' bStar hbStar_li (Fintype.card_fin _)
  have heStar_coe : ∀ i, eStar i = bStar i := fun i ↦ by simp [eStar]
  let shift : V := -((1 / 2 : ℝ) • ∑ i, eStar i)
  let F : Set V := shift +ᵥ ZSpan.fundamentalDomain eStar
  have hF_mem : ∀ r : V, r ∈ F ↔ ∀ i, eStar.repr r i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
    intro r
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    have hsub_eq : r + -shift = r + (1 / 2 : ℝ) • ∑ j, eStar j := by simp [shift]
    rw [hsub_eq, ZSpan.mem_fundamentalDomain]
    refine forall_congr' fun i ↦ ?_
    have hrepr : eStar.repr (r + (1 / 2 : ℝ) • ∑ j, eStar j) i = eStar.repr r i + 1 / 2 := by
      simp [map_add, map_smul, map_sum]
    rw [hrepr, Set.mem_Ico, Set.mem_Ico]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hF_meas : MeasurableSet F := by
    have hF_eq : F = ⋂ i, (fun r : V ↦ eStar.repr r i) ⁻¹' Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
      ext r
      simp only [hF_mem, Set.mem_iInter, Set.mem_preimage]
    rw [hF_eq]
    refine MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage ?_
    exact (eStar.coord i).continuous_of_finiteDimensional.measurable
  have hF_vol : volume.real F = ZLattice.covolume L volume := by
    have hvol_shift : volume.real F = volume.real (ZSpan.fundamentalDomain eStar) := by
      simp only [F, Measure.real, measure_vadd]
    rw [hvol_shift]
    have hcov := ZLattice.covolume_eq_det_mul_measureReal L volume b eStar
    let M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      eStar.toMatrix (b.ofZLatticeBasis ℝ L)
    have hM_tri : M.IsUpperTriangular := by
      intro j i hij
      have hij' : i < j := hij
      change eStar.coord j (b.ofZLatticeBasis ℝ L i) = 0
      rw [b.ofZLatticeBasis_apply ℝ L i]
      change eStar.coord j (bR i) = 0
      have hbStar_eq : ∀ k, ZLattice.gsoVec bR k = eStar k := fun k ↦ (heStar_coe k).symm
      rw [ZLattice.eq_gsoVec_add_sum bR i, hbStar_eq i, map_add, eStar.coord_apply,
        eStar.repr_self, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij'.ne'),
        zero_add, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k < i := Finset.mem_Iio.mp hk
      rw [hbStar_eq k, map_smul, smul_eq_mul, eStar.coord_apply, eStar.repr_self,
        Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hki.trans hij').ne'),
        mul_zero]
    have hM_diag : ∀ i, M i i = 1 := by
      intro i
      change eStar.coord i (b.ofZLatticeBasis ℝ L i) = 1
      rw [b.ofZLatticeBasis_apply ℝ L i]
      change eStar.coord i (bR i) = 1
      have hbStar_eq : ∀ k, ZLattice.gsoVec bR k = eStar k := fun k ↦ (heStar_coe k).symm
      rw [ZLattice.eq_gsoVec_add_sum bR i, hbStar_eq i, map_add, eStar.coord_apply,
        eStar.repr_self, Finsupp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        map_sum]
      have hsum0 : (∑ k ∈ Finset.Iio i, eStar.coord i (ZLattice.gsoMu bR i k •
          ZLattice.gsoVec bR k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k < i := Finset.mem_Iio.mp hk
        rw [hbStar_eq k, map_smul, smul_eq_mul, eStar.coord_apply, eStar.repr_self,
          Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki.ne'), mul_zero]
      rw [hsum0, add_zero]
    have hdet : eStar.det (Subtype.val ∘ ⇑b) = 1 := by
      have hfn : (Subtype.val ∘ ⇑b : Fin (Module.finrank ℝ V) → V) = ⇑(b.ofZLatticeBasis ℝ L) :=
        funext fun k ↦ (b.ofZLatticeBasis_apply ℝ L k).symm
      rw [hfn, eStar.det_apply]
      change M.det = 1
      rw [Matrix.det_of_isUpperTriangular hM_tri]
      exact Finset.prod_eq_one fun i _ ↦ hM_diag i
    rw [hdet, abs_one, one_mul] at hcov
    exact hcov.symm
  have hF_norm : ∀ r ∈ F, ‖r‖ ≤ Real.sqrt d / 2 := by
    intro r hr
    rw [hF_mem] at hr
    have hr_exp : r = ∑ i, eStar.repr r i • bStar i := by
      conv_lhs => rw [← eStar.sum_repr r]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [heStar_coe]
    have hsq : ‖r‖ ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
      rw [hr_exp, ← real_inner_self_eq_norm_sq, sum_inner]
      have hsum_sq : (∑ i, inner ℝ (eStar.repr r i • bStar i)
          (∑ j, eStar.repr r j • bStar j)) =
          ∑ i, (eStar.repr r i) ^ 2 * ‖bStar i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, ← mul_assoc, ← sq]
        · intro j _ hji
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            ZLattice.gsoVec_orthogonal bR hji.symm, mul_zero, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsum_sq]
      calc ∑ i : Fin (Module.finrank ℝ V), (eStar.repr r i) ^ 2 * ‖bStar i‖ ^ 2
          ≤ ∑ _ : Fin (Module.finrank ℝ V), (1 / 2 : ℝ) ^ 2 * 1 ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hri : |eStar.repr r i| ≤ 1 / 2 := abs_le.mpr ⟨(hr i).1, (hr i).2.le⟩
            have hsq1 : (eStar.repr r i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              rw [← sq_abs (eStar.repr r i)]
              exact pow_le_pow_left₀ (abs_nonneg _) hri 2
            have hsq2 : ‖bStar i‖ ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hbStar_le i) 2
            exact mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
        _ = (Module.finrank ℝ V : ℝ) / 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ = (d : ℝ) / 4 := by rw [hdim]
        _ = (Real.sqrt d / 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; norm_num
    have hrhs_nn : 0 ≤ Real.sqrt d / 2 := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg r) hrhs_nn two_ne_zero).mp hsq
  have hdisj : Pairwise (Disjoint on fun v : L ↦ (v : V) +ᵥ F) := by
    intro v₁ v₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro x ⟨r₁, hr₁, hxr₁⟩ ⟨r₂, hr₂, hxr₂⟩
    have hdiff : ((v₁ - v₂ : L) : V) = r₂ - r₁ := by
      have h1 : (v₁ : V) + r₁ = (v₂ : V) + r₂ := hxr₁.trans hxr₂.symm
      rw [Submodule.coe_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h1, add_comm])
    let k : Fin (Module.finrank ℝ V) → ℤ := b.repr (v₁ - v₂)
    have hk_ne : ∃ i, k i ≠ 0 := by
      by_contra! hall
      apply hne
      apply sub_eq_zero.mp
      rw [← b.sum_repr (v₁ - v₂)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show b.repr (v₁ - v₂) i = k i from rfl, hall i, zero_smul]
    let S : Finset (Fin (Module.finrank ℝ V)) := Finset.univ.filter fun i ↦ k i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hk_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin (Module.finrank ℝ V) := S.max' hS
    have hi₀_ne : k i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hi₀_max : ∀ j, i₀ < j → k j = 0 := by
      intro j hlt
      by_contra hj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      exact absurd (Finset.le_max' S j hjS) hlt.not_ge
    have hvec_exp : ((v₁ - v₂ : L) : V) = ∑ j, (k j : ℝ) • bR j := by
      have hvL : v₁ - v₂ = ∑ j, k j • b j := (b.sum_repr (v₁ - v₂)).symm
      calc ((v₁ - v₂ : L) : V) = L.subtype (∑ j, k j • b j) := congrArg L.subtype hvL
        _ = ∑ j, L.subtype (k j • b j) := map_sum L.subtype _ _
        _ = ∑ j, (k j : ℝ) • bR j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_zsmul L.subtype, ← Int.cast_smul_eq_zsmul ℝ]
            rfl
    have hinner_lhs : inner ℝ ((v₁ - v₂ : L) : V) (bStar i₀) =
        (k i₀ : ℝ) * ‖bStar i₀‖ ^ 2 := by
      rw [hvec_exp, sum_inner, Finset.sum_eq_single i₀]
      · rw [inner_smul_left, RCLike.conj_to_real, ZLattice.eq_gsoVec_add_sum bR i₀,
          inner_add_left, real_inner_self_eq_norm_sq, sum_inner]
        have htail : (∑ j ∈ Finset.Iio i₀, inner ℝ (ZLattice.gsoMu bR i₀ j • bStar j)
            (bStar i₀)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real,
            ZLattice.gsoVec_orthogonal bR (Finset.mem_Iio.mp hj).ne, mul_zero]
        rw [htail, add_zero]
      · intro j _ hji
        rcases hji.lt_or_gt with hlt | hgt
        · rw [inner_smul_left, RCLike.conj_to_real, ZLattice.eq_gsoVec_add_sum bR j,
            inner_add_left, ZLattice.gsoVec_orthogonal bR hlt.ne, zero_add, sum_inner]
          have htail : (∑ l ∈ Finset.Iio j, inner ℝ (ZLattice.gsoMu bR j l • bStar l)
              (bStar i₀)) = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            rw [inner_smul_left, RCLike.conj_to_real,
              ZLattice.gsoVec_orthogonal bR ((Finset.mem_Iio.mp hl).trans hlt).ne, mul_zero]
          rw [htail, mul_zero]
        · rw [hi₀_max j hgt, Int.cast_zero, zero_smul, inner_zero_left]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    have hinner_rhs : inner ℝ (r₂ - r₁) (bStar i₀) =
        (eStar.repr r₂ i₀ - eStar.repr r₁ i₀) * ‖bStar i₀‖ ^ 2 := by
      have hr_exp : r₂ - r₁ = ∑ j, (eStar.repr r₂ j - eStar.repr r₁ j) • bStar j := by
        conv_lhs => rw [← eStar.sum_repr (r₂ - r₁)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sub, FunLike.coe_sub, Pi.sub_apply, heStar_coe]
      rw [hr_exp, sum_inner, Finset.sum_eq_single i₀]
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      · intro j _ hji
        rw [inner_smul_left, RCLike.conj_to_real, ZLattice.gsoVec_orthogonal bR hji, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    have hnorm_pos : 0 < ‖bStar i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hbStar_ne i₀))
    have hcoeff_eq : (k i₀ : ℝ) = eStar.repr r₂ i₀ - eStar.repr r₁ i₀ := by
      have heq := congrArg (fun z : V ↦ inner ℝ z (bStar i₀)) hdiff
      rw [hinner_lhs, hinner_rhs] at heq
      exact mul_right_cancel₀ hnorm_pos.ne' heq
    have hr₁_mem := (hF_mem r₁).mp hr₁ i₀
    have hr₂_mem := (hF_mem r₂).mp hr₂ i₀
    have hlt1 : |(k i₀ : ℝ)| < 1 := by
      rw [hcoeff_eq, abs_lt]
      constructor <;> linarith [hr₁_mem.1, hr₁_mem.2, hr₂_mem.1, hr₂_mem.2]
    have hge1 : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀_ne
    linarith
  let s : Finset V := hfin.toFinset
  let R : ℝ := 1 + Real.sqrt d / 2
  have hR_pos : 0 < R := by positivity
  have hsub : (⋃ v ∈ s, v +ᵥ F) ⊆ Metric.closedBall (0 : V) R := by
    rintro x hx
    rw [Set.mem_iUnion₂] at hx
    rcases hx with ⟨v, hv, r, hr, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hvB : v ∈ Metric.closedBall (0 : V) 1 := (hfin.mem_toFinset.mp hv).1
    rw [Metric.mem_closedBall, dist_zero_right] at hvB
    exact (norm_add_le v r).trans (add_le_add hvB (hF_norm r hr))
  have hs_disj : (s : Set V).PairwiseDisjoint fun v ↦ v +ᵥ F := by
    intro v₁ hv₁ v₂ hv₂ hne
    have hv₁L : v₁ ∈ L := (hfin.mem_toFinset.mp hv₁).2
    have hv₂L : v₂ ∈ L := (hfin.mem_toFinset.mp hv₂).2
    exact hdisj (fun h ↦ hne (congrArg Subtype.val h : (⟨v₁, hv₁L⟩ : L).val = (⟨v₂, hv₂L⟩ : L).val))
  have hvol_union : (s.card : ℝ) * volume.real F ≤ volume.real (Metric.closedBall (0 : V) R) := by
    have hle : (∑ v ∈ s, volume (v +ᵥ F)) ≤ volume (Metric.closedBall (0 : V) R) := by
      rw [← measure_biUnion_finset hs_disj fun v _ ↦ hF_meas.const_vadd v]
      exact measure_mono hsub
    have hsum_eq : ∑ v ∈ s, volume (v +ᵥ F) = (s.card : ℝ≥0∞) * volume F := by
      simp [measure_vadd]
    rw [hsum_eq] at hle
    have hB_lt_top : volume (Metric.closedBall (0 : V) R) ≠ ⊤ :=
      (isCompact_closedBall (0 : V) R).measure_lt_top.ne
    have hreal := ENNReal.toReal_mono hB_lt_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def] at hreal
    exact hreal
  have hball_scale : Metric.closedBall (0 : V) R = R • Metric.closedBall (0 : V) 1 := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR_pos.ne', Metric.mem_closedBall,
      Metric.mem_closedBall, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR_pos), inv_mul_le_iff₀ hR_pos, mul_one]
  have hball_vol : volume.real (Metric.closedBall (0 : V) R) =
      R ^ d * volume.real (Metric.closedBall (0 : V) 1) := by
    rw [Measure.real, hball_scale, Measure.addHaar_smul volume R (Metric.closedBall (0 : V) 1),
      hdim, abs_of_pos (pow_pos hR_pos d), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR_pos.le d), ← measureReal_def]
  rw [hF_vol, hball_vol] at hvol_union
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact (le_div_iff₀ hcov_pos).mpr hvol_union

/-- **Babai-Reduced Ellipsoid Lattice-Point Bound**: for any `d ≥ 1`, linear equivalence
`T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)`, full discrete `ℤ`-lattice `L`,
and `ℝ`-linearly independent family `a : Fin d → EuclideanSpace ℝ (Fin d)` of vectors in
`{x | ‖T x‖ ≤ 1} ∩ L`, the lattice intersection `{x | ‖T x‖ ≤ 1} ∩ L` is finite and has
cardinality at most `(1 + Real.sqrt d / 2) ^ d * volume.real {x | ‖T x‖ ≤ 1} / covolume L`. -/
theorem card_ellipsoid_inter_le_babai {d : ℕ} (_hd : 1 ≤ d)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : Fin d → EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℝ a)
    (haL : ∀ i, a i ∈ L) (haE : ∀ i, ‖T (a i)‖ ≤ 1) :
    ({x : EuclideanSpace ℝ (Fin d) | ‖T x‖ ≤ 1} ∩ (L : Set (EuclideanSpace ℝ (Fin d)))).Finite ∧
      (({x : EuclideanSpace ℝ (Fin d) | ‖T x‖ ≤ 1} ∩
          (L : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) ≤
        (1 + Real.sqrt d / 2) ^ d *
          volume.real {x : EuclideanSpace ℝ (Fin d) | ‖T x‖ ≤ 1} /
            ZLattice.covolume L volume := by
  let V := EuclideanSpace ℝ (Fin d)
  let E : Set V := {x : V | ‖T x‖ ≤ 1}
  let L' : Submodule ℤ V := L.map (T.toLinearMap.restrictScalars ℤ)
  have hdim : Module.finrank ℝ V = d := finrank_euclideanSpace_fin
  let eIdx : Fin d ≃ Fin (Module.finrank ℝ V) := finCongr hdim.symm
  let a₀ : Fin (Module.finrank ℝ V) → V := a ∘ eIdx.symm
  have ha₀ : LinearIndependent ℝ a₀ := ha.comp eIdx.symm eIdx.symm.injective
  obtain ⟨b, -, -⟩ :=
    ZLattice.exists_basis_norm_sq_le_add_quarter_sum_of_linearIndependent
      L ha₀ fun i ↦ haL (eIdx.symm i)
  let bR : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := b.ofZLatticeBasis ℝ L
  let bR' : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := bR.map T
  have hL'_span : L' = Submodule.span ℤ (Set.range bR') := by
    have hL_span : L = Submodule.span ℤ (Set.range fun i ↦ (b i : V)) := by
      have hmap := congrArg (Submodule.map L.subtype) b.span_eq
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at hmap
      exact hmap.symm
    rw [show L' = L.map (T.toLinearMap.restrictScalars ℤ) from rfl, hL_span,
      Submodule.map_span, ← Set.range_comp]
    congr 1
    have hfn : ((T.toLinearMap.restrictScalars ℤ) ∘ fun i ↦ (b i : V)) = ⇑bR' := by
      funext i
      change T (b i : V) = bR' i
      rw [Basis.map_apply, show bR i = (b i : V) from b.ofZLatticeBasis_apply ℝ L i]
    rw [hfn]
  have : DiscreteTopology L' := by rw [hL'_span]; infer_instance
  have : IsZLattice ℝ L' := ⟨by rw [hL'_span]; exact ZSpan.span_top bR'⟩
  have hT_bij : Set.BijOn T (E ∩ (L : Set V)) (Metric.closedBall (0 : V) 1 ∩ (L' : Set V)) := by
    refine ⟨?_, T.injective.injOn, ?_⟩
    · rintro x ⟨hxE, hxL⟩
      refine ⟨?_, x, hxL, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hxE
    · rintro y ⟨hyB, x, hxL, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hyB
      exact ⟨x, ⟨hyB, hxL⟩, rfl⟩
  have ha' : LinearIndependent ℝ (T ∘ a) := ha.map' T.toLinearMap (LinearEquiv.ker T)
  have ha'L : ∀ i, T (a i) ∈ L' := fun i ↦ ⟨a i, haL i, rfl⟩
  have ha'B : ∀ i, ‖T (a i)‖ ≤ 1 := haE
  obtain ⟨hfin', hcard'⟩ := closedBall_inter_le_babai_aux L' ha' ha'L ha'B
  have hfin : (E ∩ (L : Set V)).Finite :=
    Set.Finite.of_finite_image (hT_bij.image_eq ▸ hfin') hT_bij.injOn
  have hncard : (E ∩ (L : Set V)).ncard = (Metric.closedBall (0 : V) 1 ∩ (L' : Set V)).ncard := by
    rw [← hT_bij.image_eq, Set.ncard_image_of_injective _ T.injective]
  have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 := by
    intro h0
    have hunit : IsUnit (LinearMap.det T.toLinearMap) := by
      rw [← LinearEquiv.coe_det]
      exact Units.isUnit _
    exact hunit.ne_zero h0
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_pos.mpr hdet_ne
  have hball_vol : volume.real (Metric.closedBall (0 : V) 1) =
      |LinearMap.det T.toLinearMap| * volume.real E := by
    have himg : Metric.closedBall (0 : V) 1 = T.toLinearMap '' E := by
      ext y
      constructor
      · intro hy
        refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        change ‖T (T.symm y)‖ ≤ 1
        rwa [T.apply_symm_apply]
      · rintro ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hx
    rw [Measure.real, himg, Measure.addHaar_image_linearMap volume T.toLinearMap E,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  have hcov' :
      ZLattice.covolume L' volume = |LinearMap.det T.toLinearMap| * ZLattice.covolume L volume := by
    have hF_dom : IsAddFundamentalDomain L (ZSpan.fundamentalDomain bR) volume :=
      ZLattice.isAddFundamentalDomain b volume
    let eL : L ≃ₗ[ℤ] L' :=
      { toFun := fun x ↦ ⟨T x, (x : V), x.property, rfl⟩
        invFun := fun y ↦ ⟨T.symm y, by
          rcases y.property with ⟨x, hx, hxy⟩
          have heq : T.symm (y : V) = x := by
            rw [← hxy]
            exact T.symm_apply_apply x
          rwa [heq]⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add T (x₁ : V) (x₂ : V))
        map_smul' := fun c x ↦ Subtype.ext (map_zsmul T c (x : V))
        left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply (x : V))
        right_inv := fun y ↦ Subtype.ext (T.apply_symm_apply (y : V)) }
    let b' : Module.Basis (Fin (Module.finrank ℝ V)) ℤ L' := b.map eL
    have hbR'_eq : bR' = b'.ofZLatticeBasis ℝ L' := by
      ext i : 2
      rw [Basis.map_apply, b.ofZLatticeBasis_apply ℝ L i, b'.ofZLatticeBasis_apply ℝ L' i]
      rfl
    have hF'_dom : IsAddFundamentalDomain L' (ZSpan.fundamentalDomain bR') volume := by
      rw [hbR'_eq]
      exact ZLattice.isAddFundamentalDomain b' volume
    have hF_img : ZSpan.fundamentalDomain bR' = T.toLinearMap '' ZSpan.fundamentalDomain bR := by
      ext y
      constructor
      · intro hy
        refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
        rw [ZSpan.mem_fundamentalDomain] at hy ⊢
        intro i
        simpa [bR', Basis.map_repr] using hy i
      · rintro ⟨x, hx, rfl⟩
        rw [ZSpan.mem_fundamentalDomain] at hx ⊢
        intro i
        simpa [bR', Basis.map_repr] using hx i
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L' volume hF'_dom,
      ZLattice.covolume_eq_measure_fundamentalDomain L volume hF_dom,
      Measure.real, hF_img, Measure.addHaar_image_linearMap volume T.toLinearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  refine ⟨hfin, ?_⟩
  rw [hncard]
  refine hcard'.trans_eq ?_
  rw [hball_vol, hcov']
  dsimp only [E]
  field_simp [hdet_pos.ne']
  rfl

end BabaiEllipsoid

/-! ## Fiber-Projection Volume Inequalities and Unit-Ball Asymptotics -/

section FiberAndBall

/-- **Convex Body Cone-Slice Volume Inequality**: for any `d : ℕ`, compact convex set
`K : Set (ℝ × EuclideanSpace ℝ (Fin d))`, and `a ≤ b` with `(a, 0) ∈ K` and `(b, 0) ∈ K`,
`((b - a) / (d + 1 : ℝ)) * volume.real (Prod.snd '' K) ≤ volume.real K`. -/
theorem volume_convex_ge_fiber_proj {d : ℕ}
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {a b : ℝ} (hab : a ≤ b) (ha : (a, (0 : EuclideanSpace ℝ (Fin d))) ∈ K)
    (hb : (b, (0 : EuclideanSpace ℝ (Fin d))) ∈ K) :
    ((b - a) / (d + 1 : ℝ)) * volume.real (Prod.snd '' K) ≤ volume.real K := by
  let V := EuclideanSpace ℝ (Fin d)
  let P : Set V := Prod.snd '' K
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [sub_self, zero_div, zero_mul]
    exact measureReal_nonneg
  set L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab_lt
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have _hP_compact : IsCompact P := hK_compact.image continuous_snd
  have hK_lt_top : volume K < ⊤ := hK_compact.measure_lt_top
  let g : V → ℝ≥0∞ := fun y ↦ volume {t : ℝ | (t, y) ∈ K}
  have hg_meas : Measurable g := by
    have hK_swap : MeasurableSet (Prod.swap ⁻¹' K) := hK_meas.preimage measurable_swap
    simpa [g, Set.preimage] using measurable_measure_prodMk_left hK_swap
  have hvolK : volume K = ∫⁻ y : V, g y ∂volume := by
    rw [Measure.volume_eq_prod ℝ V, Measure.prod_apply_symm hK_meas]
    rfl
  let f : V × ℝ → ℝ≥0∞ := fun p ↦
    (Set.Ioo (0 : ℝ) L).indicator (fun h ↦ if ENNReal.ofReal h ≤ g p.1 then 1 else 0) p.2
  have hf_meas : Measurable f := by
    have hS : MeasurableSet {p : V × ℝ | ENNReal.ofReal p.2 ≤ g p.1} :=
      measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) (hg_meas.comp measurable_fst)
    have hcond : Measurable fun p : V × ℝ ↦
        if ENNReal.ofReal p.2 ≤ g p.1 then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite hS measurable_const measurable_const
    have hf_eq : f = (Set.univ ×ˢ Set.Ioo (0 : ℝ) L).indicator
        (fun p : V × ℝ ↦ if ENNReal.ofReal p.2 ≤ g p.1 then 1 else 0) := by
      ext p
      by_cases hp : p.2 ∈ Set.Ioo (0 : ℝ) L <;> simp [f, hp]
    rw [hf_eq]
    exact hcond.indicator (MeasurableSet.univ.prod measurableSet_Ioo)
  have htonelli1 : ∫⁻ p : V × ℝ, f p ∂(volume.prod volume) ≤ volume K := by
    rw [lintegral_prod f hf_meas.aemeasurable, hvolK]
    refine lintegral_mono fun y ↦ ?_
    by_cases htop : g y = ⊤
    · rw [htop]
      exact le_top
    · have hsub : {h : ℝ | h ∈ Set.Ioo (0 : ℝ) L ∧ ENNReal.ofReal h ≤ g y} ⊆
          Set.Ioc (0 : ℝ) (g y).toReal := by
        intro h hh
        refine ⟨hh.1.1, ?_⟩
        exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hh.2
      calc ∫⁻ h : ℝ, f (y, h) ∂volume
          = volume {h : ℝ | h ∈ Set.Ioo (0 : ℝ) L ∧ ENNReal.ofReal h ≤ g y} := by
            have heq : (fun h ↦ f (y, h)) =
                {h : ℝ | h ∈ Set.Ioo (0 : ℝ) L ∧ ENNReal.ofReal h ≤ g y}.indicator 1 := by
              ext h
              dsimp only [f]
              rw [Set.indicator_apply, Set.indicator_apply]
              by_cases h1 : h ∈ Set.Ioo (0 : ℝ) L
              · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
                by_cases h2 : ENNReal.ofReal h ≤ g y
                · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
                    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h1, h2⟩ hn)]; rfl
                · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
                    ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2 h2)]
              · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
                  ite_eq_right_iff.mpr (fun hp ↦ absurd hp.1 h1)]
            rw [heq, lintegral_indicator_one]
            exact measurableSet_Ioo.inter
              (measurableSet_le ENNReal.measurable_ofReal measurable_const)
        _ ≤ volume (Set.Ioc (0 : ℝ) (g y).toReal) := measure_mono hsub
        _ = ENNReal.ofReal (g y).toReal := by rw [Real.volume_Ioc, sub_zero]
        _ = g y := ENNReal.ofReal_toReal htop
  have hslice_sub : ∀ h ∈ Set.Ioo (0 : ℝ) L,
      (1 - h / L) • P ⊆ {y : V | ENNReal.ofReal h ≤ g y} := by
    intro h hh y' hy'
    set s : ℝ := h / L
    have hs_pos : 0 < s := div_pos hh.1 hL_pos
    have hs_lt : s < 1 := (div_lt_one hL_pos).mpr hh.2
    have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs_lt
    rcases hy' with ⟨y, hyP, rfl⟩
    rcases hyP with ⟨⟨t_y, y_orig⟩, hty, hy_eq⟩
    dsimp only at hy_eq
    subst hy_eq
    have hA : (s * a + (1 - s) * t_y, (1 - s) • y_orig) ∈ K := by
      have hconv := hK_conv ha hty hs_pos.le h1ms_pos.le (by ring)
      simpa [Prod.smul_mk, smul_eq_mul, smul_zero, zero_add] using hconv
    have hB : (s * b + (1 - s) * t_y, (1 - s) • y_orig) ∈ K := by
      have hconv := hK_conv hb hty hs_pos.le h1ms_pos.le (by ring)
      simpa [Prod.smul_mk, smul_eq_mul, smul_zero, zero_add] using hconv
    have hIcc_sub : Set.Icc (s * a + (1 - s) * t_y) (s * b + (1 - s) * t_y) ⊆
        {t : ℝ | (t, (1 - s) • y_orig) ∈ K} := by
      intro t ht
      let α : ℝ := (s * b + (1 - s) * t_y - t) / (s * L)
      let β : ℝ := (t - (s * a + (1 - s) * t_y)) / (s * L)
      have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht.2) (mul_pos hs_pos hL_pos).le
      have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht.1) (mul_pos hs_pos hL_pos).le
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        have hsL : s * L ≠ 0 := (mul_pos hs_pos hL_pos).ne'
        field_simp [hsL]
        simp only [L]; ring
      have hpt : (t, (1 - s) • y_orig) =
          α • (s * a + (1 - s) * t_y, (1 - s) • y_orig) +
            β • (s * b + (1 - s) * t_y, (1 - s) • y_orig) := by
        ext
        · change t = α * (s * a + (1 - s) * t_y) + β * (s * b + (1 - s) * t_y)
          dsimp [α, β]
          have hsL : s * L ≠ 0 := (mul_pos hs_pos hL_pos).ne'
          field_simp [hsL]
          simp only [L]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, ← add_smul, hαβ, one_smul]
      change (t, (1 - s) • y_orig) ∈ K
      rw [hpt]
      exact hK_conv hA hB hα hβ hαβ
    have hvol_Icc : volume (Set.Icc (s * a + (1 - s) * t_y) (s * b + (1 - s) * t_y)) =
        ENNReal.ofReal h := by
      rw [Real.volume_Icc]
      have hlen : s * b + (1 - s) * t_y - (s * a + (1 - s) * t_y) = h := by
        have hsL : s * L = h := div_mul_cancel₀ h hL_pos.ne'
        calc s * b + (1 - s) * t_y - (s * a + (1 - s) * t_y) = s * (b - a) := by ring
          _ = s * L := rfl
          _ = h := hsL
      rw [hlen]
    exact hvol_Icc ▸ measure_mono hIcc_sub
  have htonelli2 : ENNReal.ofReal (L / (d + 1 : ℝ)) * volume P ≤
      ∫⁻ p : V × ℝ, f p ∂(volume.prod volume) := by
    rw [lintegral_prod_symm f hf_meas.aemeasurable]
    have hinner : ∀ h ∈ Set.Ioo (0 : ℝ) L,
        ENNReal.ofReal ((1 - h / L) ^ d) * volume P ≤ ∫⁻ y : V, f (y, h) ∂volume := by
      intro h hh
      have heq : (fun y ↦ f (y, h)) = {y : V | ENNReal.ofReal h ≤ g y}.indicator 1 := by
        ext y
        by_cases hy : ENNReal.ofReal h ≤ g y <;> simp [f, hh, hy]
      rw [heq, lintegral_indicator_one (measurableSet_le measurable_const hg_meas)]
      have hsmul_vol : volume ((1 - h / L) • P) = ENNReal.ofReal ((1 - h / L) ^ d) * volume P := by
        rw [Measure.addHaar_smul volume (1 - h / L) P, finrank_euclideanSpace_fin]
        have hnn : 0 ≤ (1 - h / L) ^ d :=
          pow_nonneg (sub_nonneg.mpr ((div_le_one hL_pos).mpr hh.2.le)) d
        rw [abs_of_nonneg hnn]
      rw [← hsmul_vol]
      exact measure_mono (hslice_sub h hh)
    have hmono_int :
        (∫⁻ h in Set.Ioo (0 : ℝ) L, ENNReal.ofReal ((1 - h / L) ^ d) * volume P ∂volume) ≤
          ∫⁻ h : ℝ, ∫⁻ y : V, f (y, h) ∂volume ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun h ↦ ?_
      by_cases hh : h ∈ Set.Ioo (0 : ℝ) L
      · simp only [Set.indicator_of_mem hh]
        exact hinner h hh
      · simp [Set.indicator_of_notMem hh]
    refine le_trans ?_ hmono_int
    rw [lintegral_mul_const _ (by fun_prop)]
    have hint_eq : ∫⁻ h in Set.Ioo (0 : ℝ) L, ENNReal.ofReal ((1 - h / L) ^ d) ∂volume =
        ENNReal.ofReal (L / (d + 1 : ℝ)) := by
      have hIoc : ∫⁻ h in Set.Ioo (0 : ℝ) L, ENNReal.ofReal ((1 - h / L) ^ d) ∂volume =
          ∫⁻ h in Set.Ioc (0 : ℝ) L, ENNReal.ofReal ((1 - h / L) ^ d) ∂volume :=
        setLIntegral_congr Ioo_ae_eq_Ioc
      rw [hIoc]
      have hcont : ContinuousOn (fun h : ℝ ↦ (1 - h / L) ^ d) (Set.Icc 0 L) := by fun_prop
      have hint_boch : IntegrableOn (fun h : ℝ ↦ (1 - h / L) ^ d) (Set.Ioc 0 L) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) L)] (fun h : ℝ ↦ (1 - h / L) ^ d) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
        exact pow_nonneg (sub_nonneg.mpr ((div_le_one hL_pos).mpr hh.2)) d
      rw [← ofReal_integral_eq_lintegral_ofReal hint_boch hnn,
        ← intervalIntegral.integral_of_le hL_pos.le]
      congr 1
      rw [intervalIntegral.integral_comp_sub_div (fun u : ℝ ↦ u ^ d) hL_pos.ne' 1,
        div_self hL_pos.ne', zero_div, sub_zero, sub_self, intervalIntegral.integral_symm,
        smul_eq_mul, integral_pow, zero_pow (Nat.succ_ne_zero d), one_pow]
      ring
    rw [hint_eq]
  have hle_enn : ENNReal.ofReal (L / (d + 1 : ℝ)) * volume P ≤ volume K :=
    htonelli2.trans htonelli1
  have hreal := ENNReal.toReal_mono hK_lt_top.ne hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def, ← measureReal_def] at hreal
  exact hreal

/-- **Symmetric Convex Body Cone-Slice Volume Inequality**: for any `d : ℕ`, compact
origin-symmetric convex set `K : Set (ℝ × EuclideanSpace ℝ (Fin d))`, and `ℓ₀ ≥ 0` with
`(ℓ₀, 0) ∈ K`, `(2 * ℓ₀ / (d + 1 : ℝ)) * volume.real (Prod.snd '' K) ≤ volume.real K`. -/
theorem volume_convex_symm_ge_fiber_proj {d : ℕ}
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_symm : ∀ p ∈ K, -p ∈ K) {ℓ₀ : ℝ} (hℓ₀_nonneg : 0 ≤ ℓ₀)
    (hℓ₀ : (ℓ₀, (0 : EuclideanSpace ℝ (Fin d))) ∈ K) :
    (2 * ℓ₀ / (d + 1 : ℝ)) * volume.real (Prod.snd '' K) ≤ volume.real K := by
  have hneg : (-ℓ₀, (0 : EuclideanSpace ℝ (Fin d))) ∈ K := by
    simpa using hK_symm (ℓ₀, 0) hℓ₀
  have h := volume_convex_ge_fiber_proj hK_compact hK_conv (neg_le_self hℓ₀_nonneg) hneg hℓ₀
  simpa only [sub_neg_eq_add, two_mul] using h

private lemma factorial_ge_div_exp_pow (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · simp
  have hexp := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hexp_eq : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_natCast_mul, mul_one]
  rw [hexp_eq, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hexp
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n), mul_comm (n.factorial : ℝ)]
  exact hexp

private lemma gamma_nat_add_three_halves (m : ℕ) :
    Real.Gamma ((m : ℝ) + 3 / 2) =
      (Real.sqrt Real.pi / 2) * ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) + 1 / 2) := by
  induction m with
  | zero =>
    norm_num
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  | succ m ih =>
    have hne : (m : ℝ) + 3 / 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 by ring,
      Real.Gamma_add_one hne, ih, Finset.prod_Icc_succ_top (Nat.succ_pos m)]
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 / 2 = (m : ℝ) + 3 / 2 by ring]
    ring

private lemma prod_Icc_mul_succ (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * ((j : ℝ) + 1)) =
      (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  · induction m with
    | zero => simp
    | succ k ihk =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), Nat.factorial_succ,
        Nat.cast_mul, ihk]
      push_cast; ring
  · induction m with
    | zero => simp
    | succ k ihk =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), Nat.factorial_succ,
        Nat.cast_mul, ihk]
      push_cast; ring

/-- **Explicit Upper Bound on Euclidean Unit-Ball Volume**: for every `d ≥ 1`,
`volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) ≤
  (4 * Real.pi * Real.exp 1 / d) ^ ((d : ℝ) / 2)`. -/
theorem volume_real_euclideanUnitBall_le {d : ℕ} (hd : 1 ≤ d) :
    volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) ≤
      (4 * Real.pi * Real.exp 1 / d) ^ ((d : ℝ) / 2) := by
  rw [ConvexBody.volume_real_euclideanUnitBall d]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgamma_lower : ((d : ℝ) / (4 * Real.exp 1)) ^ ((d : ℝ) / 2) ≤
      Real.Gamma ((d : ℝ) / 2 + 1) := by
    by_cases hd1 : d = 1
    · subst hd1
      have hpi_e : 1 ≤ Real.pi * Real.exp 1 := by
        have hpi3 : 3 < Real.pi := Real.pi_gt_three
        have he2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have hsq : ((1 : ℝ) / (4 * Real.exp 1)) ≤ (Real.Gamma ((1 : ℝ) / 2 + 1)) ^ 2 := by
        rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
          show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq, mul_pow, div_pow, Real.sq_sqrt Real.pi_nonneg]
        norm_num
        rw [inv_mul_le_iff₀ (Real.exp_pos 1)]
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_eq_rpow, Real.sqrt_sq (Real.Gamma_pos_of_pos (by norm_num)).le] at hsqrt
      simpa using hsqrt
    · by_cases hd2 : d = 2
      · subst hd2
        have he1 : 1 ≤ 2 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        norm_num
        rw [div_le_one (by positivity)]
        linarith
      · have hd3 : 3 ≤ d := by omega
        rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_ge : 2 ≤ m := by omega
          have hd_eq : d = 2 * m := by omega
          have hexp_eq : (d : ℝ) / 2 = (m : ℝ) := by rw [hd_eq]; push_cast; ring
          have hd_real : (d : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hd_eq
          rw [hexp_eq, Real.Gamma_nat_eq_factorial, hd_real]
          calc (2 * (m : ℝ) / (4 * Real.exp 1)) ^ (m : ℝ)
              = ((m : ℝ) / (2 * Real.exp 1)) ^ m := by
                rw [Real.rpow_natCast]
                congr 1; ring
            _ ≤ ((m : ℝ) / Real.exp 1) ^ m := by
                refine pow_le_pow_left₀ (by positivity) ?_ m
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (Real.exp_pos 1)
                  (by linarith [Real.exp_pos 1])
            _ ≤ (m.factorial : ℝ) := factorial_ge_div_exp_pow m
        · have hm_ge : 1 ≤ m := by omega
          have hsq : ((d : ℝ) / (4 * Real.exp 1)) ^ d ≤
              (Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2 := by
            have hd_half : (d : ℝ) / 2 + 1 = (m : ℝ) + 3 / 2 := by
              rw [hm]; push_cast; ring
            rw [hd_half, gamma_nat_add_three_halves m, mul_pow, div_pow, div_pow,
              Real.sq_sqrt Real.pi_nonneg, ← Finset.prod_pow]
            have hprod_ge : ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * ((j : ℝ) + 1)) ≤
                ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) + 1 / 2) ^ 2 := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
              have _hdiff : ((j : ℝ) + 1 / 2) ^ 2 - (j : ℝ) * ((j : ℝ) + 1) = 1 / 4 := by ring
              linarith
            have hprod_fact : ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * ((j : ℝ) + 1)) =
                (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := prod_Icc_mul_succ m
            have hfact_mul :
                ((m : ℝ) / Real.exp 1) ^ m * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) ≤
                  (m.factorial : ℝ) * ((m + 1).factorial : ℝ) :=
              mul_le_mul (factorial_ge_div_exp_pow m) (factorial_ge_div_exp_pow (m + 1))
                (by positivity) (by positivity)
            have hm_ge_d3 : (d : ℝ) / 3 ≤ (m : ℝ) := by
              have : d ≤ 3 * m := by omega
              have hR : (d : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
              linarith
            have hm1_ge_d3 : (d : ℝ) / 3 ≤ ((m + 1 : ℕ) : ℝ) := by
              have : d ≤ 3 * (m + 1) := by omega
              have hR : (d : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            have hd3_pow : ((d : ℝ) / (3 * Real.exp 1)) ^ d ≤
                ((m : ℝ) / Real.exp 1) ^ m * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
              have h1 : ((d : ℝ) / (3 * Real.exp 1)) ^ m ≤ ((m : ℝ) / Real.exp 1) ^ m := by
                refine pow_le_pow_left₀ (by positivity) ?_ m
                rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
                calc (d : ℝ) * Real.exp 1 = 3 * ((d : ℝ) / 3) * Real.exp 1 := by ring
                  _ ≤ 3 * (m : ℝ) * Real.exp 1 := by gcongr
                  _ = (m : ℝ) * (3 * Real.exp 1) := by ring
              have h2 : ((d : ℝ) / (3 * Real.exp 1)) ^ (m + 1) ≤
                  (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
                refine pow_le_pow_left₀ (by positivity) ?_ (m + 1)
                rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
                calc (d : ℝ) * Real.exp 1 = 3 * ((d : ℝ) / 3) * Real.exp 1 := by ring
                  _ ≤ 3 * ((m + 1 : ℕ) : ℝ) * Real.exp 1 := by gcongr
                  _ = ((m + 1 : ℕ) : ℝ) * (3 * Real.exp 1) := by ring
              have hd_split : d = m + (m + 1) := by omega
              calc ((d : ℝ) / (3 * Real.exp 1)) ^ d
                  = ((d : ℝ) / (3 * Real.exp 1)) ^ (m + (m + 1)) := by rw [← hd_split]
                _ = ((d : ℝ) / (3 * Real.exp 1)) ^ m *
                      ((d : ℝ) / (3 * Real.exp 1)) ^ (m + 1) := pow_add _ _ _
                _ ≤ ((m : ℝ) / Real.exp 1) ^ m *
                      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
            have hpi_43 : 1 ≤ (Real.pi / 4) * (4 / 3 : ℝ) ^ d := by
              have hpow : (4 / 3 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ d :=
                pow_le_pow_right₀ (by norm_num) hd3
              have hpi3 : 3 < Real.pi := Real.pi_gt_three
              nlinarith
            calc (d : ℝ) ^ d / (4 * Real.exp 1) ^ d
                = ((d : ℝ) / (4 * Real.exp 1)) ^ d := (div_pow _ _ d).symm
              _ ≤ ((Real.pi / 4) * (4 / 3 : ℝ) ^ d) * ((d : ℝ) / (4 * Real.exp 1)) ^ d :=
                  le_mul_of_one_le_left (by positivity) hpi_43
              _ = (Real.pi / 4) * ((d : ℝ) / (3 * Real.exp 1)) ^ d := by
                  rw [mul_assoc, ← mul_pow]
                  congr 2; ring
              _ ≤ (Real.pi / 4) * (((m : ℝ) / Real.exp 1) ^ m *
                    (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by gcongr
              _ ≤ (Real.pi / 4) * ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by gcongr
              _ = (Real.pi / 4) * ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * ((j : ℝ) + 1)) := by
                  rw [hprod_fact]
              _ ≤ (Real.pi / 2 ^ 2) * ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) + 1 / 2) ^ 2 := by
                  norm_num; exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
          have hrhs_nn : 0 ≤ Real.Gamma ((d : ℝ) / 2 + 1) :=
            (Real.Gamma_pos_of_pos (by positivity)).le
          have h1 := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (Real.Gamma _), ← Real.rpow_mul hrhs_nn] at h1
          norm_num at h1
          simpa [div_eq_mul_inv] using h1
  have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [div_le_iff₀ hgamma_pos]
  calc Real.pi ^ ((d : ℝ) / 2)
      = (4 * Real.pi * Real.exp 1 / d) ^ ((d : ℝ) / 2) *
          ((d : ℝ) / (4 * Real.exp 1)) ^ ((d : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [hd_pos.ne']
    _ ≤ (4 * Real.pi * Real.exp 1 / d) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) := by
        gcongr

end FiberAndBall

/-! ## Sublattice Covolume Monotonicity -/

section SublatticeCovolume

/-- **Strict Sublattice Covolume Index Bound**: if `L₁ < L₂` are full discrete `ℤ`-lattices in a
finite-dimensional real inner product space `E`, then `2 * covolume L₂ ≤ covolume L₁`. -/
theorem two_mul_covolume_le_of_strict_sublattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L₁ L₂ : Submodule ℤ E) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ < L₂) :
    2 * ZLattice.covolume L₂ volume ≤ ZLattice.covolume L₁ volume := by
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ h.le
  have hpos1 : 0 < ZLattice.covolume L₁ volume := ZLattice.covolume_pos L₁ volume
  have hpos2 : 0 < ZLattice.covolume L₂ volume := ZLattice.covolume_pos L₂ volume
  have hidx_ne : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hdiv
    exact (div_pos hpos1 hpos2).ne' hdiv
  have hcard_eq : Nat.card (L₂ ⧸ L₁.submoduleOf L₂) =
      L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := rfl
  have hfin : Finite (L₂ ⧸ L₁.submoduleOf L₂) :=
    Nat.finite_of_card_ne_zero (hcard_eq.symm ▸ hidx_ne)
  obtain ⟨x, hx₂, hx₁⟩ := exists_mem_notMem_of_lt h
  let q0 : L₂ ⧸ L₁.submoduleOf L₂ := 0
  let qx : L₂ ⧸ L₁.submoduleOf L₂ := Submodule.Quotient.mk ⟨x, hx₂⟩
  have hne : qx ≠ q0 := by
    intro heq
    dsimp [q0, qx] at heq
    rw [Submodule.Quotient.mk_eq_zero] at heq
    exact hx₁ heq
  have hcard_ge : 2 ≤ Nat.card (L₂ ⧸ L₁.submoduleOf L₂) := by
    have : Nontrivial (L₂ ⧸ L₁.submoduleOf L₂) := ⟨⟨qx, q0, hne⟩⟩
    exact Finite.one_lt_card
  have hidx_ge : (2 : ℝ) ≤ (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    exact_mod_cast (hcard_eq ▸ hcard_ge)
  rw [← hdiv] at hidx_ge
  exact (le_div_iff₀ hpos2).mp hidx_ge

/-- For any full discrete sublattice `L ≤ ℤᵈ`, `covolume L` equals the positive integer index
`[ℤᵈ : L]`. -/
theorem covolume_eq_relIndex_of_le_euclideanColLattice_one {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : L ≤ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice) :
    ZLattice.covolume L volume =
      (L.toAddSubgroup.relIndex
        (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice.toAddSubgroup : ℝ) := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp
  have : DiscreteTopology (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice h1
  have : IsZLattice ℝ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
    Matrix.isZLattice_euclideanColLattice h1
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex'
    L (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice h
  rw [Matrix.covolume_euclideanColLattice_one d, div_one] at hdiv
  exact hdiv

/-- Any full discrete sublattice `L ≤ ℤᵈ` has covolume at least `1`. -/
theorem one_le_covolume_of_le_euclideanColLattice_one {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : L ≤ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice) :
    1 ≤ ZLattice.covolume L volume := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp
  have : DiscreteTopology (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice h1
  have : IsZLattice ℝ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
    Matrix.isZLattice_euclideanColLattice h1
  rw [← Matrix.covolume_euclideanColLattice_one d]
  exact ZLattice.covolume_le_covolume_of_le h

end SublatticeCovolume

end

end PaperLib.ZLattice
