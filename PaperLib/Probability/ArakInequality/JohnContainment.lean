module

public import PaperLib.Probability.ArakInequality.Progressions
public import Mathlib.Algebra.Module.ZLattice.Basic

import PaperLib.NumberTheory.GeometryOfNumbers.BabaiBasis
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# John-Type Symmetric Progression Containment in Euclidean Lattices

Proves Tao--Vu's John-type symmetric progression containment theorem
(`ProbabilityTheory.exists_john_symmGAP_lattice_containment`) with explicit constant $c_1 = 2$
under standard Lean axioms, combining John's maximum-volume ellipsoid (`TauCeti`), Minkowski's
second theorem on successive minima (`TauCeti`), and Babai/Mahler lattice basis reduction
(`PaperLib.NumberTheory.GeometryOfNumbers.BabaiBasis`).

## Main declarations

* `ProbabilityTheory.exists_john_symmGAP_lattice_containment`: for any compact convex symmetric body
  $V \subseteq \mathbb{R}^r$ with nonempty interior, any full-rank discrete $\mathbb{Z}$-lattice
  $\Lambda \subseteq \mathbb{R}^r$, and $t = (2 r)^{3r/2} > 0$, there exists a symmetric GAP
  $P$ of rank $l \le r$ with $\mathbb{R}$-linearly independent generators in $\Lambda \cap (r \cdot
  V)$
  such that $\mathrm{Image}(P) \subseteq V \cap \Lambda \subseteq \mathrm{Image}(P^t) \subseteq
  t \cdot V$.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

section JohnContainmentHelpers

private structure GaugeVec (l : ℕ) (V : Set (EuclideanSpace ℝ (Fin l))) where
  val : EuclideanSpace ℝ (Fin l)

private def gaugeVecEquiv (l : ℕ) (V : Set (EuclideanSpace ℝ (Fin l))) :
    GaugeVec l V ≃ EuclideanSpace ℝ (Fin l) where
  toFun := GaugeVec.val
  invFun := GaugeVec.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instAddCommGroupGaugeVec (l : ℕ) (V : Set (EuclideanSpace ℝ (Fin l))) :
    AddCommGroup (GaugeVec l V) :=
  (gaugeVecEquiv l V).addCommGroup

private def gaugeVecAddEquiv (l : ℕ) (V : Set (EuclideanSpace ℝ (Fin l))) :
    GaugeVec l V ≃+ EuclideanSpace ℝ (Fin l) where
  toEquiv := gaugeVecEquiv l V
  map_add' _ _ := rfl

private instance instModuleGaugeVec (l : ℕ) (V : Set (EuclideanSpace ℝ (Fin l))) :
    Module ℝ (GaugeVec l V) :=
  (gaugeVecAddEquiv l V).module ℝ

private def gaugeVecLinearEquiv (l : ℕ) (V : Set (EuclideanSpace ℝ (Fin l))) :
    EuclideanSpace ℝ (Fin l) ≃ₗ[ℝ] GaugeVec l V :=
  (gaugeVecAddEquiv l V).symm.linearEquiv ℝ

private lemma balanced_of_convex_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Set E} (hV_conv : Convex ℝ V) (h0V : (0 : E) ∈ V) (hV_symm : ∀ x ∈ V, -x ∈ V) :
    Balanced ℝ V := by
  rintro r hr x ⟨y, hy, rfl⟩
  rw [Real.norm_eq_abs] at hr
  rcases le_total 0 r with hr0 | hr0
  · have hr1 : r ≤ 1 := (abs_of_nonneg hr0).symm ▸ hr
    have hmem := hV_conv hy h0V hr0 (sub_nonneg.mpr hr1) (add_sub_cancel r 1)
    simpa using hmem
  · have hnr0 : 0 ≤ -r := neg_nonneg.mpr hr0
    have hnr1 : -r ≤ 1 := (abs_of_nonpos hr0).symm ▸ hr
    have hmem := hV_conv (hV_symm y hy) h0V hnr0 (sub_nonneg.mpr hnr1) (add_sub_cancel (-r) 1)
    simpa [smul_neg, neg_smul] using hmem

private lemma exists_linearEquiv_ball_sandwich_sqrt_dim {l : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin l))} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hV_symm : ∀ x ∈ V, -x ∈ V) (h0_int : (0 : EuclideanSpace ℝ (Fin l)) ∈ interior V) :
    ∃ T : EuclideanSpace ℝ (Fin l) ≃L[ℝ] EuclideanSpace ℝ (Fin l),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 ⊆ T '' V ∧
        T '' V ⊆ Metric.closedBall 0 (Real.sqrt l) := by
  let _ : Norm (GaugeVec l V) := ⟨fun x ↦ gauge V x.val⟩
  have h0V : (0 : EuclideanSpace ℝ (Fin l)) ∈ V := interior_subset h0_int
  have hV_nhds : V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin l)) := mem_interior_iff_mem_nhds.mp h0_int
  have hV_abs : Absorbent ℝ V := absorbent_nhds_zero hV_nhds
  have hV_bal : Balanced ℝ V := balanced_of_convex_symm hV_conv h0V hV_symm
  have hV_bdd : Bornology.IsVonNBounded ℝ V :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr hV_comp.isBounded
  have hcore : NormedSpace.Core ℝ (GaugeVec l V) :=
    { norm_nonneg := fun x ↦ gauge_nonneg x.val
      norm_smul := fun c x ↦ gauge_smul hV_bal c x.val
      norm_triangle := fun x y ↦ gauge_add_le hV_conv hV_abs x.val y.val
      norm_eq_zero_iff := fun x ↦ by
        change gauge V x.val = 0 ↔ x = 0
        rw [gauge_eq_zero hV_abs hV_bdd]
        exact ⟨fun h ↦ by cases x; exact congrArg GaugeVec.mk h, fun h ↦ congrArg GaugeVec.val h⟩ }
  let _ : NormedAddCommGroup (GaugeVec l V) := NormedAddCommGroup.ofCore hcore
  let _ : NormedSpace ℝ (GaugeVec l V) := NormedSpace.ofCore hcore
  have _ : FiniteDimensional ℝ (GaugeVec l V) := (gaugeVecLinearEquiv l V).finiteDimensional
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin l)) =
      Module.finrank ℝ (GaugeVec l V) :=
    (gaugeVecLinearEquiv l V).finrank_eq
  obtain ⟨S, hS⟩ := _root_.TauCeti.exists_isMaxVolumeEllipsoid hfin
  let eG := gaugeVecLinearEquiv l V
  let Tlin : EuclideanSpace ℝ (Fin l) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin l) :=
    (S.toLinearEquiv.trans eG.symm).symm
  let T : EuclideanSpace ℝ (Fin l) ≃L[ℝ] EuclideanSpace ℝ (Fin l) := Tlin.toContinuousLinearEquiv
  refine ⟨T, fun x hx ↦ ?_, ?_⟩
  · have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hSx : ‖S x‖ ≤ 1 := by
      calc ‖S x‖ ≤ ‖(S : EuclideanSpace ℝ (Fin l) →L[ℝ] GaugeVec l V)‖ * ‖x‖ :=
            (S : EuclideanSpace ℝ (Fin l) →L[ℝ] GaugeVec l V).le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hS.norm_le_one hx1 (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hmem : eG.symm (S x) ∈ V := by
      have hg : gauge V (eG.symm (S x)) ≤ 1 := hSx
      have hcl := (gauge_le_one_iff_mem_closure hV_conv hV_nhds).mp hg
      rwa [hV_comp.isClosed.closure_eq] at hcl
    refine ⟨eG.symm (S x), hmem, ?_⟩
    change Tlin (eG.symm (S x)) = x
    simp [Tlin]
  · rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hTy : T y = S.symm (eG y) := rfl
    rw [hTy]
    have hnorm := hS.norm_le_sqrt_finrank_mul_norm_apply (S.symm (eG y))
    rw [S.apply_symm_apply, finrank_euclideanSpace_fin] at hnorm
    have hey : ‖eG y‖ ≤ 1 := gauge_le_one_of_mem hy
    calc ‖S.symm (eG y)‖ ≤ Real.sqrt l * ‖eG y‖ := hnorm
      _ ≤ Real.sqrt l * 1 := mul_le_mul_of_nonneg_left hey (Real.sqrt_nonneg _)
      _ = Real.sqrt l := mul_one _

private lemma zero_mem_interior_of_convex_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV_conv : Convex ℝ V) (hV_symm : ∀ x ∈ V, -x ∈ V)
    (hV_int : (interior V).Nonempty) : (0 : E) ∈ interior V := by
  obtain ⟨x₀, hx₀⟩ := hV_int
  have hneg : -x₀ ∈ interior V := by
    have hneg_mem : -x₀ ∈ (Homeomorph.neg E) '' interior V := ⟨x₀, hx₀, rfl⟩
    rw [(Homeomorph.neg E).image_interior V] at hneg_mem
    have himg : (Homeomorph.neg E) '' V = V := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hV_symm y hy
      · intro hx; exact ⟨-x, hV_symm x hx, neg_neg x⟩
    rwa [himg] at hneg_mem
  have hmid := hV_conv.interior hx₀ hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using hmid

private lemma john_pow_le_two_mul_rpow {l r : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    (l : ℝ) ^ (l + 1) * Real.sqrt l ≤ (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) := by
  have hr1 : 1 ≤ r := hl.trans hlr
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · have hl1 : l = 1 := by omega
    subst hl1
    simp only [Nat.cast_one, one_pow, Real.sqrt_one, mul_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  · rcases eq_or_lt_of_le (show 2 ≤ r by omega) with rfl | hr3
    · have hl2 : (l : ℝ) ≤ 2 := by exact_mod_cast hlr
      have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      have hpow : (l : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ 3 :=
        (pow_le_pow_left₀ hl_nonneg hl2 (l + 1)).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hsqrt : Real.sqrt l < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (Nat.cast_nonneg l) (by linarith)
      have hprod : (l : ℝ) ^ (l + 1) * Real.sqrt l ≤ (2 : ℝ) ^ 3 * 2 :=
        mul_le_mul hpow hsqrt.le (Real.sqrt_nonneg _) (by positivity)
      have hrhs : (2 * ((2 : ℕ) : ℝ)) ^ ((3 * ((2 : ℕ) : ℝ)) / 2) = 64 := by
        norm_num
      rw [hrhs]
      linarith
    · have hr3' : 3 ≤ r := hr3
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hlrR : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
      have hpow1 : (l : ℝ) ^ (l + 1) ≤ (r : ℝ) ^ (r + 1) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg l) hlrR (l + 1)).trans
          (pow_le_pow_right₀ hr_ge1 (by omega))
      have hsqrt : Real.sqrt l ≤ Real.sqrt r := Real.sqrt_le_sqrt hlrR
      have hmul : (l : ℝ) ^ (l + 1) * Real.sqrt l ≤ (r : ℝ) ^ (r + 1) * Real.sqrt r :=
        mul_le_mul hpow1 hsqrt (Real.sqrt_nonneg _) (by positivity)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
      have hrhs_eq : (r : ℝ) ^ (r + 1) * Real.sqrt r = (r : ℝ) ^ ((r : ℝ) + 3 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hr_pos]
        congr 1
        push_cast
        ring
      have hexp : (r : ℝ) + 3 / 2 ≤ (3 * (r : ℝ)) / 2 := by
        have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3'
        linarith
      have hrpow_le : (r : ℝ) ^ ((r : ℝ) + 3 / 2) ≤ (r : ℝ) ^ ((3 * (r : ℝ)) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hr_ge1 hexp
      have hbase_le : (r : ℝ) ^ ((3 * (r : ℝ)) / 2) ≤ (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      exact hmul.trans (hrhs_eq.le.trans (hrpow_le.trans hbase_le))

end JohnContainmentHelpers

/-- **Tao--Vu John-type symmetric progression containment theorem** with explicit constant $c_1 = 2$
(T. Tao and V. H. Vu, *John-type theorems for generalized arithmetic progressions and iterated
sumsets*, Adv. Math. 219(2) (2008), 428--449, Theorem 1.6 and Lemma 2.2): for every dimension
$r \in \mathbb{N}_0$, every compact convex symmetric body $V \subseteq \mathbb{R}^r$ with nonempty
interior, and every full-rank discrete $\mathbb{Z}$-lattice $\Lambda \subseteq \mathbb{R}^r$,
setting $t = (2 r)^{3r/2} > 0$, there exist a rank $l \le r$ and a symmetric GAP $P$ in
$\mathbb{R}^r$ whose $\mathbb{R}$-linearly independent generators belong to $\Lambda \cap (r \cdot
V)$
and satisfy $\mathrm{Image}(P) \subseteq V$, $V \cap \Lambda \subseteq \mathrm{Image}(P^t)$, and
$\mathrm{Image}(P^t) \subseteq t \cdot V$. -/
theorem exists_john_symmGAP_lattice_containment (r : ℕ) {V : Set (EuclideanSpace ℝ (Fin r))}
    (hV_comp : IsCompact V) (hV_conv : Convex ℝ V) (hV_symm : ∀ x ∈ V, -x ∈ V)
    (hV_int : (interior V).Nonempty)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht_eq : t = (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)) (ht : 0 < t) :
    ∃ (l : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin r)) l),
      l ≤ r ∧
      LinearIndependent ℝ P.gen ∧
      (∀ i : Fin l, P.gen i ∈ Λ ∧ P.gen i ∈ (r : ℝ) • V) ∧
      P.image ⊆ V ∧
      (∀ x ∈ V, x ∈ Λ → x ∈ (P.dilate ht).image) ∧
      (P.dilate ht).image ⊆ t • V := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · obtain ⟨v₀, hv₀⟩ := hV_int.mono interior_subset
    have hv₀_eq : v₀ = 0 := Subsingleton.elim v₀ 0
    subst hv₀_eq
    refine ⟨0, SymmGAP.zero _, le_rfl, linearIndependent_empty_type, fun i ↦ i.elim0, ?_, ?_, ?_⟩
    · rintro x hx
      rw [SymmGAP.image_zero, Set.mem_singleton_iff] at hx
      rwa [hx]
    · intro x _ _
      rw [Subsingleton.elim x 0]
      exact ((SymmGAP.zero _).dilate ht).zero_mem_image
    · rintro x _
      rw [Subsingleton.elim x 0]
      exact ⟨0, hv₀, smul_zero t⟩
  · have h0_int : (0 : EuclideanSpace ℝ (Fin r)) ∈ interior V :=
      zero_mem_interior_of_convex_symm hV_conv hV_symm hV_int
    have h0V : (0 : EuclideanSpace ℝ (Fin r)) ∈ V := interior_subset h0_int
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ (V ∩ (Λ : Set _))
    let l : ℕ := Module.finrank ℝ W
    have hlr : l ≤ r := by
      simpa [l, finrank_euclideanSpace_fin] using Submodule.finrank_le W
    rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
    · have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hl0
      refine ⟨0, SymmGAP.zero _, Nat.zero_le r, linearIndependent_empty_type,
        fun i ↦ i.elim0, ?_, ?_, ?_⟩
      · rintro x hx
        rw [SymmGAP.image_zero, Set.mem_singleton_iff] at hx
        subst hx
        exact h0V
      · intro x hxV hxΛ
        have hxW : x ∈ W := Submodule.subset_span ⟨hxV, hxΛ⟩
        rw [hW_bot, Submodule.mem_bot] at hxW
        subst hxW
        exact ((SymmGAP.zero _).dilate ht).zero_mem_image
      · rintro x hx
        rw [SymmGAP.image_def, Set.mem_image] at hx
        rcases hx with ⟨m, _, rfl⟩
        rw [SymmGAP.eval_apply]
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        exact ⟨0, h0V, smul_zero t⟩
    · let ι : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l) := (stdOrthonormalBasis ℝ W).repr
      let VW : Set (EuclideanSpace ℝ (Fin l)) := ι '' (Subtype.val ⁻¹' V)
      have hW_closed : IsClosed (W : Set (EuclideanSpace ℝ (Fin r))) :=
        Submodule.isClosed_of_finiteDimensional W
      have hpre_comp : IsCompact (Subtype.val ⁻¹' V : Set W) :=
        (hW_closed.isClosedEmbedding_subtypeVal).isCompact_preimage hV_comp
      have hVW_comp : IsCompact VW := hpre_comp.image ι.continuous
      have hVW_conv : Convex ℝ VW :=
        (hV_conv.linear_preimage W.subtype).linear_image ι.toLinearEquiv.toLinearMap
      have hVW_symm : ∀ y ∈ VW, -y ∈ VW := by
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨-w, hV_symm (w : EuclideanSpace ℝ (Fin r)) hw, map_neg ι w⟩
      have h0_VW_int : (0 : EuclideanSpace ℝ (Fin l)) ∈ interior VW := by
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_int
        refine mem_interior.mpr ⟨Metric.ball 0 ε, ?_, Metric.isOpen_ball,
          Metric.mem_ball_self hε_pos⟩
        intro y hy
        refine ⟨ι.symm y, hball.trans interior_subset ?_, ι.apply_symm_apply y⟩
        rw [Metric.mem_ball, dist_zero_right] at hy ⊢
        simpa [Submodule.norm_coe, ι.symm.norm_map] using hy
      obtain ⟨T, hT_in, hT_out⟩ :=
        exists_linearEquiv_ball_sandwich_sqrt_dim hVW_comp hVW_conv hVW_symm h0_VW_int
      let f : EuclideanSpace ℝ (Fin l) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
        W.subtypeₗᵢ.comp ι.symm.toLinearIsometry
      let ΛW : Submodule ℤ (EuclideanSpace ℝ (Fin l)) :=
        Λ.comap (f.toLinearMap.restrictScalars ℤ)
      let fΛ : ΛW → Λ := fun y ↦ ⟨f y.val, y.property⟩
      have hfΛ_cont : Continuous fΛ :=
        (f.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ y.property
      have hfΛ_inj : Function.Injective fΛ := fun y₁ y₂ heq ↦
        Subtype.ext (f.injective (congrArg (fun z : Λ ↦ (z : EuclideanSpace ℝ (Fin r))) heq))
      have hΛW_disc : DiscreteTopology ΛW :=
        DiscreteTopology.of_continuous_injective hfΛ_cont hfΛ_inj
      have hΛW_span : Submodule.span ℝ (ΛW : Set (EuclideanSpace ℝ (Fin l))) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro y
        have hyW : f y ∈ W := (ι.symm y).property
        obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hyW
        let u : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l) := fun x ↦
          if hx : x ∈ V ∩ (Λ : Set _) then ι ⟨x, Submodule.subset_span hx⟩ else 0
        have hfu : ∀ w : W, f (ι w) = (w : EuclideanSpace ℝ (Fin r)) := fun w ↦ by
          change (ι.symm (ι w) : EuclideanSpace ℝ (Fin r)) = (w : EuclideanSpace ℝ (Fin r))
          rw [ι.symm_apply_apply]
        have hu_mem : ∀ x ∈ c.support, u x ∈ Submodule.span ℝ (ΛW : Set _) := fun x hx ↦ by
          have hxVL : x ∈ V ∩ (Λ : Set _) := hc_supp hx
          have hu_eq : u x = ι ⟨x, Submodule.subset_span hxVL⟩ := by
            dsimp only [u]
            split_ifs
            rfl
          refine Submodule.subset_span ?_
          change f (u x) ∈ Λ
          rw [hu_eq, hfu]
          exact hxVL.2
        have hfy_eq : f y = f (c.sum fun x a ↦ a • u x) := by
          rw [← hc_sum, Finsupp.sum, Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxVL : x ∈ V ∩ (Λ : Set _) := hc_supp hx
          have hu_eq : u x = ι ⟨x, Submodule.subset_span hxVL⟩ := by
            dsimp only [u]
            split_ifs
            rfl
          rw [map_smul, hu_eq, hfu]
        rw [f.injective hfy_eq, Finsupp.sum]
        exact Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (hu_mem x hx)
      let _ : DiscreteTopology ΛW := hΛW_disc
      let _ : IsZLattice ℝ ΛW := ⟨hΛW_span⟩
      let L : Submodule ℤ (EuclideanSpace ℝ (Fin l)) :=
        ΛW.map (T.toLinearEquiv.toLinearMap.restrictScalars ℤ)
      have hmem_L_iff : ∀ z : EuclideanSpace ℝ (Fin l), z ∈ L ↔ T.symm z ∈ ΛW := fun z ↦ by
        simp only [L, Submodule.mem_map, LinearMap.coe_restrictScalars,
          LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]
        exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rwa [← hwz, T.symm_apply_apply],
          fun hz ↦ ⟨T.symm z, hz, T.apply_symm_apply z⟩⟩
      have hL_disc : DiscreteTopology L :=
        DiscreteTopology.of_continuous_injective
          ((T.symm.continuous.comp continuous_subtypeVal).subtype_mk
            fun z ↦ (hmem_L_iff z.val).mp z.property)
          fun z₁ z₂ heq ↦ Subtype.ext (T.symm.injective
            (congrArg (fun w : ΛW ↦ (w : EuclideanSpace ℝ (Fin l))) heq))
      have hL_span : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin l))) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro z
        have hz_span : T.symm z ∈ Submodule.span ℝ (ΛW : Set _) := by
          rw [hΛW_span]; trivial
        have hmap := Submodule.apply_mem_span_image_of_mem_span T.toLinearMap hz_span
        have hz_in : z ∈ Submodule.span ℝ (T.toLinearMap '' (ΛW : Set _)) := by
          simpa [T.apply_symm_apply] using hmap
        refine Submodule.span_mono ?_ hz_in
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
      let _ : DiscreteTopology L := hL_disc
      let _ : IsZLattice ℝ L := ⟨hL_span⟩
      let Sset : Set (EuclideanSpace ℝ (Fin l)) := (T '' VW) ∩ (L : Set _)
      have hSset_span : Submodule.span ℝ Sset = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro z
        have hfz : f (T.symm z) ∈ W := (ι.symm (T.symm z)).property
        obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hfz
        let u : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l) := fun x ↦
          if hx : x ∈ V ∩ (Λ : Set _) then T (ι ⟨x, Submodule.subset_span hx⟩) else 0
        have hfu : ∀ w : W, f (ι w) = (w : EuclideanSpace ℝ (Fin r)) := fun w ↦ by
          change (ι.symm (ι w) : EuclideanSpace ℝ (Fin r)) = (w : EuclideanSpace ℝ (Fin r))
          rw [ι.symm_apply_apply]
        have hu_mem : ∀ x ∈ c.support, u x ∈ Sset := fun x hx ↦ by
          have hxVL : x ∈ V ∩ (Λ : Set _) := hc_supp hx
          have hu_eq : u x = T (ι ⟨x, Submodule.subset_span hxVL⟩) := by
            dsimp only [u]
            split_ifs
            rfl
          refine ⟨⟨ι ⟨x, Submodule.subset_span hxVL⟩, ⟨⟨x, Submodule.subset_span hxVL⟩,
            hxVL.1, rfl⟩, hu_eq.symm⟩, ?_⟩
          rw [SetLike.mem_coe, hmem_L_iff, hu_eq, T.symm_apply_apply]
          change f (ι ⟨x, Submodule.subset_span hxVL⟩) ∈ Λ
          rw [hfu]
          exact hxVL.2
        have hz_eq : T.symm z = T.symm (c.sum fun x a ↦ a • u x) := by
          apply f.injective
          rw [← hc_sum, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxVL : x ∈ V ∩ (Λ : Set _) := hc_supp hx
          have hu_eq : u x = T (ι ⟨x, Submodule.subset_span hxVL⟩) := by
            dsimp only [u]
            split_ifs
            rfl
          rw [map_smul, map_smul, hu_eq, T.symm_apply_apply, hfu]
        have hz_sum : z = c.sum fun x a ↦ a • u x := T.symm.injective hz_eq
        rw [hz_sum, Finsupp.sum]
        exact Submodule.sum_mem _ fun x hx ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (hu_mem x hx))
      obtain ⟨bSet, hbSet_sub, hbSet_span, hbSet_li⟩ := exists_linearIndependent ℝ Sset
      have hbSet_span_top : Submodule.span ℝ bSet = ⊤ := hbSet_span.trans hSset_span
      have hbSet_fin : bSet.Finite := hbSet_li.finite
      let _ : Fintype bSet := hbSet_fin.fintype
      let bBasis : Module.Basis bSet ℝ (EuclideanSpace ℝ (Fin l)) :=
        (Module.Basis.span hbSet_li).map
          ((LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, hbSet_span_top])).trans
            Submodule.topEquiv)
      have hcard_bSet : Fintype.card bSet = l := by
        simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis bBasis).symm
      let eB : Fin l ≃ bSet :=
        (Fin.castOrderIso hcard_bSet).symm.toEquiv.trans (Fintype.equivFin bSet).symm
      let vFam : Fin l → EuclideanSpace ℝ (Fin l) := fun j ↦ (eB j : EuclideanSpace ℝ (Fin l))
      have hvFam_li : LinearIndependent ℝ vFam := hbSet_li.comp eB eB.injective
      have hvFam_mem : ∀ j : Fin l, vFam j ∈ L ∧ vFam j ∈ (Real.sqrt l) •
          (ConvexBody.euclideanUnitBall l : Set (EuclideanSpace ℝ (Fin l))) := fun j ↦ by
        have hjS : vFam j ∈ Sset := hbSet_sub (eB j).property
        refine ⟨hjS.2, ?_⟩
        have hnorm_le : ‖vFam j‖ ≤ Real.sqrt l := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hT_out hjS.1
        have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl_pos)
        refine ⟨(Real.sqrt l)⁻¹ • vFam j, ?_, smul_inv_smul₀ hsqrt_pos.ne' _⟩
        rw [ConvexBody.coe_euclideanUnitBall, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
        exact (inv_mul_le_one₀ hsqrt_pos).mpr hnorm_le
      have hsucc_le : ∀ i : Fin l,
          ZLattice.successiveMin L (ConvexBody.euclideanUnitBall l) ⟨i.val, by simp⟩ ≤
            Real.sqrt l := fun i ↦ by
        let idx : Fin (i.val + 1) → Fin l := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩
        have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)
        exact ZLattice.successiveMin_le (Real.sqrt_nonneg l) (hvFam_li.comp idx hidx_inj)
          (fun j ↦ (hvFam_mem (idx j)).1) (fun j ↦ (hvFam_mem (idx j)).2)
      obtain ⟨b, hb_len, hb_repr⟩ := ZLattice.exists_basis_euclideanSpace_repr_bound hl_pos L
      have hb_norm_le_l : ∀ i : Fin l, ‖(b i : EuclideanSpace ℝ (Fin l))‖ ≤ (l : ℝ) := fun i ↦ by
        calc ‖(b i : EuclideanSpace ℝ (Fin l))‖
            ≤ Real.sqrt l *
                ZLattice.successiveMin L (ConvexBody.euclideanUnitBall l) ⟨i.val, by simp⟩ :=
              hb_len i
          _ ≤ Real.sqrt l * Real.sqrt l :=
              mul_le_mul_of_nonneg_left (hsucc_le i) (Real.sqrt_nonneg l)
          _ = (l : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg l)
      have hb_li : LinearIndependent ℝ (fun i : Fin l ↦ (b i : EuclideanSpace ℝ (Fin l))) := by
        have hfn : (fun i : Fin l ↦ (b i : EuclideanSpace ℝ (Fin l))) = ⇑(b.ofZLatticeBasis ℝ L) :=
          funext fun i ↦ (b.ofZLatticeBasis_apply ℝ L i).symm
        rw [hfn]
        exact (b.ofZLatticeBasis ℝ L).linearIndependent
      have hb_pos : ∀ i : Fin l, 0 < ‖(b i : EuclideanSpace ℝ (Fin l))‖ := fun i ↦
        norm_pos_iff.mpr (hb_li.ne_zero i)
      let liftMap : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
        f.toLinearMap.comp T.symm.toLinearEquiv.toLinearMap
      have hlift_inj : Function.Injective liftMap := f.injective.comp T.symm.injective
      have hlift_mem_V : ∀ {u : EuclideanSpace ℝ (Fin l)} {c : ℝ}, 0 < c →
          ‖u‖ ≤ c → liftMap u ∈ c • V := by
        intro u c hc huc
        have hu_ball : u ∈ c • Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 := by
          refine ⟨c⁻¹ • u, ?_, smul_inv_smul₀ hc.ne' u⟩
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
          exact (inv_mul_le_one₀ hc).mpr huc
        rcases hu_ball with ⟨w, hw, rfl⟩
        obtain ⟨y, ⟨z, hzV, rfl⟩, hy⟩ := hT_in hw
        have hzV' : (z : EuclideanSpace ℝ (Fin r)) ∈ V := hzV
        refine ⟨(z : EuclideanSpace ℝ (Fin r)), hzV', ?_⟩
        dsimp only [liftMap, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
          LinearIsometry.coe_toLinearMap]
        rw [map_smul, ← hy, T.symm_apply_apply, map_smul]
        simp [f]
      let P : SymmGAP (EuclideanSpace ℝ (Fin r)) l :=
        { dims := fun i ↦ 1 / ((l : ℝ) * ‖(b i : EuclideanSpace ℝ (Fin l))‖)
          dims_pos := fun i ↦ div_pos one_pos (mul_pos (Nat.cast_pos.mpr hl_pos) (hb_pos i))
          gen := fun i ↦ liftMap (b i : EuclideanSpace ℝ (Fin l)) }
      refine ⟨l, P, hlr, hb_li.map' liftMap (LinearMap.ker_eq_bot.mpr hlift_inj), fun i ↦ ?_,
        ?_, ?_, ?_⟩
      · constructor
        · exact (hmem_L_iff (b i : EuclideanSpace ℝ (Fin l))).mp (b i).property
        · have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
          have hle_r : ‖(b i : EuclideanSpace ℝ (Fin l))‖ ≤ (r : ℝ) :=
            (hb_norm_le_l i).trans (by exact_mod_cast hlr)
          exact hlift_mem_V hr_posR hle_r
      · rintro _ ⟨m, hm, rfl⟩
        rw [SymmGAP.eval_apply]
        have hlin : (∑ i : Fin l, m i • P.gen i) =
            liftMap (∑ i : Fin l, (m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, Int.cast_smul_eq_zsmul ℝ]
        rw [hlin]
        have hnorm : ‖∑ i : Fin l, (m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))‖ ≤ 1 := by
          calc ‖∑ i : Fin l, (m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))‖
              ≤ ∑ i : Fin l, ‖(m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))‖ := norm_sum_le _ _
            _ = ∑ i : Fin l, |(m i : ℝ)| * ‖(b i : EuclideanSpace ℝ (Fin l))‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ i : Fin l, (1 : ℝ) / (l : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hmi : |(m i : ℝ)| ≤ P.dims i := abs_le.mpr (hm i)
                have hmul := mul_le_mul_of_nonneg_right hmi (hb_pos i).le
                refine hmul.trans_eq ?_
                dsimp only [P]
                have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
                have hb0 : ‖(b i : EuclideanSpace ℝ (Fin l))‖ ≠ 0 := (hb_pos i).ne'
                field_simp
            _ = 1 := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
                field_simp
        simpa using hlift_mem_V zero_lt_one hnorm
      · intro x hxV hxΛ
        let z : EuclideanSpace ℝ (Fin l) := T (ι ⟨x, Submodule.subset_span ⟨hxV, hxΛ⟩⟩)
        have hzL : z ∈ L := by
          rw [hmem_L_iff]
          dsimp only [z]
          rw [T.symm_apply_apply]
          change f (ι ⟨x, Submodule.subset_span ⟨hxV, hxΛ⟩⟩) ∈ Λ
          simpa [f] using hxΛ
        have hz_norm : ‖z‖ ≤ Real.sqrt l := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hT_out ⟨ι ⟨x, Submodule.subset_span ⟨hxV, hxΛ⟩⟩,
              ⟨⟨x, Submodule.subset_span ⟨hxV, hxΛ⟩⟩, hxV, rfl⟩, rfl⟩
        let m : Fin l → ℤ := fun i ↦ b.repr ⟨z, hzL⟩ i
        have hm_box : m ∈ (P.dilate ht).box := by
          intro i
          rw [SymmGAP.dims_dilate]
          apply abs_le.mp
          have hrep := hb_repr ⟨z, hzL⟩ i
          have hbound : |((b.repr ⟨z, hzL⟩ i : ℤ) : ℝ)| *
              ((l : ℝ) * ‖(b i : EuclideanSpace ℝ (Fin l))‖) ≤ t := by
            have hlR : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
            calc |((b.repr ⟨z, hzL⟩ i : ℤ) : ℝ)| *
                    ((l : ℝ) * ‖(b i : EuclideanSpace ℝ (Fin l))‖)
                = (l : ℝ) * (|((b.repr ⟨z, hzL⟩ i : ℤ) : ℝ)| *
                    ‖(b i : EuclideanSpace ℝ (Fin l))‖) := by ring
              _ ≤ (l : ℝ) * ((l : ℝ) ^ l * ‖z‖) :=
                  mul_le_mul_of_nonneg_left hrep hlR
              _ ≤ (l : ℝ) * ((l : ℝ) ^ l * Real.sqrt l) := by gcongr
              _ = (l : ℝ) ^ (l + 1) * Real.sqrt l := by rw [pow_succ']; ring
              _ ≤ (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) := john_pow_le_two_mul_rpow hl_pos hlr
              _ = t := ht_eq.symm
          have hpos_den : 0 < (l : ℝ) * ‖(b i : EuclideanSpace ℝ (Fin l))‖ :=
            mul_pos (Nat.cast_pos.mpr hl_pos) (hb_pos i)
          have hdiv := (le_div_iff₀ hpos_den).mpr hbound
          refine hdiv.trans_eq ?_
          dsimp only [P]
          ring
        refine ⟨m, hm_box, ?_⟩
        rw [SymmGAP.eval_apply]
        have hz_sum : z = ∑ i : Fin l, (m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l)) := by
          have hz_b : (⟨z, hzL⟩ : L) = ∑ i : Fin l, m i • b i := (b.sum_repr ⟨z, hzL⟩).symm
          have hz_sub : z = L.subtype (∑ i : Fin l, m i • b i) := congrArg L.subtype hz_b
          rw [map_sum] at hz_sub
          refine hz_sub.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
          rfl
        have hlift_z : liftMap z = x := by
          dsimp only [liftMap, z, LinearMap.coe_comp, Function.comp_apply,
            LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
            LinearIsometry.coe_toLinearMap, f]
          simp
        calc ∑ j : Fin l, m j • (P.dilate ht).gen j
            = ∑ j : Fin l, m j • P.gen j := by simp [SymmGAP.gen_dilate]
          _ = liftMap (∑ j : Fin l, (m j : ℝ) • (b j : EuclideanSpace ℝ (Fin l))) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, Int.cast_smul_eq_zsmul ℝ]
          _ = liftMap z := by rw [← hz_sum]
          _ = x := hlift_z
      · rintro _ ⟨m, hm, rfl⟩
        rw [SymmGAP.eval_apply]
        have hlin : (∑ i : Fin l, m i • (P.dilate ht).gen i) =
            liftMap (∑ i : Fin l, (m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [SymmGAP.gen_dilate, map_smul, Int.cast_smul_eq_zsmul ℝ]
        rw [hlin]
        have hnorm : ‖∑ i : Fin l, (m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))‖ ≤ t := by
          calc ‖∑ i : Fin l, (m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))‖
              ≤ ∑ i : Fin l, ‖(m i : ℝ) • (b i : EuclideanSpace ℝ (Fin l))‖ := norm_sum_le _ _
            _ = ∑ i : Fin l, |(m i : ℝ)| * ‖(b i : EuclideanSpace ℝ (Fin l))‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ i : Fin l, t / (l : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hmi : |(m i : ℝ)| ≤ (P.dilate ht).dims i := abs_le.mpr (hm i)
                have hmul := mul_le_mul_of_nonneg_right hmi (hb_pos i).le
                refine hmul.trans_eq ?_
                dsimp only [P]
                have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
                have hb0 : ‖(b i : EuclideanSpace ℝ (Fin l))‖ ≠ 0 := (hb_pos i).ne'
                rw [SymmGAP.dims_dilate]
                field_simp
            _ = t := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
                field_simp
        exact hlift_mem_V ht hnorm

end ProbabilityTheory

end
