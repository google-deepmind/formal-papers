module

public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Equivariant Arens–Eells Spaces and Pushforward Group Actions

This module develops the primal projective norm, pointed Hamel bases, closed isometric embeddings,
and equivariant pushforward actions on the Arens–Eells space
`OptimalTransport.ZeroMassSignedMeasure`:

1. **Primal projective Arens–Eells norm**
   (`PaperLib.OptimalTransport.ZeroMassSignedMeasure.arensEellsNorm`):
   the infimum $\inf \{ \sum_j |\mu_j| d(y_j, z_j) \}$ over finite difference decompositions,
   and its identification with the Kantorovich–Rubinstein norm (`arensEellsNorm_eq_norm`).
2. **Pointed Hamel basis and closed isometric embedding** (`diracSub`, `pointBasis`,
   `isometry_diracSub`, `isClosedEmbedding_diracSub`): the classical Arens–Eells basis
   $\{\delta_x - \delta_{x_0} \mid x \ne x_0\}$ and closed isometric embedding.
3. **Pushforward $G$-action and Lipschitz functoriality** (`map`, `mapLinear`, `mapCLM`,
   `tildePi`): continuous linear isometric pushforward $G$-action on `ZeroMassSignedMeasure X`,
   basepoint-coordinate formula `tildePi` coinciding with the pushforward action when the
   basepoint is $G$-fixed (`tildePi_eq_smul_of_fixed`), and $K$-Lipschitz pushforward
   functoriality (`norm_map_le`).

## Main definitions

* `PaperLib.OptimalTransport.ZeroMassSignedMeasure.arensEellsNorm`: primal projective
  Arens–Eells norm.
* `PaperLib.OptimalTransport.ZeroMassSignedMeasure.diracSub`,
  `PaperLib.OptimalTransport.ZeroMassSignedMeasure.pointBasis`: basepoint differences and
  pointed Hamel basis.
* `PaperLib.OptimalTransport.ZeroMassSignedMeasure.map`,
  `PaperLib.OptimalTransport.ZeroMassSignedMeasure.mapLinear`,
  `PaperLib.OptimalTransport.ZeroMassSignedMeasure.mapCLM`,
  `PaperLib.OptimalTransport.ZeroMassSignedMeasure.tildePi`: pushforward maps and
  basepoint-coordinate action formula.

## Main results

* `PaperLib.OptimalTransport.ZeroMassSignedMeasure.arensEellsNorm_eq_norm`: coincidence of
  the projective Arens–Eells norm with the Kantorovich–Rubinstein norm.
* `PaperLib.OptimalTransport.ZeroMassSignedMeasure.isClosedEmbedding_diracSub`: closed
  isometric embedding of a metric space into its Arens–Eells space.
* `PaperLib.OptimalTransport.ZeroMassSignedMeasure.norm_map_le`,
  `PaperLib.OptimalTransport.ZeroMassSignedMeasure.tildePi_eq_smul_of_fixed`,
  `PaperLib.OptimalTransport.ZeroMassSignedMeasure.instIsIsometricSMul`,
  `PaperLib.OptimalTransport.ZeroMassSignedMeasure.instContinuousSMul`: Lipschitz linear
  pushforward bound, fixed-basepoint action agreement, and continuous isometric pushforward action.

## References

* R. Arens and J. Eells, *On embedding uniform and topological spaces*, Pacific J. Math. 6 (1956),
  397–403, DOI `10.2140/pjm.1956.6.397`.
* N. Weaver, *Lipschitz Algebras*, World Scientific, Singapore, 1999, DOI `10.1142/4100`.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics, Walter de Gruyter,
  Berlin, 1987, DOI `10.1515/9783110858372`.
* Pavel S. Gevorgyan, *Yu. M. Smirnov's General Equivariant Shape Theory*, arXiv:2307.06012
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric OptimalTransport OptimalTransport.ZeroMassSignedMeasure Set Topology
open scoped BigOperators NNReal

noncomputable section

universe u v

namespace PaperLib.OptimalTransport.ZeroMassSignedMeasure

/-- Pointwise evaluation `m ↦ m.toFun x` as an additive monoid homomorphism. -/
@[expose]
def toFunAddHom {X : Type*} (x : X) : ZeroMassSignedMeasure X →+ ℝ where
  toFun m := m.toFun x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem toFunAddHom_apply {X : Type*} (x : X) (m : ZeroMassSignedMeasure X) :
    toFunAddHom x m = m.toFun x := rfl

private lemma sum_integral {ι X : Type*} (s : Finset ι) (g : ι → ZeroMassSignedMeasure X)
    (f : X → ℝ) : (∑ j ∈ s, g j).integral f = ∑ j ∈ s, (g j).integral f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add, ih]

private lemma exists_decomposition_of_mem {X : Type u} (m : ZeroMassSignedMeasure X) :
    ∃ (n : ℕ) (μ : Fin n → ℝ) (y z : Fin n → X),
      m = ∑ j : Fin n,
        μ j • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hneX
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
    ext x
    exact isEmptyElim x
  · obtain ⟨x₀⟩ := hneX
    let e := (m.toFun.support.erase x₀).equivFin
    refine ⟨(m.toFun.support.erase x₀).card, fun j ↦ m.toFun (e.symm j).val,
      fun j ↦ (e.symm j).val, fun _ ↦ x₀, ?_⟩
    have hsum :
        (∑ j : Fin (m.toFun.support.erase x₀).card,
          m.toFun (e.symm j).val •
            ofSub (FiniteProbMeasure.dirac (e.symm j).val) (FiniteProbMeasure.dirac x₀)) =
        ∑ x ∈ m.toFun.support.erase x₀,
          m.toFun x • ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac x₀) := by
      rw [Fintype.sum_equiv e.symm _ (fun x : ↥(m.toFun.support.erase x₀) ↦
        m.toFun x.val • ofSub (FiniteProbMeasure.dirac x.val) (FiniteProbMeasure.dirac x₀))
        fun _ ↦ rfl]
      exact Finset.sum_coe_sort (m.toFun.support.erase x₀) fun x ↦
        m.toFun x • ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac x₀)
    rw [hsum]
    ext x
    rw [← toFunAddHom_apply x m, ← toFunAddHom_apply x, map_sum]
    simp_rw [toFunAddHom_apply]
    by_cases hx : x = x₀
    · subst hx
      simp only [smul_toFun, ofSub_toFun, FiniteProbMeasure.dirac_toFun, FunLike.coe_smul,
        FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finsupp.single_eq_same]
      have hne : ∀ a ∈ m.toFun.support.erase x,
          m.toFun a * (Finsupp.single a (1 : ℝ) x - 1) = -m.toFun a := fun a ha ↦ by
        rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase ha).symm, zero_sub, mul_neg_one]
      rw [Finset.sum_congr rfl hne, Finset.sum_neg_distrib]
      have h0 := m.sum_eq_zero
      rw [Finsupp.sum] at h0
      by_cases hmem : x ∈ m.toFun.support
      · rw [← Finset.add_sum_erase _ _ hmem] at h0
        linarith
      · have hx0 : m.toFun x = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [Finset.erase_eq_of_notMem hmem, h0, neg_zero, hx0]
    · simp only [smul_toFun, ofSub_toFun, FiniteProbMeasure.dirac_toFun, FunLike.coe_smul,
        FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun a _ ↦ by
        rw [Finsupp.single_eq_of_ne hx, sub_zero]]
      by_cases hmem : x ∈ m.toFun.support.erase x₀
      · rw [Finset.sum_eq_single x (fun a _ hax ↦ by
            rw [Finsupp.single_eq_of_ne hax.symm, mul_zero]) (fun h ↦ absurd hmem h)]
        simp
      · rw [Finset.sum_eq_zero fun a ha ↦ by
            have hax : x ≠ a := fun h ↦ hmem (h ▸ ha)
            rw [Finsupp.single_eq_of_ne hax, mul_zero]]
        have hn : x ∉ m.toFun.support := fun h ↦ hmem (Finset.mem_erase.mpr ⟨hx, h⟩)
        exact Finsupp.notMem_support_iff.mp hn

/-! ### 1. Primal Arens–Eells Norm and Pointed Hamel Basis -/

section PrimalNorm

variable {X : Type u} [MetricSpace X]

/-- Decomposition cost values $\sum_j |\mu_j| d(y_j, z_j)$ for finite difference
decompositions $m = \sum_j \mu_j (\delta_{y_j} - \delta_{z_j})$. -/
@[expose]
def arensEellsNormSet (m : ZeroMassSignedMeasure X) : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (μ : Fin n → ℝ) (y z : Fin n → X),
    m = ∑ j : Fin n, μ j • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)) ∧
      ∑ j : Fin n, |μ j| * dist (y j) (z j) = r}

theorem arensEellsNormSet_def (m : ZeroMassSignedMeasure X) :
    arensEellsNormSet m =
      {r : ℝ | ∃ (n : ℕ) (μ : Fin n → ℝ) (y z : Fin n → X),
        m = ∑ j : Fin n,
          μ j • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)) ∧
          ∑ j : Fin n, |μ j| * dist (y j) (z j) = r} := rfl

/-- Primal projective Arens–Eells norm on `ZeroMassSignedMeasure X`. -/
@[expose]
def arensEellsNorm (m : ZeroMassSignedMeasure X) : ℝ :=
  sInf (arensEellsNormSet m)

theorem arensEellsNorm_def (m : ZeroMassSignedMeasure X) :
    arensEellsNorm m = sInf (arensEellsNormSet m) := rfl

private lemma arensEellsNormSet_bddBelow (m : ZeroMassSignedMeasure X) :
    BddBelow (arensEellsNormSet m) :=
  ⟨0, by
    rintro _ ⟨n, μ, y, z, -, rfl⟩
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) dist_nonneg⟩

private lemma arensEellsNormSet_nonempty (m : ZeroMassSignedMeasure X) :
    (arensEellsNormSet m).Nonempty := by
  obtain ⟨n, μ, y, z, hm⟩ := exists_decomposition_of_mem m
  exact ⟨∑ j : Fin n, |μ j| * dist (y j) (z j), n, μ, y, z, hm, rfl⟩

theorem arensEellsNorm_nonneg (m : ZeroMassSignedMeasure X) : 0 ≤ arensEellsNorm m := by
  refine le_csInf (arensEellsNormSet_nonempty m) ?_
  rintro _ ⟨n, μ, y, z, -, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) dist_nonneg

private lemma norm_le_arensEellsNorm (m : ZeroMassSignedMeasure X) : ‖m‖ ≤ arensEellsNorm m := by
  refine le_csInf (arensEellsNormSet_nonempty m) ?_
  rintro _ ⟨n, μ, y, z, rfl, rfl⟩
  rw [norm_def, krNorm_def]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le, by simp⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [sum_integral]
  simp only [integral_smul, integral_ofSub, FiniteProbMeasure.integral_dirac]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using hf.dist_le_mul (y j) (z j)) (abs_nonneg _)

/-- **Arens–Eells projective norm coincidence**: the infimum over finite difference decompositions
equals the Kantorovich–Rubinstein norm `‖m‖`. -/
theorem arensEellsNorm_eq_norm (m : ZeroMassSignedMeasure X) : arensEellsNorm m = ‖m‖ := by
  classical
  refine le_antisymm ?_ (norm_le_arensEellsNorm m)
  by_cases hm : m = 0
  · subst hm
    have h0 : (0 : ℝ) ∈ arensEellsNormSet (0 : ZeroMassSignedMeasure X) :=
      ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp, by simp⟩
    exact (le_antisymm (csInf_le (arensEellsNormSet_bddBelow 0) h0)
      (arensEellsNorm_nonneg 0)).trans (norm_zero (E := ZeroMassSignedMeasure X)).symm |>.le
  · set mPos : X →₀ ℝ := m.toFun.mapRange (fun t ↦ max 0 t) (by simp)
    set mNeg : X →₀ ℝ := m.toFun.mapRange (fun t ↦ max 0 (-t)) (by simp)
    have hm_sub : m.toFun = mPos - mNeg := by
      ext x
      simp only [mPos, mNeg, sub_apply, Finsupp.mapRange_apply]
      rcases le_total 0 (m.toFun x) with hx | hx
      · simp [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx)]
      · simp [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]
    have hm_pos_nonneg : ∀ x, 0 ≤ mPos x := fun x ↦ by simp [mPos]
    have hm_neg_nonneg : ∀ x, 0 ≤ mNeg x := fun x ↦ by simp [mNeg]
    set α : ℝ := mPos.sum (fun _ w ↦ w)
    have h_sum_eq : mPos.sum (fun _ w ↦ w) = mNeg.sum (fun _ w ↦ w) := by
      have h0 := m.sum_eq_zero
      rw [hm_sub, Finsupp.sum_sub_index (fun _ _ _ ↦ rfl)] at h0
      linarith
    have hα_pos : 0 < α := by
      by_contra hle
      have hα0 : α = 0 := le_antisymm (not_lt.mp hle)
        (Finsupp.sum_nonneg fun x _ ↦ hm_pos_nonneg x)
      have hmPos0 : mPos = 0 := by
        ext x
        by_contra hx
        have hpos : 0 < mPos x := lt_of_le_of_ne (hm_pos_nonneg x) (Ne.symm hx)
        have hle1 : mPos x ≤ α := Finset.single_le_sum (fun y _ ↦ hm_pos_nonneg y)
          (Finsupp.mem_support_iff.mpr hx)
        linarith
      have hmNeg0 : mNeg = 0 := by
        have hβ0 : mNeg.sum (fun _ w ↦ w) = 0 := h_sum_eq.symm.trans hα0
        ext x
        by_contra hx
        have hpos : 0 < mNeg x := lt_of_le_of_ne (hm_neg_nonneg x) (Ne.symm hx)
        have hle1 : mNeg x ≤ mNeg.sum (fun _ w ↦ w) :=
          Finset.single_le_sum (fun y _ ↦ hm_neg_nonneg y) (Finsupp.mem_support_iff.mpr hx)
        linarith
      apply hm
      ext x
      simp [hm_sub, hmPos0, hmNeg0]
    let p : FiniteProbMeasure X :=
      { toFun := α⁻¹ • mPos
        nonneg := fun x ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (hm_pos_nonneg x)
        sum_eq_one := by
          rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
          simp [smul_eq_mul, ← Finsupp.mul_sum, α, inv_mul_cancel₀ hα_pos.ne'] }
    let q : FiniteProbMeasure X :=
      { toFun := α⁻¹ • mNeg
        nonneg := fun x ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (hm_neg_nonneg x)
        sum_eq_one := by
          rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
          simp [smul_eq_mul, ← Finsupp.mul_sum, ← h_sum_eq, α, inv_mul_cancel₀ hα_pos.ne'] }
    have hm_pq : m = α • ofSub p q := by
      ext x
      simp only [smul_toFun, ofSub_toFun, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, p, q]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
      exact congrArg (fun f : X →₀ ℝ ↦ f x) hm_sub
    have hW1 : FiniteProbMeasure.wassersteinDist p q = α⁻¹ * ‖m‖ := by
      rw [FiniteProbMeasure.wassersteinDist_eq_krNorm_sub]
      have hof : ofSub p q = α⁻¹ • m := by
        rw [hm_pq, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
      rw [hof, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : FiniteProbMeasure.wassersteinDist p q < α⁻¹ * ‖m‖ + α⁻¹ * ε := by
      rw [hW1]
      linarith [mul_pos (inv_pos.mpr hα_pos) hε]
    rw [FiniteProbMeasure.wassersteinDist_def] at hlt
    have hne : {r : ℝ | ∃ π : X × X →₀ ℝ, FiniteProbMeasure.IsCoupling p q π ∧
        π.sum (fun e w ↦ w * dist e.1 e.2) = r}.Nonempty :=
      ⟨_, FiniteProbMeasure.prodCoupling p q, FiniteProbMeasure.isCoupling_prodCoupling p q, rfl⟩
    obtain ⟨r, ⟨π, hπ, rfl⟩, hr_lt⟩ := (csInf_lt_iff
      ⟨0, by
        rintro _ ⟨π, hπ, rfl⟩
        exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hπ.1 e) dist_nonneg⟩
      hne).mp hlt
    let e := π.support.equivFin
    have hπ_decomp :
        ofSub p q = ∑ j : Fin π.support.card,
          π (e.symm j).val •
            ofSub (FiniteProbMeasure.dirac (e.symm j).val.1)
              (FiniteProbMeasure.dirac (e.symm j).val.2) := by
      have h_eq := Fintype.sum_equiv e.symm
        (fun j : Fin π.support.card ↦ π (e.symm j).val •
          ofSub (FiniteProbMeasure.dirac (e.symm j).val.1) (FiniteProbMeasure.dirac
              (e.symm j).val.2))
        (fun a : π.support ↦ π a.val •
          ofSub (FiniteProbMeasure.dirac a.val.1) (FiniteProbMeasure.dirac a.val.2))
        fun _ ↦ rfl
      rw [h_eq]
      have h_coe_sort :
          (∑ a : π.support, π a.val •
            ofSub (FiniteProbMeasure.dirac a.val.1) (FiniteProbMeasure.dirac a.val.2)) =
          ∑ a ∈ π.support, π a •
            ofSub (FiniteProbMeasure.dirac a.1) (FiniteProbMeasure.dirac a.2) :=
        Finset.sum_coe_sort π.support fun a : X × X ↦
          π a • ofSub (FiniteProbMeasure.dirac a.1) (FiniteProbMeasure.dirac a.2)
      rw [h_coe_sort]
      ext x
      rw [← toFunAddHom_apply x (ofSub p q), ← toFunAddHom_apply x, map_sum]
      simp_rw [toFunAddHom_apply]
      rw [ofSub_toFun, sub_apply, ← hπ.2.1, ← hπ.2.2]
      simp only [Finsupp.mapDomain, Finsupp.sum, smul_toFun, ofSub_toFun,
        FiniteProbMeasure.dirac_toFun, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, sum_apply, Finsupp.single_apply, mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by simp
    have hm_decomp :
        m = ∑ j : Fin π.support.card, (α * π (e.symm j).val) •
          ofSub (FiniteProbMeasure.dirac (e.symm j).val.1)
            (FiniteProbMeasure.dirac (e.symm j).val.2) := by
      rw [hm_pq, hπ_decomp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    have hcost_mem :
        (∑ j : Fin π.support.card,
          |α * π (e.symm j).val| * dist (e.symm j).val.1 (e.symm j).val.2) ∈ arensEellsNormSet m :=
      ⟨π.support.card, fun j ↦ α * π (e.symm j).val, fun j ↦ (e.symm j).val.1,
        fun j ↦ (e.symm j).val.2, hm_decomp, rfl⟩
    have hcost_eq :
        (∑ j : Fin π.support.card,
          |α * π (e.symm j).val| * dist (e.symm j).val.1 (e.symm j).val.2) =
          α * π.sum (fun e w ↦ w * dist e.1 e.2) := by
      rw [Fintype.sum_equiv e.symm _
        (fun a : π.support ↦ |α * π a.val| * dist a.val.1 a.val.2) fun _ ↦ rfl,
        Finset.sum_coe_sort π.support fun a : X × X ↦ |α * π a| * dist a.1 a.2,
        Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [abs_of_nonneg (mul_nonneg hα_pos.le (hπ.1 a)), mul_assoc]
    have hle_cost := csInf_le (arensEellsNormSet_bddBelow m) hcost_mem
    rw [hcost_eq] at hle_cost
    have hmul : α * π.sum (fun e w ↦ w * dist e.1 e.2) < ‖m‖ + ε := by
      have h1 := mul_lt_mul_of_pos_left hr_lt hα_pos
      rwa [mul_add, mul_inv_cancel_left₀ hα_pos.ne', mul_inv_cancel_left₀ hα_pos.ne'] at h1
    exact hle_cost.trans hmul.le

end PrimalNorm

section BasisAndEmbedding

variable {X : Type u}

/-- The basepoint difference element $\delta_x - \delta_{x_0} \in M(X)$. -/
@[expose]
def diracSub (x₀ x : X) : ZeroMassSignedMeasure X :=
  ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac x₀)

theorem diracSub_def (x₀ x : X) :
    diracSub x₀ x = ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac x₀) := rfl

@[simp, grind =]
theorem diracSub_toFun (x₀ x : X) :
    (diracSub x₀ x).toFun = Finsupp.single x 1 - Finsupp.single x₀ 1 := rfl

@[simp, grind =]
theorem diracSub_self (x₀ : X) : diracSub x₀ x₀ = 0 := by
  simp [diracSub_def]

/-- Subtracting two basepoint differences cancels the basepoint $\delta_{x_0}$. -/
theorem diracSub_sub_diracSub (x₀ x y : X) :
    diracSub x₀ x - diracSub x₀ y =
      ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac y) := by
  ext z
  simp [diracSub_toFun]

/-- The family $\{\delta_x - \delta_{x_0} \mid x \neq x_0\}$ is a Hamel basis of
`ZeroMassSignedMeasure X`. -/
@[expose]
def pointBasis (x₀ : X) :
    Module.Basis {x : X // x ≠ x₀} ℝ (ZeroMassSignedMeasure X) := by
  classical
  refine Module.Basis.mk (v := fun x : {x : X // x ≠ x₀} ↦ diracSub x₀ x.val) ?_ ?_
  · rw [linearIndependent_iff]
    intro l hl
    ext j
    have heval := congrArg (fun m : ZeroMassSignedMeasure X ↦ m.toFun j.val) hl
    simp only [Finsupp.linearCombination_apply, zero_toFun, FunLike.coe_zero,
      Pi.zero_apply] at heval
    have hsum : (l.sum fun i c ↦ c • diracSub x₀ i.val).toFun j.val = l j := by
      rw [← toFunAddHom_apply j.val, Finsupp.sum, map_sum]
      simp_rw [toFunAddHom_apply]
      have hterm : ∀ i : {x : X // x ≠ x₀},
          (l i • diracSub x₀ i.val).toFun j.val = if i = j then l j else 0 := fun i ↦ by
        simp only [smul_toFun, diracSub_toFun, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul]
        rw [Finsupp.single_eq_of_ne j.property, sub_zero]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
          rw [Finsupp.single_eq_of_ne hne.symm, mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
      by_cases hj : j ∈ l.support
      · simp [hj]
      · simp [hj, Finsupp.notMem_support_iff.mp hj]
    exact hsum ▸ heval
  · intro m _
    let S : Finset {x : X // x ≠ x₀} := (m.toFun.support.erase x₀).attach.map
      ⟨fun a : ↥(m.toFun.support.erase x₀) ↦
          (⟨a.val, (Finset.mem_erase.mp a.property).1⟩ : {x : X // x ≠ x₀}),
        fun _ _ h ↦ Subtype.ext (congrArg (fun u : {x : X // x ≠ x₀} ↦ u.val) h)⟩
    let l : {x : X // x ≠ x₀} →₀ ℝ := Finsupp.onFinset S (fun x ↦ m.toFun x.val) fun x hx ↦
      Finset.mem_map.mpr
        ⟨⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finsupp.mem_support_iff.mpr hx⟩⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hm : m = Finsupp.linearCombination ℝ
        (fun x : {x : X // x ≠ x₀} ↦ diracSub x₀ x.val) l := by
      ext y
      rw [← toFunAddHom_apply y m, ← toFunAddHom_apply y, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum]
      simp_rw [toFunAddHom_apply]
      have h_sub : (∑ a ∈ l.support, (l a • diracSub x₀ a.val).toFun y) =
          ∑ a ∈ S, m.toFun a.val * (diracSub x₀ a.val).toFun y := by
        rw [Finset.sum_subset Finsupp.support_onFinset_subset fun a _ ha ↦ by
          rw [Finsupp.notMem_support_iff.mp ha, zero_smul, zero_toFun, FunLike.coe_zero,
            Pi.zero_apply]]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [l]
      rw [h_sub]
      have hS_sum : (∑ a ∈ S, m.toFun a.val * (diracSub x₀ a.val).toFun y) =
          ∑ z ∈ m.toFun.support.erase x₀, m.toFun z * (diracSub x₀ z).toFun y := by
        dsimp only [S]
        rw [Finset.sum_map]
        exact Finset.sum_attach (m.toFun.support.erase x₀)
          fun z ↦ m.toFun z * (diracSub x₀ z).toFun y
      rw [hS_sum]
      by_cases hy : y = x₀
      · subst hy
        have hterm : ∀ z ∈ m.toFun.support.erase y,
            m.toFun z * (diracSub y z).toFun y = -m.toFun z := fun z hz ↦ by
          have hzy : z ≠ y := Finset.ne_of_mem_erase hz
          simp [diracSub_toFun, Finsupp.single_eq_of_ne hzy.symm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
        have h0 := m.sum_eq_zero
        rw [Finsupp.sum] at h0
        by_cases hmem : y ∈ m.toFun.support
        · rw [← Finset.add_sum_erase _ _ hmem] at h0
          linarith
        · rw [Finset.erase_eq_of_notMem hmem, h0, neg_zero]
          exact Finsupp.notMem_support_iff.mp hmem
      · have hterm : ∀ z ∈ m.toFun.support.erase x₀,
            m.toFun z * (diracSub x₀ z).toFun y = if z = y then m.toFun y else 0 := fun z _ ↦ by
          simp only [diracSub_toFun, FunLike.coe_sub, Pi.sub_apply]
          rw [Finsupp.single_eq_of_ne hy, sub_zero]
          by_cases h1 : z = y
          · subst h1; simp
          · rw [Finsupp.single_eq_of_ne (Ne.symm h1), mul_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · exact Finsupp.notMem_support_iff.mp fun h ↦ hmem (Finset.mem_erase.mpr ⟨hy, h⟩)
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨l, hm.symm⟩

@[simp, grind =]
theorem pointBasis_apply (x₀ : X) (x : {x : X // x ≠ x₀}) :
    pointBasis x₀ x = diracSub x₀ x.val := by
  simp [pointBasis]

section MetricEmbedding

variable [MetricSpace X]

@[simp, grind =]
theorem norm_diracSub_sub (x₀ x y : X) : ‖diracSub x₀ x - diracSub x₀ y‖ = dist x y := by
  rw [diracSub_sub_diracSub, ← FiniteProbMeasure.dist_eq_krNorm_sub,
    FiniteProbMeasure.dist_dirac_dirac]

@[simp, grind =]
theorem dist_diracSub (x₀ x y : X) : dist (diracSub x₀ x) (diracSub x₀ y) = dist x y := by
  rw [dist_eq_norm, norm_diracSub_sub]

/-- Basepoint difference embedding $x \mapsto \delta_x - \delta_{x_0}$ is an isometry. -/
theorem isometry_diracSub (x₀ : X) : Isometry (diracSub x₀) :=
  Isometry.of_dist_eq (dist_diracSub x₀)

/-- The image of $x \mapsto \delta_x - \delta_{x_0}$ is closed in `ZeroMassSignedMeasure X`. -/
theorem isClosed_range_diracSub (x₀ : X) : IsClosed (Set.range (diracSub x₀)) := by
  classical
  refine closure_subset_iff_isClosed.mp fun m hm ↦ ?_
  by_cases hm0 : m = 0
  · exact ⟨x₀, hm0 ▸ diracSub_self x₀⟩
  · let S : Finset X := insert x₀ m.toFun.support
    have hS_ne : S.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
    by_cases hex : ∃ s ∈ S, m = diracSub x₀ s
    · obtain ⟨s, -, hs⟩ := hex
      exact ⟨s, hs.symm⟩
    · push Not at hex
      have hsep : ∀ s : S, 0 < dist m (diracSub x₀ s.val) :=
          fun s ↦ dist_pos.mpr (hex s.val s.property)
      let δ₁ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne)
        fun s ↦ dist m (diracSub x₀ s.val)
      have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hsep s
      let δ₂ : ℝ := if h : (S.offDiag).Nonempty then
          (S.offDiag).inf' h fun p ↦ dist p.1 p.2
        else 1
      have hδ₂ : 0 < δ₂ := by
        dsimp [δ₂]
        split_ifs with hne
        · exact (Finset.lt_inf'_iff hne).mpr fun p hp ↦ dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
        · exact one_pos
      let ε : ℝ := min (δ₁ / 2) (δ₂ / 2)
      have hε : 0 < ε := lt_min (half_pos hδ₁) (half_pos hδ₂)
      obtain ⟨_, ⟨x, rfl⟩, hx_dist⟩ := Metric.mem_closure_iff.mp hm ε hε
      have hx_notMem : x ∉ S := fun hxS ↦ by
        have hle : δ₁ ≤ dist m (diracSub x₀ x) :=
          Finset.inf'_le (fun s : S ↦ dist m (diracSub x₀ s.val)) (Finset.mem_attach S ⟨x, hxS⟩)
        have hxlt : dist m (diracSub x₀ x) < δ₁ / 2 := hx_dist.trans_le (min_le_left _ _)
        linarith
      have hx_sep : ∀ s ∈ S, ε ≤ dist x s := fun s hs ↦ by
        have hle1 : δ₁ ≤ dist m (diracSub x₀ s) :=
          Finset.inf'_le (fun u : S ↦ dist m (diracSub x₀ u.val)) (Finset.mem_attach S ⟨s, hs⟩)
        have htri := dist_triangle m (diracSub x₀ x) (diracSub x₀ s)
        rw [dist_diracSub] at htri
        have hlt1 : dist m (diracSub x₀ x) < δ₁ / 2 := hx_dist.trans_le (min_le_left _ _)
        linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
      let f : X → ℝ := fun z ↦ max 0 (ε - dist x z)
      have hf_lip : LipschitzWith 1 f := by
        have h1 : LipschitzWith 1 (fun z : X ↦ ε - dist x z) := by
          simpa using (LipschitzWith.const ε).sub (LipschitzWith.dist_right x)
        simpa [f] using (LipschitzWith.const (0 : ℝ)).max h1
      have hf_zero_S : ∀ s ∈ S, f s = 0 := fun s hs ↦ max_eq_left (sub_nonpos.mpr (hx_sep s hs))
      have hm_int : m.integral f = 0 := by
        rw [integral_def, Finsupp.sum]
        exact Finset.sum_eq_zero fun s hs ↦ by
          rw [hf_zero_S s (Finset.mem_insert_of_mem hs), mul_zero]
      have hdirac_int : (diracSub x₀ x).integral f = ε := by
        rw [diracSub_def, integral_ofSub, FiniteProbMeasure.integral_dirac,
          FiniteProbMeasure.integral_dirac, hf_zero_S x₀ (Finset.mem_insert_self _ _), sub_zero]
        simp [f, hε.le]
      have hle := abs_integral_le_krNorm (diracSub x₀ x - m) hf_lip
      rw [integral_sub, hdirac_int, hm_int, sub_zero, abs_of_pos hε, ← norm_def,
        ← dist_eq_norm, dist_comm] at hle
      linarith

/-- The map $x \mapsto \delta_x - \delta_{x_0}$ is a closed isometric embedding of $X$ into
`ZeroMassSignedMeasure X`. -/
theorem isClosedEmbedding_diracSub (x₀ : X) : IsClosedEmbedding (diracSub x₀) :=
  ⟨(isometry_diracSub x₀).isEmbedding, isClosed_range_diracSub x₀⟩

end MetricEmbedding

end BasisAndEmbedding

/-! ### 2. Pushforward Group Action and Lipschitz Functoriality -/

section PushforwardAction

variable {G X Y : Type*}

/-- Pushforward of a zero-mass signed measure along a map `f : X → Y`. -/
@[expose]
def map (f : X → Y) (m : ZeroMassSignedMeasure X) : ZeroMassSignedMeasure Y where
  toFun := m.toFun.mapDomain f
  sum_eq_zero := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact m.sum_eq_zero

theorem map_def (f : X → Y) (m : ZeroMassSignedMeasure X) :
    (map f m).toFun = m.toFun.mapDomain f := rfl

@[simp, grind =]
theorem map_toFun (f : X → Y) (m : ZeroMassSignedMeasure X) :
    (map f m).toFun = m.toFun.mapDomain f := rfl

@[simp, grind =]
theorem map_zero (f : X → Y) : map f (0 : ZeroMassSignedMeasure X) = 0 := by
  ext y; simp

@[simp, grind =]
theorem map_add (f : X → Y) (m₁ m₂ : ZeroMassSignedMeasure X) :
    map f (m₁ + m₂) = map f m₁ + map f m₂ := by
  ext y; simp [Finsupp.mapDomain_add]

@[simp, grind =]
theorem map_smul (f : X → Y) (c : ℝ) (m : ZeroMassSignedMeasure X) :
    map f (c • m) = c • map f m := by
  ext y; simp [Finsupp.mapDomain_smul]

@[simp, grind =]
theorem map_neg (f : X → Y) (m : ZeroMassSignedMeasure X) :
    map f (-m) = -map f m := by
  rw [← neg_one_smul ℝ m, map_smul, neg_one_smul]

@[simp, grind =]
theorem map_sub (f : X → Y) (m₁ m₂ : ZeroMassSignedMeasure X) :
    map f (m₁ - m₂) = map f m₁ - map f m₂ := by
  ext y; simp [Finsupp.mapDomain_sub]

@[simp, grind =]
theorem map_id (m : ZeroMassSignedMeasure X) : map id m = m := by
  ext x; simp

@[simp, grind =]
theorem map_comp {Z : Type*} (g : Y → Z) (f : X → Y) (m : ZeroMassSignedMeasure X) :
    map (g ∘ f) m = map g (map f m) := by
  ext z
  rw [map_toFun, map_toFun, map_toFun, Finsupp.mapDomain_comp]

@[simp, grind =]
theorem integral_map (f : X → Y) (m : ZeroMassSignedMeasure X) (φ : Y → ℝ) :
    (map f m).integral φ = m.integral (φ ∘ f) := by
  rw [integral_def, map_toFun,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  rfl

@[simp, grind =]
theorem map_diracSub (f : X → Y) (x₀ x : X) :
    map f (diracSub x₀ x) = diracSub (f x₀) (f x) := by
  ext y
  simp [diracSub_toFun, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

/-- Pushforward along `f : X → Y` as an `ℝ`-linear map
`ZeroMassSignedMeasure X →ₗ[ℝ] ZeroMassSignedMeasure Y`. -/
@[expose]
def mapLinear (f : X → Y) : ZeroMassSignedMeasure X →ₗ[ℝ] ZeroMassSignedMeasure Y where
  toFun := map f
  map_add' := map_add f
  map_smul' := map_smul f

@[simp, grind =]
theorem mapLinear_apply (f : X → Y) (m : ZeroMassSignedMeasure X) :
    mapLinear f m = map f m := rfl

section LipschitzBound

variable [MetricSpace X] [MetricSpace Y]

/-- Pushforward along a `K`-Lipschitz map scales the Arens–Eells norm by at most `K`. -/
theorem norm_map_le {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (m : ZeroMassSignedMeasure X) :
    ‖map f m‖ ≤ (K : ℝ) * ‖m‖ := by
  rw [norm_def, krNorm_def]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le, by simp⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  rw [integral_map]
  by_cases hK : K = 0
  · subst hK
    have hconst : ∀ x₁ x₂ : X, φ (f x₁) = φ (f x₂) := fun x₁ x₂ ↦ by
      have h0 : dist (f x₁) (f x₂) ≤ 0 := by simpa using hf.dist_le_mul x₁ x₂
      have hfeq : f x₁ = f x₂ := dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
      rw [hfeq]
    rcases isEmpty_or_nonempty X with hX | hneX
    · have hm0 : m = 0 := by ext x; exact isEmptyElim x
      simp [hm0]
    · obtain ⟨x₀⟩ := hneX
      have heq : (φ ∘ f) = fun _ ↦ φ (f x₀) := funext fun x ↦ hconst x x₀
      rw [heq, integral_const, abs_zero]
      positivity
  · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    let ψ : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * φ (f x)
    have hψ : LipschitzWith 1 ψ := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, show ψ x₁ - ψ x₂ =
        (K : ℝ)⁻¹ * (φ (f x₁) - φ (f x₂)) by simp only [ψ]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
      have h1 : |φ (f x₁) - φ (f x₂)| ≤ dist (f x₁) (f x₂) := by
        simpa [Real.dist_eq] using hφ.dist_le_mul (f x₁) (f x₂)
      have h2 := h1.trans (hf.dist_le_mul x₁ x₂)
      rwa [inv_mul_le_iff₀ hKpos]
    have hbound := abs_integral_le_krNorm m hψ
    have hint : m.integral ψ = (K : ℝ)⁻¹ * m.integral (φ ∘ f) := by
      simp only [integral_def, ψ, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by simp [Function.comp_apply]; ring
    rw [hint, abs_mul, abs_of_pos (inv_pos.mpr hKpos), inv_mul_le_iff₀ hKpos] at hbound
    exact hbound.trans_eq rfl

/-- Bundled continuous linear pushforward along a `K`-Lipschitz map `f : X → Y`. -/
@[expose]
def mapCLM {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ZeroMassSignedMeasure X →L[ℝ] ZeroMassSignedMeasure Y :=
  (mapLinear f).mkContinuous K fun m ↦ (norm_map_le hf m)

@[simp, grind =]
theorem mapCLM_apply {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (m : ZeroMassSignedMeasure X) :
    mapCLM hf m = map f m := rfl

theorem continuous_map_of_lipschitzWith {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    Continuous (map f : ZeroMassSignedMeasure X → ZeroMassSignedMeasure Y) :=
  (mapCLM hf).continuous

end LipschitzBound

section Action

variable [Monoid G] [MulAction G X]

/-- Left pushforward `MulAction` of `G` on `ZeroMassSignedMeasure X`. -/
instance instMulAction : MulAction G (ZeroMassSignedMeasure X) where
  smul g m := map (g • ·) m
  one_smul m := by
    have hone : ((1 : G) • · : X → X) = id := funext (one_smul G)
    change map ((1 : G) • ·) m = m
    rw [hone, map_id]
  mul_smul g₁ g₂ m := by
    change map ((g₁ * g₂) • ·) m = map (g₁ • ·) (map (g₂ • ·) m)
    rw [← map_comp]
    congr 1; ext x; exact mul_smul g₁ g₂ x

theorem smul_eq_map (g : G) (m : ZeroMassSignedMeasure X) : g • m = map (g • ·) m := rfl

/-- `G`-action on `ZeroMassSignedMeasure X` distributes over addition and preserves zero. -/
instance instDistribMulAction : DistribMulAction G (ZeroMassSignedMeasure X) where
  smul_zero g := map_zero (g • ·)
  smul_add g m₁ m₂ := map_add (g • ·) m₁ m₂

/-- `G`-action commutes with real scalar multiplication on `ZeroMassSignedMeasure X`. -/
instance instSMulCommClass : SMulCommClass G ℝ (ZeroMassSignedMeasure X) where
  smul_comm g c m := map_smul (g • ·) c m

@[simp, grind =]
theorem smul_diracSub (g : G) (x₀ x : X) :
    g • diracSub x₀ x = diracSub (g • x₀) (g • x) :=
  map_diracSub (g • ·) x₀ x

/-- When `x₀` is a `G`-fixed point, the pushforward action on `ZeroMassSignedMeasure X` sends
$\sum_i \lambda_i (\delta_{x_i} - \delta_{x_0})$ to
$\sum_i \lambda_i (\delta_{g x_i} - \delta_{x_0})$. -/
theorem smul_sum_diracSub_of_fixed {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → X) (g : G) :
    g • (∑ i ∈ s, c i • diracSub x₀ (x i)) = ∑ i ∈ s, c i • diracSub x₀ (g • x i) := by
  simp only [Finset.smul_sum, smul_comm g, smul_diracSub, hx₀ g]

/-- Equivariant continuous embedding $x \mapsto \delta_x - \delta_{x_0}$ when $x_0 \in X^G$. -/
@[expose]
def diracSubEquivariantMap [MetricSpace X] (x₀ : X)
    (hx₀ : ∀ g : G, g • x₀ = x₀) :
    EquivariantMap G X (ZeroMassSignedMeasure X) where
  toContinuousMap := ⟨diracSub x₀, (isometry_diracSub x₀).continuous⟩
  map_smul' g x := by simp [hx₀ g]

@[simp, grind =]
theorem diracSubEquivariantMap_apply [MetricSpace X] (x₀ : X)
    (hx₀ : ∀ g : G, g • x₀ = x₀) (x : X) :
    diracSubEquivariantMap x₀ hx₀ x = diracSub x₀ x := rfl

/-- Basepoint-coordinate formula
$\tilde{\pi}(g, \sum_i \lambda_i (\delta_{x_i} - \delta_{x_0})) =
\sum_i \lambda_i (\delta_{g \cdot x_i} - \delta_{x_0})$
evaluated on the Hamel basis `pointBasis x₀`. -/
@[expose]
def tildePi (x₀ : X) (g : G) (m : ZeroMassSignedMeasure X) : ZeroMassSignedMeasure X :=
  ((pointBasis x₀).repr m).sum fun x c ↦ c • diracSub x₀ (g • x.val)

theorem tildePi_def (x₀ : X) (g : G) (m : ZeroMassSignedMeasure X) :
    tildePi x₀ g m = ((pointBasis x₀).repr m).sum fun x c ↦ c • diracSub x₀ (g • x.val) := rfl

@[simp, grind =]
theorem tildePi_zero (x₀ : X) (g : G) : tildePi x₀ g (0 : ZeroMassSignedMeasure X) = 0 := by
  simp [tildePi_def]

@[simp, grind =]
theorem tildePi_add (x₀ : X) (g : G) (m₁ m₂ : ZeroMassSignedMeasure X) :
    tildePi x₀ g (m₁ + m₂) = tildePi x₀ g m₁ + tildePi x₀ g m₂ := by
  simp only [tildePi_def, LinearEquiv.map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp, grind =]
theorem tildePi_smul (x₀ : X) (g : G) (c : ℝ) (m : ZeroMassSignedMeasure X) :
    tildePi x₀ g (c • m) = c • tildePi x₀ g m := by
  rw [tildePi_def, tildePi_def, LinearEquiv.map_smul,
    show ((c • (pointBasis x₀).repr m).sum fun x (a : ℝ) ↦ a • diracSub x₀ (g • x.val)) =
      ((pointBasis x₀).repr m).sum fun x a ↦ (c * a) • diracSub x₀ (g • x.val) from
      Finsupp.sum_smul_index' fun _ ↦ zero_smul ℝ _]
  simp_rw [mul_smul]
  exact (Finsupp.smul_sum).symm

@[simp, grind =]
theorem tildePi_diracSub_of_ne (x₀ : X) (g : G) {x : X} (hx : x ≠ x₀) :
    tildePi x₀ g (diracSub x₀ x) = diracSub x₀ (g • x) := by
  rw [tildePi_def, ← pointBasis_apply x₀ ⟨x, hx⟩, Module.Basis.repr_self, Finsupp.sum_single_index]
  · simp
  · simp

theorem tildePi_one (x₀ : X) (m : ZeroMassSignedMeasure X) : tildePi x₀ (1 : G) m = m := by
  rw [tildePi_def]
  conv_rhs => rw [← (pointBasis x₀).linearCombination_repr m, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [one_smul, pointBasis_apply]

/-- When `x₀` is fixed by every element of `G`, `tildePi x₀` coincides with the pushforward
group action `•` on `ZeroMassSignedMeasure X`. -/
theorem tildePi_eq_smul_of_fixed {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (g : G)
    (m : ZeroMassSignedMeasure X) : tildePi x₀ g m = g • m := by
  rw [tildePi_def]
  conv_rhs => rw [← (pointBasis x₀).linearCombination_repr m, Finsupp.linearCombination_apply,
    Finsupp.sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_comm, pointBasis_apply, smul_diracSub, hx₀ g]

end Action

section IsometricAndContinuous

variable [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Under an isometric $G$-action on $X$, $G$ acts by linear isometries on
`ZeroMassSignedMeasure X`. -/
instance instIsIsometricSMul : IsIsometricSMul G (ZeroMassSignedMeasure X) where
  isometry_smul g := Isometry.of_dist_eq fun m₁ m₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    refine le_antisymm ?_ ?_
    · rw [smul_eq_map]
      simpa using norm_map_le (isometry_smul X g).lipschitzWith (m₁ - m₂)
    · have hinv := norm_map_le (isometry_smul X g⁻¹).lipschitzWith (g • (m₁ - m₂))
      rw [← smul_eq_map g⁻¹ (g • (m₁ - m₂)), inv_smul_smul, NNReal.coe_one, one_mul] at hinv
      exact hinv

/-- When $G$ acts continuously and by isometries on $(X, d)$, the pushforward action on
`ZeroMassSignedMeasure X` is jointly continuous. -/
instance instContinuousSMul [TopologicalSpace G] [ContinuousSMul G X] :
    ContinuousSMul G (ZeroMassSignedMeasure X) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, m₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, μ, y, z, hm₀⟩ := exists_decomposition_of_mem m₀
    have hcont_pt : ∀ j : Fin n,
        ∀ᶠ g in 𝓝 g₀, |μ j| * dist (g • y j) (g₀ • y j) + |μ j| * dist (g • z j) (g₀ • z j) <
          ε / (2 * (n + 1 : ℝ)) := fun j ↦ by
      have ht : Tendsto (fun g : G ↦
          |μ j| * dist (g • y j) (g₀ • y j) + |μ j| * dist (g • z j) (g₀ • z j))
          (𝓝 g₀) (𝓝 0) := by
        have hcy : Continuous (fun g : G ↦ dist (g • y j) (g₀ • y j)) :=
          (continuous_id.smul continuous_const).dist continuous_const
        have hy : Tendsto (fun g : G ↦ dist (g • y j) (g₀ • y j)) (𝓝 g₀) (𝓝 0) := by
          simpa using hcy.continuousAt (x := g₀) |>.tendsto
        have hcz : Continuous (fun g : G ↦ dist (g • z j) (g₀ • z j)) :=
          (continuous_id.smul continuous_const).dist continuous_const
        have hz : Tendsto (fun g : G ↦ dist (g • z j) (g₀ • z j)) (𝓝 g₀) (𝓝 0) := by
          simpa using hcz.continuousAt (x := g₀) |>.tendsto
        simpa using (hy.const_mul |μ j|).add (hz.const_mul |μ j|)
      exact ht (gt_mem_nhds (by positivity))
    obtain ⟨U, hU_bound, hU_open, hg₀U⟩ := eventually_nhds_iff.mp (eventually_all.mpr hcont_pt)
    rw [Filter.Eventually, nhds_prod_eq]
    refine Filter.mem_prod_iff.mpr
      ⟨U, hU_open.mem_nhds hg₀U, Metric.ball m₀ (ε / 2),
        Metric.ball_mem_nhds m₀ (half_pos hε), ?_⟩
    rintro ⟨g, m⟩ ⟨hgU, hm_ball⟩
    have h1 : dist (g • m) (g • m₀) = dist m m₀ := (isometry_smul _ g).dist_eq m m₀
    have h2 : dist (g • m₀) (g₀ • m₀) < ε / 2 := by
      rw [dist_eq_norm, hm₀, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin n,
          ‖g • (μ j • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j))) -
            g₀ • (μ j • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)))‖ ≤
            |μ j| * dist (g • y j) (g₀ • y j) + |μ j| * dist (g • z j) (g₀ • z j) := fun j ↦ by
        rw [smul_comm g, smul_comm g₀, ← smul_sub, norm_smul, Real.norm_eq_abs, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsub :
            g • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)) -
              g₀ • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)) =
              ofSub (FiniteProbMeasure.dirac (g • y j)) (FiniteProbMeasure.dirac (g₀ • y j)) -
                ofSub (FiniteProbMeasure.dirac (g • z j)) (FiniteProbMeasure.dirac (g₀ • z j)) := by
          rw [show ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)) =
            diracSub (z j) (y j) from rfl, smul_diracSub, smul_diracSub]
          ext x
          simp [diracSub_toFun, ofSub_toFun]
          ring
        rw [hsub]
        refine (norm_sub_le _ _).trans_eq ?_
        rw [← FiniteProbMeasure.dist_eq_krNorm_sub, ← FiniteProbMeasure.dist_eq_krNorm_sub,
          FiniteProbMeasure.dist_dirac_dirac, FiniteProbMeasure.dist_dirac_dirac]
      refine (norm_sum_le _ _).trans_lt ?_
      have hsum_lt : (∑ j : Fin n,
          ‖g • (μ j • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j))) -
            g₀ • (μ j • ofSub (FiniteProbMeasure.dirac (y j)) (FiniteProbMeasure.dirac (z j)))‖) ≤
          ∑ j : Fin n, (|μ j| * dist (g • y j) (g₀ • y j) + |μ j| * dist (g • z j) (g₀ • z j)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      have hsum_bound :
          (∑ j : Fin n, (|μ j| * dist (g • y j) (g₀ • y j) + |μ j| * dist (g • z j) (g₀ • z j))) <
            ε / 2 := by
        by_cases hn : n = 0
        · subst hn; simp [half_pos hε]
        · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
          calc
            ∑ j : Fin n, (|μ j| * dist (g • y j) (g₀ • y j) + |μ j| * dist (g • z j) (g₀ • z j))
              < ∑ _j : Fin n, (ε / (2 * (n + 1 : ℝ))) :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hU_bound g hgU j
            _ = n * (ε / (2 * (n + 1 : ℝ))) := by simp
            _ ≤ ε / 2 := by
                have hn1 : (0 : ℝ) < n + 1 := by positivity
                rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
      exact hsum_lt.trans_lt hsum_bound
    exact (dist_triangle (g • m) (g • m₀) (g₀ • m₀)).trans_lt
      (by linarith [Metric.mem_ball.mp hm_ball])

end IsometricAndContinuous

end PushforwardAction

end PaperLib.OptimalTransport.ZeroMassSignedMeasure
