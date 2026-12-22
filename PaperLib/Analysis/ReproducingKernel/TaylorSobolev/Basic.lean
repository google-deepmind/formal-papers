module

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# One-Dimensional Taylor–Sobolev Reproducing Kernel Hilbert Spaces

This module constructs the canonical one-dimensional Taylor–Sobolev reproducing kernel Hilbert
spaces $\mathcal{W}_2^r[a, b]$ directly on Mathlib's `RKHS ℝ H X ℝ` interface, together with
their Peano reproducing kernels, smooth embeddings via Taylor's integral remainder formula, and
closed-form reproducing kernels on $[0, 1]$ for $r \in \{1, 2, 3\}$ with homogeneous boundary
conditions.

## Main declarations

- Carrier & Hilbert structure: `TaylorSobolev.TaylorSobolevSpace`,
  `TaylorSobolev.TaylorSobolevSpace.initJet`, `TaylorSobolev.TaylorSobolevSpace.topDeriv`,
  `TaylorSobolev.mkPair`, `TaylorSobolev.toLpEquiv`, `TaylorSobolev.inner_eq`,
  `TaylorSobolev.norm_sq_eq`.
- Peano reproducing kernel & `RKHS` instance: `TaylorSobolev.memLp_peanoKernel`,
  `TaylorSobolev.kernelElem`, `TaylorSobolev.evalCLM`, `TaylorSobolev.evalCLM_apply`,
  `TaylorSobolev.coeCLM_injective`, `TaylorSobolev.instRKHS`, `TaylorSobolev.scalarKer_eq`,
  `TaylorSobolev.continuous_kernelElem`, `TaylorSobolev.continuous_kerFun`,
  `TaylorSobolev.continuous_coe`, `TaylorSobolev.tendstoUniformly_of_tendsto`.
- Smooth embedding: `TaylorSobolev.ofContDiffOn`, `TaylorSobolev.ofContDiffOn_apply`.
- Unit-interval closed-form spline kernels & boundary subspaces:
  `TaylorSobolev.unitKernel1`, `TaylorSobolev.scalarKer_unit1_apply`,
  `TaylorSobolev.zeroLeftSubmodule2`, `TaylorSobolev.unitKernel2`,
  `TaylorSobolev.scalarKer_zeroLeftSubmodule2_apply`,
  `TaylorSobolev.dirichletSubmodule3`, `TaylorSobolev.unitKernel3`,
  `TaylorSobolev.scalarKer_dirichletSubmodule3_apply`,
  `TaylorSobolev.continuous_kerFun_zeroLeftSubmodule2`,
  `TaylorSobolev.continuous_kerFun_dirichletSubmodule3`,
  `TaylorSobolev.constOne`, `TaylorSobolev.instNontrivial`,
  `TaylorSobolev.instNontrivialZeroLeftSubmodule2`,
  `TaylorSobolev.instNontrivialDirichletSubmodule3`,
  `TaylorSobolev.not_reproducing_unitKernel2_unconstrained`,
  `TaylorSobolev.not_reproducing_unitKernel3_unconstrained`.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology Nat

namespace TaylorSobolev

/-! ### Carrier and Hilbert space structure -/

section Carrier

/-- The one-dimensional Taylor–Sobolev Hilbert space $\mathcal{W}_2^r[a, b]$ represented via
the isometric `L²`-product of the initial Taylor jet $(f(a), f'(a), \dots, f^{(r-1)}(a)) \in
\mathbb{R}^r$ and the highest weak derivative $f^{(r)} \in L^2((a, b))$. -/
@[ext]
structure TaylorSobolevSpace (r : ℕ) (a b : ℝ) where
  /-- Underlying `L²`-product pair `(initJet, topDeriv)`. -/
  rep : WithLp 2
    (EuclideanSpace ℝ (Fin r) × Lp ℝ 2 (volume.restrict (Ioo a b)))

variable {r : ℕ} {a b : ℝ}

/-- The initial Taylor jet `(f(a), f'(a), ..., f^{(r-1)}(a))` in `EuclideanSpace ℝ (Fin r)`. -/
def TaylorSobolevSpace.initJet (u : TaylorSobolevSpace r a b) : EuclideanSpace ℝ (Fin r) :=
  (WithLp.ofLp u.rep).1

/-- The top weak derivative `f^{(r)}` in `L²((a, b))`. -/
def TaylorSobolevSpace.topDeriv (u : TaylorSobolevSpace r a b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (WithLp.ofLp u.rep).2

/-- Construct an element of `TaylorSobolevSpace r a b` from its initial Taylor jet and
`L²((a, b))` top derivative. -/
def mkPair (c : EuclideanSpace ℝ (Fin r))
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) : TaylorSobolevSpace r a b :=
  ⟨WithLp.toLp 2 (c, g)⟩

/-- Definitional equation for `TaylorSobolevSpace.initJet`. -/
theorem initJet_def (u : TaylorSobolevSpace r a b) : u.initJet = (WithLp.ofLp u.rep).1 := by rfl

/-- Definitional equation for `TaylorSobolevSpace.topDeriv`. -/
theorem topDeriv_def (u : TaylorSobolevSpace r a b) : u.topDeriv = (WithLp.ofLp u.rep).2 := by rfl

/-- Definitional equation for `mkPair`. -/
theorem mkPair_def (c : EuclideanSpace ℝ (Fin r))
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) : mkPair c g = ⟨WithLp.toLp 2 (c, g)⟩ := by rfl

@[simp, grind =]
theorem initJet_mkPair (c : EuclideanSpace ℝ (Fin r)) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (mkPair c g).initJet = c := by rfl

@[simp, grind =]
theorem topDeriv_mkPair (c : EuclideanSpace ℝ (Fin r)) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (mkPair c g).topDeriv = g := by rfl

@[simp, grind =]
theorem mkPair_initJet_topDeriv (u : TaylorSobolevSpace r a b) :
    mkPair u.initJet u.topDeriv = u := by rfl

/-- Componentwise extensionality for `TaylorSobolevSpace`. -/
theorem ext_components {u v : TaylorSobolevSpace r a b}
    (h1 : u.initJet = v.initJet) (h2 : u.topDeriv = v.topDeriv) : u = v :=
  TaylorSobolevSpace.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h2))

/-- Normed additive commutative group structure on `TaylorSobolevSpace r a b` inherited from the
underlying `L²`-product. -/
instance instNormedAddCommGroup : NormedAddCommGroup (TaylorSobolevSpace r a b) where
  add u v := ⟨u.rep + v.rep⟩
  zero := ⟨0⟩
  neg u := ⟨-u.rep⟩
  sub u v := ⟨u.rep - v.rep⟩
  nsmul n u := ⟨n • u.rep⟩
  zsmul n u := ⟨n • u.rep⟩
  add_assoc u v w := by ext; exact add_assoc u.rep v.rep w.rep
  zero_add u := by ext; exact zero_add u.rep
  add_zero u := by ext; exact add_zero u.rep
  nsmul_zero u := by ext; exact zero_nsmul u.rep
  nsmul_succ n u := by ext; exact succ_nsmul u.rep n
  zsmul_zero' u := by ext; exact zero_zsmul u.rep
  zsmul_succ' n u := by ext; exact SubNegMonoid.zsmul_succ' n u.rep
  zsmul_neg' n u := by ext; exact SubNegMonoid.zsmul_neg' n u.rep
  sub_eq_add_neg u v := by ext; exact sub_eq_add_neg u.rep v.rep
  neg_add_cancel u := by ext; exact neg_add_cancel u.rep
  add_comm u v := by ext; exact add_comm u.rep v.rep
  norm u := ‖u.rep‖
  dist u v := dist u.rep v.rep
  dist_self u := dist_self u.rep
  dist_comm u v := dist_comm u.rep v.rep
  dist_triangle u v w := dist_triangle u.rep v.rep w.rep
  eq_of_dist_eq_zero {u v} h := TaylorSobolevSpace.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by rw [dist_comm, dist_eq_norm, sub_eq_neg_add]; rfl

/-- Real scalar multiplication on `TaylorSobolevSpace r a b`. -/
instance instSMul : SMul ℝ (TaylorSobolevSpace r a b) where smul c u := ⟨c • u.rep⟩

/-- Real normed vector space structure on `TaylorSobolevSpace r a b`. -/
instance instNormedSpace : NormedSpace ℝ (TaylorSobolevSpace r a b) where
  one_smul u := by ext; exact one_smul ℝ u.rep
  mul_smul c d u := by ext; exact mul_smul c d u.rep
  smul_zero c := by ext; exact smul_zero c
  smul_add c u v := by ext; exact smul_add c u.rep v.rep
  add_smul c d u := by ext; exact add_smul c d u.rep
  zero_smul u := by ext; exact zero_smul ℝ u.rep
  norm_smul_le c u := norm_smul_le c u.rep

/-- Real inner product structure on `TaylorSobolevSpace r a b`. -/
instance instInner : Inner ℝ (TaylorSobolevSpace r a b) where inner u v := ⟪u.rep, v.rep⟫_ℝ

/-- Real inner product space structure on `TaylorSobolevSpace r a b`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (TaylorSobolevSpace r a b) where
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.rep
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.rep v.rep
  add_left u v w := InnerProductSpace.add_left u.rep v.rep w.rep
  smul_left u v c := InnerProductSpace.smul_left u.rep v.rep c

@[simp, grind =] theorem rep_zero : (0 : TaylorSobolevSpace r a b).rep = 0 := by rfl

@[simp, grind =] theorem rep_add (u v : TaylorSobolevSpace r a b) :
    (u + v).rep = u.rep + v.rep := by rfl

@[simp, grind =] theorem rep_sub (u v : TaylorSobolevSpace r a b) :
    (u - v).rep = u.rep - v.rep := by rfl

@[simp, grind =] theorem rep_neg (u : TaylorSobolevSpace r a b) : (-u).rep = -u.rep := by rfl

@[simp, grind =] theorem rep_smul (c : ℝ) (u : TaylorSobolevSpace r a b) :
    (c • u).rep = c • u.rep := by rfl

@[simp, grind =] theorem initJet_zero : (0 : TaylorSobolevSpace r a b).initJet = 0 := by rfl

@[simp, grind =] theorem initJet_add (u v : TaylorSobolevSpace r a b) :
    (u + v).initJet = u.initJet + v.initJet := by rfl

@[simp, grind =] theorem initJet_sub (u v : TaylorSobolevSpace r a b) :
    (u - v).initJet = u.initJet - v.initJet := by rfl

@[simp, grind =] theorem initJet_neg (u : TaylorSobolevSpace r a b) :
    (-u).initJet = -u.initJet := by rfl

@[simp, grind =] theorem initJet_smul (c : ℝ) (u : TaylorSobolevSpace r a b) :
    (c • u).initJet = c • u.initJet := by rfl

@[simp, grind =] theorem topDeriv_zero : (0 : TaylorSobolevSpace r a b).topDeriv = 0 := by rfl

@[simp, grind =] theorem topDeriv_add (u v : TaylorSobolevSpace r a b) :
    (u + v).topDeriv = u.topDeriv + v.topDeriv := by rfl

@[simp, grind =] theorem topDeriv_sub (u v : TaylorSobolevSpace r a b) :
    (u - v).topDeriv = u.topDeriv - v.topDeriv := by rfl

@[simp, grind =] theorem topDeriv_neg (u : TaylorSobolevSpace r a b) :
    (-u).topDeriv = -u.topDeriv := by rfl

@[simp, grind =] theorem topDeriv_smul (c : ℝ) (u : TaylorSobolevSpace r a b) :
    (c • u).topDeriv = c • u.topDeriv := by rfl

/-- Linear isometric equivalence between `TaylorSobolevSpace r a b` and the `L²`-product
`WithLp 2 (EuclideanSpace ℝ (Fin r) × Lp ℝ 2 (volume.restrict (Ioo a b)))`. -/
def toLpEquiv :
    TaylorSobolevSpace r a b ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin r) × Lp ℝ 2 (volume.restrict (Ioo a b))) where
  toFun u := u.rep
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem toLpEquiv_apply (u : TaylorSobolevSpace r a b) : toLpEquiv u = u.rep := by rfl

@[simp, grind =]
theorem toLpEquiv_symm_apply
    (p : WithLp 2 (EuclideanSpace ℝ (Fin r) × Lp ℝ 2 (volume.restrict (Ioo a b)))) :
    (toLpEquiv (r := r) (a := a) (b := b)).symm p = ⟨p⟩ := by rfl

/-- Completeness of `TaylorSobolevSpace r a b` inherited via `toLpEquiv`. -/
instance instCompleteSpace : CompleteSpace (TaylorSobolevSpace r a b) :=
  (toLpEquiv (r := r) (a := a) (b := b)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Explicit inner product formula on `TaylorSobolevSpace r a b`. -/
theorem inner_eq (u v : TaylorSobolevSpace r a b) :
    ⟪u, v⟫_ℝ = (∑ i : Fin r, u.initJet i * v.initJet i) + ⟪u.topDeriv, v.topDeriv⟫_ℝ := by
  change ⟪u.rep, v.rep⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  congr 1
  simp [TaylorSobolevSpace.initJet, PiLp.inner_apply, mul_comm]

/-- Explicit squared norm formula on `TaylorSobolevSpace r a b`. -/
theorem norm_sq_eq (u : TaylorSobolevSpace r a b) :
    ‖u‖ ^ 2 = (∑ i : Fin r, (u.initJet i) ^ 2) + ‖u.topDeriv‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, ← real_inner_self_eq_norm_sq]
  simp [sq]

end Carrier

/-! ### Peano reproducing kernel, point evaluation, and `RKHS` instance -/

section PeanoRKHS

private lemma aestronglyMeasurable_peanoKernel (r : ℕ) (a b x : ℝ) :
    AEStronglyMeasurable
      ((Ioo a x).indicator fun t ↦ (x - t) ^ (r - 1) / ((r - 1)! : ℝ))
      (volume.restrict (Ioo a b)) :=
  ((((continuous_const.sub continuous_id).pow (r - 1)).div_const _).measurable.indicator
    measurableSet_Ioo).aestronglyMeasurable

private lemma norm_peanoKernel_le (r : ℕ) {a b : ℝ} (x : Icc a b) (t : ℝ) :
    ‖(Ioo a (x : ℝ)).indicator (fun s ↦ ((x : ℝ) - s) ^ (r - 1) / ((r - 1)! : ℝ)) t‖ ≤
      (b - a) ^ (r - 1) / ((r - 1)! : ℝ) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr (x.property.1.trans x.property.2)
  have hfac : (0 : ℝ) < ((r - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  by_cases ht : t ∈ Ioo a (x : ℝ)
  · simp only [Set.indicator_of_mem ht, Real.norm_eq_abs]
    have hxt : 0 ≤ (x : ℝ) - t := sub_nonneg.mpr ht.2.le
    rw [abs_of_nonneg (div_nonneg (pow_nonneg hxt _) hfac.le)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hxt
        (sub_le_sub x.property.2 ht.1.le) _) hfac.le
  · simp only [Set.indicator_of_notMem ht, norm_zero]
    exact div_nonneg (pow_nonneg hba _) hfac.le

/-- The truncated Peano kernel `t ↦ 1_{(a, x)}(t) (x - t)^{r - 1} / (r - 1)!` belongs to
`L²((a, b))` for every `x ∈ [a, b]`. -/
theorem memLp_peanoKernel (r : ℕ) (a b : ℝ) (x : Icc a b) :
    MemLp ((Ioo a (x : ℝ)).indicator fun t ↦ ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) 2
      (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact MemLp.of_bound (aestronglyMeasurable_peanoKernel r a b x)
    ((b - a) ^ (r - 1) / ((r - 1)! : ℝ)) (Eventually.of_forall fun t ↦ norm_peanoKernel_le r x t)

/-- The Peano reproducing kernel element `k_x ∈ TaylorSobolevSpace r a b` representing point
evaluation at `x ∈ [a, b]`. -/
def kernelElem (r : ℕ) (a b : ℝ) (x : Icc a b) : TaylorSobolevSpace r a b :=
  mkPair
    (WithLp.toLp 2 fun i : Fin r ↦ ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ))
    ((memLp_peanoKernel r a b x).toLp _)

/-- Definitional equation for `kernelElem`. -/
theorem kernelElem_def (r : ℕ) (a b : ℝ) (x : Icc a b) :
    kernelElem r a b x =
      mkPair
        (WithLp.toLp 2 fun i : Fin r ↦ ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ))
        ((memLp_peanoKernel r a b x).toLp _) := by rfl

@[simp, grind =]
theorem initJet_kernelElem (r : ℕ) (a b : ℝ) (x : Icc a b) (i : Fin r) :
    (kernelElem r a b x).initJet i = ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ) := by rfl

/-- Almost-everywhere representation of `(kernelElem r a b x).topDeriv` on `(a, b)`. -/
theorem topDeriv_kernelElem_ae (r : ℕ) (a b : ℝ) (x : Icc a b) :
    (kernelElem r a b x).topDeriv =ᵐ[volume.restrict (Ioo a b)]
      (Ioo a (x : ℝ)).indicator (fun t ↦ ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) :=
  (memLp_peanoKernel r a b x).coeFn_toLp

/-- Continuous linear point evaluation functional `u ↦ ⟪kernelElem r a b x, u⟫_ℝ`. -/
def evalCLM (r : ℕ) (a b : ℝ) (x : Icc a b) : TaylorSobolevSpace r a b →L[ℝ] ℝ :=
  innerSL ℝ (kernelElem r a b x)

/-- Definitional equation for `evalCLM`. -/
theorem evalCLM_def (r : ℕ) (a b : ℝ) (x : Icc a b) :
    evalCLM r a b x = innerSL ℝ (kernelElem r a b x) := by rfl

/-- Explicit Taylor–Peano integral formula for point evaluation `evalCLM r a b x u`. -/
theorem evalCLM_apply (r : ℕ) (a b : ℝ) (x : Icc a b)
    (u : TaylorSobolevSpace r a b) :
    evalCLM r a b x u =
      (∑ i : Fin r, ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ) * u.initJet i) +
        ∫ t in Ioo a (x : ℝ), ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) * u.topDeriv t := by
  change ⟪kernelElem r a b x, u⟫_ℝ = _
  rw [inner_eq]
  simp_rw [initJet_kernelElem]
  congr 1
  rw [L2.inner_def]
  have hcongr :
      (fun t ↦ ⟪(kernelElem r a b x).topDeriv t, u.topDeriv t⟫_ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (Ioo a (x : ℝ)).indicator
          (fun t ↦ ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) * u.topDeriv t) := by
    filter_upwards [topDeriv_kernelElem_ae r a b x] with t ht
    rw [RCLike.inner_apply, conj_trivial, mul_comm, ht, Set.indicator_mul_left]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (Ioo_subset_Ioo_right x.property.2)]

/-- Point evaluation of a polynomial element `(c, 0)` with zero top derivative. -/
theorem evalCLM_mkPair_zero (r : ℕ) (a b : ℝ) (x : Icc a b)
    (c : EuclideanSpace ℝ (Fin r)) :
    evalCLM r a b x (mkPair c 0) =
      ∑ i : Fin r, ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ) * c i := by
  let u : TaylorSobolevSpace r a b := mkPair c 0
  change evalCLM r a b x u = _
  rw [evalCLM_apply]
  have h0 : (fun t ↦ ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) * u.topDeriv t)
      =ᵐ[volume.restrict (Ioo a (x : ℝ))] fun _ ↦ (0 : ℝ) := by
    have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.property.2)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b)))
    filter_upwards [hae] with t ht
    change ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) * (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) t = 0
    rw [ht]
    simp
  rw [integral_congr_ae h0, integral_zero, add_zero]
  simp [u]

/-! #### Injectivity of point evaluation via Taylor–Peano differentiation -/

private def peanoIntegral (m : ℕ) (a : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in a..x, ((x - t) ^ m / (m ! : ℝ)) * g t

private lemma intervalIntegrable_neg_pow_mul {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (k : ℕ) :
    IntervalIntegrable (fun t ↦ (-t) ^ k * g t) volume a b :=
  hg.continuousOn_mul (by fun_prop)

private lemma peanoIntegral_eq_sum {m : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) {x : ℝ} (hx : x ∈ Icc a b) :
    peanoIntegral m a g x =
      (m ! : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * x ^ j * ∫ t in a..x, (-t) ^ (m - j) * g t := by
  have hg_sub : IntervalIntegrable g volume a x :=
    hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le (hx.1.trans hx.2)]))
  have hterm : ∀ j ∈ Finset.range (m + 1),
      IntervalIntegrable (fun t ↦ (m.choose j : ℝ) * x ^ j * ((-t) ^ (m - j) * g t))
        volume a x :=
    fun j _ ↦ (intervalIntegrable_neg_pow_mul hg_sub (m - j)).const_mul _
  simp only [peanoIntegral, div_eq_inv_mul, mul_assoc, intervalIntegral.integral_const_mul]
  congr 1
  have hfun : ∀ t : ℝ, (x - t) ^ m * g t =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * x ^ j * ((-t) ^ (m - j) * g t) := fun t ↦ by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum hterm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

private lemma continuousOn_peanoIntegral {m : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) : ContinuousOn (peanoIntegral m a g) (Icc a b) := by
  have hcont : ContinuousOn (fun x ↦ (m ! : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * x ^ j * ∫ t in a..x, (-t) ^ (m - j) * g t) (Icc a b) := by
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun j _ ↦ ?_)
    refine ContinuousOn.mul (by fun_prop) ?_
    exact (intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_neg_pow_mul hg (m - j)) left_mem_uIcc).mono Icc_subset_uIcc
  exact hcont.congr fun x hx ↦ peanoIntegral_eq_sum hg hx

private lemma ae_hasDerivAt_peanoIntegral_succ {m : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    ∀ᵐ x, x ∈ Ioo a b →
      HasDerivAt (peanoIntegral (m + 1) a g) (peanoIntegral m a g x) x := by
  have hae : ∀ j : Fin (m + 2),
      ∀ᵐ x, x ∈ uIcc a b →
        HasDerivAt (fun x ↦ ∫ t in a..x, (-t) ^ (m + 1 - j.val) * g t)
          ((-x) ^ (m + 1 - j.val) * g x) x := fun j ↦ by
    filter_upwards [(intervalIntegrable_neg_pow_mul hg (m + 1 - j.val)).ae_hasDerivAt_integral]
      with x hx hxmem
    exact hx hxmem a left_mem_uIcc
  rw [← ae_all_iff] at hae
  filter_upwards [hae] with x hx hxoo
  have hxu : x ∈ uIcc a b := Icc_subset_uIcc (Ioo_subset_Icc_self hxoo)
  let S : ℝ → ℝ := fun y ↦ ((m + 1)! : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 2),
    ((m + 1).choose j : ℝ) * y ^ j * ∫ t in a..y, (-t) ^ (m + 1 - j) * g t
  have hEq : peanoIntegral (m + 1) a g =ᶠ[𝓝 x] S := by
    filter_upwards [Ioo_mem_nhds hxoo.1 hxoo.2] with y hy
    exact peanoIntegral_eq_sum hg (Ioo_subset_Icc_self hy)
  have hS : HasDerivAt S
      (((m + 1)! : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 2),
        ((((m + 1).choose j : ℝ) * ((j : ℝ) * x ^ (j - 1))) *
            (∫ t in a..x, (-t) ^ (m + 1 - j) * g t) +
          (((m + 1).choose j : ℝ) * x ^ j) * ((-x) ^ (m + 1 - j) * g x))) x :=
    HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j hj ↦
      ((hasDerivAt_pow j x).const_mul _).mul (hx ⟨j, Finset.mem_range.mp hj⟩ hxu))
  have hsum_eq :
      ((m + 1)! : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 2),
        ((((m + 1).choose j : ℝ) * ((j : ℝ) * x ^ (j - 1))) *
            (∫ t in a..x, (-t) ^ (m + 1 - j) * g t) +
          (((m + 1).choose j : ℝ) * x ^ j) * ((-x) ^ (m + 1 - j) * g x)) =
        peanoIntegral m a g x := by
    rw [Finset.sum_add_distrib]
    have hvanish : ∑ j ∈ Finset.range (m + 2),
        (((m + 1).choose j : ℝ) * x ^ j) * ((-x) ^ (m + 1 - j) * g x) = 0 := by
      have hf : ∑ j ∈ Finset.range (m + 2),
          (((m + 1).choose j : ℝ) * x ^ j) * ((-x) ^ (m + 1 - j) * g x) =
            (∑ j ∈ Finset.range (m + 2),
              x ^ j * (-x) ^ (m + 1 - j) * ((m + 1).choose j : ℝ)) * g x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hf, ← add_pow x (-x) (m + 1), add_neg_cancel, zero_pow (Nat.succ_ne_zero m), zero_mul]
    rw [hvanish, add_zero, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
      Nat.add_sub_add_right]
    rw [peanoIntegral_eq_sum hg (Ioo_subset_Icc_self hxoo), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch : (((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    calc
      ((m + 1 : ℕ) : ℝ)⁻¹ * (m ! : ℝ)⁻¹ *
          (((m + 1).choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * x ^ j) *
            ∫ t in a..x, (-t) ^ (m - j) * g t)
        = ((m + 1 : ℕ) : ℝ)⁻¹ * (m ! : ℝ)⁻¹ *
            ((((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * x ^ j *
              ∫ t in a..x, (-t) ^ (m - j) * g t) := by ring
      _ = ((m + 1 : ℕ) : ℝ)⁻¹ * (m ! : ℝ)⁻¹ *
            ((((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ)) * x ^ j *
              ∫ t in a..x, (-t) ^ (m - j) * g t) := by rw [hch]
      _ = (m ! : ℝ)⁻¹ * ((m.choose j : ℝ) * x ^ j * ∫ t in a..x, (-t) ^ (m - j) * g t) := by
            field_simp [hm1]
  rw [hsum_eq] at hS
  exact hS.congr_of_eventuallyEq hEq

private lemma eq_zero_on_Icc_of_ae_eq_zero_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra hfx
  obtain ⟨U, hUopen, hxU, hUsub⟩ :=
    mem_nhdsWithin.mp ((hf x hx).tendsto (isOpen_ne.mem_nhds hfx))
  have hne : (U ∩ Ioo a b).Nonempty := by
    have hmem : x ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
    exact (mem_closure_iff.mp hmem U hUopen hxU).imp fun y hy ↦ hy
  have hpos : 0 < volume (U ∩ Ioo a b) := (hUopen.inter isOpen_Ioo).measure_pos volume hne
  have hzero : volume (U ∩ Ioo a b) = 0 := by
    have hsub : U ∩ Ioo a b ⊆ {y : ℝ | ¬ f y = 0} ∩ Ioo a b := fun y ⟨hyU, hyoo⟩ ↦
      ⟨hUsub ⟨hyU, Ioo_subset_Icc_self hyoo⟩, hyoo⟩
    have hae' : volume ({y : ℝ | ¬ f y = 0} ∩ Ioo a b) = 0 := by
      have h0 := ae_iff.mp hae
      rwa [Measure.restrict_apply' measurableSet_Ioo] at h0
    exact measure_mono_null hsub hae'
  exact hpos.ne' hzero

/-- Point evaluation on `[a, b]` is injective on `TaylorSobolevSpace r a b` whenever `r > 0`
and `a < b`. -/
theorem coeCLM_injective (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)] :
    Function.Injective (ContinuousLinearMap.pi (evalCLM r a b)) := by
  have hab : a < b := Fact.out
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  have heval : ∀ x : Icc a b, evalCLM r a b x u = 0 := fun x ↦ by simpa using congr_fun hu x
  let g : ℝ → ℝ := u.topDeriv
  let c : ℕ → ℝ := fun k ↦ if h : k < r then u.initJet ⟨k, h⟩ else 0
  have hg : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      ((Lp.memLp u.topDeriv).integrable one_le_two)
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (∑ j ∈ Finset.range (r - k), ((x - a) ^ j / (j ! : ℝ)) * c (k + j)) +
      peanoIntegral (r - 1 - k) a g x
  have hF_cont : ∀ k < r, ContinuousOn (F k) (Icc a b) := fun k _ ↦
    (continuousOn_finsetSum _ fun j _ ↦ by fun_prop).add (continuousOn_peanoIntegral hg)
  have hF_zero : ∀ k < r, ∀ x ∈ Icc a b, F k x = 0 := by
    intro k hk
    induction k with
    | zero =>
      intro x hx
      have h0 := heval ⟨x, hx⟩
      rw [evalCLM_apply] at h0
      have hInt : peanoIntegral (r - 1) a g x =
          ∫ t in Ioo a x, ((x - t) ^ (r - 1) / ((r - 1)! : ℝ)) * u.topDeriv t := by
        rw [peanoIntegral, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
      have hSum : ∑ j ∈ Finset.range r, ((x - a) ^ j / (j ! : ℝ)) * c j =
          ∑ i : Fin r, ((x - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) * u.initJet i := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [c, i.isLt]
      simp only [F, Nat.sub_zero, zero_add]
      rw [hSum, hInt]
      exact h0
    | succ k ih =>
      have hFk := ih (Nat.lt_of_succ_lt hk)
      have hstep : r - 1 - k = (r - 1 - (k + 1)) + 1 := by omega
      have hlen : r - k = (r - (k + 1)) + 1 := by omega
      have hderiv_poly : ∀ x : ℝ,
          HasDerivAt
            (fun y ↦ ∑ j ∈ Finset.range (r - k), ((y - a) ^ j / (j ! : ℝ)) * c (k + j))
            (∑ j ∈ Finset.range (r - (k + 1)), ((x - a) ^ j / (j ! : ℝ)) * c (k + 1 + j)) x := by
        intro x
        have hsplit : (fun y ↦ ∑ j ∈ Finset.range (r - k),
            ((y - a) ^ j / (j ! : ℝ)) * c (k + j)) =
            (fun y ↦ (∑ j ∈ Finset.range (r - (k + 1)),
              ((y - a) ^ (j + 1) / ((j + 1)! : ℝ)) * c (k + 1 + j)) + c k) := by
          ext y
          rw [hlen, Finset.sum_range_succ']
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, add_zero]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [show k + (j + 1) = k + 1 + j by omega]
        rw [hsplit]
        have hsumd : HasDerivAt
            (fun y ↦ ∑ j ∈ Finset.range (r - (k + 1)),
              ((y - a) ^ (j + 1) / ((j + 1)! : ℝ)) * c (k + 1 + j))
            (∑ j ∈ Finset.range (r - (k + 1)), ((x - a) ^ j / (j ! : ℝ)) * c (k + 1 + j)) x := by
          refine HasDerivAt.fun_sum fun j _ ↦ (?_ : HasDerivAt _ _ x).mul_const _
          have hd : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (j + 1) / ((j + 1)! : ℝ))
              (((j + 1 : ℕ) : ℝ) * (x - a) ^ j * 1 / ((j + 1)! : ℝ)) x := by
            simpa using (((hasDerivAt_id x).sub_const a).pow (j + 1)).div_const (((j + 1)! : ℝ))
          have hval : ((j + 1 : ℕ) : ℝ) * (x - a) ^ j * 1 / ((j + 1)! : ℝ) =
              (x - a) ^ j / (j ! : ℝ) := by
            have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            rw [Nat.factorial_succ, Nat.cast_mul]
            field_simp [hj1]
          rwa [hval] at hd
        simpa using hsumd.add_const (c k)
      have hae_zero : ∀ᵐ x ∂(volume.restrict (Ioo a b)), F (k + 1) x = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [ae_hasDerivAt_peanoIntegral_succ hg (m := r - 1 - (k + 1))]
          with x hx hxoo
        have hFderiv : HasDerivAt (F k) (F (k + 1) x) x :=
          (hderiv_poly x).add (hstep ▸ hx hxoo)
        have hFconst : HasDerivAt (F k) 0 x :=
          (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
            filter_upwards [Ioo_mem_nhds hxoo.1 hxoo.2] with y hy
            exact hFk y (Ioo_subset_Icc_self hy)
        exact hFderiv.unique hFconst
      exact eq_zero_on_Icc_of_ae_eq_zero_Ioo hab (hF_cont (k + 1) hk) hae_zero
  have hinit : u.initJet = 0 := by
    ext ⟨k, hk⟩
    have hFa := hF_zero k hk a (left_mem_Icc.mpr hab.le)
    have hlen : r - k = (r - (k + 1)) + 1 := by omega
    simp only [F, peanoIntegral, intervalIntegral.integral_same, add_zero, sub_self, hlen,
      Finset.sum_range_succ'] at hFa
    have htail : ∑ j ∈ Finset.range (r - (k + 1)),
        ((0 : ℝ) ^ (j + 1) / ((j + 1)! : ℝ)) * c (k + (j + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    simp only [htail, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      zero_add] at hFa
    simpa [c, hk] using hFa
  have htop : u.topDeriv = 0 := by
    have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    have hlast := hF_zero (r - 1) (Nat.sub_lt hr Nat.one_pos)
    have hInt_zero : ∀ x ∈ Icc a b, ∫ t in a..x, g t = 0 := fun x hx ↦ by
      have h := hlast x hx
      have hsum0 : ∑ j ∈ Finset.range (r - (r - 1)),
          ((x - a) ^ j / (j ! : ℝ)) * c (r - 1 + j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [c, hinit]
      simp only [F, hsum0, zero_add, Nat.sub_self, peanoIntegral, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_mul] at h
      exact h
    have hae_g : ∀ᵐ x ∂(volume.restrict (Ioo a b)), g x = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg.ae_hasDerivAt_integral] with x hx hxoo
      have h1 : HasDerivAt (fun y ↦ ∫ t in a..y, g t) (g x) x :=
        hx (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hxoo) a left_mem_uIcc
      have h2 : HasDerivAt (fun y ↦ ∫ t in a..y, g t) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
          filter_upwards [Ioo_mem_nhds hxoo.1 hxoo.2] with y hy
          exact hInt_zero y (Ioo_subset_Icc_self hy)
      exact h1.unique h2
    apply Lp.ext
    filter_upwards [hae_g, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with t ht1 ht2
    rw [ht2]
    exact ht1
  exact ext_components hinit htop

/-- Canonical `RKHS` instance on `TaylorSobolevSpace r a b` over `Set.Icc a b` for `r > 0`
and `a < b`. -/
instance instRKHS (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)] :
    RKHS ℝ (TaylorSobolevSpace r a b) (Icc a b) ℝ where
  coeCLM := ContinuousLinearMap.pi (evalCLM r a b)
  coeCLM_injective := coeCLM_injective r a b

/-- Point evaluation in the `RKHS` instance agrees with `evalCLM`. -/
theorem coe_eq_evalCLM (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)]
    (u : TaylorSobolevSpace r a b) (x : Icc a b) : u x = evalCLM r a b x u := by rfl

/-- The scalar reproducing kernel vector `RKHS.scalarKer (TaylorSobolevSpace r a b) x` equals
the Peano kernel element `kernelElem r a b x`. -/
@[simp, grind =]
theorem scalarKer_eq (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)] (x : Icc a b) :
    RKHS.scalarKer (TaylorSobolevSpace r a b) x = kernelElem r a b x := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [RKHS.inner_scalarKer_left, coe_eq_evalCLM, evalCLM_def, innerSL_apply_apply]

/-- Continuity of the Peano kernel map `x ↦ kernelElem r a b x` on `[a, b]`. -/
theorem continuous_kernelElem (r : ℕ) (a b : ℝ) : Continuous (kernelElem r a b) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  suffices hsq : Tendsto (fun y : Icc a b ↦ ‖kernelElem r a b y - kernelElem r a b x‖ ^ 2)
      (𝓝 x) (𝓝 0) by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    exact hsqrt.congr fun y ↦ Real.sqrt_sq (norm_nonneg _)
  let K : Icc a b → ℝ → ℝ := fun z t ↦
    (Ioo a (z : ℝ)).indicator (fun s ↦ ((z : ℝ) - s) ^ (r - 1) / ((r - 1)! : ℝ)) t
  have hnorm_eq : ∀ y : Icc a b,
      ‖kernelElem r a b y - kernelElem r a b x‖ ^ 2 =
        (∑ i : Fin r,
          (((y : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ) -
            ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) ^ 2) +
          ∫ t in Ioo a b, (K y t - K x t) ^ 2 := fun y ↦ by
    rw [norm_sq_eq]
    simp_rw [initJet_sub, PiLp.sub_apply, initJet_kernelElem]
    congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (kernelElem r a b y).topDeriv (kernelElem r a b x).topDeriv,
      topDeriv_kernelElem_ae r a b y, topDeriv_kernelElem_ae r a b x] with t hsub hy hx
    rw [RCLike.inner_apply, conj_trivial, topDeriv_sub, hsub, Pi.sub_apply, hy, hx, sq]
  simp_rw [hnorm_eq]
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add ?_ ?_
  · have hcont : Continuous (fun y : Icc a b ↦ ∑ i : Fin r,
        (((y : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ) -
          ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) ^ 2) := by fun_prop
    simpa using hcont.tendsto x
  · have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let M : ℝ := (b - a) ^ (r - 1) / ((r - 1)! : ℝ)
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo a b))
      (F := fun (y : Icc a b) (t : ℝ) ↦ (K y t - K x t) ^ 2)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (bound := fun _ : ℝ ↦ (2 * M) ^ 2) (l := 𝓝 x)
      (Eventually.of_forall fun y ↦ ((aestronglyMeasurable_peanoKernel r a b y).sub
        (aestronglyMeasurable_peanoKernel r a b x)).pow 2)
      (Eventually.of_forall fun y ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle : |K y t - K x t| ≤ 2 * M := calc
          |K y t - K x t| ≤ ‖K y t‖ + ‖K x t‖ := by
            simpa [Real.norm_eq_abs] using norm_sub_le (K y t) (K x t)
          _ ≤ M + M := add_le_add (norm_peanoKernel_le r y t) (norm_peanoKernel_le r x t)
          _ = 2 * M := by ring
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2)
      (integrable_const _) ?_
    · simpa using hdom
    · have hne : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ≠ (x : ℝ) := by
        rw [ae_iff]
        have h0 : volume.restrict (Ioo a b) {(x : ℝ)} = 0 :=
          le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton (x : ℝ))) bot_le
        exact measure_mono_null (fun t ht ↦ by simpa using ht) h0
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with t ht htoo
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hev : ∀ᶠ y : Icc a b in 𝓝 x, (K y t - K x t) ^ 2 =
            (((y : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) -
              ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) ^ 2 := by
          filter_upwards [(isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds hlt] with y hy
          simp [K, show t ∈ Ioo a (y : ℝ) from ⟨htoo.1, hy⟩,
            show t ∈ Ioo a (x : ℝ) from ⟨htoo.1, hlt⟩]
        have hcont : Continuous (fun y : Icc a b ↦
            (((y : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) -
              ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) ^ 2) := by fun_prop
        have htend : Tendsto (fun y : Icc a b ↦
            (((y : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) -
              ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) ^ 2) (𝓝 x) (𝓝 0) := by
          simpa using hcont.tendsto x
        exact htend.congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ y : Icc a b in 𝓝 x, (K y t - K x t) ^ 2 = 0 := by
          filter_upwards [(isOpen_Iio.preimage continuous_subtypeVal).mem_nhds hgt] with y hy
          simp [K, show t ∉ Ioo a (y : ℝ) from fun h ↦ hy.not_ge h.2.le,
            show t ∉ Ioo a (x : ℝ) from fun h ↦ hgt.not_ge h.2.le]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Continuity of the `RKHS` kernel function map `RKHS.kerFun (TaylorSobolevSpace r a b)`. -/
theorem continuous_kerFun (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)] :
    Continuous (RKHS.kerFun (TaylorSobolevSpace r a b)) := by
  have heq : RKHS.kerFun (TaylorSobolevSpace r a b) =
      fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (kernelElem r a b x) := by
    funext x
    apply ContinuousLinearMap.ext_ring
    change RKHS.kerFun (TaylorSobolevSpace r a b) x 1 = (1 : ℝ) • kernelElem r a b x
    rw [one_smul, ← RKHS.scalarKer_def, scalarKer_eq]
  rw [heq]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (TaylorSobolevSpace r a b)
    (ContinuousLinearMap.id ℝ ℝ)).continuous.comp (continuous_kernelElem r a b)

/-- Every element of `TaylorSobolevSpace r a b` defines a continuous function on `[a, b]`. -/
theorem continuous_coe (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)]
    (u : TaylorSobolevSpace r a b) : Continuous (u : Icc a b → ℝ) :=
  RKHS.continuous_of_continuous_kernel
    ((RKHS.continuous_kernel_iff_continuous_kerFun (TaylorSobolevSpace r a b)).mpr
      (continuous_kerFun r a b)) u

/-- Norm convergence in `TaylorSobolevSpace r a b` implies uniform convergence of the
associated continuous functions on `[a, b]`. -/
theorem tendstoUniformly_of_tendsto (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)]
    {ι : Type*} {l : Filter ι} {F : ι → TaylorSobolevSpace r a b}
    {f : TaylorSobolevSpace r a b} (h : Tendsto F l (𝓝 f)) :
    TendstoUniformly (fun n ↦ ⇑(F n)) (⇑f) l := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kerFun r a b).continuousOn
  exact RKHS.tendstoUniformly_of_norm_kerFun_le (fun x ↦ hC x (mem_univ x)) h

end PeanoRKHS

/-! ### Smooth embedding via Taylor's integral remainder formula -/

section SmoothEmbedding

/-- Every `r`-times continuously differentiable function on `[a, b]` has `L²((a, b))`-integrable
`r`-th derivative within `[a, b]`. -/
theorem memLp_iteratedDerivWithin_of_contDiffOn (r : ℕ) (a b : ℝ) [Fact (a < b)]
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ r f (Icc a b)) :
    MemLp (iteratedDerivWithin r f (Icc a b)) 2 (volume.restrict (Ioo a b)) := by
  have hcont : ContinuousOn (iteratedDerivWithin r f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc Fact.out)
  have hmeas : AEStronglyMeasurable (iteratedDerivWithin r f (Icc a b))
      (volume.restrict (Ioo a b)) :=
    (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine MemLp.of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- Embed a `C^r` function `f` on `[a, b]` into `TaylorSobolevSpace r a b`. -/
def ofContDiffOn (r : ℕ) (a b : ℝ) [Fact (a < b)]
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ r f (Icc a b)) : TaylorSobolevSpace r a b :=
  mkPair
    (WithLp.toLp 2 fun i : Fin r ↦ iteratedDerivWithin (i : ℕ) f (Icc a b) a)
    ((memLp_iteratedDerivWithin_of_contDiffOn r a b f hf).toLp _)

/-- Definitional equation for `ofContDiffOn`. -/
theorem ofContDiffOn_def (r : ℕ) (a b : ℝ) [Fact (a < b)]
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ r f (Icc a b)) :
    ofContDiffOn r a b f hf =
      mkPair
        (WithLp.toLp 2 fun i : Fin r ↦ iteratedDerivWithin (i : ℕ) f (Icc a b) a)
        ((memLp_iteratedDerivWithin_of_contDiffOn r a b f hf).toLp _) := by rfl

@[simp, grind =]
theorem initJet_ofContDiffOn (r : ℕ) (a b : ℝ) [Fact (a < b)]
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ r f (Icc a b)) (i : Fin r) :
    (ofContDiffOn r a b f hf).initJet i = iteratedDerivWithin (i : ℕ) f (Icc a b) a := by rfl

/-- Almost-everywhere representation of `(ofContDiffOn r a b f hf).topDeriv` on `(a, b)`. -/
theorem topDeriv_ofContDiffOn_ae (r : ℕ) (a b : ℝ) [Fact (a < b)]
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ r f (Icc a b)) :
    (ofContDiffOn r a b f hf).topDeriv =ᵐ[volume.restrict (Ioo a b)]
      iteratedDerivWithin r f (Icc a b) :=
  (memLp_iteratedDerivWithin_of_contDiffOn r a b f hf).coeFn_toLp

/-- Evaluation of `ofContDiffOn r a b f hf` at any `x ∈ [a, b]` recovers `f x`. -/
@[simp, grind =]
theorem ofContDiffOn_apply (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)]
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ r f (Icc a b)) (x : Icc a b) :
    (ofContDiffOn r a b f hf) x = f x := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrm : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  rw [coe_eq_evalCLM, evalCLM_apply]
  rcases eq_or_lt_of_le x.property.1 with hax | hax
  · have hsum : (∑ i : Fin r,
        ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ) *
          (ofContDiffOn r a b f hf).initJet i) = f a := by
      simp_rw [← hax, sub_self, initJet_ofContDiffOn]
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ (0 : ℝ) ^ j / (j ! : ℝ) * iteratedDerivWithin j f (Icc a b) a)]
      rw [← hrm, Finset.sum_range_succ']
      simp [iteratedDerivWithin_zero]
    rw [hsum, ← hax, Ioo_self, Measure.restrict_empty, integral_zero_measure, add_zero]
  · have hsub : Icc a (x : ℝ) ⊆ Icc a b := Icc_subset_Icc_right x.property.2
    have hu : uIcc a (x : ℝ) = Icc a (x : ℝ) := uIcc_of_le hax.le
    have hcd : ContDiffOn ℝ (((r - 1) + 1 : ℕ)) f (uIcc a (x : ℝ)) := by
      rw [hu, hrm]; exact hf.mono hsub
    have htay := taylor_integral_remainder hcd
    rw [hu, hrm] at htay
    have hiter_eq : ∀ k ≤ r, ∀ t ∈ Icc a (x : ℝ),
        iteratedDerivWithin k f (Icc a (x : ℝ)) t = iteratedDerivWithin k f (Icc a b) t := by
      intro k hk t ht
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hax) (uniqueDiffOn_Icc Fact.out)
        (hf.of_le (by exact_mod_cast hk)) ht]
    have hpoly : taylorWithinEval f (r - 1) (Icc a (x : ℝ)) a x =
        ∑ i : Fin r, ((x : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ) *
          (ofContDiffOn r a b f hf).initJet i := by
      rw [taylor_within_apply, hrm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [initJet_ofContDiffOn, hiter_eq i i.isLt.le a (left_mem_Icc.mpr hax.le), smul_eq_mul]
      ring
    have hint : ∫ t in Ioo a (x : ℝ),
        ((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ) * (ofContDiffOn r a b f hf).topDeriv t =
        ∫ t in a..(x : ℝ),
          (((x : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) •
            iteratedDerivWithin r f (Icc a (x : ℝ)) t := by
      rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hae_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.property.2)
        (topDeriv_ofContDiffOn_ae r a b f hf)
      filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioo] with t ht htoo
      rw [ht, smul_eq_mul, hiter_eq r le_rfl t (Ioo_subset_Icc_self htoo)]
    rw [hint, ← hpoly]
    linarith [htay]

end SmoothEmbedding

/-! ### Unit-interval closed-form spline kernels and boundary subspaces -/

section UnitIntervalKernels

private lemma integral_poly4 (c0 c1 c2 c3 c4 d : ℝ) :
    ∫ t in (0 : ℝ)..d, (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) =
      c0 * d + c1 * d ^ 2 / 2 + c2 * d ^ 3 / 3 + c3 * d ^ 4 / 4 + c4 * d ^ 5 / 5 := by
  have hint : ∀ k : ℕ, ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ c * t ^ k) volume 0 d :=
    fun k c ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 d
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume 0 d :=
    continuous_const.intervalIntegrable 0 d
  have h1 : IntervalIntegrable (fun t : ℝ ↦ c1 * t) volume 0 d :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 d
  rw [intervalIntegral.integral_add (((h0.add h1).add (hint 2 c2)).add (hint 3 c3)) (hint 4 c4),
    intervalIntegral.integral_add ((h0.add h1).add (hint 2 c2)) (hint 3 c3),
    intervalIntegral.integral_add (h0.add h1) (hint 2 c2),
    intervalIntegral.integral_add h0 h1]
  have hlin : ∫ t in (0 : ℝ)..d, c1 * t = c1 * d ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hlin]
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_pow, sub_zero, Nat.reduceAdd, Nat.cast_ofNat]
  ring

private lemma inner_kernelElem_eq (r : ℕ) (a b : ℝ) (y s : Icc a b) :
    ⟪kernelElem r a b y, kernelElem r a b s⟫_ℝ =
      (∑ i : Fin r,
        (((y : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) *
          (((s : ℝ) - a) ^ (i : ℕ) / ((i : ℕ)! : ℝ))) +
        ∫ t in a..min (y : ℝ) (s : ℝ),
          (((y : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) *
            (((s : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) := by
  rw [inner_eq]
  simp_rw [initJet_kernelElem]
  congr 1
  rw [L2.inner_def]
  have hcongr :
      (fun t ↦ ⟪(kernelElem r a b y).topDeriv t, (kernelElem r a b s).topDeriv t⟫_ℝ)
        =ᵐ[volume.restrict (Ioo a b)]
      (Ioo a (min (y : ℝ) (s : ℝ))).indicator
        (fun t ↦ (((y : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ)) *
          (((s : ℝ) - t) ^ (r - 1) / ((r - 1)! : ℝ))) := by
    filter_upwards [topDeriv_kernelElem_ae r a b y, topDeriv_kernelElem_ae r a b s] with t hy hs
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hy, hs]
    have hiff : t ∈ Ioo a (min (y : ℝ) (s : ℝ)) ↔ t ∈ Ioo a (y : ℝ) ∧ t ∈ Ioo a (s : ℝ) := by
      simp only [mem_Ioo, lt_min_iff]; tauto
    by_cases h1 : t ∈ Ioo a (y : ℝ) <;> by_cases h2 : t ∈ Ioo a (s : ℝ) <;>
      simp [Set.indicator, hiff, h1, h2]
  have hsub : Ioo a (min (y : ℝ) (s : ℝ)) ⊆ Ioo a b :=
    Ioo_subset_Ioo_right (min_le_of_left_le y.property.2)
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        (le_min y.property.1 s.property.1)]

private lemma continuous_kerFun_submodule {X : Type*} [TopologicalSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (hcont : Continuous (RKHS.kerFun H))
    (H₀ : Submodule ℝ H) [CompleteSpace H₀] :
    Continuous (RKHS.kerFun H₀) := by
  have heq : RKHS.kerFun H₀ = fun x ↦ H₀.orthogonalProjectionOnto.comp (RKHS.kerFun H x) := by
    ext x
    rw [RKHS.kerFun_submodule]
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ ℝ H H₀) H₀.orthogonalProjectionOnto).continuous.comp hcont

/-- Constant-one element of `TaylorSobolevSpace r a b` (`initJet 0 = 1`, higher derivatives `0`). -/
def constOne (r : ℕ) (a b : ℝ) : TaylorSobolevSpace r a b :=
  mkPair (WithLp.toLp 2 fun i : Fin r ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0) 0

/-- Definitional equation for `constOne`. -/
theorem constOne_def (r : ℕ) (a b : ℝ) :
    constOne r a b =
      mkPair (WithLp.toLp 2 fun i : Fin r ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0) 0 := by rfl

@[simp, grind =]
theorem initJet_constOne (r : ℕ) (a b : ℝ) (i : Fin r) :
    (constOne r a b).initJet i = if (i : ℕ) = 0 then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem topDeriv_constOne (r : ℕ) (a b : ℝ) : (constOne r a b).topDeriv = 0 := by rfl

/-- `constOne r a b` coincides with the left-endpoint Peano kernel `kernelElem r a b a`. -/
theorem constOne_eq_kernelElem_left (r : ℕ) (a b : ℝ) [Fact (a < b)] :
    constOne r a b = kernelElem r a b ⟨a, left_mem_Icc.mpr (Fact.out : a < b).le⟩ := by
  apply ext_components
  · ext i
    by_cases hi : (i : ℕ) = 0
    · simp [initJet_constOne, hi]
    · simp [initJet_constOne, hi, zero_pow hi]
  · apply Lp.ext
    filter_upwards [topDeriv_kernelElem_ae r a b ⟨a, left_mem_Icc.mpr (Fact.out : a < b).le⟩,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with t ht h0t
    rw [topDeriv_constOne, h0t, ht]
    simp

@[simp, grind =]
theorem constOne_apply (r : ℕ) [NeZero r] (a b : ℝ) [Fact (a < b)] (x : Icc a b) :
    (constOne r a b) x = 1 := by
  rw [coe_eq_evalCLM, constOne_def, evalCLM_mkPair_zero]
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp
  · intro i _ hi
    simp [show (i : ℕ) ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `TaylorSobolevSpace r a b` is nontrivial whenever `r > 0`. -/
instance instNontrivial (r : ℕ) [NeZero r] (a b : ℝ) : Nontrivial (TaylorSobolevSpace r a b) := by
  refine ⟨⟨constOne r a b, 0, fun h ↦ ?_⟩⟩
  have h0 := congr_arg (fun u : TaylorSobolevSpace r a b ↦
    u.initJet ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) h
  simp at h0

/-! #### Order `r = 1` on `[0, 1]` -/

/-- Closed-form reproducing kernel of `TaylorSobolevSpace 1 0 1`:
`R_y^1(s) = 1 + min(y, s)`. -/
def unitKernel1 (y s : ℝ) : ℝ :=
  if s ≤ y then 1 + s else 1 + y

/-- Definitional equation for `unitKernel1`. -/
theorem unitKernel1_def (y s : ℝ) :
    unitKernel1 y s = if s ≤ y then 1 + s else 1 + y := by rfl

/-- Equivalent `min`-form of `unitKernel1`. -/
theorem unitKernel1_eq_one_add_min (y s : ℝ) : unitKernel1 y s = 1 + min y s := by
  by_cases h : s ≤ y
  · simp [unitKernel1, h]
  · simp [unitKernel1, h, min_eq_left (le_of_not_ge h)]

/-- Closed-form evaluation of `RKHS.scalarKer (TaylorSobolevSpace 1 0 1) y s`. -/
theorem scalarKer_unit1_apply (y s : Icc (0 : ℝ) 1) :
    RKHS.scalarKer (TaylorSobolevSpace 1 0 1) y s = unitKernel1 y s := by
  rw [← RKHS.inner_scalarKer_left, scalarKer_eq, scalarKer_eq, inner_kernelElem_eq,
    Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    Nat.sub_self, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [unitKernel1_eq_one_add_min, min_comm]

/-! #### Order `r = 2` on `[0, 1]` with homogeneous left boundary `w(0) = 0` -/

/-- The homogeneous left-boundary subspace `{w ∈ W₂²[0, 1] | w(0) = 0}`. -/
def zeroLeftSubmodule2 : Submodule ℝ (TaylorSobolevSpace 2 0 1) :=
  LinearMap.ker (RKHS.eval (TaylorSobolevSpace 2 0 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩).toLinearMap

/-- Definitional equation for `zeroLeftSubmodule2`. -/
theorem zeroLeftSubmodule2_def :
    zeroLeftSubmodule2 =
      LinearMap.ker
        (RKHS.eval (TaylorSobolevSpace 2 0 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_zeroLeftSubmodule2_iff {u : TaylorSobolevSpace 2 0 1} :
    u ∈ zeroLeftSubmodule2 ↔ u ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  simp [zeroLeftSubmodule2]

/-- `zeroLeftSubmodule2` is closed in `TaylorSobolevSpace 2 0 1`. -/
theorem isClosed_zeroLeftSubmodule2 :
    IsClosed (zeroLeftSubmodule2 : Set (TaylorSobolevSpace 2 0 1)) := by
  rw [zeroLeftSubmodule2_def]
  exact (RKHS.eval (TaylorSobolevSpace 2 0 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩).isClosed_ker

/-- `zeroLeftSubmodule2` is a complete Hilbert subspace of `TaylorSobolevSpace 2 0 1`. -/
instance instCompleteSpaceZeroLeftSubmodule2 : CompleteSpace zeroLeftSubmodule2 :=
  isClosed_zeroLeftSubmodule2.completeSpace_coe

/-- Closed-form reproducing kernel of `zeroLeftSubmodule2`:
`R_v^2(ζ) = vζ + vζ²/2 - ζ³/6` for `ζ ≤ v`, and `-v³/6 + ζv²/2 + ζv` for `ζ > v`. -/
def unitKernel2 (v ζ : ℝ) : ℝ :=
  if ζ ≤ v then v * ζ + v * ζ ^ 2 / 2 - ζ ^ 3 / 6 else -v ^ 3 / 6 + ζ * v ^ 2 / 2 + ζ * v

/-- Definitional equation for `unitKernel2`. -/
theorem unitKernel2_def (v ζ : ℝ) :
    unitKernel2 v ζ =
      if ζ ≤ v then v * ζ + v * ζ ^ 2 / 2 - ζ ^ 3 / 6
      else -v ^ 3 / 6 + ζ * v ^ 2 / 2 + ζ * v := by rfl

private lemma inner_kernelElem2 (y s : Icc (0 : ℝ) 1) :
    ⟪kernelElem 2 0 1 y, kernelElem 2 0 1 s⟫_ℝ =
      1 + (y : ℝ) * s + (y : ℝ) * s * min (y : ℝ) s -
        ((y : ℝ) + s) * (min (y : ℝ) s) ^ 2 / 2 + (min (y : ℝ) s) ^ 3 / 3 := by
  rw [inner_kernelElem_eq, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, sub_zero, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, mul_one, Nat.reduceSub]
  have hfun : ∀ t : ℝ, ((y : ℝ) - t) * ((s : ℝ) - t) =
      (y : ℝ) * s + (-((y : ℝ) + s)) * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by ring
  simp_rw [hfun]
  rw [integral_poly4]
  ring

/-- Closed-form evaluation of `RKHS.scalarKer zeroLeftSubmodule2 v ζ`. -/
theorem scalarKer_zeroLeftSubmodule2_apply (v ζ : Icc (0 : ℝ) 1) :
    RKHS.scalarKer zeroLeftSubmodule2 v ζ = unitKernel2 v ζ := by
  let x0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let kv : TaylorSobolevSpace 2 0 1 := kernelElem 2 0 1 v - kernelElem 2 0 1 x0
  have hkv_mem : kv ∈ zeroLeftSubmodule2 := by
    rw [mem_zeroLeftSubmodule2_iff, ← RKHS.inner_scalarKer_left, scalarKer_eq]
    simp only [kv, inner_sub_right, inner_kernelElem2, x0, min_eq_left v.property.1, min_self]
    ring
  have hker_eq : RKHS.scalarKer zeroLeftSubmodule2 v = ⟨kv, hkv_mem⟩ := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [RKHS.inner_scalarKer_left]
    change (u : TaylorSobolevSpace 2 0 1) v = ⟪kv, (u : TaylorSobolevSpace 2 0 1)⟫_ℝ
    have hu0 : (u : TaylorSobolevSpace 2 0 1) x0 = 0 := mem_zeroLeftSubmodule2_iff.mp u.property
    simp only [kv, inner_sub_left, ← scalarKer_eq, RKHS.inner_scalarKer_left, hu0, sub_zero]
  rw [hker_eq]
  change kv ζ = unitKernel2 v ζ
  rw [← RKHS.inner_scalarKer_left, scalarKer_eq]
  simp only [kv, inner_sub_right, inner_kernelElem2, x0, min_eq_right ζ.property.1]
  by_cases h : (ζ : ℝ) ≤ (v : ℝ)
  · simp only [unitKernel2, h, ↓reduceIte, min_eq_left h]
    ring
  · simp only [unitKernel2, h, ↓reduceIte, min_eq_right (le_of_not_ge h)]
    ring

/-- Continuity of `RKHS.kerFun zeroLeftSubmodule2`. -/
theorem continuous_kerFun_zeroLeftSubmodule2 : Continuous (RKHS.kerFun zeroLeftSubmodule2) :=
  continuous_kerFun_submodule (continuous_kerFun 2 0 1) zeroLeftSubmodule2

/-- `zeroLeftSubmodule2` is nontrivial (witnessed by the linear function `x ↦ x`). -/
instance instNontrivialZeroLeftSubmodule2 : Nontrivial zeroLeftSubmodule2 := by
  let u : TaylorSobolevSpace 2 0 1 := mkPair (WithLp.toLp 2 ![0, 1]) 0
  have hu : u ∈ zeroLeftSubmodule2 := by
    rw [mem_zeroLeftSubmodule2_iff, coe_eq_evalCLM, evalCLM_mkPair_zero, Fin.sum_univ_two]
    simp
  refine ⟨⟨⟨u, hu⟩, 0, fun h ↦ ?_⟩⟩
  have h1 := congr_arg (fun w : zeroLeftSubmodule2 ↦ (w : TaylorSobolevSpace 2 0 1).initJet 1) h
  simp [u] at h1

/-! #### Order `r = 3` on `[0, 1]` with homogeneous Dirichlet boundary `v(0) = v(1) = 0` -/

/-- The homogeneous Dirichlet subspace `{v ∈ W₂³[0, 1] | v(0) = v(1) = 0}`. -/
def dirichletSubmodule3 : Submodule ℝ (TaylorSobolevSpace 3 0 1) :=
  LinearMap.ker (RKHS.eval (TaylorSobolevSpace 3 0 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩).toLinearMap
    ⊓ LinearMap.ker
      (RKHS.eval (TaylorSobolevSpace 3 0 1) ⟨1, right_mem_Icc.mpr zero_le_one⟩).toLinearMap

/-- Definitional equation for `dirichletSubmodule3`. -/
theorem dirichletSubmodule3_def :
    dirichletSubmodule3 =
      LinearMap.ker
          (RKHS.eval (TaylorSobolevSpace 3 0 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩).toLinearMap ⊓
        LinearMap.ker
          (RKHS.eval (TaylorSobolevSpace 3 0 1) ⟨1, right_mem_Icc.mpr zero_le_one⟩).toLinearMap :=
  by rfl

@[simp, grind =]
theorem mem_dirichletSubmodule3_iff {u : TaylorSobolevSpace 3 0 1} :
    u ∈ dirichletSubmodule3 ↔
      u ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧ u ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
  simp [dirichletSubmodule3]

/-- `dirichletSubmodule3` is closed in `TaylorSobolevSpace 3 0 1`. -/
theorem isClosed_dirichletSubmodule3 :
    IsClosed (dirichletSubmodule3 : Set (TaylorSobolevSpace 3 0 1)) := by
  rw [dirichletSubmodule3_def]
  exact ((RKHS.eval (TaylorSobolevSpace 3 0 1)
      ⟨0, left_mem_Icc.mpr zero_le_one⟩).isClosed_ker).inter
    ((RKHS.eval (TaylorSobolevSpace 3 0 1) ⟨1, right_mem_Icc.mpr zero_le_one⟩).isClosed_ker)

/-- `dirichletSubmodule3` is a complete Hilbert subspace of `TaylorSobolevSpace 3 0 1`. -/
instance instCompleteSpaceDirichletSubmodule3 : CompleteSpace dirichletSubmodule3 :=
  isClosed_dirichletSubmodule3.completeSpace_coe

/-- Closed-form reproducing kernel of `dirichletSubmodule3` on `[0, 1]`. -/
def unitKernel3 (y s : ℝ) : ℝ :=
  if s ≤ y then
    -((-1 + y) * s *
      (156 * s ^ 4 + 6 * y ^ 2 * (120 + 30 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) -
        4 * y ^ 3 * (120 + 30 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) +
        y ^ 4 * (120 + 30 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) +
        12 * y * (360 - 300 * s - 100 * s ^ 2 - 15 * s ^ 3 + 3 * s ^ 4))) / 18720
  else
    -((-1 + s) * y *
      (30 * y * s * (-120 + 6 * s - 4 * s ^ 2 + s ^ 3) +
        10 * y ^ 2 * s * (-120 + 6 * s - 4 * s ^ 2 + s ^ 3) +
        120 * s * (36 + 6 * s - 4 * s ^ 2 + s ^ 3) -
        5 * y ^ 3 * s * (36 + 6 * s - 4 * s ^ 2 + s ^ 3) +
        y ^ 4 * (156 + 36 * s + 6 * s ^ 2 - 4 * s ^ 3 + s ^ 4))) / 18720

/-- Definitional equation for `unitKernel3`. -/
theorem unitKernel3_def (y s : ℝ) :
    unitKernel3 y s =
      if s ≤ y then
        -((-1 + y) * s *
          (156 * s ^ 4 + 6 * y ^ 2 * (120 + 30 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) -
            4 * y ^ 3 * (120 + 30 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) +
            y ^ 4 * (120 + 30 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) +
            12 * y * (360 - 300 * s - 100 * s ^ 2 - 15 * s ^ 3 + 3 * s ^ 4))) / 18720
      else
        -((-1 + s) * y *
          (30 * y * s * (-120 + 6 * s - 4 * s ^ 2 + s ^ 3) +
            10 * y ^ 2 * s * (-120 + 6 * s - 4 * s ^ 2 + s ^ 3) +
            120 * s * (36 + 6 * s - 4 * s ^ 2 + s ^ 3) -
            5 * y ^ 3 * s * (36 + 6 * s - 4 * s ^ 2 + s ^ 3) +
            y ^ 4 * (156 + 36 * s + 6 * s ^ 2 - 4 * s ^ 3 + s ^ 4))) / 18720 := by rfl

private lemma inner_kernelElem3 (y s : Icc (0 : ℝ) 1) :
    ⟪kernelElem 3 0 1 y, kernelElem 3 0 1 s⟫_ℝ =
      1 + (y : ℝ) * s + ((y : ℝ) ^ 2 / 2) * ((s : ℝ) ^ 2 / 2) +
        ((y : ℝ) ^ 2 * s ^ 2 / 4) * min (y : ℝ) s +
        (-((y : ℝ) * s * ((y : ℝ) + s) / 2)) * (min (y : ℝ) s) ^ 2 / 2 +
        (((y : ℝ) ^ 2 + 4 * y * s + s ^ 2) / 4) * (min (y : ℝ) s) ^ 3 / 3 +
        (-(((y : ℝ) + s) / 2)) * (min (y : ℝ) s) ^ 4 / 4 +
        (1 / 4 : ℝ) * (min (y : ℝ) s) ^ 5 / 5 := by
  rw [inner_kernelElem_eq, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, sub_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one, mul_one, Nat.reduceSub]
  have hfun : ∀ t : ℝ,
      (((y : ℝ) - t) ^ 2 / 2) * (((s : ℝ) - t) ^ 2 / 2) =
        ((y : ℝ) ^ 2 * s ^ 2 / 4) + (-((y : ℝ) * s * ((y : ℝ) + s) / 2)) * t +
          (((y : ℝ) ^ 2 + 4 * y * s + s ^ 2) / 4) * t ^ 2 +
          (-(((y : ℝ) + s) / 2)) * t ^ 3 + (1 / 4 : ℝ) * t ^ 4 := fun t ↦ by ring
  simp_rw [hfun]
  rw [integral_poly4]
  ring

/-- Closed-form evaluation of `RKHS.scalarKer dirichletSubmodule3 y s`. -/
theorem scalarKer_dirichletSubmodule3_apply (y s : Icc (0 : ℝ) 1) :
    RKHS.scalarKer dirichletSubmodule3 y s = unitKernel3 y s := by
  let x0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have he0_inner : ∀ z : Icc (0 : ℝ) 1, ⟪kernelElem 3 0 1 x0, kernelElem 3 0 1 z⟫_ℝ = 1 :=
    fun z ↦ by simp only [inner_kernelElem3, x0, min_eq_left z.property.1]; ring
  have het_inner : ∀ a b : Icc (0 : ℝ) 1,
      ⟪kernelElem 3 0 1 a - kernelElem 3 0 1 x0, kernelElem 3 0 1 b - kernelElem 3 0 1 x0⟫_ℝ =
        ⟪kernelElem 3 0 1 a, kernelElem 3 0 1 b⟫_ℝ - 1 := fun a b ↦ by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, he0_inner b, he0_inner x0,
      real_inner_comm (kernelElem 3 0 1 x0) (kernelElem 3 0 1 a), he0_inner a]
    ring
  let et1 := kernelElem 3 0 1 x1 - kernelElem 3 0 1 x0
  let ety := kernelElem 3 0 1 y - kernelElem 3 0 1 x0
  let ets := kernelElem 3 0 1 s - kernelElem 3 0 1 x0
  have het1_sq : ⟪et1, et1⟫_ℝ = 13 / 10 := by
    simp only [et1, het_inner, inner_kernelElem3, x1, min_self]
    norm_num
  let ky : TaylorSobolevSpace 3 0 1 := ety - ((10 / 13 : ℝ) * ⟪et1, ety⟫_ℝ) • et1
  have he0_ky : ⟪kernelElem 3 0 1 x0, ky⟫_ℝ = 0 := by
    simp only [ky, ety, et1, inner_sub_right, inner_smul_right, he0_inner, sub_self, mul_zero]
  have hky_mem : ky ∈ dirichletSubmodule3 := by
    rw [mem_dirichletSubmodule3_iff]
    constructor
    · rw [← RKHS.inner_scalarKer_left, scalarKer_eq]; exact he0_ky
    · rw [← RKHS.inner_scalarKer_left, scalarKer_eq]
      have h1 : ⟪kernelElem 3 0 1 x1, ky⟫_ℝ = ⟪et1, ky⟫_ℝ := by
        have : kernelElem 3 0 1 x1 = et1 + kernelElem 3 0 1 x0 := by simp [et1]
        rw [this, inner_add_left, he0_ky, add_zero]
      rw [h1]
      simp only [ky, inner_sub_right, inner_smul_right, het1_sq]
      ring
  have hker_eq : RKHS.scalarKer dirichletSubmodule3 y = ⟨ky, hky_mem⟩ := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [RKHS.inner_scalarKer_left]
    change (u : TaylorSobolevSpace 3 0 1) y = ⟪ky, (u : TaylorSobolevSpace 3 0 1)⟫_ℝ
    obtain ⟨hu0, hu1⟩ := mem_dirichletSubmodule3_iff.mp u.property
    simp only [ky, ety, et1, inner_sub_left, inner_smul_left, ← scalarKer_eq,
      RKHS.inner_scalarKer_left, x0, x1, hu0, hu1, sub_zero, mul_zero]
  rw [hker_eq]
  change ky s = unitKernel3 y s
  rw [← RKHS.inner_scalarKer_left, scalarKer_eq]
  have hsk : ⟪kernelElem 3 0 1 s, ky⟫_ℝ =
      ⟪ets, ety⟫_ℝ - (10 / 13 : ℝ) * ⟪et1, ety⟫_ℝ * ⟪ets, et1⟫_ℝ := by
    have : kernelElem 3 0 1 s = ets + kernelElem 3 0 1 x0 := by simp [ets]
    rw [this, inner_add_left, he0_ky, add_zero]
    simp only [ky, inner_sub_right, inner_smul_right]
  rw [hsk]
  simp only [ets, ety, et1, het_inner, inner_kernelElem3, x1,
    min_eq_right y.property.2, min_eq_left s.property.2]
  by_cases h : (s : ℝ) ≤ (y : ℝ)
  · simp only [unitKernel3, h, ↓reduceIte, min_eq_left h]
    ring
  · simp only [unitKernel3, h, ↓reduceIte, min_eq_right (le_of_not_ge h)]
    ring

/-- Continuity of `RKHS.kerFun dirichletSubmodule3`. -/
theorem continuous_kerFun_dirichletSubmodule3 : Continuous (RKHS.kerFun dirichletSubmodule3) :=
  continuous_kerFun_submodule (continuous_kerFun 3 0 1) dirichletSubmodule3

/-- `dirichletSubmodule3` is nontrivial (witnessed by the quadratic `x ↦ x - x²`). -/
instance instNontrivialDirichletSubmodule3 : Nontrivial dirichletSubmodule3 := by
  let u : TaylorSobolevSpace 3 0 1 := mkPair (WithLp.toLp 2 ![0, 1, -2]) 0
  have hu : u ∈ dirichletSubmodule3 := by
    rw [mem_dirichletSubmodule3_iff]
    constructor <;>
    · rw [coe_eq_evalCLM, evalCLM_mkPair_zero, Fin.sum_univ_three]
      norm_num
  refine ⟨⟨⟨u, hu⟩, 0, fun h ↦ ?_⟩⟩
  have h1 := congr_arg (fun w : dirichletSubmodule3 ↦ (w : TaylorSobolevSpace 3 0 1).initJet 1) h
  simp [u] at h1

/-! #### Non-reproducing witnesses on unconstrained `W₂²[0, 1]` and `W₂³[0, 1]` -/

/-- The homogeneous kernel `unitKernel2` does not reproduce on unconstrained
`TaylorSobolevSpace 2 0 1`: `unitKernel2 v 0 = 0 ≠ 1 = constOne 2 0 1 0`. -/
theorem not_reproducing_unitKernel2_unconstrained (v : Icc (0 : ℝ) 1) :
    unitKernel2 v 0 ≠
        RKHS.scalarKer (TaylorSobolevSpace 2 0 1) v ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∧
      ⟪(RKHS.scalarKer zeroLeftSubmodule2 v : TaylorSobolevSpace 2 0 1), constOne 2 0 1⟫_ℝ ≠
        constOne 2 0 1 v := by
  have hu2 : unitKernel2 v 0 = 0 := by simp [unitKernel2, v.property.1]
  have hfull : RKHS.scalarKer (TaylorSobolevSpace 2 0 1) v
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 := by
    rw [← RKHS.inner_scalarKer_left, scalarKer_eq, scalarKer_eq, inner_kernelElem2]
    simp [min_eq_left v.property.1]
  have hinner :
      ⟪(RKHS.scalarKer zeroLeftSubmodule2 v : TaylorSobolevSpace 2 0 1),
        constOne 2 0 1⟫_ℝ = 0 := by
    rw [constOne_eq_kernelElem_left, real_inner_comm, ← scalarKer_eq, RKHS.inner_scalarKer_left]
    exact mem_zeroLeftSubmodule2_iff.mp (RKHS.scalarKer zeroLeftSubmodule2 v).property
  rw [hu2, hfull, hinner, constOne_apply]
  exact ⟨zero_ne_one, zero_ne_one⟩

/-- The homogeneous Dirichlet kernel `unitKernel3` does not reproduce on unconstrained
`TaylorSobolevSpace 3 0 1`: `unitKernel3 y 0 = 0 ≠ 1 = constOne 3 0 1 0`. -/
theorem not_reproducing_unitKernel3_unconstrained (y : Icc (0 : ℝ) 1) :
    unitKernel3 y 0 ≠
        RKHS.scalarKer (TaylorSobolevSpace 3 0 1) y ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∧
      ⟪(RKHS.scalarKer dirichletSubmodule3 y : TaylorSobolevSpace 3 0 1), constOne 3 0 1⟫_ℝ ≠
        constOne 3 0 1 y := by
  have hu3 : unitKernel3 y 0 = 0 := by simp [unitKernel3, y.property.1]
  have hfull : RKHS.scalarKer (TaylorSobolevSpace 3 0 1) y
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 := by
    rw [← RKHS.inner_scalarKer_left, scalarKer_eq, scalarKer_eq, inner_kernelElem3]
    simp [min_eq_left y.property.1]
  have hinner :
      ⟪(RKHS.scalarKer dirichletSubmodule3 y : TaylorSobolevSpace 3 0 1),
        constOne 3 0 1⟫_ℝ = 0 := by
    rw [constOne_eq_kernelElem_left, real_inner_comm, ← scalarKer_eq, RKHS.inner_scalarKer_left]
    exact (mem_dirichletSubmodule3_iff.mp (RKHS.scalarKer dirichletSubmodule3 y).property).1
  rw [hu3, hfull, hinner, constOne_apply]
  exact ⟨zero_ne_one, zero_ne_one⟩

end UnitIntervalKernels

end TaylorSobolev
