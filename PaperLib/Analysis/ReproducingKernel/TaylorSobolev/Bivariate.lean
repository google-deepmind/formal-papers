module

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Mixed Taylor–Sobolev Reproducing Kernel Hilbert Spaces

This module constructs the bivariate mixed Taylor–Sobolev reproducing kernel Hilbert spaces
$\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$ as the exact Hilbert tensor product of the one-dimensional
Taylor–Sobolev spaces $\mathcal{W}_2^{r_1}[0, 1]$ and $\mathcal{W}_2^{r_2}[0, 1]$ on Mathlib's
`RKHS ℝ H X ℝ` interface, together with their product reproducing kernels and the unit-square
spaces $\mathcal{W}_2^{(1, 1)}([0, 1]^2)$ and $\mathcal{W}_{2,\mathrm{Dir}}^{(3, 2)}([0, 1]^2)$.

## Main declarations

- Carrier & Hilbert structure: `TaylorSobolev.BivariateTaylorSobolevSpace`, `TaylorSobolev.mkQuad`,
  `TaylorSobolev.toLpEquivBiv`, `TaylorSobolev.bivInner_eq`, `TaylorSobolev.bivNorm_sq_eq`,
  `TaylorSobolev.bottomSlice`, `TaylorSobolev.leftSlice`, `TaylorSobolev.bivInner_eq_sum_edges`.
- Isometric tensor product: `TaylorSobolev.lpProd`, `TaylorSobolev.tensorProd`,
  `TaylorSobolev.inner_tensorProd`, `TaylorSobolev.norm_tensorProd`,
  `TaylorSobolev.continuous_tensorProd`.
- Bivariate Peano kernel & `RKHS` instance: `TaylorSobolev.bivKernelElem`,
  `TaylorSobolev.evalBivCLM`, `TaylorSobolev.evalBivCLM_apply`,
  `TaylorSobolev.evalBivCLM_tensorProd`, `TaylorSobolev.coeCLM_biv_injective`,
  `TaylorSobolev.instBivRKHS`, `TaylorSobolev.scalarKer_biv_eq`,
  `TaylorSobolev.tensorProd_apply`, `TaylorSobolev.scalarKer_biv_apply`,
  `TaylorSobolev.bottomSlice_zero_apply`, `TaylorSobolev.leftSlice_zero_apply`,
  `TaylorSobolev.continuous_bivKernelElem`, `TaylorSobolev.continuous_kerFun_biv`,
  `TaylorSobolev.continuous_coe_biv`, `TaylorSobolev.tendstoUniformly_of_tendsto_biv`,
  `TaylorSobolev.instNontrivialBiv`.
- Unit-square `(1, 1)` and `(3, 2)` spaces: `TaylorSobolev.scalarKer_biv11_apply`,
  `TaylorSobolev.inner_biv11_eq`, `TaylorSobolev.inner_biv32_eq`,
  `TaylorSobolev.bivDirichletSubmodule32`, `TaylorSobolev.isClosed_bivDirichletSubmodule32`,
  `TaylorSobolev.tensorProd_mem_bivDirichletSubmodule32`,
  `TaylorSobolev.scalarKer_bivDirichletSubmodule32_eq`,
  `TaylorSobolev.scalarKer_bivDirichletSubmodule32_apply`,
  `TaylorSobolev.continuous_kerFun_bivDirichletSubmodule32`,
  `TaylorSobolev.continuous_coe_bivDirichletSubmodule32`,
  `TaylorSobolev.tendstoUniformly_of_tendsto_bivDirichletSubmodule32`,
  `TaylorSobolev.instNontrivialBivDirichletSubmodule32`,
  `TaylorSobolev.not_mem_bivDirichletSubmodule32_constOne`,
  `TaylorSobolev.not_reproducing_bivDirichlet32_unconstrained`.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology Nat

namespace TaylorSobolev

/-! ### Carrier and Hilbert space structure -/

section Carrier

/-- The bivariate mixed Taylor–Sobolev Hilbert space $\mathcal{W}_2^{(r_1, r_2)}([0, 1]^2)$,
represented via the four-block orthogonal `L²`-product of its corner Taylor jet, bottom-edge
derivatives, left-edge derivatives, and mixed top weak derivative in $L^2((0, 1)^2)$. -/
@[ext]
structure BivariateTaylorSobolevSpace (r₁ r₂ : ℕ) where
  /-- Underlying four-block `L²`-product `((cornerJet, bottomEdge), (leftEdge, mixedDeriv))`. -/
  rep : WithLp 2
    (WithLp 2
        (EuclideanSpace ℝ (Fin r₁ × Fin r₂) ×
          WithLp 2 (Fin r₂ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))) ×
      WithLp 2
        (WithLp 2 (Fin r₁ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) ×
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))))

variable {r₁ r₂ : ℕ}

/-- The corner Taylor jet $(\partial_\zeta^i \partial_t^j u(0, 0))_{i < r_1, j < r_2}$. -/
def BivariateTaylorSobolevSpace.cornerJet (u : BivariateTaylorSobolevSpace r₁ r₂) :
    EuclideanSpace ℝ (Fin r₁ × Fin r₂) :=
  (WithLp.ofLp (WithLp.ofLp u.rep).1).1

/-- The bottom-edge derivatives $(\partial_\zeta^{r_1} \partial_t^j u(\cdot, 0))_{j < r_2}$. -/
def BivariateTaylorSobolevSpace.bottomEdge (u : BivariateTaylorSobolevSpace r₁ r₂) :
    WithLp 2 (Fin r₂ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  (WithLp.ofLp (WithLp.ofLp u.rep).1).2

/-- The left-edge derivatives $(\partial_\zeta^i \partial_t^{r_2} u(0, \cdot))_{i < r_1}$. -/
def BivariateTaylorSobolevSpace.leftEdge (u : BivariateTaylorSobolevSpace r₁ r₂) :
    WithLp 2 (Fin r₁ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  (WithLp.ofLp (WithLp.ofLp u.rep).2).1

/-- The mixed top weak derivative $\partial_\zeta^{r_1} \partial_t^{r_2} u \in L^2((0, 1)^2)$. -/
def BivariateTaylorSobolevSpace.mixedDeriv (u : BivariateTaylorSobolevSpace r₁ r₂) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  (WithLp.ofLp (WithLp.ofLp u.rep).2).2

/-- Construct an element of `BivariateTaylorSobolevSpace r₁ r₂` from its four orthogonal blocks. -/
def mkQuad (c : EuclideanSpace ℝ (Fin r₁ × Fin r₂))
    (b : WithLp 2 (Fin r₂ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))))
    (l : WithLp 2 (Fin r₁ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))))
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    BivariateTaylorSobolevSpace r₁ r₂ :=
  ⟨WithLp.toLp 2 (WithLp.toLp 2 (c, b), WithLp.toLp 2 (l, m))⟩

/-- Definitional equation for `BivariateTaylorSobolevSpace.cornerJet`. -/
theorem cornerJet_def (u : BivariateTaylorSobolevSpace r₁ r₂) :
    u.cornerJet = (WithLp.ofLp (WithLp.ofLp u.rep).1).1 := by rfl

/-- Definitional equation for `BivariateTaylorSobolevSpace.bottomEdge`. -/
theorem bottomEdge_def (u : BivariateTaylorSobolevSpace r₁ r₂) :
    u.bottomEdge = (WithLp.ofLp (WithLp.ofLp u.rep).1).2 := by rfl

/-- Definitional equation for `BivariateTaylorSobolevSpace.leftEdge`. -/
theorem leftEdge_def (u : BivariateTaylorSobolevSpace r₁ r₂) :
    u.leftEdge = (WithLp.ofLp (WithLp.ofLp u.rep).2).1 := by rfl

/-- Definitional equation for `BivariateTaylorSobolevSpace.mixedDeriv`. -/
theorem mixedDeriv_def (u : BivariateTaylorSobolevSpace r₁ r₂) :
    u.mixedDeriv = (WithLp.ofLp (WithLp.ofLp u.rep).2).2 := by rfl

/-- Definitional equation for `mkQuad`. -/
theorem mkQuad_def (c : EuclideanSpace ℝ (Fin r₁ × Fin r₂))
    (b : WithLp 2 (Fin r₂ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))))
    (l : WithLp 2 (Fin r₁ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))))
    (m : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    mkQuad c b l m = ⟨WithLp.toLp 2 (WithLp.toLp 2 (c, b), WithLp.toLp 2 (l, m))⟩ := by rfl

@[simp, grind =] theorem cornerJet_mkQuad (c) (b) (l) (m) :
    (mkQuad (r₁ := r₁) (r₂ := r₂) c b l m).cornerJet = c := by rfl

@[simp, grind =] theorem bottomEdge_mkQuad (c) (b) (l) (m) :
    (mkQuad (r₁ := r₁) (r₂ := r₂) c b l m).bottomEdge = b := by rfl

@[simp, grind =] theorem leftEdge_mkQuad (c) (b) (l) (m) :
    (mkQuad (r₁ := r₁) (r₂ := r₂) c b l m).leftEdge = l := by rfl

@[simp, grind =] theorem mixedDeriv_mkQuad (c) (b) (l) (m) :
    (mkQuad (r₁ := r₁) (r₂ := r₂) c b l m).mixedDeriv = m := by rfl

@[simp, grind =] theorem mkQuad_components (u : BivariateTaylorSobolevSpace r₁ r₂) :
    mkQuad u.cornerJet u.bottomEdge u.leftEdge u.mixedDeriv = u := by rfl

/-- Componentwise extensionality for `BivariateTaylorSobolevSpace`. -/
theorem ext_biv_components {u v : BivariateTaylorSobolevSpace r₁ r₂}
    (hc : u.cornerJet = v.cornerJet) (hb : u.bottomEdge = v.bottomEdge)
    (hl : u.leftEdge = v.leftEdge) (hm : u.mixedDeriv = v.mixedDeriv) : u = v :=
  BivariateTaylorSobolevSpace.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (WithLp.ofLp_injective 2 (Prod.ext hc hb)) (WithLp.ofLp_injective 2 (Prod.ext hl hm))

/-- Normed additive commutative group structure on `BivariateTaylorSobolevSpace r₁ r₂`. -/
instance instNormedAddCommGroupBiv :
    NormedAddCommGroup (BivariateTaylorSobolevSpace r₁ r₂) where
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
  eq_of_dist_eq_zero {u v} h := BivariateTaylorSobolevSpace.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by rw [dist_comm, dist_eq_norm, sub_eq_neg_add]; rfl

/-- Real scalar multiplication on `BivariateTaylorSobolevSpace r₁ r₂`. -/
instance instSMulBiv : SMul ℝ (BivariateTaylorSobolevSpace r₁ r₂) where smul c u := ⟨c • u.rep⟩

/-- Real normed vector space structure on `BivariateTaylorSobolevSpace r₁ r₂`. -/
instance instNormedSpaceBiv : NormedSpace ℝ (BivariateTaylorSobolevSpace r₁ r₂) where
  one_smul u := by ext; exact one_smul ℝ u.rep
  mul_smul c d u := by ext; exact mul_smul c d u.rep
  smul_zero c := by ext; exact smul_zero c
  smul_add c u v := by ext; exact smul_add c u.rep v.rep
  add_smul c d u := by ext; exact add_smul c d u.rep
  zero_smul u := by ext; exact zero_smul ℝ u.rep
  norm_smul_le c u := norm_smul_le c u.rep

/-- Real inner product structure on `BivariateTaylorSobolevSpace r₁ r₂`. -/
instance instInnerBiv : Inner ℝ (BivariateTaylorSobolevSpace r₁ r₂) where
  inner u v := ⟪u.rep, v.rep⟫_ℝ

/-- Real inner product space structure on `BivariateTaylorSobolevSpace r₁ r₂`. -/
instance instInnerProductSpaceBiv :
    InnerProductSpace ℝ (BivariateTaylorSobolevSpace r₁ r₂) where
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.rep
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.rep v.rep
  add_left u v w := InnerProductSpace.add_left u.rep v.rep w.rep
  smul_left u v c := InnerProductSpace.smul_left u.rep v.rep c

@[simp, grind =] theorem cornerJet_zero : (0 : BivariateTaylorSobolevSpace r₁ r₂).cornerJet = 0 :=
  by rfl

@[simp, grind =] theorem cornerJet_add (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u + v).cornerJet = u.cornerJet + v.cornerJet := by rfl

@[simp, grind =] theorem cornerJet_sub (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u - v).cornerJet = u.cornerJet - v.cornerJet := by rfl

@[simp, grind =] theorem cornerJet_neg (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (-u).cornerJet = -u.cornerJet := by rfl

@[simp, grind =] theorem cornerJet_smul (c : ℝ) (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (c • u).cornerJet = c • u.cornerJet := by rfl

@[simp, grind =] theorem bottomEdge_zero : (0 : BivariateTaylorSobolevSpace r₁ r₂).bottomEdge = 0 :=
  by rfl

@[simp, grind =] theorem bottomEdge_add (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u + v).bottomEdge = u.bottomEdge + v.bottomEdge := by rfl

@[simp, grind =] theorem bottomEdge_sub (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u - v).bottomEdge = u.bottomEdge - v.bottomEdge := by rfl

@[simp, grind =] theorem bottomEdge_neg (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (-u).bottomEdge = -u.bottomEdge := by rfl

@[simp, grind =] theorem bottomEdge_smul (c : ℝ) (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (c • u).bottomEdge = c • u.bottomEdge := by rfl

@[simp, grind =] theorem leftEdge_zero : (0 : BivariateTaylorSobolevSpace r₁ r₂).leftEdge = 0 :=
  by rfl

@[simp, grind =] theorem leftEdge_add (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u + v).leftEdge = u.leftEdge + v.leftEdge := by rfl

@[simp, grind =] theorem leftEdge_sub (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u - v).leftEdge = u.leftEdge - v.leftEdge := by rfl

@[simp, grind =] theorem leftEdge_neg (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (-u).leftEdge = -u.leftEdge := by rfl

@[simp, grind =] theorem leftEdge_smul (c : ℝ) (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (c • u).leftEdge = c • u.leftEdge := by rfl

@[simp, grind =] theorem mixedDeriv_zero : (0 : BivariateTaylorSobolevSpace r₁ r₂).mixedDeriv = 0 :=
  by rfl

@[simp, grind =] theorem mixedDeriv_add (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u + v).mixedDeriv = u.mixedDeriv + v.mixedDeriv := by rfl

@[simp, grind =] theorem mixedDeriv_sub (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    (u - v).mixedDeriv = u.mixedDeriv - v.mixedDeriv := by rfl

@[simp, grind =] theorem mixedDeriv_neg (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (-u).mixedDeriv = -u.mixedDeriv := by rfl

@[simp, grind =] theorem mixedDeriv_smul (c : ℝ) (u : BivariateTaylorSobolevSpace r₁ r₂) :
    (c • u).mixedDeriv = c • u.mixedDeriv := by rfl

/-- Linear isometric equivalence between `BivariateTaylorSobolevSpace r₁ r₂` and its four-block
`L²`-product carrier. -/
def toLpEquivBiv :
    BivariateTaylorSobolevSpace r₁ r₂ ≃ₗᵢ[ℝ]
      WithLp 2
        (WithLp 2
            (EuclideanSpace ℝ (Fin r₁ × Fin r₂) ×
              WithLp 2 (Fin r₂ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))) ×
          WithLp 2
            (WithLp 2 (Fin r₁ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) ×
              Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))) where
  toFun u := u.rep
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem toLpEquivBiv_apply (u : BivariateTaylorSobolevSpace r₁ r₂) :
    toLpEquivBiv u = u.rep := by rfl

@[simp, grind =] theorem toLpEquivBiv_symm_apply
    (p : WithLp 2
      (WithLp 2
          (EuclideanSpace ℝ (Fin r₁ × Fin r₂) ×
            WithLp 2 (Fin r₂ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))) ×
        WithLp 2
          (WithLp 2 (Fin r₁ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) ×
            Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))))) :
    (toLpEquivBiv (r₁ := r₁) (r₂ := r₂)).symm p = ⟨p⟩ := by rfl

/-- Completeness of `BivariateTaylorSobolevSpace r₁ r₂` inherited via `toLpEquivBiv`. -/
instance instCompleteSpaceBiv : CompleteSpace (BivariateTaylorSobolevSpace r₁ r₂) :=
  (toLpEquivBiv (r₁ := r₁) (r₂ := r₂)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Explicit four-block inner product formula on `BivariateTaylorSobolevSpace r₁ r₂`. -/
theorem bivInner_eq (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    ⟪u, v⟫_ℝ =
      (∑ i : Fin r₁, ∑ j : Fin r₂, u.cornerJet (i, j) * v.cornerJet (i, j)) +
        (∑ j : Fin r₂, ⟪u.bottomEdge j, v.bottomEdge j⟫_ℝ) +
        (∑ i : Fin r₁, ⟪u.leftEdge i, v.leftEdge i⟫_ℝ) +
        ⟪u.mixedDeriv, v.mixedDeriv⟫_ℝ := by
  change ⟪u.rep, v.rep⟫_ℝ = _
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have h1 : ⟪u.cornerJet, v.cornerJet⟫_ℝ =
      ∑ i : Fin r₁, ∑ j : Fin r₂, u.cornerJet (i, j) * v.cornerJet (i, j) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have h2 : ⟪u.bottomEdge, v.bottomEdge⟫_ℝ =
      ∑ j : Fin r₂, ⟪u.bottomEdge j, v.bottomEdge j⟫_ℝ := by rw [PiLp.inner_apply]
  have h3 : ⟪u.leftEdge, v.leftEdge⟫_ℝ =
      ∑ i : Fin r₁, ⟪u.leftEdge i, v.leftEdge i⟫_ℝ := by rw [PiLp.inner_apply]
  change (⟪u.cornerJet, v.cornerJet⟫_ℝ + ⟪u.bottomEdge, v.bottomEdge⟫_ℝ) +
      (⟪u.leftEdge, v.leftEdge⟫_ℝ + ⟪u.mixedDeriv, v.mixedDeriv⟫_ℝ) = _
  rw [h1, h2, h3]; ring

/-- Explicit four-block squared norm formula on `BivariateTaylorSobolevSpace r₁ r₂`. -/
theorem bivNorm_sq_eq (u : BivariateTaylorSobolevSpace r₁ r₂) :
    ‖u‖ ^ 2 =
      (∑ i : Fin r₁, ∑ j : Fin r₂, (u.cornerJet (i, j)) ^ 2) +
        (∑ j : Fin r₂, ‖u.bottomEdge j‖ ^ 2) +
        (∑ i : Fin r₁, ‖u.leftEdge i‖ ^ 2) + ‖u.mixedDeriv‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, bivInner_eq]; simp only [sq, real_inner_self_eq_norm_sq]

/-- The `j`-th bottom-edge one-dimensional Taylor–Sobolev slice `ζ ↦ ∂_t^j u(ζ, 0)`. -/
def bottomSlice (u : BivariateTaylorSobolevSpace r₁ r₂) (j : Fin r₂) :
    TaylorSobolevSpace r₁ 0 1 :=
  mkPair (WithLp.toLp 2 fun i : Fin r₁ ↦ u.cornerJet (i, j)) (u.bottomEdge j)

/-- Definitional equation for `bottomSlice`. -/
theorem bottomSlice_def (u : BivariateTaylorSobolevSpace r₁ r₂) (j : Fin r₂) :
    bottomSlice u j =
      mkPair (WithLp.toLp 2 fun i : Fin r₁ ↦ u.cornerJet (i, j)) (u.bottomEdge j) := by rfl

@[simp, grind =] theorem initJet_bottomSlice (u : BivariateTaylorSobolevSpace r₁ r₂)
    (j : Fin r₂) (i : Fin r₁) : (bottomSlice u j).initJet i = u.cornerJet (i, j) := by
  simp [bottomSlice]

@[simp, grind =] theorem topDeriv_bottomSlice (u : BivariateTaylorSobolevSpace r₁ r₂)
    (j : Fin r₂) : (bottomSlice u j).topDeriv = u.bottomEdge j := by simp [bottomSlice]

/-- The `i`-th left-edge one-dimensional Taylor–Sobolev slice `t ↦ ∂_ζ^i u(0, t)`. -/
def leftSlice (u : BivariateTaylorSobolevSpace r₁ r₂) (i : Fin r₁) :
    TaylorSobolevSpace r₂ 0 1 :=
  mkPair (WithLp.toLp 2 fun j : Fin r₂ ↦ u.cornerJet (i, j)) (u.leftEdge i)

/-- Definitional equation for `leftSlice`. -/
theorem leftSlice_def (u : BivariateTaylorSobolevSpace r₁ r₂) (i : Fin r₁) :
    leftSlice u i =
      mkPair (WithLp.toLp 2 fun j : Fin r₂ ↦ u.cornerJet (i, j)) (u.leftEdge i) := by rfl

@[simp, grind =] theorem initJet_leftSlice (u : BivariateTaylorSobolevSpace r₁ r₂)
    (i : Fin r₁) (j : Fin r₂) : (leftSlice u i).initJet j = u.cornerJet (i, j) := by
  simp [leftSlice]

@[simp, grind =] theorem topDeriv_leftSlice (u : BivariateTaylorSobolevSpace r₁ r₂)
    (i : Fin r₁) : (leftSlice u i).topDeriv = u.leftEdge i := by simp [leftSlice]

/-- Decomposition of the bivariate inner product into bottom-edge `W₂^{r₁}[0, 1]` inner products,
left-edge `L²((0, 1))` inner products, and the mixed top-derivative `L²((0, 1)²)` inner product. -/
theorem bivInner_eq_sum_edges (u v : BivariateTaylorSobolevSpace r₁ r₂) :
    ⟪u, v⟫_ℝ =
      (∑ j : Fin r₂, ⟪bottomSlice u j, bottomSlice v j⟫_ℝ) +
        (∑ i : Fin r₁, ⟪u.leftEdge i, v.leftEdge i⟫_ℝ) + ⟪u.mixedDeriv, v.mixedDeriv⟫_ℝ := by
  rw [bivInner_eq]
  have hsum : ∑ j : Fin r₂, ⟪bottomSlice u j, bottomSlice v j⟫_ℝ =
      (∑ i : Fin r₁, ∑ j : Fin r₂, u.cornerJet (i, j) * v.cornerJet (i, j)) +
        (∑ j : Fin r₂, ⟪u.bottomEdge j, v.bottomEdge j⟫_ℝ) := by
    simp_rw [inner_eq, initJet_bottomSlice, topDeriv_bottomSlice]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [hsum]

end Carrier

/-! ### Isometric Hilbert tensor product -/

section TensorProduct

private lemma volume_restrict_unitSq_eq_prod :
    (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- Pointwise product of two `L²((0, 1))` functions belongs to `L²((0, 1)²)`. -/
theorem memLp_lpProd (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun q : ℝ × ℝ ↦ f q.1 * g q.2) 2
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  rw [volume_restrict_unitSq_eq_prod]
  have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.1 * g q.2)
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun q : ℝ × ℝ ↦ (f q.1 * g q.2) ^ 2) =
      fun q : ℝ × ℝ ↦ (f q.1) ^ 2 * (g q.2) ^ 2 := by funext q; ring
  rw [hsq]; exact ((Lp.memLp f).integrable_sq).mul_prod ((Lp.memLp g).integrable_sq)

/-- Elementary `L²`-tensor product `(s, τ) ↦ f(s) g(τ)` in `L²((0, 1)²)`. -/
def lpProd (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  (memLp_lpProd f g).toLp _

/-- Definitional equation for `lpProd`. -/
theorem lpProd_def (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd f g = (memLp_lpProd f g).toLp _ := by rfl

/-- Almost-everywhere pointwise representation of `lpProd f g` on `(0, 1)²`. -/
theorem lpProd_coeFn_ae (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd f g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
      fun q : ℝ × ℝ ↦ f q.1 * g q.2 :=
  (memLp_lpProd f g).coeFn_toLp

private lemma inner_lpProd (f₁ f₂ g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪lpProd f₁ g₁, lpProd f₂ g₂⟫_ℝ = ⟪f₁, f₂⟫_ℝ * ⟪g₁, g₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have hcongr : (fun q : ℝ × ℝ ↦ ⟪lpProd f₁ g₁ q, lpProd f₂ g₂ q⟫_ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
      fun q : ℝ × ℝ ↦ (f₁ q.1 * f₂ q.1) * (g₁ q.2 * g₂ q.2) := by
    filter_upwards [lpProd_coeFn_ae f₁ g₁, lpProd_coeFn_ae f₂ g₂] with q h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  rw [integral_congr_ae hcongr, volume_restrict_unitSq_eq_prod,
    integral_prod_mul (f := fun x ↦ f₁ x * f₂ x) (g := fun y ↦ g₁ y * g₂ y)]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma ae_fst_unitSq {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), p x) :
    ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)), p q.1 := by
  rw [volume_restrict_unitSq_eq_prod]
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hp

private lemma ae_snd_unitSq {p : ℝ → Prop}
    (hp : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), p y) :
    ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)), p q.2 := by
  rw [volume_restrict_unitSq_eq_prod]
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hp

private lemma lpProd_add_left (f₁ f₂ g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd (f₁ + f₂) g = lpProd f₁ g + lpProd f₂ g := by
  apply Lp.ext
  filter_upwards [lpProd_coeFn_ae (f₁ + f₂) g, Lp.coeFn_add (lpProd f₁ g) (lpProd f₂ g),
    lpProd_coeFn_ae f₁ g, lpProd_coeFn_ae f₂ g, ae_fst_unitSq (Lp.coeFn_add f₁ f₂)]
    with q h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_mul]

private lemma lpProd_add_right (f g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd f (g₁ + g₂) = lpProd f g₁ + lpProd f g₂ := by
  apply Lp.ext
  filter_upwards [lpProd_coeFn_ae f (g₁ + g₂), Lp.coeFn_add (lpProd f g₁) (lpProd f g₂),
    lpProd_coeFn_ae f g₁, lpProd_coeFn_ae f g₂, ae_snd_unitSq (Lp.coeFn_add g₁ g₂)]
    with q h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]

private lemma lpProd_smul_left (c : ℝ) (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd (c • f) g = c • lpProd f g := by
  apply Lp.ext
  filter_upwards [lpProd_coeFn_ae (c • f) g, Lp.coeFn_smul c (lpProd f g),
    lpProd_coeFn_ae f g, ae_fst_unitSq (Lp.coeFn_smul c f)] with q h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma lpProd_smul_right (c : ℝ) (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd f (c • g) = c • lpProd f g := by
  apply Lp.ext
  filter_upwards [lpProd_coeFn_ae f (c • g), Lp.coeFn_smul c (lpProd f g),
    lpProd_coeFn_ae f g, ae_snd_unitSq (Lp.coeFn_smul c g)] with q h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring

private lemma lpProd_zero_left (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd 0 g = 0 := by simpa using lpProd_smul_left 0 0 g

private lemma lpProd_zero_right (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpProd f 0 = 0 := by simpa using lpProd_smul_right 0 f 0

variable {r₁ r₂ : ℕ}

/-- Elementary tensor product `f ⊗ g ∈ BivariateTaylorSobolevSpace r₁ r₂` of
`f ∈ TaylorSobolevSpace r₁ 0 1` and `g ∈ TaylorSobolevSpace r₂ 0 1`. -/
def tensorProd (f : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1) :
    BivariateTaylorSobolevSpace r₁ r₂ :=
  mkQuad
    (WithLp.toLp 2 fun ij : Fin r₁ × Fin r₂ ↦ f.initJet ij.1 * g.initJet ij.2)
    (WithLp.toLp 2 fun j : Fin r₂ ↦ g.initJet j • f.topDeriv)
    (WithLp.toLp 2 fun i : Fin r₁ ↦ f.initJet i • g.topDeriv)
    (lpProd f.topDeriv g.topDeriv)

/-- Definitional equation for `tensorProd`. -/
theorem tensorProd_def (f : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1) :
    tensorProd f g = mkQuad
      (WithLp.toLp 2 fun ij : Fin r₁ × Fin r₂ ↦ f.initJet ij.1 * g.initJet ij.2)
      (WithLp.toLp 2 fun j : Fin r₂ ↦ g.initJet j • f.topDeriv)
      (WithLp.toLp 2 fun i : Fin r₁ ↦ f.initJet i • g.topDeriv)
      (lpProd f.topDeriv g.topDeriv) := by rfl

@[simp, grind =] theorem cornerJet_tensorProd (f : TaylorSobolevSpace r₁ 0 1)
    (g : TaylorSobolevSpace r₂ 0 1) (ij : Fin r₁ × Fin r₂) :
    (tensorProd f g).cornerJet ij = f.initJet ij.1 * g.initJet ij.2 := by rfl

@[simp, grind =] theorem bottomEdge_tensorProd (f : TaylorSobolevSpace r₁ 0 1)
    (g : TaylorSobolevSpace r₂ 0 1) (j : Fin r₂) :
    (tensorProd f g).bottomEdge j = g.initJet j • f.topDeriv := by rfl

@[simp, grind =] theorem leftEdge_tensorProd (f : TaylorSobolevSpace r₁ 0 1)
    (g : TaylorSobolevSpace r₂ 0 1) (i : Fin r₁) :
    (tensorProd f g).leftEdge i = f.initJet i • g.topDeriv := by rfl

@[simp, grind =] theorem mixedDeriv_tensorProd (f : TaylorSobolevSpace r₁ 0 1)
    (g : TaylorSobolevSpace r₂ 0 1) :
    (tensorProd f g).mixedDeriv = lpProd f.topDeriv g.topDeriv := by rfl

/-- Almost-everywhere representation of `(tensorProd f g).mixedDeriv` on `(0, 1)²`. -/
theorem mixedDeriv_tensorProd_ae (f : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1) :
    (tensorProd f g).mixedDeriv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
      fun q : ℝ × ℝ ↦ f.topDeriv q.1 * g.topDeriv q.2 :=
  lpProd_coeFn_ae f.topDeriv g.topDeriv

/-- Additivity of `tensorProd` in the first argument. -/
theorem tensorProd_add_left (f₁ f₂ : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1) :
    tensorProd (f₁ + f₂) g = tensorProd f₁ g + tensorProd f₂ g := by
  apply ext_biv_components
  · ext ⟨i, j⟩; simp [add_mul]
  · exact PiLp.ext fun j ↦ by simp [smul_add]
  · exact PiLp.ext fun i ↦ by simp [add_smul]
  · simp only [mixedDeriv_tensorProd, mixedDeriv_add, topDeriv_add]
    exact lpProd_add_left f₁.topDeriv f₂.topDeriv g.topDeriv

/-- Additivity of `tensorProd` in the second argument. -/
theorem tensorProd_add_right (f : TaylorSobolevSpace r₁ 0 1) (g₁ g₂ : TaylorSobolevSpace r₂ 0 1) :
    tensorProd f (g₁ + g₂) = tensorProd f g₁ + tensorProd f g₂ := by
  apply ext_biv_components
  · ext ⟨i, j⟩; simp [mul_add]
  · exact PiLp.ext fun j ↦ by simp [add_smul]
  · exact PiLp.ext fun i ↦ by simp [smul_add]
  · simp only [mixedDeriv_tensorProd, mixedDeriv_add, topDeriv_add]
    exact lpProd_add_right f.topDeriv g₁.topDeriv g₂.topDeriv

/-- Homogeneity of `tensorProd` in the first argument. -/
theorem tensorProd_smul_left (c : ℝ) (f : TaylorSobolevSpace r₁ 0 1)
    (g : TaylorSobolevSpace r₂ 0 1) :
    tensorProd (c • f) g = c • tensorProd f g := by
  apply ext_biv_components
  · ext ⟨i, j⟩; simp [mul_assoc]
  · exact PiLp.ext fun j ↦ by
      simp only [bottomEdge_tensorProd, bottomEdge_smul, PiLp.smul_apply, topDeriv_smul]
      rw [smul_comm]
  · exact PiLp.ext fun i ↦ by simp [mul_smul]
  · simp only [mixedDeriv_tensorProd, mixedDeriv_smul, topDeriv_smul]
    exact lpProd_smul_left c f.topDeriv g.topDeriv

/-- Homogeneity of `tensorProd` in the second argument. -/
theorem tensorProd_smul_right (c : ℝ) (f : TaylorSobolevSpace r₁ 0 1)
    (g : TaylorSobolevSpace r₂ 0 1) :
    tensorProd f (c • g) = c • tensorProd f g := by
  apply ext_biv_components
  · ext ⟨i, j⟩; simp; ring
  · exact PiLp.ext fun j ↦ by simp [mul_smul]
  · exact PiLp.ext fun i ↦ by
      simp only [leftEdge_tensorProd, leftEdge_smul, PiLp.smul_apply, topDeriv_smul]
      rw [smul_comm]
  · simp only [mixedDeriv_tensorProd, mixedDeriv_smul, topDeriv_smul]
    exact lpProd_smul_right c f.topDeriv g.topDeriv

@[simp, grind =] theorem tensorProd_zero_left (g : TaylorSobolevSpace r₂ 0 1) :
    tensorProd (0 : TaylorSobolevSpace r₁ 0 1) g = 0 := by
  simpa using tensorProd_smul_left (0 : ℝ) (0 : TaylorSobolevSpace r₁ 0 1) g

@[simp, grind =] theorem tensorProd_zero_right (f : TaylorSobolevSpace r₁ 0 1) :
    tensorProd f (0 : TaylorSobolevSpace r₂ 0 1) = 0 := by
  simpa using tensorProd_smul_right (0 : ℝ) f (0 : TaylorSobolevSpace r₂ 0 1)

/-- Subtraction in the first argument of `tensorProd`. -/
theorem tensorProd_sub_left (f₁ f₂ : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1) :
    tensorProd (f₁ - f₂) g = tensorProd f₁ g - tensorProd f₂ g := by
  rw [sub_eq_add_neg, tensorProd_add_left, ← neg_one_smul ℝ f₂, tensorProd_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

/-- Subtraction in the second argument of `tensorProd`. -/
theorem tensorProd_sub_right (f : TaylorSobolevSpace r₁ 0 1) (g₁ g₂ : TaylorSobolevSpace r₂ 0 1) :
    tensorProd f (g₁ - g₂) = tensorProd f g₁ - tensorProd f g₂ := by
  rw [sub_eq_add_neg, tensorProd_add_right, ← neg_one_smul ℝ g₂, tensorProd_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Exact Hilbert tensor product inner product identity:
`⟪tensorProd f₁ g₁, tensorProd f₂ g₂⟫_ℝ = ⟪f₁, f₂⟫_ℝ * ⟪g₁, g₂⟫_ℝ`. -/
theorem inner_tensorProd (f₁ f₂ : TaylorSobolevSpace r₁ 0 1) (g₁ g₂ : TaylorSobolevSpace r₂ 0 1) :
    ⟪tensorProd f₁ g₁, tensorProd f₂ g₂⟫_ℝ = ⟪f₁, f₂⟫_ℝ * ⟪g₁, g₂⟫_ℝ := by
  rw [bivInner_eq, inner_eq, inner_eq]
  simp only [cornerJet_tensorProd, bottomEdge_tensorProd, leftEdge_tensorProd,
    mixedDeriv_tensorProd, inner_smul_left, inner_smul_right, conj_trivial, inner_lpProd]
  have h1 : (∑ i : Fin r₁, ∑ j : Fin r₂,
      f₁.initJet i * g₁.initJet j * (f₂.initJet i * g₂.initJet j)) =
      (∑ i : Fin r₁, f₁.initJet i * f₂.initJet i) *
        (∑ j : Fin r₂, g₁.initJet j * g₂.initJet j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : Fin r₂, g₂.initJet j * (g₁.initJet j * ⟪f₁.topDeriv, f₂.topDeriv⟫_ℝ)) =
      (∑ j : Fin r₂, g₁.initJet j * g₂.initJet j) * ⟪f₁.topDeriv, f₂.topDeriv⟫_ℝ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : (∑ i : Fin r₁, f₂.initJet i * (f₁.initJet i * ⟪g₁.topDeriv, g₂.topDeriv⟫_ℝ)) =
      (∑ i : Fin r₁, f₁.initJet i * f₂.initJet i) * ⟪g₁.topDeriv, g₂.topDeriv⟫_ℝ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3]; ring

/-- Cross-norm identity `‖tensorProd f g‖ = ‖f‖ * ‖g‖`. -/
theorem norm_tensorProd (f : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1) :
    ‖tensorProd f g‖ = ‖f‖ * ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_tensorProd, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, mul_pow]

/-- Joint continuity of the tensor product map `(f, g) ↦ tensorProd f g`. -/
theorem continuous_tensorProd :
    Continuous (fun p : TaylorSobolevSpace r₁ 0 1 × TaylorSobolevSpace r₂ 0 1 ↦
      tensorProd p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ q : TaylorSobolevSpace r₁ 0 1 × TaylorSobolevSpace r₂ 0 1,
      ‖tensorProd q.1 q.2 - tensorProd p.1 p.2‖ ≤
        ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖ := fun q ↦ by
    have hsplit : tensorProd q.1 q.2 - tensorProd p.1 p.2 =
        tensorProd (q.1 - p.1) q.2 + tensorProd p.1 (q.2 - p.2) := by
      rw [tensorProd_sub_left, tensorProd_sub_right]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq (by rw [norm_tensorProd, norm_tensorProd])
  have hcont : Continuous
      (fun q : TaylorSobolevSpace r₁ 0 1 × TaylorSobolevSpace r₂ 0 1 ↦
        ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖) := by fun_prop
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using hcont.tendsto p)

end TensorProduct

/-! ### Bivariate Peano kernel, point evaluation, and `RKHS` instance -/

section BivPeanoRKHS

/-- The bivariate Peano reproducing kernel element `k_{(ζ, t)} = k_ζ ⊗ k_t` in
`BivariateTaylorSobolevSpace r₁ r₂` for `(ζ, t) ∈ [0, 1]²`. -/
def bivKernelElem (r₁ r₂ : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    BivariateTaylorSobolevSpace r₁ r₂ :=
  tensorProd (kernelElem r₁ 0 1 p.1) (kernelElem r₂ 0 1 p.2)

/-- Definitional equation for `bivKernelElem`. -/
theorem bivKernelElem_def (r₁ r₂ : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    bivKernelElem r₁ r₂ p = tensorProd (kernelElem r₁ 0 1 p.1) (kernelElem r₂ 0 1 p.2) := by rfl

/-- Continuous linear point evaluation functional `u ↦ ⟪bivKernelElem r₁ r₂ p, u⟫_ℝ`. -/
def evalBivCLM (r₁ r₂ : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    BivariateTaylorSobolevSpace r₁ r₂ →L[ℝ] ℝ :=
  innerSL ℝ (bivKernelElem r₁ r₂ p)

/-- Definitional equation for `evalBivCLM`. -/
theorem evalBivCLM_def (r₁ r₂ : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    evalBivCLM r₁ r₂ p = innerSL ℝ (bivKernelElem r₁ r₂ p) := by rfl

/-- Point evaluation of an elementary tensor product factorizes as the product of the
one-dimensional evaluations. -/
theorem evalBivCLM_tensorProd (r₁ r₂ : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
    (f : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1) :
    evalBivCLM r₁ r₂ p (tensorProd f g) = evalCLM r₁ 0 1 p.1 f * evalCLM r₂ 0 1 p.2 g := by
  rw [evalBivCLM_def, evalCLM_def, evalCLM_def, innerSL_apply_apply, innerSL_apply_apply,
    innerSL_apply_apply, bivKernelElem_def, inner_tensorProd]

/-- Explicit bivariate Taylor–Peano integral formula for point evaluation `evalBivCLM r₁ r₂ p u`. -/
theorem evalBivCLM_apply (r₁ r₂ : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
    (u : BivariateTaylorSobolevSpace r₁ r₂) :
    evalBivCLM r₁ r₂ p u =
      (∑ i : Fin r₁, ∑ j : Fin r₂,
        ((p.1 : ℝ) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) * ((p.2 : ℝ) ^ (j : ℕ) / ((j : ℕ)! : ℝ)) *
          u.cornerJet (i, j)) +
      (∑ j : Fin r₂, ((p.2 : ℝ) ^ (j : ℕ) / ((j : ℕ)! : ℝ)) *
        ∫ s in Ioo (0 : ℝ) (p.1 : ℝ),
          ((p.1 : ℝ) - s) ^ (r₁ - 1) / ((r₁ - 1)! : ℝ) * u.bottomEdge j s) +
      (∑ i : Fin r₁, ((p.1 : ℝ) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) *
        ∫ τ in Ioo (0 : ℝ) (p.2 : ℝ),
          ((p.2 : ℝ) - τ) ^ (r₂ - 1) / ((r₂ - 1)! : ℝ) * u.leftEdge i τ) +
      ∫ q in Ioo (0 : ℝ) (p.1 : ℝ) ×ˢ Ioo (0 : ℝ) (p.2 : ℝ),
        (((p.1 : ℝ) - q.1) ^ (r₁ - 1) / ((r₁ - 1)! : ℝ)) *
          (((p.2 : ℝ) - q.2) ^ (r₂ - 1) / ((r₂ - 1)! : ℝ)) * u.mixedDeriv q := by
  rw [evalBivCLM_def, innerSL_apply_apply, bivKernelElem_def, bivInner_eq]
  simp only [cornerJet_tensorProd, bottomEdge_tensorProd, leftEdge_tensorProd,
    initJet_kernelElem, sub_zero, inner_smul_left, conj_trivial]
  have h1d : ∀ (r : ℕ) (x : Icc (0 : ℝ) 1) (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))),
      ⟪(kernelElem r 0 1 x).topDeriv, h⟫_ℝ =
        ∫ s in Ioo (0 : ℝ) (x : ℝ), ((x : ℝ) - s) ^ (r - 1) / ((r - 1)! : ℝ) * h s := by
    intro r x h; rw [L2.inner_def]
    have hc : (fun s ↦ ⟪(kernelElem r 0 1 x).topDeriv s, h s⟫_ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (Ioo (0 : ℝ) (x : ℝ)).indicator
          (fun s ↦ ((x : ℝ) - s) ^ (r - 1) / ((r - 1)! : ℝ) * h s) := by
      filter_upwards [topDeriv_kernelElem_ae r 0 1 x] with s hs
      rw [RCLike.inner_apply, conj_trivial, mul_comm, hs, Set.indicator_mul_left]
    rw [integral_congr_ae hc, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Ioo_subset_Ioo_right x.property.2)]
  simp_rw [h1d]; congr 1; rw [L2.inner_def]
  have hc : (fun q : ℝ × ℝ ↦
      ⟪(tensorProd (kernelElem r₁ 0 1 p.1) (kernelElem r₂ 0 1 p.2)).mixedDeriv q,
        u.mixedDeriv q⟫_ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
    (Ioo (0 : ℝ) (p.1 : ℝ) ×ˢ Ioo (0 : ℝ) (p.2 : ℝ)).indicator
      (fun q : ℝ × ℝ ↦ (((p.1 : ℝ) - q.1) ^ (r₁ - 1) / ((r₁ - 1)! : ℝ)) *
        (((p.2 : ℝ) - q.2) ^ (r₂ - 1) / ((r₂ - 1)! : ℝ)) * u.mixedDeriv q) := by
    filter_upwards [mixedDeriv_tensorProd_ae (kernelElem r₁ 0 1 p.1) (kernelElem r₂ 0 1 p.2),
      ae_fst_unitSq (topDeriv_kernelElem_ae r₁ 0 1 p.1),
      ae_snd_unitSq (topDeriv_kernelElem_ae r₂ 0 1 p.2)] with q hmix h1 h2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hmix, h1, h2]
    by_cases hq1 : q.1 ∈ Ioo (0 : ℝ) (p.1 : ℝ) <;> by_cases hq2 : q.2 ∈ Ioo (0 : ℝ) (p.2 : ℝ) <;>
      simp [Set.mem_prod, hq1, hq2]
  have hm : MeasurableSet (Ioo (0 : ℝ) (p.1 : ℝ) ×ˢ Ioo (0 : ℝ) (p.2 : ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [integral_congr_ae hc, integral_indicator hm, Measure.restrict_restrict hm,
    Set.inter_eq_self_of_subset_left (prod_mono (Ioo_subset_Ioo_right p.1.property.2)
      (Ioo_subset_Ioo_right p.2.property.2))]

/-! #### Slice contractions and injectivity of bivariate point evaluation -/

private lemma measurePreserving_swap_unitSq :
    MeasurePreserving Prod.swap
      ((volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
      ((volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  rw [volume_restrict_unitSq_eq_prod]; exact Measure.measurePreserving_swap

private def swapLp (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
  Lp.compMeasurePreserving Prod.swap measurePreserving_swap_unitSq w

private lemma inner_lpProd_swapLp
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪lpProd g f, swapLp w⟫_ℝ = ⟪lpProd f g, w⟫_ℝ := by
  let μ₂ : Measure (ℝ × ℝ) := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun q : ℝ × ℝ ↦ ⟪lpProd g f q, swapLp w q⟫_ℝ) =ᵐ[μ₂]
      fun q : ℝ × ℝ ↦ (f q.2 * g q.1) * w (Prod.swap q) := by
    filter_upwards [lpProd_coeFn_ae g f,
      Lp.coeFn_compMeasurePreserving w measurePreserving_swap_unitSq] with q hq hs
    dsimp only [swapLp]; rw [RCLike.inner_apply, conj_trivial, hq, hs, Function.comp_apply]; ring
  have h2 : (fun q : ℝ × ℝ ↦ ⟪lpProd f g q, w q⟫_ℝ) =ᵐ[μ₂]
      fun q : ℝ × ℝ ↦ (f q.1 * g q.2) * w q := by
    filter_upwards [lpProd_coeFn_ae f g] with q hq
    rw [RCLike.inner_apply, conj_trivial, hq]; ring
  rw [integral_congr_ae h1, integral_congr_ae h2]
  exact measurePreserving_swap_unitSq.integral_comp'
    (f := MeasurableEquiv.prodComm) (g := fun q : ℝ × ℝ ↦ (f q.1 * g q.2) * w q)

private lemma memLp_contractRight
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (ψ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun s : ℝ ↦ ∫ τ in Ioo (0 : ℝ) 1, ψ τ * w (s, τ)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hw0 : AEStronglyMeasurable (w : ℝ × ℝ → ℝ) (μ₁.prod μ₁) := by
    rw [← volume_restrict_unitSq_eq_prod]; exact Lp.aestronglyMeasurable w
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ∫ τ, ψ τ * w (s, τ) ∂μ₁) μ₁ :=
    ((Lp.aestronglyMeasurable ψ).comp_snd.mul hw0).integral_prod_right'
  rw [memLp_two_iff_integrable_sq hmeas]
  let w₀ : ℝ × ℝ → ℝ := (Lp.aestronglyMeasurable w).mk w
  have hw₀_sm : StronglyMeasurable w₀ := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk
  have hw₀_ae : (w : ℝ × ℝ → ℝ) =ᵐ[μ₁.prod μ₁] w₀ := by
    rw [← volume_restrict_unitSq_eq_prod]; exact (Lp.aestronglyMeasurable w).ae_eq_mk
  have hw₀_sq_int : Integrable (fun q : ℝ × ℝ ↦ (w₀ q) ^ 2) (μ₁.prod μ₁) := by
    have hw_sq : Integrable (fun q : ℝ × ℝ ↦ (w q) ^ 2) (μ₁.prod μ₁) := by
      rw [← volume_restrict_unitSq_eq_prod]; exact (Lp.memLp w).integrable_sq
    exact hw_sq.congr (hw₀_ae.mono fun q hq ↦ by simp [hq])
  refine ((hw₀_sq_int.integral_prod_left).const_mul (‖ψ‖ ^ 2)).mono' (hmeas.pow 2) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hw₀_ae, hw₀_sq_int.prod_right_ae] with s hs_ae hs_sq
  have hs_mem : MemLp (fun τ : ℝ ↦ w₀ (s, τ)) 2 μ₁ :=
    (memLp_two_iff_integrable_sq
      (hw₀_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr
      hs_sq
  have hint_eq : ∫ τ, ψ τ * w (s, τ) ∂μ₁ = ⟪ψ, hs_mem.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs_ae, hs_mem.coeFn_toLp] with τ hτ1 hτ2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hτ1, hτ2]
  have hnorm_sq : ‖hs_mem.toLp _‖ ^ 2 = ∫ τ, (w₀ (s, τ)) ^ 2 ∂μ₁ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs_mem.coeFn_toLp] with τ hτ
    rw [RCLike.inner_apply, conj_trivial, hτ, sq]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hint_eq, ← hnorm_sq, ← mul_pow]
  simpa [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ψ (hs_mem.toLp _)) 2

private def contractRight
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (ψ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_contractRight w ψ).toLp _

private lemma inner_contractRight
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (f ψ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪f, contractRight w ψ⟫_ℝ = ⟪lpProd f ψ, w⟫_ℝ := by
  let μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun s : ℝ ↦ ⟪f s, contractRight w ψ s⟫_ℝ) =ᵐ[μ₁]
      fun s : ℝ ↦ ∫ τ, f s * (ψ τ * w (s, τ)) ∂μ₁ := by
    filter_upwards [(memLp_contractRight w ψ).coeFn_toLp] with s hs
    dsimp only [contractRight]
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hs, ← integral_const_mul]
  have h2_raw : (fun q : ℝ × ℝ ↦ ⟪lpProd f ψ q, w q⟫_ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
      fun q : ℝ × ℝ ↦ f q.1 * (ψ q.2 * w q) := by
    filter_upwards [lpProd_coeFn_ae f ψ] with q hq
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hq, mul_assoc]
  have hint : Integrable (fun q : ℝ × ℝ ↦ f q.1 * (ψ q.2 * w q)) (μ₁.prod μ₁) := by
    have hmul : Integrable (fun q : ℝ × ℝ ↦ f q.1 * (ψ q.2 * w q))
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
      (L2.integrable_inner (lpProd f ψ) w).congr h2_raw
    exact volume_restrict_unitSq_eq_prod ▸ hmul
  rw [integral_congr_ae h1, integral_congr_ae h2_raw]
  have hmeas_eq : ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f q.1 * (ψ q.2 * w q) =
      ∫ q, f q.1 * (ψ q.2 * w q) ∂(μ₁.prod μ₁) := by
    congr 1; exact volume_restrict_unitSq_eq_prod
  rw [hmeas_eq, integral_prod _ hint]

private def contractLeft
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  contractRight (swapLp w) f

private lemma inner_contractLeft
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (f ψ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪ψ, contractLeft w f⟫_ℝ = ⟪lpProd f ψ, w⟫_ℝ := by
  rw [contractLeft, inner_contractRight, inner_lpProd_swapLp]

private lemma eq_zero_of_forall_inner_lpProd_eq_zero
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (hw : ∀ f ψ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)), ⟪lpProd f ψ, w⟫_ℝ = 0) :
    w = 0 := by
  let μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μ₂ : Measure (ℝ × ℝ) := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure μ₂ := by
    dsimp only [μ₂]; rw [volume_restrict_unitSq_eq_prod]; infer_instance
  have hw_int : Integrable (w : ℝ × ℝ → ℝ) μ₂ := (Lp.memLp w).integrable one_le_two
  have hrect : ∀ t₁ t₂ : Set ℝ, MeasurableSet t₁ → MeasurableSet t₂ →
      ∫ q in t₁ ×ˢ t₂, w q ∂μ₂ = 0 := by
    intro t₁ t₂ ht₁ ht₂
    have hmem1 : MemLp (t₁.indicator fun _ : ℝ ↦ (1 : ℝ)) 2 μ₁ :=
      (memLp_const 1).indicator ht₁.nullMeasurableSet
    have hmem2 : MemLp (t₂.indicator fun _ : ℝ ↦ (1 : ℝ)) 2 μ₁ :=
      (memLp_const 1).indicator ht₂.nullMeasurableSet
    let f : Lp ℝ 2 μ₁ := hmem1.toLp _
    let ψ : Lp ℝ 2 μ₁ := hmem2.toLp _
    have h0 := hw f ψ; rw [L2.inner_def] at h0
    have hcongr : (fun q : ℝ × ℝ ↦ ⟪lpProd f ψ q, w q⟫_ℝ) =ᵐ[μ₂]
        (t₁ ×ˢ t₂).indicator (w : ℝ × ℝ → ℝ) := by
      filter_upwards [lpProd_coeFn_ae f ψ, ae_fst_unitSq hmem1.coeFn_toLp,
        ae_snd_unitSq hmem2.coeFn_toLp] with q hq h1 h2
      rw [RCLike.inner_apply, conj_trivial, mul_comm, hq, h1, h2]
      by_cases hq1 : q.1 ∈ t₁ <;> by_cases hq2 : q.2 ∈ t₂ <;> simp [Set.mem_prod, hq1, hq2]
    rwa [integral_congr_ae hcongr, integral_indicator (ht₁.prod ht₂)] at h0
  have huniv : ∫ q, w q ∂μ₂ = 0 := by
    simpa [univ_prod_univ] using hrect univ univ MeasurableSet.univ MeasurableSet.univ
  have hall : ∀ s : Set (ℝ × ℝ), MeasurableSet s → ∫ q in s, w q ∂μ₂ = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic s hs => rcases hs with ⟨t₁, ht₁, t₂, ht₂, rfl⟩; exact hrect t₁ t₂ ht₁ ht₂
    | compl s hs ih =>
      have hadd := integral_add_compl hs hw_int; rwa [ih, zero_add, huniv] at hadd
    | iUnion f hdisj hf ih => rw [integral_iUnion hf hdisj hw_int.integrableOn]; simp [ih]
  apply Lp.ext
  filter_upwards [hw_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs,
    Lp.coeFn_zero ℝ 2 μ₂] with q hq1 hq2
  rw [hq2]; exact hq1

/-- Point evaluation on `[0, 1] × [0, 1]` is injective on `BivariateTaylorSobolevSpace r₁ r₂`
whenever `r₁ > 0` and `r₂ > 0`. -/
theorem coeCLM_biv_injective (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    Function.Injective (ContinuousLinearMap.pi (evalBivCLM r₁ r₂)) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  have heval : ∀ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, evalBivCLM r₁ r₂ p u = 0 :=
    fun p ↦ by simpa using congr_fun hu p
  let sliceX : Icc (0 : ℝ) 1 → TaylorSobolevSpace r₁ 0 1 := fun t ↦
    mkPair
      (WithLp.toLp 2 fun i : Fin r₁ ↦ evalCLM r₂ 0 1 t (leftSlice u i))
      ((∑ j : Fin r₂, ((t : ℝ) ^ (j : ℕ) / ((j : ℕ)! : ℝ)) • u.bottomEdge j) +
        contractRight u.mixedDeriv (kernelElem r₂ 0 1 t).topDeriv)
  have hslice_eval : ∀ (ζ t : Icc (0 : ℝ) 1),
      evalCLM r₁ 0 1 ζ (sliceX t) = evalBivCLM r₁ r₂ (ζ, t) u := by
    intro ζ t
    rw [evalCLM_def, evalBivCLM_def, innerSL_apply_apply, innerSL_apply_apply,
      inner_eq, bivKernelElem_def, bivInner_eq]
    simp only [sliceX, initJet_mkPair, topDeriv_mkPair, initJet_kernelElem, sub_zero,
      cornerJet_tensorProd, bottomEdge_tensorProd, leftEdge_tensorProd, mixedDeriv_tensorProd,
      inner_add_right, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
      inner_contractRight]
    have hleft : ∀ i : Fin r₁,
        evalCLM r₂ 0 1 t (leftSlice u i) =
          (∑ j : Fin r₂, ((t : ℝ) ^ (j : ℕ) / ((j : ℕ)! : ℝ)) * u.cornerJet (i, j)) +
            ⟪(kernelElem r₂ 0 1 t).topDeriv, u.leftEdge i⟫_ℝ := fun i ↦ by
      rw [evalCLM_def, innerSL_apply_apply, inner_eq]; simp [initJet_kernelElem]
    simp_rw [hleft, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hmul : (∑ i : Fin r₁, ∑ j : Fin r₂,
        ((ζ : ℝ) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) *
          (((t : ℝ) ^ (j : ℕ) / ((j : ℕ)! : ℝ)) * u.cornerJet (i, j))) =
        ∑ i : Fin r₁, ∑ j : Fin r₂,
          ((ζ : ℝ) ^ (i : ℕ) / ((i : ℕ)! : ℝ)) *
            ((t : ℝ) ^ (j : ℕ) / ((j : ℕ)! : ℝ)) * u.cornerJet (i, j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]; ring
  have hslice_zero : ∀ t : Icc (0 : ℝ) 1, sliceX t = 0 := fun t ↦
    coeCLM_injective r₁ 0 1 (by ext ζ; simpa [hslice_eval ζ t] using heval (ζ, t))
  have hleft_zero : ∀ i : Fin r₁, leftSlice u i = 0 := fun i ↦
    coeCLM_injective r₂ 0 1 (by
      ext t
      simpa [sliceX] using congr_arg (fun v : TaylorSobolevSpace r₁ 0 1 ↦ v.initJet i)
        (hslice_zero t))
  have hcorner : u.cornerJet = 0 := by
    ext ⟨i, j⟩
    simpa using congr_arg (fun v : TaylorSobolevSpace r₂ 0 1 ↦ v.initJet j) (hleft_zero i)
  have hleft : u.leftEdge = 0 := PiLp.ext fun i ↦ by
    simpa using congr_arg (fun v : TaylorSobolevSpace r₂ 0 1 ↦ v.topDeriv) (hleft_zero i)
  have htest_zero : ∀ f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      mkPair (WithLp.toLp 2 fun j : Fin r₂ ↦ ⟪f, u.bottomEdge j⟫_ℝ)
        (contractLeft u.mixedDeriv f) = 0 := fun f ↦
    coeCLM_injective r₂ 0 1 (by
      ext t
      have htop0 := congr_arg (fun v : TaylorSobolevSpace r₁ 0 1 ↦ ⟪f, v.topDeriv⟫_ℝ)
        (hslice_zero t)
      simp only [sliceX, topDeriv_mkPair, topDeriv_zero, inner_zero_right, inner_add_right,
        inner_sum, inner_smul_right, inner_contractRight] at htop0
      simp only [ContinuousLinearMap.pi_apply, map_zero]
      rw [evalCLM_def, innerSL_apply_apply, inner_eq]
      simpa [initJet_kernelElem, inner_contractLeft] using htop0)
  have hbottom : u.bottomEdge = 0 := PiLp.ext fun j ↦ by
    have h0 := congr_arg (fun v : TaylorSobolevSpace r₂ 0 1 ↦ v.initJet j)
      (htest_zero (u.bottomEdge j))
    simpa only [initJet_mkPair, initJet_zero, PiLp.zero_apply, inner_self_eq_zero] using h0
  have hmixed : u.mixedDeriv = 0 := eq_zero_of_forall_inner_lpProd_eq_zero u.mixedDeriv fun f ψ ↦ by
    rw [← inner_contractLeft]
    have h0 := congr_arg (fun v : TaylorSobolevSpace r₂ 0 1 ↦ v.topDeriv) (htest_zero f)
    simp only [topDeriv_mkPair, topDeriv_zero] at h0
    rw [h0, inner_zero_right]
  exact ext_biv_components hcorner hbottom hleft hmixed

/-- Canonical `RKHS` instance on `BivariateTaylorSobolevSpace r₁ r₂` over `[0, 1] × [0, 1]`
whenever `r₁ > 0` and `r₂ > 0`. -/
instance instBivRKHS (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    RKHS ℝ (BivariateTaylorSobolevSpace r₁ r₂) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ℝ where
  coeCLM := ContinuousLinearMap.pi (evalBivCLM r₁ r₂)
  coeCLM_injective := coeCLM_biv_injective r₁ r₂

/-- Point evaluation in the bivariate `RKHS` instance agrees with `evalBivCLM`. -/
theorem coe_biv_eq_evalBivCLM (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (u : BivariateTaylorSobolevSpace r₁ r₂) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    u p = evalBivCLM r₁ r₂ p u := by rfl

/-- The scalar reproducing kernel vector `RKHS.scalarKer (BivariateTaylorSobolevSpace r₁ r₂) p`
equals `bivKernelElem r₁ r₂ p`. -/
@[simp, grind =] theorem scalarKer_biv_eq (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    RKHS.scalarKer (BivariateTaylorSobolevSpace r₁ r₂) p = bivKernelElem r₁ r₂ p := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [RKHS.inner_scalarKer_left, coe_biv_eq_evalBivCLM, evalBivCLM_def, innerSL_apply_apply]

/-- Pointwise evaluation of an elementary tensor product `(tensorProd f g) p = f p.1 * g p.2`. -/
@[simp, grind =] theorem tensorProd_apply (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (f : TaylorSobolevSpace r₁ 0 1) (g : TaylorSobolevSpace r₂ 0 1)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    (tensorProd f g) p = f p.1 * g p.2 :=
  evalBivCLM_tensorProd r₁ r₂ p f g

/-- Product kernel formula `K_{(ζ, t)}(s, τ) = K_ζ^{r₁}(s) * K_t^{r₂}(τ)`. -/
theorem scalarKer_biv_apply (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    RKHS.scalarKer (BivariateTaylorSobolevSpace r₁ r₂) p q =
      RKHS.scalarKer (TaylorSobolevSpace r₁ 0 1) p.1 q.1 *
        RKHS.scalarKer (TaylorSobolevSpace r₂ 0 1) p.2 q.2 := by
  rw [scalarKer_biv_eq, bivKernelElem_def, tensorProd_apply, scalarKer_eq, scalarKer_eq]

/-- The `0`-th bottom-edge slice evaluates `u` along the bottom boundary `t = 0`. -/
theorem bottomSlice_zero_apply (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (u : BivariateTaylorSobolevSpace r₁ r₂) (ζ : Icc (0 : ℝ) 1) :
    (bottomSlice u ⟨0, Nat.pos_of_ne_zero (NeZero.ne r₂)⟩) ζ =
      u (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
  have hr₂ : 0 < r₂ := Nat.pos_of_ne_zero (NeZero.ne r₂)
  rw [coe_eq_evalCLM, coe_biv_eq_evalBivCLM, evalCLM_def, evalBivCLM_def,
    innerSL_apply_apply, innerSL_apply_apply, bivKernelElem_def,
    ← constOne_eq_kernelElem_left r₂ 0 1, bivInner_eq, inner_eq]
  simp only [initJet_bottomSlice, topDeriv_bottomSlice, cornerJet_tensorProd,
    bottomEdge_tensorProd, leftEdge_tensorProd, mixedDeriv_tensorProd, initJet_constOne,
    topDeriv_constOne, smul_zero, lpProd_zero_right, inner_zero_left, Finset.sum_const_zero,
    add_zero]
  have h1 : ∀ i : Fin r₁, (∑ j : Fin r₂,
      (kernelElem r₁ 0 1 ζ).initJet i * (if (j : ℕ) = 0 then (1 : ℝ) else 0) *
        u.cornerJet (i, j)) =
      (kernelElem r₁ 0 1 ζ).initJet i * u.cornerJet (i, ⟨0, hr₂⟩) := fun i ↦ by
    rw [Finset.sum_eq_single ⟨0, hr₂⟩]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h0 ↦ hj (Fin.ext h0)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ j : Fin r₂,
      ⟪(if (j : ℕ) = 0 then (1 : ℝ) else 0) • (kernelElem r₁ 0 1 ζ).topDeriv,
        u.bottomEdge j⟫_ℝ) =
      ⟪(kernelElem r₁ 0 1 ζ).topDeriv, u.bottomEdge ⟨0, hr₂⟩⟫_ℝ := by
    rw [Finset.sum_eq_single ⟨0, hr₂⟩]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h0 ↦ hj (Fin.ext h0)]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, h2]

/-- The `0`-th left-edge slice evaluates `u` along the left boundary `ζ = 0`. -/
theorem leftSlice_zero_apply (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (u : BivariateTaylorSobolevSpace r₁ r₂) (t : Icc (0 : ℝ) 1) :
    (leftSlice u ⟨0, Nat.pos_of_ne_zero (NeZero.ne r₁)⟩) t =
      u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) := by
  have hr₁ : 0 < r₁ := Nat.pos_of_ne_zero (NeZero.ne r₁)
  rw [coe_eq_evalCLM, coe_biv_eq_evalBivCLM, evalCLM_def, evalBivCLM_def,
    innerSL_apply_apply, innerSL_apply_apply, bivKernelElem_def,
    ← constOne_eq_kernelElem_left r₁ 0 1, bivInner_eq, inner_eq]
  simp only [initJet_leftSlice, topDeriv_leftSlice, cornerJet_tensorProd,
    bottomEdge_tensorProd, leftEdge_tensorProd, mixedDeriv_tensorProd, initJet_constOne,
    topDeriv_constOne, smul_zero, lpProd_zero_left, inner_zero_left, Finset.sum_const_zero,
    add_zero]
  have h1 : (∑ i : Fin r₁, ∑ j : Fin r₂,
      (if (i : ℕ) = 0 then (1 : ℝ) else 0) * (kernelElem r₂ 0 1 t).initJet j *
        u.cornerJet (i, j)) =
      ∑ j : Fin r₂, (kernelElem r₂ 0 1 t).initJet j * u.cornerJet (⟨0, hr₁⟩, j) := by
    rw [Finset.sum_eq_single ⟨0, hr₁⟩]
    · simp
    · intro i _ hi; simp [show (i : ℕ) ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ i : Fin r₁,
      ⟪(if (i : ℕ) = 0 then (1 : ℝ) else 0) • (kernelElem r₂ 0 1 t).topDeriv,
        u.leftEdge i⟫_ℝ) =
      ⟪(kernelElem r₂ 0 1 t).topDeriv, u.leftEdge ⟨0, hr₁⟩⟫_ℝ := by
    rw [Finset.sum_eq_single ⟨0, hr₁⟩]
    · simp
    · intro i _ hi; simp [show (i : ℕ) ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

/-- Continuity of the bivariate Peano kernel map `p ↦ bivKernelElem r₁ r₂ p` on `[0, 1]²`. -/
theorem continuous_bivKernelElem (r₁ r₂ : ℕ) : Continuous (bivKernelElem r₁ r₂) :=
  continuous_tensorProd.comp
    ((continuous_kernelElem r₁ 0 1).prodMap (continuous_kernelElem r₂ 0 1))

/-- Continuity of `RKHS.kerFun (BivariateTaylorSobolevSpace r₁ r₂)`. -/
theorem continuous_kerFun_biv (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    Continuous (RKHS.kerFun (BivariateTaylorSobolevSpace r₁ r₂)) := by
  have heq : RKHS.kerFun (BivariateTaylorSobolevSpace r₁ r₂) =
      fun p ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (bivKernelElem r₁ r₂ p) := by
    funext p; apply ContinuousLinearMap.ext_ring
    change RKHS.kerFun (BivariateTaylorSobolevSpace r₁ r₂) p 1 = (1 : ℝ) • bivKernelElem r₁ r₂ p
    rw [one_smul, ← RKHS.scalarKer_def, scalarKer_biv_eq]
  rw [heq]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (BivariateTaylorSobolevSpace r₁ r₂)
    (ContinuousLinearMap.id ℝ ℝ)).continuous.comp (continuous_bivKernelElem r₁ r₂)

/-- Every element of `BivariateTaylorSobolevSpace r₁ r₂` is continuous on `[0, 1]²`. -/
theorem continuous_coe_biv (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (u : BivariateTaylorSobolevSpace r₁ r₂) :
    Continuous (u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) :=
  RKHS.continuous_of_continuous_kernel
    ((RKHS.continuous_kernel_iff_continuous_kerFun (BivariateTaylorSobolevSpace r₁ r₂)).mpr
      (continuous_kerFun_biv r₁ r₂)) u

/-- Norm convergence in `BivariateTaylorSobolevSpace r₁ r₂` implies uniform convergence on
`[0, 1] × [0, 1]`. -/
theorem tendstoUniformly_of_tendsto_biv (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    {ι : Type*} {l : Filter ι} {F : ι → BivariateTaylorSobolevSpace r₁ r₂}
    {f : BivariateTaylorSobolevSpace r₁ r₂} (h : Tendsto F l (𝓝 f)) :
    TendstoUniformly (fun n ↦ ⇑(F n)) (⇑f) l := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kerFun_biv r₁ r₂).continuousOn
  exact RKHS.tendstoUniformly_of_norm_kerFun_le (fun p ↦ hC p (mem_univ p)) h

/-- `BivariateTaylorSobolevSpace r₁ r₂` is nontrivial whenever `r₁ > 0` and `r₂ > 0`. -/
instance instNontrivialBiv (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    Nontrivial (BivariateTaylorSobolevSpace r₁ r₂) := by
  refine ⟨⟨tensorProd (constOne r₁ 0 1) (constOne r₂ 0 1), 0, fun h ↦ ?_⟩⟩
  have h0 := congr_arg
    (fun u : BivariateTaylorSobolevSpace r₁ r₂ ↦
      u.cornerJet (⟨0, Nat.pos_of_ne_zero (NeZero.ne r₁)⟩,
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne r₂)⟩)) h
  simp at h0

end BivPeanoRKHS

/-! ### Unit-square `(1, 1)` and `(3, 2)` spaces and homogeneous Dirichlet subspace -/

section UnitSquareSpaces

/-- Closed-form reproducing kernel of `BivariateTaylorSobolevSpace 1 1`. -/
theorem scalarKer_biv11_apply (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    RKHS.scalarKer (BivariateTaylorSobolevSpace 1 1) p q =
      unitKernel1 p.1 q.1 * unitKernel1 p.2 q.2 := by
  rw [scalarKer_biv_apply, scalarKer_unit1_apply, scalarKer_unit1_apply]

/-- Explicit inner product formula on `BivariateTaylorSobolevSpace 1 1`. -/
theorem inner_biv11_eq (u v : BivariateTaylorSobolevSpace 1 1) :
    ⟪u, v⟫_ℝ =
      ⟪bottomSlice u 0, bottomSlice v 0⟫_ℝ +
        ⟪u.leftEdge 0, v.leftEdge 0⟫_ℝ + ⟪u.mixedDeriv, v.mixedDeriv⟫_ℝ := by
  rw [bivInner_eq_sum_edges, Fin.sum_univ_one, Fin.sum_univ_one]

/-- Explicit inner product formula on `BivariateTaylorSobolevSpace 3 2`. -/
theorem inner_biv32_eq (u v : BivariateTaylorSobolevSpace 3 2) :
    ⟪u, v⟫_ℝ =
      (⟪bottomSlice u 0, bottomSlice v 0⟫_ℝ + ⟪bottomSlice u 1, bottomSlice v 1⟫_ℝ) +
        (⟪u.leftEdge 0, v.leftEdge 0⟫_ℝ + ⟪u.leftEdge 1, v.leftEdge 1⟫_ℝ +
          ⟪u.leftEdge 2, v.leftEdge 2⟫_ℝ) + ⟪u.mixedDeriv, v.mixedDeriv⟫_ℝ := by
  rw [bivInner_eq_sum_edges, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The closed homogeneous boundary subspace
`{u ∈ W₂^{(3, 2)}([0, 1]²) | ∀ t, u(0, t) = u(1, t) = 0 ∧ ∀ ζ, u(ζ, 0) = 0}`. -/
def bivDirichletSubmodule32 : Submodule ℝ (BivariateTaylorSobolevSpace 3 2) :=
  (⨅ t : Icc (0 : ℝ) 1,
      LinearMap.ker (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
        (⟨0, left_mem_Icc.mpr zero_le_one⟩, t)).toLinearMap) ⊓
  (⨅ t : Icc (0 : ℝ) 1,
      LinearMap.ker (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
        (⟨1, right_mem_Icc.mpr zero_le_one⟩, t)).toLinearMap) ⊓
  (⨅ ζ : Icc (0 : ℝ) 1,
      LinearMap.ker (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
        (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩)).toLinearMap)

/-- Definitional equation for `bivDirichletSubmodule32`. -/
theorem bivDirichletSubmodule32_def :
    bivDirichletSubmodule32 =
      (⨅ t : Icc (0 : ℝ) 1,
          LinearMap.ker (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
            (⟨0, left_mem_Icc.mpr zero_le_one⟩, t)).toLinearMap) ⊓
      (⨅ t : Icc (0 : ℝ) 1,
          LinearMap.ker (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
            (⟨1, right_mem_Icc.mpr zero_le_one⟩, t)).toLinearMap) ⊓
      (⨅ ζ : Icc (0 : ℝ) 1,
          LinearMap.ker (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
            (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩)).toLinearMap) := by rfl

@[simp, grind =] theorem mem_bivDirichletSubmodule32_iff {u : BivariateTaylorSobolevSpace 3 2} :
    u ∈ bivDirichletSubmodule32 ↔
      (∀ t : Icc (0 : ℝ) 1, u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = 0) ∧
      (∀ t : Icc (0 : ℝ) 1, u (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = 0) ∧
      (∀ ζ : Icc (0 : ℝ) 1, u (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0) := by
  simp [bivDirichletSubmodule32, Submodule.mem_iInf, and_assoc]

/-- `bivDirichletSubmodule32` is closed in `BivariateTaylorSobolevSpace 3 2`. -/
theorem isClosed_bivDirichletSubmodule32 :
    IsClosed (bivDirichletSubmodule32 : Set (BivariateTaylorSobolevSpace 3 2)) := by
  rw [bivDirichletSubmodule32_def]
  refine ((?_: IsClosed _).inter ?_).inter ?_ <;> rw [Submodule.coe_iInf]
  · exact isClosed_iInter fun t ↦
      (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
        (⟨0, left_mem_Icc.mpr zero_le_one⟩, t)).isClosed_ker
  · exact isClosed_iInter fun t ↦
      (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
        (⟨1, right_mem_Icc.mpr zero_le_one⟩, t)).isClosed_ker
  · exact isClosed_iInter fun ζ ↦
      (RKHS.eval (BivariateTaylorSobolevSpace 3 2)
        (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩)).isClosed_ker

/-- `bivDirichletSubmodule32` is a complete Hilbert subspace of
`BivariateTaylorSobolevSpace 3 2`. -/
instance instCompleteSpaceBivDirichletSubmodule32 : CompleteSpace bivDirichletSubmodule32 :=
  isClosed_bivDirichletSubmodule32.completeSpace_coe

/-- Elementary tensor products from `dirichletSubmodule3` and `zeroLeftSubmodule2` belong to
`bivDirichletSubmodule32`. -/
theorem tensorProd_mem_bivDirichletSubmodule32 {f : TaylorSobolevSpace 3 0 1}
    {g : TaylorSobolevSpace 2 0 1}
    (hf : f ∈ dirichletSubmodule3) (hg : g ∈ zeroLeftSubmodule2) :
    tensorProd f g ∈ bivDirichletSubmodule32 := by
  obtain ⟨hf0, hf1⟩ := mem_dirichletSubmodule3_iff.mp hf
  have hg0 := mem_zeroLeftSubmodule2_iff.mp hg
  rw [mem_bivDirichletSubmodule32_iff]
  exact ⟨fun t ↦ by simp only [tensorProd_apply, hf0, zero_mul],
    fun t ↦ by simp only [tensorProd_apply, hf1, zero_mul],
    fun ζ ↦ by simp only [tensorProd_apply, hg0, mul_zero]⟩

private lemma scalarKer_sub_mem_span_of_eq_orthogonal {r : ℕ} [NeZero r]
    {A : Set (TaylorSobolevSpace r 0 1)} (hAfin : A.Finite)
    {M : Submodule ℝ (TaylorSobolevSpace r 0 1)} [CompleteSpace M]
    (hM : M = (Submodule.span ℝ A)ᗮ) (z : Icc (0 : ℝ) 1) :
    (RKHS.scalarKer M z : TaylorSobolevSpace r 0 1) - kernelElem r 0 1 z ∈
      Submodule.span ℝ A := by
  have : Module.Finite ℝ (Submodule.span ℝ A) := Module.Finite.span_of_finite ℝ hAfin
  have : CompleteSpace (Submodule.span ℝ A) := FiniteDimensional.completeSpace ℝ _
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ A), ← hM, Submodule.mem_orthogonal]
  intro u hu
  rw [inner_sub_right, real_inner_comm (RKHS.scalarKer M z : TaylorSobolevSpace r 0 1) u,
    real_inner_comm (kernelElem r 0 1 z) u, ← scalarKer_eq, RKHS.inner_scalarKer_left]
  have hproj : ⟪(RKHS.scalarKer M z : TaylorSobolevSpace r 0 1), u⟫_ℝ = u z := by
    change ⟪RKHS.scalarKer M z, (⟨u, hu⟩ : M)⟫_ℝ = (⟨u, hu⟩ : M) z
    exact RKHS.inner_scalarKer_left z (⟨u, hu⟩ : M)
  rw [hproj, sub_self]

/-- The reproducing kernel vector of `bivDirichletSubmodule32` at `(z, w)` is the tensor product
of the one-dimensional boundary reproducing kernels at `z` and `w`. -/
theorem scalarKer_bivDirichletSubmodule32_eq (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    RKHS.scalarKer bivDirichletSubmodule32 p =
      ⟨tensorProd
          (RKHS.scalarKer dirichletSubmodule3 p.1 : TaylorSobolevSpace 3 0 1)
          (RKHS.scalarKer zeroLeftSubmodule2 p.2 : TaylorSobolevSpace 2 0 1),
        tensorProd_mem_bivDirichletSubmodule32
          (RKHS.scalarKer dirichletSubmodule3 p.1).property
          (RKHS.scalarKer zeroLeftSubmodule2 p.2).property⟩ := by
  let x0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hdir_orth : dirichletSubmodule3 =
      (Submodule.span ℝ ({kernelElem 3 0 1 x0, kernelElem 3 0 1 x1} :
        Set (TaylorSobolevSpace 3 0 1)))ᗮ := by
    ext u
    rw [mem_dirichletSubmodule3_iff, Submodule.mem_orthogonal]
    refine ⟨fun ⟨hu0, hu1⟩ v hv ↦ Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, conj_trivial, hx, mul_zero]) hv, fun hu ↦ ⟨?_, ?_⟩⟩
    · rintro w (rfl | rfl)
      · rw [← scalarKer_eq, RKHS.inner_scalarKer_left]; exact hu0
      · rw [← scalarKer_eq, RKHS.inner_scalarKer_left]; exact hu1
    · rw [← RKHS.inner_scalarKer_left, scalarKer_eq]
      exact hu _ (Submodule.subset_span (Set.mem_insert _ _))
    · rw [← RKHS.inner_scalarKer_left, scalarKer_eq]
      exact hu _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hzl_orth : zeroLeftSubmodule2 =
      (Submodule.span ℝ ({kernelElem 2 0 1 x0} : Set (TaylorSobolevSpace 2 0 1)))ᗮ := by
    ext u
    rw [mem_zeroLeftSubmodule2_iff, Submodule.mem_orthogonal]
    refine ⟨fun hu0 v hv ↦ ?_, fun hu ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [inner_smul_left, conj_trivial, ← scalarKer_eq, RKHS.inner_scalarKer_left, hu0, mul_zero]
    · rw [← RKHS.inner_scalarKer_left, scalarKer_eq]
      exact hu _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (scalarKer_sub_mem_span_of_eq_orthogonal (Set.toFinite _) hdir_orth p.1)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (scalarKer_sub_mem_span_of_eq_orthogonal (Set.toFinite _) hzl_orth p.2)
  have hk3 : (RKHS.scalarKer dirichletSubmodule3 p.1 : TaylorSobolevSpace 3 0 1) =
      kernelElem 3 0 1 p.1 + a • kernelElem 3 0 1 x0 + b • kernelElem 3 0 1 x1 := by
    rw [add_assoc, hab]; abel
  have hk2 : (RKHS.scalarKer zeroLeftSubmodule2 p.2 : TaylorSobolevSpace 2 0 1) =
      kernelElem 2 0 1 p.2 + c • kernelElem 2 0 1 x0 := by rw [hc]; abel
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [RKHS.inner_scalarKer_left]
  change (u : BivariateTaylorSobolevSpace 3 2) p =
    ⟪tensorProd
      (RKHS.scalarKer dirichletSubmodule3 p.1 : TaylorSobolevSpace 3 0 1)
      (RKHS.scalarKer zeroLeftSubmodule2 p.2 : TaylorSobolevSpace 2 0 1),
      (u : BivariateTaylorSobolevSpace 3 2)⟫_ℝ
  obtain ⟨hu0, hu1, hub⟩ := mem_bivDirichletSubmodule32_iff.mp u.property
  have hker : ∀ (q1 q2 : Icc (0 : ℝ) 1),
      ⟪tensorProd (kernelElem 3 0 1 q1) (kernelElem 2 0 1 q2),
        (u : BivariateTaylorSobolevSpace 3 2)⟫_ℝ =
        (u : BivariateTaylorSobolevSpace 3 2) (q1, q2) := fun q1 q2 ↦ by
    rw [← bivKernelElem_def 3 2 (q1, q2), ← scalarKer_biv_eq, RKHS.inner_scalarKer_left]
  rw [hk3, hk2]
  simp only [tensorProd_add_left, tensorProd_add_right, tensorProd_smul_left,
    tensorProd_smul_right, inner_add_left, inner_smul_left, conj_trivial, hker,
    x0, x1, hu0, hu1, hub, mul_zero, add_zero]

/-- Closed-form reproducing kernel of `bivDirichletSubmodule32`:
`K_{(z, w)}(ζ, t) = unitKernel3 z ζ * unitKernel2 w t`. -/
theorem scalarKer_bivDirichletSubmodule32_apply (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    RKHS.scalarKer bivDirichletSubmodule32 p q =
      unitKernel3 p.1 q.1 * unitKernel2 p.2 q.2 := by
  rw [scalarKer_bivDirichletSubmodule32_eq]
  change (tensorProd
      (RKHS.scalarKer dirichletSubmodule3 p.1 : TaylorSobolevSpace 3 0 1)
      (RKHS.scalarKer zeroLeftSubmodule2 p.2 : TaylorSobolevSpace 2 0 1)) q = _
  rw [tensorProd_apply]
  change (RKHS.scalarKer dirichletSubmodule3 p.1) q.1 *
    (RKHS.scalarKer zeroLeftSubmodule2 p.2) q.2 = _
  rw [scalarKer_dirichletSubmodule3_apply, scalarKer_zeroLeftSubmodule2_apply]

/-- Continuity of `RKHS.kerFun bivDirichletSubmodule32`. -/
theorem continuous_kerFun_bivDirichletSubmodule32 :
    Continuous (RKHS.kerFun bivDirichletSubmodule32) := by
  have heq : RKHS.kerFun bivDirichletSubmodule32 =
      fun p ↦ bivDirichletSubmodule32.orthogonalProjectionOnto.comp
        (RKHS.kerFun (BivariateTaylorSobolevSpace 3 2) p) := by
    ext p; rw [RKHS.kerFun_submodule]
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ ℝ (BivariateTaylorSobolevSpace 3 2)
    bivDirichletSubmodule32) bivDirichletSubmodule32.orthogonalProjectionOnto).continuous.comp
    (continuous_kerFun_biv 3 2)

/-- Every element of `bivDirichletSubmodule32` defines a continuous function on `[0, 1]²`. -/
theorem continuous_coe_bivDirichletSubmodule32 (u : bivDirichletSubmodule32) :
    Continuous (u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) :=
  continuous_coe_biv 3 2 (u : BivariateTaylorSobolevSpace 3 2)

/-- Norm convergence in `bivDirichletSubmodule32` implies uniform convergence on `[0, 1]²`. -/
theorem tendstoUniformly_of_tendsto_bivDirichletSubmodule32
    {ι : Type*} {l : Filter ι} {F : ι → bivDirichletSubmodule32}
    {f : bivDirichletSubmodule32} (h : Tendsto F l (𝓝 f)) :
    TendstoUniformly (fun n ↦ ⇑(F n)) (⇑f) l := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    continuous_kerFun_bivDirichletSubmodule32.continuousOn
  exact RKHS.tendstoUniformly_of_norm_kerFun_le (fun p ↦ hC p (mem_univ p)) h

/-- `bivDirichletSubmodule32` is nontrivial (witnessed by a nonzero elementary tensor product). -/
instance instNontrivialBivDirichletSubmodule32 : Nontrivial bivDirichletSubmodule32 := by
  obtain ⟨f, hf⟩ := exists_ne (0 : dirichletSubmodule3)
  obtain ⟨g, hg⟩ := exists_ne (0 : zeroLeftSubmodule2)
  refine ⟨⟨⟨tensorProd (f : TaylorSobolevSpace 3 0 1) (g : TaylorSobolevSpace 2 0 1),
    tensorProd_mem_bivDirichletSubmodule32 f.property g.property⟩, 0, fun h ↦ ?_⟩⟩
  have hval : tensorProd (f : TaylorSobolevSpace 3 0 1) (g : TaylorSobolevSpace 2 0 1) = 0 :=
    congr_arg Subtype.val h
  have hnorm : ‖(f : TaylorSobolevSpace 3 0 1)‖ * ‖(g : TaylorSobolevSpace 2 0 1)‖ = 0 := by
    rw [← norm_tensorProd, hval, norm_zero]
  rcases mul_eq_zero.mp hnorm with hf0 | hg0
  · exact hf (Subtype.ext (norm_eq_zero.mp hf0))
  · exact hg (Subtype.ext (norm_eq_zero.mp hg0))

/-- The constant-one function on `[0, 1]²` does not belong to `bivDirichletSubmodule32`. -/
theorem not_mem_bivDirichletSubmodule32_constOne :
    tensorProd (constOne 3 0 1) (constOne 2 0 1) ∉ bivDirichletSubmodule32 := by
  intro hmem
  have h0 := (mem_bivDirichletSubmodule32_iff.mp hmem).1 ⟨0, left_mem_Icc.mpr zero_le_one⟩
  simp at h0

/-- The homogeneous product kernel `unitKernel3 p.1 q.1 * unitKernel2 p.2 q.2` does not reproduce
on unconstrained `BivariateTaylorSobolevSpace 3 2`. -/
theorem not_reproducing_bivDirichlet32_unconstrained (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    unitKernel3 p.1 0 * unitKernel2 p.2 0 ≠
        RKHS.scalarKer (BivariateTaylorSobolevSpace 3 2) p
          (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∧
      ⟪(RKHS.scalarKer bivDirichletSubmodule32 p : BivariateTaylorSobolevSpace 3 2),
        tensorProd (constOne 3 0 1) (constOne 2 0 1)⟫_ℝ ≠
        (tensorProd (constOne 3 0 1) (constOne 2 0 1)) p := by
  have hk0 : unitKernel3 p.1 0 * unitKernel2 p.2 0 = 0 := by
    rw [unitKernel3_def, unitKernel2_def]; simp [p.1.property.1, p.2.property.1]
  have hfull : RKHS.scalarKer (BivariateTaylorSobolevSpace 3 2) p
      (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 1 := by
    rw [scalarKer_biv_apply]
    have h1 : RKHS.scalarKer (TaylorSobolevSpace 3 0 1) p.1
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 := by
      rw [← RKHS.inner_scalarKer_left, scalarKer_eq, ← constOne_eq_kernelElem_left 3 0 1,
        real_inner_comm, RKHS.inner_scalarKer_left, constOne_apply]
    have h2 : RKHS.scalarKer (TaylorSobolevSpace 2 0 1) p.2
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 := by
      rw [← RKHS.inner_scalarKer_left, scalarKer_eq, ← constOne_eq_kernelElem_left 2 0 1,
        real_inner_comm, RKHS.inner_scalarKer_left, constOne_apply]
    rw [h1, h2, mul_one]
  have hinner :
      ⟪(RKHS.scalarKer bivDirichletSubmodule32 p : BivariateTaylorSobolevSpace 3 2),
        tensorProd (constOne 3 0 1) (constOne 2 0 1)⟫_ℝ = 0 := by
    rw [constOne_eq_kernelElem_left 3 0 1, constOne_eq_kernelElem_left 2 0 1,
      ← bivKernelElem_def 3 2 (⟨0, left_mem_Icc.mpr zero_le_one⟩,
        ⟨0, left_mem_Icc.mpr zero_le_one⟩),
      real_inner_comm, ← scalarKer_biv_eq, RKHS.inner_scalarKer_left]
    exact (mem_bivDirichletSubmodule32_iff.mp
      (RKHS.scalarKer bivDirichletSubmodule32 p).property).1
      ⟨0, left_mem_Icc.mpr zero_le_one⟩
  rw [hk0, hfull, hinner, tensorProd_apply, constOne_apply, constOne_apply, mul_one]
  exact ⟨zero_ne_one, zero_ne_one⟩

end UnitSquareSpaces

end TaylorSobolev
