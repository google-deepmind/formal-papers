/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate

/-!
# Zariski Topology on General Linear Groups and Rank-One Minimal Parabolics

Affine Zariski topology on $\mathrm{GL}_n(K)$ over a field $K$, Zariski irreducibility of
linear-subspace intersections over infinite fields, and rank-one minimal parabolic subgroups
$P_k \le \mathrm{GL}_n(K)$ with block-$2\times 2$ Levi projections.

## Main declarations

* `Matrix.GeneralLinearGroup.glZariskiTopology`, `glLeftMulHomeomorph`, `glRightMulHomeomorph`,
  `glInvHomeomorph`, `isIrreducible_glSubspace`, `irreducibleSpace_glZariski`,
  `isIrreducible_upperTriangularGroup`, `isIrreducible_conj_subgroup`.
* `Matrix.GeneralLinearGroup.blockIndex`, `minimalParabolic`, `mem_minimalParabolic_iff`,
  `upperTriangularGroup_le_minimalParabolic`, `permutationGL_swap_mem_minimalParabolic`,
  `isIrreducible_minimalParabolic`, `minimalParabolicToGL2`, `gl2ToMinimalParabolic`,
  `minimalParabolicToGL2_mem_gl2Borel_iff`.
* Witnesses: `exists_isIrreducible_glTwo_rat`, `minimalParabolic_finTwo_eq_top`.

## References

* Mark Colarusso, Sam Evens, *Orbits on a product of two flags and a line and the Bruhat Order,
  I*, arXiv:2502.10912 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Matrix

namespace Matrix.GeneralLinearGroup

section GLZariski

/-- The affine Zariski topology on $\mathrm{GL}_n(K)$, induced along $g \mapsto (g_{i, j})$ from
`AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)`. Intentionally non-instance. -/
@[instance_reducible]
noncomputable def glZariskiTopology (n : ℕ) (K : Type*) [Field K] :
    TopologicalSpace (GL (Fin n) K) :=
  TopologicalSpace.induced (fun (g : GL (Fin n) K) (p : Fin n × Fin n) ↦
      (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
    (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n))

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.glZariskiTopology`. -/
theorem glZariskiTopology_def (n : ℕ) (K : Type*) [Field K] :
    glZariskiTopology n K = TopologicalSpace.induced (fun (g : GL (Fin n) K) (p : Fin n × Fin n) ↦
        (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
      (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)) := by rfl

private def glCoordMap (n : ℕ) (K : Type*) [Field K] (g : GL (Fin n) K) : Fin n × Fin n → K :=
  fun p ↦ (g : Matrix (Fin n) (Fin n) K) p.1 p.2

private noncomputable def detPoly (n : ℕ) (K : Type*) [Field K] : MvPolynomial (Fin n × Fin n) K :=
  (Matrix.of fun i j : Fin n ↦ (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) K)).det

variable {n : ℕ} {K : Type*} [Field K]

private lemma aeval_detPoly (x : Fin n × Fin n → K) :
    MvPolynomial.aeval x (detPoly n K) = (Matrix.of fun i j ↦ x (i, j)).det := by
  dsimp only [detPoly]; change (MvPolynomial.aeval x).toRingHom _ = _
  rw [RingHom.map_det]; congr 1; ext i j; simp

private lemma range_glCoordMap_eq_compl_zeroLocus :
    Set.range (glCoordMap n K) = (MvPolynomial.zeroLocus K (Ideal.span {detPoly n K}))ᶜ := by
  ext x; simp only [Set.mem_range, Set.mem_compl_iff, MvPolynomial.mem_zeroLocus_iff,
    Ideal.mem_span_singleton]; constructor
  · rintro ⟨g, rfl⟩ h; have h0 := h (detPoly n K) (dvd_refl _)
    rw [aeval_detPoly] at h0; exact g.det_ne_zero h0
  · intro h; have hdet : (Matrix.of fun i j ↦ x (i, j)).det ≠ 0 := fun h0 ↦ h fun p ⟨c, hp⟩ ↦ by
      rw [hp, map_mul, aeval_detPoly, h0, zero_mul]
    exact ⟨mkOfDetNeZero (Matrix.of fun i j ↦ x (i, j)) hdet, funext fun ⟨_, _⟩ ↦ rfl⟩

private lemma isOpen_range_glCoordMap :
    @IsOpen (Fin n × Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n))
      (Set.range (glCoordMap n K)) := by
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  rw [range_glCoordMap_eq_compl_zeroLocus]
  exact (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _).isOpen_compl

private lemma continuous_glCoordMap :
    @Continuous (GL (Fin n) K) (Fin n × Fin n → K) (glZariskiTopology n K)
      (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)) (glCoordMap n K) :=
  let _ := glZariskiTopology n K; let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  continuous_induced_dom

private lemma isInducing_glCoordMap :
    @Topology.IsInducing (GL (Fin n) K) (Fin n × Fin n → K) (glZariskiTopology n K)
      (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)) (glCoordMap n K) :=
  let _ := glZariskiTopology n K; let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  ⟨rfl⟩

/-- Left multiplication $g \mapsto h g$ on $\mathrm{GL}_n(K)$ is a Zariski homeomorphism. -/
noncomputable def glLeftMulHomeomorph (h : GL (Fin n) K) :
    @Homeomorph (GL (Fin n) K) (GL (Fin n) K) (glZariskiTopology n K) (glZariskiTopology n K) :=
  let _ := glZariskiTopology n K
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  have hcont (a : GL (Fin n) K) : Continuous (fun g : GL (Fin n) K ↦ a * g) := by
    rw [continuous_induced_rng]
    let P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun p ↦
      ∑ l : Fin n, MvPolynomial.C ((a : Matrix (Fin n) (Fin n) K) p.1 l) * MvPolynomial.X (l, p.2)
    have hcomp : ((fun g : GL (Fin n) K ↦ fun p : Fin n × Fin n ↦
          (g : Matrix (Fin n) (Fin n) K) p.1 p.2) ∘ fun g : GL (Fin n) K ↦ a * g) =
        (fun x p ↦ MvPolynomial.aeval x (P p)) ∘ glCoordMap n K := by
      funext g ⟨i, j⟩; simp [glCoordMap, P, Matrix.mul_apply, map_sum, map_mul]
    rw [hcomp]; exact (AlgebraicGeometry.continuous_affineZariski_poly P).comp continuous_glCoordMap
  { toEquiv := Equiv.mulLeft h, continuous_toFun := hcont h, continuous_invFun := hcont h⁻¹ }

@[simp, grind =] theorem glLeftMulHomeomorph_apply (h g : GL (Fin n) K) :
    glLeftMulHomeomorph h g = h * g := by rfl

/-- Right multiplication $g \mapsto g h$ on $\mathrm{GL}_n(K)$ is a Zariski homeomorphism. -/
noncomputable def glRightMulHomeomorph (h : GL (Fin n) K) :
    @Homeomorph (GL (Fin n) K) (GL (Fin n) K) (glZariskiTopology n K) (glZariskiTopology n K) :=
  let _ := glZariskiTopology n K
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  have hcont (a : GL (Fin n) K) : Continuous (fun g : GL (Fin n) K ↦ g * a) := by
    rw [continuous_induced_rng]
    let P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun p ↦
      ∑ l : Fin n, MvPolynomial.X (p.1, l) * MvPolynomial.C ((a : Matrix (Fin n) (Fin n) K) l p.2)
    have hcomp : ((fun g : GL (Fin n) K ↦ fun p : Fin n × Fin n ↦
          (g : Matrix (Fin n) (Fin n) K) p.1 p.2) ∘ fun g : GL (Fin n) K ↦ g * a) =
        (fun x p ↦ MvPolynomial.aeval x (P p)) ∘ glCoordMap n K := by
      funext g ⟨i, j⟩; simp [glCoordMap, P, Matrix.mul_apply, map_sum, map_mul]
    rw [hcomp]; exact (AlgebraicGeometry.continuous_affineZariski_poly P).comp continuous_glCoordMap
  { toEquiv := Equiv.mulRight h, continuous_toFun := hcont h, continuous_invFun := hcont h⁻¹ }

@[simp, grind =] theorem glRightMulHomeomorph_apply (h g : GL (Fin n) K) :
    glRightMulHomeomorph h g = g * h := by rfl

/-- Any conjugate $g H g^{-1}$ of a Zariski-irreducible subgroup $H \le \mathrm{GL}_n(K)$ is
Zariski-irreducible in `glZariskiTopology n K`. -/
theorem isIrreducible_conj_subgroup {H : Subgroup (GL (Fin n) K)}
    (hH : @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K) (H : Set (GL (Fin n) K)))
    (g : GL (Fin n) K) :
    @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K)
      ((H.map (MulAut.conj g).toMonoidHom : Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K)) := by
  let _ := glZariskiTopology n K
  let hConj := @Homeomorph.trans _ _ _ (glZariskiTopology n K) (glZariskiTopology n K)
    (glZariskiTopology n K) (glLeftMulHomeomorph g) (glRightMulHomeomorph g⁻¹)
  have heq : ((H.map (MulAut.conj g).toMonoidHom : Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K)) =
      hConj '' (H : Set (GL (Fin n) K)) := by
    ext x; simp [hConj, MulAut.conj_apply]
  exact heq ▸ hH.image _ hConj.continuous.continuousOn

private noncomputable def clearCommonDenom {σ : Type*}
    (A : σ → MvPolynomial σ K) (D : MvPolynomial σ K) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * D ^ (p.totalDegree - m.sum fun _ e ↦ e) *
    ∏ s ∈ m.support, A s ^ m s

private lemma aeval_clearCommonDenom {σ : Type*}
    (A : σ → MvPolynomial σ K) (D : MvPolynomial σ K) (p : MvPolynomial σ K)
    {x : σ → K} (hD : MvPolynomial.aeval x D ≠ 0) :
    MvPolynomial.aeval x (clearCommonDenom A D p) = MvPolynomial.aeval x D ^ p.totalDegree *
        MvPolynomial.aeval (fun s ↦ MvPolynomial.aeval x (A s) / MvPolynomial.aeval x D) p := by
  classical
  rw [clearCommonDenom, map_sum]
  have hterm (m : σ →₀ ℕ) (hm : m ∈ p.support) :
      MvPolynomial.aeval x (MvPolynomial.C (p.coeff m) * D ^ (p.totalDegree - m.sum fun _ e ↦ e) *
          ∏ s ∈ m.support, A s ^ m s) = MvPolynomial.aeval x D ^ p.totalDegree * (p.coeff m *
            ∏ s ∈ m.support, (MvPolynomial.aeval x (A s) / MvPolynomial.aeval x D) ^ m s) := by
    have hdeg : m.sum (fun _ e ↦ e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun d ↦ d.sum fun _ e ↦ e) hm
    have hprod : ∏ s ∈ m.support, MvPolynomial.aeval x (A s) ^ m s =
        MvPolynomial.aeval x D ^ (m.sum fun _ e ↦ e) *
          ∏ s ∈ m.support, (MvPolynomial.aeval x (A s) / MvPolynomial.aeval x D) ^ m s := by
      rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hD)]
    rw [map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      map_pow, map_prod]; simp_rw [map_pow]; rw [hprod]
    have hpow : MvPolynomial.aeval x D ^ (p.totalDegree - m.sum fun _ e ↦ e) *
        MvPolynomial.aeval x D ^ (m.sum fun _ e ↦ e) = MvPolynomial.aeval x D ^ p.totalDegree := by
      rw [← pow_add, Nat.sub_add_cancel hdeg]
    calc p.coeff m * MvPolynomial.aeval x D ^ (p.totalDegree - m.sum fun _ e ↦ e) *
          (MvPolynomial.aeval x D ^ (m.sum fun _ e ↦ e) *
            ∏ s ∈ m.support, (MvPolynomial.aeval x (A s) / MvPolynomial.aeval x D) ^ m s)
        = p.coeff m * (MvPolynomial.aeval x D ^ (p.totalDegree - m.sum fun _ e ↦ e) *
            MvPolynomial.aeval x D ^ (m.sum fun _ e ↦ e)) *
            ∏ s ∈ m.support, (MvPolynomial.aeval x (A s) / MvPolynomial.aeval x D) ^ m s := by ring
      _ = MvPolynomial.aeval x D ^ p.totalDegree * (p.coeff m *
            ∏ s ∈ m.support, (MvPolynomial.aeval x (A s) / MvPolynomial.aeval x D) ^ m s) := by
          rw [hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  congr 1

private lemma continuous_glInv :
    @Continuous (GL (Fin n) K) (GL (Fin n) K) (glZariskiTopology n K) (glZariskiTopology n K)
      Inv.inv := by
  let _ := glZariskiTopology n K
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  rw [continuous_induced_rng, continuous_iff_isClosed]; intro S hS
  obtain ⟨I, rfl⟩ := AlgebraicGeometry.isClosed_affineZariski_iff.1 hS
  let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let A : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun p ↦ Xmat.adjugate p.1 p.2
  let D : MvPolynomial (Fin n × Fin n) K := detPoly n K
  let J : Ideal (MvPolynomial (Fin n × Fin n) K) :=
    Ideal.span (clearCommonDenom A D '' (I : Set (MvPolynomial (Fin n × Fin n) K)))
  have hinv_entry (g : GL (Fin n) K) (p : Fin n × Fin n) : glCoordMap n K g⁻¹ p =
      MvPolynomial.aeval (glCoordMap n K g) (A p) / MvPolynomial.aeval (glCoordMap n K g) D := by
    have hadj : MvPolynomial.aeval (glCoordMap n K g) (A p) =
        (g : Matrix (Fin n) (Fin n) K).adjugate p.1 p.2 := by
      have hmap : (MvPolynomial.aeval (glCoordMap n K g)).toRingHom.mapMatrix Xmat.adjugate =
          (g : Matrix (Fin n) (Fin n) K).adjugate := by
        rw [RingHom.map_adjugate]; congr 1; ext i j; simp [Xmat, glCoordMap]
      exact congrFun (congrFun hmap p.1) p.2
    have hdet : MvPolynomial.aeval (glCoordMap n K g) D = (g : Matrix (Fin n) (Fin n) K).det := by
      rw [aeval_detPoly]; rfl
    rw [hadj, hdet, eq_div_iff g.det_ne_zero]
    have hsc := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M p.1 p.2)
      (Matrix.adjugate_eq_det_smul_of_mul_eq_one (Units.mul_inv g))
    simpa only [Matrix.smul_apply, smul_eq_mul, glCoordMap, mul_comm] using hsc.symm
  have hpre : ((fun g : GL (Fin n) K ↦ fun p : Fin n × Fin n ↦
        (g : Matrix (Fin n) (Fin n) K) p.1 p.2) ∘ Inv.inv) ⁻¹' MvPolynomial.zeroLocus K I =
      glCoordMap n K ⁻¹' MvPolynomial.zeroLocus K J := by
    ext g
    have hD : MvPolynomial.aeval (glCoordMap n K g) D ≠ 0 := by
      rw [aeval_detPoly]; exact g.det_ne_zero
    have heq : (fun s ↦ MvPolynomial.aeval (glCoordMap n K g) (A s) /
        MvPolynomial.aeval (glCoordMap n K g) D) =
        (fun s ↦ ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) s.1 s.2) :=
      funext fun s ↦ (hinv_entry g s).symm
    simp only [Set.mem_preimage, Function.comp_apply, MvPolynomial.mem_zeroLocus_iff]
    refine ⟨fun hg q hq ↦ ?_, fun hg p hp ↦ ?_⟩
    · induction hq using Submodule.span_induction with
      | mem q hq => obtain ⟨p, hp, rfl⟩ := hq
                    rw [aeval_clearCommonDenom A D p hD, heq, hg p hp, mul_zero]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]
    · have hcd := hg (clearCommonDenom A D p) (Ideal.subset_span ⟨p, hp, rfl⟩)
      rw [aeval_clearCommonDenom A D p hD, heq, mul_eq_zero] at hcd
      exact hcd.resolve_left (pow_ne_zero _ hD)
  rw [hpre]
  exact (AlgebraicGeometry.isClosed_affineZariski_zeroLocus J).preimage continuous_glCoordMap
end GLZariski

/-- Matrix inversion $g \mapsto g^{-1}$ on $\mathrm{GL}_n(K)$ is a Zariski homeomorphism. -/
noncomputable def glInvHomeomorph (n : ℕ) (K : Type*) [Field K] :
    @Homeomorph (GL (Fin n) K) (GL (Fin n) K) (glZariskiTopology n K) (glZariskiTopology n K) :=
  let _ := glZariskiTopology n K
  { toEquiv := Equiv.inv (GL (Fin n) K)
    continuous_toFun := continuous_glInv, continuous_invFun := continuous_glInv }

section GLZariskiIrred
variable {n : ℕ} {K : Type*} [Field K]

@[simp, grind =] theorem glInvHomeomorph_apply (g : GL (Fin n) K) :
    glInvHomeomorph n K g = g⁻¹ := by rfl

private lemma isIrreducible_of_isInducing_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsInducing f) {S : Set X}
    (hS : IsIrreducible (f '' S)) : IsIrreducible S := by
  refine ⟨by obtain ⟨_, x, hx, rfl⟩ := hS.nonempty; exact ⟨x, hx⟩,
    fun u v hu hv ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩ ↦ ?_⟩
  obtain ⟨u', hu', rfl⟩ := hf.isOpen_iff.1 hu; obtain ⟨v', hv', rfl⟩ := hf.isOpen_iff.1 hv
  obtain ⟨_, ⟨z, hzS, rfl⟩, hzu, hzv⟩ :=
    hS.isPreirreducible u' v' hu' hv' ⟨f x, ⟨x, hxS, rfl⟩, hxu⟩ ⟨f y, ⟨y, hyS, rfl⟩, hyv⟩
  exact ⟨z, hzS, hzu, hzv⟩

/-- **Linear-subspace irreducibility in $\mathrm{GL}_n(K)$**: over an infinite field $K$, if
$V \le M_n(K)$ contains at least one $g_0 \in \mathrm{GL}_n(K)$, then $V \cap \mathrm{GL}_n(K)$ is
Zariski-irreducible in `glZariskiTopology n K`. -/
theorem isIrreducible_glSubspace [Infinite K] (V : Submodule K (Matrix (Fin n) (Fin n) K))
    {g₀ : GL (Fin n) K} (hg₀ : (g₀ : Matrix (Fin n) (Fin n) K) ∈ V) :
    @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K)
      {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K) ∈ V} := by
  let _ := glZariskiTopology n K
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  let V' : Submodule K (Fin n × Fin n → K) :=
    { carrier := {x | (Matrix.of fun i j ↦ x (i, j)) ∈ V}, zero_mem' := V.zero_mem
      add_mem' := fun hx hy ↦ V.add_mem hx hy, smul_mem' := fun c _ hx ↦ V.smul_mem c hx }
  have himg : glCoordMap n K '' {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K) ∈ V} =
      (V' : Set (Fin n × Fin n → K)) ∩ Set.range (glCoordMap n K) := by
    ext x; constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨hg, ⟨g, rfl⟩⟩
    · rintro ⟨hx, g, rfl⟩; exact ⟨g, hx, rfl⟩
  refine isIrreducible_of_isInducing_image isInducing_glCoordMap (himg ▸ ?_)
  exact AlgebraicGeometry.isIrreducible_affineZariski_inter_open
    (AlgebraicGeometry.isIrreducible_affineZariski_submodule V') isOpen_range_glCoordMap
    ⟨glCoordMap n K g₀, hg₀, ⟨g₀, rfl⟩⟩

/-- Over an infinite field $K$, $\mathrm{GL}_n(K)$ is Zariski-irreducible. -/
theorem irreducibleSpace_glZariski [Infinite K] :
    @IrreducibleSpace (GL (Fin n) K) (glZariskiTopology n K) := by
  let _ := glZariskiTopology n K
  have huniv : IsIrreducible (Set.univ : Set (GL (Fin n) K)) := by
    simpa using isIrreducible_glSubspace (⊤ : Submodule K (Matrix (Fin n) (Fin n) K))
      (g₀ := 1) Submodule.mem_top
  exact { isPreirreducible_univ := huniv.isPreirreducible, toNonempty := ⟨1⟩ }

/-- Over an infinite field $K$, `TauCeti.upperTriangularGroup (Fin n) K` is Zariski-irreducible. -/
theorem isIrreducible_upperTriangularGroup [Infinite K] :
    @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K)
      (TauCeti.upperTriangularGroup (Fin n) K : Set (GL (Fin n) K)) := by
  let V : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {M | M.IsUpperTriangular}, zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hx hy _ _ hij ↦ by simp [hx hij, hy hij]
      smul_mem' := fun c _ hx _ _ hij ↦ by simp [hx hij] }
  have heq : (TauCeti.upperTriangularGroup (Fin n) K : Set (GL (Fin n) K)) =
      {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K) ∈ V} := by
    ext g; exact TauCeti.UpperTriangularGroup.mem_iff
  exact heq ▸ isIrreducible_glSubspace V (g₀ := 1) Matrix.blockTriangular_one

end GLZariskiIrred

/-! ### Rank-one minimal parabolic subgroups $P_k \le \mathrm{GL}_n(K)$ -/

section MinimalParabolic

/-- Block-index partition collapsing $k + 1$ onto $k$ for $P_k \le \mathrm{GL}_n(K)$. -/
def blockIndex (n : ℕ) (k : Fin (n - 1)) (j : Fin n) : ℕ :=
  if j.val = k.val + 1 then k.val else j.val

private lemma blockIndex_lt_iff {n : ℕ} (k : Fin (n - 1)) (c r : Fin n) :
    blockIndex n k c < blockIndex n k r ↔
      c < r ∧ ¬(r.val = k.val + 1 ∧ c.val = k.val) := by
  simp only [blockIndex, Fin.lt_def]; split_ifs <;> omega

/-- The $k$-th rank-one minimal parabolic subgroup $P_k \le \mathrm{GL}_n(K)$
($0 \le k < n - 1$). -/
def minimalParabolic (n : ℕ) (K : Type*) [Field K] (k : Fin (n - 1)) :
    Subgroup (GL (Fin n) K) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) K).BlockTriangular (blockIndex n k)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun hg hh ↦ by simpa only [Set.mem_ofPred_eq, Units.val_mul] using hg.mul hh
  inv_mem' := fun hg ↦ by
    simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular hg

/-- Entrywise characterization of membership in `Matrix.GeneralLinearGroup.minimalParabolic`. -/
@[simp, grind =] theorem mem_minimalParabolic_iff {n : ℕ} {K : Type*} [Field K] {k : Fin (n - 1)}
    {g : GL (Fin n) K} : g ∈ minimalParabolic n K k ↔
      ∀ r c : Fin n, c < r → ¬(r.val = k.val + 1 ∧ c.val = k.val) →
        (g : Matrix (Fin n) (Fin n) K) r c = 0 := by
  change (g : Matrix (Fin n) (Fin n) K).BlockTriangular (blockIndex n k) ↔ _
  simp only [Matrix.BlockTriangular, blockIndex_lt_iff, and_imp]

/-- The upper-triangular Borel subgroup is contained in every rank-one minimal parabolic $P_k$. -/
theorem upperTriangularGroup_le_minimalParabolic (n : ℕ) (K : Type*) [Field K] (k : Fin (n - 1)) :
    TauCeti.upperTriangularGroup (Fin n) K ≤ minimalParabolic n K k := fun _ hg ↦
  mem_minimalParabolic_iff.2 fun _ _ hcr _ ↦ TauCeti.UpperTriangularGroup.mem_iff.1 hg hcr

/-- The adjacent transposition permutation matrix $s_k$ belongs to `minimalParabolic n K k`. -/
theorem permutationGL_swap_mem_minimalParabolic (n : ℕ) (K : Type*) [Field K] (k : Fin (n - 1)) :
    TauCeti.permutationGL (k := K)
      (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩) ∈
      minimalParabolic n K k := by
  rw [mem_minimalParabolic_iff]; intro r c hcr hne
  have h1 := TauCeti.coe_mul_permutationGL_apply (k := K) (1 : GL (Fin n) K)
    (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩) r c
  rw [one_mul, Units.val_one] at h1; rw [h1, Matrix.one_apply_ne]; intro heq
  have hlt : c.val < r.val := hcr
  by_cases hc0 : c = ⟨k.val, by omega⟩
  · rw [hc0, Equiv.swap_apply_left] at heq; exact hne ⟨by simp [heq], by simp [hc0]⟩
  · by_cases hc1 : c = ⟨k.val + 1, by omega⟩
    · rw [hc1, Equiv.swap_apply_right] at heq
      have hrk : r.val = k.val := congrArg Fin.val heq
      have hck : c.val = k.val + 1 := congrArg Fin.val hc1
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hc0 hc1] at heq; rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Over an infinite field $K$, every rank-one minimal parabolic $P_k$ is Zariski-irreducible. -/
theorem isIrreducible_minimalParabolic {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (k : Fin (n - 1)) : @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K)
      (minimalParabolic n K k : Set (GL (Fin n) K)) := by
  let V : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {M | M.BlockTriangular (blockIndex n k)}, zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hx hy _ _ hij ↦ by simp [hx hij, hy hij]
      smul_mem' := fun c _ hx _ _ hij ↦ by simp [hx hij] }
  exact isIrreducible_glSubspace V (g₀ := 1) Matrix.blockTriangular_one

section Block2Helpers
variable {n : ℕ} {K : Type*} [Field K]

private def pairIdx (k : Fin (n - 1)) : Fin 2 → Fin n :=
  ![⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩]

private def toFin2 (k : Fin (n - 1)) (r : Fin n) : Option (Fin 2) :=
  if r.val = k.val then some 0 else if r.val = k.val + 1 then some 1 else none

private lemma toFin2_pairIdx (k : Fin (n - 1)) (i : Fin 2) : toFin2 k (pairIdx k i) = some i := by
  fin_cases i <;> simp [toFin2, pairIdx]

private lemma toFin2_eq_some_iff (k : Fin (n - 1)) (r : Fin n) (i : Fin 2) :
    toFin2 k r = some i ↔ r = pairIdx k i := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ toFin2_pairIdx k i⟩
  fin_cases i <;> simp only [toFin2] at h <;> split_ifs at h with h1 h2
  · exact Fin.ext h1
  · simp at h
  · simp at h
  · exact Fin.ext h2

private lemma blockIndex_pairIdx (k : Fin (n - 1)) (i : Fin 2) :
    blockIndex n k (pairIdx k i) = k.val := by fin_cases i <;> simp [blockIndex, pairIdx]

private lemma blockIndex_eq_iff (k : Fin (n - 1)) (m : Fin n) :
    blockIndex n k m = k.val ↔ m = pairIdx k 0 ∨ m = pairIdx k 1 := by
  simp only [blockIndex, pairIdx, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> omega

private def block2 (k : Fin (n - 1)) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin 2) (Fin 2) K :=
  M.submatrix (pairIdx k) (pairIdx k)

private lemma block2_one (k : Fin (n - 1)) : block2 k (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block2, pairIdx, Matrix.one_apply, Fin.ext_iff]

private lemma block2_mul (k : Fin (n - 1)) {M N : Matrix (Fin n) (Fin n) K}
    (hM : M.BlockTriangular (blockIndex n k)) (hN : N.BlockTriangular (blockIndex n k)) :
    block2 k (M * N) = block2 k M * block2 k N := by
  ext i j; simp only [block2, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hsum : ∑ m : Fin n, M (pairIdx k i) m * N m (pairIdx k j) =
      ∑ m ∈ ({pairIdx k 0, pairIdx k 1} : Finset (Fin n)),
        M (pairIdx k i) m * N m (pairIdx k j) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases lt_or_gt_of_ne (fun h ↦ ((blockIndex_eq_iff k m).1 h).elim hm.1 hm.2) with hlt | hgt
    · rw [hM (by rw [blockIndex_pairIdx]; exact hlt), zero_mul]
    · rw [hN (by rw [blockIndex_pairIdx]; exact hgt), mul_zero]
  rw [hsum, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; simp [pairIdx] at this)]
end Block2Helpers

/-- The block-$2 \times 2$ Levi projection $P_k \to \mathrm{GL}_2(K)$. -/
def minimalParabolicToGL2 (n : ℕ) (K : Type*) [Field K] (k : Fin (n - 1)) :
    minimalParabolic n K k →* GL (Fin 2) K where
  toFun g :=
    { val := block2 k (g.val : Matrix (Fin n) (Fin n) K)
      inv := block2 k ((g⁻¹).val : Matrix (Fin n) (Fin n) K)
      val_inv := by
        rw [← block2_mul k g.property g⁻¹.property]
        have hmul : (g.val : Matrix (Fin n) (Fin n) K) * ((g⁻¹).val : Matrix (Fin n)
            (Fin n) K) = 1 :=
          g.val.val_inv
        rw [hmul, block2_one]
      inv_val := by
        rw [← block2_mul k g⁻¹.property g.property]
        have hmul : ((g⁻¹).val : Matrix (Fin n) (Fin n) K) * (g.val : Matrix (Fin n)
            (Fin n) K) = 1 :=
          g.val.inv_val
        rw [hmul, block2_one] }
  map_one' := Units.ext (block2_one k)
  map_mul' g h := Units.ext (block2_mul k g.property h.property)

/-- Entrywise evaluation of `Matrix.GeneralLinearGroup.minimalParabolicToGL2`. -/
@[simp, grind =] theorem minimalParabolicToGL2_apply {n : ℕ} {K : Type*} [Field K] (k : Fin (n - 1))
    (g : minimalParabolic n K k) (i j : Fin 2) :
    (minimalParabolicToGL2 n K k g : Matrix (Fin 2) (Fin 2) K) i j =
      (g.val : Matrix (Fin n) (Fin n) K) (if i =
          0 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩)
        (if j = 0 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩) := by
  fin_cases i <;> fin_cases j <;> rfl

section Embed2Helpers
variable {n : ℕ} {K : Type*} [Field K]

private def embed2 (k : Fin (n - 1)) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n) (Fin n) K :=
  fun r c ↦ match toFin2 k r, toFin2 k c with
    | some i, some j => A i j | none, none => if r = c then 1 else 0 | _, _ => 0

private lemma embed2_one (k : Fin (n - 1)) : embed2 k (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext r c; dsimp only [embed2]
  cases hr : toFin2 k r with
  | none => cases hc : toFin2 k c with
    | none => simp [Matrix.one_apply]
    | some _ =>
      have hne : r ≠ c := fun h ↦ by rw [h, hc] at hr; cases hr
      simp [Matrix.one_apply_ne hne]
  | some i => cases hc : toFin2 k c with
    | none =>
      have hne : r ≠ c := fun h ↦ by rw [h, hc] at hr; cases hr
      simp [Matrix.one_apply_ne hne]
    | some j => rw [(toFin2_eq_some_iff k r i).1 hr, (toFin2_eq_some_iff k c j).1 hc]
                fin_cases i <;> fin_cases j <;> simp [pairIdx, Matrix.one_apply, Fin.ext_iff]

private lemma embed2_mul (k : Fin (n - 1)) (A B : Matrix (Fin 2) (Fin 2) K) :
    embed2 k (A * B) = embed2 k A * embed2 k B := by
  ext r c; simp only [Matrix.mul_apply]
  cases hr : toFin2 k r with
  | none =>
    rw [Finset.sum_eq_single r (fun m _ hmr ↦ by
      dsimp only [embed2]; rw [hr]; cases toFin2 k m <;> simp [hmr.symm])
      (fun h ↦ (h (Finset.mem_univ r)).elim)]
    simp only [embed2, hr, ↓reduceIte, one_mul]; cases toFin2 k c <;> rfl
  | some i =>
    have hsum : ∑ m : Fin n, embed2 k A r m * embed2 k B m c =
        ∑ m ∈ ({pairIdx k 0, pairIdx k 1} : Finset (Fin n)),
          embed2 k A r m * embed2 k B m c := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hnone : toFin2 k m = none := by
        cases htm : toFin2 k m with
        | none => rfl
        | some l => fin_cases l
                    · exact (hm.1 ((toFin2_eq_some_iff k m 0).1 htm)).elim
                    · exact (hm.2 ((toFin2_eq_some_iff k m 1).1 htm)).elim
      simp [embed2, hr, hnone]
    rw [hsum, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [pairIdx] at this)]
    dsimp only [embed2]; rw [hr, toFin2_pairIdx k 0, toFin2_pairIdx k 1]
    cases toFin2 k c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma blockTriangular_embed2 (k : Fin (n - 1)) (A : Matrix (Fin 2) (Fin 2) K) :
    (embed2 k A).BlockTriangular (blockIndex n k) := by
  intro r c hcr; have hne : r ≠ c := fun h ↦ by subst h; exact lt_irrefl _ hcr
  dsimp only [embed2]; cases hr : toFin2 k r with
  | none => cases toFin2 k c <;> [simp [hne]; rfl]
  | some i => cases hc : toFin2 k c with
    | none => rfl
    | some j => exfalso; rw [(toFin2_eq_some_iff k r i).1 hr, (toFin2_eq_some_iff k c j).1 hc,
                  blockIndex_pairIdx, blockIndex_pairIdx] at hcr; exact lt_irrefl _ hcr

private lemma block2_embed2 (k : Fin (n - 1)) (A : Matrix (Fin 2) (Fin 2) K) :
    block2 k (embed2 k A) = A := by ext i j; simp [block2, embed2, toFin2_pairIdx]
end Embed2Helpers

/-- Explicit Levi section $\mathrm{GL}_2(K) \hookrightarrow P_k$. -/
def gl2ToMinimalParabolic (n : ℕ) (K : Type*) [Field K] (k : Fin (n - 1)) :
    GL (Fin 2) K →* minimalParabolic n K k where
  toFun A :=
    ⟨{ val := embed2 k (A : Matrix (Fin 2) (Fin 2) K)
       inv := embed2 k ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
       val_inv := by
         rw [← embed2_mul]
         have hmul : (A : Matrix (Fin 2) (Fin 2) K) *
             ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 := A.val_inv
         rw [hmul, embed2_one]
       inv_val := by
         rw [← embed2_mul]
         have hmul : ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
             (A : Matrix (Fin 2) (Fin 2) K) = 1 := A.inv_val
         rw [hmul, embed2_one] }, blockTriangular_embed2 k _⟩
  map_one' := Subtype.ext (Units.ext (embed2_one k))
  map_mul' _ _ := Subtype.ext (Units.ext (embed2_mul k _ _))

/-- `gl2ToMinimalParabolic` is a right inverse to `minimalParabolicToGL2`. -/
@[simp, grind =] theorem minimalParabolicToGL2_gl2ToMinimalParabolic {n : ℕ} {K : Type*} [Field K]
    (k : Fin (n - 1)) (A : GL (Fin 2) K) :
    minimalParabolicToGL2 n K k (gl2ToMinimalParabolic n K k A) = A := Units.ext (block2_embed2 k _)

/-- $g \in P_k$ projects into $B_2(K)$ if and only if $g \in B_n(K)$. -/
theorem minimalParabolicToGL2_mem_gl2Borel_iff {n : ℕ} {K : Type*} [Field K]
    (k : Fin (n - 1)) (g : minimalParabolic n K k) :
    minimalParabolicToGL2 n K k g ∈ TauCeti.GL2Borel K ↔
      (g : GL (Fin n) K) ∈ TauCeti.upperTriangularGroup (Fin n) K := by
  rw [TauCeti.GL2Borel.mem_iff, TauCeti.UpperTriangularGroup.mem_iff]
  simp only [minimalParabolicToGL2_apply, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨fun h10 r c hcr ↦ ?_, fun hup ↦ hup (Fin.lt_def.2 (by simp))⟩
  by_cases hrc : r.val = k.val + 1 ∧ c.val = k.val
  · exact (congr (congrArg (g.val : Matrix (Fin n) (Fin n) K) (Fin.ext hrc.1))
      (Fin.ext hrc.2)).trans h10
  · exact mem_minimalParabolic_iff.1 g.property r c hcr hrc

end MinimalParabolic

section GLWitnesses
/-- Concrete witness: $B_2(\mathbb{Q})$ is a proper Zariski-irreducible subset of
$\mathrm{GL}_2(\mathbb{Q})$. -/
theorem exists_isIrreducible_glTwo_rat :
    ∃ S : Set (GL (Fin 2) ℚ),
      @IsIrreducible (GL (Fin 2) ℚ) (glZariskiTopology 2 ℚ) S ∧ S ≠ Set.univ :=
  ⟨(TauCeti.upperTriangularGroup (Fin 2) ℚ : Set (GL (Fin 2) ℚ)),
    isIrreducible_upperTriangularGroup,
    fun h ↦ TauCeti.gl2WeylElement_notMem_gl2Borel (by rw [← SetLike.mem_coe, h]; trivial)⟩

/-- For $n = 2$, the unique rank-one minimal parabolic $P_0 \le \mathrm{GL}_2(K)$ equals $\top$. -/
theorem minimalParabolic_finTwo_eq_top (K : Type*) [Field K] :
    minimalParabolic 2 K (0 : Fin (2 - 1)) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [mem_minimalParabolic_iff]; intro r c hcr hne
  fin_cases r <;> fin_cases c <;> simp at hcr hne
end GLWitnesses

end Matrix.GeneralLinearGroup
