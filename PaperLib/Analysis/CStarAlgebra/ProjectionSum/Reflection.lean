module

public import PaperLib.Analysis.CStarAlgebra.ProjectionSum.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Kruglyak–Rabanovich–Samoilenko Downward and Upward Reflection Functors

This module constructs the downward and upward Kruglyak–Rabanovich–Samoilenko (KRS) reflection
functors on Hilbert-space projection-sum families, proving that downward reflection maps scalar
$\alpha > 1$ to $n - \frac{\alpha}{\alpha - 1}$ and upward reflection maps scalar $y < n - 1$ to
$1 + \frac{1}{n - 1 - y}$, together with finite-dimensional dimension formulas for both reflected
Hilbert spaces.

## Main declarations

- `CStarAlgebra.krsDownSummand`, `CStarAlgebra.krsReflectDownSumCLM`,
  `CStarAlgebra.KrsReflectDownSpace`, `CStarAlgebra.krsReflectDownCoord`: closed-range summands,
  coordinate-sum operator $\Sigma$, and downward KRS reflection Hilbert space
  $\mathcal{H}'' = \ker(\Sigma)$ with Hilbert-space and finite-dimensional instances.
- `CStarAlgebra.krsReflectDownRawOp`, `CStarAlgebra.krsReflectDownAuxOp`,
  `CStarAlgebra.krsReflectDownOp`, `CStarAlgebra.isProjectionSumFamily_krsReflectDown`,
  `CStarAlgebra.finrank_krsReflectDownSpace`: downward KRS reflected projection family at scalar
  $n - \frac{\alpha}{\alpha - 1}$ and dimension formula
  $\dim_{\mathbb{C}} \mathcal{H}'' = (\alpha - 1) \dim_{\mathbb{C}} \mathcal{H}'$.
- `CStarAlgebra.KrsReflectUpSpace`, `CStarAlgebra.krsReflectUpOp`,
  `CStarAlgebra.isProjectionSumFamily_krsReflectUp`, `CStarAlgebra.finrank_krsReflectUpSpace`:
  upward KRS reflection Hilbert space, reflected projection family at scalar
  $1 + \frac{1}{n - 1 - y}$, and dimension formula
  $\dim_{\mathbb{C}} \mathcal{H}' = (n - 1 - y) \dim_{\mathbb{C}} \mathcal{H}$.

## References

* Laura Mančinska, Jitendra Prakash, Christopher Schafhauser, *Constant-sized robust self-tests
  for states and measurements of unbounded dimension*, arXiv:2103.01729 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace lp

namespace CStarAlgebra

universe u

private lemma mem_topologicalClosure_range_iff_of_isStarProjection {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsStarProjection P) {x : H} :
    x ∈ P.range.topologicalClosure ↔ P x = x := by
  rw [(ContinuousLinearMap.IsIdempotentElem.isClosed_range
    hP.isIdempotentElem).submodule_topologicalClosure_eq]
  refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
  rintro ⟨y, rfl⟩
  change (P * P) y = P y
  rw [hP.isIdempotentElem.eq]

private lemma lp_inner_eq_sum {n : ℕ} {E : Fin n → Type u} [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℂ (E v)] (f g : lp E 2) :
    ⟪f, g⟫_ℂ = ∑ v : Fin n, ⟪f v, g v⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype]

/-- Coordinate evaluation of a finite sum of `lp.singleContinuousLinearMap` embeddings. -/
theorem sum_lp_single_apply {n : ℕ} {E : Fin n → Type u} [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℂ (E v)] (g : ∀ v : Fin n, E v) (w : Fin n) :
    (∑ v : Fin n, lp.singleContinuousLinearMap ℂ E 2 v (g v)) w = g w := by
  have hev : (∑ v : Fin n, lp.singleContinuousLinearMap ℂ E 2 v (g v)) w =
      ∑ v : Fin n, (lp.singleContinuousLinearMap ℂ E 2 v (g v)) w :=
    map_sum (lp.evalCLM ℂ E 2 w).toAddMonoidHom _ Finset.univ
  rw [hev]
  refine (Finset.sum_eq_single w (fun v _ hv ↦ ?_) (by simp)).trans ?_
  · rw [lp.singleContinuousLinearMap_apply, lp.coeFn_single, Pi.single_eq_of_ne' hv]
  · simp [lp.singleContinuousLinearMap_apply, lp.single_apply]

/-! ### Downward KRS Reflection Functor -/

/-- Closed range summand $\overline{\mathrm{ran}(P_v)}$ for the KRS reflection functors. -/
@[expose] def krsDownSummand {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (P : H' →L[ℂ] H') : Submodule ℂ H' :=
  P.range.topologicalClosure

instance instCompleteSpaceKrsDownSummand {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (P : H' →L[ℂ] H') :
    CompleteSpace (krsDownSummand P) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private instance instFiniteDimensionalLpOfFinite {ι : Type*} [Finite ι]
    (E : ι → Type u) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] : FiniteDimensional ℂ (lp E 2) := by
  have := Fintype.ofFinite ι
  exact (lpPiLpₗᵢ E ℂ).symm.toLinearEquiv.finiteDimensional

/-- Coordinate-sum operator $\Sigma : \bigoplus_{v} \overline{\mathrm{ran}(P_v)} \to H'$
for the downward KRS reflection functor. -/
def krsReflectDownSumCLM (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (n : ℕ) (P : Fin n → H' →L[ℂ] H') :
    lp (fun v : Fin n ↦ krsDownSummand (P v)) 2 →L[ℂ] H' :=
  ∑ v : Fin n, (Submodule.subtypeL (krsDownSummand (P v))) ∘L
    (lp.evalCLM ℂ (fun w : Fin n ↦ krsDownSummand (P w)) 2 v)

@[simp]
theorem krsReflectDownSumCLM_apply {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {n : ℕ} {P : Fin n → H' →L[ℂ] H'} (η : lp (fun v : Fin n ↦ krsDownSummand (P v)) 2) :
    krsReflectDownSumCLM H' n P η = ∑ v : Fin n, ((η v : krsDownSummand (P v)) : H') := by
  simp [krsReflectDownSumCLM, sum_apply]

/-- Downward KRS reflection Hilbert space $\mathcal{H}'' = \ker(\Sigma)$. -/
@[expose] def KrsReflectDownSpace (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (n : ℕ) (P : Fin n → H' →L[ℂ] H') : Type u :=
  LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap

instance instNormedAddCommGroupKrsReflectDownSpace (H' : Type u) [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (n : ℕ) (P : Fin n → H' →L[ℂ] H') :
    NormedAddCommGroup (KrsReflectDownSpace H' n P) :=
  inferInstanceAs (NormedAddCommGroup (LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap))

instance instInnerProductSpaceKrsReflectDownSpace (H' : Type u) [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (n : ℕ) (P : Fin n → H' →L[ℂ] H') :
    InnerProductSpace ℂ (KrsReflectDownSpace H' n P) :=
  inferInstanceAs
    (InnerProductSpace ℂ (LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap))

instance instCompleteSpaceKrsReflectDownSpace (H' : Type u) [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (n : ℕ) (P : Fin n → H' →L[ℂ] H') :
    CompleteSpace (KrsReflectDownSpace H' n P) :=
  (krsReflectDownSumCLM H' n P).isClosed_ker.completeSpace_coe

instance instFiniteDimensionalKrsReflectDownSpace {H' : Type u}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
    (n : ℕ) (P : Fin n → H' →L[ℂ] H') : FiniteDimensional ℂ (KrsReflectDownSpace H' n P) :=
  inferInstanceAs
    (FiniteDimensional ℂ (LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap))

/-- Ambient $v$-th coordinate vector in $H'$ of an element `η : KrsReflectDownSpace H' n P`. -/
@[expose] def krsReflectDownCoord {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {n : ℕ} {P : Fin n → H' →L[ℂ] H'} (η : KrsReflectDownSpace H' n P) (v : Fin n) : H' :=
  ((η.val v : krsDownSummand (P v)) : H')

@[simp]
theorem krsReflectDownCoord_mem {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {n : ℕ} {P : Fin n → H' →L[ℂ] H'} (η : KrsReflectDownSpace H' n P) (v : Fin n) :
    krsReflectDownCoord η v ∈ krsDownSummand (P v) :=
  (η.val v).property

@[simp]
theorem sum_krsReflectDownCoord {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {n : ℕ} {P : Fin n → H' →L[ℂ] H'} (η : KrsReflectDownSpace H' n P) :
    ∑ v : Fin n, krsReflectDownCoord η v = 0 := by
  simpa [krsReflectDownCoord] using η.property

/-- Coordinatewise extensionality on `KrsReflectDownSpace H' n P`. -/
theorem krsReflectDownSpace_ext {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {n : ℕ} {P : Fin n → H' →L[ℂ] H'} {η ζ : KrsReflectDownSpace H' n P}
    (h : ∀ v : Fin n, krsReflectDownCoord η v = krsReflectDownCoord ζ v) : η = ζ :=
  Subtype.ext (lp.ext (funext fun v ↦ Subtype.ext (h v)))

/-- Inner product on `KrsReflectDownSpace H' n P` as the finite sum of coordinate inner
products. -/
theorem krsReflectDownSpace_inner_eq {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {n : ℕ} {P : Fin n → H' →L[ℂ] H'}
    (η ζ : KrsReflectDownSpace H' n P) :
    ⟪η, ζ⟫_ℂ = ∑ v : Fin n, ⟪krsReflectDownCoord η v, krsReflectDownCoord ζ v⟫_ℂ :=
  lp_inner_eq_sum η.val ζ.val

/-- Ambient operator defining the downward KRS reflection projections before restriction to
$\ker(\Sigma)$. -/
def krsReflectDownRawOp (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (n : ℕ) (α : ℝ) (P : Fin n → H' →L[ℂ] H') (v : Fin n) :
    lp (fun w : Fin n ↦ krsDownSummand (P w)) 2 →L[ℂ]
      lp (fun w : Fin n ↦ krsDownSummand (P w)) 2 :=
  let E : Fin n → Submodule ℂ H' := fun w ↦ krsDownSummand (P w)
  let F : Fin n → Type u := fun w ↦ E w
  ((α / (α - 1) : ℝ) : ℂ) • (lp.singleContinuousLinearMap ℂ F 2 v ∘L lp.evalCLM ℂ F 2 v) -
    ((1 / (α - 1) : ℝ) : ℂ) • ∑ w : Fin n,
      (lp.singleContinuousLinearMap ℂ F 2 w ∘L
        (P w).codRestrict (E w) (fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩) ∘L
        Submodule.subtypeL (E v) ∘L lp.evalCLM ℂ F 2 v)

private lemma coe_krsReflectDownRawOp_apply {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (n : ℕ) (α : ℝ) (P : Fin n → H' →L[ℂ] H')
    (v w : Fin n) (η : lp (fun u : Fin n ↦ krsDownSummand (P u)) 2) :
    ((krsReflectDownRawOp H' n α P v η w : krsDownSummand (P w)) : H') =
      ((α / (α - 1) : ℝ) : ℂ) •
          (if w = v then ((η v : krsDownSummand (P v)) : H') else 0) -
        ((1 / (α - 1) : ℝ) : ℂ) • P w ((η v : krsDownSummand (P v)) : H') := by
  let E : Fin n → Submodule ℂ H' := fun q ↦ krsDownSummand (P q)
  let F : Fin n → Type u := fun q ↦ E q
  let g : ∀ u : Fin n, F u := fun u ↦
    (P u).codRestrict (E u) (fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩) ((η v : E v) : H')
  have hraw : krsReflectDownRawOp H' n α P v η =
      ((α / (α - 1) : ℝ) : ℂ) • lp.singleContinuousLinearMap ℂ F 2 v (η v) -
        ((1 / (α - 1) : ℝ) : ℂ) • ∑ u : Fin n, lp.singleContinuousLinearMap ℂ F 2 u (g u) := by
    dsimp only [krsReflectDownRawOp, g]
    rw [sub_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
      sum_apply]
    rfl
  rw [hraw, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul,
    sum_lp_single_apply g w, lp.singleContinuousLinearMap_apply]
  congr 2
  by_cases hwv : w = v
  · subst hwv; simp
  · simp [hwv]

/-- Auxiliary complementary projection $I - P''_v$ on `KrsReflectDownSpace H' n P`. -/
def krsReflectDownAuxOp (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (n : ℕ) (α : ℝ) (P : Fin n → H' →L[ℂ] H') (v : Fin n) :
    KrsReflectDownSpace H' n P →L[ℂ] KrsReflectDownSpace H' n P :=
  (LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap).orthogonalProjectionOnto ∘L
    krsReflectDownRawOp H' n α P v ∘L
    (LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap).subtypeL

/-- Reflected orthogonal projections `krsReflectDownOp H' n α P v` on
`KrsReflectDownSpace H' n P`. -/
def krsReflectDownOp (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (n : ℕ) (α : ℝ) (P : Fin n → H' →L[ℂ] H') (v : Fin n) :
    KrsReflectDownSpace H' n P →L[ℂ] KrsReflectDownSpace H' n P :=
  1 - krsReflectDownAuxOp H' n α P v

theorem krsReflectDownOp_def (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (n : ℕ) (α : ℝ) (P : Fin n → H' →L[ℂ] H') (v : Fin n) :
    krsReflectDownOp H' n α P v = 1 - krsReflectDownAuxOp H' n α P v := by
  rfl

@[simp]
theorem one_sub_krsReflectDownOp (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (n : ℕ) (α : ℝ) (P : Fin n → H' →L[ℂ] H') (v : Fin n) :
    1 - krsReflectDownOp H' n α P v = krsReflectDownAuxOp H' n α P v :=
  sub_sub_cancel 1 _

private lemma krsReflectDownRawOp_mem_ker {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {n : ℕ} {α : ℝ}
    {P : Fin n → H' →L[ℂ] H'} (hα : 1 < α)
    (hP : IsProjectionSumFamily H' n α P) (v : Fin n) (η : KrsReflectDownSpace H' n P) :
    krsReflectDownRawOp H' n α P v η.val ∈
      LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap := by
  rw [LinearMap.mem_ker]
  change krsReflectDownSumCLM H' n P (krsReflectDownRawOp H' n α P v η.val) = 0
  rw [krsReflectDownSumCLM_apply]
  have ha1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  simp_rw [coe_krsReflectDownRawOp_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← sum_apply, hP.2, smul_apply,
    one_apply_eq_self, smul_smul, ← Complex.ofReal_mul]
  have hcoeff : (1 / (α - 1)) * α = α / (α - 1) := by ring
  rw [hcoeff, sub_self]

/-- Explicit coordinate formula for `krsReflectDownAuxOp H' n α P v`. -/
@[simp]
theorem krsReflectDownCoord_auxOp {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {n : ℕ} {α : ℝ}
    {P : Fin n → H' →L[ℂ] H'} (hα : 1 < α)
    (hP : IsProjectionSumFamily H' n α P) (v : Fin n)
    (η : KrsReflectDownSpace H' n P) (w : Fin n) :
    krsReflectDownCoord (krsReflectDownAuxOp H' n α P v η) w =
      ((α / (α - 1) : ℝ) : ℂ) • (if w = v then krsReflectDownCoord η v else 0) -
        ((1 / (α - 1) : ℝ) : ℂ) • P w (krsReflectDownCoord η v) := by
  have hmem := krsReflectDownRawOp_mem_ker hα hP v η
  have hproj : (LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap).orthogonalProjectionOnto
      (krsReflectDownRawOp H' n α P v η.val) = ⟨krsReflectDownRawOp H' n α P v η.val, hmem⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)
  have happ : (krsReflectDownAuxOp H' n α P v η :
      LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap) =
      ⟨krsReflectDownRawOp H' n α P v η.val, hmem⟩ := by
    let K := LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap
    let ηK : K := η
    change (K.orthogonalProjectionOnto ∘L krsReflectDownRawOp H' n α P v ∘L K.subtypeL) ηK = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact hproj
  have happ1 : (krsReflectDownAuxOp H' n α P v η).val = krsReflectDownRawOp H' n α P v η.val :=
    congrArg Subtype.val happ
  dsimp only [krsReflectDownCoord]
  rw [happ1]
  exact coe_krsReflectDownRawOp_apply n α P v w η.val

/-- Every coordinate `krsReflectDownCoord η v` is fixed by the orthogonal projection `P v`. -/
theorem krsReflectDownCoord_self_eq {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {n : ℕ} {P : Fin n → H' →L[ℂ] H'}
    (hP : ∀ v, IsStarProjection (P v)) (η : KrsReflectDownSpace H' n P) (v : Fin n) :
    P v (krsReflectDownCoord η v) = krsReflectDownCoord η v :=
  (mem_topologicalClosure_range_iff_of_isStarProjection (hP v)).mp
    (krsReflectDownCoord_mem η v)

private lemma isProjectionSumFamily_krsReflectDownAuxOp {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {n : ℕ} {α : ℝ}
    {P : Fin n → H' →L[ℂ] H'} (hα : 1 < α)
    (hP : IsProjectionSumFamily H' n α P) :
    IsProjectionSumFamily (KrsReflectDownSpace H' n P) n
      (α / (α - 1)) (krsReflectDownAuxOp H' n α P) := by
  have ha1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hinner : ∀ v : Fin n, ∀ η ζ : KrsReflectDownSpace H' n P,
      ⟪krsReflectDownAuxOp H' n α P v η, ζ⟫_ℂ =
        ((α / (α - 1) : ℝ) : ℂ) * ⟪krsReflectDownCoord η v, krsReflectDownCoord ζ v⟫_ℂ := by
    intro v η ζ
    rw [krsReflectDownSpace_inner_eq]
    simp_rw [krsReflectDownCoord_auxOp hα hP v η, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal]
    have hsum_adj : ∑ w : Fin n,
        ⟪P w (krsReflectDownCoord η v), krsReflectDownCoord ζ w⟫_ℂ = 0 := by
      have hterm : ∀ w : Fin n,
          ⟪P w (krsReflectDownCoord η v), krsReflectDownCoord ζ w⟫_ℂ =
            ⟪krsReflectDownCoord η v, krsReflectDownCoord ζ w⟫_ℂ := fun w ↦ by
        rw [(isStarProjection_clm_iff.mp (hP.1 w)).1, krsReflectDownCoord_self_eq hP.1 ζ w]
      simp_rw [hterm, ← inner_sum, sum_krsReflectDownCoord, inner_zero_right]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_adj, mul_zero, sub_zero]
    congr 1
    refine (Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (by simp)).trans ?_
    simp
  refine ⟨fun v ↦ isStarProjection_clm_iff.mpr ⟨fun η ζ ↦ ?_, fun η ↦ ?_⟩, ?_⟩
  · rw [hinner v η ζ]
    nth_rw 2 [← inner_conj_symm]
    rw [hinner v ζ η, map_mul, Complex.conj_ofReal, inner_conj_symm]
  · refine krsReflectDownSpace_ext fun w ↦ ?_
    have hv_self :
        krsReflectDownCoord (krsReflectDownAuxOp H' n α P v η) v =
          krsReflectDownCoord η v := by
      rw [krsReflectDownCoord_auxOp hα hP v η v]
      simp only [↓reduceIte, krsReflectDownCoord_self_eq hP.1 η v, ← sub_smul, ← Complex.ofReal_sub]
      have hcoeff : α / (α - 1) - 1 / (α - 1) = 1 := by
        rw [← sub_div, div_self ha1]
      rw [hcoeff, Complex.ofReal_one, one_smul]
    rw [krsReflectDownCoord_auxOp hα hP v (krsReflectDownAuxOp H' n α P v η) w, hv_self,
      ← krsReflectDownCoord_auxOp hα hP v η w]
  · ext η
    refine krsReflectDownSpace_ext fun w ↦ ?_
    have hsum_c : ∀ s : Finset (Fin n),
        krsReflectDownCoord (∑ v ∈ s, krsReflectDownAuxOp H' n α P v η) w =
          ∑ v ∈ s, krsReflectDownCoord (krsReflectDownAuxOp H' n α P v η) w :=
      map_sum (AddMonoidHom.mk' (fun ζ : KrsReflectDownSpace H' n P ↦ krsReflectDownCoord ζ w)
        fun _ _ ↦ rfl) _
    rw [sum_apply, hsum_c]
    simp_rw [krsReflectDownCoord_auxOp hα hP _ η w, Finset.sum_sub_distrib]
    have hfirst : ∑ v : Fin n,
        ((α / (α - 1) : ℝ) : ℂ) • (if w = v then krsReflectDownCoord η v else 0) =
        ((α / (α - 1) : ℝ) : ℂ) • krsReflectDownCoord η w := by
      rw [← Finset.smul_sum]
      congr 1
      refine (Finset.sum_eq_single w (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)).trans ?_
      simp
    have hsecond : ∑ v : Fin n, ((1 / (α - 1) : ℝ) : ℂ) • P w (krsReflectDownCoord η v) = 0 := by
      rw [← Finset.smul_sum, ← map_sum, sum_krsReflectDownCoord, map_zero, smul_zero]
    rw [hfirst, hsecond, sub_zero]
    rfl

/-- **Downward KRS reflection theorem.** If `P` is a projection-sum family on `H'` at scalar
`1 < α`, then `krsReflectDownOp H' n α P` is a projection-sum family on
`KrsReflectDownSpace H' n P` at scalar $n - \frac{\alpha}{\alpha - 1}$. -/
theorem isProjectionSumFamily_krsReflectDown {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {n : ℕ} {α : ℝ}
    {P : Fin n → H' →L[ℂ] H'} (hα : 1 < α)
    (hP : IsProjectionSumFamily H' n α P) :
    IsProjectionSumFamily (KrsReflectDownSpace H' n P) n
      ((n : ℝ) - α / (α - 1)) (krsReflectDownOp H' n α P) := by
  have haux := isProjectionSumFamily_krsReflectDownAuxOp hα hP
  refine ⟨fun v ↦ ?_, ?_⟩
  · change IsStarProjection (1 - krsReflectDownAuxOp H' n α P v)
    exact (haux.1 v).one_sub
  · ext η
    simp [krsReflectDownOp, haux.2, sub_smul, ← Nat.cast_smul_eq_nsmul ℂ]

private lemma trace_eq_finrank_range_of_isStarProjection {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    LinearMap.trace ℂ H (Q : H →ₗ[ℂ] H) = (Module.finrank ℂ Q.range : ℂ) := by
  let K : Submodule ℂ H := Q.range
  let p : H →ₗ[ℂ] K := K.orthogonalProjectionOnto.toLinearMap
  let ι : K →ₗ[ℂ] H := K.subtypeL.toLinearMap
  have hQ_eq : Q = K.subtypeL ∘L K.orthogonalProjectionOnto := by
    ext x
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← Submodule.starProjection_apply]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K) ⟨x, rfl⟩ ?_).symm
    rintro _ ⟨y, rfl⟩
    change ⟪x - Q x, Q y⟫_ℂ = 0
    rw [inner_sub_left, ← (isStarProjection_clm_iff.mp hQ).1 (Q x) y,
      (isStarProjection_clm_iff.mp hQ).2, (isStarProjection_clm_iff.mp hQ).1 x y, sub_self]
  have hid : p ∘ₗ ι = LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext ((Submodule.starProjection_eq_self_iff (K := K)).mpr y.property)
  have hQ_lin : (Q : H →ₗ[ℂ] H) = ι ∘ₗ p :=
    congrArg ContinuousLinearMap.toLinearMap hQ_eq
  calc LinearMap.trace ℂ H (Q : H →ₗ[ℂ] H)
      = LinearMap.trace ℂ H (ι ∘ₗ p) := congrArg (LinearMap.trace ℂ H) hQ_lin
    _ = LinearMap.trace ℂ K (p ∘ₗ ι) := LinearMap.trace_comp_comm' p ι
    _ = LinearMap.trace ℂ K LinearMap.id := congrArg (LinearMap.trace ℂ K) hid
    _ = ((Module.finrank ℂ K : ℕ) : ℂ) := by simp

/-- Dimension formula for the downward KRS reflection space on a finite-dimensional Hilbert space:
for $\alpha > 0$, $\dim_{\mathbb{C}} \mathcal{H}'' = (\alpha - 1) \dim_{\mathbb{C}} \mathcal{H}'$.
-/
theorem finrank_krsReflectDownSpace {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [FiniteDimensional ℂ H']
    {n : ℕ} {α : ℝ} {P : Fin n → H' →L[ℂ] H'}
    (hα : 0 < α) (hP : IsProjectionSumFamily H' n α P) :
    (Module.finrank ℂ (KrsReflectDownSpace H' n P) : ℝ) =
      (α - 1) * (Module.finrank ℂ H' : ℝ) := by
  let E := lp (fun v : Fin n ↦ krsDownSummand (P v)) 2
  have hsummand_eq : ∀ v : Fin n, krsDownSummand (P v) = (P v).range := fun v ↦
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (hP.1 v).isIdempotentElem).submodule_topologicalClosure_eq
  have hfin_E : Module.finrank ℂ E = ∑ v : Fin n, Module.finrank ℂ (P v).range := by
    calc Module.finrank ℂ E
        = Module.finrank ℂ (PiLp 2 (fun v : Fin n ↦ krsDownSummand (P v))) :=
            (lpPiLpₗᵢ _ ℂ).toLinearEquiv.finrank_eq
      _ = Module.finrank ℂ (∀ v : Fin n, krsDownSummand (P v)) :=
            (PiLp.continuousLinearEquiv 2 ℂ
              (fun v : Fin n ↦ krsDownSummand (P v))).toLinearEquiv.finrank_eq
      _ = ∑ v : Fin n, Module.finrank ℂ (krsDownSummand (P v)) := Module.finrank_pi_fintype ℂ
      _ = ∑ v : Fin n, Module.finrank ℂ (P v).range :=
            Finset.sum_congr rfl fun v _ ↦ by rw [hsummand_eq v]
  have hsurj : LinearMap.range (krsReflectDownSumCLM H' n P).toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨(lpPiLpₗᵢ _ ℂ).symm (WithLp.toLp 2 fun v ↦ ((1 / α : ℝ) : ℂ) •
        ⟨P v x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩), ?_⟩
    change krsReflectDownSumCLM H' n P ((lpPiLpₗᵢ _ ℂ).symm (WithLp.toLp 2 _)) = x
    rw [krsReflectDownSumCLM_apply]
    have hcoord : ∀ v : Fin n,
        (((lpPiLpₗᵢ (fun u : Fin n ↦ krsDownSummand (P u)) ℂ).symm
          (WithLp.toLp 2 fun u ↦ ((1 / α : ℝ) : ℂ) •
            (⟨P u x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ :
              krsDownSummand (P u))) v : krsDownSummand (P v)) : H') =
          ((1 / α : ℝ) : ℂ) • P v x := fun _ ↦ rfl
    simp_rw [hcoord, ← Finset.smul_sum, ← sum_apply, hP.2, smul_apply, one_apply_eq_self,
      smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hα.ne', Complex.ofReal_one, one_smul]
  have hrk := LinearMap.finrank_range_add_finrank_ker (krsReflectDownSumCLM H' n P).toLinearMap
  rw [hsurj, finrank_top] at hrk
  have htr : (∑ v : Fin n, (Module.finrank ℂ (P v).range : ℂ)) =
      (α : ℂ) * (Module.finrank ℂ H' : ℂ) := by
    have h1 : ∀ v : Fin n, (Module.finrank ℂ (P v).range : ℂ) =
        LinearMap.trace ℂ H' ((P v : H' →L[ℂ] H') : H' →ₗ[ℂ] H') := fun v ↦
      (trace_eq_finrank_range_of_isStarProjection (hP.1 v)).symm
    simp_rw [h1, ← map_sum]
    have hsum_lin : (∑ v : Fin n, ((P v : H' →L[ℂ] H') : H' →ₗ[ℂ] H')) =
        (α : ℂ) • (LinearMap.id : H' →ₗ[ℂ] H') := by
      ext x
      have hPx : (∑ v : Fin n, P v) x = (α : ℂ) • x := by
        rw [hP.2, smul_apply, one_apply_eq_self]
      simpa [sum_apply] using hPx
    rw [hsum_lin, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr_re := congrArg Complex.re htr
  simp only [Complex.re_sum, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero] at htr_re
  have hE_real : (Module.finrank ℂ E : ℝ) = α * (Module.finrank ℂ H' : ℝ) := by
    rw [hfin_E]; push_cast; exact htr_re
  have hrk_real : (Module.finrank ℂ H' : ℝ) +
      (Module.finrank ℂ (KrsReflectDownSpace H' n P) : ℝ) = (Module.finrank ℂ E : ℝ) := by
    have hrk' : Module.finrank ℂ H' + Module.finrank ℂ (KrsReflectDownSpace H' n P) =
        Module.finrank ℂ E := hrk
    exact_mod_cast hrk'
  linarith

/-! ### Upward KRS Reflection Functor -/

/-- Upward KRS reflection Hilbert space $\mathcal{H}' = \ker(\Gamma_1)$, realized as the
downward reflection space of the complementary projection family $v \mapsto I - R_v$. -/
@[expose] def KrsReflectUpSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (R : Fin n → H →L[ℂ] H) : Type u :=
  KrsReflectDownSpace H n (fun v ↦ 1 - R v)

instance instNormedAddCommGroupKrsReflectUpSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (R : Fin n → H →L[ℂ] H) :
    NormedAddCommGroup (KrsReflectUpSpace H n R) :=
  inferInstanceAs (NormedAddCommGroup (KrsReflectDownSpace H n (fun v ↦ 1 - R v)))

instance instInnerProductSpaceKrsReflectUpSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (R : Fin n → H →L[ℂ] H) :
    InnerProductSpace ℂ (KrsReflectUpSpace H n R) :=
  inferInstanceAs (InnerProductSpace ℂ (KrsReflectDownSpace H n (fun v ↦ 1 - R v)))

instance instCompleteSpaceKrsReflectUpSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) (R : Fin n → H →L[ℂ] H) :
    CompleteSpace (KrsReflectUpSpace H n R) :=
  inferInstanceAs (CompleteSpace (KrsReflectDownSpace H n (fun v ↦ 1 - R v)))

instance instFiniteDimensionalKrsReflectUpSpace {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n : ℕ) (R : Fin n → H →L[ℂ] H) : FiniteDimensional ℂ (KrsReflectUpSpace H n R) :=
  inferInstanceAs (FiniteDimensional ℂ (KrsReflectDownSpace H n (fun v ↦ 1 - R v)))

/-- Reflected orthogonal projections `krsReflectUpOp H n y R v` on `KrsReflectUpSpace H n R`. -/
@[expose] def krsReflectUpOp (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) (y : ℝ) (R : Fin n → H →L[ℂ] H) (v : Fin n) :
    KrsReflectUpSpace H n R →L[ℂ] KrsReflectUpSpace H n R :=
  krsReflectDownAuxOp H n ((n : ℝ) - y) (fun w ↦ 1 - R w) v

/-- Ambient $v$-th coordinate vector in $H$ of an element `ξ : KrsReflectUpSpace H n R`. -/
@[expose] def krsReflectUpCoord {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {R : Fin n → H →L[ℂ] H} (ξ : KrsReflectUpSpace H n R) (v : Fin n) : H :=
  krsReflectDownCoord (P := fun w ↦ 1 - R w) ξ v

@[simp]
theorem krsReflectUpCoord_mem {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {R : Fin n → H →L[ℂ] H} (ξ : KrsReflectUpSpace H n R) (v : Fin n) :
    krsReflectUpCoord ξ v ∈ krsDownSummand (1 - R v) :=
  krsReflectDownCoord_mem (P := fun w ↦ 1 - R w) ξ v

@[simp]
theorem sum_krsReflectUpCoord {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {R : Fin n → H →L[ℂ] H} (ξ : KrsReflectUpSpace H n R) :
    ∑ v : Fin n, krsReflectUpCoord ξ v = 0 :=
  sum_krsReflectDownCoord (P := fun w ↦ 1 - R w) ξ

/-- Every coordinate `krsReflectUpCoord ξ v` is fixed by the complementary projection `1 - R v`. -/
theorem krsReflectUpCoord_self_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {R : Fin n → H →L[ℂ] H}
    (hR : ∀ v, IsStarProjection (R v)) (ξ : KrsReflectUpSpace H n R) (v : Fin n) :
    (1 - R v) (krsReflectUpCoord ξ v) = krsReflectUpCoord ξ v :=
  krsReflectDownCoord_self_eq (P := fun w ↦ 1 - R w) (fun w ↦ (hR w).one_sub) ξ v

/-- Coordinatewise extensionality on `KrsReflectUpSpace H n R`. -/
theorem krsReflectUpSpace_ext {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {R : Fin n → H →L[ℂ] H} {ξ ζ : KrsReflectUpSpace H n R}
    (h : ∀ v : Fin n, krsReflectUpCoord ξ v = krsReflectUpCoord ζ v) : ξ = ζ :=
  krsReflectDownSpace_ext (P := fun w ↦ 1 - R w) h

/-- Inner product on `KrsReflectUpSpace H n R` as the finite sum of coordinate inner products. -/
theorem krsReflectUpSpace_inner_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {R : Fin n → H →L[ℂ] H} (ξ ζ : KrsReflectUpSpace H n R) :
    ⟪ξ, ζ⟫_ℂ = ∑ v : Fin n, ⟪krsReflectUpCoord ξ v, krsReflectUpCoord ζ v⟫_ℂ :=
  krsReflectDownSpace_inner_eq (P := fun w ↦ 1 - R w) ξ ζ

/-- Passing from `R` to the complementary projections `1 - R v` transforms scalar `y` to
`n - y`. -/
theorem isProjectionSumFamily_one_sub {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {y : ℝ}
    {R : Fin n → H →L[ℂ] H} (hR : IsProjectionSumFamily H n y R) :
    IsProjectionSumFamily H n ((n : ℝ) - y) (fun v ↦ 1 - R v) := by
  refine ⟨fun v ↦ (hR.1 v).one_sub, ?_⟩
  ext x
  simp [hR.2, sub_smul, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Explicit coordinate formula for `krsReflectUpOp H n y R v`. -/
@[simp]
theorem krsReflectUpCoord_op {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {y : ℝ}
    {R : Fin n → H →L[ℂ] H} (hy : y < (n : ℝ) - 1)
    (hR : IsProjectionSumFamily H n y R) (v : Fin n)
    (ξ : KrsReflectUpSpace H n R) (w : Fin n) :
    krsReflectUpCoord (krsReflectUpOp H n y R v ξ) w =
      ((1 + 1 / ((n : ℝ) - 1 - y) : ℝ) : ℂ) • (if w = v then krsReflectUpCoord ξ v else 0) -
        ((1 / ((n : ℝ) - 1 - y) : ℝ) : ℂ) • (1 - R w) (krsReflectUpCoord ξ v) := by
  have hα : 1 < (n : ℝ) - y := by linarith
  have hQ := isProjectionSumFamily_one_sub hR
  change krsReflectDownCoord
    (krsReflectDownAuxOp H n ((n : ℝ) - y) (fun u ↦ 1 - R u) v
      (ξ : KrsReflectDownSpace H n (fun u ↦ 1 - R u))) w = _
  rw [krsReflectDownCoord_auxOp hα hQ v ξ w]
  have hc1 : ((n : ℝ) - y) / (((n : ℝ) - y) - 1) = 1 + 1 / ((n : ℝ) - 1 - y) := by
    have hne : (n : ℝ) - 1 - y ≠ 0 := (sub_pos.mpr hy).ne'
    field_simp [hne]; ring
  have hc2 : 1 / (((n : ℝ) - y) - 1) = 1 / ((n : ℝ) - 1 - y) := by congr 1; ring
  rw [hc1, hc2]
  rfl

/-- **Upward KRS reflection theorem.** If `R` is a projection-sum family on `H` at scalar
`y < n - 1`, then `krsReflectUpOp H n y R` is a projection-sum family on
`KrsReflectUpSpace H n R` at scalar $1 + \frac{1}{n - 1 - y}$. -/
theorem isProjectionSumFamily_krsReflectUp {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {y : ℝ}
    {R : Fin n → H →L[ℂ] H} (hy : y < (n : ℝ) - 1)
    (hR : IsProjectionSumFamily H n y R) :
    IsProjectionSumFamily (KrsReflectUpSpace H n R) n
      (1 + 1 / ((n : ℝ) - 1 - y)) (krsReflectUpOp H n y R) := by
  have hα : 1 < (n : ℝ) - y := by linarith
  have haux := isProjectionSumFamily_krsReflectDownAuxOp hα (isProjectionSumFamily_one_sub hR)
  have hc : ((n : ℝ) - y) / (((n : ℝ) - y) - 1) = 1 + 1 / ((n : ℝ) - 1 - y) := by
    have hne : (n : ℝ) - 1 - y ≠ 0 := (sub_pos.mpr hy).ne'
    field_simp [hne]; ring
  change IsProjectionSumFamily (KrsReflectUpSpace H n R) n (1 + 1 / ((n : ℝ) - 1 - y))
    (krsReflectDownAuxOp H n ((n : ℝ) - y) (fun w ↦ 1 - R w))
  rw [← hc]
  exact haux

/-- Dimension formula for the upward KRS reflection space on a finite-dimensional Hilbert space:
$\dim_{\mathbb{C}} \mathcal{H}' = (n - 1 - y) \dim_{\mathbb{C}} \mathcal{H}$. -/
theorem finrank_krsReflectUpSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {n : ℕ} {y : ℝ} {R : Fin n → H →L[ℂ] H}
    (hy : y < (n : ℝ) - 1) (hR : IsProjectionSumFamily H n y R) :
    (Module.finrank ℂ (KrsReflectUpSpace H n R) : ℝ) =
      ((n : ℝ) - 1 - y) * (Module.finrank ℂ H : ℝ) := by
  have hα : 0 < (n : ℝ) - y := by linarith
  have hdown := finrank_krsReflectDownSpace hα (isProjectionSumFamily_one_sub hR)
  have hfr : Module.finrank ℂ (KrsReflectUpSpace H n R) =
      Module.finrank ℂ (KrsReflectDownSpace H n (fun v ↦ 1 - R v)) := rfl
  rw [hfr, hdown]
  ring

end CStarAlgebra
