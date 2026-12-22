module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Coordinate Wirtinger Calculus on Product Complex Normed Spaces

Coordinate Wirtinger differential calculus for complex-valued functions `f : E → E → ℂ` on a
product `E × E` of complex normed spaces with respect to a finite basis `b : Basis (Fin n) ℂ E`,
including base and fiber holomorphic and antiholomorphic partial derivatives (`partialZ`,
`partialZBar`, `partialW`, `partialWBar`), smoothness propagation, mixed second partial
commutativity (Schwarz symmetry for Wirtinger operators), product rules, holomorphicity vanishing,
conjugation identities, and holomorphic coordinate and fiber chain rules. All results are proved
under standard Lean axioms.

## Main declarations

- **Coordinate Wirtinger operators**: `ComplexFinsler.partialZ`, `ComplexFinsler.partialZBar`,
  `ComplexFinsler.partialW`, `ComplexFinsler.partialWBar`, and their `_def` / `_apply` / `_zero`
  API lemmas.
- **Smoothness & commutativity**: `ComplexFinsler.contDiffAt_partialZ`,
  `ComplexFinsler.contDiffAt_partialZBar`, `ComplexFinsler.contDiffAt_partialW`,
  `ComplexFinsler.contDiffAt_partialWBar`, `ComplexFinsler.partialZ_comm`,
  `ComplexFinsler.partialZBar_comm`, `ComplexFinsler.partialZ_partialZBar_comm`,
  `ComplexFinsler.partialW_comm`, `ComplexFinsler.partialWBar_comm`,
  `ComplexFinsler.partialW_partialWBar_comm`, `ComplexFinsler.partialZ_partialW_comm`,
  `ComplexFinsler.partialZ_partialWBar_comm`, `ComplexFinsler.partialZBar_partialW_comm`,
  `ComplexFinsler.partialZBar_partialWBar_comm`.
- **Product, conjugation & chain rules**: `ComplexFinsler.partialZ_mul`,
  `ComplexFinsler.partialZBar_mul`, `ComplexFinsler.partialW_mul`,
  `ComplexFinsler.partialWBar_mul`, `ComplexFinsler.partialZBar_eq_zero_of_differentiableAt`,
  `ComplexFinsler.partialWBar_eq_zero_of_differentiableAt`, `ComplexFinsler.conj_partialZ_ofReal`,
  `ComplexFinsler.conj_partialW_ofReal`, `ComplexFinsler.conj_partialZ`,
  `ComplexFinsler.conj_partialW`, `ComplexFinsler.partialW_comp_holomorphic`,
  `ComplexFinsler.partialWBar_comp_holomorphic`, `ComplexFinsler.partialW_fiberChange`,
  `ComplexFinsler.partialWBar_fiberChange`, `ComplexFinsler.partialZ_comp_holomorphic`,
  `ComplexFinsler.partialZBar_comp_holomorphic`.
- **Directional Wirtinger lemmas**: `ComplexFinsler.wirtingerDeriv_comp_holomorphic`,
  `ComplexFinsler.conjWirtingerDeriv_comp_holomorphic`,
  `ComplexFinsler.conj_wirtingerDeriv_eq_conjWirtingerDeriv_conj`.

## Source correspondence

- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Math. 1591,
  Springer, 1994, Chapter 2 (Sections 2.2–2.4).

## References

* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate Filter Function Module Set Topology
open scoped ContDiff

namespace ComplexFinsler

section CoordinateWirtinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic base Wirtinger partial derivative `∂f / ∂z^i` with respect to `b`. -/
@[expose]
noncomputable def partialZ {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    (f : E → E → ℂ) (z w : E) : ℂ :=
  TauCeti.wirtingerDeriv (fun z' ↦ f z' w) z (b i)

/-- Antiholomorphic base Wirtinger partial derivative `∂f / ∂\bar z^i` with respect to `b`. -/
@[expose]
noncomputable def partialZBar {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    (f : E → E → ℂ) (z w : E) : ℂ :=
  TauCeti.conjWirtingerDeriv (fun z' ↦ f z' w) z (b i)

/-- Holomorphic fiber Wirtinger partial derivative `∂f / ∂w^i` with respect to `b`. -/
@[expose]
noncomputable def partialW {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    (f : E → E → ℂ) (z w : E) : ℂ :=
  TauCeti.wirtingerDeriv (fun w' ↦ f z w') w (b i)

/-- Antiholomorphic fiber Wirtinger partial derivative `∂f / ∂\bar w^i` with respect to `b`. -/
@[expose]
noncomputable def partialWBar {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    (f : E → E → ℂ) (z w : E) : ℂ :=
  TauCeti.conjWirtingerDeriv (fun w' ↦ f z w') w (b i)

theorem partialZ_def {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ) :
    partialZ b i f = fun z w ↦ TauCeti.wirtingerDeriv (fun z' ↦ f z' w) z (b i) := rfl

theorem partialZBar_def {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ) :
    partialZBar b i f = fun z w ↦ TauCeti.conjWirtingerDeriv (fun z' ↦ f z' w) z (b i) := rfl

theorem partialW_def {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ) :
    partialW b i f = fun z w ↦ TauCeti.wirtingerDeriv (fun w' ↦ f z w') w (b i) := rfl

theorem partialWBar_def {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ) :
    partialWBar b i f = fun z w ↦ TauCeti.conjWirtingerDeriv (fun w' ↦ f z w') w (b i) := rfl

theorem partialZ_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ)
    (z w : E) :
    partialZ b i f z w = TauCeti.wirtingerDeriv (fun z' ↦ f z' w) z (b i) := rfl

theorem partialZBar_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ)
    (z w : E) :
    partialZBar b i f z w = TauCeti.conjWirtingerDeriv (fun z' ↦ f z' w) z (b i) := rfl

theorem partialW_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ)
    (z w : E) :
    partialW b i f z w = TauCeti.wirtingerDeriv (fun w' ↦ f z w') w (b i) := rfl

theorem partialWBar_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ)
    (z w : E) :
    partialWBar b i f z w = TauCeti.conjWirtingerDeriv (fun w' ↦ f z w') w (b i) := rfl

@[simp] theorem partialZ_zero {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (z w : E) :
    partialZ b i (fun _ _ ↦ 0) z w = 0 := by
  simp [partialZ_apply]

@[simp] theorem partialZBar_zero {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (z w : E) :
    partialZBar b i (fun _ _ ↦ 0) z w = 0 := by
  simp [partialZBar_apply]

@[simp] theorem partialW_zero {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (z w : E) :
    partialW b i (fun _ _ ↦ 0) z w = 0 := by
  simp [partialW_apply]

@[simp] theorem partialWBar_zero {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (z w : E) :
    partialWBar b i (fun _ _ ↦ 0) z w = 0 := by
  simp [partialWBar_apply]

private noncomputable def dirDeriv2 (f : E → E → ℂ) (d : E × E) (z w : E) : ℂ :=
  fderiv ℝ (Function.uncurry f) (z, w) d

private noncomputable def wirt2 (isConj : Bool) (f : E → E → ℂ) (d : E × E) (z w : E) : ℂ :=
  (2 : ℂ)⁻¹ • (dirDeriv2 f d z w + (if isConj then I else -I) • dirDeriv2 f (I • d) z w)

private theorem dirDeriv2_inl {f : E → E → ℂ} {z w v : E}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (z, w)) :
    dirDeriv2 f (v, 0) z w = fderiv ℝ (fun z' ↦ f z' w) z v := by
  have h := (hf.hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const w z))).fderiv
  have hcomp : (Function.uncurry f ∘ fun x ↦ (id x, w)) = fun z' ↦ f z' w := rfl
  rw [hcomp] at h; simpa [dirDeriv2] using (DFunLike.congr_fun h v).symm

private theorem dirDeriv2_inr {f : E → E → ℂ} {z w v : E}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (z, w)) :
    dirDeriv2 f (0, v) z w = fderiv ℝ (fun w' ↦ f z w') w v := by
  have h := (hf.hasFDerivAt.comp w
    ((hasFDerivAt_const z w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))).fderiv
  have hcomp : (Function.uncurry f ∘ Prod.mk z) = fun w' ↦ f z w' := rfl
  rw [hcomp] at h; simpa [dirDeriv2] using (DFunLike.congr_fun h v).symm

private theorem wirt2_add_dir (isConj : Bool) (f : E → E → ℂ) (z w : E) (d₁ d₂ : E × E) :
    wirt2 isConj f (d₁ + d₂) z w = wirt2 isConj f d₁ z w + wirt2 isConj f d₂ z w := by
  cases isConj <;> simp only [wirt2, dirDeriv2, smul_add, map_add, smul_eq_mul] <;> ring

private noncomputable def wirtOp (isZ isConj : Bool) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (i : Fin n) (f : E → E → ℂ) (z w : E) : ℂ :=
  match isZ, isConj with
  | true, false => partialZ b i f z w | true, true => partialZBar b i f z w
  | false, false => partialW b i f z w | false, true => partialWBar b i f z w

private def wirtDir (isZ : Bool) (v : E) : E × E := if isZ then (v, 0) else (0, v)

private theorem wirt2_dir_sum {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (isZ isConj : Bool)
    {f : E → E → ℂ} {z w : E} (hf : DifferentiableAt ℝ (Function.uncurry f) (z, w)) (u : E) :
    wirt2 isConj f (wirtDir isZ u) z w =
      ∑ i : Fin n, (if isConj then conj (b.repr u i) else b.repr u i) *
        wirtOp isZ isConj b i f z w := by
  cases isZ <;> cases isConj <;> dsimp [wirtDir, wirtOp]
  · have h1 : wirt2 false f (0, u) z w = TauCeti.wirtingerDeriv (fun w' ↦ f z w') w u := by
      rw [TauCeti.wirtingerDeriv_apply, wirt2, dirDeriv2_inr hf]
      have hI : (I • ((0 : E), u)) = (0, I • u) := by simp
      rw [hI, dirDeriv2_inr hf]; simp [sub_eq_add_neg]
    rw [h1]; nth_rw 1 [← b.sum_repr u]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul, smul_eq_mul, partialW_apply]
  · have h1 : wirt2 true f (0, u) z w = TauCeti.conjWirtingerDeriv (fun w' ↦ f z w') w u := by
      rw [TauCeti.conjWirtingerDeriv_apply, wirt2, dirDeriv2_inr hf]
      have hI : (I • ((0 : E), u)) = (0, I • u) := by simp
      rw [hI, dirDeriv2_inr hf]; simp
    rw [h1]; nth_rw 1 [← b.sum_repr u]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smulₛₗ, smul_eq_mul, partialWBar_apply]
  · have h1 : wirt2 false f (u, 0) z w = TauCeti.wirtingerDeriv (fun z' ↦ f z' w) z u := by
      rw [TauCeti.wirtingerDeriv_apply, wirt2, dirDeriv2_inl hf]
      have hI : (I • (u, (0 : E))) = (I • u, 0) := by simp
      rw [hI, dirDeriv2_inl hf]; simp [sub_eq_add_neg]
    rw [h1]; nth_rw 1 [← b.sum_repr u]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul, smul_eq_mul, partialZ_apply]
  · have h1 : wirt2 true f (u, 0) z w = TauCeti.conjWirtingerDeriv (fun z' ↦ f z' w) z u := by
      rw [TauCeti.conjWirtingerDeriv_apply, wirt2, dirDeriv2_inl hf]
      have hI : (I • (u, (0 : E))) = (I • u, 0) := by simp
      rw [hI, dirDeriv2_inl hf]; simp
    rw [h1]; nth_rw 1 [← b.sum_repr u]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smulₛₗ, smul_eq_mul, partialZBar_apply]

private theorem wirtOp_eq_wirt2 (isZ isConj : Bool) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (i : Fin n) {f : E → E → ℂ} {z w : E} (hf : DifferentiableAt ℝ (Function.uncurry f) (z, w)) :
    wirtOp isZ isConj b i f z w = wirt2 isConj f (wirtDir isZ (b i)) z w := by
  have h := (wirt2_dir_sum b isZ isConj hf (b i)).symm
  cases isConj <;> simpa [Basis.repr_self, Finsupp.single_apply] using h

private theorem contDiffAt_dirDeriv2 {f : E → E → ℂ} {z w : E} {m k : ℕ∞ω}
    (hf : ContDiffAt ℝ k (Function.uncurry f) (z, w)) (hmk : m + 1 ≤ k) (d : E × E) :
    ContDiffAt ℝ m (Function.uncurry (dirDeriv2 f d)) (z, w) := by
  have heq : Function.uncurry (dirDeriv2 f d) =
      fun q : E × E ↦ fderiv ℝ (Function.uncurry f) q d := funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]; exact (hf.fderiv_right hmk).clm_apply contDiffAt_const

private theorem contDiffAt_wirt2 (isConj : Bool) {f : E → E → ℂ} {z w : E} {m k : ℕ∞ω}
    (hf : ContDiffAt ℝ k (Function.uncurry f) (z, w)) (hmk : m + 1 ≤ k) (d : E × E) :
    ContDiffAt ℝ m (Function.uncurry (wirt2 isConj f d)) (z, w) := by
  have heq : Function.uncurry (wirt2 isConj f d) =
      fun q : E × E ↦ (2 : ℂ)⁻¹ • (Function.uncurry (dirDeriv2 f d) q +
        (if isConj then I else -I) • Function.uncurry (dirDeriv2 f (I • d)) q) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]
  exact ((contDiffAt_dirDeriv2 hf hmk d).add
    ((contDiffAt_dirDeriv2 hf hmk (I • d)).const_smul _)).const_smul (2 : ℂ)⁻¹

private theorem contDiffAt_wirtOp (isZ isConj : Bool) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (i : Fin n) {f : E → E → ℂ} {z w : E} {m k : ℕ∞ω}
    (hf : ContDiffAt ℝ k (Function.uncurry f) (z, w)) (hmk : m + 1 ≤ k) :
    ContDiffAt ℝ m (Function.uncurry (wirtOp isZ isConj b i f)) (z, w) := by
  have hk1 : (1 : ℕ∞ω) ≤ k := le_trans (by simp) hmk
  refine (contDiffAt_wirt2 isConj hf hmk (wirtDir isZ (b i))).congr_of_eventuallyEq ?_
  filter_upwards [((hf.of_le hk1).eventually (by norm_num)).mono
    fun q hq ↦ hq.differentiableAt (by norm_num)] with q hq
  exact wirtOp_eq_wirt2 isZ isConj b i hq

/-- Smoothness propagation for the holomorphic base Wirtinger partial derivative. -/
theorem contDiffAt_partialZ {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f : E → E → ℂ}
    {z w : E} {m k : ℕ∞ω} (hf : ContDiffAt ℝ k (Function.uncurry f) (z, w)) (hmk : m + 1 ≤ k) :
    ContDiffAt ℝ m (Function.uncurry (partialZ b i f)) (z, w) :=
  contDiffAt_wirtOp true false b i hf hmk

/-- Smoothness propagation for the antiholomorphic base Wirtinger partial derivative. -/
theorem contDiffAt_partialZBar {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f : E → E → ℂ}
    {z w : E} {m k : ℕ∞ω} (hf : ContDiffAt ℝ k (Function.uncurry f) (z, w)) (hmk : m + 1 ≤ k) :
    ContDiffAt ℝ m (Function.uncurry (partialZBar b i f)) (z, w) :=
  contDiffAt_wirtOp true true b i hf hmk

/-- Smoothness propagation for the holomorphic fiber Wirtinger partial derivative. -/
theorem contDiffAt_partialW {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f : E → E → ℂ}
    {z w : E} {m k : ℕ∞ω} (hf : ContDiffAt ℝ k (Function.uncurry f) (z, w)) (hmk : m + 1 ≤ k) :
    ContDiffAt ℝ m (Function.uncurry (partialW b i f)) (z, w) :=
  contDiffAt_wirtOp false false b i hf hmk

/-- Smoothness propagation for the antiholomorphic fiber Wirtinger partial derivative. -/
theorem contDiffAt_partialWBar {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f : E → E → ℂ}
    {z w : E} {m k : ℕ∞ω} (hf : ContDiffAt ℝ k (Function.uncurry f) (z, w)) (hmk : m + 1 ≤ k) :
    ContDiffAt ℝ m (Function.uncurry (partialWBar b i f)) (z, w) :=
  contDiffAt_wirtOp false true b i hf hmk

private theorem dirDeriv2_comm {f : E → E → ℂ} {z w : E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) (d₁ d₂ : E × E) :
    dirDeriv2 (dirDeriv2 f d₁) d₂ z w = dirDeriv2 (dirDeriv2 f d₂) d₁ z w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd (d : E × E) : HasFDerivAt (fun q : E × E ↦ fderiv ℝ (Function.uncurry f) q d)
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, w)).flip d) (z, w) := by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const d (z, w))
  have h1 : Function.uncurry (dirDeriv2 f d₁) =
      fun q : E × E ↦ fderiv ℝ (Function.uncurry f) q d₁ := funext fun ⟨_, _⟩ ↦ rfl
  have h2 : Function.uncurry (dirDeriv2 f d₂) =
      fun q : E × E ↦ fderiv ℝ (Function.uncurry f) q d₂ := funext fun ⟨_, _⟩ ↦ rfl
  simp only [dirDeriv2]; rw [h1, h2, (hd d₁).fderiv, (hd d₂).fderiv]
  exact hf.isSymmSndFDerivAt (by simp) d₂ d₁

private theorem dirDeriv2_wirt2 (isConj : Bool) {f : E → E → ℂ} {z w : E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) (a b : E × E) :
    dirDeriv2 (wirt2 isConj f a) b z w =
      (2 : ℂ)⁻¹ * (dirDeriv2 (dirDeriv2 f a) b z w +
        (if isConj then I else -I) * dirDeriv2 (dirDeriv2 f (I • a)) b z w) := by
  have hd (d : E × E) :=
    (contDiffAt_dirDeriv2 hf (m := 1) (by norm_num) d).differentiableAt (by norm_num)
  have hsmul : HasFDerivAt
      (fun q : E × E ↦ (2 : ℂ)⁻¹ • (Function.uncurry (dirDeriv2 f a) q +
        (if isConj then I else -I) • Function.uncurry (dirDeriv2 f (I • a)) q))
      ((2 : ℂ)⁻¹ • (fderiv ℝ (Function.uncurry (dirDeriv2 f a)) (z, w) +
        (if isConj then I else -I) • fderiv ℝ (Function.uncurry (dirDeriv2 f (I • a))) (z, w)))
      (z, w) :=
    ((hd a).hasFDerivAt.add
      ((hd (I • a)).hasFDerivAt.const_smul (if isConj then I else -I))).const_smul (2 : ℂ)⁻¹
  have heq : Function.uncurry (wirt2 isConj f a) =
      fun q : E × E ↦ (2 : ℂ)⁻¹ • (Function.uncurry (dirDeriv2 f a) q +
        (if isConj then I else -I) • Function.uncurry (dirDeriv2 f (I • a)) q) :=
    funext fun ⟨_, _⟩ ↦ rfl
  simp only [dirDeriv2]; rw [heq, hsmul.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]

private theorem wirt2_comm (c₁ c₂ : Bool) {f : E → E → ℂ} {z w : E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) (d₁ d₂ : E × E) :
    wirt2 c₁ (wirt2 c₂ f d₁) d₂ z w = wirt2 c₂ (wirt2 c₁ f d₂) d₁ z w := by
  simp only [wirt2, dirDeriv2_wirt2 _ hf, smul_eq_mul,
    dirDeriv2_comm hf d₁ d₂, dirDeriv2_comm hf (I • d₁) d₂,
    dirDeriv2_comm hf d₁ (I • d₂), dirDeriv2_comm hf (I • d₁) (I • d₂)]
  ring

private theorem wirtOp_comm (isZ₁ isConj₁ isZ₂ isConj₂ : Bool) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (i j : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    wirtOp isZ₁ isConj₁ b i (wirtOp isZ₂ isConj₂ b j f) z w =
      wirtOp isZ₂ isConj₂ b j (wirtOp isZ₁ isConj₁ b i f) z w := by
  have hdz : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ (Function.uncurry f) (z', w) :=
    (continuousAt_id.prodMk continuousAt_const).eventually
      (((hf.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono
        fun _ hq ↦ hq.differentiableAt (by norm_num))
  have hdw : ∀ᶠ w' in 𝓝 w, DifferentiableAt ℝ (Function.uncurry f) (z, w') :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (((hf.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono
        fun _ hq ↦ hq.differentiableAt (by norm_num))
  have hstep (cA zA cB zB : Bool) (p q : Fin n) :
      wirtOp zA cA b p (wirtOp zB cB b q f) z w =
        wirt2 cA (wirt2 cB f (wirtDir zB (b q))) (wirtDir zA (b p)) z w := by
    have hcd : DifferentiableAt ℝ (Function.uncurry (wirt2 cB f (wirtDir zB (b q)))) (z, w) :=
      (contDiffAt_wirt2 cB hf (m := 1) (by norm_num) (wirtDir zB (b q))).differentiableAt
        (by norm_num)
    cases zA <;> cases cA
    · have hev : (fun w' ↦ wirtOp zB cB b q f z w') =ᶠ[𝓝 w]
          (fun w' ↦ wirt2 cB f (wirtDir zB (b q)) z w') :=
        hdw.mono fun w' hw' ↦ wirtOp_eq_wirt2 zB cB b q hw'
      dsimp only [wirtOp]; rw [partialW_apply, hev.wirtingerDeriv_eq]
      exact wirtOp_eq_wirt2 false false b p hcd
    · have hev : (fun w' ↦ wirtOp zB cB b q f z w') =ᶠ[𝓝 w]
          (fun w' ↦ wirt2 cB f (wirtDir zB (b q)) z w') :=
        hdw.mono fun w' hw' ↦ wirtOp_eq_wirt2 zB cB b q hw'
      dsimp only [wirtOp]; rw [partialWBar_apply, hev.conjWirtingerDeriv_eq]
      exact wirtOp_eq_wirt2 false true b p hcd
    · have hev : (fun z' ↦ wirtOp zB cB b q f z' w) =ᶠ[𝓝 z]
          (fun z' ↦ wirt2 cB f (wirtDir zB (b q)) z' w) :=
        hdz.mono fun z' hz' ↦ wirtOp_eq_wirt2 zB cB b q hz'
      dsimp only [wirtOp]; rw [partialZ_apply, hev.wirtingerDeriv_eq]
      exact wirtOp_eq_wirt2 true false b p hcd
    · have hev : (fun z' ↦ wirtOp zB cB b q f z' w) =ᶠ[𝓝 z]
          (fun z' ↦ wirt2 cB f (wirtDir zB (b q)) z' w) :=
        hdz.mono fun z' hz' ↦ wirtOp_eq_wirt2 zB cB b q hz'
      dsimp only [wirtOp]; rw [partialZBar_apply, hev.conjWirtingerDeriv_eq]
      exact wirtOp_eq_wirt2 true true b p hcd
  rw [hstep, hstep]; exact wirt2_comm isConj₁ isConj₂ hf _ _

/-- Commutativity of holomorphic base Wirtinger partial derivatives. -/
theorem partialZ_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n) {f : E → E → ℂ}
    {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialZ b i (partialZ b j f) z w = partialZ b j (partialZ b i f) z w :=
  wirtOp_comm true false true false b i j hf

/-- Commutativity of antiholomorphic base Wirtinger partial derivatives. -/
theorem partialZBar_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n) {f : E → E → ℂ}
    {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialZBar b i (partialZBar b j f) z w = partialZBar b j (partialZBar b i f) z w :=
  wirtOp_comm true true true true b i j hf

/-- Commutativity of holomorphic and antiholomorphic base Wirtinger partial derivatives. -/
theorem partialZ_partialZBar_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialZ b i (partialZBar b j f) z w = partialZBar b j (partialZ b i f) z w :=
  wirtOp_comm true false true true b i j hf

/-- Commutativity of holomorphic fiber Wirtinger partial derivatives. -/
theorem partialW_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n) {f : E → E → ℂ}
    {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialW b i (partialW b j f) z w = partialW b j (partialW b i f) z w :=
  wirtOp_comm false false false false b i j hf

/-- Commutativity of antiholomorphic fiber Wirtinger partial derivatives. -/
theorem partialWBar_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n) {f : E → E → ℂ}
    {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialWBar b i (partialWBar b j f) z w = partialWBar b j (partialWBar b i f) z w :=
  wirtOp_comm false true false true b i j hf

/-- Commutativity of holomorphic and antiholomorphic fiber Wirtinger partial derivatives. -/
theorem partialW_partialWBar_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialW b i (partialWBar b j f) z w = partialWBar b j (partialW b i f) z w :=
  wirtOp_comm false false false true b i j hf

/-- Commutativity of holomorphic base and fiber Wirtinger partial derivatives. -/
theorem partialZ_partialW_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialZ b i (partialW b j f) z w = partialW b j (partialZ b i f) z w :=
  wirtOp_comm true false false false b i j hf

/-- Commutativity of holomorphic base and antiholomorphic fiber Wirtinger partial derivatives. -/
theorem partialZ_partialWBar_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialZ b i (partialWBar b j f) z w = partialWBar b j (partialZ b i f) z w :=
  wirtOp_comm true false false true b i j hf

/-- Commutativity of antiholomorphic base and holomorphic fiber Wirtinger partial derivatives. -/
theorem partialZBar_partialW_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialZBar b i (partialW b j f) z w = partialW b j (partialZBar b i f) z w :=
  wirtOp_comm true true false false b i j hf

/-- Commutativity of antiholomorphic base and fiber Wirtinger partial derivatives. -/
theorem partialZBar_partialWBar_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i j : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (z, w)) :
    partialZBar b i (partialWBar b j f) z w = partialWBar b j (partialZBar b i f) z w :=
  wirtOp_comm true true false true b i j hf

/-- Holomorphic chain rule for the directional Wirtinger derivative. -/
theorem wirtingerDeriv_comp_holomorphic {V₁ V₂ W : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {g : V₂ → W} {φ : V₁ → V₂} {x : V₁}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℂ φ x) (v : V₁) :
    TauCeti.wirtingerDeriv (g ∘ φ) x v = TauCeti.wirtingerDeriv g (φ x) (fderiv ℂ φ x v) := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    fderiv_comp x hg (hφ.restrictScalars ℝ), hφ.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]

/-- Holomorphic chain rule for the directional conjugate Wirtinger derivative. -/
theorem conjWirtingerDeriv_comp_holomorphic {V₁ V₂ W : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {g : V₂ → W} {φ : V₁ → V₂} {x : V₁}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℂ φ x) (v : V₁) :
    TauCeti.conjWirtingerDeriv (g ∘ φ) x v =
      TauCeti.conjWirtingerDeriv g (φ x) (fderiv ℂ φ x v) := by
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    fderiv_comp x hg (hφ.restrictScalars ℝ), hφ.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]

/-- Product rule for `partialZ`. -/
theorem partialZ_mul {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f g : E → E → ℂ}
    {z w : E} (hf : DifferentiableAt ℝ (fun z' ↦ f z' w) z)
    (hg : DifferentiableAt ℝ (fun z' ↦ g z' w) z) :
    partialZ b i (fun z' w' ↦ f z' w' * g z' w') z w =
      f z w * partialZ b i g z w + partialZ b i f z w * g z w := by
  simpa [partialZ_apply, smul_eq_mul, mul_comm] using
    TauCeti.wirtingerDeriv_smul_apply hf hg (b i)

/-- Product rule for `partialZBar`. -/
theorem partialZBar_mul {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f g : E → E → ℂ}
    {z w : E} (hf : DifferentiableAt ℝ (fun z' ↦ f z' w) z)
    (hg : DifferentiableAt ℝ (fun z' ↦ g z' w) z) :
    partialZBar b i (fun z' w' ↦ f z' w' * g z' w') z w =
      f z w * partialZBar b i g z w + partialZBar b i f z w * g z w := by
  simpa [partialZBar_apply, smul_eq_mul, mul_comm] using
    TauCeti.conjWirtingerDeriv_smul_apply hf hg (b i)

/-- Product rule for `partialW`. -/
theorem partialW_mul {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f g : E → E → ℂ}
    {z w : E} (hf : DifferentiableAt ℝ (fun w' ↦ f z w') w)
    (hg : DifferentiableAt ℝ (fun w' ↦ g z w') w) :
    partialW b i (fun z' w' ↦ f z' w' * g z' w') z w =
      f z w * partialW b i g z w + partialW b i f z w * g z w := by
  simpa [partialW_apply, smul_eq_mul, mul_comm] using
    TauCeti.wirtingerDeriv_smul_apply hf hg (b i)

/-- Product rule for `partialWBar`. -/
theorem partialWBar_mul {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {f g : E → E → ℂ}
    {z w : E} (hf : DifferentiableAt ℝ (fun w' ↦ f z w') w)
    (hg : DifferentiableAt ℝ (fun w' ↦ g z w') w) :
    partialWBar b i (fun z' w' ↦ f z' w' * g z' w') z w =
      f z w * partialWBar b i g z w + partialWBar b i f z w * g z w := by
  simpa [partialWBar_apply, smul_eq_mul, mul_comm] using
    TauCeti.conjWirtingerDeriv_smul_apply hf hg (b i)

/-- Vanishing of `partialZBar` for functions holomorphic in the base variable. -/
theorem partialZBar_eq_zero_of_differentiableAt {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : DifferentiableAt ℂ (fun z' ↦ f z' w) z) :
    partialZBar b i f z w = 0 := by
  rw [partialZBar_apply, hf.conjWirtingerDeriv_eq_zero]; rfl

/-- Vanishing of `partialWBar` for functions holomorphic in the fiber variable. -/
theorem partialWBar_eq_zero_of_differentiableAt {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    {f : E → E → ℂ} {z w : E} (hf : DifferentiableAt ℂ (fun w' ↦ f z w') w) :
    partialWBar b i f z w = 0 := by
  rw [partialWBar_apply, hf.conjWirtingerDeriv_eq_zero]; rfl

/-- Conjugation symmetry between `partialZ` and `partialZBar` for real-valued functions. -/
theorem conj_partialZ_ofReal {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    (f : E → E → ℝ) (z w : E) : conj (partialZ b i (fun z' w' ↦ (f z' w' : ℂ)) z w) =
      partialZBar b i (fun z' w' ↦ (f z' w' : ℂ)) z w :=
  (TauCeti.conjWirtingerDeriv_ofReal_comp_apply (fun z' ↦ f z' w) z (b i)).symm

/-- Conjugation symmetry between `partialW` and `partialWBar` for real-valued functions. -/
theorem conj_partialW_ofReal {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n)
    (f : E → E → ℝ) (z w : E) : conj (partialW b i (fun z' w' ↦ (f z' w' : ℂ)) z w) =
      partialWBar b i (fun z' w' ↦ (f z' w' : ℂ)) z w :=
  (TauCeti.conjWirtingerDeriv_ofReal_comp_apply (fun w' ↦ f z w') w (b i)).symm

private theorem fderiv_conj_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V → ℂ) (x v : V) : fderiv ℝ (fun y ↦ conj (g y)) x v = conj (fderiv ℝ g x v) := by
  let cCLM : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  let cSymm : ℂ →L[ℝ] ℂ := (Complex.conjCLE.symm : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  by_cases hg : DifferentiableAt ℝ g x
  · exact (cCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv ▸ rfl
  · have hid : (⇑cSymm ∘ fun y ↦ conj (g y)) = g :=
      funext fun y ↦ Complex.conjCLE.symm_apply_apply (g y)
    have hng : ¬ DifferentiableAt ℝ (fun y ↦ conj (g y)) x := fun h ↦ by
      have hd := (cSymm.hasFDerivAt.comp x h.hasFDerivAt).differentiableAt
      rw [hid] at hd; exact hg hd
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]; simp

/-- Complex conjugation commutes with directional Wirtinger differentiation up to bar. -/
theorem conj_wirtingerDeriv_eq_conjWirtingerDeriv_conj {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (g : V → ℂ) (x v : V) :
    conj (TauCeti.wirtingerDeriv g x v) =
      TauCeti.conjWirtingerDeriv (fun y ↦ conj (g y)) x v := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    fderiv_conj_apply g x v, fderiv_conj_apply g x (I • v)]
  apply Complex.ext <;> simp

/-- Conjugation identity for `partialZ`. -/
theorem conj_partialZ {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ)
    (z w : E) : conj (partialZ b i f z w) = partialZBar b i (fun z' w' ↦ conj (f z' w')) z w :=
  conj_wirtingerDeriv_eq_conjWirtingerDeriv_conj (fun z' ↦ f z' w) z (b i)

/-- Conjugation identity for `partialW`. -/
theorem conj_partialW {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (i : Fin n) (f : E → E → ℂ)
    (z w : E) : conj (partialW b i f z w) = partialWBar b i (fun z' w' ↦ conj (f z' w')) z w :=
  conj_wirtingerDeriv_eq_conjWirtingerDeriv_conj (fun w' ↦ f z w') w (b i)

/-- Chain rule for `partialW` under `(z, w) ↦ (φ z, L z w)`. -/
theorem partialW_comp_holomorphic {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (b' : Module.Basis (Fin m) ℂ E) (k : Fin m)
    (φ : E → E) (L : E → E →L[ℂ] E) (f : E → E → ℂ) (z w : E)
    (hf : DifferentiableAt ℝ (f (φ z)) (L z w)) :
    partialW b' k (fun z' w' ↦ f (φ z') (L z' w')) z w =
      ∑ i : Fin n, b.repr (L z (b' k)) i * partialW b i f (φ z) (L z w) := by
  rw [partialW_apply]
  have hc := wirtingerDeriv_comp_holomorphic (g := f (φ z)) (φ := L z) hf (L z).differentiableAt
    (b' k)
  simp only [Function.comp_def] at hc; rw [hc, (L z).fderiv]
  nth_rw 1 [← b.sum_repr (L z (b' k))]; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, partialW_apply]

/-- Chain rule for `partialWBar` under `(z, w) ↦ (φ z, L z w)`. -/
theorem partialWBar_comp_holomorphic {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (b' : Module.Basis (Fin m) ℂ E) (k : Fin m)
    (φ : E → E) (L : E → E →L[ℂ] E) (f : E → E → ℂ) (z w : E)
    (hf : DifferentiableAt ℝ (f (φ z)) (L z w)) :
    partialWBar b' k (fun z' w' ↦ f (φ z') (L z' w')) z w =
      ∑ i : Fin n, conj (b.repr (L z (b' k)) i) * partialWBar b i f (φ z) (L z w) := by
  rw [partialWBar_apply]
  have hc := conjWirtingerDeriv_comp_holomorphic (g := f (φ z)) (φ := L z) hf
    (L z).differentiableAt (b' k)
  simp only [Function.comp_def] at hc; rw [hc, (L z).fderiv]
  nth_rw 1 [← b.sum_repr (L z (b' k))]; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, smul_eq_mul, partialWBar_apply]

private noncomputable def fiberChangeCLM [FiniteDimensional ℂ E] {m : ℕ}
    (b' : Module.Basis (Fin m) ℂ E) (A : Fin m → E → E) (z : E) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (∑ j : Fin m, (b'.coord j).smulRight (A j z))

private theorem fiberChangeCLM_apply [FiniteDimensional ℂ E] {m : ℕ}
    (b' : Module.Basis (Fin m) ℂ E) (A : Fin m → E → E) (z u : E) :
    fiberChangeCLM b' A z u = ∑ j : Fin m, b'.repr u j • A j z := by
  simp [fiberChangeCLM, LinearMap.smulRight_apply, Basis.coord_apply]

/-- Chain rule for `partialW` under a holomorphic fiber change `w ↦ ∑ j, b'.repr w j • A j z`. -/
theorem partialW_fiberChange [FiniteDimensional ℂ E] {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (b' : Module.Basis (Fin m) ℂ E) (k : Fin m)
    (A : Fin m → E → E) (f : E → E → ℂ) (z u : E)
    (hf : DifferentiableAt ℝ (f z) (∑ j, b'.repr u j • A j z)) :
    partialW b' k (fun z' u' ↦ f z' (∑ j, b'.repr u' j • A j z')) z u =
      ∑ i : Fin n, b.repr (A k z) i * partialW b i f z (∑ j, b'.repr u j • A j z) := by
  simpa [fiberChangeCLM_apply, Basis.repr_self, Finsupp.single_apply] using
    partialW_comp_holomorphic b b' k id (fiberChangeCLM b' A) f z u
      (by simpa [fiberChangeCLM_apply] using hf)

/-- Chain rule for `partialWBar` under a holomorphic fiber change
`w ↦ ∑ j, b'.repr w j • A j z`. -/
theorem partialWBar_fiberChange [FiniteDimensional ℂ E] {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (b' : Module.Basis (Fin m) ℂ E) (k : Fin m)
    (A : Fin m → E → E) (f : E → E → ℂ) (z u : E)
    (hf : DifferentiableAt ℝ (f z) (∑ j, b'.repr u j • A j z)) :
    partialWBar b' k (fun z' u' ↦ f z' (∑ j, b'.repr u' j • A j z')) z u =
      ∑ i : Fin n, conj (b.repr (A k z) i) * partialWBar b i f z (∑ j, b'.repr u j • A j z) := by
  simpa [fiberChangeCLM_apply, Basis.repr_self, Finsupp.single_apply] using
    partialWBar_comp_holomorphic b b' k id (fiberChangeCLM b' A) f z u
      (by simpa [fiberChangeCLM_apply] using hf)

private theorem wirtOp_Z_comp_holomorphic (isConj : Bool) {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (b' : Module.Basis (Fin m) ℂ E) (k : Fin m)
    (φ : E → E) (L : E → E →L[ℂ] E) (f : E → E → ℂ) (z w : E)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (φ z, L z w))
    (hφ : DifferentiableAt ℂ φ z) (hL : DifferentiableAt ℂ L z) :
    wirtOp true isConj b' k (fun z' w' ↦ f (φ z') (L z' w')) z w =
      ∑ i : Fin n, (if isConj then conj (b.repr (fderiv ℂ φ z (b' k)) i)
        else b.repr (fderiv ℂ φ z (b' k)) i) * wirtOp true isConj b i f (φ z) (L z w) +
      ∑ i : Fin n, (if isConj then conj (b.repr (fderiv ℂ L z (b' k) w) i)
        else b.repr (fderiv ℂ L z (b' k) w) i) * wirtOp false isConj b i f (φ z) (L z w) := by
  let ψ : E → E × E := fun z' ↦ (φ z', L z' w)
  let Dψ : E →L[ℂ] E × E :=
    (fderiv ℂ φ z).prod ((ContinuousLinearMap.apply ℂ E w).comp (fderiv ℂ L z))
  have hψ : HasFDerivAt ψ Dψ z :=
    hφ.hasFDerivAt.prodMk ((ContinuousLinearMap.apply ℂ E w).hasFDerivAt.comp z hL.hasFDerivAt)
  have hsplit : (fderiv ℂ φ z (b' k), fderiv ℂ L z (b' k) w) =
      wirtDir true (fderiv ℂ φ z (b' k)) + wirtDir false (fderiv ℂ L z (b' k) w) := by
    ext <;> simp [wirtDir]
  have hψ_eq : (fun x ↦ Function.uncurry f (ψ x)) = fun z' ↦ f (φ z') (L z' w) := rfl
  cases isConj
  · simp only [wirtOp, partialZ_apply, Bool.false_eq_true, ↓reduceIte]
    have hc := wirtingerDeriv_comp_holomorphic (g := Function.uncurry f) (φ := ψ) hf
      hψ.differentiableAt (b' k)
    simp only [Function.comp_def] at hc; rw [hψ_eq] at hc; rw [hc, hψ.fderiv]
    have h1 : TauCeti.wirtingerDeriv (Function.uncurry f) (ψ z) (Dψ (b' k)) =
        wirt2 false f (fderiv ℂ φ z (b' k), fderiv ℂ L z (b' k) w) (φ z) (L z w) := by
      rw [TauCeti.wirtingerDeriv_apply, wirt2, dirDeriv2, dirDeriv2]; simp [sub_eq_add_neg]; rfl
    rw [h1, hsplit, wirt2_add_dir, wirt2_dir_sum b true false hf, wirt2_dir_sum b false false hf]
    simp [wirtOp, partialZ_apply]
  · simp only [wirtOp, partialZBar_apply, ↓reduceIte]
    have hc := conjWirtingerDeriv_comp_holomorphic (g := Function.uncurry f) (φ := ψ) hf
      hψ.differentiableAt (b' k)
    simp only [Function.comp_def] at hc; rw [hψ_eq] at hc; rw [hc, hψ.fderiv]
    have h1 : TauCeti.conjWirtingerDeriv (Function.uncurry f) (ψ z) (Dψ (b' k)) =
        wirt2 true f (fderiv ℂ φ z (b' k), fderiv ℂ L z (b' k) w) (φ z) (L z w) := by
      rw [TauCeti.conjWirtingerDeriv_apply, wirt2, dirDeriv2, dirDeriv2]; simp; rfl
    rw [h1, hsplit, wirt2_add_dir, wirt2_dir_sum b true true hf, wirt2_dir_sum b false true hf]
    simp [wirtOp, partialZBar_apply]

/-- Chain rule for `partialZ` under `(z, w) ↦ (φ z, L z w)`. -/
theorem partialZ_comp_holomorphic {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (b' : Module.Basis (Fin m) ℂ E) (k : Fin m)
    (φ : E → E) (L : E → E →L[ℂ] E) (f : E → E → ℂ) (z w : E)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (φ z, L z w))
    (hφ : DifferentiableAt ℂ φ z) (hL : DifferentiableAt ℂ L z) :
    partialZ b' k (fun z' w' ↦ f (φ z') (L z' w')) z w =
      ∑ i : Fin n, b.repr (fderiv ℂ φ z (b' k)) i * partialZ b i f (φ z) (L z w) +
        ∑ i : Fin n, b.repr (fderiv ℂ L z (b' k) w) i * partialW b i f (φ z) (L z w) := by
  simpa [wirtOp] using wirtOp_Z_comp_holomorphic false b b' k φ L f z w hf hφ hL

/-- Chain rule for `partialZBar` under `(z, w) ↦ (φ z, L z w)`. -/
theorem partialZBar_comp_holomorphic {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (b' : Module.Basis (Fin m) ℂ E) (k : Fin m)
    (φ : E → E) (L : E → E →L[ℂ] E) (f : E → E → ℂ) (z w : E)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (φ z, L z w))
    (hφ : DifferentiableAt ℂ φ z) (hL : DifferentiableAt ℂ L z) :
    partialZBar b' k (fun z' w' ↦ f (φ z') (L z' w')) z w =
      ∑ i : Fin n, conj (b.repr (fderiv ℂ φ z (b' k)) i) * partialZBar b i f (φ z) (L z w) +
        ∑ i : Fin n, conj (b.repr (fderiv ℂ L z (b' k) w) i) *
          partialWBar b i f (φ z) (L z w) := by
  simpa [wirtOp] using wirtOp_Z_comp_holomorphic true b b' k φ L f z w hf hφ hL

end CoordinateWirtinger

end ComplexFinsler
