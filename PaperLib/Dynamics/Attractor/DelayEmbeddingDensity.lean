/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.PeriodicPointGenericity
public import PaperLib.Dynamics.Attractor.ReconstructionContinuity
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Dynamics.Attractor.DifferentialEmbeddingDensity
import PaperLib.Dynamics.Attractor.LocalPerturbation
import PaperLib.Dynamics.Attractor.ParametricAvoidance
import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Observable Density for Discrete Takens Delay Embeddings

This module proves the fixed-diffeomorphism observable density theorem for discrete Takens delay
embeddings on a compact Hausdorff boundaryless smooth manifold `M`, completely under standard Lean
axioms.

Given a smooth diffeomorphism `φ : M ≃ₘ^∞⟮I, I⟯ M` whose periodic points up to period
`4 * finrank ℝ E` are nondegenerate and admit cyclic return covectors (`HasGenericPeriodicPoints`),
the smooth scalar observables `h : C^∞⟮I, M; ℝ⟯` whose `(2 * finrank ℝ E + 1)`-step delay
reconstruction map `delayTupleMap φ h (2 * finrank ℝ E + 1)` is a smooth embedding form a dense
subset in the weak Whitney `C^∞` topology.

## Main results

* `Dynamics.injective_mfderiv_delayTuple_of_orbit_covectors`: at a periodic point `x` of period
  `p ≥ 1`, injectivity of the shifted `m`-step orbit-observation map built from the pulled-back
  covectors `β r = (mvfderiv I h (φ^[r] x)) ∘ d(φ^[r])_x` and return differential
  `A = d(φ^[p])_x` implies injectivity of `mfderiv` of `delayTupleMap φ h m` at `φ^[j] x`.
* `Dynamics.dense_observable_delayTuple_isSmoothEmbedding`: fixed-diffeomorphism observable
  density for smooth `(2 * dim M + 1)`-step delay embeddings in the weak Whitney `C^∞` topology.

## References

* F. Takens, *Detecting strange attractors in turbulence*, in Dynamical Systems and Turbulence,
  Warwick 1980, Lecture Notes in Math. 898, Springer, 1981, pp. 366–381.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

namespace Dynamics

/-! ### Periodic-Orbit Differentials and Delay Immersion Criterion -/

section PeriodicOrbitDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma mdifferentiable_diffeo_iterate (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) :
    MDifferentiable I I (φ^[k]) := by
  rw [← Diffeomorph.coe_pow φ k]
  exact (φ ^ k).contMDiff.mdifferentiable (by simp)

private lemma mfderiv_diffeo_iterate_comp_symm (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) (x : M) :
    (mfderiv I I ((φ ^ k).symm) (φ^[k] x)).comp (mfderiv I I (φ^[k]) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have h1 := mfderiv_comp x ((φ ^ k).symm.contMDiff.mdifferentiableAt (by simp))
    ((φ ^ k).contMDiff.mdifferentiableAt (by simp))
  have hid : (⇑(φ ^ k).symm) ∘ (⇑(φ ^ k)) = id := funext (φ ^ k).symm_apply_apply
  rw [hid, mfderiv_id, Diffeomorph.coe_pow] at h1
  exact h1.symm

private lemma mfderiv_diffeo_symm_comp_iterate (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) (x : M) :
    (mfderiv I I (φ^[k]) x).comp (mfderiv I I ((φ ^ k).symm) (φ^[k] x)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (φ^[k] x)) := by
  have h1 := mfderiv_comp (φ^[k] x) ((φ ^ k).contMDiff.mdifferentiableAt (by simp))
    ((φ ^ k).symm.contMDiff.mdifferentiableAt (by simp))
  have hsymm : (φ ^ k).symm (φ^[k] x) = x := by
    rw [← Diffeomorph.coe_pow φ k]; exact (φ ^ k).symm_apply_apply x
  have hid : (⇑(φ ^ k)) ∘ (⇑(φ ^ k).symm) = id := funext (φ ^ k).apply_symm_apply
  rw [hid, mfderiv_id, hsymm, Diffeomorph.coe_pow] at h1
  exact h1.symm

private lemma mfderiv_iterate_mul (φ : M ≃ₘ^∞⟮I, I⟯ M) {x : M} {p : ℕ} (hx : φ^[p] x = x)
    (q : ℕ) :
    let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
    let B : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[q * p]) x
    φ^[q * p] x = x ∧ B = A ^ q := by
  intro A
  induction q with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [zero_mul, Function.iterate_zero, pow_zero]; exact mfderiv_id
  | succ q ih =>
    have hmul : (q + 1) * p = p + q * p := by ring
    refine ⟨by rw [hmul, Function.iterate_add_apply, ih.1, hx], ?_⟩
    have hcomp := mfderiv_comp x ((mdifferentiable_diffeo_iterate φ p) (φ^[q * p] x))
      ((mdifferentiable_diffeo_iterate φ (q * p)) x)
    ext v
    have hiter : (φ^[(q + 1) * p] : M → M) = φ^[p] ∘ φ^[q * p] := by
      rw [hmul, Function.iterate_add]
    change mfderiv I I (φ^[(q + 1) * p]) x v = (A ^ (q + 1)) v
    rw [hiter, DFunLike.congr_fun hcomp v, ContinuousLinearMap.comp_apply, pow_succ']
    change mfderiv I I (φ^[p]) (φ^[q * p] x) (mfderiv I I (φ^[q * p]) x v) = A ((A ^ q) v)
    rw [show mfderiv I I (φ^[q * p]) x v = (A ^ q) v from DFunLike.congr_fun ih.2 v, ih.1]; rfl

private lemma mfderiv_delayTupleMap_coord (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯)
    (m : ℕ) (x : M) (k : Fin m) (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h m) x v).ofLp k =
      mvfderiv I (fun z ↦ h (φ^[k.val] z)) x v := by
  set P : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hcomp_fn : (P : EuclideanSpace ℝ (Fin m) → ℝ) ∘ (delayTupleMap φ h m) =
      fun z ↦ h (φ^[k.val] z) := funext fun z ↦ by simp [P, delayTupleMap_apply]
  have hchain := mvfderiv_comp_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (I' := I) x
    P.differentiableAt.mdifferentiableAt
    ((delayTupleMap φ h m).contMDiff.mdifferentiable (by simp) x) v
  rw [hcomp_fn, mvfderiv_eq_fderiv, P.fderiv] at hchain
  exact hchain.symm

/-- At a periodic point `x` of period `p ≥ 1` of a smooth diffeomorphism `φ`, if the shifted
`m`-step orbit-observation map associated with the pulled-back covectors
`β r = (mvfderiv I h (φ^[r] x)) ∘ d(φ^[r])_x` and return differential `A = d(φ^[p])_x` is
injective, then `delayTupleMap φ h m` has injective manifold differential at `φ^[j] x`. -/
theorem injective_mfderiv_delayTuple_of_orbit_covectors
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) {x : M} {p : ℕ}
    (hp : 1 ≤ p) (hfp : φ^[p] x = x) {m : ℕ} (j : Fin p)
    (hinj :
      let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
      let β : Fin p → (TangentSpace I x →L[ℝ] ℝ) := fun r ↦
        (mvfderiv I (h : M → ℝ) (φ^[r.val] x)).comp (mfderiv I I (φ^[r.val]) x)
      Function.Injective (fun v : TangentSpace I x ↦ fun k : Fin m ↦
        β ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩ ((A ^ ((j.val + k.val) / p)) v))) :
    Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h m) (φ^[j.val] x)) := by
  set A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
  set β : Fin p → (TangentSpace I x →L[ℝ] ℝ) := fun r ↦
    (mvfderiv I (h : M → ℝ) (φ^[r.val] x)).comp (mfderiv I I (φ^[r.val]) x)
  set Tj : TangentSpace I x →L[ℝ] TangentSpace I (φ^[j.val] x) := mfderiv I I (φ^[j.val]) x
  set TjInv : TangentSpace I (φ^[j.val] x) →L[ℝ] TangentSpace I x :=
    mfderiv I I ((φ ^ j.val).symm) (φ^[j.val] x)
  have hTj_right : Tj.comp TjInv = ContinuousLinearMap.id ℝ (TangentSpace I (φ^[j.val] x)) :=
    mfderiv_diffeo_symm_comp_iterate φ j.val x
  have hcoord : ∀ (k : Fin m) (v : TangentSpace I x),
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h m) (φ^[j.val] x) (Tj v)).ofLp k =
        β ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩ ((A ^ ((j.val + k.val) / p)) v) := by
    intro k v
    rw [mfderiv_delayTupleMap_coord]
    set q : ℕ := (j.val + k.val) / p
    set r : ℕ := (j.val + k.val) % p
    have hdiv : r + q * p = k.val + j.val := by
      have hdm : q * p + r = j.val + k.val := Nat.div_add_mod' (j.val + k.val) p
      omega
    have hmul := mfderiv_iterate_mul φ hfp q
    have hcomp_iter : (φ^[k.val] : M → M) ∘ (φ^[j.val] : M → M) =
        (φ^[r] : M → M) ∘ (φ^[q * p] : M → M) := by
      rw [← Function.iterate_add, ← Function.iterate_add, hdiv]
    have hmd_hk : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ h (φ^[k.val] z)) (φ^[j.val] x) :=
      ((h.contMDiff.mdifferentiable (by simp)) _).comp (φ^[j.val] x)
        ((mdifferentiable_diffeo_iterate φ k.val) (φ^[j.val] x))
    have h1 := mvfderiv_comp_apply (I := I) (I' := I) x hmd_hk
      ((mdifferentiable_diffeo_iterate φ j.val) x) v
    have hfn_eq : (fun z ↦ h (φ^[k.val] z)) ∘ (φ^[j.val] : M → M) =
        (h : M → ℝ) ∘ ((φ^[r] : M → M) ∘ (φ^[q * p] : M → M)) :=
      funext fun z ↦ congrArg (h : M → ℝ) (congrFun hcomp_iter z)
    rw [hfn_eq] at h1
    have hmd_rqp : MDifferentiableAt I I ((φ^[r] : M → M) ∘ (φ^[q * p] : M → M)) x :=
      ((mdifferentiable_diffeo_iterate φ r) (φ^[q * p] x)).comp x
        ((mdifferentiable_diffeo_iterate φ (q * p)) x)
    have h2 := mvfderiv_comp_apply (I := I) (I' := I) x
      ((h.contMDiff.mdifferentiable (by simp)) _) hmd_rqp v
    have h3 := mfderiv_comp x ((mdifferentiable_diffeo_iterate φ r) (φ^[q * p] x))
      ((mdifferentiable_diffeo_iterate φ (q * p)) x)
    have hact : mfderiv I I ((φ^[r] : M → M) ∘ (φ^[q * p] : M → M)) x v =
        mfderiv I I (φ^[r]) x ((A ^ q) v) := by
      rw [DFunLike.congr_fun h3 v, ContinuousLinearMap.comp_apply,
        show mfderiv I I (φ^[q * p]) x v = (A ^ q) v from DFunLike.congr_fun hmul.2 v, hmul.1]
    have hrqp_pt : ((φ^[r] : M → M) ∘ (φ^[q * p] : M → M)) x = φ^[r] x := by simp [hmul.1]
    rw [← h1, h2, hact, hrqp_pt]; rfl
  intro w₁ w₂ hw
  have hw1 : Tj (TjInv w₁) = w₁ := DFunLike.congr_fun hTj_right w₁
  have hw2 : Tj (TjInv w₂) = w₂ := DFunLike.congr_fun hTj_right w₂
  have hv : TjInv w₁ = TjInv w₂ := by
    apply hinj; funext k
    change β ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩
        ((A ^ ((j.val + k.val) / p)) (TjInv w₁)) =
      β ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩
        ((A ^ ((j.val + k.val) / p)) (TjInv w₂))
    rw [← hcoord k (TjInv w₁), ← hcoord k (TjInv w₂), hw1, hw2, hw]
  rw [← hw1, ← hw2, hv]

end PeriodicOrbitDifferential

/-! ### Auxiliary Topology, Linear Algebra, and Shift-Surjectivity Helpers -/

section AuxHelpers

private lemma exists_mem_open_forall_finset {α ι : Type*} [TopologicalSpace α]
    {P : ι → α → Prop} {U : Set α} (hU : IsOpen U) {a₀ : α} (ha₀ : a₀ ∈ U)
    (hopen : ∀ i, IsOpen {a | P i a})
    (hclean : ∀ i, ∀ a, ∀ V : Set α, IsOpen V → a ∈ V → ∃ a' ∈ V, P i a')
    (s : Finset ι) : ∃ a ∈ U, ∀ i ∈ s, P i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a₀, ha₀, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨a, haU, hat⟩ := ih
    let V : Set α := U ∩ ⋂ j ∈ t, {b | P j b}
    obtain ⟨a', ha'V, ha'i⟩ := hclean i a V
      (hU.inter (isOpen_biInter_finset fun j _ ↦ hopen j)) ⟨haU, mem_iInter₂.mpr hat⟩
    refine ⟨a', ha'V.1, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjt
    · exact ha'i
    · exact mem_iInter₂.mp ha'V.2 j hjt

private lemma exists_pairwiseDisjoint_open_nhds {X : Type*} [TopologicalSpace X] [T2Space X]
    (Z : Finset X) :
    ∃ U : X → Set X,
      (∀ z ∈ Z, IsOpen (U z) ∧ z ∈ U z) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → Disjoint (U z₁) (U z₂)) := by
  classical
  have hsep : ∀ z₁ z₂ : X, ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ z₁ ∈ A ∧ z₂ ∈ B ∧ (z₁ ≠ z₂ → Disjoint A B) := fun z₁ z₂ ↦ by
    by_cases h : z₁ = z₂
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, mem_univ _, mem_univ _,
        fun hne ↦ (hne h).elim⟩
    · obtain ⟨A, B, hA, hB, hz₁, hz₂, hdisj⟩ := t2_separation h
      exact ⟨A, B, hA, hB, hz₁, hz₂, fun _ ↦ hdisj⟩
  choose A B hA_open hB_open hA_mem hB_mem hAB_disj using hsep
  refine ⟨fun z ↦ (⋂ w ∈ Z, A z w) ∩ (⋂ w ∈ Z, B w z), fun z _ ↦
    ⟨(isOpen_biInter_finset fun w _ ↦ hA_open z w).inter
        (isOpen_biInter_finset fun w _ ↦ hB_open w z),
      ⟨mem_iInter₂.mpr fun w _ ↦ hA_mem z w, mem_iInter₂.mpr fun w _ ↦ hB_mem w z⟩⟩,
    fun z₁ hz₁ z₂ hz₂ hne ↦ (hAB_disj z₁ z₂ hne).mono
      (inter_subset_left.trans (biInter_subset_of_mem hz₂))
      (inter_subset_right.trans (biInter_subset_of_mem hz₁))⟩

private noncomputable def matrixCLM {ι κ : Type*} [Fintype ι]
    (c : κ → ι → ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a j ↦ ∑ p : ι, a p * c j p
      map_add' := fun a b ↦ funext fun j ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ funext fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }

private lemma matrixCLM_apply {ι κ : Type*} [Fintype ι]
    (c : κ → ι → ℝ) (a : ι → ℝ) (j : κ) :
    matrixCLM c a j = ∑ p : ι, a p * c j p := rfl

private lemma differentiableOn_matrixCLM {Z ι κ : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι] [Finite κ]
    {U : Set Z} {c : Z → κ → ι → ℝ} (hc : ∀ j p, DifferentiableOn ℝ (fun q ↦ c q j p) U) :
    DifferentiableOn ℝ (fun q ↦ matrixCLM (c q)) U := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let E_clm : κ → ι → ((ι → ℝ) →L[ℝ] (κ → ℝ)) := fun j p ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p).smulRight
      (Pi.single (M := fun _ : κ ↦ ℝ) j (1 : ℝ))
  have heq : (fun q ↦ matrixCLM (c q)) = fun q ↦ ∑ j : κ, ∑ p : ι, c q j p • E_clm j p := by
    funext q; ext a j
    simp only [matrixCLM_apply, E_clm, FunLike.coe_sum, FunLike.coe_smul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · exact Finset.sum_congr rfl fun p _ ↦ by simp [mul_comm]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun p _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hj')]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [heq]
  exact DifferentiableOn.fun_sum fun j _ ↦ DifferentiableOn.fun_sum fun p _ ↦
    (hc j p).smul_const (E_clm j p)

private lemma exists_face_normalization {d' : ℕ} {v : Fin (d' + 1) → ℝ} (hv : v ≠ 0) :
    ∃ (r : Fin (d' + 1)) (c : ℝ) (w : Fin d' → ℝ),
      c ≠ 0 ∧ (∀ i : Fin d', w i ∈ Set.Icc (-1 : ℝ) 1) ∧
      v = c • Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w := by
  obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d' + 1)))
    (fun i ↦ |v i|) Finset.univ_nonempty
  have hvr_ne : v r ≠ 0 := fun h0 ↦ hv (funext fun i ↦ abs_nonpos_iff.mp (by
    simpa [h0] using hr_max i (Finset.mem_univ i)))
  refine ⟨r, v r, fun i ↦ v (r.succAbove i) / v r, hvr_ne, fun i ↦ abs_le.mp (by
    rw [abs_div, div_le_one (abs_pos.mpr hvr_ne)]
    exact hr_max (r.succAbove i) (Finset.mem_univ _)), funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Fin.succAboveCases (α := fun j ↦ v j = v r * Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ)
    (fun i ↦ v (r.succAbove i) / v r) j) r (by simp) (fun i ↦ by simp [mul_div_cancel₀ _ hvr_ne]) j

private lemma differentiable_insertNth_one {d' : ℕ} (r : Fin (d' + 1)) :
    Differentiable ℝ (fun w : Fin d' → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w) :=
  differentiable_pi.mpr fun j ↦ Fin.succAboveCases (α := fun j ↦
      Differentiable ℝ (fun w : Fin d' → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w j)) r
    (by simp) (fun i ↦ by simpa using differentiable_apply i) j

private def solveShift (m s : ℕ) (hs : 1 ≤ s) (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  if h : i < m then b ⟨i, h⟩ + solveShift m s hs b (i + s) else 0
termination_by m + s - i
decreasing_by omega

private lemma solveShift_sub (m s : ℕ) (hs : 1 ≤ s) (b : Fin m → ℝ) (j : Fin m) :
    solveShift m s hs b j.val - solveShift m s hs b (j.val + s) = b j := by
  rw [solveShift]; simp [j.isLt]

private noncomputable def shiftDiffCLM (m s : ℕ) :
    (Fin (m + s) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a j ↦ a ⟨j.val, by omega⟩ - a ⟨j.val + s, by omega⟩
      map_add' := fun a b ↦ funext fun j ↦ by simp; ring
      map_smul' := fun r a ↦ funext fun j ↦ by simp; ring }

private lemma shiftDiffCLM_apply (m s : ℕ) (a : Fin (m + s) → ℝ) (j : Fin m) :
    shiftDiffCLM m s a j = a ⟨j.val, by omega⟩ - a ⟨j.val + s, by omega⟩ := rfl

private lemma surjective_shiftDiffCLM (m s : ℕ) (hs : 1 ≤ s) :
    Function.Surjective (shiftDiffCLM m s) := fun b ↦
  ⟨fun r ↦ solveShift m s hs b r.val, funext fun j ↦ solveShift_sub m s hs b j⟩

end AuxHelpers

/-! ### Density Proof for Discrete Takens Delay Embeddings -/

section DensityProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private noncomputable def extChartOpenPartialHomeomorph (x₀ : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I x₀
  open_source := isOpen_extChartAt_source x₀
  open_target := isOpen_extChartAt_target x₀
  continuousOn_toFun := continuousOn_extChartAt x₀
  continuousOn_invFun := continuousOn_extChartAt_symm x₀

omit [CompactSpace M] in
private lemma exists_smooth_bump_eq_one_near (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ (ψ : C^∞⟮I, M; ℝ⟯) (W : Set M),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ tsupport (ψ : M → ℝ) ⊆ U ∧ ∀ y ∈ W, ψ y = 1 := by
  have hcd : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartOpenPartialHomeomorph (I := I) x₀)
      (extChartOpenPartialHomeomorph (I := I) x₀).source := by
    have hsrc : (extChartOpenPartialHomeomorph (I := I) x₀).source = (chartAt H x₀).source :=
      extChartAt_source I x₀
    rw [hsrc]; exact contMDiffOn_extChartAt
  obtain ⟨ψ, W, hW_open, hx₀W, hW_sub, hψ_supp, hψ_eq⟩ :=
    exists_contMDiffMap_eqOn_of_openPartialHomeomorph (I := I)
      (extChartOpenPartialHomeomorph (I := I) x₀) hcd
      (mem_extChartAt_source x₀) hU hx₀ (contDiff_const (c := (1 : ℝ)))
  exact ⟨ψ, W, hW_open, hx₀W, hW_sub.trans inter_subset_left, hψ_supp.trans inter_subset_left,
    hψ_eq⟩

omit [CompactSpace M] [T2Space M] in
private lemma exists_open_nhds_injective_mfderiv_of_point {m : ℕ}
    (f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯)
    {z : M} (hz : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f z)) :
    ∃ O : Set M, IsOpen O ∧ z ∈ O ∧
      ∀ y ∈ O, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f y) := by
  set g : E → EuclideanSpace ℝ (Fin m) := (f : M → EuclideanSpace ℝ (Fin m)) ∘ (extChartAt I z).symm
  have hg_cd2 : ContDiffAt ℝ 2 g (extChartAt I z z) :=
    (((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm z)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (mem_extChartAt_target z))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcont_fd : ContinuousAt (fderiv ℝ g) (extChartAt I z z) :=
    (hg_cd2.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hinj_z : Function.Injective (fderiv ℝ g (extChartAt I z z)) :=
    (ContMDiffMap.injective_fderiv_extChartAt_iff (I := I)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) f (by simp)
      (mem_extChartAt_source z) (mem_extChartAt_source (f z))).mpr hz
  obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.mp
    (hcont_fd.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hinj_z))
  refine ⟨(extChartAt I z).source ∩ (extChartAt I z) ⁻¹' W,
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z) hW_open,
    ⟨mem_extChartAt_source z, hzW⟩, fun y hy ↦
    (ContMDiffMap.injective_fderiv_extChartAt_iff (I := I)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) f (by simp)
      (x := z) (z := y) (y := f z) hy.1 (by simp)).mp (hW_sub hy.2)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private lemma periodicPts_invariant (φ : M ≃ₘ^∞⟮I, I⟯ M) (N : ℕ) {x : M} (k : ℕ) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ φ^[j] x = x) ↔
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ φ^[j] (φ^[k] x) = φ^[k] x) := by
  have hφ_inj : Function.Injective (φ : M → M) := φ.injective
  constructor <;> rintro ⟨j, hj1, hjN, hfj⟩ <;> refine ⟨j, hj1, hjN, ?_⟩
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfj]
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply] at hfj
    exact (hφ_inj.iterate k) hfj

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private lemma iterate_pairwise_ne_of_not_periodic (φ : M ≃ₘ^∞⟮I, I⟯ M) {N L : ℕ} {x : M}
    (hx : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ φ^[k] x = x) (hLN : L ≤ N + 1) :
    Function.Injective (fun r : Fin L ↦ φ^[r.val] x) := by
  have hφ_inj : Function.Injective (φ : M → M) := φ.injective
  intro r₁ r₂ heq; dsimp only at heq; by_contra hne
  rcases Nat.lt_or_gt.mp (fun h ↦ hne (Fin.ext h)) with h | h
  · exact hx ⟨r₂.val - r₁.val, by omega, by omega, hφ_inj.iterate r₁.val
      (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, heq])⟩
  · exact hx ⟨r₁.val - r₂.val, by omega, by omega, hφ_inj.iterate r₂.val
      (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, ← heq])⟩

omit [I.Boundaryless] [CompactSpace M] in
open scoped TauCeti.ManifoldWeakWhitney in
private lemma step1a_separate_values (Z : Finset M)
    (h₀ : C^∞⟮I, M; ℝ⟯) {U_h : Set C^∞⟮I, M; ℝ⟯} (hUh_open : IsOpen U_h) (hh₀ : h₀ ∈ U_h) :
    ∃ h_a ∈ U_h, ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → h_a z₁ ≠ h_a z₂ := by
  classical
  obtain ⟨U_nb, hU_open, hU_disj⟩ := exists_pairwiseDisjoint_open_nhds Z
  choose ψ hψ_supp hψ_val _ using fun z : Z ↦
    exists_contMDiffMap_tsupport_subset_eq_val_mvfderiv (I := I) z.val
      (hU_open z.val z.property).1 (hU_open z.val z.property).2 1 0
  let eZ : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let u : C^∞⟮I, M; ℝ⟯ := ∑ z : Z, ((eZ z).val : ℝ) • ψ z
  have hu_val : ∀ z : Z, u z.val = ((eZ z).val : ℝ) := fun z ↦ by
    simp only [u, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single z]
    · simp [hψ_val z]
    · intro w _ hwz
      have hnot : z.val ∉ tsupport (ψ w : M → ℝ) := fun hs ↦
        Set.disjoint_left.mp (hU_disj w.val w.property z.val z.property fun h ↦ hwz (Subtype.ext h))
          (hψ_supp w hs) (hU_open z.val z.property).2
      simp [image_eq_zero_of_notMem_tsupport hnot]
    · intro hz; exact (hz (Finset.mem_univ z)).elim
  have hcont : Continuous (fun t : ℝ ↦ h₀ + t • u) :=
    (continuous_add_manifoldWeakWhitney (I := I) (M := M) (F := ℝ) (n := ∞)).comp
      (continuous_const.prodMk
        ((continuous_smul_manifoldWeakWhitney (I := I) (M := M) (F := ℝ) (n := ∞)).comp
          (continuous_id.prodMk continuous_const)))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hUh_open.mem_nhds hh₀))
  let badT : Set ℝ :=
    (fun q : Z × Z ↦ (h₀ q.2.val - h₀ q.1.val) / (u q.1.val - u q.2.val)) '' Set.univ
  obtain ⟨t, ht_Ioo, ht_notBad⟩ :=
    ((Set.Ioo_infinite hδ_pos).sdiff (Set.finite_univ.image _ : badT.Finite)).nonempty
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_Ioo.1]
    exact ht_Ioo.2
  refine ⟨h₀ + t • u, hδ_ball ht_ball, fun z₁ hz₁ z₂ hz₂ hne heq ↦ ?_⟩
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at heq
  have hune : u z₁ - u z₂ ≠ 0 := by
    rw [hu_val ⟨z₁, hz₁⟩, hu_val ⟨z₂, hz₂⟩]
    exact fun h0 ↦ hne (congrArg Subtype.val
      (eZ.injective (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0)))))
  exact ht_notBad ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), mem_univ _, (eq_div_of_mul_eq hune (by linarith)).symm⟩

omit [I.Boundaryless] [CompactSpace M] in
open scoped TauCeti.ManifoldWeakWhitney in
private lemma step1b_orbit_immersion_step
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (hφ : HasGenericPeriodicPoints I φ (4 * Module.finrank ℝ E))
    (Z : Finset M) (hZ_inv : ∀ z ∈ Z, ∀ k : ℕ, φ^[k] z ∈ Z)
    (U_nb : M → Set M) (hU_open : ∀ z ∈ Z, IsOpen (U_nb z) ∧ z ∈ U_nb z)
    (hU_disj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → Disjoint (U_nb z₁) (U_nb z₂))
    {x : M} (hxZ : x ∈ Z) {p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ 4 * Module.finrank ℝ E)
    (hfp : φ^[p] x = x) (hmin : ∀ j : ℕ, 1 ≤ j → j < p → φ^[j] x ≠ x)
    (h : C^∞⟮I, M; ℝ⟯) {U_h : Set C^∞⟮I, M; ℝ⟯} (hUh_open : IsOpen U_h) (hhU : h ∈ U_h) :
    ∃ h' ∈ U_h,
      (∀ z ∈ Z, h' z = h z) ∧
      (∀ z ∈ Z, Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)))
            (delayTupleMap φ h (2 * Module.finrank ℝ E + 1)) z) →
        Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)))
            (delayTupleMap φ h' (2 * Module.finrank ℝ E + 1)) z)) ∧
      (∀ j : Fin p, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)))
          (delayTupleMap φ h' (2 * Module.finrank ℝ E + 1)) (φ^[j.val] x))) := by
  classical
  have hφ_inj : Function.Injective (φ : M → M) := φ.injective
  let m := 2 * Module.finrank ℝ E + 1
  have horb_mem : ∀ r : Fin p, φ^[r.val] x ∈ Z := fun r ↦ hZ_inv x hxZ r.val
  have horb_inj : Function.Injective (fun r : Fin p ↦ φ^[r.val] x) := by
    intro r₁ r₂ heq; dsimp only at heq; by_contra hne
    rcases Nat.lt_or_gt.mp (fun h0 ↦ hne (Fin.ext h0)) with hlt | hlt
    · exact hmin (r₂.val - r₁.val) (by omega) (by omega) (hφ_inj.iterate r₁.val
        (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq]))
    · exact hmin (r₁.val - r₂.val) (by omega) (by omega) (hφ_inj.iterate r₂.val
        (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, ← heq]))
  let A : E →L[ℝ] E := mfderiv I I (φ^[p]) x
  have hA_bij : Function.Bijective A := by
    have hLR : A.comp (mfderiv I I ((φ ^ p).symm) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      have h1 := mfderiv_diffeo_symm_comp_iterate φ p x; rwa [hfp] at h1
    have hRL : (mfderiv I I ((φ ^ p).symm) x : E →L[ℝ] E).comp A = ContinuousLinearMap.id ℝ E := by
      have h1 := mfderiv_diffeo_iterate_comp_symm φ p x; rwa [hfp] at h1
    exact ⟨Function.LeftInverse.injective fun v ↦ DFunLike.congr_fun hRL v,
      Function.RightInverse.surjective fun v ↦ DFunLike.congr_fun hLR v⟩
  let Tr : ∀ r : Fin p, E →L[ℝ] TangentSpace I (φ^[r.val] x) := fun r ↦ mfderiv I I (φ^[r.val]) x
  let TrInv : ∀ r : Fin p, TangentSpace I (φ^[r.val] x) →L[ℝ] E :=
    fun r ↦ mfderiv I I ((φ ^ r.val).symm) (φ^[r.val] x)
  have hTr_RL : ∀ r : Fin p, (TrInv r).comp (Tr r) = ContinuousLinearMap.id ℝ E := fun r ↦
    mfderiv_diffeo_iterate_comp_symm φ r.val x
  let b := Module.finBasis ℝ (E →L[ℝ] ℝ)
  set ι := Fin (Module.finrank ℝ (E →L[ℝ] ℝ))
  choose ψ hψ_supp hψ_val hψ_deriv using fun q : Fin p × ι ↦
    exists_contMDiffMap_tsupport_subset_eq_val_mvfderiv (I := I) (φ^[q.1.val] x)
      (hU_open _ (horb_mem q.1)).1 (hU_open _ (horb_mem q.1)).2 0 ((b q.2).comp (TrInv q.1))
  let pert : (Fin p × ι → ℝ) → C^∞⟮I, M; ℝ⟯ := fun a ↦ h + ∑ q : Fin p × ι, a q • ψ q
  have hpert0 : pert 0 = h := by simp [pert]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_finsetLinearComb_manifoldWeakWhitney h ψ).continuousAt.preimage_mem_nhds
      (by change U_h ∈ 𝓝 (pert 0); rw [hpert0]; exact hUh_open.mem_nhds hhU))
  let reprCLM : (E →L[ℝ] ℝ) →L[ℝ] (ι → ℝ) :=
    b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  set C : ℝ := ‖reprCLM‖ + 1
  have hC_pos : 0 < C := by positivity
  let β₀ : Fin p → (E →L[ℝ] ℝ) := fun r ↦ (mvfderiv I (h : M → ℝ) (φ^[r.val] x)).comp (Tr r)
  have hcyc : p < Module.finrank ℝ E →
      ∃ α : E →L[ℝ] ℝ, Function.Injective (fun v : E ↦ fun k : Fin (Module.finrank ℝ E) ↦
        α ((A ^ k.val) v)) :=
    fun _ ↦ ((hasGenericPeriodicPoints_def I φ (4 * Module.finrank ℝ E)).mp hφ).2
      x p hp1 hpN hfp hmin
  obtain ⟨β, hβ_close, hβ_inj⟩ :=
    exists_close_injective_orbit_covectors A hA_bij hp1 hcyc β₀ (div_pos hδ_pos hC_pos)
  let a : Fin p × ι → ℝ := fun q ↦ reprCLM (β q.1 - β₀ q.1) q.2
  have ha_ball : a ∈ Metric.ball (0 : Fin p × ι → ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_pos]
    intro ⟨r, l⟩
    calc ‖a (r, l)‖ ≤ ‖reprCLM (β r - β₀ r)‖ := norm_le_pi_norm (reprCLM (β r - β₀ r)) l
      _ ≤ ‖reprCLM‖ * ‖β r - β₀ r‖ := reprCLM.le_opNorm _
      _ ≤ C * ‖β r - β₀ r‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < C * (δ / C) := mul_lt_mul_of_pos_left (hβ_close r) hC_pos
      _ = δ := mul_div_cancel₀ δ hC_pos.ne'
  let h' : C^∞⟮I, M; ℝ⟯ := pert a
  have hψ_zero_off : ∀ (q : Fin p × ι) (z : M), z ∈ Z → z ≠ φ^[q.1.val] x →
      (ψ q : M → ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := fun q z hzZ hne ↦ by
    have hnot : z ∉ U_nb (φ^[q.1.val] x) := fun hm ↦
      Set.disjoint_left.mp (hU_disj _ (horb_mem q.1) z hzZ hne.symm) hm (hU_open z hzZ).2
    exact Filter.eventually_of_mem
      ((isClosed_tsupport (ψ q : M → ℝ)).isOpen_compl.mem_nhds fun hs ↦ hnot (hψ_supp q hs))
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hh'_val : ∀ z ∈ Z, h' z = h z := fun z hzZ ↦ by
    simp only [h', pert, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun q _ ↦ by
      by_cases hzx : z = φ^[q.1.val] x
      · rw [hzx, hψ_val q, mul_zero]
      · rw [(hψ_zero_off q z hzZ hzx).eq_of_nhds, mul_zero], add_zero]
  have hh'_orb_imm : ∀ j : Fin p, Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h' m) (φ^[j.val] x)) := fun j ↦ by
    refine injective_mfderiv_delayTuple_of_orbit_covectors φ h' hp1 hfp j ?_
    have hβ_eq : ∀ r : Fin p,
        ((mvfderiv I (h' : M → ℝ) (φ^[r.val] x)).comp (Tr r) : E →L[ℝ] ℝ) = β r := by
      intro r
      have hev : (h' : M → ℝ) =ᶠ[𝓝 (φ^[r.val] x)]
          fun y ↦ h y + ∑ l : ι, a (r, l) * ψ (r, l) y := by
        have hfin : ∀ᶠ y in 𝓝 (φ^[r.val] x), ∀ q : Fin p × ι, q.1 ≠ r → ψ q y = 0 := by
          rw [Filter.eventually_all]; intro q
          by_cases hqr : q.1 = r
          · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hqr).elim
          · filter_upwards [hψ_zero_off q (φ^[r.val] x) (horb_mem r)
              (fun h0 ↦ hqr (horb_inj h0.symm))] with y hy _; exact hy
        filter_upwards [hfin] with y hy
        simp only [h', pert, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1; rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun l _ ↦ by rw [hy (r', l) hr', mul_zero]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      have hmd_finset : ∀ s : Finset ι, MDifferentiableAt I 𝓘(ℝ, ℝ)
          (fun y ↦ ∑ l' ∈ s, a (r, l') * ψ (r, l') y) (φ^[r.val] x) := fun s ↦ by
        have heq : (fun y ↦ ∑ l' ∈ s, a (r, l') * ψ (r, l') y) =
            (∑ l' ∈ s, a (r, l') • ψ (r, l') : C^∞⟮I, M; ℝ⟯) :=
          funext fun y ↦ by simp [ContMDiffMap.coe_sum, ContMDiffMap.coe_smul]
        rw [heq]; exact ((∑ l' ∈ s, a (r, l') • ψ (r, l')).contMDiff.mdifferentiable (by simp)) _
      have hmv_sum : ∀ (s : Finset ι),
          mvfderiv I (fun y ↦ ∑ l ∈ s, a (r, l) * ψ (r, l) y) (φ^[r.val] x) =
            ∑ l ∈ s, a (r, l) • mvfderiv I (ψ (r, l) : M → ℝ) (φ^[r.val] x) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [mvfderiv_const]
        | @insert l t hlt ih =>
          have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ a (r, l) * ψ (r, l) y) (φ^[r.val] x) :=
            ((a (r, l) • ψ (r, l)).contMDiff.mdifferentiable (by simp)) _
          have hfn : (fun y ↦ ∑ l' ∈ insert l t, a (r, l') * ψ (r, l') y) =
              (fun y ↦ a (r, l) * ψ (r, l) y) + fun y ↦ ∑ l' ∈ t, a (r, l') * ψ (r, l') y :=
            funext fun y ↦ by simp [Finset.sum_insert hlt]
          rw [hfn, mvfderiv_add h1 (hmd_finset t), Finset.sum_insert hlt, ih]
          congr 1
          change mvfderiv I (a (r, l) • (ψ (r, l) : M → ℝ)) (φ^[r.val] x) = _
          rw [TauCeti.mvfderiv_const_smul_field]
      have hmv_h' : mvfderiv I (h' : M → ℝ) (φ^[r.val] x) =
          mvfderiv I (h : M → ℝ) (φ^[r.val] x) +
            ∑ l : ι, a (r, l) • ((b l).comp (TrInv r)) := by
        rw [hev.mvfderiv_eq]
        change mvfderiv I ((h : M → ℝ) + fun y ↦ ∑ l : ι, a (r, l) * ψ (r, l) y) (φ^[r.val] x) = _
        rw [mvfderiv_add ((h.contMDiff.mdifferentiable (by simp)) _) (hmd_finset Finset.univ),
          hmv_sum Finset.univ]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [hψ_deriv (r, l)]
      ext (v : E)
      rw [ContinuousLinearMap.comp_apply, hmv_h', add_apply, FunLike.coe_sum, Finset.sum_apply]
      have hterm : ∑ l : ι, (a (r, l) • ((b l).comp (TrInv r))) (Tr r v) = (β r - β₀ r) v := by
        have hlin : ∑ l : ι, a (r, l) • b l = β r - β₀ r := by
          change ∑ l : ι, b.repr (β r - β₀ r) l • b l = β r - β₀ r
          exact b.sum_repr (β r - β₀ r)
        rw [← hlin, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply]
        rw [show TrInv r (Tr r v) = v from DFunLike.congr_fun (hTr_RL r) v]
      change β₀ r v + ∑ l : ι, (a (r, l) • ((b l).comp (TrInv r))) (Tr r v) = β r v
      rw [hterm, sub_apply]; ring
    change Function.Injective (fun v : E ↦ fun k : Fin m ↦
      ((mvfderiv I (h' : M → ℝ) (φ^[(j.val + k.val) % p] x)).comp
        (mfderiv I I (φ^[(j.val + k.val) % p]) x) : E →L[ℝ] ℝ) ((A ^ ((j.val + k.val) / p)) v))
    have hfun : (fun v : E ↦ fun k : Fin m ↦
        ((mvfderiv I (h' : M → ℝ) (φ^[(j.val + k.val) % p] x)).comp
          (mfderiv I I (φ^[(j.val + k.val) % p]) x) : E →L[ℝ] ℝ) ((A ^ ((j.val + k.val) / p)) v)) =
        (fun v : E ↦ fun k : Fin m ↦
          β ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩ ((A ^ ((j.val + k.val) / p)) v)) :=
      funext fun v ↦ funext fun k ↦
        congrArg (fun L : E →L[ℝ] ℝ ↦ L ((A ^ ((j.val + k.val) / p)) v))
          (hβ_eq ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩)
    rw [hfun]; exact hβ_inj j
  refine ⟨h', hδ_ball ha_ball, hh'_val, fun z hzZ hz_imm ↦ ?_, hh'_orb_imm⟩
  by_cases hzor : ∃ j : Fin p, z = φ^[j.val] x
  · obtain ⟨j, rfl⟩ := hzor; exact hh'_orb_imm j
  · push Not at hzor
    have hzk_not_orb : ∀ (k : ℕ) (r : Fin p), φ^[k] z ≠ φ^[r.val] x := fun k r heq ↦ by
      set r' : ℕ := (r.val + p * (k + 1) - k) % p
      have hrel : φ^[k] (φ^[r'] x) = φ^[r.val] x := by
        have hdiv : k + r' = r.val + ((k + r') / p) * p := by
          have h1 : (k + r') % p = r.val % p := by
            dsimp only [r']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hge : k ≤ r.val + p * (k + 1) := by nlinarith
            rw [Nat.add_sub_of_le hge, Nat.add_mul_mod_self_left]
          have h2 : r.val % p = r.val := Nat.mod_eq_of_lt r.isLt
          have h3 := Nat.div_add_mod' (k + r') p; omega
        rw [← Function.iterate_add_apply, hdiv, Function.iterate_add_apply,
          (mfderiv_iterate_mul φ hfp _).1]
      exact hzor ⟨r', Nat.mod_lt _ (by omega)⟩ ((hφ_inj.iterate k) (heq.trans hrel.symm))
    have hev_delay : (delayTupleMap φ h' m : M → EuclideanSpace ℝ (Fin m)) =ᶠ[𝓝 z]
        (delayTupleMap φ h m : M → EuclideanSpace ℝ (Fin m)) := by
      have hev_all : ∀ᶠ y in 𝓝 z, ∀ k : Fin m, h' (φ^[k.val] y) = h (φ^[k.val] y) := by
        rw [Filter.eventually_all]; intro k
        have hfk_cont : ContinuousAt (fun y : M ↦ φ^[k.val] y) z :=
          ((φ ^ k.val).continuous.continuousAt).congr
            (Filter.Eventually.of_forall fun y ↦ Diffeomorph.coe_pow φ k.val ▸ rfl)
        have hfk_ev : ∀ᶠ w in 𝓝 (φ^[k.val] z), ∀ q : Fin p × ι, ψ q w = 0 :=
          Filter.eventually_all.mpr fun q ↦
            hψ_zero_off q (φ^[k.val] z) (hZ_inv z hzZ k.val) (hzk_not_orb k.val q.1)
        filter_upwards [hfk_cont.eventually hfk_ev] with y hy
        simp only [h', pert, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero fun q _ ↦ by rw [hy q, mul_zero], add_zero]
      filter_upwards [hev_all] with y hy
      ext k; simp only [delayTupleMap_apply, WithLp.ofLp_toLp, hy k]
    rwa [hev_delay.mfderiv_eq]

open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney in
private lemma step1_perturb_periodic
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (hφ : HasGenericPeriodicPoints I φ (4 * Module.finrank ℝ E))
    (hPer_fin : {x : M | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * Module.finrank ℝ E ∧ φ^[k] x = x}.Finite)
    (h₀ : C^∞⟮I, M; ℝ⟯) {U_h : Set C^∞⟮I, M; ℝ⟯} (hUh_open : IsOpen U_h) (hh₀ : h₀ ∈ U_h) :
    let m := 2 * Module.finrank ℝ E + 1
    ∃ (h₁ : C^∞⟮I, M; ℝ⟯) (U₁ : Set C^∞⟮I, M; ℝ⟯) (W : M → Set M),
      IsOpen U₁ ∧ h₁ ∈ U₁ ∧ U₁ ⊆ U_h ∧
      (∀ z ∈ hPer_fin.toFinset, IsOpen (W z) ∧ z ∈ W z) ∧
      (∀ h ∈ U₁, ∀ z ∈ hPer_fin.toFinset, ∀ y ∈ W z,
        Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h m) y)) ∧
      (∀ h ∈ U₁, ∀ z₁ ∈ hPer_fin.toFinset, ∀ z₂ ∈ hPer_fin.toFinset, z₁ ≠ z₂ →
        ∀ x ∈ W z₁, ∀ y ∈ W z₂, h x ≠ h y) := by
  classical
  intro m
  set Z := hPer_fin.toFinset
  have hZ_inv : ∀ z ∈ Z, ∀ k : ℕ, φ^[k] z ∈ Z := fun z hz k ↦
    hPer_fin.mem_toFinset.mpr
      ((periodicPts_invariant φ (4 * Module.finrank ℝ E) k).mp (hPer_fin.mem_toFinset.mp hz))
  obtain ⟨h_a, hha_U, hha_sep⟩ := step1a_separate_values Z h₀ hUh_open hh₀
  obtain ⟨U_nb, hU_open, hU_disj⟩ := exists_pairwiseDisjoint_open_nhds Z
  let GoodImm : C^∞⟮I, M; ℝ⟯ → Finset M := fun h ↦
    Z.filter fun z ↦ Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h m) z)
  have hstep_ind : ∀ n : ℕ, ∀ h : C^∞⟮I, M; ℝ⟯, h ∈ U_h →
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → h z₁ ≠ h z₂) → (Z \ GoodImm h).card ≤ n →
      ∃ h₁ ∈ U_h, (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → h₁ z₁ ≠ h₁ z₂) ∧
        ∀ z ∈ Z, Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h₁ m) z) := by
    intro n
    induction n with
    | zero =>
      intro h hhU hh_sep hcard
      have hemp : Z \ GoodImm h = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨h, hhU, hh_sep, fun z hzZ ↦ ?_⟩
      by_contra hnot
      have : z ∈ Z \ GoodImm h :=
        Finset.mem_sdiff.mpr ⟨hzZ, fun hg ↦ hnot (Finset.mem_filter.mp hg).2⟩
      rw [hemp] at this; exact Finset.notMem_empty z this
    | succ n ih =>
      intro h hhU hh_sep hcard
      by_cases hemp : Z \ GoodImm h = ∅
      · refine ⟨h, hhU, hh_sep, fun z hzZ ↦ ?_⟩
        by_contra hnot
        have : z ∈ Z \ GoodImm h :=
          Finset.mem_sdiff.mpr ⟨hzZ, fun hg ↦ hnot (Finset.mem_filter.mp hg).2⟩
        rw [hemp] at this; exact Finset.notMem_empty z this
      · obtain ⟨x, hx_sdiff⟩ := Finset.ne_empty_iff_nonempty.mp hemp
        obtain ⟨hxZ, _⟩ := Finset.mem_sdiff.mp hx_sdiff
        have hx_per : ∃ k : ℕ, 1 ≤ k ∧ φ^[k] x = x := by
          obtain ⟨k, hk1, -, hfk⟩ := hPer_fin.mem_toFinset.mp hxZ; exact ⟨k, hk1, hfk⟩
        set p := Nat.find hx_per
        have hp_spec := Nat.find_spec hx_per
        have hpN : p ≤ 4 * Module.finrank ℝ E := by
          obtain ⟨k, hk1, hkN, hfk⟩ := hPer_fin.mem_toFinset.mp hxZ
          exact le_trans (Nat.find_min' hx_per ⟨hk1, hfk⟩) hkN
        obtain ⟨h', hh'U, hh'_val, hh'_pres, hh'_orb⟩ :=
          step1b_orbit_immersion_step φ hφ Z hZ_inv U_nb hU_open hU_disj hxZ hp_spec.1 hpN
            hp_spec.2 (fun j hj1 hjp hfj ↦ Nat.find_min hx_per hjp ⟨hj1, hfj⟩) h hUh_open hhU
        have hh'_sep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → h' z₁ ≠ h' z₂ := fun z₁ hz₁ z₂ hz₂ hne ↦ by
          rw [hh'_val z₁ hz₁, hh'_val z₂ hz₂]; exact hh_sep z₁ hz₁ z₂ hz₂ hne
        have hssub : Z \ GoodImm h' ⊂ Z \ GoodImm h := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hzZ, hz_ng⟩ := Finset.mem_sdiff.mp hz
            exact Finset.mem_sdiff.mpr ⟨hzZ, fun hz_g ↦ hz_ng
              (Finset.mem_filter.mpr ⟨hzZ, hh'_pres z hzZ (Finset.mem_filter.mp hz_g).2⟩)⟩
          · have hx0 := hh'_orb ⟨0, by omega⟩
            rw [Function.iterate_zero, id_eq] at hx0
            exact (Finset.mem_sdiff.mp (heq.symm ▸ hx_sdiff)).2 (Finset.mem_filter.mpr ⟨hxZ, hx0⟩)
        exact ih h' hh'U hh'_sep (by have := Finset.card_lt_card hssub; omega)
  obtain ⟨h₁, hh₁U, hh₁_sep, hh₁_imm⟩ := hstep_ind (Z \ GoodImm h_a).card h_a hha_U hha_sep le_rfl
  have hdelay_cont : Continuous (fun h : C^∞⟮I, M; ℝ⟯ ↦ delayTupleMap φ h m) :=
    (continuous_delayTupleMap (I := I) (M := M) m).comp (continuous_const.prodMk continuous_id)
  have hloc_imm : ∀ z : Z, ∃ (O : Set M) (V : Set C^∞⟮I, M; ℝ⟯),
      IsOpen O ∧ z.val ∈ O ∧ IsOpen V ∧ h₁ ∈ V ∧
      ∀ h ∈ V, ∀ y ∈ O,
        Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h m) y) := by
    intro z
    obtain ⟨O₀, hO₀_open, hzO₀, hO₀_imm⟩ :=
      exists_open_nhds_injective_mfderiv_of_point (delayTupleMap φ h₁ m) (hh₁_imm z.val z.property)
    obtain ⟨K, hK_nhds, hK_closed, hK_sub⟩ :=
      exists_mem_nhds_isClosed_subset (hO₀_open.mem_nhds hzO₀)
    obtain ⟨O, hO_sub, hO_open, hzO⟩ := _root_.mem_nhds_iff.mp hK_nhds
    exact ⟨O, (fun h ↦ delayTupleMap φ h m) ⁻¹'
      {f | ∀ y ∈ K, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f y)},
      hO_open, hzO,
      (isOpen_setOf_forall_injective_mfderiv_on_compact hK_closed.isCompact).preimage hdelay_cont,
      fun y hyK ↦ hO₀_imm y (hK_sub hyK), fun h hh y hyO ↦ hh y (hO_sub hyO)⟩
  choose O_imm V_imm hO_imm_open hO_imm_mem hV_imm_open hV_imm_mem hV_imm_inj using hloc_imm
  have heval : Continuous (fun q : C^∞⟮I, M; ℝ⟯ × M ↦ q.1 q.2) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney
  have hopen_pair : IsOpen {w : C^∞⟮I, M; ℝ⟯ × (M × M) | w.1 w.2.1 ≠ w.1 w.2.2} := isOpen_ne_fun
    (heval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (heval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hloc_sep : ∀ z₁ z₂ : Z, ∃ (A B : Set M) (V : Set C^∞⟮I, M; ℝ⟯),
      IsOpen A ∧ z₁.val ∈ A ∧ IsOpen B ∧ z₂.val ∈ B ∧ IsOpen V ∧ h₁ ∈ V ∧
      (z₁ ≠ z₂ → ∀ h ∈ V, ∀ x ∈ A, ∀ y ∈ B, h x ≠ h y) := fun z₁ z₂ ↦ by
    by_cases heq : z₁ = z₂
    · exact ⟨Set.univ, Set.univ, Set.univ, isOpen_univ, mem_univ _, isOpen_univ, mem_univ _,
        isOpen_univ, mem_univ _, fun h ↦ (h heq).elim⟩
    · obtain ⟨V', hV', W', hW', hVW'⟩ := mem_nhds_prod_iff.mp
        (hopen_pair.mem_nhds (x := (h₁, (z₁.val, z₂.val)))
          (hh₁_sep z₁.val z₁.property z₂.val z₂.property (fun h ↦ heq (Subtype.ext h))))
      obtain ⟨V, hV_sub, hV_open, hh₁V⟩ := _root_.mem_nhds_iff.mp hV'
      obtain ⟨A', hA', B', hB', hAB'⟩ := mem_nhds_prod_iff.mp hW'
      obtain ⟨A, hA_sub, hA_open, hz₁A⟩ := _root_.mem_nhds_iff.mp hA'
      obtain ⟨B, hB_sub, hB_open, hz₂B⟩ := _root_.mem_nhds_iff.mp hB'
      exact ⟨A, B, V, hA_open, hz₁A, hB_open, hz₂B, hV_open, hh₁V, fun _ h hh x hx y hy ↦
        hVW' (mk_mem_prod (hV_sub hh) (hAB' (mk_mem_prod (hA_sub hx) (hB_sub hy))))⟩
  choose A_sep B_sep V_sep hA_open hA_mem hB_open hB_mem hVs_open hVs_mem hVs_sep using hloc_sep
  let W : M → Set M := fun z ↦ if hz : z ∈ Z then
    O_imm ⟨z, hz⟩ ∩ (⋂ w : Z, A_sep ⟨z, hz⟩ w) ∩ (⋂ w : Z, B_sep w ⟨z, hz⟩) else Set.univ
  let U₁ : Set C^∞⟮I, M; ℝ⟯ := U_h ∩ (⋂ z : Z, V_imm z) ∩ (⋂ z₁ : Z, ⋂ z₂ : Z, V_sep z₁ z₂)
  refine ⟨h₁, U₁, W, (hUh_open.inter (isOpen_iInter_of_finite hV_imm_open)).inter
      (isOpen_iInter_of_finite fun z₁ ↦ isOpen_iInter_of_finite fun z₂ ↦ hVs_open z₁ z₂),
    ⟨⟨hh₁U, mem_iInter.mpr hV_imm_mem⟩,
      mem_iInter.mpr fun z₁ ↦ mem_iInter.mpr fun z₂ ↦ hVs_mem z₁ z₂⟩,
    inter_subset_left.trans inter_subset_left, ?_, ?_, ?_⟩
  · intro z hz; simp only [W, hz, dite_true]
    exact ⟨((hO_imm_open ⟨z, hz⟩).inter (isOpen_iInter_of_finite fun w ↦ hA_open ⟨z, hz⟩ w)).inter
      (isOpen_iInter_of_finite fun w ↦ hB_open w ⟨z, hz⟩),
      ⟨⟨hO_imm_mem ⟨z, hz⟩, mem_iInter.mpr fun w ↦ hA_mem ⟨z, hz⟩ w⟩,
        mem_iInter.mpr fun w ↦ hB_mem w ⟨z, hz⟩⟩⟩
  · intro h hh z hz y hy; simp only [W, hz, dite_true] at hy
    exact hV_imm_inj ⟨z, hz⟩ h (mem_iInter.mp hh.1.2 ⟨z, hz⟩) y hy.1.1
  · intro h hh z₁ hz₁ z₂ hz₂ hne x hx y hy; simp only [W, hz₁, hz₂, dite_true] at hx hy
    exact hVs_sep ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ (fun h' ↦ hne (congrArg Subtype.val h')) h
      (mem_iInter.mp (mem_iInter.mp hh.2 ⟨z₁, hz₁⟩) ⟨z₂, hz₂⟩)
      x (mem_iInter.mp hx.1.2 ⟨z₂, hz₂⟩) y (mem_iInter.mp hy.2 ⟨z₁, hz₁⟩)

open scoped TauCeti.ManifoldWeakWhitney in
private lemma step2_clean_compact_nonperiodic
    {d' : ℕ} (hd : Module.finrank ℝ E = d' + 1) (φ : M ≃ₘ^∞⟮I, I⟯ M)
    {x₀ : M} (hx₀ : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * Module.finrank ℝ E ∧ φ^[k] x₀ = x₀) :
    let m := 2 * Module.finrank ℝ E + 1
    ∃ (Ox Kx : Set M), IsOpen Ox ∧ x₀ ∈ Ox ∧ IsCompact Kx ∧ Ox ⊆ Kx ∧
      ∀ (h : C^∞⟮I, M; ℝ⟯) (U : Set C^∞⟮I, M; ℝ⟯), IsOpen U → h ∈ U →
        ∃ h' ∈ U, ∀ y ∈ Kx,
          Function.Injective (mfderiv I 𝓘(ℝ,
            EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h' m) y) := by
  classical
  intro m
  have hm_eq : m = 2 * (d' + 1) + 1 := by simp [m, hd]
  have horb_inj : Function.Injective (fun k : Fin m ↦ φ^[k.val] x₀) :=
    iterate_pairwise_ne_of_not_periodic φ hx₀ (by omega)
  let S : Finset M := Finset.univ.image fun k : Fin m ↦ φ^[k.val] x₀
  obtain ⟨U_nb, hU_open, hU_disj⟩ := exists_pairwiseDisjoint_open_nhds S
  have hxk_S : ∀ k : Fin m, φ^[k.val] x₀ ∈ S := fun k ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  let b : Module.Basis (Fin (d' + 1)) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hd)
  let coord : Fin (d' + 1) → (E →L[ℝ] ℝ) := fun l ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d' + 1) ↦ ℝ) l).comp
      b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoord_b : ∀ (l : Fin (d' + 1)) (v : Fin (d' + 1) → ℝ),
      coord l (∑ l' : Fin (d' + 1), v l' • b l') = v l := fun l v ↦ by
    change b.equivFun (∑ l' : Fin (d' + 1), v l' • b l') l = v l
    rw [← b.equivFun_symm_apply v, b.equivFun.apply_symm_apply]
  let χ : Fin m → OpenPartialHomeomorph M E := fun k ↦
    ((φ ^ k.val).symm.toHomeomorph.toOpenPartialHomeomorph).trans
      (extChartOpenPartialHomeomorph (I := I) x₀)
  have hχ_src : ∀ (k : Fin m) (y : M),
      y ∈ (χ k).source ↔ (φ ^ k.val).symm y ∈ (extChartAt I x₀).source :=
    fun k y ↦ by simp [χ, extChartOpenPartialHomeomorph]
  have hχ_apply : ∀ (k : Fin m) (y : M), χ k y = extChartAt I x₀ ((φ ^ k.val).symm y) :=
    fun _ _ ↦ rfl
  have hχ_xk : ∀ k : Fin m, φ^[k.val] x₀ ∈ (χ k).source := fun k ↦ by
    rw [hχ_src, ← Diffeomorph.coe_pow φ k.val, Diffeomorph.symm_apply_apply]
    exact mem_extChartAt_source x₀
  have hχ_smooth : ∀ k : Fin m, ContMDiffOn I 𝓘(ℝ, E) ∞ (χ k) (χ k).source := fun k ↦ by
    change ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x₀ ∘ (φ ^ k.val).symm) (χ k).source
    exact (contMDiffOn_extChartAt (x := x₀)).comp (φ ^ k.val).symm.contMDiff.contMDiffOn
      fun y hy ↦ by simpa only [Set.mem_preimage, ← extChartAt_source I] using (hχ_src k y).mp hy
  choose ψ V_ψ hV_open hV_mem _ hψ_supp hψ_eq using fun q : Fin m × Fin (d' + 1) ↦
    exists_contMDiffMap_eqOn_of_openPartialHomeomorph (I := I) (χ q.1) (hχ_smooth q.1)
      (hχ_xk q.1) (hU_open _ (hxk_S q.1)).1 (hU_open _ (hxk_S q.1)).2 (coord q.2).contDiff
  have hfk_cont : ∀ k : Fin m, Continuous (fun y : M ↦ φ^[k.val] y) := fun k ↦ by
    rw [← Diffeomorph.coe_pow φ k.val]; exact (φ ^ k.val).continuous
  let Vx : Set M := (extChartAt I x₀).source ∩
    (⋂ k : Fin m, (fun y : M ↦ φ^[k.val] y) ⁻¹' U_nb (φ^[k.val] x₀)) ∩
    (⋂ q : Fin m × Fin (d' + 1), (fun y : M ↦ φ^[q.1.val] y) ⁻¹' V_ψ q)
  have hVx_open : IsOpen Vx :=
    ((isOpen_extChartAt_source x₀).inter
      (isOpen_iInter_of_finite fun k ↦ (hU_open _ (hxk_S k)).1.preimage (hfk_cont k))).inter
      (isOpen_iInter_of_finite fun q ↦ (hV_open q).preimage (hfk_cont q.1))
  obtain ⟨Kx, hKx_nhds, hKx_closed, hKx_sub⟩ := exists_mem_nhds_isClosed_subset
    (hVx_open.mem_nhds ⟨⟨mem_extChartAt_source x₀,
      mem_iInter.mpr fun k ↦ (hU_open _ (hxk_S k)).2⟩, mem_iInter.mpr fun q ↦ hV_mem q⟩)
  obtain ⟨Ox, hOx_sub, hOx_open, hx₀Ox⟩ := _root_.mem_nhds_iff.mp hKx_nhds
  refine ⟨Ox, Kx, hOx_open, hx₀Ox, hKx_closed.isCompact, hOx_sub, fun h U hU_open hhU ↦ ?_⟩
  let Uz : Set E := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' Vx
  have hUz_open : IsOpen Uz :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hVx_open
  let Kz : Set E := (extChartAt I x₀) '' Kx
  have hKz_sub : Kz ⊆ Uz := fun _ ⟨y, hyK, he⟩ ↦ he ▸
    ⟨(extChartAt I x₀).map_source (hKx_sub hyK).1.1, by
      change (extChartAt I x₀).symm (extChartAt I x₀ y) ∈ Vx
      rw [(extChartAt I x₀).left_inv (hKx_sub hyK).1.1]; exact hKx_sub hyK⟩
  have hdim_lt : Module.finrank ℝ (E × (Fin d' → ℝ)) < Module.finrank ℝ (Fin m → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, hd, hm_eq]; omega
  let B : Set (Fin d' → ℝ) := Set.pi Set.univ fun _ : Fin d' ↦ Set.Icc (-1 : ℝ) 1
  let vDir : Fin (d' + 1) → (Fin d' → ℝ) → E := fun r w ↦
    ∑ l : Fin (d' + 1), Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w l • b l
  have hvDir_diff : ∀ r : Fin (d' + 1), Differentiable ℝ (vDir r) := fun r ↦
    Differentiable.fun_sum fun l _ ↦
      ((differentiable_apply l).comp (differentiable_insertNth_one r)).smul_const (b l)
  let hk_chart : Fin m → E → ℝ := fun k u ↦ h (φ^[k.val] ((extChartAt I x₀).symm u))
  have hhk_cd : ∀ k : Fin m, ContDiffOn ℝ ∞ (hk_chart k) (extChartAt I x₀).target := fun k ↦
    ((h.contMDiff.comp
      (by rw [← Diffeomorph.coe_pow φ k.val]; exact (φ ^ k.val).contMDiff)).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  let g : Fin (d' + 1) → E × (Fin d' → ℝ) → (Fin m → ℝ) :=
    fun r q k ↦ fderiv ℝ (hk_chart k) q.1 (vDir r q.2)
  let c_mat : Fin (d' + 1) → E × (Fin d' → ℝ) → Fin m → (Fin m × Fin (d' + 1)) → ℝ :=
    fun r q k p ↦ if p.1 = k then Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) q.2 p.2 else 0
  let L : Fin (d' + 1) → E × (Fin d' → ℝ) → ((Fin m × Fin (d' + 1) → ℝ) →L[ℝ] (Fin m → ℝ)) :=
    fun r q ↦ matrixCLM (c_mat r q)
  have hg_diff : ∀ r : Fin (d' + 1), DifferentiableOn ℝ (g r) (Uz ×ˢ Set.univ) := fun r ↦
    differentiableOn_pi.mpr fun k ⟨u, w⟩ hq ↦ by
      have hcd2 : ContDiffAt ℝ 2 (hk_chart k) u :=
        ((hhk_cd k).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hq.1.1)).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (hk_chart k)) u :=
        (hcd2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      exact ((hfd_diff.comp (u, w) differentiableAt_fst).clm_apply
        ((hvDir_diff r).differentiableAt.comp (u, w) differentiableAt_snd)).differentiableWithinAt
  have hL_diff : ∀ r : Fin (d' + 1), DifferentiableOn ℝ (L r) (Uz ×ˢ Set.univ) := fun r ↦
    differentiableOn_matrixCLM fun k p ↦ by
      by_cases hpk : p.1 = k
      · simp only [c_mat, hpk, ite_true]
        exact (((differentiable_apply p.2).comp (differentiable_insertNth_one r)).comp
          (differentiable_snd : Differentiable ℝ (Prod.snd : E × (Fin d' → ℝ) → Fin d' →
            ℝ))).differentiableOn
      · simp only [c_mat, hpk, ite_false]; exact differentiableOn_const 0
  have hL_surj : ∀ r : Fin (d' + 1), ∀ q ∈ Kz ×ˢ B, Function.Surjective (L r q) :=
    fun r q _ target ↦ ⟨fun p ↦ if p.2 = r then target p.1 else 0, funext fun k ↦ by
      simp only [L, matrixCLM_apply, c_mat]
      rw [Finset.sum_eq_single (k, r)]
      · simp
      · intro ⟨k', l'⟩ _ hne
        by_cases hk' : k' = k
        · subst hk'; have hl' : l' ≠ r := fun h0 ↦ hne (Prod.ext rfl h0); simp [hl']
        · simp [hk']
      · intro hm; exact (hm (Finset.mem_univ (k, r))).elim⟩
  have hdense := dense_goodParam_of_surjective_finset hdim_lt (Finset.univ : Finset (Fin (d' + 1)))
    (U := fun _ ↦ Uz ×ˢ Set.univ) (K := fun _ ↦ Kz ×ˢ B)
    (fun _ _ ↦ hUz_open.prod isOpen_univ)
    (fun _ _ ↦ (hKx_closed.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono
        (hKx_sub.trans (inter_subset_left.trans inter_subset_left)))).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    (fun _ _ ↦ prod_mono hKz_sub (subset_univ B))
    (fun r _ ↦ hg_diff r) (fun r _ ↦ hL_diff r) (fun r _ ↦ hL_surj r)
  let pert : (Fin m × Fin (d' + 1) → ℝ) → C^∞⟮I, M; ℝ⟯ := fun a ↦
    h + ∑ q : Fin m × Fin (d' + 1), a q • ψ q
  have hpert0 : pert 0 = h := by simp [pert]
  obtain ⟨a, ha_U, ha_good⟩ := (dense_iff_inter_open.mp hdense) (pert ⁻¹' U)
    (hU_open.preimage (continuous_finsetLinearComb_manifoldWeakWhitney h ψ))
    ⟨0, by rw [mem_preimage, hpert0]; exact hhU⟩
  refine ⟨pert a, ha_U, fun y hyK ↦ ?_⟩
  have hyVx : y ∈ Vx := hKx_sub hyK
  set u := extChartAt I x₀ y
  have hu_Uz : u ∈ Uz := hKz_sub ⟨y, hyK, rfl⟩
  refine (ContMDiffMap.injective_fderiv_extChartAt_iff (I := I)
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (delayTupleMap φ (pert a) m) (by simp)
    hyVx.1.1 (mem_extChartAt_source _)).mp ?_
  set F : E → EuclideanSpace ℝ (Fin m) :=
    extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ (pert a) m y) ∘
      (delayTupleMap φ (pert a) m) ∘ (extChartAt I x₀).symm
  have hF_diff : DifferentiableAt ℝ F u :=
    (((delayTupleMap φ (pert a) m).contDiffWithinAt_extChartAt hu_Uz.1 (by
      rw [show (extChartAt I x₀).symm u = y from (extChartAt I x₀).left_inv hyVx.1.1]
      exact mem_extChartAt_source _)).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hu_Uz.1)).differentiableAt (by simp)
  have hψ_chart : ∀ (k : Fin m) (q : Fin m × Fin (d' + 1)),
      ∀ᶠ u' in 𝓝 u, ψ q (φ^[k.val] ((extChartAt I x₀).symm u')) =
        if q.1 = k then coord q.2 u' else 0 := fun k q ↦ by
    filter_upwards [hUz_open.mem_nhds hu_Uz] with u' hu'
    have hy'Vx : (extChartAt I x₀).symm u' ∈ Vx := hu'.2
    by_cases hqk : q.1 = k
    · subst hqk; simp only [ite_true]
      rw [hψ_eq q _ (mem_iInter.mp hy'Vx.2 q), hχ_apply, ← Diffeomorph.coe_pow φ q.1.val,
        Diffeomorph.symm_apply_apply, (extChartAt I x₀).right_inv hu'.1]
    · simp only [hqk, ite_false]
      have hnot : φ^[k.val] ((extChartAt I x₀).symm u') ∉ tsupport (ψ q : M → ℝ) := fun hs ↦
        Set.disjoint_left.mp (hU_disj _ (hxk_S q.1) _ (hxk_S k) (fun h0 ↦ hqk (horb_inj h0)))
          (hψ_supp q hs).1 (mem_iInter.mp hy'Vx.1.2 k)
      exact image_eq_zero_of_notMem_tsupport hnot
  have hcoord_F : ∀ (k : Fin m) (r : Fin (d' + 1)) (w : Fin d' → ℝ),
      (fderiv ℝ F u (vDir r w)).ofLp k = g r (u, w) k + L r (u, w) a k := fun k r w ↦ by
    have hcomp_k : (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘ F =
        fun u' ↦ (pert a) (φ^[k.val] ((extChartAt I x₀).symm u')) :=
      funext fun u' ↦ by simp [F, delayTupleMap_apply]
    have hfd_k := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp u
      hF_diff.hasFDerivAt
    rw [hcomp_k] at hfd_k
    have hev_k : (fun u' ↦ (pert a) (φ^[k.val] ((extChartAt I x₀).symm u'))) =ᶠ[𝓝 u]
        fun u' ↦ hk_chart k u' +
          ∑ q : Fin m × Fin (d' + 1), a q * (if q.1 = k then coord q.2 u' else 0) := by
      filter_upwards [Filter.eventually_all.mpr fun q ↦ hψ_chart k q] with u' hu'
      simp only [pert, hk_chart, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu']
    have hdiff_hk : DifferentiableAt ℝ (hk_chart k) u :=
      (((hhk_cd k).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hu_Uz.1)).differentiableAt
        (by simp))
    have hdiff_q : ∀ q : Fin m × Fin (d' + 1),
        DifferentiableAt ℝ (fun u' ↦ a q * (if q.1 = k then coord q.2 u' else 0)) u := fun q ↦ by
      by_cases hqk : q.1 = k
      · simp only [hqk, ite_true]; exact (coord q.2).differentiableAt.const_mul (a q)
      · simp only [hqk, ite_false, mul_zero]; exact differentiableAt_const 0
    have hproj_eq : (fderiv ℝ F u (vDir r w)).ofLp k =
        fderiv ℝ (fun u' ↦ hk_chart k u' +
          ∑ q : Fin m × Fin (d' + 1), a q * (if q.1 =
            k then coord q.2 u' else 0)) u (vDir r w) := by
      rw [← hev_k.fderiv_eq, hfd_k.fderiv]; rfl
    rw [hproj_eq, fderiv_fun_add hdiff_hk (DifferentiableAt.fun_sum fun q _ ↦ hdiff_q q),
      add_apply, fderiv_fun_sum fun q _ ↦ hdiff_q q, FunLike.coe_sum, Finset.sum_apply]
    change fderiv ℝ (hk_chart k) u (vDir r w) + _ =
      fderiv ℝ (hk_chart k) u (vDir r w) + ∑ q : Fin m × Fin (d' + 1), a q * c_mat r (u, w) k q
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hqk : q.1 = k
    · simp only [hqk, ite_true, c_mat]
      rw [fderiv_const_mul (coord q.2).differentiableAt, smul_apply, smul_eq_mul,
        (coord q.2).fderiv, hcoord_b]
    · simp [hqk, c_mat]
  intro v₁ v₂ hv; by_contra hne
  have hker : fderiv ℝ F u (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  have hrepr_ne : (fun l : Fin (d' + 1) ↦ b.repr (v₁ - v₂) l) ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hne (by
      rw [← b.sum_repr (v₁ - v₂)]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [congrFun h0 l, Pi.zero_apply, zero_smul])
  obtain ⟨r, c, w, hc_ne, hwB, hv_eq⟩ := exists_face_normalization hrepr_ne
  have hv_lin : v₁ - v₂ = c • vDir r w := by
    rw [← b.sum_repr (v₁ - v₂), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl := congrFun hv_eq l; simp only [Pi.smul_apply, smul_eq_mul] at hl; rw [hl, mul_smul]
  rw [hv_lin, map_smul, smul_eq_zero] at hker
  apply ha_good r (Finset.mem_univ r) (u, w) ⟨⟨y, hyK, rfl⟩, fun i _ ↦ hwB i⟩
  funext k
  have hk := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp k) (hker.resolve_left hc_ne)
  rwa [hcoord_F k r w, WithLp.ofLp_zero, Pi.zero_apply] at hk

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
open scoped TauCeti.ManifoldWeakWhitney in
private def CleanDelayPair (φ : M ≃ₘ^∞⟮I, I⟯ M) (x₀ y₀ : M) : Prop :=
  let m := 2 * Module.finrank ℝ E + 1
  ∃ (Ox Oy Kx Ky : Set M),
    IsOpen Ox ∧ x₀ ∈ Ox ∧ IsOpen Oy ∧ y₀ ∈ Oy ∧ IsCompact Kx ∧ Ox ⊆ Kx ∧ IsCompact Ky ∧ Oy ⊆ Ky ∧
    ∀ (h : C^∞⟮I, M; ℝ⟯) (U : Set C^∞⟮I, M; ℝ⟯), IsOpen U → h ∈ U →
      ∃ h' ∈ U, ∀ q ∈ Kx ×ˢ Ky, delayTupleMap φ h' m q.1 ≠ delayTupleMap φ h' m q.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private lemma CleanDelayPair.symm {φ : M ≃ₘ^∞⟮I, I⟯ M} {x₀ y₀ : M}
    (h : CleanDelayPair (I := I) φ x₀ y₀) : CleanDelayPair (I := I) φ y₀ x₀ := by
  obtain ⟨Ox, Oy, Kx, Ky, hOx, hx₀, hOy, hy₀, hKx, hOxKx, hKy, hOyKy, hclean⟩ := h
  exact ⟨Oy, Ox, Ky, Kx, hOy, hy₀, hOx, hx₀, hKy, hOyKy, hKx, hOxKx, fun h U hU hhU ↦ by
    obtain ⟨h', hh'U, hsep⟩ := hclean h U hU hhU
    exact ⟨h', hh'U, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ (hsep (y, x) ⟨hy, hx⟩).symm⟩⟩

open scoped TauCeti.ManifoldWeakWhitney in
private lemma step3_clean_pair_of_surj
    (φ : M ≃ₘ^∞⟮I, I⟯ M) {x₀ y₀ : M} {ι : Type*} [Fintype ι] (ψ : ι → C^∞⟮I, M; ℝ⟯)
    {Vx Vy : Set M} (hVx_open : IsOpen Vx) (hx₀Vx : x₀ ∈ Vx)
    (hVx_src : Vx ⊆ (extChartAt I x₀).source)
    (hVy_open : IsOpen Vy) (hy₀Vy : y₀ ∈ Vy) (hVy_src : Vy ⊆ (extChartAt I y₀).source)
    (L₀ : (ι → ℝ) →L[ℝ] (Fin (2 * Module.finrank ℝ E + 1) → ℝ)) (hL₀_surj : Function.Surjective L₀)
    (hlin : ∀ x ∈ Vx, ∀ y ∈ Vy, ∀ a : ι → ℝ, ∀ j : Fin (2 * Module.finrank ℝ E + 1),
      ∑ i : ι, a i * (ψ i (φ^[j.val] x) - ψ i (φ^[j.val] y)) = L₀ a j) :
    CleanDelayPair (I := I) φ x₀ y₀ := by
  classical
  let m := 2 * Module.finrank ℝ E + 1
  obtain ⟨Kx, hKx_nhds, hKx_closed, hKx_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hVx_open.mem_nhds hx₀Vx)
  obtain ⟨Ox, hOx_sub, hOx_open, hx₀Ox⟩ := _root_.mem_nhds_iff.mp hKx_nhds
  obtain ⟨Ky, hKy_nhds, hKy_closed, hKy_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hVy_open.mem_nhds hy₀Vy)
  obtain ⟨Oy, hOy_sub, hOy_open, hy₀Oy⟩ := _root_.mem_nhds_iff.mp hKy_nhds
  refine ⟨Ox, Oy, Kx, Ky, hOx_open, hx₀Ox, hOy_open, hy₀Oy,
    hKx_closed.isCompact, hOx_sub, hKy_closed.isCompact, hOy_sub, fun h U hU_open hhU ↦ ?_⟩
  let Uz : Set E := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' Vx
  let Kz : Set E := (extChartAt I x₀) '' Kx
  have hKz_sub : Kz ⊆ Uz := fun _ ⟨x, hx, he⟩ ↦ he ▸
    ⟨(extChartAt I x₀).map_source (hVx_src (hKx_sub hx)), by
      change (extChartAt I x₀).symm (extChartAt I x₀ x) ∈ Vx
      rw [(extChartAt I x₀).left_inv (hVx_src (hKx_sub hx))]; exact hKx_sub hx⟩
  let Uw : Set E := (extChartAt I y₀).target ∩ (extChartAt I y₀).symm ⁻¹' Vy
  let Kw : Set E := (extChartAt I y₀) '' Ky
  have hKw_sub : Kw ⊆ Uw := fun _ ⟨y, hy, he⟩ ↦ he ▸
    ⟨(extChartAt I y₀).map_source (hVy_src (hKy_sub hy)), by
      change (extChartAt I y₀).symm (extChartAt I y₀ y) ∈ Vy
      rw [(extChartAt I y₀).left_inv (hVy_src (hKy_sub hy))]; exact hKy_sub hy⟩
  have hdim_lt : Module.finrank ℝ (E × E) < Module.finrank ℝ (Fin m → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, m]; omega
  let g : E × E → (Fin m → ℝ) := fun q j ↦
    h (φ^[j.val] ((extChartAt I x₀).symm q.1)) - h (φ^[j.val] ((extChartAt I y₀).symm q.2))
  have hg_diff : DifferentiableOn ℝ g (Uz ×ˢ Uw) := differentiableOn_pi.mpr fun j q hq ↦ by
    have hfk : ContMDiff I I ∞ (fun z : M ↦ φ^[j.val] z) := by
      rw [← Diffeomorph.coe_pow φ j.val]; exact (φ ^ j.val).contMDiff
    have h1 : DifferentiableAt ℝ (fun u ↦ h (φ^[j.val] ((extChartAt I x₀).symm u))) q.1 :=
      (((h.contMDiff.comp hfk).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm x₀)).contDiffOn.contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq.1.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun v ↦ h (φ^[j.val] ((extChartAt I y₀).symm v))) q.2 :=
      (((h.contMDiff.comp hfk).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm y₀)).contDiffOn.contDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds hq.2.1)).differentiableAt (by simp)
    exact ((h1.comp q differentiableAt_fst).sub
      (h2.comp q differentiableAt_snd)).differentiableWithinAt
  have hdense := dense_goodParam_of_surjective hdim_lt
    (((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
        (isOpen_extChartAt_target x₀) hVx_open).prod
      ((continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
        (isOpen_extChartAt_target y₀) hVy_open))
    ((hKx_closed.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt x₀).mono (hKx_sub.trans hVx_src))).prod
      (hKy_closed.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt y₀).mono (hKy_sub.trans hVy_src))))
    (prod_mono hKz_sub hKw_sub) hg_diff (differentiableOn_const L₀) (fun _ _ ↦ hL₀_surj)
  let pert : (ι → ℝ) → C^∞⟮I, M; ℝ⟯ := fun a ↦ h + ∑ i : ι, a i • ψ i
  have hpert0 : pert 0 = h := by simp [pert]
  obtain ⟨a, ha_U, ha_good⟩ := (dense_iff_inter_open.mp hdense) (pert ⁻¹' U)
    (hU_open.preimage (continuous_finsetLinearComb_manifoldWeakWhitney h ψ))
    ⟨0, by rw [mem_preimage, hpert0]; exact hhU⟩
  refine ⟨pert a, ha_U, ?_⟩
  rintro ⟨x, y⟩ ⟨hxK, hyK⟩ heq
  have hxVx : x ∈ Vx := hKx_sub hxK; have hyVy : y ∈ Vy := hKy_sub hyK
  apply ha_good (extChartAt I x₀ x, extChartAt I y₀ y) ⟨⟨x, hxK, rfl⟩, ⟨y, hyK, rfl⟩⟩
  funext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j) heq
  simp only [delayTupleMap_apply, WithLp.ofLp_toLp, pert, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sum, ContMDiffMap.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hj
  change g (extChartAt I x₀ x, extChartAt I y₀ y) j + L₀ a j = 0
  rw [← hlin x hxVx y hyVy a j]
  simp only [g, (extChartAt I x₀).left_inv (hVx_src hxVx),
    (extChartAt I y₀).left_inv (hVy_src hyVy)]
  have hdiff : ∑ i : ι, a i * (ψ i (φ^[j.val] x) - ψ i (φ^[j.val] y)) =
      (∑ i : ι, a i * ψ i (φ^[j.val] x)) - ∑ i : ι, a i * ψ i (φ^[j.val] y) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]; linarith

open scoped TauCeti.ManifoldWeakWhitney in
private lemma step3_clean_shifted_pair
    (φ : M ≃ₘ^∞⟮I, I⟯ M) {x₀ y₀ : M} {s : ℕ} (hs1 : 1 ≤ s)
    (hsm : s < 2 * Module.finrank ℝ E + 1) (hy₀_eq : y₀ = φ^[s] x₀)
    (hx₀ : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * Module.finrank ℝ E ∧ φ^[k] x₀ = x₀) :
    CleanDelayPair (I := I) φ x₀ y₀ := by
  classical
  let m := 2 * Module.finrank ℝ E + 1
  have horb_inj : Function.Injective (fun r : Fin (m + s) ↦ φ^[r.val] x₀) :=
    iterate_pairwise_ne_of_not_periodic φ hx₀ (by omega)
  let S : Finset M := Finset.univ.image fun r : Fin (m + s) ↦ φ^[r.val] x₀
  obtain ⟨U_nb, hU_open, hU_disj⟩ := exists_pairwiseDisjoint_open_nhds S
  have hzr_S : ∀ r : Fin (m + s), φ^[r.val] x₀ ∈ S := fun r ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  choose ψ W_ψ hW_open hW_mem hW_sub hψ_supp hψ_eq using fun r : Fin (m + s) ↦
    exists_smooth_bump_eq_one_near (I := I) (φ^[r.val] x₀)
      (hU_open _ (hzr_S r)).1 (hU_open _ (hzr_S r)).2
  have hfk_cont : ∀ k : ℕ, Continuous (fun z : M ↦ φ^[k] z) := fun k ↦ by
    rw [← Diffeomorph.coe_pow φ k]; exact (φ ^ k).continuous
  let Vx : Set M := (extChartAt I x₀).source ∩
    ⋂ j : Fin m, (fun z : M ↦ φ^[j.val] z) ⁻¹' W_ψ ⟨j.val, by omega⟩
  let Vy : Set M := (extChartAt I y₀).source ∩
    ⋂ j : Fin m, (fun z : M ↦ φ^[j.val] z) ⁻¹' W_ψ ⟨j.val + s, by omega⟩
  refine step3_clean_pair_of_surj φ ψ
    ((isOpen_extChartAt_source x₀).inter
      (isOpen_iInter_of_finite fun j : Fin m ↦
        (hW_open ⟨j.val, by omega⟩).preimage (hfk_cont j.val)))
    ⟨mem_extChartAt_source x₀, mem_iInter.mpr fun j : Fin m ↦ hW_mem ⟨j.val, by omega⟩⟩
    inter_subset_left
    ((isOpen_extChartAt_source y₀).inter
      (isOpen_iInter_of_finite fun j : Fin m ↦
        (hW_open ⟨j.val + s, by omega⟩).preimage (hfk_cont j.val)))
    ⟨mem_extChartAt_source y₀, mem_iInter.mpr fun j : Fin m ↦ by
      change φ^[j.val] y₀ ∈ W_ψ ⟨j.val + s, by omega⟩
      rw [hy₀_eq, ← Function.iterate_add_apply]; exact hW_mem ⟨j.val + s, by omega⟩⟩
    inter_subset_left (shiftDiffCLM m s) (surjective_shiftDiffCLM m s hs1) ?_
  intro x hxVx y hyVy a j
  have hψ_x : ∀ r : Fin (m + s), ψ r (φ^[j.val] x) = if r = ⟨j.val, by omega⟩ then 1 else 0 :=
    fun r ↦ by
    by_cases hrj : r = ⟨j.val, by omega⟩
    · subst hrj; simp [hψ_eq _ _ (mem_iInter.mp hxVx.2 j)]
    · simp only [hrj, ite_false]
      have hnot : φ^[j.val] x ∉ tsupport (ψ r : M → ℝ) := fun hs ↦
        Set.disjoint_left.mp (hU_disj _ (hzr_S r) _ (hzr_S ⟨j.val, by omega⟩)
            (fun h0 ↦ hrj (horb_inj h0)))
          (hψ_supp r hs) (hW_sub ⟨j.val, by omega⟩ (mem_iInter.mp hxVx.2 j))
      exact image_eq_zero_of_notMem_tsupport hnot
  have hψ_y : ∀ r : Fin (m + s),
      ψ r (φ^[j.val] y) = if r = ⟨j.val + s, by omega⟩ then 1 else 0 := fun r ↦ by
    by_cases hrj : r = ⟨j.val + s, by omega⟩
    · subst hrj; simp [hψ_eq _ _ (mem_iInter.mp hyVy.2 j)]
    · simp only [hrj, ite_false]
      have hnot : φ^[j.val] y ∉ tsupport (ψ r : M → ℝ) := fun hs ↦
        Set.disjoint_left.mp (hU_disj _ (hzr_S r) _ (hzr_S ⟨j.val + s, by omega⟩)
            (fun h0 ↦ hrj (horb_inj h0)))
          (hψ_supp r hs) (hW_sub ⟨j.val + s, by omega⟩ (mem_iInter.mp hyVy.2 j))
      exact image_eq_zero_of_notMem_tsupport hnot
  simp only [hψ_x, hψ_y, mul_sub, Finset.sum_sub_distrib, shiftDiffCLM_apply]
  congr 1 <;> simp

open scoped TauCeti.ManifoldWeakWhitney in
private lemma step3_clean_pair_left
    (φ : M ≃ₘ^∞⟮I, I⟯ M) {x₀ y₀ : M} (hne : x₀ ≠ y₀)
    (hx₀ : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * Module.finrank ℝ E ∧ φ^[k] x₀ = x₀) :
    CleanDelayPair (I := I) φ x₀ y₀ := by
  classical
  let m := 2 * Module.finrank ℝ E + 1
  have hφ_inj : Function.Injective (φ : M → M) := φ.injective
  by_cases hcoll : ∃ a b : Fin m, φ^[a.val] x₀ = φ^[b.val] y₀
  · obtain ⟨a, b, hab⟩ := hcoll
    have hab_ne : a.val ≠ b.val := fun h0 ↦ hne ((hφ_inj.iterate a.val) (h0 ▸ hab))
    rcases Nat.lt_or_gt.mp hab_ne with hlt | hlt
    · set s := b.val - a.val
      have hx₀_eq : x₀ = φ^[s] y₀ := hφ_inj.iterate a.val
        (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hab])
      have hy₀_not : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * Module.finrank ℝ E ∧ φ^[k] y₀ = y₀ := fun hper ↦
        hx₀ (hx₀_eq.symm ▸ (periodicPts_invariant φ (4 * Module.finrank ℝ E) s).mp hper)
      exact (step3_clean_shifted_pair φ (s := s) (by omega) (by omega) hx₀_eq hy₀_not).symm
    · set s := a.val - b.val
      have hy₀_eq : y₀ = φ^[s] x₀ := hφ_inj.iterate b.val
        (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, ← hab])
      exact step3_clean_shifted_pair φ (s := s) (by omega) (by omega) hy₀_eq hx₀
  · push Not at hcoll
    have horb_inj : Function.Injective (fun k : Fin m ↦ φ^[k.val] x₀) :=
      iterate_pairwise_ne_of_not_periodic φ hx₀ (by omega)
    let S : Finset M := (Finset.univ.image fun k : Fin m ↦ φ^[k.val] x₀) ∪
      (Finset.univ.image fun j : Fin m ↦ φ^[j.val] y₀)
    obtain ⟨U_nb, hU_open, hU_disj⟩ := exists_pairwiseDisjoint_open_nhds S
    have hxk_S : ∀ k : Fin m, φ^[k.val] x₀ ∈ S := fun k ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hyj_S : ∀ j : Fin m, φ^[j.val] y₀ ∈ S := fun j ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    choose ψ W_ψ hW_open hW_mem hW_sub hψ_supp hψ_eq using fun k : Fin m ↦
      exists_smooth_bump_eq_one_near (I := I) (φ^[k.val] x₀)
        (hU_open _ (hxk_S k)).1 (hU_open _ (hxk_S k)).2
    have hfk_cont : ∀ k : Fin m, Continuous (fun z : M ↦ φ^[k.val] z) := fun k ↦ by
      rw [← Diffeomorph.coe_pow φ k.val]; exact (φ ^ k.val).continuous
    let Vx : Set M := (extChartAt I x₀).source ∩
      ⋂ k : Fin m, (fun z : M ↦ φ^[k.val] z) ⁻¹' W_ψ k
    let Vy : Set M := (extChartAt I y₀).source ∩
      ⋂ j : Fin m, (fun z : M ↦ φ^[j.val] z) ⁻¹' U_nb (φ^[j.val] y₀)
    refine step3_clean_pair_of_surj φ ψ
      ((isOpen_extChartAt_source x₀).inter
        (isOpen_iInter_of_finite fun k : Fin m ↦ (hW_open k).preimage (hfk_cont k)))
      ⟨mem_extChartAt_source x₀, mem_iInter.mpr hW_mem⟩ inter_subset_left
      ((isOpen_extChartAt_source y₀).inter
        (isOpen_iInter_of_finite fun j : Fin m ↦ (hU_open _ (hyj_S j)).1.preimage (hfk_cont j)))
      ⟨mem_extChartAt_source y₀, mem_iInter.mpr fun j ↦ (hU_open _ (hyj_S j)).2⟩ inter_subset_left
      (ContinuousLinearMap.id ℝ (Fin m → ℝ)) Function.surjective_id ?_
    intro x hxVx y hyVy a j
    have hψ_x : ∀ k : Fin m, ψ k (φ^[j.val] x) = if k = j then 1 else 0 := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [hψ_eq k _ (mem_iInter.mp hxVx.2 k)]
      · simp only [hkj, ite_false]
        have hnot : φ^[j.val] x ∉ tsupport (ψ k : M → ℝ) := fun hs ↦
          Set.disjoint_left.mp (hU_disj _ (hxk_S k) _ (hxk_S j) (fun h0 ↦ hkj (horb_inj h0)))
            (hψ_supp k hs) (hW_sub j (mem_iInter.mp hxVx.2 j))
        exact image_eq_zero_of_notMem_tsupport hnot
    have hψ_y : ∀ k : Fin m, ψ k (φ^[j.val] y) = 0 := fun k ↦ by
      have hnot : φ^[j.val] y ∉ tsupport (ψ k : M → ℝ) := fun hs ↦
        Set.disjoint_left.mp (hU_disj _ (hxk_S k) _ (hyj_S j) (hcoll k j))
          (hψ_supp k hs) (mem_iInter.mp hyVy.2 j)
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hψ_x, hψ_y]

omit [T2Space M] in
open scoped TauCeti.ManifoldWeakWhitney in
private lemma dense_observable_delayTuple_isSmoothEmbedding_zeroDim
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (hd0 : Module.finrank ℝ E = 0) :
    Dense {h : C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayTupleMap φ h (2 * Module.finrank ℝ E + 1))} := by
  classical
  have hE : Subsingleton E := Module.finrank_zero_iff.mp hd0
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsrc_eq : (extChartAt I x).source = {x} := by
      ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · exact (extChartAt I x).injOn hy (mem_extChartAt_source (I := I) x) (Subsingleton.elim _ _)
      · rw [mem_singleton_iff.mp hy]; exact mem_extChartAt_source (I := I) x
    rw [← hsrc_eq]; exact isOpen_extChartAt_source x
  have hfinM : Finite M := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have _ : Fintype M := Fintype.ofFinite M
  let eM : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  have hu_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M ↦ ((eM x).val : ℝ)) := fun x ↦
    contMDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_discrete {x}).mem_nhds (mem_singleton x))
        fun y hy ↦ by rw [mem_singleton_iff.mp hy])
  let u : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ ((eM x).val : ℝ), hu_smooth⟩
  rw [dense_iff_inter_open]; intro U hU ⟨h₀, hh₀⟩
  have hcont : Continuous (fun t : ℝ ↦ h₀ + t • u) :=
    (continuous_add_manifoldWeakWhitney (I := I) (M := M) (F := ℝ) (n := ∞)).comp
      (continuous_const.prodMk
        ((continuous_smul_manifoldWeakWhitney (I := I) (M := M) (F := ℝ) (n := ∞)).comp
          (continuous_id.prodMk continuous_const)))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hU.mem_nhds hh₀))
  let badT : Set ℝ := (fun q : M × M ↦ (h₀ q.2 - h₀ q.1) / (u q.1 - u q.2)) '' Set.univ
  obtain ⟨t, ht_Ioo, ht_notBad⟩ :=
    ((Set.Ioo_infinite hδ_pos).sdiff (Set.finite_univ.image _ : badT.Finite)).nonempty
  set h : C^∞⟮I, M; ℝ⟯ := h₀ + t • u
  have hh_inj : Function.Injective (h : M → ℝ) := fun x y hxy ↦ by
    by_contra hne
    simp only [h, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hxy
    have hune : u x - u y ≠ 0 := fun h0 ↦
      hne (eM.injective (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0))))
    exact ht_notBad ⟨(x, y), mem_univ _, (eq_div_of_mul_eq hune (by linarith)).symm⟩
  have hf_inj : Function.Injective (delayTupleMap φ h (2 * Module.finrank ℝ E + 1)) := fun x y hxy ↦
    hh_inj (by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)) ↦
        v.ofLp ⟨0, by omega⟩) hxy
      simpa [delayTupleMap_apply] using h0)
  have hf_imm : Manifold.IsImmersion I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
      (delayTupleMap φ h (2 * Module.finrank ℝ E + 1)) :=
    (delayTupleMap φ h (2 * Module.finrank ℝ E + 1)).contMDiff.isImmersion_of_injective_mfderiv
      (by simp) fun x _ _ _ ↦ by
        have _ : Subsingleton (TangentSpace I x) := hE; exact Subsingleton.elim _ _
  exact ⟨h, hδ_ball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos ht_Ioo.1]; exact ht_Ioo.2),
    ⟨hf_imm, ((delayTupleMap φ h (2 * Module.finrank ℝ E +
      1)).contMDiff.continuous.isClosedEmbedding
      hf_inj).isEmbedding⟩⟩

/-- **Fixed-diffeomorphism observable density for discrete Takens delay embeddings.**
On a compact Hausdorff boundaryless smooth manifold `M`, let `φ : M ≃ₘ^∞⟮I, I⟯ M` be a smooth
diffeomorphism whose periodic points up to period `4 * finrank ℝ E` are generic
(`HasGenericPeriodicPoints I φ (4 * Module.finrank ℝ E)`). Then the smooth scalar observables
`h : C^∞⟮I, M; ℝ⟯` whose `(2 * finrank ℝ E + 1)`-step delay reconstruction map
`delayTupleMap φ h (2 * finrank ℝ E + 1)` is a smooth embedding form a dense subset in the weak
Whitney `C^∞` topology. -/
theorem dense_observable_delayTuple_isSmoothEmbedding
    (φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : HasGenericPeriodicPoints I φ (4 * Module.finrank ℝ E)) :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    Dense {h : C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (delayTupleMap φ h (2 * Module.finrank ℝ E + 1))} := by
  classical
  open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney in
  by_cases hd0 : Module.finrank ℝ E = 0
  · exact dense_observable_delayTuple_isSmoothEmbedding_zeroDim φ hd0
  · obtain ⟨d', hd⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hPer_fin :=
      finite_periodicPts_of_isNondegeneratePeriodicUpTo φ (4 * Module.finrank ℝ E)
        hφ.isNondegeneratePeriodicUpTo
    let m := 2 * Module.finrank ℝ E + 1
    have hdelay_cont : Continuous (fun h : C^∞⟮I, M; ℝ⟯ ↦ delayTupleMap φ h m) :=
      (continuous_delayTupleMap (I := I) (M := M) m).comp (continuous_const.prodMk continuous_id)
    rw [dense_iff_inter_open]; intro U_h hUh_open ⟨h₀, hh₀⟩
    obtain ⟨h₁, U₁, W, hU₁_open, hh₁U₁, hU₁_sub, hW_open, hU₁_imm, hU₁_sep⟩ :=
      step1_perturb_periodic φ hφ hPer_fin h₀ hUh_open hh₀
    set Z := hPer_fin.toFinset
    let K_out : Set M := (⋃ z ∈ Z, W z)ᶜ
    have hK_out_compact : IsCompact K_out :=
      (isOpen_biUnion fun z hz ↦ (hW_open z hz).1).isClosed_compl.isCompact
    choose O_f K_f hOf_open hOf_mem hKf_compact hOf_sub hKf_clean using fun x : K_out ↦
      step2_clean_compact_nonperiodic hd φ (fun hx_per ↦ by
        have hxZ : x.val ∈ Z := hPer_fin.mem_toFinset.mpr hx_per
        exact x.property (mem_biUnion hxZ (hW_open x.val hxZ).2))
    obtain ⟨s_f, hs_f⟩ := hK_out_compact.elim_finite_subcover O_f hOf_open fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hOf_mem ⟨x, hx⟩⟩
    obtain ⟨h₂, hh₂U₁, hh₂_out⟩ := exists_mem_open_forall_finset
      (P := fun i h ↦ ∀ y ∈ K_f i, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (delayTupleMap φ h m) y))
      hU₁_open hh₁U₁
      (fun i ↦ (isOpen_setOf_forall_injective_mfderiv_on_compact (hKf_compact i)).preimage
        hdelay_cont)
      hKf_clean s_f
    have hh₂_imm : Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (delayTupleMap φ h₂ m) := by
      refine (delayTupleMap φ h₂ m).contMDiff.isImmersion_of_injective_mfderiv (by simp) fun y ↦ ?_
      by_cases hyW : y ∈ ⋃ z ∈ Z, W z
      · obtain ⟨z, hzZ, hyz⟩ := mem_iUnion₂.mp hyW; exact hU₁_imm h₂ hh₂U₁ z hzZ y hyz
      · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs_f hyW); exact hh₂_out i hi y (hOf_sub i hyi)
    have hopen_imm : IsOpen {h : C^∞⟮I, M; ℝ⟯ |
        Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (delayTupleMap φ h m)} :=
      (ContMDiffMap.isOpen_setOf_isImmersion (I := I)
        (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := M)
        (N := EuclideanSpace ℝ (Fin m)) (by simp)).preimage hdelay_cont
    obtain ⟨C, hC_open, hC_cov, U_loc, hU_loc_nhds, hU_loc_inj⟩ :=
      ContMDiffMap.exists_finite_cover_uniform_injOn_of_isImmersion
        (delayTupleMap φ h₂ m) hh₂_imm (by simp)
    obtain ⟨U_loc', hU_loc'_sub, hU_loc'_open, hh₂U_loc'⟩ :=
      _root_.mem_nhds_iff.mp (hdelay_cont.continuousAt.preimage_mem_nhds hU_loc_nhds)
    let W_diag : Set (M × M) :=
      (⋃ V ∈ C, V ×ˢ V) ∪ (⋃ p ∈ Z, ⋃ q ∈ Z.erase p, W p ×ˢ W q)
    have hW_diag_open : IsOpen W_diag :=
      (isOpen_biUnion fun V hV ↦ (hC_open V hV).prod (hC_open V hV)).union
        (isOpen_biUnion fun p hp ↦ isOpen_biUnion fun q hq ↦
          (hW_open p hp).1.prod (hW_open q (Finset.mem_of_mem_erase hq)).1)
    let Δ_rem : Set (M × M) := W_diagᶜ
    have hpair : ∀ q : Δ_rem, CleanDelayPair (I := I) φ q.val.1 q.val.2 := by
      intro q
      have hne : q.val.1 ≠ q.val.2 := fun heq ↦ by
        obtain ⟨V, hVC, hxV⟩ := mem_iUnion₂.mp (hC_cov.symm.subset (mem_univ q.val.1))
        exact q.property (Or.inl (mem_biUnion hVC ⟨hxV, heq ▸ hxV⟩))
      have hnon : (¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * Module.finrank ℝ E ∧ φ^[k] q.val.1 = q.val.1) ∨
          (¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * Module.finrank ℝ E ∧ φ^[k] q.val.2 = q.val.2) := by
        by_contra hall; push Not at hall
        have hxZ : q.val.1 ∈ Z := hPer_fin.mem_toFinset.mpr hall.1
        have hyZ : q.val.2 ∈ Z := hPer_fin.mem_toFinset.mpr hall.2
        exact q.property (Or.inr (mem_biUnion hxZ
          (mem_biUnion (Finset.mem_erase.mpr ⟨hne.symm, hyZ⟩)
          ⟨(hW_open q.val.1 hxZ).2, (hW_open q.val.2 hyZ).2⟩)))
      rcases hnon with hx₀ | hy₀
      · exact step3_clean_pair_left φ hne hx₀
      · exact (step3_clean_pair_left φ hne.symm hy₀).symm
    choose Ox Oy Kx Ky hOx_open hOx_mem hOy_open hOy_mem hKx_comp hOx_sub hKy_comp hOy_sub
      hK_clean using hpair
    obtain ⟨s_p, hs_p⟩ := hW_diag_open.isClosed_compl.isCompact.elim_finite_subcover
      (fun q : Δ_rem ↦ Ox q ×ˢ Oy q) (fun q ↦ (hOx_open q).prod (hOy_open q))
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hOx_mem ⟨z, hz⟩, hOy_mem ⟨z, hz⟩⟩)
    obtain ⟨h₃, hh₃U₂, hh₃_sep⟩ := exists_mem_open_forall_finset
      (P := fun i h ↦ ∀ z ∈ Kx i ×ˢ Ky i, delayTupleMap φ h m z.1 ≠ delayTupleMap φ h m z.2)
      ((hU₁_open.inter hopen_imm).inter hU_loc'_open) ⟨⟨hh₂U₁, hh₂_imm⟩, hh₂U_loc'⟩
      (fun i ↦ isOpen_setOf_forall_ne_on_compact hdelay_cont ((hKx_comp i).prod (hKy_comp i)))
      hK_clean s_p
    have hh₃_inj : Function.Injective (delayTupleMap φ h₃ m) := by
      intro x y hxy; by_contra hne
      by_cases hdiag : (x, y) ∈ W_diag
      · rcases hdiag with hCmem | hWmem
        · obtain ⟨V, hVC, hxV, hyV⟩ := mem_iUnion₂.mp hCmem
          exact hne (hU_loc_inj (delayTupleMap φ h₃ m) (hU_loc'_sub hh₃U₂.2) V hVC hxV hyV hxy)
        · obtain ⟨p, hpZ, hqmem⟩ := mem_iUnion₂.mp hWmem
          obtain ⟨q, hqer, hxWp, hyWq⟩ := mem_iUnion₂.mp hqmem
          obtain ⟨hqp, hqZ⟩ := Finset.mem_erase.mp hqer
          have hval_ne := hU₁_sep h₃ hh₃U₂.1.1 p hpZ q hqZ hqp.symm x hxWp y hyWq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨0, by omega⟩) hxy
          exact hval_ne (by simpa [delayTupleMap_apply] using h0)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs_p hdiag)
        exact hh₃_sep i hi (x, y) ⟨hOx_sub i hzi.1, hOy_sub i hzi.2⟩ hxy
    exact ⟨h₃, hU₁_sub hh₃U₂.1.1,
      ⟨hh₃U₂.1.2,
        ((delayTupleMap φ h₃ m).contMDiff.continuous.isClosedEmbedding hh₃_inj).isEmbedding⟩⟩

end DensityProof

end Dynamics
