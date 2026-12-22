module

public import PaperLib.Optimization.Control.AffineLPV
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Affine Linear Parameter-Varying Systems: Identifiability, Reachability, and Observability

This module develops the dual-point identifiability characterization and finite-horizon Kalman
criteria for discrete-time affine linear parameter-varying (AF-LPV) state-space systems built on
`Dynamics.AffineLPV`:

1. **Dual points from linear independence and Markov characterization of I/O equivalence**:
   existence of biorthogonal scheduling points `Dynamics.exists_dual_points_of_linearIndependent`
   for any finite linearly independent family `f : α → (P → K)` over a field `K`, affine dual
   points and full affine span
   (`Dynamics.AffineLPV.affineIndependent_of_linearIndependent_augBasis`,
   `Dynamics.AffineLPV.linearIndependent_augBasis_iff_affineSpan_eq_top`), and the exact
   equivalence `Dynamics.AffineLPV.isIOEquivalent_iff_markov` under linear independence of
   `augBasis`.
2. **Reachability, observability, finite-horizon stabilization, and extended rank criteria**:
   `Dynamics.AffineLPV.reachSubmodule`, `Dynamics.AffineLPV.unobsSubmodule`, finite-horizon
   stabilization at `dim` (`Dynamics.AffineLPV.reachSubmoduleUpTo_dim`,
   `Dynamics.AffineLPV.unobsSubmoduleUpTo_dim`), and stacked extended reachability and
   observability matrix ranks (`Dynamics.AffineLPV.extendedReachRank`,
   `Dynamics.AffineLPV.extendedObsRank`).

## Main declarations

- `Dynamics.exists_dual_points_of_linearIndependent`,
  `Dynamics.AffineLPV.exists_dual_points_of_linearIndependent_augBasis`,
  `Dynamics.AffineLPV.exists_affine_dual_points_of_linearIndependent_augBasis`,
  `Dynamics.AffineLPV.affineIndependent_of_linearIndependent_augBasis`,
  `Dynamics.AffineLPV.linearIndependent_augBasis_iff_affineSpan_eq_top`,
  `Dynamics.AffineLPV.isIOEquivalent_of_markovParam_eq`,
  `Dynamics.AffineLPV.isIOEquivalent_iff_markov`.
- `Dynamics.AffineLPV.reachSubmoduleUpTo`, `Dynamics.AffineLPV.reachSubmodule`,
  `Dynamics.AffineLPV.reachSubmoduleUpTo_dim`, `Dynamics.AffineLPV.IsReachable`,
  `Dynamics.AffineLPV.unobsSubmoduleUpTo`, `Dynamics.AffineLPV.unobsSubmodule`,
  `Dynamics.AffineLPV.unobsSubmoduleUpTo_dim`, `Dynamics.AffineLPV.IsObservable`,
  `Dynamics.AffineLPV.extendedReachMatrix`, `Dynamics.AffineLPV.extendedReachRank`,
  `Dynamics.AffineLPV.isReachable_iff_extendedReachRank`,
  `Dynamics.AffineLPV.extendedObsMatrix`, `Dynamics.AffineLPV.extendedObsRank`,
  `Dynamics.AffineLPV.isObservable_iff_extendedObsRank`.

## References

* Mihály Petreczky, Ziad Alkhoury, Guillaume Mercère, *On the equivalence between functionally
  affine LPV state-space representations and LFT models*, arXiv:2505.14993 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Dynamics

/-! ### 3. Dual points from linear independence and Markov characterization of I/O equivalence -/

section DualPoints

/-- Given any finite linearly independent family `f : α → P → K` over a field `K`, there exist
evaluation points `pts : α → P` and dual coefficients `c : α → α → K` forming a biorthogonal
system `∑ r, c i r * f j (pts r) = if j = i then 1 else 0`. -/
theorem exists_dual_points_of_linearIndependent {α P K : Type*} [Field K]
    [Fintype α] [DecidableEq α] (f : α → P → K) (hf : LinearIndependent K f) :
    ∃ (pts : α → P) (c : α → α → K),
      ∀ i j, ∑ r, c i r * f j (pts r) = if j = i then 1 else 0 := by
  let E : P → (α → K) := fun p j ↦ f j p
  let W : Submodule K (α → K) := Submodule.span K (Set.range E)
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφW⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let a : α → K := fun j ↦ φ (Pi.single j 1)
    have ha0 : a ≠ 0 := by
      intro ha
      apply hφ0
      refine LinearMap.ext fun v ↦ ?_
      have hv : v = ∑ j : α, v j • Pi.single j (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      have ha' : ∀ j, φ (Pi.single j (1 : K)) = 0 := congrFun ha
      simp [map_smul, ha']
    have hcomb : ∑ j : α, a j • f j = 0 := by
      ext p
      have hpW : E p ∈ W := Submodule.subset_span ⟨p, rfl⟩
      have hφp : φ (E p) = 0 := by
        have hmem : φ (E p) ∈ W.map φ := ⟨E p, hpW, rfl⟩
        rw [hφW] at hmem
        exact hmem
      have hEp : E p = ∑ j : α, f j p • Pi.single j (1 : K) := by
        ext j; simp [E, Finset.sum_apply, Pi.single_apply]
      rw [hEp, map_sum] at hφp
      simpa [Finset.sum_apply, smul_eq_mul, a, mul_comm] using hφp
    exact ha0 (funext fun j ↦ Fintype.linearIndependent_iff.mp hf a hcomb j)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range E)
  have hb_top : Submodule.span K b = ⊤ := hb_span.trans hW
  let B₀ : Module.Basis b K (α → K) :=
    Module.Basis.mk hb_li
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hb_top.ge)
  let _ : Fintype b := FiniteDimensional.fintypeBasisIndex B₀
  have hcard : Fintype.card b = Fintype.card α := by
    rw [← Module.finrank_eq_card_basis B₀, Module.finrank_fintype_fun_eq_card K]
  let e : α ≃ b := (Fintype.equivOfCardEq hcard).symm
  have hpts_ex : ∀ r : α, ∃ p : P, E p = (e r).val := fun r ↦ hb_sub (e r).property
  choose pts hpts using hpts_ex
  have hli_pts : LinearIndependent K (fun r ↦ E (pts r)) := by
    have heq : (fun r ↦ E (pts r)) = ((↑) : b → (α → K)) ∘ e := funext hpts
    rw [heq]
    exact hb_li.comp e e.injective
  classical
  let B : Module.Basis α K (α → K) := basisOfPiSpaceOfLinearIndependent hli_pts
  refine ⟨pts, fun i r ↦ B.repr (Pi.single i 1) r, fun i j ↦ ?_⟩
  have hrep := B.sum_repr (Pi.single i (1 : K))
  have hcoord := congrFun hrep j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B,
    coe_basisOfPiSpaceOfLinearIndependent, Pi.single_apply, E] at hcoord
  exact hcoord

/-- Specialization of `Dynamics.exists_dual_points_of_linearIndependent` to `sys.augBasis`. -/
theorem AffineLPV.exists_dual_points_of_linearIndependent_augBasis
    {P ι X U Y K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (sys : AffineLPV P ι X U Y K) (hli : LinearIndependent K sys.augBasis) :
    ∃ (pts : Option ι → P) (c : Option ι → Option ι → K),
      ∀ i j, ∑ r, c i r * sys.augBasis j (pts r) = if j = i then 1 else 0 :=
  exists_dual_points_of_linearIndependent sys.augBasis hli

/-- Affine dual points for `sys.basis` when `sys.augBasis` is linearly independent:
there exist `pts : Option ι → P` and affine weights `lam : ι → Option ι → K` summing to `1`
satisfying `∑ r, lam l r * sys.basis j (pts r) = if j = l then 1 else 0`. -/
theorem AffineLPV.exists_affine_dual_points_of_linearIndependent_augBasis
    {P ι X U Y K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (sys : AffineLPV P ι X U Y K) (hli : LinearIndependent K sys.augBasis) :
    ∃ (pts : Option ι → P) (lam : ι → Option ι → K),
      (∀ l, ∑ r, lam l r = 1) ∧
      ∀ l j, ∑ r, lam l r * sys.basis j (pts r) = if j = l then 1 else 0 := by
  obtain ⟨pts, c, hc⟩ := sys.exists_dual_points_of_linearIndependent_augBasis hli
  refine ⟨pts, fun l r ↦ c none r + c (some l) r, fun l ↦ ?_, fun l j ↦ ?_⟩
  · have h0 := hc none none
    have h1 := hc (some l) none
    simp only [augBasis_none, mul_one, ↓reduceIte, reduceCtorEq] at h0 h1
    simp only [Finset.sum_add_distrib, h0, h1, add_zero]
  · have h0 := hc none (some j)
    have h1 := hc (some l) (some j)
    simp only [augBasis_some, reduceCtorEq, ↓reduceIte, Option.some.injEq] at h0 h1
    simp only [add_mul, Finset.sum_add_distrib, h0, h1, zero_add]

/-- Linear independence of `sys.augBasis` yields affinely independent image points
`pts : Option ι → P` in `ι → K` and full affine span `⊤` of
`Set.range (fun p i ↦ sys.basis i p)`. -/
theorem AffineLPV.affineIndependent_of_linearIndependent_augBasis
    {P ι X U Y K : Type*} [Field K] [Finite ι]
    (sys : AffineLPV P ι X U Y K) (hli : LinearIndependent K sys.augBasis) :
    (∃ pts : Option ι → P,
      AffineIndependent K (fun r i ↦ sys.basis i (pts r))) ∧
    affineSpan K (Set.range (fun p i ↦ sys.basis i p)) = ⊤ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨pts, c, hc⟩ := sys.exists_dual_points_of_linearIndependent_augBasis hli
  let C : Matrix (Option ι) (Option ι) K := Matrix.of c
  let M : Matrix (Option ι) (Option ι) K := Matrix.of fun r j ↦ sys.augBasis j (pts r)
  have hCM : C * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, C, M, hc i j]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  have hMC : M * C = 1 := mul_eq_one_comm.mp hCM
  refine ⟨⟨pts, ?_⟩, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro w hw0 hwv r₀
    have hw_orth : ∀ j : Option ι, ∑ r, w r * sys.augBasis j (pts r) = 0 := by
      intro j
      cases j with
      | none => simpa [augBasis_none] using hw0
      | some i =>
        have h0 : (Finset.univ.weightedVSub (fun r i ↦ sys.basis i (pts r)) w) i = 0 := by
          rw [hwv]; rfl
        rw [Finset.weightedVSub_eq_linear_combination _ hw0] at h0
        simpa [Finset.sum_apply, smul_eq_mul] using h0
    calc w r₀
        = ∑ r, w r * (1 : Matrix (Option ι) (Option ι) K) r r₀ := by
            simp [Matrix.one_apply]
      _ = ∑ r, w r * ∑ j, sys.augBasis j (pts r) * c j r₀ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hrc := congrFun (congrFun hMC r) r₀
            simpa [Matrix.mul_apply, Matrix.of_apply, C, M] using congrArg (w r * ·) hrc.symm
      _ = ∑ j, c j r₀ * ∑ r, w r * sys.augBasis j (pts r) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 0 := by simp [hw_orth]
  · rw [eq_top_iff]
    intro v _
    let w : Option ι → K := fun r ↦ c none r + ∑ l : ι, v l * c (some l) r
    have hw1 : ∑ r : Option ι, w r = 1 := by
      have h0 : ∑ r, c none r = 1 := by simpa [augBasis_none] using hc none none
      have h1 : ∀ l : ι, ∑ r, c (some l) r = 0 := fun l ↦ by
        simpa [augBasis_none] using hc (some l) none
      simp only [w, Finset.sum_add_distrib, h0]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, h1]
    have hcomb : Finset.univ.affineCombination K (fun r i ↦ sys.basis i (pts r)) w = v := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      ext j
      have h0 : ∑ r, c none r * sys.basis j (pts r) = 0 := by
        simpa [augBasis_some] using hc none (some j)
      have h1 : ∀ l : ι, ∑ r, c (some l) r * sys.basis j (pts r) = if j = l then 1 else 0 :=
        fun l ↦ by simpa [augBasis_some] using hc (some l) (some j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, add_mul,
        Finset.sum_add_distrib, h0, zero_add, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, h1, mul_ite, mul_one, mul_zero]
      simp
    rw [← hcomb]
    have hsub : Set.range (fun r i ↦ sys.basis i (pts r)) ⊆
        Set.range (fun p i ↦ sys.basis i p) := by
      rintro _ ⟨r, rfl⟩
      exact ⟨pts r, rfl⟩
    refine affineSpan_mono K hsub ?_
    exact affineCombination_mem_affineSpan hw1 _

/-- `sys.augBasis` is linearly independent over `K` if and only if the feature image
`Set.range (fun p i ↦ sys.basis i p)` affinely spans `ι → K`. -/
theorem AffineLPV.linearIndependent_augBasis_iff_affineSpan_eq_top
    {P ι X U Y K : Type*} [Field K] [Finite ι] (sys : AffineLPV P ι X U Y K) :
    LinearIndependent K sys.augBasis ↔
      affineSpan K (Set.range (fun p i ↦ sys.basis i p)) = ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun h ↦ (sys.affineIndependent_of_linearIndependent_augBasis h).2, fun hsp ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let L : (ι → K) →ᵃ[K] K :=
    { toFun := fun v ↦ a none + ∑ i : ι, a (some i) * v i
      linear :=
        { toFun := fun v ↦ ∑ i : ι, a (some i) * v i
          map_add' := fun v w ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by simp [Finset.mul_sum, mul_left_comm] }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add,
          Finset.sum_add_distrib]
        ring }
  have hL_range : ∀ x ∈ Set.range (fun p i ↦ sys.basis i p), L x = 0 := by
    rintro x ⟨p, rfl⟩
    have hp := congrFun ha p
    simpa [L, Finset.sum_apply, Fintype.sum_option, augBasis_none, augBasis_some, smul_eq_mul]
      using hp
  have hL_all : ∀ v : ι → K, L v = 0 := by
    intro v
    have hv : v ∈ affineSpan K (Set.range (fun p i ↦ sys.basis i p)) := by
      rw [hsp]; trivial
    rw [mem_affineSpan_iff_eq_affineCombination] at hv
    obtain ⟨fs, w, hw1, rfl⟩ := hv
    rw [Finset.map_affineCombination _ _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    exact Finset.sum_eq_zero fun x _ ↦ by
      simp [hL_range _ ⟨x, rfl⟩]
  have h0 : a none = 0 := by simpa [L] using hL_all 0
  intro j
  cases j with
  | none => exact h0
  | some i =>
    classical
    have hi := hL_all (Pi.single i 1)
    simpa [L, h0, Pi.single_apply] using hi

/-- Equal `D` matrices and equal Markov parameters imply input-output equivalence whenever
`sys₁.basis = sys₂.basis` (over any commutative semiring). -/
theorem AffineLPV.isIOEquivalent_of_markovParam_eq
    {P ι X₁ X₂ U Y R : Type*} [CommSemiring R] [Fintype ι]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype U]
    {sys₁ : AffineLPV P ι X₁ U Y R} {sys₂ : AffineLPV P ι X₂ U Y R}
    (hbasis : sys₁.basis = sys₂.basis)
    (hD : ∀ i, sys₁.D i = sys₂.D i)
    (hM : ∀ v i j, sys₁.markovParam v i j = sys₂.markovParam v i j) :
    sys₁.IsIOEquivalent sys₂ := by
  have haug : sys₁.augBasis = sys₂.augBasis := by
    funext i p; cases i <;> simp [augBasis_none, augBasis_some, hbasis]
  rw [isIOEquivalent_iff_forall]
  intro u p t
  cases t with
  | zero =>
    rw [sys₁.ioMap_zero, sys₂.ioMap_zero]
    simp only [haug, hD]
  | succ k =>
    rw [sys₁.ioMap_eq_sum_markov, sys₂.ioMap_eq_sum_markov]
    simp only [haug, hD, hM]

private lemma sum_six_factor {α β K M : Type*} [CommSemiring K] [AddCommMonoid M]
    [Module K M] [Fintype α] [Fintype β]
    (f₁ : α → α → K) (f₂ : β → β → K) (f₃ : α → α → K) (g : α × β × α → M) :
    (∑ a₁ : α, ∑ a₂ : β, ∑ a₃ : α, ∑ b₁ : α, ∑ b₂ : α, ∑ b₃ : β,
      (f₁ a₁ b₁ * f₂ a₂ b₃ * f₃ a₃ b₂) • g (b₁, b₃, b₂)) =
    ∑ b₁ : α, ∑ b₂ : α, ∑ b₃ : β,
      ((∑ a₁ : α, f₁ a₁ b₁) * (∑ a₂ : β, f₂ a₂ b₃) * (∑ a₃ : α, f₃ a₃ b₂)) •
        g (b₁, b₃, b₂) := by
  let F : (α × β × α) → (α × α × β) → M := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ ↦
    (f₁ a₁ b₁ * f₂ a₂ b₃ * f₃ a₃ b₂) • g (b₁, b₃, b₂)
  have h1 :
      (∑ a₁ : α, ∑ a₂ : β, ∑ a₃ : α, ∑ b₁ : α, ∑ b₂ : α, ∑ b₃ : β,
        (f₁ a₁ b₁ * f₂ a₂ b₃ * f₃ a₃ b₂) • g (b₁, b₃, b₂)) =
      ∑ a : α × β × α, ∑ b : α × α × β, F a b := by
    simp only [Fintype.sum_prod_type, F]
  rw [h1, Finset.sum_comm]
  simp only [Fintype.sum_prod_type, F, ← Finset.sum_smul]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
    Finset.sum_congr rfl fun b₃ _ ↦ ?_
  congr 1
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc (∑ a₁ : α, ∑ a₂ : β, ∑ a₃ : α, f₁ a₁ b₁ * f₂ a₂ b₃ * f₃ a₃ b₂)
      = ∑ a₁ : α, ∑ a₃ : α, ∑ a₂ : β, f₁ a₁ b₁ * f₂ a₂ b₃ * f₃ a₃ b₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₃ : α, ∑ a₁ : α, ∑ a₂ : β, f₁ a₁ b₁ * f₂ a₂ b₃ * f₃ a₃ b₂ := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring

private def dualImpulse {U K : Type*} [Zero K] [One K] [DecidableEq U] (u₀ : U) : ℕ → U → K
  | 0 => Pi.single u₀ 1
  | _ + 1 => 0

private def dualSched {P ι : Type*} (pts : Option ι → P) (k : ℕ)
    (r_last : Option ι) (ρ : Fin k → Option ι) (r₀ : Option ι) : ℕ → P
  | 0 => pts r₀
  | m + 1 => if hm : m < k then pts (ρ ⟨m, hm⟩) else pts r_last

private lemma eval_ioMap_zero_dual {P ι X U Y K : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [Fintype X] [Fintype U] [DecidableEq U]
    (sys : AffineLPV P ι X U Y K) (aug : Option ι → P → K) (hsys : sys.augBasis = aug)
    (pts : Option ι → P) (c : Option ι → Option ι → K)
    (hc : ∀ i j, ∑ r, c i r * aug j (pts r) = if j = i then 1 else 0)
    (i : Option ι) (u₀ : U) :
    (∑ r : Option ι, c i r • sys.ioMap (dualImpulse u₀) (fun _ ↦ pts r) 0) =
      sys.D i *ᵥ Pi.single u₀ 1 := by
  simp only [AffineLPV.ioMap_zero, hsys, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hcomb : (∑ b : Option ι, ∑ r : Option ι,
      c i r • aug b (pts r) • (sys.D b *ᵥ dualImpulse u₀ 0)) =
      ∑ b : Option ι, (∑ r : Option ι, c i r * aug b (pts r)) •
        (sys.D b *ᵥ dualImpulse u₀ 0) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [smul_smul, Finset.sum_smul]
  rw [hcomb]
  simp [hc i, dualImpulse]

private lemma eval_ioMap_succ_dual {P ι X U Y K : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    (sys : AffineLPV P ι X U Y K) (aug : Option ι → P → K) (hsys : sys.augBasis = aug)
    (pts : Option ι → P) (c : Option ι → Option ι → K)
    (hc : ∀ i j, ∑ r, c i r * aug j (pts r) = if j = i then 1 else 0)
    (v : List (Option ι)) (i j : Option ι) (u₀ : U) :
    (∑ r_last : Option ι, ∑ ρ : Fin v.length → Option ι, ∑ r₀ : Option ι,
      (c i r_last * (∏ m : Fin v.length, c (v[(m : ℕ)]) (ρ m)) * c j r₀) •
        sys.ioMap (dualImpulse u₀) (dualSched pts v.length r_last ρ r₀) (v.length + 1)) =
      sys.markovParam v i j *ᵥ Pi.single u₀ 1 := by
  have hio_step : ∀ r_last ρ r₀,
      sys.ioMap (dualImpulse u₀) (dualSched pts v.length r_last ρ r₀) (v.length + 1) =
        ∑ i' : Option ι, ∑ j' : Option ι, ∑ w : Fin v.length → Option ι,
          (aug i' (pts r_last) *
            (∏ m : Fin v.length, aug (w m) (pts (ρ m))) *
            aug j' (pts r₀)) •
            (sys.markovParam (List.ofFn w) i' j' *ᵥ Pi.single u₀ 1) := by
    intro r_last ρ r₀
    rw [sys.ioMap_eq_sum_markov]
    have hu_succ : dualImpulse (K := K) u₀ (v.length + 1) = 0 := rfl
    rw [hu_succ]
    simp only [Matrix.mulVec_zero, smul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, hsys]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
        Finset.sum_congr rfl fun w _ ↦ ?_
      have hp_last : dualSched pts v.length r_last ρ r₀ (v.length + 1) = pts r_last := by
        simp [dualSched]
      have hp_prod : ∀ m : Fin v.length,
          dualSched pts v.length r_last ρ r₀ (0 + 1 + m) = pts (ρ m) := by
        intro m; simp [dualSched, Nat.add_comm 1 m.val, m.isLt]
      have hp_zero : dualSched pts v.length r_last ρ r₀ 0 = pts r₀ := rfl
      have hu0 : dualImpulse (K := K) u₀ 0 = Pi.single u₀ 1 := rfl
      simp_rw [hp_last, hp_zero, hp_prod, hu0]
    · intro s _ hne
      cases s with
      | zero => exact False.elim (hne rfl)
      | succ s =>
        have hus : dualImpulse (K := K) u₀ (s + 1) = 0 := rfl
        simp [hus]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos v.length)))
  simp_rw [hio_step, Finset.smul_sum, smul_smul]
  have hfac := sum_six_factor
    (fun r_last i' ↦ c i r_last * aug i' (pts r_last))
    (fun ρ w ↦ ∏ m : Fin v.length, c (v[(m : ℕ)]) (ρ m) * aug (w m) (pts (ρ m)))
    (fun r₀ j' ↦ c j r₀ * aug j' (pts r₀))
    (fun x ↦ sys.markovParam (List.ofFn x.2.1) x.1 x.2.2 *ᵥ Pi.single u₀ 1)
  have hrew :
      (∑ r_last, ∑ ρ : Fin v.length → Option ι, ∑ r₀, ∑ i', ∑ j',
        ∑ w : Fin v.length → Option ι,
        (c i r_last * (∏ m : Fin v.length, c (v[(m : ℕ)]) (ρ m)) * c j r₀ *
          (aug i' (pts r_last) *
            (∏ m : Fin v.length, aug (w m) (pts (ρ m))) *
            aug j' (pts r₀))) •
          (sys.markovParam (List.ofFn w) i' j' *ᵥ Pi.single u₀ 1)) =
      (∑ r_last, ∑ ρ : Fin v.length → Option ι, ∑ r₀, ∑ i', ∑ j',
        ∑ w : Fin v.length → Option ι,
        ((c i r_last * aug i' (pts r_last)) *
          (∏ m : Fin v.length, c (v[(m : ℕ)]) (ρ m) * aug (w m) (pts (ρ m))) *
          (c j r₀ * aug j' (pts r₀))) •
          (sys.markovParam (List.ofFn w) i' j' *ᵥ Pi.single u₀ 1)) := by
    refine Finset.sum_congr rfl fun r_last _ ↦ Finset.sum_congr rfl fun ρ _ ↦
      Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun i' _ ↦
      Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Finset.prod_mul_distrib]
    ring
  rw [hrew, hfac]
  have hprod_eq : ∀ w : Fin v.length → Option ι,
      (∑ ρ : Fin v.length → Option ι,
        ∏ m : Fin v.length, c (v[(m : ℕ)]) (ρ m) * aug (w m) (pts (ρ m))) =
        if w = (fun m : Fin v.length ↦ v[(m : ℕ)]) then 1 else 0 := by
    intro w
    rw [← Fintype.prod_sum (fun (m : Fin v.length) r ↦ c (v[(m : ℕ)]) r * aug (w m) (pts r))]
    simp_rw [fun (m : Fin v.length) ↦ hc (v[(m : ℕ)]) (w m)]
    by_cases hw : w = fun m : Fin v.length ↦ v[(m : ℕ)]
    · subst hw; simp
    · have hex : ∃ m : Fin v.length, w m ≠ v[(m : ℕ)] := by
        by_contra h
        push Not at h
        exact hw (funext h)
      obtain ⟨m, hm⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ m) (ite_eq_right_iff.mpr fun h ↦ absurd h hm),
        ite_eq_right_iff.mpr fun h ↦ absurd h hw]
  simp_rw [hc i, hc j, hprod_eq]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
      (fun h ↦ False.elim (h (Finset.mem_univ i))),
    Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
      (fun h ↦ False.elim (h (Finset.mem_univ j))),
    Finset.sum_eq_single (fun m : Fin v.length ↦ v[(m : ℕ)])
      (fun w _ hw ↦ by simp [hw]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  rw [List.ofFn_getElem]
  simp

/-- Under linear independence of `sys₁.augBasis`, two AF-LPV realizations with `sys₁.basis =
sys₂.basis` are input-output equivalent if and only if all `D i` and all Markov parameters
coincide. -/
theorem AffineLPV.isIOEquivalent_iff_markov
    {P ι X₁ X₂ U Y K : Type*} [Field K] [Fintype ι]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype U]
    (sys₁ : AffineLPV P ι X₁ U Y K) (sys₂ : AffineLPV P ι X₂ U Y K)
    (hbasis : sys₁.basis = sys₂.basis) (hli : LinearIndependent K sys₁.augBasis) :
    sys₁.IsIOEquivalent sys₂ ↔
      (∀ i, sys₁.D i = sys₂.D i) ∧ (∀ v i j, sys₁.markovParam v i j = sys₂.markovParam v i j) := by
  classical
  refine ⟨fun hio ↦ ?_, fun ⟨hD, hM⟩ ↦ isIOEquivalent_of_markovParam_eq hbasis hD hM⟩
  rw [isIOEquivalent_iff_forall] at hio
  have haug : sys₂.augBasis = sys₁.augBasis := by
    funext i p; cases i <;> simp [augBasis_none, augBasis_some, hbasis]
  obtain ⟨pts, c, hc⟩ := sys₁.exists_dual_points_of_linearIndependent_augBasis hli
  have hD : ∀ i, sys₁.D i = sys₂.D i := by
    intro i
    ext y u₀
    have hsum :
        (∑ r : Option ι, c i r • sys₁.ioMap (dualImpulse u₀) (fun _ ↦ pts r) 0) =
          ∑ r : Option ι, c i r • sys₂.ioMap (dualImpulse u₀) (fun _ ↦ pts r) 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hio (dualImpulse u₀) (fun _ ↦ pts r) 0]
    have h1 := eval_ioMap_zero_dual sys₁ sys₁.augBasis rfl pts c hc i u₀
    have h2 := eval_ioMap_zero_dual sys₂ sys₁.augBasis haug pts c hc i u₀
    have hvec := h1.symm.trans (hsum.trans h2)
    simpa [Matrix.mulVec_single] using congrFun hvec y
  refine ⟨hD, fun v i j ↦ ?_⟩
  ext y u₀
  have hsum :
      (∑ r_last : Option ι, ∑ ρ : Fin v.length → Option ι, ∑ r₀ : Option ι,
        (c i r_last * (∏ m : Fin v.length, c (v[(m : ℕ)]) (ρ m)) * c j r₀) •
          sys₁.ioMap (dualImpulse u₀) (dualSched pts v.length r_last ρ r₀) (v.length + 1)) =
      ∑ r_last : Option ι, ∑ ρ : Fin v.length → Option ι, ∑ r₀ : Option ι,
        (c i r_last * (∏ m : Fin v.length, c (v[(m : ℕ)]) (ρ m)) * c j r₀) •
          sys₂.ioMap (dualImpulse u₀) (dualSched pts v.length r_last ρ r₀) (v.length + 1) := by
    refine Finset.sum_congr rfl fun r_last _ ↦ Finset.sum_congr rfl fun ρ _ ↦
      Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [hio (dualImpulse u₀) (dualSched pts v.length r_last ρ r₀) (v.length + 1)]
  have h1 := eval_ioMap_succ_dual sys₁ sys₁.augBasis rfl pts c hc v i j u₀
  have h2 := eval_ioMap_succ_dual sys₂ sys₁.augBasis haug pts c hc v i j u₀
  have hvec := h1.symm.trans (hsum.trans h2)
  simpa [Matrix.mulVec_single] using congrFun hvec y

end DualPoints

/-! ### 4. Reachability, observability, finite-horizon stabilization, and extended rank criteria -/

section ReachObs

variable {P ι X U Y R : Type*}

section CommRingSubmodules
variable [CommRing R] [Fintype X] [DecidableEq X]

section ReachSubmodules
variable [Fintype U]

/-- Finite-horizon AF-LPV reachable submodule up to word length `< N`. -/
def AffineLPV.reachSubmoduleUpTo (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    Submodule R (X → R) :=
  ⨆ (v : List (Option ι)) (_ : v.length < N) (j : Option ι),
    LinearMap.range (wordMat sys.A v * sys.B j).mulVecLin

/-- Definitional unfolding of `Dynamics.AffineLPV.reachSubmoduleUpTo`. -/
theorem AffineLPV.reachSubmoduleUpTo_def (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    sys.reachSubmoduleUpTo N =
      ⨆ (v : List (Option ι)) (_ : v.length < N) (j : Option ι),
        LinearMap.range (wordMat sys.A v * sys.B j).mulVecLin := by
  rfl

/-- At horizon `0`, `reachSubmoduleUpTo` is `⊥`. -/
@[simp, grind =]
lemma AffineLPV.reachSubmoduleUpTo_zero (sys : AffineLPV P ι X U Y R) :
    sys.reachSubmoduleUpTo 0 = ⊥ := by
  simp [reachSubmoduleUpTo_def]

/-- Monotonicity of `reachSubmoduleUpTo` in the horizon `N`. -/
theorem AffineLPV.reachSubmoduleUpTo_mono (sys : AffineLPV P ι X U Y R) :
    Monotone sys.reachSubmoduleUpTo := by
  intro m n hmn
  exact iSup₂_mono' fun v hv ↦ ⟨v, lt_of_lt_of_le hv hmn, le_rfl⟩

/-- Infinite-horizon AF-LPV reachable submodule. -/
def AffineLPV.reachSubmodule (sys : AffineLPV P ι X U Y R) : Submodule R (X → R) :=
  ⨆ (v : List (Option ι)) (j : Option ι),
    LinearMap.range (wordMat sys.A v * sys.B j).mulVecLin

/-- Definitional unfolding of `Dynamics.AffineLPV.reachSubmodule`. -/
theorem AffineLPV.reachSubmodule_def (sys : AffineLPV P ι X U Y R) :
    sys.reachSubmodule =
      ⨆ (v : List (Option ι)) (j : Option ι),
        LinearMap.range (wordMat sys.A v * sys.B j).mulVecLin := by
  rfl

/-- Directed supremum of `reachSubmoduleUpTo` equals `reachSubmodule`. -/
theorem AffineLPV.iSup_reachSubmoduleUpTo (sys : AffineLPV P ι X U Y R) :
    (⨆ N : ℕ, sys.reachSubmoduleUpTo N) = sys.reachSubmodule := by
  refine le_antisymm (iSup_le fun N ↦ iSup₂_le fun v _ ↦ iSup_le fun j ↦
    le_iSup_of_le v (le_iSup_of_le j le_rfl)) ?_
  refine iSup_le fun v ↦ le_iSup_of_le (v.length + 1) ?_
  exact le_iSup₂_of_le v (Nat.lt_succ_self v.length) le_rfl

/-- One-step recursion for `reachSubmoduleUpTo`:
`reachSubmoduleUpTo (N + 1)` equals `reachSubmoduleUpTo 1 ⊔ ⨆ i, map (A i).mulVecLin
(reachSubmoduleUpTo N)`. -/
theorem AffineLPV.reachSubmoduleUpTo_succ (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    sys.reachSubmoduleUpTo (N + 1) =
      sys.reachSubmoduleUpTo 1 ⊔
        ⨆ i : Option ι, Submodule.map (sys.A i).mulVecLin (sys.reachSubmoduleUpTo N) := by
  refine le_antisymm ?_ ?_
  · rw [reachSubmoduleUpTo_def]
    refine iSup₂_le fun v hv ↦ iSup_le fun j ↦ ?_
    cases v using List.reverseRecOn with
    | nil =>
      exact le_sup_of_le_left
        (le_iSup₂_of_le [] (Nat.zero_lt_one) (le_iSup_of_le j le_rfl))
    | append_singleton w i =>
      have hw : w.length < N := by simpa [List.length_append] using hv
      refine le_sup_of_le_right (le_iSup_of_le i ?_)
      rintro x ⟨u, rfl⟩
      refine ⟨(wordMat sys.A w * sys.B j) *ᵥ u, ?_, ?_⟩
      · exact Submodule.mem_iSup_of_mem w <| Submodule.mem_iSup_of_mem hw <|
          Submodule.mem_iSup_of_mem j ⟨u, rfl⟩
      · simp [wordMat_concat, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  · refine sup_le (sys.reachSubmoduleUpTo_mono (Nat.succ_le_succ (Nat.zero_le N))) ?_
    refine iSup_le fun i ↦ ?_
    rw [reachSubmoduleUpTo_def, Submodule.map_iSup]
    refine iSup_le fun v ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hv ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun j ↦ ?_
    rintro x ⟨z, ⟨u, rfl⟩, rfl⟩
    have hlen : (v ++ [i]).length < N + 1 := by simp; omega
    refine Submodule.mem_iSup_of_mem (v ++ [i]) <| Submodule.mem_iSup_of_mem hlen <|
      Submodule.mem_iSup_of_mem j ⟨u, ?_⟩
    simp [wordMat_concat, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- `reachSubmodule` is invariant under `(sys.A i).mulVecLin` for every `i`. -/
theorem AffineLPV.map_mulVecLin_reachSubmodule_le (sys : AffineLPV P ι X U Y R) (i : Option ι) :
    Submodule.map (sys.A i).mulVecLin sys.reachSubmodule ≤ sys.reachSubmodule := by
  rw [reachSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun v ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun j ↦ ?_
  rintro x ⟨z, ⟨u, rfl⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (v ++ [i]) <| Submodule.mem_iSup_of_mem j ⟨u, ?_⟩
  simp [wordMat_concat, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- An AF-LPV realization is reachable if `sys.reachSubmodule = ⊤`. -/
def AffineLPV.IsReachable (sys : AffineLPV P ι X U Y R) : Prop :=
  sys.reachSubmodule = ⊤

/-- Definitional unfolding of `Dynamics.AffineLPV.IsReachable`. -/
theorem AffineLPV.isReachable_def (sys : AffineLPV P ι X U Y R) :
    sys.IsReachable = (sys.reachSubmodule = ⊤) := by
  rfl

/-- Characterization of `Dynamics.AffineLPV.IsReachable`. -/
@[simp, grind =]
lemma AffineLPV.isReachable_iff (sys : AffineLPV P ι X U Y R) :
    sys.IsReachable ↔ sys.reachSubmodule = ⊤ := by
  rfl

end ReachSubmodules

/-- Finite-horizon AF-LPV unobservable submodule up to word length `< N`. -/
def AffineLPV.unobsSubmoduleUpTo (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    Submodule R (X → R) :=
  ⨅ (v : List (Option ι)) (_ : v.length < N) (i : Option ι),
    LinearMap.ker (sys.C i * wordMat sys.A v).mulVecLin

/-- Definitional unfolding of `Dynamics.AffineLPV.unobsSubmoduleUpTo`. -/
theorem AffineLPV.unobsSubmoduleUpTo_def (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    sys.unobsSubmoduleUpTo N =
      ⨅ (v : List (Option ι)) (_ : v.length < N) (i : Option ι),
        LinearMap.ker (sys.C i * wordMat sys.A v).mulVecLin := by
  rfl

/-- Membership characterization of `Dynamics.AffineLPV.unobsSubmoduleUpTo`. -/
@[simp, grind =]
lemma AffineLPV.mem_unobsSubmoduleUpTo_iff (sys : AffineLPV P ι X U Y R) (N : ℕ) (x : X → R) :
    x ∈ sys.unobsSubmoduleUpTo N ↔
      ∀ v : List (Option ι), v.length < N → ∀ i : Option ι,
        (sys.C i * wordMat sys.A v) *ᵥ x = 0 := by
  simp [unobsSubmoduleUpTo_def]

/-- At horizon `0`, `unobsSubmoduleUpTo` is `⊤`. -/
@[simp, grind =]
lemma AffineLPV.unobsSubmoduleUpTo_zero (sys : AffineLPV P ι X U Y R) :
    sys.unobsSubmoduleUpTo 0 = ⊤ := by
  simp [unobsSubmoduleUpTo_def]

/-- Antitonicity of `unobsSubmoduleUpTo` in the horizon `N`. -/
theorem AffineLPV.unobsSubmoduleUpTo_anti (sys : AffineLPV P ι X U Y R) :
    Antitone sys.unobsSubmoduleUpTo := by
  intro m n hmn x hx
  rw [mem_unobsSubmoduleUpTo_iff] at hx ⊢
  intro v hv i
  exact hx v (lt_of_lt_of_le hv hmn) i

/-- Infinite-horizon AF-LPV unobservable submodule. -/
def AffineLPV.unobsSubmodule (sys : AffineLPV P ι X U Y R) : Submodule R (X → R) :=
  ⨅ (v : List (Option ι)) (i : Option ι),
    LinearMap.ker (sys.C i * wordMat sys.A v).mulVecLin

/-- Definitional unfolding of `Dynamics.AffineLPV.unobsSubmodule`. -/
theorem AffineLPV.unobsSubmodule_def (sys : AffineLPV P ι X U Y R) :
    sys.unobsSubmodule =
      ⨅ (v : List (Option ι)) (i : Option ι),
        LinearMap.ker (sys.C i * wordMat sys.A v).mulVecLin := by
  rfl

/-- Membership characterization of `Dynamics.AffineLPV.unobsSubmodule`. -/
@[simp, grind =]
lemma AffineLPV.mem_unobsSubmodule_iff (sys : AffineLPV P ι X U Y R) (x : X → R) :
    x ∈ sys.unobsSubmodule ↔
      ∀ (v : List (Option ι)) (i : Option ι), (sys.C i * wordMat sys.A v) *ᵥ x = 0 := by
  simp [unobsSubmodule_def]

/-- Infimum of `unobsSubmoduleUpTo` equals `unobsSubmodule`. -/
theorem AffineLPV.iInf_unobsSubmoduleUpTo (sys : AffineLPV P ι X U Y R) :
    (⨅ N : ℕ, sys.unobsSubmoduleUpTo N) = sys.unobsSubmodule := by
  ext x
  simp only [Submodule.mem_iInf, mem_unobsSubmoduleUpTo_iff, mem_unobsSubmodule_iff]
  exact ⟨fun h v i ↦ h (v.length + 1) v (Nat.lt_succ_self v.length) i,
    fun h N v _ i ↦ h v i⟩

/-- One-step recursion for `unobsSubmoduleUpTo`:
`unobsSubmoduleUpTo (N + 1)` equals `unobsSubmoduleUpTo 1 ⊓ ⨅ j, comap (A j).mulVecLin
(unobsSubmoduleUpTo N)`. -/
theorem AffineLPV.unobsSubmoduleUpTo_succ (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    sys.unobsSubmoduleUpTo (N + 1) =
      sys.unobsSubmoduleUpTo 1 ⊓
        ⨅ j : Option ι, Submodule.comap (sys.A j).mulVecLin (sys.unobsSubmoduleUpTo N) := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply,
    mem_unobsSubmoduleUpTo_iff]
  constructor
  · intro hx
    refine ⟨fun v hv i ↦ hx v (lt_of_lt_of_le hv (Nat.succ_le_succ (Nat.zero_le N))) i, ?_⟩
    intro j v hv i
    have hlen : (j :: v).length < N + 1 := by simp [hv]
    simpa [wordMat_cons, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hx (j :: v) hlen i
  · rintro ⟨h0, hstep⟩ v hv i
    cases v with
    | nil => exact h0 [] Nat.zero_lt_one i
    | cons j w =>
      have hw : w.length < N := by simpa using hv
      simpa [wordMat_cons, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hstep j w hw i

/-- `unobsSubmodule` is invariant under `(sys.A j).mulVecLin` for every `j`. -/
theorem AffineLPV.map_mulVecLin_unobsSubmodule_le (sys : AffineLPV P ι X U Y R) (j : Option ι) :
    Submodule.map (sys.A j).mulVecLin sys.unobsSubmodule ≤ sys.unobsSubmodule := by
  rintro y ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_unobsSubmodule_iff] at hx
  rw [mem_unobsSubmodule_iff]
  intro v i
  change (sys.C i * wordMat sys.A v) *ᵥ (sys.A j *ᵥ x) = 0
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← wordMat_cons]
  exact hx (j :: v) i

/-- An AF-LPV realization is observable if `sys.unobsSubmodule = ⊥`. -/
def AffineLPV.IsObservable (sys : AffineLPV P ι X U Y R) : Prop :=
  sys.unobsSubmodule = ⊥

/-- Definitional unfolding of `Dynamics.AffineLPV.IsObservable`. -/
theorem AffineLPV.isObservable_def (sys : AffineLPV P ι X U Y R) :
    sys.IsObservable = (sys.unobsSubmodule = ⊥) := by
  rfl

/-- Characterization of `Dynamics.AffineLPV.IsObservable`. -/
@[simp, grind =]
lemma AffineLPV.isObservable_iff (sys : AffineLPV P ι X U Y R) :
    sys.IsObservable ↔ sys.unobsSubmodule = ⊥ := by
  rfl

/-- Stacked finite-horizon extended reachability matrix up to word length `< N`. -/
def AffineLPV.extendedReachMatrix (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    Matrix X ((Σ k : Fin N, Fin k.val → Option ι) × Option ι × U) R :=
  Matrix.of fun x ⟨⟨_, v⟩, j, u⟩ ↦ (wordMat sys.A (List.ofFn v) * sys.B j) x u

/-- Definitional unfolding of `Dynamics.AffineLPV.extendedReachMatrix`. -/
theorem AffineLPV.extendedReachMatrix_def (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    sys.extendedReachMatrix N =
      Matrix.of fun x ⟨⟨_, v⟩, j, u⟩ ↦ (wordMat sys.A (List.ofFn v) * sys.B j) x u := by
  rfl

/-- Entry evaluation of `Dynamics.AffineLPV.extendedReachMatrix`. -/
@[simp, grind =]
lemma AffineLPV.extendedReachMatrix_apply (sys : AffineLPV P ι X U Y R) (N : ℕ)
    (x : X) (k : Fin N) (v : Fin k.val → Option ι) (j : Option ι) (u : U) :
    sys.extendedReachMatrix N x (⟨k, v⟩, j, u) =
      (wordMat sys.A (List.ofFn v) * sys.B j) x u := by
  rfl

/-- Rank of the `dim`-horizon extended reachability matrix. -/
noncomputable def AffineLPV.extendedReachRank [Fintype ι] [Fintype U]
    (sys : AffineLPV P ι X U Y R) : ℕ :=
  (sys.extendedReachMatrix sys.dim).rank

/-- Definitional unfolding of `Dynamics.AffineLPV.extendedReachRank`. -/
theorem AffineLPV.extendedReachRank_def [Fintype ι] [Fintype U]
    (sys : AffineLPV P ι X U Y R) :
    sys.extendedReachRank = (sys.extendedReachMatrix sys.dim).rank := by
  rfl

/-- Stacked finite-horizon extended observability matrix up to word length `< N`. -/
def AffineLPV.extendedObsMatrix (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    Matrix ((Σ k : Fin N, Fin k.val → Option ι) × Option ι × Y) X R :=
  Matrix.of fun ⟨⟨_, v⟩, i, y⟩ x ↦ (sys.C i * wordMat sys.A (List.ofFn v)) y x

/-- Definitional unfolding of `Dynamics.AffineLPV.extendedObsMatrix`. -/
theorem AffineLPV.extendedObsMatrix_def (sys : AffineLPV P ι X U Y R) (N : ℕ) :
    sys.extendedObsMatrix N =
      Matrix.of fun ⟨⟨_, v⟩, i, y⟩ x ↦ (sys.C i * wordMat sys.A (List.ofFn v)) y x := by
  rfl

/-- Entry evaluation of `Dynamics.AffineLPV.extendedObsMatrix`. -/
@[simp, grind =]
lemma AffineLPV.extendedObsMatrix_apply (sys : AffineLPV P ι X U Y R) (N : ℕ)
    (k : Fin N) (v : Fin k.val → Option ι) (i : Option ι) (y : Y) (x : X) :
    sys.extendedObsMatrix N (⟨k, v⟩, i, y) x =
      (sys.C i * wordMat sys.A (List.ofFn v)) y x := by
  rfl

/-- Rank of the `dim`-horizon extended observability matrix. -/
noncomputable def AffineLPV.extendedObsRank (sys : AffineLPV P ι X U Y R) : ℕ :=
  (sys.extendedObsMatrix sys.dim).rank

/-- Definitional unfolding of `Dynamics.AffineLPV.extendedObsRank`. -/
theorem AffineLPV.extendedObsRank_def (sys : AffineLPV P ι X U Y R) :
    sys.extendedObsRank = (sys.extendedObsMatrix sys.dim).rank := by
  rfl

end CommRingSubmodules

section FieldStabilization
variable {K : Type*} [Field K] [Fintype X] [DecidableEq X]

private lemma chain_asc_stabilize {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : ℕ → Submodule K V) (hmono : Monotone F)
    (hstep : ∀ k, F k = F (k + 1) → F (k + 1) = F (k + 2)) :
    ∀ m, Module.finrank K V ≤ m → F m = F (Module.finrank K V) := by
  have hconst : ∀ k, F k = F (k + 1) → ∀ r, F (k + r) = F k := by
    intro k hk r
    induction r with
    | zero => rfl
    | succ r ih =>
      have hsucc : ∀ n, F k = F (k + 1) → F (k + n) = F (k + n + 1) := by
        intro n hn
        induction n with
        | zero => exact hn
        | succ n ihn => exact hstep (k + n) ihn
      rw [← Nat.add_assoc, ← hsucc r hk, ih]
  by_cases hex : ∃ k < Module.finrank K V, F k = F (k + 1)
  · obtain ⟨k, hk_lt, hkeq⟩ := hex
    intro m hm
    have hm1 : F m = F k := by
      have := hconst k hkeq (m - k)
      rwa [Nat.add_sub_cancel' (le_trans hk_lt.le hm)] at this
    have hd1 : F (Module.finrank K V) = F k := by
      have := hconst k hkeq (Module.finrank K V - k)
      rwa [Nat.add_sub_cancel' hk_lt.le] at this
    rw [hm1, hd1]
  · push Not at hex
    have hstrict : ∀ k < Module.finrank K V, F k < F (k + 1) :=
      fun k hk ↦ lt_of_le_of_ne (hmono (Nat.le_succ k)) (hex k hk)
    have hdim : ∀ k ≤ Module.finrank K V, k ≤ Module.finrank K (F k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hklt : k < Module.finrank K V := hk
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k hklt)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hklt.le) hlt)
    have htop : F (Module.finrank K V) = ⊤ :=
      Submodule.eq_top_iff_finrank_eq.mpr
        (le_antisymm (Submodule.finrank_le _) (hdim _ le_rfl))
    intro m hm
    exact le_antisymm (htop ▸ le_top) (htop ▸ hmono hm)

private lemma chain_desc_stabilize {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (G : ℕ → Submodule K V) (hanti : Antitone G)
    (hstep : ∀ k, G k = G (k + 1) → G (k + 1) = G (k + 2)) :
    ∀ m, Module.finrank K V ≤ m → G m = G (Module.finrank K V) := by
  have hconst : ∀ k, G k = G (k + 1) → ∀ r, G (k + r) = G k := by
    intro k hk r
    induction r with
    | zero => rfl
    | succ r ih =>
      have hsucc : ∀ n, G k = G (k + 1) → G (k + n) = G (k + n + 1) := by
        intro n hn
        induction n with
        | zero => exact hn
        | succ n ihn => exact hstep (k + n) ihn
      rw [← Nat.add_assoc, ← hsucc r hk, ih]
  by_cases hex : ∃ k < Module.finrank K V, G k = G (k + 1)
  · obtain ⟨k, hk_lt, hkeq⟩ := hex
    intro m hm
    have hm1 : G m = G k := by
      have := hconst k hkeq (m - k)
      rwa [Nat.add_sub_cancel' (le_trans hk_lt.le hm)] at this
    have hd1 : G (Module.finrank K V) = G k := by
      have := hconst k hkeq (Module.finrank K V - k)
      rwa [Nat.add_sub_cancel' hk_lt.le] at this
    rw [hm1, hd1]
  · push Not at hex
    have hstrict : ∀ k < Module.finrank K V, G (k + 1) < G k :=
      fun k hk ↦ lt_of_le_of_ne (hanti (Nat.le_succ k)) (Ne.symm (hex k hk))
    have hdim : ∀ k ≤ Module.finrank K V, Module.finrank K (G k) + k ≤ Module.finrank K V := by
      intro k hk
      induction k with
      | zero => exact Submodule.finrank_le (G 0)
      | succ k ih =>
        have hklt : k < Module.finrank K V := hk
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k hklt)
        have := ih hklt.le
        omega
    have hbot : G (Module.finrank K V) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by have := hdim _ le_rfl; omega)
    intro m hm
    exact le_antisymm (hanti hm) (hbot ▸ bot_le)

section ReachCriteria
variable [Fintype U]

/-- Finite-horizon stabilization of `reachSubmoduleUpTo` for all `N ≥ sys.dim`. -/
theorem AffineLPV.reachSubmoduleUpTo_eq_of_dim_le (sys : AffineLPV P ι X U Y K) {N : ℕ}
    (hN : sys.dim ≤ N) :
    sys.reachSubmoduleUpTo N = sys.reachSubmodule := by
  have hstep : ∀ k, sys.reachSubmoduleUpTo k = sys.reachSubmoduleUpTo (k + 1) →
      sys.reachSubmoduleUpTo (k + 1) = sys.reachSubmoduleUpTo (k + 2) := by
    intro k hk
    calc sys.reachSubmoduleUpTo (k + 1)
        = sys.reachSubmoduleUpTo 1 ⊔
            ⨆ i : Option ι, Submodule.map (sys.A i).mulVecLin (sys.reachSubmoduleUpTo k) :=
          sys.reachSubmoduleUpTo_succ k
      _ = sys.reachSubmoduleUpTo 1 ⊔
            ⨆ i : Option ι, Submodule.map (sys.A i).mulVecLin
              (sys.reachSubmoduleUpTo (k + 1)) := by
          rw [hk]
      _ = sys.reachSubmoduleUpTo (k + 2) := (sys.reachSubmoduleUpTo_succ (k + 1)).symm
  have hstab := chain_asc_stabilize sys.reachSubmoduleUpTo sys.reachSubmoduleUpTo_mono hstep
  have hdim_eq : Module.finrank K (X → K) = sys.dim := by
    rw [Module.finrank_fintype_fun_eq_card K, dim_def]
  rw [hdim_eq] at hstab
  have hsup : sys.reachSubmodule = sys.reachSubmoduleUpTo sys.dim := by
    rw [← sys.iSup_reachSubmoduleUpTo]
    refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup _ sys.dim)
    rcases le_total sys.dim m with hm | hm
    · exact (hstab m hm).le
    · exact sys.reachSubmoduleUpTo_mono hm
  rw [hsup]
  exact hstab N hN

/-- Stabilization of `reachSubmoduleUpTo` at horizon `N = sys.dim`. -/
theorem AffineLPV.reachSubmoduleUpTo_dim (sys : AffineLPV P ι X U Y K) :
    sys.reachSubmoduleUpTo sys.dim = sys.reachSubmodule :=
  sys.reachSubmoduleUpTo_eq_of_dim_le le_rfl

/-- Finite-horizon characterization of `IsReachable` at horizon `sys.dim`. -/
theorem AffineLPV.isReachable_iff_reachSubmoduleUpTo_dim (sys : AffineLPV P ι X U Y K) :
    sys.IsReachable ↔ sys.reachSubmoduleUpTo sys.dim = ⊤ := by
  rw [isReachable_iff, sys.reachSubmoduleUpTo_dim]

/-- Column span of `extendedReachMatrix sys N` equals `reachSubmoduleUpTo sys N`. -/
private lemma span_cols_extendedReachMatrix_eq (sys : AffineLPV P ι X U Y K) (N : ℕ) :
    Submodule.span K (Set.range (sys.extendedReachMatrix N).col) = sys.reachSubmoduleUpTo N := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro y ⟨⟨⟨k, v⟩, j, u⟩, rfl⟩
    have hcol : (sys.extendedReachMatrix N).col (⟨k, v⟩, j, u) =
        (wordMat sys.A (List.ofFn v) * sys.B j) *ᵥ Pi.single u 1 := by
      ext x; simp [Matrix.mulVec_single]
    rw [hcol]
    exact Submodule.mem_iSup_of_mem (List.ofFn v) <|
      Submodule.mem_iSup_of_mem (by simp) <|
      Submodule.mem_iSup_of_mem j ⟨Pi.single u 1, rfl⟩
  · rw [AffineLPV.reachSubmoduleUpTo_def]
    refine iSup₂_le fun w hw ↦ iSup_le fun j ↦ ?_
    rintro y ⟨uVec, rfl⟩
    let k : Fin N := ⟨w.length, hw⟩
    let v : Fin k.val → Option ι := fun r ↦ w[r]
    have hv_eq : List.ofFn v = w := List.ofFn_getElem
    have hvec : (wordMat sys.A w * sys.B j) *ᵥ uVec =
        ∑ u : U, uVec u • (sys.extendedReachMatrix N).col (⟨k, v⟩, j, u) := by
      ext x
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, hv_eq, mul_comm]
    rw [Matrix.mulVecLin_apply, hvec]
    exact Submodule.sum_mem _ fun u _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨k, v⟩, j, u), rfl⟩)

/-- `extendedReachRank sys` equals `Module.finrank K sys.reachSubmodule`. -/
theorem AffineLPV.extendedReachRank_eq_finrank_reachSubmodule [Fintype ι]
    (sys : AffineLPV P ι X U Y K) :
    sys.extendedReachRank = Module.finrank K sys.reachSubmodule := by
  rw [extendedReachRank_def, ← Matrix.finrank_span_range_col,
    span_cols_extendedReachMatrix_eq, reachSubmoduleUpTo_dim]

/-- Full-rank characterization of reachability:
`sys.IsReachable ↔ sys.extendedReachRank = sys.dim`. -/
theorem AffineLPV.isReachable_iff_extendedReachRank [Fintype ι] (sys : AffineLPV P ι X U Y K) :
    sys.IsReachable ↔ sys.extendedReachRank = sys.dim := by
  rw [isReachable_iff, Submodule.eq_top_iff_finrank_eq, extendedReachRank_eq_finrank_reachSubmodule,
    Module.finrank_fintype_fun_eq_card K, dim_def]

end ReachCriteria

/-- Finite-horizon stabilization of `unobsSubmoduleUpTo` for all `N ≥ sys.dim`. -/
theorem AffineLPV.unobsSubmoduleUpTo_eq_of_dim_le (sys : AffineLPV P ι X U Y K) {N : ℕ}
    (hN : sys.dim ≤ N) :
    sys.unobsSubmoduleUpTo N = sys.unobsSubmodule := by
  have hstep : ∀ k, sys.unobsSubmoduleUpTo k = sys.unobsSubmoduleUpTo (k + 1) →
      sys.unobsSubmoduleUpTo (k + 1) = sys.unobsSubmoduleUpTo (k + 2) := by
    intro k hk
    calc sys.unobsSubmoduleUpTo (k + 1)
        = sys.unobsSubmoduleUpTo 1 ⊓
            ⨅ j : Option ι, Submodule.comap (sys.A j).mulVecLin (sys.unobsSubmoduleUpTo k) :=
          sys.unobsSubmoduleUpTo_succ k
      _ = sys.unobsSubmoduleUpTo 1 ⊓
            ⨅ j : Option ι, Submodule.comap (sys.A j).mulVecLin
              (sys.unobsSubmoduleUpTo (k + 1)) := by
          rw [hk]
      _ = sys.unobsSubmoduleUpTo (k + 2) := (sys.unobsSubmoduleUpTo_succ (k + 1)).symm
  have hstab := chain_desc_stabilize sys.unobsSubmoduleUpTo sys.unobsSubmoduleUpTo_anti hstep
  have hdim_eq : Module.finrank K (X → K) = sys.dim := by
    rw [Module.finrank_fintype_fun_eq_card K, dim_def]
  rw [hdim_eq] at hstab
  have hinf : sys.unobsSubmodule = sys.unobsSubmoduleUpTo sys.dim := by
    rw [← sys.iInf_unobsSubmoduleUpTo]
    refine le_antisymm (iInf_le _ sys.dim) (le_iInf fun m ↦ ?_)
    rcases le_total sys.dim m with hm | hm
    · exact (hstab m hm).ge
    · exact sys.unobsSubmoduleUpTo_anti hm
  rw [hinf]
  exact hstab N hN

/-- Stabilization of `unobsSubmoduleUpTo` at horizon `N = sys.dim`. -/
theorem AffineLPV.unobsSubmoduleUpTo_dim (sys : AffineLPV P ι X U Y K) :
    sys.unobsSubmoduleUpTo sys.dim = sys.unobsSubmodule :=
  sys.unobsSubmoduleUpTo_eq_of_dim_le le_rfl

/-- Finite-horizon characterization of `IsObservable` at horizon `sys.dim`. -/
theorem AffineLPV.isObservable_iff_unobsSubmoduleUpTo_dim (sys : AffineLPV P ι X U Y K) :
    sys.IsObservable ↔ sys.unobsSubmoduleUpTo sys.dim = ⊥ := by
  rw [isObservable_iff, sys.unobsSubmoduleUpTo_dim]

private lemma ker_extendedObsMatrix_eq (sys : AffineLPV P ι X U Y K) (N : ℕ) :
    LinearMap.ker (sys.extendedObsMatrix N).mulVecLin = sys.unobsSubmoduleUpTo N := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, AffineLPV.mem_unobsSubmoduleUpTo_iff]
  constructor
  · intro hx w hw i
    ext y
    let k : Fin N := ⟨w.length, hw⟩
    let v : Fin k.val → Option ι := fun r ↦ w[r]
    have hv_eq : List.ofFn v = w := List.ofFn_getElem
    have hrow := congrFun hx (⟨k, v⟩, i, y)
    simpa [Matrix.mulVec, dotProduct, hv_eq] using hrow
  · intro hx
    ext ⟨⟨k, v⟩, i, y⟩
    have hxv := hx (List.ofFn v) (by simp) i
    simpa [Matrix.mulVec, dotProduct] using congrFun hxv y

/-- Rank-nullity identity for the `dim`-horizon extended observability matrix:
`sys.extendedObsRank + Module.finrank K sys.unobsSubmodule = sys.dim`. -/
theorem AffineLPV.extendedObsRank_add_finrank_unobsSubmodule (sys : AffineLPV P ι X U Y K) :
    sys.extendedObsRank + Module.finrank K sys.unobsSubmodule = sys.dim := by
  rw [extendedObsRank_def, ← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin,
    ← sys.unobsSubmoduleUpTo_dim, ← ker_extendedObsMatrix_eq sys sys.dim,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card K, dim_def]

/-- Full-rank characterization of observability:
`sys.IsObservable ↔ sys.extendedObsRank = sys.dim`. -/
theorem AffineLPV.isObservable_iff_extendedObsRank (sys : AffineLPV P ι X U Y K) :
    sys.IsObservable ↔ sys.extendedObsRank = sys.dim := by
  rw [isObservable_iff, ← Submodule.finrank_eq_zero]
  have h := sys.extendedObsRank_add_finrank_unobsSubmodule
  omega

end FieldStabilization

end ReachObs

end Dynamics
