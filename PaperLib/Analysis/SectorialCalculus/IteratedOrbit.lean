module

public import PaperLib.Analysis.SectorialCalculus.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Iterated Domain Spaces and Higher-Order Semigroup Orbit Regularity

Constructs the iterated operator domain spaces $D_k(G)$ (`LinearPMap.IteratedDomainSpace`)
endowed with the iterated graph norm $\sum_{j=0}^k \|G^j x\|$, proves completeness when $G$ is
closed and $X$ is complete, verifies that scalar restriction preserves $D(G^k)$, and proves
that semigroup orbits starting in $D(G^k)$ belong to $C^{k-j}([0, \infty), D_j(G))$ for every
$j \le k$ with matching iterated derivatives.

## Main declarations

- `LinearPMap.pow_mem_domain_and_succ_eq`, `LinearPMap.pow_mem_domainPow`,
  `LinearPMap.mem_domainPow_restrictScalars_iff`, `LinearPMap.coe_domainPow_restrictScalars`.
- `LinearPMap.IteratedDomainSpace`, `LinearPMap.IteratedDomainSpace.norm_def`,
  `LinearPMap.IteratedDomainSpace.norm_smul`, `LinearPMap.IteratedDomainSpace.norm_succ`,
  `LinearPMap.IteratedDomainSpace.valCLM`, `LinearPMap.IteratedDomainSpace.stepCLM`,
  `LinearPMap.IteratedDomainSpace.inclCLM`, `LinearPMap.IteratedDomainSpace.zeroEquiv`,
  `LinearPMap.IteratedDomainSpace.completeSpace`.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.coe_complexGenerator_domainPow_eq`,
  `realOperator_mem_complexDomainPow`, `complexGenerator_pow_realOperator`,
  `realOperator_iteratedDomain_contDiffOn`,
  `realOperator_iteratedDomain_continuousOn_of_mem`,
  `realOperator_contDiffOn_of_mem_complexDomainPow`,
  `realOperator_iteratedDomain_iteratedDerivWithin`,
  `val_realOperator_iteratedDomain_iteratedDerivWithin`.

## References

* Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero,
  Santos Richard Wieller Sanguino Bejarano, *Analyticity for Double Wall Carbon Nanotubes
  Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, arXiv:2510.09865
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology

namespace LinearPMap

section IteratedDomainPowers

/-- For $x \in D(G^{n+1})$, $G^n x$ lies in $D(G)$ and $G^{n+1} x = G (G^n x)$. -/
theorem pow_mem_domain_and_succ_eq {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (G : E →ₗ.[R] E) : ∀ (n : ℕ) {x : E} (hx : x ∈ G.domainPow (n + 1)),
      ∃ hmem : G.pow n ⟨x, G.domainPow_succ_le n hx⟩ ∈ G.domain,
        G.pow (n + 1) ⟨x, hx⟩ = G ⟨G.pow n ⟨x, G.domainPow_succ_le n hx⟩, hmem⟩
  | 0, x, hx => by
    have hx1 : x ∈ G.domain := G.domainPow_succ_le_domain 0 hx
    refine ⟨by rw [G.pow_zero_apply]; exact hx1, ?_⟩
    rw [G.pow_succ_apply, G.pow_zero_apply]
    exact congrArg G (Subtype.ext (G.pow_zero_apply ⟨x, G.domainPow_succ_le 0 hx⟩).symm)
  | n + 1, x, hx => by
    have hx1 : x ∈ G.domain := G.domainPow_succ_le_domain (n + 1) hx
    have hGx : G ⟨x, hx1⟩ ∈ G.domainPow (n + 1) := G.apply_mem_domainPow hx
    obtain ⟨hmem, heq⟩ := pow_mem_domain_and_succ_eq G n hGx
    have hpow_eq : G.pow (n + 1) ⟨x, G.domainPow_succ_le (n + 1) hx⟩ =
        G.pow n ⟨G ⟨x, hx1⟩, G.domainPow_succ_le n hGx⟩ :=
      G.pow_succ_apply n ⟨x, G.domainPow_succ_le (n + 1) hx⟩
    refine ⟨by rw [hpow_eq]; exact hmem, ?_⟩
    rw [G.pow_succ_apply]
    calc G.pow (n + 1) ⟨G ⟨x, hx1⟩, hGx⟩
        = G ⟨G.pow n ⟨G ⟨x, hx1⟩, G.domainPow_succ_le n hGx⟩, hmem⟩ := heq
      _ = G ⟨G.pow (n + 1) ⟨x, G.domainPow_succ_le (n + 1) hx⟩, _⟩ :=
          congrArg G (Subtype.ext hpow_eq.symm)

/-- For $x \in D(G^{j+m})$, applying $G^m$ sends $x$ into $D(G^j)$. -/
theorem pow_mem_domainPow {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (G : E →ₗ.[R] E) (j : ℕ) : ∀ (m : ℕ) {x : E} (hx : x ∈ G.domainPow (j + m)),
      G.pow m ⟨x, G.domainPow_antitone (Nat.le_add_left m j) hx⟩ ∈ G.domainPow j
  | 0, x, hx => by rw [G.pow_zero_apply]; exact hx
  | m + 1, x, hx => by
    have hx' : x ∈ G.domainPow (j + m + 1) := by simpa only [add_assoc] using hx
    have hGx : G ⟨x, G.domainPow_succ_le_domain (j + m) hx'⟩ ∈ G.domainPow (j + m) :=
      G.apply_mem_domainPow hx'
    have ih := pow_mem_domainPow G j m hGx
    have heq : G.pow (m + 1) ⟨x, G.domainPow_antitone (Nat.le_add_left (m + 1) j) hx⟩ =
        G.pow m ⟨G ⟨x, G.domainPow_succ_le_domain (j + m) hx'⟩,
          G.domainPow_antitone (Nat.le_add_left m j) hGx⟩ :=
      G.pow_succ_apply m ⟨x, G.domainPow_antitone (Nat.le_add_left (m + 1) j) hx⟩
    rwa [heq]

/-- Restricting scalars of a partial linear map preserves every iterated domain membership. -/
theorem mem_domainPow_restrictScalars_iff {S R E : Type*} [Ring R] [Ring S] [AddCommGroup E]
    [Module R E] [Module S E] [SMul S R] [IsScalarTower S R E]
    (A : E →ₗ.[R] E) (k : ℕ) (x : E) :
    x ∈ (A.restrictScalars S).domainPow k ↔ x ∈ A.domainPow k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [LinearPMap.mem_domainPow_succ]
    constructor
    · rintro ⟨hx, hAx⟩
      refine ⟨(A.mem_restrictScalars_domain S).mp hx, (ih _).mp ?_⟩
      simpa only [LinearPMap.restrictScalars_apply] using hAx
    · rintro ⟨hx, hAx⟩
      refine ⟨(A.mem_restrictScalars_domain S).mpr hx, (ih _).mpr ?_⟩
      simpa only [LinearPMap.restrictScalars_apply] using hAx

/-- Restricting scalars of a partial linear map preserves every iterated domain as a subset. -/
theorem coe_domainPow_restrictScalars {S R E : Type*} [Ring R] [Ring S] [AddCommGroup E]
    [Module R E] [Module S E] [SMul S R] [IsScalarTower S R E]
    (A : E →ₗ.[R] E) (k : ℕ) :
    ((A.restrictScalars S).domainPow k : Set E) = (A.domainPow k : Set E) := by
  ext x; exact mem_domainPow_restrictScalars_iff A k x

end IteratedDomainPowers

/-- The $k$-th iterated domain space $D_k(G)$ of a partial linear operator $G : X \to_{l.} X$,
consisting of vectors $x \in D(G^k)$ endowed with the iterated graph norm
$\sum_{j=0}^k \|G^j x\|$. -/
@[ext]
structure IteratedDomainSpace {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (G : X →ₗ.[𝕜] X) (k : ℕ) where
  /-- The underlying vector in `X`. -/
  val : X
  /-- Membership of `val` in the $k$-th iterated domain `G.domainPow k`. -/
  mem : val ∈ G.domainPow k

namespace IteratedDomainSpace

section NormedStructure

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {G : X →ₗ.[𝕜] X} {k : ℕ}

instance : AddCommGroup (IteratedDomainSpace G k) :=
  @Function.Injective.addCommGroup (IteratedDomainSpace G k) X
    ⟨fun x y ↦ ⟨x.val + y.val, (G.domainPow k).add_mem x.mem y.mem⟩⟩
    ⟨⟨0, (G.domainPow k).zero_mem⟩⟩
    ⟨fun n x ↦ ⟨n • x.val, (G.domainPow k).toAddSubmonoid.nsmul_mem x.mem n⟩⟩
    ⟨fun x ↦ ⟨-x.val, (G.domainPow k).neg_mem x.mem⟩⟩
    ⟨fun x y ↦ ⟨x.val - y.val, (G.domainPow k).sub_mem x.mem y.mem⟩⟩
    ⟨fun n x ↦ ⟨n • x.val, (G.domainPow k).toAddSubgroup.zsmul_mem x.mem n⟩⟩
    _
    IteratedDomainSpace.val (fun _ _ h ↦ IteratedDomainSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module 𝕜 (IteratedDomainSpace G k) :=
  @Function.Injective.module 𝕜 X (IteratedDomainSpace G k) _ _ _ _
    ⟨fun c x ↦ ⟨c • x.val, (G.domainPow k).smul_mem c x.mem⟩⟩
    { toFun := IteratedDomainSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ IteratedDomainSpace.ext h)
    (fun _ _ ↦ rfl)

@[simp, grind =] lemma val_zero : (0 : IteratedDomainSpace G k).val = 0 := rfl

@[simp, grind =] lemma val_add (x y : IteratedDomainSpace G k) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] lemma val_neg (x : IteratedDomainSpace G k) : (-x).val = -x.val := rfl

@[simp, grind =] lemma val_sub (x y : IteratedDomainSpace G k) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] lemma val_smul (c : 𝕜) (x : IteratedDomainSpace G k) :
    (c • x).val = c • x.val := rfl

instance : Norm (IteratedDomainSpace G k) where
  norm x := ∑ j : Fin (k + 1),
    ‖G.pow j.val ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) x.mem⟩‖

/-- Definitional formula for the iterated graph norm on `IteratedDomainSpace G k`. -/
lemma norm_def (x : IteratedDomainSpace G k) :
    ‖x‖ = ∑ j : Fin (k + 1),
      ‖G.pow j.val ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) x.mem⟩‖ := rfl

/-- Exact scalar homogeneity of the iterated graph norm. -/
lemma norm_smul (c : 𝕜) (x : IteratedDomainSpace G k) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  rw [norm_def, norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmk : (⟨(c • x).val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) (c • x).mem⟩ :
      (G.pow j.val).domain) =
      c • ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) x.mem⟩ := Subtype.ext rfl
  rw [hmk, (G.pow j.val).map_smul, _root_.norm_smul]

instance : NormedAddCommGroup (IteratedDomainSpace G k) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      norm_smul := norm_smul
      norm_triangle := fun x y ↦ by
        rw [norm_def, norm_def, norm_def, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmk : (⟨(x + y).val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) (x + y).mem⟩ :
            (G.pow j.val).domain) =
            ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) x.mem⟩ +
            ⟨y.val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) y.mem⟩ := Subtype.ext rfl
        rw [hmk, (G.pow j.val).map_add]
        exact norm_add_le _ _
      norm_eq_zero_iff := fun x ↦ by
        constructor
        · intro hx
          rw [norm_def] at hx
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ norm_nonneg _)).mp hx
            0 (Finset.mem_univ 0)
          change ‖G.pow 0 ⟨x.val, _⟩‖ = 0 at h0
          rw [G.pow_zero_apply, norm_eq_zero] at h0
          exact IteratedDomainSpace.ext h0
        · rintro rfl
          rw [norm_def]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hmk : (⟨(0 : IteratedDomainSpace G k).val,
              G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) (0 : IteratedDomainSpace G k).mem⟩ :
              (G.pow j.val).domain) = 0 := Subtype.ext rfl
          rw [hmk, (G.pow j.val).map_zero, norm_zero] }

instance : NormedSpace 𝕜 (IteratedDomainSpace G k) where
  norm_smul_le c x := (norm_smul c x).le

/-- Canonical bounded $\mathbb{K}$-linear inclusion `IteratedDomainSpace G k →L[𝕜] X`. -/
@[expose]
def valCLM (G : X →ₗ.[𝕜] X) (k : ℕ) : G.IteratedDomainSpace k →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := IteratedDomainSpace.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul, norm_def]
      have h0 : ‖G.pow 0 ⟨x.val, G.domainPow_antitone (Nat.zero_le k) x.mem⟩‖ ≤
          ∑ j : Fin (k + 1),
            ‖G.pow j.val ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) x.mem⟩‖ :=
        Finset.single_le_sum (f := fun j : Fin (k + 1) ↦
          ‖G.pow j.val ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.isLt) x.mem⟩‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ 0)
      rw [G.pow_zero_apply] at h0
      exact h0)

@[simp, grind =] lemma valCLM_apply (G : X →ₗ.[𝕜] X) (k : ℕ) (x : G.IteratedDomainSpace k) :
    valCLM G k x = x.val := rfl

/-- Bounded $\mathbb{K}$-linear shift map $G : D_{k+1}(G) \to D_k(G)$ of norm at most $1$. -/
@[expose]
def stepCLM (G : X →ₗ.[𝕜] X) (k : ℕ) :
    G.IteratedDomainSpace (k + 1) →L[𝕜] G.IteratedDomainSpace k :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨G ⟨x.val, G.domainPow_succ_le_domain k x.mem⟩, G.apply_mem_domainPow x.mem⟩
      map_add' := fun x y ↦ IteratedDomainSpace.ext <| by
        have hmk : (⟨(x + y).val, G.domainPow_succ_le_domain k (x + y).mem⟩ : G.domain) =
            ⟨x.val, G.domainPow_succ_le_domain k x.mem⟩ +
            ⟨y.val, G.domainPow_succ_le_domain k y.mem⟩ := Subtype.ext rfl
        change G ⟨(x + y).val, _⟩ = G ⟨x.val, _⟩ + G ⟨y.val, _⟩
        rw [hmk, G.map_add]
      map_smul' := fun c x ↦ IteratedDomainSpace.ext <| by
        have hmk : (⟨(c • x).val, G.domainPow_succ_le_domain k (c • x).mem⟩ : G.domain) =
            c • ⟨x.val, G.domainPow_succ_le_domain k x.mem⟩ := Subtype.ext rfl
        change G ⟨(c • x).val, _⟩ = c • G ⟨x.val, _⟩
        rw [hmk, G.map_smul] }
    1
    (fun x ↦ by
      rw [one_mul, norm_def, norm_def]
      conv_rhs => rw [Fin.sum_univ_succ]
      refine le_add_of_nonneg_of_le (norm_nonneg _) (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_)
      have heq := G.pow_succ_apply j.val
        ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.succ.isLt) x.mem⟩
      exact (congrArg norm heq).symm)

@[simp, grind =] lemma stepCLM_apply (G : X →ₗ.[𝕜] X) (k : ℕ)
    (x : G.IteratedDomainSpace (k + 1)) :
    (stepCLM G k x).val = G ⟨x.val, G.domainPow_succ_le_domain k x.mem⟩ := rfl

/-- Recursive graph-norm decomposition $\|x\|_{D_{k+1}(G)} = \|x\|_X + \|G x\|_{D_k(G)}$. -/
lemma norm_succ (x : IteratedDomainSpace G (k + 1)) :
    ‖x‖ = ‖x.val‖ + ‖stepCLM G k x‖ := by
  rw [norm_def]
  conv_lhs => rw [Fin.sum_univ_succ]
  rw [norm_def]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg norm (G.pow_zero_apply ⟨x.val, G.domainPow_antitone (Nat.zero_le (k + 1)) x.mem⟩)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq := G.pow_succ_apply j.val
      ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ j.succ.isLt) x.mem⟩
    exact (congrArg norm heq).symm

/-- Bounded $\mathbb{K}$-linear inclusion $D_k(G) \hookrightarrow D_j(G)$ for $j \le k$. -/
@[expose]
def inclCLM (G : X →ₗ.[𝕜] X) {j k : ℕ} (hj : j ≤ k) :
    G.IteratedDomainSpace k →L[𝕜] G.IteratedDomainSpace j :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x.val, G.domainPow_antitone hj x.mem⟩
      map_add' := fun _ _ ↦ IteratedDomainSpace.ext rfl
      map_smul' := fun _ _ ↦ IteratedDomainSpace.ext rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      change ‖(⟨x.val, G.domainPow_antitone hj x.mem⟩ : G.IteratedDomainSpace j)‖ ≤ ‖x‖
      rw [norm_def, norm_def]
      let f : ℕ → ℝ := fun r ↦ if hr : r ≤ k then
        ‖G.pow r ⟨x.val, G.domainPow_antitone hr x.mem⟩‖ else 0
      have h1 : (∑ r : Fin (j + 1),
            ‖G.pow r.val ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt)
              (G.domainPow_antitone hj x.mem)⟩‖) =
          ∑ r ∈ Finset.range (j + 1), f r := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrk : r.val ≤ k := (Nat.le_of_lt_succ r.isLt).trans hj
        simp only [f]; split_ifs; rfl
      have h2 : (∑ r : Fin (k + 1),
            ‖G.pow r.val ⟨x.val, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) x.mem⟩‖) =
          ∑ r ∈ Finset.range (k + 1), f r := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrk : r.val ≤ k := Nat.le_of_lt_succ r.isLt
        simp only [f]; split_ifs; rfl
      rw [h1, h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
        fun r _ _ ↦ by by_cases hr : r ≤ k <;> simp [f, hr])

@[simp, grind =] lemma inclCLM_apply (G : X →ₗ.[𝕜] X) {j k : ℕ} (hj : j ≤ k)
    (x : G.IteratedDomainSpace k) :
    (inclCLM G hj x).val = x.val := rfl

/-- Linear isometry equivalence between the $0$-th iterated domain space $D_0(G)$ and $X$. -/
@[expose]
def zeroEquiv (G : X →ₗ.[𝕜] X) : G.IteratedDomainSpace 0 ≃ₗᵢ[𝕜] X where
  toFun := IteratedDomainSpace.val
  invFun := fun x ↦ ⟨x, by rw [G.domainPow_zero]; exact Submodule.mem_top⟩
  left_inv := fun _ ↦ IteratedDomainSpace.ext rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  norm_map' := fun x ↦ by
    rw [norm_def, Fin.sum_univ_one]
    have h0 := G.pow_zero_apply ⟨x.val, G.domainPow_antitone (Nat.zero_le 0) x.mem⟩
    exact congrArg norm h0

@[simp, grind =] lemma zeroEquiv_apply (G : X →ₗ.[𝕜] X) (x : G.IteratedDomainSpace 0) :
    zeroEquiv G x = x.val := rfl

@[simp, grind =] lemma zeroEquiv_symm_apply (G : X →ₗ.[𝕜] X) (x : X) :
    ((zeroEquiv G).symm x).val = x := rfl

/-- Completeness of `IteratedDomainSpace G k` for every $k \in \mathbb{N}$ whenever `X` is
complete and `G` is closed. -/
theorem completeSpace [CompleteSpace X] (hG : G.IsClosed) :
    ∀ k : ℕ, CompleteSpace (IteratedDomainSpace G k)
  | 0 => by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hval : CauchySeq (fun n ↦ (u n).val) :=
      (valCLM G 0).uniformContinuous.comp_cauchySeq hu
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hval
    refine ⟨⟨x₀, by rw [G.domainPow_zero]; exact Submodule.mem_top⟩, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hx₀).congr fun n ↦ ?_
    rw [norm_def, Fin.sum_univ_one]
    change ‖(u n).val - x₀‖ = ‖G.pow 0 ⟨(u n - ⟨x₀, _⟩).val, _⟩‖
    rw [G.pow_zero_apply]; rfl
  | k + 1 => by
    let instK : CompleteSpace (IteratedDomainSpace G k) := completeSpace hG k
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hval_cauchy : CauchySeq (fun n ↦ (u n).val) :=
      (valCLM G (k + 1)).uniformContinuous.comp_cauchySeq hu
    have hstep_cauchy : CauchySeq (fun n ↦ stepCLM G k (u n)) :=
      (stepCLM G k).uniformContinuous.comp_cauchySeq hu
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hval_cauchy
    obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hstep_cauchy
    have hy₀_val : Filter.Tendsto (fun n ↦ (stepCLM G k (u n)).val)
        Filter.atTop (nhds y₀.val) :=
      ((valCLM G k).continuous.tendsto y₀).comp hy₀
    have hgraph_mem : (x₀, y₀.val) ∈ (G.graph : Set (X × X)) :=
      hG.mem_of_tendsto (hx₀.prodMk_nhds hy₀_val) (Filter.Eventually.of_forall fun n ↦
        G.mem_graph ⟨(u n).val, G.domainPow_succ_le_domain k (u n).mem⟩)
    obtain ⟨⟨x₁, hx₁⟩, hx₁_eq, hGx₁⟩ := G.mem_graph_iff.mp hgraph_mem
    dsimp only at hx₁_eq hGx₁
    subst hx₁_eq
    have hx_mem : x₁ ∈ G.domainPow (k + 1) :=
      G.mem_domainPow_succ.mpr ⟨hx₁, by rw [hGx₁]; exact y₀.mem⟩
    let x : IteratedDomainSpace G (k + 1) := ⟨x₁, hx_mem⟩
    refine ⟨x, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_sum : Filter.Tendsto (fun n ↦ ‖(u n).val - x.val‖ +
        ‖stepCLM G k (u n) - stepCLM G k x‖) Filter.atTop (nhds 0) := by
      have hstep_eq : stepCLM G k x = y₀ := IteratedDomainSpace.ext hGx₁
      simpa only [add_zero, hstep_eq] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hx₀).add (tendsto_iff_norm_sub_tendsto_zero.mp hy₀)
    refine hlim_sum.congr fun n ↦ ?_
    rw [norm_succ (u n - x), val_sub, (stepCLM G k).map_sub]

end NormedStructure

section RealSmul

@[simp, grind =] lemma val_real_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : X →ₗ.[ℂ] X} {k : ℕ} (r : ℝ) (x : IteratedDomainSpace G k) :
    (r • x).val = r • x.val := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), val_smul]

end RealSmul

end IteratedDomainSpace

end LinearPMap

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section HigherOrderOrbitRegularity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The $k$-th iterated domain of `S.complexGenerator hS` equals the $k$-th iterated domain of
the underlying real generator `S.generator` as subsets of `X`. -/
theorem coe_complexGenerator_domainPow_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (k : ℕ) :
    ((S.complexGenerator hS).domainPow k : Set X) = (S.generator.domainPow k : Set X) := by
  rw [← S.complexGenerator_restrictScalars hS, LinearPMap.coe_domainPow_restrictScalars]

/-- Every semigroup operator `S.realOperator t` preserves `D(G^k)` for every $k \in \mathbb{N}$. -/
theorem realOperator_mem_complexDomainPow (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (k : ℕ) {t : ℝ} {x : X}
    (hx : x ∈ (S.complexGenerator hS).domainPow k) :
    S.realOperator t x ∈ (S.complexGenerator hS).domainPow k := by
  rw [← LinearPMap.mem_domainPow_restrictScalars_iff (S := ℝ),
    S.complexGenerator_restrictScalars hS] at hx ⊢
  exact S.realOperator_mem_domainPow hx

/-- On $D(G^k)$, `S.complexGenerator hS` iterated $k$ times commutes with `S.realOperator t`. -/
theorem complexGenerator_pow_realOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (k : ℕ) {t : ℝ} {x : X}
    (hx : x ∈ (S.complexGenerator hS).domainPow k) :
    (S.complexGenerator hS).pow k
        ⟨S.realOperator t x, S.realOperator_mem_complexDomainPow hS k hx⟩ =
      S.realOperator t ((S.complexGenerator hS).pow k ⟨x, hx⟩) := by
  induction k generalizing x with
  | zero => rw [LinearPMap.pow_zero_apply, LinearPMap.pow_zero_apply]
  | succ k ih =>
    have hx1 : x ∈ (S.complexGenerator hS).domain :=
      LinearPMap.domainPow_succ_le_domain _ k hx
    have htx1 : S.realOperator t x ∈ (S.complexGenerator hS).domain :=
      LinearPMap.domainPow_succ_le_domain _ k (S.realOperator_mem_complexDomainPow hS (k + 1) hx)
    have hxR : x ∈ S.domain := by
      rwa [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
    have hcomm1 : (S.complexGenerator hS) ⟨S.realOperator t x, htx1⟩ =
        S.realOperator t ((S.complexGenerator hS) ⟨x, hx1⟩) := by
      rw [S.complexGenerator_apply hS, S.complexGenerator_apply hS]
      exact S.realOperator_generator_map ⟨x, hxR⟩
    rw [LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply]
    have hmk : (⟨(S.complexGenerator hS) ⟨S.realOperator t x, htx1⟩,
          LinearPMap.apply_mem_domainPow (S.realOperator_mem_complexDomainPow hS (k + 1) hx)⟩ :
          ((S.complexGenerator hS).pow k).domain) =
        ⟨S.realOperator t ((S.complexGenerator hS) ⟨x, hx1⟩),
          S.realOperator_mem_complexDomainPow hS k (LinearPMap.apply_mem_domainPow hx)⟩ :=
      Subtype.ext hcomm1
    rw [hmk, ih (LinearPMap.apply_mem_domainPow hx)]

variable [CompleteSpace X]

private lemma realOperator_iteratedDomain_continuousOn (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (j : ℕ) {x : X} (hx : x ∈ (S.complexGenerator hS).domainPow j) :
    ContinuousOn
      (fun t : ℝ ↦ (⟨S.realOperator t x, S.realOperator_mem_complexDomainPow hS j hx⟩ :
        (S.complexGenerator hS).IteratedDomainSpace j))
      (Set.Ici 0) := by
  let G := S.complexGenerator hS
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun t : ℝ ↦ ∑ r : Fin (j + 1),
      ‖S.realOperator t (G.pow r.val ⟨x, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) hx⟩) -
        S.realOperator t₀ (G.pow r.val ⟨x, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) hx⟩)‖)
      (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∑ _ : Fin (j + 1), (0 : ℝ)) by simp]
    exact tendsto_finsetSum Finset.univ fun (r : Fin (j + 1)) _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (S.realOperator_continuousOn_Ici
        (G.pow r.val ⟨x, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) hx⟩) t₀ ht₀)
  refine hsum.congr fun t ↦ ?_
  rw [LinearPMap.IteratedDomainSpace.norm_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrx := G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) hx
  let u : G.IteratedDomainSpace j :=
    ⟨S.realOperator t x, S.realOperator_mem_complexDomainPow hS j hx⟩ -
    ⟨S.realOperator t₀ x, S.realOperator_mem_complexDomainPow hS j hx⟩
  have hmk : (⟨u.val, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) u.mem⟩ :
      (G.pow r.val).domain) =
      ⟨S.realOperator t x, S.realOperator_mem_complexDomainPow hS r.val hrx⟩ -
      ⟨S.realOperator t₀ x, S.realOperator_mem_complexDomainPow hS r.val hrx⟩ := Subtype.ext rfl
  change ‖S.realOperator t (G.pow r.val ⟨x, hrx⟩) - S.realOperator t₀ (G.pow r.val ⟨x, hrx⟩)‖ =
    ‖G.pow r.val ⟨u.val, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) u.mem⟩‖
  rw [hmk, (G.pow r.val).map_sub, S.complexGenerator_pow_realOperator hS r.val hrx,
    S.complexGenerator_pow_realOperator hS r.val hrx]

private lemma realOperator_iteratedDomain_hasDerivWithinAt (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (j : ℕ) {x : X}
    (hx : x ∈ (S.complexGenerator hS).domainPow (j + 1)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt
      (fun t : ℝ ↦ (⟨S.realOperator t x,
        S.realOperator_mem_complexDomainPow hS j (LinearPMap.domainPow_succ_le _ j hx)⟩ :
          (S.complexGenerator hS).IteratedDomainSpace j))
      ⟨S.realOperator t₀ ((S.complexGenerator hS) ⟨x, LinearPMap.domainPow_succ_le_domain _ j hx⟩),
        S.realOperator_mem_complexDomainPow hS j (LinearPMap.apply_mem_domainPow hx)⟩
      (Set.Ici 0) t₀ := by
  let G := S.complexGenerator hS
  let y : X := G ⟨x, LinearPMap.domainPow_succ_le_domain G j hx⟩
  have hy_mem : y ∈ G.domainPow j := LinearPMap.apply_mem_domainPow hx
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun t : ℝ ↦ ∑ r : Fin (j + 1),
      ‖slope (fun s : ℝ ↦ S.realOperator s
        (G.pow r.val ⟨x, G.domainPow_antitone (Nat.le_succ_of_le (Nat.le_of_lt_succ r.isLt)) hx⟩))
        t₀ t -
        S.realOperator t₀
          (G.pow r.val ⟨y, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) hy_mem⟩)‖)
      (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∑ _ : Fin (j + 1), (0 : ℝ)) by simp]
    exact tendsto_finsetSum Finset.univ fun (r : Fin (j + 1)) _ ↦ by
      have hrx1 : x ∈ G.domainPow (r.val + 1) := G.domainPow_antitone r.isLt hx
      obtain ⟨hrdom, hpow_succ⟩ := G.pow_mem_domain_and_succ_eq r.val hrx1
      have hpow_dom : G.pow r.val ⟨x, G.domainPow_antitone
          (Nat.le_succ_of_le (Nat.le_of_lt_succ r.isLt)) hx⟩ ∈ S.domain := by
        rwa [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      have hd := S.realOperator_hasDerivWithinAt_Ici ⟨_, hpow_dom⟩ ht₀
      rw [S.realOperator_generator_map ⟨_, hpow_dom⟩] at hd
      have hgen_eq : S.generator ⟨G.pow r.val ⟨x, G.domainPow_antitone
            (Nat.le_succ_of_le (Nat.le_of_lt_succ r.isLt)) hx⟩,
            by rw [S.generator_domain]; exact hpow_dom⟩ =
          G.pow r.val ⟨y, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) hy_mem⟩ := by
        rw [← S.complexGenerator_apply hS ⟨_, hrdom⟩]
        have h1 : G ⟨G.pow r.val ⟨x, G.domainPow_succ_le r.val hrx1⟩, hrdom⟩ =
            G.pow (r.val + 1) ⟨x, hrx1⟩ := hpow_succ.symm
        rw [G.pow_succ_apply] at h1
        exact h1
      rw [hgen_eq] at hd
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hd)
  refine hsum.congr fun t ↦ ?_
  rw [LinearPMap.IteratedDomainSpace.norm_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrx : x ∈ G.domainPow r.val :=
    G.domainPow_antitone (Nat.le_succ_of_le (Nat.le_of_lt_succ r.isLt)) hx
  have hry : y ∈ G.domainPow r.val := G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) hy_mem
  let d : G.IteratedDomainSpace j :=
    slope (fun s : ℝ ↦ (⟨S.realOperator s x,
      S.realOperator_mem_complexDomainPow hS j (G.domainPow_succ_le j hx)⟩ :
        G.IteratedDomainSpace j)) t₀ t -
      ⟨S.realOperator t₀ y, S.realOperator_mem_complexDomainPow hS j hy_mem⟩
  have hmk : (⟨d.val, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) d.mem⟩ :
        (G.pow r.val).domain) =
      (((t - t₀)⁻¹ : ℝ) : ℂ) •
          (⟨S.realOperator t x, S.realOperator_mem_complexDomainPow hS r.val hrx⟩ -
            ⟨S.realOperator t₀ x, S.realOperator_mem_complexDomainPow hS r.val hrx⟩) -
        ⟨S.realOperator t₀ y, S.realOperator_mem_complexDomainPow hS r.val hry⟩ := by
    refine Subtype.ext ?_
    dsimp only [d]
    simp only [slope_def_module, LinearPMap.IteratedDomainSpace.val_sub]
    rw [LinearPMap.IteratedDomainSpace.val_real_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  change ‖slope (fun s ↦ S.realOperator s (G.pow r.val ⟨x, hrx⟩)) t₀ t -
      S.realOperator t₀ (G.pow r.val ⟨y, hry⟩)‖ =
    ‖G.pow r.val ⟨d.val, G.domainPow_antitone (Nat.le_of_lt_succ r.isLt) d.mem⟩‖
  rw [hmk, (G.pow r.val).map_sub, (G.pow r.val).map_smul, (G.pow r.val).map_sub,
    S.complexGenerator_pow_realOperator hS r.val hrx,
    S.complexGenerator_pow_realOperator hS r.val hrx,
    S.complexGenerator_pow_realOperator hS r.val hry]
  simp only [slope_def_module, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private lemma realOperator_iteratedDomain_contDiffOn_add (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (j : ℕ) : ∀ (m : ℕ) {x : X}
    (hx : x ∈ (S.complexGenerator hS).domainPow (j + m)),
    ContDiffOn ℝ m
      (fun t : ℝ ↦ (⟨S.realOperator t x,
        S.realOperator_mem_complexDomainPow hS j
          (LinearPMap.domainPow_antitone _ (Nat.le_add_right j m) hx)⟩ :
          (S.complexGenerator hS).IteratedDomainSpace j))
      (Set.Ici 0)
  | 0, x, hx => contDiffOn_zero.mpr (S.realOperator_iteratedDomain_continuousOn hS j hx)
  | m + 1, x, hx => by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    have hx1 : x ∈ (S.complexGenerator hS).domainPow (j + 1) :=
      LinearPMap.domainPow_antitone _ (by omega) hx
    have hy_mem : (S.complexGenerator hS) ⟨x, LinearPMap.domainPow_succ_le_domain _ (j + m) (by
        simpa only [← add_assoc] using hx)⟩ ∈ (S.complexGenerator hS).domainPow (j + m) :=
      LinearPMap.apply_mem_domainPow (by simpa only [← add_assoc] using hx)
    have hdiff : DifferentiableOn ℝ
        (fun t : ℝ ↦ (⟨S.realOperator t x,
          S.realOperator_mem_complexDomainPow hS j
            (LinearPMap.domainPow_antitone _ (Nat.le_add_right j (m + 1)) hx)⟩ :
            (S.complexGenerator hS).IteratedDomainSpace j))
        (Set.Ici 0) := fun t ht ↦
      (S.realOperator_iteratedDomain_hasDerivWithinAt hS j hx1 ht).differentiableWithinAt
    refine ⟨hdiff, fun hω ↦ by simp at hω, ?_⟩
    exact (S.realOperator_iteratedDomain_contDiffOn_add hS j m hy_mem).congr fun t ht ↦
      (S.realOperator_iteratedDomain_hasDerivWithinAt hS j hx1 ht).derivWithin
        (uniqueDiffOn_Ici 0 t ht)

/-- **Higher-order regularity of semigroup orbits in iterated domain spaces**: if $j \le k$ and
$x \in D(G^k)$, then $t \mapsto S(t) x$ belongs to $C^{k - j}([0, \infty), D_j(G))$. -/
theorem realOperator_iteratedDomain_contDiffOn (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {k j : ℕ} (hj : j ≤ k) {x : X}
    (hx : x ∈ (S.complexGenerator hS).domainPow k) :
    ContDiffOn ℝ (k - j : ℕ)
      (fun t : ℝ ↦ (⟨S.realOperator t x,
        S.realOperator_mem_complexDomainPow hS j
          (LinearPMap.domainPow_antitone _ hj hx)⟩ :
          (S.complexGenerator hS).IteratedDomainSpace j))
      (Set.Ici 0) :=
  S.realOperator_iteratedDomain_contDiffOn_add hS j (k - j) (by rwa [Nat.add_sub_cancel' hj])

/-- In particular, for $x \in D(G^k)$, the lifted orbit into $D_k(G)$ is continuous on
$[0, \infty)$. -/
theorem realOperator_iteratedDomain_continuousOn_of_mem (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (k : ℕ) {x : X} (hx : x ∈ (S.complexGenerator hS).domainPow k) :
    ContinuousOn
      (fun t : ℝ ↦ (⟨S.realOperator t x, S.realOperator_mem_complexDomainPow hS k hx⟩ :
        (S.complexGenerator hS).IteratedDomainSpace k))
      (Set.Ici 0) :=
  S.realOperator_iteratedDomain_continuousOn hS k hx

/-- For $x \in D(G^k)$, the $X$-valued orbit $t \mapsto S(t) x$ belongs to
$C^k([0, \infty), X)$. -/
theorem realOperator_contDiffOn_of_mem_complexDomainPow (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (k : ℕ) {x : X} (hx : x ∈ (S.complexGenerator hS).domainPow k) :
    ContDiffOn ℝ k (fun t : ℝ ↦ S.realOperator t x) (Set.Ici 0) := by
  have hc := S.realOperator_iteratedDomain_contDiffOn hS (Nat.zero_le k) hx
  simpa only [Nat.sub_zero, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    LinearPMap.IteratedDomainSpace.valCLM_apply] using
    ((LinearPMap.IteratedDomainSpace.valCLM (S.complexGenerator hS) 0).restrictScalars
      ℝ).contDiff.comp_contDiffOn hc

private lemma realOperator_iteratedDomain_iteratedDerivWithin_add
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (j : ℕ) :
    ∀ (m : ℕ) {x : X} (hx : x ∈ (S.complexGenerator hS).domainPow (j + m))
      {t : ℝ}, 0 ≤ t →
    iteratedDerivWithin m
      (fun s : ℝ ↦ (⟨S.realOperator s x,
        S.realOperator_mem_complexDomainPow hS j
          (LinearPMap.domainPow_antitone _ (Nat.le_add_right j m) hx)⟩ :
          (S.complexGenerator hS).IteratedDomainSpace j))
      (Set.Ici 0) t =
      ⟨S.realOperator t ((S.complexGenerator hS).pow m
          ⟨x, LinearPMap.domainPow_antitone _ (Nat.le_add_left m j) hx⟩),
        S.realOperator_mem_complexDomainPow hS j
          ((S.complexGenerator hS).pow_mem_domainPow j m hx)⟩
  | 0, x, hx, t, _ => by
    simp only [iteratedDerivWithin_zero]
    exact LinearPMap.IteratedDomainSpace.ext
      (congrArg (S.realOperator t)
        (LinearPMap.pow_zero_apply (S.complexGenerator hS)
          ⟨x, LinearPMap.domainPow_antitone _ (Nat.le_add_left 0 j) hx⟩).symm)
  | m + 1, x, hx, t, ht => by
    rw [iteratedDerivWithin_succ']
    have hx1 : x ∈ (S.complexGenerator hS).domainPow (j + 1) :=
      LinearPMap.domainPow_antitone _ (by omega) hx
    have hx' : x ∈ (S.complexGenerator hS).domainPow (j + m + 1) := by
      simpa only [add_assoc] using hx
    let y : X := (S.complexGenerator hS) ⟨x, LinearPMap.domainPow_succ_le_domain _ (j + m) hx'⟩
    have hy_mem : y ∈ (S.complexGenerator hS).domainPow (j + m) :=
      LinearPMap.apply_mem_domainPow hx'
    have hcongr : Set.EqOn
        (derivWithin (fun s : ℝ ↦ (⟨S.realOperator s x,
          S.realOperator_mem_complexDomainPow hS j
            (LinearPMap.domainPow_antitone _ (Nat.le_add_right j (m + 1)) hx)⟩ :
            (S.complexGenerator hS).IteratedDomainSpace j)) (Set.Ici 0))
        (fun s : ℝ ↦ (⟨S.realOperator s y,
          S.realOperator_mem_complexDomainPow hS j
            (LinearPMap.domainPow_antitone _ (Nat.le_add_right j m) hy_mem)⟩ :
            (S.complexGenerator hS).IteratedDomainSpace j))
        (Set.Ici 0) := fun s hs ↦
      (S.realOperator_iteratedDomain_hasDerivWithinAt hS j hx1 hs).derivWithin
        (uniqueDiffOn_Ici 0 s hs)
    rw [iteratedDerivWithin_congr hcongr ht,
      S.realOperator_iteratedDomain_iteratedDerivWithin_add hS j m hy_mem ht]
    refine LinearPMap.IteratedDomainSpace.ext (congrArg (S.realOperator t) ?_)
    rw [LinearPMap.pow_succ_apply]

/-- **Iterated derivatives of lifted orbits in $D_j(G)$**: for $j \le k$, $m \le k - j$,
$x \in D(G^k)$, and $t \ge 0$, the $m$-th derivative within $[0, \infty)$ in $D_j(G)$ equals
$S(t) (G^m x)$. -/
theorem realOperator_iteratedDomain_iteratedDerivWithin (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {k j m : ℕ} (hj : j ≤ k) (hm : m ≤ k - j)
    {x : X} (hx : x ∈ (S.complexGenerator hS).domainPow k) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin m
      (fun s : ℝ ↦ (⟨S.realOperator s x,
        S.realOperator_mem_complexDomainPow hS j
          (LinearPMap.domainPow_antitone _ hj hx)⟩ :
          (S.complexGenerator hS).IteratedDomainSpace j))
      (Set.Ici 0) t =
      ⟨S.realOperator t ((S.complexGenerator hS).pow m
          ⟨x, LinearPMap.domainPow_antitone _ (by omega) hx⟩),
        S.realOperator_mem_complexDomainPow hS j
          ((S.complexGenerator hS).pow_mem_domainPow j m (LinearPMap.domainPow_antitone _
            (by omega) hx))⟩ :=
  S.realOperator_iteratedDomain_iteratedDerivWithin_add hS j m
    (LinearPMap.domainPow_antitone _ (by omega) hx) ht

/-- Underlying-vector form of `realOperator_iteratedDomain_iteratedDerivWithin`, equating the
$m$-th derivative at $t \ge 0$ with $G^m(S(t) x)$. -/
theorem val_realOperator_iteratedDomain_iteratedDerivWithin (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {k j m : ℕ} (hj : j ≤ k) (hm : m ≤ k - j)
    {x : X} (hx : x ∈ (S.complexGenerator hS).domainPow k) {t : ℝ} (ht : 0 ≤ t) :
    (iteratedDerivWithin m
      (fun s : ℝ ↦ (⟨S.realOperator s x,
        S.realOperator_mem_complexDomainPow hS j
          (LinearPMap.domainPow_antitone _ hj hx)⟩ :
          (S.complexGenerator hS).IteratedDomainSpace j))
      (Set.Ici 0) t).val =
      (S.complexGenerator hS).pow m
        ⟨S.realOperator t x, S.realOperator_mem_complexDomainPow hS m
          (LinearPMap.domainPow_antitone _ (by omega) hx)⟩ := by
  rw [S.realOperator_iteratedDomain_iteratedDerivWithin hS hj hm hx ht]
  exact (S.complexGenerator_pow_realOperator hS m
    (LinearPMap.domainPow_antitone _ (by omega) hx)).symm

end HigherOrderOrbitRegularity

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
