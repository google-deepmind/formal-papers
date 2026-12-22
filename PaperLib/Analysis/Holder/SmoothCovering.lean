module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Smooth Function Partial Derivatives and Kolmogorov–Tikhomirov Covering Numbers

Multi-index partial derivatives on `EuclideanSpace ℝ (Fin d)`, Clairaut permutation symmetry of
higher Fréchet derivatives, equivalence between coordinate partial derivatives and multilinear
operator norms, and Kolmogorov–Tikhomirov uniform covering number bounds on compact convex subsets
of `x₀ + [0, R]^d` via spanning-tree Taylor-jet quantization without superfluous logarithmic
factors.

## Main declarations

- `Analysis.multiIndexTuple`, `Analysis.euclideanPartialDeriv`, `Analysis.smoothNormOn`:
  Euclidean multi-index partial derivatives and uniform `C^s(K)` seminorm.
- `Analysis.iteratedFDeriv_comp_perm`,
  `Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv`,
  `Analysis.norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv`,
  `Analysis.contDiff_euclideanPartialDeriv`: Clairaut symmetry and equivalence between coordinate
  partial derivatives and `iteratedFDeriv` operator norms.
- `Analysis.coveringNumber_smoothBall_compact_convex_le`,
  `Analysis.externalCoveringNumber_smoothBall_compact_convex_le`: Kolmogorov–Tikhomirov uniform
  covering number bounds on compact convex subsets of `x₀ + [0, R]^d`.
- `Analysis.euclideanPartialDeriv_const`,
  `Analysis.exists_smoothBall_nontrivial_covering_witness`: non-vacuity and separation witnesses.

## References

* Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan Niles-Weed, *An
  improved central limit theorem and fast convergence rates for entropic transportation costs*,
  arXiv:2204.09105 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace Analysis

/-! ### 1. Multi-Indices, Partial Derivatives, and Smooth Norms -/

/-- Canonical coordinate tuple of length `∑ i, α i` repeating each coordinate `i : Fin d` with
multiplicity `α i`. -/
def multiIndexTuple {d : ℕ} (α : Fin d → ℕ) (k : Fin (∑ i, α i)) : Fin d :=
  ((Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ i : Fin d, Fin (α i)) = ∑ i, α i)).symm k).1

private lemma card_fiber_multiIndexTuple {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    Fintype.card {k : Fin (∑ j, α j) // multiIndexTuple α k = i} = α i := by
  let e := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ j : Fin d, Fin (α j)) = ∑ j, α j)).symm
  have h1 : Fintype.card {k : Fin (∑ j, α j) // (e k).1 = i} =
      Fintype.card {p : Σ j : Fin d, Fin (α j) // p.1 = i} :=
    Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)
  exact h1.trans <| (Fintype.card_congr
    { toFun := fun ⟨⟨j, m⟩, hj⟩ ↦ Fin.cast (congr_arg α hj) m
      invFun := fun m ↦ ⟨⟨i, m⟩, rfl⟩
      left_inv := fun ⟨⟨j, m⟩, hj⟩ ↦ by subst hj; rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin (α i))

private lemma iteratedFDeriv_eq_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : n = 0) (f : E → F) (x : E)
    (u : Fin n → E) : iteratedFDeriv ℝ n f x u = f x := by
  subst hn; exact iteratedFDeriv_zero_apply u

/-- Euclidean multi-index partial derivative `D^α f (x)`, defined by evaluating
`iteratedFDeriv ℝ (∑ i, α i) f x` on the canonical orthonormal basis tuple `multiIndexTuple α`. -/
def euclideanPartialDeriv {d : ℕ} (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ (∑ i, α i) f x
    (fun k ↦ EuclideanSpace.single (multiIndexTuple α k) (1 : ℝ))

theorem euclideanPartialDeriv_def {d : ℕ} (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α f x =
      iteratedFDeriv ℝ (∑ i, α i) f x
        (fun k ↦ EuclideanSpace.single (multiIndexTuple α k) (1 : ℝ)) := rfl

/-- At the zero multi-index `α = 0`, `euclideanPartialDeriv 0 f x = f x`. -/
@[simp]
theorem euclideanPartialDeriv_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv (0 : Fin d → ℕ) f x = f x :=
  iteratedFDeriv_eq_of_eq_zero (by simp) f x _

/-- Uniform `C^s(K)` seminorm `∑_{k=0}^s ∑_{|α|=k} sup_{x ∈ K} |D^α f(x)|`. -/
def smoothNormOn {d : ℕ} (s : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (s + 1),
    ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter (fun α ↦ ∑ i, α i = k),
      sSup ((fun x ↦ |euclideanPartialDeriv α f x|) '' K)

theorem smoothNormOn_def {d : ℕ} (s : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    smoothNormOn s K f =
      ∑ k ∈ Finset.range (s + 1),
        ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter (fun α ↦ ∑ i, α i = k),
          sSup ((fun x ↦ |euclideanPartialDeriv α f x|) '' K) := rfl

/-! ### 2. Clairaut Permutation Invariance and Multilinear Operator Equivalence -/

/-- **Clairaut permutation symmetry**: for any `C^k` map `f : E → F` over `ℝ`,
`iteratedFDeriv ℝ k f x` is invariant under arbitrary permutations of its `k` arguments. -/
theorem iteratedFDeriv_comp_perm.{u, v} {E : Type u} {F : Type (max u v)} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F}
    (hf : ContDiff ℝ k f) (x : E) (v : Fin k → E) (π : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k f x (v ∘ π) = iteratedFDeriv ℝ k f x v := by
  induction k generalizing F with
  | zero => congr 1; ext i; exact i.elim0
  | succ k ih =>
    rcases k with _ | m
    · congr 1; ext i; dsimp only [Function.comp_apply]; rw [Fin.eq_zero (π i), Fin.eq_zero i]
    · let l₁ : Fin (m + 2) := Fin.last (m + 1)
      let l₂ : Fin (m + 2) := Fin.castSucc (Fin.last m)
      have hl₂₁ : l₂ ≠ l₁ := Fin.castSucc_ne_last _
      have hstab : ∀ (w : Fin (m + 2) → E) (σ : Equiv.Perm (Fin (m + 2))), σ l₁ = l₁ →
          iteratedFDeriv ℝ (m + 2) f x (w ∘ σ) = iteratedFDeriv ℝ (m + 2) f x w := by
        intro w σ hσ
        have hne : ∀ i : Fin (m + 1), σ i.castSucc ≠ l₁ := fun i h ↦
          Fin.castSucc_ne_last i (σ.injective (h.trans hσ.symm))
        have hne_inv : ∀ i : Fin (m + 1), σ.symm i.castSucc ≠ l₁ := fun i h ↦ by
          have h1 := congr_arg σ h
          rw [σ.apply_symm_apply, hσ] at h1
          exact Fin.castSucc_ne_last i h1
        let σ' : Equiv.Perm (Fin (m + 1)) :=
          { toFun := fun i ↦ (σ i.castSucc).castPred (hne i)
            invFun := fun i ↦ (σ.symm i.castSucc).castPred (hne_inv i)
            left_inv := fun i ↦ by simp [Fin.castSucc_castPred]
            right_inv := fun i ↦ by simp [Fin.castSucc_castPred] }
        have hinit : Fin.init (w ∘ σ) = Fin.init w ∘ σ' := by
          ext i; simp [Fin.init, σ', Fin.castSucc_castPred]
        have hg : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (fderiv ℝ f) := by
          simpa using hf.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)
        have hL := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := f) (x := x) (w ∘ σ)
        have hR := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := f) (x := x) w
        rw [hL, hR]
        change (iteratedFDeriv ℝ (m + 1) (fderiv ℝ f) x (Fin.init (w ∘ σ))) (w (σ l₁)) =
          (iteratedFDeriv ℝ (m + 1) (fderiv ℝ f) x (Fin.init w)) (w l₁)
        rw [hσ, hinit, ih hg (Fin.init w) σ']
      let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap l₂ l₁
      have hswap : ∀ w : Fin (m + 2) → E,
          iteratedFDeriv ℝ (m + 2) f x (w ∘ τ) = iteratedFDeriv ℝ (m + 2) f x w := by
        intro w
        have hinit2 : Fin.init (Fin.init (w ∘ τ)) = Fin.init (Fin.init w) := by
          ext i; simp only [Fin.init, Function.comp_apply]
          have h1 : i.castSucc.castSucc ≠ l₂ := fun h ↦
            Fin.castSucc_ne_last i (Fin.castSucc_inj.1 h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 (Fin.castSucc_ne_last _)]
        let eval₂ (u₁ u₂ : E) : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
          (ContinuousLinearMap.apply ℝ F u₂).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) u₁)
        have hff : ContDiff ℝ (m : ℕ∞ω) (fderiv ℝ (fderiv ℝ f)) := by
          have hg1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (fderiv ℝ f) := by
            simpa using hf.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)
          simpa using hg1.fderiv_right (m := (m : ℕ)) (by norm_cast)
        have heval : ∀ (u₁ u₂ : E) (z : Fin m → E),
            (iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ f)) x z) u₁ u₂ =
              iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ (fderiv ℝ f) y u₁ u₂) x z := fun u₁ u₂ z ↦ by
          have hcomp := (eval₂ u₁ u₂).iteratedFDeriv_comp_left (hff.contDiffAt (x := x)) le_rfl
          exact (congr_arg (fun M ↦ M z) hcomp).symm
        have hsymm_fn : (fun y ↦ fderiv ℝ (fderiv ℝ f) y (w l₁) (w l₂)) =
            fun y ↦ fderiv ℝ (fderiv ℝ f) y (w l₂) (w l₁) := by
          ext y
          have hc2 : ContDiffAt ℝ 2 f y := (hf.of_le (by norm_cast; omega)).contDiffAt
          exact (hc2.isSymmSndFDerivAt (by simp)) (w l₁) (w l₂)
        have hstep2 : ∀ u : Fin (m + 2) → E,
            iteratedFDeriv ℝ (m + 2) f x u =
              ((iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ f)) x (Fin.init (Fin.init u)))
                (u l₂)) (u l₁) := fun u ↦ by
          have h1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := f) (x := x) u
          have h2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m) (f := fderiv ℝ f) (x := x)
            (Fin.init u)
          exact h1.trans (congr_arg (fun T : E →L[ℝ] F ↦ T (u l₁)) h2)
        rw [hstep2 (w ∘ τ), hstep2 w, hinit2]
        dsimp only [Function.comp_apply, τ]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right, heval, heval, hsymm_fn]
      by_cases hfix : π l₁ = l₁
      · exact hstab v π hfix
      · let k := π l₁
        let ρ : Equiv.Perm (Fin (m + 2)) := Equiv.swap l₂ k
        have hρ : ρ l₁ = l₁ := Equiv.swap_apply_of_ne_of_ne hl₂₁.symm (Ne.symm hfix)
        have hρτ : (ρ * τ * ρ) l₁ = k := by
          simp only [Equiv.Perm.mul_apply, hρ, τ, ρ, Equiv.swap_apply_right, Equiv.swap_apply_left]
        let σ : Equiv.Perm (Fin (m + 2)) := (ρ * τ * ρ)⁻¹ * π
        have hσ : σ l₁ = l₁ := by
          change (ρ * τ * ρ).symm (π l₁) = l₁
          rw [show π l₁ = (ρ * τ * ρ) l₁ from hρτ.symm, Equiv.symm_apply_apply]
        have hπ_eq : v ∘ π = (((v ∘ ρ) ∘ τ) ∘ ρ) ∘ σ := by
          ext j; have hm : π j = (ρ * τ * ρ * σ) j := by simp [σ]
          simp [Function.comp_apply, hm, mul_assoc]
        rw [hπ_eq, hstab _ σ hσ, hstab _ ρ hρ, hswap _, hstab _ ρ hρ]

private lemma iteratedFDeriv_congr_order {d k m : ℕ} (h : m = k)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k f x (u ∘ (finCongr h).symm) = iteratedFDeriv ℝ m f x u := by
  subst h; rfl

/-- Every multi-index partial derivative is bounded in absolute value by the operator norm of
`iteratedFDeriv`. -/
theorem abs_euclideanPartialDeriv_le_norm_iteratedFDeriv {d : ℕ} (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |euclideanPartialDeriv α f x| ≤ ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ := by
  rw [euclideanPartialDeriv_def, ← Real.norm_eq_abs]
  have h1 : ∀ k : Fin (∑ i, α i),
      ‖EuclideanSpace.single (multiIndexTuple α k) (1 : ℝ)‖ ≤ (1 : ℝ) := fun k ↦
    (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (multiIndexTuple α k) (1 : ℝ)).trans (by simp) |>.le
  simpa using (iteratedFDeriv ℝ (∑ i, α i) f x).le_opNorm_mul_prod_of_le h1

/-- Conversely, for `C^k` functions on `EuclideanSpace ℝ (Fin d)`, bounding all partial derivatives
of order `k` by `M ≥ 0` bounds `‖iteratedFDeriv ℝ k f x‖ ≤ d ^ k * M`. -/
theorem norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv {d : ℕ} {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ k f) {x : EuclideanSpace ℝ (Fin d)}
    (hb : ∀ α : Fin d → ℕ, ∑ i, α i = k → |euclideanPartialDeriv α f x| ≤ M) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ (d : ℝ) ^ k * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  have hw_exp : w = fun j : Fin k ↦ ∑ i : Fin d, (w j i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j r; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hw_exp]
  rw [ContinuousMultilinearMap.map_sum]
  have hterm : ∀ p : Fin k → Fin d,
      ‖iteratedFDeriv ℝ k f x (fun j ↦ (w j (p j)) • EuclideanSpace.single (p j) (1 : ℝ))‖ ≤
        M * ∏ j : Fin k, ‖w j‖ := fun p ↦ by
    rw [ContinuousMultilinearMap.map_smul_univ, Real.norm_eq_abs, smul_eq_mul, abs_mul]
    let α : Fin d → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin k ↦ p j = i).card
    have hsum_α : ∑ i : Fin d, α i = k := by
      simpa [α] using (Finset.card_eq_sum_card_fiberwise
        (f := p) (s := Finset.univ) (t := Finset.univ) (fun j _ ↦ Finset.mem_univ (p j))).symm
    let e_fib : ∀ i : Fin d, {j : Fin k // p j = i} ≃
        {r : Fin (∑ i, α i) // multiIndexTuple α r = i} := fun i ↦
      Fintype.equivOfCardEq <| by rw [Fintype.card_subtype, card_fiber_multiIndexTuple]
    let e₀ : Fin k ≃ Fin (∑ i, α i) := Equiv.ofFiberEquiv e_fib
    let π : Equiv.Perm (Fin k) := e₀.trans (finCongr hsum_α)
    have hp_eq : (fun j : Fin k ↦ EuclideanSpace.single (p j) (1 : ℝ)) =
        ((fun r : Fin (∑ i, α i) ↦ EuclideanSpace.single (multiIndexTuple α r) (1 : ℝ)) ∘
          (finCongr hsum_α).symm) ∘ π := by
      funext j
      simp only [Function.comp_apply, π, Equiv.trans_apply, Equiv.symm_apply_apply]
      have hfib : multiIndexTuple α (e₀ j) = p j := Equiv.ofFiberEquiv_map e_fib j
      rw [hfib]
    have hperm_val :
        iteratedFDeriv ℝ k f x (fun j ↦ EuclideanSpace.single (p j) (1 : ℝ)) =
          euclideanPartialDeriv α f x := by
      rw [hp_eq, iteratedFDeriv_comp_perm hf, iteratedFDeriv_congr_order hsum_α,
        euclideanPartialDeriv_def]
    rw [hperm_val, Finset.abs_prod]
    have hprod_le : (∏ j : Fin k, |w j (p j)|) ≤ ∏ j : Fin k, ‖w j‖ := by
      gcongr with j
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (w j) (p j)
    exact (mul_le_mul hprod_le (hb α hsum_α) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (mul_comm _ _)
  calc ‖∑ p : Fin k → Fin d,
        iteratedFDeriv ℝ k f x (fun j ↦ (w j (p j)) • EuclideanSpace.single (p j) (1 : ℝ))‖
    _ ≤ ∑ p : Fin k → Fin d,
          ‖iteratedFDeriv ℝ k f x (fun j ↦ (w j (p j)) • EuclideanSpace.single (p j) (1 : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ : Fin k → Fin d, M * ∏ j : Fin k, ‖w j‖ := Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (d : ℝ) ^ k * M * ∏ j : Fin k, ‖w j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring

/-- If `f` is `C^(s + |α|)` on `EuclideanSpace ℝ (Fin d)`, then `D^α f` is `C^s`. -/
theorem contDiff_euclideanPartialDeriv {d : ℕ} (α : Fin d → ℕ) {s : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ((s + ∑ i, α i : ℕ) : ℕ∞ω) f) :
    ContDiff ℝ s (euclideanPartialDeriv α f) := by
  let L : (EuclideanSpace ℝ (Fin d) [×∑ i, α i]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin d)) ℝ
      (fun k ↦ EuclideanSpace.single (multiIndexTuple α k) (1 : ℝ))
  have h1 : ContDiff ℝ s (iteratedFDeriv ℝ (∑ i, α i) f) :=
    hf.iteratedFDeriv_right' (m := s) (i := ∑ i, α i)
  exact L.contDiff.comp h1

/-! ### 3. Kolmogorov–Tikhomirov Covering Bound on Compact Convex Sets -/

private lemma contDiff_and_iteratedFDeriv_eval {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k m : ℕ) {f : E → F}, ContDiff ℝ ((m + k : ℕ) : ℕ∞ω) f → ∀ (u : Fin k → E),
      ContDiff ℝ m (fun x ↦ iteratedFDeriv ℝ k f x u) ∧
      ∀ (x : E) (w : Fin m → E),
        iteratedFDeriv ℝ m (fun y ↦ iteratedFDeriv ℝ k f y u) x w =
          iteratedFDeriv ℝ (m + k) f x (Fin.append w u) := by
  intro k
  induction k with
  | zero =>
    intro m f hf u
    have hm : ContDiff ℝ m f := by simpa using hf
    have heq : (fun x ↦ iteratedFDeriv ℝ 0 f x u) = f := funext fun _ ↦ iteratedFDeriv_zero_apply u
    refine ⟨heq ▸ hm, fun x w ↦ ?_⟩
    rw [heq]
    congr 1; funext j
    have hj : (Fin.castAdd 0 j) = j := Fin.ext rfl
    conv_rhs => rw [← hj, Fin.append_left]
  | succ k ih =>
    intro m f hf u
    let uk := u (Fin.last k)
    let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F uk
    have hf' : ContDiff ℝ ((m + k : ℕ) : ℕ∞ω) (fderiv ℝ f) :=
      hf.fderiv_right (m := (m + k : ℕ)) (by norm_cast)
    have hf₁ : ContDiff ℝ ((m + k : ℕ) : ℕ∞ω) (fun y ↦ fderiv ℝ f y uk) := L.contDiff.comp hf'
    obtain ⟨hcd, hder⟩ := ih m hf₁ (Fin.init u)
    have hfun_eq : (fun x ↦ iteratedFDeriv ℝ (k + 1) f x u) =
        fun x ↦ iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y uk) x (Fin.init u) := by
      ext x
      have h1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := k) (f := f) (x := x) u
      have hcomp := L.iteratedFDeriv_comp_left (hf'.contDiffAt (x := x))
        (show (k : ℕ∞ω) ≤ ((m + k : ℕ) : ℕ∞ω) by norm_cast; omega)
      exact h1.trans (congr_arg (fun M ↦ M (Fin.init u)) hcomp).symm
    refine ⟨hfun_eq ▸ hcd, fun x w ↦ ?_⟩
    rw [hfun_eq, hder x w]
    have hcomp := L.iteratedFDeriv_comp_left (hf'.contDiffAt (x := x))
      (le_rfl : ((m + k : ℕ) : ℕ∞ω) ≤ ((m + k : ℕ) : ℕ∞ω))
    have happ := congr_arg (fun M ↦ M (Fin.append w (Fin.init u))) hcomp
    refine happ.trans ?_
    have hperm_eq : Fin.append w u = Fin.snoc (α := fun _ ↦ E) (Fin.append w (Fin.init u)) uk := by
      funext j
      by_cases hj1 : j.val < m
      · have ha : j = Fin.castAdd (k + 1) ⟨j.val, hj1⟩ := Fin.ext rfl
        have hb : j = (Fin.castAdd k ⟨j.val, hj1⟩).castSucc := Fin.ext rfl
        have h1 : Fin.append w u j = w ⟨j.val, hj1⟩ := by conv_lhs => rw [ha, Fin.append_left]
        have h2 : Fin.snoc (α := fun _ ↦ E) (Fin.append w (Fin.init u)) uk j = w ⟨j.val, hj1⟩ := by
          conv_lhs => rw [hb, Fin.snoc_castSucc, Fin.append_left]
        exact h1.trans h2.symm
      · by_cases hj2 : j.val < m + k
        · let r : Fin k := ⟨j.val - m, by omega⟩
          have ha : j = Fin.natAdd m r.castSucc := Fin.ext (by simp [r]; omega)
          have hb : j = (Fin.natAdd m r).castSucc := Fin.ext (by simp [r]; omega)
          have h1 : Fin.append w u j = u r.castSucc := by rw [ha, Fin.append_right]
          have h2 : Fin.snoc (α := fun _ ↦ E) (Fin.append w (Fin.init u)) uk j = u r.castSucc := by
            rw [hb, Fin.snoc_castSucc, Fin.append_right, Fin.init]
          exact h1.trans h2.symm
        · have hj_eq : j.val = m + k := by have := j.isLt; omega
          have ha : j = Fin.natAdd m (Fin.last k) := Fin.ext (by simp [hj_eq])
          have hb : j = Fin.last (m + k) := Fin.ext (by simp [hj_eq])
          have h1 : Fin.append w u j = uk := by rw [ha, Fin.append_right]
          have h2 : Fin.snoc (α := fun _ ↦ E) (Fin.append w (Fin.init u)) uk j = uk := by
            rw [hb, Fin.snoc_last]
          exact h1.trans h2.symm
    rw [hperm_eq]
    have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + k) (f := f) (x := x)
      (Fin.snoc (α := fun _ ↦ E) (Fin.append w (Fin.init u)) uk)
    simp only [Fin.snoc_last, Fin.init_snoc] at hsucc
    exact hsucc.symm

private abbrev JetIdx (s d : ℕ) : Type := Σ r : Fin s, (Fin r.val → Fin d)

private def jetEval {d s : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (idx : JetIdx s d) : ℝ :=
  iteratedFDeriv ℝ idx.1.val f x (fun j ↦ EuclideanSpace.single (idx.2 j) (1 : ℝ))

private lemma jet_taylor_approx {d s : ℕ} {M : ℝ} (_hM : 0 ≤ M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ s f)
    (hb : ∀ y ∈ K, ‖iteratedFDeriv ℝ s f y‖ ≤ M)
    {z x : EuclideanSpace ℝ (Fin d)} (hz : z ∈ K) (hx : x ∈ K) (idx : JetIdx s d) :
    |jetEval f x idx -
      ∑ m : Fin (s - idx.1.val), ((m.val.factorial : ℝ)⁻¹) *
        ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, (x - z) (q j)) *
          jetEval f z ⟨⟨m.val + idx.1.val, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q idx.2⟩| ≤
      ((s - idx.1.val).factorial : ℝ)⁻¹ * M * ‖x - z‖ ^ (s - idx.1.val) := by
  rcases idx with ⟨⟨k, hk⟩, p⟩
  dsimp only at p ⊢
  set n : ℕ := s - k - 1
  have hnk1 : n + 1 = s - k := by omega
  have hnk : (n + 1) + k = s := by omega
  let u : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single (p j) (1 : ℝ)
  have hf_cast : ContDiff ℝ (((n + 1) + k : ℕ) : ℕ∞ω) f := hnk ▸ hf
  obtain ⟨hcd_g, _⟩ := contDiff_and_iteratedFDeriv_eval k (n + 1) hf_cast u
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ iteratedFDeriv ℝ k f y u
  have hg_der_le : ∀ (m : ℕ) (_hm : m ≤ n + 1) (y : EuclideanSpace ℝ (Fin d))
      (w : Fin m → EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ m g y w = iteratedFDeriv ℝ (m + k) f y (Fin.append w u) := by
    intro m _ y w
    have hfm : ContDiff ℝ ((m + k : ℕ) : ℕ∞ω) f := hf.of_le (by norm_cast; omega)
    exact (contDiff_and_iteratedFDeriv_eval k m hfm u).2 y w
  let v := x - z
  have hzv : z + v = x := add_sub_cancel z x
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (x := z) (y := v) (n := n)
    (f := g) fun _ _ ↦ hcd_g.contDiffAt
  rw [hzv] at htaylor
  have hpoly_eq : ∀ m : Fin (s - k),
      iteratedFDeriv ℝ m.val g z (fun _ ↦ v) =
        ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, v (q j)) *
          jetEval f z ⟨⟨m.val + k, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q p⟩ := by
    intro m
    rw [hg_der_le m.val (by omega) z (fun _ ↦ v)]
    have hv_exp : (Fin.append (fun _ : Fin m.val ↦ v) u) =
        fun r : Fin (m.val + k) ↦ ∑ i : Fin d,
          (if hr : r.val < m.val then v i else if p ⟨r.val - m.val, by omega⟩ = i then 1 else 0) •
            EuclideanSpace.single i (1 : ℝ) := by
      ext r coord
      by_cases hr : r.val < m.val
      · have hr_eq : r = Fin.castAdd k ⟨r.val, hr⟩ := Fin.ext rfl
        have h1 : Fin.append (fun _ : Fin m.val ↦ v) u r = v := by rw [hr_eq, Fin.append_left]
        rw [h1]; simp [hr, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      · let jr : Fin k := ⟨r.val - m.val, by omega⟩
        have hr_eq : r = Fin.natAdd m.val jr := Fin.ext (by simp [jr]; omega)
        have h1 : Fin.append (fun _ : Fin m.val ↦ v) u r =
            EuclideanSpace.single (p jr) (1 : ℝ) := by rw [hr_eq, Fin.append_right]
        rw [h1]; simp [hr, jr, EuclideanSpace.single]
    conv_lhs => rw [hv_exp]
    rw [ContinuousMultilinearMap.map_sum]
    let emb (q : Fin m.val → Fin d) : Fin (m.val + k) → Fin d := Fin.append q p
    have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ by
      funext j; simpa [emb, Fin.append_left] using congr_fun h (Fin.castAdd k j)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image fun q₁ _ q₂ _ h ↦ hemb_inj h]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]; congr 1
      rw [Fin.prod_univ_add]
      have hp1 : (∏ j : Fin m.val,
          (if hr : (Fin.castAdd k j).val < m.val then v (emb q (Fin.castAdd k j))
            else if p ⟨(Fin.castAdd k j).val - m.val, by omega⟩ = emb q (Fin.castAdd k j)
              then (1 : ℝ) else 0)) = ∏ j : Fin m.val, v (q j) :=
        Finset.prod_congr rfl fun j _ ↦ by simp [emb, Fin.append_left]
      have hp2 : (∏ j : Fin k,
          (if hr : (Fin.natAdd m.val j).val < m.val then v (emb q (Fin.natAdd m.val j))
            else if p ⟨(Fin.natAdd m.val j).val - m.val, by omega⟩ = emb q (Fin.natAdd m.val j)
              then (1 : ℝ) else 0)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp [emb, Fin.append_right]
      rw [hp1, hp2, mul_one]
    · intro r _ hr_not
      rw [Finset.mem_image] at hr_not; push Not at hr_not
      have hex_ne : ∃ j : Fin k, r (Fin.natAdd m.val j) ≠ p j := by
        by_contra hall; push Not at hall
        refine hr_not (fun j : Fin m.val ↦ r (Fin.castAdd k j)) (Finset.mem_univ _) ?_
        funext idx_r
        rcases Fin.addCases (motive := fun idx_r ↦
            emb (fun j ↦ r (Fin.castAdd k j)) idx_r = r idx_r)
          (fun j ↦ by simp [emb, Fin.append_left])
          (fun j ↦ by simp [emb, Fin.append_right, hall j]) idx_r with h
        exact h
      obtain ⟨j₀, hj₀⟩ := hex_ne
      rw [ContinuousMultilinearMap.map_smul_univ]
      have hzero_fac : (∏ idx_r : Fin (m.val + k),
          (if hr : idx_r.val < m.val then v (r idx_r)
            else if p ⟨idx_r.val - m.val, by omega⟩ = r idx_r then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd m.val j₀)) <| by simp [hj₀.symm]
      rw [hzero_fac, zero_smul]
  have hsum_congr :
      ∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m g z (fun _ ↦ v) =
        ∑ m : Fin (s - k), (m.val.factorial : ℝ)⁻¹ *
          ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, v (q j)) *
            jetEval f z ⟨⟨m.val + k, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q p⟩ := by
    rw [hnk1, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_eq_mul, hpoly_eq m]
  have hdiff_eq : jetEval f x ⟨⟨k, hk⟩, p⟩ -
      ∑ m : Fin (s - k), (m.val.factorial : ℝ)⁻¹ *
        ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, v (q j)) *
          jetEval f z ⟨⟨m.val + k, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q p⟩ =
      (n.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ n * iteratedFDeriv ℝ (n + 1) g (z + t • v) (fun _ ↦ v) := by
    change g x - _ = _
    rw [← hsum_congr, htaylor]; simp [smul_eq_mul]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n)))]
  have hint_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - t) ^ n * iteratedFDeriv ℝ (n + 1) g (z + t • v) (fun _ ↦ v)‖ ≤
        (1 - t) ^ n * (M * ‖v‖ ^ (n + 1)) := by
    intro t ht
    have hmem : z + t • v ∈ K := by
      have hconv_pt : (1 - t) • z + t • x = z + t • v := by
        simp only [v, sub_smul, one_smul, smul_sub]; abel
      rw [← hconv_pt]; exact hK hz hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.2 ht.2) n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.2 ht.2) n)
    rw [hg_der_le (n + 1) le_rfl (z + t • v) (fun _ ↦ v), ← Real.norm_eq_abs]
    have hnorm_le := (iteratedFDeriv ℝ ((n + 1) + k) f (z + t • v)).le_opNorm
      (Fin.append (fun _ : Fin (n + 1) ↦ v) u)
    have hprod_u : (∏ i : Fin ((n + 1) + k), ‖Fin.append (fun _ : Fin (n + 1) ↦ v) u i‖) =
        ‖v‖ ^ (n + 1) := by
      rw [Fin.prod_univ_add]
      have hp1 : (∏ i : Fin (n + 1),
          ‖Fin.append (fun _ : Fin (n + 1) ↦ v) u (Fin.castAdd k i)‖) = ‖v‖ ^ (n + 1) := by
        simp [Fin.append_left]
      have hp2 : (∏ i : Fin k,
          ‖Fin.append (fun _ : Fin (n + 1) ↦ v) u (Fin.natAdd (n + 1) i)‖) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          simp only [Fin.append_right, u]
          exact PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (p i) (1 : ℝ) |>.trans (by simp)
      rw [hp1, hp2, mul_one]
    rw [hprod_u] at hnorm_le
    have hop_le : ‖iteratedFDeriv ℝ ((n + 1) + k) f (z + t • v)‖ ≤ M := hnk ▸ hb _ hmem
    exact hnorm_le.trans (mul_le_mul_of_nonneg_right hop_le (pow_nonneg (norm_nonneg v) _))
  have hint_le : |∫ t in (0 : ℝ)..1,
      (1 - t) ^ n * iteratedFDeriv ℝ (n + 1) g (z + t • v) (fun _ ↦ v)| ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖v‖ ^ (n + 1)) := by
    rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.norm_integral_le_of_norm_le
      ((continuous_const.sub continuous_id).pow n |>.mul continuous_const).integrableOn_Ioc ?_
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      hint_bound t ⟨(mem_Ioc.1 ht).1.le, (mem_Ioc.1 ht).2⟩
  have hint_eval : (∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖v‖ ^ (n + 1))) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * (M * ‖v‖ ^ (n + 1)) := by
    rw [intervalIntegral.integral_mul_const]
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ ↦ u ^ n) (1 : ℝ)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_pow]; simp [one_div]
  calc (n.factorial : ℝ)⁻¹ *
        |∫ t in (0 : ℝ)..1, (1 - t) ^ n * iteratedFDeriv ℝ (n + 1) g (z + t • v) (fun _ ↦ v)|
    _ ≤ (n.factorial : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ * (M * ‖v‖ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) (by positivity)
    _ = ((s - k).factorial : ℝ)⁻¹ * M * ‖v‖ ^ (s - k) := by
        rw [← hnk1, Nat.factorial_succ, Nat.cast_mul, mul_inv]; ring

private lemma pi_int_ball_mem_finset {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (c : Idx → ℝ)
    (r : ℝ) (v : Idx → ℤ) (hv : ∀ i, |(v i : ℝ) - c i| ≤ r) :
    v ∈ Fintype.piFinset fun i : Idx ↦
      Finset.Icc (Int.floor (c i) - (Nat.ceil r : ℤ))
        (Int.floor (c i) + (Nat.ceil r : ℤ) + 1) := by
  rw [Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
  have h := abs_le.1 (hv i)
  have hfl1 : (Int.floor (c i) : ℝ) ≤ c i := Int.floor_le (c i)
  have hfl2 : c i < (Int.floor (c i) : ℝ) + 1 := Int.lt_floor_add_one (c i)
  have hrc : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  have hlo : ((Int.floor (c i) - (Nat.ceil r : ℤ) - 1 : ℤ) : ℝ) < (v i : ℝ) := by
    push_cast; linarith
  have hhi : (v i : ℝ) < ((Int.floor (c i) + (Nat.ceil r : ℤ) + 1 + 1 : ℤ) : ℝ) := by
    push_cast; linarith
  have hlo' : Int.floor (c i) - (Nat.ceil r : ℤ) - 1 < v i := by exact_mod_cast hlo
  have hhi' : v i < Int.floor (c i) + (Nat.ceil r : ℤ) + 1 + 1 := by exact_mod_cast hhi
  exact ⟨by omega, by omega⟩

private lemma card_pi_int_ball_finset {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (c : Idx → ℝ)
    (r : ℝ) :
    (Fintype.piFinset fun i : Idx ↦
      Finset.Icc (Int.floor (c i) - (Nat.ceil r : ℤ))
        (Int.floor (c i) + (Nat.ceil r : ℤ) + 1)).card =
      (2 * Nat.ceil r + 2) ^ Fintype.card Idx := by
  rw [Fintype.card_piFinset]
  have hterm : ∀ i : Idx, (Finset.Icc (Int.floor (c i) - (Nat.ceil r : ℤ))
      (Int.floor (c i) + (Nat.ceil r : ℤ) + 1)).card = 2 * Nat.ceil r + 2 := fun i ↦ by
    rw [Int.card_Icc]; omega
  simp [hterm]

private lemma exists_edge_across_cut {V : Type*} {R : V → V → Prop} {S : Set V} {a b : V}
    (hpath : Relation.ReflTransGen R a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v, u ∈ S ∧ v ∉ S ∧ R u v := by
  induction hpath with
  | refl => exact (hb ha).elim
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ S
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

private lemma exists_finset_cover_connected_codes {V Idx T : Type*} [DecidableEq V]
    (A : Finset V) {r₀ : V} (hr₀ : r₀ ∈ A) (adj : V → V → Prop)
    (hconn : ∀ w ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ adj u v) r₀ w)
    (code : T → V → Idx → ℤ) {N₀ B : ℕ}
    (F₀ : Finset (Idx → ℤ)) (hF₀_card : F₀.card ≤ N₀) (hF₀_mem : ∀ t : T, code t r₀ ∈ F₀)
    (stepF : V → V → (Idx → ℤ) → Finset (Idx → ℤ))
    (hstep_card : ∀ u ∈ A, ∀ v ∈ A, adj u v → ∀ cu, (stepF u v cu).card ≤ B)
    (hstep_mem : ∀ u ∈ A, ∀ v ∈ A, adj u v → ∀ t : T, code t v ∈ stepF u v (code t u)) :
    ∃ FA : Finset (V → Idx → ℤ),
      FA.card ≤ N₀ * B ^ (A.card - 1) ∧
      ∀ t : T, (fun v ↦ if v ∈ A then code t v else 0) ∈ FA := by
  classical
  have hA_pos : 1 ≤ A.card := Finset.card_pos.2 ⟨r₀, hr₀⟩
  have hgrow : ∀ m : ℕ, m ≤ A.card - 1 →
      ∃ S : Finset V, S ⊆ A ∧ r₀ ∈ S ∧ S.card = m + 1 ∧
        ∃ FS : Finset (V → Idx → ℤ),
          FS.card ≤ N₀ * B ^ m ∧
          ∀ t : T, (fun v ↦ if v ∈ S then code t v else 0) ∈ FS := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨{r₀}, Finset.singleton_subset_iff.2 hr₀, Finset.mem_singleton_self r₀,
        Finset.card_singleton r₀, F₀.image (fun c v ↦ if v = r₀ then c else 0), ?_, fun t ↦ ?_⟩
      · simpa using Finset.card_image_le.trans hF₀_card
      · refine Finset.mem_image.2 ⟨code t r₀, hF₀_mem t, ?_⟩
        ext v; by_cases hv : v = r₀ <;> simp [hv]
    | succ m ih =>
      obtain ⟨S, hSA, hrS, hScard, FS, hFScard, hFSmem⟩ := ih (by omega)
      have hlt : S.card < A.card := by omega
      obtain ⟨w, hwA, hwS⟩ : ∃ w ∈ A, w ∉ S := by
        by_contra hall; push Not at hall
        exact not_le_of_gt hlt (Finset.card_le_card hall)
      obtain ⟨u, v, huS, hvS, -, hvA, huv⟩ :=
        exists_edge_across_cut (S := (S : Set V)) (hconn w hwA) hrS hwS
      have huA : u ∈ A := hSA huS
      let FS' : Finset (V → Idx → ℤ) :=
        FS.biUnion fun g₀ ↦
          (stepF u v (g₀ u)).image fun cv x ↦ if x = v then cv else g₀ x
      refine ⟨insert v S, Finset.insert_subset hvA hSA, Finset.mem_insert_of_mem hrS,
        by rw [Finset.card_insert_of_notMem hvS, hScard], FS', ?_, fun t ↦ ?_⟩
      · calc FS'.card
          _ ≤ ∑ g₀ ∈ FS, ((stepF u v (g₀ u)).image
                (fun cv x ↦ if x = v then cv else g₀ x)).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ FS, B :=
              Finset.sum_le_sum fun g₀ _ ↦ Finset.card_image_le.trans (hstep_card u huA v hvA huv _)
          _ = FS.card * B := by simp
          _ ≤ (N₀ * B ^ m) * B := Nat.mul_le_mul_right B hFScard
          _ = N₀ * B ^ (m + 1) := by rw [pow_succ, mul_assoc]
      · refine Finset.mem_biUnion.2 ⟨fun x ↦ if x ∈ S then code t x else 0, hFSmem t, ?_⟩
        refine Finset.mem_image.2 ⟨code t v, ?_, ?_⟩
        · simp only [Finset.mem_coe.1 huS, ↓reduceIte]; exact hstep_mem u huA v hvA huv t
        · ext x; by_cases hxv : x = v <;> simp [hxv]
  obtain ⟨S, hSA, -, hScard, FA, hFAcard, hFAmem⟩ := hgrow (A.card - 1) le_rfl
  have hSA_eq : S = A := Finset.eq_of_subset_of_card_le hSA (by omega)
  subst hSA_eq
  exact ⟨FA, hFAcard, hFAmem⟩

private lemma log_le_inv_mul_rpow {u p : ℝ} (hu : 0 < u) (hp : 0 < p) :
    Real.log u ≤ p⁻¹ * u ^ p := by
  have h1 : Real.log (u ^ p) ≤ u ^ p - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu p)
  rw [Real.log_rpow hu p] at h1
  rw [inv_mul_eq_div, le_div_iff₀' hp]
  linarith

private def smoothBallBounded {d : ℕ} (s : ℕ) (C : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set (K →ᵇ ℝ) :=
  {g : K →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ s f ∧
    (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ x ∈ K, |euclideanPartialDeriv α f x| ≤ C) ∧
    ∀ x : K, g x = f x.val}

/-- **Kolmogorov–Tikhomirov internal covering number bound** on nonempty compact convex subsets
`K ⊆ x₀ + [0, R]^d` (`d ≥ 1`, `s ≥ 1`). -/
theorem coveringNumber_smoothBall_compact_convex_le {d s : ℕ} [NeZero d] (hs : 1 ≤ s) :
    ∃ K_sd : ℝ, 0 < K_sd ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 ≤ R →
        ∀ {K : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K → Convex ℝ K →
        K.Nonempty → (∀ x ∈ K, ∀ i : Fin d, x₀ i ≤ x i ∧ x i ≤ x₀ i + R) →
        ∀ {C ε : ℝ}, 0 < C → 0 < ε →
        Metric.coveringNumber (Real.toNNReal ε)
            {g : K →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ s f ∧
              (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ x ∈ K, |euclideanPartialDeriv α f x| ≤ C) ∧
              ∀ x : K, g x = f x.val} ≠ ⊤ ∧
          Real.log ((Metric.coveringNumber (Real.toNNReal ε)
              {g : K →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ s f ∧
                (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ x ∈ K, |euclideanPartialDeriv α f x| ≤ C) ∧
                ∀ x : K, g x = f x.val}).toNat : ℝ) ≤
            K_sd * (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by
  classical
  have hd_pos : 0 < d := NeZero.pos d
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd_pos
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hd_rpos.le hd1
  have hsqrt_d : Real.sqrt d ≤ (d : ℝ) := Real.sqrt_le_iff.2 ⟨hd_rpos.le, hd_sq⟩
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  let N_idx : ℕ := Fintype.card (JetIdx s d)
  obtain ⟨P_poly, hP_poly⟩ :
      ∃ x : ℝ, x = ∑ m ∈ Finset.range s, ((m.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ m := ⟨_, rfl⟩
  have hP_pos : 1 ≤ P_poly := by
    rw [hP_poly]
    have h0 : (0 : ℕ) ∈ Finset.range s := Finset.mem_range.2 hs
    have hle := Finset.single_le_sum (f := fun m : ℕ ↦
      ((m.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ m) (fun _ _ ↦ by positivity) h0
    simpa using hle
  have hP_pos' : 0 < P_poly := zero_lt_one.trans_le hP_pos
  obtain ⟨c_eta, hc_eta⟩ : ∃ x : ℝ, x = (4 * P_poly)⁻¹ := ⟨_, rfl⟩
  have hc_eta_pos : 0 < c_eta := by rw [hc_eta]; positivity
  obtain ⟨c_del_s, hc_del_s⟩ : ∃ x : ℝ, x = (4 * (d : ℝ) ^ (2 * s))⁻¹ := ⟨_, rfl⟩
  have hc_del_pos : 0 < c_del_s := by rw [hc_del_s]; positivity
  obtain ⟨R_step, hR_step⟩ : ∃ x : ℝ, x = 1 + P_poly + (2 : ℝ) ^ s / c_eta := ⟨_, rfl⟩
  have hR_step_pos : 0 < R_step := by rw [hR_step]; positivity
  obtain ⟨B_step, hB_step⟩ : ∃ x : ℕ, x = (2 * Nat.ceil R_step + 2) ^ N_idx := ⟨_, rfl⟩
  obtain ⟨root_fac, hroot_fac⟩ : ∃ x : ℝ, x = 2 * (d : ℝ) ^ s / c_eta + 6 := ⟨_, rfl⟩
  have hroot_pos : 0 < root_fac := by rw [hroot_fac]; positivity
  obtain ⟨K_sd, hK_sd⟩ : ∃ x : ℝ, x =
      (N_idx : ℝ) * ((s : ℝ) / d) * root_fac ^ ((d : ℝ) / s) +
        (2 : ℝ) ^ d * Real.log (B_step + 2 : ℝ) * c_del_s ^ (-(d : ℝ) / s) + 1 := ⟨_, rfl⟩
  have hK_sd_pos : 0 < K_sd := by
    rw [hK_sd]
    have hlogB : 0 ≤ Real.log (B_step + 2 : ℝ) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨K_sd, hK_sd_pos, fun x₀ R hR K _ hK_conv hK_ne hK_box C ε hC hε ↦ ?_⟩
  change Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K) ≠ ⊤ ∧
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat : ℝ) ≤
      K_sd * (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s)
  have hzero_mem : (0 : K →ᵇ ℝ) ∈ smoothBallBounded s C K := by
    refine ⟨0, contDiff_const, fun α _ x _ ↦ ?_, fun _ ↦ rfl⟩
    rw [euclideanPartialDeriv_def]
    have h0f : iteratedFDeriv ℝ (∑ i, α i) (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      rcases Nat.eq_zero_or_pos (∑ i, α i) with h0 | hp
      · rw [h0]; ext; simp
      · rw [show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          iteratedFDeriv_const_of_ne (E := EuclideanSpace ℝ (Fin d)) hp.ne' (0 : ℝ)]; rfl
    simp [h0f, hC.le]
  by_cases hlarge : C ≤ ε
  · have hcov1 : Metric.IsCover (Real.toNNReal ε) (smoothBallBounded s C K) {(0 : K →ᵇ ℝ)} := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro g ⟨f, _, hfb, hgf⟩
      refine Set.mem_iUnion₂.2 ⟨0, mem_singleton 0, ?_⟩
      rw [Metric.mem_closedBall, Real.coe_toNNReal ε hε.le]
      refine (BoundedContinuousFunction.dist_le hε.le).2 fun x ↦ ?_
      simp only [FunLike.coe_zero, Pi.zero_apply, Real.dist_eq, sub_zero, hgf x]
      simpa using (hfb 0 (by simp) x.val x.property).trans hlarge
    have hle1 : Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K) ≤ 1 := by
      simpa using hcov1.coveringNumber_le_encard (singleton_subset_iff.2 hzero_mem)
    have hltTop : Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K) < ⊤ :=
      hle1.trans_lt ENat.one_lt_top
    refine ⟨hltTop.ne, ?_⟩
    have htonat :
        (Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat ≤ 1 :=
      (ENat.toNat_le_toNat hle1 ENat.one_ne_top).trans (by simp)
    have hlog_nonpos :
        Real.log ((Metric.coveringNumber (Real.toNNReal ε)
          (smoothBallBounded s C K)).toNat : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htonat with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    exact hlog_nonpos.trans (by positivity)
  · push Not at hlarge
    obtain ⟨δ, hδ_eq⟩ : ∃ x : ℝ, x = (c_del_s * (ε / C)) ^ ((1 : ℝ) / s) := ⟨_, rfl⟩
    have hδ_pos : 0 < δ := by rw [hδ_eq]; exact Real.rpow_pos_of_pos (by positivity) _
    have hδ_pow : δ ^ s = c_del_s * (ε / C) := by
      rw [hδ_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hs_rpos.ne', Real.rpow_one]
    have hcdel_le1 : c_del_s ≤ 1 := by
      rw [hc_del_s]
      have : (1 : ℝ) ≤ 4 * (d : ℝ) ^ (2 * s) := by
        have : (1 : ℝ) ≤ (d : ℝ) ^ (2 * s) := one_le_pow₀ (Nat.one_le_cast.2 hd_pos)
        linarith
      exact inv_le_one_of_one_le₀ this
    have hδ_lt1 : δ < 1 := by
      have hbase_lt1 : c_del_s * (ε / C) < 1 :=
        calc c_del_s * (ε / C)
          _ ≤ 1 * (ε / C) := mul_le_mul_of_nonneg_right hcdel_le1 (by positivity)
          _ < 1 := by simpa using (div_lt_one hC).2 hlarge
      calc δ = (c_del_s * (ε / C)) ^ ((1 : ℝ) / s) := hδ_eq
        _ < 1 ^ ((1 : ℝ) / s) := Real.rpow_lt_rpow (by positivity) hbase_lt1 (by positivity)
        _ = 1 := Real.one_rpow _
    obtain ⟨η, hη_eq⟩ : ∃ x : ℝ, x = c_eta * ε := ⟨_, rfl⟩
    have hη_pos : 0 < η := by rw [hη_eq]; exact mul_pos hc_eta_pos hε
    obtain ⟨M_grid, hM_grid⟩ : ∃ n : ℕ, n = Nat.floor (R / δ) + 1 := ⟨_, rfl⟩
    let cube (m : Fin d → Fin M_grid) : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ∀ i : Fin d, x₀ i + (m i : ℝ) * δ ≤ x i ∧ x i ≤ x₀ i + ((m i : ℝ) + 1) * δ}
    have hex_grid : ∀ x ∈ K, ∃ m : Fin d → Fin M_grid, x ∈ cube m := fun x hx ↦ by
      refine ⟨fun i ↦ ⟨Nat.floor ((x i - x₀ i) / δ), ?_⟩, fun i ↦ ?_⟩
      · rw [hM_grid]
        exact Nat.lt_succ_of_le <| Nat.floor_mono <|
          div_le_div_of_nonneg_right (by linarith [(hK_box x hx i).2]) hδ_pos.le
      · have hsub_nn : 0 ≤ (x i - x₀ i) / δ :=
          div_nonneg (sub_nonneg.2 (hK_box x hx i).1) hδ_pos.le
        have h1 := (le_div_iff₀ hδ_pos).1 (Nat.floor_le hsub_nn)
        have h2 := (div_lt_iff₀ hδ_pos).1 (Nat.lt_floor_add_one ((x i - x₀ i) / δ))
        exact ⟨by linarith, by linarith⟩
    obtain ⟨gridOf, hmem_cube⟩ :
        ∃ g : (x : EuclideanSpace ℝ (Fin d)) → x ∈ K → Fin d → Fin M_grid,
          ∀ x (hx : x ∈ K), x ∈ cube (g x hx) :=
      ⟨fun x hx ↦ (hex_grid x hx).choose, fun x hx ↦ (hex_grid x hx).choose_spec⟩
    obtain ⟨A, hA_mem⟩ :
        ∃ A : Finset (Fin d → Fin M_grid), ∀ m, m ∈ A ↔ (K ∩ cube m).Nonempty :=
      ⟨Finset.univ.filter fun m ↦ (K ∩ cube m).Nonempty, fun m ↦ by simp⟩
    obtain ⟨x_init, hx_init⟩ := hK_ne
    obtain ⟨r₀, hr₀_cube⟩ : ∃ m : Fin d → Fin M_grid, x_init ∈ cube m :=
      ⟨gridOf x_init hx_init, hmem_cube x_init hx_init⟩
    have hr₀ : r₀ ∈ A := (hA_mem r₀).2 ⟨x_init, hx_init, hr₀_cube⟩
    obtain ⟨zPt, hzPt_mem⟩ :
        ∃ zPt : (Fin d → Fin M_grid) → EuclideanSpace ℝ (Fin d),
          ∀ m ∈ A, zPt m ∈ K ∧ zPt m ∈ cube m :=
      ⟨fun m ↦ if hm : m ∈ A then ((hA_mem m).1 hm).choose else x_init,
        fun m hm ↦ by simp only [hm, ↓reduceDIte]; exact ((hA_mem m).1 hm).choose_spec⟩
    have hcube_coord_dist : ∀ {m : Fin d → Fin M_grid} {x y}, x ∈ cube m → y ∈ cube m →
        ∀ i, |x i - y i| ≤ δ := fun hx hy i ↦
      abs_sub_le_iff.2 ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hy i).2, (hx i).1]⟩
    have hnorm_le_sup : ∀ (v : EuclideanSpace ℝ (Fin d)) {b : ℝ}, 0 ≤ b →
        (∀ i, |v i| ≤ b) → ‖v‖ ≤ Real.sqrt d * b := fun v {b} hb hcoord ↦ by
      have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * b) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hd_rpos.le]
        calc ∑ i : Fin d, ‖v i‖ ^ 2
          _ ≤ ∑ _ : Fin d, b ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact sq_le_sq.2 (by simp [abs_of_nonneg hb, hcoord i])
          _ = (d : ℝ) * b ^ 2 := by simp
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hb)
    let adj (m₁ m₂ : Fin d → Fin M_grid) : Prop :=
      ∀ i : Fin d, |((m₁ i : ℕ) : ℤ) - ((m₂ i : ℕ) : ℤ)| ≤ 1
    have hadj_coord : ∀ {m₁ m₂}, m₁ ∈ A → m₂ ∈ A → adj m₁ m₂ →
        ∀ i, |zPt m₂ i - zPt m₁ i| ≤ 2 * δ := fun {m₁ m₂} hm₁ hm₂ hadj i ↦ by
      have h1 := (hzPt_mem _ hm₁).2 i
      have h2 := (hzPt_mem _ hm₂).2 i
      have hi : |(m₁ i : ℝ) - (m₂ i : ℝ)| ≤ 1 := by exact_mod_cast hadj i
      rw [abs_le] at hi ⊢
      have hd1 := mul_le_mul_of_nonneg_right hi.1 hδ_pos.le
      have hd2 := mul_le_mul_of_nonneg_right hi.2 hδ_pos.le
      exact ⟨by linarith [h1.2, h2.1, hd2], by linarith [h2.2, h1.1, hd1]⟩
    have hconn : ∀ w ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ adj u v) r₀ w := by
      intro w hw
      have hy₀K := (hzPt_mem r₀ hr₀).1
      have hy₁K := (hzPt_mem w hw).1
      obtain ⟨L_seg, hL_seg⟩ :
          ∃ n : ℕ, n = Nat.ceil (‖zPt w - zPt r₀‖ / (δ / 2)) + 1 := ⟨_, rfl⟩
      have hL_ne0 : L_seg ≠ 0 := by rw [hL_seg]; exact Nat.succ_ne_zero _
      have hL_pos : (0 : ℝ) < L_seg := by rw [hL_seg]; exact Nat.cast_pos.2 (Nat.succ_pos _)
      have hlt_half : ‖zPt w - zPt r₀‖ < (L_seg : ℝ) * (δ / 2) := by
        have hceil : ‖zPt w - zPt r₀‖ / (δ / 2) ≤ Nat.ceil (‖zPt w - zPt r₀‖ / (δ / 2)) :=
          Nat.le_ceil _
        have hlt1 : (Nat.ceil (‖zPt w - zPt r₀‖ / (δ / 2)) : ℝ) < L_seg := by
          rw [hL_seg]; push_cast; linarith
        exact (div_lt_iff₀ (half_pos hδ_pos)).1 (hceil.trans_lt hlt1)
      obtain ⟨seg, hseg_zero, hseg_last, hseg_diff, hsegK⟩ :
          ∃ seg : ℕ → EuclideanSpace ℝ (Fin d),
            seg 0 = zPt r₀ ∧ seg L_seg = zPt w ∧
            (∀ j, seg (j + 1) - seg j = ((L_seg : ℝ)⁻¹) • (zPt w - zPt r₀)) ∧
            (∀ j ≤ L_seg, seg j ∈ K) := by
        refine ⟨fun j ↦ (1 - (j : ℝ) / L_seg) • zPt r₀ + ((j : ℝ) / L_seg) • zPt w,
          by simp, ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
        · dsimp only; rw [div_self hL_pos.ne']; simp
        · ext coord
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          push_cast; ring
        · have hj_le : (j : ℝ) / L_seg ≤ 1 := (div_le_one hL_pos).2 (Nat.cast_le.2 hj)
          exact hK_conv hy₀K hy₁K (sub_nonneg.2 hj_le) (div_nonneg (Nat.cast_nonneg j) hL_pos.le)
            (sub_add_cancel _ _)
      obtain ⟨pathM, hpath_zero, hpath_last, hpath_cube⟩ :
          ∃ pathM : (j : ℕ) → j ≤ L_seg → (Fin d → Fin M_grid),
            pathM 0 (Nat.zero_le _) = r₀ ∧ pathM L_seg le_rfl = w ∧
            ∀ j (hj : j ≤ L_seg), seg j ∈ cube (pathM j hj) ∧ pathM j hj ∈ A := by
        refine ⟨fun j hj ↦
            if j = 0 then r₀ else if j = L_seg then w else gridOf (seg j) (hsegK j hj),
          by simp, by simp [hL_ne0], fun j hj ↦ ?_⟩
        dsimp only
        split_ifs with hj0 hjL
        · subst hj0; exact ⟨hseg_zero ▸ (hzPt_mem r₀ hr₀).2, hr₀⟩
        · subst hjL; exact ⟨hseg_last ▸ (hzPt_mem w hw).2, hw⟩
        · exact ⟨hmem_cube _ _, (hA_mem _).2 ⟨seg j, hsegK j hj, hmem_cube _ _⟩⟩
      have hstep_adj : ∀ j (hj : j < L_seg),
          adj (pathM j hj.le) (pathM (j + 1) (Nat.succ_le_of_lt hj)) := by
        intro j hj i
        have hc1 := (hpath_cube j hj.le).1 i
        have hc2 := (hpath_cube (j + 1) (Nat.succ_le_of_lt hj)).1 i
        have hcoord_step : |seg (j + 1) i - seg j i| < δ := by
          have hle_norm : |seg (j + 1) i - seg j i| ≤ ‖seg (j + 1) - seg j‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (seg (j + 1) - seg j) i
          rw [hseg_diff j, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le)] at hle_norm
          have hlt_del : (L_seg : ℝ)⁻¹ * ‖zPt w - zPt r₀‖ < δ / 2 :=
            (inv_mul_lt_iff₀ hL_pos).2 hlt_half
          linarith
        have hlt2 : |((pathM j hj.le i : ℕ) : ℤ) -
            ((pathM (j + 1) (Nat.succ_le_of_lt hj) i : ℕ) : ℤ)| < 2 := by
          have hreal : |((pathM j hj.le i : ℕ) : ℝ) -
              ((pathM (j + 1) (Nat.succ_le_of_lt hj) i : ℕ) : ℝ)| < 2 := by
            rw [abs_sub_lt_iff] at hcoord_step ⊢
            have hm1 : (((pathM j hj.le i : ℕ) : ℝ) -
                ((pathM (j + 1) (Nat.succ_le_of_lt hj) i : ℕ) : ℝ)) * δ < 2 * δ := by
              linarith [hc1.1, hc2.2, hcoord_step.1]
            have hm2 : (((pathM (j + 1) (Nat.succ_le_of_lt hj) i : ℕ) : ℝ) -
                ((pathM j hj.le i : ℕ) : ℝ)) * δ < 2 * δ := by
              linarith [hc2.1, hc1.2, hcoord_step.2]
            exact ⟨lt_of_mul_lt_mul_right hm1 hδ_pos.le, lt_of_mul_lt_mul_right hm2 hδ_pos.le⟩
          exact_mod_cast hreal
        omega
      have hwalk : ∀ j (hj : j ≤ L_seg),
          Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ adj u v) r₀ (pathM j hj) := by
        intro j
        induction j with
        | zero => intro _; exact hpath_zero ▸ Relation.ReflTransGen.refl
        | succ j ih =>
          intro hj
          have hj_lt : j < L_seg := Nat.lt_of_succ_le hj
          exact (ih hj_lt.le).tail ⟨(hpath_cube j hj_lt.le).2, (hpath_cube (j + 1) hj).2,
            hstep_adj j hj_lt⟩
      exact hpath_last ▸ hwalk L_seg le_rfl
    let T_ball := smoothBallBounded s C K
    let pickF (g : T_ball) : EuclideanSpace ℝ (Fin d) → ℝ := g.property.choose
    have hpickF : ∀ g : T_ball, ContDiff ℝ s (pickF g) ∧
        (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ x ∈ K, |euclideanPartialDeriv α (pickF g) x| ≤ C) ∧
        ∀ x : K, g.val x = pickF g x.val := fun g ↦ g.property.choose_spec
    have hiter_bound : ∀ (g : T_ball) (k : ℕ), k ≤ s → ∀ y ∈ K,
        ‖iteratedFDeriv ℝ k (pickF g) y‖ ≤ (d : ℝ) ^ s * C := fun g k hk y hy ↦ by
      have hcd : ContDiff ℝ k (pickF g) := (hpickF g).1.of_le (by norm_cast)
      have h1 := norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv hC.le hcd
        (x := y) fun α hα ↦ (hpickF g).2.1 α (hα.le.trans hk) y hy
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (Nat.one_le_cast.2 hd_pos) hk) hC.le)
    let code (g : T_ball) (m : Fin d → Fin M_grid) (idx : JetIdx s d) : ℤ :=
      Int.floor (jetEval (pickF g) (zPt m) idx * δ ^ idx.1.val / η)
    have hcode_approx : ∀ (g : T_ball) m idx,
        |jetEval (pickF g) (zPt m) idx - (code g m idx : ℝ) * η * (δ ^ idx.1.val)⁻¹| ≤
          η * (δ ^ idx.1.val)⁻¹ := fun g m idx ↦ by
      set val := jetEval (pickF g) (zPt m) idx * δ ^ idx.1.val / η
      have h1 : (code g m idx : ℝ) ≤ val := Int.floor_le val
      have h2 : val < (code g m idx : ℝ) + 1 := Int.lt_floor_add_one val
      have hval_eq : jetEval (pickF g) (zPt m) idx = val * η * (δ ^ idx.1.val)⁻¹ := by
        dsimp only [val]; field_simp [hη_pos.ne', (pow_pos hδ_pos _).ne']
      rw [hval_eq, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hη_pos,
        abs_of_pos (inv_pos.2 (pow_pos hδ_pos _))]
      have habs : |val - (code g m idx : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right habs hη_pos.le).trans_eq (one_mul η))
        (inv_nonneg.2 (pow_nonneg hδ_pos.le _))
    let R₀ : ℝ := (d : ℝ) ^ s * C / η + 1
    let F₀ : Finset (JetIdx s d → ℤ) :=
      Fintype.piFinset fun _ ↦
        Finset.Icc (Int.floor (0 : ℝ) - (Nat.ceil R₀ : ℤ))
          (Int.floor (0 : ℝ) + (Nat.ceil R₀ : ℤ) + 1)
    have hF₀_mem : ∀ g : T_ball, code g r₀ ∈ F₀ := fun g ↦ by
      refine pi_int_ball_mem_finset 0 R₀ _ fun idx ↦ ?_
      simp only [Pi.zero_apply, sub_zero]
      have hjet : |jetEval (pickF g) (zPt r₀) idx| ≤ (d : ℝ) ^ s * C := by
        have h1 : |jetEval (pickF g) (zPt r₀) idx| ≤
            ‖iteratedFDeriv ℝ idx.1.val (pickF g) (zPt r₀)‖ := by
          dsimp only [jetEval]; rw [← Real.norm_eq_abs]
          have hu_norm : ∀ j : Fin idx.1.val,
              ‖EuclideanSpace.single (idx.2 j) (1 : ℝ)‖ ≤ (1 : ℝ) := fun j ↦
            (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (idx.2 j) (1 : ℝ)).trans (by simp) |>.le
          simpa using
            (iteratedFDeriv ℝ idx.1.val (pickF g) (zPt r₀)).le_opNorm_mul_prod_of_le hu_norm
        exact h1.trans (hiter_bound g idx.1.val idx.1.isLt.le (zPt r₀) (hzPt_mem r₀ hr₀).1)
      have hpow_le1 : δ ^ idx.1.val ≤ 1 := pow_le_one₀ hδ_pos.le hδ_lt1.le
      have hval_abs : |jetEval (pickF g) (zPt r₀) idx * δ ^ idx.1.val / η| ≤
        (d : ℝ) ^ s * C / η := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hδ_pos _), abs_of_pos hη_pos]
        exact div_le_div_of_nonneg_right
          ((mul_le_of_le_one_right (abs_nonneg _) hpow_le1).trans hjet) hη_pos.le
      have hfl1 := Int.floor_le (jetEval (pickF g) (zPt r₀) idx * δ ^ idx.1.val / η)
      have hfl2 := Int.lt_floor_add_one (jetEval (pickF g) (zPt r₀) idx * δ ^ idx.1.val / η)
      rw [abs_le] at hval_abs ⊢
      dsimp only [code, R₀]
      exact ⟨by linarith, by linarith⟩
    let predJet (u v : Fin d → Fin M_grid) (cu : JetIdx s d → ℤ) (idx : JetIdx s d) : ℝ :=
      (∑ m : Fin (s - idx.1.val), ((m.val.factorial : ℝ)⁻¹) *
        ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
          ((cu ⟨⟨m.val + idx.1.val, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q idx.2⟩ : ℝ) * η *
            (δ ^ (m.val + idx.1.val))⁻¹)) * δ ^ idx.1.val / η
    let stepF (u v : Fin d → Fin M_grid) (cu : JetIdx s d → ℤ) : Finset (JetIdx s d → ℤ) :=
      Fintype.piFinset fun idx ↦
        Finset.Icc (Int.floor (predJet u v cu idx) - (Nat.ceil R_step : ℤ))
          (Int.floor (predJet u v cu idx) + (Nat.ceil R_step : ℤ) + 1)
    have hstep_card : ∀ u ∈ A, ∀ v ∈ A, adj u v → ∀ cu, (stepF u v cu).card ≤ B_step :=
      fun u _ v _ _ cu ↦ hB_step ▸ (card_pi_int_ball_finset (predJet u v cu) R_step).le
    have hstep_mem : ∀ u ∈ A, ∀ v ∈ A, adj u v → ∀ g : T_ball,
        code g v ∈ stepF u v (code g u) := fun u hu v hv huv g ↦ by
      refine pi_int_ball_mem_finset (predJet u v (code g u)) R_step _ fun idx ↦ ?_
      have hcoord : ∀ i, |(zPt v - zPt u) i| ≤ 2 * δ := fun i ↦ hadj_coord hu hv huv i
      have hnorm_uv : ‖zPt v - zPt u‖ ≤ Real.sqrt d * (2 * δ) :=
        hnorm_le_sup (zPt v - zPt u) (mul_nonneg zero_le_two hδ_pos.le) hcoord
      have hnorm_uv_le : ‖zPt v - zPt u‖ ≤ 2 * (d : ℝ) * δ :=
        (hnorm_uv.trans (mul_le_mul_of_nonneg_right hsqrt_d
          (mul_nonneg zero_le_two hδ_pos.le))).trans_eq (by ring)
      have htay := jet_taylor_approx (by positivity : 0 ≤ (d : ℝ) ^ s * C) hK_conv (hpickF g).1
        (hiter_bound g s le_rfl) (hzPt_mem u hu).1 (hzPt_mem v hv).1 idx
      have hq_err :
          |(∑ m : Fin (s - idx.1.val), ((m.val.factorial : ℝ)⁻¹) *
              ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
                jetEval (pickF g) (zPt u)
                  ⟨⟨m.val + idx.1.val, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q idx.2⟩) -
            (∑ m : Fin (s - idx.1.val), ((m.val.factorial : ℝ)⁻¹) *
              ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
                ((code g u ⟨⟨m.val + idx.1.val, Nat.add_lt_of_lt_sub m.isLt⟩,
                    Fin.append q idx.2⟩ : ℝ) * η *
                  (δ ^ (m.val + idx.1.val))⁻¹))| ≤ P_poly * η * (δ ^ idx.1.val)⁻¹ := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsub_range : Finset.range (s - idx.1.val) ⊆ Finset.range s :=
          Finset.range_mono (Nat.sub_le s idx.1.val)
        calc ∑ m : Fin (s - idx.1.val),
              |((m.val.factorial : ℝ)⁻¹) *
                  (∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
                    jetEval (pickF g) (zPt u)
                      ⟨⟨m.val + idx.1.val, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q idx.2⟩) -
                ((m.val.factorial : ℝ)⁻¹) *
                  (∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
                    ((code g u ⟨⟨m.val + idx.1.val, Nat.add_lt_of_lt_sub m.isLt⟩,
                        Fin.append q idx.2⟩ : ℝ) * η *
                      (δ ^ (m.val + idx.1.val))⁻¹))|
          _ ≤ ∑ m : Fin (s - idx.1.val),
                ((m.val.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ m.val * (η * (δ ^ idx.1.val)⁻¹)
                  := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              let hm_lt : m.val + idx.1.val < s := Nat.add_lt_of_lt_sub m.isLt
              rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
                abs_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos m.val)))]
              have hinner :
                  |∑ q : Fin m.val → Fin d,
                      ((∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
                          jetEval (pickF g) (zPt u) ⟨⟨m.val +
                            idx.1.val, hm_lt⟩, Fin.append q idx.2⟩ -
                        (∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
                          ((code g u ⟨⟨m.val + idx.1.val, hm_lt⟩, Fin.append q idx.2⟩ : ℝ) * η *
                            (δ ^ (m.val + idx.1.val))⁻¹))| ≤
                    (2 * (d : ℝ) ^ 2) ^ m.val * (η * (δ ^ idx.1.val)⁻¹) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                have hq_each : ∀ q : Fin m.val → Fin d,
                    |(∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
                        (jetEval (pickF g) (zPt u) ⟨⟨m.val +
                          idx.1.val, hm_lt⟩, Fin.append q idx.2⟩ -
                          (code g u ⟨⟨m.val + idx.1.val, hm_lt⟩, Fin.append q idx.2⟩ : ℝ) * η *
                            (δ ^ (m.val + idx.1.val))⁻¹)| ≤
                      (2 * δ) ^ m.val * (η * (δ ^ (m.val + idx.1.val))⁻¹) := fun q ↦ by
                  rw [abs_mul, Finset.abs_prod]
                  have hp_le : (∏ j : Fin m.val, |(zPt v - zPt u) (q j)|) ≤ (2 * δ) ^ m.val := by
                    calc ∏ j : Fin m.val, |(zPt v - zPt u) (q j)|
                      _ ≤ ∏ _ : Fin m.val, (2 * δ) :=
                          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hcoord (q j)
                      _ = (2 * δ) ^ m.val := by simp
                  exact mul_le_mul hp_le
                    (hcode_approx g u ⟨⟨m.val + idx.1.val, hm_lt⟩, Fin.append q idx.2⟩)
                    (abs_nonneg _) (by positivity)
                calc ∑ q : Fin m.val → Fin d, _
                  _ ≤ ∑ _ : Fin m.val →
                    Fin d, (2 * δ) ^ m.val * (η * (δ ^ (m.val + idx.1.val))⁻¹) :=
                      Finset.sum_le_sum fun q _ ↦ by rw [← mul_sub]; exact hq_each q
                  _ = (d : ℝ) ^ m.val * ((2 * δ) ^ m.val * (η * (δ ^ (m.val + idx.1.val))⁻¹)) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
                  _ = (2 * (d : ℝ)) ^ m.val * (η * (δ ^ idx.1.val)⁻¹) := by
                      rw [pow_add, mul_inv, mul_pow]
                      field_simp [(pow_pos hδ_pos m.val).ne']; ring
                  _ ≤ (2 * (d : ℝ) ^ 2) ^ m.val * (η * (δ ^ idx.1.val)⁻¹) := by
                      refine mul_le_mul_of_nonneg_right
                        (pow_le_pow_left₀ (mul_nonneg zero_le_two hd_rpos.le) ?_ m.val)
                        (mul_nonneg hη_pos.le (inv_nonneg.2 (pow_nonneg hδ_pos.le idx.1.val)))
                      linarith [hd_sq]
              calc ((m.val.factorial : ℝ)⁻¹) * _
                _ ≤ ((m.val.factorial : ℝ)⁻¹) * ((2 * (d : ℝ) ^ 2) ^ m.val * (η *
                  (δ ^ idx.1.val)⁻¹)) :=
                    mul_le_mul_of_nonneg_left hinner (by positivity)
                _ = ((m.val.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ m.val * (η * (δ ^ idx.1.val)⁻¹)
                  := by
                    ring
          _ = ∑ m ∈ Finset.range (s - idx.1.val),
                ((m.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ m * (η * (δ ^ idx.1.val)⁻¹) :=
              Fin.sum_univ_eq_sum_range
                (fun m ↦ ((m.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ m * (η * (δ ^ idx.1.val)⁻¹)) _
          _ ≤ ∑ m ∈ Finset.range s,
                ((m.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ m * (η * (δ ^ idx.1.val)⁻¹) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
          _ = P_poly * η * (δ ^ idx.1.val)⁻¹ := by rw [hP_poly, ← Finset.sum_mul]; ring
      have hrem_scaled :
          ((s - idx.1.val).factorial : ℝ)⁻¹ * ((d : ℝ) ^ s * C) * ‖zPt v - zPt u‖ ^ (s -
            idx.1.val) *
            δ ^ idx.1.val / η ≤ (2 : ℝ) ^ s / c_eta := by
        have hfac1 : ((s - idx.1.val).factorial : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _))
        have huv_pow : ‖zPt v - zPt u‖ ^ (s - idx.1.val) ≤
            (2 * (d : ℝ)) ^ s * δ ^ (s - idx.1.val) := by
          calc ‖zPt v - zPt u‖ ^ (s - idx.1.val)
            _ ≤ (2 * (d : ℝ) * δ) ^ (s - idx.1.val) :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_uv_le _
            _ = (2 * (d : ℝ)) ^ (s - idx.1.val) * δ ^ (s - idx.1.val) := mul_pow _ _ _
            _ ≤ (2 * (d : ℝ)) ^ s * δ ^ (s - idx.1.val) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd_pos; linarith)
                    (Nat.sub_le s _)) (by positivity)
        have hd_join : δ ^ (s - idx.1.val) * δ ^ idx.1.val = δ ^ s := by
          rw [← pow_add, Nat.sub_add_cancel idx.1.isLt.le]
        have h1 : ((s - idx.1.val).factorial : ℝ)⁻¹ * ((d : ℝ) ^ s * C) *
            ‖zPt v - zPt u‖ ^ (s - idx.1.val) * δ ^ idx.1.val ≤
              ((d : ℝ) ^ s * C) * ((2 * (d : ℝ)) ^ s * δ ^ s) := by
          calc ((s - idx.1.val).factorial : ℝ)⁻¹ * ((d : ℝ) ^ s * C) *
                ‖zPt v - zPt u‖ ^ (s - idx.1.val) * δ ^ idx.1.val
            _ ≤ 1 * ((d : ℝ) ^ s * C) * ((2 * (d : ℝ)) ^ s * δ ^ (s - idx.1.val)) *
                  δ ^ idx.1.val := mul_le_mul_of_nonneg_right
                    (mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (by positivity)) huv_pow
                      (by positivity) (by positivity)) (by positivity)
            _ = ((d : ℝ) ^ s * C) * ((2 * (d : ℝ)) ^ s * δ ^ s) := by rw [← hd_join]; ring
        rw [div_le_iff₀ hη_pos]
        refine h1.trans ?_
        rw [hδ_pow, hη_eq, hc_del_s]
        have hds_eq : (d : ℝ) ^ s * (d : ℝ) ^ s = (d : ℝ) ^ (2 * s) := by
          rw [← pow_add, two_mul]
        have hsimpl : ((d : ℝ) ^ s * C) * ((2 * (d : ℝ)) ^ s * ((4 * (d : ℝ) ^ (2 * s))⁻¹ *
            (ε / C))) = ((2 : ℝ) ^ s / 4) * ε := by
          rw [mul_pow, ← hds_eq]; field_simp [hC.ne', (pow_pos hd_rpos s).ne']
        have hrhs : (2 : ℝ) ^ s / c_eta * (c_eta * ε) = (2 : ℝ) ^ s * ε := by
          field_simp [hc_eta_pos.ne']
        rw [hsimpl, hrhs]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ s * ε := by positivity
        linarith
      have hfl1 := Int.floor_le (jetEval (pickF g) (zPt v) idx * δ ^ idx.1.val / η)
      have hfl2 := Int.lt_floor_add_one (jetEval (pickF g) (zPt v) idx * δ ^ idx.1.val / η)
      have hdiff_real :
          |jetEval (pickF g) (zPt v) idx * δ ^ idx.1.val / η - predJet u v (code g u) idx| ≤
            P_poly + (2 : ℝ) ^ s / c_eta := by
        dsimp only [predJet]
        rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos (pow_pos hδ_pos _),
          abs_of_pos hη_pos]
        have htri := (abs_sub_le (jetEval (pickF g) (zPt v) idx)
          (∑ m : Fin (s - idx.1.val), ((m.val.factorial : ℝ)⁻¹) *
            ∑ q : Fin m.val → Fin d, (∏ j : Fin m.val, (zPt v - zPt u) (q j)) *
              jetEval (pickF g) (zPt u)
                ⟨⟨m.val + idx.1.val, Nat.add_lt_of_lt_sub m.isLt⟩, Fin.append q idx.2⟩) _).trans
          (add_le_add htay hq_err)
        have hmul_tri := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right htri (pow_nonneg hδ_pos.le idx.1.val)) hη_pos.le
        rw [add_mul, add_div] at hmul_tri
        have hq_cancel : P_poly * η * (δ ^ idx.1.val)⁻¹ * δ ^ idx.1.val / η = P_poly := by
          field_simp [hη_pos.ne', (pow_pos hδ_pos _).ne']
        rw [hq_cancel] at hmul_tri
        linarith
      dsimp only [code]
      rw [hR_step]
      rw [abs_le] at hdiff_real ⊢
      exact ⟨by linarith, by linarith⟩
    let N₀ : ℕ := (2 * Nat.ceil R₀ + 2) ^ N_idx
    have hF₀_card : F₀.card ≤ N₀ := (card_pi_int_ball_finset 0 R₀).le
    obtain ⟨FA, hFA_card, hFA_mem⟩ := exists_finset_cover_connected_codes A hr₀ adj hconn
      code F₀ hF₀_card hF₀_mem stepF hstep_card hstep_mem
    let fullCode (g : T_ball) (m : Fin d → Fin M_grid) : JetIdx s d → ℤ :=
      if m ∈ A then code g m else 0
    let FA_nonempty : Finset ((Fin d → Fin M_grid) → JetIdx s d → ℤ) :=
      FA.filter fun c ↦ ∃ g : T_ball, fullCode g = c
    let repOf (c : (Fin d → Fin M_grid) → JetIdx s d → ℤ) : K →ᵇ ℝ :=
      if hc : ∃ g : T_ball, fullCode g = c then hc.choose.val else 0
    let Net : Finset (K →ᵇ ℝ) := FA_nonempty.image repOf
    have hNet_sub : (Net : Set (K →ᵇ ℝ)) ⊆ smoothBallBounded s C K := by
      intro g hg
      rcases Finset.mem_image.1 hg with ⟨c, hc, rfl⟩
      have hex : ∃ g' : T_ball, fullCode g' = c := (Finset.mem_filter.1 hc).2
      simp only [repOf, hex, ↓reduceDIte]
      exact hex.choose.property
    have hNet_cover : Metric.IsCover (Real.toNNReal ε) (smoothBallBounded s C K) Net := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro g hg
      let gT : T_ball := ⟨g, hg⟩
      have hc_mem : fullCode gT ∈ FA_nonempty :=
        Finset.mem_filter.2 ⟨hFA_mem gT, ⟨gT, rfl⟩⟩
      refine Set.mem_iUnion₂.2
        ⟨repOf (fullCode gT), Finset.mem_coe.2 (Finset.mem_image_of_mem repOf hc_mem), ?_⟩
      have hex : ∃ g' : T_ball, fullCode g' = fullCode gT := ⟨gT, rfl⟩
      let g' : T_ball := hex.choose
      have hcode_eq : fullCode g' = fullCode gT := hex.choose_spec
      have hrep_eq : repOf (fullCode gT) = g'.val := by simp only [repOf, hex, ↓reduceDIte, g']
      rw [Metric.mem_closedBall, hrep_eq, Real.coe_toNNReal ε hε.le]
      refine (BoundedContinuousFunction.dist_le hε.le).2 fun x ↦ ?_
      rw [Real.dist_eq, (hpickF gT).2.2 x, (hpickF g').2.2 x]
      let m := gridOf x.val x.property
      have hmA : m ∈ A := (hA_mem m).2 ⟨x.val, x.property, hmem_cube x.val x.property⟩
      have hcm_eq : code gT m = code g' m := by
        simpa [fullCode, hmA] using (congr_fun hcode_eq m).symm
      have hcoord_x : ∀ i, |(x.val - zPt m) i| ≤ δ :=
        hcube_coord_dist (hmem_cube x.val x.property) (hzPt_mem m hmA).2
      have hnorm_x : ‖x.val - zPt m‖ ≤ Real.sqrt d * δ :=
        hnorm_le_sup (x.val - zPt m) hδ_pos.le hcoord_x
      have hnorm_x_le : ‖x.val - zPt m‖ ≤ (d : ℝ) * δ :=
        hnorm_x.trans (mul_le_mul_of_nonneg_right hsqrt_d hδ_pos.le)
      let f_diff := fun y ↦ pickF gT y - pickF g' y
      have hcd_diff : ContDiff ℝ s f_diff := (hpickF gT).1.sub (hpickF g').1
      have hb_diff : ∀ y ∈ K, ‖iteratedFDeriv ℝ s f_diff y‖ ≤ 2 * (d : ℝ) ^ s * C := fun y hy ↦ by
        have hsub_it : iteratedFDeriv ℝ s f_diff y =
            iteratedFDeriv ℝ s (pickF gT) y - iteratedFDeriv ℝ s (pickF g') y :=
          iteratedFDeriv_sub_apply ((hpickF gT).1.contDiffAt) ((hpickF g').1.contDiffAt)
        rw [hsub_it]
        calc ‖iteratedFDeriv ℝ s (pickF gT) y - iteratedFDeriv ℝ s (pickF g') y‖
          _ ≤ ‖iteratedFDeriv ℝ s (pickF gT) y‖ + ‖iteratedFDeriv ℝ s (pickF g') y‖ :=
              norm_sub_le _ _
          _ ≤ (d : ℝ) ^ s * C + (d : ℝ) ^ s * C :=
              add_le_add (hiter_bound gT s le_rfl y hy) (hiter_bound g' s le_rfl y hy)
          _ = 2 * (d : ℝ) ^ s * C := by ring
      let idx₀ : JetIdx s d := ⟨⟨0, hs⟩, Fin.elim0⟩
      have htay0 := jet_taylor_approx (by positivity : 0 ≤ 2 * (d : ℝ) ^ s * C) hK_conv hcd_diff
        hb_diff (hzPt_mem m hmA).1 x.property idx₀
      have hjet0 : jetEval f_diff x.val idx₀ = pickF gT x.val - pickF g' x.val := by
        dsimp only [jetEval, idx₀]; exact iteratedFDeriv_zero_apply _
      have hpoly_diff :
          |∑ k : Fin (s - 0), ((k.val.factorial : ℝ)⁻¹) *
            ∑ q : Fin k.val → Fin d, (∏ j : Fin k.val, (x.val - zPt m) (q j)) *
              jetEval f_diff (zPt m)
                ⟨⟨k.val + 0, Nat.add_lt_of_lt_sub k.isLt⟩, Fin.append q Fin.elim0⟩| ≤
            2 * P_poly * η := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k : Fin (s - 0), _
          _ ≤ ∑ k : Fin (s -
            0), ((k.val.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ k.val * (2 * η) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              let hk_lt : k.val + 0 < s := Nat.add_lt_of_lt_sub k.isLt
              rw [abs_mul, abs_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos k.val)))]
              have hinner :
                  |∑ q : Fin k.val → Fin d, (∏ j : Fin k.val, (x.val - zPt m) (q j)) *
                      jetEval f_diff (zPt m) ⟨⟨k.val + 0, hk_lt⟩, Fin.append q Fin.elim0⟩| ≤
                    (2 * (d : ℝ) ^ 2) ^ k.val * (2 * η) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                have hq_each : ∀ q : Fin k.val → Fin d,
                    |(∏ j : Fin k.val, (x.val - zPt m) (q j)) *
                        jetEval f_diff (zPt m) ⟨⟨k.val + 0, hk_lt⟩, Fin.append q Fin.elim0⟩| ≤
                      δ ^ k.val * (2 * η * (δ ^ k.val)⁻¹) := fun q ↦ by
                  let idx_q : JetIdx s d := ⟨⟨k.val + 0, hk_lt⟩, Fin.append q Fin.elim0⟩
                  have hjet_sub : jetEval f_diff (zPt m) idx_q =
                      jetEval (pickF gT) (zPt m) idx_q - jetEval (pickF g') (zPt m) idx_q := by
                    dsimp only [jetEval, f_diff]
                    have hc1 : ContDiff ℝ (idx_q.1.val : ℕ∞ω) (pickF gT) :=
                      (hpickF gT).1.of_le (by norm_cast; exact idx_q.1.isLt.le)
                    have hc2 : ContDiff ℝ (idx_q.1.val : ℕ∞ω) (pickF g') :=
                      (hpickF g').1.of_le (by norm_cast; exact idx_q.1.isLt.le)
                    have h1 := iteratedFDeriv_sub_apply (hc1.contDiffAt (x := zPt m))
                      (hc2.contDiffAt (x := zPt m))
                    exact DFunLike.congr_fun h1 _
                  have hjet_le : |jetEval f_diff (zPt m) idx_q| ≤ 2 * η * (δ ^ k.val)⁻¹ := by
                    rw [hjet_sub]
                    have ha1 : |jetEval (pickF gT) (zPt m) idx_q -
                        (code gT m idx_q : ℝ) * η * (δ ^ k.val)⁻¹| ≤ η * (δ ^ k.val)⁻¹ :=
                      hcode_approx gT m idx_q
                    have ha2 : |jetEval (pickF g') (zPt m) idx_q -
                        (code g' m idx_q : ℝ) * η * (δ ^ k.val)⁻¹| ≤ η * (δ ^ k.val)⁻¹ :=
                      hcode_approx g' m idx_q
                    rw [congr_fun hcm_eq idx_q] at ha1
                    rw [abs_le] at ha1 ha2 ⊢
                    exact ⟨by linarith, by linarith⟩
                  rw [abs_mul, Finset.abs_prod]
                  have hp_le : (∏ j : Fin k.val, |(x.val - zPt m) (q j)|) ≤ δ ^ k.val := by
                    calc ∏ j : Fin k.val, |(x.val - zPt m) (q j)|
                      _ ≤ ∏ _ : Fin k.val, δ :=
                          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hcoord_x (q j)
                      _ = δ ^ k.val := by simp
                  exact mul_le_mul hp_le hjet_le (abs_nonneg _) (by positivity)
                calc ∑ q : Fin k.val → Fin d, _
                  _ ≤ ∑ _ : Fin k.val → Fin d, δ ^ k.val * (2 * η * (δ ^ k.val)⁻¹) :=
                      Finset.sum_le_sum fun q _ ↦ hq_each q
                  _ = (d : ℝ) ^ k.val * (2 * η) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
                      field_simp [(pow_pos hδ_pos k.val).ne']
                  _ ≤ (2 * (d : ℝ) ^ 2) ^ k.val * (2 * η) := by
                      refine mul_le_mul_of_nonneg_right
                        (pow_le_pow_left₀ hd_rpos.le ?_ k.val)
                        (mul_nonneg zero_le_two hη_pos.le)
                      linarith [hd_sq]
              calc ((k.val.factorial : ℝ)⁻¹) * _
                _ ≤ ((k.val.factorial : ℝ)⁻¹) * ((2 * (d : ℝ) ^ 2) ^ k.val * (2 * η)) :=
                    mul_le_mul_of_nonneg_left hinner (by positivity)
                _ = ((k.val.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ k.val * (2 * η) := by ring
          _ = ∑ k ∈ Finset.range (s - 0),
                ((k.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ k * (2 * η) :=
              Fin.sum_univ_eq_sum_range
                (fun k ↦ ((k.factorial : ℝ)⁻¹) * (2 * (d : ℝ) ^ 2) ^ k * (2 * η)) _
          _ = 2 * P_poly * η := by simp only [Nat.sub_zero]; rw [hP_poly, ← Finset.sum_mul]; ring
      have hrem0 : ((s - 0).factorial : ℝ)⁻¹ * (2 * (d : ℝ) ^ s * C) * ‖x.val - zPt m‖ ^ (s - 0) ≤
          ε / 2 := by
        simp only [Nat.sub_zero]
        have hfac1 : (s.factorial : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos s))
        have hx_pow : ‖x.val - zPt m‖ ^ s ≤ (d : ℝ) ^ s * δ ^ s :=
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_x_le s).trans_eq (mul_pow _ _ _)
        have hds_eq : (d : ℝ) ^ (2 * s) = (d : ℝ) ^ s * (d : ℝ) ^ s := by rw [← pow_add, two_mul]
        calc (s.factorial : ℝ)⁻¹ * (2 * (d : ℝ) ^ s * C) * ‖x.val - zPt m‖ ^ s
          _ ≤ 1 * (2 * (d : ℝ) ^ s * C) * ((d : ℝ) ^ s * δ ^ s) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (by positivity)) hx_pow
                (by positivity) (by positivity)
          _ = 2 * (d : ℝ) ^ (2 * s) * C * (c_del_s * (ε / C)) := by rw [hδ_pow, hds_eq]; ring
          _ = ε / 2 := by
              rw [hc_del_s]; field_simp [hC.ne', (pow_pos hd_rpos (2 * s)).ne']; ring
      have hpoly_half : 2 * P_poly * η = ε / 2 := by
        rw [hη_eq, hc_eta]; field_simp [hP_pos'.ne']; ring
      dsimp only [idx₀] at htay0
      rw [hjet0] at htay0
      set S_poly : ℝ := ∑ k : Fin (s - 0), ((k.val.factorial : ℝ)⁻¹) *
        ∑ q : Fin k.val → Fin d, (∏ j : Fin k.val, (x.val - zPt m) (q j)) *
          jetEval f_diff (zPt m) ⟨⟨k.val + 0, Nat.add_lt_of_lt_sub k.isLt⟩, Fin.append q Fin.elim0⟩
      have h1 : |pickF gT x.val - pickF g' x.val| ≤
          |pickF gT x.val - pickF g' x.val - S_poly| + |S_poly| := by
        simpa using abs_sub_le (pickF gT x.val - pickF g' x.val) S_poly 0
      linarith [h1, htay0, hpoly_diff, hrem0, hpoly_half]
    have hcov_le :
        Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K) ≤ (Net.card : ℕ∞) := by
      simpa [Set.encard_coe_eq_coe_finsetCard] using hNet_cover.coveringNumber_le_encard hNet_sub
    have hNet_le_FA : Net.card ≤ N₀ * B_step ^ (A.card - 1) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hFA_card)
    have hcov_ne_top : Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K) ≠ ⊤ :=
      (hcov_le.trans_lt (ENat.natCast_lt_top Net.card)).ne
    refine ⟨hcov_ne_top, ?_⟩
    have htonat_le :
        (Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat ≤
          N₀ * B_step ^ (A.card - 1) :=
      (ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top Net.card)).trans (by simp [hNet_le_FA])
    rcases Nat.eq_zero_or_pos
        (Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat with h0 | hpos_N
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have hN0_le : (N₀ : ℝ) ≤ (root_fac * (C / ε)) ^ N_idx := by
        dsimp only [N₀]; push_cast
        refine pow_le_pow_left₀ (by positivity) ?_ N_idx
        have hR0_nn : 0 ≤ R₀ := by dsimp only [R₀]; positivity
        have hceil_le : (Nat.ceil R₀ : ℝ) ≤ R₀ + 1 := (Nat.ceil_lt_add_one hR0_nn).le
        have h2R0 : 2 * R₀ = (2 * (d : ℝ) ^ s / c_eta) * (C / ε) + 2 := by
          dsimp only [R₀]; rw [hη_eq]; field_simp [hc_eta_pos.ne', hε.ne']
        have hgt1 : 1 < C / ε := (one_lt_div hε).2 hlarge
        rw [hroot_fac, add_mul]; linarith
      have hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ d * (1 + R ^ d) * δ ^ (-(d : ℝ)) := by
        have hcard_M : A.card ≤ M_grid ^ d := by
          calc A.card ≤ (Finset.univ : Finset (Fin d → Fin M_grid)).card := Finset.card_le_univ A
            _ = M_grid ^ d := by simp
        have hM_le : (M_grid : ℝ) ≤ R / δ + 1 := by
          rw [hM_grid]; push_cast
          linarith [Nat.floor_le (div_nonneg hR hδ_pos.le)]
        have hbase_le : R / δ + 1 ≤ 2 * max (R / δ) 1 := by
          rcases le_max_iff.1 (le_rfl : max (R / δ) 1 ≤ max (R / δ) 1) with h | h <;>
            linarith [le_max_left (R / δ) 1, le_max_right (R / δ) 1]
        have hmax_pow : (max (R / δ) 1) ^ d ≤ (R / δ) ^ d + 1 := by
          rcases max_choice (R / δ) 1 with hmax | hmax
          · rw [hmax]; linarith
          · rw [hmax, one_pow]; have : 0 ≤ (R / δ) ^ d := by positivity
            linarith
        have h1_le_inv : 1 ≤ δ ^ (-(d : ℝ)) := by
          rw [Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
          exact one_le_inv₀ (pow_pos hδ_pos d) |>.2 (pow_le_one₀ hδ_pos.le hδ_lt1.le)
        have hdiv_pow : (R / δ) ^ d = R ^ d * δ ^ (-(d : ℝ)) := by
          rw [div_pow, Real.rpow_neg hδ_pos.le, Real.rpow_natCast, div_eq_mul_inv]
        calc (A.card : ℝ)
          _ ≤ ((M_grid ^ d : ℕ) : ℝ) := Nat.cast_le.2 hcard_M
          _ = (M_grid : ℝ) ^ d := Nat.cast_pow M_grid d
          _ ≤ (2 * max (R / δ) 1) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hM_le.trans hbase_le) d
          _ = (2 : ℝ) ^ d * (max (R / δ) 1) ^ d := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ d * (R ^ d * δ ^ (-(d : ℝ)) + 1) := by
              gcongr; exact hmax_pow.trans_eq (by rw [hdiv_pow])
          _ ≤ (2 : ℝ) ^ d * (R ^ d * δ ^ (-(d : ℝ)) + δ ^ (-(d : ℝ))) := by gcongr
          _ = (2 : ℝ) ^ d * (1 + R ^ d) * δ ^ (-(d : ℝ)) := by ring
      have hδ_inv_d : δ ^ (-(d : ℝ)) = c_del_s ^ (-(d : ℝ) / s) * (C / ε) ^ ((d : ℝ) / s) := by
        rw [hδ_eq, ← Real.rpow_mul (by positivity),
          show (1 : ℝ) / s * -(d : ℝ) = -((d : ℝ) / s) by ring,
          Real.mul_rpow hc_del_pos.le (by positivity)]
        congr 1
        · rw [neg_div']
        · rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have hprod_real :
          ((N₀ * B_step ^ (A.card - 1) : ℕ) : ℝ) ≤
            (root_fac * (C / ε)) ^ N_idx * (B_step + 2 : ℝ) ^ (A.card - 1) := by
        push_cast
        exact mul_le_mul hN0_le
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
          (by positivity) (by positivity)
      have hlog_bound :
          Real.log ((Metric.coveringNumber (Real.toNNReal ε)
              (smoothBallBounded s C K)).toNat : ℝ) ≤
            (N_idx : ℝ) * Real.log (root_fac * (C / ε)) +
              (A.card : ℝ) * Real.log (B_step + 2 : ℝ) := by
        have hpos1 : (0 : ℝ) <
            ((Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat : ℝ) :=
          Nat.cast_pos.2 hpos_N
        have hle_cast :
            ((Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat : ℝ) ≤
              (root_fac * (C / ε)) ^ N_idx * (B_step + 2 : ℝ) ^ (A.card - 1) :=
          (Nat.cast_le.2 htonat_le).trans hprod_real
        calc Real.log ((Metric.coveringNumber (Real.toNNReal ε)
              (smoothBallBounded s C K)).toNat : ℝ)
          _ ≤ Real.log ((root_fac * (C / ε)) ^ N_idx * (B_step + 2 : ℝ) ^ (A.card - 1)) :=
              Real.log_le_log hpos1 hle_cast
          _ = (N_idx : ℝ) * Real.log (root_fac * (C / ε)) +
                ((A.card - 1 : ℕ) : ℝ) * Real.log (B_step + 2 : ℝ) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          _ ≤ (N_idx : ℝ) * Real.log (root_fac * (C / ε)) +
                (A.card : ℝ) * Real.log (B_step + 2 : ℝ) := by
              gcongr
              · exact Real.log_nonneg (by linarith)
              · exact Nat.cast_le.2 (Nat.sub_le _ 1)
      have hlog_root :
          Real.log (root_fac * (C / ε)) ≤
            ((s : ℝ) / d) * root_fac ^ ((d : ℝ) / s) * (C / ε) ^ ((d : ℝ) / s) := by
        have hp_ds : 0 < (d : ℝ) / s := div_pos hd_rpos hs_rpos
        have h1 := log_le_inv_mul_rpow (by positivity : 0 < root_fac * (C / ε)) hp_ds
        rw [inv_div, Real.mul_rpow (by positivity) (by positivity)] at h1
        linarith
      have hterm1 :
          (N_idx : ℝ) * Real.log (root_fac * (C / ε)) ≤
            (N_idx : ℝ) * ((s : ℝ) / d) * root_fac ^ ((d : ℝ) / s) *
              (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by
        have hR1 : 1 ≤ 1 + R ^ d := le_add_of_nonneg_right (pow_nonneg hR d)
        calc (N_idx : ℝ) * Real.log (root_fac * (C / ε))
          _ ≤ (N_idx : ℝ) * (((s : ℝ) / d) * root_fac ^ ((d : ℝ) / s) *
                (C / ε) ^ ((d : ℝ) / s)) :=
              mul_le_mul_of_nonneg_left hlog_root (Nat.cast_nonneg _)
          _ = (N_idx : ℝ) * ((s : ℝ) / d) * root_fac ^ ((d : ℝ) / s) * 1 *
                (C / ε) ^ ((d : ℝ) / s) := by ring
          _ ≤ (N_idx : ℝ) * ((s : ℝ) / d) * root_fac ^ ((d : ℝ) / s) * (1 + R ^ d) *
                (C / ε) ^ ((d : ℝ) / s) := by gcongr
      have hterm2 :
          (A.card : ℝ) * Real.log (B_step + 2 : ℝ) ≤
            (2 : ℝ) ^ d * Real.log (B_step + 2 : ℝ) * c_del_s ^ (-(d : ℝ) / s) *
              (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by
        have hlogB : 0 ≤ Real.log (B_step + 2 : ℝ) := Real.log_nonneg (by linarith)
        calc (A.card : ℝ) * Real.log (B_step + 2 : ℝ)
          _ ≤ ((2 : ℝ) ^ d * (1 + R ^ d) * δ ^ (-(d : ℝ))) * Real.log (B_step + 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hA_le hlogB
          _ = (2 : ℝ) ^ d * Real.log (B_step + 2 : ℝ) * c_del_s ^ (-(d : ℝ) / s) *
                (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by rw [hδ_inv_d]; ring
      calc Real.log ((Metric.coveringNumber (Real.toNNReal ε)
            (smoothBallBounded s C K)).toNat : ℝ)
        _ ≤ (N_idx : ℝ) * Real.log (root_fac * (C / ε)) +
              (A.card : ℝ) * Real.log (B_step + 2 : ℝ) := hlog_bound
        _ ≤ ((N_idx : ℝ) * ((s : ℝ) / d) * root_fac ^ ((d : ℝ) / s) +
              (2 : ℝ) ^ d * Real.log (B_step + 2 : ℝ) * c_del_s ^ (-(d : ℝ) / s)) *
              (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by linarith
        _ ≤ K_sd * (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by
            rw [hK_sd]
            have : 0 ≤ (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by positivity
            linarith

/-- **Kolmogorov–Tikhomirov external covering number bound** on nonempty compact convex subsets
`K ⊆ x₀ + [0, R]^d` (`d ≥ 1`, `s ≥ 1`). -/
theorem externalCoveringNumber_smoothBall_compact_convex_le {d s : ℕ} [NeZero d] (hs : 1 ≤ s) :
    ∃ K_sd : ℝ, 0 < K_sd ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 ≤ R →
        ∀ {K : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K → Convex ℝ K →
        K.Nonempty → (∀ x ∈ K, ∀ i : Fin d, x₀ i ≤ x i ∧ x i ≤ x₀ i + R) →
        ∀ {C ε : ℝ}, 0 < C → 0 < ε →
        Metric.externalCoveringNumber (Real.toNNReal ε)
            {g : K →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ s f ∧
              (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ x ∈ K, |euclideanPartialDeriv α f x| ≤ C) ∧
              ∀ x : K, g x = f x.val} ≠ ⊤ ∧
          Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
              {g : K →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ s f ∧
                (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ x ∈ K, |euclideanPartialDeriv α f x| ≤ C) ∧
                ∀ x : K, g x = f x.val}).toNat : ℝ) ≤
            K_sd * (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s) := by
  obtain ⟨K_sd, hK_pos, hK⟩ := coveringNumber_smoothBall_compact_convex_le (d := d) hs
  refine ⟨K_sd, hK_pos, fun x₀ R hR K hK_comp hK_conv hK_ne hK_box C ε hC hε ↦ ?_⟩
  change Metric.externalCoveringNumber (Real.toNNReal ε) (smoothBallBounded s C K) ≠ ⊤ ∧
    Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
      (smoothBallBounded s C K)).toNat : ℝ) ≤ K_sd * (1 + R ^ d) * (C / ε) ^ ((d : ℝ) / s)
  obtain ⟨hfin, hlog⟩ := hK x₀ hR hK_comp hK_conv hK_ne hK_box hC hε
  have hle := Metric.externalCoveringNumber_le_coveringNumber (Real.toNNReal ε)
    (smoothBallBounded s C K)
  have hext_fin :
      Metric.externalCoveringNumber (Real.toNNReal ε) (smoothBallBounded s C K) ≠ ⊤ :=
    (hle.trans_lt (lt_top_iff_ne_top.2 hfin)).ne
  refine ⟨hext_fin, ?_⟩
  have htonat_le :
      (Metric.externalCoveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat ≤
        (Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat :=
    ENat.toNat_le_toNat hle hfin
  rcases Nat.eq_zero_or_pos
      (Metric.externalCoveringNumber (Real.toNNReal ε) (smoothBallBounded s C K)).toNat with h0 | hp
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · exact (Real.log_le_log (Nat.cast_pos.2 hp) (Nat.cast_le.2 htonat_le)).trans hlog

/-! ### 4. Non-Vacuity and Separation Witnesses -/

/-- Partial derivatives of a constant function vanish for `1 ≤ ∑ i, α i` and equal `c` at `0`. -/
theorem euclideanPartialDeriv_const {d : ℕ} (c : ℝ) (α : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α (fun _ ↦ c) x = if ∑ i, α i = 0 then c else 0 := by
  rw [euclideanPartialDeriv_def]
  split_ifs with h0
  · exact iteratedFDeriv_eq_of_eq_zero h0 (fun _ ↦ c) x _
  · rw [iteratedFDeriv_const_of_ne (E := EuclideanSpace ℝ (Fin d)) h0 c]; rfl

/-- Explicit nontrivial covering witness on `K = [0, 1] ⊂ EuclideanSpace ℝ (Fin 1)` (`s = 1`,
`C = 1`): for every `0 < ε < 1`, the uniform covering number of the unit `C¹` ball exceeds `1`. -/
theorem exists_smoothBall_nontrivial_covering_witness :
    ∃ K : Set (EuclideanSpace ℝ (Fin 1)),
      IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        1 < Metric.coveringNumber (Real.toNNReal ε)
          {g : K →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ 1 f ∧
            (∀ α : Fin 1 → ℕ, ∑ i, α i ≤ 1 → ∀ x ∈ K, |euclideanPartialDeriv α f x| ≤ 1) ∧
            ∀ x : K, g x = f x.val} := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs]
    exact Real.sqrt_le_one.2 (by nlinarith [hx.1, hx.2])
  have hK_closed : IsClosed K :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦
    ⟨by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith [hx.1, hy.1],
      by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith [hx.2, hy.2]⟩
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  refine ⟨K, hK_comp, hK_conv, hK_ne, fun ε hε hε1 ↦ ?_⟩
  let g_pos : K →ᵇ ℝ := BoundedContinuousFunction.const K 1
  let g_neg : K →ᵇ ℝ := BoundedContinuousFunction.const K (-1)
  have hmem_const : ∀ c : ℝ, |c| ≤ 1 →
      BoundedContinuousFunction.const K c ∈ smoothBallBounded 1 1 K := fun c hc ↦ by
    refine ⟨fun _ ↦ c, contDiff_const, fun α _ x _ ↦ ?_, fun _ ↦ rfl⟩
    rw [euclideanPartialDeriv_const]; split_ifs <;> simp [hc]
  have hg_pos : g_pos ∈ smoothBallBounded 1 1 K := hmem_const 1 (by norm_num)
  have hg_neg : g_neg ∈ smoothBallBounded 1 1 K := hmem_const (-1) (by norm_num)
  by_contra hle1; push Not at hle1
  have hex_cover : ∃ C_net : Set (K →ᵇ ℝ), C_net ⊆ smoothBallBounded 1 1 K ∧
      Metric.IsCover (Real.toNNReal ε) (smoothBallBounded 1 1 K) C_net ∧ C_net.encard ≤ 1 := by
    by_contra hno; push Not at hno
    have hge2 : (2 : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal ε) (smoothBallBounded 1 1 K) := by
      simp only [Metric.coveringNumber, le_iInf_iff]
      exact fun C_net hsub hcov ↦ Order.add_one_le_of_lt (hno C_net hsub hcov)
    exact not_lt_of_ge hle1 (lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) hge2)
  obtain ⟨C_net, _, hcov, henc⟩ := hex_cover
  rcases Set.mem_iUnion₂.1 (hcov.subset_iUnion_closedBall hg_pos) with ⟨c₁, hc₁, hd₁⟩
  rcases Set.mem_iUnion₂.1 (hcov.subset_iUnion_closedBall hg_neg) with ⟨c₂, hc₂, hd₂⟩
  have hc_eq : c₁ = c₂ := Set.encard_le_one_iff.1 henc c₁ c₂ hc₁ hc₂
  subst hc_eq
  rw [Metric.mem_closedBall, Real.coe_toNNReal ε hε.le] at hd₁ hd₂
  let pt0 : K := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hev1 : |1 - c₁ pt0| ≤ ε := by
    simpa [g_pos, Real.dist_eq] using (BoundedContinuousFunction.dist_le hε.le).1 hd₁ pt0
  have hev2 : |-1 - c₁ pt0| ≤ ε := by
    simpa [g_neg, Real.dist_eq] using (BoundedContinuousFunction.dist_le hε.le).1 hd₂ pt0
  rw [abs_le] at hev1 hev2; linarith

end Analysis
